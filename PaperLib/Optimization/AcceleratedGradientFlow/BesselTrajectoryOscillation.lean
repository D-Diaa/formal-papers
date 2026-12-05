/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.AcceleratedGradientFlow.SingularDampedFlow
public import PaperLib.Analysis.SpecialFunctions.BesselInterlacing
public import PaperLib.Analysis.SpecialFunctions.HankelLargeArg
public import PaperLib.Analysis.ODE.Sturm
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Bessel Quadratic Trajectories and Strongly Convex Oscillation Bounds

Exact Bessel representations for quadratic objectives under singular damped gradient flow and
Sturm–Picone oscillation bounds for one-dimensional strongly convex objectives:
* `Optimization.besselDampedTrajectory`, `Optimization.singularDampedFlow_linear_apply`:
  closed-form scalar Bessel trajectory (`r > 0`).
* `Optimization.diagQuadObj`, `Optimization.diagQuadGrad`,
  `Optimization.exists_diagQuadObj_sub_le_inv_cube`,
  `Optimization.tendsto_cesaro_cube_mul_diagQuadObj_sub`,
  `Optimization.exists_ge_cube_mul_diagQuadObj_sub_ge`: separable quadratics, `O(1 / t^3)` decay,
  and Hankel Cesàro and frequent-oscillation lower bounds (`r = 3`).
* `Optimization.besselJNatZero_one_one_lt`, `Optimization.pi_lt_besselJNatZero_one_succ_sub`,
  `Optimization.besselJNatZero_one_gap_strictAnti`,
  `Optimization.besselJNatZero_one_succ_sub_lt_first`: `J_1` zero upper bound and gap monotonicity.
* `Optimization.singularDampedFlow_stationary`, `Optimization.oscillationRoot`,
  `Optimization.oscillationRoot_zero_lt`, `Optimization.oscillationRoot_succ_sub_lt`,
  `Optimization.pi_div_sqrt_lt_oscillationRoot_add_two_sub`,
  `Optimization.oscillationRoot_bounds_of_hasDerivAt`: discreteness, ordered enumeration, and `O(1
  / √μ)` and `Ω(1 / √L)` root-spacing bounds for `C^1` strongly convex 1D flows (`r = 3`).

## Main declarations

- `Optimization.besselDampedTrajectory`, `Optimization.diagQuadObj`,
  `Optimization.exists_diagQuadObj_sub_le_inv_cube`,
  `Optimization.tendsto_cesaro_cube_mul_diagQuadObj_sub`,
  `Optimization.exists_ge_cube_mul_diagQuadObj_sub_ge`.
- `Optimization.besselJNatZero_one_one_lt`,
  `Optimization.pi_lt_besselJNatZero_one_succ_sub`,
  `Optimization.besselJNatZero_one_gap_strictAnti`.
- `Optimization.oscillationRoot`, `Optimization.oscillationRoot_bounds_of_hasDerivAt`.
-/

@[expose] public section
noncomputable section
open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff Nat Real
namespace Optimization

/-! ### 1. Closed-Form Scalar Bessel Quadratic Trajectory (`r > 0`) -/

/-- Closed-form scalar trajectory solving `X''(t) + (r / t) X'(t) + lam * (X(t) - xStar) = 0`. -/
def besselDampedTrajectory (r lam xStar x₀ t : ℝ) : ℝ := xStar + Real.Gamma ((r + 1) / 2) *
  Real.besselJOrderReduced ((r - 1) / 2) (lam * t ^ 2) * (x₀ - xStar)

/-- Defining formula for `Optimization.besselDampedTrajectory`. -/
theorem besselDampedTrajectory_def (r lam xStar x₀ t : ℝ) : besselDampedTrajectory r lam xStar x₀ t
  = xStar + Real.Gamma ((r + 1) / 2) * Real.besselJOrderReduced ((r - 1) / 2) (lam * t ^ 2) * (x₀ -
  xStar) := rfl

/-- Stationary equilibrium evaluation `besselDampedTrajectory r lam xStar xStar t = xStar`. -/
@[simp] theorem besselDampedTrajectory_self (r lam xStar t : ℝ) :
    besselDampedTrajectory r lam xStar xStar t = xStar := by simp [besselDampedTrajectory_def]

/-- Initial value `besselDampedTrajectory r lam xStar x₀ 0 = x₀` for `r > 0`. -/
@[simp] theorem besselDampedTrajectory_zero {r : ℝ} (hr : 0 < r) (lam xStar x₀ : ℝ) :
    besselDampedTrajectory r lam xStar x₀ 0 = x₀ := by
  have hgam : Real.Gamma ((r + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'; rw
    [besselDampedTrajectory_def, sq, mul_zero, mul_zero, Real.besselJOrderReduced_zero, show (r -
    1) / 2 + 1 = (r + 1) / 2 by ring, mul_inv_cancel₀ hgam, one_mul, add_sub_cancel]

/-- Representation in terms of `Real.besselJ ((r - 1) / 2)` for `lam > 0` and `t > 0`. -/
theorem besselDampedTrajectory_eq_besselJ (r : ℝ) {lam : ℝ} (hlam : 0 < lam) (xStar x₀ : ℝ) {t : ℝ}
    (ht : 0 < t) : besselDampedTrajectory r lam xStar x₀ t = xStar + Real.Gamma ((r + 1) / 2) * (t
    * Real.sqrt lam / 2) ^ (-(r - 1) / 2) * Real.besselJ ((r - 1) / 2) (t * Real.sqrt lam) * (x₀ -
    xStar) := by
  have hu : 0 < t * Real.sqrt lam / 2 := (by positivity); rw
    [Real.besselJ_eq_rpow_mul_besselJOrderReduced, besselDampedTrajectory_def, show (t * Real.sqrt
    lam) ^ 2 = lam * t ^ 2 by rw [mul_pow, Real.sq_sqrt hlam.le, mul_comm]]; have hrp : (t *
    Real.sqrt lam / 2) ^ (-(r - 1) / 2) * (t * Real.sqrt lam / 2) ^ ((r - 1) / 2) = 1 :=
    (by rw [← Real.rpow_add hu, show -(r - 1) / 2 + (r - 1) / 2 = 0 by ring, Real.rpow_zero]);
    linear_combination Real.Gamma ((r + 1) / 2) * Real.besselJOrderReduced ((r - 1) / 2) (lam * t ^
    2) * (x₀ - xStar) * (-hrp)

/-- Order-one Bessel specialization at friction `r = 3` for `lam > 0` and `t > 0`. -/
theorem besselDampedTrajectory_three_eq_besselJ_one {lam : ℝ} (hlam : 0 < lam) (xStar x₀ : ℝ) {t :
    ℝ} (ht : 0 < t) : besselDampedTrajectory 3 lam xStar x₀ t = xStar + 2 * (x₀ - xStar) / (t *
    Real.sqrt lam) * Real.besselJ 1 (t * Real.sqrt lam) := by
  rw [besselDampedTrajectory_eq_besselJ 3 hlam xStar x₀ ht, show ((3 : ℝ) + 1) / 2 = 2 by norm_num,
    show ((3 : ℝ) - 1) / 2 = 1 by norm_num, show -((3 : ℝ) - 1) / 2 = -1 by norm_num,
    Real.Gamma_two, Real.rpow_neg_one]; field_simp [ht.ne', (Real.sqrt_pos.2 hlam).ne']

private lemma hasDerivAt_besselJOrderReduced (ν w : ℝ) : HasDerivAt (Real.besselJOrderReduced ν)
    (-Real.besselJOrderReduced (ν + 1) w / 4) w := by
  have hq : HasDerivAt (fun y : ℝ ↦ -y / 4) (-1 / 4) w :=
    by simpa [neg_div] using (hasDerivAt_id' w).neg.div_const 4
  rw [show Real.besselJOrderReduced ν = fun y : ℝ ↦
      (Complex.regularizedHGFun 0 {(((ν + 1 : ℝ)) : ℂ)} (-(y : ℂ) / 4)).re from funext fun y ↦
        (by rw [Real.besselJOrderReduced_def]; congr 2; push_cast; ring_nf),
    Real.besselJOrderReduced_def]
  refine (((Complex.hasDerivAt_regularizedHGFun_zero_singleton_ofReal_re (ν + 1) (-w / 4)).comp w
    hq).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦
    by dsimp only [Function.comp_apply]; congr 2; push_cast; ring)).congr_deriv ?_
  rw [show ((-w / 4 : ℝ) : ℂ) = -(w : ℂ) / 4 by push_cast; ring]; ring

private lemma besselJOrderReduced_ode (ν w : ℝ) : 4 * w * deriv (deriv (Real.besselJOrderReduced
    ν)) w + 4 * (ν + 1) * deriv (Real.besselJOrderReduced ν) w + Real.besselJOrderReduced ν w = 0
    := by
  have hd1 (y : ℝ) := (hasDerivAt_besselJOrderReduced ν y).deriv
  have hd2 : HasDerivAt (deriv (Real.besselJOrderReduced ν)) (Real.besselJOrderReduced (ν + 2) w /
    16) w := by
    rw [show deriv (Real.besselJOrderReduced ν) = fun y ↦ -(1 / 4 : ℝ) * Real.besselJOrderReduced
      (ν + 1) y from funext fun y ↦ by rw [hd1]; ring]; exact ((hasDerivAt_besselJOrderReduced (ν +
      1) w).const_mul (-(1 / 4 : ℝ))).congr_deriv (by rw [show ν + 1 + 1 = ν + 2 by ring]; ring)
  have hc := congrArg Complex.re (Complex.regularizedHGFun_zero_singleton_eq_mul_add_mul (((ν + 1 :
    ℝ)) : ℂ) (-(w : ℂ) / 4)); rw [Complex.add_re, Complex.re_ofReal_mul, show (-(w : ℂ) / 4) = ((-w
    / 4 : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul, show (((ν + 1 : ℝ)) : ℂ) + 2 = ((ν + 2
    : ℝ) : ℂ) + 1 by push_cast; ring, show ((-w / 4 : ℝ) : ℂ) = -(w : ℂ) / 4 by push_cast; ring]
    at hc; rw [hd2.deriv, hd1 w, Real.besselJOrderReduced_def, Real.besselJOrderReduced_def,
    Real.besselJOrderReduced_def, show (ν : ℂ) + 1 = (((ν + 1 : ℝ)) : ℂ) by push_cast; ring, hc];
    ring

private lemma hasDerivAt_besselDampedTrajectory (r lam xStar x₀ t : ℝ) : HasDerivAt
    (besselDampedTrajectory r lam xStar x₀) (Real.Gamma ((r + 1) / 2) * (2 * lam * t * deriv
    (Real.besselJOrderReduced ((r - 1) / 2)) (lam * t ^ 2)) * (x₀ - xStar)) t := by
  have hq : HasDerivAt (fun s : ℝ ↦ lam * s ^ 2) (2 * lam * t) t :=
    (by convert (hasDerivAt_pow 2 t).const_mul lam using 1; ring); have hc :=
    (hasDerivAt_besselJOrderReduced ((r - 1) / 2) (lam * t ^ 2)).differentiableAt.hasDerivAt.comp t
    hq; exact ((((hc.const_mul (Real.Gamma ((r + 1) / 2))).mul_const (x₀ - xStar)).const_add
    xStar).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦
    by simp [besselDampedTrajectory_def, Function.comp_apply])).congr_deriv (by ring)

private lemma deriv_besselDampedTrajectory_zero (r lam xStar x₀ : ℝ) : deriv
  (besselDampedTrajectory r lam xStar x₀) 0 = 0 :=
  by rw [(hasDerivAt_besselDampedTrajectory r lam xStar x₀ 0).deriv]; ring

private lemma hasDerivAt_deriv_besselDampedTrajectory (r lam xStar x₀ t : ℝ) : HasDerivAt (deriv
    (besselDampedTrajectory r lam xStar x₀)) (Real.Gamma ((r + 1) / 2) * (2 * lam * deriv
    (Real.besselJOrderReduced ((r - 1) / 2)) (lam * t ^ 2) + 4 * lam ^ 2 * t ^ 2 * deriv (deriv
    (Real.besselJOrderReduced ((r - 1) / 2))) (lam * t ^ 2)) * (x₀ - xStar)) t := by
  let ν := (r - 1) / 2
  rw [show deriv (besselDampedTrajectory r lam xStar x₀) = fun s ↦ Real.Gamma ((r + 1) / 2) * (2 *
    lam * s * deriv (Real.besselJOrderReduced ν) (lam * s ^ 2)) * (x₀ - xStar) from funext fun s ↦
    (hasDerivAt_besselDampedTrajectory r lam xStar x₀ s).deriv]; have hq : HasDerivAt (fun s : ℝ ↦
    lam * s ^ 2) (2 * lam * t) t := (by convert (hasDerivAt_pow 2 t).const_mul lam using 1; ring)
  have hd : DifferentiableAt ℝ (deriv (Real.besselJOrderReduced ν)) (lam * t ^ 2) := by
    simpa using ((Real.contDiff_besselJOrderReduced ν).of_le
      (by decide : (2 : ℕ∞) ≤ ∞)).differentiable_iteratedDeriv 1 (by norm_num) (lam * t ^ 2)
  have hlin : HasDerivAt (fun s : ℝ ↦ 2 * lam * s) (2 * lam) t :=
    (by simpa [mul_one] using (hasDerivAt_id' t).const_mul (2 * lam)); exact (((hlin.mul
    (hd.hasDerivAt.comp t hq)).const_mul (Real.Gamma ((r + 1) / 2))).mul_const (x₀ -
    xStar)).congr_deriv (by dsimp only [Function.comp_apply, ν]; ring)

/-- Global solution theorem for `besselDampedTrajectory` for every `r > 0` and `lam, xStar, x₀`. -/
theorem isSingularDampedGradSol_besselDampedTrajectory {r : ℝ} (hr : 0 < r) (lam xStar x₀ : ℝ) :
    IsSingularDampedGradSol r (fun x : ℝ ↦ lam * (x - xStar)) x₀ (besselDampedTrajectory r lam
    xStar x₀) (deriv (besselDampedTrajectory r lam xStar x₀)) := by
  have hs : ContDiff ℝ ∞ (besselDampedTrajectory r lam xStar x₀) := contDiff_const.add
    ((contDiff_const.mul ((Real.contDiff_besselJOrderReduced ((r - 1) / 2)).comp
    (contDiff_const.mul (contDiff_id.pow 2)))).mul contDiff_const)
  let f0 := Real.besselJOrderReduced ((r - 1) / 2)
  rw [isSingularDampedGradSol_iff]; refine ⟨besselDampedTrajectory_zero hr lam xStar x₀,
    deriv_besselDampedTrajectory_zero r lam xStar x₀, hs.continuous.continuousOn, ((hs.of_le
    (by decide : (1 : ℕ∞) ≤ ∞)).continuous_deriv le_rfl).continuousOn, fun t _ ↦
    (hasDerivAt_besselDampedTrajectory r lam xStar x₀ t).deriv ▸ (hasDerivAt_besselDampedTrajectory
    r lam xStar x₀ t).hasDerivWithinAt, fun t ht ↦ ⟨(hasDerivAt_deriv_besselDampedTrajectory r lam
    xStar x₀ t).differentiableAt, ?_⟩⟩
  rw [(hasDerivAt_deriv_besselDampedTrajectory r lam xStar x₀ t).deriv,
    (hasDerivAt_besselDampedTrajectory r lam xStar x₀ t).deriv, besselDampedTrajectory_def]; change
    _ + (r / t) • (Real.Gamma ((r + 1) / 2) * (2 * lam * t * deriv f0 (lam * t ^ 2)) * (x₀ -
    xStar)) + _ = 0; rw [show (r / t) • (Real.Gamma ((r + 1) / 2) * (2 * lam * t * deriv f0 (lam *
    t ^ 2)) * (x₀ - xStar)) = 2 * r * lam * Real.Gamma ((r + 1) / 2) * deriv f0 (lam * t ^ 2) * (x₀
    - xStar) by rw [smul_eq_mul]; field_simp [ht.ne']]; linear_combination lam * Real.Gamma ((r +
    1) / 2) * (x₀ - xStar) * besselJOrderReduced_ode ((r - 1) / 2) (lam * t ^ 2)

/-- Uniqueness identification of `besselDampedTrajectory` with `singularDampedFlow` on `[0, ∞)`. -/
theorem eqOn_singularDampedFlow_besselDampedTrajectory {r lam : ℝ} (hr : 0 < r) (hlam : 0 ≤ lam)
    (xStar x₀ : ℝ) : EqOn (besselDampedTrajectory r lam xStar x₀) (singularDampedFlow r (fun x : ℝ
    ↦ lam * (x - xStar)) x₀) (Ici 0) ∧ EqOn (deriv (besselDampedTrajectory r lam xStar x₀))
    (singularDampedVel r (fun x : ℝ ↦ lam * (x - xStar)) x₀) (Ici 0) :=
  eqOn_singularDampedFlow_of_isSingularDampedGradSol hr hlam (fun x y ↦ by
    rw [show lam * (x - xStar) - lam * (y - xStar) = lam * (x - y) by ring, norm_mul,
      Real.norm_of_nonneg hlam]) (isSingularDampedGradSol_besselDampedTrajectory hr lam xStar x₀)

/-- Pointwise evaluation of `singularDampedFlow` on a scalar linear restoring field (`t ≥ 0`). -/
theorem singularDampedFlow_linear_apply {r lam : ℝ} (hr : 0 < r) (hlam : 0 ≤ lam) (xStar x₀ : ℝ) {t
  : ℝ} (ht : 0 ≤ t) : singularDampedFlow r (fun x : ℝ ↦ lam * (x - xStar)) x₀ t =
  besselDampedTrajectory r lam xStar x₀ t := ((eqOn_singularDampedFlow_besselDampedTrajectory hr
  hlam xStar x₀).1 ht).symm

/-! ### 2. Separable Diagonal Quadratics, `O(1/t^3)` Decay, and Hankel Cesàro Lower Bounds -/

/-- Separable diagonal quadratic objective `∑ i, (lam i / 2) * (x i - xStar i)^2`. -/
def diagQuadObj {n : ℕ} (lam : Fin n → ℝ) (xStar x : EuclideanSpace ℝ (Fin n)) : ℝ := ∑ i : Fin n,
  lam i / 2 * (x i - xStar i) ^ 2

/-- Defining formula for `Optimization.diagQuadObj`. -/
theorem diagQuadObj_def {n : ℕ} (lam : Fin n → ℝ) (xStar x : EuclideanSpace ℝ (Fin n)) :
  diagQuadObj lam xStar x = ∑ i : Fin n, lam i / 2 * (x i - xStar i) ^ 2 := rfl

/-- Minimizer evaluation `diagQuadObj lam xStar xStar = 0`. -/
@[simp] theorem diagQuadObj_self {n : ℕ} (lam : Fin n → ℝ) (xStar : EuclideanSpace ℝ (Fin n)) :
    diagQuadObj lam xStar xStar = 0 := by simp [diagQuadObj_def]

/-- Gradient map `x ↦ (lam i * (x i - xStar i))_i` of `diagQuadObj lam xStar`. -/
def diagQuadGrad {n : ℕ} (lam : Fin n → ℝ) (xStar x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ
  (Fin n) := WithLp.toLp 2 fun i ↦ lam i * (x i - xStar i)

/-- Defining formula for `Optimization.diagQuadGrad`. -/
theorem diagQuadGrad_def {n : ℕ} (lam : Fin n → ℝ) (xStar x : EuclideanSpace ℝ (Fin n)) :
  diagQuadGrad lam xStar x = WithLp.toLp 2 fun i ↦ lam i * (x i - xStar i) := rfl

/-- Coordinate evaluation of `Optimization.diagQuadGrad`. -/
@[simp] theorem diagQuadGrad_apply {n : ℕ} (lam : Fin n → ℝ) (xStar x : EuclideanSpace ℝ (Fin n))
  (i : Fin n) : diagQuadGrad lam xStar x i = lam i * (x i - xStar i) := rfl

/-- Exact Fréchet gradient `HasGradientAt` of `diagQuadObj` on `EuclideanSpace ℝ (Fin n)`. -/
theorem hasGradientAt_diagQuadObj {n : ℕ} (lam : Fin n → ℝ) (xStar x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (diagQuadObj lam xStar) (diagQuadGrad lam xStar x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let p (i : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin n ↦ ℝ) i
  have hterm (i : Fin n) : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ lam i / 2 * (y i - xStar
    i) ^ 2) ((lam i * (x i - xStar i)) • p i) x := by
    have hp := (p i).hasFDerivAt (x := x) |>.sub_const (xStar i); have hsq : HasDerivAt (fun u : ℝ
      ↦ lam i / 2 * u ^ 2) (lam i * (x i - xStar i)) (x i - xStar i) :=
      (by convert (hasDerivAt_pow 2 (x i - xStar i)).const_mul (lam i / 2) using 1; ring); have hc
      := hsq.comp_hasFDerivAt x hp; exact hc
  refine (HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i).congr_fderiv ?_
  ext v; simp [p, PiLp.inner_apply, PiLp.proj_apply, diagQuadGrad_apply, mul_comm]

/-- Identification `gradient (diagQuadObj lam xStar) = diagQuadGrad lam xStar`. -/
@[simp] theorem gradient_diagQuadObj {n : ℕ} (lam : Fin n → ℝ) (xStar : EuclideanSpace ℝ (Fin n)) :
  gradient (diagQuadObj lam xStar) = diagQuadGrad lam xStar :=
  by ext x i; rw [(hasGradientAt_diagQuadObj lam xStar x).gradient]

private lemma norm_diagQuadGrad_sub_le {n : ℕ} {lam : Fin n → ℝ} {L : ℝ} (hL : 0 ≤ L) (hlam : ∀ i :
    Fin n, |lam i| ≤ L) (xStar x y : EuclideanSpace ℝ (Fin n)) : ‖diagQuadGrad lam xStar x -
    diagQuadGrad lam xStar y‖ ≤ L * ‖x - y‖ := by
  have hsq : ‖diagQuadGrad lam xStar x - diagQuadGrad lam xStar y‖ ^ 2 ≤ (L * ‖x - y‖) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum];
      refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [PiLp.sub_apply, diagQuadGrad_apply]; rw [show lam i * (x i - xStar i) - lam i * (y i
      - xStar i) = lam i * (x i - y i) by ring, mul_pow]; refine mul_le_mul_of_nonneg_right ?_
      (sq_nonneg _)
    rw [← sq_abs (lam i), ← sq_abs L, abs_of_nonneg hL]; exact pow_le_pow_left₀ (abs_nonneg _)
      (hlam i) 2
  rw [sq, sq] at hsq; exact nonneg_le_nonneg_of_sq_le_sq (by positivity) hsq

private lemma toLp_eq_sum_single {n : ℕ} (a : Fin n → ℝ) :
    (WithLp.toLp 2 a : EuclideanSpace ℝ (Fin n)) =
      ∑ i : Fin n, a i • EuclideanSpace.single i (1 : ℝ) := by ext j; simp [Pi.single_apply]

/-- Coordinate decomposition of `singularDampedFlow r (diagQuadGrad lam xStar) x₀` (`t ≥ 0`). -/
theorem singularDampedFlow_diagQuadGrad_apply {n : ℕ} {r : ℝ} (hr : 0 < r) {lam : Fin n → ℝ} (hlam
    : ∀ i : Fin n, 0 ≤ lam i) (xStar x₀ : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 ≤ t) (i : Fin
    n) : singularDampedFlow r (diagQuadGrad lam xStar) x₀ t i = besselDampedTrajectory r (lam i)
    (xStar i) (x₀ i) t := by
  let b (j : Fin n) := besselDampedTrajectory r (lam j) (xStar j) (x₀ j)
  let X : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ WithLp.toLp 2 fun j ↦ b j s
  let V : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ WithLp.toLp 2 fun j ↦ deriv (b j) s
  have hXV (s : ℝ) : HasDerivAt X (V s) s := by
    rw [show X = _ from funext fun _ ↦ toLp_eq_sum_single _, show V s = _ from toLp_eq_sum_single _]
    exact HasDerivAt.fun_sum fun j _ ↦ ((hasDerivAt_besselDampedTrajectory r (lam j) (xStar j) (x₀
      j) s).deriv ▸ hasDerivAt_besselDampedTrajectory r (lam j) (xStar j) (x₀ j) s).smul_const _
  have hdV (s : ℝ) : HasDerivAt V (∑ j : Fin n, deriv (deriv (b j)) s • EuclideanSpace.single j (1
    : ℝ)) s := by
    rw [show V = _ from funext fun _ ↦ toLp_eq_sum_single _]; exact HasDerivAt.fun_sum fun j _ ↦
      (hasDerivAt_deriv_besselDampedTrajectory r (lam j) (xStar j) (x₀ j) s).deriv ▸
      (hasDerivAt_deriv_besselDampedTrajectory r (lam j) (xStar j) (x₀ j) s).smul_const _
  have hsol : IsSingularDampedGradSol r (diagQuadGrad lam xStar) x₀ X V := by
    rw [isSingularDampedGradSol_iff]
    refine ⟨(by ext j; exact besselDampedTrajectory_zero hr (lam j) (xStar j) (x₀ j)),
      (by ext j; exact deriv_besselDampedTrajectory_zero r (lam j) (xStar j) (x₀ j)),
      (continuous_iff_continuousAt.2 fun s ↦ (hXV s).continuousAt).continuousOn,
      (continuous_iff_continuousAt.2 fun s ↦ (hdV s).continuousAt).continuousOn, fun s _ ↦ (hXV
      s).hasDerivWithinAt, fun s hs ↦ ⟨(hdV s).differentiableAt, ?_⟩⟩
    rw [(hdV s).deriv]; ext j; simpa [V, X, b, diagQuadGrad_apply, Pi.single_apply] using
      (isSingularDampedGradSol_besselDampedTrajectory hr (lam j) (xStar j) (x₀ j)).ode_eq hs
  let L : ℝ := ∑ j : Fin n, lam j
  have hL : 0 ≤ L := Finset.sum_nonneg fun j _ ↦ hlam j; have hle (j : Fin n) : |lam j| ≤ L :=
    (abs_of_nonneg (hlam j)).trans_le (Finset.single_le_sum (f := fun k ↦ lam k) (fun k _ ↦ hlam k)
    (Finset.mem_univ j)); exact congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i)
    ((eqOn_singularDampedFlow_of_isSingularDampedGradSol hr hL (norm_diagQuadGrad_sub_le hL hle
    xStar) hsol).1 ht).symm

/-- Coordinate formula for `singularDampedFlow 3 (gradient (diagQuadObj lam xStar)) x₀`. -/
theorem singularDampedFlow_three_gradient_diagQuadObj_apply {n : ℕ} {lam : Fin n → ℝ} (hlam : ∀ i :
    Fin n, 0 ≤ lam i) (xStar x₀ : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 ≤ t) (i : Fin n) :
    singularDampedFlow 3 (gradient (diagQuadObj lam xStar)) x₀ t i = besselDampedTrajectory 3 (lam
    i) (xStar i) (x₀ i) t := by
  rw [gradient_diagQuadObj]; exact singularDampedFlow_diagQuadGrad_apply (by norm_num) hlam xStar
    x₀ ht i

private lemma diagQuadObj_singularDampedFlow_three_eq {n : ℕ} {lam : Fin n → ℝ} (hlam : ∀ i : Fin
    n, 0 < lam i) (xStar x₀ : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) : diagQuadObj lam
    xStar (singularDampedFlow 3 (diagQuadGrad lam xStar) x₀ t) - diagQuadObj lam xStar xStar = ∑ i
    : Fin n, 2 * (x₀ i - xStar i) ^ 2 / t ^ 2 * Real.besselJ 1 (t * Real.sqrt (lam i)) ^ 2 := by
  rw [diagQuadObj_self, sub_zero, diagQuadObj_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [singularDampedFlow_diagQuadGrad_apply (by norm_num) (fun j ↦ (hlam j).le) xStar x₀ ht.le i,
    besselDampedTrajectory_three_eq_besselJ_one (hlam i) (xStar i) (x₀ i) ht]; field_simp [ht.ne',
    (Real.sqrt_pos.2 (hlam i)).ne']; rw [Real.sq_sqrt (hlam i).le]; ring

private lemma exists_abs_besselJ_one_le_div_sqrt : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, 0 < x → |Real.besselJ
    1 x| ≤ M / Real.sqrt x := by
  obtain ⟨C, _, hbd⟩ := Real.exists_abs_besselJ_le_rpow_neg_half_of_hankel (ν := 1) (by norm_num);
    refine ⟨max C 1, by positivity, fun x hx ↦ ?_⟩
  rcases le_or_gt 1 x with hx1 | hx1
  · calc |Real.besselJ 1 x| ≤ max C 1 * x ^ (-(1 / 2 : ℝ)) := (hbd x hx1).trans
          (mul_le_mul_of_nonneg_right (le_max_left C 1) (Real.rpow_nonneg hx.le _))
      _ = max C 1 / Real.sqrt x := by rw [Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]
  · have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
    exact (by simpa using Real.abs_besselJ_int_le_one 1 x : |Real.besselJ 1 x| ≤ 1).trans
      (((one_le_div hs).2 (Real.sqrt_le_one.2 hx1.le)).trans (div_le_div_of_nonneg_right
      (le_max_right C 1) hs.le))

/-- Inverse-cubic `O(1 / t^3)` objective upper bound along `singularDampedFlow 3`. -/
theorem exists_diagQuadObj_sub_le_inv_cube {n : ℕ} {lam : Fin n → ℝ} {lam_min : ℝ} (hmin : 0 <
    lam_min) (hlam : ∀ i : Fin n, lam_min ≤ lam i) (xStar x₀ : EuclideanSpace ℝ (Fin n)) : ∃ C ≥ 0,
    ∀ t : ℝ, 1 ≤ t → diagQuadObj lam xStar (singularDampedFlow 3 (diagQuadGrad lam xStar) x₀ t) -
    diagQuadObj lam xStar xStar ≤ C * ‖x₀ - xStar‖ ^ 2 / (t ^ 3 * Real.sqrt lam_min) := by
  obtain ⟨M, _, hJ⟩ := exists_abs_besselJ_one_le_div_sqrt; refine ⟨2 * M ^ 2, by positivity, fun t
    ht ↦ ?_⟩
  have ht0 : 0 < t := (by linarith); have hpos (i : Fin n) : 0 < lam i := hmin.trans_le (hlam i);
    rw [diagQuadObj_singularDampedFlow_three_eq hpos xStar x₀ ht0, EuclideanSpace.real_norm_sq_eq,
    Finset.mul_sum, Finset.sum_div]; refine Finset.sum_le_sum fun i _ ↦ ?_
  have hy : 0 < t * Real.sqrt (lam i) := mul_pos ht0 (Real.sqrt_pos.2 (hpos i))
  have hJi : Real.besselJ 1 (t * Real.sqrt (lam i)) ^ 2 ≤ M ^ 2 / (t * Real.sqrt (lam i)) := by
    have hb := pow_le_pow_left₀ (abs_nonneg _) (hJ _ hy) 2; rwa [sq_abs, div_pow, Real.sq_sqrt
      hy.le] at hb
  calc 2 * (x₀ i - xStar i) ^ 2 / t ^ 2 * Real.besselJ 1 (t * Real.sqrt (lam i)) ^ 2
      ≤ 2 * (x₀ i - xStar i) ^ 2 / t ^ 2 * (M ^ 2 / (t * Real.sqrt (lam i))) :=
        mul_le_mul_of_nonneg_left hJi (by positivity)
    _ = 2 * M ^ 2 * (x₀ - xStar) i ^ 2 / (t ^ 3 * Real.sqrt (lam i)) := by
        simp only [PiLp.sub_apply]; ring
    _ ≤ 2 * M ^ 2 * (x₀ - xStar) i ^ 2 / (t ^ 3 * Real.sqrt lam_min) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hlam i)) (by positivity))

private lemma exists_abs_mul_besselJ_one_sq_sub_cos_sq_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x → |x *
    Real.besselJ 1 x ^ 2 - 2 / Real.pi * Real.cos (Real.hankelPhase 1 x) ^ 2| ≤ C / Real.sqrt x :=
    by
  obtain ⟨C₁, hC₁, hrem⟩ := Real.exists_abs_besselJ_sub_hankelCosApprox_le (ν := 1) (by norm_num)
    1; obtain ⟨M, _, hJ⟩ := exists_abs_besselJ_one_le_div_sqrt
  let K₁ : ℝ := C₁ + Real.sqrt (2 / Real.pi) * |Real.hankelCoeff 1 1|
  let K₂ : ℝ := M + Real.sqrt (2 / Real.pi)
  refine ⟨K₁ * K₂, by positivity, fun x hx ↦ ?_⟩
  have hx0 : 0 < x := (by linarith)
  let ph := Real.hankelPhase 1 x; let c := Real.sqrt (2 / (Real.pi * x)); let A := c * Real.cos ph
  have hA_sq : x * A ^ 2 = 2 / Real.pi * Real.cos ph ^ 2 := by
    dsimp only [A, c]; rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp [hx0.ne',
      Real.pi_pos.ne']
  have hcos1 : Real.hankelCosApprox 1 1 x = A - c * Real.sin ph * Real.hankelCoeff 1 1 * x⁻¹ := by
    rw [Real.hankelCosApprox_def, Real.hankelEvenPoly_def, Real.hankelOddPoly_def,
      Finset.sum_range_one, Finset.sum_range_one]; simp [Real.hankelCoeff_zero, A, c, ph]; ring
  have hsq : c = Real.sqrt (2 / Real.pi) / Real.sqrt x := by
    dsimp only [c]; rw [show 2 / (Real.pi * x) = (2 / Real.pi) / x by ring, Real.sqrt_div
      (by positivity)]
  have hb1 : |Real.besselJ 1 x - Real.hankelCosApprox 1 1 x| ≤ C₁ / (x * Real.sqrt x) := by
    have hr1 := hrem x hx; rw [show -(2 * ((1 : ℕ) : ℝ) + 1 / 2) = -(5 / 2 : ℝ) by norm_num] at hr1
    exact (hr1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx
      (by norm_num : -(5 / 2 : ℝ) ≤ -(3 / 2 : ℝ))) hC₁)).trans_eq (by
        rw [Real.rpow_neg hx0.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx0,
          Real.rpow_one, ← Real.sqrt_eq_rpow, div_eq_mul_inv])
  have hb2 : |c * Real.sin ph * Real.hankelCoeff 1 1 * x⁻¹| ≤ Real.sqrt (2 / Real.pi) *
    |Real.hankelCoeff 1 1| / (x * Real.sqrt x) := by
    rw [hsq, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (inv_nonneg.2
      hx0.le)]; exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)) (abs_nonneg _))
      (inv_nonneg.2 hx0.le)).trans_eq (by field_simp [hx0.ne', (Real.sqrt_pos.2 hx0).ne'])
  have hdiff : |Real.besselJ 1 x - A| ≤ K₁ / (x * Real.sqrt x) := by
    rw [show Real.besselJ 1 x - A = (Real.besselJ 1 x - Real.hankelCosApprox 1 1 x) - (c * Real.sin
      ph * Real.hankelCoeff 1 1 * x⁻¹) by rw [hcos1]; ring]; exact (abs_sub _ _).trans ((add_le_add
      hb1 hb2).trans_eq (by dsimp only [K₁]; ring))
  have hsum_bd : |Real.besselJ 1 x + A| ≤ K₂ / Real.sqrt x := by
    have hA_bd : |A| ≤ Real.sqrt (2 / Real.pi) / Real.sqrt x := by
      dsimp only [A]; rw [hsq, abs_mul, abs_of_nonneg (by positivity)]; exact
        mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
    exact (abs_add_le _ _).trans ((add_le_add (hJ x hx0) hA_bd).trans_eq
      (by dsimp only [K₂]; ring))
  rw [← hA_sq, show x * Real.besselJ 1 x ^ 2 - x * A ^ 2 = x * (Real.besselJ 1 x - A) *
    (Real.besselJ 1 x + A) by ring, abs_mul, abs_mul, abs_of_pos hx0]
  calc x * |Real.besselJ 1 x - A| * |Real.besselJ 1 x + A|
      ≤ x * (K₁ / (x * Real.sqrt x)) * (K₂ / Real.sqrt x) := by gcongr
    _ = K₁ * K₂ / x := by
        field_simp [hx0.ne', (Real.sqrt_pos.2 hx0).ne']; rw [Real.sq_sqrt hx0.le]; ring
    _ ≤ K₁ * K₂ / Real.sqrt x := div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.2 hx0)
        ((le_mul_of_one_le_right (Real.sqrt_nonneg x) (Real.one_le_sqrt.2 hx)).trans_eq
          (Real.mul_self_sqrt hx0.le))

private lemma tendsto_cesaro_mul_besselJ_one_sq_unit : Tendsto (fun R : ℝ ↦ (1 / R) * ∫ y in 0..R,
    y * Real.besselJ 1 y ^ 2) atTop (𝓝 (1 / Real.pi)) := by
  obtain ⟨C, hC, hrem⟩ := exists_abs_mul_besselJ_one_sq_sub_cos_sq_le
  let g₁ : ℝ → ℝ := fun y ↦ y * Real.besselJ ((1 : ℤ) : ℝ) y ^ 2
  let g₂ : ℝ → ℝ := fun y ↦ 2 / Real.pi * Real.cos (Real.hankelPhase 1 y) ^ 2
  let F : ℝ → ℝ := fun y ↦ y / Real.pi + Real.sin (2 * Real.hankelPhase 1 y) / (2 * Real.pi)
  have hph : Continuous (Real.hankelPhase 1) :=
    (by rw [funext (Real.hankelPhase_def 1)]; fun_prop); have hg₁_cont : Continuous g₁ :=
    continuous_id.mul (((Real.continuous_besselJ_int 1).comp continuous_id).pow 2); have hg₂_cont :
    Continuous g₂ := continuous_const.mul ((Real.continuous_cos.comp hph).pow 2)
  have hF_deriv (y : ℝ) : HasDerivAt F (g₂ y) y := by
    have hp : HasDerivAt (fun s : ℝ ↦ 2 * Real.hankelPhase 1 s) 2 y := by
      rw [show (fun s : ℝ ↦ 2 * Real.hankelPhase 1 s) = fun s ↦ 2 * s - 3 * Real.pi / 2 from funext
        fun s ↦ by rw [Real.hankelPhase_def]; ring]; simpa [mul_one] using ((hasDerivAt_id'
        y).const_mul 2).sub_const (3 * Real.pi / 2)
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.sin (2 * Real.hankelPhase 1 s) / (2 * Real.pi))
      (Real.cos (2 * Real.hankelPhase 1 y) / Real.pi) y := (hp.sin.div_const (2 *
      Real.pi)).congr_deriv (by field_simp [Real.pi_pos.ne'])
    refine ((by simpa using (hasDerivAt_id' y).div_const Real.pi :
      HasDerivAt (fun s : ℝ ↦ s / Real.pi) (1 / Real.pi) y).add h2).congr_deriv ?_
    dsimp only [g₂]; rw [Real.cos_two_mul]; ring
  let I₀ : ℝ := ∫ y in 0..1, g₁ y; let K₀ : ℝ := |I₀| + |F 1| + 1
  have hlim0 : Tendsto (fun R : ℝ ↦ K₀ * R⁻¹ + 2 * C * (Real.sqrt R)⁻¹) atTop (𝓝 0) := by
    simpa [mul_zero, add_zero] using (tendsto_inv_atTop_zero.const_mul K₀).add
      ((tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).const_mul (2 * C))
  have htot : Tendsto (fun R : ℝ ↦ (1 / R) * ∫ y in 0..R, g₁ y) atTop (𝓝 (1 / Real.pi)) := by
    rw [← tendsto_sub_nhds_zero_iff]; refine squeeze_zero_norm' ?_ hlim0; filter_upwards
      [eventually_ge_atTop (1 : ℝ)] with R hR; have hR0 : 0 < R := (by linarith)
    let Δ : ℝ := ∫ y in 1..R, (g₁ y - g₂ y)
    have hint_g₂ : (∫ y in 1..R, g₂ y) = F R - F 1 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hF_deriv y)
      (hg₂_cont.intervalIntegrable 1 R)
    have hsplit : (∫ y in 0..R, g₁ y) = I₀ + (F R - F 1) + Δ := by
      have h12 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hg₁_cont.intervalIntegrable 0 1) (hg₁_cont.intervalIntegrable 1 R)).symm; have hsub :=
        intervalIntegral.integral_sub (μ := volume) (hg₁_cont.intervalIntegrable 1 R)
        (hg₂_cont.intervalIntegrable 1 R); dsimp only [I₀, Δ]; linarith
    have hint_le : |Δ| ≤ 2 * C * Real.sqrt R := by
      have hmono : |Δ| ≤ ∫ y in 1..R, C / Real.sqrt y :=
        (intervalIntegral.abs_integral_le_integral_abs hR).trans <|
          intervalIntegral.integral_mono_on hR ((hg₁_cont.sub hg₂_cont).abs.intervalIntegrable 1 R)
            ((continuousOn_const.div Real.continuous_sqrt.continuousOn fun _ hy ↦
              (Real.sqrt_pos.2 (by linarith [hy.1])).ne').intervalIntegrable_of_Icc hR)
            fun y hy ↦ by simpa [g₁, g₂] using hrem y hy.1
      have hd : ∀ y ∈ uIcc 1 R,
          HasDerivAt (fun s : ℝ ↦ 2 * C * Real.sqrt s) (C / Real.sqrt y) y := fun y hy ↦ by
        rw [uIcc_of_le hR] at hy; have hy0 : 0 < y := by linarith [hy.1]
        exact ((Real.hasDerivAt_sqrt hy0.ne').const_mul (2 * C)).congr_deriv
          (by field_simp [(Real.sqrt_pos.2 hy0).ne'])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((continuousOn_const.div
        Real.continuous_sqrt.continuousOn fun _ hy ↦ (Real.sqrt_pos.2
        (by rw [uIcc_of_le hR] at hy; linarith [hy.1])).ne').intervalIntegrable), Real.sqrt_one]
        at hmono; nlinarith
    have hsin_le : |Real.sin (2 * Real.hankelPhase 1 R) / (2 * Real.pi)| ≤ 1 := by
      rw [abs_div, abs_of_pos (mul_pos two_pos Real.pi_pos)]; exact (div_le_one (mul_pos two_pos
        Real.pi_pos)).2 ((Real.abs_sin_le_one _).trans (by linarith [Real.two_le_pi]))
    rw [Real.norm_eq_abs, show (1 / R) * (∫ y in 0..R, g₁ y) - 1 / Real.pi = (I₀ - F 1 + Real.sin
      (2 * Real.hankelPhase 1 R) / (2 * Real.pi)) * R⁻¹ + R⁻¹ * Δ
      by rw [hsplit]; dsimp only [F]; field_simp [hR0.ne', Real.pi_pos.ne']; ring]
    have h1_le : |(I₀ - F 1 + Real.sin (2 * Real.hankelPhase 1 R) / (2 * Real.pi)) * R⁻¹| ≤ K₀ *
      R⁻¹ := by
      rw [abs_mul, abs_of_pos (inv_pos.2 hR0)]; have ha1 := abs_add_le (I₀ - F 1) (Real.sin (2 *
        Real.hankelPhase 1 R) / (2 * Real.pi)); have ha2 := abs_sub I₀ (F 1); exact
        mul_le_mul_of_nonneg_right (by dsimp only [K₀]; linarith) (inv_nonneg.2 hR0.le)
    have h2_le : |R⁻¹ * Δ| ≤ 2 * C * (Real.sqrt R)⁻¹ := by
      rw [abs_mul, abs_of_pos (inv_pos.2 hR0)]; exact (mul_le_mul_of_nonneg_left hint_le
        (inv_nonneg.2 hR0.le)).trans_eq
        (by field_simp [hR0.ne', (Real.sqrt_pos.2 hR0).ne']; rw [Real.sq_sqrt hR0.le]; ring)
    exact (abs_add_le _ _).trans (add_le_add h1_le h2_le)
  simpa only [g₁, Int.cast_one] using htot

private lemma tendsto_cesaro_mul_besselJ_one_sq {w : ℝ} (hw : 0 < w) : Tendsto (fun t : ℝ ↦ (1 / t)
    * ∫ u in 0..t, u * Real.besselJ 1 (u * w) ^ 2) atTop (𝓝 (1 / (Real.pi * w))) := by
  have hcomp := (tendsto_cesaro_mul_besselJ_one_sq_unit.comp (Filter.tendsto_id.const_mul_atTop'
    hw)).const_mul w⁻¹; rw [show w⁻¹ * (1 / Real.pi) = 1 / (Real.pi * w)
    by field_simp [hw.ne', Real.pi_pos.ne']] at hcomp; refine hcomp.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht; dsimp only [Function.comp_apply, id_eq];
    have hsub := intervalIntegral.integral_comp_mul_right (fun y : ℝ ↦ y * Real.besselJ 1 y ^ 2)
    hw.ne' (a := 0) (b := t); rw [zero_mul] at hsub
  rw [show (∫ u in 0..t, u * Real.besselJ 1 (u * w) ^ 2) =
      w⁻¹ * ∫ u in 0..t, (u * w) * Real.besselJ 1 (u * w) ^ 2 by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by field_simp [hw.ne'], hsub, smul_eq_mul]
  field_simp [hw.ne', ht.ne']

/-- Exact Hankel Cesàro limit along `singularDampedFlow 3` for separable quadratics. -/
theorem tendsto_cesaro_cube_mul_diagQuadObj_sub {n : ℕ} {lam : Fin n → ℝ} (hlam : ∀ i : Fin n, 0 <
    lam i) (xStar x₀ : EuclideanSpace ℝ (Fin n)) : Tendsto (fun t : ℝ ↦ (1 / t) * ∫ u in 0..t, u ^
    3 * (diagQuadObj lam xStar (singularDampedFlow 3 (diagQuadGrad lam xStar) x₀ u) - diagQuadObj
    lam xStar xStar)) atTop (𝓝 (∑ i : Fin n, 2 * (x₀ i - xStar i) ^ 2 / (Real.pi * Real.sqrt (lam
    i)))) := by
  have hterm (i : Fin n) : Tendsto (fun t : ℝ ↦ 2 * (x₀ i - xStar i) ^ 2 * ((1 / t) * ∫ u in 0..t,
    u * Real.besselJ 1 (u * Real.sqrt (lam i)) ^ 2)) atTop (𝓝 (2 * (x₀ i - xStar i) ^ 2 / (Real.pi
    * Real.sqrt (lam i)))) := by
    have hc := (tendsto_cesaro_mul_besselJ_one_sq (Real.sqrt_pos.2 (hlam i))).const_mul (2 * (x₀ i
      - xStar i) ^ 2); rwa [mul_one_div] at hc
  have hsum : Tendsto (fun t : ℝ ↦ ∑ i : Fin n, 2 * (x₀ i - xStar i) ^ 2 *
      ((1 / t) * ∫ u in 0..t, u * Real.besselJ 1 (u * Real.sqrt (lam i)) ^ 2)) atTop
      (𝓝 (∑ i : Fin n, 2 * (x₀ i - xStar i) ^ 2 / (Real.pi * Real.sqrt (lam i)))) :=
    Finset.univ.induction_on (by simp) fun i s hi ih ↦ by
      simpa [Finset.sum_insert hi] using (hterm i).add ih
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  let f (i : Fin n) (u : ℝ) : ℝ := 2 * (x₀ i - xStar i) ^ 2 * (u * Real.besselJ ((1 : ℤ) : ℝ) (u *
    Real.sqrt (lam i)) ^ 2)
  have hpoint : EqOn (fun u : ℝ ↦ u ^ 3 * (diagQuadObj lam xStar
        (singularDampedFlow 3 (diagQuadGrad lam xStar) x₀ u) - diagQuadObj lam xStar xStar))
      (fun u : ℝ ↦ ∑ i : Fin n, f i u) (uIcc 0 t) := fun u hu ↦ by
    rw [uIcc_of_le ht.le] at hu; dsimp only [f]
    rcases hu.1.eq_or_lt with rfl | hu_pos
    · simp
    · rw [diagQuadObj_singularDampedFlow_three_eq hlam xStar x₀ hu_pos, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Int.cast_one]; field_simp [hu_pos.ne']
  have hfi (i : Fin n) : IntervalIntegrable (f i) volume 0 t :=
    (continuous_const.mul (continuous_id.mul (((Real.continuous_besselJ_int 1).comp
      (continuous_id.mul continuous_const)).pow 2))).intervalIntegrable 0 t
  have hint_sum : ∀ s : Finset (Fin n),
      (∫ u in 0..t, ∑ i ∈ s, f i u) = ∑ i ∈ s, ∫ u in 0..t, f i u := fun s ↦
    s.induction_on (by simp) fun i s hi ih ↦ by
      have hs_int : IntervalIntegrable (fun u ↦ ∑ j ∈ s, f j u) volume 0 t :=
        s.induction_on IntervalIntegrable.zero fun j s' hj ih' ↦ by
          simpa only [Finset.sum_insert hj] using (hfi j).add ih'
      simp only [Finset.sum_insert hi]
      rw [intervalIntegral.integral_add (hfi i) hs_int, ih]
  change (∑ i : Fin n, 2 * (x₀ i - xStar i) ^ 2 * ((1 / t) * ∫ u in 0..t, u * Real.besselJ 1 (u *
    Real.sqrt (lam i)) ^ 2)) = (1 / t) * ∫ u in 0..t, u ^ 3 * (diagQuadObj lam xStar
    (singularDampedFlow 3 (diagQuadGrad lam xStar) x₀ u) - diagQuadObj lam xStar xStar)
  rw [intervalIntegral.integral_congr hpoint, hint_sum Finset.univ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [f]; rw [intervalIntegral.integral_const_mul]; simp only [Int.cast_one]; ring

/-- Spectral lower bound on the Hankel Cesàro limit when `∀ i, 0 < lam i ∧ lam i ≤ L`. -/
theorem norm_sq_div_sqrt_le_sum_diagQuad_cesaro {n : ℕ} {lam : Fin n → ℝ} {L : ℝ} (hlam : ∀ i : Fin
    n, 0 < lam i ∧ lam i ≤ L) (xStar x₀ : EuclideanSpace ℝ (Fin n)) : 2 * ‖x₀ - xStar‖ ^ 2 /
    (Real.pi * Real.sqrt L) ≤ ∑ i : Fin n, 2 * (x₀ i - xStar i) ^ 2 / (Real.pi * Real.sqrt (lam i))
    := by
  rcases Nat.eq_zero_or_pos n with rfl | _
  · simp [EuclideanSpace.real_norm_sq_eq]
  · rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [PiLp.sub_apply]
    exact div_le_div_of_nonneg_left (by positivity) (mul_pos Real.pi_pos (Real.sqrt_pos.2 (hlam
      i).1)) (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hlam i).2) Real.pi_pos.le)

/-- Frequent-oscillation `limsup` lower bound along `singularDampedFlow 3`. -/
theorem exists_ge_cube_mul_diagQuadObj_sub_ge {n : ℕ} {lam : Fin n → ℝ} {L : ℝ} (hlam : ∀ i : Fin
    n, 0 < lam i ∧ lam i ≤ L) (xStar x₀ : EuclideanSpace ℝ (Fin n)) {ε T : ℝ} (hε : 0 < ε) (hT : 0
    < T) : ∃ t : ℝ, T ≤ t ∧ 2 * ‖x₀ - xStar‖ ^ 2 / (Real.pi * Real.sqrt L) - ε ≤ t ^ 3 *
    (diagQuadObj lam xStar (singularDampedFlow 3 (diagQuadGrad lam xStar) x₀ t) - diagQuadObj lam
    xStar xStar) := by
  by_contra! hlt
  let h : ℝ → ℝ := fun u ↦ u ^ 3 * (diagQuadObj lam xStar (singularDampedFlow 3 (diagQuadGrad lam
    xStar) x₀ u) - diagQuadObj lam xStar xStar)
  let S : ℝ := ∑ i : Fin n, 2 * (x₀ i - xStar i) ^ 2 / (Real.pi * Real.sqrt (lam i))
  have hBS := norm_sq_div_sqrt_le_sum_diagQuad_cesaro hlam xStar x₀
  have hh_cont : ContinuousOn h (Ici 0) := by
    let Lsum : ℝ := ∑ k : Fin n, lam k
    have hLsum : 0 ≤ Lsum := Finset.sum_nonneg fun i _ ↦ (hlam i).1.le; have hbd (i : Fin n) : |lam
      i| ≤ Lsum := (abs_of_nonneg (hlam i).1.le).trans_le (Finset.single_le_sum (f := fun k ↦ lam
      k) (fun k _ ↦ (hlam k).1.le) (Finset.mem_univ i)); have hsol :=
      isSingularDampedGradSol_singularDampedFlow (r := 3) (by norm_num) hLsum
      (norm_diagQuadGrad_sub_le hLsum hbd xStar) x₀; have hf_cont : Continuous (diagQuadObj lam
      xStar) := continuous_iff_continuousAt.2 fun x ↦ (hasGradientAt_diagQuadObj lam xStar
      x).hasFDerivAt.continuousAt; exact (continuousOn_pow 3).mul ((hf_cont.comp_continuousOn
      hsol.continuousOn_pos).sub continuousOn_const)
  let IT : ℝ := ∫ u in 0..T, h u
  have hub : ∀ᶠ t in atTop, (1 / t) * (∫ u in 0..t, h u) ≤ (IT - T * (S - ε)) * t⁻¹ + (S - ε) := by
    filter_upwards [eventually_ge_atTop T] with t ht; have ht0 : 0 < t := hT.trans_le ht; have
      hsplit : (∫ u in 0..t, h u) = IT + ∫ u in T..t, h u :=
      (intervalIntegral.integral_add_adjacent_intervals (hh_cont.mono
      (by rw [uIcc_of_le hT.le]; exact Icc_subset_Ici_self)).intervalIntegrable (hh_cont.mono
      (by rw [uIcc_of_le ht]; exact fun _ hs ↦ hT.le.trans hs.1)).intervalIntegrable).symm
    have hTt : (∫ u in T..t, h u) ≤ (t - T) * (S - ε) := by
      rw [← show (∫ _ in T..t, (S - ε)) = (t - T) * (S - ε) by simp; ring]; exact
        intervalIntegral.integral_mono_on ht ((hh_cont.mono fun _ (hs : _ ∈ Icc T t) ↦ hT.le.trans
        hs.1).intervalIntegrable_of_Icc ht) (continuous_const.intervalIntegrable T t) fun u hu ↦
        (hlt u hu.1).le.trans (by linarith)
    calc (1 / t) * (∫ u in 0..t, h u) ≤ (1 / t) * (IT + (t - T) * (S - ε)) :=
          mul_le_mul_of_nonneg_left (by linarith [hsplit]) (by positivity)
      _ = (IT - T * (S - ε)) * t⁻¹ + (S - ε) := by field_simp [ht0.ne']; ring
  linarith [le_of_tendsto_of_tendsto
    (tendsto_cesaro_cube_mul_diagQuadObj_sub (fun i ↦ (hlam i).1) xStar x₀)
    (by simpa [mul_zero, zero_add] using
      (tendsto_inv_atTop_zero.const_mul (IT - T * (S - ε))).add_const (S - ε)) hub]

/-! ### 3. Bessel `J_1` Zero Upper Bound and Strict Monotonicity of Gaps -/

private lemma deriv_nonpos_of_nonneg_Ioo {f : ℝ → ℝ} {a b d : ℝ} (hab : a < b) (hd : HasDerivAt f d
    b) (hfb : f b = 0) (hf : ∀ x ∈ Ioo a b, 0 ≤ f x) : d ≤ 0 := by
  refine le_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.1 hd).1 ?_
  filter_upwards [Ioo_mem_nhdsLT hab] with x hx; rw [slope_def_field, hfb, sub_zero]; exact
    div_nonpos_of_nonneg_of_nonpos (hf x hx) (sub_nonpos.2 hx.2.le)

private lemma deriv_nonneg_of_nonneg_Ioo {f : ℝ → ℝ} {a b d : ℝ} (hab : a < b) (hd : HasDerivAt f d
    a) (hfa : f a = 0) (hf : ∀ x ∈ Ioo a b, 0 ≤ f x) : 0 ≤ d := by
  refine ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.1 hd).2 ?_
  filter_upwards [Ioo_mem_nhdsGT hab] with x hx; rw [slope_def_field, hfa, sub_zero]; exact
    div_nonneg (hf x hx) (sub_nonneg.2 hx.1.le)

private lemma exists_sign_pos_on_Ioo {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hcont : ContinuousOn f
    (Icc a b)) (hne : ∀ t ∈ Ioo a b, f t ≠ 0) : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ (∀ t ∈ Ioo a b, 0 < s *
    f t) ∧ 0 ≤ s * f a ∧ 0 ≤ s * f b := by
  let s : ℝ := if 0 < f ((a + b) / 2) then 1 else -1
  have hs_or : s = 1 ∨ s = -1 := (by dsimp only [s]; split_ifs <;> simp)
  have hs_ne : s ≠ 0 := (by rcases hs_or with h | h <;> simp [h])
  have hmid : 0 < s * f ((a + b) / 2) := by
    have hm := hne ((a + b) / 2) ⟨by linarith, by linarith⟩
    dsimp only [s]; split_ifs with h
    · simpa using h
    · linarith [lt_of_le_of_ne (not_lt.1 h) hm]
  have hs_pos (t : ℝ) (ht : t ∈ Ioo a b) : 0 < s * f t := by
    by_contra! hnp; obtain ⟨c, hc, hfc⟩ := isPreconnected_Ioo.intermediate_value ht ⟨by linarith,
      by linarith⟩ (continuousOn_const.mul (hcont.mono Ioo_subset_Icc_self)) ⟨hnp, hmid.le⟩; exact
      hne c hc ((mul_eq_zero.1 hfc).resolve_left hs_ne)
  have hne_a : (𝓝[Ioo a b] a).NeBot := mem_closure_iff_nhdsWithin_neBot.1
    (by rw [closure_Ioo hab.ne]; exact left_mem_Icc.2 hab.le); have hne_b : (𝓝[Ioo a b] b).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_Ioo hab.ne]; exact right_mem_Icc.2 hab.le);
    exact ⟨s, hs_or, hs_pos, le_of_tendsto_of_tendsto tendsto_const_nhds (((continuousOn_const.mul
    hcont) a (left_mem_Icc.2 hab.le)).mono Ioo_subset_Icc_self).tendsto
    (eventually_nhdsWithin_of_forall fun t ht ↦ (hs_pos t ht).le), le_of_tendsto_of_tendsto
    tendsto_const_nhds (((continuousOn_const.mul hcont) b (right_mem_Icc.2 hab.le)).mono
    Ioo_subset_Icc_self).tendsto (eventually_nhdsWithin_of_forall fun t ht ↦ (hs_pos t ht).le)⟩

private lemma besselJNatZero_one_zero : Real.besselJNatZero 1 0 = 0 :=
  by rw [← Real.besselJOrderZero_natCast, Real.besselJOrderZero_zero]

private lemma besselJNatZero_one_succ_le_of_eq_zero {m : ℕ} {r : ℝ} (hgt : Real.besselJNatZero 1 m
    < r) (hz : Real.besselJ 1 r = 0) : Real.besselJNatZero 1 (m + 1) ≤ r := by
  rw [← Real.besselJOrderZero_natCast, Real.besselJOrderZero_succ]; refine csInf_le
    ⟨Real.besselJOrderZero ((1 : ℕ) : ℝ) m, fun _ hy ↦ hy.1.le⟩ ?_
  rw [Real.besselJOrderZero_natCast, Nat.cast_one]; exact ⟨hgt, hz⟩

private lemma besselJ_one_pos_of_lt_first {r : ℝ} (hr0 : 0 < r) (hr1 : r < Real.besselJNatZero 1 1)
    : 0 < Real.besselJ 1 r := by
  rw [Real.besselJ_eq_rpow_mul_besselJOrderReduced, Real.rpow_one]; refine mul_pos (half_pos hr0)
    ?_
  by_contra! hle
  let f : ℝ → ℝ := fun y ↦ Real.besselJOrderReduced 1 (y ^ 2)
  have hf0 : 0 < f 0 := by
    dsimp only [f]; rw [zero_pow two_ne_zero, Real.besselJOrderReduced_zero]; exact inv_pos.2
      (Real.Gamma_pos_of_pos (by norm_num))
  obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' hr0.le (show Continuous f from
    (Real.contDiff_besselJOrderReduced 1).continuous.comp (continuous_pow 2)).continuousOn ⟨hle,
    hf0.le⟩
  rcases hc.1.eq_or_lt with rfl | hc_pos
  · exact hf0.ne' hfc
  · have hzc : Real.besselJ 1 c = 0 := by
      rw [Real.besselJ_eq_rpow_mul_besselJOrderReduced]; change (c / 2) ^ (1 : ℝ) * f c = 0; rw
        [hfc, mul_zero]
    linarith [hc.2, besselJNatZero_one_succ_le_of_eq_zero (by rwa [besselJNatZero_one_zero]) hzc]

private lemma besselJ_one_upper_neg : Real.besselJ 1 3.83174 < 0 := by
  let x₀ : ℝ := 3.83174
  let t : ℕ → ℝ := fun j ↦ (-1 : ℝ) ^ j * (x₀ / 2) ^ (2 * j + 1) / ((j ! : ℝ) * ((j + 1)! : ℝ))
  have hsum : HasSum t (Real.besselJ 1 x₀) :=
    (by simpa [t] using Real.hasSum_besselJ_natCast 1 x₀); have hs9 : ∑ j ∈ Finset.range 9, t j < 0
    := (by norm_num [t, x₀, Finset.sum_range_succ, Nat.factorial]); have htail : HasSum (fun k : ℕ
    ↦ t (k + 9)) (Real.besselJ 1 x₀ - ∑ j ∈ Finset.range 9, t j) := (hasSum_nat_add_iff' 9).mpr
    hsum
  have hse : Summable (fun k : ℕ ↦ t (2 * k + 9)) :=
    htail.summable.comp_injective fun _ _ h ↦ by omega
  have hso : Summable (fun k : ℕ ↦ t (2 * k + 1 + 9)) :=
    htail.summable.comp_injective fun _ _ h ↦ by omega
  have hpair (k : ℕ) : t (2 * k + 9) + t (2 * k + 1 + 9) ≤ 0 := by
    set m : ℕ := 2 * k + 9
    have hm_odd : (-1 : ℝ) ^ m = -1 := by
      dsimp only [m]; rw [show 2 * k + 9 = 2 * (k + 4) + 1 by omega, pow_add, pow_mul]; norm_num
    have hm_even : (-1 : ℝ) ^ (m + 1) = 1 := (by rw [pow_succ, hm_odd]; norm_num); have hpow : (x₀
      / 2) ^ (2 * (m + 1) + 1) = (x₀ / 2) ^ (2 * m + 1) * (x₀ / 2) ^ 2 :=
      (by rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, pow_add]); have hfac1 : (((m + 1)! :
      ℝ)) = ((m + 1 : ℕ) : ℝ) * (m ! : ℝ) := (by exact_mod_cast Nat.factorial_succ m); have hfac2 :
      (((m + 1 + 1)! : ℝ)) = ((m + 2 : ℕ) : ℝ) * ((m + 1)! : ℝ) :=
      (by exact_mod_cast Nat.factorial_succ (m + 1))
    rw [show t m + t (m + 1) = -((x₀ / 2) ^ (2 * m + 1) / ((m ! : ℝ) * ((m + 1)! : ℝ))) *
        (1 - (x₀ / 2) ^ 2 / (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ))) by
      dsimp only [t]; rw [hm_odd, hm_even, hpow, hfac2]; nth_rw 3 [hfac1]
      field_simp [(by positivity : (m ! : ℝ) ≠ 0), (by positivity : (((m + 1)! : ℝ)) ≠ 0),
        (by positivity : ((m + 1 : ℕ) : ℝ) ≠ 0), (by positivity : ((m + 2 : ℕ) : ℝ) ≠ 0)]; ring]
    have hx_pos : 0 < x₀ / 2 := (by norm_num [x₀]); have hm1 : (10 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) :=
      (by exact_mod_cast (by omega : 10 ≤ m + 1)); have hm2 : (11 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) :=
      (by exact_mod_cast (by omega : 11 ≤ m + 2)); refine mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.2 (by positivity)) (sub_nonneg.2 ?_)
    rw [div_le_one (by nlinarith)]; nlinarith [show (x₀ / 2) ^ 2 ≤ 4 by norm_num [x₀]]
  have htail_le : Real.besselJ 1 x₀ - ∑ j ∈ Finset.range 9, t j ≤ 0 := by
    rw [← htail.tsum_eq, ← tsum_even_add_odd hse hso, ← hse.tsum_add hso]; simpa using (hse.add
      hso).tsum_le_tsum hpair summable_zero
  change Real.besselJ 1 x₀ < 0; linarith

/-- Strict numerical upper bound `j_{1, 1} < 3.83174` on the first positive zero of `J_1`. -/
theorem besselJNatZero_one_one_lt : Real.besselJNatZero 1 1 < 3.83174 := by
  have hlow := Real.two_mul_sqrt_lt_besselJOrderZero_one (ν := ((1 : ℕ) : ℝ)) (by norm_num); rw
    [Real.besselJOrderZero_natCast, Nat.cast_one, show (1 : ℝ) + 1 = 2 by norm_num] at hlow; have
    hs2 : (1 : ℝ) < Real.sqrt 2 :=
    (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)); have hj1_pos :=
    besselJ_one_pos_of_lt_first one_pos (by linarith); obtain ⟨c, hc, hfc⟩ :=
    intermediate_value_Icc' (by norm_num)
    (by simpa using (Real.continuous_besselJ_int 1).continuousOn) ⟨besselJ_one_upper_neg.le,
    hj1_pos.le⟩; exact (besselJNatZero_one_succ_le_of_eq_zero (m := 0)
    (by rw [besselJNatZero_one_zero]; linarith [hc.1]) hfc).trans_lt (lt_of_le_of_ne hc.2 fun h ↦
    by subst h; linarith [besselJ_one_upper_neg])

/-- Twice the first positive zero of `J_1` satisfies `2 * j_{1, 1} < 7.6635`. -/
theorem two_mul_besselJNatZero_one_one_lt : 2 * Real.besselJNatZero 1 1 < 7.6635 :=
  by linarith [besselJNatZero_one_one_lt]

private lemma contDiff_besselJ_one : ContDiff ℝ ∞ (Real.besselJ 1) :=
  by simpa using Real.contDiff_besselJ_int 1

private def besselLiouville (y : ℝ) : ℝ := Real.sqrt y * Real.besselJ 1 y

private def besselLiouvilleDerivExt (y : ℝ) : ℝ := Real.sqrt y / 4 * Real.besselJOrderReduced 1 (y
  ^ 2) + Real.sqrt y * deriv (Real.besselJ 1) y

private lemma hasDerivAt_besselLiouville {y : ℝ} (hy : 0 < y) : HasDerivAt besselLiouville
    (besselLiouvilleDerivExt y) y := by
  refine ((Real.hasDerivAt_sqrt hy.ne').mul (contDiff_besselJ_one.differentiable (by decide)
    y).hasDerivAt).congr_deriv ?_
  dsimp only [besselLiouvilleDerivExt]; rw [Real.besselJ_eq_rpow_mul_besselJOrderReduced 1 y,
    Real.rpow_one]; field_simp [(Real.sqrt_pos.2 hy).ne']; rw [Real.sq_sqrt hy.le]; ring

private lemma hasDerivAt_besselLiouvilleDerivExt {y : ℝ} (hy : 0 < y) : HasDerivAt
    besselLiouvilleDerivExt (-((1 - 3 / (4 * y ^ 2)) * besselLiouville y)) y := by
  have hd1 := ((Real.hasDerivAt_sqrt hy.ne').div_const 4).mul (((Real.contDiff_besselJOrderReduced
    1).differentiable (by decide) (y ^ 2)).hasDerivAt.comp y (hasDerivAt_pow 2 y))
  have hdJ' : DifferentiableAt ℝ (deriv (Real.besselJ 1)) y := by
    simpa using (contDiff_besselJ_one.of_le
      (by decide : (2 : ℕ∞) ≤ ∞)).differentiable_iteratedDeriv 1 (by norm_num) y
  have hd_diff : DifferentiableAt ℝ besselLiouvilleDerivExt y := (hd1.add ((Real.hasDerivAt_sqrt
    hy.ne').mul hdJ'.hasDerivAt)).differentiableAt.congr_of_eventuallyEq (Eventually.of_forall
    fun _ ↦ rfl)
  have hev : besselLiouvilleDerivExt =ᶠ[𝓝 y] deriv besselLiouville := by
    filter_upwards [Ioi_mem_nhds hy] with s hs using (hasDerivAt_besselLiouville hs).deriv.symm
  have hode := Real.sqrt_mul_besselJ_liouville_ode 1 hy; rw [iteratedDeriv_succ, iteratedDeriv_one,
    show 4 * (1 : ℝ) ^ 2 - 1 = 3 by norm_num] at hode; have hd2 : deriv besselLiouvilleDerivExt y =
    -((1 - 3 / (4 * y ^ 2)) * besselLiouville y) :=
    (by rw [hev.deriv_eq]; unfold besselLiouville at *; linarith); exact hd2 ▸ hd_diff.hasDerivAt

private lemma hasDerivAt_shifted_besselLiouville (a : ℝ) {t : ℝ} (hy : 0 < t + a) : HasDerivAt (fun
    s ↦ besselLiouville (s + a)) (besselLiouvilleDerivExt (t + a)) t := by
  simpa [Function.comp_def, mul_one] using (hasDerivAt_besselLiouville hy).comp t ((hasDerivAt_id'
    t).add_const a)

private lemma hasDerivAt_shifted_besselLiouvilleDerivExt (a : ℝ) {t : ℝ} (hy : 0 < t + a) :
    HasDerivAt (fun s ↦ besselLiouvilleDerivExt (s + a)) (-((1 - 3 / (4 * (t + a) ^ 2)) *
    besselLiouville (t + a))) t := by
  simpa [Function.comp_def, mul_one] using (hasDerivAt_besselLiouvilleDerivExt hy).comp t
    ((hasDerivAt_id' t).add_const a)

private lemma isSturmLiouvilleSolOn_shifted_besselLiouville {a : ℝ} {S : Set ℝ} (hS : ∀ t ∈ S, 0 <
    t + a) : ODE.IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun t ↦ 1 - 3 / (4 * (t + a) ^ 2)) (fun t ↦
    besselLiouville (t + a)) (fun t ↦ besselLiouvilleDerivExt (t + a)) S := by
  rw [ODE.isSturmLiouvilleSolOn_iff]; exact fun t ht ↦ ⟨one_pos,
    ((hasDerivAt_shifted_besselLiouville a (hS t ht)).congr_deriv (div_one
    _).symm).hasDerivWithinAt, (hasDerivAt_shifted_besselLiouvilleDerivExt a (hS t
    ht)).hasDerivWithinAt⟩

private lemma besselLiouville_besselJNatZero {m : ℕ} (hm : 1 ≤ m) : besselLiouville
    (Real.besselJNatZero 1 m) = 0 := by
  have h := Real.besselJ_besselJOrderZero (ν := ((1 : ℕ) : ℝ)) (by norm_num) hm; rw
    [Real.besselJOrderZero_natCast, Nat.cast_one] at h; simp [besselLiouville, h]

private lemma besselLiouville_ne_zero_mem_Ioo {m : ℕ} (hm : 1 ≤ m) {y : ℝ} (hy : y ∈ Ioo
  (Real.besselJNatZero 1 m) (Real.besselJNatZero 1 (m + 1))) : besselLiouville y ≠ 0 := mul_ne_zero
  (Real.sqrt_pos.2 ((Real.besselJNatZero_pos 1 hm).trans hy.1)).ne' fun hz ↦ hy.2.not_ge
  (besselJNatZero_one_succ_le_of_eq_zero hy.1 hz)

private lemma continuousOn_besselPotential {a δ : ℝ} (hp : ∀ t ∈ Icc 0 δ, 0 < t + a) : ContinuousOn
    (fun t : ℝ ↦ 1 - 3 / (4 * (t + a) ^ 2)) (Icc 0 δ) :=
  continuousOn_const.sub (continuousOn_const.div
    (continuousOn_const.mul ((continuousOn_id.add continuousOn_const).pow 2))
    fun t ht ↦ by have hpt := hp t ht; positivity)

/-- Strict lower bound `π < j_{1, m + 1} - j_{1, m}` for all positive zeros of `J_1` (`m ≥ 1`). -/
theorem pi_lt_besselJNatZero_one_succ_sub {m : ℕ} (hm : 1 ≤ m) : Real.pi < Real.besselJNatZero 1 (m
    + 1) - Real.besselJNatZero 1 m := by
  set a₁ := Real.besselJNatZero 1 m; set δ := Real.besselJNatZero 1 (m + 1) - a₁; have ha₁ : 0 < a₁
    := Real.besselJNatZero_pos 1 hm; have hδ : 0 < δ := sub_pos.2 (Real.strictMono_besselJNatZero 1
    (Nat.lt_succ_self m))
  have hp : ∀ t ∈ Icc 0 δ, 0 < t + a₁ := fun _ ht ↦ by linarith [ht.1]
  obtain ⟨t₀, ht₀, hsin⟩ := ODE.exists_mem_Ioo_eq_zero_of_lt_q hδ
    continuousOn_const (continuousOn_besselPotential hp) continuousOn_const continuousOn_const
    (fun _ _ ↦ le_rfl)
    (fun t ht ↦ by have hpt := hp t ht; linarith [show 0 < 3 / (4 * (t + a₁) ^ 2) by positivity])
    (isSturmLiouvilleSolOn_shifted_besselLiouville hp) (ODE.isSturmLiouvilleSolOn_sin_cos (Icc 0 δ))
    (by rw [zero_add]; exact besselLiouville_besselJNatZero hm)
    (by rw [sub_add_cancel]; exact besselLiouville_besselJNatZero (by omega))
    ⟨δ / 2, ⟨by linarith, by linarith⟩, by
      have hp0 : 0 < δ / 2 + a₁ := (by linarith)
      linarith [show 0 < 3 / (4 * (δ / 2 + a₁) ^ 2) by positivity],
      besselLiouville_ne_zero_mem_Ioo hm ⟨by linarith, by dsimp only [δ]; linarith⟩⟩
  by_contra! hle_pi
  exact (Real.sin_pos_of_pos_of_lt_pi ht₀.1 (ht₀.2.trans_le hle_pi)).ne' hsin

/-- Strict decrease of consecutive gaps `j_{1, m + 2} - j_{1, m + 1} < j_{1, m + 1} - j_{1, m}`. -/
theorem besselJNatZero_one_gap_strictAnti {m : ℕ} (hm : 1 ≤ m) : Real.besselJNatZero 1 (m + 2) -
    Real.besselJNatZero 1 (m + 1) < Real.besselJNatZero 1 (m + 1) - Real.besselJNatZero 1 m := by
  set a₁ := Real.besselJNatZero 1 m; set a₂ := Real.besselJNatZero 1 (m + 1); set δ := a₂ - a₁;
    have ha₁ : 0 < a₁ := Real.besselJNatZero_pos 1 hm; have ha₁₂ : a₁ < a₂ :=
    Real.strictMono_besselJNatZero 1 (Nat.lt_succ_self m); have hδ : 0 < δ := sub_pos.2 ha₁₂
  have hp1 : ∀ t ∈ Icc 0 δ, 0 < t + a₁ := fun _ ht ↦ by linarith [ht.1]
  have hp2 : ∀ t ∈ Icc 0 δ, 0 < t + a₂ := fun _ ht ↦ by linarith [ht.1]
  have hq_lt (t : ℝ) (ht : t ∈ Icc 0 δ) : 1 - 3 / (4 * (t + a₁) ^ 2) < 1 - 3 / (4 * (t + a₂) ^ 2)
    := by
    have hpos1 := hp1 t ht; linarith [div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 3)
      (by positivity) (by nlinarith : 4 * (t + a₁) ^ 2 < 4 * (t + a₂) ^ 2)]
  obtain ⟨t₀, ht₀, hv0⟩ := ODE.exists_mem_Ioo_eq_zero_of_lt_q hδ continuousOn_const
    (continuousOn_besselPotential hp1) continuousOn_const (continuousOn_besselPotential hp2) (fun _
    _ ↦ le_rfl) (fun t ht ↦ (hq_lt t ht).le) (isSturmLiouvilleSolOn_shifted_besselLiouville hp1)
    (isSturmLiouvilleSolOn_shifted_besselLiouville hp2)
    (by rw [zero_add]; exact besselLiouville_besselJNatZero hm)
    (by rw [sub_add_cancel]; exact besselLiouville_besselJNatZero (by omega)) ⟨δ / 2, ⟨by linarith,
    by linarith⟩, hq_lt (δ / 2) ⟨by linarith, by linarith⟩, besselLiouville_ne_zero_mem_Ioo hm ⟨by
    linarith, by dsimp only [δ]; linarith⟩⟩
  have hJ0 : Real.besselJ 1 (t₀ + a₂) = 0 := by
    simpa [besselLiouville] using (mul_eq_zero.1 hv0).resolve_left (Real.sqrt_pos.2
      (by linarith [ht₀.1])).ne'
  linarith [ht₀.2, besselJNatZero_one_succ_le_of_eq_zero (m := m + 1) (by linarith [ht₀.1]) hJ0]

/-- Every consecutive positive-zero gap of `J_1` (`m ≥ 1`) is strictly smaller than `j_{1, 1}`. -/
theorem besselJNatZero_one_succ_sub_lt_first {m : ℕ} (hm : 1 ≤ m) : Real.besselJNatZero 1 (m + 1) -
    Real.besselJNatZero 1 m < Real.besselJNatZero 1 1 := by
  set a₁ := Real.besselJNatZero 1 m; set a₂ := Real.besselJNatZero 1 (m + 1); set b :=
    Real.besselJNatZero 1 1; have ha₁ : 0 < a₁ := Real.besselJNatZero_pos 1 hm; have hb : 0 < b :=
    Real.besselJNatZero_pos 1 le_rfl; by_contra! hle
  let ψ := besselLiouville; let dψ := besselLiouvilleDerivExt
  have hψ : Continuous ψ := Real.continuous_sqrt.mul contDiff_besselJ_one.continuous; have hdψ :
    Continuous dψ := ((Real.continuous_sqrt.div_const 4).mul ((Real.contDiff_besselJOrderReduced
    1).continuous.comp (continuous_pow 2))).add (Real.continuous_sqrt.mul
    ((contDiff_besselJ_one.of_le (by decide : (1 : ℕ∞) ≤ ∞)).continuous_deriv le_rfl)); have hv_pos
    (t : ℝ) (ht : t ∈ Ioo 0 b) : 0 < ψ t := mul_pos (Real.sqrt_pos.2 ht.1)
    (besselJ_one_pos_of_lt_first ht.1 ht.2); have hsh : Continuous (fun t : ℝ ↦ ψ (t + a₁)) :=
    hψ.comp (continuous_id.add continuous_const); obtain ⟨σ, _, hσ_pos, _, hσ_b⟩ :=
    exists_sign_pos_on_Ioo hb hsh.continuousOn fun t ht ↦ besselLiouville_ne_zero_mem_Ioo hm ⟨by
    linarith [ht.1], by linarith [ht.2]⟩
  let W : ℝ → ℝ := fun t ↦ (σ * ψ (t + a₁)) * dψ t - (σ * dψ (t + a₁)) * ψ t
  have hW_strict : StrictMonoOn W (Icc 0 b) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 b) ((((continuous_const.mul hsh).mul hdψ).sub
      ((continuous_const.mul (hdψ.comp (continuous_id.add continuous_const))).mul
      hψ)).continuousOn) fun t ht ↦ ?_
    rw [interior_Icc] at ht; let q (y : ℝ) : ℝ := 1 - 3 / (4 * y ^ 2)
    have hdW : HasDerivAt W ((q (t + a₁) - q t) * (σ * ψ (t + a₁)) * ψ t) t :=
      ((((hasDerivAt_shifted_besselLiouville a₁ (by linarith [ht.1])).const_mul σ).mul
      (hasDerivAt_besselLiouvilleDerivExt ht.1 : HasDerivAt dψ (-(q t * ψ t)) t)).sub
      ((((hasDerivAt_shifted_besselLiouvilleDerivExt a₁ (by linarith [ht.1]) : HasDerivAt _ (-(q (t
      + a₁) * ψ (t + a₁))) t).const_mul σ).mul (hasDerivAt_besselLiouville ht.1)))).congr_deriv
      (by ring); rw [hdW.deriv]
    have hqd : 0 < q (t + a₁) - q t := by
      dsimp only [q]; linarith [div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 3)
        (by have h1 := ht.1; positivity) (by nlinarith [ht.1] : 4 * t ^ 2 < 4 * (t + a₁) ^ 2)]
    exact mul_pos (mul_pos hqd (hσ_pos t ht)) (hv_pos t ht)
  have hW0 : W 0 = 0 := (by simp [W, ψ, dψ, besselLiouville, besselLiouvilleDerivExt]); have
    hWb_pos : 0 < W b := hW0 ▸ hW_strict (left_mem_Icc.2 hb.le) (right_mem_Icc.2 hb.le) hb; have
    hψb : ψ b = 0 := besselLiouville_besselJNatZero le_rfl; have hdψb := deriv_nonpos_of_nonneg_Ioo
    hb (hasDerivAt_besselLiouville hb) hψb fun x hx ↦ (hv_pos x hx).le
  have hWb_np : W b ≤ 0 := by
    dsimp only [W]; rw [hψb, mul_zero, sub_zero]; exact mul_nonpos_of_nonneg_of_nonpos hσ_b hdψb
  linarith

/-! ### 4. Nonlinear 1D Strongly Convex Oscillation Bounds (`r = 3`) -/

/-- Stationary equilibrium theorem on a complete normed space `H` when `g xStar = 0`. -/
theorem singularDampedFlow_stationary {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace H] {r L : ℝ} (hr : 0 < r) (hL : 0 ≤ L) {g : H → H} (hg_lip : ∀ x y : H, ‖g x - g
    y‖ ≤ L * ‖x - y‖) {xStar : H} (hg_star : g xStar = 0) : (∀ t : ℝ, 0 ≤ t → singularDampedFlow r
    g xStar t = xStar) ∧ (∀ t : ℝ, 0 ≤ t → singularDampedVel r g xStar t = 0) := by
  have hsol : IsSingularDampedGradSol r g xStar (fun _ ↦ xStar) (fun _ ↦ 0) := by
    rw [isSingularDampedGradSol_iff]; refine ⟨rfl, rfl, continuousOn_const, continuousOn_const,
      fun t _ ↦ hasDerivWithinAt_const t (Ici 0) xStar, fun _ _ ↦ ⟨differentiableAt_const 0, ?_⟩⟩
    simp [hg_star]
  have heq := eqOn_singularDampedFlow_of_isSingularDampedGradSol hr hL hg_lip hsol; exact ⟨fun _ ht
    ↦ (heq.1 ht).symm, fun _ ht ↦ (heq.2 ht).symm⟩

/-- Degenerate stationary trajectory witness at friction `r = 3` (`x₀ = xStar`). -/
theorem singularDampedFlow_three_stationary {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [CompleteSpace H] {L : ℝ} (hL : 0 ≤ L) {g : H → H} (hg_lip : ∀ x y : H, ‖g x - g y‖ ≤ L * ‖x -
  y‖) {xStar : H} (hg_star : g xStar = 0) {t : ℝ} (ht : 0 ≤ t) : singularDampedFlow 3 g xStar t =
  xStar := (singularDampedFlow_stationary (by norm_num) hL hg_lip hg_star).1 t ht

private lemma vel_ne_zero_of_isSingularDampedGradSol {r L : ℝ} (hr : 0 < r) (hL : 0 ≤ L) {g : ℝ →
    ℝ} (hg_lip : ∀ x y : ℝ, |g x - g y| ≤ L * |x - y|) {xStar x₀ : ℝ} (hg_star : g xStar = 0) (hx₀
    : x₀ ≠ xStar) {X X' : ℝ → ℝ} (hsol : IsSingularDampedGradSol r g x₀ X X') {t₀ : ℝ} (ht₀ : 0 <
    t₀) (hXt₀ : X t₀ = xStar) : X' t₀ ≠ 0 := by
  intro hVt₀
  have hconst_pos (ε : ℝ) (hε : ε ∈ Ioo 0 t₀) : X ε = xStar := by
    have hε0 : 0 < ε := hε.1
    let K : ℝ := 1 + 2 * r / ε + L; let E : ℝ → ℝ := fun s ↦ (X s - xStar) ^ 2 + X' s ^ 2
    let G : ℝ → ℝ := fun s ↦ Real.exp (K * s) * E s
    have hsub : Icc ε t₀ ⊆ Ici 0 := fun _ hs ↦ hε0.le.trans hs.1; have hG_cont : ContinuousOn G
      (Icc ε t₀) := (Real.continuous_exp.comp (continuous_const.mul
      continuous_id)).continuousOn.mul ((((hsol.continuousOn_pos.mono hsub).sub
      continuousOn_const).pow 2).add ((hsol.continuousOn_vel.mono hsub).pow 2))
    have hG_deriv (s : ℝ) (hs : s ∈ Ioo ε t₀) : HasDerivAt G (Real.exp (K * s) * (K * E s + 2 * (X
      s - xStar) * X' s - 2 * X' s * ((r / s) * X' s + g (X s)))) s := by
      have hs0 : 0 < s := hε0.trans hs.1
      have hdE : HasDerivAt E (2 * (X s - xStar) * X' s - 2 * X' s * ((r / s) * X' s + g (X s))) s
        := by
        convert (((hsol.hasDerivAt_pos hs0).sub_const xStar).pow 2).add ((hsol.hasDerivAt_vel
          hs0).pow 2) using 1; simp [smul_eq_mul]; ring
      have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (K * u)) (K * Real.exp (K * s)) s :=
        (((hasDerivAt_id' s).const_mul K).exp).congr_deriv (by ring); exact (hexp.mul
        hdE).congr_deriv (by dsimp only [E]; ring)
    have hmono : MonotoneOn G (Icc ε t₀) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc ε t₀) hG_cont (fun s hs ↦
        by rw [interior_Icc] at hs; exact (hG_deriv s hs).differentiableAt.differentiableWithinAt)
        fun s hs ↦ ?_
      rw [interior_Icc] at hs; rw [(hG_deriv s hs).deriv]; refine mul_nonneg (Real.exp_pos _).le
        ?_; set y := X s - xStar; set v := X' s; have hdiv : r / s ≤ r / ε :=
        div_le_div_of_nonneg_left hr.le hε0 hs.1.le
      have h2 : 2 * v * ((r / s) * v) ≤ (2 * r / ε) * (y ^ 2 + v ^ 2) := by
        calc 2 * v * ((r / s) * v) = 2 * (r / s) * v ^ 2 := by ring
          _ ≤ 2 * (r / ε) * v ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg v)
          _ ≤ (2 * r / ε) * (y ^ 2 + v ^ 2) := by
              rw [show 2 * (r / ε) = 2 * r / ε by ring]; exact mul_le_mul_of_nonneg_left
                (by nlinarith [sq_nonneg y]) (by positivity)
      have hgl : |g (X s)| ≤ L * |y| := (by simpa [hg_star, y] using hg_lip (X s) xStar)
      have h3 : 2 * v * g (X s) ≤ L * (y ^ 2 + v ^ 2) := calc
        2 * v * g (X s) ≤ 2 * (|v| * |g (X s)|) := by
          rw [← abs_mul]; linarith [le_abs_self (v * g (X s))]
        _ ≤ 2 * (|v| * (L * |y|)) := by gcongr
        _ ≤ L * (|y| ^ 2 + |v| ^ 2) := by
          rw [show 2 * (|v| * (L * |y|)) = L * (2 * |y| * |v|) by ring]; exact
            mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (|y| - |v|)]) hL
        _ = L * (y ^ 2 + v ^ 2) := by rw [sq_abs, sq_abs]
      dsimp only [K, E]; nlinarith [sq_nonneg (y + v)]
    have hGt₀ : G t₀ = 0 := (by simp [G, E, hXt₀, hVt₀]); have hE_le : E ε ≤ 0 :=
      nonpos_of_mul_nonpos_right (hGt₀ ▸ hmono (left_mem_Icc.2 hε.2.le) (right_mem_Icc.2 hε.2.le)
      hε.2.le) (Real.exp_pos _); exact sub_eq_zero.1 (sq_eq_zero_iff.1
      (by dsimp only [E] at hE_le; nlinarith [sq_nonneg (X ε - xStar), sq_nonneg (X' ε)]))
  have hneBot : (𝓝[Ioo 0 t₀] (0 : ℝ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1
    (by rw [closure_Ioo ht₀.ne]; exact left_mem_Icc.2 ht₀.le); have hlim1 : Tendsto X (𝓝[Ioo 0 t₀]
    0) (𝓝 x₀) := hsol.init_pos ▸ (hsol.continuousOn_pos 0 self_mem_Ici).tendsto.mono_left
    (nhdsWithin_mono 0 fun _ hx ↦ hx.1.le); have hlim2 : Tendsto X (𝓝[Ioo 0 t₀] 0) (𝓝 xStar) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun ε hε ↦ (hconst_pos ε hε).symm);
    exact hx₀ (tendsto_nhds_unique hlim1 hlim2)
variable {μ L r : ℝ} {g : ℝ → ℝ} {xStar x₀ : ℝ}
/-- Simplicity of positive roots of `singularDampedFlow r g x₀ t = xStar` when `x₀ ≠ xStar`. -/
theorem singularDampedVel_ne_zero_of_eq (hr : 0 < r) (hL : 0 ≤ L) (hg_lip : ∀ x y : ℝ, |g x - g y|
  ≤ L * |x - y|) (hg_star : g xStar = 0) (hx₀ : x₀ ≠ xStar) {t₀ : ℝ} (ht₀ : 0 < t₀) (hXt₀ :
  singularDampedFlow r g x₀ t₀ = xStar) : singularDampedVel r g x₀ t₀ ≠ 0 :=
  vel_ne_zero_of_isSingularDampedGradSol hr hL hg_lip hg_star hx₀
  (isSingularDampedGradSol_singularDampedFlow hr hL (by simpa [Real.norm_eq_abs] using hg_lip) x₀)
  ht₀ hXt₀

private lemma eventually_singularDampedFlow_ne_of_eq (hr : 0 < r) (hL : 0 ≤ L) (hg_lip : ∀ x y : ℝ,
    |g x - g y| ≤ L * |x - y|) (hg_star : g xStar = 0) (hx₀ : x₀ ≠ xStar) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hXt₀ : singularDampedFlow r g x₀ t₀ = xStar) : ∀ᶠ t in 𝓝[≠] t₀, singularDampedFlow r g x₀ t ≠
    xStar := by
  have hsol := isSingularDampedGradSol_singularDampedFlow hr hL
    (by simpa [Real.norm_eq_abs] using hg_lip) x₀; filter_upwards [(hsol.hasDerivAt_pos
    ht₀).tendsto_slope.eventually (eventually_ne_nhds (singularDampedVel_ne_zero_of_eq hr hL hg_lip
    hg_star hx₀ ht₀ hXt₀))] with _ ht hXt; exact ht
    (by rw [slope_def_field, hXt, hXt₀, sub_self, zero_div])

/-- Discreteness of `{t : ℝ | 0 < t ∧ singularDampedFlow r g x₀ t = xStar}` when `x₀ ≠ xStar`. -/
theorem discreteTopology_posRoots_singularDampedFlow (hr : 0 < r) (hL : 0 ≤ L)
    (hg_lip : ∀ x y : ℝ, |g x - g y| ≤ L * |x - y|) (hg_star : g xStar = 0) (hx₀ : x₀ ≠ xStar) :
    DiscreteTopology {t : ℝ | 0 < t ∧ singularDampedFlow r g x₀ t = xStar} := by
  rw [discreteTopology_iff_isOpen_singleton]; rintro ⟨t₀, ht₀, hXt₀⟩; obtain ⟨ε, hε, hball⟩ :=
    Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1
    (eventually_singularDampedFlow_ne_of_eq hr hL hg_lip hg_star hx₀ ht₀ hXt₀)); rw
    [isOpen_induced_iff]; refine ⟨Metric.ball t₀ ε, Metric.isOpen_ball, ?_⟩; ext ⟨t, _, hXt⟩; simp
    only [mem_preimage, Metric.mem_ball, mem_singleton_iff, Subtype.mk.injEq]; exact ⟨fun hdist ↦
    by_contra fun hne ↦ hball hdist hne hXt, fun heq ↦ by subst heq; simp [hε]⟩

/-- Strong monotonicity (`0 < μ`) and `L`-Lipschitz continuity (`μ ≤ L`) of a scalar restoring map
`g : ℝ → ℝ` with equilibrium `g xStar = 0`. -/
def IsStronglyMonotoneLipschitz (μ L : ℝ) (g : ℝ → ℝ) (xStar : ℝ) : Prop := 0 < μ ∧ μ ≤ L ∧ (∀ x y
  : ℝ, |g x - g y| ≤ L * |x - y|) ∧ (∀ x y : ℝ, μ * (x - y) ^ 2 ≤ (g x - g y) * (x - y)) ∧ g xStar
  = 0

/-- Defining formula for `Optimization.IsStronglyMonotoneLipschitz`. -/
theorem isStronglyMonotoneLipschitz_def (μ L : ℝ) (g : ℝ → ℝ) (xStar : ℝ) :
  IsStronglyMonotoneLipschitz μ L g xStar = (0 < μ ∧ μ ≤ L ∧ (∀ x y : ℝ, |g x - g y| ≤ L * |x - y|)
  ∧ (∀ x y : ℝ, μ * (x - y) ^ 2 ≤ (g x - g y) * (x - y)) ∧ g xStar = 0) := rfl

/-- Unfolding equivalence for `Optimization.IsStronglyMonotoneLipschitz`. -/
@[simp] theorem isStronglyMonotoneLipschitz_iff {μ L : ℝ} {g : ℝ → ℝ} {xStar : ℝ} :
  IsStronglyMonotoneLipschitz μ L g xStar ↔ 0 < μ ∧ μ ≤ L ∧ (∀ x y : ℝ, |g x - g y| ≤ L * |x - y|)
  ∧ (∀ x y : ℝ, μ * (x - y) ^ 2 ≤ (g x - g y) * (x - y)) ∧ g xStar = 0 := Iff.rfl

private lemma IsStronglyMonotoneLipschitz.μ_pos (h : IsStronglyMonotoneLipschitz μ L g xStar) : 0 <
  μ := h.1

private lemma IsStronglyMonotoneLipschitz.μ_le (h : IsStronglyMonotoneLipschitz μ L g xStar) : μ ≤
  L := h.2.1

private lemma IsStronglyMonotoneLipschitz.L_pos (h : IsStronglyMonotoneLipschitz μ L g xStar) : 0 <
  L := h.1.trans_le h.2.1

private lemma IsStronglyMonotoneLipschitz.L_nonneg (h : IsStronglyMonotoneLipschitz μ L g xStar) :
  0 ≤ L := h.L_pos.le

private lemma IsStronglyMonotoneLipschitz.lip (h : IsStronglyMonotoneLipschitz μ L g xStar) : ∀ x y
  : ℝ, |g x - g y| ≤ L * |x - y| := h.2.2.1

private lemma IsStronglyMonotoneLipschitz.strong (h : IsStronglyMonotoneLipschitz μ L g xStar) : ∀
  x y : ℝ, μ * (x - y) ^ 2 ≤ (g x - g y) * (x - y) := h.2.2.2.1

private lemma IsStronglyMonotoneLipschitz.star (h : IsStronglyMonotoneLipschitz μ L g xStar) : g
  xStar = 0 := h.2.2.2.2

private lemma sturm_damped_wronskian_zero {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) {u du Fu v dv Fv : ℝ
    → ℝ} (hu_cont : ContinuousOn u (Icc a b)) (hdu_cont : ContinuousOn du (Icc a b)) (hv_cont :
    ContinuousOn v (Icc a b)) (hdv_cont : ContinuousOn dv (Icc a b)) (hu_deriv : ∀ t : ℝ, 0 < t →
    HasDerivAt u (du t) t) (hv_deriv : ∀ t : ℝ, 0 < t → HasDerivAt v (dv t) t) (hdu_ode : ∀ t : ℝ,
    0 < t → HasDerivAt (fun s ↦ s ^ 3 * du s) (-(t ^ 3 * Fu t)) t) (hdv_ode : ∀ t : ℝ, 0 < t →
    HasDerivAt (fun s ↦ s ^ 3 * dv s) (-(t ^ 3 * Fv t)) t) (hua : a = 0 ∨ u a = 0) (hub : u b = 0)
    (hdub : du b ≠ 0) (hu_ne : ∀ t ∈ Ioo a b, u t ≠ 0) (hv_ne : ∀ t ∈ Ioo a b, v t ≠ 0) (hF_le : ∀
    (su sv : ℝ), (su = 1 ∨ su = -1) → (sv = 1 ∨ sv = -1) → (∀ t ∈ Ioo a b, 0 < su * u t) → (∀ t ∈
    Ioo a b, 0 < sv * v t) → ∀ t ∈ Ioo a b, (su * Fu t) * (sv * v t) ≤ (su * u t) * (sv * Fv t)) :
    v b = 0 ∧ (0 < a → du a ≠ 0 → v a = 0) := by
  have hb : 0 < b := ha.trans_lt hab; obtain ⟨su, hsu_or, hsu_pos, _, _⟩ := exists_sign_pos_on_Ioo
    hab hu_cont hu_ne
  have hsu_ne : su ≠ 0 := (by rcases hsu_or with rfl | rfl <;> norm_num)
  obtain ⟨sv, hsv_or, hsv_pos, _, hsv_b⟩ := exists_sign_pos_on_Ioo hab hv_cont hv_ne
  have hsv_ne : sv ≠ 0 := (by rcases hsv_or with rfl | rfl <;> norm_num)
  let W : ℝ → ℝ := fun t ↦ (su * u t) * (sv * (t ^ 3 * dv t)) - (su * (t ^ 3 * du t)) * (sv * v t)
  have hdW (t : ℝ) (ht : 0 < t) : HasDerivAt W (t ^ 3 * ((su * Fu t) * (sv * v t) - (su * u t) *
    (sv * Fv t))) t := ((((hu_deriv t ht).const_mul su).mul ((hdv_ode t ht).const_mul sv)).sub
    (((hdu_ode t ht).const_mul su).mul ((hv_deriv t ht).const_mul sv))).congr_deriv (by ring)
  have hW_anti : AntitoneOn W (Icc a b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b)
      (((continuousOn_const.mul hu_cont).mul
        (continuousOn_const.mul ((continuousOn_pow 3).mul hdv_cont))).sub
        ((continuousOn_const.mul ((continuousOn_pow 3).mul hdu_cont)).mul
          (continuousOn_const.mul hv_cont)))
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        exact (hdW t (ha.trans_lt ht.1)).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht; have ht0 : 0 < t := ha.trans_lt ht.1; rw [(hdW t ht0).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.2 (hF_le su sv hsu_or hsv_or
      hsu_pos hsv_pos t ht))
  have hW_ba : W b ≤ W a := hW_anti (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab.le; have
    hW_end (c : ℝ) (hc : 0 < c) (huc : u c = 0) : W c = -(c ^ 3 * (su * du c) * (sv * v c)) :=
    (by dsimp only [W]; rw [huc, mul_zero, zero_mul, zero_sub]; ring)
  have hWa_np : W a ≤ 0 := by
    rcases ha.eq_or_lt with rfl | ha_pos
    · simp [W]
    · have hdua_nn := deriv_nonneg_of_nonneg_Ioo hab ((hu_deriv a ha_pos).const_mul su)
        (mul_eq_zero_of_right su (hua.resolve_left ha_pos.ne')) fun x hx ↦ (hsu_pos x hx).le
      have hne_a : (𝓝[Ioo a b] a).NeBot := mem_closure_iff_nhdsWithin_neBot.1
        (by rw [closure_Ioo hab.ne]; exact left_mem_Icc.2 hab.le)
      have hsv_a : 0 ≤ sv * v a := le_of_tendsto_of_tendsto tendsto_const_nhds
        (((continuousOn_const.mul hv_cont) a (left_mem_Icc.2 hab.le)).mono
        Ioo_subset_Icc_self).tendsto (eventually_nhdsWithin_of_forall fun t ht ↦ (hsv_pos t ht).le)
        (hb := hne_a)
      rw [hW_end a ha_pos (hua.resolve_left ha_pos.ne')]; exact neg_nonpos.2 (by positivity)
  have hdub_lt : su * du b < 0 := lt_of_le_of_ne (deriv_nonpos_of_nonneg_Ioo hab ((hu_deriv b
    hb).const_mul su) (mul_eq_zero_of_right su hub) fun x hx ↦ (hsu_pos x hx).le) (mul_ne_zero
    hsu_ne hdub); have hWb_nn : 0 ≤ W b := (hW_end b hb hub) ▸ neg_nonneg.2
    (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hdub_lt.le)
    hsv_b); have hWb0 : W b = 0 := le_antisymm (hW_ba.trans hWa_np) hWb_nn; have hWa0 : W a = 0 :=
    le_antisymm hWa_np (hWb_nn.trans hW_ba); rw [hW_end b hb hub, neg_eq_zero, mul_eq_zero,
    mul_eq_zero] at hWb0; refine ⟨(mul_eq_zero.1 (hWb0.resolve_left (not_or.2 ⟨by positivity,
    hdub_lt.ne⟩))).resolve_left hsv_ne, fun ha_pos hdua_ne ↦ ?_⟩
  rw [hW_end a ha_pos (hua.resolve_left ha_pos.ne'), neg_eq_zero, mul_eq_zero, mul_eq_zero]
    at hWa0; exact (mul_eq_zero.1 (hWa0.resolve_left (not_or.2 ⟨by positivity, mul_ne_zero hsu_ne
    hdua_ne⟩))).resolve_left hsv_ne

private lemma besselDampedTrajectory_three_eq_zero_iff {κ : ℝ} (hκ : 0 < κ) {t : ℝ} (ht : 0 < t) :
    besselDampedTrajectory 3 κ 0 1 t = 0 ↔ ∃ m : ℕ, 1 ≤ m ∧ t = Real.besselJNatZero 1 m / Real.sqrt
    κ := by
  have hs_pos : 0 < Real.sqrt κ := Real.sqrt_pos.2 hκ; have hts : 0 < t * Real.sqrt κ := mul_pos ht
    hs_pos; rw [besselDampedTrajectory_three_eq_besselJ_one hκ 0 1 ht, zero_add, sub_zero, mul_one,
    mul_eq_zero, or_iff_right (div_ne_zero two_ne_zero hts.ne'), show (1 : ℝ) = ((1 : ℕ) : ℝ)
    by norm_num, Real.besselJ_natCast_eq_zero_iff_exists_besselJNatZero 1 hts]; exact ⟨fun ⟨m, hm,
    heq⟩ ↦ ⟨m, hm, (eq_div_iff hs_pos.ne').2 heq⟩, fun ⟨m, hm, heq⟩ ↦ ⟨m, hm, (eq_div_iff
    hs_pos.ne').1 heq⟩⟩

private lemma hasDerivAt_cube_mul_vel {X X' F : ℝ → ℝ} (hsol : IsSingularDampedGradSol 3 F x₀ X X')
  {t : ℝ} (ht : 0 < t) : HasDerivAt (fun s ↦ s ^ 3 * X' s) (-(t ^ 3 * F (X t))) t :=
  ((hasDerivAt_pow 3 t).mul (hsol.hasDerivAt_vel ht)).congr_deriv
  (by simp only [smul_eq_mul]; field_simp [ht.ne']; ring)

private lemma IsStronglyMonotoneLipschitz.exists_eq_mem_Ioc (hP : IsStronglyMonotoneLipschitz μ L g
    xStar) (hx₀ : x₀ ≠ xStar) (m : ℕ) : ∃ t ∈ Ioc (Real.besselJNatZero 1 m / Real.sqrt μ)
    (Real.besselJNatZero 1 (m + 1) / Real.sqrt μ), singularDampedFlow 3 g x₀ t = xStar ∧
    singularDampedVel 3 g x₀ t ≠ 0 := by
  have hs_pos : 0 < Real.sqrt μ := Real.sqrt_pos.2 hP.μ_pos; set a := Real.besselJNatZero 1 m /
    Real.sqrt μ; set b := Real.besselJNatZero 1 (m + 1) / Real.sqrt μ
  have ha_nn : 0 ≤ a := by
    dsimp only [a]; rw [← Real.besselJOrderZero_natCast]; exact div_nonneg
      (Real.besselJOrderZero_nonneg (by norm_num) m) hs_pos.le
  have hab : a < b := div_lt_div_of_pos_right (Real.strictMono_besselJNatZero 1 (Nat.lt_succ_self
    m)) hs_pos; have hb_pos : 0 < b := ha_nn.trans_lt hab
  let X := singularDampedFlow 3 g x₀; let B := besselDampedTrajectory 3 μ 0 1
  suffices ∃ t ∈ Ioc a b, X t = xStar from
    let ⟨t, ht, hXt⟩ := this
    ⟨t, ht, hXt, singularDampedVel_ne_zero_of_eq (by norm_num) hP.L_nonneg hP.lip hP.star
      hx₀ (ha_nn.trans_lt ht.1) hXt⟩
  by_cases hmid : ∃ t ∈ Ioo a b, X t - xStar = 0
  · obtain ⟨t, ht, h0⟩ := hmid; exact ⟨t, ⟨ht.1, ht.2.le⟩, sub_eq_zero.1 h0⟩
  push Not at hmid; have hsol := isSingularDampedGradSol_singularDampedFlow (r := 3) (by norm_num)
    hP.L_nonneg (by simpa [Real.norm_eq_abs] using hP.lip) x₀; have hvsol :=
    isSingularDampedGradSol_besselDampedTrajectory (r := 3) (by norm_num) μ 0 1
  have hua : a = 0 ∨ B a = 0 := by
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · left; dsimp only [a]; rw [besselJNatZero_one_zero, zero_div]
    · right; exact (besselDampedTrajectory_three_eq_zero_iff hP.μ_pos
        (div_pos (Real.besselJNatZero_pos 1 hm_pos) hs_pos)).2 ⟨m, hm_pos, rfl⟩
  have hub : B b = 0 := (besselDampedTrajectory_three_eq_zero_iff hP.μ_pos hb_pos).2 ⟨m + 1,
    by omega, rfl⟩; have hdub : deriv B b ≠ 0 := vel_ne_zero_of_isSingularDampedGradSol
    (by norm_num) hP.μ_pos.le (fun x y ↦ by rw [← mul_sub, abs_mul, abs_of_pos hP.μ_pos]; simp)
    (by simp) one_ne_zero hvsol hb_pos hub
  have hu_ne (t : ℝ) (ht : t ∈ Ioo a b) : B t ≠ 0 := fun hv0 ↦ by
    obtain ⟨k, _, htk⟩ := (besselDampedTrajectory_three_eq_zero_iff hP.μ_pos (ha_nn.trans_lt
      ht.1)).1 hv0
    have hmk : m + 1 ≤ k := by_contra fun hkm ↦ ht.1.not_ge (htk ▸ div_le_div_of_nonneg_right
      ((Real.strictMono_besselJNatZero 1).monotone (by omega)) hs_pos.le)
    exact ht.2.not_ge (htk ▸ div_le_div_of_nonneg_right ((Real.strictMono_besselJNatZero
      1).monotone hmk) hs_pos.le)
  have hsub : Icc a b ⊆ Ici 0 := fun _ hs ↦ ha_nn.trans hs.1; have hv_cont : ContinuousOn (fun t ↦
    X t - xStar) (Icc a b) := (hsol.continuousOn_pos.mono hsub).sub continuousOn_const
  have hvb := (sturm_damped_wronskian_zero (v := fun t ↦ X t - xStar) ha_nn hab
    (hvsol.continuousOn_pos.mono hsub) (hvsol.continuousOn_vel.mono hsub)
    hv_cont (hsol.continuousOn_vel.mono hsub)
    (fun _ ht ↦ hvsol.hasDerivAt_pos ht) (fun _ ht ↦ (hsol.hasDerivAt_pos ht).sub_const xStar)
    (fun _ ht ↦ hasDerivAt_cube_mul_vel hvsol ht) (fun _ ht ↦ hasDerivAt_cube_mul_vel hsol ht)
    hua hub hdub hu_ne hmid fun su sv _ hsv_or hsu_pos hsv_pos t ht ↦ by
      have hsv2 : sv ^ 2 = 1 := (by rcases hsv_or with rfl | rfl <;> norm_num)
      have hstr := hP.strong (X t) xStar; rw [hP.star, sub_zero] at hstr
      have hprod : 0 ≤ (sv * (g (X t) - μ * (X t - xStar))) * (sv * (X t - xStar)) := by
        rw [show (sv * (g (X t) - μ * (X t - xStar))) * (sv * (X t - xStar)) = sv ^ 2 * ((g (X t) -
          μ * (X t - xStar)) * (X t - xStar)) by ring, hsv2, one_mul]; linarith
      have hgv := nonneg_of_mul_nonneg_left hprod (hsv_pos t ht)
      have hu_pos := hsu_pos t ht; nlinarith).1
  exact ⟨b, ⟨hab, le_rfl⟩, sub_eq_zero.1 hvb⟩

/-- Sharp first positive root bound in `(0, j_{1, 1} / √μ]` when `x₀ ≠ xStar`. -/
theorem exists_first_posRoot_singularDampedFlow_mem_Ioc (hg : IsStronglyMonotoneLipschitz μ L g
    xStar) (hx₀ : x₀ ≠ xStar) : ∃ t₁ ∈ Ioc 0 (Real.besselJNatZero 1 1 / Real.sqrt μ),
    singularDampedFlow 3 g x₀ t₁ = xStar := by
  obtain ⟨t₁, ht₁, hXt₁, _⟩ := hg.exists_eq_mem_Ioc hx₀ 0; rw [besselJNatZero_one_zero, zero_div]
    at ht₁; exact ⟨t₁, ht₁, hXt₁⟩

/-- First positive root inside `(0, 2 * j_{1, 1} / √μ)` (hence `< 7.6635 / √μ`). -/
theorem exists_first_posRoot_singularDampedFlow_mem_Ioo (hg : IsStronglyMonotoneLipschitz μ L g
    xStar) (hx₀ : x₀ ≠ xStar) : ∃ t₁ ∈ Ioo 0 (2 * Real.besselJNatZero 1 1 / Real.sqrt μ),
    singularDampedFlow 3 g x₀ t₁ = xStar := by
  obtain ⟨t₁, ht₁, hXt₁⟩ := exists_first_posRoot_singularDampedFlow_mem_Ioc hg hx₀; have hj_pos : 0
    < Real.besselJNatZero 1 1 := Real.besselJNatZero_pos 1 le_rfl; exact ⟨t₁, ⟨ht₁.1,
    ht₁.2.trans_lt (div_lt_div_of_pos_right (by linarith) (Real.sqrt_pos.2 hg.μ_pos))⟩, hXt₁⟩

/-- Nonemptiness of `{t : ℝ | 0 < t ∧ singularDampedFlow 3 g x₀ t = xStar}` when `x₀ ≠ xStar`. -/
theorem nonempty_posRoots_singularDampedFlow
    (hg : IsStronglyMonotoneLipschitz μ L g xStar) (hx₀ : x₀ ≠ xStar) :
    {t : ℝ | 0 < t ∧ singularDampedFlow 3 g x₀ t = xStar}.Nonempty :=
  let ⟨t₁, ht₁, hXt₁⟩ := exists_first_posRoot_singularDampedFlow_mem_Ioc hg hx₀
  ⟨t₁, ht₁.1, hXt₁⟩

/-- Unboundedness of `{t : ℝ | 0 < t ∧ singularDampedFlow 3 g x₀ t = xStar}` when `x₀ ≠ xStar`. -/
theorem not_bddAbove_posRoots_singularDampedFlow
    (hg : IsStronglyMonotoneLipschitz μ L g xStar) (hx₀ : x₀ ≠ xStar) :
    ¬ BddAbove {t : ℝ | 0 < t ∧ singularDampedFlow 3 g x₀ t = xStar} := by
  rw [not_bddAbove_iff]; intro B; have hs_pos : 0 < Real.sqrt μ := Real.sqrt_pos.2 hg.μ_pos; obtain
    ⟨m, hm⟩ := (tendsto_atTop_atTop.1 (Real.tendsto_besselJNatZero_atTop 1)) (max B 0 * Real.sqrt
    μ); obtain ⟨t, ht, hXt, _⟩ := hg.exists_eq_mem_Ioc hx₀ m; have ht_gt : max B 0 < t :=
    ((le_div_iff₀ hs_pos).2 (hm m le_rfl)).trans_lt ht.1; exact ⟨t, ⟨(le_max_right B 0).trans_lt
    ht_gt, hXt⟩, (le_max_left B 0).trans_lt ht_gt⟩

private lemma IsStronglyMonotoneLipschitz.sInf_gt_spec
    (hP : IsStronglyMonotoneLipschitz μ L g xStar) (hx₀ : x₀ ≠ xStar) {a : ℝ} (ha : 0 ≤ a) :
    let S := {t : ℝ | a < t ∧ singularDampedFlow 3 g x₀ t = xStar}
    a < sInf S ∧ singularDampedFlow 3 g x₀ (sInf S) = xStar := by
  dsimp only; set S := {t : ℝ | a < t ∧ singularDampedFlow 3 g x₀ t = xStar}
  obtain ⟨t_hi, ⟨_, hX_hi⟩, hat_hi⟩ := not_bddAbove_iff.1 (not_bddAbove_posRoots_singularDampedFlow
    hP hx₀) a; have hS_ne : S.Nonempty := ⟨t_hi, hat_hi, hX_hi⟩; have hsol :=
    isSingularDampedGradSol_singularDampedFlow (r := 3) (by norm_num) hP.L_nonneg
    (by simpa [Real.norm_eq_abs] using hP.lip) x₀
  have hex_gap : ∃ δ > 0, ∀ t, a < t → singularDampedFlow 3 g x₀ t = xStar → a + δ ≤ t := by
    by_cases hXa : singularDampedFlow 3 g x₀ a = xStar
    · have ha_pos : 0 < a := lt_of_le_of_ne ha fun h ↦ hx₀ (by rw [← hsol.init_pos, h, hXa])
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1
        (eventually_singularDampedFlow_ne_of_eq (by norm_num) hP.L_nonneg hP.lip hP.star hx₀ ha_pos
        hXa))
      exact ⟨δ, hδ, fun t hat hXt ↦ by_contra fun hlt ↦ hball
        (by rw [Real.dist_eq, abs_of_pos (sub_pos.2 hat)]; linarith) hat.ne' hXt⟩
    · obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1
        ((hsol.continuousOn_pos a ha).eventually (eventually_ne_nhds hXa)))
      exact ⟨δ, hδ, fun t hat hXt ↦ by_contra fun hlt ↦ hball
        (by rw [Real.dist_eq, abs_of_pos (sub_pos.2 hat)]; linarith) (ha.trans hat.le) hXt⟩
  obtain ⟨δ, hδ, hgap⟩ := hex_gap; have hbdd : BddBelow S := ⟨a + δ, fun t ht ↦ hgap t ht.1 ht.2⟩;
    have ha_lt_inf : a < sInf S := (by linarith [le_csInf hS_ne fun t ht ↦ hgap t ht.1 ht.2]);
    refine ⟨ha_lt_inf, by_contra fun hX_ne ↦ ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1
    ((hsol.continuousOn_pos (sInf S) (ha.trans ha_lt_inf.le)).eventually (eventually_ne_nhds
    hX_ne))); obtain ⟨t₁, ht₁, _⟩ := (csInf_lt_iff hbdd hS_ne).1 (lt_add_of_pos_right (sInf S) hε);
    exact hball (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (csInf_le hbdd ht₁))]; linarith)
    (ha.trans ht₁.1.le) ht₁.2

/-- Strictly increasing enumeration `0 < t₀ < t₁ < ⋯` of positive roots of `X(t) = xStar`. -/
def oscillationRoot (g : ℝ → ℝ) (xStar x₀ : ℝ) : ℕ → ℝ
  | 0 => sInf {t : ℝ | 0 < t ∧ singularDampedFlow 3 g x₀ t = xStar}
  | i + 1 => sInf {t : ℝ | oscillationRoot g xStar x₀ i < t ∧
      singularDampedFlow 3 g x₀ t = xStar}

/-- Defining recurrence for `Optimization.oscillationRoot`. -/
theorem oscillationRoot_def (g : ℝ → ℝ) (xStar x₀ : ℝ) (i : ℕ) :
    oscillationRoot g xStar x₀ i = match i with
      | 0 => sInf {t : ℝ | 0 < t ∧ singularDampedFlow 3 g x₀ t = xStar}
      | k + 1 => sInf {t : ℝ | oscillationRoot g xStar x₀ k < t ∧
          singularDampedFlow 3 g x₀ t = xStar} := by cases i <;> rfl

/-- Base-index formula for `oscillationRoot g xStar x₀ 0`. -/
@[simp] theorem oscillationRoot_zero (g : ℝ → ℝ) (xStar x₀ : ℝ) :
    oscillationRoot g xStar x₀ 0 =
      sInf {t : ℝ | 0 < t ∧ singularDampedFlow 3 g x₀ t = xStar} := rfl

/-- Step recurrence for `oscillationRoot g xStar x₀ (i + 1)`. -/
@[simp] theorem oscillationRoot_succ (g : ℝ → ℝ) (xStar x₀ : ℝ) (i : ℕ) :
    oscillationRoot g xStar x₀ (i + 1) =
      sInf {t : ℝ | oscillationRoot g xStar x₀ i < t ∧
        singularDampedFlow 3 g x₀ t = xStar} := rfl

/-- Strict positivity `0 < oscillationRoot g xStar x₀ i` for all `i : ℕ`. -/
theorem oscillationRoot_pos (hg : IsStronglyMonotoneLipschitz μ L g xStar) (hx₀ : x₀ ≠ xStar) (i :
    ℕ) : 0 < oscillationRoot g xStar x₀ i := by
  induction i with
  | zero => exact (hg.sInf_gt_spec hx₀ le_rfl).1
  | succ _ ih => exact ih.trans (hg.sInf_gt_spec hx₀ ih.le).1

/-- Strict monotonicity `StrictMono (oscillationRoot g xStar x₀)`. -/
theorem strictMono_oscillationRoot (hg : IsStronglyMonotoneLipschitz μ L g xStar) (hx₀ : x₀ ≠
  xStar) : StrictMono (oscillationRoot g xStar x₀) := strictMono_nat_of_lt_succ fun i ↦
  (hg.sInf_gt_spec hx₀ (oscillationRoot_pos hg hx₀ i).le).1

/-- Every `oscillationRoot g xStar x₀ i` is a root of `singularDampedFlow 3 g x₀ t = xStar`. -/
theorem singularDampedFlow_oscillationRoot (hg : IsStronglyMonotoneLipschitz μ L g xStar) (hx₀ : x₀
    ≠ xStar) (i : ℕ) : singularDampedFlow 3 g x₀ (oscillationRoot g xStar x₀ i) = xStar := by
  cases i with
  | zero => exact (hg.sInf_gt_spec hx₀ le_rfl).2
  | succ k => exact (hg.sInf_gt_spec hx₀ (oscillationRoot_pos hg hx₀ k).le).2

/-- Divergence `lim_{i → ∞} oscillationRoot g xStar x₀ i = ∞`. -/
theorem tendsto_oscillationRoot_atTop (hg : IsStronglyMonotoneLipschitz μ L g xStar) (hx₀ : x₀ ≠
    xStar) : Tendsto (oscillationRoot g xStar x₀) atTop atTop := by
  have hmono := strictMono_oscillationRoot hg hx₀; refine tendsto_atTop_atTop.2 fun B ↦ ?_
  suffices ∃ i : ℕ, B ≤ oscillationRoot g xStar x₀ i from
    let ⟨i, hi⟩ := this; ⟨i, fun _ hk ↦ hi.trans (hmono.monotone hk)⟩
  by_contra! hlt; have hbdd : BddAbove (range (oscillationRoot g xStar x₀)) := ⟨B,
    forall_mem_range.2 fun i ↦ (hlt i).le⟩; set Lsup := ⨆ i : ℕ, oscillationRoot g xStar x₀ i; have
    hL_pos : 0 < Lsup := (oscillationRoot_pos hg hx₀ 0).trans_le (le_ciSup hbdd 0); have hlim_seq
    := tendsto_atTop_ciSup hmono.monotone hbdd; have hsol :=
    isSingularDampedGradSol_singularDampedFlow (r := 3) (by norm_num) hg.L_nonneg
    (by simpa [Real.norm_eq_abs] using hg.lip) x₀; have hXL : singularDampedFlow 3 g x₀ Lsup =
    xStar := tendsto_nhds_unique ((hsol.continuousOn_pos Lsup hL_pos.le).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim_seq <| Eventually.of_forall
    fun i ↦ (oscillationRoot_pos hg hx₀ i).le)) (tendsto_const_nhds.congr fun i ↦
    (singularDampedFlow_oscillationRoot hg hx₀ i).symm); obtain ⟨ε, hε, hball⟩ :=
    Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1
    (eventually_singularDampedFlow_ne_of_eq (by norm_num) hg.L_nonneg hg.lip hg.star hx₀ hL_pos
    hXL)); obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hlim_seq) ε hε; exact hball (hN N le_rfl)
    ((hmono (Nat.lt_succ_self N)).trans_le (le_ciSup hbdd (N + 1))).ne
    (singularDampedFlow_oscillationRoot hg hx₀ N)

/-- Complete characterization of positive roots via `oscillationRoot`. -/
theorem singularDampedFlow_eq_iff_exists_oscillationRoot (hg : IsStronglyMonotoneLipschitz μ L g
    xStar) (hx₀ : x₀ ≠ xStar) {t : ℝ} (ht : 0 < t) : singularDampedFlow 3 g x₀ t = xStar ↔ ∃ i : ℕ,
    t = oscillationRoot g xStar x₀ i := by
  refine ⟨fun hXt ↦ ?_, fun ⟨i, hi⟩ ↦ hi ▸ singularDampedFlow_oscillationRoot hg hx₀ i⟩
  by_contra! hne
  have hlt_all (i : ℕ) : oscillationRoot g xStar x₀ i < t := by
    induction i with
    | zero =>
      have hbdd : BddBelow {r : ℝ | 0 < r ∧ singularDampedFlow 3 g x₀ r = xStar} :=
        ⟨0, fun _ hy ↦ hy.1.le⟩
      exact lt_of_le_of_ne (csInf_le hbdd ⟨ht, hXt⟩) (hne 0).symm
    | succ k ih =>
      have hbdd : BddBelow {r : ℝ | oscillationRoot g xStar x₀ k < r ∧
          singularDampedFlow 3 g x₀ r = xStar} :=
        ⟨oscillationRoot g xStar x₀ k, fun _ hy ↦ hy.1.le⟩
      exact lt_of_le_of_ne (csInf_le hbdd ⟨ih, hXt⟩) (hne (k + 1)).symm
  obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.1 (tendsto_oscillationRoot_atTop hg hx₀)) t; exact
    (hlt_all N).not_ge (hN N le_rfl)

/-- Sharp first positive root bound `oscillationRoot g xStar x₀ 0 ≤ j_{1, 1} / √μ`. -/
theorem oscillationRoot_zero_le_besselJNatZero_div_sqrt (hg : IsStronglyMonotoneLipschitz μ L g
    xStar) (hx₀ : x₀ ≠ xStar) : oscillationRoot g xStar x₀ 0 ≤ Real.besselJNatZero 1 1 / Real.sqrt
    μ := by
  obtain ⟨t₁, ht₁, hXt₁⟩ := exists_first_posRoot_singularDampedFlow_mem_Ioc hg hx₀
  have hbdd : BddBelow {t : ℝ | 0 < t ∧ singularDampedFlow 3 g x₀ t = xStar} :=
    ⟨0, fun _ hy ↦ hy.1.le⟩
  rw [oscillationRoot_zero]; exact (csInf_le hbdd ⟨ht₁.1, hXt₁⟩).trans ht₁.2

/-- Numerical upper bound `oscillationRoot g xStar x₀ 0 < 7.6635 / √μ` on the first root. -/
theorem oscillationRoot_zero_lt (hg : IsStronglyMonotoneLipschitz μ L g xStar) (hx₀ : x₀ ≠ xStar) :
  oscillationRoot g xStar x₀ 0 < 7.6635 / Real.sqrt μ :=
  (oscillationRoot_zero_le_besselJNatZero_div_sqrt hg hx₀).trans_lt (div_lt_div_of_pos_right
  (by linarith [besselJNatZero_one_one_lt]) (Real.sqrt_pos.2 hg.μ_pos))

/-- Sharp Bessel bound `< 2 * j_{1, 1} / √μ` on consecutive positive roots. -/
theorem oscillationRoot_succ_sub_lt_two_mul_besselJNatZero_div_sqrt (hg :
    IsStronglyMonotoneLipschitz μ L g xStar) (hx₀ : x₀ ≠ xStar) (i : ℕ) : oscillationRoot g xStar
    x₀ (i + 1) - oscillationRoot g xStar x₀ i < 2 * Real.besselJNatZero 1 1 / Real.sqrt μ := by
  have hs_pos : 0 < Real.sqrt μ := Real.sqrt_pos.2 hg.μ_pos; set ti := oscillationRoot g xStar x₀
    i; have hti_pos : 0 < ti := oscillationRoot_pos hg hx₀ i; obtain ⟨N, hN⟩ :=
    (tendsto_atTop_atTop.1 (Real.tendsto_besselJNatZero_atTop 1)) (ti * Real.sqrt μ)
  let K : Set ℕ := {k : ℕ | ti ≤ Real.besselJNatZero 1 k / Real.sqrt μ}
  have hK_ne : K.Nonempty := ⟨N, (le_div_iff₀ hs_pos).2 (hN N le_rfl)⟩
  let k₀ : ℕ := sInf K
  have hk₀_spec : ti ≤ Real.besselJNatZero 1 k₀ / Real.sqrt μ := Nat.sInf_mem hK_ne
  have hk₀_pos : 1 ≤ k₀ := by
    by_contra! hk0; rw [show k₀ = 0 by omega, besselJNatZero_one_zero, zero_div] at hk₀_spec;
      linarith
  let m : ℕ := k₀ - 1
  have hti_gt : Real.besselJNatZero 1 m / Real.sqrt μ < ti := not_le.1 fun hle ↦
    (by omega : ¬ k₀ ≤ m) (Nat.sInf_le hle); rw [show k₀ = m + 1 by omega] at hk₀_spec; obtain ⟨r,
    hr, hXr, _⟩ := hg.exists_eq_mem_Ioc hx₀ (m + 1)
  have hbdd : BddBelow {t : ℝ | ti < t ∧ singularDampedFlow 3 g x₀ t = xStar} :=
    ⟨ti, fun _ hy ↦ hy.1.le⟩
  have hsucc_le : oscillationRoot g xStar x₀ (i + 1) ≤ r :=
    (by rw [oscillationRoot_succ]; exact csInf_le hbdd ⟨hk₀_spec.trans_lt hr.1, hXr⟩); have hgap2
    := besselJNatZero_one_succ_sub_lt_first (m := m + 1) (by omega)
  have hgap1 : Real.besselJNatZero 1 (m + 1) - Real.besselJNatZero 1 m ≤ Real.besselJNatZero 1 1 :=
    by
    rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
    · rw [hm0, zero_add, besselJNatZero_one_zero, sub_zero]
    · exact (besselJNatZero_one_succ_sub_lt_first hm_pos).le
  exact ((sub_le_sub_right hsucc_le ti).trans (sub_le_sub hr.2 hti_gt.le)).trans_lt <| by
    rw [← sub_div]; exact div_lt_div_of_pos_right (by linarith) hs_pos

/-- Numerical upper bound `< 7.6635 / √μ` on consecutive positive roots. -/
theorem oscillationRoot_succ_sub_lt (hg : IsStronglyMonotoneLipschitz μ L g xStar) (hx₀ : x₀ ≠
  xStar) (i : ℕ) : oscillationRoot g xStar x₀ (i + 1) - oscillationRoot g xStar x₀ i < 7.6635 /
  Real.sqrt μ := (oscillationRoot_succ_sub_lt_two_mul_besselJNatZero_div_sqrt hg hx₀ i).trans
  (div_lt_div_of_pos_right two_mul_besselJNatZero_one_one_lt (Real.sqrt_pos.2 hg.μ_pos))

private lemma exists_bessel_zero_between_consecutive_oscillationRoots (hg :
    IsStronglyMonotoneLipschitz μ L g xStar) (hx₀ : x₀ ≠ xStar) (i : ℕ) : (∃ s ∈ Ioo
    (oscillationRoot g xStar x₀ i) (oscillationRoot g xStar x₀ (i + 1)), besselDampedTrajectory 3 L
    0 1 s = 0) ∨ (besselDampedTrajectory 3 L 0 1 (oscillationRoot g xStar x₀ i) = 0 ∧
    besselDampedTrajectory 3 L 0 1 (oscillationRoot g xStar x₀ (i + 1)) = 0) := by
  let X := singularDampedFlow 3 g x₀; let B := besselDampedTrajectory 3 L 0 1
  by_cases hmid : ∃ s ∈ Ioo (oscillationRoot g xStar x₀ i) (oscillationRoot g xStar x₀ (i + 1)),
      B s = 0
  · exact Or.inl hmid
  push Not at hmid; right; set a := oscillationRoot g xStar x₀ i; set b := oscillationRoot g xStar
    x₀ (i + 1); have ha : 0 < a := oscillationRoot_pos hg hx₀ i; have hab : a < b :=
    strictMono_oscillationRoot hg hx₀ (Nat.lt_succ_self i); have hsol :=
    isSingularDampedGradSol_singularDampedFlow (r := 3) (by norm_num) hg.L_nonneg
    (by simpa [Real.norm_eq_abs] using hg.lip) x₀; have hvsol :=
    isSingularDampedGradSol_besselDampedTrajectory (r := 3) (by norm_num) L 0 1; have hXa : X a =
    xStar := singularDampedFlow_oscillationRoot hg hx₀ i; have hXb : X b = xStar :=
    singularDampedFlow_oscillationRoot hg hx₀ (i + 1)
  have hu_ne (t : ℝ) (ht : t ∈ Ioo a b) : X t - xStar ≠ 0 := fun h0 ↦ by
    have hbdd : BddBelow {r : ℝ | a < r ∧ X r = xStar} := ⟨a, fun _ hr ↦ hr.1.le⟩
    exact ht.2.not_ge (csInf_le hbdd ⟨ht.1, sub_eq_zero.1 h0⟩)
  have hsub : Icc a b ⊆ Ici 0 := fun _ hs ↦ ha.le.trans hs.1; have hu_cont : ContinuousOn (fun t ↦
    X t - xStar) (Icc a b) := (hsol.continuousOn_pos.mono hsub).sub continuousOn_const
  have hboth := sturm_damped_wronskian_zero (u := fun t ↦ X t - xStar) ha.le hab
    hu_cont (hsol.continuousOn_vel.mono hsub)
    (hvsol.continuousOn_pos.mono hsub) (hvsol.continuousOn_vel.mono hsub)
    (fun _ ht ↦ (hsol.hasDerivAt_pos ht).sub_const xStar) (fun _ ht ↦ hvsol.hasDerivAt_pos ht)
    (fun _ ht ↦ hasDerivAt_cube_mul_vel hsol ht) (fun _ ht ↦ hasDerivAt_cube_mul_vel hvsol ht)
    (Or.inr (sub_eq_zero.2 hXa)) (sub_eq_zero.2 hXb)
    (singularDampedVel_ne_zero_of_eq (by norm_num) hg.L_nonneg hg.lip hg.star hx₀ (ha.trans hab)
      hXb) hu_ne hmid fun su sv hsu_or _ hsu_pos hsv_pos t ht ↦ by
      have hgl : |g (X t)| ≤ L * |X t - xStar| := (by simpa [hg.star] using hg.lip (X t) xStar)
      have hy : 0 < su * (X t - xStar) := hsu_pos t ht
      have hsu_g : su * g (X t) ≤ L * (su * (X t - xStar)) := by
        rcases hsu_or with rfl | rfl
        · have hle := (le_abs_self _).trans hgl
          rw [abs_of_pos (by linarith : 0 < X t - xStar)] at hle; linarith
        · have hle := (neg_le_abs _).trans hgl
          rw [abs_of_neg (by linarith : X t - xStar < 0)] at hle; linarith
      have hv_pos := hsv_pos t ht; simpa only [sub_zero] using (mul_le_mul_of_nonneg_right hsu_g
        hv_pos.le).trans_eq (by ring)
  exact ⟨hboth.2 ha (singularDampedVel_ne_zero_of_eq (by norm_num) hg.L_nonneg hg.lip hg.star hx₀
    ha hXa), hboth.1⟩

/-- Strict two-step root-gap lower bound `π / √L < t_{i + 2} - t_i` for all `i : ℕ`. -/
theorem pi_div_sqrt_lt_oscillationRoot_add_two_sub (hg : IsStronglyMonotoneLipschitz μ L g xStar)
    (hx₀ : x₀ ≠ xStar) (i : ℕ) : Real.pi / Real.sqrt L < oscillationRoot g xStar x₀ (i + 2) -
    oscillationRoot g xStar x₀ i := by
  have hsL : 0 < Real.sqrt L := Real.sqrt_pos.2 hg.L_pos; have hmono := strictMono_oscillationRoot
    hg hx₀; set t₀ := oscillationRoot g xStar x₀ i; set t₁ := oscillationRoot g xStar x₀ (i + 1);
    set t₂ := oscillationRoot g xStar x₀ (i + 2); have ht₀_pos : 0 < t₀ := oscillationRoot_pos hg
    hx₀ i
  have hs1_ex : ∃ s₁ ∈ Ico t₀ t₁, besselDampedTrajectory 3 L 0 1 s₁ = 0 := by
    rcases exists_bessel_zero_between_consecutive_oscillationRoots hg hx₀ i with
      ⟨s₁, hs₁, hv₁⟩ | ⟨hv₀, _⟩
    · exact ⟨s₁, ⟨hs₁.1.le, hs₁.2⟩, hv₁⟩
    · exact ⟨t₀, ⟨le_rfl, hmono (Nat.lt_succ_self i)⟩, hv₀⟩
  have hs2_ex : ∃ s₂ ∈ Ioc t₁ t₂, besselDampedTrajectory 3 L 0 1 s₂ = 0 := by
    rcases exists_bessel_zero_between_consecutive_oscillationRoots hg hx₀ (i + 1) with
      ⟨s₂, hs₂, hv₂⟩ | ⟨_, hv₂⟩
    · exact ⟨s₂, ⟨hs₂.1, hs₂.2.le⟩, hv₂⟩
    · exact ⟨t₂, ⟨hmono (Nat.lt_succ_self (i + 1)), le_rfl⟩, hv₂⟩
  obtain ⟨s₁, hs₁, hv₁⟩ := hs1_ex; obtain ⟨s₂, hs₂, hv₂⟩ := hs2_ex
  have hs₁_pos : 0 < s₁ := ht₀_pos.trans_le hs₁.1; have hs₁₂ : s₁ < s₂ := hs₁.2.trans hs₂.1
  obtain ⟨m₁, hm₁, rfl⟩ := (besselDampedTrajectory_three_eq_zero_iff hg.L_pos hs₁_pos).1 hv₁;
    obtain ⟨m₂, _, rfl⟩ := (besselDampedTrajectory_three_eq_zero_iff hg.L_pos (hs₁_pos.trans
    hs₁₂)).1 hv₂; have hm_lt : m₁ < m₂ := by_contra fun hge ↦ hs₁₂.not_ge
    (div_le_div_of_nonneg_right ((Real.strictMono_besselJNatZero 1).monotone (not_lt.1 hge))
    hsL.le); have hm_succ := (Real.strictMono_besselJNatZero 1).monotone hm_lt
  calc Real.pi / Real.sqrt L
      < (Real.besselJNatZero 1 (m₁ + 1) - Real.besselJNatZero 1 m₁) / Real.sqrt L :=
        div_lt_div_of_pos_right (pi_lt_besselJNatZero_one_succ_sub hm₁) hsL
    _ ≤ (Real.besselJNatZero 1 m₂ - Real.besselJNatZero 1 m₁) / Real.sqrt L :=
        div_le_div_of_nonneg_right (by linarith) hsL.le
    _ ≤ t₂ - t₀ := (sub_div _ _ _).trans_le (sub_le_sub hs₂.2 hs₁.1)

/-- Complete 1D `C^1` strongly convex `L`-smooth oscillation theorem for `f : ℝ → ℝ` with
derivative `g` (`∀ x, HasDerivAt f (g x) x`), `0 < μ ≤ L`, `g xStar = 0`, and `x₀ ≠ xStar`. -/
theorem oscillationRoot_bounds_of_hasDerivAt {f : ℝ → ℝ} (hf : ∀ x : ℝ, HasDerivAt f (g x) x) (hμ :
    0 < μ) (hμL : μ ≤ L) (hg_lip : ∀ x y : ℝ, |g x - g y| ≤ L * |x - y|) (hg_strong : ∀ x y : ℝ, μ
    * (x - y) ^ 2 ≤ (g x - g y) * (x - y)) (hg_star : g xStar = 0) (hx₀ : x₀ ≠ xStar) : deriv f
    xStar = 0 ∧ StrictMono (oscillationRoot g xStar x₀) ∧ Tendsto (oscillationRoot g xStar x₀)
    atTop atTop ∧ (∀ t : ℝ, 0 < t → (singularDampedFlow 3 g x₀ t = xStar ↔ ∃ i : ℕ, t =
    oscillationRoot g xStar x₀ i)) ∧ oscillationRoot g xStar x₀ 0 < 7.6635 / Real.sqrt μ ∧ (∀ i :
    ℕ, oscillationRoot g xStar x₀ (i + 1) - oscillationRoot g xStar x₀ i < 7.6635 / Real.sqrt μ ∧
    Real.pi / Real.sqrt L < oscillationRoot g xStar x₀ (i + 2) - oscillationRoot g xStar x₀ i) :=
  let hg : IsStronglyMonotoneLipschitz μ L g xStar := ⟨hμ, hμL, hg_lip, hg_strong, hg_star⟩
  ⟨(hf xStar).deriv.trans hg_star, strictMono_oscillationRoot hg hx₀,
    tendsto_oscillationRoot_atTop hg hx₀,
    fun _ ht ↦ singularDampedFlow_eq_iff_exists_oscillationRoot hg hx₀ ht,
    oscillationRoot_zero_lt hg hx₀,
    fun i ↦ ⟨oscillationRoot_succ_sub_lt hg hx₀ i,
      pi_div_sqrt_lt_oscillationRoot_add_two_sub hg hx₀ i⟩⟩

/-! ### 5. Non-Vacuity Witnesses -/

/-- Concrete `[Nontrivial H]` stationary witness, `EuclideanSpace ℝ (Fin 2)` Bessel Cesàro witness,
and 1D strongly convex oscillation witness. -/
theorem exists_nontrivial_besselTrajectory_and_oscillation_witness {H : Type*} [NormedAddCommGroup
    H] [NormedSpace ℝ H] [CompleteSpace H] [Nontrivial H] : (∃ xStar : H, xStar ≠ 0 ∧ ∀ t : ℝ, 0 ≤
    t → singularDampedFlow 3 (fun _ ↦ (0 : H)) xStar t = xStar) ∧ (∃ (lam : Fin 2 → ℝ) (x₀ :
    EuclideanSpace ℝ (Fin 2)), x₀ ≠ 0 ∧ Tendsto (fun t : ℝ ↦ (1 / t) * ∫ u in 0..t, u ^ 3 *
    (diagQuadObj lam 0 (singularDampedFlow 3 (diagQuadGrad lam 0) x₀ u) - diagQuadObj lam 0 0))
    atTop (𝓝 (4 / Real.pi))) ∧ (0 < oscillationRoot id 0 1 0 ∧ oscillationRoot id 0 1 0 < 7.6635 ∧
    ∀ i : ℕ, oscillationRoot id 0 1 (i + 1) - oscillationRoot id 0 1 i < 7.6635 ∧ Real.pi <
    oscillationRoot id 0 1 (i + 2) - oscillationRoot id 0 1 i) := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : H)
  let lam : Fin 2 → ℝ := fun _ ↦ 1; let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ by
    have h1 : x₀ 0 = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0; norm_num [x₀] at h1
  have hces := tendsto_cesaro_cube_mul_diagQuadObj_sub (lam := lam) (fun _ ↦ one_pos) 0 x₀; rw
    [show (∑ i : Fin 2, 2 * (x₀ i - (0 : EuclideanSpace ℝ (Fin 2)) i) ^ 2 / (Real.pi * Real.sqrt
    (lam i))) = 4 / Real.pi by rw [Fin.sum_univ_two]; simp [x₀, lam]; ring] at hces; have hid :
    IsStronglyMonotoneLipschitz 1 1 id 0 := ⟨one_pos, le_rfl, fun _ _ ↦ by simp, fun _ _ ↦
    by simp [sq], rfl⟩; have hlt0 := oscillationRoot_zero_lt hid one_ne_zero; rw [Real.sqrt_one,
    div_one] at hlt0; refine ⟨⟨v₀, hv₀, fun _ ht ↦ singularDampedFlow_three_stationary le_rfl (fun
    _ _ ↦ by simp) rfl ht⟩, ⟨lam, x₀, hx₀_ne, hces⟩, ⟨oscillationRoot_pos hid one_ne_zero 0, hlt0,
    fun i ↦ ?_⟩⟩
  have h1 := oscillationRoot_succ_sub_lt hid one_ne_zero i; have h2 :=
    pi_div_sqrt_lt_oscillationRoot_add_two_sub hid one_ne_zero i; rw [Real.sqrt_one, div_one]
    at h1 h2; exact ⟨h1, h2⟩
end Optimization
