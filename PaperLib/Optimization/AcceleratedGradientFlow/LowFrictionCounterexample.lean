/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.AcceleratedGradientFlow.SingularDampedFlow
public import PaperLib.Analysis.SpecialFunctions.BesselInterlacing
public import PaperLib.Analysis.SpecialFunctions.HankelLargeArg
public import PaperLib.Optimization.FirstOrder.Smoothness

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Low-Friction Counterexamples to Inverse-Quadratic Accelerated Gradient Flow Convergence
When `0 < r < 3`, the continuous-time accelerated gradient flow
`\ddot{X}(t) + (r / t) \dot{X}(t) + \nabla f(X(t)) = 0` (`X(0) = x_0`, `\dot{X}(0) = 0`) fails to
achieve a universal $O(1 / t^2)$ objective suboptimality rate across smooth convex functions:
* **Quadratic Bessel breakdown (`0 < r < 2`)**: `Optimization.singularDampedFlow` for `\lambda x`
  equals `Optimization.besselQuadSol`, with unbounded `t^2 (\lambda / 2) X(t)^2` as `t \to \infty`.
* **Smoothed Huber family (`Optimization.huberSmoothObj`)**: convex `(1 / \delta)`-smooth
  approximations of `|x|` with gradient `Optimization.huberSmoothGrad` and unique minimizer `0`.
* **Piecewise-smooth `|x|` trajectory and Huber transfer (`1 < r < 3`)**: explicit `C^1` trajectory
  `Optimization.absDampedPos` whose energy `Optimization.absDampedLyapunov` diverges across dyadic
  blocks, refuting universal $O(1 / t^2)$ convergence across smooth convex functions on `0 < r < 3`.

## Main declarations

- `Optimization.besselQuadSol`, `Optimization.isSingularDampedGradSol_besselQuadSol`,
  `Optimization.exists_gt_sq_mul_quad_singularDampedFlow_of_lt_two`.
- `Optimization.huberSmoothObj`, `Optimization.huberSmoothGrad`,
  `Optimization.absDampedPos`, `Optimization.absDampedLyapunov`.
- `Optimization.exists_gt_absDampedLyapunov_of_lt_three`,
  `Optimization.exists_smooth_convex_gt_sq_mul_singularDampedFlow_of_lt_three`.
-/

@[expose] public section

noncomputable section

open Filter Function Metric Set Topology

namespace Optimization

private lemma monotoneOn_Icc_of_hasDerivAt_nonneg {a b : ℝ} {f : ℝ → ℝ} (f' : ℝ → ℝ) (hf_cont :
    ContinuousOn f (Icc a b)) (hf_der : ∀ u ∈ Ioo a b, HasDerivAt f (f' u) u) (hf_nn : ∀ u ∈ Ioo a
    b, 0 ≤ f' u) : MonotoneOn f (Icc a b) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc a b) hf_cont (fun u hu ↦ (hf_der u
    (by rwa [interior_Icc] at hu)).differentiableAt.differentiableWithinAt) fun u hu ↦ ?_
  rw [interior_Icc] at hu; rw [(hf_der u hu).deriv]; exact hf_nn u hu
private lemma abs_sub_le_of_hasDerivAt_Ioo {a b C : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} (f' : ℝ → ℝ)
    (hf_cont : ContinuousOn f (Icc a b)) (hf_der : ∀ u ∈ Ioo a b, HasDerivAt f (f' u) u) (hf_bd : ∀
    u ∈ Ioo a b, |f' u| ≤ C) : |f b - f a| ≤ C * (b - a) := by
  have h1 := monotoneOn_Icc_of_hasDerivAt_nonneg (a := a) (b := b) (fun u ↦ C * 1 - f' u)
    (((continuous_id.const_mul C).continuousOn).sub hf_cont) (fun u hu ↦ ((hasDerivAt_id
    u).const_mul C).sub (hf_der u hu)) (fun u hu ↦ by linarith [(abs_le.1 (hf_bd u hu)).2])
    ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  have h2 := monotoneOn_Icc_of_hasDerivAt_nonneg (a := a) (b := b) (fun u ↦ C * 1 + f' u)
    (((continuous_id.const_mul C).continuousOn).add hf_cont) (fun u hu ↦ ((hasDerivAt_id
    u).const_mul C).add (hf_der u hu)) (fun u hu ↦ by linarith [(abs_le.1 (hf_bd u hu)).1])
    ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  dsimp only [Pi.sub_apply, Pi.add_apply, id_eq] at h1 h2; exact abs_le.2
    ⟨by linarith, by linarith⟩

/-! ### 1. Quadratic Bessel Closed Form and Low-Friction Breakdown (`0 < r < 2`) -/

section QuadraticBreakdown

/-- Closed-form position `\Gamma((r + 1) / 2) \tilde{J}_{(r - 1) / 2}(\lambda t^2) x_0`. -/
def besselQuadSol (r lam x₀ t : ℝ) : ℝ := Real.Gamma ((r + 1) / 2) * Real.besselJOrderReduced ((r -
  1) / 2) (lam * t ^ 2) * x₀
/-- Defining formula for `Optimization.besselQuadSol`. -/
theorem besselQuadSol_def (r lam x₀ t : ℝ) : besselQuadSol r lam x₀ t = Real.Gamma ((r + 1) / 2) *
  Real.besselJOrderReduced ((r - 1) / 2) (lam * t ^ 2) * x₀ := rfl
/-- Initial value `besselQuadSol r lam x₀ 0 = x₀` for `r > -1`. -/
@[simp] theorem besselQuadSol_zero {r : ℝ} (hr : -1 < r) (lam x₀ : ℝ) : besselQuadSol r lam x₀ 0 =
    x₀ := by
  rw [besselQuadSol_def, zero_pow two_ne_zero, mul_zero, Real.besselJOrderReduced_zero,
    show (r - 1) / 2 + 1 = (r + 1) / 2 by ring,
    mul_inv_cancel₀ (Real.Gamma_pos_of_pos (by linarith)).ne', one_mul]
/-- Closed-form velocity `-(lam / 2) t \Gamma((r + 1) / 2) \tilde{J}_{(r + 1) / 2}(lam t^2) x₀`. -/
def besselQuadVel (r lam x₀ t : ℝ) : ℝ := -(lam / 2) * t * Real.Gamma ((r + 1) / 2) *
  Real.besselJOrderReduced ((r + 1) / 2) (lam * t ^ 2) * x₀
/-- Defining formula for `Optimization.besselQuadVel`. -/
theorem besselQuadVel_def (r lam x₀ t : ℝ) : besselQuadVel r lam x₀ t = -(lam / 2) * t * Real.Gamma
  ((r + 1) / 2) * Real.besselJOrderReduced ((r + 1) / 2) (lam * t ^ 2) * x₀ := rfl
/-- Initial velocity `besselQuadVel r lam x₀ 0 = 0`. -/
@[simp] theorem besselQuadVel_zero (r lam x₀ : ℝ) : besselQuadVel r lam x₀ 0 = 0 := by
  simp [besselQuadVel_def]
private lemma isSingularDampedGradSol_besselQuadSol_one {r : ℝ} (hr : -1 < r) (x₀ : ℝ) :
    IsSingularDampedGradSol r (fun x : ℝ ↦ 1 * x) x₀ (besselQuadSol r 1 x₀) (besselQuadVel r 1
    x₀) := by
  set ν := (r - 1) / 2
  have hred_pos : ∀ {t : ℝ}, 0 < t → HasDerivAt (fun s : ℝ ↦ Real.besselJOrderReduced ν (s ^ 2))
      (-(1 / 2 : ℝ) * t * Real.besselJOrderReduced (ν + 1) (t ^ 2)) t := fun {t} ht ↦ by
    have hev : (fun s : ℝ ↦ Real.besselJOrderReduced ν (s ^ 2)) =ᶠ[𝓝 t] fun y : ℝ ↦ (y / 2) ^
      (-ν) * Real.besselJ ν y := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      rw [Real.besselJ_eq_rpow_mul_besselJOrderReduced, ← mul_assoc, ← Real.rpow_add (half_pos hs),
        neg_add_cancel, Real.rpow_zero, one_mul]
    refine ((Real.hasDerivAt_rpow_neg_mul_besselJ ν ht).congr_of_eventuallyEq hev).congr_deriv ?_
    have hrp : (t / 2) ^ (-ν) * (t / 2) ^ (ν + 1) = t / 2 :=
      (by rw [← Real.rpow_add (half_pos ht), show -ν + (ν + 1) = (1 : ℝ) by ring, Real.rpow_one])
    rw [Real.besselJ_eq_rpow_mul_besselJOrderReduced (ν + 1) t]
    linear_combination -Real.besselJOrderReduced (ν + 1) (t ^ 2) * hrp
  have hsol_der : ∀ t : ℝ, HasDerivAt (besselQuadSol r 1 x₀) (besselQuadVel r 1 x₀ t) t :=
    fun t ↦ by
      have hd_red : HasDerivAt (fun s : ℝ ↦ Real.besselJOrderReduced ν (s ^ 2)) (-(1 / 2 : ℝ) * t *
        Real.besselJOrderReduced (ν + 1) (t ^ 2)) t := by
        rcases lt_trichotomy t 0 with ht | rfl | ht
        · have hc := (hred_pos (neg_pos.2 ht)).comp t (hasDerivAt_id t).neg
          have hev : (fun s : ℝ ↦ Real.besselJOrderReduced ν (s ^ 2)) =ᶠ[𝓝 t]
              ((fun s : ℝ ↦ Real.besselJOrderReduced ν (s ^ 2)) ∘ fun s : ℝ ↦ -s) :=
            Eventually.of_forall fun s ↦ by dsimp only [Function.comp_def]; rw [neg_sq]
          refine (hc.congr_of_eventuallyEq hev).congr_deriv ?_; rw [neg_sq]; ring
        · have hd0 : DifferentiableAt ℝ (Real.besselJOrderReduced ν) (1 * (0 : ℝ) ^ 2) :=
            (Real.contDiff_besselJOrderReduced ν).contDiffAt.differentiableAt (by simp)
          refine ((hd0.hasDerivAt.comp (0 : ℝ) ((hasDerivAt_pow 2 (0 : ℝ)).const_mul
            1)).congr_of_eventuallyEq (Eventually.of_forall fun s ↦
            by dsimp only [Function.comp_def]; rw [one_mul]) ).congr_deriv ?_; simp
        · exact hred_pos ht
      refine (((hd_red.const_mul (Real.Gamma ((r + 1) / 2))).mul_const x₀).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by rw [besselQuadSol_def, one_mul])).congr_deriv ?_
      rw [besselQuadVel_def, one_mul, show ν + 1 = (r + 1) / 2 by dsimp [ν]; ring]; ring
  have hcont_vel : Continuous (besselQuadVel r 1 x₀) :=
    (by rw [funext (besselQuadVel_def r 1 x₀)]; fun_prop)
  rw [isSingularDampedGradSol_iff]
  refine ⟨besselQuadSol_zero hr 1 x₀, besselQuadVel_zero r 1 x₀, (Differentiable.continuous fun t ↦
    (hsol_der t).differentiableAt).continuousOn, hcont_vel.continuousOn, fun t _ ↦ (hsol_der
    t).hasDerivWithinAt, fun t ht ↦ ?_⟩
  set C := -(1 / 2 : ℝ) * Real.Gamma ((r + 1) / 2) * x₀ * (2 : ℝ) ^ (ν + 1)
  have hd_prod := ((Real.hasDerivAt_rpow_const (p := -r) (Or.inl ht.ne')).mul
    (Real.hasDerivAt_rpow_add_one_mul_besselJ_add_one ν ht)).const_mul C
  have h2 : ∀ {u : ℝ}, 0 ≤ u → (u / 2) ^ (ν + 1) * (2 : ℝ) ^ (ν + 1) = u ^ (ν + 1) :=
    fun {u} hu ↦ by rw [← Real.mul_rpow (div_nonneg hu zero_le_two) zero_le_two,
      div_mul_cancel₀ _ two_ne_zero]
  have hev : besselQuadVel r 1 x₀ =ᶠ[𝓝 t] fun s : ℝ ↦ C * (s ^ (-r) * (s ^ (ν + 1) * Real.besselJ
    (ν + 1) s)) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    have hsp : s ^ (-r) * (s ^ (ν + 1) * s ^ (ν + 1)) = s := by
      rw [← Real.rpow_add hs, ← Real.rpow_add hs, show -r + (ν + 1 + (ν + 1)) = (1 : ℝ)
        by dsimp [ν]; ring, Real.rpow_one]
    rw [besselQuadVel_def, Real.besselJ_eq_rpow_mul_besselJOrderReduced (ν + 1) s, one_mul]; dsimp
      [C]
    rw [show -(1 / 2 : ℝ) * Real.Gamma ((r + 1) / 2) * x₀ * (2 : ℝ) ^ (ν + 1) *
        (s ^ (-r) * (s ^ (ν + 1) * ((s / 2) ^ (ν + 1) * Real.besselJOrderReduced (ν + 1) (s ^
          2)))) =
        -(1 / 2 : ℝ) * Real.Gamma ((r + 1) / 2) * x₀ * (s ^ (-r) * (s ^ (ν + 1) *
        ((s / 2) ^ (ν + 1) * (2 : ℝ) ^ (ν + 1)))) *
          Real.besselJOrderReduced (ν + 1) (s ^ 2) by ring,
      h2 hs.le, hsp, show ν + 1 = (r + 1) / 2 by dsimp [ν]; ring]; ring
  have hd := (hd_prod.congr_of_eventuallyEq hev).congr_deriv (show C *
      (-r * t ^ (-r - 1) * (t ^ (ν + 1) * Real.besselJ (ν + 1) t) + t ^ (-r) * (t ^ (ν + 1) *
        Real.besselJ ν t)) =
      -(r / t) * besselQuadVel r 1 x₀ t - 1 * besselQuadSol r 1 x₀ t by
    have ht0 : (t / 2) ^ ν * (2 : ℝ) ^ (ν + 1) = 2 * t ^ ν := by
      rw [show ν + 1 = ν + (1 : ℝ) by ring, Real.rpow_add two_pos, Real.rpow_one, ← mul_assoc,
        ← Real.mul_rpow (div_nonneg ht.le zero_le_two) zero_le_two,
        div_mul_cancel₀ _ two_ne_zero, mul_comm]
    have hp1 : t ^ (-r - 1) * (t ^ (ν + 1) * t ^ (ν + 1)) = 1 := by
      rw [← Real.rpow_add ht, ← Real.rpow_add ht, show -r - 1 + (ν + 1 + (ν + 1)) = (0 : ℝ)
        by dsimp [ν]; ring, Real.rpow_zero]
    have hp0 : t ^ (-r) * (t ^ (ν + 1) * t ^ ν) = 1 := by
      rw [← Real.rpow_add ht, ← Real.rpow_add ht, show -r + (ν + 1 + ν) = (0 : ℝ)
        by dsimp [ν]; ring, Real.rpow_zero]
    dsimp [C]; rw [Real.besselJ_eq_rpow_mul_besselJOrderReduced (ν + 1) t,
      Real.besselJ_eq_rpow_mul_besselJOrderReduced ν t, besselQuadVel_def, besselQuadSol_def,
      one_mul, show (r + 1) / 2 = ν + 1 by dsimp [ν]; ring, show (r - 1) / 2 = ν from rfl,
      show -(1 / 2 : ℝ) * Real.Gamma (ν + 1) * x₀ * (2 : ℝ) ^ (ν + 1) *
        (-r * t ^ (-r - 1) * (t ^ (ν + 1) * ((t / 2) ^ (ν + 1) * Real.besselJOrderReduced (ν + 1)
          (t ^ 2))) + t ^ (-r) * (t ^ (ν + 1) * ((t / 2) ^ ν * Real.besselJOrderReduced ν (t ^
          2)))) =
        -(1 / 2 : ℝ) * Real.Gamma (ν + 1) * x₀ *
          (-r * (t ^ (-r - 1) * (t ^ (ν + 1) * ((t / 2) ^ (ν + 1) * (2 : ℝ) ^ (ν + 1)))) *
            Real.besselJOrderReduced (ν + 1) (t ^ 2) +
          (t ^ (-r) * (t ^ (ν + 1) * ((t / 2) ^ ν * (2 : ℝ) ^ (ν + 1)))) *
            Real.besselJOrderReduced ν (t ^ 2)) by ring,
      h2 ht.le, hp1, ht0, show t ^ (-r) * (t ^ (ν + 1) * (2 * t ^ ν)) =
        2 * (t ^ (-r) * (t ^ (ν + 1) * t ^ ν)) by ring, hp0]; field_simp [ht.ne']; ring)
  exact ⟨hd.differentiableAt, by rw [hd.deriv, smul_eq_mul]; ring⟩
/-- `(besselQuadSol r lam x₀, besselQuadVel r lam x₀)` solves
`IsSingularDampedGradSol r (fun x ↦ lam * x) x₀` for any `r > -1` and `lam > 0`. -/
theorem isSingularDampedGradSol_besselQuadSol {r lam : ℝ} (hr : -1 < r) (hlam : 0 < lam) (x₀ : ℝ) :
    IsSingularDampedGradSol r (fun x : ℝ ↦ lam * x) x₀ (besselQuadSol r lam x₀) (besselQuadVel r
    lam x₀) := by
  have hc : 0 < (Real.sqrt lam)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 hlam)
  have hsc := (isSingularDampedGradSol_besselQuadSol_one hr x₀).comp_div_const hc
  have hsq : ∀ t : ℝ, 1 * (t / (Real.sqrt lam)⁻¹) ^ 2 = lam * t ^ 2 := fun t ↦ by
    rw [one_mul, div_inv_eq_mul, mul_pow, Real.sq_sqrt hlam.le]; ring
  have hg : (fun x : ℝ ↦ (((Real.sqrt lam)⁻¹) ^ 2)⁻¹ • (1 * x)) = fun x ↦ lam * x :=
    (by ext x; simp [smul_eq_mul, inv_pow, Real.sq_sqrt hlam.le])
  have hX : (fun t : ℝ ↦ besselQuadSol r 1 x₀ (t / (Real.sqrt lam)⁻¹)) = besselQuadSol r lam x₀ :=
    by
    ext t; rw [besselQuadSol_def, besselQuadSol_def, hsq]
  have hV : (fun t : ℝ ↦ ((Real.sqrt lam)⁻¹)⁻¹ • besselQuadVel r 1 x₀ (t / (Real.sqrt lam)⁻¹)) =
    besselQuadVel r lam x₀ := by
    ext t; rw [besselQuadVel_def, besselQuadVel_def, hsq, smul_eq_mul, inv_inv, div_inv_eq_mul]
    linear_combination -t * Real.Gamma ((r + 1) / 2) * Real.besselJOrderReduced ((r + 1) / 2)
      (lam * t ^ 2) * x₀ / 2 * Real.mul_self_sqrt hlam.le
  rwa [hg, hX, hV] at hsc
/-- Closed-form Bessel representation of `singularDampedFlow` for `\lambda x` on `[0, \infty)`. -/
theorem singularDampedFlow_linear_eq_besselQuadSol {r lam : ℝ} (hr : 0 < r) (hlam : 0 < lam) (x₀ :
    ℝ) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) : singularDampedFlow r (fun x : ℝ ↦ lam * x) x₀ t =
    Real.Gamma ((r + 1) / 2) * Real.besselJOrderReduced ((r - 1) / 2) (lam * t ^ 2) * x₀ := by
  have hlip : ∀ x y : ℝ, ‖lam * x - lam * y‖ ≤ lam * ‖x - y‖ := fun x y ↦ by
    rw [← mul_sub, norm_mul, Real.norm_of_nonneg hlam.le]
  have hsol := isSingularDampedGradSol_besselQuadSol (r := r) (by linarith) hlam x₀
  rw [← (eqOn_singularDampedFlow_of_isSingularDampedGradSol hr hlam.le hlip hsol).1 ht,
    besselQuadSol_def]
private lemma besselJ_ge_half_sqrt_at_peak {ν C : ℝ} (hbd : ∀ x : ℝ, 1 ≤ x → |Real.besselJ ν x -
    Real.hankelCosApprox ν 1 x| ≤ C * x ^ (-(2 * ((1 : ℕ) : ℝ) + 1 / 2))) (m : ℕ) {x : ℝ} (hx_eq :
    x = (m : ℝ) * (2 * Real.pi) + ν * Real.pi / 2 + Real.pi / 4) (hx1 : 1 ≤ x) (hxC : 2 * C /
    Real.sqrt (2 / Real.pi) ≤ x) : Real.sqrt (2 / Real.pi) / 2 * x ^ (-(1 / 2 : ℝ)) ≤ Real.besselJ
    ν x := by
  have hx0 : 0 < x := (by linarith)
  have hphase : Real.hankelPhase ν x = (m : ℝ) * (2 * Real.pi) :=
    (by rw [Real.hankelPhase_def, hx_eq]; ring)
  have hsin : Real.sin ((m : ℝ) * (2 * Real.pi)) = 0 := by
    rw [show (m : ℝ) * (2 * Real.pi) = ((2 * m : ℕ) : ℝ) * Real.pi by push_cast; ring]
    exact Real.sin_nat_mul_pi (2 * m)
  have heven : Real.hankelEvenPoly ν 1 x = 1 :=
    (by rw [Real.hankelEvenPoly_succ, Real.hankelEvenPoly_zero, Real.hankelCoeff_zero]; simp)
  have happrox : Real.hankelCosApprox ν 1 x = Real.sqrt (2 / Real.pi) * x ^ (-(1 / 2 : ℝ)) := by
    rw [Real.hankelCosApprox_def, hphase, Real.cos_nat_mul_two_pi, hsin, heven, one_mul, zero_mul,
      sub_zero, mul_one, show 2 / (Real.pi * x) = (2 / Real.pi) * x⁻¹ by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_inv, Real.rpow_neg hx0.le, Real.sqrt_eq_rpow x]
  have herr := hbd x hx1; rw [happrox] at herr
  have hpow_le : x ^ (-(2 * ((1 : ℕ) : ℝ) + 1 / 2)) ≤ x ^ (-(1 / 2 : ℝ)) * x⁻¹ := by
    rw [show -(2 * ((1 : ℕ) : ℝ) + 1 / 2) = -(1 / 2 : ℝ) + (-2 : ℝ) by push_cast; ring,
      Real.rpow_add hx0, ← Real.rpow_neg_one x]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num))
      (Real.rpow_nonneg hx0.le _)
  have hC_half : C * x⁻¹ ≤ Real.sqrt (2 / Real.pi) / 2 := by
    rw [div_le_iff₀ (Real.sqrt_pos.2 (by positivity))] at hxC
    rw [← div_eq_mul_inv, div_le_iff₀ hx0]; linarith
  have herr' : C * x ^ (-(2 * ((1 : ℕ) : ℝ) + 1 / 2)) ≤ Real.sqrt (2 / Real.pi) / 2 * x ^ (-(1 / 2
    : ℝ)) := by
    rcases le_or_gt C 0 with hC0 | hC0
    · exact (mul_nonpos_of_nonpos_of_nonneg hC0 (Real.rpow_nonneg hx0.le _)).trans (by positivity)
    · exact (mul_le_mul_of_nonneg_left hpow_le hC0.le).trans
        ((by ring : C * (x ^ (-(1 / 2 : ℝ)) * x⁻¹) = (C * x⁻¹) * x ^ (-(1 / 2 : ℝ))).le.trans
        (mul_le_mul_of_nonneg_right hC_half (Real.rpow_nonneg hx0.le _)))
  linarith [(abs_sub_le_iff.1 herr).2]
/-- **Quadratic breakdown of $O(1 / t^2)$ convergence for `0 < r < 2`**: `t^2 (\lambda / 2) X(t)^2`
along `X = singularDampedFlow r (fun x ↦ lam * x) x₀` (`x₀ ≠ 0`) is unbounded as `t \to \infty`. -/
theorem exists_gt_sq_mul_quad_singularDampedFlow_of_lt_two {r lam x₀ : ℝ} (hr0 : 0 < r) (hr2 : r <
    2) (hlam : 0 < lam) (hx₀ : x₀ ≠ 0) (M : ℝ) {T : ℝ} (hT : 0 < T) : ∃ t ≥ T, M ≤ t ^ 2 * (lam /
    2 * (singularDampedFlow r (fun x : ℝ ↦ lam * x) x₀ t) ^ 2) := by
  set ν := (r - 1) / 2
  obtain ⟨C, _, hbd⟩ := Real.exists_abs_besselJ_sub_hankelCosApprox_le (ν := ν)
    (by dsimp [ν]; linarith) 1
  set c := Real.sqrt lam; have hc : 0 < c := Real.sqrt_pos.2 hlam
  have hG : 0 < Real.Gamma ((r + 1) / 2) := Real.Gamma_pos_of_pos (by linarith)
  set A := Real.Gamma ((r + 1) / 2) * |x₀| * (2 : ℝ) ^ ν * (Real.sqrt (2 / Real.pi) / 2)
  have hA : 0 < A := by have hx_abs : 0 < |x₀| := abs_pos.2 hx₀; positivity
  set K := A ^ 2 / 2; have hK : 0 < K := (by positivity); have h2r : 0 < 2 - r := (by linarith)
  set X_req := max (max 1 (2 * C / Real.sqrt (2 / Real.pi))) (max (T * c) ((max M 1 / K) ^ (1 /
    (2 - r))))
  obtain ⟨m, hm⟩ := exists_nat_gt ((X_req - (ν * Real.pi / 2 + Real.pi / 4)) / (2 * Real.pi))
  set x := (m : ℝ) * (2 * Real.pi) + ν * Real.pi / 2 + Real.pi / 4
  have hx_ge : X_req ≤ x :=
    (by have hm' := (div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).1 hm; dsimp [x]; linarith)
  have hx1 : 1 ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans hx_ge
  have hx0 : 0 < x := (by linarith)
  have hxC : 2 * C / Real.sqrt (2 / Real.pi) ≤ x := ((le_max_right _ _).trans (le_max_left _
    _)).trans hx_ge
  have hxTc : T * c ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx_ge
  have hxM : (max M 1 / K) ^ (1 / (2 - r)) ≤ x := ((le_max_right _ _).trans (le_max_right _
    _)).trans hx_ge
  set t := x / c; have htT : T ≤ t := (le_div_iff₀ hc).2 hxTc; refine ⟨t, htT, ?_⟩
  rw [singularDampedFlow_linear_eq_besselQuadSol hr0 hlam x₀ (hT.trans_le htT).le]
  have hlam_t : lam * t ^ 2 = x ^ 2 :=
    (by dsimp [t]; rw [div_pow, Real.sq_sqrt hlam.le, mul_div_cancel₀ _ hlam.ne'])
  have hred : Real.besselJOrderReduced ν (x ^ 2) = (x / 2) ^ (-ν) * Real.besselJ ν x := by
    rw [Real.besselJ_eq_rpow_mul_besselJOrderReduced ν x, ← mul_assoc, ← Real.rpow_add (half_pos
      hx0), neg_add_cancel, Real.rpow_zero, one_mul]
  have hJ_ge := besselJ_ge_half_sqrt_at_peak hbd m rfl hx1 hxC
  have hx_pow : (x / 2) ^ (-ν) = x ^ (-ν) * (2 : ℝ) ^ ν := by
    rw [show x / 2 = x * (2 : ℝ) ^ (-1 : ℝ) by rw [div_eq_mul_inv, Real.rpow_neg_one],
      Real.mul_rpow hx0.le (by positivity), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      show (-1 : ℝ) * (-ν) = ν by ring]
  have hval_ge : A * x ^ (-(r / 2)) ≤
      |Real.Gamma ((r + 1) / 2) * Real.besselJOrderReduced ν (lam * t ^ 2) * x₀| := by
    rw [hlam_t, hred, hx_pow, abs_mul, abs_mul, abs_of_pos hG, abs_mul, abs_of_pos (mul_pos
      (Real.rpow_pos_of_pos hx0 _) (Real.rpow_pos_of_pos two_pos _)), abs_of_nonneg
      ((by positivity : 0 ≤ Real.sqrt (2 / Real.pi) / 2 * x ^ (-(1 / 2 : ℝ))).trans hJ_ge)]
    have hexp : x ^ (-ν) * x ^ (-(1 / 2 : ℝ)) = x ^ (-(r / 2)) :=
      (by rw [← Real.rpow_add hx0]; congr 1; dsimp [ν]; ring)
    exact (show A * x ^ (-(r / 2)) = Real.Gamma ((r + 1) / 2) * (x ^ (-ν) * (2 : ℝ) ^ ν *
        (Real.sqrt (2 / Real.pi) / 2 * x ^ (-(1 / 2 : ℝ)))) * |x₀| by
      rw [← hexp]; dsimp [A]; ring).le.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hJ_ge
        (by positivity)) hG.le) (abs_nonneg x₀))
  have hsq_ge : (A * x ^ (-(r / 2))) ^ 2 ≤ (Real.Gamma ((r + 1) / 2) * Real.besselJOrderReduced ν
    (lam * t ^ 2) * x₀) ^ 2 := by
    rw [← sq_abs (Real.Gamma ((r + 1) / 2) * Real.besselJOrderReduced ν (lam * t ^ 2) * x₀)]
    exact pow_le_pow_left₀ (by positivity) hval_ge 2
  have hprod : x ^ 2 * (x ^ (-(r / 2))) ^ 2 = x ^ (2 - r) := by
    rw [← Real.rpow_natCast x 2, ← Real.rpow_natCast (x ^ (-(r / 2))) 2, ← Real.rpow_mul hx0.le, ←
      Real.rpow_add hx0]; congr 1; push_cast; ring
  have hM_le_K : max M 1 ≤ K * x ^ (2 - r) := by
    have hpow := Real.rpow_le_rpow (by positivity) hxM h2r.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h2r.ne', Real.rpow_one] at hpow
    rw [mul_comm]; exact (div_le_iff₀ hK).1 hpow
  exact (le_max_left M 1).trans (hM_le_K.trans ((show K * x ^ (2 - r) =
      t ^ 2 * (lam / 2 * (A * x ^ (-(r / 2))) ^ 2) by
    rw [← hprod, ← hlam_t]; dsimp [K]; ring).le.trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq_ge (by positivity)) (sq_nonneg t))))

end QuadraticBreakdown

/-! ### 2. Smoothed Huber Objective Family (`huberSmoothObj`, `huberSmoothGrad`) -/

section HuberFamily

/-- Smoothed Huber approximation of `|x|` (`x^2 / (2 \delta)` on `|x| \le \delta`). -/
def huberSmoothObj (δ x : ℝ) : ℝ := if |x| ≤ δ then x ^ 2 / (2 * δ) else |x| - δ / 2
/-- Defining formula for `Optimization.huberSmoothObj`. -/
theorem huberSmoothObj_def (δ x : ℝ) : huberSmoothObj δ x = if |x| ≤ δ then x ^ 2 / (2 * δ) else
  |x| - δ / 2 := rfl
/-- At `x = 0`, `huberSmoothObj δ 0 = 0` for `0 ≤ δ`. -/
@[simp] theorem huberSmoothObj_zero {δ : ℝ} (hδ : 0 ≤ δ) : huberSmoothObj δ 0 = 0 := by
  simp [huberSmoothObj_def, hδ]
/-- Derivative `max (-1) (min 1 (x / \delta))` of `Optimization.huberSmoothObj \delta`. -/
def huberSmoothGrad (δ x : ℝ) : ℝ := max (-1) (min 1 (x / δ))
/-- Defining formula for `Optimization.huberSmoothGrad`. -/
theorem huberSmoothGrad_def (δ x : ℝ) : huberSmoothGrad δ x = max (-1) (min 1 (x / δ)) := rfl
/-- At `x = 0`, `huberSmoothGrad δ 0 = 0`. -/
@[simp] theorem huberSmoothGrad_zero (δ : ℝ) : huberSmoothGrad δ 0 = 0 := by
  simp [huberSmoothGrad_def]
/-- Nonnegativity `0 ≤ huberSmoothObj δ x` for `0 < δ`. -/
theorem huberSmoothObj_nonneg {δ : ℝ} (hδ : 0 < δ) (x : ℝ) : 0 ≤ huberSmoothObj δ x := by
  rw [huberSmoothObj_def]; split_ifs with hx
  · positivity
  · linarith
/-- `0` is the unique global minimizer of `huberSmoothObj δ` (`0 < δ`), with minimum value `0`. -/
theorem huberSmoothObj_eq_zero_iff {δ : ℝ} (hδ : 0 < δ) {x : ℝ} : huberSmoothObj δ x = 0 ↔ x = 0 :=
    by
  refine ⟨fun h ↦ ?_, fun hx ↦ by rw [hx, huberSmoothObj_zero hδ.le]⟩
  rw [huberSmoothObj_def] at h; split_ifs at h with hx
  · exact sq_eq_zero_iff.1 ((div_eq_zero_iff.1 h).resolve_right (by positivity))
  · linarith
/-- Uniform approximation bound `|huberSmoothObj δ x - (|x|)| ≤ δ / 2` for `0 < δ`. -/
theorem abs_huberSmoothObj_sub_abs_le {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    |huberSmoothObj δ x - (|x|)| ≤ δ / 2 := by
  rw [huberSmoothObj_def]; split_ifs with hx
  · rw [abs_le]
    have hsq : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
    have hid : x ^ 2 / (2 * δ) - |x| - (-δ / 2) = (|x| - δ) ^ 2 / (2 * δ) :=
      (by rw [hsq]; field_simp [hδ.ne']; ring)
    have h2 : x ^ 2 / (2 * δ) - |x| ≤ 0 :=
      (by rw [hsq, sub_nonpos, div_le_iff₀ (by positivity : 0 < 2 * δ)]; nlinarith [abs_nonneg x])
    exact ⟨by linarith [show 0 ≤ (|x| - δ) ^ 2 / (2 * δ) by positivity], by linarith⟩
  · rw [show |x| - δ / 2 - |x| = -(δ / 2) by ring, abs_neg, abs_of_pos (half_pos hδ)]
/-- For `δ ≤ x` (`0 < δ`), `huberSmoothGrad δ x = 1`. -/
theorem huberSmoothGrad_of_ge {δ x : ℝ} (hδ : 0 < δ) (hx : δ ≤ x) : huberSmoothGrad δ x = 1 := by
  rw [huberSmoothGrad_def, min_eq_left ((one_le_div hδ).2 hx), max_eq_right (by norm_num)]
/-- For `x ≤ -δ` (`0 < δ`), `huberSmoothGrad δ x = -1`. -/
theorem huberSmoothGrad_of_le_neg {δ x : ℝ} (hδ : 0 < δ) (hx : x ≤ -δ) : huberSmoothGrad δ x =
    -1 := by
  have hle : x / δ ≤ -1 := (div_le_iff₀ hδ).2 (by linarith)
  rw [huberSmoothGrad_def, min_eq_right (hle.trans (by norm_num)), max_eq_left hle]
/-- Uniform bound `|huberSmoothGrad δ x| ≤ 1`. -/
theorem abs_huberSmoothGrad_le (δ x : ℝ) : |huberSmoothGrad δ x| ≤ 1 := by
  rw [huberSmoothGrad_def, abs_le]; exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
/-- Monotonicity of `huberSmoothGrad δ` for `0 < δ`. -/
theorem monotone_huberSmoothGrad {δ : ℝ} (hδ : 0 < δ) : Monotone (huberSmoothGrad δ) := fun _ _
  hxy ↦ max_le_max_left (-1) (min_le_min_left 1 (div_le_div_of_nonneg_right hxy hδ.le))
/-- `(1 / δ)`-Lipschitz bound for `huberSmoothGrad δ` (`0 < δ`). -/
theorem abs_huberSmoothGrad_sub_le {δ : ℝ} (hδ : 0 < δ) (x y : ℝ) :
    |huberSmoothGrad δ x - huberSmoothGrad δ y| ≤ (1 / δ) * |x - y| := by
  have hmin : ∀ c u v : ℝ, |min c u - min c v| ≤ |u - v| := fun c u v ↦ by
    rw [abs_le]; rcases le_total c u with hu | hu <;> rcases le_total c v with hv | hv <;>
      simp only [min_eq_left, min_eq_right, *] <;>
      exact ⟨by linarith [neg_abs_le (u - v), abs_nonneg (u - v)],
        by linarith [le_abs_self (u - v), abs_nonneg (u - v)]⟩
  have hmax : ∀ c u v : ℝ, |max c u - max c v| ≤ |u - v| := fun c u v ↦ by
    rw [abs_le]; rcases le_total c u with hu | hu <;> rcases le_total c v with hv | hv <;>
      simp only [max_eq_left, max_eq_right, *] <;>
      exact ⟨by linarith [neg_abs_le (u - v), abs_nonneg (u - v)],
        by linarith [le_abs_self (u - v), abs_nonneg (u - v)]⟩
  rw [huberSmoothGrad_def, huberSmoothGrad_def]
  refine ((hmax (-1) _ _).trans (hmin 1 _ _)).trans ?_
  rw [← sub_div, abs_div, abs_of_pos hδ, one_div, mul_comm, div_eq_mul_inv]
/-- Differentiability of `huberSmoothObj δ` (`0 < δ`) with derivative `huberSmoothGrad δ x`. -/
theorem hasDerivAt_huberSmoothObj {δ : ℝ} (hδ : 0 < δ) (x : ℝ) : HasDerivAt (huberSmoothObj δ)
    (huberSmoothGrad δ x) x := by
  have hray : ∀ z : ℝ, -δ < z → HasDerivAt (huberSmoothObj δ) (huberSmoothGrad δ z) z :=
    fun z hz ↦ by
      have hq : ∀ w : ℝ, HasDerivAt (fun y : ℝ ↦ y ^ 2 / (2 * δ)) (w / δ) w := fun w ↦ by
        refine ((hasDerivAt_pow 2 w).div_const (2 * δ)).congr_deriv ?_; field_simp [hδ.ne']; ring
      have heq_mid : EqOn (huberSmoothObj δ) (fun y : ℝ ↦ y ^ 2 / (2 * δ)) (Icc (-δ) δ) :=
        fun y hy ↦ by rw [huberSmoothObj_def, ite_eq_left_iff.2 fun h ↦ absurd (abs_le.2 hy) h]
      have heq_pos : EqOn (huberSmoothObj δ) (fun y : ℝ ↦ y - δ / 2) (Ici δ) := fun y hy ↦ by
        rw [mem_Ici] at hy; rw [huberSmoothObj_def]; rcases eq_or_lt_of_le hy with rfl | hgt
        · rw [abs_of_pos hδ, ite_eq_left_iff.2 fun h ↦ absurd le_rfl h]; field_simp [hδ.ne']; ring
        · rw [ite_eq_right_iff.2 fun h ↦ absurd h (by rw [abs_of_pos (hδ.trans hgt)]; linarith),
            abs_of_pos (hδ.trans hgt)]
      rcases lt_trichotomy z δ with hmid | hzeq | hhi
      · rw [huberSmoothGrad_def, min_eq_right ((div_le_one hδ).2 hmid.le), max_eq_right
          ((le_div_iff₀ hδ).2 (by linarith))]
        refine (hq z).congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds hz hmid] with y hy using heq_mid ⟨hy.1.le, hy.2.le⟩
      · rw [hzeq, huberSmoothGrad_of_ge hδ le_rfl]
        have hnhd : huberSmoothObj δ =ᶠ[𝓝[Iic δ] δ] fun y : ℝ ↦ y ^ 2 / (2 * δ) :=
          (by filter_upwards [Icc_mem_nhdsLE (by linarith : -δ < δ)] with y hy using heq_mid hy)
        have hL := ((hq δ).congr_deriv (div_self hδ.ne')).hasDerivWithinAt.congr_of_eventuallyEq
          hnhd (heq_mid ⟨by linarith, le_rfl⟩)
        have hunion := hL.union (((hasDerivAt_id δ).sub_const (δ / 2)).hasDerivWithinAt.congr
          heq_pos (heq_pos le_rfl))
        rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
      · rw [huberSmoothGrad_of_ge hδ hhi.le]
        refine ((hasDerivAt_id z).sub_const (δ / 2)).congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds hhi] with y hy using heq_pos (mem_Ioi.1 hy).le
  rcases lt_or_ge (-δ) x with hx | hx
  · exact hray x hx
  · refine (((hray (-x) (by linarith)).comp x (hasDerivAt_id x).neg).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by dsimp only [Function.comp_def]; simp [huberSmoothObj_def])
      ).congr_deriv ?_
    rw [huberSmoothGrad_of_ge hδ (by linarith), huberSmoothGrad_of_le_neg hδ hx]; ring
/-- Global convexity of `huberSmoothObj δ` on `ℝ` (`0 < δ`). -/
theorem convexOn_huberSmoothObj {δ : ℝ} (hδ : 0 < δ) : ConvexOn ℝ univ (huberSmoothObj δ) := by
  have hder : deriv (huberSmoothObj δ) = huberSmoothGrad δ := funext fun x ↦
    (hasDerivAt_huberSmoothObj hδ x).deriv
  exact Monotone.convexOn_univ_of_deriv (fun x ↦ (hasDerivAt_huberSmoothObj hδ x).differentiableAt)
    (by rw [hder]; exact monotone_huberSmoothGrad hδ)
/-- `huberSmoothObj δ` (`0 < δ`) has `(1 / δ)`-Lipschitz gradient `huberSmoothGrad δ`. -/
theorem hasLipschitzGrad_huberSmoothObj {δ : ℝ} (hδ : 0 < δ) : TauCeti.HasLipschitzGrad (1 / δ)
    (huberSmoothObj δ) (huberSmoothGrad δ) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨by positivity, fun x ↦ (hasDerivAt_huberSmoothObj hδ x).hasFDerivAt.congr_fderiv
    (by ext; simp), fun x y ↦ ?_⟩
  simpa [Real.norm_eq_abs] using abs_huberSmoothGrad_sub_le hδ x y

end HuberFamily

/-! ### 3. Piecewise-Smooth `|x|` Trajectory and Lyapunov Divergence (`1 < r < 3`) -/

section AbsTrajectory

/-- Dimensionless position lobe profile. -/
def absLobePos (r a τ : ℝ) : ℝ := (a + 1 / (r + 1)) * (1 - τ ^ (1 - r)) / (r - 1) - (τ ^ 2 - 1) /
  (2 * (r + 1))
/-- Defining formula for `Optimization.absLobePos`. -/
theorem absLobePos_def (r a τ : ℝ) : absLobePos r a τ = (a + 1 / (r + 1)) * (1 - τ ^ (1 - r)) /
  (r - 1) - (τ ^ 2 - 1) / (2 * (r + 1)) := rfl
/-- At `\tau = 1`, `absLobePos r a 1 = 0`. -/
@[simp] theorem absLobePos_one (r a : ℝ) : absLobePos r a 1 = 0 := by simp [absLobePos_def]
/-- Dimensionless velocity lobe profile `(a + 1 / (r + 1)) \tau^{-r} - \tau / (r + 1)`. -/
def absLobeVel (r a τ : ℝ) : ℝ := (a + 1 / (r + 1)) * τ ^ (-r) - τ / (r + 1)
/-- Defining formula for `Optimization.absLobeVel`. -/
theorem absLobeVel_def (r a τ : ℝ) : absLobeVel r a τ = (a + 1 / (r + 1)) * τ ^ (-r) - τ / (r +
  1) := rfl
/-- At `\tau = 1`, `absLobeVel r a 1 = a` whenever `r + 1 \ne 0`. -/
@[simp] theorem absLobeVel_one {r : ℝ} (hr : r + 1 ≠ 0) (a : ℝ) : absLobeVel r a 1 = a := by
  rw [absLobeVel_def, Real.one_rpow]; field_simp [hr]; ring
/-- Next zero-crossing ratio `\inf \{ \tau > 1 \mid \mathrm{absLobePos}(r, a, \tau) \le 0 \}`. -/
def absLobeRatio (r a : ℝ) : ℝ := sInf {τ : ℝ | 1 < τ ∧ absLobePos r a τ ≤ 0}
/-- Defining formula for `Optimization.absLobeRatio`. -/
theorem absLobeRatio_def (r a : ℝ) : absLobeRatio r a = sInf {τ : ℝ | 1 < τ ∧ absLobePos r a τ ≤
  0} := rfl
/-- Zero-crossing state `(t_k, a_k)` at lobe index `k : ℕ`. -/
def absDampedZeroPair (r : ℝ) : ℕ → ℝ × ℝ
  | 0 => (Real.sqrt (2 * (r + 1)), 1 / (r + 1))
  | k + 1 =>
    let p := absDampedZeroPair r k; let ρ := absLobeRatio r p.2
    (p.1 * ρ, -absLobeVel r p.2 ρ / ρ)
/-- Defining recursion for `Optimization.absDampedZeroPair`. -/
theorem absDampedZeroPair_def (r : ℝ) (k : ℕ) : absDampedZeroPair r k = match k with
    | 0 => (Real.sqrt (2 * (r + 1)), 1 / (r + 1))
    | m + 1 => let p := absDampedZeroPair r m; let ρ := absLobeRatio r p.2
        (p.1 * ρ, -absLobeVel r p.2 ρ / ρ) := by cases k <;> rfl
/-- `k`-th positive zero-crossing time `t_k` of `\ddot{X} + (r / t) \dot{X} + \mathrm{sgn}(X) = 0`.
-/
def absDampedZeroTime (r : ℝ) (k : ℕ) : ℝ := (absDampedZeroPair r k).1
/-- Defining formula for `Optimization.absDampedZeroTime`. -/
theorem absDampedZeroTime_def (r : ℝ) (k : ℕ) : absDampedZeroTime r k = (absDampedZeroPair r
  k).1 := rfl
private abbrev zTime (r : ℝ) (k : ℕ) : ℝ := absDampedZeroTime r k
private abbrev zAmp (r : ℝ) (k : ℕ) : ℝ := (absDampedZeroPair r k).2
private lemma hasDerivAt_absLobePos {r τ : ℝ} (hr : 1 < r) (a : ℝ) (hτ : 0 < τ) : HasDerivAt
    (absLobePos r a) (absLobeVel r a τ) τ := by
  have hd1 := (((hasDerivAt_const τ (1 : ℝ)).sub (Real.hasDerivAt_rpow_const (p := 1 - r) (Or.inl
    hτ.ne'))).const_mul (a + 1 / (r + 1))).div_const (r - 1)
  have hd2 := ((hasDerivAt_pow 2 τ).sub_const 1).div_const (2 * (r + 1))
  refine ((hd1.sub hd2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  rw [absLobeVel_def, show (1 - r - 1 : ℝ) = -r by ring]
  field_simp [show r - 1 ≠ 0 by linarith, show 2 * (r + 1) ≠ 0 by linarith]; ring
private lemma hasDerivAt_absLobeVel {r τ : ℝ} (a : ℝ) (hτ : 0 < τ) : HasDerivAt (absLobeVel r a)
    (-r * (a + 1 / (r + 1)) * τ ^ (-r - 1) - 1 / (r + 1)) τ := by
  have hd1 := (Real.hasDerivAt_rpow_const (p := -r) (Or.inl hτ.ne')).const_mul (a + 1 / (r + 1))
  refine ((hd1.sub ((hasDerivAt_id τ).div_const (r + 1))).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_; ring
private lemma strictAntiOn_absLobeVel {r a : ℝ} (hr : 1 < r) (ha : 0 < a) : StrictAntiOn
    (absLobeVel r a) (Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) (fun τ hτ ↦ (hasDerivAt_absLobeVel a
    hτ).continuousAt.continuousWithinAt) fun τ hτ ↦ ?_
  rw [interior_Ioi, mem_Ioi] at hτ; rw [(hasDerivAt_absLobeVel a hτ).deriv]
  linarith [show 0 < r * (a + 1 / (r + 1)) * τ ^ (-r - 1) by positivity,
    show 0 < 1 / (r + 1) by positivity]
private lemma absLobePos_le_quad {r a τ : ℝ} (hr : 1 < r) (ha : 0 < a) (hτ : 1 ≤ τ) : absLobePos r
    a τ ≤ a * (τ - 1) - (τ - 1) ^ 2 / (2 * (r + 1)) := by
  let g : ℝ → ℝ := fun u ↦ a * (u - 1) - (u - 1) ^ 2 / (2 * (r + 1)) - absLobePos r a u
  have hdg : ∀ u : ℝ, 0 < u → HasDerivAt g ((a + 1 / (r + 1)) * (1 - u ^ (-r))) u := fun u hu ↦ by
    have hdq := (((hasDerivAt_id u).sub_const 1).const_mul a).sub ((((hasDerivAt_id u).sub_const
      1).pow 2).div_const (2 * (r + 1)))
    refine (hdq.sub (hasDerivAt_absLobePos hr a hu)).congr_deriv ?_
    dsimp only [id_eq]; rw [absLobeVel_def]; field_simp [show 2 * (r + 1) ≠ 0 by linarith]; ring
  have hg1 := monotoneOn_Icc_of_hasDerivAt_nonneg (a := 1) (b := τ) (fun u ↦ (a + 1 / (r + 1)) *
    (1 - u ^ (-r))) (fun u hu ↦ (hdg u (by linarith [hu.1])).continuousAt.continuousWithinAt) (fun
    u hu ↦ hdg u (by linarith [hu.1])) (fun u hu ↦ mul_nonneg (by positivity)
    (by linarith [Real.rpow_le_one_of_one_le_of_nonpos hu.1.le (by linarith : -r ≤ 0)])) ⟨le_rfl,
    hτ⟩ ⟨hτ, le_rfl⟩ hτ
  dsimp [g] at hg1; rw [absLobePos_one] at hg1; norm_num at hg1; linarith
private lemma absLobeVel_ge_sub {r a τ : ℝ} (hr : 1 < r) (ha : 0 < a) (hτ : 1 ≤ τ) : a - (r * a +
    1) * (τ - 1) ≤ absLobeVel r a τ := by
  let h : ℝ → ℝ := fun u ↦ r * (u - 1) - (1 - u ^ (-r))
  have hdh : ∀ u : ℝ, 0 < u → HasDerivAt h (r * (1 - u ^ (-r - 1))) u := fun u hu ↦ by
    refine ((((hasDerivAt_id u).sub_const 1).const_mul r).sub ((hasDerivAt_const u (1 : ℝ)).sub
      (Real.hasDerivAt_rpow_const (p := -r) (Or.inl hu.ne')))).congr_deriv ?_; ring
  have hh1 := monotoneOn_Icc_of_hasDerivAt_nonneg (a := 1) (b := τ) (fun u ↦ r * (1 - u ^ (-r -
    1))) (fun u hu ↦ (hdh u (by linarith [hu.1])).continuousAt.continuousWithinAt) (fun u hu ↦ hdh
    u (by linarith [hu.1])) (fun u hu ↦ mul_nonneg (by linarith)
    (by linarith [Real.rpow_le_one_of_one_le_of_nonpos hu.1.le (by linarith : -r - 1 ≤ 0)]))
    ⟨le_rfl, hτ⟩ ⟨hτ, le_rfl⟩ hτ
  dsimp [h] at hh1; rw [Real.one_rpow] at hh1; norm_num at hh1
  have hle : a - absLobeVel r a τ ≤ (a + 1 / (r + 1)) * (r * (τ - 1)) + (τ - 1) / (r + 1) := by
    rw [show a - absLobeVel r a τ = (a + 1 / (r + 1)) * (1 - τ ^ (-r)) + (τ - 1) / (r + 1) by
      rw [absLobeVel_def]; field_simp [show r + 1 ≠ 0 by linarith]; ring]
    exact add_le_add_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) _
  linarith [show (a + 1 / (r + 1)) * (r * (τ - 1)) + (τ - 1) / (r + 1) = (r * a + 1) * (τ - 1) by
    field_simp [show r + 1 ≠ 0 by linarith]; ring]
private lemma absLobeRatio_spec {r a : ℝ} (hr : 1 < r) (ha : 0 < a) : (1 + (r + 1) * a) ^ (1 / (r +
    1)) < absLobeRatio r a ∧ absLobeRatio r a ≤ 1 + 2 * (r + 1) * a ∧ absLobePos r a (absLobeRatio
    r a) = 0 ∧ (∀ τ ∈ Ioo 1 (absLobeRatio r a), 0 < absLobePos r a τ) ∧ absLobeVel r a
    (absLobeRatio r a) < 0 ∧ absLobeVel r a ((1 + (r + 1) * a) ^ (1 / (r + 1))) = 0 := by
  have hrp1 : 0 < r + 1 := (by linarith)
  set τp := (1 + (r + 1) * a) ^ (1 / (r + 1))
  have h1_lt_base : 1 < 1 + (r + 1) * a := (by nlinarith)
  have h1_lt_τp : 1 < τp := Real.one_lt_rpow h1_lt_base (by positivity)
  have hτp_pos : 0 < τp := zero_lt_one.trans h1_lt_τp
  have hvel_τp : absLobeVel r a τp = 0 := by
    have hτp_pow : τp ^ (r + 1) = 1 + (r + 1) * a := by
      dsimp [τp]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hrp1.ne', Real.rpow_one]
    have hpow : τp ^ (-r) = τp / (1 + (r + 1) * a) :=
      (by rw [← hτp_pow, eq_div_iff (by positivity), ← Real.rpow_add hτp_pos]; simp)
    rw [absLobeVel_def, hpow]; field_simp [hrp1.ne', h1_lt_base.ne']; ring
  have hpos_le_τp : ∀ τ ∈ Ioc 1 τp, 0 < absLobePos r a τ := fun τ hτ ↦ by
    have hcont : ContinuousOn (absLobePos r a) (Icc 1 τp) := fun u hu ↦ (hasDerivAt_absLobePos hr a
      (by linarith [hu.1])).continuousAt.continuousWithinAt
    have hsm : StrictMonoOn (absLobePos r a) (Icc 1 τp) :=
      strictMonoOn_of_deriv_pos (convex_Icc 1 τp) hcont fun u hu ↦ by
        rw [interior_Icc] at hu; have hu0 : 0 < u := (by linarith [hu.1])
        rw [(hasDerivAt_absLobePos hr a hu0).deriv, ← hvel_τp]
        exact strictAntiOn_absLobeVel hr ha (mem_Ioi.2 hu0) (mem_Ioi.2 hτp_pos) hu.2
    simpa [absLobePos_one] using hsm ⟨le_rfl, h1_lt_τp.le⟩ ⟨hτ.1.le, hτ.2⟩ hτ.1
  have hcont_ge : ContinuousOn (absLobePos r a) (Ici τp) := fun u (hu : τp ≤ u) ↦
    (hasDerivAt_absLobePos hr a (by linarith)).continuousAt.continuousWithinAt
  have hsa_ge_τp : StrictAntiOn (absLobePos r a) (Ici τp) :=
    strictAntiOn_of_deriv_neg (convex_Ici τp) hcont_ge fun u hu ↦ by
      rw [interior_Ici, mem_Ioi] at hu
      rw [(hasDerivAt_absLobePos hr a (by linarith)).deriv, ← hvel_τp]
      exact strictAntiOn_absLobeVel hr ha (mem_Ioi.2 hτp_pos) (mem_Ioi.2 (by linarith)) hu
  set τu := 1 + 2 * (r + 1) * a
  have hτu_nonpos : absLobePos r a τu ≤ 0 := by
    have hq := absLobePos_le_quad hr ha (show 1 ≤ τu by dsimp [τu]; nlinarith)
    linarith [show a * (τu - 1) - (τu - 1) ^ 2 / (2 * (r + 1)) = 0 by
      dsimp [τu]; field_simp [hrp1.ne']; ring]
  have hτp_lt_τu : τp < τu :=
    (by by_contra! hle; linarith [hpos_le_τp τu ⟨by dsimp [τu]; nlinarith, hle⟩])
  obtain ⟨ρ, hρ_mem, hρ_zero⟩ := intermediate_value_Icc' hτp_lt_τu.le (hcont_ge.mono
    Icc_subset_Ici_self) ⟨hτu_nonpos, (hpos_le_τp τp ⟨h1_lt_τp, le_rfl⟩).le⟩
  have hτp_lt_ρ : τp < ρ := lt_of_le_of_ne hρ_mem.1 fun h ↦ by
    subst h; linarith [hpos_le_τp τp ⟨h1_lt_τp, le_rfl⟩]
  have hpos_lt_ρ : ∀ τ ∈ Ioo 1 ρ, 0 < absLobePos r a τ := fun τ hτ ↦ by
    rcases le_or_gt τ τp with hle | hgt
    · exact hpos_le_τp τ ⟨hτ.1, hle⟩
    · rw [← hρ_zero]; exact hsa_ge_τp hgt.le hρ_mem.1 hτ.2
  have hleast : IsLeast {τ : ℝ | 1 < τ ∧ absLobePos r a τ ≤ 0} ρ :=
    ⟨⟨h1_lt_τp.trans hτp_lt_ρ, hρ_zero.le⟩, fun τ hτ ↦ by
      by_contra! hlt; exact absurd (hpos_lt_ρ τ ⟨hτ.1, hlt⟩) (not_lt.2 hτ.2)⟩
  rw [absLobeRatio_def, hleast.csInf_eq]
  exact ⟨hτp_lt_ρ, hρ_mem.2, hρ_zero, hpos_lt_ρ, by
    rw [← hvel_τp]
    exact strictAntiOn_absLobeVel hr ha (mem_Ioi.2 hτp_pos) (mem_Ioi.2 (by linarith)) hτp_lt_ρ,
    hvel_τp⟩
private def lobeLyap (r a τ : ℝ) : ℝ := τ ^ 2 * absLobePos r a τ + (τ * absLobeVel r a τ + 2 *
  absLobePos r a τ) ^ 2 / 2 + (r - 3) * (absLobePos r a τ) ^ 2
private lemma hasDerivAt_lobeLyap {r a τ : ℝ} (hr : 1 < r) (hτ : 0 < τ) : HasDerivAt (lobeLyap r a)
    ((3 - r) * τ * (absLobeVel r a τ) ^ 2) τ := by
  have hdP := hasDerivAt_absLobePos hr a hτ
  have hdV := hasDerivAt_absLobeVel (r := r) a hτ
  have hd_in := ((hasDerivAt_id τ).mul hdV).add (hdP.const_mul 2)
  refine (((((hasDerivAt_pow 2 τ).mul hdP).add ((hd_in.pow 2).div_const 2)).add ((hdP.pow
    2).const_mul (r - 3))).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  have hpow : τ * τ ^ (-r - 1) = τ ^ (-r) :=
    (by rw [mul_comm, ← Real.rpow_add_one hτ.ne']; congr 1; ring)
  have hode : τ * (-r * (a + 1 / (r + 1)) * τ ^ (-r - 1) - 1 / (r + 1)) = -r * absLobeVel r a τ -
    τ := by
    rw [absLobeVel_def, show τ * (-r * (a + 1 / (r + 1)) * τ ^ (-r - 1) - 1 / (r + 1)) = -r * (a +
      1 / (r + 1)) * (τ * τ ^ (-r - 1)) - τ / (r + 1) by ring, hpow]
    field_simp [show r + 1 ≠ 0 by linarith]; ring
  dsimp only [Pi.add_apply, Pi.mul_apply, id_eq]
  linear_combination (τ * absLobeVel r a τ + 2 * absLobePos r a τ) * hode
private lemma lobeLyap_end_ge {r a : ℝ} (hr1 : 1 < r) (hr3 : r ≤ 3) (ha : 0 < a) : a ^ 2 / 2 + (3 -
    r) * a ^ 3 / (8 * (r * a + 1)) ≤ (absLobeRatio r a) ^ 4 * (-absLobeVel r a (absLobeRatio r a) /
    absLobeRatio r a) ^ 2 / 2 := by
  obtain ⟨hτp_lt, _, hρ_zero, _, hvel_neg, _⟩ := absLobeRatio_spec hr1 ha
  set ρ := absLobeRatio r a
  have hρ_pos : 0 < ρ := zero_lt_one.trans ((Real.one_lt_rpow (by nlinarith) (by positivity)).trans
    hτp_lt)
  set δa := a / (2 * (r * a + 1)); have hδa_pos : 0 < δa := (by positivity)
  have hvel_mid : ∀ τ ∈ Icc 1 (1 + δa), a / 2 ≤ absLobeVel r a τ := fun τ hτ ↦ by
    have hle : (r * a + 1) * (τ - 1) ≤ a / 2 := (mul_le_mul_of_nonneg_left (show τ - 1 ≤ δa
      by linarith [hτ.2]) (by positivity)).trans_eq
      (by dsimp [δa]; field_simp [show r * a + 1 ≠ 0 by positivity])
    linarith [absLobeVel_ge_sub hr1 ha hτ.1]
  have hmid_lt_ρ : 1 + δa < ρ := by
    by_contra! hle
    have hpos := (half_pos ha).trans_le (hvel_mid (1 + δa) ⟨by linarith, le_rfl⟩)
    rcases eq_or_lt_of_le hle with h_eq | h_lt
    · rw [h_eq] at hvel_neg; linarith
    · linarith [strictAntiOn_absLobeVel hr1 ha (mem_Ioi.2 hρ_pos) (mem_Ioi.2 (by positivity)) h_lt]
  set slope := (3 - r) * a ^ 2 / 4
  have hstep1 := monotoneOn_Icc_of_hasDerivAt_nonneg (a := 1) (b := 1 + δa)
    (fun u ↦ (3 - r) * u * (absLobeVel r a u) ^ 2 - slope * 1)
    (fun u hu ↦ ((hasDerivAt_lobeLyap (a := a) hr1 (by linarith [hu.1])).sub ((hasDerivAt_id
      u).const_mul slope)).continuousAt.continuousWithinAt)
    (fun u hu ↦ (hasDerivAt_lobeLyap (a := a) hr1 (by linarith [hu.1])).sub ((hasDerivAt_id
      u).const_mul slope))
    (fun u hu ↦ by
      have hv2 := pow_le_pow_left₀ (by positivity) (hvel_mid u ⟨hu.1.le, hu.2.le⟩) 2
      have hp : (3 - r) * 1 * (a / 2) ^ 2 ≤ (3 - r) * u * (absLobeVel r a u) ^ 2 := mul_le_mul
        (mul_le_mul_of_nonneg_left hu.1.le (by linarith)) hv2 (by positivity) (by nlinarith [hu.1])
      linarith [show (3 - r) * 1 * (a / 2) ^ 2 = slope * 1 by dsimp [slope]; ring])
    ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  have hstep2 := monotoneOn_Icc_of_hasDerivAt_nonneg (a := 1 + δa) (b := ρ) (fun u ↦ (3 - r) * u *
    (absLobeVel r a u) ^ 2) (fun u hu ↦ (hasDerivAt_lobeLyap (a := a) hr1
    (by linarith [hu.1])).continuousAt.continuousWithinAt) (fun u hu ↦ hasDerivAt_lobeLyap (a := a)
    hr1 (by linarith [hu.1])) (fun u hu ↦ mul_nonneg (mul_nonneg (by linarith)
    (by linarith [hu.1])) (sq_nonneg _)) ⟨le_rfl, hmid_lt_ρ.le⟩ ⟨hmid_lt_ρ.le, le_rfl⟩ hmid_lt_ρ.le
  have hL1 : lobeLyap r a 1 = a ^ 2 / 2 :=
    (by dsimp [lobeLyap]; rw [absLobePos_one, absLobeVel_one (by linarith)]; ring)
  have hLρ : lobeLyap r a ρ = ρ ^ 4 * (-absLobeVel r a ρ / ρ) ^ 2 / 2 :=
    (by dsimp [lobeLyap]; rw [hρ_zero]; field_simp [hρ_pos.ne']; ring)
  have hinc : slope * ((1 + δa) - 1) = (3 - r) * a ^ 3 / (8 * (r * a + 1)) :=
    (by dsimp [slope, δa]; field_simp [show r * a + 1 ≠ 0 by positivity]; ring)
  have h1' : lobeLyap r a 1 - slope * 1 ≤ lobeLyap r a (1 + δa) - slope * (1 + δa) := hstep1
  linarith
private lemma absDampedZero_invariants {r : ℝ} (hr1 : 1 < r) (hr3 : r ≤ 3) (k : ℕ) : 1 < zTime r
    k ∧ 0 < zAmp r k ∧ 2 ≤ (zTime r k) ^ 2 * zAmp r k ∧ 2 * (r + 1) * ((k : ℝ) + 1) ≤ (zTime r k) ^
    (r + 1) := by
  induction k with
  | zero =>
    dsimp [zTime, zAmp]; rw [absDampedZeroTime_def, absDampedZeroPair_def]; dsimp only
    have hrp1 : 0 < r + 1 := (by linarith)
    have ht0_sq : (Real.sqrt (2 * (r + 1))) ^ 2 = 2 * (r + 1) := Real.sq_sqrt (by positivity)
    have ht0_gt1 : 1 < Real.sqrt (2 * (r + 1)) := Real.lt_sqrt_of_sq_lt
      (by linarith : (1 : ℝ) ^ 2 < 2 * (r + 1))
    refine ⟨ht0_gt1, by positivity, by rw [ht0_sq]; field_simp [hrp1.ne']; norm_num, ?_⟩
    have hpow := Real.rpow_le_rpow_of_exponent_le ht0_gt1.le (show (2 : ℝ) ≤ r + 1 by linarith)
    rw [Real.rpow_two, ht0_sq] at hpow; push_cast; linarith
  | succ k ih =>
    obtain ⟨htk_gt1, hak_pos, hprod_ge2, hpow_ge⟩ := ih
    have htk_pos : 0 < zTime r k := zero_lt_one.trans htk_gt1; set ρ := absLobeRatio r (zAmp r k)
    have hstep_t : zTime r (k + 1) = zTime r k * ρ := rfl
    have hstep_a : zAmp r (k + 1) = -absLobeVel r (zAmp r k) ρ / ρ := rfl
    obtain ⟨hτp_lt, _, _, _, hvel_neg, _⟩ := absLobeRatio_spec hr1 hak_pos
    have h1_lt_ρ : 1 < ρ := (Real.one_lt_rpow (by nlinarith) (by positivity)).trans hτp_lt
    have hρ_pos : 0 < ρ := zero_lt_one.trans h1_lt_ρ
    have hprod_succ : 2 ≤ (zTime r (k + 1)) ^ 2 * zAmp r (k + 1) := by
      have hmul := mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right (by positivity)).trans
        (lobeLyap_end_ge hr1 hr3 hak_pos)) (by positivity : 0 ≤ (zTime r k) ^ 4)
      have h4 : (2 : ℝ) ^ 2 ≤ ((zTime r (k + 1)) ^ 2 * zAmp r (k + 1)) ^ 2 :=
        (by rw [hstep_t, hstep_a]; nlinarith)
      have hpos_p : 0 < (zTime r (k + 1)) ^ 2 * zAmp r (k + 1) := by
        rw [hstep_t, hstep_a]; exact mul_pos (by positivity) (div_pos (neg_pos.2 hvel_neg) hρ_pos)
      nlinarith
    refine ⟨by rw [hstep_t]; nlinarith,
      by rw [hstep_a]; exact div_pos (neg_pos.2 hvel_neg) hρ_pos, hprod_succ, ?_⟩
    have hρ_pow : 1 + (r + 1) * zAmp r k < ρ ^ (r + 1) := by
      have hp := Real.rpow_lt_rpow (by positivity) hτp_lt (by linarith : 0 < r + 1)
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith), Real.rpow_one] at hp
    have htk_rm1 : 1 ≤ (zTime r k) ^ (r - 1) := Real.one_le_rpow htk_gt1.le (by linarith)
    have hge2 : 2 ≤ (zTime r k) ^ (r + 1) * zAmp r k := by
      rw [show (zTime r k) ^ (r + 1) * zAmp r k =
          ((zTime r k) ^ 2 * zAmp r k) * (zTime r k) ^ (r - 1) by
        rw [mul_right_comm, ← Real.rpow_natCast (zTime r k) 2, ← Real.rpow_add htk_pos]
        congr 2; push_cast; ring]; nlinarith
    rw [hstep_t, Real.mul_rpow htk_pos.le hρ_pos.le]
    have hmul_pow := mul_lt_mul_of_pos_left hρ_pow (Real.rpow_pos_of_pos htk_pos (r + 1))
    push_cast; nlinarith
private lemma strictMono_absDampedZeroTime {r : ℝ} (hr1 : 1 < r) (hr3 : r ≤ 3) :
    StrictMono (zTime r) :=
  strictMono_nat_of_lt_succ fun k ↦ by
    obtain ⟨htk_gt1, hak_pos, _, _⟩ := absDampedZero_invariants hr1 hr3 k
    exact lt_mul_of_one_lt_right (zero_lt_one.trans htk_gt1) ((Real.one_lt_rpow (by nlinarith)
      (by positivity)).trans (absLobeRatio_spec hr1 hak_pos).1)
private lemma exists_le_absDampedZeroTime {r : ℝ} (hr1 : 1 < r) (hr3 : r ≤ 3) (T : ℝ) : ∃ k : ℕ,
    T ≤ zTime r k := by
  rcases le_or_gt T 1 with hT1 | hT1
  · exact ⟨0, hT1.trans (absDampedZero_invariants hr1 hr3 0).1.le⟩
  · obtain ⟨k, hk⟩ := exists_nat_gt (T ^ (r + 1) / (2 * (r + 1)))
    have hk' : T ^ (r + 1) ≤ (zTime r k) ^ (r + 1) := by
      linarith [(div_lt_iff₀ (by linarith : 0 < 2 * (r + 1))).1 hk, (absDampedZero_invariants hr1
        hr3 k).2.2.2]
    have hpos_T : 0 < T := zero_lt_one.trans hT1
    have hpos_tk : 0 < zTime r k := zero_lt_one.trans (absDampedZero_invariants hr1 hr3 k).1
    have hpow := Real.rpow_le_rpow (by positivity) hk' (show 0 ≤ 1 / (r + 1) by positivity)
    rw [← Real.rpow_mul hpos_T.le, ← Real.rpow_mul hpos_tk.le, mul_one_div_cancel (by linarith),
      Real.rpow_one, Real.rpow_one] at hpow
    exact ⟨k, hpow⟩
private lemma dyadic_sum_ge_quarter {t : ℕ → ℝ} (hmono : StrictMono t) {K M : ℕ} (htK : 0 < t K)
    (hKM : K < M) (hge : 2 * t K ≤ t M) (hmin : ∀ j : ℕ, K ≤ j → j < M → t j < 2 * t K) : (1 / 4 :
    ℝ) ≤ ∑ k ∈ Finset.Ico K M, (t (k + 1) - t k) / t (k + 1) := by
  have hnonneg : ∀ k ∈ Finset.Ico K M, 0 ≤ (t (k + 1) - t k) / t (k + 1) := fun k hk ↦ div_nonneg
    (sub_nonneg.2 (hmono (Nat.lt_succ_self k)).le) (htK.trans (hmono ((Finset.mem_Ico.1
    hk).1.trans_lt (Nat.lt_succ_self k)))).le
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt hKM))
  rcases le_or_gt (2 * t m) (t (m + 1)) with hjump | hsmall
  · refine (show (1 / 4 : ℝ) ≤ (t (m + 1) - t m) / t (m + 1) from ?_).trans (Finset.single_le_sum
      hnonneg (Finset.mem_Ico.2 ⟨Nat.le_of_lt_succ hKM, Nat.lt_succ_self m⟩))
    rw [div_le_div_iff₀ (by norm_num) (htK.trans (hmono hKM))]; linarith
  · have htm1_lt : t (m + 1) < 4 * t K :=
      (by linarith [hmin m (Nat.le_of_lt_succ hKM) (Nat.lt_succ_self m)])
    have hterm_ge : ∀ k ∈ Finset.Ico K (m + 1), (t (k + 1) - t k) / (4 * t K) ≤ (t (k + 1) - t k) /
      t (k + 1) := fun k hk ↦ div_le_div_of_nonneg_left (sub_nonneg.2 (hmono (Nat.lt_succ_self
      k)).le) (htK.trans (hmono ((Finset.mem_Ico.1 hk).1.trans_lt (Nat.lt_succ_self k))))
      ((hmono.monotone (Finset.mem_Ico.1 hk).2).trans htm1_lt.le)
    calc (1 / 4 : ℝ) ≤ (t (m + 1) - t K) / (4 * t K) := by
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
      _ = ∑ k ∈ Finset.Ico K (m + 1), (t (k + 1) - t k) / (4 * t K) := by
          rw [← Finset.sum_div, Finset.sum_Ico_sub t hKM.le]
      _ ≤ ∑ k ∈ Finset.Ico K (m + 1), (t (k + 1) - t k) / t (k + 1) := Finset.sum_le_sum hterm_ge
private lemma step_zeroLyapunov_ge {r : ℝ} (hr1 : 1 < r) (hr3 : r ≤ 3) (k : ℕ) : (3 - r) / 2 *
    (zAmp r k / (r * zAmp r k + 1)) ≤ ((zTime r (k + 1)) ^ 2 * zAmp r (k + 1)) ^ 2 / 2 - ((zTime r
    k) ^ 2 * zAmp r k) ^ 2 / 2 := by
  obtain ⟨_, hak_pos, hprod_ge2, _⟩ := absDampedZero_invariants hr1 hr3 k
  have hmul := mul_le_mul_of_nonneg_left (lobeLyap_end_ge hr1 hr3 hak_pos)
    (by positivity : 0 ≤ (zTime r k) ^ 4)
  have hRHS : (zTime r k) ^ 4 * ((absLobeRatio r (zAmp r k)) ^ 4 * (-absLobeVel r (zAmp r k)
    (absLobeRatio r (zAmp r k)) / absLobeRatio r (zAmp r k)) ^ 2 / 2) = ((zTime r (k + 1)) ^ 2 *
    zAmp r (k + 1)) ^ 2 / 2 := (by dsimp [zTime, zAmp, absDampedZeroTime, absDampedZeroPair]; ring)
  have hid : (zTime r k) ^ 4 * ((3 - r) * (zAmp r k) ^ 3 / (8 * (r * zAmp r k + 1))) = (((zTime r
    k) ^ 2 * zAmp r k) ^ 2 / 4) * ((3 - r) / 2 * (zAmp r k / (r * zAmp r k + 1))) :=
    (by field_simp [show r * zAmp r k + 1 ≠ 0 by positivity]; ring)
  have h4 : 4 ≤ ((zTime r k) ^ 2 * zAmp r k) ^ 2 := (by nlinarith)
  have hinc := le_mul_of_one_le_left
    (by positivity : 0 ≤ (3 - r) / 2 * (zAmp r k / (r * zAmp r k + 1)))
    (by linarith : 1 ≤ ((zTime r k) ^ 2 * zAmp r k) ^ 2 / 4)
  linarith [show (zTime r k) ^ 4 * ((zAmp r k) ^ 2 / 2) = ((zTime r k) ^ 2 * zAmp r k) ^ 2 / 2 by
    ring]
private lemma exists_gt_zeroLyapunov_of_lt_three {r : ℝ} (hr1 : 1 < r) (hr3 : r < 3) (B : ℝ) : ∃ k
    : ℕ, B ≤ ((zTime r k) ^ 2 * zAmp r k) ^ 2 / 2 := by
  set E : ℕ → ℝ := fun k ↦ ((zTime r k) ^ 2 * zAmp r k) ^ 2 / 2
  have hmono_t := strictMono_absDampedZeroTime hr1 hr3.le; by_contra! hlt
  have hB_pos : 0 < B := (show 0 ≤ E 0 by dsimp [E]; positivity).trans_lt (hlt 0)
  obtain ⟨K₀, hK₀⟩ := exists_le_absDampedZeroTime hr1 hr3.le (Real.sqrt (r * Real.sqrt (2 * B)))
  have hra_le1 : ∀ k : ℕ, K₀ ≤ k → r * zAmp r k ≤ 1 := fun k hk ↦ by
    obtain ⟨htk_gt1, _, _, _⟩ := absDampedZero_invariants hr1 hr3.le k
    have htk_sq : r * Real.sqrt (2 * B) ≤ (zTime r k) ^ 2 := by
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hK₀.trans (hmono_t.monotone hk)) 2
      rwa [Real.sq_sqrt (by positivity)] at hsq
    have hprod_le : (zTime r k) ^ 2 * zAmp r k ≤ Real.sqrt (2 * B) := Real.le_sqrt_of_sq_le
      (by linarith [hlt k])
    exact le_of_mul_le_mul_right (show (r * zAmp r k) * (zTime r k) ^ 2 ≤ 1 * (zTime r k) ^ 2
      by nlinarith) (by positivity)
  set c_step := (3 - r) / (32 * (r + 1)); have hc_pos : 0 < c_step := by dsimp [c_step]; positivity
  have hdyadic : ∀ K : ℕ, K₀ ≤ K → ∃ M : ℕ, K < M ∧ E K + c_step ≤ E M := fun K hK ↦ by
    obtain ⟨M₀, hM₀⟩ := exists_le_absDampedZeroTime hr1 hr3.le (2 * zTime r K)
    let S : Set ℕ := {m : ℕ | K < m ∧ 2 * zTime r K ≤ zTime r m}
    have hS_ne : S.Nonempty := ⟨max M₀ (K + 1), Nat.lt_of_lt_of_le (Nat.lt_succ_self K)
      (le_max_right _ _), hM₀.trans (hmono_t.monotone (le_max_left _ _))⟩
    set M := sInf S; have hM_mem : M ∈ S := Nat.sInf_mem hS_ne
    have hM_min : ∀ j : ℕ, K ≤ j → j < M → zTime r j < 2 * zTime r K := fun j hjK hjM ↦ by
      rcases eq_or_lt_of_le hjK with rfl | hK_lt_j
      · linarith [(absDampedZero_invariants hr1 hr3.le K).1]
      · by_contra! hge; have hle := Nat.sInf_le (s := S) ⟨hK_lt_j, hge⟩; omega
    have hq := dyadic_sum_ge_quarter hmono_t (zero_lt_one.trans (absDampedZero_invariants hr1
      hr3.le K).1) hM_mem.1 hM_mem.2 hM_min
    have hterm : ∀ k ∈ Finset.Ico K M,
        (3 - r) / (8 * (r + 1)) * ((zTime r (k + 1) - zTime r k) / zTime r (k + 1)) ≤
        E (k + 1) - E k := fun k hk ↦ by
      obtain ⟨htk_gt1, hak_pos, _, _⟩ := absDampedZero_invariants hr1 hr3.le k
      obtain ⟨_, hρ_ub, _, _, _, _⟩ := absLobeRatio_spec hr1 hak_pos
      have htk1_pos : 0 < zTime r (k + 1) := zero_lt_one.trans (absDampedZero_invariants hr1 hr3.le
        (k + 1)).1
      have hdiff_le : zTime r (k + 1) - zTime r k ≤ 2 * (r + 1) * zAmp r k * zTime r (k + 1) :=
        (show zTime r k * absLobeRatio r (zAmp r k) - zTime r k ≤ 2 * (r + 1) * zAmp r k * zTime r
        k by nlinarith).trans (mul_le_mul_of_nonneg_left (hmono_t (Nat.lt_succ_self k)).le
        (by positivity))
      have hdiv_le : (zTime r (k + 1) - zTime r k) / (2 * (r + 1) * zTime r (k + 1)) ≤ zAmp r k :=
        by
        rw [div_le_iff₀ (by positivity)]; linarith
      have ha_div : zAmp r k / 2 ≤ zAmp r k / (r * zAmp r k + 1) := div_le_div_of_nonneg_left
        hak_pos.le (by positivity) (by linarith [hra_le1 k (hK.trans (Finset.mem_Ico.1 hk).1)])
      have hcomb : (3 - r) / (8 * (r + 1)) * ((zTime r (k + 1) - zTime r k) / zTime r (k + 1)) ≤
        (3 - r) / 2 * (zAmp r k / 2) := by
        rw [show (3 - r) / (8 * (r + 1)) * ((zTime r (k + 1) - zTime r k) / zTime r (k + 1)) =
            (3 - r) / 4 * ((zTime r (k + 1) - zTime r k) / (2 * (r + 1) * zTime r (k + 1))) by
          field_simp [htk1_pos.ne', show r + 1 ≠ 0 by linarith]; ring,
          show (3 - r) / 2 * (zAmp r k / 2) = (3 - r) / 4 * zAmp r k by ring]
        exact mul_le_mul_of_nonneg_left hdiv_le (by positivity)
      exact (hcomb.trans (mul_le_mul_of_nonneg_left ha_div (by positivity))).trans
        (step_zeroLyapunov_ge hr1 hr3.le k)
    have hsum_le := Finset.sum_le_sum hterm
    rw [← Finset.mul_sum, Finset.sum_Ico_sub E hM_mem.1.le] at hsum_le
    have hmul_q := mul_le_mul_of_nonneg_left hq (show 0 ≤ (3 - r) / (8 * (r + 1)) by positivity)
    have hcs : (3 - r) / (8 * (r + 1)) * (1 / 4) = c_step :=
      (by dsimp [c_step]; field_simp [show r + 1 ≠ 0 by linarith]; ring)
    exact ⟨M, hM_mem.1, by linarith⟩
  have hiter : ∀ n : ℕ, ∃ K : ℕ, K₀ ≤ K ∧ E K₀ + (n : ℝ) * c_step ≤ E K := fun n ↦ by
    induction n with
    | zero => exact ⟨K₀, le_rfl, by simp⟩
    | succ n ih =>
      obtain ⟨K, hKK₀, hEK⟩ := ih; obtain ⟨M, hKM, hEM⟩ := hdyadic K hKK₀
      exact ⟨M, hKK₀.trans hKM.le, by push_cast; linarith⟩
  obtain ⟨N, hN⟩ := exists_nat_gt ((B - E K₀) / c_step); obtain ⟨K, _, hEK⟩ := hiter N
  have hgt : B < E K := (by linarith [(div_lt_iff₀ hc_pos).1 hN]); exact not_lt.2 (hlt K).le hgt
/-- Piecewise-smooth position trajectory `X(t)` of
`\ddot{X} + (r / t) \dot{X} + \mathrm{sgn}(X) = 0` (`1 < r \le 3`, `X(0) = 1`, `\dot{X}(0) = 0`). -/
def absDampedPos (r t : ℝ) : ℝ :=
  if t ≤ absDampedZeroTime r 0 then 1 - t ^ 2 / (2 * (r + 1))
  else let j := sInf {m : ℕ | t ≤ absDampedZeroTime r (m + 1)}
    (-1 : ℝ) ^ (j + 1) * (absDampedZeroTime r j) ^ 2 * absLobePos r (absDampedZeroPair r j).2 (t /
      absDampedZeroTime r j)
/-- Defining formula for `Optimization.absDampedPos`. -/
theorem absDampedPos_def (r t : ℝ) :
    absDampedPos r t = if t ≤ absDampedZeroTime r 0 then 1 - t ^ 2 / (2 * (r + 1))
      else let j := sInf {m : ℕ | t ≤ absDampedZeroTime r (m + 1)}
        (-1 : ℝ) ^ (j + 1) * (absDampedZeroTime r j) ^ 2 * absLobePos r (absDampedZeroPair r j).2
          (t / absDampedZeroTime r j) := rfl
/-- Initial position `absDampedPos r 0 = 1`. -/
@[simp] theorem absDampedPos_zero (r : ℝ) : absDampedPos r 0 = 1 := by
  have ht0 : 0 ≤ absDampedZeroTime r 0 :=
    (by rw [absDampedZeroTime_def, absDampedZeroPair_def]; exact Real.sqrt_nonneg _)
  rw [absDampedPos_def, ite_eq_left_iff.2 fun h ↦ absurd ht0 h]; simp
/-- Piecewise-smooth velocity trajectory `\dot{X}(t)` of
`\ddot{X} + (r / t) \dot{X} + \mathrm{sgn}(X) = 0` (`1 < r \le 3`, `\dot{X}(0) = 0`). -/
def absDampedVel (r t : ℝ) : ℝ :=
  if t ≤ absDampedZeroTime r 0 then -t / (r + 1)
  else let j := sInf {m : ℕ | t ≤ absDampedZeroTime r (m + 1)}
    (-1 : ℝ) ^ (j + 1) * absDampedZeroTime r j * absLobeVel r (absDampedZeroPair r j).2 (t /
      absDampedZeroTime r j)
/-- Defining formula for `Optimization.absDampedVel`. -/
theorem absDampedVel_def (r t : ℝ) :
    absDampedVel r t = if t ≤ absDampedZeroTime r 0 then -t / (r + 1)
      else let j := sInf {m : ℕ | t ≤ absDampedZeroTime r (m + 1)}
        (-1 : ℝ) ^ (j + 1) * absDampedZeroTime r j * absLobeVel r (absDampedZeroPair r j).2 (t /
          absDampedZeroTime r j) := rfl
/-- Initial velocity `absDampedVel r 0 = 0`. -/
@[simp] theorem absDampedVel_zero (r : ℝ) : absDampedVel r 0 = 0 := by
  have ht0 : 0 ≤ absDampedZeroTime r 0 :=
    (by rw [absDampedZeroTime_def, absDampedZeroPair_def]; exact Real.sqrt_nonneg _)
  rw [absDampedVel_def, ite_eq_left_iff.2 fun h ↦ absurd ht0 h]; simp
/-- Modified Lyapunov energy `t^2 |X(t)| + (t \dot{X}(t) + 2 X(t))^2 / 2 + (r - 3) X(t)^2`. -/
def absDampedLyapunov (r t : ℝ) : ℝ := t ^ 2 * |absDampedPos r t| + (t * absDampedVel r t + 2 *
  absDampedPos r t) ^ 2 / 2 + (r - 3) * (absDampedPos r t) ^ 2
/-- Defining formula for `Optimization.absDampedLyapunov`. -/
theorem absDampedLyapunov_def (r t : ℝ) : absDampedLyapunov r t = t ^ 2 * |absDampedPos r t| + (t *
  absDampedVel r t + 2 * absDampedPos r t) ^ 2 / 2 + (r - 3) * (absDampedPos r t) ^ 2 := rfl
/-- Initial Lyapunov value `absDampedLyapunov r 0 = r - 1`. -/
@[simp] theorem absDampedLyapunov_zero (r : ℝ) : absDampedLyapunov r 0 = r - 1 := by
  rw [absDampedLyapunov_def, absDampedPos_zero, absDampedVel_zero]; norm_num; ring
private lemma absDamped_eq_on_lobe {r : ℝ} (hr1 : 1 < r) (hr3 : r ≤ 3) (k : ℕ) {t : ℝ} (ht : t ∈
    Icc (zTime r k) (zTime r (k + 1))) : absDampedPos r t = (-1 : ℝ) ^ (k + 1) * (zTime r k) ^ 2 *
    absLobePos r (zAmp r k) (t / zTime r k) ∧ absDampedVel r t = (-1 : ℝ) ^ (k + 1) * zTime r k *
    absLobeVel r (zAmp r k) (t / zTime r k) := by
  have hmono := strictMono_absDampedZeroTime hr1 hr3
  have htk_pos : 0 < zTime r k := zero_lt_one.trans (absDampedZero_invariants hr1 hr3 k).1
  rcases eq_or_lt_of_le ht.1 with rfl | htk_lt
  · rw [div_self htk_pos.ne', absLobePos_one, mul_zero, absLobeVel_one (by linarith)]
    cases k with
    | zero =>
      dsimp [zTime, zAmp]
      rw [absDampedPos_def, absDampedVel_def, ite_eq_left_iff.2 fun h ↦ absurd le_rfl h,
        ite_eq_left_iff.2 fun h ↦ absurd le_rfl h, absDampedZeroTime_def, absDampedZeroPair_def]
      dsimp only; rw [Real.sq_sqrt (by positivity), div_self (by positivity), sub_self]
      exact ⟨rfl, by ring⟩
    | succ i =>
      have ht0_lt : ¬ zTime r (i + 1) ≤ zTime r 0 := not_le.2 (hmono (Nat.succ_pos i))
      have hsInf_eq : sInf {m : ℕ | zTime r (i + 1) ≤ zTime r (m + 1)} = i :=
        IsLeast.csInf_eq ⟨(le_rfl : zTime r (i + 1) ≤ _), fun m hm ↦ by
          by_contra! hlt; exact absurd hm (not_le.2 (hmono (Nat.succ_lt_succ hlt)))⟩
      obtain ⟨_, _, hρ_zero, _, _, _⟩ := absLobeRatio_spec hr1 (absDampedZero_invariants hr1 hr3
        i).2.1
      have hti_pos : 0 < zTime r i := zero_lt_one.trans (absDampedZero_invariants hr1 hr3 i).1
      set ρ := absLobeRatio r (zAmp r i); have hstep_t : zTime r (i + 1) = zTime r i * ρ := rfl
      have hstep_a : zAmp r (i + 1) = -absLobeVel r (zAmp r i) ρ / ρ := rfl
      have hρ_pos : 0 < ρ := (by nlinarith)
      rw [absDampedPos_def, absDampedVel_def, ite_eq_right_iff.2 fun h ↦ absurd h ht0_lt,
        ite_eq_right_iff.2 fun h ↦ absurd h ht0_lt]; dsimp only
      change (-1 : ℝ) ^ (sInf {m : ℕ | zTime r (i + 1) ≤ zTime r (m + 1)} + 1) * _ * _ = 0 ∧ (-1 :
        ℝ) ^ (sInf {m : ℕ | zTime r (i + 1) ≤ zTime r (m + 1)} + 1) * _ * _ = _
      rw [hsInf_eq, show zTime r (i + 1) / zTime r i = ρ by
        rw [hstep_t, mul_div_cancel_left₀ _ hti_pos.ne'], hρ_zero, mul_zero, hstep_t, hstep_a]
      exact ⟨rfl, by rw [pow_succ (-1 : ℝ) (i + 1)]; field_simp [hρ_pos.ne']⟩
  · have ht0_lt : ¬ t ≤ zTime r 0 := not_le.2 ((hmono.monotone (Nat.zero_le k)).trans_lt htk_lt)
    have hsInf_eq : sInf {m : ℕ | t ≤ zTime r (m + 1)} = k :=
      IsLeast.csInf_eq ⟨ht.2, fun m hm ↦ by
        by_contra! hlt; have htm : t ≤ zTime r (m + 1) := hm
        linarith [hmono.monotone (Nat.succ_le_of_lt hlt)]⟩
    rw [absDampedPos_def, absDampedVel_def, ite_eq_right_iff.2 fun h ↦ absurd h ht0_lt,
      ite_eq_right_iff.2 fun h ↦ absurd h ht0_lt]; dsimp only
    change (-1 : ℝ) ^ (sInf {m : ℕ | t ≤ zTime r (m + 1)} + 1) * _ * _ = _ ∧ (-1 : ℝ) ^ (sInf {m :
      ℕ | t ≤ zTime r (m + 1)} + 1) * _ * _ = _
    rw [hsInf_eq]; exact ⟨rfl, rfl⟩
private lemma lobe_piece_regularity {r : ℝ} (hr1 : 1 < r) (hr3 : r ≤ 3) (k : ℕ) : (∀ t ∈ Icc (zTime
    r k) (zTime r (k + 1)), HasDerivWithinAt (absDampedPos r) (absDampedVel r t) (Icc (zTime r k)
    (zTime r (k + 1))) t) ∧ ContinuousOn (absDampedVel r) (Icc (zTime r k) (zTime r (k + 1))) := by
  have htk_pos : 0 < zTime r k := zero_lt_one.trans (absDampedZero_invariants hr1 hr3 k).1
  have heq_pos : EqOn (absDampedPos r) (fun u : ℝ ↦ (-1 : ℝ) ^ (k + 1) * (zTime r k) ^ 2 *
    absLobePos r (zAmp r k) (u / zTime r k)) (Icc (zTime r k) (zTime r (k + 1))) := fun u hu ↦
    (absDamped_eq_on_lobe hr1 hr3 k hu).1
  have heq_vel : EqOn (absDampedVel r) (fun u : ℝ ↦ (-1 : ℝ) ^ (k + 1) * zTime r k * absLobeVel r
    (zAmp r k) (u / zTime r k)) (Icc (zTime r k) (zTime r (k + 1))) := fun u hu ↦
    (absDamped_eq_on_lobe hr1 hr3 k hu).2
  refine ⟨fun t ht ↦ ?_, ContinuousOn.congr (fun t ht ↦ ?_) heq_vel⟩
  · have hd : HasDerivAt (fun u : ℝ ↦ (-1 : ℝ) ^ (k + 1) * (zTime r k) ^ 2 * absLobePos r (zAmp r
      k) (u / zTime r k)) ((-1 : ℝ) ^ (k + 1) * zTime r k * absLobeVel r (zAmp r k) (t / zTime r
      k)) t := by
      refine (((hasDerivAt_absLobePos hr1 (zAmp r k) (div_pos (htk_pos.trans_le ht.1)
        htk_pos)).comp t ((hasDerivAt_id t).div_const (zTime r k))).const_mul ((-1 : ℝ) ^ (k + 1) *
        (zTime r k) ^ 2)).congr_deriv ?_
      field_simp [htk_pos.ne']
    rw [heq_vel ht]; exact hd.hasDerivWithinAt.congr heq_pos (heq_pos ht)
  · exact ((((hasDerivAt_absLobeVel (r := r) (zAmp r k) (div_pos (htk_pos.trans_le ht.1)
      htk_pos)).comp t ((hasDerivAt_id t).div_const (zTime r k))).const_mul ((-1 : ℝ) ^ (k + 1) *
      zTime r k)).continuousAt).continuousWithinAt
private lemma lobe_nhdsLE_nhdsGE {r t : ℝ} (hr1 : 1 < r) (hr3 : r ≤ 3) : ((t ≤ zTime r 0 ∧ Iic
    (zTime r 0) ∈ 𝓝[≤] t) ∨ ∃ k : ℕ, t ∈ Icc (zTime r k) (zTime r (k + 1)) ∧ Icc (zTime r k) (zTime
    r (k + 1)) ∈ 𝓝[≤] t) ∧ ((t ≤ zTime r 0 ∧ Iic (zTime r 0) ∈ 𝓝[≥] t) ∨ ∃ k : ℕ, t ∈ Icc (zTime r
    k) (zTime r (k + 1)) ∧ Icc (zTime r k) (zTime r (k + 1)) ∈ 𝓝[≥] t) := by
  have hmono := strictMono_absDampedZeroTime hr1 hr3
  rcases lt_trichotomy t (zTime r 0) with ht_lt | rfl | ht_gt
  · exact ⟨Or.inl ⟨ht_lt.le, mem_of_superset self_mem_nhdsWithin (Iic_subset_Iic.2 ht_lt.le)⟩,
      Or.inl ⟨ht_lt.le, nhdsWithin_le_nhds (Iic_mem_nhds ht_lt)⟩⟩
  · exact ⟨Or.inl ⟨le_rfl, self_mem_nhdsWithin⟩, Or.inr ⟨0, ⟨le_rfl, (hmono Nat.zero_lt_one).le⟩,
      Icc_mem_nhdsGE (hmono Nat.zero_lt_one)⟩⟩
  · obtain ⟨M, hM⟩ := exists_le_absDampedZeroTime hr1 hr3 t
    let S : Set ℕ := {m : ℕ | t ≤ zTime r (m + 1)}
    have hS_ne : S.Nonempty := ⟨M, hM.trans (hmono (Nat.lt_succ_self M)).le⟩
    obtain ⟨k, hk_def⟩ : ∃ k : ℕ, sInf S = k := ⟨sInf S, rfl⟩
    have hk_le : t ≤ zTime r (k + 1) := hk_def ▸ Nat.sInf_mem hS_ne
    have hk_gt : zTime r k < t := by
      cases k with
      | zero => exact ht_gt
      | succ i => by_contra! hle; have hi : sInf S ≤ i := Nat.sInf_le (s := S) hle; omega
    refine ⟨Or.inr ⟨k, ⟨hk_gt.le, hk_le⟩, ?_⟩, ?_⟩
    · rcases lt_or_eq_of_le hk_le with hlt | h_eq
      · exact nhdsWithin_le_nhds (Icc_mem_nhds hk_gt hlt)
      · rw [h_eq]; exact Icc_mem_nhdsLE (hmono (Nat.lt_succ_self k))
    · rcases lt_or_eq_of_le hk_le with hlt | h_eq
      · exact Or.inr ⟨k, ⟨hk_gt.le, hlt.le⟩, nhdsWithin_le_nhds (Icc_mem_nhds hk_gt hlt)⟩
      · rw [h_eq]; exact Or.inr ⟨k + 1, ⟨le_rfl, (hmono (Nat.lt_succ_self (k + 1))).le⟩,
          Icc_mem_nhdsGE (hmono (Nat.lt_succ_self (k + 1)))⟩
/-- Global `C^1` derivative relation `HasDerivAt (absDampedPos r) (absDampedVel r t) t`
(`1 < r \le 3`). -/
theorem hasDerivAt_absDampedPos {r : ℝ} (hr1 : 1 < r) (hr3 : r ≤ 3) (t : ℝ) : HasDerivAt
    (absDampedPos r) (absDampedVel r t) t := by
  have hd_init : HasDerivAt (fun u : ℝ ↦ 1 - u ^ 2 / (2 * (r + 1))) (-t / (r + 1)) t := by
    refine ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const (2 * (r +
      1)))).congr_deriv ?_
    field_simp [show r + 1 ≠ 0 by linarith]; ring
  have heq_init : EqOn (absDampedPos r) (fun u : ℝ ↦ 1 - u ^ 2 / (2 * (r + 1))) (Iic (zTime r 0)) :=
    fun u hu ↦ by rw [mem_Iic] at hu; rw [absDampedPos_def, ite_eq_left_iff.2 fun h ↦ absurd hu h]
  have hside : ∀ {s : Set ℝ}, ((t ≤ zTime r 0 ∧ Iic (zTime r 0) ∈ 𝓝[s] t) ∨ ∃ k : ℕ, t ∈ Icc (zTime
    r k) (zTime r (k + 1)) ∧ Icc (zTime r k) (zTime r (k + 1)) ∈ 𝓝[s] t) → HasDerivWithinAt
    (absDampedPos r) (absDampedVel r t) s t := by
    rintro s (⟨ht0, hmem⟩ | ⟨k, htk, hmem⟩)
    · rw [absDampedVel_def, ite_eq_left_iff.2 fun h ↦ absurd ht0 h]
      simpa using ((hd_init.hasDerivWithinAt.congr heq_init (heq_init
        ht0)).hasFDerivWithinAt.mono_of_mem_nhdsWithin hmem).hasDerivWithinAt
    · simpa using (((lobe_piece_regularity hr1 hr3 k).1 t
        htk).hasFDerivWithinAt.mono_of_mem_nhdsWithin hmem).hasDerivWithinAt
  obtain ⟨hleft, hright⟩ := lobe_nhdsLE_nhdsGE (t := t) hr1 hr3
  have hunion := (hside hleft).union (hside hright)
  rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
/-- Continuity of `absDampedPos r` and `absDampedVel r` (`1 < r \le 3`). -/
theorem continuous_absDampedPos_and_vel {r : ℝ} (hr1 : 1 < r) (hr3 : r ≤ 3) : Continuous
    (absDampedPos r) ∧ Continuous (absDampedVel r) := by
  refine ⟨Differentiable.continuous fun t ↦ (hasDerivAt_absDampedPos hr1 hr3 t).differentiableAt,
    continuous_iff_continuousAt.2 fun t ↦ ?_⟩
  have hcont_init : Continuous fun u : ℝ ↦ -u / (r + 1) := (by fun_prop)
  have heq_init : EqOn (absDampedVel r) (fun u : ℝ ↦ -u / (r + 1)) (Iic (zTime r 0)) :=
    fun u hu ↦ by rw [mem_Iic] at hu; rw [absDampedVel_def, ite_eq_left_iff.2 fun h ↦ absurd hu h]
  have hside : ∀ {s : Set ℝ}, ((t ≤ zTime r 0 ∧ Iic (zTime r 0) ∈ 𝓝[s] t) ∨ ∃ k : ℕ, t ∈ Icc (zTime
    r k) (zTime r (k + 1)) ∧ Icc (zTime r k) (zTime r (k + 1)) ∈ 𝓝[s] t) → ContinuousWithinAt
    (absDampedVel r) s t := by
    rintro s (⟨ht0, hmem⟩ | ⟨k, htk, hmem⟩)
    · exact (hcont_init.continuousWithinAt.congr heq_init (heq_init ht0)).mono_of_mem_nhdsWithin
        hmem
    · exact ((lobe_piece_regularity hr1 hr3 k).2 t htk).mono_of_mem_nhdsWithin hmem
  obtain ⟨hleft, hright⟩ := lobe_nhdsLE_nhdsGE (t := t) hr1 hr3
  exact continuousAt_iff_continuous_left_right.2 ⟨hside hleft, hside hright⟩
/-- Exact singular damped sign-force ODE satisfied by `(absDampedPos r, absDampedVel r)` on
`(0, t_0)` and on every open lobe `(t_k, t_{k + 1})` (`1 < r \le 3`). -/
theorem hasDerivAt_absDampedVel_on_open_lobe {r : ℝ} (hr1 : 1 < r) (hr3 : r ≤ 3) : (∀ t ∈ Ioo 0
    (absDampedZeroTime r 0), 0 < absDampedPos r t ∧ HasDerivAt (absDampedVel r) (-(r / t) *
    absDampedVel r t - 1) t) ∧ ∀ (k : ℕ), ∀ t ∈ Ioo (absDampedZeroTime r k) (absDampedZeroTime r
    (k + 1)), 0 < (-1 : ℝ) ^ (k + 1) * absDampedPos r t ∧ HasDerivAt (absDampedVel r) (-(r / t) *
    absDampedVel r t - (-1 : ℝ) ^ (k + 1)) t := by
  refine ⟨fun t ht ↦ ?_, fun k t ht ↦ ?_⟩
  · have ht0_sq : (absDampedZeroTime r 0) ^ 2 = 2 * (r + 1) :=
      (by rw [absDampedZeroTime_def, absDampedZeroPair_def]; exact Real.sq_sqrt (by positivity))
    have hpos : 0 < absDampedPos r t := by
      rw [absDampedPos_def, ite_eq_left_iff.2 fun h ↦ absurd ht.2.le h, sub_pos, div_lt_one
        (by positivity), ← ht0_sq]; exact pow_lt_pow_left₀ ht.2 ht.1.le two_ne_zero
    have hnhd : absDampedVel r =ᶠ[𝓝 t] fun u : ℝ ↦ -u / (r + 1) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
      rw [absDampedVel_def, ite_eq_left_iff.2 fun h ↦ absurd hu.2.le h]
    refine ⟨hpos, ((((hasDerivAt_id t).neg).div_const (r + 1)).congr_of_eventuallyEq
      hnhd).congr_deriv ?_⟩
    rw [absDampedVel_def, ite_eq_left_iff.2 fun h ↦ absurd ht.2.le h]
    field_simp [ht.1.ne', show r + 1 ≠ 0 by linarith]; ring
  · obtain ⟨htk_gt1, hak_pos, _, _⟩ := absDampedZero_invariants hr1 hr3 k
    have htk_pos : 0 < zTime r k := zero_lt_one.trans htk_gt1
    obtain ⟨_, _, _, hpos_lobe, _, _⟩ := absLobeRatio_spec hr1 hak_pos
    have hτ_mem : t / zTime r k ∈ Ioo 1 (absLobeRatio r (zAmp r k)) := ⟨(one_lt_div htk_pos).2
      ht.1, (div_lt_iff₀ htk_pos).2 (by rw [mul_comm]; exact ht.2)⟩
    have hboth := absDamped_eq_on_lobe hr1 hr3 k ⟨ht.1.le, ht.2.le⟩
    have hsign_sq : ((-1 : ℝ) ^ (k + 1)) ^ 2 = 1 := (by simp [← pow_mul])
    have hpos : 0 < (-1 : ℝ) ^ (k + 1) * absDampedPos r t := by
      rw [hboth.1, show (-1 : ℝ) ^ (k + 1) * ((-1 : ℝ) ^ (k + 1) * (zTime r k) ^ 2 * absLobePos r
        (zAmp r k) (t / zTime r k)) = ((-1 : ℝ) ^ (k + 1)) ^ 2 * (zTime r k) ^ 2 * absLobePos r
        (zAmp r k) (t / zTime r k) by ring, hsign_sq, one_mul]
      exact mul_pos (by positivity) (hpos_lobe _ hτ_mem)
    have hnhd : absDampedVel r =ᶠ[𝓝 t] fun u : ℝ ↦ (-1 : ℝ) ^ (k + 1) * zTime r k * absLobeVel r
      (zAmp r k) (u / zTime r k) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
      exact (absDamped_eq_on_lobe hr1 hr3 k ⟨hu.1.le, hu.2.le⟩).2
    have ht_pos : 0 < t := htk_pos.trans ht.1
    have hτ_pos : 0 < t / zTime r k := div_pos ht_pos htk_pos
    have hd := (((hasDerivAt_absLobeVel (r := r) (zAmp r k) hτ_pos).comp t ((hasDerivAt_id
      t).div_const (zTime r k))).const_mul ((-1 : ℝ) ^ (k + 1) * zTime r k)).congr_of_eventuallyEq
      hnhd
    refine ⟨hpos, hd.congr_deriv ?_⟩
    have hpow : (t / zTime r k) ^ (-r - 1) = (t / zTime r k) ^ (-r) / (t / zTime r k) :=
      (by rw [eq_div_iff hτ_pos.ne', ← Real.rpow_add_one hτ_pos.ne']; congr 1; ring)
    rw [hboth.2, absLobeVel_def, hpow]
    field_simp [htk_pos.ne', ht_pos.ne', show r + 1 ≠ 0 by linarith]; ring
/-- Unbounded growth of `absDampedLyapunov r` along zero-crossing times (`1 < r < 3`). -/
theorem exists_gt_absDampedLyapunov_of_lt_three {r : ℝ} (hr1 : 1 < r) (hr3 : r < 3) (B : ℝ) : ∃ k :
    ℕ, B ≤ absDampedLyapunov r (absDampedZeroTime r k) := by
  obtain ⟨k, hk⟩ := exists_gt_zeroLyapunov_of_lt_three hr1 hr3 B; refine ⟨k, hk.trans_eq ?_⟩
  have htk_pos : 0 < zTime r k := zero_lt_one.trans (absDampedZero_invariants hr1 hr3.le k).1
  have hboth := absDamped_eq_on_lobe hr1 hr3.le k ⟨le_rfl, (strictMono_absDampedZeroTime hr1 hr3.le
    (Nat.lt_succ_self k)).le⟩
  rw [show absDampedZeroTime r k = zTime r k from rfl, absDampedLyapunov_def, hboth.1, hboth.2,
    div_self htk_pos.ne', absLobePos_one, absLobeVel_one (by linarith)]
  have hsq : ((-1 : ℝ) ^ (k + 1)) ^ 2 = 1 := (by simp [← pow_mul])
  rw [mul_zero, abs_zero, mul_zero, zero_pow two_ne_zero, mul_zero, add_zero, zero_add]
  linear_combination -(((zTime r k) ^ 2 * zAmp r k) ^ 2 / 2) * hsq
/-- **Breakdown of $O(1 / t^2)$ convergence on `|x|` for `1 < r < 3`**: for every `1 < r < 3`,
`M : ℝ`, and `T > 0`, there exist `k : ℕ` and `t \in (t_k, t_{k + 1})` with `T \le t` and
`M \le t^2 |absDampedPos r t|`. -/
theorem exists_gt_sq_mul_abs_absDampedPos {r : ℝ} (hr1 : 1 < r) (hr3 : r < 3) (M : ℝ) {T : ℝ} (hT :
    0 < T) : ∃ (k : ℕ) (t : ℝ), t ∈ Ioo (absDampedZeroTime r k) (absDampedZeroTime r (k + 1)) ∧ T ≤
    t ∧ M ≤ t ^ 2 * |absDampedPos r t| := by
  set B_req := max (2 * max M 0) 1
  obtain ⟨K₁, hK₁⟩ := exists_gt_zeroLyapunov_of_lt_three hr1 hr3 B_req
  obtain ⟨K₂, hK₂⟩ := exists_le_absDampedZeroTime hr1 hr3.le (max (T + 2) (Real.sqrt (max M 0)))
  set k := max K₁ K₂
  have htk_ge : max (T + 2) (Real.sqrt (max M 0)) ≤ zTime r k := hK₂.trans
    ((strictMono_absDampedZeroTime hr1 hr3.le).monotone (le_max_right _ _))
  have hEk_mono : Monotone fun j : ℕ ↦ ((zTime r j) ^ 2 * zAmp r j) ^ 2 / 2 :=
    monotone_nat_of_le_succ fun j ↦ by
      have hpos := (absDampedZero_invariants hr1 hr3.le j).2.1
      linarith [step_zeroLyapunov_ge hr1 hr3.le j, show 0 ≤ (3 - r) / 2 * (zAmp r j / (r * zAmp r
        j + 1)) by positivity]
  have hEk_ge : B_req ≤ ((zTime r k) ^ 2 * zAmp r k) ^ 2 / 2 := hK₁.trans (hEk_mono (le_max_left _
    _))
  obtain ⟨htk_gt1, hak_pos, _, _⟩ := absDampedZero_invariants hr1 hr3.le k
  have htk_pos : 0 < zTime r k := zero_lt_one.trans htk_gt1
  set τp := (1 + (r + 1) * zAmp r k) ^ (1 / (r + 1))
  obtain ⟨hτp_lt, _, _, hpos_lobe, _, hvel_τp⟩ := absLobeRatio_spec hr1 hak_pos
  have h1_lt_τp : 1 < τp := Real.one_lt_rpow (by nlinarith) (by positivity)
  set t := zTime r k * τp
  have ht_mem : t ∈ Ioo (zTime r k) (zTime r (k + 1)) := ⟨lt_mul_of_one_lt_right htk_pos h1_lt_τp,
    mul_lt_mul_of_pos_left hτp_lt htk_pos⟩
  have htT2 : T + 2 ≤ t := ((le_max_left _ _).trans htk_ge).trans ht_mem.1.le
  have ht_sqrt : Real.sqrt (max M 0) ≤ t := ((le_max_right _ _).trans htk_ge).trans ht_mem.1.le
  refine ⟨k, t, ht_mem, by linarith, ?_⟩
  have hL_ge := monotoneOn_Icc_of_hasDerivAt_nonneg (a := 1) (b := τp) (fun u ↦ (3 - r) * u *
    (absLobeVel r (zAmp r k) u) ^ 2) (fun u hu ↦ (hasDerivAt_lobeLyap hr1
    (by linarith [hu.1])).continuousAt.continuousWithinAt) (fun u hu ↦ hasDerivAt_lobeLyap hr1
    (by linarith [hu.1])) (fun u hu ↦ mul_nonneg (mul_nonneg (by linarith) (by linarith [hu.1]))
    (sq_nonneg _)) ⟨le_rfl, h1_lt_τp.le⟩ ⟨h1_lt_τp.le, le_rfl⟩ h1_lt_τp.le
  have habs_X : |absDampedPos r t| = (zTime r k) ^ 2 * absLobePos r (zAmp r k) τp := by
    rw [(absDamped_eq_on_lobe hr1 hr3.le k ⟨ht_mem.1.le, ht_mem.2.le⟩).1,
      show t / zTime r k = τp by dsimp [t]; exact mul_div_cancel_left₀ _ htk_pos.ne',
      abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (pow_pos htk_pos 2), abs_of_pos (hpos_lobe τp ⟨h1_lt_τp, hτp_lt⟩)]
  have hLyap_peak : 2 * max M 0 ≤ t ^ 2 * |absDampedPos r t| + (r - 1) * |absDampedPos r t| ^ 2 :=
    by
    have hmul := mul_le_mul_of_nonneg_left hL_ge (by positivity : 0 ≤ (zTime r k) ^ 4)
    have hLHS : (zTime r k) ^ 4 * lobeLyap r (zAmp r k) 1 = ((zTime r k) ^ 2 * zAmp r k) ^ 2 / 2 :=
      by
      dsimp [lobeLyap]; rw [absLobePos_one, absLobeVel_one (by linarith)]; ring
    have hRHS : (zTime r k) ^ 4 * lobeLyap r (zAmp r k) τp = t ^ 2 * |absDampedPos r t| + (r - 1) *
      |absDampedPos r t| ^ 2 := (by rw [habs_X]; dsimp [lobeLyap, t]; rw [hvel_τp]; ring)
    linarith [le_max_left (2 * max M 0) 1]
  rcases le_or_gt 1 |absDampedPos r t| with hy1 | hy1
  · have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) ht_sqrt 2
    rw [Real.sq_sqrt (le_max_right M 0)] at hsq
    exact (le_max_left M 0).trans (hsq.trans (le_mul_of_one_le_right (sq_nonneg t) hy1))
  · have h1 : (r - 1) * |absDampedPos r t| ≤ t ^ 2 := by
      have ht2 : 2 ≤ t := (by linarith [hT])
      nlinarith [abs_nonneg (absDampedPos r t)]
    have hr_term : (r - 1) * |absDampedPos r t| ^ 2 ≤ t ^ 2 * |absDampedPos r t| :=
      (by rw [sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _))
    linarith [le_max_left M 0]

end AbsTrajectory

/-! ### 4. Smooth Huber Trajectory Convergence and Universal Breakdown (`0 < r < 3`) -/

section HuberTransfer

private abbrev hFlow (r δ t : ℝ) : ℝ := singularDampedFlow r (huberSmoothGrad δ) 1 t
private abbrev hVel (r δ t : ℝ) : ℝ := singularDampedVel r (huberSmoothGrad δ) 1 t
private lemma abs_huberSmoothGrad_sub_sign_le_two {s : ℝ} (hs : s = 1 ∨ s = -1) (δ x : ℝ) :
    |huberSmoothGrad δ x - s| ≤ 2 := by
  have hs1 : |s| ≤ 1 := (by rcases hs with rfl | rfl <;> norm_num)
  have htri := abs_sub_le (huberSmoothGrad δ x) 0 s
  rw [sub_zero, zero_sub, abs_neg] at htri; linarith [abs_huberSmoothGrad_le δ x]
private lemma huberFlow_collar_bound {r δ a b s M : ℝ} (hr1 : 1 < r) (hr3 : r ≤ 3)
    (hδ : 0 < δ) (ha : 0 ≤ a) (hM : 0 ≤ M)
    (hV_ode : ∀ u ∈ Ioo a b, HasDerivAt (absDampedVel r) (-(r / u) * absDampedVel r u - s) u)
    (herr : ∀ u ∈ Ioo a b, |huberSmoothGrad δ (hFlow r δ u) - s| ≤ M) :
    (∀ t ∈ Icc a b, |hVel r δ t - absDampedVel r t| ≤
        |hVel r δ a - absDampedVel r a| + M * (t - a)) ∧
      ∀ t ∈ Icc a b, |hFlow r δ t - absDampedPos r t| ≤ |hFlow r δ a - absDampedPos r a| + (|hVel r
        δ a - absDampedVel r a| + M * (b - a)) * (t - a) := by
  have hr : 0 < r := zero_lt_one.trans hr1
  have hsol := isSingularDampedGradSol_singularDampedFlow hr (by positivity : 0 ≤ 1 / δ)
    (hasLipschitzGrad_huberSmoothObj hδ).lipschitz 1
  have hsub_Ici : Icc a b ⊆ Ici 0 := Icc_subset_Ici_self.trans (Ici_subset_Ici.2 ha)
  have hcont := continuous_absDampedPos_and_vel hr1 hr3
  have hvel_bd : ∀ t ∈ Icc a b,
      |hVel r δ t - absDampedVel r t| ≤ |hVel r δ a - absDampedVel r a| + M * (t - a) :=
    fun t ht ↦ by
      rcases eq_or_lt_of_le ht.1 with rfl | hat
      · simp
      · have ht_pos : 0 < t := ha.trans_lt hat
        let w : ℝ → ℝ := fun u ↦ u ^ r * (hVel r δ u - absDampedVel r u)
        have hrp : ContinuousOn (fun u : ℝ ↦ u ^ r) (Icc a t) := fun u _ ↦
          (continuousAt_id.rpow_const (Or.inr hr.le)).continuousWithinAt
        have hw_cont : ContinuousOn w (Icc a t) := hrp.mul ((hsol.continuousOn_vel.mono
          ((Icc_subset_Icc_right ht.2).trans hsub_Ici)).sub hcont.2.continuousOn)
        have hw_der : ∀ u ∈ Ioo a t,
            HasDerivAt w (-(u ^ r * (huberSmoothGrad δ (hFlow r δ u) - s))) u := fun u hu ↦ by
          have hu_pos : 0 < u := ha.trans_lt hu.1
          have hd1 : HasDerivAt (fun τ : ℝ ↦ τ ^ r * hVel r δ τ) (-(u ^ r * huberSmoothGrad δ
            (hFlow r δ u))) u :=
            (by simpa [smul_eq_mul] using hsol.hasDerivAt_rpow_smul_vel hu_pos)
          have hd2 : HasDerivAt (fun τ : ℝ ↦ τ ^ r * absDampedVel r τ) (-(u ^ r * s)) u := by
            refine ((Real.hasDerivAt_rpow_const (p := r) (Or.inl hu_pos.ne')).mul (hV_ode u ⟨hu.1,
              hu.2.trans_le ht.2⟩)).congr_deriv ?_
            have hpow : u ^ (r - 1) * u = u ^ r :=
              (by rw [← Real.rpow_add_one hu_pos.ne' (r - 1)]; congr 1; ring)
            field_simp [hu_pos.ne']; linear_combination r * absDampedVel r u * hpow
          refine ((hd1.sub hd2).congr_of_eventuallyEq (Eventually.of_forall fun τ ↦
            by dsimp [w]; ring)).congr_deriv ?_; ring
        have hw_mvt := abs_sub_le_of_hasDerivAt_Ioo (C := t ^ r * M) hat.le
          (fun u ↦ -(u ^ r * (huberSmoothGrad δ (hFlow r δ u) - s))) hw_cont hw_der fun u hu ↦ by
            have hu_pos : 0 < u := ha.trans_lt hu.1
            rw [abs_neg, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hu_pos r)]
            exact mul_le_mul (Real.rpow_le_rpow hu_pos.le hu.2.le hr.le) (herr u ⟨hu.1,
              hu.2.trans_le ht.2⟩) (abs_nonneg _) (Real.rpow_nonneg ht_pos.le r)
        have htri : |w t| ≤ |w a| + |w t - w a| := (by simpa using abs_add_le (w a) (w t - w a))
        have hwa : |w a| ≤ t ^ r * |hVel r δ a - absDampedVel r a| := by
          dsimp [w]; rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg ha r)]
          exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ha hat.le hr.le) (abs_nonneg _)
        have hwt : |w t| = t ^ r * |hVel r δ t - absDampedVel r t| :=
          (by dsimp [w]; rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht_pos r)])
        exact le_of_mul_le_mul_left (show t ^ r * |hVel r δ t - absDampedVel r t| ≤ t ^ r * (|hVel
          r δ a - absDampedVel r a| + M * (t - a)) by linarith) (Real.rpow_pos_of_pos ht_pos r)
  refine ⟨hvel_bd, fun t ht ↦ ?_⟩
  have hpos_mvt := abs_sub_le_of_hasDerivAt_Ioo (C := |hVel r δ a - absDampedVel r a| + M * (b -
    a)) ht.1 (fun u ↦ hVel r δ u - absDampedVel r u) ((hsol.continuousOn_pos.mono
    ((Icc_subset_Icc_right ht.2).trans hsub_Ici)).sub hcont.1.continuousOn) (fun u hu ↦
    (hsol.hasDerivAt_pos (ha.trans_lt hu.1)).sub (hasDerivAt_absDampedPos hr1 hr3 u)) fun u hu ↦
    (hvel_bd u ⟨hu.1.le, hu.2.le.trans ht.2⟩).trans
    (by linarith [mul_le_mul_of_nonneg_left (show u - a ≤ b - a by linarith [hu.2, ht.2]) hM])
  have htri : |hFlow r δ t - absDampedPos r t| ≤
      |hFlow r δ a - absDampedPos r a| + |(hFlow r δ t - absDampedPos r t) -
        (hFlow r δ a - absDampedPos r a)| := by
    simpa using abs_add_le (hFlow r δ a - absDampedPos r a) ((hFlow r δ t - absDampedPos r t) -
      (hFlow r δ a - absDampedPos r a))
  dsimp only [Pi.sub_apply] at hpos_mvt; linarith
private lemma huberFlow_grad_eq_on_Icc {r δ A a b s κ : ℝ} (hr1 : 1 < r) (hr3 : r ≤ 3) (hδ_pos :
    0 < δ) (hA : 0 ≤ A) (hAa : A < a) (hκ : 0 < κ) (hs : s = 1 ∨ s = -1) (hδ_lt : δ < κ * (a - A) /
    8) (hV_ode : ∀ u ∈ Ioo a b, HasDerivAt (absDampedVel r) (-(r / u) * absDampedVel r u - s) u)
    (hconc_lb : ∀ u ∈ Icc A b, κ * (u - A) ≤ s * absDampedPos r u) (hXa_κ : |hFlow r δ a -
    absDampedPos r a| < 3 / 4 * κ * (a - A)) (hVa_κ : |hVel r δ a - absDampedVel r a| < κ / 2) : ∀
    u ∈ Icc a b, huberSmoothGrad δ (hFlow r δ u) = s := by
  set ηL := a - A; let g_env : ℝ → ℝ := fun u ↦ 3 / 4 * κ * ηL + κ / 2 * (u - a)
  have hgrad_of_lt : ∀ u ∈ Icc a b,
      |hFlow r δ u - absDampedPos r u| < g_env u → huberSmoothGrad δ (hFlow r δ u) = s :=
    fun u hu hu_lt ↦ by
      have hsX := hconc_lb u ⟨hAa.le.trans hu.1, hu.2⟩
      have htri : |s * hFlow r δ u - s * absDampedPos r u| = |hFlow r δ u - absDampedPos r u| :=
        (by rw [← mul_sub, abs_mul]; rcases hs with rfl | rfl <;> simp)
      have hsXδ : δ ≤ s * hFlow r δ u := by
        have hκu : 0 ≤ κ * (u - a) := mul_nonneg hκ.le (sub_nonneg.2 hu.1)
        have hta : κ * (u - A) = κ * ηL + κ * (u - a) := by dsimp [ηL]; ring
        dsimp [g_env] at hu_lt; linarith [(abs_sub_le_iff.1 htri.le).2]
      rcases hs with rfl | rfl
      · exact huberSmoothGrad_of_ge hδ_pos (by simpa using hsXδ)
      · exact huberSmoothGrad_of_le_neg hδ_pos (by linarith)
  have hstay : ∀ u ∈ Icc a b, |hFlow r δ u - absDampedPos r u| < g_env u := by
    by_contra! hbad; obtain ⟨u₀, hu₀_mem, hu₀_ge⟩ := hbad
    let S : Set ℝ := Icc a b ∩ (fun u ↦ g_env u - |hFlow r δ u - absDampedPos r u|) ⁻¹' Iic 0
    have hsol := isSingularDampedGradSol_singularDampedFlow (zero_lt_one.trans hr1)
      (by positivity : 0 ≤ 1 / δ) (hasLipschitzGrad_huberSmoothObj hδ_pos).lipschitz 1
    have hcont_diff : ContinuousOn (fun u ↦ g_env u - |hFlow r δ u - absDampedPos r u|) (Icc a
      b) := (by fun_prop : Continuous g_env).continuousOn.sub (((hsol.continuousOn_pos.mono
      (Icc_subset_Ici_self.trans (Ici_subset_Ici.2 (hA.trans hAa.le)))).sub
      (continuous_absDampedPos_and_vel hr1 hr3).1.continuousOn).abs)
    have hS_bdd : BddBelow S := ⟨a, fun u hu ↦ hu.1.1⟩; set tstar := sInf S
    have htstar_mem : tstar ∈ S := (hcont_diff.preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_Iic).csInf_mem ⟨u₀, hu₀_mem, mem_Iic.2 (sub_nonpos.2 hu₀_ge)⟩ hS_bdd
    have htstar_gt_a : a < tstar := lt_of_le_of_ne htstar_mem.1.1 fun h ↦ by
      rw [← h] at htstar_mem; dsimp [S, g_env] at htstar_mem; linarith [mem_Iic.1 htstar_mem.2]
    have hcol_0 := huberFlow_collar_bound hr1 hr3 hδ_pos (hA.trans hAa.le) le_rfl
      (fun u hu ↦ hV_ode u ⟨hu.1, hu.2.trans_le htstar_mem.1.2⟩) fun u hu ↦ by
        have hu_lt : |hFlow r δ u - absDampedPos r u| < g_env u := by
          by_contra! hge; exact not_le.2 hu.2 (csInf_le hS_bdd ⟨⟨hu.1.le, hu.2.le.trans
            htstar_mem.1.2⟩, mem_Iic.2 (sub_nonpos.2 hge)⟩)
        rw [hgrad_of_lt u ⟨hu.1.le, hu.2.le.trans htstar_mem.1.2⟩ hu_lt, sub_self, abs_zero]
    have hbd := hcol_0.2 tstar ⟨htstar_gt_a.le, le_rfl⟩
    have hge : g_env tstar ≤ |hFlow r δ tstar - absDampedPos r tstar| :=
      (by linarith [mem_Iic.1 htstar_mem.2])
    dsimp [g_env] at hge; nlinarith [sub_pos.2 htstar_gt_a]
  exact fun u hu ↦ hgrad_of_lt u hu (hstay u hu)
private lemma tendsto_huberFlow_on_Ioo {r A B s : ℝ} (hr1 : 1 < r) (hr3 : r ≤ 3) (hA : 0 ≤ A) (hs :
    s = 1 ∨ s = -1) (hV_ode : ∀ u ∈ Ioo A B, 0 < s * absDampedPos r u ∧ HasDerivAt (absDampedVel r)
    (-(r / u) * absDampedVel r u - s) u) (hconc : ConcaveOn ℝ (Icc A B) (fun t ↦ s * absDampedPos r
    t)) (hXA : 0 ≤ s * absDampedPos r A) (htend_X : Tendsto (fun δ ↦ hFlow r δ A) (𝓝[>] 0) (𝓝
    (absDampedPos r A))) (htend_V : Tendsto (fun δ ↦ hVel r δ A) (𝓝[>] 0) (𝓝 (absDampedVel r A)))
    {b : ℝ} (hb : b ∈ Ioo A B) : Tendsto (fun δ ↦ hFlow r δ b) (𝓝[>] 0) (𝓝 (absDampedPos r b)) ∧
    Tendsto (fun δ ↦ hVel r δ b) (𝓝[>] 0) (𝓝 (absDampedVel r b)) := by
  set L := b - A; have hL : 0 < L := sub_pos.2 hb.1
  set κ := s * absDampedPos r b / L; have hκ : 0 < κ := div_pos (hV_ode b hb).1 hL
  have hconc_lb : ∀ t ∈ Icc A b, κ * (t - A) ≤ s * absDampedPos r t := fun t ht ↦ by
    set θ := (t - A) / L
    have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.2 ht.1) hL.le
    have hθ1 : 0 ≤ 1 - θ := sub_nonneg.2 ((div_le_one hL).2 (sub_le_sub_right ht.2 A))
    have hc := hconc.2 ⟨le_rfl, (hb.1.trans hb.2).le⟩ ⟨hb.1.le, hb.2.le⟩ hθ1 hθ0 (by ring)
    have hcomb : (1 - θ) • A + θ • b = t :=
      (by rw [smul_eq_mul, smul_eq_mul]; dsimp [θ]; field_simp [hL.ne']; dsimp [L]; ring)
    rw [hcomb] at hc; dsimp only [smul_eq_mul] at hc
    have hθ_eq : θ * (s * absDampedPos r b) = κ * (t - A) := by dsimp [θ, κ]; ring
    linarith [mul_nonneg hθ1 hXA]
  suffices hboth : ∀ ε > 0, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      |hFlow r δ b - absDampedPos r b| < ε ∧ |hVel r δ b - absDampedVel r b| < ε by
    refine ⟨Metric.tendsto_nhds.2 fun ε hε ↦ ?_, Metric.tendsto_nhds.2 fun ε hε ↦ ?_⟩
    · filter_upwards [hboth ε hε] with δ hδ; simpa [Real.dist_eq] using hδ.1
    · filter_upwards [hboth ε hε] with δ hδ; simpa [Real.dist_eq] using hδ.2
  intro ε hε
  set ηL := min (L / 2) (min (κ / 8) (ε / (8 * (1 + L)))); have hηL : 0 < ηL := (by positivity)
  set a := A + ηL; have hAa : A < a := lt_add_of_pos_right A hηL
  have hab : a < b := by have h1 : ηL ≤ L / 2 := min_le_left _ _; dsimp [a, L] at *; linarith
  set ε0 := min (min (κ * ηL / 8) (κ / 8)) (ε / (8 * (1 + L))); have hε0 : 0 < ε0 := by positivity
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < κ * ηL / 8
    by positivity)), (Metric.tendsto_nhds.1 htend_X) ε0 hε0, (Metric.tendsto_nhds.1 htend_V) ε0
    hε0] with δ hδ_pos hδ_lt hXA_lt hVA_lt
  rw [mem_Ioi] at hδ_pos; rw [mem_Iio] at hδ_lt; rw [Real.dist_eq] at hXA_lt hVA_lt
  have hcol_L := huberFlow_collar_bound hr1 hr3 hδ_pos hA (by norm_num : (0 : ℝ) ≤ 2) (fun u hu ↦
    (hV_ode u ⟨hu.1, hu.2.trans (hab.trans hb.2)⟩).2) (fun u _ ↦
    abs_huberSmoothGrad_sub_sign_le_two hs δ _)
  have hVa_bd : |hVel r δ a - absDampedVel r a| ≤ ε0 + 2 * ηL :=
    (by have h1 := hcol_L.1 a ⟨hAa.le, le_rfl⟩; dsimp [a] at h1; linarith)
  have hXa_bd : |hFlow r δ a - absDampedPos r a| ≤ ε0 + (ε0 + 2 * ηL) * ηL :=
    (by have h1 := hcol_L.2 a ⟨hAa.le, le_rfl⟩; dsimp [a] at h1; nlinarith)
  have hVa_κ : |hVel r δ a - absDampedVel r a| < κ / 2 ∧ ε0 + 2 * ηL < κ / 2 := by
    have h1 : ε0 ≤ κ / 8 := (min_le_left _ _).trans (min_le_right _ _)
    have h2 : ηL ≤ κ / 8 := (min_le_right _ _).trans (min_le_left _ _)
    exact ⟨by linarith [hκ], by linarith [hκ]⟩
  have hXa_κ : |hFlow r δ a - absDampedPos r a| < 3 / 4 * κ * ηL := by
    have h1 : ε0 ≤ κ * ηL / 8 := (min_le_left _ _).trans (min_le_left _ _)
    nlinarith [hVa_κ.2]
  have hgrad_mid := huberFlow_grad_eq_on_Icc (b := b) hr1 hr3 hδ_pos hA hAa hκ hs
    (by dsimp [a]; linarith) (fun u hu ↦ (hV_ode u ⟨hAa.trans hu.1, hu.2.trans hb.2⟩).2) hconc_lb
    (by dsimp [a]; linarith) hVa_κ.1
  have hcol_M := huberFlow_collar_bound hr1 hr3 hδ_pos (hA.trans hAa.le) le_rfl (fun u hu ↦ (hV_ode
    u ⟨hAa.trans hu.1, hu.2.trans hb.2⟩).2) (fun u hu ↦
    by rw [hgrad_mid u ⟨hu.1.le, hu.2.le⟩, sub_self, abs_zero])
  have hVb := hcol_M.1 b ⟨hab.le, le_rfl⟩; have hXb := hcol_M.2 b ⟨hab.le, le_rfl⟩
  have hba_eq : (b - a) + ηL = L := by dsimp [a, L]; ring
  have h1L_ne : (1 : ℝ) + L ≠ 0 := (by positivity)
  have hε0_bd : ε0 * (1 + L) ≤ ε / 8 := (mul_le_mul_of_nonneg_right (min_le_right _ _)
    (by positivity)).trans_eq (by field_simp [h1L_ne])
  have hηL_bd : ηL * (1 + L) ≤ ε / 8 := (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans
    (min_le_right _ _)) (by positivity)).trans_eq (by field_simp [h1L_ne])
  have hcomb : |hFlow r δ a - absDampedPos r a| + |hVel r δ a - absDampedVel r a| * (b - a) ≤ ε0 *
    (1 + L) + 2 * ηL * L := by
    calc |hFlow r δ a - absDampedPos r a| + |hVel r δ a - absDampedVel r a| * (b - a)
        ≤ (ε0 + (ε0 + 2 * ηL) * ηL) + (ε0 + 2 * ηL) * (b - a) := add_le_add hXa_bd
          (mul_le_mul_of_nonneg_right hVa_bd (sub_pos.2 hab).le)
      _ = ε0 * (1 + ((b - a) + ηL)) + 2 * ηL * ((b - a) + ηL) := by ring
      _ = ε0 * (1 + L) + 2 * ηL * L := by rw [hba_eq]
  exact ⟨by linarith [show 2 * ηL * L ≤ 2 * (ηL * (1 + L)) by nlinarith],
    by linarith [show ε0 ≤ ε0 * (1 + L) by nlinarith,
      show 2 * ηL ≤ 2 * (ηL * (1 + L)) by nlinarith]⟩
private lemma tendsto_huberFlow_endpoint {r A B s : ℝ} (hr1 : 1 < r) (hr3 : r ≤ 3) (hA : 0 ≤ A)
    (hAB : A < B) (hs : s = 1 ∨ s = -1) (hV_ode : ∀ u ∈ Ioo A B, 0 < s * absDampedPos r u ∧
    HasDerivAt (absDampedVel r) (-(r / u) * absDampedVel r u - s) u) (hconc : ConcaveOn ℝ (Icc A B)
    (fun t ↦ s * absDampedPos r t)) (hXA : 0 ≤ s * absDampedPos r A) (htend_X : Tendsto (fun δ ↦
    hFlow r δ A) (𝓝[>] 0) (𝓝 (absDampedPos r A))) (htend_V : Tendsto (fun δ ↦ hVel r δ A) (𝓝[>] 0)
    (𝓝 (absDampedVel r A))) : Tendsto (fun δ ↦ hFlow r δ B) (𝓝[>] 0) (𝓝 (absDampedPos r B)) ∧
    Tendsto (fun δ ↦ hVel r δ B) (𝓝[>] 0) (𝓝 (absDampedVel r B)) := by
  suffices hboth : ∀ ε > 0, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      |hFlow r δ B - absDampedPos r B| < ε ∧ |hVel r δ B - absDampedVel r B| < ε by
    refine ⟨Metric.tendsto_nhds.2 fun ε hε ↦ ?_, Metric.tendsto_nhds.2 fun ε hε ↦ ?_⟩
    · filter_upwards [hboth ε hε] with δ hδ; simpa [Real.dist_eq] using hδ.1
    · filter_upwards [hboth ε hε] with δ hδ; simpa [Real.dist_eq] using hδ.2
  intro ε hε; set η := min (min ((B - A) / 2) 1) (ε / 8); have hη : 0 < η := (by positivity)
  set b := B - η
  have hb_mem : b ∈ Ioo A B :=
    ⟨by have h1 : η ≤ (B - A) / 2 := (min_le_left _ _).trans (min_le_left _ _)
        dsimp [b]; linarith, sub_lt_self B hη⟩
  have ht_b := tendsto_huberFlow_on_Ioo hr1 hr3 hA hs hV_ode hconc hXA htend_X htend_V hb_mem
  filter_upwards [self_mem_nhdsWithin, (Metric.tendsto_nhds.1 ht_b.1) (ε / 8) (by positivity),
    (Metric.tendsto_nhds.1 ht_b.2) (ε / 8) (by positivity)] with δ hδ_pos hXb hVb
  rw [mem_Ioi] at hδ_pos; rw [Real.dist_eq] at hXb hVb
  have hcol := huberFlow_collar_bound hr1 hr3 hδ_pos (hA.trans hb_mem.1.le)
    (by norm_num : (0 : ℝ) ≤ 2) (fun u hu ↦ (hV_ode u ⟨hb_mem.1.trans hu.1, hu.2⟩).2) (fun u _ ↦
    abs_huberSmoothGrad_sub_sign_le_two hs δ _)
  have hV := hcol.1 B ⟨hb_mem.2.le, le_rfl⟩; have hX := hcol.2 B ⟨hb_mem.2.le, le_rfl⟩
  rw [show B - b = η by dsimp [b]; ring] at hV hX
  have hη1 : η ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hη_eps : η ≤ ε / 8 := min_le_right _ _; exact ⟨by nlinarith, by linarith⟩
private lemma tendsto_huberFlow_absDamped {r : ℝ} (hr1 : 1 < r) (hr3 : r ≤ 3) (k : ℕ) {t : ℝ} (ht :
    t ∈ Ioo (zTime r k) (zTime r (k + 1))) : Tendsto (fun δ ↦ hFlow r δ t) (𝓝[>] 0) (𝓝
    (absDampedPos r t)) := by
  have hode := hasDerivAt_absDampedVel_on_open_lobe hr1 hr3
  have ht0_pos : 0 < zTime r 0 := zero_lt_one.trans (absDampedZero_invariants hr1 hr3 0).1
  have hconc_of_anti : ∀ (A B s : ℝ), AntitoneOn (fun u ↦ s * absDampedVel r u) (Ioo A B) →
      ConcaveOn ℝ (Icc A B) (fun u ↦ s * absDampedPos r u) := fun A B s hanti ↦ by
    have hd : ∀ u : ℝ, HasDerivAt (fun x ↦ s * absDampedPos r x) (s * absDampedVel r u) u := fun
      u ↦ (hasDerivAt_absDampedPos hr1 hr3 u).const_mul s
    refine AntitoneOn.concaveOn_of_deriv (convex_Icc A B) (fun u _ ↦ (hd
      u).continuousAt.continuousWithinAt) (fun u _ ↦ (hd
      u).differentiableAt.differentiableWithinAt) fun x hx y hy hxy ↦ ?_
    rw [interior_Icc] at hx hy; rw [(hd x).deriv, (hd y).deriv]; exact hanti hx hy hxy
  have hconc0 : ConcaveOn ℝ (Icc 0 (zTime r 0)) (fun u ↦ 1 * absDampedPos r u) :=
    hconc_of_anti 0 (zTime r 0) 1 fun x hx y hy hxy ↦ by
      dsimp only; rw [one_mul, one_mul, absDampedVel_def, ite_eq_left_iff.2 fun h ↦ absurd hy.2.le
        h, absDampedVel_def, ite_eq_left_iff.2 fun h ↦ absurd hx.2.le h]
      exact div_le_div_of_nonneg_right (neg_le_neg hxy) (by linarith)
  have hconc_k : ∀ j : ℕ, ConcaveOn ℝ (Icc (zTime r j) (zTime r (j + 1)))
      (fun u ↦ (-1 : ℝ) ^ (j + 1) * absDampedPos r u) := fun j ↦ by
    have htj_pos : 0 < zTime r j := zero_lt_one.trans (absDampedZero_invariants hr1 hr3 j).1
    refine hconc_of_anti _ _ _ fun x hx y hy hxy ↦ ?_
    have hsq : ((-1 : ℝ) ^ (j + 1)) ^ 2 = 1 := (by simp [← pow_mul])
    have hv : ∀ u ∈ Ioo (zTime r j) (zTime r (j + 1)),
        (-1 : ℝ) ^ (j + 1) * absDampedVel r u =
          zTime r j * absLobeVel r (zAmp r j) (u / zTime r j) := fun u hu ↦ by
      rw [(absDamped_eq_on_lobe hr1 hr3 j ⟨hu.1.le, hu.2.le⟩).2]
      linear_combination zTime r j * absLobeVel r (zAmp r j) (u / zTime r j) * hsq
    dsimp only; rw [hv x hx, hv y hy]
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact le_rfl
    · exact mul_le_mul_of_nonneg_left ((strictAntiOn_absLobeVel hr1 (absDampedZero_invariants hr1
        hr3 j).2.1 (mem_Ioi.2 (div_pos (htj_pos.trans hx.1) htj_pos)) (mem_Ioi.2 (div_pos
        (htj_pos.trans hy.1) htj_pos)) ((div_lt_div_iff_of_pos_right htj_pos).2 hlt)).le)
        htj_pos.le
  have hzero_tend : ∀ j : ℕ,
      Tendsto (fun δ ↦ hFlow r δ (zTime r j)) (𝓝[>] 0) (𝓝 (absDampedPos r (zTime r j))) ∧ Tendsto
        (fun δ ↦ hVel r δ (zTime r j)) (𝓝[>] 0) (𝓝 (absDampedVel r (zTime r j))) :=
    fun j ↦ by
      induction j with
      | zero =>
        exact tendsto_huberFlow_endpoint hr1 hr3 le_rfl ht0_pos (Or.inl rfl)
          (fun u hu ↦ by simpa using hode.1 u hu) hconc0 (by rw [absDampedPos_zero]; norm_num)
          (by simp [absDampedPos_zero, hFlow, singularDampedFlow_zero])
          (by simp [absDampedVel_zero, hVel, singularDampedVel_zero])
      | succ j ih =>
        have htj_pos : 0 < zTime r j := zero_lt_one.trans (absDampedZero_invariants hr1 hr3 j).1
        exact tendsto_huberFlow_endpoint hr1 hr3 htj_pos.le
          (strictMono_absDampedZeroTime hr1 hr3 (Nat.lt_succ_self j)) (neg_one_pow_eq_or ℝ (j + 1))
          (hode.2 j) (hconc_k j) (by rw [(absDamped_eq_on_lobe hr1 hr3 j ⟨le_rfl,
            (strictMono_absDampedZeroTime hr1 hr3 (Nat.lt_succ_self j)).le⟩).1,
            div_self htj_pos.ne', absLobePos_one]; norm_num) ih.1 ih.2
  have htk_pos : 0 < zTime r k := zero_lt_one.trans (absDampedZero_invariants hr1 hr3 k).1
  exact (tendsto_huberFlow_on_Ioo hr1 hr3 htk_pos.le (neg_one_pow_eq_or ℝ (k + 1))
    (hode.2 k) (hconc_k k) (by rw [(absDamped_eq_on_lobe hr1 hr3 k ⟨le_rfl,
      (strictMono_absDampedZeroTime hr1 hr3 (Nat.lt_succ_self k)).le⟩).1,
      div_self htk_pos.ne', absLobePos_one]; norm_num) (hzero_tend k).1 (hzero_tend k).2 ht).1
/-- **Smooth Huber failure of universal $O(1 / t^2)$ convergence (`1 < r < 3`)**: for every
`1 < r < 3`, `C : ℝ`, and `T > 0`, there exist `\delta > 0` and `t \ge T` such that
`C < t^2 * huberSmoothObj \delta (singularDampedFlow r (huberSmoothGrad \delta) 1 t)`. -/
theorem exists_gt_sq_mul_huberSmoothObj_singularDampedFlow {r : ℝ} (hr1 : 1 < r) (hr3 : r < 3) (C :
    ℝ) {T : ℝ} (hT : 0 < T) : ∃ (δ t : ℝ), 0 < δ ∧ T ≤ t ∧ C < t ^ 2 * huberSmoothObj δ
    (singularDampedFlow r (huberSmoothGrad δ) 1 t) := by
  obtain ⟨k, t, ht_mem, htT, ht_ge⟩ := exists_gt_sq_mul_abs_absDampedPos hr1 hr3 (max C 0 + 1) hT
  have ht_pos : 0 < t := hT.trans_le htT
  have hev := (Metric.tendsto_nhds.1 (tendsto_huberFlow_absDamped hr1 hr3.le k ht_mem)) (1 / (4 * t
    ^ 2)) (by positivity)
  obtain ⟨rδ, hrδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
  set δ := min (rδ / 2) (1 / (4 * t ^ 2)); have hδ_pos : 0 < δ := (by positivity)
  have hδ_lt : δ < 1 / (2 * t ^ 2) := (min_le_right _ _).trans_lt (one_div_lt_one_div_of_lt
    (by positivity) (by nlinarith [pow_pos ht_pos 2]))
  have hdist : |hFlow r δ t - absDampedPos r t| < 1 / (4 * t ^ 2) := by
    have hmem : δ ∈ ball (0 : ℝ) rδ ∩ Ioi 0 :=
      ⟨by rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
          exact (min_le_left _ _).trans_lt (half_lt_self hrδ), mem_Ioi.2 hδ_pos⟩
    simpa [Real.dist_eq] using hball hmem
  refine ⟨δ, t, hδ_pos, htT, ?_⟩
  have h1 := abs_huberSmoothObj_sub_abs_le hδ_pos (hFlow r δ t)
  have h2 : |(|hFlow r δ t|) - (|absDampedPos r t|)| ≤ |hFlow r δ t - absDampedPos r t| :=
    abs_abs_sub_abs_le (hFlow r δ t) (absDampedPos r t)
  have hmul := mul_le_mul_of_nonneg_left
    (show |absDampedPos r t| - δ / 2 - |hFlow r δ t - absDampedPos r t| ≤
        huberSmoothObj δ (hFlow r δ t) by
      linarith [(abs_sub_le_iff.1 h1).2, (abs_sub_le_iff.1 h2).2]) (sq_nonneg t)
  have herr1 : t ^ 2 * (δ / 2) < 1 / 4 :=
    (by linarith [(lt_div_iff₀ (by positivity : 0 < 2 * t ^ 2)).1 hδ_lt])
  have herr2 : t ^ 2 * |hFlow r δ t - absDampedPos r t| < 1 / 4 :=
    (by linarith [(lt_div_iff₀ (by positivity : 0 < 4 * t ^ 2)).1 hdist])
  linarith [le_max_left C 0]
/-- **Complete low-friction failure of universal $O(1 / t^2)$ convergence (`0 < r < 3`)**: for every
`0 < r < 3`, `C : ℝ`, and `T > 0`, there exist `L > 0`, a globally convex `L`-smooth objective
`f : ℝ → ℝ` with gradient `g`, global minimum `f 0 = 0`, and `t \ge T` such that
`C < t^2 * f (singularDampedFlow r g 1 t)`. -/
theorem exists_smooth_convex_gt_sq_mul_singularDampedFlow_of_lt_three {r : ℝ} (hr0 : 0 < r) (hr3 :
    r < 3) (C : ℝ) {T : ℝ} (hT : 0 < T) : ∃ (L : ℝ) (f g : ℝ → ℝ) (t : ℝ), 0 < L ∧ ConvexOn ℝ univ
    f ∧ TauCeti.HasLipschitzGrad L f g ∧ f 0 = 0 ∧ (∀ x : ℝ, 0 ≤ f x) ∧ T ≤ t ∧ C < t ^ 2 * f
    (singularDampedFlow r g 1 t) := by
  rcases lt_or_ge r 2 with hr2 | hr2
  · obtain ⟨t, htT, ht_ge⟩ := exists_gt_sq_mul_quad_singularDampedFlow_of_lt_two hr0 hr2
      zero_lt_one one_ne_zero (max C 0 + 1) hT
    have hder : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x := fun x ↦ by
      refine ((hasDerivAt_pow 2 x).div_const 2).congr_deriv ?_; ring
    refine ⟨1, fun x ↦ x ^ 2 / 2, fun x ↦ 1 * x, t, zero_lt_one,
      Monotone.convexOn_univ_of_deriv (fun x ↦ (hder x).differentiableAt)
        (fun x y hxy ↦ by rw [(hder x).deriv, (hder y).deriv]; exact hxy), ?_, by norm_num,
      fun x ↦ by positivity, htT, ?_⟩
    · rw [TauCeti.hasLipschitzGrad_iff]
      exact ⟨zero_le_one, fun x ↦ (hder x).hasFDerivAt.congr_fderiv (by ext; simp), fun x y ↦
        by simp⟩
    · linarith [le_max_left C 0, show 1 / 2 * (singularDampedFlow r (fun x : ℝ ↦ 1 * x) 1 t) ^ 2 =
        (singularDampedFlow r (fun x : ℝ ↦ 1 * x) 1 t) ^ 2 / 2 by ring]
  · obtain ⟨δ, t, hδ, htT, ht_gt⟩ := exists_gt_sq_mul_huberSmoothObj_singularDampedFlow
      (by linarith) hr3 C hT
    exact ⟨1 / δ, huberSmoothObj δ, huberSmoothGrad δ, t, by positivity,
      convexOn_huberSmoothObj hδ, hasLipschitzGrad_huberSmoothObj hδ,
      huberSmoothObj_zero hδ.le, huberSmoothObj_nonneg hδ, htT, ht_gt⟩
/-- Concrete non-vacuity witness instantiating both low-friction regimes (`r = 1` and `r = 2`). -/
theorem exists_nontrivial_lowFriction_counterexample : (∃ t ≥ (1 : ℝ), 1 ≤ t ^ 2 * ((1 : ℝ) / 2 *
  (singularDampedFlow 1 (fun x : ℝ ↦ 1 * x) 1 t) ^ 2)) ∧ ∃ (δ t : ℝ), 0 < δ ∧ 1 ≤ t ∧ 1 < t ^ 2 *
  huberSmoothObj δ (singularDampedFlow 2 (huberSmoothGrad δ) 1 t) :=
  ⟨exists_gt_sq_mul_quad_singularDampedFlow_of_lt_two zero_lt_one one_lt_two zero_lt_one
  one_ne_zero 1 zero_lt_one, exists_gt_sq_mul_huberSmoothObj_singularDampedFlow one_lt_two
  (by norm_num) 1 zero_lt_one⟩

end HuberTransfer

end Optimization

end
