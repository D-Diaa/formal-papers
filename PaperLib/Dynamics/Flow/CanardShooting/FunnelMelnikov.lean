module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Order.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.IntermediateValue

/-!
# Canard Funnel Contraction and Finite-Interval Melnikov Matching

Elementary Banach fixed-point construction of slow-funnel integral solutions across a rescaled
canard fold neighborhood, finite-interval Gaussian integration-by-parts asymptotics, intermediate
value shooting for the Melnikov parameter shift `A = -β / 8 - γ₀ / 2`, and concrete linear and
nonlinear quadratic-fold witnesses.

## Main declarations

* `Dynamics.exists_left_canard_funnel_family`: Banach fixed-point family of left-interval funnel
  solutions on `[-ρ', 0]` with linear cone bound `|v L x| ≤ (4 * C_M + 1) * (|x| + r)`, ODE
  differentiability, and continuity in `L` at `x = 0`.
* `Dynamics.exists_matched_canard_funnel_solutions`: existence of matched left and right funnel
  ODE solutions across `x = 0` for a parameter `|L - A| ≤ K_L * r` where `A = -β / 8 - γ₀ / 2`.
* `Dynamics.exists_matched_canard_funnel_linear_witness`,
  `Dynamics.exists_matched_canard_funnel_quadratic_witness`: concrete linear (`A = 0`) and
  nonlinear quadratic-fold (`β = 8`, `γ₀ = 0`, `A = -1`) witnesses under standard Lean axioms.
-/

@[expose] public section

namespace Dynamics

open Set Filter Topology MeasureTheory

/-! ### 1. Elementary Algebraic and Gaussian Kernel Estimates -/

private lemma four_mul_le_quarter {C t : ℝ} (hC : 0 < C) (ht : t ≤ 1 / (16 * (C + 1))) :
    4 * C * t ≤ 1 / 4 := by
  have hden : 0 < 16 * (C + 1) := by positivity
  have h1 : 4 * C * t ≤ 4 * C * (1 / (16 * (C + 1))) :=
    mul_le_mul_of_nonneg_left ht (by positivity)
  have h2 : 4 * C * (1 / (16 * (C + 1))) ≤ 1 / 4 := by
    rw [mul_one_div, div_le_iff₀ hden]
    linarith
  exact le_trans h1 h2

private lemma quad_exp_le_two_exp_neg (u : ℝ) :
    (2 * u ^ 2 + 1) * Real.exp (-2 * u ^ 2) ≤ 2 * Real.exp (-u) := by
  have h1 := Real.add_one_le_exp (2 * u ^ 2 - u)
  have h2 : 2 * u ^ 2 + 1 ≤ 2 * Real.exp (2 * u ^ 2 - u) := by
    nlinarith [sq_nonneg u, sq_nonneg (u - 1)]
  have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg (-2 * u ^ 2))
  have hexp : Real.exp (2 * u ^ 2 - u) * Real.exp (-2 * u ^ 2) = Real.exp (-u) := by
    rw [← Real.exp_add]
    ring_nf
  linarith [h3, hexp]

private lemma add_cube_le_four_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ 3 ≤ 4 * (a ^ 3 + b ^ 3) := by
  nlinarith [mul_nonneg (add_nonneg ha hb) (sq_nonneg (a - b))]

private lemma exp_kernel_le_one {x s r : ℝ} (hxs : s ≤ x) (hx0 : x ≤ 0) :
    Real.exp (2 * (x ^ 2 - s ^ 2) / r ^ 2) ≤ 1 :=
  Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (sq_nonneg r))

private lemma cont_quad_exp (c r : ℝ) :
    Continuous (fun s : ℝ ↦ Real.exp (2 * (c - s ^ 2) / r ^ 2)) := by
  fun_prop

private lemma integral_exp_kernel_le {ρ' x r : ℝ} (hx : x ∈ Set.Icc (-ρ') 0) :
    ∫ s in (-ρ')..x, Real.exp (2 * (x ^ 2 - s ^ 2) / r ^ 2) ≤ ρ' := by
  have hint := (cont_quad_exp (x ^ 2) r).intervalIntegrable (μ := volume) (-ρ') x
  have hmono := intervalIntegral.integral_mono_on (μ := volume) hx.1 hint
    (intervalIntegrable_const (c := (1 : ℝ))) fun s hs ↦ exp_kernel_le_one hs.2 hx.2
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hmono
  linarith [hx.2]

private lemma hasDerivAt_quad_exp_prim {c r : ℝ} (hr : r ≠ 0) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (r ^ 2 / 4) * Real.exp (2 * (c - t ^ 2) / r ^ 2))
      ((-s) * Real.exp (2 * (c - s ^ 2) / r ^ 2)) s := by
  have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
  have hinner : HasDerivAt (fun t : ℝ ↦ 2 * (c - t ^ 2) / r ^ 2) (-4 * s / r ^ 2) s := by
    refine (((hsq.const_sub c).const_mul 2).div_const (r ^ 2)).congr_deriv ?_
    ring
  have hexp := (Real.hasDerivAt_exp (2 * (c - s ^ 2) / r ^ 2)).comp s hinner
  refine (hexp.const_mul (r ^ 2 / 4)).congr_deriv ?_
  field_simp [hr]

private lemma integral_abs_mul_exp_kernel_le {ρ' x r : ℝ} (hx : x ∈ Set.Icc (-ρ') 0)
    (hr : 0 < r) :
    (1 / r ^ 2) * ∫ s in (-ρ')..x, |s| * Real.exp (2 * (x ^ 2 - s ^ 2) / r ^ 2) ≤ 1 / 4 := by
  have hcongr : (∫ s in (-ρ')..x, |s| * Real.exp (2 * (x ^ 2 - s ^ 2) / r ^ 2)) =
      ∫ s in (-ρ')..x, (-s) * Real.exp (2 * (x ^ 2 - s ^ 2) / r ^ 2) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hx.1] at hs
    rw [abs_of_nonpos (le_trans hs.2 hx.2)]
  rw [hcongr]
  have hint :=
    (continuous_neg.mul (cont_quad_exp (x ^ 2) r)).intervalIntegrable (μ := volume) (-ρ') x
  let prim := fun t : ℝ ↦ (r ^ 2 / 4) * Real.exp (2 * (x ^ 2 - t ^ 2) / r ^ 2)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := prim)
    (fun s _hs ↦ hasDerivAt_quad_exp_prim (ne_of_gt hr) s) hint
  have hpx : prim x = r ^ 2 / 4 := by
    unfold prim
    rw [sub_self, mul_zero, zero_div, Real.exp_zero, mul_one]
  have hp_nn : 0 ≤ prim (-ρ') := by
    unfold prim
    positivity
  rw [hftc, hpx]
  calc
    (1 / r ^ 2) * (r ^ 2 / 4 - prim (-ρ'))
      ≤ (1 / r ^ 2) * (r ^ 2 / 4) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 1 / 4 := by field_simp [ne_of_gt hr]

private lemma cone_kernel_integral_le {ρ' x r : ℝ} (hx : x ∈ Set.Icc (-ρ') 0) (hr : 0 < r) :
    (1 / r ^ 2) * ∫ s in (-ρ')..x, (s ^ 2 + r ^ 2) * Real.exp (2 * (x ^ 2 - s ^ 2) / r ^ 2) ≤
      2 * (|x| + r) := by
  have hcL : Continuous (fun s : ℝ ↦
      (1 / r ^ 2) * ((s ^ 2 + r ^ 2) * Real.exp (2 * (x ^ 2 - s ^ 2) / r ^ 2))) := by fun_prop
  have hcR1 : Continuous (fun s : ℝ ↦
      (2 * |x| / r ^ 2) * (|s| * Real.exp (2 * (x ^ 2 - s ^ 2) / r ^ 2))) := by fun_prop
  have hcR2 : Continuous (fun s : ℝ ↦ 2 * Real.exp ((s - x) / r)) := by fun_prop
  have hintL := hcL.intervalIntegrable (μ := volume) (-ρ') x
  have hintR1 := hcR1.intervalIntegrable (μ := volume) (-ρ') x
  have hintR2 := hcR2.intervalIntegrable (μ := volume) (-ρ') x
  have hpw : ∀ s ∈ Set.Icc (-ρ') x,
      (1 / r ^ 2) * ((s ^ 2 + r ^ 2) * Real.exp (2 * (x ^ 2 - s ^ 2) / r ^ 2)) ≤
        (2 * |x| / r ^ 2) * (|s| * Real.exp (2 * (x ^ 2 - s ^ 2) / r ^ 2)) +
          2 * Real.exp ((s - x) / r) := by
    intro s hs
    have hs0 : s ≤ 0 := le_trans hs.2 hx.2
    have hsplit : s ^ 2 + r ^ 2 ≤ 2 * x ^ 2 + (2 * (x - s) ^ 2 + r ^ 2) := by
      nlinarith [sq_nonneg (2 * x - s)]
    have hx_le_s : 2 * x ^ 2 ≤ 2 * |x| * |s| := by
      rw [abs_of_nonpos hx.2, abs_of_nonpos hs0]
      nlinarith [hs.2, hx.2]
    have hexp_cmp : 2 * (x ^ 2 - s ^ 2) / r ^ 2 ≤ -2 * ((x - s) / r) ^ 2 := by
      calc
        2 * (x ^ 2 - s ^ 2) / r ^ 2 ≤ (-2 * (x - s) ^ 2) / r ^ 2 :=
          div_le_div_of_nonneg_right (by nlinarith [hs.2, hx.2]) (sq_nonneg r)
        _ = -2 * ((x - s) / r) ^ 2 := by ring
    have hrew : (1 / r ^ 2) * (2 * (x - s) ^ 2 + r ^ 2) = 2 * ((x - s) / r) ^ 2 + 1 := by
      field_simp [ne_of_gt hr]
    have hpart2 :
        (1 / r ^ 2) * ((2 * (x - s) ^ 2 + r ^ 2) * Real.exp (2 * (x ^ 2 - s ^ 2) / r ^ 2)) ≤
          2 * Real.exp ((s - x) / r) := by
      calc
        (1 / r ^ 2) * ((2 * (x - s) ^ 2 + r ^ 2) * Real.exp (2 * (x ^ 2 - s ^ 2) / r ^ 2))
          = (2 * ((x - s) / r) ^ 2 + 1) * Real.exp (2 * (x ^ 2 - s ^ 2) / r ^ 2) := by
              rw [← mul_assoc, hrew]
        _ ≤ (2 * ((x - s) / r) ^ 2 + 1) * Real.exp (-2 * ((x - s) / r) ^ 2) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_cmp) (by positivity)
        _ ≤ 2 * Real.exp (-((x - s) / r)) := quad_exp_le_two_exp_neg ((x - s) / r)
        _ = 2 * Real.exp ((s - x) / r) := by
              congr 2
              ring
    have hpart1 : (1 / r ^ 2) * (2 * x ^ 2 * Real.exp (2 * (x ^ 2 - s ^ 2) / r ^ 2)) ≤
        (2 * |x| / r ^ 2) * (|s| * Real.exp (2 * (x ^ 2 - s ^ 2) / r ^ 2)) := by
      have hm := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hx_le_s (Real.exp_nonneg (2 * (x ^ 2 - s ^ 2) / r ^ 2)))
        (show 0 ≤ 1 / r ^ 2 by positivity)
      linarith [show (1 / r ^ 2) * ((2 * |x| * |s|) * Real.exp (2 * (x ^ 2 - s ^ 2) / r ^ 2)) =
        (2 * |x| / r ^ 2) * (|s| * Real.exp (2 * (x ^ 2 - s ^ 2) / r ^ 2)) by ring]
    have htot := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hsplit (Real.exp_nonneg (2 * (x ^ 2 - s ^ 2) / r ^ 2)))
      (show 0 ≤ 1 / r ^ 2 by positivity)
    linarith
  have hmono := intervalIntegral.integral_mono_on hx.1 hintL (hintR1.add hintR2) hpw
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hintR1 hintR2] at hmono
  have hint1_val :
      (∫ s in (-ρ')..x, (2 * |x| / r ^ 2) * (|s| * Real.exp (2 * (x ^ 2 - s ^ 2) / r ^ 2))) ≤
        |x| / 2 := by
    rw [intervalIntegral.integral_const_mul]
    have hb := mul_le_mul_of_nonneg_left (integral_abs_mul_exp_kernel_le hx hr)
      (show 0 ≤ 2 * |x| by positivity)
    linarith [show (2 * |x| / r ^ 2) *
      (∫ s in (-ρ')..x, |s| * Real.exp (2 * (x ^ 2 - s ^ 2) / r ^ 2)) =
        (2 * |x|) * ((1 / r ^ 2) *
          ∫ s in (-ρ')..x, |s| * Real.exp (2 * (x ^ 2 - s ^ 2) / r ^ 2)) by ring]
  have hint2_val : (∫ s in (-ρ')..x, 2 * Real.exp ((s - x) / r)) ≤ 2 * r := by
    let prim := fun t : ℝ ↦ 2 * r * Real.exp ((t - x) / r)
    have hftc : (∫ s in (-ρ')..x, 2 * Real.exp ((s - x) / r)) = prim x - prim (-ρ') := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := prim) ?_ hintR2
      intro s _hs
      have hlin := ((hasDerivAt_id s).sub_const x).div_const r
      refine (((Real.hasDerivAt_exp ((s - x) / r)).comp s hlin).const_mul (2 * r)).congr_deriv ?_
      field_simp [ne_of_gt hr]
    have hpx : prim x = 2 * r := by
      unfold prim
      rw [sub_self, zero_div, Real.exp_zero, mul_one]
    have hp_nn : 0 ≤ prim (-ρ') := by
      unfold prim
      positivity
    linarith
  linarith [abs_nonneg x]

/-! ### 2. Left-Interval Funnel Contraction and ODE Family -/

private noncomputable def clampedFunnelIntegrand
    (Φ : ℝ → ℝ → ℝ → ℝ → ℝ) (ρ' : ℝ) (hρ : -ρ' ≤ 0) (L r : ℝ)
    (v : C(Set.Icc (-ρ') 0, ℝ)) (s : ℝ) : ℝ :=
  Real.exp (-2 * s ^ 2 / r ^ 2) *
    Φ (Set.projIcc (-ρ') 0 hρ s)
      (Set.projIcc (-(1 / 4 : ℝ)) (1 / 4) (by norm_num) (v (Set.projIcc (-ρ') 0 hρ s))) L r

private noncomputable def leftFunnelRaw
    (Φ : ℝ → ℝ → ℝ → ℝ → ℝ) (ρ' : ℝ) (hρ : -ρ' ≤ 0) (L r : ℝ)
    (v : C(Set.Icc (-ρ') 0, ℝ)) (x : ℝ) : ℝ :=
  (Real.exp (2 * x ^ 2 / r ^ 2) / r ^ 2) *
    ∫ s in (-ρ')..x, clampedFunnelIntegrand Φ ρ' hρ L r v s

private lemma continuous_clampedFunnelIntegrand
    {δ ρ' L r : ℝ} {Φ : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hρ : -ρ' ≤ 0) (hρδ : ρ' ≤ δ)
    (hΦ_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Φ p.1 p.2 L r)
      (Set.Icc (-δ) δ ×ˢ Set.Icc (-(1 / 4 : ℝ)) (1 / 4)))
    (v : C(Set.Icc (-ρ') 0, ℝ)) :
    Continuous (clampedFunnelIntegrand Φ ρ' hρ L r v) := by
  have hc1 : Continuous (fun s : ℝ ↦ (Set.projIcc (-ρ') 0 hρ s : ℝ)) :=
    continuous_subtype_val.comp continuous_projIcc
  have hc2 : Continuous (fun s : ℝ ↦ (Set.projIcc (-(1 / 4 : ℝ)) (1 / 4) (by norm_num)
      (v (Set.projIcc (-ρ') 0 hρ s)) : ℝ)) :=
    continuous_subtype_val.comp (continuous_projIcc.comp (v.continuous.comp continuous_projIcc))
  have hmaps : ∀ s : ℝ, ((Set.projIcc (-ρ') 0 hρ s : ℝ),
      (Set.projIcc (-(1 / 4 : ℝ)) (1 / 4) (by norm_num) (v (Set.projIcc (-ρ') 0 hρ s)) : ℝ)) ∈
        Set.Icc (-δ) δ ×ˢ Set.Icc (-(1 / 4 : ℝ)) (1 / 4) := by
    intro s
    have hs := (Set.projIcc (-ρ') 0 hρ s).2
    exact ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩,
      (Set.projIcc (-(1 / 4 : ℝ)) (1 / 4) (by norm_num) _).2⟩
  have hexp : Continuous (fun s : ℝ ↦ Real.exp (-2 * s ^ 2 / r ^ 2)) := by fun_prop
  exact hexp.mul (hΦ_cont.comp_continuous (hc1.prodMk hc2) hmaps)

private lemma hasDerivAt_leftFunnelRaw
    {δ ρ' L r : ℝ} {Φ : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hρ : -ρ' ≤ 0) (hρδ : ρ' ≤ δ)
    (hΦ_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Φ p.1 p.2 L r)
      (Set.Icc (-δ) δ ×ˢ Set.Icc (-(1 / 4 : ℝ)) (1 / 4)))
    (v : C(Set.Icc (-ρ') 0, ℝ)) (x : ℝ) :
    HasDerivAt (leftFunnelRaw Φ ρ' hρ L r v)
      ((4 * x * leftFunnelRaw Φ ρ' hρ L r v x +
        Φ (Set.projIcc (-ρ') 0 hρ x)
          (Set.projIcc (-(1 / 4 : ℝ)) (1 / 4) (by norm_num) (v (Set.projIcc (-ρ') 0 hρ x))) L r) /
        r ^ 2) x := by
  let g := clampedFunnelIntegrand Φ ρ' hρ L r v
  have hg : Continuous g := continuous_clampedFunnelIntegrand hρ hρδ hΦ_cont v
  have hG : HasDerivAt (fun u : ℝ ↦ ∫ s in (-ρ')..u, g s) (g x) x :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable (-ρ') x)
      (hg.stronglyMeasurableAtFilter volume (nhds x)) hg.continuousAt
  have hsq : HasDerivAt (fun u : ℝ ↦ 2 * u ^ 2 / r ^ 2) (4 * x / r ^ 2) x := by
    have hp : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    refine ((hp.const_mul 2).div_const (r ^ 2)).congr_deriv ?_
    ring
  have hE := ((Real.hasDerivAt_exp (2 * x ^ 2 / r ^ 2)).comp x hsq).div_const (r ^ 2)
  have hprod : HasDerivAt (leftFunnelRaw Φ ρ' hρ L r v)
      (((Real.exp (2 * x ^ 2 / r ^ 2) * (4 * x / r ^ 2)) / r ^ 2) * (∫ s in (-ρ')..x, g s) +
        (Real.exp (2 * x ^ 2 / r ^ 2) / r ^ 2) * g x) x := hE.mul hG
  refine hprod.congr_deriv ?_
  have hexp_cancel : Real.exp (2 * x ^ 2 / r ^ 2) * Real.exp (-2 * x ^ 2 / r ^ 2) = 1 := by
    rw [← Real.exp_add]
    have h0 : 2 * x ^ 2 / r ^ 2 + -2 * x ^ 2 / r ^ 2 = 0 := by ring
    rw [h0, Real.exp_zero]
  set I := ∫ s in (-ρ')..x, clampedFunnelIntegrand Φ ρ' hρ L r v s
  set fv := Φ (Set.projIcc (-ρ') 0 hρ x)
    (Set.projIcc (-(1 / 4 : ℝ)) (1 / 4) (by norm_num) (v (Set.projIcc (-ρ') 0 hρ x))) L r
  change ((Real.exp (2 * x ^ 2 / r ^ 2) * (4 * x / r ^ 2)) / r ^ 2) * I +
    (Real.exp (2 * x ^ 2 / r ^ 2) / r ^ 2) * (Real.exp (-2 * x ^ 2 / r ^ 2) * fv) =
      (4 * x * ((Real.exp (2 * x ^ 2 / r ^ 2) / r ^ 2) * I) + fv) / r ^ 2
  linear_combination (fv / r ^ 2) * hexp_cancel

private lemma clamped_kernel_pointwise_eq
    {ρ' L r x s : ℝ} {Φ : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hρ : -ρ' ≤ 0) (v : C(Set.Icc (-ρ') 0, ℝ))
    (hv : ∀ y : Set.Icc (-ρ') 0, |v y| ≤ 1 / 4) (hsIcc : s ∈ Set.Icc (-ρ') 0) :
    Real.exp (2 * x ^ 2 / r ^ 2) * clampedFunnelIntegrand Φ ρ' hρ L r v s =
      Real.exp (2 * (x ^ 2 - s ^ 2) / r ^ 2) * Φ s (v (Set.projIcc (-ρ') 0 hρ s)) L r := by
  unfold clampedFunnelIntegrand
  have hv_mem : v (Set.projIcc (-ρ') 0 hρ s) ∈ Set.Icc (-(1 / 4 : ℝ)) (1 / 4) :=
    abs_le.mp (hv (Set.projIcc (-ρ') 0 hρ s))
  rw [congrArg Subtype.val (Set.projIcc_of_mem (by norm_num) hv_mem),
    congrArg Subtype.val (Set.projIcc_of_mem hρ hsIcc), ← mul_assoc, ← Real.exp_add]
  congr 2
  ring

private lemma leftFunnelRaw_eq_kernel_integral
    {ρ' L r : ℝ} {Φ : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hρ : -ρ' ≤ 0) (v : C(Set.Icc (-ρ') 0, ℝ))
    (hv : ∀ y : Set.Icc (-ρ') 0, |v y| ≤ 1 / 4) {x : ℝ} (hx : x ∈ Set.Icc (-ρ') 0) :
    leftFunnelRaw Φ ρ' hρ L r v x =
      (1 / r ^ 2) * ∫ s in (-ρ')..x,
        Real.exp (2 * (x ^ 2 - s ^ 2) / r ^ 2) * Φ s (v (Set.projIcc (-ρ') 0 hρ s)) L r := by
  unfold leftFunnelRaw
  have hpull : (Real.exp (2 * x ^ 2 / r ^ 2) / r ^ 2) *
      (∫ s in (-ρ')..x, clampedFunnelIntegrand Φ ρ' hρ L r v s) =
    (1 / r ^ 2) * ∫ s in (-ρ')..x,
      Real.exp (2 * x ^ 2 / r ^ 2) * clampedFunnelIntegrand Φ ρ' hρ L r v s := by
    rw [intervalIntegral.integral_const_mul]
    ring
  rw [hpull]
  congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le hx.1] at hs
  exact clamped_kernel_pointwise_eq hρ v hv ⟨hs.1, le_trans hs.2 hx.2⟩

private lemma intervalIntegrable_kernel_eval
    {δ ρ' L r x : ℝ} {Φ : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hρ : -ρ' ≤ 0) (hρδ : ρ' ≤ δ)
    (hΦ_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Φ p.1 p.2 L r)
      (Set.Icc (-δ) δ ×ˢ Set.Icc (-(1 / 4 : ℝ)) (1 / 4)))
    (v : C(Set.Icc (-ρ') 0, ℝ)) (hv : ∀ y : Set.Icc (-ρ') 0, |v y| ≤ 1 / 4)
    (hx : x ∈ Set.Icc (-ρ') 0) :
    IntervalIntegrable
      (fun s ↦ Real.exp (2 * (x ^ 2 - s ^ 2) / r ^ 2) *
        Φ s (v (Set.projIcc (-ρ') 0 hρ s)) L r) volume (-ρ') x := by
  have hc : Continuous (fun s ↦ Real.exp (2 * x ^ 2 / r ^ 2) *
      clampedFunnelIntegrand Φ ρ' hρ L r v s) :=
    continuous_const.mul (continuous_clampedFunnelIntegrand hρ hρδ hΦ_cont v)
  refine (hc.intervalIntegrable (μ := volume) (-ρ') x).congr fun s hs ↦ ?_
  rw [Set.uIoc_of_le hx.1] at hs
  exact clamped_kernel_pointwise_eq hρ v hv ⟨le_of_lt hs.1, le_trans hs.2 hx.2⟩

/-- **Left-interval canard funnel contraction family**: for fixed parameters `δ, M, C_M > 0`, a
spatial half-width `ρ' ∈ (0, δ]` satisfying the explicit contraction bounds, and `r ∈ (0, ρ']`,
constructs a parameter-indexed family `v : ℝ → ℝ → ℝ` on `[-ρ', 0]` solving the rescaled funnel
integral equation and ODE `r^2 v' = 4 x v + Φ(x, v, L, r)`, obeying the linear cone bound
`|v L x| ≤ (4 * C_M + 1) * (|x| + r)` and `|v L x| ≤ 1 / 4`, and varying continuously in `L` at
`x = 0`. -/
theorem exists_left_canard_funnel_family
    {δ M C_M ρ' r : ℝ}
    (hM : 0 ≤ M) (hCM : 0 < C_M)
    (hρ_pos : 0 < ρ') (hρ_le_δ : ρ' ≤ δ) (hρ_le_one : ρ' ≤ 1)
    (hr_pos : 0 < r) (hr_le_ρ : r ≤ ρ')
    (hρ_cone : 2 * (4 * C_M + 1) * ρ' ≤ min (1 / 4 : ℝ) (1 / (16 * (C_M + 1))))
    (Φ : ℝ → ℝ → ℝ → ℝ → ℝ)
    (hΦ_cont : ∀ L ∈ Set.Icc (-M) M,
      ContinuousOn (fun p : ℝ × ℝ ↦ Φ p.1 p.2 L r)
        (Set.Icc (-δ) δ ×ˢ Set.Icc (-(1 / 4 : ℝ)) (1 / 4)))
    (hΦ_lipL : ∀ x ∈ Set.Icc (-δ) δ, ∀ v ∈ Set.Icc (-(1 / 4 : ℝ)) (1 / 4),
      ∀ L₁ ∈ Set.Icc (-M) M, ∀ L₂ ∈ Set.Icc (-M) M,
        |Φ x v L₁ r - Φ x v L₂ r| ≤ C_M * r ^ 2 * |L₁ - L₂|)
    (hΦ_zero : ∀ x ∈ Set.Icc (-δ) δ, ∀ L ∈ Set.Icc (-M) M,
      |Φ x 0 L r| ≤ C_M * (x ^ 2 + r ^ 2))
    (hΦ_lipV : ∀ x ∈ Set.Icc (-δ) δ, ∀ v₁ ∈ Set.Icc (-(1 / 4 : ℝ)) (1 / 4),
      ∀ v₂ ∈ Set.Icc (-(1 / 4 : ℝ)) (1 / 4), ∀ L ∈ Set.Icc (-M) M,
        |Φ x v₁ L r - Φ x v₂ L r| ≤
          C_M * (x ^ 2 + r ^ 2 + (|x| + r ^ 2) * max |v₁| |v₂|) * |v₁ - v₂|) :
    ∃ v : ℝ → ℝ → ℝ,
      ContinuousOn (fun L ↦ v L 0) (Set.Icc (-M) M) ∧
      ∀ L ∈ Set.Icc (-M) M,
        (∀ x ∈ Set.Icc (-ρ') 0, |v L x| ≤ (4 * C_M + 1) * (|x| + r)) ∧
        (∀ x ∈ Set.Icc (-ρ') 0, |v L x| ≤ 1 / 4) ∧
        (∀ x ∈ Set.Icc (-ρ') 0,
          v L x = (1 / r ^ 2) * ∫ s in (-ρ')..x,
            Real.exp (2 * (x ^ 2 - s ^ 2) / r ^ 2) * Φ s (v L s) L r) ∧
        (∀ x ∈ Set.Icc (-ρ') 0,
          HasDerivWithinAt (v L) ((4 * x * v L x + Φ x (v L x) L r) / r ^ 2)
            (Set.Icc (-ρ') 0) x) := by
  have hρ : -ρ' ≤ 0 := by linarith
  have hM_le : -M ≤ M := by linarith
  let δ_v : ℝ := min (1 / 4 : ℝ) (1 / (16 * (C_M + 1)))
  let C_star : ℝ := 4 * C_M + 1
  have hδv_le_q : δ_v ≤ 1 / 4 := min_le_left _ _
  have hδv_small : 4 * C_M * δ_v ≤ 1 / 4 := four_mul_le_quarter hCM (min_le_right _ _)
  let Kset : Set C(Set.Icc (-ρ') 0, ℝ) :=
    {u | ∀ x : Set.Icc (-ρ') 0, |u x| ≤ C_star * (|x.1| + r)}
  have hK_closed : IsClosed Kset := by
    have heq : Kset = ⋂ x : Set.Icc (-ρ') 0,
        {u : C(Set.Icc (-ρ') 0, ℝ) | |u x| ≤ C_star * (|x.1| + r)} := by
      ext u
      simp [Kset]
    rw [heq]
    refine isClosed_iInter fun x ↦ ?_
    have heval : Continuous (fun u : C(Set.Icc (-ρ') 0, ℝ) ↦ u x) := by
      refine (LipschitzWith.of_dist_le_mul (K := 1) fun f g ↦ ?_).continuous
      simpa using ContinuousMap.dist_apply_le_dist x
    exact isClosed_le (continuous_abs.comp heval) continuous_const
  have hK_zero : (0 : C(Set.Icc (-ρ') 0, ℝ)) ∈ Kset := by
    intro x
    simp only [ContinuousMap.coe_zero, Pi.zero_apply, abs_zero]
    exact mul_nonneg (by positivity) (by positivity)
  have hK_le_δv : ∀ u ∈ Kset, ∀ x : Set.Icc (-ρ') 0, |u x| ≤ δ_v := by
    intro u hu x
    have hxabs : |x.1| ≤ ρ' := by
      rw [abs_of_nonpos x.2.2]
      linarith [x.2.1]
    calc
      |u x| ≤ C_star * (|x.1| + r) := hu x
      _ ≤ C_star * (2 * ρ') := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 2 * (4 * C_M + 1) * ρ' := by ring
      _ ≤ δ_v := hρ_cone
  let T : Set.Icc (-M) M → C(Set.Icc (-ρ') 0, ℝ) → C(Set.Icc (-ρ') 0, ℝ) :=
    fun L u ↦
      { toFun := fun x ↦ leftFunnelRaw Φ ρ' hρ L.1 r u x.1
        continuous_toFun :=
          (continuous_iff_continuousAt.mpr fun z ↦
            (hasDerivAt_leftFunnelRaw hρ hρ_le_δ (hΦ_cont L.1 L.2) u z).continuousAt).comp
              continuous_subtype_val }
  have hT_maps : ∀ L : Set.Icc (-M) M, Set.MapsTo (T L) Kset Kset := by
    intro L u hu x
    have hu_q : ∀ y : Set.Icc (-ρ') 0, |u y| ≤ 1 / 4 :=
      fun y ↦ le_trans (hK_le_δv u hu y) hδv_le_q
    change |leftFunnelRaw Φ ρ' hρ L.1 r u x.1| ≤ C_star * (|x.1| + r)
    rw [leftFunnelRaw_eq_kernel_integral hρ u hu_q x.2, abs_mul,
      abs_of_pos (show 0 < 1 / r ^ 2 by positivity)]
    have habs_int := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
      (f := fun s ↦ Real.exp (2 * (x.1 ^ 2 - s ^ 2) / r ^ 2) *
        Φ s (u (Set.projIcc (-ρ') 0 hρ s)) L.1 r) x.2.1
    have hint_abs :=
      (intervalIntegrable_kernel_eval hρ hρ_le_δ (hΦ_cont L.1 L.2) u hu_q x.2).abs
    let cDom := C_M + 2 * C_M * (ρ' + δ_v) * C_star
    have hint_dom : IntervalIntegrable
        (fun s ↦ cDom * ((s ^ 2 + r ^ 2) * Real.exp (2 * (x.1 ^ 2 - s ^ 2) / r ^ 2)))
        volume (-ρ') x.1 :=
      (continuous_const.mul (((continuous_pow 2).add continuous_const).mul
        (cont_quad_exp (x.1 ^ 2) r))).intervalIntegrable (μ := volume) (-ρ') x.1
    have hpw : ∀ s ∈ Set.Icc (-ρ') x.1,
        |Real.exp (2 * (x.1 ^ 2 - s ^ 2) / r ^ 2) * Φ s (u (Set.projIcc (-ρ') 0 hρ s)) L.1 r| ≤
          cDom * ((s ^ 2 + r ^ 2) * Real.exp (2 * (x.1 ^ 2 - s ^ 2) / r ^ 2)) := by
      intro s hs
      have hsIcc : s ∈ Set.Icc (-ρ') 0 := ⟨hs.1, le_trans hs.2 x.2.2⟩
      have hsδ : s ∈ Set.Icc (-δ) δ := ⟨by linarith [hsIcc.1], by linarith [hsIcc.2]⟩
      rw [Set.projIcc_of_mem hρ hsIcc]
      let vs := u ⟨s, hsIcc⟩
      have hvs_δv : |vs| ≤ δ_v := hK_le_δv u hu ⟨s, hsIcc⟩
      have hvs_q : vs ∈ Set.Icc (-(1 / 4 : ℝ)) (1 / 4) := abs_le.mp (le_trans hvs_δv hδv_le_q)
      have hΦ0 := hΦ_zero s hsδ L.1 L.2
      have hΦd := hΦ_lipV s hsδ vs hvs_q 0 ⟨by norm_num, by norm_num⟩ L.1 L.2
      rw [sub_zero, abs_zero, max_eq_left (abs_nonneg vs)] at hΦd
      have htri : |Φ s vs L.1 r| ≤ |Φ s 0 L.1 r| + |Φ s vs L.1 r - Φ s 0 L.1 r| := by
        simpa using abs_add_le (Φ s 0 L.1 r) (Φ s vs L.1 r - Φ s 0 L.1 r)
      have hs_abs : |s| ≤ ρ' := by
        rw [abs_of_nonpos hsIcc.2]
        linarith [hsIcc.1]
      have hr_le_one : r ≤ 1 := le_trans hr_le_ρ hρ_le_one
      have hδv_nn : 0 ≤ δ_v := le_trans (abs_nonneg vs) hvs_δv
      have hfactor : s ^ 2 + r ^ 2 + (|s| + r ^ 2) * |vs| ≤ (ρ' + δ_v) * (|s| + r) := by
        have h1 : s ^ 2 ≤ ρ' * |s| := by
          nlinarith [sq_abs s, mul_le_mul_of_nonneg_right hs_abs (abs_nonneg s)]
        have h3 := mul_le_mul (show |s| + r ^ 2 ≤ |s| + r by nlinarith) hvs_δv
          (abs_nonneg vs) (by positivity)
        nlinarith
      have hsq2 : (|s| + r) ^ 2 ≤ 2 * (s ^ 2 + r ^ 2) := by
        nlinarith [sq_nonneg (|s| - r), sq_abs s]
      have hm1 := mul_le_mul_of_nonneg_left
        (mul_le_mul hfactor (hu ⟨s, hsIcc⟩) (abs_nonneg vs) (by positivity)) hCM.le
      have hm2 := mul_le_mul_of_nonneg_left hsq2 (show 0 ≤ C_M * (ρ' + δ_v) * C_star by positivity)
      have htot : |Φ s vs L.1 r| ≤ cDom * (s ^ 2 + r ^ 2) := by
        dsimp only [cDom]
        linarith [show C_M * (((ρ' + δ_v) * (|s| + r)) * (C_star * (|s| + r))) =
          C_M * (ρ' + δ_v) * C_star * (|s| + r) ^ 2 by ring]
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have hmE := mul_le_mul_of_nonneg_left htot
        (Real.exp_nonneg (2 * (x.1 ^ 2 - s ^ 2) / r ^ 2))
      linarith [show Real.exp (2 * (x.1 ^ 2 - s ^ 2) / r ^ 2) * (cDom * (s ^ 2 + r ^ 2)) =
        cDom * ((s ^ 2 + r ^ 2) * Real.exp (2 * (x.1 ^ 2 - s ^ 2) / r ^ 2)) by ring]
    have hmono := intervalIntegral.integral_mono_on x.2.1 hint_abs hint_dom hpw
    rw [intervalIntegral.integral_const_mul] at hmono
    have hcone := cone_kernel_integral_le x.2 hr_pos
    have hδv_nn : 0 ≤ δ_v := le_trans (abs_nonneg _) (hK_le_δv 0 hK_zero x)
    have hcDom_nn : 0 ≤ cDom := by
      dsimp only [cDom]
      positivity
    have hcoeff : 2 * cDom ≤ C_star := by
      dsimp only [cDom]
      nlinarith [show 0 < C_star by positivity]
    have hm1 := mul_le_mul_of_nonneg_left (le_trans habs_int hmono)
      (show 0 ≤ 1 / r ^ 2 by positivity)
    have hm2 := mul_le_mul_of_nonneg_left hcone hcDom_nn
    have hm3 := mul_le_mul_of_nonneg_right hcoeff (show 0 ≤ |x.1| + r by positivity)
    set Ic := ∫ s in (-ρ')..x.1, (s ^ 2 + r ^ 2) * Real.exp (2 * (x.1 ^ 2 - s ^ 2) / r ^ 2)
    linarith [show (1 / r ^ 2) * (cDom * Ic) = cDom * ((1 / r ^ 2) * Ic) by ring,
      show cDom * (2 * (|x.1| + r)) = 2 * cDom * (|x.1| + r) by ring]
  have hT_lip : ∀ L : Set.Icc (-M) M, ∀ u₁ ∈ Kset, ∀ u₂ ∈ Kset,
      dist (T L u₁) (T L u₂) ≤ (1 / 2 : ℝ) * dist u₁ u₂ := by
    intro L u₁ hu₁ u₂ hu₂
    refine (ContinuousMap.dist_le (by positivity)).mpr fun x ↦ ?_
    rw [Real.dist_eq]
    have hu₁_q : ∀ y : Set.Icc (-ρ') 0, |u₁ y| ≤ 1 / 4 :=
      fun y ↦ le_trans (hK_le_δv u₁ hu₁ y) hδv_le_q
    have hu₂_q : ∀ y : Set.Icc (-ρ') 0, |u₂ y| ≤ 1 / 4 :=
      fun y ↦ le_trans (hK_le_δv u₂ hu₂ y) hδv_le_q
    change |leftFunnelRaw Φ ρ' hρ L.1 r u₁ x.1 - leftFunnelRaw Φ ρ' hρ L.1 r u₂ x.1| ≤
      (1 / 2 : ℝ) * dist u₁ u₂
    rw [leftFunnelRaw_eq_kernel_integral hρ u₁ hu₁_q x.2,
      leftFunnelRaw_eq_kernel_integral hρ u₂ hu₂_q x.2, ← mul_sub]
    have hint1 := intervalIntegrable_kernel_eval hρ hρ_le_δ (hΦ_cont L.1 L.2) u₁ hu₁_q x.2
    have hint2 := intervalIntegrable_kernel_eval hρ hρ_le_δ (hΦ_cont L.1 L.2) u₂ hu₂_q x.2
    rw [← intervalIntegral.integral_sub hint1 hint2, abs_mul,
      abs_of_pos (show 0 < 1 / r ^ 2 by positivity)]
    have habs_int := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
      (f := fun s ↦ Real.exp (2 * (x.1 ^ 2 - s ^ 2) / r ^ 2) *
          Φ s (u₁ (Set.projIcc (-ρ') 0 hρ s)) L.1 r -
        Real.exp (2 * (x.1 ^ 2 - s ^ 2) / r ^ 2) *
          Φ s (u₂ (Set.projIcc (-ρ') 0 hρ s)) L.1 r) x.2.1
    let wK := fun s : ℝ ↦
      ((ρ' + δ_v) * (|s| * Real.exp (2 * (x.1 ^ 2 - s ^ 2) / r ^ 2)) +
        (2 * r ^ 2) * Real.exp (2 * (x.1 ^ 2 - s ^ 2) / r ^ 2))
    have hiA : IntervalIntegrable
        (fun s ↦ (ρ' + δ_v) * (|s| * Real.exp (2 * (x.1 ^ 2 - s ^ 2) / r ^ 2))) volume (-ρ') x.1 :=
      (continuous_const.mul (continuous_abs.mul
        (cont_quad_exp (x.1 ^ 2) r))).intervalIntegrable (μ := volume) (-ρ') x.1
    have hiB : IntervalIntegrable
        (fun s ↦ (2 * r ^ 2) * Real.exp (2 * (x.1 ^ 2 - s ^ 2) / r ^ 2)) volume (-ρ') x.1 :=
      (continuous_const.mul
        (cont_quad_exp (x.1 ^ 2) r)).intervalIntegrable (μ := volume) (-ρ') x.1
    have hint_w : IntervalIntegrable (fun s ↦ (C_M * dist u₁ u₂) * wK s) volume (-ρ') x.1 :=
      (hiA.add hiB).const_mul (C_M * dist u₁ u₂)
    have hδv_nn : 0 ≤ δ_v := le_trans (abs_nonneg _) (hK_le_δv u₁ hu₁ x)
    have hpw : ∀ s ∈ Set.Icc (-ρ') x.1,
        |Real.exp (2 * (x.1 ^ 2 - s ^ 2) / r ^ 2) * Φ s (u₁ (Set.projIcc (-ρ') 0 hρ s)) L.1 r -
          Real.exp (2 * (x.1 ^ 2 - s ^ 2) / r ^ 2) * Φ s (u₂ (Set.projIcc (-ρ') 0 hρ s)) L.1 r| ≤
            (C_M * dist u₁ u₂) * wK s := by
      intro s hs
      have hsIcc : s ∈ Set.Icc (-ρ') 0 := ⟨hs.1, le_trans hs.2 x.2.2⟩
      have hsδ : s ∈ Set.Icc (-δ) δ := ⟨by linarith [hsIcc.1], by linarith [hsIcc.2]⟩
      rw [Set.projIcc_of_mem hρ hsIcc, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hlip := hΦ_lipV s hsδ (u₁ ⟨s, hsIcc⟩) (abs_le.mp (hu₁_q _))
        (u₂ ⟨s, hsIcc⟩) (abs_le.mp (hu₂_q _)) L.1 L.2
      have hmax : max |u₁ ⟨s, hsIcc⟩| |u₂ ⟨s, hsIcc⟩| ≤ δ_v :=
        max_le (hK_le_δv u₁ hu₁ ⟨s, hsIcc⟩) (hK_le_δv u₂ hu₂ ⟨s, hsIcc⟩)
      have hdist : |u₁ ⟨s, hsIcc⟩ - u₂ ⟨s, hsIcc⟩| ≤ dist u₁ u₂ := by
        simpa [Real.dist_eq] using ContinuousMap.dist_apply_le_dist (f := u₁) (g := u₂) ⟨s, hsIcc⟩
      have hs_abs : |s| ≤ ρ' := by
        rw [abs_of_nonpos hsIcc.2]
        linarith [hsIcc.1]
      have h1 : s ^ 2 ≤ ρ' * |s| := by
        nlinarith [sq_abs s, mul_le_mul_of_nonneg_right hs_abs (abs_nonneg s)]
      have h2 := mul_le_mul_of_nonneg_left hmax (show 0 ≤ |s| + r ^ 2 by positivity)
      have hwt : s ^ 2 + r ^ 2 + (|s| + r ^ 2) * max |u₁ ⟨s, hsIcc⟩| |u₂ ⟨s, hsIcc⟩| ≤
          (ρ' + δ_v) * |s| + 2 * r ^ 2 := by nlinarith [sq_nonneg r, hδv_le_q]
      have hmC := mul_le_mul_of_nonneg_left
        (mul_le_mul hwt hdist (abs_nonneg _) (by positivity)) hCM.le
      have hstep : |Φ s (u₁ ⟨s, hsIcc⟩) L.1 r - Φ s (u₂ ⟨s, hsIcc⟩) L.1 r| ≤
          C_M * ((ρ' + δ_v) * |s| + 2 * r ^ 2) * dist u₁ u₂ := by linarith
      have hmE := mul_le_mul_of_nonneg_left hstep
        (Real.exp_nonneg (2 * (x.1 ^ 2 - s ^ 2) / r ^ 2))
      have heq_wK : Real.exp (2 * (x.1 ^ 2 - s ^ 2) / r ^ 2) *
          (C_M * ((ρ' + δ_v) * |s| + 2 * r ^ 2) * dist u₁ u₂) =
            (C_M * dist u₁ u₂) * wK s := by
        unfold wK
        ring
      linarith
    have hmono := intervalIntegral.integral_mono_on x.2.1 (hint1.sub hint2).abs hint_w hpw
    rw [intervalIntegral.integral_const_mul] at hmono
    have hw_bound : (1 / r ^ 2) * ∫ s in (-ρ')..x.1, wK s ≤ 3 * ρ' + δ_v := by
      have heq_w : (∫ s in (-ρ')..x.1, wK s) =
          (ρ' + δ_v) * (∫ s in (-ρ')..x.1, |s| * Real.exp (2 * (x.1 ^ 2 - s ^ 2) / r ^ 2)) +
            (2 * r ^ 2) * (∫ s in (-ρ')..x.1, Real.exp (2 * (x.1 ^ 2 - s ^ 2) / r ^ 2)) := by
        unfold wK
        rw [intervalIntegral.integral_add hiA hiB,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      rw [heq_w]
      have hbA := mul_le_mul_of_nonneg_left (integral_abs_mul_exp_kernel_le x.2 hr_pos)
        (show 0 ≤ ρ' + δ_v by positivity)
      have hbB := integral_exp_kernel_le x.2 (r := r)
      set IA := ∫ s in (-ρ')..x.1, |s| * Real.exp (2 * (x.1 ^ 2 - s ^ 2) / r ^ 2)
      set IB := ∫ s in (-ρ')..x.1, Real.exp (2 * (x.1 ^ 2 - s ^ 2) / r ^ 2)
      have hsc : (1 / r ^ 2) * ((ρ' + δ_v) * IA + (2 * r ^ 2) * IB) =
          (ρ' + δ_v) * ((1 / r ^ 2) * IA) + 2 * IB := by field_simp [ne_of_gt hr_pos]
      linarith
    have hcoeff_half : C_M * (3 * ρ' + δ_v) ≤ 1 / 2 := by linarith [hρ_cone, hδv_le_q, hδv_small]
    have hm1 := mul_le_mul_of_nonneg_left (le_trans habs_int hmono)
      (show 0 ≤ 1 / r ^ 2 by positivity)
    have hd_nn : 0 ≤ dist u₁ u₂ := dist_nonneg
    have hm2 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hw_bound hCM.le) hd_nn
    have hm3 := mul_le_mul_of_nonneg_left hcoeff_half hd_nn
    set Iw := ∫ s in (-ρ')..x.1, wK s
    linarith [show (1 / r ^ 2) * ((C_M * dist u₁ u₂) * Iw) =
      dist u₁ u₂ * (C_M * ((1 / r ^ 2) * Iw)) by ring]
  have hex_fp : ∀ L : Set.Icc (-M) M, ∃ u ∈ Kset, Function.IsFixedPt (T L) u := by
    intro L
    have hcontr : ContractingWith (1 / 2) (Set.MapsTo.restrict (T L) Kset Kset (hT_maps L)) :=
      ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ hT_lip L u₁.1 u₁.2 u₂.1 u₂.2⟩
    obtain ⟨u, huK, hufp, _, _⟩ :=
      ContractingWith.exists_fixedPoint' hK_closed.isComplete (hT_maps L) hcontr hK_zero
        (edist_ne_top 0 (T L 0))
    exact ⟨u, huK, hufp⟩
  choose u_fp hu_fp_K hu_fp_eq using hex_fp
  let v_fam : ℝ → ℝ → ℝ := fun L x ↦
    leftFunnelRaw Φ ρ' hρ (Set.projIcc (-M) M hM_le L).1 r (u_fp (Set.projIcc (-M) M hM_le L)) x
  have hv_on_Icc : ∀ L (hL : L ∈ Set.Icc (-M) M) x (hx : x ∈ Set.Icc (-ρ') 0),
      v_fam L x = u_fp ⟨L, hL⟩ ⟨x, hx⟩ := by
    intro L hL x hx
    change leftFunnelRaw Φ ρ' hρ (Set.projIcc (-M) M hM_le L).1 r
      (u_fp (Set.projIcc (-M) M hM_le L)) x = u_fp ⟨L, hL⟩ ⟨x, hx⟩
    rw [Set.projIcc_of_mem hM_le hL]
    exact congrArg (fun f : C(Set.Icc (-ρ') 0, ℝ) ↦ f ⟨x, hx⟩) (hu_fp_eq ⟨L, hL⟩)
  have hL_lip : ∀ L₁ ∈ Set.Icc (-M) M, ∀ L₂ ∈ Set.Icc (-M) M,
      |v_fam L₁ 0 - v_fam L₂ 0| ≤ 2 * C_M * ρ' * |L₁ - L₂| := by
    intro L₁ hL₁ L₂ hL₂
    let p₁ : Set.Icc (-M) M := ⟨L₁, hL₁⟩
    let p₂ : Set.Icc (-M) M := ⟨L₂, hL₂⟩
    have h0_mem : (0 : ℝ) ∈ Set.Icc (-ρ') 0 := ⟨hρ, le_rfl⟩
    rw [hv_on_Icc L₁ hL₁ 0 h0_mem, hv_on_Icc L₂ hL₂ 0 h0_mem]
    have hshift : dist (T p₁ (u_fp p₂)) (T p₂ (u_fp p₂)) ≤ C_M * ρ' * |L₁ - L₂| := by
      refine (ContinuousMap.dist_le (by positivity)).mpr fun x ↦ ?_
      rw [Real.dist_eq]
      have hu₂_q : ∀ y : Set.Icc (-ρ') 0, |u_fp p₂ y| ≤ 1 / 4 :=
        fun y ↦ le_trans (hK_le_δv (u_fp p₂) (hu_fp_K p₂) y) hδv_le_q
      change |leftFunnelRaw Φ ρ' hρ L₁ r (u_fp p₂) x.1 -
        leftFunnelRaw Φ ρ' hρ L₂ r (u_fp p₂) x.1| ≤ C_M * ρ' * |L₁ - L₂|
      rw [leftFunnelRaw_eq_kernel_integral hρ (u_fp p₂) hu₂_q x.2,
        leftFunnelRaw_eq_kernel_integral hρ (u_fp p₂) hu₂_q x.2, ← mul_sub]
      have hintL1 := intervalIntegrable_kernel_eval hρ hρ_le_δ (hΦ_cont L₁ hL₁) (u_fp p₂) hu₂_q x.2
      have hintL2 := intervalIntegrable_kernel_eval hρ hρ_le_δ (hΦ_cont L₂ hL₂) (u_fp p₂) hu₂_q x.2
      rw [← intervalIntegral.integral_sub hintL1 hintL2, abs_mul,
        abs_of_pos (show 0 < 1 / r ^ 2 by positivity)]
      have habs_int := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
        (f := fun s ↦ Real.exp (2 * (x.1 ^ 2 - s ^ 2) / r ^ 2) *
            Φ s (u_fp p₂ (Set.projIcc (-ρ') 0 hρ s)) L₁ r -
          Real.exp (2 * (x.1 ^ 2 - s ^ 2) / r ^ 2) *
            Φ s (u_fp p₂ (Set.projIcc (-ρ') 0 hρ s)) L₂ r) x.2.1
      have hint_dom : IntervalIntegrable
          (fun s ↦ (C_M * r ^ 2 * |L₁ - L₂|) * Real.exp (2 * (x.1 ^ 2 - s ^ 2) / r ^ 2))
          volume (-ρ') x.1 :=
        (continuous_const.mul (cont_quad_exp (x.1 ^ 2) r)).intervalIntegrable
          (μ := volume) (-ρ') x.1
      have hpw : ∀ s ∈ Set.Icc (-ρ') x.1,
          |Real.exp (2 * (x.1 ^ 2 - s ^ 2) / r ^ 2) *
              Φ s (u_fp p₂ (Set.projIcc (-ρ') 0 hρ s)) L₁ r -
            Real.exp (2 * (x.1 ^ 2 - s ^ 2) / r ^ 2) *
              Φ s (u_fp p₂ (Set.projIcc (-ρ') 0 hρ s)) L₂ r| ≤
            (C_M * r ^ 2 * |L₁ - L₂|) * Real.exp (2 * (x.1 ^ 2 - s ^ 2) / r ^ 2) := by
        intro s hs
        have hsIcc : s ∈ Set.Icc (-ρ') 0 := ⟨hs.1, le_trans hs.2 x.2.2⟩
        have hsδ : s ∈ Set.Icc (-δ) δ := ⟨by linarith [hsIcc.1], by linarith [hsIcc.2]⟩
        rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hl := hΦ_lipL s hsδ _ (abs_le.mp (hu₂_q (Set.projIcc (-ρ') 0 hρ s))) L₁ hL₁ L₂ hL₂
        calc
          Real.exp (2 * (x.1 ^ 2 - s ^ 2) / r ^ 2) *
              |Φ s (u_fp p₂ (Set.projIcc (-ρ') 0 hρ s)) L₁ r -
                Φ s (u_fp p₂ (Set.projIcc (-ρ') 0 hρ s)) L₂ r|
            ≤ Real.exp (2 * (x.1 ^ 2 - s ^ 2) / r ^ 2) * (C_M * r ^ 2 * |L₁ - L₂|) :=
              mul_le_mul_of_nonneg_left hl (Real.exp_nonneg _)
          _ = (C_M * r ^ 2 * |L₁ - L₂|) * Real.exp (2 * (x.1 ^ 2 - s ^ 2) / r ^ 2) := by ring
      have hmono := intervalIntegral.integral_mono_on x.2.1 (hintL1.sub hintL2).abs hint_dom hpw
      rw [intervalIntegral.integral_const_mul] at hmono
      have hb := integral_exp_kernel_le x.2 (r := r)
      have hm1 := mul_le_mul_of_nonneg_left (le_trans habs_int hmono)
        (show 0 ≤ 1 / r ^ 2 by positivity)
      have hm2 := mul_le_mul_of_nonneg_left hb (show 0 ≤ C_M * |L₁ - L₂| by positivity)
      have hsc : (1 / r ^ 2) * ((C_M * r ^ 2 * |L₁ - L₂|) *
          ∫ s in (-ρ')..x.1, Real.exp (2 * (x.1 ^ 2 - s ^ 2) / r ^ 2)) =
            C_M * |L₁ - L₂| * ∫ s in (-ρ')..x.1, Real.exp (2 * (x.1 ^ 2 - s ^ 2) / r ^ 2) := by
        set Ik := ∫ s in (-ρ')..x.1, Real.exp (2 * (x.1 ^ 2 - s ^ 2) / r ^ 2)
        field_simp [ne_of_gt hr_pos]
      linarith
    have htri : dist (u_fp p₁) (u_fp p₂) ≤
        dist (T p₁ (u_fp p₁)) (T p₁ (u_fp p₂)) + dist (T p₁ (u_fp p₂)) (T p₂ (u_fp p₂)) := by
      have heq_lhs : dist (u_fp p₁) (u_fp p₂) = dist (T p₁ (u_fp p₁)) (T p₂ (u_fp p₂)) := by
        rw [hu_fp_eq p₁, hu_fp_eq p₂]
      exact le_of_eq_of_le heq_lhs (dist_triangle _ _ _)
    have hcontr12 := hT_lip p₁ (u_fp p₁) (hu_fp_K p₁) (u_fp p₂) (hu_fp_K p₂)
    have hdist_u : dist (u_fp p₁) (u_fp p₂) ≤ 2 * C_M * ρ' * |L₁ - L₂| := by linarith
    have hev0 : |u_fp p₁ ⟨0, h0_mem⟩ - u_fp p₂ ⟨0, h0_mem⟩| ≤ dist (u_fp p₁) (u_fp p₂) := by
      simpa [Real.dist_eq] using
        ContinuousMap.dist_apply_le_dist (f := u_fp p₁) (g := u_fp p₂) ⟨0, h0_mem⟩
    exact le_trans hev0 hdist_u
  refine ⟨v_fam, ?_, fun L hL ↦ ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩⟩
  · rw [Metric.continuousOn_iff]
    intro L₁ hL₁ ε hε
    refine ⟨ε / (2 * C_M * ρ' + 1), by positivity, fun L₂ hL₂ hd ↦ ?_⟩
    rw [Real.dist_eq] at hd ⊢
    have hden : 0 < 2 * C_M * ρ' + 1 := by positivity
    calc
      |v_fam L₂ 0 - v_fam L₁ 0| ≤ 2 * C_M * ρ' * |L₂ - L₁| := hL_lip L₂ hL₂ L₁ hL₁
      _ ≤ (2 * C_M * ρ' + 1) * |L₂ - L₁| := by nlinarith [abs_nonneg (L₂ - L₁)]
      _ < (2 * C_M * ρ' + 1) * (ε / (2 * C_M * ρ' + 1)) := mul_lt_mul_of_pos_left hd hden
      _ = ε := mul_div_cancel₀ ε (ne_of_gt hden)
  · rw [hv_on_Icc L hL x hx]
    exact hu_fp_K ⟨L, hL⟩ ⟨x, hx⟩
  · rw [hv_on_Icc L hL x hx]
    exact le_trans (hK_le_δv (u_fp ⟨L, hL⟩) (hu_fp_K ⟨L, hL⟩) ⟨x, hx⟩) hδv_le_q
  · have hLproj : Set.projIcc (-M) M hM_le L = ⟨L, hL⟩ := Set.projIcc_of_mem hM_le hL
    have hu_q : ∀ y : Set.Icc (-ρ') 0, |u_fp ⟨L, hL⟩ y| ≤ 1 / 4 :=
      fun y ↦ le_trans (hK_le_δv (u_fp ⟨L, hL⟩) (hu_fp_K ⟨L, hL⟩) y) hδv_le_q
    change leftFunnelRaw Φ ρ' hρ (Set.projIcc (-M) M hM_le L).1 r
      (u_fp (Set.projIcc (-M) M hM_le L)) x = _
    rw [hLproj, leftFunnelRaw_eq_kernel_integral hρ (u_fp ⟨L, hL⟩) hu_q hx]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hx.1] at hs
    have hsIcc : s ∈ Set.Icc (-ρ') 0 := ⟨hs.1, le_trans hs.2 hx.2⟩
    rw [Set.projIcc_of_mem hρ hsIcc, hv_on_Icc L hL s hsIcc]
  · have hLproj : Set.projIcc (-M) M hM_le L = ⟨L, hL⟩ := Set.projIcc_of_mem hM_le hL
    have hu_q : ∀ y : Set.Icc (-ρ') 0, |u_fp ⟨L, hL⟩ y| ≤ 1 / 4 :=
      fun y ↦ le_trans (hK_le_δv (u_fp ⟨L, hL⟩) (hu_fp_K ⟨L, hL⟩) y) hδv_le_q
    have hder := (hasDerivAt_leftFunnelRaw hρ hρ_le_δ (hΦ_cont L hL)
      (u_fp ⟨L, hL⟩) x).hasDerivWithinAt (s := Set.Icc (-ρ') 0)
    have hfun_eq : v_fam L = leftFunnelRaw Φ ρ' hρ L r (u_fp ⟨L, hL⟩) := by
      funext t
      change leftFunnelRaw Φ ρ' hρ (Set.projIcc (-M) M hM_le L).1 r
        (u_fp (Set.projIcc (-M) M hM_le L)) t = _
      rw [hLproj]
    rw [hfun_eq]
    refine hder.congr_deriv ?_
    have hpx : Set.projIcc (-ρ') 0 hρ x = ⟨x, hx⟩ := Set.projIcc_of_mem hρ hx
    have hvx_mem : u_fp ⟨L, hL⟩ ⟨x, hx⟩ ∈ Set.Icc (-(1 / 4 : ℝ)) (1 / 4) :=
      abs_le.mp (hu_q ⟨x, hx⟩)
    have heq_val : leftFunnelRaw Φ ρ' hρ L r (u_fp ⟨L, hL⟩) x = u_fp ⟨L, hL⟩ ⟨x, hx⟩ := by
      rw [← hfun_eq]
      exact hv_on_Icc L hL x hx
    rw [hpx, congrArg Subtype.val (Set.projIcc_of_mem (by norm_num) hvx_mem), heq_val]

/-! ### 3. Finite-Interval Gaussian Asymptotics and Melnikov Error -/

private lemma hasDerivAt_neg_two_sq_div (r s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ -2 * t ^ 2 / r ^ 2) (-4 * s / r ^ 2) s := by
  have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
  refine ((hp.const_mul (-2)).div_const (r ^ 2)).congr_deriv ?_
  ring

private lemma integral_quad_sub_gaussian_eq {ρ' r : ℝ} (hr : r ≠ 0) :
    (∫ s in (-ρ')..0, (s ^ 2 - r ^ 2 / 4) * Real.exp (-2 * s ^ 2 / r ^ 2)) =
      -(r ^ 2 / 4) * ρ' * Real.exp (-2 * ρ' ^ 2 / r ^ 2) := by
  have hc : Continuous (fun s : ℝ ↦ (s ^ 2 - r ^ 2 / 4) * Real.exp (-2 * s ^ 2 / r ^ 2)) := by
    fun_prop
  let prim := fun t : ℝ ↦ -(r ^ 2 / 4) * t * Real.exp (-2 * t ^ 2 / r ^ 2)
  have hftc : (∫ s in (-ρ')..0, (s ^ 2 - r ^ 2 / 4) * Real.exp (-2 * s ^ 2 / r ^ 2)) =
      prim 0 - prim (-ρ') := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := prim) ?_
      (hc.intervalIntegrable (μ := volume) (-ρ') 0)
    intro s _hs
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-2 * t ^ 2 / r ^ 2))
        (Real.exp (-2 * s ^ 2 / r ^ 2) * (-4 * s / r ^ 2)) s :=
      (Real.hasDerivAt_exp _).comp s (hasDerivAt_neg_two_sq_div r s)
    have hlin : HasDerivAt (fun t : ℝ ↦ -(r ^ 2 / 4) * t) (-(r ^ 2 / 4)) s := by
      simpa using (hasDerivAt_id s).const_mul (-(r ^ 2 / 4))
    refine (hlin.mul hexp).congr_deriv ?_
    field_simp [hr]
    ring
  rw [hftc]
  unfold prim
  ring_nf

private lemma integral_cube_gaussian_le {ρ' r : ℝ} (hρ : 0 ≤ ρ') (hr : 0 < r) :
    (1 / r ^ 2) * (∫ s in (-ρ')..0, |s| ^ 3 * Real.exp (-2 * s ^ 2 / r ^ 2)) ≤ r ^ 2 / 8 := by
  have hcongr : (∫ s in (-ρ')..0, |s| ^ 3 * Real.exp (-2 * s ^ 2 / r ^ 2)) =
      ∫ s in (-ρ')..0, (-s ^ 3) * Real.exp (-2 * s ^ 2 / r ^ 2) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le (by linarith : -ρ' ≤ 0)] at hs
    rw [abs_of_nonpos hs.2]
    ring
  rw [hcongr]
  have hc : Continuous (fun s : ℝ ↦ (-s ^ 3) * Real.exp (-2 * s ^ 2 / r ^ 2)) := by fun_prop
  let prim := fun t : ℝ ↦ (r ^ 2 / 4) * (t ^ 2 + r ^ 2 / 2) * Real.exp (-2 * t ^ 2 / r ^ 2)
  have hftc : (∫ s in (-ρ')..0, (-s ^ 3) * Real.exp (-2 * s ^ 2 / r ^ 2)) =
      prim 0 - prim (-ρ') := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := prim) ?_
      (hc.intervalIntegrable (μ := volume) (-ρ') 0)
    intro s _hs
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-2 * t ^ 2 / r ^ 2))
        (Real.exp (-2 * s ^ 2 / r ^ 2) * (-4 * s / r ^ 2)) s :=
      (Real.hasDerivAt_exp _).comp s (hasDerivAt_neg_two_sq_div r s)
    have hpoly : HasDerivAt (fun t : ℝ ↦ (r ^ 2 / 4) * (t ^ 2 + r ^ 2 / 2))
        ((r ^ 2 / 4) * (2 * s)) s := by
      have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2 + r ^ 2 / 2) (2 * s) s := by
        simpa using (hasDerivAt_pow 2 s).add_const (r ^ 2 / 2)
      exact hp.const_mul (r ^ 2 / 4)
    refine (hpoly.mul hexp).congr_deriv ?_
    field_simp [ne_of_gt hr]
    ring
  rw [hftc]
  have hp0 : prim 0 = r ^ 4 / 8 := by
    unfold prim
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, mul_zero,
      zero_div, Real.exp_zero, mul_one]
    ring
  have hp_nn : 0 ≤ prim (-ρ') := by
    unfold prim
    positivity
  rw [hp0]
  calc
    (1 / r ^ 2) * (r ^ 4 / 8 - prim (-ρ'))
      ≤ (1 / r ^ 2) * (r ^ 4 / 8) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = r ^ 2 / 8 := by field_simp [ne_of_gt hr]

private lemma gaussian_half_bounds {ρ' r : ℝ} (hr : 0 < r) (hrρ : r ≤ ρ') :
    r * Real.exp (-2) ≤ (∫ s in (-ρ')..0, Real.exp (-2 * s ^ 2 / r ^ 2)) ∧
      (∫ s in (-ρ')..0, Real.exp (-2 * s ^ 2 / r ^ 2)) ≤ 2 * r := by
  have hc : Continuous (fun s : ℝ ↦ Real.exp (-2 * s ^ 2 / r ^ 2)) := by fun_prop
  rw [(intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) (-ρ') (-r))
    (hc.intervalIntegrable (μ := volume) (-r) 0)).symm]
  have hle1 : -ρ' ≤ -r := by linarith
  have hle2 : -r ≤ 0 := by linarith
  have htail_nonneg : 0 ≤ ∫ s in (-ρ')..(-r), Real.exp (-2 * s ^ 2 / r ^ 2) :=
    intervalIntegral.integral_nonneg hle1 fun _ _ ↦ Real.exp_nonneg _
  have hcore_low : r * Real.exp (-2) ≤ ∫ s in (-r)..0, Real.exp (-2 * s ^ 2 / r ^ 2) := by
    have hm := intervalIntegral.integral_mono_on (μ := volume) hle2
      (intervalIntegrable_const (c := Real.exp (-2))) (hc.intervalIntegrable (-r) 0) ?_
    · rw [intervalIntegral.integral_const, smul_eq_mul, sub_neg_eq_add, zero_add] at hm
      exact hm
    · intro s hs
      apply Real.exp_le_exp.mpr
      have hs2 : s ^ 2 ≤ r ^ 2 := by nlinarith [hs.1, hs.2]
      calc
        (-2 : ℝ) = -2 * r ^ 2 / r ^ 2 := by field_simp [ne_of_gt hr]
        _ ≤ -2 * s ^ 2 / r ^ 2 := div_le_div_of_nonneg_right (by linarith) (sq_nonneg r)
  have hcore_high : (∫ s in (-r)..0, Real.exp (-2 * s ^ 2 / r ^ 2)) ≤ r := by
    have hm := intervalIntegral.integral_mono_on (μ := volume) hle2
      (hc.intervalIntegrable (-r) 0) (intervalIntegrable_const (c := (1 : ℝ))) ?_
    · rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_neg_eq_add, zero_add] at hm
      exact hm
    · intro s _hs
      exact Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg s]) (sq_nonneg r))
  have htail_high : (∫ s in (-ρ')..(-r), Real.exp (-2 * s ^ 2 / r ^ 2)) ≤ r := by
    have hcd : Continuous (fun s : ℝ ↦ (1 / r) * ((-s) * Real.exp (-2 * s ^ 2 / r ^ 2))) := by
      fun_prop
    have hm : (∫ s in (-ρ')..(-r), Real.exp (-2 * s ^ 2 / r ^ 2)) ≤
        ∫ s in (-ρ')..(-r), (1 / r) * ((-s) * Real.exp (-2 * s ^ 2 / r ^ 2)) := by
      refine intervalIntegral.integral_mono_on hle1 (hc.intervalIntegrable (-ρ') (-r))
        (hcd.intervalIntegrable (-ρ') (-r)) fun s hs ↦ ?_
      have hsr : 1 ≤ (1 / r) * (-s) := by
        rw [one_div, inv_mul_eq_div, one_le_div hr]
        linarith [hs.2]
      calc
        Real.exp (-2 * s ^ 2 / r ^ 2) = 1 * Real.exp (-2 * s ^ 2 / r ^ 2) := (one_mul _).symm
        _ ≤ ((1 / r) * (-s)) * Real.exp (-2 * s ^ 2 / r ^ 2) :=
            mul_le_mul_of_nonneg_right hsr (Real.exp_nonneg _)
        _ = (1 / r) * ((-s) * Real.exp (-2 * s ^ 2 / r ^ 2)) := by ring
    rw [intervalIntegral.integral_const_mul] at hm
    have hci : Continuous (fun s : ℝ ↦ (-s) * Real.exp (-2 * s ^ 2 / r ^ 2)) := by fun_prop
    let prim := fun t : ℝ ↦ (r ^ 2 / 4) * Real.exp (2 * (0 - t ^ 2) / r ^ 2)
    have hftc : (∫ s in (-ρ')..(-r), (-s) * Real.exp (-2 * s ^ 2 / r ^ 2)) =
        prim (-r) - prim (-ρ') := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := prim) ?_
        (hci.intervalIntegrable (-ρ') (-r))
      intro s _hs
      refine (hasDerivAt_quad_exp_prim (c := 0) (ne_of_gt hr) s).congr_deriv ?_
      congr 2
      ring
    have hexp_le1 : Real.exp (2 * (0 - (-r) ^ 2) / r ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg r]) (sq_nonneg r))
    have hpr : prim (-r) ≤ r ^ 2 / 4 := by
      unfold prim
      linarith [mul_le_mul_of_nonneg_left hexp_le1 (show 0 ≤ r ^ 2 / 4 by positivity)]
    have hp_nn : 0 ≤ prim (-ρ') := by
      unfold prim
      positivity
    have hinner_le : (∫ s in (-ρ')..(-r), (-s) * Real.exp (-2 * s ^ 2 / r ^ 2)) ≤ r ^ 2 := by
      nlinarith [sq_nonneg r]
    calc
      (∫ s in (-ρ')..(-r), Real.exp (-2 * s ^ 2 / r ^ 2))
        ≤ (1 / r) * ∫ s in (-ρ')..(-r), (-s) * Real.exp (-2 * s ^ 2 / r ^ 2) := hm
      _ ≤ (1 / r) * r ^ 2 := mul_le_mul_of_nonneg_left hinner_le (by positivity)
      _ = r := by field_simp [ne_of_gt hr]
  exact ⟨by linarith, by linarith⟩

private lemma nonlinear_cubic_bound
    {C_M C_star x s v r diff : ℝ}
    (hCM : 0 ≤ C_M) (hCs : 0 ≤ C_star) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hx_eq : |x| = |s|) (hv_cone : |v| ≤ C_star * (|s| + r))
    (hdiff : diff ≤ C_M * (x ^ 2 + r ^ 2 + (|x| + r ^ 2) * max |v| |(0 : ℝ)|) * |v - 0|) :
    diff ≤ 4 * C_M * (1 + C_star) * C_star * (|s| ^ 3 + r ^ 3) := by
  rw [sub_zero, abs_zero, max_eq_left (abs_nonneg v), hx_eq] at hdiff
  have hx2 : x ^ 2 = s ^ 2 := by rw [← sq_abs x, hx_eq, sq_abs s]
  rw [hx2] at hdiff
  have hr2 : r ^ 2 ≤ r := by nlinarith
  have h1 : s ^ 2 + r ^ 2 ≤ (|s| + r) ^ 2 := by nlinarith [sq_abs s, mul_nonneg (abs_nonneg s) hr0]
  have h3 : (|s| + r ^ 2) * |v| ≤ C_star * (|s| + r) ^ 2 := by
    calc
      (|s| + r ^ 2) * |v| ≤ (|s| + r) * (C_star * (|s| + r)) :=
        mul_le_mul (by linarith) hv_cone (abs_nonneg v) (by positivity)
      _ = C_star * (|s| + r) ^ 2 := by ring
  have hbr : s ^ 2 + r ^ 2 + (|s| + r ^ 2) * |v| ≤ (1 + C_star) * (|s| + r) ^ 2 := by linarith
  have hm := mul_le_mul hbr hv_cone (abs_nonneg v) (by positivity)
  calc
    diff ≤ C_M * ((s ^ 2 + r ^ 2 + (|s| + r ^ 2) * |v|) * |v|) := by linarith
    _ ≤ C_M * (((1 + C_star) * (|s| + r) ^ 2) * (C_star * (|s| + r))) :=
        mul_le_mul_of_nonneg_left hm hCM
    _ = C_M * (1 + C_star) * C_star * (|s| + r) ^ 3 := by ring
    _ ≤ C_M * (1 + C_star) * C_star * (4 * (|s| ^ 3 + r ^ 3)) :=
        mul_le_mul_of_nonneg_left (add_cube_le_four_mul (abs_nonneg s) hr0) (by positivity)
    _ = 4 * C_M * (1 + C_star) * C_star * (|s| ^ 3 + r ^ 3) := by ring

private lemma scale_rem_sum {r C_M C_nl I₃ I₁ I₀ : ℝ} (hr : r ≠ 0) :
    (1 / r ^ 2) * ((2 * C_M + C_nl) * I₃ + (2 * C_M * r ^ 2) * I₁ +
        (2 * C_M * r ^ 4 + C_nl * r ^ 3) * I₀) =
      (2 * C_M + C_nl) * ((1 / r ^ 2) * I₃) + (2 * C_M) * I₁ +
        (2 * C_M * r ^ 2 + C_nl * r) * I₀ := by
  field_simp [hr]

private lemma melnikov_jump_approx
    {δ C_M C_star ρ' r A β γ₀ L : ℝ}
    (hCM : 0 < C_M) (hCs : 0 < C_star)
    (hρ_pos : 0 < ρ') (hρ_le_δ : ρ' ≤ δ) (hρ_le_one : ρ' ≤ 1)
    (hr_pos : 0 < r) (hr_le_ρ : r ≤ ρ') (hA : A = -β / 8 - γ₀ / 2)
    (Φ : ℝ → ℝ → ℝ → ℝ → ℝ)
    (hΦ_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Φ p.1 p.2 L r)
      (Set.Icc (-δ) δ ×ˢ Set.Icc (-(1 / 4 : ℝ)) (1 / 4)))
    (hΦ_lipV : ∀ x ∈ Set.Icc (-δ) δ, ∀ v₁ ∈ Set.Icc (-(1 / 4 : ℝ)) (1 / 4),
      ∀ v₂ ∈ Set.Icc (-(1 / 4 : ℝ)) (1 / 4),
        |Φ x v₁ L r - Φ x v₂ L r| ≤
          C_M * (x ^ 2 + r ^ 2 + (|x| + r ^ 2) * max |v₁| |v₂|) * |v₁ - v₂|)
    (hΦ_jet : ∀ x ∈ Set.Icc (-δ) δ,
      |Φ x 0 L r - (β * x ^ 2 + (γ₀ + 2 * L) * r ^ 2)| ≤
        C_M * (|x| ^ 3 + r ^ 2 * |x| + r ^ 4))
    (vL w : ℝ → ℝ)
    (hvL_cont : ContinuousOn vL (Set.Icc (-ρ') 0)) (hw_cont : ContinuousOn w (Set.Icc (-ρ') 0))
    (hvL_cone : ∀ s ∈ Set.Icc (-ρ') 0, |vL s| ≤ C_star * (|s| + r))
    (hw_cone : ∀ s ∈ Set.Icc (-ρ') 0, |w s| ≤ C_star * (|s| + r))
    (hvL_q : ∀ s ∈ Set.Icc (-ρ') 0, |vL s| ≤ 1 / 4)
    (hw_q : ∀ s ∈ Set.Icc (-ρ') 0, |w s| ≤ 1 / 4)
    (hvL0 : vL 0 = (1 / r ^ 2) * ∫ s in (-ρ')..0, Real.exp (-2 * s ^ 2 / r ^ 2) * Φ s (vL s) L r)
    (hw0 : w 0 = (1 / r ^ 2) *
      ∫ s in (-ρ')..0, Real.exp (-2 * s ^ 2 / r ^ 2) * (-Φ (-s) (w s) L r)) :
    |(vL 0 - w 0) - 4 * (L - A) * (∫ s in (-ρ')..0, Real.exp (-2 * s ^ 2 / r ^ 2))| ≤
      (|β| / (4 * ρ') + 6 * C_M + 24 * C_M * (1 + C_star) * C_star) * r ^ 2 := by
  have hle0 : -ρ' ≤ 0 := by linarith
  have hexp_cont : ContinuousOn (fun s : ℝ ↦ Real.exp (-2 * s ^ 2 / r ^ 2)) (Set.Icc (-ρ') 0) :=
    (by fun_prop : Continuous _).continuousOn
  have hint_vL : IntervalIntegrable
      (fun s ↦ Real.exp (-2 * s ^ 2 / r ^ 2) * Φ s (vL s) L r) volume (-ρ') 0 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hle0]
    have hm : Set.MapsTo (fun s : ℝ ↦ (s, vL s)) (Set.Icc (-ρ') 0)
        (Set.Icc (-δ) δ ×ˢ Set.Icc (-(1 / 4 : ℝ)) (1 / 4)) :=
      fun s hs ↦ ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, abs_le.mp (hvL_q s hs)⟩
    exact hexp_cont.mul (hΦ_cont.comp (continuousOn_id.prodMk hvL_cont) hm)
  have hint_w : IntervalIntegrable
      (fun s ↦ Real.exp (-2 * s ^ 2 / r ^ 2) * (-Φ (-s) (w s) L r)) volume (-ρ') 0 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hle0]
    have hm : Set.MapsTo (fun s : ℝ ↦ (-s, w s)) (Set.Icc (-ρ') 0)
        (Set.Icc (-δ) δ ×ˢ Set.Icc (-(1 / 4 : ℝ)) (1 / 4)) :=
      fun s hs ↦ ⟨⟨by linarith [hs.2], by linarith [hs.1]⟩, abs_le.mp (hw_q s hs)⟩
    exact hexp_cont.mul ((hΦ_cont.comp (continuousOn_id.neg.prodMk hw_cont) hm).neg)
  have hint_sum : IntervalIntegrable
      (fun s ↦ Real.exp (-2 * s ^ 2 / r ^ 2) * (Φ s (vL s) L r + Φ (-s) (w s) L r))
      volume (-ρ') 0 :=
    (hint_vL.sub hint_w).congr fun _ _ ↦ by ring
  have hdiff0 : vL 0 - w 0 = (1 / r ^ 2) * ∫ s in (-ρ')..0,
      Real.exp (-2 * s ^ 2 / r ^ 2) * (Φ s (vL s) L r + Φ (-s) (w s) L r) := by
    rw [hvL0, hw0, ← mul_sub, ← intervalIntegral.integral_sub hint_vL hint_w]
    congr 1
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  let jet := fun s : ℝ ↦ 2 * (β * s ^ 2 + (γ₀ + 2 * L) * r ^ 2)
  have hc_jet : Continuous (fun s ↦ Real.exp (-2 * s ^ 2 / r ^ 2) * jet s) := by
    unfold jet
    fun_prop
  have hint_jet := hc_jet.intervalIntegrable (μ := volume) (-ρ') 0
  have hjet_eval : (1 / r ^ 2) * (∫ s in (-ρ')..0, Real.exp (-2 * s ^ 2 / r ^ 2) * jet s) =
      4 * (L - A) * (∫ s in (-ρ')..0, Real.exp (-2 * s ^ 2 / r ^ 2)) -
        (β / 2) * ρ' * Real.exp (-2 * ρ' ^ 2 / r ^ 2) := by
    have hdecomp : (fun s : ℝ ↦ Real.exp (-2 * s ^ 2 / r ^ 2) * jet s) =
        fun s ↦ (2 * β) * ((s ^ 2 - r ^ 2 / 4) * Real.exp (-2 * s ^ 2 / r ^ 2)) +
          (4 * (L - A) * r ^ 2) * Real.exp (-2 * s ^ 2 / r ^ 2) := by
      funext s
      unfold jet
      rw [hA]
      ring
    have hc1 : Continuous
        (fun s ↦ (2 * β) * ((s ^ 2 - r ^ 2 / 4) * Real.exp (-2 * s ^ 2 / r ^ 2))) := by fun_prop
    have hc2 : Continuous
        (fun s ↦ (4 * (L - A) * r ^ 2) * Real.exp (-2 * s ^ 2 / r ^ 2)) := by fun_prop
    rw [hdecomp, intervalIntegral.integral_add (hc1.intervalIntegrable (-ρ') 0)
      (hc2.intervalIntegrable (-ρ') 0), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_quad_sub_gaussian_eq (ne_of_gt hr_pos)]
    set J₀ := ∫ s in (-ρ')..0, Real.exp (-2 * s ^ 2 / r ^ 2)
    field_simp [ne_of_gt hr_pos]
    ring
  have herr_split :
      (vL 0 - w 0) - 4 * (L - A) * (∫ s in (-ρ')..0, Real.exp (-2 * s ^ 2 / r ^ 2)) =
        (1 / r ^ 2) * (∫ s in (-ρ')..0,
          Real.exp (-2 * s ^ 2 / r ^ 2) * ((Φ s (vL s) L r + Φ (-s) (w s) L r) - jet s)) -
          (β / 2) * ρ' * Real.exp (-2 * ρ' ^ 2 / r ^ 2) := by
    have hsub := intervalIntegral.integral_sub hint_sum hint_jet
    have hcongr : (∫ s in (-ρ')..0,
          (Real.exp (-2 * s ^ 2 / r ^ 2) * (Φ s (vL s) L r + Φ (-s) (w s) L r) -
            Real.exp (-2 * s ^ 2 / r ^ 2) * jet s)) =
        ∫ s in (-ρ')..0,
          Real.exp (-2 * s ^ 2 / r ^ 2) * ((Φ s (vL s) L r + Φ (-s) (w s) L r) - jet s) :=
      intervalIntegral.integral_congr fun _ _ ↦ by ring
    linarith [hdiff0, hjet_eval, congrArg (fun z ↦ (1 / r ^ 2) * z) (hcongr.symm.trans hsub)]
  have htail_bd :
      |((β / 2) * ρ' * Real.exp (-2 * ρ' ^ 2 / r ^ 2))| ≤ (|β| / (4 * ρ')) * r ^ 2 := by
    rw [abs_mul, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos hρ_pos, abs_of_pos (Real.exp_pos _)]
    have hexp_low : 2 * ρ' ^ 2 / r ^ 2 ≤ Real.exp (2 * ρ' ^ 2 / r ^ 2) := by
      linarith [Real.add_one_le_exp (2 * ρ' ^ 2 / r ^ 2)]
    have hexp_inv : Real.exp (-2 * ρ' ^ 2 / r ^ 2) ≤ r ^ 2 / (2 * ρ' ^ 2) := by
      have hneg : -2 * ρ' ^ 2 / r ^ 2 = -(2 * ρ' ^ 2 / r ^ 2) := by ring
      rw [hneg, Real.exp_neg]
      simpa [inv_div] using inv_anti₀ (by positivity : 0 < 2 * ρ' ^ 2 / r ^ 2) hexp_low
    calc
      (|β| / 2) * ρ' * Real.exp (-2 * ρ' ^ 2 / r ^ 2)
        ≤ (|β| / 2) * ρ' * (r ^ 2 / (2 * ρ' ^ 2)) :=
          mul_le_mul_of_nonneg_left hexp_inv (by positivity)
      _ = (|β| / (4 * ρ')) * r ^ 2 := by
        field_simp [ne_of_gt hρ_pos]
        ring
  let C_nl := 8 * C_M * (1 + C_star) * C_star
  let rem_dom := fun s : ℝ ↦ Real.exp (-2 * s ^ 2 / r ^ 2) *
    ((2 * C_M + C_nl) * |s| ^ 3 + 2 * C_M * r ^ 2 * |s| + (2 * C_M * r ^ 4 + C_nl * r ^ 3))
  have hc_rem : Continuous rem_dom := by
    unfold rem_dom
    fun_prop
  have hpw_rem : ∀ s ∈ Set.Icc (-ρ') 0,
      |Real.exp (-2 * s ^ 2 / r ^ 2) * ((Φ s (vL s) L r + Φ (-s) (w s) L r) - jet s)| ≤
        rem_dom s := by
    intro s hs
    have hsδ : s ∈ Set.Icc (-δ) δ := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hnsδ : -s ∈ Set.Icc (-δ) δ := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hj1 := hΦ_jet s hsδ
    have hj2 : |Φ (-s) 0 L r - (β * s ^ 2 + (γ₀ + 2 * L) * r ^ 2)| ≤
        C_M * (|s| ^ 3 + r ^ 2 * |s| + r ^ 4) := by
      simpa [neg_sq, abs_neg] using hΦ_jet (-s) hnsδ
    have h0_q : (0 : ℝ) ∈ Set.Icc (-(1 / 4 : ℝ)) (1 / 4) := ⟨by norm_num, by norm_num⟩
    have hr_le_one : r ≤ 1 := le_trans hr_le_ρ hρ_le_one
    have hnl1 := nonlinear_cubic_bound hCM.le hCs.le hr_pos.le hr_le_one rfl (hvL_cone s hs)
      (hΦ_lipV s hsδ (vL s) (abs_le.mp (hvL_q s hs)) 0 h0_q)
    have hnl2 := nonlinear_cubic_bound hCM.le hCs.le hr_pos.le hr_le_one (abs_neg s) (hw_cone s hs)
      (hΦ_lipV (-s) hnsδ (w s) (abs_le.mp (hw_q s hs)) 0 h0_q)
    have hfour : (Φ s (vL s) L r + Φ (-s) (w s) L r) - jet s =
        ((Φ s (vL s) L r - Φ s 0 L r) + (Φ (-s) (w s) L r - Φ (-s) 0 L r)) +
          ((Φ s 0 L r - (β * s ^ 2 + (γ₀ + 2 * L) * r ^ 2)) +
            (Φ (-s) 0 L r - (β * s ^ 2 + (γ₀ + 2 * L) * r ^ 2))) := by
      unfold jet
      ring
    have htri1 := abs_add_le
      ((Φ s (vL s) L r - Φ s 0 L r) + (Φ (-s) (w s) L r - Φ (-s) 0 L r))
      ((Φ s 0 L r - (β * s ^ 2 + (γ₀ + 2 * L) * r ^ 2)) +
        (Φ (-s) 0 L r - (β * s ^ 2 + (γ₀ + 2 * L) * r ^ 2)))
    have htri2 := abs_add_le (Φ s (vL s) L r - Φ s 0 L r) (Φ (-s) (w s) L r - Φ (-s) 0 L r)
    have htri3 := abs_add_le (Φ s 0 L r - (β * s ^ 2 + (γ₀ + 2 * L) * r ^ 2))
      (Φ (-s) 0 L r - (β * s ^ 2 + (γ₀ + 2 * L) * r ^ 2))
    have hsum_abs : |(Φ s (vL s) L r + Φ (-s) (w s) L r) - jet s| ≤
        (2 * C_M + C_nl) * |s| ^ 3 + 2 * C_M * r ^ 2 * |s| + (2 * C_M * r ^ 4 + C_nl * r ^ 3) := by
      rw [hfour]
      unfold C_nl
      linarith
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left hsum_abs (Real.exp_nonneg _)
  have hint_err_abs : IntervalIntegrable
      (fun s ↦ |Real.exp (-2 * s ^ 2 / r ^ 2) * ((Φ s (vL s) L r + Φ (-s) (w s) L r) - jet s)|)
      volume (-ρ') 0 := by
    refine (hint_sum.sub hint_jet).abs.congr fun _ _ ↦ ?_
    congr 1
    ring
  have habs_int := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
    (f := fun s ↦ Real.exp (-2 * s ^ 2 / r ^ 2) *
      ((Φ s (vL s) L r + Φ (-s) (w s) L r) - jet s)) hle0
  have hmono := intervalIntegral.integral_mono_on hle0 hint_err_abs
    (hc_rem.intervalIntegrable (μ := volume) (-ρ') 0) hpw_rem
  obtain ⟨hJ₀_low, hJ₀_high⟩ := gaussian_half_bounds hr_pos hr_le_ρ
  have hrem_int_bd :
      (1 / r ^ 2) * (∫ s in (-ρ')..0, rem_dom s) ≤ (6 * C_M + 3 * C_nl) * r ^ 2 := by
    have hsplit_dom : rem_dom = fun s ↦
        ((2 * C_M + C_nl) * (|s| ^ 3 * Real.exp (-2 * s ^ 2 / r ^ 2)) +
          (2 * C_M * r ^ 2) * (|s| * Real.exp (-2 * s ^ 2 / r ^ 2))) +
          (2 * C_M * r ^ 4 + C_nl * r ^ 3) * Real.exp (-2 * s ^ 2 / r ^ 2) := by
      funext s
      unfold rem_dom
      ring
    have hc3 : Continuous
        (fun s ↦ (2 * C_M + C_nl) * (|s| ^ 3 * Real.exp (-2 * s ^ 2 / r ^ 2))) := by fun_prop
    have hc1 : Continuous
        (fun s ↦ (2 * C_M * r ^ 2) * (|s| * Real.exp (-2 * s ^ 2 / r ^ 2))) := by fun_prop
    have hc0 : Continuous
        (fun s ↦ (2 * C_M * r ^ 4 + C_nl * r ^ 3) * Real.exp (-2 * s ^ 2 / r ^ 2)) := by fun_prop
    have hi3 := hc3.intervalIntegrable (μ := volume) (-ρ') 0
    have hi1 := hc1.intervalIntegrable (μ := volume) (-ρ') 0
    have hi0 := hc0.intervalIntegrable (μ := volume) (-ρ') 0
    rw [hsplit_dom, intervalIntegral.integral_add (hi3.add hi1) hi0,
      intervalIntegral.integral_add hi3 hi1,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, scale_rem_sum (ne_of_gt hr_pos)]
    have hb3 := integral_cube_gaussian_le hρ_pos.le hr_pos
    have hb1 : (∫ s in (-ρ')..0, |s| * Real.exp (-2 * s ^ 2 / r ^ 2)) ≤ r ^ 2 / 4 := by
      have h0 := integral_abs_mul_exp_kernel_le (ρ' := ρ') (x := 0) ⟨hle0, le_rfl⟩ hr_pos
      have h0' : (1 / r ^ 2) * ∫ s in (-ρ')..0, |s| * Real.exp (-2 * s ^ 2 / r ^ 2) ≤ 1 / 4 := by
        simpa [zero_sub, neg_mul] using h0
      have hm := mul_le_mul_of_nonneg_left h0' (sq_nonneg r)
      have hcancel : r ^ 2 * ((1 / r ^ 2) *
          ∫ s in (-ρ')..0, |s| * Real.exp (-2 * s ^ 2 / r ^ 2)) =
            ∫ s in (-ρ')..0, |s| * Real.exp (-2 * s ^ 2 / r ^ 2) := by
        set I1 := ∫ s in (-ρ')..0, |s| * Real.exp (-2 * s ^ 2 / r ^ 2)
        field_simp [ne_of_gt hr_pos]
      linarith
    have hr_le_one : r ≤ 1 := le_trans hr_le_ρ hρ_le_one
    have hCnl_nn : 0 ≤ C_nl := by positivity
    have ht3 := mul_le_mul_of_nonneg_left hb3 (show 0 ≤ 2 * C_M + C_nl by positivity)
    have ht1 := mul_le_mul_of_nonneg_left hb1 (show 0 ≤ 2 * C_M by positivity)
    have ht0 : (2 * C_M * r ^ 2 + C_nl * r) * (∫ s in (-ρ')..0, Real.exp (-2 * s ^ 2 / r ^ 2)) ≤
        (4 * C_M + 2 * C_nl) * r ^ 2 := by
      have hr2_le_r : r ^ 2 ≤ r := by nlinarith
      have hcoef : 2 * C_M * r ^ 2 + C_nl * r ≤ (2 * C_M + C_nl) * r := by nlinarith
      calc
        (2 * C_M * r ^ 2 + C_nl * r) * (∫ s in (-ρ')..0, Real.exp (-2 * s ^ 2 / r ^ 2))
          ≤ ((2 * C_M + C_nl) * r) * (2 * r) :=
            mul_le_mul hcoef hJ₀_high (le_trans (by positivity) hJ₀_low) (by positivity)
        _ = (4 * C_M + 2 * C_nl) * r ^ 2 := by ring
    have hCM_r2 : 0 ≤ C_M * r ^ 2 := mul_nonneg hCM.le (sq_nonneg r)
    have hCnl_r2 : 0 ≤ C_nl * r ^ 2 := mul_nonneg hCnl_nn (sq_nonneg r)
    have ht3' : (2 * C_M + C_nl) * (r ^ 2 / 8) = (1 / 4) * (C_M * r ^ 2) +
        (1 / 8) * (C_nl * r ^ 2) := by ring
    have ht1' : 2 * C_M * (r ^ 2 / 4) = (1 / 2) * (C_M * r ^ 2) := by ring
    linarith
  have hfirst : |(1 / r ^ 2) * ∫ s in (-ρ')..0,
      Real.exp (-2 * s ^ 2 / r ^ 2) * ((Φ s (vL s) L r + Φ (-s) (w s) L r) - jet s)| ≤
        (6 * C_M + 3 * C_nl) * r ^ 2 := by
    rw [abs_mul, abs_of_pos (show 0 < 1 / r ^ 2 by positivity)]
    exact le_trans (mul_le_mul_of_nonneg_left (le_trans habs_int hmono) (by positivity)) hrem_int_bd
  rw [herr_split]
  have htri := abs_sub
    ((1 / r ^ 2) * ∫ s in (-ρ')..0,
      Real.exp (-2 * s ^ 2 / r ^ 2) * ((Φ s (vL s) L r + Φ (-s) (w s) L r) - jet s))
    ((β / 2) * ρ' * Real.exp (-2 * ρ' ^ 2 / r ^ 2))
  unfold C_nl at hfirst
  linarith [sq_nonneg r]

/-! ### 4. Matched Canard Funnel Solutions via Melnikov Shooting -/

/-- **Matched canard funnel ODE solutions via finite-interval Melnikov shooting**: given a rescaled
canard remainder `Φ(x, v, L, r)` on `[-δ, δ] × [-1/4, 1/4]` whose `v = 0` jet is
`β * x^2 + (γ₀ + 2 * L) * r^2 + O(|x|^3 + r^2 |x| + r^4)` and whose `v`-Lipschitz constant has
weight `O(x^2 + r^2 + (|x| + r^2) max(|v₁|, |v₂|))`, there exist `ρ' ∈ (0, δ)`, `r₀ ∈ (0, ρ')`,
and `K_L > 0` such that for every `r ∈ (0, r₀)` there exist a parameter `L` with
`|L - A| ≤ K_L * r` (where `A = -β / 8 - γ₀ / 2`) and functions `v_left` on `[-ρ', 0]` and
`v_right` on `[0, ρ']` matching at `0`, bounded by `1 / 4`, and solving
`v' = (4 * x * v + Φ(x, v, L, r)) / r^2`. -/
theorem exists_matched_canard_funnel_solutions
    {δ : ℝ} (hδ : 0 < δ)
    (Φ : ℝ → ℝ → ℝ → ℝ → ℝ)
    (A β γ₀ : ℝ)
    (hA : A = -β / 8 - γ₀ / 2)
    (hΦ : ∀ M ≥ (1 : ℝ), ∃ r₁ ∈ Set.Ioo 0 δ, ∃ C_M > (0 : ℝ),
      ∀ r ∈ Set.Ioo 0 r₁,
        (∀ L ∈ Set.Icc (-M) M,
          ContinuousOn (fun p : ℝ × ℝ ↦ Φ p.1 p.2 L r)
            (Set.Icc (-δ) δ ×ˢ Set.Icc (-(1 / 4 : ℝ)) (1 / 4))) ∧
        (∀ x ∈ Set.Icc (-δ) δ, ∀ v ∈ Set.Icc (-(1 / 4 : ℝ)) (1 / 4),
          ∀ L₁ ∈ Set.Icc (-M) M, ∀ L₂ ∈ Set.Icc (-M) M,
            |Φ x v L₁ r - Φ x v L₂ r| ≤ C_M * r ^ 2 * |L₁ - L₂|) ∧
        (∀ x ∈ Set.Icc (-δ) δ, ∀ L ∈ Set.Icc (-M) M,
          |Φ x 0 L r| ≤ C_M * (x ^ 2 + r ^ 2)) ∧
        (∀ x ∈ Set.Icc (-δ) δ, ∀ v₁ ∈ Set.Icc (-(1 / 4 : ℝ)) (1 / 4),
          ∀ v₂ ∈ Set.Icc (-(1 / 4 : ℝ)) (1 / 4), ∀ L ∈ Set.Icc (-M) M,
            |Φ x v₁ L r - Φ x v₂ L r| ≤
              C_M * (x ^ 2 + r ^ 2 + (|x| + r ^ 2) * max |v₁| |v₂|) * |v₁ - v₂|) ∧
        (∀ x ∈ Set.Icc (-δ) δ, ∀ L ∈ Set.Icc (-M) M,
          |Φ x 0 L r - (β * x ^ 2 + (γ₀ + 2 * L) * r ^ 2)| ≤
            C_M * (|x| ^ 3 + r ^ 2 * |x| + r ^ 4))) :
    ∃ ρ' ∈ Set.Ioo 0 δ, ∃ r₀ ∈ Set.Ioo 0 ρ', ∃ K_L > (0 : ℝ),
      ∀ r ∈ Set.Ioo 0 r₀,
        ∃ L : ℝ, |L - A| ≤ K_L * r ∧
          ∃ v_left v_right : ℝ → ℝ,
            v_left 0 = v_right 0 ∧
            (∀ x ∈ Set.Icc (-ρ') 0, |v_left x| ≤ 1 / 4) ∧
            (∀ x ∈ Set.Icc 0 ρ', |v_right x| ≤ 1 / 4) ∧
            (∀ x ∈ Set.Icc (-ρ') 0,
              HasDerivWithinAt v_left ((4 * x * v_left x + Φ x (v_left x) L r) / r ^ 2)
                (Set.Icc (-ρ') 0) x) ∧
            (∀ x ∈ Set.Icc 0 ρ',
              HasDerivWithinAt v_right ((4 * x * v_right x + Φ x (v_right x) L r) / r ^ 2)
                (Set.Icc 0 ρ') x) := by
  let M : ℝ := |A| + 2
  obtain ⟨r₁, hr₁_mem, C_M, hCM_pos, hΦ_M⟩ := hΦ M (by linarith [abs_nonneg A])
  let δ_v : ℝ := min (1 / 4 : ℝ) (1 / (16 * (C_M + 1)))
  let C_star : ℝ := 4 * C_M + 1
  let ρ' : ℝ :=
    min (min (δ / 2) (r₁ / 2)) (min (1 / (16 * (C_M + 1))) (δ_v / (2 * C_star)))
  have hρ_pos : 0 < ρ' :=
    lt_min (lt_min (half_pos hδ) (half_pos hr₁_mem.1)) (lt_min (by positivity) (by positivity))
  have hρ_lt_δ : ρ' < δ := by
    have hle : ρ' ≤ δ / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
    linarith
  have hρ_lt_r₁ : ρ' < r₁ := by
    have hle : ρ' ≤ r₁ / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
    linarith [hr₁_mem.2]
  have hρ_le_inv16 : ρ' ≤ 1 / (16 * (C_M + 1)) :=
    le_trans (min_le_right _ _) (min_le_left _ _)
  have hρ_le_one : ρ' ≤ 1 := by
    have h16 : (1 : ℝ) / (16 * (C_M + 1)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    exact le_trans hρ_le_inv16 h16
  have hρ_cone : 2 * C_star * ρ' ≤ δ_v := by
    have hle : ρ' ≤ δ_v / (2 * C_star) := le_trans (min_le_right _ _) (min_le_right _ _)
    calc
      2 * C_star * ρ' ≤ 2 * C_star * (δ_v / (2 * C_star)) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
      _ = δ_v := mul_div_cancel₀ δ_v (ne_of_gt (by positivity))
  let C_rem : ℝ := |β| / (4 * ρ') + 6 * C_M + 24 * C_M * (1 + C_star) * C_star
  let K_L : ℝ := (C_rem + 1) / (4 * Real.exp (-2))
  have hKL_pos : 0 < K_L := by positivity
  let r₀ : ℝ := min (ρ' / 2) (1 / (K_L + 1))
  have hr₀_pos : 0 < r₀ := lt_min (half_pos hρ_pos) (by positivity)
  have hr₀_lt_ρ : r₀ < ρ' := by linarith [min_le_left (ρ' / 2) (1 / (K_L + 1))]
  refine ⟨ρ', ⟨hρ_pos, hρ_lt_δ⟩, r₀, ⟨hr₀_pos, hr₀_lt_ρ⟩, K_L, hKL_pos, ?_⟩
  intro r hr_mem
  have hr_pos : 0 < r := hr_mem.1
  have hr_lt_ρ : r < ρ' := lt_trans hr_mem.2 hr₀_lt_ρ
  obtain ⟨hΦ_cont, hΦ_lipL, hΦ_zero, hΦ_lipV, hΦ_jet⟩ :=
    hΦ_M r ⟨hr_pos, lt_trans hr_lt_ρ hρ_lt_r₁⟩
  have hM_nn : 0 ≤ M := by positivity
  obtain ⟨vL_fam, hvL_cont0, hvL_props⟩ :=
    exists_left_canard_funnel_family hM_nn hCM_pos hρ_pos (le_of_lt hρ_lt_δ) hρ_le_one
      hr_pos (le_of_lt hr_lt_ρ) hρ_cone Φ hΦ_cont hΦ_lipL hΦ_zero hΦ_lipV
  let Ψ : ℝ → ℝ → ℝ → ℝ → ℝ := fun y v L r' ↦ -Φ (-y) v L r'
  have hΨ_cont : ∀ L ∈ Set.Icc (-M) M,
      ContinuousOn (fun p : ℝ × ℝ ↦ Ψ p.1 p.2 L r)
        (Set.Icc (-δ) δ ×ˢ Set.Icc (-(1 / 4 : ℝ)) (1 / 4)) := by
    intro L hL
    have hflip : Continuous (fun p : ℝ × ℝ ↦ (-p.1, p.2)) :=
      (continuous_neg.comp continuous_fst).prodMk continuous_snd
    have hm : Set.MapsTo (fun p : ℝ × ℝ ↦ (-p.1, p.2))
        (Set.Icc (-δ) δ ×ˢ Set.Icc (-(1 / 4 : ℝ)) (1 / 4))
        (Set.Icc (-δ) δ ×ˢ Set.Icc (-(1 / 4 : ℝ)) (1 / 4)) :=
      fun p hp ↦ ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, hp.2⟩
    exact ((hΦ_cont L hL).comp hflip.continuousOn hm).neg
  have hΨ_lipL : ∀ x ∈ Set.Icc (-δ) δ, ∀ v ∈ Set.Icc (-(1 / 4 : ℝ)) (1 / 4),
      ∀ L₁ ∈ Set.Icc (-M) M, ∀ L₂ ∈ Set.Icc (-M) M,
        |Ψ x v L₁ r - Ψ x v L₂ r| ≤ C_M * r ^ 2 * |L₁ - L₂| := by
    intro x hx v hv L₁ hL₁ L₂ hL₂
    unfold Ψ
    have heq : -Φ (-x) v L₁ r - -Φ (-x) v L₂ r = -(Φ (-x) v L₁ r - Φ (-x) v L₂ r) := by ring
    rw [heq, abs_neg]
    exact hΦ_lipL (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ v hv L₁ hL₁ L₂ hL₂
  have hΨ_zero : ∀ x ∈ Set.Icc (-δ) δ, ∀ L ∈ Set.Icc (-M) M,
      |Ψ x 0 L r| ≤ C_M * (x ^ 2 + r ^ 2) := by
    intro x hx L hL
    unfold Ψ
    rw [abs_neg]
    simpa [neg_sq] using hΦ_zero (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ L hL
  have hΨ_lipV : ∀ x ∈ Set.Icc (-δ) δ, ∀ v₁ ∈ Set.Icc (-(1 / 4 : ℝ)) (1 / 4),
      ∀ v₂ ∈ Set.Icc (-(1 / 4 : ℝ)) (1 / 4), ∀ L ∈ Set.Icc (-M) M,
        |Ψ x v₁ L r - Ψ x v₂ L r| ≤
          C_M * (x ^ 2 + r ^ 2 + (|x| + r ^ 2) * max |v₁| |v₂|) * |v₁ - v₂| := by
    intro x hx v₁ hv₁ v₂ hv₂ L hL
    unfold Ψ
    have heq : -Φ (-x) v₁ L r - -Φ (-x) v₂ L r = -(Φ (-x) v₁ L r - Φ (-x) v₂ L r) := by ring
    rw [heq, abs_neg]
    simpa [neg_sq, abs_neg] using
      hΦ_lipV (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ v₁ hv₁ v₂ hv₂ L hL
  obtain ⟨w_fam, hw_cont0, hw_props⟩ :=
    exists_left_canard_funnel_family hM_nn hCM_pos hρ_pos (le_of_lt hρ_lt_δ) hρ_le_one
      hr_pos (le_of_lt hr_lt_ρ) hρ_cone Ψ hΨ_cont hΨ_lipL hΨ_zero hΨ_lipV
  let J₀ : ℝ := ∫ s in (-ρ')..0, Real.exp (-2 * s ^ 2 / r ^ 2)
  have hJ₀_low : r * Real.exp (-2) ≤ J₀ := (gaussian_half_bounds hr_pos (le_of_lt hr_lt_ρ)).1
  have hΔ_approx :
      ∀ L ∈ Set.Icc (-M) M, |(vL_fam L 0 - w_fam L 0) - 4 * (L - A) * J₀| ≤ C_rem * r ^ 2 := by
    intro L hL
    obtain ⟨hvL_cone, hvL_q, hvL_int, hvL_ode⟩ := hvL_props L hL
    obtain ⟨hw_cone, hw_q, hw_int, hw_ode⟩ := hw_props L hL
    have h0_mem : (0 : ℝ) ∈ Set.Icc (-ρ') 0 := ⟨by linarith, le_rfl⟩
    exact melnikov_jump_approx hCM_pos (by positivity) hρ_pos (le_of_lt hρ_lt_δ) hρ_le_one
      hr_pos (le_of_lt hr_lt_ρ) hA Φ (hΦ_cont L hL)
      (fun x hx v₁ hv₁ v₂ hv₂ ↦ hΦ_lipV x hx v₁ hv₁ v₂ hv₂ L hL)
      (fun x hx ↦ hΦ_jet x hx L hL) (vL_fam L) (w_fam L)
      (fun s hs ↦ (hvL_ode s hs).continuousWithinAt)
      (fun s hs ↦ (hw_ode s hs).continuousWithinAt)
      hvL_cone hw_cone hvL_q hw_q
      (by simpa [zero_sub, neg_mul] using hvL_int 0 h0_mem)
      (by simpa [Ψ, zero_sub, neg_mul] using hw_int 0 h0_mem)
  have hKL_r_le1 : K_L * r ≤ 1 := by
    have hr_le : r ≤ 1 / (K_L + 1) := le_trans (le_of_lt hr_mem.2) (min_le_right _ _)
    have hpos : 0 < K_L + 1 := by positivity
    have h1 : K_L * r ≤ K_L * (1 / (K_L + 1)) := mul_le_mul_of_nonneg_left hr_le hKL_pos.le
    have h2 : K_L * (1 / (K_L + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one hpos]
      linarith
    exact le_trans h1 h2
  let L_minus : ℝ := A - K_L * r
  let L_plus : ℝ := A + K_L * r
  have hLm_le_Lp : L_minus ≤ L_plus := by
    unfold L_minus L_plus
    linarith [mul_pos hKL_pos hr_pos]
  have hsub_M : Set.Icc L_minus L_plus ⊆ Set.Icc (-M) M := by
    intro L hL
    have habsA := le_abs_self A
    have hnegA := neg_le_abs A
    unfold M L_minus L_plus at *
    exact ⟨by linarith [hL.1], by linarith [hL.2]⟩
  let Δ : ℝ → ℝ := fun L ↦ vL_fam L 0 - w_fam L 0
  have hKL_eq : 4 * K_L * r * (r * Real.exp (-2)) = (C_rem + 1) * r ^ 2 := by
    unfold K_L
    have hexp_ne : Real.exp (-2) ≠ 0 := ne_of_gt (Real.exp_pos (-2))
    field_simp [hexp_ne]
  have hKL_J₀ : (C_rem + 1) * r ^ 2 ≤ 4 * K_L * r * J₀ := by
    calc
      (C_rem + 1) * r ^ 2 = 4 * K_L * r * (r * Real.exp (-2)) := hKL_eq.symm
      _ ≤ 4 * K_L * r * J₀ := mul_le_mul_of_nonneg_left hJ₀_low (by positivity)
  have hΔ_minus : Δ L_minus ≤ 0 := by
    have hap := (abs_le.mp (hΔ_approx L_minus (hsub_M ⟨le_rfl, hLm_le_Lp⟩))).2
    have hdiff : 4 * (L_minus - A) * J₀ = -(4 * K_L * r * J₀) := by
      unfold L_minus
      ring
    linarith [sq_pos_of_pos hr_pos]
  have hΔ_plus : 0 ≤ Δ L_plus := by
    have hap := (abs_le.mp (hΔ_approx L_plus (hsub_M ⟨hLm_le_Lp, le_rfl⟩))).1
    have hdiff : 4 * (L_plus - A) * J₀ = 4 * K_L * r * J₀ := by
      unfold L_plus
      ring
    linarith [sq_pos_of_pos hr_pos]
  obtain ⟨L, hL_Icc, hΔL⟩ :=
    intermediate_value_Icc hLm_le_Lp ((hvL_cont0.sub hw_cont0).mono hsub_M) ⟨hΔ_minus, hΔ_plus⟩
  have hL_M : L ∈ Set.Icc (-M) M := hsub_M hL_Icc
  have hL_abs : |L - A| ≤ K_L * r := by
    rw [abs_le]
    unfold L_minus L_plus at hL_Icc
    exact ⟨by linarith [hL_Icc.1], by linarith [hL_Icc.2]⟩
  obtain ⟨_, hvL_q, _, hvL_ode⟩ := hvL_props L hL_M
  obtain ⟨_, hw_q, _, hw_ode⟩ := hw_props L hL_M
  refine ⟨L, hL_abs, vL_fam L, fun x ↦ w_fam L (-x), ?_, hvL_q, ?_, hvL_ode, ?_⟩
  · simp only [neg_zero]
    linarith [show vL_fam L 0 - w_fam L 0 = 0 from hΔL]
  · intro x hx
    exact hw_q (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
  · intro x hx
    have hw_d := hw_ode (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hneg_d : HasDerivWithinAt (fun t : ℝ ↦ -t) (-1) (Set.Icc 0 ρ') x :=
      (hasDerivAt_neg x).hasDerivWithinAt
    have hmaps_neg : Set.MapsTo (fun t : ℝ ↦ -t) (Set.Icc 0 ρ') (Set.Icc (-ρ') 0) :=
      fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
    refine (hw_d.comp x hneg_d hmaps_neg).congr_deriv ?_
    unfold Ψ
    rw [neg_neg]
    ring

/-! ### 5. Concrete Standard-Axiom Witnesses -/

private lemma exists_matched_polynomial_funnel (A β c : ℝ) (hA : A = -β / 8 - 0 / 2)
    (hβ : 0 ≤ β) (hc_nn : 0 ≤ c) :
    ∃ ρ' ∈ Set.Ioo (0 : ℝ) 1, ∃ r₀ ∈ Set.Ioo 0 ρ', ∃ K_L > (0 : ℝ), ∀ r ∈ Set.Ioo 0 r₀,
      ∃ L : ℝ, |L - A| ≤ K_L * r ∧ ∃ v_left v_right : ℝ → ℝ,
        v_left 0 = v_right 0 ∧ (∀ x ∈ Set.Icc (-ρ') 0, |v_left x| ≤ 1 / 4) ∧
        (∀ x ∈ Set.Icc 0 ρ', |v_right x| ≤ 1 / 4) ∧
        (∀ x ∈ Set.Icc (-ρ') 0, HasDerivWithinAt v_left
          ((4 * x * v_left x + (β * x ^ 2 + 2 * L * r ^ 2 + c * x ^ 2 * v_left x)) / r ^ 2)
          (Set.Icc (-ρ') 0) x) ∧
        (∀ x ∈ Set.Icc 0 ρ', HasDerivWithinAt v_right
          ((4 * x * v_right x + (β * x ^ 2 + 2 * L * r ^ 2 + c * x ^ 2 * v_right x)) / r ^ 2)
          (Set.Icc 0 ρ') x) := by
  refine exists_matched_canard_funnel_solutions (δ := 1) zero_lt_one
    (fun x v L r ↦ β * x ^ 2 + 2 * L * r ^ 2 + c * x ^ 2 * v) A β 0 hA ?_
  intro M hM
  refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, 2 * M + β + c + 1, by positivity,
    fun r _hr ↦ ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro L _hL
    have hcont : Continuous (fun p : ℝ × ℝ ↦ β * p.1 ^ 2 + 2 * L * r ^ 2 + c * p.1 ^ 2 * p.2) := by
      fun_prop
    exact hcont.continuousOn
  · intro x _hx v _hv L₁ _hL₁ L₂ _hL₂
    have heq : (β * x ^ 2 + 2 * L₁ * r ^ 2 + c * x ^ 2 * v) -
        (β * x ^ 2 + 2 * L₂ * r ^ 2 + c * x ^ 2 * v) = 2 * (r ^ 2 * (L₁ - L₂)) := by ring
    rw [heq, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (sq_nonneg r)]
    have hm := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ 2 * M + β + c + 1 by linarith)
      (mul_nonneg (sq_nonneg r) (abs_nonneg (L₁ - L₂)))
    linarith [show (2 * M + β + c + 1) * (r ^ 2 * |L₁ - L₂|) =
      (2 * M + β + c + 1) * r ^ 2 * |L₁ - L₂| by ring]
  · intro x _hx L hL
    have hLabs : |L| ≤ M := abs_le.mpr hL
    have htri := abs_add_le (β * x ^ 2) (2 * L * r ^ 2)
    rw [mul_zero, add_zero]
    have ha1 : |β * x ^ 2| = β * x ^ 2 := abs_of_nonneg (by positivity)
    have ha2 : |2 * L * r ^ 2| = 2 * |L| * r ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (sq_nonneg r)]
    have hm1 := mul_le_mul_of_nonneg_right (show β ≤ 2 * M + β + c + 1 by linarith) (sq_nonneg x)
    have hm2 := mul_le_mul_of_nonneg_right (show 2 * |L| ≤ 2 * M + β + c + 1 by linarith)
      (sq_nonneg r)
    linarith
  · intro x _hx v₁ _hv₁ v₂ _hv₂ L _hL
    have heq : (β * x ^ 2 + 2 * L * r ^ 2 + c * x ^ 2 * v₁) -
        (β * x ^ 2 + 2 * L * r ^ 2 + c * x ^ 2 * v₂) = c * x ^ 2 * (v₁ - v₂) := by ring
    rw [heq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ c * x ^ 2)]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg (v₁ - v₂))
    have hm_nn : 0 ≤ (|x| + r ^ 2) * max |v₁| |v₂| := by positivity
    have hx_le := mul_le_mul_of_nonneg_right (show c ≤ 2 * M + β + c + 1 by linarith) (sq_nonneg x)
    nlinarith [sq_nonneg r, mul_nonneg (show 0 ≤ 2 * M + β + c + 1 by positivity) hm_nn]
  · intro x _hx L _hL
    have heq : (β * x ^ 2 + 2 * L * r ^ 2 + c * x ^ 2 * 0) -
        (β * x ^ 2 + (0 + 2 * L) * r ^ 2) = 0 := by ring
    rw [heq, abs_zero]
    positivity

/-- Concrete linear test-case witness (`Φ x v L r = 2 * L * r ^ 2`, `β = 0`, `γ₀ = 0`, `A = 0`)
for `Dynamics.exists_matched_canard_funnel_solutions` under standard Lean axioms. -/
theorem exists_matched_canard_funnel_linear_witness :
    ∃ ρ' ∈ Set.Ioo (0 : ℝ) 1, ∃ r₀ ∈ Set.Ioo 0 ρ', ∃ K_L > (0 : ℝ),
      ∀ r ∈ Set.Ioo 0 r₀,
        ∃ L : ℝ, |L| ≤ K_L * r ∧
          ∃ v_left v_right : ℝ → ℝ,
            v_left 0 = v_right 0 ∧
            (∀ x ∈ Set.Icc (-ρ') 0, |v_left x| ≤ 1 / 4) ∧
            (∀ x ∈ Set.Icc 0 ρ', |v_right x| ≤ 1 / 4) ∧
            (∀ x ∈ Set.Icc (-ρ') 0,
              HasDerivWithinAt v_left ((4 * x * v_left x + 2 * L * r ^ 2) / r ^ 2)
                (Set.Icc (-ρ') 0) x) ∧
            (∀ x ∈ Set.Icc 0 ρ',
              HasDerivWithinAt v_right ((4 * x * v_right x + 2 * L * r ^ 2) / r ^ 2)
                (Set.Icc 0 ρ') x) := by
  simpa [sub_zero, zero_mul, zero_add, add_zero] using
    exists_matched_polynomial_funnel 0 0 0 (by norm_num) le_rfl le_rfl

/-- Concrete nonlinear quadratic-fold witness (`Φ x v L r = 8 * x ^ 2 + 2 * L * r ^ 2 + x ^ 2 * v`,
`β = 8`, `γ₀ = 0`, `A = -1`) for `Dynamics.exists_matched_canard_funnel_solutions` under standard
Lean axioms. -/
theorem exists_matched_canard_funnel_quadratic_witness :
    ∃ ρ' ∈ Set.Ioo (0 : ℝ) 1, ∃ r₀ ∈ Set.Ioo 0 ρ', ∃ K_L > (0 : ℝ),
      ∀ r ∈ Set.Ioo 0 r₀,
        ∃ L : ℝ, |L - (-1)| ≤ K_L * r ∧
          ∃ v_left v_right : ℝ → ℝ,
            v_left 0 = v_right 0 ∧
            (∀ x ∈ Set.Icc (-ρ') 0, |v_left x| ≤ 1 / 4) ∧
            (∀ x ∈ Set.Icc 0 ρ', |v_right x| ≤ 1 / 4) ∧
            (∀ x ∈ Set.Icc (-ρ') 0,
              HasDerivWithinAt v_left
                ((4 * x * v_left x + (8 * x ^ 2 + 2 * L * r ^ 2 + x ^ 2 * v_left x)) / r ^ 2)
                (Set.Icc (-ρ') 0) x) ∧
            (∀ x ∈ Set.Icc 0 ρ',
              HasDerivWithinAt v_right
                ((4 * x * v_right x + (8 * x ^ 2 + 2 * L * r ^ 2 + x ^ 2 * v_right x)) / r ^ 2)
                (Set.Icc 0 ρ') x) := by
  simpa [one_mul] using
    exists_matched_polynomial_funnel (-1) 8 1 (by norm_num) (by norm_num) zero_le_one

end Dynamics
