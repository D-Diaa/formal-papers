/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Polytope.ContainersGTheoremCore.SurfaceTensionConvexity
public import PaperLib.Combinatorics.Tiling.Lozenge.SurfaceTension
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lozenge Ronkin Function, 1D Jensen Formula, and Exact Legendre Duality

Develops the 1D Jensen circle-average reduction, the Ronkin function `lozengeRonkin`, and exact
Legendre--Fenchel duality with `lozengeSurfaceTension` on `closedSlopeTriangle`, strictly under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace PaperLib.Combinatorics.LozengeTiling
open PaperLib _root_.Combinatorics.LozengeTiling

open Filter MeasureTheory Real Set Topology


/-! ### 1. 1D Jensen Formula, Ronkin Function, and Exact Legendre Duality -/

/-- One-dimensional Jensen circle-average identity for an affine binomial `a + e^{v + iφ}`:
for any `a ≠ 0` in `ℂ` and `v : ℝ`,
`(1 / (2π)) ∫_0^{2π} log ‖a + exp(v + iφ)‖ dφ = max v (log ‖a‖)`. -/
theorem integral_log_norm_add_exp_mul_I {a : ℂ} (ha : a ≠ 0) (v : ℝ) :
    (1 / (2 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi),
      Real.log ‖a + Complex.exp ((v : ℂ) + Complex.I * (φ : ℂ))‖ =
    max v (Real.log ‖a‖) := by
  have havg := circleAverage_log_norm_sub_const_eq_log_radius_add_posLog
    (a := -a) (c := 0) (R := Real.exp v) (Real.exp_ne_zero v)
  rw [circleAverage_def] at havg
  have hcongr :
      (∫ φ in (0 : ℝ)..(2 * Real.pi),
        Real.log ‖circleMap (0 : ℂ) (Real.exp v) φ - (-a)‖) =
      ∫ φ in (0 : ℝ)..(2 * Real.pi),
        Real.log ‖a + Complex.exp ((v : ℂ) + Complex.I * (φ : ℂ))‖ := by
    refine intervalIntegral.integral_congr fun φ _ ↦ ?_
    congr 2; rw [circleMap_zero, Complex.ofReal_exp, ← Complex.exp_add]; ring_nf
  rw [hcongr, smul_eq_mul] at havg
  rw [one_div, havg, Real.log_exp, zero_sub, norm_neg, Real.posLog_def]
  simp only [Pi.sup_apply, Pi.zero_apply, norm_neg]
  have hpos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  rw [Real.log_mul (inv_ne_zero (Real.exp_ne_zero v)) hpos.ne', Real.log_inv, Real.log_exp]
  change v + max 0 (-v + Real.log ‖a‖) = max v (Real.log ‖a‖)
  rw [add_max, add_zero]
  ring_nf

/-- The **Ronkin function** of the lozenge characteristic polynomial `P(z, w) = 1 + e^u z + e^v w`,
defined via its 1D Jensen reduction:
`R(u, v) = (1 / (2π)) ∫_0^{2π} max(v, log ‖1 + exp(u + iθ)‖) dθ`. -/
noncomputable def lozengeRonkin (u v : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
    max v (Real.log ‖(1 : ℂ) + Complex.exp ((u : ℂ) + Complex.I * (θ : ℂ))‖)

theorem lozengeRonkin_def (u v : ℝ) :
    lozengeRonkin u v = (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      max v (Real.log ‖(1 : ℂ) + Complex.exp ((u : ℂ) + Complex.I * (θ : ℂ))‖) := by
  rfl

private lemma ae_one_add_exp_ne_zero (u : ℝ) :
    ∀ᵐ θ ∂volume, θ ∈ uIoc (0 : ℝ) (2 * Real.pi) →
      (1 : ℂ) + Complex.exp ((u : ℂ) + Complex.I * (θ : ℂ)) ≠ 0 := by
  have hne : ∀ᵐ θ ∂volume, θ ≠ Real.pi := by rw [ae_iff]; simp
  filter_upwards [hne] with θ hθ hmem h0
  rw [uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hmem
  have hexp : Complex.exp ((u : ℂ) + Complex.I * (θ : ℂ)) = -1 := by linear_combination h0
  have hnorm : Real.exp u = 1 := by
    have := congrArg (fun z : ℂ ↦ ‖z‖) hexp
    simpa [Complex.norm_exp] using this
  have hu : u = 0 := Real.exp_injective (hnorm.trans Real.exp_zero.symm)
  rw [hu, Complex.ofReal_zero, zero_add] at hexp
  have h1 : Complex.exp (Complex.I * (θ : ℂ) - (Real.pi : ℂ) * Complex.I) = 1 := by
    rw [Complex.exp_sub, hexp, Complex.exp_pi_mul_I, div_self (by norm_num)]
  rcases Complex.exp_eq_one_iff.mp h1 with ⟨k, hk⟩
  have him := congrArg Complex.im hk
  have him' : θ - Real.pi = (k : ℝ) * (2 * Real.pi) := by
    simpa [Complex.mul_im, Complex.mul_re] using him
  have hpi : 0 < Real.pi := Real.pi_pos
  have hk0 : k = 0 := by
    have h1' : (0 : ℝ) < 2 * (k : ℝ) + 1 := by nlinarith [hmem.1]
    have h2' : 2 * (k : ℝ) + 1 ≤ 2 := by nlinarith [hmem.2]
    have h1z : (0 : ℤ) < 2 * k + 1 := by exact_mod_cast h1'
    have h2z : 2 * k + 1 ≤ 2 := by exact_mod_cast h2'
    omega
  subst hk0; apply hθ; simp at him'; linarith

/-- The Ronkin function `lozengeRonkin u v` equals the two-dimensional Mahler measure
`(1 / (2π)²) ∫_0^{2π} ∫_0^{2π} log ‖1 + exp(u + iθ) + exp(v + iφ)‖ dφ dθ`. -/
theorem lozengeRonkin_eq_double_integral (u v : ℝ) :
    lozengeRonkin u v = (1 / (2 * Real.pi) ^ 2) *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ φ in (0 : ℝ)..(2 * Real.pi),
        Real.log ‖(1 : ℂ) + Complex.exp ((u : ℂ) + Complex.I * (θ : ℂ)) +
          Complex.exp ((v : ℂ) + Complex.I * (φ : ℂ))‖ := by
  rw [lozengeRonkin_def]
  have hae : ∀ᵐ θ ∂volume, θ ∈ uIoc (0 : ℝ) (2 * Real.pi) →
      max v (Real.log ‖(1 : ℂ) + Complex.exp ((u : ℂ) + Complex.I * (θ : ℂ))‖) =
      (1 / (2 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi),
        Real.log ‖(1 : ℂ) + Complex.exp ((u : ℂ) + Complex.I * (θ : ℂ)) +
          Complex.exp ((v : ℂ) + Complex.I * (φ : ℂ))‖ := by
    filter_upwards [ae_one_add_exp_ne_zero u] with θ hθ hmem
    exact (integral_log_norm_add_exp_mul_I (hθ hmem) v).symm
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const_mul]; ring

private lemma norm_one_add_exp_sq (u θ : ℝ) :
    ‖(1 : ℂ) + Complex.exp ((u : ℂ) + Complex.I * (θ : ℂ))‖ ^ 2 =
      1 + Real.exp (2 * u) + 2 * Real.exp u * Real.cos θ := by
  have h1 : (1 : ℂ) + Complex.exp ((u : ℂ) + Complex.I * (θ : ℂ)) =
      ((1 + Real.exp u * Real.cos θ : ℝ) : ℂ) +
        ((Real.exp u * Real.sin θ : ℝ) : ℂ) * Complex.I := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I]
    push_cast; ring
  rw [h1, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
    mul_one, zero_add]
  have hexp2 : Real.exp (2 * u) = Real.exp u ^ 2 := by rw [two_mul, Real.exp_add, sq]
  rw [hexp2]; nlinarith [Real.cos_sq_add_sin_sq θ]

private noncomputable def ronkinIntegrand (u v θ : ℝ) : ℝ :=
  (1 / 2) * Real.log (max (Real.exp (2 * v)) (1 + Real.exp (2 * u) + 2 * Real.exp u * Real.cos θ))

private lemma continuous_ronkinIntegrand :
    Continuous (fun p : (ℝ × ℝ) × ℝ ↦ ronkinIntegrand p.1.1 p.1.2 p.2) := by
  unfold ronkinIntegrand
  refine continuous_const.mul (Continuous.log ?_ fun p ↦
    (lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _)).ne')
  fun_prop

private lemma lozengeRonkin_eq_integral_ronkinIntegrand (u v : ℝ) :
    lozengeRonkin u v =
      (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), ronkinIntegrand u v θ := by
  rw [lozengeRonkin_def]; congr 1
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_one_add_exp_ne_zero u] with θ hθ hmem
  unfold ronkinIntegrand; rw [← norm_one_add_exp_sq u θ]
  have hpos1 : 0 < Real.exp (2 * v) := Real.exp_pos _
  have hpos2 : 0 < ‖(1 : ℂ) + Complex.exp ((u : ℂ) + Complex.I * (θ : ℂ))‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (hθ hmem))
  by_cases h : Real.exp (2 * v) ≤ ‖(1 : ℂ) + Complex.exp ((u : ℂ) + Complex.I * (θ : ℂ))‖ ^ 2
  · have hv : v ≤ Real.log ‖(1 : ℂ) + Complex.exp ((u : ℂ) + Complex.I * (θ : ℂ))‖ := by
      have hlog := Real.log_le_log hpos1 h
      rw [Real.log_exp, Real.log_pow, Nat.cast_ofNat] at hlog; linarith
    rw [max_eq_right h, max_eq_right hv, Real.log_pow, Nat.cast_ofNat]; ring
  · push Not at h
    have hv : Real.log ‖(1 : ℂ) + Complex.exp ((u : ℂ) + Complex.I * (θ : ℂ))‖ ≤ v := by
      have hlog := Real.log_le_log hpos2 h.le
      rw [Real.log_exp, Real.log_pow, Nat.cast_ofNat] at hlog; linarith
    rw [max_eq_left h.le, max_eq_left hv, Real.log_exp]; ring

private lemma lozengeRonkin_eq_half_integral (u v : ℝ) :
    lozengeRonkin u v = (1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, ronkinIntegrand u v θ := by
  rw [lozengeRonkin_eq_integral_ronkinIntegrand]
  have hcont : Continuous (ronkinIntegrand u v) :=
    continuous_ronkinIntegrand.comp
      (Continuous.prodMk (continuous_const (y := (u, v))) continuous_id)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 Real.pi) (hcont.intervalIntegrable Real.pi (2 * Real.pi))]
  have hsym : (∫ θ in Real.pi..(2 * Real.pi), ronkinIntegrand u v θ) =
      ∫ θ in (0 : ℝ)..Real.pi, ronkinIntegrand u v θ := by
    have h1 := intervalIntegral.integral_comp_sub_left (ronkinIntegrand u v) (2 * Real.pi)
      (a := Real.pi) (b := 2 * Real.pi)
    have hfun : (fun θ ↦ ronkinIntegrand u v (2 * Real.pi - θ)) = ronkinIntegrand u v := by
      ext θ; unfold ronkinIntegrand; rw [Real.cos_two_pi_sub]
    rw [hfun, sub_self, show 2 * Real.pi - Real.pi = Real.pi by ring] at h1
    exact h1
  rw [hsym]; ring

/-- Global joint continuity of `lozengeRonkin` on `ℝ × ℝ`. -/
theorem continuous_lozengeRonkin : Continuous (fun p : ℝ × ℝ ↦ lozengeRonkin p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ lozengeRonkin p.1 p.2) =
      fun p : ℝ × ℝ ↦ (1 / (2 * Real.pi)) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), ronkinIntegrand p.1 p.2 θ :=
    funext fun p ↦ lozengeRonkin_eq_integral_ronkinIntegrand p.1 p.2
  rw [heq]
  exact continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      continuous_ronkinIntegrand 0 (2 * Real.pi))

private lemma lozengeRonkin_eq_max_of_ge {u v : ℝ}
    (hge : ∀ θ : ℝ, Real.exp (2 * v) ≤ 1 + Real.exp (2 * u) + 2 * Real.exp u * Real.cos θ) :
    lozengeRonkin u v = max u 0 := by
  rw [lozengeRonkin_eq_integral_ronkinIntegrand]
  have hcongr : (∫ θ in (0 : ℝ)..(2 * Real.pi), ronkinIntegrand u v θ) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Real.log ‖(1 : ℂ) + Complex.exp ((u : ℂ) + Complex.I * (θ : ℂ))‖ := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    unfold ronkinIntegrand
    rw [max_eq_right (hge θ), ← norm_one_add_exp_sq u θ, Real.log_pow, Nat.cast_ofNat]; ring
  rw [hcongr, integral_log_norm_add_exp_mul_I (a := (1 : ℂ)) one_ne_zero u, norm_one, Real.log_one]

/-- Frozen phase III: `lozengeRonkin u v = 0` whenever `e^u + e^v ≤ 1`. -/
theorem lozengeRonkin_eq_zero_of_exp_add_exp_le_one {u v : ℝ}
    (h : Real.exp u + Real.exp v ≤ 1) : lozengeRonkin u v = 0 := by
  have hu : Real.exp u < 1 := by linarith [Real.exp_pos v]
  rw [lozengeRonkin_eq_max_of_ge fun θ ↦ ?_]
  · exact max_eq_right (Real.exp_le_one_iff.mp hu.le)
  · have h2u : Real.exp (2 * u) = Real.exp u ^ 2 := by rw [two_mul, Real.exp_add, sq]
    have h2v : Real.exp (2 * v) = Real.exp v ^ 2 := by rw [two_mul, Real.exp_add, sq]
    rw [h2u, h2v]; nlinarith [Real.neg_one_le_cos θ, Real.exp_pos u, Real.exp_pos v]

/-- Frozen phase I: `lozengeRonkin u v = u` whenever `1 + e^v ≤ e^u`. -/
theorem lozengeRonkin_eq_fst_of_one_add_exp_le_exp {u v : ℝ}
    (h : 1 + Real.exp v ≤ Real.exp u) : lozengeRonkin u v = u := by
  have hu : 1 < Real.exp u := by linarith [Real.exp_pos v]
  rw [lozengeRonkin_eq_max_of_ge fun θ ↦ ?_]
  · exact max_eq_left (Real.one_le_exp_iff.mp hu.le)
  · have h2u : Real.exp (2 * u) = Real.exp u ^ 2 := by rw [two_mul, Real.exp_add, sq]
    have h2v : Real.exp (2 * v) = Real.exp v ^ 2 := by rw [two_mul, Real.exp_add, sq]
    rw [h2u, h2v]; nlinarith [Real.neg_one_le_cos θ, Real.exp_pos u, Real.exp_pos v]

/-- Frozen phase II: `lozengeRonkin u v = v` whenever `1 + e^u ≤ e^v`. -/
theorem lozengeRonkin_eq_snd_of_one_add_exp_le_exp {u v : ℝ}
    (h : 1 + Real.exp u ≤ Real.exp v) : lozengeRonkin u v = v := by
  rw [lozengeRonkin_eq_integral_ronkinIntegrand]
  have hcongr : (∫ θ in (0 : ℝ)..(2 * Real.pi), ronkinIntegrand u v θ) =
      ∫ _ in (0 : ℝ)..(2 * Real.pi), v := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have h2u : Real.exp (2 * u) = Real.exp u ^ 2 := by rw [two_mul, Real.exp_add, sq]
    have h2v : Real.exp (2 * v) = Real.exp v ^ 2 := by rw [two_mul, Real.exp_add, sq]
    have hle : 1 + Real.exp (2 * u) + 2 * Real.exp u * Real.cos θ ≤ Real.exp (2 * v) := by
      rw [h2u, h2v]; nlinarith [Real.cos_le_one θ, Real.exp_pos u, Real.exp_pos v]
    unfold ronkinIntegrand; rw [max_eq_left hle, Real.log_exp]; ring
  rw [hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp [Real.pi_ne_zero]

/-! #### Liquid Amoeba, Fixed-`u` Derivative, and Exact Legendre Duality -/

/-- Open liquid amoeba of `P(z, w) = 1 + e^u z + e^v w`:
`1 < e^u + e^v`, `e^u < 1 + e^v`, and `e^v < 1 + e^u`. -/
def liquidAmoeba : Set (ℝ × ℝ) :=
  {uv | 1 < Real.exp uv.1 + Real.exp uv.2 ∧
        Real.exp uv.1 < 1 + Real.exp uv.2 ∧
        Real.exp uv.2 < 1 + Real.exp uv.1}

@[simp, grind =]
theorem mem_liquidAmoeba {uv : ℝ × ℝ} :
    uv ∈ liquidAmoeba ↔
      1 < Real.exp uv.1 + Real.exp uv.2 ∧
      Real.exp uv.1 < 1 + Real.exp uv.2 ∧
      Real.exp uv.2 < 1 + Real.exp uv.1 :=
  Iff.rfl

private noncomputable def dualU (p : ℝ × ℝ) : ℝ :=
  Real.log (Real.sin (Real.pi * (1 - p.1)) / Real.sin (Real.pi * (p.1 + p.2)))

private noncomputable def dualV (p : ℝ × ℝ) : ℝ :=
  Real.log (Real.sin (-Real.pi * p.2) / Real.sin (Real.pi * (p.1 + p.2)))

private noncomputable def amoebaTheta (u v : ℝ) : ℝ :=
  Real.arccos ((Real.exp (2 * v) - 1 - Real.exp (2 * u)) / (2 * Real.exp u))

private noncomputable def amoebaAlpha (u v : ℝ) : ℝ :=
  Real.arccos ((1 + Real.exp (2 * v) - Real.exp (2 * u)) / (2 * Real.exp v))

private noncomputable def amoebaSlope (u v : ℝ) : ℝ × ℝ :=
  (1 - amoebaAlpha u v / Real.pi, -(Real.pi - amoebaTheta u v) / Real.pi)

private lemma amoeba_cos_bounds {u v : ℝ} (huv : (u, v) ∈ liquidAmoeba) :
    -1 < (Real.exp (2 * v) - 1 - Real.exp (2 * u)) / (2 * Real.exp u) ∧
    (Real.exp (2 * v) - 1 - Real.exp (2 * u)) / (2 * Real.exp u) < 1 ∧
    -1 < (1 + Real.exp (2 * v) - Real.exp (2 * u)) / (2 * Real.exp v) ∧
    (1 + Real.exp (2 * v) - Real.exp (2 * u)) / (2 * Real.exp v) < 1 := by
  rcases huv with ⟨h1, h2, h3⟩
  have h2u : Real.exp (2 * u) = Real.exp u ^ 2 := by rw [two_mul, Real.exp_add, sq]
  have h2v : Real.exp (2 * v) = Real.exp v ^ 2 := by rw [two_mul, Real.exp_add, sq]
  have heu : 0 < Real.exp u := Real.exp_pos u
  have hev : 0 < Real.exp v := Real.exp_pos v
  rw [h2u, h2v]
  exact ⟨by rw [lt_div_iff₀ (by positivity)]; nlinarith,
    by rw [div_lt_iff₀ (by positivity)]; nlinarith,
    by rw [lt_div_iff₀ (by positivity)]; nlinarith,
    by rw [div_lt_iff₀ (by positivity)]; nlinarith⟩

private lemma amoebaSlope_spec {u v : ℝ} (huv : (u, v) ∈ liquidAmoeba) :
    amoebaSlope u v ∈ liquidSlopeTriangle ∧
      dualU (amoebaSlope u v) = u ∧ dualV (amoebaSlope u v) = v := by
  obtain ⟨htlo, hthi, halo, hahi⟩ := amoeba_cos_bounds huv
  have heu : 0 < Real.exp u := Real.exp_pos u
  have hev : 0 < Real.exp v := Real.exp_pos v
  have h2u : Real.exp (2 * u) = Real.exp u ^ 2 := by rw [two_mul, Real.exp_add, sq]
  have h2v : Real.exp (2 * v) = Real.exp v ^ 2 := by rw [two_mul, Real.exp_add, sq]
  set α := amoebaAlpha u v
  set θ := amoebaTheta u v
  set β := Real.pi - θ
  have hα_pos : 0 < α := Real.arccos_pos.mpr hahi
  have hα_lt : α < Real.pi := Real.arccos_lt_pi.mpr halo
  have hθ_pos : 0 < θ := Real.arccos_pos.mpr hthi
  have hθ_lt : θ < Real.pi := Real.arccos_lt_pi.mpr htlo
  have hβ_pos : 0 < β := by linarith
  have hβ_lt : β < Real.pi := by linarith
  have hcosα : Real.cos α = (1 + Real.exp (2 * v) - Real.exp (2 * u)) / (2 * Real.exp v) :=
    Real.cos_arccos halo.le hahi.le
  have hcosθ : Real.cos θ = (Real.exp (2 * v) - 1 - Real.exp (2 * u)) / (2 * Real.exp u) :=
    Real.cos_arccos htlo.le hthi.le
  have hcosβ : Real.cos β = (1 + Real.exp (2 * u) - Real.exp (2 * v)) / (2 * Real.exp u) := by
    rw [show β = Real.pi - θ from rfl, Real.cos_pi_sub, hcosθ]; ring
  have hsinα : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα_pos hα_lt
  have hsinβ : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ_pos hβ_lt
  have hsines_sq : (Real.sin α / Real.exp u) ^ 2 = (Real.sin β / Real.exp v) ^ 2 := by
    rw [div_pow, div_pow, Real.sin_sq, Real.sin_sq, hcosα, hcosβ, h2u, h2v]
    field_simp [heu.ne', hev.ne']; ring
  have hsines : Real.sin α / Real.exp u = Real.sin β / Real.exp v := by
    nlinarith [div_pos hsinα heu, div_pos hsinβ hev]
  have hsin_sum : Real.sin (α + β) = Real.sin α / Real.exp u := by
    rw [Real.sin_add, hcosα, hcosβ,
      show Real.sin β = (Real.exp v / Real.exp u) * Real.sin α by
        field_simp [heu.ne', hev.ne'] at hsines ⊢; linarith, h2u, h2v]
    field_simp [heu.ne', hev.ne']; ring
  have hαβ_lt : α + β < Real.pi := by
    by_contra hge; push Not at hge
    have hnonpos : Real.sin (α + β) ≤ 0 := by
      rw [show α + β = (α + β - Real.pi) + Real.pi by ring, Real.sin_add_pi]
      have hs := Real.sin_nonneg_of_nonneg_of_le_pi (x := α + β - Real.pi)
        (by linarith) (by linarith)
      linarith
    linarith [div_pos hsinα heu]
  have hpi : 0 < Real.pi := Real.pi_pos
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_liquidSlopeTriangle]; dsimp [amoebaSlope]
    refine ⟨by rw [sub_pos, div_lt_one hpi]; exact hα_lt,
      by rw [sub_lt_self_iff]; exact div_pos hα_pos hpi,
      by rw [neg_div, neg_lt_neg_iff, div_lt_one hpi]; exact hβ_lt,
      by rw [neg_div, neg_lt_zero]; exact div_pos hβ_pos hpi, ?_⟩
    rw [show 1 - α / Real.pi + -β / Real.pi = (Real.pi - (α + β)) / Real.pi by
      field_simp [hpi.ne']; ring]
    exact div_pos (by linarith) hpi
  · dsimp only [dualU, amoebaSlope]
    rw [show Real.pi * (1 - (1 - α / Real.pi)) = α by field_simp [hpi.ne']; ring,
      show Real.pi * (1 - α / Real.pi + -(Real.pi - θ) / Real.pi) = Real.pi - (α + β) by
        dsimp [β]; field_simp [hpi.ne']; ring,
      Real.sin_pi_sub, hsin_sum, div_div_eq_mul_div, mul_div_cancel_left₀ _ hsinα.ne', Real.log_exp]
  · dsimp only [dualV, amoebaSlope]
    rw [show -Real.pi * (-(Real.pi - θ) / Real.pi) = β by dsimp [β]; field_simp [hpi.ne'],
      show Real.pi * (1 - α / Real.pi + -(Real.pi - θ) / Real.pi) = Real.pi - (α + β) by
        dsimp [β]; field_simp [hpi.ne']; ring,
      Real.sin_pi_sub (α + β), hsin_sum, hsines, div_div_eq_mul_div,
      mul_div_cancel_left₀ _ hsinβ.ne', Real.log_exp]

private lemma hasDerivAt_lozengeRonkin_snd {u v : ℝ} (huv : (u, v) ∈ liquidAmoeba) :
    HasDerivAt (fun w ↦ lozengeRonkin u w) ((Real.pi - amoebaTheta u v) / Real.pi) v := by
  obtain ⟨htlo, hthi, _, _⟩ := amoeba_cos_bounds huv
  have hθ_pos : 0 < amoebaTheta u v := Real.arccos_pos.mpr hthi
  have hθ_lt : amoebaTheta u v < Real.pi := Real.arccos_lt_pi.mpr htlo
  have hcos_id : ∀ w : ℝ, (u, w) ∈ liquidAmoeba →
      1 + Real.exp (2 * u) + 2 * Real.exp u * Real.cos (amoebaTheta u w) = Real.exp (2 * w) := by
    intro w hw
    obtain ⟨h1, h2, _, _⟩ := amoeba_cos_bounds hw
    unfold amoebaTheta; rw [Real.cos_arccos h1.le h2.le]
    field_simp [(Real.exp_pos u).ne']; ring
  have hopen : IsOpen {w : ℝ | (u, w) ∈ liquidAmoeba} := by
    have h1 : IsOpen {w : ℝ | 1 < Real.exp u + Real.exp w} :=
      isOpen_lt continuous_const (continuous_const.add Real.continuous_exp)
    have h2 : IsOpen {w : ℝ | Real.exp u < 1 + Real.exp w} :=
      isOpen_lt continuous_const (continuous_const.add Real.continuous_exp)
    have h3 : IsOpen {w : ℝ | Real.exp w < 1 + Real.exp u} :=
      isOpen_lt Real.continuous_exp continuous_const
    exact h1.inter (h2.inter h3)
  have hnhd : {w : ℝ | (u, w) ∈ liquidAmoeba} ∈ 𝓝 v := hopen.mem_nhds huv
  let g : ℝ → ℝ := fun θ ↦ (1 / 2) * Real.log (1 + Real.exp (2 * u) + 2 * Real.exp u * Real.cos θ)
  have hsplit : (fun w ↦ lozengeRonkin u w) =ᶠ[𝓝 v]
      fun w ↦ (1 / Real.pi) * ((∫ θ in (0 : ℝ)..(amoebaTheta u w), g θ) +
        (Real.pi - amoebaTheta u w) * w) := by
    filter_upwards [hnhd] with w hw
    rw [lozengeRonkin_eq_half_integral]; congr 1
    obtain ⟨h1, h2, _, _⟩ := amoeba_cos_bounds hw
    have hθw_pos : 0 < amoebaTheta u w := Real.arccos_pos.mpr h2
    have hθw_lt : amoebaTheta u w < Real.pi := Real.arccos_lt_pi.mpr h1
    have hcont : Continuous (ronkinIntegrand u w) :=
      continuous_ronkinIntegrand.comp
        (Continuous.prodMk (continuous_const (y := (u, w))) continuous_id)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 (amoebaTheta u w))
      (hcont.intervalIntegrable (amoebaTheta u w) Real.pi)]
    have hleft : (∫ θ in (0 : ℝ)..(amoebaTheta u w), ronkinIntegrand u w θ) =
        ∫ θ in (0 : ℝ)..(amoebaTheta u w), g θ := by
      refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
      rw [uIcc_of_le hθw_pos.le] at hθ
      have hcos := Real.strictAntiOn_cos.antitoneOn ⟨hθ.1, hθ.2.trans hθw_lt.le⟩
        ⟨hθw_pos.le, hθw_lt.le⟩ hθ.2
      unfold ronkinIntegrand
      rw [max_eq_right (by rw [← hcos_id w hw]; nlinarith [Real.exp_pos u])]
    have hright : (∫ θ in (amoebaTheta u w)..Real.pi, ronkinIntegrand u w θ) =
        (Real.pi - amoebaTheta u w) * w := by
      have hc : (∫ θ in (amoebaTheta u w)..Real.pi, ronkinIntegrand u w θ) =
          ∫ _ in (amoebaTheta u w)..Real.pi, w := by
        refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
        rw [uIcc_of_le hθw_lt.le] at hθ
        have hcos := Real.strictAntiOn_cos.antitoneOn ⟨hθw_pos.le, hθw_lt.le⟩
          ⟨hθw_pos.le.trans hθ.1, hθ.2⟩ hθ.1
        unfold ronkinIntegrand
        rw [max_eq_left (by rw [← hcos_id w hw]; nlinarith [Real.exp_pos u]), Real.log_exp]; ring
      rw [hc, intervalIntegral.integral_const, smul_eq_mul]
    rw [hleft, hright]
  have hθ_diff : DifferentiableAt ℝ (amoebaTheta u) v := by
    have harg : DifferentiableAt ℝ
        (fun w ↦ (Real.exp (2 * w) - 1 - Real.exp (2 * u)) / (2 * Real.exp u)) v := by fun_prop
    exact (Real.hasDerivAt_arccos htlo.ne' hthi.ne).comp v harg.hasDerivAt |>.differentiableAt
  set θ' := deriv (amoebaTheta u) v
  have hθ_d : HasDerivAt (amoebaTheta u) θ' v := hθ_diff.hasDerivAt
  have hpos_open : ∀ θ ∈ Icc (0 : ℝ) (amoebaTheta u v),
      0 < 1 + Real.exp (2 * u) + 2 * Real.exp u * Real.cos θ := by
    intro θ hθ
    have hcos := Real.strictAntiOn_cos.antitoneOn ⟨hθ.1, hθ.2.trans hθ_lt.le⟩
      ⟨hθ_pos.le, hθ_lt.le⟩ hθ.2
    have hge : Real.exp (2 * v) ≤ 1 + Real.exp (2 * u) + 2 * Real.exp u * Real.cos θ := by
      rw [← hcos_id v huv]; nlinarith [Real.exp_pos u]
    linarith [Real.exp_pos (2 * v)]
  have hg_cont : ContinuousAt g (amoebaTheta u v) :=
    continuousAt_const.mul ((Continuous.continuousAt (by fun_prop)).log
      (hpos_open _ (right_mem_Icc.mpr hθ_pos.le)).ne')
  have hg_int : IntervalIntegrable g volume 0 (amoebaTheta u v) := by
    refine (ContinuousOn.mul continuousOn_const
      (ContinuousOn.log (by fun_prop) fun θ hθ ↦ ?_)).intervalIntegrable
    rw [uIcc_of_le hθ_pos.le] at hθ; exact (hpos_open θ hθ).ne'
  have hprim : HasDerivAt (fun x ↦ ∫ θ in (0 : ℝ)..x, g θ) (g (amoebaTheta u v))
      (amoebaTheta u v) := by
    have hmeas : StronglyMeasurableAtFilter g (𝓝 (amoebaTheta u v)) volume :=
      (show Measurable g by dsimp [g]; fun_prop).stronglyMeasurable.stronglyMeasurableAtFilter
    exact intervalIntegral.integral_hasDerivAt_right hg_int hmeas hg_cont
  have hcomb := ((hprim.comp v hθ_d).add ((hθ_d.const_sub Real.pi).mul (hasDerivAt_id v))).const_mul
    (1 / Real.pi)
  refine (hcomb.congr_of_eventuallyEq hsplit).congr_deriv ?_
  have hgv : g (amoebaTheta u v) = v := by
    dsimp only [g]; rw [hcos_id v huv, Real.log_exp]; ring
  rw [hgv, id_eq]; field_simp [Real.pi_ne_zero]; ring

private lemma hasDerivAt_surfaceTension_comp {c : ℝ → ℝ × ℝ} {c1' c2' r : ℝ}
    (hc1 : HasDerivAt (fun t ↦ (c t).1) c1' r) (hc2 : HasDerivAt (fun t ↦ (c t).2) c2' r)
    (hr : c r ∈ liquidSlopeTriangle) :
    HasDerivAt (fun t ↦ lozengeSurfaceTension (c t))
      (c1' * dualU (c r) + c2' * dualV (c r)) r := by
  rcases hr with ⟨hs0, hs1, ht1, ht0, hst⟩
  have hpi : 0 < Real.pi := Real.pi_pos
  have ha1 : Real.pi * (1 - (c r).1) ∈ Ioo 0 Real.pi := ⟨by nlinarith, by nlinarith⟩
  have ha2 : -Real.pi * (c r).2 ∈ Ioo 0 Real.pi := ⟨by nlinarith, by nlinarith⟩
  have ha3 : Real.pi * ((c r).1 + (c r).2) ∈ Ioo 0 Real.pi := ⟨by nlinarith, by nlinarith⟩
  have hd1 := (HyperbolicSurface.hasDerivAt_lobachevsky ha1).comp r
    ((hc1.const_sub 1).const_mul Real.pi)
  have hd2 := (HyperbolicSurface.hasDerivAt_lobachevsky ha2).comp r (hc2.const_mul (-Real.pi))
  have hd3 := (HyperbolicSurface.hasDerivAt_lobachevsky ha3).comp r
    ((hc1.add hc2).const_mul Real.pi)
  have hsum := ((hd1.add hd2).add hd3).const_mul (Real.pi)⁻¹
  have hev : (fun t ↦ lozengeSurfaceTension (c t)) =ᶠ[𝓝 r]
      fun t ↦ (Real.pi)⁻¹ *
        (HyperbolicSurface.lobachevsky (Real.pi * (1 - (c t).1)) +
          HyperbolicSurface.lobachevsky (-Real.pi * (c t).2) +
          HyperbolicSurface.lobachevsky (Real.pi * ((c t).1 + (c t).2))) := by
    have hc_cont : ContinuousAt c r := hc1.continuousAt.prodMk hc2.continuousAt
    have hnhd : {t | c t ∈ liquidSlopeTriangle} ∈ 𝓝 r :=
      hc_cont.preimage_mem_nhds (isOpen_liquidSlopeTriangle.mem_nhds ⟨hs0, hs1, ht1, ht0, hst⟩)
    filter_upwards [hnhd] with t ht
    exact lozengeSurfaceTension_of_mem (liquidSlopeTriangle_subset_closedSlopeTriangle ht)
  refine (hsum.congr_of_eventuallyEq hev).congr_deriv ?_
  have hs1' := Real.sin_pos_of_pos_of_lt_pi ha1.1 ha1.2
  have hs2' := Real.sin_pos_of_pos_of_lt_pi ha2.1 ha2.2
  have hs3' := Real.sin_pos_of_pos_of_lt_pi ha3.1 ha3.2
  dsimp only [dualU, dualV]
  rw [Real.log_mul two_ne_zero hs1'.ne', Real.log_mul two_ne_zero hs2'.ne',
    Real.log_mul two_ne_zero hs3'.ne', Real.log_div hs1'.ne' hs3'.ne',
    Real.log_div hs2'.ne' hs3'.ne']
  field_simp [hpi.ne']; ring

private lemma lozengeRonkin_eq_surfaceTension_of_mem_liquidAmoeba {u v : ℝ}
    (huv : (u, v) ∈ liquidAmoeba) :
    let q := amoebaSlope u v
    lozengeRonkin u v = lozengeSurfaceTension q + (1 - q.1) * u + (-q.2) * v := by
  intro q
  let H : ℝ → ℝ := fun w ↦
    lozengeRonkin u w -
      (lozengeSurfaceTension (amoebaSlope u w) +
        (1 - (amoebaSlope u w).1) * u + (-(amoebaSlope u w).2) * w)
  set v₁ := Real.log (1 + Real.exp u)
  have hv_lt : v < v₁ := by
    dsimp [v₁]; rw [← Real.exp_lt_exp, Real.exp_log (by positivity)]; exact huv.2.2
  have hmem_Ico : ∀ w ∈ Ico v v₁, (u, w) ∈ liquidAmoeba := by
    intro w hw
    have hw_hi : Real.exp w < 1 + Real.exp u := by
      have := Real.exp_lt_exp.mpr hw.2; rwa [Real.exp_log (by positivity)] at this
    have hw_lo : Real.exp v ≤ Real.exp w := Real.exp_le_exp.mpr hw.1
    exact ⟨by linarith [huv.1], by linarith [huv.2.1], hw_hi⟩
  have hH_deriv : ∀ w ∈ Ico v v₁, HasDerivAt H 0 w := by
    intro w hw
    have hmw := hmem_Ico w hw
    obtain ⟨hqw, hdu, hdv⟩ := amoebaSlope_spec hmw
    obtain ⟨htlo, hthi, halo, hahi⟩ := amoeba_cos_bounds hmw
    have hθ_d : DifferentiableAt ℝ (amoebaTheta u) w :=
      ((Real.hasDerivAt_arccos htlo.ne' hthi.ne).comp w
        (show DifferentiableAt ℝ (fun z ↦ (Real.exp (2 * z) - 1 - Real.exp (2 * u)) /
          (2 * Real.exp u)) w by fun_prop).hasDerivAt).differentiableAt
    have hα_d : DifferentiableAt ℝ (amoebaAlpha u) w :=
      ((Real.hasDerivAt_arccos halo.ne' hahi.ne).comp w
        (show DifferentiableAt ℝ (fun z ↦ (1 + Real.exp (2 * z) - Real.exp (2 * u)) /
          (2 * Real.exp z)) w by
          refine DifferentiableAt.div (by fun_prop) (by fun_prop) (by positivity)).hasDerivAt
      ).differentiableAt
    have hc1_d : DifferentiableAt ℝ (fun z ↦ (amoebaSlope u z).1) w := by
      change DifferentiableAt ℝ (fun z ↦ 1 - amoebaAlpha u z / Real.pi) w
      exact (hα_d.div_const Real.pi).const_sub 1
    have hc2_d : DifferentiableAt ℝ (fun z ↦ (amoebaSlope u z).2) w := by
      change DifferentiableAt ℝ (fun z ↦ -(Real.pi - amoebaTheta u z) / Real.pi) w
      exact ((hθ_d.const_sub Real.pi).neg).div_const Real.pi
    have hR := hasDerivAt_lozengeRonkin_snd hmw
    have hσ := hasDerivAt_surfaceTension_comp hc1_d.hasDerivAt hc2_d.hasDerivAt hqw
    have hlin1 := (hc1_d.hasDerivAt.const_sub 1).mul_const u
    have hlin2 := hc2_d.hasDerivAt.neg.mul (hasDerivAt_id w)
    refine (hR.sub ((hσ.add hlin1).add hlin2)).congr_deriv ?_
    rw [hdu, hdv]
    simp only [Pi.neg_apply, id_eq]
    dsimp only [amoebaSlope]; ring
  have hH_const : ∀ w ∈ Ico v v₁, H w = H v := by
    intro w hw
    rcases hw.1.eq_or_lt with rfl | hlt
    · rfl
    · have hcont : ContinuousOn H (Icc v w) := fun z hz ↦
        (hH_deriv z ⟨hz.1, lt_of_le_of_lt hz.2 hw.2⟩).continuousAt.continuousWithinAt
      have hdiff : ∀ z ∈ Ioo v w, HasDerivAt H 0 z := fun z hz ↦
        hH_deriv z ⟨hz.1.le, lt_trans hz.2 hw.2⟩
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope H (fun _ ↦ 0) hlt hcont hdiff
      have h0 : H w - H v = 0 := by
        have := mul_eq_zero_of_left hslope.symm (w - v)
        rwa [div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')] at this
      linarith
  -- Let `w → v₁⁻`: `amoebaTheta u w → 0`, `amoebaAlpha u w → 0`, `H w → 0`
  have hlim_θ : Tendsto (amoebaTheta u) (𝓝[<] v₁) (𝓝 0) := by
    have harg : Tendsto (fun w ↦ (Real.exp (2 * w) - 1 - Real.exp (2 * u)) / (2 * Real.exp u))
        (𝓝[<] v₁) (𝓝 1) := by
      have hc : Continuous (fun w ↦ (Real.exp (2 * w) - 1 - Real.exp (2 * u)) / (2 * Real.exp u)) :=
        by fun_prop
      have hval : (Real.exp (2 * v₁) - 1 - Real.exp (2 * u)) / (2 * Real.exp u) = 1 := by
        have h2v : Real.exp (2 * v₁) = (1 + Real.exp u) ^ 2 := by
          rw [two_mul, Real.exp_add, sq, Real.exp_log (by positivity)]
        have h2u : Real.exp (2 * u) = Real.exp u ^ 2 := by rw [two_mul, Real.exp_add, sq]
        rw [h2v, h2u]; field_simp [(Real.exp_pos u).ne']; ring
      have ht := (hc.continuousAt (x := v₁)).tendsto.mono_left (nhdsWithin_le_nhds (s := Iio v₁))
      rwa [hval] at ht
    have ht := (Real.continuous_arccos.continuousAt (x := (1 : ℝ))).tendsto.comp harg
    rw [Real.arccos_one] at ht
    exact ht
  have hlim_α : Tendsto (amoebaAlpha u) (𝓝[<] v₁) (𝓝 0) := by
    have harg : Tendsto (fun w ↦ (1 + Real.exp (2 * w) - Real.exp (2 * u)) / (2 * Real.exp w))
        (𝓝[<] v₁) (𝓝 1) := by
      have hc : Continuous (fun w ↦ (1 + Real.exp (2 * w) - Real.exp (2 * u)) / (2 * Real.exp w)) :=
        Continuous.div (by fun_prop) (by fun_prop) (fun w ↦ by positivity)
      have hval : (1 + Real.exp (2 * v₁) - Real.exp (2 * u)) / (2 * Real.exp v₁) = 1 := by
        have hv1 : Real.exp v₁ = 1 + Real.exp u := Real.exp_log (by positivity)
        have h2v : Real.exp (2 * v₁) = (1 + Real.exp u) ^ 2 := by
          rw [two_mul, Real.exp_add, sq, hv1]
        have h2u : Real.exp (2 * u) = Real.exp u ^ 2 := by rw [two_mul, Real.exp_add, sq]
        rw [h2v, h2u, hv1]; field_simp [(by positivity : 1 + Real.exp u ≠ 0)]; ring
      have ht := (hc.continuousAt (x := v₁)).tendsto.mono_left (nhdsWithin_le_nhds (s := Iio v₁))
      rwa [hval] at ht
    have ht := (Real.continuous_arccos.continuousAt (x := (1 : ℝ))).tendsto.comp harg
    rw [Real.arccos_one] at ht
    exact ht
  have hlim_q : Tendsto (amoebaSlope u) (𝓝[<] v₁) (𝓝 ((1 : ℝ), (-1 : ℝ))) := by
    have h1 : Tendsto (fun w ↦ 1 - amoebaAlpha u w / Real.pi) (𝓝[<] v₁) (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (hlim_α.div_const Real.pi)
    have h2 : Tendsto (fun w ↦ -(Real.pi - amoebaTheta u w) / Real.pi) (𝓝[<] v₁) (𝓝 (-1)) := by
      have := (((tendsto_const_nhds (x := Real.pi)).sub hlim_θ).neg).div_const Real.pi
      simpa [Real.pi_ne_zero] using this
    exact h1.prodMk_nhds h2
  have hlim_R : Tendsto (fun w ↦ lozengeRonkin u w) (𝓝[<] v₁) (𝓝 v₁) := by
    have hv1_val : lozengeRonkin u v₁ = v₁ :=
      lozengeRonkin_eq_snd_of_one_add_exp_le_exp (by rw [Real.exp_log (by positivity)])
    have hc : Continuous (fun w ↦ lozengeRonkin u w) :=
      continuous_lozengeRonkin.comp (Continuous.prodMk (continuous_const (y := u)) continuous_id)
    have ht := (hc.continuousAt (x := v₁)).tendsto.mono_left (nhdsWithin_le_nhds (s := Iio v₁))
    rwa [hv1_val] at ht
  have hlim_σ : Tendsto (fun w ↦ lozengeSurfaceTension (amoebaSlope u w)) (𝓝[<] v₁) (𝓝 0) := by
    have h0 : lozengeSurfaceTension (1, -1) = 0 :=
      lozengeSurfaceTension_eq_zero_of_notMem_liquidSlopeTriangle
        (by simp [mem_liquidSlopeTriangle])
    have ht :=
      (continuous_lozengeSurfaceTension.continuousAt (x := ((1 : ℝ), (-1 : ℝ)))).tendsto.comp hlim_q
    rw [h0] at ht
    exact ht
  have hlim_H : Tendsto H (𝓝[<] v₁) (𝓝 0) := by
    have h1 : Tendsto (fun w ↦ (1 - (amoebaSlope u w).1) * u) (𝓝[<] v₁) (𝓝 0) := by
      have := ((tendsto_const_nhds (x := (1 : ℝ))).sub
        (continuous_fst.continuousAt.tendsto.comp hlim_q)).mul_const u
      simpa using this
    have h2 : Tendsto (fun w ↦ -(amoebaSlope u w).2 * w) (𝓝[<] v₁) (𝓝 v₁) := by
      have hid : Tendsto (fun w : ℝ ↦ w) (𝓝[<] v₁) (𝓝 v₁) := tendsto_id.mono_left nhdsWithin_le_nhds
      have := (continuous_snd.continuousAt.tendsto.comp hlim_q).neg.mul hid
      simpa using this
    have := hlim_R.sub ((hlim_σ.add h1).add h2)
    simpa [H] using this
  have hH_ev : ∀ᶠ w in 𝓝[<] v₁, H w = H v := by
    filter_upwards [Ioo_mem_nhdsLT hv_lt] with w hw
    exact hH_const w ⟨hw.1.le, hw.2⟩
  have hHv0 : H v = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr' (hH_ev.mono fun _ h ↦ h.symm)) hlim_H
  dsimp only [H, q] at hHv0; linarith

/-- **Exact Legendre duality** between the Ronkin function `lozengeRonkin` and the lozenge
surface tension `lozengeSurfaceTension` on `liquidSlopeTriangle`:
for `p = (s, t) ∈ liquidSlopeTriangle`, with
`u = log (sin (π (1 - s)) / sin (π (s + t)))` and `v = log (sin (-π t) / sin (π (s + t)))`,
`lozengeRonkin u v = lozengeSurfaceTension p + (1 - s) * u + (-t) * v`. -/
theorem lozengeRonkin_eq_surfaceTension_add_linear {p : ℝ × ℝ} (hp : p ∈ liquidSlopeTriangle) :
    let u := Real.log (Real.sin (Real.pi * (1 - p.1)) / Real.sin (Real.pi * (p.1 + p.2)))
    let v := Real.log (Real.sin (-Real.pi * p.2) / Real.sin (Real.pi * (p.1 + p.2)))
    lozengeRonkin u v = lozengeSurfaceTension p + (1 - p.1) * u + (-p.2) * v := by
  rcases hp with ⟨hs0, hs1, ht1, ht0, hst⟩
  have hpi : 0 < Real.pi := Real.pi_pos
  set α := Real.pi * (1 - p.1); set β := -Real.pi * p.2; set γ := Real.pi * (p.1 + p.2)
  have hα : α ∈ Ioo 0 Real.pi := ⟨by nlinarith, by nlinarith⟩
  have hβ : β ∈ Ioo 0 Real.pi := ⟨by nlinarith, by nlinarith⟩
  have hγ : γ ∈ Ioo 0 Real.pi := ⟨by nlinarith, by nlinarith⟩
  have hsum : α + β + γ = Real.pi := by dsimp [α, β, γ]; ring
  have hsα := Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2
  have hsβ := Real.sin_pos_of_pos_of_lt_pi hβ.1 hβ.2
  have hsγ := Real.sin_pos_of_pos_of_lt_pi hγ.1 hγ.2
  have heu : Real.exp (dualU p) = Real.sin α / Real.sin γ := Real.exp_log (div_pos hsα hsγ)
  have hev : Real.exp (dualV p) = Real.sin β / Real.sin γ := Real.exp_log (div_pos hsβ hsγ)
  have hsin_tri : ∀ a b c : ℝ, a ∈ Ioo 0 Real.pi → b ∈ Ioo 0 Real.pi → c ∈ Ioo 0 Real.pi →
      a + b + c = Real.pi → Real.sin c < Real.sin a + Real.sin b := by
    intro a b c ha hb hc habc
    have hca : Real.sin c = Real.sin a * Real.cos b + Real.cos a * Real.sin b := by
      rw [show c = Real.pi - (a + b) by linarith, Real.sin_pi_sub, Real.sin_add]
    have hca1 : Real.cos a < 1 := by
      have := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨ha.1.le, ha.2.le⟩ ha.1
      simpa [Real.cos_zero] using this
    have hcb1 : Real.cos b < 1 := by
      have := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hb.1.le, hb.2.le⟩ hb.1
      simpa [Real.cos_zero] using this
    nlinarith [Real.sin_pos_of_pos_of_lt_pi ha.1 ha.2, Real.sin_pos_of_pos_of_lt_pi hb.1 hb.2]
  have ham : (dualU p, dualV p) ∈ liquidAmoeba := by
    rw [mem_liquidAmoeba, heu, hev]
    refine ⟨?_, ?_, ?_⟩
    · rw [← add_div, one_lt_div hsγ]; exact hsin_tri α β γ hα hβ hγ hsum
    · rw [div_lt_iff₀ hsγ, add_mul, one_mul, div_mul_cancel₀ _ hsγ.ne']
      exact hsin_tri γ β α hγ hβ hα (by linarith)
    · rw [div_lt_iff₀ hsγ, add_mul, one_mul, div_mul_cancel₀ _ hsγ.ne']
      exact hsin_tri γ α β hγ hα hβ (by linarith)
  have hlaw : ∀ a b c : ℝ, a + b + c = Real.pi →
      Real.sin c ^ 2 + Real.sin a ^ 2 - Real.sin b ^ 2 =
        2 * Real.sin c * Real.sin a * Real.cos b := by
    intro a b c habc
    have h1 := Real.sin_sq_add_cos_sq a
    have h3 := Real.sin_sq_add_cos_sq c
    have hsb : Real.sin b = Real.sin a * Real.cos c + Real.cos a * Real.sin c := by
      rw [show b = Real.pi - (a + c) by linarith, Real.sin_pi_sub, Real.sin_add]
    have hcb : Real.cos b = Real.sin a * Real.sin c - Real.cos a * Real.cos c := by
      rw [show b = Real.pi - (a + c) by linarith, Real.cos_pi_sub, Real.cos_add]; ring
    rw [hsb, hcb]
    linear_combination -(Real.sin c ^ 2) * h1 - (Real.sin a ^ 2) * h3
  have h2u : Real.exp (2 * dualU p) = Real.exp (dualU p) ^ 2 := by rw [two_mul, Real.exp_add, sq]
  have h2v : Real.exp (2 * dualV p) = Real.exp (dualV p) ^ 2 := by rw [two_mul, Real.exp_add, sq]
  have hθ_eq : amoebaTheta (dualU p) (dualV p) = Real.pi - β := by
    unfold amoebaTheta
    have harg : (Real.exp (2 * dualV p) - 1 - Real.exp (2 * dualU p)) / (2 * Real.exp (dualU p)) =
        Real.cos (Real.pi - β) := by
      rw [h2u, h2v, heu, hev, Real.cos_pi_sub]
      field_simp [hsα.ne', hsγ.ne']
      linarith [hlaw α β γ hsum]
    rw [harg, Real.arccos_cos (by linarith [hβ.2]) (by linarith [hβ.1])]
  have hα_eq : amoebaAlpha (dualU p) (dualV p) = α := by
    unfold amoebaAlpha
    have harg : (1 + Real.exp (2 * dualV p) - Real.exp (2 * dualU p)) / (2 * Real.exp (dualV p)) =
        Real.cos α := by
      rw [h2u, h2v, heu, hev]
      field_simp [hsβ.ne', hsγ.ne']
      linarith [hlaw β α γ (by linarith)]
    rw [harg, Real.arccos_cos hα.1.le hα.2.le]
  have hq_eq : amoebaSlope (dualU p) (dualV p) = p := by
    ext
    · simp only [amoebaSlope, hα_eq, α]; field_simp [hpi.ne']; ring
    · simp only [amoebaSlope, hθ_eq, β]; field_simp [hpi.ne']; ring
  have hmain := lozengeRonkin_eq_surfaceTension_of_mem_liquidAmoeba ham
  dsimp only at hmain
  rw [hq_eq] at hmain
  exact hmain

private lemma mem_closure_liquidAmoeba_of_le {u v : ℝ}
    (h1 : 1 ≤ Real.exp u + Real.exp v) (h2 : Real.exp u ≤ 1 + Real.exp v)
    (h3 : Real.exp v ≤ 1 + Real.exp u) : (u, v) ∈ closure liquidAmoeba := by
  let γ : ℝ → ℝ × ℝ := fun t ↦
    (Real.log ((1 - t) * Real.exp u + t), Real.log ((1 - t) * Real.exp v + t))
  have hγ_lim : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 (u, v)) := by
    have h1' : Tendsto (fun t : ℝ ↦ (1 - t) * Real.exp u + t) (𝓝[>] (0 : ℝ)) (𝓝 (Real.exp u)) := by
      have hc : Continuous (fun t : ℝ ↦ (1 - t) * Real.exp u + t) := by fun_prop
      have ht := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using ht
    have h2' : Tendsto (fun t : ℝ ↦ (1 - t) * Real.exp v + t) (𝓝[>] (0 : ℝ)) (𝓝 (Real.exp v)) := by
      have hc : Continuous (fun t : ℝ ↦ (1 - t) * Real.exp v + t) := by fun_prop
      have ht := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using ht
    simpa [γ, Real.log_exp] using
      (h1'.log (Real.exp_ne_zero u)).prodMk_nhds (h2'.log (Real.exp_ne_zero v))
  refine mem_closure_of_tendsto hγ_lim ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  rw [mem_liquidAmoeba]
  have hx : 0 < (1 - t) * Real.exp u + t := by nlinarith [Real.exp_pos u, ht.1, ht.2]
  have hy : 0 < (1 - t) * Real.exp v + t := by nlinarith [Real.exp_pos v, ht.1, ht.2]
  dsimp [γ]; rw [Real.exp_log hx, Real.exp_log hy]
  exact ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩

/-- Global Legendre–Fenchel inequality: for all `(u, v) : ℝ × ℝ` and every
`p ∈ closedSlopeTriangle`,
`lozengeSurfaceTension p + (1 - p.1) * u + (-p.2) * v ≤ lozengeRonkin u v`. -/
theorem lozengeSurfaceTension_add_linear_le_lozengeRonkin (u v : ℝ) {p : ℝ × ℝ}
    (hp : p ∈ closedSlopeTriangle) :
    lozengeSurfaceTension p + (1 - p.1) * u + (-p.2) * v ≤ lozengeRonkin u v := by
  have hliquid : ∀ u' v' : ℝ, (u', v') ∈ liquidAmoeba →
      lozengeSurfaceTension p + (1 - p.1) * u' + (-p.2) * v' ≤ lozengeRonkin u' v' := by
    intro u' v' huv'
    obtain ⟨hq, hqu, hqv⟩ := amoebaSlope_spec huv'
    set q := amoebaSlope u' v'
    let w : ℝ × ℝ := p - q
    let g : ℝ → ℝ := fun t ↦ lozengeSurfaceTension (q + t • w)
    have hderiv0 : HasDerivAt g (w.1 * dualU q + w.2 * dualV q) 0 := by
      simpa [g, dualU, dualV] using
        hasDerivAt_lozengeSurfaceTension_line (p := q) (v := w) (r := 0) (by simpa using hq)
    have htend : Tendsto (fun t : ℝ ↦ (g t - g 0) / t) (𝓝[>] (0 : ℝ))
        (𝓝 (w.1 * dualU q + w.2 * dualV q)) := by
      have hs := hderiv0.tendsto_slope_zero_right
      refine hs.congr fun t ↦ ?_
      simp [smul_eq_mul, div_eq_inv_mul]
    have hg0 : g 0 = lozengeSurfaceTension q := by simp [g]
    have htan : lozengeSurfaceTension p - lozengeSurfaceTension q ≤
        w.1 * dualU q + w.2 * dualV q :=
      ge_of_tendsto htend (by
        filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from zero_lt_one)] with t ht
        have hcomb : q + t • w = (1 - t) • q + t • p := by
          ext <;> simp [w, smul_eq_mul] <;> ring
        have hconc := concaveOn_lozengeSurfaceTension_closedSlopeTriangle.2
          (liquidSlopeTriangle_subset_closedSlopeTriangle hq) hp (by linarith [ht.2] : 0 ≤ 1 - t)
          ht.1.le (by ring)
        simp only [smul_eq_mul] at hconc
        rw [le_div_iff₀ ht.1, hg0]; change _ ≤ (lozengeSurfaceTension (q + t • w) - _)
        rw [hcomb]; linarith)
    have hdu := lozengeRonkin_eq_surfaceTension_add_linear hq
    rw [← hqu, ← hqv]; dsimp only [dualU, dualV, w, Prod.fst_sub, Prod.snd_sub] at htan ⊢
    dsimp only at hdu; linarith
  have hclosure : ∀ u' v' : ℝ, (u', v') ∈ closure liquidAmoeba →
      lozengeSurfaceTension p + (1 - p.1) * u' + (-p.2) * v' ≤ lozengeRonkin u' v' := by
    intro u' v' hcl
    have hclosed : IsClosed {z : ℝ × ℝ |
        lozengeSurfaceTension p + (1 - p.1) * z.1 + (-p.2) * z.2 ≤ lozengeRonkin z.1 z.2} :=
      isClosed_le (by fun_prop) continuous_lozengeRonkin
    exact hclosed.closure_subset_iff.mpr (fun z hz ↦ hliquid z.1 z.2 hz) hcl
  rcases hp with ⟨hp10, hp11, hp21, hp20, hp12⟩
  by_cases h1 : Real.exp u + Real.exp v ≤ 1
  · set t := -Real.log (Real.exp u + Real.exp v)
    have ht0 : 0 ≤ t := by
      dsimp [t]; linarith [Real.log_nonpos (by positivity : (0 : ℝ) ≤ Real.exp u + Real.exp v) h1]
    have hsum1 : Real.exp (u + t) + Real.exp (v + t) = 1 := by
      dsimp [t]; rw [Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_log (by positivity)]
      field_simp [(by positivity : Real.exp u + Real.exp v ≠ 0)]
    have hbd := hclosure (u + t) (v + t) (mem_closure_liquidAmoeba_of_le hsum1.symm.le
      (by linarith [Real.exp_pos (v + t)]) (by linarith [Real.exp_pos (u + t)]))
    rw [lozengeRonkin_eq_zero_of_exp_add_exp_le_one hsum1.le] at hbd
    rw [lozengeRonkin_eq_zero_of_exp_add_exp_le_one h1]; nlinarith
  · push Not at h1
    by_cases h2 : 1 + Real.exp v ≤ Real.exp u
    · set u' := Real.log (1 + Real.exp v)
      have heu' : Real.exp u' = 1 + Real.exp v := Real.exp_log (by positivity)
      have hu'_le : u' ≤ u := by rw [← Real.exp_le_exp, heu']; exact h2
      have hbd := hclosure u' v (mem_closure_liquidAmoeba_of_le
        (by linarith [Real.exp_pos v]) heu'.le (by linarith))
      rw [lozengeRonkin_eq_fst_of_one_add_exp_le_exp heu'.symm.le] at hbd
      rw [lozengeRonkin_eq_fst_of_one_add_exp_le_exp h2]; nlinarith
    · push Not at h2
      by_cases h3 : 1 + Real.exp u ≤ Real.exp v
      · set v' := Real.log (1 + Real.exp u)
        have hev' : Real.exp v' = 1 + Real.exp u := Real.exp_log (by positivity)
        have hv'_le : v' ≤ v := by rw [← Real.exp_le_exp, hev']; exact h3
        have hbd := hclosure u v' (mem_closure_liquidAmoeba_of_le
          (by linarith [Real.exp_pos u]) (by linarith) hev'.le)
        rw [lozengeRonkin_eq_snd_of_one_add_exp_le_exp hev'.symm.le] at hbd
        rw [lozengeRonkin_eq_snd_of_one_add_exp_le_exp h3]; nlinarith
      · push Not at h3; exact hliquid u v ⟨h1, h2, h3⟩

/-- Variational Legendre–Fenchel representation of `lozengeSurfaceTension` on the entire closed
slope triangle `closedSlopeTriangle`:
`lozengeSurfaceTension p = sInf {lozengeRonkin u v - (1 - p.1) * u - (-p.2) * v | u v : ℝ}`. -/
theorem lozengeSurfaceTension_eq_sInf_lozengeRonkin {p : ℝ × ℝ} (hp : p ∈ closedSlopeTriangle) :
    lozengeSurfaceTension p =
      sInf {r : ℝ | ∃ u v : ℝ, r = lozengeRonkin u v - (1 - p.1) * u - (-p.2) * v} := by
  set S : Set ℝ := {r : ℝ | ∃ u v : ℝ, r = lozengeRonkin u v - (1 - p.1) * u - (-p.2) * v}
  have hlb : ∀ r ∈ S, lozengeSurfaceTension p ≤ r := by
    rintro r ⟨u, v, rfl⟩; linarith [lozengeSurfaceTension_add_linear_le_lozengeRonkin u v hp]
  refine le_antisymm (le_csInf ⟨_, 0, 0, rfl⟩ hlb) ?_
  by_cases hliq : p ∈ liquidSlopeTriangle
  · exact csInf_le ⟨lozengeSurfaceTension p, hlb⟩
      ⟨dualU p, dualV p, by
        have hdu := lozengeRonkin_eq_surfaceTension_add_linear hliq
        dsimp only [dualU, dualV]; linarith⟩
  · rw [lozengeSurfaceTension_eq_zero_of_notMem_liquidSlopeTriangle hliq]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    have hbdd : BddBelow S := ⟨0, fun r hr ↦ by
      have := hlb r hr
      rwa [lozengeSurfaceTension_eq_zero_of_notMem_liquidSlopeTriangle hliq] at this⟩
    rcases hp with ⟨hp10, hp11, hp21, hp20, hp12⟩
    have hcases : p.1 = 1 ∨ p.2 = 0 ∨ p.1 + p.2 = 0 := by
      by_contra hc; push Not at hc
      have hp12_pos : 0 < p.1 + p.2 := lt_of_le_of_ne hp12 hc.2.2.symm
      exact hliq ⟨by linarith, lt_of_le_of_ne hp11 hc.1, by linarith,
        lt_of_le_of_ne hp20 hc.2.1, hp12_pos⟩
    rcases hcases with h1 | h2 | h3
    · have h1e : 0 < 1 - Real.exp (-ε) := by
        linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hε)]
      set u := Real.log (1 - Real.exp (-ε))
      have hR : lozengeRonkin u (-ε) = 0 :=
        lozengeRonkin_eq_zero_of_exp_add_exp_le_one (by rw [Real.exp_log h1e]; linarith)
      have hle := csInf_le hbdd (show lozengeRonkin u (-ε) - (1 - p.1) * u - (-p.2) * (-ε) ∈ S from
        ⟨u, -ε, rfl⟩)
      rw [hR, h1] at hle; nlinarith
    · have h1e : 0 < 1 - Real.exp (-ε) := by
        linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hε)]
      set v := Real.log (1 - Real.exp (-ε))
      have hR : lozengeRonkin (-ε) v = 0 :=
        lozengeRonkin_eq_zero_of_exp_add_exp_le_one (by rw [Real.exp_log h1e]; linarith)
      have hle := csInf_le hbdd (show lozengeRonkin (-ε) v - (1 - p.1) * (-ε) - (-p.2) * v ∈ S from
        ⟨-ε, v, rfl⟩)
      rw [hR, h2] at hle; nlinarith
    · set M := -Real.log ε
      set u := Real.log (1 + Real.exp M)
      have heu : Real.exp u = 1 + Real.exp M := Real.exp_log (by positivity)
      have hR : lozengeRonkin u M = u := lozengeRonkin_eq_fst_of_one_add_exp_le_exp heu.symm.le
      have hsub : u - M ≤ ε := by
        have heM : Real.exp (-M) = ε := by dsimp [M]; rw [neg_neg, Real.exp_log hε]
        have hdiff : u - M = Real.log (1 + ε) := by
          rw [show u - M = Real.log (1 + Real.exp M) - Real.log (Real.exp M) by rw [Real.log_exp],
            ← Real.log_div (by positivity) (Real.exp_pos M).ne']
          congr 1
          have hinv : (Real.exp M)⁻¹ = ε := by rw [← Real.exp_neg, heM]
          rw [add_div, div_self (Real.exp_pos M).ne', one_div, hinv, add_comm]
        rw [hdiff]
        linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + ε)]
      have hle := csInf_le hbdd (show lozengeRonkin u M - (1 - p.1) * u - (-p.2) * M ∈ S from
        ⟨u, M, rfl⟩)
      have huv0 : 0 ≤ u - M := by
        linarith [Real.exp_le_exp.mp (show Real.exp M ≤ Real.exp u by linarith [heu])]
      rw [hR] at hle
      have hre : u - (1 - p.1) * u - -p.2 * M = (-p.2) * (u - M) := by
        have hp1 : p.1 = -p.2 := by linarith
        calc u - (1 - p.1) * u - -p.2 * M = p.1 * u + p.2 * M := by ring
          _ = (-p.2) * u + p.2 * M := by rw [hp1]
          _ = (-p.2) * (u - M) := by ring
      rw [hre] at hle; nlinarith


end PaperLib.Combinatorics.LozengeTiling
