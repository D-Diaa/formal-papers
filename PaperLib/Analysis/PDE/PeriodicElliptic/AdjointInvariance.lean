/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.PeriodicElliptic.Eigenvalue

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# Advection Sign-Reversal Invariance and Even-Symmetry Monotonicity

Building on `PaperLib.Analysis.PDE.PeriodicElliptic.Eigenvalue`, this module establishes two
qualitative spectral principles for one-dimensional $T$-periodic elliptic operators:

1. **Advection sign-reversal invariance** (`PeriodicElliptic.periodicEigenvalue_advection_neg_eq`):
   for $a \in C^0_T(\mathbb{R})$ and $b \in C^1_T(\mathbb{R})$ related by $a = \beta + \gamma b$,
   the operators $u \mapsto u'' - (bu)' + au$ and $u \mapsto u'' + (bu)' + au$ share the same
   $T$-periodic principal eigenvalue.
2. **Monotonicity under even spatial symmetry**
   (`PeriodicElliptic.monotone_periodicEigenvalue_drift_of_antitoneOn`,
   `PeriodicElliptic.monotone_periodicEigenvalue_drift_of_monotoneOn`,
   `PeriodicElliptic.antitone_periodicEigenvalue_drift_of_antitoneOn_monotoneOn`,
   `PeriodicElliptic.antitone_periodicEigenvalue_drift_of_monotoneOn_antitoneOn`):
   when $P \in C^2_T(\mathbb{R})$ and $R \in C^0_T(\mathbb{R})$ are even and monotone on
   $[0, T/2]$, the principal eigenvalue of $u \mapsto u'' + s P' u' + R u$ is monotone in
   $s \in \mathbb{R}$, nondecreasing when $P, R$ have the same monotonicity and nonincreasing
   when they have opposite monotonicity.
3. **Concrete positive and sharpness witnesses**.

## Main declarations

* `PeriodicElliptic.periodicEigenvalue_advection_neg_eq`
* `PeriodicElliptic.monotone_periodicEigenvalue_drift_of_antitoneOn`
* `PeriodicElliptic.monotone_periodicEigenvalue_drift_of_monotoneOn`
* `PeriodicElliptic.antitone_periodicEigenvalue_drift_of_antitoneOn_monotoneOn`
* `PeriodicElliptic.antitone_periodicEigenvalue_drift_of_monotoneOn_antitoneOn`
-/

public section

noncomputable section

namespace PeriodicElliptic

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff

/-! ### 1. Private Calculus, Periodicity, and Divergence-Form Helpers -/

section Helpers

private lemma contDiff_deriv_of_two {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (deriv f) :=
  (contDiff_succ_iff_deriv.mp (by exact_mod_cast hf : ContDiff ℝ ((1 : ℕ) + 1) f)).2.2

private lemma differentiable_deriv_of_two {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Differentiable ℝ (deriv f) :=
  (contDiff_deriv_of_two hf).differentiable one_ne_zero

private lemma hasDerivAt_exp_mul {f : ℝ → ℝ} (hf : Differentiable ℝ f) (s x : ℝ) :
    HasDerivAt (fun y ↦ Real.exp (s * f y)) (s * deriv f x * Real.exp (s * f x)) x := by
  convert ((hf x).hasDerivAt.const_mul s).exp using 1; ring

private lemma deriv_neg_fun (f : ℝ → ℝ) : deriv (fun x ↦ -f x) = fun x ↦ -deriv f x :=
  funext fun _ ↦ deriv.neg

private lemma periodic_neg_fun {f : ℝ → ℝ} {T : ℝ} (hf : Function.Periodic f T) :
    Function.Periodic (fun x ↦ -f x) T := fun x ↦ by simp [hf x]

private lemma periodic_exists_Icc {T : ℝ} (hT : 0 < T) (x : ℝ) :
    ∃ z ∈ Icc 0 T, ∃ m : ℤ, x = z + (m : ℝ) * T := by
  refine ⟨x - (⌊x / T⌋ : ℝ) * T, ?_, ⌊x / T⌋, by ring⟩
  exact ⟨by linarith [(le_div_iff₀ hT).mp (Int.floor_le (x / T))],
    by linarith [(div_lt_iff₀ hT).mp (Int.lt_floor_add_one (x / T))]⟩

private lemma periodicEigenvalue_adjoint_unit {T : ℝ} (hT : 0 < T) {b c : ℝ → ℝ}
    (hb_cd : ContDiff ℝ 1 b) (hc_cont : Continuous c)
    (hb_per : Function.Periodic b T) (hc_per : Function.Periodic c T) :
    periodicEigenvalue T (fun _ ↦ 1) (fun x ↦ -b x) (fun x ↦ c x - deriv b x) =
      periodicEigenvalue T (fun _ ↦ 1) b c := by
  have hadj := periodicEigenvalue_adjoint_eq hT (contDiff_const : ContDiff ℝ 2 (fun _ ↦ (1 : ℝ)))
    hb_cd hc_cont (fun _ ↦ rfl) hb_per hc_per (fun _ ↦ zero_lt_one)
  convert hadj using 2 <;> ext x <;> simp [sub_eq_add_neg, add_comm]

private lemma periodicEigenvalue_translate {T : ℝ} (hT : 0 < T) {a b c : ℝ → ℝ}
    (ha_cont : Continuous a) (hb_cont : Continuous b) (hc_cont : Continuous c)
    (ha_per : Function.Periodic a T) (hb_per : Function.Periodic b T)
    (hc_per : Function.Periodic c T) (ha : ∀ x, 0 < a x) (τ : ℝ) :
    periodicEigenvalue T (fun x ↦ a (x + τ)) (fun x ↦ b (x + τ)) (fun x ↦ c (x + τ)) =
      periodicEigenvalue T a b c := by
  have hφ := isPeriodicEllipticEigenpair_periodicEigenvalue hT ha_cont hb_cont hc_cont
    ha_per hb_per hc_per ha
  let φ := periodicEigenfunction T a b c
  have hφ1 := hφ.contDiff.differentiable two_ne_zero
  have hφ2 := differentiable_deriv_of_two hφ.contDiff
  have hd1 : ∀ x, deriv (fun y ↦ φ (y + τ)) x = deriv φ (x + τ) := fun x ↦
    (by simpa [Function.comp_def] using
      (hφ1 (x + τ)).hasDerivAt.comp x ((hasDerivAt_id x).add_const τ) :
      HasDerivAt (fun y ↦ φ (y + τ)) (deriv φ (x + τ)) x).deriv
  have hd2 : ∀ x, deriv (deriv (fun y ↦ φ (y + τ))) x = deriv (deriv φ) (x + τ) := fun x ↦ by
    rw [show deriv (fun y ↦ φ (y + τ)) = fun y ↦ deriv φ (y + τ) from funext hd1]
    exact (by simpa [Function.comp_def] using
      (hφ2 (x + τ)).hasDerivAt.comp x ((hasDerivAt_id x).add_const τ) :
      HasDerivAt (fun y ↦ deriv φ (y + τ)) (deriv (deriv φ) (x + τ)) x).deriv
  have htr : IsPeriodicEllipticEigenpair T (fun x ↦ a (x + τ)) (fun x ↦ b (x + τ))
      (fun x ↦ c (x + τ)) (periodicEigenvalue T a b c) (fun x ↦ φ (x + τ)) := by
    rw [isPeriodicEllipticEigenpair_iff]
    refine ⟨hT, hφ.contDiff.comp (contDiff_id.add contDiff_const), fun x ↦ ?_,
      fun x ↦ hφ.pos (x + τ), fun x ↦ ?_⟩
    · have hp := hφ.periodic (x + τ); change φ (x + τ + T) = φ (x + τ) at hp
      dsimp only; rwa [add_right_comm]
    · rw [periodicEllipticOp_apply, hd1 x, hd2 x]
      simpa [periodicEllipticOp_apply] using hφ.eigen_eq (x + τ)
  have hper_t : ∀ {f : ℝ → ℝ}, Function.Periodic f T →
      Function.Periodic (fun x ↦ f (x + τ)) T := fun hf x ↦ by
    dsimp only; rw [add_right_comm, hf (x + τ)]
  exact (periodicEigenvalue_eq_of_isPeriodicEllipticEigenpair hT
    (ha_cont.comp (continuous_id.add continuous_const))
    (hb_cont.comp (continuous_id.add continuous_const))
    (hc_cont.comp (continuous_id.add continuous_const))
    (hper_t ha_per) (hper_t hb_per) (hper_t hc_per) (fun x ↦ ha (x + τ)) htr).symm

private lemma divForm_hasDerivAt {T : ℝ} {P R : ℝ → ℝ} {s k : ℝ} {φ : ℝ → ℝ}
    (hP_cd : ContDiff ℝ 2 P)
    (hφ : IsPeriodicEllipticEigenpair T (fun _ ↦ 1) (fun x ↦ s * deriv P x) R k φ) (x : ℝ) :
    HasDerivAt (fun y ↦ Real.exp (s * P y) * deriv φ y)
      ((k - R x) * Real.exp (s * P x) * φ x) x := by
  have hP1 := hP_cd.differentiable two_ne_zero
  have hφ2 := differentiable_deriv_of_two hφ.contDiff
  refine ((hasDerivAt_exp_mul hP1 s x).mul (hφ2 x).hasDerivAt).congr_deriv ?_
  have he := hφ.eigen_eq x; rw [periodicEllipticOp_apply] at he
  linear_combination Real.exp (s * P x) * he

end Helpers

/-! ### 2. Advection Sign-Reversal Invariance -/

section AdvectionReversal

private lemma isConst_of_hasDerivAt_zero {f : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f 0 x) (x y : ℝ) : f x = f y :=
  is_const_of_deriv_eq_zero (fun z ↦ (hf z).differentiableAt) (fun z ↦ (hf z).deriv) x y

private lemma tilted_eigenpair_ode {T : ℝ} (hT : 0 < T) {b a : ℝ → ℝ}
    (hb_cont : Continuous b) (ha_cont : Continuous a)
    (hb_per : Function.Periodic b T) (ha_per : Function.Periodic a T)
    (β γ : ℝ) (hab : ∀ x, a x = β + γ * b x) :
    let k := periodicEigenvalue T (fun _ ↦ 1) b a
    let φ := periodicEigenfunction T (fun _ ↦ 1) b a
    let U : ℝ → ℝ := fun x ↦ Real.exp (γ * x) * φ x
    ContDiff ℝ 2 U ∧ (∀ x, 0 < U x) ∧ (∀ x, U (x + T) = Real.exp (γ * T) * U x) ∧
      (∀ x, deriv U (x + T) = Real.exp (γ * T) * deriv U x) ∧
      ∀ x, deriv (deriv U) x + (b x - 2 * γ) * deriv U x = (k - β - γ ^ 2) * U x := by
  have hφ := isPeriodicEllipticEigenpair_periodicEigenvalue hT continuous_const hb_cont ha_cont
    (fun _ ↦ rfl) hb_per ha_per (fun _ ↦ zero_lt_one)
  let k := periodicEigenvalue T (fun _ ↦ 1) b a
  let φ := periodicEigenfunction T (fun _ ↦ 1) b a
  let U : ℝ → ℝ := fun x ↦ Real.exp (γ * x) * φ x
  have hU_cd : ContDiff ℝ 2 U := ((contDiff_const.mul contDiff_id).exp).mul hφ.contDiff
  have hU1 := hU_cd.differentiable two_ne_zero
  have hU_shift : ∀ x, U (x + T) = Real.exp (γ * T) * U x := fun x ↦ by
    change Real.exp (γ * (x + T)) * φ (x + T) = Real.exp (γ * T) * (Real.exp (γ * x) * φ x)
    have hp := hφ.periodic x; change φ (x + T) = φ x at hp
    rw [hp, mul_add, Real.exp_add]; ring
  have hdU_shift : ∀ x, deriv U (x + T) = Real.exp (γ * T) * deriv U x := fun x ↦ by
    have hs : HasDerivAt (fun y ↦ U (y + T)) (deriv U (x + T)) x := by
      simpa [Function.comp_def] using
        (hU1 (x + T)).hasDerivAt.comp x ((hasDerivAt_id x).add_const T)
    rw [show (fun y ↦ U (y + T)) = fun y ↦ Real.exp (γ * T) * U y from funext hU_shift] at hs
    exact hs.unique ((hU1 x).hasDerivAt.const_mul _)
  refine ⟨hU_cd, fun x ↦ mul_pos (Real.exp_pos _) (hφ.pos x), hU_shift, hdU_shift, fun x ↦ ?_⟩
  have ht := periodicEllipticOp_tilt (fun _ ↦ 1) b a γ hU_cd x
  rw [show (fun y ↦ Real.exp (-γ * y) * U y) = φ from funext fun y ↦ by
    dsimp only [U]; rw [← mul_assoc, ← Real.exp_add]; simp] at ht
  have he : periodicEllipticOp (fun _ ↦ 1) b a φ x = k * φ x := hφ.eigen_eq x
  rw [he] at ht; have hL := ht.symm; rw [periodicEllipticOp_apply] at hL
  have hlin : Real.exp (γ * x) * (k * φ x) = k * U x := by dsimp only [U]; ring
  rw [hlin] at hL
  have hax := hab x
  change deriv (deriv U) x + (b x - 2 * γ) * deriv U x = (k - β - γ ^ 2) * U x
  linear_combination hL + (-U x) * hax

private lemma advection_neg_mu_pos_zero {T : ℝ} (hT : 0 < T) {b a : ℝ → ℝ}
    (hb_cd : ContDiff ℝ 1 b) (ha_cont : Continuous a)
    (hb_per : Function.Periodic b T) (ha_per : Function.Periodic a T)
    {β γ : ℝ} (hγ : γ ≠ 0) (hab : ∀ x, a x = β + γ * b x)
    (A : ℝ → ℝ) (hA_deriv : ∀ x, HasDerivAt A (b x - 2 * γ) x)
    (hA_per_shift : ∀ x, A (x + T) = A x + A T)
    (V : ℝ → ℝ) (hV_cd : ContDiff ℝ 2 V) (hV_pos : ∀ x, 0 < V x)
    (hV_shift : ∀ x, V (x + T) = Real.exp (-γ * T) * V x)
    (hdV_shift : ∀ x, deriv V (x + T) = Real.exp (-γ * T) * deriv V x)
    (hV_ode : ∀ x, deriv (deriv V) x - (b x - 2 * γ) * deriv V x = 0)
    (hk_pos : periodicEigenvalue T (fun _ ↦ 1) (fun x ↦ -b x) a = β + γ ^ 2) :
    periodicEigenvalue T (fun _ ↦ 1) b a =
      periodicEigenvalue T (fun _ ↦ 1) (fun x ↦ -b x) a := by
  let B : ℝ → ℝ := fun x ↦ b x - 2 * γ; let p₂ : ℝ → ℝ := fun x ↦ Real.exp (-A x)
  have hB_cont : Continuous B := hb_cd.continuous.sub continuous_const
  have hp₂_pos : ∀ x, 0 < p₂ x := fun x ↦ Real.exp_pos _
  have hp₂_cont : Continuous p₂ :=
    Real.continuous_exp.comp (continuous_iff_continuousAt.2 fun x ↦ (hA_deriv x).continuousAt).neg
  have hp₂_deriv : ∀ x, HasDerivAt p₂ (-B x * p₂ x) x := fun x ↦
    (hA_deriv x).neg.exp.congr_deriv (by dsimp only [B, p₂]; simp [mul_comm])
  have hp₂_shift : ∀ x, p₂ (x + T) = Real.exp (-A T) * p₂ x := fun x ↦ by
    dsimp only [p₂]; rw [hA_per_shift x, neg_add, Real.exp_add, mul_comm]
  have hc_eq : ∀ x, p₂ x * deriv V x = p₂ 0 * deriv V 0 := fun x ↦
    isConst_of_hasDerivAt_zero (fun y ↦
      ((hp₂_deriv y).mul (differentiable_deriv_of_two hV_cd y).hasDerivAt).congr_deriv (by
        dsimp only [B]; linear_combination p₂ y * hV_ode y)) x 0
  have hc0 : p₂ 0 * deriv V 0 ≠ 0 := by
    intro hc0_eq
    have hdV0 : ∀ x, deriv V x = 0 := fun x ↦
      (mul_eq_zero.mp ((hc_eq x).trans hc0_eq)).resolve_left (hp₂_pos x).ne'
    have hVT := is_const_of_deriv_eq_zero (hV_cd.differentiable two_ne_zero) hdV0 T 0
    have hVT' : V T = Real.exp (-γ * T) * V 0 := by simpa using hV_shift 0
    have hexp1 : Real.exp (-γ * T) = 1 := mul_right_cancel₀ (hV_pos 0).ne' (by linarith)
    rcases mul_eq_zero.mp (Real.exp_injective (hexp1.trans Real.exp_zero.symm)) with hng | hT0
    · exact hγ (neg_eq_zero.mp hng)
    · exact hT.ne' hT0
  have hrel : p₂ 0 * deriv V 0 = Real.exp (-(A T + γ * T)) * (p₂ 0 * deriv V 0) := by
    have hT' := hc_eq T
    have hp₂T : p₂ T = Real.exp (-A T) * p₂ 0 := by simpa using hp₂_shift 0
    have hdVT : deriv V T = Real.exp (-γ * T) * deriv V 0 := by simpa using hdV_shift 0
    rw [hp₂T, hdVT] at hT'
    calc p₂ 0 * deriv V 0 = Real.exp (-A T) * p₂ 0 * (Real.exp (-γ * T) * deriv V 0) := hT'.symm
      _ = (Real.exp (-A T) * Real.exp (-γ * T)) * (p₂ 0 * deriv V 0) := by ring
      _ = Real.exp (-(A T + γ * T)) * (p₂ 0 * deriv V 0) := by
          rw [← Real.exp_add, show -A T + -γ * T = -(A T + γ * T) by ring]
  have hexp_eq1 : Real.exp (-(A T + γ * T)) = 1 := mul_right_cancel₀ hc0 (by linarith)
  have hAT : A T = -(γ * T) := by linarith [Real.exp_injective (hexp_eq1.trans Real.exp_zero.symm)]
  let I_p₂ : ℝ := ∫ t in (0 : ℝ)..T, p₂ t
  have hI_pos : 0 < I_p₂ := intervalIntegral.intervalIntegral_pos_of_pos_on
    (hp₂_cont.intervalIntegrable 0 T) (fun t _ ↦ hp₂_pos t) hT
  have hexpγT_ne1 : Real.exp (γ * T) - 1 ≠ 0 := sub_ne_zero.mpr fun h1 ↦
    mul_ne_zero hγ hT.ne' (Real.exp_injective (h1.trans Real.exp_zero.symm))
  let U₀ : ℝ → ℝ := fun x ↦ (∫ t in (0 : ℝ)..x, p₂ t) + I_p₂ / (Real.exp (γ * T) - 1)
  have hU₀_deriv : ∀ x, HasDerivAt U₀ (p₂ x) x := fun x ↦ by
    simpa only [U₀] using (intervalIntegral.integral_hasDerivAt_right
      (hp₂_cont.intervalIntegrable 0 x) (hp₂_cont.stronglyMeasurableAtFilter _ _)
      hp₂_cont.continuousAt).add_const (I_p₂ / (Real.exp (γ * T) - 1))
  have hdU₀ : deriv U₀ = p₂ := funext fun x ↦ (hU₀_deriv x).deriv
  have hp₂_cd1 : ContDiff ℝ 1 p₂ := contDiff_one_iff_deriv.2
    ⟨fun x ↦ (hp₂_deriv x).differentiableAt,
     by rw [show deriv p₂ = fun x ↦ -B x * p₂ x from funext fun x ↦ (hp₂_deriv x).deriv]
        exact hB_cont.neg.mul hp₂_cont⟩
  have hU₀_cd2 : ContDiff ℝ 2 U₀ := by
    have h : ContDiff ℝ ((1 : ℕ∞) + 1) U₀ := contDiff_succ_iff_deriv.2
      ⟨fun x ↦ (hU₀_deriv x).differentiableAt, by simp, by rw [hdU₀]; exact_mod_cast hp₂_cd1⟩
    exact_mod_cast h
  have hU₀_shift : ∀ x, U₀ (x + T) = Real.exp (γ * T) * U₀ x := fun x ↦ by
    have hadd : ∫ t in (0 : ℝ)..(x + T), p₂ t = I_p₂ + ∫ t in T..(x + T), p₂ t :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hp₂_cont.intervalIntegrable 0 T) (hp₂_cont.intervalIntegrable T (x + T))).symm
    have hsub : ∫ t in T..(x + T), p₂ t = Real.exp (γ * T) * ∫ u in (0 : ℝ)..x, p₂ u := by
      have hs := intervalIntegral.integral_comp_add_right p₂ T (a := 0) (b := x)
      rw [zero_add] at hs
      have hpe : (fun u ↦ p₂ (u + T)) = fun u ↦ Real.exp (γ * T) * p₂ u := funext fun u ↦ by
        rw [hp₂_shift u, hAT, neg_neg]
      rw [← hs, hpe, intervalIntegral.integral_const_mul]
    dsimp only [U₀]; rw [hadd, hsub]; field_simp [hexpγT_ne1]; ring
  let sgn : ℝ := if γ < 0 then -1 else 1
  have hsgn : ∀ x ∈ Icc 0 T, 0 < sgn * U₀ x := by
    intro x hx
    dsimp only [sgn]; split_ifs with hneg
    · rw [neg_one_mul]
      have hJ_le : ∫ t in (0 : ℝ)..x, p₂ t ≤ I_p₂ := by
        have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (hp₂_cont.intervalIntegrable 0 x) (hp₂_cont.intervalIntegrable x T)
        have hnn := intervalIntegral.integral_nonneg (μ := volume) hx.2 fun t _ ↦ (hp₂_pos t).le
        dsimp only [I_p₂]; linarith
      have hden_neg : Real.exp (γ * T) - 1 < 0 :=
        sub_neg.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos hneg hT))
      have h1 : I_p₂ + I_p₂ / (Real.exp (γ * T) - 1) =
          (I_p₂ * Real.exp (γ * T)) / (Real.exp (γ * T) - 1) := by field_simp [hexpγT_ne1]; ring
      have h2 := div_neg_of_pos_of_neg (mul_pos hI_pos (Real.exp_pos (γ * T))) hden_neg
      dsimp only [U₀]; linarith
    · rw [one_mul]
      have hpos : 0 < γ := lt_of_le_of_ne (not_lt.mp hneg) hγ.symm
      have hJ_nn := intervalIntegral.integral_nonneg (μ := volume) hx.1 fun t _ ↦ (hp₂_pos t).le
      have hfrac_pos := div_pos hI_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hpos hT)))
      dsimp only [U₀]; linarith
  let φ₀ : ℝ → ℝ := fun x ↦ Real.exp (-γ * x) * (sgn * U₀ x)
  have hφ₀_per : Function.Periodic φ₀ T := fun x ↦ by
    dsimp only [φ₀]; rw [hU₀_shift x, mul_add, Real.exp_add]
    calc Real.exp (-γ * x) * Real.exp (-γ * T) * (sgn * (Real.exp (γ * T) * U₀ x))
        = (Real.exp (-γ * T) * Real.exp (γ * T)) * (Real.exp (-γ * x) * (sgn * U₀ x)) := by ring
      _ = Real.exp (-γ * x) * (sgn * U₀ x) := by rw [← Real.exp_add]; simp
  have hφ₀_pos : ∀ x, 0 < φ₀ x := fun x ↦ by
    obtain ⟨z, hz, m, rfl⟩ := periodic_exists_Icc hT x
    rw [hφ₀_per.int_mul m z]; exact mul_pos (Real.exp_pos _) (hsgn z hz)
  have hφ₀_eig : IsPeriodicEllipticEigenpair T (fun _ ↦ 1) b a (β + γ ^ 2) φ₀ := by
    rw [isPeriodicEllipticEigenpair_iff]
    refine ⟨hT, ((contDiff_const.mul contDiff_id).exp).mul (contDiff_const.mul hU₀_cd2),
      hφ₀_per, hφ₀_pos, fun x ↦ ?_⟩
    have ht := periodicEllipticOp_tilt (fun _ ↦ 1) b a γ
      (contDiff_const.mul hU₀_cd2 : ContDiff ℝ 2 fun y ↦ sgn * U₀ y) x
    change Real.exp (γ * x) * periodicEllipticOp (fun _ ↦ 1) b a φ₀ x = _ at ht
    have hd1 : deriv (fun y ↦ sgn * U₀ y) x = sgn * deriv U₀ x := deriv_const_mul_field sgn
    have hd2 : deriv (deriv (fun y ↦ sgn * U₀ y)) x = sgn * deriv (deriv U₀) x := by
      rw [show deriv (fun y ↦ sgn * U₀ y) = fun y ↦ sgn * deriv U₀ y from
        funext fun y ↦ deriv_const_mul_field sgn]
      exact deriv_const_mul_field sgn
    have ho : deriv (deriv U₀) x + B x * deriv U₀ x = 0 := by
      rw [hdU₀, (hp₂_deriv x).deriv]; ring
    rw [periodicEllipticOp_apply (fun _ ↦ 1) (fun y ↦ b y - 2 * γ * 1)] at ht
    rw [hd1, hd2, hab x] at ht
    have hrhs : 1 * (sgn * deriv (deriv U₀) x) + (b x - 2 * γ * 1) * (sgn * deriv U₀ x) +
        (γ ^ 2 * 1 - γ * b x + (β + γ * b x)) * (sgn * U₀ x) =
        (β + γ ^ 2) * (sgn * U₀ x) := by dsimp only [B] at ho; linear_combination sgn * ho
    rw [hrhs] at ht
    exact mul_left_cancel₀ (Real.exp_pos (γ * x)).ne' (by
      rw [ht]; dsimp only [φ₀]
      calc (β + γ ^ 2) * (sgn * U₀ x)
          = (Real.exp (γ * x) * Real.exp (-γ * x)) * ((β + γ ^ 2) * (sgn * U₀ x)) := by
            rw [← Real.exp_add]; simp
        _ = Real.exp (γ * x) * ((β + γ ^ 2) * (Real.exp (-γ * x) * (sgn * U₀ x))) := by ring)
  exact (periodicEigenvalue_eq_of_isPeriodicEllipticEigenpair hT continuous_const
    hb_cd.continuous ha_cont (fun _ ↦ rfl) hb_per ha_per (fun _ ↦ zero_lt_one) hφ₀_eig).symm.trans
    hk_pos.symm

private lemma advection_neg_mu_pos_ne_zero {T : ℝ} (hT : 0 < T)
    (A : ℝ → ℝ) (hA0 : A 0 = 0) (hA_diff : Differentiable ℝ A) (B : ℝ → ℝ)
    (hA_deriv : ∀ x, HasDerivAt A (B x) x) (hA_per_shift : ∀ x, A (x + T) = A x + A T)
    (γ μ_neg μ_pos : ℝ) (hμ : μ_pos ≠ 0)
    (U V : ℝ → ℝ) (hU_cd : ContDiff ℝ 2 U) (hV_cd : ContDiff ℝ 2 V)
    (hU_pos : ∀ x, 0 < U x) (hV_pos : ∀ x, 0 < V x)
    (hU_shift : ∀ x, U (x + T) = Real.exp (γ * T) * U x)
    (hdU_shift : ∀ x, deriv U (x + T) = Real.exp (γ * T) * deriv U x)
    (hV_shift : ∀ x, V (x + T) = Real.exp (-γ * T) * V x)
    (hdV_shift : ∀ x, deriv V (x + T) = Real.exp (-γ * T) * deriv V x)
    (hU_ode : ∀ x, deriv (deriv U) x + B x * deriv U x = μ_neg * U x)
    (hV_ode : ∀ x, deriv (deriv V) x - B x * deriv V x = μ_pos * V x) :
    μ_neg = μ_pos := by
  let p₁ : ℝ → ℝ := fun x ↦ Real.exp (A x); let p₂ : ℝ → ℝ := fun x ↦ Real.exp (-A x)
  have hp₁_pos : ∀ x, 0 < p₁ x := fun x ↦ Real.exp_pos _
  have hp₂_pos : ∀ x, 0 < p₂ x := fun x ↦ Real.exp_pos _
  have hp₁₂ : ∀ x, p₁ x * p₂ x = 1 := fun x ↦ by dsimp only [p₁, p₂]; rw [← Real.exp_add]; simp
  have hU1 := hU_cd.differentiable two_ne_zero; have hV1 := hV_cd.differentiable two_ne_zero
  have hp₁U'_deriv : ∀ x, HasDerivAt (fun y ↦ p₁ y * deriv U y) (μ_neg * p₁ x * U x) x := fun x ↦
    ((hA_deriv x).exp.mul (differentiable_deriv_of_two hU_cd x).hasDerivAt).congr_deriv
      (by dsimp only [p₁]; linear_combination Real.exp (A x) * hU_ode x)
  let W : ℝ → ℝ := fun x ↦ p₂ x * deriv V x
  have hW_deriv : ∀ x, HasDerivAt W (μ_pos * p₂ x * V x) x := fun x ↦
    ((hA_deriv x).neg.exp.mul (differentiable_deriv_of_two hV_cd x).hasDerivAt).congr_deriv
      (by dsimp only [p₂]; linear_combination Real.exp (-A x) * hV_ode x)
  have hW_cont : Continuous W := continuous_iff_continuousAt.2 fun x ↦ (hW_deriv x).continuousAt
  have hW_shift : ∀ x, W (x + T) = Real.exp (-(A T + γ * T)) * W x := fun x ↦ by
    have hp₂s : p₂ (x + T) = Real.exp (-A T) * p₂ x := by
      dsimp only [p₂]; rw [hA_per_shift x, neg_add, Real.exp_add, mul_comm]
    dsimp only [W]; rw [hp₂s, hdV_shift x]
    calc Real.exp (-A T) * p₂ x * (Real.exp (-γ * T) * deriv V x)
        = (Real.exp (-A T) * Real.exp (-γ * T)) * (p₂ x * deriv V x) := by ring
      _ = Real.exp (-(A T + γ * T)) * (p₂ x * deriv V x) := by
          rw [← Real.exp_add, show -A T + -γ * T = -(A T + γ * T) by ring]
  have hW_ne : ∀ x, W x ≠ 0 := by
    have hW_inj : Function.Injective W := by
      rcases lt_or_gt_of_ne hμ with hneg | hpos
      · exact (strictAnti_of_deriv_neg fun x ↦ by
          rw [(hW_deriv x).deriv]
          exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg (hp₂_pos x)) (hV_pos x)).injective
      · exact (strictMono_of_deriv_pos fun x ↦ by
          rw [(hW_deriv x).deriv]
          exact mul_pos (mul_pos hpos (hp₂_pos x)) (hV_pos x)).injective
    intro x hWx; linarith [hW_inj (hWx.trans (by rw [hW_shift x, hWx, mul_zero]))]
  have hW_sgn : (∀ x, 0 < W x) ∨ (∀ x, W x < 0) := by
    have hiva : ∀ x, ¬ (W 0 * W x < 0) := fun x hprod ↦ by
      rcases le_total 0 x with hx | hx <;> rcases mul_neg_iff.mp hprod with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · obtain ⟨z, _, hz⟩ := intermediate_value_Icc' hx hW_cont.continuousOn ⟨h1.le, h0.le⟩
        exact hW_ne z hz
      · obtain ⟨z, _, hz⟩ := intermediate_value_Icc hx hW_cont.continuousOn ⟨h0.le, h1.le⟩
        exact hW_ne z hz
      · obtain ⟨z, _, hz⟩ := intermediate_value_Icc hx hW_cont.continuousOn ⟨h1.le, h0.le⟩
        exact hW_ne z hz
      · obtain ⟨z, _, hz⟩ := intermediate_value_Icc' hx hW_cont.continuousOn ⟨h0.le, h1.le⟩
        exact hW_ne z hz
    rcases lt_or_gt_of_ne (hW_ne 0) with h0 | h0
    · exact Or.inr fun x ↦ lt_of_le_of_ne
        (not_lt.mp fun hx ↦ hiva x (mul_neg_of_neg_of_pos h0 hx)) (hW_ne x)
    · exact Or.inl fun x ↦ lt_of_le_of_ne
        (not_lt.mp fun hx ↦ hiva x (mul_neg_of_pos_of_neg h0 hx)) (hW_ne x).symm
  let G : ℝ → ℝ := fun x ↦ p₁ x * deriv U x * W x - U x * (μ_pos * V x)
  have hG_deriv : ∀ x, HasDerivAt G ((μ_neg - μ_pos) * (p₁ x * U x * W x)) x := fun x ↦ by
    refine (((hp₁U'_deriv x).mul (hW_deriv x)).sub
      ((hU1 x).hasDerivAt.mul ((hV1 x).hasDerivAt.const_mul μ_pos))).congr_deriv ?_
    have h12 := hp₁₂ x; dsimp only [W]
    linear_combination (μ_pos * V x * deriv U x + μ_pos * U x * deriv V x) * h12
  have hG_T : G T = G 0 := by
    have hp₁T : p₁ T = Real.exp (A T) * p₁ 0 := by simp [p₁, hA0]
    dsimp only [G]
    rw [hp₁T, show deriv U T = Real.exp (γ * T) * deriv U 0 by simpa using hdU_shift 0,
      show W T = Real.exp (-(A T + γ * T)) * W 0 by simpa using hW_shift 0,
      show U T = Real.exp (γ * T) * U 0 by simpa using hU_shift 0,
      show V T = Real.exp (-γ * T) * V 0 by simpa using hV_shift 0]
    have he1 : Real.exp (A T) * Real.exp (γ * T) * Real.exp (-(A T + γ * T)) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add]; simp
    have he2 : Real.exp (γ * T) * Real.exp (-γ * T) = 1 := by rw [← Real.exp_add]; simp
    calc Real.exp (A T) * p₁ 0 * (Real.exp (γ * T) * deriv U 0) *
            (Real.exp (-(A T + γ * T)) * W 0) -
          Real.exp (γ * T) * U 0 * (μ_pos * (Real.exp (-γ * T) * V 0))
        = (Real.exp (A T) * Real.exp (γ * T) * Real.exp (-(A T + γ * T))) *
            (p₁ 0 * deriv U 0 * W 0) -
          (Real.exp (γ * T) * Real.exp (-γ * T)) * (U 0 * (μ_pos * V 0)) := by ring
      _ = p₁ 0 * deriv U 0 * W 0 - U 0 * (μ_pos * V 0) := by rw [he1, he2, one_mul, one_mul]
  have hp₁_cont : Continuous p₁ := Real.continuous_exp.comp hA_diff.continuous
  have hint0 : (μ_neg - μ_pos) * ∫ x in (0 : ℝ)..T, p₁ x * U x * W x = 0 := by
    rw [← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hG_deriv x)
        ((by fun_prop : Continuous _).intervalIntegrable 0 T), hG_T, sub_self]
  have hint_ne : ∫ x in (0 : ℝ)..T, p₁ x * U x * W x ≠ 0 := by
    have hcont : Continuous (fun x ↦ p₁ x * U x * W x) := by fun_prop
    rcases hW_sgn with hWp | hWn
    · exact (intervalIntegral.intervalIntegral_pos_of_pos_on (hcont.intervalIntegrable 0 T)
        (fun x _ ↦ mul_pos (mul_pos (hp₁_pos x) (hU_pos x)) (hWp x)) hT).ne'
    · have hneg := intervalIntegral.intervalIntegral_pos_of_pos_on
        (hcont.neg.intervalIntegrable 0 T)
        (fun x _ ↦ neg_pos.mpr (mul_neg_of_pos_of_neg (mul_pos (hp₁_pos x) (hU_pos x)) (hWn x))) hT
      change 0 < ∫ x in (0 : ℝ)..T, -(p₁ x * U x * W x) at hneg
      rw [intervalIntegral.integral_neg] at hneg; linarith
  linarith [(mul_eq_zero.mp hint0).resolve_right hint_ne]

/-- **Advection sign-reversal invariance**: for `T > 0`, `a ∈ C⁰_T(ℝ)`, and `b ∈ C¹_T(ℝ)`
satisfying `a x = β + γ * b x` everywhere, the operators `Φ ↦ Φ'' - (b Φ)' + a Φ` and
`Ψ ↦ Ψ'' + (b Ψ)' + a Ψ` have the same `T`-periodic principal eigenvalue. -/
theorem periodicEigenvalue_advection_neg_eq {T : ℝ} (hT : 0 < T) {a b : ℝ → ℝ}
    (ha_cont : Continuous a) (hb_cd : ContDiff ℝ 1 b)
    (ha_per : Function.Periodic a T) (hb_per : Function.Periodic b T)
    {β γ : ℝ} (hab : ∀ x, a x = β + γ * b x) :
    periodicEigenvalue T (fun _ ↦ 1) (fun x ↦ -b x) (fun x ↦ a x - deriv b x) =
      periodicEigenvalue T (fun _ ↦ 1) b (fun x ↦ a x + deriv b x) := by
  have hadj1 := periodicEigenvalue_adjoint_unit hT hb_cd ha_cont hb_per ha_per
  have hadj2 :=
    periodicEigenvalue_adjoint_unit hT hb_cd.neg ha_cont (periodic_neg_fun hb_per) ha_per
  have hrhs : periodicEigenvalue T (fun _ ↦ 1) b (fun x ↦ a x + deriv b x) =
      periodicEigenvalue T (fun _ ↦ 1) (fun x ↦ -b x) a := by
    convert hadj2 using 2
    · ext x; simp
    · ext x; rw [deriv_neg_fun]; ring
  rw [hadj1, hrhs]
  by_cases hγ : γ = 0
  · have ha_const : a = fun _ ↦ β := funext fun x ↦ by simpa [hγ] using hab x
    rw [ha_const,
      periodicEigenvalue_const hT continuous_const hb_cd.continuous (fun _ ↦ rfl) hb_per
        (fun _ ↦ zero_lt_one) β,
      periodicEigenvalue_const (b := fun x ↦ -b x) hT continuous_const hb_cd.continuous.neg
        (fun _ ↦ rfl) (periodic_neg_fun hb_per) (fun _ ↦ zero_lt_one) β]
  · let B : ℝ → ℝ := fun x ↦ b x - 2 * γ
    have hB_cont : Continuous B := hb_cd.continuous.sub continuous_const
    have hB_per : Function.Periodic B T := fun x ↦ by dsimp only [B]; rw [hb_per x]
    let A : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, B t
    have hA_deriv : ∀ x, HasDerivAt A (B x) x := fun x ↦
      intervalIntegral.integral_hasDerivAt_right (hB_cont.intervalIntegrable 0 x)
        (hB_cont.stronglyMeasurableAtFilter _ _) hB_cont.continuousAt
    have hA_per_shift : ∀ x, A (x + T) = A x + A T := fun x ↦ by
      have h1 : A (x + T) - A x = ∫ t in x..(x + T), B t := by
        dsimp only [A]
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hB_cont.intervalIntegrable 0 x) (hB_cont.intervalIntegrable x (x + T))]
        ring
      linarith [show ∫ t in x..(x + T), B t = A T by
        simpa [A, zero_add] using hB_per.intervalIntegral_add_eq x 0]
    obtain ⟨hU_cd, hU_pos, hU_shift, hdU_shift, hU_ode⟩ :=
      tilted_eigenpair_ode hT hb_cd.continuous ha_cont hb_per ha_per β γ hab
    let V : ℝ → ℝ := fun x ↦
      Real.exp (-γ * x) * periodicEigenfunction T (fun _ ↦ 1) (-b) a x
    obtain ⟨hV_cd, hV_pos, hV_shift, hdV_shift, hV_ode⟩ :=
      tilted_eigenpair_ode hT hb_cd.continuous.neg ha_cont (periodic_neg_fun hb_per) ha_per
        β (-γ) fun x ↦ by simp [hab x]
    have hV_shift' : ∀ x, V (x + T) = Real.exp (-γ * T) * V x := fun x ↦ by
      simpa [V] using hV_shift x
    have hdV_shift' : ∀ x, deriv V (x + T) = Real.exp (-γ * T) * deriv V x := fun x ↦ by
      simpa [V] using hdV_shift x
    have hV_ode' : ∀ x, deriv (deriv V) x - B x * deriv V x =
        (periodicEigenvalue T (fun _ ↦ 1) (fun y ↦ -b y) a - β - γ ^ 2) * V x := fun x ↦ by
      have h := hV_ode x
      change deriv (deriv V) x + (-b x - 2 * -γ) * deriv V x =
        (periodicEigenvalue T (fun _ ↦ 1) (fun y ↦ -b y) a - β - (-γ) ^ 2) * V x at h
      dsimp only [B]; linear_combination h
    by_cases hμ : periodicEigenvalue T (fun _ ↦ 1) (fun x ↦ -b x) a - β - γ ^ 2 = 0
    · exact advection_neg_mu_pos_zero hT hb_cd ha_cont hb_per ha_per hγ hab A hA_deriv
        hA_per_shift V hV_cd hV_pos hV_shift' hdV_shift'
        (fun x ↦ by simpa [B, hμ] using hV_ode' x) (by linarith)
    · have hμ_eq := advection_neg_mu_pos_ne_zero hT A (by simp [A])
        (fun x ↦ (hA_deriv x).differentiableAt) B hA_deriv hA_per_shift γ
        (periodicEigenvalue T (fun _ ↦ 1) b a - β - γ ^ 2)
        (periodicEigenvalue T (fun _ ↦ 1) (fun x ↦ -b x) a - β - γ ^ 2) hμ _ V hU_cd hV_cd
        hU_pos hV_pos hU_shift hdU_shift hV_shift' hdV_shift' hU_ode hV_ode'
      linarith

end AdvectionReversal

/-! ### 3. Monotonicity Under Even Spatial Symmetry -/

section EvenMonotonicity

private lemma deriv_nonpos_of_antitoneOn {T : ℝ} (hT : 0 < T) {P : ℝ → ℝ}
    (hP_diff : Differentiable ℝ P) (hP_anti : AntitoneOn P (Icc 0 (T / 2)))
    {x : ℝ} (hx : x ∈ Icc 0 (T / 2)) : deriv P x ≤ 0 := by
  have hderiv := (hP_diff x).hasDerivAt
  rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
  · have hslope : Tendsto (fun y ↦ (P y - P (T / 2)) / (y - T / 2))
        (𝓝[<] (T / 2)) (𝓝 (deriv P (T / 2))) :=
      ((hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left
        (nhdsWithin_mono (T / 2) (s := Iio (T / 2)) fun _ hy ↦ hy.ne)).congr
        fun y ↦ by simp [slope_def_field]
    refine le_of_tendsto hslope (Filter.eventually_of_mem (Ioo_mem_nhdsLT (half_pos hT)) fun y hy ↦
      div_nonpos_of_nonneg_of_nonpos
        (sub_nonneg.mpr (hP_anti (Ioo_subset_Icc_self hy) hx hy.2.le)) (sub_neg.mpr hy.2).le)
  · have hslope : Tendsto (fun y ↦ (P y - P x) / (y - x)) (𝓝[>] x) (𝓝 (deriv P x)) :=
      ((hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left
        (nhdsWithin_mono x (s := Ioi x) fun _ hy ↦ hy.ne')).congr
        fun y ↦ by simp [slope_def_field]
    refine le_of_tendsto hslope (Filter.eventually_of_mem (Ioo_mem_nhdsGT hx_lt) fun y hy ↦
      div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (hP_anti hx ⟨hx.1.trans hy.1.le, hy.2.le⟩ hy.1.le))
        (sub_pos.mpr hy.1).le)

private lemma deriv_eigenfunction_nonpos_of_even_antitone {T : ℝ} {P R : ℝ → ℝ}
    (hP_cd : ContDiff ℝ 2 P) (hR_cont : Continuous R) (hR_anti : AntitoneOn R (Icc 0 (T / 2)))
    (s₁ k₁ : ℝ) {v₁ : ℝ → ℝ}
    (hv₁ : IsPeriodicEllipticEigenpair T (fun _ ↦ 1) (fun x ↦ s₁ * deriv P x) R k₁ v₁)
    (hdv₁_0 : deriv v₁ 0 = 0) (hdv₁_half : deriv v₁ (T / 2) = 0) :
    ∀ x ∈ Icc 0 (T / 2), deriv v₁ x ≤ 0 := fun x hx ↦ by
  let p₁ : ℝ → ℝ := fun y ↦ Real.exp (s₁ * P y)
  have hP_cont := hP_cd.continuous; have hv₁_cont := hv₁.continuous
  have hD1 := divForm_hasDerivAt hP_cd hv₁
  have hint_cont : Continuous (fun y ↦ (k₁ - R y) * p₁ y * v₁ y) := by fun_prop
  have hmul_np : p₁ x * deriv v₁ x ≤ 0 := by
    rcases le_total (k₁ - R x) 0 with hle0 | hge0
    · have hftc := (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hD1 y)
        (hint_cont.intervalIntegrable 0 x)).symm
      rw [hdv₁_0, mul_zero, sub_zero] at hftc
      have hint_nn : 0 ≤ ∫ y in (0 : ℝ)..x, -((k₁ - R y) * p₁ y * v₁ y) :=
        intervalIntegral.integral_nonneg hx.1 fun y hy ↦ neg_nonneg.mpr
          (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
            (by linarith [hR_anti ⟨hy.1, hy.2.trans hx.2⟩ hx hy.2]) (Real.exp_pos _).le)
            (hv₁.pos y).le)
      rw [intervalIntegral.integral_neg] at hint_nn; linarith
    · have hftc := (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hD1 y)
        (hint_cont.intervalIntegrable x (T / 2))).symm
      rw [hdv₁_half, mul_zero, zero_sub] at hftc
      have hint_nn : 0 ≤ ∫ y in x..(T / 2), (k₁ - R y) * p₁ y * v₁ y :=
        intervalIntegral.integral_nonneg hx.2 fun y hy ↦
          mul_nonneg (mul_nonneg (by linarith [hR_anti hx ⟨hx.1.trans hy.1, hy.2⟩ hy.1])
            (Real.exp_pos _).le) (hv₁.pos y).le
      linarith
  by_contra! hpos
  linarith [mul_pos (Real.exp_pos (s₁ * P x)) hpos]

/-- **Monotonicity under even symmetry (antitone `P`, antitone `R`)**: if `P ∈ C²_T(ℝ)` and
`R ∈ C⁰_T(ℝ)` are even and both nonincreasing on `[0, T/2]`, then
`s ↦ periodicEigenvalue T 1 (s P') R` is nondecreasing on `ℝ`. -/
theorem monotone_periodicEigenvalue_drift_of_antitoneOn {T : ℝ} (hT : 0 < T) {P R : ℝ → ℝ}
    (hP_cd : ContDiff ℝ 2 P) (hR_cont : Continuous R)
    (hP_per : Function.Periodic P T) (hR_per : Function.Periodic R T)
    (hP_even : ∀ x, P (-x) = P x) (hR_even : ∀ x, R (-x) = R x)
    (hP_anti : AntitoneOn P (Icc 0 (T / 2))) (hR_anti : AntitoneOn R (Icc 0 (T / 2))) :
    Monotone (fun s ↦ periodicEigenvalue T (fun _ ↦ 1) (fun x ↦ s * deriv P x) R) := by
  intro s₁ s₂ hs
  have hP1 := hP_cd.differentiable two_ne_zero
  have hdP_cont : Continuous (deriv P) := (contDiff_deriv_of_two hP_cd).continuous
  have hdP_odd : ∀ x, deriv P (-x) = -deriv P x := fun x ↦ by
    have h1 : HasDerivAt (fun y ↦ P (-y)) (-deriv P (-x)) x := by
      simpa [Function.comp_def, mul_neg_one] using
        (hP1 (-x)).hasDerivAt.comp x (hasDerivAt_id x).neg
    rw [show (fun y ↦ P (-y)) = P from funext hP_even] at h1
    linarith [h1.unique (hP1 x).hasDerivAt]
  let b₁ : ℝ → ℝ := fun x ↦ s₁ * deriv P x; let b₂ : ℝ → ℝ := fun x ↦ s₂ * deriv P x
  have hb₁_cont : Continuous b₁ := continuous_const.mul hdP_cont
  have hb₂_cont : Continuous b₂ := continuous_const.mul hdP_cont
  have hb₁_per : Function.Periodic b₁ T := fun x ↦ congrArg (s₁ * ·) (hP_per.deriv x)
  have hb₂_per : Function.Periodic b₂ T := fun x ↦ congrArg (s₂ * ·) (hP_per.deriv x)
  have hv₁ := isPeriodicEllipticEigenpair_periodicEigenvalue hT continuous_const hb₁_cont hR_cont
    (fun _ ↦ rfl) hb₁_per hR_per (fun _ ↦ zero_lt_one)
  have hv₂ := isPeriodicEllipticEigenpair_periodicEigenvalue hT continuous_const hb₂_cont hR_cont
    (fun _ ↦ rfl) hb₂_per hR_per (fun _ ↦ zero_lt_one)
  let lam₁ := periodicEigenvalue T (fun _ ↦ 1) b₁ R
  let lam₂ := periodicEigenvalue T (fun _ ↦ 1) b₂ R
  let v₁ := periodicEigenfunction T (fun _ ↦ 1) b₁ R
  let v₂ := periodicEigenfunction T (fun _ ↦ 1) b₂ R
  obtain ⟨_, hdv₁_0, hdv₁_half⟩ := even_of_isPeriodicEllipticEigenpair continuous_const hb₁_cont
    hR_cont (fun _ ↦ zero_lt_one) hR_per (fun _ ↦ rfl)
    (fun x ↦ by dsimp only [b₁]; rw [hdP_odd x]; ring) hR_even hv₁
  obtain ⟨_, hdv₂_0, hdv₂_half⟩ := even_of_isPeriodicEllipticEigenpair continuous_const hb₂_cont
    hR_cont (fun _ ↦ zero_lt_one) hR_per (fun _ ↦ rfl)
    (fun x ↦ by dsimp only [b₂]; rw [hdP_odd x]; ring) hR_even hv₂
  have hv₁' := deriv_eigenfunction_nonpos_of_even_antitone hP_cd hR_cont hR_anti s₁ lam₁ hv₁
    hdv₁_0 hdv₁_half
  let p₂ : ℝ → ℝ := fun x ↦ Real.exp (s₂ * P x)
  let G : ℝ → ℝ := fun x ↦ p₂ x * (v₂ x * deriv v₁ x - v₁ x * deriv v₂ x)
  have hP_cont := hP_cd.continuous; have hv₁_cont := hv₁.continuous; have hv₂_cont := hv₂.continuous
  have hdv₁_cont := (contDiff_deriv_of_two hv₁.contDiff).continuous
  have hp₂_cont : Continuous p₂ := by fun_prop
  have hG_deriv : ∀ x, HasDerivAt G
      ((lam₁ - lam₂) * p₂ x * v₁ x * v₂ x +
        (s₂ - s₁) * deriv P x * p₂ x * deriv v₁ x * v₂ x) x := fun x ↦ by
    have hD1 : HasDerivAt (fun y ↦ p₂ y * deriv v₁ y)
        ((lam₁ - R x) * p₂ x * v₁ x + (s₂ - s₁) * deriv P x * p₂ x * deriv v₁ x) x := by
      refine ((hasDerivAt_exp_mul hP1 s₂ x).mul
        (differentiable_deriv_of_two hv₁.contDiff x).hasDerivAt).congr_deriv ?_
      have he₁ := hv₁.eigen_eq x; rw [periodicEllipticOp_apply] at he₁; dsimp only [b₁] at he₁
      linear_combination Real.exp (s₂ * P x) * he₁
    have hG_eq : G = fun y ↦ v₂ y * (p₂ y * deriv v₁ y) - v₁ y * (p₂ y * deriv v₂ y) := by
      ext y; dsimp only [G]; ring
    rw [hG_eq]
    exact (((hv₂.contDiff.differentiable two_ne_zero x).hasDerivAt.mul hD1).sub
      ((hv₁.contDiff.differentiable two_ne_zero x).hasDerivAt.mul
        (divForm_hasDerivAt hP_cd hv₂ x))).congr_deriv (by ring)
  have hint0 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hG_deriv x)
    ((by fun_prop : Continuous _).intervalIntegrable 0 (T / 2))
  have hG0 : G (T / 2) - G 0 = 0 := by
    dsimp only [G]; rw [hdv₁_0, hdv₂_0, hdv₁_half, hdv₂_half]; ring
  rw [hG0] at hint0
  have hsum : (fun x ↦ (lam₁ - lam₂) * p₂ x * v₁ x * v₂ x +
        (s₂ - s₁) * deriv P x * p₂ x * deriv v₁ x * v₂ x) =
      fun x ↦ (lam₁ - lam₂) * (p₂ x * v₁ x * v₂ x) +
        (s₂ - s₁) * deriv P x * p₂ x * deriv v₁ x * v₂ x := by ext x; ring
  have hiA : IntervalIntegrable (fun x ↦ (lam₁ - lam₂) * (p₂ x * v₁ x * v₂ x)) volume 0 (T / 2) :=
    (by fun_prop : Continuous _).intervalIntegrable 0 (T / 2)
  have hiB : IntervalIntegrable (fun x ↦ (s₂ - s₁) * deriv P x * p₂ x * deriv v₁ x * v₂ x)
      volume 0 (T / 2) := (by fun_prop : Continuous _).intervalIntegrable 0 (T / 2)
  rw [hsum, intervalIntegral.integral_add hiA hiB, intervalIntegral.integral_const_mul] at hint0
  have hint_rhs_nn : 0 ≤ ∫ x in (0 : ℝ)..(T / 2),
      (s₂ - s₁) * deriv P x * p₂ x * deriv v₁ x * v₂ x :=
    intervalIntegral.integral_nonneg (half_pos hT).le fun x hx ↦ by
      have h1 : 0 ≤ deriv P x * deriv v₁ x :=
        mul_nonneg_of_nonpos_of_nonpos (deriv_nonpos_of_antitoneOn hT hP1 hP_anti hx) (hv₁' x hx)
      have h2 : 0 ≤ (s₂ - s₁) * (deriv P x * deriv v₁ x) * (p₂ x * v₂ x) :=
        mul_nonneg (mul_nonneg (sub_nonneg.mpr hs) h1) (mul_pos (Real.exp_pos _) (hv₂.pos x)).le
      linarith
  have hint_pos : 0 < ∫ x in (0 : ℝ)..(T / 2), p₂ x * v₁ x * v₂ x :=
    intervalIntegral.intervalIntegral_pos_of_pos_on
      ((by fun_prop : Continuous _).intervalIntegrable 0 (T / 2))
      (fun x _ ↦ mul_pos (mul_pos (Real.exp_pos _) (hv₁.pos x)) (hv₂.pos x)) (half_pos hT)
  change lam₁ ≤ lam₂
  by_contra! hlt
  linarith [mul_pos (sub_pos.mpr hlt) hint_pos]

/-- **Monotonicity under even symmetry (monotone `P`, antitone `R`)**: if `P ∈ C²_T(ℝ)` and
`R ∈ C⁰_T(ℝ)` are even with `P` nondecreasing and `R` nonincreasing on `[0, T/2]`, then
`s ↦ periodicEigenvalue T 1 (s P') R` is nonincreasing on `ℝ`. -/
theorem antitone_periodicEigenvalue_drift_of_monotoneOn_antitoneOn {T : ℝ} (hT : 0 < T)
    {P R : ℝ → ℝ} (hP_cd : ContDiff ℝ 2 P) (hR_cont : Continuous R)
    (hP_per : Function.Periodic P T) (hR_per : Function.Periodic R T)
    (hP_even : ∀ x, P (-x) = P x) (hR_even : ∀ x, R (-x) = R x)
    (hP_mono : MonotoneOn P (Icc 0 (T / 2))) (hR_anti : AntitoneOn R (Icc 0 (T / 2))) :
    Antitone (fun s ↦ periodicEigenvalue T (fun _ ↦ 1) (fun x ↦ s * deriv P x) R) := by
  have hmono := monotone_periodicEigenvalue_drift_of_antitoneOn hT hP_cd.neg hR_cont
    (periodic_neg_fun hP_per) hR_per (fun x ↦ by simp [hP_even x]) hR_even
    (fun x hx y hy hxy ↦ by simpa using hP_mono hx hy hxy) hR_anti
  intro s₁ s₂ hs
  have heq : ∀ s, (fun x ↦ (-s) * deriv (fun y ↦ -P y) x) = fun x ↦ s * deriv P x := fun s ↦ by
    ext x; rw [deriv_neg_fun]; ring
  simpa only [heq] using hmono (neg_le_neg hs)

/-- **Monotonicity under even symmetry (monotone `P`, monotone `R`)**: if `P ∈ C²_T(ℝ)` and
`R ∈ C⁰_T(ℝ)` are even and both nondecreasing on `[0, T/2]`, then
`s ↦ periodicEigenvalue T 1 (s P') R` is nondecreasing on `ℝ`. -/
theorem monotone_periodicEigenvalue_drift_of_monotoneOn {T : ℝ} (hT : 0 < T) {P R : ℝ → ℝ}
    (hP_cd : ContDiff ℝ 2 P) (hR_cont : Continuous R)
    (hP_per : Function.Periodic P T) (hR_per : Function.Periodic R T)
    (hP_even : ∀ x, P (-x) = P x) (hR_even : ∀ x, R (-x) = R x)
    (hP_mono : MonotoneOn P (Icc 0 (T / 2))) (hR_mono : MonotoneOn R (Icc 0 (T / 2))) :
    Monotone (fun s ↦ periodicEigenvalue T (fun _ ↦ 1) (fun x ↦ s * deriv P x) R) := by
  let Q : ℝ → ℝ := fun x ↦ P (x + T / 2)
  let S : ℝ → ℝ := fun x ↦ R (x + T / 2)
  have hQ_cd : ContDiff ℝ 2 Q := hP_cd.comp (contDiff_id.add contDiff_const)
  have hS_cont : Continuous S := hR_cont.comp (continuous_id.add continuous_const)
  have hQ_per : Function.Periodic Q T := fun x ↦ by dsimp only [Q]; rw [add_right_comm, hP_per]
  have hS_per : Function.Periodic S T := fun x ↦ by dsimp only [S]; rw [add_right_comm, hR_per]
  have hQ_even : ∀ x, Q (-x) = Q x := fun x ↦ by
    dsimp only [Q]
    calc P (-x + T / 2) = P (-(x - T / 2)) := by ring_nf
      _ = P (x - T / 2) := hP_even _
      _ = P ((x - T / 2) + T) := (hP_per _).symm
      _ = P (x + T / 2) := by ring_nf
  have hS_even : ∀ x, S (-x) = S x := fun x ↦ by
    dsimp only [S]
    calc R (-x + T / 2) = R (-(x - T / 2)) := by ring_nf
      _ = R (x - T / 2) := hR_even _
      _ = R ((x - T / 2) + T) := (hR_per _).symm
      _ = R (x + T / 2) := by ring_nf
  have hQ_eq : ∀ x, Q x = P (T / 2 - x) := fun x ↦ by
    calc Q x = Q (-x) := (hQ_even x).symm
      _ = P (T / 2 - x) := by dsimp only [Q]; ring_nf
  have hS_eq : ∀ x, S x = R (T / 2 - x) := fun x ↦ by
    calc S x = S (-x) := (hS_even x).symm
      _ = R (T / 2 - x) := by dsimp only [S]; ring_nf
  have hmono := monotone_periodicEigenvalue_drift_of_antitoneOn hT hQ_cd hS_cont hQ_per hS_per
    hQ_even hS_even
    (fun x hx y hy hxy ↦ by
      rw [hQ_eq x, hQ_eq y]
      exact hP_mono ⟨by linarith [hy.2], by linarith [hy.1]⟩
        ⟨by linarith [hx.2], by linarith [hx.1]⟩ (by linarith))
    (fun x hx y hy hxy ↦ by
      rw [hS_eq x, hS_eq y]
      exact hR_mono ⟨by linarith [hy.2], by linarith [hy.1]⟩
        ⟨by linarith [hx.2], by linarith [hx.1]⟩ (by linarith))
  have htr : ∀ s : ℝ, periodicEigenvalue T (fun _ ↦ 1) (fun x ↦ s * deriv Q x) S =
      periodicEigenvalue T (fun _ ↦ 1) (fun x ↦ s * deriv P x) R := fun s ↦ by
    have hdQ_pt : ∀ x, HasDerivAt Q (deriv P (x + T / 2)) x := fun x ↦ by
      simpa [Q, Function.comp_def] using
        (hP_cd.differentiable two_ne_zero (x + T / 2)).hasDerivAt.comp x
          ((hasDerivAt_id x).add_const (T / 2))
    have hdQ : deriv Q = fun x ↦ deriv P (x + T / 2) := funext fun x ↦ (hdQ_pt x).deriv
    rw [hdQ]
    have hdP_cont : Continuous (deriv P) := (contDiff_deriv_of_two hP_cd).continuous
    exact periodicEigenvalue_translate hT continuous_const
      (by fun_prop : Continuous fun x ↦ s * deriv P x) hR_cont
      (fun _ ↦ rfl) (fun x ↦ congrArg (s * ·) (hP_per.deriv x)) hR_per
      (fun _ ↦ zero_lt_one) (T / 2)
  intro s₁ s₂ hs
  change periodicEigenvalue T (fun _ ↦ 1) (fun x ↦ s₁ * deriv P x) R ≤
    periodicEigenvalue T (fun _ ↦ 1) (fun x ↦ s₂ * deriv P x) R
  rw [← htr s₁, ← htr s₂]
  exact hmono hs

/-- **Monotonicity under even symmetry (antitone `P`, monotone `R`)**: if `P ∈ C²_T(ℝ)` and
`R ∈ C⁰_T(ℝ)` are even with `P` nonincreasing and `R` nondecreasing on `[0, T/2]`, then
`s ↦ periodicEigenvalue T 1 (s P') R` is nonincreasing on `ℝ`. -/
theorem antitone_periodicEigenvalue_drift_of_antitoneOn_monotoneOn {T : ℝ} (hT : 0 < T)
    {P R : ℝ → ℝ} (hP_cd : ContDiff ℝ 2 P) (hR_cont : Continuous R)
    (hP_per : Function.Periodic P T) (hR_per : Function.Periodic R T)
    (hP_even : ∀ x, P (-x) = P x) (hR_even : ∀ x, R (-x) = R x)
    (hP_anti : AntitoneOn P (Icc 0 (T / 2))) (hR_mono : MonotoneOn R (Icc 0 (T / 2))) :
    Antitone (fun s ↦ periodicEigenvalue T (fun _ ↦ 1) (fun x ↦ s * deriv P x) R) := by
  have hmono := monotone_periodicEigenvalue_drift_of_monotoneOn hT hP_cd.neg hR_cont
    (periodic_neg_fun hP_per) hR_per (fun x ↦ by simp [hP_even x]) hR_even
    (fun x hx y hy hxy ↦ by simpa using hP_anti hx hy hxy) hR_mono
  intro s₁ s₂ hs
  have heq : ∀ s, (fun x ↦ (-s) * deriv (fun y ↦ -P y) x) = fun x ↦ s * deriv P x := fun s ↦ by
    ext x; rw [deriv_neg_fun]; ring
  simpa only [heq] using hmono (neg_le_neg hs)

end EvenMonotonicity

/-! ### 4. Concrete Positive and Sharpness Witnesses -/

section Witnesses

private lemma cos_two_pi_periodic : Function.Periodic (fun x : ℝ ↦ Real.cos (2 * Real.pi * x)) 1 :=
  fun x ↦ by
    dsimp only; rw [show 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi by ring,
      Real.cos_add_two_pi]

private lemma sin_two_pi_periodic : Function.Periodic (fun x : ℝ ↦ Real.sin (2 * Real.pi * x)) 1 :=
  fun x ↦ by
    dsimp only; rw [show 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi by ring,
      Real.sin_add_two_pi]

/-- Positive witness: for `P x = cos (2 * π * x)` (`T = 1`), the `1`-periodic principal
eigenvalue of `u ↦ u'' + s P' u' + P u` is `Monotone` in `s`. -/
theorem monotone_periodicEigenvalue_cos_witness :
    let P : ℝ → ℝ := fun x ↦ Real.cos (2 * Real.pi * x)
    Monotone (fun s ↦ periodicEigenvalue 1 (fun _ ↦ 1) (fun x ↦ s * deriv P x) P) := by
  intro P
  have hP_cd : ContDiff ℝ 2 P := by dsimp only [P]; fun_prop
  have hP_anti : AntitoneOn P (Icc 0 (1 / 2)) := fun x hx y hy hxy ↦
    Real.antitoneOn_cos
      ⟨mul_nonneg (by positivity) hx.1, by nlinarith [Real.pi_pos, hx.2]⟩
      ⟨mul_nonneg (by positivity) hy.1, by nlinarith [Real.pi_pos, hy.2]⟩
      (mul_le_mul_of_nonneg_left hxy (by positivity))
  exact monotone_periodicEigenvalue_drift_of_antitoneOn one_pos hP_cd hP_cd.continuous
    cos_two_pi_periodic cos_two_pi_periodic (fun x ↦ by simp [P]) (fun x ↦ by simp [P])
    hP_anti hP_anti

/-- Sharpness witness for `periodicEigenvalue_advection_neg_eq`: when `a x = cos (2 * π * x)`
and `b x = sin (2 * π * x)` are not linearly related (`T = 1`), the principal eigenvalues of
`Φ ↦ Φ'' - (b Φ)' + a Φ` and `Ψ ↦ Ψ'' + (b Ψ)' + a Ψ` already differ strictly: the former is
strictly negative while the latter is strictly positive. -/
theorem periodicEigenvalue_advection_neg_sin_cos_witness :
    let b : ℝ → ℝ := fun x ↦ Real.sin (2 * Real.pi * x)
    let a : ℝ → ℝ := fun x ↦ Real.cos (2 * Real.pi * x)
    periodicEigenvalue 1 (fun _ ↦ 1) (fun x ↦ -b x) (fun x ↦ a x - deriv b x) ≠
      periodicEigenvalue 1 (fun _ ↦ 1) b (fun x ↦ a x + deriv b x) := by
  intro b a
  have hb_cd : ContDiff ℝ 1 b := by dsimp only [b]; fun_prop
  have ha_cont : Continuous a := by dsimp only [a]; fun_prop
  have ha_per : Function.Periodic a 1 := cos_two_pi_periodic
  have hb_per : Function.Periodic b 1 := sin_two_pi_periodic
  have hadj1 := periodicEigenvalue_adjoint_unit one_pos hb_cd ha_cont hb_per ha_per
  have hadj2 := periodicEigenvalue_adjoint_unit one_pos hb_cd.neg ha_cont
    (periodic_neg_fun hb_per) ha_per
  have hrhs : periodicEigenvalue 1 (fun _ ↦ 1) b (fun x ↦ a x + deriv b x) =
      periodicEigenvalue 1 (fun _ ↦ 1) (fun x ↦ -b x) a := by
    convert hadj2 using 2
    · ext x; simp
    · ext x; rw [deriv_neg_fun]; ring
  let α : ℝ := 1 / (4 * Real.pi ^ 2)
  let φ : ℝ → ℝ := fun x ↦ Real.exp (α * a x)
  have hφ_cd : ContDiff ℝ 2 φ := by dsimp only [φ, a]; fun_prop
  have hφ_per : Function.Periodic φ 1 := fun x ↦ by dsimp only [φ]; rw [ha_per x]
  have hφ_pos : ∀ x, 0 < φ x := fun x ↦ Real.exp_pos _
  have ha_deriv : ∀ x, HasDerivAt a (-2 * Real.pi * b x) x := fun x ↦ by
    simpa [a, b, mul_comm, mul_assoc] using ((hasDerivAt_id x).const_mul (2 * Real.pi)).cos
  have hb_deriv : ∀ x, HasDerivAt b (2 * Real.pi * a x) x := fun x ↦ by
    simpa [a, b, mul_comm] using ((hasDerivAt_id x).const_mul (2 * Real.pi)).sin
  have hφ_deriv1 : ∀ x, deriv φ x = -(1 / (2 * Real.pi)) * b x * φ x := fun x ↦ by
    have h := ((ha_deriv x).const_mul α).exp
    rw [show deriv φ x = (Real.exp (α * a x) * (α * (-2 * Real.pi * b x))) from h.deriv]
    dsimp only [α, φ]; field_simp [Real.pi_ne_zero]; ring
  have hφ_deriv2 : ∀ x, deriv (deriv φ) x =
      (-a x + (1 / (4 * Real.pi ^ 2)) * b x ^ 2) * φ x := fun x ↦ by
    rw [show deriv φ = (fun y ↦ -(1 / (2 * Real.pi)) * b y) * φ from funext hφ_deriv1]
    have h := ((hb_deriv x).const_mul (-(1 / (2 * Real.pi)))).mul
      ((hφ_cd.differentiable two_ne_zero x).hasDerivAt)
    rw [h.deriv, hφ_deriv1 x]; field_simp [Real.pi_ne_zero]; ring
  let c₁ : ℝ → ℝ := fun x ↦ a x - (1 / (4 * Real.pi ^ 2) - 1 / (2 * Real.pi)) * b x ^ 2
  let c₂ : ℝ → ℝ := fun x ↦ a x - (1 / (4 * Real.pi ^ 2) + 1 / (2 * Real.pi)) * b x ^ 2
  have hc₁_eig : IsPeriodicEllipticEigenpair 1 (fun _ ↦ 1) b c₁ 0 φ := by
    rw [isPeriodicEllipticEigenpair_iff]
    refine ⟨one_pos, hφ_cd, hφ_per, hφ_pos, fun x ↦ ?_⟩
    rw [periodicEllipticOp_apply, hφ_deriv1 x, hφ_deriv2 x]; dsimp only [c₁]; ring
  have hc₂_eig : IsPeriodicEllipticEigenpair 1 (fun _ ↦ 1) (fun x ↦ -b x) c₂ 0 φ := by
    rw [isPeriodicEllipticEigenpair_iff]
    refine ⟨one_pos, hφ_cd, hφ_per, hφ_pos, fun x ↦ ?_⟩
    rw [periodicEllipticOp_apply, hφ_deriv1 x, hφ_deriv2 x]; dsimp only [c₂]; ring
  have hc₁_per : Function.Periodic c₁ 1 := fun x ↦ by
    dsimp only [c₁]; rw [ha_per x, hb_per x]
  have hc₂_per : Function.Periodic c₂ 1 := fun x ↦ by
    dsimp only [c₂]; rw [ha_per x, hb_per x]
  have hk₁0 : periodicEigenvalue 1 (fun _ ↦ 1) b c₁ = 0 :=
    (periodicEigenvalue_eq_of_isPeriodicEllipticEigenpair one_pos continuous_const
      hb_cd.continuous (by dsimp only [c₁]; fun_prop) (fun _ ↦ rfl) sin_two_pi_periodic
      hc₁_per (fun _ ↦ zero_lt_one) hc₁_eig).symm
  have hk₂0 : periodicEigenvalue 1 (fun _ ↦ 1) (fun x ↦ -b x) c₂ = 0 :=
    (periodicEigenvalue_eq_of_isPeriodicEllipticEigenpair one_pos continuous_const
      hb_cd.continuous.neg (by dsimp only [c₂]; fun_prop) (fun _ ↦ rfl)
      (periodic_neg_fun sin_two_pi_periodic) hc₂_per (fun _ ↦ zero_lt_one) hc₂_eig).symm
  have hcoef1 : 1 / (4 * Real.pi ^ 2) - 1 / (2 * Real.pi) < 0 := by
    have : 1 / (4 * Real.pi ^ 2) - 1 / (2 * Real.pi) =
        (1 - 2 * Real.pi) / (4 * Real.pi ^ 2) := by field_simp [Real.pi_ne_zero]; ring
    rw [this]; exact div_neg_of_neg_of_pos (by linarith [Real.two_le_pi]) (by positivity)
  have hcoef2 : 0 < 1 / (4 * Real.pi ^ 2) + 1 / (2 * Real.pi) := by positivity
  have hb_at : b (1 / 4) = 1 := by
    dsimp only [b]; rw [show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have hlt1 : periodicEigenvalue 1 (fun _ ↦ 1) b a < 0 := hk₁0 ▸
    periodicEigenvalue_strict_mono_potential one_pos continuous_const hb_cd.continuous ha_cont
      (by dsimp only [c₁]; fun_prop) (fun _ ↦ rfl) sin_two_pi_periodic cos_two_pi_periodic hc₁_per
      (fun _ ↦ zero_lt_one)
      (fun x ↦ by dsimp only [c₁]; nlinarith [sq_nonneg (b x)])
      ⟨1 / 4, by dsimp only [c₁]; rw [hb_at]; linarith⟩
  have hlt2 : 0 < periodicEigenvalue 1 (fun _ ↦ 1) (fun x ↦ -b x) a := hk₂0 ▸
    periodicEigenvalue_strict_mono_potential one_pos continuous_const hb_cd.continuous.neg
      (by dsimp only [c₂]; fun_prop) ha_cont (fun _ ↦ rfl)
      (periodic_neg_fun sin_two_pi_periodic) hc₂_per cos_two_pi_periodic (fun _ ↦ zero_lt_one)
      (fun x ↦ by dsimp only [c₂]; nlinarith [sq_nonneg (b x)])
      ⟨1 / 4, by dsimp only [c₂]; rw [hb_at]; linarith⟩
  change periodicEigenvalue 1 (fun _ ↦ 1) (fun x ↦ -b x) (fun x ↦ a x - deriv b x) ≠
    periodicEigenvalue 1 (fun _ ↦ 1) b (fun x ↦ a x + deriv b x)
  rw [hadj1, hrhs]
  exact (hlt1.trans hlt2).ne

end Witnesses

end PeriodicElliptic
