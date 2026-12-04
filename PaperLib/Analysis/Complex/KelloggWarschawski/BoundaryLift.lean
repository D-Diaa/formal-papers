/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.KelloggWarschawski.BiLipschitz

import PaperLib.Analysis.Complex.ExteriorHerglotz.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Complex.ContinuousLog.Basic

/-!
# Boundary Correspondence Lift and Closed-Disk Continuous Logarithms

This module provides two foundational ingredients for the Kellogg–Warschawski boundary regularity
theorem on a $C^{1,\alpha}$-smooth Jordan domain $D \subset \mathbb{C}$:
1. Existence of a continuous (and interior-holomorphic) logarithm on `Metric.closedBall 0 1` for
   any nonvanishing continuous-on-closure holomorphic function (`Complex.exists_log_closedBall`).
2. Existence of a globally bi-Lipschitz strictly monotone boundary correspondence lift
   $s : \mathbb{R} \to \mathbb{R}$ satisfying $f(e^{i\theta}) = \gamma(s(\theta))$ and
   $s(\theta + 2\pi) = s(\theta) + \varepsilon \cdot 2\pi$ ($\varepsilon \in \{\pm 1\}$)
   (`Complex.exists_bilipschitz_boundary_lift`).

## Main declarations

* `Complex.exists_log_closedBall`: continuous/holomorphic logarithm on `Metric.closedBall 0 1`.
* `Complex.exists_bilipschitz_boundary_lift`: bi-Lipschitz monotone boundary lift
  $s : \mathbb{R} \to \mathbb{R}$.
-/

@[expose] public section

open Filter Metric Real Set Topology
open scoped Real

namespace Complex

/-! ### Section 1: Elementary Hölder, circle, and continuous-logarithm helpers -/

private lemma exp_I_mul_mem_sphere_kw (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) ∈ sphere (0 : ℂ) 1 := by
  rw [mem_sphere_zero_iff_norm, mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma norm_exp_I_mul_kw (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma continuous_exp_I_mul_kw :
    Continuous (fun θ : ℝ ↦ Complex.exp (Complex.I * (θ : ℂ))) :=
  Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

private lemma hasDerivAt_exp_I_mul_kw (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ)))
      (Complex.I * Complex.exp (Complex.I * (θ : ℂ))) θ := by
  have h1 : HasDerivAt (fun t : ℝ ↦ Complex.I * (t : ℂ)) Complex.I θ := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul Complex.I
  simpa [mul_comm] using h1.cexp

private lemma exp_I_mul_add_int_two_pi (θ : ℝ) (m : ℤ) :
    Complex.exp (Complex.I * ((θ + m * (2 * Real.pi) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (θ : ℂ)) := by
  rw [Complex.ofReal_add, mul_add, Complex.exp_add]
  have h1 : Complex.exp (Complex.I * (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ)) = 1 := by
    rw [show Complex.I * (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) =
      (m : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I m
  rw [h1, mul_one]

private lemma norm_exp_I_sub_le_kw (θ φ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - Complex.exp (Complex.I * (φ : ℂ))‖ ≤ |θ - φ| := by
  have hlip : LipschitzWith 1 (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ))) :=
    lipschitzWith_of_nnNorm_deriv_le (fun t ↦ (hasDerivAt_exp_I_mul_kw t).differentiableAt)
      fun t ↦ by
        rw [(hasDerivAt_exp_I_mul_kw t).deriv, ← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one,
          norm_mul, Complex.norm_I, one_mul, norm_exp_I_mul_kw]
  simpa [dist_eq_norm, Real.dist_eq] using hlip.dist_le_mul θ φ

private lemma two_div_pi_mul_abs_le_norm_exp_sub_kw {θ φ : ℝ} (h : |θ - φ| ≤ Real.pi) :
    (2 / Real.pi) * |θ - φ| ≤
      ‖Complex.exp (Complex.I * (θ : ℂ)) - Complex.exp (Complex.I * (φ : ℂ))‖ := by
  have hfac : Complex.exp (Complex.I * (θ : ℂ)) - Complex.exp (Complex.I * (φ : ℂ)) =
      Complex.exp (Complex.I * (φ : ℂ)) *
        (Complex.exp (Complex.I * ((θ - φ : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [hfac, norm_mul, norm_exp_I_mul_kw, one_mul]
  exact two_div_pi_mul_abs_le_norm_exp_sub_one h

private lemma exists_shift_abs_le_pi (θ φ : ℝ) :
    ∃ m : ℤ, |θ - (φ + m * (2 * Real.pi))| ≤ Real.pi := by
  let m : ℤ := ⌊(θ - φ) / (2 * Real.pi) + 1 / 2⌋
  refine ⟨m, abs_le.mpr ⟨?_, ?_⟩⟩
  · have h2 : ((m : ℝ) - 1 / 2) * (2 * Real.pi) ≤ θ - φ := by
      have := mul_le_mul_of_nonneg_right (show (m : ℝ) - 1 / 2 ≤ (θ - φ) / (2 * Real.pi) by
        linarith [Int.floor_le ((θ - φ) / (2 * Real.pi) + 1 / 2)]) Real.two_pi_pos.le
      rwa [div_mul_cancel₀ _ Real.two_pi_pos.ne'] at this
    linarith
  · have h1 := Int.lt_floor_add_one ((θ - φ) / (2 * Real.pi) + 1 / 2)
    have h2 : θ - φ ≤ ((m : ℝ) + 1 / 2) * (2 * Real.pi) := by
      have := mul_le_mul_of_nonneg_right (show (θ - φ) / (2 * Real.pi) ≤ (m : ℝ) + 1 / 2 by
        linarith) Real.two_pi_pos.le
      rwa [div_mul_cancel₀ _ Real.two_pi_pos.ne'] at this
    linarith

private lemma exists_exp_I_eq_kw {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) :
    ∃ θ : ℝ, Complex.exp (Complex.I * (θ : ℂ)) = ζ := by
  rw [mem_sphere_zero_iff_norm] at hζ
  refine ⟨Complex.arg ζ, ?_⟩
  rw [mul_comm]
  have h := Complex.norm_mul_exp_arg_mul_I ζ
  rwa [hζ, Complex.ofReal_one, one_mul] at h

/-- If `‖w - 1‖ ≤ 1 / 2`, then `w ∈ Complex.slitPlane` and `‖Complex.log w‖ ≤ 2 * ‖w - 1‖`. -/
lemma norm_log_le_two_mul_norm_sub_one {w : ℂ} (hw : ‖w - 1‖ ≤ 1 / 2) :
    w ∈ Complex.slitPlane ∧ ‖Complex.log w‖ ≤ 2 * ‖w - 1‖ := by
  have hslit : w ∈ Complex.slitPlane := by
    left
    have h1 := (neg_le_abs _).trans (Complex.abs_re_le_norm (w - 1))
    simp only [sub_re, one_re] at h1
    linarith
  refine ⟨hslit, ?_⟩
  -- MVT for `t ↦ Complex.log (1 + t * (w - 1))` on `[0, 1]`, where `‖1 + t * (w - 1)‖ ≥ 1 / 2`!
  let γ : ℝ → ℂ := fun t ↦ 1 + (t : ℂ) * (w - 1)
  have hγ_norm : ∀ t ∈ Icc (0 : ℝ) 1, 1 / 2 ≤ ‖γ t‖ ∧ γ t ∈ Complex.slitPlane := fun t ht ↦ by
    have hsub : ‖γ t - 1‖ ≤ 1 / 2 := by
      rw [show γ t - 1 = (t : ℂ) * (w - 1) by simp [γ], norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hw
    have hre : 1 / 2 ≤ (γ t).re := by
      have h1 := (neg_le_abs _).trans (Complex.abs_re_le_norm (γ t - 1))
      simp only [sub_re, one_re] at h1; linarith
    exact ⟨hre.trans ((le_abs_self _).trans (Complex.abs_re_le_norm (γ t))), Or.inl (by linarith)⟩
  have hγ_d : ∀ t : ℝ, HasDerivAt γ (w - 1) t := fun t ↦ by
    simpa [γ] using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (w - 1)).const_add 1
  have hcomp_d : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ Complex.log (γ s)) ((γ t)⁻¹ * (w - 1)) t := fun t ht ↦ by
    have hlog := Complex.hasDerivAt_log (hγ_norm t ht).2
    have hc := hlog.scomp t (hγ_d t)
    simpa [Function.comp_def, smul_eq_mul, mul_comm] using hc
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s : ℝ ↦ Complex.log (γ s)) (f' := fun t ↦ (γ t)⁻¹ * (w - 1))
    (s := Icc (0 : ℝ) 1) (C := 2 * ‖w - 1‖)
    (fun t ht ↦ (hcomp_d t ht).hasDerivWithinAt)
    (fun t ht ↦ by
      rw [norm_mul, norm_inv]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [inv_le_comm₀ (by linarith [(hγ_norm t ht).1]) (by norm_num)]
      linarith [(hγ_norm t ht).1])
    (convex_Icc 0 1) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hγ0 : γ 0 = 1 := by simp [γ]
  have hγ1 : γ 1 = w := by simp [γ]
  simpa [hγ0, hγ1, Complex.log_one] using hmv

/-- Any continuous function `Φ : closedBall 0 1 → ℂ` that never vanishes on `closedBall 0 1`
admits a continuous logarithm `L` on `closedBall 0 1` (and if `Φ` is holomorphic on `ball 0 1`,
then `L` is holomorphic on `ball 0 1`). -/
lemma exists_log_closedBall {Φ : ℂ → ℂ}
    (hΦc : ContinuousOn Φ (closedBall (0 : ℂ) 1))
    (hΦd : DifferentiableOn ℂ Φ (ball (0 : ℂ) 1))
    (hΦ0 : ∀ z ∈ closedBall (0 : ℂ) 1, Φ z ≠ 0) :
    ∃ L : ℂ → ℂ, ContinuousOn L (closedBall (0 : ℂ) 1) ∧
      DifferentiableOn ℂ L (ball (0 : ℂ) 1) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, Complex.exp (L z) = Φ z := by
  have hcomp : IsCompact (closedBall (0 : ℂ) 1) := isCompact_closedBall 0 1
  have hpos_inf : ∃ m > 0, ∀ z ∈ closedBall (0 : ℂ) 1, m ≤ ‖Φ z‖ := by
    obtain ⟨z₀, hz₀, hmin⟩ := hcomp.exists_isMinOn (nonempty_closedBall.mpr zero_le_one) hΦc.norm
    exact ⟨‖Φ z₀‖, norm_pos_iff.mpr (hΦ0 z₀ hz₀), fun z hz ↦ hmin hz⟩
  obtain ⟨m, hm_pos, hm_le⟩ := hpos_inf
  have hunif := hcomp.uniformContinuousOn_of_continuous hΦc
  rw [Metric.uniformContinuousOn_iff] at hunif
  obtain ⟨δ, hδ_pos, hδ⟩ := hunif (m / 2) (half_pos hm_pos)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hN_pos : 0 < N := by
    by_contra h0; push Not at h0
    have hN0 : N = 0 := Nat.eq_zero_of_le_zero h0
    rw [hN0, Nat.cast_zero] at hN; linarith [show (0 : ℝ) < 1 / δ by positivity]
  have hstep : (1 : ℝ) / (N : ℝ) < δ := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hN_pos)]
    have := mul_lt_mul_of_pos_right hN hδ_pos
    rw [div_mul_cancel₀ _ hδ_pos.ne'] at this
    linarith
  let r : ℕ → ℝ := fun k ↦ (k : ℝ) / (N : ℝ)
  have hr_mem : ∀ k ≤ N, ∀ z ∈ closedBall (0 : ℂ) 1, (r k : ℂ) * z ∈ closedBall (0 : ℂ) 1 := by
    intro k hk z hz
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg N))]
    have hr1 : r k ≤ 1 := (div_le_one (Nat.cast_pos.mpr hN_pos)).mpr (Nat.cast_le.mpr hk)
    exact (mul_le_of_le_one_left (norm_nonneg z) hr1).trans (mem_closedBall_zero_iff.mp hz)
  have hslit : ∀ k < N, ∀ z ∈ closedBall (0 : ℂ) 1,
      Φ ((r (k + 1) : ℂ) * z) / Φ ((r k : ℂ) * z) ∈ Complex.slitPlane := by
    intro k hk z hz
    have hdist : dist ((r (k + 1) : ℂ) * z) ((r k : ℂ) * z) < δ := by
      rw [dist_eq_norm, show (r (k + 1) : ℂ) * z - (r k : ℂ) * z =
        ((1 / (N : ℝ) : ℝ) : ℂ) * z by dsimp [r]; push_cast; ring,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact (mul_le_of_le_one_right (by positivity) (mem_closedBall_zero_iff.mp hz)).trans_lt hstep
    have hdiff := hδ _ (hr_mem (k + 1) (Nat.succ_le_of_lt hk) z hz) _
      (hr_mem k hk.le z hz) hdist
    have hden_ge : m ≤ ‖Φ ((r k : ℂ) * z)‖ := hm_le _ (hr_mem k hk.le z hz)
    have hden_ne : Φ ((r k : ℂ) * z) ≠ 0 := hΦ0 _ (hr_mem k hk.le z hz)
    have hnorm_sub : ‖Φ ((r (k + 1) : ℂ) * z) / Φ ((r k : ℂ) * z) - 1‖ < 1 := by
      have heq : Φ ((r (k + 1) : ℂ) * z) / Φ ((r k : ℂ) * z) - 1 =
          (Φ ((r (k + 1) : ℂ) * z) - Φ ((r k : ℂ) * z)) / Φ ((r k : ℂ) * z) := by
        rw [div_sub_one hden_ne]
      rw [heq, norm_div, div_lt_one (lt_of_lt_of_le hm_pos hden_ge)]
      rw [dist_eq_norm] at hdiff; linarith
    refine Or.inl ?_
    have h1 := (neg_le_abs _).trans
      (Complex.abs_re_le_norm (Φ ((r (k + 1) : ℂ) * z) / Φ ((r k : ℂ) * z) - 1))
    simp only [sub_re, one_re] at h1
    linarith
  let L : ℂ → ℂ := fun z ↦ Complex.log (Φ 0) +
    ∑ k ∈ Finset.range N, Complex.log (Φ ((r (k + 1) : ℂ) * z) / Φ ((r k : ℂ) * z))
  have hLc : ContinuousOn L (closedBall (0 : ℂ) 1) := by
    have hsum : ∀ (S : Finset ℕ), (∀ k ∈ S, k < N) →
        ContinuousOn (fun z ↦ ∑ k ∈ S,
          Complex.log (Φ ((r (k + 1) : ℂ) * z) / Φ ((r k : ℂ) * z))) (closedBall (0 : ℂ) 1) := by
      intro S hS
      induction S using Finset.induction_on with
      | empty => simpa using continuousOn_const
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        have halt : a < N := hS a (Finset.mem_insert_self a s)
        have hnum : ContinuousOn (fun z ↦ Φ ((r (a + 1) : ℂ) * z)) (closedBall (0 : ℂ) 1) :=
          hΦc.comp (continuous_const.mul continuous_id).continuousOn
            (fun z hz ↦ hr_mem (a + 1) (Nat.succ_le_of_lt halt) z hz)
        have hden : ContinuousOn (fun z ↦ Φ ((r a : ℂ) * z)) (closedBall (0 : ℂ) 1) :=
          hΦc.comp (continuous_const.mul continuous_id).continuousOn
            (fun z hz ↦ hr_mem a halt.le z hz)
        exact ((hnum.div hden fun z hz ↦ hΦ0 _ (hr_mem a halt.le z hz)).clog
          fun z hz ↦ hslit a halt z hz).add
            (ih fun k hk ↦ hS k (Finset.mem_insert_of_mem hk))
    exact continuousOn_const.add (hsum (Finset.range N) fun k hk ↦ Finset.mem_range.mp hk)
  have hLexp : ∀ z ∈ closedBall (0 : ℂ) 1, Complex.exp (L z) = Φ z := by
    intro z hz
    have htel : ∀ M ≤ N, Complex.exp (Complex.log (Φ 0) +
        ∑ k ∈ Finset.range M, Complex.log (Φ ((r (k + 1) : ℂ) * z) / Φ ((r k : ℂ) * z))) =
        Φ ((r M : ℂ) * z) := by
      intro M hM
      induction M with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty, add_zero, r, Nat.cast_zero, zero_div,
          Complex.ofReal_zero, zero_mul]
        exact Complex.exp_log (hΦ0 0 (mem_closedBall_self zero_le_one))
      | succ k ih =>
        rw [Finset.sum_range_succ, ← add_assoc, Complex.exp_add, ih (Nat.le_of_succ_le hM)]
        have hdiv_ne : Φ ((r (k + 1) : ℂ) * z) / Φ ((r k : ℂ) * z) ≠ 0 :=
          Complex.slitPlane_ne_zero (hslit k hM z hz)
        rw [Complex.exp_log hdiv_ne,
          mul_div_cancel₀ _ (hΦ0 _ (hr_mem k (Nat.le_of_succ_le hM) z hz))]
    have hN1 : r N = 1 := div_self (Nat.cast_ne_zero.mpr hN_pos.ne')
    simpa [L, hN1] using htel N le_rfl
  have hLd : DifferentiableOn ℂ L (ball (0 : ℂ) 1) := by
    have hsc : IsSimplyConnected (ball (0 : ℂ) 1) :=
      have : ContractibleSpace (ball (0 : ℂ) 1) :=
        Convex.contractibleSpace (convex_ball 0 1) (nonempty_ball.mpr zero_lt_one)
      SimplyConnectedSpace.ofContractible _
    obtain ⟨L₀, hL₀d, hL₀exp⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp hsc isOpen_ball hΦd
      (by rintro ⟨z, hz, h0⟩; exact hΦ0 z (ball_subset_closedBall hz) h0)
    have hdiff_exp : ∀ z ∈ ball (0 : ℂ) 1, Complex.exp (L z - L₀ z) = 1 := fun z hz ↦ by
      have hL₀z : Complex.exp (L₀ z) = Φ z := hL₀exp hz
      rw [Complex.exp_sub, hLexp z (ball_subset_closedBall hz), hL₀z,
        div_self (hΦ0 z (ball_subset_closedBall hz))]
    have hconst : ∀ z ∈ ball (0 : ℂ) 1, L z - L₀ z = L 0 - L₀ 0 := fun z hz ↦
      TauCeti.eq_of_isPreconnected_of_forall_exp_eq_one
        ((convex_ball (0 : ℂ) 1).isPreconnected.image (L - L₀)
          ((hLc.mono ball_subset_closedBall).sub hL₀d.continuousOn))
        (by rintro _ ⟨w, hw, rfl⟩; exact hdiff_exp w hw)
        ⟨z, hz, rfl⟩ ⟨0, mem_ball_self zero_lt_one, rfl⟩
    refine (hL₀d.add (differentiableOn_const (L 0 - L₀ 0))).congr fun z hz ↦ ?_
    have h1 := hconst z hz
    change L z = L₀ z + (L 0 - L₀ 0)
    linear_combination h1
  exact ⟨L, hLc, hLd, hLexp⟩

/-! ### Section 2: Bi-Lipschitz boundary correspondence lift `s : ℝ → ℝ` -/

private lemma periodic_deriv_kw {γ : ℝ → ℂ} {T : ℝ} (hper : Function.Periodic γ T) :
    Function.Periodic (deriv γ) T := fun x ↦ by
  have hfun : (fun s ↦ γ (s + T)) = γ := funext hper
  simpa [hfun] using (deriv_comp_add_const γ T x).symm

/-- For a regular `2π`-periodic `C¹` Jordan parametrization `γ : ℝ → ℂ`, `γ` is bi-Lipschitz
against circle distance `‖exp (I * s) - exp (I * t)‖`. -/
private lemma curve_bilipschitz_circle {γ : ℝ → ℂ}
    (hper : Function.Periodic γ (2 * Real.pi)) (hcd : ContDiff ℝ 1 γ)
    (hreg : ∀ t : ℝ, deriv γ t ≠ 0) (hinj : InjOn γ (Ico 0 (2 * Real.pi))) :
    ∃ c > 0, ∃ C > 0, ∀ s t : ℝ,
      c * ‖Complex.exp (Complex.I * (s : ℂ)) - Complex.exp (Complex.I * (t : ℂ))‖ ≤
        ‖γ s - γ t‖ ∧
      ‖γ s - γ t‖ ≤
        C * ‖Complex.exp (Complex.I * (s : ℂ)) - Complex.exp (Complex.I * (t : ℂ))‖ := by
  have hγ_diff : Differentiable ℝ γ := (contDiff_one_iff_deriv.mp hcd).1
  have hγ'_cont : Continuous (deriv γ) := (contDiff_one_iff_deriv.mp hcd).2
  have hper' : Function.Periodic (deriv γ) (2 * Real.pi) := periodic_deriv_kw hper
  have hmod : ∀ t : ℝ, ∃ m : ℤ, t - m * (2 * Real.pi) ∈ Ico 0 (2 * Real.pi) := fun t ↦ by
    let m : ℤ := ⌊t / (2 * Real.pi)⌋
    refine ⟨m, ?_, ?_⟩
    · have := (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le (t / (2 * Real.pi))); linarith
    · have := (div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one (t / (2 * Real.pi))); linarith
  have hper_int : ∀ (g : ℝ → ℂ), Function.Periodic g (2 * Real.pi) → ∀ (t : ℝ) (m : ℤ),
      g (t + m * (2 * Real.pi)) = g t := fun g hg t m ↦ by
    simpa [mul_comm] using hg.int_mul m t
  obtain ⟨M, hM_pos, hM_ge⟩ : ∃ M > 0, ∀ t : ℝ, ‖deriv γ t‖ ≤ M := by
    obtain ⟨t₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr Real.two_pi_pos.le) hγ'_cont.norm.continuousOn
    refine ⟨‖deriv γ t₀‖ + 1, by positivity, fun t ↦ ?_⟩
    obtain ⟨m, hm⟩ := hmod t
    have hpt : deriv γ t = deriv γ (t - m * (2 * Real.pi)) := by
      simpa [sub_eq_add_neg, mul_comm] using (hper'.int_mul (-m) t).symm
    rw [hpt]; exact (hmax ⟨hm.1, hm.2.le⟩).trans (by linarith)
  obtain ⟨m_lo, hm_pos, hm_le⟩ : ∃ m > 0, ∀ t : ℝ, m ≤ ‖deriv γ t‖ := by
    obtain ⟨t₀, _, hmin⟩ := isCompact_Icc.exists_isMinOn
      (nonempty_Icc.mpr Real.two_pi_pos.le) hγ'_cont.norm.continuousOn
    refine ⟨‖deriv γ t₀‖, norm_pos_iff.mpr (hreg t₀), fun t ↦ ?_⟩
    obtain ⟨m, hm⟩ := hmod t
    have hpt : deriv γ t = deriv γ (t - m * (2 * Real.pi)) := by
      simpa [sub_eq_add_neg, mul_comm] using (hper'.int_mul (-m) t).symm
    rw [hpt]; exact hmin ⟨hm.1, hm.2.le⟩
  have hupper : ∀ s t : ℝ,
      ‖γ s - γ t‖ ≤ ((Real.pi / 2) * M) *
        ‖Complex.exp (Complex.I * (s : ℂ)) - Complex.exp (Complex.I * (t : ℂ))‖ := fun s t ↦ by
    obtain ⟨m, hm⟩ := exists_shift_abs_le_pi s t
    have ht_eq : γ t = γ (t + m * (2 * Real.pi)) := (hper_int γ hper t m).symm
    have hexp_eq : Complex.exp (Complex.I * (t : ℂ)) =
        Complex.exp (Complex.I * ((t + m * (2 * Real.pi) : ℝ) : ℂ)) :=
      (exp_I_mul_add_int_two_pi t m).symm
    rw [ht_eq, hexp_eq]
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (f := γ) (s := univ)
      (fun x _ ↦ hγ_diff x) (fun x _ ↦ hM_ge x) convex_univ (mem_univ (t + m * (2 * Real.pi)))
      (mem_univ s)
    rw [Real.norm_eq_abs] at hmv
    have hcirc := two_div_pi_mul_abs_le_norm_exp_sub_kw hm
    have h1 : |s - (t + m * (2 * Real.pi))| ≤
        (Real.pi / 2) * ‖Complex.exp (Complex.I * (s : ℂ)) -
          Complex.exp (Complex.I * ((t + m * (2 * Real.pi) : ℝ) : ℂ))‖ := by
      have := mul_le_mul_of_nonneg_left hcirc (show (0 : ℝ) ≤ Real.pi / 2 by positivity)
      rwa [← mul_assoc, show Real.pi / 2 * (2 / Real.pi) = 1 by field_simp [Real.pi_pos.ne'],
        one_mul] at this
    calc ‖γ s - γ (t + m * (2 * Real.pi))‖ ≤ M * |s - (t + m * (2 * Real.pi))| := hmv
      _ ≤ M * ((Real.pi / 2) * ‖Complex.exp (Complex.I * (s : ℂ)) -
            Complex.exp (Complex.I * ((t + m * (2 * Real.pi) : ℝ) : ℂ))‖) :=
          mul_le_mul_of_nonneg_left h1 hM_pos.le
      _ = (Real.pi / 2) * M * ‖Complex.exp (Complex.I * (s : ℂ)) -
            Complex.exp (Complex.I * ((t + m * (2 * Real.pi) : ℝ) : ℂ))‖ := by ring
  have hunif' :=
    (isCompact_Icc (a := -2 * Real.pi) (b := 4 * Real.pi)).uniformContinuousOn_of_continuous
      hγ'_cont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hunif'
  obtain ⟨δ, hδ_pos, hδ⟩ := hunif' (m_lo / 2) (half_pos hm_pos)
  let δ₀ : ℝ := min (δ / 2) (Real.pi / 2)
  have hδ₀_pos : 0 < δ₀ := lt_min (half_pos hδ_pos) (by positivity)
  have hloc_lo : ∀ s t : ℝ, |s - t| ≤ δ₀ → (m_lo / 2) * |s - t| ≤ ‖γ s - γ t‖ := by
    intro s t hst
    obtain ⟨m, hm⟩ := hmod t
    let s' := s - m * (2 * Real.pi)
    let t' := t - m * (2 * Real.pi)
    have hs'_eq : γ s' = γ s := by
      simpa [s', sub_eq_add_neg, mul_comm] using hper.int_mul (-m) s
    have ht'_eq : γ t' = γ t := by
      simpa [t', sub_eq_add_neg, mul_comm] using hper.int_mul (-m) t
    have hdiff_eq : s' - t' = s - t := by dsimp [s', t']; ring
    rw [← hs'_eq, ← ht'_eq, ← hdiff_eq]
    have ht'_mem : t' ∈ Icc (-2 * Real.pi) (4 * Real.pi) :=
      ⟨by linarith [hm.1, Real.pi_pos], by linarith [hm.2, Real.pi_pos]⟩
    have hst'_le : |s' - t'| ≤ δ₀ := by rwa [hdiff_eq]
    have hδ₀_pi : δ₀ ≤ Real.pi / 2 := min_le_right _ _
    have hδ₀_δ : δ₀ ≤ δ / 2 := min_le_left _ _
    let g : ℝ → ℂ := fun x ↦ γ x - ((x : ℂ) * deriv γ t')
    have hg_d : ∀ x : ℝ, HasDerivAt g (deriv γ x - deriv γ t') x := fun x ↦
      (hγ_diff x).hasDerivAt.sub
        (by simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).mul_const (deriv γ t'))
    have hbound : ∀ x ∈ segment ℝ t' s', ‖deriv g x‖ ≤ m_lo / 2 := fun x hx ↦ by
      rw [(hg_d x).deriv]
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hx
      have hx_dist : |a • t' + b • s' - t'| ≤ δ₀ := by
        have : a • t' + b • s' - t' = b * (s' - t') := by
          simp only [smul_eq_mul]; rw [show a = 1 - b by linarith]; ring
        rw [this, abs_mul, abs_of_nonneg hb]
        exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans hst'_le
      have hx_mem : a • t' + b • s' ∈ Icc (-2 * Real.pi) (4 * Real.pi) := by
        have := abs_le.mp hx_dist
        exact ⟨by linarith [hm.1, Real.pi_pos], by linarith [hm.2, Real.pi_pos]⟩
      have hdist_lt : dist (a • t' + b • s') t' < δ := by rw [Real.dist_eq]; linarith
      simpa [dist_eq_norm] using (hδ _ hx_mem _ ht'_mem hdist_lt).le
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (f := g) (s := segment ℝ t' s')
      (fun x _ ↦ (hg_d x).differentiableAt) hbound (convex_segment t' s')
      (left_mem_segment ℝ t' s') (right_mem_segment ℝ t' s')
    have hgs : g s' - g t' = (γ s' - γ t') - ((s' - t' : ℝ) : ℂ) * deriv γ t' := by
      dsimp [g]; push_cast; ring
    rw [hgs, Real.norm_eq_abs] at hmv
    have hrev := norm_sub_norm_le (((s' - t' : ℝ) : ℂ) * deriv γ t') (γ s' - γ t')
    rw [norm_sub_rev (((s' - t' : ℝ) : ℂ) * deriv γ t') (γ s' - γ t'), norm_mul,
      Complex.norm_real, Real.norm_eq_abs] at hrev
    have hge : m_lo * |s' - t'| ≤ |s' - t'| * ‖deriv γ t'‖ := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hm_le t') (abs_nonneg _)
    linarith
  let K_far : Set (ℝ × ℝ) :=
    {p ∈ Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (-Real.pi) (3 * Real.pi) |
      δ₀ ≤ |p.1 - p.2| ∧ |p.1 - p.2| ≤ Real.pi}
  have hK_comp : IsCompact K_far := by
    refine (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset ?_ (fun _ h ↦ h.1)
    exact (isClosed_Icc.prod isClosed_Icc).inter
      ((isClosed_le continuous_const
          (continuous_abs.comp (continuous_fst.sub continuous_snd))).inter
        (isClosed_le (continuous_abs.comp (continuous_fst.sub continuous_snd)) continuous_const))
  have hK_pos : ∃ c₁ > 0, ∀ p ∈ K_far, c₁ ≤ ‖γ p.1 - γ p.2‖ := by
    by_cases hne : K_far.Nonempty
    · have hcont : Continuous (fun p : ℝ × ℝ ↦ ‖γ p.1 - γ p.2‖) :=
        ((hcd.continuous.comp continuous_fst).sub (hcd.continuous.comp continuous_snd)).norm
      obtain ⟨p₀, hp₀, hmin⟩ := hK_comp.exists_isMinOn hne hcont.continuousOn
      have hne0 : γ p₀.1 ≠ γ p₀.2 := by
        intro heq
        obtain ⟨m₁, hm₁⟩ := hmod p₀.1
        obtain ⟨m₂, hm₂⟩ := hmod p₀.2
        have h1 : γ (p₀.1 - m₁ * (2 * Real.pi)) = γ (p₀.2 - m₂ * (2 * Real.pi)) := by
          have ha : γ (p₀.1 - m₁ * (2 * Real.pi)) = γ p₀.1 := by
            simpa [sub_eq_add_neg, mul_comm] using hper.int_mul (-m₁) p₀.1
          have hb : γ (p₀.2 - m₂ * (2 * Real.pi)) = γ p₀.2 := by
            simpa [sub_eq_add_neg, mul_comm] using hper.int_mul (-m₂) p₀.2
          rw [ha, hb, heq]
        have heq_red := hinj hm₁ hm₂ h1
        have hdiff : p₀.1 - p₀.2 = ((m₁ - m₂ : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; linarith
        have habs_int : |((m₁ - m₂ : ℤ) : ℝ)| * (2 * Real.pi) ≤ Real.pi := by
          have := hp₀.2.2
          rw [hdiff, abs_mul, abs_of_pos Real.two_pi_pos] at this; exact this
        have hm12 : m₁ - m₂ = 0 := by
          by_contra hnz
          have h1le : (1 : ℝ) ≤ |((m₁ - m₂ : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hnz
          nlinarith [Real.pi_pos]
        have h0 : p₀.1 - p₀.2 = 0 := by rw [hdiff, hm12, Int.cast_zero, zero_mul]
        have := hp₀.2.1; rw [h0, abs_zero] at this; linarith
      exact ⟨‖γ p₀.1 - γ p₀.2‖, norm_pos_iff.mpr (sub_ne_zero.mpr hne0), fun p hp ↦ hmin hp⟩
    · exact ⟨1, one_pos, fun p hp ↦ (hne ⟨p, hp⟩).elim⟩
  obtain ⟨c₁, hc₁_pos, hc₁⟩ := hK_pos
  let c_lo : ℝ := min (m_lo / 2) (c₁ / Real.pi)
  have hc_lo_pos : 0 < c_lo := lt_min (half_pos hm_pos) (div_pos hc₁_pos Real.pi_pos)
  refine ⟨c_lo, hc_lo_pos, (Real.pi / 2) * M, by positivity, fun s t ↦ ⟨?_, hupper s t⟩⟩
  obtain ⟨m, hm⟩ := exists_shift_abs_le_pi s t
  let t₁ := t + m * (2 * Real.pi)
  have ht₁_eq : γ t = γ t₁ := (hper_int γ hper t m).symm
  have hexp_eq : Complex.exp (Complex.I * (t : ℂ)) = Complex.exp (Complex.I * (t₁ : ℂ)) :=
    (exp_I_mul_add_int_two_pi t m).symm
  rw [ht₁_eq, hexp_eq]
  have hnorm_le : ‖Complex.exp (Complex.I * (s : ℂ)) - Complex.exp (Complex.I * (t₁ : ℂ))‖ ≤
      |s - t₁| := norm_exp_I_sub_le_kw s t₁
  by_cases hsmall : |s - t₁| ≤ δ₀
  · calc c_lo * ‖Complex.exp (Complex.I * (s : ℂ)) - Complex.exp (Complex.I * (t₁ : ℂ))‖
        ≤ (m_lo / 2) * |s - t₁| :=
          mul_le_mul (min_le_left _ _) hnorm_le (norm_nonneg _) (by positivity)
      _ ≤ ‖γ s - γ t₁‖ := hloc_lo s t₁ hsmall
  · push Not at hsmall
    obtain ⟨q, hq⟩ := hmod s
    let s' := s - q * (2 * Real.pi)
    let t' := t₁ - q * (2 * Real.pi)
    have hdiff_eq : s' - t' = s - t₁ := by dsimp [s', t']; ring
    have hs'_eq : γ s' = γ s := by simpa [s', sub_eq_add_neg, mul_comm] using hper.int_mul (-q) s
    have ht'_eq : γ t' = γ t₁ := by simpa [t', sub_eq_add_neg, mul_comm] using hper.int_mul (-q) t₁
    have hp_mem : (s', t') ∈ K_far := by
      refine ⟨⟨⟨hq.1, hq.2.le⟩, ?_, ?_⟩, by rw [hdiff_eq]; exact hsmall.le, by rwa [hdiff_eq]⟩
      · linarith [(abs_le.mp hm).2, hq.1]
      · linarith [(abs_le.mp hm).1, hq.2]
    have hge : c₁ ≤ ‖γ s - γ t₁‖ := by rw [← hs'_eq, ← ht'_eq]; exact hc₁ (s', t') hp_mem
    have hle_pi : ‖Complex.exp (Complex.I * (s : ℂ)) - Complex.exp (Complex.I * (t₁ : ℂ))‖ ≤
        Real.pi := hnorm_le.trans hm
    calc c_lo * ‖Complex.exp (Complex.I * (s : ℂ)) - Complex.exp (Complex.I * (t₁ : ℂ))‖
        ≤ (c₁ / Real.pi) * Real.pi :=
          mul_le_mul (min_le_right _ _) hle_pi (norm_nonneg _) (by positivity)
      _ = c₁ := div_mul_cancel₀ _ Real.pi_pos.ne'
      _ ≤ ‖γ s - γ t₁‖ := hge

/-- Lifting a circle homeomorphism `f (exp (I * θ)) = γ (s θ)` to a globally bi-Lipschitz strictly
monotone map `s : ℝ → ℝ` with `s (θ + 2π) = s θ + ε * 2π` (`ε ∈ {1, -1}`). -/
theorem exists_bilipschitz_boundary_lift {α : ℝ} {D : Set ℂ} {f : ℂ → ℂ} {γ : ℝ → ℂ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hD : IsCkHolderJordanDomain 1 α D)
    (hfc : ContinuousOn f (closedBall (0 : ℂ) 1)) (hfd : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hfbij : BijOn f (ball (0 : ℂ) 1) D) (hf_inj : InjOn f (closedBall (0 : ℂ) 1))
    (hper : Function.Periodic γ (2 * Real.pi)) (hcd : ContDiff ℝ 1 γ)
    (hreg : ∀ t : ℝ, deriv γ t ≠ 0) (hinj : InjOn γ (Ico 0 (2 * Real.pi)))
    (hrange : range γ = frontier D) :
    ∃ (s : ℝ → ℝ) (ε : ℝ), (ε = 1 ∨ ε = -1) ∧
      (∀ θ : ℝ, f (Complex.exp (Complex.I * (θ : ℂ))) = γ (s θ)) ∧
      (∀ θ : ℝ, s (θ + 2 * Real.pi) = s θ + ε * (2 * Real.pi)) ∧
      (∃ c > 0, ∃ C > 0, ∀ θ₁ θ₂ : ℝ,
        c * |θ₁ - θ₂| ≤ |s θ₁ - s θ₂| ∧ |s θ₁ - s θ₂| ≤ C * |θ₁ - θ₂|) ∧
      (∀ θ₁ θ₂ : ℝ, θ₁ < θ₂ → 0 < ε * (s θ₂ - s θ₁)) := by
  have hcl_ball : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball 0 one_ne_zero
  have hfr_ball : frontier (ball (0 : ℂ) 1) = sphere 0 1 := frontier_ball 0 one_ne_zero
  have hfbij_fr : BijOn f (sphere (0 : ℂ) 1) (frontier D) := by
    have himg := TauCeti.image_frontier_eq_frontier_image isOpen_ball isBounded_ball hfd
      hfbij.injOn (by rwa [hcl_ball]) (fun _ _ ↦ rfl)
    rw [hfr_ball, hfbij.image_eq] at himg
    exact ⟨fun z hz ↦ by rw [← himg]; exact mem_image_of_mem f hz,
      hf_inj.mono sphere_subset_closedBall, fun w hw ↦ by rwa [← himg] at hw⟩
  obtain ⟨cf, hcf_pos, Cf, hCf_pos, hfbilip⟩ :=
    exists_bilipschitz_of_isCkHolderJordanDomain hα0 hα1 hD hfc hfd hfbij hf_inj
  obtain ⟨cγ, hcγ_pos, Cγ, hCγ_pos, hγbilip⟩ := curve_bilipschitz_circle hper hcd hreg hinj
  have huniq_t : ∀ θ : ℝ, ∃! t ∈ Ico 0 (2 * Real.pi),
      γ t = f (Complex.exp (Complex.I * (θ : ℂ))) := fun θ ↦ by
    have hmem : f (Complex.exp (Complex.I * (θ : ℂ))) ∈ range γ := by
      rw [hrange]; exact hfbij_fr.mapsTo (exp_I_mul_mem_sphere_kw θ)
    obtain ⟨t₀, ht₀⟩ := hmem
    let m : ℤ := ⌊t₀ / (2 * Real.pi)⌋
    let t := t₀ - m * (2 * Real.pi)
    have ht_mem : t ∈ Ico 0 (2 * Real.pi) :=
      ⟨by have := (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le (t₀ / (2 * Real.pi))); linarith,
       by have := (div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one (t₀ / (2 * Real.pi)))
          linarith⟩
    have ht_eq : γ t = f (Complex.exp (Complex.I * (θ : ℂ))) := by
      rw [← ht₀]; simpa [t, sub_eq_add_neg, mul_comm] using hper.int_mul (-m) t₀
    exact ⟨t, ⟨ht_mem, ht_eq⟩, fun t' ⟨ht'm, ht'eq⟩ ↦ hinj ht'm ht_mem (ht'eq.trans ht_eq.symm)⟩
  choose t_mod ht_mod_spec _ using huniq_t
  let H : ℝ → ℂ := fun θ ↦ Complex.exp (Complex.I * (t_mod θ : ℂ))
  have hH_norm : ∀ θ : ℝ, ‖H θ‖ = 1 := fun θ ↦ norm_exp_I_mul_kw (t_mod θ)
  have hH_bilip : ∀ θ₁ θ₂ : ℝ,
      (cf / Cγ) * ‖Complex.exp (Complex.I * (θ₁ : ℂ)) - Complex.exp (Complex.I * (θ₂ : ℂ))‖ ≤
        ‖H θ₁ - H θ₂‖ ∧
      ‖H θ₁ - H θ₂‖ ≤
        (Cf / cγ) * ‖Complex.exp (Complex.I * (θ₁ : ℂ)) - Complex.exp (Complex.I * (θ₂ : ℂ))‖ := by
    intro θ₁ θ₂
    have hf12 := hfbilip _ (sphere_subset_closedBall (exp_I_mul_mem_sphere_kw θ₁)) _
      (sphere_subset_closedBall (exp_I_mul_mem_sphere_kw θ₂))
    have hγ12 := hγbilip (t_mod θ₁) (t_mod θ₂)
    rw [(ht_mod_spec θ₁).2, (ht_mod_spec θ₂).2] at hγ12
    constructor
    · rw [div_mul_eq_mul_div, div_le_iff₀ hCγ_pos]; linarith [hf12.1, hγ12.2]
    · rw [div_mul_eq_mul_div, le_div_iff₀ hcγ_pos]; linarith [hf12.2, hγ12.1]
  have hH_cont : Continuous H := by
    rw [Metric.continuous_iff]
    intro θ ε hε
    refine ⟨ε / (Cf / cγ + 1), by positivity, fun φ hφ ↦ ?_⟩
    have h1 := (hH_bilip φ θ).2
    have h2 := norm_exp_I_sub_le_kw φ θ
    rw [dist_eq_norm]; rw [Real.dist_eq] at hφ
    have h3 : ‖H φ - H θ‖ ≤ (Cf / cγ) * |φ - θ| :=
      h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    have h4 : (Cf / cγ) * |φ - θ| < (Cf / cγ + 1) * (ε / (Cf / cγ + 1)) := by
      have : (Cf / cγ) * |φ - θ| ≤ (Cf / cγ + 1) * |φ - θ| :=
        mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      exact this.trans_lt (mul_lt_mul_of_pos_left hφ (by positivity))
    rw [mul_div_cancel₀ _ (by positivity)] at h4
    exact h3.trans_lt h4
  obtain ⟨s_ext, hs_ext_c, hs_ext_eq⟩ := TauCeti.exists_contDiff_eq_exp_ofReal_mul_I (n := 0)
    (h := fun z : ℂ ↦ H z.re) (contDiff_zero.mpr (hH_cont.comp Complex.continuous_re))
    (fun z ↦ hH_norm z.re)
  let s : ℝ → ℝ := fun θ ↦ s_ext (θ : ℂ)
  have hs_cont : Continuous s := (contDiff_zero.mp hs_ext_c).comp Complex.continuous_ofReal
  have hs_exp : ∀ θ : ℝ, Complex.exp (Complex.I * (s θ : ℂ)) = H θ := fun θ ↦ by
    have h1 := hs_ext_eq (θ : ℂ)
    simp only [Complex.ofReal_re] at h1
    rw [mul_comm]; exact h1.symm
  have hs_γ : ∀ θ : ℝ, f (Complex.exp (Complex.I * (θ : ℂ))) = γ (s θ) := fun θ ↦ by
    have heq : Complex.exp (Complex.I * (s θ : ℂ)) = Complex.exp (Complex.I * (t_mod θ : ℂ)) :=
      hs_exp θ
    have hsub : Complex.exp (Complex.I * ((s θ - t_mod θ : ℝ) : ℂ)) = 1 := by
      rw [show Complex.I * ((s θ - t_mod θ : ℝ) : ℂ) =
        Complex.I * (s θ : ℂ) - Complex.I * (t_mod θ : ℂ) by push_cast; ring,
        Complex.exp_sub, heq, div_self (Complex.exp_ne_zero _)]
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hsub
    have hre : s θ - t_mod θ = k * (2 * Real.pi) := by
      have hk' : Complex.I * ((s θ - t_mod θ : ℝ) : ℂ) =
          Complex.I * (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by rw [hk]; push_cast; ring
      exact Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero hk')
    rw [show s θ = t_mod θ + k * (2 * Real.pi) by linarith,
      show γ (t_mod θ + k * (2 * Real.pi)) = γ (t_mod θ) by
        simpa [mul_comm] using hper.int_mul k (t_mod θ),
      (ht_mod_spec θ).2]
  have hper_s : ∃ d : ℤ, ∀ θ : ℝ, s (θ + 2 * Real.pi) = s θ + d * (2 * Real.pi) := by
    have hexp_per : ∀ θ : ℝ,
        Complex.exp (Complex.I * ((s (θ + 2 * Real.pi) - s θ : ℝ) : ℂ)) = 1 := by
      intro θ
      rw [show Complex.I * ((s (θ + 2 * Real.pi) - s θ : ℝ) : ℂ) =
        Complex.I * (s (θ + 2 * Real.pi) : ℂ) - Complex.I * (s θ : ℂ) by push_cast; ring,
        Complex.exp_sub, hs_exp, hs_exp]
      have hHper : H (θ + 2 * Real.pi) = H θ := by
        dsimp [H]
        have htm : t_mod (θ + 2 * Real.pi) = t_mod θ := by
          refine hinj (ht_mod_spec _).1 (ht_mod_spec _).1 ?_
          rw [(ht_mod_spec _).2, (ht_mod_spec _).2,
            show θ + 2 * Real.pi = θ + (1 : ℤ) * (2 * Real.pi) by simp,
            exp_I_mul_add_int_two_pi]
        rw [htm]
      rw [hHper, div_self (Complex.exp_ne_zero _)]
    have hconst : ∀ θ : ℝ, Complex.I * ((s (θ + 2 * Real.pi) - s θ : ℝ) : ℂ) =
        Complex.I * ((s (0 + 2 * Real.pi) - s 0 : ℝ) : ℂ) := fun θ ↦
      TauCeti.eq_of_isPreconnected_of_forall_exp_eq_one
        (isPreconnected_range (continuous_const.mul (Complex.continuous_ofReal.comp
          ((hs_cont.comp (continuous_id.add continuous_const)).sub hs_cont))))
        (by rintro _ ⟨x, rfl⟩; exact hexp_per x)
        (mem_range_self θ) (mem_range_self 0)
    obtain ⟨d, hd⟩ := Complex.exp_eq_one_iff.mp (hexp_per 0)
    refine ⟨d, fun θ ↦ ?_⟩
    have h1 := (hconst θ).trans hd
    have h2 : Complex.I * ((s (θ + 2 * Real.pi) - s θ : ℝ) : ℂ) =
        Complex.I * (((d : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by rw [h1]; push_cast; ring
    have h3 : s (θ + 2 * Real.pi) - s θ = d * (2 * Real.pi) :=
      Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero h2)
    linarith
  obtain ⟨d, hd⟩ := hper_s
  have hs_inj_short : ∀ θ₁ θ₂ : ℝ, |θ₁ - θ₂| < 2 * Real.pi → s θ₁ = s θ₂ → θ₁ = θ₂ := by
    intro θ₁ θ₂ hlt heq
    have hf_eq : f (Complex.exp (Complex.I * (θ₁ : ℂ))) =
        f (Complex.exp (Complex.I * (θ₂ : ℂ))) := by rw [hs_γ, hs_γ, heq]
    have hexp := hf_inj (sphere_subset_closedBall (exp_I_mul_mem_sphere_kw θ₁))
      (sphere_subset_closedBall (exp_I_mul_mem_sphere_kw θ₂)) hf_eq
    have hsub : Complex.exp (Complex.I * ((θ₁ - θ₂ : ℝ) : ℂ)) = 1 := by
      rw [show Complex.I * ((θ₁ - θ₂ : ℝ) : ℂ) =
        Complex.I * (θ₁ : ℂ) - Complex.I * (θ₂ : ℂ) by push_cast; ring,
        Complex.exp_sub, hexp, div_self (Complex.exp_ne_zero _)]
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hsub
    have hdiff : θ₁ - θ₂ = k * (2 * Real.pi) := by
      have hk' : Complex.I * ((θ₁ - θ₂ : ℝ) : ℂ) =
          Complex.I * (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by rw [hk]; push_cast; ring
      exact Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero hk')
    have hk0 : k = 0 := by
      by_contra hnz
      have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hnz
      rw [hdiff, abs_mul, abs_of_pos Real.two_pi_pos] at hlt
      nlinarith [Real.two_pi_pos]
    rw [hk0, Int.cast_zero, zero_mul] at hdiff; linarith
  have hs_mono_loc : ∀ a b : ℝ, a ≤ b → b - a < 2 * Real.pi →
      StrictMonoOn s (Icc a b) ∨ StrictAntiOn s (Icc a b) := fun a b hab hba ↦
    hs_cont.continuousOn.strictMonoOn_of_injOn_Icc' hab fun x hx y hy hxy ↦
      hs_inj_short x y (abs_lt.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩) hxy
  have hs_global_mono : StrictMono s ∨ StrictAnti s := by
    let g : ℝ → ℝ := fun u ↦ s (u + Real.pi / 2) - s u
    have hg_cont : Continuous g := (hs_cont.comp (continuous_id.add continuous_const)).sub hs_cont
    have hg_ne : ∀ u : ℝ, g u ≠ 0 := fun u h0 ↦ by
      have := hs_inj_short (u + Real.pi / 2) u
        (by rw [add_sub_cancel_left, abs_of_pos (by positivity)]; linarith [Real.pi_pos])
        (sub_eq_zero.mp h0)
      linarith [Real.pi_pos]
    rcases hs_mono_loc 0 (3 * Real.pi / 2) (by positivity)
        (by linarith [Real.pi_pos]) with hinc | hdec
    · left
      have hg0 : 0 < g 0 := sub_pos.mpr (hinc ⟨le_rfl, by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos]))
      have hg_pos : ∀ u : ℝ, 0 < g u := fun u ↦ by
        by_contra hle0; push Not at hle0
        have hlt0 : g u < 0 := lt_of_le_of_ne hle0 (hg_ne u)
        obtain ⟨c, hc0⟩ := intermediate_value_univ₂ (f := g) (g := fun _ ↦ (0 : ℝ))
          hg_cont continuous_const (a := u) (b := 0) hlt0.le hg0.le
        exact hg_ne c hc0
      have hstep : ∀ x y : ℝ, x < y → y - x ≤ Real.pi → s x < s y := fun x y hxy hle ↦ by
        rcases hs_mono_loc x (x + 3 * Real.pi / 2) (by linarith [Real.pi_pos])
          (by linarith [Real.pi_pos]) with h1 | h2
        · exact h1 ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨hxy.le, by linarith [Real.pi_pos]⟩ hxy
        · have := h2 ⟨le_rfl, by linarith [Real.pi_pos]⟩
            ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
            (by linarith [Real.pi_pos] : x < x + Real.pi / 2)
          linarith [hg_pos x]
      intro x y hxy
      obtain ⟨N, hN⟩ := exists_nat_gt ((y - x) / Real.pi)
      have hN_pos : 0 < N := by
        by_contra h0; push Not at h0
        have hN0 : N = 0 := Nat.eq_zero_of_le_zero h0
        rw [hN0, Nat.cast_zero] at hN; linarith [div_pos (sub_pos.mpr hxy) Real.pi_pos]
      have hsub_le : (y - x) / (N : ℝ) ≤ Real.pi := by
        rw [div_le_iff₀ (Nat.cast_pos.mpr hN_pos)]
        have := mul_le_mul_of_nonneg_right hN.le Real.pi_pos.le
        rw [div_mul_cancel₀ _ Real.pi_pos.ne'] at this; linarith
      have hind : ∀ k : ℕ, 0 < k → s x < s (x + (k : ℝ) * ((y - x) / (N : ℝ))) := fun k hk ↦ by
        induction k with
        | zero => omega
        | succ m ih =>
          by_cases hm0 : m = 0
          · subst hm0; rw [Nat.cast_one, one_mul]
            exact hstep x (x + (y - x) / (N : ℝ))
              (by linarith [div_pos (sub_pos.mpr hxy) (Nat.cast_pos.mpr hN_pos)]) (by linarith)
          · refine (ih (Nat.pos_of_ne_zero hm0)).trans (hstep _ _ ?_ ?_)
            · push_cast; linarith [div_pos (sub_pos.mpr hxy) (Nat.cast_pos.mpr hN_pos)]
            · push_cast; linarith
      have hN_eq : x + (N : ℝ) * ((y - x) / (N : ℝ)) = y := by
        rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN_pos.ne')]; ring
      rw [← hN_eq]; exact hind N hN_pos
    · right
      have hg0 : g 0 < 0 := sub_neg.mpr (hdec ⟨le_rfl, by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos]))
      have hg_neg : ∀ u : ℝ, g u < 0 := fun u ↦ by
        by_contra hge0; push Not at hge0
        have hgt0 : 0 < g u := lt_of_le_of_ne hge0 (Ne.symm (hg_ne u))
        obtain ⟨c, hc0⟩ := intermediate_value_univ₂ (f := g) (g := fun _ ↦ (0 : ℝ))
          hg_cont continuous_const (a := 0) (b := u) hg0.le hgt0.le
        exact hg_ne c hc0
      have hstep : ∀ x y : ℝ, x < y → y - x ≤ Real.pi → s y < s x := fun x y hxy hle ↦ by
        rcases hs_mono_loc x (x + 3 * Real.pi / 2) (by linarith [Real.pi_pos])
          (by linarith [Real.pi_pos]) with h1 | h2
        · have := h1 ⟨le_rfl, by linarith [Real.pi_pos]⟩
            ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
            (by linarith [Real.pi_pos] : x < x + Real.pi / 2)
          linarith [hg_neg x]
        · exact h2 ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨hxy.le, by linarith [Real.pi_pos]⟩ hxy
      intro x y hxy
      obtain ⟨N, hN⟩ := exists_nat_gt ((y - x) / Real.pi)
      have hN_pos : 0 < N := by
        by_contra h0; push Not at h0
        have hN0 : N = 0 := Nat.eq_zero_of_le_zero h0
        rw [hN0, Nat.cast_zero] at hN; linarith [div_pos (sub_pos.mpr hxy) Real.pi_pos]
      have hsub_le : (y - x) / (N : ℝ) ≤ Real.pi := by
        rw [div_le_iff₀ (Nat.cast_pos.mpr hN_pos)]
        have := mul_le_mul_of_nonneg_right hN.le Real.pi_pos.le
        rw [div_mul_cancel₀ _ Real.pi_pos.ne'] at this; linarith
      have hind : ∀ k : ℕ, 0 < k → s (x + (k : ℝ) * ((y - x) / (N : ℝ))) < s x := fun k hk ↦ by
        induction k with
        | zero => omega
        | succ m ih =>
          by_cases hm0 : m = 0
          · subst hm0; rw [Nat.cast_one, one_mul]
            exact hstep x (x + (y - x) / (N : ℝ))
              (by linarith [div_pos (sub_pos.mpr hxy) (Nat.cast_pos.mpr hN_pos)]) (by linarith)
          · refine (hstep _ _ ?_ ?_).trans (ih (Nat.pos_of_ne_zero hm0))
            · push_cast; linarith [div_pos (sub_pos.mpr hxy) (Nat.cast_pos.mpr hN_pos)]
            · push_cast; linarith
      have hN_eq : x + (N : ℝ) * ((y - x) / (N : ℝ)) = y := by
        rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN_pos.ne')]; ring
      rw [← hN_eq]; exact hind N hN_pos
  have hd_pm1 : (d = 1 ∧ StrictMono s) ∨ (d = -1 ∧ StrictAnti s) := by
    have hno_2pi : ∀ θ₁ θ₂ : ℝ, θ₁ < θ₂ → θ₂ - θ₁ < 2 * Real.pi →
        |s θ₂ - s θ₁| < 2 * Real.pi := by
      intro θ₁ θ₂ hlt hdiff
      by_contra hge; push Not at hge
      have hcontra : ∀ θ₃ ∈ Icc θ₁ θ₂, γ (s θ₃) = γ (s θ₁) → θ₃ = θ₁ := fun θ₃ hmem hγeq ↦ by
        have hf_eq : f (Complex.exp (Complex.I * (θ₃ : ℂ))) =
            f (Complex.exp (Complex.I * (θ₁ : ℂ))) := by rw [hs_γ, hs_γ, hγeq]
        have hexp := hf_inj (sphere_subset_closedBall (exp_I_mul_mem_sphere_kw θ₃))
          (sphere_subset_closedBall (exp_I_mul_mem_sphere_kw θ₁)) hf_eq
        have hsub : Complex.exp (Complex.I * ((θ₃ - θ₁ : ℝ) : ℂ)) = 1 := by
          rw [show Complex.I * ((θ₃ - θ₁ : ℝ) : ℂ) =
            Complex.I * (θ₃ : ℂ) - Complex.I * (θ₁ : ℂ) by push_cast; ring,
            Complex.exp_sub, hexp, div_self (Complex.exp_ne_zero _)]
        obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hsub
        have hk_eq : θ₃ - θ₁ = k * (2 * Real.pi) := by
          have hk' : Complex.I * ((θ₃ - θ₁ : ℝ) : ℂ) =
              Complex.I * (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by rw [hk]; push_cast; ring
          exact Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero hk')
        have hk0 : k = 0 := by
          by_contra hnz
          have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hnz
          have habs : |θ₃ - θ₁| < 2 * Real.pi := abs_lt.mpr
            ⟨by linarith [hmem.1, Real.pi_pos], by linarith [hmem.2]⟩
          rw [hk_eq, abs_mul, abs_of_pos Real.two_pi_pos] at habs; nlinarith [Real.two_pi_pos]
        rw [hk0, Int.cast_zero, zero_mul] at hk_eq; linarith
      rcases le_or_gt (s θ₁) (s θ₂) with hle | hgt
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hge
        obtain ⟨θ₃, hθ₃_mem, hθ₃_eq⟩ := intermediate_value_Icc hlt.le hs_cont.continuousOn
          (show s θ₁ + 2 * Real.pi ∈ Icc (s θ₁) (s θ₂) from
            ⟨by linarith [Real.pi_pos], by linarith⟩)
        have h31 := hcontra θ₃ hθ₃_mem (by rw [hθ₃_eq, hper])
        rw [h31] at hθ₃_eq; linarith [Real.pi_pos]
      · rw [abs_of_neg (sub_neg.mpr hgt)] at hge
        obtain ⟨θ₃, hθ₃_mem, hθ₃_eq⟩ := intermediate_value_Icc' hlt.le hs_cont.continuousOn
          (show s θ₁ - 2 * Real.pi ∈ Icc (s θ₂) (s θ₁) from
            ⟨by linarith, by linarith [Real.pi_pos]⟩)
        have h31 := hcontra θ₃ hθ₃_mem (by
          rw [hθ₃_eq]; simpa [sub_eq_add_neg] using hper.int_mul (-1) (s θ₁))
        rw [h31] at hθ₃_eq; linarith [Real.pi_pos]
    have hle_2pi : |(d : ℝ)| ≤ 1 := by
      have h1 : |s (2 * Real.pi) - s 0| ≤ 2 * Real.pi := by
        have htend : Tendsto (fun n : ℕ ↦ |s (2 * Real.pi - 1 / ((n : ℝ) + 2)) - s 0|)
            atTop (nhds |s (2 * Real.pi) - s 0|) := by
          have hsub : Tendsto (fun n : ℕ ↦ 2 * Real.pi - 1 / ((n : ℝ) + 2))
              atTop (nhds (2 * Real.pi)) := by
            have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (nhds 0) := by
              have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
                (tendsto_add_atTop_nat 1)
              refine this.congr fun n ↦ ?_
              simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring_nf
            simpa using tendsto_const_nhds.sub h0
          exact ((hs_cont.continuousAt.tendsto.comp hsub).sub tendsto_const_nhds).abs
        exact le_of_tendsto htend (Filter.Eventually.of_forall fun n ↦ by
          have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
          have hle1 : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
          exact (hno_2pi 0 (2 * Real.pi - 1 / ((n : ℝ) + 2))
            (by linarith [Real.pi_gt_three]) (by linarith)).le)
      have hd0 : s (2 * Real.pi) - s 0 = d * (2 * Real.pi) := by
        have := hd 0; rw [zero_add] at this; linarith
      rw [hd0, abs_mul, abs_of_pos Real.two_pi_pos] at h1
      nlinarith [Real.two_pi_pos]
    rcases hs_global_mono with hinc | hdec
    · left
      have hd_pos : 0 < (d : ℝ) := by
        have h1 := hinc (show (0 : ℝ) < 2 * Real.pi by positivity)
        have h2 := hd 0; rw [zero_add] at h2; nlinarith [Real.two_pi_pos]
      have hd1 : d = 1 := by
        have h1 : 1 ≤ d := by
          have : (0 : ℤ) < d := by exact_mod_cast hd_pos
          omega
        have h2 : d ≤ 1 := by exact_mod_cast (abs_le.mp hle_2pi).2
        omega
      exact ⟨hd1, hinc⟩
    · right
      have hd_neg : (d : ℝ) < 0 := by
        have h1 := hdec (show (0 : ℝ) < 2 * Real.pi by positivity)
        have h2 := hd 0; rw [zero_add] at h2; nlinarith [Real.two_pi_pos]
      have hdm1 : d = -1 := by
        have h1 : d ≤ -1 := by
          have : d < 0 := by exact_mod_cast hd_neg
          omega
        have h2 : -1 ≤ d := by exact_mod_cast (abs_le.mp hle_2pi).1
        omega
      exact ⟨hdm1, hdec⟩
  have hs_bilip : ∃ c > 0, ∃ C > 0, ∀ θ₁ θ₂ : ℝ,
      c * |θ₁ - θ₂| ≤ |s θ₁ - s θ₂| ∧ |s θ₁ - s θ₂| ≤ C * |θ₁ - θ₂| := by
    have hs_shift : ∀ (θ : ℝ) (m : ℤ),
        s (θ + m * (2 * Real.pi)) = s θ + (m * d : ℤ) * (2 * Real.pi) := by
      intro θ m
      induction m using Int.induction_on with
      | zero => simp
      | succ n ih =>
        push_cast at ih ⊢
        rw [show θ + ((n : ℝ) + 1) * (2 * Real.pi) = (θ + (n : ℝ) * (2 * Real.pi)) + 2 * Real.pi
          by ring, hd, ih]; ring
      | pred n ih =>
        push_cast at ih ⊢
        have h1 := hd (θ + (-(n : ℝ) - 1) * (2 * Real.pi))
        rw [show θ + (-(n : ℝ) - 1) * (2 * Real.pi) + 2 * Real.pi =
          θ + (-(n : ℝ)) * (2 * Real.pi) by ring] at h1
        rw [ih] at h1; linarith
    have hunif_s :=
      (isCompact_Icc (a := (0 : ℝ)) (b := 4 * Real.pi)).uniformContinuousOn_of_continuous
        hs_cont.continuousOn
    rw [Metric.uniformContinuousOn_iff] at hunif_s
    obtain ⟨δs, hδs_pos, hδs⟩ := hunif_s (Real.pi / 2) (by positivity)
    let η : ℝ := min (δs / 2) (Real.pi / 2)
    have hη_pos : 0 < η := lt_min (half_pos hδs_pos) (by positivity)
    have hsmall_s : ∀ θ₁ θ₂ : ℝ, |θ₁ - θ₂| ≤ η → |s θ₁ - s θ₂| ≤ Real.pi := by
      intro θ₁ θ₂ hle
      let q : ℤ := ⌊θ₂ / (2 * Real.pi)⌋
      let θ₁' := θ₁ - q * (2 * Real.pi)
      let θ₂' := θ₂ - q * (2 * Real.pi)
      have hq_lo := (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le (θ₂ / (2 * Real.pi)))
      have hq_hi := (div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one (θ₂ / (2 * Real.pi)))
      have hθ₂_mem : θ₂' ∈ Icc (0 : ℝ) (4 * Real.pi) :=
        ⟨by dsimp [θ₂']; linarith, by dsimp [θ₂']; linarith [Real.pi_pos]⟩
      have hθ₁_mem : θ₁' ∈ Icc (0 : ℝ) (4 * Real.pi) ∨
          θ₁' + 2 * Real.pi ∈ Icc (0 : ℝ) (4 * Real.pi) := by
        have h1 : |θ₁' - θ₂'| ≤ Real.pi / 2 := by
          rw [show θ₁' - θ₂' = θ₁ - θ₂ by dsimp [θ₁', θ₂']; ring]
          exact hle.trans (min_le_right _ _)
        by_cases hneg : 0 ≤ θ₁'
        · left; exact ⟨hneg, by linarith [(abs_le.mp h1).2, hq_hi, Real.pi_pos]⟩
        · right; push Not at hneg
          exact ⟨by linarith [(abs_le.mp h1).1, hθ₂_mem.1, Real.pi_pos], by linarith [Real.pi_pos]⟩
      have hdiff_s : s θ₁ - s θ₂ = s θ₁' - s θ₂' := by
        have ha := hs_shift θ₁ (-q); have hb := hs_shift θ₂ (-q)
        simp only [θ₁', θ₂', sub_eq_add_neg, Int.cast_neg, neg_mul] at ha hb ⊢
        linarith
      rw [hdiff_s]
      rcases hθ₁_mem with hm1 | hm1
      · have hdlt : dist θ₁' θ₂' < δs := by
          rw [Real.dist_eq, show θ₁' - θ₂' = θ₁ - θ₂ by dsimp [θ₁', θ₂']; ring]
          exact hle.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδs_pos))
        exact (hδs θ₁' hm1 θ₂' hθ₂_mem hdlt).le.trans (by linarith [Real.pi_pos])
      · have hθ₂_mem2 : θ₂' + 2 * Real.pi ∈ Icc (0 : ℝ) (4 * Real.pi) :=
          ⟨by linarith [hθ₂_mem.1, Real.pi_pos], by dsimp [θ₂']; linarith⟩
        have hdlt : dist (θ₁' + 2 * Real.pi) (θ₂' + 2 * Real.pi) < δs := by
          rw [Real.dist_eq, show θ₁' + 2 * Real.pi - (θ₂' + 2 * Real.pi) = θ₁ - θ₂ by
            dsimp [θ₁', θ₂']; ring]
          exact hle.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδs_pos))
        have heq2 : s (θ₁' + 2 * Real.pi) - s (θ₂' + 2 * Real.pi) = s θ₁' - s θ₂' := by
          rw [hd, hd]; ring
        rw [← heq2]
        exact (hδs _ hm1 _ hθ₂_mem2 hdlt).le.trans (by linarith [Real.pi_pos])
    let c_loc : ℝ := (cf / Cγ) * (2 / Real.pi)
    let C_loc : ℝ := (Real.pi / 2) * (Cf / cγ)
    have hc_loc_pos : 0 < c_loc := by positivity
    have hC_loc_pos : 0 < C_loc := by positivity
    have hloc_bilip : ∀ θ₁ θ₂ : ℝ, |θ₁ - θ₂| ≤ η →
        c_loc * |θ₁ - θ₂| ≤ |s θ₁ - s θ₂| ∧ |s θ₁ - s θ₂| ≤ C_loc * |θ₁ - θ₂| := by
      intro θ₁ θ₂ hle
      have hθ_pi : |θ₁ - θ₂| ≤ Real.pi :=
        hle.trans ((min_le_right _ _).trans (by linarith [Real.pi_pos]))
      have hs_pi : |s θ₁ - s θ₂| ≤ Real.pi := hsmall_s θ₁ θ₂ hle
      have hHb := hH_bilip θ₁ θ₂
      rw [← hs_exp θ₁, ← hs_exp θ₂] at hHb
      have h1 := two_div_pi_mul_abs_le_norm_exp_sub_kw hθ_pi
      have h2 := norm_exp_I_sub_le_kw (s θ₁) (s θ₂)
      have h3 := two_div_pi_mul_abs_le_norm_exp_sub_kw hs_pi
      have h4 := norm_exp_I_sub_le_kw θ₁ θ₂
      constructor
      · calc c_loc * |θ₁ - θ₂| = (cf / Cγ) * ((2 / Real.pi) * |θ₁ - θ₂|) := by dsimp [c_loc]; ring
          _ ≤ (cf / Cγ) * ‖Complex.exp (Complex.I * (θ₁ : ℂ)) -
                Complex.exp (Complex.I * (θ₂ : ℂ))‖ :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ ≤ ‖Complex.exp (Complex.I * (s θ₁ : ℂ)) - Complex.exp (Complex.I * (s θ₂ : ℂ))‖ :=
              hHb.1
          _ ≤ |s θ₁ - s θ₂| := h2
      · have h5 : (2 / Real.pi) * |s θ₁ - s θ₂| ≤ (Cf / cγ) * |θ₁ - θ₂| :=
          h3.trans (hHb.2.trans (mul_le_mul_of_nonneg_left h4 (by positivity)))
        have h6 := mul_le_mul_of_nonneg_left h5 (show (0 : ℝ) ≤ Real.pi / 2 by positivity)
        rw [← mul_assoc, show Real.pi / 2 * (2 / Real.pi) = 1 by field_simp [Real.pi_pos.ne'],
          one_mul] at h6
        exact h6.trans_eq (by dsimp [C_loc]; ring)
    refine ⟨c_loc, hc_loc_pos, C_loc, hC_loc_pos, fun θ₁ θ₂ ↦ ?_⟩
    rcases eq_or_ne θ₁ θ₂ with rfl | hne
    · simp
    · wlog hlt : θ₁ < θ₂ generalizing θ₁ θ₂
      · have hgt : θ₂ < θ₁ := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
        simpa only [abs_sub_comm] using this θ₂ θ₁ hne.symm hgt
      obtain ⟨N, hN⟩ := exists_nat_gt ((θ₂ - θ₁) / η)
      have hN_pos : 0 < N := by
        by_contra h0; push Not at h0
        have hN0 : N = 0 := Nat.eq_zero_of_le_zero h0
        rw [hN0, Nat.cast_zero] at hN; linarith [div_pos (sub_pos.mpr hlt) hη_pos]
      let h := (θ₂ - θ₁) / (N : ℝ)
      have hh_pos : 0 < h := div_pos (sub_pos.mpr hlt) (Nat.cast_pos.mpr hN_pos)
      have hh_le : h ≤ η := by
        dsimp [h]; rw [div_le_iff₀ (Nat.cast_pos.mpr hN_pos)]
        have := mul_le_mul_of_nonneg_right hN.le hη_pos.le
        rw [div_mul_cancel₀ _ hη_pos.ne'] at this; linarith
      let pt : ℕ → ℝ := fun k ↦ θ₁ + (k : ℝ) * h
      have hstep_b : ∀ k : ℕ, c_loc * h ≤ |s (pt (k + 1)) - s (pt k)| ∧
          |s (pt (k + 1)) - s (pt k)| ≤ C_loc * h := fun k ↦ by
        have hdiff : pt (k + 1) - pt k = h := by dsimp [pt]; push_cast; ring
        have habs : |pt (k + 1) - pt k| = h := by rw [hdiff, abs_of_pos hh_pos]
        simpa [habs] using hloc_bilip (pt (k + 1)) (pt k) (by rwa [habs])
      have hsum_abs : |s (pt N) - s (pt 0)| =
          ∑ k ∈ Finset.range N, |s (pt (k + 1)) - s (pt k)| := by
        have hpt0N : pt 0 ≤ pt N := by
          dsimp [pt]; rw [Nat.cast_zero, zero_mul, add_zero]
          have : 0 ≤ (N : ℝ) * h := by positivity
          linarith
        rcases hs_global_mono with hinc | hdec
        · rw [abs_of_nonneg (sub_nonneg.mpr (hinc.monotone hpt0N))]
          have h1 : ∀ k : ℕ, |s (pt (k + 1)) - s (pt k)| = s (pt (k + 1)) - s (pt k) := fun k ↦
            abs_of_nonneg (sub_nonneg.mpr (hinc.monotone (by dsimp [pt]; push_cast; linarith)))
          simp_rw [h1]; exact (Finset.sum_range_sub (fun k ↦ s (pt k)) N).symm
        · rw [abs_of_nonpos (sub_nonpos.mpr (hdec.antitone hpt0N))]
          have h1 : ∀ k : ℕ, |s (pt (k + 1)) - s (pt k)| = -(s (pt (k + 1)) - s (pt k)) := fun k ↦
            abs_of_nonpos (sub_nonpos.mpr (hdec.antitone (by dsimp [pt]; push_cast; linarith)))
          simp_rw [h1, Finset.sum_neg_distrib, Finset.sum_range_sub (fun k ↦ s (pt k)) N]
      have hpt0 : pt 0 = θ₁ := by simp [pt]
      have hptN : pt N = θ₂ := by
        dsimp [pt, h]; rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN_pos.ne')]; ring
      have hsum_h : (N : ℝ) * h = |θ₁ - θ₂| := by
        dsimp [h]; rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN_pos.ne'), abs_sub_comm,
          abs_of_pos (sub_pos.mpr hlt)]
      rw [hpt0, hptN, abs_sub_comm (s θ₂) (s θ₁)] at hsum_abs
      rw [hsum_abs]
      constructor
      · calc c_loc * |θ₁ - θ₂| = ∑ _k ∈ Finset.range N, c_loc * h := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← hsum_h]; ring
          _ ≤ ∑ k ∈ Finset.range N, |s (pt (k + 1)) - s (pt k)| :=
              Finset.sum_le_sum fun k _ ↦ (hstep_b k).1
      · calc ∑ k ∈ Finset.range N, |s (pt (k + 1)) - s (pt k)|
            ≤ ∑ _k ∈ Finset.range N, C_loc * h :=
              Finset.sum_le_sum fun k _ ↦ (hstep_b k).2
          _ = C_loc * |θ₁ - θ₂| := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← hsum_h]; ring
  rcases hd_pm1 with ⟨rfl, hinc⟩ | ⟨rfl, hdec⟩
  · refine ⟨s, 1, Or.inl rfl, hs_γ, fun θ ↦ by simpa using hd θ, hs_bilip, fun θ₁ θ₂ hlt ↦ ?_⟩
    simpa using sub_pos.mpr (hinc hlt)
  · refine ⟨s, -1, Or.inr rfl, hs_γ, fun θ ↦ by simpa using hd θ, hs_bilip, fun θ₁ θ₂ hlt ↦ ?_⟩
    have := hdec hlt; linarith

end Complex
