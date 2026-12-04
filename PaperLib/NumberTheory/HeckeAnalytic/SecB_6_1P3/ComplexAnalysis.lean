module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Meromorphic.Counting.Jensen

/-!
# Complex-Analytic Tools for Logarithmic Derivatives and Reciprocals

This module provides reusable complex-analytic estimates used in the study of Hecke and Dirichlet
L-functions:

1. **Titchmarsh Lemma α** (`exists_norm_logDeriv_sub_sum_le_of_closedBall`): local partial-fraction
   approximation of `logDeriv f` on a quarter-disc with Jensen zero-count control on the half-disc.
2. **Horizontal integration of logarithmic derivatives**
   (`abs_log_norm_sub_sum_le_of_logDeriv_bound`): integrating a uniform horizontal bound on
   `logDeriv f - ∑ m ρ / (s - ρ)` via the one-dimensional real mean value theorem.
3. **Titchmarsh §9.7 horizontal lower-bound lemmas**
   (`exists_measurableSet_measure_eq_and_sum_log_abs_sub_ge`,
   `exists_mem_Ioo_sum_log_abs_sub_ge`): measure-exception and existential lower bounds for
   `∑ m ρ * Real.log |t - ρ.im|` on unit intervals `[T, T + 1]`.
4. **Iterated derivative bounds** (`exists_norm_iteratedDeriv_inv_le`,
   `norm_iteratedDeriv_le_of_closedBall_bound`): quantitative bounds on `iteratedDeriv m (1 / f)`
   via Leibniz's rule and Cauchy's integral estimate on a closed ball.

## Main declarations

* `TauCeti.LFunctions.exists_norm_logDeriv_sub_sum_le_of_closedBall`
* `TauCeti.LFunctions.abs_log_norm_sub_sum_le_of_logDeriv_bound`
* `TauCeti.LFunctions.exists_measurableSet_measure_eq_and_sum_log_abs_sub_ge`
* `TauCeti.LFunctions.exists_mem_Ioo_sum_log_abs_sub_ge`
* `TauCeti.LFunctions.exists_norm_iteratedDeriv_inv_le`
* `TauCeti.LFunctions.norm_iteratedDeriv_le_of_closedBall_bound`
-/

public section

open Complex Real Filter Set Finset Metric MeasureTheory
open scoped Topology

namespace TauCeti.LFunctions

/-! ### Section 1: Titchmarsh Lemma α -/

/-- Logarithmic derivative of a finite polynomial product `∏ ρ ∈ S, (z - ρ) ^ m ρ`. -/
private lemma logDeriv_prod_sub_pow {S : Finset ℂ} (m : ℂ → ℕ) {z : ℂ}
    (hz : ∀ ρ ∈ S, z ≠ ρ) :
    logDeriv (fun w : ℂ ↦ ∏ ρ ∈ S, (w - ρ) ^ m ρ) z =
      ∑ ρ ∈ S, (m ρ : ℂ) / (z - ρ) := by
  induction S using Finset.cons_induction with
  | empty => simp [logDeriv_apply]
  | cons a s has ih =>
    have hza : z ≠ a := hz a (Finset.mem_cons_self a s)
    have hzs : ∀ ρ ∈ s, z ≠ ρ := fun ρ hρ ↦ hz ρ (Finset.mem_cons_of_mem hρ)
    have hfa : (z - a) ^ m a ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hza)
    have hfs : (∏ ρ ∈ s, (z - ρ) ^ m ρ) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun ρ hρ ↦ pow_ne_zero _ (sub_ne_zero.mpr (hzs ρ hρ))
    have hda : DifferentiableAt ℂ (fun w : ℂ ↦ (w - a) ^ m a) z := by fun_prop
    have hds : DifferentiableAt ℂ (fun w : ℂ ↦ ∏ ρ ∈ s, (w - ρ) ^ m ρ) z :=
      DifferentiableAt.fun_finsetProd fun ρ _ ↦ by fun_prop
    have hfn : (fun w : ℂ ↦ ∏ ρ ∈ Finset.cons a s has, (w - ρ) ^ m ρ) =
        (fun w : ℂ ↦ (w - a) ^ m a) * (fun w : ℂ ↦ ∏ ρ ∈ s, (w - ρ) ^ m ρ) := by
      ext w
      simp only [Finset.prod_cons, Pi.mul_apply]
    rw [hfn, logDeriv_mul z hfa hfs hda hds, ih hzs, Finset.sum_cons]
    congr 1
    rw [logDeriv_apply]
    have hderiv : deriv (fun w : ℂ ↦ (w - a) ^ m a) z = (m a : ℂ) * (z - a) ^ (m a - 1) := by
      simp
    rw [hderiv]
    rcases Nat.eq_zero_or_pos (m a) with hm0 | hmpos
    · simp [hm0]
    · have hsub : z - a ≠ 0 := sub_ne_zero.mpr hza
      have hpow : (z - a) ^ m a = (z - a) ^ (m a - 1) * (z - a) := by
        rw [← pow_succ, Nat.sub_add_cancel hmpos]
      rw [hpow]
      field_simp [hsub, pow_ne_zero _ hsub]

/-- Meromorphic order of `∏ ρ ∈ S, (w - ρ) ^ m ρ` at any point `z : ℂ`. -/
private lemma meromorphicOrderAt_prod_sub_pow (S : Finset ℂ) (m : ℂ → ℕ) (z : ℂ) :
    meromorphicOrderAt (fun w : ℂ ↦ ∏ ρ ∈ S, (w - ρ) ^ m ρ) z =
      if z ∈ S then ((m z : ℤ) : WithTop ℤ) else 0 := by
  induction S using Finset.cons_induction with
  | empty =>
    simp only [Finset.prod_empty, Finset.notMem_empty, ↓reduceIte]
    rw [(analyticAt_const (v := (1 : ℂ))).meromorphicOrderAt_eq,
      (analyticAt_const (v := (1 : ℂ))).analyticOrderAt_eq_zero.mpr one_ne_zero]
    rfl
  | cons a s has ih =>
    have hfn : (fun w : ℂ ↦ ∏ ρ ∈ Finset.cons a s has, (w - ρ) ^ m ρ) =
        (fun w : ℂ ↦ (w - a) ^ m a) * (fun w : ℂ ↦ ∏ ρ ∈ s, (w - ρ) ^ m ρ) := by
      ext w
      simp only [Finset.prod_cons, Pi.mul_apply]
    have hm1 : MeromorphicAt (fun w : ℂ ↦ (w - a) ^ m a) z :=
      ((analyticAt_id.sub analyticAt_const).pow (m a)).meromorphicAt
    have hm2 : MeromorphicAt (fun w : ℂ ↦ ∏ ρ ∈ s, (w - ρ) ^ m ρ) z := by
      have hdiff : Differentiable ℂ (fun w : ℂ ↦ ∏ ρ ∈ s, (w - ρ) ^ m ρ) :=
        Differentiable.fun_finsetProd fun ρ _ ↦ (differentiable_id.sub_const ρ).pow (m ρ)
      exact (hdiff.analyticAt z).meromorphicAt
    rw [hfn, meromorphicOrderAt_mul hm1 hm2, ih]
    have hpow_ord : meromorphicOrderAt (fun w : ℂ ↦ (w - a) ^ m a) z =
        if z = a then ((m a : ℤ) : WithTop ℤ) else 0 := by
      have hsub_an : AnalyticAt ℂ (fun w : ℂ ↦ w - a) z := analyticAt_id.sub analyticAt_const
      change meromorphicOrderAt ((fun w : ℂ ↦ w - a) ^ m a) z = _
      rw [meromorphicOrderAt_pow hsub_an.meromorphicAt]
      by_cases hza : z = a
      · subst hza
        simp [meromorphicOrderAt_id_sub_const]
      · simp only [hza, ↓reduceIte]
        have hnz : z - a ≠ 0 := sub_ne_zero.mpr hza
        have h0 : meromorphicOrderAt (fun w : ℂ ↦ w - a) z = 0 := by
          rw [hsub_an.meromorphicOrderAt_eq, hsub_an.analyticOrderAt_eq_zero.mpr hnz]
          rfl
        simp [h0]
    rw [hpow_ord]
    by_cases hza : z = a
    · subst hza
      simp [has]
    · simp only [Finset.mem_cons, hza, false_or, ↓reduceIte, zero_add]

/-- Borel–Carathéodory + Cauchy estimate on `ball s₀ (r / 2)` for a nonvanishing holomorphic
function `g`: if `‖g z / g s₀‖ ≤ exp M` on `ball s₀ (r / 2)` with `0 < r` and `0 < M`, then
`‖logDeriv g s‖ ≤ 48 * M / r` on `closedBall s₀ (r / 4)`. -/
private lemma norm_logDeriv_le_of_nonvanishing_half_ball {g : ℂ → ℂ} {s₀ s : ℂ} {r M : ℝ}
    (hr : 0 < r) (hM : 0 < M) (hg_diff : DifferentiableOn ℂ g (ball s₀ (r / 2)))
    (hg_ne : ∀ z ∈ ball s₀ (r / 2), g z ≠ 0) (hs : s ∈ closedBall s₀ (r / 4))
    (hbound : ∀ z ∈ ball s₀ (r / 2), Real.log (‖g z‖ / ‖g s₀‖) ≤ M) :
    ‖logDeriv g s‖ ≤ 48 * M / r := by
  have hr2 : 0 < r / 2 := half_pos hr
  have hsc : IsSimplyConnected (ball s₀ (r / 2)) := by
    have : ContractibleSpace (ball s₀ (r / 2)) := Metric.contractibleSpace_ball hr2
    exact SimplyConnectedSpace.ofContractible _
  obtain ⟨L, hLd, hLeq⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp hsc isOpen_ball
    hg_diff (by rintro ⟨z, hz, hz0⟩; exact hg_ne z hz hz0)
  set L₀ : ℂ → ℂ := fun w ↦ L (s₀ + w) - L s₀
  have hL₀_diff : DifferentiableOn ℂ L₀ (ball 0 (r / 2)) := by
    intro w hw
    have hcw : s₀ + w ∈ ball s₀ (r / 2) := by
      simpa only [mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero] using hw
    have hcomp : DifferentiableAt ℂ (fun u ↦ L (s₀ + u)) w :=
      ((hLd (s₀ + w) hcw).differentiableAt (isOpen_ball.mem_nhds hcw)).comp w
        (differentiableAt_id.const_add s₀)
    exact (hcomp.sub_const (L s₀)).differentiableWithinAt
  have hL₀_re : Set.MapsTo L₀ (ball 0 (r / 2)) {z | z.re ≤ M} := by
    intro w hw
    have hcw : s₀ + w ∈ ball s₀ (r / 2) := by
      simpa only [mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero] using hw
    have hce : s₀ ∈ ball s₀ (r / 2) := mem_ball_self hr2
    have hexp : Complex.exp (L₀ w) = g (s₀ + w) / g s₀ := by
      simp only [L₀, Complex.exp_sub]
      rw [show Complex.exp (L (s₀ + w)) = g (s₀ + w) from hLeq hcw,
        show Complex.exp (L s₀) = g s₀ from hLeq hce]
    have hnorm_exp : Real.exp (L₀ w).re = ‖g (s₀ + w)‖ / ‖g s₀‖ := by
      rw [← Complex.norm_exp, hexp, norm_div]
    rw [Set.mem_ofPred_eq, ← Real.log_exp (L₀ w).re, hnorm_exp]
    exact hbound (s₀ + w) hcw
  have hL₀_norm : ∀ w ∈ closedBall (0 : ℂ) (3 * r / 8), ‖L₀ w‖ ≤ 6 * M := by
    intro w hw
    have hwn : ‖w‖ ≤ 3 * r / 8 := by simpa only [mem_closedBall, dist_zero_right] using hw
    have hw2 : w ∈ ball (0 : ℂ) (r / 2) := by rw [mem_ball, dist_zero_right]; linarith
    have hbc := Complex.borelCaratheodory_zero hM hL₀_diff hL₀_re hr2 hw2 (by simp [L₀])
    calc ‖L₀ w‖ ≤ 2 * M * ‖w‖ / (r / 2 - ‖w‖) := hbc
      _ ≤ 2 * M * (3 * r / 8) / (r / 8) :=
            div_le_div₀ (by positivity) (by gcongr) (by positivity) (by linarith)
      _ = 6 * M := by field_simp; ring
  have hsc_norm : ‖s - s₀‖ ≤ r / 4 := by simpa only [mem_closedBall, dist_eq_norm] using hs
  have hr8 : 0 < r / 8 := by linarith
  have hsub_cl : closedBall (s - s₀) (r / 8) ⊆ ball (0 : ℂ) (r / 2) := by
    intro w hw
    have h1 : ‖w - (s - s₀)‖ ≤ r / 8 := by simpa only [mem_closedBall, dist_eq_norm] using hw
    have h2 : ‖w‖ ≤ ‖w - (s - s₀)‖ + ‖s - s₀‖ := by
      simpa only [sub_add_cancel] using norm_add_le (w - (s - s₀)) (s - s₀)
    rw [mem_ball, dist_zero_right]; linarith
  have hsub_cl' : sphere (s - s₀) (r / 8) ⊆ closedBall (0 : ℂ) (3 * r / 8) := by
    intro w hw
    have h1 : ‖w - (s - s₀)‖ = r / 8 := by simpa only [mem_sphere, dist_eq_norm] using hw
    have h2 : ‖w‖ ≤ ‖w - (s - s₀)‖ + ‖s - s₀‖ := by
      simpa only [sub_add_cancel] using norm_add_le (w - (s - s₀)) (s - s₀)
    rw [mem_closedBall, dist_zero_right]; linarith
  have hdiffcl : DiffContOnCl ℂ L₀ (ball (s - s₀) (r / 8)) := by
    have hcl : closure (ball (s - s₀) (r / 8)) ⊆ ball (0 : ℂ) (r / 2) := by
      rw [closure_ball _ hr8.ne']; exact hsub_cl
    exact ⟨hL₀_diff.mono (ball_subset_closedBall.trans hsub_cl), hL₀_diff.continuousOn.mono hcl⟩
  have hderiv_bd := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := s - s₀)
    (R := r / 8) (C := 6 * M) hr8 hdiffcl (fun w hw ↦ hL₀_norm w (hsub_cl' hw))
  have hs_ball : s ∈ ball s₀ (r / 2) := by rw [mem_ball, dist_eq_norm]; linarith
  have hderiv_L₀ : deriv L₀ (s - s₀) = deriv L s := by
    have h1 : HasDerivAt L (deriv L s) s :=
      ((hLd s hs_ball).differentiableAt (isOpen_ball.mem_nhds hs_ball)).hasDerivAt
    have h1' : HasDerivAt L (deriv L (s₀ + (s - s₀))) (s₀ + (s - s₀)) := by
      simpa only [add_sub_cancel] using h1
    have h3 : HasDerivAt L₀ (deriv L (s₀ + (s - s₀)) * 1) (s - s₀) :=
      (h1'.comp (s - s₀) ((hasDerivAt_id (s - s₀)).const_add s₀)).sub_const (L s₀)
    rw [h3.deriv, add_sub_cancel, mul_one]
  have hderiv_L : deriv L s = logDeriv g s :=
    TauCeti.deriv_eq_logDeriv_of_eqOn_exp_comp isOpen_ball hLd hLeq hs_ball
  rw [← hderiv_L, ← hderiv_L₀]
  calc ‖deriv L₀ (s - s₀)‖ ≤ 6 * M / (r / 8) := hderiv_bd
    _ = 48 * M / r := by field_simp; ring

/-- **Titchmarsh Lemma α**: for `f` analytic on `closedBall s₀ r` with `f s₀ ≠ 0` and
`‖f z‖ ≤ exp M * ‖f s₀‖` on `closedBall s₀ r`, the zeros `Z` of `f` in `closedBall s₀ (r / 2)`
are finite, satisfy the Jensen multiplicity bound `∑ ρ ∈ Z, m(ρ) ≤ M / log 2`, and on
`closedBall s₀ (r / 4)` away from zeros,
`‖logDeriv f s - ∑ ρ ∈ Z, m(ρ) / (s - ρ)‖ ≤ 48 * M / r`. -/
theorem exists_norm_logDeriv_sub_sum_le_of_closedBall
    {f : ℂ → ℂ} {s₀ : ℂ} {r M : ℝ} (hr : 0 < r) (hM : 0 < M)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall s₀ r)) (hf0 : f s₀ ≠ 0)
    (hbound : ∀ z ∈ Metric.closedBall s₀ r, ‖f z‖ ≤ Real.exp M * ‖f s₀‖) :
    ∃ Z : Finset ℂ,
      (∀ ρ : ℂ, ρ ∈ Z ↔ ρ ∈ Metric.closedBall s₀ (r / 2) ∧ f ρ = 0) ∧
      (∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ)) ≤ M / Real.log 2 ∧
      ∀ s ∈ Metric.closedBall s₀ (r / 4), f s ≠ 0 →
        ‖logDeriv f s - ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (s - ρ)‖ ≤
          48 * M / r := by
  classical
  have hr2 : 0 < r / 2 := half_pos hr
  have hsub_half : closedBall s₀ (r / 2) ⊆ closedBall s₀ r :=
    closedBall_subset_closedBall (by linarith)
  have hsub_quarter : closedBall s₀ (r / 4) ⊆ closedBall s₀ (r / 2) :=
    closedBall_subset_closedBall (by linarith)
  -- `f` has finite analytic order everywhere on `closedBall s₀ r`.
  have hord_ne_top : ∀ z ∈ closedBall s₀ r, analyticOrderAt f z ≠ ⊤ := by
    intro z hz
    have hord0 : analyticOrderAt f s₀ ≠ ⊤ := by
      rw [(hf s₀ (mem_closedBall_self hr.le)).analyticOrderAt_eq_zero.mpr hf0]
      exact ENat.natCast_ne_top 0
    exact hf.analyticOrderAt_ne_top_of_isPreconnected (convex_closedBall s₀ r).isPreconnected
      (mem_closedBall_self hr.le) hz hord0
  have hmer_ord : ∀ z ∈ closedBall s₀ r,
      meromorphicOrderAt f z = ((analyticOrderNatAt f z : ℤ) : WithTop ℤ) := by
    intro z hz
    rw [(hf z hz).meromorphicOrderAt_eq]
    have hnat := ENat.natCast_toNat (hord_ne_top z hz)
    change (analyticOrderAt f z).map (Nat.cast : ℕ → ℤ) = _
    rw [← hnat]
    rfl
  have hord_zero_iff : ∀ z ∈ closedBall s₀ r, analyticOrderNatAt f z = 0 ↔ f z ≠ 0 := by
    intro z hz
    rw [← (hf z hz).analyticOrderAt_eq_zero, analyticOrderNatAt]
    constructor
    · intro h
      rw [← ENat.natCast_toNat (hord_ne_top z hz), h]
      rfl
    · intro h
      rw [h]
      rfl
  -- Finiteness of the zero set `Z` in `closedBall s₀ (r / 2)`.
  set K : Set ℂ := closedBall s₀ (r / 2)
  have hfK : AnalyticOnNhd ℂ f K := hf.mono hsub_half
  have hdivK : ∀ z ∈ K, MeromorphicOn.divisor f K z = (analyticOrderNatAt f z : ℤ) := by
    intro z hz
    rw [hfK.meromorphicOn.divisor_apply hz, hmer_ord z (hsub_half hz)]
    rfl
  have hfin_supp : (K ∩ Function.support (MeromorphicOn.divisor f K)).Finite :=
    MeromorphicOn.divisor_finite_inter_support_of_isCompact (isCompact_closedBall s₀ (r / 2))
      subset_rfl subset_rfl
  have hzero_eq : {ρ : ℂ | ρ ∈ K ∧ f ρ = 0} = K ∩ Function.support (MeromorphicOn.divisor f K) := by
    ext ρ
    simp only [mem_ofPred_eq, mem_inter_iff, Function.mem_support]
    constructor
    · rintro ⟨hρK, hρ0⟩
      refine ⟨hρK, ?_⟩
      rw [hdivK ρ hρK]
      exact_mod_cast (not_iff_not.mpr (hord_zero_iff ρ (hsub_half hρK))).mpr (not_not.mpr hρ0)
    · rintro ⟨hρK, hne⟩
      refine ⟨hρK, ?_⟩
      rw [hdivK ρ hρK] at hne
      have hnat : analyticOrderNatAt f ρ ≠ 0 := by exact_mod_cast hne
      exact not_not.mp ((not_iff_not.mpr (hord_zero_iff ρ (hsub_half hρK))).mp hnat)
  have hfin : {ρ : ℂ | ρ ∈ K ∧ f ρ = 0}.Finite := hzero_eq ▸ hfin_supp
  set Z : Finset ℂ := hfin.toFinset
  have hZ_mem : ∀ ρ : ℂ, ρ ∈ Z ↔ ρ ∈ K ∧ f ρ = 0 := fun ρ ↦ hfin.mem_toFinset
  -- Jensen bound for the zero multiplicity sum on `Z`.
  have hjensen : (∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ)) ≤ M / Real.log 2 := by
    set f₁ : ℂ → ℂ := fun z ↦ f z / f s₀
    have hf₁ : AnalyticOnNhd ℂ f₁ (closedBall s₀ r) :=
      fun z hz ↦ (hf z hz).div analyticAt_const hf0
    have hf₁0 : f₁ s₀ ≠ 0 := by simp [f₁, hf0]
    have hf₁_norm0 : ‖f₁ s₀‖ = 1 := by simp [f₁, div_self hf0]
    have hf₁_bd : ∀ z ∈ sphere s₀ r, ‖f₁ z‖ ≤ Real.exp M := by
      intro z hz
      have hzc : z ∈ closedBall s₀ r := sphere_subset_closedBall hz
      have hpos : 0 < ‖f s₀‖ := norm_pos_iff.mpr hf0
      rw [norm_div, div_le_iff₀ hpos]
      exact hbound z hzc
    have hzc := AnalyticOnNhd.zeroCount_le hr2 (by linarith) (Real.one_le_exp hM.le) hf₁ hf₁0
      hf₁_bd K subset_rfl
    have hdiv₁ : ∀ z ∈ K, (MeromorphicOn.divisor f₁ K z).toNat = analyticOrderNatAt f z := by
      intro z hz
      have hf₁K : AnalyticOnNhd ℂ f₁ K := hf₁.mono hsub_half
      rw [hf₁K.meromorphicOn.divisor_apply hz]
      have hmer₁ : meromorphicOrderAt f₁ z = meromorphicOrderAt f z := by
        have hEq : f₁ = (fun _ ↦ (f s₀)⁻¹) * f := by
          ext w; simp [f₁, div_eq_inv_mul]
        rw [hEq, meromorphicOrderAt_mul (analyticAt_const.meromorphicAt)
          (hf z (hsub_half hz)).meromorphicAt]
        have hc0 : meromorphicOrderAt (fun _ : ℂ ↦ (f s₀)⁻¹) z = 0 := by
          rw [(analyticAt_const (v := (f s₀)⁻¹)).meromorphicOrderAt_eq,
            (analyticAt_const (v := (f s₀)⁻¹)).analyticOrderAt_eq_zero.mpr (inv_ne_zero hf0)]
          rfl
        rw [hc0, zero_add]
      rw [hmer₁, hmer_ord z (hsub_half hz)]
      rfl
    have hcount_eq : TauCeti.zeroCount f₁ K K = ∑ ρ ∈ Z, analyticOrderNatAt f ρ := by
      rw [TauCeti.zeroCount_def]
      have hsupp : K ∩ Function.support (fun z ↦ (MeromorphicOn.divisor f₁ K z).toNat) ⊆
          (Z : Set ℂ) := by
        intro z ⟨hzK, hne⟩
        rw [Finset.mem_coe, hZ_mem]
        refine ⟨hzK, ?_⟩
        rw [Function.mem_support, hdiv₁ z hzK] at hne
        exact not_not.mp ((not_iff_not.mpr (hord_zero_iff z (hsub_half hzK))).mp hne)
      have hsubZK : (Z : Set ℂ) ⊆ K := fun z hz ↦ ((hZ_mem z).mp hz).1
      rw [finsum_mem_eq_sum_of_subset _ hsupp hsubZK]
      exact Finset.sum_congr rfl fun ρ hρ ↦ hdiv₁ ρ ((hZ_mem ρ).mp hρ).1
    rw [hcount_eq, Nat.cast_sum, hf₁_norm0, div_one, Real.log_exp] at hzc
    have hratio : r / (r / 2) = 2 := by field_simp
    rwa [hratio] at hzc
  -- Factor out the zero polynomial `P` on the open domain `U₀ = {z | AnalyticAt ℂ f z}`.
  set P : ℂ → ℂ := fun z ↦ ∏ ρ ∈ Z, (z - ρ) ^ analyticOrderNatAt f ρ
  have hP_diff : Differentiable ℂ P :=
    Differentiable.fun_finsetProd fun ρ _ ↦ (differentiable_id.sub_const ρ).pow _
  set U₀ : Set ℂ := {z : ℂ | AnalyticAt ℂ f z}
  have hU₀_open : IsOpen U₀ := isOpen_analyticAt ℂ f
  have hcb_sub_U₀ : closedBall s₀ r ⊆ U₀ := fun z hz ↦ hf z hz
  set g : ℂ → ℂ := toMeromorphicNFOn (fun z ↦ f z / P z) U₀
  have hgm : MeromorphicOn (fun z ↦ f z / P z) U₀ :=
    fun z hz ↦ hz.meromorphicAt.div (hP_diff.analyticAt z).meromorphicAt
  have hgnf : MeromorphicNFOn g U₀ := meromorphicNFOn_toMeromorphicNFOn _ _
  have hgord : ∀ z ∈ closedBall s₀ r, meromorphicOrderAt g z =
      if z ∈ Z then 0 else ((analyticOrderNatAt f z : ℤ) : WithTop ℤ) := by
    intro z hz
    dsimp only [g]
    rw [meromorphicOrderAt_toMeromorphicNFOn hgm (hcb_sub_U₀ hz),
      fun_meromorphicOrderAt_div (hf z hz).meromorphicAt (hP_diff.analyticAt z).meromorphicAt,
      meromorphicOrderAt_prod_sub_pow Z (analyticOrderNatAt f) z,
      hmer_ord z hz]
    split_ifs <;> simp
  have hg_an : AnalyticOnNhd ℂ g (closedBall s₀ r) := fun z hz ↦
    (hgnf (hcb_sub_U₀ hz)).meromorphicOrderAt_nonneg_iff_analyticAt.mp (by
      rw [hgord z hz]; split_ifs <;> simp)
  have hg_ne_half : ∀ z ∈ K, g z ≠ 0 := by
    intro z hz
    refine (hgnf (hcb_sub_U₀ (hsub_half hz))).meromorphicOrderAt_eq_zero_iff.mp ?_
    rw [hgord z (hsub_half hz)]
    by_cases hzZ : z ∈ Z
    · simp [hzZ]
    · simp only [hzZ, ↓reduceIte]
      have hnz : f z ≠ 0 := fun h0 ↦ hzZ ((hZ_mem z).mpr ⟨hz, h0⟩)
      simp [(hord_zero_iff z (hsub_half hz)).mpr hnz]
  have hP_ne_of_notMem : ∀ z : ℂ, z ∉ Z → P z ≠ 0 := fun z hzZ ↦
    Finset.prod_ne_zero_iff.mpr fun ρ hρ ↦
      pow_ne_zero _ (sub_ne_zero.mpr fun h ↦ hzZ (h ▸ hρ))
  have hprod_ev : ∀ z ∈ closedBall s₀ r, f =ᶠ[𝓝 z] fun w ↦ P w * g w := by
    intro z hz
    have hge : f =ᶠ[𝓝[≠] z] fun w ↦ P w * g w := by
      have hPne : ∀ᶠ w in 𝓝[≠] z, P w ≠ 0 := by
        have hnot : ∀ᶠ w in 𝓝[≠] z, w ∉ (Z : Set ℂ) := by
          have : ((Z : Set ℂ) \ {z})ᶜ ∈ 𝓝[≠] z :=
            nhdsWithin_le_nhds
              ((Z.finite_toSet.subset Set.sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp))
          filter_upwards [this, self_mem_nhdsWithin] with w hw hne' hwZ
          exact hw ⟨hwZ, hne'⟩
        filter_upwards [hnot] with w hw using hP_ne_of_notMem w hw
      filter_upwards [hgm.toMeromorphicNFOn_eq_self_on_nhdsNE (hcb_sub_U₀ hz), hPne]
        with w hgw hPw
      have hgw' : g w = f w / P w := hgw
      rw [hgw', mul_div_cancel₀ _ hPw]
    exact ((hf z hz).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      ((hP_diff.analyticAt z).mul (hg_an z hz)).continuousAt).mp hge
  have hprod : ∀ z ∈ closedBall s₀ r, f z = P z * g z :=
    fun z hz ↦ (hprod_ev z hz).eq_of_nhds
  -- Maximum modulus bound on `g` over `closedBall s₀ r`.
  have hg0 : g s₀ ≠ 0 := hg_ne_half s₀ (mem_closedBall_self hr2.le)
  have hP0 : P s₀ ≠ 0 := by
    intro h0
    have := hprod s₀ (mem_closedBall_self hr.le)
    rw [h0, zero_mul] at this
    exact hf0 this
  have hP_sphere : ∀ z ∈ sphere s₀ r, ‖P s₀‖ ≤ ‖P z‖ := by
    intro z hz
    have hz_norm : ‖z - s₀‖ = r := by simpa only [mem_sphere, dist_eq_norm] using hz
    simp only [P, norm_prod, norm_pow]
    refine Finset.prod_le_prod₀ (fun ρ _ ↦ by positivity) fun ρ hρ ↦ ?_
    have hρK : ρ ∈ K := ((hZ_mem ρ).mp hρ).1
    have hρ_norm : ‖ρ - s₀‖ ≤ r / 2 := by simpa only [K, mem_closedBall, dist_eq_norm] using hρK
    have hle : ‖s₀ - ρ‖ ≤ ‖z - ρ‖ := by
      have h1 : ‖s₀ - ρ‖ = ‖ρ - s₀‖ := norm_sub_rev s₀ ρ
      have h2 : ‖z - s₀‖ - ‖ρ - s₀‖ ≤ ‖(z - s₀) - (ρ - s₀)‖ := norm_sub_norm_le (z - s₀) (ρ - s₀)
      have h3 : (z - s₀) - (ρ - s₀) = z - ρ := by ring
      rw [h3, hz_norm] at h2
      linarith
    exact pow_le_pow_left₀ (norm_nonneg _) hle _
  have hg_sphere : ∀ z ∈ sphere s₀ r, ‖g z‖ ≤ Real.exp M * ‖g s₀‖ := by
    intro z hz
    have hzc : z ∈ closedBall s₀ r := sphere_subset_closedBall hz
    have hP0_pos : 0 < ‖P s₀‖ := norm_pos_iff.mpr hP0
    have hstep : ‖P s₀‖ * ‖g z‖ ≤ ‖P s₀‖ * (Real.exp M * ‖g s₀‖) := by
      calc ‖P s₀‖ * ‖g z‖ ≤ ‖P z‖ * ‖g z‖ :=
            mul_le_mul_of_nonneg_right (hP_sphere z hz) (norm_nonneg _)
        _ = ‖P z * g z‖ := (norm_mul _ _).symm
        _ = ‖f z‖ := by rw [← hprod z hzc]
        _ ≤ Real.exp M * ‖f s₀‖ := hbound z hzc
        _ = Real.exp M * ‖P s₀ * g s₀‖ := by rw [hprod s₀ (mem_closedBall_self hr.le)]
        _ = ‖P s₀‖ * (Real.exp M * ‖g s₀‖) := by rw [norm_mul]; ring
    exact le_of_mul_le_mul_left hstep hP0_pos
  have hg_cb : ∀ z ∈ closedBall s₀ r, ‖g z‖ ≤ Real.exp M * ‖g s₀‖ := by
    intro z hz
    have hdiffcl : DiffContOnCl ℂ g (ball s₀ r) := by
      refine ⟨(hg_an.mono ball_subset_closedBall).differentiableOn, ?_⟩
      rw [closure_ball s₀ hr.ne']
      exact hg_an.continuousOn
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdiffcl
      (fun w hw ↦ hg_sphere w (frontier_ball_subset_sphere hw)) ?_
    rwa [closure_ball s₀ hr.ne']
  have hg_log : ∀ z ∈ ball s₀ (r / 2), Real.log (‖g z‖ / ‖g s₀‖) ≤ M := by
    intro z hz
    have hzK : z ∈ K := ball_subset_closedBall hz
    have hpos : 0 < ‖g z‖ / ‖g s₀‖ :=
      div_pos (norm_pos_iff.mpr (hg_ne_half z hzK)) (norm_pos_iff.mpr hg0)
    rw [← Real.log_exp M]
    exact Real.log_le_log hpos ((div_le_iff₀ (norm_pos_iff.mpr hg0)).mpr (hg_cb z (hsub_half hzK)))
  -- Assemble the final statement.
  refine ⟨Z, hZ_mem, hjensen, fun s hs hfs ↦ ?_⟩
  have hsK : s ∈ K := hsub_quarter hs
  have hsc : s ∈ closedBall s₀ r := hsub_half hsK
  have hs_notZ : s ∉ Z := fun h ↦ hfs ((hZ_mem s).mp h).2
  have hPs : P s ≠ 0 := hP_ne_of_notMem s hs_notZ
  have hgs : g s ≠ 0 := hg_ne_half s hsK
  have hld_eq : logDeriv f s = logDeriv (fun w ↦ P w * g w) s := by
    simp only [logDeriv_apply]
    rw [(hprod_ev s hsc).deriv_eq, (hprod_ev s hsc).eq_of_nhds]
  have hld_mul : logDeriv (fun w ↦ P w * g w) s = logDeriv P s + logDeriv g s :=
    logDeriv_mul s hPs hgs (hP_diff.differentiableAt) (hg_an s hsc).differentiableAt
  have hld_P : logDeriv P s = ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (s - ρ) :=
    logDeriv_prod_sub_pow (analyticOrderNatAt f) (fun ρ hρ hEq ↦ hs_notZ (hEq ▸ hρ))
  rw [hld_eq, hld_mul, hld_P, add_sub_cancel_left]
  exact norm_logDeriv_le_of_nonvanishing_half_ball hr hM
    (hg_an.mono (ball_subset_closedBall.trans hsub_half)).differentiableOn
    (fun z hz ↦ hg_ne_half z (ball_subset_closedBall hz)) hs hg_log

/-! ### Section 2: Horizontal Integration of Logarithmic Derivatives -/

/-- Derivative of `x ↦ Real.log ‖h (x + t * I)‖` along a horizontal line where `h` is analytic
and nonvanishing. -/
private lemma hasDerivAt_log_norm_horiz {h : ℂ → ℂ} {u t : ℝ}
    (hh : AnalyticAt ℂ h ((u : ℂ) + (t : ℂ) * I))
    (hne : h ((u : ℂ) + (t : ℂ) * I) ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ Real.log ‖h ((x : ℂ) + (t : ℂ) * I)‖)
      (logDeriv h ((u : ℂ) + (t : ℂ) * I)).re u := by
  set z₀ : ℂ := (u : ℂ) + (t : ℂ) * I
  set c : ℂ := h z₀
  set e : ℂ → ℂ := fun w ↦ Complex.log (h (w + (t : ℂ) * I) / c)
  have hshift : HasDerivAt (fun w : ℂ ↦ w + (t : ℂ) * I) 1 (u : ℂ) :=
    (hasDerivAt_id (u : ℂ)).add_const _
  have hh_comp : HasDerivAt (fun w : ℂ ↦ h (w + (t : ℂ) * I) / c) (deriv h z₀ / c) (u : ℂ) := by
    have h1 : HasDerivAt (fun w : ℂ ↦ h (w + (t : ℂ) * I)) (deriv h z₀) (u : ℂ) := by
      simpa only [Function.comp_def, mul_one] using
        hh.differentiableAt.hasDerivAt.comp (u : ℂ) hshift
    exact h1.div_const c
  have hslit : h z₀ / c ∈ Complex.slitPlane := by
    rw [div_self hne]
    exact Complex.one_mem_slitPlane
  have he : HasDerivAt e (logDeriv h z₀) (u : ℂ) := by
    have hlog := hh_comp.clog hslit
    have hsimp : (deriv h z₀ / c) / (h z₀ / c) = logDeriv h z₀ := by
      rw [div_self hne, div_one, logDeriv_apply]
    rwa [hsimp] at hlog
  have hre : HasDerivAt (fun x : ℝ ↦ (e x).re + Real.log ‖c‖) (logDeriv h z₀).re u :=
    he.real_of_complex.add_const (Real.log ‖c‖)
  have hev : (fun x : ℝ ↦ (e x).re + Real.log ‖c‖) =ᶠ[𝓝 u]
      (fun x : ℝ ↦ Real.log ‖h ((x : ℂ) + (t : ℂ) * I)‖) := by
    have hcont : ContinuousAt (fun x : ℝ ↦ h ((x : ℂ) + (t : ℂ) * I)) u :=
      hh.continuousAt.comp (f := fun x : ℝ ↦ (x : ℂ) + (t : ℂ) * I) (by fun_prop)
    filter_upwards [hcont.eventually_ne hne] with x hx
    simp only [e, Complex.log_re, norm_div]
    rw [Real.log_div (norm_ne_zero_iff.mpr hx) (norm_ne_zero_iff.mpr hne), sub_add_cancel]
  exact hre.congr_of_eventuallyEq hev.symm

/-- **Horizontal integration of `logDeriv` via the 1D real mean value theorem**: a uniform bound
`‖logDeriv f (σ + t * I) - ∑ ρ ∈ Z, m ρ / (σ + t * I - ρ)‖ ≤ K` on `[σ₁, σ₂]` integrates to
a bound `≤ K * (σ₂ - σ)` on the difference of `Real.log ‖f‖ - ∑ m ρ * Real.log ‖· - ρ‖`
between `σ` and `σ₂`. -/
theorem abs_log_norm_sub_sum_le_of_logDeriv_bound
    {f : ℂ → ℂ} {Z : Finset ℂ} {m : ℂ → ℕ} {σ₁ σ₂ t K : ℝ}
    (hσ : σ₁ ≤ σ₂)
    (hf_an : ∀ σ ∈ Set.Icc σ₁ σ₂, AnalyticAt ℂ f ((σ : ℂ) + (t : ℂ) * Complex.I))
    (hf_ne : ∀ σ ∈ Set.Icc σ₁ σ₂, f ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ 0)
    (hZ_im : ∀ ρ ∈ Z, ρ.im ≠ t)
    (hbd : ∀ σ ∈ Set.Icc σ₁ σ₂,
      ‖logDeriv f ((σ : ℂ) + (t : ℂ) * Complex.I) -
        ∑ ρ ∈ Z, (m ρ : ℂ) / (((σ : ℂ) + (t : ℂ) * Complex.I) - ρ)‖ ≤ K) :
    ∀ σ ∈ Set.Icc σ₁ σ₂,
      |Real.log ‖f ((σ : ℂ) + (t : ℂ) * Complex.I)‖ -
        Real.log ‖f ((σ₂ : ℂ) + (t : ℂ) * Complex.I)‖ -
        ∑ ρ ∈ Z, (m ρ : ℝ) *
          (Real.log ‖((σ : ℂ) + (t : ℂ) * Complex.I) - ρ‖ -
            Real.log ‖((σ₂ : ℂ) + (t : ℂ) * Complex.I) - ρ‖)| ≤ K * (σ₂ - σ) := by
  set G : ℝ → ℝ := fun x ↦
    Real.log ‖f ((x : ℂ) + (t : ℂ) * I)‖ -
      ∑ ρ ∈ Z, (m ρ : ℝ) * Real.log ‖((x : ℂ) + (t : ℂ) * I) - ρ‖
  set G' : ℝ → ℝ := fun x ↦
    (logDeriv f ((x : ℂ) + (t : ℂ) * I) -
      ∑ ρ ∈ Z, (m ρ : ℂ) / (((x : ℂ) + (t : ℂ) * I) - ρ)).re
  have hG_deriv : ∀ x ∈ Set.Icc σ₁ σ₂, HasDerivWithinAt G (G' x) (Set.Icc σ₁ σ₂) x := by
    intro x hx
    have h1 := hasDerivAt_log_norm_horiz (hf_an x hx) (hf_ne x hx)
    have h2 : HasDerivAt
        (fun y : ℝ ↦ ∑ ρ ∈ Z, (m ρ : ℝ) * Real.log ‖((y : ℂ) + (t : ℂ) * I) - ρ‖)
        (∑ ρ ∈ Z, (m ρ : ℝ) * (1 / (((x : ℂ) + (t : ℂ) * I) - ρ)).re) x := by
      refine HasDerivAt.fun_sum fun ρ hρ ↦ ?_
      have hne_ρ : ((x : ℂ) + (t : ℂ) * I) - ρ ≠ 0 := by
        intro h0
        have him : (((x : ℂ) + (t : ℂ) * I) - ρ).im = 0 := by rw [h0]; simp
        simp only [sub_im, add_im, ofReal_im, ofReal_re, mul_im, I_re, I_im, mul_one, mul_zero,
          add_zero, zero_add] at him
        exact hZ_im ρ hρ (by linarith)
      have hsub := hasDerivAt_log_norm_horiz (h := fun z ↦ z - ρ)
        (analyticAt_id.sub analyticAt_const) hne_ρ
      have hld_sub : logDeriv (fun z : ℂ ↦ z - ρ) ((x : ℂ) + (t : ℂ) * I) =
          1 / (((x : ℂ) + (t : ℂ) * I) - ρ) := by
        rw [logDeriv_apply]
        simp
      rw [hld_sub] at hsub
      exact hsub.const_mul (m ρ : ℝ)
    have hsub := h1.sub h2
    have hderiv_eq : (logDeriv f ((x : ℂ) + (t : ℂ) * I)).re -
        ∑ ρ ∈ Z, (m ρ : ℝ) * (1 / (((x : ℂ) + (t : ℂ) * I) - ρ)).re = G' x := by
      simp only [G', sub_re, Complex.re_sum]
      congr 1
      refine Finset.sum_congr rfl fun ρ _ ↦ ?_
      rw [show (m ρ : ℂ) / (((x : ℂ) + (t : ℂ) * I) - ρ) =
        ((m ρ : ℝ) : ℂ) * (1 / (((x : ℂ) + (t : ℂ) * I) - ρ)) by
          push_cast; ring]
      simp [Complex.mul_re]
    rw [hderiv_eq] at hsub
    exact hsub.hasDerivWithinAt
  have hG'_bd : ∀ x ∈ Set.Icc σ₁ σ₂, ‖G' x‖ ≤ K := fun x hx ↦
    (Complex.abs_re_le_norm _).trans (hbd x hx)
  intro σ hσ_mem
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hG_deriv hG'_bd
    (convex_Icc σ₁ σ₂) ⟨hσ, le_rfl⟩ hσ_mem
  have hG_diff : G σ - G σ₂ =
      Real.log ‖f ((σ : ℂ) + (t : ℂ) * I)‖ - Real.log ‖f ((σ₂ : ℂ) + (t : ℂ) * I)‖ -
        ∑ ρ ∈ Z, (m ρ : ℝ) *
          (Real.log ‖((σ : ℂ) + (t : ℂ) * I) - ρ‖ -
            Real.log ‖((σ₂ : ℂ) + (t : ℂ) * I) - ρ‖) := by
    simp only [G, mul_sub, Finset.sum_sub_distrib]
    ring
  have hdist : ‖σ - σ₂‖ = σ₂ - σ := by
    rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hσ_mem.2)]
    ring
  rw [Real.norm_eq_abs, hG_diff, hdist] at hmvt
  exact hmvt

/-! ### Section 3: Titchmarsh §9.7 Measure-Exception and Existential Lower Bounds -/

/-- The nonnegative truncation `t ↦ max 0 (-Real.log |t - γ|)` is globally integrable on `ℝ`
with integral `2`. -/
private lemma integrable_posNegLog (γ : ℝ) :
    Integrable (fun t : ℝ ↦ max 0 (-Real.log |t - γ|)) volume ∧
      ∫ t : ℝ, max 0 (-Real.log |t - γ|) = 2 := by
  set φ : ℝ → ℝ := fun t ↦ max 0 (-Real.log |t - γ|)
  have hφ_ind : φ = (Set.Ioc (γ - 1) (γ + 1)).indicator (fun t ↦ -Real.log (t - γ)) := by
    ext t
    by_cases ht : t ∈ Set.Ioc (γ - 1) (γ + 1)
    · rw [Set.indicator_of_mem ht]
      simp only [φ, Real.log_abs]
      have habs : |t - γ| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hnonneg : 0 ≤ -Real.log (t - γ) := by
        rw [← Real.log_abs, neg_nonneg]
        rcases eq_or_lt_of_le (abs_nonneg (t - γ)) with h0 | hpos
        · rw [← h0, Real.log_zero]
        · exact Real.log_nonpos hpos.le habs
      exact max_eq_right hnonneg
    · rw [Set.indicator_of_notMem ht]
      simp only [φ]
      have hge : 1 ≤ |t - γ| := by
        by_contra hlt
        push Not at hlt
        have habs := abs_lt.mp hlt
        exact ht ⟨by linarith, by linarith⟩
      have hle : -Real.log |t - γ| ≤ 0 := neg_nonpos.mpr (Real.log_nonneg hge)
      exact max_eq_left hle
  have hint_ii : IntervalIntegrable (fun t : ℝ ↦ -Real.log (t - γ)) volume (γ - 1) (γ + 1) := by
    have h := (intervalIntegral.intervalIntegrable_log' (a := -1) (b := 1)).neg.comp_sub_right γ
    have h1 : γ - 1 = (-1 : ℝ) + γ := by ring
    have h2 : γ + 1 = (1 : ℝ) + γ := by ring
    simpa only [Pi.neg_apply, h1, h2] using h
  have hint_shift : IntegrableOn (fun t : ℝ ↦ -Real.log (t - γ)) (Set.Ioc (γ - 1) (γ + 1)) volume :=
    hint_ii.1
  have hint_φ : Integrable φ volume := by
    rw [hφ_ind, integrable_indicator_iff measurableSet_Ioc]
    exact hint_shift
  have hval : ∫ t : ℝ, φ t = 2 := by
    rw [hφ_ind, integral_indicator measurableSet_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : γ - 1 ≤ γ + 1),
      intervalIntegral.integral_comp_sub_right (fun u ↦ -Real.log u) γ,
      show γ - 1 - γ = -1 by ring, show γ + 1 - γ = 1 by ring,
      intervalIntegral.integral_neg, integral_log]
    norm_num
  exact ⟨hint_φ, hval⟩

/-- **Titchmarsh §9.7 measure-exception lemma**: for any `T : ℝ`, `B > 1`, finite set `Z ⊆ ℂ`,
and multiplicity weight `m : ℂ → ℕ`, there is a measurable exceptional set `E ⊆ [T, T + 1]` of
exact Lebesgue measure `1 / B` outside which `t` avoids all `ρ.im` (`ρ ∈ Z`) and
`∑ ρ ∈ Z, m ρ * Real.log |t - ρ.im| ≥ -(2 * B * ∑ ρ ∈ Z, m ρ)`. -/
theorem exists_measurableSet_measure_eq_and_sum_log_abs_sub_ge
    (T : ℝ) {B : ℝ} (hB : 1 < B) (Z : Finset ℂ) (m : ℂ → ℕ) :
    ∃ E : Set ℝ, E ⊆ Set.Icc T (T + 1) ∧ MeasurableSet E ∧
      MeasureTheory.volume E = ENNReal.ofReal (1 / B) ∧
      ∀ t ∈ Set.Icc T (T + 1) \ E,
        (∀ ρ ∈ Z, ρ.im ≠ t) ∧
        -(2 * B * ∑ ρ ∈ Z, (m ρ : ℝ)) ≤
          ∑ ρ ∈ Z, (m ρ : ℝ) * Real.log |t - ρ.im| := by
  set I : Set ℝ := Set.Icc T (T + 1)
  have hI_meas : MeasurableSet I := measurableSet_Icc
  have hI_vol : volume I = 1 := by
    simp [I, Real.volume_Icc]
  set F : ℝ → ℝ := fun t ↦ ∑ ρ ∈ Z, (m ρ : ℝ) * max 0 (-Real.log |t - ρ.im|)
  set N : ℝ := ∑ ρ ∈ Z, (m ρ : ℝ)
  have hN_nonneg : 0 ≤ N := Finset.sum_nonneg fun ρ _ ↦ Nat.cast_nonneg _
  have hF_nonneg : ∀ t : ℝ, 0 ≤ F t := fun t ↦
    Finset.sum_nonneg fun ρ _ ↦ mul_nonneg (Nat.cast_nonneg _) (le_max_left _ _)
  have hF_meas : Measurable F := by
    refine Finset.measurable_sum Z fun ρ _ ↦ measurable_const.mul ?_
    exact measurable_const.max (Real.measurable_log.comp
      (continuous_abs.measurable.comp (measurable_id.sub measurable_const))).neg
  have hF_int_univ : Integrable F volume :=
    integrable_finsetSum Z fun ρ _ ↦ (integrable_posNegLog ρ.im).1.const_mul (m ρ : ℝ)
  have hF_int_I : IntegrableOn F I volume := hF_int_univ.integrableOn
  have hF_integral_le : ∫ t in I, F t ≤ 2 * N := by
    calc ∫ t in I, F t ≤ ∫ t : ℝ, F t :=
          setIntegral_le_integral hF_int_univ (Eventually.of_forall hF_nonneg)
      _ = ∑ ρ ∈ Z, ∫ t : ℝ, (m ρ : ℝ) * max 0 (-Real.log |t - ρ.im|) :=
          integral_finsetSum Z fun ρ _ ↦ (integrable_posNegLog ρ.im).1.const_mul (m ρ : ℝ)
      _ = ∑ ρ ∈ Z, (m ρ : ℝ) * 2 := by
          refine Finset.sum_congr rfl fun ρ _ ↦ ?_
          rw [integral_const_mul, (integrable_posNegLog ρ.im).2]
      _ = 2 * N := by rw [← Finset.sum_mul, mul_comm]
  -- Define the initial exceptional set `E₀ ⊆ I` of measure `≤ 1 / B`.
  set S_im : Set ℝ := (↑(Z.image (fun ρ : ℂ ↦ ρ.im)) : Set ℝ) ∩ I
  have hS_im_fin : S_im.Finite := (Z.image (fun ρ : ℂ ↦ ρ.im)).finite_toSet.inter_of_left I
  have hS_im_meas : MeasurableSet S_im := hS_im_fin.measurableSet
  have hS_im_vol : volume S_im = 0 := hS_im_fin.measure_zero volume
  set E₁ : Set ℝ := if N = 0 then ∅ else I ∩ {t : ℝ | 2 * B * N ≤ F t}
  have hE₁_sub : E₁ ⊆ I := by
    dsimp only [E₁]; split_ifs
    · exact empty_subset _
    · exact inter_subset_left
  have hE₁_meas : MeasurableSet E₁ := by
    dsimp only [E₁]; split_ifs
    · exact MeasurableSet.empty
    · exact hI_meas.inter (hF_meas measurableSet_Ici)
  have hE₁_vol : volume E₁ ≤ ENNReal.ofReal (1 / B) := by
    dsimp only [E₁]; split_ifs with hN0
    · simp
    · have hN_pos : 0 < N := lt_of_le_of_ne hN_nonneg (Ne.symm hN0)
      have hB_pos : 0 < B := zero_lt_one.trans hB
      have hε_pos : 0 < 2 * B * N := by positivity
      have hmarkov := MeasureTheory.mul_meas_ge_le_integral_of_nonneg
        (μ := volume.restrict I) (Eventually.of_forall hF_nonneg) hF_int_I (2 * B * N)
      have hreal_le : (volume.restrict I).real {t : ℝ | 2 * B * N ≤ F t} ≤ 1 / B := by
        have h1 : (2 * B * N) * (volume.restrict I).real {t : ℝ | 2 * B * N ≤ F t} ≤ 2 * N :=
          hmarkov.trans hF_integral_le
        have h2 : (volume.restrict I).real {t : ℝ | 2 * B * N ≤ F t} ≤ (2 * N) / (2 * B * N) :=
          (le_div_iff₀' hε_pos).mpr h1
        have h3 : (2 * N) / (2 * B * N) = 1 / B := by field_simp
        rwa [h3] at h2
      have hmeas_ge : MeasurableSet {t : ℝ | 2 * B * N ≤ F t} := hF_meas measurableSet_Ici
      have hvol_eq : volume (I ∩ {t : ℝ | 2 * B * N ≤ F t}) =
          (volume.restrict I) {t : ℝ | 2 * B * N ≤ F t} := by
        rw [Measure.restrict_apply hmeas_ge, Set.inter_comm]
      have hfin_vol : (volume.restrict I) {t : ℝ | 2 * B * N ≤ F t} ≠ ⊤ := by
        rw [← hvol_eq]
        exact ne_top_of_le_ne_top (by simp [hI_vol]) (measure_mono inter_subset_left)
      rw [hvol_eq, ← ENNReal.ofReal_toReal hfin_vol]
      exact ENNReal.ofReal_le_ofReal hreal_le
  set E₀ : Set ℝ := E₁ ∪ S_im
  have hE₀_sub : E₀ ⊆ I := union_subset hE₁_sub inter_subset_right
  have hE₀_meas : MeasurableSet E₀ := hE₁_meas.union hS_im_meas
  have hE₀_vol : volume E₀ ≤ ENNReal.ofReal (1 / B) := by
    calc volume E₀ ≤ volume E₁ + volume S_im := measure_union_le E₁ S_im
      _ = volume E₁ := by rw [hS_im_vol, add_zero]
      _ ≤ ENNReal.ofReal (1 / B) := hE₁_vol
  -- Enlarge `E₀` continuously to `E = E₀ ∪ Icc T x` of exact measure `1 / B`.
  set g : ℝ → ℝ := fun x ↦ (volume (E₀ ∪ Set.Icc T x)).toReal
  have hg_cont : Continuous g := by
    refine LipschitzWith.continuous (K := 1) fun x y ↦ ?_
    rw [ENNReal.coe_one, one_mul, edist_dist, edist_dist]
    have hfin_set : ∀ z : ℝ, volume (E₀ ∪ Set.Icc T z) ≠ ⊤ := fun z ↦
      ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ne_top_of_le_ne_top (by simp [hI_vol])
        (measure_mono hE₀_sub), by simp [Real.volume_Icc]⟩) (measure_union_le _ _)
    have hstep : ∀ a b : ℝ, a ≤ b → g b - g a ≤ b - a := by
      intro a b hab
      have hsub : E₀ ∪ Set.Icc T b ⊆ (E₀ ∪ Set.Icc T a) ∪ Set.Ioc a b := by
        intro u hu
        rcases hu with hu | ⟨hTu, hub⟩
        · exact Or.inl (Or.inl hu)
        · by_cases hua : u ≤ a
          · exact Or.inl (Or.inr ⟨hTu, hua⟩)
          · push Not at hua
            exact Or.inr ⟨hua, hub⟩
      have hle : volume (E₀ ∪ Set.Icc T b) ≤ volume (E₀ ∪ Set.Icc T a) + volume (Set.Ioc a b) :=
        (measure_mono hsub).trans (measure_union_le _ _)
      have htoReal : g b ≤ g a + (volume (Set.Ioc a b)).toReal := by
        calc g b ≤ (volume (E₀ ∪ Set.Icc T a) + volume (Set.Ioc a b)).toReal :=
              ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin_set a, by simp [Real.volume_Ioc]⟩)
                hle
          _ = g a + (volume (Set.Ioc a b)).toReal :=
              ENNReal.toReal_add (hfin_set a) (by simp [Real.volume_Ioc])
      have hIoc_real : (volume (Set.Ioc a b)).toReal = b - a := by
        rw [Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
      linarith
    have hmono : ∀ a b : ℝ, a ≤ b → g a ≤ g b := fun a b hab ↦
      ENNReal.toReal_mono (hfin_set b)
        (measure_mono (union_subset_union_right E₀ (Icc_subset_Icc_right hab)))
    rw [ENNReal.ofReal_le_ofReal_iff dist_nonneg, Real.dist_eq, Real.dist_eq]
    rcases le_total x y with hxy | hyx
    · rw [abs_of_nonpos (sub_nonpos.mpr (hmono x y hxy)),
        abs_of_nonpos (sub_nonpos.mpr hxy)]
      linarith [hstep x y hxy]
    · rw [abs_of_nonneg (sub_nonneg.mpr (hmono y x hyx)),
        abs_of_nonneg (sub_nonneg.mpr hyx)]
      linarith [hstep y x hyx]
  have hgT : g T ≤ 1 / B := by
    have hvolT : volume (E₀ ∪ Set.Icc T T) = volume E₀ := by
      rw [Set.Icc_self]
      exact le_antisymm
        ((measure_union_le E₀ {T}).trans (by simp [measure_singleton]))
        (measure_mono subset_union_left)
    have hE₀_fin : volume E₀ ≠ ⊤ := ne_top_of_le_ne_top (by simp [hI_vol]) (measure_mono hE₀_sub)
    dsimp only [g]
    rw [hvolT]
    have hB_pos : 0 < B := zero_lt_one.trans hB
    exact (ENNReal.toReal_le_toReal hE₀_fin ENNReal.ofReal_ne_top).mpr hE₀_vol |>.trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hgT1 : 1 / B ≤ g (T + 1) := by
    have hunion : E₀ ∪ Set.Icc T (T + 1) = I := Set.union_eq_right.mpr hE₀_sub
    dsimp only [g]
    rw [hunion, hI_vol, ENNReal.toReal_one]
    exact (div_le_one (zero_lt_one.trans hB)).mpr hB.le
  obtain ⟨x, hxI, hgx⟩ := intermediate_value_Icc (by linarith : T ≤ T + 1) hg_cont.continuousOn
    ⟨hgT, hgT1⟩
  set E : Set ℝ := E₀ ∪ Set.Icc T x
  have hE_sub : E ⊆ I := union_subset hE₀_sub (Icc_subset_Icc_right hxI.2)
  have hE_meas : MeasurableSet E := hE₀_meas.union measurableSet_Icc
  have hE_vol : volume E = ENNReal.ofReal (1 / B) := by
    have hE_fin : volume E ≠ ⊤ := ne_top_of_le_ne_top (by simp [hI_vol]) (measure_mono hE_sub)
    rw [← ENNReal.ofReal_toReal hE_fin]
    exact congrArg ENNReal.ofReal hgx
  refine ⟨E, hE_sub, hE_meas, hE_vol, fun t ⟨htI, htE⟩ ↦ ?_⟩
  have htE₀ : t ∉ E₀ := fun h ↦ htE (Or.inl h)
  have htE₁ : t ∉ E₁ := fun h ↦ htE₀ (Or.inl h)
  have htSim : t ∉ S_im := fun h ↦ htE₀ (Or.inr h)
  refine ⟨?_, ?_⟩
  · intro ρ hρ hEq
    exact htSim ⟨Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨ρ, hρ, hEq⟩), htI⟩
  · have hFt_le : F t ≤ 2 * B * N := by
      by_cases hN0 : N = 0
      · have hm0 : ∀ ρ ∈ Z, (m ρ : ℝ) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun ρ _ ↦ Nat.cast_nonneg _).mp hN0
        have hFt0 : F t = 0 :=
          Finset.sum_eq_zero fun ρ hρ ↦ by rw [hm0 ρ hρ, zero_mul]
        rw [hFt0, hN0, mul_zero]
      · simp only [E₁, hN0, ↓reduceIte, mem_inter_iff, mem_ofPred_eq, htI, true_and] at htE₁
        exact le_of_not_ge htE₁
    have hsum_le : -F t ≤ ∑ ρ ∈ Z, (m ρ : ℝ) * Real.log |t - ρ.im| := by
      simp only [F, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun ρ _ ↦ ?_
      rw [← mul_neg]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      exact neg_le.mp (le_max_right 0 (-Real.log |t - ρ.im|))
    linarith

/-- **Titchmarsh §9.7 existential lemma**: on every open unit interval `(T, T + 1)`, there exists
`t` avoiding all `ρ.im` (`ρ ∈ Z`) with
`∑ ρ ∈ Z, m ρ * Real.log |t - ρ.im| ≥ -(4 * ∑ ρ ∈ Z, m ρ)`. -/
theorem exists_mem_Ioo_sum_log_abs_sub_ge
    (T : ℝ) (Z : Finset ℂ) (m : ℂ → ℕ) :
    ∃ t ∈ Set.Ioo T (T + 1),
      (∀ ρ ∈ Z, ρ.im ≠ t) ∧
      -(4 * ∑ ρ ∈ Z, (m ρ : ℝ)) ≤
        ∑ ρ ∈ Z, (m ρ : ℝ) * Real.log |t - ρ.im| := by
  obtain ⟨E, _hE_sub, _hE_meas, hE_vol, hE_prop⟩ :=
    exists_measurableSet_measure_eq_and_sum_log_abs_sub_ge T (by norm_num : (1 : ℝ) < 2) Z m
  have hne : (Set.Ioo T (T + 1) \ E).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    have hle : volume (Set.Ioo T (T + 1)) ≤ volume E := measure_mono hemp
    rw [Real.volume_Ioo, add_sub_cancel_left, hE_vol] at hle
    have h12 : (1 : ℝ) ≤ 1 / 2 := (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp hle
    norm_num at h12
  obtain ⟨t, htIoo, htE⟩ := hne
  have ⟨hav, hbd⟩ := hE_prop t ⟨Ioo_subset_Icc_self htIoo, htE⟩
  refine ⟨t, htIoo, hav, ?_⟩
  linarith

/-! ### Section 4: Iterated Derivative Bounds for `1 / f` and Cauchy's Estimate -/

/-- Explicit Leibniz-rule bound `‖iteratedDeriv m (f ·)⁻¹ s‖ ≤ 2 ^ m * m! * M ^ m * L ^ (-(m + 1))`
for a locally analytic function `f` with `L ≤ ‖f s‖` (`0 < L ≤ 1`) and `‖iteratedDeriv j f s‖ ≤ M`
(`1 ≤ M`) for all `j ≤ m`. -/
private lemma norm_iteratedDeriv_inv_le_explicit (m : ℕ) :
    ∀ {f : ℂ → ℂ} {s : ℂ} {L M : ℝ},
      AnalyticAt ℂ f s → 0 < L → L ≤ 1 → L ≤ ‖f s‖ → 1 ≤ M →
      (∀ j ≤ m, ‖iteratedDeriv j f s‖ ≤ M) →
      ‖iteratedDeriv m (fun z ↦ (f z)⁻¹) s‖ ≤
        (2 : ℝ) ^ m * (m.factorial : ℝ) * M ^ m * L ^ (-(m + 1 : ℤ)) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro f s L M hf hL hL1 hfs hM hderiv
    have hf_ne : f s ≠ 0 := norm_pos_iff.mp (hL.trans_le hfs)
    cases m with
    | zero =>
      simp only [iteratedDeriv_zero, norm_inv, pow_zero, Nat.factorial_zero, Nat.cast_one,
        Nat.cast_zero, mul_one, one_mul, zero_add, zpow_neg, zpow_one]
      exact inv_anti₀ hL hfs
    | succ k =>
      set g : ℂ → ℂ := fun z ↦ (f z)⁻¹
      have hg_an : AnalyticAt ℂ g s := hf.inv hf_ne
      have hfg_ev : f * g =ᶠ[𝓝 s] fun _ : ℂ ↦ (1 : ℂ) := by
        filter_upwards [hf.continuousAt.eventually_ne hf_ne] with z hz
        simp [g, mul_inv_cancel₀ hz]
      have hprod_zero : iteratedDeriv (k + 1) (f * g) s = 0 := by
        rw [hfg_ev.iteratedDeriv_eq (k + 1), iteratedDeriv_const]
        simp
      have hleib := iteratedDeriv_mul (n := k + 1)
        (hf.contDiffAt.of_le le_top) (hg_an.contDiffAt.of_le le_top)
      rw [hprod_zero, Finset.sum_range_succ'] at hleib
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDeriv_zero,
        Nat.sub_zero] at hleib
      have hfg_eq : f s * iteratedDeriv (k + 1) g s =
          -(∑ i ∈ Finset.range (k + 1), ((k + 1).choose (i + 1) : ℂ) *
            iteratedDeriv (i + 1) f s * iteratedDeriv (k - i) g s) := by
        have hsub : ∀ i : ℕ, k + 1 - (i + 1) = k - i := fun i ↦ Nat.succ_sub_succ k i
        simp only [hsub] at hleib
        exact eq_neg_of_add_eq_zero_right hleib.symm
      have hsum_bd : ‖f s * iteratedDeriv (k + 1) g s‖ ≤
          (2 : ℝ) ^ (k + 1) * ((k + 1).factorial : ℝ) * M ^ (k + 1) * L ^ (-(k + 1 : ℤ)) := by
        rw [hfg_eq, norm_neg]
        calc ‖∑ i ∈ Finset.range (k + 1), ((k + 1).choose (i + 1) : ℂ) *
                iteratedDeriv (i + 1) f s * iteratedDeriv (k - i) g s‖
            ≤ ∑ i ∈ Finset.range (k + 1), ‖((k + 1).choose (i + 1) : ℂ) *
                iteratedDeriv (i + 1) f s * iteratedDeriv (k - i) g s‖ := norm_sum_le _ _
          _ ≤ ∑ i ∈ Finset.range (k + 1), (((k + 1).factorial : ℝ) * (2 : ℝ) ^ (k - i)) *
                (M ^ (k + 1) * L ^ (-(k + 1 : ℤ))) := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              have hi_lt : i < k + 1 := Finset.mem_range.mp hi
              have hj_lt : k - i < k + 1 := by omega
              have hj_le : k - i + 1 ≤ k + 1 := by omega
              have hchoose_fac : ((k + 1).choose (i + 1) : ℝ) * ((k - i).factorial : ℝ) ≤
                  ((k + 1).factorial : ℝ) := by
                have hnat : (k + 1).choose (i + 1) * (k - i).factorial ≤ (k + 1).factorial := by
                  have hmul := Nat.choose_mul_factorial_mul_factorial (Nat.succ_le_of_lt hi_lt)
                  rw [Nat.succ_sub_succ] at hmul
                  have hpos : 1 ≤ (i + 1).factorial := Nat.factorial_pos _
                  calc (k + 1).choose (i + 1) * (k - i).factorial
                      ≤ (k + 1).choose (i + 1) * (i + 1).factorial * (k - i).factorial := by
                        rw [mul_assoc, mul_comm (i + 1).factorial, ← mul_assoc]
                        exact Nat.le_mul_of_pos_right _ hpos
                    _ = (k + 1).factorial := hmul
                exact_mod_cast hnat
              have hih := ih (k - i) hj_lt hf hL hL1 hfs hM
                (fun j hj ↦ hderiv j (hj.trans hj_lt.le))
              have hM_mono : M * M ^ (k - i) ≤ M ^ (k + 1) := by
                rw [← pow_succ']
                exact pow_le_pow_right₀ hM hj_le
              have hL_mono : L ^ (-((k - i : ℕ) + 1 : ℤ)) ≤ L ^ (-(k + 1 : ℤ)) := by
                rw [zpow_neg, zpow_neg, ← inv_zpow, ← inv_zpow]
                have hinv1 : 1 ≤ L⁻¹ := one_le_inv₀ hL |>.mpr hL1
                have hexp : ((k - i : ℕ) + 1 : ℤ) ≤ (k + 1 : ℤ) := by exact_mod_cast hj_le
                exact zpow_le_zpow_right₀ hinv1 hexp
              rw [norm_mul, norm_mul, Complex.norm_natCast]
              calc ((k + 1).choose (i + 1) : ℝ) * ‖iteratedDeriv (i + 1) f s‖ *
                    ‖iteratedDeriv (k - i) g s‖
                  ≤ ((k + 1).choose (i + 1) : ℝ) * M *
                      ((2 : ℝ) ^ (k - i) * ((k - i).factorial : ℝ) *
                        M ^ (k - i) * L ^ (-((k - i : ℕ) + 1 : ℤ))) := by
                    gcongr
                    exact hderiv (i + 1) hi_lt
                _ = (((k + 1).choose (i + 1) : ℝ) * ((k - i).factorial : ℝ)) *
                      (2 : ℝ) ^ (k - i) * ((M * M ^ (k - i)) * L ^ (-((k - i : ℕ) + 1 : ℤ))) := by
                    ring
                _ ≤ ((k + 1).factorial : ℝ) * (2 : ℝ) ^ (k - i) *
                      (M ^ (k + 1) * L ^ (-(k + 1 : ℤ))) := by
                    gcongr
          _ = (((k + 1).factorial : ℝ) * ∑ i ∈ Finset.range (k + 1), (2 : ℝ) ^ (k - i)) *
                (M ^ (k + 1) * L ^ (-(k + 1 : ℤ))) := by
              rw [← Finset.sum_mul, ← Finset.mul_sum]
          _ ≤ (2 : ℝ) ^ (k + 1) * ((k + 1).factorial : ℝ) * M ^ (k + 1) * L ^ (-(k + 1 : ℤ)) := by
              have hgeom : ∑ i ∈ Finset.range (k + 1), (2 : ℝ) ^ (k - i) ≤ (2 : ℝ) ^ (k + 1) := by
                have hrefl : ∑ i ∈ Finset.range (k + 1), (2 : ℝ) ^ (k - i) =
                    ∑ j ∈ Finset.range (k + 1), (2 : ℝ) ^ j := by
                  simpa only [Nat.succ_sub_one] using
                    Finset.sum_range_reflect (fun j : ℕ ↦ (2 : ℝ) ^ j) (k + 1)
                rw [hrefl, geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
                linarith
              have hfac_nn : 0 ≤ ((k + 1).factorial : ℝ) := Nat.cast_nonneg _
              have hML_nn : 0 ≤ M ^ (k + 1) * L ^ (-(k + 1 : ℤ)) := by positivity
              calc (((k + 1).factorial : ℝ) * ∑ i ∈ Finset.range (k + 1), (2 : ℝ) ^ (k - i)) *
                      (M ^ (k + 1) * L ^ (-(k + 1 : ℤ)))
                  ≤ (((k + 1).factorial : ℝ) * (2 : ℝ) ^ (k + 1)) *
                      (M ^ (k + 1) * L ^ (-(k + 1 : ℤ))) := by gcongr
                _ = (2 : ℝ) ^ (k + 1) * ((k + 1).factorial : ℝ) * M ^ (k + 1) *
                      L ^ (-(k + 1 : ℤ)) := by ring
      have hL_step : L * ‖iteratedDeriv (k + 1) g s‖ ≤
          (2 : ℝ) ^ (k + 1) * ((k + 1).factorial : ℝ) * M ^ (k + 1) * L ^ (-(k + 1 : ℤ)) :=
        (mul_le_mul_of_nonneg_right hfs (norm_nonneg _)).trans
          ((norm_mul (f s) (iteratedDeriv (k + 1) g s)).symm.trans_le hsum_bd)
      have hdiv := (le_div_iff₀' hL).mpr hL_step
      have hpow_eq : L ^ (-(k + 1 : ℤ)) / L = L ^ (-((k + 1 : ℕ) + 1 : ℤ)) := by
        rw [div_eq_mul_inv, ← zpow_neg_one, ← zpow_add₀ hL.ne']
        congr 1
      calc ‖iteratedDeriv (k + 1) g s‖
          ≤ ((2 : ℝ) ^ (k + 1) * ((k + 1).factorial : ℝ) * M ^ (k + 1) *
              L ^ (-(k + 1 : ℤ))) / L := hdiv
        _ = (2 : ℝ) ^ (k + 1) * ((k + 1).factorial : ℝ) * M ^ (k + 1) *
              (L ^ (-(k + 1 : ℤ)) / L) := by ring
        _ = (2 : ℝ) ^ (k + 1) * ((k + 1).factorial : ℝ) * M ^ (k + 1) *
              L ^ (-((k + 1 : ℕ) + 1 : ℤ)) := by rw [hpow_eq]

/-- **Iterated derivative bound for reciprocals**: for every `m : ℕ`, there exists `C > 0`
(depending only on `m`) such that if `f` is analytic at `s` with `0 < L ≤ 1`, `L ≤ ‖f s‖`,
`1 ≤ M`, and `‖iteratedDeriv j f s‖ ≤ M` for all `j ≤ m`, then
`‖iteratedDeriv m (fun z ↦ (f z)⁻¹) s‖ ≤ C * M ^ m * L ^ (-(m + 1 : ℤ))`. -/
theorem exists_norm_iteratedDeriv_inv_le (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : ℂ → ℂ} {s : ℂ} {L M : ℝ},
      AnalyticAt ℂ f s → 0 < L → L ≤ 1 → L ≤ ‖f s‖ → 1 ≤ M →
      (∀ j ≤ m, ‖iteratedDeriv j f s‖ ≤ M) →
      ‖iteratedDeriv m (fun z ↦ (f z)⁻¹) s‖ ≤ C * M ^ m * L ^ (-(m + 1 : ℤ)) :=
  ⟨(2 : ℝ) ^ m * (m.factorial : ℝ), by positivity, norm_iteratedDeriv_inv_le_explicit m⟩

/-- **Cauchy's estimate on a closed ball**: if `f` is analytic on `closedBall s r` (`r > 0`) and
bounded by `M` there, then `‖iteratedDeriv j f s‖ ≤ j! * M / r ^ j`. -/
theorem norm_iteratedDeriv_le_of_closedBall_bound
    {f : ℂ → ℂ} {s : ℂ} {r M : ℝ} (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall s r))
    (hM : ∀ z ∈ Metric.closedBall s r, ‖f z‖ ≤ M) (j : ℕ) :
    ‖iteratedDeriv j f s‖ ≤ (j.factorial : ℝ) * M / r ^ j := by
  have hdiffcl : DiffContOnCl ℂ f (ball s r) := by
    refine ⟨(hf.mono ball_subset_closedBall).differentiableOn, ?_⟩
    rw [closure_ball s hr.ne']
    exact hf.continuousOn
  exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hr hdiffcl
    fun z hz ↦ hM z (sphere_subset_closedBall hz)

end TauCeti.LFunctions
