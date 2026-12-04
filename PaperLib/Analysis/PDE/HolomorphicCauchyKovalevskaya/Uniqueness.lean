/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.HolomorphicCauchyKovalevskaya.Majorants
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.ODE.Gronwall

/-!
# Holomorphic Semilinear Cauchy–Kovalevskaya Uniqueness and Complex Grönwall Bounds

This module proves uniqueness of complex-analytic solutions for first-order in time, first-order in
space semilinear Cauchy problems on an arbitrary complex Banach space `E`:
$$\partial_t u(x, t) = A\bigl(\partial_x u(x, t)\bigr) + P(u(x, t)), \quad u(x, t_0) = \varphi(x),$$
together with 1D complex linear homogeneous ODE uniqueness along open discs via radial pullback
and Grönwall's inequality, and concrete positive and sharpness witnesses.

## Main declarations

* `Complex.eqOn_of_analyticOnNhd_cauchyKovalevskaya`: uniqueness of holomorphic solutions on open
  product domains `U₁ ×ˢ U₂` with `U₂` preconnected and `t₀ ∈ U₂`.
* `Complex.eq_zero_of_norm_deriv_le_mul_norm_complex` and
  `Complex.eq_zero_of_linear_homog_ode_complex`: 1D complex ODE uniqueness on open discs.
* `Complex.analyticOnNhd_inv_sub_solves_riccati`, `Complex.not_solves_riccati_snd`, and
  `Complex.exp_ne_zero_at_zero`: nontrivial positive and sharpness witnesses.
-/

@[expose] public section

open Filter Metric Set Topology

namespace Complex

/-! ### 4. Holomorphic Cauchy–Kovalevskaya Uniqueness -/

section UniquenessProof

private lemma deriv_fst_eq_fderiv_of_analyticAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {u : ℂ × ℂ → E} {x t : ℂ} (hu : AnalyticAt ℂ u (x, t)) :
    deriv (fun y ↦ u (y, t)) x = fderiv ℂ u (x, t) (1, 0) := by
  have hline : HasDerivAt (fun y : ℂ ↦ (y, t)) (1, 0) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x t)
  exact (hu.differentiableAt.hasFDerivAt.comp_hasDerivAt x hline).deriv

private lemma deriv_snd_eq_fderiv_of_analyticAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {u : ℂ × ℂ → E} {x t : ℂ} (hu : AnalyticAt ℂ u (x, t)) :
    deriv (fun s ↦ u (x, s)) t = fderiv ℂ u (x, t) (0, 1) := by
  have hline : HasDerivAt (fun s : ℂ ↦ (x, s)) (0, 1) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  exact (hu.differentiableAt.hasFDerivAt.comp_hasDerivAt t hline).deriv

private lemma analyticOnNhd_partial_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {U₁ U₂ : Set ℂ} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    {u : ℂ × ℂ → E} (hu : AnalyticOnNhd ℂ u (U₁ ×ˢ U₂)) :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦ deriv (fun y ↦ u (y, p.2)) p.1) (U₁ ×ˢ U₂) := by
  have hfd : AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦ fderiv ℂ u p ((1 : ℂ), (0 : ℂ))) (U₁ ×ˢ U₂) :=
    (ContinuousLinearMap.apply ℂ E ((1 : ℂ), (0 : ℂ))).comp_analyticOnNhd hu.fderiv
  refine hfd.congr (hU₁.prod hU₂) fun p hp ↦ ?_
  exact (deriv_fst_eq_fderiv_of_analyticAt (hu p hp)).symm

private lemma analyticOnNhd_partial_snd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {U₁ U₂ : Set ℂ} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    {u : ℂ × ℂ → E} (hu : AnalyticOnNhd ℂ u (U₁ ×ˢ U₂)) :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦ deriv (fun s ↦ u (p.1, s)) p.2) (U₁ ×ˢ U₂) := by
  have hfd : AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦ fderiv ℂ u p ((0 : ℂ), (1 : ℂ))) (U₁ ×ˢ U₂) :=
    (ContinuousLinearMap.apply ℂ E ((0 : ℂ), (1 : ℂ))).comp_analyticOnNhd hu.fderiv
  refine hfd.congr (hU₁.prod hU₂) fun p hp ↦ ?_
  exact (deriv_snd_eq_fderiv_of_analyticAt (hu p hp)).symm

private lemma deriv_fst_snd_eq_snd_fst_of_analyticAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {f : ℂ × ℂ → E} {x t : ℂ} (hf : AnalyticAt ℂ f (x, t)) :
    deriv (fun s ↦ deriv (fun y ↦ f (y, s)) x) t =
      deriv (fun y ↦ deriv (fun s ↦ f (y, s)) t) x := by
  have hev_s : (fun s ↦ deriv (fun y ↦ f (y, s)) x) =ᶠ[𝓝 t]
      fun s ↦ fderiv ℂ f (x, s) ((1 : ℂ), (0 : ℂ)) := by
    have hcont : ContinuousAt (fun s ↦ (x, s)) t :=
      (continuous_const.prodMk continuous_id).continuousAt
    filter_upwards [hcont.eventually hf.eventually_analyticAt] with s hs
    exact deriv_fst_eq_fderiv_of_analyticAt hs
  have hev_y : (fun y ↦ deriv (fun s ↦ f (y, s)) t) =ᶠ[𝓝 x]
      fun y ↦ fderiv ℂ f (y, t) ((0 : ℂ), (1 : ℂ)) := by
    have hcont : ContinuousAt (fun y ↦ (y, t)) x :=
      (continuous_id.prodMk continuous_const).continuousAt
    filter_upwards [hcont.eventually hf.eventually_analyticAt] with y hy
    exact deriv_snd_eq_fderiv_of_analyticAt hy
  have hfd : DifferentiableAt ℂ (fderiv ℂ f) (x, t) := hf.fderiv.differentiableAt
  have h1 : deriv (fun s ↦ fderiv ℂ f (x, s) ((1 : ℂ), (0 : ℂ))) t =
      fderiv ℂ (fderiv ℂ f) (x, t) ((0 : ℂ), (1 : ℂ)) ((1 : ℂ), (0 : ℂ)) := by
    have hline : HasDerivAt (fun s : ℂ ↦ (x, s)) (0, 1) t :=
      (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
    have hcomp : HasDerivAt (fun s ↦ fderiv ℂ f (x, s) ((1 : ℂ), (0 : ℂ)))
        (((ContinuousLinearMap.apply ℂ E ((1 : ℂ), (0 : ℂ))).comp
          (fderiv ℂ (fderiv ℂ f) (x, t))) ((0 : ℂ), (1 : ℂ))) t :=
      ((ContinuousLinearMap.apply ℂ E ((1 : ℂ), (0 : ℂ))).hasFDerivAt.comp (x, t)
        hfd.hasFDerivAt).comp_hasDerivAt t hline
    exact hcomp.deriv
  have h2 : deriv (fun y ↦ fderiv ℂ f (y, t) ((0 : ℂ), (1 : ℂ))) x =
      fderiv ℂ (fderiv ℂ f) (x, t) ((1 : ℂ), (0 : ℂ)) ((0 : ℂ), (1 : ℂ)) := by
    have hline : HasDerivAt (fun y : ℂ ↦ (y, t)) (1, 0) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x t)
    have hfd_app : HasFDerivAt (fun p : ℂ × ℂ ↦ fderiv ℂ f p ((0 : ℂ), (1 : ℂ)))
        ((ContinuousLinearMap.apply ℂ E ((0 : ℂ), (1 : ℂ))).comp (fderiv ℂ (fderiv ℂ f) (x, t)))
        (x, t) :=
      (ContinuousLinearMap.apply ℂ E ((0 : ℂ), (1 : ℂ))).hasFDerivAt.comp (x, t) hfd.hasFDerivAt
    exact (hfd_app.comp_hasDerivAt x hline).deriv
  rw [hev_s.deriv_eq, hev_y.deriv_eq, h1, h2]
  have hsymm : IsSymmSndFDerivAt ℂ f (x, t) :=
    (hf.contDiffAt (n := (2 : ℕ))).isSymmSndFDerivAt (by simp)
  exact hsymm.eq ((0 : ℂ), (1 : ℂ)) ((1 : ℂ), (0 : ℂ))

private lemma analyticOnNhd_iteratedDeriv_snd {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {U₁ U₂ : Set ℂ} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    {u : ℂ × ℂ → E} (hu : AnalyticOnNhd ℂ u (U₁ ×ˢ U₂)) :
    ∀ b : ℕ, AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦ iteratedDeriv b (fun s ↦ u (p.1, s)) p.2)
      (U₁ ×ˢ U₂)
  | 0 => by simpa only [iteratedDeriv_zero] using hu
  | b + 1 => by
    have ih := analyticOnNhd_iteratedDeriv_snd hU₁ hU₂ hu b
    simpa only [iteratedDeriv_succ] using analyticOnNhd_partial_snd hU₁ hU₂ ih

private lemma iteratedDeriv_snd_deriv_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {U₁ U₂ : Set ℂ} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    {u : ℂ × ℂ → E} (hu : AnalyticOnNhd ℂ u (U₁ ×ˢ U₂)) :
    ∀ b : ℕ, ∀ x ∈ U₁, ∀ t ∈ U₂,
      iteratedDeriv b (fun s ↦ deriv (fun y ↦ u (y, s)) x) t =
        deriv (fun y ↦ iteratedDeriv b (fun s ↦ u (y, s)) t) x
  | 0, _x, _hx, _t, _ht => by simp only [iteratedDeriv_zero]
  | b + 1, x, hx, t, ht => by
    have ih := iteratedDeriv_snd_deriv_fst hU₁ hU₂ hu b
    rw [iteratedDeriv_succ]
    have hev : (fun s ↦ iteratedDeriv b (fun τ ↦ deriv (fun y ↦ u (y, τ)) x) s) =ᶠ[𝓝 t]
        fun s ↦ deriv (fun y ↦ iteratedDeriv b (fun τ ↦ u (y, τ)) s) x :=
      Filter.eventually_of_mem (hU₂.mem_nhds ht) fun s hs ↦ ih x hx s hs
    rw [hev.deriv_eq]
    have hTb := analyticOnNhd_iteratedDeriv_snd hU₁ hU₂ hu b (x, t) ⟨hx, ht⟩
    simpa only [iteratedDeriv_succ] using deriv_fst_snd_eq_snd_fst_of_analyticAt hTb

private lemma iteratedDeriv_map_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (A : E →L[ℂ] E) {f : ℂ → E} {t₀ : ℂ} (hf : AnalyticAt ℂ f t₀) (n : ℕ) :
    iteratedDeriv n (fun s ↦ A (f s)) t₀ = A (iteratedDeriv n f t₀) := by
  induction n generalizing t₀ with
  | zero => simp only [iteratedDeriv_zero]
  | succ n ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hev : (fun s ↦ iteratedDeriv n (fun τ ↦ A (f τ)) s) =ᶠ[𝓝 t₀]
        fun s ↦ A (iteratedDeriv n f s) := by
      filter_upwards [hf.eventually_analyticAt] with s hs
      exact ih hs
    rw [hev.deriv_eq]
    have han : AnalyticAt ℂ (iteratedDeriv n f) t₀ := by
      have h' : AnalyticAt ℂ (deriv^[n] f) t₀ := hf.iterated_deriv n
      simpa only [← iteratedDeriv_eq_iterate] using h'
    exact (A.hasFDerivAt.comp_hasDerivAt t₀ han.differentiableAt.hasDerivAt).deriv

private lemma iteratedDeriv_evalPoly_sub_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E]
    (P : (k : ℕ) → ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ E) E) (D : ℕ)
    {v₁ v₂ : ℂ → E} {t₀ : ℂ} (hv₁ : AnalyticAt ℂ v₁ t₀) (hv₂ : AnalyticAt ℂ v₂ t₀)
    {b : ℕ} (hzero : ∀ j ≤ b, iteratedDeriv j (fun s ↦ v₁ s - v₂ s) t₀ = 0) :
    iteratedDeriv b (fun s ↦ evalPoly P D (v₁ s) - evalPoly P D (v₂ s)) t₀ = 0 := by
  have hord : ((b + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt (fun s ↦ v₁ s - v₂ s) t₀ :=
    (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hv₁.sub hv₂)).mpr
      fun j hj ↦ hzero j (Nat.lt_succ_iff.mp hj)
  obtain ⟨g, hg_an, hfac⟩ := (natCast_le_analyticOrderAt (hv₁.sub hv₂)).mp hord
  let m (k r : ℕ) (s : ℂ) (j : Fin k) : E := if (j : ℕ) < r then v₁ s else v₂ s
  let ψk (k : ℕ) (s : ℂ) : E := ∑ i : Fin k, P k (Function.update (m k i s) i (g s))
  have hm_diff : ∀ k : ℕ, ∀ᶠ s in 𝓝 t₀,
      P k (fun _ ↦ v₁ s) - P k (fun _ ↦ v₂ s) = (s - t₀) ^ (b + 1) • ψk k s := fun k ↦ by
    filter_upwards [hfac] with s hs
    have htele : P k (fun _ ↦ v₁ s) - P k (fun _ ↦ v₂ s) =
        ∑ i : Fin k, (P k (m k (i + 1) s) - P k (m k i s)) := by
      have hsum : ∑ i ∈ Finset.range k, (P k (m k (i + 1) s) - P k (m k i s)) =
          P k (m k k s) - P k (m k 0 s) :=
        Finset.sum_range_sub (fun r ↦ P k (m k r s)) k
      rw [← Fin.sum_univ_eq_sum_range (fun r ↦ P k (m k (r + 1) s) - P k (m k r s))] at hsum
      have hk1 : m k k s = fun _ ↦ v₁ s := by ext j; simp [m, j.isLt]
      have hk0 : m k 0 s = fun _ ↦ v₂ s := by ext j; simp [m]
      rw [hk1, hk0] at hsum
      exact hsum.symm
    rw [htele, show ψk k s = ∑ i : Fin k, P k (Function.update (m k i s) i (g s)) from rfl,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hupd1 : m k (i + 1) s = Function.update (m k i s) i (v₁ s) := by
      ext j
      by_cases hji : j = i
      · subst hji; simp [m]
      · simp only [Function.update_of_ne hji, m]
        have hne : (j : ℕ) ≠ (i : ℕ) := Fin.val_ne_of_ne hji
        have hiff : (j : ℕ) < (i : ℕ) + 1 ↔ (j : ℕ) < (i : ℕ) := by omega
        simp only [hiff]
    have hupd0 : m k i s = Function.update (m k i s) i (v₂ s) := by
      ext j
      by_cases hji : j = i
      · subst hji; simp [m]
      · simp [Function.update_of_ne hji, m]
    rw [hupd1]
    conv_lhs => enter [2]; rw [hupd0]
    rw [← (P k).map_update_sub, show v₁ s - v₂ s = (s - t₀) ^ (b + 1) • g s from hs,
      (P k).map_update_smul]
  let ψ : ℂ → E := fun s ↦ ∑ k ∈ Finset.range (D + 1), ψk k s
  have hψ_an : AnalyticAt ℂ ψ t₀ := by
    refine Finset.analyticAt_fun_sum _ fun k _ ↦ ?_
    refine Finset.analyticAt_fun_sum _ fun i _ ↦ ?_
    refine (P k).analyticAt.comp (AnalyticAt.pi fun j ↦ ?_)
    by_cases hji : j = i
    · subst hji
      simpa only [Function.update_self] using hg_an
    · simp only [Function.update_of_ne hji]
      dsimp only [m]
      split_ifs <;> assumption
  have hdiff_fac : ∀ᶠ s in 𝓝 t₀,
      evalPoly P D (v₁ s) - evalPoly P D (v₂ s) = (s - t₀) ^ (b + 1) • ψ s := by
    have hall : ∀ᶠ s in 𝓝 t₀, ∀ k ∈ Finset.range (D + 1),
        P k (fun _ ↦ v₁ s) - P k (fun _ ↦ v₂ s) = (s - t₀) ^ (b + 1) • ψk k s :=
      Filter.eventually_all_finset (Finset.range (D + 1)) |>.mpr fun k _ ↦ hm_diff k
    filter_upwards [hall] with s hs
    simp only [evalPoly_def]
    rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl hs, ← Finset.smul_sum]
  have hord_P : ((b + 1 : ℕ) : ℕ∞) ≤
      analyticOrderAt (fun s ↦ evalPoly P D (v₁ s) - evalPoly P D (v₂ s)) t₀ :=
    (natCast_le_analyticOrderAt ((analyticAt_evalPoly hv₁ P D).sub
      (analyticAt_evalPoly hv₂ P D))).mpr ⟨ψ, hψ_an, hdiff_fac⟩
  exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero
    ((analyticAt_evalPoly hv₁ P D).sub (analyticAt_evalPoly hv₂ P D))).mp hord_P b
      (Nat.lt_succ_self b)

/-- **Holomorphic Semilinear Cauchy–Kovalevskaya Uniqueness Theorem.**
If two complex-analytic functions `u₁, u₂ : ℂ × ℂ → E` on an open product `U₁ ×ˢ U₂` (with `U₂`
preconnected and `t₀ ∈ U₂`) share the same initial datum along `U₁ × {t₀}` and solve the same
semilinear Cauchy–Kovalevskaya PDE `∂_t u = A (∂_x u) + evalPoly P D u`, then `u₁ = u₂`
throughout `U₁ ×ˢ U₂`. -/
theorem eqOn_of_analyticOnNhd_cauchyKovalevskaya
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {A : E →L[ℂ] E} {D : ℕ}
    {P : (k : ℕ) → ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ E) E}
    {U₁ U₂ : Set ℂ} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hU₂_conn : IsPreconnected U₂)
    {t₀ : ℂ} (ht₀ : t₀ ∈ U₂) {u₁ u₂ : ℂ × ℂ → E}
    (hu₁ : AnalyticOnNhd ℂ u₁ (U₁ ×ˢ U₂)) (hu₂ : AnalyticOnNhd ℂ u₂ (U₁ ×ˢ U₂))
    (hinit : ∀ x ∈ U₁, u₁ (x, t₀) = u₂ (x, t₀))
    (hpde₁ : ∀ x ∈ U₁, ∀ t ∈ U₂,
      deriv (fun s ↦ u₁ (x, s)) t = A (deriv (fun y ↦ u₁ (y, t)) x) + evalPoly P D (u₁ (x, t)))
    (hpde₂ : ∀ x ∈ U₁, ∀ t ∈ U₂,
      deriv (fun s ↦ u₂ (x, s)) t = A (deriv (fun y ↦ u₂ (y, t)) x) + evalPoly P D (u₂ (x, t))) :
    Set.EqOn u₁ u₂ (U₁ ×ˢ U₂) := by
  have hvanish : ∀ b : ℕ, ∀ x ∈ U₁,
      iteratedDeriv b (fun s ↦ u₁ (x, s) - u₂ (x, s)) t₀ = 0 := by
    intro b
    induction b using Nat.strong_induction_on with
    | ind n ih =>
      intro x hx
      cases n with
      | zero =>
        simp only [iteratedDeriv_zero, hinit x hx, sub_self]
      | succ b =>
        have hslice₁ : AnalyticAt ℂ (fun s ↦ u₁ (x, s)) t₀ :=
          (hu₁ (x, t₀) ⟨hx, ht₀⟩).comp₂ analyticAt_const analyticAt_id
        have hslice₂ : AnalyticAt ℂ (fun s ↦ u₂ (x, s)) t₀ :=
          (hu₂ (x, t₀) ⟨hx, ht₀⟩).comp₂ analyticAt_const analyticAt_id
        have hdx_an : AnalyticAt ℂ (fun s ↦ deriv (fun y ↦ u₁ (y, s) - u₂ (y, s)) x) t₀ := by
          have han := analyticOnNhd_partial_fst hU₁ hU₂ (hu₁.sub hu₂) (x, t₀) ⟨hx, ht₀⟩
          exact han.comp₂ analyticAt_const analyticAt_id
        have hev_eq : (fun s ↦ deriv (fun τ ↦ u₁ (x, τ) - u₂ (x, τ)) s) =ᶠ[𝓝 t₀]
            fun s ↦ A (deriv (fun y ↦ u₁ (y, s) - u₂ (y, s)) x) +
              (evalPoly P D (u₁ (x, s)) - evalPoly P D (u₂ (x, s))) := by
          filter_upwards [hU₂.mem_nhds ht₀] with s hs
          have hs₁ : DifferentiableAt ℂ (fun τ ↦ u₁ (x, τ)) s :=
            ((hu₁ (x, s) ⟨hx, hs⟩).comp₂ analyticAt_const analyticAt_id).differentiableAt
          have hs₂ : DifferentiableAt ℂ (fun τ ↦ u₂ (x, τ)) s :=
            ((hu₂ (x, s) ⟨hx, hs⟩).comp₂ analyticAt_const analyticAt_id).differentiableAt
          have hy₁ : DifferentiableAt ℂ (fun y ↦ u₁ (y, s)) x :=
            ((hu₁ (x, s) ⟨hx, hs⟩).comp₂ analyticAt_id analyticAt_const).differentiableAt
          have hy₂ : DifferentiableAt ℂ (fun y ↦ u₂ (y, s)) x :=
            ((hu₂ (x, s) ⟨hx, hs⟩).comp₂ analyticAt_id analyticAt_const).differentiableAt
          rw [deriv_fun_sub hs₁ hs₂, hpde₁ x hx s hs, hpde₂ x hx s hs,
            deriv_fun_sub hy₁ hy₂, map_sub]
          abel
        have hsucc_eq :
            iteratedDeriv (b + 1) (fun s ↦ u₁ (x, s) - u₂ (x, s)) t₀ =
              iteratedDeriv b (fun s ↦ A (deriv (fun y ↦ u₁ (y, s) - u₂ (y, s)) x) +
                (evalPoly P D (u₁ (x, s)) - evalPoly P D (u₂ (x, s)))) t₀ := by
          rw [iteratedDeriv_succ']
          exact Filter.EventuallyEq.iteratedDeriv_eq b hev_eq
        rw [hsucc_eq]
        have hA_an : AnalyticAt ℂ (fun s ↦ A (deriv (fun y ↦ u₁ (y, s) - u₂ (y, s)) x)) t₀ :=
          (A.analyticAt _).comp hdx_an
        have hP_an :
            AnalyticAt ℂ (fun s ↦ evalPoly P D (u₁ (x, s)) - evalPoly P D (u₂ (x, s))) t₀ :=
          (analyticAt_evalPoly hslice₁ P D).sub (analyticAt_evalPoly hslice₂ P D)
        have hcomm_deriv :
            iteratedDeriv b (fun s ↦ deriv (fun y ↦ u₁ (y, s) - u₂ (y, s)) x) t₀ =
              deriv (fun y ↦ iteratedDeriv b (fun s ↦ u₁ (y, s) - u₂ (y, s)) t₀) x :=
          iteratedDeriv_snd_deriv_fst hU₁ hU₂ (hu₁.sub hu₂) b x hx t₀ ht₀
        rw [iteratedDeriv_fun_add hA_an.contDiffAt hP_an.contDiffAt,
          iteratedDeriv_map_clm A hdx_an b, hcomm_deriv]
        have hzero_x : (fun y ↦ iteratedDeriv b (fun s ↦ u₁ (y, s) - u₂ (y, s)) t₀) =ᶠ[𝓝 x] 0 := by
          filter_upwards [hU₁.mem_nhds hx] with y hy
          exact ih b (Nat.lt_succ_self b) y hy
        have hdx0 : deriv (fun y ↦ iteratedDeriv b (fun s ↦ u₁ (y, s) - u₂ (y, s)) t₀) x = 0 := by
          rw [hzero_x.deriv_eq, Pi.zero_def, deriv_const]
        have hP0 : iteratedDeriv b
            (fun s ↦ evalPoly P D (u₁ (x, s)) - evalPoly P D (u₂ (x, s))) t₀ = 0 :=
          iteratedDeriv_evalPoly_sub_eq_zero P D hslice₁ hslice₂
            fun j hj ↦ ih j (Nat.lt_succ_of_le hj) x hx
        rw [hdx0, map_zero, hP0, zero_add]
  intro p hp
  have hx : p.1 ∈ U₁ := hp.1
  have ht : p.2 ∈ U₂ := hp.2
  have hslice_an : AnalyticOnNhd ℂ (fun s ↦ u₁ (p.1, s) - u₂ (p.1, s)) U₂ := fun s hs ↦
    ((hu₁ (p.1, s) ⟨hx, hs⟩).sub (hu₂ (p.1, s) ⟨hx, hs⟩)).comp₂ analyticAt_const analyticAt_id
  have hord_top : analyticOrderAt (fun s ↦ u₁ (p.1, s) - u₂ (p.1, s)) t₀ = ⊤ := by
    by_contra hne
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne
    have hle : ((n + 1 : ℕ) : ℕ∞) ≤
        analyticOrderAt (fun s ↦ u₁ (p.1, s) - u₂ (p.1, s)) t₀ :=
      (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hslice_an t₀ ht₀)).mpr
        fun j _ ↦ hvanish j p.1 hx
    rw [← hn] at hle
    norm_cast at hle
    omega
  have hev_zero : (fun s ↦ u₁ (p.1, s) - u₂ (p.1, s)) =ᶠ[𝓝 t₀] 0 :=
    analyticOrderAt_eq_top.mp hord_top
  have hEq : u₁ (p.1, p.2) - u₂ (p.1, p.2) = 0 :=
    hslice_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU₂_conn ht₀ hev_zero ht
  exact sub_eq_zero.mp hEq

end UniquenessProof

/-! ### 5. 1D Complex Linear Homogeneous ODE Uniqueness -/

section ComplexODEUniqueness

private lemma eq_zero_along_ray_of_norm_deriv_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {y : ℂ → E} {t₀ t : ℂ} {M : ℝ}
    (hy_diff : ∀ s ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℂ y (t₀ + (s : ℂ) * (t - t₀)))
    (hy₀ : y t₀ = 0)
    (hbound : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖deriv y (t₀ + (s : ℂ) * (t - t₀))‖ ≤
      M * ‖y (t₀ + (s : ℂ) * (t - t₀))‖) :
    y t = 0 := by
  let γ : ℝ → ℂ := fun s ↦ t₀ + (s : ℂ) * (t - t₀)
  let g : ℝ → E := y ∘ γ
  let g' : ℝ → E := fun s ↦ (t - t₀) • deriv y (γ s)
  have hγ_deriv : ∀ s : ℝ, HasDerivAt γ (t - t₀) s := fun s ↦ by
    have hmul : HasDerivAt (fun τ : ℝ ↦ (τ : ℂ) * (t - t₀)) (1 * (t - t₀)) s :=
      (Complex.ofRealCLM.hasFDerivAt.hasDerivAt).mul_const (t - t₀)
    simpa only [one_mul, γ] using hmul.const_add t₀
  have hg_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' s) s := fun s hs ↦ by
    have hy_f : HasFDerivAt y ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
        (deriv y (γ s))).restrictScalars ℝ) (γ s) :=
      (hy_diff s hs).hasDerivAt.hasFDerivAt.restrictScalars ℝ
    have hcomp := hy_f.comp_hasDerivAt s (hγ_deriv s)
    simpa only [g, g', ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.smulRight_apply, one_apply_eq_self] using hcomp
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1) := fun s hs ↦
    (hg_deriv s hs).continuousAt.continuousWithinAt
  have hg_right : ∀ s ∈ Set.Ico (0 : ℝ) 1, HasDerivWithinAt g (g' s) (Set.Ici s) s :=
    fun s hs ↦ (hg_deriv s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt
  have hg₀ : g 0 = 0 := by simp [g, γ, hy₀]
  have hgb : ∀ s ∈ Set.Ico (0 : ℝ) 1, ‖g' s‖ ≤ (‖t - t₀‖ * M) * ‖g s‖ := fun s hs ↦ by
    rw [show g' s = (t - t₀) • deriv y (γ s) from rfl, norm_smul]
    calc
      ‖t - t₀‖ * ‖deriv y (γ s)‖ ≤ ‖t - t₀‖ * (M * ‖y (γ s)‖) :=
        mul_le_mul_of_nonneg_left (hbound s ⟨hs.1, hs.2.le⟩) (norm_nonneg _)
      _ = (‖t - t₀‖ * M) * ‖g s‖ := by dsimp [g]; ring
  have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right hg_cont hg_right hg₀ hgb
    1 ⟨zero_le_one, le_rfl⟩
  simpa only [g, γ, Function.comp_apply, Complex.ofReal_one, one_mul, add_sub_cancel] using hzero

private lemma ray_mem_ball {t₀ t : ℂ} {r : ℝ} (ht : t ∈ Metric.ball t₀ r)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    t₀ + (s : ℂ) * (t - t₀) ∈ Metric.ball t₀ r := by
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hs.1]
  have ht' : ‖t - t₀‖ < r := by simpa only [Metric.mem_ball, dist_eq_norm] using ht
  calc
    s * ‖t - t₀‖ ≤ 1 * ‖t - t₀‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
    _ = ‖t - t₀‖ := one_mul _
    _ < r := ht'

/-- **1D complex ODE uniqueness under pointwise derivative norm bound.**
If `y : ℂ → E` is complex differentiable on `Metric.ball t₀ r`, vanishes at `t₀`, and satisfies
`‖deriv y t‖ ≤ M * ‖y t‖` on `Metric.ball t₀ r`, then `y` vanishes identically on
`Metric.ball t₀ r`. -/
theorem eq_zero_of_norm_deriv_le_mul_norm_complex
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {y : ℂ → E} {t₀ : ℂ} {r M : ℝ}
    (hy_diff : DifferentiableOn ℂ y (Metric.ball t₀ r))
    (hy₀ : y t₀ = 0)
    (hbound : ∀ t ∈ Metric.ball t₀ r, ‖deriv y t‖ ≤ M * ‖y t‖) :
    ∀ t ∈ Metric.ball t₀ r, y t = 0 := by
  intro t ht
  exact eq_zero_along_ray_of_norm_deriv_le
    (fun s hs ↦ hy_diff.differentiableAt (isOpen_ball.mem_nhds (ray_mem_ball ht hs)))
    hy₀ (fun s hs ↦ hbound _ (ray_mem_ball ht hs))

/-- **1D complex linear homogeneous ODE uniqueness.**
If `y : ℂ → E` is complex differentiable on `Metric.ball t₀ r`, satisfies `y t₀ = 0`, and solves
`deriv y t = L t (y t)` on `Metric.ball t₀ r` for a continuous operator family
`L : ℂ → E →L[ℂ] E`, then `y t = 0` for all `t ∈ Metric.ball t₀ r`. -/
theorem eq_zero_of_linear_homog_ode_complex
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {y : ℂ → E} {L : ℂ → E →L[ℂ] E} {t₀ : ℂ} {r : ℝ}
    (hy_diff : DifferentiableOn ℂ y (Metric.ball t₀ r))
    (hy₀ : y t₀ = 0)
    (hL_cont : ContinuousOn L (Metric.ball t₀ r))
    (hode : ∀ t ∈ Metric.ball t₀ r, deriv y t = L t (y t)) :
    ∀ t ∈ Metric.ball t₀ r, y t = 0 := by
  intro t ht
  let γ : ℝ → ℂ := fun s ↦ t₀ + (s : ℂ) * (t - t₀)
  have hγ_cont : Continuous γ :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hnorm_cont : ContinuousOn (fun s ↦ ‖L (γ s)‖) (Set.Icc (0 : ℝ) 1) :=
    continuous_norm.comp_continuousOn
      (hL_cont.comp hγ_cont.continuousOn fun s hs ↦ ray_mem_ball ht hs)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hnorm_cont
  refine eq_zero_along_ray_of_norm_deriv_le (M := M)
    (fun s hs ↦ hy_diff.differentiableAt (isOpen_ball.mem_nhds (ray_mem_ball ht hs)))
    hy₀ (fun s hs ↦ ?_)
  rw [hode _ (ray_mem_ball ht hs)]
  have hMs : ‖L (γ s)‖ ≤ M := (le_abs_self _).trans (hM s hs)
  exact ((L (γ s)).le_opNorm _).trans (mul_le_mul_of_nonneg_right hMs (norm_nonneg _))

end ComplexODEUniqueness

/-! ### 6. Nontrivial Positive and Sharpness Witnesses -/

section Witnesses

private lemma evalPoly_sq_eq (u : ℂ) :
    evalPoly (fun k ↦ if hk : k = 2 then hk ▸ ContinuousMultilinearMap.mkPiRing ℂ (Fin 2) (1 : ℂ)
      else 0) 2 u = u ^ 2 := by
  simp [evalPoly_def, sq]

/-- Positive witness: `u(x, t) = (2 - (x + 2 * t))⁻¹` is complex-analytic on
`Metric.ball 0 (1 / 2) ×ˢ Metric.ball 0 (1 / 2)`, satisfies `u (x, 0) = (2 - x)⁻¹`, solves
`∂_t u = ∂_x u + u^2` throughout that polydisc, and is nonzero at `(0, 0)`. -/
theorem analyticOnNhd_inv_sub_solves_riccati :
    let u : ℂ × ℂ → ℂ := fun p ↦ (2 - (p.1 + 2 * p.2))⁻¹
    let P : (k : ℕ) → ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ ℂ) ℂ :=
      fun k ↦ if hk : k = 2 then hk ▸ ContinuousMultilinearMap.mkPiRing ℂ (Fin 2) (1 : ℂ) else 0
    AnalyticOnNhd ℂ u (Metric.ball 0 (1 / 2) ×ˢ Metric.ball 0 (1 / 2)) ∧
      (∀ x ∈ Metric.ball (0 : ℂ) (1 / 2), u (x, 0) = (2 - x)⁻¹) ∧
      (∀ x ∈ Metric.ball (0 : ℂ) (1 / 2), ∀ t ∈ Metric.ball (0 : ℂ) (1 / 2),
        deriv (fun s ↦ u (x, s)) t =
          (ContinuousLinearMap.id ℂ ℂ) (deriv (fun y ↦ u (y, t)) x) +
            evalPoly P 2 (u (x, t))) ∧
      u (0, 0) ≠ 0 := by
  let u : ℂ × ℂ → ℂ := fun p ↦ (2 - (p.1 + 2 * p.2))⁻¹
  let P : (k : ℕ) → ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ ℂ) ℂ :=
    fun k ↦ if hk : k = 2 then hk ▸ ContinuousMultilinearMap.mkPiRing ℂ (Fin 2) (1 : ℂ) else 0
  have hne : ∀ p ∈ Metric.ball (0 : ℂ) (1 / 2) ×ˢ Metric.ball (0 : ℂ) (1 / 2),
      2 - (p.1 + 2 * p.2) ≠ 0 := fun p hp h0 ↦ by
    have hp1 : ‖p.1‖ < 1 / 2 := mem_ball_zero_iff.mp hp.1
    have hp2 : ‖p.2‖ < 1 / 2 := mem_ball_zero_iff.mp hp.2
    have hnorm : ‖p.1 + 2 * p.2‖ < 2 := by
      calc
        ‖p.1 + 2 * p.2‖ ≤ ‖p.1‖ + ‖2 * p.2‖ := norm_add_le _ _
        _ = ‖p.1‖ + 2 * ‖p.2‖ := by rw [norm_mul, norm_ofNat]
        _ < 1 / 2 + 2 * (1 / 2) := by linarith
        _ < 2 := by norm_num
    have heq : p.1 + 2 * p.2 = 2 := (sub_eq_zero.mp h0).symm
    rw [heq, norm_ofNat] at hnorm
    linarith
  refine ⟨fun p hp ↦ ?_, fun x _ ↦ by simp, fun x hx t ht ↦ ?_, ?_⟩
  · have hlin : AnalyticAt ℂ (fun q : ℂ × ℂ ↦ 2 - (q.1 + 2 * q.2)) p :=
      analyticAt_const.sub (analyticAt_fst.add (analyticAt_const.mul analyticAt_snd))
    exact hlin.inv (hne p hp)
  · have hne_xt := hne (x, t) ⟨hx, ht⟩
    have hdt : HasDerivAt (fun s ↦ 2 - (x + 2 * s)) (-2) t := by
      have h := ((hasDerivAt_id t).const_mul (2 : ℂ)).const_add x |>.const_sub (2 : ℂ)
      simpa using h
    have hdx : HasDerivAt (fun y ↦ 2 - (y + 2 * t)) (-1) x := by
      have h := ((hasDerivAt_id x).add_const (2 * t)).const_sub (2 : ℂ)
      simpa using h
    have hudt : deriv (fun s ↦ (2 - (x + 2 * s))⁻¹) t = -(-2 : ℂ) / (2 - (x + 2 * t)) ^ 2 :=
      (hdt.inv hne_xt).deriv
    have hudx : deriv (fun y ↦ (2 - (y + 2 * t))⁻¹) x = -(-1 : ℂ) / (2 - (x + 2 * t)) ^ 2 :=
      (hdx.inv hne_xt).deriv
    dsimp [u, P]
    rw [hudt, hudx, evalPoly_sq_eq]
    field_simp [hne_xt]
    ring
  · norm_num [u]

/-- Negative PDE witness: `u(x, t) = t` fails the Riccati-advection PDE `∂_t u = ∂_x u + u^2`
at `(0, 0)`. -/
theorem not_solves_riccati_snd :
    let P : (k : ℕ) → ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ ℂ) ℂ :=
      fun k ↦ if hk : k = 2 then hk ▸ ContinuousMultilinearMap.mkPiRing ℂ (Fin 2) (1 : ℂ) else 0
    ¬ (∀ x ∈ Metric.ball (0 : ℂ) (1 / 2), ∀ t ∈ Metric.ball (0 : ℂ) (1 / 2),
        deriv (fun s ↦ (s : ℂ)) t =
          (ContinuousLinearMap.id ℂ ℂ) (deriv (fun (_ : ℂ) ↦ t) x) +
            evalPoly P 2 t) := by
  intro P h
  have h0 := h 0 (mem_ball_self (by positivity)) 0 (mem_ball_self (by positivity))
  simp [P] at h0

/-- Sharpness witness for `eq_zero_of_linear_homog_ode_complex`: dropping the zero initial
condition `y t₀ = 0` allows non-zero solutions such as `y(t) = exp t` to `deriv y = y`. -/
theorem exp_ne_zero_at_zero :
    (∀ t : ℂ, deriv Complex.exp t = (ContinuousLinearMap.id ℂ ℂ) (Complex.exp t)) ∧
      Complex.exp 0 ≠ 0 :=
  ⟨fun t ↦ by simp, Complex.exp_ne_zero 0⟩

end Witnesses

end Complex
