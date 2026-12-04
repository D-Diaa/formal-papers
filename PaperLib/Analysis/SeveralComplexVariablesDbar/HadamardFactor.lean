/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.HoloFrobenius
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Analytic.IntervalIntegral
import TauCeti.Analysis.Complex.LeviForm

/-!
# Hyperplane Hadamard Factorization and Pseudoconvex Sign Change

This module establishes the first two pillars of Diederich–Fornæss (1978), Proposition 1:

1. **Hyperplane Hadamard factorization** (`hadamard_div_snd`, `hadamard_factor_pow`): any nonzero
   real-analytic germ `F(p, t)` vanishing to order `≥ 2` on `{t = 0}` factors as `t^k * H(p, t)`
   with `k ≥ 2` and `H(·, 0) ≢ 0`.
2. **Pseudoconvex power-factor contradiction** (`contradiction_of_pseudoconvex_power_factor`):
   along a Levi-nonflat hypersurface `N = {u = 0} ⊂ ℂ²`, a function `f = u^k * H` (`k ≥ 2`,
   `H(q₁) ≠ 0`, `L_u(q₁) ≠ 0`) violates `0 ≤ Re L_f + C ‖∂f‖ ‖v'‖ + C ‖∂f‖²` by sign change
   in the normal direction (odd `k`) or complex tangent direction (even `k`).
-/

@[expose] public section

open Complex Filter Function Metric MeasureTheory Real Set Topology
open scoped ComplexConjugate Interval

namespace Complex

/-! ### Section 1: Hyperplane Hadamard Factorization -/

section HadamardHyperplane

/-- Hyperplane Hadamard division: if `F : (Fin 3 → ℝ) × ℝ → ℝ` is real-analytic at `(0, 0)` and
`F (p, 0) = 0` for `p` near `0`, then `F (p, t) = t * G (p, t)` near `(0, 0)` for a real-analytic
function `G`. -/
theorem hadamard_div_snd {F : (Fin 3 → ℝ) × ℝ → ℝ}
    (hF : AnalyticAt ℝ F ((0 : Fin 3 → ℝ), (0 : ℝ)))
    (hF0 : ∀ᶠ p in 𝓝 (0 : Fin 3 → ℝ), F (p, 0) = 0) :
    ∃ G : (Fin 3 → ℝ) × ℝ → ℝ, AnalyticAt ℝ G (0, 0) ∧
      ∀ᶠ q in 𝓝 ((0 : Fin 3 → ℝ), (0 : ℝ)), F q = q.2 * G q := by
  let e_t : (Fin 3 → ℝ) × ℝ := (0, 1)
  let g : (Fin 3 → ℝ) × ℝ → ℝ := fun q ↦ fderiv ℝ F q e_t
  have hg : AnalyticAt ℝ g (0, 0) :=
    ((ContinuousLinearMap.apply ℝ ℝ e_t).analyticAt _).comp hF.fderiv
  let L0 : ((Fin 3 → ℝ) × ℝ) →L[ℝ] ((Fin 3 → ℝ) × ℝ) :=
    (ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).prodMap (0 : ℝ →L[ℝ] ℝ)
  let L1 : ((Fin 3 → ℝ) × ℝ) →L[ℝ] ((Fin 3 → ℝ) × ℝ) :=
    (0 : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)).prodMap (ContinuousLinearMap.id ℝ ℝ)
  let L : ℝ → ((Fin 3 → ℝ) × ℝ) →L[ℝ] ((Fin 3 → ℝ) × ℝ) := fun s ↦ L0 + s • L1
  have hL_apply : ∀ s (q : (Fin 3 → ℝ) × ℝ), L s q = (q.1, s * q.2) := fun s q ↦ by
    apply Prod.ext
    · simp [L, L0, L1]
    · simp [L, L0, L1, smul_eq_mul]
  have hL_cont : Continuous L := by
    dsimp only [L]
    fun_prop
  have hL_norm : ∀ s ∈ Icc (0 : ℝ) 1, ‖L s‖ ≤ 1 := fun s hs ↦ by
    refine (L s).opNorm_le_bound zero_le_one fun q ↦ ?_
    rw [hL_apply, one_mul, Prod.norm_def, Prod.norm_def]
    refine max_le (le_max_left _ _) ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (abs_nonneg q.2) hs.2).trans (le_max_right _ _)
  let G : (Fin 3 → ℝ) × ℝ → ℝ := fun q ↦ ∫ s in (0 : ℝ)..1, g (0 + L s (q - 0))
  have hG_an : AnalyticAt ℝ G (0, 0) :=
    hg.intervalIntegral_comp hL_cont.aestronglyMeasurable
      (.of_forall fun s hs ↦
        hL_norm s (Ioc_subset_Icc_self (by rwa [uIoc_of_le zero_le_one] at hs)))
  refine ⟨G, hG_an, ?_⟩
  obtain ⟨ρ, hρ, hF_ball⟩ := Metric.eventually_nhds_iff_ball.mp hF.eventually_analyticAt
  obtain ⟨δ, hδ, hF0_ball⟩ := Metric.eventually_nhds_iff_ball.mp hF0
  have hε : 0 < min ρ δ := lt_min hρ hδ
  filter_upwards [ball_mem_nhds ((0 : Fin 3 → ℝ), (0 : ℝ)) hε] with q hq
  have hq_norm : ‖q.1‖ < min ρ δ ∧ ‖q.2‖ < min ρ δ := by
    rw [Metric.mem_ball, dist_eq_norm, show ((0 : Fin 3 → ℝ), (0 : ℝ)) = 0 from rfl,
      sub_zero, Prod.norm_def, max_lt_iff] at hq
    exact hq
  have hq1_δ : q.1 ∈ ball (0 : Fin 3 → ℝ) δ := by
    rw [mem_ball_zero_iff]; exact hq_norm.1.trans_le (min_le_right _ _)
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, (q.1, s * q.2) ∈ ball ((0 : Fin 3 → ℝ), (0 : ℝ)) ρ := by
    intro s hs
    rw [Metric.mem_ball, dist_eq_norm, Prod.mk_sub_mk, sub_zero, sub_zero, Prod.norm_def,
      max_lt_iff]
    refine ⟨hq_norm.1.trans_le (min_le_left _ _), ?_⟩
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (abs_nonneg q.2) hs.2).trans_lt
      (hq_norm.2.trans_le (min_le_left _ _))
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ F (q.1, t * q.2)) (q.2 * g (q.1, s * q.2)) s := by
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    have hFd : HasFDerivAt F (fderiv ℝ F (q.1, s * q.2)) (q.1, s * q.2) :=
      (hF_ball _ (hmem s hs)).differentiableAt.hasFDerivAt
    have hline : HasDerivAt (fun t : ℝ ↦ (q.1, t * q.2)) (0, q.2) s :=
      (hasDerivAt_const s q.1).prodMk (hasDerivAt_mul_const q.2)
    have hcomp := hFd.comp_hasDerivAt s hline
    have hval : fderiv ℝ F (q.1, s * q.2) (0, q.2) = q.2 * g (q.1, s * q.2) := by
      have hsm : ((0 : Fin 3 → ℝ), q.2) = q.2 • e_t := by
        apply Prod.ext <;> simp [e_t]
      rw [hsm, map_smul, smul_eq_mul]
    rwa [hval] at hcomp
  have hcont : ContinuousOn (fun s : ℝ ↦ q.2 * g (q.1, s * q.2)) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    intro s hs
    have hga : ContinuousAt g (q.1, s * q.2) :=
      (((ContinuousLinearMap.apply ℝ ℝ e_t).analyticAt _).comp
        (hF_ball _ (hmem s hs)).fderiv).continuousAt
    have hlin : ContinuousAt (fun t : ℝ ↦ (q.1, t * q.2)) s :=
      continuousAt_const.prodMk (continuousAt_id.mul continuousAt_const)
    exact (continuousAt_const.mul
      (ContinuousAt.comp (g := g) (f := fun t : ℝ ↦ (q.1, t * q.2)) hga hlin)).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  have hGq : G q = ∫ s in (0 : ℝ)..1, g (q.1, s * q.2) := by
    dsimp only [G]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [sub_zero, zero_add, hL_apply]
  rw [intervalIntegral.integral_const_mul, ← hGq, one_mul, zero_mul, hF0_ball _ hq1_δ,
    sub_zero] at hftc
  exact hftc.symm

/-- `iteratedDeriv m (fun t ↦ t ^ m * h t) 0 = m ! * h 0` for `h` real-analytic at `0`. -/
private lemma iteratedDeriv_pow_mul_zero :
    ∀ (m : ℕ) {h : ℝ → ℝ}, AnalyticAt ℝ h 0 →
      iteratedDeriv m (fun t ↦ t ^ m * h t) 0 = (m.factorial : ℝ) * h 0
  | 0, h, _ => by simp
  | m + 1, h, hh => by
    rw [iteratedDeriv_succ']
    let h₁ : ℝ → ℝ := fun t ↦ ((m + 1 : ℕ) : ℝ) * h t + t * deriv h t
    have hh₁ : AnalyticAt ℝ h₁ 0 :=
      (analyticAt_const.mul hh).add (analyticAt_id.mul hh.deriv)
    have hder : deriv (fun t ↦ t ^ (m + 1) * h t) =ᶠ[𝓝 (0 : ℝ)] fun t ↦ t ^ m * h₁ t := by
      filter_upwards [hh.eventually_analyticAt] with t ht
      have hd1 : HasDerivAt (fun s : ℝ ↦ s ^ (m + 1)) (((m + 1 : ℕ) : ℝ) * t ^ m) t := by
        simpa using hasDerivAt_pow (m + 1) t
      have hd2 : HasDerivAt h (deriv h t) t := ht.differentiableAt.hasDerivAt
      have hmul : HasDerivAt (fun s : ℝ ↦ s ^ (m + 1) * h s)
          (((m + 1 : ℕ) : ℝ) * t ^ m * h t + t ^ (m + 1) * deriv h t) t := hd1.mul hd2
      rw [hmul.deriv]
      dsimp only [h₁]
      ring
    rw [hder.iteratedDeriv_eq, iteratedDeriv_pow_mul_zero m hh₁]
    dsimp only [h₁]
    rw [Nat.factorial_succ, Nat.cast_mul, zero_mul, add_zero]
    ring

/-- Repeated partial derivative operator in the second coordinate `t`. -/
private noncomputable def derivSnd (G : (Fin 3 → ℝ) × ℝ → ℝ) : (Fin 3 → ℝ) × ℝ → ℝ :=
  fun q ↦ fderiv ℝ G q (0, 1)

private lemma analyticOnNhd_derivSnd_iter {U : Set ((Fin 3 → ℝ) × ℝ)}
    {F : (Fin 3 → ℝ) × ℝ → ℝ} (hF : AnalyticOnNhd ℝ F U) :
    ∀ n : ℕ, AnalyticOnNhd ℝ (derivSnd^[n] F) U
  | 0 => hF
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    intro q hq
    exact ((ContinuousLinearMap.apply ℝ ℝ ((0 : Fin 3 → ℝ), (1 : ℝ))).analyticAt _).comp
      (analyticOnNhd_derivSnd_iter hF n q hq).fderiv

private lemma iteratedDeriv_eq_derivSnd_iter {U : Set ((Fin 3 → ℝ) × ℝ)} (hU : IsOpen U)
    {F : (Fin 3 → ℝ) × ℝ → ℝ} (hF : AnalyticOnNhd ℝ F U) :
    ∀ (n : ℕ) (p : Fin 3 → ℝ) (t : ℝ), (p, t) ∈ U →
      iteratedDeriv n (fun s ↦ F (p, s)) t = derivSnd^[n] F (p, t)
  | 0, _, _, _ => by simp
  | n + 1, p, t, hmem => by
    rw [iteratedDeriv_succ, Function.iterate_succ_apply']
    have hev : (fun s ↦ iteratedDeriv n (fun r ↦ F (p, r)) s) =ᶠ[𝓝 t]
        fun s ↦ derivSnd^[n] F (p, s) := by
      have hopen : IsOpen {s : ℝ | (p, s) ∈ U} :=
        hU.preimage (continuous_const.prodMk continuous_id)
      filter_upwards [hopen.mem_nhds hmem] with s hs
      exact iteratedDeriv_eq_derivSnd_iter hU hF n p s hs
    rw [hev.deriv_eq]
    have hdn : HasFDerivAt (derivSnd^[n] F) (fderiv ℝ (derivSnd^[n] F) (p, t)) (p, t) :=
      (analyticOnNhd_derivSnd_iter hF n (p, t) hmem).differentiableAt.hasFDerivAt
    have hline : HasDerivAt (fun s : ℝ ↦ (p, s)) (0, (1 : ℝ)) t :=
      (hasDerivAt_const t p).prodMk (hasDerivAt_id t)
    exact (hdn.comp_hasDerivAt t hline).deriv

/-- **Order factorization along `{t = 0}`**: if `F : (Fin 3 → ℝ) × ℝ → ℝ` is real-analytic at
`(0, 0)`, not identically zero near `(0, 0)`, and satisfies `F(p, 0) = 0` and `∂F/∂t(p, 0) = 0`
for `p` near `0`, then there exist `k ≥ 2` and real-analytic `H` at `(0, 0)` such that
`F(p, t) = t ^ k * H(p, t)` near `(0, 0)` and `p ↦ H(p, 0)` does not vanish identically near `0`.
-/
theorem hadamard_factor_pow {F : (Fin 3 → ℝ) × ℝ → ℝ}
    (hF : AnalyticAt ℝ F ((0 : Fin 3 → ℝ), (0 : ℝ)))
    (hF0 : ∀ᶠ p in 𝓝 (0 : Fin 3 → ℝ), F (p, 0) = 0)
    (hF1 : ∀ᶠ p in 𝓝 (0 : Fin 3 → ℝ), fderiv ℝ F (p, 0) (0, 1) = 0)
    (hF_nz : ¬ (F =ᶠ[𝓝 ((0 : Fin 3 → ℝ), (0 : ℝ))] fun _ ↦ (0 : ℝ))) :
    ∃ (k : ℕ) (H : (Fin 3 → ℝ) × ℝ → ℝ),
      2 ≤ k ∧ AnalyticAt ℝ H (0, 0) ∧
      (∀ᶠ q in 𝓝 ((0 : Fin 3 → ℝ), (0 : ℝ)), F q = q.2 ^ k * H q) ∧
      ¬ ((fun p ↦ H (p, 0)) =ᶠ[𝓝 (0 : Fin 3 → ℝ)] fun _ ↦ (0 : ℝ)) := by
  classical
  obtain ⟨δ, hδ, hF_ball⟩ := Metric.eventually_nhds_iff_ball.mp hF.eventually_analyticAt
  have hF_an : AnalyticOnNhd ℝ F (ball ((0 : Fin 3 → ℝ), (0 : ℝ)) δ) := fun q hq ↦ hF_ball q hq
  have hδ2 : 0 < δ / 2 := half_pos hδ
  have hmem_ball : ∀ p ∈ ball (0 : Fin 3 → ℝ) (δ / 2), ∀ t ∈ ball (0 : ℝ) (δ / 2),
      (p, t) ∈ ball ((0 : Fin 3 → ℝ), (0 : ℝ)) δ := fun p hp t ht ↦ by
    rw [Metric.mem_ball, dist_eq_norm, Prod.mk_sub_mk, sub_zero, sub_zero, Prod.norm_def,
      max_lt_iff]
    rw [mem_ball_zero_iff] at hp ht
    exact ⟨by linarith, by linarith⟩
  have hDn_an : ∀ n : ℕ, AnalyticOnNhd ℝ (fun p ↦ derivSnd^[n] F (p, 0)) (ball 0 (δ / 2)) := by
    intro n p hp
    have h1 := analyticOnNhd_derivSnd_iter hF_an n (p, 0) (hmem_ball p hp 0 (mem_ball_self hδ2))
    have h2 : AnalyticAt ℝ (fun x : Fin 3 → ℝ ↦ (x, (0 : ℝ))) p :=
      analyticAt_id.prod analyticAt_const
    exact AnalyticAt.comp (g := derivSnd^[n] F) (f := fun x : Fin 3 → ℝ ↦ (x, (0 : ℝ))) h1 h2
  -- Not all `t`-derivatives vanish on `ball 0 (δ / 2) × {0}`.
  have hex : ∃ n : ℕ, ∃ p ∈ ball (0 : Fin 3 → ℝ) (δ / 2), derivSnd^[n] F (p, 0) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hF_nz
    filter_upwards [ball_mem_nhds ((0 : Fin 3 → ℝ), (0 : ℝ)) hδ2] with q hq
    have hq' : ‖q.1‖ < δ / 2 ∧ ‖q.2‖ < δ / 2 := by
      rw [Metric.mem_ball, dist_eq_norm, show ((0 : Fin 3 → ℝ), (0 : ℝ)) = 0 from rfl,
        sub_zero, Prod.norm_def, max_lt_iff] at hq
      exact hq
    have hqp : q.1 ∈ ball (0 : Fin 3 → ℝ) (δ / 2) := mem_ball_zero_iff.mpr hq'.1
    have hqt : q.2 ∈ ball (0 : ℝ) (δ / 2) := mem_ball_zero_iff.mpr hq'.2
    let g : ℝ → ℝ := fun t ↦ F (q.1, t)
    have hg_an : AnalyticOnNhd ℝ g (ball 0 (δ / 2)) := fun t ht ↦
      (hF_an (q.1, t) (hmem_ball q.1 hqp t ht)).comp (analyticAt_const.prod analyticAt_id)
    obtain ⟨P, r, hP⟩ := hg_an 0 (mem_ball_self hδ2)
    have hP0 : ∀ n : ℕ, P n = 0 := fun n ↦ by
      have hid := iteratedDeriv_eq_derivSnd_iter isOpen_ball hF_an n q.1 0
        (hmem_ball q.1 hqp 0 (mem_ball_self hδ2))
      have h0 : iteratedDeriv n g 0 = 0 := hid.trans (hall n q.1 hqp)
      have hcoeff : (n.factorial : ℝ) * P n (fun _ ↦ 1) = 0 := by
        have hf := hP.factorial_smul (1 : ℝ) n
        rw [nsmul_eq_mul, ← iteratedDeriv_eq_iteratedFDeriv] at hf
        exact hf.trans h0
      have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hval : P n (fun _ ↦ 1) = 0 := (mul_eq_zero.mp hcoeff).resolve_left hfac
      ext
      simpa using hval
    have hg_ev0 : g =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Metric.eball_mem_nhds (0 : ℝ) hP.r_pos] with t ht
      have hsum := hP.hasSum (by simpa using ht)
      rw [zero_add] at hsum
      simp only [hP0, zero_apply] at hsum
      exact hsum.unique hasSum_zero
    exact hg_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0 : ℝ) (δ / 2)).isPreconnected (mem_ball_self hδ2) hg_ev0 hqt
  let k : ℕ := Nat.find hex
  have hk_spec : ∃ p ∈ ball (0 : Fin 3 → ℝ) (δ / 2), derivSnd^[k] F (p, 0) ≠ 0 := Nat.find_spec hex
  have hk_min : ∀ j < k, ∀ p ∈ ball (0 : Fin 3 → ℝ) (δ / 2), derivSnd^[j] F (p, 0) = 0 := by
    intro j hj
    have hnot := Nat.find_min hex hj
    push Not at hnot
    exact hnot
  -- Show `2 ≤ k` from `hF0` and `hF1` via the identity theorem on `ball 0 (δ / 2)`.
  have hk0 : k ≠ 0 := by
    intro h0
    obtain ⟨p, hp, hne⟩ := hk_spec
    rw [h0] at hne
    exact hne ((hDn_an 0).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0 : Fin 3 → ℝ) (δ / 2)).isPreconnected (mem_ball_self hδ2) hF0 hp)
  have hk1 : k ≠ 1 := by
    intro h1
    obtain ⟨p, hp, hne⟩ := hk_spec
    rw [h1] at hne
    exact hne ((hDn_an 1).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0 : Fin 3 → ℝ) (δ / 2)).isPreconnected (mem_ball_self hδ2) hF1 hp)
  have hk2 : 2 ≤ k := by omega
  -- Inductively factor out `q.2 ^ m` for every `m ≤ k`.
  have hfact : ∀ m ≤ k, ∃ G : (Fin 3 → ℝ) × ℝ → ℝ, AnalyticAt ℝ G (0, 0) ∧
      ∀ᶠ q in 𝓝 ((0 : Fin 3 → ℝ), (0 : ℝ)), F q = q.2 ^ m * G q := by
    intro m
    induction m with
    | zero =>
      intro _; exact ⟨F, hF, Filter.Eventually.of_forall fun q ↦ by simp⟩
    | succ m ih =>
      intro hmk
      obtain ⟨Gm, hGm_an, hGm_eq⟩ := ih (Nat.le_of_succ_le hmk)
      have hGm0 : ∀ᶠ p in 𝓝 (0 : Fin 3 → ℝ), Gm (p, 0) = 0 := by
        obtain ⟨ε, hε, hε_eq⟩ := Metric.eventually_nhds_iff_ball.mp
          (hGm_eq.and hGm_an.eventually_analyticAt)
        filter_upwards [ball_mem_nhds (0 : Fin 3 → ℝ) (lt_min hε hδ2)] with p hp
        have hp_ε : p ∈ ball (0 : Fin 3 → ℝ) ε := ball_subset_ball (min_le_left _ _) hp
        have hp_δ : p ∈ ball (0 : Fin 3 → ℝ) (δ / 2) := ball_subset_ball (min_le_right _ _) hp
        have heq_t : (fun t ↦ F (p, t)) =ᶠ[𝓝 (0 : ℝ)] fun t ↦ t ^ m * Gm (p, t) := by
          filter_upwards [ball_mem_nhds (0 : ℝ) hε] with t ht
          have hqt : (p, t) ∈ ball ((0 : Fin 3 → ℝ), (0 : ℝ)) ε := by
            rw [Metric.mem_ball, dist_eq_norm, Prod.mk_sub_mk, sub_zero, sub_zero, Prod.norm_def,
              max_lt_iff]
            exact ⟨mem_ball_zero_iff.mp hp_ε, mem_ball_zero_iff.mp ht⟩
          exact (hε_eq _ hqt).1
        have hGm_p : AnalyticAt ℝ (fun t ↦ Gm (p, t)) 0 := by
          have hq0 : (p, (0 : ℝ)) ∈ ball ((0 : Fin 3 → ℝ), (0 : ℝ)) ε := by
            rw [Metric.mem_ball, dist_eq_norm, Prod.mk_sub_mk, sub_zero, sub_zero, Prod.norm_def,
              max_lt_iff]
            exact ⟨mem_ball_zero_iff.mp hp_ε, by simpa using hε⟩
          exact (hε_eq _ hq0).2.comp (analyticAt_const.prod analyticAt_id)
        have hder_m : iteratedDeriv m (fun t ↦ F (p, t)) 0 = (m.factorial : ℝ) * Gm (p, 0) := by
          rw [heq_t.iteratedDeriv_eq, iteratedDeriv_pow_mul_zero m hGm_p]
        have h0 : iteratedDeriv m (fun t ↦ F (p, t)) 0 = 0 :=
          (iteratedDeriv_eq_derivSnd_iter isOpen_ball hF_an m p 0
            (hmem_ball p hp_δ 0 (mem_ball_self hδ2))).trans (hk_min m hmk p hp_δ)
        have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
        exact (mul_eq_zero.mp (hder_m.symm.trans h0)).resolve_left hfac
      obtain ⟨G', hG'_an, hG'_eq⟩ := hadamard_div_snd hGm_an hGm0
      refine ⟨G', hG'_an, ?_⟩
      filter_upwards [hGm_eq, hG'_eq] with q h1 h2
      rw [h1, h2, pow_succ]; ring
  obtain ⟨H, hH_an, hH_eq⟩ := hfact k le_rfl
  refine ⟨k, H, hk2, hH_an, hH_eq, ?_⟩
  intro hH0
  -- If `H (p, 0) = 0` near `0`, then `derivSnd^[k] F (p, 0) = 0` near `0`, hence on `ball 0 (δ/2)`.
  have hDk_ev0 : (fun p ↦ derivSnd^[k] F (p, 0)) =ᶠ[𝓝 (0 : Fin 3 → ℝ)] fun _ ↦ (0 : ℝ) := by
    obtain ⟨ε, hε, hε_eq⟩ := Metric.eventually_nhds_iff_ball.mp
      (hH_eq.and hH_an.eventually_analyticAt)
    filter_upwards [ball_mem_nhds (0 : Fin 3 → ℝ) (lt_min hε hδ2), hH0]
      with p hp hp0
    have hp_ε : p ∈ ball (0 : Fin 3 → ℝ) ε := ball_subset_ball (min_le_left _ _) hp
    have hp_δ : p ∈ ball (0 : Fin 3 → ℝ) (δ / 2) := ball_subset_ball (min_le_right _ _) hp
    have heq_t : (fun t ↦ F (p, t)) =ᶠ[𝓝 (0 : ℝ)] fun t ↦ t ^ k * H (p, t) := by
      filter_upwards [ball_mem_nhds (0 : ℝ) hε] with t ht
      have hqt : (p, t) ∈ ball ((0 : Fin 3 → ℝ), (0 : ℝ)) ε := by
        rw [Metric.mem_ball, dist_eq_norm, Prod.mk_sub_mk, sub_zero, sub_zero, Prod.norm_def,
          max_lt_iff]
        exact ⟨mem_ball_zero_iff.mp hp_ε, mem_ball_zero_iff.mp ht⟩
      exact (hε_eq _ hqt).1
    have hHp : AnalyticAt ℝ (fun t ↦ H (p, t)) 0 := by
      have hq0 : (p, (0 : ℝ)) ∈ ball ((0 : Fin 3 → ℝ), (0 : ℝ)) ε := by
        rw [Metric.mem_ball, dist_eq_norm, Prod.mk_sub_mk, sub_zero, sub_zero, Prod.norm_def,
          max_lt_iff]
        exact ⟨mem_ball_zero_iff.mp hp_ε, by simpa using hε⟩
      exact (hε_eq _ hq0).2.comp (analyticAt_const.prod analyticAt_id)
    rw [← iteratedDeriv_eq_derivSnd_iter isOpen_ball hF_an k p 0
      (hmem_ball p hp_δ 0 (mem_ball_self hδ2)), heq_t.iteratedDeriv_eq,
      iteratedDeriv_pow_mul_zero k hHp, hp0, mul_zero]
  obtain ⟨p, hp, hne⟩ := hk_spec
  exact hne ((hDn_an k).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball (0 : Fin 3 → ℝ) (δ / 2)).isPreconnected (mem_ball_self hδ2) hDk_ev0 hp)

end HadamardHyperplane

/-! ### Section 2: Pseudoconvex Power-Factor Sign-Change Contradiction -/

section PowerFactorSignChange

private lemma cdiff_pow_comp_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {u : V → ℝ} {z : V} (hu : DifferentiableAt ℝ u z) (k : ℕ) (v : V) :
    cdiff (fun x ↦ (u x) ^ k) z v = (((k : ℝ) * (u z) ^ (k - 1) : ℝ) : ℂ) * cdiff u z v := by
  have hd : HasFDerivAt (fun x ↦ (u x) ^ k) (((k : ℝ) * (u z) ^ (k - 1)) • fderiv ℝ u z) z := by
    have hp : HasDerivAt (fun t : ℝ ↦ t ^ k) ((k : ℝ) * (u z) ^ (k - 1)) (u z) := by
      simpa using hasDerivAt_pow k (u z)
    exact hp.comp_hasFDerivAt z hu.hasFDerivAt
  rw [cdiff_apply, cdiff_apply, hd.fderiv]
  simp only [smul_apply, smul_eq_mul, Complex.ofReal_mul]
  ring

private lemma cdiff_mul_apply' {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {a b : V → ℝ} {z : V} (ha : DifferentiableAt ℝ a z) (hb : DifferentiableAt ℝ b z) (v : V) :
    cdiff (fun x ↦ a x * b x) z v = (a z : ℂ) * cdiff b z v + (b z : ℂ) * cdiff a z v := by
  have hd : HasFDerivAt (fun x ↦ a x * b x) (a z • fderiv ℝ b z + b z • fderiv ℝ a z) z :=
    ha.hasFDerivAt.mul hb.hasFDerivAt
  rw [cdiff_apply, cdiff_apply, cdiff_apply, hd.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul]
  ring

/-- Helper: if `m` is odd and `A 0 ≠ 0`, `t ↦ t ^ m * A t + |t| ^ (m + 1) * B t` takes strictly
negative values arbitrarily close to `0`. -/
private lemma exists_neg_of_odd_leading {m : ℕ} (hm : Odd m) {A B : ℝ → ℝ}
    (hA : ContinuousAt A 0) (hB : ContinuousAt B 0) (hA0 : A 0 ≠ 0) :
    ∀ δ > 0, ∃ t ∈ ball (0 : ℝ) δ, t ^ m * A t + |t| ^ (m + 1) * B t < 0 := by
  intro δ hδ
  let s : ℝ := if 0 < A 0 then -1 else 1
  have hs_abs : |s| = 1 := by
    dsimp only [s]; split_ifs <;> norm_num
  have hs_pow : s ^ m = s := by
    dsimp only [s]
    split_ifs
    · exact hm.neg_one_pow
    · exact one_pow m
  have hsA0 : s * A 0 < 0 := by
    dsimp only [s]
    split_ifs with h
    · linarith
    · push Not at h
      have hlt : A 0 < 0 := lt_of_le_of_ne h hA0
      linarith
  have hcont : ContinuousAt (fun ε : ℝ ↦ s * A (s * ε) + ε * B (s * ε)) 0 := by
    have hs_mul : ContinuousAt (fun ε : ℝ ↦ s * ε) 0 :=
      continuousAt_const.mul continuousAt_id
    have h1 : ContinuousAt (fun ε : ℝ ↦ A (s * ε)) 0 :=
      (show ContinuousAt A (s * 0) by simpa using hA).comp hs_mul
    have h2 : ContinuousAt (fun ε : ℝ ↦ B (s * ε)) 0 :=
      (show ContinuousAt B (s * 0) by simpa using hB).comp hs_mul
    exact (continuousAt_const.mul h1).add (continuousAt_id.mul h2)
  have hval0 : s * A (s * 0) + 0 * B (s * 0) < 0 := by simpa using hsA0
  obtain ⟨r, hr, hr_neg⟩ := Metric.eventually_nhds_iff_ball.mp
    (hcont.eventually (Iio_mem_nhds hval0))
  let ε : ℝ := min (r / 2) (δ / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hr) (half_pos hδ)
  refine ⟨s * ε, ?_, ?_⟩
  · rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_mul, hs_abs, one_mul, abs_of_pos hε_pos]
    exact (min_le_right _ _).trans_lt (half_lt_self hδ)
  · have hε_r : ε ∈ ball (0 : ℝ) r := by
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos hε_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hr)
    have hneg : s * A (s * ε) + ε * B (s * ε) < 0 := hr_neg ε hε_r
    have heq : (s * ε) ^ m * A (s * ε) + |s * ε| ^ (m + 1) * B (s * ε) =
        ε ^ m * (s * A (s * ε) + ε * B (s * ε)) := by
      rw [mul_pow, hs_pow, abs_mul, hs_abs, one_mul, abs_of_pos hε_pos, pow_succ]
      ring
    rw [heq]
    exact mul_neg_of_pos_of_neg (pow_pos hε_pos m) hneg

/-- **Diederich–Fornæss Proposition 1 (Sign-Change Contradiction)**: along a Levi-nonflat
real-analytic hypersurface `{u = 0} ⊂ ℂ²`, a pseudoconvex function factoring as `f = u ^ k * H`
with `k ≥ 2`, `H(q₁) ≠ 0`, and `L_u(q₁) ≠ 0` is impossible. -/
theorem contradiction_of_pseudoconvex_power_factor
    {u H f : (ℂ × ℂ) → ℝ} {q₁ : ℂ × ℂ} {k : ℕ} (hk : 2 ≤ k)
    (hu_an : AnalyticAt ℝ u q₁) (hH_an : AnalyticAt ℝ H q₁)
    (hu_dir : ∀ᶠ t : ℝ in 𝓝 0, u (q₁ + ((t : ℂ) • (0, (1 : ℂ)))) = t)
    (hu_x2 : ∀ᶠ z in 𝓝 q₁, (cdiff u z (0, 1)).re = 1)
    (hH0 : H q₁ ≠ 0)
    {v_N : ℂ × ℂ} (hv_cd : cdiff u q₁ v_N = 0) (hv_1 : v_N.1 = 1)
    (hLu : (TauCeti.leviForm u q₁ v_N v_N).re ≠ 0)
    (hf_eq : ∀ᶠ z in 𝓝 q₁, f z = (u z) ^ k * H z)
    {C : ℝ} (hC : 0 ≤ C)
    (hpsc : ∀ᶠ z in 𝓝 q₁, ∀ v' : ℂ × ℂ,
      0 ≤ (TauCeti.leviForm f z v' v').re + C * ‖cdiff f z v'‖ * ‖v'‖ +
        C * ‖cdiff f z v'‖ ^ 2) :
    False := by
  let q : ℝ → ℂ × ℂ := fun t ↦ q₁ + ((t : ℂ) • (0, (1 : ℂ)))
  have hq_cont : Continuous q := by dsimp only [q]; fun_prop
  have hq0 : q 0 = q₁ := by simp [q]
  have hq_nhds : ∀ {s : Set (ℂ × ℂ)}, s ∈ 𝓝 q₁ → ∀ᶠ t in 𝓝 (0 : ℝ), q t ∈ s := fun hs ↦
    hq_cont.continuousAt.preimage_mem_nhds (by rwa [hq0])
  have hcd_u_cont : ∀ w : ℂ × ℂ, ContinuousAt (fun z ↦ cdiff u z w) q₁ := fun w ↦
    (analyticAt_cdiff_apply hu_an w).continuousAt
  have hcd_H_cont : ∀ w : ℂ × ℂ, ContinuousAt (fun z ↦ cdiff H z w) q₁ := fun w ↦
    (analyticAt_cdiff_apply hH_an w).continuousAt
  have hLu_cont : ContinuousAt (fun z ↦ fderiv ℝ (fderiv ℝ u) z) q₁ :=
    hu_an.fderiv.fderiv.continuousAt
  have hLH_cont : ContinuousAt (fun z ↦ fderiv ℝ (fderiv ℝ H) z) q₁ :=
    hH_an.fderiv.fderiv.continuousAt
  -- Exact Levi form of `f = u ^ k * H` near `q₁`.
  have hLf_eq : ∀ᶠ z in 𝓝 q₁, ∀ v' : ℂ × ℂ,
      (TauCeti.leviForm f z v' v').re =
        (u z) ^ k * (TauCeti.leviForm H z v' v').re +
        H z * ((k : ℝ) * (u z) ^ (k - 1) * (TauCeti.leviForm u z v' v').re +
          (k : ℝ) * ((k - 1 : ℕ) : ℝ) * (u z) ^ (k - 2) * (4 : ℝ)⁻¹ * ‖cdiff u z v'‖ ^ 2) +
        (2 : ℝ)⁻¹ * (k : ℝ) * (u z) ^ (k - 1) * (conj (cdiff u z v') * cdiff H z v').re ∧
      cdiff f z v' =
        (((k : ℝ) * (u z) ^ (k - 1) * H z : ℝ) : ℂ) * cdiff u z v' +
          ((u z) ^ k : ℂ) * cdiff H z v' := by
    have hopen := (hu_an.eventually_analyticAt.and hH_an.eventually_analyticAt).and
      hf_eq.eventually_nhds
    filter_upwards [hopen] with z ⟨⟨huz, hHz⟩, hfz⟩ v'
    have hfz_d : fderiv ℝ f z = fderiv ℝ (fun x ↦ (u x) ^ k * H x) z :=
      Filter.EventuallyEq.fderiv_eq hfz
    have hfz_d2 : fderiv ℝ (fderiv ℝ f) z =
        fderiv ℝ (fderiv ℝ (fun x ↦ (u x) ^ k * H x)) z :=
      Filter.EventuallyEq.fderiv_eq
        (hfz.eventually_nhds.mono fun _ h ↦ Filter.EventuallyEq.fderiv_eq h)
    have huk_cd : ContDiffAt ℝ 2 (fun x ↦ (u x) ^ k) z :=
      (contDiffAt_id.pow k).comp z (huz.contDiffAt (n := 2))
    have hH_cd : ContDiffAt ℝ 2 H z := hHz.contDiffAt (n := 2)
    have hu_cd : ContDiffAt ℝ 2 u z := huz.contDiffAt (n := 2)
    have hcd_eq : cdiff f z v' = cdiff (fun x ↦ (u x) ^ k * H x) z v' := by
      rw [cdiff_apply, cdiff_apply, hfz_d]
    have hL_eq : TauCeti.leviForm f z v' v' =
        TauCeti.leviForm (fun x ↦ (u x) ^ k * H x) z v' v' := by
      apply Complex.ext
      · rw [TauCeti.re_leviForm_apply, TauCeti.re_leviForm_apply, hfz_d2]
      · rw [TauCeti.im_leviForm_apply, TauCeti.im_leviForm_apply, hfz_d2]
    have hpow_d1 : deriv (fun t : ℝ ↦ t ^ k) (u z) = (k : ℝ) * (u z) ^ (k - 1) := by
      simp
    have hpow_d2 : iteratedDeriv 2 (fun t : ℝ ↦ t ^ k) (u z) =
        (k : ℝ) * ((k - 1 : ℕ) : ℝ) * (u z) ^ (k - 2) := by
      have h1 : deriv (fun t : ℝ ↦ t ^ k) = fun t ↦ (k : ℝ) * t ^ (k - 1) := by
        funext t; simp
      rw [iteratedDeriv_succ, iteratedDeriv_one, h1]
      have hd : HasDerivAt (fun t : ℝ ↦ (k : ℝ) * t ^ (k - 1))
          ((k : ℝ) * (((k - 1 : ℕ) : ℝ) * (u z) ^ (k - 1 - 1))) (u z) :=
        (hasDerivAt_pow (k - 1) (u z)).const_mul (k : ℝ)
      have hsub : k - 1 - 1 = k - 2 := by omega
      rw [hd.deriv, hsub]; ring
    constructor
    · rw [hL_eq]
      have hmul := TauCeti.leviForm_mul_apply (f := fun x ↦ (u x) ^ k) (g := H) huk_cd hH_cd v' v'
      have hcomp := TauCeti.leviForm_scalar_comp_apply (φ := fun t : ℝ ↦ t ^ k) (f := u)
        (contDiffAt_id.pow k) hu_cd v' v'
      have hmul_re := congrArg Complex.re hmul
      have hcomp_re := congrArg Complex.re hcomp
      have hcd_pk : StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ (fun x ↦ (u x) ^ k) z) v' =
          (((k : ℝ) * (u z) ^ (k - 1) : ℝ) : ℂ) * cdiff u z v' :=
        cdiff_pow_comp_apply huz.differentiableAt k v'
      have hcd_u_eq : StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ u z) v' = cdiff u z v' := rfl
      have hcd_H_eq : StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ H z) v' = cdiff H z v' := rfl
      have hconj_mul : (conj (cdiff u z v') * cdiff u z v').re = ‖cdiff u z v'‖ ^ 2 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      have hconj_sym : (conj (cdiff H z v') * cdiff u z v').re =
          (conj (cdiff u z v') * cdiff H z v').re := by
        rw [← Complex.conj_re (conj (cdiff H z v') * cdiff u z v'), map_mul,
          starRingEnd_self_apply, mul_comm]
      have hinv4 : (4 : ℂ)⁻¹ = ((4⁻¹ : ℝ) : ℂ) := by norm_num
      have hre_ofReal : ∀ (r : ℝ) (w : ℂ), ((r : ℂ) * w).re = r * w.re := fun r w ↦ by
        simp [Complex.mul_re]
      have hcomp_re' : (TauCeti.leviForm ((fun t : ℝ ↦ t ^ k) ∘ u) z v' v').re =
          (k : ℝ) * (u z) ^ (k - 1) * (TauCeti.leviForm u z v' v').re +
            (k : ℝ) * ((k - 1 : ℕ) : ℝ) * (u z) ^ (k - 2) *
              (4⁻¹ * ‖cdiff u z v'‖ ^ 2) := by
        rw [hcomp_re, hpow_d1, hpow_d2, hcd_u_eq, hinv4, Complex.add_re, hre_ofReal, hre_ofReal,
          hre_ofReal, hconj_mul]
      have hcross_re :
          (conj ((((k : ℝ) * (u z) ^ (k - 1) : ℝ) : ℂ) * cdiff u z v') * cdiff H z v' +
            conj (cdiff H z v') *
              ((((k : ℝ) * (u z) ^ (k - 1) : ℝ) : ℂ) * cdiff u z v')).re =
          2 * ((k : ℝ) * (u z) ^ (k - 1) * (conj (cdiff u z v') * cdiff H z v').re) := by
        rw [map_mul, Complex.conj_ofReal, Complex.add_re]
        have h1 : ((((k : ℝ) * (u z) ^ (k - 1) : ℝ) : ℂ) * conj (cdiff u z v') * cdiff H z v').re =
            (k : ℝ) * (u z) ^ (k - 1) * (conj (cdiff u z v') * cdiff H z v').re := by
          rw [mul_assoc, hre_ofReal]
        have h2 : (conj (cdiff H z v') *
            ((((k : ℝ) * (u z) ^ (k - 1) : ℝ) : ℂ) * cdiff u z v')).re =
            (k : ℝ) * (u z) ^ (k - 1) * (conj (cdiff H z v') * cdiff u z v').re := by
          rw [show conj (cdiff H z v') * ((((k : ℝ) * (u z) ^ (k - 1) : ℝ) : ℂ) * cdiff u z v') =
            (((k : ℝ) * (u z) ^ (k - 1) : ℝ) : ℂ) * (conj (cdiff H z v') * cdiff u z v') by ring,
            hre_ofReal]
        rw [h1, h2, hconj_sym]; ring
      change (TauCeti.leviForm ((fun x ↦ (u x) ^ k) * H) z v' v').re = _
      rw [hmul_re, hinv4, Complex.add_re, Complex.add_re, hre_ofReal, hre_ofReal, hre_ofReal,
        hcd_pk, hcd_H_eq, hcross_re]
      change (u z) ^ k * (TauCeti.leviForm H z v' v').re +
        H z * (TauCeti.leviForm ((fun t : ℝ ↦ t ^ k) ∘ u) z v' v').re + _ = _
      rw [hcomp_re']
      ring
    · have hpow_d : DifferentiableAt ℝ (fun x ↦ (u x) ^ k) z := huz.differentiableAt.pow k
      rw [hcd_eq, cdiff_mul_apply' hpow_d hHz.differentiableAt,
        cdiff_pow_comp_apply huz.differentiableAt k]
      simp only [Complex.ofReal_mul, Complex.ofReal_pow]
      ring
  rcases Nat.even_or_odd k with hk_even | hk_odd
  · -- Case 1: `k` is even (`k ≥ 2`), so `m = k - 1` is odd. Use complex tangent `v'(t) ∈ ker ∂u`.
    have hm_odd : Odd (k - 1) := by
      rcases hk_even with ⟨j, rfl⟩
      refine ⟨j - 1, ?_⟩
      omega
    let v' : ℝ → ℂ × ℂ := fun t ↦ (1, -(cdiff u (q t) (1, 0) / cdiff u (q t) (0, 1)))
    have hv'_cd0 : ∀ᶠ t : ℝ in 𝓝 0, cdiff u (q t) (v' t) = 0 := by
      filter_upwards [hq_nhds hu_x2] with t ht
      have hne : cdiff u (q t) (0, 1) ≠ 0 := fun h0 ↦ by
        rw [h0, Complex.zero_re] at ht; linarith
      have hsplit : v' t = (1 : ℂ) • ((1, 0) : ℂ × ℂ) +
          (-(cdiff u (q t) (1, 0) / cdiff u (q t) (0, 1))) • ((0, 1) : ℂ × ℂ) := by
        apply Prod.ext <;> simp [v']
      rw [hsplit, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, one_mul, neg_mul,
        div_mul_cancel₀ _ hne, add_neg_cancel]
    have hv'0 : v' 0 = v_N := by
      have hne : cdiff u q₁ (0, 1) ≠ 0 := fun h0 ↦ by
        have := hu_x2.self_of_nhds; rw [h0, Complex.zero_re] at this; linarith
      have hsplit : v_N = (1 : ℂ) • ((1, 0) : ℂ × ℂ) + v_N.2 • ((0, 1) : ℂ × ℂ) := by
        apply Prod.ext <;> simp [hv_1]
      have hcd := hv_cd
      rw [hsplit, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, one_mul] at hcd
      have h2 : v_N.2 = -(cdiff u q₁ (1, 0) / cdiff u q₁ (0, 1)) := by
        rw [← neg_div]
        exact eq_div_of_mul_eq hne (eq_neg_of_add_eq_zero_right hcd)
      apply Prod.ext
      · simp [v', hv_1]
      · simp [v', hq0, h2]
    have hv'_cont : ContinuousAt v' 0 := by
      have hne : cdiff u q₁ (0, 1) ≠ 0 := fun h0 ↦ by
        have := hu_x2.self_of_nhds; rw [h0, Complex.zero_re] at this; linarith
      have h1 : ContinuousAt (fun t ↦ cdiff u (q t) (1, 0)) 0 :=
        (show ContinuousAt (fun z ↦ cdiff u z (1, 0)) (q 0) by
          rw [hq0]; exact hcd_u_cont (1, 0)).comp hq_cont.continuousAt
      have h2 : ContinuousAt (fun t ↦ cdiff u (q t) (0, 1)) 0 :=
        (show ContinuousAt (fun z ↦ cdiff u z (0, 1)) (q 0) by
          rw [hq0]; exact hcd_u_cont (0, 1)).comp hq_cont.continuousAt
      exact continuousAt_const.prodMk (h1.div h2 (by rwa [hq0])).neg
    -- Bound the pseudoconvexity LHS by `t^(k-1) * A(t) + |t|^k * B(t)` with `A(0) ≠ 0`.
    let A : ℝ → ℝ := fun t ↦ (k : ℝ) * H (q t) * (TauCeti.leviForm u (q t) (v' t) (v' t)).re
    let B : ℝ → ℝ := fun t ↦
      |(TauCeti.leviForm H (q t) (v' t) (v' t)).re| +
      C * ‖cdiff H (q t) (v' t)‖ * ‖v' t‖ +
      C * ‖cdiff H (q t) (v' t)‖ ^ 2
    have hA_cont : ContinuousAt A 0 := by
      have hH_c : ContinuousAt (fun t ↦ H (q t)) 0 :=
        (show ContinuousAt H (q 0) by rw [hq0]; exact hH_an.continuousAt).comp hq_cont.continuousAt
      have hL_c : ContinuousAt (fun t ↦ (TauCeti.leviForm u (q t) (v' t) (v' t)).re) 0 := by
        have h1 : ContinuousAt (fun t ↦ fderiv ℝ (fderiv ℝ u) (q t)) 0 :=
          (show ContinuousAt (fun z ↦ fderiv ℝ (fderiv ℝ u) z) (q 0) by
          rw [hq0]; exact hLu_cont).comp hq_cont.continuousAt
        have h2 : ContinuousAt (fun t ↦ I • v' t) 0 := hv'_cont.const_smul I
        have h_eq : (fun t ↦ (TauCeti.leviForm u (q t) (v' t) (v' t)).re) =
            fun t ↦ (fderiv ℝ (fderiv ℝ u) (q t) (v' t) (v' t) +
              fderiv ℝ (fderiv ℝ u) (q t) (I • v' t) (I • v' t)) / 4 :=
          funext fun t ↦ TauCeti.re_leviForm_apply u (q t) (v' t) (v' t)
        rw [h_eq]
        exact (((h1.clm_apply hv'_cont).clm_apply hv'_cont).add
          ((h1.clm_apply h2).clm_apply h2)).div_const 4
      exact (continuousAt_const.mul hH_c).mul hL_c
    have hB_cont : ContinuousAt B 0 := by
      have hcdH_c : ContinuousAt (fun t ↦ cdiff H (q t) (v' t)) 0 := by
        have h1 : ContinuousAt (fun t ↦ cdiff H (q t) (1, 0)) 0 :=
          (show ContinuousAt (fun z ↦ cdiff H z (1, 0)) (q 0) by
          rw [hq0]; exact hcd_H_cont (1, 0)).comp hq_cont.continuousAt
        have h2 : ContinuousAt (fun t ↦ cdiff H (q t) (0, 1)) 0 :=
          (show ContinuousAt (fun z ↦ cdiff H z (0, 1)) (q 0) by
          rw [hq0]; exact hcd_H_cont (0, 1)).comp hq_cont.continuousAt
        have h_eq : (fun t ↦ cdiff H (q t) (v' t)) =
            fun t ↦ cdiff H (q t) (1, 0) + (v' t).2 * cdiff H (q t) (0, 1) := funext fun t ↦ by
          have hs : v' t = (1 : ℂ) • ((1, 0) : ℂ × ℂ) + (v' t).2 • ((0, 1) : ℂ × ℂ) := by
            apply Prod.ext <;> simp [v']
          conv_lhs => rw [hs]
          rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, one_mul]
        rw [h_eq]
        exact h1.add ((continuous_snd.continuousAt.comp hv'_cont).mul h2)
      have hLH_c : ContinuousAt (fun t ↦ (TauCeti.leviForm H (q t) (v' t) (v' t)).re) 0 := by
        have h1 : ContinuousAt (fun t ↦ fderiv ℝ (fderiv ℝ H) (q t)) 0 :=
          (show ContinuousAt (fun z ↦ fderiv ℝ (fderiv ℝ H) z) (q 0) by
          rw [hq0]; exact hLH_cont).comp hq_cont.continuousAt
        have h2 : ContinuousAt (fun t ↦ I • v' t) 0 := hv'_cont.const_smul I
        have h_eq : (fun t ↦ (TauCeti.leviForm H (q t) (v' t) (v' t)).re) =
            fun t ↦ (fderiv ℝ (fderiv ℝ H) (q t) (v' t) (v' t) +
              fderiv ℝ (fderiv ℝ H) (q t) (I • v' t) (I • v' t)) / 4 :=
          funext fun t ↦ TauCeti.re_leviForm_apply H (q t) (v' t) (v' t)
        rw [h_eq]
        exact (((h1.clm_apply hv'_cont).clm_apply hv'_cont).add
          ((h1.clm_apply h2).clm_apply h2)).div_const 4
      exact (hLH_c.abs.add ((continuousAt_const.mul hcdH_c.norm).mul hv'_cont.norm)).add
        (continuousAt_const.mul (hcdH_c.norm.pow 2))
    have hA0 : A 0 ≠ 0 := by
      dsimp only [A]
      rw [hq0, hv'0]
      exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hH0) hLu
    have hev_le : ∀ᶠ t : ℝ in 𝓝 0, 0 ≤ t ^ (k - 1) * A t + |t| ^ k * B t := by
      filter_upwards [hu_dir, hv'_cd0, hq_nhds hLf_eq, hq_nhds hpsc,
        ball_mem_nhds (0 : ℝ) zero_lt_one] with t hut hcd0 hLf hps ht1
      have hle := hps (v' t)
      obtain ⟨hL, hcd⟩ := hLf (v' t)
      rw [hut, hcd0] at hL hcd
      have hL' : (TauCeti.leviForm f (q t) (v' t) (v' t)).re =
          t ^ (k - 1) * A t + t ^ k * (TauCeti.leviForm H (q t) (v' t) (v' t)).re := by
        rw [hL]; simp only [A, norm_zero, zero_pow two_ne_zero, map_zero, zero_mul, mul_zero,
          Complex.zero_re, add_zero]; ring
      have hcd_norm : ‖cdiff f (q t) (v' t)‖ = |t| ^ k * ‖cdiff H (q t) (v' t)‖ := by
        rw [hcd, mul_zero, zero_add, norm_mul, Complex.norm_pow, Complex.norm_real,
          Real.norm_eq_abs]
      have ht_le1 : |t| ≤ 1 := le_of_lt (by simpa [Real.norm_eq_abs] using mem_ball_zero_iff.mp ht1)
      have hpow_le : |t| ^ (2 * k) ≤ |t| ^ k := by
        rw [two_mul, pow_add]
        exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg t) k)
          (pow_le_one₀ (abs_nonneg t) ht_le1)
      have hterm1 : t ^ k * (TauCeti.leviForm H (q t) (v' t) (v' t)).re ≤
          |t| ^ k * |(TauCeti.leviForm H (q t) (v' t) (v' t)).re| := by
        calc t ^ k * (TauCeti.leviForm H (q t) (v' t) (v' t)).re
            ≤ |t ^ k * (TauCeti.leviForm H (q t) (v' t) (v' t)).re| := le_abs_self _
          _ = |t| ^ k * |(TauCeti.leviForm H (q t) (v' t) (v' t)).re| := by
            rw [abs_mul, abs_pow]
      have hterm3 : C * (|t| ^ k * ‖cdiff H (q t) (v' t)‖) ^ 2 ≤
          |t| ^ k * (C * ‖cdiff H (q t) (v' t)‖ ^ 2) := by
        rw [mul_pow, ← pow_mul, mul_comm k 2]
        have hnn : 0 ≤ C * ‖cdiff H (q t) (v' t)‖ ^ 2 := by positivity
        nlinarith
      rw [hL', hcd_norm] at hle
      dsimp only [B]
      nlinarith
    obtain ⟨δ, hδ, hδ_le⟩ := Metric.eventually_nhds_iff_ball.mp hev_le
    obtain ⟨t, ht, hneg⟩ := exists_neg_of_odd_leading hm_odd hA_cont hB_cont hA0 δ hδ
    have hk_eq : k - 1 + 1 = k := by omega
    rw [hk_eq] at hneg
    linarith [hδ_le t ht]
  · -- Case 2: `k` is odd (`k ≥ 3`), so `m = k - 2` is odd. Use normal direction `v' = (0, 1)`.
    have hm_odd : Odd (k - 2) := by
      rcases hk_odd with ⟨j, rfl⟩
      refine ⟨j - 1, ?_⟩
      omega
    let v' : ℂ × ℂ := (0, 1)
    let A : ℝ → ℝ := fun t ↦
      (4 : ℝ)⁻¹ * (k : ℝ) * ((k - 1 : ℕ) : ℝ) * H (q t) * ‖cdiff u (q t) v'‖ ^ 2
    let B : ℝ → ℝ := fun t ↦
      |(TauCeti.leviForm H (q t) v' v').re| +
      |H (q t) * ((k : ℝ) * (TauCeti.leviForm u (q t) v' v').re)| +
      |(2 : ℝ)⁻¹ * (k : ℝ) * (conj (cdiff u (q t) v') * cdiff H (q t) v').re| +
      C * ((k : ℝ) * |H (q t)| * ‖cdiff u (q t) v'‖ + ‖cdiff H (q t) v'‖) * ‖v'‖ +
      C * ((k : ℝ) * |H (q t)| * ‖cdiff u (q t) v'‖ + ‖cdiff H (q t) v'‖) ^ 2
    have hH_c : ContinuousAt (fun t ↦ H (q t)) 0 :=
      (show ContinuousAt H (q 0) by rw [hq0]; exact hH_an.continuousAt).comp hq_cont.continuousAt
    have hcdU_c : ContinuousAt (fun t ↦ cdiff u (q t) v') 0 :=
      (show ContinuousAt (fun z ↦ cdiff u z v') (q 0) by
        rw [hq0]; exact hcd_u_cont v').comp hq_cont.continuousAt
    have hcdH_c : ContinuousAt (fun t ↦ cdiff H (q t) v') 0 :=
      (show ContinuousAt (fun z ↦ cdiff H z v') (q 0) by
        rw [hq0]; exact hcd_H_cont v').comp hq_cont.continuousAt
    have hLu_c : ContinuousAt (fun t ↦ (TauCeti.leviForm u (q t) v' v').re) 0 := by
      have h1 : ContinuousAt (fun t ↦ fderiv ℝ (fderiv ℝ u) (q t)) 0 :=
        (show ContinuousAt (fun z ↦ fderiv ℝ (fderiv ℝ u) z) (q 0) by
          rw [hq0]; exact hLu_cont).comp hq_cont.continuousAt
      have h_eq : (fun t ↦ (TauCeti.leviForm u (q t) v' v').re) =
          fun t ↦ (fderiv ℝ (fderiv ℝ u) (q t) v' v' +
            fderiv ℝ (fderiv ℝ u) (q t) (I • v') (I • v')) / 4 :=
        funext fun t ↦ TauCeti.re_leviForm_apply u (q t) v' v'
      rw [h_eq]
      exact (((h1.clm_apply continuousAt_const).clm_apply continuousAt_const).add
        ((h1.clm_apply continuousAt_const).clm_apply continuousAt_const)).div_const 4
    have hLH_c : ContinuousAt (fun t ↦ (TauCeti.leviForm H (q t) v' v').re) 0 := by
      have h1 : ContinuousAt (fun t ↦ fderiv ℝ (fderiv ℝ H) (q t)) 0 :=
        (show ContinuousAt (fun z ↦ fderiv ℝ (fderiv ℝ H) z) (q 0) by
          rw [hq0]; exact hLH_cont).comp hq_cont.continuousAt
      have h_eq : (fun t ↦ (TauCeti.leviForm H (q t) v' v').re) =
          fun t ↦ (fderiv ℝ (fderiv ℝ H) (q t) v' v' +
            fderiv ℝ (fderiv ℝ H) (q t) (I • v') (I • v')) / 4 :=
        funext fun t ↦ TauCeti.re_leviForm_apply H (q t) v' v'
      rw [h_eq]
      exact (((h1.clm_apply continuousAt_const).clm_apply continuousAt_const).add
        ((h1.clm_apply continuousAt_const).clm_apply continuousAt_const)).div_const 4
    have hA_cont : ContinuousAt A 0 :=
      ((continuousAt_const.mul hH_c).mul (hcdU_c.norm.pow 2))
    have hB_cont : ContinuousAt B 0 := by
      have h1 : ContinuousAt (fun t ↦ (conj (cdiff u (q t) v') * cdiff H (q t) v').re) 0 :=
        Complex.continuous_re.continuousAt.comp
          ((Complex.continuous_conj.continuousAt.comp hcdU_c).mul hcdH_c)
      have h2 : ContinuousAt (fun t ↦ (k : ℝ) * |H (q t)| * ‖cdiff u (q t) v'‖ +
          ‖cdiff H (q t) v'‖) 0 :=
        ((continuousAt_const.mul hH_c.abs).mul hcdU_c.norm).add hcdH_c.norm
      exact (((hLH_c.abs.add (hH_c.mul (continuousAt_const.mul hLu_c)).abs).add
        (continuousAt_const.mul h1).abs).add
        ((continuousAt_const.mul h2).mul continuousAt_const)).add
        (continuousAt_const.mul (h2.pow 2))
    have hA0 : A 0 ≠ 0 := by
      dsimp only [A]
      rw [hq0]
      have hre1 : (cdiff u q₁ v').re = 1 := hu_x2.self_of_nhds
      have hnorm_pos : 0 < ‖cdiff u q₁ v'‖ := by
        have := Complex.abs_re_le_norm (cdiff u q₁ v')
        rw [hre1, abs_one] at this; linarith
      have hk1_ne : ((k - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hk_ne) hk1_ne) hH0)
        (pow_ne_zero 2 hnorm_pos.ne')
    have hev_le : ∀ᶠ t : ℝ in 𝓝 0, 0 ≤ t ^ (k - 2) * A t + |t| ^ (k - 1) * B t := by
      filter_upwards [hu_dir, hq_nhds hLf_eq, hq_nhds hpsc,
        ball_mem_nhds (0 : ℝ) zero_lt_one] with t hut hLf hps ht1
      have hle := hps v'
      obtain ⟨hL, hcd⟩ := hLf v'
      rw [hut] at hL hcd
      have ht_le1 : |t| ≤ 1 := le_of_lt (by simpa [Real.norm_eq_abs] using mem_ball_zero_iff.mp ht1)
      have hpow_k : |t| ^ k ≤ |t| ^ (k - 1) := by
        rw [show k = (k - 1) + 1 by omega, pow_succ]
        exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg t) (k - 1)) ht_le1
      have hpow_2 : |t| ^ (2 * (k - 1)) ≤ |t| ^ (k - 1) := by
        rw [two_mul, pow_add]
        exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg t) (k - 1))
          (pow_le_one₀ (abs_nonneg t) ht_le1)
      let M : ℝ := (k : ℝ) * |H (q t)| * ‖cdiff u (q t) v'‖ + ‖cdiff H (q t) v'‖
      have hM_nn : 0 ≤ M := by positivity
      have hcd_le : ‖cdiff f (q t) v'‖ ≤ |t| ^ (k - 1) * M := by
        rw [hcd]
        calc ‖(((k : ℝ) * t ^ (k - 1) * H (q t) : ℝ) : ℂ) * cdiff u (q t) v' +
              (t ^ k : ℂ) * cdiff H (q t) v'‖
            ≤ ‖(((k : ℝ) * t ^ (k - 1) * H (q t) : ℝ) : ℂ) * cdiff u (q t) v'‖ +
              ‖(t ^ k : ℂ) * cdiff H (q t) v'‖ := norm_add_le _ _
          _ = |t| ^ (k - 1) * ((k : ℝ) * |H (q t)| * ‖cdiff u (q t) v'‖) +
              |t| ^ k * ‖cdiff H (q t) v'‖ := by
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
              abs_of_nonneg (Nat.cast_nonneg k), abs_pow, Complex.norm_pow, Complex.norm_real,
              Real.norm_eq_abs]
            ring
          _ ≤ |t| ^ (k - 1) * M := by
            dsimp only [M]; nlinarith [norm_nonneg (cdiff H (q t) v')]
      have hcd_sq : ‖cdiff f (q t) v'‖ ^ 2 ≤ |t| ^ (k - 1) * M ^ 2 := by
        calc ‖cdiff f (q t) v'‖ ^ 2 ≤ (|t| ^ (k - 1) * M) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hcd_le 2
          _ = |t| ^ (2 * (k - 1)) * M ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm (k - 1) 2]
          _ ≤ |t| ^ (k - 1) * M ^ 2 := by nlinarith [sq_nonneg M]
      have h1 : t ^ k * (TauCeti.leviForm H (q t) v' v').re ≤
          |t| ^ (k - 1) * |(TauCeti.leviForm H (q t) v' v').re| := by
        calc t ^ k * (TauCeti.leviForm H (q t) v' v').re
            ≤ |t ^ k * (TauCeti.leviForm H (q t) v' v').re| := le_abs_self _
          _ = |t| ^ k * |(TauCeti.leviForm H (q t) v' v').re| := by rw [abs_mul, abs_pow]
          _ ≤ |t| ^ (k - 1) * |(TauCeti.leviForm H (q t) v' v').re| := by
                nlinarith [abs_nonneg (TauCeti.leviForm H (q t) v' v').re]
      have h2 : t ^ (k - 1) * (H (q t) * ((k : ℝ) * (TauCeti.leviForm u (q t) v' v').re)) ≤
          |t| ^ (k - 1) * |H (q t) * ((k : ℝ) * (TauCeti.leviForm u (q t) v' v').re)| := by
        calc _ ≤ |t ^ (k - 1) * (H (q t) * ((k : ℝ) * (TauCeti.leviForm u (q t) v' v').re))| :=
              le_abs_self _
          _ = _ := by rw [abs_mul, abs_pow]
      have h3 : t ^ (k - 1) * ((2 : ℝ)⁻¹ * (k : ℝ) *
          (conj (cdiff u (q t) v') * cdiff H (q t) v').re) ≤
          |t| ^ (k - 1) * |(2 : ℝ)⁻¹ * (k : ℝ) *
            (conj (cdiff u (q t) v') * cdiff H (q t) v').re| := by
        calc _ ≤ |t ^ (k - 1) * ((2 : ℝ)⁻¹ * (k : ℝ) *
              (conj (cdiff u (q t) v') * cdiff H (q t) v').re)| := le_abs_self _
          _ = _ := by rw [abs_mul, abs_pow]
      have hL_split : (TauCeti.leviForm f (q t) v' v').re =
          t ^ (k - 2) * A t + t ^ k * (TauCeti.leviForm H (q t) v' v').re +
          t ^ (k - 1) * (H (q t) * ((k : ℝ) * (TauCeti.leviForm u (q t) v' v').re)) +
          t ^ (k - 1) * ((2 : ℝ)⁻¹ * (k : ℝ) *
            (conj (cdiff u (q t) v') * cdiff H (q t) v').re) := by
        rw [hL]; dsimp only [A]; ring
      rw [hL_split] at hle
      have hcm1 : C * ‖cdiff f (q t) v'‖ * ‖v'‖ ≤ |t| ^ (k - 1) * (C * M * ‖v'‖) := by
        have hnn : 0 ≤ C * ‖v'‖ := mul_nonneg hC (norm_nonneg v')
        nlinarith
      have hcm2 : C * ‖cdiff f (q t) v'‖ ^ 2 ≤ |t| ^ (k - 1) * (C * M ^ 2) := by
        nlinarith
      dsimp only [B, M] at hcm1 hcm2 ⊢
      linarith
    obtain ⟨δ, hδ, hδ_le⟩ := Metric.eventually_nhds_iff_ball.mp hev_le
    obtain ⟨t, ht, hneg⟩ := exists_neg_of_odd_leading hm_odd hA_cont hB_cont hA0 δ hδ
    have hk_eq : k - 2 + 1 = k - 1 := by omega
    rw [hk_eq] at hneg
    linarith [hδ_le t ht]

end PowerFactorSignChange

end Complex
