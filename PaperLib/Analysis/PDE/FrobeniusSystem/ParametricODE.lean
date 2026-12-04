/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.ODE.Gronwall

import Mathlib.Analysis.Analytic.ConvergenceRadius
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Analytic.Complexification.Basic
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.UniformLimit

/-!
# Grönwall Uniqueness Along Rays and Real-Analytic Parametric ODEs

This module establishes Grönwall uniqueness along radial segments in convex domains and local
real-analytic existence for parameter-dependent systems of ordinary differential equations
$\partial_t Y(t, p) = f(p, t, Y(t, p))$ with real-analytic initial data $Y(t_0, p) = g(p)$.
All results are proved constructively under standard Lean axioms.

## Main declarations

* `PDE.eq_zero_of_hasDerivAt_linear_Icc`: Grönwall vanishing on a compact interval
  `[a, b]` for solutions of linear differential equations `w'(t) = A(t)(w(t))` with `w(a) = 0`.
* `PDE.eqOn_of_hasDerivAt_locallyLip_convex`: Grönwall uniqueness on a convex set `Ω`
  for maps agreeing at `x₀ ∈ Ω` whose restrictions along rays from `x₀` solve
  `y'(t) = G(γ(t), y(t))` for a vector field `G` locally Lipschitz in its second argument.
* `PDE.exists_ball_lipschitzOnWith_snd_of_analyticOnNhd` and
  `PDE.eqOn_of_hasDerivAt_analyticOnNhd_convex`: automatic local Lipschitz property in the
  second variable and ray-uniqueness corollary for real-analytic `G`.
* `PDE.exists_analyticAt_parametric_ode`: local real-analytic existence for parametric
  ordinary differential equations `∂_t Y(t, p) = f(p, t, Y(t, p))` with `Y(t₀, p) = g(p)` via
  complexification, Picard iteration on a polydisc, and Cauchy-polydisc analyticity.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped NNReal ENNReal Interval

namespace PDE

/-! ### 1. Grönwall Uniqueness on Intervals and Convex Domains -/

section GronwallUniqueness

/-- **Linear Grönwall vanishing on a compact interval.** If `w : ℝ → E` is continuous on `[a, b]`,
vanishes at `a`, and satisfies `w'(t) = A(t)(w(t))` on `[a, b]` with `‖A(t)‖ ≤ K`, then `w = 0` on
`[a, b]`. -/
theorem eq_zero_of_hasDerivAt_linear_Icc
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : ℝ → E →L[ℝ] E} {w : ℝ → E} {a b K : ℝ}
    (hab : a ≤ b) (hK : 0 ≤ K)
    (hw_cont : ContinuousOn w (Set.Icc a b))
    (hwa : w a = 0)
    (hA : ∀ t ∈ Set.Icc a b, ‖A t‖ ≤ K)
    (hw' : ∀ t ∈ Set.Icc a b, HasDerivAt w (A t (w t)) t) :
    ∀ t ∈ Set.Icc a b, w t = 0 := by
  rcases eq_or_lt_of_le hab with rfl | _
  · intro t ht
    rw [Set.Icc_self, Set.mem_singleton_iff] at ht
    rwa [ht]
  · let K₀ : ℝ≥0 := ⟨K, hK⟩
    have hlip : ∀ t ∈ Set.Ico a b, LipschitzOnWith K₀ (fun y ↦ A t y) Set.univ := by
      intro t ht
      have hAt : ‖A t‖₊ ≤ K₀ := hA t (Set.Ico_subset_Icc_self ht)
      exact ((A t).lipschitzWith.weaken hAt).lipschitzOnWith
    have h0_deriv : ∀ t ∈ Set.Ico a b,
        HasDerivWithinAt (fun _ : ℝ ↦ (0 : E)) (A t 0) (Set.Ici t) t := by
      intro t _
      simpa only [map_zero] using hasDerivWithinAt_const t (Set.Ici t) (0 : E)
    have hdist := dist_le_of_trajectories_ODE_of_mem (δ := 0) hlip hw_cont
      (fun t ht ↦ (hw' t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt)
      (fun _ _ ↦ trivial) continuousOn_const h0_deriv (fun _ _ ↦ trivial)
      (by simp [hwa])
    intro t ht
    have hle := hdist t ht
    rw [zero_mul, dist_zero_right, norm_le_zero_iff] at hle
    exact hle

/-- **Grönwall uniqueness along rays on a convex domain.** Two maps `X₁, X₂ : V → E` agreeing at
`x₀ ∈ Ω` whose restrictions along every ray `t ↦ (1 - t) • x₀ + t • x` (`t ∈ [0, 1]`) solve
`y'(t) = G((1 - t) • x₀ + t • x, y(t))` coincide on `Ω` whenever `G` is locally Lipschitz in its
second argument along the graph of `X₁`. -/
theorem eqOn_of_hasDerivAt_locallyLip_convex
    {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set V} {U : Set (V × E)} {G : V × E → E} {X₁ X₂ : V → E} {x₀ : V}
    (hΩ : Convex ℝ Ω) (hx₀ : x₀ ∈ Ω)
    (hXU : ∀ x ∈ Ω, (x, X₁ x) ∈ U)
    (hG : ∀ p ∈ U, ∃ r > 0, ∃ K : ℝ≥0,
      ∀ v ∈ Metric.ball p.1 r, LipschitzOnWith K (fun y ↦ G (v, y)) (Metric.ball p.2 r))
    (h0 : X₁ x₀ = X₂ x₀)
    (hd₁ : ∀ x ∈ Ω, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ X₁ ((1 - s) • x₀ + s • x))
        (G ((1 - t) • x₀ + t • x, X₁ ((1 - t) • x₀ + t • x))) t)
    (hd₂ : ∀ x ∈ Ω, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ X₂ ((1 - s) • x₀ + s • x))
        (G ((1 - t) • x₀ + t • x, X₂ ((1 - t) • x₀ + t • x))) t) :
    Set.EqOn X₁ X₂ Ω := by
  intro x hx
  let γ : ℝ → V := fun t ↦ (1 - t) • x₀ + t • x
  let y₁ : ℝ → E := fun t ↦ X₁ (γ t)
  let y₂ : ℝ → E := fun t ↦ X₂ (γ t)
  have hγ_end : γ 1 = x := by simp [γ]
  rw [← hγ_end]
  change y₁ 1 = y₂ 1
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Ω :=
    fun t ht ↦ hΩ hx₀ hx (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hγ_cont : Continuous γ := by fun_prop
  have hy₁_cont : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContinuousAt y₁ t :=
    fun t ht ↦ (hd₁ x hx t ht).continuousAt
  have hy₂_cont : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContinuousAt y₂ t :=
    fun t ht ↦ (hd₂ x hx t ht).continuousAt
  have hy_zero : y₁ 0 = y₂ 0 := by simp [y₁, y₂, γ, h0]
  let S : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | y₁ t ≠ y₂ t}
  by_contra hne
  have hS : S.Nonempty := ⟨1, ⟨zero_le_one, le_rfl⟩, hne⟩
  have hbdd : BddBelow S := ⟨0, fun t ht ↦ ht.1.1⟩
  set t₀ := sInf S
  have ht₀_ge : 0 ≤ t₀ := le_csInf hS fun t ht ↦ ht.1.1
  have ht₀_le : t₀ ≤ 1 := (csInf_le hbdd ⟨⟨zero_le_one, le_rfl⟩, hne⟩).trans le_rfl
  have ht₀_mem : t₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨ht₀_ge, ht₀_le⟩
  have heq : y₁ t₀ = y₂ t₀ := by
    by_contra hne₀
    have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_ge fun h ↦ hne₀ (h ▸ hy_zero)
    have hev : ∀ᶠ t in 𝓝 t₀, y₁ t ≠ y₂ t := by
      have hsub_ne : y₁ t₀ - y₂ t₀ ≠ 0 := sub_ne_zero.mpr hne₀
      filter_upwards [((hy₁_cont t₀ ht₀_mem).sub (hy₂_cont t₀ ht₀_mem)).preimage_mem_nhds
        (isOpen_ne.mem_nhds hsub_ne)] with t ht
      exact sub_ne_zero.mp ht
    obtain ⟨δ, hδ, hδ_ne⟩ := Metric.eventually_nhds_iff.mp hev
    let t' := max (0 : ℝ) (t₀ - δ / 2)
    have ht'_lt : t' < t₀ := max_lt ht₀_pos (by linarith)
    have ht'_dist : dist t' t₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [le_max_left (0 : ℝ) (t₀ - δ / 2), le_max_right (0 : ℝ) (t₀ - δ / 2)]
    have ht'_mem : t' ∈ S :=
      ⟨⟨le_max_left _ _, ht'_lt.le.trans ht₀_le⟩, hδ_ne ht'_dist⟩
    exact not_lt_of_ge (csInf_le hbdd ht'_mem) ht'_lt
  have ht₀_lt : t₀ < 1 := lt_of_le_of_ne ht₀_le fun h1 ↦ hne (h1 ▸ heq)
  obtain ⟨r, hr, K, hLip⟩ := hG (γ t₀, y₁ t₀) (hXU (γ t₀) (hγ_mem t₀ ht₀_mem))
  have ev₁ : ∀ᶠ t in 𝓝 t₀, γ t ∈ Metric.ball (γ t₀) r :=
    hγ_cont.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hr)
  have ev₂ : ∀ᶠ t in 𝓝 t₀, y₁ t ∈ Metric.ball (y₁ t₀) r :=
    (hy₁_cont t₀ ht₀_mem).preimage_mem_nhds (Metric.ball_mem_nhds _ hr)
  have ev₃ : ∀ᶠ t in 𝓝 t₀, y₂ t ∈ Metric.ball (y₁ t₀) r := by
    have h := (hy₂_cont t₀ ht₀_mem).preimage_mem_nhds (Metric.ball_mem_nhds (y₂ t₀) hr)
    rwa [← heq] at h
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.eventually_nhds_iff.mp (ev₁.and (ev₂.and ev₃))
  let b := min 1 (t₀ + δ / 2)
  have hb : t₀ < b := lt_min ht₀_lt (by linarith)
  have hsub : ∀ t ∈ Set.Icc t₀ b, t ∈ Set.Icc (0 : ℝ) 1 :=
    fun t ht ↦ ⟨ht₀_ge.trans ht.1, ht.2.trans (min_le_left _ _)⟩
  have hball_of_mem : ∀ t ∈ Set.Icc t₀ b,
      γ t ∈ Metric.ball (γ t₀) r ∧ y₁ t ∈ Metric.ball (y₁ t₀) r ∧
        y₂ t ∈ Metric.ball (y₁ t₀) r := by
    intro t ht
    refine hδ_ball ?_
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
    linarith [ht.2, min_le_right (1 : ℝ) (t₀ + δ / 2)]
  have hagree : ∀ t ∈ Set.Icc t₀ b, y₁ t = y₂ t := by
    have hdist := dist_le_of_trajectories_ODE_of_mem (δ := 0)
      (fun t ht ↦ hLip (γ t) (hball_of_mem t (Set.Ico_subset_Icc_self ht)).1)
      (fun t ht ↦ (hy₁_cont t (hsub t ht)).continuousWithinAt)
      (fun t ht ↦ (hd₁ x hx t (hsub t (Set.Ico_subset_Icc_self ht))).hasDerivWithinAt)
      (fun t ht ↦ (hball_of_mem t (Set.Ico_subset_Icc_self ht)).2.1)
      (fun t ht ↦ (hy₂_cont t (hsub t ht)).continuousWithinAt)
      (fun t ht ↦ (hd₂ x hx t (hsub t (Set.Ico_subset_Icc_self ht))).hasDerivWithinAt)
      (fun t ht ↦ (hball_of_mem t (Set.Ico_subset_Icc_self ht)).2.2)
      (by simp [heq])
    intro t ht
    have hle := hdist t ht
    rw [zero_mul, dist_le_zero] at hle
    exact hle
  obtain ⟨t, htS, htb⟩ := (csInf_lt_iff hbdd hS).mp hb
  exact htS.2 (hagree t ⟨csInf_le hbdd htS, htb.le⟩)

private lemma sum_fin_succ_sub_castSucc {E : Type*} [AddCommGroup E] :
    ∀ {n : ℕ} (g : Fin (n + 1) → E),
      ∑ k : Fin n, (g k.succ - g k.castSucc) = g (Fin.last n) - g 0
  | 0, g => by simp
  | n + 1, g => by
    rw [Fin.sum_univ_castSucc]
    have hstep : ∀ k : Fin n, g k.castSucc.succ - g k.castSucc.castSucc =
        g k.succ.castSucc - g k.castSucc.castSucc := by
      intro k
      have hk : k.castSucc.succ = k.succ.castSucc := by ext; simp
      rw [hk]
    simp_rw [hstep]
    rw [sum_fin_succ_sub_castSucc (fun j : Fin (n + 1) ↦ g j.castSucc)]
    change (g (Fin.last n).castSucc - g 0) + (g (Fin.last (n + 1)) - g (Fin.last n).castSucc) =
      g (Fin.last (n + 1)) - g 0
    abel

private lemma norm_cmm_const_sub_const_le {W E : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (Q : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ W) E)
    {u v : W} {r : ℝ} (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r) :
    ‖Q (fun _ ↦ u) - Q (fun _ ↦ v)‖ ≤ (n : ℝ) * ‖Q‖ * r ^ (n - 1) * ‖u - v‖ := by
  let w : Fin (n + 1) → Fin n → W := fun k i ↦ if i.1 < k.1 then u else v
  have hw0 : w 0 = fun _ ↦ v := by ext i; simp [w]
  have hw_last : w (Fin.last n) = fun _ ↦ u := by ext i; simp [w, i.2]
  rw [← hw_last, ← hw0, ← sum_fin_succ_sub_castSucc (fun k ↦ Q (w k))]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ k ∈ (Finset.univ : Finset (Fin n)),
      ‖Q (w k.succ) - Q (w k.castSucc)‖ ≤ ‖Q‖ * r ^ (n - 1) * ‖u - v‖ := by
    intro k _
    have hupd_u : w k.succ = Function.update (w k.castSucc) k u := by
      ext i
      by_cases hik : i = k
      · subst hik; simp [w]
      · have hne : i.1 ≠ k.1 := fun h ↦ hik (Fin.ext h)
        simp [w, hik, le_iff_lt_or_eq, hne]
    have hupd_v : w k.castSucc = Function.update (w k.castSucc) k v := by
      ext i
      by_cases hik : i = k
      · subst hik; simp [w]
      · simp [hik]
    have hsub : Q (w k.succ) - Q (w k.castSucc) =
        Q (Function.update (w k.castSucc) k (u - v)) := by
      calc Q (w k.succ) - Q (w k.castSucc)
          = Q (Function.update (w k.castSucc) k u) - Q (Function.update (w k.castSucc) k v) := by
              rw [hupd_u]; congr 2
        _ = Q (Function.update (w k.castSucc) k (u - v)) := (Q.map_update_sub _ k u v).symm
    rw [hsub]
    refine (Q.le_opNorm _).trans ?_
    have hprod : ∏ i : Fin n, ‖Function.update (w k.castSucc) k (u - v) i‖ ≤
        r ^ (n - 1) * ‖u - v‖ := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), Function.update_self, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have herase : ∏ i ∈ Finset.univ.erase k, ‖Function.update (w k.castSucc) k (u - v) i‖ ≤
          ∏ _i ∈ Finset.univ.erase k, r := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i hi ↦ ?_
        have hik : i ≠ k := (Finset.mem_erase.mp hi).1
        rw [Function.update_of_ne hik]
        dsimp only [w]
        split_ifs
        · exact hu
        · exact hv
      refine herase.trans_eq ?_
      simp [Finset.card_erase_of_mem (Finset.mem_univ k)]
    calc ‖Q‖ * ∏ i : Fin n, ‖Function.update (w k.castSucc) k (u - v) i‖
        ≤ ‖Q‖ * (r ^ (n - 1) * ‖u - v‖) := mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
      _ = ‖Q‖ * r ^ (n - 1) * ‖u - v‖ := by ring
  refine (Finset.sum_le_sum hterm).trans_eq ?_
  simp [mul_assoc]

private lemma nat_succ_le_two_pow : ∀ m : ℕ, m + 1 ≤ 2 ^ m
  | 0 => le_rfl
  | m + 1 => by
    have ih := nat_succ_le_two_pow m
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    rw [pow_succ']
    omega

/-- A real-analytic map `G : V × E → E` on an open set `U` is locally Lipschitz in its second
variable around every point of `U`. -/
theorem exists_ball_lipschitzOnWith_snd_of_analyticOnNhd
    {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set (V × E)} {G : V × E → E}
    (hU : IsOpen U) (hG : AnalyticOnNhd ℝ G U) :
    ∀ p ∈ U, ∃ r > 0, ∃ K : ℝ≥0,
      ∀ v ∈ Metric.ball p.1 r, LipschitzOnWith K (fun y ↦ G (v, y)) (Metric.ball p.2 r) := by
  intro p hp
  obtain ⟨r₁, hr₁, hr₁U⟩ := Metric.isOpen_iff.mp hU p hp
  obtain ⟨P, r₀, hP⟩ := hG p hp
  obtain ⟨ρ, hρ_pos, hρ_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp
    (lt_min hP.r_pos (ENNReal.ofReal_pos.mpr hr₁))
  have hρ : 0 < (ρ : ℝ) := NNReal.coe_pos.mpr (ENNReal.coe_pos.mp hρ_pos)
  have hρ_r₀ : (ρ : ℝ≥0∞) < r₀ := hρ_lt.trans_le (min_le_left _ _)
  obtain ⟨C, hC_pos, hPC⟩ := P.norm_le_div_pow_of_pos_of_lt_radius hρ (hρ_r₀.trans_le hP.r_le)
  let r : ℝ := (ρ : ℝ) / 4
  have hr : 0 < r := by positivity
  let K : ℝ≥0 := ⟨4 * C / (ρ : ℝ), by positivity⟩
  refine ⟨r, hr, K, fun v hv ↦ LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩
  have hmem_eb : ∀ {y : E}, y ∈ Metric.ball p.2 r → (v, y) ∈ Metric.eball p r₀ := by
    intro y hy
    have hdist : dist (v, y) p < (ρ : ℝ) := by
      rw [Prod.dist_eq]
      have hmax : max (dist v p.1) (dist y p.2) < r :=
        max_lt (Metric.mem_ball.mp hv) (Metric.mem_ball.mp hy)
      dsimp only [r] at hmax
      linarith [hρ.le]
    rw [Metric.mem_eball, edist_dist]
    exact ((ENNReal.ofReal_lt_ofReal_iff hρ).mpr hdist).trans_eq ENNReal.ofReal_coe_nnreal
      |>.trans hρ_r₀
  have hsum : HasSum (fun n ↦ P n (fun _ ↦ (v, y₁) - p) - P n (fun _ ↦ (v, y₂) - p))
      (G (v, y₁) - G (v, y₂)) :=
    (hP.hasSum_sub (hmem_eb hy₁)).sub (hP.hasSum_sub (hmem_eb hy₂))
  have hdiff_norm : ‖((v, y₁) - p) - ((v, y₂) - p)‖ = dist y₁ y₂ := by
    have hsub : ((v, y₁) - p) - ((v, y₂) - p) = ((0 : V), y₁ - y₂) := by
      ext <;> simp
    rw [hsub, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _), dist_eq_norm]
  have hbound : ∀ n : ℕ, ‖P n (fun _ ↦ (v, y₁) - p) - P n (fun _ ↦ (v, y₂) - p)‖ ≤
      (2 * C / (ρ : ℝ)) * (1 / 2 : ℝ) ^ n * dist y₁ y₂ := by
    intro n
    have hu : ‖(v, y₁) - p‖ ≤ r := by
      rw [← dist_eq_norm, Prod.dist_eq]
      exact (max_lt (Metric.mem_ball.mp hv) (Metric.mem_ball.mp hy₁)).le
    have hv' : ‖(v, y₂) - p‖ ≤ r := by
      rw [← dist_eq_norm, Prod.dist_eq]
      exact (max_lt (Metric.mem_ball.mp hv) (Metric.mem_ball.mp hy₂)).le
    have hstep := (norm_cmm_const_sub_const_le (P n) hu hv').trans_eq (by rw [hdiff_norm])
    cases n with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, norm_le_zero_iff] at hstep
      rw [hstep, norm_zero]
      positivity
    | succ m =>
      have hm_pow : ((m + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ m := by
        exact_mod_cast nat_succ_le_two_pow m
      refine hstep.trans ?_
      simp only [Nat.add_sub_cancel]
      have hterm_le : ((m + 1 : ℕ) : ℝ) * ‖P (m + 1)‖ * r ^ m ≤
          (2 : ℝ) ^ m * (C / (ρ : ℝ) ^ (m + 1)) * ((ρ : ℝ) / 4) ^ m := by
        refine mul_le_mul (mul_le_mul hm_pow (hPC (m + 1)) (norm_nonneg _) (by positivity))
          le_rfl (by positivity) (by positivity)
      refine (mul_le_mul_of_nonneg_right hterm_le dist_nonneg).trans_eq ?_
      have hρ_ne : (ρ : ℝ) ≠ 0 := hρ.ne'
      have halg : (2 : ℝ) ^ m * (C / (ρ : ℝ) ^ (m + 1)) * ((ρ : ℝ) / 4) ^ m =
          (2 * C / (ρ : ℝ)) * (1 / 2 : ℝ) ^ (m + 1) := by
        have h4 : ((ρ : ℝ) / 4) ^ m = (ρ : ℝ) ^ m / (2 : ℝ) ^ (2 * m) := by
          rw [div_pow, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
        rw [h4, pow_succ (ρ : ℝ) m, pow_succ (1 / 2 : ℝ) m, two_mul, pow_add, div_pow, one_pow]
        field_simp [hρ_ne]
      rw [halg]
  have hgeom : HasSum (fun n : ℕ ↦ (2 * C / (ρ : ℝ)) * (1 / 2 : ℝ) ^ n * dist y₁ y₂)
      ((K : ℝ) * dist y₁ y₂) := by
    have h1 : HasSum (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) 2 := by
      convert hasSum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)
      norm_num
    convert (h1.mul_left (2 * C / (ρ : ℝ))).mul_right (dist y₁ y₂) using 1
    have hK_val : (K : ℝ) = 4 * C / (ρ : ℝ) := rfl
    rw [hK_val]
    ring
  rw [dist_eq_norm]
  exact hsum.norm_le_of_bounded hgeom hbound

/-- **Grönwall uniqueness along rays for real-analytic vector fields.** Corollary of
`eqOn_of_hasDerivAt_locallyLip_convex` when `G` is real-analytic on an open set `U`. -/
theorem eqOn_of_hasDerivAt_analyticOnNhd_convex
    {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set V} {U : Set (V × E)} {G : V × E → E} {X₁ X₂ : V → E} {x₀ : V}
    (hΩ : Convex ℝ Ω) (hx₀ : x₀ ∈ Ω)
    (hU : IsOpen U) (hXU : ∀ x ∈ Ω, (x, X₁ x) ∈ U)
    (hG : AnalyticOnNhd ℝ G U)
    (h0 : X₁ x₀ = X₂ x₀)
    (hd₁ : ∀ x ∈ Ω, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ X₁ ((1 - s) • x₀ + s • x))
        (G ((1 - t) • x₀ + t • x, X₁ ((1 - t) • x₀ + t • x))) t)
    (hd₂ : ∀ x ∈ Ω, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ X₂ ((1 - s) • x₀ + s • x))
        (G ((1 - t) • x₀ + t • x, X₂ ((1 - t) • x₀ + t • x))) t) :
    Set.EqOn X₁ X₂ Ω :=
  eqOn_of_hasDerivAt_locallyLip_convex hΩ hx₀ hXU
    (exists_ball_lipschitzOnWith_snd_of_analyticOnNhd hU hG) h0 hd₁ hd₂

end GronwallUniqueness

/-! ### 2. Complexification and Picard Iteration for Parametric ODEs -/

section ParametricODE

/-- Continuous linear equivalence identifying `(Fin d → 𝕜) × 𝕜 × (Fin m → 𝕜)` with
`Fin d ⊕ Unit ⊕ Fin m → 𝕜`. -/
private noncomputable def packCLE (𝕜 : Type*) [RCLike 𝕜] (d m : ℕ) :
    ((Fin d → 𝕜) × 𝕜 × (Fin m → 𝕜)) ≃L[𝕜] (Fin d ⊕ Unit ⊕ Fin m → 𝕜) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun q ↦ Sum.elim q.1 (Sum.elim (fun _ ↦ q.2.1) q.2.2)
      invFun := fun w ↦
        (fun i ↦ w (Sum.inl i), w (Sum.inr (Sum.inl ())), fun j ↦ w (Sum.inr (Sum.inr j)))
      map_add' := fun _ _ ↦ by
        ext x
        rcases x with i | ⟨⟨⟩ | j⟩ <;> rfl
      map_smul' := fun _ _ ↦ by
        ext x
        rcases x with i | ⟨⟨⟩ | j⟩ <;> rfl
      left_inv := fun ⟨_, _, _⟩ ↦ by
        ext <;> rfl
      right_inv := fun w ↦ by
        ext x
        rcases x with i | ⟨⟨⟩ | j⟩ <;> rfl }

private lemma packCLE_ofReal {d m : ℕ} (p : Fin d → ℝ) (t : ℝ) (y : Fin m → ℝ) :
    packCLE ℂ d m (fun i ↦ (p i : ℂ), (t : ℂ), fun j ↦ (y j : ℂ)) =
      fun x ↦ (packCLE ℝ d m (p, t, y) x : ℂ) := by
  ext x
  rcases x with i | ⟨⟨⟩ | j⟩ <;> rfl

private lemma packCLE_star {d m : ℕ} (q : (Fin d → ℂ) × ℂ × (Fin m → ℂ)) :
    packCLE ℂ d m (star q) = star (packCLE ℂ d m q) := by
  rcases q with ⟨z, t, w⟩
  ext x
  rcases x with i | ⟨⟨⟩ | j⟩ <;> rfl

private lemma packCLE_mem_ball {𝕜 : Type*} [RCLike 𝕜] {d m : ℕ} {R : ℝ} (hR : 0 < R)
    {z : Fin d → 𝕜} {t : 𝕜} {w : Fin m → 𝕜}
    (hz : z ∈ Metric.ball 0 R) (ht : t ∈ Metric.ball 0 R) (hw : w ∈ Metric.ball 0 R) :
    packCLE 𝕜 d m (z, t, w) ∈ Metric.ball 0 R := by
  rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hR]
  rintro (i | ⟨⟨⟩ | j⟩)
  · exact (norm_le_pi_norm z i).trans_lt (by simpa [dist_zero_right] using hz)
  · change ‖t‖ < R
    simpa [dist_zero_right] using ht
  · exact (norm_le_pi_norm w j).trans_lt (by simpa [dist_zero_right] using hw)

/-- Coordinatewise complex conjugation on `Fin m → ℂ` as an `ℝ`-linear isometry. -/
private noncomputable def conjPiLIE (m : ℕ) : (Fin m → ℂ) →ₗᵢ[ℝ] (Fin m → ℂ) where
  toFun := star
  map_add' := star_add
  map_smul' r x := by
    ext j
    simp [Complex.real_smul]
  norm_map' x := by
    simp [Pi.norm_def]

private lemma mem_closedBall_triple {d m : ℕ} {R : ℝ} {z : Fin d → ℂ} {t : ℂ} {w : Fin m → ℂ}
    (hz : ‖z‖ ≤ R) (ht : ‖t‖ ≤ R) (hw : ‖w‖ ≤ R) :
    (z, t, w) ∈ Metric.closedBall (0 : (Fin d → ℂ) × ℂ × (Fin m → ℂ)) R := by
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Prod.norm_def]
  exact max_le hz (max_le ht hw)

private lemma continuousOn_F_closedBall {d m : ℕ}
    {F : (Fin d → ℂ) × ℂ × (Fin m → ℂ) → (Fin m → ℂ)} {R r_f : ℝ} (hR_rf : R < r_f)
    (hF_an : ∀ z ∈ Metric.ball 0 r_f, ∀ t ∈ Metric.ball 0 r_f, ∀ w ∈ Metric.ball 0 r_f,
      AnalyticAt ℂ F (z, t, w)) :
    ContinuousOn F (Metric.closedBall (0 : (Fin d → ℂ) × ℂ × (Fin m → ℂ)) R) := by
  intro q hq
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Prod.norm_def] at hq
  exact (hF_an q.1 (mem_ball_zero_iff.mpr (((le_max_left _ _).trans hq).trans_lt hR_rf))
    q.2.1 (mem_ball_zero_iff.mpr ((((le_max_left _ _).trans
      ((le_max_right _ _).trans hq))).trans_lt hR_rf))
    q.2.2 (mem_ball_zero_iff.mpr ((((le_max_right _ _).trans
      ((le_max_right _ _).trans hq))).trans_lt hR_rf))).continuousAt.continuousWithinAt

private lemma scale_mem_polydisc {d : ℕ} {δ r : ℝ} {t : ℂ} {z : Fin d → ℂ} {τ : ℝ}
    (htz : (t, z) ∈ Metric.ball (0 : ℂ) δ ×ˢ Metric.ball (0 : Fin d → ℂ) r)
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    ((τ : ℂ) * t, z) ∈ Metric.ball (0 : ℂ) δ ×ˢ Metric.ball (0 : Fin d → ℂ) r := by
  refine ⟨?_, htz.2⟩
  rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hτ.1]
  exact (mul_le_of_le_one_left (norm_nonneg t) hτ.2).trans_lt
    (by simpa [dist_zero_right] using htz.1)

private lemma polydisc_norm_le {d : ℕ} {δ r R : ℝ} (hδR : δ ≤ R) (hrR : r ≤ R)
    {t : ℂ} {z : Fin d → ℂ}
    (htz : (t, z) ∈ Metric.ball (0 : ℂ) δ ×ˢ Metric.ball (0 : Fin d → ℂ) r) :
    ‖t‖ ≤ R ∧ ‖z‖ ≤ R :=
  ⟨((mem_ball_zero_iff.mp htz.1).trans_le hδR).le,
    ((mem_ball_zero_iff.mp htz.2).trans_le hrR).le⟩

/-- Bounds `‖F‖` and the vertical Lipschitz constant of `F` on a compact closed polydisc. -/
private lemma exists_bound_and_lip_closedBall
    {d m : ℕ}
    {F : (Fin d → ℂ) × ℂ × (Fin m → ℂ) → (Fin m → ℂ)}
    {R r_f : ℝ} (hR_rf : R < r_f)
    (hF_an : ∀ z ∈ Metric.ball 0 r_f, ∀ t ∈ Metric.ball 0 r_f, ∀ w ∈ Metric.ball 0 r_f,
      AnalyticAt ℂ F (z, t, w)) :
    ∃ M > 0, ∃ L > 0,
      (∀ {z : Fin d → ℂ} {t : ℂ} {w : Fin m → ℂ},
        ‖z‖ ≤ R → ‖t‖ ≤ R → ‖w‖ ≤ R → ‖F (z, t, w)‖ ≤ M) ∧
      (∀ {z : Fin d → ℂ} {t : ℂ} {w₁ w₂ : Fin m → ℂ},
        ‖z‖ ≤ R → ‖t‖ ≤ R → ‖w₁‖ ≤ R → ‖w₂‖ ≤ R →
        ‖F (z, t, w₁) - F (z, t, w₂)‖ ≤ L * ‖w₁ - w₂‖) := by
  have hK_sub : ∀ q ∈ Metric.closedBall (0 : (Fin d → ℂ) × ℂ × (Fin m → ℂ)) R,
      q.1 ∈ Metric.ball 0 r_f ∧ q.2.1 ∈ Metric.ball 0 r_f ∧ q.2.2 ∈ Metric.ball 0 r_f := by
    rintro ⟨z, t, w⟩ hq
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Prod.norm_def] at hq
    have hz : ‖z‖ ≤ R := (le_max_left _ _).trans hq
    have htw : max ‖t‖ ‖w‖ ≤ R := (le_max_right _ _).trans hq
    exact ⟨mem_ball_zero_iff.mpr (hz.trans_lt hR_rf),
      mem_ball_zero_iff.mpr (((le_max_left _ _).trans htw).trans_lt hR_rf),
      mem_ball_zero_iff.mpr (((le_max_right _ _).trans htw).trans_lt hR_rf)⟩
  have hF_an_K : ∀ q ∈ Metric.closedBall (0 : (Fin d → ℂ) × ℂ × (Fin m → ℂ)) R,
      AnalyticAt ℂ F q := by
    rintro ⟨z, t, w⟩ hq
    obtain ⟨hz, ht, hw⟩ := hK_sub (z, t, w) hq
    exact hF_an z hz t ht w hw
  have hK_compact : IsCompact (Metric.closedBall (0 : (Fin d → ℂ) × ℂ × (Fin m → ℂ)) R) :=
    isCompact_closedBall 0 R
  obtain ⟨M₀, hM₀⟩ := hK_compact.exists_bound_of_continuousOn
    fun q hq ↦ (hF_an_K q hq).continuousAt.continuousWithinAt
  obtain ⟨L₀, hL₀⟩ := hK_compact.exists_bound_of_continuousOn
    fun q hq ↦ (hF_an_K q hq).fderiv.continuousAt.continuousWithinAt
  let M : ℝ := max 1 M₀
  let L : ℝ := max 1 L₀
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hmem_K : ∀ {z : Fin d → ℂ} {t : ℂ} {w : Fin m → ℂ},
      ‖z‖ ≤ R → ‖t‖ ≤ R → ‖w‖ ≤ R →
      (z, t, w) ∈ Metric.closedBall (0 : (Fin d → ℂ) × ℂ × (Fin m → ℂ)) R :=
    mem_closedBall_triple
  refine ⟨M, hM, L, hL,
    fun hz ht hw ↦ (hM₀ _ (hmem_K hz ht hw)).trans (le_max_right _ _), ?_⟩
  intro z t w₁ w₂ hz ht hw₁ hw₂
  let ins : (Fin m → ℂ) →L[ℂ] (Fin d → ℂ) × ℂ × (Fin m → ℂ) :=
    (0 : (Fin m → ℂ) →L[ℂ] (Fin d → ℂ)).prod
      ((0 : (Fin m → ℂ) →L[ℂ] ℂ).prod (ContinuousLinearMap.id ℂ (Fin m → ℂ)))
  have hins : ‖ins‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp [ins, Prod.norm_def]
  refine Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun w : Fin m → ℂ ↦ F (z, t, w))
    (f' := fun w ↦ (fderiv ℂ F (z, t, w)).comp ins) (fun w hw ↦ ?_) (fun w hw ↦ ?_)
    (convex_closedBall (0 : Fin m → ℂ) R)
    (mem_closedBall_zero_iff.mpr hw₂) (mem_closedBall_zero_iff.mpr hw₁)
  · have hq := hmem_K hz ht (mem_closedBall_zero_iff.mp hw)
    have hFd := (hF_an_K _ hq).differentiableAt.hasFDerivAt
    have hins_d : HasFDerivAt (fun w' : Fin m → ℂ ↦ (z, t, w')) ins w :=
      (hasFDerivAt_const z w).prodMk ((hasFDerivAt_const t w).prodMk (hasFDerivAt_id w))
    exact HasFDerivAt.hasFDerivWithinAt
      (HasFDerivAt.comp (f := fun w' : Fin m → ℂ ↦ (z, t, w')) w hFd hins_d)
  · have hq := hmem_K hz ht (mem_closedBall_zero_iff.mp hw)
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
      (mul_le_of_le_one_right (norm_nonneg _) hins).trans
        ((hL₀ _ hq).trans (le_max_right _ _))

/-- Picard iteration sequence for the complexified parametric ODE. -/
private noncomputable def picardSeq
    {d m : ℕ}
    (F : (Fin d → ℂ) × ℂ × (Fin m → ℂ) → (Fin m → ℂ))
    (G : (Fin d → ℂ) → (Fin m → ℂ)) :
    ℕ → ℂ × (Fin d → ℂ) → (Fin m → ℂ)
  | 0 => fun q ↦ G q.2
  | k + 1 => fun q ↦
      G q.2 + ∫ τ in (0 : ℝ)..1, q.1 • F (q.2, (τ : ℂ) * q.1, picardSeq F G k ((τ : ℂ) * q.1, q.2))

/-- Analyticity, uniform polydisc bound, conjugation symmetry, and geometric contraction of
`picardSeq F G`. -/
private lemma picardSeq_an_and_step
    {d m : ℕ}
    {F : (Fin d → ℂ) × ℂ × (Fin m → ℂ) → (Fin m → ℂ)}
    {G : (Fin d → ℂ) → (Fin m → ℂ)}
    {r_g r_f R δ r M L : ℝ}
    (hR : 0 < R) (hR_rg : R < r_g) (hR_rf : R < r_f)
    (hδ : 0 < δ) (hδR : δ ≤ R) (hrR : r ≤ R)
    (hL : 0 < L) (hδM : δ * M ≤ R / 2) (hδL : δ * L ≤ 1 / 2)
    (hG_an : AnalyticOnNhd ℂ G (Metric.ball 0 r_g))
    (hG_bound : ∀ z ∈ Metric.ball (0 : Fin d → ℂ) r, ‖G z‖ ≤ R / 2)
    (hG_star : ∀ z, G (star z) = star (G z))
    (hF_an : ∀ z ∈ Metric.ball 0 r_f, ∀ t ∈ Metric.ball 0 r_f, ∀ w ∈ Metric.ball 0 r_f,
      AnalyticAt ℂ F (z, t, w))
    (hF_bound : ∀ {z : Fin d → ℂ} {t : ℂ} {w : Fin m → ℂ},
      ‖z‖ ≤ R → ‖t‖ ≤ R → ‖w‖ ≤ R → ‖F (z, t, w)‖ ≤ M)
    (hF_lip : ∀ {z : Fin d → ℂ} {t : ℂ} {w₁ w₂ : Fin m → ℂ},
      ‖z‖ ≤ R → ‖t‖ ≤ R → ‖w₁‖ ≤ R → ‖w₂‖ ≤ R →
      ‖F (z, t, w₁) - F (z, t, w₂)‖ ≤ L * ‖w₁ - w₂‖)
    (hF_star : ∀ q, F (star q) = star (F q)) :
    let U_ℂ := Metric.ball (0 : ℂ) δ ×ˢ Metric.ball (0 : Fin d → ℂ) r
    (∀ k, AnalyticOnNhd ℂ (picardSeq F G k) U_ℂ) ∧
    (∀ k, ∀ q ∈ U_ℂ, ‖picardSeq F G k q‖ ≤ R) ∧
    (∀ k, ∀ q ∈ U_ℂ, picardSeq F G k (star q) = star (picardSeq F G k q)) ∧
    (∀ k, ∀ q ∈ U_ℂ, dist (picardSeq F G k q) (picardSeq F G (k + 1) q) ≤ R * (1 / 2) ^ k) := by
  intro U_ℂ
  have hscale_mem : ∀ {t : ℂ} {z : Fin d → ℂ} {τ : ℝ},
      (t, z) ∈ U_ℂ → τ ∈ Set.Icc (0 : ℝ) 1 → ((τ : ℂ) * t, z) ∈ U_ℂ :=
    scale_mem_polydisc
  have hU_sub_R : ∀ {t : ℂ} {z : Fin d → ℂ}, (t, z) ∈ U_ℂ → ‖t‖ ≤ R ∧ ‖z‖ ≤ R :=
    polydisc_norm_le hδR hrR
  have hmem_K : ∀ {z : Fin d → ℂ} {t : ℂ} {w : Fin m → ℂ},
      ‖z‖ ≤ R → ‖t‖ ≤ R → ‖w‖ ≤ R →
      (z, t, w) ∈ Metric.closedBall (0 : (Fin d → ℂ) × ℂ × (Fin m → ℂ)) R :=
    mem_closedBall_triple
  have hF_cont_K : ContinuousOn F (Metric.closedBall (0 : (Fin d → ℂ) × ℂ × (Fin m → ℂ)) R) :=
    continuousOn_F_closedBall hR_rf hF_an
  let φ : ℝ → ℂ := fun τ ↦ ((max (0 : ℝ) (min 1 τ) : ℝ) : ℂ)
  let K_I : Set ℂ := Complex.ofReal '' Set.Icc (0 : ℝ) 1
  have hK_I : IsCompact K_I := isCompact_Icc.image Complex.continuous_ofReal
  have hφ_cont : Continuous φ :=
    Complex.continuous_ofReal.comp (continuous_const.max (continuous_const.min continuous_id))
  have hφ_mem : ∀ τ : ℝ, φ τ ∈ K_I :=
    fun τ ↦ ⟨max 0 (min 1 τ), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, rfl⟩
  have hg_int : Integrable (fun _ : ℝ ↦ (1 : ℂ)) (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    (continuousOn_const.integrableOn_Icc (a := 0) (b := 1)).mono_set Set.Ioc_subset_Icc_self
  have hY_an_bound : ∀ k, AnalyticOnNhd ℂ (picardSeq F G k) U_ℂ ∧
      ∀ q ∈ U_ℂ, ‖picardSeq F G k q‖ ≤ R := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun q hq ↦ ?_, fun q hq ↦ (hG_bound q.2 hq.2).trans (half_le_self hR.le)⟩
      have hz : q.2 ∈ Metric.ball 0 r_g :=
        Metric.ball_subset_ball (hrR.trans hR_rg.le) hq.2
      exact (hG_an q.2 hz).comp_of_eq analyticAt_snd rfl
    | succ k ih =>
      obtain ⟨hYk_an, hYk_bound⟩ := ih
      have hsucc_an : AnalyticOnNhd ℂ (picardSeq F G (k + 1)) U_ℂ := by
        intro q₀ hq₀
        let integ : (ℂ × (Fin d → ℂ)) × ℂ → (Fin m → ℂ) :=
          fun p ↦ p.1.1 • F (p.1.2, p.2 * p.1.1, picardSeq F G k (p.2 * p.1.1, p.1.2))
        have hinteg_an : ∀ s ∈ K_I, AnalyticAt ℂ integ (q₀, s) := by
          rintro s ⟨τ, hτ, rfl⟩
          have hsc : ((τ : ℂ) * q₀.1, q₀.2) ∈ U_ℂ := hscale_mem hq₀ hτ
          have hY_at : AnalyticAt ℂ (picardSeq F G k) ((τ : ℂ) * q₀.1, q₀.2) := hYk_an _ hsc
          have hY_ball : picardSeq F G k ((τ : ℂ) * q₀.1, q₀.2) ∈ Metric.ball 0 r_f :=
            mem_ball_zero_iff.mpr ((hYk_bound _ hsc).trans_lt hR_rf)
          have hq_R := hU_sub_R hq₀
          have hsc_R := hU_sub_R hsc
          have hF_at : AnalyticAt ℂ F
              (q₀.2, (τ : ℂ) * q₀.1, picardSeq F G k ((τ : ℂ) * q₀.1, q₀.2)) :=
            hF_an q₀.2 (mem_ball_zero_iff.mpr (hq_R.2.trans_lt hR_rf))
              ((τ : ℂ) * q₀.1) (mem_ball_zero_iff.mpr (hsc_R.1.trans_lt hR_rf))
              (picardSeq F G k ((τ : ℂ) * q₀.1, q₀.2)) hY_ball
          have hmul : AnalyticAt ℂ (fun p : (ℂ × (Fin d → ℂ)) × ℂ ↦ p.2 * p.1.1) (q₀, (τ : ℂ)) :=
            analyticAt_snd.mul (analyticAt_fst.comp analyticAt_fst)
          have hargY : AnalyticAt ℂ
              (fun p : (ℂ × (Fin d → ℂ)) × ℂ ↦ picardSeq F G k (p.2 * p.1.1, p.1.2))
              (q₀, (τ : ℂ)) :=
            hY_at.comp_of_eq (hmul.prod (analyticAt_snd.comp analyticAt_fst)) rfl
          have hargF : AnalyticAt ℂ
              (fun p : (ℂ × (Fin d → ℂ)) × ℂ ↦
                (p.1.2, p.2 * p.1.1, picardSeq F G k (p.2 * p.1.1, p.1.2))) (q₀, (τ : ℂ)) :=
            (analyticAt_snd.comp analyticAt_fst).prod (hmul.prod hargY)
          exact (analyticAt_fst.comp analyticAt_fst).smul (hF_at.comp_of_eq hargF rfl)
        have hInt_an := TauCeti.analyticAt_integral_smul (μ := volume.restrict (Set.Ioc 0 1))
          hK_I hφ_cont hφ_mem hinteg_an hg_int
        have hInt_eq : ∀ q : ℂ × (Fin d → ℂ),
            (∫ τ in (0 : ℝ)..1,
              q.1 • F (q.2, (τ : ℂ) * q.1, picardSeq F G k ((τ : ℂ) * q.1, q.2))) =
            ∫ τ in Set.Ioc (0 : ℝ) 1, (1 : ℂ) • integ (q, φ τ) := by
          intro q
          rw [intervalIntegral.integral_of_le zero_le_one]
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_
          have hφτ : φ τ = (τ : ℂ) := by
            dsimp only [φ]
            rw [min_eq_right hτ.2, max_eq_right hτ.1.le]
          simp [integ, hφτ]
        have hG_at : AnalyticAt ℂ (fun q : ℂ × (Fin d → ℂ) ↦ G q.2) q₀ :=
          AnalyticAt.comp_of_eq
            (hG_an q₀.2 (Metric.ball_subset_ball (hrR.trans hR_rg.le) hq₀.2))
            (analyticAt_snd (𝕜 := ℂ) (p := q₀)) rfl
        change AnalyticAt ℂ (fun q : ℂ × (Fin d → ℂ) ↦
          G q.2 + ∫ τ in (0 : ℝ)..1,
            q.1 • F (q.2, (τ : ℂ) * q.1, picardSeq F G k ((τ : ℂ) * q.1, q.2))) q₀
        simp_rw [hInt_eq]
        exact hG_at.add hInt_an
      refine ⟨hsucc_an, fun q hq ↦ ?_⟩
      have hq_R := hU_sub_R hq
      have hnorm_int : ‖∫ τ in (0 : ℝ)..1,
          q.1 • F (q.2, (τ : ℂ) * q.1, picardSeq F G k ((τ : ℂ) * q.1, q.2))‖ ≤ R / 2 := by
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := R / 2) fun τ hτ ↦ ?_).trans
          (by norm_num)
        rw [Set.uIoc_of_le zero_le_one] at hτ
        have hsc := hscale_mem hq (Set.Ioc_subset_Icc_self hτ)
        have hsc_R := hU_sub_R hsc
        rw [norm_smul]
        calc ‖q.1‖ * ‖F (q.2, (τ : ℂ) * q.1, picardSeq F G k ((τ : ℂ) * q.1, q.2))‖
            ≤ δ * M := mul_le_mul (mem_ball_zero_iff.mp hq.1).le
              (hF_bound hq_R.2 hsc_R.1 (hYk_bound _ hsc)) (norm_nonneg _) hδ.le
          _ ≤ R / 2 := hδM
      calc ‖picardSeq F G (k + 1) q‖ ≤ ‖G q.2‖ +
            ‖∫ τ in (0 : ℝ)..1,
              q.1 • F (q.2, (τ : ℂ) * q.1, picardSeq F G k ((τ : ℂ) * q.1, q.2))‖ :=
          norm_add_le _ _
        _ ≤ R / 2 + R / 2 := add_le_add (hG_bound q.2 hq.2) hnorm_int
        _ = R := add_halves R
  have hY_an : ∀ k, AnalyticOnNhd ℂ (picardSeq F G k) U_ℂ := fun k ↦ (hY_an_bound k).1
  have hY_bound : ∀ k, ∀ q ∈ U_ℂ, ‖picardSeq F G k q‖ ≤ R := fun k ↦ (hY_an_bound k).2
  have hY_star : ∀ k, ∀ q ∈ U_ℂ, picardSeq F G k (star q) = star (picardSeq F G k q) := by
    intro k
    induction k with
    | zero =>
      intro q _
      exact hG_star q.2
    | succ k ih =>
      rintro ⟨t, z⟩ htz
      have hcomm := (conjPiLIE m).intervalIntegral_comp_comm (μ := volume)
        (f := fun τ : ℝ ↦ t • F (z, (τ : ℂ) * t, picardSeq F G k ((τ : ℂ) * t, z)))
        (a := 0) (b := 1)
      simp only [picardSeq, Prod.fst_star, Prod.snd_star, star_add]
      rw [hG_star z]
      change star (G z) + ∫ τ in (0 : ℝ)..1,
          (star t) • F (star z, (τ : ℂ) * star t, picardSeq F G k ((τ : ℂ) * star t, star z)) =
        star (G z) + (conjPiLIE m) (∫ τ in (0 : ℝ)..1,
          t • F (z, (τ : ℂ) * t, picardSeq F G k ((τ : ℂ) * t, z)))
      rw [← hcomm]
      congr 1
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hτ
      have hsc : ((τ : ℂ) * t, z) ∈ U_ℂ := hscale_mem htz hτ
      have hsc_star : star ((τ : ℂ) * t, z) = ((τ : ℂ) * star t, star z) := by
        ext <;> simp
      change (star t) • F (star z, (τ : ℂ) * star t,
          picardSeq F G k ((τ : ℂ) * star t, star z)) =
        star (t • F (z, (τ : ℂ) * t, picardSeq F G k ((τ : ℂ) * t, z)))
      rw [← hsc_star, ih _ hsc]
      have htriple : (star z, (τ : ℂ) * star t, star (picardSeq F G k ((τ : ℂ) * t, z))) =
          star (z, (τ : ℂ) * t, picardSeq F G k ((τ : ℂ) * t, z)) := by
        ext <;> simp
      rw [htriple, hF_star, star_smul]
  have hY_cont : ∀ k, ContinuousOn (picardSeq F G k) U_ℂ := fun k ↦ (hY_an k).continuousOn
  have hstep : ∀ k, ∀ q ∈ U_ℂ,
      dist (picardSeq F G k q) (picardSeq F G (k + 1) q) ≤ R * (1 / 2) ^ k := by
    intro k
    induction k with
    | zero =>
      rintro ⟨t, z⟩ htz
      rw [dist_comm, dist_eq_norm]
      change ‖(G z + ∫ τ in (0 : ℝ)..1, t • F (z, (τ : ℂ) * t, G z)) - G z‖ ≤ R * (1 / 2) ^ 0
      rw [add_sub_cancel_left, pow_zero, mul_one]
      have htz_R := hU_sub_R htz
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := R / 2) fun τ hτ ↦ ?_).trans
        (by linarith)
      rw [Set.uIoc_of_le zero_le_one] at hτ
      have hsc := hscale_mem htz (Set.Ioc_subset_Icc_self hτ)
      have hsc_R := hU_sub_R hsc
      rw [norm_smul]
      calc ‖t‖ * ‖F (z, (τ : ℂ) * t, G z)‖
          ≤ δ * M := mul_le_mul (mem_ball_zero_iff.mp htz.1).le
            (hF_bound htz_R.2 hsc_R.1 ((hG_bound z htz.2).trans (half_le_self hR.le)))
            (norm_nonneg _) hδ.le
        _ ≤ R / 2 := hδM
    | succ k ih =>
      rintro ⟨t, z⟩ htz
      rw [dist_comm, dist_eq_norm]
      have htau_t : ContinuousOn (fun τ : ℝ ↦ (τ : ℂ) * t) (Set.Icc 0 1) :=
        Complex.continuous_ofReal.continuousOn.mul continuousOn_const
      have hmap : ContinuousOn (fun τ : ℝ ↦ ((τ : ℂ) * t, z)) (Set.Icc 0 1) :=
        htau_t.prodMk continuousOn_const
      have hint_k : ∀ j, IntervalIntegrable
          (fun τ : ℝ ↦ t • F (z, (τ : ℂ) * t, picardSeq F G j ((τ : ℂ) * t, z))) volume 0 1 := by
        intro j
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le zero_le_one]
        have hY_c : ContinuousOn (fun τ : ℝ ↦ picardSeq F G j ((τ : ℂ) * t, z)) (Set.Icc 0 1) :=
          (hY_cont j).comp hmap fun τ hτ ↦ hscale_mem htz hτ
        have hF_c : ContinuousOn
            (fun τ : ℝ ↦ F (z, (τ : ℂ) * t, picardSeq F G j ((τ : ℂ) * t, z))) (Set.Icc 0 1) := by
          refine hF_cont_K.comp (continuousOn_const.prodMk (htau_t.prodMk hY_c)) fun τ hτ ↦ ?_
          have hsc := hscale_mem htz hτ
          exact hmem_K (hU_sub_R htz).2 (hU_sub_R hsc).1 (hY_bound j _ hsc)
        exact hF_c.const_smul t
      change ‖(G z + ∫ τ in (0 : ℝ)..1,
          t • F (z, (τ : ℂ) * t, picardSeq F G (k + 1) ((τ : ℂ) * t, z))) -
        (G z + ∫ τ in (0 : ℝ)..1,
          t • F (z, (τ : ℂ) * t, picardSeq F G k ((τ : ℂ) * t, z)))‖ ≤
        R * (1 / 2) ^ (k + 1)
      rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub (hint_k (k + 1)) (hint_k k)]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := R * (1 / 2) ^ (k + 1)) fun τ hτ ↦ ?_).trans (by norm_num)
      rw [Set.uIoc_of_le zero_le_one] at hτ
      have hsc := hscale_mem htz (Set.Ioc_subset_Icc_self hτ)
      have htz_R := hU_sub_R htz
      have hsc_R := hU_sub_R hsc
      rw [← smul_sub, norm_smul]
      have hlip_val := hF_lip htz_R.2 hsc_R.1 (hY_bound (k + 1) _ hsc) (hY_bound k _ hsc)
      have hih_val : ‖picardSeq F G (k + 1) ((τ : ℂ) * t, z) -
          picardSeq F G k ((τ : ℂ) * t, z)‖ ≤ R * (1 / 2) ^ k := by
        simpa [dist_eq_norm, norm_sub_rev] using ih _ hsc
      calc ‖t‖ * ‖F (z, (τ : ℂ) * t, picardSeq F G (k + 1) ((τ : ℂ) * t, z)) -
              F (z, (τ : ℂ) * t, picardSeq F G k ((τ : ℂ) * t, z))‖
          ≤ δ * (L * (R * (1 / 2) ^ k)) :=
            mul_le_mul (mem_ball_zero_iff.mp htz.1).le
              (hlip_val.trans (mul_le_mul_of_nonneg_left hih_val hL.le))
              (norm_nonneg _) hδ.le
        _ = (δ * L) * (R * (1 / 2) ^ k) := by ring
        _ ≤ (1 / 2) * (R * (1 / 2) ^ k) :=
            mul_le_mul_of_nonneg_right hδL (by positivity)
        _ = R * (1 / 2) ^ (k + 1) := by ring
  exact ⟨hY_an, hY_bound, hY_star, hstep⟩

/-- Differentiating the Picard integral equation with respect to `t` via Cauchy-polydisc
parametric differentiation and the fundamental theorem of calculus. -/
private lemma hasDerivAt_of_picard_integral
    {d m : ℕ}
    {F : (Fin d → ℂ) × ℂ × (Fin m → ℂ) → (Fin m → ℂ)}
    {G : (Fin d → ℂ) → (Fin m → ℂ)}
    {Y_lim : ℂ × (Fin d → ℂ) → (Fin m → ℂ)}
    {r_f R δ r : ℝ} (hδR : δ ≤ R) (hrR : r ≤ R) (hR_rf : R < r_f)
    (hF_an : ∀ z ∈ Metric.ball 0 r_f, ∀ t ∈ Metric.ball 0 r_f, ∀ w ∈ Metric.ball 0 r_f,
      AnalyticAt ℂ F (z, t, w))
    (hY_lim_an : AnalyticOnNhd ℂ Y_lim (Metric.ball 0 δ ×ˢ Metric.ball 0 r))
    (hY_lim_bound : ∀ q ∈ Metric.ball 0 δ ×ˢ Metric.ball 0 r, ‖Y_lim q‖ ≤ R)
    (hY_lim_int : ∀ t ∈ Metric.ball (0 : ℂ) δ, ∀ z ∈ Metric.ball (0 : Fin d → ℂ) r,
      Y_lim (t, z) = G z + ∫ τ in (0 : ℝ)..1, t • F (z, (τ : ℂ) * t, Y_lim ((τ : ℂ) * t, z)))
    {t : ℂ} (ht : t ∈ Metric.ball 0 δ) {z : Fin d → ℂ} (hz : z ∈ Metric.ball 0 r) :
    HasDerivAt (fun t' : ℂ ↦ Y_lim (t', z)) (F (z, t, Y_lim (t, z))) t := by
  let U_ℂ : Set (ℂ × (Fin d → ℂ)) := Metric.ball 0 δ ×ˢ Metric.ball 0 r
  have hscale_mem : ∀ {t' : ℂ} {z' : Fin d → ℂ} {τ : ℝ},
      (t', z') ∈ U_ℂ → τ ∈ Set.Icc (0 : ℝ) 1 → ((τ : ℂ) * t', z') ∈ U_ℂ := by
    intro t' z' τ htz' hτ
    refine ⟨?_, htz'.2⟩
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hτ.1]
    exact (mul_le_of_le_one_left (norm_nonneg t') hτ.2).trans_lt
      (by simpa [dist_zero_right] using htz'.1)
  have hU_sub_R : ∀ {t' : ℂ} {z' : Fin d → ℂ}, (t', z') ∈ U_ℂ → ‖t'‖ ≤ R ∧ ‖z'‖ ≤ R := by
    intro t' z' htz'
    exact ⟨((mem_ball_zero_iff.mp htz'.1).trans_le hδR).le,
      ((mem_ball_zero_iff.mp htz'.2).trans_le hrR).le⟩
  let φ : ℝ → ℂ := fun τ ↦ ((max (0 : ℝ) (min 1 τ) : ℝ) : ℂ)
  let K_I : Set ℂ := Complex.ofReal '' Set.Icc (0 : ℝ) 1
  have hK_I : IsCompact K_I := isCompact_Icc.image Complex.continuous_ofReal
  have hφ_cont : Continuous φ :=
    Complex.continuous_ofReal.comp (continuous_const.max (continuous_const.min continuous_id))
  have hφ_mem : ∀ τ : ℝ, φ τ ∈ K_I :=
    fun τ ↦ ⟨max 0 (min 1 τ), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, rfl⟩
  have hg_int : Integrable (fun _ : ℝ ↦ (1 : ℂ)) (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    (continuousOn_const.integrableOn_Icc (a := 0) (b := 1)).mono_set Set.Ioc_subset_Icc_self
  let H : ℂ → (Fin m → ℂ) := fun u ↦ F (z, u, Y_lim (u, z))
  have hH_an : AnalyticOnNhd ℂ H (Metric.ball 0 δ) := by
    intro u hu
    have huz : (u, z) ∈ U_ℂ := ⟨hu, hz⟩
    have huz_R := hU_sub_R huz
    have hF_at := hF_an z (mem_ball_zero_iff.mpr (huz_R.2.trans_lt hR_rf))
      u (mem_ball_zero_iff.mpr (huz_R.1.trans_lt hR_rf))
      (Y_lim (u, z)) (mem_ball_zero_iff.mpr ((hY_lim_bound _ huz).trans_lt hR_rf))
    have harg_Y : AnalyticAt ℂ (fun u' : ℂ ↦ (u', z)) u :=
      analyticAt_id.prod analyticAt_const
    have hY_u : AnalyticAt ℂ (fun u' : ℂ ↦ Y_lim (u', z)) u :=
      (hY_lim_an (u, z) huz).comp_of_eq harg_Y rfl
    have harg_F : AnalyticAt ℂ (fun u' : ℂ ↦ (z, u', Y_lim (u', z))) u :=
      analyticAt_const.prod (analyticAt_id.prod hY_u)
    exact hF_at.comp_of_eq harg_F rfl
  let integ_t : ℂ × ℂ → (Fin m → ℂ) := fun p ↦ p.1 • H (p.2 * p.1)
  have hinteg_t_an : ∀ s ∈ K_I, AnalyticAt ℂ integ_t (t, s) := by
    rintro s ⟨τ, hτ, rfl⟩
    have hsc : ((τ : ℂ) * t, z) ∈ U_ℂ := hscale_mem ⟨ht, hz⟩ hτ
    have hmul_at : AnalyticAt ℂ (fun p : ℂ × ℂ ↦ p.2 * p.1) (t, (τ : ℂ)) :=
      analyticAt_snd.mul analyticAt_fst
    exact analyticAt_fst.smul ((hH_an _ hsc.1).comp_of_eq hmul_at rfl)
  have hFD := TauCeti.hasFDerivAt_integral_smul_of_analyticAt
    (μ := volume.restrict (Set.Ioc 0 1)) hK_I hφ_cont hφ_mem hinteg_t_an hg_int
  have hDer := hFD.hasDerivAt
  have hLHS_eq : (fun t' : ℂ ↦ ∫ τ in Set.Ioc (0 : ℝ) 1, (1 : ℂ) • integ_t (t', φ τ)) =
      fun t' : ℂ ↦ ∫ τ in (0 : ℝ)..1, t' • F (z, (τ : ℂ) * t', Y_lim ((τ : ℂ) * t', z)) := by
    funext t'
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_
    have hφτ : φ τ = (τ : ℂ) := by
      dsimp only [φ]
      rw [min_eq_right hτ.2, max_eq_right hτ.1.le]
    simp [integ_t, H, hφτ]
  have hint_der : Integrable
      (fun τ : ℝ ↦ (1 : ℂ) • (fderiv ℂ integ_t (t, φ τ)).comp (ContinuousLinearMap.inl ℂ ℂ ℂ))
      (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    refine ContinuousOn.integrableOn_Icc (a := 0) (b := 1) ?_ |>.mono_set Set.Ioc_subset_Icc_self
    have hφ_Icc : ∀ τ ∈ Set.Icc (0 : ℝ) 1, φ τ = (τ : ℂ) := by
      intro τ hτ
      dsimp only [φ]
      rw [min_eq_right hτ.2, max_eq_right hτ.1]
    have hmap_an : ∀ τ ∈ Set.Icc (0 : ℝ) 1, AnalyticAt ℂ integ_t (t, (τ : ℂ)) :=
      fun τ hτ ↦ hinteg_t_an (τ : ℂ) ⟨τ, hτ, rfl⟩
    have hcont : ContinuousOn
        (fun τ : ℝ ↦ (fderiv ℂ integ_t (t, (τ : ℂ))).comp (ContinuousLinearMap.inl ℂ ℂ ℂ))
        (Set.Icc 0 1) := by
      intro τ hτ
      have hfder : ContinuousAt (fderiv ℂ integ_t) (t, (τ : ℂ)) :=
        (hmap_an τ hτ).fderiv.continuousAt
      have hcomp : ContinuousAt (fun p : ℂ × ℂ ↦ (fderiv ℂ integ_t p).comp
          (ContinuousLinearMap.inl ℂ ℂ ℂ)) (t, (τ : ℂ)) :=
        hfder.clm_comp continuousAt_const
      have hpair : ContinuousAt (fun s : ℝ ↦ (t, (s : ℂ))) τ :=
        (continuous_const.prodMk Complex.continuous_ofReal).continuousAt
      exact (hcomp.comp_of_eq hpair rfl).continuousWithinAt
    refine (hcont.const_smul (1 : ℂ)).congr fun τ hτ ↦ ?_
    simp [hφ_Icc τ hτ]
  have hRHS_eq : (∫ τ in Set.Ioc (0 : ℝ) 1,
      (1 : ℂ) • (fderiv ℂ integ_t (t, φ τ)).comp (ContinuousLinearMap.inl ℂ ℂ ℂ)) 1 =
      F (z, t, Y_lim (t, z)) := by
    have happ := (ContinuousLinearMap.apply ℂ (Fin m → ℂ) (1 : ℂ)).integral_comp_comm hint_der
    change (ContinuousLinearMap.apply ℂ (Fin m → ℂ) (1 : ℂ)) _ = _
    rw [← happ, ← intervalIntegral.integral_of_le zero_le_one]
    have hpoint : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
        (ContinuousLinearMap.apply ℂ (Fin m → ℂ) (1 : ℂ))
          ((1 : ℂ) • (fderiv ℂ integ_t (t, φ τ)).comp (ContinuousLinearMap.inl ℂ ℂ ℂ)) =
        H ((τ : ℂ) * t) + ((τ : ℂ) * t) • deriv H ((τ : ℂ) * t) := by
      intro τ hτ
      have hφτ : φ τ = (τ : ℂ) := by
        dsimp only [φ]
        rw [min_eq_right hτ.2, max_eq_right hτ.1]
      rw [hφτ]
      have hprod_fd : HasFDerivAt (fun t' : ℂ ↦ (t', (τ : ℂ)))
          (ContinuousLinearMap.inl ℂ ℂ ℂ) t :=
        hasFDerivAt_prodMk_left t (τ : ℂ)
      have h1_fd : HasFDerivAt (fun t' : ℂ ↦ integ_t (t', (τ : ℂ)))
          ((fderiv ℂ integ_t (t, (τ : ℂ))).comp (ContinuousLinearMap.inl ℂ ℂ ℂ)) t :=
        HasFDerivAt.comp (f := fun t' : ℂ ↦ (t', (τ : ℂ))) t
          (hinteg_t_an (τ : ℂ) ⟨τ, hτ, rfl⟩).differentiableAt.hasFDerivAt hprod_fd
      have h1 := h1_fd.hasDerivAt
      have hsc : ((τ : ℂ) * t, z) ∈ U_ℂ := hscale_mem ⟨ht, hz⟩ hτ
      have hH_d : HasDerivAt H (deriv H ((τ : ℂ) * t)) ((τ : ℂ) * t) :=
        (hH_an _ hsc.1).differentiableAt.hasDerivAt
      have hmul_d : HasDerivAt (fun t' : ℂ ↦ (τ : ℂ) * t') (τ : ℂ) t := by
        simpa using (hasDerivAt_id t).const_mul (τ : ℂ)
      have h2 : HasDerivAt (fun t' : ℂ ↦ t' • H ((τ : ℂ) * t'))
          (H ((τ : ℂ) * t) + ((τ : ℂ) * t) • deriv H ((τ : ℂ) * t)) t := by
        have hsm := (hasDerivAt_id t).smul (hH_d.scomp t hmul_d)
        have hder : id t • (τ : ℂ) • deriv H ((τ : ℂ) * t) +
            (1 : ℂ) • (H ∘ (fun t' ↦ (τ : ℂ) * t')) t =
            H ((τ : ℂ) * t) + ((τ : ℂ) * t) • deriv H ((τ : ℂ) * t) := by
          dsimp only [id_eq, Function.comp_apply]
          rw [one_smul, smul_smul, mul_comm t (τ : ℂ), add_comm]
        rwa [hder] at hsm
      simpa [integ_t] using h1.unique h2
    have hftc : ∫ τ in (0 : ℝ)..1,
        (H ((τ : ℂ) * t) + ((τ : ℂ) * t) • deriv H ((τ : ℂ) * t)) = H t := by
      have hcont_ftc : ContinuousOn
          (fun τ : ℝ ↦ H ((τ : ℂ) * t) + ((τ : ℂ) * t) • deriv H ((τ : ℂ) * t))
          (Set.Icc 0 1) := by
        have hmap : ContinuousOn (fun τ : ℝ ↦ (τ : ℂ) * t) (Set.Icc 0 1) :=
          (Complex.continuous_ofReal.mul continuous_const).continuousOn
        have hmem : ∀ τ ∈ Set.Icc (0 : ℝ) 1, (τ : ℂ) * t ∈ Metric.ball 0 δ :=
          fun τ hτ ↦ (hscale_mem ⟨ht, hz⟩ hτ).1
        have hderiv_cont : ContinuousOn (deriv H) (Metric.ball 0 δ) :=
          fun u hu ↦ (hH_an u hu).deriv.continuousAt.continuousWithinAt
        exact (hH_an.continuousOn.comp hmap hmem).add (hmap.smul (hderiv_cont.comp hmap hmem))
      have hder_ftc : ∀ τ ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun u : ℝ ↦ u • H ((u : ℂ) * t))
            (H ((τ : ℂ) * t) + ((τ : ℂ) * t) • deriv H ((τ : ℂ) * t)) τ := by
        intro τ hτ
        rw [Set.uIcc_of_le zero_le_one] at hτ
        have hsc : ((τ : ℂ) * t, z) ∈ U_ℂ := hscale_mem ⟨ht, hz⟩ hτ
        have hH_fd : HasFDerivAt H ((fderiv ℂ H ((τ : ℂ) * t)).restrictScalars ℝ) ((τ : ℂ) * t) :=
          (hH_an _ hsc.1).differentiableAt.hasFDerivAt.restrictScalars ℝ
        have hmul_r : HasDerivAt (fun u : ℝ ↦ (u : ℂ) * t) t τ := by
          simpa using Complex.ofRealCLM.hasDerivAt.mul_const t
        have hcomp_r : HasDerivAt (fun u : ℝ ↦ H ((u : ℂ) * t))
            (t • deriv H ((τ : ℂ) * t)) τ := by
          have h1 := hH_fd.comp_hasDerivAt τ hmul_r
          have hder_eq : ((fderiv ℂ H ((τ : ℂ) * t)).restrictScalars ℝ) t =
              t • deriv H ((τ : ℂ) * t) := by
            simp
          rwa [hder_eq] at h1
        have hsm := (hasDerivAt_id τ).smul hcomp_r
        have hder2 : id τ • (t • deriv H ((τ : ℂ) * t)) + (1 : ℝ) • H ((τ : ℂ) * t) =
            H ((τ : ℂ) * t) + ((τ : ℂ) * t) • deriv H ((τ : ℂ) * t) := by
          dsimp only [id_eq]
          rw [one_smul]
          change (τ : ℂ) • (t • deriv H ((τ : ℂ) * t)) + H ((τ : ℂ) * t) = _
          rw [smul_smul, add_comm]
        rwa [hder2] at hsm
      have hint_ftc : IntervalIntegrable
          (fun τ : ℝ ↦ H ((τ : ℂ) * t) + ((τ : ℂ) * t) • deriv H ((τ : ℂ) * t)) volume 0 1 := by
        refine ContinuousOn.intervalIntegrable ?_
        rwa [Set.uIcc_of_le zero_le_one]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder_ftc hint_ftc]
      simp
    change _ = H t
    rw [← hftc]
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hτ
    exact hpoint τ hτ
  rw [hLHS_eq, hRHS_eq] at hDer
  have htotal := (hasDerivAt_const t (G z)).add hDer
  rw [zero_add] at htotal
  refine htotal.congr_of_eventuallyEq ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds ht] with t' ht'
  change Y_lim (t', z) =
    G z + ∫ τ in (0 : ℝ)..1, t' • F (z, (τ : ℂ) * t', Y_lim ((τ : ℂ) * t', z))
  exact hY_lim_int t' ht' z hz

/-- Complex-analytic local existence for parametric ODEs via Picard iteration. -/
private theorem exists_analyticAt_picard_complex
    {d m : ℕ}
    {F : (Fin d → ℂ) × ℂ × (Fin m → ℂ) → (Fin m → ℂ)}
    {G : (Fin d → ℂ) → (Fin m → ℂ)}
    {r_g r_f : ℝ} (hr_g : 0 < r_g) (hr_f : 0 < r_f)
    (hG_an : AnalyticOnNhd ℂ G (Metric.ball 0 r_g))
    (hG0 : G 0 = 0)
    (hG_star : ∀ z, G (star z) = star (G z))
    (hF_an : ∀ z ∈ Metric.ball 0 r_f, ∀ t ∈ Metric.ball 0 r_f, ∀ w ∈ Metric.ball 0 r_f,
      AnalyticAt ℂ F (z, t, w))
    (hF_star : ∀ q, F (star q) = star (F q)) :
    ∃ δ > 0, ∃ r > 0, ∃ R > 0, ∃ Y_lim : ℂ × (Fin d → ℂ) → (Fin m → ℂ),
      δ ≤ R ∧ r ≤ R ∧ R < r_g ∧ R < r_f ∧
      AnalyticOnNhd ℂ Y_lim (Metric.ball 0 δ ×ˢ Metric.ball 0 r) ∧
      (∀ q ∈ Metric.ball 0 δ ×ˢ Metric.ball 0 r, ‖Y_lim q‖ ≤ R) ∧
      (∀ q ∈ Metric.ball 0 δ ×ˢ Metric.ball 0 r, Y_lim (star q) = star (Y_lim q)) ∧
      (∀ t ∈ Metric.ball (0 : ℂ) δ, ∀ z ∈ Metric.ball (0 : Fin d → ℂ) r,
        Y_lim (t, z) = G z + ∫ τ in (0 : ℝ)..1, t • F (z, (τ : ℂ) * t, Y_lim ((τ : ℂ) * t, z))) ∧
      (∀ t ∈ Metric.ball (0 : ℂ) δ, ∀ z ∈ Metric.ball (0 : Fin d → ℂ) r,
        HasDerivAt (fun t' : ℂ ↦ Y_lim (t', z)) (F (z, t, Y_lim (t, z))) t) := by
  let R : ℝ := min (r_g / 2) (r_f / 2)
  have hR : 0 < R := lt_min (half_pos hr_g) (half_pos hr_f)
  have hR_rg : R < r_g := (min_le_left _ _).trans_lt (half_lt_self hr_g)
  have hR_rf : R < r_f := (min_le_right _ _).trans_lt (half_lt_self hr_f)
  obtain ⟨M, hM, L, hL, hF_bound, hF_lip⟩ := exists_bound_and_lip_closedBall hR_rf hF_an
  obtain ⟨r₀, hr₀, hr₀_bound⟩ := Metric.continuousAt_iff.mp
    (hG_an 0 (Metric.mem_ball_self hr_g)).continuousAt (R / 2) (half_pos hR)
  let r : ℝ := min R r₀
  have hr : 0 < r := lt_min hR hr₀
  have hrR : r ≤ R := min_le_left _ _
  have hG_bound : ∀ z ∈ Metric.ball (0 : Fin d → ℂ) r, ‖G z‖ ≤ R / 2 := by
    intro z hz
    have hdist : dist z 0 < r₀ := (Metric.mem_ball.mp hz).trans_le (min_le_right _ _)
    have hGz := hr₀_bound hdist
    rw [hG0, dist_zero_right] at hGz
    exact hGz.le
  let δ : ℝ := min R (min (R / (2 * M)) (1 / (2 * L)))
  have hδ : 0 < δ := by positivity
  have hδR : δ ≤ R := min_le_left _ _
  have hδM : δ * M ≤ R / 2 := by
    have h1 : δ ≤ R / (2 * M) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : δ * (2 * M) ≤ R := (le_div_iff₀ (by positivity)).mp h1
    linarith
  have hδL : δ * L ≤ 1 / 2 := by
    have h1 : δ ≤ 1 / (2 * L) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : δ * (2 * L) ≤ 1 := (le_div_iff₀ (by positivity)).mp h1
    linarith
  let U_ℂ : Set (ℂ × (Fin d → ℂ)) := Metric.ball 0 δ ×ˢ Metric.ball 0 r
  have hU_open : IsOpen U_ℂ := Metric.isOpen_ball.prod Metric.isOpen_ball
  obtain ⟨hY_an, hY_bound, hY_star, hstep⟩ := picardSeq_an_and_step hR hR_rg hR_rf hδ hδR hrR
    hL hδM hδL hG_an hG_bound hG_star hF_an hF_bound hF_lip hF_star
  have hscale_mem : ∀ {t : ℂ} {z : Fin d → ℂ} {τ : ℝ},
      (t, z) ∈ U_ℂ → τ ∈ Set.Icc (0 : ℝ) 1 → ((τ : ℂ) * t, z) ∈ U_ℂ :=
    scale_mem_polydisc
  have hU_sub_R : ∀ {t : ℂ} {z : Fin d → ℂ}, (t, z) ∈ U_ℂ → ‖t‖ ≤ R ∧ ‖z‖ ≤ R :=
    polydisc_norm_le hδR hrR
  have hmem_K : ∀ {z : Fin d → ℂ} {t : ℂ} {w : Fin m → ℂ},
      ‖z‖ ≤ R → ‖t‖ ≤ R → ‖w‖ ≤ R →
      (z, t, w) ∈ Metric.closedBall (0 : (Fin d → ℂ) × ℂ × (Fin m → ℂ)) R :=
    mem_closedBall_triple
  have hF_cont_K : ContinuousOn F (Metric.closedBall (0 : (Fin d → ℂ) × ℂ × (Fin m → ℂ)) R) :=
    continuousOn_F_closedBall hR_rf hF_an
  have hU_star : ∀ {q : ℂ × (Fin d → ℂ)}, q ∈ U_ℂ → star q ∈ U_ℂ := by
    rintro ⟨t, z⟩ htz
    exact ⟨by simpa [Metric.mem_ball, dist_zero_right] using htz.1,
      by simpa [Metric.mem_ball, dist_zero_right, Pi.norm_def] using htz.2⟩
  let Y_lim : ℂ × (Fin d → ℂ) → (Fin m → ℂ) := fun q ↦ limUnder atTop (fun k ↦ picardSeq F G k q)
  have hY_tendsto : ∀ q ∈ U_ℂ, Tendsto (fun k ↦ picardSeq F G k q) atTop (𝓝 (Y_lim q)) := by
    intro q hq
    obtain ⟨y_lim, hy_lim⟩ := cauchySeq_tendsto_of_complete
      (cauchySeq_of_le_geometric (1 / 2) R (by norm_num) (fun k ↦ hstep k q hq))
    have heq : y_lim = Y_lim q := hy_lim.limUnder_eq.symm
    rwa [← heq]
  have hY_rate : ∀ k, ∀ q ∈ U_ℂ, dist (picardSeq F G k q) (Y_lim q) ≤ 2 * R * (1 / 2) ^ k := by
    intro k q hq
    have h := dist_le_of_le_geometric_of_tendsto (1 / 2) R (by norm_num)
      (fun n ↦ hstep n q hq) (hY_tendsto q hq) k
    have h1 : R * (1 / 2 : ℝ) ^ k / (1 - 1 / 2) = 2 * R * (1 / 2) ^ k := by ring
    rwa [h1] at h
  have hY_unif : TendstoUniformlyOn (picardSeq F G) Y_lim atTop U_ℂ := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have h1 : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have htend : Tendsto (fun k : ℕ ↦ 2 * R * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
      simpa using h1.const_mul (2 * R)
    filter_upwards [(tendsto_order.mp htend).2 ε hε] with k hk q hq
    rw [dist_comm]
    exact (hY_rate k q hq).trans_lt hk
  have hY_lim_an : AnalyticOnNhd ℂ Y_lim U_ℂ :=
    DifferentiableOn.analyticOnNhd_of_finiteDimensional
      (hY_unif.differentiableOn (Eventually.of_forall fun k ↦ (hY_an k).differentiableOn) hU_open)
      hU_open
  have hY_lim_bound : ∀ q ∈ U_ℂ, ‖Y_lim q‖ ≤ R := fun q hq ↦
    mem_closedBall_zero_iff.mp <|
      isClosed_closedBall.mem_of_tendsto (hY_tendsto q hq)
        (Eventually.of_forall fun k ↦ mem_closedBall_zero_iff.mpr (hY_bound k q hq))
  have hY_lim_star : ∀ q ∈ U_ℂ, Y_lim (star q) = star (Y_lim q) := fun q hq ↦
    tendsto_nhds_unique
      ((hY_tendsto (star q) (hU_star hq)).congr fun k ↦ hY_star k q hq)
      (continuous_star.tendsto (Y_lim q) |>.comp (hY_tendsto q hq))
  have hY_lim_int : ∀ t ∈ Metric.ball (0 : ℂ) δ, ∀ z ∈ Metric.ball (0 : Fin d → ℂ) r,
      Y_lim (t, z) = G z + ∫ τ in (0 : ℝ)..1, t • F (z, (τ : ℂ) * t, Y_lim ((τ : ℂ) * t, z)) := by
    intro t ht z hz
    have htz : (t, z) ∈ U_ℂ := ⟨ht, hz⟩
    have hlim_lhs : Tendsto (fun k ↦ picardSeq F G (k + 1) (t, z)) atTop (𝓝 (Y_lim (t, z))) :=
      (hY_tendsto (t, z) htz).comp (tendsto_add_atTop_nat 1)
    have htau_t : ContinuousOn (fun τ : ℝ ↦ (τ : ℂ) * t) (Set.Icc 0 1) :=
      Complex.continuous_ofReal.continuousOn.mul continuousOn_const
    have hmap_tz : ContinuousOn (fun τ : ℝ ↦ ((τ : ℂ) * t, z)) (Set.Icc 0 1) :=
      htau_t.prodMk continuousOn_const
    have hlim_rhs : Tendsto
        (fun k ↦ G z + ∫ τ in (0 : ℝ)..1,
          t • F (z, (τ : ℂ) * t, picardSeq F G k ((τ : ℂ) * t, z)))
        atTop (𝓝 (G z + ∫ τ in (0 : ℝ)..1, t • F (z, (τ : ℂ) * t, Y_lim ((τ : ℂ) * t, z)))) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hbound_k : ∀ k,
          ‖(G z + ∫ τ in (0 : ℝ)..1,
              t • F (z, (τ : ℂ) * t, picardSeq F G k ((τ : ℂ) * t, z))) -
            (G z + ∫ τ in (0 : ℝ)..1, t • F (z, (τ : ℂ) * t, Y_lim ((τ : ℂ) * t, z)))‖ ≤
            δ * L * (2 * R * (1 / 2) ^ k) := by
        intro k
        have hint_k : IntervalIntegrable
            (fun τ : ℝ ↦ t • F (z, (τ : ℂ) * t, picardSeq F G k ((τ : ℂ) * t, z)))
            volume 0 1 := by
          refine ContinuousOn.intervalIntegrable ?_
          rw [Set.uIcc_of_le zero_le_one]
          have hYc : ContinuousOn (fun τ : ℝ ↦ picardSeq F G k ((τ : ℂ) * t, z)) (Set.Icc 0 1) :=
            (hY_an k).continuousOn.comp hmap_tz fun τ hτ ↦ hscale_mem htz hτ
          have hFc : ContinuousOn
              (fun τ : ℝ ↦ F (z, (τ : ℂ) * t, picardSeq F G k ((τ : ℂ) * t, z)))
              (Set.Icc 0 1) := by
            refine hF_cont_K.comp (continuousOn_const.prodMk (htau_t.prodMk hYc)) fun τ hτ ↦ ?_
            have hsc := hscale_mem htz hτ
            exact hmem_K (hU_sub_R htz).2 (hU_sub_R hsc).1 (hY_bound k _ hsc)
          exact hFc.const_smul t
        have hint_lim : IntervalIntegrable
            (fun τ : ℝ ↦ t • F (z, (τ : ℂ) * t, Y_lim ((τ : ℂ) * t, z))) volume 0 1 := by
          refine ContinuousOn.intervalIntegrable ?_
          rw [Set.uIcc_of_le zero_le_one]
          have hYc : ContinuousOn (fun τ : ℝ ↦ Y_lim ((τ : ℂ) * t, z)) (Set.Icc 0 1) :=
            hY_lim_an.continuousOn.comp hmap_tz fun τ hτ ↦ hscale_mem htz hτ
          have hFc : ContinuousOn
              (fun τ : ℝ ↦ F (z, (τ : ℂ) * t, Y_lim ((τ : ℂ) * t, z))) (Set.Icc 0 1) := by
            refine hF_cont_K.comp (continuousOn_const.prodMk (htau_t.prodMk hYc)) fun τ hτ ↦ ?_
            have hsc := hscale_mem htz hτ
            exact hmem_K (hU_sub_R htz).2 (hU_sub_R hsc).1 (hY_lim_bound _ hsc)
          exact hFc.const_smul t
        rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hint_k hint_lim]
        refine (intervalIntegral.norm_integral_le_of_norm_le_const
          (C := δ * L * (2 * R * (1 / 2) ^ k)) fun τ hτ ↦ ?_).trans (by norm_num)
        rw [Set.uIoc_of_le zero_le_one] at hτ
        have hsc := hscale_mem htz (Set.Ioc_subset_Icc_self hτ)
        have htz_R := hU_sub_R htz
        have hsc_R := hU_sub_R hsc
        rw [← smul_sub, norm_smul]
        have hlip_val := hF_lip htz_R.2 hsc_R.1 (hY_bound k _ hsc) (hY_lim_bound _ hsc)
        have hrate_val :
            ‖picardSeq F G k ((τ : ℂ) * t, z) - Y_lim ((τ : ℂ) * t, z)‖ ≤
              2 * R * (1 / 2) ^ k := by
          simpa [dist_eq_norm] using hY_rate k _ hsc
        calc ‖t‖ * ‖F (z, (τ : ℂ) * t, picardSeq F G k ((τ : ℂ) * t, z)) -
                F (z, (τ : ℂ) * t, Y_lim ((τ : ℂ) * t, z))‖
            ≤ δ * (L * (2 * R * (1 / 2) ^ k)) :=
              mul_le_mul (mem_ball_zero_iff.mp ht).le
                (hlip_val.trans (mul_le_mul_of_nonneg_left hrate_val hL.le))
                (norm_nonneg _) hδ.le
          _ = δ * L * (2 * R * (1 / 2) ^ k) := by ring
      have hzero : Tendsto (fun k : ℕ ↦ δ * L * (2 * R * (1 / 2 : ℝ) ^ k)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
        simpa using (h1.const_mul (2 * R)).const_mul (δ * L)
      exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound_k hzero
    exact tendsto_nhds_unique hlim_lhs hlim_rhs
  exact ⟨δ, hδ, r, hr, R, hR, Y_lim, hδR, hrR, hR_rg, hR_rf, hY_lim_an, hY_lim_bound,
    hY_lim_star, hY_lim_int,
    fun t ht z hz ↦ hasDerivAt_of_picard_integral hδR hrR hR_rf hF_an hY_lim_an hY_lim_bound
      hY_lim_int ht hz⟩

/-- Local real-analytic existence for parametric ODEs centered at `(0, 0, 0)` with `g 0 = 0`. -/
private theorem exists_analyticAt_parametric_ode_zero
    {d m : ℕ}
    {f : (Fin d → ℝ) × ℝ × (Fin m → ℝ) → (Fin m → ℝ)}
    {g : (Fin d → ℝ) → (Fin m → ℝ)}
    (hf : AnalyticAt ℝ f (0, 0, 0))
    (hg : AnalyticAt ℝ g 0)
    (hg0 : g 0 = 0) :
    ∃ δ > 0, ∃ r > 0, ∃ Y : ℝ × (Fin d → ℝ) → (Fin m → ℝ),
      AnalyticOnNhd ℝ Y (Metric.ball 0 δ ×ˢ Metric.ball 0 r) ∧
      (∀ p ∈ Metric.ball 0 r, Y (0, p) = g p) ∧
      (∀ t ∈ Metric.ball 0 δ, ∀ p ∈ Metric.ball 0 r,
        HasDerivAt (fun τ ↦ Y (τ, p)) (f (p, t, Y (t, p))) t) := by
  -- 1. Complexify `g` and `f` on polydiscs around `0`.
  obtain ⟨r_g, hr_g, G, hG_an0, hG_real0, hG_star⟩ := hg.exists_complexification_pi
  have hzero_d : (fun i : Fin d ↦ ((0 : Fin d → ℝ) i : ℂ)) = (0 : Fin d → ℂ) := by ext; simp
  have hG_an : AnalyticOnNhd ℂ G (Metric.ball 0 r_g) := by rwa [hzero_d] at hG_an0
  have hG_real : ∀ p ∈ Metric.ball (0 : Fin d → ℝ) r_g,
      G (fun i ↦ (p i : ℂ)) = fun j ↦ (g p j : ℂ) := by
    intro p hp
    exact hG_real0 p (by simpa using hp)
  have hG0 : G 0 = 0 := by
    have h := hG_real 0 (Metric.mem_ball_self hr_g)
    simp only [Pi.zero_apply, Complex.ofReal_zero, hg0] at h
    exact h
  let packR := packCLE ℝ d m
  let packC := packCLE ℂ d m
  let f_pi : (Fin d ⊕ Unit ⊕ Fin m → ℝ) → (Fin m → ℝ) := fun u ↦ f (packR.symm u)
  have hf_pi : AnalyticAt ℝ f_pi 0 :=
    hf.comp_of_eq (packR.symm.toContinuousLinearMap.analyticAt 0) (map_zero _)
  obtain ⟨r_f, hr_f, F_pi, hF_pi_an0, hF_pi_real0, hF_pi_star⟩ := hf_pi.exists_complexification_pi
  have hzero_idx : (fun x : Fin d ⊕ Unit ⊕ Fin m ↦ ((0 : Fin d ⊕ Unit ⊕ Fin m → ℝ) x : ℂ)) = 0 := by
    ext; simp
  have hF_pi_an : AnalyticOnNhd ℂ F_pi (Metric.ball 0 r_f) := by rwa [hzero_idx] at hF_pi_an0
  let F : (Fin d → ℂ) × ℂ × (Fin m → ℂ) → (Fin m → ℂ) := fun q ↦ F_pi (packC q)
  have hF_an : ∀ z ∈ Metric.ball 0 r_f, ∀ t ∈ Metric.ball 0 r_f, ∀ w ∈ Metric.ball 0 r_f,
      AnalyticAt ℂ F (z, t, w) := fun z hz t ht w hw ↦
    (hF_pi_an _ (packCLE_mem_ball hr_f hz ht hw)).comp
      (packC.toContinuousLinearMap.analyticAt (z, t, w))
  have hF_real : ∀ (p : Fin d → ℝ) (_ : p ∈ Metric.ball 0 r_f)
      (t : ℝ) (_ : t ∈ Metric.ball 0 r_f) (y : Fin m → ℝ) (_ : y ∈ Metric.ball 0 r_f),
      F (fun i ↦ (p i : ℂ), (t : ℂ), fun j ↦ (y j : ℂ)) = fun j ↦ (f (p, t, y) j : ℂ) := by
    intro p hp t ht y hy
    dsimp only [F]
    rw [packCLE_ofReal, hF_pi_real0 _ (by simpa using packCLE_mem_ball hr_f hp ht hy)]
    simp [f_pi, packR]
  have hF_star : ∀ q, F (star q) = star (F q) := fun q ↦ by
    dsimp only [F]
    rw [packCLE_star, hF_pi_star]
  -- 2. Solve the complexified Picard system on `ball 0 δ ×ˢ ball 0 r`.
  obtain ⟨δ, hδ, r, hr, R, _, Y_lim, hδR, hrR, hR_rg, hR_rf, hY_lim_an, hY_lim_bound,
    hY_lim_star, hY_lim_int, hY_lim_deriv⟩ :=
    exists_analyticAt_picard_complex hr_g hr_f hG_an hG0 hG_star hF_an hF_star
  -- 3. Restrict `Y_lim` to real `(t, p)`.
  let U_ℂ : Set (ℂ × (Fin d → ℂ)) := Metric.ball 0 δ ×ˢ Metric.ball 0 r
  let embR : ℝ × (Fin d → ℝ) →L[ℝ] ℂ × (Fin d → ℂ) :=
    Complex.ofRealCLM.prodMap (ContinuousLinearMap.piMap fun _ ↦ Complex.ofRealCLM)
  let re_m : (Fin m → ℂ) →L[ℝ] (Fin m → ℝ) :=
    ContinuousLinearMap.piMap fun _ ↦ Complex.reCLM
  let Y_real : ℝ × (Fin d → ℝ) → (Fin m → ℝ) := fun q ↦ re_m (Y_lim (embR q))
  have hemb_mem : ∀ {t : ℝ} {p : Fin d → ℝ},
      t ∈ Metric.ball 0 δ → p ∈ Metric.ball 0 r → embR (t, p) ∈ U_ℂ := by
    intro t p ht hp
    refine ⟨?_, ?_⟩
    · simpa [embR, Metric.mem_ball, dist_zero_right] using ht
    · simpa [embR, Metric.mem_ball, dist_zero_right, Pi.norm_def] using hp
  have hemb_star : ∀ q : ℝ × (Fin d → ℝ), star (embR q) = embR q := by
    rintro ⟨t, p⟩
    ext <;> simp [embR]
  have hY_real_lift : ∀ {t : ℝ} {p : Fin d → ℝ},
      t ∈ Metric.ball 0 δ → p ∈ Metric.ball 0 r →
      (fun j ↦ (Y_real (t, p) j : ℂ)) = Y_lim (embR (t, p)) := by
    intro t p ht hp
    have hconj := hY_lim_star (embR (t, p)) (hemb_mem ht hp)
    rw [hemb_star] at hconj
    ext j
    have hj := congrFun hconj j
    have him : (Y_lim (embR (t, p)) j).im = 0 := by
      have := congrArg Complex.im hj
      rw [Pi.star_apply, RCLike.star_def, Complex.conj_im] at this
      linarith
    exact Complex.ext rfl (by simp [Y_real, re_m, him])
  refine ⟨δ, hδ, r, hr, Y_real, ?_, ?_, ?_⟩
  · rintro ⟨t, p⟩ ⟨ht, hp⟩
    exact (re_m.analyticAt _).comp
      ((hY_lim_an (embR (t, p)) (hemb_mem ht hp)).restrictScalars.comp (embR.analyticAt (t, p)))
  · intro p hp
    have h0_eq : Y_lim (embR (0, p)) = fun j ↦ (g p j : ℂ) := by
      have hint0 := hY_lim_int 0 (Metric.mem_ball_self hδ) (fun i ↦ (p i : ℂ))
        (by simpa [Metric.mem_ball, dist_zero_right, Pi.norm_def] using hp)
      have hemb0 : embR (0, p) = ((0 : ℂ), fun i ↦ (p i : ℂ)) := by ext <;> simp [embR]
      rw [hemb0, hint0]
      simp [hG_real p (Metric.ball_subset_ball (hrR.trans hR_rg.le) hp)]
    ext j
    simp [Y_real, re_m, h0_eq]
  · intro t ht p hp
    let z_p : Fin d → ℂ := fun i ↦ (p i : ℂ)
    have hz_p : z_p ∈ Metric.ball 0 r := by
      simpa [z_p, Metric.mem_ball, dist_zero_right, Pi.norm_def] using hp
    have ht_c : (t : ℂ) ∈ Metric.ball 0 δ := by
      simpa [Metric.mem_ball, dist_zero_right] using ht
    have hcd := (hY_lim_deriv (t : ℂ) ht_c z_p hz_p).hasFDerivAt.restrictScalars ℝ
    have hrd : HasDerivAt (fun τ : ℝ ↦ Y_real (τ, p))
        (re_m (F (z_p, (t : ℂ), Y_lim ((t : ℂ), z_p)))) t := by
      have h1 : HasDerivAt (fun τ : ℝ ↦ Y_lim (embR (τ, p)))
          (F (z_p, (t : ℂ), Y_lim ((t : ℂ), z_p))) t := by
        have hraw := hcd.comp_hasDerivAt t Complex.ofRealCLM.hasDerivAt
        have hder_eq : (ContinuousLinearMap.restrictScalars ℝ
            (ContinuousLinearMap.toSpanSingleton ℂ (F (z_p, (t : ℂ), Y_lim ((t : ℂ), z_p)))))
            (Complex.ofRealCLM 1) = F (z_p, (t : ℂ), Y_lim ((t : ℂ), z_p)) := by
          simp
        rwa [hder_eq] at hraw
      exact re_m.hasFDerivAt.comp_hasDerivAt t h1
    have hlift := hY_real_lift ht hp
    have hemb_tp : embR (t, p) = ((t : ℂ), z_p) := by ext <;> simp [embR, z_p]
    rw [hemb_tp] at hlift
    have hY_norm : ‖Y_real (t, p)‖ ≤ R := by
      have h1 : ‖Y_real (t, p)‖ ≤ ‖Y_lim ((t : ℂ), z_p)‖ := by
        rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
        intro j
        exact (Complex.abs_re_le_norm _).trans (norm_le_pi_norm (Y_lim ((t : ℂ), z_p)) j)
      exact h1.trans (hY_lim_bound _ ⟨ht_c, hz_p⟩)
    have hF_eq : F (z_p, (t : ℂ), Y_lim ((t : ℂ), z_p)) =
        fun j ↦ (f (p, t, Y_real (t, p)) j : ℂ) := by
      rw [← hlift]
      exact hF_real p (Metric.ball_subset_ball (hrR.trans hR_rf.le) hp)
        t (Metric.ball_subset_ball (hδR.trans hR_rf.le) ht)
        (Y_real (t, p)) (mem_ball_zero_iff.mpr (hY_norm.trans_lt hR_rf))
    rw [hF_eq] at hrd
    convert hrd using 2
    ext j
    simp [re_m]

/-- **Local real-analytic existence for parametric ordinary differential equations.** Given
real-analytic `f : (Fin d → ℝ) × ℝ × (Fin m → ℝ) → (Fin m → ℝ)` near `(p₀, t₀, g p₀)` and
real-analytic initial data `g : (Fin d → ℝ) → (Fin m → ℝ)` near `p₀`, there exist `δ > 0`, `r > 0`,
and a jointly real-analytic solution `Y : ℝ × (Fin d → ℝ) → (Fin m → ℝ)` on
`Metric.ball t₀ δ ×ˢ Metric.ball p₀ r` satisfying `Y (t₀, p) = g p` and
`∂_t Y(t, p) = f(p, t, Y(t, p))`. -/
theorem exists_analyticAt_parametric_ode
    {d m : ℕ}
    {f : (Fin d → ℝ) × ℝ × (Fin m → ℝ) → (Fin m → ℝ)}
    {g : (Fin d → ℝ) → (Fin m → ℝ)}
    {p₀ : Fin d → ℝ} {t₀ : ℝ}
    (hf : AnalyticAt ℝ f (p₀, t₀, g p₀))
    (hg : AnalyticAt ℝ g p₀) :
    ∃ δ > 0, ∃ r > 0, ∃ Y : ℝ × (Fin d → ℝ) → (Fin m → ℝ),
      AnalyticOnNhd ℝ Y (Metric.ball t₀ δ ×ˢ Metric.ball p₀ r) ∧
      (∀ p ∈ Metric.ball p₀ r, Y (t₀, p) = g p) ∧
      (∀ t ∈ Metric.ball t₀ δ, ∀ p ∈ Metric.ball p₀ r,
        HasDerivAt (fun τ ↦ Y (τ, p)) (f (p, t, Y (t, p))) t) := by
  let f₀ : (Fin d → ℝ) × ℝ × (Fin m → ℝ) → (Fin m → ℝ) :=
    fun q ↦ f (p₀ + q.1, t₀ + q.2.1, g p₀ + q.2.2)
  let g₀ : (Fin d → ℝ) → (Fin m → ℝ) := fun p ↦ g (p₀ + p) - g p₀
  have hf₀ : AnalyticAt ℝ f₀ (0, 0, 0) := by
    have hshift : AnalyticAt ℝ
        (fun q : (Fin d → ℝ) × ℝ × (Fin m → ℝ) ↦ (p₀ + q.1, t₀ + q.2.1, g p₀ + q.2.2))
        (0, 0, 0) :=
      (analyticAt_const.add analyticAt_fst).prod
        ((analyticAt_const.add (analyticAt_fst.comp analyticAt_snd)).prod
          (analyticAt_const.add (analyticAt_snd.comp analyticAt_snd)))
    exact hf.comp_of_eq hshift (by simp)
  have hg₀ : AnalyticAt ℝ g₀ 0 :=
    (hg.comp_of_eq (analyticAt_const.add analyticAt_id) (add_zero p₀)).sub analyticAt_const
  obtain ⟨δ, hδ, r, hr, Y₀, hY₀_an, hY₀_init, hY₀_ode⟩ :=
    exists_analyticAt_parametric_ode_zero hf₀ hg₀ (by simp [g₀])
  let Y : ℝ × (Fin d → ℝ) → (Fin m → ℝ) := fun q ↦ g p₀ + Y₀ (q.1 - t₀, q.2 - p₀)
  refine ⟨δ, hδ, r, hr, Y, ?_, ?_, ?_⟩
  · rintro ⟨t, p⟩ ⟨ht, hp⟩
    have ht₀ : t - t₀ ∈ Metric.ball 0 δ := by
      simpa [Metric.mem_ball, dist_eq_norm] using ht
    have hp₀ : p - p₀ ∈ Metric.ball 0 r := by
      simpa [Metric.mem_ball, dist_eq_norm] using hp
    have hsub : AnalyticAt ℝ (fun q : ℝ × (Fin d → ℝ) ↦ (q.1 - t₀, q.2 - p₀)) (t, p) :=
      (analyticAt_fst.sub analyticAt_const).prod (analyticAt_snd.sub analyticAt_const)
    exact analyticAt_const.add ((hY₀_an (t - t₀, p - p₀) ⟨ht₀, hp₀⟩).comp_of_eq hsub rfl)
  · intro p hp
    have hp₀ : p - p₀ ∈ Metric.ball 0 r := by
      simpa [Metric.mem_ball, dist_eq_norm] using hp
    simp [Y, hY₀_init (p - p₀) hp₀, g₀]
  · intro t ht p hp
    have ht₀ : t - t₀ ∈ Metric.ball 0 δ := by
      simpa [Metric.mem_ball, dist_eq_norm] using ht
    have hp₀ : p - p₀ ∈ Metric.ball 0 r := by
      simpa [Metric.mem_ball, dist_eq_norm] using hp
    have hd_sub : HasDerivAt (fun τ : ℝ ↦ τ - t₀) 1 t := by
      simpa using (hasDerivAt_id t).sub_const t₀
    have hd_comp : HasDerivAt (fun τ : ℝ ↦ Y₀ (τ - t₀, p - p₀))
        (f₀ (p - p₀, t - t₀, Y₀ (t - t₀, p - p₀))) t := by
      have h1 := (hY₀_ode (t - t₀) ht₀ (p - p₀) hp₀).scomp t hd_sub
      rwa [one_smul] at h1
    have h2 := hd_comp.const_add (g p₀)
    have h2_eq : f₀ (p - p₀, t - t₀, Y₀ (t - t₀, p - p₀)) = f (p, t, Y (t, p)) := by
      simp [Y, f₀]
    rwa [h2_eq] at h2

end ParametricODE

end PDE
