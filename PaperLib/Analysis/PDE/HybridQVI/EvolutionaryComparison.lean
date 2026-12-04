/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.HybridQVI.Viscosity
public import Mathlib.Topology.Semicontinuity.Defs

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Analysis.Calculus.Gradient

/-!
# Evolutionary Comparison Principles and Uniqueness for Hybrid HJB–QVI Viscosity Solutions

Doubling-variables comparison principles and strong uniqueness for finite-horizon evolutionary
(backward and forward) hybrid Hamilton–Jacobi–Bellman quasi-variational inequalities on
finite-dimensional real inner product spaces `E` and finite mode spaces `Q`:

1. **Backward-in-time (`Set.Ico 0 T`, terminal condition at `T`)**:
   - Positive switching cost (`0 < C x q q'`):
     `PaperLib.PDE.evoHybridQVI_comparison_of_pos_cost`,
     `PaperLib.PDE.evoHybridQVI_uniqueness_of_pos_cost`.
   - Acyclic mode-rank DAG (`rk q' < rk q`):
     `PaperLib.PDE.evoHybridQVI_comparison_of_rank`,
     `PaperLib.PDE.evoHybridQVI_uniqueness_of_rank`.
2. **Forward-in-time (`Set.Ioc 0 T`, initial condition at `0`)** via time-reversal `t ↦ T - t`:
   - Positive switching cost (`0 < C x q q'`):
     `PaperLib.PDE.fwdHybridQVI_comparison_of_pos_cost`,
     `PaperLib.PDE.fwdHybridQVI_uniqueness_of_pos_cost`.
   - Acyclic mode-rank DAG (`rk q' < rk q`):
     `PaperLib.PDE.fwdHybridQVI_comparison_of_rank`,
     `PaperLib.PDE.fwdHybridQVI_uniqueness_of_rank`.

## Main results

* `PaperLib.PDE.evoHybridQVI_comparison_of_pos_cost`,
  `PaperLib.PDE.evoHybridQVI_comparison_of_rank`,
  `PaperLib.PDE.evoHybridQVI_uniqueness_of_pos_cost`,
  `PaperLib.PDE.evoHybridQVI_uniqueness_of_rank`.
* `PaperLib.PDE.fwdHybridQVI_comparison_of_pos_cost`,
  `PaperLib.PDE.fwdHybridQVI_comparison_of_rank`,
  `PaperLib.PDE.fwdHybridQVI_uniqueness_of_pos_cost`,
  `PaperLib.PDE.fwdHybridQVI_uniqueness_of_rank`.

## References

* M. Bardi and I. Capuzzo-Dolcetta, *Optimal Control and Viscosity Solutions of
  Hamilton-Jacobi-Bellman Equations*, Birkhäuser, 1997, DOI: `10.1007/978-0-8176-4755-1`.
* M. G. Crandall, H. Ishii, and P.-L. Lions, *User's guide to viscosity solutions of second order
  partial differential equations*, Bull. Amer. Math. Soc. **27** (1992), 1–67,
  DOI: `10.1090/s0273-0979-1992-00266-5`.
* S. Dharmatti and M. Ramaswamy, *Hybrid Control Systems and Viscosity Solutions*,
  SIAM J. Control Optim. **44** (2005), 1259–1288, DOI: `10.1137/040618072`.
* M. S. Branicky, V. S. Borkar, and S. K. Mitter, *A unified framework for hybrid control*,
  Proc. 1994 33rd IEEE Conf. on Decision and Control, Vol. 4 (1994/2002), 4228–4234,
  DOI: `10.1109/cdc.1994.411615`.
-/

public section

noncomputable section

open Filter InnerProductSpace Metric Set Topology TauCeti.PDE
open scoped Gradient

namespace PaperLib.PDE

/-! ### Section 1: Semicontinuity, Penalized Maximizers, and Test-Function Calculus -/

section Helpers

private lemma all_not_finset {Q : Type*} (S : Finset Q) {P : ℕ → Q → Prop}
    (h : ∀ q ∈ S, ∀ᶠ n in atTop, P n q) : ∀ᶠ n in atTop, ∀ q ∈ S, P n q := by
  classical
  induction S using Finset.induction_on with
  | empty => exact Eventually.of_forall fun _ _ hq ↦ (Finset.notMem_empty _ hq).elim
  | insert a s _ ih =>
    filter_upwards [h a (Finset.mem_insert_self a s),
      ih fun q hq ↦ h q (Finset.mem_insert_of_mem hq)] with n hna hns q hq
    rcases Finset.mem_insert.mp hq with rfl | hqs
    · exact hna
    · exact hns q hqs

private lemma frequently_exists_finset {Q : Type*} (S : Finset Q) {R : ℕ → Q → Prop}
    (h : ∃ᶠ n in atTop, ∃ q ∈ S, R n q) : ∃ q ∈ S, ∃ᶠ n in atTop, R n q := by
  by_contra! hnot
  obtain ⟨n, ⟨q, hq, hr⟩, hno⟩ := (h.and_eventually (all_not_finset S hnot)).exists
  exact hno q hq hr

private lemma eventually_Ici_modulus_lt {ω : ℝ → ℝ} (hω : Tendsto ω (𝓝[≥] 0) (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ r : ℝ, 0 ≤ r → r < δ → ω r < ε := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp (hω (Metric.ball_mem_nhds 0 hε))
  refine ⟨δ, hδ, fun r hr0 hrδ ↦ ?_⟩
  have hlt := Metric.mem_ball.mp (hball
    ⟨by simpa [Metric.mem_ball, Real.dist_eq, abs_of_nonneg hr0] using hrδ, hr0⟩)
  rw [Real.dist_eq, sub_zero] at hlt; exact (le_abs_self _).trans_lt hlt

private lemma isClosed_le_of_upperSemicontinuousOn {X : Type*} [TopologicalSpace X]
    {f : X → ℝ} {K : Set X} (hK : IsClosed K) (hf : UpperSemicontinuousOn f K) (m : ℝ) :
    IsClosed {x ∈ K | m ≤ f x} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]; intro x hx
  by_cases hxK : x ∈ K
  · obtain ⟨U, hU_open, hxU, hU_sub⟩ :=
      mem_nhdsWithin.mp (hf x hxK m (lt_of_not_ge fun hle ↦ hx ⟨hxK, hle⟩))
    filter_upwards [hU_open.mem_nhds hxU] with y hy ⟨hyK, hyle⟩
    exact absurd (hU_sub ⟨hy, hyK⟩) (not_lt_of_ge hyle)
  · filter_upwards [hK.isOpen_compl.mem_nhds hxK] with y hy ⟨hyK, _⟩; exact hy hyK

private lemma upperSemicontinuousOn_seq_le {X : Type*} [TopologicalSpace X]
    {f g : X → ℝ} {S : Set X} (hf : UpperSemicontinuousOn f S)
    {xs : ℕ → X} {x₀ : X} (hxs_mem : ∀ n, xs n ∈ S) (hx₀ : x₀ ∈ S)
    (hxs : Tendsto xs atTop (𝓝 x₀)) (hg : Tendsto (fun n ↦ g (xs n)) atTop (𝓝 (g x₀)))
    {a : ℝ} (hfreq : ∃ᶠ n in atTop, a ≤ f (xs n) + g (xs n)) : a ≤ f x₀ + g x₀ := by
  by_contra! hlt
  set δ : ℝ := (a - (f x₀ + g x₀)) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have huf := (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within xs hxs
    (.of_forall hxs_mem)).eventually (hf x₀ hx₀ (f x₀ + δ) (by linarith))
  have hug := hg.eventually (Iio_mem_nhds (by linarith : g x₀ < g x₀ + δ))
  obtain ⟨n, _, hn_f, hn_g⟩ := (hfreq.and_eventually (huf.and hug)).exists
  dsimp only [δ] at hn_f hn_g; linarith

private lemma lowerSemicontinuousOn_seq_ge {X : Type*} [TopologicalSpace X]
    {f g : X → ℝ} {S : Set X} (hf : LowerSemicontinuousOn f S)
    {xs : ℕ → X} {x₀ : X} (hxs_mem : ∀ n, xs n ∈ S) (hx₀ : x₀ ∈ S)
    (hxs : Tendsto xs atTop (𝓝 x₀)) (hg : Tendsto (fun n ↦ g (xs n)) atTop (𝓝 (g x₀)))
    {a : ℝ} (hfreq : ∃ᶠ n in atTop, f (xs n) + g (xs n) ≤ a) : f x₀ + g x₀ ≤ a := by
  have hneg := upperSemicontinuousOn_seq_le hf.neg (g := fun x ↦ -g x) hxs_mem hx₀ hxs hg.neg
    (a := -a) (hfreq.mono fun n hn ↦ by dsimp; linarith)
  dsimp at hneg; linarith

private lemma choose_penalized_max_pos_cost {X Q : Type*} [TopologicalSpace X] [Finite Q]
    [Nonempty Q] {K : Set X} (hK_comp : IsCompact K) (hK_closed : IsClosed K) (hK_ne : K.Nonempty)
    {Φ v : Q → X → ℝ} (hΦ : ∀ q, UpperSemicontinuousOn (Φ q) K)
    (hv : ∀ q, LowerSemicontinuousOn (v q) K) :
    ∃ xbar ∈ K, ∃ qstar : Q, (∀ q, ∀ x ∈ K, Φ q x ≤ Φ qstar xbar) ∧
      (∀ q, ∀ x ∈ K, Φ q x = Φ qstar xbar → v qstar xbar ≤ v q x) := by
  classical
  let _ := Fintype.ofFinite Q
  have hex : ∀ q : Q, ∃ x ∈ K, ∀ y ∈ K, Φ q y ≤ Φ q x := fun q ↦ (hΦ q).exists_isMaxOn hK_ne hK_comp
  choose xq hxqK hxqmax using hex
  obtain ⟨qmax, _, hqmax⟩ := Finset.univ.exists_max_image (fun q ↦ Φ q (xq q)) Finset.univ_nonempty
  set M₀ : ℝ := Φ qmax (xq qmax)
  have hle_M₀ : ∀ q, ∀ x ∈ K, Φ q x ≤ M₀ := fun q x hxK ↦
    (hxqmax q x hxK).trans (hqmax q (Finset.mem_univ q))
  let A : Q → Set X := fun q ↦ {x ∈ K | M₀ ≤ Φ q x}
  let S : Finset Q := Finset.univ.filter fun q ↦ (A q).Nonempty
  have hS_ne : S.Nonempty := ⟨qmax, Finset.mem_filter.mpr
    ⟨Finset.mem_univ qmax, ⟨xq qmax, hxqK qmax, le_rfl⟩⟩⟩
  have hex_min : ∀ q : Q, ∃ x ∈ K, (q ∈ S → x ∈ A q ∧ ∀ y ∈ A q, v q x ≤ v q y) := by
    intro q
    by_cases hq : q ∈ S
    · have hAq_sub : A q ⊆ K := fun _ hx ↦ hx.1
      have hAq_closed := isClosed_le_of_upperSemicontinuousOn hK_closed (hΦ q) M₀
      obtain ⟨xmin, hxminA, hxmin⟩ := ((hv q).mono hAq_sub).exists_isMinOn
        (Finset.mem_filter.mp hq).2 (hK_comp.of_isClosed_subset hAq_closed hAq_sub)
      exact ⟨xmin, hxminA.1, fun _ ↦ ⟨hxminA, fun y hy ↦ hxmin hy⟩⟩
    · obtain ⟨x0, hx0⟩ := hK_ne; exact ⟨x0, hx0, fun hmem ↦ (hq hmem).elim⟩
  choose xmin _ hxminA using hex_min
  obtain ⟨qstar, hqstarS, hqstar⟩ := S.exists_min_image (fun q ↦ v q (xmin q)) hS_ne
  obtain ⟨hxbarA, _⟩ := hxminA qstar hqstarS
  have hM_eq : Φ qstar (xmin qstar) = M₀ :=
    le_antisymm (hle_M₀ qstar (xmin qstar) hxbarA.1) hxbarA.2
  refine ⟨xmin qstar, hxbarA.1, qstar, fun q x hxK ↦ (hle_M₀ q x hxK).trans_eq hM_eq.symm,
    fun q x hxK heq ↦ ?_⟩
  have hxA : x ∈ A q := ⟨hxK, (heq.trans hM_eq).ge⟩
  have hqS : q ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ q, ⟨x, hxA⟩⟩
  exact (hqstar q hqS).trans ((hxminA q hqS).2 x hxA)

private lemma choose_penalized_max_rank {X Q : Type*} [TopologicalSpace X] [Finite Q]
    [Nonempty Q] {K : Set X} (hK_comp : IsCompact K) (hK_ne : K.Nonempty)
    {Φ : Q → X → ℝ} (hΦ : ∀ q, UpperSemicontinuousOn (Φ q) K) (rk : Q → ℕ) :
    ∃ xbar ∈ K, ∃ qstar : Q, (∀ q, ∀ x ∈ K, Φ q x ≤ Φ qstar xbar) ∧
      (∀ q, ∀ x ∈ K, Φ q x = Φ qstar xbar → rk qstar ≤ rk q) := by
  classical
  let _ := Fintype.ofFinite Q
  have hex : ∀ q : Q, ∃ x ∈ K, ∀ y ∈ K, Φ q y ≤ Φ q x := fun q ↦ (hΦ q).exists_isMaxOn hK_ne hK_comp
  choose xq hxqK hxqmax using hex
  obtain ⟨qmax, _, hqmax⟩ := Finset.univ.exists_max_image (fun q ↦ Φ q (xq q)) Finset.univ_nonempty
  set M₀ : ℝ := Φ qmax (xq qmax)
  have hle_M₀ : ∀ q, ∀ x ∈ K, Φ q x ≤ M₀ := fun q x hxK ↦
    (hxqmax q x hxK).trans (hqmax q (Finset.mem_univ q))
  let S : Finset Q := Finset.univ.filter fun q ↦ ∃ x ∈ K, Φ q x = M₀
  have hS_ne : S.Nonempty :=
    ⟨qmax, Finset.mem_filter.mpr ⟨Finset.mem_univ qmax, xq qmax, hxqK qmax, rfl⟩⟩
  obtain ⟨qstar, hqstarS, hqstar_rk⟩ := S.exists_min_image rk hS_ne
  obtain ⟨xbar, hxbarK, hxbar_eq⟩ := (Finset.mem_filter.mp hqstarS).2
  refine ⟨xbar, hxbarK, qstar, fun q x hxK ↦ (hle_M₀ q x hxK).trans_eq hxbar_eq.symm,
    fun q x hxK heq ↦ hqstar_rk q (Finset.mem_filter.mpr
      ⟨Finset.mem_univ q, x, hxK, heq.trans hxbar_eq⟩)⟩

private lemma doubling_ball_membership {E : Type*} [NormedAddCommGroup E] (M α : ℝ)
    (hM : 0 ≤ M) (hα : 1 ≤ α) (xbar x' y' : E)
    (hx' : ‖x' - xbar‖ ^ 2 ≤ 2 * M) (hxy' : (α / 2) * ‖x' - y'‖ ^ 2 ≤ 2 * M) :
    x' ∈ Metric.closedBall (0 : E) (‖xbar‖ + 6 * M + 3) ∧
      y' ∈ Metric.closedBall (0 : E) (‖xbar‖ + 6 * M + 3) := by
  have hxy_norm : ‖x' - y'‖ ^ 2 ≤ 4 * M := by nlinarith [sq_nonneg ‖x' - y'‖]
  have hx'_norm : ‖x' - xbar‖ ≤ 2 * M + 1 := by nlinarith [sq_nonneg (‖x' - xbar‖ - 1)]
  have hxy_n : ‖x' - y'‖ ≤ 4 * M + 1 := by nlinarith [sq_nonneg (‖x' - y'‖ - 1)]
  have hx'_bd : ‖x'‖ ≤ ‖x' - xbar‖ + ‖xbar‖ := by
    calc ‖x'‖ = ‖(x' - xbar) + xbar‖ := by rw [sub_add_cancel]
      _ ≤ ‖x' - xbar‖ + ‖xbar‖ := norm_add_le _ _
  have hy'_bd : ‖y'‖ ≤ ‖x'‖ + ‖x' - y'‖ := by
    calc ‖y'‖ = ‖x' - (x' - y')‖ := by rw [sub_sub_cancel]
      _ ≤ ‖x'‖ + ‖x' - y'‖ := norm_sub_le _ _
  refine ⟨?_, ?_⟩ <;> rw [Metric.mem_closedBall, dist_zero_right] <;> linarith

private lemma tendsto_dist_zero_of_weighted_sq {X : Type*} [MetricSpace X] (xs ys : ℕ → X)
    (M : ℝ) (hbound : ∀ n : ℕ, (((n : ℝ) + 1) / 2) * dist (xs n) (ys n) ^ 2 ≤ 2 * M) :
    Tendsto (fun n : ℕ ↦ dist (xs n) (ys n)) atTop (𝓝 0) := by
  have hsq : Tendsto (fun n : ℕ ↦ dist (xs n) (ys n) ^ 2) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun n : ℕ ↦ (4 * M) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := 4 * M)).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiv
      (fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]; linarith [hbound n]
  refine Metric.tendsto_atTop.mpr fun δ hδ ↦ ?_
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hsq (δ ^ 2) (sq_pos_of_pos hδ)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hlt := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hlt
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]; exact lt_of_pow_lt_pow_left₀ 2 hδ.le hlt

private lemma tendsto_partner_of_dist_zero {X : Type*} [MetricSpace X] {xs ys : ℕ → X} {xbar : X}
    (hx : Tendsto xs atTop (𝓝 xbar)) (hxy : Tendsto (fun n ↦ dist (xs n) (ys n)) atTop (𝓝 0)) :
    Tendsto ys atTop (𝓝 xbar) := by
  rw [Metric.tendsto_atTop]; intro δ hδ
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hx (δ / 2) (by positivity)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hxy (δ / 2) (by positivity)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have d1 := hN₁ n (le_trans (le_max_left _ _) hn);
  have d2 := hN₂ n (le_trans (le_max_right _ _) hn)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at d2
  exact (dist_triangle_left (ys n) xbar (xs n)).trans_lt (by linarith)

private lemma tendsto_doubling_center {X : Type*} [MetricSpace X]
    {u v pen : X → ℝ} (S : Set X) {K : Set X} (hK_comp : IsCompact K) (hKS : K ⊆ S)
    (hu : UpperSemicontinuousOn u S) (hv : LowerSemicontinuousOn v S) (hpen : ContinuousOn pen S)
    {xs ys : ℕ → X} {xbar : X} (hxs_K : ∀ n, xs n ∈ K) (hys_S : ∀ n, ys n ∈ S)
    (_ : xbar ∈ S) (hxy : Tendsto (fun n ↦ dist (xs n) (ys n)) atTop (𝓝 0))
    (hmax : ∀ x ∈ S, u x - v x - pen x ≤ u xbar - v xbar - pen xbar)
    (hbound : ∀ n, u xbar - v xbar - pen xbar ≤
      u (xs n) - v (ys n) - pen (xs n) - (dist (xs n) xbar) ^ 2) :
    Tendsto xs atTop (𝓝 xbar) := by
  rw [Metric.tendsto_atTop]; intro δ hδ; by_contra! hnot
  have hfreq : ∃ᶠ n in atTop, δ ≤ dist (xs n) xbar := by
    rw [Filter.frequently_iff]; intro U hU
    rcases Filter.mem_atTop_sets.mp hU with ⟨N, hN⟩
    obtain ⟨n, hn, hdn⟩ := hnot N; exact ⟨n, hN n hn, hdn⟩
  let K₀ : Set X := K \ Metric.ball xbar δ
  let F : Filter ℕ := atTop ⊓ 𝓟 {n : ℕ | δ ≤ dist (xs n) xbar}
  have hF_ne : F.NeBot := Filter.inf_principal_neBot_iff.mpr fun s hs ↦
    (hfreq.and_eventually hs).exists.imp fun n ⟨hn1, hn2⟩ ↦ ⟨hn2, hn1⟩
  have hF_le : Filter.map xs F ≤ 𝓟 K₀ := Filter.le_principal_iff.mpr
    (Filter.mem_map.mpr (Filter.mem_inf_of_right fun n hn ↦
      ⟨hxs_K n, fun hball ↦ not_lt_of_ge hn (Metric.mem_ball.mp hball)⟩))
  let _ := hF_ne.map xs
  obtain ⟨xhat, hxhat_K₀, hcl⟩ := (hK_comp.diff Metric.isOpen_ball) hF_le
  have hxhat_S : xhat ∈ S := hKS hxhat_K₀.1
  obtain ⟨U₁, hU₁_open, hxU₁_mem, hU₁⟩ :=
    mem_nhdsWithin.mp (hu xhat hxhat_S (u xhat + δ ^ 2 / 4) (by linarith [sq_pos_of_pos hδ]))
  obtain ⟨V₁, hV₁_open, hxV₁_mem, hV₁⟩ := mem_nhdsWithin.mp
    (hv xhat hxhat_S (v xhat - δ ^ 2 / 4) (by linarith [sq_pos_of_pos hδ]))
  obtain ⟨U₂, hU₂_open, hxU₂_mem, hU₂⟩ := mem_nhdsWithin.mp
    ((hpen xhat hxhat_S).eventually
      (Ioi_mem_nhds (by linarith [sq_pos_of_pos hδ] : pen xhat - δ ^ 2 / 4 < pen xhat)))
  obtain ⟨r, hr, hrV₁⟩ := Metric.mem_nhds_iff.mp (hV₁_open.mem_nhds hxV₁_mem)
  have hU_nhds : (U₁ ∩ U₂ ∩ Metric.ball xhat (r / 2)) ∈ 𝓝 xhat :=
    Filter.inter_mem (Filter.inter_mem (hU₁_open.mem_nhds hxU₁_mem) (hU₂_open.mem_nhds hxU₂_mem))
      (Metric.ball_mem_nhds xhat (by positivity))
  have hF_inter : {n : ℕ | dist (xs n) (ys n) < r / 2 ∧ δ ≤ dist (xs n) xbar} ∈ F :=
    Filter.inter_mem (Filter.mem_inf_of_left (hxy.eventually (Iio_mem_nhds (by positivity))))
      (Filter.mem_inf_of_right (Filter.mem_principal_self _))
  obtain ⟨_, ⟨⟨⟨hxU₁, hxU₂⟩, hxB⟩, n, ⟨hn_dist, hn_δ⟩, rfl⟩⟩ :=
    Filter.NeBot.nonempty_of_mem hcl (Filter.inter_mem_inf hU_nhds (Filter.image_mem_map hF_inter))
  have hyV₁ : ys n ∈ V₁ := hrV₁ (by
    rw [Metric.mem_ball] at hxB ⊢;
    exact (dist_triangle_left (ys n) xhat (xs n)).trans_lt (by linarith))
  have hu_lt := hU₁ ⟨hxU₁, hKS (hxs_K n)⟩; have hv_gt := hV₁ ⟨hyV₁, hys_S n⟩
  have hp_gt := hU₂ ⟨hxU₂, hKS (hxs_K n)⟩
  have hxn_δ : δ ^ 2 ≤ (dist (xs n) xbar) ^ 2 := pow_le_pow_left₀ hδ.le hn_δ 2
  simp only [Set.mem_ofPred_eq] at hu_lt hv_gt hp_gt
  have hb := hbound n; linarith [hmax xhat hxhat_S, sq_pos_of_pos hδ]

private lemma tendsto_doubling_values {X : Type*} [TopologicalSpace X]
    {u v pen : X → ℝ} {S : Set X} (hu : UpperSemicontinuousOn u S)
    (hv : LowerSemicontinuousOn v S) (hpen : ContinuousOn pen S)
    {xs ys : ℕ → X} {x₀ : X} (hxs_mem : ∀ n, xs n ∈ S) (hys_mem : ∀ n, ys n ∈ S)
    (hx₀ : x₀ ∈ S) (hxs : Tendsto xs atTop (𝓝 x₀)) (hys : Tendsto ys atTop (𝓝 x₀))
    (rem : ℕ → ℝ) (hrem_nn : ∀ n, 0 ≤ rem n)
    (hbound : ∀ n, u x₀ - v x₀ - pen x₀ ≤ u (xs n) - v (ys n) - pen (xs n) - rem n) :
    Tendsto rem atTop (𝓝 0) ∧ Tendsto (fun n ↦ u (xs n)) atTop (𝓝 (u x₀)) ∧
      Tendsto (fun n ↦ v (ys n)) atTop (𝓝 (v x₀)) := by
  have htx := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within xs hxs (.of_forall hxs_mem)
  have hty := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within ys hys (.of_forall hys_mem)
  have hpen_lim : Tendsto (fun n ↦ pen (xs n)) atTop (𝓝 (pen x₀)) := (hpen x₀ hx₀).tendsto.comp htx
  have h_aux : ∀ ε > 0, ∀ᶠ n in atTop,
      rem n < ε ∧ |u (xs n) - u x₀| < ε ∧ |v (ys n) - v x₀| < ε := by
    intro ε hε
    have hp_ev : ∀ᶠ n in atTop, |pen (xs n) - pen x₀| < ε / 4 := by
      filter_upwards [hpen_lim.eventually
        (Metric.ball_mem_nhds (pen x₀) (by positivity : (0 : ℝ) < ε / 4))] with n hn
      rw [Real.dist_eq] at hn; exact hn
    filter_upwards [htx.eventually (hu x₀ hx₀ (u x₀ + ε / 4) (by linarith)),
      hty.eventually (hv x₀ hx₀ (v x₀ - ε / 4) (by linarith)), hp_ev] with n h1 h2 h3
    rw [abs_lt] at h3; have hb := hbound n; have hr := hrem_nn n
    refine ⟨by linarith, abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by
      linarith⟩⟩
  refine ⟨Metric.tendsto_nhds.mpr fun ε hε ↦ (h_aux ε hε).mono fun n hn ↦ ?_,
    Metric.tendsto_nhds.mpr fun ε hε ↦ (h_aux ε hε).mono fun n hn ↦ ?_,
    Metric.tendsto_nhds.mpr fun ε hε ↦ (h_aux ε hε).mono fun n hn ↦ ?_⟩
  · rw [Real.dist_eq, sub_zero, abs_of_nonneg (hrem_nn n)]; exact hn.1
  · rw [Real.dist_eq]; exact hn.2.1
  · rw [Real.dist_eq]; exact hn.2.2

private lemma switching_branch_limit {X E Q : Type*} [TopologicalSpace X] [TopologicalSpace E]
    [Finite Q] {P : Q → Set Q} {C : E → Q → Q → ℝ} {u v : X → Q → ℝ} (S : Set X)
    {proj : X → E} (hproj : Continuous proj) (hC_cont : ∀ q q', Continuous (fun x ↦ C x q q'))
    (hu_usc : ∀ q, UpperSemicontinuousOn (fun p ↦ u p q) S)
    (hv_lsc : ∀ q, LowerSemicontinuousOn (fun p ↦ v p q) S)
    {xs ys : ℕ → X} {xbar : X} (hxs_S : ∀ n, xs n ∈ S) (hys_S : ∀ n, ys n ∈ S) (hxbar_S : xbar ∈ S)
    (hxs : Tendsto xs atTop (𝓝 xbar)) (hys : Tendsto ys atTop (𝓝 xbar))
    {qstar : Q} (hu_lim : Tendsto (fun n ↦ u (xs n) qstar) atTop (𝓝 (u xbar qstar)))
    (hv_lim : Tendsto (fun n ↦ v (ys n) qstar) atTop (𝓝 (v xbar qstar)))
    (hsub_all : ∀ᶠ n in atTop, ∀ q' ∈ P qstar, u (xs n) qstar ≤ u (xs n) q' + C (proj (xs n))
      qstar q')
    (hsw : ∃ᶠ n in atTop, ∃ q' ∈ P qstar, v (ys n) q' + C (proj (ys n)) qstar q' ≤ v (ys n) qstar) :
    ∃ q' ∈ P qstar, v xbar q' + C (proj xbar) qstar q' ≤ v xbar qstar ∧
      u xbar qstar ≤ u xbar q' + C (proj xbar) qstar q' := by
  classical
  let _ := Fintype.ofFinite Q
  obtain ⟨q', hq'F, hfreq_q'⟩ := frequently_exists_finset _
    (hsw.mono fun n ⟨q', hq', hle⟩ ↦ ⟨q', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq'⟩, hle⟩)
  have hq' : q' ∈ P qstar := (Finset.mem_filter.mp hq'F).2
  have hCv := ((hC_cont qstar q').comp hproj).continuousAt.tendsto.comp hys
  have hCu := ((hC_cont qstar q').comp hproj).continuousAt.tendsto.comp hxs
  have hv_le : v xbar q' + (C (proj xbar) qstar q' - v xbar qstar) ≤ 0 :=
    lowerSemicontinuousOn_seq_ge (hv_lsc q') (g := fun p ↦ C (proj p) qstar q' - v p qstar)
      hys_S hxbar_S hys (hCv.sub hv_lim) (hfreq_q'.mono fun n hn ↦ by linarith)
  have hu_le : 0 ≤ u xbar q' + (C (proj xbar) qstar q' - u xbar qstar) :=
    upperSemicontinuousOn_seq_le (hu_usc q') (g := fun p ↦ C (proj p) qstar q' - u p qstar)
      hxs_S hxbar_S hxs (hCu.sub hu_lim)
      ((hsub_all.frequently).mono fun n hn ↦ by linarith [hn q' hq'])
  exact ⟨q', hq', by linarith, by linarith⟩

private lemma beta_setup {E : Type*} [NormedAddCommGroup E] (θ M δ_p : ℝ) (hθ : 0 < θ)
    (hM_nn : 0 ≤ M) (hδ_p : 0 < δ_p) (x₀ : E) :
    ∃ β > 0, β * ‖x₀‖ ^ 2 < θ / 2 ∧
      ∀ xbar : E, β * ‖xbar‖ ^ 2 ≤ 2 * M → 2 * β * ‖xbar‖ ≤ δ_p / 2 := by
  set β : ℝ := min (θ / (4 * (‖x₀‖ ^ 2 + 1))) (min 1 ((δ_p / 4) ^ 2 / (8 * (M + 1))))
  refine ⟨β, lt_min (by positivity) (lt_min one_pos (by positivity)), ?_, fun xbar hxbar ↦ ?_⟩
  · calc β * ‖x₀‖ ^ 2 ≤ (θ / (4 * (‖x₀‖ ^ 2 + 1))) * ‖x₀‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
      _ ≤ θ / 4 := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [sq_nonneg ‖x₀‖]
      _ < θ / 2 := by linarith
  · have hsq : (2 * β * ‖xbar‖) ^ 2 ≤ (δ_p / 2) ^ 2 := by
      have hβ_dp : β ≤ (δ_p / 4) ^ 2 / (8 * (M + 1)) := (min_le_right _ _).trans (min_le_right _ _)
      calc (2 * β * ‖xbar‖) ^ 2 = 4 * β * (β * ‖xbar‖ ^ 2) := by ring
        _ ≤ 4 * β * (2 * M) := mul_le_mul_of_nonneg_left hxbar (by positivity)
        _ ≤ 8 * (M + 1) * β := by nlinarith [show 0 ≤ β by positivity]
        _ ≤ 8 * (M + 1) * ((δ_p / 4) ^ 2 / (8 * (M + 1))) :=
            mul_le_mul_of_nonneg_left hβ_dp (by positivity)
        _ = (δ_p / 4) ^ 2 := mul_div_cancel₀ _ (by positivity)
        _ ≤ (δ_p / 2) ^ 2 := by nlinarith [hδ_p.le]
    exact le_of_sq_le_sq hsq (by positivity)

private lemma outside_ball_penalty_bound {E : Type*} [NormedAddCommGroup E] {β M : ℝ}
    (hβ : 0 < β) (hM_nn : 0 ≤ M) (x₀ x : E)
    (hx : x ∉ Metric.closedBall (0 : E) ((2 * M + 1) / β + 1 + ‖x₀‖ + 1)) : 2 * M + 1 < β * ‖x‖ ^
      2 := by
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
  have hgt1 : 1 < ‖x‖ := by linarith [show 0 ≤ (2 * M + 1) / β by positivity, norm_nonneg x₀]
  have hsq : (2 * M + 1) / β < ‖x‖ ^ 2 := by
    calc (2 * M + 1) / β < ‖x‖ := by linarith [norm_nonneg x₀]
      _ ≤ ‖x‖ * ‖x‖ := le_mul_of_one_le_right (norm_nonneg x) hgt1.le
      _ = ‖x‖ ^ 2 := (sq ‖x‖).symm
  exact (div_lt_iff₀' hβ).mp hsq

private lemma diff_norm_eventually_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {β r_err : ℝ} (hβ : 0 < β) (hr_err : 0 < r_err) {xs : ℕ → E} {xbar : E}
    (hxs : Tendsto xs atTop (𝓝 xbar)) :
    ∀ᶠ n in atTop, ‖(2 * β) • xs n + (2 : ℝ) • (xs n - xbar)‖ ≤ 2 * β * ‖xbar‖ + r_err := by
  have hlim_norm : Tendsto (fun n ↦ ‖(2 * β) • xs n + (2 : ℝ) • (xs n - xbar)‖) atTop
      (𝓝 (‖(2 * β) • xbar + (2 : ℝ) • (xbar - xbar)‖)) :=
    (((continuous_const.smul continuous_id).add
      (continuous_const.smul (continuous_id.sub
        continuous_const))).norm).continuousAt.tendsto.comp hxs
  have heq_lim : ‖(2 * β) • xbar + (2 : ℝ) • (xbar - xbar)‖ = 2 * β * ‖xbar‖ := by
    simp [norm_smul, abs_of_pos hβ]
  rw [heq_lim] at hlim_norm; exact hlim_norm.eventually (Iic_mem_nhds (by linarith))

private lemma hamiltonian_error_le {E Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : E → Q → E → ℝ} {L_f : ℝ} {ω_H ω_p : ℝ → ℝ}
    (hH_x : ∀ x y q p, |H x q p - H y q p| ≤ L_f * ‖x - y‖ * ‖p‖ + ω_H ‖x - y‖)
    (hH_p : ∀ x q p₁ p₂, |H x q p₁ - H x q p₂| ≤ ω_p ‖p₁ - p₂‖)
    (x y xbar : E) (qstar : Q) (pv : E) (β w ε : ℝ)
    (hnorm : ‖y - x‖ * ‖pv‖ ≤ w) (hLf_w : |L_f| * w < ε / 4)
    (hωH : ω_H ‖y - x‖ < ε / 4) (hωp : ω_p ‖(2 * β) • x + (2 : ℝ) • (x - xbar)‖ < ε) :
    H y qstar pv - H x qstar (pv + (2 * β) • x + (2 : ℝ) • (x - xbar)) < ε / 4 + ε / 4 + ε := by
  set pu : E := pv + (2 * β) • x + (2 : ℝ) • (x - xbar)
  have hH1 := (abs_le.mp (hH_x y x qstar pv)).2; have hH2 := (abs_le.mp (hH_p x qstar pv pu)).2
  have hLf_bd : L_f * ‖y - x‖ * ‖pv‖ ≤ |L_f| * w := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hnorm (abs_nonneg L_f)).trans'
      (mul_le_mul_of_nonneg_right (le_abs_self L_f) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  have hpu_pv : ‖pv - pu‖ = ‖(2 * β) • x + (2 : ℝ) • (x - xbar)‖ := by
    have : pv - pu = -((2 * β) • x + (2 : ℝ) • (x - xbar)) := by dsimp only [pu]; abel
    rw [this, norm_neg]
  rw [hpu_pv] at hH2; linarith

private lemma contDiffAt_statTestU {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c α β : ℝ) (y₀ x₀ xbar : E) :
    ContDiffAt ℝ 1 (fun x : E ↦ c + (α / 2) * (‖x - y₀‖ ^ 2 - ‖x₀ - y₀‖ ^ 2) +
        β * (‖x‖ ^ 2 - ‖x₀‖ ^ 2) + (‖x - xbar‖ ^ 2 - ‖x₀ - xbar‖ ^ 2)) x₀ :=
  (((contDiff_const.add (contDiff_const.mul
    (((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).sub contDiff_const))).add
    (contDiff_const.mul ((contDiff_norm_sq ℝ).sub contDiff_const))).add
    (((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).sub
      contDiff_const)).contDiffAt.of_le le_top

private lemma gradient_statTestU {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (c α β : ℝ) (y₀ x₀ xbar : E) :
    gradient (fun x : E ↦ c + (α / 2) * (‖x - y₀‖ ^ 2 - ‖x₀ - y₀‖ ^ 2) +
        β * (‖x‖ ^ 2 - ‖x₀‖ ^ 2) + (‖x - xbar‖ ^ 2 - ‖x₀ - xbar‖ ^ 2)) x₀ =
      α • (x₀ - y₀) + (2 * β) • x₀ + (2 : ℝ) • (x₀ - xbar) := by
  have hg1 := TauCeti.hasGradientAt_norm_sq_sub y₀ x₀
  have hg2 : HasGradientAt (fun x : E ↦ ‖x‖ ^ 2) ((2 : ℝ) • x₀) x₀ := by
    simpa only [sub_zero] using TauCeti.hasGradientAt_norm_sq_sub (0 : E) x₀
  have hg3 := TauCeti.hasGradientAt_norm_sq_sub xbar x₀
  have hf123 : HasFDerivAt (fun x : E ↦ c + (α / 2) * (‖x - y₀‖ ^ 2 - ‖x₀ - y₀‖ ^ 2) +
      β * (‖x‖ ^ 2 - ‖x₀‖ ^ 2) + (‖x - xbar‖ ^ 2 - ‖x₀ - xbar‖ ^ 2))
      ((α / 2) • fderiv ℝ (fun x ↦ ‖x - y₀‖ ^ 2) x₀ + β • fderiv ℝ (fun x ↦ ‖x‖ ^ 2) x₀ +
        fderiv ℝ (fun x ↦ ‖x - xbar‖ ^ 2) x₀) x₀ :=
    ((((hg1.differentiableAt.hasFDerivAt.sub_const _).const_mul (α / 2)).const_add c).add
      ((hg2.differentiableAt.hasFDerivAt.sub_const _).const_mul β)).add
      (hg3.differentiableAt.hasFDerivAt.sub_const _)
  have e1 : (toDual ℝ E).symm (fderiv ℝ (fun x ↦ ‖x - y₀‖ ^ 2) x₀) = (2 : ℝ) • (x₀ - y₀) :=
    hg1.gradient
  have e2 : (toDual ℝ E).symm (fderiv ℝ (fun x ↦ ‖x‖ ^ 2) x₀) = (2 : ℝ) • x₀ := hg2.gradient
  have e3 : (toDual ℝ E).symm (fderiv ℝ (fun x ↦ ‖x - xbar‖ ^ 2) x₀) = (2 : ℝ) • (x₀ - xbar) :=
    hg3.gradient
  rw [gradient, hf123.fderiv, map_add, map_add, map_smul, map_smul, e1, e2, e3, smul_smul,
    smul_smul, show (α / 2) * 2 = α by ring, show β * 2 = 2 * β by ring]

private lemma contDiffAt_statTestV {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c α : ℝ) (x₀ y₀ : E) :
    ContDiffAt ℝ 1 (fun y : E ↦ c - (α / 2) * (‖x₀ - y‖ ^ 2 - ‖x₀ - y₀‖ ^ 2)) y₀ :=
  (contDiff_const.sub (contDiff_const.mul
    (((contDiff_norm_sq ℝ).comp (contDiff_const.sub contDiff_id)).sub
      contDiff_const))).contDiffAt.of_le le_top

private lemma gradient_statTestV {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (c α : ℝ) (x₀ y₀ : E) :
    gradient (fun y : E ↦ c - (α / 2) * (‖x₀ - y‖ ^ 2 - ‖x₀ - y₀‖ ^ 2)) y₀ = α • (x₀ - y₀) := by
  have heq : (fun y : E ↦ c - (α / 2) * (‖x₀ - y‖ ^ 2 - ‖x₀ - y₀‖ ^ 2)) =
      fun y ↦ c - (α / 2) * (‖y - x₀‖ ^ 2 - ‖y₀ - x₀‖ ^ 2) := by
    ext y; rw [norm_sub_rev x₀ y, norm_sub_rev x₀ y₀]
  rw [heq]; have hg1 := TauCeti.hasGradientAt_norm_sq_sub x₀ y₀
  have hf : HasFDerivAt (fun y : E ↦ c - (α / 2) * (‖y - x₀‖ ^ 2 - ‖y₀ - x₀‖ ^ 2))
      (-((α / 2) • fderiv ℝ (fun y ↦ ‖y - x₀‖ ^ 2) y₀)) y₀ :=
    ((hg1.differentiableAt.hasFDerivAt.sub_const _).const_mul (α / 2)).const_sub c
  have e1 : (toDual ℝ E).symm (fderiv ℝ (fun y ↦ ‖y - x₀‖ ^ 2) y₀) = (2 : ℝ) • (y₀ - x₀) :=
    hg1.gradient
  rw [gradient, hf.fderiv, map_neg, map_smul, e1, smul_smul, show (α / 2) * 2 = α by ring,
    ← smul_neg, neg_sub]

end Helpers


/-! ### Section 3: Evolutionary (Backward and Forward) Hybrid HJB–QVI Comparison -/

section EvolutionaryHelpers

private lemma contDiffAt_evoTestU {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c α β η t₀ s₀ tbar : ℝ) (y₀ x₀ xbar : E) :
    ContDiffAt ℝ 1 (Function.uncurry fun t (x : E) ↦
      c + (α / 2) * (((t - s₀) ^ 2 - (t₀ - s₀) ^ 2) + (‖x - y₀‖ ^ 2 - ‖x₀ - y₀‖ ^ 2)) +
        β * (‖x‖ ^ 2 - ‖x₀‖ ^ 2) + η * (t₀ - t) +
        ((t - tbar) ^ 2 - (t₀ - tbar) ^ 2) + (‖x - xbar‖ ^ 2 - ‖x₀ - xbar‖ ^ 2)) (t₀, x₀) :=
  (((((contDiff_const.add (contDiff_const.mul
    ((((contDiff_fst.sub contDiff_const).pow 2).sub contDiff_const).add
      (((contDiff_norm_sq ℝ).comp (contDiff_snd.sub contDiff_const)).sub contDiff_const)))).add
    (contDiff_const.mul (((contDiff_norm_sq ℝ).comp contDiff_snd).sub contDiff_const))).add
    (contDiff_const.mul (contDiff_const.sub contDiff_fst))).add
    (((contDiff_fst.sub contDiff_const).pow 2).sub contDiff_const)).add
    (((contDiff_norm_sq ℝ).comp (contDiff_snd.sub contDiff_const)).sub
      contDiff_const)).contDiffAt.of_le le_top

private lemma deriv_evoTestU {E : Type*} [NormedAddCommGroup E]
    (c α β η t₀ s₀ tbar : ℝ) (y₀ x₀ xbar : E) :
    deriv (fun t : ℝ ↦
        c + (α / 2) * (((t - s₀) ^ 2 - (t₀ - s₀) ^ 2) + (‖x₀ - y₀‖ ^ 2 - ‖x₀ - y₀‖ ^ 2)) +
          β * (‖x₀‖ ^ 2 - ‖x₀‖ ^ 2) + η * (t₀ - t) +
          ((t - tbar) ^ 2 - (t₀ - tbar) ^ 2) + (‖x₀ - xbar‖ ^ 2 - ‖x₀ - xbar‖ ^ 2)) t₀ =
      α * (t₀ - s₀) - η + 2 * (t₀ - tbar) := by
  have hd1 := (((hasDerivAt_id t₀).sub_const s₀).pow 2).sub_const ((t₀ - s₀) ^ 2)
  have hd2 := (hasDerivAt_id t₀).const_sub t₀
  have hd3 := (((hasDerivAt_id t₀).sub_const tbar).pow 2).sub_const ((t₀ - tbar) ^ 2)
  have h1 := ((hd1.add_const (‖x₀ - y₀‖ ^ 2 - ‖x₀ - y₀‖ ^ 2)).const_mul (α / 2)).const_add c
  have h2 := (h1.add_const (β * (‖x₀‖ ^ 2 - ‖x₀‖ ^ 2))).add (hd2.const_mul η)
  exact ((h2.add hd3).add_const (‖x₀ - xbar‖ ^ 2 - ‖x₀ - xbar‖ ^ 2)).deriv.trans (by simp; ring)

private lemma gradient_evoTestU {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (c α β η t₀ s₀ tbar : ℝ) (y₀ x₀ xbar : E) :
    gradient (fun x : E ↦
        c + (α / 2) * (((t₀ - s₀) ^ 2 - (t₀ - s₀) ^ 2) + (‖x - y₀‖ ^ 2 - ‖x₀ - y₀‖ ^ 2)) +
          β * (‖x‖ ^ 2 - ‖x₀‖ ^ 2) + η * (t₀ - t₀) +
          ((t₀ - tbar) ^ 2 - (t₀ - tbar) ^ 2) + (‖x - xbar‖ ^ 2 - ‖x₀ - xbar‖ ^ 2)) x₀ =
      α • (x₀ - y₀) + (2 * β) • x₀ + (2 : ℝ) • (x₀ - xbar) := by
  have heq : (fun x : E ↦
      c + (α / 2) * (((t₀ - s₀) ^ 2 - (t₀ - s₀) ^ 2) + (‖x - y₀‖ ^ 2 - ‖x₀ - y₀‖ ^ 2)) +
        β * (‖x‖ ^ 2 - ‖x₀‖ ^ 2) + η * (t₀ - t₀) +
        ((t₀ - tbar) ^ 2 - (t₀ - tbar) ^ 2) + (‖x - xbar‖ ^ 2 - ‖x₀ - xbar‖ ^ 2)) =
      fun x : E ↦ c + (α / 2) * (‖x - y₀‖ ^ 2 - ‖x₀ - y₀‖ ^ 2) +
        β * (‖x‖ ^ 2 - ‖x₀‖ ^ 2) + (‖x - xbar‖ ^ 2 - ‖x₀ - xbar‖ ^ 2) := by ext x; ring
  rw [heq]; exact gradient_statTestU c α β y₀ x₀ xbar

private lemma contDiffAt_evoTestV {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c α t₀ s₀ : ℝ) (x₀ y₀ : E) :
    ContDiffAt ℝ 1 (Function.uncurry fun s (y : E) ↦
      c - (α / 2) * (((t₀ - s) ^ 2 - (t₀ - s₀) ^ 2) + (‖x₀ - y‖ ^ 2 - ‖x₀ - y₀‖ ^ 2))) (s₀, y₀) :=
  (contDiff_const.sub (contDiff_const.mul
    ((((contDiff_const.sub contDiff_fst).pow 2).sub contDiff_const).add
      (((contDiff_norm_sq ℝ).comp (contDiff_const.sub contDiff_snd)).sub
        contDiff_const)))).contDiffAt.of_le le_top

private lemma deriv_evoTestV {E : Type*} [NormedAddCommGroup E]
    (c α t₀ s₀ : ℝ) (x₀ y₀ : E) :
    deriv (fun s : ℝ ↦
        c - (α / 2) * (((t₀ - s) ^ 2 - (t₀ - s₀) ^ 2) + (‖x₀ - y₀‖ ^ 2 - ‖x₀ - y₀‖ ^ 2))) s₀ =
      α * (t₀ - s₀) := by
  have hsq := (((hasDerivAt_id s₀).const_sub t₀).pow 2).sub_const ((t₀ - s₀) ^ 2)
  exact ((hsq.add_const (‖x₀ - y₀‖ ^ 2 - ‖x₀ - y₀‖ ^ 2)).const_mul (α / 2)).const_sub c
    |>.deriv.trans (by simp; ring)

private lemma gradient_evoTestV {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (c α t₀ s₀ : ℝ) (x₀ y₀ : E) :
    gradient (fun y : E ↦
        c - (α / 2) * (((t₀ - s₀) ^ 2 - (t₀ - s₀) ^ 2) + (‖x₀ - y‖ ^ 2 - ‖x₀ - y₀‖ ^ 2))) y₀ =
      α • (x₀ - y₀) := by
  have heq : (fun y : E ↦
      c - (α / 2) * (((t₀ - s₀) ^ 2 - (t₀ - s₀) ^ 2) + (‖x₀ - y‖ ^ 2 - ‖x₀ - y₀‖ ^ 2))) =
      fun y ↦ c - (α / 2) * (‖x₀ - y‖ ^ 2 - ‖x₀ - y₀‖ ^ 2) := by ext y; ring
  rw [heq]; exact gradient_statTestV c α x₀ y₀

end EvolutionaryHelpers

section EvolutionaryComparison

private lemma evo_doubling_dichotomy {E Q : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E] [Finite Q]
    {H : E → Q → E → ℝ} {P : Q → Set Q} {C : E → Q → Q → ℝ} {lam T : ℝ} {Ω : Q → Set E}
    {u v : ℝ → E → Q → ℝ} (hlam : 0 ≤ lam) (hΩ : ∀ q, IsOpen (Ω q)) {L_f : ℝ} {ω_H ω_p : ℝ → ℝ}
    (hH_x : ∀ x y q p, |H x q p - H y q p| ≤ L_f * ‖x - y‖ * ‖p‖ + ω_H ‖x - y‖)
    (hω_H : Tendsto ω_H (𝓝[≥] 0) (𝓝 0)) (hH_p : ∀ x q p₁ p₂, |H x q p₁ - H x q p₂| ≤ ω_p ‖p₁ - p₂‖)
    (hC_cont : ∀ q q', Continuous (fun x ↦ C x q q'))
    (hu_sub : IsEvoHybridQVISubsolOn H P C lam (Set.Ico 0 T) Ω u)
    (hv_sup : IsEvoHybridQVISupersolOn H P C lam (Set.Ico 0 T) Ω v)
    (hu_usc : ∀ q, UpperSemicontinuousOn (Function.uncurry fun t x ↦ u t x q)
      (Set.Icc 0 T ×ˢ Set.univ))
    (hv_lsc : ∀ q, LowerSemicontinuousOn (Function.uncurry fun t x ↦ v t x q)
      (Set.Icc 0 T ×ˢ Set.univ))
    {M : ℝ} (hbd : ∀ q, ∀ t ∈ Set.Icc 0 T, ∀ x, |u t x q| ≤ M ∧ |v t x q| ≤ M)
    (hbc_x : ∀ q, ∀ t ∈ Set.Ico 0 T, ∀ x ∉ Ω q, u t x q ≤ v t x q) (hbc_T : ∀ q x, u T x q ≤ v T
      x q)
    {β η : ℝ} (hβ : 0 < β) (hη : 0 < η) {tbar : ℝ} (htbar : tbar ∈ Set.Icc 0 T) {xbar : E}
    {qstar : Q} (hmax : ∀ q, ∀ t ∈ Set.Icc 0 T, ∀ x,
      u t x q - v t x q - β * ‖x‖ ^ 2 - η * (T - t) ≤
        u tbar xbar qstar - v tbar xbar qstar - β * ‖xbar‖ ^ 2 - η * (T - tbar))
    (hM_pos : 0 < u tbar xbar qstar - v tbar xbar qstar - β * ‖xbar‖ ^ 2 - η * (T - tbar))
    {ε r_err : ℝ} (hε : 0 < ε) (hr_err : 0 < r_err)
    (hβ_small : ∀ r : ℝ, 0 ≤ r → r ≤ 2 * β * ‖xbar‖ + r_err → ω_p r < ε) :
    (∃ q' ∈ P qstar, v tbar xbar q' + C xbar qstar q' ≤ v tbar xbar qstar ∧
      u tbar xbar qstar ≤ u tbar xbar q' + C xbar qstar q') ∨ η ≤ 2 * ε := by
  have htbar_lt : tbar < T := by
    rcases eq_or_lt_of_le htbar.2 with rfl | hlt
    · linarith [hbc_T qstar xbar, show 0 ≤ β * ‖xbar‖ ^ 2 by positivity]
    · exact hlt
  have hxbar_mem : xbar ∈ Ω qstar := by
    by_contra hnot
    linarith [hbc_x qstar tbar ⟨htbar.1, htbar_lt⟩ xbar hnot,
      show 0 ≤ β * ‖xbar‖ ^ 2 by positivity, mul_nonneg hη.le (sub_nonneg.mpr htbar.2)]
  have hM_nn : 0 ≤ M := (abs_nonneg (u tbar xbar qstar)).trans (hbd qstar tbar htbar xbar).1
  set R₂ : ℝ := ‖xbar‖ + 6 * M + 3
  have hxbar_R₂ : xbar ∈ Metric.closedBall (0 : E) R₂ := by
    rw [Metric.mem_closedBall, dist_zero_right]; linarith [norm_nonneg xbar]
  let S : Set (ℝ × E) := Set.Icc 0 T ×ˢ Set.univ
  let K : Set (ℝ × E) := Set.Icc 0 T ×ˢ Metric.closedBall (0 : E) R₂
  have hK_comp : IsCompact K := isCompact_Icc.prod (isCompact_closedBall 0 R₂)
  have hbar_K : (tbar, xbar) ∈ K := ⟨htbar, hxbar_R₂⟩
  have hstep : ∀ n : ℕ, ∃ (p q : ℝ × E), p ∈ K ∧ q ∈ K ∧
      u tbar xbar qstar - v tbar xbar qstar - β * ‖xbar‖ ^ 2 - η * (T - tbar) ≤
        u p.1 p.2 qstar - v q.1 q.2 qstar -
          (((n : ℝ) + 1) / 2) * ((p.1 - q.1) ^ 2 + ‖p.2 - q.2‖ ^ 2) -
          β * ‖p.2‖ ^ 2 - η * (T - p.1) - ((p.1 - tbar) ^ 2 + ‖p.2 - xbar‖ ^ 2) ∧
      ∀ p' q' : ℝ × E, p' ∈ S → q' ∈ S →
        u p'.1 p'.2 qstar - v q'.1 q'.2 qstar -
            (((n : ℝ) + 1) / 2) * ((p'.1 - q'.1) ^ 2 + ‖p'.2 - q'.2‖ ^ 2) -
            β * ‖p'.2‖ ^ 2 - η * (T - p'.1) - ((p'.1 - tbar) ^ 2 + ‖p'.2 - xbar‖ ^ 2) ≤
          u p.1 p.2 qstar - v q.1 q.2 qstar -
            (((n : ℝ) + 1) / 2) * ((p.1 - q.1) ^ 2 + ‖p.2 - q.2‖ ^ 2) -
            β * ‖p.2‖ ^ 2 - η * (T - p.1) - ((p.1 - tbar) ^ 2 + ‖p.2 - xbar‖ ^ 2) := by
    intro n; set α : ℝ := (n : ℝ) + 1
    let Ψ : (ℝ × E) × (ℝ × E) → ℝ := fun z ↦
      u z.1.1 z.1.2 qstar - v z.2.1 z.2.2 qstar -
        ((α / 2) * ((z.1.1 - z.2.1) ^ 2 + ‖z.1.2 - z.2.2‖ ^ 2) +
          β * ‖z.1.2‖ ^ 2 + η * (T - z.1.1) + ((z.1.1 - tbar) ^ 2 + ‖z.1.2 - xbar‖ ^ 2))
    have hΨ_usc : UpperSemicontinuousOn Ψ (K ×ˢ K) := by
      have hmaps1 : MapsTo Prod.fst (K ×ˢ K) S := fun z hz ↦ ⟨hz.1.1, Set.mem_univ _⟩
      have hmaps2 : MapsTo Prod.snd (K ×ˢ K) S := fun z hz ↦ ⟨hz.2.1, Set.mem_univ _⟩
      have h1 : UpperSemicontinuousOn (fun z : (ℝ × E) × (ℝ × E) ↦ u z.1.1 z.1.2 qstar) (K ×ˢ K) :=
        (hu_usc qstar).comp continuous_fst.continuousOn hmaps1
      have h2 : UpperSemicontinuousOn (fun z : (ℝ × E) × (ℝ × E) ↦ -v z.2.1 z.2.2 qstar) (K ×ˢ K) :=
        (hv_lsc qstar).neg.comp continuous_snd.continuousOn hmaps2
      have h3 : ContinuousOn (fun z : (ℝ × E) × (ℝ × E) ↦
          -((α / 2) * ((z.1.1 - z.2.1) ^ 2 + ‖z.1.2 - z.2.2‖ ^ 2) +
            β * ‖z.1.2‖ ^ 2 + η * (T - z.1.1) + ((z.1.1 - tbar) ^ 2 + ‖z.1.2 - xbar‖ ^ 2)))
          (K ×ˢ K) := by fun_prop
      have hsum := (h1.add h2).add h3.upperSemicontinuousOn
      intro z hz a ha
      simpa only [Ψ, sub_eq_add_neg, add_assoc] using
        hsum z hz a (by simpa only [Ψ, sub_eq_add_neg, add_assoc] using ha)
    have hKne : (K ×ˢ K).Nonempty := ⟨((tbar, xbar), (tbar, xbar)), ⟨hbar_K, hbar_K⟩⟩
    obtain ⟨⟨p, q⟩, hpqK, hmax_pq⟩ := hΨ_usc.exists_isMaxOn hKne (hK_comp.prod hK_comp)
    have h00 : Ψ ((tbar, xbar), (tbar, xbar)) =
        u tbar xbar qstar - v tbar xbar qstar - β * ‖xbar‖ ^ 2 - η * (T - tbar) := by
      simp only [Ψ, sub_self, zero_pow (by norm_num : 2 ≠ 0), norm_zero, add_zero, mul_zero]; ring
    have hmax0 : Ψ ((tbar, xbar), (tbar, xbar)) ≤ Ψ (p, q) := hmax_pq ⟨hbar_K, hbar_K⟩
    have hΨ0 : 0 ≤ Ψ (p, q) := by linarith
    have hΨ_eq : ∀ z : (ℝ × E) × (ℝ × E), Ψ z = u z.1.1 z.1.2 qstar - v z.2.1 z.2.2 qstar -
        (α / 2) * ((z.1.1 - z.2.1) ^ 2 + ‖z.1.2 - z.2.2‖ ^ 2) -
        β * ‖z.1.2‖ ^ 2 - η * (T - z.1.1) - ((z.1.1 - tbar) ^ 2 + ‖z.1.2 - xbar‖ ^ 2) :=
      fun z ↦ by dsimp only [Ψ]; ring
    refine ⟨p, q, hpqK.1, hpqK.2, by rw [← hΨ_eq (p, q), ← h00]; exact hmax0,
      fun p' q' hp'S hq'S ↦ ?_⟩
    rw [← hΨ_eq (p', q'), ← hΨ_eq (p, q)]
    by_cases hmem : (p', q') ∈ K ×ˢ K
    · exact hmax_pq hmem
    · have hle0 : Ψ (p', q') ≤ 0 := by
        have hb1 := (abs_le.mp (hbd qstar p'.1 hp'S.1 p'.2).1).2
        have hb2 := (abs_le.mp (hbd qstar q'.1 hq'S.1 q'.2).2).1
        have h1 : 0 ≤ (α / 2) * ((p'.1 - q'.1) ^ 2 + ‖p'.2 - q'.2‖ ^ 2) := by positivity
        have h2 : 0 ≤ β * ‖p'.2‖ ^ 2 := by positivity
        have h3 : 0 ≤ η * (T - p'.1) := mul_nonneg hη.le (sub_nonneg.mpr hp'S.1.2)
        have h4 : 0 ≤ (p'.1 - tbar) ^ 2 := sq_nonneg _
        have _h5 : 0 ≤ ‖p'.2 - xbar‖ ^ 2 := sq_nonneg _
        by_contra! hpos
        have hx' : ‖p'.2 - xbar‖ ^ 2 ≤ 2 * M := by dsimp only [Ψ] at hpos; linarith
        have hxy' : (α / 2) * ‖p'.2 - q'.2‖ ^ 2 ≤ 2 * M := by
          dsimp only [Ψ] at hpos;
          nlinarith [sq_nonneg (p'.1 - q'.1), show (0 : ℝ) < α / 2 by positivity]
        have hball := doubling_ball_membership M α hM_nn
          (by dsimp only [α]; linarith [Nat.cast_nonneg (α := ℝ) n]) xbar p'.2 q'.2 hx' hxy'
        exact hmem ⟨⟨hp'S.1, hball.1⟩, ⟨hq'S.1, hball.2⟩⟩
      exact hle0.trans hΨ0
  choose pSeq qSeq hpK hqK hMle hglob using hstep
  have hxy_sq_bound : ∀ n : ℕ,
      (((n : ℝ) + 1) / 2) * ((pSeq n).1 - (qSeq n).1) ^ 2 +
        (((n : ℝ) + 1) / 2) * ‖(pSeq n).2 - (qSeq n).2‖ ^ 2 ≤ 2 * M := fun n ↦ by
    have hb1 := (abs_le.mp (hbd qstar (pSeq n).1 (hpK n).1 (pSeq n).2).1).2
    have hb2 := (abs_le.mp (hbd qstar (qSeq n).1 (hqK n).1 (qSeq n).2).2).1
    have hnn1 : 0 ≤ β * ‖(pSeq n).2‖ ^ 2 := by positivity
    have hnn2 : 0 ≤ η * (T - (pSeq n).1) := mul_nonneg hη.le (sub_nonneg.mpr (hpK n).1.2)
    have hnn3 : 0 ≤ ((pSeq n).1 - tbar) ^ 2 + ‖(pSeq n).2 - xbar‖ ^ 2 := by positivity
    linarith [hMle n]
  have hpq_dist_lim := tendsto_dist_zero_of_weighted_sq pSeq qSeq M fun n ↦ by
    rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm]
    have hle : max |(pSeq n).1 - (qSeq n).1| ‖(pSeq n).2 - (qSeq n).2‖ ^ 2 ≤
        ((pSeq n).1 - (qSeq n).1) ^ 2 + ‖(pSeq n).2 - (qSeq n).2‖ ^ 2 := by
      rcases le_total |(pSeq n).1 - (qSeq n).1| ‖(pSeq n).2 - (qSeq n).2‖ with h | h
      · rw [max_eq_right h]; linarith [sq_nonneg ((pSeq n).1 - (qSeq n).1)]
      · rw [max_eq_left h, sq_abs]; linarith [sq_nonneg ‖(pSeq n).2 - (qSeq n).2‖]
    have hαnn : (0 : ℝ) ≤ ((n : ℝ) + 1) / 2 := by positivity
    calc (((n : ℝ) + 1) / 2) * max |(pSeq n).1 - (qSeq n).1| ‖(pSeq n).2 - (qSeq n).2‖ ^ 2 ≤
          (((n : ℝ) + 1) / 2) * (((pSeq n).1 - (qSeq n).1) ^ 2 + ‖(pSeq n).2 - (qSeq n).2‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hle hαnn
      _ ≤ 2 * M := by linarith [hxy_sq_bound n]
  let pen : ℝ × E → ℝ := fun p ↦ β * ‖p.2‖ ^ 2 + η * (T - p.1)
  have hp_lim : Tendsto pSeq atTop (𝓝 (tbar, xbar)) :=
    tendsto_doubling_center S hK_comp (fun p hp ↦ ⟨hp.1, Set.mem_univ _⟩)
      (hu_usc qstar) (hv_lsc qstar) (by fun_prop : ContinuousOn pen S)
      hpK (fun n ↦ ⟨(hqK n).1, Set.mem_univ _⟩) ⟨htbar, Set.mem_univ _⟩ hpq_dist_lim
      (fun p hp ↦ by dsimp only [pen, Function.uncurry]; linarith [hmax qstar p.1 hp.1 p.2])
      (fun n ↦ by
        have hnn : 0 ≤ (((n : ℝ) + 1) / 2) * ((pSeq n).1 - (qSeq n).1) ^ 2 +
            (((n : ℝ) + 1) / 2) * ‖(pSeq n).2 - (qSeq n).2‖ ^ 2 := by positivity
        have hdist_le : dist (pSeq n) (tbar, xbar) ^ 2 ≤
            ((pSeq n).1 - tbar) ^ 2 + ‖(pSeq n).2 - xbar‖ ^ 2 := by
          rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm]
          rcases le_total |(pSeq n).1 - tbar| ‖(pSeq n).2 - xbar‖ with h | h
          · rw [max_eq_right h]; linarith [sq_nonneg ((pSeq n).1 - tbar)]
          · rw [max_eq_left h, sq_abs]; linarith [sq_nonneg ‖(pSeq n).2 - xbar‖]
        dsimp only [pen, Function.uncurry]; linarith [hMle n])
  have hq_lim := tendsto_partner_of_dist_zero hp_lim hpq_dist_lim
  obtain ⟨hrem_lim, hu_lim, hv_lim⟩ := tendsto_doubling_values
    (hu_usc qstar) (hv_lsc qstar) (by fun_prop : ContinuousOn pen S)
    (fun n ↦ ⟨(hpK n).1, Set.mem_univ _⟩) (fun n ↦ ⟨(hqK n).1, Set.mem_univ _⟩)
    ⟨htbar, Set.mem_univ _⟩ hp_lim hq_lim
    (fun n ↦ (((n : ℝ) + 1) / 2) * ((pSeq n).1 - (qSeq n).1) ^ 2 +
      (((n : ℝ) + 1) / 2) * ‖(pSeq n).2 - (qSeq n).2‖ ^ 2)
    (fun _ ↦ by positivity) (fun n ↦ by
      have hnn : 0 ≤ ((pSeq n).1 - tbar) ^ 2 + ‖(pSeq n).2 - xbar‖ ^ 2 := by positivity
      dsimp only [pen, Function.uncurry]; linarith [hMle n])
  dsimp only [Function.uncurry] at hu_lim hv_lim
  have hp_in : ∀ᶠ n in atTop, (pSeq n).1 ∈ Set.Ico 0 T ∧ (pSeq n).2 ∈ Ω qstar := by
    filter_upwards [(continuous_fst.continuousAt.tendsto.comp hp_lim).eventually
        (Iio_mem_nhds htbar_lt),
      (continuous_snd.continuousAt.tendsto.comp hp_lim).eventually
        ((hΩ qstar).mem_nhds hxbar_mem)] with n hlt hmem
    exact ⟨⟨(hpK n).1.1, hlt⟩, hmem⟩
  have hq_in : ∀ᶠ n in atTop, (qSeq n).1 ∈ Set.Ico 0 T ∧ (qSeq n).2 ∈ Ω qstar := by
    filter_upwards [(continuous_fst.continuousAt.tendsto.comp hq_lim).eventually
        (Iio_mem_nhds htbar_lt),
      (continuous_snd.continuousAt.tendsto.comp hq_lim).eventually
        ((hΩ qstar).mem_nhds hxbar_mem)] with n hlt hmem
    exact ⟨⟨(hqK n).1.1, hlt⟩, hmem⟩
  rw [isEvoHybridQVISubsolOn_iff] at hu_sub; rw [isEvoHybridQVISupersolOn_iff] at hv_sup
  have hsub_all : ∀ᶠ n in atTop,
      (∀ q' ∈ P qstar, u (pSeq n).1 (pSeq n).2 qstar ≤
          u (pSeq n).1 (pSeq n).2 q' + C (pSeq n).2 qstar q') ∧
        -(((n : ℝ) + 1) * ((pSeq n).1 - (qSeq n).1) - η + 2 * ((pSeq n).1 - tbar)) +
          lam * u (pSeq n).1 (pSeq n).2 qstar + H (pSeq n).2 qstar (((n : ℝ) + 1) •
            ((pSeq n).2 - (qSeq n).2) + (2 * β) • (pSeq n).2 + (2 : ℝ) • ((pSeq n).2 - xbar)) ≤ 0
              := by
    filter_upwards [hp_in] with n hpn; set α : ℝ := (n : ℝ) + 1
    let φu : ℝ → E → ℝ := fun t x ↦ u (pSeq n).1 (pSeq n).2 qstar +
        (α / 2) * (((t - (qSeq n).1) ^ 2 - ((pSeq n).1 - (qSeq n).1) ^ 2) +
          (‖x - (qSeq n).2‖ ^ 2 - ‖(pSeq n).2 - (qSeq n).2‖ ^ 2)) +
        β * (‖x‖ ^ 2 - ‖(pSeq n).2‖ ^ 2) + η * ((pSeq n).1 - t) +
        ((t - tbar) ^ 2 - ((pSeq n).1 - tbar) ^ 2) + (‖x - xbar‖ ^ 2 - ‖(pSeq n).2 - xbar‖ ^ 2)
    have htu : TouchesEvoFromAboveOn (Set.Ico 0 T) (Ω qstar) (fun t x ↦ u t x qstar)
        φu (pSeq n).1 (pSeq n).2 := by
      rw [touchesEvoFromAboveOn_iff]; refine ⟨hpn.1, hpn.2, by simp [φu], ?_⟩
      filter_upwards [self_mem_nhdsWithin] with p hp
      have := hglob n p (qSeq n) ⟨⟨hp.1.1, hp.1.2.le⟩, Set.mem_univ _⟩ ⟨(hqK n).1, Set.mem_univ _⟩
      dsimp only [φu]; linarith
    have hres := hu_sub qstar (pSeq n).1 (pSeq n).2 φu (contDiffAt_evoTestU _ α β η _ _ _ _ _ _) htu
    rwa [deriv_evoTestU _ α β η _ _ _ _ _ _, gradient_evoTestU _ α β η _ _ _ _ _ _] at hres
  have hsup_all : ∀ᶠ n in atTop,
      (∃ q' ∈ P qstar, v (qSeq n).1 (qSeq n).2 q' + C (qSeq n).2 qstar q' ≤
          v (qSeq n).1 (qSeq n).2 qstar) ∨ 0 ≤ -(((n : ℝ) + 1) * ((pSeq n).1 - (qSeq n).1)) +
          lam * v (qSeq n).1 (qSeq n).2 qstar +
          H (qSeq n).2 qstar (((n : ℝ) + 1) • ((pSeq n).2 - (qSeq n).2)) := by
    filter_upwards [hq_in] with n hqn; set α : ℝ := (n : ℝ) + 1
    let φv : ℝ → E → ℝ := fun s y ↦ v (qSeq n).1 (qSeq n).2 qstar -
        (α / 2) * ((((pSeq n).1 - s) ^ 2 - ((pSeq n).1 - (qSeq n).1) ^ 2) +
          (‖(pSeq n).2 - y‖ ^ 2 - ‖(pSeq n).2 - (qSeq n).2‖ ^ 2))
    have htv : TouchesEvoFromBelowOn (Set.Ico 0 T) (Ω qstar) (fun s y ↦ v s y qstar)
        φv (qSeq n).1 (qSeq n).2 := by
      rw [touchesEvoFromBelowOn_iff]; refine ⟨hqn.1, hqn.2, by simp [φv], ?_⟩
      filter_upwards [self_mem_nhdsWithin] with q hq
      have := hglob n (pSeq n) q ⟨(hpK n).1, Set.mem_univ _⟩ ⟨⟨hq.1.1, hq.1.2.le⟩, Set.mem_univ _⟩
      dsimp only [φv]; linarith
    have hres := hv_sup qstar (qSeq n).1 (qSeq n).2 φv (contDiffAt_evoTestV _ α _ _ _ _) htv
    rwa [deriv_evoTestV _ α _ _ _ _, gradient_evoTestV _ α _ _ _ _] at hres
  by_cases hsw : ∃ᶠ n in atTop, ∃ q' ∈ P qstar,
      v (qSeq n).1 (qSeq n).2 q' + C (qSeq n).2 qstar q' ≤ v (qSeq n).1 (qSeq n).2 qstar
  · exact Or.inl (switching_branch_limit (X := ℝ × E) (u := fun p q ↦ u p.1 p.2 q)
      (v := fun p q ↦ v p.1 p.2 q) S continuous_snd hC_cont hu_usc
      hv_lsc (fun n ↦ ⟨(hpK n).1, Set.mem_univ _⟩)
      (fun n ↦ ⟨(hqK n).1, Set.mem_univ _⟩) ⟨htbar, Set.mem_univ _⟩ hp_lim hq_lim
      hu_lim hv_lim (hsub_all.mono fun _ h ↦ h.1) hsw)
  · right; rw [Filter.not_frequently] at hsw
    obtain ⟨δ_H, hδ_H, hω_H_ev⟩ := eventually_Ici_modulus_lt hω_H (ε := ε / 4) (by positivity)
    have hx_lim := continuous_snd.continuousAt.tendsto.comp hp_lim
    have ht_lim := continuous_fst.continuousAt.tendsto.comp hp_lim
    have hxy_lim : Tendsto (fun n ↦ dist (pSeq n).2 (qSeq n).2) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpq_dist_lim
        (fun _ ↦ dist_nonneg) fun n ↦ by rw [Prod.dist_eq]; exact le_max_right _ _
    have hrem_ev : ∀ᶠ n : ℕ in atTop,
        |L_f| * (2 * ((((n : ℝ) + 1) / 2) * ((pSeq n).1 - (qSeq n).1) ^ 2 +
          (((n : ℝ) + 1) / 2) * ‖(pSeq n).2 - (qSeq n).2‖ ^ 2)) < ε / 4 := by
      have hmul :=
        (tendsto_const_nhds (x := |L_f|)).mul ((tendsto_const_nhds (x := (2 : ℝ))).mul hrem_lim)
      rw [mul_zero, mul_zero] at hmul; exact hmul.eventually (Iio_mem_nhds (by positivity))
    have hlam_ev : ∀ᶠ n : ℕ in atTop,
        lam * (u tbar xbar qstar - v tbar xbar qstar) - ε / 4 ≤
          lam * (u (pSeq n).1 (pSeq n).2 qstar - v (qSeq n).1 (qSeq n).2 qstar) :=
      ((tendsto_const_nhds (x :=
        lam)).mul (hu_lim.sub hv_lim)).eventually (Ici_mem_nhds (by linarith))
    have ht_ev : ∀ᶠ n : ℕ in atTop, 2 * ((pSeq n).1 - tbar) ≤ ε / 4 := by
      have hlim_t :=
        (tendsto_const_nhds (x := (2 : ℝ))).mul (ht_lim.sub (tendsto_const_nhds (x := tbar)))
      rw [sub_self, mul_zero] at hlim_t; exact hlim_t.eventually (Iic_mem_nhds (by positivity))
    obtain ⟨n, hsub_n, hsup_n, hnot_sw, hrem_n, hxy_n, hdiff_n, hlam_n, ht_n⟩ :=
      (hsub_all.and (hsup_all.and (hsw.and (hrem_ev.and ((hxy_lim.eventually
        (Iio_mem_nhds hδ_H)).and ((diff_norm_eventually_le hβ hr_err hx_lim).and
        (hlam_ev.and ht_ev))))))).exists
    rcases hsup_n with hsw_ex | hpde_v
    · exact (hnot_sw hsw_ex).elim
    · set pv : E := ((n : ℝ) + 1) • ((pSeq n).2 - (qSeq n).2)
      have hHerr := hamiltonian_error_le hH_x hH_p (pSeq n).2 (qSeq n).2 xbar qstar pv β
        (2 * ((((n : ℝ) + 1) / 2) * ((pSeq n).1 - (qSeq n).1) ^ 2 +
          (((n : ℝ) + 1) / 2) * ‖(pSeq n).2 - (qSeq n).2‖ ^ 2)) ε
        (by dsimp only [pv]; rw [norm_sub_rev (qSeq n).2 (pSeq n).2, norm_smul,
          Real.norm_of_nonneg (by positivity)]; nlinarith [sq_nonneg ((pSeq n).1 - (qSeq n).1)])
        hrem_n
        (by apply hω_H_ev _ (norm_nonneg _); rw [norm_sub_rev]; simpa [dist_eq_norm] using hxy_n)
        (hβ_small _ (norm_nonneg _) hdiff_n)
      have hlam_pos : 0 ≤ lam * (u tbar xbar qstar - v tbar xbar qstar) := mul_nonneg hlam
        (by linarith [show 0 ≤ β * ‖xbar‖ ^ 2 by positivity, mul_nonneg hη.le (sub_nonneg.mpr
          htbar.2)])
      linarith [hsub_n.2]

private lemma evo_comparison_core {E Q : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E] [Finite Q]
    {H : E → Q → E → ℝ} {P : Q → Set Q} {C : E → Q → Q → ℝ} {lam T : ℝ} {Ω : Q → Set E}
    {u v : ℝ → E → Q → ℝ} (hT : 0 < T) (hlam : 0 ≤ lam) (hΩ : ∀ q, IsOpen (Ω q))
    {L_f : ℝ} {ω_H ω_p : ℝ → ℝ}
    (hH_x : ∀ x y q p, |H x q p - H y q p| ≤ L_f * ‖x - y‖ * ‖p‖ + ω_H ‖x - y‖)
    (hω_H : Tendsto ω_H (𝓝[≥] 0) (𝓝 0)) (hH_p : ∀ x q p₁ p₂, |H x q p₁ - H x q p₂| ≤ ω_p ‖p₁ - p₂‖)
    (hω_p : Tendsto ω_p (𝓝[≥] 0) (𝓝 0)) (hC_cont : ∀ q q', Continuous (fun x ↦ C x q q'))
    (hu_sub : IsEvoHybridQVISubsolOn H P C lam (Set.Ico 0 T) Ω u)
    (hv_sup : IsEvoHybridQVISupersolOn H P C lam (Set.Ico 0 T) Ω v)
    (hu_usc : ∀ q, UpperSemicontinuousOn (Function.uncurry fun t x ↦ u t x q)
      (Set.Icc 0 T ×ˢ Set.univ))
    (hv_lsc : ∀ q, LowerSemicontinuousOn (Function.uncurry fun t x ↦ v t x q)
      (Set.Icc 0 T ×ˢ Set.univ))
    {M : ℝ} (hbd : ∀ q, ∀ t ∈ Set.Icc 0 T, ∀ x, |u t x q| ≤ M ∧ |v t x q| ≤ M)
    (hbc_x : ∀ q, ∀ t ∈ Set.Ico 0 T, ∀ x ∉ Ω q, u t x q ≤ v t x q) (hbc_T : ∀ q x, u T x q ≤ v T
      x q)
    (hchoice : ∀ (β η R : ℝ), 0 < β → 0 < η → 0 ≤ R →
      (∃ t ∈ Set.Icc 0 T, ∃ x ∈ Metric.closedBall (0 : E) R, ∃ q : Q,
        0 < u t x q - v t x q - β * ‖x‖ ^ 2 - η * (T - t)) →
      ∃ tbar ∈ Set.Icc 0 T, ∃ xbar ∈ Metric.closedBall (0 : E) R, ∃ qstar : Q,
        (∀ q, ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Metric.closedBall (0 : E) R,
          u t x q - v t x q - β * ‖x‖ ^ 2 - η * (T - t) ≤
            u tbar xbar qstar - v tbar xbar qstar - β * ‖xbar‖ ^ 2 - η * (T - tbar)) ∧
        (0 < u tbar xbar qstar - v tbar xbar qstar - β * ‖xbar‖ ^ 2 - η * (T - tbar)) ∧
        ¬ ∃ q' ∈ P qstar, v tbar xbar q' + C xbar qstar q' ≤ v tbar xbar qstar ∧
          u tbar xbar qstar ≤ u tbar xbar q' + C xbar qstar q') :
    ∀ q, ∀ t ∈ Set.Icc 0 T, ∀ x, u t x q ≤ v t x q := by
  by_contra! hnot; rcases hnot with ⟨q₀, t₀, ht₀, x₀, hgt⟩
  have hM_nn : 0 ≤ M := (abs_nonneg (u t₀ x₀ q₀)).trans (hbd q₀ t₀ ht₀ x₀).1
  set θ : ℝ := u t₀ x₀ q₀ - v t₀ x₀ q₀; have hθ : 0 < θ := sub_pos.mpr hgt
  set η : ℝ := θ / (4 * T); have hη : 0 < η := by positivity
  set ε : ℝ := η / 4
  obtain ⟨δ_p, hδ_p, hωp_ev⟩ := eventually_Ici_modulus_lt hω_p (ε := ε) (by positivity)
  obtain ⟨β, hβ, hβ_x₀, hβ_bd⟩ := beta_setup θ M δ_p hθ hM_nn hδ_p x₀
  have hη_t₀ : η * (T - t₀) ≤ θ / 4 := by
    calc η * (T - t₀) ≤ (θ / (4 * T)) * T := mul_le_mul_of_nonneg_left (by linarith [ht₀.1]) hη.le
      _ = θ / 4 := by field_simp [hT.ne']
  set R : ℝ := (2 * M + 1) / β + 1 + ‖x₀‖ + 1
  have hx₀R : x₀ ∈ Metric.closedBall (0 : E) R := by
    rw [Metric.mem_closedBall, dist_zero_right];
    linarith [norm_nonneg x₀, show 0 ≤ (2 * M + 1) / β by positivity]
  obtain ⟨tbar, htbar, xbar, _, qstar, hmaxK, hM_pos, hno_sw⟩ :=
    hchoice β η R hβ hη (by positivity)
      ⟨t₀, ht₀, x₀, hx₀R, q₀, by dsimp only [θ] at hβ_x₀ hη_t₀; linarith⟩
  have hglob : ∀ q, ∀ t ∈ Set.Icc 0 T, ∀ x,
      u t x q - v t x q - β * ‖x‖ ^ 2 - η * (T - t) ≤
        u tbar xbar qstar - v tbar xbar qstar - β * ‖xbar‖ ^ 2 - η * (T - tbar) := fun q t ht x ↦ by
    by_cases hxK : x ∈ Metric.closedBall (0 : E) R
    · exact hmaxK q t ht x hxK
    · have hβsq := outside_ball_penalty_bound hβ hM_nn x₀ x hxK
      have hb1 := (abs_le.mp (hbd q t ht x).1).2; have hb2 := (abs_le.mp (hbd q t ht x).2).1
      have hη_nn := mul_nonneg hη.le (sub_nonneg.mpr ht.2); linarith
  have hβ_xbar_sq : β * ‖xbar‖ ^ 2 ≤ 2 * M := by
    have hb1 := (abs_le.mp (hbd qstar tbar htbar xbar).1).2
    have hb2 := (abs_le.mp (hbd qstar tbar htbar xbar).2).1
    have hη_nn := mul_nonneg hη.le (sub_nonneg.mpr htbar.2); linarith
  rcases evo_doubling_dichotomy hlam hΩ hH_x hω_H hH_p hC_cont hu_sub hv_sup hu_usc hv_lsc
      hbd hbc_x hbc_T hβ hη htbar hglob hM_pos (by positivity : 0 < ε) (by positivity : 0 < δ_p / 4)
      (fun r hr0 hrle ↦ hωp_ev r hr0 (by linarith [hβ_bd xbar hβ_xbar_sq])) with hsw | hpde
  · exact hno_sw hsw
  · dsimp only [ε] at hpde; linarith

private lemma evo_Φ_usc {E Q : Type*} [NormedAddCommGroup E] {u v : ℝ → E → Q → ℝ} {T : ℝ}
    (hu_usc : ∀ q, UpperSemicontinuousOn (Function.uncurry fun t x ↦ u t x q)
      (Set.Icc 0 T ×ˢ Set.univ))
    (hv_lsc : ∀ q, LowerSemicontinuousOn (Function.uncurry fun t x ↦ v t x q)
      (Set.Icc 0 T ×ˢ Set.univ)) (β η R : ℝ) (q : Q) :
    UpperSemicontinuousOn
      (fun p : ℝ × E ↦ u p.1 p.2 q - v p.1 p.2 q - (β * ‖p.2‖ ^ 2 + η * (T - p.1)))
      (Set.Icc 0 T ×ˢ Metric.closedBall (0 : E) R) := by
  let K := Set.Icc 0 T ×ˢ Metric.closedBall (0 : E) R
  have hKS : K ⊆ Set.Icc 0 T ×ˢ Set.univ := fun p hp ↦ ⟨hp.1, Set.mem_univ _⟩
  have heq : (fun p : ℝ × E ↦ u p.1 p.2 q - v p.1 p.2 q - (β * ‖p.2‖ ^ 2 + η * (T - p.1))) =
      fun p ↦ (Function.uncurry fun t x ↦ u t x q) p + (-Function.uncurry (fun t x ↦ v t x q) p) +
        (-(β * ‖p.2‖ ^ 2 + η * (T - p.1))) := by ext ⟨t, x⟩; simp [Function.uncurry]; ring
  rw [heq]
  exact (((hu_usc q).mono hKS).add ((hv_lsc q).neg.mono hKS)).add
    (by fun_prop : ContinuousOn (fun p : ℝ × E ↦ -(β * ‖p.2‖ ^ 2 + η * (T - p.1)))
      K).upperSemicontinuousOn

/-- **Backward Evolutionary Hybrid HJB–QVI Comparison Principle (Positive Switching Cost)**
on `[0, T]`. -/
theorem evoHybridQVI_comparison_of_pos_cost {E Q : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E] [Finite Q]
    {H : E → Q → E → ℝ} {P : Q → Set Q} {C : E → Q → Q → ℝ} {lam T : ℝ} {Ω : Q → Set E}
    {u v : ℝ → E → Q → ℝ} (hT : 0 < T) (hlam : 0 ≤ lam) (hΩ : ∀ q, IsOpen (Ω q))
    {L_f : ℝ} {ω_H ω_p : ℝ → ℝ}
    (hH_x : ∀ x y q p, |H x q p - H y q p| ≤ L_f * ‖x - y‖ * ‖p‖ + ω_H ‖x - y‖)
    (hω_H : Tendsto ω_H (𝓝[≥] 0) (𝓝 0)) (hH_p : ∀ x q p₁ p₂, |H x q p₁ - H x q p₂| ≤ ω_p ‖p₁ - p₂‖)
    (hω_p : Tendsto ω_p (𝓝[≥] 0) (𝓝 0)) (hC_cont : ∀ q q', Continuous (fun x ↦ C x q q'))
    (hC_pos : ∀ x q, ∀ q' ∈ P q, 0 < C x q q')
    (hu_sub : IsEvoHybridQVISubsolOn H P C lam (Set.Ico 0 T) Ω u)
    (hv_sup : IsEvoHybridQVISupersolOn H P C lam (Set.Ico 0 T) Ω v)
    (hu_usc : ∀ q, UpperSemicontinuousOn (Function.uncurry fun t x ↦ u t x q) (Set.Icc 0 T ×ˢ
      Set.univ))
    (hv_lsc : ∀ q, LowerSemicontinuousOn (Function.uncurry fun t x ↦ v t x q) (Set.Icc 0 T ×ˢ
      Set.univ))
    {M : ℝ} (hbd : ∀ q, ∀ t ∈ Set.Icc 0 T, ∀ x, |u t x q| ≤ M ∧ |v t x q| ≤ M)
    (hbc_x : ∀ q, ∀ t ∈ Set.Ico 0 T, ∀ x ∉ Ω q, u t x q ≤ v t x q)
    (hbc_T : ∀ q x, u T x q ≤ v T x q) : ∀ q, ∀ t ∈ Set.Icc 0 T, ∀ x, u t x q ≤ v t x q := by
  by_cases hQ : Nonempty Q
  · refine evo_comparison_core hT hlam hΩ hH_x hω_H hH_p hω_p hC_cont hu_sub hv_sup
      hu_usc hv_lsc hbd hbc_x hbc_T fun β η R _ _ _ ⟨t₀, ht₀, x₀, hx₀R, q₀, hpos₀⟩ ↦ ?_
    let Φ : Q → ℝ × E → ℝ := fun q p ↦ u p.1 p.2 q - v p.1 p.2 q - (β * ‖p.2‖ ^ 2 + η * (T - p.1))
    obtain ⟨⟨tbar, xbar⟩, hbarK, qstar, hmaxK, hv_min⟩ :=
      choose_penalized_max_pos_cost (isCompact_Icc.prod (isCompact_closedBall 0 R))
        (isClosed_Icc.prod isClosed_closedBall) ⟨(t₀, x₀), ⟨ht₀, hx₀R⟩⟩
        (evo_Φ_usc hu_usc hv_lsc β η R) (fun q ↦ (hv_lsc q).mono fun p hp ↦ ⟨hp.1, Set.mem_univ _⟩)
    refine ⟨tbar, hbarK.1, xbar, hbarK.2, qstar,
      fun q t ht x hxR ↦ by have := hmaxK q (t, x) ⟨ht, hxR⟩; dsimp only [Φ] at this; linarith,
      by have : Φ q₀ (t₀, x₀) ≤ Φ qstar (tbar, xbar) := hmaxK q₀ (t₀, x₀) ⟨ht₀, hx₀R⟩
         dsimp only [Φ] at this; linarith, ?_⟩
    rintro ⟨q', hq', hv_le, hu_le⟩; have hC0 := hC_pos xbar qstar q' hq'
    have hΦ_eq : Φ q' (tbar, xbar) = Φ qstar (tbar, xbar) := le_antisymm (hmaxK q' _ hbarK)
      (by dsimp only [Φ]; linarith)
    have hv_min' := hv_min q' (tbar, xbar) hbarK hΦ_eq
    dsimp only [Function.uncurry] at hv_min'; linarith
  · intro q; exact (hQ ⟨q⟩).elim

/-- **Backward Evolutionary Hybrid HJB–QVI Comparison Principle (Acyclic Mode-Rank DAG)**
on `[0, T]`. -/
theorem evoHybridQVI_comparison_of_rank {E Q : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E] [Finite Q]
    {H : E → Q → E → ℝ} {P : Q → Set Q} {C : E → Q → Q → ℝ} {lam T : ℝ} {Ω : Q → Set E}
    {u v : ℝ → E → Q → ℝ} (hT : 0 < T) (hlam : 0 ≤ lam) (hΩ : ∀ q, IsOpen (Ω q))
    {L_f : ℝ} {ω_H ω_p : ℝ → ℝ}
    (hH_x : ∀ x y q p, |H x q p - H y q p| ≤ L_f * ‖x - y‖ * ‖p‖ + ω_H ‖x - y‖)
    (hω_H : Tendsto ω_H (𝓝[≥] 0) (𝓝 0)) (hH_p : ∀ x q p₁ p₂, |H x q p₁ - H x q p₂| ≤ ω_p ‖p₁ - p₂‖)
    (hω_p : Tendsto ω_p (𝓝[≥] 0) (𝓝 0)) (hC_cont : ∀ q q', Continuous (fun x ↦ C x q q'))
    (rk : Q → ℕ) (hrk : ∀ q, ∀ q' ∈ P q, rk q' < rk q)
    (hu_sub : IsEvoHybridQVISubsolOn H P C lam (Set.Ico 0 T) Ω u)
    (hv_sup : IsEvoHybridQVISupersolOn H P C lam (Set.Ico 0 T) Ω v)
    (hu_usc : ∀ q, UpperSemicontinuousOn (Function.uncurry fun t x ↦ u t x q) (Set.Icc 0 T ×ˢ
      Set.univ))
    (hv_lsc : ∀ q, LowerSemicontinuousOn (Function.uncurry fun t x ↦ v t x q) (Set.Icc 0 T ×ˢ
      Set.univ))
    {M : ℝ} (hbd : ∀ q, ∀ t ∈ Set.Icc 0 T, ∀ x, |u t x q| ≤ M ∧ |v t x q| ≤ M)
    (hbc_x : ∀ q, ∀ t ∈ Set.Ico 0 T, ∀ x ∉ Ω q, u t x q ≤ v t x q)
    (hbc_T : ∀ q x, u T x q ≤ v T x q) : ∀ q, ∀ t ∈ Set.Icc 0 T, ∀ x, u t x q ≤ v t x q := by
  by_cases hQ : Nonempty Q
  · refine evo_comparison_core hT hlam hΩ hH_x hω_H hH_p hω_p hC_cont hu_sub hv_sup
      hu_usc hv_lsc hbd hbc_x hbc_T fun β η R _ _ _ ⟨t₀, ht₀, x₀, hx₀R, q₀, hpos₀⟩ ↦ ?_
    let Φ : Q → ℝ × E → ℝ := fun q p ↦ u p.1 p.2 q - v p.1 p.2 q - (β * ‖p.2‖ ^ 2 + η * (T - p.1))
    obtain ⟨⟨tbar, xbar⟩, hbarK, qstar, hmaxK, hrk_min⟩ :=
      choose_penalized_max_rank (isCompact_Icc.prod (isCompact_closedBall 0 R))
        ⟨(t₀, x₀), ⟨ht₀, hx₀R⟩⟩ (evo_Φ_usc hu_usc hv_lsc β η R) rk
    refine ⟨tbar, hbarK.1, xbar, hbarK.2, qstar,
      fun q t ht x hxR ↦ by have := hmaxK q (t, x) ⟨ht, hxR⟩; dsimp only [Φ] at this; linarith,
      by have : Φ q₀ (t₀, x₀) ≤ Φ qstar (tbar, xbar) := hmaxK q₀ (t₀, x₀) ⟨ht₀, hx₀R⟩
         dsimp only [Φ] at this; linarith, ?_⟩
    rintro ⟨q', hq', hv_le, hu_le⟩
    have hΦ_eq : Φ q' (tbar, xbar) = Φ qstar (tbar, xbar) := le_antisymm (hmaxK q' _ hbarK)
      (by dsimp only [Φ]; linarith)
    exact absurd (hrk qstar q' hq') (not_lt_of_ge (hrk_min q' (tbar, xbar) hbarK hΦ_eq))
  · intro q; exact (hQ ⟨q⟩).elim

/-- **Backward Evolutionary Hybrid HJB–QVI Uniqueness (Positive Switching Cost)** on `[0, T]`. -/
theorem evoHybridQVI_uniqueness_of_pos_cost {E Q : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E] [Finite Q]
    {H : E → Q → E → ℝ} {P : Q → Set Q} {C : E → Q → Q → ℝ} {lam T : ℝ} {Ω : Q → Set E}
    {u v : ℝ → E → Q → ℝ} (hT : 0 < T) (hlam : 0 ≤ lam) (hΩ : ∀ q, IsOpen (Ω q))
    {L_f : ℝ} {ω_H ω_p : ℝ → ℝ}
    (hH_x : ∀ x y q p, |H x q p - H y q p| ≤ L_f * ‖x - y‖ * ‖p‖ + ω_H ‖x - y‖)
    (hω_H : Tendsto ω_H (𝓝[≥] 0) (𝓝 0)) (hH_p : ∀ x q p₁ p₂, |H x q p₁ - H x q p₂| ≤ ω_p ‖p₁ - p₂‖)
    (hω_p : Tendsto ω_p (𝓝[≥] 0) (𝓝 0)) (hC_cont : ∀ q q', Continuous (fun x ↦ C x q q'))
    (hC_pos : ∀ x q, ∀ q' ∈ P q, 0 < C x q q')
    (hu : IsEvoHybridQVISolOn H P C lam (Set.Ico 0 T) Ω u)
    (hv : IsEvoHybridQVISolOn H P C lam (Set.Ico 0 T) Ω v)
    (hu_cont : ∀ q, ContinuousOn (Function.uncurry fun t x ↦ u t x q) (Set.Icc 0 T ×ˢ Set.univ))
    (hv_cont : ∀ q, ContinuousOn (Function.uncurry fun t x ↦ v t x q) (Set.Icc 0 T ×ˢ Set.univ))
    {M : ℝ} (hbd : ∀ q, ∀ t ∈ Set.Icc 0 T, ∀ x, |u t x q| ≤ M ∧ |v t x q| ≤ M)
    (hbc_x : ∀ q, ∀ t ∈ Set.Ico 0 T, ∀ x ∉ Ω q, u t x q = v t x q)
    (hbc_T : ∀ q x, u T x q = v T x q) : ∀ q, ∀ t ∈ Set.Icc 0 T, ∀ x, u t x q = v t x q :=
  fun q t ht x ↦ by
  rw [isEvoHybridQVISolOn_iff] at hu hv
  exact le_antisymm
    (evoHybridQVI_comparison_of_pos_cost hT hlam hΩ hH_x hω_H hH_p hω_p hC_cont hC_pos hu.1 hv.2
      (fun q' ↦ (hu_cont q').upperSemicontinuousOn) (fun q' ↦ (hv_cont q').lowerSemicontinuousOn)
      hbd (fun q' t' ht' x' hx' ↦ (hbc_x q' t' ht' x' hx').le) (fun q' x' ↦ (hbc_T q' x').le)
      q t ht x)
    (evoHybridQVI_comparison_of_pos_cost hT hlam hΩ hH_x hω_H hH_p hω_p hC_cont hC_pos hv.1 hu.2
      (fun q' ↦ (hv_cont q').upperSemicontinuousOn) (fun q' ↦ (hu_cont q').lowerSemicontinuousOn)
      (fun q' t' ht' x' ↦ (hbd q' t' ht' x').symm)
      (fun q' t' ht' x' hx' ↦ (hbc_x q' t' ht' x' hx').symm.le)
      (fun q' x' ↦ (hbc_T q' x').symm.le) q t ht x)

/-- **Backward Evolutionary Hybrid HJB–QVI Uniqueness (Acyclic Mode-Rank DAG)** on `[0, T]`. -/
theorem evoHybridQVI_uniqueness_of_rank {E Q : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E] [Finite Q]
    {H : E → Q → E → ℝ} {P : Q → Set Q} {C : E → Q → Q → ℝ} {lam T : ℝ} {Ω : Q → Set E}
    {u v : ℝ → E → Q → ℝ} (hT : 0 < T) (hlam : 0 ≤ lam) (hΩ : ∀ q, IsOpen (Ω q))
    {L_f : ℝ} {ω_H ω_p : ℝ → ℝ}
    (hH_x : ∀ x y q p, |H x q p - H y q p| ≤ L_f * ‖x - y‖ * ‖p‖ + ω_H ‖x - y‖)
    (hω_H : Tendsto ω_H (𝓝[≥] 0) (𝓝 0)) (hH_p : ∀ x q p₁ p₂, |H x q p₁ - H x q p₂| ≤ ω_p ‖p₁ - p₂‖)
    (hω_p : Tendsto ω_p (𝓝[≥] 0) (𝓝 0)) (hC_cont : ∀ q q', Continuous (fun x ↦ C x q q'))
    (rk : Q → ℕ) (hrk : ∀ q, ∀ q' ∈ P q, rk q' < rk q)
    (hu : IsEvoHybridQVISolOn H P C lam (Set.Ico 0 T) Ω u)
    (hv : IsEvoHybridQVISolOn H P C lam (Set.Ico 0 T) Ω v)
    (hu_cont : ∀ q, ContinuousOn (Function.uncurry fun t x ↦ u t x q) (Set.Icc 0 T ×ˢ Set.univ))
    (hv_cont : ∀ q, ContinuousOn (Function.uncurry fun t x ↦ v t x q) (Set.Icc 0 T ×ˢ Set.univ))
    {M : ℝ} (hbd : ∀ q, ∀ t ∈ Set.Icc 0 T, ∀ x, |u t x q| ≤ M ∧ |v t x q| ≤ M)
    (hbc_x : ∀ q, ∀ t ∈ Set.Ico 0 T, ∀ x ∉ Ω q, u t x q = v t x q)
    (hbc_T : ∀ q x, u T x q = v T x q) : ∀ q, ∀ t ∈ Set.Icc 0 T, ∀ x, u t x q = v t x q :=
  fun q t ht x ↦ by
  rw [isEvoHybridQVISolOn_iff] at hu hv
  exact le_antisymm
    (evoHybridQVI_comparison_of_rank hT hlam hΩ hH_x hω_H hH_p hω_p hC_cont rk hrk hu.1 hv.2
      (fun q' ↦ (hu_cont q').upperSemicontinuousOn) (fun q' ↦ (hv_cont q').lowerSemicontinuousOn)
      hbd (fun q' t' ht' x' hx' ↦ (hbc_x q' t' ht' x' hx').le) (fun q' x' ↦ (hbc_T q' x').le)
      q t ht x)
    (evoHybridQVI_comparison_of_rank hT hlam hΩ hH_x hω_H hH_p hω_p hC_cont rk hrk hv.1 hu.2
      (fun q' ↦ (hv_cont q').upperSemicontinuousOn) (fun q' ↦ (hu_cont q').lowerSemicontinuousOn)
      (fun q' t' ht' x' ↦ (hbd q' t' ht' x').symm)
      (fun q' t' ht' x' hx' ↦ (hbc_x q' t' ht' x' hx').symm.le)
      (fun q' x' ↦ (hbc_T q' x').symm.le) q t ht x)

private lemma fwd_of_evo_comparison {E Q : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {H : E → Q → E → ℝ} {P : Q → Set Q}
    {C : E → Q → Q → ℝ} {lam T : ℝ} {Ω : Q → Set E} {u v : ℝ → E → Q → ℝ}
    (hu_sub : IsFwdHybridQVISubsolOn H P C lam (Set.Ioc 0 T) Ω u)
    (hv_sup : IsFwdHybridQVISupersolOn H P C lam (Set.Ioc 0 T) Ω v)
    (hu_usc : ∀ q, UpperSemicontinuousOn (Function.uncurry fun t x ↦ u t x q) (Set.Icc 0 T ×ˢ
      Set.univ))
    (hv_lsc : ∀ q, LowerSemicontinuousOn (Function.uncurry fun t x ↦ v t x q) (Set.Icc 0 T ×ˢ
      Set.univ))
    {M : ℝ} (hbd : ∀ q, ∀ t ∈ Set.Icc 0 T, ∀ x, |u t x q| ≤ M ∧ |v t x q| ≤ M)
    (hbc_x : ∀ q, ∀ t ∈ Set.Ioc 0 T, ∀ x ∉ Ω q, u t x q ≤ v t x q) (hbc_0 : ∀ q x, u 0 x q ≤ v 0
      x q)
    (hcomp : ∀ u' v' : ℝ → E → Q → ℝ,
      IsEvoHybridQVISubsolOn H P C lam (Set.Ico 0 T) Ω u' →
      IsEvoHybridQVISupersolOn H P C lam (Set.Ico 0 T) Ω v' →
      (∀ q, UpperSemicontinuousOn (Function.uncurry fun t x ↦ u' t x q) (Set.Icc 0 T ×ˢ Set.univ)) →
      (∀ q, LowerSemicontinuousOn (Function.uncurry fun t x ↦ v' t x q) (Set.Icc 0 T ×ˢ Set.univ)) →
      (∀ q, ∀ t ∈ Set.Icc 0 T, ∀ x, |u' t x q| ≤ M ∧ |v' t x q| ≤ M) →
      (∀ q, ∀ t ∈ Set.Ico 0 T, ∀ x ∉ Ω q, u' t x q ≤ v' t x q) →
      (∀ q x, u' T x q ≤ v' T x q) → ∀ q, ∀ t ∈ Set.Icc 0 T, ∀ x, u' t x q ≤ v' t x q) :
    ∀ q, ∀ t ∈ Set.Icc 0 T, ∀ x, u t x q ≤ v t x q := by
  have hpre : (fun s : ℝ ↦ T - s) ⁻¹' Set.Ico 0 T = Set.Ioc 0 T := by
    ext s; simp only [Set.mem_preimage, Set.mem_Ico, Set.mem_Ioc]
    constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have hmaps : MapsTo (fun p : ℝ × E ↦ (T - p.1, p.2)) (Set.Icc 0 T ×ˢ Set.univ)
      (Set.Icc 0 T ×ˢ Set.univ) :=
        fun _ hp ↦ ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, Set.mem_univ _⟩
  let u' : ℝ → E → Q → ℝ := fun t x q ↦ u (T - t) x q
  let v' : ℝ → E → Q → ℝ := fun t x q ↦ v (T - t) x q
  have hu'_sub : IsEvoHybridQVISubsolOn H P C lam (Set.Ico 0 T) Ω u' := by
    rw [isEvoHybridQVISubsolOn_iff_isFwdHybridQVISubsolOn_timeRev T, hpre]
    simpa [u', sub_sub_cancel] using hu_sub
  have hv'_sup : IsEvoHybridQVISupersolOn H P C lam (Set.Ico 0 T) Ω v' := by
    rw [isEvoHybridQVISupersolOn_iff_isFwdHybridQVISupersolOn_timeRev T, hpre]
    simpa [v', sub_sub_cancel] using hv_sup
  have hres := hcomp u' v' hu'_sub hv'_sup
    (fun q ↦ (hu_usc q).comp ((continuous_const.sub continuous_fst).prodMk
      continuous_snd).continuousOn hmaps)
    (fun q ↦ (hv_lsc q).comp ((continuous_const.sub continuous_fst).prodMk
      continuous_snd).continuousOn hmaps)
    (fun q t ht x ↦ hbd q (T - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ x)
    (fun q t ht x hx ↦ hbc_x q (T - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ x hx)
    (fun q x ↦ by simpa [u', v'] using hbc_0 q x)
  intro q t ht x;
  simpa [u', v', sub_sub_cancel] using hres q (T - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ x

/-- **Forward Evolutionary Hybrid HJB–QVI Comparison Principle (Positive Switching Cost)**
on `[0, T]` with initial datum at `t = 0`. -/
theorem fwdHybridQVI_comparison_of_pos_cost {E Q : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E] [Finite Q]
    {H : E → Q → E → ℝ} {P : Q → Set Q} {C : E → Q → Q → ℝ} {lam T : ℝ} {Ω : Q → Set E}
    {u v : ℝ → E → Q → ℝ} (hT : 0 < T) (hlam : 0 ≤ lam) (hΩ : ∀ q, IsOpen (Ω q))
    {L_f : ℝ} {ω_H ω_p : ℝ → ℝ}
    (hH_x : ∀ x y q p, |H x q p - H y q p| ≤ L_f * ‖x - y‖ * ‖p‖ + ω_H ‖x - y‖)
    (hω_H : Tendsto ω_H (𝓝[≥] 0) (𝓝 0)) (hH_p : ∀ x q p₁ p₂, |H x q p₁ - H x q p₂| ≤ ω_p ‖p₁ - p₂‖)
    (hω_p : Tendsto ω_p (𝓝[≥] 0) (𝓝 0)) (hC_cont : ∀ q q', Continuous (fun x ↦ C x q q'))
    (hC_pos : ∀ x q, ∀ q' ∈ P q, 0 < C x q q')
    (hu_sub : IsFwdHybridQVISubsolOn H P C lam (Set.Ioc 0 T) Ω u)
    (hv_sup : IsFwdHybridQVISupersolOn H P C lam (Set.Ioc 0 T) Ω v)
    (hu_usc : ∀ q, UpperSemicontinuousOn (Function.uncurry fun t x ↦ u t x q) (Set.Icc 0 T ×ˢ
      Set.univ))
    (hv_lsc : ∀ q, LowerSemicontinuousOn (Function.uncurry fun t x ↦ v t x q) (Set.Icc 0 T ×ˢ
      Set.univ))
    {M : ℝ} (hbd : ∀ q, ∀ t ∈ Set.Icc 0 T, ∀ x, |u t x q| ≤ M ∧ |v t x q| ≤ M)
    (hbc_x : ∀ q, ∀ t ∈ Set.Ioc 0 T, ∀ x ∉ Ω q, u t x q ≤ v t x q)
    (hbc_0 : ∀ q x, u 0 x q ≤ v 0 x q) : ∀ q, ∀ t ∈ Set.Icc 0 T, ∀ x, u t x q ≤ v t x q :=
  fwd_of_evo_comparison hu_sub hv_sup hu_usc hv_lsc hbd hbc_x hbc_0
    fun _ _ h1 h2 h3 h4 ↦ evoHybridQVI_comparison_of_pos_cost hT hlam hΩ hH_x hω_H hH_p hω_p
      hC_cont hC_pos h1 h2 h3 h4 (M := M)

/-- **Forward Evolutionary Hybrid HJB–QVI Comparison Principle (Acyclic Mode-Rank DAG)**
on `[0, T]` with initial datum at `t = 0`. -/
theorem fwdHybridQVI_comparison_of_rank {E Q : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E] [Finite Q]
    {H : E → Q → E → ℝ} {P : Q → Set Q} {C : E → Q → Q → ℝ} {lam T : ℝ} {Ω : Q → Set E}
    {u v : ℝ → E → Q → ℝ} (hT : 0 < T) (hlam : 0 ≤ lam) (hΩ : ∀ q, IsOpen (Ω q))
    {L_f : ℝ} {ω_H ω_p : ℝ → ℝ}
    (hH_x : ∀ x y q p, |H x q p - H y q p| ≤ L_f * ‖x - y‖ * ‖p‖ + ω_H ‖x - y‖)
    (hω_H : Tendsto ω_H (𝓝[≥] 0) (𝓝 0)) (hH_p : ∀ x q p₁ p₂, |H x q p₁ - H x q p₂| ≤ ω_p ‖p₁ - p₂‖)
    (hω_p : Tendsto ω_p (𝓝[≥] 0) (𝓝 0)) (hC_cont : ∀ q q', Continuous (fun x ↦ C x q q'))
    (rk : Q → ℕ) (hrk : ∀ q, ∀ q' ∈ P q, rk q' < rk q)
    (hu_sub : IsFwdHybridQVISubsolOn H P C lam (Set.Ioc 0 T) Ω u)
    (hv_sup : IsFwdHybridQVISupersolOn H P C lam (Set.Ioc 0 T) Ω v)
    (hu_usc : ∀ q, UpperSemicontinuousOn (Function.uncurry fun t x ↦ u t x q) (Set.Icc 0 T ×ˢ
      Set.univ))
    (hv_lsc : ∀ q, LowerSemicontinuousOn (Function.uncurry fun t x ↦ v t x q) (Set.Icc 0 T ×ˢ
      Set.univ))
    {M : ℝ} (hbd : ∀ q, ∀ t ∈ Set.Icc 0 T, ∀ x, |u t x q| ≤ M ∧ |v t x q| ≤ M)
    (hbc_x : ∀ q, ∀ t ∈ Set.Ioc 0 T, ∀ x ∉ Ω q, u t x q ≤ v t x q)
    (hbc_0 : ∀ q x, u 0 x q ≤ v 0 x q) : ∀ q, ∀ t ∈ Set.Icc 0 T, ∀ x, u t x q ≤ v t x q :=
  fwd_of_evo_comparison hu_sub hv_sup hu_usc hv_lsc hbd hbc_x hbc_0
    fun _ _ h1 h2 h3 h4 ↦ evoHybridQVI_comparison_of_rank hT hlam hΩ hH_x hω_H hH_p hω_p
      hC_cont rk hrk h1 h2 h3 h4 (M := M)

/-- **Forward Evolutionary Hybrid HJB–QVI Uniqueness (Positive Switching Cost)** on `[0, T]`. -/
theorem fwdHybridQVI_uniqueness_of_pos_cost {E Q : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E] [Finite Q]
    {H : E → Q → E → ℝ} {P : Q → Set Q} {C : E → Q → Q → ℝ} {lam T : ℝ} {Ω : Q → Set E}
    {u v : ℝ → E → Q → ℝ} (hT : 0 < T) (hlam : 0 ≤ lam) (hΩ : ∀ q, IsOpen (Ω q))
    {L_f : ℝ} {ω_H ω_p : ℝ → ℝ}
    (hH_x : ∀ x y q p, |H x q p - H y q p| ≤ L_f * ‖x - y‖ * ‖p‖ + ω_H ‖x - y‖)
    (hω_H : Tendsto ω_H (𝓝[≥] 0) (𝓝 0)) (hH_p : ∀ x q p₁ p₂, |H x q p₁ - H x q p₂| ≤ ω_p ‖p₁ - p₂‖)
    (hω_p : Tendsto ω_p (𝓝[≥] 0) (𝓝 0)) (hC_cont : ∀ q q', Continuous (fun x ↦ C x q q'))
    (hC_pos : ∀ x q, ∀ q' ∈ P q, 0 < C x q q')
    (hu : IsFwdHybridQVISolOn H P C lam (Set.Ioc 0 T) Ω u)
    (hv : IsFwdHybridQVISolOn H P C lam (Set.Ioc 0 T) Ω v)
    (hu_cont : ∀ q, ContinuousOn (Function.uncurry fun t x ↦ u t x q) (Set.Icc 0 T ×ˢ Set.univ))
    (hv_cont : ∀ q, ContinuousOn (Function.uncurry fun t x ↦ v t x q) (Set.Icc 0 T ×ˢ Set.univ))
    {M : ℝ} (hbd : ∀ q, ∀ t ∈ Set.Icc 0 T, ∀ x, |u t x q| ≤ M ∧ |v t x q| ≤ M)
    (hbc_x : ∀ q, ∀ t ∈ Set.Ioc 0 T, ∀ x ∉ Ω q, u t x q = v t x q)
    (hbc_0 : ∀ q x, u 0 x q = v 0 x q) : ∀ q, ∀ t ∈ Set.Icc 0 T, ∀ x, u t x q = v t x q :=
  fun q t ht x ↦ by
  rw [isFwdHybridQVISolOn_iff] at hu hv
  exact le_antisymm
    (fwdHybridQVI_comparison_of_pos_cost hT hlam hΩ hH_x hω_H hH_p hω_p hC_cont hC_pos hu.1 hv.2
      (fun q' ↦ (hu_cont q').upperSemicontinuousOn) (fun q' ↦ (hv_cont q').lowerSemicontinuousOn)
      hbd (fun q' t' ht' x' hx' ↦ (hbc_x q' t' ht' x' hx').le) (fun q' x' ↦ (hbc_0 q' x').le)
      q t ht x)
    (fwdHybridQVI_comparison_of_pos_cost hT hlam hΩ hH_x hω_H hH_p hω_p hC_cont hC_pos hv.1 hu.2
      (fun q' ↦ (hv_cont q').upperSemicontinuousOn) (fun q' ↦ (hu_cont q').lowerSemicontinuousOn)
      (fun q' t' ht' x' ↦ (hbd q' t' ht' x').symm)
      (fun q' t' ht' x' hx' ↦ (hbc_x q' t' ht' x' hx').symm.le)
      (fun q' x' ↦ (hbc_0 q' x').symm.le) q t ht x)

/-- **Forward Evolutionary Hybrid HJB–QVI Uniqueness (Acyclic Mode-Rank DAG)** on `[0, T]`. -/
theorem fwdHybridQVI_uniqueness_of_rank {E Q : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E] [Finite Q]
    {H : E → Q → E → ℝ} {P : Q → Set Q} {C : E → Q → Q → ℝ} {lam T : ℝ} {Ω : Q → Set E}
    {u v : ℝ → E → Q → ℝ} (hT : 0 < T) (hlam : 0 ≤ lam) (hΩ : ∀ q, IsOpen (Ω q))
    {L_f : ℝ} {ω_H ω_p : ℝ → ℝ}
    (hH_x : ∀ x y q p, |H x q p - H y q p| ≤ L_f * ‖x - y‖ * ‖p‖ + ω_H ‖x - y‖)
    (hω_H : Tendsto ω_H (𝓝[≥] 0) (𝓝 0)) (hH_p : ∀ x q p₁ p₂, |H x q p₁ - H x q p₂| ≤ ω_p ‖p₁ - p₂‖)
    (hω_p : Tendsto ω_p (𝓝[≥] 0) (𝓝 0)) (hC_cont : ∀ q q', Continuous (fun x ↦ C x q q'))
    (rk : Q → ℕ) (hrk : ∀ q, ∀ q' ∈ P q, rk q' < rk q)
    (hu : IsFwdHybridQVISolOn H P C lam (Set.Ioc 0 T) Ω u)
    (hv : IsFwdHybridQVISolOn H P C lam (Set.Ioc 0 T) Ω v)
    (hu_cont : ∀ q, ContinuousOn (Function.uncurry fun t x ↦ u t x q) (Set.Icc 0 T ×ˢ Set.univ))
    (hv_cont : ∀ q, ContinuousOn (Function.uncurry fun t x ↦ v t x q) (Set.Icc 0 T ×ˢ Set.univ))
    {M : ℝ} (hbd : ∀ q, ∀ t ∈ Set.Icc 0 T, ∀ x, |u t x q| ≤ M ∧ |v t x q| ≤ M)
    (hbc_x : ∀ q, ∀ t ∈ Set.Ioc 0 T, ∀ x ∉ Ω q, u t x q = v t x q)
    (hbc_0 : ∀ q x, u 0 x q = v 0 x q) : ∀ q, ∀ t ∈ Set.Icc 0 T, ∀ x, u t x q = v t x q :=
  fun q t ht x ↦ by
  rw [isFwdHybridQVISolOn_iff] at hu hv
  exact le_antisymm
    (fwdHybridQVI_comparison_of_rank hT hlam hΩ hH_x hω_H hH_p hω_p hC_cont rk hrk hu.1 hv.2
      (fun q' ↦ (hu_cont q').upperSemicontinuousOn) (fun q' ↦ (hv_cont q').lowerSemicontinuousOn)
      hbd (fun q' t' ht' x' hx' ↦ (hbc_x q' t' ht' x' hx').le) (fun q' x' ↦ (hbc_0 q' x').le)
      q t ht x)
    (fwdHybridQVI_comparison_of_rank hT hlam hΩ hH_x hω_H hH_p hω_p hC_cont rk hrk hv.1 hu.2
      (fun q' ↦ (hv_cont q').upperSemicontinuousOn) (fun q' ↦ (hu_cont q').lowerSemicontinuousOn)
      (fun q' t' ht' x' ↦ (hbd q' t' ht' x').symm)
      (fun q' t' ht' x' hx' ↦ (hbc_x q' t' ht' x' hx').symm.le)
      (fun q' x' ↦ (hbc_0 q' x').symm.le) q t ht x)

end EvolutionaryComparison


end PaperLib.PDE
