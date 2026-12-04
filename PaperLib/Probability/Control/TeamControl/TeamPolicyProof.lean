/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Control.TeamControl.BlackwellPurification
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Existence of Deterministic Optimal Policies for Sequential Gaussian Teams

This module completes the clean-room proof of existence of deterministic Borel-measurable optimal
policies for sequential $N$-stage ($N \ge 2$) Gaussian-observation stochastic teams
(`\label{sec:stepm2-main-proof}` in the companion TeX file):

1. **Product Portmanteau Lower Bound, Graph Tightness, and All-Stage Coercivity**: defines
   `piProbabilityMeasure`, proves coordinatewise-to-product weak convergence
   `tendsto_pi_probabilityMeasure_of_tendsto_coord`, the Portmanteau `lintegral` liminf bound
   `lintegral_pi_le_liminf_of_tendsto_coord`, policy-graph tightness
   `isTightMeasureSet_graph_range`, and all-stage quadratic control coercivity
   `sum_sq_le_of_terminal_coercive`.
2. **Canonical Gaussian Reference Space, Tightness of Minimizing Sequences, and Prokhorov Limit**:
   defines `teamRefMeasure` and proves `exists_optimal_policy_canonical` by combining minimizing
   sequence extraction, uniform $L^2$ action and $L^1$ drift bounds, shifted Gaussian tightness
   `isTightMeasureSet_map_of_shifted_sq_lintegral_bdd`, Prokhorov subsequence extraction on
   `Fin N → ProbabilityMeasure (ℝ × ℝ)`, and backward $N$-stage Blackwell purification
   `purify_all_stages`.
3. **General Probability Space Transport**: proves
   `exists_optimal_policy_sequentialGaussianTeam_m2` on any probability space `(Ω, P)` with
   independent Gaussian initial state `X₀` and observation noises `V` via `MeasurePreserving`
   coordinate pushforward to `Measure.pi (teamRefMeasure ...)`.

## Main declarations

In `namespace PaperLib.ProbabilityTheory`:

* `piProbabilityMeasure`, `coe_piProbabilityMeasure`,
  `tendsto_pi_probabilityMeasure_of_tendsto_coord`, `lintegral_pi_le_liminf_of_tendsto_coord`,
  `isTightMeasureSet_graph_range`, `sum_sq_le_of_terminal_coercive`.
* `teamRefMeasure`, `teamRefMeasure_zero`, `teamRefMeasure_succ`,
  `exists_optimal_policy_canonical`, `exists_optimal_policy_sequentialGaussianTeam_m2`.

## Source correspondence

* Companion TeX file (`\label{sec:stepm2-main-proof}`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped BigOperators ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

private def graphProbMeasure (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀]
    {g : ℝ → ℝ} (hg : Measurable g) : ProbabilityMeasure (ℝ × ℝ) :=
  ⟨μ₀.map (fun y ↦ (y, g y)),
    (Measure.isProbabilityMeasure_map_iff
      (measurable_id'.prodMk hg).aemeasurable).mpr inferInstance⟩

@[simp]
private theorem coe_graphProbMeasure (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀]
    {g : ℝ → ℝ} (hg : Measurable g) :
    ((graphProbMeasure μ₀ hg : ProbabilityMeasure (ℝ × ℝ)) : Measure (ℝ × ℝ)) =
      μ₀.map (fun y ↦ (y, g y)) :=
  rfl

private theorem tendsto_finset_prod_nnreal {ι : Type*} (s : Finset ι)
    {f : ℕ → ι → ℝ≥0} {g : ι → ℝ≥0}
    (hf : ∀ j ∈ s, Tendsto (fun n ↦ f n j) atTop (𝓝 (g j))) :
    Tendsto (fun n ↦ ∏ j ∈ s, f n j) atTop (𝓝 (∏ j ∈ s, g j)) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty]
    exact tendsto_const_nhds
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem integrable_sum_finset {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) (s : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact integrable_zero α ℝ μ
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### 1. Product Weak Convergence, Graph Tightness, and Pointwise Coercivity -/

/-- Finite product of coordinate `ProbabilityMeasure`s packaged as a `ProbabilityMeasure` on
`ι → α`. -/
@[expose] def piProbabilityMeasure {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (ν : ι → ProbabilityMeasure α) : ProbabilityMeasure (ι → α) :=
  ⟨Measure.pi (fun j ↦ (ν j : Measure α)), inferInstance⟩

/-- Underlying `Measure` of `piProbabilityMeasure`. -/
@[simp]
theorem coe_piProbabilityMeasure {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (ν : ι → ProbabilityMeasure α) :
    ((piProbabilityMeasure ν : ProbabilityMeasure (ι → α)) : Measure (ι → α)) =
      Measure.pi (fun j ↦ (ν j : Measure α)) :=
  rfl

/-- Coordinatewise weak convergence of probability measures on a separable metric space implies
weak convergence of `piProbabilityMeasure`. -/
theorem tendsto_pi_probabilityMeasure_of_tendsto_coord {ι α : Type*}
    [Fintype ι] [MetricSpace α] [SeparableSpace α] [MeasurableSpace α]
    [BorelSpace α]
    {Q : ℕ → ι → ProbabilityMeasure α} {Q_inf : ι → ProbabilityMeasure α}
    (hQ : ∀ j : ι, Tendsto (fun n ↦ Q n j) atTop (𝓝 (Q_inf j))) :
    Tendsto (fun n ↦ piProbabilityMeasure (Q n)) atTop (𝓝 (piProbabilityMeasure Q_inf)) := by
  let S : Set (Set (ι → α)) :=
    {B | ∃ s : ι → Set α,
      (∀ j, IsOpen (s j) ∧ (Q_inf j : Measure α) (frontier (s j)) = 0) ∧ B = Set.univ.pi s}
  have hpi : IsPiSystem S := by
    rintro B₁ ⟨s₁, hs₁, rfl⟩ B₂ ⟨s₂, hs₂, rfl⟩ _
    refine ⟨fun j ↦ s₁ j ∩ s₂ j, fun j ↦ ⟨(hs₁ j).1.inter (hs₂ j).1,
      null_frontier_inter (hs₁ j).2 (hs₂ j).2⟩, ?_⟩
    ext x
    simp only [Set.mem_inter_iff, Set.mem_pi, Set.mem_univ, true_implies]
    exact forall_and.symm
  refine IsPiSystem.tendsto_probabilityMeasure_of_tendsto_of_mem hpi
    (fun B ⟨s, hs, hB⟩ ↦ hB ▸ MeasurableSet.univ_pi fun j ↦ (hs j).1.measurableSet)
    (fun U hU x hxU ↦ ?_) (fun B ⟨s, hs, hB⟩ ↦ ?_)
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hxU
    have hr_ex : ∀ j : ι, ∃ r : ℝ, (0 < r ∧ r < ε) ∧
        (Q_inf j : Measure α) (frontier (Metric.ball (x j) r)) = 0 := fun j ↦ by
      obtain ⟨r, hr_mem, hr_null⟩ :=
        exists_null_frontier_thickening (Q_inf j : Measure α) {x j} hε
      rw [Metric.thickening_singleton] at hr_null
      exact ⟨r, hr_mem, hr_null⟩
    choose r hr_bounds hr_null using hr_ex
    let s : ι → Set α := fun j ↦ Metric.ball (x j) (r j)
    refine ⟨Set.univ.pi s, ⟨s, fun j ↦ ⟨Metric.isOpen_ball, hr_null j⟩, rfl⟩, ?_, ?_⟩
    · exact IsOpen.mem_nhds (isOpen_set_pi Set.finite_univ fun j _ ↦ Metric.isOpen_ball)
        fun j _ ↦ Metric.mem_ball_self (hr_bounds j).1
    · intro z hz
      apply hball
      rw [Metric.mem_ball, dist_pi_lt_iff hε]
      intro j
      exact (Metric.mem_ball.mp (hz j (Set.mem_univ j))).trans (hr_bounds j).2
  · subst hB
    have heval : ∀ (ν : ι → ProbabilityMeasure α),
        (piProbabilityMeasure ν) (Set.univ.pi s) = ∏ j : ι, (ν j) (s j) := fun ν ↦ by
      rw [ProbabilityMeasure.coeFn_def]
      dsimp only
      rw [coe_piProbabilityMeasure, Measure.pi_pi, ENNReal.toNNReal_prod]
      rfl
    simp_rw [heval]
    refine tendsto_finset_prod_nnreal Finset.univ fun j _ ↦ ?_
    have hnull_pm : (Q_inf j) (frontier (s j)) = 0 :=
      (ProbabilityMeasure.null_iff_toMeasure_null (Q_inf j) (frontier (s j))).mpr (hs j).2
    exact ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto (hQ j) hnull_pm

/-- Portmanteau `lintegral` liminf bound for continuous nonnegative integrands along coordinatewise
weakly convergent product probability measures. -/
theorem lintegral_pi_le_liminf_of_tendsto_coord {ι α : Type*}
    [Fintype ι] [MetricSpace α] [SeparableSpace α] [MeasurableSpace α]
    [BorelSpace α]
    {Q : ℕ → ι → ProbabilityMeasure α} {Q_inf : ι → ProbabilityMeasure α}
    (hQ : ∀ j : ι, Tendsto (fun n ↦ Q n j) atTop (𝓝 (Q_inf j)))
    {f : (ι → α) → ℝ} (hf_cont : Continuous f) (hf_nonneg : ∀ x, 0 ≤ f x) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂Measure.pi (fun j ↦ (Q_inf j : Measure α)) ≤
      liminf (fun n ↦ ∫⁻ x, ENNReal.ofReal (f x) ∂Measure.pi (fun j ↦ (Q n j : Measure α)))
        atTop := by
  have hpi := tendsto_pi_probabilityMeasure_of_tendsto_coord hQ
  exact lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure hf_cont hf_nonneg
    fun G hG ↦ ProbabilityMeasure.le_liminf_measure_open_of_tendsto hpi hG

/-- If the action pushforwards $\{\mu_0.\mathrm{map}(\gamma_n)\}_{n \in \mathbb{N}}$ of a
probability measure $\mu_0$ on $\mathbb{R}$ are tight, then the policy-graph pushforwards
$\{\mu_0.\mathrm{map}(y \mapsto (y, \gamma_n(y)))\}_{n \in \mathbb{N}}$ on $\mathbb{R}^2$ are
tight. -/
theorem isTightMeasureSet_graph_range (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀]
    {γ_seq : ℕ → ℝ → ℝ} (hγ : ∀ n, Measurable (γ_seq n))
    (hTight : IsTightMeasureSet (Set.range fun n ↦ μ₀.map (γ_seq n))) :
    IsTightMeasureSet (Set.range fun n ↦ μ₀.map (fun y : ℝ ↦ (y, γ_seq n y))) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  have h2_ne_top : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have hε2 : 0 < ε / 2 := ENNReal.div_pos hε.ne' h2_ne_top
  obtain ⟨K₁, hK₁, hK₁_tail⟩ :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
      (isTightMeasureSet_singleton (μ := μ₀)) (ε / 2) hε2
  obtain ⟨K₂, hK₂, hK₂_tail⟩ :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hTight (ε / 2) hε2
  refine ⟨K₁ ×ˢ K₂, hK₁.prod hK₂, ?_⟩
  rintro _ ⟨n, rfl⟩
  have hgn : Measurable (fun y : ℝ ↦ (y, γ_seq n y)) := measurable_id'.prodMk (hγ n)
  rw [Measure.map_apply hgn (hK₁.prod hK₂).isClosed.isOpen_compl.measurableSet]
  have hsub : (fun y : ℝ ↦ (y, γ_seq n y)) ⁻¹' (K₁ ×ˢ K₂)ᶜ ⊆ K₁ᶜ ∪ (γ_seq n) ⁻¹' K₂ᶜ := by
    intro y hy
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_prod, not_and_or] at hy
    rcases hy with hy₁ | hy₂
    · exact Or.inl hy₁
    · exact Or.inr hy₂
  calc
    μ₀ ((fun y : ℝ ↦ (y, γ_seq n y)) ⁻¹' (K₁ ×ˢ K₂)ᶜ)
      ≤ μ₀ (K₁ᶜ ∪ (γ_seq n) ⁻¹' K₂ᶜ) := measure_mono hsub
    _ ≤ μ₀ K₁ᶜ + μ₀ ((γ_seq n) ⁻¹' K₂ᶜ) := measure_union_le _ _
    _ = μ₀ K₁ᶜ + (μ₀.map (γ_seq n)) K₂ᶜ := by
      rw [Measure.map_apply (hγ n) hK₂.isClosed.isOpen_compl.measurableSet]
    _ ≤ ε / 2 + ε / 2 := add_le_add (hK₁_tail μ₀ rfl) (hK₂_tail _ ⟨n, rfl⟩)
    _ = ε := ENNReal.add_halves ε

private theorem sq_sum_le_two_pow_mul_sum_sq :
    ∀ {M : ℕ} (w : Fin M → ℝ),
      (∑ i : Fin M, w i) ^ 2 ≤ (2 : ℝ) ^ M * ∑ i : Fin M, (w i) ^ 2
  | 0, _ => by simp
  | M + 1, w => by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have ih := sq_sum_le_two_pow_mul_sum_sq (fun i : Fin M ↦ w i.castSucc)
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ M := one_le_pow₀ (by norm_num)
    have hpow_succ : (2 : ℝ) ^ (M + 1) = 2 * (2 : ℝ) ^ M := by ring
    rw [hpow_succ]
    nlinarith [sq_nonneg ((∑ i : Fin M, w i.castSucc) - w (Fin.last M)),
      sq_nonneg (w (Fin.last M))]

/-- Pointwise all-stage quadratic control bound derived from terminal-stage relative coercivity and
linear growth of $f_N$: there exist $A > 0$ and $B \ge 0$ such that
$\sum_{j=0}^{N-1} u_j^2 \le A \cdot c(x, v, u) + B \cdot (1 + x^2 + \sum_i v_i^2)$. -/
theorem sum_sq_le_of_terminal_coercive {N : ℕ} (hN : 2 ≤ N)
    {costFn : ℝ → (Fin (N - 1) → ℝ) → (Fin N → ℝ) → ℝ}
    {α : ℝ} (hα : 0 < α)
    {fN : ℝ → (Fin (N - 1) → ℝ) → (Fin (N - 1) → ℝ) → ℝ}
    {C : ℝ} (_hC : 0 ≤ C)
    (hfN_growth : ∀ x v uPrev,
      |fN x v uPrev| ≤ C * (1 + |x| + ∑ i, |v i| + ∑ i, |uPrev i|))
    (hCoercive : ∀ x v u, α * (∑ i : Fin (N - 1), u ⟨i.val, by omega⟩ ^ 2 +
      (fN x v (fun i ↦ u ⟨i.val, by omega⟩) + u ⟨N - 1, by omega⟩) ^ 2) ≤ costFn x v u) :
    ∃ A B : ℝ, 0 < A ∧ 0 ≤ B ∧ ∀ x v u,
      ∑ j : Fin N, u j ^ 2 ≤ A * costFn x v u + B * (1 + x ^ 2 + ∑ i, v i ^ 2) := by
  let P2 : ℝ := (2 : ℝ) ^ (N - 1)
  have hP2_pos : 0 ≤ P2 := by positivity
  let K₁ : ℝ := 2 * C ^ 2 * max 4 (2 * P2)
  let K₂ : ℝ := 2 * C ^ 2 * P2
  let M₀ : ℝ := max (1 + 2 * K₂) 2
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le two_pos (le_max_right _ _)
  refine ⟨M₀ / α, 2 * K₁, div_pos hM₀_pos hα, by positivity, fun x v u ↦ ?_⟩
  have hsplit : ∑ j : Fin N, u j ^ 2 =
      (∑ i : Fin (N - 1), u ⟨i.val, by omega⟩ ^ 2) + u ⟨N - 1, by omega⟩ ^ 2 := by
    let e : Fin ((N - 1) + 1) ≃ Fin N := finCongr (by omega)
    rw [← Equiv.sum_comp e (fun j : Fin N ↦ u j ^ 2), Fin.sum_univ_castSucc]
    congr 1
  set S_prev : ℝ := ∑ i : Fin (N - 1), u ⟨i.val, by omega⟩ ^ 2
  set f : ℝ := fN x v (fun i ↦ u ⟨i.val, by omega⟩)
  set u_last : ℝ := u ⟨N - 1, by omega⟩
  have hu_last_sq : u_last ^ 2 ≤ 2 * (f + u_last) ^ 2 + 2 * f ^ 2 := by
    nlinarith [sq_nonneg ((f + u_last) + f)]
  have hv_sq : (∑ i : Fin (N - 1), |v i|) ^ 2 ≤ P2 * ∑ i : Fin (N - 1), v i ^ 2 := by
    simpa [sq_abs] using sq_sum_le_two_pow_mul_sum_sq (fun i : Fin (N - 1) ↦ |v i|)
  have hu_sq : (∑ i : Fin (N - 1), |u ⟨i.val, by omega⟩|) ^ 2 ≤ P2 * S_prev := by
    simpa [sq_abs, S_prev] using
      sq_sum_le_two_pow_mul_sum_sq (fun i : Fin (N - 1) ↦ |u ⟨i.val, by omega⟩|)
  have hexog_sq : (1 + |x| + ∑ i : Fin (N - 1), |v i|) ^ 2 ≤
      max 4 (2 * P2) * (1 + x ^ 2 + ∑ i : Fin (N - 1), v i ^ 2) := by
    have h1x : (1 + |x|) ^ 2 ≤ 2 * (1 + x ^ 2) := by
      have hx2 : |x| ^ 2 = x ^ 2 := sq_abs x
      nlinarith [sq_nonneg (1 - |x|)]
    have hsum2 : (1 + |x| + ∑ i : Fin (N - 1), |v i|) ^ 2 ≤
        2 * (1 + |x|) ^ 2 + 2 * (∑ i : Fin (N - 1), |v i|) ^ 2 := by
      nlinarith [sq_nonneg ((1 + |x|) - ∑ i : Fin (N - 1), |v i|)]
    have h4 : (4 : ℝ) ≤ max 4 (2 * P2) := le_max_left _ _
    have h2P : 2 * P2 ≤ max 4 (2 * P2) := le_max_right _ _
    have h1x_nn : 0 ≤ 1 + x ^ 2 := by positivity
    have hv_nn : 0 ≤ ∑ i : Fin (N - 1), v i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    nlinarith
  have hf_sq : f ^ 2 ≤ K₁ * (1 + x ^ 2 + ∑ i : Fin (N - 1), v i ^ 2) + K₂ * S_prev := by
    have hf_abs := hfN_growth x v (fun i ↦ u ⟨i.val, by omega⟩)
    set A_exog := 1 + |x| + ∑ i : Fin (N - 1), |v i|
    set A_ctrl := ∑ i : Fin (N - 1), |u ⟨i.val, by omega⟩|
    have hA_nn : 0 ≤ C * (A_exog + A_ctrl) :=
      (abs_nonneg f).trans hf_abs
    have hf_sq1 : f ^ 2 ≤ C ^ 2 * (A_exog + A_ctrl) ^ 2 := by
      have hsq : |f| ^ 2 ≤ (C * (A_exog + A_ctrl)) ^ 2 :=
        sq_le_sq' (by linarith [abs_nonneg f]) hf_abs
      rw [sq_abs] at hsq
      linarith [show (C * (A_exog + A_ctrl)) ^ 2 = C ^ 2 * (A_exog + A_ctrl) ^ 2 by ring]
    have hsplit_sq : (A_exog + A_ctrl) ^ 2 ≤ 2 * A_exog ^ 2 + 2 * A_ctrl ^ 2 := by
      nlinarith [sq_nonneg (A_exog - A_ctrl)]
    have hC2_nn : 0 ≤ C ^ 2 := sq_nonneg C
    dsimp [K₁, K₂]
    nlinarith
  have hS_nn : 0 ≤ S_prev := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hterm_nn : 0 ≤ (f + u_last) ^ 2 := sq_nonneg _
  have hM1 : 1 + 2 * K₂ ≤ M₀ := le_max_left _ _
  have hM2 : (2 : ℝ) ≤ M₀ := le_max_right _ _
  have hcomb : S_prev + u_last ^ 2 ≤
      M₀ * (S_prev + (f + u_last) ^ 2) + 2 * K₁ * (1 + x ^ 2 + ∑ i : Fin (N - 1), v i ^ 2) := by
    nlinarith
  have hcoer := hCoercive x v u
  have hdiv : S_prev + (f + u_last) ^ 2 ≤ costFn x v u / α :=
    (le_div_iff₀' hα).mpr hcoer
  rw [hsplit]
  calc
    S_prev + u_last ^ 2
      ≤ M₀ * (costFn x v u / α) + 2 * K₁ * (1 + x ^ 2 + ∑ i : Fin (N - 1), v i ^ 2) := by
        nlinarith [hM₀_pos.le]
    _ = M₀ / α * costFn x v u + 2 * K₁ * (1 + x ^ 2 + ∑ i : Fin (N - 1), v i ^ 2) := by
        ring

/-! ### 2. Canonical Gaussian Reference Space and Prokhorov--Blackwell Existence -/

/-- Canonical Gaussian reference coordinate family on `Fin N`: coordinate `0` has law
$\mathcal{N}(0, P_0)$ and coordinate `i + 1` has law $\mathcal{N}(0, R_i)$. -/
@[expose] def teamRefMeasure {N : ℕ} (hN : 2 ≤ N) {P₀ : ℝ} (hP₀ : 0 < P₀)
    {R : Fin (N - 1) → ℝ} (hR : ∀ i, 0 < R i) (j : Fin N) : Measure ℝ :=
  if hj : j.val = 0 then gaussianReal 0 ⟨P₀, hP₀.le⟩
  else gaussianReal 0 ⟨R ⟨j.val - 1, by omega⟩, (hR ⟨j.val - 1, by omega⟩).le⟩

/-- Coordinate `0` of `teamRefMeasure` is `gaussianReal 0 ⟨P₀, hP₀.le⟩`. -/
@[simp]
theorem teamRefMeasure_zero {N : ℕ} (hN : 2 ≤ N) {P₀ : ℝ} (hP₀ : 0 < P₀)
    {R : Fin (N - 1) → ℝ} (hR : ∀ i, 0 < R i) :
    teamRefMeasure hN hP₀ hR ⟨0, by omega⟩ = gaussianReal 0 ⟨P₀, hP₀.le⟩ :=
  dite_eq_left rfl

/-- Coordinate `i + 1` of `teamRefMeasure` is `gaussianReal 0 ⟨R i, (hR i).le⟩`. -/
@[simp]
theorem teamRefMeasure_succ {N : ℕ} (hN : 2 ≤ N) {P₀ : ℝ} (hP₀ : 0 < P₀)
    {R : Fin (N - 1) → ℝ} (hR : ∀ i, 0 < R i) (i : Fin (N - 1)) :
    teamRefMeasure hN hP₀ hR ⟨i.val + 1, by omega⟩ = gaussianReal 0 ⟨R i, (hR i).le⟩ := by
  have hne : ¬ (⟨i.val + 1, by omega⟩ : Fin N).val = 0 := Nat.succ_ne_zero i.val
  unfold teamRefMeasure
  rw [dite_eq_right hne]
  congr 2

private instance instIsProbabilityMeasureTeamRef {N : ℕ} (hN : 2 ≤ N) {P₀ : ℝ} (hP₀ : 0 < P₀)
    {R : Fin (N - 1) → ℝ} (hR : ∀ i, 0 < R i) (j : Fin N) :
    IsProbabilityMeasure (teamRefMeasure hN hP₀ hR j) := by
  unfold teamRefMeasure
  by_cases hj : j.val = 0
  · rw [dite_eq_left hj]
    exact ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 ⟨P₀, hP₀.le⟩
  · rw [dite_eq_right hj]
    exact ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0
      ⟨R ⟨j.val - 1, by omega⟩, (hR ⟨j.val - 1, by omega⟩).le⟩

private theorem integrable_coord_sq_teamRef {N : ℕ} (hN : 2 ≤ N) {P₀ : ℝ} (hP₀ : 0 < P₀)
    {R : Fin (N - 1) → ℝ} (hR : ∀ i, 0 < R i) (j : Fin N) :
    Integrable (fun w : Fin N → ℝ ↦ (w j) ^ 2)
      (Measure.pi (teamRefMeasure hN hP₀ hR)) := by
  let μ := teamRefMeasure hN hP₀ hR
  have hmem_1d : MemLp (id : ℝ → ℝ) 2 (μ j) := by
    by_cases hj : j.val = 0
    · have hj0 : j = ⟨0, by omega⟩ := Fin.ext hj
      rw [hj0]
      dsimp [μ]
      rw [teamRefMeasure_zero]
      exact memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top
    · let i : Fin (N - 1) := ⟨j.val - 1, by omega⟩
      have hi_val : i.val = j.val - 1 := rfl
      have hji : j = ⟨i.val + 1, by omega⟩ := Fin.eq_mk_iff_val_eq.mpr (by omega)
      rw [hji]
      dsimp [μ]
      rw [teamRefMeasure_succ]
      exact memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top
  have hmap : (Measure.pi μ).map (fun w : Fin N → ℝ ↦ w j) = μ j :=
    (measurePreserving_eval μ j).map_eq
  rw [← hmap] at hmem_1d
  have hmem_pi : MemLp (fun w : Fin N → ℝ ↦ w j) 2 (Measure.pi μ) :=
    (memLp_map_measure_iff measurable_id.aestronglyMeasurable
      (measurable_pi_apply j).aemeasurable).mp hmem_1d
  exact (memLp_two_iff_integrable_sq (measurable_pi_apply j).aestronglyMeasurable).mp hmem_pi

private theorem m2Actions_zero_policy {N : ℕ} (hN : 2 ≤ N)
    (obsDrift : ∀ i : Fin (N - 1), ℝ → (Fin (i.val + 1) → ℝ) → ℝ)
    (w : Fin N → ℝ) (j : Fin N) :
    m2Actions hN obsDrift (fun _ _ ↦ 0) w j = 0 := by
  rw [m2Actions_apply]
  cases hj : j.val with
  | zero => simp
  | succ m =>
    have hm : m + 1 < N := hj ▸ j.isLt
    simp [hm]

/-- **Existence of an optimal deterministic Borel policy on the canonical Gaussian product space**
`(Fin N → ℝ, Measure.pi (teamRefMeasure hN hP₀ hR))`. -/
theorem exists_optimal_policy_canonical {N : ℕ} (hN : 2 ≤ N)
    {P₀ : ℝ} (hP₀ : 0 < P₀) {R : Fin (N - 1) → ℝ} (hR : ∀ i, 0 < R i)
    (obsDrift : ∀ i : Fin (N - 1), ℝ → (Fin (i.val + 1) → ℝ) → ℝ)
    (hDriftCont : ∀ i, Continuous (fun p : ℝ × (Fin (i.val + 1) → ℝ) ↦ obsDrift i p.1 p.2))
    (hDriftGrowth : ∀ i, ∃ C : ℝ, 0 ≤ C ∧
      ∀ x u, |obsDrift i x u| ≤ C * (1 + |x| + ∑ j, |u j|))
    (costFn : ℝ → (Fin (N - 1) → ℝ) → (Fin N → ℝ) → ℝ)
    (hCostCont : Continuous (fun p : ℝ × (Fin (N - 1) → ℝ) × (Fin N → ℝ) ↦
      costFn p.1 p.2.1 p.2.2))
    (hCostNonneg : ∀ x v u, 0 ≤ costFn x v u)
    (hCostUpper : ∃ K : ℝ, 0 ≤ K ∧ ∀ x v u,
      costFn x v u ≤ K * (1 + x ^ 2 + ∑ i, v i ^ 2 + ∑ j, u j ^ 2))
    (hCostCoercive : ∃ α : ℝ, 0 < α ∧
      ∃ fN : ℝ → (Fin (N - 1) → ℝ) → (Fin (N - 1) → ℝ) → ℝ,
        Continuous (fun p : ℝ × (Fin (N - 1) → ℝ) × (Fin (N - 1) → ℝ) ↦ fN p.1 p.2.1 p.2.2) ∧
        (∃ C : ℝ, 0 ≤ C ∧ ∀ x v uPrev,
          |fN x v uPrev| ≤ C * (1 + |x| + ∑ i, |v i| + ∑ i, |uPrev i|)) ∧
        ∀ x v u, α * (∑ i : Fin (N - 1), u ⟨i.val, by omega⟩ ^ 2 +
          (fN x v (fun i ↦ u ⟨i.val, by omega⟩) + u ⟨N - 1, by omega⟩) ^ 2) ≤ costFn x v u) :
    let μ := teamRefMeasure hN hP₀ hR
    let Adm : (Fin N → ℝ → ℝ) → Prop := fun γ ↦
      (∀ j, Measurable (γ j)) ∧
        ∀ j, MemLp (fun w ↦ m2Actions hN obsDrift γ w j) 2 (Measure.pi μ)
    let Cost : (Fin N → ℝ → ℝ) → ℝ := fun γ ↦
      ∫ w, costFn (w ⟨0, by omega⟩) (fun i ↦ w ⟨i.val + 1, by omega⟩)
        (m2Actions hN obsDrift γ w) ∂Measure.pi μ
    ∃ γ : Fin N → ℝ → ℝ, Adm γ ∧
      Cost γ = sInf {J : ℝ | ∃ γ', Adm γ' ∧ J = Cost γ'} := by
  intro μ Adm Cost
  obtain ⟨K_up, _, hUpper⟩ := hCostUpper
  obtain ⟨α, hα, fN, hfN_cont, ⟨Cf, hCf, hfN_growth⟩, hCoer⟩ := hCostCoercive
  obtain ⟨A, B, hA_pos, _, hSqBound⟩ :=
    sum_sq_le_of_terminal_coercive hN hα hCf hfN_growth hCoer
  let exogSq : (Fin N → ℝ) → ℝ := fun w ↦
    1 + (w ⟨0, by omega⟩) ^ 2 + ∑ i : Fin (N - 1), (w ⟨i.val + 1, by omega⟩) ^ 2
  have hexog_int : Integrable exogSq (Measure.pi μ) :=
    ((integrable_const 1).fun_add
      (integrable_coord_sq_teamRef hN hP₀ hR ⟨0, by omega⟩)).fun_add
      (integrable_sum_finset (Measure.pi μ) Finset.univ fun (i : Fin (N - 1)) _ ↦
        integrable_coord_sq_teamRef hN hP₀ hR ⟨i.val + 1, by omega⟩)
  have hcost_meas : ∀ {γ : Fin N → ℝ → ℝ}, (∀ j, Measurable (γ j)) →
      Measurable (fun w : Fin N → ℝ ↦
        costFn (w ⟨0, by omega⟩) (fun i ↦ w ⟨i.val + 1, by omega⟩)
          (m2Actions hN obsDrift γ w)) := fun hγ ↦
    hCostCont.measurable.comp ((measurable_pi_apply (⟨0, by omega⟩ : Fin N)).prodMk
      ((Measurable.of_eval fun i : Fin (N - 1) ↦
        measurable_pi_apply (⟨i.val + 1, by omega⟩ : Fin N)).prodMk
        (measurable_m2Actions hN obsDrift hDriftCont hγ)))
  have hcost_int_of_adm : ∀ {γ : Fin N → ℝ → ℝ}, Adm γ →
      Integrable (fun w ↦ costFn (w ⟨0, by omega⟩) (fun i ↦ w ⟨i.val + 1, by omega⟩)
        (m2Actions hN obsDrift γ w)) (Measure.pi μ) := by
    intro γ hγ
    have hu_int : Integrable (fun w ↦ ∑ j : Fin N, (m2Actions hN obsDrift γ w j) ^ 2)
        (Measure.pi μ) :=
      integrable_sum_finset (Measure.pi μ) Finset.univ fun j _ ↦
        (memLp_two_iff_integrable_sq
          (measurable_m2ActionVal hN obsDrift hDriftCont hγ.1 j.val).aestronglyMeasurable).mp
          (hγ.2 j)
    refine Integrable.mono' ((hexog_int.fun_add hu_int).const_mul K_up)
      (hcost_meas hγ.1).aestronglyMeasurable (Filter.Eventually.of_forall fun w ↦ ?_)
    rw [Real.norm_of_nonneg (hCostNonneg _ _ _)]
    exact hUpper (w ⟨0, by omega⟩) (fun i ↦ w ⟨i.val + 1, by omega⟩) (m2Actions hN obsDrift γ w)
  have hadm_of_lintegral_lt_top : ∀ {γ : Fin N → ℝ → ℝ}, (∀ j, Measurable (γ j)) →
      ∫⁻ w, ENNReal.ofReal (costFn (w ⟨0, by omega⟩) (fun i ↦ w ⟨i.val + 1, by omega⟩)
        (m2Actions hN obsDrift γ w)) ∂Measure.pi μ < ⊤ → Adm γ := by
    intro γ hγ hlt
    have hcost_int : Integrable (fun w ↦ costFn (w ⟨0, by omega⟩)
        (fun i ↦ w ⟨i.val + 1, by omega⟩) (m2Actions hN obsDrift γ w)) (Measure.pi μ) :=
      ⟨(hcost_meas hγ).aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal
          (Filter.Eventually.of_forall fun _ ↦ hCostNonneg _ _ _)).mpr hlt⟩
    have hdom_int : Integrable (fun w ↦
        A * costFn (w ⟨0, by omega⟩) (fun i ↦ w ⟨i.val + 1, by omega⟩)
          (m2Actions hN obsDrift γ w) + B * exogSq w) (Measure.pi μ) :=
      (hcost_int.const_mul A).fun_add (hexog_int.const_mul B)
    refine ⟨hγ, fun j ↦ (memLp_two_iff_integrable_sq
      (measurable_m2ActionVal hN obsDrift hDriftCont hγ j.val).aestronglyMeasurable).mpr ?_⟩
    refine Integrable.mono' hdom_int
      ((measurable_m2ActionVal hN obsDrift hDriftCont hγ j.val).pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun w ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hsingle : (m2Actions hN obsDrift γ w j) ^ 2 ≤
        ∑ l : Fin N, (m2Actions hN obsDrift γ w l) ^ 2 :=
      Finset.single_le_sum (f := fun l : Fin N ↦ (m2Actions hN obsDrift γ w l) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
    exact hsingle.trans (hSqBound (w ⟨0, by omega⟩) (fun i ↦ w ⟨i.val + 1, by omega⟩)
      (m2Actions hN obsDrift γ w))
  have hadm_zero : Adm (fun _ _ ↦ 0) := by
    refine ⟨fun _ ↦ measurable_const, fun j ↦ ?_⟩
    have h0 : (fun w ↦ m2Actions hN obsDrift (fun _ _ ↦ 0) w j) = 0 :=
      funext fun w ↦ m2Actions_zero_policy hN obsDrift w j
    rw [h0]
    exact MemLp.zero
  let S : Set ℝ := {J : ℝ | ∃ γ', Adm γ' ∧ J = Cost γ'}
  have hS_ne : S.Nonempty := ⟨Cost (fun _ _ ↦ 0), ⟨fun _ _ ↦ 0, hadm_zero, rfl⟩⟩
  have hS_bdd : BddBelow S := ⟨0, fun J hJ ↦ by
    rcases hJ with ⟨γ', _, rfl⟩
    exact integral_nonneg fun _ ↦ hCostNonneg _ _ _⟩
  set Jstar : ℝ := sInf S
  have hJstar_nn : 0 ≤ Jstar := le_csInf hS_ne fun J hJ ↦ by
    rcases hJ with ⟨γ', _, rfl⟩
    exact integral_nonneg fun _ ↦ hCostNonneg _ _ _
  have hmin_ex : ∀ n : ℕ, ∃ γ : Fin N → ℝ → ℝ,
      Adm γ ∧ Cost γ < Jstar + 1 / ((n : ℝ) + 1) := fun n ↦ by
    have hlt : Jstar < Jstar + 1 / ((n : ℝ) + 1) := by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    obtain ⟨J, ⟨γ, hγ_adm, rfl⟩, hJ_lt⟩ := exists_lt_of_csInf_lt hS_ne hlt
    exact ⟨γ, hγ_adm, hJ_lt⟩
  choose γ_seq hγ_adm hγ_cost using hmin_ex
  let Cu : ℝ := A * (Jstar + 1) + B * ∫ w, exogSq w ∂Measure.pi μ
  have hexog_int_nn : 0 ≤ ∫ w, exogSq w ∂Measure.pi μ :=
    integral_nonneg fun w ↦ by
      dsimp [exogSq]
      positivity
  have hCu_nn : 0 ≤ Cu := by
    dsimp [Cu]
    positivity
  have hu_sq_int_le : ∀ n : ℕ,
      ∫ w, (∑ j : Fin N, (m2Actions hN obsDrift (γ_seq n) w j) ^ 2) ∂Measure.pi μ ≤ Cu := by
    intro n
    have hu_sum_int : Integrable (fun w ↦ ∑ j : Fin N, (m2Actions hN obsDrift (γ_seq n) w j) ^ 2)
        (Measure.pi μ) :=
      integrable_sum_finset (Measure.pi μ) Finset.univ fun j _ ↦
        (memLp_two_iff_integrable_sq
          (measurable_m2ActionVal hN obsDrift hDriftCont
            (hγ_adm n).1 j.val).aestronglyMeasurable).mp ((hγ_adm n).2 j)
    have hc_int := hcost_int_of_adm (hγ_adm n)
    have hint_le : ∫ w, (∑ j : Fin N, (m2Actions hN obsDrift (γ_seq n) w j) ^ 2) ∂Measure.pi μ ≤
        ∫ w, (A * costFn (w ⟨0, by omega⟩) (fun i ↦ w ⟨i.val + 1, by omega⟩)
          (m2Actions hN obsDrift (γ_seq n) w) + B * exogSq w) ∂Measure.pi μ :=
      integral_mono hu_sum_int ((hc_int.const_mul A).fun_add (hexog_int.const_mul B)) fun w ↦
        hSqBound _ _ _
    rw [integral_add (hc_int.const_mul A) (hexog_int.const_mul B),
      integral_const_mul, integral_const_mul] at hint_le
    have hcost_n : Cost (γ_seq n) ≤ Jstar + 1 := by
      have h1 : 1 / ((n : ℝ) + 1) ≤ 1 :=
        div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
      linarith [hγ_cost n]
    dsimp only [Cost] at hcost_n
    dsimp only [Cu]
    nlinarith [hA_pos.le]
  have hu_lintegral_le : ∀ (n : ℕ) (j : Fin N),
      ∫⁻ w, ENNReal.ofReal ((m2Actions hN obsDrift (γ_seq n) w j) ^ 2) ∂Measure.pi μ ≤
        ENNReal.ofReal Cu := by
    intro n j
    have hj_int : Integrable (fun w ↦ (m2Actions hN obsDrift (γ_seq n) w j) ^ 2) (Measure.pi μ) :=
      (memLp_two_iff_integrable_sq
        (measurable_m2ActionVal hN obsDrift hDriftCont
          (hγ_adm n).1 j.val).aestronglyMeasurable).mp ((hγ_adm n).2 j)
    have hsum_int : Integrable (fun w ↦ ∑ l : Fin N, (m2Actions hN obsDrift (γ_seq n) w l) ^ 2)
        (Measure.pi μ) :=
      integrable_sum_finset (Measure.pi μ) Finset.univ fun l _ ↦
        (memLp_two_iff_integrable_sq
          (measurable_m2ActionVal hN obsDrift hDriftCont
            (hγ_adm n).1 l.val).aestronglyMeasurable).mp ((hγ_adm n).2 l)
    rw [← ofReal_integral_eq_lintegral_ofReal hj_int
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    exact (integral_mono hj_int hsum_int fun w ↦
      Finset.single_le_sum (f := fun l : Fin N ↦ (m2Actions hN obsDrift (γ_seq n) w l) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans (hu_sq_int_le n)
  have htight_act : ∀ j : Fin N,
      IsTightMeasureSet (Set.range fun n : ℕ ↦ (μ j).map (γ_seq n j)) := by
    intro j
    by_cases hj0 : j.val = 0
    · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
      rw [hj_eq]
      have hμ0 : μ ⟨0, by omega⟩ = gaussianReal 0 ⟨P₀, hP₀.le⟩ := teamRefMeasure_zero hN hP₀ hR
      refine isTightMeasureSet_map_of_shifted_sq_lintegral_bdd μ ⟨0, by omega⟩ hP₀ hμ0
        (s := fun _ _ ↦ 0) (fun _ ↦ measurable_const) (fun _ _ _ ↦ rfl) le_rfl
        (fun _ ↦ by simp) (fun n ↦ (hγ_adm n).1 ⟨0, by omega⟩) hCu_nn fun n ↦ ?_
      have heq : ∀ w : Fin N → ℝ,
          ENNReal.ofReal ((γ_seq n ⟨0, by omega⟩ (0 + w ⟨0, by omega⟩)) ^ 2) =
          ENNReal.ofReal ((m2Actions hN obsDrift (γ_seq n) w ⟨0, by omega⟩) ^ 2) := fun w ↦ by
        simp
      rw [lintegral_congr heq]
      exact hu_lintegral_le n ⟨0, by omega⟩
    · let i : Fin (N - 1) := ⟨j.val - 1, by omega⟩
      have hi_val : i.val = j.val - 1 := rfl
      have hj_eq : j = ⟨i.val + 1, by omega⟩ := Fin.eq_mk_iff_val_eq.mpr (by omega)
      rw [hj_eq]
      have hμi : μ ⟨i.val + 1, by omega⟩ = gaussianReal 0 ⟨R i, (hR i).le⟩ :=
        teamRefMeasure_succ hN hP₀ hR i
      obtain ⟨Ci, hCi_nn, hCi_growth⟩ := hDriftGrowth i
      let s_seq : ℕ → (Fin N → ℝ) → ℝ := fun n w ↦
        obsDrift i (w ⟨0, by omega⟩)
          (fun l : Fin (i.val + 1) ↦ m2Actions hN obsDrift (γ_seq n) w ⟨l.val, by omega⟩)
      have hs_meas : ∀ n, Measurable (s_seq n) := fun n ↦
        (hDriftCont i).measurable.comp ((measurable_pi_apply (⟨0, by omega⟩ : Fin N)).prodMk
          (Measurable.of_eval fun l : Fin (i.val + 1) ↦
            measurable_m2ActionVal hN obsDrift hDriftCont (hγ_adm n).1 l.val))
      have hs_indep : ∀ n w z,
          s_seq n (Function.update w ⟨i.val + 1, by omega⟩ z) = s_seq n w := by
        intro n w z
        dsimp only [s_seq]
        have hw0 : Function.update w ⟨i.val + 1, by omega⟩ z ⟨0, by omega⟩ =
            w ⟨0, by omega⟩ :=
          Function.update_of_ne (Fin.ne_of_val_ne (Nat.zero_ne_add_one i.val)) z w
        rw [hw0]
        congr 1
        funext l
        exact m2ActionVal_congr_le hN obsDrift (γ_seq n) l.val fun q hq ↦
          Function.update_of_ne
            (Fin.ne_of_val_ne (Nat.ne_of_lt (Nat.lt_of_le_of_lt hq l.isLt))) z w
      let Cs : ℝ := Ci * ((1 + (N : ℝ)) + ∫ w, exogSq w ∂Measure.pi μ + Cu)
      have hCs_nn : 0 ≤ Cs := by
        dsimp [Cs]
        positivity
      have hs_bdd : ∀ n, ∫⁻ w, ENNReal.ofReal |s_seq n w| ∂Measure.pi μ ≤ ENNReal.ofReal Cs := by
        intro n
        have hu_sum_int : Integrable
            (fun w ↦ ∑ q : Fin N, (m2Actions hN obsDrift (γ_seq n) w q) ^ 2) (Measure.pi μ) :=
          integrable_sum_finset (Measure.pi μ) Finset.univ fun q _ ↦
            (memLp_two_iff_integrable_sq
              (measurable_m2ActionVal hN obsDrift hDriftCont
                (hγ_adm n).1 q.val).aestronglyMeasurable).mp ((hγ_adm n).2 q)
        let domFn : (Fin N → ℝ) → ℝ := fun w ↦
          Ci * ((1 + (N : ℝ)) + exogSq w +
            ∑ q : Fin N, (m2Actions hN obsDrift (γ_seq n) w q) ^ 2)
        have hdom_int : Integrable domFn (Measure.pi μ) :=
          (((integrable_const (1 + (N : ℝ))).fun_add hexog_int).fun_add hu_sum_int).const_mul Ci
        have hpt_dom : ∀ w, |s_seq n w| ≤ domFn w := by
          intro w
          have hg := hCi_growth (w ⟨0, by omega⟩)
            (fun l : Fin (i.val + 1) ↦ m2Actions hN obsDrift (γ_seq n) w ⟨l.val, by omega⟩)
          refine hg.trans (mul_le_mul_of_nonneg_left ?_ hCi_nn)
          have hx_abs : |w ⟨0, by omega⟩| ≤ 1 + (w ⟨0, by omega⟩) ^ 2 := by
            have hsq : |w ⟨0, by omega⟩| ^ 2 = (w ⟨0, by omega⟩) ^ 2 := sq_abs _
            nlinarith [sq_nonneg (|w ⟨0, by omega⟩| - 1)]
          have hexog_ge : 1 + (w ⟨0, by omega⟩) ^ 2 ≤ exogSq w := by
            have hv_sum_nn : 0 ≤ ∑ q : Fin (N - 1), (w ⟨q.val + 1, by omega⟩) ^ 2 :=
              Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
            dsimp [exogSq]
            linarith
          let emb : Fin (i.val + 1) ↪ Fin N :=
            { toFun := fun l ↦ ⟨l.val, by omega⟩
              inj' := fun l₁ l₂ h ↦ by
                dsimp only at h
                exact Fin.ext (congrArg (Fin.val : Fin N → ℕ) h) }
          have hsub_sum : ∑ l : Fin (i.val + 1),
              |m2Actions hN obsDrift (γ_seq n) w ⟨l.val, by omega⟩| ≤
              ∑ q : Fin N, |m2Actions hN obsDrift (γ_seq n) w q| := by
            change ∑ l : Fin (i.val + 1), |m2Actions hN obsDrift (γ_seq n) w (emb l)| ≤ _
            rw [← Finset.sum_map Finset.univ emb
              (fun q : Fin N ↦ |m2Actions hN obsDrift (γ_seq n) w q|)]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun _ _ _ ↦ abs_nonneg _
          have hact_abs : ∑ q : Fin N, |m2Actions hN obsDrift (γ_seq n) w q| ≤
              (N : ℝ) + ∑ q : Fin N, (m2Actions hN obsDrift (γ_seq n) w q) ^ 2 := by
            calc
              ∑ q : Fin N, |m2Actions hN obsDrift (γ_seq n) w q|
                ≤ ∑ q : Fin N, (1 + (m2Actions hN obsDrift (γ_seq n) w q) ^ 2) := by
                  refine Finset.sum_le_sum fun q _ ↦ ?_
                  have hsq : |m2Actions hN obsDrift (γ_seq n) w q| ^ 2 =
                      (m2Actions hN obsDrift (γ_seq n) w q) ^ 2 := sq_abs _
                  nlinarith [sq_nonneg (|m2Actions hN obsDrift (γ_seq n) w q| - 1)]
              _ = (N : ℝ) + ∑ q : Fin N, (m2Actions hN obsDrift (γ_seq n) w q) ^ 2 := by
                  rw [Finset.sum_add_distrib]
                  simp
          linarith
        have hs_int : Integrable (fun w ↦ |s_seq n w|) (Measure.pi μ) :=
          Integrable.mono' hdom_int (hs_meas n).norm.aestronglyMeasurable
            (Filter.Eventually.of_forall fun w ↦ by
              rw [Real.norm_of_nonneg (abs_nonneg _)]
              exact hpt_dom w)
        rw [← ofReal_integral_eq_lintegral_ofReal hs_int
          (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)]
        apply ENNReal.ofReal_le_ofReal
        have hint_dom : ∫ w, domFn w ∂Measure.pi μ ≤ Cs := by
          have h1 : Integrable (fun w : Fin N → ℝ ↦ (1 + (N : ℝ)) + exogSq w) (Measure.pi μ) :=
            (integrable_const (1 + (N : ℝ))).fun_add hexog_int
          have heq_dom : ∫ w, domFn w ∂Measure.pi μ =
              Ci * ((1 + (N : ℝ)) + ∫ w, exogSq w ∂Measure.pi μ +
                ∫ w, (∑ q : Fin N, (m2Actions hN obsDrift (γ_seq n) w q) ^ 2) ∂Measure.pi μ) := by
            dsimp only [domFn]
            rw [integral_const_mul]
            congr 1
            rw [integral_add h1 hu_sum_int, integral_add (integrable_const (1 + (N : ℝ))) hexog_int,
              integral_const]
            simp
          rw [heq_dom]
          dsimp only [Cs]
          have hadd_le : (1 + (N : ℝ)) + ∫ w, exogSq w ∂Measure.pi μ +
              ∫ w, (∑ q : Fin N, (m2Actions hN obsDrift (γ_seq n) w q) ^ 2) ∂Measure.pi μ ≤
              (1 + (N : ℝ)) + ∫ w, exogSq w ∂Measure.pi μ + Cu := by
            linarith [hu_sq_int_le n]
          exact mul_le_mul_of_nonneg_left hadd_le hCi_nn
        exact (integral_mono hs_int hdom_int hpt_dom).trans hint_dom
      refine isTightMeasureSet_map_of_shifted_sq_lintegral_bdd μ ⟨i.val + 1, by omega⟩ (hR i) hμi
        hs_meas hs_indep hCs_nn hs_bdd
        (fun n ↦ (hγ_adm n).1 ⟨i.val + 1, by omega⟩) hCu_nn fun n ↦ ?_
      have heq : ∀ w : Fin N → ℝ,
          ENNReal.ofReal ((γ_seq n ⟨i.val + 1, by omega⟩
            (s_seq n w + w ⟨i.val + 1, by omega⟩)) ^ 2) =
          ENNReal.ofReal ((m2Actions hN obsDrift (γ_seq n) w ⟨i.val + 1, by omega⟩) ^ 2) :=
        fun w ↦ by
          congr 1
          congr 1
          exact (m2ActionVal_succ hN obsDrift (γ_seq n) (w ⟨0, by omega⟩)
            (fun q ↦ w ⟨q.val + 1, by omega⟩) (by omega)).symm
      rw [lintegral_congr heq]
      exact hu_lintegral_le n ⟨i.val + 1, by omega⟩
  let Q_seq : ℕ → Fin N → ProbabilityMeasure (ℝ × ℝ) := fun n j ↦
    graphProbMeasure (μ j) ((hγ_adm n).1 j)
  have hK_comp : IsCompact (Set.univ.pi fun j : Fin N ↦
      closure (Set.range fun n : ℕ ↦ Q_seq n j)) := by
    refine isCompact_univ_pi fun j ↦ isCompact_closure_of_isTightMeasureSet ?_
    have hset_eq : {x : Measure (ℝ × ℝ) |
        ∃ ν ∈ Set.range (fun n : ℕ ↦ Q_seq n j), (ν : Measure (ℝ × ℝ)) = x} =
        Set.range (fun n : ℕ ↦ (μ j).map (fun y ↦ (y, γ_seq n j y))) := by
      ext x
      simp only [mem_ofPred_eq, Set.mem_range, exists_exists_eq_and, Q_seq, coe_graphProbMeasure]
    rw [hset_eq]
    exact isTightMeasureSet_graph_range (μ j) (fun n ↦ (hγ_adm n).1 j) (htight_act j)
  obtain ⟨Q_inf, _, φ, hφ_mono, hφ_tendsto⟩ :=
    hK_comp.tendsto_subseq fun n j _ ↦ subset_closure ⟨n, rfl⟩
  have hQ_coord : ∀ j : Fin N, Tendsto (fun k ↦ Q_seq (φ k) j) atTop (𝓝 (Q_inf j)) :=
    fun j ↦ (continuous_apply j).tendsto Q_inf |>.comp hφ_tendsto
  have hQ_fst : ∀ j : Fin N, (Q_inf j : Measure (ℝ × ℝ)).fst = μ j := by
    intro j
    have hmap_cont : Continuous (fun ν : ProbabilityMeasure (ℝ × ℝ) ↦ ν.map Prod.fst) :=
      ProbabilityMeasure.continuous_map continuous_fst
    have hlim1 : Tendsto (fun k ↦ (Q_seq (φ k) j).map Prod.fst) atTop
        (𝓝 ((Q_inf j).map Prod.fst)) :=
      (hmap_cont.tendsto (Q_inf j)).comp (hQ_coord j)
    let μj_pm : ProbabilityMeasure ℝ := ⟨μ j, inferInstance⟩
    have hconst : ∀ k : ℕ, (Q_seq (φ k) j).map Prod.fst = μj_pm := by
      intro k
      have heq_m : (((Q_seq (φ k) j).map Prod.fst : ProbabilityMeasure ℝ) : Measure ℝ) = μ j := by
        rw [ProbabilityMeasure.toMeasure_map]
        dsimp only [Q_seq]
        rw [coe_graphProbMeasure,
          Measure.map_map measurable_fst (measurable_id'.prodMk ((hγ_adm (φ k)).1 j))]
        exact Measure.map_id
      exact Subtype.ext heq_m
    simp_rw [hconst] at hlim1
    have heq_pm : (Q_inf j).map Prod.fst = μj_pm :=
      tendsto_nhds_unique hlim1 tendsto_const_nhds
    have heq_m := congrArg ProbabilityMeasure.toMeasure heq_pm
    rw [ProbabilityMeasure.toMeasure_map] at heq_m
    exact heq_m
  have hQ_cost : ∫⁻ ω, ENNReal.ofReal (staticCostReal hN R obsDrift costFn ω)
      ∂Measure.pi (fun j ↦ (Q_inf j : Measure (ℝ × ℝ))) ≤ ENNReal.ofReal Jstar := by
    have hport := lintegral_pi_le_liminf_of_tendsto_coord hQ_coord
      (continuous_staticCostReal hN R hDriftCont hCostCont)
      (staticCostReal_nonneg hN R obsDrift hCostNonneg)
    refine hport.trans ?_
    have hterm_eq : ∀ k : ℕ,
        ∫⁻ ω, ENNReal.ofReal (staticCostReal hN R obsDrift costFn ω)
          ∂Measure.pi (fun j ↦ (Q_seq (φ k) j : Measure (ℝ × ℝ))) =
        ENNReal.ofReal (Cost (γ_seq (φ k))) := by
      intro k
      simp only [Q_seq, coe_graphProbMeasure]
      rw [lintegral_staticCostReal_policyGraph_eq hN μ hR (teamRefMeasure_succ hN hP₀ hR)
        obsDrift hDriftCont hCostCont (hγ_adm (φ k)).1,
        ← ofReal_integral_eq_lintegral_ofReal (hcost_int_of_adm (hγ_adm (φ k)))
          (Filter.Eventually.of_forall fun _ ↦ hCostNonneg _ _ _)]
    simp_rw [hterm_eq]
    have hle_seq : ∀ᶠ k : ℕ in atTop,
        ENNReal.ofReal (Cost (γ_seq (φ k))) ≤ ENNReal.ofReal (Jstar + 1 / ((k : ℝ) + 1)) := by
      refine Filter.Eventually.of_forall fun k ↦ ENNReal.ofReal_le_ofReal ?_
      have hk_le : (k : ℝ) + 1 ≤ (φ k : ℝ) + 1 :=
        add_le_add_left (Nat.cast_le.mpr (hφ_mono.id_le k)) 1
      have hdiv_le : 1 / ((φ k : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) hk_le
      linarith [hγ_cost (φ k)]
    have hlim_rhs : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (Jstar + 1 / ((k : ℝ) + 1)))
        atTop (𝓝 (ENNReal.ofReal Jstar)) := by
      have hreal : Tendsto (fun k : ℕ ↦ Jstar + 1 / ((k : ℝ) + 1)) atTop (𝓝 (Jstar + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
      rw [add_zero] at hreal
      exact (ENNReal.continuous_ofReal.tendsto Jstar).comp hreal
    exact (liminf_le_liminf hle_seq).trans (le_of_eq hlim_rhs.liminf_eq)
  obtain ⟨γ_star, hγ_star_meas, hγ_star_le⟩ :=
    purify_all_stages hN μ hR (teamRefMeasure_succ hN hP₀ hR) obsDrift hDriftCont
      costFn hCostCont ⟨α, hα, fN, hfN_cont, hCoer⟩ Q_inf hQ_fst
  have hstar_lint : ∫⁻ w, ENNReal.ofReal (costFn (w ⟨0, by omega⟩)
      (fun i ↦ w ⟨i.val + 1, by omega⟩) (m2Actions hN obsDrift γ_star w)) ∂Measure.pi μ ≤
      ENNReal.ofReal Jstar :=
    hγ_star_le.trans hQ_cost
  have hγ_star_adm : Adm γ_star :=
    hadm_of_lintegral_lt_top hγ_star_meas (hstar_lint.trans_lt ENNReal.ofReal_lt_top)
  refine ⟨γ_star, hγ_star_adm, le_antisymm ?_ ?_⟩
  · have hstar_eq := ofReal_integral_eq_lintegral_ofReal (hcost_int_of_adm hγ_star_adm)
      (Filter.Eventually.of_forall fun _ ↦ hCostNonneg _ _ _)
    have hcost_nn : 0 ≤ Cost γ_star := integral_nonneg fun _ ↦ hCostNonneg _ _ _
    rw [← hstar_eq] at hstar_lint
    exact (ENNReal.ofReal_le_ofReal_iff hJstar_nn).mp hstar_lint
  · exact csInf_le hS_bdd ⟨γ_star, hγ_star_adm, rfl⟩

/-! ### 3. General Probability Space Transport -/

/-- **Existence of an optimal deterministic Borel policy on any probability space `(Ω, P)`**
carrying independent Gaussian initial state `X₀` and observation noises `V`. -/
theorem exists_optimal_policy_sequentialGaussianTeam_m2
    {N : ℕ} (hN : 2 ≤ N) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {P₀ : ℝ} (hP₀ : 0 < P₀) {R : Fin (N - 1) → ℝ} (hR : ∀ i, 0 < R i)
    {X₀ : Ω → ℝ} {V : Fin (N - 1) → Ω → ℝ}
    (hX₀ : HasLaw X₀ (gaussianReal 0 ⟨P₀, hP₀.le⟩) P)
    (hV : ∀ i, HasLaw (V i) (gaussianReal 0 ⟨R i, (hR i).le⟩) P)
    (hindep : iIndepFun (Option.elim · X₀ V) P)
    (obsDrift : ∀ i : Fin (N - 1), ℝ → (Fin (i.val + 1) → ℝ) → ℝ)
    (hDriftCont : ∀ i, Continuous (fun p : ℝ × (Fin (i.val + 1) → ℝ) ↦ obsDrift i p.1 p.2))
    (hDriftGrowth : ∀ i, ∃ C : ℝ, 0 ≤ C ∧
      ∀ x u, |obsDrift i x u| ≤ C * (1 + |x| + ∑ j, |u j|))
    (costFn : ℝ → (Fin (N - 1) → ℝ) → (Fin N → ℝ) → ℝ)
    (hCostCont : Continuous (fun p : ℝ × (Fin (N - 1) → ℝ) × (Fin N → ℝ) ↦
      costFn p.1 p.2.1 p.2.2))
    (hCostNonneg : ∀ x v u, 0 ≤ costFn x v u)
    (hCostUpper : ∃ K : ℝ, 0 ≤ K ∧ ∀ x v u,
      costFn x v u ≤ K * (1 + x ^ 2 + ∑ i, v i ^ 2 + ∑ j, u j ^ 2))
    (hCostCoercive : ∃ α : ℝ, 0 < α ∧
      ∃ fN : ℝ → (Fin (N - 1) → ℝ) → (Fin (N - 1) → ℝ) → ℝ,
        Continuous (fun p : ℝ × (Fin (N - 1) → ℝ) × (Fin (N - 1) → ℝ) ↦ fN p.1 p.2.1 p.2.2) ∧
        (∃ C : ℝ, 0 ≤ C ∧ ∀ x v uPrev,
          |fN x v uPrev| ≤ C * (1 + |x| + ∑ i, |v i| + ∑ i, |uPrev i|)) ∧
        ∀ x v u, α * (∑ i : Fin (N - 1), u ⟨i.val, by omega⟩ ^ 2 +
          (fN x v (fun i ↦ u ⟨i.val, by omega⟩) + u ⟨N - 1, by omega⟩) ^ 2) ≤ costFn x v u) :
    let AdmΩ : (Fin N → ℝ → ℝ) → Prop := fun γ ↦
      (∀ j, Measurable (γ j)) ∧
        ∀ j : Fin N, MemLp (fun ω ↦ m2ActionVal hN obsDrift γ (X₀ ω) (fun i ↦ V i ω) j.val) 2 P
    let CostΩ : (Fin N → ℝ → ℝ) → ℝ := fun γ ↦
      ∫ ω, costFn (X₀ ω) (fun i ↦ V i ω)
        (fun j ↦ m2ActionVal hN obsDrift γ (X₀ ω) (fun i ↦ V i ω) j.val) ∂P
    ∃ γ : Fin N → ℝ → ℝ, AdmΩ γ ∧
      CostΩ γ = sInf {J : ℝ | ∃ γ', AdmΩ γ' ∧ J = CostΩ γ'} := by
  intro AdmΩ CostΩ
  let μ := teamRefMeasure hN hP₀ hR
  let finToOpt : Fin N → Option (Fin (N - 1)) := fun j ↦
    if hj : j.val = 0 then none else some ⟨j.val - 1, by omega⟩
  have hfinToOpt_inj : Function.Injective finToOpt := by
    intro j₁ j₂ heq
    dsimp only [finToOpt] at heq
    by_cases h1 : j₁.val = 0
    · by_cases h2 : j₂.val = 0
      · exact Fin.ext (by omega)
      · rw [dite_eq_left h1, dite_eq_right h2] at heq
        cases heq
    · by_cases h2 : j₂.val = 0
      · rw [dite_eq_right h1, dite_eq_left h2] at heq
        cases heq
      · rw [dite_eq_right h1, dite_eq_right h2] at heq
        have hv := congrArg Fin.val (Option.some.inj heq)
        dsimp at hv
        exact Fin.ext (by omega)
  let W : Ω → (Fin N → ℝ) := fun ω j ↦ Option.elim (finToOpt j) X₀ V ω
  have hW_zero : ∀ ω, W ω ⟨0, by omega⟩ = X₀ ω := fun ω ↦ by
    dsimp [W, finToOpt]
  have hW_succ : ∀ ω (i : Fin (N - 1)), W ω ⟨i.val + 1, by omega⟩ = V i ω := fun ω i ↦ by
    have hne : ¬ (⟨i.val + 1, by omega⟩ : Fin N).val = 0 := Nat.succ_ne_zero i.val
    have hopt : finToOpt ⟨i.val + 1, by omega⟩ = some i := by
      dsimp only [finToOpt]
      rw [dite_eq_right hne]
      congr 1
    dsimp only [W]
    rw [hopt]
    rfl
  have hW_coord_aemeas : ∀ j : Fin N, AEMeasurable (fun ω ↦ W ω j) P := by
    intro j
    by_cases hj : j.val = 0
    · have hj0 : j = ⟨0, by omega⟩ := Fin.ext hj
      rw [hj0]
      exact hX₀.aemeasurable
    · let i : Fin (N - 1) := ⟨j.val - 1, by omega⟩
      have hi_val : i.val = j.val - 1 := rfl
      have hji : j = ⟨i.val + 1, by omega⟩ := Fin.eq_mk_iff_val_eq.mpr (by omega)
      rw [hji]
      have hfn : (fun ω ↦ W ω ⟨i.val + 1, by omega⟩) = V i := funext fun ω ↦ hW_succ ω i
      rw [hfn]
      exact (hV i).aemeasurable
  have hW_aemeas : AEMeasurable W P := AEMeasurable.of_eval hW_coord_aemeas
  have hW_map : P.map W = Measure.pi μ := by
    have hindepW : iIndepFun (fun j ω ↦ W ω j) P := hindep.precomp hfinToOpt_inj
    rw [hindepW.map_fun_eq_pi_map hW_coord_aemeas]
    congr 1
    funext j
    by_cases hj : j.val = 0
    · have hj0 : j = ⟨0, by omega⟩ := Fin.ext hj
      rw [hj0]
      dsimp [μ]
      rw [teamRefMeasure_zero]
      exact hX₀.map_eq
    · let i : Fin (N - 1) := ⟨j.val - 1, by omega⟩
      have hi_val : i.val = j.val - 1 := rfl
      have hji : j = ⟨i.val + 1, by omega⟩ := Fin.eq_mk_iff_val_eq.mpr (by omega)
      rw [hji]
      dsimp [μ]
      rw [teamRefMeasure_succ]
      have hfn : (fun ω ↦ W ω ⟨i.val + 1, by omega⟩) = V i := funext fun ω ↦ hW_succ ω i
      rw [hfn]
      exact (hV i).map_eq
  let AdmRef : (Fin N → ℝ → ℝ) → Prop := fun γ ↦
    (∀ j, Measurable (γ j)) ∧
      ∀ j, MemLp (fun w ↦ m2Actions hN obsDrift γ w j) 2 (Measure.pi μ)
  let CostRef : (Fin N → ℝ → ℝ) → ℝ := fun γ ↦
    ∫ w, costFn (w ⟨0, by omega⟩) (fun i ↦ w ⟨i.val + 1, by omega⟩)
      (m2Actions hN obsDrift γ w) ∂Measure.pi μ
  have hadm_iff : ∀ γ : Fin N → ℝ → ℝ, AdmΩ γ ↔ AdmRef γ := by
    intro γ
    refine and_congr_right fun hγ ↦ forall_congr' fun j ↦ ?_
    have hcomp_eq : (fun ω ↦ m2ActionVal hN obsDrift γ (X₀ ω) (fun i ↦ V i ω) j.val) =
        (fun w : Fin N → ℝ ↦ m2Actions hN obsDrift γ w j) ∘ W := by
      funext ω
      dsimp only [Function.comp_apply, m2Actions_apply]
      rw [← hW_zero ω]
      have hv_fn : (fun i ↦ V i ω) = fun i ↦ W ω ⟨i.val + 1, by omega⟩ :=
        funext fun i ↦ (hW_succ ω i).symm
      rw [hv_fn]
    rw [hcomp_eq, ← hW_map]
    exact (memLp_map_measure_iff
      (measurable_m2ActionVal hN obsDrift hDriftCont hγ j.val).aestronglyMeasurable hW_aemeas).symm
  have hcost_eq : ∀ {γ : Fin N → ℝ → ℝ}, (∀ j, Measurable (γ j)) → CostΩ γ = CostRef γ := by
    intro γ hγ
    have hcost_w_meas : Measurable (fun w : Fin N → ℝ ↦
        costFn (w ⟨0, by omega⟩) (fun i ↦ w ⟨i.val + 1, by omega⟩)
          (m2Actions hN obsDrift γ w)) :=
      hCostCont.measurable.comp ((measurable_pi_apply (⟨0, by omega⟩ : Fin N)).prodMk
        ((Measurable.of_eval fun i : Fin (N - 1) ↦
          measurable_pi_apply (⟨i.val + 1, by omega⟩ : Fin N)).prodMk
          (measurable_m2Actions hN obsDrift hDriftCont hγ)))
    dsimp only [CostΩ, CostRef]
    rw [← hW_map, integral_map hW_aemeas hcost_w_meas.aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    have hv_fn : (fun i ↦ V i ω) = fun i ↦ W ω ⟨i.val + 1, by omega⟩ :=
      funext fun i ↦ (hW_succ ω i).symm
    have hact_fn : (fun j : Fin N ↦ m2ActionVal hN obsDrift γ (X₀ ω) (fun i ↦ V i ω) j.val) =
        m2Actions hN obsDrift γ (W ω) := by
      funext j
      rw [m2Actions_apply, hW_zero ω, hv_fn]
    rw [hact_fn, ← hW_zero ω, hv_fn]
  obtain ⟨γ_star, hγ_adm, hγ_opt⟩ :=
    exists_optimal_policy_canonical hN hP₀ hR obsDrift hDriftCont hDriftGrowth
      costFn hCostCont hCostNonneg hCostUpper hCostCoercive
  refine ⟨γ_star, (hadm_iff γ_star).mpr hγ_adm, ?_⟩
  have hset_eq : {J : ℝ | ∃ γ', AdmΩ γ' ∧ J = CostΩ γ'} =
      {J : ℝ | ∃ γ', AdmRef γ' ∧ J = CostRef γ'} := by
    ext J
    simp only [mem_ofPred_eq]
    constructor
    · rintro ⟨γ', hγ', rfl⟩
      exact ⟨γ', (hadm_iff γ').mp hγ', hcost_eq hγ'.1⟩
    · rintro ⟨γ', hγ', rfl⟩
      exact ⟨γ', (hadm_iff γ').mpr hγ', (hcost_eq hγ'.1).symm⟩
  have hP1 : (P Set.univ).toReal = 1 := by
    rw [measure_univ, ENNReal.toReal_one]
  rw [hcost_eq hγ_adm.1, hset_eq, ← one_mul (CostRef γ_star), ← hP1, hP1, one_mul]
  exact hγ_opt

end PaperLib.ProbabilityTheory
