/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.ConicConditionalGradient

import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic

/-!
# Structural Uniqueness, Dual Spectral Gap, and Active-Cluster Estimates for AGCG

Structural uniqueness of global minimizers, uniform dual-pairing spectral gaps outside active
weak-`*` neighborhoods, and active-cluster mass and forward-image deviation bounds for the
Accelerated Generalized Conditional Gradient (AGCG) method (Pieper and Walter,
*SIAM J. Control Optim.* 59 (2021), 78–104).

## Main declarations

* `Optimization.agcg_finset_partition`, `Optimization.agcg_cauchy_schwarz_weights`,
  `Optimization.agcg_linear_indep_lower`: disjoint weak-`*` neighborhood `Finset` partitioning,
  weighted finite Cauchy–Schwarz inequality, and `ℓ¹`-to-norm lower bound for linearly independent
  finite families.
* `Optimization.agcg_unique_minimizer`: global minimizer uniqueness under local strong convexity of
  `F` around `K x_bar`, finitely many extremal dual maximizers `Set.range uBar`, linear
  independence of `K ∘ uBar`, and strictly positive active weights.
* `Optimization.agcg_spectral_gap_outside`: uniform dual-pairing margin `δ₀ > 0` on extreme points
  outside open weak-`*` neighborhoods of the active maximizers `uBar j`.
* `Optimization.agcg_cluster_estimates`: `O(√r_k)` bounds on `‖K x_k - K x_bar‖`, active-cluster
  forward deviations, stray-atom norm, and cluster weight deviations `|m_j - lamBar j|`.
* `Optimization.agcg_l1_extremePoints_fin2`,
  `Optimization.agcg_unique_minimizer_euclideanFin2_witness`: explicit extreme points of the planar
  `ℓ¹` unit ball and a concrete 2D witness certifying uniqueness and positive spectral gap on
  `EuclideanSpace ℝ (Fin 2)`.
-/

@[expose] public section

noncomputable section

open Filter Function Metric Set Topology BigOperators
open scoped InnerProductSpace NNReal

namespace Optimization

/-! ### Disjoint neighborhood partitions, weighted Cauchy–Schwarz, and linear independence -/

section AlgebraicHelpers

/-- Weighted finite Cauchy–Schwarz inequality: for nonnegative weights `a` on `s`,
`(∑ i ∈ s, a i * b i) ^ 2 ≤ (∑ i ∈ s, a i) * (∑ i ∈ s, a i * b i ^ 2)`. -/
theorem agcg_cauchy_schwarz_weights {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) :
    (∑ i ∈ s, a i * b i) ^ 2 ≤ (∑ i ∈ s, a i) * (∑ i ∈ s, a i * b i ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun i ↦ Real.sqrt (a i))
    (fun i ↦ Real.sqrt (a i) * b i)
  have h1 : ∑ i ∈ s, Real.sqrt (a i) * (Real.sqrt (a i) * b i) = ∑ i ∈ s, a i * b i :=
    Finset.sum_congr rfl fun i hi ↦ by rw [← mul_assoc, Real.mul_self_sqrt (ha i hi)]
  have h2 : ∑ i ∈ s, (Real.sqrt (a i)) ^ 2 = ∑ i ∈ s, a i :=
    Finset.sum_congr rfl fun i hi ↦ Real.sq_sqrt (ha i hi)
  have h3 : ∑ i ∈ s, (Real.sqrt (a i) * b i) ^ 2 = ∑ i ∈ s, a i * b i ^ 2 :=
    Finset.sum_congr rfl fun i hi ↦ by rw [mul_pow, Real.sq_sqrt (ha i hi)]
  rw [h1, h2, h3] at hcs; exact hcs

end AlgebraicHelpers

section PartitionAndIndep

variable {V X Y : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Partition of a `Finset X` sum across pairwise-disjoint weak-`*` neighborhoods `W j`
(`j : Fin m`) and their joint complement. -/
theorem agcg_finset_partition {m : ℕ} {e : X ≃ₗᵢ[ℝ] StrongDual ℝ V}
    {W : Fin m → Set (WeakDual ℝ V)} [∀ j, DecidablePred (fun u ↦ agcgWeak e u ∈ W j)]
    (hW_disj : Pairwise (Function.onFun Disjoint W)) (A : Finset X) {G : Type*} [AddCommMonoid G]
    (f : X → G) :
    ∑ u ∈ A, f u =
      (∑ u ∈ A.filter (fun u ↦ ∀ j, agcgWeak e u ∉ W j), f u) +
      ∑ j : Fin m, ∑ u ∈ A.filter (fun u ↦ agcgWeak e u ∈ W j), f u := by
  classical
  let Aj : Fin m → Finset X := fun j ↦ A.filter (fun u ↦ agcgWeak e u ∈ W j)
  let A0 : Finset X := A.filter (fun u ↦ ∀ j, agcgWeak e u ∉ W j)
  have hA_disj : Pairwise (Function.onFun Disjoint Aj) := fun i j hij ↦
    Finset.disjoint_left.2 fun u hui huj ↦
      Set.disjoint_left.1 (hW_disj hij) (Finset.mem_filter.1 hui).2 (Finset.mem_filter.1 huj).2
  have hA0_disj : ∀ j, Disjoint A0 (Aj j) := fun j ↦
    Finset.disjoint_left.2 fun u hu0 huj ↦
      (Finset.mem_filter.1 hu0).2 j (Finset.mem_filter.1 huj).2
  have hpart : A = A0 ∪ Finset.univ.biUnion Aj := by
    ext u; simp only [A0, Aj, Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion,
      Finset.mem_univ, true_and]
    by_cases h : ∃ j, agcgWeak e u ∈ W j
    · obtain ⟨j, hj⟩ := h; exact ⟨fun hu ↦ Or.inr ⟨j, hu, hj⟩, fun h' ↦ by tauto⟩
    · push Not at h; exact ⟨fun hu ↦ Or.inl ⟨hu, h⟩, fun h' ↦ by tauto⟩
  calc ∑ u ∈ A, f u = ∑ u ∈ A0 ∪ Finset.univ.biUnion Aj, f u := by rw [← hpart]
    _ = (∑ u ∈ A0, f u) + ∑ u ∈ Finset.univ.biUnion Aj, f u :=
        Finset.sum_union ((Finset.disjoint_biUnion_right A0 Finset.univ Aj).2 fun j _ ↦ hA0_disj j)
    _ = (∑ u ∈ A0, f u) + ∑ j : Fin m, ∑ u ∈ Aj j, f u := by
        rw [Finset.sum_biUnion fun i _ j _ hij ↦ hA_disj hij]

/-- Quantitative `ℓ¹`-to-norm lower bound for a nonempty linearly independent family `v : Fin m → Y`
attained on the compact finite-dimensional `ℓ¹` unit sphere. -/
theorem agcg_linear_indep_lower {m : ℕ} (hm : 0 < m) (v : Fin m → Y)
    (hli : LinearIndependent ℝ v) :
    ∃ c_ind > 0, ∀ α : Fin m → ℝ, c_ind * (∑ j, |α j|) ≤ ‖∑ j, α j • v j‖ := by
  let S : Set (Fin m → ℝ) := {α | ∑ j, |α j| = 1}
  have hS_comp : IsCompact S := isCompact_of_isClosed_isBounded
    (isClosed_eq (by fun_prop) continuous_const)
    (Metric.isBounded_iff_subset_closedBall 0 |>.2 ⟨1, fun α hα ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro j
      have hj := Finset.single_le_sum (fun i _ ↦ abs_nonneg (α i)) (Finset.mem_univ j)
      have hα' : ∑ i, |α i| = 1 := hα; rw [Real.norm_eq_abs]; linarith⟩)
  have hS_ne : S.Nonempty := ⟨Pi.single ⟨0, hm⟩ 1, by
    change ∑ j, |(Pi.single (⟨0, hm⟩ : Fin m) (1 : ℝ) : Fin m → ℝ) j| = 1
    simp [Pi.single_apply, apply_ite abs]⟩
  obtain ⟨α₀, hα₀_mem, hα₀_min⟩ := hS_comp.exists_isMinOn hS_ne
    (show Continuous (fun α : Fin m → ℝ ↦ ‖∑ j, α j • v j‖) by fun_prop).continuousOn
  have hpos : 0 < ‖∑ j, α₀ j • v j‖ := norm_pos_iff.2 fun h0 ↦ by
    have hα0 := Fintype.linearIndependent_iff.1 hli α₀ h0
    have h1 : ∑ j, |α₀ j| = 1 := hα₀_mem
    have h2 : ∑ j, |α₀ j| = 0 := Finset.sum_eq_zero fun j _ ↦ by simp [hα0 j]
    linarith
  refine ⟨‖∑ j, α₀ j • v j‖, hpos, fun α ↦ ?_⟩
  set s : ℝ := ∑ j, |α j|
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun j _ ↦ abs_nonneg (α j)) with hs0 | hs_pos
  · have hα0 : ∀ j, α j = 0 := fun j ↦ abs_eq_zero.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ abs_nonneg (α i)).1 hs0.symm j
        (Finset.mem_univ j))
    simp [s, hα0]
  · have hmem : (s⁻¹ • α) ∈ S := by
      change ∑ j, |s⁻¹ * α j| = 1; simp only [abs_mul, abs_inv, ← Finset.mul_sum]
      rw [abs_of_pos hs_pos]; exact inv_mul_cancel₀ hs_pos.ne'
    have hmin := isMinOn_iff.1 hα₀_min _ hmem
    rw [show ∑ j, (s⁻¹ • α) j • v j = s⁻¹ • ∑ j, α j • v j by simp [Finset.smul_sum, mul_smul],
      norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs_pos.le)] at hmin
    have hmul := mul_le_mul_of_nonneg_right hmin hs_pos.le
    rw [mul_comm (s⁻¹), mul_assoc, inv_mul_cancel₀ hs_pos.ne', mul_one] at hmul; exact hmul

/-! ### Uniform dual spectral gap and active-cluster estimates -/

/-- **Uniform dual spectral gap outside active weak-`*` neighborhoods.** If the weak-`*` closure of
the extreme points of `{x | N x ≤ 1}` attains its dual maximum against `q_bar` solely on
`Set.range uBar`, then on the complement of any open weak-`*` neighborhoods `W j` of `uBar j`,
`1 - e u q_bar` is bounded below by a uniform margin `δ₀ > 0`. -/
theorem agcg_spectral_gap_outside {e : X ≃ₗᵢ[ℝ] StrongDual ℝ V}
    {N : X → ℝ} {q_bar : V} (hN_coer : ∃ c > 0, ∀ x, c * ‖x‖ ≤ N x)
    (hcert_le : ∀ z : X, e z q_bar ≤ N z) {m : ℕ} {uBar : Fin m → X}
    (hmax_eq : {u ∈ agcgWeak e ⁻¹' closure (agcgWeak e '' ({x : X | N x ≤ 1}).extremePoints ℝ) |
      ∀ v ∈ agcgWeak e ⁻¹' closure (agcgWeak e '' ({x : X | N x ≤ 1}).extremePoints ℝ),
        e v q_bar ≤ e u q_bar} = Set.range uBar)
    {W : Fin m → Set (WeakDual ℝ V)}
    (hW_open : ∀ j, IsOpen (W j)) (hW_mem : ∀ j, agcgWeak e (uBar j) ∈ W j) :
    ∃ δ₀ > 0, ∀ u ∈ ({x : X | N x ≤ 1}).extremePoints ℝ,
      (∀ j, agcgWeak e u ∉ W j) → δ₀ ≤ 1 - e u q_bar := by
  obtain ⟨c, hc, hcoer⟩ := hN_coer
  set B : Set X := {x : X | N x ≤ 1}; set K_ext := closure (agcgWeak e '' B.extremePoints ℝ)
  have hsub_ball : agcgWeak e '' B.extremePoints ℝ ⊆
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ V) (1 / c) := by
    rintro _ ⟨u, hu, rfl⟩
    exact agcgWeak_mem_closedBall ((le_div_iff₀' hc).2 ((hcoer u).trans (extremePoints_subset hu)))
  have hK_out : IsCompact (K_ext \ ⋃ j, W j) :=
    ((WeakDual.isCompact_closedBall 0 (1 / c)).of_isClosed_subset isClosed_closure
      (closure_minimal hsub_ball (WeakDual.isClosed_closedBall 0 (1 / c)))).diff
      (isOpen_iUnion hW_open)
  have hsub_one : agcgWeak e '' B.extremePoints ℝ ⊆ {φ : WeakDual ℝ V | φ q_bar ≤ 1} := by
    rintro _ ⟨u, hu, rfl⟩; exact (hcert_le u).trans (extremePoints_subset hu)
  have hle_one : ∀ φ ∈ K_ext, φ q_bar ≤ 1 :=
    closure_minimal hsub_one (isClosed_le (WeakBilin.eval_continuous _ q_bar) continuous_const)
  rcases (K_ext \ ⋃ j, W j).eq_empty_or_nonempty with hemp | hne
  · refine ⟨1, one_pos, fun u hu hout ↦ False.elim ?_⟩
    have hmem : agcgWeak e u ∈ K_ext \ ⋃ j, W j :=
      ⟨subset_closure ⟨u, hu, rfl⟩, by simpa using hout⟩
    rw [hemp] at hmem; exact hmem
  · have hcont : Continuous (fun φ : WeakDual ℝ V ↦ (1 : ℝ) - φ q_bar) :=
      continuous_const.sub (WeakBilin.eval_continuous _ q_bar)
    obtain ⟨φ₀, hφ₀_mem, hφ₀_min⟩ := hK_out.exists_isMinOn hne hcont.continuousOn
    have hpos : 0 < 1 - φ₀ q_bar :=
      lt_of_le_of_ne (sub_nonneg.2 (hle_one φ₀ hφ₀_mem.1)) fun h0 ↦ by
        set u₀ : X := e.symm (WeakDual.toStrongDual φ₀)
        have hu₀ : u₀ ∈ {u ∈ agcgWeak e ⁻¹' K_ext |
            ∀ v ∈ agcgWeak e ⁻¹' K_ext, e v q_bar ≤ e u q_bar} :=
          ⟨by simpa [u₀] using hφ₀_mem.1, fun v hv ↦ by
            have hv1 : e v q_bar ≤ 1 := hle_one (agcgWeak e v) hv
            have hu1 : e u₀ q_bar = 1 := by simpa [u₀] using (by linarith : φ₀ q_bar = 1)
            linarith⟩
        rw [hmax_eq] at hu₀; obtain ⟨j, hj⟩ := hu₀
        exact hφ₀_mem.2 (mem_iUnion.2 ⟨j, by
          have : agcgWeak e (uBar j) = φ₀ := by rw [hj]; simp [u₀]
          rw [← this]; exact hW_mem j⟩)
    exact ⟨1 - φ₀ q_bar, hpos, fun u hu hout ↦ isMinOn_iff.1 hφ₀_min (agcgWeak e u)
      ⟨subset_closure ⟨u, hu, rfl⟩, by simpa using hout⟩⟩

/-- **Active-cluster mass and forward-residual bounds.** Given quadratic Bregman and dual-slack
control by the subproblem residual `r_k = agcgSubObj F K (A k) (w k) - agcgObj F K N x_bar ≤ 1`,
the forward image error `‖K x_k - K x_bar‖`, cluster deviations, stray-atom image norm, and active
cluster mass errors `|(∑ u ∈ Aj j, w k u) - lamBar j|` are all controlled by `O(√r_k)`. -/
theorem agcg_cluster_estimates {e : X ≃ₗᵢ[ℝ] StrongDual ℝ V}
    {N : X → ℝ} {K : X →ₗ[ℝ] Y} {K_star : Y →L[ℝ] V} {F : Y → ℝ} {gradF : Y → Y}
    {A : ℕ → Finset X} {w : ℕ → X → ℝ} {uHat : ℕ → X}
    (hseq : IsAgcgNonTerminatingSeq e N K K_star F gradF A w uHat)
    {x_bar : X} {m : ℕ} {uBar : Fin m → X} {lamBar : Fin m → ℝ}
    (hx_bar_eq : x_bar = ∑ j, lamBar j • uBar j)
    {W : Fin m → Set (WeakDual ℝ V)} [∀ j, DecidablePred (fun u ↦ agcgWeak e u ∈ W j)]
    (hW_disj : Pairwise (Function.onFun Disjoint W))
    {g : X → X → ℝ} {C_K θ_q θ_F δ₀ M_W M_K c_ind : ℝ}
    (hC_K : 0 < C_K) (hθ_q : 0 < θ_q) (hθ_F : 0 < θ_F) (hδ₀ : 0 < δ₀)
    (hM_W : 0 ≤ M_W) (hM_K : 0 ≤ M_K) (hc_ind : 0 < c_ind)
    (hg_cond : ∀ j, ∀ u ∈ ({x : X | N x ≤ 1}).extremePoints ℝ, agcgWeak e u ∈ W j →
      0 ≤ g u (uBar j) ∧ ‖K (u - uBar j)‖ ≤ C_K * g u (uBar j) ∧
        θ_q * (g u (uBar j)) ^ 2 ≤ 1 - e u (-K_star (gradF (K x_bar))))
    (hgap_out : ∀ u ∈ ({x : X | N x ≤ 1}).extremePoints ℝ,
      (∀ j, agcgWeak e u ∉ W j) → δ₀ ≤ 1 - e u (-K_star (gradF (K x_bar))))
    (hK_bdd : ∀ u ∈ ({x : X | N x ≤ 1}), ‖K u‖ ≤ M_K)
    (hli_lower : ∀ α : Fin m → ℝ, c_ind * (∑ j, |α j|) ≤ ‖∑ j, α j • K (uBar j)‖)
    {k : ℕ} (hW_le : ∑ u ∈ A k, w k u ≤ M_W)
    (hdecomp : (θ_F / 2) * ‖K (∑ u ∈ A k, w k u • u) - K x_bar‖ ^ 2 +
      ∑ u ∈ A k, w k u * (1 - e u (-K_star (gradF (K x_bar)))) ≤
      agcgSubObj F K (A k) (w k) - agcgObj F K N x_bar)
    (hcert_le : ∀ u ∈ ({x : X | N x ≤ 1}), e u (-K_star (gradF (K x_bar))) ≤ 1)
    (hr_le_one : agcgSubObj F K (A k) (w k) - agcgObj F K N x_bar ≤ 1) :
    let r_k := agcgSubObj F K (A k) (w k) - agcgObj F K N x_bar
    let Aj : Fin m → Finset X := fun j ↦ (A k).filter (fun u ↦ agcgWeak e u ∈ W j)
    let A0 : Finset X := (A k).filter (fun u ↦ ∀ j, agcgWeak e u ∉ W j)
    (0 ≤ r_k) ∧
    (‖K (∑ u ∈ A k, w k u • u) - K x_bar‖ ≤ Real.sqrt (2 / θ_F) * Real.sqrt r_k) ∧
    (∑ j : Fin m, ‖∑ u ∈ Aj j, w k u • (K u - K (uBar j))‖ ≤
      C_K * Real.sqrt (M_W / θ_q) * Real.sqrt r_k) ∧
    (‖∑ u ∈ A0, w k u • K u‖ ≤ (M_K / δ₀) * Real.sqrt r_k) ∧
    (∀ j : Fin m, |(∑ u ∈ Aj j, w k u) - lamBar j| ≤
      (Real.sqrt (2 / θ_F) + C_K * Real.sqrt (M_W / θ_q) + M_K / δ₀) / c_ind * Real.sqrt r_k) := by
  intro r_k Aj A0
  set xk : X := ∑ u ∈ A k, w k u • u; set y_bar : Y := K x_bar
  set q_bar : V := -K_star (gradF y_bar)
  have hsum_nn : 0 ≤ ∑ u ∈ A k, w k u * (1 - e u q_bar) := Finset.sum_nonneg fun u hu ↦
    mul_nonneg ((hseq.2.1 k).1 u hu).le
      (sub_nonneg.2 (hcert_le u (extremePoints_subset (hseq.1 k hu))))
  have hr_nn : 0 ≤ r_k := by nlinarith [sq_nonneg ‖K xk - y_bar‖]
  have hKdiff : ‖K xk - y_bar‖ ≤ Real.sqrt (2 / θ_F) * Real.sqrt r_k := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.le_sqrt_of_sq_le (by rw [div_mul_eq_mul_div, le_div_iff₀ hθ_F]; linarith)
  have hsum_le_r : ∑ u ∈ A k, w k u * (1 - e u q_bar) ≤ r_k := by
    nlinarith [sq_nonneg ‖K xk - y_bar‖]
  have hm0_le : ∑ u ∈ A0, w k u ≤ (1 / δ₀) * r_k := by
    have h1 : δ₀ * ∑ u ∈ A0, w k u ≤ ∑ u ∈ A0, w k u * (1 - e u q_bar) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun u hu ↦ ?_
      have hfu := Finset.mem_filter.1 hu
      nlinarith [hgap_out u (hseq.1 k hfu.1) hfu.2, ((hseq.2.1 k).1 u hfu.1).le]
    have h2 : ∑ u ∈ A0, w k u * (1 - e u q_bar) ≤ ∑ u ∈ A k, w k u * (1 - e u q_bar) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ (A k)) fun u hu _ ↦
        mul_nonneg ((hseq.2.1 k).1 u hu).le
          (sub_nonneg.2 (hcert_le u (extremePoints_subset (hseq.1 k hu))))
    rw [one_div_mul_eq_div, le_div_iff₀' hδ₀]; linarith
  have hsum_wg_sq : (∑ j : Fin m, ∑ u ∈ Aj j, w k u * g u (uBar j)) ^ 2 ≤ M_W / θ_q * r_k := by
    let aj : Fin m → ℝ := fun j ↦ ∑ u ∈ Aj j, w k u
    let bj : Fin m → ℝ := fun j ↦ ∑ u ∈ Aj j, w k u * (g u (uBar j)) ^ 2
    let cj : Fin m → ℝ := fun j ↦ ∑ u ∈ Aj j, w k u * g u (uBar j)
    have haj_nn : ∀ j, 0 ≤ aj j := fun j ↦ Finset.sum_nonneg fun u hu ↦
      ((hseq.2.1 k).1 u (Finset.mem_filter.1 hu).1).le
    have hbj_nn : ∀ j, 0 ≤ bj j := fun j ↦ Finset.sum_nonneg fun u hu ↦
      mul_nonneg ((hseq.2.1 k).1 u (Finset.mem_filter.1 hu).1).le (sq_nonneg _)
    have hcj_nn : ∀ j, 0 ≤ cj j := fun j ↦ Finset.sum_nonneg fun u hu ↦ by
      have hfu := Finset.mem_filter.1 hu
      exact mul_nonneg ((hseq.2.1 k).1 u hfu.1).le (hg_cond j u (hseq.1 k hfu.1) hfu.2).1
    have hcj_le : ∀ j, cj j ≤ Real.sqrt (aj j) * Real.sqrt (bj j) := fun j ↦ by
      rw [← Real.sqrt_mul (haj_nn j)]
      exact Real.le_sqrt_of_sq_le (agcg_cauchy_schwarz_weights (Aj j) (w k)
        (fun u ↦ g u (uBar j)) fun u hu ↦ ((hseq.2.1 k).1 u (Finset.mem_filter.1 hu).1).le)
    have hcs_outer : (∑ j : Fin m, cj j) ^ 2 ≤ (∑ j, aj j) * (∑ j, bj j) := by
      have hsum_le : ∑ j : Fin m, cj j ≤ ∑ j : Fin m, Real.sqrt (aj j) * Real.sqrt (bj j) :=
        Finset.sum_le_sum fun j _ ↦ hcj_le j
      have hsq1 : (∑ j : Fin m, cj j) ^ 2 ≤
          (∑ j : Fin m, Real.sqrt (aj j) * Real.sqrt (bj j)) ^ 2 :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun j _ ↦ hcj_nn j) hsum_le 2
      have hsq2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun j ↦ Real.sqrt (aj j)) (fun j ↦ Real.sqrt (bj j))
      have ha_sq : ∑ j : Fin m, (Real.sqrt (aj j)) ^ 2 = ∑ j, aj j :=
        Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (haj_nn j)
      have hb_sq : ∑ j : Fin m, (Real.sqrt (bj j)) ^ 2 = ∑ j, bj j :=
        Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (hbj_nn j)
      rw [ha_sq, hb_sq] at hsq2; exact hsq1.trans hsq2
    have hmass_le : ∑ j : Fin m, aj j ≤ M_W := by
      have h0 : 0 ≤ ∑ u ∈ A0, w k u := Finset.sum_nonneg fun u hu ↦
        ((hseq.2.1 k).1 u (Finset.mem_filter.1 hu).1).le
      linarith [agcg_finset_partition (e := e) hW_disj (A k) (w k)]
    have hquad_le : ∑ j : Fin m, bj j ≤ r_k / θ_q := by
      rw [le_div_iff₀ hθ_q, Finset.sum_mul]
      have hle1 : ∑ j : Fin m, bj j * θ_q ≤
          ∑ j : Fin m, ∑ u ∈ Aj j, w k u * (1 - e u q_bar) :=
        Finset.sum_le_sum fun j _ ↦ by
          simp only [bj, Finset.sum_mul]; refine Finset.sum_le_sum fun u hu ↦ ?_
          have hfu := Finset.mem_filter.1 hu
          nlinarith [(hg_cond j u (hseq.1 k hfu.1) hfu.2).2.2, ((hseq.2.1 k).1 u hfu.1).le]
      have h0 : 0 ≤ ∑ u ∈ A0, w k u * (1 - e u q_bar) := Finset.sum_nonneg fun u hu ↦
        mul_nonneg ((hseq.2.1 k).1 u (Finset.mem_filter.1 hu).1).le
          (sub_nonneg.2 (hcert_le u (extremePoints_subset (hseq.1 k (Finset.mem_filter.1 hu).1))))
      linarith [agcg_finset_partition (e := e) hW_disj (A k) (fun u ↦ w k u * (1 - e u q_bar))]
    calc (∑ j : Fin m, cj j) ^ 2 ≤ (∑ j, aj j) * (∑ j, bj j) := hcs_outer
      _ ≤ M_W * (r_k / θ_q) :=
          mul_le_mul hmass_le hquad_le (Finset.sum_nonneg fun j _ ↦ hbj_nn j) hM_W
      _ = M_W / θ_q * r_k := by ring
  let dj : Fin m → Y := fun j ↦ ∑ u ∈ Aj j, w k u • (K u - K (uBar j))
  have hdj_sum : ∑ j : Fin m, ‖dj j‖ ≤ C_K * Real.sqrt (M_W / θ_q) * Real.sqrt r_k := by
    have h1 : ∑ j : Fin m, ‖dj j‖ ≤ C_K * ∑ j : Fin m, ∑ u ∈ Aj j, w k u * g u (uBar j) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [Finset.mul_sum]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u hu ↦ ?_)
      have hfu := Finset.mem_filter.1 hu
      rw [norm_smul, Real.norm_of_nonneg ((hseq.2.1 k).1 u hfu.1).le, ← map_sub]
      nlinarith [(hg_cond j u (hseq.1 k hfu.1) hfu.2).2.1, ((hseq.2.1 k).1 u hfu.1).le]
    have h2 : ∑ j : Fin m, ∑ u ∈ Aj j, w k u * g u (uBar j) ≤
        Real.sqrt (M_W / θ_q) * Real.sqrt r_k := by
      rw [← Real.sqrt_mul (by positivity)]; exact Real.le_sqrt_of_sq_le hsum_wg_sq
    nlinarith
  have hA0_norm : ‖∑ u ∈ A0, w k u • K u‖ ≤ (M_K / δ₀) * Real.sqrt r_k := by
    have h1 : ‖∑ u ∈ A0, w k u • K u‖ ≤ M_K * ∑ u ∈ A0, w k u := by
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun u hu ↦ ?_
      have hfu := Finset.mem_filter.1 hu
      rw [norm_smul, Real.norm_of_nonneg ((hseq.2.1 k).1 u hfu.1).le]
      nlinarith [hK_bdd u (extremePoints_subset (hseq.1 k hfu.1)), ((hseq.2.1 k).1 u hfu.1).le]
    have hr_sqrt : r_k ≤ Real.sqrt r_k := by
      have := mul_le_mul_of_nonneg_left (Real.sqrt_le_one.2 hr_le_one) (Real.sqrt_nonneg r_k)
      rwa [Real.mul_self_sqrt hr_nn, mul_one] at this
    calc ‖∑ u ∈ A0, w k u • K u‖ ≤ M_K * ∑ u ∈ A0, w k u := h1
      _ ≤ M_K * ((1 / δ₀) * r_k) := mul_le_mul_of_nonneg_left hm0_le hM_K
      _ = (M_K / δ₀) * r_k := by ring
      _ ≤ (M_K / δ₀) * Real.sqrt r_k := mul_le_mul_of_nonneg_left hr_sqrt (div_nonneg hM_K hδ₀.le)
  refine ⟨hr_nn, hKdiff, hdj_sum, hA0_norm, fun j ↦ ?_⟩
  have hK_decomp : ∑ i : Fin m, ((∑ u ∈ Aj i, w k u) - lamBar i) • K (uBar i) =
      (K xk - y_bar) - (∑ i : Fin m, dj i) - (∑ u ∈ A0, w k u • K u) := by
    have hKx : K xk = (∑ u ∈ A0, w k u • K u) + ∑ i : Fin m, ∑ u ∈ Aj i, w k u • K u := by
      simp only [xk, map_sum, map_smul]
      exact agcg_finset_partition (e := e) hW_disj (A k) (fun u ↦ w k u • K u)
    have hKy : y_bar = ∑ i : Fin m, lamBar i • K (uBar i) := by
      simp [y_bar, hx_bar_eq, map_sum, map_smul]
    have hcl : ∀ i, ∑ u ∈ Aj i, w k u • K u = (∑ u ∈ Aj i, w k u) • K (uBar i) + dj i := fun i ↦ by
      simp only [dj, Finset.sum_smul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ ↦ by module
    rw [hKx, hKy]; simp only [hcl, Finset.sum_add_distrib, sub_smul, Finset.sum_sub_distrib]; abel
  have hnorm_lin : ‖∑ i : Fin m, ((∑ u ∈ Aj i, w k u) - lamBar i) • K (uBar i)‖ ≤
      ‖K xk - y_bar‖ + ∑ i : Fin m, ‖dj i‖ + ‖∑ u ∈ A0, w k u • K u‖ := by
    rw [hK_decomp]
    linarith [norm_sub_le ((K xk - y_bar) - ∑ i, dj i) (∑ u ∈ A0, w k u • K u),
      norm_sub_le (K xk - y_bar) (∑ i, dj i), norm_sum_le Finset.univ dj]
  have hdiff_j := Finset.single_le_sum (fun i _ ↦ abs_nonneg ((∑ u ∈ Aj i, w k u) - lamBar i))
    (Finset.mem_univ j)
  have hli_est := hli_lower (fun i ↦ (∑ u ∈ Aj i, w k u) - lamBar i)
  refine hdiff_j.trans ?_
  rw [div_mul_eq_mul_div, le_div_iff₀' hc_ind]; linarith

end PartitionAndIndep

/-! ### Structural uniqueness of the global minimizer -/

section Uniqueness

variable {V X Y : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- **Structural uniqueness of the global minimizer.** Under local strong convexity of `F` around
`K x_bar`, finitely many extremal dual maximizers `Set.range uBar`, linear independence of
`K ∘ uBar`, and a positive-weight representation `x_bar = ∑ j, lamBar j • uBar j`, `x_bar` is the
unique global minimizer of `agcgObj F K N` on `X`. -/
theorem agcg_unique_minimizer {e : X ≃ₗᵢ[ℝ] StrongDual ℝ V}
    {N : X → ℝ} {K : X →ₗ[ℝ] Y} {K_star : Y →L[ℝ] V} {F : Y → ℝ} {gradF : Y → Y}
    (hN_conv : ConvexOn ℝ Set.univ N) (hN_nn : ∀ x, 0 ≤ N x)
    (hN_hom : ∀ t : ℝ, 0 ≤ t → ∀ x, N (t • x) = t * N x)
    (hN_coer : ∃ c > 0, ∀ x, c * ‖x‖ ≤ N x)
    (hN_lsc : LowerSemicontinuous (fun φ : WeakDual ℝ V ↦ N (e.symm (WeakDual.toStrongDual φ))))
    (hK_adj : ∀ x y, ⟪K x, y⟫_ℝ = e x (K_star y))
    (hF_conv : ConvexOn ℝ Set.univ F)
    (hF_diff : ∀ y, HasFDerivAt F ((InnerProductSpace.toDual ℝ Y) (gradF y)) y)
    {x_bar : X} (hmin : IsMinOn (agcgObj F K N) Set.univ x_bar)
    {ρ_F θ_F : ℝ} (hρ : 0 < ρ_F) (hθ : 0 < θ_F)
    (hmono : ∀ y₁ ∈ Metric.ball (K x_bar) ρ_F, ∀ y₂ ∈ Metric.ball (K x_bar) ρ_F,
      θ_F * ‖y₂ - y₁‖ ^ 2 ≤ ⟪gradF y₂ - gradF y₁, y₂ - y₁⟫_ℝ)
    {m : ℕ} (hm : 0 < m) {uBar : Fin m → X}
    (hmax_eq : {u ∈ agcgWeak e ⁻¹' closure (agcgWeak e '' ({x : X | N x ≤ 1}).extremePoints ℝ) |
      ∀ v ∈ agcgWeak e ⁻¹' closure (agcgWeak e '' ({x : X | N x ≤ 1}).extremePoints ℝ),
        e v (-K_star (gradF (K x_bar))) ≤ e u (-K_star (gradF (K x_bar)))} = Set.range uBar)
    (hli : LinearIndependent ℝ (K ∘ uBar))
    {lamBar : Fin m → ℝ} (hlam_pos : ∀ j, 0 < lamBar j)
    (hx_bar_eq : x_bar = ∑ j, lamBar j • uBar j) :
    ∀ z : X, IsMinOn (agcgObj F K N) Set.univ z → z = x_bar := by
  classical
  set B : Set X := {x : X | N x ≤ 1}; set y_bar : Y := K x_bar
  set q_bar : V := -K_star (gradF y_bar)
  obtain ⟨c, hc, hcoer⟩ := hN_coer
  obtain ⟨hcert_le, hcert_eq⟩ := agcg_minimizer_dual_cert hN_conv hN_hom hK_adj hF_diff hmin
  intro z hz_min
  have hJeq := le_antisymm (hz_min (mem_univ x_bar)) (hmin (mem_univ z))
  have hinner := agcg_inner_preadjoint_sub hK_adj (gradF y_bar) x_bar z
  have hbreg_nn : 0 ≤ F (K z) - F y_bar - ⟪gradF y_bar, K z - y_bar⟫_ℝ := by
    linarith [agcg_convex_lower hF_conv hF_diff y_bar (K z)]
  rw [agcgObj_def, agcgObj_def] at hJeq
  have hbreg_zero : F (K z) - F y_bar - ⟪gradF y_bar, K z - y_bar⟫_ℝ = 0 := by
    linarith [hcert_le z]
  have hez_eq : e z q_bar = N z := by linarith [hcert_le z]
  have hKz_eq : K z = y_bar := by
    have hsc := agcg_bregman_strong_lower_of_small (y := K z) hρ hF_conv hF_diff hmono
      (by rw [hbreg_zero]; positivity)
    rw [hbreg_zero] at hsc
    exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1
      (le_antisymm (by nlinarith : ‖K z - y_bar‖ ^ 2 ≤ 0) (sq_nonneg _))))
  have hNz_pos : 0 < N z := by
    rcases eq_or_lt_of_le (hN_nn z) with h0 | hpos
    · have hz0 : z = 0 := norm_le_zero_iff.1 (by nlinarith [hcoer z])
      have hy0 : ∑ j, lamBar j • K (uBar j) = 0 := by
        have h1 : y_bar = 0 := by rw [← hKz_eq, hz0, map_zero]
        simpa [y_bar, hx_bar_eq, map_sum, map_smul] using h1
      linarith [hlam_pos ⟨0, hm⟩, Fintype.linearIndependent_iff.1 hli lamBar hy0 ⟨0, hm⟩]
    · exact hpos
  set z₁ : X := (N z)⁻¹ • z
  have hz₁_N : N z₁ = 1 := by
    rw [hN_hom (N z)⁻¹ (inv_nonneg.2 hNz_pos.le) z, inv_mul_cancel₀ hNz_pos.ne']
  have hz₁_q : e z₁ q_bar = 1 := by
    rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hez_eq,
      inv_mul_cancel₀ hNz_pos.ne']
  let F1 : Set (WeakDual ℝ V) := {φ | N (e.symm (WeakDual.toStrongDual φ)) ≤ 1 ∧ φ q_bar = 1}
  have hF1_comp : IsCompact F1 := (WeakDual.isCompact_closedBall 0 (1 / c)).of_isClosed_subset
    ((hN_lsc.isClosed_preimage 1).inter
      (isClosed_eq (WeakBilin.eval_continuous _ q_bar) continuous_const))
    fun φ hφ ↦ by
      have hnx : ‖WeakDual.toStrongDual φ‖ ≤ 1 / c := by
        rw [← e.symm.norm_map]; exact (le_div_iff₀' hc).2 ((hcoer _).trans hφ.1)
      simpa [Metric.mem_closedBall, dist_zero_right] using hnx
  have hF1_conv : Convex ℝ F1 := fun φ₁ hφ₁ φ₂ hφ₂ a b ha hb hab ↦ ⟨by
    set x₁ := e.symm (WeakDual.toStrongDual φ₁); set x₂ := e.symm (WeakDual.toStrongDual φ₂)
    have hlin : e.symm (WeakDual.toStrongDual (a • φ₁ + b • φ₂)) = a • x₁ + b • x₂ := by
      simp [x₁, x₂, map_add, map_smul]
    rw [hlin]
    have hc1 := hN_conv.2 (mem_univ x₁) (mem_univ x₂) ha hb hab
    simp only [smul_eq_mul] at hc1; nlinarith [hφ₁.1, hφ₂.1],
    by change a * φ₁ q_bar + b * φ₂ q_bar = 1; rw [hφ₁.2, hφ₂.2]; linarith⟩
  have hF1_ext : F1.extremePoints ℝ ⊆ agcgWeak e '' Set.range uBar := by
    intro φ hφ; set u : X := e.symm (WeakDual.toStrongDual φ)
    have hφ_eq : agcgWeak e u = φ := agcgWeak_apply_symm e φ
    have hqu : e u q_bar = 1 := by
      change (agcgWeak e u) q_bar = 1; rw [hφ_eq]; exact hφ.1.2
    have hu_ext : u ∈ B.extremePoints ℝ :=
      ⟨hφ.1.1, fun x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, hab, hc⟩ ↦ by
        have hq1 : e x₁ q_bar ≤ 1 := (hcert_le x₁).trans hx₁
        have hq2 : e x₂ q_bar ≤ 1 := (hcert_le x₂).trans hx₂
        have hq_comb : a * e x₁ q_bar + b * e x₂ q_bar = 1 := by
          have h := congrArg (fun t ↦ e t q_bar) hc
          simpa [map_add, map_smul, hqu] using h
        have hseg_w : φ ∈ openSegment ℝ (agcgWeak e x₁) (agcgWeak e x₂) :=
          ⟨a, b, ha, hb, hab, by
            rw [← hφ_eq, ← hc]
            change a • StrongDual.toWeakDual (e x₁) + b • StrongDual.toWeakDual (e x₂) =
              StrongDual.toWeakDual (e (a • x₁ + b • x₂))
            rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul]⟩
        have hx₁F : agcgWeak e x₁ ∈ F1 :=
          ⟨by rw [agcgWeak_symm_apply]; exact hx₁, by change e x₁ q_bar = 1; nlinarith⟩
        have hx₂F : agcgWeak e x₂ ∈ F1 :=
          ⟨by rw [agcgWeak_symm_apply]; exact hx₂, by change e x₂ q_bar = 1; nlinarith⟩
        exact agcgWeak_injective e ((hφ.2 hx₁F hx₂F hseg_w).trans hφ_eq.symm)⟩
    have hsub_one : agcgWeak e '' B.extremePoints ℝ ⊆ {ψ : WeakDual ℝ V | ψ q_bar ≤ 1} := by
      rintro _ ⟨w, hw, rfl⟩; exact (hcert_le w).trans (extremePoints_subset hw)
    have hcl := closure_minimal hsub_one
      (isClosed_le (WeakBilin.eval_continuous _ q_bar) continuous_const)
    have hu_mem : u ∈ {u ∈ agcgWeak e ⁻¹' closure (agcgWeak e '' B.extremePoints ℝ) |
        ∀ v ∈ agcgWeak e ⁻¹' closure (agcgWeak e '' B.extremePoints ℝ), e v q_bar ≤ e u q_bar} :=
      ⟨subset_closure ⟨u, hu_ext, rfl⟩, fun v hv ↦ by
        have hv1 : e v q_bar ≤ 1 := hcl hv; linarith⟩
    rw [hmax_eq] at hu_mem; exact ⟨u, hu_mem, hφ_eq⟩
  have hz₁_hull : agcgWeak e z₁ ∈ convexHull ℝ (agcgWeak e '' Set.range uBar) := by
    have hfin_cl := ((Set.finite_range uBar).image (agcgWeak e)).isCompact_convexHull ℝ |>.isClosed
    have hz₁_F1 : agcgWeak e z₁ ∈ F1 := ⟨by rw [agcgWeak_symm_apply]; exact hz₁_N.le, hz₁_q⟩
    rw [← closure_convexHull_extremePoints hF1_comp hF1_conv] at hz₁_F1
    exact closure_minimal (convexHull_mono hF1_ext) hfin_cl hz₁_F1
  rw [← Set.range_comp, convexHull_range_eq_exists_affineCombination] at hz₁_hull
  obtain ⟨s, α, _, hα_sum, hcomb⟩ := hz₁_hull
  let β : Fin m → ℝ := fun j ↦ if j ∈ s then N z * α j else 0
  have hz_eq : z = ∑ j, β j • uBar j := by
    apply agcgWeak_injective e
    have h1 : agcgWeak e z₁ = ∑ j ∈ s, α j • agcgWeak e (uBar j) := by
      simpa [Finset.affineCombination_eq_linear_combination _ _ _ hα_sum] using hcomb.symm
    have h2 : agcgWeak e z = N z • agcgWeak e z₁ := by
      change StrongDual.toWeakDual (e z) = N z • StrongDual.toWeakDual (e ((N z)⁻¹ • z))
      rw [map_smul, map_smul, smul_smul, mul_inv_cancel₀ hNz_pos.ne', one_smul]
    rw [h2, h1, Finset.smul_sum]
    change ∑ x ∈ s, N z • α x • StrongDual.toWeakDual (e (uBar x)) =
      StrongDual.toWeakDual (e (∑ j, β j • uBar j))
    simp only [β, map_sum, map_smul, ite_smul, zero_smul, Finset.sum_ite_mem,
      Finset.univ_inter, mul_smul]
  have hKeq : ∑ j, (β j - lamBar j) • K (uBar j) = 0 := by
    have h1 : ∑ j, β j • K (uBar j) = ∑ j, lamBar j • K (uBar j) := by
      calc ∑ j, β j • K (uBar j) = K z := by simp [hz_eq, map_sum, map_smul]
        _ = y_bar := hKz_eq
        _ = ∑ j, lamBar j • K (uBar j) := by simp [y_bar, hx_bar_eq, map_sum, map_smul]
    simp only [sub_smul, Finset.sum_sub_distrib, h1, sub_self]
  rw [hz_eq, hx_bar_eq]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hli (fun j ↦ β j - lamBar j) hKeq j)]

end Uniqueness

/-! ### Planar `ℓ¹` extreme points and concrete uniqueness / spectral-gap witness -/

section Witness

/-- The extreme points of the planar `ℓ¹` unit ball `{x : ℝ² | |x 0| + |x 1| ≤ 1}` are precisely
the four signed standard basis vectors `{±e₀, ±e₁}`. -/
theorem agcg_l1_extremePoints_fin2 :
    let E := EuclideanSpace ℝ (Fin 2)
    let uBar : Fin 2 → E := ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]
    ({x : E | |x 0| + |x 1| ≤ 1}).extremePoints ℝ = {uBar 0, -uBar 0, uBar 1, -uBar 1} := by
  intro E uBar
  have hadd : ∀ (x y : E) i, (x + y).ofLp i = x.ofLp i + y.ofLp i := fun _ _ _ ↦ rfl
  have hneg : ∀ (x : E) i, (-x).ofLp i = -x.ofLp i := fun _ _ ↦ rfl
  have hsmul : ∀ (c : ℝ) (x : E) i, (c • x).ofLp i = c * x.ofLp i := fun _ _ _ ↦ rfl
  have hu0 : (uBar 0).ofLp 0 = 1 ∧ (uBar 0).ofLp 1 = 0 := ⟨rfl, rfl⟩
  have hu1 : (uBar 1).ofLp 0 = 0 ∧ (uBar 1).ofLp 1 = 1 := ⟨rfl, rfl⟩
  have hball_eq : ({x : E | |x 0| + |x 1| ≤ 1}) =
      convexHull ℝ ({uBar 0, -uBar 0, uBar 1, -uBar 1} : Set E) := by
    refine Set.Subset.antisymm (fun x hx ↦ ?_) (convexHull_min ?_ ?_)
    · have hx' : |x.ofLp 0| + |x.ofLp 1| ≤ 1 := hx
      set a₀ : ℝ := max (x.ofLp 0) 0; set b₀ : ℝ := max (-x.ofLp 0) 0
      set a₁ : ℝ := max (x.ofLp 1) 0; set b₁ : ℝ := max (-x.ofLp 1) 0
      set d : ℝ := (1 - (|x.ofLp 0| + |x.ofLp 1|)) / 2
      have hd : 0 ≤ d := div_nonneg (by linarith) (by norm_num)
      have hnn : 0 ≤ a₀ + d ∧ 0 ≤ b₀ + d ∧ 0 ≤ a₁ ∧ 0 ≤ b₁ :=
        ⟨add_nonneg (le_max_right _ _) hd, add_nonneg (le_max_right _ _) hd,
          le_max_right _ _, le_max_right _ _⟩
      have hab0 : a₀ + b₀ = |x.ofLp 0| ∧ a₀ - b₀ = x.ofLp 0 := by
        dsimp only [a₀, b₀]
        rcases le_total 0 (x.ofLp 0) with h | h
        · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]; constructor <;> ring
        · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h]; constructor <;> ring
      have hab1 : a₁ + b₁ = |x.ofLp 1| ∧ a₁ - b₁ = x.ofLp 1 := by
        dsimp only [a₁, b₁]
        rcases le_total 0 (x.ofLp 1) with h | h
        · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]; constructor <;> ring
        · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h]; constructor <;> ring
      let pts : Fin 4 → E := ![uBar 0, -uBar 0, uBar 1, -uBar 1]
      let wt : Fin 4 → ℝ := ![a₀ + d, b₀ + d, a₁, b₁]
      have hsum : ∑ i : Fin 4, wt i = 1 := by
        simp only [Fin.sum_univ_four, wt, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, d]
        linarith
      have hx_comb : x = ∑ i : Fin 4, wt i • pts i := by
        refine PiLp.ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
        · simp only [Fin.sum_univ_four, pts, wt, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val, hadd, hsmul, hneg, hu0.1, hu1.1]
          linarith
        · simp only [Fin.sum_univ_four, pts, wt, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val, hadd, hsmul, hneg, hu0.2, hu1.2]
          linarith
      rw [hx_comb]
      simpa [Finset.centerMass, hsum] using
        Finset.centerMass_mem_convexHull (t := Finset.univ) (w := wt) (z := pts)
          (fun i _ ↦ by fin_cases i <;> simp [wt, hnn.1, hnn.2.1, hnn.2.2.1, hnn.2.2.2])
          (by rw [hsum]; exact zero_lt_one) (fun i _ ↦ by fin_cases i <;> simp [pts])
    · rintro z (rfl | rfl | rfl | rfl)
      · simp [Set.mem_ofPred_eq, hu0.1, hu0.2]
      · simp [Set.mem_ofPred_eq, hneg, hu0.1, hu0.2]
      · simp [Set.mem_ofPred_eq, hu1.1, hu1.2]
      · simp [Set.mem_ofPred_eq, hneg, hu1.1, hu1.2]
    · intro x hx y hy a b ha hb hab
      have hx' : |x.ofLp 0| + |x.ofLp 1| ≤ 1 := hx
      have hy' : |y.ofLp 0| + |y.ofLp 1| ≤ 1 := hy
      simp only [Set.mem_ofPred_eq, hadd, hsmul]
      have h0 := (abs_add_le (a * x.ofLp 0) (b * y.ofLp 0)).trans
        (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
      have h1 := (abs_add_le (a * x.ofLp 1) (b * y.ofLp 1)).trans
        (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
      nlinarith
  refine Set.Subset.antisymm (by rw [hball_eq]; exact extremePoints_convexHull_subset) ?_
  have hunit : ∀ u₁ u₂ v₁ v₂ a b : ℝ, |u₁| + |u₂| ≤ 1 → |v₁| + |v₂| ≤ 1 →
      0 < a → 0 < b → a + b = 1 → a * u₁ + b * v₁ = 1 → u₁ = 1 ∧ u₂ = 0 :=
    fun u₁ u₂ v₁ v₂ a b hu hv ha hb hab hc ↦ by
      have hu₁ : u₁ ≤ 1 := by linarith [le_abs_self u₁, abs_nonneg u₂]
      have hv₁ : v₁ ≤ 1 := by linarith [le_abs_self v₁, abs_nonneg v₂]
      have heq : u₁ = 1 := le_antisymm hu₁ (by
        by_contra hlt; push Not at hlt
        linarith [mul_lt_mul_of_pos_left hlt ha, mul_le_mul_of_nonneg_left hv₁ hb.le])
      have hu₂ : |u₂| ≤ 0 := by rw [heq, abs_one] at hu; linarith
      exact ⟨heq, abs_eq_zero.1 (le_antisymm hu₂ (abs_nonneg u₂))⟩
  rintro x (rfl | rfl | rfl | rfl)
  · refine ⟨by simp [Set.mem_ofPred_eq, hu0.1, hu0.2],
      fun y₁ hy₁ y₂ hy₂ ⟨a, b, ha, hb, hab, hc⟩ ↦ ?_⟩
    have h0 := congrArg (fun z : E ↦ z.ofLp 0) hc; rw [hadd, hsmul, hsmul, hu0.1] at h0
    obtain ⟨e0, e1⟩ :=
      hunit (y₁.ofLp 0) (y₁.ofLp 1) (y₂.ofLp 0) (y₂.ofLp 1) a b hy₁ hy₂ ha hb hab h0
    exact PiLp.ext (Fin.forall_fin_two.2 ⟨by rw [e0, hu0.1], by rw [e1, hu0.2]⟩)
  · refine ⟨by simp [Set.mem_ofPred_eq, hneg, hu0.1, hu0.2],
      fun y₁ hy₁ y₂ hy₂ ⟨a, b, ha, hb, hab, hc⟩ ↦ ?_⟩
    have h0 := congrArg (fun z : E ↦ z.ofLp 0) hc; rw [hadd, hsmul, hsmul, hneg, hu0.1] at h0
    have hy₁' : |-y₁.ofLp 0| + |y₁.ofLp 1| ≤ 1 := by rw [abs_neg]; exact hy₁
    have hy₂' : |-y₂.ofLp 0| + |y₂.ofLp 1| ≤ 1 := by rw [abs_neg]; exact hy₂
    obtain ⟨e0, e1⟩ :=
      hunit (-y₁.ofLp 0) (y₁.ofLp 1) (-y₂.ofLp 0) (y₂.ofLp 1) a b hy₁' hy₂' ha hb hab (by linarith)
    exact PiLp.ext (Fin.forall_fin_two.2
      ⟨by rw [hneg, hu0.1]; linarith, by rw [hneg, hu0.2, e1]; norm_num⟩)
  · refine ⟨by simp [Set.mem_ofPred_eq, hu1.1, hu1.2],
      fun y₁ hy₁ y₂ hy₂ ⟨a, b, ha, hb, hab, hc⟩ ↦ ?_⟩
    have h1 := congrArg (fun z : E ↦ z.ofLp 1) hc; rw [hadd, hsmul, hsmul, hu1.2] at h1
    have hy₁' : |y₁.ofLp 1| + |y₁.ofLp 0| ≤ 1 := by rw [add_comm]; exact hy₁
    have hy₂' : |y₂.ofLp 1| + |y₂.ofLp 0| ≤ 1 := by rw [add_comm]; exact hy₂
    obtain ⟨e1, e0⟩ :=
      hunit (y₁.ofLp 1) (y₁.ofLp 0) (y₂.ofLp 1) (y₂.ofLp 0) a b hy₁' hy₂' ha hb hab h1
    exact PiLp.ext (Fin.forall_fin_two.2 ⟨by rw [e0, hu1.1], by rw [e1, hu1.2]⟩)
  · refine ⟨by simp [Set.mem_ofPred_eq, hneg, hu1.1, hu1.2],
      fun y₁ hy₁ y₂ hy₂ ⟨a, b, ha, hb, hab, hc⟩ ↦ ?_⟩
    have h1 := congrArg (fun z : E ↦ z.ofLp 1) hc; rw [hadd, hsmul, hsmul, hneg, hu1.2] at h1
    have hy₁' : |-y₁.ofLp 1| + |y₁.ofLp 0| ≤ 1 := by rw [abs_neg, add_comm]; exact hy₁
    have hy₂' : |-y₂.ofLp 1| + |y₂.ofLp 0| ≤ 1 := by rw [abs_neg, add_comm]; exact hy₂
    obtain ⟨e1, e0⟩ :=
      hunit (-y₁.ofLp 1) (y₁.ofLp 0) (-y₂.ofLp 1) (y₂.ofLp 0) a b hy₁' hy₂' ha hb hab (by linarith)
    exact PiLp.ext (Fin.forall_fin_two.2
      ⟨by rw [hneg, hu1.1, e0]; norm_num, by rw [hneg, hu1.2]; linarith⟩)

/-- **Concrete structural uniqueness and spectral-gap witness on `ℝ²`.** On
`E = EuclideanSpace ℝ (Fin 2)` with `N x = |x 0| + |x 1|`, `K = id`,
`F y = (1 / 2) * ‖y - (2, 3)‖ ^ 2`, and `x_bar = (1, 2)`, `agcg_unique_minimizer` certifies
uniqueness of `x_bar` and `agcg_spectral_gap_outside` yields a positive dual spectral gap outside
disjoint weak-`*` half-space neighborhoods of `(1, 0)` and `(0, 1)`. -/
theorem agcg_unique_minimizer_euclideanFin2_witness :
    let E := EuclideanSpace ℝ (Fin 2)
    let e : E ≃ₗᵢ[ℝ] StrongDual ℝ E := InnerProductSpace.toDual ℝ E
    let N : E → ℝ := fun x ↦ |x 0| + |x 1|
    let K : E →ₗ[ℝ] E := LinearMap.id
    let K_star : E →L[ℝ] E := ContinuousLinearMap.id ℝ E
    let y₀ : E := WithLp.toLp 2 ![2, 3]
    let F : E → ℝ := fun y ↦ (1 / 2 : ℝ) * ‖y - y₀‖ ^ 2
    let gradF : E → E := fun y ↦ y - y₀
    let x_bar : E := WithLp.toLp 2 ![1, 2]
    let uBar : Fin 2 → E := ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]
    let W : Fin 2 → Set (WeakDual ℝ E) :=
      ![{φ | (1 / 2 : ℝ) < φ (uBar 0) ∧ φ (uBar 1) < (1 / 2 : ℝ)},
        {φ | φ (uBar 0) < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < φ (uBar 1)}]
    (∀ z : E, IsMinOn (agcgObj F K N) Set.univ z → z = x_bar) ∧
      (∃ δ₀ > 0, ∀ u ∈ ({x : E | N x ≤ 1}).extremePoints ℝ,
        (∀ j, agcgWeak e u ∉ W j) → δ₀ ≤ 1 - e u (-K_star (gradF (K x_bar)))) := by
  intro E e N K K_star y₀ F gradF x_bar uBar W
  have hadd : ∀ (x y : E) i, (x + y).ofLp i = x.ofLp i + y.ofLp i := fun _ _ _ ↦ rfl
  have hsub : ∀ (x y : E) i, (x - y).ofLp i = x.ofLp i - y.ofLp i := fun _ _ _ ↦ rfl
  have hneg : ∀ (x : E) i, (-x).ofLp i = -x.ofLp i := fun _ _ ↦ rfl
  have hsmul : ∀ (c : ℝ) (x : E) i, (c • x).ofLp i = c * x.ofLp i := fun _ _ _ ↦ rfl
  have hzero : ∀ i, (0 : E).ofLp i = 0 := fun _ ↦ rfl
  have hu0 : (uBar 0).ofLp 0 = 1 ∧ (uBar 0).ofLp 1 = 0 := ⟨rfl, rfl⟩
  have hu1 : (uBar 1).ofLp 0 = 0 ∧ (uBar 1).ofLp 1 = 1 := ⟨rfl, rfl⟩
  have hxbar : x_bar.ofLp 0 = 1 ∧ x_bar.ofLp 1 = 2 := ⟨rfl, rfl⟩
  have hy0 : y₀.ofLp 0 = 2 ∧ y₀.ofLp 1 = 3 := ⟨rfl, rfl⟩
  have hinner2 : ∀ x y : E, ⟪x, y⟫_ℝ = x.ofLp 0 * y.ofLp 0 + x.ofLp 1 * y.ofLp 1 := fun x y ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
  have hcoord : ∀ φ : WeakDual ℝ E,
      (e.symm (WeakDual.toStrongDual φ)).ofLp 0 = φ (uBar 0) ∧
      (e.symm (WeakDual.toStrongDual φ)).ofLp 1 = φ (uBar 1) := fun φ ↦ by
    have h0 : ⟪e.symm (WeakDual.toStrongDual φ), uBar 0⟫_ℝ = φ (uBar 0) :=
      congrArg (fun f : StrongDual ℝ E ↦ f (uBar 0))
        (LinearIsometryEquiv.apply_symm_apply e (WeakDual.toStrongDual φ))
    have h1 : ⟪e.symm (WeakDual.toStrongDual φ), uBar 1⟫_ℝ = φ (uBar 1) :=
      congrArg (fun f : StrongDual ℝ E ↦ f (uBar 1))
        (LinearIsometryEquiv.apply_symm_apply e (WeakDual.toStrongDual φ))
    rw [hinner2] at h0 h1; simp only [hu0, hu1, mul_one, mul_zero, add_zero, zero_add] at h0 h1
    exact ⟨h0, h1⟩
  have hN_conv : ConvexOn ℝ Set.univ N := ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ by
    simp only [N, hadd, hsmul, smul_eq_mul]
    have h0 := (abs_add_le (a * x.ofLp 0) (b * y.ofLp 0)).trans
      (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
    have h1 := (abs_add_le (a * x.ofLp 1) (b * y.ofLp 1)).trans
      (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
    linarith⟩
  have hN_nn : ∀ x, 0 ≤ N x := fun x ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hN_hom : ∀ t : ℝ, 0 ≤ t → ∀ x, N (t • x) = t * N x := fun t ht x ↦ by
    simp only [N, hsmul, abs_mul, abs_of_nonneg ht]; ring
  have hN_coer : ∃ c > 0, ∀ x : E, c * ‖x‖ ≤ N x := ⟨1, one_pos, fun x ↦ by
    rw [one_mul, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    refine Real.sqrt_le_iff.2 ⟨hN_nn x, ?_⟩
    simp only [N, Real.norm_eq_abs]; nlinarith [abs_nonneg (x.ofLp 0), abs_nonneg (x.ofLp 1)]⟩
  have hN_lsc : LowerSemicontinuous
      (fun φ : WeakDual ℝ E ↦ N (e.symm (WeakDual.toStrongDual φ))) := by
    have heq : (fun φ : WeakDual ℝ E ↦ N (e.symm (WeakDual.toStrongDual φ))) =
        fun φ ↦ |φ (uBar 0)| + |φ (uBar 1)| := funext fun φ ↦ by
      simp only [N, (hcoord φ).1, (hcoord φ).2]
    rw [heq]; exact ((WeakBilin.eval_continuous _ (uBar 0)).abs.add
      (WeakBilin.eval_continuous _ (uBar 1)).abs).lowerSemicontinuous
  have hF_diff : ∀ y : E, HasFDerivAt F ((InnerProductSpace.toDual ℝ E) (gradF y)) y := fun y ↦ by
    have h1 : HasFDerivAt (fun z : E ↦ ‖z - y₀‖ ^ 2)
        ((2 : ℝ) • (InnerProductSpace.toDual ℝ E) (y - y₀)) y := by
      refine ((hasStrictFDerivAt_norm_sq (y - y₀)).hasFDerivAt.comp y
        ((hasFDerivAt_id y).sub_const y₀)).congr_fderiv ?_
      ext v; simp [InnerProductSpace.toDual_apply_apply, real_inner_comm]
    refine (h1.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
    ext v; simp [InnerProductSpace.toDual_apply_apply, gradF]
  have hF_conv : ConvexOn ℝ Set.univ F := ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
    have hpt : a • x + b • y - y₀ = a • (x - y₀) + b • (y - y₀) := by
      rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, hab, one_smul]
    simp only [F, hpt, smul_eq_mul]
    have hnorm := norm_add_le (a • (x - y₀)) (b • (y - y₀))
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] at hnorm
    have hsq1 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have hdiff : a * ‖x - y₀‖ ^ 2 + b * ‖y - y₀‖ ^ 2 - (a * ‖x - y₀‖ + b * ‖y - y₀‖) ^ 2 =
        a * b * (‖x - y₀‖ - ‖y - y₀‖) ^ 2 := by rw [show a = 1 - b by linarith]; ring
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖x - y₀‖ - ‖y - y₀‖))]⟩
  have hmin : IsMinOn (agcgObj F K N) Set.univ x_bar := isMinOn_iff.2 fun z _ ↦ by
    simp only [agcgObj_def, F, K, N, LinearMap.id_apply]
    have hz : ‖z - y₀‖ ^ 2 = (z.ofLp 0 - 2) ^ 2 + (z.ofLp 1 - 3) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [hsub, hy0.1, hy0.2, Real.norm_eq_abs, sq_abs]
    have hx : ‖x_bar - y₀‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [hsub, hxbar.1, hxbar.2, hy0.1, hy0.2, Real.norm_eq_abs, sq_abs]
      norm_num
    rw [hz, hx, hxbar.1, hxbar.2]
    nlinarith [le_abs_self (z.ofLp 0), le_abs_self (z.ofLp 1),
      sq_nonneg (z.ofLp 0 - 1), sq_nonneg (z.ofLp 1 - 2)]
  have hqbar : ∀ u : E, e u (-K_star (gradF (K x_bar))) = u.ofLp 0 + u.ofLp 1 := fun u ↦ by
    change ⟪u, -(x_bar - y₀)⟫_ℝ = u.ofLp 0 + u.ofLp 1; rw [hinner2]
    simp only [hneg, hsub, hxbar.1, hxbar.2, hy0.1, hy0.2]; ring
  have hB_ext : ({x : E | N x ≤ 1}).extremePoints ℝ =
      {uBar 0, -uBar 0, uBar 1, -uBar 1} := agcg_l1_extremePoints_fin2
  have hcl_eq : agcgWeak e ⁻¹' closure (agcgWeak e '' ({x : E | N x ≤ 1}).extremePoints ℝ) =
      {uBar 0, -uBar 0, uBar 1, -uBar 1} := by
    rw [hB_ext,
      (((Set.finite_singleton _).insert _ |>.insert _ |>.insert _).image _).isClosed.closure_eq,
      Set.preimage_image_eq _ (agcgWeak_injective e)]
  have hmax_eq : {u ∈ agcgWeak e ⁻¹' closure (agcgWeak e '' ({x : E | N x ≤ 1}).extremePoints ℝ) |
      ∀ v ∈ agcgWeak e ⁻¹' closure (agcgWeak e '' ({x : E | N x ≤ 1}).extremePoints ℝ),
        e v (-K_star (gradF (K x_bar))) ≤ e u (-K_star (gradF (K x_bar)))} = Set.range uBar := by
    rw [hcl_eq]; ext u; simp only [Set.mem_ofPred_eq, Set.mem_range, Fin.exists_fin_two, hqbar]
    constructor
    · rintro ⟨hu, hmax⟩
      have h0 := hmax (uBar 0) (by simp); rw [hu0.1, hu0.2, add_zero] at h0
      rcases hu with rfl | rfl | rfl | rfl
      · left; rfl
      · exfalso; rw [hneg, hneg, hu0.1, hu0.2] at h0; linarith
      · right; rfl
      · exfalso; rw [hneg, hneg, hu1.1, hu1.2] at h0; linarith
    · rintro (rfl | rfl)
      · refine ⟨by simp, fun v hv ↦ ?_⟩
        rcases hv with rfl | rfl | rfl | rfl
        · rw [hu0.1, hu0.2]
        · rw [hneg, hneg, hu0.1, hu0.2]; norm_num
        · rw [hu0.1, hu0.2, hu1.1, hu1.2]; norm_num
        · rw [hneg, hneg, hu0.1, hu0.2, hu1.1, hu1.2]; norm_num
      · refine ⟨by simp, fun v hv ↦ ?_⟩
        rcases hv with rfl | rfl | rfl | rfl
        · rw [hu0.1, hu0.2, hu1.1, hu1.2]; norm_num
        · rw [hneg, hneg, hu0.1, hu0.2, hu1.1, hu1.2]; norm_num
        · rw [hu1.1, hu1.2]
        · rw [hneg, hneg, hu1.1, hu1.2]; norm_num
  have hli : LinearIndependent ℝ (K ∘ uBar) := by
    rw [Fintype.linearIndependent_iff]; intro α hα
    rw [Fin.sum_univ_two] at hα
    have h0 := congrArg (fun z : E ↦ z.ofLp 0) hα
    have h1 := congrArg (fun z : E ↦ z.ofLp 1) hα
    simp only [Function.comp_apply, K, LinearMap.id_apply, hadd, hsmul, hzero,
      hu0.1, hu0.2, hu1.1, hu1.2] at h0 h1
    exact Fin.forall_fin_two.2 ⟨by linarith, by linarith⟩
  let lamBar : Fin 2 → ℝ := ![1, 2]
  have huniq := agcg_unique_minimizer (lamBar := lamBar) hN_conv hN_nn hN_hom hN_coer hN_lsc
    (fun _ _ ↦ rfl) hF_conv hF_diff hmin zero_lt_one zero_lt_one
    (fun y₁ _ y₂ _ ↦ by simp [gradF, sub_sub_sub_cancel_right])
    Nat.zero_lt_two hmax_eq hli (Fin.forall_fin_two.2 ⟨by norm_num [lamBar], by norm_num [lamBar]⟩)
    (by
      rw [Fin.sum_univ_two]
      refine PiLp.ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
      · simp [lamBar, hadd, hsmul, hxbar.1, hu0.1, hu1.1]
      · simp [lamBar, hadd, hsmul, hxbar.2, hu0.2, hu1.2])
  have hcert :=
    (agcg_minimizer_dual_cert (e := e) (K_star := K_star) hN_conv hN_hom (fun _ _ ↦ rfl)
      hF_diff hmin).1
  have hW_open : ∀ j, IsOpen (W j) := fun j ↦ by
    fin_cases j
    · exact (isOpen_lt continuous_const (WeakBilin.eval_continuous _ (uBar 0))).inter
        (isOpen_lt (WeakBilin.eval_continuous _ (uBar 1)) continuous_const)
    · exact (isOpen_lt (WeakBilin.eval_continuous _ (uBar 0)) continuous_const).inter
        (isOpen_lt continuous_const (WeakBilin.eval_continuous _ (uBar 1)))
  have hW_mem : ∀ j, agcgWeak e (uBar j) ∈ W j := fun j ↦ by
    fin_cases j
    · refine ⟨?_, ?_⟩
      · change (1 / 2 : ℝ) < ⟪uBar 0, uBar 0⟫_ℝ; rw [hinner2, hu0.1, hu0.2]; norm_num
      · change ⟪uBar 0, uBar 1⟫_ℝ < (1 / 2 : ℝ); rw [hinner2, hu0.1, hu0.2, hu1.1, hu1.2]; norm_num
    · refine ⟨?_, ?_⟩
      · change ⟪uBar 1, uBar 0⟫_ℝ < (1 / 2 : ℝ); rw [hinner2, hu0.1, hu0.2, hu1.1, hu1.2]; norm_num
      · change (1 / 2 : ℝ) < ⟪uBar 1, uBar 1⟫_ℝ; rw [hinner2, hu1.1, hu1.2]; norm_num
  exact ⟨huniq, agcg_spectral_gap_outside hN_coer hcert hmax_eq hW_open hW_mem⟩

end Witness

end Optimization

end

end
