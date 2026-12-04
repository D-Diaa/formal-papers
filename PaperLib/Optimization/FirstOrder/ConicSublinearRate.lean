/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.ConicConditionalGradient

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Data.Fintype.Pigeonhole
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic

/-!
# Sublinear Convergence, Cluster-Point Optimality, and Finite Polyhedral Termination of AGCG

Sublinear `O(1 / (1 + k))` convergence theory, weak-`*` cluster-point optimality, and polyhedral
finite-termination guarantees for the Accelerated Generalized Conditional Gradient (AGCG) method
(Pieper and Walter, *SIAM J. Control Optim.* 59 (2021), 78–104).

## Main declarations

* `Optimization.agcg_subObj_antitone`, `Optimization.agcg_subObj_strictAnti`,
  `Optimization.agcg_not_nonTerminatingSeq_of_finite_extremePoints`: monotonicity and strict
  decrease of conic subproblem values along non-terminating AGCG trajectories, implying finite
  termination whenever `{x | N x ≤ 1}` has finitely many extreme points.
* `Optimization.agcg_residual_le_dual_gap`, `Optimization.agcg_sublinear_recurrence`,
  `Optimization.agcg_sublinear_subObj_rate`: dual-gap upper bound on the conic subproblem residual,
  discrete `O(1 / (1 + k))` recurrence estimate, and uniform iterate norm and subproblem rate
  bounds.
* `Optimization.agcg_isMinOn_of_mapClusterPt`, `Optimization.agcg_tendsto_of_unique_minimizer`:
  global optimality of weak-`*` cluster points and full weak-`*` convergence under uniqueness of
  the global minimizer.
* `Optimization.agcg_sublinear_convergence`: `O(1 / (1 + k))` objective convergence, existence of
  weak-`*` convergent subsequences for separable predual `V`, optimality of every weak-`*` cluster
  point, and full weak-`*` convergence when the global minimizer is unique.
* `Optimization.agcg_sublinear_euclideanFin2_witness`: concrete `EuclideanSpace ℝ (Fin 2)` witness
  exercising `agcg_sublinear_recurrence` and `agcg_tendsto_of_unique_minimizer` on a non-constant
  minimizing trajectory converging weak-`*` to the unique global minimizer.
-/

@[expose] public section

noncomputable section

open Filter Function Metric Set Topology BigOperators
open scoped InnerProductSpace NNReal

namespace Optimization

/-! ### Discrete sublinear recurrence -/

section Recurrence

/-- Discrete quadratic-descent recurrence: if `0 ≤ r k` and
`r (k + 1) ≤ (1 - s) * r k + A₀ * s ^ 2` for all `s ∈ [0, 1]`, then `r k ≤ C / (1 + k)` for some
constant `C > 0`. -/
theorem agcg_sublinear_recurrence {r : ℕ → ℝ} {A₀ : ℝ} (hr_nn : ∀ k, 0 ≤ r k)
    (hrec : ∀ k, ∀ s ∈ Icc (0 : ℝ) 1, r (k + 1) ≤ (1 - s) * r k + A₀ * s ^ 2) :
    ∃ C > 0, ∀ k : ℕ, r k ≤ C / (1 + (k : ℝ)) := by
  set C : ℝ := max (r 0 + 1) (4 * A₀ + 1)
  have hC_pos : 0 < C := lt_of_lt_of_le (by linarith [hr_nn 0]) (le_max_left _ _)
  have hC_A0 : 4 * A₀ ≤ C := (by linarith : 4 * A₀ ≤ 4 * A₀ + 1).trans (le_max_right _ _)
  have hge1 : ∀ k : ℕ, 1 ≤ k → r k ≤ C / ((k : ℝ) + 2) := by
    intro k hk; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    induction m with
    | zero => have h1 := hrec 0 1 ⟨zero_le_one, le_rfl⟩; norm_num at h1 ⊢; linarith
    | succ m ih =>
      have hprev := ih (Nat.succ_le_succ (Nat.zero_le m))
      set d : ℝ := ((m + 1 : ℕ) : ℝ) + 2; have hd_pos : 0 < d := by positivity
      have hs_mem : (2 / d) ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hd_pos).2 (by simp only [d]; push_cast; linarith)⟩
      have hstep := hrec (m + 1) (2 / d) hs_mem
      have hmul := mul_le_mul_of_nonneg_left hprev (sub_nonneg.2 hs_mem.2)
      have halg : (1 - 2 / d) * (C / d) + A₀ * (2 / d) ^ 2 =
          ((d - 2) * C + 4 * A₀) / d ^ 2 := by field_simp; ring
      have hstep2 : r (m + 1 + 1) ≤ (d - 1) * C / d ^ 2 := by
        have := div_le_div_of_nonneg_right (by linarith : (d - 2) * C + 4 * A₀ ≤ (d - 1) * C)
          (sq_nonneg d)
        linarith
      refine hstep2.trans ?_
      rw [show ((m + 1 + 1 : ℕ) : ℝ) + 2 = d + 1 by simp only [d]; push_cast; ring,
        div_le_div_iff₀ (sq_pos_of_pos hd_pos) (by positivity)]
      nlinarith [show (d - 1) * (d + 1) ≤ d ^ 2 by nlinarith]
  refine ⟨C, hC_pos, fun k ↦ ?_⟩
  rcases eq_or_ne k 0 with rfl | hk
  · have hr0 : r 0 ≤ C := (by linarith : r 0 ≤ r 0 + 1).trans (le_max_left _ _); simpa using hr0
  · exact (hge1 k (Nat.one_le_iff_ne_zero.2 hk)).trans
      (div_le_div_of_nonneg_left hC_pos.le (by positivity) (by linarith))

end Recurrence

/-! ### Subproblem monotonicity and polyhedral finite termination -/

section Antitone

variable {V X Y : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Along any non-terminating AGCG trajectory, the conic subproblem objective sequence
`k ↦ agcgSubObj F K (A k) (w k)` is nonincreasing. -/
theorem agcg_subObj_antitone {e : X ≃ₗᵢ[ℝ] StrongDual ℝ V}
    {N : X → ℝ} {K : X →ₗ[ℝ] Y} {K_star : Y →L[ℝ] V} {F : Y → ℝ} {gradF : Y → Y}
    {A : ℕ → Finset X} {w : ℕ → X → ℝ} {uHat : ℕ → X}
    (hseq : IsAgcgNonTerminatingSeq e N K K_star F gradF A w uHat) :
    Antitone (fun k ↦ agcgSubObj F K (A k) (w k)) := by
  classical
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hw := hseq.2.1 k
  have hstep := hseq.2.2.2.2.2.2 k (w k) fun u _ ↦
    if hu : u ∈ A k then (hw.1 u hu).le else by rw [hw.2.1 u hu]
  have heq : agcgSubObj F K (insert (uHat k) (A k)) (w k) = agcgSubObj F K (A k) (w k) := by
    by_cases hu : uHat k ∈ A k
    · rw [Finset.insert_eq_of_mem hu]
    · simp [agcgSubObj_def, Finset.sum_insert hu, hw.2.1 (uHat k) hu]
  linarith

end Antitone

/-! ### Sublinear convergence rate and weak-`*` cluster optimality -/

section Sublinear

variable {V X Y : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Along any non-terminating AGCG trajectory with compactly Lipschitz gradient `gradF`, the conic
subproblem objective sequence `k ↦ agcgSubObj F K (A k) (w k)` is strictly decreasing. -/
theorem agcg_subObj_strictAnti {e : X ≃ₗᵢ[ℝ] StrongDual ℝ V}
    {N : X → ℝ} {K : X →ₗ[ℝ] Y} {K_star : Y →L[ℝ] V} {F : Y → ℝ} {gradF : Y → Y}
    (hN_coer : ∃ c > 0, ∀ x, c * ‖x‖ ≤ N x)
    (hK_cont : Continuous (fun φ : WeakDual ℝ V ↦ K (e.symm (WeakDual.toStrongDual φ))))
    (hK_adj : ∀ x y, ⟪K x, y⟫_ℝ = e x (K_star y))
    (hF_diff : ∀ y, HasFDerivAt F ((InnerProductSpace.toDual ℝ Y) (gradF y)) y)
    (hF_bdd : BddBelow (Set.range F))
    (hgrad_lip : ∀ S : Set Y, IsCompact S → ∃ L : ℝ≥0, LipschitzOnWith L gradF S)
    {A : ℕ → Finset X} {w : ℕ → X → ℝ} {uHat : ℕ → X}
    (hseq : IsAgcgNonTerminatingSeq e N K K_star F gradF A w uHat) :
    StrictAnti (fun k ↦ agcgSubObj F K (A k) (w k)) := by
  classical
  obtain ⟨c, hc, hcoer⟩ := hN_coer; obtain ⟨F_min, hF_min⟩ := hF_bdd
  set M_W : ℝ := max 0 (agcgSubObj F K (A 0) (w 0) - F_min)
  have hW_le : ∀ k, ∑ u ∈ A k, w k u ≤ M_W := fun k ↦ by
    have h1 : agcgSubObj F K (A k) (w k) ≤ agcgSubObj F K (A 0) (w 0) :=
      agcg_subObj_antitone hseq (Nat.zero_le k)
    have h2 : F_min ≤ F (∑ u ∈ A k, w k u • K u) := hF_min ⟨_, rfl⟩
    rw [agcgSubObj_def] at h1; exact le_trans (by linarith) (le_max_right _ _)
  set R : ℝ := (M_W + 1) / c
  obtain ⟨hS_comp, hS_conv⟩ := agcg_compact_convex_image hK_cont R
  set S : Set Y := (fun φ : WeakDual ℝ V ↦ K (e.symm (WeakDual.toStrongDual φ))) ''
    (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ V) R)
  obtain ⟨L, hL⟩ := hgrad_lip S hS_comp
  refine strictAnti_nat_of_succ_lt fun k ↦ ?_
  set xk : X := ∑ u ∈ A k, w k u • u
  set qk : V := -K_star (gradF (K xk))
  have huHat_not_mem : uHat k ∉ A k := fun hmem ↦ by
    linarith [agcg_kkt_eq_one_of_mem hK_adj hF_diff (hseq.2.1 k) hmem, hseq.2.2.2.1 k]
  have hxk_norm : ‖xk‖ ≤ M_W / c := by
    have h1 : ‖xk‖ ≤ (∑ u ∈ A k, w k u) * (1 / c) := by
      rw [Finset.sum_mul]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u hu ↦ ?_)
      rw [norm_smul, Real.norm_of_nonneg ((hseq.2.1 k).1 u hu).le]
      exact mul_le_mul_of_nonneg_left
        ((le_div_iff₀' hc).2 ((hcoer u).trans (extremePoints_subset (hseq.1 k hu))))
        ((hseq.2.1 k).1 u hu).le
    exact h1.trans (by rw [mul_one_div]; exact div_le_div_of_nonneg_right (hW_le k) hc.le)
  have huHat_norm : ‖uHat k‖ ≤ 1 / c :=
    (le_div_iff₀' hc).2 ((hcoer _).trans (extremePoints_subset (hseq.2.2.1 k)))
  have hR_eq : R = M_W / c + 1 / c := by simp only [R, add_div]
  have hKxk_S : K xk ∈ S := ⟨agcgWeak e xk, agcgWeak_mem_closedBall
    (hxk_norm.trans (by rw [hR_eq]; linarith [div_pos zero_lt_one hc])), by simp⟩
  have hKadd_S : K xk + K (uHat k) ∈ S := by
    have hn : ‖xk + uHat k‖ ≤ R := (norm_add_le _ _).trans (by rw [hR_eq]; linarith)
    exact ⟨agcgWeak e (xk + uHat k), agcgWeak_mem_closedBall hn, by simp [map_add]⟩
  set δ : ℝ := e (uHat k) qk - 1
  have hδ_pos : 0 < δ := sub_pos.2 (hseq.2.2.2.1 k)
  set B₀ : ℝ := max 1 (((L : ℝ) / 2) * ‖K (uHat k)‖ ^ 2)
  have hB₀_pos : 0 < B₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set s : ℝ := min 1 (δ / (2 * B₀))
  have hs_pos : 0 < s := lt_min zero_lt_one (div_pos hδ_pos (by positivity))
  have hs_le : s ≤ 1 := min_le_left _ _
  let w' : X → ℝ := fun u ↦ w k u + if u = uHat k then s else 0
  have hopt := hseq.2.2.2.2.2.2 k w' fun u _ ↦ add_nonneg
    (if hu : u ∈ A k then ((hseq.2.1 k).1 u hu).le else by rw [(hseq.2.1 k).2.1 u hu])
    (by split_ifs <;> linarith)
  have hsum_wk : ∑ u ∈ insert (uHat k) (A k), w k u = ∑ u ∈ A k, w k u := by
    simp [Finset.sum_insert huHat_not_mem, (hseq.2.1 k).2.1 (uHat k) huHat_not_mem]
  have hsum_Kwk : ∑ u ∈ insert (uHat k) (A k), w k u • K u = K xk := by
    simp [Finset.sum_insert huHat_not_mem, (hseq.2.1 k).2.1 (uHat k) huHat_not_mem,
      xk, map_sum, map_smul]
  have hsum_w' : ∑ u ∈ insert (uHat k) (A k), w' u = (∑ u ∈ A k, w k u) + s := by
    simp only [w', Finset.sum_add_distrib, hsum_wk, Finset.sum_ite_eq',
      Finset.mem_insert_self, ↓reduceIte]
  have hsum_Kw' : ∑ u ∈ insert (uHat k) (A k), w' u • K u = K xk + s • K (uHat k) := by
    simp only [w', add_smul, Finset.sum_add_distrib, hsum_Kwk, ite_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_insert_self, ↓reduceIte]
  have hdesc := agcg_descent_lemma hS_conv hF_diff hL hKxk_S
    (by simpa [add_sub_cancel_left] using
      hS_conv.add_smul_sub_mem hKxk_S hKadd_S ⟨hs_pos.le, hs_le⟩)
  rw [add_sub_cancel_left, inner_smul_right, norm_smul, Real.norm_of_nonneg hs_pos.le] at hdesc
  have hinner : ⟪gradF (K xk), K (uHat k)⟫_ℝ = -e (uHat k) qk := by
    rw [real_inner_comm, hK_adj]; simp [qk, map_neg]
  have hquad : ((L : ℝ) / 2) * (s * ‖K (uHat k)‖) ^ 2 ≤ B₀ * s ^ 2 := by
    have hle : ((L : ℝ) / 2) * ‖K (uHat k)‖ ^ 2 ≤ B₀ := le_max_right _ _
    calc ((L : ℝ) / 2) * (s * ‖K (uHat k)‖) ^ 2
        = (((L : ℝ) / 2) * ‖K (uHat k)‖ ^ 2) * s ^ 2 := by ring
      _ ≤ B₀ * s ^ 2 := mul_le_mul_of_nonneg_right hle (sq_nonneg s)
  have hBs : B₀ * s ≤ δ / 2 := by
    have h1 : s ≤ δ / (2 * B₀) := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_left h1 hB₀_pos.le
    calc B₀ * s ≤ B₀ * (δ / (2 * B₀)) := h2
      _ = δ / 2 := by field_simp [hB₀_pos.ne']
  have hKxk_eq : K xk = ∑ u ∈ A k, w k u • K u := by simp [xk, map_sum, map_smul]
  have hopt' : agcgSubObj F K (A (k + 1)) (w (k + 1)) ≤
      F (K xk + s • K (uHat k)) + ((∑ u ∈ A k, w k u) + s) := by
    simpa [agcgSubObj_def, hsum_w', hsum_Kw'] using hopt
  rw [hinner] at hdesc
  have hgoal_rhs : agcgSubObj F K (A k) (w k) = F (K xk) + ∑ u ∈ A k, w k u := by
    rw [agcgSubObj_def, ← hKxk_eq]
  change agcgSubObj F K (A (k + 1)) (w (k + 1)) < agcgSubObj F K (A k) (w k)
  rw [hgoal_rhs]
  have hδ_def : δ = e (uHat k) qk - 1 := rfl
  nlinarith

/-- **Polyhedral finite termination of AGCG.** Whenever the unit gauge ball `{x | N x ≤ 1}` has
finitely many extreme points, no infinite non-terminating AGCG trajectory exists. -/
theorem agcg_not_nonTerminatingSeq_of_finite_extremePoints {e : X ≃ₗᵢ[ℝ] StrongDual ℝ V}
    {N : X → ℝ} {K : X →ₗ[ℝ] Y} {K_star : Y →L[ℝ] V} {F : Y → ℝ} {gradF : Y → Y}
    (hN_coer : ∃ c > 0, ∀ x, c * ‖x‖ ≤ N x)
    (hK_cont : Continuous (fun φ : WeakDual ℝ V ↦ K (e.symm (WeakDual.toStrongDual φ))))
    (hK_adj : ∀ x y, ⟪K x, y⟫_ℝ = e x (K_star y))
    (hF_diff : ∀ y, HasFDerivAt F ((InnerProductSpace.toDual ℝ Y) (gradF y)) y)
    (hF_bdd : BddBelow (Set.range F))
    (hgrad_lip : ∀ S : Set Y, IsCompact S → ∃ L : ℝ≥0, LipschitzOnWith L gradF S)
    (hfin : ({x : X | N x ≤ 1}.extremePoints ℝ).Finite)
    {A : ℕ → Finset X} {w : ℕ → X → ℝ} {uHat : ℕ → X} :
    ¬ IsAgcgNonTerminatingSeq e N K K_star F gradF A w uHat := fun hseq ↦ by
  classical
  have hstrict := agcg_subObj_strictAnti hN_coer hK_cont hK_adj hF_diff hF_bdd hgrad_lip hseq
  let P : Finset (Finset X) := hfin.toFinset.powerset
  let f : ℕ → P := fun k ↦ ⟨A k, Finset.mem_powerset.2 fun u hu ↦ hfin.mem_toFinset.2 (hseq.1 k hu)⟩
  obtain ⟨i, j, hij, hfeq⟩ := Finite.exists_ne_map_eq_of_infinite f
  have hAeq : A i = A j := Subtype.ext_iff.1 hfeq
  have hveq : agcgSubObj F K (A i) (w i) = agcgSubObj F K (A j) (w j) := by
    have hwi := hseq.2.1 i; have hwj := hseq.2.1 j
    refine le_antisymm ?_ ?_
    · rw [← hAeq]; exact hwi.2.2 (w j) fun u hu ↦ (hwj.1 u (hAeq ▸ hu)).le
    · rw [hAeq]; exact hwj.2.2 (w i) fun u hu ↦ (hwi.1 u (hAeq.symm ▸ hu)).le
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · linarith [hstrict hlt]
  · linarith [hstrict hgt]

/-- Dual-gap bound on the conic subproblem residual: for any reference point `x_bar : X`,
`agcgSubObj F K (A k) (w k) - agcgObj F K N x_bar` is bounded by
`N x_bar * (e (uHat k) (-K_star (gradF (K x_k))) - 1)`. -/
theorem agcg_residual_le_dual_gap {e : X ≃ₗᵢ[ℝ] StrongDual ℝ V}
    {N : X → ℝ} {K : X →ₗ[ℝ] Y} {K_star : Y →L[ℝ] V} {F : Y → ℝ} {gradF : Y → Y}
    (hN_nn : ∀ x, 0 ≤ N x) (hN_hom : ∀ t : ℝ, 0 ≤ t → ∀ x, N (t • x) = t * N x)
    (hN_coer : ∃ c > 0, ∀ x, c * ‖x‖ ≤ N x) (hK_adj : ∀ x y, ⟪K x, y⟫_ℝ = e x (K_star y))
    (hF_conv : ConvexOn ℝ Set.univ F)
    (hF_diff : ∀ y, HasFDerivAt F ((InnerProductSpace.toDual ℝ Y) (gradF y)) y)
    {A : ℕ → Finset X} {w : ℕ → X → ℝ} {uHat : ℕ → X}
    (hseq : IsAgcgNonTerminatingSeq e N K K_star F gradF A w uHat) (x_bar : X) (k : ℕ) :
    agcgSubObj F K (A k) (w k) - agcgObj F K N x_bar ≤
      N x_bar * (e (uHat k) (-K_star (gradF (K (∑ u ∈ A k, w k u • u)))) - 1) := by
  set xk : X := ∑ u ∈ A k, w k u • u
  have hKxk : K xk = ∑ u ∈ A k, w k u • K u := by simp [xk, map_sum, map_smul]
  have hconv := agcg_convex_lower hF_conv hF_diff (K xk) (K x_bar)
  have hinner := agcg_inner_preadjoint_sub hK_adj (gradF (K xk)) xk x_bar
  have hsum := agcg_sum_weights_eq_dual hK_adj hF_diff (hseq.2.1 k)
  have hdual := agcg_dual_le_mul_gauge hN_nn hN_hom hN_coer (hseq.2.2.2.2.1 k) x_bar
  rw [agcgSubObj_def, ← hKxk, agcgObj_def]; linarith

/-- Uniform norm boundedness of iterates `x_k = ∑ u ∈ A k, w k u • u` and `O(1 / (1 + k))` decay
of the conic subproblem residual `agcgSubObj F K (A k) (w k) - agcgObj F K N x_bar` (valid without
separability of the predual `V`). -/
theorem agcg_sublinear_subObj_rate {e : X ≃ₗᵢ[ℝ] StrongDual ℝ V}
    {N : X → ℝ} {K : X →ₗ[ℝ] Y} {K_star : Y →L[ℝ] V} {F : Y → ℝ} {gradF : Y → Y}
    (hN_conv : ConvexOn ℝ Set.univ N) (hN_nn : ∀ x, 0 ≤ N x)
    (hN_hom : ∀ t : ℝ, 0 ≤ t → ∀ x, N (t • x) = t * N x)
    (hN_coer : ∃ c > 0, ∀ x, c * ‖x‖ ≤ N x)
    (hK_cont : Continuous (fun φ : WeakDual ℝ V ↦ K (e.symm (WeakDual.toStrongDual φ))))
    (hK_adj : ∀ x y, ⟪K x, y⟫_ℝ = e x (K_star y))
    (hF_conv : ConvexOn ℝ Set.univ F)
    (hF_diff : ∀ y, HasFDerivAt F ((InnerProductSpace.toDual ℝ Y) (gradF y)) y)
    (hF_bdd : BddBelow (Set.range F))
    (hgrad_lip : ∀ S : Set Y, IsCompact S → ∃ L : ℝ≥0, LipschitzOnWith L gradF S)
    {A : ℕ → Finset X} {w : ℕ → X → ℝ} {uHat : ℕ → X}
    (hseq : IsAgcgNonTerminatingSeq e N K K_star F gradF A w uHat)
    {x_bar : X} (hmin : IsMinOn (agcgObj F K N) Set.univ x_bar) :
    ∃ (C R : ℝ), 0 < C ∧ 0 ≤ R ∧ (∀ k, ‖∑ u ∈ A k, w k u • u‖ ≤ R) ∧
      (∀ k, agcgSubObj F K (A k) (w k) - agcgObj F K N x_bar ≤ C / (1 + (k : ℝ))) := by
  classical
  obtain ⟨c, hc, hcoer⟩ := hN_coer; obtain ⟨F_min, hF_min⟩ := hF_bdd
  set M_W : ℝ := max 0 (agcgSubObj F K (A 0) (w 0) - F_min)
  set R : ℝ := max (M_W / c) (N x_bar / c)
  have hR_nn : 0 ≤ R := le_trans (div_nonneg (le_max_left _ _) hc.le) (le_max_left _ _)
  have hW_le : ∀ k, ∑ u ∈ A k, w k u ≤ M_W := fun k ↦ by
    have h1 : agcgSubObj F K (A k) (w k) ≤ agcgSubObj F K (A 0) (w 0) :=
      agcg_subObj_antitone hseq (Nat.zero_le k)
    have h2 : F_min ≤ F (∑ u ∈ A k, w k u • K u) := hF_min ⟨_, rfl⟩
    rw [agcgSubObj_def] at h1; exact le_trans (by linarith) (le_max_right _ _)
  have hxk_norm : ∀ k, ‖∑ u ∈ A k, w k u • u‖ ≤ R := fun k ↦ by
    have h1 := agcgObj_le_agcgSubObj (F := F) (K := K) hN_conv hN_hom
      ((hseq.1 k).trans extremePoints_subset) (fun u hu ↦ ((hseq.2.1 k).1 u hu).le)
    have hKeq : ∑ u ∈ A k, w k u • K u = K (∑ u ∈ A k, w k u • u) := by simp [map_sum, map_smul]
    rw [agcgObj_def, agcgSubObj_def, hKeq] at h1
    exact ((le_div_iff₀' hc).2 ((hcoer _).trans (by linarith [hW_le k]))).trans (le_max_left _ _)
  obtain ⟨hS_comp, hS_conv⟩ := agcg_compact_convex_image hK_cont R
  set S : Set Y := (fun φ : WeakDual ℝ V ↦ K (e.symm (WeakDual.toStrongDual φ))) ''
    (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ V) R)
  obtain ⟨L, hL⟩ := hgrad_lip S hS_comp
  obtain ⟨D, hD⟩ := hS_comp.isBounded.subset_closedBall (0 : Y)
  have hdiam : ∀ y₁ ∈ S, ∀ y₂ ∈ S, ‖y₂ - y₁‖ ≤ 2 * max D 0 := fun y₁ hy₁ y₂ hy₂ ↦ by
    have h1 : ‖y₁‖ ≤ max D 0 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using (hD hy₁).trans (le_max_left D 0)
    have h2 : ‖y₂‖ ≤ max D 0 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using (hD hy₂).trans (le_max_left D 0)
    linarith [norm_sub_le y₂ y₁]
  set r : ℕ → ℝ := fun k ↦ agcgSubObj F K (A k) (w k) - agcgObj F K N x_bar
  have hr_nn : ∀ k, 0 ≤ r k := fun k ↦ by
    have h1 := agcgObj_le_agcgSubObj (F := F) (K := K) hN_conv hN_hom
      ((hseq.1 k).trans extremePoints_subset) (fun u hu ↦ ((hseq.2.1 k).1 u hu).le)
    linarith [isMinOn_iff.1 hmin (∑ u ∈ A k, w k u • u) (mem_univ _)]
  have hrec : ∀ k, ∀ s ∈ Icc (0 : ℝ) 1,
      r (k + 1) ≤ (1 - s) * r k + (((L : ℝ) / 2) * (2 * max D 0) ^ 2) * s ^ 2 := by
    intro k s hs; set xk : X := ∑ u ∈ A k, w k u • u; set M : ℝ := N x_bar
    let w' : X → ℝ := fun u ↦ (1 - s) * w k u + if u = uHat k then s * M else 0
    have hopt := hseq.2.2.2.2.2.2 k w' fun u _ ↦ by
      have hwk : 0 ≤ w k u := if hu : u ∈ A k then ((hseq.2.1 k).1 u hu).le
        else by rw [(hseq.2.1 k).2.1 u hu]
      refine add_nonneg (mul_nonneg (sub_nonneg.2 hs.2) hwk) ?_
      split_ifs
      · exact mul_nonneg hs.1 (hN_nn x_bar)
      · exact le_rfl
    have hsum_wk : ∑ u ∈ insert (uHat k) (A k), w k u = ∑ u ∈ A k, w k u := by
      by_cases hu : uHat k ∈ A k
      · rw [Finset.insert_eq_of_mem hu]
      · simp [Finset.sum_insert hu, (hseq.2.1 k).2.1 (uHat k) hu]
    have hsum_Kwk : ∑ u ∈ insert (uHat k) (A k), w k u • K u = K xk := by
      have h1 : ∑ u ∈ insert (uHat k) (A k), w k u • K u = ∑ u ∈ A k, w k u • K u := by
        by_cases hu : uHat k ∈ A k
        · rw [Finset.insert_eq_of_mem hu]
        · simp [Finset.sum_insert hu, (hseq.2.1 k).2.1 (uHat k) hu]
      rw [h1]; simp [xk, map_sum, map_smul]
    have hsum_w' : ∑ u ∈ insert (uHat k) (A k), w' u =
        (1 - s) * (∑ u ∈ A k, w k u) + s * M := by
      simp only [w', Finset.sum_add_distrib, ← Finset.mul_sum, hsum_wk,
        Finset.sum_ite_eq', Finset.mem_insert_self, ↓reduceIte]
    have hsum_Kw' : ∑ u ∈ insert (uHat k) (A k), w' u • K u =
        K xk + s • (M • K (uHat k) - K xk) := by
      have h1 : ∑ u ∈ insert (uHat k) (A k), w' u • K u =
          (1 - s) • K xk + (s * M) • K (uHat k) := by
        simp only [w', add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, hsum_Kwk]
        congr 1; simp only [ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_insert_self,
          ↓reduceIte, mul_smul]
      rw [h1]; module
    have hKxk_S : K xk ∈ S := ⟨agcgWeak e xk, agcgWeak_mem_closedBall (hxk_norm k), by simp⟩
    have hMu_norm : ‖M • uHat k‖ ≤ R := by
      rw [norm_smul, Real.norm_of_nonneg (hN_nn x_bar)]
      exact (mul_le_mul_of_nonneg_left ((le_div_iff₀' hc).2 ((hcoer _).trans
        (extremePoints_subset (hseq.2.2.1 k)))) (hN_nn x_bar)).trans
        (by rw [mul_one_div]; exact le_max_right _ _)
    have hKMu_S : M • K (uHat k) ∈ S :=
      ⟨agcgWeak e (M • uHat k), agcgWeak_mem_closedBall hMu_norm, by simp [map_smul]⟩
    have hdesc := agcg_descent_lemma hS_conv hF_diff hL hKxk_S
      (hS_conv.add_smul_sub_mem hKxk_S hKMu_S hs)
    rw [add_sub_cancel_left, inner_smul_right, norm_smul, Real.norm_of_nonneg hs.1] at hdesc
    have hinner : ⟪gradF (K xk), M • K (uHat k) - K xk⟫_ℝ =
        e xk (-K_star (gradF (K xk))) - M * e (uHat k) (-K_star (gradF (K xk))) := by
      simpa [map_smul, smul_eq_mul] using
        agcg_inner_preadjoint_sub hK_adj (gradF (K xk)) xk (M • uHat k)
    have hsum_eq : ∑ u ∈ A k, w k u = e xk (-K_star (gradF (K xk))) :=
      agcg_sum_weights_eq_dual hK_adj hF_diff (hseq.2.1 k)
    have hlin := mul_le_mul_of_nonneg_left
      (agcg_residual_le_dual_gap hN_nn hN_hom ⟨c, hc, hcoer⟩ hK_adj hF_conv hF_diff hseq x_bar k)
      hs.1
    have hsq : (s * ‖M • K (uHat k) - K xk‖) ^ 2 ≤ (2 * max D 0) ^ 2 * s ^ 2 := by
      rw [mul_pow, mul_comm (s ^ 2)]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hdiam _ hKxk_S _ hKMu_S) 2) (sq_nonneg s)
    have hquad := mul_le_mul_of_nonneg_left hsq
      (div_nonneg L.coe_nonneg (by norm_num : (0 : ℝ) ≤ 2))
    rw [← mul_assoc] at hquad
    have hKxk_eq : K xk = ∑ u ∈ A k, w k u • K u := by simp [xk, map_sum, map_smul]
    have hopt' : agcgSubObj F K (A (k + 1)) (w (k + 1)) ≤
        F (K xk + s • (M • K (uHat k) - K xk)) + ((1 - s) * ∑ u ∈ A k, w k u + s * M) := by
      simpa [agcgSubObj_def, hsum_w', hsum_Kw'] using hopt
    have hrk_eq : r k = F (K xk) + (∑ u ∈ A k, w k u) - agcgObj F K N x_bar := by
      simp only [r, agcgSubObj_def, ← hKxk_eq]
    have hlin' : s * r k ≤
        s * (M * (e (uHat k) (-K_star (gradF (K xk))) - 1)) := hlin
    rw [hinner] at hdesc
    have halg : s * (e xk (-K_star (gradF (K xk))) - M * e (uHat k) (-K_star (gradF (K xk)))) +
        ((1 - s) * ∑ u ∈ A k, w k u + s * M) =
        (∑ u ∈ A k, w k u) - s * (M * (e (uHat k) (-K_star (gradF (K xk))) - 1)) := by
      rw [← hsum_eq]; ring
    have hstep : agcgSubObj F K (A (k + 1)) (w (k + 1)) - agcgObj F K N x_bar ≤
        r k - s * (M * (e (uHat k) (-K_star (gradF (K xk))) - 1)) +
          ((L : ℝ) / 2) * (2 * max D 0) ^ 2 * s ^ 2 := by linarith
    change agcgSubObj F K (A (k + 1)) (w (k + 1)) - agcgObj F K N x_bar ≤ _
    nlinarith
  obtain ⟨C, hC_pos, hC_bound⟩ := agcg_sublinear_recurrence hr_nn hrec
  exact ⟨C, R, hC_pos, hR_nn, hxk_norm, hC_bound⟩

/-- Every weak-`*` cluster point `x_cl` of a sequence `(x k)` whose objective values converge to
the global minimum `agcgObj F K N x_min` is itself a global minimizer. -/
theorem agcg_isMinOn_of_mapClusterPt {e : X ≃ₗᵢ[ℝ] StrongDual ℝ V}
    {N : X → ℝ} {K : X →ₗ[ℝ] Y} {F : Y → ℝ} {gradF : Y → Y}
    (hN_lsc : LowerSemicontinuous (fun φ : WeakDual ℝ V ↦ N (e.symm (WeakDual.toStrongDual φ))))
    (hK_cont : Continuous (fun φ : WeakDual ℝ V ↦ K (e.symm (WeakDual.toStrongDual φ))))
    (hF_diff : ∀ y, HasFDerivAt F ((InnerProductSpace.toDual ℝ Y) (gradF y)) y)
    {x : ℕ → X} {x_min x_cl : X} (hmin : IsMinOn (agcgObj F K N) Set.univ x_min)
    (htend : Tendsto (fun k ↦ agcgObj F K N (x k)) atTop (𝓝 (agcgObj F K N x_min)))
    (hcp : MapClusterPt (agcgWeak e x_cl) atTop (fun k ↦ agcgWeak e (x k))) :
    IsMinOn (agcgObj F K N) Set.univ x_cl := by
  have hlsc := agcg_lowerSemicontinuous_obj hN_lsc hK_cont hF_diff
  have hle : agcgObj F K N x_cl ≤ agcgObj F K N x_min := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hopen := hlsc (agcgWeak e x_cl) (agcgObj F K N x_cl - ε / 2) (by simp; linarith)
    have hfreq : ∃ᶠ k in atTop, agcgObj F K N x_cl - ε / 2 < agcgObj F K N (x k) := by
      simpa using mapClusterPt_iff_frequently.1 hcp _ hopen
    have hev := htend.eventually (Iio_mem_nhds (by linarith : agcgObj F K N x_min <
      agcgObj F K N x_min + ε / 2))
    obtain ⟨k, hk1, hk2⟩ := (hfreq.and_eventually hev).exists; linarith
  exact isMinOn_iff.2 fun z _ ↦ hle.trans (isMinOn_iff.1 hmin z (mem_univ z))

/-- Any norm-bounded minimizing sequence `(x k)` in `X` converges weak-`*` to `x_bar` whenever
`x_bar` is the unique global minimizer of `agcgObj F K N`. -/
theorem agcg_tendsto_of_unique_minimizer {e : X ≃ₗᵢ[ℝ] StrongDual ℝ V}
    {N : X → ℝ} {K : X →ₗ[ℝ] Y} {F : Y → ℝ} {gradF : Y → Y}
    (hN_lsc : LowerSemicontinuous (fun φ : WeakDual ℝ V ↦ N (e.symm (WeakDual.toStrongDual φ))))
    (hK_cont : Continuous (fun φ : WeakDual ℝ V ↦ K (e.symm (WeakDual.toStrongDual φ))))
    (hF_diff : ∀ y, HasFDerivAt F ((InnerProductSpace.toDual ℝ Y) (gradF y)) y)
    {x : ℕ → X} {x_bar : X} {R : ℝ} (hbdd : ∀ k, ‖x k‖ ≤ R)
    (hmin : IsMinOn (agcgObj F K N) Set.univ x_bar)
    (huniq : ∀ z, IsMinOn (agcgObj F K N) Set.univ z → z = x_bar)
    (htend : Tendsto (fun k ↦ agcgObj F K N (x k)) atTop (𝓝 (agcgObj F K N x_bar))) :
    Tendsto (fun k ↦ agcgWeak e (x k)) atTop (𝓝 (agcgWeak e x_bar)) := by
  refine (WeakDual.isCompact_closedBall 0 R).tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall fun k ↦ agcgWeak_mem_closedBall (hbdd k)) fun φ _ hcp ↦ ?_
  have hz_min := agcg_isMinOn_of_mapClusterPt hN_lsc hK_cont hF_diff hmin htend
    (by simpa using hcp : MapClusterPt (agcgWeak e (e.symm (WeakDual.toStrongDual φ))) atTop _)
  rw [← agcgWeak_apply_symm e φ, huniq _ hz_min]

/-- **Sublinear convergence of AGCG.** For any non-terminating AGCG trajectory with separable
predual `V`:
1. `agcgObj F K N (x k) - sInf (Set.range (agcgObj F K N)) ≤ C / (1 + k)` for some `C > 0`;
2. there exists a weak-`*` convergent subsequence `(x (φ m))`, and every weak-`*` cluster point of
   `(x k)` is a global minimizer of `agcgObj F K N`;
3. if the global minimizer `x_bar` is unique, the full sequence converges weak-`*` to `x_bar`. -/
theorem agcg_sublinear_convergence [TopologicalSpace.SeparableSpace V]
    (e : X ≃ₗᵢ[ℝ] StrongDual ℝ V)
    {N : X → ℝ} {K : X →ₗ[ℝ] Y} {K_star : Y →L[ℝ] V} {F : Y → ℝ} {gradF : Y → Y}
    (hN_conv : ConvexOn ℝ Set.univ N) (hN_nn : ∀ x, 0 ≤ N x)
    (hN_hom : ∀ t : ℝ, 0 ≤ t → ∀ x, N (t • x) = t * N x)
    (hN_coer : ∃ c > 0, ∀ x, c * ‖x‖ ≤ N x)
    (hN_lsc : LowerSemicontinuous (fun φ : WeakDual ℝ V ↦ N (e.symm (WeakDual.toStrongDual φ))))
    (hK_cont : Continuous (fun φ : WeakDual ℝ V ↦ K (e.symm (WeakDual.toStrongDual φ))))
    (hK_adj : ∀ x y, ⟪K x, y⟫_ℝ = e x (K_star y))
    (hF_conv : ConvexOn ℝ Set.univ F)
    (hF_diff : ∀ y, HasFDerivAt F ((InnerProductSpace.toDual ℝ Y) (gradF y)) y)
    (hF_bdd : BddBelow (Set.range F))
    (hgrad_lip : ∀ S : Set Y, IsCompact S → ∃ L : ℝ≥0, LipschitzOnWith L gradF S)
    {A : ℕ → Finset X} {w : ℕ → X → ℝ} {uHat : ℕ → X}
    (hseq : IsAgcgNonTerminatingSeq e N K K_star F gradF A w uHat) :
    let x : ℕ → X := fun k ↦ ∑ u ∈ A k, w k u • u
    (∃ C > 0, ∀ k : ℕ,
      agcgObj F K N (x k) - sInf (Set.range (agcgObj F K N)) ≤ C / (1 + (k : ℝ))) ∧
    (∃ x_bar : X, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun m ↦ agcgWeak e (x (φ m))) atTop (𝓝 (agcgWeak e x_bar))) ∧
    (∀ x_bar : X, MapClusterPt (agcgWeak e x_bar) atTop (fun k ↦ agcgWeak e (x k)) →
      IsMinOn (agcgObj F K N) Set.univ x_bar) ∧
    (∀ x_bar : X, IsMinOn (agcgObj F K N) Set.univ x_bar →
      (∀ z, IsMinOn (agcgObj F K N) Set.univ z → z = x_bar) →
      Tendsto (fun k ↦ agcgWeak e (x k)) atTop (𝓝 (agcgWeak e x_bar))) := by
  intro x
  obtain ⟨x_min, hmin⟩ := agcg_exists_minimizer e hN_coer hN_lsc hK_cont hF_diff hF_bdd
  have hinf_eq : sInf (Set.range (agcgObj F K N)) = agcgObj F K N x_min :=
    le_antisymm (csInf_le ⟨agcgObj F K N x_min, by rintro _ ⟨z, rfl⟩; exact hmin (mem_univ z)⟩
      ⟨x_min, rfl⟩) (le_csInf (range_nonempty _) (by rintro _ ⟨z, rfl⟩; exact hmin (mem_univ z)))
  obtain ⟨C, R, hC_pos, _, hbdd, hrate_sub⟩ := agcg_sublinear_subObj_rate hN_conv hN_nn hN_hom
    hN_coer hK_cont hK_adj hF_conv hF_diff hF_bdd hgrad_lip hseq hmin
  have hrate : ∀ k, agcgObj F K N (x k) - agcgObj F K N x_min ≤ C / (1 + (k : ℝ)) := fun k ↦ by
    have hle := agcgObj_le_agcgSubObj (F := F) (K := K) hN_conv hN_hom
      ((hseq.1 k).trans extremePoints_subset) (fun u hu ↦ ((hseq.2.1 k).1 u hu).le)
    linarith [hrate_sub k]
  have htend_obj : Tendsto (fun k ↦ agcgObj F K N (x k)) atTop (𝓝 (agcgObj F K N x_min)) := by
    have h0 : Tendsto (fun k : ℕ ↦ C / (1 + (k : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds |>.congr fun k ↦ add_comm _ _)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using h0.const_add (agcgObj F K N x_min))
      (fun k ↦ isMinOn_iff.1 hmin (x k) (mem_univ _)) (fun k ↦ by linarith [hrate k])
  refine ⟨⟨C, hC_pos, fun k ↦ by rw [hinf_eq]; exact hrate k⟩, ?_, ?_, ?_⟩
  · obtain ⟨φ_lim, _, φ, hφ_mono, hφ_tend⟩ :=
      (WeakDual.isSeqCompact_closedBall (𝕜 := ℝ) (E := V) 0 R)
        fun k ↦ agcgWeak_mem_closedBall (hbdd k)
    exact ⟨e.symm (WeakDual.toStrongDual φ_lim), φ, hφ_mono, by
      simpa [Function.comp_def] using hφ_tend⟩
  · exact fun x_bar hcp ↦ agcg_isMinOn_of_mapClusterPt hN_lsc hK_cont hF_diff hmin htend_obj hcp
  · intro x_bar hmin_b huniq
    rw [le_antisymm (hmin (mem_univ x_bar)) (hmin_b (mem_univ x_min))] at htend_obj
    exact agcg_tendsto_of_unique_minimizer hN_lsc hK_cont hF_diff hbdd hmin_b huniq htend_obj

end Sublinear

/-! ### Concrete sublinear-rate and weak-`*` minimizing-sequence witness on `ℝ²` -/

section Witness

/-- **Concrete sublinear recurrence and weak-`*` convergence witness on `ℝ²`.** On the separable
Hilbert space `E = EuclideanSpace ℝ (Fin 2)` with `N x = |x 0| + |x 1|`, `K = id`, and
`F y = (1 / 2) * ‖y - (2, 0)‖ ^ 2`:
1. the harmonic sequence `r k = 1 / (k + 1)` satisfies the quadratic descent recurrence of
   `agcg_sublinear_recurrence` with curvature constant `A₀ = 1`;
2. `x_bar = (1, 0)` is the unique global minimizer of `agcgObj F K N`;
3. the non-constant norm-bounded sequence `x k = (1 - 1 / (k + 2), 1 / (k + 2))` satisfies
   `agcgObj F K N (x k) → agcgObj F K N x_bar` and converges weak-`*` to `x_bar` via
   `agcg_tendsto_of_unique_minimizer`. -/
theorem agcg_sublinear_euclideanFin2_witness :
    let E := EuclideanSpace ℝ (Fin 2)
    let e : E ≃ₗᵢ[ℝ] StrongDual ℝ E := InnerProductSpace.toDual ℝ E
    let N : E → ℝ := fun x ↦ |x 0| + |x 1|
    let K : E →ₗ[ℝ] E := LinearMap.id
    let y₀ : E := WithLp.toLp 2 ![2, 0]
    let F : E → ℝ := fun y ↦ (1 / 2 : ℝ) * ‖y - y₀‖ ^ 2
    let x_bar : E := WithLp.toLp 2 ![1, 0]
    let x : ℕ → E := fun k ↦ WithLp.toLp 2 ![1 - 1 / ((k : ℝ) + 2), 1 / ((k : ℝ) + 2)]
    TopologicalSpace.SeparableSpace E ∧
      (∃ C > 0, ∀ k : ℕ, 1 / ((k : ℝ) + 1) ≤ C / (1 + (k : ℝ))) ∧
      IsMinOn (agcgObj F K N) Set.univ x_bar ∧
      (∀ z : E, IsMinOn (agcgObj F K N) Set.univ z → z = x_bar) ∧
      Tendsto (fun k ↦ agcgWeak e (x k)) atTop (𝓝 (agcgWeak e x_bar)) := by
  intro E e N K y₀ F x_bar x
  have hxbar : x_bar.ofLp 0 = 1 ∧ x_bar.ofLp 1 = 0 := ⟨rfl, rfl⟩
  have hy0 : y₀.ofLp 0 = 2 ∧ y₀.ofLp 1 = 0 := ⟨rfl, rfl⟩
  have hrec : ∃ C > 0, ∀ k : ℕ, 1 / ((k : ℝ) + 1) ≤ C / (1 + (k : ℝ)) := by
    refine agcg_sublinear_recurrence (A₀ := 1) (fun k ↦ by positivity) fun k s _ ↦ ?_
    rw [show ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 by push_cast; ring]
    have hk1 : 0 < (k : ℝ) + 1 := by positivity
    have hk2 : 0 < (k : ℝ) + 2 := by positivity
    have hpos : 0 < 4 * ((k : ℝ) + 1) ^ 2 * ((k : ℝ) + 2) := by positivity
    suffices h : 0 ≤ ((1 - s) * (1 / ((k : ℝ) + 1)) + 1 * s ^ 2 - 1 / ((k : ℝ) + 2)) *
        (4 * ((k : ℝ) + 1) ^ 2 * ((k : ℝ) + 2)) by
      have := nonneg_of_mul_nonneg_left h hpos; linarith
    have hid : ((1 - s) * (1 / ((k : ℝ) + 1)) + 1 * s ^ 2 - 1 / ((k : ℝ) + 2)) *
        (4 * ((k : ℝ) + 1) ^ 2 * ((k : ℝ) + 2)) =
        ((k : ℝ) + 2) * (2 * ((k : ℝ) + 1) * s - 1) ^ 2 + (3 * (k : ℝ) + 2) := by
      field_simp [hk1.ne', hk2.ne']; ring
    rw [hid]; positivity
  have hval : ∀ z : E, agcgObj F K N z =
      (3 / 2 : ℝ) + (1 / 2 : ℝ) * (z.ofLp 0 - 1) ^ 2 + (|z.ofLp 0| - z.ofLp 0) +
        (1 / 2 : ℝ) * (z.ofLp 1) ^ 2 + |z.ofLp 1| := fun z ↦ by
    simp only [agcgObj_def, F, K, N, LinearMap.id_apply]
    have hz : ‖z - y₀‖ ^ 2 = (z.ofLp 0 - 2) ^ 2 + (z.ofLp 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      change ‖z.ofLp 0 - y₀.ofLp 0‖ ^ 2 + ‖z.ofLp 1 - y₀.ofLp 1‖ ^ 2 = _
      rw [hy0.1, hy0.2, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    rw [hz]; change (1 / 2 : ℝ) * _ + (|z.ofLp 0| + |z.ofLp 1|) = _; ring
  have hval_bar : agcgObj F K N x_bar = 3 / 2 := by
    rw [hval x_bar, hxbar.1, hxbar.2]; norm_num
  have hmin : IsMinOn (agcgObj F K N) Set.univ x_bar := isMinOn_iff.2 fun z _ ↦ by
    rw [hval_bar, hval z]
    nlinarith [sq_nonneg (z.ofLp 0 - 1), le_abs_self (z.ofLp 0),
      sq_nonneg (z.ofLp 1), abs_nonneg (z.ofLp 1)]
  have huniq : ∀ z : E, IsMinOn (agcgObj F K N) Set.univ z → z = x_bar := fun z hz ↦ by
    have hle := isMinOn_iff.1 hz x_bar (mem_univ _)
    rw [hval_bar, hval z] at hle
    have hz0 : (z.ofLp 0 - 1) ^ 2 ≤ 0 := by
      nlinarith [le_abs_self (z.ofLp 0), sq_nonneg (z.ofLp 1), abs_nonneg (z.ofLp 1)]
    have hz1 : (z.ofLp 1) ^ 2 ≤ 0 := by
      nlinarith [sq_nonneg (z.ofLp 0 - 1), le_abs_self (z.ofLp 0), abs_nonneg (z.ofLp 1)]
    ext i; fin_cases i
    · change z.ofLp 0 = x_bar.ofLp 0
      rw [hxbar.1, sub_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hz0 (sq_nonneg _)))]
    · change z.ofLp 1 = x_bar.ofLp 1
      rw [hxbar.2, sq_eq_zero_iff.1 (le_antisymm hz1 (sq_nonneg _))]
  let u₀ : E := WithLp.toLp 2 ![1, 0]
  let u₁ : E := WithLp.toLp 2 ![0, 1]
  have hu0 : u₀.ofLp 0 = 1 ∧ u₀.ofLp 1 = 0 := ⟨rfl, rfl⟩
  have hu1 : u₁.ofLp 0 = 0 ∧ u₁.ofLp 1 = 1 := ⟨rfl, rfl⟩
  have hinner2 : ∀ a b : E, ⟪a, b⟫_ℝ = a.ofLp 0 * b.ofLp 0 + a.ofLp 1 * b.ofLp 1 := fun a b ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
  have hcoord : ∀ φ : WeakDual ℝ E,
      (e.symm (WeakDual.toStrongDual φ)).ofLp 0 = φ u₀ ∧
      (e.symm (WeakDual.toStrongDual φ)).ofLp 1 = φ u₁ := fun φ ↦ by
    have h0 : ⟪e.symm (WeakDual.toStrongDual φ), u₀⟫_ℝ = φ u₀ :=
      congrArg (fun f : StrongDual ℝ E ↦ f u₀)
        (LinearIsometryEquiv.apply_symm_apply e (WeakDual.toStrongDual φ))
    have h1 : ⟪e.symm (WeakDual.toStrongDual φ), u₁⟫_ℝ = φ u₁ :=
      congrArg (fun f : StrongDual ℝ E ↦ f u₁)
        (LinearIsometryEquiv.apply_symm_apply e (WeakDual.toStrongDual φ))
    rw [hinner2] at h0 h1
    simp only [hu0, hu1, mul_one, mul_zero, add_zero, zero_add] at h0 h1
    exact ⟨h0, h1⟩
  have hN_lsc : LowerSemicontinuous
      (fun φ : WeakDual ℝ E ↦ N (e.symm (WeakDual.toStrongDual φ))) := by
    have heq : (fun φ : WeakDual ℝ E ↦ N (e.symm (WeakDual.toStrongDual φ))) =
        fun φ ↦ |φ u₀| + |φ u₁| := funext fun φ ↦ by
      change |(e.symm (WeakDual.toStrongDual φ)).ofLp 0| +
        |(e.symm (WeakDual.toStrongDual φ)).ofLp 1| = _
      rw [(hcoord φ).1, (hcoord φ).2]
    rw [heq]; exact ((WeakBilin.eval_continuous _ u₀).abs.add
      (WeakBilin.eval_continuous _ u₁).abs).lowerSemicontinuous
  have hK_cont : Continuous (fun φ : WeakDual ℝ E ↦ K (e.symm (WeakDual.toStrongDual φ))) := by
    have heq : (fun φ : WeakDual ℝ E ↦ K (e.symm (WeakDual.toStrongDual φ))) =
        fun φ ↦ φ u₀ • u₀ + φ u₁ • u₁ := funext fun φ ↦ by
      ext i; fin_cases i
      · change (e.symm (WeakDual.toStrongDual φ)).ofLp 0 = φ u₀ * u₀.ofLp 0 + φ u₁ * u₁.ofLp 0
        rw [(hcoord φ).1, hu0.1, hu1.1, mul_one, mul_zero, add_zero]
      · change (e.symm (WeakDual.toStrongDual φ)).ofLp 1 = φ u₀ * u₀.ofLp 1 + φ u₁ * u₁.ofLp 1
        rw [(hcoord φ).2, hu0.2, hu1.2, mul_one, mul_zero, zero_add]
    rw [heq]; exact ((WeakBilin.eval_continuous _ u₀).smul continuous_const).add
      ((WeakBilin.eval_continuous _ u₁).smul continuous_const)
  have hF_diff : ∀ y : E, HasFDerivAt F ((InnerProductSpace.toDual ℝ E) (y - y₀)) y := fun y ↦ by
    have h1 : HasFDerivAt (fun z : E ↦ ‖z - y₀‖ ^ 2)
        ((2 : ℝ) • (InnerProductSpace.toDual ℝ E) (y - y₀)) y := by
      refine ((hasStrictFDerivAt_norm_sq (y - y₀)).hasFDerivAt.comp y
        ((hasFDerivAt_id y).sub_const y₀)).congr_fderiv ?_
      ext v; simp [InnerProductSpace.toDual_apply_apply, real_inner_comm]
    refine (h1.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
    ext v; simp [InnerProductSpace.toDual_apply_apply]
  have hbdd : ∀ k, ‖x k‖ ≤ 2 := fun k ↦ by
    have hk_le : 1 / ((k : ℝ) + 2) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    have hk_nn : 0 ≤ 1 / ((k : ℝ) + 2) := by positivity
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    change ‖1 - 1 / ((k : ℝ) + 2)‖ ^ 2 + ‖1 / ((k : ℝ) + 2)‖ ^ 2 ≤ 2 ^ 2
    rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hk_nn]; nlinarith
  have htend_obj : Tendsto (fun k ↦ agcgObj F K N (x k)) atTop (𝓝 (agcgObj F K N x_bar)) := by
    rw [hval_bar]
    have hform : (fun k ↦ agcgObj F K N (x k)) =
        fun k : ℕ ↦ (3 / 2 : ℝ) + (1 / ((k : ℝ) + 2)) ^ 2 + 1 / ((k : ℝ) + 2) :=
      funext fun k ↦ by
        have hk_le : 1 / ((k : ℝ) + 2) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
        have hk_nn : 0 ≤ 1 / ((k : ℝ) + 2) := by positivity
        rw [hval (x k)]
        change (3 / 2 : ℝ) + (1 / 2 : ℝ) * ((1 - 1 / ((k : ℝ) + 2)) - 1) ^ 2 +
          (|1 - 1 / ((k : ℝ) + 2)| - (1 - 1 / ((k : ℝ) + 2))) +
          (1 / 2 : ℝ) * (1 / ((k : ℝ) + 2)) ^ 2 + |1 / ((k : ℝ) + 2)| = _
        rw [abs_of_nonneg (by linarith), abs_of_nonneg hk_nn]; ring
    rw [hform]
    have h0 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using (tendsto_const_nhds.add (h0.pow 2)).add h0
  exact ⟨inferInstance, hrec, hmin, huniq,
    agcg_tendsto_of_unique_minimizer hN_lsc hK_cont hF_diff hbdd hmin huniq htend_obj⟩

end Witness

end Optimization

end

end
