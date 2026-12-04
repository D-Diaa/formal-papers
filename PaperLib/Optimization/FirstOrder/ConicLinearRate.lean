/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.ConicConditionalGradient

import PaperLib.Optimization.FirstOrder.ConicClusterBounds
import PaperLib.Optimization.FirstOrder.ConicSublinearRate
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Lump-Step Contraction and Eventual Linear Convergence of AGCG

Lump-step (cluster mass transfer) one-step contraction and eventual geometric (`O(ζ ^ k)`,
`0 < ζ < 1`) convergence of the Accelerated Generalized Conditional Gradient (AGCG) method
(Pieper and Walter, *SIAM J. Control Optim.* 59 (2021), 78–104), together with a complete
non-degenerate planar `ℓ¹` structural witness on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `Optimization.agcg_lump_step_contraction`: one-step geometric contraction of the conic subproblem
  residual `r_{k + 1} ≤ (1 - (c₁ / 2) * min 1 (c₁ / C₂)) * r_k` obtained by lumping the active
  cluster mass around `uBar j_star` onto the newly inserted extremal atom `uHat k` while dropping
  inactive stray atoms.
* `Optimization.agcg_linear_convergence`: eventual `O(ζ ^ k)` linear convergence of both the
  composite objective residual `agcgObj F K N (x k) - agcgObj F K N x_bar` and the squared forward
  error `(θ_F / 2) * ‖K (x k) - K x_bar‖ ^ 2`, norm convergence `K (x k) → K x_bar`, and weak-`*`
  convergence `agcgWeak e (x k) → agcgWeak e x_bar`.
* `Optimization.agcg_euclideanFin2_l1_witness`: concrete `EuclideanSpace ℝ (Fin 2)` witness with
  the `ℓ¹` gauge, identity operator, and quadratic fidelity jointly inhabiting all functional and
  structural hypotheses of `agcg_exists_minimizer` and `agcg_linear_convergence`.
-/

@[expose] public section

noncomputable section

open Filter Function Metric Set Topology BigOperators
open scoped InnerProductSpace NNReal

namespace Optimization

/-! ### Lump-step contraction and eventual linear convergence -/

section Linear

variable {V X Y : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- **Lump-step geometric contraction.** When the newly selected extremal atom `uHat k` falls into
the active weak-`*` neighborhood `W j_star` and the cluster weight `∑ u ∈ Aj j_star, w k u` is at
least `lam_min / 2`, transferring that cluster's weight onto `uHat k` and zeroing stray weights in
`A0` contracts the conic subproblem residual `r_k` by `1 - (c₁ / 2) * min 1 (c₁ / C₂)`. -/
theorem agcg_lump_step_contraction {e : X ≃ₗᵢ[ℝ] StrongDual ℝ V}
    {N : X → ℝ} {K : X →ₗ[ℝ] Y} {K_star : Y →L[ℝ] V} {F : Y → ℝ} {gradF : Y → Y}
    (hN_nn : ∀ x, 0 ≤ N x) (hN_hom : ∀ t : ℝ, 0 ≤ t → ∀ x, N (t • x) = t * N x)
    (hN_coer : ∃ c > 0, ∀ x, c * ‖x‖ ≤ N x) (hK_adj : ∀ x y, ⟪K x, y⟫_ℝ = e x (K_star y))
    (hF_conv : ConvexOn ℝ Set.univ F)
    (hF_diff : ∀ y, HasFDerivAt F ((InnerProductSpace.toDual ℝ Y) (gradF y)) y)
    {A : ℕ → Finset X} {w : ℕ → X → ℝ} {uHat : ℕ → X}
    (hseq : IsAgcgNonTerminatingSeq e N K K_star F gradF A w uHat)
    {S : Set Y} {L : ℝ≥0} (hS_conv : Convex ℝ S) (hL : LipschitzOnWith L gradF S)
    {x_bar : X} {m : ℕ} {uBar : Fin m → X} {lamBar : Fin m → ℝ}
    (hlam_pos : ∀ j, 0 < lamBar j) (hN_bar_eq : N x_bar = ∑ j, lamBar j)
    {W : Fin m → Set (WeakDual ℝ V)} [∀ j, DecidablePred (fun u ↦ agcgWeak e u ∈ W j)]
    (hW_disj : Pairwise (Function.onFun Disjoint W))
    {g : X → X → ℝ} {C_K θ_q θ_F δ₀ M_W M_K : ℝ}
    (hC_K : 0 < C_K) (hθ_q : 0 < θ_q) (hθ_F : 0 < θ_F) (hM_W : 0 ≤ M_W)
    (hg_cond : ∀ j, ∀ u ∈ ({x : X | N x ≤ 1}).extremePoints ℝ, agcgWeak e u ∈ W j →
      0 ≤ g u (uBar j) ∧ ‖K (u - uBar j)‖ ≤ C_K * g u (uBar j) ∧
        θ_q * (g u (uBar j)) ^ 2 ≤ 1 - e u (-K_star (gradF (K x_bar))))
    (huBar_B : ∀ j, uBar j ∈ ({x : X | N x ≤ 1}).extremePoints ℝ)
    (huBar_one : ∀ j, e (uBar j) (-K_star (gradF (K x_bar))) = 1)
    {k : ℕ} {j_star : Fin m} (hj_star : agcgWeak e (uHat k) ∈ W j_star)
    (hW_le : ∑ u ∈ A k, w k u ≤ M_W)
    (hS_mem : ∀ wTilde : X → ℝ, let _ := Classical.decEq X
      (∀ u ∈ insert (uHat k) (A k), 0 ≤ wTilde u) →
      (∑ u ∈ insert (uHat k) (A k), wTilde u ≤ M_W) →
      (∑ u ∈ insert (uHat k) (A k), wTilde u • K u) ∈ S)
    (hKxk_S : K (∑ u ∈ A k, w k u • u) ∈ S) (hKybar_S : K x_bar ∈ S)
    (hr_nn : 0 ≤ agcgSubObj F K (A k) (w k) - agcgObj F K N x_bar)
    (hKdiff : ‖K (∑ u ∈ A k, w k u • u) - K x_bar‖ ≤
      Real.sqrt (2 / θ_F) * Real.sqrt (agcgSubObj F K (A k) (w k) - agcgObj F K N x_bar))
    (hdj_bound :
      ‖∑ u ∈ (A k).filter (fun u ↦ agcgWeak e u ∈ W j_star), w k u • (K u - K (uBar j_star))‖ ≤
      C_K * Real.sqrt (M_W / θ_q) *
        Real.sqrt (agcgSubObj F K (A k) (w k) - agcgObj F K N x_bar))
    (hA0_bound : ‖∑ u ∈ (A k).filter (fun u ↦ ∀ j, agcgWeak e u ∉ W j), w k u • K u‖ ≤
      (M_K / δ₀) * Real.sqrt (agcgSubObj F K (A k) (w k) - agcgObj F K N x_bar))
    (hmj_ge : (Finset.univ.inf' ⟨j_star, Finset.mem_univ _⟩ lamBar) / 2 ≤
      ∑ u ∈ (A k).filter (fun u ↦ agcgWeak e u ∈ W j_star), w k u) :
    let r_k := agcgSubObj F K (A k) (w k) - agcgObj F K N x_bar
    let r_next := agcgSubObj F K (A (k + 1)) (w (k + 1)) - agcgObj F K N x_bar
    let lam_min := Finset.univ.inf' ⟨j_star, Finset.mem_univ _⟩ lamBar
    let c₁ := lam_min / (2 * N x_bar)
    let C_diff := M_W * C_K ^ 2 * (L : ℝ) / θ_q * Real.sqrt (2 / θ_F) +
      C_K * Real.sqrt (M_W / θ_q) + M_K / δ₀
    let C₂ := max 1 ((L : ℝ) * C_diff ^ 2)
    r_next ≤ (1 - (c₁ / 2) * min 1 (c₁ / C₂)) * r_k := by
  classical
  intro r_k r_next lam_min c₁ C_diff C₂
  set xk : X := ∑ u ∈ A k, w k u • u; set y_bar : Y := K x_bar
  set qk : V := -K_star (gradF (K xk)); set q_bar : V := -K_star (gradF y_bar)
  let Aj : Fin m → Finset X := fun j ↦ (A k).filter (fun u ↦ agcgWeak e u ∈ W j)
  let A0 : Finset X := (A k).filter (fun u ↦ ∀ j, agcgWeak e u ∉ W j)
  let mj : Fin m → ℝ := fun j ↦ ∑ u ∈ Aj j, w k u
  have hg_uHat : g (uHat k) (uBar j_star) ≤
      (C_K * (L : ℝ) / θ_q) * Real.sqrt (2 / θ_F) * Real.sqrt r_k := by
    have hgc := hg_cond j_star (uHat k) (hseq.2.2.1 k) hj_star
    have h1 : 1 - e (uHat k) q_bar ≤ e (uHat k - uBar j_star) (qk - q_bar) := by
      have hmax := hseq.2.2.2.2.1 k (uBar j_star) (extremePoints_subset (huBar_B j_star))
      simp only [map_sub, sub_apply]
      linarith [huBar_one j_star]
    have h2 : e (uHat k - uBar j_star) (qk - q_bar) ≤
        C_K * g (uHat k) (uBar j_star) * ((L : ℝ) * ‖K xk - y_bar‖) := by
      rw [show e (uHat k - uBar j_star) (qk - q_bar) =
          ⟪K (uHat k - uBar j_star), gradF y_bar - gradF (K xk)⟫_ℝ by
        simp only [qk, q_bar, neg_sub_neg, ← map_sub, ← hK_adj]]
      have hlip := hL.norm_sub_le hKybar_S hKxk_S; rw [norm_sub_rev y_bar (K xk)] at hlip
      exact (real_inner_le_norm _ _).trans
        (mul_le_mul hgc.2.1 hlip (norm_nonneg _) (mul_nonneg hC_K.le hgc.1))
    rcases eq_or_lt_of_le hgc.1 with hg0 | hg_pos
    · rw [← hg0]; positivity
    · have h5 : g (uHat k) (uBar j_star) ≤ (C_K * (L : ℝ) / θ_q) * ‖K xk - y_bar‖ := by
        rw [div_mul_eq_mul_div, le_div_iff₀' hθ_q]; nlinarith [hgc.2.2]
      calc g (uHat k) (uBar j_star) ≤ (C_K * (L : ℝ) / θ_q) * ‖K xk - y_bar‖ := h5
        _ ≤ (C_K * (L : ℝ) / θ_q) * (Real.sqrt (2 / θ_F) * Real.sqrt r_k) :=
          mul_le_mul_of_nonneg_left hKdiff (by positivity)
        _ = (C_K * (L : ℝ) / θ_q) * Real.sqrt (2 / θ_F) * Real.sqrt r_k := by ring
  have huHat_not_mem : uHat k ∉ A k := fun hmem ↦ by
    linarith [agcg_kkt_eq_one_of_mem hK_adj hF_diff (hseq.2.1 k) hmem, hseq.2.2.2.1 k]
  let wTilde : X → ℝ := fun u ↦
    if u = uHat k then mj j_star else if u ∈ A0 ∨ u ∈ Aj j_star then 0 else w k u
  have hwTilde_nn : ∀ u ∈ insert (uHat k) (A k), 0 ≤ wTilde u := fun u _ ↦ by
    simp only [wTilde]; split_ifs
    · exact Finset.sum_nonneg fun v hv ↦ ((hseq.2.1 k).1 v (Finset.mem_filter.1 hv).1).le
    · exact le_rfl
    · exact if hu : u ∈ A k then ((hseq.2.1 k).1 u hu).le else by rw [(hseq.2.1 k).2.1 u hu]
  have hwTilde_eq_A : ∀ j, j ≠ j_star → ∀ u ∈ Aj j, wTilde u = w k u := fun j hj u hu ↦ by
    have hne : u ≠ uHat k := fun heq ↦ huHat_not_mem (heq ▸ (Finset.mem_filter.1 hu).1)
    have hnot0 : u ∉ A0 := fun h0 ↦ (Finset.mem_filter.1 h0).2 j (Finset.mem_filter.1 hu).2
    have hnotjs : u ∉ Aj j_star := fun hjs ↦ Set.disjoint_left.1 (hW_disj hj)
      (Finset.mem_filter.1 hu).2 (Finset.mem_filter.1 hjs).2
    simp [wTilde, hne, hnot0, hnotjs]
  have hwTilde_zero_A0 : ∀ u ∈ A0, wTilde u = 0 := fun u hu ↦ by
    have hne : u ≠ uHat k := fun heq ↦ huHat_not_mem (heq ▸ (Finset.mem_filter.1 hu).1)
    simp [wTilde, hne, hu]
  have hwTilde_zero_js : ∀ u ∈ Aj j_star, wTilde u = 0 := fun u hu ↦ by
    have hne : u ≠ uHat k := fun heq ↦ huHat_not_mem (heq ▸ (Finset.mem_filter.1 hu).1)
    simp [wTilde, hne, hu]
  have hwTilde_hat : wTilde (uHat k) = mj j_star := by simp [wTilde]
  have hsum_wTilde_le : ∑ u ∈ insert (uHat k) (A k), wTilde u ≤ M_W := by
    have hpart_wT := agcg_finset_partition (e := e) hW_disj (A k) wTilde
    have hpart_w := agcg_finset_partition (e := e) hW_disj (A k) (w k)
    rw [Finset.sum_insert huHat_not_mem, hwTilde_hat, hpart_wT]
    change mj j_star + ((∑ u ∈ A0, wTilde u) + ∑ j : Fin m, ∑ u ∈ Aj j, wTilde u) ≤ M_W
    rw [Finset.sum_eq_zero hwTilde_zero_A0, zero_add,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j_star), Finset.sum_eq_zero hwTilde_zero_js,
      zero_add, Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl
        (hwTilde_eq_A j (Finset.ne_of_mem_erase hj)),
      Finset.add_sum_erase (f := mj) _ (Finset.mem_univ j_star)]
    have hm0_nn : 0 ≤ ∑ u ∈ A0, w k u := Finset.sum_nonneg fun u hu ↦
      ((hseq.2.1 k).1 u (Finset.mem_filter.1 hu).1).le
    linarith
  set yTilde : Y := ∑ u ∈ insert (uHat k) (A k), wTilde u • K u
  have hKwTilde_norm : ‖yTilde - K xk‖ ≤ C_diff * Real.sqrt r_k := by
    have hdiff_eq : yTilde - K xk = mj j_star • K (uHat k - uBar j_star) -
        (∑ u ∈ Aj j_star, w k u • (K u - K (uBar j_star))) - ∑ u ∈ A0, w k u • K u := by
      have hKx : K xk = (∑ u ∈ A0, w k u • K u) + ∑ j : Fin m, ∑ u ∈ Aj j, w k u • K u := by
        simp only [xk, map_sum, map_smul]
        exact agcg_finset_partition (e := e) hW_disj (A k) (fun u ↦ w k u • K u)
      have hy : yTilde = mj j_star • K (uHat k) +
          ∑ j ∈ Finset.univ.erase j_star, ∑ u ∈ Aj j, w k u • K u := by
        rw [show yTilde = wTilde (uHat k) • K (uHat k) + ∑ u ∈ A k, wTilde u • K u from
          Finset.sum_insert huHat_not_mem, hwTilde_hat,
          agcg_finset_partition (e := e) hW_disj (A k) (fun u ↦ wTilde u • K u)]
        change mj j_star • K (uHat k) + ((∑ u ∈ A0, wTilde u • K u) +
          ∑ j : Fin m, ∑ u ∈ Aj j, wTilde u • K u) = _
        rw [Finset.sum_eq_zero fun u hu ↦ by simp [hwTilde_zero_A0 u hu], zero_add,
          ← Finset.add_sum_erase _ _ (Finset.mem_univ j_star),
          Finset.sum_eq_zero fun u hu ↦ by simp [hwTilde_zero_js u hu], zero_add]
        congr 1; exact Finset.sum_congr rfl fun j hj ↦
          Finset.sum_congr rfl fun u hu ↦ by rw [hwTilde_eq_A j (Finset.ne_of_mem_erase hj) u hu]
      have hcl : ∑ u ∈ Aj j_star, w k u • K u =
          mj j_star • K (uBar j_star) + ∑ u ∈ Aj j_star, w k u • (K u - K (uBar j_star)) := by
        simp only [mj, Finset.sum_smul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun u _ ↦ by module
      rw [hy, hKx, ← Finset.add_sum_erase (s := Finset.univ)
        (f := fun j ↦ ∑ u ∈ Aj j, w k u • K u) (Finset.mem_univ j_star), hcl, map_sub]
      module
    rw [hdiff_eq]
    have hmj_nn : 0 ≤ mj j_star := Finset.sum_nonneg fun u hu ↦
      ((hseq.2.1 k).1 u (Finset.mem_filter.1 hu).1).le
    have hmj_le : mj j_star ≤ M_W := by
      have h1 := Finset.single_le_sum (f := mj) (fun j _ ↦ Finset.sum_nonneg fun u hu ↦
        ((hseq.2.1 k).1 u (Finset.mem_filter.1 hu).1).le) (Finset.mem_univ j_star)
      have hm0_nn : 0 ≤ ∑ u ∈ A0, w k u := Finset.sum_nonneg fun u hu ↦
        ((hseq.2.1 k).1 u (Finset.mem_filter.1 hu).1).le
      have hpart := agcg_finset_partition (e := e) hW_disj (A k) (w k)
      linarith [hW_le, hpart]
    have hterm1 : ‖mj j_star • K (uHat k - uBar j_star)‖ ≤
        M_W * C_K ^ 2 * (L : ℝ) / θ_q * Real.sqrt (2 / θ_F) * Real.sqrt r_k := by
      rw [norm_smul, Real.norm_of_nonneg hmj_nn]
      have hK_uHat : ‖K (uHat k - uBar j_star)‖ ≤
          C_K ^ 2 * (L : ℝ) / θ_q * Real.sqrt (2 / θ_F) * Real.sqrt r_k := by
        calc ‖K (uHat k - uBar j_star)‖ ≤ C_K * g (uHat k) (uBar j_star) :=
              (hg_cond j_star (uHat k) (hseq.2.2.1 k) hj_star).2.1
          _ ≤ C_K * ((C_K * (L : ℝ) / θ_q) * Real.sqrt (2 / θ_F) * Real.sqrt r_k) :=
              mul_le_mul_of_nonneg_left hg_uHat hC_K.le
          _ = C_K ^ 2 * (L : ℝ) / θ_q * Real.sqrt (2 / θ_F) * Real.sqrt r_k := by ring
      calc mj j_star * ‖K (uHat k - uBar j_star)‖
          ≤ M_W * (C_K ^ 2 * (L : ℝ) / θ_q * Real.sqrt (2 / θ_F) * Real.sqrt r_k) :=
            mul_le_mul hmj_le hK_uHat (norm_nonneg _) hM_W
        _ = M_W * C_K ^ 2 * (L : ℝ) / θ_q * Real.sqrt (2 / θ_F) * Real.sqrt r_k := by ring
    have htr1 := norm_sub_le (mj j_star • K (uHat k - uBar j_star) -
      ∑ u ∈ Aj j_star, w k u • (K u - K (uBar j_star))) (∑ u ∈ A0, w k u • K u)
    have htr2 := norm_sub_le (mj j_star • K (uHat k - uBar j_star))
      (∑ u ∈ Aj j_star, w k u • (K u - K (uBar j_star)))
    simp only [C_diff]; linarith [hdj_bound, hA0_bound]
  have hlam_min_pos : 0 < lam_min := by
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' ⟨j_star, Finset.mem_univ _⟩ lamBar
    rw [show lam_min = lamBar j from hj]; exact hlam_pos j
  have hN_bar_pos : 0 < N x_bar := by
    rw [hN_bar_eq]; exact Finset.sum_pos (fun j _ ↦ hlam_pos j) ⟨j_star, Finset.mem_univ _⟩
  have hc₁_pos : 0 < c₁ := div_pos hlam_min_pos (by positivity)
  have hC₂_pos : 0 < C₂ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set s : ℝ := min 1 (c₁ / C₂)
  have hs_pos : 0 < s := lt_min zero_lt_one (div_pos hc₁_pos hC₂_pos)
  have hs_le_one : s ≤ 1 := min_le_left _ _
  let w' : X → ℝ := fun u ↦ (1 - s) * w k u + s * wTilde u
  have hopt := hseq.2.2.2.2.2.2 k w' fun u hu ↦ add_nonneg
    (mul_nonneg (sub_nonneg.2 hs_le_one)
      (if h : u ∈ A k then ((hseq.2.1 k).1 u h).le else by rw [(hseq.2.1 k).2.1 u h]))
    (mul_nonneg hs_pos.le (hwTilde_nn u hu))
  have hsum_wk : ∑ u ∈ insert (uHat k) (A k), w k u = ∑ u ∈ A k, w k u := by
    simp [Finset.sum_insert huHat_not_mem, (hseq.2.1 k).2.1 (uHat k) huHat_not_mem]
  have hsum_Kwk : ∑ u ∈ insert (uHat k) (A k), w k u • K u = K xk := by
    simp [Finset.sum_insert huHat_not_mem, (hseq.2.1 k).2.1 (uHat k) huHat_not_mem,
      xk, map_sum, map_smul]
  have hsum_w' : ∑ u ∈ insert (uHat k) (A k), w' u =
      (∑ u ∈ A k, w k u) + s * ((∑ u ∈ insert (uHat k) (A k), wTilde u) - ∑ u ∈ A k, w k u) := by
    simp only [w', Finset.sum_add_distrib, ← Finset.mul_sum, hsum_wk]; ring
  have hsum_Kw' : ∑ u ∈ insert (uHat k) (A k), w' u • K u = K xk + s • (yTilde - K xk) := by
    have h1 : ∑ u ∈ insert (uHat k) (A k), w' u • K u = (1 - s) • K xk + s • yTilde := by
      simp only [w', add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, hsum_Kwk,
        yTilde]
    rw [h1]; module
  have hdesc := agcg_descent_lemma hS_conv hF_diff hL hKxk_S
    (hS_conv.add_smul_sub_mem hKxk_S (hS_mem wTilde hwTilde_nn hsum_wTilde_le)
      ⟨hs_pos.le, hs_le_one⟩)
  rw [add_sub_cancel_left, inner_smul_right, norm_smul, Real.norm_of_nonneg hs_pos.le] at hdesc
  have hinner_eq : ⟪gradF (K xk), yTilde - K xk⟫_ℝ +
      ((∑ u ∈ insert (uHat k) (A k), wTilde u) - ∑ u ∈ A k, w k u) =
      mj j_star * (1 - e (uHat k) qk) := by
    have hlin : ⟪gradF (K xk), yTilde - K xk⟫_ℝ =
        e xk qk - ∑ u ∈ insert (uHat k) (A k), wTilde u * e u qk := by
      have hy_eq : yTilde = K (∑ u ∈ insert (uHat k) (A k), wTilde u • u) := by
        simp [yTilde, map_sum, map_smul]
      rw [hy_eq]; simpa [qk, map_sum, map_smul] using
        agcg_inner_preadjoint_sub hK_adj (gradF (K xk)) xk
          (∑ u ∈ insert (uHat k) (A k), wTilde u • u)
    have hsum_xk : ∑ u ∈ A k, w k u = e xk qk :=
      agcg_sum_weights_eq_dual hK_adj hF_diff (hseq.2.1 k)
    rw [hlin, hsum_xk]
    have hdiff : (∑ u ∈ insert (uHat k) (A k), wTilde u) -
        ∑ u ∈ insert (uHat k) (A k), wTilde u * e u qk =
        ∑ u ∈ insert (uHat k) (A k), wTilde u * (1 - e u qk) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun u _ ↦ by ring
    have hterms : ∑ u ∈ insert (uHat k) (A k), wTilde u * (1 - e u qk) =
        mj j_star * (1 - e (uHat k) qk) := by
      rw [Finset.sum_insert huHat_not_mem, Finset.sum_eq_zero fun u hu ↦ by
        have hkkt : e u qk = 1 := agcg_kkt_eq_one_of_mem hK_adj hF_diff (hseq.2.1 k) hu
        rw [hkkt]; ring, add_zero, hwTilde_hat]
    linarith
  have hlin_bound : mj j_star * (1 - e (uHat k) qk) ≤ -c₁ * r_k := by
    have hgap := agcg_residual_le_dual_gap hN_nn hN_hom hN_coer hK_adj hF_conv hF_diff hseq x_bar k
    have h1 : r_k / N x_bar ≤ e (uHat k) qk - 1 := (div_le_iff₀' hN_bar_pos).2 hgap
    have h4 := mul_le_mul hmj_ge h1 (div_nonneg hr_nn hN_bar_pos.le) (by linarith)
    have h5 : (lam_min / 2) * (r_k / N x_bar) = c₁ * r_k := by simp only [c₁]; ring
    linarith
  have hquad_bound : ((L : ℝ) / 2) * (s * ‖yTilde - K xk‖) ^ 2 ≤ (C₂ / 2) * s ^ 2 * r_k := by
    have hsq : (s * ‖yTilde - K xk‖) ^ 2 ≤ s ^ 2 * (C_diff ^ 2 * r_k) := by
      rw [mul_pow]; refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg s)
      calc ‖yTilde - K xk‖ ^ 2 ≤ (C_diff * Real.sqrt r_k) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hKwTilde_norm 2
        _ = C_diff ^ 2 * r_k := by rw [mul_pow, Real.sq_sqrt hr_nn]
    have h1 := mul_le_mul_of_nonneg_left hsq
      (div_nonneg L.coe_nonneg (by norm_num : (0 : ℝ) ≤ 2))
    have hL_le : (L : ℝ) * C_diff ^ 2 ≤ C₂ := le_max_right _ _
    have hs2r : 0 ≤ s ^ 2 * r_k := mul_nonneg (sq_nonneg s) hr_nn
    have h2 : ((L : ℝ) / 2) * (s ^ 2 * (C_diff ^ 2 * r_k)) =
        (((L : ℝ) * C_diff ^ 2) / 2) * (s ^ 2 * r_k) := by ring
    have h3 : (C₂ / 2) * s ^ 2 * r_k = (C₂ / 2) * (s ^ 2 * r_k) := by ring
    have h4 : (((L : ℝ) * C_diff ^ 2) / 2) * (s ^ 2 * r_k) ≤ (C₂ / 2) * (s ^ 2 * r_k) :=
      mul_le_mul_of_nonneg_right (by linarith) hs2r
    linarith
  have hhalf_s : (C₂ / 2) * s ^ 2 ≤ (c₁ / 2) * s := by
    have h1 : C₂ * s ≤ c₁ := (le_div_iff₀' hC₂_pos).1 (min_le_right 1 (c₁ / C₂))
    nlinarith
  have hKxk_eq : K xk = ∑ u ∈ A k, w k u • K u := by simp [xk, map_sum, map_smul]
  have hopt' : agcgSubObj F K (A (k + 1)) (w (k + 1)) ≤
      F (K xk + s • (yTilde - K xk)) +
        (∑ u ∈ A k, w k u + s * (∑ u ∈ insert (uHat k) (A k), wTilde u - ∑ u ∈ A k, w k u)) := by
    simpa [agcgSubObj_def, hsum_w', hsum_Kw'] using hopt
  have hlin_s : s * (⟪gradF (K xk), yTilde - K xk⟫_ℝ +
      ((∑ u ∈ insert (uHat k) (A k), wTilde u) - ∑ u ∈ A k, w k u)) ≤ -s * (c₁ * r_k) := by
    rw [hinner_eq]; linarith [mul_le_mul_of_nonneg_left hlin_bound hs_pos.le]
  have hdist : s * (⟪gradF (K xk), yTilde - K xk⟫_ℝ +
      ((∑ u ∈ insert (uHat k) (A k), wTilde u) - ∑ u ∈ A k, w k u)) =
      s * ⟪gradF (K xk), yTilde - K xk⟫_ℝ +
        s * ((∑ u ∈ insert (uHat k) (A k), wTilde u) - ∑ u ∈ A k, w k u) := by ring
  have hr_step : r_next ≤ r_k - s * (c₁ * r_k) + (C₂ / 2) * s ^ 2 * r_k := by
    have hrk_eq : r_k = F (K xk) + (∑ u ∈ A k, w k u) - agcgObj F K N x_bar := by
      simp only [r_k, agcgSubObj_def, ← hKxk_eq]
    change agcgSubObj F K (A (k + 1)) (w (k + 1)) - agcgObj F K N x_bar ≤ _
    linarith
  have hhalf_sr : (C₂ / 2) * s ^ 2 * r_k ≤ (c₁ / 2) * s * r_k :=
    mul_le_mul_of_nonneg_right hhalf_s hr_nn
  have hfin_alg : r_k - s * (c₁ * r_k) + (c₁ / 2) * s * r_k = (1 - (c₁ / 2) * s) * r_k := by
    ring
  change r_next ≤ (1 - (c₁ / 2) * s) * r_k
  linarith

/-- **Eventual linear convergence of AGCG.** Under local strong convexity of `F` around `K x_bar`,
finitely many active extremal maximizers `uBar : Fin m → X`, linear independence of `K ∘ uBar`,
strong complementarity, and local quadratic growth / Lipschitz control on disjoint weak-`*`
neighborhoods `W j`, every non-terminating AGCG trajectory converges geometrically in objective
value and squared forward error (`≤ C * ζ ^ k` for `k ≥ k₀`, `0 < ζ < 1`), satisfies norm
convergence `K (x k) → K x_bar`, and converges weak-`*` to `x_bar`. -/
theorem agcg_linear_convergence (e : X ≃ₗᵢ[ℝ] StrongDual ℝ V)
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
    (hseq : IsAgcgNonTerminatingSeq e N K K_star F gradF A w uHat)
    {x_bar : X} (hmin : IsMinOn (agcgObj F K N) Set.univ x_bar)
    {ρ_F θ_F : ℝ} (hρ : 0 < ρ_F) (hθ_F : 0 < θ_F)
    (hF_sc : ∀ y₁ ∈ Metric.ball (K x_bar) ρ_F, ∀ y₂ ∈ Metric.ball (K x_bar) ρ_F,
      θ_F * ‖y₂ - y₁‖ ^ 2 ≤ ⟪gradF y₂ - gradF y₁, y₂ - y₁⟫_ℝ)
    {m : ℕ} (hm : 0 < m) {uBar : Fin m → X}
    (huBar_ext : ∀ j, uBar j ∈ ({x : X | N x ≤ 1}).extremePoints ℝ)
    (hmax_eq : {u ∈ agcgWeak e ⁻¹' closure (agcgWeak e '' ({x : X | N x ≤ 1}).extremePoints ℝ) |
      ∀ v ∈ agcgWeak e ⁻¹' closure (agcgWeak e '' ({x : X | N x ≤ 1}).extremePoints ℝ),
        e v (-K_star (gradF (K x_bar))) ≤ e u (-K_star (gradF (K x_bar)))} = Set.range uBar)
    (hli : LinearIndependent ℝ (K ∘ uBar))
    (hcomp : ∃ lamBar : Fin m → ℝ, (∀ j, 0 < lamBar j) ∧
      x_bar = ∑ j, lamBar j • uBar j ∧ N x_bar = ∑ j, lamBar j)
    {W : Fin m → Set (WeakDual ℝ V)}
    (hW_open : ∀ j, IsOpen (W j)) (hW_mem : ∀ j, agcgWeak e (uBar j) ∈ W j)
    (hW_disj : Pairwise (Function.onFun Disjoint W))
    {g : X → X → ℝ} {C_K θ_q : ℝ} (hC_K : 0 < C_K) (hθ_q : 0 < θ_q)
    (hg_cond : ∀ j, ∀ u ∈ ({x : X | N x ≤ 1}).extremePoints ℝ, agcgWeak e u ∈ W j →
      0 ≤ g u (uBar j) ∧ ‖K (u - uBar j)‖ ≤ C_K * g u (uBar j) ∧
        θ_q * (g u (uBar j)) ^ 2 ≤ 1 - e u (-K_star (gradF (K x_bar)))) :
    let x : ℕ → X := fun k ↦ ∑ u ∈ A k, w k u • u
    ∃ (C ζ : ℝ) (k₀ : ℕ), 0 < C ∧ 0 < ζ ∧ ζ < 1 ∧
      (∀ k ≥ k₀, agcgObj F K N (x k) - agcgObj F K N x_bar ≤ C * ζ ^ k) ∧
      (∀ k ≥ k₀, (θ_F / 2) * ‖K (x k) - K x_bar‖ ^ 2 ≤ C * ζ ^ k) ∧
      Tendsto (fun k ↦ K (x k)) atTop (𝓝 (K x_bar)) ∧
      Tendsto (fun k ↦ agcgWeak e (x k)) atTop (𝓝 (agcgWeak e x_bar)) := by
  classical
  intro x
  obtain ⟨lamBar, hlam_pos, hx_bar_eq, hN_bar_eq⟩ := hcomp
  obtain ⟨c, hc, hcoer⟩ := hN_coer; obtain ⟨F_min, hF_min⟩ := hF_bdd
  set y_bar : Y := K x_bar; set q_bar : V := -K_star (gradF y_bar)
  obtain ⟨hcert_le, hcert_eq⟩ := agcg_minimizer_dual_cert hN_conv hN_hom hK_adj hF_diff hmin
  have hcert_B : ∀ u ∈ ({z : X | N z ≤ 1}), e u q_bar ≤ 1 := fun u hu ↦ (hcert_le u).trans hu
  have huBar_one : ∀ j, e (uBar j) q_bar = 1 := fun j ↦ by
    have hsum0 : ∑ i : Fin m, lamBar i * (1 - e (uBar i) q_bar) = 0 := by
      have h1 : e x_bar q_bar = ∑ i : Fin m, lamBar i * e (uBar i) q_bar := by
        simp [hx_bar_eq, map_sum, map_smul]
      have h2 : ∑ i, lamBar i * (1 - e (uBar i) q_bar) =
          (∑ i, lamBar i) - ∑ i, lamBar i * e (uBar i) q_bar := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      linarith
    rcases mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      mul_nonneg (hlam_pos i).le
        (sub_nonneg.2 (hcert_B (uBar i) (extremePoints_subset (huBar_ext i))))).1
      hsum0 j (Finset.mem_univ j)) with h0 | h1
    · linarith [hlam_pos j]
    · linarith
  obtain ⟨δ₀, hδ₀, hgap_out⟩ := agcg_spectral_gap_outside ⟨c, hc, hcoer⟩ hcert_le hmax_eq
    hW_open hW_mem
  obtain ⟨c_ind, hc_ind, hli_lower⟩ := agcg_linear_indep_lower hm (K ∘ uBar) hli
  obtain ⟨C_sub, R_sub, _, _, hbdd_sub, hrate_sub⟩ := agcg_sublinear_subObj_rate
    hN_conv hN_nn hN_hom ⟨c, hc, hcoer⟩ hK_cont hK_adj hF_conv hF_diff ⟨F_min, hF_min⟩
    hgrad_lip hseq hmin
  set M_W : ℝ := max 0 (agcgSubObj F K (A 0) (w 0) - F_min)
  have hW_le : ∀ k, ∑ u ∈ A k, w k u ≤ M_W := fun k ↦ by
    have h1 : agcgSubObj F K (A k) (w k) ≤ agcgSubObj F K (A 0) (w 0) :=
      agcg_subObj_antitone hseq (Nat.zero_le k)
    have h2 : F_min ≤ F (∑ u ∈ A k, w k u • K u) := hF_min ⟨_, rfl⟩
    rw [agcgSubObj_def] at h1; exact le_trans (by linarith) (le_max_right _ _)
  set R : ℝ := max (max R_sub (M_W / c)) (N x_bar / c)
  obtain ⟨hS_comp, hS_conv⟩ := agcg_compact_convex_image hK_cont R
  set S : Set Y := (fun φ : WeakDual ℝ V ↦ K (e.symm (WeakDual.toStrongDual φ))) ''
    (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ V) R)
  obtain ⟨L, hL⟩ := hgrad_lip S hS_comp
  obtain ⟨hB_comp, _⟩ := agcg_compact_convex_image hK_cont (1 / c)
  obtain ⟨M_K0, hM_K0⟩ := hB_comp.isBounded.subset_closedBall (0 : Y)
  set M_K : ℝ := max 0 M_K0
  have hK_bdd : ∀ u ∈ ({z : X | N z ≤ 1}), ‖K u‖ ≤ M_K := fun u hu ↦ by
    have h1 : ‖K u‖ ≤ M_K0 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hM_K0
        ⟨agcgWeak e u, agcgWeak_mem_closedBall ((le_div_iff₀' hc).2 ((hcoer u).trans hu)), by simp⟩
    exact h1.trans (le_max_right _ _)
  have hS_mem : ∀ k, ∀ wTilde : X → ℝ, (∀ u ∈ insert (uHat k) (A k), 0 ≤ wTilde u) →
      (∑ u ∈ insert (uHat k) (A k), wTilde u ≤ M_W) →
      (∑ u ∈ insert (uHat k) (A k), wTilde u • K u) ∈ S := fun k wTilde hwTilde hsum ↦ by
    set xTilde : X := ∑ u ∈ insert (uHat k) (A k), wTilde u • u
    have hnx : ‖xTilde‖ ≤ R := by
      have h1 : ‖xTilde‖ ≤ (∑ u ∈ insert (uHat k) (A k), wTilde u) * (1 / c) := by
        rw [Finset.sum_mul]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u hu ↦ ?_)
        rw [norm_smul, Real.norm_of_nonneg (hwTilde u hu)]
        have huB : N u ≤ 1 := by
          rcases Finset.mem_insert.1 hu with rfl | huA
          · exact extremePoints_subset (hseq.2.2.1 k)
          · exact extremePoints_subset (hseq.1 k huA)
        exact mul_le_mul_of_nonneg_left ((le_div_iff₀' hc).2 ((hcoer u).trans huB)) (hwTilde u hu)
      have h2 : (∑ u ∈ insert (uHat k) (A k), wTilde u) * (1 / c) ≤ M_W / c := by
        rw [mul_one_div]; exact div_le_div_of_nonneg_right hsum hc.le
      exact h1.trans (h2.trans ((le_max_right _ _).trans (le_max_left _ _)))
    exact ⟨agcgWeak e xTilde, agcgWeak_mem_closedBall hnx, by simp [xTilde, map_sum, map_smul]⟩
  have hKxk_S : ∀ k, K (x k) ∈ S := fun k ↦
    ⟨agcgWeak e (x k), agcgWeak_mem_closedBall
      ((hbdd_sub k).trans ((le_max_left _ _).trans (le_max_left _ _))), by simp⟩
  have hKybar_S : K x_bar ∈ S :=
    ⟨agcgWeak e x_bar, agcgWeak_mem_closedBall
      (((le_div_iff₀' hc).2 (hcoer x_bar)).trans (le_max_right _ _)), by simp⟩
  set r : ℕ → ℝ := fun k ↦ agcgSubObj F K (A k) (w k) - agcgObj F K N x_bar
  have hr_nn : ∀ k, 0 ≤ r k := fun k ↦ by
    have h1 := agcgObj_le_agcgSubObj (F := F) (K := K) hN_conv hN_hom
      ((hseq.1 k).trans extremePoints_subset) (fun u hu ↦ ((hseq.2.1 k).1 u hu).le)
    linarith [isMinOn_iff.1 hmin (x k) (mem_univ _)]
  have hr_tend : Tendsto r atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds |>.congr fun k ↦ add_comm _ _))
      hr_nn hrate_sub
  have htend_weak : Tendsto (fun k ↦ agcgWeak e (x k)) atTop (𝓝 (agcgWeak e x_bar)) := by
    have huniq := agcg_unique_minimizer hN_conv hN_nn hN_hom ⟨c, hc, hcoer⟩ hN_lsc
      hK_adj hF_conv hF_diff hmin hρ hθ_F hF_sc hm hmax_eq hli hlam_pos hx_bar_eq
    refine agcg_tendsto_of_unique_minimizer hN_lsc hK_cont hF_diff hbdd_sub hmin huniq ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hr_tend.const_add (agcgObj F K N x_bar))
      (fun k ↦ isMinOn_iff.1 hmin (x k) (mem_univ _)) fun k ↦ ?_
    linarith [agcgObj_le_agcgSubObj (F := F) (K := K) hN_conv hN_hom
      ((hseq.1 k).trans extremePoints_subset) (fun u hu ↦ ((hseq.2.1 k).1 u hu).le)]
  have htend_K : Tendsto (fun k ↦ K (x k)) atTop (𝓝 (K x_bar)) := by
    simpa [Function.comp_def] using (hK_cont.tendsto (agcgWeak e x_bar)).comp htend_weak
  have hbreg_id : ∀ k, r k = (F (K (x k)) - F y_bar - ⟪gradF y_bar, K (x k) - y_bar⟫_ℝ) +
      ∑ u ∈ A k, w k u * (1 - e u q_bar) := fun k ↦ by
    have hKxk : K (x k) = ∑ u ∈ A k, w k u • K u := by simp [x, map_sum, map_smul]
    have hinner : ⟪gradF y_bar, K (x k) - y_bar⟫_ℝ =
        N x_bar - ∑ u ∈ A k, w k u * e u q_bar := by
      have h1 := agcg_inner_preadjoint_sub hK_adj (gradF y_bar) x_bar (x k)
      rw [hcert_eq] at h1
      have h2 : e (x k) q_bar = ∑ u ∈ A k, w k u * e u q_bar := by simp [x, map_sum, map_smul]
      linarith
    have hsub : ∑ u ∈ A k, w k u * (1 - e u q_bar) =
        (∑ u ∈ A k, w k u) - ∑ u ∈ A k, w k u * e u q_bar := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun u _ ↦ by ring
    simp only [r, agcgSubObj_def, ← hKxk, agcgObj_def]; linarith
  have hne_fin : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  set lam_min : ℝ := Finset.univ.inf' hne_fin lamBar
  have hlam_min_pos : 0 < lam_min := by
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' hne_fin lamBar
    rw [show lam_min = lamBar j from hj]; exact hlam_pos j
  set A_m : ℝ := (Real.sqrt (2 / θ_F) + C_K * Real.sqrt (M_W / θ_q) + M_K / δ₀) / c_ind
  set A_q : ℝ := (‖K_star‖ * (L : ℝ) / c) * Real.sqrt (2 / θ_F)
  have hsqrt_tend : Tendsto (fun k ↦ Real.sqrt (r k)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hr_tend
  have hAm_tend : Tendsto (fun k ↦ A_m * Real.sqrt (r k)) atTop (𝓝 0) := by
    simpa using hsqrt_tend.const_mul A_m
  have hAq_tend : Tendsto (fun k ↦ A_q * Real.sqrt (r k)) atTop (𝓝 0) := by
    simpa using hsqrt_tend.const_mul A_q
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1
    ((hr_tend.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < (θ_F / 2) * (ρ_F / 2) ^ 2))).and
      ((hr_tend.eventually (Iic_mem_nhds zero_lt_one)).and
        ((hAm_tend.eventually (Iic_mem_nhds (half_pos hlam_min_pos))).and
          (hAq_tend.eventually (Iio_mem_nhds hδ₀)))))
  set c₁ : ℝ := lam_min / (2 * N x_bar)
  set C_diff : ℝ := M_W * C_K ^ 2 * (L : ℝ) / θ_q * Real.sqrt (2 / θ_F) +
    C_K * Real.sqrt (M_W / θ_q) + M_K / δ₀
  set C₂ : ℝ := max 1 ((L : ℝ) * C_diff ^ 2)
  set ζ : ℝ := 1 - (c₁ / 2) * min 1 (c₁ / C₂)
  have hN_bar_pos : 0 < N x_bar := by
    rw [hN_bar_eq]; exact Finset.sum_pos (fun j _ ↦ hlam_pos j) hne_fin
  have hc₁_pos : 0 < c₁ := div_pos hlam_min_pos (by positivity)
  have hc₁_le : c₁ ≤ 1 / 2 := by
    have hlam_le : lam_min ≤ N x_bar := by
      rw [hN_bar_eq]
      exact (Finset.inf'_le lamBar (Finset.mem_univ (⟨0, hm⟩ : Fin m))).trans
        (Finset.single_le_sum (fun j _ ↦ (hlam_pos j).le) (Finset.mem_univ (⟨0, hm⟩ : Fin m)))
    rw [div_le_div_iff₀ (by positivity) zero_lt_two]; linarith
  have hs_pos : 0 < min 1 (c₁ / C₂) :=
    lt_min zero_lt_one (div_pos hc₁_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
  have hζ_lt : ζ < 1 := by simp only [ζ]; nlinarith
  have hζ_pos : 0 < ζ := by simp only [ζ]; nlinarith [min_le_left 1 (c₁ / C₂)]
  have hdecomp_k : ∀ k ≥ k₀, (θ_F / 2) * ‖K (x k) - y_bar‖ ^ 2 +
      ∑ u ∈ A k, w k u * (1 - e u q_bar) ≤ r k := fun k hk ↦ by
    obtain ⟨h1, _, _, _⟩ := hk₀ k hk
    have hsum_nn : 0 ≤ ∑ u ∈ A k, w k u * (1 - e u q_bar) := Finset.sum_nonneg fun u hu ↦
      mul_nonneg ((hseq.2.1 k).1 u hu).le
        (sub_nonneg.2 (hcert_B u (extremePoints_subset (hseq.1 k hu))))
    have hsc := agcg_bregman_strong_lower_of_small (y := K (x k)) hρ hF_conv hF_diff hF_sc
      (by linarith [hbreg_id k, hsum_nn])
    linarith [hbreg_id k]
  have hstep_all : ∀ k ≥ k₀, r (k + 1) ≤ ζ * r k := fun k hk ↦ by
    obtain ⟨_, h2, h3, h4⟩ := hk₀ k hk
    have hdecomp := hdecomp_k k hk
    obtain ⟨hr_nn_k, hKdiff, hdj_sum, hA0_bound, hmj_est⟩ := agcg_cluster_estimates hseq hx_bar_eq
      hW_disj hC_K hθ_q hθ_F hδ₀ (le_max_left _ _) (le_max_left _ _) hc_ind hg_cond hgap_out
      hK_bdd hli_lower (hW_le k) hdecomp hcert_B h2
    have huHat_W : ∃ j_star : Fin m, agcgWeak e (uHat k) ∈ W j_star := by
      by_contra hnone; push Not at hnone
      have hge := hgap_out (uHat k) (hseq.2.2.1 k) hnone
      have hq_norm : ‖(-K_star (gradF (K (x k)))) - q_bar‖ ≤
          ‖K_star‖ * (L : ℝ) * ‖K (x k) - y_bar‖ := by
        rw [show (-K_star (gradF (K (x k)))) - q_bar = K_star (gradF y_bar - gradF (K (x k))) by
          simp [q_bar, map_sub, neg_add_eq_sub]]
        have hlip := hL.norm_sub_le hKybar_S (hKxk_S k); rw [norm_sub_rev y_bar (K (x k))] at hlip
        rw [mul_assoc]
        exact (K_star.le_opNorm _).trans (mul_le_mul_of_nonneg_left hlip (norm_nonneg K_star))
      have hdiff_e : e (uHat k) (-K_star (gradF (K (x k)))) - e (uHat k) q_bar ≤
          A_q * Real.sqrt (r k) := by
        rw [← map_sub]; refine (le_abs_self _).trans ?_
        have hu_n := (le_div_iff₀' hc).2 ((hcoer _).trans (extremePoints_subset (hseq.2.2.1 k)))
        have hq_r : ‖-K_star (gradF (K (x k))) - q_bar‖ ≤
            ‖K_star‖ * (L : ℝ) * (Real.sqrt (2 / θ_F) * Real.sqrt (r k)) :=
          hq_norm.trans (mul_le_mul_of_nonneg_left hKdiff (by positivity))
        calc |e (uHat k) (-K_star (gradF (K (x k))) - q_bar)|
            ≤ ‖uHat k‖ * ‖-K_star (gradF (K (x k))) - q_bar‖ := by
              rw [← e.norm_map]; exact (e (uHat k)).le_opNorm _
          _ ≤ (1 / c) * (‖K_star‖ * (L : ℝ) * (Real.sqrt (2 / θ_F) * Real.sqrt (r k))) :=
              mul_le_mul hu_n hq_r (norm_nonneg _) (by positivity)
          _ = A_q * Real.sqrt (r k) := by simp only [A_q]; ring
      linarith [hseq.2.2.2.1 k]
    obtain ⟨j_star, hj_star⟩ := huHat_W
    have hdj_j := (Finset.single_le_sum (fun j _ ↦ norm_nonneg _) (Finset.mem_univ j_star)).trans
      hdj_sum
    have hmj_ge : lam_min / 2 ≤
        ∑ u ∈ (A k).filter (fun u ↦ agcgWeak e u ∈ W j_star), w k u := by
      have habs :
          |(∑ u ∈ (A k).filter (fun u ↦ agcgWeak e u ∈ W j_star), w k u) - lamBar j_star| ≤
          lam_min / 2 := (hmj_est j_star).trans h3
      have hlam_j : lam_min ≤ lamBar j_star := Finset.inf'_le lamBar (Finset.mem_univ j_star)
      linarith [(abs_le.1 habs).1]
    exact agcg_lump_step_contraction hN_nn hN_hom ⟨c, hc, hcoer⟩ hK_adj hF_conv hF_diff hseq
      hS_conv hL hlam_pos hN_bar_eq hW_disj hC_K hθ_q hθ_F (le_max_left _ _) hg_cond huBar_ext
      huBar_one hj_star (hW_le k) (hS_mem k) (hKxk_S k) hKybar_S hr_nn_k hKdiff hdj_j hA0_bound
      hmj_ge
  have hr_geom : ∀ n : ℕ, r (k₀ + n) ≤ r k₀ * ζ ^ n := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      calc r (k₀ + (n + 1)) = r ((k₀ + n) + 1) := by rw [Nat.add_assoc]
        _ ≤ ζ * r (k₀ + n) := hstep_all (k₀ + n) (Nat.le_add_right k₀ n)
        _ ≤ ζ * (r k₀ * ζ ^ n) := mul_le_mul_of_nonneg_left ih hζ_pos.le
        _ = r k₀ * ζ ^ (n + 1) := by rw [pow_succ]; ring
  set C : ℝ := max 1 (r k₀ / ζ ^ k₀)
  have hr_le_C : ∀ k ≥ k₀, r k ≤ C * ζ ^ k := fun k hk ↦ by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
    have h2 : r k₀ ≤ C * ζ ^ k₀ := (div_le_iff₀ (pow_pos hζ_pos k₀)).1 (le_max_right _ _)
    calc r (k₀ + n) ≤ r k₀ * ζ ^ n := hr_geom n
      _ ≤ (C * ζ ^ k₀) * ζ ^ n := mul_le_mul_of_nonneg_right h2 (pow_nonneg hζ_pos.le n)
      _ = C * ζ ^ (k₀ + n) := by rw [pow_add]; ring
  refine ⟨C, ζ, k₀, lt_of_lt_of_le zero_lt_one (le_max_left _ _), hζ_pos, hζ_lt,
    fun k hk ↦ ?_, fun k hk ↦ ?_, htend_K, htend_weak⟩
  · have hJ_le := agcgObj_le_agcgSubObj (F := F) (K := K) hN_conv hN_hom
      ((hseq.1 k).trans extremePoints_subset) (fun u hu ↦ ((hseq.2.1 k).1 u hu).le)
    linarith [hr_le_C k hk]
  · have hsum_nn : 0 ≤ ∑ u ∈ A k, w k u * (1 - e u q_bar) := Finset.sum_nonneg fun u hu ↦
      mul_nonneg ((hseq.2.1 k).1 u hu).le
        (sub_nonneg.2 (hcert_B u (extremePoints_subset (hseq.1 k hu))))
    linarith [hdecomp_k k hk, hr_le_C k hk]

end Linear

/-! ### Concrete planar `ℓ¹` structural witness on `EuclideanSpace ℝ (Fin 2)` -/

section Witness

/-- **Concrete nontrivial AGCG witness on `ℝ²`.** On `E = EuclideanSpace ℝ (Fin 2)` with the `ℓ¹`
norm `N x = |x 0| + |x 1|`, `K = id`, `F y = (1 / 2) * ‖y - (2, 3)‖ ^ 2`, and minimizer
`x_bar = (1, 2)`, all hypotheses of `agcg_exists_minimizer` and all structural conditions of
`agcg_linear_convergence` are jointly inhabited. -/
theorem agcg_euclideanFin2_l1_witness :
    let E := EuclideanSpace ℝ (Fin 2)
    let e : E ≃ₗᵢ[ℝ] StrongDual ℝ E := InnerProductSpace.toDual ℝ E
    let N : E → ℝ := fun x ↦ |x 0| + |x 1|
    let K : E →ₗ[ℝ] E := LinearMap.id
    let K_star : E →L[ℝ] E := ContinuousLinearMap.id ℝ E
    let y₀ : E := WithLp.toLp 2 ![2, 3]
    let F : E → ℝ := fun y ↦ (1 / 2 : ℝ) * ‖y - y₀‖ ^ 2
    let gradF : E → E := fun y ↦ y - y₀
    let x_bar : E := WithLp.toLp 2 ![1, 2]
    let B : Set E := {x : E | N x ≤ 1}
    let uBar : Fin 2 → E := ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]
    let lamBar : Fin 2 → ℝ := ![1, 2]
    let W : Fin 2 → Set (WeakDual ℝ E) :=
      ![{φ | (1 / 2 : ℝ) < φ (uBar 0) ∧ φ (uBar 1) < (1 / 2 : ℝ)},
        {φ | φ (uBar 0) < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < φ (uBar 1)}]
    ConvexOn ℝ Set.univ N ∧ (∀ x, 0 ≤ N x) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ x, N (t • x) = t * N x) ∧ (∃ c > 0, ∀ x, c * ‖x‖ ≤ N x) ∧
    LowerSemicontinuous (fun φ : WeakDual ℝ E ↦ N (e.symm (WeakDual.toStrongDual φ))) ∧
    Continuous (fun φ : WeakDual ℝ E ↦ K (e.symm (WeakDual.toStrongDual φ))) ∧
    (∀ x y, ⟪K x, y⟫_ℝ = e x (K_star y)) ∧ ConvexOn ℝ Set.univ F ∧
    (∀ y, HasFDerivAt F ((InnerProductSpace.toDual ℝ E) (gradF y)) y) ∧
    BddBelow (Set.range F) ∧
    (∀ S : Set E, IsCompact S → ∃ L : ℝ≥0, LipschitzOnWith L gradF S) ∧
    IsMinOn (agcgObj F K N) Set.univ x_bar ∧
    (∀ y₁ ∈ Metric.ball (K x_bar) 1, ∀ y₂ ∈ Metric.ball (K x_bar) 1,
      (1 : ℝ) * ‖y₂ - y₁‖ ^ 2 ≤ ⟪gradF y₂ - gradF y₁, y₂ - y₁⟫_ℝ) ∧
    (∀ j, uBar j ∈ B.extremePoints ℝ) ∧
    ({u ∈ agcgWeak e ⁻¹' closure (agcgWeak e '' B.extremePoints ℝ) |
      ∀ v ∈ agcgWeak e ⁻¹' closure (agcgWeak e '' B.extremePoints ℝ),
        e v (-K_star (gradF (K x_bar))) ≤ e u (-K_star (gradF (K x_bar)))} = Set.range uBar) ∧
    LinearIndependent ℝ (K ∘ uBar) ∧
    ((∀ j, 0 < lamBar j) ∧ x_bar = ∑ j, lamBar j • uBar j ∧ N x_bar = ∑ j, lamBar j) ∧
    (∀ j, IsOpen (W j)) ∧ (∀ j, agcgWeak e (uBar j) ∈ W j) ∧
    Pairwise (Function.onFun Disjoint W) ∧
    (∀ j, ∀ u ∈ B.extremePoints ℝ, agcgWeak e u ∈ W j →
      0 ≤ ‖u - uBar j‖ ∧ ‖K (u - uBar j)‖ ≤ 1 * ‖u - uBar j‖ ∧
        (1 : ℝ) * ‖u - uBar j‖ ^ 2 ≤ 1 - e u (-K_star (gradF (K x_bar)))) := by
  intro E e N K K_star y₀ F gradF x_bar B uBar lamBar W
  have hadd : ∀ (x y : E) i, (x + y).ofLp i = x.ofLp i + y.ofLp i := fun _ _ _ ↦ rfl
  have hsub : ∀ (x y : E) i, (x - y).ofLp i = x.ofLp i - y.ofLp i := fun _ _ _ ↦ rfl
  have hneg : ∀ (x : E) i, (-x).ofLp i = -x.ofLp i := fun _ _ ↦ rfl
  have hsmul : ∀ (c : ℝ) (x : E) i, (c • x).ofLp i = c * x.ofLp i := fun _ _ _ ↦ rfl
  have hzero : ∀ i, (0 : E).ofLp i = 0 := fun _ ↦ rfl
  have hu0 : (uBar 0).ofLp 0 = 1 ∧ (uBar 0).ofLp 1 = 0 := ⟨rfl, rfl⟩
  have hu1 : (uBar 1).ofLp 0 = 0 ∧ (uBar 1).ofLp 1 = 1 := ⟨rfl, rfl⟩
  have hxbar_c : x_bar.ofLp 0 = 1 ∧ x_bar.ofLp 1 = 2 := ⟨rfl, rfl⟩
  have hy0_c : y₀.ofLp 0 = 2 ∧ y₀.ofLp 1 = 3 := ⟨rfl, rfl⟩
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
  have hK_cont : Continuous (fun φ : WeakDual ℝ E ↦ K (e.symm (WeakDual.toStrongDual φ))) := by
    have heq : (fun φ : WeakDual ℝ E ↦ K (e.symm (WeakDual.toStrongDual φ))) =
        fun φ ↦ φ (uBar 0) • uBar 0 + φ (uBar 1) • uBar 1 := funext fun φ ↦ by
      refine PiLp.ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
      · simp [K, hadd, hsmul, (hcoord φ).1, hu0.1, hu1.1]
      · simp [K, hadd, hsmul, (hcoord φ).2, hu0.2, hu1.2]
    rw [heq]; exact ((WeakBilin.eval_continuous _ (uBar 0)).smul continuous_const).add
      ((WeakBilin.eval_continuous _ (uBar 1)).smul continuous_const)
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
  have hB_ext : B.extremePoints ℝ = {uBar 0, -uBar 0, uBar 1, -uBar 1} :=
    agcg_l1_extremePoints_fin2
  have hcl_eq : agcgWeak e ⁻¹' closure (agcgWeak e '' B.extremePoints ℝ) =
      {uBar 0, -uBar 0, uBar 1, -uBar 1} := by
    rw [hB_ext,
      (((Set.finite_singleton _).insert _ |>.insert _ |>.insert _).image _).isClosed.closure_eq,
      Set.preimage_image_eq _ (agcgWeak_injective e)]
  have hqbar : ∀ u : E, e u (-K_star (gradF (K x_bar))) = u.ofLp 0 + u.ofLp 1 := fun u ↦ by
    change ⟪u, -(x_bar - y₀)⟫_ℝ = u.ofLp 0 + u.ofLp 1; rw [hinner2]
    simp only [hneg, hsub, hxbar_c.1, hxbar_c.2, hy0_c.1, hy0_c.2]; ring
  have hmin : IsMinOn (agcgObj F K N) Set.univ x_bar := isMinOn_iff.2 fun z _ ↦ by
    simp only [agcgObj_def, F, K, N, LinearMap.id_apply]
    have hz : ‖z - y₀‖ ^ 2 = (z.ofLp 0 - 2) ^ 2 + (z.ofLp 1 - 3) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [hsub, hy0_c.1, hy0_c.2, Real.norm_eq_abs, sq_abs]
    have hx : ‖x_bar - y₀‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [hsub, hxbar_c.1, hxbar_c.2, hy0_c.1, hy0_c.2, Real.norm_eq_abs, sq_abs]
      norm_num
    rw [hz, hx, hxbar_c.1, hxbar_c.2]
    nlinarith [le_abs_self (z.ofLp 0), le_abs_self (z.ofLp 1),
      sq_nonneg (z.ofLp 0 - 1), sq_nonneg (z.ofLp 1 - 2)]
  refine ⟨hN_conv, hN_nn, hN_hom, hN_coer, hN_lsc, hK_cont, fun _ _ ↦ rfl, hF_conv, hF_diff,
    ⟨0, by rintro _ ⟨y, rfl⟩; positivity⟩,
    fun _ _ ↦ ⟨1, fun x _ y _ ↦ by simp [gradF, eDist_eq_eNorm_sub, sub_sub_sub_cancel_right]⟩,
    hmin, fun y₁ _ y₂ _ ↦ by simp [gradF, sub_sub_sub_cancel_right],
    fun j ↦ by rw [hB_ext]; fin_cases j <;> simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcl_eq]; ext u; simp only [Set.mem_ofPred_eq, Set.mem_range, Fin.exists_fin_two, hqbar]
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
  · rw [Fintype.linearIndependent_iff]; intro α hα
    rw [Fin.sum_univ_two] at hα
    have h0 := congrArg (fun z : E ↦ z.ofLp 0) hα
    have h1 := congrArg (fun z : E ↦ z.ofLp 1) hα
    simp only [Function.comp_apply, K, LinearMap.id_apply, hadd, hsmul, hzero,
      hu0.1, hu0.2, hu1.1, hu1.2] at h0 h1
    exact Fin.forall_fin_two.2 ⟨by linarith, by linarith⟩
  · refine ⟨Fin.forall_fin_two.2 ⟨by norm_num [lamBar], by norm_num [lamBar]⟩, ?_, ?_⟩
    · rw [Fin.sum_univ_two]
      refine PiLp.ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
      · simp [lamBar, hadd, hsmul, hxbar_c.1, hu0.1, hu1.1]
      · simp [lamBar, hadd, hsmul, hxbar_c.2, hu0.2, hu1.2]
    · rw [Fin.sum_univ_two]; simp only [N, hxbar_c.1, hxbar_c.2, lamBar]; norm_num
  · intro j; fin_cases j
    · exact (isOpen_lt continuous_const (WeakBilin.eval_continuous _ (uBar 0))).inter
        (isOpen_lt (WeakBilin.eval_continuous _ (uBar 1)) continuous_const)
    · exact (isOpen_lt (WeakBilin.eval_continuous _ (uBar 0)) continuous_const).inter
        (isOpen_lt continuous_const (WeakBilin.eval_continuous _ (uBar 1)))
  · intro j; fin_cases j
    · refine ⟨?_, ?_⟩
      · change (1 / 2 : ℝ) < ⟪uBar 0, uBar 0⟫_ℝ; rw [hinner2, hu0.1, hu0.2]; norm_num
      · change ⟪uBar 0, uBar 1⟫_ℝ < (1 / 2 : ℝ); rw [hinner2, hu0.1, hu0.2, hu1.1, hu1.2]; norm_num
    · refine ⟨?_, ?_⟩
      · change ⟪uBar 1, uBar 0⟫_ℝ < (1 / 2 : ℝ); rw [hinner2, hu0.1, hu0.2, hu1.1, hu1.2]; norm_num
      · change (1 / 2 : ℝ) < ⟪uBar 1, uBar 1⟫_ℝ; rw [hinner2, hu1.1, hu1.2]; norm_num
  · intro i j hij; rw [Function.onFun, Set.disjoint_left]; intro φ hi hj
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | linarith [hi.1, hj.1]
  · intro j u hu huW; rw [hB_ext] at hu
    have hu_eq : u = uBar j := by
      fin_cases j
      · rcases hu with rfl | rfl | rfl | rfl
        · rfl
        · exfalso; have h := huW.1; change (1 / 2 : ℝ) < ⟪-uBar 0, uBar 0⟫_ℝ at h
          rw [inner_neg_left, hinner2, hu0.1, hu0.2] at h; norm_num at h
        · exfalso; have h := huW.1; change (1 / 2 : ℝ) < ⟪uBar 1, uBar 0⟫_ℝ at h
          rw [hinner2, hu0.1, hu0.2, hu1.1, hu1.2] at h; norm_num at h
        · exfalso; have h := huW.1; change (1 / 2 : ℝ) < ⟪-uBar 1, uBar 0⟫_ℝ at h
          rw [inner_neg_left, hinner2, hu0.1, hu0.2, hu1.1, hu1.2] at h; norm_num at h
      · rcases hu with rfl | rfl | rfl | rfl
        · exfalso; have h := huW.2; change (1 / 2 : ℝ) < ⟪uBar 0, uBar 1⟫_ℝ at h
          rw [hinner2, hu0.1, hu0.2, hu1.1, hu1.2] at h; norm_num at h
        · exfalso; have h := huW.2; change (1 / 2 : ℝ) < ⟪-uBar 0, uBar 1⟫_ℝ at h
          rw [inner_neg_left, hinner2, hu0.1, hu0.2, hu1.1, hu1.2] at h; norm_num at h
        · rfl
        · exfalso; have h := huW.2; change (1 / 2 : ℝ) < ⟪-uBar 1, uBar 1⟫_ℝ at h
          rw [inner_neg_left, hinner2, hu1.1, hu1.2] at h; norm_num at h
    subst hu_eq
    refine ⟨norm_nonneg _, by simp [K], ?_⟩
    rw [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, hqbar]
    fin_cases j
    · simp [hu0.1, hu0.2]
    · simp [hu1.1, hu1.2]

end Witness

end Optimization

end

end
