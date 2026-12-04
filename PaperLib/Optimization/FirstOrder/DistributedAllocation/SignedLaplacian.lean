/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PlanarHamiltonian.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Signed-Power Amplification and Nonlinear Graph Laplacians

Optimization and consensus foundations built on the canonical signed-power operator
`ODE.signedPow (α u : ℝ) : ℝ` (`u * |u| ^ (α - 1)`). We establish sublinear near-field and
superlinear far-field amplification inequalities, define the single-exponent signed-power graph
Laplacian flux over finite weighted networks, derive flux conservation and the symmetrized energy
pairing for symmetric weights, and characterize global consensus over time-varying undirected
graphs whose union support graph is connected.

## Main definitions

- `PaperLib.Optimization.signedLaplacianFlux`: single-exponent signed-power graph Laplacian flux
  `∑ j : V, W i j * ODE.signedPow α (φ i - φ j)` at vertex `i`.

## Main results

- `PaperLib.Optimization.abs_lt_abs_signedPow_of_lt_one`,
  `PaperLib.Optimization.lt_signedPow_of_pos_of_lt_one`,
  `PaperLib.Optimization.signedPow_lt_of_neg_of_neg_one_lt`,
  `PaperLib.Optimization.lt_signedPow_of_one_lt`,
  `PaperLib.Optimization.signedPow_lt_of_lt_neg_one`,
  `PaperLib.Optimization.abs_lt_abs_signedPow_of_one_lt`:
  sublinear (`0 < α < 1`) and superlinear (`1 < β`) amplification bounds for `ODE.signedPow`.
- `PaperLib.Optimization.signedLaplacianFlux_def`,
  `PaperLib.Optimization.signedLaplacianFlux_one`,
  `PaperLib.Optimization.sum_symm_mul_odd_eq_zero`,
  `PaperLib.Optimization.sum_signedLaplacianFlux_eq_zero`,
  `PaperLib.Optimization.sum_mul_sum_symm_mul_signedPow_eq_half_sum`,
  `PaperLib.Optimization.sum_mul_signedLaplacianFlux_eq`:
  linear reduction at `α = 1`, skew-symmetric conservation law, and symmetrized energy pairing.
- `PaperLib.Optimization.exists_walk_step_max_descent`,
  `PaperLib.Optimization.isConst_of_supportGraph_connected_of_signedLaplacianFlux_eq_zero`:
  extremal-walk strict descent and global consensus under connected union support graphs.

## References

- L. Xiao and S. Boyd, *Optimal Scaling of a Gradient Method for Distributed Resource Allocation*,
  Journal of Optimization Theory and Applications (2006), `doi:10.1007/s10957-006-9080-1`.
- F. R. K. Chung, *Spectral Graph Theory*, Regional Conference Series in Mathematics, AMS (1996),
  `doi:10.1090/cbms/092`.
- C. Godsil and G. Royle, *Algebraic Graph Theory*, Springer (2001),
  `doi:10.1007/978-1-4613-0163-9`.
- A. Nedić, A. Olshevsky, and W. Shi, *Achieving Geometric Convergence for Distributed Optimization
  Over Time-Varying Graphs*, SIAM Journal on Optimization (2017), `doi:10.1137/16m1084316`.
-/

public section

open Finset ODE
open scoped BigOperators

namespace PaperLib.Optimization

/-! ### Amplification Inequalities for `ODE.signedPow` -/

section SignedPowAmplification

/-- Modulus amplification `|u| < |ODE.signedPow α u|` for `0 < α < 1` and `0 < |u| < 1`. -/
theorem abs_lt_abs_signedPow_of_lt_one {α u : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hu0 : u ≠ 0) (hu1 : |u| < 1) : |u| < |signedPow α u| := by
  rw [ODE.abs_signedPow hα0.ne']
  exact Real.self_lt_rpow_of_lt_one (abs_pos.mpr hu0) hu1 hα1

/-- Sublinear amplification `u < ODE.signedPow α u` for `0 < α < 1` and `0 < u < 1`. -/
theorem lt_signedPow_of_pos_of_lt_one {α u : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hu0 : 0 < u) (hu1 : u < 1) : u < signedPow α u := by
  have habs := abs_lt_abs_signedPow_of_lt_one hα0 hα1 hu0.ne' (by rwa [abs_of_pos hu0])
  rwa [abs_of_pos hu0, abs_of_pos ((ODE.signedPow_pos_iff α u).mpr hu0)] at habs

/-- Sublinear amplification `ODE.signedPow α u < u` for `0 < α < 1` and `-1 < u < 0`. -/
theorem signedPow_lt_of_neg_of_neg_one_lt {α u : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hu1 : -1 < u) (hu0 : u < 0) : signedPow α u < u := by
  have hpos := lt_signedPow_of_pos_of_lt_one hα0 hα1 (neg_pos.mpr hu0) (by linarith)
  rw [ODE.signedPow_neg] at hpos
  linarith

/-- Superlinear amplification `u < ODE.signedPow β u` for `1 < β` and `1 < u`. -/
theorem lt_signedPow_of_one_lt {β u : ℝ} (hβ : 1 < β) (hu : 1 < u) :
    u < signedPow β u := by
  rw [ODE.signedPow_of_pos (zero_lt_one.trans hu)]
  exact Real.self_lt_rpow_of_one_lt hu hβ

/-- Superlinear amplification `ODE.signedPow β u < u` for `1 < β` and `u < -1`. -/
theorem signedPow_lt_of_lt_neg_one {β u : ℝ} (hβ : 1 < β) (hu : u < -1) :
    signedPow β u < u := by
  have hpos := lt_signedPow_of_one_lt hβ (by linarith : 1 < -u)
  rw [ODE.signedPow_neg] at hpos
  linarith

/-- Modulus amplification `|u| < |ODE.signedPow β u|` for `1 < β` and `1 < |u|`. -/
theorem abs_lt_abs_signedPow_of_one_lt {β u : ℝ} (hβ : 1 < β) (hu : 1 < |u|) :
    |u| < |signedPow β u| := by
  rw [ODE.abs_signedPow (zero_lt_one.trans hβ).ne']
  exact Real.self_lt_rpow_of_one_lt hu hβ

end SignedPowAmplification

/-! ### Single-Exponent Signed-Power Graph Laplacian Flux -/

section SignedLaplacian

/-- Single-exponent signed-power graph Laplacian flux at vertex `i` for weight matrix `W`,
exponent `α`, and potential `φ`. -/
noncomputable def signedLaplacianFlux {V : Type*} [Fintype V]
    (W : V → V → ℝ) (α : ℝ) (φ : V → ℝ) (i : V) : ℝ :=
  ∑ j : V, W i j * signedPow α (φ i - φ j)

/-- Definitional unfolding of `PaperLib.Optimization.signedLaplacianFlux`. -/
theorem signedLaplacianFlux_def {V : Type*} [Fintype V]
    (W : V → V → ℝ) (α : ℝ) (φ : V → ℝ) (i : V) :
    signedLaplacianFlux W α φ i =
      ∑ j : V, W i j * signedPow α (φ i - φ j) := by rfl

/-- Reduction of `PaperLib.Optimization.signedLaplacianFlux` to the standard linear graph Laplacian
at `α = 1`. -/
theorem signedLaplacianFlux_one {V : Type*} [Fintype V]
    (W : V → V → ℝ) (φ : V → ℝ) (i : V) :
    signedLaplacianFlux W 1 φ i = ∑ j : V, W i j * (φ i - φ j) := by
  simp only [signedLaplacianFlux_def, ODE.signedPow_one_left]

/-- Skew-symmetric double sum identity: for symmetric weights `W` and an odd function `g`,
`∑ i, ∑ j, W i j * g (φ i - φ j) = 0`. -/
theorem sum_symm_mul_odd_eq_zero {V : Type*} [Fintype V]
    {W : V → V → ℝ} (hW : ∀ i j, W i j = W j i)
    {g : ℝ → ℝ} (hg : ∀ u, g (-u) = -g u) (φ : V → ℝ) :
    ∑ i : V, ∑ j : V, W i j * g (φ i - φ j) = 0 := by
  let S : ℝ := ∑ i : V, ∑ j : V, W i j * g (φ i - φ j)
  have hneg : S = -S := by
    calc
      S = ∑ j : V, ∑ i : V, W i j * g (φ i - φ j) := Finset.sum_comm
      _ = ∑ j : V, ∑ i : V, -(W j i * g (φ j - φ i)) := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        rw [hW i j, ← neg_sub (φ j) (φ i), hg, mul_neg]
      _ = -S := by simp only [Finset.sum_neg_distrib]; rfl
  linarith

/-- Conservation of total signed-power Laplacian flux over symmetric undirected graphs. -/
theorem sum_signedLaplacianFlux_eq_zero {V : Type*} [Fintype V]
    {W : V → V → ℝ} (hW : ∀ i j, W i j = W j i) (α : ℝ) (φ : V → ℝ) :
    ∑ i : V, signedLaplacianFlux W α φ i = 0 := by
  simp only [signedLaplacianFlux_def]
  exact sum_symm_mul_odd_eq_zero hW (ODE.signedPow_neg α) φ

private lemma two_mul_sum_mul_symm_mul_odd {V : Type*} [Fintype V]
    {W : V → V → ℝ} (hW : ∀ i j, W i j = W j i)
    {g : ℝ → ℝ} (hg : ∀ u, g (-u) = -g u) (φ : V → ℝ) :
    2 * (∑ i : V, φ i * ∑ j : V, W i j * g (φ i - φ j)) =
      ∑ i : V, ∑ j : V, W i j * ((φ i - φ j) * g (φ i - φ j)) := by
  have h1 : (∑ i : V, φ i * ∑ j : V, W i j * g (φ i - φ j)) =
      ∑ i : V, ∑ j : V, φ i * (W i j * g (φ i - φ j)) :=
    Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
  have h2 : (∑ i : V, φ i * ∑ j : V, W i j * g (φ i - φ j)) =
      ∑ i : V, ∑ j : V, -(φ j * (W i j * g (φ i - φ j))) := by
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hW j i, ← neg_sub (φ i) (φ j), hg]
    ring
  rw [two_mul]
  conv_lhs => lhs; rw [h1]
  conv_lhs => rhs; rw [h2]
  simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Symmetrized energy pairing for single-exponent signed power fluxes when `α + 1 ≠ 0`. -/
theorem sum_mul_sum_symm_mul_signedPow_eq_half_sum {V : Type*} [Fintype V]
    {W : V → V → ℝ} (hW : ∀ i j, W i j = W j i) {α : ℝ} (hα : α + 1 ≠ 0) (φ : V → ℝ) :
    ∑ i : V, φ i * ∑ j : V, W i j * signedPow α (φ i - φ j) =
      (1 / 2) * ∑ i : V, ∑ j : V, W i j * |φ i - φ j| ^ (α + 1) := by
  have h := two_mul_sum_mul_symm_mul_odd hW (ODE.signedPow_neg α) φ
  have hα' : α ≠ -1 := fun h0 => hα (by linarith)
  simp_rw [ODE.mul_signedPow_eq_abs_rpow hα'] at h
  linarith

/-- Symmetrized energy pairing for `PaperLib.Optimization.signedLaplacianFlux` when
`α + 1 ≠ 0`. -/
theorem sum_mul_signedLaplacianFlux_eq {V : Type*} [Fintype V]
    {W : V → V → ℝ} (hW : ∀ i j, W i j = W j i) {α : ℝ} (hα : α + 1 ≠ 0) (φ : V → ℝ) :
    ∑ i : V, φ i * signedLaplacianFlux W α φ i =
      (1 / 2) * ∑ i : V, ∑ j : V, W i j * |φ i - φ j| ^ (α + 1) := by
  simp only [signedLaplacianFlux_def]
  exact sum_mul_sum_symm_mul_signedPow_eq_half_sum hW hα φ

end SignedLaplacian

/-! ### Extremal-Walk Consensus Over Time-Varying Weighted Graphs -/

section Consensus

/-- Along any walk `w : G.Walk u v` from a global maximizer `u` of `φ` to a vertex `v` with
`φ v < φ u`, there exists an edge `(a, b)` of `G` with `φ a = φ u` and `φ b < φ a`. -/
theorem exists_walk_step_max_descent {V : Type*} {G : SimpleGraph V}
    {φ : V → ℝ} {u v : V} (w : G.Walk u v) (hmax : ∀ x, φ x ≤ φ u) (hlt : φ v < φ u) :
    ∃ a b : V, G.Adj a b ∧ φ a = φ u ∧ φ b < φ a := by
  induction w with
  | nil => exact absurd hlt (lt_irrefl _)
  | @cons u m v hadj _ ih =>
    rcases lt_or_eq_of_le (hmax m) with hm | hm
    · exact ⟨u, m, hadj, rfl, hm⟩
    · obtain ⟨a, b, hab, ha, hb⟩ := ih (fun x => hm ▸ hmax x) (hm ▸ hlt)
      exact ⟨a, b, hab, ha.trans hm, hb⟩

/-- Consensus characterization for zero signed-power Laplacian flux over a time-varying symmetric
nonnegative network whose union support graph on `[t₀, t₀ + T]` is connected. -/
theorem isConst_of_supportGraph_connected_of_signedLaplacianFlux_eq_zero
    {V : Type*} [Fintype V] {W : ℝ → V → V → ℝ} {t₀ T α : ℝ} {φ : V → ℝ}
    (hW_symm : ∀ s ∈ Set.Icc t₀ (t₀ + T), ∀ i j, W s i j = W s j i)
    (hW_nn : ∀ s ∈ Set.Icc t₀ (t₀ + T), ∀ i j, 0 ≤ W s i j)
    (hconn : (SimpleGraph.fromRel
      (fun i j => ∃ s ∈ Set.Icc t₀ (t₀ + T), 0 < W s i j)).Connected)
    (hα : α + 1 ≠ 0)
    (hflux : ∀ s ∈ Set.Icc t₀ (t₀ + T), ∀ i : V, signedLaplacianFlux (W s) α φ i = 0) :
    ∀ i j : V, φ i = φ j := by
  intro i j
  by_contra hij
  obtain ⟨u, _, hmax_mem⟩ := Finset.exists_max_image Finset.univ φ ⟨i, Finset.mem_univ i⟩
  have hmax : ∀ x, φ x ≤ φ u := fun x => hmax_mem x (Finset.mem_univ x)
  have hv : ∃ v : V, φ v < φ u := by
    by_cases hiu : φ i < φ u
    · exact ⟨i, hiu⟩
    · have hi_eq : φ i = φ u := le_antisymm (hmax i) (not_lt.mp hiu)
      exact ⟨j, lt_of_le_of_ne (hmax j) (fun hju => hij (hi_eq.trans hju.symm))⟩
  obtain ⟨v, hlt⟩ := hv
  obtain ⟨w⟩ := hconn u v
  obtain ⟨a, b, hab, _, hb⟩ := exists_walk_step_max_descent w hmax hlt
  rw [SimpleGraph.fromRel_adj] at hab
  have hsW : ∃ s ∈ Set.Icc t₀ (t₀ + T), 0 < W s a b := by
    rcases hab.2 with ⟨s, hs, hpos⟩ | ⟨s, hs, hpos⟩
    · exact ⟨s, hs, hpos⟩
    · exact ⟨s, hs, hW_symm s hs a b ▸ hpos⟩
  obtain ⟨s, hs, hpos⟩ := hsW
  have henergy := sum_mul_signedLaplacianFlux_eq (hW_symm s hs) hα φ
  have hzero : ∑ k : V, φ k * signedLaplacianFlux (W s) α φ k = 0 := by
    simp [hflux s hs]
  have hsum_zero : ∑ x : V, ∑ y : V, W s x y * |φ x - φ y| ^ (α + 1) = 0 := by
    linarith
  have hrow_zero : ∑ y : V, W s a y * |φ a - φ y| ^ (α + 1) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
      mul_nonneg (hW_nn s hs x y) (Real.rpow_nonneg (abs_nonneg _) _)).mp
      hsum_zero a (Finset.mem_univ a)
  have hterm_zero : W s a b * |φ a - φ b| ^ (α + 1) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun y _ =>
      mul_nonneg (hW_nn s hs a y) (Real.rpow_nonneg (abs_nonneg _) _)).mp
      hrow_zero b (Finset.mem_univ b)
  have hterm_pos : 0 < W s a b * |φ a - φ b| ^ (α + 1) :=
    mul_pos hpos (Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hb.ne')) _)
  linarith

end Consensus

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witnesses for sublinear (`0 < α < 1`) and superlinear (`1 < β`) growth of
`ODE.signedPow` on `(0, 1)`, `(1, ∞)`, and `(-1, 0)`. -/
private theorem exists_signedPow_comparison_witnesses :
    (∃ α u : ℝ, 0 < α ∧ α < 1 ∧ 0 < u ∧ u < 1 ∧ u < signedPow α u) ∧
    (∃ β u : ℝ, 1 < β ∧ 1 < u ∧ u < signedPow β u) ∧
    (∃ α u : ℝ, 0 < α ∧ α < 1 ∧ -1 < u ∧ u < 0 ∧ signedPow α u < u) := by
  refine ⟨⟨1 / 2, 1 / 4, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩,
    ⟨2, 2, by norm_num, by norm_num, ?_⟩,
    ⟨1 / 2, -1 / 4, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩⟩
  · exact lt_signedPow_of_pos_of_lt_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact lt_signedPow_of_one_lt (by norm_num) (by norm_num)
  · exact signedPow_lt_of_neg_of_neg_one_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma not_connected_of_isolated {V : Type*} {G : SimpleGraph V} {u v : V}
    (huv : u ≠ v) (hiso : ∀ x, ¬ G.Adj v x) : ¬ G.Connected := by
  intro hconn
  obtain ⟨w⟩ := hconn v u
  cases w with
  | nil => exact huv rfl
  | cons hadj _ => exact hiso _ hadj

/-- Active 3-agent switching network witness over `Fin 3` on `[0, 2]`: switching between edge
`(0, 1)` on `[0, 1]` and edge `(1, 2)` on `(1, 2]` yields a disconnected instantaneous support
graph at every time `s : ℝ`, yet a connected union support graph on `[0, 2]`, forcing global
consensus `φ 0 = φ 1 = φ 2` for `signedLaplacianFlux`. -/
private theorem exists_signedLaplacianFlux_consensus_witness :
    ∃ (W : ℝ → Fin 3 → Fin 3 → ℝ),
      (∀ s i j, W s i j = W s j i) ∧
      (∀ s i j, 0 ≤ W s i j) ∧
      (∀ s : ℝ, ¬ (SimpleGraph.fromRel (fun i j => 0 < W s i j)).Connected) ∧
      (SimpleGraph.fromRel (fun i j => ∃ s ∈ Set.Icc (0 : ℝ) 2, 0 < W s i j)).Connected ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 2, ∀ i : Fin 3,
        signedLaplacianFlux (W s) (1 / 2) (fun _ => 1) i = 0) ∧
      (∀ φ : Fin 3 → ℝ,
        (∀ s ∈ Set.Icc (0 : ℝ) 2, ∀ i : Fin 3,
          signedLaplacianFlux (W s) (1 / 2) φ i = 0) →
        ∀ i j : Fin 3, φ i = φ j) := by
  let W : ℝ → Fin 3 → Fin 3 → ℝ := fun s i j =>
    if s ≤ 1 then
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 0
    else
      if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 else 0
  have hW_symm : ∀ s i j, W s i j = W s j i := by
    intro s i j
    by_cases hs : s ≤ 1
    · simp only [W, hs, ↓reduceIte, or_comm, and_comm]
    · simp only [W, hs, ↓reduceIte, or_comm, and_comm]
  have hW_nn : ∀ s i j, 0 ≤ W s i j := by
    intro s i j
    dsimp only [W]
    split_ifs <;> norm_num
  have hdisc : ∀ s : ℝ, ¬ (SimpleGraph.fromRel (fun i j => 0 < W s i j)).Connected := by
    intro s
    by_cases hs : s ≤ 1
    · refine not_connected_of_isolated (by decide : (0 : Fin 3) ≠ 2) fun x hadj => ?_
      rw [SimpleGraph.fromRel_adj] at hadj
      simp [W, hs] at hadj
    · refine not_connected_of_isolated (by decide : (2 : Fin 3) ≠ 0) fun x hadj => ?_
      rw [SimpleGraph.fromRel_adj] at hadj
      simp [W, hs] at hadj
  let G : SimpleGraph (Fin 3) :=
    SimpleGraph.fromRel (fun i j => ∃ s ∈ Set.Icc (0 : ℝ) 2, 0 < W s i j)
  have h01 : G.Adj 0 1 := ⟨by decide, Or.inl ⟨0, ⟨le_rfl, by norm_num⟩, by norm_num [W]⟩⟩
  have h12 : G.Adj 1 2 := ⟨by decide, Or.inl ⟨2, ⟨by norm_num, le_rfl⟩, by norm_num [W]⟩⟩
  have hconn : G.Connected := by
    refine (SimpleGraph.connected_iff_exists_forall_reachable G).mpr ⟨0, fun w => ?_⟩
    fin_cases w
    · exact SimpleGraph.Reachable.refl 0
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
  refine ⟨W, hW_symm, hW_nn, hdisc, hconn, ?_, fun φ hflux => ?_⟩
  · intro s _ i
    simp [signedLaplacianFlux_def]
  · have hconn' : (SimpleGraph.fromRel
        (fun i j => ∃ s ∈ Set.Icc (0 : ℝ) (0 + 2), 0 < W s i j)).Connected := by
      rw [show (0 : ℝ) + 2 = 2 by norm_num]
      exact hconn
    exact isConst_of_supportGraph_connected_of_signedLaplacianFlux_eq_zero
      (t₀ := 0) (T := 2) (α := 1 / 2)
      (fun s _ => hW_symm s) (fun s _ => hW_nn s) hconn' (by norm_num)
      (by rw [show (0 : ℝ) + 2 = 2 by norm_num]; exact hflux)

end Witnesses

end PaperLib.Optimization
