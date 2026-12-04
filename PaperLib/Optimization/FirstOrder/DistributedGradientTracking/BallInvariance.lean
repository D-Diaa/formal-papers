/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.DistributedGradientTracking.BallSmoothness

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Positivity

/-!
# Three-Error Ball Step and Invariant-Ball Induction for DGT

Coupled three-error one-step inequalities on bounded closed balls and uniform invariant-ball
induction for quantized distributed gradient tracking over weight-balanced and connected graphs,
proved under standard Lean axioms:

1. **Coupled three-error ball step**: `dgt_three_error_step_on_ball_of_weightBalanced` and
   `dgt_three_error_step_on_ball` (in `PaperLib.Optimization.DistributedGradientTracking`):
   one-step error inequalities for `(e1, e2, e3)` when consecutive iterates remain inside
   `Metric.closedBall 0 R`.
2. **Uniform invariant-ball induction**: `dgt_ball_invariant_induction_of_weightBalanced` and
   `dgt_ball_invariant_induction` (in `PaperLib.Optimization.DistributedGradientTracking`): uniform
   radius `R_inv ≥ 0`, ball smoothness constant `L`, and step-size/sector thresholds
   `α_max, δ_max > 0` keeping all `qgtTrajectory` iterates inside `Metric.closedBall 0 R_inv`.

## Main declarations

All public declarations below live in `PaperLib.Optimization.DistributedGradientTracking`:

- `dgt_three_error_step_on_ball_of_weightBalanced`, `dgt_three_error_step_on_ball`.
- `dgt_ball_invariant_induction_of_weightBalanced`, `dgt_ball_invariant_induction`.
-/

public section

open Filter Metric Set TauCeti Topology
open scoped InnerProductSpace

namespace PaperLib.Optimization.DistributedGradientTracking

/-! ### Coupled Three-Error Ball Step and Invariant-Ball Induction -/

section BallHelpers

private lemma norm_apply_le_sqrt_nodeNormSq_loc {V E : Type*} [Fintype V] [NormedAddCommGroup E]
    (u : V → E) (i : V) :
    ‖u i‖ ≤ Real.sqrt (nodeNormSq u) :=
  Real.le_sqrt_of_sq_le (Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖u j‖) (Finset.mem_univ i))

private lemma sqrt_nodeNormSq_neg_loc {V E : Type*} [Fintype V] [NormedAddCommGroup E]
    (u : V → E) :
    Real.sqrt (nodeNormSq (-u)) = Real.sqrt (nodeNormSq u) := by
  simp [nodeNormSq_apply]

private lemma sqrt_nodeNormSq_smul_loc {V E : Type*} [Fintype V] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (c : ℝ) (u : V → E) :
    Real.sqrt (nodeNormSq (c • u)) = |c| * Real.sqrt (nodeNormSq u) := by
  have h : nodeNormSq (c • u) = c ^ 2 * nodeNormSq u := by
    simp only [nodeNormSq_apply, Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      ← Finset.mul_sum]
  rw [h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private lemma sqrt_nodeNormSq_add_le_loc {V E : Type*} [Fintype V] [NormedAddCommGroup E]
    (u v : V → E) :
    Real.sqrt (nodeNormSq (u + v)) ≤ Real.sqrt (nodeNormSq u) + Real.sqrt (nodeNormSq v) := by
  set su := Real.sqrt (nodeNormSq u); set sv := Real.sqrt (nodeNormSq v)
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hcs : ∑ i : V, ‖u i‖ * ‖v i‖ ≤ su * sv := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V) (fun i ↦ ‖u i‖)
      (fun i ↦ ‖v i‖)
    have hrhs : (∑ i : V, ‖u i‖ ^ 2) * (∑ i : V, ‖v i‖ ^ 2) = (su * sv) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (nodeNormSq_nonneg u), Real.sq_sqrt (nodeNormSq_nonneg v)]; rfl
    rw [hrhs] at hsq
    exact (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (by positivity)).mp hsq
  calc nodeNormSq (u + v) ≤ ∑ i : V, (‖u i‖ + ‖v i‖) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
    _ = nodeNormSq u + 2 * (∑ i : V, ‖u i‖ * ‖v i‖) + nodeNormSq v := by
          have hexp : ∀ i : V, (‖u i‖ + ‖v i‖) ^ 2 =
              ‖u i‖ ^ 2 + 2 * (‖u i‖ * ‖v i‖) + ‖v i‖ ^ 2 := fun i ↦ by ring
          simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, nodeNormSq_apply]
    _ ≤ su ^ 2 + 2 * (su * sv) + sv ^ 2 := by
          rw [Real.sq_sqrt (nodeNormSq_nonneg u), Real.sq_sqrt (nodeNormSq_nonneg v)]; linarith
    _ = (su + sv) ^ 2 := by ring

private lemma sqrt_nodeNormSq_sub_le_loc {V E : Type*} [Fintype V] [NormedAddCommGroup E]
    (u v : V → E) :
    Real.sqrt (nodeNormSq (u - v)) ≤ Real.sqrt (nodeNormSq u) + Real.sqrt (nodeNormSq v) := by
  rw [sub_eq_add_neg]; simpa only [sqrt_nodeNormSq_neg_loc] using sqrt_nodeNormSq_add_le_loc u (-v)

private lemma sqrt_nodeNormSq_sub_mean_le_loc {V E : Type*} [Fintype V] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u : V → E) :
    Real.sqrt (nodeNormSq (fun i ↦ u i - nodeMean u)) ≤ Real.sqrt (nodeNormSq u) :=
  Real.sqrt_le_sqrt (nodeNormSq_sub_mean_le u)

private lemma nodeMean_const_v {V E : Type*} [Fintype V] [Nonempty V] [AddCommGroup E]
    [Module ℝ E] (c : E) :
    nodeMean (fun _ : V ↦ c) = c := by
  have hc : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [nodeMean_apply, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    one_div_mul_cancel hc, one_smul]

private lemma norm_sum_sq_le_card_mul_nodeNormSq_loc {V E : Type*} [Fintype V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u : V → E) :
    ‖∑ i : V, u i‖ ^ 2 ≤ (Fintype.card V : ℝ) * nodeNormSq u := by
  by_cases hne : Nonempty V
  · have hc_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hle : (Fintype.card V : ℝ) * ‖nodeMean u‖ ^ 2 ≤ nodeNormSq u := by
      linarith [nodeNormSq_eq_card_mul_norm_sq_add_nodeNormSq_sub_mean u,
        nodeNormSq_nonneg (fun i ↦ u i - nodeMean u)]
    rw [nodeMean_apply, norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hc_pos.le),
      mul_pow, one_div_pow] at hle
    have hmul := mul_le_mul_of_nonneg_left hle hc_pos.le
    have hcard_ne : (Fintype.card V : ℝ) ≠ 0 := hc_pos.ne'
    rwa [show (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) *
      ((1 / (Fintype.card V : ℝ) ^ 2) * ‖∑ i : V, u i‖ ^ 2)) = ‖∑ i : V, u i‖ ^ 2 by
      field_simp] at hmul
  · have : IsEmpty V := not_nonempty_iff.mp hne; simp

private lemma nodeNormSq_sub_const_eq_loc {V E : Type*} [Fintype V] [Nonempty V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u : V → E) (c : E) :
    nodeNormSq (fun i ↦ u i - c) =
      (Fintype.card V : ℝ) * ‖nodeMean u - c‖ ^ 2 + nodeNormSq (fun i ↦ u i - nodeMean u) := by
  have hpyth := nodeNormSq_eq_card_mul_norm_sq_add_nodeNormSq_sub_mean (fun i ↦ u i - c)
  have hmean : nodeMean (fun i ↦ u i - c) = nodeMean u - c := by
    have h1 : nodeMean (fun i ↦ u i - c) = nodeMean u - nodeMean (fun _ : V ↦ c) := by
      simp only [nodeMean_apply, Finset.sum_sub_distrib, smul_sub]
    rwa [nodeMean_const_v] at h1
  rw [hmean, show (fun i : V ↦ (u i - c) - (nodeMean u - c)) = fun i ↦ u i - nodeMean u by
    ext i; abel] at hpyth
  exact hpyth

private lemma sqrt_nodeNormSq_sub_const_le_loc {V E : Type*} [Fintype V] [Nonempty V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u : V → E) (c : E) :
    Real.sqrt (nodeNormSq (fun i ↦ u i - c)) ≤
      Real.sqrt (Fintype.card V : ℝ) * ‖nodeMean u - c‖ +
        Real.sqrt (nodeNormSq (fun i ↦ u i - nodeMean u)) := by
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [nodeNormSq_sub_const_eq_loc u c]
  set s1 : ℝ := Real.sqrt (Fintype.card V : ℝ)
  set s2 : ℝ := Real.sqrt (nodeNormSq (fun i ↦ u i - nodeMean u))
  rw [(Real.sq_sqrt hn_pos.le).symm, (Real.sq_sqrt (nodeNormSq_nonneg _)).symm]
  have hnn : 0 ≤ s1 * (‖nodeMean u - c‖ * s2) := by positivity
  nlinarith

private lemma nodeMean_closedBall_of_forall {V E : Type*} [Fintype V] [Nonempty V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {R : ℝ} {x : V → E}
    (hx : ∀ i : V, x i ∈ closedBall (0 : E) R) :
    nodeMean x ∈ closedBall (0 : E) R := by
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [mem_closedBall_zero_iff, nodeMean_apply, norm_smul,
    Real.norm_of_nonneg (one_div_nonneg.mpr hn_pos.le)]
  have hsum : ‖∑ i : V, x i‖ ≤ (Fintype.card V : ℝ) * R :=
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ mem_closedBall_zero_iff.mp (hx i)).trans
      (by simp [Finset.sum_const, nsmul_eq_mul]))
  calc (1 / (Fintype.card V : ℝ)) * ‖∑ i : V, x i‖
        ≤ (1 / (Fintype.card V : ℝ)) * ((Fintype.card V : ℝ) * R) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = R := by field_simp [hn_pos.ne']

private lemma norm_gradStep_sub_le_on_ball {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ L R α : ℝ} {F : E → ℝ} {G : E → E}
    (hL : 0 < L) (hF : StrongConvexOn univ μ F)
    (hderiv : ∀ z : E, HasFDerivAt F (innerSL ℝ (G z)) z)
    (hlip : ∀ ⦃x y : E⦄, x ∈ closedBall (0 : E) R → y ∈ closedBall (0 : E) R →
      ‖G x - G y‖ ≤ L * ‖x - y‖)
    {x_star u : E} (hx_star : G x_star = 0)
    (hx_ball : x_star ∈ closedBall (0 : E) R) (hu_ball : u ∈ closedBall (0 : E) R)
    (hα0 : 0 ≤ α) (hα : α ≤ μ / L ^ 2) (hαμ : α * (μ / 2) ≤ 1) :
    ‖u - α • G u - x_star‖ ≤ (1 - α * (μ / 2)) * ‖u - x_star‖ := by
  have hmono : μ * ‖u - x_star‖ ^ 2 ≤ ⟪G u, u - x_star⟫_ℝ := by
    simpa only [hx_star, sub_zero] using
      mul_norm_sq_le_inner_grad_sub_of_strongConvexOn hF hderiv u x_star
  have hgu : ‖G u‖ ^ 2 ≤ L ^ 2 * ‖u - x_star‖ ^ 2 := by
    have hl : ‖G u‖ ≤ L * ‖u - x_star‖ := by
      simpa only [hx_star, sub_zero] using hlip hu_ball hx_ball
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hl 2
  have hexp : ‖u - α • G u - x_star‖ ^ 2 =
      ‖u - x_star‖ ^ 2 - 2 * α * ⟪G u, u - x_star⟫_ℝ + α ^ 2 * ‖G u‖ ^ 2 := by
    rw [show u - α • G u - x_star = (u - x_star) - α • G u by abel, norm_sub_sq_real,
      norm_smul, Real.norm_of_nonneg hα0, real_inner_smul_right, real_inner_comm, mul_pow]; ring
  have hquad : α ^ 2 * L ^ 2 ≤ α * μ := by
    have hαL : α * L ^ 2 ≤ μ := (le_div_iff₀ (sq_pos_of_pos hL)).mp hα
    calc α ^ 2 * L ^ 2 = α * (α * L ^ 2) := by ring
      _ ≤ α * μ := mul_le_mul_of_nonneg_left hαL hα0
  have hsq : ‖u - α • G u - x_star‖ ^ 2 ≤ ((1 - α * (μ / 2)) * ‖u - x_star‖) ^ 2 := by
    rw [hexp, mul_pow]
    have h1 := mul_le_mul_of_nonneg_left hmono (by positivity : 0 ≤ 2 * α)
    have h2 := mul_le_mul_of_nonneg_left hgu (sq_nonneg α)
    have h3 := mul_le_mul_of_nonneg_right hquad (sq_nonneg ‖u - x_star‖)
    have h4 : 0 ≤ (α * (μ / 2)) ^ 2 * ‖u - x_star‖ ^ 2 := by positivity
    nlinarith
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (sub_nonneg.mpr hαμ) (norm_nonneg _))).mp hsq

private def consensusStepLoc {V E : Type*} [Fintype V] [AddCommGroup E] [Module ℝ E]
    (W : V → V → ℝ) (u : V → E) (i : V) : E :=
  u i + ∑ j : V, W i j • (u j - u i)

private lemma consensusRate_sq {V : Type*} [Fintype V] (G : SimpleGraph V) (w : ℝ) :
    consensusRate G w ^ 2 =
      max ((1 - w * G.algebraicConnectivity) ^ 2) ((1 - w * G.maxLapEigenvalue) ^ 2) := by
  rw [consensusRate_def, ← sq_abs (1 - w * G.algebraicConnectivity),
    ← sq_abs (1 - w * G.maxLapEigenvalue)]
  rcases le_total |1 - w * G.algebraicConnectivity| |1 - w * G.maxLapEigenvalue| with h | h
  · rw [max_eq_right h, max_eq_right (pow_le_pow_left₀ (abs_nonneg _) h 2)]
  · rw [max_eq_left h, max_eq_left (pow_le_pow_left₀ (abs_nonneg _) h 2)]

private lemma dgt_sigma_bounds_loc {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (hG : G.Connected) {w : ℝ} (hw0 : 0 < w) (hw2 : w * G.maxLapEigenvalue < 2) :
    let σ : ℝ := if Fintype.card V = 1 then 0 else consensusRate G w
    0 ≤ σ ∧ σ < 1 := by
  intro σ
  by_cases h1 : Fintype.card V = 1
  · simp [σ, h1]
  · have hcard_pos : 0 < Fintype.card V := Fintype.card_pos
    have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    simp only [σ, h1, ↓reduceIte]
    exact ⟨consensusRate_nonneg G w, consensusRate_lt_one hG hw0 hw2⟩

private lemma nodeNormSq_consensusStepLoc_sub_mean_le_of_scalar {V E : Type*} [Fintype V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {W : V → V → ℝ} {σ : ℝ}
    (hscalar : ∀ y : V → ℝ,
      ∑ i : V, (y i + ∑ j : V, W i j * (y j - y i) - (∑ k : V, y k) / Fintype.card V) ^ 2 ≤
        σ ^ 2 * ∑ i : V, (y i - (∑ k : V, y k) / Fintype.card V) ^ 2)
    (u : V → E) :
    nodeNormSq (fun i ↦ consensusStepLoc W u i - nodeMean u) ≤
      σ ^ 2 * nodeNormSq (fun i ↦ u i - nodeMean u) := by
  by_cases hne : Nonempty V
  · let S : Submodule ℝ E := Submodule.span ℝ (Set.range u)
    have hfd : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range u)
    let b := stdOrthonormalBasis ℝ S
    have hu_mem : ∀ i : V, u i ∈ S := fun i ↦ Submodule.subset_span (Set.mem_range_self i)
    have hmean_mem : nodeMean u ∈ S :=
      S.smul_mem _ (S.sum_mem fun i _ ↦ hu_mem i)
    have hstep_mem : ∀ i : V, consensusStepLoc W u i ∈ S := fun i ↦
      S.add_mem (hu_mem i) (S.sum_mem fun j _ ↦
        S.smul_mem _ (S.sub_mem (hu_mem j) (hu_mem i)))
    have hparseval : ∀ v : E, v ∈ S → ‖v‖ ^ 2 = ∑ k, ⟪(b k : E), v⟫_ℝ ^ 2 := fun v hv ↦ by
      have hb := (b.sum_sq_norm_inner_right ⟨v, hv⟩).symm
      change ‖v‖ ^ 2 = ∑ k, ‖⟪(b k : E), v⟫_ℝ‖ ^ 2 at hb
      simpa only [Real.norm_eq_abs, sq_abs] using hb
    have hcoord_mean : ∀ k (i : V),
        ⟪(b k : E), u i - nodeMean u⟫_ℝ =
          ⟪(b k : E), u i⟫_ℝ - (∑ j : V, ⟪(b k : E), u j⟫_ℝ) / Fintype.card V := fun k i ↦ by
      rw [inner_sub_right, nodeMean_apply, real_inner_smul_right, inner_sum]; ring
    have hcoord_step : ∀ k (i : V),
        ⟪(b k : E), consensusStepLoc W u i - nodeMean u⟫_ℝ =
          ⟪(b k : E), u i⟫_ℝ + ∑ j : V, W i j * (⟪(b k : E), u j⟫_ℝ - ⟪(b k : E), u i⟫_ℝ) -
            (∑ j : V, ⟪(b k : E), u j⟫_ℝ) / Fintype.card V := fun k i ↦ by
      simp only [consensusStepLoc]
      rw [inner_sub_right, inner_add_right, inner_sum, nodeMean_apply, real_inner_smul_right,
        inner_sum]
      have hsum :
          ∑ j : V, ⟪(b k : E), W i j • (u j - u i)⟫_ℝ =
            ∑ j : V, W i j * (⟪(b k : E), u j⟫_ℝ - ⟪(b k : E), u i⟫_ℝ) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_smul_right, inner_sub_right]
      rw [hsum]; ring
    calc nodeNormSq (fun i ↦ consensusStepLoc W u i - nodeMean u)
          = ∑ i : V, ∑ k, ⟪(b k : E), consensusStepLoc W u i - nodeMean u⟫_ℝ ^ 2 :=
              Finset.sum_congr rfl fun i _ ↦ hparseval _ (S.sub_mem (hstep_mem i) hmean_mem)
      _ = ∑ k, ∑ i : V, ⟪(b k : E), consensusStepLoc W u i - nodeMean u⟫_ℝ ^ 2 :=
              Finset.sum_comm
      _ ≤ ∑ k, σ ^ 2 * ∑ i : V, ⟪(b k : E), u i - nodeMean u⟫_ℝ ^ 2 := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              simp_rw [hcoord_step k, hcoord_mean k]
              exact hscalar (fun i ↦ ⟪(b k : E), u i⟫_ℝ)
      _ = σ ^ 2 * ∑ k, ∑ i : V, ⟪(b k : E), u i - nodeMean u⟫_ℝ ^ 2 := by
              rw [← Finset.mul_sum]
      _ = σ ^ 2 * ∑ i : V, ∑ k, ⟪(b k : E), u i - nodeMean u⟫_ℝ ^ 2 := by
              rw [Finset.sum_comm]
      _ = σ ^ 2 * nodeNormSq (fun i ↦ u i - nodeMean u) := by
              congr 1
              exact Finset.sum_congr rfl fun i _ ↦
                (hparseval _ (S.sub_mem (hu_mem i) hmean_mem)).symm
  · have : IsEmpty V := not_nonempty_iff.mp hne
    simp [nodeNormSq_apply]

private lemma graphWeightMatrix_scalar_contraction {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {w : ℝ} (hw : 0 ≤ w) (y : V → ℝ) :
    let σ : ℝ := if Fintype.card V = 1 then 0 else consensusRate G w
    ∑ i : V, (y i + ∑ j : V, graphWeightMatrix G w i j * (y j - y i) -
        (∑ k : V, y k) / Fintype.card V) ^ 2 ≤
      σ ^ 2 * ∑ i : V, (y i - (∑ k : V, y k) / Fintype.card V) ^ 2 := by
  intro σ
  have hstep : ∀ i : V,
      y i + ∑ j : V, graphWeightMatrix G w i j * (y j - y i) =
        y i - w * (Finset.univ.filter (G.Adj i)).sum (fun j ↦ y i - y j) := fun i ↦ by
    rw [Finset.mul_sum, Finset.sum_filter, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [graphWeightMatrix_apply]
    split_ifs <;> ring
  simp_rw [hstep]
  by_cases h1 : Fintype.card V = 1
  · have hzero : ∀ i : V,
        y i - w * (Finset.univ.filter (G.Adj i)).sum (fun j ↦ y i - y j) -
          (∑ k : V, y k) / Fintype.card V = 0 := fun i ↦ by
      have huniq : ∀ j : V, j = i := fun j ↦ Fintype.card_le_one_iff.mp h1.le j i
      have hfilt : Finset.univ.filter (G.Adj i) = ∅ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        rw [huniq j]; exact G.loopless.irrefl i
      have hsum : ∑ k : V, y k = y i :=
        Finset.sum_eq_single i (fun j _ hj ↦ absurd (huniq j) hj)
          (fun hi ↦ absurd (Finset.mem_univ i) hi)
      rw [hfilt, Finset.sum_empty, hsum, h1]
      norm_num
    simp_rw [hzero]
    simp [σ, h1]
  · simp only [σ, h1, ↓reduceIte, consensusRate_sq G w]
    exact sum_sq_consensusStep_sub_mean_le G w hw y

private lemma qgtStepX_eq_consensusStepLoc_add {V E : Type*} [Fintype V] [AddCommGroup E]
    [Module ℝ E] (W : V → V → ℝ) (msg : E → E → E) (α : ℝ) (x z : V → E) (i : V) :
    qgtStepX W msg α x z i = consensusStepLoc W x i - α • z i +
      consensusPerturbation W msg x i := by
  simp only [qgtStepX_apply, consensusStepLoc, consensusPerturbation_apply, smul_sub,
    Finset.sum_sub_distrib]
  abel

private lemma qgtStepZ_eq_consensusStepLoc_add {V E : Type*} [Fintype V] [AddCommGroup E]
    [Module ℝ E] (W : V → V → ℝ) (msg : E → E → E) (g : V → E → E)
    (x xNext z : V → E) (i : V) :
    qgtStepZ W msg g x xNext z i =
      consensusStepLoc W z i + (g i (xNext i) - g i (x i)) +
        consensusPerturbation W msg z i := by
  simp only [qgtStepZ_apply, consensusStepLoc, consensusPerturbation_apply, smul_sub,
    Finset.sum_sub_distrib]
  abel

private lemma sqrt_card_mul_norm_nodeMean_grad_le_on_ball {V E : Type*} [Fintype V] [Nonempty V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L R : ℝ} (hL : 0 ≤ L)
    {g : V → E → E}
    (hg : ∀ i : V, ∀ ⦃u v : E⦄, u ∈ closedBall (0 : E) R → v ∈ closedBall (0 : E) R →
      ‖g i u - g i v‖ ≤ L * ‖u - v‖)
    {x_star : E} (hx_star : ∑ i : V, g i x_star = 0) (hx_ball : x_star ∈ closedBall (0 : E) R)
    (x z : V → E) (hx : ∀ i : V, x i ∈ closedBall (0 : E) R)
    (hz : ∑ i : V, z i = ∑ i : V, g i (x i)) :
    Real.sqrt (Fintype.card V : ℝ) * ‖nodeMean z‖ ≤
      L * Real.sqrt (Fintype.card V : ℝ) * ‖nodeMean x - x_star‖ +
        L * Real.sqrt (nodeNormSq (fun i ↦ x i - nodeMean x)) := by
  set n : ℝ := (Fintype.card V : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_sub : ∑ i : V, z i = ∑ i : V, (g i (x i) - g i x_star) := by
    rw [hz, Finset.sum_sub_distrib, hx_star, sub_zero]
  have hnorm_sum : ‖∑ i : V, z i‖ ^ 2 ≤ n * (L ^ 2 * nodeNormSq (fun i ↦ x i - x_star)) := by
    rw [hsum_sub]
    refine (norm_sum_sq_le_card_mul_nodeNormSq_loc (fun i ↦ g i (x i) - g i x_star)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hn_pos.le
    rw [nodeNormSq_apply, nodeNormSq_apply, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hg i (hx i) hx_ball) 2
  have hmean_sq : (Real.sqrt n * ‖nodeMean z‖) ^ 2 ≤
      (L * Real.sqrt (nodeNormSq (fun i ↦ x i - x_star))) ^ 2 := by
    rw [nodeMean_apply, norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hn_pos.le)]
    have hident :
        (Real.sqrt n * ((1 / n) * ‖∑ i : V, z i‖)) ^ 2 = (1 / n) * ‖∑ i : V, z i‖ ^ 2 := by
      have hn_ne : n ≠ 0 := hn_pos.ne'
      rw [mul_pow, mul_pow, Real.sq_sqrt hn_pos.le]
      field_simp
    rw [hident, mul_pow, Real.sq_sqrt (nodeNormSq_nonneg _)]
    have hdiv := mul_le_mul_of_nonneg_left hnorm_sum (one_div_nonneg.mpr hn_pos.le)
    have hident2 : (1 / n) * (n * (L ^ 2 * nodeNormSq (fun i ↦ x i - x_star))) =
        L ^ 2 * nodeNormSq (fun i ↦ x i - x_star) := by
      have hn_ne : n ≠ 0 := hn_pos.ne'
      field_simp
    rwa [hident2] at hdiv
  have hsqrt_le := (sq_le_sq₀ (by positivity) (by positivity)).mp hmean_sq
  calc Real.sqrt n * ‖nodeMean z‖
        ≤ L * Real.sqrt (nodeNormSq (fun i ↦ x i - x_star)) := hsqrt_le
    _ ≤ L * (Real.sqrt n * ‖nodeMean x - x_star‖ +
          Real.sqrt (nodeNormSq (fun i ↦ x i - nodeMean x))) :=
          mul_le_mul_of_nonneg_left (sqrt_nodeNormSq_sub_const_le_loc x x_star) hL
    _ = L * Real.sqrt n * ‖nodeMean x - x_star‖ +
          L * Real.sqrt (nodeNormSq (fun i ↦ x i - nodeMean x)) := by ring

/-- Coupled three-error one-step inequalities on a bounded closed ball `closedBall 0 R` for an
arbitrary weight-balanced matrix `W` with scalar consensus contraction factor `σ ∈ [0, 1)`. -/
theorem dgt_three_error_step_on_ball_of_weightBalanced {V E : Type*} [Fintype V] [Nonempty V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W : V → V → ℝ} {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1)
    (hscalar : ∀ y : V → ℝ,
      ∑ i : V, (y i + ∑ j : V, W i j * (y j - y i) - (∑ k : V, y k) / Fintype.card V) ^ 2 ≤
        σ ^ 2 * ∑ i : V, (y i - (∑ k : V, y k) / Fintype.card V) ^ 2)
    {L R : ℝ} (hL_pos : 0 < L) {f : V → E → ℝ} {g : V → E → E}
    (hf : ∀ i : V, HasLipschitzGradOnBall L R (f i) (g i))
    {μ : ℝ} (hμ : 0 < μ) (hF : StrongConvexOn Set.univ μ (fun u : E ↦ ∑ i : V, f i u))
    (x_star : E) (hx_star : ∑ i : V, g i x_star = 0) (hx_ball : x_star ∈ closedBall (0 : E) R)
    (msg : E → E → E)
    (hmsg : ∀ u : V → E, ∑ i : V, ∑ j : V, W i j • msg (u i) (u j) = 0)
    {α : ℝ} (hα0 : 0 < α)
    (hα_quad : α ≤ (μ / (Fintype.card V : ℝ)) / ((Fintype.card V : ℝ) * L) ^ 2)
    (hα_μ : α * ((μ / (Fintype.card V : ℝ)) / 2) ≤ 1)
    (x₀ : V → E) (t : ℕ)
    (hball_t : ∀ i : V, (qgtTrajectory W msg α g x₀
      (fun j ↦ g j (x₀ j)) t).1 i ∈ closedBall (0 : E) R)
    (hball_next : ∀ i : V, (qgtTrajectory W msg α g x₀
      (fun j ↦ g j (x₀ j)) (t + 1)).1 i ∈ closedBall (0 : E) R) :
    let traj := qgtTrajectory W msg α g x₀ (fun j ↦ g j (x₀ j))
    let n : ℝ := (Fintype.card V : ℝ)
    let e1 : ℕ → ℝ := fun s ↦ ‖nodeMean (traj s).1 - x_star‖
    let e2 : ℕ → ℝ := fun s ↦ Real.sqrt (nodeNormSq (fun i ↦ (traj s).1 i - nodeMean (traj s).1))
    let e3 : ℕ → ℝ := fun s ↦ Real.sqrt (nodeNormSq (fun i ↦ (traj s).2 i - nodeMean (traj s).2))
    e1 (t + 1) ≤ (1 - α * (μ / (2 * n))) * e1 t + α * (L / Real.sqrt n) * e2 t ∧
    e2 (t + 1) ≤ σ * e2 t + α * e3 t +
      Real.sqrt (nodeNormSq (consensusPerturbation W msg (traj t).1)) ∧
    e3 (t + 1) ≤ α * (L ^ 2 * Real.sqrt n) * e1 t + (2 * L + α * L ^ 2) * e2 t +
      (σ + α * L) * e3 t +
      L * Real.sqrt (nodeNormSq (consensusPerturbation W msg (traj t).1)) +
      Real.sqrt (nodeNormSq (consensusPerturbation W msg (traj t).2)) := by
  intro traj n e1 e2 e3
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hz_sum : ∀ s : ℕ, ∑ i : V, (traj s).2 i = ∑ i : V, g i ((traj s).1 i) := fun s ↦ by
    have hinv := sum_qgtTrajectory_z_sub_grad W msg α g x₀ (fun j ↦ g j (x₀ j)) hmsg s
    rw [sub_self] at hinv
    exact sub_eq_zero.mp hinv
  have hmean_z_eq : ∀ s : ℕ, nodeMean (traj s).2 = nodeMean (fun i ↦ g i ((traj s).1 i)) :=
    fun s ↦ by simp only [nodeMean_apply, hz_sum s]
  have hmean_z_bound : Real.sqrt n * ‖nodeMean (traj t).2‖ ≤ L * Real.sqrt n * e1 t + L * e2 t :=
    sqrt_card_mul_norm_nodeMean_grad_le_on_ball hL_pos.le (fun i u v hu hv ↦ (hf i).2.2 hu hv)
      hx_star hx_ball (traj t).1 (traj t).2 hball_t (hz_sum t)
  set x_t := (traj t).1
  set z_t := (traj t).2
  set x_next := (traj (t + 1)).1
  set xm := nodeMean x_t
  have hxm_ball : xm ∈ closedBall (0 : E) R := nodeMean_closedBall_of_forall hball_t
  have hF_deriv : ∀ u : E, HasFDerivAt (fun y : E ↦ ∑ i : V, f i y)
      (innerSL ℝ (∑ i : V, g i u)) u := fun u ↦ by
    rw [map_sum]
    convert HasFDerivAt.sum fun i (_ : i ∈ (Finset.univ : Finset V)) ↦
      (hf i).2.1 u using 1
    ext v
    simp
  have hF_lip : ∀ ⦃u v : E⦄, u ∈ closedBall (0 : E) R → v ∈ closedBall (0 : E) R →
      ‖(∑ i : V, g i u) - ∑ i : V, g i v‖ ≤ (n * L) * ‖u - v‖ := fun u v hu hv ↦ by
    rw [← Finset.sum_sub_distrib]
    calc ‖∑ i : V, (g i u - g i v)‖
          ≤ ∑ i : V, ‖g i u - g i v‖ := norm_sum_le _ _
      _ ≤ ∑ _i : V, L * ‖u - v‖ := Finset.sum_le_sum fun i _ ↦ (hf i).2.2 hu hv
      _ = (n * L) * ‖u - v‖ := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
  have hαn_nonneg : 0 ≤ α / n := div_nonneg hα0.le hn_pos.le
  have hαn_quad : α / n ≤ μ / (n * L) ^ 2 := by
    rw [div_le_div_iff₀ hn_pos (sq_pos_of_pos (mul_pos hn_pos hL_pos))]
    have h1 := (le_div_iff₀ (sq_pos_of_pos (mul_pos hn_pos hL_pos))).mp hα_quad
    have hn_ge1 : (1 : ℝ) ≤ n := by
      dsimp only [n]
      exact_mod_cast Nat.succ_le_of_lt Fintype.card_pos
    have h2 : α * (n * L) ^ 2 ≤ μ := h1.trans (div_le_self hμ.le hn_ge1)
    calc α * (n * L) ^ 2 ≤ μ := h2
      _ ≤ μ * n := le_mul_of_one_le_right hμ.le hn_ge1
  have hαn_μ : (α / n) * (μ / 2) ≤ 1 := by
    have heq : (α / n) * (μ / 2) = α * ((μ / n) / 2) := by ring
    rwa [heq]
  have hcent := norm_gradStep_sub_le_on_ball (mul_pos hn_pos hL_pos) hF hF_deriv hF_lip
    hx_star hx_ball hxm_ball hαn_nonneg hαn_quad hαn_μ
  have hmean_next : nodeMean (traj (t + 1)).1 = xm - (α / n) • ∑ i : V, g i (x_t i) := by
    rw [nodeMean_apply, sum_qgtTrajectory_fst_succ W msg α g x₀ (fun j ↦ g j (x₀ j)) hmsg t,
      smul_sub, ← nodeMean_apply, smul_smul, hz_sum t, mul_comm (1 / n) α, ← div_eq_mul_one_div]
  have hsplit : nodeMean (traj (t + 1)).1 - x_star =
      ((xm - (α / n) • ∑ i : V, g i xm) - x_star) +
        (α / n) • ∑ i : V, (g i xm - g i (x_t i)) := by
    have hsum : ∑ i : V, (g i xm - g i (x_t i)) = (∑ i : V, g i xm) - ∑ i : V, g i (x_t i) := by
      rw [Finset.sum_sub_distrib]
    rw [hmean_next, hsum, smul_sub]
    abel
  have hpert_mean : ‖(α / n) • ∑ i : V, (g i xm - g i (x_t i))‖ ≤
      α * (L / Real.sqrt n) * e2 t := by
    rw [norm_smul, Real.norm_of_nonneg hαn_nonneg]
    have hsum_lip : ‖∑ i : V, (g i xm - g i (x_t i))‖ ≤ L * (Real.sqrt n * e2 t) := by
      have h1 : ‖∑ i : V, (g i xm - g i (x_t i))‖ ≤ ∑ i : V, L * ‖xm - x_t i‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
          (hf i).2.2 hxm_ball (hball_t i))
      have h2 : ∑ i : V, ‖xm - x_t i‖ ≤ Real.sqrt n * e2 t := by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V)
          (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖xm - x_t i‖)
        have hrev : ∑ i : V, ‖xm - x_t i‖ ^ 2 = e2 t ^ 2 := by
          rw [Real.sq_sqrt (nodeNormSq_nonneg _), nodeNormSq_apply]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [norm_sub_rev]
        simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          mul_one, hrev] at hcs
        have hrhs : n * e2 t ^ 2 = (Real.sqrt n * e2 t) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hn_pos.le]
        rw [hrhs] at hcs
        exact (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
          (mul_nonneg (Real.sqrt_nonneg n) (Real.sqrt_nonneg _))).mp hcs
      rw [← Finset.mul_sum] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hL_pos.le)
    calc (α / n) * ‖∑ i : V, (g i xm - g i (x_t i))‖
          ≤ (α / n) * (L * (Real.sqrt n * e2 t)) :=
            mul_le_mul_of_nonneg_left hsum_lip hαn_nonneg
      _ = α * (L / Real.sqrt n) * e2 t := by
            have hsr_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
            field_simp
            rw [Real.sq_sqrt hn_pos.le]
  have he1_step : e1 (t + 1) ≤ (1 - α * (μ / (2 * n))) * e1 t + α * (L / Real.sqrt n) * e2 t := by
    calc e1 (t + 1)
          ≤ ‖(xm - (α / n) • ∑ i : V, g i xm) - x_star‖ +
              ‖(α / n) • ∑ i : V, (g i xm - g i (x_t i))‖ := by
                simpa only [e1, hsplit] using norm_add_le _ _
      _ ≤ (1 - α * (μ / (2 * n))) * e1 t + α * (L / Real.sqrt n) * e2 t := by
            have hcent' :
                ‖(xm - (α / n) • ∑ i : V, g i xm) - x_star‖ ≤
                  (1 - α * (μ / (2 * n))) * e1 t := by
              rwa [show 1 - α / n * (μ / 2) = 1 - α * (μ / (2 * n)) by ring] at hcent
            exact add_le_add hcent' hpert_mean
  have hcons_bound : ∀ u : V → E,
      Real.sqrt (nodeNormSq (fun i ↦ consensusStepLoc W u i - nodeMean u)) ≤
        σ * Real.sqrt (nodeNormSq (fun i ↦ u i - nodeMean u)) := fun u ↦ by
    refine Real.sqrt_le_iff.mpr ⟨mul_nonneg hσ0 (Real.sqrt_nonneg _), ?_⟩
    rw [mul_pow, Real.sq_sqrt (nodeNormSq_nonneg _)]
    exact nodeNormSq_consensusStepLoc_sub_mean_le_of_scalar hscalar u
  have he2_step : e2 (t + 1) ≤
      σ * e2 t + α * e3 t + Real.sqrt (nodeNormSq (consensusPerturbation W msg x_t)) := by
    have hdecomp :
        (fun i : V ↦ (traj (t + 1)).1 i - nodeMean (traj (t + 1)).1) =
          (fun i : V ↦ consensusStepLoc W x_t i - nodeMean x_t) +
            ((-α) • (fun i : V ↦ z_t i - nodeMean z_t) + consensusPerturbation W msg x_t) := by
      ext i
      have hm : nodeMean (traj (t + 1)).1 = nodeMean x_t - α • nodeMean z_t := by
        rw [nodeMean_apply, sum_qgtTrajectory_fst_succ W msg α g x₀ (fun j ↦ g j (x₀ j)) hmsg t,
          smul_sub, smul_comm, ← nodeMean_apply, ← nodeMean_apply]
      change (traj (t + 1)).1 i - nodeMean (traj (t + 1)).1 =
        (consensusStepLoc W x_t i - nodeMean x_t) +
          (((-α) • (z_t i - nodeMean z_t)) + consensusPerturbation W msg x_t i)
      rw [hm]
      simp only [traj, qgtTrajectory_succ, qgtStepX_eq_consensusStepLoc_add, neg_smul, smul_sub]
      abel
    rw [show e2 (t + 1) = Real.sqrt (nodeNormSq (fun i ↦ (traj (t + 1)).1 i -
      nodeMean (traj (t + 1)).1)) from rfl, hdecomp]
    have htri1 := sqrt_nodeNormSq_add_le_loc (fun i ↦ consensusStepLoc W x_t i - nodeMean x_t)
      ((-α) • (fun i ↦ z_t i - nodeMean z_t) + consensusPerturbation W msg x_t)
    have htri2 := sqrt_nodeNormSq_add_le_loc
      ((-α) • (fun i ↦ z_t i - nodeMean z_t)) (consensusPerturbation W msg x_t)
    rw [sqrt_nodeNormSq_smul_loc, abs_neg, abs_of_pos hα0] at htri2
    linarith [hcons_bound x_t]
  have he3_step : e3 (t + 1) ≤
      α * (L ^ 2 * Real.sqrt n) * e1 t + (2 * L + α * L ^ 2) * e2 t + (σ + α * L) * e3 t +
        L * Real.sqrt (nodeNormSq (consensusPerturbation W msg x_t)) +
        Real.sqrt (nodeNormSq (consensusPerturbation W msg z_t)) := by
    set dg : V → E := fun i ↦ g i (x_next i) - g i (x_t i)
    have hxdiff_decomp :
        x_next - x_t =
          ((fun i : V ↦ consensusStepLoc W x_t i - nodeMean x_t) -
            (fun i : V ↦ x_t i - nodeMean x_t)) +
            ((-α) • (fun i : V ↦ z_t i - nodeMean z_t) +
              ((-α) • (fun _ : V ↦ nodeMean z_t) + consensusPerturbation W msg x_t)) := by
      ext i
      change x_next i - x_t i =
        ((consensusStepLoc W x_t i - nodeMean x_t) - (x_t i - nodeMean x_t)) +
          (((-α) • (z_t i - nodeMean z_t)) +
            (((-α) • nodeMean z_t) + consensusPerturbation W msg x_t i))
      simp only [x_next, traj, qgtTrajectory_succ, qgtStepX_eq_consensusStepLoc_add,
        neg_smul, smul_sub]
      abel
    have hxdiff_norm : Real.sqrt (nodeNormSq (x_next - x_t)) ≤
        α * L * Real.sqrt n * e1 t + (2 + α * L) * e2 t + α * e3 t +
          Real.sqrt (nodeNormSq (consensusPerturbation W msg x_t)) := by
      rw [hxdiff_decomp]
      have h1 := sqrt_nodeNormSq_add_le_loc
        ((fun i : V ↦ consensusStepLoc W x_t i - nodeMean x_t) -
          (fun i : V ↦ x_t i - nodeMean x_t))
        ((-α) • (fun i : V ↦ z_t i - nodeMean z_t) +
          ((-α) • (fun _ : V ↦ nodeMean z_t) + consensusPerturbation W msg x_t))
      have h2 := sqrt_nodeNormSq_sub_le_loc (fun i : V ↦ consensusStepLoc W x_t i - nodeMean x_t)
        (fun i : V ↦ x_t i - nodeMean x_t)
      have h3 := sqrt_nodeNormSq_add_le_loc ((-α) • (fun i : V ↦ z_t i - nodeMean z_t))
        ((-α) • (fun _ : V ↦ nodeMean z_t) + consensusPerturbation W msg x_t)
      have h4 := sqrt_nodeNormSq_add_le_loc
        ((-α) • (fun _ : V ↦ nodeMean z_t)) (consensusPerturbation W msg x_t)
      rw [sqrt_nodeNormSq_smul_loc, abs_neg, abs_of_pos hα0] at h3 h4
      have hconst_mz : Real.sqrt (nodeNormSq (fun _ : V ↦ nodeMean z_t)) =
          Real.sqrt n * ‖nodeMean z_t‖ := by
        rw [nodeNormSq_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          Real.sqrt_mul hn_pos.le, Real.sqrt_sq (norm_nonneg _)]
      have hcons_le : Real.sqrt (nodeNormSq (fun i ↦ consensusStepLoc W x_t i - nodeMean x_t)) ≤
          1 * e2 t :=
        (hcons_bound x_t).trans (mul_le_mul_of_nonneg_right hσ1.le (Real.sqrt_nonneg _))
      have hmz : α * (Real.sqrt n * ‖nodeMean z_t‖) ≤
          α * (L * Real.sqrt n * e1 t + L * e2 t) :=
        mul_le_mul_of_nonneg_left hmean_z_bound hα0.le
      rw [hconst_mz] at h4
      linarith
    have hdg_norm : Real.sqrt (nodeNormSq dg) ≤ L * Real.sqrt (nodeNormSq (x_next - x_t)) := by
      have hsq : nodeNormSq dg ≤ (L * Real.sqrt (nodeNormSq (x_next - x_t))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (nodeNormSq_nonneg _), nodeNormSq_apply, nodeNormSq_apply,
          Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) ((hf i).2.2 (hball_next i) (hball_t i)) 2
      exact Real.sqrt_le_iff.mpr ⟨mul_nonneg hL_pos.le (Real.sqrt_nonneg _), hsq⟩
    have hz_decomp :
        (fun i : V ↦ (traj (t + 1)).2 i - nodeMean (traj (t + 1)).2) =
          (fun i : V ↦ consensusStepLoc W z_t i - nodeMean z_t) +
            ((fun i : V ↦ dg i - nodeMean dg) + consensusPerturbation W msg z_t) := by
      ext i
      have hmz_next : nodeMean (traj (t + 1)).2 = nodeMean z_t + nodeMean dg := by
        rw [hmean_z_eq (t + 1), hmean_z_eq t]
        simp only [nodeMean_apply, dg, Finset.sum_sub_distrib, smul_sub]
        abel
      change (traj (t + 1)).2 i - nodeMean (traj (t + 1)).2 =
        (consensusStepLoc W z_t i - nodeMean z_t) +
          ((dg i - nodeMean dg) + consensusPerturbation W msg z_t i)
      rw [hmz_next]
      simp only [traj, qgtTrajectory_succ, qgtStepZ_eq_consensusStepLoc_add, dg, x_next]
      abel
    rw [show e3 (t + 1) = Real.sqrt (nodeNormSq (fun i ↦ (traj (t + 1)).2 i -
      nodeMean (traj (t + 1)).2)) from rfl, hz_decomp]
    have hz1 := sqrt_nodeNormSq_add_le_loc (fun i ↦ consensusStepLoc W z_t i - nodeMean z_t)
      ((fun i : V ↦ dg i - nodeMean dg) + consensusPerturbation W msg z_t)
    have hz2 := sqrt_nodeNormSq_add_le_loc (fun i ↦ dg i - nodeMean dg)
      (consensusPerturbation W msg z_t)
    have hz_proj := sqrt_nodeNormSq_sub_mean_le_loc dg
    have hcons_z := hcons_bound z_t
    have hLdx : L * Real.sqrt (nodeNormSq (x_next - x_t)) ≤
        L * (α * L * Real.sqrt n * e1 t + (2 + α * L) * e2 t + α * e3 t +
          Real.sqrt (nodeNormSq (consensusPerturbation W msg x_t))) :=
      mul_le_mul_of_nonneg_left hxdiff_norm hL_pos.le
    linarith
  exact ⟨he1_step, he2_step, he3_step⟩

/-- Coupled three-error one-step inequalities on a bounded closed ball `closedBall 0 R` when both
`x_t` and `x_{t+1}` lie inside `closedBall 0 R`. -/
theorem dgt_three_error_step_on_ball {V E : Type*} [Fintype V] [Nonempty V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) {w : ℝ} (hw0 : 0 < w) (hw2 : w * G.maxLapEigenvalue < 2)
    {L R : ℝ} (hL_pos : 0 < L) {f : V → E → ℝ} {g : V → E → E}
    (hf : ∀ i : V, HasLipschitzGradOnBall L R (f i) (g i))
    {μ : ℝ} (hμ : 0 < μ) (hF : StrongConvexOn Set.univ μ (fun u : E ↦ ∑ i : V, f i u))
    (x_star : E) (hx_star : ∑ i : V, g i x_star = 0) (hx_ball : x_star ∈ closedBall (0 : E) R)
    (msg : E → E → E)
    (hmsg : ∀ u : V → E, ∑ i : V, ∑ j : V, graphWeightMatrix G w i j • msg (u i) (u j) = 0)
    {α : ℝ} (hα0 : 0 < α)
    (hα_quad : α ≤ (μ / (Fintype.card V : ℝ)) / ((Fintype.card V : ℝ) * L) ^ 2)
    (hα_μ : α * ((μ / (Fintype.card V : ℝ)) / 2) ≤ 1)
    (x₀ : V → E) (t : ℕ)
    (hball_t : ∀ i : V, (qgtTrajectory (graphWeightMatrix G w) msg α g x₀
      (fun j ↦ g j (x₀ j)) t).1 i ∈ closedBall (0 : E) R)
    (hball_next : ∀ i : V, (qgtTrajectory (graphWeightMatrix G w) msg α g x₀
      (fun j ↦ g j (x₀ j)) (t + 1)).1 i ∈ closedBall (0 : E) R) :
    let W := graphWeightMatrix G w
    let traj := qgtTrajectory W msg α g x₀ (fun j ↦ g j (x₀ j))
    let σ : ℝ := if Fintype.card V = 1 then 0 else consensusRate G w
    let n : ℝ := (Fintype.card V : ℝ)
    let e1 : ℕ → ℝ := fun s ↦ ‖nodeMean (traj s).1 - x_star‖
    let e2 : ℕ → ℝ := fun s ↦ Real.sqrt (nodeNormSq (fun i ↦ (traj s).1 i - nodeMean (traj s).1))
    let e3 : ℕ → ℝ := fun s ↦ Real.sqrt (nodeNormSq (fun i ↦ (traj s).2 i - nodeMean (traj s).2))
    e1 (t + 1) ≤ (1 - α * (μ / (2 * n))) * e1 t + α * (L / Real.sqrt n) * e2 t ∧
    e2 (t + 1) ≤ σ * e2 t + α * e3 t +
      Real.sqrt (nodeNormSq (consensusPerturbation W msg (traj t).1)) ∧
    e3 (t + 1) ≤ α * (L ^ 2 * Real.sqrt n) * e1 t + (2 * L + α * L ^ 2) * e2 t +
      (σ + α * L) * e3 t +
      L * Real.sqrt (nodeNormSq (consensusPerturbation W msg (traj t).1)) +
      Real.sqrt (nodeNormSq (consensusPerturbation W msg (traj t).2)) :=
  dgt_three_error_step_on_ball_of_weightBalanced
    (dgt_sigma_bounds_loc G hG hw0 hw2).1 (dgt_sigma_bounds_loc G hG hw0 hw2).2
    (graphWeightMatrix_scalar_contraction G hw0.le) hL_pos hf hμ hF x_star hx_star hx_ball msg
    hmsg hα0 hα_quad hα_μ x₀ t hball_t hball_next

private lemma qgt_step_ball_bound_loc {V E : Type*} [Fintype V] [Nonempty V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W : V → V → ℝ} (hW0 : ∀ i j : V, 0 ≤ W i j) {w R L δ α : ℝ} (hw : 0 ≤ w)
    (hW_le : ∀ i j : V, W i j ≤ w) (hL : 0 ≤ L) (hδ : 0 ≤ δ) (hα : 0 ≤ α) {g : V → E → E}
    (hg : ∀ i : V, ∀ ⦃u v : E⦄, u ∈ closedBall (0 : E) R → v ∈ closedBall (0 : E) R →
      ‖g i u - g i v‖ ≤ L * ‖u - v‖)
    (x_star : E) (hx_star : ∑ i : V, g i x_star = 0) (hx_ball : x_star ∈ closedBall (0 : E) R)
    (x z : V → E) (hx : ∀ i : V, x i ∈ closedBall (0 : E) R)
    (hz : ∑ i : V, z i = ∑ i : V, g i (x i)) {msg : E → E → E}
    (hmsg : Real.sqrt (nodeNormSq (consensusPerturbation W msg x)) ≤
      2 * w * (Fintype.card V : ℝ) * δ * Real.sqrt (nodeNormSq x))
    {M1 M2 K3 : ℝ} (hM1 : ‖nodeMean x - x_star‖ ≤ M1)
    (hM2 : Real.sqrt (nodeNormSq (fun j ↦ x j - nodeMean x)) ≤ M2)
    (hE3 : Real.sqrt (nodeNormSq (fun j ↦ z j - nodeMean z)) ≤ K3 * M2) (i : V) :
    let n : ℝ := (Fintype.card V : ℝ)
    ‖qgtStepX W msg α x z i‖ ≤
      ‖x_star‖ + M1 + M2 + 2 * w * n * M2 +
        2 * w * n * δ * (Real.sqrt n * M1 + M2 + Real.sqrt n * ‖x_star‖) +
        α * (K3 * M2 + L * M1 + L / Real.sqrt n * M2) := by
  intro n
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  set e1 : ℝ := ‖nodeMean x - x_star‖
  set e2 : ℝ := Real.sqrt (nodeNormSq (fun j ↦ x j - nodeMean x))
  set e3 : ℝ := Real.sqrt (nodeNormSq (fun j ↦ z j - nodeMean z))
  have hxi : ‖x i‖ ≤ ‖x_star‖ + M1 + M2 := by
    have h1 := norm_apply_le_sqrt_nodeNormSq_loc (fun j ↦ x j - nodeMean x) i
    have h2 : ‖x i‖ ≤ ‖x i - nodeMean x‖ + ‖nodeMean x - x_star‖ + ‖x_star‖ := by
      have ha := norm_add_le (x i - nodeMean x) (nodeMean x)
      have hb := norm_add_le (nodeMean x - x_star) x_star
      rw [sub_add_cancel] at ha hb
      linarith
    linarith
  have hx_frob : Real.sqrt (nodeNormSq x) ≤ Real.sqrt n * M1 + M2 + Real.sqrt n * ‖x_star‖ := by
    have h1 := sqrt_nodeNormSq_add_le_loc (fun j : V ↦ x j - x_star) (fun _ : V ↦ x_star)
    have hconst : Real.sqrt (nodeNormSq (fun _ : V ↦ x_star)) = Real.sqrt n * ‖x_star‖ := by
      rw [nodeNormSq_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Real.sqrt_mul hn_pos.le, Real.sqrt_sq (norm_nonneg _)]
    have h2 := sqrt_nodeNormSq_sub_const_le_loc x x_star
    rw [show (fun j : V ↦ x j - x_star) + (fun _ : V ↦ x_star) = x by ext j; simp, hconst] at h1
    have hm1 : Real.sqrt n * e1 ≤ Real.sqrt n * M1 :=
      mul_le_mul_of_nonneg_left hM1 (Real.sqrt_nonneg n)
    linarith
  have hcons_step : ‖∑ j : V, W i j • (x j - x i)‖ ≤ 2 * w * n * M2 := by
    calc ‖∑ j : V, W i j • (x j - x i)‖
          ≤ ∑ j : V, ‖W i j • (x j - x i)‖ := norm_sum_le _ _
      _ = ∑ j : V, W i j * ‖x j - x i‖ := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [norm_smul, Real.norm_of_nonneg (hW0 i j)]
      _ ≤ ∑ j : V, w * (‖x j - nodeMean x‖ + ‖x i - nodeMean x‖) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hsub : ‖x j - x i‖ ≤ ‖x j - nodeMean x‖ + ‖x i - nodeMean x‖ := by
              have h := norm_sub_le (x j - nodeMean x) (x i - nodeMean x)
              simpa only [sub_sub_sub_cancel_right] using h
            exact mul_le_mul (hW_le i j) hsub (norm_nonneg _) hw
      _ ≤ ∑ _j : V, w * (M2 + M2) := by
            refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
              (add_le_add
                ((norm_apply_le_sqrt_nodeNormSq_loc (fun k ↦ x k - nodeMean x) j).trans hM2)
                ((norm_apply_le_sqrt_nodeNormSq_loc (fun k ↦ x k - nodeMean x) i).trans hM2)) hw
      _ = 2 * w * n * M2 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            change n * (w * (M2 + M2)) = _
            ring
  have hpert_step : ‖consensusPerturbation W msg x i‖ ≤
      2 * w * n * δ * (Real.sqrt n * M1 + M2 + Real.sqrt n * ‖x_star‖) := by
    have h1 := (norm_apply_le_sqrt_nodeNormSq_loc (consensusPerturbation W msg x) i).trans hmsg
    exact h1.trans (mul_le_mul_of_nonneg_left hx_frob (by positivity))
  have hmean_z : ‖nodeMean z‖ ≤ L * e1 + (L / Real.sqrt n) * e2 := by
    have hmz := sqrt_card_mul_norm_nodeMean_grad_le_on_ball hL hg hx_star hx_ball x z hx hz
    have hsr_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
    have hdiv := div_le_div_of_nonneg_right hmz hsr_pos.le
    rw [mul_div_cancel_left₀ _ hsr_pos.ne'] at hdiv
    have hrhs : (L * Real.sqrt n * e1 + L * e2) / Real.sqrt n =
        L * e1 + (L / Real.sqrt n) * e2 := by
      field_simp [hsr_pos.ne']
    rwa [hrhs] at hdiv
  have hzi : ‖z i‖ ≤ K3 * M2 + L * M1 + L / Real.sqrt n * M2 := by
    have h1 := norm_apply_le_sqrt_nodeNormSq_loc (fun j ↦ z j - nodeMean z) i
    have h2 : ‖z i‖ ≤ ‖z i - nodeMean z‖ + ‖nodeMean z‖ := by
      simpa only [sub_add_cancel] using norm_add_le (z i - nodeMean z) (nodeMean z)
    have h3 : L * e1 ≤ L * M1 := mul_le_mul_of_nonneg_left hM1 hL
    have h4 : (L / Real.sqrt n) * e2 ≤ (L / Real.sqrt n) * M2 :=
      mul_le_mul_of_nonneg_left hM2 (div_nonneg hL (Real.sqrt_nonneg n))
    linarith
  have hstep_tri : ‖qgtStepX W msg α x z i‖ ≤
      ‖x i‖ + ‖∑ j : V, W i j • (x j - x i)‖ + α * ‖z i‖ +
        ‖consensusPerturbation W msg x i‖ := by
    have hdecomp : qgtStepX W msg α x z i =
        x i + ∑ j : V, W i j • (x j - x i) - α • z i + consensusPerturbation W msg x i := by
      simp only [qgtStepX_eq_consensusStepLoc_add, consensusStepLoc]
    rw [hdecomp]
    have h1 := norm_add_le (x i + ∑ j : V, W i j • (x j - x i) - α • z i)
      (consensusPerturbation W msg x i)
    have h2 := norm_sub_le (x i + ∑ j : V, W i j • (x j - x i)) (α • z i)
    have h3 := norm_add_le (x i) (∑ j : V, W i j • (x j - x i))
    rw [norm_smul, Real.norm_of_nonneg hα] at h2
    linarith
  have hαz : α * ‖z i‖ ≤ α * (K3 * M2 + L * M1 + L / Real.sqrt n * M2) :=
    mul_le_mul_of_nonneg_left hzi hα
  linarith

private lemma dgt_ball_next_step_mem {V E : Type*} [Fintype V] [Nonempty V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W : V → V → ℝ} (hW0 : ∀ i j : V, 0 ≤ W i j) {w R_inv L δ α M1 M2 K3 : ℝ}
    (hw : 0 ≤ w) (hW_le : ∀ i j : V, W i j ≤ w) (hL : 0 ≤ L) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hα0 : 0 ≤ α)
    (hα_step : α ≤ 1 / (K3 * M2 + L * M1 + L / Real.sqrt (Fintype.card V : ℝ) * M2 + 1))
    {g : V → E → E}
    (hg : ∀ i : V, ∀ ⦃u v : E⦄, u ∈ closedBall (0 : E) R_inv → v ∈ closedBall (0 : E) R_inv →
      ‖g i u - g i v‖ ≤ L * ‖u - v‖)
    (x_star : E) (hx_star : ∑ i : V, g i x_star = 0)
    (hx_ball : x_star ∈ closedBall (0 : E) R_inv)
    (x z : V → E) (hx : ∀ i : V, x i ∈ closedBall (0 : E) R_inv)
    (hz : ∑ i : V, z i = ∑ i : V, g i (x i)) {msg : E → E → E}
    (hmsg : Real.sqrt (nodeNormSq (consensusPerturbation W msg x)) ≤
      2 * w * (Fintype.card V : ℝ) * δ * Real.sqrt (nodeNormSq x))
    (hM1 : ‖nodeMean x - x_star‖ ≤ M1)
    (hM2 : Real.sqrt (nodeNormSq (fun j ↦ x j - nodeMean x)) ≤ M2)
    (hE3 : Real.sqrt (nodeNormSq (fun j ↦ z j - nodeMean z)) ≤ K3 * M2)
    (hM1_nn : 0 ≤ M1) (hM2_nn : 0 ≤ M2) (hK3_nn : 0 ≤ K3)
    (hR_eq : R_inv = ‖x_star‖ + M1 + M2 + 2 * w * (Fintype.card V : ℝ) * M2 +
      2 * w * (Fintype.card V : ℝ) *
        (Real.sqrt (Fintype.card V : ℝ) * M1 + M2 +
          Real.sqrt (Fintype.card V : ℝ) * ‖x_star‖) + 2) (i : V) :
    qgtStepX W msg α x z i ∈ closedBall (0 : E) R_inv := by
  set n : ℝ := (Fintype.card V : ℝ)
  rw [mem_closedBall_zero_iff]
  have hqstep := qgt_step_ball_bound_loc hW0 hw hW_le hL hδ0 hα0 hg x_star hx_star hx_ball x z hx
    hz hmsg hM1 hM2 hE3 i
  have hα_bd : α * (K3 * M2 + L * M1 + L / Real.sqrt n * M2) ≤ 1 := by
    have hdenom : 0 < K3 * M2 + L * M1 + L / Real.sqrt n * M2 + 1 := by positivity
    have hm := (le_div_iff₀ hdenom).mp hα_step
    linarith
  have hδ_bd : 2 * w * n * δ * (Real.sqrt n * M1 + M2 + Real.sqrt n * ‖x_star‖) ≤
      2 * w * n * (Real.sqrt n * M1 + M2 + Real.sqrt n * ‖x_star‖) := by
    have h1 : 2 * w * n * δ ≤ 2 * w * n :=
      mul_le_of_le_one_right (by positivity) hδ1
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  linarith

private lemma dgt_ball_invariant_step_bounds {V E : Type*} [Fintype V] [Nonempty V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W : V → V → ℝ} {R_inv L μ σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1)
    (hscalar : ∀ y : V → ℝ,
      ∑ i : V, (y i + ∑ j : V, W i j * (y j - y i) - (∑ k : V, y k) / Fintype.card V) ^ 2 ≤
        σ ^ 2 * ∑ i : V, (y i - (∑ k : V, y k) / Fintype.card V) ^ 2)
    (hL_pos : 0 < L) {f : V → E → ℝ} {g : V → E → E}
    (hf : ∀ i : V, HasLipschitzGradOnBall L R_inv (f i) (g i))
    (hμ : 0 < μ) (hF : StrongConvexOn Set.univ μ (fun u : E ↦ ∑ i : V, f i u))
    (x_star : E) (hx_star : ∑ i : V, g i x_star = 0) (hx_ball : x_star ∈ closedBall (0 : E) R_inv)
    (x₀ : V → E) {diffScale stateScale α δ : ℝ} (hss : 0 ≤ stateScale)
    (hα0 : 0 < α) (hδ0 : 0 ≤ δ) {msg : E → E → E}
    (hmsg_sum : ∀ u : V → E, ∑ i : V, ∑ j : V, W i j • msg (u i) (u j) = 0)
    (hmsg_bd : ∀ u : V → E,
      Real.sqrt (nodeNormSq (consensusPerturbation W msg u)) ≤
        diffScale * δ * Real.sqrt (nodeNormSq (fun i ↦ u i - nodeMean u)) +
        stateScale * δ * Real.sqrt (nodeNormSq u))
    (t : ℕ) (hball_t : ∀ i : V,
      (qgtTrajectory W msg α g x₀ (fun j ↦ g j (x₀ j)) t).1 i ∈ closedBall (0 : E) R_inv)
    (hball_next : ∀ i : V,
      (qgtTrajectory W msg α g x₀ (fun j ↦ g j (x₀ j)) (t + 1)).1 i ∈ closedBall (0 : E) R_inv)
    (hα_quad : α ≤ (μ / (Fintype.card V : ℝ)) / ((Fintype.card V : ℝ) * L) ^ 2)
    (hα_μ : α * ((μ / (Fintype.card V : ℝ)) / 2) ≤ 1) :
    let n : ℝ := (Fintype.card V : ℝ)
    let traj := qgtTrajectory W msg α g x₀ (fun j ↦ g j (x₀ j))
    let e1 : ℕ → ℝ := fun s ↦ ‖nodeMean (traj s).1 - x_star‖
    let e2 : ℕ → ℝ := fun s ↦ Real.sqrt (nodeNormSq (fun i ↦ (traj s).1 i - nodeMean (traj s).1))
    let e3 : ℕ → ℝ := fun s ↦ Real.sqrt (nodeNormSq (fun i ↦ (traj s).2 i - nodeMean (traj s).2))
    let k20 := 2 * stateScale * Real.sqrt n
    let k21 := 2 * stateScale * Real.sqrt n
    let k22 := diffScale + 2 * stateScale
    let k30 := 2 * L * stateScale * Real.sqrt n
    let k31 := (2 * L + 1) * stateScale * Real.sqrt n * 2 + L * stateScale * Real.sqrt n
    let k32 := L * (diffScale + 2 * stateScale) + L * stateScale
    let k33 := diffScale + stateScale
    e1 (t + 1) ≤ (1 - α * (μ / (2 * n))) * e1 t + α * (L / Real.sqrt n) * e2 t ∧
    e2 (t + 1) ≤ δ * k21 * e1 t + (σ + δ * k22) * e2 t + α * e3 t + δ * k20 * ‖x_star‖ ∧
    e3 (t + 1) ≤ (α * (L ^ 2 * Real.sqrt n) + δ * k31) * e1 t +
      (2 * L + α * L ^ 2 + δ * k32) * e2 t + (σ + α * L + δ * k33) * e3 t +
      δ * k30 * ‖x_star‖ := by
  intro n traj e1 e2 e3 k20 k21 k22 k30 k31 k32 k33
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hz_sum_t : ∑ i : V, (traj t).2 i = ∑ i : V, g i ((traj t).1 i) := by
    have hinv := sum_qgtTrajectory_z_sub_grad W msg α g x₀ (fun j ↦ g j (x₀ j)) hmsg_sum t
    rw [sub_self] at hinv
    exact sub_eq_zero.mp hinv
  have h3err := dgt_three_error_step_on_ball_of_weightBalanced hσ0 hσ1 hscalar hL_pos hf hμ hF
    x_star hx_star hx_ball msg hmsg_sum hα0 hα_quad hα_μ x₀ t hball_t hball_next
  rcases h3err with ⟨he1_s, he2_s, he3_s⟩
  have hx_frob : Real.sqrt (nodeNormSq (traj t).1) ≤
      2 * Real.sqrt n * e1 t + 2 * e2 t + 2 * Real.sqrt n * ‖x_star‖ := by
    have h1 := sqrt_nodeNormSq_add_le_loc (fun j : V ↦ (traj t).1 j - x_star) (fun _ : V ↦ x_star)
    have hconst : Real.sqrt (nodeNormSq (fun _ : V ↦ x_star)) = Real.sqrt n * ‖x_star‖ := by
      rw [nodeNormSq_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Real.sqrt_mul hn_pos.le, Real.sqrt_sq (norm_nonneg _)]
    have h2 := sqrt_nodeNormSq_sub_const_le_loc (traj t).1 x_star
    rw [show (fun j : V ↦ (traj t).1 j - x_star) + (fun _ : V ↦ x_star) = (traj t).1 by
      ext j; simp, hconst] at h1
    linarith [show 0 ≤ Real.sqrt n * e1 t by positivity,
      show 0 ≤ Real.sqrt n * ‖x_star‖ by positivity, (Real.sqrt_nonneg _ : 0 ≤ e2 t)]
  have hz_frob : Real.sqrt (nodeNormSq (traj t).2) ≤
      L * Real.sqrt n * e1 t + L * e2 t + e3 t := by
    have hmean_le := sqrt_card_mul_norm_nodeMean_grad_le_on_ball hL_pos.le
      (fun j u v hu hv ↦ (hf j).2.2 hu hv) hx_star hx_ball (traj t).1 (traj t).2 hball_t hz_sum_t
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [nodeNormSq_eq_card_mul_norm_sq_add_nodeNormSq_sub_mean (traj t).2]
    have hsq_mean : n * ‖nodeMean (traj t).2‖ ^ 2 ≤ (L * Real.sqrt n * e1 t + L * e2 t) ^ 2 := by
      rw [show n * ‖nodeMean (traj t).2‖ ^ 2 = (Real.sqrt n * ‖nodeMean (traj t).2‖) ^ 2 by
        rw [mul_pow, Real.sq_sqrt hn_pos.le]]
      exact pow_le_pow_left₀ (by positivity) hmean_le 2
    change n * ‖nodeMean (traj t).2‖ ^ 2 +
        nodeNormSq (fun j ↦ (traj t).2 j - nodeMean (traj t).2) ≤
      (L * Real.sqrt n * e1 t + L * e2 t + e3 t) ^ 2
    rw [(Real.sq_sqrt (nodeNormSq_nonneg _) : e3 t ^ 2 = _).symm]
    have hnn3 : 0 ≤ (L * Real.sqrt n * e1 t + L * e2 t) * e3 t := by positivity
    nlinarith
  have hpert_x : Real.sqrt (nodeNormSq (consensusPerturbation W msg (traj t).1)) ≤
      δ * k21 * e1 t + δ * k22 * e2 t + δ * k20 * ‖x_star‖ := by
    have hp := (hmsg_bd (traj t).1).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hx_frob (mul_nonneg hss hδ0)))
    have hr : diffScale * δ * e2 t + stateScale * δ *
        (2 * Real.sqrt n * e1 t + 2 * e2 t + 2 * Real.sqrt n * ‖x_star‖) =
        δ * k21 * e1 t + δ * k22 * e2 t + δ * k20 * ‖x_star‖ := by simp only [k21, k22, k20]; ring
    exact hp.trans_eq hr
  have hpert_z : Real.sqrt (nodeNormSq (consensusPerturbation W msg (traj t).2)) ≤
      δ * (L * stateScale * Real.sqrt n) * e1 t + δ * (L * stateScale) * e2 t +
        δ * k33 * e3 t := by
    have hp := (hmsg_bd (traj t).2).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hz_frob (mul_nonneg hss hδ0)))
    have hr : diffScale * δ * e3 t + stateScale * δ * (L * Real.sqrt n * e1 t + L * e2 t + e3 t) =
        δ * (L * stateScale * Real.sqrt n) * e1 t + δ * (L * stateScale) * e2 t +
          δ * k33 * e3 t := by simp only [k33]; ring
    exact hp.trans_eq hr
  have he2_fin : e2 (t + 1) ≤
      δ * k21 * e1 t + (σ + δ * k22) * e2 t + α * e3 t + δ * k20 * ‖x_star‖ := by
    change e2 (t + 1) ≤ σ * e2 t + α * e3 t +
      Real.sqrt (nodeNormSq (consensusPerturbation W msg (traj t).1)) at he2_s
    linarith
  have he3_fin : e3 (t + 1) ≤
      (α * (L ^ 2 * Real.sqrt n) + δ * k31) * e1 t +
        (2 * L + α * L ^ 2 + δ * k32) * e2 t + (σ + α * L + δ * k33) * e3 t +
        δ * k30 * ‖x_star‖ := by
    change e3 (t + 1) ≤ α * (L ^ 2 * Real.sqrt n) * e1 t + (2 * L + α * L ^ 2) * e2 t +
      (σ + α * L) * e3 t +
      L * Real.sqrt (nodeNormSq (consensusPerturbation W msg (traj t).1)) +
      Real.sqrt (nodeNormSq (consensusPerturbation W msg (traj t).2)) at he3_s
    have hpxL := mul_le_mul_of_nonneg_left hpert_x hL_pos.le
    have _hk30_eq : L * (δ * k20 * ‖x_star‖) = δ * k30 * ‖x_star‖ := by simp only [k20, k30]; ring
    have hk31_eq : L * (δ * k21 * e1 t) + δ * (L * stateScale * Real.sqrt n) * e1 t ≤
        δ * k31 * e1 t := by
      rw [show L * (δ * k21 * e1 t) + δ * (L * stateScale * Real.sqrt n) * e1 t =
        (3 * L) * stateScale * Real.sqrt n * δ * e1 t by simp only [k21]; ring,
        show δ * k31 * e1 t = (5 * L + 2) * stateScale * Real.sqrt n * δ * e1 t by
          simp only [k31]; ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hss)
          (Real.sqrt_nonneg _)) hδ0) (norm_nonneg _)
    have _hk32_eq : L * (δ * k22 * e2 t) + δ * (L * stateScale) * e2 t = δ * k32 * e2 t := by
      simp only [k22, k32]; ring
    linarith
  exact ⟨he1_s, he2_fin, he3_fin⟩

private lemma dgt_scalar_lyapunov_row3
    {L σ a31 a32 b32 b33 k30 k31 k32 k33 M1 M2 R_x α δ e1 e2 e3 e3' : ℝ}
    (hL1 : 1 ≤ L) (hσ0 : 0 ≤ σ) (hσ1 : σ < 1)
    (ha31 : 0 ≤ a31) (ha32 : a32 = 2 * L) (hb32 : b32 = L ^ 2) (hb33 : b33 = L)
    (hk30 : 0 ≤ k30) (hk31 : 0 ≤ k31) (hk32 : 0 ≤ k32) (hk33 : 0 ≤ k33)
    (hM1 : 0 < M1) (hM2 : 1 ≤ M2) (hRx : 0 ≤ R_x) (he2 : 0 ≤ e2)
    (hα0 : 0 < α) (hδ0 : 0 ≤ δ) :
    let s := 1 - σ; let K3 := (12 * L + 4) / s; let d2_c := k31 * M1 + k30 * R_x
    let σ' := (3 + σ) / 4
    α ≤ 1 → α ≤ s / (4 * L) → α ≤ s / (8 * (a31 / K3 * M1 + 1)) → α ≤ 1 / L →
    δ ≤ 1 / (k32 + 1) → δ ≤ s / (4 * k33 + 1) → δ ≤ s / (8 * (d2_c / K3 + 1)) →
    e1 ≤ M1 → e2 ≤ M2 → e3 ≤ K3 * M2 →
    e3' ≤ (α * a31 + δ * k31) * e1 + (a32 + α * b32 + δ * k32) * e2 +
      (σ + α * b33 + δ * k33) * e3 + δ * k30 * R_x →
    e3' / K3 ≤ σ' * max e2 (e3 / K3) + (1 - σ') * M2 := by
  intro s K3 d2_c σ' _hα1 hα_4L hα_in3 hα_L hδ_32 hδ_33 hδ_in3 he1_le _he2_le _he3_le hs3
  have hs : 0 < s := sub_pos.mpr hσ1
  have hK3_ge1 : 1 ≤ K3 := (one_le_div hs).mpr (by dsimp only [s]; linarith)
  have hK3 : 0 < K3 := lt_of_lt_of_le zero_lt_one hK3_ge1
  have h1σ' : 1 - σ' = s / 4 := by simp only [σ', s]; ring
  have h1σ'_pos : 0 < 1 - σ' := by rw [h1σ']; positivity
  have hV_nn : 0 ≤ max e2 (e3 / K3) := le_trans he2 (le_max_left _ _)
  refine (div_le_iff₀ hK3).mpr ?_
  have hαL_le : α * L ≤ 1 := (le_div_iff₀ (by positivity : 0 < L)).mp hα_L
  have hαb32 : α * b32 ≤ L := by
    rw [hb32, sq]
    simpa only [mul_assoc, one_mul] using mul_le_mul_of_nonneg_right hαL_le (by positivity : 0 ≤ L)
  have hδk32 : δ * k32 ≤ 1 := by
    have hm := (le_div_iff₀ (by positivity : 0 < k32 + 1)).mp hδ_32; linarith
  have h3L_le : a32 + α * b32 + δ * k32 ≤ s / 4 * K3 := by
    have hK3s : K3 * s = 12 * L + 4 := div_mul_cancel₀ _ hs.ne'
    have _ha : a32 + α * b32 + δ * k32 ≤ 3 * L + 1 := by rw [ha32]; linarith
    linarith
  have hα4L' : α * b33 ≤ s / 4 := by
    rw [hb33]; have hm := (le_div_iff₀ (by positivity : 0 < 4 * L)).mp hα_4L; linarith
  have hδ33' : δ * k33 ≤ s / 4 := by
    have hm := (le_div_iff₀ (by positivity : 0 < 4 * k33 + 1)).mp hδ_33; linarith
  have hcoef3 : a32 + α * b32 + δ * k32 + (σ + α * b33 + δ * k33) * K3 ≤ σ' * K3 := by
    have h1 := mul_le_mul_of_nonneg_right (by linarith : σ + α * b33 + δ * k33 ≤ σ + s / 2) hK3.le
    have hs_eq : s / 4 * K3 + (σ + s / 2) * K3 = σ' * K3 := by
      rw [show σ = 1 - s by simp [s], show σ' = 1 - s / 4 by linarith [h1σ']]; ring
    linarith
  have hae1 : α * a31 * e1 ≤ α * a31 * M1 := mul_le_mul_of_nonneg_left he1_le (by positivity)
  have hde1 : δ * k31 * e1 ≤ δ * (k31 * M1) := by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left he1_le (by positivity : 0 ≤ δ * k31)
  have hα_in3' : α * a31 * M1 ≤ (s / 8) * K3 := by
    have hm := mul_le_mul_of_nonneg_right
      ((le_div_iff₀ (by positivity : 0 < 8 * (a31 / K3 * M1 + 1))).mp hα_in3) hK3.le
    have heq1 : α * (8 * (a31 / K3 * M1 + 1)) * K3 = 8 * (α * a31 * M1) + 8 * α * K3 := by
      have hk_ne : K3 ≠ 0 := hK3.ne'; field_simp
    linarith [show 0 ≤ α * K3 by positivity]
  have hδin3 : δ * d2_c ≤ (s / 8) * K3 := by
    have hm := (le_div_iff₀ (by positivity : 0 < 8 * (d2_c / K3 + 1))).mp hδ_in3
    have hd3_le : δ * (d2_c / K3) ≤ s / 8 := by
      have _h1 := mul_le_mul_of_nonneg_left (by linarith : d2_c / K3 ≤ d2_c / K3 + 1) hδ0; linarith
    have hmK := mul_le_mul_of_nonneg_right hd3_le hK3.le
    have hid : δ * (d2_c / K3) * K3 = δ * d2_c := by have hk_ne : K3 ≠ 0 := hK3.ne'; field_simp
    linarith
  have hsum_in3 : (α * a31 + δ * k31) * e1 + δ * k30 * R_x ≤ (1 - σ') * K3 * M2 := by
    have _h1 : (α * a31 + δ * k31) * e1 + δ * k30 * R_x ≤ α * a31 * M1 + δ * d2_c := by
      simp only [d2_c]; linarith
    have h2 : (s / 8) * K3 + (s / 8) * K3 = (1 - σ') * K3 := by rw [h1σ']; ring
    have h3 := mul_le_mul_of_nonneg_left hM2 (mul_nonneg h1σ'_pos.le hK3.le)
    linarith
  have he2_m : e2 ≤ max e2 (e3 / K3) := le_max_left _ _
  have he3_m : e3 ≤ K3 * max e2 (e3 / K3) := by
    linarith [(div_le_iff₀ hK3).mp (le_max_right e2 (e3 / K3)), mul_comm (max e2 (e3 / K3)) K3]
  have hmain3 : (a32 + α * b32 + δ * k32) * e2 + (σ + α * b33 + δ * k33) * e3 ≤
      ((a32 + α * b32 + δ * k32) + (σ + α * b33 + δ * k33) * K3) * max e2 (e3 / K3) := by
    have hnn2 : 0 ≤ a32 + α * b32 + δ * k32 := by rw [ha32, hb32]; positivity
    have hnn3 : 0 ≤ σ + α * b33 + δ * k33 := by rw [hb33]; positivity
    linarith [mul_le_mul_of_nonneg_left he2_m hnn2, mul_le_mul_of_nonneg_left he3_m hnn3]
  linarith [mul_le_mul_of_nonneg_right hcoef3 hV_nn]

private lemma dgt_scalar_lyapunov_U_step
    {n L σ c_μ a12 a31 a32 b32 b33 k20 k21 k22 k30 k31 k32 k33 M1 R_x α δ
     e1 e2 e3 e1' e2' e3' : ℝ}
    (hL1 : 1 ≤ L) (hσ1 : σ < 1) (hcμ : 0 < c_μ)
    (ha12 : a12 = L / Real.sqrt n) (ha31 : 0 ≤ a31) (ha32 : a32 = 2 * L)
    (hb32 : b32 = L ^ 2) (hb33 : b33 = L)
    (hk20 : 0 ≤ k20) (hk21 : 0 ≤ k21) (hk22 : 0 ≤ k22)
    (hk30 : 0 ≤ k30) (hk31 : 0 ≤ k31) (hk32 : 0 ≤ k32) (hk33 : 0 ≤ k33)
    (hM1 : 1 ≤ M1) (hRx : 0 ≤ R_x) (he1 : 0 ≤ e1) (he2 : 0 ≤ e2) (he3 : 0 ≤ e3)
    (hα0 : 0 < α) (hδ0 : 0 ≤ δ) :
    let s := 1 - σ
    let a12' := a12 + 1
    let c2 := 4 * a12' / s
    let c3 := 4 * c2 / s
    let K_u := (2 / c_μ) * (c2 * k20 + c3 * k30) + 1
    α ≤ 1 → α ≤ 1 / c_μ → α ≤ c_μ / (6 * c3 * a31 + 1) →
    α ≤ a12' / (c3 * (a32 + b32 + 1) + c2 * c_μ / 2) → α ≤ s / (4 * b33 + 2 * c_μ) →
    δ ≤ c_μ / (6 * c2 * k21 + 1) → δ ≤ c_μ / (6 * c3 * k31 + 1) →
    δ ≤ s / (4 * k22 + 1) → δ ≤ 1 / (k32 + 1) → δ ≤ s / (4 * k33 + 1) →
    δ ≤ 1 / (K_u * R_x + 1) →
    e1 + (c2 * α) * e2 + (c3 * α ^ 2) * e3 ≤ M1 →
    e1' ≤ (1 - α * c_μ) * e1 + α * a12 * e2 →
    e2' ≤ δ * k21 * e1 + (σ + δ * k22) * e2 + α * e3 + δ * k20 * R_x →
    e3' ≤ (α * a31 + δ * k31) * e1 + (a32 + α * b32 + δ * k32) * e2 +
      (σ + α * b33 + δ * k33) * e3 + δ * k30 * R_x →
    e1' + (c2 * α) * e2' + (c3 * α ^ 2) * e3' ≤ M1 := by
  intro s a12' c2 c3 K_u hα1 hα_cμ hα_31 hα_32 hα_33
    hδ_21 hδ_31 hδ_22 hδ_32 hδ_33 hδ_Ku hUt hs1 hs2 hs3
  have hs : 0 < s := sub_pos.mpr hσ1
  have ha12_nn : 0 ≤ a12 := by rw [ha12]; positivity
  have _ha12' : 0 < a12' := by dsimp only [a12']; linarith
  have hc2 : 0 < c2 := by dsimp only [c2]; positivity
  have hc3 : 0 < c3 := by dsimp only [c3]; positivity
  set u2 : ℝ := c2 * α
  set u3 : ℝ := c3 * α ^ 2
  set γ : ℝ := 1 - α * c_μ / 2
  have hγ0 : 0 < γ := by
    have hmul : α * c_μ ≤ 1 := (le_div_iff₀ hcμ).mp hα_cμ; dsimp only [γ]; linarith
  have hγ1 : γ ≤ 1 := by dsimp only [γ]; linarith [mul_pos hα0 hcμ]
  have hrow1 : 1 - α * c_μ + u2 * (δ * k21) + u3 * (α * a31 + δ * k31) ≤ γ := by
    have h1 : c2 * δ * k21 ≤ c_μ / 6 := by
      have hm := (le_div_iff₀ (by positivity : 0 < 6 * c2 * k21 + 1)).mp hδ_21
      have _heq : δ * (6 * c2 * k21 + 1) = 6 * (c2 * δ * k21) + δ := by ring
      linarith
    have h2 : c3 * α ^ 2 * a31 ≤ c_μ / 6 := by
      have hm := (le_div_iff₀ (by positivity : 0 < 6 * c3 * a31 + 1)).mp hα_31
      have _heq : α * (6 * c3 * a31 + 1) = 6 * (c3 * α * a31) + α := by ring
      have hαsq : α ^ 2 ≤ α := by rw [sq]; exact mul_le_of_le_one_right hα0.le hα1
      have hle := mul_le_mul_of_nonneg_right hαsq (by positivity : 0 ≤ c3 * a31)
      linarith [show c3 * α ^ 2 * a31 = α ^ 2 * (c3 * a31) by ring,
        show c3 * α * a31 = α * (c3 * a31) by ring]
    have h3 : c3 * α * δ * k31 ≤ c_μ / 6 := by
      have hm := (le_div_iff₀ (by positivity : 0 < 6 * c3 * k31 + 1)).mp hδ_31
      have _heq : δ * (6 * c3 * k31 + 1) = 6 * (c3 * δ * k31) + δ := by ring
      have hle : c3 * α * δ * k31 ≤ c3 * δ * k31 := by
        simpa only [mul_assoc, mul_comm α (δ * k31)] using
          mul_le_of_le_one_right (by positivity : 0 ≤ c3 * δ * k31) hα1
      linarith
    have hexp : 1 - α * c_μ + u2 * (δ * k21) + u3 * (α * a31 + δ * k31) =
        γ - α * (c_μ / 2 - c2 * δ * k21 - c3 * α ^ 2 * a31 - c3 * α * δ * k31) := by
      simp only [u2, u3, γ]; ring
    rw [hexp]
    linarith [mul_nonneg hα0.le (by linarith :
      0 ≤ c_μ / 2 - c2 * δ * k21 - c3 * α ^ 2 * a31 - c3 * α * δ * k31)]
  have hrow2 : α * a12 + u2 * (σ + δ * k22) + u3 * (a32 + α * b32 + δ * k32) ≤ γ * u2 := by
    have hcs : c2 * s = 4 * a12' := div_mul_cancel₀ _ hs.ne'
    have hk22_le : c2 * δ * k22 ≤ a12' := by
      have hm := (le_div_iff₀ (by positivity : 0 < 4 * k22 + 1)).mp hδ_22
      have hdk : δ * k22 ≤ s / 4 := by linarith
      have h1 := mul_le_mul_of_nonneg_left hdk hc2.le; linarith
    have hk32_le : δ * k32 ≤ 1 := by
      have hm := (le_div_iff₀ (by positivity : 0 < k32 + 1)).mp hδ_32; linarith
    have hα_le : α * (c3 * (a32 + b32 + 1) + c2 * c_μ / 2) ≤ a12' :=
      (le_div_iff₀ (by rw [ha32, hb32]; positivity)).mp hα_32
    have hsub32 : a32 + α * b32 + δ * k32 ≤ a32 + b32 + 1 := by
      linarith [mul_le_of_le_one_left (by rw [hb32]; positivity : 0 ≤ b32) hα1]
    have hmul32 := mul_le_mul_of_nonneg_left hsub32 (mul_nonneg hc3.le hα0.le)
    have hinner :
        a12 + c2 * δ * k22 + c3 * α * (a32 + α * b32 + δ * k32) + c2 * c_μ / 2 * α ≤ c2 * s := by
      have _hα_exp : c3 * α * (a32 + b32 + 1) + c2 * c_μ / 2 * α ≤ a12' := by linarith
      have _ha12_le : a12 ≤ a12' := by simp only [a12']; linarith
      linarith
    have hσs : σ = 1 - s := by simp [s]
    have hdiff : γ * u2 - (α * a12 + u2 * (σ + δ * k22) + u3 * (a32 + α * b32 + δ * k32)) =
        α * (c2 * s - (a12 + c2 * δ * k22 + c3 * α * (a32 + α * b32 + δ * k32) +
          c2 * c_μ / 2 * α)) := by rw [hσs]; simp only [u2, u3, γ]; ring
    linarith [mul_nonneg hα0.le (sub_nonneg.mpr hinner)]
  have hrow3 : u2 * α + u3 * (σ + α * b33 + δ * k33) ≤ γ * u3 := by
    have hcs : c3 * s = 4 * c2 := div_mul_cancel₀ _ hs.ne'
    have hk33_le : δ * k33 ≤ s / 4 := by
      have hm := (le_div_iff₀ (by positivity : 0 < 4 * k33 + 1)).mp hδ_33; linarith
    have hα33_le : α * (b33 + c_μ / 2) ≤ s / 4 := by
      have hm := (le_div_iff₀ (by rw [hb33]; positivity)).mp hα_33; linarith
    have hinner : c2 + c3 * (δ * k33) + c3 * (α * (b33 + c_μ / 2)) ≤ c3 * s := by
      linarith [mul_le_mul_of_nonneg_left hk33_le hc3.le, mul_le_mul_of_nonneg_left hα33_le hc3.le]
    have hσs : σ = 1 - s := by simp [s]
    have hdiff : γ * u3 - (u2 * α + u3 * (σ + α * b33 + δ * k33)) =
        α ^ 2 * (c3 * s - (c2 + c3 * (δ * k33) + c3 * (α * (b33 + c_μ / 2)))) := by
      rw [hσs]; simp only [u2, u3, γ]; ring
    linarith [mul_nonneg (sq_nonneg α) (sub_nonneg.mpr hinner)]
  have h2 := mul_le_mul_of_nonneg_left hs2 (by dsimp only [u2]; positivity : 0 ≤ u2)
  have h3 := mul_le_mul_of_nonneg_left hs3 (by dsimp only [u3]; positivity : 0 ≤ u3)
  have he1_m := mul_le_mul_of_nonneg_right hrow1 he1
  have he2_m := mul_le_mul_of_nonneg_right hrow2 he2
  have he3_m := mul_le_mul_of_nonneg_right hrow3 he3
  have _hU_rec :
      e1' + u2 * e2' + u3 * e3' ≤
        γ * (e1 + u2 * e2 + u3 * e3) + (u2 * k20 + u3 * k30) * δ * R_x := by
    have _hlin :
        e1' + u2 * e2' + u3 * e3' ≤
          (1 - α * c_μ + u2 * (δ * k21) + u3 * (α * a31 + δ * k31)) * e1 +
          (α * a12 + u2 * (σ + δ * k22) + u3 * (a32 + α * b32 + δ * k32)) * e2 +
          (u2 * α + u3 * (σ + α * b33 + δ * k33)) * e3 +
          (u2 * k20 + u3 * k30) * δ * R_x := by linarith
    linarith [show γ * (e1 + u2 * e2 + u3 * e3) =
      γ * e1 + (γ * u2) * e2 + (γ * u3) * e3 by ring]
  have hKu_bd : u2 * k20 + u3 * k30 ≤ α * (c2 * k20 + c3 * k30) := by
    have hαsq : α ^ 2 ≤ α := by rw [sq]; exact mul_le_of_le_one_right hα0.le hα1
    have h3k := mul_le_mul_of_nonneg_right hαsq (by positivity : 0 ≤ c3 * k30)
    simp only [u2, u3]; linarith
  have hres_bd : (u2 * k20 + u3 * k30) * δ * R_x ≤ (1 - γ) * (K_u * δ * R_x) := by
    have h1γ : 1 - γ = α * (c_μ / 2) := by simp only [γ]; ring
    have hmul := mul_le_mul_of_nonneg_right hKu_bd (mul_nonneg hδ0 hRx)
    have hid : (1 - γ) * (K_u * δ * R_x) =
        (α * (c2 * k20 + c3 * k30) + α * (c_μ / 2)) * δ * R_x := by
      rw [h1γ]; have hcμ_ne : c_μ ≠ 0 := hcμ.ne'; simp only [K_u]; field_simp
    have hnn : 0 ≤ α * (c_μ / 2) * δ * R_x := by positivity
    linarith
  have hδKu : K_u * δ * R_x ≤ M1 := by
    have hm := (le_div_iff₀ (by positivity : 0 < K_u * R_x + 1)).mp hδ_Ku
    have _h1 := mul_le_mul_of_nonneg_left (by linarith : K_u * R_x ≤ K_u * R_x + 1) hδ0
    linarith
  have hγU : γ * (e1 + u2 * e2 + u3 * e3) ≤ γ * M1 := mul_le_mul_of_nonneg_left hUt hγ0.le
  have hres2 : (1 - γ) * (K_u * δ * R_x) ≤ (1 - γ) * M1 :=
    mul_le_mul_of_nonneg_left hδKu (sub_nonneg.mpr hγ1)
  linarith

private lemma dgt_scalar_lyapunov_step_bounds
    {n L σ c_μ a12 a31 a32 b32 b33 k20 k21 k22 k30 k31 k32 k33 M1 M2 R_x α δ
     e1 e2 e3 e1' e2' e3' : ℝ}
    (hL1 : 1 ≤ L) (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) (hcμ : 0 < c_μ)
    (ha12 : a12 = L / Real.sqrt n) (ha31 : 0 ≤ a31) (ha32 : a32 = 2 * L)
    (hb32 : b32 = L ^ 2) (hb33 : b33 = L)
    (hk20 : 0 ≤ k20) (hk21 : 0 ≤ k21) (hk22 : 0 ≤ k22)
    (hk30 : 0 ≤ k30) (hk31 : 0 ≤ k31) (hk32 : 0 ≤ k32) (hk33 : 0 ≤ k33)
    (hM1 : 1 ≤ M1) (hM2 : 1 ≤ M2) (hRx : 0 ≤ R_x)
    (he1 : 0 ≤ e1) (he2 : 0 ≤ e2) (he3 : 0 ≤ e3) (hα0 : 0 < α) (hδ0 : 0 ≤ δ) :
    let s := 1 - σ; let a12' := a12 + 1; let c2 := 4 * a12' / s; let c3 := 4 * c2 / s
    let K3 := (12 * L + 4) / s; let K_u := (2 / c_μ) * (c2 * k20 + c3 * k30) + 1
    let d2_c := k21 * M1 + k20 * R_x; let d3_c := k31 * M1 + k30 * R_x
    α ≤ 1 → α ≤ 1 / c_μ → α ≤ c_μ / (6 * c3 * a31 + 1) →
    α ≤ a12' / (c3 * (a32 + b32 + 1) + c2 * c_μ / 2) → α ≤ s / (4 * b33 + 2 * c_μ) →
    α ≤ s / (4 * K3) → α ≤ s / (4 * L) → α ≤ s / (8 * (a31 / K3 * M1 + 1)) → α ≤ 1 / L →
    δ ≤ c_μ / (6 * c2 * k21 + 1) → δ ≤ c_μ / (6 * c3 * k31 + 1) → δ ≤ s / (4 * k22 + 1) →
    δ ≤ 1 / (k32 + 1) → δ ≤ s / (4 * k33 + 1) → δ ≤ 1 / (K_u * R_x + 1) →
    δ ≤ s / (8 * (d2_c + d3_c / K3 + 1)) →
    e1 + (c2 * α) * e2 + (c3 * α ^ 2) * e3 ≤ M1 → max e2 (e3 / K3) ≤ M2 →
    e1' ≤ (1 - α * c_μ) * e1 + α * a12 * e2 →
    e2' ≤ δ * k21 * e1 + (σ + δ * k22) * e2 + α * e3 + δ * k20 * R_x →
    e3' ≤ (α * a31 + δ * k31) * e1 + (a32 + α * b32 + δ * k32) * e2 +
      (σ + α * b33 + δ * k33) * e3 + δ * k30 * R_x →
    e1' + (c2 * α) * e2' + (c3 * α ^ 2) * e3' ≤ M1 ∧ max e2' (e3' / K3) ≤ M2 := by
  intro s a12' c2 c3 K3 K_u d2_c d3_c hα1 hα_cμ hα_31 hα_32 hα_33 hα_K3 hα_4L hα_in3 hα_L
    hδ_21 hδ_31 hδ_22 hδ_32 hδ_33 hδ_Ku hδ_in23 hUt hVt hs1 hs2 hs3
  have hs : 0 < s := sub_pos.mpr hσ1
  have ha12_nn : 0 ≤ a12 := by rw [ha12]; positivity
  have _ha12' : 0 < a12' := by dsimp only [a12']; linarith
  have _hc2 : 0 < c2 := by dsimp only [c2]; positivity
  have _hc3 : 0 < c3 := by dsimp only [c3]; positivity
  have hK3_ge1 : 1 ≤ K3 := (one_le_div hs).mpr (by dsimp only [s]; linarith)
  have hK3 : 0 < K3 := lt_of_lt_of_le zero_lt_one hK3_ge1
  have he1_le : e1 ≤ M1 := by
    linarith [show 0 ≤ (c2 * α) * e2 by positivity, show 0 ≤ (c3 * α ^ 2) * e3 by positivity]
  have he2_le : e2 ≤ M2 := (le_max_left _ _).trans hVt
  have he3_le : e3 ≤ K3 * M2 := by
    linarith [(div_le_iff₀ hK3).mp ((le_max_right _ _).trans hVt), mul_comm M2 K3]
  have hU_next : e1' + (c2 * α) * e2' + (c3 * α ^ 2) * e3' ≤ M1 :=
    dgt_scalar_lyapunov_U_step hL1 hσ1 hcμ ha12 ha31 ha32 hb32 hb33
      hk20 hk21 hk22 hk30 hk31 hk32 hk33 hM1 hRx he1 he2 he3 hα0 hδ0
      hα1 hα_cμ hα_31 hα_32 hα_33 hδ_21 hδ_31 hδ_22 hδ_32 hδ_33 hδ_Ku hUt hs1 hs2 hs3
  set σ' : ℝ := (3 + σ) / 4
  have h1σ' : 1 - σ' = s / 4 := by simp only [σ', s]; ring
  have h1σ'_pos : 0 < 1 - σ' := by rw [h1σ']; positivity
  have hV_nn : 0 ≤ max e2 (e3 / K3) := le_trans he2 (le_max_left _ _)
  have h2_row : e2' ≤ σ' * max e2 (e3 / K3) + (1 - σ') * M2 := by
    have hdk22 : δ * k22 ≤ s / 4 := by
      linarith [(le_div_iff₀ (by positivity : 0 < 4 * k22 + 1)).mp hδ_22]
    have hαK3 : α * K3 ≤ s / 4 := by
      linarith [(le_div_iff₀ (by positivity : 0 < 4 * K3)).mp hα_K3]
    have _hcoef2 : δ * k22 + σ + α * K3 ≤ σ' := by
      rw [show σ' = 1 - s / 4 by linarith [h1σ'], show σ = 1 - s by simp [s]]; linarith
    have hdk21 : δ * k21 * e1 ≤ δ * (k21 * M1) := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left he1_le (by positivity : 0 ≤ δ * k21)
    have hδin : δ * d2_c ≤ (1 - σ') * M2 := by
      have hm := (le_div_iff₀ (by positivity : 0 < 8 * (d2_c + d3_c / K3 + 1))).mp hδ_in23
      have hd2_le : δ * d2_c ≤ s / 4 := by
        have hd3nn : 0 ≤ d3_c / K3 := by positivity
        linarith [mul_le_mul_of_nonneg_left (by linarith : d2_c ≤ d2_c + d3_c / K3 + 1) hδ0]
      linarith [mul_le_mul_of_nonneg_left hM2 h1σ'_pos.le]
    have he2_m : e2 ≤ max e2 (e3 / K3) := le_max_left _ _
    have he3_m : e3 ≤ K3 * max e2 (e3 / K3) := by
      linarith [(div_le_iff₀ hK3).mp (le_max_right e2 (e3 / K3)), mul_comm (max e2 (e3 / K3)) K3]
    have hmain2 : δ * k21 * e1 + (σ + δ * k22) * e2 + α * e3 + δ * k20 * R_x ≤
        (σ + δ * k22 + α * K3) * max e2 (e3 / K3) + δ * d2_c := by
      have hnn2 : 0 ≤ σ + δ * k22 := by positivity
      simp only [d2_c]
      linarith [mul_le_mul_of_nonneg_left he2_m hnn2, mul_le_mul_of_nonneg_left he3_m hα0.le]
    linarith [mul_le_mul_of_nonneg_right (by linarith : σ + δ * k22 + α * K3 ≤ σ') hV_nn]
  have hδ_in3 : δ ≤ s / (8 * (d3_c / K3 + 1)) := by
    refine hδ_in23.trans (div_le_div_of_nonneg_left hs.le (by positivity) ?_)
    linarith [show 0 ≤ d2_c by positivity]
  have h3_row : e3' / K3 ≤ σ' * max e2 (e3 / K3) + (1 - σ') * M2 :=
    dgt_scalar_lyapunov_row3 hL1 hσ0 hσ1 ha31 ha32 hb32 hb33 hk30 hk31 hk32 hk33
      (lt_of_lt_of_le zero_lt_one hM1) hM2 hRx he2 hα0 hδ0
      hα1 hα_4L hα_in3 hα_L hδ_32 hδ_33 hδ_in3 he1_le he2_le he3_le hs3
  have hcomb : σ' * max e2 (e3 / K3) + (1 - σ') * M2 ≤ M2 := by
    have hσ'_nn : 0 ≤ σ' := by dsimp only [σ']; linarith
    linarith [mul_le_mul_of_nonneg_left hVt hσ'_nn]
  exact ⟨hU_next, max_le (h2_row.trans hcomb) (h3_row.trans hcomb)⟩

/-- Uniform invariant-ball theorem for locally smooth distributed gradient tracking over an
arbitrary nonnegative weight-balanced matrix `W` with entry bound `w_max > 0` and scalar consensus
contraction factor `σ ∈ [0, 1)`. -/
theorem dgt_ball_invariant_induction_of_weightBalanced {V E : Type*} [Fintype V] [Nonempty V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W : V → V → ℝ} (hW0 : ∀ i j : V, 0 ≤ W i j) {w_max σ : ℝ}
    (hw_max : 0 < w_max) (hW_le : ∀ i j : V, W i j ≤ w_max)
    (hσ0 : 0 ≤ σ) (hσ1 : σ < 1)
    (hscalar : ∀ y : V → ℝ,
      ∑ i : V, (y i + ∑ j : V, W i j * (y j - y i) - (∑ k : V, y k) / Fintype.card V) ^ 2 ≤
        σ ^ 2 * ∑ i : V, (y i - (∑ k : V, y k) / Fintype.card V) ^ 2)
    {f : V → E → ℝ} {g : V → E → E}
    (hf : ∀ R : ℝ, 0 ≤ R → ∃ L : ℝ, ∀ i : V, HasLipschitzGradOnBall L R (f i) (g i))
    {μ : ℝ} (hμ : 0 < μ) (hF : StrongConvexOn Set.univ μ (fun u : E ↦ ∑ i : V, f i u))
    (x_star : E) (hx_star : ∑ i : V, g i x_star = 0) (x₀ : V → E)
    (diffScale stateScale : ℝ) (hds : 0 ≤ diffScale) (hss : 0 ≤ stateScale) :
    ∃ R_inv ≥ 0, ∃ L : ℝ, μ / (Fintype.card V : ℝ) ≤ L ∧ 1 ≤ L ∧
      (∀ i : V, HasLipschitzGradOnBall L R_inv (f i) (g i)) ∧
      x_star ∈ closedBall (0 : E) R_inv ∧
      ∃ α_max > 0, ∃ δ_max > 0,
        ∀ {α δ : ℝ} {msg : E → E → E}, 0 < α → α ≤ α_max → 0 ≤ δ → δ ≤ δ_max →
          (∀ u : V → E, ∑ i : V, ∑ j : V, W i j • msg (u i) (u j) = 0) →
          (∀ u : V → E,
            Real.sqrt (nodeNormSq (consensusPerturbation W msg u)) ≤
              diffScale * δ * Real.sqrt (nodeNormSq (fun i ↦ u i - nodeMean u)) +
              stateScale * δ * Real.sqrt (nodeNormSq u)) →
          (∀ u : V → E,
            Real.sqrt (nodeNormSq (consensusPerturbation W msg u)) ≤
              2 * w_max * (Fintype.card V : ℝ) * δ * Real.sqrt (nodeNormSq u)) →
          ∀ t : ℕ, ∀ i : V,
            (qgtTrajectory W msg α g x₀ (fun j ↦ g j (x₀ j)) t).1 i ∈
              closedBall (0 : E) R_inv := by
  set n : ℝ := (Fintype.card V : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  set e1₀ : ℝ := ‖nodeMean x₀ - x_star‖
  set e2₀ : ℝ := Real.sqrt (nodeNormSq (fun i ↦ x₀ i - nodeMean x₀))
  set e3₀ : ℝ := Real.sqrt (nodeNormSq (fun i ↦ g i (x₀ i) - nodeMean (fun j ↦ g j (x₀ j))))
  set M1 : ℝ := e1₀ + e2₀ + e3₀ + 2
  set M2 : ℝ := max e2₀ e3₀ + 2
  have hM1_pos : 0 < M1 := by positivity
  have hM2_ge1 : 1 ≤ M2 := by
    dsimp only [M2]
    linarith [le_max_left e2₀ e3₀, Real.sqrt_nonneg (nodeNormSq (fun i ↦ x₀ i - nodeMean x₀))]
  have hM2_pos : 0 < M2 := lt_of_lt_of_le zero_lt_one hM2_ge1
  set R_inv : ℝ := ‖x_star‖ + M1 + M2 + 2 * w_max * n * M2 +
    2 * w_max * n * (Real.sqrt n * M1 + M2 + Real.sqrt n * ‖x_star‖) + 2
  have hR_nn : 0 ≤ R_inv := by positivity
  obtain ⟨L_raw, hL_raw⟩ := hf R_inv hR_nn
  set L : ℝ := max L_raw (max (μ / n) 1)
  have hL_ge_raw : L_raw ≤ L := le_max_left _ _
  have hL_ge_μn : μ / n ≤ L := (le_max_left (μ / n) 1).trans (le_max_right _ _)
  have hL_ge_one : 1 ≤ L := (le_max_right (μ / n) 1).trans (le_max_right _ _)
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL_ge_one
  have hfL : ∀ i : V, HasLipschitzGradOnBall L R_inv (f i) (g i) :=
    fun i ↦ (hL_raw i).mono hL_ge_raw le_rfl
  have hx_ball : x_star ∈ closedBall (0 : E) R_inv := by
    rw [mem_closedBall_zero_iff]
    linarith [show 0 ≤ M1 + M2 + 2 * w_max * n * M2 +
      2 * w_max * n * (Real.sqrt n * M1 + M2 + Real.sqrt n * ‖x_star‖) + 2 by positivity]
  set s : ℝ := 1 - σ
  have hs : 0 < s := sub_pos.mpr hσ1
  set c_μ : ℝ := μ / (2 * n)
  have hcμ : 0 < c_μ := div_pos hμ (mul_pos two_pos hn_pos)
  set a12 : ℝ := L / Real.sqrt n
  set a12' : ℝ := a12 + 1
  have _ha12' : 0 < a12' := by positivity
  set c2 : ℝ := 4 * a12' / s
  have hc2 : 0 < c2 := by positivity
  set c3 : ℝ := 4 * c2 / s
  have hc3 : 0 < c3 := by positivity
  set a31 : ℝ := L ^ 2 * Real.sqrt n
  set a32 : ℝ := 2 * L
  set b32 : ℝ := L ^ 2
  set b33 : ℝ := L
  set K3 : ℝ := (12 * L + 4) / s
  have hK3_ge_one : 1 ≤ K3 := by
    have hs1 : s ≤ 1 := by simp only [s]; linarith
    exact (one_le_div hs).mpr (hs1.trans (by linarith : 1 ≤ 12 * L + 4))
  have hK3_pos : 0 < K3 := lt_of_lt_of_le zero_lt_one hK3_ge_one
  set k20 : ℝ := 2 * stateScale * Real.sqrt n
  set k21 : ℝ := 2 * stateScale * Real.sqrt n
  set k22 : ℝ := diffScale + 2 * stateScale
  set k30 : ℝ := 2 * L * stateScale * Real.sqrt n
  set k31 : ℝ := (2 * L + 1) * stateScale * Real.sqrt n * 2 + L * stateScale * Real.sqrt n
  set k32 : ℝ := L * (diffScale + 2 * stateScale) + L * stateScale
  set k33 : ℝ := diffScale + stateScale
  set α_max : ℝ := min 1 (min (1 / c_μ) (min (c_μ / (6 * c3 * a31 + 1))
    (min (a12' / (c3 * (a32 + b32 + 1) + c2 * c_μ / 2)) (min (s / (4 * b33 + 2 * c_μ))
    (min (1 / (c2 + 1)) (min (1 / (c3 + 1)) (min ((μ / n) / (n * L) ^ 2) (min (1 / L)
    (min (s / (4 * K3)) (min (s / (4 * L)) (min (s / (8 * (a31 / K3 * M1 + 1)))
    (1 / (K3 * M2 + L * M1 + L / Real.sqrt n * M2 + 1)))))))))))))
  set K_u : ℝ := (2 / c_μ) * (c2 * k20 + c3 * k30) + 1
  set d2_c : ℝ := k21 * M1 + k20 * ‖x_star‖
  set d3_c : ℝ := k31 * M1 + k30 * ‖x_star‖
  set δ_max : ℝ := min 1 (min (c_μ / (6 * c2 * k21 + 1)) (min (c_μ / (6 * c3 * k31 + 1))
    (min (s / (4 * k22 + 1)) (min (1 / (k32 + 1)) (min (s / (4 * k33 + 1))
    (min (1 / (K_u * ‖x_star‖ + 1)) (s / (8 * (d2_c + d3_c / K3 + 1)))))))))
  refine ⟨R_inv, hR_nn, L, hL_ge_μn, hL_ge_one, hfL, hx_ball, α_max, by positivity, δ_max,
    by positivity, ?_⟩
  intro α δ msg hα0 hα_max hδ0 hδ_max hmsg_sum hmsg_bd hmsg_ball
  dsimp only [α_max] at hα_max; simp only [le_min_iff] at hα_max
  obtain ⟨hα1, hα_cμ, hα_31, hα_32, hα_33, hα_c2, hα_c3, hα_quad, hα_L, hα_K3, hα_4L, hα_in3,
    hα_step⟩ := hα_max
  dsimp only [δ_max] at hδ_max; simp only [le_min_iff] at hδ_max
  obtain ⟨hδ1, hδ_21, hδ_31, hδ_22, hδ_32, hδ_33, hδ_Ku, hδ_in23⟩ := hδ_max
  set traj := qgtTrajectory W msg α g x₀ (fun j ↦ g j (x₀ j))
  set e1 : ℕ → ℝ := fun t ↦ ‖nodeMean (traj t).1 - x_star‖
  set e2 : ℕ → ℝ := fun t ↦ Real.sqrt (nodeNormSq (fun i ↦ (traj t).1 i - nodeMean (traj t).1))
  set e3 : ℕ → ℝ := fun t ↦ Real.sqrt (nodeNormSq (fun i ↦ (traj t).2 i - nodeMean (traj t).2))
  set u2 : ℝ := c2 * α
  set u3 : ℝ := c3 * α ^ 2
  set U : ℕ → ℝ := fun t ↦ e1 t + u2 * e2 t + u3 * e3 t
  set V23 : ℕ → ℝ := fun t ↦ max (e2 t) (e3 t / K3)
  have hα_μ2 : α * ((μ / n) / 2) ≤ 1 := by
    rw [show (μ / n) / 2 = c_μ by simp only [c_μ]; ring]
    exact (le_div_iff₀ hcμ).mp hα_cμ
  have hU0 : U 0 ≤ M1 := by
    have hu2_le : u2 ≤ 1 := by
      have hm := (le_div_iff₀ (by positivity : 0 < c2 + 1)).mp hα_c2
      have _heq : α * (c2 + 1) = u2 + α := by simp only [u2]; ring
      linarith
    have hu3_le : u3 ≤ 1 := by
      have hm := (le_div_iff₀ (by positivity : 0 < c3 + 1)).mp hα_c3
      have h1 : c3 * α ≤ 1 := by
        have _heq : α * (c3 + 1) = c3 * α + α := by ring
        linarith
      calc u3 = (c3 * α) * α := by simp only [u3]; ring
        _ ≤ 1 * 1 := mul_le_mul h1 hα1 hα0.le zero_le_one
        _ = 1 := one_mul 1
    have h2_le : u2 * e2 0 ≤ e2 0 := mul_le_of_le_one_left (Real.sqrt_nonneg _) hu2_le
    have h3_le : u3 * e3 0 ≤ e3 0 := mul_le_of_le_one_left (Real.sqrt_nonneg _) hu3_le
    change e1₀ + u2 * e2₀ + u3 * e3₀ ≤ e1₀ + e2₀ + e3₀ + 2
    change u2 * e2₀ ≤ e2₀ at h2_le; change u3 * e3₀ ≤ e3₀ at h3_le; linarith
  have hV23_0 : V23 0 ≤ M2 := by
    have h2 : e2 0 ≤ M2 := (le_max_left e2₀ e3₀).trans (by simp only [M2]; linarith)
    have h3 : e3 0 / K3 ≤ M2 := (div_le_self (Real.sqrt_nonneg _) hK3_ge_one).trans
      ((le_max_right e2₀ e3₀).trans (by simp only [M2]; linarith))
    exact max_le h2 h3
  have hx0_ball : ∀ i : V, (traj 0).1 i ∈ closedBall (0 : E) R_inv := fun i ↦ by
    rw [mem_closedBall_zero_iff]
    have htri : ‖x₀ i‖ ≤ ‖x_star‖ + e1₀ + e2₀ := by
      have h1 := norm_apply_le_sqrt_nodeNormSq_loc (fun j ↦ x₀ j - nodeMean x₀) i
      have h2 := norm_add_le (x₀ i - nodeMean x₀) (nodeMean x₀)
      have h3 := norm_add_le (nodeMean x₀ - x_star) x_star
      rw [sub_add_cancel] at h2 h3; linarith
    have hle : ‖x_star‖ + e1₀ + e2₀ ≤ R_inv := by
      have hnn : 0 ≤ 2 * w_max * n * M2 +
          2 * w_max * n * (Real.sqrt n * M1 + M2 + Real.sqrt n * ‖x_star‖) + 2 := by positivity
      have hm1 : e1₀ ≤ M1 := by
        dsimp only [M1]; linarith [Real.sqrt_nonneg (nodeNormSq (fun i ↦ x₀ i - nodeMean x₀)),
          Real.sqrt_nonneg (nodeNormSq (fun i ↦ g i (x₀ i) - nodeMean (fun j ↦ g j (x₀ j))))]
      have hm2 : e2₀ ≤ M2 := by dsimp only [M2]; linarith [le_max_left e2₀ e3₀]
      dsimp only [R_inv]; linarith
    exact htri.trans hle
  have hstep_ind : ∀ t : ℕ,
      (∀ i : V, (traj t).1 i ∈ closedBall (0 : E) R_inv) → U t ≤ M1 → V23 t ≤ M2 →
      (∀ i : V, (traj (t + 1)).1 i ∈ closedBall (0 : E) R_inv) ∧
        U (t + 1) ≤ M1 ∧ V23 (t + 1) ≤ M2 := by
    intro t hball_t hUt hVt
    have he1_le : e1 t ≤ M1 := by
      have hnn1 : 0 ≤ u2 * e2 t := mul_nonneg (mul_nonneg hc2.le hα0.le) (Real.sqrt_nonneg _)
      have hnn2 : 0 ≤ u3 * e3 t := mul_nonneg (mul_nonneg hc3.le (sq_nonneg α)) (Real.sqrt_nonneg _)
      dsimp only [U] at hUt; linarith
    have he2_le : e2 t ≤ M2 := (le_max_left _ _).trans hVt
    have he3_le : e3 t ≤ K3 * M2 := by
      have hm := (div_le_iff₀ hK3_pos).mp ((le_max_right _ _).trans hVt)
      linarith [mul_comm M2 K3]
    have hz_sum_t : ∑ i : V, (traj t).2 i = ∑ i : V, g i ((traj t).1 i) := by
      have hinv := sum_qgtTrajectory_z_sub_grad W msg α g x₀ (fun j ↦ g j (x₀ j)) hmsg_sum t
      rw [sub_self] at hinv; exact sub_eq_zero.mp hinv
    have hball_next : ∀ i : V, (traj (t + 1)).1 i ∈ closedBall (0 : E) R_inv := fun i ↦
      dgt_ball_next_step_mem hW0 hw_max.le hW_le hL_pos.le hδ0 hδ1 hα0.le hα_step
        (fun j u v hu hv ↦ (hfL j).2.2 hu hv) x_star hx_star hx_ball (traj t).1 (traj t).2
        hball_t hz_sum_t (hmsg_ball (traj t).1) he1_le he2_le he3_le hM1_pos.le hM2_pos.le
        hK3_pos.le rfl i
    obtain ⟨he1_s, he2_fin, he3_fin⟩ :=
      dgt_ball_invariant_step_bounds hσ0 hσ1 hscalar hL_pos hfL hμ hF x_star hx_star hx_ball
        x₀ hss hα0 hδ0 hmsg_sum hmsg_bd t hball_t hball_next hα_quad hα_μ2
    have hM1_ge1 : 1 ≤ M1 := by
      dsimp only [M1]; linarith [norm_nonneg (nodeMean x₀ - x_star),
        Real.sqrt_nonneg (nodeNormSq (fun i ↦ x₀ i - nodeMean x₀)),
        Real.sqrt_nonneg (nodeNormSq (fun i ↦ g i (x₀ i) - nodeMean (fun j ↦ g j (x₀ j))))]
    have hscal := dgt_scalar_lyapunov_step_bounds hL_ge_one hσ0 hσ1 hcμ rfl
      (by positivity) rfl rfl rfl (by positivity) (by positivity) (by positivity) (by positivity)
      (by positivity) (by positivity) (by positivity) hM1_ge1 hM2_ge1 (norm_nonneg x_star)
      (norm_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hα0 hδ0
      hα1 hα_cμ hα_31 hα_32 hα_33 hα_K3 hα_4L hα_in3 hα_L
      hδ_21 hδ_31 hδ_22 hδ_32 hδ_33 hδ_Ku hδ_in23 hUt hVt he1_s he2_fin he3_fin
    exact ⟨hball_next, hscal.1, hscal.2⟩
  have hind : ∀ t : ℕ,
      (∀ i : V, (traj t).1 i ∈ closedBall (0 : E) R_inv) ∧ U t ≤ M1 ∧ V23 t ≤ M2 := by
    intro t; induction t with
    | zero => exact ⟨hx0_ball, hU0, hV23_0⟩
    | succ t ih => exact hstep_ind t ih.1 ih.2.1 ih.2.2
  exact fun t ↦ (hind t).1

/-- Uniform invariant-ball theorem for locally smooth distributed gradient tracking: given a
connected graph `G`, `μ`-strongly convex sum `∑ i, f i` with minimizer `x_star`, and local
gradients `g i` that are Lipschitz on every closed ball `closedBall 0 R`, every initial state `x₀`
admits a radius `R_inv ≥ 0`, ball Lipschitz constant `L ≥ max (μ / |V|) 1`, and uniform thresholds
`α_max, δ_max > 0` keeping all `qgtTrajectory` iterates inside `closedBall (0 : E) R_inv`. -/
theorem dgt_ball_invariant_induction {V E : Type*} [Fintype V] [Nonempty V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) {w : ℝ} (hw0 : 0 < w) (hw2 : w * G.maxLapEigenvalue < 2)
    {f : V → E → ℝ} {g : V → E → E}
    (hf : ∀ R : ℝ, 0 ≤ R → ∃ L : ℝ, ∀ i : V, HasLipschitzGradOnBall L R (f i) (g i))
    {μ : ℝ} (hμ : 0 < μ) (hF : StrongConvexOn Set.univ μ (fun u : E ↦ ∑ i : V, f i u))
    (x_star : E) (hx_star : ∑ i : V, g i x_star = 0) (x₀ : V → E)
    (diffScale stateScale : ℝ) (hds : 0 ≤ diffScale) (hss : 0 ≤ stateScale) :
    ∃ R_inv ≥ 0, ∃ L : ℝ, μ / (Fintype.card V : ℝ) ≤ L ∧ 1 ≤ L ∧
      (∀ i : V, HasLipschitzGradOnBall L R_inv (f i) (g i)) ∧
      x_star ∈ closedBall (0 : E) R_inv ∧
      ∃ α_max > 0, ∃ δ_max > 0,
        ∀ {α δ : ℝ} {msg : E → E → E}, 0 < α → α ≤ α_max → 0 ≤ δ → δ ≤ δ_max →
          (∀ u : V → E, ∑ i : V, ∑ j : V, graphWeightMatrix G w i j • msg (u i) (u j) = 0) →
          (∀ u : V → E,
            Real.sqrt (nodeNormSq (consensusPerturbation (graphWeightMatrix G w) msg u)) ≤
              diffScale * δ * Real.sqrt (nodeNormSq (fun i ↦ u i - nodeMean u)) +
              stateScale * δ * Real.sqrt (nodeNormSq u)) →
          (∀ u : V → E,
            Real.sqrt (nodeNormSq (consensusPerturbation (graphWeightMatrix G w) msg u)) ≤
              2 * w * (Fintype.card V : ℝ) * δ * Real.sqrt (nodeNormSq u)) →
          ∀ t : ℕ, ∀ i : V,
            (qgtTrajectory (graphWeightMatrix G w) msg α g x₀ (fun j ↦ g j (x₀ j)) t).1 i ∈
              closedBall (0 : E) R_inv :=
  dgt_ball_invariant_induction_of_weightBalanced
    (isWeightBalanced_graphWeightMatrix G hw0.le).1 hw0
    (fun i j ↦ by rw [graphWeightMatrix_apply]; split_ifs <;> [exact le_rfl; exact hw0.le])
    (dgt_sigma_bounds_loc G hG hw0 hw2).1 (dgt_sigma_bounds_loc G hG hw0 hw2).2
    (graphWeightMatrix_scalar_contraction G hw0.le) hf hμ hF x_star hx_star x₀
    diffScale stateScale hds hss

end BallHelpers

end PaperLib.Optimization.DistributedGradientTracking
