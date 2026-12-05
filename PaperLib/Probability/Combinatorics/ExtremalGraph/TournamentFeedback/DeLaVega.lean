/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Combinatorics.ExtremalGraph.TournamentFeedback.Partition
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# De La Vega's Theorem on Consistent Arcs in Random Tournaments

This module formalizes (under standard Lean axioms) W. Fernandez de la Vega's hierarchical
concentration theorem for the maximum forward-arc count `Digraph.maxForwardArcCount` and feedback
arc number `Digraph.feedbackArcNumber` of a uniform random tournament on a finite vertex type `V`
under `Digraph.uniformTournamentMeasure`:

1. **Finite-`n` hierarchical upper-tail bound**:
   `PaperLib.Digraph.uniformTournamentMeasure_real_maxForwardArcCount_gt_le` combines the
   pair-indicator Hoeffding inequality and hierarchical base-`r` quantile partitioning from
   `PaperLib.Probability.Combinatorics.ExtremalGraph.TournamentFeedback.Partition` via a union
   bound over admissible level-`j` labelings.
2. **Series bounds and `r = 4` specialization**:
   `PaperLib.Digraph.deLaVegaSeries` and `PaperLib.Digraph.deLaVegaConst` are shown convergent for
   every `r ≥ 2`, with elementary telescoping bound `deLaVegaSeries 4 ≤ 3 / 2` and
   `deLaVegaConst 4 < 1.73`.
3. **General `r`-ary asymptotics and De La Vega's theorem**:
   `PaperLib.Digraph.exists_forall_uniformTournamentMeasure_real_maxForwardArcCount_le` and
   `PaperLib.Digraph.tendsto_uniformTournamentMeasure_real_maxForwardArcCount_le` prove
   asymptotic probability `1` above `(n.choose 2) / 2 + C * n ^ (3 / 2)` for every
   `C > deLaVegaConst r`, specializing at `r = 4` and `C = 1.73` to De La Vega's theorem
   (`PaperLib.Digraph.deLaVega_maxForwardArcCount`, `PaperLib.Digraph.deLaVega_feedbackArcNumber`,
   and their `Fin n` `Filter.Tendsto` forms).
4. **Three-vertex evaluations**:
   exact values and distribution on `Fin 3` verifying non-vacuity and exact probabilities `1 / 4`
   and `3 / 4`.

## Main definitions

- `PaperLib.Digraph.hierVarianceBound`
- `PaperLib.Digraph.deLaVegaSeries`
- `PaperLib.Digraph.deLaVegaConst`

## Main results

- `PaperLib.Digraph.uniformTournamentMeasure_real_maxForwardArcCount_gt_le`: finite-`n` union
  bound over hierarchical quantile labelings.
- `PaperLib.Digraph.summable_deLaVegaSeries`, `PaperLib.Digraph.deLaVegaSeries_pos`,
  `PaperLib.Digraph.deLaVegaSeries_four_le`, `PaperLib.Digraph.deLaVegaConst_pos`,
  `PaperLib.Digraph.deLaVegaConst_four_lt`: convergence and `r = 4` constant estimate.
- `PaperLib.Digraph.exists_forall_uniformTournamentMeasure_real_maxForwardArcCount_le`,
  `PaperLib.Digraph.tendsto_uniformTournamentMeasure_real_maxForwardArcCount_le`: general
  `r`-ary hierarchical concentration theorem.
- `PaperLib.Digraph.deLaVega_maxForwardArcCount`,
  `PaperLib.Digraph.deLaVega_feedbackArcNumber`,
  `PaperLib.Digraph.tendsto_deLaVega_maxForwardArcCount`,
  `PaperLib.Digraph.tendsto_deLaVega_feedbackArcNumber`: De La Vega's `1.73 * n ^ (3 / 2)`
  theorem and its feedback-arc dual.
- `PaperLib.Digraph.fin_three_ofLinearOrder_feedback`,
  `PaperLib.Digraph.fin_three_cycTournament_feedback`,
  `PaperLib.Digraph.uniformTournamentMeasure_real_fin_three_maxForwardArcCount_eq_two`,
  `PaperLib.Digraph.uniformTournamentMeasure_real_fin_three_maxForwardArcCount_eq_three`,
  `PaperLib.Digraph.uniformTournamentMeasure_real_fin_three_deLaVega`:
  three-vertex distribution and non-vacuity evaluations.

## References

- W. Fernandez de la Vega, *On the maximum cardinality of a consistent set of arcs in a random
  tournament*, Journal of Combinatorial Theory, Series B 35(3) (1983), 328–332,
  `doi:10.1016/0095-8956(83)90060-6`.
- Noga Alon and Joel H. Spencer, *The Probabilistic Method*, 2nd ed., John Wiley & Sons (2000),
  `doi:10.1002/0471722154`.
- John W. Moon, *Topics on Tournaments*, Holt, Rinehart and Winston (1968).
- Pierre Charbit, Stéphan Thomassé, and Anders Yeo, *The Minimum Feedback Arc Set Problem is
  NP-Hard for Tournaments*, Combinatorics, Probability and Computing 16 (2007), no. 1, 1–4,
  `doi:10.1017/s0963548306007887`.

## Tags

random tournament, De La Vega theorem, feedback arc number, consistent arcs
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Finset Topology
open Digraph (uniformTournamentMeasure uniformTournamentMeasure_real_singleton_of_isTournament
  cycTournamentFinThree cycTournamentFinThree_adj isTournament_cycTournamentFinThree
  isTrans_ofLinearOrder ofLinearOrder isTournament_ofLinearOrder
  feedbackArcNumber_cycle_fin_three maxForwardArcCount_cycle_fin_three isAcyclic_iff)

namespace PaperLib

namespace Digraph

/-! ### 1. Finite-`n` Hierarchical Tail Inequality -/

section FiniteTail

/-- The upper bound `M_j^* = ((r - 1) / 2) * (n ^ 2 / r ^ j) + n / 2` on the cardinality of
level-`j` between-block pair sets. -/
@[expose]
noncomputable def hierVarianceBound (r n j : ℕ) : ℝ :=
  ((r : ℝ) - 1) / 2 * ((n : ℝ) ^ 2 / (r : ℝ) ^ j) + (n : ℝ) / 2

/-- Definitional unfolding of `PaperLib.Digraph.hierVarianceBound`. -/
lemma hierVarianceBound_def (r n j : ℕ) :
    hierVarianceBound r n j = ((r : ℝ) - 1) / 2 * ((n : ℝ) ^ 2 / (r : ℝ) ^ j) + (n : ℝ) / 2 :=
  rfl

/-- At `n = 0`, `hierVarianceBound r 0 j = 0`. -/
@[simp] theorem hierVarianceBound_zero_n (r j : ℕ) : hierVarianceBound r 0 j = 0 := by
  simp [hierVarianceBound_def]

/-- Positivity of `hierVarianceBound r n j` for `r ≥ 1` and `n ≥ 1`. -/
theorem hierVarianceBound_pos {r n : ℕ} (hr : 1 ≤ r) (hn : 0 < n) (j : ℕ) :
    0 < hierVarianceBound r n j := by
  rw [hierVarianceBound_def]
  have hr1 : (0 : ℝ) ≤ (r : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hr)
  have hterm : 0 ≤ ((r : ℝ) - 1) / 2 * ((n : ℝ) ^ 2 / (r : ℝ) ^ j) := by positivity
  have hn' : (0 : ℝ) < (n : ℝ) / 2 := half_pos (Nat.cast_pos.mpr hn)
  linarith

/-- **Finite-`n` hierarchical upper-tail inequality for `maxForwardArcCount`**: for any finite
vertex type `V` with `n = |V| ≥ 1`, `r ≥ 2`, `L ≥ 1`, and `t_j ≥ 0` (`1 ≤ j ≤ L`),
`ℙ(α_fwd(D) > n.choose 2 / 2 + n ^ 2 / (4 * r ^ L) + ∑ j, t j) ≤`
`∑ j, r ^ (j * n) * exp(-2 * t_j ^ 2 / M_j^*)`. -/
theorem uniformTournamentMeasure_real_maxForwardArcCount_gt_le
    {V : Type*} [Fintype V]
    {r L : ℕ} (hr : 2 ≤ r) (hL : 1 ≤ L) {t : ℕ → ℝ} (ht : ∀ j ∈ Finset.Icc 1 L, 0 ≤ t j) :
    (uniformTournamentMeasure V).real
        {D : Digraph V | ((Fintype.card V).choose 2 : ℝ) / 2 +
          (Fintype.card V : ℝ) ^ 2 / (4 * (r : ℝ) ^ L) + ∑ j ∈ Finset.Icc 1 L, t j <
          (D.maxForwardArcCount : ℝ)} ≤
      ∑ j ∈ Finset.Icc 1 L,
        (r : ℝ) ^ (j * Fintype.card V) *
          Real.exp (-2 * (t j) ^ 2 / hierVarianceBound r (Fintype.card V) j) := by
  classical
  let n := Fintype.card V
  let Φ (j : ℕ) : Finset (V → Fin (r ^ j)) := Finset.univ.filter fun φ ↦
    ((betweenBlockPairs r (fun v ↦ (φ v : ℕ))).ncard : ℝ) ≤ hierVarianceBound r n j
  let bad (j : ℕ) (φ : V → Fin (r ^ j)) : Set (Digraph V) :=
    {D : Digraph V |
      ((betweenBlockPairs r (fun v ↦ (φ v : ℕ))).ncard : ℝ) / 2 + t j <
        ((D.arcSet ∩ betweenBlockPairs r (fun v ↦ (φ v : ℕ))).ncard : ℝ)}
  let E : Set (Digraph V) :=
    {D : Digraph V | (n.choose 2 : ℝ) / 2 + (n : ℝ) ^ 2 / (4 * (r : ℝ) ^ L) +
      ∑ j ∈ Finset.Icc 1 L, t j < (D.maxForwardArcCount : ℝ)}
  have h_sub : E ⊆ ⋃ j ∈ Finset.Icc 1 L, ⋃ φ ∈ Φ j, bad j φ := by
    intro D hD
    obtain ⟨σ, hσ⟩ := D.exists_equiv_fin_forwardArcCount_eq_maxForwardArcCount
    let φ (j : ℕ) : V → Fin (r ^ j) := fun v ↦
      ⟨quantileBucket n (r ^ j) (σ v), quantileBucket_lt (σ v).isLt (pow_pos (by omega) j)⟩
    have hφ_mem : ∀ j ∈ Finset.Icc 1 L, φ j ∈ Φ j := fun j hj ↦ by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hcard := (ncard_betweenBlockPairs_le (V := V) hr (Finset.mem_Icc.mp hj).1 σ).2
      simpa [n, hierVarianceBound_def, φ] using hcard
    by_contra hnot
    simp only [Set.mem_iUnion, exists_prop, not_exists, not_and] at hnot
    have h_bad_j : ∀ j ∈ Finset.Icc 1 L,
        ((D.arcSet ∩ betweenBlockPairs r (fun v ↦ quantileBucket n (r ^ j) (σ v))).ncard : ℝ) ≤
          ((betweenBlockPairs r (fun v ↦ quantileBucket n (r ^ j) (σ v))).ncard : ℝ) / 2 +
            t j := fun j hj ↦ by
      have hnb := hnot j hj (φ j) (hφ_mem j hj)
      simp only [bad, Set.mem_ofPred_eq, not_lt] at hnb
      simpa [φ] using hnb
    have h_fwd_nat := forwardArcCount_eq_sum_betweenBlockPairs_add_residualPairs D hr hL σ
    have h_fwd : (D.forwardArcCount σ : ℝ) =
        (∑ j ∈ Finset.Icc 1 L,
          ((D.arcSet ∩ betweenBlockPairs r
            (fun v ↦ quantileBucket n (r ^ j) (σ v))).ncard : ℝ)) +
          ((D.arcSet ∩ residualPairs (fun v ↦ (σ v : ℕ))
            (fun v ↦ quantileBucket n (r ^ L) (σ v))).ncard : ℝ) := by
      exact_mod_cast h_fwd_nat
    have h_choose_nat := card_choose_two_eq_sum_betweenBlockPairs_add_residualPairs
      (V := V) hr hL σ
    have h_choose : (n.choose 2 : ℝ) =
        (∑ j ∈ Finset.Icc 1 L,
          ((betweenBlockPairs r (fun v ↦ quantileBucket n (r ^ j) (σ v))).ncard : ℝ)) +
          ((residualPairs (fun v ↦ (σ v : ℕ))
            (fun v ↦ quantileBucket n (r ^ L) (σ v))).ncard : ℝ) := by
      exact_mod_cast h_choose_nat
    have h_res_inter :
        ((D.arcSet ∩ residualPairs (fun v ↦ (σ v : ℕ))
          (fun v ↦ quantileBucket n (r ^ L) (σ v))).ncard : ℝ) ≤
          ((residualPairs (fun v ↦ (σ v : ℕ))
            (fun v ↦ quantileBucket n (r ^ L) (σ v))).ncard : ℝ) := by
      exact_mod_cast Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _)
    have h_res_le : ((residualPairs (fun v ↦ (σ v : ℕ))
        (fun v ↦ quantileBucket n (r ^ L) (σ v))).ncard : ℝ) ≤
        (n : ℝ) ^ 2 / (2 * (r : ℝ) ^ L) :=
      ncard_residualPairs_le (V := V) (r := r) (L := L) hr σ
    have h_sum_le :
        ∑ j ∈ Finset.Icc 1 L,
          ((D.arcSet ∩ betweenBlockPairs r
            (fun v ↦ quantileBucket n (r ^ j) (σ v))).ncard : ℝ) ≤
        ∑ j ∈ Finset.Icc 1 L,
          (((betweenBlockPairs r (fun v ↦ quantileBucket n (r ^ j) (σ v))).ncard : ℝ) / 2 +
            t j) := Finset.sum_le_sum h_bad_j
    rw [Finset.sum_add_distrib, ← Finset.sum_div] at h_sum_le
    have hD' : (n.choose 2 : ℝ) / 2 + (n : ℝ) ^ 2 / (4 * (r : ℝ) ^ L) +
        ∑ j ∈ Finset.Icc 1 L, t j < (D.forwardArcCount σ : ℝ) := by
      rwa [hσ]
    have hR_half : ((residualPairs (fun v ↦ (σ v : ℕ))
        (fun v ↦ quantileBucket n (r ^ L) (σ v))).ncard : ℝ) / 2 ≤
        (n : ℝ) ^ 2 / (4 * (r : ℝ) ^ L) := by
      calc ((residualPairs (fun v ↦ (σ v : ℕ))
            (fun v ↦ quantileBucket n (r ^ L) (σ v))).ncard : ℝ) / 2
          ≤ ((n : ℝ) ^ 2 / (2 * (r : ℝ) ^ L)) / 2 :=
            div_le_div_of_nonneg_right h_res_le (by norm_num)
        _ = (n : ℝ) ^ 2 / (4 * (r : ℝ) ^ L) := by ring
    linarith [h_fwd, h_choose, h_res_inter, h_sum_le, hR_half, hD']
  have h_bad_bound : ∀ j ∈ Finset.Icc 1 L, ∀ φ ∈ Φ j,
      (uniformTournamentMeasure V).real (bad j φ) ≤
        Real.exp (-2 * (t j) ^ 2 / hierVarianceBound r n j) := by
    intro j hj φ hφ
    have hM_le : ((betweenBlockPairs r (fun v ↦ (φ v : ℕ))).ncard : ℝ) ≤
        hierVarianceBound r n j := (Finset.mem_filter.mp hφ).2
    let P : Set (V × V) := betweenBlockPairs r (fun v ↦ (φ v : ℕ))
    by_cases hP0 : P.ncard = 0
    · have hbad_empty : bad j φ = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        intro D hD
        have hle : ((D.arcSet ∩ P).ncard : ℝ) ≤ (P.ncard : ℝ) := by
          exact_mod_cast Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _)
        simp only [bad, Set.mem_ofPred_eq] at hD
        have htj : 0 ≤ t j := ht j hj
        change (P.ncard : ℝ) / 2 + t j < ((D.arcSet ∩ P).ncard : ℝ) at hD
        rw [hP0, Nat.cast_zero] at hD hle
        linarith
      rw [hbad_empty, MeasureTheory.measureReal_empty]
      exact (Real.exp_pos _).le
    · have hP_pos : (0 : ℝ) < (P.ncard : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hP0)
      have hbad_sub : bad j φ ⊆
          {D : Digraph V | (P.ncard : ℝ) / 2 + t j ≤ ((D.arcSet ∩ P).ncard : ℝ)} :=
        fun D hD ↦ le_of_lt (by simpa [bad, P] using hD)
      have hmono : (uniformTournamentMeasure V).real (bad j φ) ≤
          (uniformTournamentMeasure V).real
            {D : Digraph V | (P.ncard : ℝ) / 2 + t j ≤ ((D.arcSet ∩ P).ncard : ℝ)} :=
        MeasureTheory.measureReal_mono hbad_sub (MeasureTheory.measure_ne_top _ _)
      have hhoeff := uniformTournamentMeasure_real_ncard_arcSet_inter_ge_le (V := V) P
        (fun p hp ↦ ne_of_mem_betweenBlockPairs hp) (injOn_sym2_betweenBlockPairs r _)
        (ht j hj)
      have hexp : Real.exp (-2 * (t j) ^ 2 / (P.ncard : ℝ)) ≤
          Real.exp (-2 * (t j) ^ 2 / hierVarianceBound r n j) := by
        apply Real.exp_le_exp.mpr
        have hM_pos : 0 < hierVarianceBound r n j := lt_of_lt_of_le hP_pos hM_le
        have hnum : 0 ≤ 2 * (t j) ^ 2 := by positivity
        have hinv : (hierVarianceBound r n j)⁻¹ ≤ (P.ncard : ℝ)⁻¹ :=
          inv_anti₀ hP_pos hM_le
        have hmul : 2 * (t j) ^ 2 * (hierVarianceBound r n j)⁻¹ ≤
            2 * (t j) ^ 2 * (P.ncard : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left hinv hnum
        linarith [show -2 * (t j) ^ 2 / (P.ncard : ℝ) = -(2 * (t j) ^ 2 * (P.ncard : ℝ)⁻¹) by
          ring,
          show -2 * (t j) ^ 2 / hierVarianceBound r n j =
            -(2 * (t j) ^ 2 * (hierVarianceBound r n j)⁻¹) by ring]
      exact hmono.trans (hhoeff.trans hexp)
  have hΦ_card (j : ℕ) : (#(Φ j) : ℝ) ≤ (r : ℝ) ^ (j * n) := by
    have hnat : #(Φ j) ≤ r ^ (j * n) := by
      calc #(Φ j) ≤ #(Finset.univ : Finset (V → Fin (r ^ j))) :=
            Finset.card_le_card (Finset.filter_subset _ _)
        _ = (r ^ j) ^ n := by simp [Fintype.card_fin, n]
        _ = r ^ (j * n) := by rw [← pow_mul]
    exact_mod_cast hnat
  calc (uniformTournamentMeasure V).real E
      ≤ (uniformTournamentMeasure V).real (⋃ j ∈ Finset.Icc 1 L, ⋃ φ ∈ Φ j, bad j φ) :=
          MeasureTheory.measureReal_mono h_sub (MeasureTheory.measure_ne_top _ _)
    _ ≤ ∑ j ∈ Finset.Icc 1 L, (uniformTournamentMeasure V).real (⋃ φ ∈ Φ j, bad j φ) :=
          MeasureTheory.measureReal_biUnion_finset_le _ _
    _ ≤ ∑ j ∈ Finset.Icc 1 L, ∑ φ ∈ Φ j, (uniformTournamentMeasure V).real (bad j φ) :=
          Finset.sum_le_sum fun j _ ↦ MeasureTheory.measureReal_biUnion_finset_le _ _
    _ ≤ ∑ j ∈ Finset.Icc 1 L,
          ∑ _φ ∈ Φ j, Real.exp (-2 * (t j) ^ 2 / hierVarianceBound r n j) :=
          Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun φ hφ ↦ h_bad_bound j hj φ hφ
    _ = ∑ j ∈ Finset.Icc 1 L,
          (#(Φ j) : ℝ) * Real.exp (-2 * (t j) ^ 2 / hierVarianceBound r n j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ j ∈ Finset.Icc 1 L,
          (r : ℝ) ^ (j * n) * Real.exp (-2 * (t j) ^ 2 / hierVarianceBound r n j) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          exact mul_le_mul_of_nonneg_right (hΦ_card j) (Real.exp_pos _).le

end FiniteTail

/-! ### 2. Series Convergence and `r = 4` Constant Estimate -/

section SeriesAndConstants

/-- The hierarchical series `S_r = ∑_{j=0}^∞ √j * r ^ (-j / 2)`. -/
@[expose]
noncomputable def deLaVegaSeries (r : ℕ) : ℝ :=
  ∑' j : ℕ, Real.sqrt j * (r : ℝ) ^ (-(j : ℝ) / 2)

/-- Definitional unfolding of `PaperLib.Digraph.deLaVegaSeries`. -/
lemma deLaVegaSeries_def (r : ℕ) :
    deLaVegaSeries r = ∑' j : ℕ, Real.sqrt j * (r : ℝ) ^ (-(j : ℝ) / 2) := rfl

/-- At `r = 0`, `deLaVegaSeries 0 = 0`. -/
@[simp] theorem deLaVegaSeries_zero : deLaVegaSeries 0 = 0 := by
  have h0 : ∀ j : ℕ, Real.sqrt j * (0 : ℝ) ^ (-(j : ℝ) / 2) = 0 := fun j ↦ by
    cases j with
    | zero => simp
    | succ k =>
      have hne : -((k + 1 : ℕ) : ℝ) / 2 ≠ 0 := by
        have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        linarith
      rw [Real.zero_rpow hne, mul_zero]
  rw [deLaVegaSeries_def]
  simp only [Nat.cast_zero, h0, tsum_zero]

/-- The hierarchical threshold constant `C_r = (1 / 2) * √((r - 1) * ln r) * S_r`. -/
@[expose]
noncomputable def deLaVegaConst (r : ℕ) : ℝ :=
  (1 / 2 : ℝ) * Real.sqrt (((r : ℝ) - 1) * Real.log r) * deLaVegaSeries r

/-- Definitional unfolding of `PaperLib.Digraph.deLaVegaConst`. -/
lemma deLaVegaConst_def (r : ℕ) :
    deLaVegaConst r = (1 / 2 : ℝ) * Real.sqrt (((r : ℝ) - 1) * Real.log r) * deLaVegaSeries r :=
  rfl

/-- At `r = 1`, `deLaVegaConst 1 = 0`. -/
@[simp] theorem deLaVegaConst_one : deLaVegaConst 1 = 0 := by
  simp [deLaVegaConst_def]

/-- Elementary square-root bound: `√j ≤ (j + 1) / 2` for every `j : ℕ`. -/
theorem sqrt_nat_le_add_one_div_two (j : ℕ) : Real.sqrt j ≤ ((j : ℝ) + 1) / 2 := by
  rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ ((j : ℝ) + 1) / 2)]
  apply Real.sqrt_le_sqrt
  nlinarith [sq_nonneg ((j : ℝ) - 1)]

private lemma rpow_neg_half_mul_nat (r j : ℕ) :
    (r : ℝ) ^ (-(j : ℝ) / 2) = ((r : ℝ) ^ (-(1 / 2 : ℝ))) ^ j := by
  rw [← Real.rpow_natCast ((r : ℝ) ^ (-(1 / 2 : ℝ))) j,
    ← Real.rpow_mul (Nat.cast_nonneg r)]
  congr 1
  ring

/-- Summability of `j ↦ √j * r ^ (-j / 2)` for every `r ≥ 2`. -/
theorem summable_deLaVegaSeries {r : ℕ} (hr : 2 ≤ r) :
    Summable fun j : ℕ ↦ Real.sqrt j * (r : ℝ) ^ (-(j : ℝ) / 2) := by
  let q : ℝ := (r : ℝ) ^ (-(1 / 2 : ℝ))
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_nonneg : 0 ≤ q := Real.rpow_nonneg hr_pos.le _
  have hq_lt_one : q < 1 := by
    refine Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (by omega : 1 < r)) (by norm_num)
  have hnorm : ‖q‖ < 1 := by simpa [Real.norm_of_nonneg hq_nonneg] using hq_lt_one
  have hsum1 : Summable fun j : ℕ ↦ (j : ℝ) * q ^ j := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
  have hsum0 : Summable fun j : ℕ ↦ q ^ j := summable_geometric_of_lt_one hq_nonneg hq_lt_one
  have hdom : Summable fun j : ℕ ↦ ((j : ℝ) + 1) * q ^ j := by
    simpa [add_mul, one_mul] using hsum1.add hsum0
  refine Summable.of_nonneg_of_le
    (fun j ↦ mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hr_pos.le _)) (fun j ↦ ?_) hdom
  rw [rpow_neg_half_mul_nat]
  have hsq : Real.sqrt j ≤ (j : ℝ) + 1 :=
    (sqrt_nat_le_add_one_div_two j).trans (by linarith [Nat.cast_nonneg (α := ℝ) j])
  exact mul_le_mul_of_nonneg_right hsq (pow_nonneg hq_nonneg j)

/-- Positivity of `deLaVegaSeries r` for `r ≥ 2`. -/
theorem deLaVegaSeries_pos {r : ℕ} (hr : 2 ≤ r) : 0 < deLaVegaSeries r := by
  have hsum := summable_deLaVegaSeries hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hterm : 0 < Real.sqrt (1 : ℕ) * (r : ℝ) ^ (-((1 : ℕ) : ℝ) / 2) :=
    mul_pos (by simp) (Real.rpow_pos_of_pos hr_pos _)
  have hle : Real.sqrt (1 : ℕ) * (r : ℝ) ^ (-((1 : ℕ) : ℝ) / 2) ≤ deLaVegaSeries r := by
    calc Real.sqrt (1 : ℕ) * (r : ℝ) ^ (-((1 : ℕ) : ℝ) / 2)
        ≤ ∑' j : ℕ, Real.sqrt j * (r : ℝ) ^ (-(j : ℝ) / 2) :=
          hsum.le_tsum 1 fun j _ ↦ mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hr_pos.le _)
      _ = deLaVegaSeries r := rfl
  exact lt_of_lt_of_le hterm hle

/-- Every finite partial sum `∑ j ∈ [1, L], √j * r ^ (-j / 2)` is bounded by `deLaVegaSeries r`. -/
theorem sum_Icc_le_deLaVegaSeries {r : ℕ} (hr : 2 ≤ r) (L : ℕ) :
    ∑ j ∈ Finset.Icc 1 L, Real.sqrt j * (r : ℝ) ^ (-(j : ℝ) / 2) ≤ deLaVegaSeries r := by
  have hsum := summable_deLaVegaSeries hr
  calc ∑ j ∈ Finset.Icc 1 L, Real.sqrt j * (r : ℝ) ^ (-(j : ℝ) / 2)
      ≤ ∑' j : ℕ, Real.sqrt j * (r : ℝ) ^ (-(j : ℝ) / 2) :=
        hsum.sum_le_tsum (Finset.Icc 1 L) fun j _ ↦
          mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ = deLaVegaSeries r := rfl

private lemma rpow_four_neg_half (j : ℕ) :
    (4 : ℝ) ^ (-(j : ℝ) / 2) = (2 : ℝ)⁻¹ ^ j := by
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, rpow_neg_half_mul_nat]
  congr 1
  rw [show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
  norm_num

/-- Telescoping bound at `r = 4`: every partial sum satisfies
`∑ j ∈ [1, L], √j * 4 ^ (-j / 2) ≤ 3 / 2 - (L + 3) / 2 ^ (L + 1)`. -/
theorem sum_Icc_four_le (L : ℕ) :
    ∑ j ∈ Finset.Icc 1 L, Real.sqrt j * (4 : ℝ) ^ (-(j : ℝ) / 2) ≤
      3 / 2 - ((L : ℝ) + 3) / (2 : ℝ) ^ (L + 1) := by
  have hid (K : ℕ) :
      ∑ j ∈ Finset.Icc 1 K, (((j : ℝ) + 1) / 2) * (2 : ℝ)⁻¹ ^ j =
        3 / 2 - ((K : ℝ) + 3) / (2 : ℝ) ^ (K + 1) := by
    induction K with
    | zero => norm_num
    | succ K ih =>
      have hsplit : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
        ext j
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hsplit, Finset.sum_insert (by simp), ih]
      push_cast
      rw [inv_pow]
      ring
  calc ∑ j ∈ Finset.Icc 1 L, Real.sqrt j * (4 : ℝ) ^ (-(j : ℝ) / 2)
      ≤ ∑ j ∈ Finset.Icc 1 L, (((j : ℝ) + 1) / 2) * (2 : ℝ)⁻¹ ^ j := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [rpow_four_neg_half]
        exact mul_le_mul_of_nonneg_right (sqrt_nat_le_add_one_div_two j) (by positivity)
    _ = 3 / 2 - ((L : ℝ) + 3) / (2 : ℝ) ^ (L + 1) := hid L

/-- For `r = 4`, `deLaVegaSeries 4 ≤ 3 / 2`. -/
theorem deLaVegaSeries_four_le : deLaVegaSeries 4 ≤ 3 / 2 := by
  have hsum := summable_deLaVegaSeries (r := 4) (by omega)
  refine hsum.tsum_le_of_sum_le (fun s ↦ ?_)
  obtain ⟨L, hL⟩ := s.exists_nat_subset_range
  have hsub : s ⊆ Finset.range (L + 1) := fun j hj ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp (hL hj)))
  have hs_le : ∑ j ∈ s, Real.sqrt j * (4 : ℝ) ^ (-(j : ℝ) / 2) ≤
      ∑ j ∈ Finset.range (L + 1), Real.sqrt j * (4 : ℝ) ^ (-(j : ℝ) / 2) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦
      mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (by norm_num) _)
  have hsplit : Finset.range (L + 1) = insert 0 (Finset.Icc 1 L) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hrange : ∑ j ∈ Finset.range (L + 1), Real.sqrt j * (4 : ℝ) ^ (-(j : ℝ) / 2) =
      ∑ j ∈ Finset.Icc 1 L, Real.sqrt j * (4 : ℝ) ^ (-(j : ℝ) / 2) := by
    rw [hsplit, Finset.sum_insert (by simp)]
    simp
  have htail := sum_Icc_four_le L
  have hpos : (0 : ℝ) < ((L : ℝ) + 3) / (2 : ℝ) ^ (L + 1) := by positivity
  linarith [hs_le, hrange, htail, hpos]

/-- Positivity of `deLaVegaConst r` for `r ≥ 2`. -/
theorem deLaVegaConst_pos {r : ℕ} (hr : 2 ≤ r) : 0 < deLaVegaConst r := by
  rw [deLaVegaConst_def]
  have h1 : (0 : ℝ) < (r : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < r))
  have hlog : 0 < Real.log r := Real.log_pos (by exact_mod_cast (by omega : 1 < r))
  exact mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr (mul_pos h1 hlog)))
    (deLaVegaSeries_pos hr)

/-- At `r = 4`, `deLaVegaConst 4 < 1.73`. -/
theorem deLaVegaConst_four_lt : deLaVegaConst 4 < 1.73 := by
  rw [deLaVegaConst_def]
  have hS : deLaVegaSeries 4 ≤ 3 / 2 := deLaVegaSeries_four_le
  have hlog4 : Real.log (4 : ℕ) = 2 * Real.log 2 := by
    rw [show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    ring
  have hsqrt_le : (1 / 2 : ℝ) * Real.sqrt ((((4 : ℕ) : ℝ) - 1) * Real.log (4 : ℕ)) *
      deLaVegaSeries 4 ≤ (3 / 4 : ℝ) * Real.sqrt (6 * Real.log 2) := by
    have hmul : (1 / 2 : ℝ) * Real.sqrt ((((4 : ℕ) : ℝ) - 1) * Real.log (4 : ℕ)) *
        deLaVegaSeries 4 ≤
        (1 / 2 : ℝ) * Real.sqrt ((((4 : ℕ) : ℝ) - 1) * Real.log (4 : ℕ)) * (3 / 2) :=
      mul_le_mul_of_nonneg_left hS (by positivity)
    have hinside : (((4 : ℕ) : ℝ) - 1) * (2 * Real.log 2) = 6 * Real.log 2 := by
      norm_num
      ring
    calc (1 / 2 : ℝ) * Real.sqrt ((((4 : ℕ) : ℝ) - 1) * Real.log (4 : ℕ)) * deLaVegaSeries 4
        ≤ (1 / 2 : ℝ) * Real.sqrt ((((4 : ℕ) : ℝ) - 1) * Real.log (4 : ℕ)) * (3 / 2) := hmul
      _ = (3 / 4 : ℝ) * Real.sqrt (6 * Real.log 2) := by
          rw [hlog4, hinside]
          ring
  have hlog2 : Real.log 2 < 0.7 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hsq : (3 / 4 : ℝ) * Real.sqrt (6 * Real.log 2) < 1.73 := by
    calc (3 / 4 : ℝ) * Real.sqrt (6 * Real.log 2)
        < (3 / 4 : ℝ) * Real.sqrt (6 * 0.7) := by
          refine mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (by positivity) (by linarith))
            (by norm_num)
      _ = Real.sqrt (2.3625 : ℝ) := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 4),
            ← Real.sqrt_mul (by norm_num)]
          norm_num
      _ < Real.sqrt ((1.73 : ℝ) ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = 1.73 := Real.sqrt_sq (by norm_num)
  exact lt_of_le_of_lt hsqrt_le hsq

end SeriesAndConstants

/-! ### 3. General `r`-ary Hierarchical Concentration and De La Vega's Theorem -/

section AsymptoticsAndDeLaVega

private lemma deLaVega_threshold_est {r n L : ℕ} (hr : 2 ≤ r) (hn : 0 < n)
    (hL_pow : n ^ 3 ≤ r ^ (5 * L))
    {C c Δ : ℝ} (hΔ : 0 < Δ) (hc : 0 ≤ c) (hcS : c * deLaVegaSeries r = C - Δ / 2)
    (hn_one : 1 ≤ (4 * Δ ^ 2) ^ 5 * (n : ℝ)) :
    (n : ℝ) ^ 2 / (4 * (r : ℝ) ^ L) +
        ∑ j ∈ Finset.Icc 1 L, c * (n : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt j * (r : ℝ) ^ (-(j : ℝ) / 2) ≤
      C * (n : ℝ) ^ (3 / 2 : ℝ) := by
  have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_rpow : (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) * Real.sqrt (n : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hn_real.le (by norm_num)]
    norm_num
  have hsum_t :
      ∑ j ∈ Finset.Icc 1 L, c * (n : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt j * (r : ℝ) ^ (-(j : ℝ) / 2) ≤
        (C - Δ / 2) * (n : ℝ) ^ (3 / 2 : ℝ) := by
    have hfac :
        ∑ j ∈ Finset.Icc 1 L, c * (n : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt j * (r : ℝ) ^ (-(j : ℝ) / 2) =
          (c * (n : ℝ) ^ (3 / 2 : ℝ)) *
            ∑ j ∈ Finset.Icc 1 L, Real.sqrt j * (r : ℝ) ^ (-(j : ℝ) / 2) := by
      calc ∑ j ∈ Finset.Icc 1 L,
              c * (n : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt j * (r : ℝ) ^ (-(j : ℝ) / 2)
          = ∑ j ∈ Finset.Icc 1 L,
              (c * (n : ℝ) ^ (3 / 2 : ℝ)) * (Real.sqrt j * (r : ℝ) ^ (-(j : ℝ) / 2)) :=
            Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (c * (n : ℝ) ^ (3 / 2 : ℝ)) *
              ∑ j ∈ Finset.Icc 1 L, Real.sqrt j * (r : ℝ) ^ (-(j : ℝ) / 2) :=
            (Finset.mul_sum _ _ _).symm
    rw [hfac]
    calc (c * (n : ℝ) ^ (3 / 2 : ℝ)) *
            ∑ j ∈ Finset.Icc 1 L, Real.sqrt j * (r : ℝ) ^ (-(j : ℝ) / 2)
        ≤ (c * (n : ℝ) ^ (3 / 2 : ℝ)) * deLaVegaSeries r :=
          mul_le_mul_of_nonneg_left (sum_Icc_le_deLaVegaSeries hr L) (by positivity)
      _ = (c * deLaVegaSeries r) * (n : ℝ) ^ (3 / 2 : ℝ) := by ring
      _ = (C - Δ / 2) * (n : ℝ) ^ (3 / 2 : ℝ) := by rw [hcS]
  have hpow_real : ((n : ℝ) ^ 3 : ℝ) ≤ (r : ℝ) ^ (5 * L) := by exact_mod_cast hL_pow
  have h6 : (n : ℝ) ^ 5 ≤ (4 * Δ ^ 2) ^ 5 * (r : ℝ) ^ (10 * L) := by
    calc (n : ℝ) ^ 5 = (n : ℝ) ^ 5 * 1 := (mul_one _).symm
      _ ≤ (n : ℝ) ^ 5 * ((4 * Δ ^ 2) ^ 5 * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hn_one (by positivity)
      _ = (4 * Δ ^ 2) ^ 5 * ((n : ℝ) ^ 3) ^ 2 := by ring
      _ ≤ (4 * Δ ^ 2) ^ 5 * ((r : ℝ) ^ (5 * L)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hpow_real 2) (by positivity)
      _ = (4 * Δ ^ 2) ^ 5 * (r : ℝ) ^ (10 * L) := by rw [← pow_mul]; ring
  have h10 : ((4 * Δ ^ 2) * (r : ℝ) ^ (2 * L)) ^ 5 = (4 * Δ ^ 2) ^ 5 * (r : ℝ) ^ (10 * L) := by
    rw [mul_pow, ← pow_mul]
    ring
  have h1 : (n : ℝ) ≤ (4 * Δ ^ 2) * (r : ℝ) ^ (2 * L) := by
    by_contra hlt
    push Not at hlt
    have hlt5 : ((4 * Δ ^ 2) * (r : ℝ) ^ (2 * L)) ^ 5 < (n : ℝ) ^ 5 :=
      pow_lt_pow_left₀ hlt (by positivity) (by omega)
    linarith [h6, h10, hlt5]
  have h2 : Real.sqrt (n : ℝ) ≤ 2 * Δ * (r : ℝ) ^ L := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * Δ * (r : ℝ) ^ L)]
    apply Real.sqrt_le_sqrt
    calc (n : ℝ) ≤ (4 * Δ ^ 2) * (r : ℝ) ^ (2 * L) := h1
      _ = (4 * Δ ^ 2) * ((r : ℝ) ^ L) ^ 2 := by rw [← pow_mul, mul_comm L 2]
      _ = (2 * Δ * (r : ℝ) ^ L) ^ 2 := by ring
  have hsqn : (n : ℝ) ^ 2 = ((n : ℝ) * Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ) := by
    rw [mul_assoc, Real.mul_self_sqrt hn_real.le, sq]
  have hrL : (0 : ℝ) < (r : ℝ) ^ L := by positivity
  have hrem : (n : ℝ) ^ 2 / (4 * (r : ℝ) ^ L) ≤ (Δ / 2) * (n : ℝ) ^ (3 / 2 : ℝ) := by
    rw [hn_rpow]
    calc (n : ℝ) ^ 2 / (4 * (r : ℝ) ^ L)
        = ((n : ℝ) * Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) / (4 * (r : ℝ) ^ L) := by rw [hsqn]
      _ ≤ ((n : ℝ) * Real.sqrt (n : ℝ) * (2 * Δ * (r : ℝ) ^ L)) / (4 * (r : ℝ) ^ L) := by gcongr
      _ = (Δ / 2) * ((n : ℝ) * Real.sqrt (n : ℝ)) := by field_simp; norm_num
  linarith [hsum_t, hrem]

private lemma deLaVega_exponent_est {r n L j : ℕ} (hr : 2 ≤ r) (hn : 0 < n)
    (hjL : j ≤ L) (hL_upper : r ^ (5 * L) ≤ r ^ 5 * n ^ 3)
    {c α δ₀ : ℝ} (hα : 0 < α) (hδ₀ : 0 < δ₀)
    (hα_eq : 4 * c ^ 2 / ((r : ℝ) - 1) = Real.log r + α)
    (hδ₀_eq : 1 + δ₀ / ((r : ℝ) - 1) = (2 * (Real.log r + α)) / (2 * Real.log r + α))
    (hN3 : (r : ℝ) ^ 5 / δ₀ ^ 5 < (n : ℝ)) :
    (r : ℝ) ^ (j * n) *
        Real.exp (-2 * (c * (n : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt j * (r : ℝ) ^ (-(j : ℝ) / 2)) ^ 2 /
          hierVarianceBound r n j) ≤
      (Real.exp (-α * (n : ℝ) / 2)) ^ j := by
  have hr_sub_pos : (0 : ℝ) < (r : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < r))
  have hlogr_pos : 0 < Real.log r := Real.log_pos (by exact_mod_cast (by omega : 1 < r))
  have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hrj_pos : (0 : ℝ) < (r : ℝ) ^ j := by positivity
  have hdelta_j : (r : ℝ) ^ j / (n : ℝ) ≤ δ₀ := by
    have hn_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have hr5_le : (r : ℝ) ^ 5 ≤ δ₀ ^ 5 * (n : ℝ) ^ 2 := by
      have h5 : (r : ℝ) ^ 5 ≤ δ₀ ^ 5 * (n : ℝ) :=
        ((div_lt_iff₀ (pow_pos hδ₀ 5)).mp hN3).le.trans_eq (mul_comm _ _)
      exact h5.trans (mul_le_mul_of_nonneg_left hn_sq (by positivity))
    have hrj_pow : (r : ℝ) ^ (5 * j) ≤ (r : ℝ) ^ (5 * L) :=
      pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ r)) (Nat.mul_le_mul_left 5 hjL)
    have hL_real : (r : ℝ) ^ (5 * L) ≤ (r : ℝ) ^ 5 * (n : ℝ) ^ 3 := by exact_mod_cast hL_upper
    have hpow5 : ((r : ℝ) ^ j / (n : ℝ)) ^ 5 ≤ δ₀ ^ 5 := by
      calc ((r : ℝ) ^ j / (n : ℝ)) ^ 5
          = (r : ℝ) ^ (5 * j) / (n : ℝ) ^ 5 := by rw [div_pow, ← pow_mul]; ring_nf
        _ ≤ (r : ℝ) ^ (5 * L) / (n : ℝ) ^ 5 := by gcongr
        _ ≤ ((r : ℝ) ^ 5 * (n : ℝ) ^ 3) / (n : ℝ) ^ 5 := by gcongr
        _ = (r : ℝ) ^ 5 / (n : ℝ) ^ 2 := by field_simp
        _ ≤ (δ₀ ^ 5 * (n : ℝ) ^ 2) / (n : ℝ) ^ 2 := by gcongr
        _ = δ₀ ^ 5 := by field_simp
    by_contra hgt
    push Not at hgt
    have : δ₀ ^ 5 < ((r : ℝ) ^ j / (n : ℝ)) ^ 5 := pow_lt_pow_left₀ hgt hδ₀.le (by omega)
    linarith [hpow5, this]
  have hM_fac : hierVarianceBound r n j =
      ((r : ℝ) - 1) / 2 * ((n : ℝ) ^ 2 / (r : ℝ) ^ j) *
        (1 + (r : ℝ) ^ j / (((r : ℝ) - 1) * (n : ℝ))) := by
    rw [hierVarianceBound_def]
    have h1 : (r : ℝ) - 1 ≠ 0 := hr_sub_pos.ne'
    have h2 : (n : ℝ) ≠ 0 := hn_real.ne'
    have h3 : (r : ℝ) ^ j ≠ 0 := hrj_pos.ne'
    field_simp
  have hnsq : ((n : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (n : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hn_real.le]
    norm_num
  have hrpow_sq : ((r : ℝ) ^ (-(j : ℝ) / 2)) ^ 2 = ((r : ℝ) ^ j)⁻¹ := by
    rw [← Real.rpow_natCast ((r : ℝ) ^ (-(j : ℝ) / 2)) 2, ← Real.rpow_mul hr_pos.le]
    have h_exp : (-(j : ℝ) / 2) * (2 : ℕ) = -(j : ℝ) := by push_cast; ring
    rw [h_exp, Real.rpow_neg hr_pos.le, Real.rpow_natCast]
  have ht_sq :
      (c * (n : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt j * (r : ℝ) ^ (-(j : ℝ) / 2)) ^ 2 =
        c ^ 2 * (n : ℝ) ^ 3 * (j : ℝ) / (r : ℝ) ^ j := by
    calc (c * (n : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt j * (r : ℝ) ^ (-(j : ℝ) / 2)) ^ 2
        = c ^ 2 * ((n : ℝ) ^ (3 / 2 : ℝ)) ^ 2 * (Real.sqrt j) ^ 2 *
            ((r : ℝ) ^ (-(j : ℝ) / 2)) ^ 2 := by ring
      _ = c ^ 2 * (n : ℝ) ^ 3 * (j : ℝ) * ((r : ℝ) ^ j)⁻¹ := by
            rw [hnsq, Real.sq_sqrt (Nat.cast_nonneg j), hrpow_sq]
      _ = c ^ 2 * (n : ℝ) ^ 3 * (j : ℝ) / (r : ℝ) ^ j := by rw [div_eq_mul_inv]
  have hden_pos : 0 < 1 + (r : ℝ) ^ j / (((r : ℝ) - 1) * (n : ℝ)) := by positivity
  have hden_le : 1 + (r : ℝ) ^ j / (((r : ℝ) - 1) * (n : ℝ)) ≤
      (2 * (Real.log r + α)) / (2 * Real.log r + α) := by
    rw [← hδ₀_eq]
    have hdiv : (r : ℝ) ^ j / (((r : ℝ) - 1) * (n : ℝ)) ≤ δ₀ / ((r : ℝ) - 1) := by
      rw [mul_comm ((r : ℝ) - 1) (n : ℝ), ← div_div]
      exact div_le_div_of_nonneg_right hdelta_j hr_sub_pos.le
    linarith
  have hquot_eq :
      2 * (c * (n : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt j * (r : ℝ) ^ (-(j : ℝ) / 2)) ^ 2 /
          hierVarianceBound r n j =
        ((j : ℝ) * (n : ℝ) * (Real.log r + α)) /
          (1 + (r : ℝ) ^ j / (((r : ℝ) - 1) * (n : ℝ))) := by
    rw [hM_fac, ht_sq, ← hα_eq]
    have h1 : (r : ℝ) - 1 ≠ 0 := hr_sub_pos.ne'
    have h2 : (n : ℝ) ≠ 0 := hn_real.ne'
    have h3 : (r : ℝ) ^ j ≠ 0 := hrj_pos.ne'
    field_simp
    ring
  have hquot_ge : (j : ℝ) * (n : ℝ) * Real.log r + (α / 2) * (j : ℝ) * (n : ℝ) ≤
      2 * (c * (n : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt j * (r : ℝ) ^ (-(j : ℝ) / 2)) ^ 2 /
        hierVarianceBound r n j := by
    rw [hquot_eq, le_div_iff₀ hden_pos]
    have hlhs : ((j : ℝ) * (n : ℝ) * Real.log r + (α / 2) * (j : ℝ) * (n : ℝ)) *
        (1 + (r : ℝ) ^ j / (((r : ℝ) - 1) * (n : ℝ))) ≤
        ((j : ℝ) * (n : ℝ) * Real.log r + (α / 2) * (j : ℝ) * (n : ℝ)) *
          ((2 * (Real.log r + α)) / (2 * Real.log r + α)) :=
      mul_le_mul_of_nonneg_left hden_le (by positivity)
    have heq_rhs : ((j : ℝ) * (n : ℝ) * Real.log r + (α / 2) * (j : ℝ) * (n : ℝ)) *
        ((2 * (Real.log r + α)) / (2 * Real.log r + α)) =
        (j : ℝ) * (n : ℝ) * (Real.log r + α) := by
      have hne : 2 * Real.log r + α ≠ 0 := (by linarith : 0 < 2 * Real.log r + α).ne'
      field_simp
    exact hlhs.trans_eq heq_rhs
  have hrjn : (r : ℝ) ^ (j * n) = Real.exp ((j : ℝ) * (n : ℝ) * Real.log r) := by
    calc (r : ℝ) ^ (j * n)
        = (Real.exp (Real.log r)) ^ (j * n) := by rw [Real.exp_log hr_pos]
      _ = Real.exp (((j * n : ℕ) : ℝ) * Real.log r) :=
          (Real.exp_nat_mul (Real.log r) (j * n)).symm
      _ = Real.exp ((j : ℝ) * (n : ℝ) * Real.log r) := by push_cast; ring_nf
  have hqj : (Real.exp (-α * (n : ℝ) / 2)) ^ j = Real.exp (-((α / 2) * (j : ℝ) * (n : ℝ))) := by
    rw [← Real.exp_nat_mul (-α * (n : ℝ) / 2) j]
    congr 1
    ring
  rw [hrjn, ← Real.exp_add, hqj]
  apply Real.exp_le_exp.mpr
  have hneg_eq :
      -2 * (c * (n : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt j * (r : ℝ) ^ (-(j : ℝ) / 2)) ^ 2 /
          hierVarianceBound r n j =
        -(2 * (c * (n : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt j * (r : ℝ) ^ (-(j : ℝ) / 2)) ^ 2 /
          hierVarianceBound r n j) := by
    ring
  rw [hneg_eq]
  linarith [hquot_ge]

private lemma deLaVega_geom_sum_le {q : ℝ} (hq_nonneg : 0 ≤ q) (hq_lt_one : q < 1) (L : ℕ) :
    ∑ j ∈ Finset.Icc 1 L, q ^ j ≤ q / (1 - q) := by
  have hshift : ∑ j ∈ Finset.Icc 1 L, q ^ j = q * ∑ k ∈ Finset.range L, q ^ k := by
    have hbij : Finset.Icc 1 L = (Finset.range L).map ⟨Nat.succ, Nat.succ_injective⟩ := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨j - 1, by omega, by omega⟩
      · rintro ⟨k, hk, rfl⟩
        exact ⟨by omega, by omega⟩
    rw [hbij, Finset.sum_map, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [pow_succ']
  rw [hshift, geom_sum_eq hq_lt_one.ne]
  have h1q : 0 < 1 - q := sub_pos.mpr hq_lt_one
  have hq_eq : (q ^ L - 1) / (q - 1) = (1 - q ^ L) / (1 - q) := by
    have hne : q - 1 ≠ 0 := sub_ne_zero.mpr hq_lt_one.ne
    have hne' : 1 - q ≠ 0 := h1q.ne'
    field_simp
    ring
  have hnum : 1 - q ^ L ≤ 1 := sub_le_self 1 (pow_nonneg hq_nonneg L)
  calc q * ((q ^ L - 1) / (q - 1)) = q * ((1 - q ^ L) / (1 - q)) := by rw [hq_eq]
    _ = q * (1 - q ^ L) / (1 - q) := by ring
    _ ≤ q * 1 / (1 - q) := by gcongr
    _ = q / (1 - q) := by ring

/-- **General `r`-ary hierarchical concentration (uniform finite-set form)**: for every `r ≥ 2` and
every `C > deLaVegaConst r`, and for every `ε > 0`, there exists `N : ℕ` such that every finite
vertex type `V` with `|V| ≥ N` satisfies
`ℙ(α_fwd(D) ≤ |V|.choose 2 / 2 + C * |V| ^ (3 / 2)) ≥ 1 - ε`. -/
theorem exists_forall_uniformTournamentMeasure_real_maxForwardArcCount_le.{u}
    {r : ℕ} (hr : 2 ≤ r) {C : ℝ} (hC : deLaVegaConst r < C) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (V : Type u) [Fintype V], N ≤ Fintype.card V →
      1 - ε ≤ (uniformTournamentMeasure V).real
        {D : Digraph V | (D.maxForwardArcCount : ℝ) ≤
          ((Fintype.card V).choose 2 : ℝ) / 2 + C * (Fintype.card V : ℝ) ^ (3 / 2 : ℝ)} := by
  let S := deLaVegaSeries r
  have hS_pos : 0 < S := deLaVegaSeries_pos hr
  let Δ := C - deLaVegaConst r
  have hΔ_pos : 0 < Δ := sub_pos.mpr hC
  let η := Δ / (2 * S)
  have hη_pos : 0 < η := div_pos hΔ_pos (mul_pos two_pos hS_pos)
  have hr_sub_pos : (0 : ℝ) < (r : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < r))
  have hlogr_pos : 0 < Real.log r := Real.log_pos (by exact_mod_cast (by omega : 1 < r))
  let c := (1 / 2 : ℝ) * Real.sqrt (((r : ℝ) - 1) * Real.log r) + η
  have hc_pos : 0 < c := by positivity
  have hcS : c * deLaVegaSeries r = C - Δ / 2 := by
    have hconst : (1 / 2 : ℝ) * Real.sqrt (((r : ℝ) - 1) * Real.log r) * S = deLaVegaConst r :=
      rfl
    have hηS : η * S = Δ / 2 := by dsimp only [η]; field_simp
    calc c * deLaVegaSeries r
        = (1 / 2 : ℝ) * Real.sqrt (((r : ℝ) - 1) * Real.log r) * S + η * S := by
            change ((1 / 2 : ℝ) * Real.sqrt (((r : ℝ) - 1) * Real.log r) + η) * S = _
            ring
      _ = deLaVegaConst r + Δ / 2 := by rw [hconst, hηS]
      _ = C - Δ / 2 := by dsimp only [Δ]; ring
  have hc_sq : ((r : ℝ) - 1) * Real.log r / 4 < c ^ 2 := by
    have hsq_root : (Real.sqrt (((r : ℝ) - 1) * Real.log r)) ^ 2 = ((r : ℝ) - 1) * Real.log r :=
      Real.sq_sqrt (mul_pos hr_sub_pos hlogr_pos).le
    have hmix : 0 < η * Real.sqrt (((r : ℝ) - 1) * Real.log r) :=
      mul_pos hη_pos (Real.sqrt_pos.mpr (mul_pos hr_sub_pos hlogr_pos))
    have hc_expand : c ^ 2 = ((r : ℝ) - 1) * Real.log r / 4 +
        η * Real.sqrt (((r : ℝ) - 1) * Real.log r) + η ^ 2 := by
      dsimp only [c]
      calc ((1 / 2 : ℝ) * Real.sqrt (((r : ℝ) - 1) * Real.log r) + η) ^ 2
          = (1 / 4 : ℝ) * (Real.sqrt (((r : ℝ) - 1) * Real.log r)) ^ 2 +
              η * Real.sqrt (((r : ℝ) - 1) * Real.log r) + η ^ 2 := by ring
        _ = ((r : ℝ) - 1) * Real.log r / 4 +
              η * Real.sqrt (((r : ℝ) - 1) * Real.log r) + η ^ 2 := by rw [hsq_root]; ring
    linarith [hc_expand, sq_pos_of_pos hη_pos, hmix]
  let α := 4 * c ^ 2 / ((r : ℝ) - 1) - Real.log r
  have hα_pos : 0 < α := by
    have h1 : Real.log r < 4 * c ^ 2 / ((r : ℝ) - 1) := by
      rw [lt_div_iff₀ hr_sub_pos]
      linarith
    exact sub_pos.mpr h1
  have hα_eq : 4 * c ^ 2 / ((r : ℝ) - 1) = Real.log r + α := by dsimp only [α]; ring
  let δ₀ := ((r : ℝ) - 1) * α / (2 * Real.log r + α)
  have hδ₀_pos : 0 < δ₀ := div_pos (mul_pos hr_sub_pos hα_pos) (by linarith)
  have hδ₀_eq : 1 + δ₀ / ((r : ℝ) - 1) = (2 * (Real.log r + α)) / (2 * Real.log r + α) := by
    dsimp only [δ₀]
    have h1 : (r : ℝ) - 1 ≠ 0 := hr_sub_pos.ne'
    have h2 : 2 * Real.log r + α ≠ 0 := (by linarith : 0 < 2 * Real.log r + α).ne'
    field_simp
    ring
  have htend_exp : Tendsto (fun n : ℕ ↦ Real.exp (-α * (n : ℝ) / 2)) atTop (𝓝 0) := by
    have hneg : Tendsto (fun n : ℕ ↦ -(α / 2) * (n : ℝ)) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr (half_pos hα_pos))
        tendsto_natCast_atTop_atTop
    have heq : (fun n : ℕ ↦ Real.exp (-α * (n : ℝ) / 2)) =
        Real.exp ∘ fun n : ℕ ↦ -(α / 2) * (n : ℝ) := by
      ext n
      congr 1
      ring
    rw [heq]
    exact Real.tendsto_exp_atBot.comp hneg
  have htend_q :
      Tendsto (fun n : ℕ ↦ Real.exp (-α * (n : ℝ) / 2) / (1 - Real.exp (-α * (n : ℝ) / 2)))
        atTop (𝓝 0) := by
    have hsub : Tendsto (fun n : ℕ ↦ 1 - Real.exp (-α * (n : ℝ) / 2)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub htend_exp
    have hdiv :
        Tendsto (fun n : ℕ ↦ Real.exp (-α * (n : ℝ) / 2) / (1 - Real.exp (-α * (n : ℝ) / 2)))
          atTop (𝓝 (0 / (1 - 0))) := htend_exp.div hsub (by norm_num)
    simpa using hdiv
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp htend_q ε hε
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt ((1 : ℝ) / (4 * Δ ^ 2) ^ 5)
  obtain ⟨N₃, hN₃⟩ := exists_nat_gt ((r : ℝ) ^ 5 / δ₀ ^ 5)
  refine ⟨max 1 (max N₁ (max N₂ N₃)), fun V _ hnV ↦ ?_⟩
  let n := Fintype.card V
  have hn_pos : 0 < n := lt_of_lt_of_le (by omega) (le_trans (le_max_left _ _) hnV)
  have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hnV
  have hn2 : N₂ ≤ n :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hnV
  have hn3 : N₃ ≤ n :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hnV
  have hr5_gt : 1 < r ^ 5 := one_lt_pow₀ (by omega : 1 < r) (by omega)
  have hexists_L : ∃ L : ℕ, 1 ≤ L ∧ n ^ 3 ≤ r ^ (5 * L) := by
    obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt (n ^ 3) hr5_gt
    refine ⟨max 1 L, le_max_left _ _, ?_⟩
    calc n ^ 3 ≤ (r ^ 5) ^ L := hL.le
      _ ≤ (r ^ 5) ^ max 1 L := Nat.pow_le_pow_right (by positivity) (le_max_right _ _)
      _ = r ^ (5 * max 1 L) := by rw [← pow_mul]
  let L := Nat.find hexists_L
  have hL_spec : 1 ≤ L ∧ n ^ 3 ≤ r ^ (5 * L) := Nat.find_spec hexists_L
  have hL_ge : 1 ≤ L := hL_spec.1
  have hL_pow : n ^ 3 ≤ r ^ (5 * L) := hL_spec.2
  have hL_upper : r ^ (5 * L) ≤ r ^ 5 * n ^ 3 := by
    by_cases hL1 : L = 1
    · rw [hL1, mul_one]
      exact Nat.le_mul_of_pos_right _ (pow_pos hn_pos 3)
    · have hLm1_lt : L - 1 < L := by omega
      have hnot : ¬ (1 ≤ L - 1 ∧ n ^ 3 ≤ r ^ (5 * (L - 1))) := Nat.find_min hexists_L hLm1_lt
      have hlt : r ^ (5 * (L - 1)) < n ^ 3 := by omega
      have hpow_eq : r ^ (5 * L) = r ^ 5 * r ^ (5 * (L - 1)) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hpow_eq]
      exact Nat.mul_le_mul_left _ hlt.le
  let t (j : ℕ) : ℝ := c * (n : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt j * (r : ℝ) ^ (-(j : ℝ) / 2)
  have ht_nonneg : ∀ j ∈ Finset.Icc 1 L, 0 ≤ t j := fun j _ ↦ by positivity
  have hn_one : 1 ≤ (4 * Δ ^ 2) ^ 5 * (n : ℝ) := by
    have hN2' : (1 : ℝ) / (4 * Δ ^ 2) ^ 5 < (n : ℝ) := lt_of_lt_of_le hN₂ (by exact_mod_cast hn2)
    have hpos : (0 : ℝ) < (4 * Δ ^ 2) ^ 5 := by positivity
    exact ((div_lt_iff₀' hpos).mp hN2').le
  have hthresh : (n : ℝ) ^ 2 / (4 * (r : ℝ) ^ L) + ∑ j ∈ Finset.Icc 1 L, t j ≤
      C * (n : ℝ) ^ (3 / 2 : ℝ) :=
    deLaVega_threshold_est hr hn_pos hL_pow hΔ_pos hc_pos.le hcS hn_one
  have hN3' : (r : ℝ) ^ 5 / δ₀ ^ 5 < (n : ℝ) := lt_of_lt_of_le hN₃ (by exact_mod_cast hn3)
  let q : ℝ := Real.exp (-α * (n : ℝ) / 2)
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_lt_one : q < 1 := Real.exp_lt_one_iff.mpr (by
    have : 0 < α * (n : ℝ) / 2 := by positivity
    linarith)
  have hexp_j : ∀ j ∈ Finset.Icc 1 L,
      (r : ℝ) ^ (j * n) * Real.exp (-2 * (t j) ^ 2 / hierVarianceBound r n j) ≤ q ^ j :=
    fun j hj ↦ deLaVega_exponent_est hr hn_pos (Finset.mem_Icc.mp hj).2 hL_upper
      hα_pos hδ₀_pos hα_eq hδ₀_eq hN3'
  have hgeom : ∑ j ∈ Finset.Icc 1 L, q ^ j ≤ q / (1 - q) :=
    deLaVega_geom_sum_le hq_pos.le hq_lt_one L
  have hq_eps : q / (1 - q) ≤ ε := by
    have hdist := hN₁ n hn1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hq_pos.le (sub_pos.mpr hq_lt_one).le)]
      at hdist
    exact hdist.le
  let Egood : Set (Digraph V) :=
    {D : Digraph V | (D.maxForwardArcCount : ℝ) ≤
      (n.choose 2 : ℝ) / 2 + C * (n : ℝ) ^ (3 / 2 : ℝ)}
  let Ebad : Set (Digraph V) :=
    {D : Digraph V | (n.choose 2 : ℝ) / 2 + C * (n : ℝ) ^ (3 / 2 : ℝ) <
      (D.maxForwardArcCount : ℝ)}
  have hbad_sub : Ebad ⊆
      {D : Digraph V | (n.choose 2 : ℝ) / 2 + (n : ℝ) ^ 2 / (4 * (r : ℝ) ^ L) +
        ∑ j ∈ Finset.Icc 1 L, t j < (D.maxForwardArcCount : ℝ)} := by
    intro D hD
    simp only [Ebad, Set.mem_ofPred_eq] at hD ⊢
    linarith [hthresh, hD]
  have hbad_le : (uniformTournamentMeasure V).real Ebad ≤ ε := by
    calc (uniformTournamentMeasure V).real Ebad
        ≤ (uniformTournamentMeasure V).real
            {D : Digraph V | (n.choose 2 : ℝ) / 2 + (n : ℝ) ^ 2 / (4 * (r : ℝ) ^ L) +
              ∑ j ∈ Finset.Icc 1 L, t j < (D.maxForwardArcCount : ℝ)} :=
            MeasureTheory.measureReal_mono hbad_sub (MeasureTheory.measure_ne_top _ _)
      _ ≤ ∑ j ∈ Finset.Icc 1 L,
            (r : ℝ) ^ (j * n) * Real.exp (-2 * (t j) ^ 2 / hierVarianceBound r n j) :=
            uniformTournamentMeasure_real_maxForwardArcCount_gt_le hr hL_ge ht_nonneg
      _ ≤ ∑ j ∈ Finset.Icc 1 L, q ^ j := Finset.sum_le_sum hexp_j
      _ ≤ q / (1 - q) := hgeom
      _ ≤ ε := hq_eps
  have hmeas_Ebad : MeasurableSet Ebad := by
    classical
    let _ : Fintype (Digraph V) := Fintype.ofEquiv (V → V → Bool)
      { toFun := fun f ↦ ⟨fun u v ↦ f u v = true⟩
        invFun := fun D u v ↦ decide (D.Adj u v)
        left_inv := fun f ↦ by ext u v; cases h : f u v <;> simp [h]
        right_inv := fun D ↦ by ext u v; simp }
    exact (Set.toFinite Ebad).measurableSet
  have hEgood_compl : Egood = Ebadᶜ := by
    ext D
    simp [Egood, Ebad]
  have hgood_eq : (uniformTournamentMeasure V).real Egood =
      1 - (uniformTournamentMeasure V).real Ebad := by
    rw [hEgood_compl, MeasureTheory.measureReal_compl hmeas_Ebad, MeasureTheory.probReal_univ]
  change 1 - ε ≤ (uniformTournamentMeasure V).real Egood
  linarith [hbad_le, hgood_eq]

/-- **General `r`-ary hierarchical concentration (asymptotic `Fin n` limit)**: for every `r ≥ 2`
and `C > deLaVegaConst r`,
`ℙ(α_fwd(D) ≤ n.choose 2 / 2 + C * n ^ (3 / 2)) → 1` as `n → ∞`. -/
theorem tendsto_uniformTournamentMeasure_real_maxForwardArcCount_le
    {r : ℕ} (hr : 2 ≤ r) {C : ℝ} (hC : deLaVegaConst r < C) :
    Tendsto (fun n : ℕ ↦ (uniformTournamentMeasure (Fin n)).real
      {D : Digraph (Fin n) | (D.maxForwardArcCount : ℝ) ≤
        (n.choose 2 : ℝ) / 2 + C * (n : ℝ) ^ (3 / 2 : ℝ)}) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_forall_uniformTournamentMeasure_real_maxForwardArcCount_le.{0}
    hr hC (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hlow := hN (Fin n) (by simpa using hn)
  simp only [Fintype.card_fin] at hlow
  have hup : (uniformTournamentMeasure (Fin n)).real
      {D : Digraph (Fin n) | (D.maxForwardArcCount : ℝ) ≤
        (n.choose 2 : ℝ) / 2 + C * (n : ℝ) ^ (3 / 2 : ℝ)} ≤ 1 :=
    (MeasureTheory.measureReal_mono (Set.subset_univ _)
      (MeasureTheory.measure_ne_top _ _)).trans_eq MeasureTheory.probReal_univ
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **De La Vega's theorem (uniform finite-set form for maximum forward-arc count)**: for every
`ε > 0`, there exists `N : ℕ` such that every finite vertex set `V` with `|V| ≥ N` satisfies
`ℙ(α_fwd(D) ≤ |V|.choose 2 / 2 + 1.73 * |V| ^ (3 / 2)) ≥ 1 - ε`. -/
theorem deLaVega_maxForwardArcCount.{u} {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (V : Type u) [Fintype V], N ≤ Fintype.card V →
      1 - ε ≤ (uniformTournamentMeasure V).real
        {D : Digraph V | (D.maxForwardArcCount : ℝ) ≤
          ((Fintype.card V).choose 2 : ℝ) / 2 + 1.73 * (Fintype.card V : ℝ) ^ (3 / 2 : ℝ)} :=
  exists_forall_uniformTournamentMeasure_real_maxForwardArcCount_le (r := 4) (by omega)
    deLaVegaConst_four_lt hε

/-- **De La Vega's theorem (uniform finite-set form for feedback arc number)**: for every
`ε > 0`, there exists `N : ℕ` such that every finite vertex set `V` with `|V| ≥ N` satisfies
`ℙ(β(D) ≥ |V|.choose 2 / 2 - 1.73 * |V| ^ (3 / 2)) ≥ 1 - ε`. -/
theorem deLaVega_feedbackArcNumber.{u} {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (V : Type u) [Fintype V], N ≤ Fintype.card V →
      1 - ε ≤ (uniformTournamentMeasure V).real
        {D : Digraph V | ((Fintype.card V).choose 2 : ℝ) / 2 -
          1.73 * (Fintype.card V : ℝ) ^ (3 / 2 : ℝ) ≤ (D.feedbackArcNumber : ℝ)} := by
  obtain ⟨N, hN⟩ := deLaVega_maxForwardArcCount.{u} hε
  refine ⟨N, fun V _ hnV ↦ ?_⟩
  have h_fwd := hN V hnV
  let E_fwd : Set (Digraph V) := {D : Digraph V | (D.maxForwardArcCount : ℝ) ≤
    ((Fintype.card V).choose 2 : ℝ) / 2 + 1.73 * (Fintype.card V : ℝ) ^ (3 / 2 : ℝ)}
  let E_fb : Set (Digraph V) := {D : Digraph V | ((Fintype.card V).choose 2 : ℝ) / 2 -
    1.73 * (Fintype.card V : ℝ) ^ (3 / 2 : ℝ) ≤ (D.feedbackArcNumber : ℝ)}
  have hae : ∀ᵐ D ∂uniformTournamentMeasure V, D.IsTournament :=
    ae_isTournament_uniformTournamentMeasure
  have hcongr : (uniformTournamentMeasure V).real E_fwd =
      (uniformTournamentMeasure V).real {D : Digraph V | D.IsTournament ∧ D ∈ E_fwd} := by
    refine MeasureTheory.measureReal_congr (hae.mono fun D hD ↦ ?_)
    simp [E_fwd, hD]
  have hsub : {D : Digraph V | D.IsTournament ∧ D ∈ E_fwd} ⊆ E_fb := by
    rintro D ⟨hT, hD⟩
    have hharary : D.maxForwardArcCount + D.feedbackArcNumber = D.arcCount :=
      hT.isLoopless.maxForwardArcCount_add_feedbackArcNumber_eq_arcCount
    have harc : D.arcCount = (Fintype.card V).choose 2 := hT.arcCount_eq_choose_two
    have hsum_real : (D.maxForwardArcCount : ℝ) + (D.feedbackArcNumber : ℝ) =
        ((Fintype.card V).choose 2 : ℝ) := by
      exact_mod_cast hharary.trans harc
    simp only [E_fwd, E_fb, Set.mem_ofPred_eq] at hD ⊢
    linarith
  have hmono : (uniformTournamentMeasure V).real E_fwd ≤
      (uniformTournamentMeasure V).real E_fb := by
    rw [hcongr]
    exact MeasureTheory.measureReal_mono hsub (MeasureTheory.measure_ne_top _ _)
  exact h_fwd.trans hmono

/-- **De La Vega's theorem (`Fin n` limit for maximum forward-arc count)**:
`ℙ(α_fwd(D) ≤ n.choose 2 / 2 + 1.73 * n ^ (3 / 2)) → 1` as `n → ∞`. -/
theorem tendsto_deLaVega_maxForwardArcCount :
    Tendsto (fun n : ℕ ↦ (uniformTournamentMeasure (Fin n)).real
      {D : Digraph (Fin n) | (D.maxForwardArcCount : ℝ) ≤
        (n.choose 2 : ℝ) / 2 + 1.73 * (n : ℝ) ^ (3 / 2 : ℝ)}) atTop (𝓝 1) :=
  tendsto_uniformTournamentMeasure_real_maxForwardArcCount_le (r := 4) (by omega)
    deLaVegaConst_four_lt

/-- **De La Vega's theorem (`Fin n` limit for feedback arc number)**:
`ℙ(β(D) ≥ n.choose 2 / 2 - 1.73 * n ^ (3 / 2)) → 1` as `n → ∞`. -/
theorem tendsto_deLaVega_feedbackArcNumber :
    Tendsto (fun n : ℕ ↦ (uniformTournamentMeasure (Fin n)).real
      {D : Digraph (Fin n) | (n.choose 2 : ℝ) / 2 - 1.73 * (n : ℝ) ^ (3 / 2 : ℝ) ≤
        (D.feedbackArcNumber : ℝ)}) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := deLaVega_feedbackArcNumber.{0} (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hlow := hN (Fin n) (by simpa using hn)
  simp only [Fintype.card_fin] at hlow
  have hup : (uniformTournamentMeasure (Fin n)).real
      {D : Digraph (Fin n) | (n.choose 2 : ℝ) / 2 - 1.73 * (n : ℝ) ^ (3 / 2 : ℝ) ≤
        (D.feedbackArcNumber : ℝ)} ≤ 1 :=
    (MeasureTheory.measureReal_mono (Set.subset_univ _)
      (MeasureTheory.measure_ne_top _ _)).trans_eq MeasureTheory.probReal_univ
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end AsymptoticsAndDeLaVega

/-! ### 4. Explicit Three-Vertex Evaluations -/

section FinThreeEvaluations

private lemma isAcyclic_of_isTournament_of_isTrans {V : Type*} {D : Digraph V}
    (hT : D.IsTournament) (htrans : IsTrans V D.Adj) : D.IsAcyclic :=
  (isAcyclic_iff).mpr ((hT.isTrans_iff_irrefl_transGen).mp htrans)

private lemma cycTournamentFinThree_eq_ofArcSet :
    cycTournamentFinThree =
      Digraph.ofArcSet ({(0, 1), (1, 2), (2, 0)} : Set (Fin 3 × Fin 3)) := by
  ext u v
  simp only [cycTournamentFinThree_adj, Digraph.ofArcSet_adj, Set.mem_insert_iff,
    Set.mem_singleton_iff, Prod.mk.injEq]

/-- Concrete evaluation on `Fin 3`: the transitive tournament `ofLinearOrder` has
`maxForwardArcCount = 3` and `feedbackArcNumber = 0`. -/
theorem fin_three_ofLinearOrder_feedback :
    (ofLinearOrder (inferInstance : LinearOrder (Fin 3))).maxForwardArcCount = 3 ∧
      (ofLinearOrder (inferInstance : LinearOrder (Fin 3))).feedbackArcNumber = 0 := by
  let T := ofLinearOrder (inferInstance : LinearOrder (Fin 3))
  have hT : T.IsTournament := isTournament_ofLinearOrder _
  have htrans : IsTrans (Fin 3) T.Adj := isTrans_ofLinearOrder _
  have hacyc : T.IsAcyclic := isAcyclic_of_isTournament_of_isTrans hT htrans
  have hfb : T.feedbackArcNumber = 0 := Digraph.feedbackArcNumber_eq_zero_iff.mpr hacyc
  have hharary : T.maxForwardArcCount + T.feedbackArcNumber = T.arcCount :=
    hT.isLoopless.maxForwardArcCount_add_feedbackArcNumber_eq_arcCount
  have harc : T.arcCount = 3 := by
    rw [hT.arcCount_eq_choose_two, Fintype.card_fin]
    norm_num
  change T.maxForwardArcCount = 3 ∧ T.feedbackArcNumber = 0
  exact ⟨by omega, hfb⟩

/-- Concrete evaluation on `Fin 3`: the cyclic 3-tournament `cycTournamentFinThree` has
`maxForwardArcCount = 2` and `feedbackArcNumber = 1`. -/
theorem fin_three_cycTournament_feedback :
    cycTournamentFinThree.maxForwardArcCount = 2 ∧
      cycTournamentFinThree.feedbackArcNumber = 1 := by
  rw [cycTournamentFinThree_eq_ofArcSet]
  exact ⟨maxForwardArcCount_cycle_fin_three, feedbackArcNumber_cycle_fin_three⟩

private lemma isTournament_fin_three_trichotomy {D : Digraph (Fin 3)} (hD : D.IsTournament) :
    D = cycTournamentFinThree ∨ D = cycTournamentFinThree.reverse ∨ D.IsAcyclic := by
  by_cases hcyc1 : D.Adj 0 1 ∧ D.Adj 1 2 ∧ ¬ D.Adj 0 2
  · left
    ext u v
    have h10 : ¬ D.Adj 1 0 := hD.isOriented.not_adj_symm hcyc1.1
    have h21 : ¬ D.Adj 2 1 := hD.isOriented.not_adj_symm hcyc1.2.1
    have h20 : D.Adj 2 0 := (hD.adj_iff_not_adj (by decide : (2 : Fin 3) ≠ 0)).mpr hcyc1.2.2
    have h00 : ¬ D.Adj 0 0 := hD.isLoopless 0
    have h11 : ¬ D.Adj 1 1 := hD.isLoopless 1
    have h22 : ¬ D.Adj 2 2 := hD.isLoopless 2
    fin_cases u <;> fin_cases v <;>
      simp [cycTournamentFinThree_adj, hcyc1, h10, h21, h20, h00, h11, h22]
  · by_cases hcyc2 : ¬ D.Adj 0 1 ∧ ¬ D.Adj 1 2 ∧ D.Adj 0 2
    · right; left
      ext u v
      have h10 : D.Adj 1 0 := (hD.adj_iff_not_adj (by decide : (1 : Fin 3) ≠ 0)).mpr hcyc2.1
      have h21 : D.Adj 2 1 := (hD.adj_iff_not_adj (by decide : (2 : Fin 3) ≠ 1)).mpr hcyc2.2.1
      have h20 : ¬ D.Adj 2 0 := hD.isOriented.not_adj_symm hcyc2.2.2
      have h00 : ¬ D.Adj 0 0 := hD.isLoopless 0
      have h11 : ¬ D.Adj 1 1 := hD.isLoopless 1
      have h22 : ¬ D.Adj 2 2 := hD.isLoopless 2
      fin_cases u <;> fin_cases v <;>
        simp [Digraph.reverse_adj, cycTournamentFinThree_adj, hcyc2, h10, h21, h20, h00, h11, h22]
    · right; right
      refine isAcyclic_of_isTournament_of_isTrans hD ⟨fun x y z hxy hyz ↦ ?_⟩
      have h10 : D.Adj 1 0 ↔ ¬ D.Adj 0 1 := hD.adj_iff_not_adj (by decide : (1 : Fin 3) ≠ 0)
      have h21 : D.Adj 2 1 ↔ ¬ D.Adj 1 2 := hD.adj_iff_not_adj (by decide : (2 : Fin 3) ≠ 1)
      have h20 : D.Adj 2 0 ↔ ¬ D.Adj 0 2 := hD.adj_iff_not_adj (by decide : (2 : Fin 3) ≠ 0)
      have h00 : ¬ D.Adj 0 0 := hD.isLoopless 0
      have h11 : ¬ D.Adj 1 1 := hD.isLoopless 1
      have h22 : ¬ D.Adj 2 2 := hD.isLoopless 2
      fin_cases x <;> fin_cases y <;> fin_cases z <;> simp_all

private lemma maxForwardArcCount_eq_two_iff_of_isTournament_fin_three
    {D : Digraph (Fin 3)} (hD : D.IsTournament) :
    D.maxForwardArcCount = 2 ↔ D = cycTournamentFinThree ∨ D = cycTournamentFinThree.reverse := by
  have hc3 : cycTournamentFinThree.maxForwardArcCount = 2 :=
    fin_three_cycTournament_feedback.1
  constructor
  · intro h2
    rcases isTournament_fin_three_trichotomy hD with rfl | rfl | hacyc
    · exact .inl rfl
    · exact .inr rfl
    · have hfb : D.feedbackArcNumber = 0 := Digraph.feedbackArcNumber_eq_zero_iff.mpr hacyc
      have hharary : D.maxForwardArcCount + D.feedbackArcNumber = D.arcCount :=
        hD.isLoopless.maxForwardArcCount_add_feedbackArcNumber_eq_arcCount
      have harc : D.arcCount = 3 := by
        rw [hD.arcCount_eq_choose_two, Fintype.card_fin]; norm_num
      omega
  · rintro (rfl | rfl)
    · exact hc3
    · rw [Digraph.maxForwardArcCount_reverse]
      exact hc3

/-- Exact `Fin 3` distribution: `ℙ(α_fwd(D) = 2) = 1 / 4` under `uniformTournamentMeasure`. -/
theorem uniformTournamentMeasure_real_fin_three_maxForwardArcCount_eq_two :
    (uniformTournamentMeasure (Fin 3)).real
      {D : Digraph (Fin 3) | D.maxForwardArcCount = 2} = 1 / 4 := by
  classical
  let _ : Fintype (Digraph (Fin 3)) := Fintype.ofEquiv (Fin 3 → Fin 3 → Bool)
    { toFun := fun f ↦ ⟨fun u v ↦ f u v = true⟩
      invFun := fun D u v ↦ decide (D.Adj u v)
      left_inv := fun f ↦ by ext u v; cases h : f u v <;> simp [h]
      right_inv := fun D ↦ by ext u v; simp }
  have hae : ∀ᵐ D ∂uniformTournamentMeasure (Fin 3), D.IsTournament :=
    ae_isTournament_uniformTournamentMeasure
  have hcongr : (uniformTournamentMeasure (Fin 3)).real
      {D : Digraph (Fin 3) | D.maxForwardArcCount = 2} =
      (uniformTournamentMeasure (Fin 3)).real
        ({cycTournamentFinThree} ∪ {cycTournamentFinThree.reverse}) := by
    refine MeasureTheory.measureReal_congr (hae.mono fun D hD ↦ ?_)
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]
    exact maxForwardArcCount_eq_two_iff_of_isTournament_fin_three hD
  have hne : cycTournamentFinThree ≠ cycTournamentFinThree.reverse := by
    intro h
    have h01 : cycTournamentFinThree.Adj 0 1 := by simp [cycTournamentFinThree_adj]
    have h10 : cycTournamentFinThree.reverse.Adj 0 1 := h ▸ h01
    simp [Digraph.reverse_adj, cycTournamentFinThree_adj] at h10
  have hdisj : Disjoint ({cycTournamentFinThree} : Set (Digraph (Fin 3)))
      {cycTournamentFinThree.reverse} := Set.disjoint_singleton.mpr hne
  have hm_rev : MeasurableSet ({cycTournamentFinThree.reverse} : Set (Digraph (Fin 3))) :=
    (Set.toFinite _).measurableSet
  rw [hcongr, MeasureTheory.measureReal_union hdisj hm_rev (MeasureTheory.measure_ne_top _ _)
    (MeasureTheory.measure_ne_top _ _)]
  have h1 : (uniformTournamentMeasure (Fin 3)).real {cycTournamentFinThree} = 1 / 8 := by
    rw [uniformTournamentMeasure_real_singleton_of_isTournament isTournament_cycTournamentFinThree,
      Fintype.card_fin]
    norm_num
  have h2 : (uniformTournamentMeasure (Fin 3)).real {cycTournamentFinThree.reverse} = 1 / 8 := by
    rw [uniformTournamentMeasure_real_singleton_of_isTournament
      (Digraph.isTournament_reverse_iff.mpr isTournament_cycTournamentFinThree), Fintype.card_fin]
    norm_num
  linarith

/-- Exact `Fin 3` distribution: `ℙ(α_fwd(D) = 3) = 3 / 4` under `uniformTournamentMeasure`. -/
theorem uniformTournamentMeasure_real_fin_three_maxForwardArcCount_eq_three :
    (uniformTournamentMeasure (Fin 3)).real
      {D : Digraph (Fin 3) | D.maxForwardArcCount = 3} = 3 / 4 := by
  classical
  let _ : Fintype (Digraph (Fin 3)) := Fintype.ofEquiv (Fin 3 → Fin 3 → Bool)
    { toFun := fun f ↦ ⟨fun u v ↦ f u v = true⟩
      invFun := fun D u v ↦ decide (D.Adj u v)
      left_inv := fun f ↦ by ext u v; cases h : f u v <;> simp [h]
      right_inv := fun D ↦ by ext u v; simp }
  have hae : ∀ᵐ D ∂uniformTournamentMeasure (Fin 3), D.IsTournament :=
    ae_isTournament_uniformTournamentMeasure
  have hcongr : (uniformTournamentMeasure (Fin 3)).real
      {D : Digraph (Fin 3) | D.maxForwardArcCount = 3} =
      (uniformTournamentMeasure (Fin 3)).real
        ({D : Digraph (Fin 3) | D.maxForwardArcCount = 2}ᶜ) := by
    refine MeasureTheory.measureReal_congr (hae.mono fun D hD ↦ ?_)
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
    rcases isTournament_fin_three_trichotomy hD with rfl | rfl | hacyc
    · have h2 : cycTournamentFinThree.maxForwardArcCount = 2 :=
        fin_three_cycTournament_feedback.1
      omega
    · have h2 : cycTournamentFinThree.reverse.maxForwardArcCount = 2 := by
        rw [Digraph.maxForwardArcCount_reverse]
        exact fin_three_cycTournament_feedback.1
      omega
    · have hfb : D.feedbackArcNumber = 0 := Digraph.feedbackArcNumber_eq_zero_iff.mpr hacyc
      have hharary : D.maxForwardArcCount + D.feedbackArcNumber = D.arcCount :=
        hD.isLoopless.maxForwardArcCount_add_feedbackArcNumber_eq_arcCount
      have harc : D.arcCount = 3 := by
        rw [hD.arcCount_eq_choose_two, Fintype.card_fin]; norm_num
      omega
  have hm : MeasurableSet ({D : Digraph (Fin 3) | D.maxForwardArcCount = 2}) :=
    (Set.toFinite _).measurableSet
  rw [hcongr, MeasureTheory.measureReal_compl hm, MeasureTheory.probReal_univ,
    uniformTournamentMeasure_real_fin_three_maxForwardArcCount_eq_two]
  norm_num

/-- Both De La Vega threshold events hold with probability `1` on `Fin 3`. -/
theorem uniformTournamentMeasure_real_fin_three_deLaVega :
    (uniformTournamentMeasure (Fin 3)).real
        {D : Digraph (Fin 3) | (D.maxForwardArcCount : ℝ) ≤
          ((3 : ℕ).choose 2 : ℝ) / 2 + 1.73 * (3 : ℝ) ^ (3 / 2 : ℝ)} = 1 ∧
      (uniformTournamentMeasure (Fin 3)).real
        {D : Digraph (Fin 3) | ((3 : ℕ).choose 2 : ℝ) / 2 -
          1.73 * (3 : ℝ) ^ (3 / 2 : ℝ) ≤ (D.feedbackArcNumber : ℝ)} = 1 := by
  have hsqrt3 : (1.7 : ℝ) < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h3pow : (3 : ℝ) ^ (3 / 2 : ℝ) = 3 * Real.sqrt 3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' (by norm_num) (by norm_num)]
    norm_num
  have hbound : (3 : ℝ) ≤ ((3 : ℕ).choose 2 : ℝ) / 2 + 1.73 * (3 : ℝ) ^ (3 / 2 : ℝ) := by
    rw [h3pow]
    norm_num
    nlinarith
  have hbound_fb : ((3 : ℕ).choose 2 : ℝ) / 2 - 1.73 * (3 : ℝ) ^ (3 / 2 : ℝ) ≤ 0 := by
    rw [h3pow]
    norm_num
    nlinarith
  have hae : ∀ᵐ D ∂uniformTournamentMeasure (Fin 3), D.IsTournament :=
    ae_isTournament_uniformTournamentMeasure
  have hf1_eq : (uniformTournamentMeasure (Fin 3)).real
      {D : Digraph (Fin 3) | (D.maxForwardArcCount : ℝ) ≤
        ((3 : ℕ).choose 2 : ℝ) / 2 + 1.73 * (3 : ℝ) ^ (3 / 2 : ℝ)} =
      (uniformTournamentMeasure (Fin 3)).real Set.univ := by
    refine MeasureTheory.measureReal_congr (hae.mono fun D hD ↦ ?_)
    have hle : (D.maxForwardArcCount : ℝ) ≤ 3 := by
      have harc : D.arcCount = 3 := by
        rw [hD.arcCount_eq_choose_two, Fintype.card_fin]; norm_num
      exact_mod_cast D.maxForwardArcCount_le_arcCount.trans_eq harc
    exact iff_true_intro (hle.trans hbound)
  have hf2_eq : (uniformTournamentMeasure (Fin 3)).real
      {D : Digraph (Fin 3) | ((3 : ℕ).choose 2 : ℝ) / 2 -
        1.73 * (3 : ℝ) ^ (3 / 2 : ℝ) ≤ (D.feedbackArcNumber : ℝ)} =
      (uniformTournamentMeasure (Fin 3)).real Set.univ := by
    refine MeasureTheory.measureReal_congr (Filter.Eventually.of_forall fun D ↦ ?_)
    exact iff_true_intro (hbound_fb.trans (Nat.cast_nonneg _))
  exact ⟨hf1_eq.trans MeasureTheory.probReal_univ, hf2_eq.trans MeasureTheory.probReal_univ⟩

/-- Non-vacuity check on `Fin 3`: exhibiting both a transitive tournament (`α_fwd = 3`, `β = 0`)
and a cyclic tournament (`α_fwd = 2`, `β = 1`). -/
example : ∃ T C : Digraph (Fin 3),
    T.IsTournament ∧ T.maxForwardArcCount = 3 ∧ T.feedbackArcNumber = 0 ∧
      C.IsTournament ∧ C.maxForwardArcCount = 2 ∧ C.feedbackArcNumber = 1 :=
  ⟨ofLinearOrder (inferInstance : LinearOrder (Fin 3)), cycTournamentFinThree,
    isTournament_ofLinearOrder _, fin_three_ofLinearOrder_feedback.1,
    fin_three_ofLinearOrder_feedback.2, isTournament_cycTournamentFinThree,
    fin_three_cycTournament_feedback.1, fin_three_cycTournament_feedback.2⟩

end FinThreeEvaluations

end Digraph

end PaperLib
