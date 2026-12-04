module

public import PaperLib.Probability.BrownianMotion.BrownianExcursion.CatalanTailBounds
public import PaperLib.Probability.BrownianMotion.BrownianExcursion.DyckConvergence
public import PaperLib.Probability.FunctionalLimit.Modulus

import PaperLib.Probability.RandomWalk.ReflectionPrinciple.BinaryTrajectory

/-!
# Pathwise Inorder-to-Łukasiewicz Coupling and Weak Convergence of Catalan Tree Excursions

This module transfers functional weak convergence from `uniformDyckMeasure n`
(`tendsto_uniformDyckMeasure`) to `uniformCatalanTreeMeasure n`:

1. **Deterministic pathwise coupling bound
   (`norm_normalizedInorderExcursion_sub_dyckExcursion_le`)**:
   using `inorderDepthPairs_spec`, for every binary tree `t` with `t.numNodes = n ≥ 1`
   and `w = lukasiewiczWord t ht`,
   `‖t.normalizedInorderExcursion - dyckExcursion n w‖ ≤`
   `((maxDepthImbalance t) : ℝ) / (2 * √(2 * n + 1)) + ((maxInorderHeight t) : ℝ) / (2 * n) +`
   `2 * (dyckExcursion n w).modulusOfContinuity ((((maxInorderHeight t) : ℝ) + 2) / (2 * n))`.
2. **Convergence in probability of the coupling distance
   (`tendsto_prob_coupling_dist_ge_zero`)**: combining the sub-Gaussian height tail
   (`measureReal_norm_ge_uniformCatalanTreeMeasure_le`), left–right depth balance
   (`tendsto_prob_maxDepthImbalance_ge_zero`), and path-space tightness of `uniformDyckMeasure`
   (`isTightMeasureSet_range_uniformDyckMeasure`) shows that
   `P_n(‖t.normalizedInorderExcursion - dyckExcursion n w_t‖ ≥ ε) → 0` for every `ε > 0`.
3. **Slutsky transfer on `C(unitInterval, ℝ)` (`tendsto_uniformCatalanTreeMeasure_of_dyck`)**:
   combining tightness of `uniformDyckMeasure` with a finite open-ball Lebesgue-number covering of
   compact sets yields `∫ g ∂uniformCatalanTreeMeasure n - ∫ g ∂uniformDyckMeasure n → 0` for
   every `g : C(unitInterval, ℝ) →ᵇ ℝ`, hence
   `Tendsto uniformCatalanTreeMeasure atTop (𝓝 stdBrownianExcursionMeasure)`.

## Main declarations

* `ProbabilityTheory.norm_normalizedInorderExcursion_sub_dyckExcursion_le`: deterministic uniform
  pathwise coupling estimate between the inorder height excursion and the Łukasiewicz Dyck
  excursion.
* `ProbabilityTheory.tendsto_uniformCatalanTreeMeasure_of_dyck`: weak convergence
  `Tendsto uniformCatalanTreeMeasure atTop (𝓝 stdBrownianExcursionMeasure)` under standard Lean
  axioms.

## Tags

Catalan binary tree, Łukasiewicz walk, pathwise coupling, Slutsky theorem, Brownian excursion
-/

public section

noncomputable section

open BoundedContinuousFunction Filter Finset MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BinaryTree ENNReal NNReal Topology

namespace PaperLib.BrownianExcursion

/-! ### 1. Deterministic Pathwise Coupling Bound -/

private lemma measure_finset_sum_apply_coupling {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

private lemma abs_sub_depth_le_maxDepthImbalance (t : BinaryTree Unit) {k : ℕ}
    (hk : k < 2 * t.numNodes + 1) :
    let p := (inorderDepthPairs t).getD k (0, 0, false)
    |((p.fst : ℝ) - (p.snd.fst : ℝ))| ≤ ((maxDepthImbalance t) : ℝ) := by
  have hk' : k < (inorderDepthPairs t).length := by
    rw [length_inorderDepthPairs]; exact hk
  have hget : (inorderDepthPairs t).getD k (0, 0, false) = (inorderDepthPairs t)[k] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk']; rfl
  dsimp only
  rw [hget]
  set p := (inorderDepthPairs t)[k]
  have hnat : Int.natAbs ((p.fst : ℤ) - (p.snd.fst : ℤ)) ≤ (maxDepthImbalance t) :=
    le_maxDepthImbalance_of_mem (List.getElem_mem hk')
  have habs : |((p.fst : ℝ) - (p.snd.fst : ℝ))| =
      ((Int.natAbs ((p.fst : ℤ) - (p.snd.fst : ℤ)) : ℕ) : ℝ) := by
    rw [← Int.cast_natCast (R := ℝ) p.fst, ← Int.cast_natCast (R := ℝ) p.snd.fst,
      ← Int.cast_sub, ← Int.cast_abs, ← Int.cast_natCast (R := ℝ), Int.natCast_natAbs]
  rw [habs]
  exact_mod_cast hnat

private lemma dyckExcursion_apply_one_of_lukasiewicz {n : ℕ} (hn : 1 ≤ n)
    {w : Fin (2 * n + 1) → Bool} (hw : w ∈ lukasiewiczWords n) :
    dyckExcursion n w 1 = 0 := by
  have h2n_pos : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * n)
  have hmem : ((2 * n : ℕ) : ℝ) / ((2 * n : ℕ) : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    rw [div_self h2n_pos.ne']; exact ⟨zero_le_one, le_rfl⟩
  have h1 : (⟨((2 * n : ℕ) : ℝ) / ((2 * n : ℕ) : ℝ), hmem⟩ : unitInterval) = 1 :=
    Subtype.ext (div_self h2n_pos.ne')
  rw [← h1, dyckExcursion_node_eval hn w le_rfl hmem]
  have hwalk0 : binaryWalkPos 0 w (2 * n) = 0 := by
    rcases mem_lukasiewiczWords.mp hw with ⟨hend, hnonneg⟩
    have hge := hnonneg (2 * n) le_rfl
    have hstep := binaryWalkPos_succ_of_lt 0 w (by omega : 2 * n < 2 * n + 1)
    have hstep_bd : binaryStep (w ⟨2 * n, by omega⟩) = 1 ∨
        binaryStep (w ⟨2 * n, by omega⟩) = -1 := by
      cases w ⟨2 * n, by omega⟩ <;> simp [binaryStep_false, binaryStep_true]
    omega
  rw [hwalk0, Int.cast_zero, zero_div]

private lemma inv_sqrt_sub_inv_sqrt_succ_le {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ 1 / Real.sqrt (2 * (n : ℝ)) - 1 / Real.sqrt (2 * (n : ℝ) + 1) ∧
      1 / Real.sqrt (2 * (n : ℝ)) - 1 / Real.sqrt (2 * (n : ℝ) + 1) ≤ 1 / (2 * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < 2 * (n : ℝ) := by exact_mod_cast (by omega : 0 < 2 * n)
  have h2n1_pos : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
  have hs0_pos : 0 < Real.sqrt (2 * (n : ℝ)) := Real.sqrt_pos.mpr hn_pos
  have hs1_pos : 0 < Real.sqrt (2 * (n : ℝ) + 1) := Real.sqrt_pos.mpr h2n1_pos
  have hs_le : Real.sqrt (2 * (n : ℝ)) ≤ Real.sqrt (2 * (n : ℝ) + 1) :=
    Real.sqrt_le_sqrt (by linarith)
  constructor
  · have := one_div_le_one_div_of_le hs0_pos hs_le
    linarith
  · have hdiff_le : Real.sqrt (2 * (n : ℝ) + 1) - Real.sqrt (2 * (n : ℝ)) ≤ 1 := by
      have hsq : (Real.sqrt (2 * (n : ℝ)) + 1) ^ 2 ≥ 2 * (n : ℝ) + 1 := by
        nlinarith [Real.sq_sqrt hn_pos.le, hs0_pos]
      nlinarith [Real.sq_sqrt h2n1_pos.le, hs1_pos]
    have hprod_ge : 2 * (n : ℝ) ≤ Real.sqrt (2 * (n : ℝ)) * Real.sqrt (2 * (n : ℝ) + 1) := by
      calc 2 * (n : ℝ)
          = Real.sqrt (2 * (n : ℝ)) * Real.sqrt (2 * (n : ℝ)) :=
            (Real.mul_self_sqrt hn_pos.le).symm
        _ ≤ Real.sqrt (2 * (n : ℝ)) * Real.sqrt (2 * (n : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left hs_le hs0_pos.le
    calc 1 / Real.sqrt (2 * (n : ℝ)) - 1 / Real.sqrt (2 * (n : ℝ) + 1)
        = (Real.sqrt (2 * (n : ℝ) + 1) - Real.sqrt (2 * (n : ℝ))) /
            (Real.sqrt (2 * (n : ℝ)) * Real.sqrt (2 * (n : ℝ) + 1)) := by
          field_simp [hs0_pos.ne', hs1_pos.ne']
      _ ≤ 1 / (Real.sqrt (2 * (n : ℝ)) * Real.sqrt (2 * (n : ℝ) + 1)) :=
          div_le_div_of_nonneg_right hdiff_le (by positivity)
      _ ≤ 1 / (2 * (n : ℝ)) := one_div_le_one_div_of_le hn_pos hprod_ge

private lemma abs_inorderExcursionNode_sub_dyck_le {n : ℕ} (hn : 1 ≤ n)
    (t : BinaryTree Unit) (ht : t.numNodes = n) {r : ℕ} (hr : r ≤ 2 * n + 2)
    (hmem : (r : ℝ) / (2 * (n : ℝ) + 2) ∈ Set.Icc (0 : ℝ) 1) :
    |t.inorderExcursionNode r -
        dyckExcursion n (lukasiewiczWord t ht)
          ⟨(r : ℝ) / (2 * (n : ℝ) + 2), hmem⟩| ≤
      ((maxDepthImbalance t) : ℝ) / (2 * Real.sqrt (2 * (n : ℝ) + 1)) +
        ((maxInorderHeight t) : ℝ) / (2 * (n : ℝ)) +
        (dyckExcursion n (lukasiewiczWord t ht)).modulusOfContinuity
          ((((maxInorderHeight t) : ℝ) + 2) / (2 * (n : ℝ))) := by
  set w := lukasiewiczWord t ht
  have hw : w ∈ lukasiewiczWords n := lukasiewiczWord_mem_lukasiewiczWords ht
  have hmod_nn : 0 ≤ (dyckExcursion n w).modulusOfContinuity
      ((((maxInorderHeight t) : ℝ) + 2) / (2 * (n : ℝ))) :=
    (dyckExcursion n w).modulusOfContinuity_nonneg _
  rcases r with _ | k
  · have h0 : (⟨((0 : ℕ) : ℝ) / (2 * (n : ℝ) + 2), hmem⟩ : unitInterval) = 0 := by
      apply Subtype.ext; simp
    rw [BinaryTree.inorderExcursionNode_zero, h0, dyckExcursion_apply_zero, sub_self, abs_zero]
    positivity
  · by_cases hk : k < 2 * n + 1
    · have hk_t : k < 2 * t.numNodes + 1 := by omega
      rw [BinaryTree.inorderExcursionNode_succ_of_lt t hk_t, ht]
      obtain ⟨hsum, hp_le, hwalk⟩ := inorderDepthPairs_spec t hk_t
      set q := (inorderDepthPairs t).getD k (0, 0, false)
      set dL := q.fst
      set dR := q.snd.fst
      set p := k + dL + (if q.snd.snd then 1 else 0)
      have hp_le_n : p ≤ 2 * n := by omega
      have hwalk_w : binaryWalkPos 0 w p = (dL : ℤ) := by
        rw [binaryWalkPos_lukasiewiczWord t ht p]; exact hwalk
      have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by exact_mod_cast (by omega : 0 < 2 * n)
      have h2n_cast : ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) := by push_cast; ring
      have hp_mem : (p : ℝ) / ((2 * n : ℕ) : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by positivity,
          (div_le_one (by rw [h2n_cast]; exact h2n_pos)).mpr (by exact_mod_cast hp_le_n)⟩
      let s₁ : unitInterval := ⟨((k + 1 : ℕ) : ℝ) / (2 * (n : ℝ) + 2), hmem⟩
      let s₂ : unitInterval := ⟨(p : ℝ) / ((2 * n : ℕ) : ℝ), hp_mem⟩
      have hdyck_s₂ : dyckExcursion n w s₂ = (dL : ℝ) / Real.sqrt (2 * (n : ℝ)) := by
        rw [dyckExcursion_node_eval hn w hp_le_n hp_mem, hwalk_w, Int.cast_natCast]
      have hdL_le_H : dL ≤ (maxInorderHeight t) := by
        have hmem_h : t.inorderHeights.getD k 0 ∈ t.inorderHeights := by
          have hlen : k < t.inorderHeights.length := by
            rw [BinaryTree.length_inorderHeights]; exact hk_t
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]
          exact List.getElem_mem hlen
        have hle := le_maxInorderHeight_of_mem hmem_h
        omega
      have himb : |((dL : ℝ) - (dR : ℝ))| ≤ ((maxDepthImbalance t) : ℝ) :=
        abs_sub_depth_le_maxDepthImbalance t hk_t
      have hdist_s : dist s₂ s₁ ≤ (((maxInorderHeight t) : ℝ) + 2) / (2 * (n : ℝ)) := by
        rw [Subtype.dist_eq, Real.dist_eq]
        dsimp only [s₁, s₂]
        rw [h2n_cast]
        have hsub_eq :
            (p : ℝ) / (2 * (n : ℝ)) - ((k + 1 : ℕ) : ℝ) / (2 * (n : ℝ) + 2) =
              (((p : ℝ) - (k : ℝ)) * (2 * (n : ℝ)) + (2 * (p : ℝ) - 2 * (n : ℝ))) /
                ((2 * (n : ℝ)) * (2 * (n : ℝ) + 2)) := by
          push_cast
          field_simp [h2n_pos.ne', (show 2 * (n : ℝ) + 2 ≠ 0 by positivity)]
          ring
        rw [hsub_eq, abs_div,
          abs_of_pos (by positivity : (0 : ℝ) < (2 * (n : ℝ)) * (2 * (n : ℝ) + 2))]
        have hpk_nn : 0 ≤ (p : ℝ) - (k : ℝ) := by
          have : k ≤ p := by dsimp [p]; omega
          have : (k : ℝ) ≤ (p : ℝ) := by exact_mod_cast this
          linarith
        have hpk_le : (p : ℝ) - (k : ℝ) ≤ ((maxInorderHeight t) : ℝ) + 1 := by
          have h1 : p ≤ k + (maxInorderHeight t) + 1 := by
            dsimp [p]; split_ifs <;> omega
          have h1r : (p : ℝ) ≤ (k : ℝ) + ((maxInorderHeight t) : ℝ) + 1 := by exact_mod_cast h1
          linarith
        have h2p_bd : |2 * (p : ℝ) - 2 * (n : ℝ)| ≤ 2 * (n : ℝ) := by
          have hp_r : (p : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hp_le_n
          rw [abs_le]
          constructor <;> linarith [Nat.cast_nonneg (α := ℝ) p]
        have hnum_le :
            |((p : ℝ) - (k : ℝ)) * (2 * (n : ℝ)) + (2 * (p : ℝ) - 2 * (n : ℝ))| ≤
              (((maxInorderHeight t) : ℝ) + 2) * (2 * (n : ℝ)) := by
          calc |((p : ℝ) - (k : ℝ)) * (2 * (n : ℝ)) + (2 * (p : ℝ) - 2 * (n : ℝ))|
              ≤ |((p : ℝ) - (k : ℝ)) * (2 * (n : ℝ))| + |2 * (p : ℝ) - 2 * (n : ℝ)| :=
                abs_add_le _ _
            _ = ((p : ℝ) - (k : ℝ)) * (2 * (n : ℝ)) + |2 * (p : ℝ) - 2 * (n : ℝ)| := by
                rw [abs_of_nonneg (mul_nonneg hpk_nn h2n_pos.le)]
            _ ≤ (((maxInorderHeight t) : ℝ) + 1) * (2 * (n : ℝ)) + 2 * (n : ℝ) := by
                nlinarith
            _ = (((maxInorderHeight t) : ℝ) + 2) * (2 * (n : ℝ)) := by ring
        calc |((p : ℝ) - (k : ℝ)) * (2 * (n : ℝ)) + (2 * (p : ℝ) - 2 * (n : ℝ))| /
              ((2 * (n : ℝ)) * (2 * (n : ℝ) + 2))
            ≤ ((((maxInorderHeight t) : ℝ) + 2) * (2 * (n : ℝ))) /
                ((2 * (n : ℝ)) * (2 * (n : ℝ) + 2)) :=
              div_le_div_of_nonneg_right hnum_le (by positivity)
          _ = (((maxInorderHeight t) : ℝ) + 2) / (2 * (n : ℝ) + 2) := by
              field_simp [h2n_pos.ne', (show 2 * (n : ℝ) + 2 ≠ 0 by positivity)]
          _ ≤ (((maxInorderHeight t) : ℝ) + 2) / (2 * (n : ℝ)) :=
              div_le_div_of_nonneg_left (by positivity) h2n_pos (by linarith)
      have hmod_s : |dyckExcursion n w s₂ - dyckExcursion n w s₁| ≤
          (dyckExcursion n w).modulusOfContinuity
            ((((maxInorderHeight t) : ℝ) + 2) / (2 * (n : ℝ))) := by
        simpa [Real.dist_eq] using
          ContinuousMap.dist_le_modulusOfContinuity (γ := dyckExcursion n w) (by positivity) hdist_s
      have hval_diff :
          |(t.inorderHeights.getD k 0 : ℝ) / (2 * Real.sqrt (2 * (n : ℝ) + 1)) -
              (dL : ℝ) / Real.sqrt (2 * (n : ℝ))| ≤
            ((maxDepthImbalance t) : ℝ) / (2 * Real.sqrt (2 * (n : ℝ) + 1)) +
              ((maxInorderHeight t) : ℝ) / (2 * (n : ℝ)) := by
        rw [hsum, Nat.cast_add]
        have hdecomp :
            ((dL : ℝ) + (dR : ℝ)) / (2 * Real.sqrt (2 * (n : ℝ) + 1)) -
              (dL : ℝ) / Real.sqrt (2 * (n : ℝ)) =
            ((dR : ℝ) - (dL : ℝ)) / (2 * Real.sqrt (2 * (n : ℝ) + 1)) -
              (dL : ℝ) * (1 / Real.sqrt (2 * (n : ℝ)) - 1 / Real.sqrt (2 * (n : ℝ) + 1)) := by
          ring
        rw [hdecomp]
        obtain ⟨hinv_nn, hinv_le⟩ := inv_sqrt_sub_inv_sqrt_succ_le hn
        have hterm1 :
            |((dR : ℝ) - (dL : ℝ)) / (2 * Real.sqrt (2 * (n : ℝ) + 1))| ≤
              ((maxDepthImbalance t) : ℝ) / (2 * Real.sqrt (2 * (n : ℝ) + 1)) := by
          rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.sqrt (2 * (n : ℝ) + 1)),
            abs_sub_comm]
          exact div_le_div_of_nonneg_right himb (by positivity)
        have hterm2 :
            |(dL : ℝ) * (1 / Real.sqrt (2 * (n : ℝ)) - 1 / Real.sqrt (2 * (n : ℝ) + 1))| ≤
              ((maxInorderHeight t) : ℝ) / (2 * (n : ℝ)) := by
          rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hinv_nn)]
          have hdL_r : (dL : ℝ) ≤ ((maxInorderHeight t) : ℝ) := by exact_mod_cast hdL_le_H
          calc (dL : ℝ) * (1 / Real.sqrt (2 * (n : ℝ)) - 1 / Real.sqrt (2 * (n : ℝ) + 1))
              ≤ ((maxInorderHeight t) : ℝ) * (1 / (2 * (n : ℝ))) :=
                mul_le_mul hdL_r hinv_le hinv_nn (Nat.cast_nonneg _)
            _ = ((maxInorderHeight t) : ℝ) / (2 * (n : ℝ)) := by ring
        calc |((dR : ℝ) - (dL : ℝ)) / (2 * Real.sqrt (2 * (n : ℝ) + 1)) -
                (dL : ℝ) * (1 / Real.sqrt (2 * (n : ℝ)) - 1 / Real.sqrt (2 * (n : ℝ) + 1))|
            ≤ |((dR : ℝ) - (dL : ℝ)) / (2 * Real.sqrt (2 * (n : ℝ) + 1))| +
                |(dL : ℝ) * (1 / Real.sqrt (2 * (n : ℝ)) - 1 / Real.sqrt (2 * (n : ℝ) + 1))| :=
              abs_sub _ _
          _ ≤ ((maxDepthImbalance t) : ℝ) / (2 * Real.sqrt (2 * (n : ℝ) + 1)) +
                ((maxInorderHeight t) : ℝ) / (2 * (n : ℝ)) := add_le_add hterm1 hterm2
      have htri :
          |(t.inorderHeights.getD k 0 : ℝ) / (2 * Real.sqrt (2 * (n : ℝ) + 1)) -
              dyckExcursion n w s₁| ≤
            |(t.inorderHeights.getD k 0 : ℝ) / (2 * Real.sqrt (2 * (n : ℝ) + 1)) -
                dyckExcursion n w s₂| +
              |dyckExcursion n w s₂ - dyckExcursion n w s₁| := by
        simpa [sub_add_sub_cancel] using abs_add_le
          ((t.inorderHeights.getD k 0 : ℝ) / (2 * Real.sqrt (2 * (n : ℝ) + 1)) -
            dyckExcursion n w s₂)
          (dyckExcursion n w s₂ - dyckExcursion n w s₁)
      rw [hdyck_s₂] at htri hmod_s
      linarith
    · have hk_eq : k + 1 = 2 * n + 2 := by omega
      have hge : 2 * t.numNodes + 2 ≤ k + 1 := by omega
      have h1 : (⟨((k + 1 : ℕ) : ℝ) / (2 * (n : ℝ) + 2), hmem⟩ : unitInterval) = 1 := by
        apply Subtype.ext
        dsimp only
        rw [hk_eq]
        push_cast
        exact div_self (by positivity)
      rw [BinaryTree.inorderExcursionNode_of_ge t hge, h1,
        dyckExcursion_apply_one_of_lukasiewicz hn hw, sub_self, abs_zero]
      positivity

/-- **Deterministic pathwise coupling bound** between the normalized inorder height excursion
`t.normalizedInorderExcursion` and the Łukasiewicz Dyck excursion
`dyckExcursion n (lukasiewiczWord t ht)`. -/
theorem norm_normalizedInorderExcursion_sub_dyckExcursion_le {n : ℕ} (hn : 1 ≤ n)
    (t : BinaryTree Unit) (ht : t.numNodes = n) :
    ‖t.normalizedInorderExcursion - dyckExcursion n (lukasiewiczWord t ht)‖ ≤
      ((maxDepthImbalance t) : ℝ) / (2 * Real.sqrt (2 * (n : ℝ) + 1)) +
        ((maxInorderHeight t) : ℝ) / (2 * (n : ℝ)) +
        2 * (dyckExcursion n (lukasiewiczWord t ht)).modulusOfContinuity
          ((((maxInorderHeight t) : ℝ) + 2) / (2 * (n : ℝ))) := by
  set w := lukasiewiczWord t ht
  have hw : w ∈ lukasiewiczWords n := lukasiewiczWord_mem_lukasiewiczWords ht
  have hmod_nn : 0 ≤ (dyckExcursion n w).modulusOfContinuity
      ((((maxInorderHeight t) : ℝ) + 2) / (2 * (n : ℝ))) :=
    (dyckExcursion n w).modulusOfContinuity_nonneg _
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun s ↦ ?_
  rw [ContinuousMap.sub_apply, Real.norm_eq_abs]
  rcases eq_or_lt_of_le s.property.right with hs1 | hs1
  · have hs_eq : s = 1 := Subtype.ext hs1
    rw [hs_eq, BinaryTree.normalizedInorderExcursion_apply_one,
      dyckExcursion_apply_one_of_lukasiewicz hn hw, sub_self, abs_zero]
    positivity
  · set M : ℕ := 2 * n + 2
    have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
    have hM_cast : (M : ℝ) = 2 * (n : ℝ) + 2 := by dsimp [M]; push_cast; ring
    set j : ℕ := ⌊(M : ℝ) * (s : ℝ)⌋₊
    have hMs_nn : 0 ≤ (M : ℝ) * (s : ℝ) := mul_nonneg hM_pos.le s.property.left
    have hj_lt : j < 2 * n + 2 := by
      have h1 : (j : ℝ) ≤ (M : ℝ) * (s : ℝ) := Nat.floor_le hMs_nn
      have h2 : (M : ℝ) * (s : ℝ) < (M : ℝ) * 1 := mul_lt_mul_of_pos_left hs1 hM_pos
      have hlt_M : j < M := Nat.cast_lt (α := ℝ).mp (h1.trans_lt (by simpa using h2))
      exact hlt_M
    have hs₁ : (j : ℝ) / (2 * (n : ℝ) + 2) ≤ (s : ℝ) := by
      rw [← hM_cast, div_le_iff₀ hM_pos, mul_comm]
      exact Nat.floor_le hMs_nn
    have hs₂ : (s : ℝ) ≤ ((j : ℝ) + 1) / (2 * (n : ℝ) + 2) := by
      rw [← hM_cast, le_div_iff₀ hM_pos, mul_comm]
      exact (Nat.lt_floor_add_one _).le
    have haff := BinaryTree.normalizedInorderExcursion_eq_affine_on_subinterval t
      (by omega : j < 2 * t.numNodes + 2) (by rw [ht]; exact hs₁) (by rw [ht]; exact hs₂)
    rw [ht] at haff
    set θ : ℝ := (2 * (n : ℝ) + 2) * (s : ℝ) - (j : ℝ)
    have hθ0 : 0 ≤ θ := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (n : ℝ) + 2)).mp hs₁
      dsimp [θ]; linarith
    have hθ1 : θ ≤ 1 := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (n : ℝ) + 2)).mp hs₂
      dsimp [θ]; linarith
    have hcomb :
        t.normalizedInorderExcursion s - dyckExcursion n w s =
          (1 - θ) * (t.inorderExcursionNode j - dyckExcursion n w s) +
            θ * (t.inorderExcursionNode (j + 1) - dyckExcursion n w s) := by
      rw [haff]; ring
    have hstep_bd : ∀ r : ℕ, r ≤ 2 * n + 2 →
        |(r : ℝ) / (2 * (n : ℝ) + 2) - (s : ℝ)| ≤ 1 / (2 * (n : ℝ) + 2) →
        |t.inorderExcursionNode r - dyckExcursion n w s| ≤
          ((maxDepthImbalance t) : ℝ) / (2 * Real.sqrt (2 * (n : ℝ) + 1)) +
            ((maxInorderHeight t) : ℝ) / (2 * (n : ℝ)) +
            2 * (dyckExcursion n w).modulusOfContinuity
              ((((maxInorderHeight t) : ℝ) + 2) / (2 * (n : ℝ))) := fun r hr hdist_r ↦ by
      have hrmem : (r : ℝ) / (2 * (n : ℝ) + 2) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by positivity,
          (div_le_one (by positivity : (0 : ℝ) < 2 * (n : ℝ) + 2)).mpr
            (by exact_mod_cast hr)⟩
      let sr : unitInterval := ⟨(r : ℝ) / (2 * (n : ℝ) + 2), hrmem⟩
      have hnod := abs_inorderExcursionNode_sub_dyck_le hn t ht hr hrmem
      have hdist_le : dist sr s ≤ (((maxInorderHeight t) : ℝ) + 2) / (2 * (n : ℝ)) := by
        rw [Subtype.dist_eq, Real.dist_eq]
        dsimp only [sr]
        have h1 : 1 / (2 * (n : ℝ) + 2) ≤ 1 / (2 * (n : ℝ)) :=
          one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0 < 2 * n)) (by linarith)
        have h2 : 1 / (2 * (n : ℝ)) ≤ (((maxInorderHeight t) : ℝ) + 2) / (2 * (n : ℝ)) :=
          div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) (maxInorderHeight t)])
            (by positivity)
        exact hdist_r.trans (h1.trans h2)
      have hmod_r : |dyckExcursion n w sr - dyckExcursion n w s| ≤
          (dyckExcursion n w).modulusOfContinuity
            ((((maxInorderHeight t) : ℝ) + 2) / (2 * (n : ℝ))) := by
        simpa [Real.dist_eq] using
          ContinuousMap.dist_le_modulusOfContinuity
            (γ := dyckExcursion n w) (by positivity) hdist_le
      have htri : |t.inorderExcursionNode r - dyckExcursion n w s| ≤
          |t.inorderExcursionNode r - dyckExcursion n w sr| +
            |dyckExcursion n w sr - dyckExcursion n w s| := by
        simpa [sub_add_sub_cancel] using abs_add_le
          (t.inorderExcursionNode r - dyckExcursion n w sr)
          (dyckExcursion n w sr - dyckExcursion n w s)
      linarith
    have hbd_j : |t.inorderExcursionNode j - dyckExcursion n w s| ≤
        ((maxDepthImbalance t) : ℝ) / (2 * Real.sqrt (2 * (n : ℝ) + 1)) +
          ((maxInorderHeight t) : ℝ) / (2 * (n : ℝ)) +
          2 * (dyckExcursion n w).modulusOfContinuity
            ((((maxInorderHeight t) : ℝ) + 2) / (2 * (n : ℝ))) := by
      refine hstep_bd j (by omega) ?_
      rw [abs_le]
      have hdiff : ((j : ℝ) + 1) / (2 * (n : ℝ) + 2) - (j : ℝ) / (2 * (n : ℝ) + 2) =
          1 / (2 * (n : ℝ) + 2) := by ring
      constructor <;> linarith
    have hbd_j1 : |t.inorderExcursionNode (j + 1) - dyckExcursion n w s| ≤
        ((maxDepthImbalance t) : ℝ) / (2 * Real.sqrt (2 * (n : ℝ) + 1)) +
          ((maxInorderHeight t) : ℝ) / (2 * (n : ℝ)) +
          2 * (dyckExcursion n w).modulusOfContinuity
            ((((maxInorderHeight t) : ℝ) + 2) / (2 * (n : ℝ))) := by
      refine hstep_bd (j + 1) (by omega) ?_
      rw [Nat.cast_add_one, abs_le]
      have hdiff : ((j : ℝ) + 1) / (2 * (n : ℝ) + 2) - (j : ℝ) / (2 * (n : ℝ) + 2) =
          1 / (2 * (n : ℝ) + 2) := by ring
      constructor <;> linarith
    rw [hcomb]
    calc |(1 - θ) * (t.inorderExcursionNode j - dyckExcursion n w s) +
            θ * (t.inorderExcursionNode (j + 1) - dyckExcursion n w s)|
        ≤ |(1 - θ) * (t.inorderExcursionNode j - dyckExcursion n w s)| +
            |θ * (t.inorderExcursionNode (j + 1) - dyckExcursion n w s)| := abs_add_le _ _
      _ = (1 - θ) * |t.inorderExcursionNode j - dyckExcursion n w s| +
            θ * |t.inorderExcursionNode (j + 1) - dyckExcursion n w s| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hθ0]
      _ ≤ (1 - θ) * (((maxDepthImbalance t) : ℝ) / (2 * Real.sqrt (2 * (n : ℝ) + 1)) +
              ((maxInorderHeight t) : ℝ) / (2 * (n : ℝ)) +
              2 * (dyckExcursion n w).modulusOfContinuity
                ((((maxInorderHeight t) : ℝ) + 2) / (2 * (n : ℝ)))) +
            θ * (((maxDepthImbalance t) : ℝ) / (2 * Real.sqrt (2 * (n : ℝ) + 1)) +
              ((maxInorderHeight t) : ℝ) / (2 * (n : ℝ)) +
              2 * (dyckExcursion n w).modulusOfContinuity
                ((((maxInorderHeight t) : ℝ) + 2) / (2 * (n : ℝ)))) :=
          add_le_add (mul_le_mul_of_nonneg_left hbd_j (by linarith))
            (mul_le_mul_of_nonneg_left hbd_j1 hθ0)
      _ = ((maxDepthImbalance t) : ℝ) / (2 * Real.sqrt (2 * (n : ℝ) + 1)) +
            ((maxInorderHeight t) : ℝ) / (2 * (n : ℝ)) +
            2 * (dyckExcursion n w).modulusOfContinuity
              ((((maxInorderHeight t) : ℝ) + 2) / (2 * (n : ℝ))) := by ring

/-! ### 2. Convergence in Probability of the Coupling Distance -/

private def treeDyckExcursion (n : ℕ) (t : BinaryTree Unit) : C(unitInterval, ℝ) :=
  if h : t.numNodes = n then dyckExcursion n (lukasiewiczWord t h) else 0

private lemma treeDyckExcursion_eq {n : ℕ} {t : BinaryTree Unit} (ht : t.numNodes = n) :
    treeDyckExcursion n t = dyckExcursion n (lukasiewiczWord t ht) := by
  simp [treeDyckExcursion, ht]

private lemma sum_trees_treeDyckExcursion (n : ℕ) (F : C(unitInterval, ℝ) → ℝ) :
    ∑ t ∈ BinaryTree.treesOfNumNodesEq n, F (treeDyckExcursion n t) =
      ∑ w ∈ lukasiewiczWords n, F (dyckExcursion n w) := by
  refine Finset.sum_bij
    (fun t ht ↦ lukasiewiczWord t (BinaryTree.mem_treesOfNumNodesEq.mp ht))
    ?_ ?_ ?_ ?_
  · intro t ht
    exact lukasiewiczWord_mem_lukasiewiczWords (BinaryTree.mem_treesOfNumNodesEq.mp ht)
  · intro t₁ ht₁ t₂ ht₂ heq
    have hinj := (treeLukasiewiczEquiv n).injective
      (Subtype.ext (by simpa [treeLukasiewiczEquiv_apply_val] using heq) :
        treeLukasiewiczEquiv n ⟨t₁, ht₁⟩ = treeLukasiewiczEquiv n ⟨t₂, ht₂⟩)
    exact congrArg Subtype.val hinj
  · intro w hw
    set t := (treeLukasiewiczEquiv n).symm ⟨w, hw⟩
    refine ⟨t.val, t.property, ?_⟩
    have hrinv := congrArg Subtype.val ((treeLukasiewiczEquiv n).apply_symm_apply ⟨w, hw⟩)
    rwa [treeLukasiewiczEquiv_apply_val] at hrinv
  · intro t ht
    rw [treeDyckExcursion_eq (BinaryTree.mem_treesOfNumNodesEq.mp ht)]

private lemma card_trees_filter_treeDyckExcursion (n : ℕ) (P : C(unitInterval, ℝ) → Prop)
    [DecidablePred P] :
    ((BinaryTree.treesOfNumNodesEq n).filter fun t ↦ P (treeDyckExcursion n t)).card =
      ((lukasiewiczWords n).filter fun w ↦ P (dyckExcursion n w)).card := by
  have hsum := sum_trees_treeDyckExcursion n (fun γ ↦ if P γ then (1 : ℝ) else 0)
  simp only [Finset.sum_boole] at hsum
  exact_mod_cast hsum

private lemma uniformDyckMeasure_apply_eq_card (n : ℕ) (S : Set C(unitInterval, ℝ))
    (hS : MeasurableSet S) [DecidablePred (· ∈ S)] :
    (uniformDyckMeasure n : Measure C(unitInterval, ℝ)) S =
      (catalan n : ℝ≥0∞)⁻¹ *
        (((lukasiewiczWords n).filter fun w ↦ dyckExcursion n w ∈ S).card : ℝ≥0∞) := by
  rw [coe_uniformDyckMeasure, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    measure_finset_sum_apply_coupling]
  congr 1
  have hterm : ∀ w ∈ lukasiewiczWords n,
      (Measure.dirac (dyckExcursion n w) : Measure C(unitInterval, ℝ)) S =
        if dyckExcursion n w ∈ S then 1 else 0 := fun w _ ↦ by
    rw [Measure.dirac_apply' _ hS]
    by_cases hmem : dyckExcursion n w ∈ S <;> simp [hmem]
  rw [Finset.sum_congr rfl hterm, Finset.sum_boole]

private lemma tendsto_prob_coupling_dist_ge_zero {ε : ℝ} (hε : 0 < ε) :
    Tendsto
      (fun n : ℕ ↦ (catalan n : ℝ)⁻¹ *
        (((BinaryTree.treesOfNumNodesEq n).filter fun t ↦
            ε ≤ ‖t.normalizedInorderExcursion - treeDyckExcursion n t‖).card : ℝ))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  -- Event 1: choose `M ≥ 1` so the height tail `16 * exp (-((M/2)^2)/32) < η / 3`
  obtain ⟨M, hM_ge1, hM_tail⟩ :
      ∃ M : ℝ, 1 ≤ M ∧ 16 * Real.exp (-((M / 2) ^ 2) / 32) < η / 3 := by
    have hlim : Tendsto (fun x : ℝ ↦ 16 * Real.exp (-((x / 2) ^ 2) / 32)) atTop (𝓝 0) := by
      have harg : Tendsto (fun x : ℝ ↦ -((x / 2) ^ 2) / 32) atTop atBot := by
        have hsq : Tendsto (fun x : ℝ ↦ (x / 2) ^ 2) atTop atTop :=
          (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
            (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))
        exact (tendsto_neg_atTop_atBot.comp hsq).atBot_div_const (by norm_num)
      simpa using (Real.tendsto_exp_atBot.comp harg).const_mul 16
    obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hlim (η / 3)
      (by positivity))
    refine ⟨max 1 M₀, le_max_left _ _, ?_⟩
    have h := hM₀ (max 1 M₀) (le_max_right _ _)
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h
    exact h
  -- Event 2: depth imbalance tail `< η / 3` for `n ≥ N₂`
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp
    (tendsto_prob_maxDepthImbalance_ge_zero (show 0 < 2 * ε / 3 by positivity))
    (η / 3) (by positivity)
  -- Event 3: modulus tail of `uniformDyckMeasure` `≤ η / 4` for all `n`
  have htight_mod :=
    (MeasureTheory.isTightMeasureSet_continuousMap_unitInterval_iff_eval_zero_and_modulus.mp
      isTightMeasureSet_range_uniformDyckMeasure).right
  obtain ⟨δ, hδ_pos, hδ_bd⟩ := htight_mod (ε / 6) (by positivity)
    (ENNReal.ofReal (η / 4)) (ENNReal.ofReal_pos.mpr (by positivity))
  -- Large `n` so `(M * √(2n+1) + 2) / (2n) ≤ δ` and `M * √(2n+1) / (2n) < ε / 3`
  have hratio_lim :
      Tendsto (fun n : ℕ ↦ (M * Real.sqrt (2 * (n : ℝ) + 1) + 2) / (2 * (n : ℝ))) atTop (𝓝 0) := by
    have hsq_lim : Tendsto (fun n : ℕ ↦ (2 * M + 2) / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      have h2 := h1.const_mul (2 * M + 2)
      rw [mul_zero] at h2
      exact h2.congr fun n ↦ by ring
    refine squeeze_zero' (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ by positivity⟩)
      (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩) hsq_lim
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hsq_n : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hsq_le : Real.sqrt (2 * (n : ℝ) + 1) ≤ 2 * Real.sqrt (n : ℝ) := by
      have h1 : 2 * (n : ℝ) + 1 ≤ 4 * (n : ℝ) := by
        linarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]
      calc Real.sqrt (2 * (n : ℝ) + 1)
          ≤ Real.sqrt (4 * (n : ℝ)) := Real.sqrt_le_sqrt h1
        _ = 2 * Real.sqrt (n : ℝ) := by
            rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    have h1_le_sqn : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
    have hnum : M * Real.sqrt (2 * (n : ℝ) + 1) + 2 ≤ (2 * M + 2) * Real.sqrt (n : ℝ) := by
      nlinarith
    calc (M * Real.sqrt (2 * (n : ℝ) + 1) + 2) / (2 * (n : ℝ))
        ≤ ((2 * M + 2) * Real.sqrt (n : ℝ)) / (2 * (n : ℝ)) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ ((2 * M + 2) * Real.sqrt (n : ℝ)) / (n : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hn_pos (by linarith)
      _ = (2 * M + 2) / Real.sqrt (n : ℝ) := by
          field_simp [hn_pos.ne', hsq_n.ne']
          exact Real.sq_sqrt hn_pos.le
  obtain ⟨N₃, hN₃⟩ := Metric.tendsto_atTop.mp hratio_lim (min δ (ε / 3))
    (lt_min hδ_pos (by positivity))
  refine ⟨max (max N₂ N₃) 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hcat_pos : (0 : ℝ) < (catalan n : ℝ) := by
    have h := succ_mul_catalan_eq_centralBinom n
    exact_mod_cast Nat.pos_of_mul_pos_left (h ▸ Nat.centralBinom_pos n)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  let T_all := BinaryTree.treesOfNumNodesEq n
  let T_bad := T_all.filter fun t ↦ ε ≤ ‖t.normalizedInorderExcursion - treeDyckExcursion n t‖
  let T₁ := T_all.filter fun t ↦ M / 2 ≤ ‖t.normalizedInorderExcursion‖
  let T₂ := T_all.filter fun t ↦
    (2 * ε / 3) * Real.sqrt (2 * (n : ℝ) + 1) ≤ ((maxDepthImbalance t) : ℝ)
  let T₃ := T_all.filter fun t ↦ ε / 6 ≤ (treeDyckExcursion n t).modulusOfContinuity δ
  have hratio_lt : (M * Real.sqrt (2 * (n : ℝ) + 1) + 2) / (2 * (n : ℝ)) < min δ (ε / 3) := by
    have h := hN₃ n (by omega)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
  have hsub : T_bad ⊆ T₁ ∪ (T₂ ∪ T₃) := by
    intro t ht
    rcases Finset.mem_filter.mp ht with ⟨ht_mem, hdist_ge⟩
    have ht_num : t.numNodes = n := BinaryTree.mem_treesOfNumNodesEq.mp ht_mem
    rw [Finset.mem_union, Finset.mem_union]
    by_contra hnot
    push Not at hnot
    have h1 : ‖t.normalizedInorderExcursion‖ < M / 2 := by
      by_contra hge
      exact hnot.left (Finset.mem_filter.mpr ⟨ht_mem, le_of_not_gt hge⟩)
    have h2 : ((maxDepthImbalance t) : ℝ) < (2 * ε / 3) * Real.sqrt (2 * (n : ℝ) + 1) := by
      by_contra hge
      exact hnot.right.left (Finset.mem_filter.mpr ⟨ht_mem, le_of_not_gt hge⟩)
    have h3 : (treeDyckExcursion n t).modulusOfContinuity δ < ε / 6 := by
      by_contra hge
      exact hnot.right.right (Finset.mem_filter.mpr ⟨ht_mem, le_of_not_gt hge⟩)
    have hH_lt : ((maxInorderHeight t) : ℝ) < M * Real.sqrt (2 * (n : ℝ) + 1) := by
      rw [norm_normalizedInorderExcursion_eq_maxHeight, ht_num,
        div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.sqrt (2 * (n : ℝ) + 1))] at h1
      linarith
    have hstep_δ : (((maxInorderHeight t) : ℝ) + 2) / (2 * (n : ℝ)) ≤ δ :=
      (div_le_div_of_nonneg_right (by linarith) (by positivity)).trans
        (hratio_lt.trans_le (min_le_left _ _)).le
    have hH_div : ((maxInorderHeight t) : ℝ) / (2 * (n : ℝ)) < ε / 3 :=
      (div_lt_div_of_pos_right (by linarith) (by exact_mod_cast (by omega : 0 < 2 * n))).trans
        (hratio_lt.trans_le (min_le_right _ _))
    have hD_div : ((maxDepthImbalance t) : ℝ) / (2 * Real.sqrt (2 * (n : ℝ) + 1)) < ε / 3 := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.sqrt (2 * (n : ℝ) + 1))]
      linarith
    have hcoup := norm_normalizedInorderExcursion_sub_dyckExcursion_le hn1 t ht_num
    rw [← treeDyckExcursion_eq ht_num] at hcoup
    have hmod_le := (treeDyckExcursion n t).modulusOfContinuity_mono hstep_δ
    linarith
  have hcard_le : (T_bad.card : ℝ) ≤ (T₁.card : ℝ) + (T₂.card : ℝ) + (T₃.card : ℝ) := by
    have hnat : T_bad.card ≤ T₁.card + T₂.card + T₃.card := by
      have h1 : T_bad.card ≤ T₁.card + (T₂.card + T₃.card) :=
        (Finset.card_le_card hsub).trans
          ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
      omega
    exact_mod_cast hnat
  -- Bound each of the 3 terms
  have hterm1 : (catalan n : ℝ)⁻¹ * (T₁.card : ℝ) < η / 3 := by
    have hmeas_eq :
        (uniformCatalanTreeMeasure n : Measure C(unitInterval, ℝ)).real
            {e | M / 2 ≤ ‖e‖} =
          (catalan n : ℝ)⁻¹ * (T₁.card : ℝ) := by
      have hset : MeasurableSet {e : C(unitInterval, ℝ) | M / 2 ≤ ‖e‖} :=
        (isClosed_le continuous_const continuous_norm).measurableSet
      have hint := integral_uniformCatalanTreeMeasure n
        (Set.indicator {e : C(unitInterval, ℝ) | M / 2 ≤ ‖e‖} (1 : C(unitInterval, ℝ) → ℝ))
      rw [integral_indicator_one hset] at hint
      rw [hint]
      congr 1
      rw [Finset.sum_indicator_eq_sum_filter]
      simp only [Pi.one_apply, Finset.sum_const, nsmul_eq_mul, mul_one, Set.mem_ofPred_eq, T₁,
        T_all]
    rw [← hmeas_eq]
    exact (measureReal_norm_ge_uniformCatalanTreeMeasure_le n (by positivity)).trans_lt hM_tail
  have hterm2 : (catalan n : ℝ)⁻¹ * (T₂.card : ℝ) < η / 3 := by
    have h := hN₂ n (by omega)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
  have hterm3 : (catalan n : ℝ)⁻¹ * (T₃.card : ℝ) ≤ η / 4 := by
    classical
    have hcard_eq : T₃.card =
        ((lukasiewiczWords n).filter
          fun w ↦ ε / 6 ≤ (dyckExcursion n w).modulusOfContinuity δ).card :=
      card_trees_filter_treeDyckExcursion n (fun γ ↦ ε / 6 ≤ γ.modulusOfContinuity δ)
    have hset_meas : MeasurableSet {γ : C(unitInterval, ℝ) | ε / 6 ≤ γ.modulusOfContinuity δ} :=
      measurableSet_le measurable_const (ContinuousMap.measurable_modulusOfContinuity δ)
    have hbd := hδ_bd (uniformDyckMeasure n : Measure _) ⟨n, rfl⟩
    rw [uniformDyckMeasure_apply_eq_card n _ hset_meas] at hbd
    have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbd
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (by positivity)] at htoReal
    simpa only [hcard_eq, Set.mem_ofPred_eq] using htoReal
  have hsum_le :
      (catalan n : ℝ)⁻¹ * (T_bad.card : ℝ) ≤
        (catalan n : ℝ)⁻¹ * (T₁.card : ℝ) + (catalan n : ℝ)⁻¹ * (T₂.card : ℝ) +
          (catalan n : ℝ)⁻¹ * (T₃.card : ℝ) := by
    have := mul_le_mul_of_nonneg_left hcard_le (inv_nonneg.mpr hcat_pos.le)
    linarith
  linarith

/-! ### 3. Slutsky Transfer and Weak Convergence of `uniformCatalanTreeMeasure` -/

private lemma exists_radius_of_compact_continuous {X : Type*} [MetricSpace X]
    {K : Set X} (hK : IsCompact K) (g : X →ᵇ ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ u ∈ K, ∀ v : X, dist v u < r → |g v - g u| < ε := by
  have hex : ∀ x ∈ K, ∃ rx > 0, ∀ y : X, dist y x < 2 * rx → |g y - g x| < ε / 2 := fun x _ ↦ by
    obtain ⟨d, hd_pos, hd⟩ := Metric.continuousAt_iff.mp g.continuous.continuousAt (ε / 2)
      (half_pos hε)
    refine ⟨d / 2, half_pos hd_pos, fun y hy ↦ ?_⟩
    have h := hd (by linarith : dist y x < d)
    rwa [Real.dist_eq] at h
  choose rf hrf_pos hrf using hex
  have hcover : K ⊆ ⋃ x : K, Metric.ball x.val (rf x.val x.property) := fun x hx ↦
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hrf_pos x hx)⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun x : K ↦ Metric.ball x.val (rf x.val x.property))
    (fun _ ↦ Metric.isOpen_ball) hcover
  rcases s.eq_empty_or_nonempty with rfl | hsne
  · refine ⟨1, zero_lt_one, fun u hu _ _ ↦ ?_⟩
    exfalso
    simpa using hs hu
  · let R_set := s.image fun x : K ↦ rf x.val x.property
    have hRne : R_set.Nonempty := hsne.image _
    refine ⟨R_set.min' hRne, ?_, fun u hu v hv ↦ ?_⟩
    · rcases Finset.mem_image.mp (R_set.min'_mem hRne) with ⟨x, _, heq⟩
      rw [← heq]
      exact hrf_pos x.val x.property
    · obtain ⟨x, hx_s, hu_ball⟩ := Set.mem_iUnion₂.mp (hs hu)
      have hmin_le : R_set.min' hRne ≤ rf x.val x.property :=
        R_set.min'_le _ (Finset.mem_image_of_mem _ hx_s)
      have hdu : dist u x.val < rf x.val x.property := Metric.mem_ball.mp hu_ball
      have hdv : dist v x.val < 2 * rf x.val x.property :=
        (dist_triangle v u x.val).trans_lt (by linarith)
      have hgu : |g u - g x.val| < ε / 2 :=
        hrf x.val x.property u (by linarith [hrf_pos x.val x.property])
      have hgv : |g v - g x.val| < ε / 2 := hrf x.val x.property v hdv
      have htri : |g v - g u| ≤ |g v - g x.val| + |g u - g x.val| := by
        have heq : g v - g u = (g v - g x.val) - (g u - g x.val) := by ring
        rw [heq]; exact abs_sub _ _
      linarith

/-- **Weak convergence of uniform Catalan binary tree excursions to the standard Brownian
excursion**: proved under standard Lean axioms by transferring `tendsto_uniformDyckMeasure`
across the inorder-to-Łukasiewicz pathwise coupling. -/
theorem tendsto_uniformCatalanTreeMeasure_of_dyck :
    Tendsto uniformCatalanTreeMeasure atTop (𝓝 stdBrownianExcursionMeasure) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro g
  have hdyck :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp tendsto_uniformDyckMeasure) g
  have hdiff_zero :
      Tendsto
        (fun n : ℕ ↦
          (∫ e, g e ∂(uniformCatalanTreeMeasure n : Measure C(unitInterval, ℝ))) -
            (∫ e, g e ∂(uniformDyckMeasure n : Measure C(unitInterval, ℝ))))
        atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    set C_g : ℝ := ‖g‖ + 1
    have hCg_pos : 0 < C_g := by positivity
    have hg_diff_bd : ∀ x y : C(unitInterval, ℝ), |g x - g y| ≤ 2 * C_g := fun x y ↦ by
      have hx := BoundedContinuousFunction.norm_coe_le_norm g x
      have hy := BoundedContinuousFunction.norm_coe_le_norm g y
      rw [Real.norm_eq_abs] at hx hy
      linarith [abs_sub (g x) (g y)]
    -- Extract compact `K` carrying `≥ 1 - ε / (8 * C_g)` of every `uniformDyckMeasure n`
    obtain ⟨K, hK_comp, hK_mass⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
      isTightMeasureSet_range_uniformDyckMeasure (ENNReal.ofReal (ε / (8 * C_g)))
      (ENNReal.ofReal_pos.mpr (by positivity))
    obtain ⟨r, hr_pos, hr_cont⟩ := exists_radius_of_compact_continuous hK_comp g (half_pos hε)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_prob_coupling_dist_ge_zero hr_pos)
      (ε / (8 * C_g)) (by positivity)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, integral_uniformCatalanTreeMeasure, integral_uniformDyckMeasure,
      ← sum_trees_treeDyckExcursion n g, ← mul_sub, ← Finset.sum_sub_distrib]
    have hcat_pos : (0 : ℝ) < (catalan n : ℝ) := by
      have h := succ_mul_catalan_eq_centralBinom n
      exact_mod_cast Nat.pos_of_mul_pos_left (h ▸ Nat.centralBinom_pos n)
    classical
    let T_all := BinaryTree.treesOfNumNodesEq n
    let T_good := T_all.filter fun t ↦
      treeDyckExcursion n t ∈ K ∧ ‖t.normalizedInorderExcursion - treeDyckExcursion n t‖ < r
    let T_outK := T_all.filter fun t ↦ treeDyckExcursion n t ∉ K
    let T_far := T_all.filter fun t ↦
      r ≤ ‖t.normalizedInorderExcursion - treeDyckExcursion n t‖
    have hterm_le : ∀ t ∈ T_all,
        |g t.normalizedInorderExcursion - g (treeDyckExcursion n t)| ≤
          (ε / 2) +
            (if treeDyckExcursion n t ∉ K then 2 * C_g else 0) +
            (if r ≤ ‖t.normalizedInorderExcursion - treeDyckExcursion n t‖ then 2 * C_g else 0) :=
      fun t _ ↦ by
        by_cases hK : treeDyckExcursion n t ∈ K
        · by_cases hdist : ‖t.normalizedInorderExcursion - treeDyckExcursion n t‖ < r
          · have hlt := hr_cont (treeDyckExcursion n t) hK t.normalizedInorderExcursion
              (by simpa [dist_eq_norm] using hdist)
            simp only [hK, not_true_eq_false, ↓reduceIte, not_le.mpr hdist, add_zero]
            exact hlt.le
          · have hge : r ≤ ‖t.normalizedInorderExcursion - treeDyckExcursion n t‖ :=
              le_of_not_gt hdist
            simp only [hK, not_true_eq_false, ↓reduceIte, hge, add_zero]
            linarith [hg_diff_bd t.normalizedInorderExcursion (treeDyckExcursion n t)]
        · simp only [hK, not_false_eq_true, ↓reduceIte]
          have hnn : (0 : ℝ) ≤
              if r ≤ ‖t.normalizedInorderExcursion - treeDyckExcursion n t‖ then 2 * C_g
              else 0 := by
            split_ifs <;> positivity
          linarith [hg_diff_bd t.normalizedInorderExcursion (treeDyckExcursion n t)]
    have hsum_bd :
        |(catalan n : ℝ)⁻¹ * ∑ t ∈ T_all,
            (g t.normalizedInorderExcursion - g (treeDyckExcursion n t))| ≤
          ε / 2 +
            (2 * C_g) * ((catalan n : ℝ)⁻¹ * (T_outK.card : ℝ)) +
            (2 * C_g) * ((catalan n : ℝ)⁻¹ * (T_far.card : ℝ)) := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hcat_pos)]
      have h1 :
          |∑ t ∈ T_all, (g t.normalizedInorderExcursion - g (treeDyckExcursion n t))| ≤
            ∑ t ∈ T_all,
              ((ε / 2) +
                (if treeDyckExcursion n t ∉ K then 2 * C_g else 0) +
                (if r ≤ ‖t.normalizedInorderExcursion - treeDyckExcursion n t‖ then 2 * C_g
                  else 0)) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm_le)
      have h2 :
          (∑ t ∈ T_all,
              ((ε / 2) +
                (if treeDyckExcursion n t ∉ K then 2 * C_g else 0) +
                (if r ≤ ‖t.normalizedInorderExcursion - treeDyckExcursion n t‖ then 2 * C_g
                  else 0))) =
            (catalan n : ℝ) * (ε / 2) + (T_outK.card : ℝ) * (2 * C_g) +
              (T_far.card : ℝ) * (2 * C_g) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
          BinaryTree.treesOfNumNodesEq_card_eq_catalan, nsmul_eq_mul]
        simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
          nsmul_eq_mul, T_outK, T_far]
      have h3 := mul_le_mul_of_nonneg_left (h1.trans_eq h2) (inv_nonneg.mpr hcat_pos.le)
      have hrew :
          (catalan n : ℝ)⁻¹ *
              ((catalan n : ℝ) * (ε / 2) + (T_outK.card : ℝ) * (2 * C_g) +
                (T_far.card : ℝ) * (2 * C_g)) =
            ε / 2 +
              (2 * C_g) * ((catalan n : ℝ)⁻¹ * (T_outK.card : ℝ)) +
              (2 * C_g) * ((catalan n : ℝ)⁻¹ * (T_far.card : ℝ)) := by
        field_simp [hcat_pos.ne']
      linarith
    have houtK_le : (catalan n : ℝ)⁻¹ * (T_outK.card : ℝ) ≤ ε / (8 * C_g) := by
      have hcard_eq : T_outK.card =
          ((lukasiewiczWords n).filter fun w ↦ dyckExcursion n w ∈ Kᶜ).card :=
        card_trees_filter_treeDyckExcursion n (fun γ ↦ γ ∈ Kᶜ)
      have hbd := hK_mass (uniformDyckMeasure n : Measure _) ⟨n, rfl⟩
      rw [uniformDyckMeasure_apply_eq_card n Kᶜ hK_comp.isClosed.measurableSet.compl] at hbd
      have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbd
      rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
        ENNReal.toReal_ofReal (by positivity)] at htoReal
      simpa only [hcard_eq] using htoReal
    have hfar_lt : (catalan n : ℝ)⁻¹ * (T_far.card : ℝ) < ε / (8 * C_g) := by
      have h := hN n hn
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    have hm1 : (2 * C_g) * ((catalan n : ℝ)⁻¹ * (T_outK.card : ℝ)) ≤ ε / 4 := by
      calc (2 * C_g) * ((catalan n : ℝ)⁻¹ * (T_outK.card : ℝ))
          ≤ (2 * C_g) * (ε / (8 * C_g)) := mul_le_mul_of_nonneg_left houtK_le (by positivity)
        _ = ε / 4 := by field_simp [hCg_pos.ne']; ring
    have hm2 : (2 * C_g) * ((catalan n : ℝ)⁻¹ * (T_far.card : ℝ)) < ε / 4 := by
      calc (2 * C_g) * ((catalan n : ℝ)⁻¹ * (T_far.card : ℝ))
          < (2 * C_g) * (ε / (8 * C_g)) := mul_lt_mul_of_pos_left hfar_lt (by positivity)
        _ = ε / 4 := by field_simp [hCg_pos.ne']; ring
    linarith
  have hsum := hdiff_zero.add hdyck
  rw [zero_add] at hsum
  exact hsum.congr fun n ↦ by ring

end PaperLib.BrownianExcursion

end
