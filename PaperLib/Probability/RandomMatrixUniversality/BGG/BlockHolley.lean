/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.BGG.BlockDisintegration
public import PaperLib.Probability.RandomMatrixUniversality.BGG.HolleyFKG

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Holley Monotonicity and Density Ratio Bounds for Conditional Block Gibbs Measures

Establishes log-supermodularity, Holley cross-inequalities, translation-tilt tail domination,
and far-particle ratio oscillation bounds for the `GOE(N)` conditional block Gibbs measures
`σ_y = goeCondBlockMeasure ha hN y`:
1. Real-valued continuous Gibbs weight `condBlockWeightReal` agreeing with `condBlockWeight`
   via `ENNReal.ofReal`, vanishing continuously on the boundary of `blockChamber`.
2. Holley cross-inequality (`condBlockWeightReal_holley`) for any `y ≤ y'` in `extWeylChamber`,
   giving stochastic domination for upper/lower coordinate tails, plus exact zero-cost shift
   domination `σ_{y + c}(u_j > t + c) ≤ σ_y(u_j > t)` and
   `σ_{y - c}(u_j < t - c) ≤ σ_y(u_j < t)` for `c ≥ 0`.
3. Same-chamber far-particle density ratio bound (`goeCondBlockMeasure_real_le_exp_osc`) via
   the elementary cross-ratio identity and `Real.log_le_sub_one_of_pos`.
-/

public section
noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Real-valued continuous conditional block weight -/

private def condBlockPoly {N a K : ℕ} (y : BlockExt N a K → ℝ) (v : Fin K → ℝ) : ℝ :=
  Real.exp (-(N : ℝ) / 4 * ∑ j : Fin K, (v j) ^ 2) *
    (∏ p : {ij : Fin K × Fin K // ij.1 < ij.2}, (v p.1.2 - v p.1.1)) *
    ∏ j : Fin K, ∏ r : BlockExt N a K,
      (if r.1.val < a then v j - y r else y r - v j)

private lemma continuous_condBlockPoly {N a K : ℕ} (y : BlockExt N a K → ℝ) :
    Continuous (condBlockPoly (N := N) (a := a) (K := K) y) := by
  have h1 : Continuous (fun v : Fin K → ℝ ↦
      Real.exp (-(N : ℝ) / 4 * ∑ j : Fin K, (v j) ^ 2)) :=
    Real.continuous_exp.comp
      (continuous_const.mul (continuous_finsetSum _ fun j _ ↦ (continuous_apply j).pow 2))
  have h2 : Continuous (fun v : Fin K → ℝ ↦
      ∏ p : {ij : Fin K × Fin K // ij.1 < ij.2}, (v p.1.2 - v p.1.1)) :=
    continuous_finsetProd _ fun p _ ↦ (continuous_apply p.1.2).sub (continuous_apply p.1.1)
  have h3 : Continuous (fun v : Fin K → ℝ ↦
      ∏ j : Fin K, ∏ r : BlockExt N a K,
        (if r.1.val < a then v j - y r else y r - v j)) :=
    continuous_finsetProd _ fun j _ ↦ continuous_finsetProd _ fun r _ ↦ by
      split_ifs
      · exact (continuous_apply j).sub continuous_const
      · exact continuous_const.sub (continuous_apply j)
  exact (h1.mul h2).mul h3

private lemma condBlock_ext_gap_pos {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {y : BlockExt N a K → ℝ} (hy : y ∈ extWeylChamber N a K)
    {u : Fin K → ℝ}
    (hu : u ∈ blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN)))
    (j : Fin K) (r : BlockExt N a K) :
    0 < (if r.1.val < a then u j - y r else y r - u j) := by
  rw [extWeylChamber_def] at hy
  rw [blockChamber_def] at hu
  split_ifs with hr
  · have hle : y r ≤ y (blockLeftIdx ha hN) := by
      rcases eq_or_lt_of_le (show r.1.val ≤ a - 1 by omega) with heq | hlt
      · have : r = blockLeftIdx ha hN := by ext; rw [blockLeftIdx_def]; exact heq
        rw [this]
      · exact (hy r (blockLeftIdx ha hN) (by rw [Fin.lt_def, blockLeftIdx_def]; exact hlt)).le
    linarith [(hu.2 j).1]
  · have hge : a + K ≤ r.1.val := r.2.resolve_left hr
    have hle : y (blockRightIdx hN) ≤ y r := by
      rcases eq_or_lt_of_le hge with heq | hlt
      · have : blockRightIdx hN = r := by ext; rw [blockRightIdx_def]; exact heq
        rw [this]
      · exact (hy (blockRightIdx hN) r (by rw [Fin.lt_def, blockRightIdx_def]; exact hlt)).le
    linarith [(hu.2 j).2]

/-- Real-valued unnormalized conditional block Gibbs weight vanishing outside `blockChamber`. -/
def condBlockWeightReal {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    (y : BlockExt N a K → ℝ) (u : Fin K → ℝ) : ℝ :=
  (blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))).indicator
    (fun v ↦ Real.exp (-(N : ℝ) / 4 * ∑ j : Fin K, (v j) ^ 2) *
      (∏ p : {ij : Fin K × Fin K // ij.1 < ij.2}, (v p.1.2 - v p.1.1)) *
      ∏ j : Fin K, ∏ r : BlockExt N a K,
        (if r.1.val < a then v j - y r else y r - v j)) u

/-- Definitional expansion of `ProbabilityTheory.condBlockWeightReal`. -/
theorem condBlockWeightReal_def {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    (y : BlockExt N a K → ℝ) (u : Fin K → ℝ) :
    condBlockWeightReal ha hN y u =
      (blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))).indicator
        (fun v ↦ Real.exp (-(N : ℝ) / 4 * ∑ j : Fin K, (v j) ^ 2) *
          (∏ p : {ij : Fin K × Fin K // ij.1 < ij.2}, (v p.1.2 - v p.1.1)) *
          ∏ j : Fin K, ∏ r : BlockExt N a K,
            (if r.1.val < a then v j - y r else y r - v j)) u := (rfl)

/-- Outside `blockChamber`, `condBlockWeightReal` vanishes. -/
@[simp] theorem condBlockWeightReal_of_not_mem {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {y : BlockExt N a K → ℝ} {u : Fin K → ℝ}
    (hu : u ∉ blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))) :
    condBlockWeightReal ha hN y u = 0 := by
  rw [condBlockWeightReal_def, Set.indicator_of_notMem hu]

/-- `condBlockWeight` equals `ENNReal.ofReal` composed with `condBlockWeightReal`. -/
theorem condBlockWeight_eq_ofReal_condBlockWeightReal {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    (y : BlockExt N a K → ℝ) (u : Fin K → ℝ) :
    condBlockWeight ha hN y u = ENNReal.ofReal (condBlockWeightReal ha hN y u) := by
  rw [condBlockWeight_def, condBlockWeightReal_def]
  by_cases hu : u ∈ blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))
  · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu]
  · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu, ENNReal.ofReal_zero]

/-- On `extWeylChamber`, `condBlockWeightReal` is strictly positive inside `blockChamber`. -/
theorem condBlockWeightReal_pos {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {y : BlockExt N a K → ℝ} (hy : y ∈ extWeylChamber N a K) {u : Fin K → ℝ}
    (hu : u ∈ blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))) :
    0 < condBlockWeightReal ha hN y u := by
  rw [condBlockWeightReal_def, Set.indicator_of_mem hu]
  have hu' := blockChamber_def K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN)) ▸ hu
  refine mul_pos (mul_pos (Real.exp_pos _) ?_) ?_
  · exact Finset.prod_pos fun p _ ↦ sub_pos.mpr (hu'.1 p.2)
  · exact Finset.prod_pos fun j _ ↦ Finset.prod_pos fun r _ ↦
      condBlock_ext_gap_pos ha hN hy hu j r

/-- For `y ∈ extWeylChamber N a K`, `condBlockWeightReal ha hN y` is nonnegative everywhere. -/
theorem condBlockWeightReal_nonneg {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {y : BlockExt N a K → ℝ} (hy : y ∈ extWeylChamber N a K) (u : Fin K → ℝ) :
    0 ≤ condBlockWeightReal ha hN y u := by
  by_cases hu : u ∈ blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))
  · exact (condBlockWeightReal_pos ha hN hy hu).le
  · rw [condBlockWeightReal_of_not_mem ha hN hu]

/-- `condBlockWeightReal ha hN y` is globally continuous on `Fin K → ℝ` (vanishing continuously
on the boundary of `blockChamber`). -/
theorem continuous_condBlockWeightReal {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    (y : BlockExt N a K → ℝ) : Continuous (condBlockWeightReal ha hN y) := by
  set yL := y (blockLeftIdx ha hN)
  set yR := y (blockRightIdx hN)
  set Ω := blockChamber K yL yR
  have hΩ_open : IsOpen Ω := isOpen_blockChamber K yL yR
  have heq : condBlockWeightReal ha hN y = Ω.indicator (condBlockPoly (N := N) (a := a) y) :=
    rfl
  rw [heq, continuous_iff_continuousAt]
  intro u
  by_cases hu : u ∈ Ω
  · refine ((continuous_condBlockPoly (N := N) (a := a) y).continuousAt).congr ?_
    filter_upwards [hΩ_open.mem_nhds hu] with v hv
    rw [Set.indicator_of_mem hv]
  · by_cases hcl : u ∈ closure Ω
    · have hclosed_sub : closure Ω ⊆
          {v : Fin K → ℝ | Monotone v ∧ ∀ j : Fin K, yL ≤ v j ∧ v j ≤ yR} := by
        refine closure_minimal (fun v hv ↦ ?_) ?_
        · dsimp only [Ω] at hv
          rw [blockChamber_def] at hv
          exact ⟨hv.1.monotone, fun j ↦ ⟨(hv.2 j).1.le, (hv.2 j).2.le⟩⟩
        · have h1 : IsClosed {v : Fin K → ℝ | Monotone v} := by
            have : {v : Fin K → ℝ | Monotone v} =
                ⋂ (i : Fin K) (j : Fin K) (_ : i ≤ j), {v | v i ≤ v j} := by
              ext v; simp [Monotone]
            rw [this]
            exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
              isClosed_le (continuous_apply i) (continuous_apply j)
          have h2 : IsClosed {v : Fin K → ℝ | ∀ j : Fin K, yL ≤ v j ∧ v j ≤ yR} := by
            have : {v : Fin K → ℝ | ∀ j : Fin K, yL ≤ v j ∧ v j ≤ yR} =
                ⋂ j : Fin K, {v | yL ≤ v j} ∩ {v | v j ≤ yR} := by
              ext v; simp
            rw [this]
            exact isClosed_iInter fun j ↦
              (isClosed_le continuous_const (continuous_apply j)).inter
                (isClosed_le (continuous_apply j) continuous_const)
          exact h1.inter h2
      obtain ⟨hmono, hbnd⟩ := hclosed_sub hcl
      have hPu0 : condBlockPoly (N := N) (a := a) y u = 0 := by
        dsimp only [Ω] at hu
        rw [blockChamber_def] at hu
        by_cases hsm : StrictMono u
        · have hex : ∃ j : Fin K, ¬(yL < u j ∧ u j < yR) := by
            by_contra h
            push Not at h
            exact hu ⟨hsm, h⟩
          obtain ⟨j, hj⟩ := hex
          rcases not_and_or.mp hj with hjL | hjR
          · have heqL : u j = yL := le_antisymm (not_lt.mp hjL) (hbnd j).1
            have hfac : (if (blockLeftIdx ha hN).1.val < a
                then u j - y (blockLeftIdx ha hN)
                else y (blockLeftIdx ha hN) - u j) = 0 := by
              have hlt : (blockLeftIdx ha hN).1.val < a := by
                rw [blockLeftIdx_def]; dsimp; omega
              simp [hlt, heqL, yL]
            have hprod0 : ∏ j' : Fin K, ∏ r : BlockExt N a K,
                (if r.1.val < a then u j' - y r else y r - u j') = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ j)
                (Finset.prod_eq_zero (Finset.mem_univ (blockLeftIdx ha hN)) hfac)
            dsimp only [condBlockPoly]; rw [hprod0, mul_zero]
          · have heqR : u j = yR := le_antisymm (hbnd j).2 (not_lt.mp hjR)
            have hfac : (if (blockRightIdx hN).1.val < a
                then u j - y (blockRightIdx hN)
                else y (blockRightIdx hN) - u j) = 0 := by
              have hge : ¬(blockRightIdx hN).1.val < a := by
                rw [blockRightIdx_def]; dsimp; omega
              simp [hge, heqR, yR]
            have hprod0 : ∏ j' : Fin K, ∏ r : BlockExt N a K,
                (if r.1.val < a then u j' - y r else y r - u j') = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ j)
                (Finset.prod_eq_zero (Finset.mem_univ (blockRightIdx hN)) hfac)
            dsimp only [condBlockPoly]; rw [hprod0, mul_zero]
        · have hex : ∃ i j : Fin K, i < j ∧ u i = u j := by
            by_contra h
            push Not at h
            refine hsm fun i j hij ↦ lt_of_le_of_ne (hmono hij.le) (h i j hij)
          obtain ⟨i, j, hij, heqij⟩ := hex
          have hprod0 : ∏ p : {ij : Fin K × Fin K // ij.1 < ij.2}, (u p.1.2 - u p.1.1) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ ⟨(i, j), hij⟩) (by dsimp; linarith)
          dsimp only [condBlockPoly]; rw [hprod0, mul_zero, zero_mul]
      rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨δ, hδ_pos, hδ⟩ :=
        Metric.continuousAt_iff.mp ((continuous_condBlockPoly (N := N) (a := a) y).continuousAt)
          ε hε
      refine ⟨δ, hδ_pos, fun v hv ↦ ?_⟩
      rw [Real.dist_eq, Set.indicator_of_notMem hu, sub_zero]
      have hdistP : |condBlockPoly (N := N) (a := a) y v| < ε := by
        simpa [Real.dist_eq, hPu0] using hδ hv
      by_cases hvΩ : v ∈ Ω
      · rwa [Set.indicator_of_mem hvΩ]
      · rw [Set.indicator_of_notMem hvΩ, abs_zero]; exact hε
    · refine (continuousAt_const : ContinuousAt (fun _ : Fin K → ℝ ↦ (0 : ℝ)) u).congr ?_
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hcl] with v hv
      have hv_not : v ∉ Ω := fun h ↦ hv (subset_closure h)
      rw [Set.indicator_of_notMem hv_not]

/-! ### 2. Holley cross-inequality, shift domination, and far-particle ratio oscillation -/

/-- Lattice closure across shifted block chambers: if `yL ≤ yL'` and `yR ≤ yR'`, then
`u ∈ blockChamber K yL yR` and `v ∈ blockChamber K yL' yR'` imply
`u ⊔ v ∈ blockChamber K yL' yR'` and `u ⊓ v ∈ blockChamber K yL yR`. -/
theorem blockChamber_sup_inf {K : ℕ} {yL yR yL' yR' : ℝ}
    (hL : yL ≤ yL') (hR : yR ≤ yR') {u v : Fin K → ℝ}
    (hu : u ∈ blockChamber K yL yR) (hv : v ∈ blockChamber K yL' yR') :
    u ⊔ v ∈ blockChamber K yL' yR' ∧ u ⊓ v ∈ blockChamber K yL yR := by
  simp_rw [blockChamber_def] at hu hv ⊢
  refine ⟨⟨fun i j hij ↦ ?_, fun j ↦ ⟨?_, ?_⟩⟩,
    ⟨fun i j hij ↦ ?_, fun j ↦ ⟨?_, ?_⟩⟩⟩
  · exact max_lt (lt_of_lt_of_le (hu.1 hij) (le_max_left _ _))
      (lt_of_lt_of_le (hv.1 hij) (le_max_right _ _))
  · exact lt_of_lt_of_le (hv.2 j).1 (le_max_right _ _)
  · exact max_lt (lt_of_lt_of_le (hu.2 j).2 hR) (hv.2 j).2
  · exact lt_min (lt_of_le_of_lt (min_le_left _ _) (hu.1 hij))
      (lt_of_le_of_lt (min_le_right _ _) (hv.1 hij))
  · exact lt_min (hu.2 j).1 (lt_of_le_of_lt hL (hv.2 j).1)
  · exact lt_of_le_of_lt (min_le_left _ _) (hu.2 j).2

private lemma vandermonde_cross_le {ui uj vi vj : ℝ} :
    (uj - ui) * (vj - vi) ≤
      (max uj vj - max ui vi) * (min uj vj - min ui vi) := by
  rcases le_total uj vj with h1 | h1 <;> rcases le_total ui vi with h2 | h2
  · rw [max_eq_right h1, min_eq_left h1, max_eq_right h2, min_eq_left h2]; linarith
  · rw [max_eq_right h1, min_eq_left h1, max_eq_left h2, min_eq_right h2]; nlinarith
  · rw [max_eq_left h1, min_eq_right h1, max_eq_right h2, min_eq_left h2]; nlinarith
  · rw [max_eq_left h1, min_eq_right h1, max_eq_left h2, min_eq_right h2]

private lemma left_gap_cross_le {u v a0 a1 : ℝ} (ha : a0 ≤ a1) :
    (u - a0) * (v - a1) ≤ (max u v - a1) * (min u v - a0) := by
  rcases le_total u v with h | h
  · rw [max_eq_right h, min_eq_left h]; linarith
  · rw [max_eq_left h, min_eq_right h]; nlinarith

private lemma right_gap_cross_le {u v a0 a1 : ℝ} (ha : a0 ≤ a1) :
    (a0 - u) * (a1 - v) ≤ (a1 - max u v) * (a0 - min u v) := by
  rcases le_total u v with h | h
  · rw [max_eq_right h, min_eq_left h]; linarith
  · rw [max_eq_left h, min_eq_right h]; nlinarith

/-- **Holley cross-inequality** for conditional block Gibbs weights: if `y, y' ∈ extWeylChamber`
and `y ≤ y'` coordinatewise, then
`w_y(u) * w_{y'}(v) ≤ w_{y'}(u ⊔ v) * w_y(u ⊓ v)` everywhere. -/
theorem condBlockWeightReal_holley {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {y y' : BlockExt N a K → ℝ}
    (hy : y ∈ extWeylChamber N a K) (hy' : y' ∈ extWeylChamber N a K)
    (hle : ∀ r : BlockExt N a K, y r ≤ y' r) (u v : Fin K → ℝ) :
    condBlockWeightReal ha hN y u * condBlockWeightReal ha hN y' v ≤
      condBlockWeightReal ha hN y' (u ⊔ v) * condBlockWeightReal ha hN y (u ⊓ v) := by
  by_cases hu : u ∈ blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))
  · by_cases hv : v ∈ blockChamber K (y' (blockLeftIdx ha hN)) (y' (blockRightIdx hN))
    · have hu' := blockChamber_def K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN)) ▸ hu
      have hv' := blockChamber_def K (y' (blockLeftIdx ha hN)) (y' (blockRightIdx hN)) ▸ hv
      obtain ⟨hsup, hinf⟩ := blockChamber_sup_inf (hle (blockLeftIdx ha hN))
        (hle (blockRightIdx hN)) hu hv
      rw [condBlockWeightReal_def, condBlockWeightReal_def,
        condBlockWeightReal_def, condBlockWeightReal_def,
        Set.indicator_of_mem hu, Set.indicator_of_mem hv,
        Set.indicator_of_mem hsup, Set.indicator_of_mem hinf]
      have hexp : Real.exp (-(N : ℝ) / 4 * ∑ j : Fin K, (u j) ^ 2) *
          Real.exp (-(N : ℝ) / 4 * ∑ j : Fin K, (v j) ^ 2) =
          Real.exp (-(N : ℝ) / 4 * ∑ j : Fin K, ((u ⊔ v) j) ^ 2) *
          Real.exp (-(N : ℝ) / 4 * ∑ j : Fin K, ((u ⊓ v) j) ^ 2) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        have hsum : ∑ j : Fin K, ((u j) ^ 2 + (v j) ^ 2) =
            ∑ j : Fin K, (((u ⊔ v) j) ^ 2 + ((u ⊓ v) j) ^ 2) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp only [Pi.sup_apply, Pi.inf_apply]
          rcases le_total (u j) (v j) with h | h
          · rw [max_eq_right h, min_eq_left h]; ring
          · rw [max_eq_left h, min_eq_right h]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
        linear_combination (-(N : ℝ) / 4) * hsum
      have hvand : (∏ p : {ij : Fin K × Fin K // ij.1 < ij.2}, (u p.1.2 - u p.1.1)) *
          (∏ p : {ij : Fin K × Fin K // ij.1 < ij.2}, (v p.1.2 - v p.1.1)) ≤
          (∏ p : {ij : Fin K × Fin K // ij.1 < ij.2}, ((u ⊔ v) p.1.2 - (u ⊔ v) p.1.1)) *
          (∏ p : {ij : Fin K × Fin K // ij.1 < ij.2}, ((u ⊓ v) p.1.2 - (u ⊓ v) p.1.1)) := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        exact Finset.prod_le_prod₀
          (fun p _ ↦ mul_nonneg (sub_nonneg.mpr (hu'.1 p.2).le) (sub_nonneg.mpr (hv'.1 p.2).le))
          (fun p _ ↦ vandermonde_cross_le)
      have hext : (∏ j : Fin K, ∏ r : BlockExt N a K,
            (if r.1.val < a then u j - y r else y r - u j)) *
          (∏ j : Fin K, ∏ r : BlockExt N a K,
            (if r.1.val < a then v j - y' r else y' r - v j)) ≤
          (∏ j : Fin K, ∏ r : BlockExt N a K,
            (if r.1.val < a then (u ⊔ v) j - y' r else y' r - (u ⊔ v) j)) *
          (∏ j : Fin K, ∏ r : BlockExt N a K,
            (if r.1.val < a then (u ⊓ v) j - y r else y r - (u ⊓ v) j)) := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_le_prod₀ (fun j _ ↦ mul_nonneg
          (Finset.prod_nonneg fun r _ ↦ (condBlock_ext_gap_pos ha hN hy hu j r).le)
          (Finset.prod_nonneg fun r _ ↦ (condBlock_ext_gap_pos ha hN hy' hv j r).le))
          fun j _ ↦ ?_
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_le_prod₀ (fun r _ ↦ mul_nonneg
          (condBlock_ext_gap_pos ha hN hy hu j r).le
          (condBlock_ext_gap_pos ha hN hy' hv j r).le) fun r _ ↦ ?_
        split_ifs with hr
        · exact left_gap_cross_le (hle r)
        · exact right_gap_cross_le (hle r)
      have hv_nn : 0 ≤ (∏ p : {ij : Fin K × Fin K // ij.1 < ij.2}, (u p.1.2 - u p.1.1)) *
          (∏ p : {ij : Fin K × Fin K // ij.1 < ij.2}, (v p.1.2 - v p.1.1)) :=
        mul_nonneg (Finset.prod_nonneg fun p _ ↦ (sub_pos.mpr (hu'.1 p.2)).le)
          (Finset.prod_nonneg fun p _ ↦ (sub_pos.mpr (hv'.1 p.2)).le)
      have he_nn : 0 ≤ (∏ j : Fin K, ∏ r : BlockExt N a K,
            (if r.1.val < a then u j - y r else y r - u j)) *
          (∏ j : Fin K, ∏ r : BlockExt N a K,
            (if r.1.val < a then v j - y' r else y' r - v j)) :=
        mul_nonneg
          (Finset.prod_nonneg fun j _ ↦ Finset.prod_nonneg fun r _ ↦
            (condBlock_ext_gap_pos ha hN hy hu j r).le)
          (Finset.prod_nonneg fun j _ ↦ Finset.prod_nonneg fun r _ ↦
            (condBlock_ext_gap_pos ha hN hy' hv j r).le)
      have hprod_le := mul_le_mul hvand hext he_nn (le_trans hv_nn hvand)
      have hexp_nn : 0 ≤ Real.exp (-(N : ℝ) / 4 * ∑ j : Fin K, ((u ⊔ v) j) ^ 2) *
          Real.exp (-(N : ℝ) / 4 * ∑ j : Fin K, ((u ⊓ v) j) ^ 2) := by positivity
      calc Real.exp (-(N : ℝ) / 4 * ∑ j : Fin K, (u j) ^ 2) *
              (∏ p : {ij : Fin K × Fin K // ij.1 < ij.2}, (u p.1.2 - u p.1.1)) *
              (∏ j : Fin K, ∏ r : BlockExt N a K,
                (if r.1.val < a then u j - y r else y r - u j)) *
            (Real.exp (-(N : ℝ) / 4 * ∑ j : Fin K, (v j) ^ 2) *
              (∏ p : {ij : Fin K × Fin K // ij.1 < ij.2}, (v p.1.2 - v p.1.1)) *
              (∏ j : Fin K, ∏ r : BlockExt N a K,
                (if r.1.val < a then v j - y' r else y' r - v j)))
          = (Real.exp (-(N : ℝ) / 4 * ∑ j : Fin K, (u j) ^ 2) *
              Real.exp (-(N : ℝ) / 4 * ∑ j : Fin K, (v j) ^ 2)) *
            (((∏ p : {ij : Fin K × Fin K // ij.1 < ij.2}, (u p.1.2 - u p.1.1)) *
              (∏ p : {ij : Fin K × Fin K // ij.1 < ij.2}, (v p.1.2 - v p.1.1))) *
             ((∏ j : Fin K, ∏ r : BlockExt N a K,
                (if r.1.val < a then u j - y r else y r - u j)) *
              (∏ j : Fin K, ∏ r : BlockExt N a K,
                (if r.1.val < a then v j - y' r else y' r - v j)))) := by ring
        _ ≤ (Real.exp (-(N : ℝ) / 4 * ∑ j : Fin K, ((u ⊔ v) j) ^ 2) *
              Real.exp (-(N : ℝ) / 4 * ∑ j : Fin K, ((u ⊓ v) j) ^ 2)) *
            (((∏ p : {ij : Fin K × Fin K // ij.1 < ij.2}, ((u ⊔ v) p.1.2 - (u ⊔ v) p.1.1)) *
              (∏ p : {ij : Fin K × Fin K // ij.1 < ij.2}, ((u ⊓ v) p.1.2 - (u ⊓ v) p.1.1))) *
             ((∏ j : Fin K, ∏ r : BlockExt N a K,
                (if r.1.val < a then (u ⊔ v) j - y' r else y' r - (u ⊔ v) j)) *
              (∏ j : Fin K, ∏ r : BlockExt N a K,
                (if r.1.val < a then (u ⊓ v) j - y r else y r - (u ⊓ v) j)))) := by
            rw [hexp]; exact mul_le_mul_of_nonneg_left hprod_le hexp_nn
        _ = Real.exp (-(N : ℝ) / 4 * ∑ j : Fin K, ((u ⊔ v) j) ^ 2) *
              (∏ p : {ij : Fin K × Fin K // ij.1 < ij.2}, ((u ⊔ v) p.1.2 - (u ⊔ v) p.1.1)) *
              (∏ j : Fin K, ∏ r : BlockExt N a K,
                (if r.1.val < a then (u ⊔ v) j - y' r else y' r - (u ⊔ v) j)) *
            (Real.exp (-(N : ℝ) / 4 * ∑ j : Fin K, ((u ⊓ v) j) ^ 2) *
              (∏ p : {ij : Fin K × Fin K // ij.1 < ij.2}, ((u ⊓ v) p.1.2 - (u ⊓ v) p.1.1)) *
              (∏ j : Fin K, ∏ r : BlockExt N a K,
                (if r.1.val < a then (u ⊓ v) j - y r else y r - (u ⊓ v) j))) := by ring
    · rw [condBlockWeightReal_of_not_mem ha hN hv, mul_zero]
      exact mul_nonneg (condBlockWeightReal_nonneg ha hN hy' _)
        (condBlockWeightReal_nonneg ha hN hy _)
  · rw [condBlockWeightReal_of_not_mem ha hN hu, zero_mul]
    exact mul_nonneg (condBlockWeightReal_nonneg ha hN hy' _)
      (condBlockWeightReal_nonneg ha hN hy _)

/-- Log-supermodularity (`y' = y`) of `condBlockWeightReal`. -/
theorem condBlockWeightReal_logSupermodular {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {y : BlockExt N a K → ℝ} (hy : y ∈ extWeylChamber N a K) (u v : Fin K → ℝ) :
    condBlockWeightReal ha hN y u * condBlockWeightReal ha hN y v ≤
      condBlockWeightReal ha hN y (u ⊔ v) * condBlockWeightReal ha hN y (u ⊓ v) :=
  condBlockWeightReal_holley ha hN hy hy (fun _ ↦ le_rfl) u v

/-- Exact Bochner integral representation of `(condBlockZ ha hN y).toReal` on any box containing
`[y_L, y_R]`. -/
theorem condBlockZ_toReal_eq_setIntegral_closedBox {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {y : BlockExt N a K → ℝ} (hy : y ∈ extWeylChamber N a K) {A B : ℝ}
    (hA : A ≤ y (blockLeftIdx ha hN)) (hB : y (blockRightIdx hN) ≤ B) :
    (condBlockZ ha hN y).toReal =
      ∫ u in closedBox K A B, condBlockWeightReal ha hN y u := by
  set yL := y (blockLeftIdx ha hN)
  set yR := y (blockRightIdx hN)
  have hsub : blockChamber K yL yR ⊆ closedBox K A B := by
    rw [blockChamber_def, closedBox_def]
    exact fun u hu j _ ↦ ⟨le_trans hA (hu.2 j).1.le, le_trans (hu.2 j).2.le hB⟩
  have hint : IntegrableOn (condBlockWeightReal ha hN y) (closedBox K A B) :=
    (continuous_condBlockWeightReal ha hN y).continuousOn.integrableOn_compact
      (isCompact_closedBox K A B)
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun u ↦ condBlockWeightReal_nonneg ha hN hy u) hint.aestronglyMeasurable]
  congr 1
  rw [condBlockZ_def]
  have heq1 :
      ∫⁻ u in closedBox K A B, ENNReal.ofReal (condBlockWeightReal ha hN y u) ∂volume =
        ∫⁻ u in closedBox K A B, condBlockWeight ha hN y u ∂volume := by
    refine setLIntegral_congr_fun (measurableSet_closedBox K A B) fun u _ ↦ ?_
    exact (condBlockWeight_eq_ofReal_condBlockWeightReal ha hN y u).symm
  rw [heq1]
  have hmeas_Ω : MeasurableSet (blockChamber K yL yR) :=
    (isOpen_blockChamber K yL yR).measurableSet
  rw [← lintegral_indicator hmeas_Ω, ← lintegral_indicator (measurableSet_closedBox K A B)]
  refine lintegral_congr fun u ↦ ?_
  by_cases hu : u ∈ blockChamber K yL yR
  · rw [Set.indicator_of_mem hu, Set.indicator_of_mem (hsub hu)]
  · rw [Set.indicator_of_notMem hu]
    by_cases hB' : u ∈ closedBox K A B
    · rw [Set.indicator_of_mem hB', condBlockWeight_of_not_mem ha hN hu]
    · rw [Set.indicator_of_notMem hB']

/-- Exact Bochner integral ratio formula for `(goeCondBlockMeasure ha hN y).real S`. -/
theorem goeCondBlockMeasure_real_eq_div_setIntegral {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {y : BlockExt N a K → ℝ} (hy : y ∈ extWeylChamber N a K) {A B : ℝ}
    (hA : A ≤ y (blockLeftIdx ha hN)) (hB : y (blockRightIdx hN) ≤ B)
    {S : Set (Fin K → ℝ)} (hS : MeasurableSet S) :
    (goeCondBlockMeasure ha hN y).real S =
      (∫ u in closedBox K A B ∩ S, condBlockWeightReal ha hN y u) /
        (∫ u in closedBox K A B, condBlockWeightReal ha hN y u) := by
  set yL := y (blockLeftIdx ha hN)
  set yR := y (blockRightIdx hN)
  have hsub : blockChamber K yL yR ⊆ closedBox K A B := by
    rw [blockChamber_def, closedBox_def]
    exact fun u hu j _ ↦ ⟨le_trans hA (hu.2 j).1.le, le_trans (hu.2 j).2.le hB⟩
  have hZ_eq := condBlockZ_toReal_eq_setIntegral_closedBox ha hN hy hA hB
  rw [← hZ_eq, Measure.real_def, goeCondBlockMeasure_def, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, withDensity_apply _ hS, Measure.restrict_restrict hS,
    ENNReal.toReal_mul, ENNReal.toReal_inv, inv_mul_eq_div]
  congr 1
  have hint : IntegrableOn (condBlockWeightReal ha hN y) (closedBox K A B ∩ S) :=
    ((continuous_condBlockWeightReal ha hN y).continuousOn.integrableOn_compact
      (isCompact_closedBox K A B)).mono_set Set.inter_subset_left
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun u ↦ condBlockWeightReal_nonneg ha hN hy u) hint.aestronglyMeasurable]
  congr 1
  have hmeas_int : MeasurableSet (closedBox K A B ∩ S) :=
    (measurableSet_closedBox K A B).inter hS
  have heq1 :
      ∫⁻ u in closedBox K A B ∩ S, ENNReal.ofReal (condBlockWeightReal ha hN y u) ∂volume =
      ∫⁻ u in closedBox K A B ∩ S, condBlockWeight ha hN y u ∂volume :=
    setLIntegral_congr_fun hmeas_int fun u _ ↦
      (condBlockWeight_eq_ofReal_condBlockWeightReal ha hN y u).symm
  rw [heq1, ← lintegral_indicator hmeas_int,
    ← lintegral_indicator (hS.inter (isOpen_blockChamber K yL yR).measurableSet)]
  refine lintegral_congr fun u ↦ ?_
  by_cases hu : u ∈ blockChamber K yL yR
  · by_cases huS : u ∈ S
    · have h1 : u ∈ S ∩ blockChamber K yL yR := ⟨huS, hu⟩
      have h2 : u ∈ closedBox K A B ∩ S := ⟨hsub hu, huS⟩
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
    · have h1 : u ∉ S ∩ blockChamber K yL yR := fun h ↦ huS h.1
      have h2 : u ∉ closedBox K A B ∩ S := fun h ↦ huS h.2
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  · have h1 : u ∉ S ∩ blockChamber K yL yR := fun h ↦ hu h.2
    rw [Set.indicator_of_notMem h1]
    by_cases hm : u ∈ closedBox K A B ∩ S
    · rw [Set.indicator_of_mem hm, condBlockWeight_of_not_mem ha hN hu]
    · rw [Set.indicator_of_notMem hm]

/-- **Holley upper-tail monotonicity** for `goeCondBlockMeasure`: if `y ≤ y'` in
`extWeylChamber`, then `σ_y(u_j > t) ≤ σ_{y'}(u_j > t)`. -/
theorem goeCondBlockMeasure_holley_upper_le {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {y y' : BlockExt N a K → ℝ}
    (hy : y ∈ extWeylChamber N a K) (hy' : y' ∈ extWeylChamber N a K)
    (hle : ∀ r : BlockExt N a K, y r ≤ y' r) (j : Fin K) (t : ℝ) :
    (goeCondBlockMeasure ha hN y).real {u | t < u j} ≤
      (goeCondBlockMeasure ha hN y').real {u | t < u j} := by
  set A := y (blockLeftIdx ha hN)
  set B := y' (blockRightIdx hN)
  have hLR : y (blockLeftIdx ha hN) < y (blockRightIdx hN) :=
    (extWeylChamber_def N a K ▸ hy) (blockLeftIdx ha hN) (blockRightIdx hN)
      (by rw [Fin.lt_def, blockLeftIdx_def, blockRightIdx_def]; dsimp; omega)
  have hAB : A ≤ B := le_trans hLR.le (hle (blockRightIdx hN))
  have hS : MeasurableSet {u : Fin K → ℝ | t < u j} :=
    (isOpen_lt continuous_const (continuous_apply j)).measurableSet
  rw [goeCondBlockMeasure_real_eq_div_setIntegral ha hN hy le_rfl (hle (blockRightIdx hN)) hS,
    goeCondBlockMeasure_real_eq_div_setIntegral ha hN hy' (hle (blockLeftIdx ha hN)) le_rfl hS]
  obtain ⟨hZy_pos, hZy_ne⟩ := condBlockZ_pos_and_ne_top ha hN hy
  obtain ⟨hZy'_pos, hZy'_ne⟩ := condBlockZ_pos_and_ne_top ha hN hy'
  have hZp : 0 < ∫ u in closedBox K A B, condBlockWeightReal ha hN y u := by
    rw [← condBlockZ_toReal_eq_setIntegral_closedBox ha hN hy le_rfl (hle (blockRightIdx hN))]
    exact ENNReal.toReal_pos hZy_pos.ne' hZy_ne
  have hZq : 0 < ∫ u in closedBox K A B, condBlockWeightReal ha hN y' u := by
    rw [← condBlockZ_toReal_eq_setIntegral_closedBox ha hN hy' (hle (blockLeftIdx ha hN)) le_rfl]
    exact ENNReal.toReal_pos hZy'_pos.ne' hZy'_ne
  rw [div_le_div_iff₀ hZp hZq]
  exact holley_tail_upper_le hAB
    (continuous_condBlockWeightReal ha hN y).continuousOn
    (continuous_condBlockWeightReal ha hN y').continuousOn
    (fun u _ ↦ condBlockWeightReal_nonneg ha hN hy u)
    (fun u _ ↦ condBlockWeightReal_nonneg ha hN hy' u)
    (fun u _ v _ ↦ condBlockWeightReal_holley ha hN hy hy' hle u v) j t

/-- **Holley lower-tail monotonicity** for `goeCondBlockMeasure`: if `y ≤ y'` in
`extWeylChamber`, then `σ_{y'}(u_j < t) ≤ σ_y(u_j < t)`. -/
theorem goeCondBlockMeasure_holley_lower_le {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {y y' : BlockExt N a K → ℝ}
    (hy : y ∈ extWeylChamber N a K) (hy' : y' ∈ extWeylChamber N a K)
    (hle : ∀ r : BlockExt N a K, y r ≤ y' r) (j : Fin K) (t : ℝ) :
    (goeCondBlockMeasure ha hN y').real {u | u j < t} ≤
      (goeCondBlockMeasure ha hN y).real {u | u j < t} := by
  set A := y (blockLeftIdx ha hN)
  set B := y' (blockRightIdx hN)
  have hLR : y (blockLeftIdx ha hN) < y (blockRightIdx hN) :=
    (extWeylChamber_def N a K ▸ hy) (blockLeftIdx ha hN) (blockRightIdx hN)
      (by rw [Fin.lt_def, blockLeftIdx_def, blockRightIdx_def]; dsimp; omega)
  have hAB : A ≤ B := le_trans hLR.le (hle (blockRightIdx hN))
  have hS : MeasurableSet {u : Fin K → ℝ | u j < t} :=
    (isOpen_lt (continuous_apply j) continuous_const).measurableSet
  rw [goeCondBlockMeasure_real_eq_div_setIntegral ha hN hy' (hle (blockLeftIdx ha hN)) le_rfl hS,
    goeCondBlockMeasure_real_eq_div_setIntegral ha hN hy le_rfl (hle (blockRightIdx hN)) hS]
  obtain ⟨hZy_pos, hZy_ne⟩ := condBlockZ_pos_and_ne_top ha hN hy
  obtain ⟨hZy'_pos, hZy'_ne⟩ := condBlockZ_pos_and_ne_top ha hN hy'
  have hZp : 0 < ∫ u in closedBox K A B, condBlockWeightReal ha hN y u := by
    rw [← condBlockZ_toReal_eq_setIntegral_closedBox ha hN hy le_rfl (hle (blockRightIdx hN))]
    exact ENNReal.toReal_pos hZy_pos.ne' hZy_ne
  have hZq : 0 < ∫ u in closedBox K A B, condBlockWeightReal ha hN y' u := by
    rw [← condBlockZ_toReal_eq_setIntegral_closedBox ha hN hy' (hle (blockLeftIdx ha hN)) le_rfl]
    exact ENNReal.toReal_pos hZy'_pos.ne' hZy'_ne
  rw [div_le_div_iff₀ hZq hZp]
  exact holley_tail_lower_le hAB
    (continuous_condBlockWeightReal ha hN y).continuousOn
    (continuous_condBlockWeightReal ha hN y').continuousOn
    (fun u _ ↦ condBlockWeightReal_nonneg ha hN hy u)
    (fun u _ ↦ condBlockWeightReal_nonneg ha hN hy' u)
    (fun u _ v _ ↦ condBlockWeightReal_holley ha hN hy hy' hle u v) j t

private lemma condBlockWeightReal_shift {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    (y : BlockExt N a K → ℝ) (c : ℝ) (v : Fin K → ℝ) :
    condBlockWeightReal ha hN (fun r ↦ y r + c) (fun j ↦ v j + c) =
      Real.exp (-(N : ℝ) * (K : ℝ) * c ^ 2 / 4) *
        Real.exp (-(N : ℝ) * c / 2 * ∑ j : Fin K, v j) *
        condBlockWeightReal ha hN y v := by
  have hmem : (fun j ↦ v j + c) ∈
      blockChamber K (y (blockLeftIdx ha hN) + c) (y (blockRightIdx hN) + c) ↔
      v ∈ blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN)) := by
    rw [blockChamber_def, blockChamber_def]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun i j hij ↦ by linarith [h1 hij],
        fun j ↦ ⟨by linarith [(h2 j).1], by linarith [(h2 j).2]⟩⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun i j hij ↦ by linarith [h1 hij],
        fun j ↦ ⟨by linarith [(h2 j).1], by linarith [(h2 j).2]⟩⟩
  rw [condBlockWeightReal_def, condBlockWeightReal_def]
  by_cases hv : v ∈ blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))
  · rw [Set.indicator_of_mem (hmem.mpr hv), Set.indicator_of_mem hv]
    have hsq : -(N : ℝ) / 4 * ∑ j : Fin K, (v j + c) ^ 2 =
        -(N : ℝ) * (K : ℝ) * c ^ 2 / 4 +
          (-(N : ℝ) * c / 2 * ∑ j : Fin K, v j) +
          (-(N : ℝ) / 4 * ∑ j : Fin K, (v j) ^ 2) := by
      have hexp_sum : ∑ j : Fin K, (v j + c) ^ 2 =
          (∑ j : Fin K, (v j) ^ 2) + 2 * c * (∑ j : Fin K, v j) + (K : ℝ) * c ^ 2 := by
        have h1 : ∀ j : Fin K, (v j + c) ^ 2 = (v j) ^ 2 + 2 * c * v j + c ^ 2 :=
          fun j ↦ by ring
        simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hexp_sum]; ring
    have hvand : (∏ p : {ij : Fin K × Fin K // ij.1 < ij.2}, ((v p.1.2 + c) - (v p.1.1 + c))) =
        ∏ p : {ij : Fin K × Fin K // ij.1 < ij.2}, (v p.1.2 - v p.1.1) :=
      Finset.prod_congr rfl fun _ _ ↦ by ring
    have hext : (∏ j : Fin K, ∏ r : BlockExt N a K,
          (if r.1.val < a then (v j + c) - (y r + c) else (y r + c) - (v j + c))) =
        ∏ j : Fin K, ∏ r : BlockExt N a K,
          (if r.1.val < a then v j - y r else y r - v j) :=
      Finset.prod_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun _ _ ↦ by split_ifs <;> ring
    rw [hsq, Real.exp_add, Real.exp_add, hvand, hext]
    ring
  · rw [Set.indicator_of_notMem (mt hmem.mp hv), Set.indicator_of_notMem hv, mul_zero]

private lemma setIntegral_shift_closedBox {K : ℕ} {A B c : ℝ}
    {f : (Fin K → ℝ) → ℝ} {S : Set (Fin K → ℝ)} :
    ∫ u in closedBox K (A + c) (B + c) ∩
        ((fun v : Fin K → ℝ ↦ v + fun _ ↦ c) '' S), f u =
      ∫ v in closedBox K A B ∩ S, f (v + fun _ ↦ c) := by
  let e : (Fin K → ℝ) ≃ᵐ (Fin K → ℝ) := MeasurableEquiv.addRight (fun _ : Fin K ↦ c)
  have hmp : MeasurePreserving e volume volume :=
    measurePreserving_add_right volume (fun _ : Fin K ↦ c)
  have himg : (fun v : Fin K → ℝ ↦ v + fun _ ↦ c) ⁻¹'
      (closedBox K (A + c) (B + c) ∩ ((fun v : Fin K → ℝ ↦ v + fun _ ↦ c) '' S)) =
      closedBox K A B ∩ S := by
    ext v
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_image, closedBox_def, Set.mem_pi,
      Set.mem_univ, forall_true_left, Set.mem_Icc, Pi.add_apply]
    constructor
    · rintro ⟨h1, ⟨w, hwS, hw⟩⟩
      have hvw : w = v := by
        ext j; have := congr_fun hw j; dsimp at this; linarith
      subst hvw
      exact ⟨fun j ↦ ⟨by linarith [(h1 j).1], by linarith [(h1 j).2]⟩, hwS⟩
    · rintro ⟨h1, hvS⟩
      exact ⟨fun j ↦ ⟨by linarith [(h1 j).1], by linarith [(h1 j).2]⟩, ⟨v, hvS, rfl⟩⟩
  rw [← himg]
  exact (hmp.setIntegral_preimage_emb (measurableEmbedding_addRight (fun _ : Fin K ↦ c))
    f _).symm

/-- **Zero-cost upper-tail shift domination**: shifting every exterior coordinate UP by `c ≥ 0`
introduces a downward Gaussian tilt `exp(-(N*c/2) ∑ v_j)`, which is stochastically dominated by
`σ_y`: `σ_{y + c}(u_j > t + c) ≤ σ_y(u_j > t)`. -/
theorem goeCondBlockMeasure_shift_upper_le {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {y : BlockExt N a K → ℝ} (hy : y ∈ extWeylChamber N a K) {c : ℝ} (hc : 0 ≤ c)
    (j : Fin K) (t : ℝ) :
    (goeCondBlockMeasure ha hN (fun r ↦ y r + c)).real {u | t + c < u j} ≤
      (goeCondBlockMeasure ha hN y).real {u | t < u j} := by
  have hy' := extWeylChamber_def N a K ▸ hy
  have hyc : (fun r ↦ y r + c) ∈ extWeylChamber N a K := by
    rw [extWeylChamber_def]
    exact fun p q hpq ↦ by linarith [hy' p q hpq]
  set yL := y (blockLeftIdx ha hN)
  set yR := y (blockRightIdx hN)
  have hLR : yL < yR := hy' (blockLeftIdx ha hN) (blockRightIdx hN)
    (by rw [Fin.lt_def, blockLeftIdx_def, blockRightIdx_def]; dsimp; omega)
  have hS_t : MeasurableSet {u : Fin K → ℝ | t < u j} :=
    (isOpen_lt continuous_const (continuous_apply j)).measurableSet
  have hS_tc : MeasurableSet {u : Fin K → ℝ | t + c < u j} :=
    (isOpen_lt continuous_const (continuous_apply j)).measurableSet
  rw [goeCondBlockMeasure_real_eq_div_setIntegral ha hN hyc (A := yL + c) (B := yR + c)
      le_rfl le_rfl hS_tc,
    goeCondBlockMeasure_real_eq_div_setIntegral ha hN hy (A := yL) (B := yR) le_rfl le_rfl hS_t]
  have himg_S : (fun v : Fin K → ℝ ↦ v + fun _ ↦ c) '' {v : Fin K → ℝ | t < v j} =
      {u : Fin K → ℝ | t + c < u j} := by
    ext u
    constructor
    · rintro ⟨v, hv, rfl⟩; change t + c < v j + c; change t < v j at hv; linarith
    · intro hu
      change t + c < u j at hu
      exact ⟨fun k ↦ u k - c, show t < u j - c by linarith, by ext k; dsimp; ring⟩
  have himg_univ : (fun v : Fin K → ℝ ↦ v + fun _ ↦ c) '' Set.univ = Set.univ := by
    ext u; simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]
    exact ⟨fun k ↦ u k - c, by ext k; dsimp; ring⟩
  have hnum_eq : ∫ u in closedBox K (yL + c) (yR + c) ∩ {u | t + c < u j},
      condBlockWeightReal ha hN (fun r ↦ y r + c) u =
      Real.exp (-(N : ℝ) * (K : ℝ) * c ^ 2 / 4) *
        ∫ v in closedBox K yL yR ∩ {v | t < v j},
          Real.exp (-(N : ℝ) * c / 2 * ∑ k : Fin K, v k) * condBlockWeightReal ha hN y v := by
    rw [← himg_S, setIntegral_shift_closedBox, ← integral_const_mul]
    refine setIntegral_congr_fun ((measurableSet_closedBox K yL yR).inter hS_t) fun v _ ↦ ?_
    have := condBlockWeightReal_shift ha hN y c v
    rw [mul_assoc] at this
    exact this
  have hden_eq : ∫ u in closedBox K (yL + c) (yR + c),
      condBlockWeightReal ha hN (fun r ↦ y r + c) u =
      Real.exp (-(N : ℝ) * (K : ℝ) * c ^ 2 / 4) *
        ∫ v in closedBox K yL yR,
          Real.exp (-(N : ℝ) * c / 2 * ∑ k : Fin K, v k) * condBlockWeightReal ha hN y v := by
    have h1 : closedBox K (yL + c) (yR + c) =
        closedBox K (yL + c) (yR + c) ∩
          ((fun v : Fin K → ℝ ↦ v + fun _ ↦ c) '' Set.univ) := by
      rw [himg_univ, Set.inter_univ]
    rw [h1, setIntegral_shift_closedBox, Set.inter_univ, ← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_closedBox K yL yR) fun v _ ↦ ?_
    have := condBlockWeightReal_shift ha hN y c v
    rw [mul_assoc] at this
    exact this
  rw [hnum_eq, hden_eq, mul_div_mul_left _ _ (Real.exp_pos _).ne']
  set p : (Fin K → ℝ) → ℝ := fun v ↦
    Real.exp (-(N : ℝ) * c / 2 * ∑ k : Fin K, v k) * condBlockWeightReal ha hN y v
  set q : (Fin K → ℝ) → ℝ := condBlockWeightReal ha hN y
  have hp_cont : Continuous p :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_finsetSum _ fun k _ ↦ continuous_apply k))).mul
      (continuous_condBlockWeightReal ha hN y)
  have hq_cont : Continuous q := continuous_condBlockWeightReal ha hN y
  have hq_pos : 0 < ∫ v in closedBox K yL yR, q v := by
    obtain ⟨hZp, hZn⟩ := condBlockZ_pos_and_ne_top ha hN hy
    rw [← condBlockZ_toReal_eq_setIntegral_closedBox ha hN hy le_rfl le_rfl]
    exact ENNReal.toReal_pos hZp.ne' hZn
  have hp_pos : 0 < ∫ v in closedBox K yL yR, p v := by
    have hden_pos : 0 < ∫ u in closedBox K (yL + c) (yR + c),
        condBlockWeightReal ha hN (fun r ↦ y r + c) u := by
      obtain ⟨hZp, hZn⟩ := condBlockZ_pos_and_ne_top ha hN hyc
      rw [← condBlockZ_toReal_eq_setIntegral_closedBox ha hN hyc le_rfl le_rfl]
      exact ENNReal.toReal_pos hZp.ne' hZn
    rw [hden_eq] at hden_pos
    exact pos_of_mul_pos_right hden_pos (Real.exp_pos _).le
  rw [div_le_div_iff₀ hp_pos hq_pos]
  refine holley_tail_upper_le hLR.le hp_cont.continuousOn hq_cont.continuousOn
    (fun v _ ↦ mul_nonneg (Real.exp_pos _).le (condBlockWeightReal_nonneg ha hN hy v))
    (fun v _ ↦ condBlockWeightReal_nonneg ha hN hy v)
    (fun u _ v _ ↦ ?_) j t
  have hsm := condBlockWeightReal_logSupermodular ha hN hy u v
  have hsum_le : ∑ k : Fin K, (u ⊓ v) k ≤ ∑ k : Fin K, u k :=
    Finset.sum_le_sum fun k _ ↦ min_le_left _ _
  have hlam : 0 ≤ (N : ℝ) * c / 2 := by positivity
  have hexp_le : Real.exp (-(N : ℝ) * c / 2 * ∑ k : Fin K, u k) ≤
      Real.exp (-(N : ℝ) * c / 2 * ∑ k : Fin K, (u ⊓ v) k) := by
    refine Real.exp_le_exp.mpr ?_
    have : -(N : ℝ) * c / 2 = -((N : ℝ) * c / 2) := by ring
    rw [this, neg_mul, neg_mul, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left hsum_le hlam
  dsimp only [p, q]
  calc Real.exp (-(N : ℝ) * c / 2 * ∑ k : Fin K, u k) * condBlockWeightReal ha hN y u *
        condBlockWeightReal ha hN y v
      = Real.exp (-(N : ℝ) * c / 2 * ∑ k : Fin K, u k) *
        (condBlockWeightReal ha hN y u * condBlockWeightReal ha hN y v) := by ring
    _ ≤ Real.exp (-(N : ℝ) * c / 2 * ∑ k : Fin K, (u ⊓ v) k) *
        (condBlockWeightReal ha hN y (u ⊔ v) * condBlockWeightReal ha hN y (u ⊓ v)) :=
        mul_le_mul hexp_le hsm
          (mul_nonneg (condBlockWeightReal_nonneg ha hN hy u)
            (condBlockWeightReal_nonneg ha hN hy v))
          (Real.exp_pos _).le
    _ = condBlockWeightReal ha hN y (u ⊔ v) *
        (Real.exp (-(N : ℝ) * c / 2 * ∑ k : Fin K, (u ⊓ v) k) *
          condBlockWeightReal ha hN y (u ⊓ v)) := by ring

/-- **Zero-cost lower-tail shift domination**: shifting every exterior coordinate DOWN by `c ≥ 0`
introduces an upward Gaussian tilt `exp(+(N*c/2) ∑ v_j)`, which stochastically dominates `σ_y`:
`σ_{y - c}(u_j < t - c) ≤ σ_y(u_j < t)`. -/
theorem goeCondBlockMeasure_shift_lower_le {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {y : BlockExt N a K → ℝ} (hy : y ∈ extWeylChamber N a K) {c : ℝ} (hc : 0 ≤ c)
    (j : Fin K) (t : ℝ) :
    (goeCondBlockMeasure ha hN (fun r ↦ y r - c)).real {u | u j < t - c} ≤
      (goeCondBlockMeasure ha hN y).real {u | u j < t} := by
  have hyc_eq : (fun r ↦ y r - c) = fun r ↦ y r + (-c) := funext fun r ↦ sub_eq_add_neg _ _
  have hy' := extWeylChamber_def N a K ▸ hy
  have hyc : (fun r ↦ y r - c) ∈ extWeylChamber N a K := by
    rw [extWeylChamber_def]
    exact fun p q hpq ↦ by linarith [hy' p q hpq]
  set yL := y (blockLeftIdx ha hN)
  set yR := y (blockRightIdx hN)
  have hLR : yL < yR := hy' (blockLeftIdx ha hN) (blockRightIdx hN)
    (by rw [Fin.lt_def, blockLeftIdx_def, blockRightIdx_def]; dsimp; omega)
  have hS_t : MeasurableSet {u : Fin K → ℝ | u j < t} :=
    (isOpen_lt (continuous_apply j) continuous_const).measurableSet
  have hS_tc : MeasurableSet {u : Fin K → ℝ | u j < t - c} :=
    (isOpen_lt (continuous_apply j) continuous_const).measurableSet
  rw [goeCondBlockMeasure_real_eq_div_setIntegral ha hN hyc (A := yL + (-c)) (B := yR + (-c))
      (by dsimp [yL]; linarith) (by dsimp [yR]; linarith) hS_tc,
    goeCondBlockMeasure_real_eq_div_setIntegral ha hN hy (A := yL) (B := yR) le_rfl le_rfl hS_t]
  have himg_S : (fun v : Fin K → ℝ ↦ v + fun _ ↦ -c) '' {v : Fin K → ℝ | v j < t} =
      {u : Fin K → ℝ | u j < t - c} := by
    ext u
    constructor
    · rintro ⟨v, hv, rfl⟩; change v j + -c < t - c; change v j < t at hv; linarith
    · intro hu
      change u j < t - c at hu
      exact ⟨fun k ↦ u k + c, show u j + c < t by linarith, by ext k; dsimp; ring⟩
  have himg_univ : (fun v : Fin K → ℝ ↦ v + fun _ ↦ -c) '' Set.univ = Set.univ := by
    ext u; simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]
    exact ⟨fun k ↦ u k + c, by ext k; dsimp; ring⟩
  have hnum_eq : ∫ u in closedBox K (yL + (-c)) (yR + (-c)) ∩ {u | u j < t - c},
      condBlockWeightReal ha hN (fun r ↦ y r - c) u =
      Real.exp (-(N : ℝ) * (K : ℝ) * (-c) ^ 2 / 4) *
        ∫ v in closedBox K yL yR ∩ {v | v j < t},
          Real.exp ((N : ℝ) * c / 2 * ∑ k : Fin K, v k) * condBlockWeightReal ha hN y v := by
    rw [hyc_eq, ← himg_S, setIntegral_shift_closedBox, ← integral_const_mul]
    refine setIntegral_congr_fun ((measurableSet_closedBox K yL yR).inter hS_t) fun v _ ↦ ?_
    have h1 := condBlockWeightReal_shift ha hN y (-c) v
    have hcoeff : -(N : ℝ) * (-c) / 2 = (N : ℝ) * c / 2 := by ring
    rw [hcoeff, mul_assoc] at h1
    exact h1
  have hden_eq : ∫ u in closedBox K (yL + (-c)) (yR + (-c)),
      condBlockWeightReal ha hN (fun r ↦ y r - c) u =
      Real.exp (-(N : ℝ) * (K : ℝ) * (-c) ^ 2 / 4) *
        ∫ v in closedBox K yL yR,
          Real.exp ((N : ℝ) * c / 2 * ∑ k : Fin K, v k) * condBlockWeightReal ha hN y v := by
    have h1 : closedBox K (yL + (-c)) (yR + (-c)) =
        closedBox K (yL + (-c)) (yR + (-c)) ∩
          ((fun v : Fin K → ℝ ↦ v + fun _ ↦ -c) '' Set.univ) := by
      rw [himg_univ, Set.inter_univ]
    rw [hyc_eq, h1, setIntegral_shift_closedBox, Set.inter_univ, ← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_closedBox K yL yR) fun v _ ↦ ?_
    have h2 := condBlockWeightReal_shift ha hN y (-c) v
    have hcoeff : -(N : ℝ) * (-c) / 2 = (N : ℝ) * c / 2 := by ring
    rw [hcoeff, mul_assoc] at h2
    exact h2
  rw [hnum_eq, hden_eq, mul_div_mul_left _ _ (Real.exp_pos _).ne']
  set p : (Fin K → ℝ) → ℝ := condBlockWeightReal ha hN y
  set q : (Fin K → ℝ) → ℝ := fun v ↦
    Real.exp ((N : ℝ) * c / 2 * ∑ k : Fin K, v k) * condBlockWeightReal ha hN y v
  have hp_cont : Continuous p := continuous_condBlockWeightReal ha hN y
  have hq_cont : Continuous q :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_finsetSum _ fun k _ ↦ continuous_apply k))).mul
      (continuous_condBlockWeightReal ha hN y)
  have hp_pos : 0 < ∫ v in closedBox K yL yR, p v := by
    obtain ⟨hZp, hZn⟩ := condBlockZ_pos_and_ne_top ha hN hy
    rw [← condBlockZ_toReal_eq_setIntegral_closedBox ha hN hy le_rfl le_rfl]
    exact ENNReal.toReal_pos hZp.ne' hZn
  have hq_pos : 0 < ∫ v in closedBox K yL yR, q v := by
    have hden_pos : 0 < ∫ u in closedBox K (yL + (-c)) (yR + (-c)),
        condBlockWeightReal ha hN (fun r ↦ y r - c) u := by
      obtain ⟨hZp, hZn⟩ := condBlockZ_pos_and_ne_top ha hN hyc
      rw [← condBlockZ_toReal_eq_setIntegral_closedBox ha hN hyc
        (by dsimp [yL]; linarith) (by dsimp [yR]; linarith)]
      exact ENNReal.toReal_pos hZp.ne' hZn
    rw [hden_eq] at hden_pos
    exact pos_of_mul_pos_right hden_pos (Real.exp_pos _).le
  rw [div_le_div_iff₀ hq_pos hp_pos]
  refine holley_tail_lower_le hLR.le hp_cont.continuousOn hq_cont.continuousOn
    (fun v _ ↦ condBlockWeightReal_nonneg ha hN hy v)
    (fun v _ ↦ mul_nonneg (Real.exp_pos _).le (condBlockWeightReal_nonneg ha hN hy v))
    (fun u _ v _ ↦ ?_) j t
  have hsm := condBlockWeightReal_logSupermodular ha hN hy u v
  have hsum_le : ∑ k : Fin K, v k ≤ ∑ k : Fin K, (u ⊔ v) k :=
    Finset.sum_le_sum fun k _ ↦ le_max_right _ _
  have hlam : 0 ≤ (N : ℝ) * c / 2 := by positivity
  have hexp_le : Real.exp ((N : ℝ) * c / 2 * ∑ k : Fin K, v k) ≤
      Real.exp ((N : ℝ) * c / 2 * ∑ k : Fin K, (u ⊔ v) k) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsum_le hlam)
  dsimp only [p, q]
  calc condBlockWeightReal ha hN y u *
        (Real.exp ((N : ℝ) * c / 2 * ∑ k : Fin K, v k) * condBlockWeightReal ha hN y v)
      = Real.exp ((N : ℝ) * c / 2 * ∑ k : Fin K, v k) *
        (condBlockWeightReal ha hN y u * condBlockWeightReal ha hN y v) := by ring
    _ ≤ Real.exp ((N : ℝ) * c / 2 * ∑ k : Fin K, (u ⊔ v) k) *
        (condBlockWeightReal ha hN y (u ⊔ v) * condBlockWeightReal ha hN y (u ⊓ v)) :=
        mul_le_mul hexp_le hsm
          (mul_nonneg (condBlockWeightReal_nonneg ha hN hy u)
            (condBlockWeightReal_nonneg ha hN hy v))
          (Real.exp_pos _).le
    _ = Real.exp ((N : ℝ) * c / 2 * ∑ k : Fin K, (u ⊔ v) k) *
        condBlockWeightReal ha hN y (u ⊔ v) * condBlockWeightReal ha hN y (u ⊓ v) := by ring

private lemma abs_log_cross_ratio_le {t yL yR a1 a2 d : ℝ}
    (htL : yL ≤ t) (htR : t ≤ yR) (hd : 0 < d)
    (h1 : d ≤ t - a1) (h2 : d ≤ t - a2) (h3 : d ≤ yL - a1) (h4 : d ≤ yL - a2) :
    |Real.log (((t - a1) * (yL - a2)) / ((t - a2) * (yL - a1)))| ≤
      (yR - yL) * |a1 - a2| / d ^ 2 := by
  have hp1 : 0 < t - a1 := lt_of_lt_of_le hd h1
  have hp2 : 0 < t - a2 := lt_of_lt_of_le hd h2
  have hp3 : 0 < yL - a1 := lt_of_lt_of_le hd h3
  have hp4 : 0 < yL - a2 := lt_of_lt_of_le hd h4
  set r := ((t - a1) * (yL - a2)) / ((t - a2) * (yL - a1))
  have hr_pos : 0 < r := by positivity
  rw [abs_le]
  constructor
  · have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hr_pos)
    rw [Real.log_inv] at hlog
    have hsub : r⁻¹ - 1 = (t - yL) * (a2 - a1) / ((t - a1) * (yL - a2)) := by
      dsimp only [r]; field_simp [hp1.ne', hp2.ne', hp3.ne', hp4.ne']; ring
    have hbound : r⁻¹ - 1 ≤ (yR - yL) * |a1 - a2| / d ^ 2 := by
      rw [hsub]
      calc (t - yL) * (a2 - a1) / ((t - a1) * (yL - a2))
          ≤ |(t - yL) * (a2 - a1) / ((t - a1) * (yL - a2))| := le_abs_self _
        _ = (t - yL) * |a1 - a2| / ((t - a1) * (yL - a2)) := by
            rw [abs_div, abs_mul, abs_of_nonneg (sub_nonneg.mpr htL),
              abs_sub_comm a2 a1, abs_of_pos (mul_pos hp1 hp4)]
        _ ≤ (yR - yL) * |a1 - a2| / d ^ 2 := by
            refine div_le_div₀ (by nlinarith [htR, htL, abs_nonneg (a1 - a2)])
              (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
              (pow_pos hd 2) (by nlinarith [h1, h4])
    linarith
  · have hlog := Real.log_le_sub_one_of_pos hr_pos
    have hsub : r - 1 = (t - yL) * (a1 - a2) / ((t - a2) * (yL - a1)) := by
      dsimp only [r]; field_simp [hp1.ne', hp2.ne', hp3.ne', hp4.ne']; ring
    have hbound : r - 1 ≤ (yR - yL) * |a1 - a2| / d ^ 2 := by
      rw [hsub]
      calc (t - yL) * (a1 - a2) / ((t - a2) * (yL - a1))
          ≤ |(t - yL) * (a1 - a2) / ((t - a2) * (yL - a1))| := le_abs_self _
        _ = (t - yL) * |a1 - a2| / ((t - a2) * (yL - a1)) := by
            rw [abs_div, abs_mul, abs_of_nonneg (sub_nonneg.mpr htL),
              abs_of_pos (mul_pos hp2 hp3)]
        _ ≤ (yR - yL) * |a1 - a2| / d ^ 2 := by
            refine div_le_div₀ (by nlinarith [htR, htL, abs_nonneg (a1 - a2)])
              (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
              (pow_pos hd 2) (by nlinarith [h2, h3])
    linarith

/-- **Same-chamber far-particle density ratio bound**: if `y₁, y₂ ∈ extWeylChamber` share
the same block endpoints (`yL, yR`) and every differing exterior coordinate lies at distance
`≥ d > 0` from `[yL, yR]`, then for every measurable set `S`,
`σ_{y₁}(S) ≤ exp(2 M) * σ_{y₂}(S)` with
`M = K * (yR - yL) * (∑ r, |y₁ r - y₂ r|) / d^2`. -/
theorem goeCondBlockMeasure_real_le_exp_osc {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {y₁ y₂ : BlockExt N a K → ℝ}
    (hy₁ : y₁ ∈ extWeylChamber N a K) (hy₂ : y₂ ∈ extWeylChamber N a K)
    (hL_eq : y₁ (blockLeftIdx ha hN) = y₂ (blockLeftIdx ha hN))
    (hR_eq : y₁ (blockRightIdx hN) = y₂ (blockRightIdx hN))
    {d : ℝ} (hd : 0 < d)
    (hfar : ∀ r : BlockExt N a K, y₁ r ≠ y₂ r →
      (r.1.val < a → d ≤ y₁ (blockLeftIdx ha hN) - y₁ r ∧
        d ≤ y₁ (blockLeftIdx ha hN) - y₂ r) ∧
      (¬r.1.val < a → d ≤ y₁ r - y₁ (blockRightIdx hN) ∧
        d ≤ y₂ r - y₁ (blockRightIdx hN)))
    {S : Set (Fin K → ℝ)} (hS : MeasurableSet S) :
    let yL := y₁ (blockLeftIdx ha hN)
    let yR := y₁ (blockRightIdx hN)
    let M : ℝ := (K : ℝ) * (yR - yL) * (∑ r : BlockExt N a K, |y₁ r - y₂ r|) / d ^ 2
    (goeCondBlockMeasure ha hN y₁).real S ≤
      Real.exp (2 * M) * (goeCondBlockMeasure ha hN y₂).real S := by
  set yL := y₁ (blockLeftIdx ha hN)
  set yR := y₁ (blockRightIdx hN)
  set M : ℝ := (K : ℝ) * (yR - yL) * (∑ r : BlockExt N a K, |y₁ r - y₂ r|) / d ^ 2
  have hLR : yL < yR := (extWeylChamber_def N a K ▸ hy₁) (blockLeftIdx ha hN) (blockRightIdx hN)
    (by rw [Fin.lt_def, blockLeftIdx_def, blockRightIdx_def]; dsimp; omega)
  let c_r : BlockExt N a K → ℝ := fun r ↦
    if y₁ r = y₂ r then 1
    else if r.1.val < a then (yL - y₁ r) / (yL - y₂ r)
    else (y₁ r - yL) / (y₂ r - yL)
  have hc_pos (r : BlockExt N a K) : 0 < c_r r := by
    dsimp only [c_r]
    split_ifs with heq hr
    · exact zero_lt_one
    · obtain ⟨hL, _⟩ := hfar r heq
      obtain ⟨h1, h2⟩ := hL hr
      exact div_pos (lt_of_lt_of_le hd h1) (lt_of_lt_of_le hd h2)
    · obtain ⟨_, hR⟩ := hfar r heq
      obtain ⟨h1, h2⟩ := hR hr
      exact div_pos (by linarith) (by linarith)
  set C : ℝ := (∏ r : BlockExt N a K, c_r r) ^ K
  have hC_pos : 0 < C := pow_pos (Finset.prod_pos fun r _ ↦ hc_pos r) K
  have hratio : ∀ u : Fin K → ℝ,
      Real.exp (-M) * C * condBlockWeightReal ha hN y₂ u ≤
        condBlockWeightReal ha hN y₁ u ∧
      condBlockWeightReal ha hN y₁ u ≤
        Real.exp M * C * condBlockWeightReal ha hN y₂ u := fun u ↦ by
    by_cases hu : u ∈ blockChamber K yL yR
    · have hu' := blockChamber_def K yL yR ▸ hu
      have hu2 : u ∈ blockChamber K (y₂ (blockLeftIdx ha hN)) (y₂ (blockRightIdx hN)) := by
        rwa [← hL_eq, ← hR_eq]
      have hw1_pos := condBlockWeightReal_pos ha hN hy₁ hu
      have hw2_pos := condBlockWeightReal_pos ha hN hy₂ hu2
      have hterm (j : Fin K) (r : BlockExt N a K) :
          let g1 := if r.1.val < a then u j - y₁ r else y₁ r - u j
          let g2 := if r.1.val < a then u j - y₂ r else y₂ r - u j
          |Real.log (g1 / (c_r r * g2))| ≤ (yR - yL) * |y₁ r - y₂ r| / d ^ 2 := by
        dsimp only
        by_cases heq : y₁ r = y₂ r
        · have hg1_pos := condBlock_ext_gap_pos ha hN hy₁ hu j r
          have hcr1 : c_r r = 1 := by simp [c_r, heq]
          rw [hcr1, one_mul, ← heq, div_self hg1_pos.ne', Real.log_one, abs_zero]
          have : 0 ≤ yR - yL := sub_nonneg.mpr hLR.le
          positivity
        · by_cases hr : r.1.val < a
          · simp only [hr, ↓reduceIte, c_r, heq]
            obtain ⟨hL, _⟩ := hfar r heq
            obtain ⟨h1, h2⟩ := hL hr
            have hrew : (u j - y₁ r) / ((yL - y₁ r) / (yL - y₂ r) * (u j - y₂ r)) =
                ((u j - y₁ r) * (yL - y₂ r)) / ((u j - y₂ r) * (yL - y₁ r)) := by
              have hp1 : 0 < yL - y₂ r := lt_of_lt_of_le hd h2
              have hp2 : 0 < yL - y₁ r := lt_of_lt_of_le hd h1
              have hp3 : 0 < u j - y₂ r := by linarith [(hu'.2 j).1]
              field_simp [hp1.ne', hp2.ne', hp3.ne']
            rw [hrew]
            exact abs_log_cross_ratio_le (hu'.2 j).1.le (hu'.2 j).2.le hd
              (by linarith [(hu'.2 j).1]) (by linarith [(hu'.2 j).1]) h1 h2
          · simp only [hr, ↓reduceIte, c_r, heq]
            obtain ⟨_, hR⟩ := hfar r heq
            obtain ⟨h1, h2⟩ := hR hr
            have hinv : Real.log (((y₁ r - u j) * (y₂ r - yL)) /
                ((y₂ r - u j) * (y₁ r - yL))) =
                -Real.log ((((-yL) - (-y₁ r)) * ((-u j) - (-y₂ r))) /
                  (((-yL) - (-y₂ r)) * ((-u j) - (-y₁ r)))) := by
              rw [← Real.log_inv]; congr 1
              rw [show (-yL) - (-y₁ r) = y₁ r - yL by ring,
                show (-u j) - (-y₂ r) = y₂ r - u j by ring,
                show (-yL) - (-y₂ r) = y₂ r - yL by ring,
                show (-u j) - (-y₁ r) = y₁ r - u j by ring, inv_div]
              ring
            have hrew2 : (y₁ r - u j) / ((y₁ r - yL) / (y₂ r - yL) * (y₂ r - u j)) =
                ((y₁ r - u j) * (y₂ r - yL)) / ((y₂ r - u j) * (y₁ r - yL)) := by
              have hp1 : 0 < y₂ r - yL := by linarith
              have hp2 : 0 < y₁ r - yL := by linarith
              have hp3 : 0 < y₂ r - u j := by linarith [(hu'.2 j).2]
              field_simp [hp1.ne', hp2.ne', hp3.ne']
            rw [hrew2, hinv, abs_neg]
            have hbound' := abs_log_cross_ratio_le (t := -yL) (yL := -u j) (yR := -yL)
              (a1 := -y₁ r) (a2 := -y₂ r) (d := d)
              (by linarith [(hu'.2 j).1]) le_rfl hd
              (by linarith) (by linarith)
              (by linarith [(hu'.2 j).2]) (by linarith [(hu'.2 j).2])
            have hdist_le : (-yL - -u j) * |-y₁ r - -y₂ r| / d ^ 2 ≤
                (yR - yL) * |y₁ r - y₂ r| / d ^ 2 := by
              have habs : |-y₁ r - -y₂ r| = |y₁ r - y₂ r| := by
                rw [show -y₁ r - -y₂ r = -(y₁ r - y₂ r) by ring, abs_neg]
              rw [habs]
              exact div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right (by linarith [(hu'.2 j).2]) (abs_nonneg _))
                (sq_nonneg d)
            exact hbound'.trans hdist_le
      have hdiv_eq : condBlockWeightReal ha hN y₁ u / (C * condBlockWeightReal ha hN y₂ u) =
          ∏ j : Fin K, ∏ r : BlockExt N a K,
            ((if r.1.val < a then u j - y₁ r else y₁ r - u j) /
              (c_r r * (if r.1.val < a then u j - y₂ r else y₂ r - u j))) := by
        rw [condBlockWeightReal_def, condBlockWeightReal_def,
          Set.indicator_of_mem hu, Set.indicator_of_mem hu2]
        have hC_prod : C = ∏ _j : Fin K, ∏ r : BlockExt N a K, c_r r := by
          simp [C, Finset.prod_const, Fintype.card_fin]
        have he1 : 0 < Real.exp (-(N : ℝ) / 4 * ∑ j : Fin K, (u j) ^ 2) := Real.exp_pos _
        have hv1 : 0 < ∏ p : {ij : Fin K × Fin K // ij.1 < ij.2}, (u p.1.2 - u p.1.1) :=
          Finset.prod_pos fun p _ ↦ sub_pos.mpr (hu'.1 p.2)
        have hprod_div : ∀ (j : Fin K),
            (∏ r : BlockExt N a K, (if r.1.val < a then u j - y₁ r else y₁ r - u j)) /
              ((∏ r : BlockExt N a K, c_r r) *
                ∏ r : BlockExt N a K, (if r.1.val < a then u j - y₂ r else y₂ r - u j)) =
              ∏ r : BlockExt N a K,
                ((if r.1.val < a then u j - y₁ r else y₁ r - u j) /
                  (c_r r * (if r.1.val < a then u j - y₂ r else y₂ r - u j))) := fun j ↦ by
          rw [← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
        calc _ = (∏ j : Fin K, ∏ r : BlockExt N a K,
                  (if r.1.val < a then u j - y₁ r else y₁ r - u j)) /
                (C * ∏ j : Fin K, ∏ r : BlockExt N a K,
                  (if r.1.val < a then u j - y₂ r else y₂ r - u j)) := by
              have hne : Real.exp (-(N : ℝ) / 4 * ∑ j : Fin K, (u j) ^ 2) *
                  (∏ p : {ij : Fin K × Fin K // ij.1 < ij.2}, (u p.1.2 - u p.1.1)) ≠ 0 :=
                (mul_pos he1 hv1).ne'
              have : ∀ x y z : ℝ, x ≠ 0 → (x * y) / (C * (x * z)) = y / (C * z) := by
                intro x y z hx; field_simp [hx]
              exact this _ _ _ hne
          _ = ∏ j : Fin K,
                ((∏ r : BlockExt N a K, (if r.1.val < a then u j - y₁ r else y₁ r - u j)) /
                  ((∏ r : BlockExt N a K, c_r r) *
                    ∏ r : BlockExt N a K,
                      (if r.1.val < a then u j - y₂ r else y₂ r - u j))) := by
              rw [hC_prod, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
          _ = _ := Finset.prod_congr rfl fun j _ ↦ hprod_div j
      have hlog_bd : |Real.log (condBlockWeightReal ha hN y₁ u /
          (C * condBlockWeightReal ha hN y₂ u))| ≤ M := by
        rw [hdiv_eq, Real.log_prod (fun j _ ↦ Finset.prod_ne_zero_iff.mpr fun r _ ↦
          (div_pos (condBlock_ext_gap_pos ha hN hy₁ hu j r)
            (mul_pos (hc_pos r) (condBlock_ext_gap_pos ha hN hy₂ hu2 j r))).ne')]
        have hinner : ∀ j : Fin K,
            Real.log (∏ r : BlockExt N a K,
              ((if r.1.val < a then u j - y₁ r else y₁ r - u j) /
                (c_r r * (if r.1.val < a then u j - y₂ r else y₂ r - u j)))) =
            ∑ r : BlockExt N a K, Real.log
              ((if r.1.val < a then u j - y₁ r else y₁ r - u j) /
                (c_r r * (if r.1.val < a then u j - y₂ r else y₂ r - u j))) := fun j ↦
          Real.log_prod fun r _ ↦ (div_pos (condBlock_ext_gap_pos ha hN hy₁ hu j r)
            (mul_pos (hc_pos r) (condBlock_ext_gap_pos ha hN hy₂ hu2 j r))).ne'
        simp_rw [hinner]
        calc |∑ j : Fin K, ∑ r : BlockExt N a K, Real.log _|
            ≤ ∑ j : Fin K, |∑ r : BlockExt N a K, Real.log _| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j : Fin K, ∑ r : BlockExt N a K, |Real.log _| :=
              Finset.sum_le_sum fun j _ ↦ Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j : Fin K, ∑ r : BlockExt N a K, (yR - yL) * |y₁ r - y₂ r| / d ^ 2 :=
              Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun r _ ↦ hterm j r
          _ = M := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                ← Finset.sum_div, ← Finset.mul_sum, M]
              ring
      have hr_pos : 0 < condBlockWeightReal ha hN y₁ u / (C * condBlockWeightReal ha hN y₂ u) :=
        div_pos hw1_pos (mul_pos hC_pos hw2_pos)
      obtain ⟨hlo, hhi⟩ := abs_le.mp hlog_bd
      have hlo' : Real.exp (-M) ≤
          condBlockWeightReal ha hN y₁ u / (C * condBlockWeightReal ha hN y₂ u) := by
        rw [← Real.exp_log hr_pos]; exact Real.exp_le_exp.mpr hlo
      have hhi' : condBlockWeightReal ha hN y₁ u / (C * condBlockWeightReal ha hN y₂ u) ≤
          Real.exp M := by
        rw [← Real.exp_log hr_pos]; exact Real.exp_le_exp.mpr hhi
      exact ⟨by
        have := (le_div_iff₀ (mul_pos hC_pos hw2_pos)).mp hlo'
        linarith,
        by
        have := (div_le_iff₀ (mul_pos hC_pos hw2_pos)).mp hhi'
        linarith⟩
    · have hu2 : u ∉ blockChamber K (y₂ (blockLeftIdx ha hN)) (y₂ (blockRightIdx hN)) := by
        rwa [← hL_eq, ← hR_eq]
      rw [condBlockWeightReal_of_not_mem ha hN hu, condBlockWeightReal_of_not_mem ha hN hu2,
        mul_zero, mul_zero]
      exact ⟨le_rfl, le_rfl⟩
  rw [goeCondBlockMeasure_real_eq_div_setIntegral ha hN hy₁ (A := yL) (B := yR) le_rfl le_rfl hS,
    goeCondBlockMeasure_real_eq_div_setIntegral ha hN hy₂ (A := yL) (B := yR)
      (by rw [← hL_eq]) (by rw [← hR_eq]) hS]
  have hint1 : IntegrableOn (condBlockWeightReal ha hN y₁) (closedBox K yL yR) :=
    (continuous_condBlockWeightReal ha hN y₁).continuousOn.integrableOn_compact
      (isCompact_closedBox K yL yR)
  have hint2 : IntegrableOn (condBlockWeightReal ha hN y₂) (closedBox K yL yR) :=
    (continuous_condBlockWeightReal ha hN y₂).continuousOn.integrableOn_compact
      (isCompact_closedBox K yL yR)
  have hZ1_pos : 0 < ∫ u in closedBox K yL yR, condBlockWeightReal ha hN y₁ u := by
    obtain ⟨hZp, hZn⟩ := condBlockZ_pos_and_ne_top ha hN hy₁
    rw [← condBlockZ_toReal_eq_setIntegral_closedBox ha hN hy₁ le_rfl le_rfl]
    exact ENNReal.toReal_pos hZp.ne' hZn
  have hZ2_pos : 0 < ∫ u in closedBox K yL yR, condBlockWeightReal ha hN y₂ u := by
    obtain ⟨hZp, hZn⟩ := condBlockZ_pos_and_ne_top ha hN hy₂
    rw [← condBlockZ_toReal_eq_setIntegral_closedBox ha hN hy₂
      (by rw [← hL_eq]) (by rw [← hR_eq])]
    exact ENNReal.toReal_pos hZp.ne' hZn
  have hnum_le : ∫ u in closedBox K yL yR ∩ S, condBlockWeightReal ha hN y₁ u ≤
      Real.exp M * C * ∫ u in closedBox K yL yR ∩ S, condBlockWeightReal ha hN y₂ u := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on (hint1.mono_set Set.inter_subset_left)
      ((hint2.mono_set Set.inter_subset_left).const_mul (Real.exp M * C))
      ((measurableSet_closedBox K yL yR).inter hS) fun u _ ↦ by
        simpa [mul_assoc] using (hratio u).2
  have hden_ge :
      Real.exp (-M) * C * ∫ u in closedBox K yL yR, condBlockWeightReal ha hN y₂ u ≤
        ∫ u in closedBox K yL yR, condBlockWeightReal ha hN y₁ u := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on (hint2.const_mul (Real.exp (-M) * C)) hint1
      (measurableSet_closedBox K yL yR) fun u _ ↦ by
        simpa [mul_assoc] using (hratio u).1
  have hS2_nn : 0 ≤ ∫ u in closedBox K yL yR ∩ S, condBlockWeightReal ha hN y₂ u :=
    setIntegral_nonneg ((measurableSet_closedBox K yL yR).inter hS) fun u _ ↦
      condBlockWeightReal_nonneg ha hN hy₂ u
  have hexp_mul : Real.exp M * C / (Real.exp (-M) * C) = Real.exp (2 * M) := by
    rw [mul_div_mul_right _ _ hC_pos.ne', ← Real.exp_sub]
    congr 1; ring
  calc (∫ u in closedBox K yL yR ∩ S, condBlockWeightReal ha hN y₁ u) /
        (∫ u in closedBox K yL yR, condBlockWeightReal ha hN y₁ u)
      ≤ (Real.exp M * C * ∫ u in closedBox K yL yR ∩ S, condBlockWeightReal ha hN y₂ u) /
          (Real.exp (-M) * C * ∫ u in closedBox K yL yR, condBlockWeightReal ha hN y₂ u) :=
        div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
    _ = (Real.exp M * C / (Real.exp (-M) * C)) *
          ((∫ u in closedBox K yL yR ∩ S, condBlockWeightReal ha hN y₂ u) /
            (∫ u in closedBox K yL yR, condBlockWeightReal ha hN y₂ u)) := by ring
    _ = Real.exp (2 * M) * _ := by rw [hexp_mul]


end ProbabilityTheory
