module

public import PaperLib.NumericalAnalysis.NeuralNetwork.SigmoidalOperator.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Costarelli–Spigler Discrete Neural Network Operators

Formalization of the univariate and multivariate Costarelli–Spigler discrete neural network
operators `F_n` on `[0, 1]` and `[0, 1]^d`, their continuity, constant-reproduction, monotonicity,
and uniform `L^∞` boundedness properties, together with pointwise convergence at continuity points
and uniform convergence for continuous functions.

## Main definitions

* `PaperLib.NumericalAnalysis.discreteNNUnitInterval`,
  `PaperLib.NumericalAnalysis.discreteNNUnitInterval_def`,
  `PaperLib.NumericalAnalysis.discreteNNUnitInterval_apply`: univariate Costarelli–Spigler
  discrete neural network operator `F_n` on `[0, 1]`.
* `PaperLib.NumericalAnalysis.discreteNNCube`, `PaperLib.NumericalAnalysis.discreteNNCube_def`,
  `PaperLib.NumericalAnalysis.discreteNNCube_apply`: multivariate Costarelli–Spigler discrete
  neural network operator `F_{n, d}` on `[0, 1]^d`.

## Main results

* Univariate operator properties and convergence:
  `PaperLib.NumericalAnalysis.continuousOn_discreteNNUnitInterval`,
  `PaperLib.NumericalAnalysis.discreteNNUnitInterval_const`,
  `PaperLib.NumericalAnalysis.discreteNNUnitInterval_mono`,
  `PaperLib.NumericalAnalysis.abs_discreteNNUnitInterval_le`,
  `PaperLib.NumericalAnalysis.tendsto_discreteNNUnitInterval_at_continuousWithinAt`, and
  `PaperLib.NumericalAnalysis.tendsto_uniform_discreteNNUnitInterval`.
* Multivariate operator properties and convergence:
  `PaperLib.NumericalAnalysis.continuousOn_discreteNNCube`,
  `PaperLib.NumericalAnalysis.discreteNNCube_const`,
  `PaperLib.NumericalAnalysis.discreteNNCube_mono`,
  `PaperLib.NumericalAnalysis.abs_discreteNNCube_le`,
  `PaperLib.NumericalAnalysis.tendsto_discreteNNCube_at_continuousWithinAt`, and
  `PaperLib.NumericalAnalysis.tendsto_uniform_discreteNNCube`.

## References

* D. Costarelli and R. Spigler, *Approximation results for neural network operators activated by
  sigmoidal functions*, Neural Networks **44** (2013), 101–106, DOI
  `10.1016/j.neunet.2013.03.015`.
* D. Costarelli and R. Spigler, *Multivariate neural network operators with sigmoidal activation
  functions*, Neural Networks **48** (2013), 72–77, DOI `10.1016/j.neunet.2013.07.009`.
-/

public section

open Filter Set
open scoped BigOperators Topology

namespace PaperLib.NumericalAnalysis

/-! ### Auxiliary Tail Bounds for Univariate and Multivariate Kernels -/

section TailBounds

private lemma multiSigmoidalKernel_denom_pos {σ : ℝ → ℝ} [IsRegularSigmoidal σ] {d : ℕ}
    (n : ℕ) {x : EuclideanSpace ℝ (Fin d)} (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
    0 < ∑ k : Fin d → Fin (n + 1),
      multiSigmoidalKernel σ (fun i ↦ (n : ℝ) * x i - (k i : ℕ)) := by
  have hpow : 0 < (sigmoidalKernel σ 1) ^ d := pow_pos (sigmoidalKernel_one_pos (σ := σ)) d
  exact hpow.trans_le (sum_univ_multiSigmoidalKernel_ge (σ := σ) n fun i _ ↦ hx i)

private lemma multiSigmoidalKernel_tail_sum_le {σ : ℝ → ℝ} [IsRegularSigmoidal σ] {d : ℕ}
    {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) {x : EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin d → Fin (n + 1) ↦
        ∃ i : Fin d, δ ≤ |x i - ((k i : ℕ) : ℝ) / n|),
        multiSigmoidalKernel σ (fun i ↦ (n : ℝ) * x i - (k i : ℕ)) ≤
      (d : ℝ) * ((1 - σ ((n : ℝ) * δ - 1)) + σ (-((n : ℝ) * δ) + 1)) := by
  let S (i : Fin d) : Finset (Fin d → Fin (n + 1)) :=
    Finset.univ.filter fun k ↦ δ ≤ |x i - ((k i : ℕ) : ℝ) / n|
  have hnonneg : ∀ k : Fin d → Fin (n + 1),
      0 ≤ multiSigmoidalKernel σ (fun i ↦ (n : ℝ) * x i - (k i : ℕ)) := fun k ↦
    multiSigmoidalKernel_nonneg _
  have hsum_sub :
      ∑ k ∈ Finset.univ.filter (fun k : Fin d → Fin (n + 1) ↦
          ∃ i : Fin d, δ ≤ |x i - ((k i : ℕ) : ℝ) / n|),
          multiSigmoidalKernel σ (fun i ↦ (n : ℝ) * x i - (k i : ℕ)) ≤
        ∑ i : Fin d, ∑ k ∈ S i, multiSigmoidalKernel σ (fun j ↦ (n : ℝ) * x j - (k j : ℕ)) := by
    classical
    dsimp only [S]
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    by_cases hex : ∃ i : Fin d, δ ≤ |x i - ((k i : ℕ) : ℝ) / n|
    · simp only [hex, ↓reduceIte]
      rcases hex with ⟨i₀, hi₀⟩
      refine le_trans ?_
        (Finset.single_le_sum (f := fun i : Fin d ↦
          if δ ≤ |x i - ((k i : ℕ) : ℝ) / n| then
            multiSigmoidalKernel σ (fun j ↦ (n : ℝ) * x j - (k j : ℕ)) else 0)
          (fun i _ ↦ by split_ifs <;> [exact hnonneg k; exact le_rfl]) (Finset.mem_univ i₀))
      simp [hi₀]
    · simp only [hex, ↓reduceIte]
      exact Finset.sum_nonneg fun i _ ↦ by split_ifs <;> [exact hnonneg k; exact le_rfl]
  have hcoord (i : Fin d) :
      ∑ k ∈ S i, multiSigmoidalKernel σ (fun j ↦ (n : ℝ) * x j - (k j : ℕ)) ≤
        (1 - σ ((n : ℝ) * δ - 1)) + σ (-((n : ℝ) * δ) + 1) := by
    let g : Fin d → Fin (n + 1) → ℝ := fun j m ↦
      if j = i then
        if δ ≤ |x i - ((m : ℕ) : ℝ) / n| then sigmoidalKernel σ ((n : ℝ) * x j - (m : ℕ)) else 0
      else sigmoidalKernel σ ((n : ℝ) * x j - (m : ℕ))
    have hsum_eq :
        ∑ k ∈ S i, multiSigmoidalKernel σ (fun j ↦ (n : ℝ) * x j - (k j : ℕ)) =
          ∑ k : Fin d → Fin (n + 1), ∏ j : Fin d, g j (k j) := by
      have hite (k : Fin d → Fin (n + 1)) :
          (if δ ≤ |x i - ((k i : ℕ) : ℝ) / n| then
              multiSigmoidalKernel σ (fun j ↦ (n : ℝ) * x j - (k j : ℕ)) else 0) =
            ∏ j : Fin d, g j (k j) := by
        by_cases hkδ : δ ≤ |x i - ((k i : ℕ) : ℝ) / n|
        · simp only [hkδ, ↓reduceIte, multiSigmoidalKernel_apply]
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          by_cases hj : j = i
          · subst hj; simp [g, hkδ]
          · simp [g, hj]
        · simp only [hkδ, ↓reduceIte]
          symm
          refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
          simp [g, hkδ]
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun k _ ↦ hite k
    rw [hsum_eq, ← Fintype.prod_sum g]
    have hg_nonneg (j : Fin d) : 0 ≤ ∑ m : Fin (n + 1), g j m := by
      refine Finset.sum_nonneg fun m _ ↦ ?_
      by_cases hj : j = i
      · subst hj
        dsimp only [g]
        simp only [↓reduceIte]
        by_cases hmδ : δ ≤ |x j - ((m : ℕ) : ℝ) / n|
        · simp only [hmδ, ↓reduceIte]; exact sigmoidalKernel_nonneg _
        · simp only [hmδ, ↓reduceIte]; exact le_rfl
      · simp only [g, hj, ↓reduceIte]
        exact sigmoidalKernel_nonneg _
    have hg_le_one (j : Fin d) (hj : j ≠ i) : ∑ m : Fin (n + 1), g j m ≤ 1 := by
      have hsum_j : ∑ m : Fin (n + 1), g j m =
          ∑ m ∈ Finset.range (n + 1), sigmoidalKernel σ ((n : ℝ) * x j - m) := by
        rw [← Fin.sum_univ_eq_sum_range (fun m : ℕ ↦ sigmoidalKernel σ ((n : ℝ) * x j - m)) (n + 1)]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        simp [g, hj]
      rw [hsum_j]
      exact sum_range_sigmoidalKernel_le_one n (x j)
    have hg_i :
        ∑ m : Fin (n + 1), g i m ≤
          (1 - σ ((n : ℝ) * δ - 1)) + σ (-((n : ℝ) * δ) + 1) := by
      have hsum_i : ∑ m : Fin (n + 1), g i m =
          ∑ m ∈ (Finset.range (n + 1)).filter (fun m : ℕ ↦ δ ≤ |x i - (m : ℝ) / n|),
            sigmoidalKernel σ ((n : ℝ) * x i - m) := by
        rw [Finset.sum_filter,
          ← Fin.sum_univ_eq_sum_range
            (fun m : ℕ ↦
              if δ ≤ |x i - (m : ℝ) / n| then sigmoidalKernel σ ((n : ℝ) * x i - m) else 0)
            (n + 1)]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        simp [g]
      rw [hsum_i]
      exact sum_range_filter_dist_sigmoidalKernel_le
        IsRegularSigmoidal.monotone IsRegularSigmoidal.isSigmoidal hn hδ (hx i)
    have hprod_le : ∏ j : Fin d, (∑ m : Fin (n + 1), g j m) ≤ ∑ m : Fin (n + 1), g i m := by
      rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ ∑ m : Fin (n + 1), g j m)
        (Finset.mem_univ i)]
      refine mul_le_of_le_one_right (hg_nonneg i) ?_
      refine Finset.prod_le_one₀ (fun j _ ↦ hg_nonneg j) fun j hj ↦ ?_
      exact hg_le_one j (Finset.mem_erase.mp hj).1
    exact hprod_le.trans hg_i
  calc
    ∑ k ∈ Finset.univ.filter (fun k : Fin d → Fin (n + 1) ↦
        ∃ i : Fin d, δ ≤ |x i - ((k i : ℕ) : ℝ) / n|),
        multiSigmoidalKernel σ (fun i ↦ (n : ℝ) * x i - (k i : ℕ))
        ≤ ∑ i : Fin d, ∑ k ∈ S i, multiSigmoidalKernel σ (fun j ↦ (n : ℝ) * x j - (k j : ℕ)) :=
      hsum_sub
    _ ≤ ∑ _i : Fin d, ((1 - σ ((n : ℝ) * δ - 1)) + σ (-((n : ℝ) * δ) + 1)) :=
      Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = (d : ℝ) * ((1 - σ ((n : ℝ) * δ - 1)) + σ (-((n : ℝ) * δ) + 1)) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma tendsto_tail_bound {σ : ℝ → ℝ} [IsRegularSigmoidal σ] {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ (1 - σ ((n : ℝ) * δ - 1)) + σ (-((n : ℝ) * δ) + 1)) atTop (𝓝 0) := by
  have hmul : Tendsto (fun n : ℕ ↦ (n : ℝ) * δ) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hδ
  have ht1 : Tendsto (fun n : ℕ ↦ 1 - σ ((n : ℝ) * δ - 1)) atTop (𝓝 0) := by
    have ht := (IsRegularSigmoidal.tendsto_top (σ := σ)).comp
      (Filter.tendsto_atTop_add_const_right _ (-1) hmul)
    have hsub : Tendsto (fun n : ℕ ↦ (1 : ℝ) - σ ((n : ℝ) * δ - 1)) atTop (𝓝 (1 - 1)) :=
      tendsto_const_nhds.sub ht
    simpa only [sub_self] using hsub
  have ht2 : Tendsto (fun n : ℕ ↦ σ (-((n : ℝ) * δ) + 1)) atTop (𝓝 0) := by
    have hneg : Tendsto (fun n : ℕ ↦ -((n : ℝ) * δ) + 1) atTop atBot :=
      Filter.tendsto_atBot_add_const_right _ 1 (Filter.tendsto_neg_atTop_atBot.comp hmul)
    exact (IsRegularSigmoidal.tendsto_bot (σ := σ)).comp hneg
  simpa using ht1.add ht2

end TailBounds

/-! ### Univariate Costarelli–Spigler Discrete NN Operator `F_n` -/

section UnivariateOperator

/-- Univariate Costarelli–Spigler discrete neural network operator:
`F_n f (x) = (∑ k ≤ n, f (k / n) * φ_σ (n * x - k)) / (∑ k ≤ n, φ_σ (n * x - k))`. -/
noncomputable def discreteNNUnitInterval (σ : ℝ → ℝ) (n : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (∑ k ∈ Finset.range (n + 1), f ((k : ℝ) / n) * sigmoidalKernel σ ((n : ℝ) * x - k)) /
    (∑ k ∈ Finset.range (n + 1), sigmoidalKernel σ ((n : ℝ) * x - k))

lemma discreteNNUnitInterval_def (σ : ℝ → ℝ) (n : ℕ) (f : ℝ → ℝ) :
    discreteNNUnitInterval σ n f = fun x ↦
      (∑ k ∈ Finset.range (n + 1), f ((k : ℝ) / n) * sigmoidalKernel σ ((n : ℝ) * x - k)) /
        (∑ k ∈ Finset.range (n + 1), sigmoidalKernel σ ((n : ℝ) * x - k)) := by
  rfl

@[grind =]
lemma discreteNNUnitInterval_apply (σ : ℝ → ℝ) (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    discreteNNUnitInterval σ n f x =
      (∑ k ∈ Finset.range (n + 1), f ((k : ℝ) / n) * sigmoidalKernel σ ((n : ℝ) * x - k)) /
        (∑ k ∈ Finset.range (n + 1), sigmoidalKernel σ ((n : ℝ) * x - k)) := by
  rfl

/-- Continuity of `discreteNNUnitInterval σ n f` on `[0, 1]` for regular sigmoidal `σ`. -/
theorem continuousOn_discreteNNUnitInterval {σ : ℝ → ℝ} [IsRegularSigmoidal σ] (n : ℕ)
    (f : ℝ → ℝ) : ContinuousOn (discreteNNUnitInterval σ n f) (Set.Icc 0 1) := by
  have hnum : Continuous fun x : ℝ ↦
      ∑ k ∈ Finset.range (n + 1), f ((k : ℝ) / n) * sigmoidalKernel σ ((n : ℝ) * x - k) := by
    refine continuous_finsetSum _ fun k _ ↦ continuous_const.mul ?_
    exact (continuous_sigmoidalKernel IsRegularSigmoidal.continuous).comp
      ((continuous_const.mul continuous_id).sub continuous_const)
  have hden : Continuous fun x : ℝ ↦
      ∑ k ∈ Finset.range (n + 1), sigmoidalKernel σ ((n : ℝ) * x - k) := by
    refine continuous_finsetSum _ fun k _ ↦ ?_
    exact (continuous_sigmoidalKernel IsRegularSigmoidal.continuous).comp
      ((continuous_const.mul continuous_id).sub continuous_const)
  refine hnum.continuousOn.div hden.continuousOn fun x hx ↦ ?_
  exact ((sigmoidalKernel_one_pos (σ := σ)).trans_le (sum_range_sigmoidalKernel_ge n hx)).ne'

/-- Constant reproduction of `discreteNNUnitInterval σ n` on `[0, 1]`. -/
theorem discreteNNUnitInterval_const {σ : ℝ → ℝ} [IsRegularSigmoidal σ] (n : ℕ) (c : ℝ)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    discreteNNUnitInterval σ n (fun _ ↦ c) x = c := by
  rw [discreteNNUnitInterval_apply, ← Finset.mul_sum]
  have hden : ∑ k ∈ Finset.range (n + 1), sigmoidalKernel σ ((n : ℝ) * x - k) ≠ 0 :=
    ((sigmoidalKernel_one_pos (σ := σ)).trans_le (sum_range_sigmoidalKernel_ge n hx)).ne'
  exact mul_div_cancel_right₀ c hden

/-- Monotonicity of `discreteNNUnitInterval σ n` on `[0, 1]` for regular sigmoidal `σ`. -/
theorem discreteNNUnitInterval_mono {σ : ℝ → ℝ} [IsRegularSigmoidal σ] (n : ℕ)
    {f g : ℝ → ℝ} (hfg : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ≤ g t) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    discreteNNUnitInterval σ n f x ≤ discreteNNUnitInterval σ n g x := by
  by_cases hn : n = 0
  · subst hn
    simp only [discreteNNUnitInterval_apply, Nat.zero_add, Finset.range_one, Finset.sum_singleton,
      CharP.cast_eq_zero, div_zero, zero_mul, zero_sub]
    have h0 := hfg 0 ⟨le_rfl, zero_le_one⟩
    have hpos : 0 < sigmoidalKernel σ 0 :=
      (sigmoidalKernel_one_pos (σ := σ)).trans_le
        (sigmoidalKernel_antitoneOn_nonneg (Set.mem_Ici.mpr le_rfl)
          (Set.mem_Ici.mpr zero_le_one) zero_le_one)
    rw [neg_zero]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h0 hpos.le) hpos.le
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    have hden_pos : 0 < ∑ k ∈ Finset.range (n + 1), sigmoidalKernel σ ((n : ℝ) * x - k) :=
      (sigmoidalKernel_one_pos (σ := σ)).trans_le (sum_range_sigmoidalKernel_ge n hx)
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun k hk ↦ ?_) hden_pos.le
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hgrid : (k : ℝ) / n ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg n),
        (div_le_one (Nat.cast_pos.mpr hn_pos)).mpr (Nat.cast_le.mpr hkn)⟩
    exact mul_le_mul_of_nonneg_right (hfg _ hgrid) (sigmoidalKernel_nonneg _)

/-- Uniform `L^∞` bound `|F_n f x| ≤ M` on `[0, 1]` when `|f| ≤ M` on `[0, 1]`. -/
theorem abs_discreteNNUnitInterval_le {σ : ℝ → ℝ} [IsRegularSigmoidal σ] (n : ℕ)
    {f : ℝ → ℝ} {M : ℝ} (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, |f t| ≤ M) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |discreteNNUnitInterval σ n f x| ≤ M := by
  rw [abs_le]
  have hlow : -M = discreteNNUnitInterval σ n (fun _ ↦ -M) x :=
    (discreteNNUnitInterval_const n (-M) hx).symm
  have hhigh : M = discreteNNUnitInterval σ n (fun _ ↦ M) x :=
    (discreteNNUnitInterval_const n M hx).symm
  exact ⟨hlow ▸ discreteNNUnitInterval_mono n (fun t ht ↦ (abs_le.mp (hM t ht)).1) hx,
    hhigh ▸ discreteNNUnitInterval_mono n (fun t ht ↦ (abs_le.mp (hM t ht)).2) hx⟩

private lemma abs_discreteNNUnitInterval_sub_le {σ : ℝ → ℝ} [IsRegularSigmoidal σ]
    {n : ℕ} (hn : 0 < n) {f : ℝ → ℝ} {M ε δ : ℝ} (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, |f t| ≤ M)
    (hδ : 0 < δ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hloc : ∀ t ∈ Set.Icc (0 : ℝ) 1, |x - t| < δ → |f t - f x| ≤ ε) :
    |discreteNNUnitInterval σ n f x - f x| ≤
      ε + (2 * M / sigmoidalKernel σ 1) * ((1 - σ ((n : ℝ) * δ - 1)) + σ (-((n : ℝ) * δ) + 1)) := by
  have hφ1 : 0 < sigmoidalKernel σ 1 := sigmoidalKernel_one_pos (σ := σ)
  have hden_ge : sigmoidalKernel σ 1 ≤
      ∑ k ∈ Finset.range (n + 1), sigmoidalKernel σ ((n : ℝ) * x - k) :=
    sum_range_sigmoidalKernel_ge n hx
  have hden_pos : 0 < ∑ k ∈ Finset.range (n + 1), sigmoidalKernel σ ((n : ℝ) * x - k) :=
    hφ1.trans_le hden_ge
  have hM0 : 0 ≤ M := (abs_nonneg (f 0)).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  have hdiff :
      discreteNNUnitInterval σ n f x - f x =
        (∑ k ∈ Finset.range (n + 1),
            (f ((k : ℝ) / n) - f x) * sigmoidalKernel σ ((n : ℝ) * x - k)) /
          (∑ k ∈ Finset.range (n + 1), sigmoidalKernel σ ((n : ℝ) * x - k)) := by
    rw [discreteNNUnitInterval_apply]
    simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    field_simp [hden_pos.ne']
  rw [hdiff, abs_div, abs_of_pos hden_pos]
  have hnum_le :
      |∑ k ∈ Finset.range (n + 1),
          (f ((k : ℝ) / n) - f x) * sigmoidalKernel σ ((n : ℝ) * x - k)| ≤
        ∑ k ∈ Finset.range (n + 1),
          |f ((k : ℝ) / n) - f x| * sigmoidalKernel σ ((n : ℝ) * x - k) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [abs_mul, abs_of_nonneg (sigmoidalKernel_nonneg _)]
  let S₁ := (Finset.range (n + 1)).filter fun k : ℕ ↦ |x - (k : ℝ) / n| < δ
  let S₂ := (Finset.range (n + 1)).filter fun k : ℕ ↦ δ ≤ |x - (k : ℝ) / n|
  have hpart :
      ∑ k ∈ Finset.range (n + 1), |f ((k : ℝ) / n) - f x| * sigmoidalKernel σ ((n : ℝ) * x - k) =
        (∑ k ∈ S₁, |f ((k : ℝ) / n) - f x| * sigmoidalKernel σ ((n : ℝ) * x - k)) +
          (∑ k ∈ S₂, |f ((k : ℝ) / n) - f x| * sigmoidalKernel σ ((n : ℝ) * x - k)) := by
    simpa [S₁, S₂, not_lt] using
      (Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1))
        (fun k : ℕ ↦ |x - (k : ℝ) / n| < δ)
        (fun k : ℕ ↦ |f ((k : ℝ) / n) - f x| * sigmoidalKernel σ ((n : ℝ) * x - k))).symm
  have hS₁ :
      ∑ k ∈ S₁, |f ((k : ℝ) / n) - f x| * sigmoidalKernel σ ((n : ℝ) * x - k) ≤
        ε * ∑ k ∈ Finset.range (n + 1), sigmoidalKernel σ ((n : ℝ) * x - k) := by
    calc
      ∑ k ∈ S₁, |f ((k : ℝ) / n) - f x| * sigmoidalKernel σ ((n : ℝ) * x - k)
          ≤ ∑ k ∈ S₁, ε * sigmoidalKernel σ ((n : ℝ) * x - k) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            rw [Finset.mem_filter, Finset.mem_range] at hk
            have hkn : (k : ℝ) / n ∈ Set.Icc (0 : ℝ) 1 :=
              ⟨div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg n),
                (div_le_one (Nat.cast_pos.mpr hn)).mpr (Nat.cast_le.mpr (Nat.lt_succ_iff.mp hk.1))⟩
            exact mul_le_mul_of_nonneg_right (hloc _ hkn hk.2) (sigmoidalKernel_nonneg _)
      _ = ε * ∑ k ∈ S₁, sigmoidalKernel σ ((n : ℝ) * x - k) := by rw [← Finset.mul_sum]
      _ ≤ ε * ∑ k ∈ Finset.range (n + 1), sigmoidalKernel σ ((n : ℝ) * x - k) := by
            have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hloc x hx (by simpa using hδ))
            exact mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun _ _ _ ↦ sigmoidalKernel_nonneg _) hε0
  have hS₂ :
      ∑ k ∈ S₂, |f ((k : ℝ) / n) - f x| * sigmoidalKernel σ ((n : ℝ) * x - k) ≤
        2 * M * ((1 - σ ((n : ℝ) * δ - 1)) + σ (-((n : ℝ) * δ) + 1)) := by
    calc
      ∑ k ∈ S₂, |f ((k : ℝ) / n) - f x| * sigmoidalKernel σ ((n : ℝ) * x - k)
          ≤ ∑ k ∈ S₂, (2 * M) * sigmoidalKernel σ ((n : ℝ) * x - k) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            rw [Finset.mem_filter, Finset.mem_range] at hk
            have hkn : (k : ℝ) / n ∈ Set.Icc (0 : ℝ) 1 :=
              ⟨div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg n),
                (div_le_one (Nat.cast_pos.mpr hn)).mpr (Nat.cast_le.mpr (Nat.lt_succ_iff.mp hk.1))⟩
            have habs : |f ((k : ℝ) / n) - f x| ≤ 2 * M := by
              have h1 := hM ((k : ℝ) / n) hkn
              have h2 := hM x hx
              have htri := abs_sub (f ((k : ℝ) / n)) (f x)
              linarith
            exact mul_le_mul_of_nonneg_right habs (sigmoidalKernel_nonneg _)
      _ = (2 * M) * ∑ k ∈ S₂, sigmoidalKernel σ ((n : ℝ) * x - k) := by rw [← Finset.mul_sum]
      _ ≤ (2 * M) * ((1 - σ ((n : ℝ) * δ - 1)) + σ (-((n : ℝ) * δ) + 1)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact sum_range_filter_dist_sigmoidalKernel_le
              IsRegularSigmoidal.monotone IsRegularSigmoidal.isSigmoidal hn hδ hx
  have htail0 : 0 ≤ (1 - σ ((n : ℝ) * δ - 1)) + σ (-((n : ℝ) * δ) + 1) := by
    have h1 := IsRegularSigmoidal.le_one (σ := σ) ((n : ℝ) * δ - 1)
    have h2 := IsRegularSigmoidal.nonneg (σ := σ) (-((n : ℝ) * δ) + 1)
    linarith
  have hdiv1 :
      (ε * ∑ k ∈ Finset.range (n + 1), sigmoidalKernel σ ((n : ℝ) * x - k)) /
          (∑ k ∈ Finset.range (n + 1), sigmoidalKernel σ ((n : ℝ) * x - k)) = ε :=
    mul_div_cancel_right₀ ε hden_pos.ne'
  have hdiv2 :
      (2 * M * ((1 - σ ((n : ℝ) * δ - 1)) + σ (-((n : ℝ) * δ) + 1))) /
          (∑ k ∈ Finset.range (n + 1), sigmoidalKernel σ ((n : ℝ) * x - k)) ≤
        (2 * M / sigmoidalKernel σ 1) * ((1 - σ ((n : ℝ) * δ - 1)) + σ (-((n : ℝ) * δ) + 1)) := by
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by positivity) hφ1 hden_ge) htail0
  calc
    |∑ k ∈ Finset.range (n + 1),
        (f ((k : ℝ) / n) - f x) * sigmoidalKernel σ ((n : ℝ) * x - k)| /
        (∑ k ∈ Finset.range (n + 1), sigmoidalKernel σ ((n : ℝ) * x - k))
        ≤ (ε * (∑ k ∈ Finset.range (n + 1), sigmoidalKernel σ ((n : ℝ) * x - k)) +
            2 * M * ((1 - σ ((n : ℝ) * δ - 1)) + σ (-((n : ℝ) * δ) + 1))) /
            (∑ k ∈ Finset.range (n + 1), sigmoidalKernel σ ((n : ℝ) * x - k)) := by
          refine div_le_div_of_nonneg_right (hnum_le.trans ?_) hden_pos.le
          rw [hpart]
          exact add_le_add hS₁ hS₂
    _ = (ε * ∑ k ∈ Finset.range (n + 1), sigmoidalKernel σ ((n : ℝ) * x - k)) /
          (∑ k ∈ Finset.range (n + 1), sigmoidalKernel σ ((n : ℝ) * x - k)) +
          (2 * M * ((1 - σ ((n : ℝ) * δ - 1)) + σ (-((n : ℝ) * δ) + 1))) /
            (∑ k ∈ Finset.range (n + 1), sigmoidalKernel σ ((n : ℝ) * x - k)) := add_div _ _ _
    _ ≤ ε + (2 * M / sigmoidalKernel σ 1) * ((1 - σ ((n : ℝ) * δ - 1)) + σ (-((n : ℝ) * δ) + 1)) :=
      add_le_add hdiv1.le hdiv2

/-- **Costarelli–Spigler univariate pointwise convergence**:
for a bounded function `f : ℝ → ℝ` on `[0, 1]` and a point `x ∈ [0, 1]` where `f` is continuous
within `[0, 1]`, `F_n f x → f x` as `n → ∞`. -/
theorem tendsto_discreteNNUnitInterval_at_continuousWithinAt {σ : ℝ → ℝ} [IsRegularSigmoidal σ]
    {f : ℝ → ℝ} {M : ℝ} (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, |f t| ≤ M)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hcont : ContinuousWithinAt f (Set.Icc 0 1) x) :
    Tendsto (fun n ↦ discreteNNUnitInterval σ n f x) atTop (𝓝 (f x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hcont_m := Metric.continuousWithinAt_iff.mp hcont (ε / 2) (half_pos hε)
  rcases hcont_m with ⟨δ, hδ, hloc⟩
  have ht := (tendsto_tail_bound (σ := σ) hδ).const_mul (2 * M / sigmoidalKernel σ 1)
  rw [mul_zero] at ht
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp ht) (ε / 2) (half_pos hε)
  refine ⟨max N₁ 1, fun n hn ↦ ?_⟩
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.one_pos ((le_max_right N₁ 1).trans hn)
  have hbound := abs_discreteNNUnitInterval_sub_le (σ := σ) hn_pos hM hδ hx
    fun t ht_mem hxt ↦ by
      have hdist : dist t x < δ := by simpa [Real.dist_eq, abs_sub_comm] using hxt
      exact (hloc ht_mem hdist).le
  have htail_lt :
      (2 * M / sigmoidalKernel σ 1) * ((1 - σ ((n : ℝ) * δ - 1)) + σ (-((n : ℝ) * δ) + 1)) <
        ε / 2 := by
    have h := hN₁ n ((le_max_left N₁ 1).trans hn)
    rw [Real.dist_eq, sub_zero] at h
    exact (le_abs_self _).trans_lt h
  rw [Real.dist_eq]
  linarith

/-- **Costarelli–Spigler univariate uniform convergence**:
for `f` continuous on `[0, 1]`, `F_n f → f` uniformly on `[0, 1]` as `n → ∞`. -/
theorem tendsto_uniform_discreteNNUnitInterval {σ : ℝ → ℝ} [IsRegularSigmoidal σ]
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) :
    TendstoUniformlyOn (fun n ↦ discreteNNUnitInterval σ n f) f atTop (Set.Icc 0 1) := by
  have hunif : UniformContinuousOn f (Set.Icc 0 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hM' : ∀ t ∈ Set.Icc (0 : ℝ) 1, |f t| ≤ M := fun t ht ↦ by
    simpa [Real.norm_eq_abs] using hM t ht
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, hloc⟩ := Metric.uniformContinuousOn_iff.mp hunif (ε / 2) (half_pos hε)
  have ht := (tendsto_tail_bound (σ := σ) hδ).const_mul (2 * M / sigmoidalKernel σ 1)
  rw [mul_zero] at ht
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp ht) (ε / 2) (half_pos hε)
  refine Filter.eventually_atTop.mpr ⟨max N₁ 1, fun n hn x hx ↦ ?_⟩
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.one_pos ((le_max_right N₁ 1).trans hn)
  have hbound := abs_discreteNNUnitInterval_sub_le (σ := σ) hn_pos hM' hδ hx
    fun t ht_mem hxt ↦ by
      have hdist : dist t x < δ := by simpa [Real.dist_eq, abs_sub_comm] using hxt
      simpa [Real.dist_eq, abs_sub_comm] using (hloc t ht_mem x hx hdist).le
  have htail_lt :
      (2 * M / sigmoidalKernel σ 1) * ((1 - σ ((n : ℝ) * δ - 1)) + σ (-((n : ℝ) * δ) + 1)) <
        ε / 2 := by
    have h := hN₁ n ((le_max_left N₁ 1).trans hn)
    rw [Real.dist_eq, sub_zero] at h
    exact (le_abs_self _).trans_lt h
  rw [dist_comm, Real.dist_eq]
  linarith

end UnivariateOperator

/-! ### Multivariate Costarelli–Spigler Discrete NN Operator `F_n` -/

section MultivariateOperator

/-- Multivariate Costarelli–Spigler discrete neural network operator on
`EuclideanSpace ℝ (Fin d)`:
`F_n f (x) = (∑ β, f (β / n) * Φ_σ (n * x - β)) / (∑ β, Φ_σ (n * x - β))`. -/
noncomputable def discreteNNCube (σ : ℝ → ℝ) {d : ℕ} (n : ℕ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∑ k : Fin d → Fin (n + 1),
      f (WithLp.toLp 2 fun i ↦ ((k i : ℕ) : ℝ) / n) *
        multiSigmoidalKernel σ (fun i ↦ (n : ℝ) * x i - (k i : ℕ))) /
    (∑ k : Fin d → Fin (n + 1),
      multiSigmoidalKernel σ (fun i ↦ (n : ℝ) * x i - (k i : ℕ)))

lemma discreteNNCube_def (σ : ℝ → ℝ) {d : ℕ} (n : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    discreteNNCube σ n f = fun x ↦
      (∑ k : Fin d → Fin (n + 1),
          f (WithLp.toLp 2 fun i ↦ ((k i : ℕ) : ℝ) / n) *
            multiSigmoidalKernel σ (fun i ↦ (n : ℝ) * x i - (k i : ℕ))) /
        (∑ k : Fin d → Fin (n + 1),
          multiSigmoidalKernel σ (fun i ↦ (n : ℝ) * x i - (k i : ℕ))) := by
  rfl

@[grind =]
lemma discreteNNCube_apply (σ : ℝ → ℝ) {d : ℕ} (n : ℕ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    discreteNNCube σ n f x =
      (∑ k : Fin d → Fin (n + 1),
          f (WithLp.toLp 2 fun i ↦ ((k i : ℕ) : ℝ) / n) *
            multiSigmoidalKernel σ (fun i ↦ (n : ℝ) * x i - (k i : ℕ))) /
        (∑ k : Fin d → Fin (n + 1),
          multiSigmoidalKernel σ (fun i ↦ (n : ℝ) * x i - (k i : ℕ))) := by
  rfl

/-- Continuity of `discreteNNCube σ n f` on `{x | ∀ i, x i ∈ [0, 1]}` for regular sigmoidal `σ`.
-/
theorem continuousOn_discreteNNCube {σ : ℝ → ℝ} [IsRegularSigmoidal σ] {d : ℕ} (n : ℕ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    ContinuousOn (discreteNNCube σ n f)
      {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc 0 1} := by
  have hker_cont (k : Fin d → Fin (n + 1)) :
      Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
        multiSigmoidalKernel σ (fun i ↦ (n : ℝ) * x i - (k i : ℕ)) :=
    (continuous_multiSigmoidalKernel IsRegularSigmoidal.continuous).comp
      (continuous_pi fun i ↦
        (continuous_const.mul (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i)).sub continuous_const)
  have hnum : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
      ∑ k : Fin d → Fin (n + 1),
        f (WithLp.toLp 2 fun i ↦ ((k i : ℕ) : ℝ) / n) *
          multiSigmoidalKernel σ (fun i ↦ (n : ℝ) * x i - (k i : ℕ)) :=
    continuous_finsetSum _ fun k _ ↦ continuous_const.mul (hker_cont k)
  have hden : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
      ∑ k : Fin d → Fin (n + 1),
        multiSigmoidalKernel σ (fun i ↦ (n : ℝ) * x i - (k i : ℕ)) :=
    continuous_finsetSum _ fun k _ ↦ hker_cont k
  refine hnum.continuousOn.div hden.continuousOn fun x hx ↦ ?_
  exact (multiSigmoidalKernel_denom_pos n hx).ne'

/-- Constant reproduction of `discreteNNCube σ n` on `[0, 1]^d`. -/
theorem discreteNNCube_const {σ : ℝ → ℝ} [IsRegularSigmoidal σ] {d : ℕ} (n : ℕ) (c : ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
    discreteNNCube σ n (fun _ ↦ c) x = c := by
  rw [discreteNNCube_apply, ← Finset.mul_sum]
  exact mul_div_cancel_right₀ c (multiSigmoidalKernel_denom_pos n hx).ne'

/-- Monotonicity of `discreteNNCube σ n` on `[0, 1]^d` for regular sigmoidal `σ`. -/
theorem discreteNNCube_mono {σ : ℝ → ℝ} [IsRegularSigmoidal σ] {d : ℕ} (n : ℕ)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hfg : ∀ t : EuclideanSpace ℝ (Fin d), (∀ i, t i ∈ Set.Icc (0 : ℝ) 1) → f t ≤ g t)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
    discreteNNCube σ n f x ≤ discreteNNCube σ n g x := by
  have hden_pos := multiSigmoidalKernel_denom_pos (σ := σ) n hx
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun k _ ↦ ?_) hden_pos.le
  refine mul_le_mul_of_nonneg_right (hfg _ fun i ↦ ?_) (multiSigmoidalKernel_nonneg _)
  by_cases hn : n = 0
  · subst hn
    simp [Set.mem_Icc]
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hle : ((k i : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ (k i).isLt
    exact ⟨div_nonneg (Nat.cast_nonneg _) hn_pos.le, (div_le_one hn_pos).mpr hle⟩

/-- Uniform `L^∞` bound `|F_n f x| ≤ M` on `[0, 1]^d` when `|f| ≤ M` on `[0, 1]^d`. -/
theorem abs_discreteNNCube_le {σ : ℝ → ℝ} [IsRegularSigmoidal σ] {d : ℕ} (n : ℕ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {M : ℝ}
    (hM : ∀ t : EuclideanSpace ℝ (Fin d), (∀ i, t i ∈ Set.Icc (0 : ℝ) 1) → |f t| ≤ M)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
    |discreteNNCube σ n f x| ≤ M := by
  rw [abs_le]
  have hlow : -M = discreteNNCube σ n (fun _ ↦ -M) x := (discreteNNCube_const n (-M) hx).symm
  have hhigh : M = discreteNNCube σ n (fun _ ↦ M) x := (discreteNNCube_const n M hx).symm
  exact ⟨hlow ▸ discreteNNCube_mono n (fun t ht ↦ (abs_le.mp (hM t ht)).1) hx,
    hhigh ▸ discreteNNCube_mono n (fun t ht ↦ (abs_le.mp (hM t ht)).2) hx⟩

private lemma abs_discreteNNCube_sub_le {σ : ℝ → ℝ} [IsRegularSigmoidal σ] {d n : ℕ} (hn : 0 < n)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {M ε δ : ℝ}
    (hM : ∀ t : EuclideanSpace ℝ (Fin d), (∀ i, t i ∈ Set.Icc (0 : ℝ) 1) → |f t| ≤ M)
    (hδ : 0 < δ) {x : EuclideanSpace ℝ (Fin d)} (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    (hloc : ∀ t : EuclideanSpace ℝ (Fin d), (∀ i, t i ∈ Set.Icc (0 : ℝ) 1) →
      (∀ i, |x i - t i| < δ) → |f t - f x| ≤ ε) :
    |discreteNNCube σ n f x - f x| ≤
      ε + (2 * M * (d : ℝ) / (sigmoidalKernel σ 1) ^ d) *
        ((1 - σ ((n : ℝ) * δ - 1)) + σ (-((n : ℝ) * δ) + 1)) := by
  have hφd : 0 < (sigmoidalKernel σ 1) ^ d := pow_pos (sigmoidalKernel_one_pos (σ := σ)) d
  have hden_ge : (sigmoidalKernel σ 1) ^ d ≤
      ∑ k : Fin d → Fin (n + 1), multiSigmoidalKernel σ (fun i ↦ (n : ℝ) * x i - (k i : ℕ)) :=
    sum_univ_multiSigmoidalKernel_ge n fun i _ ↦ hx i
  have hden_pos : 0 < ∑ k : Fin d → Fin (n + 1),
      multiSigmoidalKernel σ (fun i ↦ (n : ℝ) * x i - (k i : ℕ)) :=
    hφd.trans_le hden_ge
  have hM0 : 0 ≤ M := (abs_nonneg (f 0)).trans (hM 0 fun _ ↦ ⟨le_rfl, zero_le_one⟩)
  have hdiff :
      discreteNNCube σ n f x - f x =
        (∑ k : Fin d → Fin (n + 1),
            (f (WithLp.toLp 2 fun i ↦ ((k i : ℕ) : ℝ) / n) - f x) *
              multiSigmoidalKernel σ (fun i ↦ (n : ℝ) * x i - (k i : ℕ))) /
          (∑ k : Fin d → Fin (n + 1),
            multiSigmoidalKernel σ (fun i ↦ (n : ℝ) * x i - (k i : ℕ))) := by
    rw [discreteNNCube_apply]
    simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    field_simp [hden_pos.ne']
  rw [hdiff, abs_div, abs_of_pos hden_pos]
  have hnum_le :
      |∑ k : Fin d → Fin (n + 1),
          (f (WithLp.toLp 2 fun i ↦ ((k i : ℕ) : ℝ) / n) - f x) *
            multiSigmoidalKernel σ (fun i ↦ (n : ℝ) * x i - (k i : ℕ))| ≤
        ∑ k : Fin d → Fin (n + 1),
          |f (WithLp.toLp 2 fun i ↦ ((k i : ℕ) : ℝ) / n) - f x| *
            multiSigmoidalKernel σ (fun i ↦ (n : ℝ) * x i - (k i : ℕ)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [abs_mul, abs_of_nonneg (multiSigmoidalKernel_nonneg _)]
  let near : Finset (Fin d → Fin (n + 1)) :=
    Finset.univ.filter fun k ↦ ∀ i, |x i - ((k i : ℕ) : ℝ) / n| < δ
  let far : Finset (Fin d → Fin (n + 1)) :=
    Finset.univ.filter fun k ↦ ∃ i, δ ≤ |x i - ((k i : ℕ) : ℝ) / n|
  have hfar_eq : far = Finset.univ.filter (fun k : Fin d → Fin (n + 1) ↦
      ¬ ∀ i, |x i - ((k i : ℕ) : ℝ) / n| < δ) := by
    ext k
    simp [far]
  have hpart :
      ∑ k : Fin d → Fin (n + 1),
          |f (WithLp.toLp 2 fun i ↦ ((k i : ℕ) : ℝ) / n) - f x| *
            multiSigmoidalKernel σ (fun i ↦ (n : ℝ) * x i - (k i : ℕ)) =
        (∑ k ∈ near,
            |f (WithLp.toLp 2 fun i ↦ ((k i : ℕ) : ℝ) / n) - f x| *
              multiSigmoidalKernel σ (fun i ↦ (n : ℝ) * x i - (k i : ℕ))) +
          (∑ k ∈ far,
            |f (WithLp.toLp 2 fun i ↦ ((k i : ℕ) : ℝ) / n) - f x| *
              multiSigmoidalKernel σ (fun i ↦ (n : ℝ) * x i - (k i : ℕ))) := by
    rw [hfar_eq]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun k : Fin d → Fin (n + 1) ↦ ∀ i, |x i - ((k i : ℕ) : ℝ) / n| < δ)
      (fun k ↦ |f (WithLp.toLp 2 fun i ↦ ((k i : ℕ) : ℝ) / n) - f x| *
        multiSigmoidalKernel σ (fun i ↦ (n : ℝ) * x i - (k i : ℕ)))).symm
  have hgrid (k : Fin d → Fin (n + 1)) (i : Fin d) :
      ((k i : ℕ) : ℝ) / n ∈ Set.Icc (0 : ℝ) 1 := by
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hle : ((k i : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ (k i).isLt
    exact ⟨div_nonneg (Nat.cast_nonneg _) hnpos.le, (div_le_one hnpos).mpr hle⟩
  have hnear :
      ∑ k ∈ near,
          |f (WithLp.toLp 2 fun i ↦ ((k i : ℕ) : ℝ) / n) - f x| *
            multiSigmoidalKernel σ (fun i ↦ (n : ℝ) * x i - (k i : ℕ)) ≤
        ε * ∑ k : Fin d → Fin (n + 1),
          multiSigmoidalKernel σ (fun i ↦ (n : ℝ) * x i - (k i : ℕ)) := by
    calc
      ∑ k ∈ near,
          |f (WithLp.toLp 2 fun i ↦ ((k i : ℕ) : ℝ) / n) - f x| *
            multiSigmoidalKernel σ (fun i ↦ (n : ℝ) * x i - (k i : ℕ))
          ≤ ∑ k ∈ near, ε * multiSigmoidalKernel σ (fun i ↦ (n : ℝ) * x i - (k i : ℕ)) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            rw [Finset.mem_filter] at hk
            exact mul_le_mul_of_nonneg_right (hloc _ (hgrid k) hk.2)
              (multiSigmoidalKernel_nonneg _)
      _ = ε * ∑ k ∈ near, multiSigmoidalKernel σ (fun i ↦ (n : ℝ) * x i - (k i : ℕ)) := by
            rw [← Finset.mul_sum]
      _ ≤ ε * ∑ k : Fin d → Fin (n + 1),
            multiSigmoidalKernel σ (fun i ↦ (n : ℝ) * x i - (k i : ℕ)) := by
            have hε0 : 0 ≤ ε :=
              (abs_nonneg _).trans (hloc x hx fun i ↦ by simpa using hδ)
            exact mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun _ _ _ ↦ multiSigmoidalKernel_nonneg _) hε0
  have hfar :
      ∑ k ∈ far,
          |f (WithLp.toLp 2 fun i ↦ ((k i : ℕ) : ℝ) / n) - f x| *
            multiSigmoidalKernel σ (fun i ↦ (n : ℝ) * x i - (k i : ℕ)) ≤
        2 * M * ((d : ℝ) * ((1 - σ ((n : ℝ) * δ - 1)) + σ (-((n : ℝ) * δ) + 1))) := by
    calc
      ∑ k ∈ far,
          |f (WithLp.toLp 2 fun i ↦ ((k i : ℕ) : ℝ) / n) - f x| *
            multiSigmoidalKernel σ (fun i ↦ (n : ℝ) * x i - (k i : ℕ))
          ≤ ∑ k ∈ far,
              (2 * M) * multiSigmoidalKernel σ (fun i ↦ (n : ℝ) * x i - (k i : ℕ)) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            have h1 := hM (WithLp.toLp 2 fun i ↦ ((k i : ℕ) : ℝ) / n) (hgrid k)
            have h2 := hM x hx
            have htri := abs_sub (f (WithLp.toLp 2 fun i ↦ ((k i : ℕ) : ℝ) / n)) (f x)
            exact mul_le_mul_of_nonneg_right (by linarith) (multiSigmoidalKernel_nonneg _)
      _ = (2 * M) * ∑ k ∈ far, multiSigmoidalKernel σ (fun i ↦ (n : ℝ) * x i - (k i : ℕ)) := by
            rw [← Finset.mul_sum]
      _ ≤ (2 * M) * ((d : ℝ) * ((1 - σ ((n : ℝ) * δ - 1)) + σ (-((n : ℝ) * δ) + 1))) := by
            exact mul_le_mul_of_nonneg_left
              (multiSigmoidalKernel_tail_sum_le hn hδ hx) (by positivity)
  have htail0 : 0 ≤ (1 - σ ((n : ℝ) * δ - 1)) + σ (-((n : ℝ) * δ) + 1) := by
    have h1 := IsRegularSigmoidal.le_one (σ := σ) ((n : ℝ) * δ - 1)
    have h2 := IsRegularSigmoidal.nonneg (σ := σ) (-((n : ℝ) * δ) + 1)
    linarith
  have hdiv1 :
      (ε * ∑ k : Fin d → Fin (n + 1),
          multiSigmoidalKernel σ (fun i ↦ (n : ℝ) * x i - (k i : ℕ))) /
        (∑ k : Fin d → Fin (n + 1),
          multiSigmoidalKernel σ (fun i ↦ (n : ℝ) * x i - (k i : ℕ))) = ε :=
    mul_div_cancel_right₀ ε hden_pos.ne'
  have hdiv2 :
      (2 * M * ((d : ℝ) * ((1 - σ ((n : ℝ) * δ - 1)) + σ (-((n : ℝ) * δ) + 1)))) /
          (∑ k : Fin d → Fin (n + 1),
            multiSigmoidalKernel σ (fun i ↦ (n : ℝ) * x i - (k i : ℕ))) ≤
        (2 * M * (d : ℝ) / (sigmoidalKernel σ 1) ^ d) *
          ((1 - σ ((n : ℝ) * δ - 1)) + σ (-((n : ℝ) * δ) + 1)) := by
    rw [show 2 * M * ((d : ℝ) * ((1 - σ ((n : ℝ) * δ - 1)) + σ (-((n : ℝ) * δ) + 1))) =
        (2 * M * (d : ℝ)) * ((1 - σ ((n : ℝ) * δ - 1)) + σ (-((n : ℝ) * δ) + 1)) by ring]
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by positivity) hφd hden_ge) htail0
  calc
    |∑ k : Fin d → Fin (n + 1),
        (f (WithLp.toLp 2 fun i ↦ ((k i : ℕ) : ℝ) / n) - f x) *
          multiSigmoidalKernel σ (fun i ↦ (n : ℝ) * x i - (k i : ℕ))| /
        (∑ k : Fin d → Fin (n + 1),
          multiSigmoidalKernel σ (fun i ↦ (n : ℝ) * x i - (k i : ℕ)))
        ≤ (ε * (∑ k : Fin d → Fin (n + 1),
            multiSigmoidalKernel σ (fun i ↦ (n : ℝ) * x i - (k i : ℕ))) +
            2 * M * ((d : ℝ) * ((1 - σ ((n : ℝ) * δ - 1)) + σ (-((n : ℝ) * δ) + 1)))) /
            (∑ k : Fin d → Fin (n + 1),
              multiSigmoidalKernel σ (fun i ↦ (n : ℝ) * x i - (k i : ℕ))) := by
          refine div_le_div_of_nonneg_right (hnum_le.trans ?_) hden_pos.le
          rw [hpart]
          exact add_le_add hnear hfar
    _ = (ε * ∑ k : Fin d → Fin (n + 1),
            multiSigmoidalKernel σ (fun i ↦ (n : ℝ) * x i - (k i : ℕ))) /
          (∑ k : Fin d → Fin (n + 1),
            multiSigmoidalKernel σ (fun i ↦ (n : ℝ) * x i - (k i : ℕ))) +
          (2 * M * ((d : ℝ) * ((1 - σ ((n : ℝ) * δ - 1)) + σ (-((n : ℝ) * δ) + 1)))) /
            (∑ k : Fin d → Fin (n + 1),
              multiSigmoidalKernel σ (fun i ↦ (n : ℝ) * x i - (k i : ℕ))) := add_div _ _ _
    _ ≤ ε + (2 * M * (d : ℝ) / (sigmoidalKernel σ 1) ^ d) *
          ((1 - σ ((n : ℝ) * δ - 1)) + σ (-((n : ℝ) * δ) + 1)) :=
      add_le_add hdiv1.le hdiv2

private lemma euclid_dist_lt_of_coord_lt {d : ℕ} {t x : EuclideanSpace ℝ (Fin d)} {η δ : ℝ}
    (hxt : ∀ i : Fin d, |x i - t i| < η) (hδ : (d : ℝ) * η < δ) :
    dist t x < δ := by
  rw [dist_eq_norm]
  have hle : ‖t - x‖ ≤ ∑ i : Fin d, ‖t i - x i‖ := by
    by_cases hd : d = 0
    · subst hd
      simp [PiLp.norm_eq_of_L2]
    · have hsq : ‖t - x‖ ^ 2 ≤ (∑ i : Fin d, |t i - x i|) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        refine Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ abs_nonneg _
      have hsqrt : ‖t - x‖ ≤ ∑ i : Fin d, |t i - x i| := by
        nlinarith [norm_nonneg (t - x),
          Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ abs_nonneg (t i - x i)]
      simpa [Real.norm_eq_abs] using hsqrt
  calc
    ‖t - x‖ ≤ ∑ i : Fin d, ‖t i - x i‖ := hle
    _ ≤ ∑ _i : Fin d, η := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [Real.norm_eq_abs, abs_sub_comm]
          exact (hxt i).le
    _ = (d : ℝ) * η := by simp
    _ < δ := hδ

/-- **Costarelli–Spigler multivariate pointwise convergence**:
for a bounded function `f : EuclideanSpace ℝ (Fin d) → ℝ` on `[0, 1]^d` and a point
`x ∈ [0, 1]^d` where `f` is continuous within `[0, 1]^d`, `F_n f x → f x` as `n → ∞`. -/
theorem tendsto_discreteNNCube_at_continuousWithinAt {σ : ℝ → ℝ} [IsRegularSigmoidal σ] {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {M : ℝ}
    (hM : ∀ t : EuclideanSpace ℝ (Fin d), (∀ i, t i ∈ Set.Icc (0 : ℝ) 1) → |f t| ≤ M)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    (hcont : ContinuousWithinAt f {t : EuclideanSpace ℝ (Fin d) | ∀ i, t i ∈ Set.Icc 0 1} x) :
    Tendsto (fun n ↦ discreteNNCube σ n f x) atTop (𝓝 (f x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases Metric.continuousWithinAt_iff.mp hcont (ε / 2) (half_pos hε) with ⟨δ, hδ, hloc⟩
  let η : ℝ := δ / ((d : ℝ) + 1)
  have hη : 0 < η := div_pos hδ (by positivity)
  have ht :=
    (tendsto_tail_bound (σ := σ) hη).const_mul (2 * M * (d : ℝ) / (sigmoidalKernel σ 1) ^ d)
  rw [mul_zero] at ht
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp ht) (ε / 2) (half_pos hε)
  refine ⟨max N₁ 1, fun n hn ↦ ?_⟩
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.one_pos ((le_max_right N₁ 1).trans hn)
  have hbound := abs_discreteNNCube_sub_le (σ := σ) hn_pos hM hη hx
    fun t ht_mem hxt ↦ by
      have hdist : dist t x < δ := euclid_dist_lt_of_coord_lt hxt (by
        dsimp [η]; nlinarith [div_mul_cancel₀ δ (by positivity : ((d : ℝ) + 1) ≠ 0)])
      exact (hloc ht_mem hdist).le
  have htail_lt :
      (2 * M * (d : ℝ) / (sigmoidalKernel σ 1) ^ d) *
          ((1 - σ ((n : ℝ) * η - 1)) + σ (-((n : ℝ) * η) + 1)) < ε / 2 := by
    have h := hN₁ n ((le_max_left N₁ 1).trans hn)
    rw [Real.dist_eq, sub_zero] at h
    exact (le_abs_self _).trans_lt h
  rw [Real.dist_eq]
  linarith

/-- **Costarelli–Spigler multivariate uniform convergence**:
for `f` continuous on `[0, 1]^d`, `F_n f → f` uniformly on `[0, 1]^d` as `n → ∞`. -/
theorem tendsto_uniform_discreteNNCube {σ : ℝ → ℝ} [IsRegularSigmoidal σ] {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContinuousOn f {t : EuclideanSpace ℝ (Fin d) | ∀ i, t i ∈ Set.Icc 0 1}) :
    TendstoUniformlyOn (fun n ↦ discreteNNCube σ n f) f atTop
      {t : EuclideanSpace ℝ (Fin d) | ∀ i, t i ∈ Set.Icc 0 1} := by
  let Q : Set (EuclideanSpace ℝ (Fin d)) := {t | ∀ i, t i ∈ Set.Icc 0 1}
  have hQ_eq : Q =
      (EuclideanSpace.equiv (Fin d) ℝ) ⁻¹' (Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) := by
    ext t
    simp only [Q, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
    rfl
  have hQ_comp : IsCompact Q := by
    rw [hQ_eq]
    exact (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.isCompact_preimage.mpr
      (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hunif : UniformContinuousOn f Q := hQ_comp.uniformContinuousOn_of_continuous hf
  obtain ⟨M, hM⟩ := hQ_comp.exists_bound_of_continuousOn hf
  have hM' : ∀ t ∈ Q, |f t| ≤ M := fun t ht ↦ by
    simpa [Real.norm_eq_abs] using hM t ht
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, hloc⟩ := Metric.uniformContinuousOn_iff.mp hunif (ε / 2) (half_pos hε)
  let η : ℝ := δ / ((d : ℝ) + 1)
  have hη : 0 < η := div_pos hδ (by positivity)
  have ht :=
    (tendsto_tail_bound (σ := σ) hη).const_mul (2 * M * (d : ℝ) / (sigmoidalKernel σ 1) ^ d)
  rw [mul_zero] at ht
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp ht) (ε / 2) (half_pos hε)
  refine Filter.eventually_atTop.mpr ⟨max N₁ 1, fun n hn x hx ↦ ?_⟩
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.one_pos ((le_max_right N₁ 1).trans hn)
  have hbound := abs_discreteNNCube_sub_le (σ := σ) hn_pos hM' hη hx
    fun t ht_mem hxt ↦ by
      have hdist : dist t x < δ := euclid_dist_lt_of_coord_lt hxt (by
        dsimp [η]; nlinarith [div_mul_cancel₀ δ (by positivity : ((d : ℝ) + 1) ≠ 0)])
      simpa [Real.dist_eq, abs_sub_comm] using (hloc t ht_mem x hx hdist).le
  have htail_lt :
      (2 * M * (d : ℝ) / (sigmoidalKernel σ 1) ^ d) *
          ((1 - σ ((n : ℝ) * η - 1)) + σ (-((n : ℝ) * η) + 1)) < ε / 2 := by
    have h := hN₁ n ((le_max_left N₁ 1).trans hn)
    rw [Real.dist_eq, sub_zero] at h
    exact (le_abs_self _).trans_lt h
  rw [dist_comm, Real.dist_eq]
  linarith

end MultivariateOperator

end PaperLib.NumericalAnalysis
