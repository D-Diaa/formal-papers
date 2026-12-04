/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.GraphSobolev.Sobolev
public import PaperLib.Combinatorics.WeightedGraph.Metric
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Analysis.Normed.Operator.Compact.Basic

/-!
# Compact Sobolev Embeddings on Locally Finite Graphs

Continuous embeddings `WeightedGraphH1 →L[ℝ] GraphLp`, Rellich–Kondrachov weak-to-strong compact
embeddings into `PaperLib.MeasureTheory.GraphLp V μ hμ q` for all `1 ≤ q ≤ ∞`, unconditional
`L²` continuous embeddings, uniform finite-domain Sobolev inequalities on `WeightedGraphH1Zero`,
and compactness/non-compactness witnesses on `SimpleGraph.natRayGraph`.

## Main definitions

- `PaperLib.SimpleGraph.weightedGraphH1ToGraphLp`: continuous embedding
  $\mathcal{H}_W(V) \hookrightarrow L^q_\mu(V)$ for $1 \le q \le \infty$.
- `PaperLib.SimpleGraph.weightedGraphH1ToGraphLpTwo`: unconditional continuous embedding
  $\mathcal{H}_W(V) \hookrightarrow L^2_\mu(V)$ when $W \ge c_W > 0$.

## Main results

- `PaperLib.SimpleGraph.finite_of_summable_of_pos_le`,
  `PaperLib.SimpleGraph.weightedGraphH1_abs_apply_le_of_lower`,
  `PaperLib.SimpleGraph.weightedGraphH1_summable_mul_abs`,
  `PaperLib.SimpleGraph.weightedGraphH1_tsum_mul_abs_le`,
  `PaperLib.SimpleGraph.weightedGraphH1_summable_mul_abs_rpow`,
  `PaperLib.SimpleGraph.weightedGraphH1_tsum_mul_abs_rpow_le`: quantitative $L^\infty$, $L^1$,
  and $L^q$ embedding bounds.
- `PaperLib.SimpleGraph.weightedGraphH1_tendsto_graphLp_of_tendsto_apply`,
  `PaperLib.SimpleGraph.weightedGraphH1_weak_seq_compact`,
  `PaperLib.SimpleGraph.isCompactOperator_weightedGraphH1ToGraphLp`: weak sequential compactness
  and Rellich–Kondrachov compact embeddings into `GraphLp V μ hμ q` ($1 \le q \le \infty$).
- `PaperLib.SimpleGraph.weightedGraphH1Zero_abs_apply_le_of_lower`,
  `PaperLib.SimpleGraph.weightedGraphH1Zero_sum_rpow_le`,
  `PaperLib.SimpleGraph.weightedGraphH1Zero_norm_rpow_le`,
  `PaperLib.SimpleGraph.isCompact_closedBall_weightedGraphH1Zero`: uniform domain-independent
  Sobolev inequalities and finite-domain compactness on $\mathcal{H}_{W,0}(\Omega)$.
- `PaperLib.SimpleGraph.isCompactOperator_natRayGraph_sq_add_one`,
  `PaperLib.SimpleGraph.not_isCompactOperator_natRayGraph_const`: compactness for
  $W(n) = (n + 1)^2$ and non-compactness for $W \equiv 1$ on `SimpleGraph.natRayGraph`.

## References

- A. Grigor'yan, *Introduction to Analysis on Graphs*, University Lecture Series 71, AMS, 2018,
  doi:10.1090/ulect/071.
- M. I. Ostrovskii, *Sobolev spaces on graphs*, Quaestiones Mathematicae 28 (2005), 501–523,
  doi:10.2989/16073600509486144.
- F. R. K. Chung, S.-T. Yau, *Eigenvalues of graphs and Sobolev inequalities*, Combinatorics,
  Probability and Computing 4 (1995), 11–25, doi:10.1017/s0963548300001449.
-/

public section

open scoped ENNReal InnerProductSpace Topology

open MeasureTheory PaperLib.MeasureTheory SimpleGraph

namespace PaperLib.SimpleGraph

section ContinuousEmbedding

variable {V : Type*} {G : SimpleGraph V} {μ : V → ℝ} {hμ : ∀ x : V, 0 < μ x}
  {ω : V → V → ℝ} {W : V → ℝ} {hW : ∀ x : V, 0 < W x}

/-- If `μ ≥ μ_min > 0` everywhere and `μ` is summable on `S ⊆ V`, then `S` is finite. -/
theorem finite_of_summable_of_pos_le {S : Set V} {μ_min : ℝ} (hμ_min : 0 < μ_min)
    (hμ_ge : ∀ x : V, μ_min ≤ μ x) (hS : Summable (fun x : S ↦ μ x)) : S.Finite := by
  by_contra hinf
  have : Infinite S := Set.infinite_coe_iff.mpr hinf
  have ht := hS.tendsto_cofinite_zero
  rw [Filter.tendsto_iff_forall_eventually_mem] at ht
  have hev := ht (Metric.ball (0 : ℝ) μ_min) (Metric.ball_mem_nhds 0 hμ_min)
  rw [Filter.eventually_cofinite] at hev
  have hsub : Set.univ ⊆ {x : S | μ x.1 ∉ Metric.ball (0 : ℝ) μ_min} := fun x _ hx ↦ by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (hμ_min.trans_le (hμ_ge x.1))] at hx
    exact (hμ_ge x.1).not_gt hx
  exact Set.infinite_univ (hev.subset hsub)

/-- Uniform pointwise bound `|u x| ≤ (√(μ_min * c_W))⁻¹ * ‖u‖` on `WeightedGraphH1`. -/
theorem weightedGraphH1_abs_apply_le_of_lower {μ_min : ℝ} (hμ_min : 0 < μ_min)
    (hμ_ge : ∀ x : V, μ_min ≤ μ x) {c_W : ℝ} (hcW : 0 < c_W) (hW_ge : ∀ x : V, c_W ≤ W x)
    (u : WeightedGraphH1 G μ hμ ω W hW) (x : V) :
    |u x| ≤ (Real.sqrt (μ_min * c_W))⁻¹ * ‖u‖ := by
  have hsq_pos : 0 < Real.sqrt (μ_min * c_W) := Real.sqrt_pos.mpr (mul_pos hμ_min hcW)
  have hle_prod : μ_min * c_W ≤ μ x * W x :=
    mul_le_mul (hμ_ge x) (hW_ge x) hcW.le (hμ x).le
  have hle_sqrt : Real.sqrt (μ_min * c_W) * |u x| ≤ Real.sqrt (μ x * W x) * |u x| :=
    mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hle_prod) (abs_nonneg _)
  have hbd : Real.sqrt (μ_min * c_W) * |u x| ≤ ‖u‖ :=
    hle_sqrt.trans (weightedGraphH1_abs_apply_le u x)
  calc |u x| = (Real.sqrt (μ_min * c_W))⁻¹ * (Real.sqrt (μ_min * c_W) * |u x|) := by
        rw [← mul_assoc, inv_mul_cancel₀ hsq_pos.ne', one_mul]
    _ ≤ (Real.sqrt (μ_min * c_W))⁻¹ * ‖u‖ :=
        mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr hsq_pos.le)

private lemma weightedGraphH1_sum_compl_le {μ_min : ℝ} (hμ_min : 0 < μ_min)
    (hμ_ge : ∀ x : V, μ_min ≤ μ x) {c_W : ℝ} (hcW : 0 < c_W) (hW_ge : ∀ x : V, c_W ≤ W x)
    {K : Set V} (hK : Summable (fun x : (Kᶜ : Set V) ↦ μ x.1 / W x.1))
    (u : WeightedGraphH1 G μ hμ ω W hW) (T : Finset (Kᶜ : Set V)) :
    ∑ x ∈ T, μ x.1 * |u x.1| ≤ Real.sqrt (∑' x : (Kᶜ : Set V), μ x.1 / W x.1) * ‖u‖ := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq T
    (fun x : (Kᶜ : Set V) ↦ Real.sqrt (μ x.1 / W x.1))
    (fun x : (Kᶜ : Set V) ↦ Real.sqrt (μ x.1 * W x.1) * |u x.1|)
  have hlhs : ∑ x ∈ T, Real.sqrt (μ x.1 / W x.1) * (Real.sqrt (μ x.1 * W x.1) * |u x.1|) =
      ∑ x ∈ T, μ x.1 * |u x.1| := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hμpos : 0 < μ x.1 := hμ_min.trans_le (hμ_ge x.1)
    have hWpos : 0 < W x.1 := hcW.trans_le (hW_ge x.1)
    calc Real.sqrt (μ x.1 / W x.1) * (Real.sqrt (μ x.1 * W x.1) * |u x.1|)
        = (Real.sqrt (μ x.1 / W x.1) * Real.sqrt (μ x.1 * W x.1)) * |u x.1| := by ring
      _ = Real.sqrt ((μ x.1 / W x.1) * (μ x.1 * W x.1)) * |u x.1| := by
          rw [← Real.sqrt_mul (div_nonneg hμpos.le hWpos.le)]
      _ = Real.sqrt ((μ x.1) ^ 2) * |u x.1| := by
          congr 2; field_simp [hWpos.ne']
      _ = μ x.1 * |u x.1| := by rw [Real.sqrt_sq hμpos.le]
  rw [hlhs] at hcs
  have hrhs₁ : ∑ x ∈ T, (Real.sqrt (μ x.1 / W x.1)) ^ 2 ≤
      ∑' x : (Kᶜ : Set V), μ x.1 / W x.1 := by
    have heq : ∑ x ∈ T, (Real.sqrt (μ x.1 / W x.1)) ^ 2 = ∑ x ∈ T, μ x.1 / W x.1 :=
      Finset.sum_congr rfl fun x _ ↦ Real.sq_sqrt (div_nonneg (hμ x.1).le (hW x.1).le)
    rw [heq]
    exact hK.sum_le_tsum T (fun x _ ↦ div_nonneg (hμ x.1).le (hW x.1).le)
  have hrhs₂ : ∑ x ∈ T, (Real.sqrt (μ x.1 * W x.1) * |u x.1|) ^ 2 ≤ ‖u‖ ^ 2 := by
    have heq : ∑ x ∈ T, (Real.sqrt (μ x.1 * W x.1) * |u x.1|) ^ 2 =
        ∑ x ∈ T, μ x.1 * W x.1 * (u x.1) ^ 2 := Finset.sum_congr rfl fun x _ ↦ by
      rw [mul_pow, Real.sq_sqrt (mul_pos (hμ x.1) (hW x.1)).le, sq_abs]
    rw [heq]
    let T' : Finset V := T.map ⟨Subtype.val, Subtype.val_injective⟩
    have hmap : ∑ x ∈ T, μ x.1 * W x.1 * (u x.1) ^ 2 =
        ∑ y ∈ T', μ y * W y * (u y) ^ 2 := by
      simp [T']
    rw [hmap]
    exact ((weightedGraphH1_summable_potential_mul_sq u).sum_le_tsum T'
      (fun y _ ↦ mul_nonneg (mul_pos (hμ y) (hW y)).le (sq_nonneg _))).trans
      (weightedGraphH1_tsum_potential_mul_sq_le u)
  have hsq_le : (∑ x ∈ T, μ x.1 * |u x.1|) ^ 2 ≤
      (Real.sqrt (∑' x : (Kᶜ : Set V), μ x.1 / W x.1) * ‖u‖) ^ 2 := by
    calc (∑ x ∈ T, μ x.1 * |u x.1|) ^ 2
        ≤ (∑ x ∈ T, (Real.sqrt (μ x.1 / W x.1)) ^ 2) *
            ∑ x ∈ T, (Real.sqrt (μ x.1 * W x.1) * |u x.1|) ^ 2 := hcs
      _ ≤ (∑' x : (Kᶜ : Set V), μ x.1 / W x.1) * ‖u‖ ^ 2 :=
          mul_le_mul hrhs₁ hrhs₂ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            (tsum_nonneg fun x ↦ div_nonneg (hμ x.1).le (hW x.1).le)
      _ = (Real.sqrt (∑' x : (Kᶜ : Set V), μ x.1 / W x.1) * ‖u‖) ^ 2 := by
          rw [mul_pow]
          congr 1
          exact (Real.sq_sqrt
            (tsum_nonneg fun x : (Kᶜ : Set V) ↦ div_nonneg (hμ x.1).le (hW x.1).le)).symm
  exact Real.le_sqrt_of_sq_le hsq_le |>.trans (by
    rw [Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))])

/-- Every `u : WeightedGraphH1` is `L¹_μ`-summable when `μ ≥ μ_min > 0`, `W ≥ c_W > 0`, `μ` is
summable on `S`, and `μ / W` is summable on `Sᶜ`. -/
theorem weightedGraphH1_summable_mul_abs {μ_min : ℝ} (hμ_min : 0 < μ_min)
    (hμ_ge : ∀ x : V, μ_min ≤ μ x) {c_W : ℝ} (hcW : 0 < c_W) (hW_ge : ∀ x : V, c_W ≤ W x)
    {S : Set V} (hS₁ : Summable (fun x : S ↦ μ x.1))
    (hS₂ : Summable (fun x : (Sᶜ : Set V) ↦ μ x.1 / W x.1))
    (u : WeightedGraphH1 G μ hμ ω W hW) :
    Summable (fun x : V ↦ μ x * |u x|) := by
  have hfin : S.Finite := finite_of_summable_of_pos_le hμ_min hμ_ge hS₁
  have : Finite S := hfin
  refine (summable_subtype_and_compl (s := S)).mp ⟨Summable.of_finite, ?_⟩
  exact summable_of_sum_le (fun x ↦ mul_nonneg (hμ x.1).le (abs_nonneg _))
    (weightedGraphH1_sum_compl_le hμ_min hμ_ge hcW hW_ge hS₂ u)

/-- Explicit `L¹_μ` embedding bound for `WeightedGraphH1`:
`∑' x, μ x * |u x| ≤ ((∑' x : S, μ x) / √(μ_min * c_W) + √(∑' x : Sᶜ, μ x / W x)) * ‖u‖`. -/
theorem weightedGraphH1_tsum_mul_abs_le {μ_min : ℝ} (hμ_min : 0 < μ_min)
    (hμ_ge : ∀ x : V, μ_min ≤ μ x) {c_W : ℝ} (hcW : 0 < c_W) (hW_ge : ∀ x : V, c_W ≤ W x)
    {S : Set V} (hS₁ : Summable (fun x : S ↦ μ x.1))
    (hS₂ : Summable (fun x : (Sᶜ : Set V) ↦ μ x.1 / W x.1))
    (u : WeightedGraphH1 G μ hμ ω W hW) :
    ∑' x : V, μ x * |u x| ≤
      ((∑' x : S, μ x.1) / Real.sqrt (μ_min * c_W) +
        Real.sqrt (∑' x : (Sᶜ : Set V), μ x.1 / W x.1)) * ‖u‖ := by
  have hfin : S.Finite := finite_of_summable_of_pos_le hμ_min hμ_ge hS₁
  have : Finite S := hfin
  have hsum := weightedGraphH1_summable_mul_abs hμ_min hμ_ge hcW hW_ge hS₁ hS₂ u
  have hsplit := ((summable_subtype_and_compl (s := S)).mpr hsum)
  rw [← hsplit.1.tsum_add_tsum_compl hsplit.2]
  have hS_le : ∑' x : S, μ x.1 * |u x.1| ≤
      ((∑' x : S, μ x.1) / Real.sqrt (μ_min * c_W)) * ‖u‖ := by
    have hpt : ∀ x : S, μ x.1 * |u x.1| ≤ μ x.1 * ((Real.sqrt (μ_min * c_W))⁻¹ * ‖u‖) :=
      fun x ↦ mul_le_mul_of_nonneg_left
        (weightedGraphH1_abs_apply_le_of_lower hμ_min hμ_ge hcW hW_ge u x.1) (hμ x.1).le
    calc ∑' x : S, μ x.1 * |u x.1|
        ≤ ∑' x : S, μ x.1 * ((Real.sqrt (μ_min * c_W))⁻¹ * ‖u‖) :=
          Summable.tsum_le_tsum hpt Summable.of_finite Summable.of_finite
      _ = (∑' x : S, μ x.1) * ((Real.sqrt (μ_min * c_W))⁻¹ * ‖u‖) := tsum_mul_right
      _ = ((∑' x : S, μ x.1) / Real.sqrt (μ_min * c_W)) * ‖u‖ := by
          rw [div_eq_mul_inv, mul_assoc]
  have hSc_le : ∑' x : (Sᶜ : Set V), μ x.1 * |u x.1| ≤
      Real.sqrt (∑' x : (Sᶜ : Set V), μ x.1 / W x.1) * ‖u‖ :=
    Real.tsum_le_of_sum_le (fun x ↦ mul_nonneg (hμ x.1).le (abs_nonneg _))
      (weightedGraphH1_sum_compl_le hμ_min hμ_ge hcW hW_ge hS₂ u)
  linarith [hS_le, hSc_le]

private lemma abs_rpow_eq_rpow_sub_one_mul {a q : ℝ} (hq : 1 ≤ q) :
    |a| ^ q = |a| ^ (q - 1) * |a| := by
  rcases eq_or_ne a 0 with rfl | ha
  · have hq0 : q ≠ 0 := by linarith
    simp [Real.zero_rpow hq0]
  · have hpos : 0 < |a| := abs_pos.mpr ha
    calc |a| ^ q = |a| ^ ((q - 1) + 1) := by ring_nf
      _ = |a| ^ (q - 1) * |a| ^ (1 : ℝ) := Real.rpow_add hpos (q - 1) 1
      _ = |a| ^ (q - 1) * |a| := by rw [Real.rpow_one]

/-- Every `u : WeightedGraphH1` has summable `μ x * |u x| ^ q` for every real `q ≥ 1`. -/
theorem weightedGraphH1_summable_mul_abs_rpow {μ_min : ℝ} (hμ_min : 0 < μ_min)
    (hμ_ge : ∀ x : V, μ_min ≤ μ x) {c_W : ℝ} (hcW : 0 < c_W) (hW_ge : ∀ x : V, c_W ≤ W x)
    {S : Set V} (hS₁ : Summable (fun x : S ↦ μ x.1))
    (hS₂ : Summable (fun x : (Sᶜ : Set V) ↦ μ x.1 / W x.1))
    {q : ℝ} (hq : 1 ≤ q) (u : WeightedGraphH1 G μ hμ ω W hW) :
    Summable (fun x : V ↦ μ x * |u x| ^ q) := by
  let Cinf : ℝ := (Real.sqrt (μ_min * c_W))⁻¹
  have hsum1 := (weightedGraphH1_summable_mul_abs hμ_min hμ_ge hcW hW_ge hS₁ hS₂ u).mul_left
    ((Cinf * ‖u‖) ^ (q - 1))
  refine Summable.of_nonneg_of_le (fun x ↦ mul_nonneg (hμ x).le (by positivity)) (fun x ↦ ?_) hsum1
  rw [abs_rpow_eq_rpow_sub_one_mul hq]
  have hbd : |u x| ^ (q - 1) ≤ (Cinf * ‖u‖) ^ (q - 1) :=
    Real.rpow_le_rpow (abs_nonneg _)
      (weightedGraphH1_abs_apply_le_of_lower hμ_min hμ_ge hcW hW_ge u x) (by linarith)
  calc μ x * (|u x| ^ (q - 1) * |u x|)
      = |u x| ^ (q - 1) * (μ x * |u x|) := by ring
    _ ≤ (Cinf * ‖u‖) ^ (q - 1) * (μ x * |u x|) :=
        mul_le_mul_of_nonneg_right hbd (mul_nonneg (hμ x).le (abs_nonneg _))

/-- Explicit `L^q_μ` embedding bound (`1 ≤ q < ∞`) for `WeightedGraphH1`:
`∑' x, μ x * |u x| ^ q ≤ C_∞ ^ (q - 1) * C₁ * ‖u‖ ^ q`. -/
theorem weightedGraphH1_tsum_mul_abs_rpow_le {μ_min : ℝ} (hμ_min : 0 < μ_min)
    (hμ_ge : ∀ x : V, μ_min ≤ μ x) {c_W : ℝ} (hcW : 0 < c_W) (hW_ge : ∀ x : V, c_W ≤ W x)
    {S : Set V} (hS₁ : Summable (fun x : S ↦ μ x.1))
    (hS₂ : Summable (fun x : (Sᶜ : Set V) ↦ μ x.1 / W x.1))
    {q : ℝ} (hq : 1 ≤ q) (u : WeightedGraphH1 G μ hμ ω W hW) :
    ∑' x : V, μ x * |u x| ^ q ≤
      ((Real.sqrt (μ_min * c_W))⁻¹) ^ (q - 1) *
        ((∑' x : S, μ x.1) / Real.sqrt (μ_min * c_W) +
          Real.sqrt (∑' x : (Sᶜ : Set V), μ x.1 / W x.1)) * ‖u‖ ^ q := by
  let Cinf : ℝ := (Real.sqrt (μ_min * c_W))⁻¹
  let C1 : ℝ := (∑' x : S, μ x.1) / Real.sqrt (μ_min * c_W) +
    Real.sqrt (∑' x : (Sᶜ : Set V), μ x.1 / W x.1)
  have hCinf_nn : 0 ≤ Cinf := inv_nonneg.mpr (Real.sqrt_nonneg _)
  rcases eq_or_ne u 0 with rfl | hu
  · have hq0 : q ≠ 0 := by linarith
    simp [Real.zero_rpow hq0]
  · have hupos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hsum1 := (weightedGraphH1_summable_mul_abs hμ_min hμ_ge hcW hW_ge hS₁ hS₂ u).mul_left
      ((Cinf * ‖u‖) ^ (q - 1))
    have hsumq := weightedGraphH1_summable_mul_abs_rpow hμ_min hμ_ge hcW hW_ge hS₁ hS₂ hq u
    have hle1 : ∑' x : V, μ x * |u x| ^ q ≤
        (Cinf * ‖u‖) ^ (q - 1) * ∑' x : V, μ x * |u x| := by
      rw [← tsum_mul_left]
      refine Summable.tsum_le_tsum (fun x ↦ ?_) hsumq hsum1
      rw [abs_rpow_eq_rpow_sub_one_mul hq]
      have hbd : |u x| ^ (q - 1) ≤ (Cinf * ‖u‖) ^ (q - 1) :=
        Real.rpow_le_rpow (abs_nonneg _)
          (weightedGraphH1_abs_apply_le_of_lower hμ_min hμ_ge hcW hW_ge u x) (by linarith)
      calc μ x * (|u x| ^ (q - 1) * |u x|) = |u x| ^ (q - 1) * (μ x * |u x|) := by ring
        _ ≤ (Cinf * ‖u‖) ^ (q - 1) * (μ x * |u x|) :=
            mul_le_mul_of_nonneg_right hbd (mul_nonneg (hμ x).le (abs_nonneg _))
    have hle2 := hle1.trans (mul_le_mul_of_nonneg_left
      (weightedGraphH1_tsum_mul_abs_le hμ_min hμ_ge hcW hW_ge hS₁ hS₂ u) (by positivity))
    have heq : (Cinf * ‖u‖) ^ (q - 1) * (C1 * ‖u‖) =
        Cinf ^ (q - 1) * C1 * ‖u‖ ^ q := by
      rw [Real.mul_rpow hCinf_nn hupos.le]
      have hpow : ‖u‖ ^ (q - 1) * ‖u‖ = ‖u‖ ^ q := by
        calc ‖u‖ ^ (q - 1) * ‖u‖ = ‖u‖ ^ (q - 1) * ‖u‖ ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = ‖u‖ ^ ((q - 1) + 1) := (Real.rpow_add hupos (q - 1) 1).symm
          _ = ‖u‖ ^ q := by ring_nf
      calc Cinf ^ (q - 1) * ‖u‖ ^ (q - 1) * (C1 * ‖u‖)
          = Cinf ^ (q - 1) * C1 * (‖u‖ ^ (q - 1) * ‖u‖) := by ring
        _ = Cinf ^ (q - 1) * C1 * ‖u‖ ^ q := by rw [hpow]
    exact hle2.trans_eq heq

/-- Canonical continuous linear embedding `WeightedGraphH1 G μ hμ ω W hW →L[ℝ] GraphLp V μ hμ q`
for every `1 ≤ q ≤ ∞`, under `μ ≥ μ_min > 0`, `W ≥ c_W > 0`, `μ ∈ L¹(S)`, and `μ / W ∈ L¹(Sᶜ)`. -/
noncomputable def weightedGraphH1ToGraphLp (G : SimpleGraph V) (μ : V → ℝ)
    (hμ : ∀ x : V, 0 < μ x) (ω : V → V → ℝ) (W : V → ℝ) (hW : ∀ x : V, 0 < W x)
    {μ_min : ℝ} (hμ_min : 0 < μ_min) (hμ_ge : ∀ x : V, μ_min ≤ μ x)
    {c_W : ℝ} (hcW : 0 < c_W) (hW_ge : ∀ x : V, c_W ≤ W x)
    {S : Set V} (hS₁ : Summable (fun x : S ↦ μ x.1))
    (hS₂ : Summable (fun x : (Sᶜ : Set V) ↦ μ x.1 / W x.1))
    (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    WeightedGraphH1 G μ hμ ω W hW →L[ℝ] GraphLp V μ hμ q := by
  classical
  let Cinf : ℝ := (Real.sqrt (μ_min * c_W))⁻¹
  let C1 : ℝ := (∑' x : S, μ x.1) / Real.sqrt (μ_min * c_W) +
    Real.sqrt (∑' x : (Sᶜ : Set V), μ x.1 / W x.1)
  let Cq : ℝ := if q = ⊤ then Cinf else Cinf ^ (1 - 1 / q.toReal) * C1 ^ (1 / q.toReal)
  have hCinf_nn : 0 ≤ Cinf := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hC1_nn : 0 ≤ C1 := add_nonneg
    (div_nonneg (tsum_nonneg fun x ↦ (hμ x.1).le) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  let toLin : WeightedGraphH1 G μ hμ ω W hW →ₗ[ℝ] GraphLp V μ hμ q :=
    { toFun := fun u ↦ ⟨⟨fun x : V ↦ (μ x) ^ (1 / q.toReal) * u x, by
        rcases eq_or_ne q ⊤ with rfl | hq
        · change Memℓp (fun x : V ↦ (μ x) ^ (1 / (⊤ : ℝ≥0∞).toReal) * u x) ⊤
          simp only [ENNReal.toReal_top, div_zero, Real.rpow_zero, one_mul]
          refine memℓp_infty ⟨Cinf * ‖u‖, ?_⟩
          rintro _ ⟨x, rfl⟩
          exact weightedGraphH1_abs_apply_le_of_lower hμ_min hμ_ge hcW hW_ge u x
        · have hq0 : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hq
          have hq1 : 1 ≤ q.toReal := by
            have h := ENNReal.toReal_mono hq (Fact.out : 1 ≤ q)
            simpa using h
          change Memℓp (fun x : V ↦ (μ x) ^ (1 / q.toReal) * u x) q
          rw [memℓp_gen_iff hq0]
          refine (weightedGraphH1_summable_mul_abs_rpow hμ_min hμ_ge hcW hW_ge hS₁ hS₂ hq1 u).congr
            fun x ↦ ?_
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (hμ x) _),
            Real.mul_rpow (Real.rpow_nonneg (hμ x).le _) (abs_nonneg _),
            ← Real.rpow_mul (hμ x).le, one_div_mul_cancel hq0.ne', Real.rpow_one]⟩⟩
      map_add' := fun u v ↦ graphLp_ext fun x ↦ by
        change ((μ x) ^ (1 / q.toReal) * (u + v) x) / (μ x) ^ (1 / q.toReal) = _
        rw [mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos (hμ x) _).ne',
          weightedGraphH1_apply_add, graphLp_apply_add]
        congr 1
        · change _ = ((μ x) ^ (1 / q.toReal) * u x) / (μ x) ^ (1 / q.toReal)
          rw [mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos (hμ x) _).ne']
        · change _ = ((μ x) ^ (1 / q.toReal) * v x) / (μ x) ^ (1 / q.toReal)
          rw [mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos (hμ x) _).ne']
      map_smul' := fun c u ↦ graphLp_ext fun x ↦ by
        change ((μ x) ^ (1 / q.toReal) * (c • u) x) / (μ x) ^ (1 / q.toReal) = _
        rw [mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos (hμ x) _).ne',
          weightedGraphH1_apply_smul, RingHom.id_apply, graphLp_apply_smul]
        congr 1
        change _ = ((μ x) ^ (1 / q.toReal) * u x) / (μ x) ^ (1 / q.toReal)
        rw [mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos (hμ x) _).ne'] }
  refine LinearMap.mkContinuous toLin Cq fun u ↦ ?_
  change ‖toLin u‖ ≤ Cq * ‖u‖
  rcases eq_or_ne q ⊤ with rfl | hq
  · have hCq : Cq = Cinf := by simp [Cq]
    rw [hCq, graphLp_norm_eq_ciSup]
    by_cases hV : Nonempty V
    · refine ciSup_le fun x ↦ ?_
      change |(μ x) ^ (1 / (⊤ : ℝ≥0∞).toReal) * u x / (μ x) ^ (1 / (⊤ : ℝ≥0∞).toReal)| ≤ _
      rw [mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos (hμ x) _).ne']
      exact weightedGraphH1_abs_apply_le_of_lower hμ_min hμ_ge hcW hW_ge u x
    · rw [not_nonempty_iff] at hV
      rw [Real.iSup_of_isEmpty]
      exact mul_nonneg hCinf_nn (norm_nonneg _)
  · have hCq : Cq = Cinf ^ (1 - 1 / q.toReal) * C1 ^ (1 / q.toReal) := by simp [Cq, hq]
    rw [hCq]
    have hq0 : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hq
    have hq1 : 1 ≤ q.toReal := by
      have h := ENNReal.toReal_mono hq (Fact.out : 1 ≤ q)
      simpa using h
    have hpow := weightedGraphH1_tsum_mul_abs_rpow_le hμ_min hμ_ge hcW hW_ge hS₁ hS₂ hq1 u
    have hnorm : ‖toLin u‖ ^ q.toReal = ∑' x : V, μ x * |u x| ^ q.toReal := by
      rw [graphLp_norm_rpow_eq_tsum hq (toLin u)]
      refine tsum_congr fun x ↦ ?_
      change μ x * |((μ x) ^ (1 / q.toReal) * u x) / (μ x) ^ (1 / q.toReal)| ^ q.toReal = _
      rw [mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos (hμ x) _).ne']
    have hrpow : ‖toLin u‖ ^ q.toReal ≤
        (Cinf ^ (1 - 1 / q.toReal) * C1 ^ (1 / q.toReal) * ‖u‖) ^ q.toReal := by
      rw [hnorm]
      refine hpow.trans_eq ?_
      rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hCinf_nn _) (Real.rpow_nonneg hC1_nn _))
        (norm_nonneg _), Real.mul_rpow (Real.rpow_nonneg hCinf_nn _) (Real.rpow_nonneg hC1_nn _),
        ← Real.rpow_mul hCinf_nn, ← Real.rpow_mul hC1_nn,
        sub_mul, one_mul, one_div_mul_cancel hq0.ne', Real.rpow_one]
    have hCnn : 0 ≤ Cinf ^ (1 - 1 / q.toReal) * C1 ^ (1 / q.toReal) * ‖u‖ :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg hCinf_nn _) (Real.rpow_nonneg hC1_nn _))
        (norm_nonneg _)
    exact (Real.rpow_le_rpow_iff (norm_nonneg _) hCnn hq0).mp hrpow

@[simp, grind =]
lemma weightedGraphH1ToGraphLp_apply (G : SimpleGraph V) (μ : V → ℝ) (hμ : ∀ x : V, 0 < μ x)
    (ω : V → V → ℝ) (W : V → ℝ) (hW : ∀ x : V, 0 < W x)
    {μ_min : ℝ} (hμ_min : 0 < μ_min) (hμ_ge : ∀ x : V, μ_min ≤ μ x)
    {c_W : ℝ} (hcW : 0 < c_W) (hW_ge : ∀ x : V, c_W ≤ W x)
    {S : Set V} (hS₁ : Summable (fun x : S ↦ μ x.1))
    (hS₂ : Summable (fun x : (Sᶜ : Set V) ↦ μ x.1 / W x.1))
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (u : WeightedGraphH1 G μ hμ ω W hW) (x : V) :
    weightedGraphH1ToGraphLp G μ hμ ω W hW hμ_min hμ_ge hcW hW_ge hS₁ hS₂ q u x = u x := by
  change ((μ x) ^ (1 / q.toReal) * u x) / (μ x) ^ (1 / q.toReal) = u x
  exact mul_div_cancel_left₀ (u x) (Real.rpow_pos_of_pos (hμ x) _).ne'

/-- Explicit norm bound for `weightedGraphH1ToGraphLp` at `q = ∞`. -/
theorem norm_weightedGraphH1ToGraphLp_infty_le {μ_min : ℝ} (hμ_min : 0 < μ_min)
    (hμ_ge : ∀ x : V, μ_min ≤ μ x) {c_W : ℝ} (hcW : 0 < c_W) (hW_ge : ∀ x : V, c_W ≤ W x)
    {S : Set V} (hS₁ : Summable (fun x : S ↦ μ x.1))
    (hS₂ : Summable (fun x : (Sᶜ : Set V) ↦ μ x.1 / W x.1))
    (u : WeightedGraphH1 G μ hμ ω W hW) :
    ‖weightedGraphH1ToGraphLp G μ hμ ω W hW hμ_min hμ_ge hcW hW_ge hS₁ hS₂ ⊤ u‖ ≤
      (Real.sqrt (μ_min * c_W))⁻¹ * ‖u‖ := by
  rw [graphLp_norm_eq_ciSup]
  by_cases hV : Nonempty V
  · refine ciSup_le fun x ↦ ?_
    rw [weightedGraphH1ToGraphLp_apply]
    exact weightedGraphH1_abs_apply_le_of_lower hμ_min hμ_ge hcW hW_ge u x
  · rw [not_nonempty_iff] at hV
    rw [Real.iSup_of_isEmpty]
    exact mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (norm_nonneg _)

/-- Explicit norm bound for `weightedGraphH1ToGraphLp` for finite `1 ≤ q < ∞`. -/
theorem norm_weightedGraphH1ToGraphLp_le {μ_min : ℝ} (hμ_min : 0 < μ_min)
    (hμ_ge : ∀ x : V, μ_min ≤ μ x) {c_W : ℝ} (hcW : 0 < c_W) (hW_ge : ∀ x : V, c_W ≤ W x)
    {S : Set V} (hS₁ : Summable (fun x : S ↦ μ x.1))
    (hS₂ : Summable (fun x : (Sᶜ : Set V) ↦ μ x.1 / W x.1))
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ⊤) (u : WeightedGraphH1 G μ hμ ω W hW) :
    ‖weightedGraphH1ToGraphLp G μ hμ ω W hW hμ_min hμ_ge hcW hW_ge hS₁ hS₂ q u‖ ≤
      ((Real.sqrt (μ_min * c_W))⁻¹) ^ (1 - 1 / q.toReal) *
        ((∑' x : S, μ x.1) / Real.sqrt (μ_min * c_W) +
          Real.sqrt (∑' x : (Sᶜ : Set V), μ x.1 / W x.1)) ^ (1 / q.toReal) * ‖u‖ := by
  let J := weightedGraphH1ToGraphLp G μ hμ ω W hW hμ_min hμ_ge hcW hW_ge hS₁ hS₂ q
  have hq0 : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hq
  have hq1 : 1 ≤ q.toReal := by
    have h := ENNReal.toReal_mono hq (Fact.out : 1 ≤ q)
    simpa using h
  have hnorm : ‖J u‖ ^ q.toReal = ∑' x : V, μ x * |u x| ^ q.toReal := by
    rw [graphLp_norm_rpow_eq_tsum hq (J u)]
    exact tsum_congr fun x ↦ by simp [J]
  have hpow := weightedGraphH1_tsum_mul_abs_rpow_le hμ_min hμ_ge hcW hW_ge hS₁ hS₂ hq1 u
  let Cinf : ℝ := (Real.sqrt (μ_min * c_W))⁻¹
  let C1 : ℝ := (∑' x : S, μ x.1) / Real.sqrt (μ_min * c_W) +
    Real.sqrt (∑' x : (Sᶜ : Set V), μ x.1 / W x.1)
  have hCinf_nn : 0 ≤ Cinf := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hC1_nn : 0 ≤ C1 := add_nonneg
    (div_nonneg (tsum_nonneg fun x ↦ (hμ x.1).le) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hCnn : 0 ≤ Cinf ^ (1 - 1 / q.toReal) * C1 ^ (1 / q.toReal) * ‖u‖ :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hCinf_nn _) (Real.rpow_nonneg hC1_nn _))
      (norm_nonneg _)
  refine (Real.rpow_le_rpow_iff (norm_nonneg _) hCnn hq0).mp ?_
  rw [hnorm]
  refine hpow.trans_eq ?_
  rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hCinf_nn _) (Real.rpow_nonneg hC1_nn _))
    (norm_nonneg _), Real.mul_rpow (Real.rpow_nonneg hCinf_nn _) (Real.rpow_nonneg hC1_nn _),
    ← Real.rpow_mul hCinf_nn, ← Real.rpow_mul hC1_nn,
    sub_mul, one_mul, one_div_mul_cancel hq0.ne', Real.rpow_one]

/-- Unconditional continuous embedding `WeightedGraphH1 →L[ℝ] GraphLp V μ hμ 2` assuming only
a positive lower bound `0 < c_W ≤ W x` (without summability of `μ / W`). -/
noncomputable def weightedGraphH1ToGraphLpTwo (G : SimpleGraph V) (μ : V → ℝ)
    (hμ : ∀ x : V, 0 < μ x) (ω : V → V → ℝ) (W : V → ℝ) (hW : ∀ x : V, 0 < W x)
    {c_W : ℝ} (hcW : 0 < c_W) (hW_ge : ∀ x : V, c_W ≤ W x) :
    WeightedGraphH1 G μ hμ ω W hW →L[ℝ] GraphLp V μ hμ 2 := by
  have hsumm : ∀ u : WeightedGraphH1 G μ hμ ω W hW, Summable (fun x : V ↦ μ x * |u x| ^ (2 : ℕ)) :=
    fun u ↦ by
      have hpot := (weightedGraphH1_summable_potential_mul_sq u).mul_left c_W⁻¹
      refine Summable.of_nonneg_of_le (fun x ↦ mul_nonneg (hμ x).le (sq_nonneg _)) (fun x ↦ ?_) hpot
      rw [sq_abs]
      calc μ x * (u x) ^ 2 = c_W⁻¹ * (μ x * c_W * (u x) ^ 2) := by field_simp [hcW.ne']
        _ ≤ c_W⁻¹ * (μ x * W x * (u x) ^ 2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hW_ge x) (hμ x).le) (sq_nonneg _))
            (inv_nonneg.mpr hcW.le)
  let toLin : WeightedGraphH1 G μ hμ ω W hW →ₗ[ℝ] GraphLp V μ hμ 2 :=
    { toFun := fun u ↦ graphLpOfFun μ hμ 2 (by norm_num) u (by simpa using hsumm u)
      map_add' := fun u v ↦ graphLp_ext fun x ↦ by simp
      map_smul' := fun c u ↦ graphLp_ext fun x ↦ by simp }
  refine LinearMap.mkContinuous toLin (Real.sqrt c_W)⁻¹ fun u ↦ ?_
  change ‖toLin u‖ ≤ (Real.sqrt c_W)⁻¹ * ‖u‖
  have hsq : ‖toLin u‖ ^ 2 ≤ ((Real.sqrt c_W)⁻¹ * ‖u‖) ^ 2 := by
    have hnorm : ‖toLin u‖ ^ 2 = ∑' x : V, μ x * (u x) ^ 2 := by
      rw [graphLp_norm_sq_eq_tsum (toLin u)]
      exact tsum_congr fun x ↦ by simp [toLin]
    rw [hnorm, mul_pow, inv_pow, Real.sq_sqrt hcW.le]
    have hpot := (weightedGraphH1_summable_potential_mul_sq u).mul_left c_W⁻¹
    have hle1 : ∑' x : V, μ x * (u x) ^ 2 ≤ ∑' x : V, c_W⁻¹ * (μ x * W x * (u x) ^ 2) :=
      Summable.tsum_le_tsum (fun x ↦ by
        calc μ x * (u x) ^ 2 = c_W⁻¹ * (μ x * c_W * (u x) ^ 2) := by field_simp [hcW.ne']
          _ ≤ c_W⁻¹ * (μ x * W x * (u x) ^ 2) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hW_ge x) (hμ x).le) (sq_nonneg _))
              (inv_nonneg.mpr hcW.le))
        ((hsumm u).congr fun x ↦ by rw [sq_abs]) hpot
    rw [tsum_mul_left] at hle1
    exact hle1.trans
      (mul_le_mul_of_nonneg_left (weightedGraphH1_tsum_potential_mul_sq_le u)
        (inv_nonneg.mpr hcW.le))
  exact (Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_sq (by positivity))

@[simp, grind =]
lemma weightedGraphH1ToGraphLpTwo_apply (G : SimpleGraph V) (μ : V → ℝ) (hμ : ∀ x : V, 0 < μ x)
    (ω : V → V → ℝ) (W : V → ℝ) (hW : ∀ x : V, 0 < W x)
    {c_W : ℝ} (hcW : 0 < c_W) (hW_ge : ∀ x : V, c_W ≤ W x)
    (u : WeightedGraphH1 G μ hμ ω W hW) (x : V) :
    weightedGraphH1ToGraphLpTwo G μ hμ ω W hW hcW hW_ge u x = u x := by
  simp [weightedGraphH1ToGraphLpTwo]

end ContinuousEmbedding

section RellichCompactness

variable {V : Type*} {G : SimpleGraph V} {μ : V → ℝ} {hμ : ∀ x : V, 0 < μ x}
  {ω : V → V → ℝ} {W : V → ℝ} {hW : ∀ x : V, 0 < W x}

private lemma surjective_inclusionInDoubleDual_hilbert {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E) := by
  intro Φ
  let R : E →L[ℝ] StrongDual ℝ E := innerSL ℝ
  let ψ : StrongDual ℝ E := Φ.comp R
  let x : E := (InnerProductSpace.toDual ℝ E).symm ψ
  refine ⟨x, ContinuousLinearMap.ext fun q ↦ ?_⟩
  let y : E := (InnerProductSpace.toDual ℝ E).symm q
  have hqy : q = R y := by
    ext z
    change q z = inner ℝ y z
    rw [← InnerProductSpace.toDual_symm_apply, real_inner_comm]
  rw [hqy]
  change (R y) x = Φ (R y)
  have h1 : R y x = inner ℝ y x := rfl
  have h2 : Φ (R y) = ψ y := rfl
  have h3 : ψ y = inner ℝ x y := by simp [x, InnerProductSpace.toDual_symm_apply]
  rw [h1, h2, h3, real_inner_comm]

private lemma weightedGraphH1_tendsto_zero_infty_and_one {μ_min : ℝ} (hμ_min : 0 < μ_min)
    (hμ_ge : ∀ x : V, μ_min ≤ μ x) {c_W : ℝ} (hcW : 0 < c_W) (hW_ge : ∀ x : V, c_W ≤ W x)
    {S : Set V} (hS₁ : Summable (fun x : S ↦ μ x.1))
    (hS₂ : Summable (fun x : (Sᶜ : Set V) ↦ μ x.1 / W x.1))
    {w : ℕ → WeightedGraphH1 G μ hμ ω W hW} {M : ℝ} (hM_nn : 0 ≤ M)
    (hw_bdd : ∀ n : ℕ, ‖w n‖ ≤ M)
    (hw_pt : ∀ x : V, Filter.Tendsto (fun n ↦ w n x) Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun n ↦
      weightedGraphH1ToGraphLp G μ hμ ω W hW hμ_min hμ_ge hcW hW_ge hS₁ hS₂ ⊤ (w n))
      Filter.atTop (𝓝 0) ∧
    Filter.Tendsto (fun n ↦
      weightedGraphH1ToGraphLp G μ hμ ω W hW hμ_min hμ_ge hcW hW_ge hS₁ hS₂ 1 (w n))
      Filter.atTop (𝓝 0) := by
  classical
  have hS_fin : S.Finite := finite_of_summable_of_pos_le hμ_min hμ_ge hS₁
  let f : V → ℝ := fun x ↦ if x ∈ S then 0 else μ x / W x
  have hf_nn : ∀ x : V, 0 ≤ f x := fun x ↦ by
    dsimp only [f]
    split_ifs
    · exact le_rfl
    · exact div_nonneg (hμ x).le (hW x).le
  have hf_sum : Summable f := (summable_subtype_and_compl (s := S)).mp ⟨by
    simp [f],
    hS₂.congr fun x ↦ by
      have hx : x.1 ∉ S := x.2
      simp [f, hx]⟩
  have htail_ex : ∀ η > 0, ∃ K : Finset V, S ⊆ (K : Set V) ∧
      ∑' x : ((K : Set V)ᶜ : Set V), f x.1 < η := by
    intro η hη
    have hhas : Filter.Tendsto (fun K : Finset V ↦ ∑ x ∈ K, f x) Filter.atTop (𝓝 (∑' x : V, f x)) :=
      hf_sum.hasSum
    obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp hhas η hη
    let K : Finset V := K₀ ∪ hS_fin.toFinset
    have hK_le : ∑ x ∈ K₀, f x ≤ ∑ x ∈ K, f x :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun x _ _ ↦ hf_nn x
    have htsum_ge := (hf_sum.sum_add_tsum_compl (s := K)).symm
    have hK₀_dist := hK₀ K₀ le_rfl
    rw [Real.dist_eq, abs_lt] at hK₀_dist
    have htail_lt : ∑' x : ((K : Set V)ᶜ : Set V), f x.1 < η := by linarith
    refine ⟨K, fun x hx ↦ Finset.mem_coe.mpr (Finset.mem_union_right _
      (hS_fin.mem_toFinset.mpr hx)), htail_lt⟩
  constructor
  · rw [Metric.tendsto_atTop]
    intro ε hε
    let η : ℝ := (ε / 2) ^ 2 * μ_min ^ 2 / (M ^ 2 + 1)
    have hη_pos : 0 < η := by positivity
    obtain ⟨K, hSK, hK_lt⟩ := htail_ex η hη_pos
    have hKc_sum : Summable (fun x : ((K : Set V)ᶜ : Set V) ↦ f x.1) :=
      hf_sum.comp_injective Subtype.val_injective
    have hfin_ev : ∀ᶠ n : ℕ in Filter.atTop, ∀ x ∈ K, |w n x| < ε / 2 :=
      (Finset.eventually_all K).mpr fun x _ ↦ by
        have hx0 := (hw_pt x).eventually (Metric.ball_mem_nhds 0 (half_pos hε))
        filter_upwards [hx0] with n hn
        simpa [Real.dist_eq] using hn
    refine Filter.eventually_atTop.mp ?_
    filter_upwards [hfin_ev] with n hn
    rw [dist_zero_right, graphLp_norm_eq_ciSup]
    by_cases hV : Nonempty V
    · refine lt_of_le_of_lt (ciSup_le fun x ↦ ?_) (half_lt_self hε)
      rw [weightedGraphH1ToGraphLp_apply]
      by_cases hxK : x ∈ K
      · exact (hn x hxK).le
      · have hxKc : x ∈ ((K : Set V)ᶜ : Set V) := hxK
        have hxS : x ∉ S := fun hs ↦ hxK (hSK hs)
        have hf_le : μ x / W x ≤ η := by
          have h1 : f x ≤ ∑' y : ((K : Set V)ᶜ : Set V), f y.1 :=
            hKc_sum.le_tsum (⟨x, hxKc⟩ : ((K : Set V)ᶜ : Set V)) (fun y _ ↦ hf_nn y.1)
          have h2 : f x = μ x / W x := by simp [f, hxS]
          exact (h2 ▸ h1).trans hK_lt.le
        have hsq_le : (w n x) ^ 2 ≤ (ε / 2) ^ 2 := by
          have hbd_sq : ‖w n‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hw_bdd n) 2
          have hpot : μ x * W x * (w n x) ^ 2 ≤ M ^ 2 :=
            (weightedGraphH1_mul_sq_le (w n) x).trans hbd_sq
          have hμpos : 0 < μ x := hμ_min.trans_le (hμ_ge x)
          have hWpos : 0 < W x := hcW.trans_le (hW_ge x)
          have hμ_sq : μ_min ^ 2 ≤ (μ x) ^ 2 := pow_le_pow_left₀ hμ_min.le (hμ_ge x) 2
          calc (w n x) ^ 2 = (μ x * W x * (w n x) ^ 2) / (μ x * W x) := by
                field_simp [hμpos.ne', hWpos.ne']
            _ ≤ M ^ 2 / (μ x * W x) := div_le_div_of_nonneg_right hpot (mul_pos hμpos hWpos).le
            _ = M ^ 2 * (μ x / W x) / (μ x) ^ 2 := by field_simp [hμpos.ne', hWpos.ne']
            _ ≤ M ^ 2 * η / μ_min ^ 2 := by
                refine div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hf_le (sq_nonneg M))
                  (sq_pos_of_pos hμ_min) hμ_sq
            _ ≤ (M ^ 2 + 1) * η / μ_min ^ 2 := by gcongr; linarith
            _ = (ε / 2) ^ 2 := by dsimp only [η]; field_simp [hμ_min.ne']
        have habs_sq : |w n x| ^ 2 ≤ (ε / 2) ^ 2 := by simpa only [sq_abs] using hsq_le
        exact (Real.le_sqrt_of_sq_le habs_sq).trans_eq (Real.sqrt_sq (half_pos hε).le)
    · rw [not_nonempty_iff] at hV
      rw [Real.iSup_of_isEmpty]
      exact hε
  · rw [Metric.tendsto_atTop]
    intro ε hε
    let η : ℝ := (ε / 4) ^ 2 / (M + 1) ^ 2
    have hη_pos : 0 < η := by positivity
    obtain ⟨K, hSK, hK_lt⟩ := htail_ex η hη_pos
    have hKc_sum : Summable (fun x : ((K : Set V)ᶜ : Set V) ↦ f x.1) :=
      hf_sum.comp_injective Subtype.val_injective
    have hK_compl_sum : Summable (fun x : ((K : Set V)ᶜ : Set V) ↦ μ x.1 / W x.1) :=
      hKc_sum.congr fun x ↦ by
        have hxS : x.1 ∉ S := fun hs ↦ x.2 (hSK hs)
        simp [f, hxS]
    have hK_tsum_lt : ∑' x : ((K : Set V)ᶜ : Set V), μ x.1 / W x.1 < η := by
      have heq : ∑' x : ((K : Set V)ᶜ : Set V), μ x.1 / W x.1 =
          ∑' x : ((K : Set V)ᶜ : Set V), f x.1 := tsum_congr fun x ↦ by
        have hxS : x.1 ∉ S := fun hs ↦ x.2 (hSK hs)
        simp [f, hxS]
      exact heq ▸ hK_lt
    have hfin_ev : ∀ᶠ n : ℕ in Filter.atTop, ∑ x ∈ K, μ x * |w n x| < ε / 4 := by
      let Sμ : ℝ := ∑ x ∈ K, μ x
      have hSμ_nn : 0 ≤ Sμ := Finset.sum_nonneg fun x _ ↦ (hμ x).le
      let δ : ℝ := (ε / 4) / (Sμ + 1)
      have hδ_pos : 0 < δ := by positivity
      have hpt_ev : ∀ᶠ n : ℕ in Filter.atTop, ∀ x ∈ K, |w n x| < δ :=
        (Finset.eventually_all K).mpr fun x _ ↦ by
          have hx0 := (hw_pt x).eventually (Metric.ball_mem_nhds 0 hδ_pos)
          filter_upwards [hx0] with n hn
          simpa [Real.dist_eq] using hn
      filter_upwards [hpt_ev] with n hn
      calc ∑ x ∈ K, μ x * |w n x|
          ≤ ∑ x ∈ K, μ x * δ :=
            Finset.sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_left (hn x hx).le (hμ x).le
        _ = Sμ * δ := (Finset.sum_mul K μ δ).symm
        _ < (Sμ + 1) * δ := mul_lt_mul_of_pos_right (lt_add_one Sμ) hδ_pos
        _ = ε / 4 := by dsimp only [δ]; field_simp [(by linarith : Sμ + 1 ≠ 0)]
    refine Filter.eventually_atTop.mp ?_
    filter_upwards [hfin_ev] with n hn
    rw [dist_zero_right]
    have hnorm1 : ‖weightedGraphH1ToGraphLp G μ hμ ω W hW hμ_min hμ_ge hcW hW_ge hS₁ hS₂ 1 (w n)‖ =
        ∑' x : V, μ x * |w n x| := by
      have h1 : (1 : ℝ≥0∞) ≠ ⊤ := ENNReal.one_ne_top
      have hpow := graphLp_norm_rpow_eq_tsum h1
        (weightedGraphH1ToGraphLp G μ hμ ω W hW hμ_min hμ_ge hcW hW_ge hS₁ hS₂ 1 (w n))
      simp only [ENNReal.toReal_one, Real.rpow_one, weightedGraphH1ToGraphLp_apply] at hpow
      exact hpow
    rw [hnorm1]
    have hsum_w := weightedGraphH1_summable_mul_abs hμ_min hμ_ge hcW hW_ge hS₁ hS₂ (w n)
    rw [← hsum_w.sum_add_tsum_compl (s := K)]
    have htail_bd : ∑' x : ((K : Set V)ᶜ : Set V), μ x.1 * |w n x.1| ≤ ε / 4 := by
      refine Real.tsum_le_of_sum_le (fun x ↦ mul_nonneg (hμ x.1).le (abs_nonneg _)) fun T ↦ ?_
      have hle := weightedGraphH1_sum_compl_le hμ_min hμ_ge hcW hW_ge hK_compl_sum (w n) T
      have hsqrt_le : Real.sqrt (∑' x : ((K : Set V)ᶜ : Set V), μ x.1 / W x.1) ≤ Real.sqrt η :=
        Real.sqrt_le_sqrt hK_tsum_lt.le
      calc ∑ x ∈ T, μ x.1 * |w n x.1|
          ≤ Real.sqrt (∑' x : ((K : Set V)ᶜ : Set V), μ x.1 / W x.1) * ‖w n‖ := hle
        _ ≤ Real.sqrt η * M := mul_le_mul hsqrt_le (hw_bdd n) (norm_nonneg _) (Real.sqrt_nonneg _)
        _ ≤ Real.sqrt η * (M + 1) := by gcongr; linarith
        _ = ε / 4 := by
            have heq : Real.sqrt η = (ε / 4) / (M + 1) := by
              rw [show η = ((ε / 4) / (M + 1)) ^ 2 by dsimp only [η]; field_simp,
                Real.sqrt_sq (by positivity)]
            rw [heq, div_mul_cancel₀ _ (by linarith)]
    linarith [hn, htail_bd]

/-- Strong convergence in `GraphLp V μ hμ q` (`1 ≤ q ≤ ∞`) from norm boundedness and pointwise
convergence on `WeightedGraphH1`. -/
theorem weightedGraphH1_tendsto_graphLp_of_tendsto_apply {μ_min : ℝ} (hμ_min : 0 < μ_min)
    (hμ_ge : ∀ x : V, μ_min ≤ μ x) {c_W : ℝ} (hcW : 0 < c_W) (hW_ge : ∀ x : V, c_W ≤ W x)
    {S : Set V} (hS₁ : Summable (fun x : S ↦ μ x.1))
    (hS₂ : Summable (fun x : (Sᶜ : Set V) ↦ μ x.1 / W x.1))
    {u : ℕ → WeightedGraphH1 G μ hμ ω W hW} {v : WeightedGraphH1 G μ hμ ω W hW}
    {R : ℝ} (hbdd : ∀ n : ℕ, ‖u n‖ ≤ R)
    (hpt : ∀ x : V, Filter.Tendsto (fun n ↦ u n x) Filter.atTop (𝓝 (v x)))
    (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    Filter.Tendsto
      (fun n ↦ weightedGraphH1ToGraphLp G μ hμ ω W hW hμ_min hμ_ge hcW hW_ge hS₁ hS₂ q (u n))
      Filter.atTop
      (𝓝 (weightedGraphH1ToGraphLp G μ hμ ω W hW hμ_min hμ_ge hcW hW_ge hS₁ hS₂ q v)) := by
  let J (p : ℝ≥0∞) [Fact (1 ≤ p)] :=
    weightedGraphH1ToGraphLp G μ hμ ω W hW hμ_min hμ_ge hcW hW_ge hS₁ hS₂ p
  let w : ℕ → WeightedGraphH1 G μ hμ ω W hW := fun n ↦ u n - v
  have hM : 0 ≤ R + ‖v‖ := by linarith [norm_nonneg (u 0), hbdd 0, norm_nonneg v]
  have hw_bdd : ∀ n : ℕ, ‖w n‖ ≤ R + ‖v‖ := fun n ↦
    (norm_sub_le (u n) v).trans (add_le_add (hbdd n) le_rfl)
  have hw_pt : ∀ x : V, Filter.Tendsto (fun n ↦ w n x) Filter.atTop (𝓝 0) := fun x ↦ by
    simpa only [w, weightedGraphH1_apply_sub, sub_self] using (hpt x).sub_const (v x)
  obtain ⟨hinf, hone⟩ :=
    weightedGraphH1_tendsto_zero_infty_and_one hμ_min hμ_ge hcW hW_ge hS₁ hS₂ hM hw_bdd hw_pt
  have hw_lim : Filter.Tendsto (fun n ↦ J q (w n)) Filter.atTop (𝓝 0) := by
    rcases eq_or_ne q ⊤ with rfl | hq
    · exact hinf
    · rcases eq_or_ne q 1 with rfl | hq1_ne
      · exact hone
      · have hq0 : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hq
        have hq1_lt : 1 < q.toReal := by
          have hlt : (1 : ℝ≥0∞) < q := lt_of_le_of_ne Fact.out hq1_ne.symm
          simpa using (ENNReal.toReal_strict_mono hq hlt)
        have hnorm_inf : Filter.Tendsto (fun n ↦ ‖J ⊤ (w n)‖) Filter.atTop (𝓝 0) := by
          simpa using hinf.norm
        have hnorm_one : Filter.Tendsto (fun n ↦ ‖J 1 (w n)‖) Filter.atTop (𝓝 0) := by
          simpa using hone.norm
        have hprod : Filter.Tendsto
            (fun n ↦ (‖J ⊤ (w n)‖ ^ (q.toReal - 1) * ‖J 1 (w n)‖) ^ (1 / q.toReal))
            Filter.atTop (𝓝 0) := by
          have h1 : Filter.Tendsto (fun n ↦ ‖J ⊤ (w n)‖ ^ (q.toReal - 1)) Filter.atTop (𝓝 0) := by
            have heq := (hnorm_inf.rpow_const (p := q.toReal - 1) (Or.inr (by linarith)))
            simpa only [Real.zero_rpow (by linarith : q.toReal - 1 ≠ 0)] using heq
          have h2 : Filter.Tendsto (fun n ↦ ‖J ⊤ (w n)‖ ^ (q.toReal - 1) * ‖J 1 (w n)‖)
              Filter.atTop (𝓝 0) := by
            simpa only [mul_zero] using h1.mul hnorm_one
          have h3 := h2.rpow_const (p := 1 / q.toReal) (Or.inr (by positivity))
          simpa only [Real.zero_rpow (by positivity : (1 / q.toReal) ≠ 0)] using h3
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hprod
          (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        refine (Real.rpow_le_rpow_iff (norm_nonneg _) (by positivity) hq0).mp ?_
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hq0.ne', Real.rpow_one,
          graphLp_norm_rpow_eq_tsum hq (J q (w n))]
        have h1 : (1 : ℝ≥0∞) ≠ ⊤ := ENNReal.one_ne_top
        have hsum1 := graphLp_summable_rpow h1 (J 1 (w n))
        have hsumq := graphLp_summable_rpow hq (J q (w n))
        have hsum1' : Summable (fun x : V ↦ ‖J ⊤ (w n)‖ ^ (q.toReal - 1) * (μ x * |w n x|)) := by
          refine (hsum1.mul_left (‖J ⊤ (w n)‖ ^ (q.toReal - 1))).congr fun x ↦ ?_
          simp [J]
        have hle_pt : ∀ x : V, μ x * |J q (w n) x| ^ q.toReal ≤
            ‖J ⊤ (w n)‖ ^ (q.toReal - 1) * (μ x * |w n x|) := fun x ↦ by
          rw [weightedGraphH1ToGraphLp_apply, abs_rpow_eq_rpow_sub_one_mul hq1_lt.le]
          have hbd : |w n x| ^ (q.toReal - 1) ≤ ‖J ⊤ (w n)‖ ^ (q.toReal - 1) := by
            refine Real.rpow_le_rpow (abs_nonneg _) ?_ (by linarith)
            simpa [J] using abs_apply_le_norm_graphLp_infty (J ⊤ (w n)) x
          calc μ x * (|w n x| ^ (q.toReal - 1) * |w n x|)
              = |w n x| ^ (q.toReal - 1) * (μ x * |w n x|) := by ring
            _ ≤ ‖J ⊤ (w n)‖ ^ (q.toReal - 1) * (μ x * |w n x|) :=
                mul_le_mul_of_nonneg_right hbd (mul_nonneg (hμ x).le (abs_nonneg _))
        refine (Summable.tsum_le_tsum hle_pt hsumq hsum1').trans_eq ?_
        rw [tsum_mul_left]
        congr 1
        have hnorm1 := graphLp_norm_rpow_eq_tsum h1 (J 1 (w n))
        simp only [ENNReal.toReal_one, Real.rpow_one, weightedGraphH1ToGraphLp_apply, J] at hnorm1
        exact hnorm1.symm
  have heq : (fun n ↦ J q (u n)) = fun n ↦ J q (w n) + J q v := by
    ext n x
    simp [w, map_sub]
  rw [heq]
  simpa only [zero_add] using hw_lim.add_const (J q v)

/-- **Rellich–Kondrachov compactness on graphs**: every norm-bounded sequence in `WeightedGraphH1`
admits a subsequence converging weakly in `WeightedGraphH1`, pointwise at every vertex, and strongly
in `GraphLp V μ hμ q` simultaneously for all `1 ≤ q ≤ ∞`. -/
theorem weightedGraphH1_weak_seq_compact {μ_min : ℝ} (hμ_min : 0 < μ_min)
    (hμ_ge : ∀ x : V, μ_min ≤ μ x) {c_W : ℝ} (hcW : 0 < c_W) (hW_ge : ∀ x : V, c_W ≤ W x)
    {S : Set V} (hS₁ : Summable (fun x : S ↦ μ x.1))
    (hS₂ : Summable (fun x : (Sᶜ : Set V) ↦ μ x.1 / W x.1))
    (u : ℕ → WeightedGraphH1 G μ hμ ω W hW) (hu_bdd : ∃ R : ℝ, ∀ n : ℕ, ‖u n‖ ≤ R) :
    ∃ (v : WeightedGraphH1 G μ hμ ω W hW) (φ : ℕ → ℕ), StrictMono φ ∧
      Filter.Tendsto (fun n ↦ toWeakSpace ℝ _ (u (φ n))) Filter.atTop (𝓝 (toWeakSpace ℝ _ v)) ∧
      (∀ x : V, Filter.Tendsto (fun n ↦ u (φ n) x) Filter.atTop (𝓝 (v x))) ∧
      (∀ (q : ℝ≥0∞) [Fact (1 ≤ q)],
        Filter.Tendsto
          (fun n ↦ weightedGraphH1ToGraphLp G μ hμ ω W hW hμ_min hμ_ge hcW hW_ge hS₁ hS₂ q
            (u (φ n)))
          Filter.atTop
          (𝓝 (weightedGraphH1ToGraphLp G μ hμ ω W hW hμ_min hμ_ge hcW hW_ge hS₁ hS₂ q v))) := by
  obtain ⟨R, hR⟩ := hu_bdd
  have hcomp : IsCompact (closure (toWeakSpace ℝ _ ''
      Metric.closedBall (0 : WeightedGraphH1 G μ hμ ω W hW) R)) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded surjective_inclusionInDoubleDual_hilbert
      Metric.isBounded_closedBall
  obtain ⟨v, φ, hφ, hwlim⟩ := TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp
    (fun n ↦ by simpa using hR n)
  have hpt : ∀ x : V, Filter.Tendsto (fun n ↦ u (φ n) x) Filter.atTop (𝓝 (v x)) := fun x ↦
    weightedGraphH1_tendsto_apply_of_weak hwlim x
  refine ⟨v, φ, hφ, hwlim, hpt, fun q _ ↦ ?_⟩
  exact weightedGraphH1_tendsto_graphLp_of_tendsto_apply hμ_min hμ_ge hcW hW_ge hS₁ hS₂
    (fun n ↦ hR (φ n)) hpt q

/-- For every `1 ≤ q ≤ ∞`, `weightedGraphH1ToGraphLp` is a compact linear operator. -/
theorem isCompactOperator_weightedGraphH1ToGraphLp (G : SimpleGraph V) (μ : V → ℝ)
    (hμ : ∀ x : V, 0 < μ x) (ω : V → V → ℝ) (W : V → ℝ) (hW : ∀ x : V, 0 < W x)
    {μ_min : ℝ} (hμ_min : 0 < μ_min) (hμ_ge : ∀ x : V, μ_min ≤ μ x)
    {c_W : ℝ} (hcW : 0 < c_W) (hW_ge : ∀ x : V, c_W ≤ W x)
    {S : Set V} (hS₁ : Summable (fun x : S ↦ μ x.1))
    (hS₂ : Summable (fun x : (Sᶜ : Set V) ↦ μ x.1 / W x.1))
    (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    IsCompactOperator
      (weightedGraphH1ToGraphLp G μ hμ ω W hW hμ_min hμ_ge hcW hW_ge hS₁ hS₂ q) := by
  let J := weightedGraphH1ToGraphLp G μ hμ ω W hW hμ_min hμ_ge hcW hW_ge hS₁ hS₂ q
  change IsCompactOperator ⇑J.toLinearMap
  rw [isCompactOperator_iff_image_closedBall_subset_compact J.toLinearMap zero_lt_one]
  refine ⟨closure (J '' Metric.closedBall 0 1), ?_, subset_closure⟩
  rw [isCompact_iff_isSeqCompact]
  intro y hy
  have happrox (n : ℕ) : ∃ u ∈ Metric.closedBall (0 : WeightedGraphH1 G μ hμ ω W hW) 1,
      Dist.dist (J u) (y n) < 1 / ((n : ℝ) + 1) := by
    obtain ⟨z, ⟨u, hu, rfl⟩, hzy⟩ :=
      Metric.mem_closure_iff.mp (hy n) (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨u, hu, _root_.dist_comm (y n) (J u) ▸ hzy⟩
  choose u hu hdist using happrox
  obtain ⟨v, φ, hφ, -, -, hlim⟩ := weightedGraphH1_weak_seq_compact hμ_min hμ_ge hcW hW_ge hS₁ hS₂
    u ⟨1, fun n ↦ by simpa using hu n⟩
  have hv_mem : J v ∈ closure (J '' Metric.closedBall 0 1) :=
    isClosed_closure.mem_of_tendsto (hlim q)
      (Filter.Eventually.of_forall fun n ↦ subset_closure (Set.mem_image_of_mem J (hu (φ n))))
  have hy_lim : Filter.Tendsto (fun n ↦ y (φ n)) Filter.atTop (𝓝 (J v)) := by
    have hdiff : Filter.Tendsto (fun n ↦ Dist.dist (J (u (φ n))) (y (φ n))) Filter.atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ _root_.dist_nonneg) (fun n ↦ (hdist (φ n)).le)
        ((tendsto_one_div_add_atTop_nhds_zero_nat :
          Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) Filter.atTop (𝓝 0)).comp hφ.tendsto_atTop)
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hlim q) (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hdiff (ε / 2) (half_pos hε)
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    have h1 := hN₁ n (le_trans (le_max_left _ _) hn)
    have h2 := hN₂ n (le_trans (le_max_right _ _) hn)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg _root_.dist_nonneg] at h2
    calc Dist.dist (y (φ n)) (J v) ≤
          Dist.dist (y (φ n)) (J (u (φ n))) + Dist.dist (J (u (φ n))) (J v) :=
          _root_.dist_triangle _ _ _
      _ = Dist.dist (J (u (φ n))) (y (φ n)) + Dist.dist (J (u (φ n))) (J v) := by
          rw [_root_.dist_comm (y _)]
      _ < ε / 2 + ε / 2 := add_lt_add h2 h1
      _ = ε := add_halves ε
  exact ⟨J v, hv_mem, φ, hφ, hy_lim⟩

end RellichCompactness

section FiniteDomainSobolev

variable {V : Type*} {G : SimpleGraph V} {μ : V → ℝ} {hμ : ∀ x : V, 0 < μ x}
  {ω : V → V → ℝ} {W : V → ℝ} {hW : ∀ x : V, 0 < W x} {Ω : Set V}

/-- Uniform `Ω`-independent pointwise / `L^∞` bound on `WeightedGraphH1Zero ... Ω`:
`|u x| ≤ (√(c_W * μ_min))⁻¹ * ‖u‖`. -/
theorem weightedGraphH1Zero_abs_apply_le_of_lower {μ_min : ℝ} (hμ_min : 0 < μ_min)
    (hμ_ge : ∀ x : V, μ_min ≤ μ x) {c_W : ℝ} (hcW : 0 < c_W) (hW_ge : ∀ x : V, c_W ≤ W x)
    (u : WeightedGraphH1Zero G μ hμ ω W hW Ω) (x : V) :
    |u x| ≤ (Real.sqrt (c_W * μ_min))⁻¹ * ‖u‖ := by
  simpa only [mul_comm μ_min c_W, weightedGraphH1ZeroIncl_apply, norm_weightedGraphH1ZeroIncl] using
    weightedGraphH1_abs_apply_le_of_lower hμ_min hμ_ge hcW hW_ge
      (weightedGraphH1ZeroIncl G μ hμ ω W hW Ω u) x

/-- Uniform `Ω`-independent finite-domain Sobolev bound (`q ≥ 2`):
`∑ x ∈ hΩ.toFinset, μ x * |u x| ^ q ≤ c_W ^ (-q / 2) * μ_min ^ ((2 - q) / 2) * ‖u‖ ^ q`. -/
theorem weightedGraphH1Zero_sum_rpow_le {μ_min : ℝ} (hμ_min : 0 < μ_min)
    (hμ_ge : ∀ x : V, μ_min ≤ μ x) {c_W : ℝ} (hcW : 0 < c_W) (hW_ge : ∀ x : V, c_W ≤ W x)
    (hΩ : Ω.Finite) {q : ℝ} (hq : 2 ≤ q) (u : WeightedGraphH1Zero G μ hμ ω W hW Ω) :
    ∑ x ∈ hΩ.toFinset, μ x * |u x| ^ q ≤
      c_W ^ (-q / 2) * μ_min ^ ((2 - q) / 2) * ‖u‖ ^ q := by
  let Cinf : ℝ := (Real.sqrt (c_W * μ_min))⁻¹
  have hCinf_nn : 0 ≤ Cinf := inv_nonneg.mpr (Real.sqrt_nonneg _)
  rcases eq_or_ne u 0 with rfl | hu
  · have hq0 : q ≠ 0 := by linarith
    simp [Real.zero_rpow hq0]
  · have hupos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hstep1 : ∑ x ∈ hΩ.toFinset, μ x * |u x| ^ q ≤
        (Cinf * ‖u‖) ^ (q - 2) * ∑ x ∈ hΩ.toFinset, μ x * (u x) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      have hfactor : |u x| ^ q = |u x| ^ (q - 2) * (u x) ^ 2 := by
        rcases eq_or_ne (u x) 0 with h0 | hx0
        · have hq0 : q ≠ 0 := by linarith
          simp [h0, Real.zero_rpow hq0]
        · have hpos : 0 < |u x| := abs_pos.mpr hx0
          calc |u x| ^ q = |u x| ^ ((q - 2) + 2) := by ring_nf
            _ = |u x| ^ (q - 2) * |u x| ^ (2 : ℝ) := Real.rpow_add hpos (q - 2) 2
            _ = |u x| ^ (q - 2) * (u x) ^ 2 := by rw [Real.rpow_two, sq_abs]
      have hbd : |u x| ^ (q - 2) ≤ (Cinf * ‖u‖) ^ (q - 2) :=
        Real.rpow_le_rpow (abs_nonneg _)
          (weightedGraphH1Zero_abs_apply_le_of_lower hμ_min hμ_ge hcW hW_ge u x) (by linarith)
      rw [hfactor]
      calc μ x * (|u x| ^ (q - 2) * (u x) ^ 2) = |u x| ^ (q - 2) * (μ x * (u x) ^ 2) := by ring
        _ ≤ (Cinf * ‖u‖) ^ (q - 2) * (μ x * (u x) ^ 2) :=
            mul_le_mul_of_nonneg_right hbd (mul_nonneg (hμ x).le (sq_nonneg _))
    have hstep2 : ∑ x ∈ hΩ.toFinset, μ x * (u x) ^ 2 ≤ c_W⁻¹ * ‖u‖ ^ 2 := by
      let hinc : WeightedGraphH1 G μ hμ ω W hW := weightedGraphH1ZeroIncl G μ hμ ω W hW Ω u
      have hinc_eq : ∀ x : V, hinc x = u x := fun x ↦ weightedGraphH1ZeroIncl_apply u x
      have hinc_norm : ‖hinc‖ = ‖u‖ := norm_weightedGraphH1ZeroIncl u
      have hpot_sum : ∑ x ∈ hΩ.toFinset, μ x * W x * (u x) ^ 2 ≤ ‖u‖ ^ 2 := by
        have h1 : ∑ x ∈ hΩ.toFinset, μ x * W x * (u x) ^ 2 ≤
            ∑' x : V, μ x * W x * (hinc x) ^ 2 := by
          have hs := (weightedGraphH1_summable_potential_mul_sq hinc).sum_le_tsum hΩ.toFinset
            (fun x _ ↦ mul_nonneg (mul_pos (hμ x) (hW x)).le (sq_nonneg _))
          exact hs.trans_eq' (Finset.sum_congr rfl fun x _ ↦ by rw [hinc_eq x])
        exact h1.trans
          ((weightedGraphH1_tsum_potential_mul_sq_le hinc).trans_eq (by rw [hinc_norm]))
      have hmul_le : ∑ x ∈ hΩ.toFinset, μ x * (u x) ^ 2 ≤
          c_W⁻¹ * ∑ x ∈ hΩ.toFinset, μ x * W x * (u x) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun x _ ↦ ?_
        calc μ x * (u x) ^ 2 = c_W⁻¹ * (μ x * c_W * (u x) ^ 2) := by field_simp [hcW.ne']
          _ ≤ c_W⁻¹ * (μ x * W x * (u x) ^ 2) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hW_ge x) (hμ x).le) (sq_nonneg _))
              (inv_nonneg.mpr hcW.le)
      exact hmul_le.trans
        (mul_le_mul_of_nonneg_left hpot_sum (inv_nonneg.mpr hcW.le))
    have hstep3 := hstep1.trans
      (mul_le_mul_of_nonneg_left hstep2 (Real.rpow_nonneg (mul_nonneg hCinf_nn hupos.le) _))
    refine hstep3.trans_eq ?_
    have hCinf_eq : Cinf = (c_W * μ_min) ^ (-(1 / 2 : ℝ)) := by
      dsimp only [Cinf]
      rw [Real.sqrt_eq_rpow, Real.rpow_neg (mul_pos hcW hμ_min).le]
    have hpow_u : ‖u‖ ^ (q - 2) * ‖u‖ ^ 2 = ‖u‖ ^ q := by
      calc ‖u‖ ^ (q - 2) * ‖u‖ ^ 2 = ‖u‖ ^ (q - 2) * ‖u‖ ^ (2 : ℝ) := by rw [Real.rpow_two]
        _ = ‖u‖ ^ ((q - 2) + 2) := (Real.rpow_add hupos (q - 2) 2).symm
        _ = ‖u‖ ^ q := by ring_nf
    have hpow_C : ((c_W * μ_min) ^ (-(1 / 2 : ℝ))) ^ (q - 2) * c_W⁻¹ =
        c_W ^ (-q / 2) * μ_min ^ ((2 - q) / 2) := by
      rw [← Real.rpow_mul (mul_pos hcW hμ_min).le,
        Real.mul_rpow hcW.le hμ_min.le, ← Real.rpow_neg_one c_W]
      have hcw_eq : c_W ^ (-(1 / 2 : ℝ) * (q - 2)) * c_W ^ (-1 : ℝ) = c_W ^ (-q / 2) := by
        rw [← Real.rpow_add hcW]
        congr 1; ring
      have hmu_eq : μ_min ^ (-(1 / 2 : ℝ) * (q - 2)) = μ_min ^ ((2 - q) / 2) := by
        congr 1; ring
      calc c_W ^ (-(1 / 2 : ℝ) * (q - 2)) * μ_min ^ (-(1 / 2 : ℝ) * (q - 2)) * c_W ^ (-1 : ℝ)
          = (c_W ^ (-(1 / 2 : ℝ) * (q - 2)) * c_W ^ (-1 : ℝ)) *
              μ_min ^ (-(1 / 2 : ℝ) * (q - 2)) := by ring
        _ = c_W ^ (-q / 2) * μ_min ^ ((2 - q) / 2) := by rw [hcw_eq, hmu_eq]
    calc (Cinf * ‖u‖) ^ (q - 2) * (c_W⁻¹ * ‖u‖ ^ 2)
        = (Cinf ^ (q - 2) * c_W⁻¹) * (‖u‖ ^ (q - 2) * ‖u‖ ^ 2) := by
            rw [Real.mul_rpow hCinf_nn hupos.le]; ring
      _ = c_W ^ (-q / 2) * μ_min ^ ((2 - q) / 2) * ‖u‖ ^ q := by
            rw [hCinf_eq, hpow_C, hpow_u]

/-- Uniform `Ω`-independent `L^q(Ω)` norm bound (`q ≥ 2`):
`(∑ x ∈ hΩ.toFinset, μ x * |u x| ^ q) ^ (1 / q) ≤`
`c_W ^ (-(1 / 2 : ℝ)) * μ_min ^ ((2 - q) / (2 * q)) * ‖u‖`. -/
theorem weightedGraphH1Zero_norm_rpow_le {μ_min : ℝ} (hμ_min : 0 < μ_min)
    (hμ_ge : ∀ x : V, μ_min ≤ μ x) {c_W : ℝ} (hcW : 0 < c_W) (hW_ge : ∀ x : V, c_W ≤ W x)
    (hΩ : Ω.Finite) {q : ℝ} (hq : 2 ≤ q) (u : WeightedGraphH1Zero G μ hμ ω W hW Ω) :
    (∑ x ∈ hΩ.toFinset, μ x * |u x| ^ q) ^ (1 / q) ≤
      c_W ^ (-(1 / 2 : ℝ)) * μ_min ^ ((2 - q) / (2 * q)) * ‖u‖ := by
  have hq0 : 0 < q := by linarith
  have hsum := weightedGraphH1Zero_sum_rpow_le hμ_min hμ_ge hcW hW_ge hΩ hq u
  have hnn : 0 ≤ ∑ x ∈ hΩ.toFinset, μ x * |u x| ^ q :=
    Finset.sum_nonneg fun x _ ↦ mul_nonneg (hμ x).le (by positivity)
  have hCnn : 0 ≤ c_W ^ (-(1 / 2 : ℝ)) * μ_min ^ ((2 - q) / (2 * q)) * ‖u‖ :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hcW.le _) (Real.rpow_nonneg hμ_min.le _))
      (norm_nonneg _)
  have hle : ((∑ x ∈ hΩ.toFinset, μ x * |u x| ^ q) ^ (1 / q)) ^ q ≤
      (c_W ^ (-(1 / 2 : ℝ)) * μ_min ^ ((2 - q) / (2 * q)) * ‖u‖) ^ q := by
    rw [← Real.rpow_mul hnn, one_div_mul_cancel hq0.ne', Real.rpow_one]
    refine hsum.trans_eq ?_
    rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hcW.le _) (Real.rpow_nonneg hμ_min.le _))
      (norm_nonneg _), Real.mul_rpow (Real.rpow_nonneg hcW.le _) (Real.rpow_nonneg hμ_min.le _),
      ← Real.rpow_mul hcW.le, ← Real.rpow_mul hμ_min.le]
    congr 1
    · congr 1
      · congr 1; ring
      · congr 1; field_simp [hq0.ne']
  exact (Real.rpow_le_rpow_iff (Real.rpow_nonneg hnn _) hCnn hq0).mp hle

/-- Closed balls in `WeightedGraphH1Zero ... Ω` are compact whenever `Ω` is finite. -/
theorem isCompact_closedBall_weightedGraphH1Zero (hΩ : Ω.Finite)
    (x : WeightedGraphH1Zero G μ hμ ω W hW Ω) (r : ℝ) :
    IsCompact (Metric.closedBall x r) := by
  have : FiniteDimensional ℝ (WeightedGraphH1Zero G μ hμ ω W hW Ω) :=
    finiteDimensional_weightedGraphH1Zero hΩ
  have : ProperSpace (WeightedGraphH1Zero G μ hμ ω W hW Ω) := FiniteDimensional.proper ℝ _
  exact isCompact_closedBall x r

end FiniteDomainSobolev

section Witnesses

/-- **Compactness witness on the half-line graph**: for `μ ≡ 1`, `ω ≡ 1`, and confining potential
`W(n) = (n + 1)^2`, the embedding `WeightedGraphH1 →L[ℝ] GraphLp ℕ (fun _ ↦ 1) _ q` is compact
for every `1 ≤ q ≤ ∞`. -/
theorem isCompactOperator_natRayGraph_sq_add_one (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    let μ : ℕ → ℝ := fun _ ↦ 1
    let hμ : ∀ n : ℕ, 0 < μ n := fun _ ↦ zero_lt_one
    let ω : ℕ → ℕ → ℝ := fun _ _ ↦ 1
    let W : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) ^ 2
    let hW : ∀ n : ℕ, 0 < W n := fun _ ↦ by positivity
    let hS₁ : Summable (fun x : (∅ : Set ℕ) ↦ μ x.1) := Summable.of_finite
    let hS₂ : Summable (fun x : ((∅ : Set ℕ)ᶜ : Set ℕ) ↦ μ x.1 / W x.1) := by
      have hzeta : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ 2) := by
        have h := (Real.summable_nat_pow_inv.mpr one_lt_two).comp_injective Nat.succ_injective
        refine h.congr fun n ↦ ?_
        simp [one_div]
      exact hzeta.comp_injective Subtype.val_injective
    IsCompactOperator (weightedGraphH1ToGraphLp natRayGraph μ hμ ω W hW zero_lt_one
      (fun _ ↦ le_rfl) zero_lt_one (fun n ↦ by
        dsimp only [W]
        nlinarith [Nat.cast_nonneg (α := ℝ) n]) hS₁ hS₂ q) := by
  intro μ hμ ω W hW hS₁ hS₂
  exact isCompactOperator_weightedGraphH1ToGraphLp natRayGraph μ hμ ω W hW zero_lt_one
    (fun _ ↦ le_rfl) zero_lt_one
    (fun n ↦ by dsimp only [W]; nlinarith [Nat.cast_nonneg (α := ℝ) n]) hS₁ hS₂ q

/-- **Sharpness / non-compactness witness on the half-line graph**: for `μ ≡ 1`, `ω ≡ 1`, and
constant potential `W ≡ 1` (so `W⁻¹ ∉ L¹(ℕ)`), the continuous embedding
`WeightedGraphH1 →L[ℝ] GraphLp ℕ (fun _ ↦ 1) _ 2` is not a compact operator. -/
theorem not_isCompactOperator_natRayGraph_const :
    let μ : ℕ → ℝ := fun _ ↦ 1
    let hμ : ∀ n : ℕ, 0 < μ n := fun _ ↦ zero_lt_one
    let ω : ℕ → ℕ → ℝ := fun _ _ ↦ 1
    let W : ℕ → ℝ := fun _ ↦ 1
    let hW : ∀ n : ℕ, 0 < W n := fun _ ↦ zero_lt_one
    ¬ IsCompactOperator (weightedGraphH1ToGraphLpTwo natRayGraph μ hμ ω W hW
      zero_lt_one (fun _ ↦ le_rfl)) := by
  classical
  intro μ hμ ω W hW hcomp
  let J := weightedGraphH1ToGraphLpTwo natRayGraph μ hμ ω W hW zero_lt_one (fun _ ↦ le_rfl)
  let δ : ℕ → WeightedGraphH1 natRayGraph μ hμ ω W hW := fun n ↦
    weightedGraphH1OfFinsupp natRayGraph μ hμ ω W hW (Finsupp.single n 1)
  have hδ_ge : ∀ n : ℕ, 1 ≤ ‖δ n‖ := fun n ↦ by
    have hmul := weightedGraphH1_mul_sq_le (δ n) n
    have hval : δ n n = 1 := by simp [δ]
    rw [hval] at hmul
    have h1 : (1 : ℝ) ^ 2 ≤ ‖δ n‖ ^ 2 := by simpa [μ, W] using hmul
    exact (Real.le_sqrt_of_sq_le h1).trans_eq (Real.sqrt_sq (norm_nonneg _))
  have hδ_le : ∀ n : ℕ, ‖δ n‖ ^ 2 ≤ 3 := fun n ↦ by
    have hω : ∀ x y : ℕ, natRayGraph.Adj x y → 0 ≤ ω x y := fun _ _ _ ↦ zero_le_one
    rw [weightedGraphH1_norm_sq_eq_tsum hω (δ n)]
    have hpot : ∑' x : ℕ, μ x * W x * (δ n x) ^ 2 = 1 := by
      rw [tsum_eq_single n]
      · simp [μ, W, δ]
      · intro x hxn
        have hx0 : δ n x = 0 := by
          dsimp only [δ]
          rw [weightedGraphH1OfFinsupp_apply, Finsupp.single_eq_of_ne hxn]
        rw [hx0]; ring
    have hgrad : ∑' x : ℕ, μ x * weightedGradNormSq natRayGraph μ ω (δ n) x ≤ 2 := by
      let S : Finset ℕ := insert n (natRayGraph.neighborFinset n)
      rw [tsum_eq_sum (s := S)]
      · have hgrad_pt : ∀ x : ℕ, weightedGradNormSq natRayGraph μ ω (δ n) x ≤
            if x = n then 1 else 1 / 2 := fun x ↦ by
          rw [weightedGradNormSq_def, weightedGradInner_def]
          split_ifs with hxn
          · subst hxn
            have hterm : ∑ y ∈ natRayGraph.neighborFinset x,
                ω x y * (δ x y - δ x x) * (δ x y - δ x x) ≤ 2 := by
              have hle1 : ∀ y ∈ natRayGraph.neighborFinset x,
                  ω x y * (δ x y - δ x x) * (δ x y - δ x x) ≤ (1 : ℝ) := fun y hy ↦ by
                have hne : y ≠ x := ((natRayGraph.mem_neighborFinset x y).mp hy).ne'
                simp [ω, δ, Finsupp.single_eq_of_ne hne]
              have hcard : (natRayGraph.neighborFinset x).card ≤ 2 := by
                rw [card_neighborFinset_eq_degree]
                cases x <;> simp [natRayGraph_degree_zero, natRayGraph_degree_succ]
              calc ∑ y ∈ natRayGraph.neighborFinset x,
                    ω x y * (δ x y - δ x x) * (δ x y - δ x x)
                  ≤ ∑ _y ∈ natRayGraph.neighborFinset x, (1 : ℝ) := Finset.sum_le_sum hle1
                _ = ((natRayGraph.neighborFinset x).card : ℝ) := by simp
                _ ≤ 2 := by exact_mod_cast hcard
            have hμ_one : 1 / (2 * μ x) = 1 / 2 := by simp [μ]
            calc 1 / (2 * μ x) * ∑ y ∈ natRayGraph.neighborFinset x,
                  ω x y * (δ x y - δ x x) * (δ x y - δ x x)
                ≤ (1 / 2) * 2 := by
                  rw [hμ_one]
                  exact mul_le_mul_of_nonneg_left hterm (by norm_num)
              _ = 1 := by norm_num
          · have hzero : ∀ y ∈ natRayGraph.neighborFinset x,
                y ≠ n → ω x y * (δ n y - δ n x) * (δ n y - δ n x) = 0 := fun y _ hyn ↦ by
              simp [δ, Finsupp.single_eq_of_ne hyn, Finsupp.single_eq_of_ne hxn]
            have hsum_le : ∑ y ∈ natRayGraph.neighborFinset x,
                ω x y * (δ n y - δ n x) * (δ n y - δ n x) ≤ 1 := by
              by_cases hn_mem : n ∈ natRayGraph.neighborFinset x
              · rw [Finset.sum_eq_single n (fun y hy hyn ↦ hzero y hy hyn)
                  (fun habs ↦ False.elim (habs hn_mem))]
                simp [ω, δ, Finsupp.single_eq_of_ne hxn]
              · rw [Finset.sum_eq_zero fun y hy ↦ hzero y hy (fun hyn ↦ hn_mem (hyn ▸ hy))]
                exact zero_le_one
            have hμ_one : 1 / (2 * μ x) = 1 / 2 := by simp [μ]
            calc 1 / (2 * μ x) * ∑ y ∈ natRayGraph.neighborFinset x,
                  ω x y * (δ n y - δ n x) * (δ n y - δ n x)
                ≤ (1 / 2) * 1 := by
                  rw [hμ_one]
                  exact mul_le_mul_of_nonneg_left hsum_le (by norm_num)
              _ = 1 / 2 := mul_one _
        have hn_mem : n ∉ natRayGraph.neighborFinset n := fun hm ↦
          ((natRayGraph.mem_neighborFinset n n).mp hm).ne rfl
        have hsplit : ∑ x ∈ S, μ x * weightedGradNormSq natRayGraph μ ω (δ n) x =
            weightedGradNormSq natRayGraph μ ω (δ n) n +
              ∑ x ∈ natRayGraph.neighborFinset n, weightedGradNormSq natRayGraph μ ω (δ n) x := by
          simp only [S, μ, one_mul]
          exact Finset.sum_insert hn_mem
        rw [hsplit]
        have hn_bd : weightedGradNormSq natRayGraph μ ω (δ n) n ≤ 1 := by
          simpa using hgrad_pt n
        have hnb_bd : ∑ x ∈ natRayGraph.neighborFinset n,
            weightedGradNormSq natRayGraph μ ω (δ n) x ≤ 1 := by
          have hcard : (natRayGraph.neighborFinset n).card ≤ 2 := by
            rw [card_neighborFinset_eq_degree]
            cases n <;> simp [natRayGraph_degree_zero, natRayGraph_degree_succ]
          calc ∑ x ∈ natRayGraph.neighborFinset n, weightedGradNormSq natRayGraph μ ω (δ n) x
              ≤ ∑ _x ∈ natRayGraph.neighborFinset n, (1 / 2 : ℝ) := by
                refine Finset.sum_le_sum fun x hx ↦ ?_
                have hxn : x ≠ n := fun h0 ↦ hn_mem (h0 ▸ hx)
                simpa [hxn] using hgrad_pt x
            _ = ((natRayGraph.neighborFinset n).card : ℝ) * (1 / 2) := by simp
            _ ≤ 2 * (1 / 2) := by gcongr; exact_mod_cast hcard
            _ = 1 := by norm_num
        linarith
      · intro x hxS
        have hxn : x ≠ n := fun h0 ↦ hxS (h0 ▸ Finset.mem_insert_self _ _)
        have hx_nb : x ∉ natRayGraph.neighborFinset n := fun hm ↦
          hxS (Finset.mem_insert_of_mem hm)
        rw [weightedGradNormSq_def, weightedGradInner_def]
        have hsum0 : ∑ y ∈ natRayGraph.neighborFinset x,
            ω x y * (δ n y - δ n x) * (δ n y - δ n x) = 0 := Finset.sum_eq_zero fun y hy ↦ by
          have hyn : y ≠ n := fun h0 ↦ hx_nb ((natRayGraph.mem_neighborFinset n x).mpr
            (h0 ▸ ((natRayGraph.mem_neighborFinset x y).mp hy).symm))
          simp [δ, Finsupp.single_eq_of_ne hxn, Finsupp.single_eq_of_ne hyn]
        rw [hsum0, mul_zero, mul_zero]
    linarith [hpot, hgrad]
  let u : ℕ → WeightedGraphH1 natRayGraph μ hμ ω W hW := fun n ↦ (‖δ n‖)⁻¹ • δ n
  have hu_bdd : ∀ n : ℕ, ‖u n‖ ≤ 1 := fun n ↦ by
    have hpos : 0 < ‖δ n‖ := lt_of_lt_of_le zero_lt_one (hδ_ge n)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
  obtain ⟨m, n, hmn, hlt⟩ := hcomp.exists_dist_lt_of_norm_le hu_bdd
    (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2 / 3))
  have hdist_ge : Real.sqrt (2 / 3) ≤ Dist.dist (J (u m)) (J (u n)) := by
    rw [_root_.dist_eq_norm]
    have hsq : 2 / 3 ≤ ‖J (u m) - J (u n)‖ ^ 2 := by
      have heq : J (u m) - J (u n) = J (u m - u n) := (map_sub J _ _).symm
      rw [heq, graphLp_norm_sq_eq_tsum]
      have hs : Summable (fun x : ℕ ↦ μ x * (J (u m - u n) x) ^ 2) :=
        (graphLp_summable_rpow (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (J (u m - u n))).congr fun x ↦ by
          simp only [ENNReal.toReal_ofNat, Real.rpow_two, sq_abs]
      have hsub := hs.sum_le_tsum ({m, n} : Finset ℕ) (fun x _ ↦ by
        simp only [μ]; exact mul_nonneg zero_le_one (sq_nonneg _))
      have hsum2 : ∑ x ∈ ({m, n} : Finset ℕ), μ x * (J (u m - u n) x) ^ 2 =
          (‖δ m‖ ^ 2)⁻¹ + (‖δ n‖ ^ 2)⁻¹ := by
        rw [Finset.sum_pair hmn.ne]
        have hm_val : J (u m - u n) m = (‖δ m‖)⁻¹ := by
          simp [J, u, δ, Finsupp.single_eq_of_ne hmn.ne]
        have hn_val : J (u m - u n) n = -(‖δ n‖)⁻¹ := by
          simp [J, u, δ, Finsupp.single_eq_of_ne hmn.ne']
        rw [hm_val, hn_val]
        simp [μ, inv_pow]
      have hm_pos : 0 < ‖δ m‖ ^ 2 := sq_pos_of_pos (lt_of_lt_of_le zero_lt_one (hδ_ge m))
      have hn_pos : 0 < ‖δ n‖ ^ 2 := sq_pos_of_pos (lt_of_lt_of_le zero_lt_one (hδ_ge n))
      have hge1 : 1 / 3 ≤ (‖δ m‖ ^ 2)⁻¹ := by
        rw [one_div]
        exact inv_anti₀ hm_pos (hδ_le m)
      have hge2 : 1 / 3 ≤ (‖δ n‖ ^ 2)⁻¹ := by
        rw [one_div]
        exact inv_anti₀ hn_pos (hδ_le n)
      linarith [hsub, hsum2, hge1, hge2]
    exact Real.sqrt_le_iff.mpr ⟨norm_nonneg _, hsq⟩
  exact absurd (show Dist.dist (J (u m)) (J (u n)) < Real.sqrt (2 / 3) from hlt)
    hdist_ge.not_gt

end Witnesses

end PaperLib.SimpleGraph
