/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.WeightedGraph.Metric
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Intrinsic Pseudo-Metrics and Cut-Off Functions on Weighted Graphs

This module develops intrinsic pseudo-metrics, jump sizes, distance balls, combinatorial
interiors, discrete gradient norms, and Lipschitz cut-off functions on locally finite weighted
graphs following Keller–Lenz–Wojciechowski.

## Main declarations

- `SimpleGraph.IsPseudoMetric`, `SimpleGraph.isPseudoMetric_dist`,
  `SimpleGraph.isPseudoMetric_weightedDist`, `SimpleGraph.isPseudoMetric_combDist`: real-valued
  pseudo-metrics and bridges from `PseudoMetricSpace`, weighted walk distances, and combinatorial
  graph distances.
- `SimpleGraph.IsIntrinsicPseudoMetric`, `SimpleGraph.weightedVertexDeg`,
  `SimpleGraph.isIntrinsicPseudoMetric_combDist`: intrinsic pseudo-metrics on locally finite
  weighted graphs `(G, m, b)` and the normalizing-measure combinatorial metric.
- `SimpleGraph.intrinsicEdgeWeight`, `SimpleGraph.intrinsicWalkMetric`,
  `SimpleGraph.isPosEdgeWeight_intrinsicEdgeWeight`,
  `SimpleGraph.isIntrinsicPseudoMetric_intrinsicWalkMetric`: canonical intrinsic walk metric with
  prescribed jump-size cap `S > 0`.
- `SimpleGraph.HasJumpSizeLe`, `SimpleGraph.jumpSize`, `SimpleGraph.intrinsicBall`,
  `SimpleGraph.pseudoSetDist`, `SimpleGraph.intrinsicBallSet`, `SimpleGraph.combInterior`,
  `SimpleGraph.intrinsicBall_sub_subset_combInterior`: jump size, closed distance balls around
  vertices and sets, combinatorial interior, and ball-interior inclusions.
- `SimpleGraph.weightedGradSq`, `SimpleGraph.weightedGradNorm`,
  `SimpleGraph.weightedGradSq_le_of_lipschitz`, `SimpleGraph.intrinsicCutoff`,
  `SimpleGraph.weightedGradSq_intrinsicCutoff_le`,
  `SimpleGraph.support_intrinsicCutoff_ball_subset_combInterior`: discrete gradient norm and
  intrinsic Lipschitz cut-off functions with support inside the combinatorial interior of balls.
- Concrete positive and negative witnesses on `SimpleGraph.natRayGraph`.

## References

- M. Keller, D. Lenz, R. K. Wojciechowski, *Graphs and Discrete Dirichlet Spaces*, Grundlehren
  der mathematischen Wissenschaften 358, Springer, 2021.
-/

public section

namespace SimpleGraph

section PseudoMetrics
variable {V : Type*}

/-- A real-valued function `ρ : V → V → ℝ` is a pseudo-metric on `V` if it vanishes on the
diagonal, is nonnegative and symmetric, and satisfies the triangle inequality. -/
def IsPseudoMetric (ρ : V → V → ℝ) : Prop :=
  (∀ x, ρ x x = 0) ∧ (∀ x y, 0 ≤ ρ x y) ∧ (∀ x y, ρ x y = ρ y x) ∧
    (∀ x y z, ρ x z ≤ ρ x y + ρ y z)

lemma isPseudoMetric_def (ρ : V → V → ℝ) :
    IsPseudoMetric ρ = ((∀ x, ρ x x = 0) ∧ (∀ x y, 0 ≤ ρ x y) ∧ (∀ x y, ρ x y = ρ y x) ∧
      (∀ x y z, ρ x z ≤ ρ x y + ρ y z)) := by rfl

@[simp]
lemma isPseudoMetric_iff (ρ : V → V → ℝ) :
    IsPseudoMetric ρ ↔ (∀ x, ρ x x = 0) ∧ (∀ x y, 0 ≤ ρ x y) ∧ (∀ x y, ρ x y = ρ y x) ∧
      (∀ x y z, ρ x z ≤ ρ x y + ρ y z) := Iff.rfl

section Projections
variable {ρ : V → V → ℝ}
lemma IsPseudoMetric.self (hρ : IsPseudoMetric ρ) (x : V) : ρ x x = 0 := hρ.1 x

lemma IsPseudoMetric.nonneg (hρ : IsPseudoMetric ρ) (x y : V) : 0 ≤ ρ x y := hρ.2.1 x y

lemma IsPseudoMetric.symm (hρ : IsPseudoMetric ρ) (x y : V) : ρ x y = ρ y x := hρ.2.2.1 x y

lemma IsPseudoMetric.triangle (hρ : IsPseudoMetric ρ) (x y z : V) :
    ρ x z ≤ ρ x y + ρ y z := hρ.2.2.2 x y z

lemma IsPseudoMetric.abs_sub_le (hρ : IsPseudoMetric ρ) (x y z : V) :
    |ρ x z - ρ y z| ≤ ρ x y := by
  rw [abs_sub_le_iff]
  have h := hρ.triangle y x z
  rw [hρ.symm y x] at h
  exact ⟨by linarith [hρ.triangle x y z], by linarith⟩

lemma IsPseudoMetric.abs_sub_le_right (hρ : IsPseudoMetric ρ) (z x y : V) :
    |ρ z x - ρ z y| ≤ ρ x y := by
  rw [hρ.symm z x, hρ.symm z y]; exact hρ.abs_sub_le x y z
end Projections

/-- The distance function of any `PseudoMetricSpace` satisfies `SimpleGraph.IsPseudoMetric`. -/
theorem isPseudoMetric_dist [PseudoMetricSpace V] : IsPseudoMetric (Dist.dist : V → V → ℝ) :=
  ⟨_root_.dist_self, fun _ _ ↦ dist_nonneg, _root_.dist_comm, dist_triangle⟩

/-- Any nonnegative symmetric edge weight on a connected graph induces a pseudo-metric via
`SimpleGraph.weightedDist`. -/
theorem isPseudoMetric_weightedDist {G : SimpleGraph V} (hG : G.Connected) {w : V → V → ℝ}
    (hw : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y) (hsymm : ∀ x y, w x y = w y x) :
    IsPseudoMetric (G.weightedDist w) :=
  ⟨weightedDist_self hw, weightedDist_nonneg hw, weightedDist_symm hsymm,
    weightedDist_triangle hG hw⟩

/-- The real-valued combinatorial graph distance on a connected graph is a pseudo-metric. -/
theorem isPseudoMetric_combDist {G : SimpleGraph V} (hG : G.Connected) :
    IsPseudoMetric (fun x y ↦ (G.dist x y : ℝ)) := by
  refine ⟨fun x ↦ by simp, fun x y ↦ Nat.cast_nonneg _,
    fun x y ↦ by dsimp only; rw [G.dist_comm], fun x y z ↦ ?_⟩
  dsimp only
  exact_mod_cast hG.dist_triangle (u := x) (v := y) (w := z)

end PseudoMetrics

section IntrinsicMetrics
variable {V : Type*}

section Defs
variable (G : SimpleGraph V) [G.LocallyFinite] (m : V → ℝ) (b : V → V → ℝ)

/-- A pseudo-metric `ρ` on a locally finite weighted graph `(G, m, b)` is *intrinsic* if
`∑ y ∈ G.neighborFinset x, b x y * (ρ x y) ^ 2 ≤ m x` at every vertex `x : V`. -/
def IsIntrinsicPseudoMetric (ρ : V → V → ℝ) : Prop :=
  IsPseudoMetric ρ ∧ ∀ x : V, ∑ y ∈ G.neighborFinset x, b x y * (ρ x y) ^ 2 ≤ m x

lemma isIntrinsicPseudoMetric_def (ρ : V → V → ℝ) :
    G.IsIntrinsicPseudoMetric m b ρ =
      (IsPseudoMetric ρ ∧ ∀ x : V, ∑ y ∈ G.neighborFinset x, b x y * (ρ x y) ^ 2 ≤ m x) := by rfl

@[simp]
lemma isIntrinsicPseudoMetric_iff (ρ : V → V → ℝ) :
    G.IsIntrinsicPseudoMetric m b ρ ↔
      IsPseudoMetric ρ ∧ ∀ x : V, ∑ y ∈ G.neighborFinset x, b x y * (ρ x y) ^ 2 ≤ m x := Iff.rfl

/-- The normalized weighted vertex degree `(1 / m x) * ∑ y ∈ G.neighborFinset x, b x y` at `x`. -/
noncomputable def weightedVertexDeg (x : V) : ℝ :=
  (1 / m x) * ∑ y ∈ G.neighborFinset x, b x y

lemma weightedVertexDeg_def (x : V) :
    G.weightedVertexDeg m b x = (1 / m x) * ∑ y ∈ G.neighborFinset x, b x y := by rfl

/-- Canonical intrinsic edge weight `min (√(min (Deg x)⁻¹ (Deg y)⁻¹)) S` capped at `S`. -/
noncomputable def intrinsicEdgeWeight (S : ℝ) (x y : V) : ℝ :=
  min (Real.sqrt (min (G.weightedVertexDeg m b x)⁻¹ (G.weightedVertexDeg m b y)⁻¹)) S

lemma intrinsicEdgeWeight_def (S : ℝ) (x y : V) :
    G.intrinsicEdgeWeight m b S x y =
      min (Real.sqrt (min (G.weightedVertexDeg m b x)⁻¹ (G.weightedVertexDeg m b y)⁻¹)) S := by rfl

lemma intrinsicEdgeWeight_symm (S : ℝ) (x y : V) :
    G.intrinsicEdgeWeight m b S x y = G.intrinsicEdgeWeight m b S y x := by
  simp [intrinsicEdgeWeight_def, min_comm]

lemma intrinsicEdgeWeight_nonneg {S : ℝ} (hS : 0 ≤ S) (x y : V) :
    0 ≤ G.intrinsicEdgeWeight m b S x y := by
  rw [intrinsicEdgeWeight_def]; exact le_min (Real.sqrt_nonneg _) hS

lemma intrinsicEdgeWeight_le (S : ℝ) (x y : V) : G.intrinsicEdgeWeight m b S x y ≤ S := by
  rw [intrinsicEdgeWeight_def]; exact min_le_right _ _

/-- The canonical intrinsic walk metric induced by `SimpleGraph.intrinsicEdgeWeight`. -/
noncomputable def intrinsicWalkMetric (S : ℝ) : V → V → ℝ :=
  G.weightedDist (G.intrinsicEdgeWeight m b S)

lemma intrinsicWalkMetric_def (S : ℝ) :
    G.intrinsicWalkMetric m b S = G.weightedDist (G.intrinsicEdgeWeight m b S) := by rfl

@[simp]
lemma intrinsicWalkMetric_apply (S : ℝ) (u v : V) :
    G.intrinsicWalkMetric m b S u v = G.weightedDist (G.intrinsicEdgeWeight m b S) u v := by rfl
end Defs

section API
variable {G : SimpleGraph V} [G.LocallyFinite] {m : V → ℝ} {b : V → V → ℝ} {ρ : V → V → ℝ}

lemma IsIntrinsicPseudoMetric.isPseudoMetric (hρ : G.IsIntrinsicPseudoMetric m b ρ) :
    IsPseudoMetric ρ := hρ.1

lemma IsIntrinsicPseudoMetric.sum_sq_le (hρ : G.IsIntrinsicPseudoMetric m b ρ) (x : V) :
    ∑ y ∈ G.neighborFinset x, b x y * (ρ x y) ^ 2 ≤ m x := hρ.2 x

lemma weightedVertexDeg_nonneg {x : V} (hm : 0 ≤ m x) (hb : ∀ y, G.Adj x y → 0 ≤ b x y) :
    0 ≤ G.weightedVertexDeg m b x := by
  rw [weightedVertexDeg_def]
  exact mul_nonneg (one_div_nonneg.mpr hm)
    (Finset.sum_nonneg fun y hy ↦ hb y ((G.mem_neighborFinset x y).mp hy))

lemma weightedVertexDeg_pos {x : V} (hm : 0 < m x) (hb : ∀ y, G.Adj x y → 0 < b x y)
    (hdeg : ∃ y, G.Adj x y) : 0 < G.weightedVertexDeg m b x := by
  rw [weightedVertexDeg_def]
  rcases hdeg with ⟨y₀, hy₀⟩
  exact mul_pos (one_div_pos.mpr hm) (Finset.sum_pos
    (fun y hy ↦ hb y ((G.mem_neighborFinset x y).mp hy))
    ⟨y₀, (G.mem_neighborFinset x y₀).mpr hy₀⟩)

/-- Under the normalizing measure `m x = ∑ y ∈ G.neighborFinset x, b x y > 0`, the weighted vertex
degree equals `1`. -/
lemma weightedVertexDeg_eq_one_of_eq_deg {x : V}
    (hm : m x = ∑ y ∈ G.neighborFinset x, b x y) (hpos : 0 < m x) :
    G.weightedVertexDeg m b x = 1 := by
  rw [weightedVertexDeg_def, ← hm, one_div, inv_mul_cancel₀ hpos.ne']

/-- On a connected locally finite graph, the combinatorial distance is an intrinsic pseudo-metric
whenever `∑ y ∈ G.neighborFinset x, b x y ≤ m x` at every vertex. -/
theorem isIntrinsicPseudoMetric_combDist (hG : G.Connected)
    (hm : ∀ x : V, ∑ y ∈ G.neighborFinset x, b x y ≤ m x) :
    G.IsIntrinsicPseudoMetric m b (fun x y ↦ (G.dist x y : ℝ)) := by
  refine ⟨isPseudoMetric_combDist hG, fun x ↦ ?_⟩
  have hsum :
      ∑ y ∈ G.neighborFinset x, b x y * (G.dist x y : ℝ) ^ 2 =
        ∑ y ∈ G.neighborFinset x, b x y :=
    Finset.sum_congr rfl fun y hy ↦ by
      simp [G.dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset x y).mp hy)]
  rw [hsum]; exact hm x

/-- When `S > 0`, `m > 0`, and `b > 0` on every edge, `SimpleGraph.intrinsicEdgeWeight` is a
positive symmetric edge weight on `G`. -/
theorem isPosEdgeWeight_intrinsicEdgeWeight {S : ℝ} (hS : 0 < S) (hm : ∀ x, 0 < m x)
    (hb : ∀ ⦃x y : V⦄, G.Adj x y → 0 < b x y) :
    G.IsPosEdgeWeight (G.intrinsicEdgeWeight m b S) := by
  refine ⟨fun x y hadj ↦ ?_, intrinsicEdgeWeight_symm G m b S⟩
  rw [intrinsicEdgeWeight_def]
  exact lt_min (Real.sqrt_pos.mpr (lt_min
    (inv_pos.mpr (weightedVertexDeg_pos (hm x) (fun _ h ↦ hb h) ⟨y, hadj⟩))
    (inv_pos.mpr (weightedVertexDeg_pos (hm y) (fun _ h ↦ hb h) ⟨x, hadj.symm⟩)))) hS

/-- On any connected locally finite graph with `S > 0`, positive vertex measure `m > 0`, and
positive edge weights `b > 0` on edges, `SimpleGraph.intrinsicWalkMetric G m b S` is an intrinsic
pseudo-metric. -/
theorem isIntrinsicPseudoMetric_intrinsicWalkMetric (hG : G.Connected) {S : ℝ} (hS : 0 < S)
    (hm : ∀ x, 0 < m x) (hb : ∀ ⦃x y : V⦄, G.Adj x y → 0 < b x y) :
    G.IsIntrinsicPseudoMetric m b (G.intrinsicWalkMetric m b S) := by
  have hw_nonneg : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ G.intrinsicEdgeWeight m b S x y :=
    fun x y _ ↦ intrinsicEdgeWeight_nonneg G m b hS.le x y
  refine ⟨isPseudoMetric_weightedDist hG hw_nonneg (intrinsicEdgeWeight_symm G m b S),
    fun x ↦ ?_⟩
  by_cases hne : (G.neighborFinset x).Nonempty
  · have hdeg_pos : 0 < G.weightedVertexDeg m b x := by
      rcases hne with ⟨y₀, hy₀⟩
      exact weightedVertexDeg_pos (hm x) (fun _ h ↦ hb h)
        ⟨y₀, (G.mem_neighborFinset x y₀).mp hy₀⟩
    have hstep :
        ∑ y ∈ G.neighborFinset x, b x y * (G.intrinsicWalkMetric m b S x y) ^ 2 ≤
          ∑ y ∈ G.neighborFinset x, b x y * (G.weightedVertexDeg m b x)⁻¹ := by
      refine Finset.sum_le_sum fun y hy ↦ ?_
      have hadj : G.Adj x y := (G.mem_neighborFinset x y).mp hy
      have hwy_pos := weightedVertexDeg_pos (hm y) (fun _ h ↦ hb h) ⟨x, hadj.symm⟩
      have hw_sq : (G.intrinsicEdgeWeight m b S x y) ^ 2 ≤ (G.weightedVertexDeg m b x)⁻¹ :=
        calc
          (G.intrinsicEdgeWeight m b S x y) ^ 2
            ≤ (Real.sqrt (min (G.weightedVertexDeg m b x)⁻¹
                (G.weightedVertexDeg m b y)⁻¹)) ^ 2 :=
              pow_le_pow_left₀ (intrinsicEdgeWeight_nonneg G m b hS.le x y) (min_le_left _ _) 2
          _ = min (G.weightedVertexDeg m b x)⁻¹ (G.weightedVertexDeg m b y)⁻¹ :=
              Real.sq_sqrt (le_min (inv_nonneg.mpr hdeg_pos.le) (inv_nonneg.mpr hwy_pos.le))
          _ ≤ (G.weightedVertexDeg m b x)⁻¹ := min_le_left _ _
      exact mul_le_mul_of_nonneg_left
        ((pow_le_pow_left₀ (weightedDist_nonneg hw_nonneg x y)
          (weightedDist_adj_le hw_nonneg hadj) 2).trans hw_sq) (hb hadj).le
    have hsum_pos : 0 < ∑ y ∈ G.neighborFinset x, b x y :=
      Finset.sum_pos (fun y hy ↦ hb ((G.mem_neighborFinset x y).mp hy)) hne
    have heq : ∑ y ∈ G.neighborFinset x, b x y * (G.weightedVertexDeg m b x)⁻¹ = m x := by
      rw [← Finset.sum_mul, weightedVertexDeg_def, one_div, mul_inv, inv_inv]
      field_simp [hsum_pos.ne', (hm x).ne']
    exact hstep.trans_eq heq
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    exact (hm x).le
end API

end IntrinsicMetrics

section JumpSizeAndBalls
variable {V : Type*}

/-- A function `ρ : V → V → ℝ` has jump size at most `S` on `G` if `ρ x y ≤ S` on every edge. -/
def HasJumpSizeLe (G : SimpleGraph V) (ρ : V → V → ℝ) (S : ℝ) : Prop :=
  ∀ x y, G.Adj x y → ρ x y ≤ S

lemma hasJumpSizeLe_def (G : SimpleGraph V) (ρ : V → V → ℝ) (S : ℝ) :
    G.HasJumpSizeLe ρ S = ∀ x y, G.Adj x y → ρ x y ≤ S := by rfl

@[simp]
lemma hasJumpSizeLe_iff (G : SimpleGraph V) (ρ : V → V → ℝ) (S : ℝ) :
    G.HasJumpSizeLe ρ S ↔ ∀ x y, G.Adj x y → ρ x y ≤ S := Iff.rfl

/-- The jump size `sSup {ρ x y | G.Adj x y}` of `ρ` on `G`. -/
noncomputable def jumpSize (G : SimpleGraph V) (ρ : V → V → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x y, G.Adj x y ∧ ρ x y = r}

lemma jumpSize_def (G : SimpleGraph V) (ρ : V → V → ℝ) :
    G.jumpSize ρ = sSup {r : ℝ | ∃ x y, G.Adj x y ∧ ρ x y = r} := by rfl

section JumpAPI
variable {G : SimpleGraph V} {ρ : V → V → ℝ}

lemma HasJumpSizeLe.le_of_adj {S : ℝ} (h : G.HasJumpSizeLe ρ S) {x y : V} (hadj : G.Adj x y) :
    ρ x y ≤ S := h x y hadj

lemma HasJumpSizeLe.mono {S₁ S₂ : ℝ} (h : G.HasJumpSizeLe ρ S₁) (hS : S₁ ≤ S₂) :
    G.HasJumpSizeLe ρ S₂ := fun _ _ hadj ↦ (h.le_of_adj hadj).trans hS

/-- The combinatorial distance has jump size at most `1`. -/
theorem hasJumpSizeLe_combDist (G : SimpleGraph V) :
    G.HasJumpSizeLe (fun x y ↦ (G.dist x y : ℝ)) 1 := by
  intro x y hadj; dsimp only; rw [G.dist_eq_one_iff_adj.mpr hadj]; norm_num

/-- The canonical intrinsic walk metric with cap `S ≥ 0` has jump size at most `S`. -/
theorem hasJumpSizeLe_intrinsicWalkMetric (G : SimpleGraph V) [G.LocallyFinite]
    (m : V → ℝ) (b : V → V → ℝ) {S : ℝ} (hS : 0 ≤ S) :
    G.HasJumpSizeLe (G.intrinsicWalkMetric m b S) S := fun x y hadj ↦
  (weightedDist_adj_le (fun u v _ ↦ intrinsicEdgeWeight_nonneg G m b hS u v) hadj).trans
    (intrinsicEdgeWeight_le G m b S x y)

theorem le_jumpSize (hbdd : BddAbove {r : ℝ | ∃ x y, G.Adj x y ∧ ρ x y = r})
    {x y : V} (hadj : G.Adj x y) : ρ x y ≤ G.jumpSize ρ := le_csSup hbdd ⟨x, y, hadj, rfl⟩

theorem jumpSize_le {S : ℝ} (hne : ∃ x y, G.Adj x y) (hS : G.HasJumpSizeLe ρ S) :
    G.jumpSize ρ ≤ S := by
  rcases hne with ⟨x₀, y₀, hadj₀⟩
  rw [jumpSize_def]
  exact csSup_le ⟨ρ x₀ y₀, x₀, y₀, hadj₀, rfl⟩ fun _ ⟨_, _, hadj, h⟩ ↦ h ▸ hS.le_of_adj hadj

theorem hasJumpSizeLe_jumpSize (hbdd : BddAbove {r : ℝ | ∃ x y, G.Adj x y ∧ ρ x y = r}) :
    G.HasJumpSizeLe ρ (G.jumpSize ρ) := fun _ _ hadj ↦ le_jumpSize hbdd hadj

theorem jumpSize_pos (hbdd : BddAbove {r : ℝ | ∃ x y, G.Adj x y ∧ ρ x y = r})
    (h : ∃ x y, G.Adj x y ∧ 0 < ρ x y) : 0 < G.jumpSize ρ := by
  rcases h with ⟨x, y, hadj, hpos⟩; exact hpos.trans_le (le_jumpSize hbdd hadj)

/-- On any graph containing at least one edge, the combinatorial distance has jump size `1`. -/
theorem jumpSize_combDist_eq_one (h : ∃ x y, G.Adj x y) :
    G.jumpSize (fun x y ↦ (G.dist x y : ℝ)) = 1 := by
  have hbdd : BddAbove {r : ℝ | ∃ x y, G.Adj x y ∧ (G.dist x y : ℝ) = r} :=
    ⟨1, by rintro r ⟨x, y, hadj, rfl⟩; exact hasJumpSizeLe_combDist G x y hadj⟩
  refine le_antisymm (jumpSize_le h (hasJumpSizeLe_combDist G)) ?_
  rcases h with ⟨x, y, hadj⟩
  have hd : (G.dist x y : ℝ) = 1 := by simp [G.dist_eq_one_iff_adj.mpr hadj]
  exact hd ▸ le_jumpSize hbdd hadj
end JumpAPI

/-- The closed `ρ`-ball `{y : V | ρ x y ≤ R}` of radius `R` centered at `x`. -/
def intrinsicBall (ρ : V → V → ℝ) (x : V) (R : ℝ) : Set V := {y : V | ρ x y ≤ R}

lemma intrinsicBall_def (ρ : V → V → ℝ) (x : V) (R : ℝ) :
    intrinsicBall ρ x R = {y : V | ρ x y ≤ R} := by rfl

@[simp, grind =]
lemma mem_intrinsicBall_iff {ρ : V → V → ℝ} {x y : V} {R : ℝ} :
    y ∈ intrinsicBall ρ x R ↔ ρ x y ≤ R := Iff.rfl

/-- Distance from a vertex `x` to a subset `A : Set V` with respect to `ρ`, defined as
`sInf (ρ x '' A)` when `A` is nonempty and `0` when `A = ∅`. -/
noncomputable def pseudoSetDist (ρ : V → V → ℝ) (A : Set V) (x : V) : ℝ := by
  classical exact if A.Nonempty then sInf (ρ x '' A) else 0

lemma pseudoSetDist_def (ρ : V → V → ℝ) (A : Set V) (x : V) :
    pseudoSetDist ρ A x = by classical exact if A.Nonempty then sInf (ρ x '' A) else 0 := by rfl

/-- The closed `R`-neighborhood of a subset `A : Set V` with respect to `ρ`; empty when `A = ∅`. -/
def intrinsicBallSet (ρ : V → V → ℝ) (A : Set V) (R : ℝ) : Set V :=
  {x : V | A.Nonempty ∧ pseudoSetDist ρ A x ≤ R}

lemma intrinsicBallSet_def (ρ : V → V → ℝ) (A : Set V) (R : ℝ) :
    intrinsicBallSet ρ A R = {x : V | A.Nonempty ∧ pseudoSetDist ρ A x ≤ R} := by rfl

@[simp, grind =]
lemma mem_intrinsicBallSet_iff {ρ : V → V → ℝ} {A : Set V} {R : ℝ} {x : V} :
    x ∈ intrinsicBallSet ρ A R ↔ A.Nonempty ∧ pseudoSetDist ρ A x ≤ R := Iff.rfl

/-- The combinatorial interior of a subset `A : Set V`: vertices in `A` whose neighbors all lie
in `A`. -/
def combInterior (G : SimpleGraph V) (A : Set V) : Set V := {x ∈ A | ∀ y, G.Adj x y → y ∈ A}

lemma combInterior_def (G : SimpleGraph V) (A : Set V) :
    G.combInterior A = {x ∈ A | ∀ y, G.Adj x y → y ∈ A} := by rfl

@[simp, grind =]
lemma mem_combInterior_iff {G : SimpleGraph V} {A : Set V} {x : V} :
    x ∈ G.combInterior A ↔ x ∈ A ∧ ∀ y, G.Adj x y → y ∈ A := Iff.rfl

section BallAndInteriorAPI
variable {ρ : V → V → ℝ}

lemma self_mem_intrinsicBall (hρ : IsPseudoMetric ρ) (x : V) {R : ℝ} (hR : 0 ≤ R) :
    x ∈ intrinsicBall ρ x R := by rw [mem_intrinsicBall_iff, hρ.self]; exact hR

lemma intrinsicBall_nonempty_of_nonneg (hρ : IsPseudoMetric ρ) (x : V) {R : ℝ} (hR : 0 ≤ R) :
    (intrinsicBall ρ x R).Nonempty := ⟨x, self_mem_intrinsicBall hρ x hR⟩

lemma intrinsicBall_mono (x : V) {R₁ R₂ : ℝ} (h : R₁ ≤ R₂) :
    intrinsicBall ρ x R₁ ⊆ intrinsicBall ρ x R₂ := fun _ hy ↦ le_trans hy h

lemma intrinsicBall_eq_empty_of_neg (hρ : IsPseudoMetric ρ) (x : V) {R : ℝ} (hR : R < 0) :
    intrinsicBall ρ x R = ∅ := by
  ext y
  simp only [mem_intrinsicBall_iff, Set.mem_empty_iff_false, iff_false, not_le]
  exact hR.trans_le (hρ.nonneg x y)

lemma pseudoSetDist_of_nonempty {A : Set V} (hA : A.Nonempty) (x : V) :
    pseudoSetDist ρ A x = sInf (ρ x '' A) := by classical simp [pseudoSetDist_def, hA]

@[simp]
lemma pseudoSetDist_empty (ρ : V → V → ℝ) (x : V) : pseudoSetDist ρ ∅ x = 0 := by
  classical simp [pseudoSetDist_def]

@[simp]
lemma pseudoSetDist_singleton (ρ : V → V → ℝ) (a x : V) : pseudoSetDist ρ {a} x = ρ x a := by
  rw [pseudoSetDist_of_nonempty (Set.singleton_nonempty a), Set.image_singleton, csInf_singleton]

theorem pseudoSetDist_nonneg (hρ : IsPseudoMetric ρ) (A : Set V) (x : V) :
    0 ≤ pseudoSetDist ρ A x := by
  by_cases hA : A.Nonempty
  · rw [pseudoSetDist_of_nonempty hA]
    exact Real.sInf_nonneg fun _ ⟨a, _, ha⟩ ↦ ha ▸ hρ.nonneg x a
  · rw [Set.not_nonempty_iff_eq_empty.mp hA, pseudoSetDist_empty]

theorem pseudoSetDist_le_of_mem (hρ : IsPseudoMetric ρ) {A : Set V} {a : V} (ha : a ∈ A) (x : V) :
    pseudoSetDist ρ A x ≤ ρ x a := by
  rw [pseudoSetDist_of_nonempty ⟨a, ha⟩]
  exact csInf_le ⟨0, fun _ ⟨b, _, hb⟩ ↦ hb ▸ hρ.nonneg x b⟩ ⟨a, ha, rfl⟩

theorem pseudoSetDist_eq_zero_of_mem (hρ : IsPseudoMetric ρ) {A : Set V} {x : V} (hx : x ∈ A) :
    pseudoSetDist ρ A x = 0 :=
  le_antisymm ((pseudoSetDist_le_of_mem hρ hx x).trans_eq (hρ.self x)) (pseudoSetDist_nonneg hρ A x)

private lemma pseudoSetDist_sub_le (hρ : IsPseudoMetric ρ) {A : Set V} (hA : A.Nonempty) (x y : V) :
    pseudoSetDist ρ A x - pseudoSetDist ρ A y ≤ ρ x y := by
  suffices h : pseudoSetDist ρ A x - ρ x y ≤ pseudoSetDist ρ A y by linarith
  rw [pseudoSetDist_of_nonempty hA y]
  refine le_csInf (hA.image (ρ y)) fun _ ⟨a, ha, h⟩ ↦ ?_
  subst h; linarith [pseudoSetDist_le_of_mem hρ ha x, hρ.triangle x y a]

/-- The distance to a nonempty set `A` is `1`-Lipschitz with respect to any pseudo-metric `ρ`. -/
theorem abs_pseudoSetDist_sub_le (hρ : IsPseudoMetric ρ) {A : Set V} (hA : A.Nonempty) (x y : V) :
    |pseudoSetDist ρ A x - pseudoSetDist ρ A y| ≤ ρ x y := by
  rw [abs_sub_le_iff]
  refine ⟨pseudoSetDist_sub_le hρ hA x y, ?_⟩
  rw [hρ.symm x y]; exact pseudoSetDist_sub_le hρ hA y x

@[simp]
lemma intrinsicBallSet_empty (ρ : V → V → ℝ) (R : ℝ) : intrinsicBallSet ρ ∅ R = ∅ := by ext x; simp

theorem intrinsicBallSet_singleton (hρ : IsPseudoMetric ρ) (x : V) (R : ℝ) :
    intrinsicBallSet ρ {x} R = intrinsicBall ρ x R := by ext y; simp [hρ.symm y x]

theorem subset_intrinsicBallSet (hρ : IsPseudoMetric ρ) (A : Set V) {R : ℝ} (hR : 0 ≤ R) :
    A ⊆ intrinsicBallSet ρ A R := fun x hx ↦
  ⟨⟨x, hx⟩, (pseudoSetDist_eq_zero_of_mem hρ hx).trans_le hR⟩

theorem intrinsicBallSet_mono_radius (A : Set V) {R₁ R₂ : ℝ} (h : R₁ ≤ R₂) :
    intrinsicBallSet ρ A R₁ ⊆ intrinsicBallSet ρ A R₂ := fun _ hx ↦ ⟨hx.1, hx.2.trans h⟩

/-- The `R₂`-neighborhood of the closed ball `B_x(R₁)` is contained in `B_x(R₁ + R₂)`. -/
theorem intrinsicBallSet_intrinsicBall_subset (hρ : IsPseudoMetric ρ) (x : V) (R₁ R₂ : ℝ) :
    intrinsicBallSet ρ (intrinsicBall ρ x R₁) R₂ ⊆ intrinsicBall ρ x (R₁ + R₂) := by
  rintro y ⟨hne, hle⟩
  rw [mem_intrinsicBall_iff]
  have hinf : ρ x y - R₁ ≤ pseudoSetDist ρ (intrinsicBall ρ x R₁) y := by
    rw [pseudoSetDist_of_nonempty hne]
    refine le_csInf (hne.image (ρ y)) fun _ ⟨a, ha, h⟩ ↦ ?_
    subst h
    have ha' : ρ x a ≤ R₁ := ha
    have htri := hρ.triangle x a y
    rw [hρ.symm a y] at htri
    linarith
  linarith

lemma combInterior_subset (G : SimpleGraph V) (A : Set V) : G.combInterior A ⊆ A :=
  fun _ hx ↦ hx.1

lemma combInterior_mono (G : SimpleGraph V) {A B : Set V} (h : A ⊆ B) :
    G.combInterior A ⊆ G.combInterior B := fun _ hx ↦ ⟨h hx.1, fun y hadj ↦ h (hx.2 y hadj)⟩

/-- If `ρ` is a pseudo-metric with jump size at most `S ≥ 0`, then `B_x(R - S)` lies inside the
combinatorial interior of `B_x(R)`. -/
theorem intrinsicBall_sub_subset_combInterior {G : SimpleGraph V} {S : ℝ}
    (hρ : IsPseudoMetric ρ) (hS : G.HasJumpSizeLe ρ S) (hS0 : 0 ≤ S) (x : V) (R : ℝ) :
    intrinsicBall ρ x (R - S) ⊆ G.combInterior (intrinsicBall ρ x R) := by
  intro y hy
  rw [mem_intrinsicBall_iff] at hy
  refine ⟨by rw [mem_intrinsicBall_iff]; linarith, fun z hadj ↦ ?_⟩
  rw [mem_intrinsicBall_iff]
  linarith [hρ.triangle x y z, hS.le_of_adj hadj]

/-- Set-neighborhood ball-interior inclusion: if `ρ` has jump size at most `S ≥ 0`, then
`B_A(R - S)` lies inside the combinatorial interior of `B_A(R)`. -/
theorem intrinsicBallSet_sub_subset_combInterior {G : SimpleGraph V} {S : ℝ}
    (hρ : IsPseudoMetric ρ) (hS : G.HasJumpSizeLe ρ S) (hS0 : 0 ≤ S) (A : Set V) (R : ℝ) :
    intrinsicBallSet ρ A (R - S) ⊆ G.combInterior (intrinsicBallSet ρ A R) := by
  rintro y ⟨hA, hle⟩
  refine ⟨⟨hA, by linarith⟩, fun z hadj ↦ ⟨hA, ?_⟩⟩
  have hdiff : pseudoSetDist ρ A z - pseudoSetDist ρ A y ≤ ρ z y :=
    (le_abs_self _).trans (abs_pseudoSetDist_sub_le hρ hA z y)
  rw [hρ.symm z y] at hdiff
  linarith [hS.le_of_adj hadj]
end BallAndInteriorAPI

end JumpSizeAndBalls

section GradientAndCutoff
variable {V : Type*}

section WeightedGradDefs
variable (G : SimpleGraph V) [G.LocallyFinite] (m : V → ℝ) (b : V → V → ℝ)

/-- The squared discrete gradient `(1 / m x) * ∑ y ∈ G.neighborFinset x, b x y * (f x - f y) ^ 2`
of a vertex function `f : V → ℝ` at `x : V`. -/
noncomputable def weightedGradSq (f : V → ℝ) (x : V) : ℝ :=
  (1 / m x) * ∑ y ∈ G.neighborFinset x, b x y * (f x - f y) ^ 2

lemma weightedGradSq_def (f : V → ℝ) (x : V) :
    G.weightedGradSq m b f x =
      (1 / m x) * ∑ y ∈ G.neighborFinset x, b x y * (f x - f y) ^ 2 := by rfl

/-- The discrete gradient norm `√(|∇f(x)|²)` of a vertex function `f : V → ℝ` at `x : V`. -/
noncomputable def weightedGradNorm (f : V → ℝ) (x : V) : ℝ :=
  Real.sqrt (G.weightedGradSq m b f x)

lemma weightedGradNorm_def (f : V → ℝ) (x : V) :
    G.weightedGradNorm m b f x = Real.sqrt (G.weightedGradSq m b f x) := by rfl

theorem weightedGradNorm_nonneg (f : V → ℝ) (x : V) : 0 ≤ G.weightedGradNorm m b f x :=
  Real.sqrt_nonneg _

@[simp]
lemma weightedGradSq_const (c : ℝ) (x : V) : G.weightedGradSq m b (fun _ ↦ c) x = 0 := by
  simp [weightedGradSq_def]

@[simp]
lemma weightedGradNorm_const (c : ℝ) (x : V) : G.weightedGradNorm m b (fun _ ↦ c) x = 0 := by
  simp [weightedGradNorm_def]

lemma weightedGradSq_smul (c : ℝ) (f : V → ℝ) (x : V) :
    G.weightedGradSq m b (c • f) x = c ^ 2 * G.weightedGradSq m b f x := by
  rw [weightedGradSq_def, weightedGradSq_def]
  have hsum :
      ∑ y ∈ G.neighborFinset x, b x y * (c * f x - c * f y) ^ 2 =
        c ^ 2 * ∑ y ∈ G.neighborFinset x, b x y * (f x - f y) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp only [Pi.smul_apply, smul_eq_mul]; rw [hsum]; ring

lemma weightedGradNorm_smul (c : ℝ) (f : V → ℝ) (x : V) :
    G.weightedGradNorm m b (c • f) x = |c| * G.weightedGradNorm m b f x := by
  rw [weightedGradNorm_def, weightedGradSq_smul, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq_eq_abs, ← weightedGradNorm_def]
end WeightedGradDefs

section WeightedGradAPI
variable {G : SimpleGraph V} [G.LocallyFinite] {m : V → ℝ} {b : V → V → ℝ}

theorem weightedGradSq_nonneg {f : V → ℝ} {x : V} (hm : 0 ≤ m x)
    (hb : ∀ y, G.Adj x y → 0 ≤ b x y) : 0 ≤ G.weightedGradSq m b f x := by
  rw [weightedGradSq_def]
  exact mul_nonneg (one_div_nonneg.mpr hm) (Finset.sum_nonneg fun y hy ↦
    mul_nonneg (hb y ((G.mem_neighborFinset x y).mp hy)) (sq_nonneg _))

theorem weightedGradNorm_sq {f : V → ℝ} {x : V} (hm : 0 ≤ m x)
    (hb : ∀ y, G.Adj x y → 0 ≤ b x y) :
    (G.weightedGradNorm m b f x) ^ 2 = G.weightedGradSq m b f x :=
  Real.sq_sqrt (weightedGradSq_nonneg hm hb)

/-- For an intrinsic pseudo-metric `ρ`, any function that is `L`-Lipschitz along edges incident to
`x` satisfies `|∇f(x)|² ≤ L²`. -/
theorem weightedGradSq_le_of_lipschitz {ρ : V → V → ℝ} (hρ : G.IsIntrinsicPseudoMetric m b ρ)
    {x : V} (hm : 0 < m x) (hb : ∀ y, G.Adj x y → 0 ≤ b x y) {f : V → ℝ} {L : ℝ}
    (hf : ∀ y, G.Adj x y → |f x - f y| ≤ L * ρ x y) : G.weightedGradSq m b f x ≤ L ^ 2 := by
  rw [weightedGradSq_def]
  have hsum :
      ∑ y ∈ G.neighborFinset x, b x y * (f x - f y) ^ 2 ≤
        L ^ 2 * ∑ y ∈ G.neighborFinset x, b x y * (ρ x y) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y hy ↦ ?_
    have hadj : G.Adj x y := (G.mem_neighborFinset x y).mp hy
    have hsq : (f x - f y) ^ 2 ≤ L ^ 2 * (ρ x y) ^ 2 := by
      simpa [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) (hf y hadj) 2
    calc b x y * (f x - f y) ^ 2 ≤ b x y * (L ^ 2 * (ρ x y) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (hb y hadj)
      _ = L ^ 2 * (b x y * (ρ x y) ^ 2) := by ring
  have hbound := hsum.trans (mul_le_mul_of_nonneg_left (hρ.sum_sq_le x) (sq_nonneg L))
  calc (1 / m x) * ∑ y ∈ G.neighborFinset x, b x y * (f x - f y) ^ 2
      ≤ (1 / m x) * (L ^ 2 * m x) := mul_le_mul_of_nonneg_left hbound (one_div_nonneg.mpr hm.le)
    _ = L ^ 2 := by field_simp [hm.ne']

/-- For an intrinsic pseudo-metric `ρ`, any function that is `L`-Lipschitz (`L ≥ 0`) along edges
incident to `x` satisfies `|∇f(x)| ≤ L`. -/
theorem weightedGradNorm_le_of_lipschitz {ρ : V → V → ℝ} (hρ : G.IsIntrinsicPseudoMetric m b ρ)
    {x : V} (hm : 0 < m x) (hb : ∀ y, G.Adj x y → 0 ≤ b x y) {f : V → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ y, G.Adj x y → |f x - f y| ≤ L * ρ x y) : G.weightedGradNorm m b f x ≤ L := by
  rw [weightedGradNorm_def]
  exact Real.sqrt_le_iff.mpr ⟨hL, weightedGradSq_le_of_lipschitz hρ hm hb hf⟩
end WeightedGradAPI

/-- The intrinsic cut-off function `max 0 (1 - pseudoSetDist ρ A x / R)` for nonempty `A` and `0`
when `A = ∅` (intended for `R > 0`). -/
noncomputable def intrinsicCutoff (ρ : V → V → ℝ) (A : Set V) (R : ℝ) (x : V) : ℝ := by
  classical exact if A.Nonempty then max 0 (1 - pseudoSetDist ρ A x / R) else 0

lemma intrinsicCutoff_def (ρ : V → V → ℝ) (A : Set V) (R : ℝ) (x : V) :
    intrinsicCutoff ρ A R x =
      by classical exact if A.Nonempty then max 0 (1 - pseudoSetDist ρ A x / R) else 0 := by rfl

@[simp]
lemma intrinsicCutoff_empty (ρ : V → V → ℝ) (R : ℝ) (x : V) :
    intrinsicCutoff ρ ∅ R x = 0 := by classical simp [intrinsicCutoff_def]

theorem intrinsicCutoff_nonneg (ρ : V → V → ℝ) (A : Set V) (R : ℝ) (x : V) :
    0 ≤ intrinsicCutoff ρ A R x := by
  by_cases hA : A.Nonempty
  · classical simp [intrinsicCutoff_def, hA]
  · rw [Set.not_nonempty_iff_eq_empty.mp hA, intrinsicCutoff_empty]

private lemma abs_max_zero_sub_le (u v : ℝ) : |max 0 u - max 0 v| ≤ |u - v| := by
  rcases le_total 0 u with hu | hu <;> rcases le_total 0 v with hv | hv
  · simp [max_eq_right hu, max_eq_right hv]
  · rw [max_eq_right hu, max_eq_left hv, sub_zero, abs_of_nonneg hu, abs_of_nonneg (by linarith)]
    linarith
  · rw [max_eq_left hu, max_eq_right hv, zero_sub, abs_neg, abs_of_nonneg hv,
      abs_of_nonpos (by linarith)]
    linarith
  · simp [max_eq_left hu, max_eq_left hv]

section CutoffAPI
variable {ρ : V → V → ℝ}

lemma intrinsicCutoff_of_nonempty {A : Set V} (hA : A.Nonempty) (R : ℝ) (x : V) :
    intrinsicCutoff ρ A R x = max 0 (1 - pseudoSetDist ρ A x / R) := by
  classical simp [intrinsicCutoff_def, hA]

theorem intrinsicCutoff_le_one (hρ : IsPseudoMetric ρ) (A : Set V) {R : ℝ} (hR : 0 < R) (x : V) :
    intrinsicCutoff ρ A R x ≤ 1 := by
  by_cases hA : A.Nonempty
  · rw [intrinsicCutoff_of_nonempty hA]
    exact max_le zero_le_one (by linarith [div_nonneg (pseudoSetDist_nonneg hρ A x) hR.le])
  · rw [Set.not_nonempty_iff_eq_empty.mp hA, intrinsicCutoff_empty]; exact zero_le_one

theorem intrinsicCutoff_eq_one_of_mem (hρ : IsPseudoMetric ρ) {A : Set V} {x : V} (hx : x ∈ A)
    (R : ℝ) : intrinsicCutoff ρ A R x = 1 := by
  rw [intrinsicCutoff_of_nonempty ⟨x, hx⟩, pseudoSetDist_eq_zero_of_mem hρ hx]; norm_num

theorem intrinsicCutoff_eq_zero_of_notMem {A : Set V} {R : ℝ} (hR : 0 < R) {x : V}
    (hx : x ∉ intrinsicBallSet ρ A R) : intrinsicCutoff ρ A R x = 0 := by
  by_cases hA : A.Nonempty
  · rw [intrinsicCutoff_of_nonempty hA]
    have hgt : R < pseudoSetDist ρ A x := by
      rw [mem_intrinsicBallSet_iff, not_and, not_le] at hx; exact hx hA
    exact max_eq_left (by linarith [(one_lt_div hR).mpr hgt])
  · rw [Set.not_nonempty_iff_eq_empty.mp hA, intrinsicCutoff_empty]

theorem support_intrinsicCutoff_subset (A : Set V) {R : ℝ} (hR : 0 < R) :
    Function.support (intrinsicCutoff ρ A R) ⊆ intrinsicBallSet ρ A R := fun _ hx ↦ by
  by_contra hnot; exact hx (intrinsicCutoff_eq_zero_of_notMem hR hnot)

/-- For a pseudo-metric `ρ` and `R > 0`, `SimpleGraph.intrinsicCutoff ρ A R` is `(1 / R)`-Lipschitz
with respect to `ρ`. -/
theorem abs_intrinsicCutoff_sub_le (hρ : IsPseudoMetric ρ) (A : Set V) {R : ℝ} (hR : 0 < R)
    (x y : V) : |intrinsicCutoff ρ A R x - intrinsicCutoff ρ A R y| ≤ ρ x y / R := by
  by_cases hA : A.Nonempty
  · rw [intrinsicCutoff_of_nonempty hA, intrinsicCutoff_of_nonempty hA]
    have h1 := abs_max_zero_sub_le (1 - pseudoSetDist ρ A x / R) (1 - pseudoSetDist ρ A y / R)
    have hsub : (1 - pseudoSetDist ρ A x / R) - (1 - pseudoSetDist ρ A y / R) =
        -(pseudoSetDist ρ A x - pseudoSetDist ρ A y) / R := by ring
    rw [hsub, abs_div, abs_neg, abs_of_pos hR] at h1
    exact h1.trans (div_le_div_of_nonneg_right (abs_pseudoSetDist_sub_le hρ hA x y) hR.le)
  · rw [Set.not_nonempty_iff_eq_empty.mp hA, intrinsicCutoff_empty, intrinsicCutoff_empty,
      sub_self, abs_zero]
    exact div_nonneg (hρ.nonneg x y) hR.le

/-- For a pseudo-metric `ρ` with jump size at most `S ≥ 0` and `R₁ < R₂ - S`, the cut-off function
around `B_x(R₁)` of width `R₂ - R₁ - S` has support inside `G.combInterior (B_x(R₂))`. -/
theorem support_intrinsicCutoff_ball_subset_combInterior {G : SimpleGraph V} {S : ℝ}
    (hρ : IsPseudoMetric ρ) (hS : G.HasJumpSizeLe ρ S) (hS0 : 0 ≤ S) (x : V)
    {R₁ R₂ : ℝ} (hR : R₁ < R₂ - S) :
    Function.support (intrinsicCutoff ρ (intrinsicBall ρ x R₁) (R₂ - R₁ - S)) ⊆
      G.combInterior (intrinsicBall ρ x R₂) := by
  have hpos : 0 < R₂ - R₁ - S := by linarith
  have h1 := support_intrinsicCutoff_subset (ρ := ρ) (intrinsicBall ρ x R₁) hpos
  have h2 := intrinsicBallSet_intrinsicBall_subset hρ x R₁ (R₂ - R₁ - S)
  have hrad : R₁ + (R₂ - R₁ - S) = R₂ - S := by ring
  rw [hrad] at h2
  exact h1.trans (h2.trans (intrinsicBall_sub_subset_combInterior hρ hS hS0 x R₂))
end CutoffAPI

section CutoffGradBounds
variable {G : SimpleGraph V} [G.LocallyFinite] {m : V → ℝ} {b : V → V → ℝ} {ρ : V → V → ℝ}

/-- Squared discrete gradient bound for intrinsic cut-off functions: `|∇φ_{A, R}(x)|² ≤ 1 / R²`. -/
theorem weightedGradSq_intrinsicCutoff_le (hρ : G.IsIntrinsicPseudoMetric m b ρ) (A : Set V)
    {R : ℝ} (hR : 0 < R) {x : V} (hm : 0 < m x) (hb : ∀ y, G.Adj x y → 0 ≤ b x y) :
    G.weightedGradSq m b (intrinsicCutoff ρ A R) x ≤ 1 / R ^ 2 := by
  have hlip : ∀ y, G.Adj x y →
      |intrinsicCutoff ρ A R x - intrinsicCutoff ρ A R y| ≤ (1 / R) * ρ x y := fun y _ ↦ by
    rw [one_div_mul_eq_div]; exact abs_intrinsicCutoff_sub_le hρ.isPseudoMetric A hR x y
  simpa [one_div_pow] using weightedGradSq_le_of_lipschitz hρ hm hb hlip

/-- Discrete gradient norm bound for intrinsic cut-off functions: `|∇φ_{A, R}(x)| ≤ 1 / R`. -/
theorem weightedGradNorm_intrinsicCutoff_le (hρ : G.IsIntrinsicPseudoMetric m b ρ) (A : Set V)
    {R : ℝ} (hR : 0 < R) {x : V} (hm : 0 < m x) (hb : ∀ y, G.Adj x y → 0 ≤ b x y) :
    G.weightedGradNorm m b (intrinsicCutoff ρ A R) x ≤ 1 / R := by
  rw [weightedGradNorm_def]
  refine Real.sqrt_le_iff.mpr ⟨one_div_nonneg.mpr hR.le, ?_⟩
  simpa [one_div_pow] using weightedGradSq_intrinsicCutoff_le hρ A hR hm hb
end CutoffGradBounds

end GradientAndCutoff

section NatRayWitnesses

private lemma natRayGraph_dist_le_add (m k : ℕ) : natRayGraph.dist m (m + k) ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have htri := natRayGraph_connected.dist_triangle (u := m) (v := m + k) (w := m + (k + 1))
    have h1 : natRayGraph.dist (m + k) (m + (k + 1)) = 1 :=
      natRayGraph.dist_eq_one_iff_adj.mpr (Or.inl (by omega))
    omega

private lemma abs_sub_le_natRayGraph_walk_length :
    ∀ {u v : ℕ} (p : natRayGraph.Walk u v), |(u : ℝ) - (v : ℝ)| ≤ (p.length : ℝ)
  | _, _, Walk.nil => by simp
  | u, v, Walk.cons (v := w) hadj q => by
    have ih := abs_sub_le_natRayGraph_walk_length q
    have hstep : |(u : ℝ) - (w : ℝ)| ≤ 1 := by
      rcases (natRayGraph_adj u w).mp hadj with h | h <;> (subst h; push_cast; norm_num)
    have htri : |(u : ℝ) - (v : ℝ)| ≤ |(u : ℝ) - (w : ℝ)| + |(w : ℝ) - (v : ℝ)| := by
      simpa using abs_sub_le (u : ℝ) (w : ℝ) (v : ℝ)
    simp only [Walk.length_cons, Nat.cast_add, Nat.cast_one]; linarith

/-- Exact combinatorial distance on `SimpleGraph.natRayGraph`: `dist m n = |m - n|`. -/
theorem natRayGraph_dist_eq_abs_sub (m n : ℕ) :
    (natRayGraph.dist m n : ℝ) = |(m : ℝ) - (n : ℝ)| := by
  refine le_antisymm ?_ ?_
  · rcases le_total m n with hmn | hnm
    · have hle : natRayGraph.dist m n ≤ n - m := by
        simpa [Nat.add_sub_of_le hmn] using natRayGraph_dist_le_add m (n - m)
      have hcast : (natRayGraph.dist m n : ℝ) ≤ (n : ℝ) - (m : ℝ) := by
        rw [← Nat.cast_sub hmn]; exact_mod_cast hle
      rw [abs_of_nonpos (by linarith : (m : ℝ) - (n : ℝ) ≤ 0)]; linarith
    · have hle : natRayGraph.dist m n ≤ m - n := by
        rw [natRayGraph.dist_comm]
        simpa [Nat.add_sub_of_le hnm] using natRayGraph_dist_le_add n (m - n)
      have hcast : (natRayGraph.dist m n : ℝ) ≤ (m : ℝ) - (n : ℝ) := by
        rw [← Nat.cast_sub hnm]; exact_mod_cast hle
      rw [abs_of_nonneg (by linarith : 0 ≤ (m : ℝ) - (n : ℝ))]; exact hcast
  · rcases natRayGraph_connected.exists_walk_length_eq_dist m n with ⟨p, hp⟩
    rw [← hp]; exact abs_sub_le_natRayGraph_walk_length p

/-- Positive witness: `SimpleGraph.natRayGraph` with unit edge weights and normalizing degree
measure admits the combinatorial distance as an intrinsic pseudo-metric. -/
theorem isIntrinsicPseudoMetric_natRayGraph_combDist :
    natRayGraph.IsIntrinsicPseudoMetric (fun n ↦ (natRayGraph.degree n : ℝ))
      (fun _ _ ↦ (1 : ℝ)) (fun x y ↦ (natRayGraph.dist x y : ℝ)) :=
  isIntrinsicPseudoMetric_combDist natRayGraph_connected fun x ↦ by
    simp [SimpleGraph.card_neighborFinset_eq_degree]

/-- The combinatorial distance on `SimpleGraph.natRayGraph` has jump size `1`. -/
theorem jumpSize_natRayGraph_combDist :
    natRayGraph.jumpSize (fun x y ↦ (natRayGraph.dist x y : ℝ)) = 1 :=
  jumpSize_combDist_eq_one ⟨0, 1, Or.inl rfl⟩

/-- Every closed combinatorial distance ball in `SimpleGraph.natRayGraph` is finite. -/
theorem finite_intrinsicBall_natRayGraph_combDist (x : ℕ) (R : ℝ) :
    (intrinsicBall (fun u v ↦ (natRayGraph.dist u v : ℝ)) x R).Finite := by
  refine (Set.finite_Iic (x + Nat.ceil (max R 0))).subset fun y hy ↦ ?_
  rw [mem_intrinsicBall_iff, natRayGraph_dist_eq_abs_sub] at hy
  have h1 : (y : ℝ) - (x : ℝ) ≤ R := by linarith [neg_le_of_abs_le hy]
  have h2 : (y : ℝ) ≤ ((x + Nat.ceil (max R 0) : ℕ) : ℝ) := by
    rw [Nat.cast_add]; linarith [Nat.le_ceil (max R 0), le_max_left R 0]
  exact_mod_cast h2

/-- Negative witness: doubling the combinatorial distance violates the intrinsic condition at
vertex `0` on `SimpleGraph.natRayGraph` with unit edge weights and degree measure. -/
theorem not_isIntrinsicPseudoMetric_natRayGraph_two_mul_combDist :
    ¬ natRayGraph.IsIntrinsicPseudoMetric (fun n ↦ (natRayGraph.degree n : ℝ))
      (fun _ _ ↦ (1 : ℝ)) (fun x y ↦ 2 * (natRayGraph.dist x y : ℝ)) := by
  intro h
  have h0 := h.sum_sq_le 0
  have hd : natRayGraph.dist 0 1 = 1 := natRayGraph.dist_eq_one_iff_adj.mpr (Or.inl rfl)
  rw [natRayGraph_neighborFinset_zero, Finset.sum_singleton, hd, natRayGraph_degree_zero] at h0
  norm_num at h0

/-- Positive witness: the canonical intrinsic walk metric with jump cap `1` is an intrinsic
pseudo-metric on `SimpleGraph.natRayGraph` with unit edge weights and degree measure. -/
theorem isIntrinsicPseudoMetric_natRayGraph_intrinsicWalkMetric :
    natRayGraph.IsIntrinsicPseudoMetric (fun n ↦ (natRayGraph.degree n : ℝ))
      (fun _ _ ↦ (1 : ℝ))
      (natRayGraph.intrinsicWalkMetric (fun n ↦ (natRayGraph.degree n : ℝ))
        (fun _ _ ↦ (1 : ℝ)) 1) :=
  isIntrinsicPseudoMetric_intrinsicWalkMetric natRayGraph_connected one_pos
    (fun n ↦ by cases n <;> simp) (fun _ _ _ ↦ one_pos)

end NatRayWitnesses

end SimpleGraph
