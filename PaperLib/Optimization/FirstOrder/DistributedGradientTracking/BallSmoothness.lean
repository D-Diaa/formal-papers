/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.StrongSmooth
public import PaperLib.Optimization.FirstOrder.DistributedGradientTracking.Network
public import PaperLib.Optimization.FirstOrder.DistributedGradientTracking.Trajectory
public import PaperLib.Optimization.FirstOrder.DistributedGradientTracking.Convergence

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Positivity

/-!
# Ball-Restricted Gradient Smoothness and Quantized Consensus Perturbations

Ball-restricted gradient Lipschitz regularity, spectral consensus contraction rates, and sector
perturbation estimates for quantized distributed gradient tracking over weight-balanced and
connected graphs, proved under standard Lean axioms:

1. **Ball-restricted gradient smoothness**:
   `PaperLib.Optimization.DistributedGradientTracking.HasLipschitzGradOnBall`, `_def`/`_iff`
   characterizations, monotonicity in `(R, L)`, and global-to-ball transfer.
2. **Quantized consensus perturbations and spectral contraction factor**:
   `PaperLib.Optimization.DistributedGradientTracking.consensusPerturbation`,
   `PaperLib.Optimization.DistributedGradientTracking.consensusRate` nonnegativity and strict
   contraction `< 1` on connected graphs, general entry-bounded Frobenius sector bounds
   `sqrt_nodeNormSq_consensusPerturbation_diffMsg_of_le` and
   `sqrt_nodeNormSq_consensusPerturbation_stateMsg_of_le`, and simple-graph specializations
   `sqrt_nodeNormSq_consensusPerturbation_diffMsg_le` and
   `sqrt_nodeNormSq_consensusPerturbation_stateMsg_le`.

## Main declarations

All public declarations below live in `PaperLib.Optimization.DistributedGradientTracking`:

- `PaperLib.Optimization.DistributedGradientTracking.HasLipschitzGradOnBall`,
  `PaperLib.Optimization.DistributedGradientTracking.hasLipschitzGradOnBall_def`,
  `PaperLib.Optimization.DistributedGradientTracking.hasLipschitzGradOnBall_iff`,
  `PaperLib.Optimization.DistributedGradientTracking.HasLipschitzGradOnBall.mono`,
  `PaperLib.Optimization.DistributedGradientTracking.hasLipschitzGradOnBall_of_hasLipschitzGrad`.
- `PaperLib.Optimization.DistributedGradientTracking.consensusPerturbation`,
  `PaperLib.Optimization.DistributedGradientTracking.consensusPerturbation_def`,
  `PaperLib.Optimization.DistributedGradientTracking.consensusPerturbation_apply`,
  `PaperLib.Optimization.DistributedGradientTracking.consensusRate`,
  `PaperLib.Optimization.DistributedGradientTracking.consensusRate_def`,
  `PaperLib.Optimization.DistributedGradientTracking.consensusRate_nonneg`,
  `PaperLib.Optimization.DistributedGradientTracking.consensusRate_lt_one`,
  `sqrt_nodeNormSq_consensusPerturbation_diffMsg_of_le`,
  `sqrt_nodeNormSq_consensusPerturbation_stateMsg_of_le`,
  `sqrt_nodeNormSq_consensusPerturbation_diffMsg_le`,
  `sqrt_nodeNormSq_consensusPerturbation_stateMsg_le`.
-/

public section

open Filter Metric Set TauCeti Topology
open scoped InnerProductSpace

namespace PaperLib.Optimization.DistributedGradientTracking

/-! ### 1. Locally Smooth Potentials on Bounded Closed Balls -/

section LocallySmoothDef

/-- Local `L`-smoothness on `Metric.closedBall (0 : E) R`: `0 ≤ L`, `f` is Fréchet
differentiable everywhere with gradient `g`, and `g` is `L`-Lipschitz on `closedBall 0 R`. -/
@[expose]
def HasLipschitzGradOnBall {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L R : ℝ) (f : E → ℝ) (g : E → E) : Prop :=
  0 ≤ L ∧ (∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x) ∧
    ∀ ⦃x y : E⦄, x ∈ closedBall (0 : E) R → y ∈ closedBall (0 : E) R →
      ‖g x - g y‖ ≤ L * ‖x - y‖

/-- Definitional unfolding of
`PaperLib.Optimization.DistributedGradientTracking.HasLipschitzGradOnBall`. -/
lemma hasLipschitzGradOnBall_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L R : ℝ) (f : E → ℝ) (g : E → E) :
    HasLipschitzGradOnBall L R f g =
      (0 ≤ L ∧ (∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x) ∧
        ∀ ⦃x y : E⦄, x ∈ closedBall (0 : E) R → y ∈ closedBall (0 : E) R →
          ‖g x - g y‖ ≤ L * ‖x - y‖) :=
  rfl

/-- Characterization of
`PaperLib.Optimization.DistributedGradientTracking.HasLipschitzGradOnBall`. -/
@[grind =]
lemma hasLipschitzGradOnBall_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L R : ℝ) (f : E → ℝ) (g : E → E) :
    HasLipschitzGradOnBall L R f g ↔
      0 ≤ L ∧ (∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x) ∧
        ∀ ⦃x y : E⦄, x ∈ closedBall (0 : E) R → y ∈ closedBall (0 : E) R →
          ‖g x - g y‖ ≤ L * ‖x - y‖ :=
  Iff.rfl

/-- Monotonicity of `HasLipschitzGradOnBall` in the smoothness constant `L ≤ L'` and decreasing
radius `R' ≤ R`. -/
theorem HasLipschitzGradOnBall.mono {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L L' R R' : ℝ} {f : E → ℝ} {g : E → E}
    (h : HasLipschitzGradOnBall L R f g) (hLL' : L ≤ L') (hRR' : R' ≤ R) :
    HasLipschitzGradOnBall L' R' f g :=
  ⟨h.1.trans hLL', h.2.1, fun _ _ hx hy ↦
    (h.2.2 (closedBall_subset_closedBall hRR' hx) (closedBall_subset_closedBall hRR' hy)).trans
      (mul_le_mul_of_nonneg_right hLL' (norm_nonneg _))⟩

/-- Every globally `L`-smooth potential satisfies `HasLipschitzGradOnBall L R` for every `R`. -/
theorem hasLipschitzGradOnBall_of_hasLipschitzGrad {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L : ℝ} {f : E → ℝ} {g : E → E}
    (h : HasLipschitzGrad L f g) (R : ℝ) :
    HasLipschitzGradOnBall L R f g :=
  ⟨h.nonneg, h.hasFDerivAt, fun x y _ _ ↦ h.lipschitz x y⟩

end LocallySmoothDef

/-! ### 2. Quantized Consensus Perturbations and Spectral Contraction Factor -/

section ConsensusPerturbationBounds

/-- Quantized consensus message perturbation at vertex `i`: difference between the nonlinear
pairwise message sum and the unquantized linear consensus coupling. -/
@[expose]
def consensusPerturbation {V E : Type*} [Fintype V] [AddCommGroup E] [Module ℝ E]
    (W : V → V → ℝ) (msg : E → E → E) (u : V → E) (i : V) : E :=
  ∑ j : V, W i j • (msg (u i) (u j) - (u j - u i))

/-- Definitional unfolding of
`PaperLib.Optimization.DistributedGradientTracking.consensusPerturbation`. -/
lemma consensusPerturbation_def {V E : Type*} [Fintype V] [AddCommGroup E] [Module ℝ E]
    (W : V → V → ℝ) (msg : E → E → E) (u : V → E) :
    consensusPerturbation W msg u =
      fun i ↦ ∑ j : V, W i j • (msg (u i) (u j) - (u j - u i)) :=
  rfl

/-- Pointwise evaluation of
`PaperLib.Optimization.DistributedGradientTracking.consensusPerturbation`. -/
@[simp, grind =]
lemma consensusPerturbation_apply {V E : Type*} [Fintype V] [AddCommGroup E] [Module ℝ E]
    (W : V → V → ℝ) (msg : E → E → E) (u : V → E) (i : V) :
    consensusPerturbation W msg u i =
      ∑ j : V, W i j • (msg (u i) (u j) - (u j - u i)) :=
  rfl

/-- Spectral consensus contraction factor `max |1 - w * a(G)| |1 - w * λ_max(G)|` on a finite
simple graph `G` with scalar edge weight `w`. -/
@[expose]
noncomputable def consensusRate {V : Type*} [Fintype V] (G : SimpleGraph V) (w : ℝ) : ℝ :=
  max |1 - w * G.algebraicConnectivity| |1 - w * G.maxLapEigenvalue|

/-- Definitional unfolding of `PaperLib.Optimization.DistributedGradientTracking.consensusRate`. -/
lemma consensusRate_def {V : Type*} [Fintype V] (G : SimpleGraph V) (w : ℝ) :
    consensusRate G w = max |1 - w * G.algebraicConnectivity| |1 - w * G.maxLapEigenvalue| :=
  rfl

/-- Nonnegativity of `PaperLib.Optimization.DistributedGradientTracking.consensusRate`. -/
lemma consensusRate_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) (w : ℝ) :
    0 ≤ consensusRate G w :=
  le_trans (abs_nonneg _) (le_max_left _ _)

/-- Strict contraction `consensusRate G w < 1` on a nontrivial connected graph when `0 < w` and
`w * G.maxLapEigenvalue < 2`. -/
lemma consensusRate_lt_one {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) {w : ℝ} (hw0 : 0 < w) (hw2 : w * G.maxLapEigenvalue < 2) :
    consensusRate G w < 1 := by
  have ha_pos : 0 < G.algebraicConnectivity := (G.algebraicConnectivity_pos_iff_connected).mpr hG
  have ha_le : G.algebraicConnectivity ≤ G.maxLapEigenvalue :=
    G.algebraicConnectivity_le_maxLapEigenvalue
  exact max_lt (abs_lt.mpr ⟨by nlinarith, by nlinarith⟩) (abs_lt.mpr ⟨by nlinarith, by nlinarith⟩)

private lemma sqrt_nodeNormSq_quant_sub_le_bs {V E : Type*} [Fintype V] [NormedAddCommGroup E]
    {δ : ℝ} {q : E → E} (hq : IsSectorQuantizer δ q) (u : V → E) :
    Real.sqrt (nodeNormSq (fun i ↦ q (u i) - u i)) ≤ δ * Real.sqrt (nodeNormSq u) := by
  have hsq : nodeNormSq (fun i ↦ q (u i) - u i) ≤ (δ * Real.sqrt (nodeNormSq u)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (nodeNormSq_nonneg u), nodeNormSq_apply, nodeNormSq_apply,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hq.2 (u i)) 2
  exact Real.sqrt_le_iff.mpr ⟨mul_nonneg hq.1 (Real.sqrt_nonneg _), hsq⟩

private lemma sqrt_nodeNormSq_sum_weighted_of_le_bs {V E : Type*} [Fintype V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {W : V → V → ℝ}
    (hW0 : ∀ i j : V, 0 ≤ W i j) {w δ : ℝ} (hw : 0 ≤ w) (hW_le : ∀ i j : V, W i j ≤ w)
    (hδ : 0 ≤ δ) (v : V → E) (η : V → V → E)
    (hη : ∀ i j : V, ‖η i j‖ ≤ δ * ‖v j - v i‖) :
    Real.sqrt (nodeNormSq (fun i ↦ ∑ j : V, W i j • η i j)) ≤
      2 * w * (Fintype.card V : ℝ) * δ * Real.sqrt (nodeNormSq v) := by
  set n : ℝ := (Fintype.card V : ℝ)
  have hrow : ∀ i : V, ‖∑ j : V, W i j • η i j‖ ≤
      w * δ * ∑ j : V, ‖v j - v i‖ := fun i ↦ by
    calc ‖∑ j : V, W i j • η i j‖
          ≤ ∑ j : V, ‖W i j • η i j‖ := norm_sum_le _ _
      _ = ∑ j : V, W i j * ‖η i j‖ := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [norm_smul, Real.norm_of_nonneg (hW0 i j)]
      _ ≤ ∑ j : V, (w * δ) * ‖v j - v i‖ := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            calc W i j * ‖η i j‖
                  ≤ w * ‖η i j‖ := mul_le_mul_of_nonneg_right (hW_le i j) (norm_nonneg _)
              _ ≤ w * (δ * ‖v j - v i‖) := mul_le_mul_of_nonneg_left (hη i j) hw
              _ = (w * δ) * ‖v j - v i‖ := by ring
      _ = w * δ * ∑ j : V, ‖v j - v i‖ := by rw [← Finset.mul_sum]
  have hrow_sq : ∀ i : V, ‖∑ j : V, W i j • η i j‖ ^ 2 ≤
      (w * δ) ^ 2 * (n * (2 * nodeNormSq v + 2 * n * ‖v i‖ ^ 2)) := fun i ↦ by
    have h1 : ‖∑ j : V, W i j • η i j‖ ^ 2 ≤
        (w * δ) ^ 2 * (∑ j : V, ‖v j - v i‖) ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hrow i) 2
    have hcs : (∑ j : V, ‖v j - v i‖) ^ 2 ≤ n * ∑ j : V, ‖v j - v i‖ ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V)
        (fun _ ↦ (1 : ℝ)) (fun j ↦ ‖v j - v i‖)
      simpa [n] using h
    have hpair : ∑ j : V, ‖v j - v i‖ ^ 2 ≤ 2 * nodeNormSq v + 2 * n * ‖v i‖ ^ 2 := by
      have hle : ∑ j : V, ‖v j - v i‖ ^ 2 ≤ ∑ j : V, (2 * ‖v j‖ ^ 2 + 2 * ‖v i‖ ^ 2) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have htri : ‖v j - v i‖ ≤ ‖v j‖ + ‖v i‖ := norm_sub_le (v j) (v i)
        have hsq : ‖v j - v i‖ ^ 2 ≤ (‖v j‖ + ‖v i‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
        nlinarith [sq_nonneg (‖v j‖ - ‖v i‖)]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul] at hle
      simp only [nodeNormSq_apply, n]
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_left
      (hcs.trans (mul_le_mul_of_nonneg_left hpair (by positivity))) (sq_nonneg _))
  have htotal :
      nodeNormSq (fun i ↦ ∑ j : V, W i j • η i j) ≤
        (2 * w * n * δ) ^ 2 * nodeNormSq v := by
    calc nodeNormSq (fun i ↦ ∑ j : V, W i j • η i j)
          ≤ ∑ i : V, (w * δ) ^ 2 * (n * (2 * nodeNormSq v + 2 * n * ‖v i‖ ^ 2)) :=
              Finset.sum_le_sum fun i _ ↦ hrow_sq i
      _ = (w * δ) ^ 2 * n * (2 * n * nodeNormSq v + 2 * n * nodeNormSq v) := by
            simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              nsmul_eq_mul, ← Finset.mul_sum, nodeNormSq_apply]
            ring
      _ = (2 * w * n * δ) ^ 2 * nodeNormSq v := by ring
  exact Real.sqrt_le_iff.mpr ⟨by positivity, by
    simpa only [mul_pow, Real.sq_sqrt (nodeNormSq_nonneg v)] using htotal⟩

/-- Consensus perturbation norm bound for `δ`-sector difference quantization `diffMsg q` over any
nonnegative weight matrix `W` with entries bounded above by `w`. -/
theorem sqrt_nodeNormSq_consensusPerturbation_diffMsg_of_le {V E : Type*} [Fintype V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {W : V → V → ℝ}
    (hW0 : ∀ i j : V, 0 ≤ W i j) {w δ : ℝ} {q : E → E} (hw : 0 ≤ w)
    (hW_le : ∀ i j : V, W i j ≤ w) (hq : IsSectorQuantizer δ q) (u : V → E) :
    Real.sqrt (nodeNormSq (consensusPerturbation W (diffMsg q) u)) ≤
      2 * w * (Fintype.card V : ℝ) * δ *
        Real.sqrt (nodeNormSq (fun i ↦ u i - nodeMean u)) := by
  refine sqrt_nodeNormSq_sum_weighted_of_le_bs hW0 hw hW_le hq.1 (fun i ↦ u i - nodeMean u)
    (fun i j ↦ q (u j - u i) - (u j - u i)) fun i j ↦ ?_
  have hdiff : (u j - nodeMean u) - (u i - nodeMean u) = u j - u i := by abel
  rw [hdiff]
  exact hq.2 (u j - u i)

/-- Consensus perturbation norm bound for `δ`-sector state quantization `stateMsg q` over any
nonnegative weight matrix `W` with entries bounded above by `w`. -/
theorem sqrt_nodeNormSq_consensusPerturbation_stateMsg_of_le {V E : Type*} [Fintype V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {W : V → V → ℝ}
    (hW0 : ∀ i j : V, 0 ≤ W i j) {w δ : ℝ} {q : E → E} (hw : 0 ≤ w)
    (hW_le : ∀ i j : V, W i j ≤ w) (hq : IsSectorQuantizer δ q) (u : V → E) :
    Real.sqrt (nodeNormSq (consensusPerturbation W (stateMsg q) u)) ≤
      2 * w * (Fintype.card V : ℝ) * δ * Real.sqrt (nodeNormSq u) := by
  have h1 :
      Real.sqrt (nodeNormSq (consensusPerturbation W (stateMsg q) u)) ≤
        2 * w * (Fintype.card V : ℝ) * 1 * Real.sqrt (nodeNormSq (fun i ↦ q (u i) - u i)) := by
    refine sqrt_nodeNormSq_sum_weighted_of_le_bs hW0 hw hW_le zero_le_one
      (fun i ↦ q (u i) - u i)
      (fun i j ↦ stateMsg q (u i) (u j) - (u j - u i)) fun i j ↦ ?_
    rw [stateMsg_apply, one_mul, show (q (u j) - q (u i)) - (u j - u i) =
      (q (u j) - u j) - (q (u i) - u i) by abel]
  have h2 := sqrt_nodeNormSq_quant_sub_le_bs hq u
  calc Real.sqrt (nodeNormSq (consensusPerturbation W (stateMsg q) u))
        ≤ 2 * w * (Fintype.card V : ℝ) * 1 * (δ * Real.sqrt (nodeNormSq u)) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    _ = 2 * w * (Fintype.card V : ℝ) * δ * Real.sqrt (nodeNormSq u) := by ring

/-- Consensus perturbation norm bound for `δ`-sector difference quantization `diffMsg q`. -/
theorem sqrt_nodeNormSq_consensusPerturbation_diffMsg_le {V E : Type*} [Fintype V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (G : SimpleGraph V) [DecidableRel G.Adj]
    {w δ : ℝ} {q : E → E} (hw : 0 ≤ w) (hq : IsSectorQuantizer δ q) (u : V → E) :
    Real.sqrt (nodeNormSq (consensusPerturbation (graphWeightMatrix G w) (diffMsg q) u)) ≤
      2 * w * (Fintype.card V : ℝ) * δ *
        Real.sqrt (nodeNormSq (fun i ↦ u i - nodeMean u)) :=
  sqrt_nodeNormSq_consensusPerturbation_diffMsg_of_le
    (isWeightBalanced_graphWeightMatrix G hw).1 hw
    (fun i j ↦ by rw [graphWeightMatrix_apply]; split_ifs <;> [exact le_rfl; exact hw]) hq u

/-- Consensus perturbation norm bound for `δ`-sector state quantization `stateMsg q`. -/
theorem sqrt_nodeNormSq_consensusPerturbation_stateMsg_le {V E : Type*} [Fintype V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (G : SimpleGraph V) [DecidableRel G.Adj]
    {w δ : ℝ} {q : E → E} (hw : 0 ≤ w) (hq : IsSectorQuantizer δ q) (u : V → E) :
    Real.sqrt (nodeNormSq (consensusPerturbation (graphWeightMatrix G w) (stateMsg q) u)) ≤
      2 * w * (Fintype.card V : ℝ) * δ * Real.sqrt (nodeNormSq u) :=
  sqrt_nodeNormSq_consensusPerturbation_stateMsg_of_le
    (isWeightBalanced_graphWeightMatrix G hw).1 hw
    (fun i j ↦ by rw [graphWeightMatrix_apply]; split_ifs <;> [exact le_rfl; exact hw]) hq u

end ConsensusPerturbationBounds

end PaperLib.Optimization.DistributedGradientTracking
