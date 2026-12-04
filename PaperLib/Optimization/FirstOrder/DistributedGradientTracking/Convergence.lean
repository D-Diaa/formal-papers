/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.StrongSmooth
public import PaperLib.Optimization.FirstOrder.DistributedGradientTracking.Network
public import PaperLib.Optimization.FirstOrder.DistributedGradientTracking.Trajectory

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Positivity

/-!
# Convergence and Quantized Residuals of Distributed Gradient Tracking

Convergence analysis for discrete-time quantized distributed gradient tracking over connected
graphs, proved under standard Lean axioms:

1. **Node-stacked Euclidean norms and consensus geometry**:
   `PaperLib.Optimization.DistributedGradientTracking.nodeNormSq`,
   `PaperLib.Optimization.DistributedGradientTracking.nodeMean`, nonnegativity
   (`nodeNormSq_nonneg`), Pythagorean decomposition
   (`nodeNormSq_eq_card_mul_norm_sq_add_nodeNormSq_sub_mean`), and nonexpansiveness of projection
   onto the consensus complement (`nodeNormSq_sub_mean_le`).
2. **Sector-bounded quantizers**:
   `PaperLib.Optimization.DistributedGradientTracking.IsSectorQuantizer` and the logarithmic
   quantizer witness
   `PaperLib.Optimization.DistributedGradientTracking.isSectorQuantizer_vecLogQuantize`.
3. **Three-coordinate small-gain sequence induction**:
   `PaperLib.Optimization.DistributedGradientTracking.three_error_lyapunov_geometric_bound`,
   constructing positive Lyapunov weights `w1, w2 > 0` and contraction rate `γ ∈ Set.Ioo 0 1` for
   coupled three-error linear-plus-sector recursions.
4. **Main convergence theorems**:
   - Exact geometric convergence under odd difference quantization:
     `PaperLib.Optimization.DistributedGradientTracking.dgt_diff_quantized_geometric_convergence`.
   - Quantitative geometric convergence and `O(δ * ‖x_star‖)` steady-state residual bound under
     state quantization:
     `PaperLib.Optimization.DistributedGradientTracking.dgt_state_quantized_geometric_convergence`,
     exact zero-gap geometric convergence when `x_star = 0`
     (`dgt_state_quantized_zero_minimizer_convergence`), and specialized logarithmic quantization
     residual scaling as `ρ → 0⁺`
     (`PaperLib.Optimization.DistributedGradientTracking.dgt_state_logQuantize_convergence`).

## Main declarations

All public declarations below live in `PaperLib.Optimization.DistributedGradientTracking`:

- `PaperLib.Optimization.DistributedGradientTracking.nodeNormSq`,
  `PaperLib.Optimization.DistributedGradientTracking.nodeNormSq_def`,
  `PaperLib.Optimization.DistributedGradientTracking.nodeNormSq_apply`,
  `PaperLib.Optimization.DistributedGradientTracking.nodeNormSq_zero`,
  `PaperLib.Optimization.DistributedGradientTracking.nodeNormSq_nonneg`,
  `PaperLib.Optimization.DistributedGradientTracking.nodeMean`,
  `PaperLib.Optimization.DistributedGradientTracking.nodeMean_def`,
  `PaperLib.Optimization.DistributedGradientTracking.nodeMean_apply`,
  `nodeNormSq_eq_card_mul_norm_sq_add_nodeNormSq_sub_mean`,
  `PaperLib.Optimization.DistributedGradientTracking.nodeNormSq_sub_mean_le`.
- `PaperLib.Optimization.DistributedGradientTracking.IsSectorQuantizer`,
  `PaperLib.Optimization.DistributedGradientTracking.isSectorQuantizer_def`,
  `PaperLib.Optimization.DistributedGradientTracking.isSectorQuantizer_iff`,
  `PaperLib.Optimization.DistributedGradientTracking.isSectorQuantizer_id`,
  `PaperLib.Optimization.DistributedGradientTracking.isSectorQuantizer_vecLogQuantize`.
- `PaperLib.Optimization.DistributedGradientTracking.three_error_lyapunov_geometric_bound`.
- `PaperLib.Optimization.DistributedGradientTracking.dgt_diff_quantized_geometric_convergence`,
  `PaperLib.Optimization.DistributedGradientTracking.dgt_state_quantized_geometric_convergence`,
  `dgt_state_quantized_zero_minimizer_convergence`,
  `PaperLib.Optimization.DistributedGradientTracking.dgt_state_logQuantize_convergence`.
-/

public section

open Filter TauCeti Topology
open scoped InnerProductSpace

namespace PaperLib.Optimization.DistributedGradientTracking

/-! ### 1. Node-Stacked Norms and Consensus Geometry -/

section NodeGeometry

/-- Node-stacked squared Euclidean norm `∑ i : V, ‖u i‖ ^ 2` for `u : V → E`. -/
@[expose]
def nodeNormSq {V E : Type*} [Fintype V] [NormedAddCommGroup E] (u : V → E) : ℝ :=
  ∑ i : V, ‖u i‖ ^ 2

/-- Definitional unfolding of `PaperLib.Optimization.DistributedGradientTracking.nodeNormSq`. -/
lemma nodeNormSq_def {V E : Type*} [Fintype V] [NormedAddCommGroup E] (u : V → E) :
    nodeNormSq u = ∑ i : V, ‖u i‖ ^ 2 :=
  rfl

/-- Evaluation formula for `PaperLib.Optimization.DistributedGradientTracking.nodeNormSq`. -/
lemma nodeNormSq_apply {V E : Type*} [Fintype V] [NormedAddCommGroup E] (u : V → E) :
    nodeNormSq u = ∑ i : V, ‖u i‖ ^ 2 :=
  rfl

/-- `PaperLib.Optimization.DistributedGradientTracking.nodeNormSq` vanishes on the zero family. -/
lemma nodeNormSq_zero {V E : Type*} [Fintype V] [NormedAddCommGroup E] :
    nodeNormSq (0 : V → E) = 0 := by
  simp [nodeNormSq]

/-- Nonnegativity of `PaperLib.Optimization.DistributedGradientTracking.nodeNormSq`. -/
lemma nodeNormSq_nonneg {V E : Type*} [Fintype V] [NormedAddCommGroup E] (u : V → E) :
    0 ≤ nodeNormSq u :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma nodeNormSq_neg {V E : Type*} [Fintype V] [NormedAddCommGroup E] (u : V → E) :
    nodeNormSq (-u) = nodeNormSq u := by
  simp [nodeNormSq]

private lemma nodeNormSq_smul {V E : Type*} [Fintype V] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (c : ℝ) (u : V → E) :
    nodeNormSq (c • u) = c ^ 2 * nodeNormSq u := by
  simp only [nodeNormSq_apply, Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    ← Finset.mul_sum]

private lemma sqrt_nodeNormSq_smul {V E : Type*} [Fintype V] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (c : ℝ) (u : V → E) :
    Real.sqrt (nodeNormSq (c • u)) = |c| * Real.sqrt (nodeNormSq u) := by
  rw [nodeNormSq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private lemma sqrt_nodeNormSq_add_le {V E : Type*} [Fintype V] [NormedAddCommGroup E]
    (u v : V → E) :
    Real.sqrt (nodeNormSq (u + v)) ≤ Real.sqrt (nodeNormSq u) + Real.sqrt (nodeNormSq v) := by
  set su := Real.sqrt (nodeNormSq u)
  set sv := Real.sqrt (nodeNormSq v)
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hcs : ∑ i : V, ‖u i‖ * ‖v i‖ ≤ su * sv := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V)
      (fun i ↦ ‖u i‖) (fun i ↦ ‖v i‖)
    have hrhs : (∑ i : V, ‖u i‖ ^ 2) * (∑ i : V, ‖v i‖ ^ 2) = (su * sv) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (nodeNormSq_nonneg u), Real.sq_sqrt (nodeNormSq_nonneg v)]
      rfl
    rw [hrhs] at hsq
    exact (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (by positivity)).mp hsq
  calc nodeNormSq (u + v)
        = ∑ i : V, ‖u i + v i‖ ^ 2 := rfl
    _ ≤ ∑ i : V, (‖u i‖ + ‖v i‖) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦
            pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (u i) (v i)) 2
    _ = nodeNormSq u + 2 * (∑ i : V, ‖u i‖ * ‖v i‖) + nodeNormSq v := by
          have hexp : ∀ i : V, (‖u i‖ + ‖v i‖) ^ 2 =
              ‖u i‖ ^ 2 + 2 * (‖u i‖ * ‖v i‖) + ‖v i‖ ^ 2 := fun i ↦ by ring
          simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, nodeNormSq_apply]
    _ ≤ su ^ 2 + 2 * (su * sv) + sv ^ 2 := by
          rw [Real.sq_sqrt (nodeNormSq_nonneg u), Real.sq_sqrt (nodeNormSq_nonneg v)]
          linarith
    _ = (su + sv) ^ 2 := by ring

private lemma sqrt_nodeNormSq_sub_le {V E : Type*} [Fintype V] [NormedAddCommGroup E]
    (u v : V → E) :
    Real.sqrt (nodeNormSq (u - v)) ≤ Real.sqrt (nodeNormSq u) + Real.sqrt (nodeNormSq v) := by
  rw [sub_eq_add_neg]
  simpa only [nodeNormSq_neg] using sqrt_nodeNormSq_add_le u (-v)

private lemma norm_apply_le_sqrt_nodeNormSq {V E : Type*} [Fintype V] [NormedAddCommGroup E]
    (u : V → E) (i : V) :
    ‖u i‖ ≤ Real.sqrt (nodeNormSq u) := by
  have hsingle : ‖u i‖ ^ 2 ≤ nodeNormSq u :=
    Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖u j‖) (Finset.mem_univ i)
  exact Real.le_sqrt_of_sq_le hsingle

/-- Vertex consensus average `(1 / Fintype.card V) • ∑ i : V, u i` for `u : V → E`. -/
@[expose]
noncomputable def nodeMean {V E : Type*} [Fintype V] [AddCommGroup E] [Module ℝ E]
    (u : V → E) : E :=
  (1 / (Fintype.card V : ℝ)) • ∑ i : V, u i

/-- Definitional unfolding of `PaperLib.Optimization.DistributedGradientTracking.nodeMean`. -/
lemma nodeMean_def {V E : Type*} [Fintype V] [AddCommGroup E] [Module ℝ E] (u : V → E) :
    nodeMean u = (1 / (Fintype.card V : ℝ)) • ∑ i : V, u i :=
  rfl

/-- Evaluation formula for `PaperLib.Optimization.DistributedGradientTracking.nodeMean`. -/
@[simp, grind =]
lemma nodeMean_apply {V E : Type*} [Fintype V] [AddCommGroup E] [Module ℝ E] (u : V → E) :
    nodeMean u = (1 / (Fintype.card V : ℝ)) • ∑ i : V, u i :=
  rfl

private lemma nodeMean_sub {V E : Type*} [Fintype V] [AddCommGroup E] [Module ℝ E]
    (u v : V → E) :
    nodeMean (u - v) = nodeMean u - nodeMean v := by
  simp only [nodeMean_apply, Pi.sub_apply, Finset.sum_sub_distrib, smul_sub]

private lemma nodeMean_const {V E : Type*} [Fintype V] [Nonempty V] [AddCommGroup E]
    [Module ℝ E] (c : E) :
    nodeMean (fun _ : V ↦ c) = c := by
  have hc : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [nodeMean_apply, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    one_div_mul_cancel hc, one_smul]

private lemma sum_sub_nodeMean {V E : Type*} [Fintype V] [Nonempty V] [AddCommGroup E]
    [Module ℝ E] (u : V → E) :
    ∑ i : V, (u i - nodeMean u) = 0 := by
  have hc : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
    nodeMean_apply, smul_smul, mul_one_div_cancel hc, one_smul, sub_self]

/-- Pythagorean decomposition of the node-stacked squared norm into mean and consensus
disagreement components:
`nodeNormSq u = Fintype.card V * ‖nodeMean u‖ ^ 2 + nodeNormSq (fun i ↦ u i - nodeMean u)`. -/
theorem nodeNormSq_eq_card_mul_norm_sq_add_nodeNormSq_sub_mean {V E : Type*} [Fintype V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u : V → E) :
    nodeNormSq u =
      (Fintype.card V : ℝ) * ‖nodeMean u‖ ^ 2 + nodeNormSq (fun i ↦ u i - nodeMean u) := by
  by_cases hne : Nonempty V
  · set m : E := nodeMean u
    have hexp : ∀ i : V, ‖u i‖ ^ 2 = ‖m‖ ^ 2 + 2 * ⟪m, u i - m⟫_ℝ + ‖u i - m‖ ^ 2 := fun i ↦ by
      simpa only [add_sub_cancel] using norm_add_sq_real m (u i - m)
    have hcross : ∑ i : V, 2 * ⟪m, u i - m⟫_ℝ = 0 := by
      rw [← Finset.mul_sum, ← inner_sum, sum_sub_nodeMean u, inner_zero_right, mul_zero]
    simp_rw [nodeNormSq_apply, hexp, Finset.sum_add_distrib, hcross, add_zero, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
  · have : IsEmpty V := not_nonempty_iff.mp hne
    simp [nodeNormSq, nodeMean]

/-- Nonexpansiveness of orthogonal projection onto the consensus complement:
`nodeNormSq (fun i ↦ u i - nodeMean u) ≤ nodeNormSq u`. -/
theorem nodeNormSq_sub_mean_le {V E : Type*} [Fintype V] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u : V → E) :
    nodeNormSq (fun i ↦ u i - nodeMean u) ≤ nodeNormSq u := by
  have hpyth := nodeNormSq_eq_card_mul_norm_sq_add_nodeNormSq_sub_mean u
  have hnonneg : 0 ≤ (Fintype.card V : ℝ) * ‖nodeMean u‖ ^ 2 := by positivity
  linarith

private lemma sqrt_nodeNormSq_sub_mean_le {V E : Type*} [Fintype V] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u : V → E) :
    Real.sqrt (nodeNormSq (fun i ↦ u i - nodeMean u)) ≤ Real.sqrt (nodeNormSq u) :=
  Real.sqrt_le_sqrt (nodeNormSq_sub_mean_le u)

private lemma nodeNormSq_sub_const_eq {V E : Type*} [Fintype V] [Nonempty V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u : V → E) (c : E) :
    nodeNormSq (fun i ↦ u i - c) =
      (Fintype.card V : ℝ) * ‖nodeMean u - c‖ ^ 2 + nodeNormSq (fun i ↦ u i - nodeMean u) := by
  have hpyth := nodeNormSq_eq_card_mul_norm_sq_add_nodeNormSq_sub_mean (fun i ↦ u i - c)
  have hmean : nodeMean (fun i ↦ u i - c) = nodeMean u - c := by
    change nodeMean (u - fun _ ↦ c) = nodeMean u - c
    rw [nodeMean_sub, nodeMean_const]
  rw [hmean] at hpyth
  have hdiff : (fun i : V ↦ (u i - c) - (nodeMean u - c)) = fun i : V ↦ u i - nodeMean u := by
    ext i
    abel
  rwa [hdiff] at hpyth

private lemma norm_sum_sq_le_card_mul_nodeNormSq {V E : Type*} [Fintype V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u : V → E) :
    ‖∑ i : V, u i‖ ^ 2 ≤ (Fintype.card V : ℝ) * nodeNormSq u := by
  by_cases hne : Nonempty V
  · have hc_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hpyth := nodeNormSq_eq_card_mul_norm_sq_add_nodeNormSq_sub_mean u
    have hle : (Fintype.card V : ℝ) * ‖nodeMean u‖ ^ 2 ≤ nodeNormSq u := by
      linarith [nodeNormSq_nonneg (fun i ↦ u i - nodeMean u)]
    rw [nodeMean_apply, norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hc_pos.le),
      mul_pow, one_div_pow] at hle
    have hmul := mul_le_mul_of_nonneg_left hle hc_pos.le
    have hcard_ne : (Fintype.card V : ℝ) ≠ 0 := hc_pos.ne'
    have hident :
        (Fintype.card V : ℝ) *
            ((Fintype.card V : ℝ) * ((1 / (Fintype.card V : ℝ) ^ 2) * ‖∑ i : V, u i‖ ^ 2)) =
          ‖∑ i : V, u i‖ ^ 2 := by
      field_simp
    rwa [hident] at hmul
  · have : IsEmpty V := not_nonempty_iff.mp hne
    simp

end NodeGeometry

/-! ### 2. Sector-Bounded Quantizers -/

section SectorQuantizer

/-- A quantizer `q : E → E` is `δ`-sector-bounded (`IsSectorQuantizer δ q`) if `0 ≤ δ` and
`‖q x - x‖ ≤ δ * ‖x‖` for every `x : E`. -/
@[expose]
def IsSectorQuantizer {E : Type*} [NormedAddCommGroup E] (δ : ℝ) (q : E → E) : Prop :=
  0 ≤ δ ∧ ∀ x : E, ‖q x - x‖ ≤ δ * ‖x‖

/-- Definitional unfolding of
`PaperLib.Optimization.DistributedGradientTracking.IsSectorQuantizer`. -/
lemma isSectorQuantizer_def {E : Type*} [NormedAddCommGroup E] (δ : ℝ) (q : E → E) :
    IsSectorQuantizer δ q = (0 ≤ δ ∧ ∀ x : E, ‖q x - x‖ ≤ δ * ‖x‖) :=
  rfl

/-- Characterization of `PaperLib.Optimization.DistributedGradientTracking.IsSectorQuantizer`. -/
@[grind =]
lemma isSectorQuantizer_iff {E : Type*} [NormedAddCommGroup E] (δ : ℝ) (q : E → E) :
    IsSectorQuantizer δ q ↔ 0 ≤ δ ∧ ∀ x : E, ‖q x - x‖ ≤ δ * ‖x‖ :=
  Iff.rfl

/-- The identity map is a `0`-sector quantizer. -/
theorem isSectorQuantizer_id {E : Type*} [NormedAddCommGroup E] :
    IsSectorQuantizer 0 (id : E → E) :=
  ⟨le_rfl, fun x ↦ by simp⟩

/-- The componentwise Euclidean logarithmic quantizer `vecLogQuantize d ρ` (`0 < ρ`) is a
`(Real.exp (ρ / 2) - 1)`-sector quantizer. -/
theorem isSectorQuantizer_vecLogQuantize (d : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    IsSectorQuantizer (Real.exp (ρ / 2) - 1) (vecLogQuantize d ρ) :=
  ⟨sub_nonneg.mpr (Real.one_le_exp (half_pos hρ).le), fun x ↦ norm_vecLogQuantize_sub_le d hρ x⟩

private lemma sqrt_nodeNormSq_quant_sub_le {V E : Type*} [Fintype V] [NormedAddCommGroup E]
    {δ : ℝ} {q : E → E} (hq : IsSectorQuantizer δ q) (u : V → E) :
    Real.sqrt (nodeNormSq (fun i ↦ q (u i) - u i)) ≤ δ * Real.sqrt (nodeNormSq u) := by
  have hsq : nodeNormSq (fun i ↦ q (u i) - u i) ≤ (δ * Real.sqrt (nodeNormSq u)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (nodeNormSq_nonneg u), nodeNormSq_apply, nodeNormSq_apply,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hq.2 (u i)) 2
  exact Real.sqrt_le_iff.mpr ⟨mul_nonneg hq.1 (Real.sqrt_nonneg _), hsq⟩

end SectorQuantizer

/-! ### 3. Vector-Valued Consensus Contraction and Quantization Perturbation Bounds -/

section ConsensusAndPerturbation

private def consensusStep {V E : Type*} [Fintype V] [AddCommGroup E] [Module ℝ E]
    (W : V → V → ℝ) (u : V → E) (i : V) : E :=
  u i + ∑ j : V, W i j • (u j - u i)

private lemma nodeMean_consensusStep {V E : Type*} [Fintype V] [AddCommGroup E] [Module ℝ E]
    {W : V → V → ℝ} (hW : ∀ i : V, ∑ j : V, W i j = ∑ j : V, W j i) (u : V → E) :
    nodeMean (consensusStep W u) = nodeMean u := by
  simp only [nodeMean_apply, consensusStep, Finset.sum_add_distrib,
    sum_weighted_diff_eq_zero hW u, add_zero]

private noncomputable def consensusRate {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : ℝ) : ℝ :=
  max |1 - w * G.algebraicConnectivity| |1 - w * G.maxLapEigenvalue|

private lemma consensusRate_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) (w : ℝ) :
    0 ≤ consensusRate G w :=
  le_trans (abs_nonneg _) (le_max_left _ _)

private lemma consensusRate_sq {V : Type*} [Fintype V] (G : SimpleGraph V) (w : ℝ) :
    consensusRate G w ^ 2 =
      max ((1 - w * G.algebraicConnectivity) ^ 2) ((1 - w * G.maxLapEigenvalue) ^ 2) := by
  rw [consensusRate, ← sq_abs (1 - w * G.algebraicConnectivity),
    ← sq_abs (1 - w * G.maxLapEigenvalue)]
  rcases le_total |1 - w * G.algebraicConnectivity| |1 - w * G.maxLapEigenvalue| with h | h
  · rw [max_eq_right h, max_eq_right (pow_le_pow_left₀ (abs_nonneg _) h 2)]
  · rw [max_eq_left h, max_eq_left (pow_le_pow_left₀ (abs_nonneg _) h 2)]

private lemma consensusRate_lt_one {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) {w : ℝ} (hw0 : 0 < w) (hw2 : w * G.maxLapEigenvalue < 2) :
    consensusRate G w < 1 := by
  have ha_pos : 0 < G.algebraicConnectivity := (G.algebraicConnectivity_pos_iff_connected).mpr hG
  have ha_le : G.algebraicConnectivity ≤ G.maxLapEigenvalue :=
    G.algebraicConnectivity_le_maxLapEigenvalue
  have h1 : |1 - w * G.algebraicConnectivity| < 1 := abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
  have h2 : |1 - w * G.maxLapEigenvalue| < 1 := abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
  exact max_lt h1 h2

private lemma nodeNormSq_consensusStep_sub_mean_le {V E : Type*} [Fintype V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (G : SimpleGraph V) [DecidableRel G.Adj]
    {w : ℝ} (hw : 0 ≤ w) (u : V → E) :
    nodeNormSq (fun i ↦ consensusStep (graphWeightMatrix G w) u i - nodeMean u) ≤
      consensusRate G w ^ 2 * nodeNormSq (fun i ↦ u i - nodeMean u) := by
  by_cases hne : Nonempty V
  · let S : Submodule ℝ E := Submodule.span ℝ (Set.range u)
    have hfd : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range u)
    let b := stdOrthonormalBasis ℝ S
    have hu_mem : ∀ i : V, u i ∈ S := fun i ↦ Submodule.subset_span (Set.mem_range_self i)
    have hmean_mem : nodeMean u ∈ S :=
      S.smul_mem _ (S.sum_mem fun i _ ↦ hu_mem i)
    have hstep_mem : ∀ i : V, consensusStep (graphWeightMatrix G w) u i ∈ S := fun i ↦
      S.add_mem (hu_mem i) (S.sum_mem fun j _ ↦
        S.smul_mem _ (S.sub_mem (hu_mem j) (hu_mem i)))
    have hparseval : ∀ v : E, v ∈ S → ‖v‖ ^ 2 = ∑ k, ⟪(b k : E), v⟫_ℝ ^ 2 := fun v hv ↦ by
      have hb := (b.sum_sq_norm_inner_right ⟨v, hv⟩).symm
      change ‖v‖ ^ 2 = ∑ k, ‖⟪(b k : E), v⟫_ℝ‖ ^ 2 at hb
      simpa only [Real.norm_eq_abs, sq_abs] using hb
    have hcoord_mean : ∀ k (i : V),
        ⟪(b k : E), u i - nodeMean u⟫_ℝ =
          ⟪(b k : E), u i⟫_ℝ - (∑ j : V, ⟪(b k : E), u j⟫_ℝ) / Fintype.card V := fun k i ↦ by
      rw [inner_sub_right, nodeMean_apply, real_inner_smul_right, inner_sum]
      ring
    have hcoord_step : ∀ k (i : V),
        ⟪(b k : E), consensusStep (graphWeightMatrix G w) u i - nodeMean u⟫_ℝ =
          ⟪(b k : E), u i⟫_ℝ -
            w * (Finset.univ.filter (G.Adj i)).sum
              (fun j ↦ ⟪(b k : E), u i⟫_ℝ - ⟪(b k : E), u j⟫_ℝ) -
            (∑ j : V, ⟪(b k : E), u j⟫_ℝ) / Fintype.card V := fun k i ↦ by
      simp only [consensusStep, graphWeightMatrix_apply]
      rw [inner_sub_right, inner_add_right, inner_sum, nodeMean_apply, real_inner_smul_right,
        inner_sum]
      have hadj :
          ∑ j : V, ⟪(b k : E), (if G.Adj i j then w else 0) • (u j - u i)⟫_ℝ =
            -(w * (Finset.univ.filter (G.Adj i)).sum
              (fun j ↦ ⟪(b k : E), u i⟫_ℝ - ⟪(b k : E), u j⟫_ℝ)) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs with hij
        · rw [real_inner_smul_right, inner_sub_right]; ring
        · simp
      rw [hadj]
      ring
    calc nodeNormSq (fun i ↦ consensusStep (graphWeightMatrix G w) u i - nodeMean u)
          = ∑ i : V, ∑ k,
              ⟪(b k : E), consensusStep (graphWeightMatrix G w) u i - nodeMean u⟫_ℝ ^ 2 :=
              Finset.sum_congr rfl fun i _ ↦
                hparseval _ (S.sub_mem (hstep_mem i) hmean_mem)
      _ = ∑ k, ∑ i : V,
              ⟪(b k : E), consensusStep (graphWeightMatrix G w) u i - nodeMean u⟫_ℝ ^ 2 :=
              Finset.sum_comm
      _ ≤ ∑ k, consensusRate G w ^ 2 * ∑ i : V, ⟪(b k : E), u i - nodeMean u⟫_ℝ ^ 2 := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              simp_rw [hcoord_step k, hcoord_mean k, consensusRate_sq G w]
              exact sum_sq_consensusStep_sub_mean_le G w hw (fun i ↦ ⟪(b k : E), u i⟫_ℝ)
      _ = consensusRate G w ^ 2 * ∑ k, ∑ i : V, ⟪(b k : E), u i - nodeMean u⟫_ℝ ^ 2 := by
              rw [← Finset.mul_sum]
      _ = consensusRate G w ^ 2 * ∑ i : V, ∑ k, ⟪(b k : E), u i - nodeMean u⟫_ℝ ^ 2 := by
              rw [Finset.sum_comm]
      _ = consensusRate G w ^ 2 * nodeNormSq (fun i ↦ u i - nodeMean u) := by
              congr 1
              exact Finset.sum_congr rfl fun i _ ↦
                (hparseval _ (S.sub_mem (hu_mem i) hmean_mem)).symm
  · have : IsEmpty V := not_nonempty_iff.mp hne
    simp [nodeNormSq]

private def msgPert {V E : Type*} [Fintype V] [AddCommGroup E] [Module ℝ E]
    (W : V → V → ℝ) (msg : E → E → E) (u : V → E) (i : V) : E :=
  ∑ j : V, W i j • (msg (u i) (u j) - (u j - u i))

private lemma sqrt_nodeNormSq_sum_weighted_le {V E : Type*} [Fintype V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (G : SimpleGraph V) [DecidableRel G.Adj]
    {w δ : ℝ} (hw : 0 ≤ w) (hδ : 0 ≤ δ) (v : V → E) (η : V → V → E)
    (hη : ∀ i j : V, ‖η i j‖ ≤ δ * ‖v j - v i‖) :
    Real.sqrt (nodeNormSq (fun i ↦ ∑ j : V, graphWeightMatrix G w i j • η i j)) ≤
      2 * w * (Fintype.card V : ℝ) * δ * Real.sqrt (nodeNormSq v) := by
  set n : ℝ := (Fintype.card V : ℝ)
  have hrow : ∀ i : V, ‖∑ j : V, graphWeightMatrix G w i j • η i j‖ ≤
      w * δ * ∑ j : V, ‖v j - v i‖ := fun i ↦ by
    calc ‖∑ j : V, graphWeightMatrix G w i j • η i j‖
          ≤ ∑ j : V, ‖graphWeightMatrix G w i j • η i j‖ := norm_sum_le _ _
      _ = ∑ j : V, graphWeightMatrix G w i j * ‖η i j‖ := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [norm_smul, Real.norm_of_nonneg ((isWeightBalanced_graphWeightMatrix G hw).1 i j)]
      _ ≤ ∑ j : V, (w * δ) * ‖v j - v i‖ := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hwij : graphWeightMatrix G w i j ≤ w := by
              rw [graphWeightMatrix_apply]
              split_ifs <;> [exact le_rfl; exact hw]
            calc graphWeightMatrix G w i j * ‖η i j‖
                  ≤ w * ‖η i j‖ := mul_le_mul_of_nonneg_right hwij (norm_nonneg _)
              _ ≤ w * (δ * ‖v j - v i‖) := mul_le_mul_of_nonneg_left (hη i j) hw
              _ = (w * δ) * ‖v j - v i‖ := by ring
      _ = w * δ * ∑ j : V, ‖v j - v i‖ := by rw [← Finset.mul_sum]
  have hrow_sq : ∀ i : V, ‖∑ j : V, graphWeightMatrix G w i j • η i j‖ ^ 2 ≤
      (w * δ) ^ 2 * (n * (2 * nodeNormSq v + 2 * n * ‖v i‖ ^ 2)) := fun i ↦ by
    have h1 : ‖∑ j : V, graphWeightMatrix G w i j • η i j‖ ^ 2 ≤
        (w * δ) ^ 2 * (∑ j : V, ‖v j - v i‖) ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hrow i) 2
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
      nodeNormSq (fun i ↦ ∑ j : V, graphWeightMatrix G w i j • η i j) ≤
        (2 * w * n * δ) ^ 2 * nodeNormSq v := by
    calc nodeNormSq (fun i ↦ ∑ j : V, graphWeightMatrix G w i j • η i j)
          ≤ ∑ i : V, (w * δ) ^ 2 * (n * (2 * nodeNormSq v + 2 * n * ‖v i‖ ^ 2)) :=
              Finset.sum_le_sum fun i _ ↦ hrow_sq i
      _ = (w * δ) ^ 2 * n * (2 * n * nodeNormSq v + 2 * n * nodeNormSq v) := by
            simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              nsmul_eq_mul, ← Finset.mul_sum, nodeNormSq_apply]
            ring
      _ = (2 * w * n * δ) ^ 2 * nodeNormSq v := by ring
  exact Real.sqrt_le_iff.mpr ⟨by positivity, by
    simpa only [mul_pow, Real.sq_sqrt (nodeNormSq_nonneg v)] using htotal⟩

private lemma sqrt_nodeNormSq_msgPert_diffMsg_le {V E : Type*} [Fintype V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (G : SimpleGraph V) [DecidableRel G.Adj]
    {w δ : ℝ} {q : E → E} (hw : 0 ≤ w) (hq : IsSectorQuantizer δ q) (u : V → E) :
    Real.sqrt (nodeNormSq (msgPert (graphWeightMatrix G w) (diffMsg q) u)) ≤
      2 * w * (Fintype.card V : ℝ) * δ * Real.sqrt (nodeNormSq (fun i ↦ u i - nodeMean u)) := by
  refine sqrt_nodeNormSq_sum_weighted_le G hw hq.1 (fun i ↦ u i - nodeMean u)
    (fun i j ↦ q (u j - u i) - (u j - u i)) fun i j ↦ ?_
  have hdiff : (u j - nodeMean u) - (u i - nodeMean u) = u j - u i := by abel
  rw [hdiff]
  exact hq.2 (u j - u i)

private lemma sqrt_nodeNormSq_msgPert_stateMsg_le {V E : Type*} [Fintype V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (G : SimpleGraph V) [DecidableRel G.Adj]
    {w δ : ℝ} {q : E → E} (hw : 0 ≤ w) (hq : IsSectorQuantizer δ q) (u : V → E) :
    Real.sqrt (nodeNormSq (msgPert (graphWeightMatrix G w) (stateMsg q) u)) ≤
      2 * w * (Fintype.card V : ℝ) * δ * Real.sqrt (nodeNormSq u) := by
  have h1 :
      Real.sqrt (nodeNormSq (msgPert (graphWeightMatrix G w) (stateMsg q) u)) ≤
        2 * w * (Fintype.card V : ℝ) * 1 * Real.sqrt (nodeNormSq (fun i ↦ q (u i) - u i)) := by
    refine sqrt_nodeNormSq_sum_weighted_le G hw zero_le_one (fun i ↦ q (u i) - u i)
      (fun i j ↦ stateMsg q (u i) (u j) - (u j - u i)) fun i j ↦ ?_
    rw [stateMsg_apply, one_mul, show (q (u j) - q (u i)) - (u j - u i) =
      (q (u j) - u j) - (q (u i) - u i) by abel]
  have h2 := sqrt_nodeNormSq_quant_sub_le hq u
  calc Real.sqrt (nodeNormSq (msgPert (graphWeightMatrix G w) (stateMsg q) u))
        ≤ 2 * w * (Fintype.card V : ℝ) * 1 * (δ * Real.sqrt (nodeNormSq u)) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    _ = 2 * w * (Fintype.card V : ℝ) * δ * Real.sqrt (nodeNormSq u) := by ring

end ConsensusAndPerturbation

/-! ### 4. Three-Coordinate Small-Gain Sequence Induction -/

section SmallGainInduction

private lemma affine_geometric_unroll {γ d : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ < 1) (hd : 0 ≤ d)
    {V : ℕ → ℝ} (hstep : ∀ t : ℕ, V (t + 1) ≤ γ * V t + d) (t : ℕ) :
    V t ≤ γ ^ t * V 0 + d / (1 - γ) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  induction t with
  | zero =>
    simp only [pow_zero, one_mul]
    linarith [div_nonneg hd h1γ.le]
  | succ t ih =>
    have hrec := (hstep t).trans (add_le_add (mul_le_mul_of_nonneg_left ih hγ) le_rfl)
    have hid : γ * (γ ^ t * V 0 + d / (1 - γ)) + d = γ ^ (t + 1) * V 0 + d / (1 - γ) := by
      have hne : 1 - γ ≠ 0 := h1γ.ne'
      field_simp
      ring
    rwa [hid] at hrec

/-- Three-coordinate small-gain sequence induction lemma: given positive contraction slope `c_μ`,
consensus contraction factor `σ < 1`, and nonnegative coupling coefficients, there exist step-size
and sector thresholds `α_max, δ_max > 0` such that for every `0 < α ≤ α_max` there exist positive
Lyapunov weights `w1, w2 > 0`, residual gain `B > 0`, and rate `γ ∈ Set.Ioo 0 1` for which
`V t = w1 * e1 t + w2 * e2 t + e3 t` satisfies `V (t + 1) ≤ γ * V t + B * δ * R` and
`V t ≤ γ ^ t * V 0 + (B / (1 - γ)) * δ * R` for all `t : ℕ`. -/
theorem three_error_lyapunov_geometric_bound
    {c_μ σ a12 a31 a32 b32 b33 k20 k21 k22 k30 k31 k32 k33 : ℝ}
    (hcμ : 0 < c_μ) (hσ : σ < 1)
    (ha12 : 0 ≤ a12) (ha31 : 0 ≤ a31) (ha32 : 0 ≤ a32) (hb32 : 0 ≤ b32) (hb33 : 0 ≤ b33)
    (hk21 : 0 ≤ k21) (hk22 : 0 ≤ k22) (hk31 : 0 ≤ k31) (hk32 : 0 ≤ k32) (hk33 : 0 ≤ k33) :
    ∃ α_max > 0, ∃ δ_max > 0,
      ∀ {α : ℝ}, 0 < α → α ≤ α_max →
        ∃ w1 > 0, ∃ w2 > 0, ∃ B > 0, ∃ γ ∈ Set.Ioo (0 : ℝ) 1,
          ∀ {δ R : ℝ} {e1 e2 e3 : ℕ → ℝ},
            0 ≤ δ → δ ≤ δ_max → 0 ≤ R →
            (∀ t, 0 ≤ e1 t) → (∀ t, 0 ≤ e2 t) → (∀ t, 0 ≤ e3 t) →
            (∀ t, e1 (t + 1) ≤ (1 - α * c_μ) * e1 t + α * a12 * e2 t) →
            (∀ t, e2 (t + 1) ≤ δ * k21 * e1 t + (σ + δ * k22) * e2 t +
              α * e3 t + δ * k20 * R) →
            (∀ t, e3 (t + 1) ≤ (α * a31 + δ * k31) * e1 t +
              (a32 + α * b32 + δ * k32) * e2 t + (σ + α * b33 + δ * k33) * e3 t +
              δ * k30 * R) →
            ∀ t : ℕ,
              let V := fun s ↦ w1 * e1 s + w2 * e2 s + e3 s
              V (t + 1) ≤ γ * V t + B * δ * R ∧
                V t ≤ γ ^ t * V 0 + (B / (1 - γ)) * δ * R := by
  set s : ℝ := 1 - σ
  have hs : 0 < s := sub_pos.mpr hσ
  set a12' : ℝ := a12 + 1
  have _ha12' : 0 < a12' := by linarith
  set c2 : ℝ := 4 * a12' / s
  have hc2 : 0 < c2 := by positivity
  set c3 : ℝ := 4 * c2 / s
  have hc3 : 0 < c3 := by positivity
  set α_max : ℝ := min 1 (min (1 / c_μ) (min (c_μ / (6 * c3 * a31 + 1))
    (min (a12' / (c3 * (a32 + b32 + 1) + c2 * c_μ / 2)) (s / (4 * b33 + 2 * c_μ)))))
  set δ_max : ℝ := min (c_μ / (6 * c2 * k21 + 1)) (min (c_μ / (6 * c3 * k31 + 1))
    (min (s / (4 * k22 + 1)) (min (1 / (k32 + 1)) (s / (4 * k33 + 1)))))
  refine ⟨α_max, by positivity, δ_max, by positivity, fun {α} hα0 hα_max ↦ ?_⟩
  dsimp only [α_max] at hα_max
  simp only [le_min_iff] at hα_max
  obtain ⟨hα1, hα_cμ, hα_31, hα_32, hα_33⟩ := hα_max
  set u2 : ℝ := c2 * α
  set u3 : ℝ := c3 * α ^ 2
  have hu2 : 0 < u2 := mul_pos hc2 hα0
  have hu3 : 0 < u3 := mul_pos hc3 (sq_pos_of_pos hα0)
  set w1 : ℝ := 1 / u3
  set w2 : ℝ := u2 / u3
  set B : ℝ := w2 * max k20 0 + max k30 0 + 1
  set γ : ℝ := 1 - α * c_μ / 2
  have hγ_mem : γ ∈ Set.Ioo (0 : ℝ) 1 := by
    have hmul : α * c_μ ≤ 1 := (le_div_iff₀ hcμ).mp hα_cμ
    simp only [γ]
    exact ⟨by linarith, by linarith [mul_pos hα0 hcμ]⟩
  refine ⟨w1, one_div_pos.mpr hu3, w2, div_pos hu2 hu3, B, by positivity, γ, hγ_mem, ?_⟩
  intro δ R e1 e2 e3 hδ0 hδ_max hR0 he1 he2 he3 hstep1 hstep2 hstep3
  dsimp only [δ_max] at hδ_max
  simp only [le_min_iff] at hδ_max
  obtain ⟨hδ_21, hδ_31, hδ_22, hδ_32, hδ_33⟩ := hδ_max
  have hrow1 : 1 - α * c_μ + u2 * (δ * k21) + u3 * (α * a31 + δ * k31) ≤ γ := by
    have h1 : c2 * δ * k21 ≤ c_μ / 6 := by
      have hm := (le_div_iff₀ (by positivity : 0 < 6 * c2 * k21 + 1)).mp hδ_21
      have _h1_eq : δ * (6 * c2 * k21 + 1) = 6 * (c2 * δ * k21) + δ := by ring
      linarith
    have h2 : c3 * α ^ 2 * a31 ≤ c_μ / 6 := by
      have hm := (le_div_iff₀ (by positivity : 0 < 6 * c3 * a31 + 1)).mp hα_31
      have _h2_eq : α * (6 * c3 * a31 + 1) = 6 * (c3 * α * a31) + α := by ring
      have hle : c3 * α ^ 2 * a31 ≤ c3 * α * a31 := by
        rw [sq]
        calc c3 * (α * α) * a31 = (c3 * a31 * α) * α := by ring
          _ ≤ (c3 * a31 * α) * 1 := mul_le_mul_of_nonneg_left hα1 (by positivity)
          _ = c3 * α * a31 := by ring
      linarith
    have h3 : c3 * α * δ * k31 ≤ c_μ / 6 := by
      have hm := (le_div_iff₀ (by positivity : 0 < 6 * c3 * k31 + 1)).mp hδ_31
      have _h3_eq : δ * (6 * c3 * k31 + 1) = 6 * (c3 * δ * k31) + δ := by ring
      have hle : c3 * α * δ * k31 ≤ c3 * δ * k31 := by
        simpa only [mul_assoc, mul_comm α (δ * k31)] using
          mul_le_of_le_one_right (by positivity : 0 ≤ c3 * δ * k31) hα1
      linarith
    have hexp :
        1 - α * c_μ + u2 * (δ * k21) + u3 * (α * a31 + δ * k31) =
          γ - α * (c_μ / 2 - c2 * δ * k21 - c3 * α ^ 2 * a31 - c3 * α * δ * k31) := by
      simp only [u2, u3, γ]; ring
    rw [hexp]
    linarith [mul_nonneg hα0.le (by linarith :
      0 ≤ c_μ / 2 - c2 * δ * k21 - c3 * α ^ 2 * a31 - c3 * α * δ * k31)]
  have hrow2 : α * a12 + u2 * (σ + δ * k22) + u3 * (a32 + α * b32 + δ * k32) ≤ γ * u2 := by
    have hcs : c2 * s = 4 * a12' := div_mul_cancel₀ _ hs.ne'
    have hk22_le : c2 * δ * k22 ≤ a12' := by
      have hm := (le_div_iff₀ (by positivity : 0 < 4 * k22 + 1)).mp hδ_22
      have _h22_eq : δ * (4 * k22 + 1) = 4 * (δ * k22) + δ := by ring
      have hdk : δ * k22 ≤ s / 4 := by linarith
      calc c2 * δ * k22 = c2 * (δ * k22) := by ring
        _ ≤ c2 * (s / 4) := mul_le_mul_of_nonneg_left hdk hc2.le
        _ = a12' := by linarith
    have hk32_le : δ * k32 ≤ 1 := by
      have hm := (le_div_iff₀ (by positivity : 0 < k32 + 1)).mp hδ_32
      have _h32_eq : δ * (k32 + 1) = δ * k32 + δ := by ring
      linarith
    have hα_le : α * (c3 * (a32 + b32 + 1) + c2 * c_μ / 2) ≤ a12' :=
      (le_div_iff₀ (by positivity : 0 < c3 * (a32 + b32 + 1) + c2 * c_μ / 2)).mp hα_32
    have hsub32 : a32 + α * b32 + δ * k32 ≤ a32 + b32 + 1 := by
      linarith [mul_le_of_le_one_left hb32 hα1]
    have hmul32 : c3 * α * (a32 + α * b32 + δ * k32) ≤ c3 * α * (a32 + b32 + 1) :=
      mul_le_mul_of_nonneg_left hsub32 (mul_nonneg hc3.le hα0.le)
    have hinner :
        a12 + c2 * δ * k22 + c3 * α * (a32 + α * b32 + δ * k32) + c2 * c_μ / 2 * α ≤ c2 * s := by
      have _hα_exp : c3 * α * (a32 + b32 + 1) + c2 * c_μ / 2 * α ≤ a12' := by linarith
      have _ha12_le : a12 ≤ a12' := by simp only [a12']; linarith
      linarith
    have hσs : σ = 1 - s := by simp [s]
    have hdiff :
        γ * u2 - (α * a12 + u2 * (σ + δ * k22) + u3 * (a32 + α * b32 + δ * k32)) =
          α * (c2 * s - (a12 + c2 * δ * k22 + c3 * α * (a32 + α * b32 + δ * k32) +
            c2 * c_μ / 2 * α)) := by
      rw [hσs]
      simp only [u2, u3, γ]
      ring
    linarith [mul_nonneg hα0.le (sub_nonneg.mpr hinner)]
  have hrow3 : u2 * α + u3 * (σ + α * b33 + δ * k33) ≤ γ * u3 := by
    have hcs : c3 * s = 4 * c2 := div_mul_cancel₀ _ hs.ne'
    have hk33_le : δ * k33 ≤ s / 4 := by
      have hm := (le_div_iff₀ (by positivity : 0 < 4 * k33 + 1)).mp hδ_33
      have _h33_eq : δ * (4 * k33 + 1) = 4 * (δ * k33) + δ := by ring
      linarith
    have hα33_le : α * (b33 + c_μ / 2) ≤ s / 4 := by
      have hm := (le_div_iff₀ (by positivity : 0 < 4 * b33 + 2 * c_μ)).mp hα_33
      have _h33_eq : α * (4 * b33 + 2 * c_μ) = 4 * (α * (b33 + c_μ / 2)) := by ring
      linarith
    have hinner : c2 + c3 * (δ * k33) + c3 * (α * (b33 + c_μ / 2)) ≤ c3 * s := by
      have h1 : c3 * (δ * k33) ≤ c3 * (s / 4) := mul_le_mul_of_nonneg_left hk33_le hc3.le
      have h2 : c3 * (α * (b33 + c_μ / 2)) ≤ c3 * (s / 4) :=
        mul_le_mul_of_nonneg_left hα33_le hc3.le
      linarith
    have hσs : σ = 1 - s := by simp [s]
    have hdiff :
        γ * u3 - (u2 * α + u3 * (σ + α * b33 + δ * k33)) =
          α ^ 2 * (c3 * s - (c2 + c3 * (δ * k33) + c3 * (α * (b33 + c_μ / 2)))) := by
      rw [hσs]
      simp only [u2, u3, γ]
      ring
    linarith [mul_nonneg (sq_nonneg α) (sub_nonneg.mpr hinner)]
  have hV_step : ∀ t : ℕ,
      let V := fun s ↦ w1 * e1 s + w2 * e2 s + e3 s
      V (t + 1) ≤ γ * V t + B * δ * R := fun t ↦ by
    have hU :
        e1 (t + 1) + u2 * e2 (t + 1) + u3 * e3 (t + 1) ≤
          γ * (e1 t + u2 * e2 t + u3 * e3 t) + (u2 * k20 + u3 * k30) * δ * R := by
      have h1 := hstep1 t
      have h2 := mul_le_mul_of_nonneg_left (hstep2 t) hu2.le
      have h3 := mul_le_mul_of_nonneg_left (hstep3 t) hu3.le
      have hc1 : (1 - α * c_μ + u2 * (δ * k21) + u3 * (α * a31 + δ * k31)) * e1 t ≤
          γ * e1 t := mul_le_mul_of_nonneg_right hrow1 (he1 t)
      have hc2' :
          (α * a12 + u2 * (σ + δ * k22) + u3 * (a32 + α * b32 + δ * k32)) * e2 t ≤
            (γ * u2) * e2 t := mul_le_mul_of_nonneg_right hrow2 (he2 t)
      have hc3' : (u2 * α + u3 * (σ + α * b33 + δ * k33)) * e3 t ≤ (γ * u3) * e3 t :=
        mul_le_mul_of_nonneg_right hrow3 (he3 t)
      linarith
    have hV_eq : ∀ s : ℕ, w1 * e1 s + w2 * e2 s + e3 s =
        (1 / u3) * (e1 s + u2 * e2 s + u3 * e3 s) := fun s ↦ by
      simp only [w1, w2]
      have hu3_ne : u3 ≠ 0 := hu3.ne'
      field_simp
    have hB_mul : (u2 * k20 + u3 * k30) * δ * R ≤ u3 * (B * δ * R) := by
      have hcoef : u2 * k20 + u3 * k30 ≤ u3 * B := by
        have hk20_le : u2 * k20 ≤ u2 * max k20 0 :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) hu2.le
        have hk30_le : u3 * k30 ≤ u3 * max k30 0 :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) hu3.le
        have hid : u3 * B = u2 * max k20 0 + u3 * max k30 0 + u3 := by
          simp only [B, w2]
          have hu3_ne : u3 ≠ 0 := hu3.ne'
          field_simp
        linarith
      calc (u2 * k20 + u3 * k30) * δ * R = (u2 * k20 + u3 * k30) * (δ * R) := by ring
        _ ≤ (u3 * B) * (δ * R) := mul_le_mul_of_nonneg_right hcoef (mul_nonneg hδ0 hR0)
        _ = u3 * (B * δ * R) := by ring
    dsimp only
    rw [hV_eq (t + 1), hV_eq t]
    have hU' : e1 (t + 1) + u2 * e2 (t + 1) + u3 * e3 (t + 1) ≤
        γ * (e1 t + u2 * e2 t + u3 * e3 t) + u3 * (B * δ * R) := by linarith
    have hscaled := mul_le_mul_of_nonneg_left hU' (one_div_nonneg.mpr hu3.le)
    have hr : (1 / u3) * (γ * (e1 t + u2 * e2 t + u3 * e3 t) + u3 * (B * δ * R)) =
        γ * ((1 / u3) * (e1 t + u2 * e2 t + u3 * e3 t)) + B * δ * R := by
      have hu3_ne : u3 ≠ 0 := hu3.ne'
      field_simp
    rwa [hr] at hscaled
  intro t
  refine ⟨hV_step t, ?_⟩
  have hnonneg_d : 0 ≤ B * δ * R := mul_nonneg (mul_nonneg (by positivity) hδ0) hR0
  have hunroll := affine_geometric_unroll (V := fun s ↦ w1 * e1 s + w2 * e2 s + e3 s)
    hγ_mem.1.le hγ_mem.2 hnonneg_d hV_step t
  rwa [show B * δ * R / (1 - γ) = B / (1 - γ) * δ * R by ring] at hunroll

end SmallGainInduction

/-! ### 5. Convergence Theorems for Difference and State Quantization -/

section MainConvergence

private lemma qgtStepX_eq_consensusStep_add {V E : Type*} [Fintype V] [AddCommGroup E]
    [Module ℝ E] (W : V → V → ℝ) (msg : E → E → E) (α : ℝ) (x z : V → E) (i : V) :
    qgtStepX W msg α x z i = consensusStep W x i - α • z i + msgPert W msg x i := by
  simp only [qgtStepX_apply, consensusStep, msgPert, smul_sub, Finset.sum_sub_distrib]
  abel

private lemma qgtStepZ_eq_consensusStep_add {V E : Type*} [Fintype V] [AddCommGroup E]
    [Module ℝ E] (W : V → V → ℝ) (msg : E → E → E) (g : V → E → E)
    (x xNext z : V → E) (i : V) :
    qgtStepZ W msg g x xNext z i =
      consensusStep W z i + (g i (xNext i) - g i (x i)) + msgPert W msg z i := by
  simp only [qgtStepZ_apply, consensusStep, msgPert, smul_sub, Finset.sum_sub_distrib]
  abel

private lemma sqrt_nodeNormSq_sub_const_le {V E : Type*} [Fintype V] [Nonempty V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u : V → E) (c : E) :
    Real.sqrt (nodeNormSq (fun i ↦ u i - c)) ≤
      Real.sqrt (Fintype.card V : ℝ) * ‖nodeMean u - c‖ +
        Real.sqrt (nodeNormSq (fun i ↦ u i - nodeMean u)) := by
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [nodeNormSq_sub_const_eq u c]
  set s1 : ℝ := Real.sqrt (Fintype.card V : ℝ)
  set s2 : ℝ := Real.sqrt (nodeNormSq (fun i ↦ u i - nodeMean u))
  have hsq1 : (Fintype.card V : ℝ) = s1 ^ 2 := (Real.sq_sqrt hn_pos.le).symm
  have hsq2 : nodeNormSq (fun i ↦ u i - nodeMean u) = s2 ^ 2 :=
    (Real.sq_sqrt (nodeNormSq_nonneg _)).symm
  rw [hsq1, hsq2]
  have hnn : 0 ≤ Real.sqrt (Fintype.card V : ℝ) *
      (‖nodeMean u - c‖ * Real.sqrt (nodeNormSq (fun i ↦ u i - nodeMean u))) := by
    positivity
  nlinarith

private lemma sqrt_card_mul_norm_nodeMean_grad_le {V E : Type*} [Fintype V] [Nonempty V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L : ℝ} (hL : 0 ≤ L)
    {g : V → E → E} (hg : ∀ i : V, ∀ u v : E, ‖g i u - g i v‖ ≤ L * ‖u - v‖)
    {x_star : E} (hx_star : ∑ i : V, g i x_star = 0)
    (x z : V → E) (hz : ∑ i : V, z i = ∑ i : V, g i (x i)) :
    Real.sqrt (Fintype.card V : ℝ) * ‖nodeMean z‖ ≤
      L * Real.sqrt (Fintype.card V : ℝ) * ‖nodeMean x - x_star‖ +
        L * Real.sqrt (nodeNormSq (fun i ↦ x i - nodeMean x)) := by
  set n : ℝ := (Fintype.card V : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_sub : ∑ i : V, z i = ∑ i : V, (g i (x i) - g i x_star) := by
    rw [hz, Finset.sum_sub_distrib, hx_star, sub_zero]
  have hnorm_sum : ‖∑ i : V, z i‖ ^ 2 ≤ n * (L ^ 2 * nodeNormSq (fun i ↦ x i - x_star)) := by
    rw [hsum_sub]
    refine (norm_sum_sq_le_card_mul_nodeNormSq (fun i ↦ g i (x i) - g i x_star)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hn_pos.le
    rw [nodeNormSq_apply, nodeNormSq_apply, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hg i (x i) x_star) 2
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
          mul_le_mul_of_nonneg_left (sqrt_nodeNormSq_sub_const_le x x_star) hL
    _ = L * Real.sqrt n * ‖nodeMean x - x_star‖ +
          L * Real.sqrt (nodeNormSq (fun i ↦ x i - nodeMean x)) := by ring

private lemma lyapunov_pointwise_dist_le {V E : Type*} [Fintype V] [NormedAddCommGroup E]
    [Module ℝ E] {w1 w2 γ B δ R V0 : ℝ} (hw1 : 0 < w1) (hw2 : 0 < w2) (hγ0 : 0 ≤ γ)
    (hδ : 0 ≤ δ) (hR : 0 ≤ R)
    (x : V → E) (x_star : E) (e3 : ℝ) (he3 : 0 ≤ e3) (t : ℕ)
    (hV : w1 * ‖nodeMean x - x_star‖ +
        w2 * Real.sqrt (nodeNormSq (fun j ↦ x j - nodeMean x)) + e3 ≤
      γ ^ t * V0 + (B / (1 - γ)) * δ * R) (i : V) :
    ‖x i - x_star‖ ≤
      ((1 / w1 + 1 / w2) * V0 + 1) * γ ^ t +
        ((1 / w1 + 1 / w2) * (B / (1 - γ)) + 1) * δ * R := by
  set e1 := ‖nodeMean x - x_star‖
  set e2 := Real.sqrt (nodeNormSq (fun j ↦ x j - nodeMean x))
  have he1_le : e1 ≤ (1 / w1) * (w1 * e1 + w2 * e2 + e3) := by
    have h1 : w1 * e1 ≤ w1 * e1 + w2 * e2 + e3 := by
      linarith [mul_nonneg hw2.le (Real.sqrt_nonneg (nodeNormSq (fun j ↦ x j - nodeMean x)))]
    rw [one_div, inv_mul_eq_div]
    exact (le_div_iff₀' hw1).mpr h1
  have he2_le : e2 ≤ (1 / w2) * (w1 * e1 + w2 * e2 + e3) := by
    have h2 : w2 * e2 ≤ w1 * e1 + w2 * e2 + e3 := by
      linarith [mul_nonneg hw1.le (norm_nonneg (nodeMean x - x_star))]
    rw [one_div, inv_mul_eq_div]
    exact (le_div_iff₀' hw2).mpr h2
  have htri : ‖x i - x_star‖ ≤ e2 + e1 := by
    have h1 := norm_apply_le_sqrt_nodeNormSq (fun j ↦ x j - nodeMean x) i
    have h2 : ‖x i - x_star‖ ≤ ‖x i - nodeMean x‖ + ‖nodeMean x - x_star‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le (x i - nodeMean x) (nodeMean x - x_star)
    linarith
  have hmul := mul_le_mul_of_nonneg_left hV (by positivity : 0 ≤ 1 / w1 + 1 / w2)
  have hC_le : ((1 / w1 + 1 / w2) * V0) * γ ^ t ≤ ((1 / w1 + 1 / w2) * V0 + 1) * γ ^ t :=
    mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hγ0 t)
  have hB_le : ((1 / w1 + 1 / w2) * (B / (1 - γ))) * (δ * R) ≤
      ((1 / w1 + 1 / w2) * (B / (1 - γ)) + 1) * δ * R := by
    rw [mul_assoc (((1 / w1 + 1 / w2) * (B / (1 - γ))) + 1) δ R]
    exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hδ hR)
  have _hid : (1 / w1 + 1 / w2) * (γ ^ t * V0 + B / (1 - γ) * δ * R) =
      ((1 / w1 + 1 / w2) * V0) * γ ^ t + ((1 / w1 + 1 / w2) * (B / (1 - γ))) * (δ * R) := by ring
  linarith

private lemma dgt_sigma_bounds {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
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

private lemma dgt_three_error_base_steps {V E : Type*} [Fintype V] [Nonempty V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) {w : ℝ} (hw0 : 0 < w) (hw2 : w * G.maxLapEigenvalue < 2)
    {L : ℝ} (hL_pos : 0 < L) {f : V → E → ℝ} {g : V → E → E}
    (hf : ∀ i : V, HasLipschitzGrad L (f i) (g i))
    {μ : ℝ} (hμ : 0 < μ) (hF : StrongConvexOn Set.univ μ (fun u : E ↦ ∑ i : V, f i u))
    (x_star : E) (hx_star : ∑ i : V, g i x_star = 0)
    (msg : E → E → E)
    (hmsg : ∀ u : V → E, ∑ i : V, ∑ j : V, graphWeightMatrix G w i j • msg (u i) (u j) = 0)
    {α : ℝ} (hα0 : 0 < α) (hαL : α ≤ 1 / L) (x₀ : V → E) :
    let W := graphWeightMatrix G w
    let traj := qgtTrajectory W msg α g x₀ (fun i ↦ g i (x₀ i))
    let σ : ℝ := if Fintype.card V = 1 then 0 else consensusRate G w
    let n : ℝ := (Fintype.card V : ℝ)
    let e1 : ℕ → ℝ := fun t ↦ ‖nodeMean (traj t).1 - x_star‖
    let e2 : ℕ → ℝ := fun t ↦ Real.sqrt (nodeNormSq (fun i ↦ (traj t).1 i - nodeMean (traj t).1))
    let e3 : ℕ → ℝ := fun t ↦ Real.sqrt (nodeNormSq (fun i ↦ (traj t).2 i - nodeMean (traj t).2))
    (0 ≤ σ ∧ σ < 1) ∧
    (∀ t : ℕ, e1 (t + 1) ≤ (1 - α * (μ / n)) * e1 t + α * (L / Real.sqrt n) * e2 t) ∧
    (∀ t : ℕ, e2 (t + 1) ≤ σ * e2 t + α * e3 t +
      Real.sqrt (nodeNormSq (msgPert W msg (traj t).1))) ∧
    (∀ t : ℕ, e3 (t + 1) ≤ α * (L ^ 2 * Real.sqrt n) * e1 t + (2 * L + α * L ^ 2) * e2 t +
      (σ + α * L) * e3 t + L * Real.sqrt (nodeNormSq (msgPert W msg (traj t).1)) +
      Real.sqrt (nodeNormSq (msgPert W msg (traj t).2))) := by
  intro W traj σ n e1 e2 e3
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hσ_bounds : 0 ≤ σ ∧ σ < 1 := dgt_sigma_bounds G hG hw0 hw2
  have hz_sum : ∀ t : ℕ, ∑ i : V, (traj t).2 i = ∑ i : V, g i ((traj t).1 i) := fun t ↦ by
    have hinv := sum_qgtTrajectory_z_sub_grad W msg α g x₀ (fun i ↦ g i (x₀ i)) hmsg t
    rw [sub_self] at hinv
    exact sub_eq_zero.mp hinv
  have hmean_z_eq : ∀ t : ℕ, nodeMean (traj t).2 = nodeMean (fun i ↦ g i ((traj t).1 i)) :=
    fun t ↦ by simp only [nodeMean_apply, hz_sum t]
  have hmean_z_bound : ∀ t : ℕ, Real.sqrt n * ‖nodeMean (traj t).2‖ ≤
      L * Real.sqrt n * e1 t + L * e2 t := fun t ↦
    sqrt_card_mul_norm_nodeMean_grad_le hL_pos.le (fun i u v ↦ (hf i).lipschitz u v) hx_star
      (traj t).1 (traj t).2 (hz_sum t)
  have he1_step : ∀ t : ℕ,
      e1 (t + 1) ≤ (1 - α * (μ / n)) * e1 t + α * (L / Real.sqrt n) * e2 t := fun t ↦ by
    set x_t := (traj t).1
    set z_t := (traj t).2
    set xm := nodeMean x_t
    have hF_deriv : ∀ u : E, HasFDerivAt (fun y : E ↦ ∑ i : V, f i y)
        (innerSL ℝ (∑ i : V, g i u)) u := fun u ↦ by
      rw [map_sum]
      convert HasFDerivAt.sum fun i (_ : i ∈ (Finset.univ : Finset V)) ↦
        (hf i).hasFDerivAt u using 1
      ext y
      simp
    have hF_lip : ∀ u v : E, ‖(∑ i : V, g i u) - ∑ i : V, g i v‖ ≤ (n * L) * ‖u - v‖ :=
      fun u v ↦ by
        rw [← Finset.sum_sub_distrib]
        calc ‖∑ i : V, (g i u - g i v)‖
              ≤ ∑ i : V, ‖g i u - g i v‖ := norm_sum_le _ _
          _ ≤ ∑ _i : V, L * ‖u - v‖ := Finset.sum_le_sum fun i _ ↦ (hf i).lipschitz u v
          _ = (n * L) * ‖u - v‖ := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
    have hF_smooth : HasLipschitzGrad (n * L) (fun y : E ↦ ∑ i : V, f i y)
        (fun u : E ↦ ∑ i : V, g i u) := ⟨mul_nonneg hn_pos.le hL_pos.le, hF_deriv, hF_lip⟩
    have hL_sum_pos : 0 < n * L := mul_pos hn_pos hL_pos
    have hαn_nonneg : 0 ≤ α / n := div_nonneg hα0.le hn_pos.le
    have hμ_le_nL : μ ≤ n * L := hF.le_of_hasLipschitzGrad hF_smooth
    have hαn_le : α / n ≤ 2 / (μ + n * L) := by
      have h1 : α / n ≤ 1 / (n * L) := by
        rw [div_le_div_iff₀ hn_pos hL_sum_pos]
        have h2 : α * L ≤ 1 := (le_div_iff₀ hL_pos).mp hαL
        nlinarith
      have h2 : 1 / (n * L) ≤ 2 / (μ + n * L) := by
        rw [div_le_div_iff₀ hL_sum_pos (add_pos hμ hL_sum_pos)]
        linarith
      exact h1.trans h2
    have hμαn : μ * (α / n) ≤ 1 := by
      have h1 : α * L ≤ 1 := (le_div_iff₀ hL_pos).mp hαL
      rw [← mul_div_assoc, div_le_one hn_pos]
      nlinarith
    have hcent := norm_gradStep_sub_le_of_strongConvexOn_of_hasLipschitzGrad
      hμ hL_sum_pos hF hF_smooth hαn_nonneg hαn_le hμαn xm x_star
    rw [hx_star, smul_zero, sub_zero] at hcent
    have hmean_next : nodeMean (traj (t + 1)).1 = xm - (α / n) • ∑ i : V, g i (x_t i) := by
      rw [nodeMean_apply, sum_qgtTrajectory_fst_succ W msg α g x₀ (fun i ↦ g i (x₀ i)) hmsg t,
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
      have hsum_lip : ‖∑ i : V, (g i xm - g i (x_t i))‖ ≤
          L * (Real.sqrt n * e2 t) := by
        have h1 : ‖∑ i : V, (g i xm - g i (x_t i))‖ ≤ ∑ i : V, L * ‖xm - x_t i‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ (hf i).lipschitz xm (x_t i))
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
    calc e1 (t + 1)
          ≤ ‖(xm - (α / n) • ∑ i : V, g i xm) - x_star‖ +
              ‖(α / n) • ∑ i : V, (g i xm - g i (x_t i))‖ := by
                simpa only [e1, hsplit] using norm_add_le _ _
      _ ≤ (1 - α * (μ / n)) * e1 t + α * (L / Real.sqrt n) * e2 t := by
            have hcent' :
                ‖(xm - (α / n) • ∑ i : V, g i xm) - x_star‖ ≤ (1 - α * (μ / n)) * e1 t := by
              rwa [show 1 - μ * (α / n) = 1 - α * (μ / n) by ring] at hcent
            exact add_le_add hcent' hpert_mean
  have hcons_bound : ∀ u : V → E,
      Real.sqrt (nodeNormSq (fun i ↦ consensusStep W u i - nodeMean u)) ≤
        σ * Real.sqrt (nodeNormSq (fun i ↦ u i - nodeMean u)) := fun u ↦ by
    by_cases h1 : Fintype.card V = 1
    · have hzero : ∀ v : V → E, nodeNormSq (fun i ↦ v i - nodeMean v) = 0 := fun v ↦ by
        rw [nodeNormSq_apply]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have huniq : ∀ j : V, j = i := fun j ↦ Fintype.card_le_one_iff.mp h1.le j i
        have hmean_eq : nodeMean v = v i := by
          rw [nodeMean_apply, Finset.sum_eq_single i (fun j _ hj ↦ absurd (huniq j) hj)
            (fun hi ↦ absurd (Finset.mem_univ i) hi), h1]
          simp
        rw [hmean_eq, sub_self, norm_zero, sq, mul_zero]
      have hcw := hzero (consensusStep W u)
      rw [nodeMean_consensusStep (isWeightBalanced_graphWeightMatrix G hw0.le).2 u] at hcw
      rw [hzero u, hcw, Real.sqrt_zero, mul_zero]
    · simp only [σ, h1, ↓reduceIte]
      refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (consensusRate_nonneg G w) (Real.sqrt_nonneg _), ?_⟩
      rw [mul_pow, Real.sq_sqrt (nodeNormSq_nonneg _)]
      exact nodeNormSq_consensusStep_sub_mean_le G hw0.le u
  have he2_step : ∀ t : ℕ, e2 (t + 1) ≤
      σ * e2 t + α * e3 t + Real.sqrt (nodeNormSq (msgPert W msg (traj t).1)) := fun t ↦ by
    set x_t := (traj t).1
    set z_t := (traj t).2
    have hdecomp :
        (fun i : V ↦ (traj (t + 1)).1 i - nodeMean (traj (t + 1)).1) =
          (fun i : V ↦ consensusStep W x_t i - nodeMean x_t) +
            ((-α) • (fun i : V ↦ z_t i - nodeMean z_t) + msgPert W msg x_t) := by
      ext i
      have hm : nodeMean (traj (t + 1)).1 = nodeMean x_t - α • nodeMean z_t := by
        rw [nodeMean_apply, sum_qgtTrajectory_fst_succ W msg α g x₀ (fun i ↦ g i (x₀ i)) hmsg t,
          smul_sub, smul_comm, ← nodeMean_apply, ← nodeMean_apply]
      change (traj (t + 1)).1 i - nodeMean (traj (t + 1)).1 =
        (consensusStep W x_t i - nodeMean x_t) +
          (((-α) • (z_t i - nodeMean z_t)) + msgPert W msg x_t i)
      rw [hm]
      simp only [traj, qgtTrajectory_succ, qgtStepX_eq_consensusStep_add, neg_smul, smul_sub]
      abel
    rw [show e2 (t + 1) = Real.sqrt (nodeNormSq (fun i ↦ (traj (t + 1)).1 i -
      nodeMean (traj (t + 1)).1)) from rfl, hdecomp]
    have htri1 := sqrt_nodeNormSq_add_le (fun i ↦ consensusStep W x_t i - nodeMean x_t)
      ((-α) • (fun i ↦ z_t i - nodeMean z_t) + msgPert W msg x_t)
    have htri2 := sqrt_nodeNormSq_add_le
      ((-α) • (fun i ↦ z_t i - nodeMean z_t)) (msgPert W msg x_t)
    rw [sqrt_nodeNormSq_smul, abs_neg, abs_of_pos hα0] at htri2
    linarith [hcons_bound x_t]
  have he3_step : ∀ t : ℕ, e3 (t + 1) ≤
      α * (L ^ 2 * Real.sqrt n) * e1 t + (2 * L + α * L ^ 2) * e2 t + (σ + α * L) * e3 t +
        L * Real.sqrt (nodeNormSq (msgPert W msg (traj t).1)) +
        Real.sqrt (nodeNormSq (msgPert W msg (traj t).2)) := fun t ↦ by
    set x_t := (traj t).1
    set z_t := (traj t).2
    set x_next := (traj (t + 1)).1
    set dg : V → E := fun i ↦ g i (x_next i) - g i (x_t i)
    have hxdiff_decomp :
        x_next - x_t =
          ((fun i : V ↦ consensusStep W x_t i - nodeMean x_t) -
            (fun i : V ↦ x_t i - nodeMean x_t)) +
            ((-α) • (fun i : V ↦ z_t i - nodeMean z_t) +
              ((-α) • (fun _ : V ↦ nodeMean z_t) + msgPert W msg x_t)) := by
      ext i
      change x_next i - x_t i =
        ((consensusStep W x_t i - nodeMean x_t) - (x_t i - nodeMean x_t)) +
          (((-α) • (z_t i - nodeMean z_t)) + (((-α) • nodeMean z_t) + msgPert W msg x_t i))
      simp only [x_next, traj, qgtTrajectory_succ, qgtStepX_eq_consensusStep_add,
        neg_smul, smul_sub]
      abel
    have hxdiff_norm : Real.sqrt (nodeNormSq (x_next - x_t)) ≤
        α * L * Real.sqrt n * e1 t + (2 + α * L) * e2 t + α * e3 t +
          Real.sqrt (nodeNormSq (msgPert W msg x_t)) := by
      rw [hxdiff_decomp]
      have h1 := sqrt_nodeNormSq_add_le
        ((fun i : V ↦ consensusStep W x_t i - nodeMean x_t) - (fun i : V ↦ x_t i - nodeMean x_t))
        ((-α) • (fun i : V ↦ z_t i - nodeMean z_t) +
          ((-α) • (fun _ : V ↦ nodeMean z_t) + msgPert W msg x_t))
      have h2 := sqrt_nodeNormSq_sub_le (fun i : V ↦ consensusStep W x_t i - nodeMean x_t)
        (fun i : V ↦ x_t i - nodeMean x_t)
      have h3 := sqrt_nodeNormSq_add_le ((-α) • (fun i : V ↦ z_t i - nodeMean z_t))
        ((-α) • (fun _ : V ↦ nodeMean z_t) + msgPert W msg x_t)
      have h4 := sqrt_nodeNormSq_add_le
        ((-α) • (fun _ : V ↦ nodeMean z_t)) (msgPert W msg x_t)
      rw [sqrt_nodeNormSq_smul, abs_neg, abs_of_pos hα0] at h3 h4
      have hconst_mz : Real.sqrt (nodeNormSq (fun _ : V ↦ nodeMean z_t)) =
          Real.sqrt n * ‖nodeMean z_t‖ := by
        rw [nodeNormSq_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          Real.sqrt_mul hn_pos.le, Real.sqrt_sq (norm_nonneg _)]
      have hcons_le : Real.sqrt (nodeNormSq (fun i ↦ consensusStep W x_t i - nodeMean x_t)) ≤
          1 * e2 t :=
        (hcons_bound x_t).trans (mul_le_mul_of_nonneg_right hσ_bounds.2.le (Real.sqrt_nonneg _))
      have hmz : α * (Real.sqrt n * ‖nodeMean z_t‖) ≤ α * (L * Real.sqrt n * e1 t + L * e2 t) :=
        mul_le_mul_of_nonneg_left (hmean_z_bound t) hα0.le
      rw [hconst_mz] at h4
      linarith
    have hdg_norm : Real.sqrt (nodeNormSq dg) ≤ L * Real.sqrt (nodeNormSq (x_next - x_t)) := by
      have hsq : nodeNormSq dg ≤ (L * Real.sqrt (nodeNormSq (x_next - x_t))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (nodeNormSq_nonneg _), nodeNormSq_apply, nodeNormSq_apply,
          Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) ((hf i).lipschitz (x_next i) (x_t i)) 2
      exact Real.sqrt_le_iff.mpr ⟨mul_nonneg hL_pos.le (Real.sqrt_nonneg _), hsq⟩
    have hz_decomp :
        (fun i : V ↦ (traj (t + 1)).2 i - nodeMean (traj (t + 1)).2) =
          (fun i : V ↦ consensusStep W z_t i - nodeMean z_t) +
            ((fun i : V ↦ dg i - nodeMean dg) + msgPert W msg z_t) := by
      ext i
      have hmz_next : nodeMean (traj (t + 1)).2 = nodeMean z_t + nodeMean dg := by
        rw [hmean_z_eq (t + 1), hmean_z_eq t]
        simp only [nodeMean_apply, dg, Finset.sum_sub_distrib, smul_sub]
        abel
      change (traj (t + 1)).2 i - nodeMean (traj (t + 1)).2 =
        (consensusStep W z_t i - nodeMean z_t) + ((dg i - nodeMean dg) + msgPert W msg z_t i)
      rw [hmz_next]
      simp only [traj, qgtTrajectory_succ, qgtStepZ_eq_consensusStep_add, dg, x_next]
      abel
    rw [show e3 (t + 1) = Real.sqrt (nodeNormSq (fun i ↦ (traj (t + 1)).2 i -
      nodeMean (traj (t + 1)).2)) from rfl, hz_decomp]
    have hz1 := sqrt_nodeNormSq_add_le (fun i ↦ consensusStep W z_t i - nodeMean z_t)
      ((fun i : V ↦ dg i - nodeMean dg) + msgPert W msg z_t)
    have hz2 := sqrt_nodeNormSq_add_le (fun i ↦ dg i - nodeMean dg) (msgPert W msg z_t)
    have hz_proj := sqrt_nodeNormSq_sub_mean_le dg
    have hcons_z := hcons_bound z_t
    have hLdx : L * Real.sqrt (nodeNormSq (x_next - x_t)) ≤
        L * (α * L * Real.sqrt n * e1 t + (2 + α * L) * e2 t + α * e3 t +
          Real.sqrt (nodeNormSq (msgPert W msg x_t))) :=
      mul_le_mul_of_nonneg_left hxdiff_norm hL_pos.le
    linarith
  exact ⟨hσ_bounds, he1_step, he2_step, he3_step⟩

/-- **Main Convergence Theorem A (Exact Geometric Convergence under Difference Quantization)**:
On a connected simple graph `G` (`[Nonempty V]`) with weight matrix `graphWeightMatrix G w`
(`0 < w`, `w * G.maxLapEigenvalue < 2`), `L`-smooth local objectives `f i` with gradients `g i`,
`μ`-strongly convex global sum `∑ i, f i` with stationary minimizer `x_star`
(`∑ i, g i x_star = 0`), and any odd `δ`-sector quantizer `q` with sufficiently small `(δ, α)` and
gradient initialization `z₀ i = g i (x₀ i)`, the difference-quantized distributed gradient-tracking
trajectory `qgtDiffTrajectory` converges geometrically to `x_star` at every vertex. -/
theorem dgt_diff_quantized_geometric_convergence {V E : Type*} [Fintype V] [Nonempty V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) {w : ℝ} (hw0 : 0 < w) (hw2 : w * G.maxLapEigenvalue < 2)
    {L : ℝ} {f : V → E → ℝ} {g : V → E → E} (hf : ∀ i : V, HasLipschitzGrad L (f i) (g i))
    {μ : ℝ} (hμ : 0 < μ) (hF : StrongConvexOn Set.univ μ (fun u : E ↦ ∑ i : V, f i u))
    (x_star : E) (hx_star : ∑ i : V, g i x_star = 0) :
    ∃ α_max > 0, ∃ δ_max > 0,
      ∀ {α δ : ℝ} {q : E → E}, 0 < α → α ≤ α_max → IsSectorQuantizer δ q → δ ≤ δ_max →
        (∀ u : E, q (-u) = -q u) →
        ∀ x₀ : V → E,
          ∃ C > 0, ∃ γ ∈ Set.Ioo (0 : ℝ) 1,
            ∀ t : ℕ,
              (∀ i : V,
                ‖(qgtDiffTrajectory (graphWeightMatrix G w) q α g x₀
                  (fun j ↦ g j (x₀ j)) t).1 i - x_star‖ ≤ C * γ ^ t) ∧
              ∀ i : V,
                Tendsto (fun s : ℕ ↦
                  (qgtDiffTrajectory (graphWeightMatrix G w) q α g x₀
                    (fun j ↦ g j (x₀ j)) s).1 i)
                  atTop (nhds x_star) := by
  by_cases hsub : Subsingleton E
  · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun {α _ q} _ _ _ _ _ x₀ ↦
      ⟨1, zero_lt_one, 1 / 2, ⟨by norm_num, by norm_num⟩, fun t ↦
        ⟨fun i ↦ by
          rw [Subsingleton.elim ((qgtDiffTrajectory (graphWeightMatrix G w) q α g x₀
            (fun j ↦ g j (x₀ j)) t).1 i) x_star, sub_self, norm_zero]
          positivity,
         fun i ↦ by
          have hx_eq : ∀ s : ℕ, (qgtDiffTrajectory (graphWeightMatrix G w) q α g x₀
              (fun j ↦ g j (x₀ j)) s).1 i = x_star := fun _ ↦ Subsingleton.elim _ _
          simp only [hx_eq, tendsto_const_nhds]⟩⟩⟩
  have hntE : Nontrivial E := not_subsingleton_iff_nontrivial.mp hsub
  set n : ℝ := (Fintype.card V : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  set L' : ℝ := max L (μ / n)
  have hL'_pos : 0 < L' := lt_of_lt_of_le (div_pos hμ hn_pos) (le_max_right L (μ / n))
  have hf' : ∀ i : V, HasLipschitzGrad L' (f i) (g i) :=
    fun i ↦ (hf i).mono (le_max_left L (μ / n))
  set σ : ℝ := if Fintype.card V = 1 then 0 else consensusRate G w
  have hσ_lt : σ < 1 := (dgt_sigma_bounds G hG hw0 hw2).2
  set K_diff : ℝ := 2 * w * n
  have hK_nonneg : 0 ≤ K_diff := by positivity
  obtain ⟨α_sg, hα_sg, δ_max, hδ_max, hsg⟩ :=
    three_error_lyapunov_geometric_bound (c_μ := μ / n) (σ := σ)
      (a12 := L' / Real.sqrt n) (a31 := L' ^ 2 * Real.sqrt n) (a32 := 2 * L')
      (b32 := L' ^ 2) (b33 := L')
      (k20 := 0) (k21 := 0) (k22 := K_diff) (k30 := 0) (k31 := 0)
      (k32 := L' * K_diff) (k33 := K_diff)
      (div_pos hμ hn_pos) hσ_lt (by positivity) (by positivity) (by positivity)
      (by positivity) hL'_pos.le le_rfl hK_nonneg le_rfl (mul_nonneg hL'_pos.le hK_nonneg)
      hK_nonneg
  refine ⟨min α_sg (1 / L'), lt_min hα_sg (one_div_pos.mpr hL'_pos), δ_max, hδ_max, ?_⟩
  intro α δ q hα0 hα_max hq hδ_le hq_odd x₀
  have hα_sg' : α ≤ α_sg := hα_max.trans (min_le_left _ _)
  have hα_L' : α ≤ 1 / L' := hα_max.trans (min_le_right _ _)
  obtain ⟨w1, hw1, w2, hw2_w, B, _, γ, hγ_mem, hlyap⟩ := hsg hα0 hα_sg'
  set W := graphWeightMatrix G w
  have hmsg : ∀ u : V → E, ∑ i : V, ∑ j : V, W i j • diffMsg q (u i) (u j) = 0 := fun u ↦ by
    simp_rw [diffMsg_apply]
    let S : E := ∑ i : V, ∑ j : V, W i j • q (u j - u i)
    have hS_neg : S = -S := by
      calc S = ∑ j : V, ∑ i : V, W i j • q (u j - u i) := Finset.sum_comm
        _ = ∑ i : V, ∑ j : V, W i j • (-q (u j - u i)) :=
              Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
                rw [show W j i = W i j by simp [W, graphWeightMatrix_apply, G.adj_comm],
                  show u i - u j = -(u j - u i) by abel, hq_odd]
        _ = -S := by simp only [smul_neg, Finset.sum_neg_distrib, S]
    have h2 : (2 : ℝ) • S = 0 := by rw [two_smul]; nth_rw 2 [hS_neg]; exact add_neg_cancel S
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  obtain ⟨_, he1_b, he2_b, he3_b⟩ :=
    dgt_three_error_base_steps G hG hw0 hw2 hL'_pos hf' hμ hF x_star hx_star (diffMsg q) hmsg
      hα0 hα_L' x₀
  set traj := qgtDiffTrajectory W q α g x₀ (fun i ↦ g i (x₀ i))
  set e1 : ℕ → ℝ := fun t ↦ ‖nodeMean (traj t).1 - x_star‖
  set e2 : ℕ → ℝ := fun t ↦ Real.sqrt (nodeNormSq (fun i ↦ (traj t).1 i - nodeMean (traj t).1))
  set e3 : ℕ → ℝ := fun t ↦ Real.sqrt (nodeNormSq (fun i ↦ (traj t).2 i - nodeMean (traj t).2))
  have hstep2 : ∀ t : ℕ, e2 (t + 1) ≤ δ * 0 * e1 t + (σ + δ * K_diff) * e2 t +
      α * e3 t + δ * 0 * 0 := fun t ↦ by
    have hp := sqrt_nodeNormSq_msgPert_diffMsg_le G hw0.le hq (traj t).1
    have h2 := he2_b t
    change e2 (t + 1) ≤ σ * e2 t + α * e3 t +
      Real.sqrt (nodeNormSq (msgPert W (diffMsg q) (traj t).1)) at h2
    change Real.sqrt (nodeNormSq (msgPert W (diffMsg q) (traj t).1)) ≤ K_diff * δ * e2 t at hp
    linarith
  have hstep3 : ∀ t : ℕ, e3 (t + 1) ≤ (α * (L' ^ 2 * Real.sqrt n) + δ * 0) * e1 t +
      (2 * L' + α * L' ^ 2 + δ * (L' * K_diff)) * e2 t +
      (σ + α * L' + δ * K_diff) * e3 t + δ * 0 * 0 := fun t ↦ by
    have hpx := sqrt_nodeNormSq_msgPert_diffMsg_le G hw0.le hq (traj t).1
    have hpz := sqrt_nodeNormSq_msgPert_diffMsg_le G hw0.le hq (traj t).2
    have h3 := he3_b t
    change e3 (t + 1) ≤ α * (L' ^ 2 * Real.sqrt n) * e1 t + (2 * L' + α * L' ^ 2) * e2 t +
      (σ + α * L') * e3 t + L' * Real.sqrt (nodeNormSq (msgPert W (diffMsg q) (traj t).1)) +
      Real.sqrt (nodeNormSq (msgPert W (diffMsg q) (traj t).2)) at h3
    change Real.sqrt (nodeNormSq (msgPert W (diffMsg q) (traj t).1)) ≤ K_diff * δ * e2 t at hpx
    change Real.sqrt (nodeNormSq (msgPert W (diffMsg q) (traj t).2)) ≤ K_diff * δ * e3 t at hpz
    have hpxL := mul_le_mul_of_nonneg_left hpx hL'_pos.le
    linarith
  have hV_bound := hlyap (e1 := e1) (e2 := e2) (e3 := e3) hq.1 hδ_le le_rfl
    (fun _ ↦ norm_nonneg _) (fun _ ↦ Real.sqrt_nonneg _) (fun _ ↦ Real.sqrt_nonneg _)
    he1_b hstep2 hstep3
  set V0 : ℝ := w1 * e1 0 + w2 * e2 0 + e3 0
  set C : ℝ := (1 / w1 + 1 / w2) * V0 + 1
  refine ⟨C, by positivity, γ, hγ_mem, ?_⟩
  have hpt : ∀ (t : ℕ) (i : V), ‖(traj t).1 i - x_star‖ ≤ C * γ ^ t := fun t i ↦ by
    have hdist := lyapunov_pointwise_dist_le (B := B) hw1 hw2_w hγ_mem.1.le hq.1 le_rfl
      (traj t).1 x_star (e3 t) (Real.sqrt_nonneg _) t (hV_bound t).2 i
    simpa only [mul_zero, add_zero] using hdist
  intro t
  refine ⟨fun i ↦ hpt t i, fun i ↦ ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun s ↦ norm_nonneg _) (fun s ↦ hpt s i) ?_
  simpa only [mul_zero] using
    tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hγ_mem.1.le hγ_mem.2)

/-- **Main Convergence Theorem B (State-Quantized Geometric Convergence & Quantitative
`O(δ * ‖x_star‖)` Residual Bound)**:
Under state quantization (`qgtStateTrajectory`) on a connected simple graph `G` with
`IsSectorQuantizer δ q`, `0 < α ≤ α_max`, `δ ≤ δ_max`, and gradient initialization
`z₀ i = g i (x₀ i)`, there exist constants `C₀, B > 0` and contraction rate `γ ∈ Set.Ioo 0 1`
(independent of `δ`, `q`, `x_star`, and `t`) such that for all `t : ℕ` and `i : V`,
`‖x_t i - x_star‖ ≤ C₀ * γ ^ t + B * δ * ‖x_star‖`. -/
theorem dgt_state_quantized_geometric_convergence {V E : Type*} [Fintype V] [Nonempty V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) {w : ℝ} (hw0 : 0 < w) (hw2 : w * G.maxLapEigenvalue < 2)
    {L : ℝ} {f : V → E → ℝ} {g : V → E → E} (hf : ∀ i : V, HasLipschitzGrad L (f i) (g i))
    {μ : ℝ} (hμ : 0 < μ) (hF : StrongConvexOn Set.univ μ (fun u : E ↦ ∑ i : V, f i u)) :
    ∃ α_max > 0, ∃ δ_max > 0,
      ∀ {α : ℝ}, 0 < α → α ≤ α_max →
        ∀ (x_star : E), ∑ i : V, g i x_star = 0 →
        ∀ x₀ : V → E,
          ∃ C₀ > 0, ∃ B > 0, ∃ γ ∈ Set.Ioo (0 : ℝ) 1,
            ∀ {δ : ℝ} {q : E → E}, IsSectorQuantizer δ q → δ ≤ δ_max →
              ∀ (t : ℕ) (i : V),
                ‖(qgtStateTrajectory (graphWeightMatrix G w) q α g x₀
                  (fun j ↦ g j (x₀ j)) t).1 i - x_star‖ ≤
                  C₀ * γ ^ t + B * δ * ‖x_star‖ := by
  by_cases hsub : Subsingleton E
  · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun {α} _ _ x_star _ x₀ ↦
      ⟨1, zero_lt_one, 1, zero_lt_one, 1 / 2, ⟨by norm_num, by norm_num⟩,
        fun {δ q} hq _ t i ↦ by
          have hδ0 : 0 ≤ δ := hq.1
          rw [Subsingleton.elim ((qgtStateTrajectory (graphWeightMatrix G w) q α g x₀
            (fun j ↦ g j (x₀ j)) t).1 i) x_star, sub_self, norm_zero]
          positivity⟩⟩
  have hntE : Nontrivial E := not_subsingleton_iff_nontrivial.mp hsub
  set n : ℝ := (Fintype.card V : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  set L' : ℝ := max L (μ / n)
  have hL'_pos : 0 < L' := lt_of_lt_of_le (div_pos hμ hn_pos) (le_max_right L (μ / n))
  have hf' : ∀ i : V, HasLipschitzGrad L' (f i) (g i) :=
    fun i ↦ (hf i).mono (le_max_left L (μ / n))
  set σ : ℝ := if Fintype.card V = 1 then 0 else consensusRate G w
  have hσ_lt : σ < 1 := (dgt_sigma_bounds G hG hw0 hw2).2
  set K_diff : ℝ := 2 * w * n
  have hK_nonneg : 0 ≤ K_diff := by positivity
  obtain ⟨α_sg, hα_sg, δ_max, hδ_max, hsg⟩ :=
    three_error_lyapunov_geometric_bound (c_μ := μ / n) (σ := σ)
      (a12 := L' / Real.sqrt n) (a31 := L' ^ 2 * Real.sqrt n) (a32 := 2 * L')
      (b32 := L' ^ 2) (b33 := L')
      (k20 := 2 * K_diff * Real.sqrt n) (k21 := 2 * K_diff * Real.sqrt n) (k22 := 2 * K_diff)
      (k30 := 2 * L' * K_diff * Real.sqrt n) (k31 := 3 * L' * K_diff * Real.sqrt n)
      (k32 := 3 * L' * K_diff) (k33 := K_diff)
      (div_pos hμ hn_pos) hσ_lt (by positivity) (by positivity) (by positivity)
      (by positivity) hL'_pos.le (by positivity) (by positivity) (by positivity)
      (by positivity) hK_nonneg
  refine ⟨min α_sg (1 / L'), lt_min hα_sg (one_div_pos.mpr hL'_pos), δ_max, hδ_max, ?_⟩
  intro α hα0 hα_max x_star hx_star x₀
  have hα_sg' : α ≤ α_sg := hα_max.trans (min_le_left _ _)
  have hα_L' : α ≤ 1 / L' := hα_max.trans (min_le_right _ _)
  obtain ⟨w1, hw1, w2, hw2_w, B_sg, hB_sg, γ, hγ_mem, hlyap⟩ := hsg hα0 hα_sg'
  set W := graphWeightMatrix G w
  set V0 : ℝ := w1 * ‖nodeMean x₀ - x_star‖ +
    w2 * Real.sqrt (nodeNormSq (fun i ↦ x₀ i - nodeMean x₀)) +
    Real.sqrt (nodeNormSq (fun i ↦ g i (x₀ i) - nodeMean (fun j ↦ g j (x₀ j))))
  have _hV0_nn : 0 ≤ V0 := by positivity
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ_mem.2
  refine ⟨(1 / w1 + 1 / w2) * V0 + 1, by positivity,
    (1 / w1 + 1 / w2) * (B_sg / (1 - γ)) + 1, by positivity, γ, hγ_mem, ?_⟩
  intro δ q hq hδ_le t i
  have hmsg : ∀ u : V → E, ∑ j : V, ∑ k : V, W j k • stateMsg q (u j) (u k) = 0 := fun u ↦ by
    simpa only [stateMsg_apply] using
      sum_weighted_diff_eq_zero (isWeightBalanced_graphWeightMatrix G hw0.le).2 (fun j ↦ q (u j))
  obtain ⟨_, he1_b, he2_b, he3_b⟩ :=
    dgt_three_error_base_steps G hG hw0 hw2 hL'_pos hf' hμ hF x_star hx_star (stateMsg q) hmsg
      hα0 hα_L' x₀
  set traj := qgtStateTrajectory W q α g x₀ (fun j ↦ g j (x₀ j))
  set e1 : ℕ → ℝ := fun s ↦ ‖nodeMean (traj s).1 - x_star‖
  set e2 : ℕ → ℝ := fun s ↦ Real.sqrt (nodeNormSq (fun j ↦ (traj s).1 j - nodeMean (traj s).1))
  set e3 : ℕ → ℝ := fun s ↦ Real.sqrt (nodeNormSq (fun j ↦ (traj s).2 j - nodeMean (traj s).2))
  have hx_norm_bound : ∀ s : ℕ, Real.sqrt (nodeNormSq (traj s).1) ≤
      2 * Real.sqrt n * e1 s + 2 * e2 s + 2 * Real.sqrt n * ‖x_star‖ := fun s ↦ by
    have h1 := sqrt_nodeNormSq_add_le (fun j : V ↦ (traj s).1 j - x_star) (fun _ : V ↦ x_star)
    have hconst : Real.sqrt (nodeNormSq (fun _ : V ↦ x_star)) = Real.sqrt n * ‖x_star‖ := by
      rw [nodeNormSq_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Real.sqrt_mul hn_pos.le, Real.sqrt_sq (norm_nonneg _)]
    have h2 : Real.sqrt (nodeNormSq (fun j : V ↦ (traj s).1 j - x_star)) ≤
        Real.sqrt n * e1 s + e2 s := sqrt_nodeNormSq_sub_const_le (traj s).1 x_star
    rw [show (fun j : V ↦ (traj s).1 j - x_star) + (fun _ : V ↦ x_star) = (traj s).1 by
      ext j; simp, hconst] at h1
    linarith [show 0 ≤ Real.sqrt n * e1 s by positivity,
      show 0 ≤ Real.sqrt n * ‖x_star‖ by positivity, (Real.sqrt_nonneg _ : 0 ≤ e2 s)]
  have hz_norm_bound : ∀ s : ℕ, Real.sqrt (nodeNormSq (traj s).2) ≤
      L' * Real.sqrt n * e1 s + L' * e2 s + e3 s := fun s ↦ by
    have hz_sum : ∑ j : V, (traj s).2 j = ∑ j : V, g j ((traj s).1 j) := by
      have hinv := sum_qgtTrajectory_z_sub_grad W (stateMsg q) α g x₀ (fun j ↦ g j (x₀ j)) hmsg s
      rw [sub_self] at hinv
      exact sub_eq_zero.mp hinv
    have hmean_le := sqrt_card_mul_norm_nodeMean_grad_le hL'_pos.le
      (fun j u v ↦ (hf' j).lipschitz u v) hx_star (traj s).1 (traj s).2 hz_sum
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [nodeNormSq_eq_card_mul_norm_sq_add_nodeNormSq_sub_mean (traj s).2]
    have hsq_mean : n * ‖nodeMean (traj s).2‖ ^ 2 ≤ (L' * Real.sqrt n * e1 s + L' * e2 s) ^ 2 := by
      rw [show n * ‖nodeMean (traj s).2‖ ^ 2 = (Real.sqrt n * ‖nodeMean (traj s).2‖) ^ 2 by
        rw [mul_pow, Real.sq_sqrt hn_pos.le]]
      exact pow_le_pow_left₀ (by positivity) hmean_le 2
    have hsq_e3 : nodeNormSq (fun j ↦ (traj s).2 j - nodeMean (traj s).2) = e3 s ^ 2 :=
      (Real.sq_sqrt (nodeNormSq_nonneg _)).symm
    change n * ‖nodeMean (traj s).2‖ ^ 2 +
        nodeNormSq (fun j ↦ (traj s).2 j - nodeMean (traj s).2) ≤
      (L' * Real.sqrt n * e1 s + L' * e2 s + e3 s) ^ 2
    rw [hsq_e3]
    have hnn3 : 0 ≤ (L' * Real.sqrt n * e1 s + L' * e2 s) * e3 s := by positivity
    nlinarith
  have hstep2 : ∀ s : ℕ, e2 (s + 1) ≤
      δ * (2 * K_diff * Real.sqrt n) * e1 s + (σ + δ * (2 * K_diff)) * e2 s +
        α * e3 s + δ * (2 * K_diff * Real.sqrt n) * ‖x_star‖ := fun s ↦ by
    have hp := sqrt_nodeNormSq_msgPert_stateMsg_le G hw0.le hq (traj s).1
    have hx := hx_norm_bound s
    have h2 := he2_b s
    change e2 (s + 1) ≤ σ * e2 s + α * e3 s +
      Real.sqrt (nodeNormSq (msgPert W (stateMsg q) (traj s).1)) at h2
    change Real.sqrt (nodeNormSq (msgPert W (stateMsg q) (traj s).1)) ≤
      K_diff * δ * Real.sqrt (nodeNormSq (traj s).1) at hp
    have hp' : Real.sqrt (nodeNormSq (msgPert W (stateMsg q) (traj s).1)) ≤
        K_diff * δ * (2 * Real.sqrt n * e1 s + 2 * e2 s + 2 * Real.sqrt n * ‖x_star‖) :=
      hp.trans (mul_le_mul_of_nonneg_left hx (mul_nonneg hK_nonneg hq.1))
    linarith
  have hstep3 : ∀ s : ℕ, e3 (s + 1) ≤
      (α * (L' ^ 2 * Real.sqrt n) + δ * (3 * L' * K_diff * Real.sqrt n)) * e1 s +
        (2 * L' + α * L' ^ 2 + δ * (3 * L' * K_diff)) * e2 s +
        (σ + α * L' + δ * K_diff) * e3 s +
        δ * (2 * L' * K_diff * Real.sqrt n) * ‖x_star‖ := fun s ↦ by
    have hpx := sqrt_nodeNormSq_msgPert_stateMsg_le G hw0.le hq (traj s).1
    have hpz := sqrt_nodeNormSq_msgPert_stateMsg_le G hw0.le hq (traj s).2
    have hx := hx_norm_bound s
    have hz := hz_norm_bound s
    have h3 := he3_b s
    change e3 (s + 1) ≤ α * (L' ^ 2 * Real.sqrt n) * e1 s + (2 * L' + α * L' ^ 2) * e2 s +
      (σ + α * L') * e3 s + L' * Real.sqrt (nodeNormSq (msgPert W (stateMsg q) (traj s).1)) +
      Real.sqrt (nodeNormSq (msgPert W (stateMsg q) (traj s).2)) at h3
    change Real.sqrt (nodeNormSq (msgPert W (stateMsg q) (traj s).1)) ≤
      K_diff * δ * Real.sqrt (nodeNormSq (traj s).1) at hpx
    change Real.sqrt (nodeNormSq (msgPert W (stateMsg q) (traj s).2)) ≤
      K_diff * δ * Real.sqrt (nodeNormSq (traj s).2) at hpz
    have hpx' : L' * Real.sqrt (nodeNormSq (msgPert W (stateMsg q) (traj s).1)) ≤
        L' * (K_diff * δ * (2 * Real.sqrt n * e1 s + 2 * e2 s + 2 * Real.sqrt n * ‖x_star‖)) :=
      mul_le_mul_of_nonneg_left
        (hpx.trans (mul_le_mul_of_nonneg_left hx (mul_nonneg hK_nonneg hq.1))) hL'_pos.le
    have hpz' : Real.sqrt (nodeNormSq (msgPert W (stateMsg q) (traj s).2)) ≤
        K_diff * δ * (L' * Real.sqrt n * e1 s + L' * e2 s + e3 s) :=
      hpz.trans (mul_le_mul_of_nonneg_left hz (mul_nonneg hK_nonneg hq.1))
    linarith
  have hVt := (hlyap (e1 := e1) (e2 := e2) (e3 := e3) hq.1 hδ_le (norm_nonneg x_star)
    (fun _ ↦ norm_nonneg _) (fun _ ↦ Real.sqrt_nonneg _) (fun _ ↦ Real.sqrt_nonneg _)
    he1_b hstep2 hstep3 t).2
  exact lyapunov_pointwise_dist_le (B := B_sg) hw1 hw2_w hγ_mem.1.le hq.1 (norm_nonneg x_star)
    (traj t).1 x_star (e3 t) (Real.sqrt_nonneg _) t hVt i

/-- Exact zero-gap geometric convergence corollary for state quantization when the global
minimizer is the origin (`x_star = 0`): the steady-state residual vanishes identically and all
agent trajectories converge geometrically to `0`. -/
theorem dgt_state_quantized_zero_minimizer_convergence {V E : Type*} [Fintype V] [Nonempty V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) {w : ℝ} (hw0 : 0 < w) (hw2 : w * G.maxLapEigenvalue < 2)
    {L : ℝ} {f : V → E → ℝ} {g : V → E → E} (hf : ∀ i : V, HasLipschitzGrad L (f i) (g i))
    {μ : ℝ} (hμ : 0 < μ) (hF : StrongConvexOn Set.univ μ (fun u : E ↦ ∑ i : V, f i u))
    (hx_star : ∑ i : V, g i 0 = 0) :
    ∃ α_max > 0, ∃ δ_max > 0,
      ∀ {α δ : ℝ} {q : E → E}, 0 < α → α ≤ α_max → IsSectorQuantizer δ q → δ ≤ δ_max →
        ∀ x₀ : V → E,
          ∃ C₀ > 0, ∃ γ ∈ Set.Ioo (0 : ℝ) 1,
            (∀ (t : ℕ) (i : V),
              ‖(qgtStateTrajectory (graphWeightMatrix G w) q α g x₀
                (fun j ↦ g j (x₀ j)) t).1 i‖ ≤ C₀ * γ ^ t) ∧
            ∀ i : V,
              Tendsto (fun t : ℕ ↦
                (qgtStateTrajectory (graphWeightMatrix G w) q α g x₀
                  (fun j ↦ g j (x₀ j)) t).1 i)
                atTop (nhds 0) := by
  obtain ⟨α_max, hα_max, δ_max, hδ_max, hconv⟩ :=
    dgt_state_quantized_geometric_convergence G hG hw0 hw2 hf hμ hF
  refine ⟨α_max, hα_max, δ_max, hδ_max, fun {α δ q} hα0 hα hq hδ x₀ ↦ ?_⟩
  obtain ⟨C₀, hC₀, _, _, γ, hγ, hbound⟩ := hconv hα0 hα 0 hx_star x₀
  have hpt : ∀ (t : ℕ) (i : V),
      ‖(qgtStateTrajectory (graphWeightMatrix G w) q α g x₀
        (fun j ↦ g j (x₀ j)) t).1 i‖ ≤ C₀ * γ ^ t := fun t i ↦ by
    simpa only [sub_zero, norm_zero, mul_zero, add_zero] using hbound hq hδ t i
  refine ⟨C₀, hC₀, γ, hγ, hpt, fun i ↦ ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (f := fun t : ℕ ↦
    ‖(qgtStateTrajectory (graphWeightMatrix G w) q α g x₀ (fun j ↦ g j (x₀ j)) t).1 i - 0‖)
    (fun t ↦ norm_nonneg _) (fun t ↦ by simpa only [sub_zero] using hpt t i) ?_
  simpa only [mul_zero] using
    tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hγ.1.le hγ.2)

/-- Specialized logarithmic quantization convergence corollary on `EuclideanSpace ℝ (Fin d)`:
under state quantization with `vecLogQuantize d ρ` for sufficiently small `ρ > 0` and step size
`0 < α ≤ α_max`, the steady-state residual scales as `O((Real.exp (ρ / 2) - 1) * ‖x_star‖)` and
vanishes as `ρ → 0⁺`. -/
theorem dgt_state_logQuantize_convergence {V : Type*} [Fintype V] [Nonempty V]
    (d : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) {w : ℝ} (hw0 : 0 < w) (hw2 : w * G.maxLapEigenvalue < 2)
    {L : ℝ} {f : V → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : V → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : ∀ i : V, HasLipschitzGrad L (f i) (g i))
    {μ : ℝ} (hμ : 0 < μ)
    (hF : StrongConvexOn Set.univ μ (fun u : EuclideanSpace ℝ (Fin d) ↦ ∑ i : V, f i u)) :
    ∃ α_max > 0, ∃ ρ_max > 0,
      ∀ {α : ℝ}, 0 < α → α ≤ α_max →
        ∀ (x_star : EuclideanSpace ℝ (Fin d)), ∑ i : V, g i x_star = 0 →
        ∀ x₀ : V → EuclideanSpace ℝ (Fin d),
          ∃ C₀ > 0, ∃ B > 0, ∃ γ ∈ Set.Ioo (0 : ℝ) 1,
            (∀ {ρ : ℝ}, 0 < ρ → ρ ≤ ρ_max →
              ∀ (t : ℕ) (i : V),
                ‖(qgtStateTrajectory (graphWeightMatrix G w) (vecLogQuantize d ρ) α g x₀
                  (fun j ↦ g j (x₀ j)) t).1 i - x_star‖ ≤
                  C₀ * γ ^ t + B * (Real.exp (ρ / 2) - 1) * ‖x_star‖) ∧
            Tendsto (fun ρ : ℝ ↦ B * (Real.exp (ρ / 2) - 1) * ‖x_star‖)
              (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  obtain ⟨α_max, hα_max, δ_max, hδ_max, hconv⟩ :=
    dgt_state_quantized_geometric_convergence G hG hw0 hw2 hf hμ hF
  refine ⟨α_max, hα_max, 2 * Real.log (1 + δ_max),
    mul_pos two_pos (Real.log_pos (by linarith)), fun {α} hα0 hα x_star hx_star x₀ ↦ ?_⟩
  obtain ⟨C₀, hC₀, B, hB, γ, hγ, hbound⟩ := hconv hα0 hα x_star hx_star x₀
  refine ⟨C₀, hC₀, B, hB, γ, hγ, fun {ρ} hρ0 hρ_le t i ↦ ?_, ?_⟩
  · have hexp : Real.exp (ρ / 2) ≤ 1 + δ_max :=
      (Real.exp_le_exp.mpr (by linarith)).trans_eq (Real.exp_log (by linarith))
    exact hbound (isSectorQuantizer_vecLogQuantize d hρ0) (by linarith) t i
  · simpa using ((by fun_prop : Continuous
      (fun ρ : ℝ ↦ B * (Real.exp (ρ / 2) - 1) * ‖x_star‖)).tendsto 0).mono_left
      nhdsWithin_le_nhds

end MainConvergence

end PaperLib.Optimization.DistributedGradientTracking
