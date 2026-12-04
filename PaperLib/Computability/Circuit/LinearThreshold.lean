/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.BooleanFunction.Sensitivity
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import PaperLib.LinearAlgebra.Matrix.BangSign
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith

/-!
# Linear Threshold Gates, Depth-Two Threshold Circuits, and Subcube Slicing

This module develops real-weighted linear threshold gates and depth-two linear threshold circuits
in the `{±1}` sign basis `Matrix.bangSignVec`, wire-count double counting, coordinate degree lower
bounds for parity, the Paturi–Saks subcube hyperplane-slicing reduction, and two-variable parity
witnesses. All results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.BooleanCircuit.LinearThresholdGate`: real-weighted linear threshold gate on `ι → Bool`
  in the `{±1}` basis.
- `PaperLib.BooleanCircuit.LinearThresholdGate.eval`,
  `PaperLib.BooleanCircuit.LinearThresholdGate.Computes`,
  `PaperLib.BooleanCircuit.LinearThresholdGate.wireCount`: evaluation, Boolean computation, and
  nonzero-weight wire count of a linear threshold gate.
- `PaperLib.BooleanCircuit.DepthTwoThresholdCircuit`: depth-two circuit of parallel first-layer
  threshold gates feeding a single top output threshold gate.
- `PaperLib.BooleanCircuit.DepthTwoThresholdCircuit.eval`,
  `PaperLib.BooleanCircuit.DepthTwoThresholdCircuit.Computes`,
  `PaperLib.BooleanCircuit.DepthTwoThresholdCircuit.inputDegree`,
  `PaperLib.BooleanCircuit.DepthTwoThresholdCircuit.firstLayerWireCount`,
  `PaperLib.BooleanCircuit.DepthTwoThresholdCircuit.wireCount`: evaluation, computation, input
  coordinate fan-out degree, and first-layer and total wire counts.
- `PaperLib.BooleanCircuit.parityFin2Circuit`: explicit six-wire depth-two threshold circuit
  computing two-variable parity.

## Main results

- `PaperLib.BooleanCircuit.DepthTwoThresholdCircuit.sum_inputDegree_eq_firstLayerWireCount`,
  `PaperLib.BooleanCircuit.DepthTwoThresholdCircuit.sum_inputDegree_le_wireCount`: wire-count
  double counting across input coordinates and first-layer gates.
- `PaperLib.BooleanCircuit.DepthTwoThresholdCircuit.one_le_inputDegree_of_computes_parity`,
  `PaperLib.BooleanCircuit.DepthTwoThresholdCircuit.one_le_inputDegree_of_computes_not_parity`,
  `PaperLib.BooleanCircuit.DepthTwoThresholdCircuit.card_le_wireCount_of_computes_parity`,
  `PaperLib.BooleanCircuit.DepthTwoThresholdCircuit.one_le_wireCount_of_computes_parity`: positive
  coordinate degree and linear wire-count lower bounds for parity and negated parity.
- `PaperLib.BooleanCircuit.DepthTwoThresholdCircuit.exists_subcube_slicing_of_computes_parity`,
  `PaperLib.BooleanCircuit.DepthTwoThresholdCircuit.exists_subcube_slicing_of_computes_not_parity`,
  `PaperLib.BooleanCircuit.DepthTwoThresholdCircuit.exists_fin_slicing_of_computes_parity`,
  `PaperLib.BooleanCircuit.DepthTwoThresholdCircuit.exists_fin_slicing_of_computes_not_parity`:
  Paturi–Saks reduction producing `2 * C.inputDegree j₀` strict affine hyperplanes slicing every
  edge of the codimension-one subcube perpendicular to coordinate `j₀`.
- `PaperLib.BooleanCircuit.not_exists_linearThresholdGate_computes_parity_fin2`,
  `PaperLib.BooleanCircuit.parityFin2Circuit_computes_parity`,
  `PaperLib.BooleanCircuit.parityFin2Circuit_wireCount`: two-variable parity separation from
  single gates and six-wire depth-two realization.

## References

- R. Paturi and M. E. Saks, *On threshold circuits for parity*, Proceedings of the 31st Annual
  Symposium on Foundations of Computer Science (FOCS 1990), IEEE Computer Society Press, 1990,
  pp. 397–404, Lemma 1.
- M. E. Saks, *Slicing the hypercube*, in *Surveys in Combinatorics, 1993*, Cambridge University
  Press, 1993, pp. 211–256, doi:10.1017/cbo9780511662089.009.

## Tags

threshold circuit, linear threshold gate, parity, hypercube slicing, Paturi-Saks
-/

public section

namespace PaperLib.BooleanCircuit

/-! ### Linear Threshold Gates -/

/-- A real-weighted linear threshold gate on Boolean configurations `ι → Bool` in the `{±1}`
sign basis `Matrix.bangSignVec`, specified by coordinate weights and a real threshold. -/
@[ext]
structure LinearThresholdGate (ι : Type*) where
  /-- Real weight attached to each input coordinate in the `{±1}` basis. -/
  weights : ι → ℝ
  /-- Activation threshold compared against the `{±1}`-weighted input sum. -/
  threshold : ℝ

namespace LinearThresholdGate

variable {ι : Type*}

/-- Evaluate a linear threshold gate `g` on `x : ι → Bool` by testing whether the `{±1}`-weighted
sum `∑ j, g.weights j * Matrix.bangSignVec x j` is at least `g.threshold`. -/
noncomputable def eval [Fintype ι] (g : LinearThresholdGate ι) (x : ι → Bool) : Bool :=
  decide (g.threshold ≤ ∑ j : ι, g.weights j * (Matrix.bangSignVec x j : ℝ))

/-- Pointwise evaluation formula for `LinearThresholdGate.eval`. -/
theorem eval_apply [Fintype ι] (g : LinearThresholdGate ι) (x : ι → Bool) :
    g.eval x = decide (g.threshold ≤ ∑ j : ι, g.weights j * (Matrix.bangSignVec x j : ℝ)) := by rfl

/-- Express `LinearThresholdGate.eval` via `dotProduct` with `Matrix.bangSignVec`. -/
theorem eval_eq_decide_dotProduct [Fintype ι] (g : LinearThresholdGate ι) (x : ι → Bool) :
    g.eval x = decide (g.threshold ≤ dotProduct (Matrix.bangSignVec x) g.weights) := by
  rw [eval_apply, dotProduct]
  congr 2
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- A linear threshold gate `g` evaluates to `true` at `x` if and only if its `{±1}`-weighted
input sum is at least `g.threshold`. -/
@[simp, grind =] theorem eval_eq_true_iff [Fintype ι] (g : LinearThresholdGate ι) (x : ι → Bool) :
    g.eval x = true ↔ g.threshold ≤ ∑ j : ι, g.weights j * (Matrix.bangSignVec x j : ℝ) := by
  simp [eval]

/-- A linear threshold gate `g` evaluates to `false` at `x` if and only if its `{±1}`-weighted
input sum is strictly less than `g.threshold`. -/
@[simp, grind =] theorem eval_eq_false_iff [Fintype ι] (g : LinearThresholdGate ι) (x : ι → Bool) :
    g.eval x = false ↔ ∑ j : ι, g.weights j * (Matrix.bangSignVec x j : ℝ) < g.threshold := by
  simp [eval]

/-- A linear threshold gate `g` computes `f : (ι → Bool) → Bool` if `g.eval` agrees with `f` at
every Boolean assignment. -/
def Computes [Fintype ι] (g : LinearThresholdGate ι) (f : (ι → Bool) → Bool) : Prop :=
  ∀ x : ι → Bool, g.eval x = f x

/-- Pointwise characterization of `LinearThresholdGate.Computes`. -/
@[grind =] theorem computes_iff [Fintype ι] (g : LinearThresholdGate ι)
    (f : (ι → Bool) → Bool) : g.Computes f ↔ ∀ x : ι → Bool, g.eval x = f x := by exact Iff.rfl

/-- Number of incident input wires of a linear threshold gate `g`, defined as the cardinality of
the support `{j : ι | g.weights j ≠ 0}`. -/
noncomputable def wireCount [Fintype ι] (g : LinearThresholdGate ι) : ℕ :=
  (Finset.univ.filter (fun j : ι ↦ g.weights j ≠ 0)).card

/-- Cardinality formula for `LinearThresholdGate.wireCount`. -/
theorem wireCount_eq_card_filter [Fintype ι] (g : LinearThresholdGate ι) :
    g.wireCount = (Finset.univ.filter (fun j : ι ↦ g.weights j ≠ 0)).card := by rfl

/-- The wire count of a linear threshold gate on `ι` never exceeds `Fintype.card ι`. -/
theorem wireCount_le_card [Fintype ι] (g : LinearThresholdGate ι) :
    g.wireCount ≤ Fintype.card ι := by
  rw [wireCount_eq_card_filter]
  exact Finset.card_filter_le _ _

/-- A linear threshold gate has zero wires if and only if all of its coordinate weights vanish. -/
@[grind =] theorem wireCount_eq_zero_iff [Fintype ι] (g : LinearThresholdGate ι) :
    g.wireCount = 0 ↔ ∀ j : ι, g.weights j = 0 := by
  simp [wireCount, Finset.filter_eq_empty_iff]

/-- A linear threshold gate with zero wires evaluates to the same Boolean constant at all inputs. -/
theorem eval_eq_of_wireCount_eq_zero [Fintype ι] {g : LinearThresholdGate ι}
    (hg : g.wireCount = 0) (x y : ι → Bool) : g.eval x = g.eval y := by
  have hw : ∀ j : ι, g.weights j = 0 := (g.wireCount_eq_zero_iff).mp hg
  simp [eval_apply, hw]

end LinearThresholdGate

/-! ### Depth-Two Linear Threshold Circuits and Wire Double Counting -/

/-- A depth-two linear threshold circuit on `ι → Bool`, consisting of `firstLayerSize` parallel
linear threshold gates fed into a single top `outputGate`. -/
structure DepthTwoThresholdCircuit (ι : Type*) where
  /-- Number of linear threshold gates in the bottom (first) layer. -/
  firstLayerSize : ℕ
  /-- Bottom-layer linear threshold gates reading the primary Boolean inputs `ι → Bool`. -/
  firstLayer : Fin firstLayerSize → LinearThresholdGate ι
  /-- Top output linear threshold gate combining the outputs of `firstLayer`. -/
  outputGate : LinearThresholdGate (Fin firstLayerSize)

namespace DepthTwoThresholdCircuit

variable {ι : Type*}

/-- Evaluate a depth-two threshold circuit `C` on `x : ι → Bool` by feeding the bottom-layer
outputs `fun i ↦ (C.firstLayer i).eval x` into `C.outputGate`. -/
noncomputable def eval [Fintype ι] (C : DepthTwoThresholdCircuit ι) (x : ι → Bool) : Bool :=
  C.outputGate.eval (fun i ↦ (C.firstLayer i).eval x)

/-- Pointwise evaluation formula for `DepthTwoThresholdCircuit.eval`. -/
@[grind =] theorem eval_apply [Fintype ι] (C : DepthTwoThresholdCircuit ι) (x : ι → Bool) :
    C.eval x = C.outputGate.eval (fun i ↦ (C.firstLayer i).eval x) := by rfl

/-- A depth-two threshold circuit `C` computes `f : (ι → Bool) → Bool` if `C.eval` agrees with `f`
at every input assignment. -/
def Computes [Fintype ι] (C : DepthTwoThresholdCircuit ι) (f : (ι → Bool) → Bool) : Prop :=
  ∀ x : ι → Bool, C.eval x = f x

/-- Pointwise characterization of `DepthTwoThresholdCircuit.Computes`. -/
@[grind =] theorem computes_iff [Fintype ι] (C : DepthTwoThresholdCircuit ι)
    (f : (ι → Bool) → Bool) : C.Computes f ↔ ∀ x : ι → Bool, C.eval x = f x := by exact Iff.rfl

/-- Coordinate fan-out degree of input `j : ι` in `C`, counting bottom-layer gates whose weight at
coordinate `j` is nonzero. -/
noncomputable def inputDegree (C : DepthTwoThresholdCircuit ι) (j : ι) : ℕ :=
  (Finset.univ.filter (fun i : Fin C.firstLayerSize ↦ (C.firstLayer i).weights j ≠ 0)).card

/-- Pointwise formula for `DepthTwoThresholdCircuit.inputDegree`. -/
theorem inputDegree_apply (C : DepthTwoThresholdCircuit ι) (j : ι) :
    C.inputDegree j =
      (Finset.univ.filter (fun i : Fin C.firstLayerSize ↦ (C.firstLayer i).weights j ≠ 0)).card :=
  by rfl

/-- The coordinate degree `C.inputDegree j` never exceeds `C.firstLayerSize`. -/
theorem inputDegree_le_firstLayerSize (C : DepthTwoThresholdCircuit ι) (j : ι) :
    C.inputDegree j ≤ C.firstLayerSize := by
  rw [inputDegree_apply]
  simpa using Finset.card_filter_le (Finset.univ : Finset (Fin C.firstLayerSize))
    (fun i ↦ (C.firstLayer i).weights j ≠ 0)

/-- Total number of nonzero-weight wires between primary inputs and bottom-layer gates. -/
noncomputable def firstLayerWireCount [Fintype ι] (C : DepthTwoThresholdCircuit ι) : ℕ :=
  ∑ i : Fin C.firstLayerSize, (C.firstLayer i).wireCount

/-- Summation formula for `DepthTwoThresholdCircuit.firstLayerWireCount`. -/
theorem firstLayerWireCount_eq_sum [Fintype ι] (C : DepthTwoThresholdCircuit ι) :
    C.firstLayerWireCount = ∑ i : Fin C.firstLayerSize, (C.firstLayer i).wireCount := by rfl

/-- Total wire count of a depth-two threshold circuit `C`, summing bottom-layer input wires and
nonzero-weight wires entering `C.outputGate`. -/
noncomputable def wireCount [Fintype ι] (C : DepthTwoThresholdCircuit ι) : ℕ :=
  C.firstLayerWireCount + C.outputGate.wireCount

/-- Additive formula for `DepthTwoThresholdCircuit.wireCount`. -/
theorem wireCount_eq_add [Fintype ι] (C : DepthTwoThresholdCircuit ι) :
    C.wireCount = C.firstLayerWireCount + C.outputGate.wireCount := by rfl

/-- Double-counting identity: summing coordinate degrees over all inputs `j : ι` equals the
first-layer wire count of `C`. -/
theorem sum_inputDegree_eq_firstLayerWireCount [Fintype ι] (C : DepthTwoThresholdCircuit ι) :
    ∑ j : ι, C.inputDegree j = C.firstLayerWireCount := by
  simp only [inputDegree_apply, firstLayerWireCount_eq_sum,
    LinearThresholdGate.wireCount_eq_card_filter, Finset.card_filter]
  exact Finset.sum_comm

/-- The first-layer wire count of `C` is at most its total wire count `C.wireCount`. -/
theorem firstLayerWireCount_le_wireCount [Fintype ι] (C : DepthTwoThresholdCircuit ι) :
    C.firstLayerWireCount ≤ C.wireCount := by
  rw [wireCount_eq_add]
  exact Nat.le_add_right _ _

/-- Summing input coordinate degrees over all `j : ι` never exceeds `C.wireCount`. -/
theorem sum_inputDegree_le_wireCount [Fintype ι] (C : DepthTwoThresholdCircuit ι) :
    ∑ j : ι, C.inputDegree j ≤ C.wireCount :=
  C.sum_inputDegree_eq_firstLayerWireCount ▸ C.firstLayerWireCount_le_wireCount

private lemma one_le_inputDegree_of_flip_neg [Fintype ι] {C : DepthTwoThresholdCircuit ι}
    (hflip : ∀ x y : ι → Bool, (SimpleGraph.indexedHypercubeGraph ι).Adj x y →
      C.eval y = !C.eval x) (j₀ : ι) : 1 ≤ C.inputDegree j₀ := by
  classical
  by_contra hdeg
  have hzero : ∀ i : Fin C.firstLayerSize, (C.firstLayer i).weights j₀ = 0 := by
    simpa [inputDegree_apply, Finset.filter_eq_empty_iff] using Nat.eq_zero_of_not_pos hdeg
  let x₀ : ι → Bool := fun _ ↦ false
  let x₁ : ι → Bool := BooleanFunction.flipCoord j₀ x₀
  have hadj : (SimpleGraph.indexedHypercubeGraph ι).Adj x₀ x₁ :=
    SimpleGraph.indexedHypercubeGraph_adj_iff_exists_update_not.mpr
      ⟨j₀, BooleanFunction.flipCoord_def j₀ x₀⟩
  have heq_layer : (fun i ↦ (C.firstLayer i).eval x₀) = fun i ↦ (C.firstLayer i).eval x₁ := by
    ext i
    simp only [LinearThresholdGate.eval_apply]
    congr 2
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j = j₀
    · subst hj; simp [hzero i]
    · dsimp only [x₁]
      rw [Matrix.bangSignVec_apply, Matrix.bangSignVec_apply, BooleanFunction.flipCoord_of_ne x₀ hj]
  have heval_eq : C.eval x₀ = C.eval x₁ := by simp [DepthTwoThresholdCircuit.eval_apply, heq_layer]
  exact Bool.not_ne_self (C.eval x₀) (heval_eq.trans (hflip x₀ x₁ hadj)).symm

private lemma adj_eq_flipCoord [DecidableEq ι] {x y : ι → Bool}
    (hadj : (SimpleGraph.indexedHypercubeGraph ι).Adj x y) :
    ∃ i : ι, y = BooleanFunction.flipCoord i x := by
  obtain ⟨i, hy⟩ := SimpleGraph.indexedHypercubeGraph_adj_iff_exists_update_not.mp hadj
  exact ⟨i, hy.trans (BooleanFunction.flipCoord_def i x).symm⟩

private lemma adj_flip_of_computes_parity [Fintype ι] {C : DepthTwoThresholdCircuit ι}
    (hC : C.Computes BooleanFunction.parity) {x y : ι → Bool}
    (hadj : (SimpleGraph.indexedHypercubeGraph ι).Adj x y) : C.eval y = !C.eval x := by
  classical
  obtain ⟨i, rfl⟩ := adj_eq_flipCoord hadj
  rw [hC, hC, BooleanFunction.parity_flipCoord]

private lemma adj_flip_of_computes_not_parity [Fintype ι] {C : DepthTwoThresholdCircuit ι}
    (hC : C.Computes (fun x ↦ !BooleanFunction.parity x)) {x y : ι → Bool}
    (hadj : (SimpleGraph.indexedHypercubeGraph ι).Adj x y) : C.eval y = !C.eval x := by
  classical
  obtain ⟨i, rfl⟩ := adj_eq_flipCoord hadj
  rw [hC, hC]
  dsimp only
  rw [BooleanFunction.parity_flipCoord]

/-- Every input coordinate of a depth-two threshold circuit computing `BooleanFunction.parity` has
positive fan-out degree `1 ≤ C.inputDegree j₀`. -/
theorem one_le_inputDegree_of_computes_parity [Fintype ι] {C : DepthTwoThresholdCircuit ι}
    (hC : C.Computes BooleanFunction.parity) (j₀ : ι) : 1 ≤ C.inputDegree j₀ :=
  one_le_inputDegree_of_flip_neg (fun _ _ ↦ adj_flip_of_computes_parity hC) j₀

/-- Every input coordinate of a depth-two threshold circuit computing negated parity has positive
fan-out degree `1 ≤ C.inputDegree j₀`. -/
theorem one_le_inputDegree_of_computes_not_parity [Fintype ι] {C : DepthTwoThresholdCircuit ι}
    (hC : C.Computes (fun x ↦ !BooleanFunction.parity x)) (j₀ : ι) : 1 ≤ C.inputDegree j₀ :=
  one_le_inputDegree_of_flip_neg (fun _ _ ↦ adj_flip_of_computes_not_parity hC) j₀

/-- Any depth-two threshold circuit computing `BooleanFunction.parity` on `ι → Bool` uses at least
`Fintype.card ι` first-layer wires. -/
theorem card_le_firstLayerWireCount_of_computes_parity [Fintype ι]
    {C : DepthTwoThresholdCircuit ι} (hC : C.Computes BooleanFunction.parity) :
    Fintype.card ι ≤ C.firstLayerWireCount := by
  rw [← C.sum_inputDegree_eq_firstLayerWireCount]
  simpa using Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset ι)) ↦
    C.one_le_inputDegree_of_computes_parity hC j

/-- Any depth-two threshold circuit computing `BooleanFunction.parity` on `ι → Bool` has total wire
count at least `Fintype.card ι`. -/
theorem card_le_wireCount_of_computes_parity [Fintype ι]
    {C : DepthTwoThresholdCircuit ι} (hC : C.Computes BooleanFunction.parity) :
    Fintype.card ι ≤ C.wireCount :=
  (C.card_le_firstLayerWireCount_of_computes_parity hC).trans C.firstLayerWireCount_le_wireCount

/-- On any nonempty finite index type `ι`, a depth-two threshold circuit computing
`BooleanFunction.parity` has positive wire count `1 ≤ C.wireCount`. -/
theorem one_le_wireCount_of_computes_parity [Fintype ι] [Nonempty ι]
    {C : DepthTwoThresholdCircuit ι} (hC : C.Computes BooleanFunction.parity) :
    1 ≤ C.wireCount :=
  Nat.succ_le_of_lt (Fintype.card_pos.trans_le (C.card_le_wireCount_of_computes_parity hC))

/-- On any nonempty finite index type `ι`, a depth-two threshold circuit computing negated parity
has positive wire count `1 ≤ C.wireCount`. -/
theorem one_le_wireCount_of_computes_not_parity [Fintype ι] [Nonempty ι]
    {C : DepthTwoThresholdCircuit ι} (hC : C.Computes (fun x ↦ !BooleanFunction.parity x)) :
    1 ≤ C.wireCount := by
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  exact ((C.one_le_inputDegree_of_computes_not_parity hC j₀).trans
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j₀))).trans
    C.sum_inputDegree_le_wireCount

end DepthTwoThresholdCircuit

/-! ### Paturi–Saks Subcube Hyperplane-Slicing Reduction -/

namespace DepthTwoThresholdCircuit

private def extConfig {ι : Type*} [DecidableEq ι] (j₀ : ι) (z : {j : ι // j ≠ j₀} → Bool)
    (b : Bool) : ι → Bool := fun j ↦ if hj : j = j₀ then b else z ⟨j, hj⟩

private lemma extConfig_adj_bool {ι : Type*} [DecidableEq ι] (j₀ : ι)
    (u : {j : ι // j ≠ j₀} → Bool) :
    (SimpleGraph.indexedHypercubeGraph ι).Adj (extConfig j₀ u false) (extConfig j₀ u true) :=
  SimpleGraph.indexedHypercubeGraph_adj.mpr
    ⟨j₀, by simp [extConfig], fun j hj ↦ by simp [extConfig, hj]⟩

private lemma extConfig_adj_of_subcube_adj {ι : Type*} [DecidableEq ι] (j₀ : ι)
    {z w : {j : ι // j ≠ j₀} → Bool}
    (hadj : (SimpleGraph.indexedHypercubeGraph {j : ι // j ≠ j₀}).Adj z w) :
    (SimpleGraph.indexedHypercubeGraph ι).Adj (extConfig j₀ z false) (extConfig j₀ w false) := by
  obtain ⟨u₀, hu₀_ne, hu₀_eq⟩ := SimpleGraph.indexedHypercubeGraph_adj.mp hadj
  rw [SimpleGraph.indexedHypercubeGraph_adj]
  refine ⟨u₀.1, by simpa [extConfig, u₀.2] using hu₀_ne, fun j hj ↦ ?_⟩
  by_cases hjj₀ : j = j₀
  · simp [extConfig, hjj₀]
  · simpa [extConfig, hjj₀] using hu₀_eq ⟨j, hjj₀⟩ fun h ↦ hj (congrArg Subtype.val h)

private noncomputable def strictThreshold {κ : Type*} [Fintype κ] [DecidableEq κ]
    (v : κ → ℝ) (θ : ℝ) : ℝ :=
  let below := (Finset.univ : Finset (κ → Bool)).filter
    (fun z ↦ dotProduct (Matrix.bangSignVec z) v < θ)
  if h : below.Nonempty then
    (below.sup' h (fun z ↦ dotProduct (Matrix.bangSignVec z) v) + θ) / 2
  else θ - 1

private lemma strictThreshold_pos_of_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    (v : κ → ℝ) (θ : ℝ) {z : κ → Bool} (hz : θ ≤ dotProduct (Matrix.bangSignVec z) v) :
    0 < dotProduct (Matrix.bangSignVec z) v - strictThreshold v θ := by
  dsimp only [strictThreshold]
  split_ifs with h
  · have hsup : ((Finset.univ : Finset (κ → Bool)).filter
        (fun u ↦ dotProduct (Matrix.bangSignVec u) v < θ)).sup' h
        (fun u ↦ dotProduct (Matrix.bangSignVec u) v) < θ :=
      (Finset.sup'_lt_iff h).mpr fun _ hu ↦ (Finset.mem_filter.mp hu).2
    linarith
  · linarith

private lemma strictThreshold_neg_of_lt {κ : Type*} [Fintype κ] [DecidableEq κ]
    (v : κ → ℝ) (θ : ℝ) {z : κ → Bool} (hz : dotProduct (Matrix.bangSignVec z) v < θ) :
    dotProduct (Matrix.bangSignVec z) v - strictThreshold v θ < 0 := by
  have hmem : z ∈ (Finset.univ : Finset (κ → Bool)).filter
      (fun u ↦ dotProduct (Matrix.bangSignVec u) v < θ) := by simp [hz]
  dsimp only [strictThreshold]
  split_ifs with h
  · have hle := Finset.le_sup' (fun u ↦ dotProduct (Matrix.bangSignVec u) v) hmem
    linarith
  · exact False.elim (h ⟨z, hmem⟩)

private lemma mul_strictThreshold_neg_of_decide_ne {κ : Type*} [Fintype κ] [DecidableEq κ]
    (v : κ → ℝ) (θ : ℝ) {z w : κ → Bool}
    (hne : decide (θ ≤ dotProduct (Matrix.bangSignVec z) v) ≠
      decide (θ ≤ dotProduct (Matrix.bangSignVec w) v)) :
    (dotProduct (Matrix.bangSignVec z) v - strictThreshold v θ) *
      (dotProduct (Matrix.bangSignVec w) v - strictThreshold v θ) < 0 := by
  by_cases hz : θ ≤ dotProduct (Matrix.bangSignVec z) v
  · have hw : ¬ (θ ≤ dotProduct (Matrix.bangSignVec w) v) := fun hw' ↦ hne (by simp [hz, hw'])
    exact mul_neg_of_pos_of_neg (strictThreshold_pos_of_le v θ hz)
      (strictThreshold_neg_of_lt v θ (lt_of_not_ge hw))
  · have hw : θ ≤ dotProduct (Matrix.bangSignVec w) v := by
      by_contra hw'
      exact hne (by simp [hz, hw'])
    exact mul_neg_of_neg_of_pos (strictThreshold_neg_of_lt v θ (lt_of_not_ge hz))
      (strictThreshold_pos_of_le v θ hw)

private lemma gate_eval_extConfig {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : LinearThresholdGate ι) (j₀ : ι) (z : {j : ι // j ≠ j₀} → Bool) (b : Bool) :
    g.eval (extConfig j₀ z b) =
      decide (g.threshold - g.weights j₀ * (if b then 1 else -1) ≤
        dotProduct (Matrix.bangSignVec z) (fun u : {j : ι // j ≠ j₀} ↦ g.weights u.1)) := by
  rw [LinearThresholdGate.eval_apply, Fintype.sum_eq_add_sum_subtype_ne _ j₀]
  have hj₀ : (Matrix.bangSignVec (extConfig j₀ z b) j₀ : ℝ) = if b then 1 else -1 := by
    simp [Matrix.bangSignVec_apply, extConfig]
  have hsub : ∑ u : {j : ι // j ≠ j₀},
        g.weights u.1 * (Matrix.bangSignVec (extConfig j₀ z b) u.1 : ℝ) =
      dotProduct (Matrix.bangSignVec z) (fun u : {j : ι // j ≠ j₀} ↦ g.weights u.1) := by
    rw [dotProduct]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hu : extConfig j₀ z b u.1 = z u := by simp [extConfig, u.2]
    simp [Matrix.bangSignVec_apply, hu, mul_comm]
  rw [hj₀, hsub, decide_eq_decide]
  constructor <;> intro h <;> linarith

private lemma exists_subcube_slicing_of_adj_flip {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : DepthTwoThresholdCircuit ι}
    (hflip : ∀ x y : ι → Bool, (SimpleGraph.indexedHypercubeGraph ι).Adj x y →
      C.eval y = !C.eval x) (j₀ : ι) :
    ∃ (v' : Fin (2 * C.inputDegree j₀) → {j : ι // j ≠ j₀} → ℝ)
      (μ' : Fin (2 * C.inputDegree j₀) → ℝ),
      ∀ z w : {j : ι // j ≠ j₀} → Bool,
        (SimpleGraph.indexedHypercubeGraph {j : ι // j ≠ j₀}).Adj z w →
          ∃ r : Fin (2 * C.inputDegree j₀),
            (dotProduct (Matrix.bangSignVec z) (v' r) - μ' r) *
              (dotProduct (Matrix.bangSignVec w) (v' r) - μ' r) < 0 := by
  -- Step 1: Index the active first-layer gates at `j₀` and construct `2 * inputDegree j₀`
  -- candidate strict hyperplanes on the codimension-one subcube.
  let S : Finset (Fin C.firstLayerSize) :=
    Finset.univ.filter (fun i : Fin C.firstLayerSize ↦ (C.firstLayer i).weights j₀ ≠ 0)
  let eS : S ≃ Fin (C.inputDegree j₀) := S.equivFin
  let vOf (r : Fin (2 * C.inputDegree j₀)) : {j : ι // j ≠ j₀} → ℝ :=
    fun u ↦ (C.firstLayer (eS.symm (finProdFinEquiv.symm r).2).1).weights u.1
  let θOf (r : Fin (2 * C.inputDegree j₀)) : ℝ :=
    let p := finProdFinEquiv.symm r
    let i := (eS.symm p.2).1
    (C.firstLayer i).threshold - (C.firstLayer i).weights j₀ * (if p.1 == 1 then 1 else -1)
  refine ⟨vOf, fun r ↦ strictThreshold (vOf r) (θOf r), fun z w hadj ↦ ?_⟩
  -- Step 2: Show the top-gate potential difference separates `z` and `w` across coordinate `j₀`.
  let Φ : (ι → Bool) → ℝ := fun x ↦
    (∑ i : Fin C.firstLayerSize, C.outputGate.weights i *
      (Matrix.bangSignVec (fun k ↦ (C.firstLayer k).eval x) i : ℝ)) - C.outputGate.threshold
  have hΦ_nonneg : ∀ x : ι → Bool, C.eval x = true → 0 ≤ Φ x := fun x hx ↦ by
    have hle := (LinearThresholdGate.eval_eq_true_iff C.outputGate _).mp hx
    dsimp only [Φ]
    linarith
  have hΦ_neg : ∀ x : ι → Bool, C.eval x = false → Φ x < 0 := fun x hx ↦ by
    have hlt := (LinearThresholdGate.eval_eq_false_iff C.outputGate _).mp hx
    dsimp only [Φ]
    linarith
  have hz_flip := hflip _ _ (extConfig_adj_bool j₀ z)
  have hw_flip := hflip _ _ (extConfig_adj_bool j₀ w)
  have hzw_flip := hflip _ _ (extConfig_adj_of_subcube_adj j₀ hadj)
  have hdiff_ne : Φ (extConfig j₀ z true) - Φ (extConfig j₀ z false) ≠
      Φ (extConfig j₀ w true) - Φ (extConfig j₀ w false) := by
    cases hb : C.eval (extConfig j₀ z false)
    · have hzt : C.eval (extConfig j₀ z true) = true := by rw [hz_flip, hb]; rfl
      have hwf : C.eval (extConfig j₀ w false) = true := by rw [hzw_flip, hb]; rfl
      have hwt : C.eval (extConfig j₀ w true) = false := by rw [hw_flip, hwf]; rfl
      linarith [hΦ_neg _ hb, hΦ_nonneg _ hzt, hΦ_nonneg _ hwf, hΦ_neg _ hwt]
    · have hzt : C.eval (extConfig j₀ z true) = false := by rw [hz_flip, hb]; rfl
      have hwf : C.eval (extConfig j₀ w false) = false := by rw [hzw_flip, hb]; rfl
      have hwt : C.eval (extConfig j₀ w true) = true := by rw [hw_flip, hwf]; rfl
      linarith [hΦ_nonneg _ hb, hΦ_neg _ hzt, hΦ_neg _ hwf, hΦ_nonneg _ hwt]
  -- Step 3: Cancel gates outside `S` and extract a separating `(i, b)` pair in `S × Bool`.
  have hΦ_diff : ∀ u : {j : ι // j ≠ j₀} → Bool,
      Φ (extConfig j₀ u true) - Φ (extConfig j₀ u false) = ∑ i ∈ S, C.outputGate.weights i *
        ((Matrix.bangSignVec (fun k ↦ (C.firstLayer k).eval (extConfig j₀ u true)) i : ℝ) -
          (Matrix.bangSignVec (fun k ↦ (C.firstLayer k).eval (extConfig j₀ u false)) i : ℝ)) := by
    intro u
    dsimp only [Φ]
    rw [sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
    simp_rw [← mul_sub]
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun i _ hiS ↦ ?_
    have hw0 : (C.firstLayer i).weights j₀ = 0 := by simpa [S] using hiS
    have heq : (C.firstLayer i).eval (extConfig j₀ u true) =
        (C.firstLayer i).eval (extConfig j₀ u false) := by
      rw [gate_eval_extConfig, gate_eval_extConfig, hw0]
      simp
    simp [Matrix.bangSignVec_apply, heq]
  rw [hΦ_diff z, hΦ_diff w] at hdiff_ne
  obtain ⟨i, hiS, b, hb_ne⟩ : ∃ i ∈ S, ∃ b : Bool,
      (C.firstLayer i).eval (extConfig j₀ z b) ≠ (C.firstLayer i).eval (extConfig j₀ w b) := by
    by_contra! hall
    apply hdiff_ne
    refine Finset.sum_congr rfl fun i hiS ↦ ?_
    simp [Matrix.bangSignVec_apply, hall i hiS true, hall i hiS false]
  -- Step 4: Translate threshold separation of gate `i` at bit `b` into strict hyperplane slicing.
  let t : Fin 2 := if b then 1 else 0
  let r : Fin (2 * C.inputDegree j₀) := finProdFinEquiv (t, eS ⟨i, hiS⟩)
  refine ⟨r, ?_⟩
  have hpr : finProdFinEquiv.symm r = (t, eS ⟨i, hiS⟩) := finProdFinEquiv.symm_apply_apply _
  have hb_eq : (t == 1) = b := by cases b <;> rfl
  have heS : (eS.symm (eS ⟨i, hiS⟩)).1 = i := congrArg Subtype.val (eS.symm_apply_apply _)
  have hv_eq : vOf r = fun u : {j : ι // j ≠ j₀} ↦ (C.firstLayer i).weights u.1 := by
    ext u
    dsimp only [vOf]
    rw [hpr]
    dsimp only
    rw [heS]
  have hθ_eq : θOf r =
      (C.firstLayer i).threshold - (C.firstLayer i).weights j₀ * (if b then 1 else -1) := by
    dsimp only [θOf]
    rw [hpr]
    dsimp only
    rw [heS, hb_eq]
  rw [gate_eval_extConfig, gate_eval_extConfig, ← hv_eq, ← hθ_eq] at hb_ne
  exact mul_strictThreshold_neg_of_decide_ne (vOf r) (θOf r) hb_ne

/-- Paturi–Saks subcube slicing lemma: if a depth-two linear threshold circuit `C` on `ι → Bool`
computes `BooleanFunction.parity`, then for every coordinate `j₀ : ι` there exist
`2 * C.inputDegree j₀` affine hyperplanes strictly slicing every hypercube edge of the
codimension-one subcube `{j : ι // j ≠ j₀} → Bool`. -/
theorem exists_subcube_slicing_of_computes_parity {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : DepthTwoThresholdCircuit ι} (hC : C.Computes BooleanFunction.parity) (j₀ : ι) :
    ∃ (v' : Fin (2 * C.inputDegree j₀) → {j : ι // j ≠ j₀} → ℝ)
      (μ' : Fin (2 * C.inputDegree j₀) → ℝ),
      ∀ z w : {j : ι // j ≠ j₀} → Bool,
        (SimpleGraph.indexedHypercubeGraph {j : ι // j ≠ j₀}).Adj z w →
          ∃ r : Fin (2 * C.inputDegree j₀),
            (dotProduct (Matrix.bangSignVec z) (v' r) - μ' r) *
              (dotProduct (Matrix.bangSignVec w) (v' r) - μ' r) < 0 :=
  exists_subcube_slicing_of_adj_flip (fun _ _ ↦ adj_flip_of_computes_parity hC) j₀

/-- Paturi–Saks subcube slicing lemma for negated parity `!BooleanFunction.parity`. -/
theorem exists_subcube_slicing_of_computes_not_parity {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : DepthTwoThresholdCircuit ι}
    (hC : C.Computes (fun x ↦ !BooleanFunction.parity x)) (j₀ : ι) :
    ∃ (v' : Fin (2 * C.inputDegree j₀) → {j : ι // j ≠ j₀} → ℝ)
      (μ' : Fin (2 * C.inputDegree j₀) → ℝ),
      ∀ z w : {j : ι // j ≠ j₀} → Bool,
        (SimpleGraph.indexedHypercubeGraph {j : ι // j ≠ j₀}).Adj z w →
          ∃ r : Fin (2 * C.inputDegree j₀),
            (dotProduct (Matrix.bangSignVec z) (v' r) - μ' r) *
              (dotProduct (Matrix.bangSignVec w) (v' r) - μ' r) < 0 :=
  exists_subcube_slicing_of_adj_flip (fun _ _ ↦ adj_flip_of_computes_not_parity hC) j₀

/-! ### Coordinate Specialization to `Fin (n + 1)` and `hypercubeGraph n` -/

private noncomputable def succAboveSubcubeEquiv {n : ℕ} (j₀ : Fin (n + 1)) :
    Fin n ≃ {j : Fin (n + 1) // j ≠ j₀} :=
  Equiv.ofBijective (fun u ↦ ⟨j₀.succAbove u, Fin.succAbove_ne j₀ u⟩)
    ⟨fun _ _ h ↦ Fin.succAbove_right_injective (Subtype.ext_iff.mp h),
      fun ⟨_, hj⟩ ↦ let ⟨u, hu⟩ := Fin.exists_succAbove_eq hj; ⟨u, Subtype.ext hu⟩⟩

private lemma exists_fin_slicing_of_subcube {n : ℕ}
    {C : DepthTwoThresholdCircuit (Fin (n + 1))} {j₀ : Fin (n + 1)}
    (hsub : ∃ (v₀ : Fin (2 * C.inputDegree j₀) → {j : Fin (n + 1) // j ≠ j₀} → ℝ)
      (μ₀ : Fin (2 * C.inputDegree j₀) → ℝ),
      ∀ z w : {j : Fin (n + 1) // j ≠ j₀} → Bool,
        (SimpleGraph.indexedHypercubeGraph {j : Fin (n + 1) // j ≠ j₀}).Adj z w →
          ∃ r : Fin (2 * C.inputDegree j₀),
            (dotProduct (Matrix.bangSignVec z) (v₀ r) - μ₀ r) *
              (dotProduct (Matrix.bangSignVec w) (v₀ r) - μ₀ r) < 0) :
    ∃ (v' : Fin (2 * C.inputDegree j₀) → Fin n → ℝ) (μ' : Fin (2 * C.inputDegree j₀) → ℝ),
      ∀ z w : Fin n → Bool, (SimpleGraph.hypercubeGraph n).Adj z w →
        ∃ r : Fin (2 * C.inputDegree j₀),
          (dotProduct (Matrix.bangSignVec z) (v' r) - μ' r) *
            (dotProduct (Matrix.bangSignVec w) (v' r) - μ' r) < 0 := by
  obtain ⟨v₀, μ₀, hv₀⟩ := hsub
  let e := succAboveSubcubeEquiv j₀
  refine ⟨fun r u ↦ v₀ r (e u), μ₀, fun z w hadj ↦ ?_⟩
  obtain ⟨k, hne, heq⟩ := SimpleGraph.hypercubeGraph_adj.mp hadj
  have hadj' : (SimpleGraph.indexedHypercubeGraph {j : Fin (n + 1) // j ≠ j₀}).Adj
      (z ∘ e.symm) (w ∘ e.symm) := by
    rw [SimpleGraph.indexedHypercubeGraph_adj]
    refine ⟨e k, by simpa using hne, fun u hu ↦ heq (e.symm u) fun h ↦
      hu (by simp [← h])⟩
  obtain ⟨r, hr⟩ := hv₀ (z ∘ e.symm) (w ∘ e.symm) hadj'
  have hdot : ∀ y : Fin n → Bool,
      dotProduct (Matrix.bangSignVec y) (fun u ↦ v₀ r (e u)) =
        dotProduct (Matrix.bangSignVec (y ∘ e.symm)) (v₀ r) := fun y ↦
    Fintype.sum_equiv e _ _ fun u ↦ by simp [Matrix.bangSignVec_apply]
  exact ⟨r, hdot z ▸ hdot w ▸ hr⟩

/-- Coordinate-indexed Paturi–Saks slicing on `Fin (n + 1)`: if `C` computes
`BooleanFunction.parity` on `Fin (n + 1) → Bool`, then deleting any coordinate `j₀` yields
`2 * C.inputDegree j₀` hyperplanes in `Fin n → ℝ` strictly slicing every edge of
`SimpleGraph.hypercubeGraph n`. -/
theorem exists_fin_slicing_of_computes_parity {n : ℕ}
    {C : DepthTwoThresholdCircuit (Fin (n + 1))}
    (hC : C.Computes BooleanFunction.parity) (j₀ : Fin (n + 1)) :
    ∃ (v' : Fin (2 * C.inputDegree j₀) → Fin n → ℝ) (μ' : Fin (2 * C.inputDegree j₀) → ℝ),
      ∀ z w : Fin n → Bool, (SimpleGraph.hypercubeGraph n).Adj z w →
        ∃ r : Fin (2 * C.inputDegree j₀),
          (dotProduct (Matrix.bangSignVec z) (v' r) - μ' r) *
            (dotProduct (Matrix.bangSignVec w) (v' r) - μ' r) < 0 :=
  exists_fin_slicing_of_subcube (C.exists_subcube_slicing_of_computes_parity hC j₀)

/-- Coordinate-indexed Paturi–Saks slicing on `Fin (n + 1)` for negated parity. -/
theorem exists_fin_slicing_of_computes_not_parity {n : ℕ}
    {C : DepthTwoThresholdCircuit (Fin (n + 1))}
    (hC : C.Computes (fun x ↦ !BooleanFunction.parity x)) (j₀ : Fin (n + 1)) :
    ∃ (v' : Fin (2 * C.inputDegree j₀) → Fin n → ℝ) (μ' : Fin (2 * C.inputDegree j₀) → ℝ),
      ∀ z w : Fin n → Bool, (SimpleGraph.hypercubeGraph n).Adj z w →
        ∃ r : Fin (2 * C.inputDegree j₀),
          (dotProduct (Matrix.bangSignVec z) (v' r) - μ' r) *
            (dotProduct (Matrix.bangSignVec w) (v' r) - μ' r) < 0 :=
  exists_fin_slicing_of_subcube (C.exists_subcube_slicing_of_computes_not_parity hC j₀)

end DepthTwoThresholdCircuit

/-! ### Two-Variable Parity Witnesses and Single-Gate Separation -/

private lemma parity_fin2_eq_bne (x : Fin 2 → Bool) :
    BooleanFunction.parity x = (x 0 != x 1) := by
  let x₀ : Fin 2 → Bool := fun _ ↦ false
  cases hx0 : x 0 <;> cases hx1 : x 1
  · have hx : x = x₀ := by ext i; fin_cases i <;> [exact hx0; exact hx1]
    rw [hx]
    simp [x₀]
  · have hx : x = BooleanFunction.flipCoord 1 x₀ := by
      ext i
      fin_cases i <;> simp [BooleanFunction.flipCoord_apply, x₀, hx0, hx1]
    rw [hx]
    simp [x₀]
  · have hx : x = BooleanFunction.flipCoord 0 x₀ := by
      ext i
      fin_cases i <;> simp [BooleanFunction.flipCoord_apply, x₀, hx0, hx1]
    rw [hx]
    simp [x₀]
  · have hx : x = BooleanFunction.flipCoord 1 (BooleanFunction.flipCoord 0 x₀) := by
      ext i
      fin_cases i <;> simp [BooleanFunction.flipCoord_apply, x₀, hx0, hx1]
    rw [hx]
    simp [x₀]

/-- No single linear threshold gate on `Fin 2 → Bool` computes two-variable parity. -/
theorem not_exists_linearThresholdGate_computes_parity_fin2 :
    ¬ ∃ g : LinearThresholdGate (Fin 2), g.Computes BooleanFunction.parity := by
  rintro ⟨g, hg⟩
  have h00 : g.eval (fun _ ↦ false) = false := (hg _).trans (parity_fin2_eq_bne _)
  have h11 : g.eval (fun _ ↦ true) = false := (hg _).trans (parity_fin2_eq_bne _)
  have h10 : g.eval (fun i ↦ i == 0) = true := (hg _).trans (parity_fin2_eq_bne _)
  have h01 : g.eval (fun i ↦ i == 1) = true := (hg _).trans (parity_fin2_eq_bne _)
  rw [LinearThresholdGate.eval_eq_false_iff, Fin.sum_univ_two] at h00 h11
  rw [LinearThresholdGate.eval_eq_true_iff, Fin.sum_univ_two] at h10 h01
  simp only [Matrix.bangSignVec_apply, Fin.isValue] at h00 h11 h10 h01
  norm_num at h00 h11 h10 h01
  linarith

/-- Explicit six-wire depth-two linear threshold circuit computing `BooleanFunction.parity` on
`Fin 2 → Bool` via two opposite-sign conjunction gates and a top disjunction gate. -/
def parityFin2Circuit : DepthTwoThresholdCircuit (Fin 2) where
  firstLayerSize := 2
  firstLayer i :=
    if i = 0 then { weights := fun j ↦ if j = 0 then 1 else -1, threshold := 1 }
    else { weights := fun j ↦ if j = 0 then -1 else 1, threshold := 1 }
  outputGate := { weights := fun _ ↦ 1, threshold := 0 }

/-- `PaperLib.BooleanCircuit.parityFin2Circuit` computes two-variable parity on `Fin 2 → Bool`. -/
theorem parityFin2Circuit_computes_parity :
    parityFin2Circuit.Computes BooleanFunction.parity := by
  intro x
  rw [parity_fin2_eq_bne, DepthTwoThresholdCircuit.eval_apply, parityFin2Circuit]
  cases hx0 : x 0 <;> cases hx1 : x 1 <;>
  · simp only [LinearThresholdGate.eval_apply, Fin.sum_univ_two, Matrix.bangSignVec_apply,
      Fin.isValue, hx0, hx1, Bool.false_eq_true, ↓reduceIte, one_ne_zero]
    norm_num

private lemma parityFin2Circuit_firstLayer_wireCount (i : Fin 2) :
    (parityFin2Circuit.firstLayer i).wireCount = 2 := by
  rw [LinearThresholdGate.wireCount_eq_card_filter]
  have hset : (Finset.univ : Finset (Fin 2)).filter
      (fun j : Fin 2 ↦ (parityFin2Circuit.firstLayer i).weights j ≠ 0) = Finset.univ := by
    ext j
    fin_cases i <;> fin_cases j <;> simp [parityFin2Circuit]
  exact congrArg Finset.card hset

/-- `PaperLib.BooleanCircuit.parityFin2Circuit` has total wire count `6`. -/
theorem parityFin2Circuit_wireCount : parityFin2Circuit.wireCount = 6 := by
  have hout : parityFin2Circuit.outputGate.wireCount = 2 := by
    rw [LinearThresholdGate.wireCount_eq_card_filter]
    have hset : Finset.univ.filter
        (fun j : Fin parityFin2Circuit.firstLayerSize ↦
          parityFin2Circuit.outputGate.weights j ≠ 0) = Finset.univ := by
      ext j
      simp [parityFin2Circuit]
    rw [hset]
    rfl
  rw [DepthTwoThresholdCircuit.wireCount_eq_add,
    DepthTwoThresholdCircuit.firstLayerWireCount_eq_sum]
  change (∑ i : Fin 2, (parityFin2Circuit.firstLayer i).wireCount) +
    parityFin2Circuit.outputGate.wireCount = 6
  rw [Fin.sum_univ_two, parityFin2Circuit_firstLayer_wireCount 0,
    parityFin2Circuit_firstLayer_wireCount 1, hout]

example : parityFin2Circuit.firstLayerWireCount = 4 ∧
    (∀ j : Fin 2, 1 ≤ parityFin2Circuit.inputDegree j) :=
  ⟨by rw [DepthTwoThresholdCircuit.firstLayerWireCount_eq_sum]
      change (∑ i : Fin 2, (parityFin2Circuit.firstLayer i).wireCount) = 4
      rw [Fin.sum_univ_two, parityFin2Circuit_firstLayer_wireCount 0,
        parityFin2Circuit_firstLayer_wireCount 1],
    fun j ↦ parityFin2Circuit.one_le_inputDegree_of_computes_parity
      parityFin2Circuit_computes_parity j⟩

end PaperLib.BooleanCircuit

end
