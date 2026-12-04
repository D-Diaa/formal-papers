module

public import PaperLib.Probability.RandomWalk.ElectricalNetwork.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Sum
import TauCeti.Probability.Kernel.Invariance

/-!
# Vertex-Weighted Conductance Networks and Reversible Walk Kernels

This module develops vertex-weighted conductance networks and reversible Markov transition kernels
on countable locally finite graphs `(G : SimpleGraph V) [G.LocallyFinite]`, extending
`PaperLib.Probability.RandomWalk.ElectricalNetwork` beyond finite vertex types in Lean with
standard axioms.

Given a locally finite simple graph `G` and positive vertex weights `w : V → ℝ`, each undirected
edge `{u, v}` receives conductance `c_w(u, v) = w u * w v`, each vertex `v` has neighbor weight sum
`W_G(v) = ∑ u ∈ G.neighborFinset v, w u`, and the vertex-weighted walk transitions from `v` to each
neighbor `u` with probability `w u / W_G(v)`. This walk is reversible with respect to the
unnormalized vertex-weighted stationary measure `π_w(v) = w v * W_G(v)`, agrees with
`conductanceKernel` and `conductanceMeasure` on finite graphs, and degenerates to the
vertex-independent distribution `u ↦ w u / ∑ u', w u'` (with invariant measure `u ↦ w u`) under
complete-looped mean-field coupling.

## Main declarations

- `PaperLib.ProbabilityTheory.weightedEdgeConductance`,
  `PaperLib.ProbabilityTheory.neighborWeightSum`,
  `PaperLib.ProbabilityTheory.weightedStationaryWeight`: symmetric edge conductances `w u * w v`,
  local neighbor weight sums, and degree-weighted stationary weights
  `w v * neighborWeightSum G w v`.
- `PaperLib.ProbabilityTheory.weightedNeighborPMF`,
  `PaperLib.ProbabilityTheory.weightedNeighborKernel`,
  `PaperLib.ProbabilityTheory.instIsMarkovKernelWeightedNeighborKernel`: one-step transition
  probability mass functions and Markov transition kernel on countable locally finite graphs.
- `PaperLib.ProbabilityTheory.detailed_balance_weightedNeighborKernel`,
  `PaperLib.ProbabilityTheory.detailed_balance_weightedNeighborKernel_real`,
  `PaperLib.ProbabilityTheory.weightedStationaryMeasure`,
  `PaperLib.ProbabilityTheory.isReversible_weightedNeighborKernel`,
  `PaperLib.ProbabilityTheory.invariant_weightedNeighborKernel`: detailed balance, measure
  reversibility, and stationarity of `weightedStationaryMeasure`.
- `PaperLib.ProbabilityTheory.weightedNNRealConductance`,
  `PaperLib.ProbabilityTheory.isConductanceNetwork_weightedNNRealConductance`,
  `PaperLib.ProbabilityTheory.weightedNeighborKernel_eq_conductanceKernel`,
  `PaperLib.ProbabilityTheory.weightedStationaryMeasure_eq_conductanceMeasure`: interoperability
  with `PaperLib.Probability.RandomWalk.ElectricalNetwork` on finite vertex types.
- `PaperLib.ProbabilityTheory.completeLoopPMF`,
  `PaperLib.ProbabilityTheory.completeLoopKernel`,
  `PaperLib.ProbabilityTheory.completeLoopKernel_apply_singleton`,
  `PaperLib.ProbabilityTheory.invariant_completeLoopKernel`,
  `PaperLib.ProbabilityTheory.invariant_measure_of_neighborWeightSum_const`: complete-looped
  mean-field degeneration and constant neighbor-sum invariance.
- `Fin 3` and `Fin 4` witnesses: non-constant `neighborWeightSum` on `pathGraph 3` and
  `pathGraph 4` versus vertex-independent `completeLoopKernel`, reversibility of
  `weightedNeighborKernel`, and failure of stationarity for unweighted `w` when vertex degrees
  differ.

## References

- R. Lyons, *Random Walks and Percolation on Trees*, Ann. Probab. (1990),
  doi:10.1214/aop/1176990730.
- R. Pemantle, *Vertex-reinforced random walk*, Probab. Theory Relat. Fields (1992),
  doi:10.1007/bf01205239.
- R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  doi:10.1017/9781316672815.
- O. Kallenberg, *Foundations of Modern Probability*, Springer, 2021,
  doi:10.1007/978-3-030-61871-1.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace PaperLib.ProbabilityTheory

/-! ### Vertex-weighted conductances, neighbor sums, and stationary weights -/

section WeightedConductanceDefs

variable {V : Type*}

/-- The **vertex-weighted edge conductance** `c_w(u, v)` on a simple graph `G` with vertex
weights `w : V → ℝ`, equal to `w u * w v` when `G.Adj u v` and `0` otherwise. -/
noncomputable def weightedEdgeConductance (G : SimpleGraph V) (w : V → ℝ) (u v : V) : ℝ := by
  classical
  exact if G.Adj u v then w u * w v else 0

/-- Definitional expansion of `weightedEdgeConductance`. -/
theorem weightedEdgeConductance_def (G : SimpleGraph V) (w : V → ℝ) (u v : V) :
    weightedEdgeConductance G w u v =
      @ite ℝ (G.Adj u v) (Classical.propDecidable (G.Adj u v)) (w u * w v) 0 := by rfl

/-- Adjacent vertices `u` and `v` have weighted edge conductance `w u * w v`. -/
@[simp, grind =]
theorem weightedEdgeConductance_of_adj {G : SimpleGraph V} (w : V → ℝ) {u v : V}
    (h : G.Adj u v) :
    weightedEdgeConductance G w u v = w u * w v := by
  classical
  exact (weightedEdgeConductance_def G w u v).trans (ite_eq_left_iff.mpr fun hn ↦ absurd h hn)

/-- Non-adjacent vertices `u` and `v` have weighted edge conductance `0`. -/
@[simp, grind =]
theorem weightedEdgeConductance_of_not_adj {G : SimpleGraph V} (w : V → ℝ) {u v : V}
    (h : ¬ G.Adj u v) :
    weightedEdgeConductance G w u v = 0 := by
  classical
  exact (weightedEdgeConductance_def G w u v).trans (ite_eq_right_iff.mpr fun hy ↦ absurd hy h)

/-- Diagonal entries of `weightedEdgeConductance` vanish because `G` is loopless. -/
theorem weightedEdgeConductance_self (G : SimpleGraph V) (w : V → ℝ) (v : V) :
    weightedEdgeConductance G w v v = 0 :=
  weightedEdgeConductance_of_not_adj w (G.loopless.irrefl v)

/-- Symmetry of `weightedEdgeConductance` in its vertex arguments. -/
theorem weightedEdgeConductance_symm (G : SimpleGraph V) (w : V → ℝ) (u v : V) :
    weightedEdgeConductance G w u v = weightedEdgeConductance G w v u := by
  by_cases h : G.Adj u v
  · rw [weightedEdgeConductance_of_adj w h, weightedEdgeConductance_of_adj w h.symm, mul_comm]
  · rw [weightedEdgeConductance_of_not_adj w h,
      weightedEdgeConductance_of_not_adj w fun hvu ↦ h hvu.symm]

/-- Nonnegativity of `weightedEdgeConductance` when all vertex weights are nonnegative. -/
theorem weightedEdgeConductance_nonneg (G : SimpleGraph V) {w : V → ℝ} (hw : ∀ x, 0 ≤ w x)
    (u v : V) :
    0 ≤ weightedEdgeConductance G w u v := by
  by_cases h : G.Adj u v
  · rw [weightedEdgeConductance_of_adj w h]; exact mul_nonneg (hw u) (hw v)
  · rw [weightedEdgeConductance_of_not_adj w h]

/-- Strict positivity of `weightedEdgeConductance` on edges when all vertex weights are positive. -/
theorem weightedEdgeConductance_pos {G : SimpleGraph V} {w : V → ℝ} (hw : ∀ x, 0 < w x)
    {u v : V} (h : G.Adj u v) :
    0 < weightedEdgeConductance G w u v := by
  rw [weightedEdgeConductance_of_adj w h]
  exact mul_pos (hw u) (hw v)

/-- Characterization of strict positivity of `weightedEdgeConductance` when vertex weights are
strictly positive. -/
theorem weightedEdgeConductance_pos_iff {G : SimpleGraph V} {w : V → ℝ} (hw : ∀ x, 0 < w x)
    (u v : V) :
    0 < weightedEdgeConductance G w u v ↔ G.Adj u v := by
  by_cases h : G.Adj u v
  · simp [h, mul_pos (hw u) (hw v)]
  · simp [h]

/-- The **neighbor weight sum** `W_G(v) = ∑ u ∈ G.neighborFinset v, w u` of vertex weights `w`
over the neighbors of `v` in a locally finite graph `G`. -/
noncomputable def neighborWeightSum (G : SimpleGraph V) [G.LocallyFinite] (w : V → ℝ)
    (v : V) : ℝ :=
  ∑ u ∈ G.neighborFinset v, w u

/-- Definitional expansion of `neighborWeightSum`. -/
theorem neighborWeightSum_def (G : SimpleGraph V) [G.LocallyFinite] (w : V → ℝ) (v : V) :
    neighborWeightSum G w v = ∑ u ∈ G.neighborFinset v, w u := by rfl

/-- Nonnegativity of `neighborWeightSum` when all vertex weights are nonnegative. -/
theorem neighborWeightSum_nonneg (G : SimpleGraph V) [G.LocallyFinite] {w : V → ℝ}
    (hw : ∀ u, 0 ≤ w u) (v : V) :
    0 ≤ neighborWeightSum G w v :=
  Finset.sum_nonneg fun u _ ↦ hw u

/-- Strict positivity of `neighborWeightSum` when all vertex weights are positive and `v` has at
least one neighbor. -/
theorem neighborWeightSum_pos {G : SimpleGraph V} [G.LocallyFinite] {w : V → ℝ}
    (hw : ∀ u, 0 < w u) {v : V} (hv : (G.neighborFinset v).Nonempty) :
    0 < neighborWeightSum G w v :=
  Finset.sum_pos (fun u _ ↦ hw u) hv

/-- Strict positivity of `neighborWeightSum` when all vertex weights are positive and
`0 < G.degree v`. -/
theorem neighborWeightSum_pos_of_degree_pos {G : SimpleGraph V} [G.LocallyFinite] {w : V → ℝ}
    (hw : ∀ u, 0 < w u) {v : V} (hdeg : 0 < G.degree v) :
    0 < neighborWeightSum G w v :=
  neighborWeightSum_pos hw (Finset.card_pos.mp (G.card_neighborFinset_eq_degree v ▸ hdeg))

/-- Evaluation of `neighborWeightSum` on a constant vertex weight `fun _ ↦ c`. -/
theorem neighborWeightSum_const (G : SimpleGraph V) [G.LocallyFinite] (c : ℝ) (v : V) :
    neighborWeightSum G (fun _ ↦ c) v = (G.degree v : ℝ) * c := by
  rw [neighborWeightSum_def, Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul]

/-- The **vertex-weighted stationary weight** `π_w(v) = w v * neighborWeightSum G w v` at a vertex
`v` of a locally finite graph `G`. -/
noncomputable def weightedStationaryWeight (G : SimpleGraph V) [G.LocallyFinite] (w : V → ℝ)
    (v : V) : ℝ :=
  w v * neighborWeightSum G w v

/-- Definitional expansion of `weightedStationaryWeight`. -/
theorem weightedStationaryWeight_def (G : SimpleGraph V) [G.LocallyFinite] (w : V → ℝ) (v : V) :
    weightedStationaryWeight G w v = w v * neighborWeightSum G w v := by rfl

/-- `weightedStationaryWeight G w v` equals the sum of incident weighted edge conductances
`∑ u ∈ G.neighborFinset v, weightedEdgeConductance G w v u`. -/
theorem weightedStationaryWeight_eq_sum_conductance (G : SimpleGraph V) [G.LocallyFinite]
    (w : V → ℝ) (v : V) :
    weightedStationaryWeight G w v =
      ∑ u ∈ G.neighborFinset v, weightedEdgeConductance G w v u := by
  rw [weightedStationaryWeight_def, neighborWeightSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  rw [weightedEdgeConductance_of_adj w ((G.mem_neighborFinset v u).mp hu)]

/-- Nonnegativity of `weightedStationaryWeight` when all vertex weights are nonnegative. -/
theorem weightedStationaryWeight_nonneg (G : SimpleGraph V) [G.LocallyFinite] {w : V → ℝ}
    (hw : ∀ u, 0 ≤ w u) (v : V) :
    0 ≤ weightedStationaryWeight G w v :=
  mul_nonneg (hw v) (neighborWeightSum_nonneg G hw v)

/-- Strict positivity of `weightedStationaryWeight` when all vertex weights are positive and `v`
has at least one neighbor. -/
theorem weightedStationaryWeight_pos {G : SimpleGraph V} [G.LocallyFinite] {w : V → ℝ}
    (hw : ∀ u, 0 < w u) {v : V} (hv : (G.neighborFinset v).Nonempty) :
    0 < weightedStationaryWeight G w v :=
  mul_pos (hw v) (neighborWeightSum_pos hw hv)

/-- Strict positivity of `weightedStationaryWeight` when all vertex weights are positive and
`0 < G.degree v`. -/
theorem weightedStationaryWeight_pos_of_degree_pos {G : SimpleGraph V} [G.LocallyFinite]
    {w : V → ℝ} (hw : ∀ u, 0 < w u) {v : V} (hdeg : 0 < G.degree v) :
    0 < weightedStationaryWeight G w v :=
  mul_pos (hw v) (neighborWeightSum_pos_of_degree_pos hw hdeg)

end WeightedConductanceDefs

/-! ### Vertex-weighted neighbor Markov kernel -/

section WeightedNeighborKernel

variable {V : Type*}

/-- One-step transition probability mass function at vertex `v` for the vertex-weighted random
walk on `(G, w)`. -/
noncomputable def weightedNeighborPMF (G : SimpleGraph V) [G.LocallyFinite] (w : V → ℝ)
    (hw : ∀ v, 0 < w v) (hdeg : ∀ v, 0 < G.degree v) (v : V) : PMF V := by
  classical
  refine ⟨fun u ↦ if G.Adj v u then ENNReal.ofReal (w u / neighborWeightSum G w v) else 0, ?_⟩
  rw [CompleteLattice.summable.hasSum_iff]
  have hsupp : Function.support
      (fun u ↦ if G.Adj v u then ENNReal.ofReal (w u / neighborWeightSum G w v) else 0) ⊆
      (G.neighborFinset v : Set V) := fun u hu ↦ by
    simp only [Function.mem_support, ne_eq] at hu
    by_cases hadj : G.Adj v u
    · exact (G.mem_neighborFinset v u).mpr hadj
    · simp [hadj] at hu
  rw [tsum_eq_sum (s := G.neighborFinset v) fun u hu ↦ by
    by_contra hne
    exact hu (Finset.mem_coe.mp (hsupp (by simpa [Function.mem_support] using hne)))]
  have hsum_eq : ∑ u ∈ G.neighborFinset v,
      (if G.Adj v u then ENNReal.ofReal (w u / neighborWeightSum G w v) else 0) =
      ∑ u ∈ G.neighborFinset v, ENNReal.ofReal (w u / neighborWeightSum G w v) :=
    Finset.sum_congr rfl fun u hu ↦
      ite_eq_left_iff.mpr fun hn ↦ absurd ((G.mem_neighborFinset v u).mp hu) hn
  have hvpos : 0 < neighborWeightSum G w v := neighborWeightSum_pos_of_degree_pos hw (hdeg v)
  rw [hsum_eq, ← ENNReal.ofReal_sum_of_nonneg (fun u _ ↦ div_nonneg (hw u).le hvpos.le)]
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← neighborWeightSum_def]
  rw [mul_inv_cancel₀ hvpos.ne', ENNReal.ofReal_one]

/-- The **vertex-weighted neighbor random-walk Markov kernel** on a locally finite graph `G`
with positive vertex weights `w` and positive vertex degrees. -/
noncomputable def weightedNeighborKernel (G : SimpleGraph V) [G.LocallyFinite]
    [MeasurableSpace V] [DiscreteMeasurableSpace V] (w : V → ℝ) (hw : ∀ v, 0 < w v)
    (hdeg : ∀ v, 0 < G.degree v) : Kernel V V where
  toFun v := (weightedNeighborPMF G w hw hdeg v).toMeasure
  measurable' := Measurable.of_discrete

/-- Definitional expansion of `weightedNeighborKernel`. -/
theorem weightedNeighborKernel_def (G : SimpleGraph V) [G.LocallyFinite] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (w : V → ℝ) (hw : ∀ v, 0 < w v) (hdeg : ∀ v, 0 < G.degree v) :
    weightedNeighborKernel G w hw hdeg =
      { toFun := fun v ↦ (weightedNeighborPMF G w hw hdeg v).toMeasure
        measurable' := Measurable.of_discrete } := by rfl

/-- Evaluation of `weightedNeighborKernel` at a vertex `v : V`. -/
theorem weightedNeighborKernel_apply (G : SimpleGraph V) [G.LocallyFinite] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (w : V → ℝ) (hw : ∀ v, 0 < w v) (hdeg : ∀ v, 0 < G.degree v)
    (v : V) :
    weightedNeighborKernel G w hw hdeg v = (weightedNeighborPMF G w hw hdeg v).toMeasure := by rfl

/-- `weightedNeighborKernel G w hw hdeg` is a Markov transition kernel on `V`. -/
instance instIsMarkovKernelWeightedNeighborKernel (G : SimpleGraph V) [G.LocallyFinite]
    [MeasurableSpace V] [DiscreteMeasurableSpace V] (w : V → ℝ) (hw : ∀ v, 0 < w v)
    (hdeg : ∀ v, 0 < G.degree v) :
    IsMarkovKernel (weightedNeighborKernel G w hw hdeg) :=
  ⟨fun v ↦ PMF.toMeasure.isProbabilityMeasure (weightedNeighborPMF G w hw hdeg v)⟩

/-- Singleton transition probability of `weightedNeighborKernel G w hw hdeg` from `v` to `u`. -/
@[simp, grind =]
theorem weightedNeighborKernel_apply_singleton (G : SimpleGraph V) [G.LocallyFinite]
    [MeasurableSpace V] [DiscreteMeasurableSpace V] (w : V → ℝ) (hw : ∀ v, 0 < w v)
    (hdeg : ∀ v, 0 < G.degree v) (v u : V) :
    weightedNeighborKernel G w hw hdeg v {u} =
      @ite ℝ≥0∞ (G.Adj v u) (Classical.propDecidable (G.Adj v u))
        (ENNReal.ofReal (w u / neighborWeightSum G w v)) 0 := by
  rw [weightedNeighborKernel_apply,
    PMF.toMeasure_apply_singleton (weightedNeighborPMF G w hw hdeg v) u
      (measurableSet_singleton u)]
  rfl

/-- Singleton transition probability of `weightedNeighborKernel` along an edge `G.Adj v u`. -/
theorem weightedNeighborKernel_apply_singleton_of_adj {G : SimpleGraph V} [G.LocallyFinite]
    [MeasurableSpace V] [DiscreteMeasurableSpace V] (w : V → ℝ) (hw : ∀ v, 0 < w v)
    (hdeg : ∀ v, 0 < G.degree v) {v u : V} (h : G.Adj v u) :
    weightedNeighborKernel G w hw hdeg v {u} =
      ENNReal.ofReal (w u / neighborWeightSum G w v) := by
  classical
  rw [weightedNeighborKernel_apply_singleton]
  exact ite_eq_left_iff.mpr fun hn ↦ absurd h hn

/-- Singleton transition probability of `weightedNeighborKernel` vanishes on non-edges. -/
theorem weightedNeighborKernel_apply_singleton_of_not_adj {G : SimpleGraph V} [G.LocallyFinite]
    [MeasurableSpace V] [DiscreteMeasurableSpace V] (w : V → ℝ) (hw : ∀ v, 0 < w v)
    (hdeg : ∀ v, 0 < G.degree v) {v u : V} (h : ¬ G.Adj v u) :
    weightedNeighborKernel G w hw hdeg v {u} = 0 := by
  classical
  rw [weightedNeighborKernel_apply_singleton]
  exact ite_eq_right_iff.mpr fun hy ↦ absurd hy h

/-- Real-valued singleton transition probability of `weightedNeighborKernel` along an edge. -/
theorem weightedNeighborKernel_real_singleton_of_adj {G : SimpleGraph V} [G.LocallyFinite]
    [MeasurableSpace V] [DiscreteMeasurableSpace V] (w : V → ℝ) (hw : ∀ v, 0 < w v)
    (hdeg : ∀ v, 0 < G.degree v) {v u : V} (h : G.Adj v u) :
    (weightedNeighborKernel G w hw hdeg v).real {u} =
      w u / neighborWeightSum G w v := by
  have hvpos : 0 < neighborWeightSum G w v := neighborWeightSum_pos_of_degree_pos hw (hdeg v)
  rw [Measure.real, weightedNeighborKernel_apply_singleton_of_adj w hw hdeg h,
    ENNReal.toReal_ofReal (div_nonneg (hw u).le hvpos.le)]

/-- Real-valued singleton transition probability of `weightedNeighborKernel` vanishes on
non-edges. -/
theorem weightedNeighborKernel_real_singleton_of_not_adj {G : SimpleGraph V} [G.LocallyFinite]
    [MeasurableSpace V] [DiscreteMeasurableSpace V] (w : V → ℝ) (hw : ∀ v, 0 < w v)
    (hdeg : ∀ v, 0 < G.degree v) {v u : V} (h : ¬ G.Adj v u) :
    (weightedNeighborKernel G w hw hdeg v).real {u} = 0 := by
  rw [Measure.real, weightedNeighborKernel_apply_singleton_of_not_adj w hw hdeg h,
    ENNReal.toReal_zero]

end WeightedNeighborKernel

/-! ### Detailed balance, reversibility, and stationary measure -/

section ReversibilityAndStationarity

variable {V : Type*}

/-- **Detailed balance (real-valued)** for `weightedNeighborKernel` with respect to
`weightedStationaryWeight`: `π_w(u) * P(u, v) = π_w(v) * P(v, u)`. -/
theorem detailed_balance_weightedNeighborKernel_real (G : SimpleGraph V) [G.LocallyFinite]
    [MeasurableSpace V] [DiscreteMeasurableSpace V] (w : V → ℝ) (hw : ∀ v, 0 < w v)
    (hdeg : ∀ v, 0 < G.degree v) (u v : V) :
    weightedStationaryWeight G w u * (weightedNeighborKernel G w hw hdeg u).real {v} =
      weightedStationaryWeight G w v * (weightedNeighborKernel G w hw hdeg v).real {u} := by
  by_cases huv : G.Adj u v
  · have hupos : 0 < neighborWeightSum G w u := neighborWeightSum_pos_of_degree_pos hw (hdeg u)
    have hvpos : 0 < neighborWeightSum G w v := neighborWeightSum_pos_of_degree_pos hw (hdeg v)
    rw [weightedNeighborKernel_real_singleton_of_adj w hw hdeg huv,
      weightedNeighborKernel_real_singleton_of_adj w hw hdeg huv.symm,
      weightedStationaryWeight_def, weightedStationaryWeight_def,
      mul_assoc, mul_div_cancel₀ _ hupos.ne', mul_assoc, mul_div_cancel₀ _ hvpos.ne', mul_comm]
  · rw [weightedNeighborKernel_real_singleton_of_not_adj w hw hdeg huv,
      weightedNeighborKernel_real_singleton_of_not_adj w hw hdeg fun hvu ↦ huv hvu.symm,
      mul_zero, mul_zero]

/-- **Detailed balance (`ℝ≥0∞`-valued)** for `weightedNeighborKernel` with respect to
`weightedStationaryWeight`. -/
theorem detailed_balance_weightedNeighborKernel (G : SimpleGraph V) [G.LocallyFinite]
    [MeasurableSpace V] [DiscreteMeasurableSpace V] (w : V → ℝ) (hw : ∀ v, 0 < w v)
    (hdeg : ∀ v, 0 < G.degree v) (u v : V) :
    ENNReal.ofReal (weightedStationaryWeight G w u) *
        weightedNeighborKernel G w hw hdeg u {v} =
      ENNReal.ofReal (weightedStationaryWeight G w v) *
        weightedNeighborKernel G w hw hdeg v {u} := by
  have hu0 : 0 ≤ weightedStationaryWeight G w u :=
    weightedStationaryWeight_nonneg G (fun x ↦ (hw x).le) u
  have hv0 : 0 ≤ weightedStationaryWeight G w v :=
    weightedStationaryWeight_nonneg G (fun x ↦ (hw x).le) v
  have hL : ENNReal.ofReal
      (weightedStationaryWeight G w u * (weightedNeighborKernel G w hw hdeg u).real {v}) =
      ENNReal.ofReal (weightedStationaryWeight G w u) *
        weightedNeighborKernel G w hw hdeg u {v} := by
    rw [ENNReal.ofReal_mul hu0, ofReal_measureReal]
  have hR : ENNReal.ofReal
      (weightedStationaryWeight G w v * (weightedNeighborKernel G w hw hdeg v).real {u}) =
      ENNReal.ofReal (weightedStationaryWeight G w v) *
        weightedNeighborKernel G w hw hdeg v {u} := by
    rw [ENNReal.ofReal_mul hv0, ofReal_measureReal]
  rw [← hL, ← hR, detailed_balance_weightedNeighborKernel_real G w hw hdeg u v]

/-- The **vertex-weighted stationary measure**
`π_w = Measure.sum (fun v ↦ ENNReal.ofReal (weightedStationaryWeight G w v) • Measure.dirac v)`
on a locally finite graph `G`. -/
noncomputable def weightedStationaryMeasure (G : SimpleGraph V) [G.LocallyFinite]
    [MeasurableSpace V] (w : V → ℝ) : Measure V :=
  Measure.sum fun v ↦ ENNReal.ofReal (weightedStationaryWeight G w v) • Measure.dirac v

/-- Definitional expansion of `weightedStationaryMeasure`. -/
theorem weightedStationaryMeasure_def (G : SimpleGraph V) [G.LocallyFinite]
    [MeasurableSpace V] (w : V → ℝ) :
    weightedStationaryMeasure G w =
      Measure.sum fun v ↦ ENNReal.ofReal (weightedStationaryWeight G w v) • Measure.dirac v := by
  rfl

/-- Singleton mass of `weightedStationaryMeasure` at `v`. -/
@[simp, grind =]
theorem weightedStationaryMeasure_singleton (G : SimpleGraph V) [G.LocallyFinite]
    [MeasurableSpace V] [MeasurableSingletonClass V] (w : V → ℝ) (v : V) :
    weightedStationaryMeasure G w {v} = ENNReal.ofReal (weightedStationaryWeight G w v) :=
  Measure.sum_smul_dirac_singleton

/-- Every singleton has finite mass under `weightedStationaryMeasure G w`. -/
theorem weightedStationaryMeasure_singleton_ne_top (G : SimpleGraph V) [G.LocallyFinite]
    [MeasurableSpace V] [MeasurableSingletonClass V] (w : V → ℝ) (v : V) :
    weightedStationaryMeasure G w {v} ≠ ⊤ := by
  rw [weightedStationaryMeasure_singleton]
  exact ENNReal.ofReal_ne_top

/-- `weightedNeighborKernel G w hw hdeg` is reversible with respect to
`weightedStationaryMeasure G w`. -/
theorem isReversible_weightedNeighborKernel (G : SimpleGraph V) [G.LocallyFinite]
    [Countable V] [MeasurableSpace V] [DiscreteMeasurableSpace V] (w : V → ℝ)
    (hw : ∀ v, 0 < w v) (hdeg : ∀ v, 0 < G.degree v) :
    (weightedNeighborKernel G w hw hdeg).IsReversible (weightedStationaryMeasure G w) := by
  rw [Kernel.isReversible_iff_singleton]
  intro u v
  simp only [weightedStationaryMeasure_singleton]
  exact detailed_balance_weightedNeighborKernel G w hw hdeg u v

/-- `weightedStationaryMeasure G w` is an invariant (stationary) measure for
`weightedNeighborKernel G w hw hdeg`. -/
theorem invariant_weightedNeighborKernel (G : SimpleGraph V) [G.LocallyFinite]
    [Countable V] [MeasurableSpace V] [DiscreteMeasurableSpace V] (w : V → ℝ)
    (hw : ∀ v, 0 < w v) (hdeg : ∀ v, 0 < G.degree v) :
    (weightedNeighborKernel G w hw hdeg).Invariant (weightedStationaryMeasure G w) :=
  (isReversible_weightedNeighborKernel G w hw hdeg).invariant

end ReversibilityAndStationarity

/-! ### Finite-graph interoperability with `ElectricalNetwork` -/

section FiniteInteroperability

variable {V : Type*}

/-- Nonnegative edge conductance network `c_w : V → V → ℝ≥0` induced by positive vertex weights
`w` on a simple graph `G`. -/
noncomputable def weightedNNRealConductance (G : SimpleGraph V) (w : V → ℝ)
    (hw : ∀ v, 0 < w v) (u v : V) : ℝ≥0 :=
  ⟨weightedEdgeConductance G w u v,
    weightedEdgeConductance_nonneg G (fun x ↦ (hw x).le) u v⟩

/-- Real coercion of `weightedNNRealConductance`. -/
@[simp, grind =]
theorem coe_weightedNNRealConductance (G : SimpleGraph V) (w : V → ℝ)
    (hw : ∀ v, 0 < w v) (u v : V) :
    (weightedNNRealConductance G w hw u v : ℝ) = weightedEdgeConductance G w u v := by
  rfl

/-- `weightedNNRealConductance G w hw` is a symmetric conductance network. -/
theorem isConductanceNetwork_weightedNNRealConductance (G : SimpleGraph V) (w : V → ℝ)
    (hw : ∀ v, 0 < w v) :
    IsConductanceNetwork (weightedNNRealConductance G w hw) := by
  rw [isConductanceNetwork_iff]
  intro u v
  ext
  exact weightedEdgeConductance_symm G w u v

/-- On a finite graph, the vertex conductance of `weightedNNRealConductance G w hw` at `v`
coincides with `weightedStationaryWeight G w v`. -/
theorem vertexConductance_weightedNNRealConductance [Fintype V] (G : SimpleGraph V)
    [G.LocallyFinite] (w : V → ℝ) (hw : ∀ v, 0 < w v) (v : V) :
    vertexConductance (weightedNNRealConductance G w hw) v =
      weightedStationaryWeight G w v := by
  classical
  rw [vertexConductance_def, weightedStationaryWeight_eq_sum_conductance]
  simp only [coe_weightedNNRealConductance]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu ↦ ?_
  exact weightedEdgeConductance_of_not_adj w
    (fun hadj ↦ hu ((G.mem_neighborFinset v u).mpr hadj))

/-- On a finite graph, `weightedNeighborKernel G w hw hdeg` coincides with
`conductanceKernel (weightedNNRealConductance G w hw)`. -/
theorem weightedNeighborKernel_eq_conductanceKernel [Fintype V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (G : SimpleGraph V) [G.LocallyFinite] (w : V → ℝ)
    (hw : ∀ v, 0 < w v) (hdeg : ∀ v, 0 < G.degree v) :
    weightedNeighborKernel G w hw hdeg =
      conductanceKernel (weightedNNRealConductance G w hw) := by
  refine Kernel.ext fun v ↦ Measure.ext_of_singleton fun u ↦ ?_
  have hvpos : 0 < vertexConductance (weightedNNRealConductance G w hw) v := by
    rw [vertexConductance_weightedNNRealConductance]
    exact weightedStationaryWeight_pos_of_degree_pos hw (hdeg v)
  rw [conductanceKernel_apply_singleton_of_pos hvpos u,
    vertexConductance_weightedNNRealConductance, coe_weightedNNRealConductance]
  by_cases hadj : G.Adj v u
  · rw [weightedNeighborKernel_apply_singleton_of_adj w hw hdeg hadj,
      weightedEdgeConductance_of_adj w hadj, weightedStationaryWeight_def,
      mul_div_mul_left _ _ (hw v).ne']
  · rw [weightedNeighborKernel_apply_singleton_of_not_adj w hw hdeg hadj,
      weightedEdgeConductance_of_not_adj w hadj, zero_div, ENNReal.ofReal_zero]

/-- On a finite graph, `weightedStationaryMeasure G w` coincides with
`conductanceMeasure (weightedNNRealConductance G w hw)`. -/
theorem weightedStationaryMeasure_eq_conductanceMeasure [Fintype V] [MeasurableSpace V]
    (G : SimpleGraph V) [G.LocallyFinite] (w : V → ℝ) (hw : ∀ v, 0 < w v) :
    weightedStationaryMeasure G w =
      conductanceMeasure (weightedNNRealConductance G w hw) := by
  rw [weightedStationaryMeasure_def, Measure.sum_fintype, conductanceMeasure_def]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [vertexConductance_weightedNNRealConductance]

end FiniteInteroperability

/-! ### Complete-looped mean-field degeneration -/

section CompleteLoopMeanField

variable {V : Type*}

/-- Vertex-independent transition probability mass function `u ↦ w u / ∑ u', w u'` on a
nonempty finite vertex set `V`. -/
noncomputable def completeLoopPMF [Fintype V] [Nonempty V] (w : V → ℝ)
    (hw : ∀ v, 0 < w v) : PMF V := by
  refine ⟨fun u ↦ ENNReal.ofReal (w u / ∑ u' : V, w u'), ?_⟩
  rw [CompleteLattice.summable.hasSum_iff, tsum_fintype]
  have htot : 0 < ∑ u' : V, w u' :=
    Finset.sum_pos (fun u' _ ↦ hw u') Finset.univ_nonempty
  rw [← ENNReal.ofReal_sum_of_nonneg (fun u _ ↦ div_nonneg (hw u).le htot.le)]
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
  rw [mul_inv_cancel₀ htot.ne', ENNReal.ofReal_one]

/-- The **complete-looped mean-field Markov kernel** on a nonempty finite state space `V`,
sending every vertex `v` to the `v`-independent distribution `u ↦ w u / ∑ u', w u'`. -/
noncomputable def completeLoopKernel [Fintype V] [Nonempty V] [MeasurableSpace V]
    (w : V → ℝ) (hw : ∀ v, 0 < w v) : Kernel V V :=
  Kernel.const V (completeLoopPMF w hw).toMeasure

/-- Definitional expansion of `completeLoopKernel`. -/
theorem completeLoopKernel_def [Fintype V] [Nonempty V] [MeasurableSpace V]
    (w : V → ℝ) (hw : ∀ v, 0 < w v) :
    completeLoopKernel w hw = Kernel.const V (completeLoopPMF w hw).toMeasure := by rfl

/-- `completeLoopKernel w hw` is a Markov transition kernel on `V`. -/
instance instIsMarkovKernelCompleteLoopKernel [Fintype V] [Nonempty V] [MeasurableSpace V]
    (w : V → ℝ) (hw : ∀ v, 0 < w v) :
    IsMarkovKernel (completeLoopKernel w hw) := by
  rw [completeLoopKernel_def]
  infer_instance

/-- Singleton transition probability of `completeLoopKernel w hw` from `v` to `u`, which is
independent of the starting vertex `v`. -/
@[simp, grind =]
theorem completeLoopKernel_apply_singleton [Fintype V] [Nonempty V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (w : V → ℝ) (hw : ∀ v, 0 < w v) (v u : V) :
    completeLoopKernel w hw v {u} = ENNReal.ofReal (w u / ∑ u' : V, w u') := by
  rw [completeLoopKernel_def, Kernel.const_apply,
    PMF.toMeasure_apply_singleton _ u (measurableSet_singleton u)]
  rfl

/-- Row distributions of `completeLoopKernel w hw` are identical across all starting vertices. -/
theorem completeLoopKernel_apply_eq [Fintype V] [Nonempty V] [MeasurableSpace V]
    (w : V → ℝ) (hw : ∀ v, 0 < w v) (v₁ v₂ : V) :
    completeLoopKernel w hw v₁ = completeLoopKernel w hw v₂ := by
  rw [completeLoopKernel_def, Kernel.const_apply, Kernel.const_apply]

/-- `completeLoopKernel w hw` is reversible with respect to the unnormalized vertex-weight
measure `Measure.sum fun u ↦ ENNReal.ofReal (w u) • Measure.dirac u`. -/
theorem isReversible_completeLoopKernel [Fintype V] [Nonempty V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (w : V → ℝ) (hw : ∀ v, 0 < w v) :
    (completeLoopKernel w hw).IsReversible
      (Measure.sum fun u : V ↦ ENNReal.ofReal (w u) • Measure.dirac u) := by
  rw [Kernel.isReversible_iff_singleton]
  intro x y
  rw [Measure.sum_smul_dirac_singleton, Measure.sum_smul_dirac_singleton,
    completeLoopKernel_apply_singleton, completeLoopKernel_apply_singleton]
  rw [← ENNReal.ofReal_mul (hw x).le, ← ENNReal.ofReal_mul (hw y).le]
  congr 1
  ring

/-- The unnormalized vertex-weight measure `Measure.sum fun u ↦ ENNReal.ofReal (w u) •
Measure.dirac u` is invariant under `completeLoopKernel w hw`. -/
theorem invariant_completeLoopKernel [Fintype V] [Nonempty V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (w : V → ℝ) (hw : ∀ v, 0 < w v) :
    (completeLoopKernel w hw).Invariant
      (Measure.sum fun u : V ↦ ENNReal.ofReal (w u) • Measure.dirac u) :=
  (isReversible_completeLoopKernel w hw).invariant

/-- Whenever `neighborWeightSum G w` takes a constant value `C` across all vertices, the
unnormalized vertex-weight measure `Measure.sum fun v ↦ ENNReal.ofReal (w v) • Measure.dirac v`
is invariant under `weightedNeighborKernel G w hw hdeg`. -/
theorem invariant_measure_of_neighborWeightSum_const (G : SimpleGraph V) [G.LocallyFinite]
    [Nonempty V] [Countable V] [MeasurableSpace V] [DiscreteMeasurableSpace V] (w : V → ℝ)
    (hw : ∀ v, 0 < w v) (hdeg : ∀ v, 0 < G.degree v) {C : ℝ}
    (hconst : ∀ v, neighborWeightSum G w v = C) :
    (weightedNeighborKernel G w hw hdeg).Invariant
      (Measure.sum fun v : V ↦ ENNReal.ofReal (w v) • Measure.dirac v) := by
  refine Kernel.IsReversible.invariant (Kernel.isReversible_iff_singleton.mpr fun u v ↦ ?_)
  rw [Measure.sum_smul_dirac_singleton, Measure.sum_smul_dirac_singleton]
  have hdb := detailed_balance_weightedNeighborKernel G w hw hdeg u v
  have hCpos : 0 < C := by
    have hv := Classical.arbitrary V
    have := neighborWeightSum_pos_of_degree_pos hw (hdeg hv)
    rwa [hconst hv] at this
  have hwu : ENNReal.ofReal (weightedStationaryWeight G w u) =
      ENNReal.ofReal (w u) * ENNReal.ofReal C := by
    rw [weightedStationaryWeight_def, hconst u, ENNReal.ofReal_mul (hw u).le]
  have hwv : ENNReal.ofReal (weightedStationaryWeight G w v) =
      ENNReal.ofReal (w v) * ENNReal.ofReal C := by
    rw [weightedStationaryWeight_def, hconst v, ENNReal.ofReal_mul (hw v).le]
  rw [hwu, hwv, mul_right_comm _ (ENNReal.ofReal C),
    mul_right_comm _ (ENNReal.ofReal C)] at hdb
  exact (ENNReal.mul_left_inj (ENNReal.ofReal_pos.mpr hCpos).ne' ENNReal.ofReal_ne_top).mp hdb

end CompleteLoopMeanField

/-! ### Nontrivial positive and negative witnesses on `Fin 3` and `Fin 4` -/

section Witnesses

/-- Helper rewriting `neighborWeightSum G w v` as a finite indicator sum on a finite graph. -/
theorem neighborWeightSum_eq_sum_ite {V : Type*} [Fintype V] (G : SimpleGraph V)
    [G.LocallyFinite] [DecidableRel G.Adj] (w : V → ℝ) (v : V) :
    neighborWeightSum G w v = ∑ u : V, if G.Adj v u then w u else 0 := by
  classical
  rw [neighborWeightSum_def, ← Finset.sum_filter]
  refine Finset.sum_congr (Finset.ext fun u ↦ ?_) fun _ _ ↦ rfl
  simp [G.mem_neighborFinset]

/-- Every vertex of `SimpleGraph.pathGraph 3` has positive degree. -/
theorem degree_pos_pathGraph_three (v : Fin 3) : 0 < (SimpleGraph.pathGraph 3).degree v := by
  rw [(SimpleGraph.pathGraph 3).degree_pos_iff_exists_adj v]
  fin_cases v
  · exact ⟨1, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩

/-- Every vertex of `SimpleGraph.pathGraph 4` has positive degree. -/
theorem degree_pos_pathGraph_four (v : Fin 4) : 0 < (SimpleGraph.pathGraph 4).degree v := by
  rw [(SimpleGraph.pathGraph 4).degree_pos_iff_exists_adj v]
  fin_cases v
  · exact ⟨1, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨2, by decide⟩

/-- **Non-constant `neighborWeightSum` witness on `Fin 3`.** On `SimpleGraph.pathGraph 3` with unit
weights, vertex `0` has neighbor weight sum `1` whereas vertex `1` has neighbor weight sum `2`. -/
theorem neighborWeightSum_pathGraph_three_ne :
    neighborWeightSum (SimpleGraph.pathGraph 3) (fun _ ↦ 1) 0 ≠
      neighborWeightSum (SimpleGraph.pathGraph 3) (fun _ ↦ 1) 1 := by
  rw [neighborWeightSum_eq_sum_ite, neighborWeightSum_eq_sum_ite,
    Fin.sum_univ_three, Fin.sum_univ_three]
  norm_num [show (SimpleGraph.pathGraph 3).Adj 0 1 by decide,
    show ¬ (SimpleGraph.pathGraph 3).Adj 0 0 by decide,
    show ¬ (SimpleGraph.pathGraph 3).Adj 0 2 by decide,
    show (SimpleGraph.pathGraph 3).Adj 1 0 by decide,
    show ¬ (SimpleGraph.pathGraph 3).Adj 1 1 by decide,
    show (SimpleGraph.pathGraph 3).Adj 1 2 by decide]

/-- **Non-constant `neighborWeightSum` witness on `Fin 4`.** On `SimpleGraph.pathGraph 4` with unit
weights, endpoint `0` has neighbor weight sum `1` whereas interior vertex `1` has neighbor weight
sum `2`. -/
theorem neighborWeightSum_pathGraph_four_ne :
    neighborWeightSum (SimpleGraph.pathGraph 4) (fun _ ↦ 1) 0 ≠
      neighborWeightSum (SimpleGraph.pathGraph 4) (fun _ ↦ 1) 1 := by
  rw [neighborWeightSum_eq_sum_ite, neighborWeightSum_eq_sum_ite,
    Fin.sum_univ_four, Fin.sum_univ_four]
  norm_num [show (SimpleGraph.pathGraph 4).Adj 0 1 by decide,
    show ¬ (SimpleGraph.pathGraph 4).Adj 0 0 by decide,
    show ¬ (SimpleGraph.pathGraph 4).Adj 0 2 by decide,
    show ¬ (SimpleGraph.pathGraph 4).Adj 0 3 by decide,
    show (SimpleGraph.pathGraph 4).Adj 1 0 by decide,
    show ¬ (SimpleGraph.pathGraph 4).Adj 1 1 by decide,
    show (SimpleGraph.pathGraph 4).Adj 1 2 by decide,
    show ¬ (SimpleGraph.pathGraph 4).Adj 1 3 by decide]

/-- **Mean-field row constancy vs path heterogeneity on `Fin 3`.** For non-uniform weights
`w i = i + 1` on `Fin 3`, `completeLoopKernel` has identical transition laws at all starting
vertices (and constant total weight `6`), whereas `neighborWeightSum` on `pathGraph 3` differs
between vertices `0` and `1`. -/
theorem completeLoopKernel_fin_three_const_row :
    let w : Fin 3 → ℝ := fun i ↦ (i : ℝ) + 1
    have hw : ∀ v : Fin 3, 0 < w v := fun v ↦ by positivity
    (∀ v₁ v₂ u : Fin 3,
      completeLoopKernel w hw v₁ {u} = completeLoopKernel w hw v₂ {u}) ∧
      neighborWeightSum (SimpleGraph.pathGraph 3) w 0 ≠
        neighborWeightSum (SimpleGraph.pathGraph 3) w 1 := by
  intro w hw
  refine ⟨fun v₁ v₂ u ↦ by simp, ?_⟩
  rw [neighborWeightSum_eq_sum_ite, neighborWeightSum_eq_sum_ite,
    Fin.sum_univ_three, Fin.sum_univ_three]
  dsimp only [w]
  norm_num [show (SimpleGraph.pathGraph 3).Adj 0 1 by decide,
    show ¬ (SimpleGraph.pathGraph 3).Adj 0 0 by decide,
    show ¬ (SimpleGraph.pathGraph 3).Adj 0 2 by decide,
    show (SimpleGraph.pathGraph 3).Adj 1 0 by decide,
    show ¬ (SimpleGraph.pathGraph 3).Adj 1 1 by decide,
    show (SimpleGraph.pathGraph 3).Adj 1 2 by decide]

/-- **Positive stationarity witness on `Fin 3`.** On `SimpleGraph.pathGraph 3` with non-uniform
weights `w i = i + 1`, `weightedStationaryMeasure` is invariant under `weightedNeighborKernel`. -/
theorem invariant_weightedNeighborKernel_pathGraph_three :
    let w : Fin 3 → ℝ := fun i ↦ (i : ℝ) + 1
    have hw : ∀ v : Fin 3, 0 < w v := fun v ↦ by positivity
    (weightedNeighborKernel (SimpleGraph.pathGraph 3) w hw degree_pos_pathGraph_three).Invariant
      (weightedStationaryMeasure (SimpleGraph.pathGraph 3) w) := by
  let w : Fin 3 → ℝ := fun i ↦ (i : ℝ) + 1
  have hw : ∀ v : Fin 3, 0 < w v := fun v ↦ by positivity
  exact invariant_weightedNeighborKernel (SimpleGraph.pathGraph 3) w hw
    degree_pos_pathGraph_three

/-- **Negative stationarity witness for unweighted `w` on `Fin 3`.** On `SimpleGraph.pathGraph 3`
with unit vertex weights `w = fun _ ↦ 1`, the uniform measure `Measure.sum (fun v ↦ 1 •
Measure.dirac v)` fails to be invariant under `weightedNeighborKernel` because vertex degrees
differ (`deg 0 = 1 ≠ 2 = deg 1`). -/
theorem not_invariant_unweighted_pathGraph_three :
    let w : Fin 3 → ℝ := fun _ ↦ 1
    have hw : ∀ v : Fin 3, 0 < w v := fun _ ↦ zero_lt_one
    ¬ (weightedNeighborKernel (SimpleGraph.pathGraph 3) w hw degree_pos_pathGraph_three).Invariant
        (Measure.sum fun v : Fin 3 ↦ ENNReal.ofReal (w v) • Measure.dirac v) := by
  intro w hw hinv
  have h1 := (Kernel.invariant_iff_singleton.mp hinv) 1
  rw [tsum_fintype, Fin.sum_univ_three] at h1
  simp only [Measure.sum_smul_dirac_singleton] at h1
  have h01 : (SimpleGraph.pathGraph 3).Adj 0 1 := by decide
  have h11 : ¬ (SimpleGraph.pathGraph 3).Adj 1 1 := by decide
  have h21 : (SimpleGraph.pathGraph 3).Adj 2 1 := by decide
  rw [weightedNeighborKernel_apply_singleton_of_adj w hw degree_pos_pathGraph_three h01,
    weightedNeighborKernel_apply_singleton_of_not_adj w hw degree_pos_pathGraph_three h11,
    weightedNeighborKernel_apply_singleton_of_adj w hw degree_pos_pathGraph_three h21] at h1
  have hs0 : neighborWeightSum (SimpleGraph.pathGraph 3) w 0 = 1 := by
    rw [neighborWeightSum_eq_sum_ite, Fin.sum_univ_three]
    dsimp only [w]
    norm_num [show ¬ (SimpleGraph.pathGraph 3).Adj 0 0 by decide, h01,
      show ¬ (SimpleGraph.pathGraph 3).Adj 0 2 by decide]
  have hs2 : neighborWeightSum (SimpleGraph.pathGraph 3) w 2 = 1 := by
    rw [neighborWeightSum_eq_sum_ite, Fin.sum_univ_three]
    dsimp only [w]
    norm_num [show ¬ (SimpleGraph.pathGraph 3).Adj 2 0 by decide, h21,
      show ¬ (SimpleGraph.pathGraph 3).Adj 2 2 by decide]
  rw [hs0, hs2] at h1
  dsimp only [w] at h1
  norm_num at h1

/-- **Negative stationarity witness for non-uniform unadjusted `w` on `Fin 3`.** On
`SimpleGraph.pathGraph 3` with `w i = i + 1`, the unadjusted measure `Measure.sum (fun v ↦
ENNReal.ofReal (w v) • Measure.dirac v)` fails invariance under `weightedNeighborKernel` (in
contrast to `invariant_completeLoopKernel`, where it is invariant). -/
theorem not_invariant_vertexWeight_pathGraph_three :
    let w : Fin 3 → ℝ := fun i ↦ (i : ℝ) + 1
    have hw : ∀ v : Fin 3, 0 < w v := fun v ↦ by positivity
    ¬ (weightedNeighborKernel (SimpleGraph.pathGraph 3) w hw degree_pos_pathGraph_three).Invariant
        (Measure.sum fun v : Fin 3 ↦ ENNReal.ofReal (w v) • Measure.dirac v) := by
  intro w hw hinv
  have h0 := (Kernel.invariant_iff_singleton.mp hinv) 0
  rw [tsum_fintype, Fin.sum_univ_three] at h0
  simp only [Measure.sum_smul_dirac_singleton] at h0
  have h00 : ¬ (SimpleGraph.pathGraph 3).Adj 0 0 := by decide
  have h10 : (SimpleGraph.pathGraph 3).Adj 1 0 := by decide
  have h20 : ¬ (SimpleGraph.pathGraph 3).Adj 2 0 := by decide
  rw [weightedNeighborKernel_apply_singleton_of_not_adj w hw degree_pos_pathGraph_three h00,
    weightedNeighborKernel_apply_singleton_of_adj w hw degree_pos_pathGraph_three h10,
    weightedNeighborKernel_apply_singleton_of_not_adj w hw degree_pos_pathGraph_three h20] at h0
  have hs1 : neighborWeightSum (SimpleGraph.pathGraph 3) w 1 = 4 := by
    rw [neighborWeightSum_eq_sum_ite, Fin.sum_univ_three]
    dsimp only [w]
    norm_num [h10, show ¬ (SimpleGraph.pathGraph 3).Adj 1 1 by decide,
      show (SimpleGraph.pathGraph 3).Adj 1 2 by decide]
  rw [hs1] at h0
  dsimp only [w] at h0
  norm_num at h0
  have heq : (2 : ℝ≥0∞) * ENNReal.ofReal (1 / 4) = ENNReal.ofReal (1 / 2) := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  rw [heq] at h0
  norm_num at h0

/-- **Negative stationarity witness for unweighted `w` on `Fin 4`.** On `SimpleGraph.pathGraph 4`
with unit vertex weights `w = fun _ ↦ 1`, the uniform measure fails invariance because endpoint `0`
has degree `1` while interior vertex `1` has degree `2`. -/
theorem not_invariant_unweighted_pathGraph_four :
    let w : Fin 4 → ℝ := fun _ ↦ 1
    have hw : ∀ v : Fin 4, 0 < w v := fun _ ↦ zero_lt_one
    ¬ (weightedNeighborKernel (SimpleGraph.pathGraph 4) w hw degree_pos_pathGraph_four).Invariant
        (Measure.sum fun v : Fin 4 ↦ ENNReal.ofReal (w v) • Measure.dirac v) := by
  intro w hw hinv
  have h0 := (Kernel.invariant_iff_singleton.mp hinv) 0
  rw [tsum_fintype, Fin.sum_univ_four] at h0
  simp only [Measure.sum_smul_dirac_singleton] at h0
  have h00 : ¬ (SimpleGraph.pathGraph 4).Adj 0 0 := by decide
  have h10 : (SimpleGraph.pathGraph 4).Adj 1 0 := by decide
  have h20 : ¬ (SimpleGraph.pathGraph 4).Adj 2 0 := by decide
  have h30 : ¬ (SimpleGraph.pathGraph 4).Adj 3 0 := by decide
  rw [weightedNeighborKernel_apply_singleton_of_not_adj w hw degree_pos_pathGraph_four h00,
    weightedNeighborKernel_apply_singleton_of_adj w hw degree_pos_pathGraph_four h10,
    weightedNeighborKernel_apply_singleton_of_not_adj w hw degree_pos_pathGraph_four h20,
    weightedNeighborKernel_apply_singleton_of_not_adj w hw degree_pos_pathGraph_four h30] at h0
  have hs1 : neighborWeightSum (SimpleGraph.pathGraph 4) w 1 = 2 := by
    rw [neighborWeightSum_eq_sum_ite, Fin.sum_univ_four]
    dsimp only [w]
    norm_num [h10, show ¬ (SimpleGraph.pathGraph 4).Adj 1 1 by decide,
      show (SimpleGraph.pathGraph 4).Adj 1 2 by decide,
      show ¬ (SimpleGraph.pathGraph 4).Adj 1 3 by decide]
  rw [hs1] at h0
  dsimp only [w] at h0
  norm_num at h0

end Witnesses

end PaperLib.ProbabilityTheory

end
