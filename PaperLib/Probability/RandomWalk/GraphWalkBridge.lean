module

public import PaperLib.Probability.MarkovChain.Conductance
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.MarkovChain.LazyKernel
public import PaperLib.Probability.MixingCutoff.ExpanderCutoff
public import PaperLib.Probability.RandomWalk.ElectricalNetwork.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import TauCeti.MeasureTheory.MeasurableSpace.Option
public import TauCeti.Probability.Process.MarkovChain

import PaperLib.Probability.RandomWalk.ElectricalNetwork.Dirichlet
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.Option
import TauCeti.Probability.Kernel.Composition.Power
import TauCeti.Probability.Kernel.Invariance
import TauCeti.Probability.Kernel.PMF

/-!
# Graph Random Walk Bridge and Geometric Reset Conductance Network

This module bridges three canonical representations of random walks on finite simple graphs:
1. The degree-weighted stationary distribution `SimpleGraph.stationaryDist` and normalized
   conductance measure `SimpleGraph.stationaryMeasure`, together with vertex boundary, lazy ergodic
   flow, lazy conductance, reversibility, and invariance.
2. Exact single-step and multi-step transition probability equalities linking
   `SimpleGraph.randomWalkKernel` and `SimpleGraph.randomWalkKernel.stdLazyKernel` with matrix
   powers of `SimpleGraph.randomWalkMatrix` and `SimpleGraph.randomWalkMatrix.lazyChain`, plus
   single-time marginal identities for `TauCeti.Probability.markovChainLaw`.
3. The geometric reset conductance network on `Option V`, adjoining a reset vertex `none` with
   restart probability `x ∈ (0, 1)` to a finite connected graph `G`, together with its exact
   transition kernel, stationary distribution, reversibility, and a concrete witness on `K₃`.

All results are proved under standard Lean axioms without additional axioms.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

/-! ### General finite-state kernel powers and Markov chain path-law marginals -/

namespace ProbabilityTheory.Kernel

section PathLawMarginals

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]

/-- Single-time marginal of `TauCeti.Probability.markovChainLaw` started from a Dirac point mass
`Measure.dirac x` at time `t`. -/
theorem markovChainLaw_eval_singleton (κ : Kernel α α) [IsMarkovKernel κ]
    (x y : α) (t : ℕ) :
    TauCeti.Probability.markovChainLaw (Measure.dirac x) κ {ω | ω t = y} = (κ ^ t) x {y} := by
  rw [Measure.markovChainLaw_setOf_apply_eq_comp,
    Measure.bind_apply (measurableSet_singleton y) (Kernel.aemeasurable _),
    lintegral_dirac' _ ((κ ^ t).measurable_coe (measurableSet_singleton y))]

/-- Real-valued single-time marginal of `TauCeti.Probability.markovChainLaw` started from a Dirac
point mass `Measure.dirac x` at time `t`. -/
theorem markovChainLaw_eval_real_singleton (κ : Kernel α α) [IsMarkovKernel κ]
    (x y : α) (t : ℕ) :
    (TauCeti.Probability.markovChainLaw (Measure.dirac x) κ).real {ω | ω t = y} =
      ((κ ^ t) x).real {y} := by
  rw [Measure.real, Measure.real, markovChainLaw_eval_singleton]

/-- Under an invariant starting measure `π`, the time-`t` singleton marginal of
`TauCeti.Probability.markovChainLaw π κ` equals `π {y}`. -/
theorem Invariant.markovChainLaw_eval_singleton {κ : Kernel α α} [IsMarkovKernel κ]
    {π : Measure α} (hπ : κ.Invariant π) (y : α) (t : ℕ) :
    TauCeti.Probability.markovChainLaw π κ {ω | ω t = y} = π {y} := by
  rw [Measure.markovChainLaw_setOf_apply_eq_comp, hπ.pow t]

/-- Real-valued stationary single-time marginal of `TauCeti.Probability.markovChainLaw π κ`. -/
theorem Invariant.markovChainLaw_eval_real_singleton {κ : Kernel α α} [IsMarkovKernel κ]
    {π : Measure α} (hπ : κ.Invariant π) (y : α) (t : ℕ) :
    (TauCeti.Probability.markovChainLaw π κ).real {ω | ω t = y} = π.real {y} := by
  rw [Measure.real, Measure.real, hπ.markovChainLaw_eval_singleton]

end PathLawMarginals

section ReversibilityScaling

variable {S : Type*} [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S]

private lemma isReversible_smul {κ : Kernel S S} {μ : Measure S}
    (hrev : κ.IsReversible μ) (c : ℝ≥0∞) :
    κ.IsReversible (c • μ) := by
  rw [Kernel.isReversible_iff_singleton] at hrev ⊢
  intro x y
  simp only [smul_apply, smul_eq_mul, mul_assoc]
  rw [hrev x y]

end ReversibilityScaling

section FiniteMatrixBridge

variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- If a finite-state Markov kernel `κ` agrees entrywise with a real transition matrix `P` on
singletons, then its `t`-th kernel power agrees entrywise with the matrix power `P ^ t`. -/
theorem pow_real_singleton_eq_matrix_pow {κ : Kernel S S} [IsMarkovKernel κ]
    {P : Matrix S S ℝ} (hstep : ∀ x y : S, (κ x).real {y} = P x y) (t : ℕ) (x y : S) :
    ((κ ^ t) x).real {y} = (P ^ t) x y := by
  induction t generalizing x y with
  | zero =>
    rw [pow_zero, pow_zero, Kernel.one_def, Kernel.id_apply, Measure.real,
      Measure.dirac_apply' _ (measurableSet_singleton y), Matrix.one_apply]
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [hxy]
  | succ t ih =>
    rw [pow_succ P t, Matrix.mul_apply]
    have hmul : (κ ^ (t + 1)) x {y} = ∑ z : S, (κ ^ t) x {z} * κ z {y} := by
      rw [Kernel.pow_add_apply_singleton, pow_one, tsum_fintype]
    rw [Measure.real, hmul, ENNReal.toReal_sum (fun z _ ↦
      ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [ENNReal.toReal_mul, ← Measure.real, ← Measure.real, ih x z, hstep z y]

end FiniteMatrixBridge

end ProbabilityTheory.Kernel

/-! ### Simple-graph stationary distribution, measure, boundary, and conductance -/

namespace SimpleGraph

section StationaryAndBoundary

variable {V : Type*}

/-- The **degree-weighted stationary distribution** of a finite simple graph `G`:
`π_G(v) = deg_G(v) / ∑ u, deg_G(u)`. -/
noncomputable def stationaryDist [Fintype V] (G : SimpleGraph V) (v : V) : ℝ := by
  classical
  exact (G.degree v : ℝ) / (∑ u : V, (G.degree u : ℝ))

private lemma degree_eq_of_fintype {G : SimpleGraph V} (v : V)
    (h₁ h₂ : Fintype (G.neighborSet v)) :
    @degree V G v h₁ = @degree V G v h₂ := by
  have h : h₁ = h₂ := Subsingleton.elim _ _
  subst h; rfl

/-- Definitional expansion of `SimpleGraph.stationaryDist`. -/
theorem stationaryDist_def [Fintype V] (G : SimpleGraph V) [G.LocallyFinite] :
    G.stationaryDist = fun v ↦ (G.degree v : ℝ) / (∑ u : V, (G.degree u : ℝ)) := by
  ext v
  simp only [stationaryDist]
  congr 1
  · exact congrArg Nat.cast (degree_eq_of_fintype v _ _)
  · refine Finset.sum_congr rfl fun u _ ↦ ?_
    exact congrArg Nat.cast (degree_eq_of_fintype u _ _)

/-- Pointwise evaluation of `SimpleGraph.stationaryDist`. -/
@[simp, grind =]
theorem stationaryDist_apply [Fintype V] (G : SimpleGraph V) [G.LocallyFinite] (v : V) :
    G.stationaryDist v = (G.degree v : ℝ) / (∑ u : V, (G.degree u : ℝ)) :=
  congrFun (G.stationaryDist_def) v

/-- Real-valued handshake lemma: the sum of vertex degrees equals `2 * |E(G)|`. -/
theorem sum_degree_eq_two_mul_card_edgeFinset [Fintype V] (G : SimpleGraph V)
    [G.LocallyFinite] [instE : Fintype G.edgeSet] :
    (∑ u : V, (G.degree u : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
  classical
  have hsum : (∑ u : V, G.degree u) = ∑ u : V, @degree V G u (Subtype.fintype _) :=
    Finset.sum_congr rfl fun u _ ↦ degree_eq_of_fintype u _ _
  have hedge : @edgeFinset V G G.fintypeEdgeSet = @edgeFinset V G instE := by
    congr 1; exact Subsingleton.elim _ _
  have hnat : ∑ u : V, G.degree u = 2 * G.edgeFinset.card :=
    hsum.trans (G.sum_degrees_eq_twice_card_edges.trans (congrArg (2 * ·.card) hedge))
  exact_mod_cast hnat

/-- Expressing `G.stationaryDist v` via the edge count `2 * |E(G)|`. -/
theorem stationaryDist_eq_div_two_mul_card_edgeFinset [Fintype V] (G : SimpleGraph V)
    [G.LocallyFinite] [Fintype G.edgeSet] (v : V) :
    G.stationaryDist v = (G.degree v : ℝ) / (2 * (G.edgeFinset.card : ℝ)) := by
  rw [stationaryDist_apply, sum_degree_eq_two_mul_card_edgeFinset]

/-- Vertex conductance of `G.unitConductance` coincides with the real vertex degree. -/
theorem vertexConductance_unitConductance_eq_degree [Fintype V] (G : SimpleGraph V)
    [G.LocallyFinite] (v : V) :
    vertexConductance G.unitConductance v = (G.degree v : ℝ) := by
  rw [vertexConductance_unitConductance, G.ncard_neighborSet]

/-- Total conductance of `G.unitConductance` coincides with the sum of real vertex degrees. -/
theorem totalConductance_unitConductance_eq_sum_degree [Fintype V] (G : SimpleGraph V)
    [G.LocallyFinite] :
    totalConductance G.unitConductance = ∑ u : V, (G.degree u : ℝ) := by
  rw [totalConductance_def]
  exact Finset.sum_congr rfl fun u _ ↦ vertexConductance_unitConductance_eq_degree G u

/-- Expressing `G.stationaryDist v` as the conductance ratio
`vertexConductance G.unitConductance v / totalConductance G.unitConductance`. -/
theorem stationaryDist_eq_vertexConductance_div_totalConductance [Fintype V]
    (G : SimpleGraph V) (v : V) :
    G.stationaryDist v =
      vertexConductance G.unitConductance v / totalConductance G.unitConductance := by
  classical
  rw [stationaryDist_apply, vertexConductance_unitConductance_eq_degree,
    totalConductance_unitConductance_eq_sum_degree]

/-- On a connected finite graph with at least two vertices, the total unit conductance is strictly
positive. -/
theorem totalConductance_unitConductance_pos [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    0 < totalConductance G.unitConductance := by
  classical
  rw [totalConductance_unitConductance_eq_sum_degree]
  obtain ⟨v₀⟩ := hG.nonempty
  exact Finset.sum_pos' (fun u _ ↦ Nat.cast_nonneg _)
    ⟨v₀, Finset.mem_univ v₀, Nat.cast_pos.mpr (degree_pos_of_connected hG hcard v₀)⟩

/-- On a connected finite graph with at least two vertices, `G.stationaryDist` agrees with
`G.randomWalkMatrix.stationaryDist`. -/
theorem stationaryDist_eq_randomWalkMatrix_stationaryDist [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) (v : V) :
    G.stationaryDist v = G.randomWalkMatrix.stationaryDist v := by
  classical
  rw [stationaryDist_apply, stationaryDist_randomWalkMatrix_of_connected hG hcard]

/-- On a connected finite graph with at least two vertices, `G.stationaryDist` is a probability
distribution. -/
theorem isProbDist_stationaryDist [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    IsProbDist G.stationaryDist := by
  classical
  have htot : 0 < ∑ u : V, (G.degree u : ℝ) := by
    rw [← totalConductance_unitConductance_eq_sum_degree]
    exact totalConductance_unitConductance_pos hG hcard
  refine ⟨fun v ↦ ?_, ?_⟩
  · rw [stationaryDist_apply]
    exact div_nonneg (Nat.cast_nonneg _) htot.le
  · simp_rw [stationaryDist_apply, ← Finset.sum_div]
    exact div_self htot.ne'

/-- On a connected finite graph with at least two vertices, `G.stationaryDist v` is strictly
positive at every vertex `v`. -/
theorem stationaryDist_pos [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) (v : V) :
    0 < G.stationaryDist v := by
  classical
  have htot : 0 < ∑ u : V, (G.degree u : ℝ) := by
    rw [← totalConductance_unitConductance_eq_sum_degree]
    exact totalConductance_unitConductance_pos hG hcard
  rw [stationaryDist_apply]
  exact div_pos (Nat.cast_pos.mpr (degree_pos_of_connected hG hcard v)) htot

/-- On a connected finite graph with at least two vertices, the minimum degree is strictly
positive. -/
theorem minDegree_pos_of_connected [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    0 < G.minDegree := by
  have : Nonempty V := hG.nonempty
  obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
  rw [hv]
  exact degree_pos_of_connected hG hcard v

/-- The **normalized stationary conductance measure** on a finite simple graph `G`:
`π_G := (totalConductance G.unitConductance)⁻¹ • conductanceMeasure G.unitConductance`. -/
noncomputable def stationaryMeasure [Fintype V] [MeasurableSpace V]
    (G : SimpleGraph V) : Measure V :=
  (ENNReal.ofReal (totalConductance G.unitConductance))⁻¹ •
    conductanceMeasure G.unitConductance

/-- Definitional expansion of `SimpleGraph.stationaryMeasure`. -/
theorem stationaryMeasure_def [Fintype V] [MeasurableSpace V]
    (G : SimpleGraph V) :
    G.stationaryMeasure =
      (ENNReal.ofReal (totalConductance G.unitConductance))⁻¹ •
        conductanceMeasure G.unitConductance := by
  rfl

/-- Singleton evaluation of `G.stationaryMeasure` in `ℝ≥0∞`. -/
@[simp, grind =]
theorem stationaryMeasure_singleton [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (G : SimpleGraph V) (v : V) :
    G.stationaryMeasure {v} =
      (ENNReal.ofReal (totalConductance G.unitConductance))⁻¹ *
        ENNReal.ofReal (vertexConductance G.unitConductance v) := by
  rw [stationaryMeasure_def, smul_apply, smul_eq_mul, conductanceMeasure_singleton]

/-- On a connected finite graph with at least two vertices, `G.stationaryMeasure` is a probability
measure. -/
theorem isProbabilityMeasure_stationaryMeasure [Fintype V] [MeasurableSpace V]
    {G : SimpleGraph V}
    (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    IsProbabilityMeasure G.stationaryMeasure :=
  isProbabilityMeasure_inv_totalConductance_smul_conductanceMeasure
    (totalConductance_unitConductance_pos hG hcard)

/-- For every finite simple graph `G`, the real-valued singleton mass
`(G.stationaryMeasure).real {v}` equals `G.stationaryDist v`. -/
@[simp, grind =]
theorem stationaryMeasure_real_singleton [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (v : V) :
    G.stationaryMeasure.real {v} = G.stationaryDist v := by
  rw [Measure.real, stationaryMeasure_singleton,
    stationaryDist_eq_vertexConductance_div_totalConductance]
  by_cases htot : totalConductance G.unitConductance = 0
  · have hv0 : vertexConductance G.unitConductance v = 0 :=
      le_antisymm
        ((vertexConductance_le_totalConductance G.unitConductance v).trans htot.le)
        (vertexConductance_nonneg _ _)
    simp [htot, hv0]
  · have hpos : 0 < totalConductance G.unitConductance :=
      lt_of_le_of_ne (totalConductance_nonneg _) (Ne.symm htot)
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hpos.le,
      ENNReal.toReal_ofReal (vertexConductance_nonneg _ _), inv_mul_eq_div]

/-- `G.randomWalkKernel` is reversible with respect to `G.stationaryMeasure`. -/
theorem isReversible_randomWalkKernel_stationaryMeasure [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) :
    G.randomWalkKernel.IsReversible G.stationaryMeasure := by
  classical
  rw [randomWalkKernel_def, stationaryMeasure_def]
  exact Kernel.isReversible_smul
    (isReversible_conductanceKernel G.isConductanceNetwork_unitConductance) _

/-- `G.stationaryMeasure` is invariant for `G.randomWalkKernel`. -/
theorem invariant_randomWalkKernel_stationaryMeasure [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) :
    G.randomWalkKernel.Invariant G.stationaryMeasure := by
  rw [randomWalkKernel_def, stationaryMeasure_def]
  exact invariant_conductanceKernel_normalized G.isConductanceNetwork_unitConductance

/-- The standard lazy random walk `G.randomWalkKernel.stdLazyKernel` is reversible with respect to
`G.stationaryMeasure`. -/
theorem isReversible_stdLazyKernel_randomWalkKernel_stationaryMeasure [Fintype V]
    [MeasurableSpace V] [MeasurableSingletonClass V] (G : SimpleGraph V) :
    G.randomWalkKernel.stdLazyKernel.IsReversible G.stationaryMeasure :=
  (isReversible_randomWalkKernel_stationaryMeasure G).stdLazyKernel

/-- `G.stationaryMeasure` is invariant for `G.randomWalkKernel.stdLazyKernel`. -/
theorem invariant_stdLazyKernel_randomWalkKernel_stationaryMeasure [Fintype V]
    [MeasurableSpace V] [MeasurableSingletonClass V] (G : SimpleGraph V) :
    G.randomWalkKernel.stdLazyKernel.Invariant G.stationaryMeasure :=
  (invariant_randomWalkKernel_stationaryMeasure G).stdLazyKernel

/-- `G.randomWalkMatrix` is reversible with respect to `G.stationaryDist` (in the finite-matrix
sense `ProbabilityTheory.IsReversibleMeasure`). -/
theorem isReversibleMeasure_randomWalkMatrix_stationaryDist [Fintype V] (G : SimpleGraph V) :
    IsReversibleMeasure G.randomWalkMatrix G.stationaryDist := by
  classical
  rw [isReversibleMeasure_iff]
  intro x y
  simp only [stationaryDist_apply, randomWalkMatrix_def, Matrix.of_apply]
  by_cases hx : G.degree x = 0
  · by_cases hy : G.degree y = 0
    · simp [hx, hy]
    · have hnot : ¬ G.Adj y x := fun h ↦ by
        have hpos : 0 < G.degree x := by
          rw [← card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨y, (mem_neighborFinset G x y).mpr h.symm⟩
        exact hpos.ne' hx
      simp [hx, hy, hnot]
  · by_cases hy : G.degree y = 0
    · have hnot : ¬ G.Adj x y := fun h ↦ by
        have hpos : 0 < G.degree y := by
          rw [← card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨x, (mem_neighborFinset G y x).mpr h.symm⟩
        exact hpos.ne' hy
      simp [hx, hy, hnot]
    · simp only [hx, hy, ↓reduceIte]
      by_cases hxy : G.Adj x y
      · have hyx : G.Adj y x := hxy.symm
        simp only [hxy, hyx, ↓reduceIte]
        have hx' : (G.degree x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hx
        have hy' : (G.degree y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hy
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_inv_cancel₀ hx', mul_inv_cancel₀ hy']
      · have hyx : ¬ G.Adj y x := fun h ↦ hxy h.symm
        simp [hxy, hyx]

/-- The lazy transition matrix `G.randomWalkMatrix.lazyChain` is reversible with respect to
`G.stationaryDist`. -/
theorem isReversibleMeasure_lazyChain_randomWalkMatrix_stationaryDist [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    IsReversibleMeasure G.randomWalkMatrix.lazyChain G.stationaryDist :=
  Matrix.isReversibleMeasure_lazyChain (isReversibleMeasure_randomWalkMatrix_stationaryDist G)

/-- The **inner vertex boundary** of a vertex subset `S ⊆ V` in `G`: vertices `x ∈ S` having at
least one neighbor in `Sᶜ`. -/
def innerVertexBoundary (G : SimpleGraph V) (S : Set V) : Set V :=
  {x ∈ S | ∃ y ∈ Sᶜ, G.Adj x y}

/-- Definitional expansion of `SimpleGraph.innerVertexBoundary`. -/
theorem innerVertexBoundary_def (G : SimpleGraph V) (S : Set V) :
    G.innerVertexBoundary S = {x ∈ S | ∃ y ∈ Sᶜ, G.Adj x y} := by
  rfl

/-- Membership characterization for `SimpleGraph.innerVertexBoundary`. -/
@[simp, grind =]
theorem mem_innerVertexBoundary (G : SimpleGraph V) (S : Set V) (x : V) :
    x ∈ G.innerVertexBoundary S ↔ x ∈ S ∧ ∃ y ∈ Sᶜ, G.Adj x y :=
  Iff.rfl

/-- The inner vertex boundary of `S` is contained in `S`. -/
theorem innerVertexBoundary_subset (G : SimpleGraph V) (S : Set V) :
    G.innerVertexBoundary S ⊆ S :=
  fun _ hx ↦ hx.1

/-- The inner vertex boundary of the empty set is empty. -/
@[simp]
theorem innerVertexBoundary_empty (G : SimpleGraph V) :
    G.innerVertexBoundary ∅ = ∅ := by
  ext x; simp

/-- The inner vertex boundary of the full vertex set is empty. -/
@[simp]
theorem innerVertexBoundary_univ (G : SimpleGraph V) :
    G.innerVertexBoundary Set.univ = ∅ := by
  ext x; simp

/-- The **lazy ergodic flow** `Q_G(A, B)` of the standard lazy random walk on `G` between vertex
subsets `A` and `B`. -/
noncomputable def lazyErgodicFlow [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (G : SimpleGraph V) (A B : Set V) : ℝ :=
  G.randomWalkKernel.stdLazyKernel.edgeFlow G.stationaryMeasure A B

/-- Definitional expansion of `SimpleGraph.lazyErgodicFlow`. -/
theorem lazyErgodicFlow_def [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (G : SimpleGraph V) :
    G.lazyErgodicFlow =
      fun A B ↦ G.randomWalkKernel.stdLazyKernel.edgeFlow G.stationaryMeasure A B := by
  rfl

/-- Evaluation of `SimpleGraph.lazyErgodicFlow` on sets `A, B`. -/
@[simp, grind =]
theorem lazyErgodicFlow_apply [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (G : SimpleGraph V) (A B : Set V) :
    G.lazyErgodicFlow A B = G.randomWalkKernel.stdLazyKernel.edgeFlow G.stationaryMeasure A B := by
  rfl

/-- The **lazy conductance** (bottleneck ratio) `Φ_*(G)` of the standard lazy random walk on `G`
under `G.stationaryMeasure`. -/
noncomputable def lazyConductance [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (G : SimpleGraph V) : ℝ :=
  G.randomWalkKernel.stdLazyKernel.bottleneckRatio G.stationaryMeasure

/-- Definitional expansion of `SimpleGraph.lazyConductance`. -/
theorem lazyConductance_def [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (G : SimpleGraph V) :
    G.lazyConductance = G.randomWalkKernel.stdLazyKernel.bottleneckRatio G.stationaryMeasure := by
  rfl

end StationaryAndBoundary

/-! ### Exact matrix–kernel transition bridge -/

section MatrixKernelBridge

variable {V : Type*} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]

/-- Single-step transition probability agreement between `G.randomWalkKernel` and
`G.randomWalkMatrix` for every finite simple graph `G` (including isolated vertices). -/
theorem randomWalkKernel_real_singleton (G : SimpleGraph V) (x y : V) :
    (G.randomWalkKernel x).real {y} = G.randomWalkMatrix x y := by
  classical
  rw [randomWalkKernel_def, randomWalkMatrix_def, Matrix.of_apply]
  by_cases hdeg : G.degree x = 0
  · have hvc : vertexConductance G.unitConductance x = 0 := by
      rw [vertexConductance_unitConductance_eq_degree, hdeg, Nat.cast_zero]
    rw [conductanceKernel_apply_of_eq_zero hvc, Measure.real,
      Measure.dirac_apply' _ (measurableSet_singleton y)]
    simp only [hdeg, ↓reduceIte]
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [hxy]
  · have hpos : 0 < vertexConductance G.unitConductance x := by
      rw [vertexConductance_unitConductance_eq_degree]
      exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hdeg)
    rw [conductanceKernel_real_singleton_of_pos hpos, vertexConductance_unitConductance_eq_degree]
    simp only [hdeg, ↓reduceIte]
    by_cases hadj : G.Adj x y
    · simp [hadj, one_div]
    · simp [hadj]

/-- Exact multi-step bridge: the `t`-step transition probability of `G.randomWalkKernel` equals the
`(x, y)` entry of `G.randomWalkMatrix ^ t` for every finite simple graph `G`. -/
theorem randomWalkKernel_pow_real_singleton [DecidableEq V] (G : SimpleGraph V)
    (t : ℕ) (x y : V) :
    ((G.randomWalkKernel ^ t) x).real {y} = (G.randomWalkMatrix ^ t) x y :=
  Kernel.pow_real_singleton_eq_matrix_pow (randomWalkKernel_real_singleton G) t x y

/-- Single-step transition probability agreement between `G.randomWalkKernel.stdLazyKernel` and
`G.randomWalkMatrix.lazyChain` for every finite simple graph `G`. -/
theorem stdLazyKernel_randomWalkKernel_real_singleton [DecidableEq V] (G : SimpleGraph V)
    (x y : V) :
    (G.randomWalkKernel.stdLazyKernel x).real {y} = G.randomWalkMatrix.lazyChain x y := by
  rw [Measure.real, Kernel.stdLazyKernel_apply_singleton, Matrix.lazyChain_apply]
  have h1 : (if x = y then (1 / 2 : ℝ≥0∞) else 0) ≠ ⊤ := by
    split_ifs <;> simp
  have h2 : (1 / 2 : ℝ≥0∞) * G.randomWalkKernel x {y} ≠ ⊤ :=
    ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)
  rw [ENNReal.toReal_add h1 h2, ENNReal.toReal_mul, ← Measure.real,
    randomWalkKernel_real_singleton]
  have hhalf : ((1 / 2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) := by norm_num
  by_cases hxy : x = y
  · simp only [hxy, ↓reduceIte, hhalf]; ring
  · simp only [hxy, ↓reduceIte, ENNReal.toReal_zero, hhalf]; ring

/-- Exact multi-step bridge for the standard lazy random walk: the `t`-step transition probability
of `G.randomWalkKernel.stdLazyKernel` equals the `(x, y)` entry of
`G.randomWalkMatrix.lazyChain ^ t`. -/
theorem stdLazyKernel_randomWalkKernel_pow_real_singleton [DecidableEq V] (G : SimpleGraph V)
    (t : ℕ) (x y : V) :
    ((G.randomWalkKernel.stdLazyKernel ^ t) x).real {y} =
      (G.randomWalkMatrix.lazyChain ^ t) x y :=
  Kernel.pow_real_singleton_eq_matrix_pow
    (stdLazyKernel_randomWalkKernel_real_singleton G) t x y

end MatrixKernelBridge

/-! ### Geometric reset conductance network on `Option V` -/

section GeometricReset

variable {V : Type*}

/-- Every measurable space with measurable singletons induces measurable singletons on
`Option V`. -/
theorem measurableSingletonClass_option [MeasurableSpace V] [MeasurableSingletonClass V] :
    MeasurableSingletonClass (Option V) where
  measurableSet_singleton
    | none => Option.measurableSet_none
    | some v => by
        rw [← Set.image_singleton]
        exact Option.measurableEmbedding_some.measurableSet_image.mpr (measurableSet_singleton v)

local instance instMeasurableSingletonClassOption [MeasurableSpace V]
    [MeasurableSingletonClass V] : MeasurableSingletonClass (Option V) :=
  measurableSingletonClass_option

/-- The **geometric reset conductance network** on `Option V` attached to a finite simple graph `G`
and restart parameter `x : ℝ`: edges inside `V` keep unit conductance, each vertex `some u` is
connected to the reset vertex `none` with conductance `max(0, x · deg_G(u) / (1 - x))`, and `none`
has zero self-conductance. -/
noncomputable def geometricResetConductance [Fintype V] (G : SimpleGraph V) (x : ℝ) :
    Option V → Option V → ℝ≥0 := by
  classical
  exact fun a b ↦ match a, b with
    | some u, some v => G.unitConductance u v
    | some u, none => Real.toNNReal (x * (G.degree u : ℝ) / (1 - x))
    | none, some u => Real.toNNReal (x * (G.degree u : ℝ) / (1 - x))
    | none, none => 0

/-- Definitional expansion of `SimpleGraph.geometricResetConductance`. -/
theorem geometricResetConductance_def [Fintype V] (G : SimpleGraph V) [G.LocallyFinite] (x : ℝ) :
    G.geometricResetConductance x = fun a b ↦ match a, b with
      | some u, some v => G.unitConductance u v
      | some u, none => Real.toNNReal (x * (G.degree u : ℝ) / (1 - x))
      | none, some u => Real.toNNReal (x * (G.degree u : ℝ) / (1 - x))
      | none, none => 0 := by
  funext a b
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some u =>
      simp only [geometricResetConductance]
      rw [degree_eq_of_fintype u _ _]
  | some u =>
    cases b with
    | none =>
      simp only [geometricResetConductance]
      rw [degree_eq_of_fintype u _ _]
    | some v => rfl

/-- Evaluation of `G.geometricResetConductance x` on two graph vertices `some u`, `some v`. -/
@[simp, grind =]
theorem geometricResetConductance_some_some [Fintype V] (G : SimpleGraph V) (x : ℝ) (u v : V) :
    G.geometricResetConductance x (some u) (some v) = G.unitConductance u v := by
  rfl

/-- Evaluation of `G.geometricResetConductance x` from `some u` to the reset vertex `none`. -/
@[simp, grind =]
theorem geometricResetConductance_some_none [Fintype V] (G : SimpleGraph V) [G.LocallyFinite]
    (x : ℝ) (u : V) :
    G.geometricResetConductance x (some u) none =
      Real.toNNReal (x * (G.degree u : ℝ) / (1 - x)) := by
  rw [geometricResetConductance_def]

/-- Evaluation of `G.geometricResetConductance x` from the reset vertex `none` to `some u`. -/
@[simp, grind =]
theorem geometricResetConductance_none_some [Fintype V] (G : SimpleGraph V) [G.LocallyFinite]
    (x : ℝ) (u : V) :
    G.geometricResetConductance x none (some u) =
      Real.toNNReal (x * (G.degree u : ℝ) / (1 - x)) := by
  rw [geometricResetConductance_def]

/-- The reset vertex `none` has zero self-conductance in `G.geometricResetConductance x`. -/
@[simp, grind =]
theorem geometricResetConductance_none_none [Fintype V] (G : SimpleGraph V) (x : ℝ) :
    G.geometricResetConductance x none none = 0 := by
  rfl

/-- For every finite simple graph `G` and every real `x`, `G.geometricResetConductance x` is a
symmetric conductance network. -/
theorem isConductanceNetwork_geometricResetConductance [Fintype V] (G : SimpleGraph V) (x : ℝ) :
    IsConductanceNetwork (G.geometricResetConductance x) := by
  classical
  rw [isConductanceNetwork_iff]
  intro a b
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some u => simp
  | some u =>
    cases b with
    | none => simp
    | some v => exact G.isConductanceNetwork_unitConductance.symm u v

/-- Vertex conductance at `some u` in the geometric reset network equals `deg_G(u) / (1 - x)` for
`0 ≤ x < 1`. -/
theorem vertexConductance_geometricResetConductance_some [Fintype V] (G : SimpleGraph V)
    [G.LocallyFinite] {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (u : V) :
    vertexConductance (G.geometricResetConductance x) (some u) = (G.degree u : ℝ) / (1 - x) := by
  have h1mx : 0 < 1 - x := sub_pos.mpr hx1
  have hnn : 0 ≤ x * (G.degree u : ℝ) / (1 - x) :=
    div_nonneg (mul_nonneg hx0 (Nat.cast_nonneg _)) h1mx.le
  rw [vertexConductance_def, Fintype.sum_option]
  simp only [geometricResetConductance_some_none, geometricResetConductance_some_some,
    Real.coe_toNNReal _ hnn]
  have hsum : ∑ v : V, (G.unitConductance u v : ℝ) = (G.degree u : ℝ) := by
    rw [← vertexConductance_def, vertexConductance_unitConductance_eq_degree]
  rw [hsum]
  field_simp [h1mx.ne']
  ring

/-- Vertex conductance at the reset vertex `none` equals `x · (∑ u, deg_G(u)) / (1 - x)` for
`0 ≤ x < 1`. -/
theorem vertexConductance_geometricResetConductance_none [Fintype V] (G : SimpleGraph V)
    [G.LocallyFinite] {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    vertexConductance (G.geometricResetConductance x) none =
      x * (∑ u : V, (G.degree u : ℝ)) / (1 - x) := by
  have h1mx : 0 < 1 - x := sub_pos.mpr hx1
  rw [vertexConductance_def, Fintype.sum_option]
  simp only [geometricResetConductance_none_none, NNReal.coe_zero, zero_add]
  have hterm : ∀ u : V, (G.geometricResetConductance x none (some u) : ℝ) =
      x * (G.degree u : ℝ) / (1 - x) := fun u ↦ by
    have hnn : 0 ≤ x * (G.degree u : ℝ) / (1 - x) :=
      div_nonneg (mul_nonneg hx0 (Nat.cast_nonneg _)) h1mx.le
    rw [geometricResetConductance_none_some, Real.coe_toNNReal _ hnn]
  simp_rw [hterm, ← Finset.sum_div, ← Finset.mul_sum]

/-- Total conductance of the geometric reset network equals
`((1 + x) / (1 - x)) * (∑ u, deg_G(u))` for `0 ≤ x < 1`. -/
theorem totalConductance_geometricResetConductance [Fintype V] (G : SimpleGraph V)
    [G.LocallyFinite] {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    totalConductance (G.geometricResetConductance x) =
      (1 + x) / (1 - x) * (∑ u : V, (G.degree u : ℝ)) := by
  have h1mx : 0 < 1 - x := sub_pos.mpr hx1
  rw [totalConductance_def, Fintype.sum_option,
    vertexConductance_geometricResetConductance_none G hx0 hx1]
  simp_rw [vertexConductance_geometricResetConductance_some G hx0 hx1, ← Finset.sum_div]
  field_simp [h1mx.ne']
  ring

/-- The **geometric reset Markov kernel** on `Option V` induced by `G.geometricResetConductance x`.
-/
noncomputable def geometricResetKernel [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (G : SimpleGraph V) (x : ℝ) : Kernel (Option V) (Option V) :=
  conductanceKernel (G.geometricResetConductance x)

/-- Definitional expansion of `SimpleGraph.geometricResetKernel`. -/
theorem geometricResetKernel_def [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (G : SimpleGraph V) (x : ℝ) :
    G.geometricResetKernel x =
      @conductanceKernel (Option V) _ _ measurableSingletonClass_option
        (G.geometricResetConductance x) := by
  rfl

/-- `G.geometricResetKernel x` is a Markov transition kernel on `Option V`. -/
instance instIsMarkovKernelGeometricResetKernel [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (x : ℝ) :
    IsMarkovKernel (G.geometricResetKernel x) := by
  rw [geometricResetKernel_def]; infer_instance

/-- The **normalized stationary conductance measure** of the geometric reset network on `Option V`.
-/
noncomputable def geometricResetStationaryMeasure [Fintype V] [MeasurableSpace V]
    (G : SimpleGraph V) (x : ℝ) : Measure (Option V) :=
  (ENNReal.ofReal (totalConductance (G.geometricResetConductance x)))⁻¹ •
    conductanceMeasure (G.geometricResetConductance x)

/-- Definitional expansion of `SimpleGraph.geometricResetStationaryMeasure`. -/
theorem geometricResetStationaryMeasure_def [Fintype V] [MeasurableSpace V]
    (G : SimpleGraph V) (x : ℝ) :
    G.geometricResetStationaryMeasure x =
      (ENNReal.ofReal (totalConductance (G.geometricResetConductance x)))⁻¹ •
        conductanceMeasure (G.geometricResetConductance x) := by
  rfl

/-- For `0 < x < 1` and a connected finite graph `G` with `2 ≤ |V|`, the geometric reset stationary
measure is a probability measure on `Option V`. -/
theorem isProbabilityMeasure_geometricResetStationaryMeasure [Fintype V] [MeasurableSpace V]
    {G : SimpleGraph V} {x : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    IsProbabilityMeasure (G.geometricResetStationaryMeasure x) := by
  classical
  rw [geometricResetStationaryMeasure_def]
  refine isProbabilityMeasure_inv_totalConductance_smul_conductanceMeasure ?_
  rw [totalConductance_geometricResetConductance G hx0.le hx1]
  have hD : 0 < ∑ u : V, (G.degree u : ℝ) := by
    rw [← totalConductance_unitConductance_eq_sum_degree]
    exact totalConductance_unitConductance_pos hG hcard
  exact mul_pos (div_pos (by linarith) (sub_pos.mpr hx1)) hD

/-- `G.geometricResetKernel x` is reversible with respect to `G.geometricResetStationaryMeasure x`.
-/
theorem isReversible_geometricResetKernel_stationaryMeasure [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (x : ℝ) :
    (G.geometricResetKernel x).IsReversible (G.geometricResetStationaryMeasure x) := by
  classical
  rw [geometricResetKernel_def, geometricResetStationaryMeasure_def]
  exact Kernel.isReversible_smul
    (isReversible_conductanceKernel (G.isConductanceNetwork_geometricResetConductance x)) _

/-- `G.geometricResetStationaryMeasure x` is invariant for `G.geometricResetKernel x`. -/
theorem invariant_geometricResetKernel_stationaryMeasure [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (x : ℝ) :
    (G.geometricResetKernel x).Invariant (G.geometricResetStationaryMeasure x) := by
  rw [geometricResetKernel_def, geometricResetStationaryMeasure_def]
  exact invariant_conductanceKernel_normalized
    (G.isConductanceNetwork_geometricResetConductance x)

/-- From any graph vertex `some u`, the geometric reset kernel jumps to `none` with probability `x`.
-/
theorem geometricResetKernel_some_none [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    {G : SimpleGraph V} {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) (u : V) :
    (G.geometricResetKernel x (some u)).real {none} = x := by
  classical
  have h1mx : 0 < 1 - x := sub_pos.mpr hx1
  have hdeg : 0 < (G.degree u : ℝ) := Nat.cast_pos.mpr (degree_pos_of_connected hG hcard u)
  have hvc : vertexConductance (G.geometricResetConductance x) (some u) =
      (G.degree u : ℝ) / (1 - x) :=
    vertexConductance_geometricResetConductance_some G hx0.le hx1 u
  have hpos : 0 < vertexConductance (G.geometricResetConductance x) (some u) := by
    rw [hvc]; exact div_pos hdeg h1mx
  have hnn : 0 ≤ x * (G.degree u : ℝ) / (1 - x) := div_nonneg (mul_nonneg hx0.le hdeg.le) h1mx.le
  rw [geometricResetKernel_def, conductanceKernel_real_singleton_of_pos hpos,
    geometricResetConductance_some_none, Real.coe_toNNReal _ hnn, hvc]
  field_simp [h1mx.ne', hdeg.ne']

/-- From any graph vertex `some u`, the geometric reset kernel transitions to `some v` with
probability `(1 - x) / deg_G(u)` if `G.Adj u v` and `0` otherwise. -/
theorem geometricResetKernel_some_some [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [G.LocallyFinite] {x : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) (u v : V) :
    (G.geometricResetKernel x (some u)).real {some v} =
      if G.Adj u v then (1 - x) / (G.degree u : ℝ) else 0 := by
  have h1mx : 0 < 1 - x := sub_pos.mpr hx1
  have hdeg : 0 < (G.degree u : ℝ) := Nat.cast_pos.mpr (degree_pos_of_connected hG hcard u)
  have hvc : vertexConductance (G.geometricResetConductance x) (some u) =
      (G.degree u : ℝ) / (1 - x) :=
    vertexConductance_geometricResetConductance_some G hx0.le hx1 u
  have hpos : 0 < vertexConductance (G.geometricResetConductance x) (some u) := by
    rw [hvc]; exact div_pos hdeg h1mx
  rw [geometricResetKernel_def, conductanceKernel_real_singleton_of_pos hpos,
    geometricResetConductance_some_some, hvc]
  by_cases hadj : G.Adj u v
  · simp only [hadj, ↓reduceIte, unitConductance_of_adj hadj, NNReal.coe_one, one_div_div]
  · simp only [hadj, ↓reduceIte, unitConductance_of_not_adj hadj, NNReal.coe_zero, zero_div]

/-- From the reset vertex `none`, the geometric reset kernel samples `some u` according to the
graph stationary distribution `G.stationaryDist u`. -/
theorem geometricResetKernel_none_some [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    {G : SimpleGraph V} {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) (u : V) :
    (G.geometricResetKernel x none).real {some u} = G.stationaryDist u := by
  classical
  have h1mx : 0 < 1 - x := sub_pos.mpr hx1
  have hD : 0 < ∑ v : V, (G.degree v : ℝ) := by
    rw [← totalConductance_unitConductance_eq_sum_degree]
    exact totalConductance_unitConductance_pos hG hcard
  have hvc : vertexConductance (G.geometricResetConductance x) none =
      x * (∑ v : V, (G.degree v : ℝ)) / (1 - x) :=
    vertexConductance_geometricResetConductance_none G hx0.le hx1
  have hpos : 0 < vertexConductance (G.geometricResetConductance x) none := by
    rw [hvc]; exact div_pos (mul_pos hx0 hD) h1mx
  have hnn : 0 ≤ x * (G.degree u : ℝ) / (1 - x) :=
    div_nonneg (mul_nonneg hx0.le (Nat.cast_nonneg _)) h1mx.le
  rw [geometricResetKernel_def, conductanceKernel_real_singleton_of_pos hpos,
    geometricResetConductance_none_some, Real.coe_toNNReal _ hnn, hvc, stationaryDist_apply]
  field_simp [hx0.ne', h1mx.ne', hD.ne']

/-- The geometric reset kernel has zero self-transition probability at every state `w : Option V`.
-/
theorem geometricResetKernel_self_eq_zero [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] {G : SimpleGraph V} {x : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) (hG : G.Connected) (hcard : 2 ≤ Fintype.card V)
    (w : Option V) :
    (G.geometricResetKernel x w).real {w} = 0 := by
  classical
  cases w with
  | none =>
    have h1mx : 0 < 1 - x := sub_pos.mpr hx1
    have hD : 0 < ∑ v : V, (G.degree v : ℝ) := by
      rw [← totalConductance_unitConductance_eq_sum_degree]
      exact totalConductance_unitConductance_pos hG hcard
    have hpos : 0 < vertexConductance (G.geometricResetConductance x) none := by
      rw [vertexConductance_geometricResetConductance_none G hx0.le hx1]
      exact div_pos (mul_pos hx0 hD) h1mx
    rw [geometricResetKernel_def, conductanceKernel_real_singleton_of_pos hpos,
      geometricResetConductance_none_none, NNReal.coe_zero, zero_div]
  | some u =>
    rw [geometricResetKernel_some_some hx0 hx1 hG hcard u u]
    simp

/-- The stationary mass of the reset vertex `none` equals `x / (1 + x)`. -/
theorem geometricResetStationaryMeasure_none [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] {G : SimpleGraph V} {x : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    (G.geometricResetStationaryMeasure x).real {none} = x / (1 + x) := by
  classical
  have h1mx : 0 < 1 - x := sub_pos.mpr hx1
  have h1px : 0 < 1 + x := by linarith
  have hD : 0 < ∑ v : V, (G.degree v : ℝ) := by
    rw [← totalConductance_unitConductance_eq_sum_degree]
    exact totalConductance_unitConductance_pos hG hcard
  have hvc : vertexConductance (G.geometricResetConductance x) none =
      x * (∑ v : V, (G.degree v : ℝ)) / (1 - x) :=
    vertexConductance_geometricResetConductance_none G hx0.le hx1
  have htot : totalConductance (G.geometricResetConductance x) =
      (1 + x) / (1 - x) * (∑ v : V, (G.degree v : ℝ)) :=
    totalConductance_geometricResetConductance G hx0.le hx1
  have hvc_nn : 0 ≤ vertexConductance (G.geometricResetConductance x) none :=
    vertexConductance_nonneg _ _
  have htot_nn : 0 ≤ totalConductance (G.geometricResetConductance x) :=
    totalConductance_nonneg _
  rw [Measure.real, geometricResetStationaryMeasure_def, smul_apply, smul_eq_mul,
    conductanceMeasure_singleton, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal htot_nn, ENNReal.toReal_ofReal hvc_nn, hvc, htot]
  field_simp [h1mx.ne', h1px.ne', hD.ne']

/-- The stationary mass of a graph vertex `some u` equals `(1 / (1 + x)) * G.stationaryDist u`. -/
theorem geometricResetStationaryMeasure_some [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] {G : SimpleGraph V} {x : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) (u : V) :
    (G.geometricResetStationaryMeasure x).real {some u} =
      (1 / (1 + x)) * G.stationaryDist u := by
  classical
  have h1mx : 0 < 1 - x := sub_pos.mpr hx1
  have h1px : 0 < 1 + x := by linarith
  have hD : 0 < ∑ v : V, (G.degree v : ℝ) := by
    rw [← totalConductance_unitConductance_eq_sum_degree]
    exact totalConductance_unitConductance_pos hG hcard
  have hvc : vertexConductance (G.geometricResetConductance x) (some u) =
      (G.degree u : ℝ) / (1 - x) :=
    vertexConductance_geometricResetConductance_some G hx0.le hx1 u
  have htot : totalConductance (G.geometricResetConductance x) =
      (1 + x) / (1 - x) * (∑ v : V, (G.degree v : ℝ)) :=
    totalConductance_geometricResetConductance G hx0.le hx1
  have hvc_nn : 0 ≤ vertexConductance (G.geometricResetConductance x) (some u) :=
    vertexConductance_nonneg _ _
  have htot_nn : 0 ≤ totalConductance (G.geometricResetConductance x) :=
    totalConductance_nonneg _
  rw [Measure.real, geometricResetStationaryMeasure_def, smul_apply, smul_eq_mul,
    conductanceMeasure_singleton, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal htot_nn, ENNReal.toReal_ofReal hvc_nn, hvc, htot, stationaryDist_apply]
  field_simp [h1mx.ne', h1px.ne', hD.ne']

end GeometricReset

/-! ### Concrete non-trivial witness on the complete graph `K₃` -/

section CompleteThreeWitness

/-- Concrete witness on the complete graph `K₃ = (⊤ : SimpleGraph (Fin 3))` with restart rate
`1 / 2`: uniform stationary distribution `1 / 3`, exact single-step lazy transition probability
`1 / 2` on the diagonal, and geometric reset stationary masses `1 / 3` at `none` and `2 / 9` at
each graph vertex. -/
theorem completeGraph_finThree_bridge_witness :
    let G : SimpleGraph (Fin 3) := ⊤
    (∀ v : Fin 3, G.stationaryDist v = 1 / 3) ∧
    ((G.randomWalkKernel.stdLazyKernel ^ 1) (0 : Fin 3)).real {(0 : Fin 3)} = 1 / 2 ∧
    (G.geometricResetStationaryMeasure (1 / 2)).real {none} = 1 / 3 ∧
    (∀ u : Fin 3, (G.geometricResetStationaryMeasure (1 / 2)).real {some u} = 2 / 9) := by
  intro G
  have hG : G.Connected := SimpleGraph.connected_top
  have hcard : 2 ≤ Fintype.card (Fin 3) := by decide
  have hdeg : ∀ v : Fin 3, G.degree v = 2 := fun v ↦ by
    simp [G]
  have hstat : ∀ v : Fin 3, G.stationaryDist v = 1 / 3 := fun v ↦ by
    rw [stationaryDist_apply]
    simp [hdeg]
    norm_num
  refine ⟨hstat, ?_, ?_, ?_⟩
  · rw [stdLazyKernel_randomWalkKernel_pow_real_singleton, pow_one, Matrix.lazyChain_apply]
    have h0 : G.randomWalkMatrix 0 0 = 0 := by
      rw [randomWalkMatrix_apply_of_degree_pos G (by rw [hdeg]; norm_num)]
      simp [G]
    rw [h0]
    norm_num
  · rw [geometricResetStationaryMeasure_none (by norm_num) (by norm_num) hG hcard]
    norm_num
  · intro u
    rw [geometricResetStationaryMeasure_some (by norm_num) (by norm_num) hG hcard u, hstat u]
    norm_num

end CompleteThreeWitness

end SimpleGraph

end
