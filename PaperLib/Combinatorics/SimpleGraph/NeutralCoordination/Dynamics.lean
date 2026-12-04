/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.NeutralCoordination.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Neutral Coordination Markov Dynamics, Consensus Basins, and Cycle Rigidity

This module develops the synchronous best-response Markov chain, asymptotic consensus basin
bounds, and Goles--Olivos cycle rigidity for neutral-option coordination games on simple graphs:

1. **Synchronous stochastic best-response dynamics**: `PaperLib.SimpleGraph.vertexStepProb`,
   `PaperLib.SimpleGraph.coordStepProb`, and `PaperLib.SimpleGraph.coordStepProbIter`, modeling
   simultaneous conditionally independent $\varepsilon$-inertia best-response updates over a finite
   strategy set `C`, together with nonnegativity, row stochasticity, and absorbing
   characterizations of pure-strategy Nash equilibria and consensus profiles.
2. **Consensus probability and basin of stability**: `PaperLib.SimpleGraph.probConsensusAt`,
   `PaperLib.SimpleGraph.limConsensusProb`, and `PaperLib.SimpleGraph.consensusBasinProb`,
   establishing monotone convergence of $t$-step consensus probabilities, consensus-only Nash
   equilibrium and indecomposability criteria when `consensusBasinProb G C = 1`, isolated-vertex
   and connected-component symmetry upper bounds, and the exact component-consensus formula.
3. **Goles--Olivos cycle rigidity and infinite 3-regular tree counterexample**:
   `PaperLib.SimpleGraph.IsStrictBestResponseTrajectory`,
   `PaperLib.SimpleGraph.IsStrictBestResponseCycle`, and `PaperLib.SimpleGraph.golesOlivosEnergy`,
   proving two-step Lyapunov energy monotonicity, period-2 rigidity for strict periodic
   trajectories, and impossibility of strict best-response cycles of length $n > 2$ on finite
   graphs, contrasted with an explicit strict 3-cycle `PaperLib.SimpleGraph.infShiftCycle` on the
   infinite 3-regular binary shift tree `PaperLib.SimpleGraph.infShiftGraph` over `ℤ × ℕ`.

## Main definitions

- `PaperLib.SimpleGraph.vertexStepProb`, `PaperLib.SimpleGraph.coordStepProb`,
  `PaperLib.SimpleGraph.coordStepProbIter`: single-vertex, one-step, and `t`-step synchronous
  $\varepsilon$-inertia best-response transition probabilities.
- `PaperLib.SimpleGraph.probConsensusAt`, `PaperLib.SimpleGraph.limConsensusProb`,
  `PaperLib.SimpleGraph.consensusBasinProb`: `t`-step, asymptotic, and uniform-average consensus
  probabilities.
- `PaperLib.SimpleGraph.IsStrictBestResponseTrajectory`,
  `PaperLib.SimpleGraph.IsStrictBestResponseCycle`, `PaperLib.SimpleGraph.golesOlivosEnergy`:
  strict best-response trajectories/cycles and Goles--Olivos two-step Lyapunov energy.
- `PaperLib.SimpleGraph.infShiftGraph`, `PaperLib.SimpleGraph.infShiftCycle`: infinite 3-regular
  binary shift tree on `ℤ × ℕ` and its strict best-response 3-cycle.

## Main results

- `PaperLib.SimpleGraph.vertexStepProb_nonneg`, `PaperLib.SimpleGraph.sum_vertexStepProb_eq_one`,
  `PaperLib.SimpleGraph.coordStepProb_nonneg`, `PaperLib.SimpleGraph.sum_coordStepProb_eq_one`,
  `PaperLib.SimpleGraph.coordStepProb_eq_ite_of_isCoordNashEquilibrium`,
  `PaperLib.SimpleGraph.coordStepProbIter_nonneg`,
  `PaperLib.SimpleGraph.sum_coordStepProbIter_eq_one`,
  `PaperLib.SimpleGraph.coordStepProbIter_eq_ite_of_isCoordNashEquilibrium`
- `PaperLib.SimpleGraph.monotone_probConsensusAt`,
  `PaperLib.SimpleGraph.tendsto_probConsensusAt`,
  `PaperLib.SimpleGraph.tendsto_avg_probConsensusAt`,
  `PaperLib.SimpleGraph.consensusBasinProb_eq_one_of_subsingleton`,
  `PaperLib.SimpleGraph.consensusBasinProb_eq_one_of_card_eq_one`,
  `PaperLib.SimpleGraph.isConsensusProfile_of_isCoordNashEquilibrium_of_consensusBasinProb_eq_one`,
  `PaperLib.SimpleGraph.eq_top_of_isEquilibriumPartition_of_card_parts_le`,
  `PaperLib.SimpleGraph.isIndecomposable_of_consensusBasinProb_eq_one`,
  `PaperLib.SimpleGraph.isIndecomposable_of_consensusBasinProb_eq_one_of_minDegree_pos`,
  `PaperLib.SimpleGraph.consensusBasinProb_le_of_isolated_set`,
  `PaperLib.SimpleGraph.consensusBasinProb_le_inv_card_pow_pred`,
  `PaperLib.SimpleGraph.consensusBasinProb_le_half_of_not_connected`,
  `PaperLib.SimpleGraph.consensusBasinProb_eq_inv_card_pow_pred_of_componentConsensus`
- `PaperLib.SimpleGraph.golesOlivosEnergy_eq_sum_swap`,
  `PaperLib.SimpleGraph.monotone_golesOlivosEnergy`,
  `PaperLib.SimpleGraph.step_two_eq_of_isStrictBestResponseTrajectory_of_periodic`,
  `PaperLib.SimpleGraph.not_isStrictBestResponseCycle_of_fintype`
- `PaperLib.SimpleGraph.neighborFinset_infShiftGraph`,
  `PaperLib.SimpleGraph.degree_infShiftGraph`, `PaperLib.SimpleGraph.connected_infShiftGraph`,
  `PaperLib.SimpleGraph.isAcyclic_infShiftGraph`, `PaperLib.SimpleGraph.isTree_infShiftGraph`,
  `PaperLib.SimpleGraph.isStrictBestResponseCycle_infShiftGraph`

## References

- E. Goles and J. Olivos, *Periodic behaviour of generalized threshold functions*, Discrete
  Mathematics 30 (1980), no. 2, 187–189, doi:10.1016/0012-365x(80)90121-1.
- H. P. Young, *The Evolution of Conventions*, Econometrica 61 (1993), no. 1, 57–84,
  doi:10.2307/2951778.
- S. Janson, T. Łuczak, and A. Ruciński, *Random Graphs*, Wiley, New York, 2000,
  doi:10.1002/9781118032718.
- R. Diestel, *Graph Theory*, 5th ed., Springer, Berlin, 2017, doi:10.1007/978-3-662-53622-3.

## Tags

coordination game, Markov dynamics, consensus basin, Goles--Olivos theorem, simple graph
-/

public section

open SimpleGraph Finset

namespace PaperLib.SimpleGraph

/-! ### 1. Synchronous Stochastic Best-Response Dynamics -/

section StochasticDynamics

variable {V C : Type*}

/-- Single-vertex $\varepsilon$-inertia best-response transition probability `K_v(c | u)`: if
`u v` is already a best response at `v`, vertex `v` retains `u v` with probability `1`; otherwise
it selects uniformly at random from `bestResponseFinset G u v`. -/
noncomputable def vertexStepProb (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    [Fintype C] [DecidableEq C] (u : V → C) (v : V) (c : C) : ℝ :=
  if u v ∈ bestResponseFinset G u v then
    if c = u v then 1 else 0
  else
    if c ∈ bestResponseFinset G u v then 1 / (#(bestResponseFinset G u v) : ℝ) else 0

/-- Definitional expansion of `PaperLib.SimpleGraph.vertexStepProb`. -/
lemma vertexStepProb_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    [Fintype C] [DecidableEq C] (u : V → C) (v : V) (c : C) :
    vertexStepProb G u v c =
      if u v ∈ bestResponseFinset G u v then
        if c = u v then 1 else 0
      else
        if c ∈ bestResponseFinset G u v then 1 / (#(bestResponseFinset G u v) : ℝ) else 0 := by
  unfold vertexStepProb; rfl

/-- Every single-vertex transition probability is nonnegative. -/
theorem vertexStepProb_nonneg (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    [Fintype C] [DecidableEq C] (u : V → C) (v : V) (c : C) :
    0 ≤ vertexStepProb G u v c := by
  dsimp only [vertexStepProb]
  split_ifs <;> positivity

/-- Single-vertex transition probabilities sum to `1` over a finite nonempty strategy set. -/
theorem sum_vertexStepProb_eq_one (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    [Fintype C] [DecidableEq C] [Nonempty C] (u : V → C) (v : V) :
    ∑ c : C, vertexStepProb G u v c = 1 := by
  dsimp only [vertexStepProb]
  split_ifs with hmem
  · simp
  · have hsum :
        (∑ c : C,
          if c ∈ bestResponseFinset G u v then 1 / (#(bestResponseFinset G u v) : ℝ) else 0) =
        ∑ _c ∈ bestResponseFinset G u v, (1 / (#(bestResponseFinset G u v) : ℝ)) := by
      rw [← Finset.sum_filter]
      congr 1
      ext c
      simp
    rw [hsum, Finset.sum_const, nsmul_eq_mul]
    have hne : (#(bestResponseFinset G u v) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr (bestResponseFinset_nonempty G u v))
    exact mul_one_div_cancel hne

/-- When `u v` is already a best response at `v`, the vertex kernel puts point mass on `u v`. -/
@[simp, grind =]
theorem vertexStepProb_eq_ite_of_mem_bestResponseFinset {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] [Fintype C] [DecidableEq C] {u : V → C} {v : V}
    (hc : u v ∈ bestResponseFinset G u v) (c : C) :
    vertexStepProb G u v c = if c = u v then 1 else 0 := by
  simp [vertexStepProb, hc]

/-- Synchronous one-step transition probability `P(u, u')` under independent vertex updates. -/
noncomputable def coordStepProb (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    [Fintype C] [DecidableEq C] (u u' : V → C) : ℝ :=
  ∏ v : V, vertexStepProb G u v (u' v)

/-- Definitional expansion of `PaperLib.SimpleGraph.coordStepProb`. -/
lemma coordStepProb_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    [Fintype C] [DecidableEq C] (u u' : V → C) :
    coordStepProb G u u' = ∏ v : V, vertexStepProb G u v (u' v) := by
  unfold coordStepProb; rfl

/-- Every synchronous one-step transition probability is nonnegative. -/
theorem coordStepProb_nonneg (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    [Fintype C] [DecidableEq C] (u u' : V → C) :
    0 ≤ coordStepProb G u u' :=
  Finset.prod_nonneg fun v _ ↦ vertexStepProb_nonneg G u v (u' v)

/-- The synchronous transition kernel is row-stochastic over `V → C`. -/
theorem sum_coordStepProb_eq_one (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] [Fintype C] [DecidableEq C] [Nonempty C] (u : V → C) :
    ∑ u' : V → C, coordStepProb G u u' = 1 := by
  simp only [coordStepProb_def]
  rw [← Fintype.prod_sum]
  simp [sum_vertexStepProb_eq_one]

/-- Every coordination Nash equilibrium is an absorbing state of the one-step transition kernel. -/
theorem coordStepProb_eq_ite_of_isCoordNashEquilibrium {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] [Fintype C] [DecidableEq C] {u : V → C}
    (hu : IsCoordNashEquilibrium G u) (u' : V → C) :
    coordStepProb G u u' = if u' = u then 1 else 0 := by
  have hbr : ∀ v : V, u v ∈ bestResponseFinset G u v :=
    fun v ↦ (mem_bestResponseFinset_iff G u v (u v)).mpr (hu v)
  split_ifs with heq
  · subst heq
    simp [coordStepProb_def, hbr]
  · obtain ⟨v, hv⟩ := Function.ne_iff.mp heq
    rw [coordStepProb_def]
    refine Finset.prod_eq_zero (Finset.mem_univ v) ?_
    simp [hbr v, hv]

/-- Every consensus profile is an absorbing state of the one-step transition kernel. -/
theorem coordStepProb_eq_ite_of_isConsensusProfile {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] [Fintype C] [DecidableEq C] {u : V → C}
    (hu : IsConsensusProfile u) (u' : V → C) :
    coordStepProb G u u' = if u' = u then 1 else 0 :=
  coordStepProb_eq_ite_of_isCoordNashEquilibrium hu.isCoordNashEquilibrium u'

/-- The `t`-step transition probability `P^t(u, u')` of the synchronous best-response Markov
chain. -/
noncomputable def coordStepProbIter (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] [Fintype C] [DecidableEq C] : ℕ → (V → C) → (V → C) → ℝ
  | 0, u, u' => if u' = u then 1 else 0
  | t + 1, u, u' => ∑ w : V → C, coordStepProbIter G t u w * coordStepProb G w u'

/-- Zero-step transition probabilities are Kronecker deltas. -/
@[simp, grind =]
lemma coordStepProbIter_zero (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] [Fintype C] [DecidableEq C] (u u' : V → C) :
    coordStepProbIter G 0 u u' = if u' = u then 1 else 0 := by
  unfold coordStepProbIter; rfl

/-- Chapman--Kolmogorov one-step recurrence for `PaperLib.SimpleGraph.coordStepProbIter`. -/
@[simp, grind =]
lemma coordStepProbIter_succ (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] [Fintype C] [DecidableEq C] (t : ℕ) (u u' : V → C) :
    coordStepProbIter G (t + 1) u u' =
      ∑ w : V → C, coordStepProbIter G t u w * coordStepProb G w u' := by rfl

/-- Every `t`-step transition probability is nonnegative. -/
theorem coordStepProbIter_nonneg (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] [Fintype C] [DecidableEq C] (t : ℕ) (u u' : V → C) :
    0 ≤ coordStepProbIter G t u u' := by
  induction t generalizing u u' with
  | zero =>
    rw [coordStepProbIter_zero]
    split_ifs <;> positivity
  | succ t ih =>
    rw [coordStepProbIter_succ]
    exact Finset.sum_nonneg fun w _ ↦ mul_nonneg (ih u w) (coordStepProb_nonneg G w u')

/-- For every `t : ℕ`, the `t`-step transition kernel is row-stochastic over `V → C`. -/
theorem sum_coordStepProbIter_eq_one (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] [Fintype C] [DecidableEq C] [Nonempty C] (t : ℕ) (u : V → C) :
    ∑ u' : V → C, coordStepProbIter G t u u' = 1 := by
  induction t generalizing u with
  | zero => simp
  | succ t ih =>
    simp only [coordStepProbIter_succ]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, sum_coordStepProb_eq_one G, mul_one]
    exact ih u

/-- Every coordination Nash equilibrium remains fixed at all steps `t : ℕ`. -/
theorem coordStepProbIter_eq_ite_of_isCoordNashEquilibrium {G : SimpleGraph V} [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] [Fintype C] [DecidableEq C] {u : V → C}
    (hu : IsCoordNashEquilibrium G u) (t : ℕ) (u' : V → C) :
    coordStepProbIter G t u u' = if u' = u then 1 else 0 := by
  induction t generalizing u' with
  | zero => rfl
  | succ t ih =>
    rw [coordStepProbIter_succ]
    have hsum :
        (∑ w : V → C, coordStepProbIter G t u w * coordStepProb G w u') =
          coordStepProb G u u' := by
      refine (Finset.sum_eq_single u ?_ ?_).trans ?_
      · intro w _ hwu
        rw [ih w, ite_eq_right_iff.mpr (fun h ↦ absurd h hwu), zero_mul]
      · intro hu_not
        exact absurd (Finset.mem_univ u) hu_not
      · simp [ih u]
    rw [hsum, coordStepProb_eq_ite_of_isCoordNashEquilibrium hu u']

/-- Every consensus profile remains fixed at all steps `t : ℕ`. -/
theorem coordStepProbIter_eq_ite_of_isConsensusProfile {G : SimpleGraph V} [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] [Fintype C] [DecidableEq C] {u : V → C}
    (hu : IsConsensusProfile u) (t : ℕ) (u' : V → C) :
    coordStepProbIter G t u u' = if u' = u then 1 else 0 :=
  coordStepProbIter_eq_ite_of_isCoordNashEquilibrium hu.isCoordNashEquilibrium t u'

end StochasticDynamics

/-! ### 2. Consensus Probability and Basin of Stability -/

section ConsensusBasin

variable {V C : Type*}

instance instDecidablePredIsConsensusProfile [Fintype V] [DecidableEq C] :
    DecidablePred (IsConsensusProfile (V := V) (C := C)) :=
  fun u ↦ decidable_of_iff' _ (isConsensusProfile_iff u)

/-- Local decidable equality on connected components of a finite simple graph. -/
local instance instDecidableEqConnectedComponent [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : DecidableEq G.ConnectedComponent :=
  @Quotient.decidableEq _ G.reachableSetoid (inferInstance : DecidableRel G.Reachable)

private lemma tendsto_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (a i))) :
    Filter.Tendsto (fun t ↦ ∑ i ∈ s, f i t) Filter.atTop (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- The `t`-step consensus probability `ψ_t(u)` starting from initial profile `u`. -/
noncomputable def probConsensusAt (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] [Fintype C] [DecidableEq C] (t : ℕ) (u : V → C) : ℝ :=
  ∑ u' : V → C, if IsConsensusProfile u' then coordStepProbIter G t u u' else 0

/-- Definitional expansion of `PaperLib.SimpleGraph.probConsensusAt`. -/
lemma probConsensusAt_def (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] [Fintype C] [DecidableEq C] (t : ℕ) (u : V → C) :
    probConsensusAt G t u =
      ∑ u' : V → C, if IsConsensusProfile u' then coordStepProbIter G t u u' else 0 := by
  unfold probConsensusAt; rfl

/-- The `t`-step consensus probability is nonnegative. -/
theorem probConsensusAt_nonneg (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] [Fintype C] [DecidableEq C] (t : ℕ) (u : V → C) :
    0 ≤ probConsensusAt G t u := by
  rw [probConsensusAt_def]
  refine Finset.sum_nonneg fun u' _ ↦ ?_
  split_ifs
  · exact coordStepProbIter_nonneg G t u u'
  · exact le_rfl

/-- The `t`-step consensus probability is at most `1`. -/
theorem probConsensusAt_le_one (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] [Fintype C] [DecidableEq C] [Nonempty C] (t : ℕ) (u : V → C) :
    probConsensusAt G t u ≤ 1 := by
  rw [probConsensusAt_def]
  calc ∑ u' : V → C, (if IsConsensusProfile u' then coordStepProbIter G t u u' else 0)
      ≤ ∑ u' : V → C, coordStepProbIter G t u u' := by
        refine Finset.sum_le_sum fun u' _ ↦ ?_
        split_ifs
        · exact le_rfl
        · exact coordStepProbIter_nonneg G t u u'
    _ = 1 := sum_coordStepProbIter_eq_one G t u

/-- Because consensus profiles are absorbing, `t ↦ probConsensusAt G t u` is nondecreasing. -/
theorem monotone_probConsensusAt (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] [Fintype C] [DecidableEq C] (u : V → C) :
    Monotone (fun t ↦ probConsensusAt G t u) := by
  refine monotone_nat_of_le_succ fun t ↦ ?_
  simp only [probConsensusAt_def]
  refine Finset.sum_le_sum fun u' _ ↦ ?_
  split_ifs with hcons
  · rw [coordStepProbIter_succ]
    calc coordStepProbIter G t u u'
        = coordStepProbIter G t u u' * coordStepProb G u' u' := by
          simp [coordStepProb_eq_ite_of_isConsensusProfile hcons u']
      _ ≤ ∑ w : V → C, coordStepProbIter G t u w * coordStepProb G w u' :=
          Finset.single_le_sum
            (fun w _ ↦ mul_nonneg (coordStepProbIter_nonneg G t u w)
              (coordStepProb_nonneg G w u'))
            (Finset.mem_univ u')
  · exact le_rfl

/-- Asymptotic consensus probability `lim_{t → ∞} ψ_t(u)` starting from profile `u`. -/
noncomputable def limConsensusProb (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] [Fintype C] [DecidableEq C] (u : V → C) : ℝ :=
  ⨆ t : ℕ, probConsensusAt G t u

/-- Definitional expansion of `PaperLib.SimpleGraph.limConsensusProb`. -/
lemma limConsensusProb_def (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] [Fintype C] [DecidableEq C] (u : V → C) :
    limConsensusProb G u = ⨆ t : ℕ, probConsensusAt G t u := by
  unfold limConsensusProb; rfl

private lemma bddAbove_probConsensusAt (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] [Fintype C] [DecidableEq C] [Nonempty C] (u : V → C) :
    BddAbove (Set.range (fun t : ℕ ↦ probConsensusAt G t u)) :=
  ⟨1, by rintro _ ⟨t, rfl⟩; exact probConsensusAt_le_one G t u⟩

/-- The asymptotic consensus probability is nonnegative. -/
theorem limConsensusProb_nonneg (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] [Fintype C] [DecidableEq C] [Nonempty C] (u : V → C) :
    0 ≤ limConsensusProb G u := by
  rw [limConsensusProb_def]
  exact le_ciSup_of_le (bddAbove_probConsensusAt G u) 0 (probConsensusAt_nonneg G 0 u)

/-- The asymptotic consensus probability is at most `1`. -/
theorem limConsensusProb_le_one (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] [Fintype C] [DecidableEq C] [Nonempty C] (u : V → C) :
    limConsensusProb G u ≤ 1 := by
  rw [limConsensusProb_def]
  exact ciSup_le fun t ↦ probConsensusAt_le_one G t u

/-- The `t`-step consensus probabilities converge to `limConsensusProb G u` as `t → ∞`. -/
theorem tendsto_probConsensusAt (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] [Fintype C] [DecidableEq C] [Nonempty C] (u : V → C) :
    Filter.Tendsto (fun t ↦ probConsensusAt G t u) Filter.atTop (nhds (limConsensusProb G u)) :=
  tendsto_atTop_ciSup (monotone_probConsensusAt G u) (bddAbove_probConsensusAt G u)

/-- The consensus basin probability `φ(Q^0_G, C)`, defined as the uniform average over all
initial strategy profiles `u : V → C` of `limConsensusProb G u`. -/
noncomputable def consensusBasinProb (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (C : Type*) [Fintype C] [DecidableEq C] : ℝ :=
  (∑ u : V → C, limConsensusProb G u) / (Fintype.card (V → C) : ℝ)

/-- Definitional expansion of `PaperLib.SimpleGraph.consensusBasinProb`. -/
lemma consensusBasinProb_def (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (C : Type*) [Fintype C] [DecidableEq C] :
    consensusBasinProb G C =
      (∑ u : V → C, limConsensusProb G u) / (Fintype.card (V → C) : ℝ) := by
  unfold consensusBasinProb; rfl

/-- The consensus basin probability is nonnegative. -/
theorem consensusBasinProb_nonneg (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (C : Type*) [Fintype C] [DecidableEq C] [Nonempty C] :
    0 ≤ consensusBasinProb G C := by
  rw [consensusBasinProb_def]
  exact div_nonneg (Finset.sum_nonneg fun u _ ↦ limConsensusProb_nonneg G u) (Nat.cast_nonneg _)

/-- The consensus basin probability is at most `1`. -/
theorem consensusBasinProb_le_one (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (C : Type*) [Fintype C] [DecidableEq C] [Nonempty C] :
    consensusBasinProb G C ≤ 1 := by
  rw [consensusBasinProb_def]
  have hcard_pos : (0 : ℝ) < (Fintype.card (V → C) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  rw [div_le_one hcard_pos]
  calc ∑ u : V → C, limConsensusProb G u
      ≤ ∑ _u : V → C, (1 : ℝ) := Finset.sum_le_sum fun u _ ↦ limConsensusProb_le_one G u
    _ = (Fintype.card (V → C) : ℝ) := by simp

/-- The finite-horizon average consensus probabilities converge to `consensusBasinProb G C`. -/
theorem tendsto_avg_probConsensusAt (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (C : Type*) [Fintype C] [DecidableEq C] [Nonempty C] :
    Filter.Tendsto
      (fun t ↦ (∑ u : V → C, probConsensusAt G t u) / (Fintype.card (V → C) : ℝ))
      Filter.atTop (nhds (consensusBasinProb G C)) := by
  rw [consensusBasinProb_def]
  exact (tendsto_finset_sum Finset.univ fun u _ ↦ tendsto_probConsensusAt G u).div_const _

private lemma consensusBasinProb_eq_one_of_forall_isConsensusProfile (G : SimpleGraph V)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (C : Type*) [Fintype C] [DecidableEq C]
    [Nonempty C] (hall : ∀ u : V → C, IsConsensusProfile u) :
    consensusBasinProb G C = 1 := by
  have hprob : ∀ (t : ℕ) (u : V → C), probConsensusAt G t u = 1 := by
    intro t u
    rw [probConsensusAt_def]
    have hite : ∀ u' : V → C,
        (if IsConsensusProfile u' then coordStepProbIter G t u u' else 0) =
          coordStepProbIter G t u u' :=
      fun u' ↦ ite_eq_left_iff.mpr fun hnot ↦ absurd (hall u') hnot
    simp_rw [hite]
    exact sum_coordStepProbIter_eq_one G t u
  have hlim : ∀ u : V → C, limConsensusProb G u = 1 := by
    intro u
    rw [limConsensusProb_def]
    simp_rw [hprob]
    exact ciSup_const
  rw [consensusBasinProb_def]
  simp_rw [hlim]
  simp

/-- On a subsingleton vertex type (`|V| ≤ 1`), the consensus basin probability equals `1`. -/
theorem consensusBasinProb_eq_one_of_subsingleton (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] [Subsingleton V] (C : Type*) [Fintype C] [DecidableEq C] [Nonempty C] :
    consensusBasinProb G C = 1 :=
  consensusBasinProb_eq_one_of_forall_isConsensusProfile G C fun u x y ↦
    congrArg u (Subsingleton.elim x y)

/-- When the strategy set has cardinality `1`, the consensus basin probability equals `1`. -/
theorem consensusBasinProb_eq_one_of_card_eq_one (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {C : Type*} [Fintype C] [DecidableEq C] (hC : Fintype.card C = 1) :
    consensusBasinProb G C = 1 := by
  have hne : Nonempty C := Fintype.card_pos_iff.mp (by omega)
  have hsub : Subsingleton C := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  exact consensusBasinProb_eq_one_of_forall_isConsensusProfile G C fun u x y ↦
    Subsingleton.elim (u x) (u y)

/-- If the consensus basin probability equals `1`, then every pure-strategy coordination Nash
equilibrium over `(G, C)` is a consensus profile. -/
theorem isConsensusProfile_of_isCoordNashEquilibrium_of_consensusBasinProb_eq_one
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {C : Type*} [Fintype C] [DecidableEq C]
    (h : consensusBasinProb G C = 1) {u : V → C} (hu : IsCoordNashEquilibrium G u) :
    IsConsensusProfile u := by
  by_contra hnot_cons
  have hne_fun : Nonempty (V → C) := ⟨u⟩
  have hne_C : Nonempty C := by
    rcases isEmpty_or_nonempty V with hemp | ⟨⟨v₀⟩⟩
    · exfalso
      exact hnot_cons fun x _ ↦ isEmptyElim x
    · exact ⟨u v₀⟩
  have hprob_zero : ∀ t : ℕ, probConsensusAt G t u = 0 := by
    intro t
    rw [probConsensusAt_def]
    refine Finset.sum_eq_zero fun u' _ ↦ ?_
    split_ifs with hcons
    · have hne : u' ≠ u := fun heq ↦ hnot_cons (heq ▸ hcons)
      rw [coordStepProbIter_eq_ite_of_isCoordNashEquilibrium hu t u']
      exact ite_eq_right_iff.mpr fun heq ↦ absurd heq hne
    · rfl
  have hlim_zero : limConsensusProb G u = 0 := by
    rw [limConsensusProb_def]
    simp_rw [hprob_zero]
    exact ciSup_const
  have hsum_le : ∑ w : V → C, limConsensusProb G w ≤ (Fintype.card (V → C) : ℝ) - 1 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u), hlim_zero, zero_add]
    calc ∑ w ∈ Finset.univ.erase u, limConsensusProb G w
        ≤ ∑ _w ∈ Finset.univ.erase u, (1 : ℝ) :=
          Finset.sum_le_sum fun w _ ↦ limConsensusProb_le_one G w
      _ = ((Finset.univ.erase u).card : ℝ) := by simp
      _ = (Fintype.card (V → C) : ℝ) - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ,
            Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  have hcard_pos : (0 : ℝ) < (Fintype.card (V → C) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hlt : consensusBasinProb G C < 1 := by
    rw [consensusBasinProb_def, div_lt_one hcard_pos]
    linarith
  linarith

/-- If `consensusBasinProb G C = 1`, then `G` admits no nontrivial equilibrium partition with at
most `Fintype.card C` parts. -/
theorem eq_top_of_isEquilibriumPartition_of_card_parts_le [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {C : Type*} [Fintype C] [DecidableEq C]
    (h : consensusBasinProb G C = 1) {P : Finpartition (Finset.univ : Finset V)}
    (hP : IsEquilibriumPartition G P) (hcard : #P.parts ≤ Fintype.card C) :
    P = ⊤ := by
  let e_parts : {q : Finset V // q ∈ P.parts} ≃ Fin #P.parts := P.parts.equivFin
  let e_C : C ≃ Fin (Fintype.card C) := Fintype.equivFin C
  let f : {q : Finset V // q ∈ P.parts} → C :=
    fun q ↦ e_C.symm (Fin.castLE hcard (e_parts q))
  have hf_inj : Function.Injective f := by
    intro q₁ q₂ hfeq
    exact e_parts.injective (Fin.castLE_injective hcard (e_C.symm.injective hfeq))
  let u_part : V → {q : Finset V // q ∈ P.parts} :=
    fun v ↦ ⟨P.part v, P.part_mem.mpr (Finset.mem_univ v)⟩
  have hu_part_ne : IsCoordNashEquilibrium G u_part := by
    have hpart_ne := isEquilibriumPartition_iff_part.mp hP
    intro v ⟨q, hq⟩
    have hpay1 : coordPayoff G u_part v ⟨q, hq⟩ = coordPayoff G P.part v q := by
      simp only [coordPayoff_def]
      congr 1
      ext x
      simp only [Finset.mem_filter, mem_neighborFinset, u_part, Subtype.mk.injEq]
    have hpay2 : coordPayoff G u_part v (u_part v) = coordPayoff G P.part v (P.part v) := by
      simp only [coordPayoff_def]
      congr 1
      ext x
      simp only [Finset.mem_filter, mem_neighborFinset, u_part, Subtype.mk.injEq]
    rw [hpay1, hpay2]
    exact hpart_ne v q
  have hu_ne : IsCoordNashEquilibrium G (f ∘ u_part) :=
    isCoordNashEquilibrium_comp_injective hf_inj hu_part_ne
  have hcons : IsConsensusProfile (f ∘ u_part) :=
    isConsensusProfile_of_isCoordNashEquilibrium_of_consensusBasinProb_eq_one h hu_ne
  rcases isEmpty_or_nonempty V with hemp | ⟨⟨v₀⟩⟩
  · ext q
    constructor
    · intro hq
      obtain ⟨v, _⟩ := P.nonempty_of_mem_parts hq
      exact isEmptyElim v
    · intro hq
      obtain ⟨v, _⟩ := (⊤ : Finpartition (Finset.univ : Finset V)).nonempty_of_mem_parts hq
      exact isEmptyElim v
  · have huniv : Finset.univ ∈ P.parts := by
      have heq_univ : P.part v₀ = Finset.univ := by
        ext x
        simp only [Finset.mem_univ, iff_true]
        have hx := hf_inj (hcons x v₀)
        have hpart_eq : P.part x = P.part v₀ := congrArg Subtype.val hx
        rw [← hpart_eq]
        exact P.mem_part (Finset.mem_univ x)
      have hmem : P.part v₀ ∈ P.parts := P.part_mem.mpr (Finset.mem_univ v₀)
      rwa [heq_univ] at hmem
    refine le_antisymm le_top fun q hq ↦ ?_
    have hq_eq : q = Finset.univ := Finset.mem_singleton.mp (Finpartition.parts_top_subset _ hq)
    exact ⟨Finset.univ, huniv, hq_eq.le⟩

/-- Whenever `Fintype.card V ≤ Fintype.card C`, a consensus basin probability of `1` implies
that `G` is indecomposable. -/
theorem isIndecomposable_of_consensusBasinProb_eq_one [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {C : Type*} [Fintype C] [DecidableEq C]
    (hC : Fintype.card V ≤ Fintype.card C) (h : consensusBasinProb G C = 1) :
    IsIndecomposable G := by
  intro P hP
  have hparts_le : #P.parts ≤ Fintype.card V := by
    calc #P.parts
        ≤ #(Finset.univ : Finset V) := by
          refine Finset.card_le_card_of_surjOn P.part fun q hq ↦ ?_
          obtain ⟨v, hv⟩ := P.nonempty_of_mem_parts hq
          exact ⟨v, Finset.mem_univ v, P.part_eq_of_mem hq hv⟩
      _ = Fintype.card V := Finset.card_univ
  exact eq_top_of_isEquilibriumPartition_of_card_parts_le h hP (hparts_le.trans hC)

/-- When `G` has positive minimum degree and `Fintype.card V / 2 ≤ Fintype.card C`, a consensus
basin probability of `1` implies that `G` is indecomposable. -/
theorem isIndecomposable_of_consensusBasinProb_eq_one_of_minDegree_pos [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hdeg : 0 < G.minDegree)
    {C : Type*} [Fintype C] [DecidableEq C] (hC : Fintype.card V / 2 ≤ Fintype.card C)
    (h : consensusBasinProb G C = 1) :
    IsIndecomposable G := by
  intro P hP
  have hge2 : ∀ q ∈ P.parts, 2 ≤ #q := by
    intro q hq
    have hne1 := card_part_ne_one_of_minDegree_pos hdeg hP q hq
    have hpos : 1 ≤ #q := Finset.card_pos.mpr (P.nonempty_of_mem_parts hq)
    omega
  have hsum : ∑ q ∈ P.parts, #q = Fintype.card V := by
    simpa using P.sum_card_parts
  have htwo_mul : 2 * #P.parts ≤ Fintype.card V := by
    calc 2 * #P.parts
        = ∑ _q ∈ P.parts, 2 := by simp [Nat.mul_comm]
      _ ≤ ∑ q ∈ P.parts, #q := Finset.sum_le_sum hge2
      _ = Fintype.card V := hsum
  have hparts_le : #P.parts ≤ Fintype.card V / 2 := by omega
  exact eq_top_of_isEquilibriumPartition_of_card_parts_le h hP (hparts_le.trans hC)

private lemma coordStepProbIter_eq_zero_of_isolated_ne [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {C : Type*} [Fintype C] [DecidableEq C]
    {S : Finset V} (hdeg : ∀ v ∈ S, G.degree v = 0) (t : ℕ) (u u' : V → C) (v : V) (hv : v ∈ S)
    (hne : u' v ≠ u v) :
    coordStepProbIter G t u u' = 0 := by
  have hiso_step : ∀ (w w' : V → C), w' v ≠ w v → coordStepProb G w w' = 0 := by
    intro w w' hww'
    have hbr : w v ∈ bestResponseFinset G w v := by
      rw [mem_bestResponseFinset_iff]
      intro c'
      have hle := coordPayoff_le_degree G w v c'
      rw [hdeg v hv] at hle
      omega
    rw [coordStepProb_def]
    refine Finset.prod_eq_zero (Finset.mem_univ v) ?_
    simp [hbr, hww']
  induction t generalizing u u' with
  | zero =>
    rw [coordStepProbIter_zero]
    exact ite_eq_right_iff.mpr fun heq ↦ absurd (congrFun heq v) hne
  | succ t ih =>
    rw [coordStepProbIter_succ]
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    by_cases hwu : w v = u v
    · rw [hiso_step w u' (by rwa [hwu]), mul_zero]
    · rw [ih u w hwu, zero_mul]

/-- Isolated-vertex upper bound: if `S` is a nonempty set of isolated vertices of `G`, then
`consensusBasinProb G C ≤ 1 / (Fintype.card C : ℝ) ^ (S.card - 1)`. -/
theorem consensusBasinProb_le_of_isolated_set [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (C : Type*) [Fintype C] [DecidableEq C] {S : Finset V}
    (hS : S.Nonempty) (hdeg : ∀ v ∈ S, G.degree v = 0) :
    consensusBasinProb G C ≤ 1 / (Fintype.card C : ℝ) ^ (S.card - 1) := by
  rcases isEmpty_or_nonempty C with hemp | hneC
  · obtain ⟨v₀, _⟩ := hS
    have hemp_fun : IsEmpty (V → C) := ⟨fun u ↦ hemp.elim (u v₀)⟩
    simp only [consensusBasinProb_def, Fintype.card_eq_zero, CharP.cast_eq_zero, div_zero]
    positivity
  · have hS_pos : 1 ≤ #S := Finset.card_pos.mpr hS
    obtain ⟨v₀, hv₀⟩ := hS
    let A : Finset (V → C) := Finset.univ.filter (fun u ↦ ∀ x ∈ S, ∀ y ∈ S, u x = u y)
    have hlim_zero_outside : ∀ u : V → C, u ∉ A → limConsensusProb G u = 0 := by
      intro u huA
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at huA
      obtain ⟨x, hxS, y, hyS, hxy⟩ := huA
      have hprob_zero : ∀ t : ℕ, probConsensusAt G t u = 0 := by
        intro t
        rw [probConsensusAt_def]
        refine Finset.sum_eq_zero fun u' _ ↦ ?_
        split_ifs with hcons
        · by_cases hux : u' x = u x
          · have huy : u' y ≠ u y := fun huy ↦ hxy (hux.symm.trans ((hcons x y).trans huy))
            exact coordStepProbIter_eq_zero_of_isolated_ne hdeg t u u' y hyS huy
          · exact coordStepProbIter_eq_zero_of_isolated_ne hdeg t u u' x hxS hux
        · rfl
      rw [limConsensusProb_def]
      simp_rw [hprob_zero]
      exact ciSup_const
    let eqv : {u : V → C // u ∈ A} ≃ C × ({v : V // v ∉ S} → C) :=
      { toFun := fun u ↦ (u.1 v₀, fun x ↦ u.1 x.1)
        invFun := fun p ↦
          ⟨fun v ↦ if hv : v ∈ S then p.1 else p.2 ⟨v, hv⟩, by
            simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
            intro x hx y hy
            simp [hx, hy]⟩
        left_inv := by
          rintro ⟨u, huA⟩
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at huA
          ext v
          by_cases hv : v ∈ S
          · simp [hv, huA v hv v₀ hv₀]
          · simp [hv]
        right_inv := by
          rintro ⟨c₀, f⟩
          ext
          · simp [hv₀]
          · rename_i x
            simp [x.2] }
    have hcard_A : #A = Fintype.card C * Fintype.card C ^ (Fintype.card {v : V // v ∉ S}) := by
      have h1 := Fintype.card_congr eqv
      rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun] at h1
      exact h1
    have hcard_compl : Fintype.card {v : V // v ∉ S} = Fintype.card V - #S := by
      rw [Fintype.card_subtype_compl (· ∈ S), Fintype.card_coe]
    have hS_le : #S ≤ Fintype.card V := Finset.card_le_univ S
    have hV_eq : Fintype.card V = (1 + Fintype.card {v : V // v ∉ S}) + (#S - 1) := by omega
    have hsum_le : ∑ u : V → C, limConsensusProb G u ≤ (#A : ℝ) := by
      calc ∑ u : V → C, limConsensusProb G u
          = ∑ u ∈ A, limConsensusProb G u :=
            (Finset.sum_subset (Finset.subset_univ A) fun u _ huA ↦
              hlim_zero_outside u huA).symm
        _ ≤ ∑ _u ∈ A, (1 : ℝ) := Finset.sum_le_sum fun u _ ↦ limConsensusProb_le_one G u
        _ = (#A : ℝ) := by simp
    have hcard_fun : (Fintype.card (V → C) : ℝ) = (#A : ℝ) * (Fintype.card C : ℝ) ^ (#S - 1) := by
      rw [Fintype.card_fun, hV_eq, pow_add, pow_add, pow_one, hcard_A]
      push_cast
      ring
    have hA_pos : (0 : ℝ) < (#A : ℝ) := by rw [hcard_A]; positivity
    have hpow_pos : (0 : ℝ) < (Fintype.card C : ℝ) ^ (#S - 1) := by positivity
    rw [consensusBasinProb_def, hcard_fun]
    calc (∑ u : V → C, limConsensusProb G u) / ((#A : ℝ) * (Fintype.card C : ℝ) ^ (#S - 1))
        ≤ (#A : ℝ) / ((#A : ℝ) * (Fintype.card C : ℝ) ^ (#S - 1)) :=
          div_le_div_of_nonneg_right hsum_le (mul_nonneg hA_pos.le hpow_pos.le)
      _ = 1 / (Fintype.card C : ℝ) ^ (#S - 1) := by
          rw [← div_div, div_self hA_pos.ne']

private def compAct (G : SimpleGraph V) (σ : G.ConnectedComponent → Equiv.Perm C)
    (u : V → C) : V → C :=
  fun v ↦ σ (G.connectedComponentMk v) (u v)

private def compActPerm (G : SimpleGraph V) (σ : G.ConnectedComponent → Equiv.Perm C) :
    Equiv.Perm (V → C) where
  toFun := compAct G σ
  invFun := compAct G (fun k ↦ (σ k).symm)
  left_inv u := funext fun v ↦ (σ (G.connectedComponentMk v)).symm_apply_apply (u v)
  right_inv u := funext fun v ↦ (σ (G.connectedComponentMk v)).apply_symm_apply (u v)

private lemma coordPayoff_compAct (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    [DecidableEq C] (σ : G.ConnectedComponent → Equiv.Perm C) (u : V → C) (v : V) (c : C) :
    coordPayoff G (compAct G σ u) v (σ (G.connectedComponentMk v) c) = coordPayoff G u v c := by
  simp only [coordPayoff_def]
  congr 1
  ext x
  rw [Finset.mem_filter, Finset.mem_filter, mem_neighborFinset]
  refine and_congr_right fun hadj ↦ ?_
  change σ (G.connectedComponentMk x) (u x) = σ (G.connectedComponentMk v) c ↔ u x = c
  rw [ConnectedComponent.connectedComponentMk_eq_of_adj hadj]
  exact (σ (G.connectedComponentMk x)).injective.eq_iff

private lemma mem_bestResponseFinset_compAct_iff (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] [Fintype C] [DecidableEq C]
    (σ : G.ConnectedComponent → Equiv.Perm C) (u : V → C) (v : V) (c : C) :
    σ (G.connectedComponentMk v) c ∈ bestResponseFinset G (compAct G σ u) v ↔
      c ∈ bestResponseFinset G u v := by
  simp only [mem_bestResponseFinset_iff]
  constructor
  · intro h c'
    have h1 := h (σ (G.connectedComponentMk v) c')
    rwa [coordPayoff_compAct, coordPayoff_compAct] at h1
  · intro h c'
    have h1 := h ((σ (G.connectedComponentMk v)).symm c')
    rw [← coordPayoff_compAct G σ u v ((σ (G.connectedComponentMk v)).symm c'),
      Equiv.apply_symm_apply, ← coordPayoff_compAct G σ u v c] at h1
    exact h1

private lemma card_bestResponseFinset_compAct (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] [Fintype C] [DecidableEq C]
    (σ : G.ConnectedComponent → Equiv.Perm C) (u : V → C) (v : V) :
    #(bestResponseFinset G (compAct G σ u) v) = #(bestResponseFinset G u v) := by
  have hmap : bestResponseFinset G (compAct G σ u) v =
      (bestResponseFinset G u v).map (σ (G.connectedComponentMk v)).toEmbedding := by
    ext c
    simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · intro hc
      refine ⟨(σ (G.connectedComponentMk v)).symm c, ?_, Equiv.apply_symm_apply _ c⟩
      exact (mem_bestResponseFinset_compAct_iff G σ u v _).mp (by simpa using hc)
    · rintro ⟨d, hd, rfl⟩
      exact (mem_bestResponseFinset_compAct_iff G σ u v d).mpr hd
  rw [hmap, Finset.card_map]

private lemma vertexStepProb_compAct (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    [Fintype C] [DecidableEq C] (σ : G.ConnectedComponent → Equiv.Perm C)
    (u : V → C) (v : V) (c : C) :
    vertexStepProb G (compAct G σ u) v (σ (G.connectedComponentMk v) c) =
      vertexStepProb G u v c := by
  have hiff1 := mem_bestResponseFinset_compAct_iff G σ u v (u v)
  have hiff2 := mem_bestResponseFinset_compAct_iff G σ u v c
  have hinj :
      (σ (G.connectedComponentMk v) c = σ (G.connectedComponentMk v) (u v)) ↔ c = u v :=
    (σ (G.connectedComponentMk v)).injective.eq_iff
  have hcard := card_bestResponseFinset_compAct G σ u v
  have hact_v : compAct G σ u v = σ (G.connectedComponentMk v) (u v) := rfl
  simp only [vertexStepProb_def, hact_v]
  by_cases h1 : u v ∈ bestResponseFinset G u v
  · have h1' : σ (G.connectedComponentMk v) (u v) ∈ bestResponseFinset G (compAct G σ u) v :=
      hiff1.mpr h1
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h1' hn),
      ite_eq_left_iff.mpr (fun hn ↦ absurd h1 hn)]
    simp [hinj]
  · have h1' : σ (G.connectedComponentMk v) (u v) ∉ bestResponseFinset G (compAct G σ u) v :=
      fun hm ↦ h1 (hiff1.mp hm)
    rw [ite_eq_right_iff.mpr (fun hm ↦ absurd hm h1'),
      ite_eq_right_iff.mpr (fun hm ↦ absurd hm h1)]
    by_cases h2 : c ∈ bestResponseFinset G u v
    · have h2' : σ (G.connectedComponentMk v) c ∈ bestResponseFinset G (compAct G σ u) v :=
        hiff2.mpr h2
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h2' hn),
        ite_eq_left_iff.mpr (fun hn ↦ absurd h2 hn), hcard]
    · have h2' : σ (G.connectedComponentMk v) c ∉ bestResponseFinset G (compAct G σ u) v :=
        fun hm ↦ h2 (hiff2.mp hm)
      rw [ite_eq_right_iff.mpr (fun hm ↦ absurd hm h2'),
        ite_eq_right_iff.mpr (fun hm ↦ absurd hm h2)]

private lemma coordStepProb_compAct (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    [Fintype C] [DecidableEq C] (σ : G.ConnectedComponent → Equiv.Perm C)
    (u u' : V → C) :
    coordStepProb G (compAct G σ u) (compAct G σ u') = coordStepProb G u u' := by
  simp only [coordStepProb_def]
  exact Finset.prod_congr rfl fun v _ ↦ vertexStepProb_compAct G σ u v (u' v)

private lemma coordStepProbIter_compAct (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] [Fintype C] [DecidableEq C]
    (σ : G.ConnectedComponent → Equiv.Perm C) (t : ℕ) (u u' : V → C) :
    coordStepProbIter G t (compAct G σ u) (compAct G σ u') = coordStepProbIter G t u u' := by
  induction t generalizing u u' with
  | zero =>
    simp only [coordStepProbIter_zero]
    have hinj : compAct G σ u' = compAct G σ u ↔ u' = u := (compActPerm G σ).injective.eq_iff
    simp [hinj]
  | succ t ih =>
    simp only [coordStepProbIter_succ]
    rw [← Equiv.sum_comp (compActPerm G σ)]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    change coordStepProbIter G t (compAct G σ u) (compAct G σ w) *
        coordStepProb G (compAct G σ w) (compAct G σ u') =
      coordStepProbIter G t u w * coordStepProb G w u'
    rw [ih u w, coordStepProb_compAct G σ w u']

private lemma sum_coordStepProbIter_compProfile_eq (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] [Fintype C] [DecidableEq C] (t : ℕ)
    (a b : G.ConnectedComponent → C) :
    (∑ u : V → C, coordStepProbIter G t u (fun v ↦ a (G.connectedComponentMk v))) =
      ∑ u : V → C, coordStepProbIter G t u (fun v ↦ b (G.connectedComponentMk v)) := by
  classical
  let σ : G.ConnectedComponent → Equiv.Perm C := fun k ↦ Equiv.swap (a k) (b k)
  have hact_b : compAct G σ (fun v ↦ a (G.connectedComponentMk v)) =
      fun v ↦ b (G.connectedComponentMk v) := by
    ext v
    simp [compAct, σ]
  have hreidx :
      (∑ u : V → C, coordStepProbIter G t u (fun v ↦ b (G.connectedComponentMk v))) =
      ∑ u : V → C, coordStepProbIter G t (compAct G σ u)
        (fun v ↦ b (G.connectedComponentMk v)) := by
    simpa [compActPerm] using
      (Equiv.sum_comp (compActPerm G σ)
        (fun u : V → C ↦ coordStepProbIter G t u (fun v ↦ b (G.connectedComponentMk v)))).symm
  rw [hreidx]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← hact_b, coordStepProbIter_compAct]

private lemma avg_componentConsensus_eq_mul_avg_probConsensusAt (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [Nonempty V] [DecidableRel G.Adj] (C : Type*) [Fintype C] [DecidableEq C]
    [Nonempty C] (t : ℕ) :
    (∑ u : V → C, ∑ a : G.ConnectedComponent → C,
        coordStepProbIter G t u (fun v ↦ a (G.connectedComponentMk v))) /
      (Fintype.card (V → C) : ℝ) =
      (Fintype.card C : ℝ) ^ (Fintype.card G.ConnectedComponent - 1) *
        ((∑ u : V → C, probConsensusAt G t u) / (Fintype.card (V → C) : ℝ)) := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let a₀ : G.ConnectedComponent → C := fun _ ↦ Classical.arbitrary C
  let S₀ : ℝ := ∑ u : V → C, coordStepProbIter G t u (fun v ↦ a₀ (G.connectedComponentMk v))
  have hcomp_sum :
      (∑ u : V → C, ∑ a : G.ConnectedComponent → C,
        coordStepProbIter G t u (fun v ↦ a (G.connectedComponentMk v))) =
      (Fintype.card C : ℝ) ^ (Fintype.card G.ConnectedComponent) * S₀ := by
    rw [Finset.sum_comm]
    have hconst : ∀ a : G.ConnectedComponent → C,
        (∑ u : V → C, coordStepProbIter G t u (fun v ↦ a (G.connectedComponentMk v))) = S₀ :=
      fun a ↦ sum_coordStepProbIter_compProfile_eq G t a a₀
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fun, nsmul_eq_mul,
      Nat.cast_pow]
  have hcons_sum :
      (∑ u : V → C, probConsensusAt G t u) = (Fintype.card C : ℝ) * S₀ := by
    have hinner : ∀ u : V → C,
        probConsensusAt G t u = ∑ c : C, coordStepProbIter G t u (fun _ : V ↦ c) := by
      intro u
      rw [probConsensusAt_def]
      have hinj_const : Function.Injective (fun c : C ↦ (fun _ : V ↦ c)) :=
        fun c₁ c₂ h ↦ congrFun h v₀
      have hfilter :
          (Finset.univ.filter (fun u' : V → C ↦ IsConsensusProfile u')) =
            Finset.univ.image (fun c : C ↦ (fun _ : V ↦ c)) := by
        ext u'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        simpa [eq_comm] using isConsensusProfile_iff_exists_const u'
      rw [← Finset.sum_filter, hfilter, Finset.sum_image (fun _ _ _ _ h ↦ hinj_const h)]
    simp_rw [hinner]
    rw [Finset.sum_comm]
    have hconst : ∀ c : C,
        (∑ u : V → C, coordStepProbIter G t u (fun _ : V ↦ c)) = S₀ :=
      fun c ↦ sum_coordStepProbIter_compProfile_eq G t (fun _ ↦ c) a₀
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcomp_pos : 1 ≤ Fintype.card G.ConnectedComponent := by
    have : Nonempty G.ConnectedComponent := ⟨G.connectedComponentMk v₀⟩
    exact Fintype.card_pos
  have hpow_split :
      (Fintype.card C : ℝ) ^ (Fintype.card G.ConnectedComponent) =
        (Fintype.card C : ℝ) ^ (Fintype.card G.ConnectedComponent - 1) * (Fintype.card C : ℝ) := by
    conv_lhs =>
      rw [show Fintype.card G.ConnectedComponent =
        (Fintype.card G.ConnectedComponent - 1) + 1 by omega]
    rw [pow_succ]
  rw [hcomp_sum, hcons_sum, hpow_split]
  ring

/-- Connected-component symmetry upper bound: on any nonempty finite graph `G`, `G` has at
least one connected component and `consensusBasinProb G C` is bounded above by
`1 / (Fintype.card C : ℝ) ^ (Fintype.card G.ConnectedComponent - 1)`. -/
theorem consensusBasinProb_le_inv_card_pow_pred {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (C : Type*) [Fintype C] [DecidableEq C] :
    1 ≤ Fintype.card G.ConnectedComponent ∧
      consensusBasinProb G C ≤
        1 / (Fintype.card C : ℝ) ^ (Fintype.card G.ConnectedComponent - 1) := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hcomp_pos : 1 ≤ Fintype.card G.ConnectedComponent := by
    have : Nonempty G.ConnectedComponent := ⟨G.connectedComponentMk v₀⟩
    exact Fintype.card_pos
  refine ⟨hcomp_pos, ?_⟩
  rcases isEmpty_or_nonempty C with hemp | hneC
  · have hemp_fun : IsEmpty (V → C) := ⟨fun u ↦ hemp.elim (u v₀)⟩
    simp only [consensusBasinProb_def, Fintype.card_eq_zero, CharP.cast_eq_zero, div_zero]
    positivity
  · have hinj_comp :
        Function.Injective (fun (a : G.ConnectedComponent → C) (v : V) ↦
          a (G.connectedComponentMk v)) := by
      intro a b hab
      ext k
      obtain ⟨v, rfl⟩ := k.exists_rep
      exact congrFun hab v
    have hpow_pos : (0 : ℝ) < (Fintype.card C : ℝ) ^ (Fintype.card G.ConnectedComponent - 1) := by
      positivity
    have hcard_pos : (0 : ℝ) < (Fintype.card (V → C) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have hstep_le : ∀ t : ℕ,
        (∑ u : V → C, probConsensusAt G t u) / (Fintype.card (V → C) : ℝ) ≤
          1 / (Fintype.card C : ℝ) ^ (Fintype.card G.ConnectedComponent - 1) := by
      intro t
      have hinner_le : ∀ u : V → C,
          (∑ a : G.ConnectedComponent → C,
            coordStepProbIter G t u (fun v ↦ a (G.connectedComponentMk v))) ≤ 1 := by
        intro u
        classical
        calc ∑ a : G.ConnectedComponent → C,
              coordStepProbIter G t u (fun v ↦ a (G.connectedComponentMk v))
            = ∑ w ∈ Finset.univ.image
                (fun (a : G.ConnectedComponent → C) (v : V) ↦ a (G.connectedComponentMk v)),
                coordStepProbIter G t u w := by
              rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj_comp h)]
          _ ≤ ∑ w : V → C, coordStepProbIter G t u w :=
              Finset.sum_le_univ_sum_of_nonneg fun w ↦ coordStepProbIter_nonneg G t u w
          _ = 1 := sum_coordStepProbIter_eq_one G t u
      have havg_le :
          (∑ u : V → C, ∑ a : G.ConnectedComponent → C,
              coordStepProbIter G t u (fun v ↦ a (G.connectedComponentMk v))) /
            (Fintype.card (V → C) : ℝ) ≤ 1 := by
        rw [div_le_one hcard_pos]
        calc ∑ u : V → C, ∑ a : G.ConnectedComponent → C,
              coordStepProbIter G t u (fun v ↦ a (G.connectedComponentMk v))
            ≤ ∑ _u : V → C, (1 : ℝ) := Finset.sum_le_sum fun u _ ↦ hinner_le u
          _ = (Fintype.card (V → C) : ℝ) := by simp
      rw [avg_componentConsensus_eq_mul_avg_probConsensusAt G C t] at havg_le
      exact (le_div_iff₀' hpow_pos).mpr havg_le
    exact le_of_tendsto (tendsto_avg_probConsensusAt G C)
      (Filter.Eventually.of_forall hstep_le)

/-- Any disconnected finite graph with at least two colors has consensus basin probability at
most `1 / 2`. -/
theorem consensusBasinProb_le_half_of_not_connected {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] (hnc : ¬ G.Connected)
    {C : Type*} [Fintype C] [DecidableEq C] (hC : 2 ≤ Fintype.card C) :
    consensusBasinProb G C ≤ 1 / 2 := by
  have hnpc : ¬ G.Preconnected := fun hpc ↦ hnc ⟨hpc⟩
  simp only [Preconnected, not_forall] at hnpc
  obtain ⟨x, y, hxy⟩ := hnpc
  have hne_comp : G.connectedComponentMk x ≠ G.connectedComponentMk y :=
    fun heq ↦ hxy (ConnectedComponent.exact heq)
  have hnt : Nontrivial G.ConnectedComponent := ⟨⟨_, _, hne_comp⟩⟩
  have hcomp_ge : 2 ≤ Fintype.card G.ConnectedComponent := Fintype.one_lt_card
  have hexp_ge : 1 ≤ Fintype.card G.ConnectedComponent - 1 := by omega
  have hpow_ge : (2 : ℝ) ≤ (Fintype.card C : ℝ) ^ (Fintype.card G.ConnectedComponent - 1) := by
    have hC_real : (2 : ℝ) ≤ (Fintype.card C : ℝ) := by exact_mod_cast hC
    calc (2 : ℝ)
        ≤ (Fintype.card C : ℝ) ^ 1 := by simpa using hC_real
      _ ≤ (Fintype.card C : ℝ) ^ (Fintype.card G.ConnectedComponent - 1) :=
          pow_le_pow_right₀ (by linarith) hexp_ge
  have hinv_le : 1 / (Fintype.card C : ℝ) ^ (Fintype.card G.ConnectedComponent - 1) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) hpow_ge
  exact (consensusBasinProb_le_inv_card_pow_pred G C).2.trans hinv_le

/-- If the chain converges asymptotically to component-wise constant profiles with probability `1`,
then `consensusBasinProb G C` equals
`1 / (Fintype.card C : ℝ) ^ (Fintype.card G.ConnectedComponent - 1)`. -/
theorem consensusBasinProb_eq_inv_card_pow_pred_of_componentConsensus {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {C : Type*} [Fintype C] [DecidableEq C]
    (htendsto : Filter.Tendsto
      (fun t ↦ (∑ u : V → C, ∑ a : G.ConnectedComponent → C,
        coordStepProbIter G t u (fun v ↦ a (G.connectedComponentMk v))) /
        (Fintype.card (V → C) : ℝ))
      Filter.atTop (nhds 1)) :
    consensusBasinProb G C =
      1 / (Fintype.card C : ℝ) ^ (Fintype.card G.ConnectedComponent - 1) := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  rcases isEmpty_or_nonempty C with hemp | hneC
  · have hemp_fun : IsEmpty (V → C) := ⟨fun u ↦ hemp.elim (u v₀)⟩
    have hzero :
        (fun t : ℕ ↦ (∑ u : V → C, ∑ a : G.ConnectedComponent → C,
          coordStepProbIter G t u (fun v ↦ a (G.connectedComponentMk v))) /
          (Fintype.card (V → C) : ℝ)) = fun _ ↦ 0 := by
      ext t
      simp
    rw [hzero] at htendsto
    exact absurd (tendsto_nhds_unique htendsto tendsto_const_nhds) one_ne_zero
  · have hmul_tendsto :
        Filter.Tendsto
          (fun t ↦ (Fintype.card C : ℝ) ^ (Fintype.card G.ConnectedComponent - 1) *
            ((∑ u : V → C, probConsensusAt G t u) / (Fintype.card (V → C) : ℝ)))
          Filter.atTop
          (nhds ((Fintype.card C : ℝ) ^ (Fintype.card G.ConnectedComponent - 1) *
            consensusBasinProb G C)) :=
      (tendsto_avg_probConsensusAt G C).const_mul _
    have hcongr :
        (fun t ↦ (Fintype.card C : ℝ) ^ (Fintype.card G.ConnectedComponent - 1) *
          ((∑ u : V → C, probConsensusAt G t u) / (Fintype.card (V → C) : ℝ))) =
        (fun t ↦ (∑ u : V → C, ∑ a : G.ConnectedComponent → C,
          coordStepProbIter G t u (fun v ↦ a (G.connectedComponentMk v))) /
          (Fintype.card (V → C) : ℝ)) := by
      ext t
      exact (avg_componentConsensus_eq_mul_avg_probConsensusAt G C t).symm
    rw [hcongr] at hmul_tendsto
    have heq_one := tendsto_nhds_unique hmul_tendsto htendsto
    exact eq_one_div_of_mul_eq_one_right heq_one

end ConsensusBasin

/-! ### 3. Goles--Olivos Cycle Rigidity and Infinite 3-Regular Tree Counterexample -/

section GolesOlivosCycles

/-- A trajectory `u : ℕ → (V → C)` is a *strict best-response trajectory* if at every step `t`
and vertex `v`, `u (t + 1) v` is the unique best response to `u t` at `v`. -/
@[expose] def IsStrictBestResponseTrajectory {V C : Type*} (G : SimpleGraph V)
    [∀ v, Fintype (G.neighborSet v)] [DecidableEq C] (u : ℕ → (V → C)) : Prop :=
  ∀ t : ℕ, ∀ v : V, bestResponseSet G (u t) v = {u (t + 1) v}

/-- Definitional expansion of `PaperLib.SimpleGraph.IsStrictBestResponseTrajectory`. -/
lemma isStrictBestResponseTrajectory_def {V C : Type*} (G : SimpleGraph V)
    [∀ v, Fintype (G.neighborSet v)] [DecidableEq C] (u : ℕ → (V → C)) :
    IsStrictBestResponseTrajectory G u =
      (∀ t : ℕ, ∀ v : V, bestResponseSet G (u t) v = {u (t + 1) v}) := rfl

/-- Characterization of `PaperLib.SimpleGraph.IsStrictBestResponseTrajectory`. -/
@[grind =]
theorem isStrictBestResponseTrajectory_iff {V C : Type*} (G : SimpleGraph V)
    [∀ v, Fintype (G.neighborSet v)] [DecidableEq C] (u : ℕ → (V → C)) :
    IsStrictBestResponseTrajectory G u ↔
      ∀ t : ℕ, ∀ v : V, bestResponseSet G (u t) v = {u (t + 1) v} := Iff.rfl

/-- A periodic sequence `u : Fin n → (V → C)` of length `n > 2` with pairwise distinct states is
a *strict best-response cycle* if each state's unique best response at every vertex is the next
state modulo `n`. -/
@[expose] def IsStrictBestResponseCycle {V C : Type*} (G : SimpleGraph V)
    [∀ v, Fintype (G.neighborSet v)] [DecidableEq C] (n : ℕ) (u : Fin n → (V → C)) : Prop :=
  2 < n ∧ Function.Injective u ∧
    ∀ t : Fin n, ∀ v : V,
      bestResponseSet G (u t) v =
        {u ⟨(t.1 + 1) % n, Nat.mod_lt (t.1 + 1) (Nat.zero_lt_of_lt t.isLt)⟩ v}

/-- Definitional expansion of `PaperLib.SimpleGraph.IsStrictBestResponseCycle`. -/
lemma isStrictBestResponseCycle_def {V C : Type*} (G : SimpleGraph V)
    [∀ v, Fintype (G.neighborSet v)] [DecidableEq C] (n : ℕ) (u : Fin n → (V → C)) :
    IsStrictBestResponseCycle G n u =
      (2 < n ∧ Function.Injective u ∧
        ∀ t : Fin n, ∀ v : V,
          bestResponseSet G (u t) v =
            {u ⟨(t.1 + 1) % n, Nat.mod_lt (t.1 + 1) (Nat.zero_lt_of_lt t.isLt)⟩ v}) := rfl

/-- Characterization of `PaperLib.SimpleGraph.IsStrictBestResponseCycle`. -/
@[grind =]
theorem isStrictBestResponseCycle_iff {V C : Type*} (G : SimpleGraph V)
    [∀ v, Fintype (G.neighborSet v)] [DecidableEq C] (n : ℕ) (u : Fin n → (V → C)) :
    IsStrictBestResponseCycle G n u ↔
      2 < n ∧ Function.Injective u ∧
        ∀ t : Fin n, ∀ v : V,
          bestResponseSet G (u t) v =
            {u ⟨(t.1 + 1) % n, Nat.mod_lt (t.1 + 1) (Nat.zero_lt_of_lt t.isLt)⟩ v} := Iff.rfl

/-- The Goles--Olivos two-step Lyapunov energy `E(t) = ∑ x, w(x, u_{t+1}(x) | u_t)`. -/
def golesOlivosEnergy {V C : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    [DecidableEq C] (u : ℕ → (V → C)) (t : ℕ) : ℕ :=
  ∑ x : V, coordPayoff G (u t) x (u (t + 1) x)

/-- Definitional expansion of `PaperLib.SimpleGraph.golesOlivosEnergy`. -/
lemma golesOlivosEnergy_def {V C : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    [DecidableEq C] (u : ℕ → (V → C)) (t : ℕ) :
    golesOlivosEnergy G u t = ∑ x : V, coordPayoff G (u t) x (u (t + 1) x) := by
  unfold golesOlivosEnergy; rfl

private lemma coordPayoff_eq_sum_ite {V C : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] [DecidableEq C] (w : V → C) (x : V) (c : C) :
    coordPayoff G w x c = ∑ y : V, if G.Adj x y ∧ w y = c then 1 else 0 := by
  rw [coordPayoff_def, Finset.card_eq_sum_ones, ← Finset.sum_filter]
  congr 1
  ext y
  simp [and_comm]

/-- Edge-symmetry swap identity for the Goles--Olivos two-step energy. -/
theorem golesOlivosEnergy_eq_sum_swap {V C : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] [DecidableEq C] (u : ℕ → (V → C)) (t : ℕ) :
    golesOlivosEnergy G u t = ∑ y : V, coordPayoff G (u (t + 1)) y (u t y) := by
  simp only [golesOlivosEnergy_def, coordPayoff_eq_sum_ite]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [G.adj_comm x y, eq_comm]

/-- Along any synchronous best-response trajectory on a finite graph, the Goles--Olivos energy
is nondecreasing. -/
theorem monotone_golesOlivosEnergy {V C : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] [DecidableEq C] {u : ℕ → (V → C)}
    (hbr : ∀ t : ℕ, ∀ v : V, u (t + 1) v ∈ bestResponseSet G (u t) v) :
    Monotone (golesOlivosEnergy G u) := by
  refine monotone_nat_of_le_succ fun t ↦ ?_
  rw [golesOlivosEnergy_eq_sum_swap G u t, golesOlivosEnergy_def]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  exact (mem_bestResponseSet_iff G (u (t + 1)) y (u (t + 2) y)).mp (hbr (t + 1) y) (u t y)

/-- Every periodic strict best-response trajectory on a finite simple graph has period at most
`2`: `u (t + 2) = u t` for all `t : ℕ`. -/
theorem step_two_eq_of_isStrictBestResponseTrajectory_of_periodic {V C : Type*}
    (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] [DecidableEq C]
    {u : ℕ → (V → C)} (hstrict : IsStrictBestResponseTrajectory G u)
    {n : ℕ} (hn : 0 < n) (hper : ∀ t : ℕ, u (t + n) = u t) (t : ℕ) :
    u (t + 2) = u t := by
  have hbr : ∀ s : ℕ, ∀ v : V, u (s + 1) v ∈ bestResponseSet G (u s) v := by
    intro s v
    rw [hstrict s v]
    exact Set.mem_singleton _
  have hmono : Monotone (golesOlivosEnergy G u) := monotone_golesOlivosEnergy G hbr
  have hper_energy : golesOlivosEnergy G u (t + n) = golesOlivosEnergy G u t := by
    simp only [golesOlivosEnergy_def, hper t, Nat.add_right_comm t n 1, hper (t + 1)]
  have hle1 : golesOlivosEnergy G u t ≤ golesOlivosEnergy G u (t + 1) :=
    hmono (Nat.le_succ t)
  have hle2 : golesOlivosEnergy G u (t + 1) ≤ golesOlivosEnergy G u (t + n) :=
    hmono (by omega)
  have heq_energy : golesOlivosEnergy G u t = golesOlivosEnergy G u (t + 1) :=
    le_antisymm hle1 (hper_energy ▸ hle2)
  rw [golesOlivosEnergy_eq_sum_swap G u t, golesOlivosEnergy_def] at heq_energy
  have hterm_eq : ∀ y ∈ (Finset.univ : Finset V),
      coordPayoff G (u (t + 1)) y (u t y) = coordPayoff G (u (t + 1)) y (u (t + 2) y) := by
    refine (Finset.sum_eq_sum_iff_of_le ?_).mp heq_energy
    intro y _
    exact (mem_bestResponseSet_iff G (u (t + 1)) y (u (t + 2) y)).mp (hbr (t + 1) y) (u t y)
  ext x
  have hx_br : u t x ∈ bestResponseSet G (u (t + 1)) x := by
    rw [mem_bestResponseSet_iff]
    intro c'
    rw [hterm_eq x (Finset.mem_univ x)]
    exact (mem_bestResponseSet_iff G (u (t + 1)) x (u (t + 2) x)).mp (hbr (t + 1) x) c'
  rw [hstrict (t + 1) x, Set.mem_singleton_iff] at hx_br
  exact hx_br.symm

/-- Goles--Olivos cycle rigidity: no finite simple graph admits a strict best-response cycle of
length `n > 2`. -/
theorem not_isStrictBestResponseCycle_of_fintype {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {C : Type*} [DecidableEq C] (n : ℕ) (u : Fin n → (V → C)) :
    ¬ IsStrictBestResponseCycle G n u := by
  rintro ⟨hn2, hinj, hstep⟩
  have hn0 : 0 < n := by omega
  let u_nat : ℕ → (V → C) := fun t ↦ u ⟨t % n, Nat.mod_lt t hn0⟩
  have hstrict : IsStrictBestResponseTrajectory G u_nat := by
    intro t v
    have hidx :
        (⟨((t % n) + 1) % n, Nat.mod_lt _ hn0⟩ : Fin n) =
          ⟨(t + 1) % n, Nat.mod_lt (t + 1) hn0⟩ := by
      ext
      simp [Nat.add_mod]
    simpa [u_nat, hidx] using hstep ⟨t % n, Nat.mod_lt t hn0⟩ v
  have hper : ∀ t : ℕ, u_nat (t + n) = u_nat t := by
    intro t
    simp [u_nat, Nat.add_mod_right]
  have h2 := step_two_eq_of_isStrictBestResponseTrajectory_of_periodic G hstrict hn0 hper 0
  have hfin : (⟨(0 + 2) % n, Nat.mod_lt _ hn0⟩ : Fin n) = ⟨0 % n, Nat.mod_lt 0 hn0⟩ :=
    hinj h2
  have hval := congrArg Fin.val hfin
  simp only [zero_add, Nat.mod_eq_of_lt hn2, Nat.zero_mod] at hval
  omega

/-- The infinite 3-regular binary shift tree on `ℤ × ℕ`, in which `(k, n)` is adjacent to its
two children `(k + 1, 2 * n)` and `(k + 1, 2 * n + 1)` and its parent `(k - 1, n / 2)`. -/
@[expose] def infShiftGraph : SimpleGraph (ℤ × ℕ) where
  Adj v w :=
    (w.1 = v.1 + 1 ∧ (w.2 = 2 * v.2 ∨ w.2 = 2 * v.2 + 1)) ∨
      (v.1 = w.1 + 1 ∧ (v.2 = 2 * w.2 ∨ v.2 = 2 * w.2 + 1))
  symm := ⟨fun _ _ h ↦ by
    rcases h with h | h
    · exact Or.inr h
    · exact Or.inl h⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega⟩

/-- Adjacency characterization on explicit pairs `(k₁, n₁)` and `(k₂, n₂)` for
`PaperLib.SimpleGraph.infShiftGraph`. -/
@[simp, grind =]
theorem infShiftGraph_adj (k₁ : ℤ) (n₁ : ℕ) (k₂ : ℤ) (n₂ : ℕ) :
    infShiftGraph.Adj (k₁, n₁) (k₂, n₂) ↔
      (k₂ = k₁ + 1 ∧ (n₂ = 2 * n₁ ∨ n₂ = 2 * n₁ + 1)) ∨
        (k₁ = k₂ + 1 ∧ (n₁ = 2 * n₂ ∨ n₁ = 2 * n₂ + 1)) :=
  Iff.rfl

/-- Characterization of the 3-element neighborhood of `v` in
`PaperLib.SimpleGraph.infShiftGraph`. -/
theorem mem_infShift_neighbors_iff (v w : ℤ × ℕ) :
    w ∈ ({(v.1 + 1, 2 * v.2), (v.1 + 1, 2 * v.2 + 1), (v.1 - 1, v.2 / 2)} : Finset (ℤ × ℕ)) ↔
      w ∈ infShiftGraph.neighborSet v := by
  rcases v with ⟨k, n⟩
  rcases w with ⟨k', n'⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, mem_neighborSet,
    infShiftGraph_adj]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl ⟨rfl, Or.inl rfl⟩
    · exact Or.inl ⟨rfl, Or.inr rfl⟩
    · exact Or.inr ⟨by omega, by omega⟩
  · rintro (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
    · exact Or.inr (Or.inr ⟨by omega, by omega⟩)

/-- Local finiteness instance for `PaperLib.SimpleGraph.infShiftGraph` via its explicit 3-element
neighborhoods. -/
instance instFintypeNeighborSetInfShiftGraph (v : ℤ × ℕ) :
    Fintype (infShiftGraph.neighborSet v) :=
  Fintype.ofFinset
    {(v.1 + 1, 2 * v.2), (v.1 + 1, 2 * v.2 + 1), (v.1 - 1, v.2 / 2)}
    (mem_infShift_neighbors_iff v)

/-- The neighbor finset of `(k, n)` in `PaperLib.SimpleGraph.infShiftGraph` consists of its two
children and its parent. -/
@[simp]
theorem neighborFinset_infShiftGraph (v : ℤ × ℕ) :
    infShiftGraph.neighborFinset v =
      {(v.1 + 1, 2 * v.2), (v.1 + 1, 2 * v.2 + 1), (v.1 - 1, v.2 / 2)} := by
  ext w
  rw [mem_neighborFinset, ← mem_neighborSet, ← mem_infShift_neighbors_iff]

/-- Every vertex of `PaperLib.SimpleGraph.infShiftGraph` has degree `3`. -/
@[simp]
theorem degree_infShiftGraph (v : ℤ × ℕ) : infShiftGraph.degree v = 3 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_infShiftGraph]
  have h12 : (v.1 + 1, 2 * v.2) ≠ (v.1 + 1, 2 * v.2 + 1) := by
    intro h
    have := congrArg Prod.snd h
    omega
  have h13 : (v.1 + 1, 2 * v.2) ≠ (v.1 - 1, v.2 / 2) := by
    intro h
    have := congrArg Prod.fst h
    omega
  have h23 : (v.1 + 1, 2 * v.2 + 1) ≠ (v.1 - 1, v.2 / 2) := by
    intro h
    have := congrArg Prod.fst h
    omega
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [h23]
  · simp [h12, h13]

private lemma reachable_infShiftGraph_sub_pow (r : ℕ) :
    ∀ (k : ℤ) (n : ℕ), n < 2 ^ r → infShiftGraph.Reachable (k, n) (k - (r : ℤ), 0) := by
  induction r with
  | zero =>
    intro k n hn
    have hn0 : n = 0 := by omega
    subst hn0
    simp
  | succ r ih =>
    intro k n hn
    have hadj : infShiftGraph.Adj (k, n) (k - 1, n / 2) :=
      Or.inr ⟨by omega, by omega⟩
    have hn_half : n / 2 < 2 ^ r := by
      rw [pow_succ'] at hn
      omega
    have hrest := ih (k - 1) (n / 2) hn_half
    have hidx : (k - 1) - (r : ℤ) = k - ((r + 1 : ℕ) : ℤ) := by
      push_cast
      ring
    rw [hidx] at hrest
    exact (Adj.reachable hadj).trans hrest

private lemma reachable_infShiftGraph_zero_sub (k : ℤ) :
    ∀ d : ℕ, infShiftGraph.Reachable (k, 0) (k - (d : ℤ), 0)
  | 0 => by simp
  | d + 1 => by
    have hadj : infShiftGraph.Adj (k - (d : ℤ), 0) (k - ((d + 1 : ℕ) : ℤ), 0) :=
      Or.inr ⟨by push_cast; ring, Or.inl rfl⟩
    exact (reachable_infShiftGraph_zero_sub k d).trans (Adj.reachable hadj)

/-- `PaperLib.SimpleGraph.infShiftGraph` is connected. -/
theorem connected_infShiftGraph : infShiftGraph.Connected where
  preconnected := by
    rintro ⟨k₁, n₁⟩ ⟨k₂, n₂⟩
    let r : ℕ := max n₁ n₂ + 1
    have hn₁ : n₁ < 2 ^ r :=
      lt_of_le_of_lt (Nat.le_max_left n₁ n₂) (Nat.lt_succ_self _ |>.trans Nat.lt_two_pow_self)
    have hn₂ : n₂ < 2 ^ r :=
      lt_of_le_of_lt (Nat.le_max_right n₁ n₂) (Nat.lt_succ_self _ |>.trans Nat.lt_two_pow_self)
    have h1 := reachable_infShiftGraph_sub_pow r k₁ n₁ hn₁
    have h2 := reachable_infShiftGraph_sub_pow r k₂ n₂ hn₂
    let m : ℤ := min (k₁ - (r : ℤ)) (k₂ - (r : ℤ))
    have hm1 : ∃ d₁ : ℕ, (k₁ - (r : ℤ)) - (d₁ : ℤ) = m :=
      ⟨((k₁ - (r : ℤ)) - m).toNat, by have hle : m ≤ k₁ - (r : ℤ) := min_le_left _ _; omega⟩
    have hm2 : ∃ d₂ : ℕ, (k₂ - (r : ℤ)) - (d₂ : ℤ) = m :=
      ⟨((k₂ - (r : ℤ)) - m).toNat, by have hle : m ≤ k₂ - (r : ℤ) := min_le_right _ _; omega⟩
    obtain ⟨d₁, hd₁⟩ := hm1
    obtain ⟨d₂, hd₂⟩ := hm2
    have h1m : infShiftGraph.Reachable (k₁ - (r : ℤ), 0) (m, 0) := by
      simpa [hd₁] using reachable_infShiftGraph_zero_sub (k₁ - (r : ℤ)) d₁
    have h2m : infShiftGraph.Reachable (k₂ - (r : ℤ), 0) (m, 0) := by
      simpa [hd₂] using reachable_infShiftGraph_zero_sub (k₂ - (r : ℤ)) d₂
    exact (h1.trans h1m).trans (h2.trans h2m).symm

/-- `PaperLib.SimpleGraph.infShiftGraph` is acyclic. -/
theorem isAcyclic_infShiftGraph : infShiftGraph.IsAcyclic := by
  classical
  intro v c hc
  let S : Finset (ℤ × ℕ) := c.support.toFinset
  have hS : S.Nonempty := ⟨v, List.mem_toFinset.mpr c.start_mem_support⟩
  obtain ⟨u, huS, humax⟩ := Finset.exists_max_image S Prod.fst hS
  have hu_supp : u ∈ c.support := List.mem_toFinset.mp huS
  let c' := c.rotate u hu_supp
  have hc' : c'.IsCycle := hc.rotate hu_supp
  have hsnd_adj : infShiftGraph.Adj u c'.snd := c'.adj_snd hc'.not_nil
  have hpen_adj : infShiftGraph.Adj u c'.penultimate :=
    (c'.adj_penultimate hc'.not_nil).symm
  have hsnd_mem : c'.snd ∈ c.support :=
    (c.mem_support_rotate_iff u hu_supp).mp (c'.getVert_mem_support 1)
  have hpen_mem : c'.penultimate ∈ c.support :=
    (c.mem_support_rotate_iff u hu_supp).mp (c'.getVert_mem_support (c'.length - 1))
  have hsnd_le : c'.snd.1 ≤ u.1 := humax c'.snd (List.mem_toFinset.mpr hsnd_mem)
  have hpen_le : c'.penultimate.1 ≤ u.1 :=
    humax c'.penultimate (List.mem_toFinset.mpr hpen_mem)
  have heq_parent : ∀ w : ℤ × ℕ, infShiftGraph.Adj u w → w.1 ≤ u.1 → w = (u.1 - 1, u.2 / 2) := by
    intro w hadj hwle
    rcases hadj with ⟨h1, _⟩ | ⟨h1, h2⟩
    · omega
    · ext
      · omega
      · rcases h2 with h2 | h2 <;> omega
  exact hc'.snd_ne_penultimate
    ((heq_parent c'.snd hsnd_adj hsnd_le).trans (heq_parent c'.penultimate hpen_adj hpen_le).symm)

/-- `PaperLib.SimpleGraph.infShiftGraph` is an infinite 3-regular tree. -/
theorem isTree_infShiftGraph : infShiftGraph.IsTree where
  connected := connected_infShiftGraph
  isAcyclic := isAcyclic_infShiftGraph

/-- The 3-periodic shifting coloring `u_t(k, n) = (k + t) mod 3` on `ℤ × ℕ`. -/
@[expose] def infShiftCycle (t : Fin 3) (v : ℤ × ℕ) : Fin 3 :=
  ⟨Int.natMod (v.1 + (t.1 : ℤ)) 3, Int.natMod_lt (by decide)⟩

private lemma natMod_three_eq {a b : ℤ} (h : a % 3 = b % 3) :
    Int.natMod a 3 = Int.natMod b 3 := by
  simp [Int.natMod, h]

private lemma mod_three_eq_of_natMod_eq {a b : ℤ} (h : Int.natMod a 3 = Int.natMod b 3) :
    a % 3 = b % 3 := by
  have ha : 0 ≤ a % 3 := Int.emod_nonneg a (by decide)
  have hb : 0 ≤ b % 3 := Int.emod_nonneg b (by decide)
  have hto : ((a % 3).toNat : ℤ) = ((b % 3).toNat : ℤ) := congrArg Nat.cast h
  rwa [Int.toNat_of_nonneg ha, Int.toNat_of_nonneg hb] at hto

/-- `PaperLib.SimpleGraph.infShiftCycle` is a strict best-response 3-cycle on the infinite
locally finite graph `PaperLib.SimpleGraph.infShiftGraph`. -/
theorem isStrictBestResponseCycle_infShiftGraph :
    IsStrictBestResponseCycle infShiftGraph 3 infShiftCycle := by
  refine ⟨by decide, ?_, ?_⟩
  · intro t₁ t₂ h
    have h0 := congrFun h (0, 0)
    fin_cases t₁ <;> fin_cases t₂
    all_goals first | rfl | exact absurd h0 (by decide)
  · intro t v
    let c_next : Fin 3 := infShiftCycle ⟨(t.1 + 1) % 3, Nat.mod_lt _ (by omega)⟩ v
    let w₁ : ℤ × ℕ := (v.1 + 1, 2 * v.2)
    let w₂ : ℤ × ℕ := (v.1 + 1, 2 * v.2 + 1)
    let w₃ : ℤ × ℕ := (v.1 - 1, v.2 / 2)
    have hw₁_col : infShiftCycle t w₁ = c_next := by
      ext; simp only [infShiftCycle, w₁, c_next]; apply natMod_three_eq; fin_cases t <;> omega
    have hw₂_col : infShiftCycle t w₂ = c_next := by
      ext; simp only [infShiftCycle, w₂, c_next]; apply natMod_three_eq; fin_cases t <;> omega
    have hw₃_col : infShiftCycle t w₃ ≠ c_next := by
      intro h
      have hval := congrArg Fin.val h
      simp only [infShiftCycle, w₃, c_next] at hval
      have hmod := mod_three_eq_of_natMod_eq hval
      fin_cases t <;> omega
    have hw₁₂ : w₁ ≠ w₂ := by
      intro h
      have h2 : 2 * v.2 = 2 * v.2 + 1 := congrArg Prod.snd h
      omega
    have hpay_next : coordPayoff infShiftGraph (infShiftCycle t) v c_next = 2 := by
      rw [coordPayoff_def, neighborFinset_infShiftGraph]
      have hfilt :
          ({w₁, w₂, w₃} : Finset (ℤ × ℕ)).filter (fun w ↦ infShiftCycle t w = c_next) =
            {w₁, w₂} := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, hcol⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd hcol hw₃_col
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, hw₁_col⟩
          · exact ⟨Or.inr (Or.inl rfl), hw₂_col⟩
      change #(({w₁, w₂, w₃} : Finset (ℤ × ℕ)).filter (fun w ↦ infShiftCycle t w = c_next)) = 2
      rw [hfilt, Finset.card_pair hw₁₂]
    have hpay_other : ∀ c : Fin 3, c ≠ c_next →
        coordPayoff infShiftGraph (infShiftCycle t) v c ≤ 1 := by
      intro c hc
      rw [coordPayoff_def, neighborFinset_infShiftGraph]
      have hsub :
          (({w₁, w₂, w₃} : Finset (ℤ × ℕ)).filter (fun w ↦ infShiftCycle t w = c)) ⊆ {w₃} := by
        intro w hw
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hw ⊢
        rcases hw with ⟨rfl | rfl | rfl, hcol⟩
        · exact absurd (hw₁_col.symm.trans hcol) hc.symm
        · exact absurd (hw₂_col.symm.trans hcol) hc.symm
        · rfl
      calc #(({w₁, w₂, w₃} : Finset (ℤ × ℕ)).filter (fun w ↦ infShiftCycle t w = c))
          ≤ #({w₃} : Finset (ℤ × ℕ)) := Finset.card_le_card hsub
        _ = 1 := Finset.card_singleton w₃
    ext c
    simp only [mem_bestResponseSet_iff, Set.mem_singleton_iff]
    constructor
    · intro hbr
      by_contra hc
      have hle1 := hpay_other c hc
      have hge2 := hbr c_next
      rw [hpay_next] at hge2
      omega
    · rintro rfl c'
      by_cases hc' : c' = c_next
      · subst hc'
        exact le_rfl
      · rw [hpay_next]
        exact (hpay_other c' hc').trans (by omega)

end GolesOlivosCycles

end PaperLib.SimpleGraph
