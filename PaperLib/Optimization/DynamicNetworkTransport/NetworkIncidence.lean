module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import TauCeti.Analysis.Convex.StdSimplex
public import TauCeti.Combinatorics.Network.Excess

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Discrete-Time Network Incidence Calculus and Trajectory Operators

Foundational graph incidence, simplex density, and discrete-time block difference/divergence
infrastructure for dynamic optimal transport on finite directed networks:

1. **Graph incidence, divergence, and arrow assignments**:
   `Optimization.DirectedArrow`, `Optimization.toNetworkAssignment`,
   `Optimization.ofNetworkAssignment`, `Optimization.networkAssignmentEquiv`,
   `Optimization.networkGradient`, `Optimization.networkDivergence`,
   `Optimization.networkDivergence_eq_excessAt` (bridging to `TauCeti.excessAt`),
   `Optimization.dotProduct_networkDivergence`, `Optimization.sum_networkDivergence_eq_zero`, and
   `Optimization.underlyingSimpleGraph`.
2. **Vertex probability simplex and midpoint edge density**:
   `Optimization.networkSimplex` bridged to `Convexity.StdSimplex`
   (`Optimization.mem_networkSimplex_iff_mem_stdSimplex`), convexity, closedness, compactness,
   coordinate bounds, `Optimization.sum_add_networkDivergence_eq_one`, and
   `Optimization.midpointEdgeDensity` with `[0, 1]` bounds on `networkSimplex V`.
3. **Discrete-time trajectory and block operators**:
   `Optimization.fullDensityTrajectory`, `Optimization.timeStepDiff`,
   `Optimization.timeStepDiffLinear`, `Optimization.timeStepDiffOffset`,
   `Optimization.timeStepDiff_eq_linear_add`, `Optimization.blockDivergence`,
   `Optimization.timeStepDiffAdjoint`, `Optimization.sum_dotProduct_timeStepDiffLinear`,
   `Optimization.timeStepDiffAdjoint_timeStepDiffLinear_apply`,
   `Optimization.sum_dotProduct_timeStepDiffLinear_pos`, and
   `Optimization.sum_fullDensityTrajectory_eq_one_of_continuity`.
4. **Bidirectional three-vertex path graph witnesses**:
   `Optimization.path3Tail`, `Optimization.path3Head`,
   `Optimization.connected_underlyingSimpleGraph_path3`,
   `Optimization.not_adj_zero_two_underlyingSimpleGraph_path3`,
   `Optimization.networkDivergence_path3_apply`, and `Optimization.path3Flux_continuity`.

## Main declarations

- `Optimization.DirectedArrow`, `Optimization.toNetworkAssignment`,
  `Optimization.ofNetworkAssignment`, `Optimization.networkAssignmentEquiv`.
- `Optimization.networkGradient`, `Optimization.networkDivergence`,
  `Optimization.networkDivergence_eq_excessAt`, `Optimization.dotProduct_networkDivergence`,
  `Optimization.sum_networkDivergence_eq_zero`, `Optimization.underlyingSimpleGraph`.
- `Optimization.networkSimplex`, `Optimization.mem_networkSimplex_iff_mem_stdSimplex`,
  `Optimization.convex_networkSimplex`, `Optimization.isClosed_networkSimplex`,
  `Optimization.isCompact_networkSimplex`, `Optimization.nonneg_of_mem_networkSimplex`,
  `Optimization.apply_le_one_of_mem_networkSimplex`,
  `Optimization.sum_add_networkDivergence_eq_one`.
- `Optimization.midpointEdgeDensity`, `Optimization.midpointEdgeDensity_nonneg`,
  `Optimization.midpointEdgeDensity_le_one`.
- `Optimization.fullDensityTrajectory`, `Optimization.timeStepDiff`,
  `Optimization.timeStepDiffLinear`, `Optimization.timeStepDiffOffset`,
  `Optimization.timeStepDiff_eq_linear_add`, `Optimization.blockDivergence`,
  `Optimization.timeStepDiffAdjoint`, `Optimization.sum_dotProduct_timeStepDiffLinear`,
  `Optimization.timeStepDiffAdjoint_timeStepDiffLinear_apply`,
  `Optimization.sum_dotProduct_timeStepDiffLinear_pos`,
  `Optimization.sum_fullDensityTrajectory_eq_one_of_continuity`.
- `Optimization.path3Tail`, `Optimization.path3Head`,
  `Optimization.connected_underlyingSimpleGraph_path3`, `Optimization.path3Flux_continuity`.
-/

@[expose] public section

open Finset

namespace Optimization

/-! ### 1. Graph Incidence, Divergence, and Arrow Assignments -/

section GraphIncidence

/-- Directed edges in `E` with tail `v` and head `w`. -/
abbrev DirectedArrow {V E : Type*} (tail head : E → V) (v w : V) : Type _ :=
  {e : E // tail e = v ∧ head e = w}

/-- Definitional unfolding of `Optimization.DirectedArrow`. -/
theorem directedArrow_def {V E : Type*} (tail head : E → V) (v w : V) :
    DirectedArrow tail head v w = {e : E // tail e = v ∧ head e = w} := rfl

/-- View an edge vector `m : E → ℝ` as a `TauCeti.Assignment` on `DirectedArrow tail head`. -/
def toNetworkAssignment {V E : Type*} (tail head : E → V) (m : E → ℝ) :
    TauCeti.Assignment (DirectedArrow tail head) ℝ :=
  fun _ _ e ↦ m e.1

/-- Definitional unfolding of `Optimization.toNetworkAssignment`. -/
theorem toNetworkAssignment_def {V E : Type*} (tail head : E → V) (m : E → ℝ) :
    toNetworkAssignment tail head m = fun _ _ e ↦ m e.1 := rfl

/-- Pointwise evaluation of `Optimization.toNetworkAssignment`. -/
@[simp, grind =]
theorem toNetworkAssignment_apply {V E : Type*} (tail head : E → V) (m : E → ℝ)
    {v w : V} (e : DirectedArrow tail head v w) :
    toNetworkAssignment tail head m e = m e.1 := rfl

/-- Recover an edge vector `E → ℝ` from a `TauCeti.Assignment` on `DirectedArrow tail head`. -/
def ofNetworkAssignment {V E : Type*} (tail head : E → V)
    (f : TauCeti.Assignment (DirectedArrow tail head) ℝ) : E → ℝ :=
  fun e ↦ f ⟨e, rfl, rfl⟩

/-- Definitional unfolding of `Optimization.ofNetworkAssignment`. -/
theorem ofNetworkAssignment_def {V E : Type*} (tail head : E → V)
    (f : TauCeti.Assignment (DirectedArrow tail head) ℝ) :
    ofNetworkAssignment tail head f = fun e ↦ f ⟨e, rfl, rfl⟩ := rfl

/-- Pointwise evaluation of `Optimization.ofNetworkAssignment`. -/
@[simp, grind =]
theorem ofNetworkAssignment_apply {V E : Type*} (tail head : E → V)
    (f : TauCeti.Assignment (DirectedArrow tail head) ℝ) (e : E) :
    ofNetworkAssignment tail head f e = f ⟨e, rfl, rfl⟩ := rfl

/-- Left-inverse identity between `ofNetworkAssignment` and `toNetworkAssignment`. -/
@[simp]
theorem ofNetworkAssignment_toNetworkAssignment {V E : Type*} (tail head : E → V)
    (m : E → ℝ) :
    ofNetworkAssignment tail head (toNetworkAssignment tail head m) = m := by
  ext e; rfl

/-- Right-inverse identity between `toNetworkAssignment` and `ofNetworkAssignment`. -/
@[simp]
theorem toNetworkAssignment_ofNetworkAssignment {V E : Type*} (tail head : E → V)
    (f : TauCeti.Assignment (DirectedArrow tail head) ℝ) :
    toNetworkAssignment tail head (ofNetworkAssignment tail head f) = f := by
  funext v w ⟨e, hv, hw⟩
  subst hv hw
  rfl

/-- Canonical equivalence between edge vectors `E → ℝ` and `TauCeti.Assignment`s on
`DirectedArrow tail head`. -/
def networkAssignmentEquiv {V E : Type*} (tail head : E → V) :
    (E → ℝ) ≃ TauCeti.Assignment (DirectedArrow tail head) ℝ where
  toFun := toNetworkAssignment tail head
  invFun := ofNetworkAssignment tail head
  left_inv := ofNetworkAssignment_toNetworkAssignment tail head
  right_inv := toNetworkAssignment_ofNetworkAssignment tail head

/-- Definitional unfolding of `Optimization.networkAssignmentEquiv`. -/
theorem networkAssignmentEquiv_def {V E : Type*} (tail head : E → V) :
    networkAssignmentEquiv tail head =
      { toFun := toNetworkAssignment tail head
        invFun := ofNetworkAssignment tail head
        left_inv := ofNetworkAssignment_toNetworkAssignment tail head
        right_inv := toNetworkAssignment_ofNetworkAssignment tail head } := rfl

/-- Forward application of `Optimization.networkAssignmentEquiv`. -/
@[simp, grind =]
theorem networkAssignmentEquiv_apply {V E : Type*} (tail head : E → V) (m : E → ℝ) :
    networkAssignmentEquiv tail head m = toNetworkAssignment tail head m := rfl

/-- Inverse application of `Optimization.networkAssignmentEquiv`. -/
@[simp, grind =]
theorem networkAssignmentEquiv_symm_apply {V E : Type*} (tail head : E → V)
    (f : TauCeti.Assignment (DirectedArrow tail head) ℝ) :
    (networkAssignmentEquiv tail head).symm f = ofNetworkAssignment tail head f := rfl

/-- Discrete network gradient `(∇x)_e = x(\mathrm{head}(e)) - x(\mathrm{tail}(e))`
mapping vertex potentials `x : V → ℝ` to edge differences `E → ℝ`. -/
def networkGradient {V E : Type*} (tail head : E → V) : (V → ℝ) →ₗ[ℝ] (E → ℝ) where
  toFun x e := x (head e) - x (tail e)
  map_add' x y := by ext e; simp; ring
  map_smul' c x := by ext e; simp; ring

/-- Definitional unfolding of `Optimization.networkGradient`. -/
theorem networkGradient_def {V E : Type*} (tail head : E → V) :
    networkGradient tail head =
      { toFun := fun x e ↦ x (head e) - x (tail e)
        map_add' := fun x y ↦ by ext e; simp; ring
        map_smul' := fun c x ↦ by ext e; simp; ring } := rfl

/-- Pointwise evaluation of `Optimization.networkGradient`. -/
@[simp, grind =]
theorem networkGradient_apply {V E : Type*} (tail head : E → V) (x : V → ℝ) (e : E) :
    networkGradient tail head x e = x (head e) - x (tail e) := rfl

/-- Discrete network divergence
`(∇·m)_v = \sum_{e : \mathrm{head}(e) = v} m_e - \sum_{e : \mathrm{tail}(e) = v} m_e`
measuring net inflow minus outflow at each vertex `v`. -/
def networkDivergence {V E : Type*} [Fintype E] [DecidableEq V] (tail head : E → V) :
    (E → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun m v := (∑ e with head e = v, m e) - (∑ e with tail e = v, m e)
  map_add' m₁ m₂ := by
    ext v; simp only [Pi.add_apply, Finset.sum_add_distrib]; ring
  map_smul' c m := by
    ext v; simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, RingHom.id_apply]; ring

/-- Definitional unfolding of `Optimization.networkDivergence`. -/
theorem networkDivergence_def {V E : Type*} [Fintype E] [DecidableEq V] (tail head : E → V) :
    networkDivergence tail head =
      { toFun := fun m v ↦ (∑ e with head e = v, m e) - (∑ e with tail e = v, m e)
        map_add' := fun m₁ m₂ ↦ by
          ext v; simp only [Pi.add_apply, Finset.sum_add_distrib]; ring
        map_smul' := fun c m ↦ by
          ext v; simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, RingHom.id_apply]; ring }
    := rfl

/-- Pointwise evaluation of `Optimization.networkDivergence`. -/
@[simp, grind =]
theorem networkDivergence_apply {V E : Type*} [Fintype E] [DecidableEq V]
    (tail head : E → V) (m : E → ℝ) (v : V) :
    networkDivergence tail head m v =
      (∑ e with head e = v, m e) - (∑ e with tail e = v, m e) := rfl

private lemma sum_directedArrow_right {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (f g : E → V) (m : E → ℝ) (v : V) :
    (∑ w : V, ∑ e : {e : E // f e = w ∧ g e = v}, m e.1) = ∑ e with g e = v, m e := by
  have hsub (w : V) :
      (∑ e : {e : E // f e = w ∧ g e = v}, m e.1) =
        ∑ e : E, if f e = w ∧ g e = v then m e else 0 := by
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype (Finset.univ.filter fun e : E ↦ f e = w ∧ g e = v)
      (fun _ ↦ by simp) m).symm
  simp_rw [hsub]
  rw [Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Finset.sum_eq_single (f e)]
  · split_ifs <;> simp_all
  · intro w _ hw; simp [hw.symm]
  · intro hmem; exact absurd (Finset.mem_univ (f e)) hmem

/-- `Optimization.networkDivergence` agrees pointwise with `TauCeti.excessAt` on the induced
`DirectedArrow` network assignment. -/
theorem networkDivergence_eq_excessAt {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (m : E → ℝ) (v : V) :
    networkDivergence tail head m v =
      TauCeti.excessAt (toNetworkAssignment tail head m) v := by
  rw [networkDivergence_apply, TauCeti.excessAt_def]
  simp only [toNetworkAssignment_apply]
  have hin := sum_directedArrow_right tail head m v
  have hout : (∑ w : V, ∑ e : DirectedArrow tail head v w, m e.1) =
      ∑ e with tail e = v, m e := by
    have heq (w : V) :
        (∑ e : DirectedArrow tail head v w, m e.1) =
          ∑ e : {e : E // head e = w ∧ tail e = v}, m e.1 :=
      Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ ↦ and_comm) _ _ fun _ ↦ rfl
    simp_rw [heq]
    exact sum_directedArrow_right head tail m v
  rw [hin, hout]

/-- Discrete integration by parts: `networkDivergence tail head` is the transpose adjoint of
`networkGradient tail head` under `Matrix.dotProduct`. -/
theorem dotProduct_networkDivergence {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (m : E → ℝ) (x : V → ℝ) :
    dotProduct (networkDivergence tail head m) x =
      dotProduct m (networkGradient tail head x) := by
  simp only [dotProduct, networkDivergence_apply, networkGradient_apply, sub_mul, mul_sub,
    Finset.sum_sub_distrib, Finset.sum_filter, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  conv_lhs => rhs; rw [Finset.sum_comm]
  simp [eq_comm]

/-- Global mass conservation: the vertex sum of `networkDivergence tail head m` vanishes
identically for every edge flux `m : E → ℝ`. -/
theorem sum_networkDivergence_eq_zero {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (m : E → ℝ) :
    ∑ v : V, networkDivergence tail head m v = 0 := by
  have h := dotProduct_networkDivergence tail head m (fun _ ↦ (1 : ℝ))
  simp only [dotProduct, mul_one, networkGradient_apply, sub_self, mul_zero,
    Finset.sum_const_zero] at h
  exact h

/-- Underlying undirected loopless simple graph on `V` induced by directed edges
`(tail, head)`. -/
def underlyingSimpleGraph {V E : Type*} (tail head : E → V) : SimpleGraph V where
  Adj v w := v ≠ w ∧ ∃ e, (tail e = v ∧ head e = w) ∨ (tail e = w ∧ head e = v)
  symm := ⟨fun _ _ ⟨hne, e, h⟩ ↦ ⟨hne.symm, e, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional unfolding of `Optimization.underlyingSimpleGraph`. -/
theorem underlyingSimpleGraph_def {V E : Type*} (tail head : E → V) :
    underlyingSimpleGraph tail head =
      { Adj := fun v w ↦ v ≠ w ∧ ∃ e, (tail e = v ∧ head e = w) ∨ (tail e = w ∧ head e = v)
        symm := ⟨fun _ _ ⟨hne, e, h⟩ ↦ ⟨hne.symm, e, h.symm⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ } := rfl

/-- Adjacency characterization in `Optimization.underlyingSimpleGraph`. -/
@[simp, grind =]
theorem underlyingSimpleGraph_adj {V E : Type*} (tail head : E → V) (v w : V) :
    (underlyingSimpleGraph tail head).Adj v w ↔
      v ≠ w ∧ ∃ e, (tail e = v ∧ head e = w) ∨ (tail e = w ∧ head e = v) := Iff.rfl

end GraphIncidence

/-! ### 2. Vertex Probability Simplex and Midpoint Edge Density -/

section SimplexAndMidpoint

/-- Standard probability simplex `{ρ : V → ℝ | (∀ v, 0 ≤ ρ v) ∧ ∑ v, ρ v = 1}` on a finite
vertex type `V`. -/
def networkSimplex (V : Type*) [Fintype V] : Set (V → ℝ) :=
  {ρ | (∀ v, 0 ≤ ρ v) ∧ ∑ v, ρ v = 1}

/-- Definitional unfolding of `Optimization.networkSimplex`. -/
theorem networkSimplex_def (V : Type*) [Fintype V] :
    networkSimplex V = {ρ | (∀ v, 0 ≤ ρ v) ∧ ∑ v, ρ v = 1} := rfl

/-- Membership characterization for `Optimization.networkSimplex`. -/
@[simp, grind =]
theorem mem_networkSimplex_iff {V : Type*} [Fintype V] {ρ : V → ℝ} :
    ρ ∈ networkSimplex V ↔ (∀ v, 0 ≤ ρ v) ∧ ∑ v, ρ v = 1 := Iff.rfl

/-- Bridge between `Optimization.networkSimplex V` and the weight range of
`Convexity.StdSimplex ℝ V`. -/
theorem mem_networkSimplex_iff_mem_stdSimplex {V : Type*} [Fintype V] {ρ : V → ℝ} :
    ρ ∈ networkSimplex V ↔ ρ ∈ Set.range (fun t : Convexity.StdSimplex ℝ V ↦ ⇑t.weights) := by
  rw [Convexity.StdSimplex.mem_range_toFun_comp_weights_iff, mem_networkSimplex_iff]

private lemma networkSimplex_eq_range_weights (V : Type*) [Fintype V] :
    networkSimplex V = Set.range (fun t : Convexity.StdSimplex ℝ V ↦ ⇑t.weights) := by
  ext ρ; exact mem_networkSimplex_iff_mem_stdSimplex

/-- The vertex probability simplex `Optimization.networkSimplex V` is convex over `ℝ`. -/
theorem convex_networkSimplex (V : Type*) [Fintype V] : Convex ℝ (networkSimplex V) := by
  rw [networkSimplex_eq_range_weights]
  exact Convexity.StdSimplex.convex_range_toFun_comp_weights ℝ V

/-- The vertex probability simplex `Optimization.networkSimplex V` is compact in `V → ℝ`. -/
theorem isCompact_networkSimplex (V : Type*) [Fintype V] : IsCompact (networkSimplex V) := by
  rw [networkSimplex_eq_range_weights]
  exact isCompact_range (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ V).continuous

/-- The vertex probability simplex `Optimization.networkSimplex V` is closed in `V → ℝ`. -/
theorem isClosed_networkSimplex (V : Type*) [Fintype V] : IsClosed (networkSimplex V) :=
  (isCompact_networkSimplex V).isClosed

/-- Every coordinate of a distribution in `Optimization.networkSimplex V` is nonnegative. -/
theorem nonneg_of_mem_networkSimplex {V : Type*} [Fintype V] {ρ : V → ℝ}
    (hρ : ρ ∈ networkSimplex V) (v : V) : 0 ≤ ρ v :=
  (mem_networkSimplex_iff.1 hρ).1 v

/-- Every coordinate of a distribution in `Optimization.networkSimplex V` is at most `1`. -/
theorem apply_le_one_of_mem_networkSimplex {V : Type*} [Fintype V] {ρ : V → ℝ}
    (hρ : ρ ∈ networkSimplex V) (v : V) : ρ v ≤ 1 := by
  calc
    ρ v ≤ ∑ w : V, ρ w :=
      Finset.single_le_sum (fun w _ ↦ nonneg_of_mem_networkSimplex hρ w) (Finset.mem_univ v)
    _ = 1 := (mem_networkSimplex_iff.1 hρ).2

/-- Adding a network divergence `networkDivergence tail head m` to a probability distribution
`ρ ∈ networkSimplex V` preserves unit total mass. -/
theorem sum_add_networkDivergence_eq_one {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) {ρ : V → ℝ} (hρ : ρ ∈ networkSimplex V) (m : E → ℝ) :
    ∑ v : V, (ρ + networkDivergence tail head m) v = 1 := by
  simp only [Pi.add_apply, Finset.sum_add_distrib, (mem_networkSimplex_iff.1 hρ).2,
    sum_networkDivergence_eq_zero, add_zero]

/-- Arithmetic midpoint edge density `(ρ(\mathrm{tail}(e)) + ρ(\mathrm{head}(e))) / 2`
associated with vertex density `ρ : V → ℝ`. -/
noncomputable def midpointEdgeDensity {V E : Type*} (tail head : E → V) (ρ : V → ℝ) (e : E) : ℝ :=
  (ρ (tail e) + ρ (head e)) / 2

/-- Definitional unfolding of `Optimization.midpointEdgeDensity`. -/
theorem midpointEdgeDensity_def {V E : Type*} (tail head : E → V) (ρ : V → ℝ) :
    midpointEdgeDensity tail head ρ = fun e ↦ (ρ (tail e) + ρ (head e)) / 2 := rfl

/-- Pointwise evaluation of `Optimization.midpointEdgeDensity`. -/
@[simp, grind =]
theorem midpointEdgeDensity_apply {V E : Type*} (tail head : E → V) (ρ : V → ℝ) (e : E) :
    midpointEdgeDensity tail head ρ e = (ρ (tail e) + ρ (head e)) / 2 := rfl

/-- Midpoint edge density is nonnegative whenever `ρ ∈ Optimization.networkSimplex V`. -/
theorem midpointEdgeDensity_nonneg {V E : Type*} [Fintype V] (tail head : E → V)
    {ρ : V → ℝ} (hρ : ρ ∈ networkSimplex V) (e : E) :
    0 ≤ midpointEdgeDensity tail head ρ e := by
  rw [midpointEdgeDensity_apply]
  linarith [nonneg_of_mem_networkSimplex hρ (tail e), nonneg_of_mem_networkSimplex hρ (head e)]

/-- Midpoint edge density is at most `1` whenever `ρ ∈ Optimization.networkSimplex V`. -/
theorem midpointEdgeDensity_le_one {V E : Type*} [Fintype V] (tail head : E → V)
    {ρ : V → ℝ} (hρ : ρ ∈ networkSimplex V) (e : E) :
    midpointEdgeDensity tail head ρ e ≤ 1 := by
  rw [midpointEdgeDensity_apply]
  linarith [apply_le_one_of_mem_networkSimplex hρ (tail e),
    apply_le_one_of_mem_networkSimplex hρ (head e)]

end SimplexAndMidpoint

/-! ### 3. Discrete-Time Trajectory and Block Operators -/

section TrajectoryOperators

/-- Discrete-time vertex density trajectory of length `k + 1` interpolating fixed initial
density `ρ₀` at `0`, terminal density `ρK` at `k` (for `k ≠ 0`), and interior states
`ρ : Fin (k - 1) → V → ℝ` at intermediate indices `j + 1`. -/
def fullDensityTrajectory {V : Type*} (k : ℕ) (ρ₀ ρK : V → ℝ)
    (ρ : Fin (k - 1) → V → ℝ) : Fin (k + 1) → V → ℝ :=
  fun i ↦
    if _ : i.1 = 0 then ρ₀
    else if _ : i.1 = k then ρK
    else ρ ⟨i.1 - 1, by omega⟩

/-- Definitional unfolding of `Optimization.fullDensityTrajectory`. -/
theorem fullDensityTrajectory_def {V : Type*} (k : ℕ) (ρ₀ ρK : V → ℝ)
    (ρ : Fin (k - 1) → V → ℝ) :
    fullDensityTrajectory k ρ₀ ρK ρ = fun i ↦
      if _ : i.1 = 0 then ρ₀
      else if _ : i.1 = k then ρK
      else ρ ⟨i.1 - 1, by omega⟩ := rfl

/-- Initial-time evaluation (`i = 0`) of `Optimization.fullDensityTrajectory`. -/
@[simp, grind =]
theorem fullDensityTrajectory_zero {V : Type*} (k : ℕ) (ρ₀ ρK : V → ℝ)
    (ρ : Fin (k - 1) → V → ℝ) :
    fullDensityTrajectory k ρ₀ ρK ρ 0 = ρ₀ := by
  simp [fullDensityTrajectory]

/-- Terminal-time evaluation (`i = Fin.last k`) of `Optimization.fullDensityTrajectory`
for `k ≠ 0`. -/
@[simp, grind =]
theorem fullDensityTrajectory_last {V : Type*} (k : ℕ) [NeZero k] (ρ₀ ρK : V → ℝ)
    (ρ : Fin (k - 1) → V → ℝ) :
    fullDensityTrajectory k ρ₀ ρK ρ (Fin.last k) = ρK := by
  simp [fullDensityTrajectory, NeZero.ne k]

/-- Intermediate-step evaluation (`i = j + 1`) of `Optimization.fullDensityTrajectory`. -/
@[simp, grind =]
theorem fullDensityTrajectory_succ_cast {V : Type*} (k : ℕ) (ρ₀ ρK : V → ℝ)
    (ρ : Fin (k - 1) → V → ℝ) (j : Fin (k - 1)) :
    fullDensityTrajectory k ρ₀ ρK ρ ⟨j.1 + 1, by omega⟩ = ρ j := by
  have hj2 : j.1 + 1 ≠ k := by omega
  simp [fullDensityTrajectory, hj2]

/-- Intermediate-step evaluation via `Fin.succ` and `Fin.castSucc` for `k = n + 2`. -/
theorem fullDensityTrajectory_castSucc_succ {V : Type*} (n : ℕ) (ρ₀ ρK : V → ℝ)
    (ρ : Fin (n + 1) → V → ℝ) (j : Fin (n + 1)) :
    fullDensityTrajectory (n + 2) ρ₀ ρK ρ j.succ.castSucc = ρ j :=
  fullDensityTrajectory_succ_cast (n + 2) ρ₀ ρK ρ j

/-- If the endpoints `ρ₀, ρK` and all interior states `ρ j` belong to `networkSimplex V`, then
every time slice of `fullDensityTrajectory k ρ₀ ρK ρ` belongs to `networkSimplex V`. -/
theorem fullDensityTrajectory_mem_networkSimplex {V : Type*} [Fintype V] (k : ℕ)
    {ρ₀ ρK : V → ℝ} (h₀ : ρ₀ ∈ networkSimplex V) (hK : ρK ∈ networkSimplex V)
    {ρ : Fin (k - 1) → V → ℝ} (hρ : ∀ j, ρ j ∈ networkSimplex V) (i : Fin (k + 1)) :
    fullDensityTrajectory k ρ₀ ρK ρ i ∈ networkSimplex V := by
  rw [fullDensityTrajectory_def]; dsimp only
  split_ifs <;> simp [*]

/-- Forward discrete time-step difference
`(Δ_t ρ)_i = \widetilde{ρ}_{i + 1} - \widetilde{ρ}_i` across `k` steps. -/
def timeStepDiff {V : Type*} (k : ℕ) (ρ₀ ρK : V → ℝ)
    (ρ : Fin (k - 1) → V → ℝ) : Fin k → V → ℝ :=
  fun i ↦ fullDensityTrajectory k ρ₀ ρK ρ i.succ - fullDensityTrajectory k ρ₀ ρK ρ i.castSucc

/-- Definitional unfolding of `Optimization.timeStepDiff`. -/
theorem timeStepDiff_def {V : Type*} (k : ℕ) (ρ₀ ρK : V → ℝ)
    (ρ : Fin (k - 1) → V → ℝ) :
    timeStepDiff k ρ₀ ρK ρ = fun i ↦
      fullDensityTrajectory k ρ₀ ρK ρ i.succ - fullDensityTrajectory k ρ₀ ρK ρ i.castSucc := rfl

/-- Pointwise evaluation of `Optimization.timeStepDiff`. -/
@[simp, grind =]
theorem timeStepDiff_apply {V : Type*} (k : ℕ) (ρ₀ ρK : V → ℝ)
    (ρ : Fin (k - 1) → V → ℝ) (i : Fin k) :
    timeStepDiff k ρ₀ ρK ρ i =
      fullDensityTrajectory k ρ₀ ρK ρ i.succ - fullDensityTrajectory k ρ₀ ρK ρ i.castSucc := rfl

private lemma fullDensityTrajectory_zero_endpoints_add {V : Type*} (k : ℕ)
    (ρ₁ ρ₂ : Fin (k - 1) → V → ℝ) (i : Fin (k + 1)) :
    fullDensityTrajectory k 0 0 (ρ₁ + ρ₂) i =
      fullDensityTrajectory k 0 0 ρ₁ i + fullDensityTrajectory k 0 0 ρ₂ i := by
  simp only [fullDensityTrajectory_def]; split_ifs <;> simp

private lemma fullDensityTrajectory_zero_endpoints_smul {V : Type*} (k : ℕ) (c : ℝ)
    (ρ : Fin (k - 1) → V → ℝ) (i : Fin (k + 1)) :
    fullDensityTrajectory k 0 0 (c • ρ) i = c • fullDensityTrajectory k 0 0 ρ i := by
  simp only [fullDensityTrajectory_def]; split_ifs <;> simp

/-- Linear part of `Optimization.timeStepDiff` acting on the interior trajectory `ρ` (with
homogeneous zero boundary conditions `ρ₀ = ρK = 0`). -/
def timeStepDiffLinear {V : Type*} (k : ℕ) :
    (Fin (k - 1) → V → ℝ) →ₗ[ℝ] (Fin k → V → ℝ) where
  toFun := timeStepDiff k 0 0
  map_add' ρ₁ ρ₂ := by
    ext i v
    simp only [timeStepDiff_apply, fullDensityTrajectory_zero_endpoints_add, Pi.add_apply,
      Pi.sub_apply]
    ring
  map_smul' c ρ := by
    ext i v
    simp only [timeStepDiff_apply, fullDensityTrajectory_zero_endpoints_smul, Pi.smul_apply,
      Pi.sub_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- Definitional unfolding of `Optimization.timeStepDiffLinear`. -/
theorem timeStepDiffLinear_def {V : Type*} (k : ℕ) :
    timeStepDiffLinear (V := V) k =
      { toFun := timeStepDiff k 0 0
        map_add' := fun ρ₁ ρ₂ ↦ by
          ext i v; simp only [timeStepDiff_apply, fullDensityTrajectory_zero_endpoints_add,
            Pi.add_apply, Pi.sub_apply]; ring
        map_smul' := fun c ρ ↦ by
          ext i v; simp only [timeStepDiff_apply, fullDensityTrajectory_zero_endpoints_smul,
            Pi.smul_apply, Pi.sub_apply, smul_eq_mul, RingHom.id_apply]; ring } := rfl

/-- Pointwise evaluation of `Optimization.timeStepDiffLinear`. -/
@[simp, grind =]
theorem timeStepDiffLinear_apply {V : Type*} (k : ℕ) (ρ : Fin (k - 1) → V → ℝ) (i : Fin k) :
    timeStepDiffLinear k ρ i =
      fullDensityTrajectory k 0 0 ρ i.succ - fullDensityTrajectory k 0 0 ρ i.castSucc := rfl

/-- Boundary offset of `Optimization.timeStepDiff` determined by `(ρ₀, ρK)` when `ρ = 0`. -/
def timeStepDiffOffset {V : Type*} (k : ℕ) (ρ₀ ρK : V → ℝ) : Fin k → V → ℝ :=
  timeStepDiff k ρ₀ ρK 0

/-- Definitional unfolding of `Optimization.timeStepDiffOffset`. -/
theorem timeStepDiffOffset_def {V : Type*} (k : ℕ) (ρ₀ ρK : V → ℝ) :
    timeStepDiffOffset k ρ₀ ρK = timeStepDiff k ρ₀ ρK 0 := rfl

/-- Pointwise evaluation of `Optimization.timeStepDiffOffset`. -/
@[simp, grind =]
theorem timeStepDiffOffset_apply {V : Type*} (k : ℕ) (ρ₀ ρK : V → ℝ) (i : Fin k) :
    timeStepDiffOffset k ρ₀ ρK i =
      fullDensityTrajectory k ρ₀ ρK 0 i.succ - fullDensityTrajectory k ρ₀ ρK 0 i.castSucc := rfl

/-- Exact affine decomposition of `Optimization.timeStepDiff` into its linear interior map
`timeStepDiffLinear` and boundary offset `timeStepDiffOffset`. -/
theorem timeStepDiff_eq_linear_add {V : Type*} (k : ℕ) (ρ₀ ρK : V → ℝ)
    (ρ : Fin (k - 1) → V → ℝ) :
    timeStepDiff k ρ₀ ρK ρ = timeStepDiffLinear k ρ + timeStepDiffOffset k ρ₀ ρK := by
  ext i v
  have hsplit (m : Fin (k + 1)) : fullDensityTrajectory k ρ₀ ρK ρ m v =
      fullDensityTrajectory k 0 0 ρ m v + fullDensityTrajectory k ρ₀ ρK 0 m v := by
    simp only [fullDensityTrajectory_def]; split_ifs <;> simp
  simp only [Pi.add_apply, timeStepDiff_apply, timeStepDiffLinear_apply, timeStepDiffOffset_apply,
    Pi.sub_apply, hsplit]
  ring

/-- Block-diagonal discrete divergence
`(m_0, \dots, m_{k-1}) \mapsto (\nabla \cdot m_0, \dots, \nabla \cdot m_{k-1})`
acting across `k` time steps. -/
def blockDivergence {V E : Type*} [Fintype E] [DecidableEq V] (k : ℕ) (tail head : E → V) :
    (Fin k → E → ℝ) →ₗ[ℝ] (Fin k → V → ℝ) where
  toFun m i := networkDivergence tail head (m i)
  map_add' m₁ m₂ := funext fun i ↦ (networkDivergence tail head).map_add (m₁ i) (m₂ i)
  map_smul' c m := funext fun i ↦ (networkDivergence tail head).map_smul c (m i)

/-- Definitional unfolding of `Optimization.blockDivergence`. -/
theorem blockDivergence_def {V E : Type*} [Fintype E] [DecidableEq V]
    (k : ℕ) (tail head : E → V) :
    blockDivergence k tail head =
      { toFun := fun m i ↦ networkDivergence tail head (m i)
        map_add' := fun m₁ m₂ ↦ funext fun i ↦ (networkDivergence tail head).map_add (m₁ i) (m₂ i)
        map_smul' := fun c m ↦ funext fun i ↦ (networkDivergence tail head).map_smul c (m i) } :=
  rfl

/-- Pointwise evaluation of `Optimization.blockDivergence`. -/
@[simp, grind =]
theorem blockDivergence_apply {V E : Type*} [Fintype E] [DecidableEq V]
    (k : ℕ) (tail head : E → V) (m : Fin k → E → ℝ) (i : Fin k) :
    blockDivergence k tail head m i = networkDivergence tail head (m i) := rfl

/-- Adjoint backward-difference operator `(D_k^\top y)_j = y_j - y_{j+1}` mapping
`Fin k → V → ℝ` to `Fin (k - 1) → V → ℝ`. -/
def timeStepDiffAdjoint {V : Type*} (k : ℕ) :
    (Fin k → V → ℝ) →ₗ[ℝ] (Fin (k - 1) → V → ℝ) where
  toFun y j := y ⟨j.1, by omega⟩ - y ⟨j.1 + 1, by omega⟩
  map_add' y₁ y₂ := by ext j v; simp; ring
  map_smul' c y := by ext j v; simp; ring

/-- Definitional unfolding of `Optimization.timeStepDiffAdjoint`. -/
theorem timeStepDiffAdjoint_def {V : Type*} (k : ℕ) :
    timeStepDiffAdjoint (V := V) k =
      { toFun := fun y j ↦ y ⟨j.1, by omega⟩ - y ⟨j.1 + 1, by omega⟩
        map_add' := fun y₁ y₂ ↦ by ext j v; simp; ring
        map_smul' := fun c y ↦ by ext j v; simp; ring } := rfl

/-- Pointwise evaluation of `Optimization.timeStepDiffAdjoint`. -/
@[simp, grind =]
theorem timeStepDiffAdjoint_apply {V : Type*} (k : ℕ) (y : Fin k → V → ℝ) (j : Fin (k - 1)) :
    timeStepDiffAdjoint k y j = y ⟨j.1, by omega⟩ - y ⟨j.1 + 1, by omega⟩ := rfl

/-- Exact adjoint identity between `timeStepDiffLinear k` and `timeStepDiffAdjoint k`. -/
theorem sum_dotProduct_timeStepDiffLinear {V : Type*} [Fintype V] (k : ℕ)
    (ρ : Fin (k - 1) → V → ℝ) (y : Fin k → V → ℝ) :
    ∑ i : Fin k, dotProduct (timeStepDiffLinear k ρ i) (y i) =
      ∑ j : Fin (k - 1), dotProduct (ρ j) (timeStepDiffAdjoint k y j) := by
  simp only [dotProduct]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rcases k with _ | _ | n
  · simp
  · rw [Fin.sum_univ_one, Fin.sum_univ_zero]
    have h0 : (0 : Fin 1).succ = Fin.last 1 := rfl
    have h1 : (0 : Fin 1).castSucc = 0 := rfl
    rw [timeStepDiffLinear_apply, h0, h1, fullDensityTrajectory_last, fullDensityTrajectory_zero]
    simp
  · simp only [timeStepDiffLinear_apply, timeStepDiffAdjoint_apply, Pi.sub_apply, sub_mul,
      mul_sub, Finset.sum_sub_distrib]
    have h1 : (∑ i : Fin (n + 2), fullDensityTrajectory (n + 2) 0 0 ρ i.succ v * y i v) =
        ∑ j : Fin (n + 1), ρ j v * y ⟨j.1, Nat.lt_succ_of_lt j.2⟩ v := by
      rw [Fin.sum_univ_castSucc, show (Fin.last (n + 1)).succ = Fin.last (n + 2) from rfl,
        fullDensityTrajectory_last]
      simp only [Pi.zero_apply, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show (j.castSucc.succ : Fin (n + 3)) = ⟨j.1 + 1, by omega⟩ from rfl,
        fullDensityTrajectory_succ_cast]; rfl
    have h2 : (∑ i : Fin (n + 2), fullDensityTrajectory (n + 2) 0 0 ρ i.castSucc v * y i v) =
        ∑ j : Fin (n + 1), ρ j v * y ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ v := by
      rw [Fin.sum_univ_succ, show (0 : Fin (n + 2)).castSucc = 0 from rfl,
        fullDensityTrajectory_zero]
      simp only [Pi.zero_apply, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [fullDensityTrajectory_castSucc_succ]; rfl
    rw [h1, h2]; rfl

/-- Block-tridiagonal second-difference formula for
`timeStepDiffAdjoint k ∘ₗ timeStepDiffLinear k`:
`(D_k^\top D_k ρ)_j = 2 ρ_j - \mathbf{1}_{j > 0} ρ_{j-1} - \mathbf{1}_{j+1 < k-1} ρ_{j+1}`. -/
theorem timeStepDiffAdjoint_timeStepDiffLinear_apply {V : Type*} (k : ℕ)
    (ρ : Fin (k - 1) → V → ℝ) (j : Fin (k - 1)) :
    timeStepDiffAdjoint k (timeStepDiffLinear k ρ) j =
      2 • ρ j - (if h1 : 0 < j.1 then ρ ⟨j.1 - 1, by omega⟩ else 0) -
        (if h2 : j.1 + 1 < k - 1 then ρ ⟨j.1 + 1, by omega⟩ else 0) := by
  rcases k with _ | _ | n
  · exact Fin.elim0 j
  · exact Fin.elim0 j
  · ext v
    have hj : j.1 < n + 1 := j.2
    have hcastSucc : (⟨j.1, by omega⟩ : Fin (n + 2)).succ = ⟨j.1 + 1, by omega⟩ := rfl
    have hsuccCast : (⟨j.1 + 1, by omega⟩ : Fin (n + 2)).castSucc = ⟨j.1 + 1, by omega⟩ := rfl
    have hleft :
        fullDensityTrajectory (n + 2) 0 0 ρ (⟨j.1, by omega⟩ : Fin (n + 2)).castSucc v =
          if h1 : 0 < j.1 then ρ ⟨j.1 - 1, by omega⟩ v else 0 := by
      split_ifs with h1
      · have hidx : ((⟨j.1, by omega⟩ : Fin (n + 2)).castSucc : Fin (n + 3)) =
            ⟨(⟨j.1 - 1, by omega⟩ : Fin (n + 1)).1 + 1, by omega⟩ := by ext; simp; omega
        rw [hidx, fullDensityTrajectory_succ_cast]
      · have hj0 : j.1 = 0 := by omega
        rw [show ((⟨j.1, by omega⟩ : Fin (n + 2)).castSucc : Fin (n + 3)) = 0 from by
          ext; simp [hj0], fullDensityTrajectory_zero, Pi.zero_apply]
    have hright :
        fullDensityTrajectory (n + 2) 0 0 ρ (⟨j.1 + 1, by omega⟩ : Fin (n + 2)).succ v =
          if h2 : j.1 + 1 < (n + 2) - 1 then ρ ⟨j.1 + 1, by omega⟩ v else 0 := by
      split_ifs with h2
      · have hidx : ((⟨j.1 + 1, Nat.succ_lt_succ hj⟩ : Fin (n + 2)).succ : Fin (n + 3)) =
            ⟨(⟨j.1 + 1, h2⟩ : Fin (n + 1)).1 + 1,
              Nat.succ_lt_succ (Nat.succ_lt_succ hj)⟩ := rfl
        rw [hidx, fullDensityTrajectory_succ_cast]
      · have hjn : j.1 = n := Nat.eq_of_lt_succ_of_not_lt hj (fun h ↦ h2 (Nat.succ_lt_succ h))
        rw [show ((⟨j.1 + 1, Nat.succ_lt_succ hj⟩ : Fin (n + 2)).succ : Fin (n + 3)) =
          Fin.last (n + 2) from by ext; simp [hjn], fullDensityTrajectory_last, Pi.zero_apply]
    simp only [timeStepDiffAdjoint_apply, timeStepDiffLinear_apply, Pi.sub_apply, nsmul_eq_mul,
      Nat.cast_ofNat, hcastSucc, hsuccCast, fullDensityTrajectory_succ_cast, hleft, hright]
    split_ifs <;> simp <;> ring

private lemma eq_zero_of_timeStepDiffLinear_eq_zero {V : Type*} (k : ℕ)
    {ρ : Fin (k - 1) → V → ℝ} (h : timeStepDiffLinear k ρ = 0) : ρ = 0 := by
  rcases k with _ | _ | n
  · ext j; exact Fin.elim0 j
  · ext j; exact Fin.elim0 j
  · have hstep (m : ℕ) (hm : m < n + 3) :
        fullDensityTrajectory (n + 2) 0 0 ρ ⟨m, hm⟩ = 0 := by
      induction m with
      | zero => exact fullDensityTrajectory_zero (n + 2) 0 0 ρ
      | succ m ih =>
        have hi := congrFun h ⟨m, by omega⟩
        simp only [timeStepDiffLinear_apply, Pi.zero_apply, sub_eq_zero] at hi
        rw [show (⟨m, by omega⟩ : Fin (n + 2)).succ = ⟨m + 1, hm⟩ from rfl,
          show (⟨m, by omega⟩ : Fin (n + 2)).castSucc = ⟨m, by omega⟩ from rfl] at hi
        exact hi.trans (ih (by omega))
    ext j v
    simpa only [fullDensityTrajectory_succ_cast, Pi.zero_apply] using
      congrFun (hstep (j.1 + 1) (by omega)) v

/-- Strict positive definiteness of the block discrete Laplacian: for every nonzero interior
trajectory `ρ ≠ 0`,
`∑ i, dotProduct (timeStepDiffLinear k ρ i) (timeStepDiffLinear k ρ i) > 0`. -/
theorem sum_dotProduct_timeStepDiffLinear_pos {V : Type*} [Fintype V] (k : ℕ)
    (ρ : Fin (k - 1) → V → ℝ) (hρ : ρ ≠ 0) :
    0 < ∑ i : Fin k, dotProduct (timeStepDiffLinear k ρ i) (timeStepDiffLinear k ρ i) := by
  have hnonneg :
      0 ≤ ∑ i : Fin k, dotProduct (timeStepDiffLinear k ρ i) (timeStepDiffLinear k ρ i) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun v _ ↦ mul_self_nonneg _
  refine lt_of_le_of_ne hnonneg fun heq ↦ hρ (eq_zero_of_timeStepDiffLinear_eq_zero k ?_)
  have hzero : ∀ i ∈ (Finset.univ : Finset (Fin k)),
      dotProduct (timeStepDiffLinear k ρ i) (timeStepDiffLinear k ρ i) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      Finset.sum_nonneg fun v _ ↦ mul_self_nonneg _).1 heq.symm
  ext i v
  exact mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦ mul_self_nonneg _).1
    (hzero i (Finset.mem_univ i)) v (Finset.mem_univ v))

/-- Under the discrete continuity equation `timeStepDiff k ρ₀ ρK ρ = blockDivergence k tail head m`,
unit total vertex mass at `ρ₀` is preserved across all `k + 1` time slices of
`fullDensityTrajectory k ρ₀ ρK ρ`. -/
theorem sum_fullDensityTrajectory_eq_one_of_continuity {V E : Type*}
    [Fintype V] [Fintype E] [DecidableEq V] (k : ℕ) (tail head : E → V)
    {ρ₀ ρK : V → ℝ} (hsum₀ : ∑ v : V, ρ₀ v = 1) (ρ : Fin (k - 1) → V → ℝ)
    (m : Fin k → E → ℝ) (hcont : timeStepDiff k ρ₀ ρK ρ = blockDivergence k tail head m)
    (i : Fin (k + 1)) :
    ∑ v : V, fullDensityTrajectory k ρ₀ ρK ρ i v = 1 := by
  rcases i with ⟨idx, hidx⟩
  induction idx with
  | zero => exact (fullDensityTrajectory_zero k ρ₀ ρK ρ ▸ hsum₀)
  | succ idx ih =>
    have hlt : idx < k := Nat.lt_of_succ_lt_succ hidx
    have hstep := congrFun hcont ⟨idx, hlt⟩
    change fullDensityTrajectory k ρ₀ ρK ρ ⟨idx + 1, hidx⟩ -
        fullDensityTrajectory k ρ₀ ρK ρ ⟨idx, Nat.lt_trans hlt (Nat.lt_succ_self k)⟩ =
      networkDivergence tail head (m ⟨idx, hlt⟩) at hstep
    rw [eq_add_of_sub_eq' hstep]
    simp only [Pi.add_apply, Finset.sum_add_distrib, ih (Nat.lt_trans hlt (Nat.lt_succ_self k)),
      sum_networkDivergence_eq_zero, add_zero]

end TrajectoryOperators

/-! ### 4. Concrete Witnesses on a Bidirectional Three-Vertex Path Graph -/

section Path3Witnesses

/-- Tail endpoint map for the bidirectional 3-vertex path graph on `Fin 3` with `Fin 4` directed
edges: `0 : 0 → 1`, `1 : 1 → 2`, `2 : 1 → 0`, `3 : 2 → 1`. -/
def path3Tail : Fin 4 → Fin 3 := fun e ↦ match e with | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2

/-- Head endpoint map for the bidirectional 3-vertex path graph on `Fin 3` with `Fin 4` directed
edges: `0 : 0 → 1`, `1 : 1 → 2`, `2 : 1 → 0`, `3 : 2 → 1`. -/
def path3Head : Fin 4 → Fin 3 := fun e ↦ match e with | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 1

/-- Definitional unfolding of `Optimization.path3Tail`. -/
theorem path3Tail_def : path3Tail = fun e : Fin 4 ↦
    match e with | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2 := rfl

/-- Definitional unfolding of `Optimization.path3Head`. -/
theorem path3Head_def : path3Head = fun e : Fin 4 ↦
    match e with | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 1 := rfl

/-- Evaluation of `Optimization.path3Tail` on each edge of `Fin 4`. -/
@[simp, grind =]
theorem path3Tail_apply (e : Fin 4) :
    path3Tail e = match e with | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2 := rfl

/-- Evaluation of `Optimization.path3Head` on each edge of `Fin 4`. -/
@[simp, grind =]
theorem path3Head_apply (e : Fin 4) :
    path3Head e = match e with | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 1 := rfl

/-- The underlying undirected simple graph of `(path3Tail, path3Head)` on `Fin 3` is connected. -/
theorem connected_underlyingSimpleGraph_path3 :
    (underlyingSimpleGraph path3Tail path3Head).Connected := by
  have h01 : (underlyingSimpleGraph path3Tail path3Head).Adj 0 1 :=
    ⟨by decide, ⟨0, Or.inl ⟨rfl, rfl⟩⟩⟩
  have h12 : (underlyingSimpleGraph path3Tail path3Head).Adj 1 2 :=
    ⟨by decide, ⟨1, Or.inl ⟨rfl, rfl⟩⟩⟩
  refine ⟨fun u v ↦ ?_⟩
  fin_cases u <;> fin_cases v <;> first
    | exact SimpleGraph.Reachable.refl _
    | exact h01.reachable
    | exact h12.reachable
    | exact h01.symm.reachable
    | exact h12.symm.reachable
    | exact h01.reachable.trans h12.reachable
    | exact h12.symm.reachable.trans h01.symm.reachable

/-- Endpoints `0` and `2` are not adjacent in `underlyingSimpleGraph path3Tail path3Head`. -/
theorem not_adj_zero_two_underlyingSimpleGraph_path3 :
    ¬ (underlyingSimpleGraph path3Tail path3Head).Adj 0 2 := by
  intro ⟨_, e, h⟩; fin_cases e <;> simp_all

/-- Exact componentwise evaluation of `networkDivergence path3Tail path3Head` on `Fin 3`. -/
theorem networkDivergence_path3_apply (m : Fin 4 → ℝ) :
    networkDivergence path3Tail path3Head m 0 = m 2 - m 0 ∧
      networkDivergence path3Tail path3Head m 1 = (m 0 + m 3) - (m 1 + m 2) ∧
      networkDivergence path3Tail path3Head m 2 = m 1 - m 3 := by
  simp only [networkDivergence_apply, Finset.sum_filter, Fin.sum_univ_four]
  norm_num [path3Tail, path3Head]

/-- Initial vertex probability distribution `(1/2, 1/2, 0)` on `Fin 3`. -/
noncomputable def path3InitDensity : Fin 3 → ℝ :=
  fun v ↦ match v with | 0 => 1 / 2 | 1 => 1 / 2 | 2 => 0

/-- Definitional unfolding of `Optimization.path3InitDensity`. -/
theorem path3InitDensity_def : path3InitDensity = fun v : Fin 3 ↦
    match v with | 0 => 1 / 2 | 1 => 1 / 2 | 2 => 0 := rfl

/-- Evaluation of `Optimization.path3InitDensity`. -/
@[simp, grind =]
theorem path3InitDensity_apply (v : Fin 3) :
    path3InitDensity v = match v with | 0 => 1 / 2 | 1 => 1 / 2 | 2 => 0 := rfl

/-- Interior vertex probability distribution `(1/4, 1/2, 1/4)` at step `1` on `Fin 3`. -/
noncomputable def path3MidDensity : Fin 1 → Fin 3 → ℝ :=
  fun _ v ↦ match v with | 0 => 1 / 4 | 1 => 1 / 2 | 2 => 1 / 4

/-- Definitional unfolding of `Optimization.path3MidDensity`. -/
theorem path3MidDensity_def : path3MidDensity = fun (_ : Fin 1) (v : Fin 3) ↦
    match v with | 0 => 1 / 4 | 1 => 1 / 2 | 2 => 1 / 4 := rfl

/-- Evaluation of `Optimization.path3MidDensity`. -/
@[simp, grind =]
theorem path3MidDensity_apply (j : Fin 1) (v : Fin 3) :
    path3MidDensity j v = match v with | 0 => 1 / 4 | 1 => 1 / 2 | 2 => 1 / 4 := rfl

/-- Terminal vertex probability distribution `(0, 1/2, 1/2)` on `Fin 3`. -/
noncomputable def path3TermDensity : Fin 3 → ℝ :=
  fun v ↦ match v with | 0 => 0 | 1 => 1 / 2 | 2 => 1 / 2

/-- Definitional unfolding of `Optimization.path3TermDensity`. -/
theorem path3TermDensity_def : path3TermDensity = fun v : Fin 3 ↦
    match v with | 0 => 0 | 1 => 1 / 2 | 2 => 1 / 2 := rfl

/-- Evaluation of `Optimization.path3TermDensity`. -/
@[simp, grind =]
theorem path3TermDensity_apply (v : Fin 3) :
    path3TermDensity v = match v with | 0 => 0 | 1 => 1 / 2 | 2 => 1 / 2 := rfl

/-- Two-step edge flux `(1/4, 1/4, 0, 0)` transporting mass across `path3Tail`/`path3Head`. -/
noncomputable def path3Flux : Fin 2 → Fin 4 → ℝ :=
  fun _ e ↦ match e with | 0 => 1 / 4 | 1 => 1 / 4 | 2 => 0 | 3 => 0

/-- Definitional unfolding of `Optimization.path3Flux`. -/
theorem path3Flux_def : path3Flux = fun (_ : Fin 2) (e : Fin 4) ↦
    match e with | 0 => 1 / 4 | 1 => 1 / 4 | 2 => 0 | 3 => 0 := rfl

/-- Evaluation of `Optimization.path3Flux`. -/
@[simp, grind =]
theorem path3Flux_apply (i : Fin 2) (e : Fin 4) :
    path3Flux i e = match e with | 0 => 1 / 4 | 1 => 1 / 4 | 2 => 0 | 3 => 0 := rfl

private lemma mem_networkSimplex_fin3 {ρ : Fin 3 → ℝ} (h0 : 0 ≤ ρ 0) (h1 : 0 ≤ ρ 1)
    (h2 : 0 ≤ ρ 2) (hsum : ρ 0 + ρ 1 + ρ 2 = 1) : ρ ∈ networkSimplex (Fin 3) := by
  rw [mem_networkSimplex_iff]
  refine ⟨fun v ↦ by fin_cases v <;> assumption, ?_⟩
  rw [Fin.sum_univ_three]; exact hsum

/-- The initial, interior, and terminal states of the 3-vertex path transport example lie in
`Optimization.networkSimplex (Fin 3)`. -/
theorem path3_densities_mem_networkSimplex :
    path3InitDensity ∈ networkSimplex (Fin 3) ∧
      (∀ j, path3MidDensity j ∈ networkSimplex (Fin 3)) ∧
      path3TermDensity ∈ networkSimplex (Fin 3) := by
  refine ⟨mem_networkSimplex_fin3 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    fun _ ↦ mem_networkSimplex_fin3 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    mem_networkSimplex_fin3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-- Discrete continuity conservation witness on the 3-vertex bidirectional path graph:
`timeStepDiff 2 path3InitDensity path3TermDensity path3MidDensity =
  blockDivergence 2 path3Tail path3Head path3Flux`,
and every slice of the induced trajectory lies in `networkSimplex (Fin 3)`. -/
theorem path3Flux_continuity :
    timeStepDiff 2 path3InitDensity path3TermDensity path3MidDensity =
      blockDivergence 2 path3Tail path3Head path3Flux ∧
    ∀ i : Fin 3,
      fullDensityTrajectory 2 path3InitDensity path3TermDensity path3MidDensity i ∈
        networkSimplex (Fin 3) := by
  have hcont :
      timeStepDiff 2 path3InitDensity path3TermDensity path3MidDensity =
        blockDivergence 2 path3Tail path3Head path3Flux := by
    ext i v
    rw [timeStepDiff_apply, blockDivergence_apply]
    have hv0 : (⟨0, by decide⟩ : Fin 3) = 0 := rfl
    have hv1 : (⟨1, by decide⟩ : Fin 3) = 1 := rfl
    have hv2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
    fin_cases i <;> fin_cases v <;> simp only [hv0, hv1, hv2] <;> first
      | (rw [(networkDivergence_path3_apply _).1]; norm_num [fullDensityTrajectory_def])
      | (rw [(networkDivergence_path3_apply _).2.1]; norm_num [fullDensityTrajectory_def])
      | (rw [(networkDivergence_path3_apply _).2.2]; norm_num [fullDensityTrajectory_def])
  rcases path3_densities_mem_networkSimplex with ⟨h0, hmid, h2⟩
  exact ⟨hcont, fun i ↦ fullDensityTrajectory_mem_networkSimplex 2 h0 h2 hmid i⟩

end Path3Witnesses

end Optimization
