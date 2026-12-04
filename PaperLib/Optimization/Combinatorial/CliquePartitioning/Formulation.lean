module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.Linarith

/-!
# The Clique Partitioning Problem: Binary Edge Formulations and Clique Equivalence

This module develops the foundational combinatorial optimization infrastructure for the
Grötschel–Wakabayashi (1989) `0`–`1` integer linear programming formulation `(P)` of the Clique
Partitioning Problem (`CPP`) on canonical complete undirected simple graphs `(⊤ : SimpleGraph V)`:

- **Complete-graph undirected edges and linear objective** (`completeEdge`, `cppObjective`):
  canonical unordered pairs `{i, j}` in `(⊤ : SimpleGraph V).edgeSet`, symmetry, edgewise
  quantification equivalence, linear objective `∑ᶠ e, w e * x e`, and uniform edge-weight shifts
  `cppObjective_sub_const`.
- **Binary edge vectors and simple-graph correspondence** (`IsBinaryEdgeVec`, `solutionGraph`,
  `graphIndicator`, `binaryEdgeVecEquivSimpleGraph`): the canonical bijection between `0`–`1` edge
  vectors on `(⊤ : SimpleGraph V)` and `SimpleGraph V`, finiteness on `[Finite V]`, and edge-sum
  bounds.
- **Standard `(P)` formulation and relaxation optimality transfer** (`feasibleSetP`,
  `optimalSetFor`, `optimalSetP`, `optimalSetFor_eq_of_subset`): triangle transitivity constraints
  `x_{ij} + x_{jk} ≤ 1 + x_{ik}` on pairwise distinct triples, finite attainment of optima, and the
  general relaxation transfer principle equating `optimalSetFor R w` and `optimalSetFor S w` when
  `S ⊆ R` and `optimalSetFor R w ⊆ S`.
- **Transitive adjacency and clique-component characterizations** (`mem_feasibleSetP_iff_adj_trans`,
  `forall_connectedComponent_induce_eq_top_iff`,
  `mem_feasibleSetP_iff_forall_connectedComponent_induce_eq_top`): equivalence between `(P)`
  feasibility, transitivity of adjacency in `solutionGraph x`, and completeness of every connected
  component of `solutionGraph x`.

## Main declarations

- `Optimization.CliquePartitioning.completeEdge`,
  `Optimization.CliquePartitioning.completeEdge_def`,
  `Optimization.CliquePartitioning.coe_completeEdge`,
  `Optimization.CliquePartitioning.completeEdge_symm`,
  `Optimization.CliquePartitioning.forall_completeEdge_iff`,
  `Optimization.CliquePartitioning.cppObjective`,
  `Optimization.CliquePartitioning.cppObjective_def`,
  `Optimization.CliquePartitioning.cppObjective_zero_right`,
  `Optimization.CliquePartitioning.cppObjective_zero_left`,
  `Optimization.CliquePartitioning.cppObjective_sub_const`.
- `Optimization.CliquePartitioning.IsBinaryEdgeVec`,
  `Optimization.CliquePartitioning.isBinaryEdgeVec_def`,
  `Optimization.CliquePartitioning.isBinaryEdgeVec_iff`,
  `Optimization.CliquePartitioning.isBinaryEdgeVec_iff_forall_ne`,
  `Optimization.CliquePartitioning.finite_setOf_isBinaryEdgeVec`,
  `Optimization.CliquePartitioning.solutionGraph`,
  `Optimization.CliquePartitioning.solutionGraph_adj`,
  `Optimization.CliquePartitioning.solutionGraph_adj_of_ne`,
  `Optimization.CliquePartitioning.graphIndicator`,
  `Optimization.CliquePartitioning.graphIndicator_def`,
  `Optimization.CliquePartitioning.graphIndicator_completeEdge`,
  `Optimization.CliquePartitioning.isBinaryEdgeVec_graphIndicator`,
  `Optimization.CliquePartitioning.binaryEdgeVecEquivSimpleGraph`,
  `Optimization.CliquePartitioning.finsum_nonneg_of_isBinaryEdgeVec`,
  `Optimization.CliquePartitioning.finsum_le_natCard_of_isBinaryEdgeVec`.
- `Optimization.CliquePartitioning.feasibleSetP`,
  `Optimization.CliquePartitioning.feasibleSetP_def`,
  `Optimization.CliquePartitioning.mem_feasibleSetP_iff`,
  `Optimization.CliquePartitioning.zero_mem_feasibleSetP`,
  `Optimization.CliquePartitioning.one_mem_feasibleSetP`,
  `Optimization.CliquePartitioning.feasibleSetP_nonempty`,
  `Optimization.CliquePartitioning.finite_feasibleSetP`,
  `Optimization.CliquePartitioning.optimalSetFor`,
  `Optimization.CliquePartitioning.optimalSetFor_def`,
  `Optimization.CliquePartitioning.mem_optimalSetFor_iff`,
  `Optimization.CliquePartitioning.optimalSetP`, `Optimization.CliquePartitioning.optimalSetP_def`,
  `Optimization.CliquePartitioning.mem_optimalSetP_iff`,
  `Optimization.CliquePartitioning.optimalSetFor_nonempty_of_finite`,
  `Optimization.CliquePartitioning.optimalSetP_nonempty`,
  `Optimization.CliquePartitioning.optimalSetFor_eq_of_subset`.
- `Optimization.CliquePartitioning.mem_feasibleSetP_iff_adj_trans`,
  `Optimization.CliquePartitioning.forall_connectedComponent_induce_eq_top_iff`,
  `Optimization.CliquePartitioning.mem_feasibleSetP_iff_forall_connectedComponent_induce_eq_top`.
-/

public section

namespace Optimization.CliquePartitioning

/-! ### Complete-graph undirected edges and linear objective -/

section CompleteEdges

variable {V : Type*}

/-- The canonical undirected edge `{i, j}` in `(⊤ : SimpleGraph V).edgeSet` for distinct vertices
`i ≠ j`. -/
@[expose]
def completeEdge {i j : V} (hij : i ≠ j) : (⊤ : SimpleGraph V).edgeSet :=
  ⟨s(i, j), by simp [hij]⟩

/-- Unfolding definition of `completeEdge`. -/
lemma completeEdge_def {i j : V} (hij : i ≠ j) :
    completeEdge hij = ⟨s(i, j), by simp [hij]⟩ :=
  rfl

/-- Projection of `completeEdge hij` to `Sym2 V` is `s(i, j)`. -/
@[simp, grind =]
theorem coe_completeEdge {i j : V} (hij : i ≠ j) :
    (completeEdge hij : Sym2 V) = s(i, j) :=
  rfl

/-- Symmetry of `completeEdge` in its distinct endpoints. -/
theorem completeEdge_symm {i j : V} (hij : i ≠ j) :
    completeEdge hij.symm = completeEdge hij :=
  Subtype.ext Sym2.eq_swap

/-- Universal quantification over edges of `(⊤ : SimpleGraph V)` is equivalent to quantification
over all ordered pairs of distinct vertices via `completeEdge`. -/
theorem forall_completeEdge_iff {P : (⊤ : SimpleGraph V).edgeSet → Prop} :
    (∀ e, P e) ↔ ∀ ⦃i j : V⦄ (hij : i ≠ j), P (completeEdge hij) := by
  refine ⟨fun h _ _ hij ↦ h (completeEdge hij), fun h ⟨e, he⟩ ↦ ?_⟩
  induction e using Sym2.ind with
  | _ i j =>
    have hij : i ≠ j := by simpa using he
    exact h hij

/-- The linear Clique Partitioning Problem objective `∑ᶠ e, w e * x e` on complete-graph edge
vectors. -/
@[expose]
noncomputable def cppObjective (w x : (⊤ : SimpleGraph V).edgeSet → ℝ) : ℝ :=
  ∑ᶠ e, w e * x e

/-- Unfolding definition of `cppObjective`. -/
lemma cppObjective_def (w x : (⊤ : SimpleGraph V).edgeSet → ℝ) :
    cppObjective w x = ∑ᶠ e, w e * x e :=
  rfl

/-- `cppObjective` vanishes on the zero edge vector. -/
@[simp]
theorem cppObjective_zero_right (w : (⊤ : SimpleGraph V).edgeSet → ℝ) :
    cppObjective w 0 = 0 := by
  simp [cppObjective]

/-- `cppObjective` vanishes for zero edge weights. -/
@[simp]
theorem cppObjective_zero_left (x : (⊤ : SimpleGraph V).edgeSet → ℝ) :
    cppObjective 0 x = 0 := by
  simp [cppObjective]

/-- Shifting every edge weight by a constant `ε` shifts `cppObjective` by `-ε * ∑ᶠ e, x e` on a
finite vertex set. -/
theorem cppObjective_sub_const [Finite V] (w x : (⊤ : SimpleGraph V).edgeSet → ℝ) (ε : ℝ) :
    cppObjective (fun e ↦ w e - ε) x = cppObjective w x - ε * ∑ᶠ e, x e := by
  cases nonempty_fintype (⊤ : SimpleGraph V).edgeSet
  simp only [cppObjective, finsum_eq_sum_of_fintype, sub_mul, Finset.sum_sub_distrib,
    Finset.mul_sum]

end CompleteEdges

/-! ### Binary edge vectors and associated simple graphs -/

section BinaryEdgeVectors

variable {V : Type*}

/-- Predicate asserting that an edge vector `x : (⊤ : SimpleGraph V).edgeSet → ℝ` takes values in
`{0, 1}` on every complete-graph edge. -/
@[expose]
def IsBinaryEdgeVec (x : (⊤ : SimpleGraph V).edgeSet → ℝ) : Prop :=
  ∀ e, x e ∈ ({0, 1} : Set ℝ)

/-- Unfolding definition of `IsBinaryEdgeVec`. -/
lemma isBinaryEdgeVec_def (x : (⊤ : SimpleGraph V).edgeSet → ℝ) :
    IsBinaryEdgeVec x ↔ ∀ e, x e ∈ ({0, 1} : Set ℝ) :=
  Iff.rfl

/-- Membership unfolding for `IsBinaryEdgeVec`. -/
theorem isBinaryEdgeVec_iff {x : (⊤ : SimpleGraph V).edgeSet → ℝ} :
    IsBinaryEdgeVec x ↔ ∀ e, x e = 0 ∨ x e = 1 := by
  simp [IsBinaryEdgeVec]

/-- Characterization of `IsBinaryEdgeVec` by values on `completeEdge hij` for all `i ≠ j`. -/
theorem isBinaryEdgeVec_iff_forall_ne {x : (⊤ : SimpleGraph V).edgeSet → ℝ} :
    IsBinaryEdgeVec x ↔ ∀ ⦃i j : V⦄ (hij : i ≠ j), x (completeEdge hij) ∈ ({0, 1} : Set ℝ) :=
  (isBinaryEdgeVec_def x).trans forall_completeEdge_iff

/-- The zero edge vector is binary. -/
theorem isBinaryEdgeVec_zero : IsBinaryEdgeVec (0 : (⊤ : SimpleGraph V).edgeSet → ℝ) := by
  simp [isBinaryEdgeVec_iff]

/-- The all-ones edge vector is binary. -/
theorem isBinaryEdgeVec_one :
    IsBinaryEdgeVec (fun _ : (⊤ : SimpleGraph V).edgeSet ↦ (1 : ℝ)) := by
  simp [isBinaryEdgeVec_iff]

/-- Every coordinate of a binary edge vector is nonnegative. -/
theorem IsBinaryEdgeVec.nonneg {x : (⊤ : SimpleGraph V).edgeSet → ℝ} (hx : IsBinaryEdgeVec x)
    (e : (⊤ : SimpleGraph V).edgeSet) : 0 ≤ x e := by
  rcases isBinaryEdgeVec_iff.mp hx e with h0 | h1 <;> linarith

/-- Every coordinate of a binary edge vector is at most `1`. -/
theorem IsBinaryEdgeVec.le_one {x : (⊤ : SimpleGraph V).edgeSet → ℝ} (hx : IsBinaryEdgeVec x)
    (e : (⊤ : SimpleGraph V).edgeSet) : x e ≤ 1 := by
  rcases isBinaryEdgeVec_iff.mp hx e with h0 | h1 <;> linarith

/-- A coordinate of a binary edge vector not equal to `1` must equal `0`. -/
theorem IsBinaryEdgeVec.eq_zero_of_ne_one {x : (⊤ : SimpleGraph V).edgeSet → ℝ}
    (hx : IsBinaryEdgeVec x) {e : (⊤ : SimpleGraph V).edgeSet} (he : x e ≠ 1) : x e = 0 :=
  (isBinaryEdgeVec_iff.mp hx e).resolve_right he

/-- On a finite vertex set, the set of binary edge vectors is finite. -/
theorem finite_setOf_isBinaryEdgeVec [Finite V] :
    {x : (⊤ : SimpleGraph V).edgeSet → ℝ | IsBinaryEdgeVec x}.Finite := by
  have heq :
      {x : (⊤ : SimpleGraph V).edgeSet → ℝ | IsBinaryEdgeVec x} =
        Set.pi Set.univ fun _ ↦ ({0, 1} : Set ℝ) := by
    ext x
    simp [isBinaryEdgeVec_iff]
  rw [heq]
  exact Set.Finite.pi fun _ ↦ Set.toFinite _

/-- The undirected simple graph on `V` induced by an edge vector `x`, with `{i, j}` adjacent
whenever `i ≠ j` and `x (completeEdge hij) = 1`. -/
@[expose]
def solutionGraph (x : (⊤ : SimpleGraph V).edgeSet → ℝ) : SimpleGraph V where
  Adj i j := ∃ hij : i ≠ j, x (completeEdge hij) = 1
  symm := ⟨fun _ _ ⟨hij, hx⟩ ↦ ⟨hij.symm, by rwa [completeEdge_symm]⟩⟩
  loopless := ⟨fun _ ⟨hii, _⟩ ↦ hii rfl⟩

/-- Unfolding characterization of adjacency in `solutionGraph x`. -/
lemma solutionGraph_adj (x : (⊤ : SimpleGraph V).edgeSet → ℝ) (i j : V) :
    (solutionGraph x).Adj i j ↔ ∃ hij : i ≠ j, x (completeEdge hij) = 1 :=
  Iff.rfl

/-- Adjacency in `solutionGraph x` on distinct vertices `i ≠ j`. -/
@[simp, grind =]
theorem solutionGraph_adj_of_ne {x : (⊤ : SimpleGraph V).edgeSet → ℝ} {i j : V} (hij : i ≠ j) :
    (solutionGraph x).Adj i j ↔ x (completeEdge hij) = 1 :=
  ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hij, hx⟩⟩

/-- The `0`–`1` edge-indicator vector of a simple graph `G : SimpleGraph V` on
`(⊤ : SimpleGraph V).edgeSet`. -/
@[expose]
noncomputable def graphIndicator (G : SimpleGraph V) : (⊤ : SimpleGraph V).edgeSet → ℝ :=
  fun e ↦ @ite ℝ (e.1 ∈ G.edgeSet) (Classical.propDecidable _) 1 0

/-- Unfolding definition of `graphIndicator`. -/
lemma graphIndicator_def (G : SimpleGraph V) (e : (⊤ : SimpleGraph V).edgeSet) :
    graphIndicator G e = @ite ℝ (e.1 ∈ G.edgeSet) (Classical.propDecidable _) 1 0 :=
  rfl

/-- Evaluating `graphIndicator G` on `completeEdge hij`. -/
@[simp]
theorem graphIndicator_completeEdge (G : SimpleGraph V) {i j : V} (hij : i ≠ j) :
    graphIndicator G (completeEdge hij) =
      @ite ℝ (G.Adj i j) (Classical.propDecidable _) 1 0 := by
  classical
  simp only [graphIndicator_def, coe_completeEdge, SimpleGraph.mem_edgeSet]

/-- For every simple graph `G`, its indicator vector `graphIndicator G` is binary. -/
theorem isBinaryEdgeVec_graphIndicator (G : SimpleGraph V) :
    IsBinaryEdgeVec (graphIndicator G) := by
  classical
  intro e
  rw [graphIndicator_def]
  by_cases h : e.1 ∈ G.edgeSet <;> simp [h]

/-- Taking `solutionGraph` of `graphIndicator G` recovers `G`. -/
@[simp]
theorem solutionGraph_graphIndicator (G : SimpleGraph V) :
    solutionGraph (graphIndicator G) = G := by
  classical
  ext i j
  by_cases hij : i = j
  · subst hij
    simp
  · rw [solutionGraph_adj_of_ne hij, graphIndicator_completeEdge]
    by_cases hadj : G.Adj i j <;> simp [hadj]

/-- Recovering a binary edge vector `x` as the indicator of its `solutionGraph`. -/
theorem graphIndicator_solutionGraph {x : (⊤ : SimpleGraph V).edgeSet → ℝ}
    (hx : IsBinaryEdgeVec x) : graphIndicator (solutionGraph x) = x := by
  classical
  ext e
  revert e
  rw [forall_completeEdge_iff]
  intro i j hij
  rw [graphIndicator_completeEdge, solutionGraph_adj_of_ne hij]
  rcases isBinaryEdgeVec_iff.mp hx (completeEdge hij) with h | h <;> simp [h]

/-- Canonical bijection between binary edge vectors on `(⊤ : SimpleGraph V)` and simple graphs on
`V`. -/
@[expose]
noncomputable def binaryEdgeVecEquivSimpleGraph (V : Type*) :
    {x : (⊤ : SimpleGraph V).edgeSet → ℝ // IsBinaryEdgeVec x} ≃ SimpleGraph V where
  toFun x := solutionGraph x.1
  invFun G := ⟨graphIndicator G, isBinaryEdgeVec_graphIndicator G⟩
  left_inv x := Subtype.ext (graphIndicator_solutionGraph x.2)
  right_inv := solutionGraph_graphIndicator

/-- Forward map of `binaryEdgeVecEquivSimpleGraph V`. -/
@[simp]
theorem binaryEdgeVecEquivSimpleGraph_apply
    (x : {x : (⊤ : SimpleGraph V).edgeSet → ℝ // IsBinaryEdgeVec x}) :
    binaryEdgeVecEquivSimpleGraph V x = solutionGraph x.1 :=
  rfl

/-- Inverse map of `binaryEdgeVecEquivSimpleGraph V`. -/
@[simp]
theorem binaryEdgeVecEquivSimpleGraph_symm_apply (G : SimpleGraph V) :
    (binaryEdgeVecEquivSimpleGraph V).symm G =
      ⟨graphIndicator G, isBinaryEdgeVec_graphIndicator G⟩ :=
  rfl

/-- On a finite vertex set, the sum of coordinates of a binary edge vector is nonnegative. -/
theorem finsum_nonneg_of_isBinaryEdgeVec [Finite V] {x : (⊤ : SimpleGraph V).edgeSet → ℝ}
    (hx : IsBinaryEdgeVec x) : 0 ≤ ∑ᶠ e, x e := by
  cases nonempty_fintype (⊤ : SimpleGraph V).edgeSet
  rw [finsum_eq_sum_of_fintype]
  exact Finset.sum_nonneg fun e _ ↦ hx.nonneg e

/-- On a finite vertex set, the sum of coordinates of a binary edge vector is bounded above by the
number of edges of `(⊤ : SimpleGraph V)`. -/
theorem finsum_le_natCard_of_isBinaryEdgeVec [Finite V] {x : (⊤ : SimpleGraph V).edgeSet → ℝ}
    (hx : IsBinaryEdgeVec x) : (∑ᶠ e, x e) ≤ (Nat.card (⊤ : SimpleGraph V).edgeSet : ℝ) := by
  cases nonempty_fintype (⊤ : SimpleGraph V).edgeSet
  rw [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]
  calc
    ∑ e, x e ≤ ∑ _e : (⊤ : SimpleGraph V).edgeSet, (1 : ℝ) :=
      Finset.sum_le_sum fun e _ ↦ hx.le_one e
    _ = (Fintype.card (⊤ : SimpleGraph V).edgeSet : ℝ) := by simp

end BinaryEdgeVectors

/-! ### Standard Grötschel–Wakabayashi `(P)` formulation and relaxation optimality transfer -/

section FormulationP

variable {V : Type*}

/-- The feasible set of the standard Grötschel–Wakabayashi `0`–`1` formulation `(P)` of the Clique
Partitioning Problem: binary edge vectors satisfying all triangle transitivity constraints
`x_{ij} + x_{jk} ≤ 1 + x_{ik}` on pairwise distinct vertices `i, j, k : V`. -/
@[expose]
def feasibleSetP (V : Type*) : Set ((⊤ : SimpleGraph V).edgeSet → ℝ) :=
  {x | IsBinaryEdgeVec x ∧
    ∀ ⦃i j k : V⦄ (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k),
      x (completeEdge hij) + x (completeEdge hjk) ≤ 1 + x (completeEdge hik)}

/-- Unfolding definition of `feasibleSetP`. -/
lemma feasibleSetP_def (V : Type*) :
    feasibleSetP V =
      {x | IsBinaryEdgeVec x ∧
        ∀ ⦃i j k : V⦄ (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k),
          x (completeEdge hij) + x (completeEdge hjk) ≤ 1 + x (completeEdge hik)} :=
  rfl

/-- Membership characterization of `feasibleSetP V`. -/
theorem mem_feasibleSetP_iff {x : (⊤ : SimpleGraph V).edgeSet → ℝ} :
    x ∈ feasibleSetP V ↔
      IsBinaryEdgeVec x ∧
        ∀ ⦃i j k : V⦄ (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k),
          x (completeEdge hij) + x (completeEdge hjk) ≤ 1 + x (completeEdge hik) :=
  Iff.rfl

/-- The all-zeros edge vector (singleton partition) belongs to `feasibleSetP V`. -/
theorem zero_mem_feasibleSetP (V : Type*) :
    (0 : (⊤ : SimpleGraph V).edgeSet → ℝ) ∈ feasibleSetP V :=
  ⟨isBinaryEdgeVec_zero, fun _ _ _ _ _ _ ↦ by norm_num⟩

/-- The all-ones edge vector (indiscrete single-clique partition) belongs to `feasibleSetP V`. -/
theorem one_mem_feasibleSetP (V : Type*) :
    (fun _ : (⊤ : SimpleGraph V).edgeSet ↦ (1 : ℝ)) ∈ feasibleSetP V :=
  ⟨isBinaryEdgeVec_one, fun _ _ _ _ _ _ ↦ by norm_num⟩

/-- For every vertex type `V`, `feasibleSetP V` is nonempty. -/
theorem feasibleSetP_nonempty (V : Type*) : (feasibleSetP V).Nonempty :=
  ⟨0, zero_mem_feasibleSetP V⟩

/-- On a finite vertex set `V`, `feasibleSetP V` is finite. -/
theorem finite_feasibleSetP [Finite V] : (feasibleSetP V).Finite :=
  finite_setOf_isBinaryEdgeVec.subset fun _ hx ↦ hx.1

/-- The set of maximizers of `cppObjective w` over a candidate feasible set `S`. -/
@[expose]
def optimalSetFor (S : Set ((⊤ : SimpleGraph V).edgeSet → ℝ))
    (w : (⊤ : SimpleGraph V).edgeSet → ℝ) : Set ((⊤ : SimpleGraph V).edgeSet → ℝ) :=
  {x | x ∈ S ∧ ∀ y ∈ S, cppObjective w y ≤ cppObjective w x}

/-- Unfolding definition of `optimalSetFor`. -/
lemma optimalSetFor_def (S : Set ((⊤ : SimpleGraph V).edgeSet → ℝ))
    (w : (⊤ : SimpleGraph V).edgeSet → ℝ) :
    optimalSetFor S w = {x | x ∈ S ∧ ∀ y ∈ S, cppObjective w y ≤ cppObjective w x} :=
  rfl

/-- Membership characterization of `optimalSetFor S w`. -/
theorem mem_optimalSetFor_iff {S : Set ((⊤ : SimpleGraph V).edgeSet → ℝ)}
    {w x : (⊤ : SimpleGraph V).edgeSet → ℝ} :
    x ∈ optimalSetFor S w ↔ x ∈ S ∧ ∀ y ∈ S, cppObjective w y ≤ cppObjective w x :=
  Iff.rfl

/-- The set of optimal solutions of the standard Clique Partitioning formulation `(P)` for edge
weights `w`. -/
@[expose]
def optimalSetP (w : (⊤ : SimpleGraph V).edgeSet → ℝ) :
    Set ((⊤ : SimpleGraph V).edgeSet → ℝ) :=
  optimalSetFor (feasibleSetP V) w

/-- Unfolding definition of `optimalSetP`. -/
lemma optimalSetP_def (w : (⊤ : SimpleGraph V).edgeSet → ℝ) :
    optimalSetP w = optimalSetFor (feasibleSetP V) w :=
  rfl

/-- Membership characterization of `optimalSetP w`. -/
theorem mem_optimalSetP_iff {w x : (⊤ : SimpleGraph V).edgeSet → ℝ} :
    x ∈ optimalSetP w ↔
      x ∈ feasibleSetP V ∧ ∀ y ∈ feasibleSetP V, cppObjective w y ≤ cppObjective w x :=
  Iff.rfl

/-- Every finite nonempty candidate feasible set admits an optimal solution for `cppObjective w`. -/
theorem optimalSetFor_nonempty_of_finite {S : Set ((⊤ : SimpleGraph V).edgeSet → ℝ)}
    (hfin : S.Finite) (hne : S.Nonempty) (w : (⊤ : SimpleGraph V).edgeSet → ℝ) :
    (optimalSetFor S w).Nonempty := by
  obtain ⟨x, hx, hmax⟩ :=
    Finset.exists_max_image hfin.toFinset (cppObjective w) (hfin.toFinset_nonempty.mpr hne)
  exact ⟨x, hfin.mem_toFinset.mp hx, fun y hy ↦ hmax y (hfin.mem_toFinset.mpr hy)⟩

/-- On any finite vertex set `V`, `(P)` admits at least one optimal clique partitioning for every
edge-weight vector `w`. -/
theorem optimalSetP_nonempty [Finite V] (w : (⊤ : SimpleGraph V).edgeSet → ℝ) :
    (optimalSetP w).Nonempty :=
  optimalSetFor_nonempty_of_finite finite_feasibleSetP (feasibleSetP_nonempty V) w

/-- **Relaxation optimality transfer**: if `S ⊆ R` with `S` nonempty and `R` finite, and every
optimal solution of the relaxation `R` lies in `S`, then `optimalSetFor R w = optimalSetFor S w`. -/
theorem optimalSetFor_eq_of_subset {S R : Set ((⊤ : SimpleGraph V).edgeSet → ℝ)}
    (hSR : S ⊆ R) (hRfin : R.Finite) (hSne : S.Nonempty)
    {w : (⊤ : SimpleGraph V).edgeSet → ℝ} (hfeas : optimalSetFor R w ⊆ S) :
    optimalSetFor R w = optimalSetFor S w := by
  refine Set.Subset.antisymm (fun x hx ↦ ⟨hfeas hx, fun y hy ↦ hx.2 y (hSR hy)⟩) ?_
  obtain ⟨x₀, hx₀⟩ := optimalSetFor_nonempty_of_finite hRfin (hSne.mono hSR) w
  have hx₀S : x₀ ∈ S := hfeas hx₀
  exact fun x hx ↦ ⟨hSR hx.1, fun y hy ↦ (hx₀.2 y hy).trans (hx.2 x₀ hx₀S)⟩

end FormulationP

/-! ### Transitive adjacency and clique-component characterizations -/

section CliqueComponents

variable {V : Type*}

/-- An edge vector belongs to `feasibleSetP V` if and only if it is binary and adjacency in
`solutionGraph x` is transitive on distinct endpoints. -/
theorem mem_feasibleSetP_iff_adj_trans {x : (⊤ : SimpleGraph V).edgeSet → ℝ} :
    x ∈ feasibleSetP V ↔
      IsBinaryEdgeVec x ∧
        ∀ ⦃i j k : V⦄, i ≠ k →
          (solutionGraph x).Adj i j → (solutionGraph x).Adj j k → (solutionGraph x).Adj i k := by
  rw [mem_feasibleSetP_iff]
  refine and_congr_right fun hx ↦
    ⟨fun htrans i j k hik hij hjk ↦ ?_, fun htrans i j k hij hjk hik ↦ ?_⟩
  · have hij' : i ≠ j := hij.ne
    have hjk' : j ≠ k := hjk.ne
    have hxij : x (completeEdge hij') = 1 := (solutionGraph_adj_of_ne hij').mp hij
    have hxjk : x (completeEdge hjk') = 1 := (solutionGraph_adj_of_ne hjk').mp hjk
    have hineq := htrans hij' hjk' hik
    rw [solutionGraph_adj_of_ne hik]
    rcases isBinaryEdgeVec_iff.mp hx (completeEdge hik) with h0 | h1
    · linarith
    · exact h1
  · rcases isBinaryEdgeVec_iff.mp hx (completeEdge hij) with hij0 | hij1
    · have := hx.le_one (completeEdge hjk)
      have := hx.nonneg (completeEdge hik)
      linarith
    · rcases isBinaryEdgeVec_iff.mp hx (completeEdge hjk) with hjk0 | hjk1
      · have := hx.nonneg (completeEdge hik)
        linarith
      · have hadj : (solutionGraph x).Adj i k :=
          htrans hik ((solutionGraph_adj_of_ne hij).mpr hij1)
            ((solutionGraph_adj_of_ne hjk).mpr hjk1)
        have hik1 : x (completeEdge hik) = 1 := (solutionGraph_adj_of_ne hik).mp hadj
        linarith

/-- If adjacency in `G` is transitive on distinct endpoints, then distinct endpoints of any walk
are adjacent in `G`. -/
theorem adj_of_walk_of_adj_trans {G : SimpleGraph V}
    (htrans : ∀ ⦃i j k : V⦄, i ≠ k → G.Adj i j → G.Adj j k → G.Adj i k)
    {u v : V} (p : G.Walk u v) (huv : u ≠ v) : G.Adj u v := by
  classical
  induction p with
  | nil => exact absurd rfl huv
  | @cons u w v huw q ih =>
    by_cases hwv : w = v
    · exact hwv ▸ huw
    · exact htrans huv huw (ih hwv)

/-- Every connected component of a simple graph `G` induces a complete subgraph if and only if
adjacency in `G` is transitive on distinct endpoints. -/
theorem forall_connectedComponent_induce_eq_top_iff {G : SimpleGraph V} :
    (∀ C : G.ConnectedComponent, G.induce C.supp = ⊤) ↔
      ∀ ⦃i j k : V⦄, i ≠ k → G.Adj i j → G.Adj j k → G.Adj i k := by
  constructor
  · intro hcomp i j k hik hij hjk
    let C : G.ConnectedComponent := G.connectedComponentMk i
    have hi : i ∈ C.supp := SimpleGraph.ConnectedComponent.connectedComponentMk_mem
    have hk : k ∈ C.supp :=
      (C.mem_supp_congr_adj hjk).mp ((C.mem_supp_congr_adj hij).mp hi)
    have hne : (⟨i, hi⟩ : C.supp) ≠ ⟨k, hk⟩ := fun h ↦ hik (congrArg Subtype.val h)
    have hadj : (G.induce C.supp).Adj ⟨i, hi⟩ ⟨k, hk⟩ := by
      rw [hcomp C]
      exact hne
    exact hadj
  · intro htrans C
    ext ⟨u, hu⟩ ⟨v, hv⟩
    simp only [SimpleGraph.comap_adj, Function.Embedding.coe_subtype, SimpleGraph.top_adj, ne_eq,
      Subtype.mk.injEq]
    refine ⟨SimpleGraph.Adj.ne, fun huv ↦ ?_⟩
    obtain ⟨p⟩ := C.reachable_of_mem_supp hu hv
    exact adj_of_walk_of_adj_trans htrans p huv

/-- An edge vector belongs to `feasibleSetP V` if and only if it is binary and every connected
component of `solutionGraph x` induces a complete subgraph (clique). -/
theorem mem_feasibleSetP_iff_forall_connectedComponent_induce_eq_top
    {x : (⊤ : SimpleGraph V).edgeSet → ℝ} :
    x ∈ feasibleSetP V ↔
      IsBinaryEdgeVec x ∧
        ∀ C : (solutionGraph x).ConnectedComponent, (solutionGraph x).induce C.supp = ⊤ := by
  rw [mem_feasibleSetP_iff_adj_trans, forall_connectedComponent_induce_eq_top_iff]

end CliqueComponents

end Optimization.CliquePartitioning
