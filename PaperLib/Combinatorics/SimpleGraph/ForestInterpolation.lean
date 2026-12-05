module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import TauCeti.LinearAlgebra.Matrix.Block
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Forest Interpolation, Ultrametric Covariance Positivity, and the BKAR Formula

This module develops the Brydges--Kennedy--Abdesselam--Rivasseau (BKAR) forest interpolation
machinery on finite simple graphs under standard Lean axioms:

1. **Off-diagonal pairs and labeled forests**: `SimpleGraph.offDiagSym2 V` of cardinality
   `(Fintype.card V).choose 2`, `SimpleGraph.labeledForests V`, `SimpleGraph.forestEdgeFinset F`,
   and zero-extension `SimpleGraph.extendForestParam F`.
2. **Unique forest paths and weakening weights**: `SimpleGraph.forestPathEdges F i j`, the
   path-infimum weakening weight `SimpleGraph.forestPairWeight F u i j`, its off-diagonal lift
   `SimpleGraph.forestOffDiag F u`, and `SimpleGraph.forestMatrix F u`.
3. **Block-diagonal component structure and covariance positivity**: block-diagonalization over
   `F.ConnectedComponent`, determinant factorization, entrywise `[0, 1]` bounds, and positive
   semidefiniteness `SimpleGraph.posSemidef_forestMatrix`.
4. **Mixed partial derivatives and the BKAR forest formula**: coordinate-set mixed partials
   `SimpleGraph.mixedPartial S f` and the Kruskal-simplex Taylor forest identity
   `SimpleGraph.bkar_forest_formula` (`SimpleGraph.bkar_forest_formula_pi`).
5. **Concrete witnesses and sharpness**: `Fin 1` and `Fin 2` specializations, `Fin 3` path-tree
   ultrametric evaluation and positivity, and a non-ultrametric `[0, 1]` unit-diagonal symmetric
   `3 × 3` matrix with determinant `-1 < 0` refuting positivity without ultrametricity.
-/

public section

open Finset Function MeasureTheory

namespace SimpleGraph

/-! ### 1. Off-Diagonal Unordered Pairs and Labeled Forests -/

section PairsAndForests

variable {V : Type*}

/-- The finite set of off-diagonal unordered vertex pairs `{i, j}` (`i ≠ j`) in `Sym2 V`. -/
def offDiagSym2 (V : Type*) [Fintype V] [DecidableEq V] : Finset (Sym2 V) :=
  Finset.univ.filter fun e : Sym2 V ↦ ¬ e.IsDiag

theorem offDiagSym2_def (V : Type*) [Fintype V] [DecidableEq V] :
    offDiagSym2 V = Finset.univ.filter fun e : Sym2 V ↦ ¬ e.IsDiag := by rfl

@[simp, grind =] theorem mem_offDiagSym2 [Fintype V] [DecidableEq V] {e : Sym2 V} :
    e ∈ offDiagSym2 V ↔ ¬ e.IsDiag := by simp [offDiagSym2]

@[grind =] theorem mk_mem_offDiagSym2 [Fintype V] [DecidableEq V] {i j : V} :
    s(i, j) ∈ offDiagSym2 V ↔ i ≠ j := by simp

/-- The number of off-diagonal unordered vertex pairs on `V` is `(Fintype.card V).choose 2`. -/
theorem card_offDiagSym2 (V : Type*) [Fintype V] [DecidableEq V] :
    (offDiagSym2 V).card = (Fintype.card V).choose 2 := by
  have heq : offDiagSym2 V = (⊤ : SimpleGraph V).edgeFinset := by ext e; simp
  rw [heq, card_edgeFinset_top_eq_card_choose_two]

/-- The finite set of all labeled acyclic simple graphs (forests) on `V`. -/
noncomputable def labeledForests (V : Type*) [Fintype V] : Finset (SimpleGraph V) :=
  (Set.toFinite {F : SimpleGraph V | F.IsAcyclic}).toFinset

theorem labeledForests_def (V : Type*) [Fintype V] :
    labeledForests V = (Set.toFinite {F : SimpleGraph V | F.IsAcyclic}).toFinset := by rfl

@[simp, grind =] theorem mem_labeledForests [Fintype V] {F : SimpleGraph V} :
    F ∈ labeledForests V ↔ F.IsAcyclic := by simp [labeledForests]

theorem bot_mem_labeledForests [Fintype V] : (⊥ : SimpleGraph V) ∈ labeledForests V :=
  mem_labeledForests.mpr isAcyclic_bot

/-- `SimpleGraph.labeledForests V` is always nonempty since `⊥` is acyclic. -/
theorem labeledForests_nonempty (V : Type*) [Fintype V] : (labeledForests V).Nonempty :=
  ⟨⊥, bot_mem_labeledForests⟩

/-- The finite set of edges of `F` viewed inside `offDiagSym2 V`. -/
noncomputable def forestEdgeFinset [Fintype V] [DecidableEq V] (F : SimpleGraph V) :
    Finset (offDiagSym2 V) :=
  (Set.toFinite {e : offDiagSym2 V | e.1 ∈ F.edgeSet}).toFinset

theorem forestEdgeFinset_def [Fintype V] [DecidableEq V] (F : SimpleGraph V) :
    forestEdgeFinset F = (Set.toFinite {e : offDiagSym2 V | e.1 ∈ F.edgeSet}).toFinset := by rfl

@[simp, grind =] theorem mem_forestEdgeFinset [Fintype V] [DecidableEq V] {F : SimpleGraph V}
    {e : offDiagSym2 V} : e ∈ forestEdgeFinset F ↔ e.1 ∈ F.edgeSet := by simp [forestEdgeFinset]

@[simp, grind =] theorem forestEdgeFinset_bot [Fintype V] [DecidableEq V] :
    forestEdgeFinset (⊥ : SimpleGraph V) = ∅ := by ext e; simp

/-- Monotonicity of `SimpleGraph.forestEdgeFinset` with respect to subgraph inclusion. -/
theorem forestEdgeFinset_mono [Fintype V] [DecidableEq V] {F G : SimpleGraph V} (h : F ≤ G) :
    forestEdgeFinset F ⊆ forestEdgeFinset G :=
  fun _ he ↦ mem_forestEdgeFinset.mpr (edgeSet_mono h (mem_forestEdgeFinset.mp he))

/-- Zero-extension of edge parameters `u : forestEdgeFinset F → ℝ` to `offDiagSym2 V → ℝ`. -/
noncomputable def extendForestParam [Fintype V] [DecidableEq V] (F : SimpleGraph V)
    (u : forestEdgeFinset F → ℝ) (e : offDiagSym2 V) : ℝ :=
  @dite ℝ (e ∈ forestEdgeFinset F) (Classical.propDecidable _) (fun h ↦ u ⟨e, h⟩) (fun _ ↦ 0)

theorem extendForestParam_def [Fintype V] [DecidableEq V] (F : SimpleGraph V)
    (u : forestEdgeFinset F → ℝ) : extendForestParam F u = fun e ↦
      @dite ℝ (e ∈ forestEdgeFinset F) (Classical.propDecidable _)
        (fun h ↦ u ⟨e, h⟩) (fun _ ↦ 0) := by rfl

@[simp, grind =] theorem extendForestParam_of_mem [Fintype V] [DecidableEq V] (F : SimpleGraph V)
    (u : forestEdgeFinset F → ℝ) {e : offDiagSym2 V} (he : e ∈ forestEdgeFinset F) :
    extendForestParam F u e = u ⟨e, he⟩ := by simp [extendForestParam, he]

@[simp, grind =] theorem extendForestParam_of_notMem [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) (u : forestEdgeFinset F → ℝ) {e : offDiagSym2 V}
    (he : e ∉ forestEdgeFinset F) : extendForestParam F u e = 0 := by simp [extendForestParam, he]

@[grind =] theorem extendForestParam_coe [Fintype V] [DecidableEq V] (F : SimpleGraph V)
    (u : forestEdgeFinset F → ℝ) (e : forestEdgeFinset F) :
    extendForestParam F u e.1 = u e := extendForestParam_of_mem F u e.2

/-- `SimpleGraph.extendForestParam F` is continuous. -/
theorem continuous_extendForestParam [Fintype V] [DecidableEq V] (F : SimpleGraph V) :
    Continuous (extendForestParam F) := by
  classical
  refine continuous_pi fun e ↦ ?_
  by_cases he : e ∈ forestEdgeFinset F
  · simpa [extendForestParam, he] using continuous_apply (⟨e, he⟩ : forestEdgeFinset F)
  · simpa [extendForestParam, he] using continuous_const

end PairsAndForests

/-! ### 2. Unique Forest Paths, Weakening Weights, and the Forest Matrix -/

section ForestWeights

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Off-diagonal edges along the unique `F`-path between `i` and `j` when `F` is acyclic and `j`
is reachable from `i`; empty otherwise. -/
noncomputable def forestPathEdges (F : SimpleGraph V) (i j : V) : Finset (offDiagSym2 V) :=
  @dite (Finset (offDiagSym2 V)) (F.IsAcyclic ∧ F.Reachable i j) (Classical.propDecidable _)
    (fun h ↦ Finset.univ.filter fun e : offDiagSym2 V ↦ e.1 ∈ h.2.some.toPath.1.edges) (fun _ ↦ ∅)

theorem forestPathEdges_def (F : SimpleGraph V) (i j : V) : forestPathEdges F i j =
    @dite (Finset (offDiagSym2 V)) (F.IsAcyclic ∧ F.Reachable i j) (Classical.propDecidable _)
      (fun h ↦ Finset.univ.filter fun e : offDiagSym2 V ↦ e.1 ∈ h.2.some.toPath.1.edges)
      (fun _ ↦ ∅) := by rfl

/-- In an acyclic graph `F`, membership in `forestPathEdges F i j` agrees with any `F`-path. -/
theorem mem_forestPathEdges_of_isPath {F : SimpleGraph V} (hF : F.IsAcyclic) {i j : V}
    {p : F.Walk i j} (hp : p.IsPath) {e : offDiagSym2 V} :
    e ∈ forestPathEdges F i j ↔ e.1 ∈ p.edges := by
  have hcond : F.IsAcyclic ∧ F.Reachable i j := ⟨hF, ⟨p⟩⟩
  have hpath : hcond.2.some.toPath = ⟨p, hp⟩ := (hF.subsingleton_path i j).elim _ _
  simp [forestPathEdges, hcond, hpath]

@[simp, grind =] theorem forestPathEdges_self (F : SimpleGraph V) (i : V) :
    forestPathEdges F i i = ∅ := by
  by_cases hF : F.IsAcyclic
  · ext e; rw [mem_forestPathEdges_of_isPath hF Walk.IsPath.nil]; simp
  · simp [forestPathEdges, hF]

theorem forestPathEdges_symm (F : SimpleGraph V) (i j : V) :
    forestPathEdges F i j = forestPathEdges F j i := by
  by_cases h : F.IsAcyclic ∧ F.Reachable i j
  · let p := h.2.some.toPath; ext e
    rw [mem_forestPathEdges_of_isPath h.1 p.2, mem_forestPathEdges_of_isPath h.1 p.2.reverse,
      Walk.edges_reverse, List.mem_reverse]
  · have h' : ¬ (F.IsAcyclic ∧ F.Reachable j i) := fun ⟨hF, hr⟩ ↦ h ⟨hF, hr.symm⟩
    simp [forestPathEdges, h, h']

/-- Every edge in `forestPathEdges F i j` is an edge of `F`. -/
theorem forestPathEdges_subset_forestEdgeFinset (F : SimpleGraph V) (i j : V) :
    forestPathEdges F i j ⊆ forestEdgeFinset F := fun e he ↦ by
  by_cases h : F.IsAcyclic ∧ F.Reachable i j
  · simp only [forestPathEdges, h, ↓reduceDIte, mem_filter, mem_univ, true_and] at he
    exact mem_forestEdgeFinset.mpr (h.2.some.toPath.1.edges_subset_edgeSet he)
  · simp [forestPathEdges, h] at he

/-- Between distinct reachable vertices of a forest, `forestPathEdges F i j` is nonempty. -/
theorem forestPathEdges_nonempty {F : SimpleGraph V} (hF : F.IsAcyclic) {i j : V}
    (hr : F.Reachable i j) (hij : i ≠ j) : (forestPathEdges F i j).Nonempty := by
  let p := hr.some.toPath
  have hne : p.1.edges ≠ [] := fun hempty ↦
    hij (Walk.eq_of_length_eq_zero (by simpa using congrArg List.length hempty))
  obtain ⟨e₀, he₀⟩ := List.exists_mem_of_ne_nil p.1.edges hne
  exact ⟨⟨e₀, mem_offDiagSym2.mpr (F.not_isDiag_of_mem_edgeSet (p.1.edges_subset_edgeSet he₀))⟩,
    (mem_forestPathEdges_of_isPath hF p.2).mpr he₀⟩

/-- For adjacent vertices in an acyclic graph, `forestPathEdges F i j` is `{s(i, j)}`. -/
theorem forestPathEdges_of_adj {F : SimpleGraph V} (hF : F.IsAcyclic) {i j : V}
    (hadj : F.Adj i j) : forestPathEdges F i j = {⟨s(i, j), mk_mem_offDiagSym2.mpr hadj.ne⟩} := by
  ext e; rw [mem_forestPathEdges_of_isPath hF (Path.singleton hadj).2]; simp [Subtype.ext_iff]

/-- The **forest weakening weight** between `i, j : V`: `1` on the diagonal, the minimum of `u`
along the unique `F`-path when `i ≠ j` and `F` is acyclic with `F.Reachable i j`, and `0` else. -/
noncomputable def forestPairWeight (F : SimpleGraph V) (u : offDiagSym2 V → ℝ) (i j : V) : ℝ :=
  if hij : i = j then 1
  else @dite ℝ (F.IsAcyclic ∧ F.Reachable i j) (Classical.propDecidable _)
    (fun h ↦ (forestPathEdges F i j).inf' (forestPathEdges_nonempty h.1 h.2 hij) u) (fun _ ↦ 0)

theorem forestPairWeight_def (F : SimpleGraph V) (u : offDiagSym2 V → ℝ) (i j : V) :
    forestPairWeight F u i j = if hij : i = j then 1
      else @dite ℝ (F.IsAcyclic ∧ F.Reachable i j) (Classical.propDecidable _)
        (fun h ↦ (forestPathEdges F i j).inf' (forestPathEdges_nonempty h.1 h.2 hij) u)
        (fun _ ↦ 0) := by rfl

@[simp, grind =] theorem forestPairWeight_self (F : SimpleGraph V) (u : offDiagSym2 V → ℝ)
    (i : V) : forestPairWeight F u i i = 1 := by simp [forestPairWeight]

/-- Off-diagonal evaluation of `forestPairWeight` for reachable vertices in an acyclic graph. -/
theorem forestPairWeight_of_ne_of_reachable {F : SimpleGraph V} (hF : F.IsAcyclic)
    (u : offDiagSym2 V → ℝ) {i j : V} (hij : i ≠ j) (hr : F.Reachable i j) :
    forestPairWeight F u i j =
      (forestPathEdges F i j).inf' (forestPathEdges_nonempty hF hr hij) u := by
  have h : F.IsAcyclic ∧ F.Reachable i j := ⟨hF, hr⟩; simp [forestPairWeight, hij, h]

/-- When `j` is not reachable from `i` in `F`, `forestPairWeight F u i j = 0`. -/
theorem forestPairWeight_of_not_reachable {F : SimpleGraph V} (u : offDiagSym2 V → ℝ) {i j : V}
    (hr : ¬ F.Reachable i j) : forestPairWeight F u i j = 0 := by
  have hij : i ≠ j := fun h ↦ hr (h ▸ Reachable.refl i); simp [forestPairWeight, hij, hr]

/-- Symmetry of `SimpleGraph.forestPairWeight` in `(i, j)`. -/
theorem forestPairWeight_symm (F : SimpleGraph V) (u : offDiagSym2 V → ℝ) (i j : V) :
    forestPairWeight F u i j = forestPairWeight F u j i := by
  by_cases hij : i = j
  · subst hij; rfl
  · have hji : j ≠ i := Ne.symm hij
    by_cases h : F.IsAcyclic ∧ F.Reachable i j
    · rw [forestPairWeight_of_ne_of_reachable h.1 u hij h.2,
        forestPairWeight_of_ne_of_reachable h.1 u hji h.2.symm]
      congr 1; exact forestPathEdges_symm F i j
    · have h' : ¬ (F.IsAcyclic ∧ F.Reachable j i) := fun ⟨hF, hr⟩ ↦ h ⟨hF, hr.symm⟩
      simp [forestPairWeight, hij, hji, h, h']

/-- On an edge of an acyclic graph `F`, `forestPairWeight F u i j` equals `u ⟨s(i, j), _⟩`. -/
theorem forestPairWeight_adj_of_isAcyclic {F : SimpleGraph V} (hF : F.IsAcyclic)
    (u : offDiagSym2 V → ℝ) {i j : V} (hadj : F.Adj i j) :
    forestPairWeight F u i j = u ⟨s(i, j), mk_mem_offDiagSym2.mpr hadj.ne⟩ := by
  rw [forestPairWeight_of_ne_of_reachable hF u hadj.ne hadj.reachable]
  simp [forestPathEdges_of_adj hF hadj]

/-- `forestPairWeight F u` depends on `u` only through `forestEdgeFinset F`. -/
theorem forestPairWeight_congr_forestEdgeFinset {F : SimpleGraph V} {u₁ u₂ : offDiagSym2 V → ℝ}
    (hu : ∀ e ∈ forestEdgeFinset F, u₁ e = u₂ e) (i j : V) :
    forestPairWeight F u₁ i j = forestPairWeight F u₂ i j := by
  by_cases hij : i = j
  · simp [hij]
  · by_cases h : F.IsAcyclic ∧ F.Reachable i j
    · rw [forestPairWeight_of_ne_of_reachable h.1 u₁ hij h.2,
        forestPairWeight_of_ne_of_reachable h.1 u₂ hij h.2]
      exact Finset.inf'_congr (forestPathEdges_nonempty h.1 h.2 hij) rfl
        fun e he ↦ hu e (forestPathEdges_subset_forestEdgeFinset F i j he)
    · simp [forestPairWeight, hij, h]

private lemma continuous_finset_inf' {α ι : Type*} [TopologicalSpace α] {s : Finset ι}
    (hs : s.Nonempty) {g : ι → α → ℝ} (hg : ∀ i ∈ s, Continuous (g i)) :
    Continuous fun a ↦ s.inf' hs (fun i ↦ g i a) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simpa using hg i (mem_singleton_self i)
  | cons i t _ hne ih => simpa only [inf'_cons hne] using
      (hg i (mem_cons_self i t)).min (ih fun j hj ↦ hg j (mem_cons_of_mem hj))

/-- `u ↦ forestPairWeight F u i j` is continuous on `offDiagSym2 V → ℝ`. -/
theorem continuous_forestPairWeight (F : SimpleGraph V) (i j : V) :
    Continuous fun u : offDiagSym2 V → ℝ ↦ forestPairWeight F u i j := by
  by_cases hij : i = j
  · simpa [hij] using continuous_const
  · by_cases h : F.IsAcyclic ∧ F.Reachable i j
    · simp only [forestPairWeight_of_ne_of_reachable h.1 _ hij h.2]
      exact continuous_finset_inf' _ fun e _ ↦ continuous_apply e
    · simpa [forestPairWeight, hij, h] using continuous_const

/-- Off-diagonal forest weakening map `offDiagSym2 V → ℝ` induced by `forestPairWeight F u`. -/
noncomputable def forestOffDiag (F : SimpleGraph V) (u : offDiagSym2 V → ℝ)
    (e : offDiagSym2 V) : ℝ := Sym2.lift ⟨forestPairWeight F u, forestPairWeight_symm F u⟩ e.1

theorem forestOffDiag_def (F : SimpleGraph V) (u : offDiagSym2 V → ℝ) :
    forestOffDiag F u =
      fun e ↦ Sym2.lift ⟨forestPairWeight F u, forestPairWeight_symm F u⟩ e.1 := by rfl

@[simp, grind =] theorem forestOffDiag_mk (F : SimpleGraph V) (u : offDiagSym2 V → ℝ) {i j : V}
    (h : s(i, j) ∈ offDiagSym2 V) :
    forestOffDiag F u ⟨s(i, j), h⟩ = forestPairWeight F u i j := by rfl

/-- On an edge of an acyclic graph `F`, `forestOffDiag F u` reproduces `u`. -/
theorem forestOffDiag_of_mem_forestEdgeFinset {F : SimpleGraph V} (hF : F.IsAcyclic)
    (u : offDiagSym2 V → ℝ) {e : offDiagSym2 V} (he : e ∈ forestEdgeFinset F) :
    forestOffDiag F u e = u e := by
  obtain ⟨e₀, hnd⟩ := e; induction e₀ using Sym2.ind with | _ i j =>
    exact forestPairWeight_adj_of_isAcyclic hF u ((F.mem_edgeSet).mp (mem_forestEdgeFinset.mp he))

@[simp] theorem forestOffDiag_bot (u : offDiagSym2 V → ℝ) :
    forestOffDiag (⊥ : SimpleGraph V) u = 0 := by
  ext ⟨e₀, hnd⟩; induction e₀ using Sym2.ind with | _ i j =>
    exact forestPairWeight_of_not_reachable u (by simp [mk_mem_offDiagSym2.mp hnd])

/-- `forestOffDiag F u` depends on `u` only through `forestEdgeFinset F`. -/
theorem forestOffDiag_congr_forestEdgeFinset {F : SimpleGraph V} {u₁ u₂ : offDiagSym2 V → ℝ}
    (hu : ∀ e ∈ forestEdgeFinset F, u₁ e = u₂ e) : forestOffDiag F u₁ = forestOffDiag F u₂ := by
  ext ⟨e₀, _⟩; induction e₀ using Sym2.ind with | _ i j =>
    exact forestPairWeight_congr_forestEdgeFinset hu i j

/-- `u ↦ forestOffDiag F u` is continuous on `(offDiagSym2 V → ℝ)`. -/
theorem continuous_forestOffDiag (F : SimpleGraph V) :
    Continuous (forestOffDiag F : (offDiagSym2 V → ℝ) → (offDiagSym2 V → ℝ)) := by
  refine continuous_pi fun ⟨e₀, _⟩ ↦ ?_
  induction e₀ using Sym2.ind with | _ i j => exact continuous_forestPairWeight F i j

/-- The `V × V` **forest interpolation matrix** $W^F(u)$ with unit diagonal and off-diagonal
entries given by the minimum edge parameter along unique `F`-paths. -/
noncomputable def forestMatrix (F : SimpleGraph V) (u : offDiagSym2 V → ℝ) : Matrix V V ℝ :=
  Matrix.of (forestPairWeight F u)

theorem forestMatrix_def (F : SimpleGraph V) (u : offDiagSym2 V → ℝ) :
    forestMatrix F u = Matrix.of (forestPairWeight F u) := by rfl

@[simp, grind =] theorem forestMatrix_apply (F : SimpleGraph V) (u : offDiagSym2 V → ℝ)
    (i j : V) : forestMatrix F u i j = forestPairWeight F u i j := by rfl

@[grind =] theorem forestMatrix_diag (F : SimpleGraph V) (u : offDiagSym2 V → ℝ) (i : V) :
    forestMatrix F u i i = 1 := forestPairWeight_self F u i

/-- Off-diagonal entries of `forestMatrix F u` agree with `forestOffDiag F u`. -/
theorem forestMatrix_of_ne (F : SimpleGraph V) (u : offDiagSym2 V → ℝ) {i j : V} (hij : i ≠ j) :
    forestMatrix F u i j = forestOffDiag F u ⟨s(i, j), mk_mem_offDiagSym2.mpr hij⟩ := by rfl

/-- `SimpleGraph.forestMatrix F u` is always symmetric. -/
theorem isSymm_forestMatrix (F : SimpleGraph V) (u : offDiagSym2 V → ℝ) :
    (forestMatrix F u).IsSymm := by ext i j; exact forestPairWeight_symm F u j i

@[simp] theorem forestMatrix_bot (u : offDiagSym2 V → ℝ) :
    forestMatrix (⊥ : SimpleGraph V) u = (1 : Matrix V V ℝ) := by
  ext i j; by_cases hij : i = j
  · subst hij; simp
  · have hnr : ¬ (⊥ : SimpleGraph V).Reachable i j := by simp [hij]
    simp [hij, forestPairWeight_of_not_reachable u hnr]

end ForestWeights

/-! ### 3. Block-Diagonal Component Structure and Positive Semidefiniteness -/

section PosSemidefAndBlocks

private noncomputable def reachabilityMatrix {W : Type*} (H : SimpleGraph W) : Matrix W W ℝ :=
  Matrix.of fun i j ↦ @ite ℝ (H.Reachable i j) (Classical.propDecidable _) 1 0

private lemma posSemidef_reachabilityMatrix {W : Type*} [Finite W] (H : SimpleGraph W) :
    (reachabilityMatrix H).PosSemidef := by
  classical
  cases nonempty_fintype W; rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; simp only [Matrix.conjTranspose_apply, star_trivial, reachabilityMatrix,
    Matrix.of_apply]; exact if_congr ⟨Reachable.symm, Reachable.symm⟩ rfl rfl, fun x ↦ ?_⟩
  have hquad : star x ⬝ᵥ (reachabilityMatrix H).mulVec x = ∑ c : H.ConnectedComponent,
      (∑ i ∈ Finset.univ.filter (fun i : W ↦ H.connectedComponentMk i = c), x i) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, reachabilityMatrix, Matrix.of_apply, Pi.star_apply,
      star_trivial, Finset.mul_sum]
    rw [← Finset.sum_fiberwise_of_maps_to (g := H.connectedComponentMk) (fun _ _ ↦ mem_univ _)]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hic : H.connectedComponentMk i = c := (Finset.mem_filter.mp hi).2
    have hterm : ∀ j : W,
        x i * ((@ite ℝ (H.Reachable i j) (Classical.propDecidable _) 1 0) * x j) =
          if H.Reachable i j then x i * x j else 0 := fun _ ↦ by split_ifs <;> ring
    rw [Finset.mul_sum]; simp_rw [hterm, ← Finset.sum_filter]
    exact Finset.sum_congr (by ext j; simp [← ConnectedComponent.eq, hic, eq_comm]) fun _ _ ↦ rfl
  rw [hquad]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma posSemidef_smul_real {W : Type*} [Finite W] {M : Matrix W W ℝ}
    (hM : M.PosSemidef) {a : ℝ} (ha : 0 ≤ a) : (a • M).PosSemidef := by
  cases nonempty_fintype W; rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hM ⊢
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    simpa [Matrix.conjTranspose_apply] using congrArg (a * ·) (congrFun (congrFun hM.1 i) j)
  · rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]; exact mul_nonneg ha (hM.2 x)

/-- Canonical bijection between `(c : F.ConnectedComponent) × c.supp` and `W`. -/
def sigmaConnectedComponentEquiv {W : Type*} (F : SimpleGraph W) :
    (Σ c : F.ConnectedComponent, c.supp) ≃ W where
  toFun p := p.2.1
  invFun v := ⟨F.connectedComponentMk v, ⟨v, (ConnectedComponent.mem_supp_iff _ v).mpr rfl⟩⟩
  left_inv := by
    rintro ⟨c, ⟨v, hv⟩⟩
    have hc : F.connectedComponentMk v = c := (ConnectedComponent.mem_supp_iff c v).mp hv
    subst hc; rfl
  right_inv _ := rfl

theorem sigmaConnectedComponentEquiv_def {W : Type*} (F : SimpleGraph W) :
    ⇑(sigmaConnectedComponentEquiv F) = fun p ↦ p.2.1 := by rfl

@[simp, grind =] theorem sigmaConnectedComponentEquiv_apply {W : Type*} (F : SimpleGraph W)
    (p : Σ c : F.ConnectedComponent, c.supp) : sigmaConnectedComponentEquiv F p = p.2.1 := by rfl

@[simp, grind =] theorem sigmaConnectedComponentEquiv_symm_apply {W : Type*} (F : SimpleGraph W)
    (v : W) : (sigmaConnectedComponentEquiv F).symm v =
      ⟨F.connectedComponentMk v, ⟨v, (ConnectedComponent.mem_supp_iff _ v).mpr rfl⟩⟩ := by rfl

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `forestMatrix F u` vanishes between vertices in distinct connected components of `F`. -/
theorem forestMatrix_eq_zero_of_not_reachable {F : SimpleGraph V} (u : offDiagSym2 V → ℝ)
    {i j : V} (h : ¬ F.Reachable i j) : forestMatrix F u i j = 0 :=
  forestPairWeight_of_not_reachable u h

/-- The principal submatrix of `forestMatrix F u` on `c.supp` for `c : F.ConnectedComponent`. -/
noncomputable def componentForestMatrix (F : SimpleGraph V) (u : offDiagSym2 V → ℝ)
    (c : F.ConnectedComponent) : Matrix c.supp c.supp ℝ :=
  (forestMatrix F u).submatrix Subtype.val Subtype.val

theorem componentForestMatrix_def (F : SimpleGraph V) (u : offDiagSym2 V → ℝ)
    (c : F.ConnectedComponent) :
    componentForestMatrix F u c = (forestMatrix F u).submatrix Subtype.val Subtype.val := by rfl

@[simp, grind =] theorem componentForestMatrix_apply (F : SimpleGraph V) (u : offDiagSym2 V → ℝ)
    (c : F.ConnectedComponent) (i j : c.supp) :
    componentForestMatrix F u c i j = forestMatrix F u i.1 j.1 := by rfl

/-- Reindexing `forestMatrix F u` along `sigmaConnectedComponentEquiv F` puts it in exact
block-diagonal form over the connected components of `F`. -/
theorem submatrix_sigmaConnectedComponentEquiv_forestMatrix (F : SimpleGraph V)
    [DecidableEq F.ConnectedComponent] (u : offDiagSym2 V → ℝ) :
    (forestMatrix F u).submatrix (sigmaConnectedComponentEquiv F)
        (sigmaConnectedComponentEquiv F) =
      Matrix.blockDiagonal' (componentForestMatrix F u) := by
  ext ⟨c₁, i, hi⟩ ⟨c₂, j, hj⟩; by_cases hc : c₁ = c₂
  · subst hc; simp [Matrix.blockDiagonal'_apply]
  · have hij_cc : F.connectedComponentMk i ≠ F.connectedComponentMk j := by
      rwa [(ConnectedComponent.mem_supp_iff c₁ i).mp hi,
        (ConnectedComponent.mem_supp_iff c₂ j).mp hj]
    simp [Matrix.blockDiagonal'_apply, hc,
      forestPairWeight_of_not_reachable u (fun hr ↦ hij_cc (ConnectedComponent.eq.mpr hr))]

/-- The determinant of `forestMatrix F u` factors over the connected components of `F`. -/
theorem det_forestMatrix_eq_prod_connectedComponent (F : SimpleGraph V)
    [Fintype F.ConnectedComponent] [∀ c : F.ConnectedComponent, Fintype c.supp]
    (u : offDiagSym2 V → ℝ) :
    (forestMatrix F u).det = ∏ c : F.ConnectedComponent, (componentForestMatrix F u c).det := by
  classical
  convert (Matrix.det_submatrix_equiv_self (sigmaConnectedComponentEquiv F)
    (forestMatrix F u)).symm.trans ?_
  rw [submatrix_sigmaConnectedComponentEquiv_forestMatrix, Matrix.det_blockDiagonal']

/-- When `F` is acyclic and `u` takes values in `[0, 1]` on `F.edgeSet`, every entry of
`forestMatrix F u` lies in `[0, 1]`. -/
theorem forestMatrix_entry_mem_Icc {F : SimpleGraph V} (hF : F.IsAcyclic)
    {u : offDiagSym2 V → ℝ} (hu : ∀ e, e.1 ∈ F.edgeSet → u e ∈ Set.Icc (0 : ℝ) 1) (i j : V) :
    forestMatrix F u i j ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hij : i = j
  · subst hij; simp
  · by_cases hr : F.Reachable i j
    · rw [forestMatrix_apply, forestPairWeight_of_ne_of_reachable hF u hij hr]
      obtain ⟨e₀, he₀, hmin⟩ := Finset.exists_mem_eq_inf' (forestPathEdges_nonempty hF hr hij) u
      rw [hmin]; exact hu e₀ (mem_forestEdgeFinset.mp
        (forestPathEdges_subset_forestEdgeFinset F i j he₀))
    · rw [forestMatrix_eq_zero_of_not_reachable u hr]; simp

private def thresholdSubgraph (F : SimpleGraph V) (u : offDiagSym2 V → ℝ) (τ : ℝ) :
    SimpleGraph V where
  Adj i j := ∃ hij : i ≠ j, F.Adj i j ∧ τ ≤ u ⟨s(i, j), mk_mem_offDiagSym2.mpr hij⟩
  symm := ⟨fun _ _ ⟨hij, hadj, hτ⟩ ↦ ⟨hij.symm, hadj.symm, by
    convert hτ using 2; exact Subtype.ext Sym2.eq_swap⟩⟩
  loopless := ⟨fun _ ⟨hii, _⟩ ↦ hii rfl⟩

private lemma thresholdSubgraph_le (F : SimpleGraph V) (u : offDiagSym2 V → ℝ) (τ : ℝ) :
    thresholdSubgraph F u τ ≤ F := fun _ _ ⟨_, hadj, _⟩ ↦ hadj

private lemma mem_edgeSet_thresholdSubgraph (F : SimpleGraph V) (u : offDiagSym2 V → ℝ)
    (τ : ℝ) (e : offDiagSym2 V) :
    e.1 ∈ (thresholdSubgraph F u τ).edgeSet ↔ e.1 ∈ F.edgeSet ∧ τ ≤ u e := by
  obtain ⟨e₀, hnd⟩ := e
  induction e₀ using Sym2.ind with | _ i j => simp [thresholdSubgraph, mk_mem_offDiagSym2.mp hnd]

private lemma reachable_thresholdSubgraph_iff {F : SimpleGraph V} (hF : F.IsAcyclic)
    (u : offDiagSym2 V → ℝ) {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ ≤ 1) (i j : V) :
    (thresholdSubgraph F u τ).Reachable i j ↔ τ ≤ forestMatrix F u i j := by
  by_cases hij : i = j
  · subst hij; simp [hτ₁]
  · by_cases hr : F.Reachable i j
    · rw [forestMatrix_apply, forestPairWeight_of_ne_of_reachable hF u hij hr, Finset.le_inf'_iff]
      refine ⟨fun hrτ e he ↦ ?_, fun hall ↦ ?_⟩
      · let q := hrτ.some.toPath
        have he_edges : e.1 ∈ q.1.edges := by
          simpa using (mem_forestPathEdges_of_isPath hF
            (q.2.mapLe (thresholdSubgraph_le F u τ))).mp he
        exact ((mem_edgeSet_thresholdSubgraph F u τ e).mp
          (q.1.edges_subset_edgeSet he_edges)).2
      · let p := hr.some.toPath
        refine ⟨p.1.transfer (thresholdSubgraph F u τ) fun e₀ he₀ ↦ ?_⟩
        let e : offDiagSym2 V :=
          ⟨e₀, mem_offDiagSym2.mpr (F.not_isDiag_of_mem_edgeSet (p.1.edges_subset_edgeSet he₀))⟩
        exact (mem_edgeSet_thresholdSubgraph F u τ e).mpr
          ⟨p.1.edges_subset_edgeSet he₀, hall e ((mem_forestPathEdges_of_isPath hF p.2).mpr he₀)⟩
    · refine ⟨fun hrτ ↦ absurd (hrτ.mono (thresholdSubgraph_le F u τ)) hr, ?_⟩
      rw [forestMatrix_eq_zero_of_not_reachable u hr]
      exact fun hle ↦ absurd (lt_of_lt_of_le hτ₀ hle) (lt_irrefl 0)

/-- **Covariance positivity of forest interpolation**: for any acyclic graph `F` and edge
parameters `u` taking values in `[0, 1]` on `F.edgeSet`, the forest interpolation matrix
`forestMatrix F u` is positive semidefinite. -/
theorem posSemidef_forestMatrix {F : SimpleGraph V} (hF : F.IsAcyclic)
    {u : offDiagSym2 V → ℝ} (hu : ∀ e, e.1 ∈ F.edgeSet → u e ∈ Set.Icc (0 : ℝ) 1) :
    (forestMatrix F u).PosSemidef := by
  classical
  let S : Finset ℝ := insert 0 (insert 1 ((forestEdgeFinset F).image u))
  have h0S : (0 : ℝ) ∈ S := mem_insert_self 0 _
  have h1S : (1 : ℝ) ∈ S := mem_insert_of_mem (mem_insert_self 1 _)
  have hS_bounds : ∀ s ∈ S, s ∈ Set.Icc (0 : ℝ) 1 := by
    intro s hs; simp only [S, mem_insert, mem_image] at hs
    rcases hs with rfl | rfl | ⟨e, he, rfl⟩
    · simp
    · simp
    · exact hu e (mem_forestEdgeFinset.mp he)
  let n : ℕ := S.card - 1
  have hcard : S.card = n + 1 := (Nat.sub_add_cancel (Finset.card_pos.mpr ⟨0, h0S⟩)).symm
  let g : Fin (n + 1) ≃o S := S.orderIsoOfFin hcard
  have hg0 : (g 0 : ℝ) = 0 := le_antisymm
    (by obtain ⟨k, hk⟩ := g.surjective ⟨0, h0S⟩
        exact (Subtype.coe_le_coe.mpr (g.monotone (Fin.zero_le k))).trans_eq
          (congrArg Subtype.val hk))
    (hS_bounds _ (g 0).2).1
  have hdecomp : forestMatrix F u = ∑ r : Fin n, ((g r.succ : ℝ) - (g r.castSucc : ℝ)) •
      reachabilityMatrix (thresholdSubgraph F u (g r.succ)) := by
    ext i j; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, reachabilityMatrix,
      Matrix.of_apply]
    have hw_mem : forestMatrix F u i j ∈ S := by
      by_cases hij : i = j
      · subst hij; simpa using h1S
      · by_cases hr : F.Reachable i j
        · rw [forestMatrix_apply, forestPairWeight_of_ne_of_reachable hF u hij hr]
          obtain ⟨e₀, he₀, hmin⟩ :=
            Finset.exists_mem_eq_inf' (forestPathEdges_nonempty hF hr hij) u
          rw [hmin]; exact mem_insert_of_mem (mem_insert_of_mem
            (mem_image_of_mem u (forestPathEdges_subset_forestEdgeFinset F i j he₀)))
        · rw [forestMatrix_eq_zero_of_not_reachable u hr]; exact h0S
    obtain ⟨k, hk⟩ := g.surjective ⟨forestMatrix F u i j, hw_mem⟩
    have hwk : forestMatrix F u i j = (g k : ℝ) := (congrArg Subtype.val hk).symm
    have hcongr : ∀ r : Fin n, ((g r.succ : ℝ) - (g r.castSucc : ℝ)) *
          (@ite ℝ ((thresholdSubgraph F u (g r.succ)).Reachable i j)
            (Classical.propDecidable _) 1 0) =
        if r.val < k.val then (g r.succ : ℝ) - (g r.castSucc : ℝ) else 0 := fun r ↦ by
      have hpos : 0 < (g r.succ : ℝ) := by
        rw [← hg0]; exact Subtype.coe_lt_coe.mpr (g.strictMono (Fin.succ_pos r))
      have hiff : (thresholdSubgraph F u (g r.succ)).Reachable i j ↔ r.val < k.val := by
        rw [reachable_thresholdSubgraph_iff hF u hpos (hS_bounds _ (g r.succ).2).2 i j, hwk,
          Subtype.coe_le_coe, g.le_iff_le, Fin.le_def, Fin.val_succ, Nat.add_one_le_iff]
      by_cases hrk : r.val < k.val <;> simp [hiff, hrk]
    simp_rw [hcongr]
    let f_seq : ℕ → ℝ := fun m ↦ if hm : m < n + 1 then (g ⟨m, hm⟩ : ℝ) else 0
    have hsum_eq :
        (∑ r : Fin n, if r.val < k.val then (g r.succ : ℝ) - (g r.castSucc : ℝ) else 0) =
          ∑ m ∈ Finset.range k.val, (f_seq (m + 1) - f_seq m) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun r _ ↦ r.val)
        (fun r hr ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hr).2)
        (fun _ _ _ _ h ↦ Fin.ext h) (fun m hm ↦ ?_) fun r _ ↦ ?_
      · have hmk : m < k.val := Finset.mem_range.mp hm
        exact ⟨⟨m, Nat.lt_of_lt_of_le hmk (Nat.le_of_lt_succ k.isLt)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmk⟩, rfl⟩
      · simp only [f_seq, Nat.succ_lt_succ r.isLt, Nat.lt_succ_of_lt r.isLt, ↓reduceDIte]; rfl
    have hfk : f_seq k.val = (g k : ℝ) := by simp only [f_seq, k.isLt, ↓reduceDIte]
    have hf0 : f_seq 0 = 0 := by simpa [f_seq] using hg0
    rw [hsum_eq, Finset.sum_range_sub, hfk, hf0, sub_zero]; exact hwk
  rw [hdecomp]
  exact Finset.sum_induction _ (fun M : Matrix V V ℝ ↦ M.PosSemidef)
    (fun _ _ hA hB ↦ hA.add hB) Matrix.PosSemidef.zero fun r _ ↦
    posSemidef_smul_real (posSemidef_reachabilityMatrix _)
      (sub_nonneg.mpr (Subtype.coe_le_coe.mpr (g.monotone (Fin.castSucc_le_succ r))))

/-- Every connected-component block `componentForestMatrix F u c` is positive semidefinite when
`F` is acyclic and `u` takes values in `[0, 1]` on `F.edgeSet`. -/
theorem posSemidef_componentForestMatrix {F : SimpleGraph V} (hF : F.IsAcyclic)
    {u : offDiagSym2 V → ℝ} (hu : ∀ e, e.1 ∈ F.edgeSet → u e ∈ Set.Icc (0 : ℝ) 1)
    (c : F.ConnectedComponent) : (componentForestMatrix F u c).PosSemidef :=
  (posSemidef_forestMatrix hF hu).submatrix Subtype.val

end PosSemidefAndBlocks

/-! ### 4. Mixed Partial Derivatives and the BKAR Forest Formula -/

section MixedPartial

variable {ι : Type*} [DecidableEq ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Iterated first-order partial derivative $\partial^S f(x)$ along `S : Finset ι`. -/
noncomputable def mixedPartial (S : Finset ι) (f : (ι → ℝ) → E) (x : ι → ℝ) : E :=
  S.toList.foldr (fun i g y ↦ fderiv ℝ g y (Pi.single i 1)) f x

theorem mixedPartial_def (S : Finset ι) (f : (ι → ℝ) → E) (x : ι → ℝ) :
    mixedPartial S f x = S.toList.foldr (fun i g y ↦ fderiv ℝ g y (Pi.single i 1)) f x := by rfl

@[simp, grind =] theorem mixedPartial_empty (f : (ι → ℝ) → E) (x : ι → ℝ) :
    mixedPartial ∅ f x = f x := by simp [mixedPartial]

/-- Single-coordinate mixed partial agrees with directional `fderiv` along `Pi.single i 1`. -/
theorem mixedPartial_singleton (i : ι) (f : (ι → ℝ) → E) (x : ι → ℝ) :
    mixedPartial {i} f x = fderiv ℝ f x (Pi.single i 1) := by simp [mixedPartial]

variable [Fintype ι]

private lemma contDiff_foldr_coordPartial (L : List ι) {f : (ι → ℝ) → E}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (L.foldr (fun i g y ↦ fderiv ℝ g y (Pi.single i 1)) f) := by
  induction L with
  | nil => exact hf
  | cons i _ ih => exact (ih.comp contDiff_snd).fderiv_apply contDiff_id contDiff_const (by simp)

private lemma coordPartial_comm (i j : ι) {g : (ι → ℝ) → E} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ g y (Pi.single j 1)) x (Pi.single i 1)) =
      fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ g y (Pi.single i 1)) x (Pi.single j 1) := by
  ext x
  have hd : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp) x
  have heval : ∀ u v : ι → ℝ,
      fderiv ℝ (fun y ↦ fderiv ℝ g y v) x u = fderiv ℝ (fderiv ℝ g) x u v := fun u v ↦
    congrFun (congrArg DFunLike.coe
      (((ContinuousLinearMap.apply ℝ E v).hasFDerivAt.comp x hd.hasFDerivAt).fderiv)) u
  rw [heval, heval]
  exact (hg.contDiffAt.isSymmSndFDerivAt (by simp)).eq (Pi.single i 1) (Pi.single j 1)

private lemma foldr_coordPartial_perm {L₁ L₂ : List ι} (hp : L₁.Perm L₂) {f : (ι → ℝ) → E}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    L₁.foldr (fun i g y ↦ fderiv ℝ g y (Pi.single i 1)) f =
      L₂.foldr (fun i g y ↦ fderiv ℝ g y (Pi.single i 1)) f := by
  induction hp with
  | nil => rfl
  | cons i _ ih => simp only [List.foldr_cons, ih]
  | swap i j L => exact coordPartial_comm j i (contDiff_foldr_coordPartial L hf)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Smoothness of `SimpleGraph.mixedPartial S f` for smooth `f`. -/
theorem contDiff_mixedPartial (S : Finset ι) {f : (ι → ℝ) → E} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (mixedPartial S f) := contDiff_foldr_coordPartial S.toList hf

/-- Continuity of `SimpleGraph.mixedPartial S f` for smooth `f`. -/
theorem continuous_mixedPartial (S : Finset ι) {f : (ι → ℝ) → E} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    Continuous (mixedPartial S f) := (contDiff_mixedPartial S hf).continuous

/-- Inserting `i ∉ S` differentiates `mixedPartial S f` in direction `Pi.single i 1`. -/
theorem mixedPartial_insert {S : Finset ι} {i : ι} (hi : i ∉ S) {f : (ι → ℝ) → E}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (x : ι → ℝ) :
    mixedPartial (insert i S) f x = fderiv ℝ (mixedPartial S f) x (Pi.single i 1) :=
  congrFun (foldr_coordPartial_perm (Finset.toList_insert hi) hf) x

end MixedPartial

section BKARFormula

private lemma intervalIntegral_finset_sum_aux {α E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (s : Finset α) {g : α → ℝ → E} {a b : ℝ}
    (hg : ∀ i ∈ s, IntervalIntegrable (g i) volume a b) :
    IntervalIntegrable (fun t ↦ ∑ i ∈ s, g i t) volume a b ∧
      ∫ t in a..b, (∑ i ∈ s, g i t) = ∑ i ∈ s, ∫ t in a..b, g i t := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i t _ ih =>
    obtain ⟨hint, heq⟩ := ih fun j hj ↦ hg j (mem_cons_of_mem hj); simp_rw [Finset.sum_cons]
    exact ⟨(hg i (mem_cons_self i t)).add hint,
      (intervalIntegral.integral_add (hg i (mem_cons_self i t)) hint).trans (by rw [heq])⟩

private lemma bochner_integral_finset_sum_aux {α X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure X} (s : Finset α) {g : α → X → E}
    (hg : ∀ i ∈ s, Integrable (g i) μ) : Integrable (fun x ↦ ∑ i ∈ s, g i x) μ ∧
      ∫ x, (∑ i ∈ s, g i x) ∂μ = ∑ i ∈ s, ∫ x, g i x ∂μ := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i t _ ih =>
    obtain ⟨hint, heq⟩ := ih fun j hj ↦ hg j (mem_cons_of_mem hj); simp_rw [Finset.sum_cons]
    exact ⟨(hg i (mem_cons_self i t)).add hint,
      (integral_add (hg i (mem_cons_self i t)) hint).trans (by rw [heq])⟩

variable {V : Type*} [Fintype V] [DecidableEq V]

private def graphOfList (L : List (offDiagSym2 V)) : SimpleGraph V :=
  L.foldr (fun e G ↦ SimpleGraph.fromEdgeSet {e.1} ⊔ G) ⊥

private lemma mem_edgeSet_fromEdgeSet_offDiag (e : offDiagSym2 V) (x : Sym2 V) :
    x ∈ (SimpleGraph.fromEdgeSet {e.1}).edgeSet ↔ x = e.1 := by
  rw [edgeSet_fromEdgeSet]; exact ⟨fun hx ↦ hx.1, fun h ↦ ⟨h, h.symm ▸ mem_offDiagSym2.mp e.2⟩⟩

private lemma forestEdgeFinset_sup_fromEdgeSet (G : SimpleGraph V) (e : offDiagSym2 V) :
    forestEdgeFinset (G ⊔ SimpleGraph.fromEdgeSet {e.1}) = insert e (forestEdgeFinset G) := by
  ext a; simp only [mem_forestEdgeFinset, edgeSet_sup, Set.mem_union,
    mem_edgeSet_fromEdgeSet_offDiag, Finset.mem_insert, Subtype.ext_iff]; tauto

private lemma forestEdgeFinset_graphOfList (L : List (offDiagSym2 V)) :
    forestEdgeFinset (graphOfList L) = L.toFinset := by
  induction L with
  | nil => simp [graphOfList]
  | cons e L ih =>
    change forestEdgeFinset (SimpleGraph.fromEdgeSet {e.1} ⊔ graphOfList L) = (e :: L).toFinset
    rw [sup_comm, forestEdgeFinset_sup_fromEdgeSet, ih, List.toFinset_cons]

private lemma graphOfList_eq_iff {L : List (offDiagSym2 V)} {F : SimpleGraph V} :
    graphOfList L = F ↔ L.toFinset = forestEdgeFinset F := by
  refine ⟨fun h ↦ h ▸ (forestEdgeFinset_graphOfList L).symm, fun h ↦ ?_⟩
  rw [← edgeSet_inj]; ext x; by_cases hdiag : x.IsDiag
  · exact ⟨fun hx ↦ absurd hdiag ((graphOfList L).not_isDiag_of_mem_edgeSet hx),
      fun hx ↦ absurd hdiag (F.not_isDiag_of_mem_edgeSet hx)⟩
  · let ex : offDiagSym2 V := ⟨x, mem_offDiagSym2.mpr hdiag⟩
    change ex.1 ∈ (graphOfList L).edgeSet ↔ ex.1 ∈ F.edgeSet
    rw [← mem_forestEdgeFinset, ← mem_forestEdgeFinset, forestEdgeFinset_graphOfList, h]

private def edgeEndpointsReachable (G : SimpleGraph V) (e : offDiagSym2 V) : Prop :=
  Sym2.lift ⟨G.Reachable, fun _ _ ↦ propext ⟨Reachable.symm, Reachable.symm⟩⟩ e.1

private noncomputable def unreachedEdges (G : SimpleGraph V) : Finset (offDiagSym2 V) :=
  (Set.toFinite {e : offDiagSym2 V | ¬ edgeEndpointsReachable G e}).toFinset

private lemma mem_unreachedEdges {G : SimpleGraph V} {e : offDiagSym2 V} :
    e ∈ unreachedEdges G ↔ ¬ edgeEndpointsReachable G e := by simp [unreachedEdges]

private lemma notMem_forestEdgeFinset_of_mem_unreachedEdges {G : SimpleGraph V}
    {e : offDiagSym2 V} (he : e ∈ unreachedEdges G) : e ∉ forestEdgeFinset G := by
  obtain ⟨e₀, _⟩ := e; induction e₀ using Sym2.ind with | _ a b =>
    exact fun hmem ↦ (mem_unreachedEdges.mp he)
      (((G.mem_edgeSet).mp (mem_forestEdgeFinset.mp hmem)).reachable)

private lemma deleteEdges_sup_fromEdgeSet {G : SimpleGraph V} {e : offDiagSym2 V}
    (hne : e ∉ forestEdgeFinset G) :
    (G ⊔ SimpleGraph.fromEdgeSet {e.1}).deleteEdges {e.1} = G := by
  rw [← edgeSet_inj, edgeSet_deleteEdges, edgeSet_sup]; ext x
  simp only [Set.mem_sdiff, Set.mem_union, mem_edgeSet_fromEdgeSet_offDiag, Set.mem_singleton_iff]
  refine ⟨fun ⟨h, hxne⟩ ↦ h.resolve_right hxne, fun hx ↦ ⟨Or.inl hx, ?_⟩⟩
  rintro rfl; exact hne (mem_forestEdgeFinset.mpr hx)

private lemma isAcyclic_sup_fromEdgeSet {G : SimpleGraph V} (hG : G.IsAcyclic)
    {e : offDiagSym2 V} (he : e ∈ unreachedEdges G) :
    (G ⊔ SimpleGraph.fromEdgeSet {e.1}).IsAcyclic := by
  let G' := G ⊔ SimpleGraph.fromEdgeSet {e.1}
  have hbridge : G'.IsBridge e.1 := by
    obtain ⟨e₀, _⟩ := e; induction e₀ using Sym2.ind with | _ a b =>
      rw [isBridge_iff,
        deleteEdges_sup_fromEdgeSet (notMem_forestEdgeFinset_of_mem_unreachedEdges he)]
      exact mem_unreachedEdges.mp he
  intro v c hc
  have hno_e : e.1 ∉ c.edges := hbridge.notMem_edges_of_isCycle hc
  have hcG : ∀ x ∈ c.edges, x ∈ G.edgeSet := fun x hx ↦ by
    have hx' : x ∈ G'.edgeSet := c.edges_subset_edgeSet hx
    rw [edgeSet_sup, Set.mem_union, mem_edgeSet_fromEdgeSet_offDiag] at hx'
    exact hx'.resolve_right fun hxe ↦ hno_e (hxe ▸ hx)
  exact hG (c.transfer G hcG) (hc.transfer hcG)

private lemma card_sdiff_sup_fromEdgeSet_le {n : ℕ} {G : SimpleGraph V} {e : offDiagSym2 V}
    (hne : e ∉ forestEdgeFinset G)
    (hcard : Fintype.card (offDiagSym2 V) - (forestEdgeFinset G).card ≤ n + 1) :
    Fintype.card (offDiagSym2 V) -
      (forestEdgeFinset (G ⊔ SimpleGraph.fromEdgeSet {e.1})).card ≤ n := by
  rw [forestEdgeFinset_sup_fromEdgeSet, Finset.card_insert_of_notMem hne]
  have hlt : (forestEdgeFinset G).card < Fintype.card (offDiagSym2 V) :=
    Finset.card_lt_card (Finset.ssubset_univ_iff.mpr fun hu ↦ hne (by simp [hu]))
  omega

private noncomputable def kruskalPoint (G : SimpleGraph V) (u : offDiagSym2 V → ℝ)
    (s : ℝ) (e : offDiagSym2 V) : ℝ :=
  @ite ℝ (edgeEndpointsReachable G e) (Classical.propDecidable _) (forestOffDiag G u e) s

private lemma kruskalPoint_zero (G : SimpleGraph V) (u : offDiagSym2 V → ℝ) :
    kruskalPoint G u 0 = forestOffDiag G u := by
  ext ⟨e₀, _⟩; induction e₀ using Sym2.ind with | _ i j =>
    by_cases hr : G.Reachable i j <;>
      simp [kruskalPoint, edgeEndpointsReachable, hr, forestPairWeight_of_not_reachable]

private lemma kruskalPoint_bot_one : kruskalPoint (⊥ : SimpleGraph V) 0 1 = fun _ ↦ 1 := by
  ext ⟨e₀, hnd⟩; induction e₀ using Sym2.ind with | _ i j =>
    have hnr : ¬ (⊥ : SimpleGraph V).Reachable i j := by simp [mk_mem_offDiagSym2.mp hnd]
    simp [kruskalPoint, edgeEndpointsReachable, hnr]

private lemma kruskalPoint_step_eq {G : SimpleGraph V} (hG : G.IsAcyclic)
    {u : offDiagSym2 V → ℝ} {e₀ : offDiagSym2 V} (he₀ : e₀ ∈ unreachedEdges G) {s : ℝ}
    (hs : ∀ e ∈ forestEdgeFinset G, s ≤ u e) :
    kruskalPoint (G ⊔ SimpleGraph.fromEdgeSet {e₀.1}) (Function.update u e₀ s) s =
      kruskalPoint G u s := by
  set G' := G ⊔ SimpleGraph.fromEdgeSet {e₀.1}; set u' := Function.update u e₀ s
  have hG' : G'.IsAcyclic := isAcyclic_sup_fromEdgeSet hG he₀
  have he₀_notMem : e₀ ∉ forestEdgeFinset G := notMem_forestEdgeFinset_of_mem_unreachedEdges he₀
  ext ⟨p₀, hnd⟩; induction p₀ using Sym2.ind with | _ i j =>
    have hij : i ≠ j := mk_mem_offDiagSym2.mp hnd
    by_cases hr : G.Reachable i j
    · have hr' : G'.Reachable i j := hr.mono le_sup_left
      have hpath_eq : forestPathEdges G' i j = forestPathEdges G i j := by
        let p := hr.some.toPath; ext d
        rw [mem_forestPathEdges_of_isPath hG p.2,
          mem_forestPathEdges_of_isPath hG' (p.2.mapLe le_sup_left)]; simp
      have hreach_G : edgeEndpointsReachable G ⟨s(i, j), hnd⟩ := hr
      have hreach_G' : edgeEndpointsReachable G' ⟨s(i, j), hnd⟩ := hr'
      simp only [kruskalPoint, hreach_G, hreach_G', ↓reduceIte, forestOffDiag_mk,
        forestPairWeight_of_ne_of_reachable hG' u' hij hr',
        forestPairWeight_of_ne_of_reachable hG u hij hr]
      rw [Finset.inf'_congr (forestPathEdges_nonempty hG' hr' hij) hpath_eq (fun _ _ ↦ rfl)]
      exact Finset.inf'_congr (forestPathEdges_nonempty hG hr hij) rfl fun d hd ↦
        Function.update_of_ne
          (fun h : d = e₀ ↦ he₀_notMem (h ▸ forestPathEdges_subset_forestEdgeFinset G i j hd)) s u
    · have hnreach_G : ¬ edgeEndpointsReachable G ⟨s(i, j), hnd⟩ := hr
      by_cases hr' : G'.Reachable i j
      · have hreach_G' : edgeEndpointsReachable G' ⟨s(i, j), hnd⟩ := hr'
        simp only [kruskalPoint, hnreach_G, hreach_G', ↓reduceIte, forestOffDiag_mk,
          forestPairWeight_of_ne_of_reachable hG' u' hij hr']
        have he₀_mem : e₀ ∈ forestPathEdges G' i j := by
          by_contra hnot; let q := hr'.some.toPath
          refine hr ⟨q.1.transfer G fun x hx ↦ ?_⟩
          have hx' : x ∈ G'.edgeSet := q.1.edges_subset_edgeSet hx
          rw [edgeSet_sup, Set.mem_union, mem_edgeSet_fromEdgeSet_offDiag] at hx'
          refine hx'.resolve_right fun hxe₀ ↦ hnot ?_
          have hxeq : (⟨x, mem_offDiagSym2.mpr (G'.not_isDiag_of_mem_edgeSet
              (q.1.edges_subset_edgeSet hx))⟩ : offDiagSym2 V) = e₀ := Subtype.ext hxe₀
          exact hxeq ▸ (mem_forestPathEdges_of_isPath hG' q.2).mpr hx
        refine le_antisymm ((Finset.inf'_le u' he₀_mem).trans_eq (Function.update_self e₀ s u)) ?_
        rw [Finset.le_inf'_iff]; intro d hd
        rcases Finset.mem_insert.mp (forestEdgeFinset_sup_fromEdgeSet G e₀ ▸
            forestPathEdges_subset_forestEdgeFinset G' i j hd) with rfl | hdG
        · simp [u']
        · simpa [u', Function.update_of_ne (fun h : d = e₀ ↦ he₀_notMem (h ▸ hdG))] using hs d hdG
      · have hnreach_G' : ¬ edgeEndpointsReachable G' ⟨s(i, j), hnd⟩ := hr'
        simp [kruskalPoint, hnreach_G, hnreach_G']

private lemma ftc_kruskalPoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : (offDiagSym2 V → ℝ) → E} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (G : SimpleGraph V) (u : offDiagSym2 V → ℝ) (top : ℝ) :
    mixedPartial (forestEdgeFinset G) f (kruskalPoint G u top) =
      mixedPartial (forestEdgeFinset G) f (forestOffDiag G u) +
        ∑ e₀ ∈ unreachedEdges G, ∫ s in (0 : ℝ)..top,
          mixedPartial (forestEdgeFinset (G ⊔ SimpleGraph.fromEdgeSet {e₀.1})) f
            (kruskalPoint G u s) := by
  have hg := contDiff_mixedPartial (forestEdgeFinset G) hf
  let dir : offDiagSym2 V → ℝ := ∑ e₀ ∈ unreachedEdges G, Pi.single e₀ 1
  have hline : ∀ s : ℝ, kruskalPoint G u s = forestOffDiag G u + s • dir := fun s ↦ by
    ext e; by_cases hr : edgeEndpointsReachable G e
    · have hnot : e ∉ unreachedEdges G := by simp [mem_unreachedEdges, hr]
      simp [kruskalPoint, hr, dir, Finset.sum_apply, Pi.single_apply,
        Finset.sum_eq_zero fun x hx ↦ ite_eq_right_iff.mpr fun h : e = x ↦ absurd (h ▸ hx) hnot]
    · have h0 : forestOffDiag G u e = 0 := by
        obtain ⟨p₀, _⟩ := e
        induction p₀ using Sym2.ind with | _ i j => exact forestPairWeight_of_not_reachable u hr
      simp [kruskalPoint, hr, h0, dir, Finset.sum_apply, Pi.single_apply,
        mem_unreachedEdges.mpr hr]
  have hderiv : ∀ s : ℝ, HasDerivAt
      (fun t ↦ mixedPartial (forestEdgeFinset G) f (kruskalPoint G u t))
      (∑ e₀ ∈ unreachedEdges G,
        mixedPartial (forestEdgeFinset (G ⊔ SimpleGraph.fromEdgeSet {e₀.1})) f
          (kruskalPoint G u s)) s := fun s ↦ by
    have hγ : HasDerivAt (fun t ↦ kruskalPoint G u t) dir s := by
      rw [funext hline]
      simpa using ((hasDerivAt_id s).smul_const dir).const_add (forestOffDiag G u)
    refine ((hg.differentiable (by simp) (kruskalPoint G u s)).hasFDerivAt.comp_hasDerivAt s
      hγ).congr_deriv ?_
    rw [map_sum]; exact Finset.sum_congr rfl fun e₀ he₀ ↦ by
      rw [forestEdgeFinset_sup_fromEdgeSet,
        mixedPartial_insert (notMem_forestEdgeFinset_of_mem_unreachedEdges he₀) hf]
  have hcont_term : ∀ e₀ ∈ unreachedEdges G, Continuous fun s : ℝ ↦
      mixedPartial (forestEdgeFinset (G ⊔ SimpleGraph.fromEdgeSet {e₀.1})) f
        (kruskalPoint G u s) := fun _ _ ↦ by
    refine (continuous_mixedPartial _ hf).comp ?_
    rw [funext hline]; exact continuous_const.add (continuous_id.smul continuous_const)
  have hsum := intervalIntegral_finset_sum_aux (unreachedEdges G) (a := 0) (b := top)
    fun e₀ he₀ ↦ (hcont_term e₀ he₀).intervalIntegrable 0 top
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s) hsum.1
  rw [kruskalPoint_zero] at hftc; rw [sub_eq_iff_eq_add'.mp hftc.symm, hsum.2]

private noncomputable def simplexIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (k : ℕ) → ((Fin k → ℝ) → E) → ℝ → E
  | 0, Φ, _ => Φ ![]
  | k + 1, Φ, top => ∫ s in (0 : ℝ)..top, simplexIntegral k (fun r ↦ Φ (Fin.cons s r)) s

private lemma simplexIntegral_cast {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m k : ℕ} (h : m = k) (Φ : (Fin m → ℝ) → E) (top : ℝ) :
    simplexIntegral m Φ top = simplexIntegral k (fun r ↦ Φ (r ∘ Fin.cast h)) top := by
  subst h; rfl

private lemma continuous_parametric_simplexIntegral {k : ℕ} {P E : Type*}
    [TopologicalSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : P → (Fin k → ℝ) → E} (hΦ : Continuous (Function.uncurry Φ))
    {b : P → ℝ} (hb : Continuous b) : Continuous fun p ↦ simplexIntegral k (Φ p) (b p) := by
  induction k generalizing P with
  | zero =>
    change Continuous fun p ↦ Function.uncurry Φ (p, ![])
    exact hΦ.comp (Continuous.prodMk continuous_id continuous_const)
  | succ k ih =>
    simp only [simplexIntegral]
    let Ψ' : P × ℝ → (Fin k → ℝ) → E := fun q r ↦ Φ q.1 (Fin.cons q.2 r)
    have hΨ' : Continuous (Function.uncurry Ψ') := hΦ.comp
      ((continuous_fst.comp continuous_fst).prodMk (continuous_pi
        (Fin.cases (continuous_snd.comp continuous_fst)
          fun j ↦ (continuous_apply j).comp continuous_snd)))
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (ih hΨ' continuous_snd) hb

private noncomputable def applyUpdates (u : offDiagSym2 V → ℝ) :
    (R : List (offDiagSym2 V)) → (Fin R.length → ℝ) → offDiagSym2 V → ℝ
  | [], _ => u
  | e₀ :: R', r => applyUpdates (Function.update u e₀ (r 0)) R' (Fin.tail r)

private lemma continuous_update_pair {α : Type*} [TopologicalSpace α] (e₀ : offDiagSym2 V)
    {g : α → offDiagSym2 V → ℝ} (hg : Continuous g) {v : α → ℝ} (hv : Continuous v) :
    Continuous fun a ↦ Function.update (g a) e₀ (v a) := by
  refine continuous_pi fun e ↦ ?_; by_cases h : e = e₀
  · subst h; simp only [Function.update_self]; exact hv
  · simp only [Function.update_of_ne h]; exact (continuous_apply e).comp hg

private lemma continuous_applyUpdates (R : List (offDiagSym2 V)) :
    Continuous fun p : (offDiagSym2 V → ℝ) × (Fin R.length → ℝ) ↦ applyUpdates p.1 R p.2 := by
  induction R with
  | nil => exact continuous_fst
  | cons e₀ R' ih =>
    simp only [applyUpdates]
    exact ih.comp (Continuous.prodMk
      (continuous_update_pair e₀ continuous_fst
        ((continuous_apply (0 : Fin (R'.length + 1))).comp continuous_snd))
      (continuous_pi fun i ↦ (continuous_apply i.succ).comp continuous_snd))

private lemma applyUpdates_of_notMem (u : offDiagSym2 V → ℝ) (R : List (offDiagSym2 V))
    (r : Fin R.length → ℝ) {e : offDiagSym2 V} (he : e ∉ R) : applyUpdates u R r e = u e := by
  induction R generalizing u with
  | nil => rfl
  | cons e₀ R' ih =>
    rw [List.mem_cons, not_or] at he; rw [applyUpdates, ih _ _ he.2, Function.update_of_ne he.1]

private lemma applyUpdates_get {R : List (offDiagSym2 V)} (hnd : R.Nodup)
    (u : offDiagSym2 V → ℝ) (r : Fin R.length → ℝ) (i : Fin R.length) :
    applyUpdates u R r R[i] = r i := by
  induction R generalizing u with
  | nil => exact Fin.elim0 i
  | cons e₀ R' ih =>
    rw [List.nodup_cons] at hnd
    refine Fin.cases (by simp [applyUpdates, applyUpdates_of_notMem _ R' _ hnd.1]) (fun j ↦ ?_) i
    rw [applyUpdates]; exact ih hnd.2 (Function.update u e₀ (r 0)) (Fin.tail r) j

private noncomputable def kruskalHistoriesAux :
    ℕ → SimpleGraph V → Finset (List (offDiagSym2 V))
  | 0, _ => {[]}
  | n + 1, G => insert [] ((unreachedEdges G).biUnion fun e₀ ↦
      (kruskalHistoriesAux n (G ⊔ SimpleGraph.fromEdgeSet {e₀.1})).map
        ⟨List.cons e₀, List.cons_injective⟩)

private lemma kruskal_expansion {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : (offDiagSym2 V → ℝ) → E} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ∀ (n : ℕ) {G : SimpleGraph V} (_ : G.IsAcyclic)
      (_ : Fintype.card (offDiagSym2 V) - (forestEdgeFinset G).card ≤ n)
      (u : offDiagSym2 V → ℝ) {top : ℝ} (_ : 0 ≤ top) (_ : ∀ e ∈ forestEdgeFinset G, top ≤ u e),
      mixedPartial (forestEdgeFinset G) f (kruskalPoint G u top) =
        ∑ R ∈ kruskalHistoriesAux n G, simplexIntegral R.length
          (fun r ↦ mixedPartial (forestEdgeFinset (G ⊔ graphOfList R)) f
            (forestOffDiag (G ⊔ graphOfList R) (applyUpdates u R r))) top
  | 0, G, _, hcard, u, top, _, _ => by
    have h0 := Nat.eq_zero_of_le_zero hcard
    have hle : (forestEdgeFinset G).card ≤ Fintype.card (offDiagSym2 V) := Finset.card_le_univ _
    have huniv : forestEdgeFinset G = Finset.univ := Finset.eq_univ_of_card _ (by omega)
    have hunr : unreachedEdges G = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦
      notMem_forestEdgeFinset_of_mem_unreachedEdges he (huniv ▸ Finset.mem_univ e)
    have hpt : kruskalPoint G u top = forestOffDiag G u := by
      ext e; have hr : edgeEndpointsReachable G e := by
        by_contra hnr; exact Finset.notMem_empty e (hunr ▸ mem_unreachedEdges.mpr hnr)
      simp [kruskalPoint, hr]
    simp [kruskalHistoriesAux, graphOfList, simplexIntegral, applyUpdates, hpt]
  | n + 1, G, hG, hcard, u, top, h0top, htop => by
    rw [ftc_kruskalPoint hf G u top, kruskalHistoriesAux]
    have hnotMem_nil : ([] : List (offDiagSym2 V)) ∉ (unreachedEdges G).biUnion fun e₀ ↦
        (kruskalHistoriesAux n (G ⊔ SimpleGraph.fromEdgeSet {e₀.1})).map
          ⟨List.cons e₀, List.cons_injective⟩ := by simp
    rw [Finset.sum_insert hnotMem_nil, Finset.sum_biUnion]
    · simp only [graphOfList, List.foldr_nil, sup_bot_eq, List.length_nil, simplexIntegral,
        applyUpdates]
      congr 1; refine Finset.sum_congr rfl fun e₀ he₀ ↦ ?_
      let G' := G ⊔ SimpleGraph.fromEdgeSet {e₀.1}
      have he₀_notMem := notMem_forestEdgeFinset_of_mem_unreachedEdges he₀
      have hstep : ∀ s ∈ Set.uIcc 0 top,
          mixedPartial (forestEdgeFinset G') f (kruskalPoint G u s) =
            ∑ R' ∈ kruskalHistoriesAux n G', simplexIntegral R'.length
              (fun r' ↦ mixedPartial (forestEdgeFinset (G ⊔ graphOfList (e₀ :: R'))) f
                (forestOffDiag (G ⊔ graphOfList (e₀ :: R'))
                  (applyUpdates u (e₀ :: R') (Fin.cons s r')))) s := fun s hs ↦ by
        rw [Set.uIcc_of_le h0top] at hs
        have hs_le_u : ∀ e ∈ forestEdgeFinset G, s ≤ u e := fun e he ↦ hs.2.trans (htop e he)
        have hs_le_u' : ∀ e ∈ forestEdgeFinset G', s ≤ Function.update u e₀ s e := fun e he ↦ by
          rcases Finset.mem_insert.mp (forestEdgeFinset_sup_fromEdgeSet G e₀ ▸ he) with rfl | heG
          · simp
          · simpa [Function.update_of_ne (fun h : e = e₀ ↦ he₀_notMem (h ▸ heG))]
              using hs_le_u e heG
        rw [← kruskalPoint_step_eq hG he₀ hs_le_u,
          kruskal_expansion hf n (isAcyclic_sup_fromEdgeSet hG he₀)
            (card_sdiff_sup_fromEdgeSet_le he₀_notMem hcard)
            (Function.update u e₀ s) hs.1 hs_le_u']
        refine Finset.sum_congr rfl fun R' _ ↦ ?_
        have hsup : G ⊔ SimpleGraph.fromEdgeSet {e₀.1} ⊔ graphOfList R' =
            G ⊔ graphOfList (e₀ :: R') := by simp [graphOfList, sup_assoc]
        simp only [applyUpdates, Fin.cons_zero, Fin.tail_cons, hsup]
      have hint_R' : ∀ R' ∈ kruskalHistoriesAux n G', IntervalIntegrable (fun s ↦
          simplexIntegral R'.length
            (fun r' ↦ mixedPartial (forestEdgeFinset (G ⊔ graphOfList (e₀ :: R'))) f
              (forestOffDiag (G ⊔ graphOfList (e₀ :: R'))
                (applyUpdates u (e₀ :: R') (Fin.cons s r')))) s) volume 0 top := fun R' _ ↦ by
        refine (continuous_parametric_simplexIntegral ?_ continuous_id).intervalIntegrable 0 top
        refine (continuous_mixedPartial _ hf).comp ((continuous_forestOffDiag _).comp ?_)
        have hcons_cont : Continuous fun p : ℝ × (Fin R'.length → ℝ) ↦
            (Fin.cons p.1 p.2 : Fin (R'.length + 1) → ℝ) := continuous_pi
          (Fin.cases continuous_fst fun j ↦ (continuous_apply j).comp continuous_snd)
        exact (continuous_applyUpdates (e₀ :: R')).comp
          ((continuous_const : Continuous fun _ : ℝ × (Fin R'.length → ℝ) ↦ u).prodMk hcons_cont)
      rw [intervalIntegral.integral_congr hstep, Finset.sum_map,
        (intervalIntegral_finset_sum_aux _ hint_R').2]; rfl
    · intro e₁ _ e₂ _ hne; exact Finset.disjoint_left.mpr fun L h₁ h₂ ↦ by
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at h₁ h₂
        obtain ⟨_, _, rfl⟩ := h₁; obtain ⟨_, _, hcons⟩ := h₂
        exact hne (List.cons.inj hcons).1.symm

private lemma mem_kruskalHistoriesAux_iff :
    ∀ (n : ℕ) {G : SimpleGraph V} (_ : G.IsAcyclic)
      (_ : Fintype.card (offDiagSym2 V) - (forestEdgeFinset G).card ≤ n)
      (R : List (offDiagSym2 V)), R ∈ kruskalHistoriesAux n G ↔
        R.Nodup ∧ Disjoint R.toFinset (forestEdgeFinset G) ∧ (G ⊔ graphOfList R).IsAcyclic
  | 0, G, hG, hcard, R => by
    have h0 := Nat.eq_zero_of_le_zero hcard
    have hle : (forestEdgeFinset G).card ≤ Fintype.card (offDiagSym2 V) := Finset.card_le_univ _
    have huniv : forestEdgeFinset G = Finset.univ := Finset.eq_univ_of_card _ (by omega)
    cases R with
    | nil => simp [kruskalHistoriesAux, graphOfList, hG]
    | cons e₀ R' => simp [kruskalHistoriesAux, huniv]
  | n + 1, G, hG, hcard, R => by
    cases R with
    | nil => simp [kruskalHistoriesAux, graphOfList, hG]
    | cons e₀ R' =>
      simp only [kruskalHistoriesAux, Finset.mem_insert, reduceCtorEq, false_or,
        Finset.mem_biUnion, Finset.mem_map, Function.Embedding.coeFn_mk]
      refine ⟨?_, ?_⟩
      · rintro ⟨e₁, he₁, R₁, hR₁, hcons⟩
        obtain ⟨rfl, rfl⟩ := List.cons.inj hcons.symm
        have he₀_notMem := notMem_forestEdgeFinset_of_mem_unreachedEdges he₁
        obtain ⟨hnd', hdisj', hacyc'⟩ :=
          (mem_kruskalHistoriesAux_iff n (isAcyclic_sup_fromEdgeSet hG he₁)
            (card_sdiff_sup_fromEdgeSet_le he₀_notMem hcard) R').mp hR₁
        rw [forestEdgeFinset_sup_fromEdgeSet, Finset.disjoint_insert_right] at hdisj'
        refine ⟨List.nodup_cons.mpr ⟨List.mem_toFinset.not.mp hdisj'.1, hnd'⟩, ?_,
          by simpa [graphOfList, sup_assoc] using hacyc'⟩
        rw [List.toFinset_cons, Finset.disjoint_insert_left]; exact ⟨he₀_notMem, hdisj'.2⟩
      · rintro ⟨hnd, hdisj, hacyc⟩
        rw [List.nodup_cons] at hnd; rw [List.toFinset_cons, Finset.disjoint_insert_left] at hdisj
        have he₀_unr : e₀ ∈ unreachedEdges G := by
          rw [mem_unreachedEdges]; obtain ⟨p₀, hpnd⟩ := e₀
          induction p₀ using Sym2.ind with | _ a b =>
            let H := G ⊔ graphOfList (⟨s(a, b), hpnd⟩ :: R')
            have heH : s(a, b) ∈ H.edgeSet := by
              rw [edgeSet_sup]; right; rw [graphOfList, List.foldr_cons, edgeSet_sup]; left
              exact (mem_edgeSet_fromEdgeSet_offDiag _ _).mpr rfl
            have hbr := isBridge_iff.mp (isAcyclic_iff_forall_isBridge.mp hacyc heH)
            refine fun hr ↦ hbr (hr.mono fun x y hadj ↦ ?_)
            rw [deleteEdges_adj, Set.mem_singleton_iff]
            refine ⟨Or.inl hadj, fun hxy ↦ hdisj.1 (mem_forestEdgeFinset.mpr ?_)⟩
            dsimp only; rw [← hxy]; exact (G.mem_edgeSet).mpr hadj
        refine ⟨e₀, he₀_unr, R', (mem_kruskalHistoriesAux_iff n
          (isAcyclic_sup_fromEdgeSet hG he₀_unr)
          (card_sdiff_sup_fromEdgeSet_le hdisj.1 hcard) R').mpr
            ⟨hnd.2, ?_, by simpa [graphOfList, sup_assoc] using hacyc⟩, rfl⟩
        rw [forestEdgeFinset_sup_fromEdgeSet, Finset.disjoint_insert_right]
        exact ⟨List.mem_toFinset.not.mpr hnd.1, hdisj.2⟩

private def closedSimplex : (k : ℕ) → ℝ → Set (Fin k → ℝ)
  | 0, _ => Set.univ
  | k + 1, top => {r | r 0 ∈ Set.Icc 0 top ∧ Fin.tail r ∈ closedSimplex k (r 0)}

private lemma closedSimplex_eq : ∀ (k : ℕ) (top : ℝ),
    closedSimplex k top = {r : Fin k → ℝ | (∀ i, r i ∈ Set.Icc 0 top) ∧ Antitone r}
  | 0, _ => by ext r; simp [closedSimplex, Antitone]
  | k + 1, top => by
    ext r; simp only [closedSimplex, closedSimplex_eq k (r 0), Set.mem_ofPred]
    refine ⟨fun ⟨hr0, htb, hta⟩ ↦ ⟨Fin.cases hr0 fun j ↦ ⟨(htb j).1, (htb j).2.trans hr0.2⟩,
      fun i j hij ↦ ?_⟩, fun ⟨hb, ha⟩ ↦ ⟨hb 0, fun j ↦ ⟨(hb j.succ).1, ha (Fin.zero_le j.succ)⟩,
        fun _ _ hij ↦ ha (Fin.succ_le_succ_iff.mpr hij)⟩⟩
    refine Fin.cases (Fin.cases (fun _ ↦ le_rfl) (fun j' _ ↦ (htb j').2) j) (fun i' ↦ ?_) i hij
    exact Fin.cases (fun h ↦ absurd h (Nat.not_le_of_gt (Fin.succ_pos i')))
      (fun _ hij' ↦ hta (Fin.succ_le_succ_iff.mp hij')) j

private lemma measurableSet_closedSimplex (k : ℕ) (top : ℝ) :
    MeasurableSet (closedSimplex k top) := by
  rw [closedSimplex_eq, Set.ofPred_and]; refine (IsClosed.inter ?_ ?_).measurableSet
  · rw [show {r : Fin k → ℝ | ∀ i, r i ∈ Set.Icc 0 top} =
        ⋂ i : Fin k, (fun r : Fin k → ℝ ↦ r i) ⁻¹' Set.Icc 0 top by ext; simp]
    exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (continuous_apply i)
  · rw [show {r : Fin k → ℝ | Antitone r} =
        ⋂ (i : Fin k) (j : Fin k) (_ : i ≤ j), {r : Fin k → ℝ | r j ≤ r i} by
          ext r; simp [Antitone]]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_le (continuous_apply j) (continuous_apply i)

private lemma isProbabilityMeasure_restrict_Icc :
    IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp [Real.volume_Icc]⟩

private lemma integrable_pi_restrict_Icc {ι : Type*} [Fintype ι] {E : Type*}
    [NormedAddCommGroup E] {Ψ : (ι → ℝ) → E} (hΨ : Continuous Ψ) :
    Integrable Ψ (Measure.pi fun _ : ι ↦ volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  rw [← Measure.restrict_pi_pi]
  exact hΨ.continuousOn.integrableOn_compact (isCompact_univ_pi fun _ ↦ isCompact_Icc)

private lemma simplexIntegral_eq_indicator_integral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] :
    ∀ (k : ℕ) {Ψ : (Fin k → ℝ) → E} (_ : Continuous Ψ) {top : ℝ} (_ : top ∈ Set.Icc (0 : ℝ) 1),
      simplexIntegral k Ψ top = ∫ r, (closedSimplex k top).indicator Ψ r
        ∂Measure.pi (fun _ : Fin k ↦ volume.restrict (Set.Icc (0 : ℝ) 1))
  | 0, Ψ, _, top, _ => by
    have _ := isProbabilityMeasure_restrict_Icc
    have heq : (fun r : Fin 0 → ℝ ↦ (closedSimplex 0 top).indicator Ψ r) = fun _ ↦ Ψ ![] := by
      ext r; simp [closedSimplex, Subsingleton.elim r ![]]
    rw [heq, integral_const]; simp [simplexIntegral, measureReal_def]
  | k + 1, Ψ, hΨ, top, htop => by
    let ν := volume.restrict (Set.Icc (0 : ℝ) 1); have _ := isProbabilityMeasure_restrict_Icc
    have hprod_int := TauCeti.integrable_pi_succ (fun _ : Fin (k + 1) ↦ ν)
      ((integrable_pi_restrict_Icc hΨ).indicator (measurableSet_closedSimplex (k + 1) top))
    rw [TauCeti.integral_pi_succ (fun _ : Fin (k + 1) ↦ ν),
      MeasureTheory.integral_prod _ hprod_int]
    simp only [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons]
    have hmem_cons : ∀ (a : ℝ) (w : Fin k → ℝ),
        Fin.cons a w ∈ closedSimplex (k + 1) top ↔ a ∈ Set.Icc 0 top ∧ w ∈ closedSimplex k a :=
      fun a w ↦ by simp [closedSimplex]
    have dinner : ∀ a : ℝ,
        ∫ w : Fin k → ℝ, (closedSimplex (k + 1) top).indicator Ψ (Fin.cons a w)
            ∂Measure.pi (fun _ : Fin k ↦ ν) = (Set.Icc 0 top).indicator
              (fun s ↦ simplexIntegral k (fun w ↦ Ψ (Fin.cons s w)) s) a := fun a ↦ by
      by_cases ha : a ∈ Set.Icc 0 top
      · have hΨa : Continuous fun w : Fin k → ℝ ↦ Ψ (Fin.cons a w) :=
          hΨ.comp (continuous_pi (Fin.cases continuous_const fun j ↦ continuous_apply j))
        have hG_eq : (fun w : Fin k → ℝ ↦
              (closedSimplex (k + 1) top).indicator Ψ (Fin.cons a w)) =
            (closedSimplex k a).indicator (fun w ↦ Ψ (Fin.cons a w)) := by
          ext w; by_cases hw : w ∈ closedSimplex k a
          · rw [Set.indicator_of_mem ((hmem_cons a w).mpr ⟨ha, hw⟩), Set.indicator_of_mem hw]
          · rw [Set.indicator_of_notMem (fun h ↦ hw ((hmem_cons a w).mp h).2),
              Set.indicator_of_notMem hw]
        rw [hG_eq, Set.indicator_of_mem ha,
          ← simplexIntegral_eq_indicator_integral k hΨa ⟨ha.1, ha.2.trans htop.2⟩]
      · have h0 : (fun w : Fin k → ℝ ↦
            (closedSimplex (k + 1) top).indicator Ψ (Fin.cons a w)) = 0 := by
          ext w; exact Set.indicator_of_notMem (fun h ↦ ha ((hmem_cons a w).mp h).1) Ψ
        rw [h0]; simp [ha]
    simp_rw [dinner]
    rw [integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
      Set.inter_eq_self_of_subset_left (Set.Icc_subset_Icc_right htop.2),
      ← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le htop.1]; rfl

private lemma ae_injective_pi_restrict_Icc (k : ℕ) :
    ∀ᵐ w ∂Measure.pi (fun _ : Fin k ↦ volume.restrict (Set.Icc (0 : ℝ) 1)),
      Function.Injective w := by
  let ν := volume.restrict (Set.Icc (0 : ℝ) 1); have _ := isProbabilityMeasure_restrict_Icc
  set μ := Measure.pi (fun _ : Fin k ↦ ν)
  have hpair : ∀ (i j : Fin k), i ≠ j → μ {w : Fin k → ℝ | w i = w j} = 0 := fun i j hij ↦ by
    have hmp := TauCeti.measurePreserving_eval_pair (fun _ : Fin k ↦ ν) hij
    rw [show {w : Fin k → ℝ | w i = w j} = (fun w : Fin k → ℝ ↦ (w i, w j)) ⁻¹'
        Set.diagonal ℝ from rfl,
      hmp.measure_preimage isClosed_diagonal.measurableSet.nullMeasurableSet,
      Measure.prod_apply isClosed_diagonal.measurableSet]
    have hsing : ∀ x : ℝ, ν (Prod.mk x ⁻¹' Set.diagonal ℝ) = 0 := fun x ↦ by
      rw [show Prod.mk x ⁻¹' Set.diagonal ℝ = {x} by ext y; simp [eq_comm]]
      exact nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans (by simp))
    simp [hsing]
  rw [ae_iff]; refine measure_mono_null (s := {w : Fin k → ℝ | ¬ Function.Injective w})
    (t := ⋃ (i : Fin k) (j : {j : Fin k // i ≠ j}), {w : Fin k → ℝ | w i = w j.1}) (fun w hw ↦ ?_)
    (measure_iUnion_null fun i ↦ measure_iUnion_null fun ⟨j, hij⟩ ↦ hpair i j hij)
  simp only [Function.Injective, not_forall] at hw; obtain ⟨i, j, hij_eq, hij_ne⟩ := hw
  exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨⟨j, hij_ne⟩, hij_eq⟩⟩

private lemma existsUnique_perm_antitone_of_injective {k : ℕ} {w : Fin k → ℝ}
    (hw : Function.Injective w) : ∃! σ : Equiv.Perm (Fin k), Antitone (w ∘ σ) := by
  classical
  let S : Finset ℝ := Finset.univ.image w
  let iso : Fin k ≃o S := S.orderIsoOfFin (by simp [S, Finset.card_image_of_injective _ hw])
  let weq : Fin k ≃ S := Equiv.ofBijective (fun i ↦ ⟨w i, mem_image_of_mem w (mem_univ i)⟩)
    ⟨fun _ _ h ↦ hw (congrArg Subtype.val h), fun ⟨y, hy⟩ ↦ by
      obtain ⟨i, _, rfl⟩ := mem_image.mp hy; exact ⟨i, rfl⟩⟩
  let σ₀ : Equiv.Perm (Fin k) := Fin.revPerm.trans (iso.toEquiv.trans weq.symm)
  have hσ₀_val : ∀ i : Fin k, w (σ₀ i) = (iso (Fin.rev i) : ℝ) := fun i ↦
    congrArg Subtype.val (weq.apply_symm_apply (iso (Fin.rev i)))
  have hσ₀_anti : Antitone (w ∘ σ₀) := fun i j hij ↦ by
    change w (σ₀ j) ≤ w (σ₀ i); rw [hσ₀_val, hσ₀_val]
    exact Subtype.coe_le_coe.mpr (iso.monotone (Fin.rev_le_rev.mpr hij))
  refine ⟨σ₀, hσ₀_anti, fun σ hσ ↦ ?_⟩
  let τ : Equiv.Perm (Fin k) := σ.trans σ₀.symm
  have hstrict : ∀ (π₁ π₂ : Equiv.Perm (Fin k)), Antitone (w ∘ π₁) → Antitone (w ∘ π₂) →
      StrictMono (π₂.trans π₁.symm) := fun π₁ π₂ h₁ h₂ i j hij ↦ by
    rcases lt_trichotomy ((π₂.trans π₁.symm) i) ((π₂.trans π₁.symm) j) with hlt | heq | hgt
    · exact hlt
    · exact absurd ((π₂.trans π₁.symm).injective heq) (ne_of_lt hij)
    · have hle₁ : w (π₂ i) ≤ w (π₂ j) := by simpa [Equiv.trans_apply] using h₁ (le_of_lt hgt)
      exact absurd (π₂.injective (hw (le_antisymm hle₁ (h₂ (le_of_lt hij))))) (ne_of_lt hij)
  have hτ₁ : StrictMono (Fin.val ∘ τ) := Fin.val_strictMono.comp (hstrict σ₀ σ hσ₀_anti hσ)
  have hτ₂ : StrictMono (Fin.val ∘ τ.symm) := Fin.val_strictMono.comp (hstrict σ σ₀ hσ hσ₀_anti)
  ext i; have hτi : σ₀.symm (σ i) = i :=
    Fin.ext (le_antisymm (by simpa [τ] using hτ₂.id_le (τ i)) (hτ₁.id_le i))
  exact congrArg Fin.val (by simpa using congrArg σ₀ hτi)

private lemma sum_perm_simplexIntegral_eq_cube_integral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (k : ℕ) {Ψ : (Fin k → ℝ) → E} (hΨ : Continuous Ψ) :
    (∑ σ : Equiv.Perm (Fin k), simplexIntegral k (fun r ↦ Ψ (r ∘ σ.symm)) 1) =
      ∫ w : Fin k → ℝ, Ψ w ∂Measure.pi (fun _ : Fin k ↦ volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  classical
  let ν := volume.restrict (Set.Icc (0 : ℝ) 1); have _ := isProbabilityMeasure_restrict_Icc
  set μ := Measure.pi (fun _ : Fin k ↦ ν)
  have hterm : ∀ σ : Equiv.Perm (Fin k), simplexIntegral k (fun r ↦ Ψ (r ∘ σ.symm)) 1 =
      ∫ w, {w : Fin k → ℝ | (∀ i, w i ∈ Set.Icc 0 1) ∧ Antitone (w ∘ σ)}.indicator Ψ w ∂μ :=
    fun σ ↦ by
    have hΨσ : Continuous fun r : Fin k → ℝ ↦ Ψ (r ∘ σ.symm) :=
      hΨ.comp (continuous_pi fun i ↦ continuous_apply (σ.symm i))
    rw [simplexIntegral_eq_indicator_integral k hΨσ ⟨zero_le_one, le_rfl⟩,
      ← (measurePreserving_piCongrLeft (fun _ : Fin k ↦ ν) σ.symm).integral_comp']
    refine congrArg (fun g : (Fin k → ℝ) → E ↦ ∫ w, g w ∂μ) (funext fun w ↦ ?_)
    have hcoe : (MeasurableEquiv.piCongrLeft (fun _ : Fin k ↦ ℝ) σ.symm w) = w ∘ σ := by
      ext i; simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply]
    have hmem : w ∘ σ ∈ closedSimplex k 1 ↔ (∀ i, w i ∈ Set.Icc 0 1) ∧ Antitone (w ∘ σ) := by
      rw [closedSimplex_eq]
      exact and_congr ⟨fun h i ↦ by simpa using h (σ.symm i), fun h i ↦ h (σ i)⟩ Iff.rfl
    rw [hcoe]; by_cases hw : w ∘ σ ∈ closedSimplex k 1
    · rw [Set.indicator_of_mem hw, Set.indicator_of_mem (hmem.mp hw)]
      exact congrArg Ψ (by ext i; simp)
    · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem (mt hmem.mpr hw)]
  simp_rw [hterm]
  have hint_σ : ∀ σ : Equiv.Perm (Fin k),
      Integrable ({w : Fin k → ℝ | (∀ i, w i ∈ Set.Icc 0 1) ∧ Antitone (w ∘ σ)}.indicator Ψ) μ :=
    fun σ ↦ by
    have hpre : {w : Fin k → ℝ | (∀ i, w i ∈ Set.Icc 0 1) ∧ Antitone (w ∘ σ)} =
        (fun w : Fin k → ℝ ↦ w ∘ σ) ⁻¹' closedSimplex k 1 := by
      ext w; rw [Set.mem_preimage, closedSimplex_eq]
      exact ⟨fun ⟨hb, ha⟩ ↦ ⟨fun i ↦ hb (σ i), ha⟩,
        fun ⟨hb, ha⟩ ↦ ⟨fun i ↦ by simpa using hb (σ.symm i), ha⟩⟩
    exact (integrable_pi_restrict_Icc hΨ).indicator (hpre ▸
      (measurableSet_closedSimplex k 1).preimage
        (continuous_pi fun i ↦ continuous_apply (σ i)).measurable)
  rw [← (bochner_integral_finset_sum_aux _ fun σ _ ↦ hint_σ σ).2]
  have hae_bds : ∀ᵐ w ∂μ, ∀ i : Fin k, w i ∈ Set.Icc (0 : ℝ) 1 := by
    rw [ae_all_iff]; intro i; rw [ae_iff, show {w : Fin k → ℝ | w i ∉ Set.Icc (0 : ℝ) 1} =
      Function.eval i ⁻¹' (Set.Icc (0 : ℝ) 1)ᶜ from rfl,
      (MeasureTheory.measurePreserving_eval (fun _ : Fin k ↦ ν) i).measure_preimage
        isClosed_Icc.measurableSet.compl.nullMeasurableSet]; simp [ν]
  refine integral_congr_ae ?_
  filter_upwards [ae_injective_pi_restrict_Icc k, hae_bds] with w hw_inj hw_bds
  obtain ⟨σ₀, hσ₀, huniq⟩ := existsUnique_perm_antitone_of_injective hw_inj
  rw [Finset.sum_eq_single σ₀]
  · exact Set.indicator_of_mem
      (s := {v : Fin k → ℝ | (∀ i, v i ∈ Set.Icc 0 1) ∧ Antitone (v ∘ σ₀)}) ⟨hw_bds, hσ₀⟩ Ψ
  · exact fun σ _ hne ↦ Set.indicator_of_notMem
      (s := {v : Fin k → ℝ | (∀ i, v i ∈ Set.Icc 0 1) ∧ Antitone (v ∘ σ)})
      (fun h ↦ hne (huniq σ h.2)) Ψ
  · exact fun hnotMem ↦ absurd (Finset.mem_univ σ₀) hnotMem

/-- **The Brydges--Kennedy--Abdesselam--Rivasseau (BKAR) forest interpolation formula**
(product-measure form): for smooth `f : (offDiagSym2 V → ℝ) → E`, `f (fun _ ↦ 1)` equals the sum
over `F ∈ labeledForests V` of the `[0, 1]^{E(F)}` cube integral of
`mixedPartial (forestEdgeFinset F) f` at the forest weakening weights. -/
theorem bkar_forest_formula_pi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : (offDiagSym2 V → ℝ) → E} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    f (fun _ ↦ 1) = ∑ F ∈ labeledForests V, ∫ u : forestEdgeFinset F → ℝ,
      mixedPartial (forestEdgeFinset F) f (forestOffDiag F (extendForestParam F u))
        ∂Measure.pi (fun _ ↦ volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  classical
  let N := Fintype.card (offDiagSym2 V)
  have hexp := kruskal_expansion hf N isAcyclic_bot (Nat.sub_le N _) 0 zero_le_one (by simp)
  rw [forestEdgeFinset_bot, mixedPartial_empty, kruskalPoint_bot_one] at hexp
  rw [hexp]; simp only [bot_sup_eq]
  have hmaps : ∀ R ∈ kruskalHistoriesAux N (⊥ : SimpleGraph V),
      graphOfList R ∈ labeledForests V := fun R hR ↦ by
    simpa using ((mem_kruskalHistoriesAux_iff N isAcyclic_bot (Nat.sub_le N _) R).mp hR).2.2
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]; refine Finset.sum_congr rfl fun F hF ↦ ?_
  have hF_acyc : F.IsAcyclic := mem_labeledForests.mp hF
  let EF := forestEdgeFinset F; let k := EF.card
  let eF : Fin k ≃ EF := (Fintype.equivFinOfCardEq (Fintype.card_coe EF)).symm
  let ΦF : (EF → ℝ) → E := fun u ↦ mixedPartial EF f (forestOffDiag F (extendForestParam F u))
  have hΦF_cont : Continuous ΦF := (continuous_mixedPartial EF hf).comp
    ((continuous_forestOffDiag F).comp (continuous_extendForestParam F))
  let Ψ : (Fin k → ℝ) → E := fun w ↦ ΦF (w ∘ eF.symm)
  have hΨ_cont : Continuous Ψ :=
    hΦF_cont.comp (continuous_pi fun a ↦ continuous_apply (eF.symm a))
  let permToList : Equiv.Perm (Fin k) → List (offDiagSym2 V) :=
    fun σ ↦ List.ofFn fun i : Fin k ↦ (eF (σ i)).1
  have htoFin_perm : ∀ σ : Equiv.Perm (Fin k), (permToList σ).toFinset = EF := fun σ ↦ by
    ext x; simp only [permToList, List.mem_toFinset, List.mem_ofFn]
    exact ⟨by rintro ⟨i, rfl⟩; exact (eF (σ i)).2, fun hx ↦ ⟨σ.symm (eF.symm ⟨x, hx⟩), by simp⟩⟩
  have hnd_perm : ∀ σ : Equiv.Perm (Fin k), (permToList σ).Nodup := fun σ ↦
    List.nodup_ofFn.mpr (Subtype.val_injective.comp (eF.injective.comp σ.injective))
  have hfilter_eq : Finset.filter (fun R ↦ graphOfList R = F)
      (kruskalHistoriesAux N (⊥ : SimpleGraph V)) = Finset.univ.image permToList := by
    ext R; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    rw [mem_kruskalHistoriesAux_iff N isAcyclic_bot (Nat.sub_le N _) R, forestEdgeFinset_bot,
      bot_sup_eq, graphOfList_eq_iff]
    simp only [Finset.disjoint_empty_right, true_and]
    refine ⟨fun ⟨⟨hnd, _⟩, htoFin⟩ ↦ ?_, fun ⟨σ, hσ⟩ ↦ hσ ▸
      ⟨⟨hnd_perm σ, (graphOfList_eq_iff.mpr (htoFin_perm σ)) ▸ hF_acyc⟩, htoFin_perm σ⟩⟩
    have hlen : R.length = k := by rw [← List.toFinset_card_of_nodup hnd, htoFin]
    have hmem_R : ∀ m (hm : m < R.length), R[m] ∈ EF := fun m hm ↦ by
      change R[m] ∈ forestEdgeFinset F
      rw [← htoFin, List.mem_toFinset]; exact List.getElem_mem hm
    let g : Fin k → Fin k := fun i ↦ eF.symm ⟨R[i.val]'(hlen.symm ▸ i.isLt), hmem_R i.val _⟩
    have hg_inj : Function.Injective g := fun i j hij ↦
      Fin.ext (hnd.getElem_inj_iff.mp (congrArg Subtype.val (eF.symm.injective hij)))
    let σ : Equiv.Perm (Fin k) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
    refine ⟨σ, List.ext_getElem (by simp [permToList, hlen]) fun m _ hm₂ ↦ ?_⟩
    simp only [permToList, List.getElem_ofFn]
    exact congrArg Subtype.val (eF.apply_symm_apply ⟨R[m], hmem_R m hm₂⟩)
  have hperm_inj : Function.Injective permToList := fun σ₁ σ₂ h ↦ by
    ext i; have hi : (permToList σ₁)[i.val]'(by simp [permToList]) =
        (permToList σ₂)[i.val]'(by simp [permToList]) := by simp_rw [h]
    simp only [permToList, List.getElem_ofFn] at hi
    exact congrArg Fin.val (eF.injective (Subtype.ext hi))
  rw [hfilter_eq, Finset.sum_image (fun _ _ _ _ h ↦ hperm_inj h)]
  have hterm_eq : ∀ σ : Equiv.Perm (Fin k),
      simplexIntegral (permToList σ).length
        (fun r ↦ mixedPartial (forestEdgeFinset (graphOfList (permToList σ))) f
          (forestOffDiag (graphOfList (permToList σ)) (applyUpdates 0 (permToList σ) r))) 1 =
        simplexIntegral k (fun r ↦ Ψ (r ∘ σ.symm)) 1 := fun σ ↦ by
    have hGR : graphOfList (permToList σ) = F := graphOfList_eq_iff.mpr (htoFin_perm σ)
    have hlen : (permToList σ).length = k := by simp [permToList]
    rw [simplexIntegral_cast hlen]
    refine congrArg (fun g ↦ simplexIntegral k g 1) (funext fun r ↦ ?_)
    simp only [hGR, Ψ, ΦF]; congr 1
    refine forestOffDiag_congr_forestEdgeFinset fun e he ↦ ?_
    let idx : Fin k := σ.symm (eF.symm ⟨e, he⟩)
    have hget : (permToList σ)[idx.cast hlen.symm] = e := by simp [permToList, idx]
    have happ := applyUpdates_get (hnd_perm σ) 0 (r ∘ Fin.cast hlen) (idx.cast hlen.symm)
    rw [hget] at happ; rw [happ, extendForestParam_of_mem F _ he]; simp [idx]
  simp_rw [hterm_eq, sum_perm_simplexIntegral_eq_cube_integral k hΨ_cont]
  let ν := volume.restrict (Set.Icc (0 : ℝ) 1); have _ := isProbabilityMeasure_restrict_Icc
  rw [← ((measurePreserving_piCongrLeft (fun _ : Fin k ↦ ν) eF.symm).symm).integral_comp']; rfl

/-- **The Brydges--Kennedy--Abdesselam--Rivasseau (BKAR) forest interpolation formula**: for any
smooth function `f : (offDiagSym2 V → ℝ) → E` taking values in a real Banach space `E`,
`f (fun _ ↦ 1)` equals the sum over all labeled forests `F ∈ labeledForests V` of the set integral
over `[0, 1]^{E(F)}` of `mixedPartial (forestEdgeFinset F) f` at the forest weakening weights. -/
theorem bkar_forest_formula {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : (offDiagSym2 V → ℝ) → E} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    f (fun _ ↦ 1) = ∑ F ∈ labeledForests V,
      ∫ u : forestEdgeFinset F → ℝ in Set.pi Set.univ (fun _ ↦ Set.Icc (0 : ℝ) 1),
        mixedPartial (forestEdgeFinset F) f (forestOffDiag F (extendForestParam F u)) := by
  rw [bkar_forest_formula_pi hf]
  refine Finset.sum_congr rfl fun F _ ↦ ?_; rw [← Measure.restrict_pi_pi]; rfl

end BKARFormula

/-! ### 5. Concrete Benchmarks, Ultrametric Path Witness, and Sharpness Counterexample -/

section Witnesses

private lemma integral_bkar_bot {W E : Type*} [Fintype W] [DecidableEq W]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (f : (offDiagSym2 W → ℝ) → E) :
    (∫ u : forestEdgeFinset (⊥ : SimpleGraph W) → ℝ,
      mixedPartial (forestEdgeFinset (⊥ : SimpleGraph W)) f
        (forestOffDiag (⊥ : SimpleGraph W) (extendForestParam ⊥ u))
          ∂Measure.pi fun _ ↦ volume.restrict (Set.Icc (0 : ℝ) 1)) = f 0 := by
  have _ := isProbabilityMeasure_restrict_Icc
  have _ : IsEmpty (forestEdgeFinset (⊥ : SimpleGraph W)) := ⟨fun ⟨_, he⟩ ↦ by simp at he⟩
  have _ : Unique (forestEdgeFinset (⊥ : SimpleGraph W) → ℝ) := Pi.uniqueOfIsEmpty _
  have heq : (fun u : forestEdgeFinset (⊥ : SimpleGraph W) → ℝ ↦
      mixedPartial (forestEdgeFinset (⊥ : SimpleGraph W)) f
        (forestOffDiag (⊥ : SimpleGraph W) (extendForestParam ⊥ u))) = fun _ ↦ f 0 := by
    ext u; simp
  rw [heq, integral_const]; simp [measureReal_def]

/-- On `Fin 1`, `labeledForests (Fin 1) = {⊥}` and `f (fun _ ↦ 1) = f 0`. -/
theorem bkar_fin_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : (offDiagSym2 (Fin 1) → ℝ) → E} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    f (fun _ ↦ 1) = f 0 ∧ labeledForests (Fin 1) = {⊥} := by
  have hfor : labeledForests (Fin 1) = {⊥} := by
    ext F; simp only [mem_labeledForests, Finset.mem_singleton]
    exact ⟨fun _ ↦ Subsingleton.elim F ⊥, fun h ↦ h ▸ isAcyclic_bot⟩
  refine ⟨?_, hfor⟩; rw [bkar_forest_formula_pi hf, hfor, Finset.sum_singleton, integral_bkar_bot]

/-- On `Fin 2`, `labeledForests (Fin 2) = {⊥, ⊤}` and `bkar_forest_formula` recovers the
one-dimensional Fundamental Theorem of Calculus along `s(0, 1)`. -/
theorem bkar_fin_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : (offDiagSym2 (Fin 2) → ℝ) → E} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    f (fun _ ↦ 1) = f 0 + ∫ t in Set.Icc (0 : ℝ) 1,
      fderiv ℝ f (fun _ ↦ t) (Pi.single ⟨s(0, 1), by decide⟩ 1) := by
  classical
  let e₀₁ : offDiagSym2 (Fin 2) := ⟨s(0, 1), by decide⟩
  have huniq_edge : ∀ e : offDiagSym2 (Fin 2), e = e₀₁ := by
    rintro ⟨p, hp⟩; induction p using Sym2.ind with | _ i j =>
      fin_cases i <;> fin_cases j
      · exact absurd rfl (mk_mem_offDiagSym2.mp hp)
      · rfl
      · exact Subtype.ext Sym2.eq_swap
      · exact absurd rfl (mk_mem_offDiagSym2.mp hp)
  have hfor : labeledForests (Fin 2) = {⊥, ⊤} := by
    ext G; simp only [mem_labeledForests, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun _ ↦ ?_, fun h ↦ by
      rcases h with rfl | rfl <;> exact IsAcyclic.of_card_le_two (by simp)⟩
    by_cases h01 : G.Adj 0 1
    · right; ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h01.symm]
    · have h10 : ¬ G.Adj 1 0 := fun h ↦ h01 h.symm
      left; ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h10]
  have hbot_ne_top : (⊥ : SimpleGraph (Fin 2)) ≠ ⊤ := fun h ↦ by
    have hadj : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide
    exact (h ▸ hadj : (⊥ : SimpleGraph (Fin 2)).Adj 0 1)
  rw [bkar_forest_formula_pi hf, hfor, Finset.sum_pair hbot_ne_top, integral_bkar_bot]; congr 1
  let ν := volume.restrict (Set.Icc (0 : ℝ) 1); have _ := isProbabilityMeasure_restrict_Icc
  have he_top : forestEdgeFinset (⊤ : SimpleGraph (Fin 2)) = {e₀₁} := by
    ext e; simp [huniq_edge e, e₀₁]
  let EF := forestEdgeFinset (⊤ : SimpleGraph (Fin 2))
  let e_top : EF := ⟨e₀₁, by simp [EF, he_top]⟩
  let eq1 : Fin 1 ≃ EF := (Fintype.equivFinOfCardEq (by simp [EF, he_top])).symm
  have hmp1 := (measurePreserving_piCongrLeft (fun _ : Fin 1 ↦ ν) eq1.symm).symm
  have hmp2 := measurePreserving_funUnique ν (Fin 1)
  rw [show (∫ t in Set.Icc (0 : ℝ) 1, fderiv ℝ f (fun _ ↦ t) (Pi.single e₀₁ 1)) =
      ∫ t, fderiv ℝ f (fun _ ↦ t) (Pi.single e₀₁ 1) ∂ν from rfl,
    ← hmp2.integral_comp', ← hmp1.integral_comp']
  refine congrArg (fun g : (Fin 1 → ℝ) → E ↦ ∫ w, g w ∂Measure.pi fun _ : Fin 1 ↦ ν)
    (funext fun w ↦ ?_)
  have htop_acyc : (⊤ : SimpleGraph (Fin 2)).IsAcyclic := IsAcyclic.of_card_le_two (by simp)
  have hoff : forestOffDiag (⊤ : SimpleGraph (Fin 2)) (extendForestParam ⊤ (w ∘ eq1.symm)) =
      fun _ ↦ w 0 := by
    ext e; rw [huniq_edge e, forestOffDiag_of_mem_forestEdgeFinset htop_acyc _ e_top.2,
      extendForestParam_coe]
    exact congrArg w (Subsingleton.elim (eq1.symm e_top) 0)
  change mixedPartial EF f (forestOffDiag ⊤ (extendForestParam ⊤ (w ∘ eq1.symm))) =
    fderiv ℝ f (fun _ ↦ w 0) (Pi.single e₀₁ 1)
  rw [hoff, show EF = {e₀₁} from he_top, mixedPartial_singleton]

/-- Along $0 - 1 - 2$ in `pathGraph 3`, `forestMatrix (pathGraph 3) u 0 2` equals the ultrametric
minimum `min (u e₀₁) (u e₁₂)`. -/
theorem forestMatrix_pathGraph_three_zero_two (u : offDiagSym2 (Fin 3) → ℝ) :
    forestMatrix (pathGraph 3) u 0 2 =
      min (u ⟨s(0, 1), by decide⟩) (u ⟨s(1, 2), by decide⟩) := by
  let e₀₁ : offDiagSym2 (Fin 3) := ⟨s(0, 1), by decide⟩
  let e₁₂ : offDiagSym2 (Fin 3) := ⟨s(1, 2), by decide⟩
  have hadj01 : (pathGraph 3).Adj 0 1 := pathGraph_adj.mpr (Or.inl rfl)
  have hadj12 : (pathGraph 3).Adj 1 2 := pathGraph_adj.mpr (Or.inl rfl)
  let p : (pathGraph 3).Walk 0 2 := Walk.cons hadj01 (Walk.cons hadj12 Walk.nil)
  have hp : p.IsPath := Walk.IsPath.cons (Path.singleton hadj12).2 (by simp)
  have hedges : forestPathEdges (pathGraph 3) 0 2 = {e₀₁, e₁₂} := by
    ext e; rw [mem_forestPathEdges_of_isPath (isAcyclic_pathGraph 3) hp]
    simp [p, e₀₁, e₁₂, Subtype.ext_iff]
  rw [forestMatrix_apply, forestPairWeight_of_ne_of_reachable (isAcyclic_pathGraph 3) u
    (by decide) ⟨p⟩]
  simp only [hedges, Finset.inf'_insert (Finset.singleton_nonempty e₁₂), Finset.inf'_singleton]
  rfl

/-- `forestMatrix (pathGraph n) u` is positive semidefinite for all `n : ℕ` and `[0, 1]` weights. -/
theorem posSemidef_forestMatrix_pathGraph (n : ℕ) {u : offDiagSym2 (Fin n) → ℝ}
    (hu : ∀ e, u e ∈ Set.Icc (0 : ℝ) 1) : (forestMatrix (pathGraph n) u).PosSemidef :=
  posSemidef_forestMatrix (isAcyclic_pathGraph n) fun e _ ↦ hu e

/-- Symmetric unit-diagonal `[0, 1]` matrix on `Fin 3` violating forest ultrametricity. -/
def nonUltrametricMatrixFinThree : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 1, 0], ![1, 1, 1], ![0, 1, 1]]

theorem nonUltrametricMatrixFinThree_def :
    nonUltrametricMatrixFinThree = Matrix.of ![![1, 1, 0], ![1, 1, 1], ![0, 1, 1]] := by rfl

/-- `SimpleGraph.nonUltrametricMatrixFinThree` has determinant `-1`. -/
theorem det_nonUltrametricMatrixFinThree : nonUltrametricMatrixFinThree.det = -1 := by
  rw [nonUltrametricMatrixFinThree, Matrix.det_fin_three]; norm_num

/-- Sharpness of forest ultrametricity: `nonUltrametricMatrixFinThree` is symmetric with unit
diagonal and entries in `[0, 1]`, yet is not positive semidefinite. -/
theorem not_posSemidef_nonUltrametricMatrixFinThree :
    ¬ nonUltrametricMatrixFinThree.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]; rintro ⟨_, hquad⟩
  have hneg : star (![1, -1, 1] : Fin 3 → ℝ) ⬝ᵥ
      nonUltrametricMatrixFinThree.mulVec ![1, -1, 1] = -1 := by
    simp [nonUltrametricMatrixFinThree, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
  linarith [hquad ![1, -1, 1]]

end Witnesses

end SimpleGraph
