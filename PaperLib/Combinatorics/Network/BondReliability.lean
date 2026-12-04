/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Graph.CycleMatroid
public import PaperLib.Probability.Percolation.BernoulliProduct
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Graph.Delete
public import Mathlib.Data.Nat.Choose.Sum
public import TauCeti.Combinatorics.Graph.Connectivity.Component

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bond Percolation, Network Reliability, Deletion-Contraction, and Bernstein Forms

Finite-graph bond percolation reliability on arbitrary multigraphs `G : Graph α β`:
1. **Working subgraph & Bernoulli model**: `Graph.workingSubgraph`, `Graph.bernoulliEdgeMeasure`,
   `Graph.eventProb`, `Graph.bernoulliEdgeMeasure_real_eq_eventProb`, and probability rules.
2. **Reliability functionals & deletion-contraction**: `Graph.connProb`, `Graph.disconnProb`,
   `Graph.allTerminalRel`, `Graph.allTerminalUnrel`, `Graph.pairwiseUnrel`, `Graph.homEdgeProb`,
   and factoring over `G.deleteEdges {e₀.1}` and `G.contractEdges {e₀.1}`.
3. **Bernstein forms**: `Graph.bernsteinForm`, power-basis conversions, near-zero/near-one/global
   comparisons, and homogeneous reliability representations.
4. **Non-vacuity witnesses**: `K₂`, `B₂`, and crossing Bernstein forms.
-/

public section

open MeasureTheory ProbabilityTheory Set Finset
open scoped Graph

universe u v

namespace Graph

/-! ### 1. Working Subgraph and Bernoulli Edge-Percolation Model -/

section WorkingSubgraphAndEventProb

variable {α : Type u} {β : Type v}

/-- The spanning working subgraph of `G` retaining precisely the edges marked `true` by `ω`. -/
def workingSubgraph (G : Graph α β) (ω : E(G) → Bool) : Graph α β :=
  G.restrict {e | ∃ he : e ∈ E(G), ω ⟨e, he⟩ = true}

/-- Definitional unfolding of `Graph.workingSubgraph`. -/
theorem workingSubgraph_def (G : Graph α β) (ω : E(G) → Bool) :
    G.workingSubgraph ω = G.restrict {e | ∃ he : e ∈ E(G), ω ⟨e, he⟩ = true} := by
  rw [workingSubgraph]

/-- The vertex set of `G.workingSubgraph ω` equals `V(G)`. -/
@[simp, grind =]
theorem vertexSet_workingSubgraph (G : Graph α β) (ω : E(G) → Bool) :
    V(G.workingSubgraph ω) = V(G) := by rw [workingSubgraph_def, vertexSet_restrict]

/-- The edge set of `G.workingSubgraph ω` consists of those `e ∈ E(G)` with `ω ⟨e, he⟩ = true`. -/
@[simp, grind =]
theorem edgeSet_workingSubgraph (G : Graph α β) (ω : E(G) → Bool) :
    E(G.workingSubgraph ω) = {e | ∃ he : e ∈ E(G), ω ⟨e, he⟩ = true} := by
  rw [workingSubgraph_def, edgeSet_restrict]
  ext e; simp only [mem_inter_iff, mem_ofPred_eq, and_iff_right_iff_imp]
  exact fun ⟨he, _⟩ ↦ he

/-- Link relation of `G.workingSubgraph ω`: `e` links `x` and `y` iff `G.IsLink e x y` and `e` is
active under `ω`. -/
@[simp, grind =]
theorem workingSubgraph_isLink (G : Graph α β) (ω : E(G) → Bool) (e : β) (x y : α) :
    (G.workingSubgraph ω).IsLink e x y ↔ G.IsLink e x y ∧ ∃ he : e ∈ E(G), ω ⟨e, he⟩ = true := by
  rw [workingSubgraph_def, restrict_isLink, mem_ofPred_eq, and_comm]

/-- For an actual link `h : G.IsLink e x y`, `e` remains a link in `G.workingSubgraph ω` iff
`ω ⟨e, h.edge_mem⟩ = true`. -/
theorem IsLink.workingSubgraph_isLink_iff {G : Graph α β} {ω : E(G) → Bool} {e : β} {x y : α}
    (h : G.IsLink e x y) :
    (G.workingSubgraph ω).IsLink e x y ↔ ω ⟨e, h.edge_mem⟩ = true := by
  simp [h, h.edge_mem]

/-- Every working subgraph is a subgraph of `G`. -/
theorem workingSubgraph_le (G : Graph α β) (ω : E(G) → Bool) : G.workingSubgraph ω ≤ G := by
  rw [workingSubgraph_def]; exact restrict_le

/-- Every working subgraph is a spanning subgraph of `G`. -/
theorem workingSubgraph_isSpanningSubgraph (G : Graph α β) (ω : E(G) → Bool) :
    G.workingSubgraph ω ≤s G :=
  ⟨G.workingSubgraph_le ω, G.vertexSet_workingSubgraph ω⟩

/-- `G.workingSubgraph` is monotone with respect to the pointwise Boolean order on
`E(G) → Bool`. -/
theorem workingSubgraph_mono (G : Graph α β) : Monotone G.workingSubgraph := by
  intro ω₁ ω₂ hle
  rw [workingSubgraph_def, workingSubgraph_def]
  exact G.restrict_mono_right fun e ⟨he, hω₁⟩ ↦ ⟨he, Bool.le_iff_imp.mp (hle ⟨e, he⟩) hω₁⟩

/-- When all edges are active, `G.workingSubgraph (fun _ ↦ true)` equals `G`. -/
@[simp]
theorem workingSubgraph_true (G : Graph α β) : G.workingSubgraph (fun _ ↦ true) = G := by
  refine Graph.ext (G.vertexSet_workingSubgraph _) fun e x y ↦ ?_
  simp only [workingSubgraph_isLink, and_iff_left_iff_imp]
  exact fun h ↦ ⟨h.edge_mem, trivial⟩

/-- When all edges are failed, `G.workingSubgraph (fun _ ↦ false)` has no edges. -/
@[simp]
theorem workingSubgraph_false (G : Graph α β) :
    G.workingSubgraph (fun _ ↦ false) = Graph.noEdge V(G) β := by
  refine Graph.ext (G.vertexSet_workingSubgraph _) fun e x y ↦ ?_
  simp

/-- Deleting the edges marked `false` by `ω` yields `G.workingSubgraph ω`. -/
theorem workingSubgraph_eq_deleteEdges (G : Graph α β) (ω : E(G) → Bool) :
    G.workingSubgraph ω = G.deleteEdges {e | ∃ he : e ∈ E(G), ω ⟨e, he⟩ = false} := by
  refine Graph.ext (G.vertexSet_workingSubgraph _) fun e x y ↦ ?_
  simp only [workingSubgraph_isLink, deleteEdges_isLink, mem_ofPred_eq, not_exists,
    Bool.not_eq_false]
  exact ⟨fun ⟨h, _, hω⟩ ↦ ⟨h, fun _ ↦ hω⟩, fun ⟨h, hnot⟩ ↦ ⟨h, h.edge_mem, hnot h.edge_mem⟩⟩

/-- Inhomogeneous Bernoulli edge-percolation probability measure on `E(G) → Bool`. -/
noncomputable def bernoulliEdgeMeasure (G : Graph α β) (q : E(G) → unitInterval) :
    Measure (E(G) → Bool) :=
  ProbabilityTheory.bernoulliProdMeasure q

/-- Definitional unfolding of `Graph.bernoulliEdgeMeasure`. -/
theorem bernoulliEdgeMeasure_def (G : Graph α β) (q : E(G) → unitInterval) :
    G.bernoulliEdgeMeasure q = ProbabilityTheory.bernoulliProdMeasure q := by
  rw [bernoulliEdgeMeasure]

/-- `G.bernoulliEdgeMeasure q` is a probability measure. -/
instance instIsProbabilityMeasureBernoulliEdgeMeasure (G : Graph α β)
    (q : E(G) → unitInterval) : IsProbabilityMeasure (G.bernoulliEdgeMeasure q) := by
  rw [bernoulliEdgeMeasure_def]; infer_instance

/-- Algebraic probability of an event `A ⊆ (E(G) → Bool)` under real-valued edge survival
weights `q : E(G) → ℝ` on a finite-edge multigraph `G`. -/
noncomputable def eventProb (G : Graph α β) [Fintype E(G)] (q : E(G) → ℝ)
    (A : Set (E(G) → Bool)) : ℝ :=
  let _ : DecidableEq E(G) := Classical.decEq E(G)
  ∑ ω : E(G) → Bool,
    @ite ℝ (ω ∈ A) (Classical.propDecidable _) (∏ e : E(G), if ω e then q e else 1 - q e) 0

/-- Definitional unfolding of `Graph.eventProb`. -/
theorem eventProb_def (G : Graph α β) [Fintype E(G)] (q : E(G) → ℝ) (A : Set (E(G) → Bool)) :
    G.eventProb q A =
      let _ : DecidableEq E(G) := Classical.decEq E(G)
      ∑ ω : E(G) → Bool,
        @ite ℝ (ω ∈ A) (Classical.propDecidable _)
          (∏ e : E(G), if ω e then q e else 1 - q e) 0 := by rw [eventProb]

/-- Sum formula for `Graph.eventProb` using arbitrary `[DecidableEq]` and `[DecidablePred]`
instances. -/
theorem eventProb_eq_sum (G : Graph α β) [Fintype E(G)] [DecidableEq E(G)] (q : E(G) → ℝ)
    (A : Set (E(G) → Bool)) [DecidablePred (· ∈ A)] :
    G.eventProb q A =
      ∑ ω : E(G) → Bool, if ω ∈ A then ∏ e : E(G), if ω e then q e else 1 - q e else 0 := by
  rw [eventProb_def]
  refine Finset.sum_congr (congrArg (@Finset.univ (E(G) → Bool)) (Subsingleton.elim _ _))
    fun ω _ ↦ by by_cases hω : ω ∈ A <;> simp [hω]

/-- Indicator-`tsum` formula for `Graph.eventProb`. -/
theorem eventProb_eq_tsum (G : Graph α β) [Fintype E(G)] (q : E(G) → ℝ)
    (A : Set (E(G) → Bool)) :
    G.eventProb q A =
      ∑' ω : E(G) → Bool,
        A.indicator (fun ω ↦ ∏ e : E(G), if ω e then q e else 1 - q e) ω := by
  classical
  rw [eventProb_eq_sum, tsum_fintype]
  exact Finset.sum_congr rfl fun ω _ ↦ by by_cases hω : ω ∈ A <;> simp [hω]

/-- Identification of the real measure `(G.bernoulliEdgeMeasure q).real A` with `G.eventProb` when
`q : E(G) → unitInterval`. -/
theorem bernoulliEdgeMeasure_real_eq_eventProb (G : Graph α β) [Fintype E(G)]
    (q : E(G) → unitInterval) (A : Set (E(G) → Bool)) :
    (G.bernoulliEdgeMeasure q).real A = G.eventProb (fun e ↦ (q e : ℝ)) A := by
  rw [bernoulliEdgeMeasure_def, bernoulliProdMeasure_real_apply, eventProb_eq_tsum]

/-- The algebraic probability of the empty event is `0`. -/
@[simp]
theorem eventProb_empty (G : Graph α β) [Fintype E(G)] (q : E(G) → ℝ) :
    G.eventProb q ∅ = 0 := by
  classical
  simp [eventProb_eq_sum]

/-- Normalization: `G.eventProb q Set.univ = 1` unconditionally for every real weight vector
`q : E(G) → ℝ`. -/
@[simp]
theorem eventProb_univ (G : Graph α β) [Fintype E(G)] (q : E(G) → ℝ) :
    G.eventProb q Set.univ = 1 := by
  classical
  rw [eventProb_eq_sum]; simp only [mem_univ, ↓reduceIte]
  rw [← Fintype.prod_sum (fun e (b : Bool) ↦ if b then q e else 1 - q e)]
  exact Finset.prod_eq_one fun e _ ↦ by simp

/-- Complement rule: `G.eventProb q Aᶜ = 1 - G.eventProb q A`. -/
theorem eventProb_compl (G : Graph α β) [Fintype E(G)] (q : E(G) → ℝ)
    (A : Set (E(G) → Bool)) : G.eventProb q Aᶜ = 1 - G.eventProb q A := by
  classical
  rw [← G.eventProb_univ q, eventProb_eq_sum, eventProb_eq_sum, eventProb_eq_sum,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun ω _ ↦ by by_cases hω : ω ∈ A <;> simp [hω]

/-- Complement sum identity: `G.eventProb q A + G.eventProb q Aᶜ = 1`. -/
theorem eventProb_add_eventProb_compl (G : Graph α β) [Fintype E(G)] (q : E(G) → ℝ)
    (A : Set (E(G) → Bool)) : G.eventProb q A + G.eventProb q Aᶜ = 1 := by
  rw [eventProb_compl]; ring

/-- Finite additivity of `G.eventProb` for disjoint events. -/
theorem eventProb_union_disjoint (G : Graph α β) [Fintype E(G)] (q : E(G) → ℝ)
    {A B : Set (E(G) → Bool)} (hAB : Disjoint A B) :
    G.eventProb q (A ∪ B) = G.eventProb q A + G.eventProb q B := by
  classical
  rw [eventProb_eq_sum, eventProb_eq_sum, eventProb_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases hA : ω ∈ A
  · simp [hA, Set.disjoint_left.mp hAB hA]
  · by_cases hB : ω ∈ B <;> simp [hA, hB]

/-- Nonnegativity of `G.eventProb` when all edge weights lie in `[0, 1]`. -/
theorem eventProb_nonneg (G : Graph α β) [Fintype E(G)] {q : E(G) → ℝ}
    (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (A : Set (E(G) → Bool)) :
    0 ≤ G.eventProb q A := by
  classical
  rw [eventProb_eq_sum]
  refine Finset.sum_nonneg fun ω _ ↦ ?_
  split_ifs with hω
  · exact Finset.prod_nonneg fun e _ ↦ by cases ω e <;> simp [(hq e).1, sub_nonneg.mpr (hq e).2]
  · exact le_rfl

/-- Upper bound `G.eventProb q A ≤ 1` when all edge weights lie in `[0, 1]`. -/
theorem eventProb_le_one (G : Graph α β) [Fintype E(G)] {q : E(G) → ℝ}
    (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (A : Set (E(G) → Bool)) :
    G.eventProb q A ≤ 1 := by
  linarith [G.eventProb_nonneg hq Aᶜ, G.eventProb_add_eventProb_compl q A]

/-- Monotonicity of `G.eventProb` with respect to event inclusion when all weights lie in
`[0, 1]`. -/
theorem eventProb_mono (G : Graph α β) [Fintype E(G)] {q : E(G) → ℝ}
    (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) {A B : Set (E(G) → Bool)} (hAB : A ⊆ B) :
    G.eventProb q A ≤ G.eventProb q B := by
  classical
  rw [eventProb_eq_sum, eventProb_eq_sum]
  refine Finset.sum_le_sum fun ω _ ↦ ?_
  have hprod : 0 ≤ ∏ e : E(G), if ω e then q e else 1 - q e :=
    Finset.prod_nonneg fun e _ ↦ by cases ω e <;> simp [(hq e).1, sub_nonneg.mpr (hq e).2]
  by_cases hA : ω ∈ A
  · simp [hA, hAB hA]
  · by_cases hB : ω ∈ B <;> simp [hA, hB, hprod]

end WorkingSubgraphAndEventProb

/-! ### 2. Network Reliability Functionals and Deletion-Contraction Identities -/

section ReliabilityAndDeletionContraction

variable {α : Type u} {β : Type v}

/-- Two-terminal connection probability `Rel_G(q; s, v)` that `s` and `v` are reachable in
`G.workingSubgraph ω`. -/
noncomputable def connProb (G : Graph α β) [Fintype E(G)] (q : E(G) → ℝ) (s v : α) : ℝ :=
  G.eventProb q {ω | (G.workingSubgraph ω).Reachable s v}

/-- Definitional unfolding of `Graph.connProb`. -/
theorem connProb_def (G : Graph α β) [Fintype E(G)] (q : E(G) → ℝ) (s v : α) :
    G.connProb q s v = G.eventProb q {ω | (G.workingSubgraph ω).Reachable s v} := by rw [connProb]

/-- Two-terminal unreliability `1 - G.connProb q s v`. -/
noncomputable def disconnProb (G : Graph α β) [Fintype E(G)] (q : E(G) → ℝ) (s v : α) : ℝ :=
  1 - G.connProb q s v

/-- Definitional unfolding of `Graph.disconnProb`. -/
theorem disconnProb_def (G : Graph α β) [Fintype E(G)] (q : E(G) → ℝ) (s v : α) :
    G.disconnProb q s v = 1 - G.connProb q s v := by rw [disconnProb]

/-- Event-probability formula for `Graph.disconnProb`. -/
theorem disconnProb_eq_eventProb (G : Graph α β) [Fintype E(G)] (q : E(G) → ℝ) (s v : α) :
    G.disconnProb q s v = G.eventProb q {ω | ¬ (G.workingSubgraph ω).Reachable s v} := by
  rw [disconnProb_def, connProb_def, ← eventProb_compl]; rfl

/-- All-terminal network reliability: the probability that `G.workingSubgraph ω` is connected. -/
noncomputable def allTerminalRel (G : Graph α β) [Fintype E(G)] (q : E(G) → ℝ) : ℝ :=
  G.eventProb q {ω | (G.workingSubgraph ω).Connected}

/-- Definitional unfolding of `Graph.allTerminalRel`. -/
theorem allTerminalRel_def (G : Graph α β) [Fintype E(G)] (q : E(G) → ℝ) :
    G.allTerminalRel q = G.eventProb q {ω | (G.workingSubgraph ω).Connected} := by
  rw [allTerminalRel]

/-- All-terminal network unreliability `1 - G.allTerminalRel q`. -/
noncomputable def allTerminalUnrel (G : Graph α β) [Fintype E(G)] (q : E(G) → ℝ) : ℝ :=
  1 - G.allTerminalRel q

/-- Definitional unfolding of `Graph.allTerminalUnrel`. -/
theorem allTerminalUnrel_def (G : Graph α β) [Fintype E(G)] (q : E(G) → ℝ) :
    G.allTerminalUnrel q = 1 - G.allTerminalRel q := by rw [allTerminalUnrel]

/-- Event-probability formula for `Graph.allTerminalUnrel`. -/
theorem allTerminalUnrel_eq_eventProb (G : Graph α β) [Fintype E(G)] (q : E(G) → ℝ) :
    G.allTerminalUnrel q = G.eventProb q {ω | ¬ (G.workingSubgraph ω).Connected} := by
  rw [allTerminalUnrel_def, allTerminalRel_def, ← eventProb_compl]; rfl

/-- Total ordered-pair unreliability `∑ u : V(G), ∑ v : V(G), G.disconnProb q u.1 v.1`. -/
noncomputable def pairwiseUnrel (G : Graph α β) [Fintype E(G)] [Fintype V(G)]
    (q : E(G) → ℝ) : ℝ :=
  ∑ u : V(G), ∑ v : V(G), G.disconnProb q u.1 v.1

/-- Definitional unfolding of `Graph.pairwiseUnrel`. -/
theorem pairwiseUnrel_def (G : Graph α β) [Fintype E(G)] [Fintype V(G)] (q : E(G) → ℝ) :
    G.pairwiseUnrel q = ∑ u : V(G), ∑ v : V(G), G.disconnProb q u.1 v.1 := by
  rw [pairwiseUnrel]

/-- Homogeneous edge survival weight vector `fun _ ↦ 1 - p` corresponding to uniform edge
failure probability `p`. -/
def homEdgeProb (G : Graph α β) (p : ℝ) : E(G) → ℝ := fun _ ↦ 1 - p

/-- Definitional unfolding of `Graph.homEdgeProb`. -/
theorem homEdgeProb_def (G : Graph α β) (p : ℝ) : G.homEdgeProb p = fun _ ↦ 1 - p := by
  funext _; rw [homEdgeProb]

/-- Pointwise evaluation of `G.homEdgeProb p`. -/
@[simp, grind =]
theorem homEdgeProb_apply (G : Graph α β) (p : ℝ) (e : E(G)) : G.homEdgeProb p e = 1 - p := by
  rw [homEdgeProb]

private theorem eventProb_branch_eq {G : Graph α β} [Fintype E(G)] [DecidableEq E(G)]
    {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    (e₀ : E(G)) (b : Bool) (eqv : ι' ≃ {e : E(G) // e ≠ e₀})
    (q : E(G) → ℝ) (A : Set (E(G) → Bool)) [DecidablePred (· ∈ A)]
    (A' : Set (ι' → Bool)) [DecidablePred (· ∈ A')]
    (hA : ∀ ω : E(G) → Bool, ω e₀ = b → (ω ∈ A ↔ (fun i : ι' ↦ ω (eqv i).1) ∈ A')) :
    (∑ ω : {ω : E(G) → Bool // ω e₀ = b},
        if ω.1 ∈ A then ∏ e : E(G), if ω.1 e then q e else 1 - q e else 0) =
      (if b then q e₀ else 1 - q e₀) *
        ∑ ω' : ι' → Bool, if ω' ∈ A' then
          ∏ i : ι', if ω' i then q (eqv i).1 else 1 - q (eqv i).1 else 0 := by
  let restrictEquiv : {ω : E(G) → Bool // ω e₀ = b} ≃ (ι' → Bool) :=
    { toFun := fun ω i ↦ ω.1 (eqv i).1
      invFun := fun ω' ↦ ⟨fun e ↦ if he : e = e₀ then b else ω' (eqv.symm ⟨e, he⟩), by simp⟩
      left_inv := fun ⟨ω, hω⟩ ↦ by ext e; by_cases he : e = e₀ <;> simp [he, hω]
      right_inv := fun ω' ↦ by ext i; simp [(eqv i).2] }
  have hprod : ∀ ω : E(G) → Bool, ω e₀ = b →
      (∏ e : E(G), if ω e then q e else 1 - q e) =
        (if b then q e₀ else 1 - q e₀) *
          ∏ i : ι', if ω (eqv i).1 then q (eqv i).1 else 1 - q (eqv i).1 := by
    intro ω hω
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e₀), hω]
    congr 1
    rw [Finset.prod_subtype (Finset.univ.erase e₀) (p := fun e : E(G) ↦ e ≠ e₀) (fun _ ↦ by simp)]
    exact (Fintype.prod_equiv eqv _ _ fun _ ↦ rfl).symm
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv restrictEquiv _ _ fun ⟨ω, hω⟩ ↦ ?_
  simp only [restrictEquiv, Equiv.coe_fn_mk, hA ω hω, hprod ω hω]
  split_ifs <;> simp

private theorem workingSubgraph_eq_deleteEdges_workingSubgraph {G : Graph α β}
    {e₀ : E(G)} {ω : E(G) → Bool} (hω : ω e₀ = false) :
    G.workingSubgraph ω =
      (G.deleteEdges {e₀.1}).workingSubgraph (fun e ↦ ω ⟨e.1, e.2.1⟩) := by
  refine Graph.ext (by simp) fun e x y ↦ ?_
  simp only [workingSubgraph_isLink, deleteEdges_isLink, mem_singleton_iff,
    edgeSet_deleteEdges, mem_sdiff]
  refine ⟨fun ⟨hxy, heG, hωe⟩ ↦ ?_, fun ⟨⟨hxy, _⟩, ⟨heG, _⟩, hωe⟩ ↦ ⟨hxy, heG, hωe⟩⟩
  have hne : e ≠ e₀.1 := by rintro rfl; rw [hω] at hωe; exact Bool.false_ne_true hωe
  exact ⟨⟨hxy, hne⟩, ⟨heG, hne⟩, hωe⟩

private theorem mem_vertexSet_contractEdges_iff {G : Graph α β} {C : Set β} {x : α} :
    G.contractProj C x ∈ V(G.contractEdges C) ↔ x ∈ V(G) := by
  rw [vertexSet_contractEdges]
  exact ⟨fun ⟨_, hy, hyx⟩ ↦ ((G.contractProj_eq_iff_reachable_restrict hy).mp hyx).right_mem,
    fun hx ↦ ⟨x, hx, rfl⟩⟩

private theorem workingSubgraph_contractEdges_reachable_iff {G : Graph α β}
    {e₀ : E(G)} {ω : E(G) → Bool} (hω : ω e₀ = true) (s v : α) :
    ((G.contractEdges {e₀.1}).workingSubgraph
      (fun e ↦ ω ⟨e.1, ((G.edgeSet_contractEdges {e₀.1}).subset e.2).1⟩)).Reachable
        (G.contractProj {e₀.1} s) (G.contractProj {e₀.1} v) ↔
      (G.workingSubgraph ω).Reachable s v := by
  set C : Set β := {e₀.1}
  let H := G.workingSubgraph ω
  let H' := (G.contractEdges C).workingSubgraph
    (fun e ↦ ω ⟨e.1, ((G.edgeSet_contractEdges C).subset e.2).1⟩)
  have hres_le : G.restrict C ≤ H := by
    refine ⟨by simp [H], fun e a b ⟨heC, hab⟩ ↦ ?_⟩
    rw [mem_singleton_iff] at heC; subst heC
    exact (G.workingSubgraph_isLink ω e₀.1 a b).mpr ⟨hab, e₀.2, hω⟩
  constructor
  · intro hr
    obtain ⟨hs', ⟨q⟩⟩ := reachable_def.mp hr; rw [vertexSet_workingSubgraph] at hs'
    have hlift : ∀ {u₁ u₂} (w : H'.Walk u₁ u₂) {a b : α},
        a ∈ V(G) → G.contractProj C a = u₁ → G.contractProj C b = u₂ → H.Reachable a b := by
      intro u₁ u₂ w; induction w with
      | nil =>
        intro a b ha hau hbu
        exact ((G.contractProj_eq_iff_reachable_restrict ha).mp (hau.trans hbu.symm)).mono hres_le
      | @cons u₁ m u₂ e he w' ih =>
        intro a b ha hau hbu
        rw [workingSubgraph_isLink, contractEdges_isLink] at he
        obtain ⟨⟨x₁, y₁, hx₁y₁, _, hx₁u, hy₁m⟩, hecon, hωe⟩ := he
        have hax₁ : H.Reachable a x₁ :=
          ((G.contractProj_eq_iff_reachable_restrict ha).mp (hau.trans hx₁u.symm)).mono hres_le
        have hx₁y₁' : H.Reachable x₁ y₁ := IsLink.reachable (e := e)
          ((G.workingSubgraph_isLink ω e x₁ y₁).mpr
            ⟨hx₁y₁, ((G.edgeSet_contractEdges C).subset hecon).1, hωe⟩)
        exact hax₁.trans (hx₁y₁'.trans (ih hx₁y₁.right_mem hy₁m hbu))
    exact hlift q (mem_vertexSet_contractEdges_iff.mp hs') rfl rfl
  · intro hr
    obtain ⟨hs, ⟨p⟩⟩ := reachable_def.mp hr; clear hr; rw [vertexSet_workingSubgraph] at hs
    induction p with
    | nil =>
      exact Reachable.refl
        (by rw [vertexSet_workingSubgraph]; exact mem_vertexSet_contractEdges_iff.mpr hs)
    | @cons a b _ e he p' ih =>
      rw [workingSubgraph_isLink] at he; obtain ⟨hab, heG, hωe⟩ := he
      by_cases heC : e ∈ C
      · have hres_ab : (G.restrict C).Reachable a b :=
          IsLink.reachable (e := e) (by rw [restrict_isLink]; exact ⟨heC, hab⟩)
        rw [(G.contractProj_eq_iff_reachable_restrict hab.left_mem).mpr hres_ab]
        exact ih hab.right_mem
      · exact (IsLink.reachable (e := e) (by
          rw [workingSubgraph_isLink, contractEdges_isLink]
          exact ⟨⟨a, b, hab, heC, rfl, rfl⟩,
            by rw [edgeSet_contractEdges]; exact ⟨heG, heC⟩, hωe⟩)).trans (ih hab.right_mem)

private theorem workingSubgraph_contractEdges_connected_iff {G : Graph α β}
    {e₀ : E(G)} {ω : E(G) → Bool} (hω : ω e₀ = true) :
    ((G.contractEdges {e₀.1}).workingSubgraph
      (fun e ↦ ω ⟨e.1, ((G.edgeSet_contractEdges {e₀.1}).subset e.2).1⟩)).Connected ↔
      (G.workingSubgraph ω).Connected := by
  rw [connected_iff_forall_reachable, connected_iff_forall_reachable]
  simp only [vertexSet_workingSubgraph, vertexSet_contractEdges]
  refine ⟨fun ⟨hne, hall⟩ ↦ ⟨Set.image_nonempty.mp hne, fun x y hx hy ↦
      (workingSubgraph_contractEdges_reachable_iff hω x y).mp
        (hall (mem_image_of_mem _ hx) (mem_image_of_mem _ hy))⟩,
    fun ⟨hne, hall⟩ ↦ ⟨hne.image _, ?_⟩⟩
  rintro u v ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
  exact (workingSubgraph_contractEdges_reachable_iff hω x y).mpr (hall hx hy)

private def deleteEdgeEquiv (G : Graph α β) (e₀ : E(G)) :
    E(G.deleteEdges {e₀.1}) ≃ {e : E(G) // e ≠ e₀} where
  toFun e := ⟨⟨e.1, e.2.1⟩, fun h ↦ e.2.2 (congrArg Subtype.val h)⟩
  invFun e := ⟨e.1.1, ⟨e.1.2, fun h ↦ e.2 (Subtype.ext h)⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def contractEdgeEquiv (G : Graph α β) (e₀ : E(G)) :
    E(G.contractEdges {e₀.1}) ≃ {e : E(G) // e ≠ e₀} where
  toFun e :=
    have he : e.1 ∈ E(G) \ {e₀.1} := (G.edgeSet_contractEdges {e₀.1}).subset e.2
    ⟨⟨e.1, he.1⟩, fun h ↦ he.2 (congrArg Subtype.val h)⟩
  invFun e := ⟨e.1.1, by rw [edgeSet_contractEdges]; exact ⟨e.1.2, fun h ↦ e.2 (Subtype.ext h)⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem eventProb_eq_add_deleteEdges_contractEdges_of_iff
    {G : Graph α β} [Fintype E(G)] (q : E(G) → ℝ) (e₀ : E(G))
    [Fintype E(G.deleteEdges {e₀.1})] [Fintype E(G.contractEdges {e₀.1})]
    (A : Set (E(G) → Bool))
    (Adel : Set (E(G.deleteEdges {e₀.1}) → Bool))
    (Acon : Set (E(G.contractEdges {e₀.1}) → Bool))
    (hdel : ∀ ω : E(G) → Bool, ω e₀ = false →
      (ω ∈ A ↔ (fun e : E(G.deleteEdges {e₀.1}) ↦ ω ⟨e.1, e.2.1⟩) ∈ Adel))
    (hcon : ∀ ω : E(G) → Bool, ω e₀ = true →
      (ω ∈ A ↔ (fun e : E(G.contractEdges {e₀.1}) ↦
        ω ⟨e.1, ((G.edgeSet_contractEdges {e₀.1}).subset e.2).1⟩) ∈ Acon)) :
    G.eventProb q A =
      (1 - q e₀) * (G.deleteEdges {e₀.1}).eventProb (fun e ↦ q ⟨e.1, e.2.1⟩) Adel +
      q e₀ * (G.contractEdges {e₀.1}).eventProb
        (fun e ↦ q ⟨e.1, ((G.edgeSet_contractEdges {e₀.1}).subset e.2).1⟩) Acon := by
  classical
  rw [eventProb_eq_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun ω : E(G) → Bool ↦ ω e₀ = false)]
  have hfil : Finset.univ.filter (fun ω : E(G) → Bool ↦ ¬ ω e₀ = false) =
      Finset.univ.filter (fun ω : E(G) → Bool ↦ ω e₀ = true) := by ext ω; cases ω e₀ <;> simp
  have hs₀ : (∑ ω ∈ Finset.univ.filter (fun ω : E(G) → Bool ↦ ω e₀ = false),
      if ω ∈ A then ∏ e : E(G), if ω e then q e else 1 - q e else 0) =
      ∑ ω : {ω : E(G) → Bool // ω e₀ = false},
        if ω.1 ∈ A then ∏ e : E(G), if ω.1 e then q e else 1 - q e else 0 :=
    Finset.sum_subtype _ (fun _ ↦ by simp) _
  have hs₁ : (∑ ω ∈ Finset.univ.filter (fun ω : E(G) → Bool ↦ ω e₀ = true),
      if ω ∈ A then ∏ e : E(G), if ω e then q e else 1 - q e else 0) =
      ∑ ω : {ω : E(G) → Bool // ω e₀ = true},
        if ω.1 ∈ A then ∏ e : E(G), if ω.1 e then q e else 1 - q e else 0 :=
    Finset.sum_subtype _ (fun _ ↦ by simp) _
  rw [hfil, hs₀, hs₁,
    eventProb_branch_eq e₀ false (G.deleteEdgeEquiv e₀) q A Adel hdel,
    eventProb_branch_eq e₀ true (G.contractEdgeEquiv e₀) q A Acon hcon,
    eventProb_eq_sum, eventProb_eq_sum]
  simp only [Bool.false_eq_true, ↓reduceIte]; rfl

/-- **Deletion-contraction identity for two-terminal connection probability**: factoring over any
edge `e₀ ∈ E(G)` splits `G.connProb q s v` into failure (`1 - q e₀`) on `G \ {e₀}` and survival
(`q e₀`) on `G / {e₀}`. -/
theorem connProb_eq_add_deleteEdges_contractEdges (G : Graph α β) [Fintype E(G)]
    (q : E(G) → ℝ) (e₀ : E(G))
    [Fintype E(G.deleteEdges {e₀.1})] [Fintype E(G.contractEdges {e₀.1})]
    (s v : α) :
    G.connProb q s v =
      (1 - q e₀) * (G.deleteEdges {e₀.1}).connProb (fun e ↦ q ⟨e.1, e.2.1⟩) s v +
      q e₀ * (G.contractEdges {e₀.1}).connProb
        (fun e ↦ q ⟨e.1, ((G.edgeSet_contractEdges {e₀.1}).subset e.2).1⟩)
        (G.contractProj {e₀.1} s) (G.contractProj {e₀.1} v) := by
  rw [connProb_def, connProb_def, connProb_def]
  refine eventProb_eq_add_deleteEdges_contractEdges_of_iff q e₀ _ _ _
    (fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq]; rw [workingSubgraph_eq_deleteEdges_workingSubgraph hω])
    fun ω hω ↦ (workingSubgraph_contractEdges_reachable_iff hω s v).symm

/-- **Deletion-contraction identity for two-terminal unreliability**. -/
theorem disconnProb_eq_add_deleteEdges_contractEdges (G : Graph α β) [Fintype E(G)]
    (q : E(G) → ℝ) (e₀ : E(G))
    [Fintype E(G.deleteEdges {e₀.1})] [Fintype E(G.contractEdges {e₀.1})]
    (s v : α) :
    G.disconnProb q s v =
      (1 - q e₀) * (G.deleteEdges {e₀.1}).disconnProb (fun e ↦ q ⟨e.1, e.2.1⟩) s v +
      q e₀ * (G.contractEdges {e₀.1}).disconnProb
        (fun e ↦ q ⟨e.1, ((G.edgeSet_contractEdges {e₀.1}).subset e.2).1⟩)
        (G.contractProj {e₀.1} s) (G.contractProj {e₀.1} v) := by
  simp only [disconnProb_def]; rw [G.connProb_eq_add_deleteEdges_contractEdges q e₀ s v]; ring

/-- **Deletion-contraction identity for all-terminal network reliability**. -/
theorem allTerminalRel_eq_add_deleteEdges_contractEdges (G : Graph α β) [Fintype E(G)]
    (q : E(G) → ℝ) (e₀ : E(G))
    [Fintype E(G.deleteEdges {e₀.1})] [Fintype E(G.contractEdges {e₀.1})] :
    G.allTerminalRel q =
      (1 - q e₀) * (G.deleteEdges {e₀.1}).allTerminalRel (fun e ↦ q ⟨e.1, e.2.1⟩) +
      q e₀ * (G.contractEdges {e₀.1}).allTerminalRel
        (fun e ↦ q ⟨e.1, ((G.edgeSet_contractEdges {e₀.1}).subset e.2).1⟩) := by
  rw [allTerminalRel_def, allTerminalRel_def, allTerminalRel_def]
  refine eventProb_eq_add_deleteEdges_contractEdges_of_iff q e₀ _ _ _
    (fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq]; rw [workingSubgraph_eq_deleteEdges_workingSubgraph hω])
    fun ω hω ↦ (workingSubgraph_contractEdges_connected_iff hω).symm

/-- **Deletion-contraction identity for all-terminal network unreliability**. -/
theorem allTerminalUnrel_eq_add_deleteEdges_contractEdges (G : Graph α β) [Fintype E(G)]
    (q : E(G) → ℝ) (e₀ : E(G))
    [Fintype E(G.deleteEdges {e₀.1})] [Fintype E(G.contractEdges {e₀.1})] :
    G.allTerminalUnrel q =
      (1 - q e₀) * (G.deleteEdges {e₀.1}).allTerminalUnrel (fun e ↦ q ⟨e.1, e.2.1⟩) +
      q e₀ * (G.contractEdges {e₀.1}).allTerminalUnrel
        (fun e ↦ q ⟨e.1, ((G.edgeSet_contractEdges {e₀.1}).subset e.2).1⟩) := by
  simp only [allTerminalUnrel_def]
  rw [G.allTerminalRel_eq_add_deleteEdges_contractEdges q e₀]; ring

end ReliabilityAndDeletionContraction

/-! ### 3. Bernstein Reliability Form and Bauer--Boesch--Suffel--Van Slyke Comparisons -/

section BernsteinAndReliabilityPolynomials

/-- Bernstein/binomial reliability form `∑ k ≤ m, b k * p ^ k * (1 - p) ^ (m - k)`. -/
def bernsteinForm (b : ℕ → ℝ) (m : ℕ) (p : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1), b k * p ^ k * (1 - p) ^ (m - k)

/-- Definitional unfolding of `Graph.bernsteinForm`. -/
theorem bernsteinForm_def (b : ℕ → ℝ) (m : ℕ) (p : ℝ) :
    bernsteinForm b m p = ∑ k ∈ Finset.range (m + 1), b k * p ^ k * (1 - p) ^ (m - k) := by
  rw [bernsteinForm]

/-- Evaluation of `bernsteinForm` at `p = 0`. -/
@[simp]
theorem bernsteinForm_zero (b : ℕ → ℝ) (m : ℕ) : bernsteinForm b m 0 = b 0 := by
  rw [bernsteinForm_def, ← show b 0 * (0 : ℝ) ^ 0 * (1 - 0) ^ (m - 0) = b 0 by simp]
  exact Finset.sum_eq_single 0 (fun _ _ hne ↦ by rw [zero_pow hne, mul_zero, zero_mul]) (by simp)

/-- Evaluation of `bernsteinForm` at `p = 1`. -/
@[simp]
theorem bernsteinForm_one (b : ℕ → ℝ) (m : ℕ) : bernsteinForm b m 1 = b m := by
  rw [bernsteinForm_def, ← show b m * (1 : ℝ) ^ m * (1 - 1) ^ (m - m) = b m by simp]
  refine Finset.sum_eq_single m (fun k hk hne ↦ ?_) (by simp)
  have hlt : k < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hne
  rw [sub_self, zero_pow (Nat.sub_ne_zero_of_lt hlt), mul_zero]

/-- Pointwise addition of coefficient sequences distributes across `bernsteinForm`. -/
theorem bernsteinForm_add (b c : ℕ → ℝ) (m : ℕ) (p : ℝ) :
    bernsteinForm (fun k ↦ b k + c k) m p = bernsteinForm b m p + bernsteinForm c m p := by
  simp only [bernsteinForm_def, add_mul, Finset.sum_add_distrib]

/-- Pointwise subtraction of coefficient sequences distributes across `bernsteinForm`. -/
theorem bernsteinForm_sub (b c : ℕ → ℝ) (m : ℕ) (p : ℝ) :
    bernsteinForm (fun k ↦ c k - b k) m p = bernsteinForm c m p - bernsteinForm b m p := by
  simp only [bernsteinForm_def, sub_mul, Finset.sum_sub_distrib]

/-- Finite sums of `bernsteinForm`s commute with summation of coefficient sequences. -/
theorem bernsteinForm_sum {ι : Type*} (s : Finset ι) (b : ι → ℕ → ℝ) (m : ℕ) (p : ℝ) :
    ∑ i ∈ s, bernsteinForm (b i) m p = bernsteinForm (fun k ↦ ∑ i ∈ s, b i k) m p := by
  simp only [bernsteinForm_def]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ by simp_rw [Finset.sum_mul]

/-- Reflection symmetry: `bernsteinForm (fun k ↦ b (m - k)) m (1 - p) = bernsteinForm b m p`. -/
theorem bernsteinForm_one_sub (b : ℕ → ℝ) (m : ℕ) (p : ℝ) :
    bernsteinForm (fun k ↦ b (m - k)) m (1 - p) = bernsteinForm b m p := by
  rw [bernsteinForm_def, bernsteinForm_def, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hidx : m + 1 - 1 - k = m - k := by omega
  rw [hidx, Nat.sub_sub_self hkm, sub_sub_cancel]; ring

private lemma sum_range_sum_sub_eq_sum_range_sum_range (m : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ j ∈ Finset.range (m + 1), ∑ r ∈ Finset.range (m - j + 1), f j r =
      ∑ k ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (k + 1), f j (k - j) := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ ↦ ⟨p.1 + p.2, p.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨j, r⟩ hp; simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢; omega
  · rintro ⟨j₁, r₁⟩ _ ⟨j₂, r₂⟩ _ h
    simp only [Sigma.mk.inj_iff] at h; rcases h with ⟨hsum, hj⟩; cases hj; congr 1; omega
  · rintro ⟨k, j⟩ hk
    simp only [Finset.mem_sigma, Finset.mem_range] at hk
    refine ⟨⟨j, k - j⟩, by simp only [Finset.mem_sigma, Finset.mem_range]; omega, ?_⟩
    simp [Nat.add_sub_of_le (Nat.lt_succ_iff.mp hk.2)]
  · intro _ _; simp

/-- Expansion of `bernsteinForm b m p` in the standard power basis `p ^ k`. -/
theorem bernsteinForm_eq_sum_pow (b : ℕ → ℝ) (m : ℕ) (p : ℝ) :
    bernsteinForm b m p =
      ∑ k ∈ Finset.range (m + 1),
        (∑ j ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ (k - j) * ((m - j).choose (k - j) : ℝ) * b j) * p ^ k := by
  rw [bernsteinForm_def]
  have h1 : ∀ j ∈ Finset.range (m + 1), b j * p ^ j * (1 - p) ^ (m - j) =
      ∑ r ∈ Finset.range (m - j + 1),
        (-1 : ℝ) ^ r * ((m - j).choose r : ℝ) * b j * p ^ (j + r) := by
    intro j _
    have hpow : (1 - p) ^ (m - j) =
        ∑ r ∈ Finset.range (m - j + 1), (-1 : ℝ) ^ r * p ^ r * ((m - j).choose r : ℝ) := by
      rw [sub_eq_add_neg, add_comm, add_pow]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [one_pow, mul_one, neg_pow]
    rw [hpow, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [pow_add]; ring
  rw [Finset.sum_congr rfl h1, sum_range_sum_sub_eq_sum_range_sum_range m
    (fun j r ↦ (-1 : ℝ) ^ r * ((m - j).choose r : ℝ) * b j * p ^ (j + r))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]

/-- Conversion from the standard power basis `∑ k ≤ m, a k * p ^ k` to `bernsteinForm`. -/
theorem sum_pow_eq_bernsteinForm (a : ℕ → ℝ) (m : ℕ) (p : ℝ) :
    ∑ r ∈ Finset.range (m + 1), a r * p ^ r =
      bernsteinForm
        (fun k ↦ ∑ r ∈ Finset.range (k + 1), ((m - r).choose (k - r) : ℝ) * a r) m p := by
  rw [bernsteinForm_def]
  have h1 : ∀ r ∈ Finset.range (m + 1), a r * p ^ r =
      ∑ s ∈ Finset.range (m - r + 1),
        ((m - r).choose s : ℝ) * a r * p ^ (r + s) * (1 - p) ^ (m - (r + s)) := by
    intro r _
    have hpow : (1 : ℝ) = ∑ s ∈ Finset.range (m - r + 1),
        p ^ s * (1 - p) ^ (m - r - s) * ((m - r).choose s : ℝ) := by
      simpa [add_sub_cancel, one_pow] using add_pow p (1 - p) (m - r)
    conv_lhs => rw [← mul_one (a r * p ^ r), hpow, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [pow_add, Nat.sub_add_eq]; ring
  rw [Finset.sum_congr rfl h1, sum_range_sum_sub_eq_sum_range_sum_range m
    (fun r s ↦ ((m - r).choose s : ℝ) * a r * p ^ (r + s) * (1 - p) ^ (m - (r + s)))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp_rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))]

/-- **Bauer--Boesch--Suffel--Van Slyke near-zero comparison lemma (strict on `(0, p']`)**:
if `b` and `c` agree before index `i ≤ m` and `b i < c i`, then `bernsteinForm b m p <
bernsteinForm c m p` on some nontrivial interval `(0, p'] ⊆ (0, 1]`. -/
theorem bernsteinForm_lt_near_zero {b c : ℕ → ℝ} {i m : ℕ} (him : i ≤ m)
    (heq : ∀ j < i, b j = c j) (hlt : b i < c i) :
    ∃ p' ∈ Set.Ioc (0 : ℝ) 1, ∀ p ∈ Set.Ioc 0 p', bernsteinForm b m p < bernsteinForm c m p := by
  let d : ℕ → ℝ := fun k ↦ c k - b k
  let δ : ℝ := d i * (1 / 2 : ℝ) ^ (m - i)
  have hδ : 0 < δ := mul_pos (sub_pos.mpr hlt) (pow_pos (by norm_num) _)
  let M : ℝ := ∑ k ∈ Finset.Icc (i + 1) m, |d k|
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let p' : ℝ := min (1 / 2 : ℝ) (δ / (2 * (M + 1)))
  have hp'_pos : 0 < p' := lt_min (by norm_num) (div_pos hδ (by linarith))
  refine ⟨p', ⟨hp'_pos, by linarith [min_le_left (1 / 2 : ℝ) (δ / (2 * (M + 1)))]⟩, fun p hp ↦ ?_⟩
  have hp_pos : 0 < p := hp.1
  have hp_half : p ≤ 1 / 2 := hp.2.trans (min_le_left _ _)
  have hp_bound : p ≤ δ / (2 * (M + 1)) := hp.2.trans (min_le_right _ _)
  rw [← sub_pos, ← bernsteinForm_sub, bernsteinForm_def]
  have hsplit : (∑ k ∈ Finset.range (m + 1), d k * p ^ k * (1 - p) ^ (m - k)) =
      d i * p ^ i * (1 - p) ^ (m - i) +
        ∑ k ∈ Finset.Icc (i + 1) m, d k * p ^ k * (1 - p) ^ (m - k) := by
    have hs1 : Finset.range (m + 1) = insert i (Finset.range i ∪ Finset.Icc (i + 1) m) := by
      ext k; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_range, Finset.mem_Icc]
      omega
    have hnot : i ∉ Finset.range i ∪ Finset.Icc (i + 1) m := by
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.range i) (Finset.Icc (i + 1) m) := by
      rw [Finset.disjoint_left]; intro k hk₁ hk₂
      simp only [Finset.mem_range] at hk₁; simp only [Finset.mem_Icc] at hk₂; omega
    rw [hs1, Finset.sum_insert hnot, Finset.sum_union hdisj,
      Finset.sum_eq_zero fun k hk ↦ by simp [d, heq k (Finset.mem_range.mp hk)], zero_add]
  have htail : -(p ^ i * (p * M)) ≤
      ∑ k ∈ Finset.Icc (i + 1) m, d k * p ^ k * (1 - p) ^ (m - k) := by
    calc -(p ^ i * (p * M)) = ∑ k ∈ Finset.Icc (i + 1) m, -(p ^ i * (p * |d k|)) := by
          simp only [M, Finset.mul_sum, Finset.sum_neg_distrib]
      _ ≤ ∑ k ∈ Finset.Icc (i + 1) m, d k * p ^ k * (1 - p) ^ (m - k) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hki : i + 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hpow_k : p ^ k = p ^ i * (p * p ^ (k - (i + 1))) := by
          conv_lhs => rw [show k = i + (1 + (k - (i + 1))) by omega, pow_add, pow_add, pow_one]
        have hr_nonneg : 0 ≤ p ^ (k - (i + 1)) * (1 - p) ^ (m - k) :=
          mul_nonneg (pow_nonneg hp_pos.le _) (pow_nonneg (by linarith) _)
        have hr_le : p ^ (k - (i + 1)) * (1 - p) ^ (m - k) ≤ 1 :=
          (mul_le_mul (pow_le_one₀ hp_pos.le (by linarith))
            (pow_le_one₀ (by linarith) (by linarith))
            (pow_nonneg (by linarith) _) zero_le_one).trans_eq (one_mul 1)
        have hstep : -|d k| ≤ d k * (p ^ (k - (i + 1)) * (1 - p) ^ (m - k)) := by
          calc -|d k| ≤ (-|d k|) * (p ^ (k - (i + 1)) * (1 - p) ^ (m - k)) := by
                simpa [neg_mul] using neg_le_neg (mul_le_of_le_one_right (abs_nonneg _) hr_le)
            _ ≤ d k * (p ^ (k - (i + 1)) * (1 - p) ^ (m - k)) :=
                mul_le_mul_of_nonneg_right (neg_abs_le _) hr_nonneg
        calc -(p ^ i * (p * |d k|)) = p ^ i * p * (-|d k|) := by ring
          _ ≤ p ^ i * p * (d k * (p ^ (k - (i + 1)) * (1 - p) ^ (m - k))) :=
              mul_le_mul_of_nonneg_left hstep (by positivity)
          _ = d k * p ^ k * (1 - p) ^ (m - k) := by rw [hpow_k]; ring
  have hlead : p ^ i * δ ≤ d i * p ^ i * (1 - p) ^ (m - i) := by
    have hpow_ge : (1 / 2 : ℝ) ^ (m - i) ≤ (1 - p) ^ (m - i) := by gcongr; linarith
    have hdi : 0 < d i := sub_pos.mpr hlt
    have : p ^ i * (d i * (1 / 2 : ℝ) ^ (m - i)) ≤ p ^ i * (d i * (1 - p) ^ (m - i)) := by gcongr
    linarith [show p ^ i * (d i * (1 - p) ^ (m - i)) = d i * p ^ i * (1 - p) ^ (m - i) by ring]
  have hpM_lt : p * M < δ := by
    have hpM1 : p * M ≤ (δ / (2 * (M + 1))) * M := mul_le_mul_of_nonneg_right hp_bound hM
    have hdiv : (δ / (2 * (M + 1))) * M ≤ δ / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  have hpos_factor : 0 < p ^ i * (δ - p * M) := mul_pos (pow_pos hp_pos i) (sub_pos.mpr hpM_lt)
  linarith [hsplit]

/-- Non-strict near-zero comparison corollary on `[0, p']`. -/
theorem bernsteinForm_le_near_zero {b c : ℕ → ℝ} {i m : ℕ} (him : i ≤ m)
    (heq : ∀ j < i, b j = c j) (hlt : b i < c i) :
    ∃ p' ∈ Set.Ioc (0 : ℝ) 1, ∀ p ∈ Set.Icc 0 p', bernsteinForm b m p ≤ bernsteinForm c m p := by
  obtain ⟨p', hp', hlt_on⟩ := bernsteinForm_lt_near_zero him heq hlt
  refine ⟨p', hp', fun p hp ↦ ?_⟩
  rcases eq_or_lt_of_le hp.1 with rfl | hpos
  · rw [bernsteinForm_zero, bernsteinForm_zero]
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    exacts [hlt.le, (heq 0 hipos).le]
  · exact (hlt_on p ⟨hpos, hp.2⟩).le

/-- **Bauer--Boesch--Suffel--Van Slyke near-one comparison lemma (strict on `[p', 1)`)**:
if `b` and `c` agree at the top indices `m - j` for `j < i ≤ m` and `b (m - i) < c (m - i)`, then
`bernsteinForm b m p < bernsteinForm c m p` on some nontrivial interval `[p', 1) ⊆ [0, 1)`. -/
theorem bernsteinForm_lt_near_one {b c : ℕ → ℝ} {i m : ℕ} (him : i ≤ m)
    (heq : ∀ j < i, b (m - j) = c (m - j)) (hlt : b (m - i) < c (m - i)) :
    ∃ p' ∈ Set.Ico (0 : ℝ) 1, ∀ p ∈ Set.Ico p' 1, bernsteinForm b m p < bernsteinForm c m p := by
  obtain ⟨q', hq', hlt_on⟩ :=
    bernsteinForm_lt_near_zero (b := fun k ↦ b (m - k)) (c := fun k ↦ c (m - k)) him heq hlt
  refine ⟨1 - q', ⟨sub_nonneg.mpr hq'.2, sub_lt_self 1 hq'.1⟩, fun p hp ↦ ?_⟩
  rw [← bernsteinForm_one_sub b m p, ← bernsteinForm_one_sub c m p]
  exact hlt_on (1 - p) ⟨sub_pos.mpr hp.2, by linarith [hp.1]⟩

/-- Non-strict near-one comparison corollary on `[p', 1]`. -/
theorem bernsteinForm_le_near_one {b c : ℕ → ℝ} {i m : ℕ} (him : i ≤ m)
    (heq : ∀ j < i, b (m - j) = c (m - j)) (hlt : b (m - i) < c (m - i)) :
    ∃ p' ∈ Set.Ico (0 : ℝ) 1, ∀ p ∈ Set.Icc p' 1, bernsteinForm b m p ≤ bernsteinForm c m p := by
  obtain ⟨p', hp', hlt_on⟩ := bernsteinForm_lt_near_one him heq hlt
  refine ⟨p', hp', fun p hp ↦ ?_⟩
  rcases eq_or_lt_of_le hp.2 with rfl | hlt1
  · rw [bernsteinForm_one, bernsteinForm_one]
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    exacts [by simpa using hlt.le, by simpa using (heq 0 hipos).le]
  · exact (hlt_on p ⟨hp.1, hlt1⟩).le

/-- **Global coefficient dominance**: if `b j ≤ c j` for all `j ≤ m`, then
`bernsteinForm b m p ≤ bernsteinForm c m p` for every `p ∈ [0, 1]`. -/
theorem bernsteinForm_le_on_unitInterval {b c : ℕ → ℝ} {m : ℕ}
    (hle : ∀ j ≤ m, b j ≤ c j) :
    ∀ p ∈ Set.Icc (0 : ℝ) 1, bernsteinForm b m p ≤ bernsteinForm c m p := by
  intro p hp; rw [bernsteinForm_def, bernsteinForm_def]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hbasis : 0 ≤ p ^ k * (1 - p) ^ (m - k) :=
    mul_nonneg (pow_nonneg hp.1 k) (pow_nonneg (sub_nonneg.mpr hp.2) (m - k))
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (hle k hkm) hbasis

section HomBernsteinRepresentations

variable {α : Type u} {β : Type v}

private theorem workingSubgraph_decide_notMem_eq_deleteEdges {G : Graph α β} (F : Finset E(G)) :
    G.workingSubgraph (fun e ↦ @decide (e ∉ F) (Classical.propDecidable _)) =
      G.deleteEdges (Subtype.val '' (F : Set E(G))) := by
  refine Graph.ext (G.vertexSet_workingSubgraph _) fun e x y ↦ ?_
  simp only [workingSubgraph_isLink, deleteEdges_isLink, Set.mem_image]
  constructor
  · rintro ⟨hxy, _, hnot⟩
    rw [@decide_eq_true_eq _ (Classical.propDecidable _)] at hnot
    exact ⟨hxy, fun ⟨f, hfF, hfe⟩ ↦ hnot (hfe ▸ hfF)⟩
  · rintro ⟨hxy, hnot⟩
    refine ⟨hxy, hxy.edge_mem, ?_⟩
    rw [@decide_eq_true_eq _ (Classical.propDecidable _)]
    exact fun hmem ↦ hnot ⟨⟨e, hxy.edge_mem⟩, hmem, rfl⟩

private theorem eventProb_hom_eq_bernsteinForm_of_finset {G : Graph α β} [Fintype E(G)]
    (p : ℝ) (A : Set (E(G) → Bool)) (P : Finset E(G) → Prop)
    (hAP : ∀ F : Finset E(G),
      (fun e : E(G) ↦ @decide (e ∉ F) (Classical.propDecidable _)) ∈ A ↔ P F) :
    G.eventProb (fun _ ↦ 1 - p) A =
      bernsteinForm (fun k ↦ ∑ F : Finset E(G) with F.card = k,
          @ite ℝ (P F) (Classical.propDecidable _) 1 0) (Fintype.card E(G)) p := by
  classical
  rw [eventProb_eq_sum]
  let failEquiv : (E(G) → Bool) ≃ Finset E(G) :=
    { toFun := fun ω ↦ Finset.univ.filter (fun e : E(G) ↦ ω e = false)
      invFun := fun F e ↦ @decide (e ∉ F) (Classical.propDecidable _)
      left_inv := fun ω ↦ by ext e; cases h : ω e <;> simp [h]
      right_inv := fun F ↦ by ext e; simp }
  have hsum :
      (∑ ω : E(G) → Bool,
          if ω ∈ A then ∏ e : E(G), if ω e then 1 - p else 1 - (1 - p) else 0) =
        ∑ F : Finset E(G),
          if P F then p ^ F.card * (1 - p) ^ (Fintype.card E(G) - F.card) else 0 := by
    refine Fintype.sum_equiv failEquiv _ _ fun ω ↦ ?_
    have hmem : ω ∈ A ↔ P (failEquiv ω) := by
      conv_lhs => rw [(failEquiv.left_inv ω).symm]
      exact hAP (failEquiv ω)
    rw [hmem]
    split_ifs with hP
    · let F : Finset E(G) := failEquiv ω
      have hF : F = Finset.univ.filter (fun e : E(G) ↦ ω e = false) := rfl
      have hpart := Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset E(G))
        (fun e ↦ ω e = false) (fun e ↦ if ω e then 1 - p else 1 - (1 - p))
      have h1 : (∏ e ∈ F, if ω e then 1 - p else 1 - (1 - p)) = p ^ F.card := by
        rw [← Finset.prod_const p]
        exact Finset.prod_congr rfl fun e he ↦ by simp [(Finset.mem_filter.mp he).2]
      have hfil : Finset.univ.filter (fun e : E(G) ↦ ¬ ω e = false) = Finset.univ \ F := by
        ext e; simp [F, failEquiv]
      have h2 : (∏ e ∈ Finset.univ.filter (fun e : E(G) ↦ ¬ ω e = false),
          if ω e then 1 - p else 1 - (1 - p)) = (1 - p) ^ (Fintype.card E(G) - F.card) := by
        rw [hfil, ← Finset.card_univ, ← Finset.card_sdiff_of_subset (Finset.subset_univ F),
          ← Finset.prod_const (1 - p)]
        refine Finset.prod_congr rfl fun e he ↦ ?_
        have hne : ω e ≠ false := fun h ↦
          (Finset.mem_sdiff.mp he).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ e, h⟩)
        simp [Bool.eq_true_of_not_eq_false hne]
      rw [← hpart, ← hF, h1, h2]
    · rfl
  rw [hsum, bernsteinForm_def, ← Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Finset E(G))))
    (t := Finset.range (Fintype.card E(G) + 1)) (g := fun F : Finset E(G) ↦ F.card)
    (fun F _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ F)))
    (fun F : Finset E(G) ↦
      if P F then p ^ F.card * (1 - p) ^ (Fintype.card E(G) - F.card) else 0)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun F hF ↦ ?_
  rw [(Finset.mem_filter.mp hF).2]; split_ifs <;> ring

/-- Bernstein reliability representation of homogeneous two-terminal connection probability. -/
theorem connProb_hom_eq_bernsteinForm (G : Graph α β) [Fintype E(G)] (p : ℝ) (s v : α) :
    G.connProb (fun _ ↦ 1 - p) s v =
      bernsteinForm (fun k ↦ ∑ F : Finset E(G) with F.card = k,
          @ite ℝ ((G.deleteEdges (Subtype.val '' (F : Set E(G)))).Reachable s v)
            (Classical.propDecidable _) 1 0) (Fintype.card E(G)) p := by
  rw [connProb_def, eventProb_hom_eq_bernsteinForm_of_finset p
    {ω | (G.workingSubgraph ω).Reachable s v}
    (fun F ↦ (G.deleteEdges (Subtype.val '' (F : Set E(G)))).Reachable s v)
    (fun F ↦ by simp only [Set.mem_ofPred_eq, workingSubgraph_decide_notMem_eq_deleteEdges])]

/-- Bernstein reliability representation of homogeneous two-terminal unreliability
`G.disconnProb (fun _ ↦ 1 - p) s v` (summing over failing-edge subsets `F` of size `k`). -/
theorem disconnProb_hom_eq_bernsteinForm (G : Graph α β) [Fintype E(G)] (p : ℝ) (s v : α) :
    G.disconnProb (fun _ ↦ 1 - p) s v =
      bernsteinForm (fun k ↦ ∑ F : Finset E(G) with F.card = k,
          @ite ℝ (¬ (G.deleteEdges (Subtype.val '' (F : Set E(G)))).Reachable s v)
            (Classical.propDecidable _) 1 0) (Fintype.card E(G)) p := by
  rw [disconnProb_eq_eventProb, eventProb_hom_eq_bernsteinForm_of_finset p
    {ω | ¬ (G.workingSubgraph ω).Reachable s v}
    (fun F ↦ ¬ (G.deleteEdges (Subtype.val '' (F : Set E(G)))).Reachable s v)
    (fun F ↦ by simp only [Set.mem_ofPred_eq, workingSubgraph_decide_notMem_eq_deleteEdges])]

/-- Bernstein reliability representation of homogeneous all-terminal reliability. -/
theorem allTerminalRel_hom_eq_bernsteinForm (G : Graph α β) [Fintype E(G)] (p : ℝ) :
    G.allTerminalRel (fun _ ↦ 1 - p) =
      bernsteinForm (fun k ↦ ∑ F : Finset E(G) with F.card = k,
          @ite ℝ ((G.deleteEdges (Subtype.val '' (F : Set E(G)))).Connected)
            (Classical.propDecidable _) 1 0) (Fintype.card E(G)) p := by
  rw [allTerminalRel_def, eventProb_hom_eq_bernsteinForm_of_finset p
    {ω | (G.workingSubgraph ω).Connected}
    (fun F ↦ (G.deleteEdges (Subtype.val '' (F : Set E(G)))).Connected)
    (fun F ↦ by simp only [Set.mem_ofPred_eq, workingSubgraph_decide_notMem_eq_deleteEdges])]

/-- Bernstein reliability representation of homogeneous all-terminal unreliability. -/
theorem allTerminalUnrel_hom_eq_bernsteinForm (G : Graph α β) [Fintype E(G)] (p : ℝ) :
    G.allTerminalUnrel (fun _ ↦ 1 - p) =
      bernsteinForm (fun k ↦ ∑ F : Finset E(G) with F.card = k,
          @ite ℝ (¬ (G.deleteEdges (Subtype.val '' (F : Set E(G)))).Connected)
            (Classical.propDecidable _) 1 0) (Fintype.card E(G)) p := by
  rw [allTerminalUnrel_eq_eventProb, eventProb_hom_eq_bernsteinForm_of_finset p
    {ω | ¬ (G.workingSubgraph ω).Connected}
    (fun F ↦ ¬ (G.deleteEdges (Subtype.val '' (F : Set E(G)))).Connected)
    (fun F ↦ by simp only [Set.mem_ofPred_eq, workingSubgraph_decide_notMem_eq_deleteEdges])]

/-- Bernstein reliability representation of homogeneous total pairwise unreliability. -/
theorem pairwiseUnrel_hom_eq_bernsteinForm (G : Graph α β) [Fintype E(G)] [Fintype V(G)]
    (p : ℝ) :
    G.pairwiseUnrel (fun _ ↦ 1 - p) =
      bernsteinForm (fun k ↦ ∑ F : Finset E(G) with F.card = k, ∑ u : V(G), ∑ v : V(G),
          @ite ℝ (¬ (G.deleteEdges (Subtype.val '' (F : Set E(G)))).Reachable u.1 v.1)
            (Classical.propDecidable _) 1 0) (Fintype.card E(G)) p := by
  rw [pairwiseUnrel_def]
  simp_rw [G.disconnProb_hom_eq_bernsteinForm p, bernsteinForm_sum]
  congr 1; ext k
  trans ∑ u : V(G), ∑ F : Finset E(G) with F.card = k, ∑ v : V(G),
      @ite ℝ (¬ (G.deleteEdges (Subtype.val '' (F : Set E(G)))).Reachable u.1 v.1)
        (Classical.propDecidable _) 1 0
  · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  · exact Finset.sum_comm

end HomBernsteinRepresentations

end BernsteinAndReliabilityPolynomials

/-! ### 4. Concrete Small Non-Vacuity Witnesses -/

section Witnesses

private theorem reachable_banana_workingSubgraph_iff {α β : Type*} {a b : α} (hab : a ≠ b)
    (E : Set β) (ω : E(Graph.banana a b E) → Bool) :
    ((Graph.banana a b E).workingSubgraph ω).Reachable a b ↔
      ∃ e : E(Graph.banana a b E), ω e = true := by
  constructor
  · intro hr; obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp hr
    cases p with
    | nil => exact absurd rfl hab
    | @cons _ y _ e he _ => rw [workingSubgraph_isLink] at he; exact ⟨⟨e, he.2.1⟩, he.2.2⟩
  · rintro ⟨⟨e, he⟩, hω⟩
    have hlink : (Graph.banana a b E).IsLink e a b :=
      (banana_isLink ..).mpr ⟨by simpa [edgeSet_banana] using he, Or.inl ⟨rfl, rfl⟩⟩
    exact IsLink.reachable (hlink.workingSubgraph_isLink_iff.mpr hω)

private theorem allTerminalRel_bool_eq_connProb {β : Type v} {G : Graph Bool β} [Fintype E(G)]
    (hV : V(G) = {false, true}) (q : E(G) → ℝ) :
    G.allTerminalRel q = G.connProb q false true := by
  have heq : {ω : E(G) → Bool | (G.workingSubgraph ω).Connected} =
      {ω : E(G) → Bool | (G.workingSubgraph ω).Reachable false true} := by
    ext ω
    simp only [Set.mem_ofPred_eq, connected_iff_forall_reachable, vertexSet_workingSubgraph, hV,
      mem_insert_iff, mem_singleton_iff]
    refine ⟨fun ⟨_, hall⟩ ↦ hall (Or.inl rfl) (Or.inr rfl), fun hr ↦ ⟨⟨false, Or.inl rfl⟩, ?_⟩⟩
    intro x y hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    exacts [Reachable.refl (by simp [hV]), hr, hr.symm, Reachable.refl (by simp [hV])]
  rw [allTerminalRel_def, heq, ← connProb_def]

private theorem pairwiseUnrel_bool_eq {β : Type v} {G : Graph Bool β}
    [Fintype E(G)] [Fintype V(G)] (hV : V(G) = {false, true}) (q : E(G) → ℝ) :
    G.pairwiseUnrel q = 2 * G.disconnProb q false true := by
  have hsymm : G.disconnProb q true false = G.disconnProb q false true := by
    have heq : {ω : E(G) → Bool | (G.workingSubgraph ω).Reachable true false} =
        {ω : E(G) → Bool | (G.workingSubgraph ω).Reachable false true} := by
      ext ω; exact ⟨Reachable.symm, Reachable.symm⟩
    rw [disconnProb_def, connProb_def, heq, ← connProb_def, ← disconnProb_def]
  have hself : ∀ b : Bool, G.disconnProb q b b = 0 := fun b ↦ by
    have huniv : {ω : E(G) → Bool | (G.workingSubgraph ω).Reachable b b} = Set.univ := by
      ext ω; simp [hV]
    rw [disconnProb_def, connProb_def, huniv, eventProb_univ, sub_self]
  let vf : V(G) := ⟨false, by simp [hV]⟩; let vt : V(G) := ⟨true, by simp [hV]⟩
  have hVuniv : (Finset.univ : Finset V(G)) = {vf, vt} := by
    ext ⟨x, hx⟩; simp only [hV, mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> simp [vf, vt]
  have hne : vf ≠ vt := fun h ↦ Bool.false_ne_true (congrArg Subtype.val h)
  rw [pairwiseUnrel_def, hVuniv, Finset.sum_pair hne, Finset.sum_pair hne, Finset.sum_pair hne]
  simp only [vf, vt, hself, hsymm]; ring

/-- Single-edge witness `K₂` on `Bool` with one edge `() : Unit`: computes connection,
disconnection, all-terminal, and pairwise reliability. -/
theorem exists_singleEdge_reliability_witness :
    ∃ (G : Graph Bool Unit) (_ : Fintype E(G)) (_ : Fintype V(G)),
      V(G).Nontrivial ∧ Fintype.card E(G) = 1 ∧
        ∀ (p : ℝ) (q : E(G) → ℝ) (e₀ : E(G)),
          G.connProb q false true = q e₀ ∧ G.disconnProb q false true = 1 - q e₀ ∧
          G.allTerminalRel q = q e₀ ∧ G.allTerminalUnrel q = 1 - q e₀ ∧
          G.pairwiseUnrel (fun _ ↦ 1 - p) = 2 * p := by
  let G : Graph Bool Unit := Graph.banana false true Set.univ
  have hE : E(G) = Set.univ := edgeSet_banana ..
  have hV : V(G) = {false, true} := vertexSet_banana ..
  let instE : Fintype E(G) := by rw [hE]; infer_instance
  let instV : Fintype V(G) := by rw [hV]; infer_instance
  refine ⟨G, instE, instV,
    ⟨false, by simp [G], true, by simp [G], Bool.false_ne_true⟩, by simp [hE], fun p q e₀ ↦ ?_⟩
  have hconn_all : ∀ q' : E(G) → ℝ, G.connProb q' false true = q' e₀ := fun q' ↦ by
    classical
    rw [connProb_def, eventProb_eq_sum]
    have he₀ : ∀ e : E(G), e = e₀ := fun e ↦ Subtype.ext (Subsingleton.elim e.1 e₀.1)
    let ωT : E(G) → Bool := fun _ ↦ true; let ωF : E(G) → Bool := fun _ ↦ false
    have huniv : (Finset.univ : Finset (E(G) → Bool)) = {ωT, ωF} := by
      ext ω; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      cases h : ω e₀
      · right; ext e; rw [he₀ e, h]
      · left; ext e; rw [he₀ e, h]
    rw [huniv, Finset.sum_pair (fun h ↦ Bool.false_ne_true (congrFun h e₀).symm)]
    have hT : (G.workingSubgraph ωT).Reachable false true :=
      (reachable_banana_workingSubgraph_iff Bool.false_ne_true Set.univ ωT).mpr ⟨e₀, rfl⟩
    have hF : ¬ (G.workingSubgraph ωF).Reachable false true := by
      rw [reachable_banana_workingSubgraph_iff Bool.false_ne_true Set.univ ωF]
      rintro ⟨e, he⟩; exact Bool.false_ne_true he
    have hprodT : (∏ e : E(G), if ωT e then q' e else 1 - q' e) = q' e₀ := by
      rw [Finset.prod_eq_single e₀ (fun e _ hne ↦ absurd (he₀ e) hne)
        (fun hnot ↦ absurd (Finset.mem_univ e₀) hnot)]
      simp [ωT]
    simp only [Set.mem_ofPred_eq, hT, ↓reduceIte, hF, add_zero, hprodT]
  have hconn := hconn_all q
  have hall : G.allTerminalRel q = q e₀ := by rw [allTerminalRel_bool_eq_connProb hV, hconn]
  have hpair : G.pairwiseUnrel (fun _ ↦ 1 - p) = 2 * p := by
    rw [pairwiseUnrel_bool_eq hV, disconnProb_def, hconn_all]; ring
  exact ⟨hconn, by rw [disconnProb_def, hconn], hall, by rw [allTerminalUnrel_def, hall], hpair⟩

/-- Parallel 2-banana witness `B₂` on `Bool` with two edges `false, true : Bool`, together with
crossing Bernstein comparison polynomials witnessing both `bernsteinForm_lt_near_zero` and
`bernsteinForm_lt_near_one`. -/
theorem exists_twoBanana_and_crossing_bernstein_witness :
    ∃ (G : Graph Bool Bool) (_ : Fintype E(G)) (_ : Fintype V(G)),
      V(G).Nontrivial ∧ Fintype.card E(G) = 2 ∧
        (∀ p : ℝ,
          G.allTerminalUnrel (fun _ ↦ 1 - p) = p ^ 2 ∧
          G.pairwiseUnrel (fun _ ↦ 1 - p) = 2 * p ^ 2) ∧
        ∃ (b c : ℕ → ℝ) (p₀ p₁ : ℝ),
          p₀ ∈ Set.Ioc (0 : ℝ) 1 ∧ p₁ ∈ Set.Ico (0 : ℝ) 1 ∧
          (∀ p ∈ Set.Ioc 0 p₀, bernsteinForm b 2 p < bernsteinForm c 2 p) ∧
          (∀ p ∈ Set.Ico p₁ 1, bernsteinForm c 2 p < bernsteinForm b 2 p) := by
  let G : Graph Bool Bool := Graph.banana false true Set.univ
  have hE : E(G) = Set.univ := edgeSet_banana ..
  have hV : V(G) = {false, true} := vertexSet_banana ..
  let instE : Fintype E(G) := by rw [hE]; infer_instance
  let instV : Fintype V(G) := by rw [hV]; infer_instance
  refine ⟨G, instE, instV,
    ⟨false, by simp [G], true, by simp [G], Bool.false_ne_true⟩, by simp [hE], ?_, ?_⟩
  · intro p
    have hdis_ft : G.disconnProb (fun _ ↦ 1 - p) false true = p ^ 2 := by
      classical
      rw [disconnProb_eq_eventProb, eventProb_eq_sum]
      let ef : E(G) := ⟨false, by simp [hE]⟩; let et : E(G) := ⟨true, by simp [hE]⟩
      let ωFF : E(G) → Bool := fun _ ↦ false
      have honly : ∀ ω : E(G) → Bool,
          (¬ (G.workingSubgraph ω).Reachable false true) ↔ ω = ωFF := fun ω ↦ by
        rw [reachable_banana_workingSubgraph_iff Bool.false_ne_true Set.univ ω]; push Not
        exact ⟨fun h ↦ by ext ⟨e, _⟩; exact Bool.eq_false_iff.mpr (h ⟨e, by simp⟩),
          fun h e ↦ by rw [h]; exact Bool.false_ne_true⟩
      rw [Finset.sum_eq_single ωFF]
      · have hmem : ωFF ∈ {ω | ¬ (G.workingSubgraph ω).Reachable false true} := by simp [honly]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem h]
        have hEuniv : (Finset.univ : Finset E(G)) = {ef, et} := by
          ext ⟨x, _⟩; cases x <;> simp [ef, et]
        rw [hEuniv, Finset.prod_pair (fun h ↦ Bool.false_ne_true (congrArg Subtype.val h))]
        simp [ωFF]; ring
      · intro ω _ hne; simp [honly, hne]
      · simp
    refine ⟨?_, by rw [pairwiseUnrel_bool_eq hV, hdis_ft]⟩
    rw [allTerminalUnrel_def, allTerminalRel_bool_eq_connProb hV, ← disconnProb_def, hdis_ft]
  · let b : ℕ → ℝ := fun k ↦ if k = 2 then 1 else 0
    let c : ℕ → ℝ := fun k ↦ if k = 1 then 1 else 0
    obtain ⟨p₀, hp₀, hlt₀⟩ := bernsteinForm_lt_near_zero (b := b) (c := c) (i := 1) (m := 2)
      (by omega) (fun j hj ↦ by interval_cases j; simp [b, c]) (by norm_num [b, c])
    obtain ⟨p₁, hp₁, hlt₁⟩ := bernsteinForm_lt_near_one (b := c) (c := b) (i := 0) (m := 2)
      (by omega) (fun j hj ↦ by omega) (by norm_num [b, c])
    exact ⟨b, c, p₀, p₁, hp₀, hp₁, hlt₀, hlt₁⟩

end Witnesses

end Graph
