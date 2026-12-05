/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Digraph.ChoiceDominance
public import PaperLib.Combinatorics.Network.LayeredFlow
public import Mathlib.Data.Fintype.Fin

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Staged Digraph Flow Decomposition and Nested Assortment Choice Tuples

This module develops two combinatorial results over a finite horizon `Fin M`:

1. **Staged digraphs and path flow decomposition (`Combinatorics.Digraph`)**:
   `stagedDigraph`, `isAcyclic_stagedDigraph`, `stagedPaths`, `pathVertexFlow`, `pathEdgeFlow`,
   and `exists_stagedPaths_decomposition` reducing multi-stage vertex- and edge-flow conservation
   to `Combinatorics.Network.IsLayeredFlow.exists_path_decomposition`.
2. **Nested assortment families and consistent choice tuples (`ProbabilityTheory`)**:
   `IsNestedAssortmentFamily`, `freshAssortmentBlock`, the Markovian step characterization
   `mem_consistentChoiceTuples_iff_of_isNestedAssortmentFamily`, forward avoidance
   `notMem_of_notMem_of_mem_consistentChoiceTuples`, exact product cardinality
   `card_consistentChoiceTuples_of_isNestedAssortmentFamily`, and exponential lower bound
   `two_pow_pred_le_card_consistentChoiceTuples`.
-/

@[expose] public section

open scoped BigOperators

namespace Combinatorics.Digraph

/-! ### 1. Staged Digraphs and Path Marginals -/

section StagedDigraph

variable {α : Type*} {M : ℕ}

/-- The staged digraph on `Fin M × α` with one-step arcs `(m, u) → (m + 1, v)` in `(V, E)`. -/
def stagedDigraph (V : Finset (Fin M × α))
    (E : Finset ((Fin M × α) × (Fin M × α))) : Digraph (Fin M × α) where
  Adj u v := u ∈ V ∧ v ∈ V ∧ (u, v) ∈ E ∧ v.1.val = u.1.val + 1

/-- Definitional unfolding of `Combinatorics.Digraph.stagedDigraph`. -/
theorem stagedDigraph_def (V : Finset (Fin M × α)) (E : Finset ((Fin M × α) × (Fin M × α))) :
    stagedDigraph V E = ⟨fun u v ↦ u ∈ V ∧ v ∈ V ∧ (u, v) ∈ E ∧ v.1.val = u.1.val + 1⟩ := rfl

/-- Adjacency characterization for `Combinatorics.Digraph.stagedDigraph`. -/
@[simp, grind =]
theorem stagedDigraph_adj (V : Finset (Fin M × α)) (E : Finset ((Fin M × α) × (Fin M × α)))
    (u v : Fin M × α) :
    (stagedDigraph V E).Adj u v ↔ u ∈ V ∧ v ∈ V ∧ (u, v) ∈ E ∧ v.1.val = u.1.val + 1 := Iff.rfl

/-- Every staged digraph is acyclic because stage indices strictly increase along arcs. -/
theorem isAcyclic_stagedDigraph (V : Finset (Fin M × α))
    (E : Finset ((Fin M × α) × (Fin M × α))) : (stagedDigraph V E).IsAcyclic := by
  rw [Digraph.isAcyclic_iff]; intro v hv
  have hlt : ∀ {a b : Fin M × α},
      Relation.TransGen (stagedDigraph V E).Adj a b → a.1.val < b.1.val := fun hab ↦ by
    induction hab with
    | single h => rcases h with ⟨_, _, _, h⟩; omega
    | tail _ h ih => rcases h with ⟨_, _, _, h⟩; omega
  exact Nat.lt_irrefl _ (hlt hv)

/-- Full-horizon paths `p : Fin M → α` visiting `V` at every stage and following `E`. -/
noncomputable def stagedPaths [Fintype α] (V : Finset (Fin M × α))
    (E : Finset ((Fin M × α) × (Fin M × α))) : Finset (Fin M → α) :=
  @Finset.filter _ (fun p : Fin M → α ↦ (∀ m : Fin M, (m, p m) ∈ V) ∧
    ∀ (m : Fin M) (hm : m.val + 1 < M),
      ((m, p m), (⟨m.val + 1, hm⟩, p ⟨m.val + 1, hm⟩)) ∈ E) (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `Combinatorics.Digraph.stagedPaths`. -/
theorem stagedPaths_def [Fintype α] (V : Finset (Fin M × α))
    (E : Finset ((Fin M × α) × (Fin M × α))) :
    stagedPaths V E = @Finset.filter _ (fun p : Fin M → α ↦ (∀ m : Fin M, (m, p m) ∈ V) ∧
      ∀ (m : Fin M) (hm : m.val + 1 < M),
        ((m, p m), (⟨m.val + 1, hm⟩, p ⟨m.val + 1, hm⟩)) ∈ E)
      (Classical.decPred _) Finset.univ := rfl

/-- Membership characterization for `Combinatorics.Digraph.stagedPaths`. -/
@[simp, grind =]
theorem mem_stagedPaths [Fintype α] (V : Finset (Fin M × α))
    (E : Finset ((Fin M × α) × (Fin M × α))) (p : Fin M → α) :
    p ∈ stagedPaths V E ↔ (∀ m : Fin M, (m, p m) ∈ V) ∧
      ∀ (m : Fin M) (hm : m.val + 1 < M),
        ((m, p m), (⟨m.val + 1, hm⟩, p ⟨m.val + 1, hm⟩)) ∈ E := by simp [stagedPaths]

end StagedDigraph

section PathFlows

variable {α : Type*} {M : ℕ}

private theorem filter_classical_eq (P : Finset (Fin M → α)) (q : (Fin M → α) → Prop)
    [inst : DecidablePred q] :
    @Finset.filter _ q (Classical.decPred _) P = @Finset.filter _ q inst P := by
  ext p; simp only [Finset.mem_filter]

/-- Total path weight passing through vertex `(m, u)`. -/
noncomputable def pathVertexFlow (P : Finset (Fin M → α)) (w : (Fin M → α) → ℝ)
    (m : Fin M) (u : α) : ℝ :=
  ∑ p ∈ @Finset.filter _ (fun p ↦ p m = u) (Classical.decPred _) P, w p

/-- Definitional unfolding of `Combinatorics.Digraph.pathVertexFlow`. -/
theorem pathVertexFlow_def (P : Finset (Fin M → α)) (w : (Fin M → α) → ℝ) (m : Fin M) (u : α) :
    pathVertexFlow P w m u =
      ∑ p ∈ @Finset.filter _ (fun p ↦ p m = u) (Classical.decPred _) P, w p := rfl

/-- Nonnegativity of vertex flow induced by nonnegative path weights. -/
theorem pathVertexFlow_nonneg (P : Finset (Fin M → α)) {w : (Fin M → α) → ℝ}
    (hw : ∀ p ∈ P, 0 ≤ w p) (m : Fin M) (u : α) : 0 ≤ pathVertexFlow P w m u :=
  Finset.sum_nonneg fun p hp ↦
    hw p ((@Finset.mem_filter _ (fun p ↦ p m = u) (Classical.decPred _) P p).mp hp).1

/-- Summing vertex flows across all states at stage `m` recovers the total path weight. -/
theorem sum_pathVertexFlow [Fintype α] (P : Finset (Fin M → α)) (w : (Fin M → α) → ℝ) (m : Fin M) :
    ∑ u : α, pathVertexFlow P w m u = ∑ p ∈ P, w p := by
  classical
  simp_rw [pathVertexFlow, filter_classical_eq]; exact Finset.sum_fiberwise P (fun p ↦ p m) w

/-- Vertex flow vanishes at `(m, u)` when no path in `P` visits `u` at stage `m`. -/
theorem pathVertexFlow_eq_zero_of_notMem (P : Finset (Fin M → α)) (w : (Fin M → α) → ℝ)
    {m : Fin M} {u : α} (hu : ∀ p ∈ P, p m ≠ u) : pathVertexFlow P w m u = 0 :=
  Finset.sum_eq_zero fun p hp ↦ by
    obtain ⟨hpP, hpm⟩ := (@Finset.mem_filter _ (fun p ↦ p m = u) (Classical.decPred _) P p).mp hp
    exact absurd hpm (hu p hpP)

/-- Total path weight traversing the transition from `(m, u)` to `(m + 1, v)`. -/
noncomputable def pathEdgeFlow (P : Finset (Fin M → α)) (w : (Fin M → α) → ℝ)
    (m : Fin M) (hm : m.val + 1 < M) (u v : α) : ℝ :=
  ∑ p ∈ @Finset.filter _ (fun p ↦ p m = u ∧ p ⟨m.val + 1, hm⟩ = v) (Classical.decPred _) P, w p

/-- Definitional unfolding of `Combinatorics.Digraph.pathEdgeFlow`. -/
theorem pathEdgeFlow_def (P : Finset (Fin M → α)) (w : (Fin M → α) → ℝ)
    (m : Fin M) (hm : m.val + 1 < M) (u v : α) :
    pathEdgeFlow P w m hm u v = ∑ p ∈ @Finset.filter _
      (fun p ↦ p m = u ∧ p ⟨m.val + 1, hm⟩ = v) (Classical.decPred _) P, w p := rfl

/-- Nonnegativity of edge flow induced by nonnegative path weights. -/
theorem pathEdgeFlow_nonneg (P : Finset (Fin M → α)) {w : (Fin M → α) → ℝ}
    (hw : ∀ p ∈ P, 0 ≤ w p) (m : Fin M) (hm : m.val + 1 < M) (u v : α) :
    0 ≤ pathEdgeFlow P w m hm u v :=
  Finset.sum_nonneg fun p hp ↦ hw p ((@Finset.mem_filter _
    (fun p ↦ p m = u ∧ p ⟨m.val + 1, hm⟩ = v) (Classical.decPred _) P p).mp hp).1

/-- Summing outgoing edge flows from `(m, u)` across `v` yields the vertex flow at `(m, u)`. -/
theorem sum_pathEdgeFlow_succ [Fintype α] (P : Finset (Fin M → α)) (w : (Fin M → α) → ℝ)
    (m : Fin M) (hm : m.val + 1 < M) (u : α) :
    ∑ v : α, pathEdgeFlow P w m hm u v = pathVertexFlow P w m u := by
  classical
  simp_rw [pathEdgeFlow, pathVertexFlow, filter_classical_eq]
  rw [← Finset.sum_fiberwise (P.filter fun p ↦ p m = u) (fun p ↦ p ⟨m.val + 1, hm⟩) w]
  refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext p; simp only [Finset.mem_filter]; tauto

/-- Summing incoming edge flows into `(m + 1, v)` across `u` yields `pathVertexFlow` at `m + 1`. -/
theorem sum_pathEdgeFlow_pred [Fintype α] (P : Finset (Fin M → α)) (w : (Fin M → α) → ℝ)
    (m : Fin M) (hm : m.val + 1 < M) (v : α) :
    ∑ u : α, pathEdgeFlow P w m hm u v = pathVertexFlow P w ⟨m.val + 1, hm⟩ v := by
  classical
  simp_rw [pathEdgeFlow, pathVertexFlow, filter_classical_eq]
  rw [← Finset.sum_fiberwise (P.filter fun p ↦ p ⟨m.val + 1, hm⟩ = v) (fun p ↦ p m) w]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext p; simp only [Finset.mem_filter]; tauto

/-- Edge flow vanishes when no path in `P` traverses `(m, u) → (m + 1, v)`. -/
theorem pathEdgeFlow_eq_zero_of_notMem (P : Finset (Fin M → α)) (w : (Fin M → α) → ℝ)
    {m : Fin M} {hm : m.val + 1 < M} {u v : α}
    (huv : ∀ p ∈ P, ¬ (p m = u ∧ p ⟨m.val + 1, hm⟩ = v)) : pathEdgeFlow P w m hm u v = 0 :=
  Finset.sum_eq_zero fun p hp ↦ by
    obtain ⟨hpP, hpuv⟩ := (@Finset.mem_filter _
      (fun p ↦ p m = u ∧ p ⟨m.val + 1, hm⟩ = v) (Classical.decPred _) P p).mp hp
    exact absurd hpuv (huv p hpP)

end PathFlows

/-! ### 2. Staged Flow Decomposition Theorem -/

section Decomposition

private def IsStagedFlow {α : Type*} [Fintype α] {M : ℕ}
    (V : Finset (Fin M × α)) (E : Finset ((Fin M × α) × (Fin M × α)))
    (g : Fin M → α → ℝ) (f : Fin M → α → α → ℝ) : Prop :=
  (∀ e ∈ E, e.1 ∈ V ∧ e.2 ∈ V) ∧ (∀ m u, 0 ≤ g m u) ∧ (∀ m u v, 0 ≤ f m u v) ∧
    (∀ m u, (m, u) ∉ V → g m u = 0) ∧
    (∀ (m : Fin M) (hm : m.val + 1 < M) u v, ((m, u), (⟨m.val + 1, hm⟩, v)) ∉ E → f m u v = 0) ∧
    (∀ (m : Fin M), m.val + 1 < M → ∀ u, ∑ v : α, f m u v = g m u) ∧
    (∀ (m : Fin M), 0 < m.val → ∀ v, ∑ u : α, f ⟨m.val - 1, by omega⟩ u v = g m v)

private theorem exists_stagedPaths_decomposition_one {α : Type*} [Fintype α]
    (V : Finset (Fin 1 × α)) (E : Finset ((Fin 1 × α) × (Fin 1 × α)))
    (g : Fin 1 → α → ℝ) (f : Fin 1 → α → α → ℝ) (hflow : IsStagedFlow V E g f) :
    ∃ π : (Fin 1 → α) → ℝ, (∀ p, 0 ≤ π p) ∧ (∀ p, p ∉ stagedPaths V E → π p = 0) ∧
      (∀ m u, g m u = pathVertexFlow (stagedPaths V E) π m u) ∧
      (∀ (m : Fin 1) (hm : m.val + 1 < 1) u v,
        f m u v = pathEdgeFlow (stagedPaths V E) π m hm u v) := by
  classical
  rcases hflow with ⟨_, hg_nonneg, _, hg_supp, _, _, _⟩
  refine ⟨fun p ↦ if p ∈ stagedPaths V E then g 0 (p 0) else 0, ?_, fun _ hp ↦ by simp [hp], ?_,
    fun _ hm ↦ by omega⟩
  · intro p; dsimp only; split_ifs
    · exact hg_nonneg 0 (p 0)
    · exact le_rfl
  · intro m u; obtain rfl : m = 0 := Subsingleton.elim m 0
    by_cases hu : (0, u) ∈ V
    · let p₀ : Fin 1 → α := fun _ ↦ u
      have hp₀ : p₀ ∈ stagedPaths V E := by
        rw [mem_stagedPaths]; exact ⟨fun i ↦ Subsingleton.elim i 0 ▸ hu, fun _ hi ↦ by omega⟩
      have hfilt : @Finset.filter _ (fun p : Fin 1 → α ↦ p 0 = u)
          (Classical.decPred _) (stagedPaths V E) = {p₀} := by
        ext p; simp only [Finset.mem_filter, Finset.mem_singleton]
        refine ⟨fun h ↦ funext fun i ↦ Subsingleton.elim i 0 ▸ h.2, ?_⟩
        rintro rfl; exact ⟨hp₀, rfl⟩
      rw [pathVertexFlow_def, hfilt, Finset.sum_singleton]; simp [hp₀, p₀]
    · rw [hg_supp 0 u hu, pathVertexFlow_eq_zero_of_notMem]
      intro p hp hpu; rw [mem_stagedPaths] at hp; exact hu (hpu ▸ hp.1 0)

private theorem exists_stagedPaths_decomposition_ge_two {α : Type*} [Fintype α]
    {M : ℕ} (hM : 2 ≤ M)
    (V : Finset (Fin M × α)) (E : Finset ((Fin M × α) × (Fin M × α)))
    (g : Fin M → α → ℝ) (f : Fin M → α → α → ℝ) (hflow : IsStagedFlow V E g f) :
    ∃ π : (Fin M → α) → ℝ, (∀ p, 0 ≤ π p) ∧ (∀ p, p ∉ stagedPaths V E → π p = 0) ∧
      (∀ m u, g m u = pathVertexFlow (stagedPaths V E) π m u) ∧
      (∀ (m : Fin M) (hm : m.val + 1 < M) u v,
        f m u v = pathEdgeFlow (stagedPaths V E) π m hm u v) := by
  classical
  rcases hflow with ⟨hEV, _, hf_nonneg, _, hf_supp, h_out, h_in⟩
  let k := M - 1
  have hk : 0 < k := by omega
  let w : Fin k → α → α → ℝ := fun j u v ↦ f ⟨j.val, by omega⟩ u v
  have hw : Combinatorics.Network.IsLayeredFlow w := by
    refine ⟨fun j u v ↦ hf_nonneg ⟨j.val, by omega⟩ u v, fun j hj v ↦ ?_⟩
    let m₁ : Fin M := ⟨j.val + 1, by omega⟩
    have hprev : (⟨m₁.val - 1, by omega⟩ : Fin M) = ⟨j.val, by omega⟩ := by ext; simp [m₁]
    calc ∑ u : α, w j u v = ∑ u : α, f ⟨m₁.val - 1, by omega⟩ u v := by simp [w, hprev]
      _ = g m₁ v := h_in m₁ (by simp [m₁]) v
      _ = ∑ x : α, f m₁ v x := (h_out m₁ (by simp [m₁]; omega) v).symm
      _ = ∑ x : α, w ⟨j.val + 1, hj⟩ v x := by simp [w, m₁]
  obtain ⟨rcnt, γ, lam, hlam, hγ_pos, hw_eq, _⟩ := hw.exists_path_decomposition hk
  let γ' : Fin rcnt → Fin M → α := fun r m ↦ γ r (m.cast (by omega))
  have hedge : ∀ (r : Fin rcnt) (m : Fin M) (hm : m.val + 1 < M),
      ((m, γ' r m), (⟨m.val + 1, hm⟩, γ' r ⟨m.val + 1, hm⟩)) ∈ E := by
    intro r m hm; by_contra hnot
    have hpos := hγ_pos r ⟨m.val, by omega⟩
    have hzero := hf_supp m hm (γ' r m) (γ' r ⟨m.val + 1, hm⟩) hnot
    have heq : w ⟨m.val, by omega⟩ (γ r (⟨m.val, by omega⟩ : Fin k).castSucc)
        (γ r (⟨m.val, by omega⟩ : Fin k).succ) = f m (γ' r m) (γ' r ⟨m.val + 1, hm⟩) :=
      congrArg₂ (w ⟨m.val, by omega⟩) (congrArg (γ r) (Fin.ext rfl)) (congrArg (γ r) (Fin.ext rfl))
    linarith
  have hγ'_mem : ∀ r : Fin rcnt, γ' r ∈ stagedPaths V E := by
    intro r; rw [mem_stagedPaths]; refine ⟨fun m ↦ ?_, hedge r⟩
    by_cases hm : m.val + 1 < M
    · exact (hEV _ (hedge r m hm)).1
    · let m' : Fin M := ⟨m.val - 1, by omega⟩
      have hsucc : (⟨m'.val + 1, by simp [m']; omega⟩ : Fin M) = m := by ext; simp [m']; omega
      have he := hedge r m' (by simp [m']; omega); rw [hsucc] at he; exact (hEV _ he).2
  let π : (Fin M → α) → ℝ := fun p ↦ ∑ r ∈ Finset.univ.filter fun r ↦ γ' r = p, lam r
  have hedge_eq : ∀ (m : Fin M) (hm : m.val + 1 < M) u v,
      f m u v = pathEdgeFlow (stagedPaths V E) π m hm u v := by
    intro m hm u v; change w ⟨m.val, by omega⟩ u v = _
    rw [hw_eq ⟨m.val, by omega⟩ u v, pathEdgeFlow, filter_classical_eq, Finset.sum_filter]
    have h2 : ∀ p ∈ stagedPaths V E, (if p m = u ∧ p ⟨m.val + 1, hm⟩ = v then π p else 0) =
        ∑ r : Fin rcnt, if (p m = u ∧ p ⟨m.val + 1, hm⟩ = v) ∧ γ' r = p then lam r else 0 :=
      fun p _ ↦ by simp only [π, Finset.sum_filter]; split_ifs with hcond <;> simp [hcond]
    rw [Finset.sum_congr rfl h2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_eq_single (γ' r)]
    · simp only [and_true]
      rw [congrArg (γ r) (Fin.ext rfl : (⟨m.val, by omega⟩ : Fin k).castSucc = m.cast (by omega)),
        congrArg (γ r) (Fin.ext rfl : (⟨m.val, by omega⟩ : Fin k).succ =
          (⟨m.val + 1, hm⟩ : Fin M).cast (by omega))]
      split_ifs <;> rfl
    · intro p _ hp; simp [Ne.symm hp]
    · intro hnot; exact absurd (hγ'_mem r) hnot
  refine ⟨π, fun _ ↦ Finset.sum_nonneg fun r _ ↦ le_of_lt (hlam r), ?_, ?_, hedge_eq⟩
  · intro p hp
    have hempty : (Finset.univ.filter fun r ↦ γ' r = p) = ∅ := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]; rintro rfl; exact hp (hγ'_mem r)
    simp [π, hempty]
  · intro m u; by_cases hm : m.val + 1 < M
    · rw [← h_out m hm u, ← sum_pathEdgeFlow_succ (stagedPaths V E) π m hm u]
      exact Finset.sum_congr rfl fun v _ ↦ hedge_eq m hm u v
    · let m' : Fin M := ⟨m.val - 1, by omega⟩
      have hsucc : (⟨m'.val + 1, by simp [m']; omega⟩ : Fin M) = m := by ext; simp [m']; omega
      rw [← h_in m (by omega) u]; have hpred := sum_pathEdgeFlow_pred (stagedPaths V E) π m'
        (by simp [m']; omega) u; rw [hsucc] at hpred; rw [← hpred]
      exact Finset.sum_congr rfl fun x _ ↦ hedge_eq m' (by simp [m']; omega) x u

/-- **Staged Path Flow Decomposition Theorem**: any nonnegative vertex- and edge-flow pair `(g, f)`
over a finite horizon `M ≥ 1` supported on `(V, E)` and satisfying flow conservation at every
stage decomposes as nonnegative path weights supported on `stagedPaths V E`. -/
theorem exists_stagedPaths_decomposition {α : Type*} [Fintype α] {M : ℕ} [NeZero M]
    (V : Finset (Fin M × α)) (E : Finset ((Fin M × α) × (Fin M × α)))
    (hEV : ∀ e ∈ E, e.1 ∈ V ∧ e.2 ∈ V) (g : Fin M → α → ℝ) (f : Fin M → α → α → ℝ)
    (hg_nonneg : ∀ m u, 0 ≤ g m u) (hf_nonneg : ∀ m u v, 0 ≤ f m u v)
    (hg_supp : ∀ m u, (m, u) ∉ V → g m u = 0)
    (hf_supp : ∀ (m : Fin M) (hm : m.val + 1 < M) u v,
      ((m, u), (⟨m.val + 1, hm⟩, v)) ∉ E → f m u v = 0)
    (h_out : ∀ (m : Fin M), m.val + 1 < M → ∀ u, ∑ v : α, f m u v = g m u)
    (h_in : ∀ (m : Fin M), 0 < m.val → ∀ v, ∑ u : α, f ⟨m.val - 1, by omega⟩ u v = g m v) :
    ∃ π : (Fin M → α) → ℝ, (∀ p, 0 ≤ π p) ∧ (∀ p, p ∉ stagedPaths V E → π p = 0) ∧
      (∀ m u, g m u = pathVertexFlow (stagedPaths V E) π m u) ∧
      (∀ (m : Fin M) (hm : m.val + 1 < M) u v,
        f m u v = pathEdgeFlow (stagedPaths V E) π m hm u v) := by
  have hflow : IsStagedFlow V E g f := ⟨hEV, hg_nonneg, hf_nonneg, hg_supp, hf_supp, h_out, h_in⟩
  have hM0 : M ≠ 0 := NeZero.ne M
  by_cases hM1 : M = 1
  · subst hM1; exact exists_stagedPaths_decomposition_one V E g f hflow
  · exact exists_stagedPaths_decomposition_ge_two (by omega) V E g f hflow

/-- Non-vacuity witness for `exists_stagedPaths_decomposition` on `Fin 2 × Fin 2`. -/
theorem exists_nontrivial_stagedPaths_decomposition :
    ∃ (V : Finset (Fin 2 × Fin 2)) (E : Finset ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)))
      (g : Fin 2 → Fin 2 → ℝ) (f : Fin 2 → Fin 2 → Fin 2 → ℝ),
      (∀ e ∈ E, e.1 ∈ V ∧ e.2 ∈ V) ∧ (∀ m u, 0 ≤ g m u) ∧ (∀ m u v, 0 ≤ f m u v) ∧
      (∀ m u, (m, u) ∉ V → g m u = 0) ∧
      (∀ (m : Fin 2) (hm : m.val + 1 < 2) u v,
        ((m, u), (⟨m.val + 1, hm⟩, v)) ∉ E → f m u v = 0) ∧
      (∀ (m : Fin 2), m.val + 1 < 2 → ∀ u, ∑ v, f m u v = g m u) ∧
      (∀ (m : Fin 2), 0 < m.val → ∀ v, ∑ u, f ⟨m.val - 1, by omega⟩ u v = g m v) ∧
      ∃ π : (Fin 2 → Fin 2) → ℝ, (∀ p, 0 ≤ π p) ∧ (∀ p, p ∉ stagedPaths V E → π p = 0) ∧
        (∀ m u, g m u = pathVertexFlow (stagedPaths V E) π m u) ∧
        0 < ∑ p ∈ stagedPaths V E, π p := by
  let g : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
  let f : Fin 2 → Fin 2 → Fin 2 → ℝ := fun _ u v ↦ if u = v then 1 else 0
  have hflow : IsStagedFlow Finset.univ Finset.univ g f :=
    ⟨fun _ _ ↦ ⟨Finset.mem_univ _, Finset.mem_univ _⟩, fun _ _ ↦ zero_le_one,
     fun _ u v ↦ by dsimp [f]; split_ifs <;> linarith,
     fun _ _ h ↦ False.elim (h (Finset.mem_univ _)),
     fun _ _ _ _ h ↦ False.elim (h (Finset.mem_univ _)),
     fun _ _ u ↦ by fin_cases u <;> simp [f, g], fun _ _ v ↦ by fin_cases v <;> simp [f, g]⟩
  obtain ⟨π, hπ0, hπsupp, hπv, _⟩ := exists_stagedPaths_decomposition Finset.univ Finset.univ
    hflow.1 g f hflow.2.1 hflow.2.2.1 hflow.2.2.2.1 hflow.2.2.2.2.1
    hflow.2.2.2.2.2.1 hflow.2.2.2.2.2.2
  refine ⟨Finset.univ, Finset.univ, g, f, hflow.1, hflow.2.1, hflow.2.2.1, hflow.2.2.2.1,
    hflow.2.2.2.2.1, hflow.2.2.2.2.2.1, hflow.2.2.2.2.2.2, π, hπ0, hπsupp, hπv, ?_⟩
  rw [show ∑ p ∈ stagedPaths Finset.univ Finset.univ, π p = ∑ u : Fin 2, g 0 u by
    rw [← sum_pathVertexFlow _ π 0]; exact Finset.sum_congr rfl fun u _ ↦ (hπv 0 u).symm]; simp [g]

/-- Negative witness: when `E` is empty over a 2-stage horizon, `stagedPaths V E` is empty. -/
theorem exists_not_stagedPaths_empty_edge :
    ∃ (V : Finset (Fin 2 × Fin 2)) (E : Finset ((Fin 2 × Fin 2) × (Fin 2 × Fin 2))),
      V.Nonempty ∧ stagedPaths V E = ∅ := by
  refine ⟨Finset.univ, ∅, Finset.univ_nonempty, ?_⟩
  ext p; simp only [mem_stagedPaths, Finset.notMem_empty, iff_false, not_and, not_forall]
  exact fun _ ↦ ⟨0, by decide, not_false⟩

end Decomposition

end Combinatorics.Digraph

namespace ProbabilityTheory

/-! ### 3. Nested Assortment Families and Consistent Choice Tuples -/

section NestedAssortments

variable {α : Type*} {M : ℕ}

/-- A sequence `past : Fin M → Finset α` is *nested* if `past m₁ ⊂ past m₂` whenever `m₁ < m₂`. -/
def IsNestedAssortmentFamily (past : Fin M → Finset α) : Prop :=
  ∀ ⦃m₁ m₂ : Fin M⦄, m₁ < m₂ → past m₁ ⊂ past m₂

/-- Definitional unfolding of `ProbabilityTheory.IsNestedAssortmentFamily`. -/
theorem isNestedAssortmentFamily_def (past : Fin M → Finset α) :
    IsNestedAssortmentFamily past ↔ ∀ ⦃m₁ m₂ : Fin M⦄, m₁ < m₂ → past m₁ ⊂ past m₂ := Iff.rfl

/-- Characterization of `ProbabilityTheory.IsNestedAssortmentFamily`. -/
@[simp, grind =]
theorem isNestedAssortmentFamily_iff (past : Fin M → Finset α) :
    IsNestedAssortmentFamily past ↔ ∀ ⦃m₁ m₂ : Fin M⦄, m₁ < m₂ → past m₁ ⊂ past m₂ := Iff.rfl

private theorem IsNestedAssortmentFamily.subset_of_le {past : Fin M → Finset α}
    (hnest : IsNestedAssortmentFamily past) {m₁ m₂ : Fin M} (hle : m₁ ≤ m₂) :
    past m₁ ⊆ past m₂ :=
  (eq_or_lt_of_le hle).elim (fun h ↦ h ▸ Finset.Subset.rfl) fun h ↦ (hnest h).subset

section FreshBlocks

variable [DecidableEq α]

/-- The *fresh assortment block* at stage `m`: elements of `past m` absent from `past m'` for
all `m' < m`. -/
def freshAssortmentBlock (past : Fin M → Finset α) (m : Fin M) : Finset α :=
  past m \ (Finset.univ.filter fun m' : Fin M ↦ m' < m).biUnion past

/-- Definitional unfolding of `ProbabilityTheory.freshAssortmentBlock`. -/
theorem freshAssortmentBlock_def (past : Fin M → Finset α) (m : Fin M) :
    freshAssortmentBlock past m =
      past m \ (Finset.univ.filter fun m' : Fin M ↦ m' < m).biUnion past := rfl

/-- Membership characterization for `ProbabilityTheory.freshAssortmentBlock`. -/
@[simp, grind =]
theorem mem_freshAssortmentBlock (past : Fin M → Finset α) (m : Fin M) (x : α) :
    x ∈ freshAssortmentBlock past m ↔ x ∈ past m ∧ ∀ m' : Fin M, m' < m → x ∉ past m' := by
  simp [freshAssortmentBlock]

/-- At stage `0`, the fresh assortment block equals `past 0`. -/
theorem freshAssortmentBlock_zero (past : Fin M → Finset α) (hM : 0 < M) :
    freshAssortmentBlock past ⟨0, hM⟩ = past ⟨0, hM⟩ := by ext x; simp [Fin.lt_def]

/-- In a nested assortment family, the fresh block at stage `m > 0` equals `past m \ past (m - 1)`.
-/
theorem freshAssortmentBlock_eq_sdiff_prev {past : Fin M → Finset α}
    (hnest : IsNestedAssortmentFamily past) (m : Fin M) (hm : 0 < m.val) :
    freshAssortmentBlock past m = past m \ past ⟨m.val - 1, by omega⟩ := by
  ext x; simp only [mem_freshAssortmentBlock, Finset.mem_sdiff]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2 ⟨m.val - 1, by omega⟩ (Nat.sub_lt hm zero_lt_one)⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, fun m' hm' hmem ↦ h2 (hnest.subset_of_le ?_ hmem)⟩⟩
  change m'.val ≤ m.val - 1; have : m'.val < m.val := hm'; omega

/-- Distinct stages have disjoint fresh assortment blocks. -/
theorem freshAssortmentBlock_disjoint (past : Fin M → Finset α) {m₁ m₂ : Fin M} (hne : m₁ ≠ m₂) :
    Disjoint (freshAssortmentBlock past m₁) (freshAssortmentBlock past m₂) := by
  rw [Finset.disjoint_left]; intro x hx₁ hx₂; rw [mem_freshAssortmentBlock] at hx₁ hx₂
  exact (lt_or_gt_of_ne hne).elim (fun h ↦ hx₂.2 m₁ h hx₁.1) (fun h ↦ hx₁.2 m₂ h hx₂.1)

/-- Each fresh assortment block is a subset of the corresponding assortment `past m`. -/
theorem freshAssortmentBlock_subset (past : Fin M → Finset α) (m : Fin M) :
    freshAssortmentBlock past m ⊆ past m := Finset.sdiff_subset

end FreshBlocks

private theorem step_eq_or_notMem_of_le [DecidableEq α] {past : Fin M → Finset α}
    {sel : Fin M → α}
    (hstep : ∀ (m : Fin M) (hm : m.val + 1 < M),
      sel ⟨m.val + 1, hm⟩ ∈ insert (sel m) (freshAssortmentBlock past ⟨m.val + 1, hm⟩))
    {m₁ m₂ : Fin M} (hle : m₁ ≤ m₂) : sel m₂ = sel m₁ ∨ sel m₂ ∉ past m₁ := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show m₁.val ≤ m₂.val from hle)
  induction d generalizing m₂ with
  | zero => exact Or.inl (congrArg sel (Fin.ext (by omega)))
  | succ d ih =>
    let m_prev : Fin M := ⟨m₂.val - 1, by omega⟩
    have hsucc : (⟨m_prev.val + 1, by simp [m_prev]; omega⟩ : Fin M) = m₂ := by
      ext; simp [m_prev]; omega
    have hs := hstep m_prev (by simp [m_prev]; omega)
    rw [hsucc, Finset.mem_insert, mem_freshAssortmentBlock] at hs
    rcases hs with hsame | ⟨_, hfresh⟩
    · exact (ih (show m₁.val ≤ m_prev.val by dsimp [m_prev]; omega)
        (by simp [m_prev]; omega)).elim
        (fun h ↦ Or.inl (hsame.trans h)) (fun h ↦ Or.inr (hsame ▸ h))
    · exact Or.inr (hfresh m₁ (show m₁.val < m₂.val by omega))

private noncomputable def firstSelIdx (sel : Fin M → α) (x : α) : ℕ := by
  classical
  exact if h : ∃ m : Fin M, sel m = x then
    ((Finset.univ.filter fun m : Fin M ↦ sel m = x).min'
      (let ⟨m, hm⟩ := h; ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm⟩⟩)).val + 1 else 0

private theorem firstSelIdx_pos_of_eq (sel : Fin M → α) {m : Fin M} {x : α} (hm : sel m = x) :
    ∃ mx : Fin M, sel mx = x ∧ firstSelIdx sel x = mx.val + 1 := by
  classical
  let S := Finset.univ.filter fun i : Fin M ↦ sel i = x
  have hS : S.Nonempty := ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm⟩⟩
  exact ⟨S.min' hS, (Finset.mem_filter.mp (Finset.min'_mem S hS)).2, by
    simp [firstSelIdx, show ∃ i : Fin M, sel i = x from ⟨m, hm⟩, S]⟩

private def nestedPrefixTuples [DecidableEq α] (past : Fin M → Finset α)
    (n : ℕ) (hn : n < M) : Finset (Fin (n + 1) → α) :=
  (Fintype.piFinset fun i : Fin (n + 1) ↦ past ⟨i.val, by omega⟩).filter fun s ↦
    ∀ (j : Fin n), s ⟨j.val + 1, by omega⟩ ∈
      insert (s ⟨j.val, by omega⟩) (freshAssortmentBlock past ⟨j.val + 1, by omega⟩)

private theorem card_nestedPrefixTuples [DecidableEq α] {past : Fin M → Finset α}
    (hnest : IsNestedAssortmentFamily past) (hM : 0 < M) (n : ℕ) (hn : n < M) :
    (nestedPrefixTuples past n hn).card =
      (freshAssortmentBlock past ⟨0, hM⟩).card *
        ∏ j : Fin n, (1 + (freshAssortmentBlock past ⟨j.val + 1, by omega⟩).card) := by
  induction n with
  | zero =>
    rw [Finset.univ_eq_empty, Finset.prod_empty, mul_one, freshAssortmentBlock_zero past hM]
    refine Finset.card_bij (fun s _ ↦ s 0)
      (fun s hs ↦ (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hs).1) 0)
      (fun _ _ _ _ h ↦ funext fun i ↦ Fin.eq_zero i ▸ h)
      (fun x hx ↦ ⟨fun _ ↦ x, by simp [nestedPrefixTuples, hx], rfl⟩)
  | succ n ih =>
    let F : (Fin (n + 1) → α) → Finset α := fun s ↦
      insert (s (Fin.last n)) (freshAssortmentBlock past ⟨n + 1, hn⟩)
    have hcard_sigma : (nestedPrefixTuples past (n + 1) hn).card =
        ((nestedPrefixTuples past n (by omega)).sigma F).card := by
      refine Finset.card_bij
        (fun s _ ↦ ⟨fun i : Fin (n + 1) ↦ s i.castSucc, s (Fin.last (n + 1))⟩)
        (fun s hs ↦ by
          simp only [nestedPrefixTuples, Finset.mem_filter, Fintype.mem_piFinset] at hs
          rw [Finset.mem_sigma]
          exact ⟨Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ hs.1 i.castSucc,
            fun j ↦ hs.2 j.castSucc⟩, by simpa [F, Fin.last] using hs.2 (Fin.last n)⟩)
        (fun s₁ _ s₂ _ h ↦ funext fun i ↦ Fin.lastCases (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
          (fun j ↦ congrFun (congrArg Sigma.fst h) j) i) ?_
      intro ⟨s₀, x⟩ hmem; rw [Finset.mem_sigma] at hmem; rcases hmem with ⟨hs₀, hx⟩
      simp only [nestedPrefixTuples, Finset.mem_filter, Fintype.mem_piFinset] at hs₀
      refine ⟨Fin.snoc s₀ x, ?_, by ext i <;> simp⟩
      simp only [nestedPrefixTuples, Finset.mem_filter, Fintype.mem_piFinset]
      refine ⟨fun i ↦ Fin.lastCases ?_ (fun j ↦ by simpa using hs₀.1 j) i, ?_⟩
      · intro j; by_cases hjn : j.val = n
        · rw [show (⟨j.val + 1, by omega⟩ : Fin (n + 2)) =
          Fin.last (n + 1) from Fin.ext (by simp [hjn]),
              show (⟨j.val, by omega⟩ : Fin (n + 2)) =
                (Fin.last n).castSucc from Fin.ext (by simp [hjn]),
              show (⟨j.val + 1, by omega⟩ : Fin M) = ⟨n + 1, hn⟩ from Fin.ext (by simp [hjn]),
              Fin.snoc_last, Fin.snoc_castSucc]; exact hx
        · have hjlt : j.val < n := by omega
          rw [show (⟨j.val + 1, by omega⟩ : Fin (n + 2)) =
                (⟨j.val + 1, by omega⟩ : Fin (n + 1)).castSucc from Fin.ext rfl,
              show (⟨j.val, by omega⟩ : Fin (n + 2)) =
                (⟨j.val, by omega⟩ : Fin (n + 1)).castSucc from Fin.ext rfl,
              Fin.snoc_castSucc, Fin.snoc_castSucc]; exact hs₀.2 ⟨j.val, hjlt⟩
      · rw [Fin.snoc_last]; rcases Finset.mem_insert.mp hx with hxeq | hxB
        · dsimp only at hxeq; rw [hxeq]
          exact (hnest (Nat.lt_succ_self n)).subset (hs₀.1 (Fin.last n))
        · exact freshAssortmentBlock_subset past ⟨n + 1, hn⟩ hxB
    have hconst : ∀ s ∈ nestedPrefixTuples past n (by omega),
        (F s).card = 1 + (freshAssortmentBlock past ⟨n + 1, hn⟩).card := by
      intro s hs; simp only [nestedPrefixTuples, Finset.mem_filter, Fintype.mem_piFinset] at hs
      have hnot : s (Fin.last n) ∉ freshAssortmentBlock past ⟨n + 1, hn⟩ := by
        rw [mem_freshAssortmentBlock]; intro ⟨_, hprev⟩
        exact hprev ⟨n, by omega⟩ (Nat.lt_succ_self n) (hs.1 (Fin.last n))
      rw [Finset.card_insert_of_notMem hnot, add_comm]
    rw [hcard_sigma, Finset.card_sigma, Finset.sum_congr rfl hconst, Finset.sum_const,
      smul_eq_mul, ih, Fin.prod_univ_castSucc, ← mul_assoc]; rfl

section ChoiceTuples

variable [Fintype α] [LinearOrder α]

/-- **Markovian Characterization of Consistent Choice Tuples under Nested Assortments**:
when `past` is nested, `sel` is ranking-consistent if and only if each `sel m ∈ past m` and each
consecutive selection `sel (m + 1)` either equals `sel m` or lies in
`freshAssortmentBlock past (m + 1)`. -/
theorem mem_consistentChoiceTuples_iff_of_isNestedAssortmentFamily {past : Fin M → Finset α}
    (hnest : IsNestedAssortmentFamily past) {sel : Fin M → α} :
    sel ∈ consistentChoiceTuples past ↔
      (∀ m : Fin M, sel m ∈ past m) ∧
        ∀ (m : Fin M) (hm : m.val + 1 < M),
          sel ⟨m.val + 1, hm⟩ ∈ insert (sel m) (freshAssortmentBlock past ⟨m.val + 1, hm⟩) := by
  rw [mem_consistentChoiceTuples_iff_isAcyclic]
  refine ⟨fun ⟨hmem, hacyc⟩ ↦ ⟨hmem, fun m hm ↦ ?_⟩, fun ⟨hmem, hstep⟩ ↦ ⟨hmem, ?_⟩⟩
  · let m' : Fin M := ⟨m.val + 1, hm⟩
    rw [Finset.mem_insert, mem_freshAssortmentBlock]
    by_cases heq : sel m' = sel m
    · exact Or.inl heq
    · refine Or.inr ⟨hmem m', fun j hj hxj ↦ ?_⟩
      have hle : j ≤ m := by
        change j.val ≤ m.val; have : j.val < m'.val := hj; simp [m'] at this; omega
      have hadj1 : (choiceDominanceDigraph past sel).Adj (sel m') (sel m) :=
        ⟨m, hnest.subset_of_le hle hxj, heq, rfl⟩
      have hadj2 : (choiceDominanceDigraph past sel).Adj (sel m) (sel m') :=
        ⟨m', (hnest (Nat.lt_succ_self m.val)).subset (hmem m), Ne.symm heq, rfl⟩
      rw [Digraph.isAcyclic_iff] at hacyc
      exact hacyc (sel m) (Relation.TransGen.tail (Relation.TransGen.single hadj2) hadj1)
  · rw [Digraph.isAcyclic_iff]
    have hrank : ∀ {x y : α}, (choiceDominanceDigraph past sel).Adj x y →
        firstSelIdx sel x < firstSelIdx sel y := by
      intro x y ⟨m, hxm, hxne, hy⟩
      obtain ⟨my, hmy_sel, hminY⟩ := firstSelIdx_pos_of_eq sel hy.symm; rw [hminY]
      by_cases hx_ex : ∃ i : Fin M, sel i = x
      · obtain ⟨i, hi⟩ := hx_ex; obtain ⟨mx, hmx_sel, hminX⟩ := firstSelIdx_pos_of_eq sel hi
        rw [hminX]; have hxy_ne : x ≠ y := hy ▸ hxne
        have hmx_lt_m : mx < m := not_le.mp fun hm_le ↦ (step_eq_or_notMem_of_le hstep hm_le).elim
          (fun h ↦ hxy_ne (by rw [← hmx_sel, h, hy])) (fun h ↦ h (hmx_sel ▸ hxm))
        have hmx_lt_my : mx < my := not_le.mp fun hmy_le ↦ by
          have hmy_lt_mx : my < mx := lt_of_le_of_ne hmy_le fun heq ↦
            hxy_ne (by rw [← hmx_sel, ← heq, hmy_sel])
          have hy_in_mx : y ∈ past mx := hmy_sel ▸ (hnest hmy_lt_mx).subset (hmem my)
          exact (step_eq_or_notMem_of_le hstep (le_of_lt hmx_lt_m)).elim
            (fun h ↦ hxy_ne (by rw [← hmx_sel, ← h, ← hy])) (fun h ↦ h (hy ▸ hy_in_mx))
        exact Nat.add_lt_add_right hmx_lt_my 1
      · have hminX : firstSelIdx sel x = 0 := by classical simp [firstSelIdx, hx_ex]
        rw [hminX]; exact Nat.succ_pos _
    intro v hv
    have hlt : ∀ {a b : α}, Relation.TransGen (choiceDominanceDigraph past sel).Adj a b →
        firstSelIdx sel a < firstSelIdx sel b := fun hab ↦ by
      induction hab with | single h => exact hrank h | tail _ h ih => exact lt_trans ih (hrank h)
    exact Nat.lt_irrefl _ (hlt hv)

/-- Under a nested assortment family, if a consistent choice tuple avoids `S` at stage `m`
(`sel m ∉ S`), then at every later stage `m' ≥ m` it avoids `S ∩ past m`. -/
theorem notMem_of_notMem_of_mem_consistentChoiceTuples {past : Fin M → Finset α}
    (hnest : IsNestedAssortmentFamily past) {sel : Fin M → α}
    (hsel : sel ∈ consistentChoiceTuples past) {S : Finset α} {m m' : Fin M}
    (hnot : sel m ∉ S) (hle : m ≤ m') : sel m' ∉ S ∩ past m := by
  have hstep := (mem_consistentChoiceTuples_iff_of_isNestedAssortmentFamily hnest).mp hsel |>.2
  intro hmem; rw [Finset.mem_inter] at hmem
  exact (step_eq_or_notMem_of_le hstep hle).elim (fun h ↦ hnot (h ▸ hmem.1)) (fun h ↦ h hmem.2)

/-- **Exact Product Cardinality Formula for Nested Assortments**: for any nested assortment family
over a positive horizon `M > 0`, the number of consistent choice tuples factors as the product
of `|freshAssortmentBlock past 0|` and `∏_{m=1}^{M-1} (1 + |freshAssortmentBlock past m|)`. -/
theorem card_consistentChoiceTuples_of_isNestedAssortmentFamily {past : Fin M → Finset α}
    (hnest : IsNestedAssortmentFamily past) (hM : 0 < M) :
    (consistentChoiceTuples past).card =
      (freshAssortmentBlock past ⟨0, hM⟩).card *
        ∏ m : Fin (M - 1), (1 + (freshAssortmentBlock past ⟨m.val + 1, by omega⟩).card) := by
  have hbij : (consistentChoiceTuples past).card =
      (nestedPrefixTuples past (M - 1) (by omega)).card := by
    refine Finset.card_bij (fun sel _ i ↦ sel ⟨i.val, by omega⟩)
      (fun sel hsel ↦ by
        rw [mem_consistentChoiceTuples_iff_of_isNestedAssortmentFamily hnest] at hsel
        simp only [nestedPrefixTuples, Finset.mem_filter, Fintype.mem_piFinset]
        exact ⟨fun i ↦ hsel.1 _, fun j ↦
          have hj : j.val < M - 1 := j.isLt; hsel.2 ⟨j.val, by omega⟩ (by dsimp only; omega)⟩)
      (fun _ _ _ _ h ↦ funext fun m ↦ congrFun h ⟨m.val, by omega⟩)
      (fun s hs ↦ by
        simp only [nestedPrefixTuples, Finset.mem_filter, Fintype.mem_piFinset] at hs
        refine ⟨fun m ↦ s ⟨m.val, by omega⟩, ?_, by funext i; rfl⟩
        rw [mem_consistentChoiceTuples_iff_of_isNestedAssortmentFamily hnest]
        exact ⟨fun m ↦ hs.1 _, fun m hm ↦ hs.2 ⟨m.val, by omega⟩⟩)
  rw [hbij, card_nestedPrefixTuples hnest hM (M - 1) (by omega)]

/-- **Exponential Lower Bound on Consistent Choice Tuples**: for any nested assortment family
whose initial assortment `past 0` is nonempty, there are at least `2 ^ (M - 1)` consistent
choice tuples. -/
theorem two_pow_pred_le_card_consistentChoiceTuples {past : Fin M → Finset α}
    (hnest : IsNestedAssortmentFamily past) (h0 : ∀ hM : 0 < M, (past ⟨0, hM⟩).Nonempty) :
    2 ^ (M - 1) ≤ (consistentChoiceTuples past).card := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · have huniv : consistentChoiceTuples past = Finset.univ := by
      ext sel; simp only [mem_consistentChoiceTuples_iff_of_isNestedAssortmentFamily hnest,
        Finset.mem_univ, iff_true]; exact ⟨fun m ↦ Fin.elim0 m, fun m ↦ Fin.elim0 m⟩
    rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.zero_sub, pow_zero]; simp
  · rw [card_consistentChoiceTuples_of_isNestedAssortmentFamily hnest hM,
      freshAssortmentBlock_zero past hM]
    have hprod : 2 ^ (M - 1) ≤
        ∏ m : Fin (M - 1), (1 + (freshAssortmentBlock past ⟨m.val + 1, by omega⟩).card) := by
      calc 2 ^ (M - 1) = ∏ _ : Fin (M - 1), 2 := by simp
        _ ≤ ∏ m : Fin (M - 1), (1 + (freshAssortmentBlock past ⟨m.val + 1, by omega⟩).card) :=
            Finset.prod_le_prod fun m _ ↦ by
              have hss := hnest (show (⟨m.val, by omega⟩ : Fin M) < ⟨m.val + 1, by omega⟩ from
                Nat.lt_succ_self m.val)
              have hne : (freshAssortmentBlock past ⟨m.val + 1, by omega⟩).Nonempty := by
                rw [freshAssortmentBlock_eq_sdiff_prev hnest ⟨m.val + 1, by omega⟩ (by simp)]
                exact Finset.sdiff_nonempty.mpr hss.not_subset
              have := hne.card_pos; omega
    exact (one_mul _).symm.trans_le (Nat.mul_le_mul (h0 hM).card_pos hprod)

end ChoiceTuples

/-- Non-vacuity witness: a strictly nested family of `3` assortments on `Fin 3` admits
`4 = 2 ^ 2` consistent choice tuples. -/
theorem exists_nontrivial_isNestedAssortmentFamily_fin3 :
    ∃ past : Fin 3 → Finset (Fin 3),
      IsNestedAssortmentFamily past ∧ (∀ hM : 0 < 3, (past ⟨0, hM⟩).Nonempty) ∧
        (consistentChoiceTuples past).card = 4 := by
  let past : Fin 3 → Finset (Fin 3) := fun m ↦ Finset.univ.filter fun x : Fin 3 ↦ x ≤ m
  have hnest : IsNestedAssortmentFamily past := by rw [isNestedAssortmentFamily_iff]; decide
  refine ⟨past, hnest, fun _ ↦ ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.zero_le _⟩⟩, ?_⟩
  rw [card_consistentChoiceTuples_of_isNestedAssortmentFamily hnest (by decide)]; decide

/-- Negative witness: a constant assortment family on `Fin 2` fails `IsNestedAssortmentFamily`. -/
theorem exists_not_isNestedAssortmentFamily_fin2 :
    ∃ past : Fin 2 → Finset (Fin 2), ¬ IsNestedAssortmentFamily past :=
  ⟨fun _ ↦ Finset.univ, fun hnest ↦ lt_irrefl _ (hnest (show (0 : Fin 2) < 1 by decide))⟩

end NestedAssortments

end ProbabilityTheory
