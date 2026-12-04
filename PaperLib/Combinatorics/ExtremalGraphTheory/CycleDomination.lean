module

public import PaperLib.Combinatorics.ExtremalGraphTheory.ExtendedCycle
public import PaperLib.Meta.Megatheorem
public import Mathlib.Basic.Real.Basic
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import PaperLib.Combinatorics.SimpleGraph.Hamiltonian
import PaperLib.Combinatorics.ExtremalGraphTheory.ComponentCycleGap
import Mathlib.Tactic.Linarith

/-!
# Generalized Cycle Domination and Nikoghosyan's Theorems

This module develops the relationship between vertex connectivity, minimum degree, and generalized
$\mathrm{CD}_\lambda$-cycle domination for finite simple graphs:

1. **Connectivity, minimum degree, and degree-bound duality**: `IsVertexConnected.le_minDegree`
   (Whitney's inequality combined with `IsEdgeConnected.le_degree`), `minDegree_add_two_div_le_iff`,
   and the exact duality equivalence `minDegree_duality_iff` under $\mu = \delta - \lambda + 1$.
2. **Unconditional $\lambda = 1$ base cases and sharpness witnesses (under standard Lean axioms)**:
   Dirac's theorem establishes the $\lambda = 1$ cases of both Nikoghosyan theorems; explicit small
   witnesses (`Fin 7` two $K_4$'s sharing a cut-vertex, `Fin 8` universal $K_2$ joined to three
   disjoint $K_2$'s, and $K_4$ on `Fin 4`) prove necessity of $\kappa \ge 2$, the $\delta$ lower
   bound, and the $\overline{c} \ge \lambda - 1$ hypothesis.
3. **Nikoghosyan's 2009 theorems (`megatheorem` Theorem 2 and derived Theorem 1)**:
   formalizes Theorem 2 of Nikoghosyan (*Discrete Mathematics* 309, 2009, 1925–1930) as a
   `megatheorem` on canonical `SimpleGraph.ExtCycle` and `SimpleGraph.IsVertexConnected` carriers,
   and derives Theorem 1 (`ExtCycle.IsLongest.extCircumference_delete_le_of_isVertexConnected`) as
   a `@[megatheorem_corollary]` theorem by combining Theorem 2 with the unconditional Claim (II)
   component-circumference bound (`ExtCycle.IsLongest.component_circumference_bound`), together
   with `SimpleGraph.ExtCycle.IsCDCycle` and `SimpleGraph.vertexConnectivity` corollaries.

## Main declarations

* `PaperLib.SimpleGraph.IsVertexConnected.le_minDegree`: `λ`-vertex-connectivity (`1 ≤ λ`) forces
  `λ ≤ G.minDegree`.
* `PaperLib.SimpleGraph.minDegree_add_two_div_le_iff`, `PaperLib.SimpleGraph.minDegree_duality_iff`:
  integer/real characterization and duality symmetry of `(n + 2) / (λ + 1) + λ - 2 ≤ δ`.
* `PaperLib.SimpleGraph.ExtCycle.IsLongest.extCircumference_delete_eq_zero_of_isVertexConnected_one`
  and `PaperLib.SimpleGraph.ExtCycle.IsLongest.minDegree_add_one_le_order_of_one`: $\lambda = 1$
  base cases under standard Lean axioms.
* `PaperLib.SimpleGraph.not_forall_extCircumference_delete_le_without_two_connected`,
  `PaperLib.SimpleGraph.not_forall_reverse_bound_without_two_connected`,
  `PaperLib.SimpleGraph.not_forall_extCircumference_delete_le_without_minDegree_bound`,
  `PaperLib.SimpleGraph.not_forall_reverse_bound_without_cbar_bound`: hypothesis-sharpness
  counterexamples under standard Lean axioms.
* `PaperLib.SimpleGraph.ExtCycle.IsLongest.mul_le_order_of_isVertexConnected`: Nikoghosyan (2009)
  Theorem 2 (`megatheorem` declaration).
* `PaperLib.SimpleGraph.ExtCycle.IsLongest.extCircumference_delete_le_of_isVertexConnected`,
  `PaperLib.SimpleGraph.ExtCycle.IsLongest.isCDCycle_of_isVertexConnected`,
  `PaperLib.SimpleGraph.ExtCycle.IsLongest.extCircumference_delete_le_of_le_vertexConnectivity`,
  `PaperLib.SimpleGraph.ExtCycle.IsLongest.mul_le_order_of_le_vertexConnectivity`,
  `PaperLib.SimpleGraph.mul_minDegree_sub_add_two_le_extCircumference_of_isVertexConnected`:
  Nikoghosyan (2009) Theorem 1 and `@[megatheorem_corollary]` formulations.
-/

public section

open Finset SimpleGraph

namespace PaperLib.SimpleGraph

/-! ### 1. Minimum degree, connectivity, and degree-bound duality -/

section ConnectivityAndDuality

universe u

/-- On a finite simple graph, `lam`-vertex-connectivity with `1 ≤ lam` implies `lam ≤ G.minDegree`
via Whitney's inequality and `IsEdgeConnected.le_degree`. -/
theorem IsVertexConnected.le_minDegree {V : Type u} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {lam : ℕ} (hlam : 1 ≤ lam) (hconn : G.IsVertexConnected lam) :
    lam ≤ G.minDegree := by
  have hcard : lam + 1 ≤ Nat.card V := hconn.add_one_le_natCard
  rw [Nat.card_eq_fintype_card] at hcard
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have : Nonempty V := inferInstance
  have hedge := hconn.isEdgeConnected
  obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
  rw [hv]
  exact_mod_cast hedge.le_degree (u := v)

/-- For `lam ≤ δ`, the real inequality `(n + 2) / (lam + 1) + lam - 2 ≤ δ` is equivalent to the
integer product bound `n + 2 ≤ (δ - lam + 2) * (lam + 1)`. -/
theorem minDegree_add_two_div_le_iff {n δ lam : ℕ} (hlam : lam ≤ δ) :
    ((n : ℝ) + 2) / ((lam : ℝ) + 1) + (lam : ℝ) - 2 ≤ (δ : ℝ) ↔
      n + 2 ≤ (δ - lam + 2) * (lam + 1) := by
  have hden : (0 : ℝ) < (lam : ℝ) + 1 := by positivity
  have hsub : ((δ - lam + 2 : ℕ) : ℝ) = (δ : ℝ) - (lam : ℝ) + 2 := by
    rw [Nat.cast_add, Nat.cast_sub hlam]
    norm_num
  constructor <;> intro h
  · have h1 : ((n : ℝ) + 2) / ((lam : ℝ) + 1) ≤ (δ : ℝ) - (lam : ℝ) + 2 := by linarith
    have h2 : (n : ℝ) + 2 ≤ ((δ : ℝ) - (lam : ℝ) + 2) * ((lam : ℝ) + 1) :=
      (div_le_iff₀ hden).mp h1
    rw [← hsub] at h2
    exact_mod_cast h2
  · have h1 : (n : ℝ) + 2 ≤ ((δ - lam + 2 : ℕ) : ℝ) * ((lam : ℝ) + 1) := by exact_mod_cast h
    rw [hsub] at h1
    have h2 : ((n : ℝ) + 2) / ((lam : ℝ) + 1) ≤ (δ : ℝ) - (lam : ℝ) + 2 :=
      (div_le_iff₀ hden).mpr h1
    linarith

/-- Duality symmetry of the degree-bound hypothesis: for `1 ≤ lam ≤ δ` and `mu = δ - lam + 1`,
`(n + 2) / (lam + 1) + lam - 2 ≤ δ` holds if and only if `(n + 2) / (mu + 1) + mu - 2 ≤ δ`. -/
theorem minDegree_duality_iff {n δ lam : ℕ} (hlam1 : 1 ≤ lam) (hlamδ : lam ≤ δ) :
    ((n : ℝ) + 2) / ((lam : ℝ) + 1) + (lam : ℝ) - 2 ≤ (δ : ℝ) ↔
      ((n : ℝ) + 2) / (((δ - lam + 1 : ℕ) : ℝ) + 1) +
        ((δ - lam + 1 : ℕ) : ℝ) - 2 ≤ (δ : ℝ) := by
  have hmu : δ - lam + 1 ≤ δ := by omega
  rw [minDegree_add_two_div_le_iff hlamδ, minDegree_add_two_div_le_iff hmu]
  have heq1 : δ - (δ - lam + 1) + 2 = lam + 1 := by omega
  have heq2 : δ - lam + 1 + 1 = δ - lam + 2 := by omega
  rw [heq1, heq2, mul_comm]

end ConnectivityAndDuality

/-! ### 2. Unconditional `λ = 1` base cases (under standard Lean axioms) -/

section BaseCases

universe u

/-- **Unconditional `λ = 1` base case of Nikoghosyan Theorem 1 (under standard Lean axioms)**:
if `G` is `1`-vertex-connected with `1 ≤ G.minDegree` and `(n + 2) / 2 + 1 - 2 ≤ δ`, then every
longest extended cycle `C` is Hamiltonian and `G - C` has extended circumference `0`. -/
theorem ExtCycle.IsLongest.extCircumference_delete_eq_zero_of_isVertexConnected_one
    {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hδ1 : 1 ≤ G.minDegree) (hconn : G.IsVertexConnected 1)
    (hδ : ((Fintype.card V : ℝ) + 2) / ((1 : ℝ) + 1) + (1 : ℝ) - 2 ≤ (G.minDegree : ℝ))
    {C : G.ExtCycle} (hC : C.IsLongest) :
    (G.induce C.vertsᶜ).extCircumference = 0 := by
  classical
  have hcard_le : Fintype.card V ≤ 2 * G.minDegree := by
    have hδ' : ((Fintype.card V : ℝ) + 2) / (((1 : ℕ) : ℝ) + 1) + ((1 : ℕ) : ℝ) - 2 ≤
        (G.minDegree : ℝ) := by simpa using hδ
    have hmul := (minDegree_add_two_div_le_iff hδ1).mp hδ'
    omega
  have hcard2 : 2 ≤ Fintype.card V := by
    have h := hconn.add_one_le_natCard
    rw [Nat.card_eq_fintype_card] at h
    exact h
  have hC_ord : C.order = Fintype.card V := by
    rw [C.isLongest_iff.mp hC]
    refine le_antisymm ?_ ?_
    · simpa [Nat.card_eq_fintype_card] using G.extCircumference_le_natCard
    · rcases eq_or_lt_of_le hcard2 with h2 | h3
      · rw [← h2]
        exact h2 ▸ (by omega : 2 ≤ G.minDegree + 1).trans
          (G.minDegree_add_one_le_extCircumference_of_one_le hδ1)
      · have hdirac : ∀ v : V, Fintype.card V ≤ 2 * G.degree v := fun v ↦
          hcard_le.trans (Nat.mul_le_mul_left 2 (G.minDegree_le_degree v))
        have hHam : G.IsHamiltonian := isHamiltonian_of_dirac h3 hdirac
        have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
        obtain ⟨v₀⟩ := hnt.to_nonempty
        obtain ⟨p, hp⟩ := hHam.exists_isHamiltonianCycle v₀
        have hcyc : G.HasExtCycleOfLength (Fintype.card V) :=
          (G.hasExtCycleOfLength_iff _).mpr ⟨.cycle p hp.isCycle,
            by rw [ExtCycle.order_cycle, hp.length_eq]⟩
        exact hcyc.le_extCircumference
  have hHamC : C.IsHamiltonian := by
    rw [ExtCycle.isHamiltonian_iff]
    have hsub : C.verts ⊆ Set.univ := Set.subset_univ _
    have hncard : (Set.univ : Set V).ncard ≤ C.verts.ncard := by
      rw [← C.order_eq_ncard_verts, hC_ord, Set.ncard_univ, Nat.card_eq_fintype_card]
    exact Set.eq_of_subset_of_ncard_le hsub hncard (Set.toFinite _)
  exact C.isHamiltonian_iff_extCircumference_delete_eq_zero.mp hHamC

/-- **Unconditional `λ = 1` base case of Nikoghosyan Theorem 2 (under standard Lean axioms)**:
every longest extended cycle in a finite simple graph with `1 ≤ G.minDegree` satisfies
`1 * (G.minDegree - 1 + 2) ≤ C.order`. -/
theorem ExtCycle.IsLongest.minDegree_add_one_le_order_of_one
    {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hδ1 : 1 ≤ G.minDegree) {C : G.ExtCycle} (hC : C.IsLongest) :
    1 * (G.minDegree - 1 + 2) ≤ C.order := by
  have hord : C.order = G.extCircumference := C.isLongest_iff.mp hC
  have hdirac := G.minDegree_add_one_le_extCircumference_of_one_le hδ1
  omega

end BaseCases

/-! ### 3. Sharpness counterexamples (under standard Lean axioms) -/

section SharpnessWitnesses

/-- Two copies of `K_4` sharing the single cut-vertex `3` on `Fin 7`. -/
private def twoK4SharingVertexGraph : SimpleGraph (Fin 7) where
  Adj u v := u ≠ v ∧ ((u.val ≤ 3 ∧ v.val ≤ 3) ∨ (3 ≤ u.val ∧ 3 ≤ v.val))
  symm.symm _ _ h := ⟨h.1.symm, h.2.imp (fun a ↦ ⟨a.2, a.1⟩) (fun a ↦ ⟨a.2, a.1⟩)⟩
  loopless.irrefl _ h := h.1 rfl

private instance instDecidableRelTwoK4SharingVertex :
    DecidableRel twoK4SharingVertexGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (u ≠ v ∧ ((u.val ≤ 3 ∧ v.val ≤ 3) ∨ (3 ≤ u.val ∧ 3 ≤ v.val))))

private lemma twoK4_walk_mem_three {a b : Fin 7} (w : twoK4SharingVertexGraph.Walk a b)
    (ha : a.val < 3) (hb : 3 < b.val) : (3 : Fin 7) ∈ w.support := by
  induction w with
  | nil => omega
  | @cons x y _ hxy w' ih =>
    have hxy' : x ≠ y ∧ ((x.val ≤ 3 ∧ y.val ≤ 3) ∨ (3 ≤ x.val ∧ 3 ≤ y.val)) := hxy
    by_cases hy3 : y = 3
    · subst hy3; exact List.mem_cons_of_mem _ w'.start_mem_support
    · have hy : y.val < 3 := by
        have hne_val : y.val ≠ 3 := fun h ↦ hy3 (Fin.ext h)
        omega
      exact List.mem_cons_of_mem _ (ih hy hb)

private lemma twoK4_cycle_not_both_sides {u : Fin 7} {c : twoK4SharingVertexGraph.Walk u u}
    (hc : c.IsCycle) :
    (∀ x ∈ c.support, x.val ≤ 3) ∨ (∀ x ∈ c.support, 3 ≤ x.val) := by
  by_contra h
  push Not at h
  obtain ⟨⟨a, ha_mem, ha⟩, ⟨b, hb_mem, hb⟩⟩ := h
  have ha0 : 3 < a.val := ha
  have hb0 : b.val < 3 := hb
  have hconn2 := hc.isVertexConnected_two_toSubgraph
  have hs_lt : ({x : c.toSubgraph.verts | x.1 = 3} : Set c.toSubgraph.verts).encard < 2 := by
    have hsub : ({x : c.toSubgraph.verts | x.1 = 3} : Set c.toSubgraph.verts).Subsingleton :=
      fun _ hx _ hy ↦ Subtype.ext (hx.trans hy.symm)
    exact (Set.encard_le_one_iff_subsingleton.mpr hsub).trans_lt (by norm_num)
  have hpre := (isVertexConnected_iff.mp hconn2).2 hs_lt
  have hb3 : b ≠ 3 := fun h3 ↦ by subst h3; omega
  have ha3 : a ≠ 3 := fun h3 ↦ by subst h3; omega
  have hreach := hpre ⟨⟨b, c.mem_verts_toSubgraph.mpr hb_mem⟩, by simp [hb3]⟩
    ⟨⟨a, c.mem_verts_toSubgraph.mpr ha_mem⟩, by simp [ha3]⟩
  obtain ⟨p⟩ := hreach
  let q : twoK4SharingVertexGraph.Walk b a :=
    (p.map (Embedding.induce _).toHom).map c.toSubgraph.hom
  have h3_mem : (3 : Fin 7) ∈ q.support := twoK4_walk_mem_three q hb0 ha0
  change (3 : Fin 7) ∈ ((p.map (Embedding.induce _).toHom).map c.toSubgraph.hom).support at h3_mem
  rw [Walk.support_map, Walk.support_map, List.mem_map] at h3_mem
  obtain ⟨y, hy, hy3⟩ := h3_mem
  rw [List.mem_map] at hy
  obtain ⟨z, _, rfl⟩ := hy
  exact z.2 hy3

private lemma twoK4_isVertexConnected_one : twoK4SharingVertexGraph.IsVertexConnected 1 := by
  rw [isVertexConnected_one]
  refine ⟨?_, inferInstance⟩
  refine (connected_iff _).mpr ⟨fun u v ↦ ?_, ⟨0⟩⟩
  have hreach3 : ∀ x : Fin 7, twoK4SharingVertexGraph.Reachable x 3 := fun x ↦ by
    by_cases hx : x = 3
    · subst hx; exact .refl 3
    · have hadj : twoK4SharingVertexGraph.Adj x 3 := ⟨hx, by omega⟩
      exact hadj.reachable
  exact (hreach3 u).trans (hreach3 v).symm

private lemma twoK4_minDegree_eq : twoK4SharingVertexGraph.minDegree = 3 := by
  have hle : 3 ≤ twoK4SharingVertexGraph.minDegree := by decide
  have hdeg0 : twoK4SharingVertexGraph.degree 0 = 3 := by decide
  exact le_antisymm (hdeg0 ▸ twoK4SharingVertexGraph.minDegree_le_degree 0) hle

private lemma twoK4_cycle_left_four :
    twoK4SharingVertexGraph.HasExtCycleOfLength 4 := by
  rw [twoK4SharingVertexGraph.hasExtCycleOfLength_iff]
  let cyc : twoK4SharingVertexGraph.Walk 0 0 :=
    Walk.cons (v := (1 : Fin 7)) (by decide)
      (Walk.cons (v := (2 : Fin 7)) (by decide)
        (Walk.cons (v := (3 : Fin 7)) (by decide)
          (Walk.cons (v := (0 : Fin 7)) (by decide) .nil)))
  have hcyc : cyc.IsCycle := by
    rw [Walk.cons_isCycle_iff]
    exact ⟨by simp [Walk.isPath_def], by decide⟩
  exact ⟨.cycle cyc hcyc, by rw [ExtCycle.order_cycle]; rfl⟩

private lemma twoK4_longest_verts_side (C : twoK4SharingVertexGraph.ExtCycle)
    (hC : C.IsLongest) :
    (∀ x ∈ C.verts, x.val ≤ 3) ∨ (∀ x ∈ C.verts, 3 ≤ x.val) := by
  have h4 : 4 ≤ C.order :=
    (C.isLongest_iff.mp hC) ▸ twoK4_cycle_left_four.le_extCircumference
  cases C with
  | vertex _ => simp at h4
  | edge _ => simp at h4
  | cycle p hp =>
    simpa [ExtCycle.verts_cycle, Walk.mem_verts_toSubgraph] using twoK4_cycle_not_both_sides hp

private lemma twoK4_delete_extCircumference_ge_three
    {C : twoK4SharingVertexGraph.ExtCycle} (hC : C.IsLongest) :
    3 ≤ (twoK4SharingVertexGraph.induce C.vertsᶜ).extCircumference := by
  rcases twoK4_longest_verts_side C hC with hleft | hright
  · have h4 : (4 : Fin 7) ∈ C.vertsᶜ := fun h ↦ by have := hleft 4 h; omega
    have h5 : (5 : Fin 7) ∈ C.vertsᶜ := fun h ↦ by have := hleft 5 h; omega
    have h6 : (6 : Fin 7) ∈ C.vertsᶜ := fun h ↦ by have := hleft 6 h; omega
    have a45 : twoK4SharingVertexGraph.Adj 4 5 := by decide
    have a56 : twoK4SharingVertexGraph.Adj 5 6 := by decide
    have a64 : twoK4SharingVertexGraph.Adj 6 4 := by decide
    let h45 : (twoK4SharingVertexGraph.induce C.vertsᶜ).Adj ⟨4, h4⟩ ⟨5, h5⟩ := induce_adj.mpr a45
    let h56 : (twoK4SharingVertexGraph.induce C.vertsᶜ).Adj ⟨5, h5⟩ ⟨6, h6⟩ := induce_adj.mpr a56
    let h64 : (twoK4SharingVertexGraph.induce C.vertsᶜ).Adj ⟨6, h6⟩ ⟨4, h4⟩ := induce_adj.mpr a64
    let q : (twoK4SharingVertexGraph.induce C.vertsᶜ).Walk ⟨5, h5⟩ ⟨4, h4⟩ :=
      Walk.cons h56 (Walk.cons h64 .nil)
    let cyc : (twoK4SharingVertexGraph.induce C.vertsᶜ).Walk ⟨4, h4⟩ ⟨4, h4⟩ :=
      Walk.cons h45 q
    have hcyc : cyc.IsCycle := by
      rw [Walk.cons_isCycle_iff]
      refine ⟨by simp [q, Walk.isPath_def], ?_⟩
      simp [q]
    have hex : (twoK4SharingVertexGraph.induce C.vertsᶜ).HasExtCycleOfLength 3 :=
      ((twoK4SharingVertexGraph.induce C.vertsᶜ).hasExtCycleOfLength_iff 3).mpr
        ⟨.cycle cyc hcyc, by rw [ExtCycle.order_cycle]; rfl⟩
    exact hex.le_extCircumference
  · have h0 : (0 : Fin 7) ∈ C.vertsᶜ := fun h ↦ by have := hright 0 h; omega
    have h1 : (1 : Fin 7) ∈ C.vertsᶜ := fun h ↦ by have := hright 1 h; omega
    have h2 : (2 : Fin 7) ∈ C.vertsᶜ := fun h ↦ by have := hright 2 h; omega
    have a01 : twoK4SharingVertexGraph.Adj 0 1 := by decide
    have a12 : twoK4SharingVertexGraph.Adj 1 2 := by decide
    have a20 : twoK4SharingVertexGraph.Adj 2 0 := by decide
    let h01 : (twoK4SharingVertexGraph.induce C.vertsᶜ).Adj ⟨0, h0⟩ ⟨1, h1⟩ := induce_adj.mpr a01
    let h12 : (twoK4SharingVertexGraph.induce C.vertsᶜ).Adj ⟨1, h1⟩ ⟨2, h2⟩ := induce_adj.mpr a12
    let h20 : (twoK4SharingVertexGraph.induce C.vertsᶜ).Adj ⟨2, h2⟩ ⟨0, h0⟩ := induce_adj.mpr a20
    let q : (twoK4SharingVertexGraph.induce C.vertsᶜ).Walk ⟨1, h1⟩ ⟨0, h0⟩ :=
      Walk.cons h12 (Walk.cons h20 .nil)
    let cyc : (twoK4SharingVertexGraph.induce C.vertsᶜ).Walk ⟨0, h0⟩ ⟨0, h0⟩ :=
      Walk.cons h01 q
    have hcyc : cyc.IsCycle := by
      rw [Walk.cons_isCycle_iff]
      refine ⟨by simp [q, Walk.isPath_def], ?_⟩
      simp [q]
    have hex : (twoK4SharingVertexGraph.induce C.vertsᶜ).HasExtCycleOfLength 3 :=
      ((twoK4SharingVertexGraph.induce C.vertsᶜ).hasExtCycleOfLength_iff 3).mpr
        ⟨.cycle cyc hcyc, by rw [ExtCycle.order_cycle]; rfl⟩
    exact hex.le_extCircumference

/-- **Sharpness of `2`-vertex-connectivity in Nikoghosyan Theorem 1 (under standard Lean axioms)**:
weakening `G.IsVertexConnected 2` to `G.IsVertexConnected 1` at `λ = 2` allows a counterexample on
`Fin 7` satisfying `2 ≤ δ` and `(n + 2) / 3 + 2 - 2 ≤ δ`. -/
theorem not_forall_extCircumference_delete_le_without_two_connected :
    ¬ ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        2 ≤ G.minDegree → G.IsVertexConnected 1 →
        ((Fintype.card V : ℝ) + 2) / ((2 : ℝ) + 1) + (2 : ℝ) - 2 ≤ (G.minDegree : ℝ) →
        ∀ C : G.ExtCycle, C.IsLongest → (G.induce C.vertsᶜ).extCircumference ≤ 2 - 1 := by
  intro h
  obtain ⟨C, hC⟩ := twoK4SharingVertexGraph.exists_extCycle_isLongest
  have h3 := twoK4_delete_extCircumference_ge_three hC
  have hle := h twoK4SharingVertexGraph (by rw [twoK4_minDegree_eq]; omega)
    twoK4_isVertexConnected_one (by rw [twoK4_minDegree_eq, Fintype.card_fin]; norm_num) C hC
  omega

/-- **Sharpness of `2`-vertex-connectivity in Nikoghosyan Theorem 2 (under standard Lean axioms)**:
weakening `G.IsVertexConnected 2` to `G.IsVertexConnected 1` at `λ = 2` allows a `Fin 7`
counterexample with `c_bar ≥ 1` and `C.order < 2 * δ`. -/
theorem not_forall_reverse_bound_without_two_connected :
    ¬ ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        2 ≤ G.minDegree → G.IsVertexConnected 1 →
        ∀ C : G.ExtCycle, C.IsLongest →
        2 - 1 ≤ (G.induce C.vertsᶜ).extCircumference →
        2 * (G.minDegree - 2 + 2) ≤ C.order := by
  intro h
  obtain ⟨C, hC⟩ := twoK4SharingVertexGraph.exists_extCycle_isLongest
  have h3 := twoK4_delete_extCircumference_ge_three hC
  have hord_le : C.order ≤ 4 := by
    rw [C.order_eq_ncard_verts]
    rcases twoK4_longest_verts_side C hC with hleft | hright
    · have hsub : C.verts ⊆ ({0, 1, 2, 3} : Finset (Fin 7)) := fun x hx ↦ by
        have := hleft x hx
        fin_cases x <;> simp_all
      exact (Set.ncard_le_ncard hsub).trans (by simp)
    · have hsub : C.verts ⊆ ({3, 4, 5, 6} : Finset (Fin 7)) := fun x hx ↦ by
        have := hright x hx
        fin_cases x <;> simp_all
      exact (Set.ncard_le_ncard hsub).trans (by simp)
  have hbound := h twoK4SharingVertexGraph (by rw [twoK4_minDegree_eq]; omega)
    twoK4_isVertexConnected_one C hC (by omega)
  rw [twoK4_minDegree_eq] at hbound
  omega

/-- Universal `K_2 = {0, 1}` joined to three disjoint edges `{2, 3}`, `{4, 5}`, `{6, 7}` on
`Fin 8`: `2`-vertex-connected with `δ = 3 < (8 + 2) / 3` and longest cycle order `6`. -/
private def pairThreeEdgesGraph : SimpleGraph (Fin 8) where
  Adj u v := u ≠ v ∧ (u.val < 2 ∨ v.val < 2 ∨ u.val / 2 = v.val / 2)
  symm.symm _ _ h := ⟨h.1.symm, by rcases h.2 with h1 | h2 | h3 <;> tauto⟩
  loopless.irrefl _ h := h.1 rfl

private instance instDecidableRelPairThreeEdges : DecidableRel pairThreeEdgesGraph.Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable (u ≠ v ∧ (u.val < 2 ∨ v.val < 2 ∨ u.val / 2 = v.val / 2)))

private lemma pairThreeEdges_isVertexConnected_two :
    pairThreeEdgesGraph.IsVertexConnected 2 := by
  rw [isVertexConnected_iff]
  refine ⟨?_, fun {s} hs ↦ ?_⟩
  · rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    norm_num
  · have hsub : s.Subsingleton := Set.encard_le_one_iff_subsingleton.mp (ENat.lt_two_iff.mp hs)
    have ⟨hub, hhub_lt, hhub_not⟩ : ∃ u : Fin 8, u.val < 2 ∧ u ∉ s := by
      by_cases h0 : (0 : Fin 8) ∉ s
      · exact ⟨0, by decide, h0⟩
      · push Not at h0
        refine ⟨1, by decide, fun h1 ↦ ?_⟩
        exact absurd (hsub h0 h1) (by decide)
    have hreach : ∀ (x : ↑(sᶜ : Set (Fin 8))),
        (pairThreeEdgesGraph.induce sᶜ).Reachable x ⟨hub, hhub_not⟩ := by
      rintro ⟨x, hx⟩
      by_cases hxh : x = hub
      · subst hxh; exact .refl _
      · have hadj : (pairThreeEdgesGraph.induce sᶜ).Adj ⟨x, hx⟩ ⟨hub, hhub_not⟩ :=
          induce_adj.mpr ⟨hxh, Or.inr (Or.inl hhub_lt)⟩
        exact hadj.reachable
    exact fun x y ↦ (hreach x).trans (hreach y).symm

private lemma pairThreeEdges_minDegree_eq : pairThreeEdgesGraph.minDegree = 3 := by
  have hle : 3 ≤ pairThreeEdgesGraph.minDegree := by decide
  have hdeg2 : pairThreeEdgesGraph.degree 2 = 3 := by decide
  exact le_antisymm (hdeg2 ▸ pairThreeEdgesGraph.minDegree_le_degree 2) hle

private lemma pairThreeEdges_walk_div_two_eq {a b : Fin 8} (w : pairThreeEdgesGraph.Walk a b)
    (hw : ∀ z ∈ w.support, 2 ≤ z.val) :
    ∀ z ∈ w.support, z.val / 2 = a.val / 2 := by
  induction w with
  | nil =>
    intro z hz
    rw [Walk.support_nil, List.mem_singleton] at hz
    subst hz
    rfl
  | @cons x y _ hxy w' ih =>
    have hx2 : 2 ≤ x.val := hw x List.mem_cons_self
    have hy2 : 2 ≤ y.val := hw y (List.mem_cons_of_mem _ w'.start_mem_support)
    have hxy_div : x.val / 2 = y.val / 2 := by
      rcases hxy.2 with hx1 | hy1 | hdiv
      · omega
      · omega
      · exact hdiv
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz'
    · rfl
    · exact (ih (fun u hu ↦ hw u (List.mem_cons_of_mem _ hu)) z hz').trans hxy_div.symm

private lemma pairThreeEdges_cycle_blocks {u : Fin 8} {c : pairThreeEdgesGraph.Walk u u}
    (hc : c.IsCycle) :
    ∃ k₁ k₂ : ℕ, ∀ z ∈ c.support, 2 ≤ z.val → z.val / 2 = k₁ ∨ z.val / 2 = k₂ := by
  by_cases h0 : (0 : Fin 8) ∈ c.support
  · by_cases h1 : (1 : Fin 8) ∈ c.support
    · let c0 := c.rotate 0 h0
      have hc0 : c0.IsCycle := hc.rotate h0
      have h1_c0 : (1 : Fin 8) ∈ c0.support := (c.mem_support_rotate_iff 0 h0).mpr h1
      have h1_tail : (1 : Fin 8) ∈ c0.tail.support := by
        have hsupp : c0.support = 0 :: c0.tail.support :=
          (c0.cons_support_tail hc0.not_nil).symm
        rw [hsupp, List.mem_cons] at h1_c0
        exact h1_c0.resolve_left (by decide)
      let p := c0.tail.takeUntil 1 h1_tail
      let q := c0.tail.dropUntil 1 h1_tail
      have hpq : p.append q = c0.tail := c0.tail.take_spec h1_tail
      have htail_path : c0.tail.IsPath := hc0.isPath_tail
      have hp_path : p.IsPath := htail_path.takeUntil h1_tail
      have hq_path : q.IsPath := htail_path.dropUntil h1_tail
      have hp_no0 : (0 : Fin 8) ∉ p.support := by
        intro h0p
        have hnd := htail_path.support_nodup
        have hsupp_pq : c0.tail.support = p.support ++ q.support.tail := by
          rw [← hpq, Walk.support_append]
        have h0q : (0 : Fin 8) ∈ q.support.tail := by
          have hq_nn : ¬ q.Nil := Walk.not_nil_iff_lt_length.mpr (by
            by_contra hlen
            have hq0 : q.length = 0 := by omega
            have heq := Walk.eq_of_length_eq_zero hq0
            exact absurd heq (by decide))
          exact q.end_mem_tail_support hq_nn
        rw [hsupp_pq, List.nodup_append'] at hnd
        exact hnd.2.2 h0p h0q
      have hp_block : ∃ k₁ : ℕ, ∀ z ∈ p.support, 2 ≤ z.val → z.val / 2 = k₁ := by
        by_cases hlen : p.length = 0
        · refine ⟨0, fun z hz hz2 ↦ ?_⟩
          have hnil : p.Nil := Walk.length_eq_zero_iff.mp hlen
          have hsupp0 : p.support = [c0.snd] := Walk.nil_iff_support_eq.mp hnil
          have hc0_eq : c0.snd = 1 := Walk.eq_of_length_eq_zero hlen
          rw [hsupp0, hc0_eq, List.mem_singleton] at hz
          subst hz
          omega
        · have hp_nn : ¬ p.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
          let p' := p.dropLast
          have hp'_supp : ∀ z ∈ p'.support, 2 ≤ z.val := fun z hz ↦ by
            have hz_p : z ∈ p.support := by
              rw [← p.support_dropLast_concat hp_nn]
              exact List.mem_append_left _ hz
            have hz0 : z.val ≠ 0 := Fin.val_ne_of_ne (fun h : z = 0 ↦ hp_no0 (h ▸ hz_p))
            have hz1 : z.val ≠ 1 := Fin.val_ne_of_ne (fun h : z = 1 ↦ by
              have hnd := hp_path.support_nodup
              rw [← p.support_dropLast_concat hp_nn, List.nodup_append'] at hnd
              exact hnd.2.2 hz (by simp [h]))
            omega
          refine ⟨c0.snd.val / 2, fun z hz hz2 ↦ ?_⟩
          have hsupp : p.support = p'.support ++ [1] := (p.support_dropLast_concat hp_nn).symm
          rw [hsupp, List.mem_append, List.mem_singleton] at hz
          rcases hz with hz' | rfl
          · exact pairThreeEdges_walk_div_two_eq p' hp'_supp z hz'
          · omega
      have hq_block : ∃ k₂ : ℕ, ∀ z ∈ q.support, 2 ≤ z.val → z.val / 2 = k₂ := by
        have hq_nn : ¬ q.Nil := Walk.not_nil_iff_lt_length.mpr (by
          by_contra hlen
          have hq0 : q.length = 0 := by omega
          exact absurd (Walk.eq_of_length_eq_zero hq0) (by decide))
        by_cases hlen1 : q.length ≤ 1
        · refine ⟨0, fun z hz hz2 ↦ ?_⟩
          have hqt_len : q.tail.length = 0 := by rw [Walk.length_tail]; omega
          have hqt_nil : q.tail.Nil := Walk.length_eq_zero_iff.mp hqt_len
          have hq_snd : q.snd = 0 := Walk.eq_of_length_eq_zero hqt_len
          have h10 : q.support = [1, 0] := by
            rw [← q.cons_support_tail hq_nn, Walk.nil_iff_support_eq.mp hqt_nil, hq_snd]
          rw [h10, List.mem_cons, List.mem_singleton] at hz
          rcases hz with rfl | rfl <;> omega
        · have hqt_nn : ¬ q.tail.Nil := by
            rw [Walk.not_nil_iff_lt_length, Walk.length_tail]; omega
          let q' := q.tail.dropLast
          have hq'_supp : ∀ z ∈ q'.support, 2 ≤ z.val := fun z hz ↦ by
            have hz_qt : z ∈ q.tail.support := by
              rw [← q.tail.support_dropLast_concat hqt_nn]
              exact List.mem_append_left _ hz
            have hz1 : z.val ≠ 1 := Fin.val_ne_of_ne (fun h : z = 1 ↦ by
              have hnd := hq_path.support_nodup
              rw [← q.cons_support_tail hq_nn, List.nodup_cons] at hnd
              exact hnd.1 (h ▸ hz_qt))
            have hz0 : z.val ≠ 0 := Fin.val_ne_of_ne (fun h : z = 0 ↦ by
              have hnd := hq_path.tail.support_nodup
              rw [← q.tail.support_dropLast_concat hqt_nn, List.nodup_append'] at hnd
              exact hnd.2.2 hz (by simp [h]))
            omega
          refine ⟨q.snd.val / 2, fun z hz hz2 ↦ ?_⟩
          have hsupp : q.support = 1 :: (q'.support ++ [0]) := by
            rw [← q.cons_support_tail hq_nn, ← q.tail.support_dropLast_concat hqt_nn]
          rw [hsupp, List.mem_cons, List.mem_append, List.mem_singleton] at hz
          rcases hz with rfl | hz' | rfl
          · omega
          · exact pairThreeEdges_walk_div_two_eq q' hq'_supp z hz'
          · omega
      obtain ⟨k₁, hk₁⟩ := hp_block
      obtain ⟨k₂, hk₂⟩ := hq_block
      refine ⟨k₁, k₂, fun z hz hz2 ↦ ?_⟩
      have hzc0 : z ∈ c0.support := (c.mem_support_rotate_iff 0 h0).mpr hz
      have hsupp : c0.support = 0 :: c0.tail.support :=
        (c0.cons_support_tail hc0.not_nil).symm
      rw [hsupp, List.mem_cons] at hzc0
      rcases hzc0 with rfl | hz_tail
      · omega
      · rw [← hpq, Walk.support_append, List.mem_append] at hz_tail
        rcases hz_tail with hzp | hzq
        · exact .inl (hk₁ z hzp hz2)
        · exact .inr (hk₂ z (List.mem_of_mem_tail hzq) hz2)
    · have hconn2 := hc.isVertexConnected_two_toSubgraph
      have hs_lt : ({x : c.toSubgraph.verts | x.1 = 0} : Set c.toSubgraph.verts).encard < 2 := by
        have hsub : ({x : c.toSubgraph.verts | x.1 = 0} : Set c.toSubgraph.verts).Subsingleton :=
          fun _ hx _ hy ↦ Subtype.ext (hx.trans hy.symm)
        exact (Set.encard_le_one_iff_subsingleton.mpr hsub).trans_lt (by norm_num)
      have hpre := (isVertexConnected_iff.mp hconn2).2 hs_lt
      by_cases hne : ∃ a ∈ c.support, 2 ≤ a.val
      · obtain ⟨a, ha_mem, ha2⟩ := hne
        refine ⟨a.val / 2, a.val / 2, fun z hz hz2 ↦ .inl ?_⟩
        have hza : z ≠ 0 := by intro h; subst h; omega
        have ha0 : a ≠ 0 := by intro h; subst h; omega
        obtain ⟨p⟩ := hpre ⟨⟨z, c.mem_verts_toSubgraph.mpr hz⟩, by simp [hza]⟩
          ⟨⟨a, c.mem_verts_toSubgraph.mpr ha_mem⟩, by simp [ha0]⟩
        let q : pairThreeEdgesGraph.Walk z a :=
          (p.map (Embedding.induce _).toHom).map c.toSubgraph.hom
        have hq2 : ∀ w ∈ q.support, 2 ≤ w.val := fun w hw ↦ by
          change w ∈ ((p.map (Embedding.induce _).toHom).map c.toSubgraph.hom).support at hw
          rw [Walk.support_map, Walk.support_map, List.mem_map] at hw
          obtain ⟨y, hy, rfl⟩ := hw
          rw [List.mem_map] at hy
          obtain ⟨x, _, rfl⟩ := hy
          have hw_c : x.1.1 ∈ c.support := c.mem_verts_toSubgraph.mp x.1.2
          have hw0 : x.1.1.val ≠ 0 := Fin.val_ne_of_ne x.2
          have hw1 : x.1.1.val ≠ 1 := Fin.val_ne_of_ne (fun h1' : x.1.1 = 1 ↦ h1 (h1' ▸ hw_c))
          change 2 ≤ x.1.1.val
          omega
        exact (pairThreeEdges_walk_div_two_eq q hq2 a q.end_mem_support).symm
      · push Not at hne
        exact ⟨0, 0, fun z hz hz2 ↦ absurd (hne z hz) (by omega)⟩
  · have hconn2 := hc.isVertexConnected_two_toSubgraph
    have hs_lt : ({x : c.toSubgraph.verts | x.1 = 1} : Set c.toSubgraph.verts).encard < 2 := by
      have hsub : ({x : c.toSubgraph.verts | x.1 = 1} : Set c.toSubgraph.verts).Subsingleton :=
        fun _ hx _ hy ↦ Subtype.ext (hx.trans hy.symm)
      exact (Set.encard_le_one_iff_subsingleton.mpr hsub).trans_lt (by norm_num)
    have hpre := (isVertexConnected_iff.mp hconn2).2 hs_lt
    by_cases hne : ∃ a ∈ c.support, 2 ≤ a.val
    · obtain ⟨a, ha_mem, ha2⟩ := hne
      refine ⟨a.val / 2, a.val / 2, fun z hz hz2 ↦ .inl ?_⟩
      have hz1 : z ≠ 1 := by intro h; subst h; omega
      have ha1 : a ≠ 1 := by intro h; subst h; omega
      obtain ⟨p⟩ := hpre ⟨⟨z, c.mem_verts_toSubgraph.mpr hz⟩, by simp [hz1]⟩
        ⟨⟨a, c.mem_verts_toSubgraph.mpr ha_mem⟩, by simp [ha1]⟩
      let q : pairThreeEdgesGraph.Walk z a :=
        (p.map (Embedding.induce _).toHom).map c.toSubgraph.hom
      have hq2 : ∀ w ∈ q.support, 2 ≤ w.val := fun w hw ↦ by
        change w ∈ ((p.map (Embedding.induce _).toHom).map c.toSubgraph.hom).support at hw
        rw [Walk.support_map, Walk.support_map, List.mem_map] at hw
        obtain ⟨y, hy, rfl⟩ := hw
        rw [List.mem_map] at hy
        obtain ⟨x, _, rfl⟩ := hy
        have hw_c : x.1.1 ∈ c.support := c.mem_verts_toSubgraph.mp x.1.2
        have hw1 : x.1.1.val ≠ 1 := Fin.val_ne_of_ne x.2
        have hw0 : x.1.1.val ≠ 0 := Fin.val_ne_of_ne (fun h0' : x.1.1 = 0 ↦ h0 (h0' ▸ hw_c))
        change 2 ≤ x.1.1.val
        omega
      exact (pairThreeEdges_walk_div_two_eq q hq2 a q.end_mem_support).symm
    · push Not at hne
      exact ⟨0, 0, fun z hz hz2 ↦ absurd (hne z hz) (by omega)⟩

private lemma pairThreeEdges_cycle_six : pairThreeEdgesGraph.HasExtCycleOfLength 6 := by
  rw [pairThreeEdgesGraph.hasExtCycleOfLength_iff]
  let cyc : pairThreeEdgesGraph.Walk 0 0 :=
    Walk.cons (v := (2 : Fin 8)) (by decide)
      (Walk.cons (v := (3 : Fin 8)) (by decide)
        (Walk.cons (v := (1 : Fin 8)) (by decide)
          (Walk.cons (v := (4 : Fin 8)) (by decide)
            (Walk.cons (v := (5 : Fin 8)) (by decide)
              (Walk.cons (v := (0 : Fin 8)) (by decide) .nil)))))
  have hcyc : cyc.IsCycle := by
    rw [Walk.cons_isCycle_iff]
    exact ⟨by simp [Walk.isPath_def], by decide⟩
  exact ⟨.cycle cyc hcyc, by rw [ExtCycle.order_cycle]; rfl⟩

private lemma pairThreeEdges_delete_extCircumference_ge_two
    {C : pairThreeEdgesGraph.ExtCycle} (hC : C.IsLongest) :
    2 ≤ (pairThreeEdgesGraph.induce C.vertsᶜ).extCircumference := by
  have h6 : 6 ≤ C.order :=
    (C.isLongest_iff.mp hC) ▸ pairThreeEdges_cycle_six.le_extCircumference
  cases C with
  | vertex _ => simp at h6
  | edge _ => simp at h6
  | cycle p hp =>
    obtain ⟨k₁, k₂, hk⟩ := pairThreeEdges_cycle_blocks hp
    have hex : ∃ m : ℕ, m ∈ ({1, 2, 3} : Finset ℕ) ∧ m ≠ k₁ ∧ m ≠ k₂ := by
      by_contra! hnone
      have hsub : ({1, 2, 3} : Finset ℕ) ⊆ {k₁, k₂} := fun m hm ↦ by
        rcases eq_or_ne m k₁ with rfl | hne1
        · simp
        · simp [hnone m hm hne1]
      have hcard := Finset.card_le_card hsub
      have hcard1 : ({1, 2, 3} : Finset ℕ).card = 3 := by decide
      have hcard2 : ({k₁, k₂} : Finset ℕ).card ≤ 2 := Finset.card_le_two
      omega
    obtain ⟨m, hm, hm1, hm2⟩ := hex
    have hm_bounds : 2 * m < 8 ∧ 2 * m + 1 < 8 ∧ 2 ≤ 2 * m := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl <;> omega
    let x : Fin 8 := ⟨2 * m, hm_bounds.1⟩
    let y : Fin 8 := ⟨2 * m + 1, hm_bounds.2.1⟩
    have hx_not : x ∉ (ExtCycle.cycle p hp).verts := fun hx ↦ by
      rw [ExtCycle.verts_cycle, p.mem_verts_toSubgraph] at hx
      have hdiv := hk x hx hm_bounds.2.2
      have hxm : x.val / 2 = m := by dsimp [x]; omega
      omega
    have hy_not : y ∉ (ExtCycle.cycle p hp).verts := fun hy ↦ by
      rw [ExtCycle.verts_cycle, p.mem_verts_toSubgraph] at hy
      have hdiv := hk y hy (by dsimp [y]; omega)
      have hym : y.val / 2 = m := by dsimp [y]; omega
      omega
    have hadj : (pairThreeEdgesGraph.induce (ExtCycle.cycle p hp).vertsᶜ).Adj
        ⟨x, hx_not⟩ ⟨y, hy_not⟩ := by
      refine ⟨fun heq ↦ ?_, Or.inr (Or.inr ?_)⟩
      · have hval := congrArg Fin.val heq
        dsimp [x, y] at hval
        omega
      · dsimp [x, y]; omega
    exact HasExtCycleOfLength.le_extCircumference
      (((pairThreeEdgesGraph.induce (ExtCycle.cycle p hp).vertsᶜ).hasExtCycleOfLength_iff 2).mpr
        ⟨.edge hadj, by simp⟩)

/-- **Sharpness of the minimum-degree inequality in Nikoghosyan Theorem 1 (under standard Lean
axioms)**: dropping `(n + 2) / (λ + 1) + λ - 2 ≤ δ` at `λ = 2` allows a `2`-vertex-connected
counterexample on `Fin 8` with `δ = 3 < 10 / 3` and `c_bar ≥ 2 > 1`. -/
theorem not_forall_extCircumference_delete_le_without_minDegree_bound :
    ¬ ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        2 ≤ G.minDegree → G.IsVertexConnected 2 →
        ∀ C : G.ExtCycle, C.IsLongest → (G.induce C.vertsᶜ).extCircumference ≤ 2 - 1 := by
  intro h
  obtain ⟨C, hC⟩ := pairThreeEdgesGraph.exists_extCycle_isLongest
  have h2 := pairThreeEdges_delete_extCircumference_ge_two hC
  have hle := h pairThreeEdgesGraph (by rw [pairThreeEdges_minDegree_eq]; omega)
    pairThreeEdges_isVertexConnected_two C hC
  omega

/-- **Sharpness of `c_bar ≥ λ - 1` in Nikoghosyan Theorem 2 (under standard Lean axioms)**:
dropping `λ - 1 ≤ extCircumference (G - C)` allows `completeGraph (Fin 4)` at `λ = 3` (`κ = 3`,
`δ = 3`, `C.order = 4 < 6`). -/
theorem not_forall_reverse_bound_without_cbar_bound :
    ¬ ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        3 ≤ G.minDegree → G.IsVertexConnected 3 →
        ∀ C : G.ExtCycle, C.IsLongest →
        3 * (G.minDegree - 3 + 2) ≤ C.order := by
  intro h
  let G := completeGraph (Fin 4)
  obtain ⟨C, hC⟩ := G.exists_extCycle_isLongest
  have hconn : G.IsVertexConnected 3 := by
    rw [isVertexConnected_top_iff, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    norm_num
  have hδ : G.minDegree = 3 := by
    have hle : 3 ≤ G.minDegree := by decide
    have hdeg0 : G.degree 0 = 3 := by decide
    exact le_antisymm (hdeg0 ▸ G.minDegree_le_degree 0) hle
  have hord : C.order ≤ 4 := by
    rw [C.isLongest_iff.mp hC]
    simpa [Nat.card_eq_fintype_card] using G.extCircumference_le_natCard
  have hbound := h G (by omega) hconn C hC
  omega

end SharpnessWitnesses

/-! ### 4. Nikoghosyan's 2009 theorems (`megatheorem`) and corollaries -/

section NikoghosyanMegatheorems

universe u

/-- **Nikoghosyan's 2009 reverse circumference theorem (Theorem 2)**: if $G$ is a finite
`lam`-vertex-connected simple graph with $1 \le \lambda \le \delta(G)$ and a longest extended cycle
$C$ satisfies $c_{\mathrm{ext}}(G - C) \ge \lambda - 1$, then
$|C| \ge \lambda(\delta(G) - \lambda + 2)$.

*Citation*: Zh. G. Nikoghosyan, *Dirac-type generalizations concerning large cycles in graphs*,
Discrete Mathematics **309** (2009), 1925–1930, Theorem 2. -/
megatheorem ExtCycle.IsLongest.mul_le_order_of_isVertexConnected
    {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {lam : ℕ} (hlam : 1 ≤ lam) (hlam_le : lam ≤ G.minDegree)
    (hconn : G.IsVertexConnected lam)
    {C : G.ExtCycle} (hC : C.IsLongest)
    (hcbar : lam - 1 ≤ (G.induce C.vertsᶜ).extCircumference) :
    lam * (G.minDegree - lam + 2) ≤ C.order

/-- Numerical vertex-connectivity (`(lam : ℕ∞) ≤ G.vertexConnectivity`) form of Nikoghosyan's
Theorem 2. -/
@[megatheorem_corollary]
theorem ExtCycle.IsLongest.mul_le_order_of_le_vertexConnectivity
    {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {lam : ℕ} (hlam : 1 ≤ lam) (hlam_le : lam ≤ G.minDegree)
    (hκ : (lam : ℕ∞) ≤ G.vertexConnectivity)
    {C : G.ExtCycle} (hC : C.IsLongest)
    (hcbar : lam - 1 ≤ (G.induce C.vertsᶜ).extCircumference) :
    lam * (G.minDegree - lam + 2) ≤ C.order := by
  have : Nonempty V := (nontrivial_of_one_le_minDegree (hlam.trans hlam_le)).to_nonempty
  have hconn : G.IsVertexConnected lam := (isVertexConnected_iff_le_vertexConnectivity lam).mpr hκ
  exact ExtCycle.IsLongest.mul_le_order_of_isVertexConnected hlam hlam_le hconn hC hcbar

/-- Extended-circumference formulation of Nikoghosyan's Theorem 2. -/
@[megatheorem_corollary]
theorem mul_minDegree_sub_add_two_le_extCircumference_of_isVertexConnected
    {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {lam : ℕ} (hlam : 1 ≤ lam) (hlam_le : lam ≤ G.minDegree)
    (hconn : G.IsVertexConnected lam)
    {C : G.ExtCycle} (hC : C.IsLongest)
    (hcbar : lam - 1 ≤ (G.induce C.vertsᶜ).extCircumference) :
    lam * (G.minDegree - lam + 2) ≤ G.extCircumference := by
  rw [← C.isLongest_iff.mp hC]
  exact ExtCycle.IsLongest.mul_le_order_of_isVertexConnected hlam hlam_le hconn hC hcbar

/-- **Nikoghosyan's 2009 $\mathrm{CD}_\lambda$-cycle theorem (Theorem 1)**: if $G$ is a finite
`lam`-vertex-connected simple graph with $1 \le \lambda \le \delta(G)$ and
$\delta(G) \ge \frac{|V(G)| + 2}{\lambda + 1} + \lambda - 2$, then every longest extended cycle
$C$ in $G$ satisfies $c_{\mathrm{ext}}(G - C) \le \lambda - 1$.

Derived from Nikoghosyan's Theorem 2 (`mul_le_order_of_isVertexConnected`) together with the
unconditional component-circumference lower bound (`component_circumference_bound`).

*Citation*: Zh. G. Nikoghosyan, *Dirac-type generalizations concerning large cycles in graphs*,
Discrete Mathematics **309** (2009), 1925–1930, Theorem 1. -/
@[megatheorem_corollary]
theorem ExtCycle.IsLongest.extCircumference_delete_le_of_isVertexConnected
    {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {lam : ℕ} (hlam : 1 ≤ lam) (hlam_le : lam ≤ G.minDegree)
    (hconn : G.IsVertexConnected lam)
    (hδ : ((Fintype.card V : ℝ) + 2) / ((lam : ℝ) + 1) + (lam : ℝ) - 2 ≤ (G.minDegree : ℝ))
    {C : G.ExtCycle} (hC : C.IsLongest) :
    (G.induce C.vertsᶜ).extCircumference ≤ lam - 1 := by
  classical
  by_contra hgt
  set t := (G.induce C.vertsᶜ).extCircumference
  set δ := G.minDegree
  set n := Fintype.card V
  have hlam_le_t : lam ≤ t := by omega
  have hmul : n + 2 ≤ (δ - lam + 2) * (lam + 1) :=
    (minDegree_add_two_div_le_iff hlam_le).mp hδ
  have hsum_le : C.order + t ≤ n := by
    let S : Set V := C.vertsᶜ
    have ht_le : t ≤ Nat.card ↥S := (G.induce S).extCircumference_le_natCard
    rw [Nat.card_eq_fintype_card] at ht_le
    have hS_eq : Fintype.card ↥S = n - Fintype.card ↥C.verts :=
      Fintype.card_subtype_compl (fun x : V ↦ x ∈ C.verts)
    have hC_card : C.order = Fintype.card ↥C.verts := by
      rw [C.order_eq_ncard_verts, Set.ncard_eq_toFinset_card']
      exact (Fintype.card_of_subtype C.verts.toFinset (fun _ ↦ Set.mem_toFinset)).symm
    have hle_n : Fintype.card ↥C.verts ≤ n := Fintype.card_subtype_le _
    omega
  by_cases hcase : δ - lam + 1 ≤ t
  · have hthm2 : lam * (δ - lam + 2) ≤ C.order :=
      ExtCycle.IsLongest.mul_le_order_of_isVertexConnected hlam hlam_le hconn hC (by omega)
    have hprod : (δ - lam + 2) * (lam + 1) = lam * (δ - lam + 2) + (δ - lam + 2) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (δ - lam + 2) lam]
    omega
  · have ht_le_sub : t ≤ δ - lam := by omega
    have hclaim2 : (t + 1) * (δ - t + 1) ≤ C.order :=
      ExtCycle.IsLongest.component_circumference_bound hC (by omega) (by omega)
    have hprod_le : (δ - lam + 2) * (lam + 1) ≤ (t + 1) * (δ - t + 1) + t + 1 := by
      have h1 : (t : ℤ) ≥ lam := by exact_mod_cast hlam_le_t
      have h2 : (t : ℤ) + lam ≤ δ := by omega
      have h3 : ((δ - lam + 2 : ℕ) : ℤ) = (δ : ℤ) - lam + 2 := by omega
      have h4 : ((δ - t + 1 : ℕ) : ℤ) = (δ : ℤ) - t + 1 := by omega
      have hz : ((δ - lam + 2 : ℕ) : ℤ) * ((lam + 1 : ℕ) : ℤ) ≤
          ((t + 1 : ℕ) : ℤ) * ((δ - t + 1 : ℕ) : ℤ) + (t : ℤ) + 1 := by
        rw [h3, h4]
        push_cast
        nlinarith
      exact_mod_cast hz
    omega

/-- Under the hypotheses of Nikoghosyan's Theorem 1, every longest extended cycle `C` is a
$\mathrm{CD}_\lambda$-cycle. -/
@[megatheorem_corollary]
theorem ExtCycle.IsLongest.isCDCycle_of_isVertexConnected
    {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {lam : ℕ} (hlam : 1 ≤ lam) (hlam_le : lam ≤ G.minDegree)
    (hconn : G.IsVertexConnected lam)
    (hδ : ((Fintype.card V : ℝ) + 2) / ((lam : ℝ) + 1) + (lam : ℝ) - 2 ≤ (G.minDegree : ℝ))
    {C : G.ExtCycle} (hC : C.IsLongest) :
    C.IsCDCycle lam :=
  (C.isCDCycle_iff_extCircumference_delete_le hlam).mpr
    (ExtCycle.IsLongest.extCircumference_delete_le_of_isVertexConnected hlam hlam_le hconn hδ hC)

/-- Numerical vertex-connectivity (`(lam : ℕ∞) ≤ G.vertexConnectivity`) form of Nikoghosyan's
Theorem 1. -/
@[megatheorem_corollary]
theorem ExtCycle.IsLongest.extCircumference_delete_le_of_le_vertexConnectivity
    {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {lam : ℕ} (hlam : 1 ≤ lam) (hlam_le : lam ≤ G.minDegree)
    (hκ : (lam : ℕ∞) ≤ G.vertexConnectivity)
    (hδ : ((Fintype.card V : ℝ) + 2) / ((lam : ℝ) + 1) + (lam : ℝ) - 2 ≤ (G.minDegree : ℝ))
    {C : G.ExtCycle} (hC : C.IsLongest) :
    (G.induce C.vertsᶜ).extCircumference ≤ lam - 1 := by
  have : Nonempty V := (nontrivial_of_one_le_minDegree (hlam.trans hlam_le)).to_nonempty
  have hconn : G.IsVertexConnected lam := (isVertexConnected_iff_le_vertexConnectivity lam).mpr hκ
  exact ExtCycle.IsLongest.extCircumference_delete_le_of_isVertexConnected hlam hlam_le hconn hδ hC

end NikoghosyanMegatheorems

end PaperLib.SimpleGraph
