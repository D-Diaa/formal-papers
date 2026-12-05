/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.DualEquivalence.HaimanInterval
public import PaperLib.Combinatorics.DualEquivalence.Quasisymmetric
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Sort

/-!
# Signed Colored Graphs, Dual Equivalence Graphs, and Standard Graphs

Assaf's axiomatic theory of dual equivalence graphs and the standard dual equivalence graph on
standard Young tableaux of a partition shape, together with its connectivity, dual equivalence
graph structure, shape uniqueness, and automorphism rigidity.

## Main declarations

- **Signed colored graphs**: `DualEquivalence.desToSig`, `DualEquivalence.SignedColoredGraph`,
  `DualEquivalence.SignedColoredGraph.sigDes`, `DualEquivalence.SignedColoredGraph.allEdges`,
  `DualEquivalence.SignedColoredGraph.intervalEdges`,
  `DualEquivalence.SignedColoredGraph.prefixEdges`,
  `DualEquivalence.SignedColoredGraph.restrictDegree`,
  `DualEquivalence.SignedColoredGraph.restrictSubgraph`,
  `DualEquivalence.SignedColoredGraph.negateSig`, `DualEquivalence.SignedColoredGraphIso`.
- **Dual equivalence graphs**: `DualEquivalence.AllowedTwoColorComponent`,
  `DualEquivalence.AllowedThreeColorComponent`, `DualEquivalence.lowerEdges`,
  `DualEquivalence.ReachableAtMostOneTopEdge`, `DualEquivalence.IsDualEquivalenceGraph`,
  `DualEquivalence.IsDualEquivalenceGraph.degInvolution`, `.ofIso`, `.restrictDegree`,
  `.restrictSubgraph`, `.restrictComponent`, `.negateSig`.
- **Standard dual equivalence graph and rigidity**: `DualEquivalence.stdDualEquivGraph`,
  `DualEquivalence.stdDualEquivGraph_connected`,
  `DualEquivalence.isDualEquivalenceGraph_stdDualEquivGraph`,
  `DualEquivalence.stdDualEquivGraph_iso_eq_shape`,
  `DualEquivalence.stdDualEquivGraph_aut_eq_refl`, `DualEquivalence.stdDualEquivGraph_iso_iff`,
  `DualEquivalence.stdDualEquivGraph_aut_subsingleton`.
- **Witnesses**: `DualEquivalence.isDualEquivalenceGraph_nontrivial_witness`,
  `DualEquivalence.not_isDualEquivalenceGraph_witness`.
-/

public section

namespace DualEquivalence

open Finset SimpleGraph TauCeti

/-! ### Signed colored graphs and isomorphisms -/

section SignedColoredGraph

/-- Convert a descent set `D : Finset (Fin (n - 1))` into a `±1` signature vector
`Fin (n - 1) → ℤˣ`, assigning `+1` on `D` and `-1` outside `D`. -/
def desToSig (n : ℕ) (D : Finset (Fin (n - 1))) : Fin (n - 1) → ℤˣ :=
  fun j ↦ if j ∈ D then 1 else -1

theorem desToSig_def (n : ℕ) (D : Finset (Fin (n - 1))) (j : Fin (n - 1)) :
    desToSig n D j = if j ∈ D then 1 else -1 := (rfl)

@[simp] theorem desToSig_eq_one_iff {n : ℕ} {D : Finset (Fin (n - 1))} {j : Fin (n - 1)} :
    desToSig n D j = 1 ↔ j ∈ D := by simp only [desToSig]; split_ifs <;> simp_all

@[simp] theorem desToSig_eq_neg_one_iff {n : ℕ} {D : Finset (Fin (n - 1))} {j : Fin (n - 1)} :
    desToSig n D j = -1 ↔ j ∉ D := by simp only [desToSig]; split_ifs <;> simp_all

/-- A signed, edge-colored graph of degree `n` on vertex type `V`: each vertex carries a
signature `sig v : Fin (n - 1) → ℤˣ`, and each 0-indexed color `i` with `1 ≤ i` and
`i + 1 < n` (1-indexed `1 < i < n`) carries an undirected simple graph `edge i`. -/
@[ext]
structure SignedColoredGraph (n : ℕ) (V : Type*) where
  /-- The `±1`-valued signature vector attached to each vertex. -/
  sig : V → Fin (n - 1) → ℤˣ
  /-- The undirected simple graph of `i`-colored edges for `1 ≤ i` and `i + 1 < n`. -/
  edge : ∀ i : ℕ, 1 ≤ i → i + 1 < n → SimpleGraph V

namespace SignedColoredGraph

variable {n : ℕ} {V W U : Type*}

/-- The descent set of a vertex `v` in `G`: coordinates `j` where `G.sig v j = 1`. -/
def sigDes (G : SignedColoredGraph n V) (v : V) : Finset (Fin (n - 1)) :=
  univ.filter fun j ↦ G.sig v j = 1

theorem sigDes_def (G : SignedColoredGraph n V) (v : V) :
    G.sigDes v = univ.filter (fun j ↦ G.sig v j = 1) := (rfl)

@[simp] theorem mem_sigDes_iff (G : SignedColoredGraph n V) (v : V) (j : Fin (n - 1)) :
    j ∈ G.sigDes v ↔ G.sig v j = 1 := by simp [sigDes]

theorem sig_eq_neg_one_iff_notMem_sigDes (G : SignedColoredGraph n V) (v : V) (j : Fin (n - 1)) :
    G.sig v j = -1 ↔ j ∉ G.sigDes v := by
  rw [mem_sigDes_iff]; rcases Int.units_eq_one_or (G.sig v j) with h | h <;> simp [h]

@[simp] theorem desToSig_sigDes (G : SignedColoredGraph n V) (v : V) :
    desToSig n (G.sigDes v) = G.sig v := by
  funext j; rcases Int.units_eq_one_or (G.sig v j) with h | h <;> simp [desToSig, h]

@[simp] theorem sigDes_of_desToSig (D : Finset (Fin (n - 1)))
    (e : ∀ i, 1 ≤ i → i + 1 < n → SimpleGraph V) (v : V) :
    ({ sig := fun _ ↦ desToSig n D, edge := e } : SignedColoredGraph n V).sigDes v = D := by
  ext j; simp

theorem sig_eq_neg_iff (G : SignedColoredGraph n V) (v w : V) (j k : Fin (n - 1)) :
    G.sig v j = -G.sig w k ↔ (j ∈ G.sigDes v ↔ k ∉ G.sigDes w) := by
  rcases Int.units_eq_one_or (G.sig v j) with hv | hv <;>
    rcases Int.units_eq_one_or (G.sig w k) with hw | hw <;> simp [hv, hw]

theorem sig_eq_iff (G : SignedColoredGraph n V) (v w : V) (j k : Fin (n - 1)) :
    G.sig v j = G.sig w k ↔ (j ∈ G.sigDes v ↔ k ∈ G.sigDes w) := by
  rcases Int.units_eq_one_or (G.sig v j) with hv | hv <;>
    rcases Int.units_eq_one_or (G.sig w k) with hw | hw <;> simp [hv, hw]

/-- The uncolored underlying simple graph of `G`, taking the union of all color edge sets. -/
def allEdges (G : SignedColoredGraph n V) : SimpleGraph V where
  Adj u v := ∃ (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i + 1 < n), (G.edge i hi1 hi2).Adj u v
  symm := ⟨fun _ _ ⟨i, hi1, hi2, h⟩ ↦ ⟨i, hi1, hi2, (G.edge i hi1 hi2).symm.symm _ _ h⟩⟩
  loopless := ⟨fun _ ⟨i, hi1, hi2, h⟩ ↦ (G.edge i hi1 hi2).loopless.irrefl _ h⟩

@[simp] theorem allEdges_adj (G : SignedColoredGraph n V) {u v : V} :
    G.allEdges.Adj u v ↔
      ∃ (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i + 1 < n), (G.edge i hi1 hi2).Adj u v := (Iff.rfl)

/-- The subgraph of `G` retaining edges of colors `h ≤ k ≤ i` (`1 ≤ h`, `i + 1 < n`). -/
def intervalEdges (G : SignedColoredGraph n V) (h i : ℕ) (hh : 1 ≤ h) (hi : i + 1 < n) :
    SimpleGraph V where
  Adj u v := ∃ (k : ℕ) (hk1 : h ≤ k) (hk2 : k ≤ i),
    (G.edge k (le_trans hh hk1) (lt_of_le_of_lt (Nat.add_le_add_right hk2 1) hi)).Adj u v
  symm := ⟨fun _ _ ⟨k, hk1, hk2, he⟩ ↦ ⟨k, hk1, hk2, (G.edge k _ _).symm.symm _ _ he⟩⟩
  loopless := ⟨fun _ ⟨k, _, _, he⟩ ↦ (G.edge k _ _).loopless.irrefl _ he⟩

@[simp] theorem intervalEdges_adj (G : SignedColoredGraph n V) {h i : ℕ} (hh : 1 ≤ h)
    (hi : i + 1 < n) {u v : V} :
    (G.intervalEdges h i hh hi).Adj u v ↔
      ∃ (k : ℕ) (hk1 : h ≤ k) (hk2 : k ≤ i),
        (G.edge k (le_trans hh hk1) (lt_of_le_of_lt (Nat.add_le_add_right hk2 1) hi)).Adj u v :=
  (Iff.rfl)

/-- The prefix subgraph of `G` retaining edges of colors `1 ≤ k ≤ i` (for `i + 1 < n`). -/
def prefixEdges (G : SignedColoredGraph n V) (i : ℕ) (hi : i + 1 < n) : SimpleGraph V :=
  G.intervalEdges 1 i le_rfl hi

@[simp] theorem prefixEdges_adj (G : SignedColoredGraph n V) {i : ℕ} (hi : i + 1 < n) {u v : V} :
    (G.prefixEdges i hi).Adj u v ↔
      ∃ (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ i),
        (G.edge k hk1 (lt_of_le_of_lt (Nat.add_le_add_right hk2 1) hi)).Adj u v := (Iff.rfl)

/-- Restrict a signed colored graph of degree `n` to degree `m ≤ n`, truncating signatures to
`Fin (m - 1)` and keeping edge colors `1 ≤ i` with `i + 1 < m`. -/
def restrictDegree (G : SignedColoredGraph n V) (m : ℕ) (hm : m ≤ n) :
    SignedColoredGraph m V where
  sig v j := G.sig v ⟨j.1, by omega⟩
  edge i hi1 hi2 := G.edge i hi1 (by omega)

@[simp] theorem restrictDegree_sig (G : SignedColoredGraph n V) (m : ℕ) (hm : m ≤ n) (v : V)
    (j : Fin (m - 1)) : (G.restrictDegree m hm).sig v j = G.sig v ⟨j.1, by omega⟩ := (rfl)

@[simp] theorem restrictDegree_edge (G : SignedColoredGraph n V) (m : ℕ) (hm : m ≤ n) (i : ℕ)
    (hi1 : 1 ≤ i) (hi2 : i + 1 < m) :
    (G.restrictDegree m hm).edge i hi1 hi2 = G.edge i hi1 (by omega) := (rfl)

/-- The induced signed colored graph on a subtype `{v : V // P v}`. -/
def restrictSubgraph (G : SignedColoredGraph n V) (P : V → Prop) :
    SignedColoredGraph n {v : V // P v} where
  sig v j := G.sig v.1 j
  edge i hi1 hi2 := (G.edge i hi1 hi2).induce {v : V | P v}

@[simp] theorem restrictSubgraph_sig (G : SignedColoredGraph n V) (P : V → Prop)
    (v : {v : V // P v}) (j : Fin (n - 1)) : (G.restrictSubgraph P).sig v j = G.sig v.1 j := (rfl)

@[simp] theorem restrictSubgraph_edge_adj (G : SignedColoredGraph n V) (P : V → Prop) (i : ℕ)
    (hi1 : 1 ≤ i) (hi2 : i + 1 < n) (u v : {v : V // P v}) :
    ((G.restrictSubgraph P).edge i hi1 hi2).Adj u v ↔ (G.edge i hi1 hi2).Adj u.1 v.1 := (Iff.rfl)

/-- Sign-negated signed colored graph `(V, -σ, E)`, reversing all signature coordinates while
leaving all edge sets unchanged. -/
def negateSig (G : SignedColoredGraph n V) : SignedColoredGraph n V where
  sig v j := -G.sig v j
  edge := G.edge

@[simp] theorem negateSig_sig (G : SignedColoredGraph n V) (v : V) (j : Fin (n - 1)) :
    G.negateSig.sig v j = -G.sig v j := (rfl)

@[simp] theorem negateSig_edge (G : SignedColoredGraph n V) (i : ℕ) (hi1 : 1 ≤ i)
    (hi2 : i + 1 < n) : G.negateSig.edge i hi1 hi2 = G.edge i hi1 hi2 := (rfl)

@[simp] theorem negateSig_negateSig (G : SignedColoredGraph n V) : G.negateSig.negateSig = G := by
  ext v j; · simp
  · rfl

end SignedColoredGraph

/-- An isomorphism of signed colored graphs of degree `n`: a bijection on vertices preserving
signatures and all colored edge relations. -/
structure SignedColoredGraphIso {n : ℕ} {V W : Type*}
    (G : SignedColoredGraph n V) (H : SignedColoredGraph n W) extends V ≃ W where
  /-- Preservation of vertex signatures. -/
  map_sig' : ∀ v j, H.sig (toEquiv v) j = G.sig v j
  /-- Preservation of edges of every valid color. -/
  map_edge' : ∀ i (hi1 : 1 ≤ i) (hi2 : i + 1 < n) u v,
    (H.edge i hi1 hi2).Adj (toEquiv u) (toEquiv v) ↔ (G.edge i hi1 hi2).Adj u v

namespace SignedColoredGraphIso

variable {n : ℕ} {V W U : Type*}
variable {G : SignedColoredGraph n V} {H : SignedColoredGraph n W} {K : SignedColoredGraph n U}

instance : CoeFun (SignedColoredGraphIso G H) (fun _ ↦ V → W) where coe φ := φ.toEquiv

@[ext] theorem ext {φ ψ : SignedColoredGraphIso G H} (h : ∀ v, φ v = ψ v) : φ = ψ := by
  cases φ; cases ψ; simp only [mk.injEq]; exact Equiv.ext h

@[simp] theorem map_sig (φ : SignedColoredGraphIso G H) (v : V) (j : Fin (n - 1)) :
    H.sig (φ v) j = G.sig v j := φ.map_sig' v j

@[simp] theorem map_edge (φ : SignedColoredGraphIso G H) (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i + 1 < n)
    (u v : V) : (H.edge i hi1 hi2).Adj (φ u) (φ v) ↔ (G.edge i hi1 hi2).Adj u v :=
  φ.map_edge' i hi1 hi2 u v

@[simp] theorem map_sigDes (φ : SignedColoredGraphIso G H) (v : V) :
    H.sigDes (φ v) = G.sigDes v := by ext j; simp

/-- The identity isomorphism on a signed colored graph. -/
def refl (G : SignedColoredGraph n V) : SignedColoredGraphIso G G where
  toEquiv := Equiv.refl V; map_sig' _ _ := rfl; map_edge' _ _ _ _ _ := Iff.rfl

@[simp] theorem refl_apply (G : SignedColoredGraph n V) (v : V) : refl G v = v := (rfl)

/-- The inverse of a signed colored graph isomorphism. -/
def symm (φ : SignedColoredGraphIso G H) : SignedColoredGraphIso H G where
  toEquiv := φ.toEquiv.symm
  map_sig' w j := by simpa using (φ.map_sig (φ.toEquiv.symm w) j).symm
  map_edge' i hi1 hi2 u v := by
    simpa using (φ.map_edge i hi1 hi2 (φ.toEquiv.symm u) (φ.toEquiv.symm v)).symm

@[simp] theorem symm_apply_apply (φ : SignedColoredGraphIso G H) (v : V) : φ.symm (φ v) = v :=
  φ.toEquiv.symm_apply_apply v

@[simp] theorem apply_symm_apply (φ : SignedColoredGraphIso G H) (w : W) : φ (φ.symm w) = w :=
  φ.toEquiv.apply_symm_apply w

@[simp] theorem symm_symm (φ : SignedColoredGraphIso G H) : φ.symm.symm = φ := by ext v; rfl

/-- Composition of signed colored graph isomorphisms. -/
def trans (φ : SignedColoredGraphIso G H) (ψ : SignedColoredGraphIso H K) :
    SignedColoredGraphIso G K where
  toEquiv := φ.toEquiv.trans ψ.toEquiv
  map_sig' v j := by simp [Equiv.trans_apply]
  map_edge' i hi1 hi2 u v := by simp [Equiv.trans_apply]

@[simp] theorem trans_apply (φ : SignedColoredGraphIso G H) (ψ : SignedColoredGraphIso H K)
    (v : V) : (φ.trans ψ) v = ψ (φ v) := (rfl)

theorem map_allEdges (φ : SignedColoredGraphIso G H) (u v : V) :
    H.allEdges.Adj (φ u) (φ v) ↔ G.allEdges.Adj u v := by
  simp only [SignedColoredGraph.allEdges_adj, φ.map_edge]

theorem map_intervalEdges (φ : SignedColoredGraphIso G H) {h i : ℕ} (hh : 1 ≤ h)
    (hi : i + 1 < n) (u v : V) :
    (H.intervalEdges h i hh hi).Adj (φ u) (φ v) ↔ (G.intervalEdges h i hh hi).Adj u v := by
  simp only [SignedColoredGraph.intervalEdges_adj, φ.map_edge]

theorem map_prefixEdges (φ : SignedColoredGraphIso G H) {i : ℕ} (hi : i + 1 < n) (u v : V) :
    (H.prefixEdges i hi).Adj (φ u) (φ v) ↔ (G.prefixEdges i hi).Adj u v :=
  φ.map_intervalEdges le_rfl hi u v

end SignedColoredGraphIso

end SignedColoredGraph

/-! ### Local two-color and three-color models and Dual Equivalence Graph axioms -/

section DualEquivalenceGraph

/-- A 2-color component on vertices `C` with edge relations `E₁, E₂` is allowed if it is
color-preservingly isomorphic to either the 3-vertex path `0 —(E₁)— 1 —(E₂)— 2` on `Fin 3`,
or the 2-vertex double edge `0 ===(E₁, E₂)=== 1` on `Fin 2`. -/
@[expose] def AllowedTwoColorComponent {C : Type*} (E₁ E₂ : SimpleGraph C) : Prop :=
  (∃ e : Fin 3 ≃ C,
    (∀ a b : Fin 3, E₁.Adj (e a) (e b) ↔ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) ∧
    (∀ a b : Fin 3, E₂.Adj (e a) (e b) ↔ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1))) ∨
  (∃ e : Fin 2 ≃ C,
    (∀ a b : Fin 2, E₁.Adj (e a) (e b) ↔ a ≠ b) ∧
    (∀ a b : Fin 2, E₂.Adj (e a) (e b) ↔ a ≠ b))

/-- A 3-color component on vertices `C` with edge relations `E₁, E₂, E₃` is allowed if it is
color-preservingly isomorphic to one of:
1. the 4-vertex path `0 —(E₁)— 1 —(E₂)— 2 —(E₃)— 3` on `Fin 4`,
2. the 5-vertex double-ended path `0 ===(E₁,E₂)=== 1 —(E₃)— 2 —(E₁)— 3 ===(E₂,E₃)=== 4`, or
3. the 6-vertex diamond on `Fin 6` with pendant `E₂`-edges `0—1`, `4—5` and diamond
   `1—2, 3—4` (`E₁`), `1—3, 2—4` (`E₃`). -/
@[expose] def AllowedThreeColorComponent {C : Type*} (E₁ E₂ E₃ : SimpleGraph C) : Prop :=
  (∃ e : Fin 4 ≃ C,
    (∀ a b : Fin 4, E₁.Adj (e a) (e b) ↔ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) ∧
    (∀ a b : Fin 4, E₂.Adj (e a) (e b) ↔ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)) ∧
    (∀ a b : Fin 4, E₃.Adj (e a) (e b) ↔ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2))) ∨
  (∃ e : Fin 5 ≃ C,
    (∀ a b : Fin 5, E₁.Adj (e a) (e b) ↔
      (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2)) ∧
    (∀ a b : Fin 5, E₂.Adj (e a) (e b) ↔
      (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 3)) ∧
    (∀ a b : Fin 5, E₃.Adj (e a) (e b) ↔
      (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨ (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 3))) ∨
  (∃ e : Fin 6 ≃ C,
    (∀ a b : Fin 6, E₁.Adj (e a) (e b) ↔
      (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨ (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 3)) ∧
    (∀ a b : Fin 6, E₂.Adj (e a) (e b) ↔
      (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 4 ∧ b = 5) ∨ (a = 5 ∧ b = 4)) ∧
    (∀ a b : Fin 6, E₃.Adj (e a) (e b) ↔
      (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1) ∨ (a = 2 ∧ b = 4) ∨ (a = 4 ∧ b = 2)))

theorem AllowedTwoColorComponent.congr {C C' : Type*} {E₁ E₂ : SimpleGraph C}
    {E₁' E₂' : SimpleGraph C'} (f : C ≃ C')
    (h1 : ∀ u v, E₁'.Adj (f u) (f v) ↔ E₁.Adj u v)
    (h2 : ∀ u v, E₂'.Adj (f u) (f v) ↔ E₂.Adj u v)
    (h : AllowedTwoColorComponent E₁ E₂) : AllowedTwoColorComponent E₁' E₂' := by
  rcases h with ⟨e, he1, he2⟩ | ⟨e, he1, he2⟩
  · exact Or.inl ⟨e.trans f, fun a b ↦ (h1 _ _).trans (he1 a b), fun a b ↦ (h2 _ _).trans (he2 a b)⟩
  · exact Or.inr ⟨e.trans f, fun a b ↦ (h1 _ _).trans (he1 a b), fun a b ↦ (h2 _ _).trans (he2 a b)⟩

theorem AllowedThreeColorComponent.congr {C C' : Type*} {E₁ E₂ E₃ : SimpleGraph C}
    {E₁' E₂' E₃' : SimpleGraph C'} (f : C ≃ C')
    (h1 : ∀ u v, E₁'.Adj (f u) (f v) ↔ E₁.Adj u v)
    (h2 : ∀ u v, E₂'.Adj (f u) (f v) ↔ E₂.Adj u v)
    (h3 : ∀ u v, E₃'.Adj (f u) (f v) ↔ E₃.Adj u v)
    (h : AllowedThreeColorComponent E₁ E₂ E₃) :
    AllowedThreeColorComponent E₁' E₂' E₃' := by
  rcases h with ⟨e, he1, he2, he3⟩ | ⟨e, he1, he2, he3⟩ | ⟨e, he1, he2, he3⟩
  · exact Or.inl ⟨e.trans f, fun a b ↦ (h1 _ _).trans (he1 a b),
      fun a b ↦ (h2 _ _).trans (he2 a b), fun a b ↦ (h3 _ _).trans (he3 a b)⟩
  · exact Or.inr (Or.inl ⟨e.trans f, fun a b ↦ (h1 _ _).trans (he1 a b),
      fun a b ↦ (h2 _ _).trans (he2 a b), fun a b ↦ (h3 _ _).trans (he3 a b)⟩)
  · exact Or.inr (Or.inr ⟨e.trans f, fun a b ↦ (h1 _ _).trans (he1 a b),
      fun a b ↦ (h2 _ _).trans (he2 a b), fun a b ↦ (h3 _ _).trans (he3 a b)⟩)

/-- Subgraph retaining edges of colors `1 ≤ k < i`. -/
def lowerEdges {n : ℕ} {V : Type*} (G : SignedColoredGraph n V) (i : ℕ)
    (hi2 : i + 1 < n) : SimpleGraph V where
  Adj u v := ∃ (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k < i), (G.edge k hk1 (by omega)).Adj u v
  symm := ⟨fun _ _ ⟨k, hk1, hk2, h⟩ ↦ ⟨k, hk1, hk2, (G.edge k _ _).symm.symm _ _ h⟩⟩
  loopless := ⟨fun _ ⟨k, _, _, h⟩ ↦ (G.edge k _ _).loopless.irrefl _ h⟩

@[simp] theorem lowerEdges_adj {n : ℕ} {V : Type*} (G : SignedColoredGraph n V) {i : ℕ}
    (hi2 : i + 1 < n) {u v : V} :
    (lowerEdges G i hi2).Adj u v ↔
      ∃ (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k < i), (G.edge k hk1 (by omega)).Adj u v := (Iff.rfl)

/-- Two vertices `u, v` are connected in colors `1 ≤ k ≤ i` using at most one `i`-colored edge. -/
@[expose] def ReachableAtMostOneTopEdge {n : ℕ} {V : Type*} (G : SignedColoredGraph n V) (i : ℕ)
    (hi1 : 1 ≤ i) (hi2 : i + 1 < n) (u v : V) : Prop :=
  (lowerEdges G i hi2).Reachable u v ∨
    ∃ x y : V, (lowerEdges G i hi2).Reachable u x ∧ (G.edge i hi1 hi2).Adj x y ∧
      (lowerEdges G i hi2).Reachable y v

theorem reachableAtMostOneTopEdge_iff {n : ℕ} {V : Type*} (G : SignedColoredGraph n V) (i : ℕ)
    (hi1 : 1 ≤ i) (hi2 : i + 1 < n) (u v : V) :
    ReachableAtMostOneTopEdge G i hi1 hi2 u v ↔
      (lowerEdges G i hi2).Reachable u v ∨
        ∃ x y : V, (lowerEdges G i hi2).Reachable u x ∧ (G.edge i hi1 hi2).Adj x y ∧
          (lowerEdges G i hi2).Reachable y v := (Iff.rfl)

/-- Assaf's six axioms characterizing a **dual equivalence graph** of degree `n` on a finite
vertex type `V`. -/
structure IsDualEquivalenceGraph {n : ℕ} {V : Type*} [Fintype V]
    (G : SignedColoredGraph n V) : Prop where
  /-- Axiom 1: `v` admits a (unique) `i`-neighbor iff `σ(v)_{i-1} = -σ(v)_i`. -/
  ax1 : ∀ (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i + 1 < n) (v : V),
    (G.sig v ⟨i - 1, by omega⟩ = -G.sig v ⟨i, by omega⟩ ↔
      ∃ w : V, (G.edge i hi1 hi2).Adj v w) ∧
    (∀ w₁ w₂ : V, (G.edge i hi1 hi2).Adj v w₁ → (G.edge i hi1 hi2).Adj v w₂ → w₁ = w₂)
  /-- Axiom 2: an `i`-edge flips coordinates `i - 1`, `i` and fixes far coordinates. -/
  ax2 : ∀ (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i + 1 < n) {v w : V}, (G.edge i hi1 hi2).Adj v w →
    G.sig v ⟨i - 1, by omega⟩ = -G.sig w ⟨i - 1, by omega⟩ ∧
    G.sig v ⟨i, by omega⟩ = -G.sig w ⟨i, by omega⟩ ∧
    ∀ (h : Fin (n - 1)), (h.1 + 2 < i ∨ i + 1 < h.1) → G.sig v h = G.sig w h
  /-- Axiom 3: if an `i`-edge flips coordinate `i - 2` (resp. `i + 1`), then
  `σ(v)_{i-2} = -σ(v)_{i-1}` (resp. `σ(v)_{i+1} = -σ(v)_i`). -/
  ax3 : ∀ (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i + 1 < n) {v w : V}, (G.edge i hi1 hi2).Adj v w →
    (∀ (hi : 2 ≤ i),
      G.sig v ⟨i - 2, by omega⟩ = -G.sig w ⟨i - 2, by omega⟩ →
      G.sig v ⟨i - 2, by omega⟩ = -G.sig v ⟨i - 1, by omega⟩) ∧
    (∀ (hi : i + 2 < n),
      G.sig v ⟨i + 1, by omega⟩ = -G.sig w ⟨i + 1, by omega⟩ →
      G.sig v ⟨i + 1, by omega⟩ = -G.sig v ⟨i, by omega⟩)
  /-- Axiom 4(a): every nontrivial `{i - 1, i}`-component is an allowed two-color component. -/
  ax4_two : ∀ (i : ℕ) (hi2 : 2 ≤ i) (hin : i + 1 < n)
    (C : (G.intervalEdges (i - 1) i (by omega) hin).ConnectedComponent),
    (∃ u v : C.supp, u ≠ v) →
    AllowedTwoColorComponent
      ((G.edge (i - 1) (by omega) (by omega)).induce C.supp)
      ((G.edge i (by omega) hin).induce C.supp)
  /-- Axiom 4(b): every nontrivial `{i - 2, i - 1, i}`-component is an allowed 3-color model. -/
  ax4_three : ∀ (i : ℕ) (hi3 : 3 ≤ i) (hin : i + 1 < n)
    (C : (G.intervalEdges (i - 2) i (by omega) hin).ConnectedComponent),
    (∃ u v : C.supp, u ≠ v) →
    AllowedThreeColorComponent
      ((G.edge (i - 2) (by omega) (by omega)).induce C.supp)
      ((G.edge (i - 1) (by omega) (by omega)).induce C.supp)
      ((G.edge i (by omega) hin).induce C.supp)
  /-- Axiom 5: edges of colors `i` and `j` with `|i - j| ≥ 3` commute. -/
  ax5 : ∀ (i j : ℕ) (hi1 : 1 ≤ i) (hi2 : i + 1 < n) (hj1 : 1 ≤ j) (hj2 : j + 1 < n),
    (i + 3 ≤ j ∨ j + 3 ≤ i) →
    ∀ {v w u : V}, (G.edge i hi1 hi2).Adj v w → (G.edge j hj1 hj2).Adj w u →
      ∃ z : V, (G.edge j hj1 hj2).Adj v z ∧ (G.edge i hi1 hi2).Adj z u
  /-- Axiom 6: vertices in the same `{1, …, i}`-component connect via at most one `i`-edge. -/
  ax6 : ∀ (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i + 1 < n) {u v : V},
    (G.prefixEdges i hi2).Reachable u v → ReachableAtMostOneTopEdge G i hi1 hi2 u v

namespace IsDualEquivalenceGraph

variable {n : ℕ} {V W : Type*} [Fintype V] [Fintype W]

/-- The canonical involution `e_i : V → V` extracted from Axiom 1: maps `v` to its unique
`i`-neighbor if one exists, and fixes `v` otherwise. -/
noncomputable def degInvolution {G : SignedColoredGraph n V}
    (_ : IsDualEquivalenceGraph G) (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i + 1 < n) (v : V) : V :=
  @dite _ (∃ w, (G.edge i hi1 hi2).Adj v w) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ ↦ v)

theorem degInvolution_eq_of_edge {G : SignedColoredGraph n V} (hG : IsDualEquivalenceGraph G)
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i + 1 < n) {v w : V} (he : (G.edge i hi1 hi2).Adj v w) :
    hG.degInvolution i hi1 hi2 v = w := by
  have hex : ∃ u, (G.edge i hi1 hi2).Adj v u := ⟨w, he⟩
  simpa [degInvolution, hex] using (hG.ax1 i hi1 hi2 v).2 _ _ (Classical.choose_spec hex) he

theorem degInvolution_eq_self_of_not_edge {G : SignedColoredGraph n V}
    (hG : IsDualEquivalenceGraph G) {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i + 1 < n) {v : V}
    (hno : ∀ w, ¬ (G.edge i hi1 hi2).Adj v w) :
    hG.degInvolution i hi1 hi2 v = v := by
  simp [degInvolution, show ¬ ∃ w, (G.edge i hi1 hi2).Adj v w from fun ⟨w, hw⟩ ↦ hno w hw]

theorem edge_iff_ne_and_degInvolution_eq {G : SignedColoredGraph n V}
    (hG : IsDualEquivalenceGraph G) {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i + 1 < n) (v w : V) :
    (G.edge i hi1 hi2).Adj v w ↔ v ≠ w ∧ hG.degInvolution i hi1 hi2 v = w := by
  refine ⟨fun he ↦ ⟨(G.edge i hi1 hi2).ne_of_adj he, hG.degInvolution_eq_of_edge hi1 hi2 he⟩,
    fun ⟨hne, heq⟩ ↦ ?_⟩
  by_cases hex : ∃ u, (G.edge i hi1 hi2).Adj v u
  · obtain ⟨u, hu⟩ := hex; rwa [← heq, hG.degInvolution_eq_of_edge hi1 hi2 hu]
  · push Not at hex
    exact absurd (hG.degInvolution_eq_self_of_not_edge hi1 hi2 hex ▸ heq) hne

@[simp] theorem degInvolution_involutive {G : SignedColoredGraph n V}
    (hG : IsDualEquivalenceGraph G) (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i + 1 < n) (v : V) :
    hG.degInvolution i hi1 hi2 (hG.degInvolution i hi1 hi2 v) = v := by
  by_cases hex : ∃ w, (G.edge i hi1 hi2).Adj v w
  · obtain ⟨w, hw⟩ := hex
    rw [hG.degInvolution_eq_of_edge hi1 hi2 hw,
      hG.degInvolution_eq_of_edge hi1 hi2 ((G.edge i hi1 hi2).symm.symm _ _ hw)]
  · push Not at hex; simp [hG.degInvolution_eq_self_of_not_edge hi1 hi2 hex]

theorem degInvolution_eq_self_iff {G : SignedColoredGraph n V} (hG : IsDualEquivalenceGraph G)
    (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i + 1 < n) (v : V) :
    hG.degInvolution i hi1 hi2 v = v ↔
      G.sig v ⟨i - 1, by omega⟩ = G.sig v ⟨i, by omega⟩ := by
  have h1 := (hG.ax1 i hi1 hi2 v).1
  refine ⟨fun hfix ↦ ?_, fun hsig ↦ hG.degInvolution_eq_self_of_not_edge hi1 hi2 fun w hw ↦ ?_⟩
  · rcases Int.units_eq_one_or (G.sig v ⟨i - 1, by omega⟩) with ha | ha <;>
      rcases Int.units_eq_one_or (G.sig v ⟨i, by omega⟩) with hb | hb <;> first
      | exact ha.trans hb.symm
      | obtain ⟨w, hw⟩ := h1.mp (by simp [ha, hb])
        exact absurd (hfix ▸ hG.degInvolution_eq_of_edge hi1 hi2 hw)
          ((G.edge i hi1 hi2).ne_of_adj hw)
  · have hneg := hsig ▸ h1.mpr ⟨w, hw⟩
    rcases Int.units_eq_one_or (G.sig v ⟨i, by omega⟩) with h | h <;> simp [h] at hneg

theorem map_degInvolution {G : SignedColoredGraph n V} {H : SignedColoredGraph n W}
    (hG : IsDualEquivalenceGraph G) (hH : IsDualEquivalenceGraph H)
    (φ : SignedColoredGraphIso G H) (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i + 1 < n) (v : V) :
    φ (hG.degInvolution i hi1 hi2 v) = hH.degInvolution i hi1 hi2 (φ v) := by
  by_cases hex : ∃ w, (G.edge i hi1 hi2).Adj v w
  · obtain ⟨w, hw⟩ := hex
    rw [hG.degInvolution_eq_of_edge hi1 hi2 hw,
      hH.degInvolution_eq_of_edge hi1 hi2 ((φ.map_edge i hi1 hi2 v w).mpr hw)]
  · push Not at hex; rw [hG.degInvolution_eq_self_of_not_edge hi1 hi2 hex]
    exact (hH.degInvolution_eq_self_of_not_edge hi1 hi2 fun w hw ↦
      hex (φ.symm w) (by rwa [← φ.map_edge i hi1 hi2, φ.apply_symm_apply])).symm

private def isoIntervalCompEquiv {n : ℕ} {V W : Type*}
    {G : SignedColoredGraph n V} {H : SignedColoredGraph n W}
    (φ : SignedColoredGraphIso G H) {h i : ℕ} (hh : 1 ≤ h) (hi : i + 1 < n)
    {C : (H.intervalEdges h i hh hi).ConnectedComponent} {w₀ : W} (hw₀ : w₀ ∈ C.supp) :
    ((G.intervalEdges h i hh hi).connectedComponentMk (φ.symm w₀)).supp ≃ C.supp :=
  let eIso : G.intervalEdges h i hh hi ≃g H.intervalEdges h i hh hi :=
    { toEquiv := φ.toEquiv, map_rel_iff' := fun {a b} ↦ φ.map_intervalEdges hh hi a b }
  have hCeq : (H.intervalEdges h i hh hi).connectedComponentMk w₀ = C :=
    (ConnectedComponent.mem_supp_iff C w₀).mp hw₀
  { toFun := fun x ↦ ⟨φ x.1, by
      rw [ConnectedComponent.mem_supp_iff, ← hCeq, ConnectedComponent.eq]
      simpa [eIso, φ.apply_symm_apply] using eIso.reachable_iff.mpr
        (ConnectedComponent.eq.mp ((ConnectedComponent.mem_supp_iff _ x.1).mp x.2))⟩
    invFun := fun y ↦ ⟨φ.symm y.1, by
      rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
      exact eIso.reachable_iff.mp (by
        simpa [eIso, φ.apply_symm_apply] using ConnectedComponent.eq.mp
          (((ConnectedComponent.mem_supp_iff C y.1).mp y.2).trans hCeq.symm))⟩
    left_inv := fun x ↦ Subtype.ext (φ.symm_apply_apply x.1)
    right_inv := fun y ↦ Subtype.ext (φ.apply_symm_apply y.1) }

/-- Transport `IsDualEquivalenceGraph` along a `SignedColoredGraphIso`. -/
theorem ofIso {G : SignedColoredGraph n V} {H : SignedColoredGraph n W}
    (hG : IsDualEquivalenceGraph G) (φ : SignedColoredGraphIso G H) :
    IsDualEquivalenceGraph H := by
  have hlower (i : ℕ) (hi2 : i + 1 < n) (u v : V) :
      (lowerEdges H i hi2).Reachable (φ u) (φ v) ↔ (lowerEdges G i hi2).Reachable u v :=
    let eIso : lowerEdges G i hi2 ≃g lowerEdges H i hi2 :=
      { toEquiv := φ.toEquiv,
        map_rel_iff' := fun {_ _} ↦ by simp only [lowerEdges_adj, φ.map_edge] }
    eIso.reachable_iff
  refine ⟨?_, fun i hi1 hi2 u v huv ↦ by
      simpa [φ.symm.map_sig] using hG.ax2 i hi1 hi2 ((φ.symm.map_edge i hi1 hi2 u v).mpr huv),
    fun i hi1 hi2 u v huv ↦ by
      simpa [φ.symm.map_sig] using hG.ax3 i hi1 hi2 ((φ.symm.map_edge i hi1 hi2 u v).mpr huv),
    ?_, ?_, ?_, ?_⟩
  · intro i hi1 hi2 w; have hv := hG.ax1 i hi1 hi2 (φ.symm w)
    refine ⟨?_, fun w₁ w₂ h1 h2 ↦ by
      simpa using congrArg φ (hv.2 (φ.symm w₁) (φ.symm w₂)
        ((φ.symm.map_edge i hi1 hi2 w w₁).mpr h1) ((φ.symm.map_edge i hi1 hi2 w w₂).mpr h2))⟩
    rw [← φ.symm.map_sig, ← φ.symm.map_sig, hv.1]
    exact ⟨fun ⟨u, hu⟩ ↦ ⟨φ u, by simpa [φ.apply_symm_apply] using
      (φ.map_edge i hi1 hi2 (φ.symm w) u).mpr hu⟩,
      fun ⟨u, hu⟩ ↦ ⟨φ.symm u, by simpa using (φ.symm.map_edge i hi1 hi2 w u).mpr hu⟩⟩
  · intro i hi2 hin C ⟨u, v, huv⟩; obtain ⟨w₀, hw₀⟩ := C.nonempty_supp
    let f := isoIntervalCompEquiv φ (by omega : 1 ≤ i - 1) hin hw₀
    exact (hG.ax4_two i hi2 hin _ ⟨f.symm u, f.symm v, fun h ↦ huv (f.symm.injective h)⟩).congr f
      (fun _ _ ↦ by simp [f, isoIntervalCompEquiv]) (fun _ _ ↦ by simp [f, isoIntervalCompEquiv])
  · intro i hi3 hin C ⟨u, v, huv⟩; obtain ⟨w₀, hw₀⟩ := C.nonempty_supp
    let f := isoIntervalCompEquiv φ (by omega : 1 ≤ i - 2) hin hw₀
    exact (hG.ax4_three i hi3 hin _ ⟨f.symm u, f.symm v, fun h ↦ huv (f.symm.injective h)⟩).congr f
      (fun _ _ ↦ by simp [f, isoIntervalCompEquiv]) (fun _ _ ↦ by simp [f, isoIntervalCompEquiv])
      (fun _ _ ↦ by simp [f, isoIntervalCompEquiv])
  · intro i j hi1 hi2 hj1 hj2 hfar u v w huv hvw
    obtain ⟨z, h1, h2⟩ := hG.ax5 i j hi1 hi2 hj1 hj2 hfar
      ((φ.symm.map_edge i hi1 hi2 u v).mpr huv) ((φ.symm.map_edge j hj1 hj2 v w).mpr hvw)
    exact ⟨φ z,
      by simpa [φ.apply_symm_apply] using (φ.map_edge j hj1 hj2 (φ.symm u) z).mpr h1,
      by simpa [φ.apply_symm_apply] using (φ.map_edge i hi1 hi2 z (φ.symm w)).mpr h2⟩
  · intro i hi1 hi2 u v huv
    let eIso : G.prefixEdges i hi2 ≃g H.prefixEdges i hi2 :=
      { toEquiv := φ.toEquiv, map_rel_iff' := fun {a b} ↦ φ.map_prefixEdges hi2 a b }
    have hreach : (G.prefixEdges i hi2).Reachable (φ.symm u) (φ.symm v) :=
      eIso.reachable_iff.mp (by simpa [eIso, φ.apply_symm_apply] using huv)
    rcases hG.ax6 i hi1 hi2 hreach with hlow | ⟨x, y, hx, hxy, hy⟩
    · exact Or.inl (by
        simpa [φ.apply_symm_apply] using (hlower i hi2 (φ.symm u) (φ.symm v)).mpr hlow)
    · exact Or.inr ⟨φ x, φ y,
        by simpa [φ.apply_symm_apply] using (hlower i hi2 (φ.symm u) x).mpr hx,
        (φ.map_edge i hi1 hi2 x y).mpr hxy,
        by simpa [φ.apply_symm_apply] using (hlower i hi2 y (φ.symm v)).mpr hy⟩

/-- Degree restriction preserves `IsDualEquivalenceGraph`. -/
theorem restrictDegree {G : SignedColoredGraph n V} (hG : IsDualEquivalenceGraph G)
    (m : ℕ) (hm : m ≤ n) : IsDualEquivalenceGraph (G.restrictDegree m hm) :=
  ⟨fun i hi1 hi2 v ↦ hG.ax1 i hi1 (by omega) v,
   fun i hi1 hi2 _ _ hvw ↦ let ⟨h1, h2, h3⟩ := hG.ax2 i hi1 (by omega) hvw
     ⟨h1, h2, fun h hh ↦ h3 ⟨h.1, by omega⟩ hh⟩,
   fun i hi1 hi2 _ _ hvw ↦ let ⟨h1, h2⟩ := hG.ax3 i hi1 (by omega) hvw
     ⟨fun hi h ↦ h1 hi h, fun hi h ↦ h2 (by omega) h⟩,
   fun i hi2 hin C hnt ↦ hG.ax4_two i hi2 (by omega) C hnt,
   fun i hi3 hin C hnt ↦ hG.ax4_three i hi3 (by omega) C hnt,
   fun i j hi1 hi2 hj1 hj2 hfar _ _ _ h1 h2 ↦ hG.ax5 i j hi1 (by omega) hj1 (by omega) hfar h1 h2,
   fun i hi1 hi2 _ _ huv ↦ hG.ax6 i hi1 (by omega) huv⟩

private theorem walk_lift {V : Type*} {P : V → Prop} {E : SimpleGraph V}
    (hE : ∀ a b, E.Adj a b → P a → P b) {a b : V} (w : E.Walk a b) (ha : P a) :
    ∃ hb : P b, Nonempty ((E.induce {x : V | P x}).Walk ⟨a, ha⟩ ⟨b, hb⟩) := by
  induction w with
  | nil => exact ⟨ha, ⟨SimpleGraph.Walk.nil⟩⟩
  | @cons x y z hxy _ ih =>
    obtain ⟨hz, ⟨w'⟩⟩ := ih (hE x y hxy ha)
    exact ⟨hz, ⟨SimpleGraph.Walk.cons
      (show (E.induce {v : V | P v}).Adj ⟨x, ha⟩ ⟨y, _⟩ from hxy) w'⟩⟩

private def subIntervalCompEquiv {n : ℕ} {V : Type*} (G : SignedColoredGraph n V) {P : V → Prop}
    {h i : ℕ} (hh : 1 ≤ h) (hi : i + 1 < n)
    (hclosed : ∀ u v, (G.intervalEdges h i hh hi).Adj u v → P u → P v)
    {C : ((G.restrictSubgraph P).intervalEdges h i hh hi).ConnectedComponent}
    {v₀ : {x : V // P x}} (hv₀ : v₀ ∈ C.supp) :
    ((G.intervalEdges h i hh hi).connectedComponentMk v₀.1).supp ≃ C.supp :=
  have hCeq : ((G.restrictSubgraph P).intervalEdges h i hh hi).connectedComponentMk v₀ = C :=
    (ConnectedComponent.mem_supp_iff C v₀).mp hv₀
  have hmemP x (hx : x ∈ ((G.intervalEdges h i hh hi).connectedComponentMk v₀.1).supp) : P x :=
    let ⟨w⟩ := (ConnectedComponent.eq.mp ((ConnectedComponent.mem_supp_iff _ x).mp hx)).symm
    (walk_lift hclosed w v₀.2).1
  { toFun := fun x ↦ ⟨⟨x.1, hmemP x.1 x.2⟩, by
      rw [ConnectedComponent.mem_supp_iff, ← hCeq, ConnectedComponent.eq]
      obtain ⟨w⟩ := ConnectedComponent.eq.mp ((ConnectedComponent.mem_supp_iff _ x.1).mp x.2)
      exact ⟨(walk_lift hclosed w (hmemP x.1 x.2)).2.some⟩⟩
    invFun := fun y ↦ ⟨y.1.1, by
      rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
      obtain ⟨w⟩ := ConnectedComponent.eq.mp
        (((ConnectedComponent.mem_supp_iff C y.1).mp y.2).trans hCeq.symm)
      exact ⟨w.map (SimpleGraph.Embedding.induce (G := G.intervalEdges h i hh hi)
        {x : V | P x}).toHom⟩⟩
    left_inv := fun _ ↦ Subtype.ext rfl
    right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl) }

/-- Induced restriction to a union of connected components (i.e., a predicate `P` closed under all
edges of `G`) preserves `IsDualEquivalenceGraph`. -/
theorem restrictSubgraph {G : SignedColoredGraph n V} (hG : IsDualEquivalenceGraph G)
    (P : V → Prop) [DecidablePred P]
    (hclosed : ∀ i (hi1 : 1 ≤ i) (hi2 : i + 1 < n) u v,
      P u → (G.edge i hi1 hi2).Adj u v → P v) :
    IsDualEquivalenceGraph (G.restrictSubgraph P) := by
  have hclosed_int {h i : ℕ} (hh : 1 ≤ h) (hi : i + 1 < n) u v
      (he : (G.intervalEdges h i hh hi).Adj u v) (hu : P u) : P v :=
    let ⟨k, hk1, hk2, he⟩ := he
    hclosed k (le_trans hh hk1) (lt_of_le_of_lt (Nat.add_le_add_right hk2 1) hi) u v hu he
  have hclosed_low {i : ℕ} (hi2 : i + 1 < n) u v (he : (lowerEdges G i hi2).Adj u v)
      (hu : P u) : P v :=
    let ⟨k, hk1, _, he⟩ := he; hclosed k hk1 (by omega) u v hu he
  have hlow_eq (i : ℕ) (hi2 : i + 1 < n) :
      lowerEdges (G.restrictSubgraph P) i hi2 = (lowerEdges G i hi2).induce {x : V | P x} := by
    ext; rfl
  refine ⟨?_, fun i hi1 hi2 _ _ h ↦ hG.ax2 i hi1 hi2 h,
    fun i hi1 hi2 _ _ h ↦ hG.ax3 i hi1 hi2 h, ?_, ?_, ?_, ?_⟩
  · intro i hi1 hi2 v; obtain ⟨h1, h2⟩ := hG.ax1 i hi1 hi2 v.1
    refine ⟨?_, fun w₁ w₂ hw₁ hw₂ ↦ Subtype.ext (h2 w₁.1 w₂.1 hw₁ hw₂)⟩
    rw [SignedColoredGraph.restrictSubgraph_sig, SignedColoredGraph.restrictSubgraph_sig, h1]
    exact ⟨fun ⟨w, hw⟩ ↦ ⟨⟨w, hclosed i hi1 hi2 v.1 w v.2 hw⟩, hw⟩, fun ⟨w, hw⟩ ↦ ⟨w.1, hw⟩⟩
  · intro i hi2 hin C ⟨u, v, huv⟩; obtain ⟨v₀, hv₀⟩ := C.nonempty_supp
    let f := subIntervalCompEquiv G (by omega : 1 ≤ i - 1) hin (hclosed_int (by omega) hin) hv₀
    exact (hG.ax4_two i hi2 hin _ ⟨f.symm u, f.symm v, fun h ↦ huv (f.symm.injective h)⟩).congr f
      (fun _ _ ↦ Iff.rfl) (fun _ _ ↦ Iff.rfl)
  · intro i hi3 hin C ⟨u, v, huv⟩; obtain ⟨v₀, hv₀⟩ := C.nonempty_supp
    let f := subIntervalCompEquiv G (by omega : 1 ≤ i - 2) hin (hclosed_int (by omega) hin) hv₀
    exact (hG.ax4_three i hi3 hin _ ⟨f.symm u, f.symm v, fun h ↦ huv (f.symm.injective h)⟩).congr f
      (fun _ _ ↦ Iff.rfl) (fun _ _ ↦ Iff.rfl) (fun _ _ ↦ Iff.rfl)
  · intro i j hi1 hi2 hj1 hj2 hfar v w u hvw hwu
    obtain ⟨z, h1, h2⟩ := hG.ax5 i j hi1 hi2 hj1 hj2 hfar hvw hwu
    exact ⟨⟨z, hclosed j hj1 hj2 v.1 z v.2 h1⟩, h1, h2⟩
  · intro i hi1 hi2 u v ⟨w⟩
    have hpre : (G.prefixEdges i hi2).Reachable u.1 v.1 :=
      ⟨w.map (SimpleGraph.Embedding.induce (G := G.prefixEdges i hi2) {x : V | P x}).toHom⟩
    rcases hG.ax6 i hi1 hi2 hpre with hlow | ⟨x, y, ⟨wx⟩, hxy, ⟨wy⟩⟩
    · obtain ⟨wl⟩ := hlow
      exact Or.inl (by rw [hlow_eq]; exact ⟨(walk_lift (hclosed_low hi2) wl u.2).2.some⟩)
    · have hxP : P x := (walk_lift (hclosed_low hi2) wx u.2).1
      have hyP : P y := hclosed i hi1 hi2 x y hxP hxy
      exact Or.inr ⟨⟨x, hxP⟩, ⟨y, hyP⟩,
        by rw [hlow_eq]; exact ⟨(walk_lift (hclosed_low hi2) wx u.2).2.some⟩, hxy,
        by rw [hlow_eq]; exact ⟨(walk_lift (hclosed_low hi2) wy hyP).2.some⟩⟩

/-- Restricting a dual equivalence graph to any connected component of `G.allEdges` yields a
dual equivalence graph. -/
theorem restrictComponent {G : SignedColoredGraph n V} (hG : IsDualEquivalenceGraph G)
    (C : G.allEdges.ConnectedComponent) [DecidablePred (· ∈ C.supp)] :
    IsDualEquivalenceGraph (G.restrictSubgraph (· ∈ C.supp)) :=
  hG.restrictSubgraph (· ∈ C.supp) fun i hi1 hi2 u v hu huv ↦ by
    rw [ConnectedComponent.mem_supp_iff] at hu ⊢
    exact (ConnectedComponent.eq.mpr
      (show G.allEdges.Adj u v from ⟨i, hi1, hi2, huv⟩).reachable).symm.trans hu

/-- Negating all signatures preserves `IsDualEquivalenceGraph`. -/
theorem negateSig {G : SignedColoredGraph n V} (hG : IsDualEquivalenceGraph G) :
    IsDualEquivalenceGraph G.negateSig := by
  refine ⟨?_, ?_, ?_, hG.ax4_two, hG.ax4_three, hG.ax5, hG.ax6⟩
  · intro i hi1 hi2 v; obtain ⟨h1, h2⟩ := hG.ax1 i hi1 hi2 v
    exact ⟨by simpa [SignedColoredGraph.negateSig_sig, neg_eq_iff_eq_neg] using h1, h2⟩
  · intro i hi1 hi2 v w hvw; obtain ⟨h1, h2, h3⟩ := hG.ax2 i hi1 hi2 hvw
    exact ⟨by simp [h1], by simp [h2], fun h hh ↦ by simp [h3 h hh]⟩
  · intro i hi1 hi2 v w hvw; obtain ⟨h1, h2⟩ := hG.ax3 i hi1 hi2 hvw
    exact ⟨fun hi h ↦ by
        simp only [SignedColoredGraph.negateSig_sig, neg_inj] at h ⊢; exact h1 hi h,
      fun hi h ↦ by
        simp only [SignedColoredGraph.negateSig_sig, neg_inj] at h ⊢; exact h2 hi h⟩

end IsDualEquivalenceGraph

end DualEquivalenceGraph

/-! ### Standard dual equivalence graph and rigidity -/

section StandardDualEquivGraph

private theorem mem_sytDescentSet_iff_mem_sytDes {μ : YoungDiagram}
    (T : StandardYoungTableau μ) (j : Fin (μ.card - 1)) :
    j ∈ sytDescentSet T ↔ j.1 ∈ sytDes T := by
  rw [mem_sytDescentSet_iff, mem_sytDes_iff_of_lt T (by omega)]

/-- The standard dual equivalence graph of shape `μ : Nat.Partition n` on
`TauCeti.StandardYoungTableau (YoungDiagram.ofPartition μ)`: vertex signatures record the tableau
descent set `sytDescentSet T`, and `i`-colored edges join distinct pairs `{T, sytDualEquiv i T}`. -/
noncomputable def stdDualEquivGraph {n : ℕ} (μ : Nat.Partition n) :
    SignedColoredGraph n (StandardYoungTableau (YoungDiagram.ofPartition μ)) where
  sig T j := desToSig n ((sytDescentSet T).map
    (finCongr (by rw [YoungDiagram.card_ofPartition])).toEmbedding) j
  edge i hi1 hi2 :=
    { Adj T S := T ≠ S ∧
        sytDualEquiv i hi1 (by rw [YoungDiagram.card_ofPartition]; exact hi2) T = S
      symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by rw [← h, sytDualEquiv_involutive]⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }

@[simp] theorem stdDualEquivGraph_sig {n : ℕ} (μ : Nat.Partition n)
    (T : StandardYoungTableau (YoungDiagram.ofPartition μ)) (j : Fin (n - 1)) :
    (stdDualEquivGraph μ).sig T j = desToSig n ((sytDescentSet T).map
      (finCongr (by rw [YoungDiagram.card_ofPartition])).toEmbedding) j := (rfl)

@[simp] theorem stdDualEquivGraph_sigDes {n : ℕ} (μ : Nat.Partition n)
    (T : StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    (stdDualEquivGraph μ).sigDes T =
      (sytDescentSet T).map (finCongr (by rw [YoungDiagram.card_ofPartition])).toEmbedding := by
  ext j; simp

@[simp] theorem stdDualEquivGraph_edge_adj {n : ℕ} (μ : Nat.Partition n) (i : ℕ) (hi1 : 1 ≤ i)
    (hi2 : i + 1 < n) (T S : StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    ((stdDualEquivGraph μ).edge i hi1 hi2).Adj T S ↔
      T ≠ S ∧ sytDualEquiv i hi1 (by rw [YoungDiagram.card_ofPartition]; exact hi2) T = S :=
  (Iff.rfl)

private theorem mem_stdDualEquivGraph_sigDes_iff {n : ℕ} {μ : Nat.Partition n}
    (T : StandardYoungTableau (YoungDiagram.ofPartition μ)) (j : Fin (n - 1)) :
    j ∈ (stdDualEquivGraph μ).sigDes T ↔ j.1 ∈ sytDes T := by
  have hcard : (YoungDiagram.ofPartition μ).card = n := YoungDiagram.card_ofPartition μ
  rw [stdDualEquivGraph_sigDes, Finset.mem_map]
  exact ⟨fun ⟨j', hj', hjj⟩ ↦
      congrArg Fin.val hjj ▸ (mem_sytDescentSet_iff_mem_sytDes T j').mp hj',
    fun h ↦ ⟨⟨j.1, by omega⟩,
      (mem_sytDescentSet_iff_mem_sytDes T ⟨j.1, by omega⟩).mpr h, Fin.ext rfl⟩⟩

private theorem sytDualWord_reachable {μ : YoungDiagram} (E : SimpleGraph (StandardYoungTableau μ))
    {P : ℕ → Prop} (hstep : ∀ k (hk1 : 1 ≤ k) (hk2 : k + 1 < μ.card) (T), P k →
      T ≠ sytDualEquiv k hk1 hk2 T → E.Adj T (sytDualEquiv k hk1 hk2 T))
    (ls : List ℕ) (hls : ∀ k ∈ ls, P k ∧ 1 ≤ k ∧ k + 1 < μ.card) (T : StandardYoungTableau μ) :
    E.Reachable T (sytDualWord ls T) := by
  induction ls generalizing T with
  | nil => rw [sytDualWord_nil]
  | cons k ls ih =>
    obtain ⟨hPk, hk1, hk2⟩ := hls k List.mem_cons_self
    simp only [sytDualWord_cons, dite_eq_left (⟨hk1, hk2⟩ : 1 ≤ k ∧ k + 1 < μ.card)]
    have htail := ih (fun m hm ↦ hls m (List.mem_cons_of_mem _ hm)) (sytDualEquiv k hk1 hk2 T)
    by_cases hfix : T = sytDualEquiv k hk1 hk2 T
    · conv_lhs => rw [hfix]
      exact htail
    · exact (hstep k hk1 hk2 T hPk hfix).reachable.trans htail

private theorem stdDualEquivGraph_reachable_interval_iff {n : ℕ} {μ : Nat.Partition n}
    {h i : ℕ} (hh : 1 ≤ h) (hi : i + 1 < n)
    {T S : StandardYoungTableau (YoungDiagram.ofPartition μ)} :
    ((stdDualEquivGraph μ).intervalEdges h i hh hi).Reachable T S ↔
      ∃ ls : List ℕ, (∀ k ∈ ls, h ≤ k ∧ k ≤ i) ∧ sytDualWord ls T = S := by
  have hcard : (YoungDiagram.ofPartition μ).card = n := YoungDiagram.card_ofPartition μ
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => exact ⟨[], by simp, sytDualWord_nil _⟩
    | @cons a b c hab _ ih =>
      obtain ⟨k, hk1, hk2, _, hkab⟩ := hab; obtain ⟨ls, hls, hbc⟩ := ih
      have hkv : 1 ≤ k ∧ k + 1 < (YoungDiagram.ofPartition μ).card := ⟨by omega, by omega⟩
      exact ⟨k :: ls, fun m hm ↦ (List.mem_cons.mp hm).elim (fun h ↦ h ▸ ⟨hk1, hk2⟩) (hls m),
        by simp only [sytDualWord_cons, dite_eq_left hkv, hkab, hbc]⟩
  · rintro ⟨ls, hls, rfl⟩
    exact sytDualWord_reachable ((stdDualEquivGraph μ).intervalEdges h i hh hi)
      (P := fun k ↦ h ≤ k ∧ k ≤ i) (fun k _ _ _ ⟨h1, h2⟩ hne ↦ ⟨k, h1, h2, hne, rfl⟩) ls
      (fun k hk ↦ ⟨hls k hk, by have := hls k hk; omega, by have := hls k hk; omega⟩) T

private theorem fin_edge_iff {m : ℕ} {C : Type*} {E : SimpleGraph C} {F : C → C}
    {v : Fin m → C} (hinj : Function.Injective v) (hE : ∀ x y, E.Adj x y ↔ x ≠ y ∧ F x = y)
    (f : Fin m → Fin m) (hF : ∀ k, F (v k) = v (f k))
    (P : Fin m → Fin m → Prop) (hP : ∀ a b, (a ≠ b ∧ f a = b) ↔ P a b)
    (a b : Fin m) : E.Adj (v a) (v b) ↔ P a b := by
  rw [hE, hF, ne_eq, hinj.eq_iff, hinj.eq_iff]; exact hP a b

private def winSet {n m : ℕ} (a : ℕ) (hm : a + m ≤ n) (w : Equiv.Perm (Fin n)) :
    Finset (Fin n) :=
  Finset.univ.image fun j : Fin m ↦ w.symm ⟨a + j.1, by omega⟩

private theorem card_winSet {n m : ℕ} (a : ℕ) (hm : a + m ≤ n) (w : Equiv.Perm (Fin n)) :
    (winSet a hm w).card = m := by
  rw [winSet, Finset.card_image_of_injective _ fun j₁ j₂ h ↦ Fin.ext
    (by have := congrArg Fin.val (w.symm.injective h); dsimp at this; omega), Finset.card_fin]

private noncomputable def winOrd {n m : ℕ} (a : ℕ) (hm : a + m ≤ n) (w : Equiv.Perm (Fin n)) :
    Fin m → Fin m := fun j ↦
  ((winSet a hm w).orderIsoOfFin (card_winSet a hm w)).symm
    ⟨w.symm ⟨a + j.1, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩

private theorem winOrd_lt_iff {n m : ℕ} (a : ℕ) (hm : a + m ≤ n) (w : Equiv.Perm (Fin n))
    (j₁ j₂ : Fin m) :
    winOrd a hm w j₁ < winOrd a hm w j₂ ↔
      w.symm ⟨a + j₁.1, by omega⟩ < w.symm ⟨a + j₂.1, by omega⟩ := by
  rw [winOrd, winOrd, OrderIso.lt_iff_lt]; exact Subtype.mk_lt_mk

private theorem winOrd_injective {n m : ℕ} (a : ℕ) (hm : a + m ≤ n) (w : Equiv.Perm (Fin n)) :
    Function.Injective (winOrd a hm w) := fun j₁ j₂ h ↦ Fin.ext (by
  have := congrArg Fin.val (w.symm.injective (congrArg Subtype.val
    (((winSet a hm w).orderIsoOfFin (card_winSet a hm w)).symm.injective h)))
  dsimp at this; omega)

private theorem swap_mul_symm_eq {n : ℕ} (p q : Fin n) (w : Equiv.Perm (Fin n)) (x : Fin n) :
    (Equiv.swap p q * w).symm x = w.symm (Equiv.swap p q x) := by
  rw [Equiv.Perm.mul_def, Equiv.symm_trans_apply, Equiv.symm_swap]

private theorem swap_shift {n m : ℕ} (a : ℕ) (hm : a + m ≤ n) (p q u : Fin m) :
    Equiv.swap (⟨a + p.1, by omega⟩ : Fin n) ⟨a + q.1, by omega⟩ ⟨a + u.1, by omega⟩ =
      ⟨a + (Equiv.swap p q u).1, by omega⟩ := by
  apply Fin.ext; dsimp only
  by_cases hp : u = p
  · subst hp; rw [Equiv.swap_apply_left, Equiv.swap_apply_left]
  · by_cases hq : u = q
    · subst hq; rw [Equiv.swap_apply_right, Equiv.swap_apply_right]
    · rw [Equiv.swap_apply_of_ne_of_ne hp hq, Equiv.swap_apply_of_ne_of_ne
        (fun h ↦ hp (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
        (fun h ↦ hq (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))]

private theorem orderIsoOfFin_symm_heq {α : Type*} [LinearOrder α] {m : ℕ}
    {s t : Finset α} (hs : s.card = m) (ht : t.card = m) (hst : s = t)
    {x y : α} (hx : x ∈ s) (hy : y ∈ t) (hxy : x = y) :
    (s.orderIsoOfFin hs).symm ⟨x, hx⟩ = (t.orderIsoOfFin ht).symm ⟨y, hy⟩ := by
  subst hst; subst hxy; rfl

private theorem winSet_swap {n m : ℕ} (a : ℕ) (hm : a + m ≤ n) (w : Equiv.Perm (Fin n))
    (p q : Fin m) :
    winSet a hm (Equiv.swap (⟨a + p.1, by omega⟩ : Fin n) ⟨a + q.1, by omega⟩ * w) =
      winSet a hm w := by
  ext y
  simp only [winSet, Finset.mem_image, Finset.mem_univ, true_and, swap_mul_symm_eq,
    swap_shift a hm p q]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨Equiv.swap p q j, hj⟩,
    fun ⟨j, hj⟩ ↦ ⟨Equiv.swap p q j, by simpa [Equiv.swap_apply_self] using hj⟩⟩

private def invDual {m : ℕ} (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k + 1 < m) (p : Fin m → Fin m) :
    Fin m → Fin m :=
  let a := p ⟨k - 1, by omega⟩; let b := p ⟨k, by omega⟩; let c := p ⟨k + 1, hk2⟩
  if (b < a ∧ a < c) ∨ (c < a ∧ a < b) then p ∘ Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk2⟩
  else if (a < c ∧ c < b) ∨ (b < c ∧ c < a) then p ∘ Equiv.swap ⟨k - 1, by omega⟩ ⟨k, by omega⟩
  else p

private theorem winOrd_permDualEquiv {n m : ℕ} (a : ℕ) (hm : a + m ≤ n)
    (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k + 1 < m) (w : Equiv.Perm (Fin n)) :
    winOrd a hm (permDualEquiv (a + k) (by omega) (by omega) w) =
      invDual k hk1 hk2 (winOrd a hm w) := by
  have hswap (p q : Fin m) :
      winOrd a hm (Equiv.swap (⟨a + p.1, by omega⟩ : Fin n) ⟨a + q.1, by omega⟩ * w) =
        winOrd a hm w ∘ Equiv.swap p q := funext fun j ↦
    orderIsoOfFin_symm_heq _ _ (winSet_swap a hm w p q) _ _
      (by rw [swap_mul_symm_eq, swap_shift a hm p q])
  rw [permDualEquiv_def, invDual]
  have h1 : (⟨a + k - 1, by omega⟩ : Fin n) = ⟨a + (k - 1), by omega⟩ := Fin.ext (by dsimp; omega)
  have h2 : (⟨a + k + 1, by omega⟩ : Fin n) = ⟨a + (k + 1), by omega⟩ := Fin.ext (by dsimp; omega)
  simp only [h1, h2, ← winOrd_lt_iff a hm w ⟨k - 1, by omega⟩ ⟨k, by omega⟩,
    ← winOrd_lt_iff a hm w ⟨k, by omega⟩ ⟨k - 1, by omega⟩,
    ← winOrd_lt_iff a hm w ⟨k - 1, by omega⟩ ⟨k + 1, hk2⟩,
    ← winOrd_lt_iff a hm w ⟨k + 1, hk2⟩ ⟨k - 1, by omega⟩,
    ← winOrd_lt_iff a hm w ⟨k, by omega⟩ ⟨k + 1, hk2⟩,
    ← winOrd_lt_iff a hm w ⟨k + 1, hk2⟩ ⟨k, by omega⟩]
  split_ifs
  · exact hswap ⟨k, by omega⟩ ⟨k + 1, hk2⟩
  · exact hswap ⟨k - 1, by omega⟩ ⟨k, by omega⟩
  · rfl

private theorem permDualWord_win_invariants {n m : ℕ} (a : ℕ) (hm : a + m ≤ n)
    (ls : List ℕ) (w : Equiv.Perm (Fin n)) (hls : ∀ k ∈ ls, a + 1 ≤ k ∧ k ≤ a + m - 2) :
    (∀ x : Fin n, x.1 < a ∨ a + m ≤ x.1 → (permDualWord ls w).symm x = w.symm x) ∧
      winSet a hm (permDualWord ls w) = winSet a hm w := by
  induction ls generalizing w with
  | nil => rw [permDualWord_nil]; exact ⟨fun _ _ ↦ rfl, rfl⟩
  | cons k ls ih =>
    have hk := hls k List.mem_cons_self; have hkv : 1 ≤ k ∧ k + 1 < n := ⟨by omega, by omega⟩
    simp only [permDualWord_cons, dite_eq_left hkv]
    obtain ⟨hout, hset⟩ := ih (permDualEquiv k hkv.1 hkv.2 w)
      (fun j hj ↦ hls j (List.mem_cons_of_mem _ hj))
    have hsw_out (p q : Fin m) (x : Fin n) (hx : x.1 < a ∨ a + m ≤ x.1) :
        (Equiv.swap (⟨a + p.1, by omega⟩ : Fin n) ⟨a + q.1, by omega⟩ * w).symm x = w.symm x := by
      rw [swap_mul_symm_eq]; exact congrArg w.symm (Equiv.swap_apply_of_ne_of_ne
        (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
        (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega))
    have h1 : (⟨k - 1, by omega⟩ : Fin n) = ⟨a + (⟨k - 1 - a, by omega⟩ : Fin m).1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have h2 : (⟨k, by omega⟩ : Fin n) = ⟨a + (⟨k - a, by omega⟩ : Fin m).1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have h3 : (⟨k + 1, by omega⟩ : Fin n) = ⟨a + (⟨k + 1 - a, by omega⟩ : Fin m).1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    refine ⟨fun x hx ↦ ?_, ?_⟩ <;> [rw [hout x hx, permDualEquiv_def];
      rw [hset, permDualEquiv_def]] <;> split_ifs
    · rw [h2, h3]; exact hsw_out _ _ x hx
    · rw [h1, h2]; exact hsw_out _ _ x hx
    · rfl
    · rw [h2, h3]; exact winSet_swap a hm w _ _
    · rw [h1, h2]; exact winSet_swap a hm w _ _
    · rfl

private theorem winOrd_injective_on_interval {n m : ℕ} {μ : Nat.Partition n}
    (a : ℕ) (hm : a + m ≤ n) (hm3 : 3 ≤ m)
    {T S : StandardYoungTableau (YoungDiagram.ofPartition μ)}
    (hreach : ((stdDualEquivGraph μ).intervalEdges (a + 1) (a + m - 2) (by omega)
      (by omega)).Reachable T S)
    (heq : winOrd a (by rw [YoungDiagram.card_ofPartition]; exact hm) (sytReadingWord T) =
      winOrd a (by rw [YoungDiagram.card_ofPartition]; exact hm) (sytReadingWord S)) : T = S := by
  have hcard : (YoungDiagram.ofPartition μ).card = n := YoungDiagram.card_ofPartition μ
  obtain ⟨ls, hls, rfl⟩ :=
    (stdDualEquivGraph_reachable_interval_iff (by omega) (by omega)).mp hreach
  apply sytReadingWord_injective; apply Equiv.symm_bijective.injective
  obtain ⟨hout, hset⟩ := permDualWord_win_invariants a (by rw [hcard]; exact hm) ls
    (sytReadingWord T) hls
  rw [permDualWord_sytReadingWord] at heq ⊢
  ext x; by_cases hx : x.1 < a ∨ a + m ≤ x.1
  · exact congrArg Fin.val (hout x hx).symm
  · let j : Fin m := ⟨x.1 - a, by omega⟩
    have hj : (⟨a + j.1, by omega⟩ : Fin (YoungDiagram.ofPartition μ).card) = x :=
      Fin.ext (by dsimp [j]; omega)
    have hmem2 : (permDualWord ls (sytReadingWord T)).symm ⟨a + j.1, by omega⟩ ∈
        winSet a (by rw [hcard]; exact hm) (sytReadingWord T) := by
      rw [← hset]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
    let iso := (winSet a (by rw [hcard]; exact hm) (sytReadingWord T)).orderIsoOfFin
      (card_winSet a (by rw [hcard]; exact hm) (sytReadingWord T))
    have hEqj : iso.symm ⟨(sytReadingWord T).symm ⟨a + j.1, by omega⟩,
        Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩ = iso.symm ⟨_, hmem2⟩ :=
      (congrFun heq j).trans
        (orderIsoOfFin_symm_heq _ (card_winSet a (by rw [hcard]; exact hm) (sytReadingWord T))
          hset _ hmem2 rfl)
    rw [← hj]
    exact congrArg Fin.val (congrArg Subtype.val (iso.symm.injective hEqj))

private def isModel {α : Type} [BEq α] {d m : ℕ} (step : Fin d → α → α)
    (v : Fin m → α) (g : Fin d → Fin m → Fin m) : Bool :=
  (List.finRange m).all (fun x ↦ (List.finRange m).all (fun y ↦ !(x < y) || (v x != v y))) &&
  (List.finRange d).all (fun c ↦ (List.finRange m).all (fun k ↦ step c (v k) == v (g c k)))

private theorem isModel_eq_true {α : Type} [DecidableEq α] {d m : ℕ}
    {step : Fin d → α → α} {v : Fin m → α} {g : Fin d → Fin m → Fin m}
    (h : isModel step v g = true) :
    (∀ x y : Fin m, x < y → v x ≠ v y) ∧
      ∀ (c : Fin d) (k : Fin m), step c (v k) = v (g c k) := by
  simp only [isModel, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, bne_iff_ne, beq_iff_eq] at h
  exact ⟨fun x y hxy ↦ (h.1 x y).resolve_left (not_not.mpr hxy), h.2⟩

private def step3 {α : Type} [LT α] [DecidableRel ((· < ·) : α → α → Prop)]
    (a b c : α) : α × α × α :=
  if (b < a ∧ a < c) ∨ (c < a ∧ a < b) then (a, c, b)
  else if (a < c ∧ c < b) ∨ (b < c ∧ c < a) then (b, a, c) else (a, b, c)

private def step4 (k : Fin 2) (v : Fin 4 × Fin 4 × Fin 4 × Fin 4) :
    Fin 4 × Fin 4 × Fin 4 × Fin 4 :=
  let (x0, x1, x2, x3) := v
  if k = 0 then let (a, b, c) := step3 x0 x1 x2; (a, b, c, x3)
  else let (a, b, c) := step3 x1 x2 x3; (x0, a, b, c)

private def step5 (k : Fin 3) (v : Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) :
    Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5 :=
  let (x0, x1, x2, x3, x4) := v
  if k = 0 then let (a, b, c) := step3 x0 x1 x2; (a, b, c, x3, x4)
  else if k = 1 then let (a, b, c) := step3 x1 x2 x3; (x0, a, b, c, x4)
  else let (a, b, c) := step3 x2 x3 x4; (x0, x1, a, b, c)

private theorem step4_eq_invDual (k : Fin 2) (p : Fin 4 → Fin 4) :
    step4 k (p 0, p 1, p 2, p 3) =
      let q := invDual (k.1 + 1) (by omega) (by omega) p; (q 0, q 1, q 2, q 3) := by
  fin_cases k <;>
    simp only [step4, step3, invDual, Fin.isValue, Nat.reduceAdd, Nat.reduceSub, Fin.reduceFinMk,
      Fin.reduceEq, ite_true, ite_false] <;> split_ifs <;> simp [Equiv.swap_apply_def]

private theorem step5_eq_invDual (k : Fin 3) (p : Fin 5 → Fin 5) :
    step5 k (p 0, p 1, p 2, p 3, p 4) =
      let q := invDual (k.1 + 1) (by omega) (by omega) p; (q 0, q 1, q 2, q 3, q 4) := by
  fin_cases k <;>
    simp only [step5, step3, invDual, Fin.isValue, Nat.reduceAdd, Nat.reduceSub, Fin.reduceFinMk,
      Fin.reduceEq, ite_true, ite_false] <;> split_ifs <;> simp [Equiv.swap_apply_def]

private def perms4 : List (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
  (List.finRange 4).flatMap fun a ↦ (List.finRange 4).flatMap fun b ↦
  (List.finRange 4).flatMap fun c ↦ (List.finRange 4).filterMap fun d ↦
    if a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d then some (a, b, c, d) else none

private def perms5 : List (Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) :=
  (List.finRange 5).flatMap fun a ↦ (List.finRange 5).flatMap fun b ↦
  (List.finRange 5).flatMap fun c ↦ (List.finRange 5).flatMap fun d ↦
  (List.finRange 5).filterMap fun e ↦
    if a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧
        c ≠ d ∧ c ≠ e ∧ d ≠ e then some (a, b, c, d, e) else none

private theorem mem_perms4_of_inj (p : Fin 4 → Fin 4) (hp : Function.Injective p) :
    (p 0, p 1, p 2, p 3) ∈ perms4 := by
  simp only [perms4, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap,
    Option.ite_none_right_eq_some, Option.some.injEq]
  exact ⟨p 0, p 1, p 2, p 3, ⟨⟨hp.ne (by decide), hp.ne (by decide), hp.ne (by decide),
    hp.ne (by decide), hp.ne (by decide), hp.ne (by decide)⟩, rfl⟩⟩

private theorem mem_perms5_of_inj (p : Fin 5 → Fin 5) (hp : Function.Injective p) :
    (p 0, p 1, p 2, p 3, p 4) ∈ perms5 := by
  simp only [perms5, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap,
    Option.ite_none_right_eq_some, Option.some.injEq]
  exact ⟨p 0, p 1, p 2, p 3, p 4, ⟨⟨hp.ne (by decide), hp.ne (by decide), hp.ne (by decide),
    hp.ne (by decide), hp.ne (by decide), hp.ne (by decide), hp.ne (by decide), hp.ne (by decide),
    hp.ne (by decide), hp.ne (by decide)⟩, rfl⟩⟩

private def check4 (v : Fin 4 × Fin 4 × Fin 4 × Fin 4) : Bool :=
  (step4 0 v == v && step4 1 v == v) ||
  ([ [], [0], [1], [1, 0] ] : List (List (Fin 2))).any fun ls ↦
    let u := ls.foldl (fun x k ↦ step4 k x) v; let v1 := step4 0 u; let v2 := step4 1 v1
    isModel step4 ![u, v1, v2] ![ ![1, 0, 2], ![0, 2, 1] ] ||
    isModel step4 ![u, v1] ![ ![1, 0], ![1, 0] ]

private def check5 (v : Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) : Bool :=
  (step5 0 v == v && step5 1 v == v && step5 2 v == v) ||
  ([ [], [0], [1], [0, 1], [1, 0], [2, 1], [2, 0], [2, 1, 0], [0, 2, 0],
      [1, 0, 2, 0] ] : List (List (Fin 3))).any fun ls ↦
    let u := ls.foldl (fun x k ↦ step5 k x) v
    let p1 := step5 0 u; let p2 := step5 1 p1; let p3 := step5 2 p2
    let d1 := step5 0 u; let d2 := step5 2 d1; let d3 := step5 0 d2; let d4 := step5 1 d3
    let m1 := step5 1 u; let m2 := step5 0 m1; let m3 := step5 2 m1
    let m4 := step5 2 m2; let m5 := step5 1 m4
    isModel step5 ![u, p1, p2, p3] ![ ![1, 0, 2, 3], ![0, 2, 1, 3], ![0, 1, 3, 2] ] ||
    isModel step5 ![u, d1, d2, d3, d4] ![ ![1, 0, 3, 2, 4], ![1, 0, 2, 4, 3], ![0, 2, 1, 4, 3] ] ||
    isModel step5 ![u, m1, m2, m3, m4, m5]
      ![ ![0, 2, 1, 4, 3, 5], ![1, 0, 2, 3, 5, 4], ![0, 3, 4, 1, 2, 5] ]

private theorem perms4_all_check4 : perms4.all check4 = true := by decide

private theorem perms5_all_check5 : perms5.all check5 = true := by decide

private theorem intervalComp_mem {n d : ℕ} {μ : Nat.Partition n} {a : ℕ} (had : a + d + 1 < n)
    (C : ((stdDualEquivGraph μ).intervalEdges (a + 1) (a + d) (by omega) had).ConnectedComponent)
    (k : Fin d) {T : StandardYoungTableau (YoungDiagram.ofPartition μ)} (hT : T ∈ C.supp) :
    sytDualEquiv (a + k.1 + 1) (by omega) (by rw [YoungDiagram.card_ofPartition]; omega) T ∈
      C.supp := by
  have hcard : (YoungDiagram.ofPartition μ).card = n := YoungDiagram.card_ofPartition μ
  set T' := sytDualEquiv (a + k.1 + 1) (by omega) (by omega) T
  by_cases hfix : T' = T
  · rwa [hfix]
  · rw [ConnectedComponent.mem_supp_iff] at hT ⊢
    exact (ConnectedComponent.eq.mpr
      (show ((stdDualEquivGraph μ).intervalEdges (a + 1) (a + d) (by omega) had).Adj T T' from
        ⟨a + k.1 + 1, by omega, by omega, Ne.symm hfix, rfl⟩).reachable).symm.trans hT

private theorem intervalComp_closed {n d : ℕ} {μ : Nat.Partition n} {a : ℕ}
    (had : a + d + 1 < n)
    (C : ((stdDualEquivGraph μ).intervalEdges (a + 1) (a + d) (by omega) had).ConnectedComponent)
    (S : Set (StandardYoungTableau (YoungDiagram.ofPartition μ)))
    (hS : ∀ (k : Fin d) (T), T ∈ S →
      sytDualEquiv (a + k.1 + 1) (by omega) (by rw [YoungDiagram.card_ofPartition]; omega) T ∈ S)
    {T : StandardYoungTableau (YoungDiagram.ofPartition μ)} (hTS : T ∈ S) (hTC : T ∈ C.supp)
    {U : StandardYoungTableau (YoungDiagram.ofPartition μ)} (hUC : U ∈ C.supp) : U ∈ S := by
  obtain ⟨w⟩ : ((stdDualEquivGraph μ).intervalEdges (a + 1) (a + d) (by omega) had).Reachable
      T U := ConnectedComponent.eq.mp (((ConnectedComponent.mem_supp_iff C T).mp hTC).trans
    ((ConnectedComponent.mem_supp_iff C U).mp hUC).symm)
  induction w with
  | nil => exact hTS
  | @cons x y z hxy _ ih =>
    have hreach := SimpleGraph.Adj.reachable hxy; obtain ⟨k, hk1, hk2, _, hkab⟩ := hxy
    refine ih (hkab ▸ ?_) (by
      rw [ConnectedComponent.mem_supp_iff] at hTC ⊢
      exact (ConnectedComponent.eq.mpr hreach).symm.trans hTC) hUC
    simpa only [show a + (k - (a + 1)) + 1 = k by omega] using hS ⟨k - (a + 1), by omega⟩ x hTS

private theorem mkCompModel {n d m : ℕ} {μ : Nat.Partition n} {a : ℕ} {α : Type}
    [DecidableEq α] (had : a + d + 1 < n) (hm0 : 0 < m)
    (C : ((stdDualEquivGraph μ).intervalEdges (a + 1) (a + d) (by omega) had).ConnectedComponent)
    (ρ : StandardYoungTableau (YoungDiagram.ofPartition μ) → α) (step : Fin d → α → α)
    (hρ_f : ∀ (k : Fin d) T,
      ρ (sytDualEquiv (a + k.1 + 1) (by omega) (by rw [YoungDiagram.card_ofPartition]; omega) T) =
        step k (ρ T))
    (hρ_inj : ∀ {T S}, T ∈ C.supp → S ∈ C.supp → ρ T = ρ S → T = S)
    (pts : Fin m → C.supp) (v : Fin m → α) (g : Fin d → Fin m → Fin m)
    (hpts : ∀ k, ρ (pts k).1 = v k) (hmod : isModel step v g = true) :
    Function.Bijective pts ∧ ∀ (c : Fin d) (k : Fin m),
      (⟨sytDualEquiv (a + c.1 + 1) (by omega) (by rw [YoungDiagram.card_ofPartition]; omega)
        (pts k).1, intervalComp_mem had C c (pts k).2⟩ : C.supp) = pts (g c k) := by
  obtain ⟨hlt, hstep⟩ := isModel_eq_true hmod
  have hF (c : Fin d) (k : Fin m) :
      (⟨sytDualEquiv (a + c.1 + 1) (by omega) (by rw [YoungDiagram.card_ofPartition]; omega)
        (pts k).1, intervalComp_mem had C c (pts k).2⟩ : C.supp) = pts (g c k) :=
    Subtype.ext (hρ_inj (intervalComp_mem had C c (pts k).2) (pts (g c k)).2
      (by rw [hρ_f, hpts, hstep, ← hpts]))
  refine ⟨⟨fun x y h ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩, hF⟩
  · have hρ : v x = v y := by rw [← hpts, ← hpts, h]
    rcases lt_trichotomy x y with hlt' | rfl | hgt
    · exact absurd hρ (hlt x y hlt')
    · rfl
    · exact absurd hρ.symm (hlt y x hgt)
  · obtain ⟨k, hk⟩ := intervalComp_closed had C (Set.range (fun k ↦ (pts k).1))
      (fun c _ ⟨k, hk⟩ ↦ ⟨g c k, hk ▸ (congrArg Subtype.val (hF c k)).symm⟩)
      ⟨⟨0, hm0⟩, rfl⟩ (pts ⟨0, hm0⟩).2 hz
    exact ⟨k, Subtype.ext hk⟩

private theorem foldl_step_eq {α V : Type*} {d : ℕ} (f : Fin d → V → V) (ρ : V → α)
    (step : Fin d → α → α) (hρ : ∀ k T, ρ (f k T) = step k (ρ T))
    (ls : List (Fin d)) (T : V) :
    ρ (ls.foldl (fun x k ↦ f k x) T) = ls.foldl (fun x k ↦ step k x) (ρ T) := by
  induction ls generalizing T with | nil => rfl | cons k ls ih => exact (ih _).trans (by simp [hρ])

private theorem foldl_mem_supp {V : Type*} {d : ℕ} {S : Set V} (f : Fin d → V → V)
    (hf : ∀ k {T}, T ∈ S → f k T ∈ S) (ls : List (Fin d)) {T : V} (hT : T ∈ S) :
    ls.foldl (fun x k ↦ f k x) T ∈ S := by
  induction ls generalizing T with | nil => exact hT | cons k ls ih => exact ih (hf k hT)

private theorem intervalComp_supp_iff {n d : ℕ} {μ : Nat.Partition n} {h i a : ℕ}
    (hh : 1 ≤ h) (hi : i + 1 < n) (had : a + d + 1 < n) (ha1 : a + 1 = h) (ha2 : a + d = i)
    (C : ((stdDualEquivGraph μ).intervalEdges h i hh hi).ConnectedComponent)
    {T₀ : StandardYoungTableau (YoungDiagram.ofPartition μ)} (hT₀ : T₀ ∈ C.supp) (x) :
    x ∈ (((stdDualEquivGraph μ).intervalEdges (a + 1) (a + d) (by omega)
      had).connectedComponentMk T₀).supp ↔ x ∈ C.supp := by
  have hCeq : (stdDualEquivGraph μ).intervalEdges h i hh hi =
      (stdDualEquivGraph μ).intervalEdges (a + 1) (a + d) (by omega) had := by
    ext _ _; simp only [SignedColoredGraph.intervalEdges_adj, ha1, ha2]
  rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.mem_supp_iff,
    ← (ConnectedComponent.mem_supp_iff C T₀).mp hT₀, ConnectedComponent.eq,
    ConnectedComponent.eq, hCeq]

private theorem intervalComp_not_all_fixed {n d : ℕ} {μ : Nat.Partition n} {a : ℕ}
    (had : a + d + 1 < n)
    (C' : ((stdDualEquivGraph μ).intervalEdges (a + 1) (a + d) (by omega) had).ConnectedComponent)
    {T₀ : StandardYoungTableau (YoungDiagram.ofPartition μ)} (hT₀ : T₀ ∈ C'.supp)
    (hnt : ∃ u v : C'.supp, u ≠ v)
    (hfix : ∀ k : Fin d, sytDualEquiv (a + k.1 + 1) (by omega)
      (by rw [YoungDiagram.card_ofPartition]; omega) T₀ = T₀) : False := by
  have hall {U} (hU : U ∈ C'.supp) : U = T₀ :=
    intervalComp_closed had C' {z | z = T₀} (fun k z hz ↦ by
      change sytDualEquiv _ _ _ z = T₀; rw [show z = T₀ from hz]; exact hfix k) rfl hT₀ hU
  obtain ⟨u, v, huv⟩ := hnt
  exact huv (Subtype.ext ((hall u.2).trans (hall v.2).symm))

private theorem stdDualEquivGraph_ax4_two {n : ℕ} (μ : Nat.Partition n)
    (i : ℕ) (hi2 : 2 ≤ i) (hin : i + 1 < n)
    (C : ((stdDualEquivGraph μ).intervalEdges (i - 1) i (by omega) hin).ConnectedComponent)
    (hnt : ∃ u v : C.supp, u ≠ v) :
    AllowedTwoColorComponent
      (((stdDualEquivGraph μ).edge (i - 1) (by omega) (by omega)).induce C.supp)
      (((stdDualEquivGraph μ).edge i (by omega) hin).induce C.supp) := by
  have hcard : (YoungDiagram.ofPartition μ).card = n := YoungDiagram.card_ofPartition μ
  let V := StandardYoungTableau (YoungDiagram.ofPartition μ)
  let a := i - 2
  have ha1 : a + 1 = i - 1 := by omega
  have ha2 : a + 2 = i := by omega
  have ha4 : a + 4 ≤ n := by omega
  let f : Fin 2 → V → V := fun k ↦ sytDualEquiv (a + k.1 + 1) (by omega) (by omega)
  let ρ : V → Fin 4 × Fin 4 × Fin 4 × Fin 4 := fun T ↦
    let p := winOrd a (by rw [hcard]; exact ha4) (sytReadingWord T); (p 0, p 1, p 2, p 3)
  have hρ_f (k : Fin 2) (T : V) : ρ (f k T) = step4 k (ρ T) := by
    dsimp only [ρ, f]; have hk : a + k.1 + 1 = a + (k.1 + 1) := by omega
    rw [step4_eq_invDual, ← winOrd_permDualEquiv a (by rw [hcard]; exact ha4) (k.1 + 1)
      (by omega) (by omega), ← permDualEquiv_sytReadingWord]; simp only [hk]
  obtain ⟨T₀, hT₀⟩ := C.nonempty_supp
  let C' := ((stdDualEquivGraph μ).intervalEdges (a + 1) (a + 2) (by omega)
    (by omega)).connectedComponentMk T₀
  have hsupp := intervalComp_supp_iff (by omega) hin (by omega) ha1 ha2 C hT₀
  have hρ_inj {T S : V} (hT : T ∈ C'.supp) (hS : S ∈ C'.supp) (hEq : ρ T = ρ S) : T = S := by
    refine winOrd_injective_on_interval a ha4 (by decide) (ConnectedComponent.eq.mp
      (((ConnectedComponent.mem_supp_iff C' T).mp hT).trans
        ((ConnectedComponent.mem_supp_iff C' S).mp hS).symm)) (funext fun j ↦ ?_)
    fin_cases j <;> first | exact congrArg Prod.fst hEq | exact congrArg (·.2.1) hEq |
      exact congrArg (·.2.2.1) hEq | exact congrArg (·.2.2.2) hEq
  have hmem := intervalComp_mem (μ := μ) (a := a) (d := 2) (by omega) C'
  have hE (c : Fin 2) (x y : C'.supp) :
      (((stdDualEquivGraph μ).edge (a + c.1 + 1) (by omega) (by omega)).induce C'.supp).Adj x y ↔
        x ≠ y ∧ (⟨f c x.1, hmem c x.2⟩ : C'.supp) = y := by simp [f, Subtype.ext_iff]
  have hT₀' : T₀ ∈ C'.supp := (hsupp T₀).mpr hT₀
  have hchk : check4 (ρ T₀) = true := List.all_eq_true.mp perms4_all_check4 (ρ T₀)
    (mem_perms4_of_inj _ (winOrd_injective a (by rw [hcard]; exact ha4) (sytReadingWord T₀)))
  simp only [check4, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hchk
  have hres : AllowedTwoColorComponent
      (((stdDualEquivGraph μ).edge (a + 1) (by omega) (by omega)).induce C'.supp)
      (((stdDualEquivGraph μ).edge (a + 2) (by omega) (by omega)).induce C'.supp) := by
    rcases hchk with ⟨h0, h1⟩ | ⟨ls, _, hmod⟩
    · obtain ⟨u, v, huv⟩ := hnt
      exact False.elim (intervalComp_not_all_fixed (by omega) C' hT₀'
        ⟨⟨u.1, (hsupp u.1).mpr u.2⟩, ⟨v.1, (hsupp v.1).mpr v.2⟩,
          fun h ↦ huv (Subtype.ext (congrArg (fun x : C'.supp ↦ x.1) h))⟩
        fun k ↦ hρ_inj (hmem k hT₀') hT₀' ((hρ_f k T₀).trans (by fin_cases k <;> assumption)))
    · let u := ls.foldl (fun x k ↦ f k x) T₀
      have huC : u ∈ C'.supp := foldl_mem_supp f hmem ls hT₀'
      rw [← foldl_step_eq f ρ step4 hρ_f ls T₀] at hmod
      rcases hmod with hmod | hmod
      · let v1 := f 0 u; let v2 := f 1 v1
        let pts : Fin 3 → C'.supp := ![⟨u, huC⟩, ⟨v1, hmem 0 huC⟩, ⟨v2, hmem 1 (hmem 0 huC)⟩]
        obtain ⟨hbij, hF⟩ := mkCompModel (by omega) (by decide) C' ρ step4 hρ_f hρ_inj
          pts _ _ (fun k ↦ by fin_cases k <;> simp [pts, u, v1, v2, hρ_f]) hmod
        exact Or.inl ⟨Equiv.ofBijective pts hbij,
          fin_edge_iff hbij.1 (hE 0) _ (hF 0) _ (by decide),
          fin_edge_iff hbij.1 (hE 1) _ (hF 1) _ (by decide)⟩
      · let v1 := f 0 u; let pts : Fin 2 → C'.supp := ![⟨u, huC⟩, ⟨v1, hmem 0 huC⟩]
        obtain ⟨hbij, hF⟩ := mkCompModel (by omega) (by decide) C' ρ step4 hρ_f hρ_inj
          pts _ _ (fun k ↦ by fin_cases k <;> simp [pts, u, v1, hρ_f]) hmod
        exact Or.inr ⟨Equiv.ofBijective pts hbij,
          fin_edge_iff hbij.1 (hE 0) _ (hF 0) _ (by decide),
          fin_edge_iff hbij.1 (hE 1) _ (hF 1) _ (by decide)⟩
  exact hres.congr (Equiv.subtypeEquivRight hsupp)
    (fun _ _ ↦ by simp [ha1]) (fun _ _ ↦ by simp [ha2])

private theorem stdDualEquivGraph_ax4_three {n : ℕ} (μ : Nat.Partition n)
    (i : ℕ) (hi3 : 3 ≤ i) (hin : i + 1 < n)
    (C : ((stdDualEquivGraph μ).intervalEdges (i - 2) i (by omega) hin).ConnectedComponent)
    (hnt : ∃ u v : C.supp, u ≠ v) :
    AllowedThreeColorComponent
      (((stdDualEquivGraph μ).edge (i - 2) (by omega) (by omega)).induce C.supp)
      (((stdDualEquivGraph μ).edge (i - 1) (by omega) (by omega)).induce C.supp)
      (((stdDualEquivGraph μ).edge i (by omega) hin).induce C.supp) := by
  have hcard : (YoungDiagram.ofPartition μ).card = n := YoungDiagram.card_ofPartition μ
  let V := StandardYoungTableau (YoungDiagram.ofPartition μ)
  let a := i - 3
  have ha1 : a + 1 = i - 2 := by omega
  have ha2 : a + 2 = i - 1 := by omega
  have ha3 : a + 3 = i := by omega
  have ha5 : a + 5 ≤ n := by omega
  let f : Fin 3 → V → V := fun k ↦ sytDualEquiv (a + k.1 + 1) (by omega) (by omega)
  let ρ : V → Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5 := fun T ↦
    let p := winOrd a (by rw [hcard]; exact ha5) (sytReadingWord T); (p 0, p 1, p 2, p 3, p 4)
  have hρ_f (k : Fin 3) (T : V) : ρ (f k T) = step5 k (ρ T) := by
    dsimp only [ρ, f]; have hk : a + k.1 + 1 = a + (k.1 + 1) := by omega
    rw [step5_eq_invDual, ← winOrd_permDualEquiv a (by rw [hcard]; exact ha5) (k.1 + 1)
      (by omega) (by omega), ← permDualEquiv_sytReadingWord]; simp only [hk]
  obtain ⟨T₀, hT₀⟩ := C.nonempty_supp
  let C' := ((stdDualEquivGraph μ).intervalEdges (a + 1) (a + 3) (by omega)
    (by omega)).connectedComponentMk T₀
  have hsupp := intervalComp_supp_iff (by omega) hin (by omega) ha1 ha3 C hT₀
  have hρ_inj {T S : V} (hT : T ∈ C'.supp) (hS : S ∈ C'.supp) (hEq : ρ T = ρ S) : T = S := by
    refine winOrd_injective_on_interval a ha5 (by decide) (ConnectedComponent.eq.mp
      (((ConnectedComponent.mem_supp_iff C' T).mp hT).trans
        ((ConnectedComponent.mem_supp_iff C' S).mp hS).symm)) (funext fun j ↦ ?_)
    fin_cases j <;> first | exact congrArg Prod.fst hEq | exact congrArg (·.2.1) hEq |
      exact congrArg (·.2.2.1) hEq | exact congrArg (·.2.2.2.1) hEq |
      exact congrArg (·.2.2.2.2) hEq
  have hmem := intervalComp_mem (μ := μ) (a := a) (d := 3) (by omega) C'
  have hE (c : Fin 3) (x y : C'.supp) :
      (((stdDualEquivGraph μ).edge (a + c.1 + 1) (by omega) (by omega)).induce C'.supp).Adj x y ↔
        x ≠ y ∧ (⟨f c x.1, hmem c x.2⟩ : C'.supp) = y := by simp [f, Subtype.ext_iff]
  have hT₀' : T₀ ∈ C'.supp := (hsupp T₀).mpr hT₀
  have hchk : check5 (ρ T₀) = true := List.all_eq_true.mp perms5_all_check5 (ρ T₀)
    (mem_perms5_of_inj _ (winOrd_injective a (by rw [hcard]; exact ha5) (sytReadingWord T₀)))
  simp only [check5, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hchk
  have hres : AllowedThreeColorComponent
      (((stdDualEquivGraph μ).edge (a + 1) (by omega) (by omega)).induce C'.supp)
      (((stdDualEquivGraph μ).edge (a + 2) (by omega) (by omega)).induce C'.supp)
      (((stdDualEquivGraph μ).edge (a + 3) (by omega) (by omega)).induce C'.supp) := by
    rcases hchk with ⟨⟨h0, h1⟩, h2⟩ | ⟨ls, _, hmod⟩
    · obtain ⟨u, v, huv⟩ := hnt
      exact False.elim (intervalComp_not_all_fixed (by omega) C' hT₀'
        ⟨⟨u.1, (hsupp u.1).mpr u.2⟩, ⟨v.1, (hsupp v.1).mpr v.2⟩,
          fun h ↦ huv (Subtype.ext (congrArg (fun x : C'.supp ↦ x.1) h))⟩
        fun k ↦ hρ_inj (hmem k hT₀') hT₀' ((hρ_f k T₀).trans (by fin_cases k <;> assumption)))
    · let u := ls.foldl (fun x k ↦ f k x) T₀
      have huC : u ∈ C'.supp := foldl_mem_supp f hmem ls hT₀'
      rw [← foldl_step_eq f ρ step5 hρ_f ls T₀] at hmod
      rcases hmod with (hmod | hmod) | hmod
      · let p1 := f 0 u; let p2 := f 1 p1; let p3 := f 2 p2
        let pts : Fin 4 → C'.supp := ![⟨u, huC⟩, ⟨p1, hmem 0 huC⟩,
          ⟨p2, hmem 1 (hmem 0 huC)⟩, ⟨p3, hmem 2 (hmem 1 (hmem 0 huC))⟩]
        obtain ⟨hbij, hF⟩ := mkCompModel (by omega) (by decide) C' ρ step5 hρ_f hρ_inj
          pts _ _ (fun k ↦ by fin_cases k <;> simp [pts, u, p1, p2, p3, hρ_f]) hmod
        exact Or.inl ⟨Equiv.ofBijective pts hbij,
          fin_edge_iff hbij.1 (hE 0) _ (hF 0) _ (by decide),
          fin_edge_iff hbij.1 (hE 1) _ (hF 1) _ (by decide),
          fin_edge_iff hbij.1 (hE 2) _ (hF 2) _ (by decide)⟩
      · let d1 := f 0 u; let d2 := f 2 d1; let d3 := f 0 d2; let d4 := f 1 d3
        let pts : Fin 5 → C'.supp := ![⟨u, huC⟩, ⟨d1, hmem 0 huC⟩,
          ⟨d2, hmem 2 (hmem 0 huC)⟩, ⟨d3, hmem 0 (hmem 2 (hmem 0 huC))⟩,
          ⟨d4, hmem 1 (hmem 0 (hmem 2 (hmem 0 huC)))⟩]
        obtain ⟨hbij, hF⟩ := mkCompModel (by omega) (by decide) C' ρ step5 hρ_f hρ_inj
          pts _ _ (fun k ↦ by fin_cases k <;> simp [pts, u, d1, d2, d3, d4, hρ_f]) hmod
        exact Or.inr (Or.inl ⟨Equiv.ofBijective pts hbij,
          fin_edge_iff hbij.1 (hE 0) _ (hF 0) _ (by decide),
          fin_edge_iff hbij.1 (hE 1) _ (hF 1) _ (by decide),
          fin_edge_iff hbij.1 (hE 2) _ (hF 2) _ (by decide)⟩)
      · let m1 := f 1 u; let m2 := f 0 m1; let m3 := f 2 m1
        let m4 := f 2 m2; let m5 := f 1 m4
        let pts : Fin 6 → C'.supp := ![⟨u, huC⟩, ⟨m1, hmem 1 huC⟩,
          ⟨m2, hmem 0 (hmem 1 huC)⟩, ⟨m3, hmem 2 (hmem 1 huC)⟩,
          ⟨m4, hmem 2 (hmem 0 (hmem 1 huC))⟩, ⟨m5, hmem 1 (hmem 2 (hmem 0 (hmem 1 huC)))⟩]
        obtain ⟨hbij, hF⟩ := mkCompModel (by omega) (by decide) C' ρ step5 hρ_f hρ_inj
          pts _ _ (fun k ↦ by fin_cases k <;> simp [pts, u, m1, m2, m3, m4, m5, hρ_f]) hmod
        exact Or.inr (Or.inr ⟨Equiv.ofBijective pts hbij,
          fin_edge_iff hbij.1 (hE 0) _ (hF 0) _ (by decide),
          fin_edge_iff hbij.1 (hE 1) _ (hF 1) _ (by decide),
          fin_edge_iff hbij.1 (hE 2) _ (hF 2) _ (by decide)⟩)
  exact hres.congr (Equiv.subtypeEquivRight hsupp)
    (fun _ _ ↦ by simp [ha1]) (fun _ _ ↦ by simp [ha2]) (fun _ _ ↦ by simp [ha3])

private theorem std_sig_neg_iff {n : ℕ} {μ : Nat.Partition n}
    (T S : StandardYoungTableau (YoungDiagram.ofPartition μ)) (j k : Fin (n - 1)) :
    (stdDualEquivGraph μ).sig T j = -(stdDualEquivGraph μ).sig S k ↔
      (j.1 ∈ sytDes T ↔ k.1 ∉ sytDes S) := by
  rw [SignedColoredGraph.sig_eq_neg_iff, mem_stdDualEquivGraph_sigDes_iff,
    mem_stdDualEquivGraph_sigDes_iff]

/-- The standard dual equivalence graph of any partition shape `μ` is a dual equivalence graph. -/
theorem isDualEquivalenceGraph_stdDualEquivGraph {n : ℕ} (μ : Nat.Partition n) :
    IsDualEquivalenceGraph (stdDualEquivGraph μ) := by
  have hcard : (YoungDiagram.ofPartition μ).card = n := YoungDiagram.card_ofPartition μ
  have hnot_iff {P Q : Prop} (h : P ↔ ¬Q) : Q ↔ ¬P :=
    ⟨fun hq hp ↦ (h.mp hp) hq, fun hnp ↦ Classical.byContradiction fun hnq ↦ hnp (h.mpr hnq)⟩
  refine ⟨?_, ?_, ?_, stdDualEquivGraph_ax4_two μ, stdDualEquivGraph_ax4_three μ, ?_, ?_⟩
  · intro i hi1 hi2 T
    refine ⟨?_, fun _ _ ⟨_, h1⟩ ⟨_, h2⟩ ↦ h1.symm.trans h2⟩
    rw [std_sig_neg_iff]; constructor
    · intro hneg
      have hne : sytDualEquiv i hi1 (by omega) T ≠ T := fun hfix ↦ by
        have h := (sytDualEquiv_eq_self_iff i hi1 (by omega) T).mp hfix
        by_cases hm : i - 1 ∈ sytDes T <;> by_cases hm' : i ∈ sytDes T <;> simp_all
      exact ⟨sytDualEquiv i hi1 (by omega) T, hne.symm, rfl⟩
    · rintro ⟨_, hTS, rfl⟩
      have h := (sytDualEquiv_eq_self_iff i hi1 (by omega) T).not.mp (Ne.symm hTS)
      by_cases hm : i - 1 ∈ sytDes T <;> by_cases hm' : i ∈ sytDes T <;> simp_all
  · intro i hi1 hi2 T _ ⟨hne, rfl⟩
    have hflip := sytDualEquiv_des_flip i hi1 (by omega) (Ne.symm hne)
    refine ⟨(std_sig_neg_iff ..).mpr (hnot_iff hflip.1),
      (std_sig_neg_iff ..).mpr (hnot_iff hflip.2), fun h hh ↦ by
        rw [SignedColoredGraph.sig_eq_iff, mem_stdDualEquivGraph_sigDes_iff,
          mem_stdDualEquivGraph_sigDes_iff]
        exact (sytDualEquiv_des_eq_of_far i hi1 (by omega) T hh).symm⟩
  · intro i hi1 hi2 T _ ⟨hne, rfl⟩
    refine ⟨fun hi hflip ↦ ?_, fun hi hflip ↦ ?_⟩
    · rw [std_sig_neg_iff] at hflip ⊢
      have heq := (sytDualEquiv_des_pred_ne_iff i hi (by omega) (Ne.symm hne)).mp (hnot_iff hflip)
      have h := (sytDualEquiv_eq_self_iff (i - 1) (by omega) (by omega) T).not.mp
        (heq ▸ Ne.symm hne)
      simp only [show i - 1 - 1 = i - 2 by omega] at h
      by_cases h1 : i - 2 ∈ sytDes T <;> by_cases h2 : i - 1 ∈ sytDes T <;> simp_all
    · rw [std_sig_neg_iff] at hflip ⊢
      have heq := (sytDualEquiv_des_succ_ne_iff i hi1 (by omega) (Ne.symm hne)).mp (hnot_iff hflip)
      have h := (sytDualEquiv_eq_self_iff (i + 1) (by omega) (by omega) T).not.mp
        (heq ▸ Ne.symm hne)
      simp only [show i + 1 - 1 = i by omega] at h
      by_cases h1 : i + 1 ∈ sytDes T <;> by_cases h2 : i ∈ sytDes T <;> simp_all
  · intro i j hi1 hi2 hj1 hj2 hfar T _ _ ⟨hTS, rfl⟩ ⟨hSU, rfl⟩
    refine ⟨sytDualEquiv j hj1 (by omega) T, ⟨fun hfix ↦ hSU ?_, rfl⟩,
      ⟨fun hfix ↦ hTS ?_, sytDualEquiv_comm_of_far i j hi1 (by omega) hj1 (by omega) hfar T⟩⟩
    · rw [← sytDualEquiv_comm_of_far i j hi1 (by omega) hj1 (by omega) hfar T, ← hfix]
    · have := congrArg (sytDualEquiv j hj1 (by omega)) hfix
      rwa [sytDualEquiv_involutive, sytDualEquiv_involutive] at this
  · intro i hi1 hi2 T S hTS
    have hlow_reach ls (hls : ∀ k ∈ ls, 1 ≤ k ∧ k < i) U :
        (lowerEdges (stdDualEquivGraph μ) i hi2).Reachable U (sytDualWord ls U) :=
      sytDualWord_reachable (lowerEdges (stdDualEquivGraph μ) i hi2) (P := fun k ↦ 1 ≤ k ∧ k < i)
        (fun k _ _ _ ⟨h1, h2⟩ hne ↦ ⟨k, h1, h2, hne, rfl⟩) ls
        (fun k hk ↦ ⟨hls k hk, (hls k hk).1, by have := hls k hk; omega⟩) U
    obtain ⟨ls', hls', hcnt, heq⟩ := sytDualEquiv_interval_minimal le_rfl hi1 (by omega)
      ((stdDualEquivGraph_reachable_interval_iff le_rfl hi2).mp hTS)
    by_cases hi : i ∈ ls'
    · obtain ⟨ls₁, ls₂, rfl⟩ := List.append_of_mem hi
      have hcnt' : ls₁.count i + (1 + ls₂.count i) ≤ 1 := by
        simpa [List.count_append, List.count_cons_self, Nat.add_comm] using hcnt
      have h1 k (hk : k ∈ ls₁) : 1 ≤ k ∧ k < i := by
        have hne : k ≠ i := fun h ↦ by have := List.count_pos_iff.mpr (h ▸ hk); omega
        have := hls' k (List.mem_append_left _ hk); omega
      have h2 k (hk : k ∈ ls₂) : 1 ≤ k ∧ k < i := by
        have hne : k ≠ i := fun h ↦ by have := List.count_pos_iff.mpr (h ▸ hk); omega
        have := hls' k (List.mem_append_right _ (List.mem_cons_of_mem _ hk)); omega
      have hv : 1 ≤ i ∧ i + 1 < (YoungDiagram.ofPartition μ).card := ⟨hi1, by omega⟩
      rw [sytDualWord_append, sytDualWord_cons, dite_eq_left hv] at heq
      let x := sytDualWord ls₁ T
      by_cases hfix : x = sytDualEquiv i hv.1 hv.2 x
      · left; rw [← heq, ← hfix]; exact (hlow_reach ls₁ h1 T).trans (hlow_reach ls₂ h2 x)
      · exact Or.inr ⟨x, sytDualEquiv i hv.1 hv.2 x, hlow_reach ls₁ h1 T,
          ⟨hfix, rfl⟩, heq ▸ hlow_reach ls₂ h2 (sytDualEquiv i hv.1 hv.2 x)⟩
    · left; rw [← heq]
      exact hlow_reach ls' (fun k hk ↦ by
        have hne : k ≠ i := fun h ↦ hi (h ▸ hk); have := hls' k hk; omega) T

@[simp] theorem degInvolution_stdDualEquivGraph {n : ℕ} (μ : Nat.Partition n)
    (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i + 1 < n)
    (T : StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    (isDualEquivalenceGraph_stdDualEquivGraph μ).degInvolution i hi1 hi2 T =
      sytDualEquiv i hi1 (by rw [YoungDiagram.card_ofPartition]; exact hi2) T := by
  by_cases hfix : sytDualEquiv i hi1 (by rw [YoungDiagram.card_ofPartition]; exact hi2) T = T
  · rw [hfix]; exact (isDualEquivalenceGraph_stdDualEquivGraph μ).degInvolution_eq_self_of_not_edge
      hi1 hi2 fun S ⟨hne, heq⟩ ↦ hne (heq.symm.trans hfix).symm
  · exact (isDualEquivalenceGraph_stdDualEquivGraph μ).degInvolution_eq_of_edge hi1 hi2
      ⟨Ne.symm hfix, rfl⟩

/-- The underlying graph `(stdDualEquivGraph μ).allEdges` is connected for every partition `μ`. -/
theorem stdDualEquivGraph_connected {n : ℕ} (μ : Nat.Partition n) :
    (stdDualEquivGraph μ).allEdges.Connected where
  preconnected T S := by
    have hcard : (YoungDiagram.ofPartition μ).card = n := YoungDiagram.card_ofPartition μ
    obtain ⟨ls, hls, rfl⟩ := sytDualEquiv_connected (YoungDiagram.ofPartition μ) T S
    exact sytDualWord_reachable (stdDualEquivGraph μ).allEdges (P := fun _ ↦ True)
      (fun k hk1 hk2 _ _ hne ↦ ⟨k, hk1, by omega, hne, rfl⟩) ls
      (fun k hk ↦ ⟨trivial, hls k hk⟩) T
  nonempty := ⟨StandardYoungTableau.rowSuperstandard (YoungDiagram.ofPartition μ)⟩

private theorem iso_rowSuperstandard_comp {n : ℕ} {α β : Nat.Partition n}
    (ψ : SignedColoredGraphIso (stdDualEquivGraph α) (stdDualEquivGraph β)) :
    descentSetToComp (YoungDiagram.ofPartition β).card
      (sytDescentSet (ψ (StandardYoungTableau.rowSuperstandard (YoungDiagram.ofPartition α)))) =
      rowLengthsComp (YoungDiagram.ofPartition α) := by
  let T₀ := StandardYoungTableau.rowSuperstandard (YoungDiagram.ofPartition α)
  have hdes : (sytDescentSet (ψ T₀)).map
      (finCongr (by rw [YoungDiagram.card_ofPartition])).toEmbedding =
      (sytDescentSet T₀).map (finCongr (by rw [YoungDiagram.card_ofPartition])).toEmbedding := by
    simpa only [stdDualEquivGraph_sigDes] using ψ.map_sigDes T₀
  rw [← descentSetToComp_map_finCongr (YoungDiagram.card_ofPartition β), hdes,
    descentSetToComp_map_finCongr (YoungDiagram.card_ofPartition α),
    descentSetToComp_rowSuperstandard]

/-- Shape uniqueness for standard dual equivalence graphs: any isomorphism between
`stdDualEquivGraph μ` and `stdDualEquivGraph ν` forces `μ = ν`. -/
theorem stdDualEquivGraph_iso_eq_shape {n : ℕ} {μ ν : Nat.Partition n}
    (φ : SignedColoredGraphIso (stdDualEquivGraph μ) (stdDualEquivGraph ν)) : μ = ν := by
  have hdom {α β : Nat.Partition n}
      (ψ : SignedColoredGraphIso (stdDualEquivGraph α) (stdDualEquivGraph β)) : β.Dominates α := by
    rw [← compDominates_rowLengthsComp_ofPartition_iff, ← iso_rowSuperstandard_comp ψ]
    exact compDominates_rowSuperstandard _
  exact (hdom φ.symm).antisymm (hdom φ)

/-- Automorphism rigidity for standard dual equivalence graphs: the only automorphism of
`stdDualEquivGraph μ` is the identity isomorphism. -/
theorem stdDualEquivGraph_aut_eq_refl {n : ℕ} (μ : Nat.Partition n)
    (φ : SignedColoredGraphIso (stdDualEquivGraph μ) (stdDualEquivGraph μ)) :
    φ = SignedColoredGraphIso.refl (stdDualEquivGraph μ) := by
  let T₀ := StandardYoungTableau.rowSuperstandard (YoungDiagram.ofPartition μ)
  have hfix0 : φ T₀ = T₀ := by
    rw [← compDominates_rowSuperstandard_eq_iff, iso_rowSuperstandard_comp φ]
  have hcomm (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i + 1 < (YoungDiagram.ofPartition μ).card) (T) :
      φ (sytDualEquiv i hi1 hi2 T) = sytDualEquiv i hi1 hi2 (φ T) := by
    have hi2' : i + 1 < n := by rwa [← YoungDiagram.card_ofPartition μ]
    simpa using (isDualEquivalenceGraph_stdDualEquivGraph μ).map_degInvolution
      (isDualEquivalenceGraph_stdDualEquivGraph μ) φ i hi1 hi2' T
  have hword : ∀ (ls : List ℕ) (T), φ (sytDualWord ls T) = sytDualWord ls (φ T) := by
    intro ls; induction ls with
    | nil => intro T; rw [sytDualWord_nil, sytDualWord_nil]
    | cons k ls ih =>
      intro T; simp only [sytDualWord_cons]
      split_ifs with hk
      · rw [ih, hcomm k hk.1 hk.2 T]
      · exact ih T
  ext T
  obtain ⟨ls, _, rfl⟩ := sytDualEquiv_connected (YoungDiagram.ofPartition μ) T₀ T
  rw [hword, hfix0, SignedColoredGraphIso.refl_apply]

/-- Two standard dual equivalence graphs `stdDualEquivGraph μ` and `stdDualEquivGraph ν` are
isomorphic if and only if `μ = ν`. -/
theorem stdDualEquivGraph_iso_iff {n : ℕ} {μ ν : Nat.Partition n} :
    Nonempty (SignedColoredGraphIso (stdDualEquivGraph μ) (stdDualEquivGraph ν)) ↔ μ = ν :=
  ⟨fun ⟨φ⟩ ↦ stdDualEquivGraph_iso_eq_shape φ, fun h ↦ h ▸ ⟨SignedColoredGraphIso.refl _⟩⟩

/-- The automorphism type of `stdDualEquivGraph μ` is a subsingleton (contains only `refl`). -/
theorem stdDualEquivGraph_aut_subsingleton {n : ℕ} (μ : Nat.Partition n) :
    Subsingleton (SignedColoredGraphIso (stdDualEquivGraph μ) (stdDualEquivGraph μ)) where
  allEq φ ψ := by rw [stdDualEquivGraph_aut_eq_refl μ φ, stdDualEquivGraph_aut_eq_refl μ ψ]

end StandardDualEquivGraph

/-! ### Non-vacuity witnesses -/

section Witnesses

/-- Nontrivial witness for `IsDualEquivalenceGraph`: the standard dual equivalence graph of shape
`(2, 1)` has `Nontrivial` vertex type and satisfies all six dual equivalence graph axioms. -/
theorem isDualEquivalenceGraph_nontrivial_witness :
    ∃ (n : ℕ) (V : Type) (_ : Fintype V) (_ : Nontrivial V) (G : SignedColoredGraph n V),
      IsDualEquivalenceGraph G := by
  let μ : Nat.Partition 3 := TauCeti.Nat.Partition.singletonSecondRow 1
  have hrow : 1 < (YoungDiagram.ofPartition μ).rowLen 0 := by
    rw [YoungDiagram.rowLen_ofPartition, TauCeti.Nat.Partition.sort_parts_singletonSecondRow]
    decide
  have hcol : 1 < (YoungDiagram.ofPartition μ).colLen 0 := by
    rw [YoungDiagram.colLen_zero_ofPartition, TauCeti.Nat.Partition.singletonSecondRow_parts]
    decide
  exact ⟨3, StandardYoungTableau (YoungDiagram.ofPartition μ), inferInstance,
    ⟨⟨StandardYoungTableau.rowSuperstandard _, StandardYoungTableau.colSuperstandard _,
      StandardYoungTableau.rowSuperstandard_ne_colSuperstandard hrow hcol⟩⟩,
    stdDualEquivGraph μ, isDualEquivalenceGraph_stdDualEquivGraph μ⟩

/-- Negative witness for `IsDualEquivalenceGraph`: a degree-3 edgeless graph on `Fin 2` whose
vertices have alternating signature `(1, -1)` fails Axiom 1. -/
theorem not_isDualEquivalenceGraph_witness :
    ∃ (n : ℕ) (V : Type) (_ : Fintype V) (_ : Nontrivial V) (G : SignedColoredGraph n V),
      ¬ IsDualEquivalenceGraph G := by
  let G : SignedColoredGraph 3 (Fin 2) :=
    { sig := fun _ j ↦ if j.1 = 0 then 1 else -1, edge := fun _ _ _ ↦ ⊥ }
  refine ⟨3, Fin 2, inferInstance, inferInstance, G, fun hG ↦ ?_⟩
  obtain ⟨_, hw⟩ := (hG.ax1 1 le_rfl (by decide) 0).1.mp (by decide); exact hw

end Witnesses

end DualEquivalence
