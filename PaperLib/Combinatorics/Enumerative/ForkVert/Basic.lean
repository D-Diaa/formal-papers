/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases

/-!
# Two-Arm Fork and Diamond Graphs

This module defines the two-arm vertex carrier `PaperLib.SimpleGraph.ForkVert` and the four
parameterized fork and diamond graphs $F^{(1)}_{m,n}, F^{(2)}_{m,n}, F^{(3)}_{m,n}, F^{(4)}_{m,n}$
on $2 + m + n$ vertices:

1. **Vertex carrier and symmetries**: the inductive vertex type `PaperLib.SimpleGraph.ForkVert m n`
   representing $\{x_1, x_2\} \sqcup \{y_1, \dots, y_m\} \sqcup \{z_1, \dots, z_n\}$, its
   canonical equivalence `PaperLib.SimpleGraph.forkVertEquivSum` with `Fin 2 ⊕ Fin m ⊕ Fin n`,
   finiteness and cardinality evaluations (`2 + m + n`), and the arm-swapping involution
   `PaperLib.SimpleGraph.forkVertSwap`.
2. **Fork and diamond graphs**: the four graphs `PaperLib.SimpleGraph.forkGraph1`–
   `PaperLib.SimpleGraph.forkGraph4`, decidability of adjacency, complete case-split adjacency
   simplification lemmas, spanning subgraph inclusions $F^{(1)}_{m,n} \le F^{(2)}_{m,n}$ and
   $F^{(3)}_{m,n} \le F^{(4)}_{m,n}$, arm-swapping graph isomorphisms
   $F^{(k)}_{m,n} \simeq_g F^{(k)}_{n,m}$, connectedness criteria, and monotonicity of
   induced-subgraph containment in both arm lengths via `PaperLib.SimpleGraph.forkVertCastLE`.
3. **Induced-copy builders**: the vertex assignment `PaperLib.SimpleGraph.forkVertMap`, injectivity
   and adjacency criteria, and induced-embedding constructors
   `PaperLib.SimpleGraph.forkGraph1Embedding`–`PaperLib.SimpleGraph.forkGraph4Embedding` into any
   ambient simple graph `G`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `PaperLib.SimpleGraph.ForkVert`, `PaperLib.SimpleGraph.instInhabitedForkVert`,
  `PaperLib.SimpleGraph.forkVertEquivSum`, `PaperLib.SimpleGraph.instFintypeForkVert`,
  `PaperLib.SimpleGraph.forkVertSwap`: two-arm fork vertex carrier, sum equivalence, finiteness,
  and arm-swapping involution.
- `PaperLib.SimpleGraph.forkGraph1`, `PaperLib.SimpleGraph.forkGraph2`,
  `PaperLib.SimpleGraph.forkGraph3`, `PaperLib.SimpleGraph.forkGraph4`: the four parameterized
  fork and diamond graphs on `ForkVert m n`.
- `PaperLib.SimpleGraph.forkVertCastLE`, `PaperLib.SimpleGraph.forkVertMap`,
  `PaperLib.SimpleGraph.forkGraph1Embedding`–`PaperLib.SimpleGraph.forkGraph4Embedding`:
  prefix vertex inclusions and induced-copy constructors into arbitrary simple graphs.

## Main results

- `PaperLib.SimpleGraph.card_forkVert`, `PaperLib.SimpleGraph.natCard_forkVert`,
  `PaperLib.SimpleGraph.forkVertSwap_symm`: vertex cardinality `2 + m + n` and symmetry involution.
- `PaperLib.SimpleGraph.forkGraph1_le_forkGraph2`,
  `PaperLib.SimpleGraph.forkGraph3_le_forkGraph4`,
  `PaperLib.SimpleGraph.forkGraph1SymmIso`–`PaperLib.SimpleGraph.forkGraph4SymmIso`:
  spanning subgraph inclusions and arm-swapping graph isomorphisms.
- `PaperLib.SimpleGraph.connected_forkGraph1`–`PaperLib.SimpleGraph.connected_forkGraph4`,
  `PaperLib.SimpleGraph.connected_forkGraph3_of_pos_right`,
  `PaperLib.SimpleGraph.connected_forkGraph4_of_pos_right`: connectedness of
  $F^{(1)}_{m,n}$–$F^{(4)}_{m,n}$.
- `PaperLib.SimpleGraph.forkGraph1_indContained_of_le`–
  `PaperLib.SimpleGraph.forkGraph4_indContained_of_le`,
  `PaperLib.SimpleGraph.forkVertMap_injective`, `PaperLib.SimpleGraph.forkVertMap_adj_iff`:
  monotonicity of induced-subgraph containment and induced-embedding criteria.

## References

* [R. Diestel, *Graph Theory*][diestel2025] (2025), 6th ed., Graduate Texts in Mathematics
  **173**, Springer, Chapter 1 (The Basics), doi:10.1007/978-3-662-70107-2.

## Tags

fork graph, diamond graph, path graph, induced subgraph, graph embedding
-/

public section

open _root_.SimpleGraph

namespace PaperLib.SimpleGraph

/-! ### 1. Vertex Carrier `ForkVert` and Symmetry Equivalence -/

section ForkVert

/-- Vertex carrier $\{x_1, x_2\} \sqcup \{y_1, \dots, y_m\} \sqcup \{z_1, \dots, z_n\}$
(`0`-indexed) for the four fork and diamond graphs $F^{(1)}_{m,n}$–$F^{(4)}_{m,n}$. -/
inductive ForkVert (m n : ℕ) : Type
  /-- Head vertices `.x 0` ($x_1$) and `.x 1` ($x_2$). -/
  | x : Fin 2 → ForkVert m n
  /-- First path-arm vertices `.y i` ($y_{i+1}$ for $0 \le i < m$). -/
  | y : Fin m → ForkVert m n
  /-- Second path-arm vertices `.z j` ($z_{j+1}$ for $0 \le j < n$). -/
  | z : Fin n → ForkVert m n
  deriving DecidableEq

/-- Default inhabitant `.x 0` of `ForkVert m n`. -/
instance instInhabitedForkVert (m n : ℕ) : Inhabited (ForkVert m n) := ⟨.x 0⟩

/-- Canonical equivalence between `ForkVert m n` and `Fin 2 ⊕ Fin m ⊕ Fin n`. -/
@[expose] def forkVertEquivSum (m n : ℕ) : ForkVert m n ≃ Fin 2 ⊕ Fin m ⊕ Fin n where
  toFun | .x a => Sum.inl a | .y i => Sum.inr (Sum.inl i) | .z j => Sum.inr (Sum.inr j)
  invFun | Sum.inl a => .x a | Sum.inr (Sum.inl i) => .y i | Sum.inr (Sum.inr j) => .z j
  left_inv u := by cases u <;> rfl
  right_inv s := by rcases s with a | (i | j) <;> rfl

/-- Definitional unfolding of `forkVertEquivSum`. -/
lemma forkVertEquivSum_def (m n : ℕ) (u : ForkVert m n) :
    forkVertEquivSum m n u = match u with
      | .x a => Sum.inl a | .y i => Sum.inr (Sum.inl i) | .z j => Sum.inr (Sum.inr j) := rfl

section EquivSimp

variable {m n : ℕ}

@[simp, grind =] lemma forkVertEquivSum_x (a : Fin 2) :
    forkVertEquivSum m n (.x a) = Sum.inl a := rfl

@[simp, grind =] lemma forkVertEquivSum_y (i : Fin m) :
    forkVertEquivSum m n (.y i) = Sum.inr (Sum.inl i) := rfl

@[simp, grind =] lemma forkVertEquivSum_z (j : Fin n) :
    forkVertEquivSum m n (.z j) = Sum.inr (Sum.inr j) := rfl

@[simp, grind =] lemma forkVertEquivSum_symm_inl (a : Fin 2) :
    (forkVertEquivSum m n).symm (Sum.inl a) = .x a := rfl

@[simp, grind =] lemma forkVertEquivSum_symm_inr_inl (i : Fin m) :
    (forkVertEquivSum m n).symm (Sum.inr (Sum.inl i)) = .y i := rfl

@[simp, grind =] lemma forkVertEquivSum_symm_inr_inr (j : Fin n) :
    (forkVertEquivSum m n).symm (Sum.inr (Sum.inr j)) = .z j := rfl

end EquivSimp

/-- `Fintype` instance on `ForkVert m n` induced by `forkVertEquivSum`. -/
instance instFintypeForkVert (m n : ℕ) : Fintype (ForkVert m n) :=
  Fintype.ofEquiv (Fin 2 ⊕ Fin m ⊕ Fin n) (forkVertEquivSum m n).symm

/-- `ForkVert m n` has cardinality `2 + m + n`. -/
@[simp] theorem card_forkVert (m n : ℕ) : Fintype.card (ForkVert m n) = 2 + m + n := by
  rw [Fintype.card_congr (forkVertEquivSum m n)]
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

/-- `Nat.card (ForkVert m n)` equals `2 + m + n`. -/
theorem natCard_forkVert (m n : ℕ) : Nat.card (ForkVert m n) = 2 + m + n := by
  rw [Nat.card_eq_fintype_card, card_forkVert]

/-- Arm-swapping equivalence between `ForkVert m n` and `ForkVert n m`. -/
@[expose] def forkVertSwap (m n : ℕ) : ForkVert m n ≃ ForkVert n m where
  toFun | .x a => .x a | .y i => .z i | .z j => .y j
  invFun | .x a => .x a | .y j => .z j | .z i => .y i
  left_inv u := by cases u <;> rfl
  right_inv u := by cases u <;> rfl

/-- Definitional unfolding of `forkVertSwap`. -/
lemma forkVertSwap_def (m n : ℕ) (u : ForkVert m n) :
    forkVertSwap m n u = match u with
      | .x a => .x a | .y i => .z i | .z j => .y j := rfl

@[simp, grind =] lemma forkVertSwap_x {m n : ℕ} (a : Fin 2) :
    forkVertSwap m n (.x a) = .x a := rfl

@[simp, grind =] lemma forkVertSwap_y {m n : ℕ} (i : Fin m) :
    forkVertSwap m n (.y i) = .z i := rfl

@[simp, grind =] lemma forkVertSwap_z {m n : ℕ} (j : Fin n) :
    forkVertSwap m n (.z j) = .y j := rfl

@[simp] lemma forkVertSwap_symm (m n : ℕ) :
    (forkVertSwap m n).symm = forkVertSwap n m := by
  ext u
  cases u <;> rfl

end ForkVert

/-! ### 2. The Four Fork and Diamond Graphs $F^{(1)}_{m,n}$–$F^{(4)}_{m,n}$ -/

section ForkGraphs

/-- The fork graph $F^{(1)}_{m,n}$ on `ForkVert m n`, with edges $\{x_1 x_2, x_1 y_1, x_1 z_1\}$
and induced path arms $y_1 \cdots y_m$ and $z_1 \cdots z_n$. -/
@[expose] def forkGraph1 (m n : ℕ) : SimpleGraph (ForkVert m n) where
  Adj u v := match u, v with
    | .x a, .x b => a ≠ b | .x a, .y i | .y i, .x a => a = 0 ∧ i.val = 0
    | .x a, .z j | .z j, .x a => a = 0 ∧ j.val = 0 | .y i, .y i' => (pathGraph m).Adj i i'
    | .z j, .z j' => (pathGraph n).Adj j j' | .y _, .z _ | .z _, .y _ => False
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> first | exact h.symm | exact h⟩
  loopless := ⟨fun u h ↦ by cases u <;> exact absurd rfl (by first | exact h | exact h.ne)⟩

/-- The triangular fork graph $F^{(2)}_{m,n}$ obtained from $F^{(1)}_{m,n}$ by adding $y_1 z_1$. -/
@[expose] def forkGraph2 (m n : ℕ) : SimpleGraph (ForkVert m n) where
  Adj u v := match u, v with
    | .x a, .x b => a ≠ b | .x a, .y i | .y i, .x a => a = 0 ∧ i.val = 0
    | .x a, .z j | .z j, .x a => a = 0 ∧ j.val = 0 | .y i, .y i' => (pathGraph m).Adj i i'
    | .z j, .z j' => (pathGraph n).Adj j j'
    | .y i, .z j | .z j, .y i => i.val = 0 ∧ j.val = 0
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> first | exact h.symm | exact h⟩
  loopless := ⟨fun u h ↦ by cases u <;> exact absurd rfl (by first | exact h | exact h.ne)⟩

/-- The four-cycle fork graph $F^{(3)}_{m,n}$ on `ForkVert m n`, with edges
$\{x_1 y_1, x_1 z_1, x_2 y_1, x_2 z_1\}$ and induced arms $y_1 \cdots y_m$, $z_1 \cdots z_n$. -/
@[expose] def forkGraph3 (m n : ℕ) : SimpleGraph (ForkVert m n) where
  Adj u v := match u, v with
    | .x _, .x _ => False | .x _, .y i | .y i, .x _ => i.val = 0
    | .x _, .z j | .z j, .x _ => j.val = 0 | .y i, .y i' => (pathGraph m).Adj i i'
    | .z j, .z j' => (pathGraph n).Adj j j' | .y _, .z _ | .z _, .y _ => False
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> first | exact h.symm | exact h⟩
  loopless := ⟨fun u h ↦ by cases u <;> first | exact h | exact h.ne rfl⟩

/-- The diamond fork graph $F^{(4)}_{m,n}$ obtained from $F^{(3)}_{m,n}$ by adding $y_1 z_1$. -/
@[expose] def forkGraph4 (m n : ℕ) : SimpleGraph (ForkVert m n) where
  Adj u v := match u, v with
    | .x _, .x _ => False | .x _, .y i | .y i, .x _ => i.val = 0
    | .x _, .z j | .z j, .x _ => j.val = 0 | .y i, .y i' => (pathGraph m).Adj i i'
    | .z j, .z j' => (pathGraph n).Adj j j'
    | .y i, .z j | .z j, .y i => i.val = 0 ∧ j.val = 0
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> first | exact h.symm | exact h⟩
  loopless := ⟨fun u h ↦ by cases u <;> first | exact h | exact h.ne rfl⟩

/-- Definitional unfolding of adjacency in `forkGraph1`. -/
lemma forkGraph1_def (m n : ℕ) (u v : ForkVert m n) :
    (forkGraph1 m n).Adj u v = match u, v with
      | .x a, .x b => a ≠ b | .x a, .y i | .y i, .x a => a = 0 ∧ i.val = 0
      | .x a, .z j | .z j, .x a => a = 0 ∧ j.val = 0 | .y i, .y i' => (pathGraph m).Adj i i'
      | .z j, .z j' => (pathGraph n).Adj j j' | .y _, .z _ | .z _, .y _ => False := rfl

/-- Definitional unfolding of adjacency in `forkGraph2`. -/
lemma forkGraph2_def (m n : ℕ) (u v : ForkVert m n) :
    (forkGraph2 m n).Adj u v = match u, v with
      | .x a, .x b => a ≠ b | .x a, .y i | .y i, .x a => a = 0 ∧ i.val = 0
      | .x a, .z j | .z j, .x a => a = 0 ∧ j.val = 0 | .y i, .y i' => (pathGraph m).Adj i i'
      | .z j, .z j' => (pathGraph n).Adj j j'
      | .y i, .z j | .z j, .y i => i.val = 0 ∧ j.val = 0 := rfl

/-- Definitional unfolding of adjacency in `forkGraph3`. -/
lemma forkGraph3_def (m n : ℕ) (u v : ForkVert m n) :
    (forkGraph3 m n).Adj u v = match u, v with
      | .x _, .x _ => False | .x _, .y i | .y i, .x _ => i.val = 0
      | .x _, .z j | .z j, .x _ => j.val = 0 | .y i, .y i' => (pathGraph m).Adj i i'
      | .z j, .z j' => (pathGraph n).Adj j j' | .y _, .z _ | .z _, .y _ => False := rfl

/-- Definitional unfolding of adjacency in `forkGraph4`. -/
lemma forkGraph4_def (m n : ℕ) (u v : ForkVert m n) :
    (forkGraph4 m n).Adj u v = match u, v with
      | .x _, .x _ => False | .x _, .y i | .y i, .x _ => i.val = 0
      | .x _, .z j | .z j, .x _ => j.val = 0 | .y i, .y i' => (pathGraph m).Adj i i'
      | .z j, .z j' => (pathGraph n).Adj j j'
      | .y i, .z j | .z j, .y i => i.val = 0 ∧ j.val = 0 := rfl

/-- Decidability of adjacency in `forkGraph1 m n`. -/
instance instDecidableRelForkGraph1Adj (m n : ℕ) :
    DecidableRel (forkGraph1 m n).Adj := fun u v ↦ by
  have h := Eq.to_iff (forkGraph1_def m n u v)
  cases u <;> cases v <;> exact decidable_of_iff' _ h

/-- Decidability of adjacency in `forkGraph2 m n`. -/
instance instDecidableRelForkGraph2Adj (m n : ℕ) :
    DecidableRel (forkGraph2 m n).Adj := fun u v ↦ by
  have h := Eq.to_iff (forkGraph2_def m n u v)
  cases u <;> cases v <;> exact decidable_of_iff' _ h

/-- Decidability of adjacency in `forkGraph3 m n`. -/
instance instDecidableRelForkGraph3Adj (m n : ℕ) :
    DecidableRel (forkGraph3 m n).Adj := fun u v ↦ by
  have h := Eq.to_iff (forkGraph3_def m n u v)
  cases u <;> cases v <;> exact decidable_of_iff' _ h

/-- Decidability of adjacency in `forkGraph4 m n`. -/
instance instDecidableRelForkGraph4Adj (m n : ℕ) :
    DecidableRel (forkGraph4 m n).Adj := fun u v ↦ by
  have h := Eq.to_iff (forkGraph4_def m n u v)
  cases u <;> cases v <;> exact decidable_of_iff' _ h

section AdjSimp

variable {m n : ℕ}

@[simp, grind =] lemma forkGraph1_adj_x_x (a b : Fin 2) :
    (forkGraph1 m n).Adj (.x a) (.x b) ↔ a ≠ b := Iff.rfl

@[simp, grind =] lemma forkGraph1_adj_x_y (a : Fin 2) (i : Fin m) :
    (forkGraph1 m n).Adj (.x a) (.y i) ↔ a = 0 ∧ i.val = 0 := Iff.rfl

@[simp, grind =] lemma forkGraph1_adj_y_x (i : Fin m) (a : Fin 2) :
    (forkGraph1 m n).Adj (.y i) (.x a) ↔ a = 0 ∧ i.val = 0 := Iff.rfl

@[simp, grind =] lemma forkGraph1_adj_x_z (a : Fin 2) (j : Fin n) :
    (forkGraph1 m n).Adj (.x a) (.z j) ↔ a = 0 ∧ j.val = 0 := Iff.rfl

@[simp, grind =] lemma forkGraph1_adj_z_x (j : Fin n) (a : Fin 2) :
    (forkGraph1 m n).Adj (.z j) (.x a) ↔ a = 0 ∧ j.val = 0 := Iff.rfl

@[simp, grind =] lemma forkGraph1_adj_y_y (i i' : Fin m) :
    (forkGraph1 m n).Adj (.y i) (.y i') ↔ (pathGraph m).Adj i i' := Iff.rfl

@[simp, grind =] lemma forkGraph1_adj_z_z (j j' : Fin n) :
    (forkGraph1 m n).Adj (.z j) (.z j') ↔ (pathGraph n).Adj j j' := Iff.rfl

@[simp] lemma forkGraph1_adj_y_z (i : Fin m) (j : Fin n) :
    ¬ (forkGraph1 m n).Adj (.y i) (.z j) := fun h ↦ h

@[simp] lemma forkGraph1_adj_z_y (j : Fin n) (i : Fin m) :
    ¬ (forkGraph1 m n).Adj (.z j) (.y i) := fun h ↦ h

@[simp, grind =] lemma forkGraph2_adj_x_x (a b : Fin 2) :
    (forkGraph2 m n).Adj (.x a) (.x b) ↔ a ≠ b := Iff.rfl

@[simp, grind =] lemma forkGraph2_adj_x_y (a : Fin 2) (i : Fin m) :
    (forkGraph2 m n).Adj (.x a) (.y i) ↔ a = 0 ∧ i.val = 0 := Iff.rfl

@[simp, grind =] lemma forkGraph2_adj_y_x (i : Fin m) (a : Fin 2) :
    (forkGraph2 m n).Adj (.y i) (.x a) ↔ a = 0 ∧ i.val = 0 := Iff.rfl

@[simp, grind =] lemma forkGraph2_adj_x_z (a : Fin 2) (j : Fin n) :
    (forkGraph2 m n).Adj (.x a) (.z j) ↔ a = 0 ∧ j.val = 0 := Iff.rfl

@[simp, grind =] lemma forkGraph2_adj_z_x (j : Fin n) (a : Fin 2) :
    (forkGraph2 m n).Adj (.z j) (.x a) ↔ a = 0 ∧ j.val = 0 := Iff.rfl

@[simp, grind =] lemma forkGraph2_adj_y_y (i i' : Fin m) :
    (forkGraph2 m n).Adj (.y i) (.y i') ↔ (pathGraph m).Adj i i' := Iff.rfl

@[simp, grind =] lemma forkGraph2_adj_z_z (j j' : Fin n) :
    (forkGraph2 m n).Adj (.z j) (.z j') ↔ (pathGraph n).Adj j j' := Iff.rfl

@[simp, grind =] lemma forkGraph2_adj_y_z (i : Fin m) (j : Fin n) :
    (forkGraph2 m n).Adj (.y i) (.z j) ↔ i.val = 0 ∧ j.val = 0 := Iff.rfl

@[simp, grind =] lemma forkGraph2_adj_z_y (j : Fin n) (i : Fin m) :
    (forkGraph2 m n).Adj (.z j) (.y i) ↔ i.val = 0 ∧ j.val = 0 := Iff.rfl

@[simp] lemma forkGraph3_adj_x_x (a b : Fin 2) :
    ¬ (forkGraph3 m n).Adj (.x a) (.x b) := fun h ↦ h

@[simp, grind =] lemma forkGraph3_adj_x_y (a : Fin 2) (i : Fin m) :
    (forkGraph3 m n).Adj (.x a) (.y i) ↔ i.val = 0 := Iff.rfl

@[simp, grind =] lemma forkGraph3_adj_y_x (i : Fin m) (a : Fin 2) :
    (forkGraph3 m n).Adj (.y i) (.x a) ↔ i.val = 0 := Iff.rfl

@[simp, grind =] lemma forkGraph3_adj_x_z (a : Fin 2) (j : Fin n) :
    (forkGraph3 m n).Adj (.x a) (.z j) ↔ j.val = 0 := Iff.rfl

@[simp, grind =] lemma forkGraph3_adj_z_x (j : Fin n) (a : Fin 2) :
    (forkGraph3 m n).Adj (.z j) (.x a) ↔ j.val = 0 := Iff.rfl

@[simp, grind =] lemma forkGraph3_adj_y_y (i i' : Fin m) :
    (forkGraph3 m n).Adj (.y i) (.y i') ↔ (pathGraph m).Adj i i' := Iff.rfl

@[simp, grind =] lemma forkGraph3_adj_z_z (j j' : Fin n) :
    (forkGraph3 m n).Adj (.z j) (.z j') ↔ (pathGraph n).Adj j j' := Iff.rfl

@[simp] lemma forkGraph3_adj_y_z (i : Fin m) (j : Fin n) :
    ¬ (forkGraph3 m n).Adj (.y i) (.z j) := fun h ↦ h

@[simp] lemma forkGraph3_adj_z_y (j : Fin n) (i : Fin m) :
    ¬ (forkGraph3 m n).Adj (.z j) (.y i) := fun h ↦ h

@[simp] lemma forkGraph4_adj_x_x (a b : Fin 2) :
    ¬ (forkGraph4 m n).Adj (.x a) (.x b) := fun h ↦ h

@[simp, grind =] lemma forkGraph4_adj_x_y (a : Fin 2) (i : Fin m) :
    (forkGraph4 m n).Adj (.x a) (.y i) ↔ i.val = 0 := Iff.rfl

@[simp, grind =] lemma forkGraph4_adj_y_x (i : Fin m) (a : Fin 2) :
    (forkGraph4 m n).Adj (.y i) (.x a) ↔ i.val = 0 := Iff.rfl

@[simp, grind =] lemma forkGraph4_adj_x_z (a : Fin 2) (j : Fin n) :
    (forkGraph4 m n).Adj (.x a) (.z j) ↔ j.val = 0 := Iff.rfl

@[simp, grind =] lemma forkGraph4_adj_z_x (j : Fin n) (a : Fin 2) :
    (forkGraph4 m n).Adj (.z j) (.x a) ↔ j.val = 0 := Iff.rfl

@[simp, grind =] lemma forkGraph4_adj_y_y (i i' : Fin m) :
    (forkGraph4 m n).Adj (.y i) (.y i') ↔ (pathGraph m).Adj i i' := Iff.rfl

@[simp, grind =] lemma forkGraph4_adj_z_z (j j' : Fin n) :
    (forkGraph4 m n).Adj (.z j) (.z j') ↔ (pathGraph n).Adj j j' := Iff.rfl

@[simp, grind =] lemma forkGraph4_adj_y_z (i : Fin m) (j : Fin n) :
    (forkGraph4 m n).Adj (.y i) (.z j) ↔ i.val = 0 ∧ j.val = 0 := Iff.rfl

@[simp, grind =] lemma forkGraph4_adj_z_y (j : Fin n) (i : Fin m) :
    (forkGraph4 m n).Adj (.z j) (.y i) ↔ i.val = 0 ∧ j.val = 0 := Iff.rfl

end AdjSimp

/-- $F^{(1)}_{m,n}$ is a spanning subgraph of $F^{(2)}_{m,n}$. -/
theorem forkGraph1_le_forkGraph2 (m n : ℕ) : forkGraph1 m n ≤ forkGraph2 m n := by
  intro u v h
  cases u <;> cases v <;> simp_all

/-- $F^{(3)}_{m,n}$ is a spanning subgraph of $F^{(4)}_{m,n}$. -/
theorem forkGraph3_le_forkGraph4 (m n : ℕ) : forkGraph3 m n ≤ forkGraph4 m n := by
  intro u v h
  cases u <;> cases v <;> simp_all

/-- Symmetry isomorphism $F^{(1)}_{m,n} \simeq_g F^{(1)}_{n,m}$ swapping the two path arms. -/
@[expose] def forkGraph1SymmIso (m n : ℕ) : forkGraph1 m n ≃g forkGraph1 n m where
  toEquiv := forkVertSwap m n
  map_rel_iff' {u v} := by cases u <;> cases v <;> simp

/-- Symmetry isomorphism $F^{(2)}_{m,n} \simeq_g F^{(2)}_{n,m}$ swapping the two path arms. -/
@[expose] def forkGraph2SymmIso (m n : ℕ) : forkGraph2 m n ≃g forkGraph2 n m where
  toEquiv := forkVertSwap m n
  map_rel_iff' {u v} := by cases u <;> cases v <;> first | exact Iff.rfl | exact and_comm

/-- Symmetry isomorphism $F^{(3)}_{m,n} \simeq_g F^{(3)}_{n,m}$ swapping the two path arms. -/
@[expose] def forkGraph3SymmIso (m n : ℕ) : forkGraph3 m n ≃g forkGraph3 n m where
  toEquiv := forkVertSwap m n
  map_rel_iff' {u v} := by cases u <;> cases v <;> simp

/-- Symmetry isomorphism $F^{(4)}_{m,n} \simeq_g F^{(4)}_{n,m}$ swapping the two path arms. -/
@[expose] def forkGraph4SymmIso (m n : ℕ) : forkGraph4 m n ≃g forkGraph4 n m where
  toEquiv := forkVertSwap m n
  map_rel_iff' {u v} := by cases u <;> cases v <;> first | exact Iff.rfl | exact and_comm

@[simp] lemma forkGraph1SymmIso_apply {m n : ℕ} (u : ForkVert m n) :
    forkGraph1SymmIso m n u = forkVertSwap m n u := rfl

@[simp] lemma forkGraph2SymmIso_apply {m n : ℕ} (u : ForkVert m n) :
    forkGraph2SymmIso m n u = forkVertSwap m n u := rfl

@[simp] lemma forkGraph3SymmIso_apply {m n : ℕ} (u : ForkVert m n) :
    forkGraph3SymmIso m n u = forkVertSwap m n u := rfl

@[simp] lemma forkGraph4SymmIso_apply {m n : ℕ} (u : ForkVert m n) :
    forkGraph4SymmIso m n u = forkVertSwap m n u := rfl

@[simp] lemma forkGraph1SymmIso_symm (m n : ℕ) :
    (forkGraph1SymmIso m n).symm = forkGraph1SymmIso n m := by
  ext u
  cases u <;> rfl

@[simp] lemma forkGraph2SymmIso_symm (m n : ℕ) :
    (forkGraph2SymmIso m n).symm = forkGraph2SymmIso n m := by
  ext u
  cases u <;> rfl

@[simp] lemma forkGraph3SymmIso_symm (m n : ℕ) :
    (forkGraph3SymmIso m n).symm = forkGraph3SymmIso n m := by
  ext u
  cases u <;> rfl

@[simp] lemma forkGraph4SymmIso_symm (m n : ℕ) :
    (forkGraph4SymmIso m n).symm = forkGraph4SymmIso n m := by
  ext u
  cases u <;> rfl

private lemma reachable_arm_of_adj_zero {V : Type*} {G : SimpleGraph V} {x₀ : V} {k : ℕ}
    (emb : Fin k → V) (hadj : ∀ a b : Fin k, (pathGraph k).Adj a b → G.Adj (emb a) (emb b))
    (hx₀ : ∀ i : Fin k, i.val = 0 → G.Adj x₀ (emb i)) (i : Fin k) : G.Reachable x₀ (emb i) :=
  let hom : pathGraph k →g G := ⟨emb, fun h ↦ hadj _ _ h⟩
  let i₀ : Fin k := ⟨0, Nat.zero_lt_of_lt i.isLt⟩
  (Adj.reachable (hx₀ i₀ rfl)).trans ((preconnected_pathGraph k i₀ i).map hom)

/-- Every fork graph $F^{(1)}_{m,n}$ is connected. -/
theorem connected_forkGraph1 (m n : ℕ) : (forkGraph1 m n).Connected := by
  have h : ∀ u : ForkVert m n, (forkGraph1 m n).Reachable (.x 0) u := fun u ↦ by
    cases u with
    | x a => fin_cases a <;> [exact Reachable.refl _; exact Adj.reachable (by simp)]
    | y i =>
      exact reachable_arm_of_adj_zero (G := forkGraph1 m n) (x₀ := .x 0) ForkVert.y
        (fun _ _ h ↦ h) (fun _ h ↦ ⟨rfl, h⟩) i
    | z j =>
      exact reachable_arm_of_adj_zero (G := forkGraph1 m n) (x₀ := .x 0) ForkVert.z
        (fun _ _ h ↦ h) (fun _ h ↦ ⟨rfl, h⟩) j
  exact ⟨fun u v ↦ (h u).symm.trans (h v)⟩

/-- Every triangular fork graph $F^{(2)}_{m,n}$ is connected. -/
theorem connected_forkGraph2 (m n : ℕ) : (forkGraph2 m n).Connected :=
  (connected_forkGraph1 m n).mono (forkGraph1_le_forkGraph2 m n)

/-- The four-cycle fork graph $F^{(3)}_{m,n}$ is connected when `1 ≤ m`. -/
theorem connected_forkGraph3 {m n : ℕ} (hm : 1 ≤ m) : (forkGraph3 m n).Connected := by
  have h : ∀ u : ForkVert m n, (forkGraph3 m n).Reachable (.x 0) u := fun u ↦ by
    cases u with
    | x a =>
      fin_cases a
      · exact Reachable.refl _
      · exact (Adj.reachable (G := forkGraph3 m n) (u := .x 0) (v := .y ⟨0, hm⟩) rfl).trans
          (Adj.reachable (G := forkGraph3 m n) (u := .y ⟨0, hm⟩) (v := .x 1) rfl)
    | y i =>
      exact reachable_arm_of_adj_zero (G := forkGraph3 m n) (x₀ := .x 0) ForkVert.y
        (fun _ _ h ↦ h) (fun _ h ↦ h) i
    | z j =>
      exact reachable_arm_of_adj_zero (G := forkGraph3 m n) (x₀ := .x 0) ForkVert.z
        (fun _ _ h ↦ h) (fun _ h ↦ h) j
  exact ⟨fun u v ↦ (h u).symm.trans (h v)⟩

/-- The four-cycle fork graph $F^{(3)}_{m,n}$ is connected when `1 ≤ n`. -/
theorem connected_forkGraph3_of_pos_right {m n : ℕ} (hn : 1 ≤ n) : (forkGraph3 m n).Connected :=
  (forkGraph3SymmIso n m).connected_iff.mp (connected_forkGraph3 hn)

/-- The diamond fork graph $F^{(4)}_{m,n}$ is connected when `1 ≤ m`. -/
theorem connected_forkGraph4 {m n : ℕ} (hm : 1 ≤ m) : (forkGraph4 m n).Connected :=
  (connected_forkGraph3 hm).mono (forkGraph3_le_forkGraph4 m n)

/-- The diamond fork graph $F^{(4)}_{m,n}$ is connected when `1 ≤ n`. -/
theorem connected_forkGraph4_of_pos_right {m n : ℕ} (hn : 1 ≤ n) : (forkGraph4 m n).Connected :=
  (connected_forkGraph3_of_pos_right hn).mono (forkGraph3_le_forkGraph4 m n)

/-- Vertex-level prefix inclusion `ForkVert m₁ n₁ ↪ ForkVert m₂ n₂` for `m₁ ≤ m₂` and `n₁ ≤ n₂`. -/
@[expose] def forkVertCastLE {m₁ n₁ m₂ n₂ : ℕ} (hm : m₁ ≤ m₂) (hn : n₁ ≤ n₂) :
    ForkVert m₁ n₁ ↪ ForkVert m₂ n₂ where
  toFun | .x a => .x a | .y i => .y (Fin.castLE hm i) | .z j => .z (Fin.castLE hn j)
  inj' u v huv := by
    cases u <;> cases v <;> simp only [ForkVert.x.injEq, ForkVert.y.injEq, ForkVert.z.injEq,
      Fin.castLE_inj, reduceCtorEq] at huv
    all_goals subst huv; rfl

/-- Definitional unfolding of `forkVertCastLE`. -/
lemma forkVertCastLE_def {m₁ n₁ m₂ n₂ : ℕ} (hm : m₁ ≤ m₂) (hn : n₁ ≤ n₂)
    (u : ForkVert m₁ n₁) :
    forkVertCastLE hm hn u = match u with
      | .x a => .x a | .y i => .y (Fin.castLE hm i) | .z j => .z (Fin.castLE hn j) := rfl

@[simp] lemma forkVertCastLE_x {m₁ n₁ m₂ n₂ : ℕ} (hm : m₁ ≤ m₂) (hn : n₁ ≤ n₂) (a : Fin 2) :
    forkVertCastLE hm hn (.x a) = .x a := rfl

@[simp] lemma forkVertCastLE_y {m₁ n₁ m₂ n₂ : ℕ} (hm : m₁ ≤ m₂) (hn : n₁ ≤ n₂) (i : Fin m₁) :
    forkVertCastLE hm hn (.y i) = .y (Fin.castLE hm i) := rfl

@[simp] lemma forkVertCastLE_z {m₁ n₁ m₂ n₂ : ℕ} (hm : m₁ ≤ m₂) (hn : n₁ ≤ n₂) (j : Fin n₁) :
    forkVertCastLE hm hn (.z j) = .z (Fin.castLE hn j) := rfl

private lemma pathGraph_adj_castLE {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (a b : Fin k₁) :
    (pathGraph k₂).Adj (Fin.castLE hk a) (Fin.castLE hk b) ↔ (pathGraph k₁).Adj a b := by
  simp [pathGraph_adj]

/-- Monotonicity of induced-subgraph containment for $F^{(1)}_{m,n}$ in both arm lengths. -/
@[gcongr]
theorem forkGraph1_indContained_of_le {m₁ n₁ m₂ n₂ : ℕ} (hm : m₁ ≤ m₂) (hn : n₁ ≤ n₂) :
    forkGraph1 m₁ n₁ ⊴ forkGraph1 m₂ n₂ :=
  ⟨⟨forkVertCastLE hm hn, by intro u v; cases u <;> cases v <;> simp [pathGraph_adj_castLE]⟩⟩

/-- Monotonicity of induced-subgraph containment for $F^{(2)}_{m,n}$ in both arm lengths. -/
@[gcongr]
theorem forkGraph2_indContained_of_le {m₁ n₁ m₂ n₂ : ℕ} (hm : m₁ ≤ m₂) (hn : n₁ ≤ n₂) :
    forkGraph2 m₁ n₁ ⊴ forkGraph2 m₂ n₂ :=
  ⟨⟨forkVertCastLE hm hn, by intro u v; cases u <;> cases v <;> simp [pathGraph_adj_castLE]⟩⟩

/-- Monotonicity of induced-subgraph containment for $F^{(3)}_{m,n}$ in both arm lengths. -/
@[gcongr]
theorem forkGraph3_indContained_of_le {m₁ n₁ m₂ n₂ : ℕ} (hm : m₁ ≤ m₂) (hn : n₁ ≤ n₂) :
    forkGraph3 m₁ n₁ ⊴ forkGraph3 m₂ n₂ :=
  ⟨⟨forkVertCastLE hm hn, by intro u v; cases u <;> cases v <;> simp [pathGraph_adj_castLE]⟩⟩

/-- Monotonicity of induced-subgraph containment for $F^{(4)}_{m,n}$ in both arm lengths. -/
@[gcongr]
theorem forkGraph4_indContained_of_le {m₁ n₁ m₂ n₂ : ℕ} (hm : m₁ ≤ m₂) (hn : n₁ ≤ n₂) :
    forkGraph4 m₁ n₁ ⊴ forkGraph4 m₂ n₂ :=
  ⟨⟨forkVertCastLE hm hn, by intro u v; cases u <;> cases v <;> simp [pathGraph_adj_castLE]⟩⟩

-- Sharpness of the arm-positivity hypothesis in `connected_forkGraph3` and `connected_forkGraph4`.
example : ¬ (forkGraph3 0 0).Connected := by
  intro ⟨h⟩
  obtain ⟨w⟩ := h (.x 0) (.x 1)
  cases w with
  | @cons _ y _ hadj _ =>
    cases y with
    | x b => exact hadj
    | y i => exact Fin.elim0 i
    | z j => exact Fin.elim0 j

example : ¬ (forkGraph4 0 0).Connected := by
  intro ⟨h⟩
  obtain ⟨w⟩ := h (.x 0) (.x 1)
  cases w with
  | @cons _ y _ hadj _ =>
    cases y with
    | x b => exact hadj
    | y i => exact Fin.elim0 i
    | z j => exact Fin.elim0 j

end ForkGraphs

/-! ### 3. Induced-Copy Builders (`forkGraph1Embedding`–`forkGraph4Embedding`) -/

section EmbeddingBuilders

variable {V : Type*} {G : SimpleGraph V} {m n : ℕ}

/-- Vertex assignment `ForkVert m n → V` sending `.x 0 ↦ x₁`, `.x 1 ↦ x₂`, `.y i ↦ y i`, and
`.z j ↦ z j`. -/
@[expose] def forkVertMap (x₁ x₂ : V) (y : Fin m → V) (z : Fin n → V) : ForkVert m n → V
  | .x a => if a = 0 then x₁ else x₂ | .y i => y i | .z j => z j

/-- Definitional unfolding of `forkVertMap`. -/
lemma forkVertMap_def (x₁ x₂ : V) (y : Fin m → V) (z : Fin n → V) (u : ForkVert m n) :
    forkVertMap x₁ x₂ y z u = match u with
      | .x a => if a = 0 then x₁ else x₂ | .y i => y i | .z j => z j := rfl

@[simp, grind =] lemma forkVertMap_x_zero (x₁ x₂ : V) (y : Fin m → V) (z : Fin n → V) :
    forkVertMap x₁ x₂ y z (.x 0) = x₁ := rfl

@[simp, grind =] lemma forkVertMap_x_one (x₁ x₂ : V) (y : Fin m → V) (z : Fin n → V) :
    forkVertMap x₁ x₂ y z (.x 1) = x₂ := rfl

@[simp, grind =] lemma forkVertMap_y (x₁ x₂ : V) (y : Fin m → V) (z : Fin n → V) (i : Fin m) :
    forkVertMap x₁ x₂ y z (.y i) = y i := rfl

@[simp, grind =] lemma forkVertMap_z (x₁ x₂ : V) (y : Fin m → V) (z : Fin n → V) (j : Fin n) :
    forkVertMap x₁ x₂ y z (.z j) = z j := rfl

/-- Injectivity of `forkVertMap x₁ x₂ y z` from pairwise distinctness and arm injectivity. -/
lemma forkVertMap_injective {x₁ x₂ : V} {y : Fin m → V} {z : Fin n → V}
    (hx_ne : x₁ ≠ x₂) (hy_inj : Function.Injective y) (hz_inj : Function.Injective z)
    (hx₁_y : ∀ i, x₁ ≠ y i) (hx₂_y : ∀ i, x₂ ≠ y i)
    (hx₁_z : ∀ j, x₁ ≠ z j) (hx₂_z : ∀ j, x₂ ≠ z j) (hy_z : ∀ i j, y i ≠ z j) :
    Function.Injective (forkVertMap x₁ x₂ y z) := fun u v huv ↦ by
  cases u with
  | x a => cases v with
    | x b => fin_cases a <;> fin_cases b <;> simp_all [hx_ne.symm]
    | y i => fin_cases a <;> [exact absurd huv (hx₁_y i); exact absurd huv (hx₂_y i)]
    | z j => fin_cases a <;> [exact absurd huv (hx₁_z j); exact absurd huv (hx₂_z j)]
  | y i => cases v with
    | x b => fin_cases b <;> [exact absurd huv.symm (hx₁_y i); exact absurd huv.symm (hx₂_y i)]
    | y _ => exact congrArg ForkVert.y (hy_inj huv)
    | z j => exact absurd huv (hy_z i j)
  | z j => cases v with
    | x b => fin_cases b <;> [exact absurd huv.symm (hx₁_z j); exact absurd huv.symm (hx₂_z j)]
    | y i => exact absurd huv.symm (hy_z i j)
    | z _ => exact congrArg ForkVert.z (hz_inj huv)

/-- Case-split adjacency characterization for `forkVertMap x₁ x₂ y z` into `G`. -/
lemma forkVertMap_adj_iff {H : SimpleGraph (ForkVert m n)}
    {x₁ x₂ : V} {y : Fin m → V} {z : Fin n → V}
    (hxx : ∀ a b : Fin 2, G.Adj (forkVertMap x₁ x₂ y z (.x a))
      (forkVertMap x₁ x₂ y z (.x b)) ↔ H.Adj (.x a) (.x b))
    (hxy : ∀ (a : Fin 2) (i : Fin m),
      G.Adj (forkVertMap x₁ x₂ y z (.x a)) (y i) ↔ H.Adj (.x a) (.y i))
    (hxz : ∀ (a : Fin 2) (j : Fin n),
      G.Adj (forkVertMap x₁ x₂ y z (.x a)) (z j) ↔ H.Adj (.x a) (.z j))
    (hyy : ∀ i i' : Fin m, G.Adj (y i) (y i') ↔ H.Adj (.y i) (.y i'))
    (hzz : ∀ j j' : Fin n, G.Adj (z j) (z j') ↔ H.Adj (.z j) (.z j'))
    (hyz : ∀ (i : Fin m) (j : Fin n), G.Adj (y i) (z j) ↔ H.Adj (.y i) (.z j))
    (u v : ForkVert m n) :
    G.Adj (forkVertMap x₁ x₂ y z u) (forkVertMap x₁ x₂ y z v) ↔ H.Adj u v := by
  cases u with
  | x a => cases v with | x b => exact hxx a b | y i => exact hxy a i | z j => exact hxz a j
  | y i => cases v with
    | x b => rw [adj_comm, H.adj_comm]; exact hxy b i
    | y i' => exact hyy i i'
    | z j => exact hyz i j
  | z j => cases v with
    | x b => rw [adj_comm, H.adj_comm]; exact hxz b j
    | y i => rw [adj_comm, H.adj_comm]; exact hyz i j
    | z j' => exact hzz j j'

section Builders

variable (x₁ x₂ : V) (y : Fin m → V) (z : Fin n → V)
  (hy_inj : Function.Injective y) (hz_inj : Function.Injective z)
  (hx₁_y : ∀ i, x₁ ≠ y i) (hx₂_y : ∀ i, x₂ ≠ y i)
  (hx₁_z : ∀ j, x₁ ≠ z j) (hx₂_z : ∀ j, x₂ ≠ z j) (hy_z : ∀ i j, y i ≠ z j)
  (hy_adj : ∀ i i', G.Adj (y i) (y i') ↔ (pathGraph m).Adj i i')
  (hz_adj : ∀ j j', G.Adj (z j) (z j') ↔ (pathGraph n).Adj j j')
  (hx₁_y_adj : ∀ i, G.Adj x₁ (y i) ↔ i.val = 0) (hx₁_z_adj : ∀ j, G.Adj x₁ (z j) ↔ j.val = 0)

/-- Construct an induced embedding `forkGraph1 m n ↪g G` ($F^{(1)}_{m,n}$). -/
def forkGraph1Embedding (hx_adj : G.Adj x₁ x₂)
    (hx₂_y_nadj : ∀ i, ¬ G.Adj x₂ (y i)) (hx₂_z_nadj : ∀ j, ¬ G.Adj x₂ (z j))
    (hy_z_nadj : ∀ i j, ¬ G.Adj (y i) (z j)) : forkGraph1 m n ↪g G where
  toFun := forkVertMap x₁ x₂ y z
  inj' := forkVertMap_injective hx_adj.ne hy_inj hz_inj hx₁_y hx₂_y hx₁_z hx₂_z hy_z
  map_rel_iff' {u v} := forkVertMap_adj_iff
    (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp [hx_adj, hx_adj.symm])
    (fun a i ↦ by fin_cases a <;> simp [hx₁_y_adj, hx₂_y_nadj])
    (fun a j ↦ by fin_cases a <;> simp [hx₁_z_adj, hx₂_z_nadj])
    hy_adj hz_adj (fun i j ↦ by simp [hy_z_nadj]) u v

/-- Construct an induced embedding `forkGraph2 m n ↪g G` ($F^{(2)}_{m,n}$). -/
def forkGraph2Embedding (hx_adj : G.Adj x₁ x₂)
    (hx₂_y_nadj : ∀ i, ¬ G.Adj x₂ (y i)) (hx₂_z_nadj : ∀ j, ¬ G.Adj x₂ (z j))
    (hy_z_adj : ∀ i j, G.Adj (y i) (z j) ↔ i.val = 0 ∧ j.val = 0) : forkGraph2 m n ↪g G where
  toFun := forkVertMap x₁ x₂ y z
  inj' := forkVertMap_injective hx_adj.ne hy_inj hz_inj hx₁_y hx₂_y hx₁_z hx₂_z hy_z
  map_rel_iff' {u v} := forkVertMap_adj_iff
    (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp [hx_adj, hx_adj.symm])
    (fun a i ↦ by fin_cases a <;> simp [hx₁_y_adj, hx₂_y_nadj])
    (fun a j ↦ by fin_cases a <;> simp [hx₁_z_adj, hx₂_z_nadj])
    hy_adj hz_adj hy_z_adj u v

/-- Construct an induced embedding `forkGraph3 m n ↪g G` ($F^{(3)}_{m,n}$). -/
def forkGraph3Embedding (hx_ne : x₁ ≠ x₂) (hx_nadj : ¬ G.Adj x₁ x₂)
    (hx₂_y_adj : ∀ i, G.Adj x₂ (y i) ↔ i.val = 0) (hx₂_z_adj : ∀ j, G.Adj x₂ (z j) ↔ j.val = 0)
    (hy_z_nadj : ∀ i j, ¬ G.Adj (y i) (z j)) : forkGraph3 m n ↪g G where
  toFun := forkVertMap x₁ x₂ y z
  inj' := forkVertMap_injective hx_ne hy_inj hz_inj hx₁_y hx₂_y hx₁_z hx₂_z hy_z
  map_rel_iff' {u v} := forkVertMap_adj_iff
    (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp [hx_nadj, adj_comm])
    (fun a i ↦ by fin_cases a <;> simp [hx₁_y_adj, hx₂_y_adj])
    (fun a j ↦ by fin_cases a <;> simp [hx₁_z_adj, hx₂_z_adj])
    hy_adj hz_adj (fun i j ↦ by simp [hy_z_nadj]) u v

/-- Construct an induced embedding `forkGraph4 m n ↪g G` ($F^{(4)}_{m,n}$). -/
def forkGraph4Embedding (hx_ne : x₁ ≠ x₂) (hx_nadj : ¬ G.Adj x₁ x₂)
    (hx₂_y_adj : ∀ i, G.Adj x₂ (y i) ↔ i.val = 0) (hx₂_z_adj : ∀ j, G.Adj x₂ (z j) ↔ j.val = 0)
    (hy_z_adj : ∀ i j, G.Adj (y i) (z j) ↔ i.val = 0 ∧ j.val = 0) : forkGraph4 m n ↪g G where
  toFun := forkVertMap x₁ x₂ y z
  inj' := forkVertMap_injective hx_ne hy_inj hz_inj hx₁_y hx₂_y hx₁_z hx₂_z hy_z
  map_rel_iff' {u v} := forkVertMap_adj_iff
    (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp [hx_nadj, adj_comm])
    (fun a i ↦ by fin_cases a <;> simp [hx₁_y_adj, hx₂_y_adj])
    (fun a j ↦ by fin_cases a <;> simp [hx₁_z_adj, hx₂_z_adj])
    hy_adj hz_adj hy_z_adj u v

@[simp] lemma forkGraph1Embedding_apply (hx_adj : G.Adj x₁ x₂)
    (hx₂_y_nadj : ∀ i, ¬ G.Adj x₂ (y i)) (hx₂_z_nadj : ∀ j, ¬ G.Adj x₂ (z j))
    (hy_z_nadj : ∀ i j, ¬ G.Adj (y i) (z j)) (u : ForkVert m n) :
    forkGraph1Embedding x₁ x₂ y z hy_inj hz_inj hx₁_y hx₂_y hx₁_z hx₂_z hy_z hy_adj hz_adj
      hx₁_y_adj hx₁_z_adj hx_adj hx₂_y_nadj hx₂_z_nadj hy_z_nadj u =
      forkVertMap x₁ x₂ y z u := by rfl

@[simp] lemma forkGraph2Embedding_apply (hx_adj : G.Adj x₁ x₂)
    (hx₂_y_nadj : ∀ i, ¬ G.Adj x₂ (y i)) (hx₂_z_nadj : ∀ j, ¬ G.Adj x₂ (z j))
    (hy_z_adj : ∀ i j, G.Adj (y i) (z j) ↔ i.val = 0 ∧ j.val = 0) (u : ForkVert m n) :
    forkGraph2Embedding x₁ x₂ y z hy_inj hz_inj hx₁_y hx₂_y hx₁_z hx₂_z hy_z hy_adj hz_adj
      hx₁_y_adj hx₁_z_adj hx_adj hx₂_y_nadj hx₂_z_nadj hy_z_adj u =
      forkVertMap x₁ x₂ y z u := by rfl

@[simp] lemma forkGraph3Embedding_apply (hx_ne : x₁ ≠ x₂) (hx_nadj : ¬ G.Adj x₁ x₂)
    (hx₂_y_adj : ∀ i, G.Adj x₂ (y i) ↔ i.val = 0) (hx₂_z_adj : ∀ j, G.Adj x₂ (z j) ↔ j.val = 0)
    (hy_z_nadj : ∀ i j, ¬ G.Adj (y i) (z j)) (u : ForkVert m n) :
    forkGraph3Embedding x₁ x₂ y z hy_inj hz_inj hx₁_y hx₂_y hx₁_z hx₂_z hy_z hy_adj hz_adj
      hx₁_y_adj hx₁_z_adj hx_ne hx_nadj hx₂_y_adj hx₂_z_adj hy_z_nadj u =
      forkVertMap x₁ x₂ y z u := by rfl

@[simp] lemma forkGraph4Embedding_apply (hx_ne : x₁ ≠ x₂) (hx_nadj : ¬ G.Adj x₁ x₂)
    (hx₂_y_adj : ∀ i, G.Adj x₂ (y i) ↔ i.val = 0) (hx₂_z_adj : ∀ j, G.Adj x₂ (z j) ↔ j.val = 0)
    (hy_z_adj : ∀ i j, G.Adj (y i) (z j) ↔ i.val = 0 ∧ j.val = 0) (u : ForkVert m n) :
    forkGraph4Embedding x₁ x₂ y z hy_inj hz_inj hx₁_y hx₂_y hx₁_z hx₂_z hy_z hy_adj hz_adj
      hx₁_y_adj hx₁_z_adj hx_ne hx_nadj hx₂_y_adj hx₂_z_adj hy_z_adj u =
      forkVertMap x₁ x₂ y z u := by rfl

end Builders

-- Non-vacuity witnesses for the four induced-embedding constructors on `ForkVert 2 2`.
example : Nonempty (forkGraph1 1 1 ↪g forkGraph1 2 2) :=
  ⟨forkGraph1Embedding (G := forkGraph1 2 2) (.x 0) (.x 1)
    (fun i ↦ .y i.castSucc) (fun j ↦ .z j.castSucc)
    (fun _ _ h ↦ Fin.castSucc_inj.mp (ForkVert.y.inj h))
    (fun _ _ h ↦ Fin.castSucc_inj.mp (ForkVert.z.inj h))
    (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ _ ↦ by simp)
    (fun _ _ ↦ by simp [pathGraph_adj]) (fun _ _ ↦ by simp [pathGraph_adj])
    (fun _ ↦ by simp) (fun _ ↦ by simp) (by simp) (fun _ ↦ by simp) (fun _ ↦ by simp)
    (fun _ _ ↦ by simp)⟩

example : Nonempty (forkGraph2 1 1 ↪g forkGraph2 2 2) :=
  ⟨forkGraph2Embedding (G := forkGraph2 2 2) (.x 0) (.x 1)
    (fun i ↦ .y i.castSucc) (fun j ↦ .z j.castSucc)
    (fun _ _ h ↦ Fin.castSucc_inj.mp (ForkVert.y.inj h))
    (fun _ _ h ↦ Fin.castSucc_inj.mp (ForkVert.z.inj h))
    (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ _ ↦ by simp)
    (fun _ _ ↦ by simp [pathGraph_adj]) (fun _ _ ↦ by simp [pathGraph_adj])
    (fun _ ↦ by simp) (fun _ ↦ by simp) (by simp) (fun _ ↦ by simp) (fun _ ↦ by simp)
    (fun _ _ ↦ by simp)⟩

example : Nonempty (forkGraph3 1 1 ↪g forkGraph3 2 2) :=
  ⟨forkGraph3Embedding (G := forkGraph3 2 2) (.x 0) (.x 1)
    (fun i ↦ .y i.castSucc) (fun j ↦ .z j.castSucc)
    (fun _ _ h ↦ Fin.castSucc_inj.mp (ForkVert.y.inj h))
    (fun _ _ h ↦ Fin.castSucc_inj.mp (ForkVert.z.inj h))
    (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ _ ↦ by simp)
    (fun _ _ ↦ by simp [pathGraph_adj]) (fun _ _ ↦ by simp [pathGraph_adj])
    (fun _ ↦ by simp) (fun _ ↦ by simp) (by simp) (by simp) (fun _ ↦ by simp)
    (fun _ ↦ by simp) (fun _ _ ↦ by simp)⟩

example : Nonempty (forkGraph4 1 1 ↪g forkGraph4 2 2) :=
  ⟨forkGraph4Embedding (G := forkGraph4 2 2) (.x 0) (.x 1)
    (fun i ↦ .y i.castSucc) (fun j ↦ .z j.castSucc)
    (fun _ _ h ↦ Fin.castSucc_inj.mp (ForkVert.y.inj h))
    (fun _ _ h ↦ Fin.castSucc_inj.mp (ForkVert.z.inj h))
    (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ _ ↦ by simp)
    (fun _ _ ↦ by simp [pathGraph_adj]) (fun _ _ ↦ by simp [pathGraph_adj])
    (fun _ ↦ by simp) (fun _ ↦ by simp) (by simp) (by simp) (fun _ ↦ by simp)
    (fun _ ↦ by simp) (fun _ _ ↦ by simp)⟩

end EmbeddingBuilders

end PaperLib.SimpleGraph
