/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Digraph.Acyclic
public import Mathlib.Algebra.Field.ZMod

import Mathlib.Algebra.Field.Shrink
import Mathlib.Algebra.Ring.Shrink
import Mathlib.Data.Fintype.Shrink

/-!
# Network Coding Foundations: Sum Networks, Link Graphs, and Linear Solvability

Foundational structures in `PaperLib.InformationTheory.Coding.NetworkCoding.Basic` for linear
network coding on $k$-source, $n$-terminal sum networks and general directed graphs over arbitrary
semirings and finite fields:

1. **Sum-network links** (`PaperLib.InformationTheory.SumLink`): imaginary source links, real links,
   and imaginary terminal links with role predicates (`SumLink.IsSource`, `SumLink.IsReal`,
   `SumLink.IsTerminal`), `PaperLib.InformationTheory.sumLinkEquiv`, and `Fintype`/`Finite`
   instances.
2. **Sum networks and link adjacency** (`PaperLib.InformationTheory.SumNetwork`): directed
   multigraphs with `k` sources and `n` terminals, `SumNetwork.toDigraph`, `SumNetwork.IsAcyclic`,
   `SumNetwork.linkHead?`/`linkTail?`, `SumNetwork.LinkAdj`, `SumNetwork.linkDigraph`,
   `SumNetwork.IsAcyclic.linkDigraph`, `SumNetwork.inLinkSet`, `SumNetwork.inLinks`, and
   `SumNetwork.HasNonemptyInLinks`.
3. **Coding vectors and spanning obstructions**: `PaperLib.InformationTheory.basisVec`,
   `PaperLib.InformationTheory.allOnesVec`, `PaperLib.InformationTheory.allOnesVec_eq_sum_basisVec`,
   `PaperLib.InformationTheory.linearIndependent_basisVec`,
   `PaperLib.InformationTheory.allOnesVec_notMem_span_finset`,
   `PaperLib.InformationTheory.allOnesVec_notMem_span_ne`,
   `PaperLib.InformationTheory.allOnesVec_notMem_span_pair_of_three_le`, and
   `PaperLib.InformationTheory.allOnesVec_notMem_span_pair`.
4. **General linear coding on digraphs**: `PaperLib.Digraph.IsLinearCode`,
   `PaperLib.Digraph.IsLinearSolution`, `PaperLib.Digraph.IsFeasibleOver`,
   `PaperLib.Digraph.IsFeasible`, ring-homomorphism pushforwards,
   `PaperLib.Digraph.Iso.isFeasible_iff`, and
   `PaperLib.Digraph.isFeasible_of_isFeasibleOver_finiteField`.
5. **Sum-network linear codes and solvability**:
   `PaperLib.InformationTheory.SumNetwork.IsLinearCode`,
   `PaperLib.InformationTheory.SumNetwork.IsLinearSolution`,
   `PaperLib.InformationTheory.SumNetwork.IsSolvableOver`,
   `PaperLib.InformationTheory.SumNetwork.IsSolvable`, bridge equivalences to `N.linkDigraph`,
   pushforwards, and
   `PaperLib.InformationTheory.SumNetwork.isSolvable_of_isSolvableOver_finiteField`.
6. **Concrete `ZMod 2` boundary witnesses**: solvable $2\mathrm{s}/2\mathrm{t}$ coding network
   (`PaperLib.InformationTheory.twoSourceTwoTermNetwork`) and unsolvable $2\mathrm{s}/1\mathrm{t}$
   network missing $s_2 \to t_1$ (`PaperLib.InformationTheory.twoSourceOneTermDisconnected`).

## Main declarations

- `PaperLib.InformationTheory.SumLink`, `PaperLib.InformationTheory.SumLink.IsSource`,
  `PaperLib.InformationTheory.SumLink.IsReal`, `PaperLib.InformationTheory.SumLink.IsTerminal`,
  `PaperLib.InformationTheory.sumLinkEquiv`
- `PaperLib.InformationTheory.SumNetwork`, `PaperLib.InformationTheory.SumNetwork.toDigraph`,
  `PaperLib.InformationTheory.SumNetwork.IsAcyclic`,
  `PaperLib.InformationTheory.SumNetwork.linkHead?`,
  `PaperLib.InformationTheory.SumNetwork.linkTail?`,
  `PaperLib.InformationTheory.SumNetwork.LinkAdj`,
  `PaperLib.InformationTheory.SumNetwork.linkDigraph`,
  `PaperLib.InformationTheory.SumNetwork.IsAcyclic.linkDigraph`,
  `PaperLib.InformationTheory.SumNetwork.inLinkSet`,
  `PaperLib.InformationTheory.SumNetwork.inLinks`,
  `PaperLib.InformationTheory.SumNetwork.HasNonemptyInLinks`
- `PaperLib.InformationTheory.basisVec`, `PaperLib.InformationTheory.allOnesVec`,
  `PaperLib.InformationTheory.allOnesVec_eq_sum_basisVec`,
  `PaperLib.InformationTheory.linearIndependent_basisVec`,
  `PaperLib.InformationTheory.allOnesVec_notMem_span_finset`,
  `PaperLib.InformationTheory.allOnesVec_notMem_span_ne`,
  `PaperLib.InformationTheory.allOnesVec_notMem_span_pair_of_three_le`,
  `PaperLib.InformationTheory.allOnesVec_notMem_span_pair`
- `PaperLib.Digraph.IsLinearCode`, `PaperLib.Digraph.IsLinearSolution`,
  `PaperLib.Digraph.IsFeasibleOver`, `PaperLib.Digraph.IsFeasible`,
  `PaperLib.Digraph.Iso.isFeasible_iff`,
  `PaperLib.Digraph.isFeasible_of_isFeasibleOver_finiteField`
- `PaperLib.InformationTheory.SumNetwork.IsLinearCode`,
  `PaperLib.InformationTheory.SumNetwork.IsLinearSolution`,
  `PaperLib.InformationTheory.SumNetwork.IsSolvableOver`,
  `PaperLib.InformationTheory.SumNetwork.IsSolvable`,
  `PaperLib.InformationTheory.SumNetwork.isSolvable_of_isSolvableOver_finiteField`
- `PaperLib.InformationTheory.twoSourceTwoTermNetwork`,
  `PaperLib.InformationTheory.twoSourceOneTermDisconnected`
-/

public section

universe u v

open Finset Function Relation

namespace PaperLib.InformationTheory

/-! ### 1. Sum-Network Links -/

/-- Extended link type of a `k`-source, `n`-terminal sum network with real link type `E`,
adjoining imaginary source links `source i` and imaginary terminal links `terminal j`. -/
inductive SumLink (E : Type u) (k n : ℕ) : Type u
  | source (i : Fin k)
  | real (e : E)
  | terminal (j : Fin n)
  deriving DecidableEq, Repr

namespace SumLink

variable {E : Type u} {k n : ℕ}

/-- Predicate holding on imaginary source links `SumLink.source i`. -/
@[expose] def IsSource : SumLink E k n → Prop
  | source _ => True | real _ => False | terminal _ => False

lemma isSource_def (l : SumLink E k n) :
    l.IsSource = match l with | source _ => True | real _ => False | terminal _ => False := rfl

@[simp, grind =] theorem isSource_source (i : Fin k) :
    (source i : SumLink E k n).IsSource ↔ True := Iff.rfl

@[simp, grind =] theorem isSource_real (e : E) :
    (real e : SumLink E k n).IsSource ↔ False := Iff.rfl

@[simp, grind =] theorem isSource_terminal (j : Fin n) :
    (terminal j : SumLink E k n).IsSource ↔ False := Iff.rfl

theorem isSource_iff {l : SumLink E k n} : l.IsSource ↔ ∃ i : Fin k, l = source i := by
  cases l <;> simp

/-- Decidability of `SumLink.IsSource`. -/
instance instDecidablePredIsSource :
    DecidablePred (IsSource (E := E) (k := k) (n := n)) := fun l ↦
  match l with | source _ => isTrue trivial | real _ => isFalse id | terminal _ => isFalse id

/-- Predicate holding on real network links `SumLink.real e`. -/
@[expose] def IsReal : SumLink E k n → Prop
  | source _ => False | real _ => True | terminal _ => False

lemma isReal_def (l : SumLink E k n) :
    l.IsReal = match l with | source _ => False | real _ => True | terminal _ => False := rfl

@[simp, grind =] theorem isReal_source (i : Fin k) :
    (source i : SumLink E k n).IsReal ↔ False := Iff.rfl

@[simp, grind =] theorem isReal_real (e : E) :
    (real e : SumLink E k n).IsReal ↔ True := Iff.rfl

@[simp, grind =] theorem isReal_terminal (j : Fin n) :
    (terminal j : SumLink E k n).IsReal ↔ False := Iff.rfl

theorem isReal_iff {l : SumLink E k n} : l.IsReal ↔ ∃ e : E, l = real e := by
  cases l <;> simp

/-- Decidability of `SumLink.IsReal`. -/
instance instDecidablePredIsReal :
    DecidablePred (IsReal (E := E) (k := k) (n := n)) := fun l ↦
  match l with | source _ => isFalse id | real _ => isTrue trivial | terminal _ => isFalse id

/-- Predicate holding on imaginary terminal links `SumLink.terminal j`. -/
@[expose] def IsTerminal : SumLink E k n → Prop
  | source _ => False | real _ => False | terminal _ => True

lemma isTerminal_def (l : SumLink E k n) :
    l.IsTerminal = match l with | source _ => False | real _ => False | terminal _ => True := rfl

@[simp, grind =] theorem isTerminal_source (i : Fin k) :
    (source i : SumLink E k n).IsTerminal ↔ False := Iff.rfl

@[simp, grind =] theorem isTerminal_real (e : E) :
    (real e : SumLink E k n).IsTerminal ↔ False := Iff.rfl

@[simp, grind =] theorem isTerminal_terminal (j : Fin n) :
    (terminal j : SumLink E k n).IsTerminal ↔ True := Iff.rfl

theorem isTerminal_iff {l : SumLink E k n} : l.IsTerminal ↔ ∃ j : Fin n, l = terminal j := by
  cases l <;> simp

/-- Decidability of `SumLink.IsTerminal`. -/
instance instDecidablePredIsTerminal :
    DecidablePred (IsTerminal (E := E) (k := k) (n := n)) := fun l ↦
  match l with | source _ => isFalse id | real _ => isFalse id | terminal _ => isTrue trivial

@[simp] theorem isSource_or_isReal_or_isTerminal (l : SumLink E k n) :
    l.IsSource ∨ l.IsReal ∨ l.IsTerminal := by cases l <;> simp

theorem not_isSource_iff {l : SumLink E k n} : ¬ l.IsSource ↔ l.IsReal ∨ l.IsTerminal := by
  cases l <;> simp

theorem IsSource.not_isReal {l : SumLink E k n} (h : l.IsSource) : ¬ l.IsReal := by
  cases l <;> simp_all

theorem IsSource.not_isTerminal {l : SumLink E k n} (h : l.IsSource) : ¬ l.IsTerminal := by
  cases l <;> simp_all

theorem IsReal.not_isTerminal {l : SumLink E k n} (h : l.IsReal) : ¬ l.IsTerminal := by
  cases l <;> simp_all

theorem isSource_iff_mem_range_source {l : SumLink E k n} :
    l.IsSource ↔ l ∈ Set.range (source (E := E) (k := k) (n := n)) := by cases l <;> simp

end SumLink

/-- Canonical equivalence identifying `SumLink E k n` with `Fin k ⊕ E ⊕ Fin n`. -/
@[expose] def sumLinkEquiv (E : Type u) (k n : ℕ) : SumLink E k n ≃ Fin k ⊕ E ⊕ Fin n where
  toFun | .source i => .inl i | .real e => .inr (.inl e) | .terminal j => .inr (.inr j)
  invFun | .inl i => .source i | .inr (.inl e) => .real e | .inr (.inr j) => .terminal j
  left_inv l := by cases l <;> rfl
  right_inv x := by rcases x with i | e | j <;> rfl

lemma sumLinkEquiv_def (E : Type u) (k n : ℕ) :
    (sumLinkEquiv E k n : SumLink E k n → Fin k ⊕ E ⊕ Fin n) = fun l ↦ match l with
      | .source i => .inl i | .real e => .inr (.inl e) | .terminal j => .inr (.inr j) := rfl

@[simp] theorem sumLinkEquiv_source (E : Type u) (k n : ℕ) (i : Fin k) :
    sumLinkEquiv E k n (.source i) = .inl i := rfl

@[simp] theorem sumLinkEquiv_real (E : Type u) (k n : ℕ) (e : E) :
    sumLinkEquiv E k n (.real e) = .inr (.inl e) := rfl

@[simp] theorem sumLinkEquiv_terminal (E : Type u) (k n : ℕ) (j : Fin n) :
    sumLinkEquiv E k n (.terminal j) = .inr (.inr j) := rfl

@[simp] theorem sumLinkEquiv_symm_inl (E : Type u) (k n : ℕ) (i : Fin k) :
    (sumLinkEquiv E k n).symm (.inl i) = .source i := rfl

@[simp] theorem sumLinkEquiv_symm_inr_inl (E : Type u) (k n : ℕ) (e : E) :
    (sumLinkEquiv E k n).symm (.inr (.inl e)) = .real e := rfl

@[simp] theorem sumLinkEquiv_symm_inr_inr (E : Type u) (k n : ℕ) (j : Fin n) :
    (sumLinkEquiv E k n).symm (.inr (.inr j)) = .terminal j := rfl

/-- `Fintype` instance on `SumLink E k n` induced by `sumLinkEquiv`. -/
instance instFintypeSumLink (E : Type u) (k n : ℕ) [Fintype E] : Fintype (SumLink E k n) :=
  Fintype.ofEquiv _ (sumLinkEquiv E k n).symm

/-- `Finite` instance on `SumLink E k n` induced by `sumLinkEquiv`. -/
instance instFiniteSumLink (E : Type u) (k n : ℕ) [Finite E] : Finite (SumLink E k n) :=
  Finite.of_equiv _ (sumLinkEquiv E k n).symm

@[simp] theorem card_sumLink (E : Type u) (k n : ℕ) [Fintype E] :
    Fintype.card (SumLink E k n) = k + Fintype.card E + n := by
  rw [Fintype.card_congr (sumLinkEquiv E k n)]; simp [add_assoc]

/-! ### 2. Sum Networks, Digraph Acyclicity, and Link Adjacency -/

/-- A `k`-source, `n`-terminal sum network with vertex type `V` and real link type `E`. -/
@[ext]
structure SumNetwork (V : Type u) (E : Type v) (k n : ℕ) where
  /-- Tail vertex of each real link. -/
  tail : E → V
  /-- Head vertex of each real link. -/
  head : E → V
  /-- Vertex hosting each source `i : Fin k`. -/
  src : Fin k → V
  /-- Vertex hosting each terminal `j : Fin n`. -/
  term : Fin n → V

namespace SumNetwork

variable {V : Type u} {E : Type v} {k n : ℕ}

/-- Underlying directed graph on vertices `V` induced by the real links of `N`. -/
@[expose] def toDigraph (N : SumNetwork V E k n) : Digraph V where
  Adj u v := ∃ e : E, N.tail e = u ∧ N.head e = v

lemma toDigraph_def (N : SumNetwork V E k n) :
    N.toDigraph = ⟨fun u v ↦ ∃ e : E, N.tail e = u ∧ N.head e = v⟩ := rfl

@[simp, grind =] theorem toDigraph_adj (N : SumNetwork V E k n) (u v : V) :
    N.toDigraph.Adj u v ↔ ∃ e : E, N.tail e = u ∧ N.head e = v := .rfl

/-- A sum network `N` is acyclic if its underlying vertex digraph `N.toDigraph` is acyclic. -/
@[expose] def IsAcyclic (N : SumNetwork V E k n) : Prop := N.toDigraph.IsAcyclic

lemma isAcyclic_def (N : SumNetwork V E k n) : N.IsAcyclic = N.toDigraph.IsAcyclic := rfl

@[grind =] theorem isAcyclic_iff {N : SumNetwork V E k n} :
    N.IsAcyclic ↔ N.toDigraph.IsAcyclic := .rfl

/-- Head vertex of an extended link `l : SumLink E k n` (`none` for imaginary terminal links). -/
@[expose] def linkHead? (N : SumNetwork V E k n) : SumLink E k n → Option V
  | .source i => some (N.src i) | .real e => some (N.head e) | .terminal _ => none

lemma linkHead?_def (N : SumNetwork V E k n) : N.linkHead? = fun l ↦ match l with
    | .source i => some (N.src i) | .real e => some (N.head e) | .terminal _ => none := rfl

@[simp, grind =] theorem linkHead?_source (N : SumNetwork V E k n) (i : Fin k) :
    N.linkHead? (.source i) = some (N.src i) := rfl

@[simp, grind =] theorem linkHead?_real (N : SumNetwork V E k n) (e : E) :
    N.linkHead? (.real e) = some (N.head e) := rfl

@[simp, grind =] theorem linkHead?_terminal (N : SumNetwork V E k n) (j : Fin n) :
    N.linkHead? (.terminal j) = none := rfl

/-- Tail vertex of an extended link `l : SumLink E k n` (`none` for imaginary source links). -/
@[expose] def linkTail? (N : SumNetwork V E k n) : SumLink E k n → Option V
  | .source _ => none | .real e => some (N.tail e) | .terminal j => some (N.term j)

lemma linkTail?_def (N : SumNetwork V E k n) : N.linkTail? = fun l ↦ match l with
    | .source _ => none | .real e => some (N.tail e) | .terminal j => some (N.term j) := rfl

@[simp, grind =] theorem linkTail?_source (N : SumNetwork V E k n) (i : Fin k) :
    N.linkTail? (.source i) = none := rfl

@[simp, grind =] theorem linkTail?_real (N : SumNetwork V E k n) (e : E) :
    N.linkTail? (.real e) = some (N.tail e) := rfl

@[simp, grind =] theorem linkTail?_terminal (N : SumNetwork V E k n) (j : Fin n) :
    N.linkTail? (.terminal j) = some (N.term j) := rfl

/-- Link adjacency in `N`: `l₁` is an incoming link of `l₂` when the head of `l₁` equals the
tail of `l₂`. -/
@[expose] def LinkAdj (N : SumNetwork V E k n) (l₁ l₂ : SumLink E k n) : Prop :=
  ∃ v : V, N.linkHead? l₁ = some v ∧ N.linkTail? l₂ = some v

lemma linkAdj_def (N : SumNetwork V E k n) (l₁ l₂ : SumLink E k n) :
    N.LinkAdj l₁ l₂ = ∃ v : V, N.linkHead? l₁ = some v ∧ N.linkTail? l₂ = some v := rfl

theorem linkAdj_iff {N : SumNetwork V E k n} {l₁ l₂ : SumLink E k n} :
    N.LinkAdj l₁ l₂ ↔ ∃ v : V, N.linkHead? l₁ = some v ∧ N.linkTail? l₂ = some v := .rfl

/-- Decidability of `N.LinkAdj` when `V` has decidable equality. -/
instance instDecidableRelLinkAdj [DecidableEq V] (N : SumNetwork V E k n) :
    DecidableRel N.LinkAdj := fun l₁ l₂ ↦
  match h₁ : N.linkHead? l₁, h₂ : N.linkTail? l₂ with
  | some u, some v =>
    decidable_of_iff (u = v) ⟨fun huv ↦ ⟨u, h₁, huv ▸ h₂⟩,
      fun ⟨_, hw₁, hw₂⟩ ↦ (Option.some.inj (h₁.symm.trans hw₁)).trans
        (Option.some.inj (hw₂.symm.trans h₂))⟩
  | none, _ => isFalse fun ⟨_, h, _⟩ ↦ by simp [h₁] at h
  | some _, none => isFalse fun ⟨_, _, h⟩ ↦ by simp [h₂] at h

@[simp] theorem not_linkAdj_terminal_left (N : SumNetwork V E k n) (j : Fin n)
    (l : SumLink E k n) : ¬ N.LinkAdj (.terminal j) l := by rintro ⟨v, h, -⟩; simp at h

@[simp] theorem not_linkAdj_source_right (N : SumNetwork V E k n) (l : SumLink E k n)
    (i : Fin k) : ¬ N.LinkAdj l (.source i) := by rintro ⟨v, -, h⟩; simp at h

@[simp, grind =] theorem linkAdj_source_real_iff (N : SumNetwork V E k n) (i : Fin k) (e : E) :
    N.LinkAdj (.source i) (.real e) ↔ N.src i = N.tail e := by simp [LinkAdj, eq_comm]

@[simp, grind =] theorem linkAdj_real_real_iff (N : SumNetwork V E k n) (e₁ e₂ : E) :
    N.LinkAdj (.real e₁) (.real e₂) ↔ N.head e₁ = N.tail e₂ := by simp [LinkAdj, eq_comm]

@[simp, grind =] theorem linkAdj_real_terminal_iff (N : SumNetwork V E k n) (e : E) (j : Fin n) :
    N.LinkAdj (.real e) (.terminal j) ↔ N.head e = N.term j := by simp [LinkAdj, eq_comm]

@[simp, grind =] theorem linkAdj_source_terminal_iff (N : SumNetwork V E k n) (i : Fin k)
    (j : Fin n) : N.LinkAdj (.source i) (.terminal j) ↔ N.src i = N.term j := by
  simp [LinkAdj, eq_comm]

private theorem isReal_of_linkAdj_both {N : SumNetwork V E k n} {a l b : SumLink E k n}
    (hal : N.LinkAdj a l) (hlb : N.LinkAdj l b) : ∃ e : E, l = .real e := by
  cases l with
  | source i => exact (N.not_linkAdj_source_right a i hal).elim
  | real e => exact ⟨e, rfl⟩
  | terminal j => exact (N.not_linkAdj_terminal_left j b hlb).elim

/-- The link digraph of `N` on `SumLink E k n`, whose arcs are given by `N.LinkAdj`. -/
@[expose] def linkDigraph (N : SumNetwork V E k n) : Digraph (SumLink E k n) where
  Adj := N.LinkAdj

lemma linkDigraph_def (N : SumNetwork V E k n) : N.linkDigraph = ⟨N.LinkAdj⟩ := rfl

@[simp, grind =] theorem linkDigraph_adj (N : SumNetwork V E k n) (l₁ l₂ : SumLink E k n) :
    N.linkDigraph.Adj l₁ l₂ ↔ N.LinkAdj l₁ l₂ := .rfl

private theorem transGen_toDigraph_of_transGen_linkDigraph {N : SumNetwork V E k n}
    {a b : SumLink E k n} (hab : TransGen N.linkDigraph.Adj a b) :
    ∀ {e₁ e₂ : E}, a = .real e₁ → b = .real e₂ →
      TransGen N.toDigraph.Adj (N.tail e₁) (N.tail e₂) := by
  induction hab with
  | single h => intro e₁ e₂ rfl rfl; exact .single ⟨e₁, rfl, (N.linkAdj_real_real_iff e₁ e₂).mp h⟩
  | @tail y z hay hyz ih =>
    intro e₁ e₂ ha hz; subst hz
    obtain ⟨_, _, hya⟩ := TransGen.tail'_iff.mp hay
    obtain ⟨e', rfl⟩ := N.isReal_of_linkAdj_both hya hyz
    exact (ih ha rfl).tail ⟨e', rfl, (N.linkAdj_real_real_iff e' e₂).mp hyz⟩

private theorem transGen_linkDigraph_of_transGen_toDigraph {N : SumNetwork V E k n}
    {u v : V} (huv : TransGen N.toDigraph.Adj u v) :
    ∃ e₁ e₂ : E, N.tail e₁ = u ∧ N.head e₂ = v ∧
      (e₁ = e₂ ∨ TransGen N.linkDigraph.Adj (.real e₁) (.real e₂)) := by
  induction huv with
  | single h => obtain ⟨e, rfl, rfl⟩ := h; exact ⟨e, e, rfl, rfl, .inl rfl⟩
  | @tail y z _ hyz ih =>
    obtain ⟨e₁, e₂, he₁, he₂, hreach⟩ := ih
    obtain ⟨e₃, hy₃, hz₃⟩ := hyz
    have hadj : N.linkDigraph.Adj (.real e₂) (.real e₃) :=
      (N.linkAdj_real_real_iff e₂ e₃).mpr (he₂.trans hy₃.symm)
    refine ⟨e₁, e₃, he₁, hz₃, .inr ?_⟩
    rcases hreach with rfl | ht
    · exact .single hadj
    · exact ht.tail hadj

/-- `N.linkDigraph` is acyclic if and only if `N.toDigraph` is acyclic. -/
theorem isAcyclic_linkDigraph_iff (N : SumNetwork V E k n) :
    N.linkDigraph.IsAcyclic ↔ N.IsAcyclic := by
  constructor
  · intro hlink v hvv
    obtain ⟨e₁, e₂, htail, hhead, hreach⟩ := transGen_linkDigraph_of_transGen_toDigraph hvv
    have hadj : N.linkDigraph.Adj (.real e₂) (.real e₁) :=
      (N.linkAdj_real_real_iff e₂ e₁).mpr (hhead.trans htail.symm)
    rcases hreach with rfl | ht
    · exact hlink (.real e₁) (.single hadj)
    · exact hlink (.real e₁) (ht.tail hadj)
  · intro h v hvv
    obtain ⟨_, _, h₁⟩ := TransGen.tail'_iff.mp hvv
    obtain ⟨_, h₂, -⟩ := TransGen.head'_iff.mp hvv
    obtain ⟨e, rfl⟩ := N.isReal_of_linkAdj_both h₁ h₂
    exact h (N.tail e) (transGen_toDigraph_of_transGen_linkDigraph hvv rfl rfl)

/-- If a sum network `N` is acyclic, then its extended link digraph `N.linkDigraph` is acyclic. -/
theorem IsAcyclic.linkDigraph {N : SumNetwork V E k n} (h : N.IsAcyclic) :
    N.linkDigraph.IsAcyclic := N.isAcyclic_linkDigraph_iff.mpr h

/-- Set of incoming links to `l` in `N`. -/
@[expose] def inLinkSet (N : SumNetwork V E k n) (l : SumLink E k n) : Set (SumLink E k n) :=
  N.linkDigraph.inNeighborSet l

lemma inLinkSet_def (N : SumNetwork V E k n) (l : SumLink E k n) :
    N.inLinkSet l = N.linkDigraph.inNeighborSet l := rfl

@[simp, grind =] theorem mem_inLinkSet_iff {N : SumNetwork V E k n} {l₁ l₂ : SumLink E k n} :
    l₁ ∈ N.inLinkSet l₂ ↔ N.LinkAdj l₁ l₂ := .rfl

@[simp] theorem inLinkSet_source (N : SumNetwork V E k n) (i : Fin k) :
    N.inLinkSet (.source i) = ∅ := by ext l; simp

/-- Finite set of incoming links to `l` when `E` is finite and `V` has decidable equality. -/
@[expose]
def inLinks [Fintype E] [DecidableEq V] (N : SumNetwork V E k n) (l : SumLink E k n) :
    Finset (SumLink E k n) := Finset.univ.filter fun l' ↦ N.LinkAdj l' l

lemma inLinks_def [Fintype E] [DecidableEq V] (N : SumNetwork V E k n) (l : SumLink E k n) :
    N.inLinks l = Finset.univ.filter fun l' ↦ N.LinkAdj l' l := rfl

@[simp, grind =] theorem mem_inLinks_iff [Fintype E] [DecidableEq V] {N : SumNetwork V E k n}
    {l₁ l₂ : SumLink E k n} : l₁ ∈ N.inLinks l₂ ↔ N.LinkAdj l₁ l₂ := by simp [inLinks_def]

@[simp] theorem coe_inLinks [Fintype E] [DecidableEq V] (N : SumNetwork V E k n)
    (l : SumLink E k n) : (N.inLinks l : Set (SumLink E k n)) = N.inLinkSet l := by ext l'; simp

@[simp] theorem inLinks_source [Fintype E] [DecidableEq V] (N : SumNetwork V E k n) (i : Fin k) :
    N.inLinks (.source i) = ∅ := by ext l; simp

/-- Predicate stating that every non-source link in `N` has at least one incoming link. -/
@[expose] def HasNonemptyInLinks (N : SumNetwork V E k n) : Prop :=
  ∀ l : SumLink E k n, ¬ l.IsSource → (N.inLinkSet l).Nonempty

lemma hasNonemptyInLinks_def (N : SumNetwork V E k n) :
    N.HasNonemptyInLinks = ∀ l : SumLink E k n, ¬ l.IsSource → (N.inLinkSet l).Nonempty := rfl

theorem hasNonemptyInLinks_iff {N : SumNetwork V E k n} :
    N.HasNonemptyInLinks ↔ ∀ l : SumLink E k n, ¬ l.IsSource → (N.inLinkSet l).Nonempty := .rfl

theorem hasNonemptyInLinks_iff_inLinks_nonempty [Fintype E] [DecidableEq V]
    {N : SumNetwork V E k n} :
    N.HasNonemptyInLinks ↔ ∀ l : SumLink E k n, ¬ l.IsSource → (N.inLinks l).Nonempty := by
  simp [HasNonemptyInLinks, Set.Nonempty, Finset.Nonempty]

end SumNetwork

/-! ### 3. Coding Vectors and Spanning Obstructions -/

section CodingVectors

/-- The `i`-th standard basis vector in `Fin k → F`. -/
@[expose]
def basisVec (F : Type*) [Zero F] [One F] {k : ℕ} (i : Fin k) : Fin k → F := Pi.single i 1

lemma basisVec_def (F : Type*) [Zero F] [One F] {k : ℕ} (i : Fin k) :
    basisVec F i = Pi.single i 1 := rfl

@[simp, grind =] theorem basisVec_apply (F : Type*) [Zero F] [One F] {k : ℕ} (i j : Fin k) :
    basisVec F i j = if j = i then 1 else 0 := Pi.single_apply i (1 : F) j

theorem basisVec_self (F : Type*) [Zero F] [One F] {k : ℕ} (i : Fin k) :
    basisVec F i i = 1 := by simp

theorem basisVec_of_ne (F : Type*) [Zero F] [One F] {k : ℕ} {i j : Fin k} (h : j ≠ i) :
    basisVec F i j = 0 := by simp [h]

/-- The all-ones target coding vector `(1, …, 1)` in `Fin k → F`. -/
@[expose] def allOnesVec (F : Type*) [One F] (k : ℕ) : Fin k → F := fun _ ↦ 1

lemma allOnesVec_def (F : Type*) [One F] (k : ℕ) : allOnesVec F k = fun _ ↦ 1 := rfl

@[simp, grind =] theorem allOnesVec_apply (F : Type*) [One F] {k : ℕ} (i : Fin k) :
    allOnesVec F k i = 1 := rfl

/-- Over any additive commutative monoid with `1`, `allOnesVec F k` is the sum of the standard
basis vectors `basisVec F i`. -/
theorem allOnesVec_eq_sum_basisVec (F : Type*) [AddCommMonoid F] [One F] (k : ℕ) :
    allOnesVec F k = ∑ i : Fin k, basisVec F i := by ext j; simp

/-- The standard basis vectors `basisVec F i` are linearly independent over any semiring `F`. -/
theorem linearIndependent_basisVec (F : Type*) [Semiring F] (k : ℕ) :
    LinearIndependent F (basisVec F (k := k)) := by
  rw [Fintype.linearIndependent_iffₛ]
  intro f g h j
  simpa [Finset.sum_apply, basisVec_apply] using congrFun h j

/-- Every vector in the `F`-span of `{basisVec F i | i ∈ S}` vanishes outside `S`. -/
theorem eq_zero_of_mem_span_basisVec_image {F : Type*} [Semiring F] {k : ℕ} {S : Set (Fin k)}
    {v : Fin k → F} (hv : v ∈ Submodule.span F (basisVec F '' S)) {i₀ : Fin k} (hi₀ : i₀ ∉ S) :
    v i₀ = 0 := by
  induction hv using Submodule.span_induction with
  | mem x hx => obtain ⟨i, hi, rfl⟩ := hx; exact basisVec_of_ne F fun h ↦ hi₀ (h ▸ hi)
  | zero => rfl
  | add x y _ _ hx hy => simp [hx, hy]
  | smul a x _ hx => simp [hx]

/-- Membership in `Submodule.span F (basisVec F '' S)` is equivalent to vanishing off `S`. -/
theorem mem_span_basisVec_image_iff {F : Type*} [Semiring F] {k : ℕ} {S : Set (Fin k)}
    {v : Fin k → F} : v ∈ Submodule.span F (basisVec F '' S) ↔ ∀ i ∉ S, v i = 0 := by
  refine ⟨fun hv i hi ↦ eq_zero_of_mem_span_basisVec_image hv hi, fun hv ↦ ?_⟩
  classical
  have hsum : v = ∑ i : Fin k, if i ∈ S then v i • basisVec F i else 0 := by
    ext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · by_cases hj : j ∈ S <;> simp [hj, hv j]
    · intro i _ hij; split_ifs <;> simp [hij.symm]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  rw [hsum]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  split_ifs with hi
  · exact Submodule.smul_mem _ (v i) (Submodule.subset_span ⟨i, hi, rfl⟩)
  · exact Submodule.zero_mem _

/-- Over a nontrivial semiring, `allOnesVec F k` is not in the span of `{basisVec F i | i ∈ S}`
when some coordinate `i₀` avoids `S`. -/
theorem allOnesVec_notMem_span_image (F : Type*) [Semiring F] [Nontrivial F] {k : ℕ}
    {S : Set (Fin k)} {i₀ : Fin k} (hi₀ : i₀ ∉ S) :
    allOnesVec F k ∉ Submodule.span F (basisVec F '' S) := fun h ↦
  one_ne_zero (eq_zero_of_mem_span_basisVec_image h hi₀)

/-- Over a nontrivial semiring, `allOnesVec F k` does not lie in the span of the `k - 1` basis
vectors other than `basisVec F i₀`. -/
theorem allOnesVec_notMem_span_ne (F : Type*) [Semiring F] [Nontrivial F] {k : ℕ} (i₀ : Fin k) :
    allOnesVec F k ∉ Submodule.span F (basisVec F '' {i : Fin k | i ≠ i₀}) :=
  allOnesVec_notMem_span_image F fun h ↦ h rfl

/-- Over a nontrivial semiring, `allOnesVec F 3` does not lie in the span of any two standard
basis vectors of `Fin 3 → F`. -/
theorem allOnesVec_notMem_span_pair (F : Type*) [Semiring F] [Nontrivial F] (i₁ i₂ : Fin 3) :
    allOnesVec F 3 ∉ Submodule.span F {basisVec F i₁, basisVec F i₂} := by
  have himg : ({basisVec F i₁, basisVec F i₂} : Set (Fin 3 → F)) =
      basisVec F '' ({i₁, i₂} : Set (Fin 3)) := by ext v; simp
  have hex : ∃ i₀ : Fin 3, i₀ ∉ ({i₁, i₂} : Set (Fin 3)) := by
    fin_cases i₁ <;> fin_cases i₂ <;> decide
  obtain ⟨i₀, hi₀⟩ := hex
  rw [himg]
  exact allOnesVec_notMem_span_image F hi₀

end CodingVectors

end PaperLib.InformationTheory

/-! ### 4. General Linear Network Coding on Digraphs -/

namespace PaperLib.Digraph

open _root_.Digraph
open PaperLib.InformationTheory

section LinearCoding

variable {R : Type*}

/-- A map `c : R → Fin k → F` is a linear code of digraph `D` with sources `src` over semiring
`F` if `c (src i) = basisVec F i` for every `i` and every non-source vertex `r` lies in the
`F`-span of the coding vectors on its in-neighborhood `D.inNeighborSet r`. -/
@[expose] def IsLinearCode (D : _root_.Digraph R) {k : ℕ} (src : Fin k → R) (F : Type*)
    [Semiring F] (c : R → Fin k → F) : Prop :=
  (∀ i : Fin k, c (src i) = basisVec F i) ∧
    ∀ r : R, r ∉ Set.range src → c r ∈ Submodule.span F (c '' D.inNeighborSet r)

lemma isLinearCode_def (D : _root_.Digraph R) {k : ℕ} (src : Fin k → R) (F : Type*) [Semiring F]
    (c : R → Fin k → F) : IsLinearCode D src F c = ((∀ i : Fin k, c (src i) = basisVec F i) ∧
      ∀ r : R, r ∉ Set.range src → c r ∈ Submodule.span F (c '' D.inNeighborSet r)) := rfl

@[grind =] theorem isLinearCode_iff {D : _root_.Digraph R} {k : ℕ} {src : Fin k → R} {F : Type*}
    [Semiring F] {c : R → Fin k → F} : IsLinearCode D src F c ↔
      (∀ i : Fin k, c (src i) = basisVec F i) ∧
        ∀ r : R, r ∉ Set.range src → c r ∈ Submodule.span F (c '' D.inNeighborSet r) := .rfl

theorem IsLinearCode.src_eq {D : _root_.Digraph R} {k : ℕ} {src : Fin k → R} {F : Type*}
    [Semiring F] {c : R → Fin k → F} (hc : IsLinearCode D src F c) (i : Fin k) :
    c (src i) = basisVec F i := hc.1 i

theorem IsLinearCode.mem_span {D : _root_.Digraph R} {k : ℕ} {src : Fin k → R} {F : Type*}
    [Semiring F] {c : R → Fin k → F} (hc : IsLinearCode D src F c) {r : R}
    (hr : r ∉ Set.range src) :
    c r ∈ Submodule.span F (c '' D.inNeighborSet r) := hc.2 r hr

/-- Pushing forward a linear code along a ring homomorphism `φ : F →+* F'`. -/
theorem IsLinearCode.map_ringHom {D : _root_.Digraph R} {k : ℕ} {src : Fin k → R} {F F' : Type*}
    [Semiring F] [Semiring F'] (φ : F →+* F') {c : R → Fin k → F}
    (hc : IsLinearCode D src F c) : IsLinearCode D src F' (fun r j ↦ φ (c r j)) := by
  let Φ : (Fin k → F) →ₛₗ[φ] (Fin k → F') :=
    { toFun := fun v j ↦ φ (v j)
      map_add' := fun u v ↦ by ext j; exact φ.map_add (u j) (v j)
      map_smul' := fun a v ↦ by ext j; exact φ.map_mul a (v j) }
  refine ⟨fun i ↦ ?_, fun r hr ↦ ?_⟩
  · ext j; simp [hc.1 i, basisVec_apply]
  · have hmem : Φ (c r) ∈ Φ '' (Submodule.span F (c '' D.inNeighborSet r) : Set (Fin k → F)) :=
      ⟨c r, hc.2 r hr, rfl⟩
    simpa [Φ, Set.image_image] using
      Submodule.image_span_subset_span Φ (c '' D.inNeighborSet r) hmem

/-- A linear code `c` on `(D, src)` is a linear solution for terminals `term` if every terminal
vertex receives `allOnesVec F k`. -/
@[expose] def IsLinearSolution (D : _root_.Digraph R) {k n : ℕ} (src : Fin k → R)
    (term : Fin n → R) (F : Type*) [Semiring F] (c : R → Fin k → F) : Prop :=
  IsLinearCode D src F c ∧ ∀ j : Fin n, c (term j) = allOnesVec F k

lemma isLinearSolution_def (D : _root_.Digraph R) {k n : ℕ} (src : Fin k → R) (term : Fin n → R)
    (F : Type*) [Semiring F] (c : R → Fin k → F) : IsLinearSolution D src term F c =
      (IsLinearCode D src F c ∧ ∀ j : Fin n, c (term j) = allOnesVec F k) := rfl

@[grind =] theorem isLinearSolution_iff {D : _root_.Digraph R} {k n : ℕ} {src : Fin k → R}
    {term : Fin n → R} {F : Type*} [Semiring F] {c : R → Fin k → F} :
    IsLinearSolution D src term F c ↔
      IsLinearCode D src F c ∧ ∀ j : Fin n, c (term j) = allOnesVec F k := .rfl

theorem IsLinearSolution.isLinearCode {D : _root_.Digraph R} {k n : ℕ} {src : Fin k → R}
    {term : Fin n → R} {F : Type*} [Semiring F] {c : R → Fin k → F}
    (hc : IsLinearSolution D src term F c) : IsLinearCode D src F c := hc.1

theorem IsLinearSolution.term_eq {D : _root_.Digraph R} {k n : ℕ} {src : Fin k → R}
    {term : Fin n → R} {F : Type*} [Semiring F] {c : R → Fin k → F}
    (hc : IsLinearSolution D src term F c) (j : Fin n) : c (term j) = allOnesVec F k := hc.2 j

/-- Pushing forward a linear solution along a ring homomorphism `φ : F →+* F'`. -/
theorem IsLinearSolution.map_ringHom {D : _root_.Digraph R} {k n : ℕ} {src : Fin k → R}
    {term : Fin n → R} {F F' : Type*} [Semiring F] [Semiring F'] (φ : F →+* F')
    {c : R → Fin k → F} (hc : IsLinearSolution D src term F c) :
    IsLinearSolution D src term F' (fun r j ↦ φ (c r j)) := by
  refine ⟨hc.1.map_ringHom φ, fun j ↦ ?_⟩; ext i; simp [hc.2 j]

/-- `(D, src, term)` is feasible over `F` if it admits a linear solution over `F`. -/
@[expose] def IsFeasibleOver (D : _root_.Digraph R) {k n : ℕ} (src : Fin k → R)
    (term : Fin n → R) (F : Type*) [Semiring F] : Prop :=
  ∃ c : R → Fin k → F, IsLinearSolution D src term F c

lemma isFeasibleOver_def (D : _root_.Digraph R) {k n : ℕ} (src : Fin k → R) (term : Fin n → R)
    (F : Type*) [Semiring F] :
    IsFeasibleOver D src term F = ∃ c : R → Fin k → F, IsLinearSolution D src term F c := rfl

@[grind =] theorem isFeasibleOver_iff {D : _root_.Digraph R} {k n : ℕ} {src : Fin k → R}
    {term : Fin n → R} {F : Type*} [Semiring F] :
    IsFeasibleOver D src term F ↔ ∃ c : R → Fin k → F, IsLinearSolution D src term F c := .rfl

/-- Feasibility over `F` transfers along any ring homomorphism `φ : F →+* F'`. -/
theorem IsFeasibleOver.map_ringHom {D : _root_.Digraph R} {k n : ℕ} {src : Fin k → R}
    {term : Fin n → R} {F F' : Type*} [Semiring F] [Semiring F'] (φ : F →+* F')
    (h : IsFeasibleOver D src term F) : IsFeasibleOver D src term F' :=
  let ⟨c, hc⟩ := h; ⟨fun r j ↦ φ (c r j), hc.map_ringHom φ⟩

/-- `(D, src, term)` is feasible if it admits a linear solution over some finite field. -/
@[expose] def IsFeasible (D : _root_.Digraph R) {k n : ℕ} (src : Fin k → R)
    (term : Fin n → R) : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : Fintype F), IsFeasibleOver D src term F

lemma isFeasible_def (D : _root_.Digraph R) {k n : ℕ} (src : Fin k → R) (term : Fin n → R) :
    IsFeasible D src term =
      ∃ (F : Type) (_ : Field F) (_ : Fintype F), IsFeasibleOver D src term F := rfl

@[grind =] theorem isFeasible_iff {D : _root_.Digraph R} {k n : ℕ} {src : Fin k → R}
    {term : Fin n → R} : IsFeasible D src term ↔
      ∃ (F : Type) (_ : Field F) (_ : Fintype F), IsFeasibleOver D src term F := .rfl

/-- Feasibility over any finite field `F : Type w` implies `PaperLib.Digraph.IsFeasible`. -/
theorem isFeasible_of_isFeasibleOver_finiteField {D : _root_.Digraph R} {k n : ℕ}
    {src : Fin k → R} {term : Fin n → R} {F : Type*} [Field F] [Finite F]
    (h : IsFeasibleOver D src term F) : IsFeasible D src term :=
  ⟨Shrink.{0} F, inferInstance, Fintype.ofFinite _,
    h.map_ringHom (Shrink.ringEquiv.{0} F).symm.toRingHom⟩

/-- Transporting a linear code along a digraph isomorphism `φ : D.Iso E`. -/
theorem Iso.isLinearCode_comp_iff {R' : Type*} {D : _root_.Digraph R} {E : _root_.Digraph R'}
    (φ : D.Iso E) {k : ℕ} {src : Fin k → R} {F : Type*} [Semiring F] {c : R' → Fin k → F} :
    IsLinearCode E (φ ∘ src) F c ↔ IsLinearCode D src F (c ∘ φ) := by
  have hin : ∀ r : R, φ '' D.inNeighborSet r = E.inNeighborSet (φ r) := by
    intro r; ext y
    refine ⟨?_, fun hy ↦ ?_⟩
    · rintro ⟨x, hx, rfl⟩; exact φ.map_rel_iff.mpr hx
    · obtain ⟨x, rfl⟩ := φ.surjective y; exact ⟨x, φ.map_rel_iff.mp hy, rfl⟩
  constructor
  · intro hc; refine ⟨fun i ↦ hc.1 i, fun r hr ↦ ?_⟩
    have hr' : φ r ∉ Set.range (φ ∘ src) := fun ⟨i, hi⟩ ↦ hr ⟨i, φ.injective hi⟩
    have hmem := hc.2 (φ r) hr'
    rwa [← hin r, Set.image_image] at hmem
  · intro hc; refine ⟨fun i ↦ hc.1 i, fun y hy ↦ ?_⟩
    obtain ⟨r, rfl⟩ := φ.surjective y
    have hr : r ∉ Set.range src := fun ⟨i, hi⟩ ↦ hy ⟨i, congrArg φ hi⟩
    have hmem := hc.2 r hr
    rwa [← hin r, Set.image_image]

/-- Transporting a linear solution along a digraph isomorphism `φ : D.Iso E`. -/
theorem Iso.isLinearSolution_comp_iff {R' : Type*} {D : _root_.Digraph R} {E : _root_.Digraph R'}
    (φ : D.Iso E) {k n : ℕ} {src : Fin k → R} {term : Fin n → R} {F : Type*} [Semiring F]
    {c : R' → Fin k → F} :
    IsLinearSolution E (φ ∘ src) (φ ∘ term) F c ↔ IsLinearSolution D src term F (c ∘ φ) := by
  simp only [isLinearSolution_iff, Iso.isLinearCode_comp_iff φ, comp_apply]

/-- Fixed-semiring feasibility is invariant under digraph isomorphism. -/
theorem Iso.isFeasibleOver_iff {R' : Type*} {D : _root_.Digraph R} {E : _root_.Digraph R'}
    (φ : D.Iso E) {k n : ℕ} (src : Fin k → R) (term : Fin n → R) (F : Type*) [Semiring F] :
    IsFeasibleOver D src term F ↔ IsFeasibleOver E (φ ∘ src) (φ ∘ term) F := by
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c ∘ φ.symm, ?_⟩, fun ⟨c, hc⟩ ↦ ⟨c ∘ φ, ?_⟩⟩
  · rw [Iso.isLinearSolution_comp_iff φ]
    have hcomp : (c ∘ φ.symm) ∘ φ = c := by ext r j; simp
    rwa [hcomp]
  · exact (Iso.isLinearSolution_comp_iff φ).mp hc

/-- Finite-field feasibility is invariant under digraph isomorphism. -/
theorem Iso.isFeasible_iff {R' : Type*} {D : _root_.Digraph R} {E : _root_.Digraph R'}
    (φ : D.Iso E) {k n : ℕ} (src : Fin k → R) (term : Fin n → R) :
    IsFeasible D src term ↔ IsFeasible E (φ ∘ src) (φ ∘ term) :=
  ⟨fun ⟨F, hF, hFin, h⟩ ↦ ⟨F, hF, hFin, (Iso.isFeasibleOver_iff φ src term F).mp h⟩,
    fun ⟨F, hF, hFin, h⟩ ↦ ⟨F, hF, hFin, (Iso.isFeasibleOver_iff φ src term F).mpr h⟩⟩

end LinearCoding

end PaperLib.Digraph

/-! ### 5. Linear Network Codes and Solvability of Sum Networks -/

namespace PaperLib.InformationTheory

namespace SumNetwork

section LinearCoding

variable {V : Type u} {E : Type v} {k n : ℕ}

/-- A map `c : SumLink E k n → Fin k → F` is a linear code of sum network `N` over semiring `F`
if every source link `.source i` carries `basisVec F i` and every non-source link `l` lies in the
`F`-span of the coding vectors on its incoming links `N.inLinkSet l`. -/
@[expose] def IsLinearCode (N : SumNetwork V E k n) (F : Type*) [Semiring F]
    (c : SumLink E k n → Fin k → F) : Prop :=
  (∀ i : Fin k, c (.source i) = basisVec F i) ∧
    ∀ l : SumLink E k n, ¬ l.IsSource → c l ∈ Submodule.span F (c '' N.inLinkSet l)

lemma isLinearCode_def (N : SumNetwork V E k n) (F : Type*) [Semiring F]
    (c : SumLink E k n → Fin k → F) : N.IsLinearCode F c =
      ((∀ i : Fin k, c (.source i) = basisVec F i) ∧
        ∀ l : SumLink E k n, ¬ l.IsSource → c l ∈ Submodule.span F (c '' N.inLinkSet l)) := rfl

@[grind =] theorem isLinearCode_iff {N : SumNetwork V E k n} {F : Type*} [Semiring F]
    {c : SumLink E k n → Fin k → F} : N.IsLinearCode F c ↔
      (∀ i : Fin k, c (.source i) = basisVec F i) ∧
        ∀ l : SumLink E k n, ¬ l.IsSource → c l ∈ Submodule.span F (c '' N.inLinkSet l) := .rfl

theorem isLinearCode_iff_linkDigraph {N : SumNetwork V E k n} {F : Type*} [Semiring F]
    {c : SumLink E k n → Fin k → F} :
    N.IsLinearCode F c ↔ PaperLib.Digraph.IsLinearCode N.linkDigraph SumLink.source F c := by
  simp only [isLinearCode_iff, PaperLib.Digraph.isLinearCode_iff,
    SumLink.isSource_iff_mem_range_source]
  rfl

theorem IsLinearCode.source_eq {N : SumNetwork V E k n} {F : Type*} [Semiring F]
    {c : SumLink E k n → Fin k → F} (hc : N.IsLinearCode F c) (i : Fin k) :
    c (.source i) = basisVec F i := hc.1 i

theorem IsLinearCode.mem_span {N : SumNetwork V E k n} {F : Type*} [Semiring F]
    {c : SumLink E k n → Fin k → F} (hc : N.IsLinearCode F c) {l : SumLink E k n}
    (hl : ¬ l.IsSource) : c l ∈ Submodule.span F (c '' N.inLinkSet l) := hc.2 l hl

/-- Pushing forward a sum-network linear code along a ring homomorphism `φ : F →+* F'`. -/
theorem IsLinearCode.map_ringHom {N : SumNetwork V E k n} {F F' : Type*} [Semiring F]
    [Semiring F'] (φ : F →+* F') {c : SumLink E k n → Fin k → F} (hc : N.IsLinearCode F c) :
    N.IsLinearCode F' (fun l j ↦ φ (c l j)) :=
  isLinearCode_iff_linkDigraph.mpr ((isLinearCode_iff_linkDigraph.mp hc).map_ringHom φ)

/-- A linear code `c` on `N` is a linear solution if every terminal link carries
`allOnesVec F k`. -/
@[expose] def IsLinearSolution (N : SumNetwork V E k n) (F : Type*) [Semiring F]
    (c : SumLink E k n → Fin k → F) : Prop :=
  N.IsLinearCode F c ∧ ∀ j : Fin n, c (.terminal j) = allOnesVec F k

lemma isLinearSolution_def (N : SumNetwork V E k n) (F : Type*) [Semiring F]
    (c : SumLink E k n → Fin k → F) : N.IsLinearSolution F c =
      (N.IsLinearCode F c ∧ ∀ j : Fin n, c (.terminal j) = allOnesVec F k) := rfl

@[grind =] theorem isLinearSolution_iff {N : SumNetwork V E k n} {F : Type*} [Semiring F]
    {c : SumLink E k n → Fin k → F} : N.IsLinearSolution F c ↔
      N.IsLinearCode F c ∧ ∀ j : Fin n, c (.terminal j) = allOnesVec F k := .rfl

theorem isLinearSolution_iff_linkDigraph {N : SumNetwork V E k n} {F : Type*} [Semiring F]
    {c : SumLink E k n → Fin k → F} :
    N.IsLinearSolution F c ↔
      PaperLib.Digraph.IsLinearSolution N.linkDigraph SumLink.source SumLink.terminal F c := by
  simp only [isLinearSolution_iff, PaperLib.Digraph.isLinearSolution_iff,
    isLinearCode_iff_linkDigraph]

theorem IsLinearSolution.isLinearCode {N : SumNetwork V E k n} {F : Type*} [Semiring F]
    {c : SumLink E k n → Fin k → F} (hc : N.IsLinearSolution F c) : N.IsLinearCode F c := hc.1

theorem IsLinearSolution.terminal_eq {N : SumNetwork V E k n} {F : Type*} [Semiring F]
    {c : SumLink E k n → Fin k → F} (hc : N.IsLinearSolution F c) (j : Fin n) :
    c (.terminal j) = allOnesVec F k := hc.2 j

/-- Pushing forward a sum-network linear solution along a ring homomorphism `φ : F →+* F'`. -/
theorem IsLinearSolution.map_ringHom {N : SumNetwork V E k n} {F F' : Type*} [Semiring F]
    [Semiring F'] (φ : F →+* F') {c : SumLink E k n → Fin k → F}
    (hc : N.IsLinearSolution F c) :
    N.IsLinearSolution F' (fun l j ↦ φ (c l j)) :=
  isLinearSolution_iff_linkDigraph.mpr ((isLinearSolution_iff_linkDigraph.mp hc).map_ringHom φ)

/-- A sum network `N` is solvable over semiring `F` if it admits a linear solution over `F`. -/
@[expose] def IsSolvableOver (N : SumNetwork V E k n) (F : Type*) [Semiring F] : Prop :=
  ∃ c : SumLink E k n → Fin k → F, N.IsLinearSolution F c

lemma isSolvableOver_def (N : SumNetwork V E k n) (F : Type*) [Semiring F] :
    N.IsSolvableOver F = ∃ c : SumLink E k n → Fin k → F, N.IsLinearSolution F c := rfl

@[grind =] theorem isSolvableOver_iff {N : SumNetwork V E k n} {F : Type*} [Semiring F] :
    N.IsSolvableOver F ↔ ∃ c : SumLink E k n → Fin k → F, N.IsLinearSolution F c := .rfl

theorem isSolvableOver_iff_linkDigraph {N : SumNetwork V E k n} {F : Type*} [Semiring F] :
    N.IsSolvableOver F ↔
      PaperLib.Digraph.IsFeasibleOver N.linkDigraph SumLink.source SumLink.terminal F := by
  simp only [isSolvableOver_iff, PaperLib.Digraph.isFeasibleOver_iff,
    isLinearSolution_iff_linkDigraph]

/-- Solvability over `F` transfers along any ring homomorphism `φ : F →+* F'`. -/
theorem IsSolvableOver.map_ringHom {N : SumNetwork V E k n} {F F' : Type*} [Semiring F]
    [Semiring F'] (φ : F →+* F') (h : N.IsSolvableOver F) : N.IsSolvableOver F' :=
  isSolvableOver_iff_linkDigraph.mpr ((isSolvableOver_iff_linkDigraph.mp h).map_ringHom φ)

/-- A sum network `N` is solvable if it admits a linear solution over some finite field. -/
@[expose] def IsSolvable (N : SumNetwork V E k n) : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : Fintype F), N.IsSolvableOver F

lemma isSolvable_def (N : SumNetwork V E k n) :
    N.IsSolvable = ∃ (F : Type) (_ : Field F) (_ : Fintype F), N.IsSolvableOver F := rfl

@[grind =] theorem isSolvable_iff {N : SumNetwork V E k n} :
    N.IsSolvable ↔ ∃ (F : Type) (_ : Field F) (_ : Fintype F), N.IsSolvableOver F := .rfl

theorem isSolvable_iff_linkDigraph {N : SumNetwork V E k n} :
    N.IsSolvable ↔ PaperLib.Digraph.IsFeasible N.linkDigraph SumLink.source SumLink.terminal := by
  simp only [isSolvable_iff, PaperLib.Digraph.isFeasible_iff, isSolvableOver_iff_linkDigraph]

/-- Solvability over any finite field `F : Type w` implies `SumNetwork.IsSolvable`. -/
theorem isSolvable_of_isSolvableOver_finiteField {N : SumNetwork V E k n} {F : Type*}
    [Field F] [Finite F] (h : N.IsSolvableOver F) : N.IsSolvable :=
  isSolvable_iff_linkDigraph.mpr
    (PaperLib.Digraph.isFeasible_of_isFeasibleOver_finiteField
      (isSolvableOver_iff_linkDigraph.mp h))

end LinearCoding

end SumNetwork

/-! ### 6. Concrete Boundary and Benchmark Witnesses -/

section Witnesses

/-- Explicit `2`-source, `2`-terminal acyclic coding sum network on `5` vertices and `4` real
links: sources at `0` and `1` send to relay `2`, which forwards linear combinations to terminals
at `3` and `4`. -/
def twoSourceTwoTermNetwork : SumNetwork (Fin 5) (Fin 4) 2 2 where
  tail e := if e = 0 then 0 else if e = 1 then 1 else 2
  head e := if e = 0 then 2 else if e = 1 then 2 else if e = 2 then 3 else 4
  src i := if i = 0 then 0 else 1
  term j := if j = 0 then 3 else 4

/-- The `2s/2t` benchmark network `twoSourceTwoTermNetwork` is acyclic. -/
theorem twoSourceTwoTermNetwork_isAcyclic : twoSourceTwoTermNetwork.IsAcyclic := by
  rw [SumNetwork.isAcyclic_iff, _root_.Digraph.isAcyclic_iff_exists_linearOrder]
  refine ⟨inferInstance, fun u v huv ↦ ?_⟩
  obtain ⟨e, rfl, rfl⟩ := huv; fin_cases e <;> decide

/-- Every non-source link of `twoSourceTwoTermNetwork` has a nonempty incoming-link set. -/
theorem twoSourceTwoTermNetwork_hasNonemptyInLinks :
    twoSourceTwoTermNetwork.HasNonemptyInLinks := by
  intro l hl
  cases l with
  | source i => exact (hl trivial).elim
  | real e =>
    fin_cases e
    · exact ⟨.source 0, by simp [twoSourceTwoTermNetwork]⟩
    · exact ⟨.source 1, by simp [twoSourceTwoTermNetwork]⟩
    · exact ⟨.real 0, by simp [twoSourceTwoTermNetwork]⟩
    · exact ⟨.real 0, by simp [twoSourceTwoTermNetwork]⟩
  | terminal j =>
    fin_cases j
    · exact ⟨.real 2, by simp [twoSourceTwoTermNetwork]⟩
    · exact ⟨.real 3, by simp [twoSourceTwoTermNetwork]⟩

/-- Explicit linear solution over `ZMod 2` for `twoSourceTwoTermNetwork`. -/
theorem twoSourceTwoTermNetwork_isSolvableOver_zmod_two :
    twoSourceTwoTermNetwork.IsSolvableOver (ZMod 2) := by
  let c : SumLink (Fin 4) 2 2 → Fin 2 → ZMod 2
    | .source i => basisVec (ZMod 2) i
    | .real e => if e = 0 then basisVec (ZMod 2) 0 else if e = 1 then basisVec (ZMod 2) 1
      else allOnesVec (ZMod 2) 2
    | .terminal _ => allOnesVec (ZMod 2) 2
  refine ⟨c, ⟨fun _ ↦ rfl, fun l hl ↦ ?_⟩, fun _ ↦ rfl⟩
  cases l with
  | source i => exact (hl trivial).elim
  | real e =>
    fin_cases e
    · exact Submodule.subset_span ⟨.source 0, by simp [twoSourceTwoTermNetwork], rfl⟩
    · exact Submodule.subset_span ⟨.source 1, by simp [twoSourceTwoTermNetwork], rfl⟩
    · have hsum : c (.real 2) = c (.real 0) + c (.real 1) := by ext i; fin_cases i <;> decide
      change c (.real 2) ∈
        Submodule.span (ZMod 2) (c '' twoSourceTwoTermNetwork.inLinkSet (.real 2))
      rw [hsum]
      exact Submodule.add_mem _
        (Submodule.subset_span ⟨.real 0, by simp [twoSourceTwoTermNetwork], rfl⟩)
        (Submodule.subset_span ⟨.real 1, by simp [twoSourceTwoTermNetwork], rfl⟩)
    · have hsum : c (.real 3) = c (.real 0) + c (.real 1) := by ext i; fin_cases i <;> decide
      change c (.real 3) ∈
        Submodule.span (ZMod 2) (c '' twoSourceTwoTermNetwork.inLinkSet (.real 3))
      rw [hsum]
      exact Submodule.add_mem _
        (Submodule.subset_span ⟨.real 0, by simp [twoSourceTwoTermNetwork], rfl⟩)
        (Submodule.subset_span ⟨.real 1, by simp [twoSourceTwoTermNetwork], rfl⟩)
  | terminal j =>
    fin_cases j
    · exact Submodule.subset_span ⟨.real 2, by simp [twoSourceTwoTermNetwork], rfl⟩
    · exact Submodule.subset_span ⟨.real 3, by simp [twoSourceTwoTermNetwork], rfl⟩

/-- The `2s/2t` benchmark network `twoSourceTwoTermNetwork` is solvable over a finite field
(witnessed by `ZMod 2`). -/
theorem twoSourceTwoTermNetwork_isSolvable : twoSourceTwoTermNetwork.IsSolvable :=
  ⟨ZMod 2, inferInstance, inferInstance, twoSourceTwoTermNetwork_isSolvableOver_zmod_two⟩

/-- Explicit `2`-source, `1`-terminal acyclic sum network on `3` vertices and `1` real link
connecting source `0` to terminal `0`, with source `1` disconnected from terminal `0`. -/
def twoSourceOneTermDisconnected : SumNetwork (Fin 3) (Fin 1) 2 1 where
  tail _ := 0
  head _ := 2
  src i := if i = 0 then 0 else 1
  term _ := 2

/-- The disconnected `2s/1t` network `twoSourceOneTermDisconnected` is acyclic. -/
theorem twoSourceOneTermDisconnected_isAcyclic : twoSourceOneTermDisconnected.IsAcyclic := by
  rw [SumNetwork.isAcyclic_iff, _root_.Digraph.isAcyclic_iff_exists_linearOrder]
  refine ⟨inferInstance, fun u v huv ↦ ?_⟩
  obtain ⟨e, rfl, rfl⟩ := huv; fin_cases e; decide

/-- Every non-source link of `twoSourceOneTermDisconnected` has a nonempty incoming-link set. -/
theorem twoSourceOneTermDisconnected_hasNonemptyInLinks :
    twoSourceOneTermDisconnected.HasNonemptyInLinks := by
  intro l hl
  cases l with
  | source i => exact (hl trivial).elim
  | real e => fin_cases e; exact ⟨.source 0, by simp [twoSourceOneTermDisconnected]⟩
  | terminal j => fin_cases j; exact ⟨.real 0, by simp [twoSourceOneTermDisconnected]⟩

/-- The disconnected `2s/1t` network `twoSourceOneTermDisconnected` admits no linear solution over
any nontrivial semiring `F`, because the second source cannot reach the terminal. -/
theorem not_isSolvableOver_twoSourceOneTermDisconnected (F : Type*) [Semiring F] [Nontrivial F] :
    ¬ twoSourceOneTermDisconnected.IsSolvableOver F := by
  rintro ⟨c, hc⟩
  have hinReal : c '' twoSourceOneTermDisconnected.inLinkSet (.real 0) ⊆
      basisVec F '' {i : Fin 2 | i ≠ 1} := by
    rintro v ⟨l, hl, rfl⟩
    cases l with
    | source i =>
      fin_cases i
      · exact ⟨0, by decide, (hc.isLinearCode.source_eq 0).symm⟩
      · simp [twoSourceOneTermDisconnected] at hl
    | real e => simp [twoSourceOneTermDisconnected] at hl
    | terminal j => simp at hl
  have hreal : c (.real 0) ∈ Submodule.span F (basisVec F '' {i : Fin 2 | i ≠ 1}) :=
    Submodule.span_mono hinReal (hc.isLinearCode.mem_span (by simp))
  have hinTerm : c '' twoSourceOneTermDisconnected.inLinkSet (.terminal 0) ⊆
      ↑(Submodule.span F (basisVec F '' {i : Fin 2 | i ≠ 1})) := by
    rintro v ⟨l, hl, rfl⟩
    cases l with
    | source i => fin_cases i <;> simp [twoSourceOneTermDisconnected] at hl
    | real e => fin_cases e; exact hreal
    | terminal j => simp at hl
  have hterm : c (.terminal 0) ∈ Submodule.span F (basisVec F '' {i : Fin 2 | i ≠ 1}) :=
    (Submodule.span_le.mpr hinTerm) (hc.isLinearCode.mem_span (by simp))
  rw [hc.terminal_eq 0] at hterm
  exact allOnesVec_notMem_span_ne F 1 hterm

/-- The disconnected `2s/1t` network `twoSourceOneTermDisconnected` is unsolvable. -/
theorem not_isSolvable_twoSourceOneTermDisconnected : ¬ twoSourceOneTermDisconnected.IsSolvable :=
  fun ⟨F, _, _, hF⟩ ↦ not_isSolvableOver_twoSourceOneTermDisconnected F hF

end Witnesses

end PaperLib.InformationTheory
