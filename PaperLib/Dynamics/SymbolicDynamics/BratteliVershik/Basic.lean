module

public import PaperLib.Dynamics.OrbitEquivalence.BorelEquivalence

import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Graded Bratteli Diagrams, Infinite Path Spaces, and Tail Equivalence

This module develops graded multigraph Bratteli diagrams `PaperLib.Dynamics.BratteliDiagram`,
finite root paths and level dimensions, downward vertex reachability and diagram connectivity, the
Cantor-like infinite path space `BratteliDiagram.PathSpace` with its cylinder topology and Borel
structure, and the tail equivalence relation `BratteliDiagram.tailSetoid` together with
cylinder-measure invariance and the five-way topological transitivity characterization.

## Main declarations

- `PaperLib.Dynamics.BratteliDiagram`, `PaperLib.Dynamics.BratteliDiagram.RootPath`,
  `PaperLib.Dynamics.BratteliDiagram.FinPath`,
  `PaperLib.Dynamics.BratteliDiagram.finPathSuccEquiv`, `PaperLib.Dynamics.BratteliDiagram.dim`,
  `PaperLib.Dynamics.BratteliDiagram.Reaches`, `PaperLib.Dynamics.BratteliDiagram.IsConnected`:
  graded multigraph Bratteli diagrams, finite root paths, exact recursive decomposition without
  `Eq.rec`, level dimensions, and connectivity.
- `PaperLib.Dynamics.BratteliDiagram.PathSpace`, `PaperLib.Dynamics.BratteliDiagram.cylinder`,
  `PaperLib.Dynamics.BratteliDiagram.vertCylinder`,
  `PaperLib.Dynamics.BratteliDiagram.isClopen_cylinder`,
  `PaperLib.Dynamics.BratteliDiagram.isOpen_iff_forall_exists_cylinder`: Cantor-like infinite path
  space with compact Hausdorff zero-dimensional second-countable Baire topology and Borel
  structure.
- `PaperLib.Dynamics.BratteliDiagram.tailSetoid`, `PaperLib.Dynamics.BratteliDiagram.prefixSwap`,
  `PaperLib.Dynamics.BratteliDiagram.isMeasurePreserving_tailSetoid_iff`,
  `PaperLib.Dynamics.BratteliDiagram.IsTopologicallyTransitive`,
  `PaperLib.Dynamics.BratteliDiagram.isConnected_tfae`, `PaperLib.Dynamics.dyadicDiagram`,
  `PaperLib.Dynamics.twoStrandDiagram`: tail equivalence, cylinder-weight measure invariance,
  five-way transitivity TFAE, and concrete `[Nontrivial]` witnesses.
-/

public section

open Function MeasureTheory Set
open scoped Topology BigOperators ENNReal

universe u v

namespace PaperLib.Dynamics

/-! ### 1. Graded multigraph Bratteli diagrams -/

/-- A graded multigraph Bratteli diagram $B = (V, E, \mathrm{src}, \mathrm{tgt})$ with finite
vertex and edge sets at every level $n \in \mathbb{N}$, a unique root vertex in $V_0$, and
surjective source and target maps at every level (no sinks and no sources above $V_0$). -/
structure BratteliDiagram : Type (max (u + 1) (v + 1)) where
  /-- Vertex type $V_n$ at level $n \in \mathbb{N}$. -/
  V : ℕ → Type u
  /-- Edge type $E_n$ connecting level $n$ to level $n + 1$. -/
  E : ℕ → Type v
  /-- Source vertex map $\mathrm{src}_n : E_n \to V_n$. -/
  src : ∀ n : ℕ, E n → V n
  /-- Target vertex map $\mathrm{tgt}_n : E_n \to V_{n+1}$. -/
  tgt : ∀ n : ℕ, E n → V (n + 1)
  /-- Each vertex level $V_n$ is finite. -/
  finite_V : ∀ n : ℕ, Finite (V n)
  /-- Each edge level $E_n$ is finite. -/
  finite_E : ∀ n : ℕ, Finite (E n)
  /-- Level $0$ contains at least one vertex. -/
  nonempty_root : Nonempty (V 0)
  /-- Level $0$ contains at most one vertex. -/
  subsingleton_root : Subsingleton (V 0)
  /-- Every vertex at level $n$ is the source of at least one outgoing edge (no sinks). -/
  surjective_src : ∀ n : ℕ, Surjective (src n)
  /-- Every vertex at level $n + 1$ is the target of at least one incoming edge. -/
  surjective_tgt : ∀ n : ℕ, Surjective (tgt n)

namespace BratteliDiagram

section Basic

variable (B : BratteliDiagram.{u, v})

/-- Finiteness of vertex level $V_n$. -/
instance instFiniteV (n : ℕ) : Finite (B.V n) := B.finite_V n

/-- Finiteness of edge level $E_n$. -/
instance instFiniteE (n : ℕ) : Finite (B.E n) := B.finite_E n
instance instSubsingletonRoot : Subsingleton (B.V 0) := B.subsingleton_root

/-- Every vertex level $V_n$ is nonempty. -/
instance instNonemptyV : ∀ n : ℕ, Nonempty (B.V n)
  | 0 => B.nonempty_root
  | n + 1 => let ⟨v⟩ := instNonemptyV n; let ⟨e, _⟩ := B.surjective_src n v; ⟨B.tgt n e⟩

/-- Every edge level $E_n$ is nonempty. -/
instance instNonemptyE (n : ℕ) : Nonempty (B.E n) :=
  let ⟨v⟩ := B.instNonemptyV n; let ⟨e, _⟩ := B.surjective_src n v; ⟨e⟩

/-- The unique root vertex $v_0 \in V_0$ of a Bratteli diagram. -/
noncomputable def root : B.V 0 := Classical.choice B.nonempty_root

theorem eq_root (v : B.V 0) : v = B.root := Subsingleton.elim v B.root

@[simp, grind =] theorem src_zero_eq_root (e : B.E 0) : B.src 0 e = B.root := B.eq_root _

/-- Set of predecessor vertices at level $n$ of a vertex $w \in V_{n+1}$. -/
def sourceSet {n : ℕ} (w : B.V (n + 1)) : Set (B.V n) := B.src n '' (B.tgt n ⁻¹' {w})

theorem sourceSet_def {n : ℕ} (w : B.V (n + 1)) :
    B.sourceSet w = B.src n '' (B.tgt n ⁻¹' {w}) := by rfl

@[grind =] theorem mem_sourceSet_iff {n : ℕ} {w : B.V (n + 1)} {u : B.V n} :
    u ∈ B.sourceSet w ↔ ∃ e : B.E n, B.src n e = u ∧ B.tgt n e = w := by
  simp only [sourceSet, mem_image, mem_preimage, mem_singleton_iff, and_comm]

/-- Every vertex at level $n + 1$ has at least one predecessor vertex at level $n$. -/
theorem nonempty_sourceSet {n : ℕ} (w : B.V (n + 1)) : (B.sourceSet w).Nonempty :=
  let ⟨e, he⟩ := B.surjective_tgt n w; ⟨B.src n e, B.mem_sourceSet_iff.2 ⟨e, rfl, he⟩⟩

/-- Subtype of incoming edges in $E_n$ with target $w \in V_{n+1}$. -/
@[expose] def inEdges (n : ℕ) (w : B.V (n + 1)) : Type v := {e : B.E n // B.tgt n e = w}
instance instFiniteInEdges (n : ℕ) (w : B.V (n + 1)) : Finite (B.inEdges n w) := Subtype.finite
instance instNonemptyInEdges (n : ℕ) (w : B.V (n + 1)) : Nonempty (B.inEdges n w) :=
  let ⟨e, he⟩ := B.surjective_tgt n w; ⟨⟨e, he⟩⟩

/-- Subtype of outgoing edges in $E_n$ with source $v \in V_n$. -/
@[expose] def outEdges (n : ℕ) (v : B.V n) : Type v := {e : B.E n // B.src n e = v}
instance instFiniteOutEdges (n : ℕ) (v : B.V n) : Finite (B.outEdges n v) := Subtype.finite
instance instNonemptyOutEdges (n : ℕ) (v : B.V n) : Nonempty (B.outEdges n v) :=
  let ⟨e, he⟩ := B.surjective_src n v; ⟨⟨e, he⟩⟩

/-- Incoming degree $|\mathrm{tgt}_n^{-1}(w)|$ of a vertex $w \in V_{n+1}$. -/
noncomputable def inDeg (n : ℕ) (w : B.V (n + 1)) : ℕ := Nat.card (B.inEdges n w)
theorem inDeg_def (n : ℕ) (w : B.V (n + 1)) : B.inDeg n w = Nat.card (B.inEdges n w) := by rfl
theorem inDeg_pos (n : ℕ) (w : B.V (n + 1)) : 0 < B.inDeg n w := Nat.card_pos

/-- Outgoing degree $|\mathrm{src}_n^{-1}(v)|$ of a vertex $v \in V_n$. -/
noncomputable def outDeg (n : ℕ) (v : B.V n) : ℕ := Nat.card (B.outEdges n v)
theorem outDeg_def (n : ℕ) (v : B.V n) : B.outDeg n v = Nat.card (B.outEdges n v) := by rfl
theorem outDeg_pos (n : ℕ) (v : B.V n) : 0 < B.outDeg n v := Nat.card_pos

end Basic

/-! ### 2. Finite root paths, path-count dimensions, and reachability -/

/-- A finite directed path of length $n$ starting at the root level $V_0$, represented by a
compatible sequence of edges $(e_0, \dots, e_{n-1}) \in \prod_{k < n} E_k$. -/
@[ext]
structure RootPath (B : BratteliDiagram.{u, v}) (n : ℕ) : Type v where
  /-- The $k$-th edge of the path for $k \in \mathrm{Fin}\,n$. -/
  edge : ∀ k : Fin n, B.E k.1
  /-- Consecutive edge compatibility $\mathrm{tgt}_k(e_k) = \mathrm{src}_{k+1}(e_{k+1})$. -/
  tgt_eq_src : ∀ (k : ℕ) (hk : k + 1 < n),
    B.tgt k (edge ⟨k, Nat.lt_of_succ_lt hk⟩) = B.src (k + 1) (edge ⟨k + 1, hk⟩)

namespace RootPath

section Operations

variable {B : BratteliDiagram.{u, v}}

/-- `RootPath.edge` is injective. -/
theorem edge_injective {n : ℕ} :
    Injective (RootPath.edge : B.RootPath n → ∀ k : Fin n, B.E k.1) :=
  fun _ _ h ↦ RootPath.ext h

/-- Pointwise edge extensionality for `RootPath`. -/
theorem ext_edge {n : ℕ} {p₁ p₂ : B.RootPath n} (h : ∀ k : Fin n, p₁.edge k = p₂.edge k) :
    p₁ = p₂ := RootPath.ext (funext h)

/-- There are finitely many root paths of length $n$. -/
instance instFinite (B : BratteliDiagram.{u, v}) (n : ℕ) : Finite (B.RootPath n) :=
  Finite.of_injective RootPath.edge edge_injective

/-- The empty root path at level $0$. -/
def nil (B : BratteliDiagram.{u, v}) : B.RootPath 0 where
  edge k := Fin.elim0 k
  tgt_eq_src _ hk := absurd hk (Nat.not_lt_zero _)

/-- There is at most one root path of length $0$. -/
instance instSubsingletonZero (B : BratteliDiagram.{u, v}) : Subsingleton (B.RootPath 0) :=
  ⟨fun _ _ ↦ ext_edge fun k ↦ Fin.elim0 k⟩

/-- Target vertex in $V_n$ of a finite root path of length $n$. -/
@[expose] noncomputable def target : ∀ {n : ℕ}, B.RootPath n → B.V n
  | 0, _ => B.root
  | n + 1, p => B.tgt n (p.edge (Fin.last n))

@[simp, grind =] theorem target_zero (p : B.RootPath 0) : p.target = B.root := by rfl
@[simp, grind =] theorem target_succ {n : ℕ} (p : B.RootPath (n + 1)) :
    p.target = B.tgt n (p.edge (Fin.last n)) := by rfl

/-- Prefix of length $m \le n$ of a finite root path of length $n$. -/
@[expose] def take {n : ℕ} (m : ℕ) (hmn : m ≤ n) (p : B.RootPath n) : B.RootPath m where
  edge k := p.edge ⟨k.1, Nat.lt_of_lt_of_le k.2 hmn⟩
  tgt_eq_src k hk := p.tgt_eq_src k (Nat.lt_of_lt_of_le hk hmn)

@[simp, grind =] theorem take_edge {m n : ℕ} (hmn : m ≤ n) (p : B.RootPath n) (k : Fin m) :
    (p.take m hmn).edge k = p.edge ⟨k.1, Nat.lt_of_lt_of_le k.2 hmn⟩ := by rfl
@[simp, grind =] theorem take_self {n : ℕ} (p : B.RootPath n) (h : n ≤ n := le_rfl) :
    p.take n h = p := ext_edge fun _ ↦ rfl
@[simp, grind =] theorem take_take {l m n : ℕ} (hlm : l ≤ m) (hmn : m ≤ n) (p : B.RootPath n) :
    (p.take m hmn).take l hlm = p.take l (hlm.trans hmn) := ext_edge fun _ ↦ rfl
@[simp, grind =] theorem take_zero {n : ℕ} (p : B.RootPath n) :
    p.take 0 (Nat.zero_le n) = nil B := Subsingleton.elim _ _

/-- Initial prefix of length $n$ obtained by dropping the last edge of `p : B.RootPath (n + 1)`. -/
@[expose] def init {n : ℕ} (p : B.RootPath (n + 1)) : B.RootPath n := p.take n (Nat.le_succ n)

@[simp, grind =] theorem init_edge {n : ℕ} (p : B.RootPath (n + 1)) (k : Fin n) :
    p.init.edge k = p.edge k.castSucc := by rfl
@[simp, grind =] theorem init_take {m n : ℕ} (hmn : m ≤ n) (p : B.RootPath (n + 1)) :
    p.init.take m hmn = p.take m (Nat.le_succ_of_le hmn) := by rfl
@[simp, grind =] theorem init_target {n : ℕ} (p : B.RootPath (n + 1)) :
    p.init.target = B.src n (p.edge (Fin.last n)) := by
  cases n with
  | zero => exact (B.src_zero_eq_root _).symm
  | succ m => exact p.tgt_eq_src m (Nat.lt_succ_self (m + 1))

/-- Auxiliary edge lookup for `RootPath.snoc` defined by structural recursion without `Eq.rec`. -/
def snocEdge {E : ℕ → Type v} :
    ∀ {n m : ℕ}, m < n + 1 → (∀ k : Fin n, E k.1) → E n → E m
  | 0, 0, _, _, e => e
  | 0, _ + 1, hm, _, _ => False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hm))
  | n + 1, 0, _, f, _ => f ⟨0, Nat.zero_lt_succ n⟩
  | _ + 1, _ + 1, hm, f, e =>
    snocEdge (E := fun k ↦ E (k + 1)) (Nat.lt_of_succ_lt_succ hm) (fun j ↦ f j.succ) e

private lemma snocEdge_castSucc {E : ℕ → Type v} :
    ∀ {n : ℕ} (f : ∀ k : Fin n, E k.1) (e : E n) (k : Fin n),
      snocEdge (Nat.lt_succ_of_lt k.2) f e = f k
  | 0, _, _, k => Fin.elim0 k
  | _ + 1, _, _, ⟨0, _⟩ => rfl
  | _ + 1, f, e, ⟨m + 1, hm⟩ =>
    snocEdge_castSucc (E := fun j ↦ E (j + 1)) (fun j ↦ f j.succ) e ⟨m, Nat.lt_of_succ_lt_succ hm⟩

private lemma snocEdge_last {E : ℕ → Type v} :
    ∀ {n : ℕ} (f : ∀ k : Fin n, E k.1) (e : E n), snocEdge (Nat.lt_succ_self n) f e = e
  | 0, _, _ => rfl
  | _ + 1, f, e => snocEdge_last (E := fun j ↦ E (j + 1)) (fun j ↦ f j.succ) e

/-- Append an outgoing edge `e : B.E n` with `p.target = B.src n e` to `p : B.RootPath n`. -/
def snoc {n : ℕ} (p : B.RootPath n) (e : B.E n) (he : p.target = B.src n e) :
    B.RootPath (n + 1) where
  edge k := snocEdge k.2 p.edge e
  tgt_eq_src k hk := by
    rcases (Nat.le_of_lt_succ hk).lt_or_eq with hk' | rfl
    · rw [snocEdge_castSucc p.edge e ⟨k, Nat.lt_of_succ_lt hk'⟩,
        snocEdge_castSucc p.edge e ⟨k + 1, hk'⟩]
      exact p.tgt_eq_src k hk'
    · rw [snocEdge_castSucc p.edge e (Fin.last k), snocEdge_last p.edge e]
      exact he

@[simp, grind =] theorem snoc_edge_castSucc {n : ℕ} (p : B.RootPath n) (e : B.E n)
    (he : p.target = B.src n e) (k : Fin n) : (p.snoc e he).edge k.castSucc = p.edge k :=
  snocEdge_castSucc p.edge e k
@[simp, grind =] theorem snoc_edge_last {n : ℕ} (p : B.RootPath n) (e : B.E n)
    (he : p.target = B.src n e) : (p.snoc e he).edge (Fin.last n) = e :=
  snocEdge_last p.edge e
@[grind =] theorem snoc_target {n : ℕ} (p : B.RootPath n) (e : B.E n)
    (he : p.target = B.src n e) : (p.snoc e he).target = B.tgt n e := by
  rw [target_succ, snoc_edge_last]
@[simp, grind =] theorem init_snoc {n : ℕ} (p : B.RootPath n) (e : B.E n)
    (he : p.target = B.src n e) : (p.snoc e he).init = p :=
  ext_edge fun k ↦ snoc_edge_castSucc p e he k
@[simp, grind =] theorem snoc_init_last {n : ℕ} (p : B.RootPath (n + 1)) :
    p.init.snoc (p.edge (Fin.last n)) p.init_target = p :=
  ext_edge fun k ↦ Fin.lastCases (snoc_edge_last _ _ _) (fun j ↦ snoc_edge_castSucc _ _ _ j) k
@[simp, grind =] theorem take_snoc_of_le {m n : ℕ} (hmn : m ≤ n) (p : B.RootPath n) (e : B.E n)
    (he : p.target = B.src n e) :
    (p.snoc e he).take m (Nat.le_succ_of_le hmn) = p.take m hmn :=
  ext_edge fun k ↦ snoc_edge_castSucc p e he ⟨k.1, Nat.lt_of_lt_of_le k.2 hmn⟩

/-- Every level admits at least one root path. -/
instance instNonempty (B : BratteliDiagram.{u, v}) : ∀ n : ℕ, Nonempty (B.RootPath n)
  | 0 => ⟨nil B⟩
  | n + 1 =>
    let ⟨p⟩ := instNonempty B n; let ⟨e, he⟩ := B.surjective_src n p.target; ⟨p.snoc e he.symm⟩

end Operations
end RootPath

section FinPathAndDim

variable (B : BratteliDiagram.{u, v})

/-- Subtype of finite root paths of length $n$ terminating at vertex $w \in V_n$. -/
abbrev FinPath (n : ℕ) (w : B.V n) : Type v := {p : B.RootPath n // p.target = w}

instance instFiniteFinPath (n : ℕ) (w : B.V n) : Finite (B.FinPath n w) := Subtype.finite

/-- Canonical unique element structure on `B.FinPath 0 w`. -/
noncomputable instance finPathZeroUnique (w : B.V 0) : Unique (B.FinPath 0 w) where
  default := ⟨RootPath.nil B, (B.eq_root w).symm⟩
  uniq _ := Subtype.ext (Subsingleton.elim _ _)

private lemma sigma_subtype_ext {α X : Type*} {P : α → X → Prop}
    {u₁ u₂ : Σ a : α, {x : X // P a x}} (h1 : u₁.1 = u₂.1) (h2 : u₁.2.1 = u₂.2.1) : u₁ = u₂ := by
  rcases u₁ with ⟨a₁, x₁, _⟩
  rcases u₂ with ⟨a₂, x₂, _⟩
  dsimp only at h1 h2
  subst h1; subst h2; rfl

/-- Exact recursive decomposition of `B.FinPath (n + 1) w` by the final incoming edge into $w$
(defined directly without `Eq.rec`). -/
@[expose] def finPathSuccEquiv (n : ℕ) (w : B.V (n + 1)) :
    B.FinPath (n + 1) w ≃ Σ e : B.inEdges n w, B.FinPath n (B.src n e.1) where
  toFun p := ⟨⟨p.1.edge (Fin.last n), p.2⟩, ⟨p.1.init, p.1.init_target⟩⟩
  invFun x := ⟨x.2.1.snoc x.1.1 x.2.2, (RootPath.snoc_target x.2.1 x.1.1 x.2.2).trans x.1.2⟩
  left_inv p := Subtype.ext p.1.snoc_init_last
  right_inv x := by
    exact sigma_subtype_ext (Subtype.ext (RootPath.snoc_edge_last x.2.1 x.1.1 x.2.2))
      (RootPath.init_snoc x.2.1 x.1.1 x.2.2)

@[simp, grind =] theorem finPathSuccEquiv_apply (n : ℕ) (w : B.V (n + 1))
    (p : B.FinPath (n + 1) w) :
    B.finPathSuccEquiv n w p = ⟨⟨p.1.edge (Fin.last n), p.2⟩, ⟨p.1.init, p.1.init_target⟩⟩ := by
  rfl
@[simp, grind =] theorem finPathSuccEquiv_symm_apply (n : ℕ) (w : B.V (n + 1))
    (x : Σ e : B.inEdges n w, B.FinPath n (B.src n e.1)) :
    (B.finPathSuccEquiv n w).symm x =
      ⟨x.2.1.snoc x.1.1 x.2.2, (RootPath.snoc_target x.2.1 x.1.1 x.2.2).trans x.1.2⟩ := by rfl

/-- Every vertex $w \in V_n$ is reached by at least one root path of length $n$. -/
instance instNonemptyFinPath : ∀ (n : ℕ) (w : B.V n), Nonempty (B.FinPath n w)
  | 0, w => ⟨(B.finPathZeroUnique w).default⟩
  | n + 1, w =>
    let ⟨e⟩ := B.instNonemptyInEdges n w
    let ⟨q⟩ := instNonemptyFinPath n (B.src n e.1)
    ⟨(B.finPathSuccEquiv n w).symm ⟨e, q⟩⟩

/-- Path-count dimension $h_n(w) = |P_n(w)|$ of a vertex $w \in V_n$. -/
noncomputable def dim (n : ℕ) (w : B.V n) : ℕ := Nat.card (B.FinPath n w)
theorem dim_def (n : ℕ) (w : B.V n) : B.dim n w = Nat.card (B.FinPath n w) := by rfl
@[simp, grind =] theorem dim_zero (w : B.V 0) : B.dim 0 w = 1 := Nat.card_unique
theorem dim_pos (n : ℕ) (w : B.V n) : 0 < B.dim n w := Nat.card_pos

/-- Recursive dimension identity expressed via `finsum` without requiring `Fintype` data. -/
theorem dim_succ_eq_finsum (n : ℕ) (w : B.V (n + 1)) :
    B.dim (n + 1) w = ∑ᶠ e : B.inEdges n w, B.dim n (B.src n e.1) := by
  let _ : Fintype (B.inEdges n w) := Fintype.ofFinite (B.inEdges n w)
  rw [dim_def, Nat.card_congr (B.finPathSuccEquiv n w), Nat.card_sigma, finsum_eq_sum_of_fintype]
  rfl

/-- Recursive dimension identity over a `Fintype` instance on `B.inEdges n w`. -/
theorem dim_succ_eq_sum (n : ℕ) (w : B.V (n + 1)) [Fintype (B.inEdges n w)] :
    B.dim (n + 1) w = ∑ e : B.inEdges n w, B.dim n (B.src n e.1) := by
  rw [B.dim_succ_eq_finsum n w, finsum_eq_sum_of_fintype]

end FinPathAndDim

section Reachability

/-- Downward directed reachability from $v \in V_m$ to $w \in V_n$ across levels $m \le n$. -/
inductive Reaches (B : BratteliDiagram.{u, v}) : ∀ (m n : ℕ), B.V m → B.V n → Prop where
  | refl {n : ℕ} (v : B.V n) : B.Reaches n n v v
  | step {m n : ℕ} {v : B.V m} {u : B.V n} (h : B.Reaches m n v u) (e : B.E n)
      (he : B.src n e = u) : B.Reaches m (n + 1) v (B.tgt n e)

theorem Reaches.le {B : BratteliDiagram.{u, v}} {m n : ℕ} {v : B.V m} {w : B.V n}
    (h : B.Reaches m n v w) : m ≤ n := by
  induction h with | refl => exact le_rfl | step _ _ _ ih => exact Nat.le_succ_of_le ih

theorem Reaches.trans {B : BratteliDiagram.{u, v}} {k m n : ℕ} {u : B.V k} {v : B.V m}
    {w : B.V n} (h₁ : B.Reaches k m u v) (h₂ : B.Reaches m n v w) : B.Reaches k n u w := by
  induction h₂ with | refl => exact h₁ | step _ e he ih => exact (ih h₁).step e he

/-- The root vertex `B.root` reaches every vertex $w \in V_n$ at every level $n$. -/
theorem reaches_zero (B : BratteliDiagram.{u, v}) : ∀ (n : ℕ) (w : B.V n), B.Reaches 0 n B.root w
  | 0, w => B.eq_root w ▸ .refl B.root
  | n + 1, w =>
    let ⟨e, he⟩ := B.surjective_tgt n w; he ▸ (B.reaches_zero n (B.src n e)).step e rfl

/-- From any vertex $v \in V_m$ and any $n \ge m$, some vertex in $V_n$ is reachable from $v$. -/
theorem exists_reaches_of_le (B : BratteliDiagram.{u, v}) {m n : ℕ} (hmn : m ≤ n) (v : B.V m) :
    ∃ w : B.V n, B.Reaches m n v w := by
  induction n, hmn using Nat.le_induction with
  | base => exact ⟨v, .refl v⟩
  | succ k _ ih =>
    obtain ⟨u, hu⟩ := ih; obtain ⟨e, he⟩ := B.surjective_src k u; exact ⟨B.tgt k e, hu.step e he⟩

/-- If $v \in V_m$ reaches $w \in V_n$, then every `p : B.FinPath m v` extends to some
`q : B.FinPath n w` with length-$m$ prefix `p`. -/
theorem Reaches.exists_finPath_take_eq {B : BratteliDiagram.{u, v}} {m n : ℕ} {v : B.V m}
    {w : B.V n} (h : B.Reaches m n v w) (p : B.FinPath m v) :
    ∃ q : B.FinPath n w, q.1.take m h.le = p.1 := by
  induction h with
  | refl => exact ⟨p, p.1.take_self⟩
  | step h' e he ih =>
    obtain ⟨q, hq⟩ := ih p
    have hqt : q.1.target = B.src _ e := q.2.trans he.symm
    exact ⟨⟨q.1.snoc e hqt, RootPath.snoc_target q.1 e hqt⟩,
      (RootPath.take_snoc_of_le h'.le q.1 e hqt).trans hq⟩

/-- For any root path `r : B.RootPath n` and `m ≤ n`, `(r.take m hmn).target` reaches `r.target`. -/
theorem RootPath.reaches_take_target {B : BratteliDiagram.{u, v}} :
    ∀ {n : ℕ} (r : B.RootPath n) {m : ℕ} (hmn : m ≤ n),
      B.Reaches m n (r.take m hmn).target r.target
  | 0, r, m, hmn => by
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hmn; rw [r.take_self]; exact .refl _
  | k + 1, r, m, hmn => by
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · rw [r.take_self]; exact .refl _
    · have hmk : m ≤ k := Nat.le_of_lt_succ hlt
      have hih := r.init.reaches_take_target hmk
      rw [r.init_take hmk] at hih
      exact hih.step (r.edge (Fin.last k)) r.init_target.symm

/-- `B.Reaches m n v w` holds iff $m \le n$ and every finite path to $v$ extends to one to $w$. -/
theorem reaches_iff_forall_finPath (B : BratteliDiagram.{u, v}) {m n : ℕ} {v : B.V m}
    {w : B.V n} :
    B.Reaches m n v w ↔
      ∃ hmn : m ≤ n, ∀ p : B.FinPath m v, ∃ q : B.FinPath n w, q.1.take m hmn = p.1 := by
  refine ⟨fun h ↦ ⟨h.le, h.exists_finPath_take_eq⟩, fun ⟨hmn, hext⟩ ↦ ?_⟩
  obtain ⟨p⟩ := B.instNonemptyFinPath m v
  obtain ⟨q, hq⟩ := hext p
  have hr := q.1.reaches_take_target hmn
  rwa [hq, p.2, q.2] at hr

/-- `B.Reaches m n v w` holds iff some finite path to $v$ is a prefix of some finite path to $w$. -/
theorem reaches_iff_exists_finPath (B : BratteliDiagram.{u, v}) {m n : ℕ} {v : B.V m}
    {w : B.V n} :
    B.Reaches m n v w ↔
      ∃ (hmn : m ≤ n) (p : B.FinPath m v) (q : B.FinPath n w), q.1.take m hmn = p.1 := by
  refine ⟨fun h ↦ ?_, fun ⟨hmn, p, q, hq⟩ ↦ ?_⟩
  · obtain ⟨p⟩ := B.instNonemptyFinPath m v
    obtain ⟨q, hq⟩ := h.exists_finPath_take_eq p
    exact ⟨h.le, p, q, hq⟩
  · have hr := q.1.reaches_take_target hmn
    rwa [hq, p.2, q.2] at hr

@[simp, grind =]
theorem reaches_self_iff (B : BratteliDiagram.{u, v}) {n : ℕ} {v w : B.V n} :
    B.Reaches n n v w ↔ v = w := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ .refl v⟩
  obtain ⟨_, p, q, hq⟩ := B.reaches_iff_exists_finPath.1 h
  rw [q.1.take_self] at hq
  exact p.2.symm.trans (hq ▸ q.2)

/-- A Bratteli diagram is connected (jointly confluent) if any two vertices at any common level $n$
reach a common vertex at some deeper level $m > n$. -/
def IsConnected (B : BratteliDiagram.{u, v}) : Prop :=
  ∀ (n : ℕ) (v₁ v₂ : B.V n), ∃ m > n, ∃ w : B.V m, B.Reaches n m v₁ w ∧ B.Reaches n m v₂ w

theorem isConnected_def (B : BratteliDiagram.{u, v}) :
    B.IsConnected = ∀ (n : ℕ) (v₁ v₂ : B.V n),
      ∃ m > n, ∃ w : B.V m, B.Reaches n m v₁ w ∧ B.Reaches n m v₂ w := by rfl

@[grind =]
theorem isConnected_iff (B : BratteliDiagram.{u, v}) :
    B.IsConnected ↔ ∀ (n : ℕ) (v₁ v₂ : B.V n),
      ∃ m > n, ∃ w : B.V m, B.Reaches n m v₁ w ∧ B.Reaches n m v₂ w := Iff.rfl

end Reachability

/-! ### 3. Infinite path space, cylinders, topology, Baire property, and Borel structure -/

/-- The infinite path space $X_B$ of a Bratteli diagram $B$, consisting of infinite sequences of
compatible edges $(e_n)_{n \in \mathbb{N}} \in \prod_{n \in \mathbb{N}} E_n$. -/
@[ext]
structure PathSpace (B : BratteliDiagram.{u, v}) : Type v where
  /-- The $n$-th edge traversed by the infinite path. -/
  edge : ∀ n : ℕ, B.E n
  /-- Consecutive edge compatibility $\mathrm{tgt}_n(e_n) = \mathrm{src}_{n+1}(e_{n+1})$. -/
  tgt_eq_src : ∀ n : ℕ, B.tgt n (edge n) = B.src (n + 1) (edge (n + 1))

namespace PathSpace

section Operations

variable {B : BratteliDiagram.{u, v}}

/-- `PathSpace.edge` is injective. -/
theorem edge_injective : Injective (PathSpace.edge : B.PathSpace → ∀ n : ℕ, B.E n) :=
  fun _ _ h ↦ PathSpace.ext h

/-- Pointwise edge extensionality for `PathSpace`. -/
theorem ext_edge {x y : B.PathSpace} (h : ∀ n : ℕ, x.edge n = y.edge n) : x = y :=
  PathSpace.ext (funext h)

/-- Vertex sequence $(v_n(x))_{n \in \mathbb{N}}$ traversed by an infinite path $x \in X_B$. -/
def vert (x : B.PathSpace) : ∀ n : ℕ, B.V n
  | 0 => B.src 0 (x.edge 0)
  | n + 1 => B.tgt n (x.edge n)

@[simp, grind =] theorem vert_zero_eq_root (x : B.PathSpace) : x.vert 0 = B.root := B.eq_root _
@[simp, grind =] theorem src_edge (x : B.PathSpace) : ∀ n : ℕ, B.src n (x.edge n) = x.vert n
  | 0 => rfl
  | n + 1 => (x.tgt_eq_src n).symm
@[simp, grind =] theorem tgt_edge (x : B.PathSpace) (n : ℕ) :
    B.tgt n (x.edge n) = x.vert (n + 1) := by rfl

/-- Initial finite root path of length $n$ determined by `x : B.PathSpace`. -/
@[expose] def prefixPath (x : B.PathSpace) (n : ℕ) : B.RootPath n where
  edge k := x.edge k.1
  tgt_eq_src k _ := x.tgt_eq_src k

@[simp, grind =] theorem prefixPath_edge (x : B.PathSpace) (n : ℕ) (k : Fin n) :
    (x.prefixPath n).edge k = x.edge k.1 := by rfl
@[simp, grind =] theorem prefixPath_target (x : B.PathSpace) :
    ∀ n : ℕ, (x.prefixPath n).target = x.vert n
  | 0 => by rw [RootPath.target_zero, x.vert_zero_eq_root]
  | n + 1 => rfl
@[simp, grind =] theorem prefixPath_take (x : B.PathSpace) {m n : ℕ} (hmn : m ≤ n) :
    (x.prefixPath n).take m hmn = x.prefixPath m := by rfl
@[simp, grind =] theorem prefixPath_init (x : B.PathSpace) (n : ℕ) :
    (x.prefixPath (n + 1)).init = x.prefixPath n := by rfl

/-- Initial finite path of length $n$ of `x` bundled in `B.FinPath n (x.vert n)`. -/
@[expose] def finPrefix (x : B.PathSpace) (n : ℕ) : B.FinPath n (x.vert n) :=
  ⟨x.prefixPath n, x.prefixPath_target n⟩

@[simp, grind =] theorem coe_finPrefix (x : B.PathSpace) (n : ℕ) :
    (x.finPrefix n).1 = x.prefixPath n := by rfl

private lemma replacePrefix_tgt_eq_src {n : ℕ} (x : B.PathSpace) (q : B.RootPath n)
    (hq : q.target = x.vert n) (k : ℕ) :
    B.tgt k (if hk : k < n then q.edge ⟨k, hk⟩ else x.edge k) =
      B.src (k + 1) (if hk1 : k + 1 < n then q.edge ⟨k + 1, hk1⟩ else x.edge (k + 1)) := by
  by_cases hk1 : k + 1 < n
  · have hk : k < n := Nat.lt_of_succ_lt hk1
    simp only [hk, hk1, ↓reduceDIte]; exact q.tgt_eq_src k hk1
  · simp only [hk1, ↓reduceDIte]
    by_cases hk : k < n
    · simp only [hk, ↓reduceDIte]; obtain rfl : n = k + 1 := by omega
      exact hq.trans (x.tgt_eq_src k)
    · simp only [hk, ↓reduceDIte]; exact x.tgt_eq_src k

/-- Replace the initial length-$n$ prefix of `x` with `p : B.FinPath n (x.vert n)`. -/
def replacePrefix (x : B.PathSpace) {n : ℕ} (p : B.FinPath n (x.vert n)) : B.PathSpace where
  edge k := if hk : k < n then p.1.edge ⟨k, hk⟩ else x.edge k
  tgt_eq_src k := by exact replacePrefix_tgt_eq_src x p.1 p.2 k

@[simp, grind =] theorem replacePrefix_edge (x : B.PathSpace) {n : ℕ}
    (p : B.FinPath n (x.vert n)) (k : ℕ) :
    (x.replacePrefix p).edge k = if hk : k < n then p.1.edge ⟨k, hk⟩ else x.edge k := by rfl
theorem replacePrefix_edge_of_lt (x : B.PathSpace) {n k : ℕ} (p : B.FinPath n (x.vert n))
    (hk : k < n) : (x.replacePrefix p).edge k = p.1.edge ⟨k, hk⟩ := by simp [hk]
theorem replacePrefix_edge_of_ge (x : B.PathSpace) {n k : ℕ} (p : B.FinPath n (x.vert n))
    (hk : n ≤ k) : (x.replacePrefix p).edge k = x.edge k := by
  have hnk : ¬ k < n := Nat.not_lt.2 hk; simp [hnk]
theorem replacePrefix_vert_of_ge (x : B.PathSpace) {n k : ℕ} (p : B.FinPath n (x.vert n))
    (hk : n ≤ k) : (x.replacePrefix p).vert k = x.vert k := by
  rw [← (x.replacePrefix p).src_edge k, replacePrefix_edge_of_ge x p hk, x.src_edge]
@[simp, grind =] theorem replacePrefix_vert_self (x : B.PathSpace) {n : ℕ}
    (p : B.FinPath n (x.vert n)) : (x.replacePrefix p).vert n = x.vert n :=
  x.replacePrefix_vert_of_ge p le_rfl
@[simp, grind =] theorem replacePrefix_prefixPath (x : B.PathSpace) {n : ℕ}
    (p : B.FinPath n (x.vert n)) : (x.replacePrefix p).prefixPath n = p.1 :=
  RootPath.ext_edge fun k ↦ replacePrefix_edge_of_lt x p k.2
@[grind =] theorem replacePrefix_finPrefix_val (x : B.PathSpace) {n : ℕ}
    (p : B.FinPath n (x.vert n)) : ((x.replacePrefix p).finPrefix n).1 = p.1 :=
  x.replacePrefix_prefixPath p
@[simp, grind =] theorem replacePrefix_finPrefix (x : B.PathSpace) (n : ℕ) :
    x.replacePrefix (x.finPrefix n) = x :=
  ext_edge fun k ↦ by
    by_cases hk : k < n
    · exact replacePrefix_edge_of_lt x (x.finPrefix n) hk
    · exact replacePrefix_edge_of_ge x (x.finPrefix n) (Nat.le_of_not_lt hk)
@[simp, grind =] theorem replacePrefix_replacePrefix (x : B.PathSpace) {n : ℕ}
    (p₁ : B.FinPath n (x.vert n)) (p₂ : B.FinPath n ((x.replacePrefix p₁).vert n)) :
    (x.replacePrefix p₁).replacePrefix p₂ =
      x.replacePrefix ⟨p₂.1, p₂.2.trans (x.replacePrefix_vert_self p₁)⟩ :=
  ext_edge fun k ↦ by by_cases hk : k < n <;> simp [hk]

end Operations
end PathSpace

section CylindersAndTopology

/-- Auxiliary recursive edge builder extending `p : B.RootPath n` to all levels. -/
noncomputable def RootPath.extendAux {B : BratteliDiagram.{u, v}} {n : ℕ} (p : B.RootPath n) :
    ∀ k : ℕ, {e : B.E k // ∀ hk : k < n, e = p.edge ⟨k, hk⟩}
  | 0 =>
    if h0 : 0 < n then ⟨p.edge ⟨0, h0⟩, fun _ ↦ rfl⟩
    else ⟨Classical.choice (B.instNonemptyE 0), fun hk ↦ absurd hk h0⟩
  | k + 1 =>
    let prev := RootPath.extendAux p k
    if hk1 : k + 1 < n then ⟨p.edge ⟨k + 1, hk1⟩, fun _ ↦ rfl⟩
    else
      let out := Classical.choice (B.instNonemptyOutEdges (k + 1) (B.tgt k prev.1))
      ⟨out.1, fun hk ↦ absurd hk hk1⟩

/-- Extend any finite root path `p : B.RootPath n` to an infinite path in `B.PathSpace`. -/
noncomputable def RootPath.extend {B : BratteliDiagram.{u, v}} {n : ℕ} (p : B.RootPath n) :
    B.PathSpace where
  edge k := (p.extendAux k).1
  tgt_eq_src k := by
    dsimp only [RootPath.extendAux]
    split_ifs with hk1
    · rw [(p.extendAux k).2 (Nat.lt_of_succ_lt hk1)]; exact p.tgt_eq_src k hk1
    · exact (Classical.choice
        (B.instNonemptyOutEdges (k + 1) (B.tgt k (p.extendAux k).1))).2.symm

@[simp, grind =] theorem RootPath.extend_prefixPath {B : BratteliDiagram.{u, v}} {n : ℕ}
    (p : B.RootPath n) : p.extend.prefixPath n = p :=
  RootPath.ext_edge fun k ↦ (p.extendAux k.1).2 k.2

instance instNonemptyPathSpace (B : BratteliDiagram.{u, v}) : Nonempty B.PathSpace :=
  ⟨(RootPath.nil B).extend⟩

/-- Cylinder set $[p] = \{x \in X_B \mid x|_{[0, n)} = p\}$ of `p : B.RootPath n`. -/
def cylinder (B : BratteliDiagram.{u, v}) {n : ℕ} (p : B.RootPath n) : Set B.PathSpace :=
  {x | x.prefixPath n = p}
theorem cylinder_def (B : BratteliDiagram.{u, v}) {n : ℕ} (p : B.RootPath n) :
    B.cylinder p = {x | x.prefixPath n = p} := by rfl
@[simp, grind =] theorem mem_cylinder_iff {B : BratteliDiagram.{u, v}} {n : ℕ} {p : B.RootPath n}
    {x : B.PathSpace} : x ∈ B.cylinder p ↔ x.prefixPath n = p := Iff.rfl
theorem exists_mem_cylinder (B : BratteliDiagram.{u, v}) {n : ℕ} (p : B.RootPath n) :
    ∃ x : B.PathSpace, x ∈ B.cylinder p := ⟨p.extend, p.extend_prefixPath⟩
theorem nonempty_cylinder (B : BratteliDiagram.{u, v}) {n : ℕ} (p : B.RootPath n) :
    (B.cylinder p).Nonempty := B.exists_mem_cylinder p
theorem cylinder_disjoint_of_ne (B : BratteliDiagram.{u, v}) {n : ℕ} {p₁ p₂ : B.RootPath n}
    (hne : p₁ ≠ p₂) : Disjoint (B.cylinder p₁) (B.cylinder p₂) :=
  disjoint_left.2 fun _ hx₁ hx₂ ↦ hne (hx₁.symm.trans hx₂)
theorem cylinder_subset_cylinder_take (B : BratteliDiagram.{u, v}) {m n : ℕ} (hmn : m ≤ n)
    (p : B.RootPath n) : B.cylinder p ⊆ B.cylinder (p.take m hmn) :=
  fun x hx ↦ by rw [mem_cylinder_iff] at hx ⊢; rw [← hx, x.prefixPath_take hmn]
theorem cylinder_inter_eq_of_take_eq (B : BratteliDiagram.{u, v}) {m n : ℕ} (hmn : m ≤ n)
    {q : B.RootPath m} {p : B.RootPath n} (h : p.take m hmn = q) :
    B.cylinder q ∩ B.cylinder p = B.cylinder p :=
  inter_eq_right.2 (h ▸ B.cylinder_subset_cylinder_take hmn p)
theorem cylinder_inter_eq_empty_of_take_ne (B : BratteliDiagram.{u, v}) {m n : ℕ} (hmn : m ≤ n)
    {q : B.RootPath m} {p : B.RootPath n} (h : p.take m hmn ≠ q) :
    B.cylinder q ∩ B.cylinder p = ∅ :=
  eq_empty_of_forall_notMem fun x ⟨hxq, hxp⟩ ↦
    h (by rw [← mem_cylinder_iff.1 hxp, x.prefixPath_take hmn, mem_cylinder_iff.1 hxq])
@[simp, grind =] theorem cylinder_zero_eq_univ (B : BratteliDiagram.{u, v}) (p : B.RootPath 0) :
    B.cylinder p = univ := eq_univ_of_forall fun _ ↦ Subsingleton.elim _ _

/-- Vertex cylinder $\{x \in X_B \mid v_n(x) = w\}$ at level $n$ and vertex $w \in V_n$. -/
def vertCylinder (B : BratteliDiagram.{u, v}) (n : ℕ) (w : B.V n) : Set B.PathSpace :=
  {x | x.vert n = w}
theorem vertCylinder_def (B : BratteliDiagram.{u, v}) (n : ℕ) (w : B.V n) :
    B.vertCylinder n w = {x | x.vert n = w} := by rfl
@[simp, grind =] theorem mem_vertCylinder_iff {B : BratteliDiagram.{u, v}} {n : ℕ} {w : B.V n}
    {x : B.PathSpace} : x ∈ B.vertCylinder n w ↔ x.vert n = w := Iff.rfl

/-- Partition of a vertex cylinder into disjoint cylinders indexed by `B.FinPath n w`. -/
theorem vertCylinder_eq_iUnion_finPath (B : BratteliDiagram.{u, v}) (n : ℕ) (w : B.V n) :
    B.vertCylinder n w = ⋃ p : B.FinPath n w, B.cylinder p.1 := by
  ext x
  simp only [mem_vertCylinder_iff, mem_iUnion, mem_cylinder_iff]
  exact ⟨fun hx ↦ ⟨⟨x.prefixPath n, (x.prefixPath_target n).trans hx⟩, rfl⟩,
    fun ⟨p, hp⟩ ↦ (x.prefixPath_target n).symm.trans (hp ▸ p.2)⟩

/-- Every vertex cylinder is nonempty. -/
theorem nonempty_vertCylinder (B : BratteliDiagram.{u, v}) (n : ℕ) (w : B.V n) :
    (B.vertCylinder n w).Nonempty := by
  obtain ⟨p⟩ := B.instNonemptyFinPath n w
  obtain ⟨x, hx⟩ := B.nonempty_cylinder p.1
  exact ⟨x, by rw [mem_vertCylinder_iff, ← x.prefixPath_target n, mem_cylinder_iff.1 hx, p.2]⟩

/-- Subspace topology on `B.PathSpace` induced from the product of discrete topologies on
`∀ n : ℕ, B.E n`. -/
instance instTopologicalSpacePathSpace (B : BratteliDiagram.{u, v}) :
    TopologicalSpace B.PathSpace :=
  TopologicalSpace.induced PathSpace.edge (@Pi.topologicalSpace ℕ B.E fun _ ↦ ⊥)

private lemma isClosedEmbedding_edge (B : BratteliDiagram.{u, v}) :
    @Topology.IsClosedEmbedding _ _ B.instTopologicalSpacePathSpace
      (@Pi.topologicalSpace ℕ B.E fun _ ↦ ⊥) PathSpace.edge := by
  let _ (n : ℕ) : TopologicalSpace (B.E n) := ⊥
  have _ (n : ℕ) : DiscreteTopology (B.E n) := ⟨rfl⟩
  refine ⟨⟨⟨rfl⟩, PathSpace.edge_injective⟩, ?_⟩
  have hrange : range (PathSpace.edge (B := B)) =
      ⋂ n : ℕ, (fun y : ∀ k, B.E k ↦ (y n, y (n + 1))) ⁻¹'
        {q : B.E n × B.E (n + 1) | B.tgt n q.1 = B.src (n + 1) q.2} := by
    ext y
    simp only [mem_range, mem_iInter, mem_preimage, mem_ofPred_eq]
    exact ⟨fun ⟨x, hx⟩ n ↦ hx ▸ x.tgt_eq_src n, fun hy ↦ ⟨⟨y, hy⟩, rfl⟩⟩
  rw [hrange]
  exact isClosed_iInter fun n ↦
    (isClosed_discrete _).preimage ((continuous_apply n).prodMk (continuous_apply (n + 1)))

/-- Continuity of coordinate edge evaluation `x ↦ x.edge n` into discrete `B.E n`. -/
private lemma continuous_edge_apply (B : BratteliDiagram.{u, v}) (n : ℕ) :
    @Continuous _ _ B.instTopologicalSpacePathSpace ⊥ (fun x : B.PathSpace ↦ x.edge n) := by
  let _ (k : ℕ) : TopologicalSpace (B.E k) := ⊥
  exact (continuous_apply n).comp (Topology.IsInducing.continuous ⟨rfl⟩)

instance instCompactSpacePathSpace (B : BratteliDiagram.{u, v}) : CompactSpace B.PathSpace := by
  let _ (n : ℕ) : TopologicalSpace (B.E n) := ⊥; have _ (n : ℕ) : DiscreteTopology (B.E n) := ⟨rfl⟩
  exact (isClosedEmbedding_edge B).compactSpace

instance instT2SpacePathSpace (B : BratteliDiagram.{u, v}) : T2Space B.PathSpace := by
  let _ (n : ℕ) : TopologicalSpace (B.E n) := ⊥; have _ (n : ℕ) : DiscreteTopology (B.E n) := ⟨rfl⟩
  exact (isClosedEmbedding_edge B).t2Space

instance instTotallyDisconnectedSpacePathSpace (B : BratteliDiagram.{u, v}) :
    TotallyDisconnectedSpace B.PathSpace := by
  let _ (n : ℕ) : TopologicalSpace (B.E n) := ⊥; have _ (n : ℕ) : DiscreteTopology (B.E n) := ⟨rfl⟩
  exact (isClosedEmbedding_edge B).isEmbedding.isTotallyDisconnected_range.1
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)

instance instSecondCountableTopologyPathSpace (B : BratteliDiagram.{u, v}) :
    SecondCountableTopology B.PathSpace := by
  let _ (n : ℕ) : TopologicalSpace (B.E n) := ⊥; have _ (n : ℕ) : DiscreteTopology (B.E n) := ⟨rfl⟩
  have _ (n : ℕ) : SecondCountableTopology (B.E n) :=
    DiscreteTopology.secondCountableTopology_of_countable
  exact (isClosedEmbedding_edge B).isEmbedding.isInducing.secondCountableTopology

instance instBaireSpacePathSpace (B : BratteliDiagram.{u, v}) : BaireSpace B.PathSpace :=
  BaireSpace.of_t2Space_locallyCompactSpace

/-- Every cylinder set `B.cylinder p` is clopen in `B.PathSpace`. -/
theorem isClopen_cylinder (B : BratteliDiagram.{u, v}) {n : ℕ} (p : B.RootPath n) :
    IsClopen (B.cylinder p) := by
  let _ (k : ℕ) : TopologicalSpace (B.E k) := ⊥
  have _ (k : ℕ) : DiscreteTopology (B.E k) := ⟨rfl⟩
  have heq : B.cylinder p =
      ⋂ k : Fin n, (fun x : B.PathSpace ↦ x.edge k.1) ⁻¹' {p.edge k} := by
    ext x; simp [RootPath.ext_iff, funext_iff]
  rw [heq]
  exact isClopen_iInter_of_finite fun k ↦
    (isClopen_discrete _).preimage (continuous_edge_apply B k.1)

/-- Every vertex cylinder `B.vertCylinder n w` is clopen in `B.PathSpace`. -/
theorem isClopen_vertCylinder (B : BratteliDiagram.{u, v}) (n : ℕ) (w : B.V n) :
    IsClopen (B.vertCylinder n w) := by
  rw [B.vertCylinder_eq_iUnion_finPath n w]
  exact isClopen_iUnion_of_finite fun p ↦ B.isClopen_cylinder p.1

/-- Cylinders `B.cylinder (x.prefixPath n)` form a neighborhood basis of `x` in `B.PathSpace`. -/
theorem hasBasis_nhds_cylinder (B : BratteliDiagram.{u, v}) (x : B.PathSpace) :
    (𝓝 x).HasBasis (fun _ : ℕ ↦ True) (fun n ↦ B.cylinder (x.prefixPath n)) := by
  let _ (k : ℕ) : TopologicalSpace (B.E k) := ⊥
  have _ (k : ℕ) : DiscreteTopology (B.E k) := ⟨rfl⟩
  have hind : Topology.IsInducing (PathSpace.edge : B.PathSpace → ∀ k : ℕ, B.E k) := ⟨rfl⟩
  rw [hind.nhds_eq_comap, Filter.hasBasis_iff]
  intro U
  constructor
  · intro hU
    obtain ⟨W, hW, hWU⟩ := Filter.mem_comap.mp hU
    rw [nhds_pi, Filter.mem_pi'] at hW
    obtain ⟨F, t, ht, hFt⟩ := hW
    refine ⟨F.sup id + 1, trivial, fun z hz ↦ hWU (hFt fun k hk ↦ ?_)⟩
    have hk_lt : k < F.sup id + 1 := Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)
    have hzeq : z.edge k = x.edge k :=
      congrArg (fun r : B.RootPath (F.sup id + 1) ↦ r.edge ⟨k, hk_lt⟩) hz
    exact hzeq ▸ mem_of_mem_nhds (ht k)
  · rintro ⟨n, -, hnU⟩
    refine Filter.mem_of_superset ?_ hnU
    refine Filter.mem_comap.mpr
      ⟨(↑(Finset.range n) : Set ℕ).pi fun k ↦ {x.edge k}, ?_, fun z hz ↦ ?_⟩
    · exact (isOpen_set_pi (Finset.finite_toSet _) fun _ _ ↦ isOpen_discrete _).mem_nhds
        fun _ _ ↦ rfl
    · exact RootPath.ext_edge fun k ↦ hz k.1 (Finset.mem_coe.2 (Finset.mem_range.2 k.2))

/-- Characterization of open sets in `B.PathSpace` via prefix cylinders. -/
theorem isOpen_iff_forall_exists_cylinder (B : BratteliDiagram.{u, v}) {U : Set B.PathSpace} :
    IsOpen U ↔ ∀ x ∈ U, ∃ n : ℕ, B.cylinder (x.prefixPath n) ⊆ U := by
  rw [isOpen_iff_mem_nhds]
  exact forall₂_congr fun x _ ↦ by simpa using (B.hasBasis_nhds_cylinder x).mem_iff

/-- `B.PathSpace` is zero-dimensional. -/
instance instZeroDimensionalSpacePathSpace (B : BratteliDiagram.{u, v}) :
    ZeroDimensionalSpace B.PathSpace :=
  ZeroDimensionalSpace.of_hasBasis fun x ↦
    ⟨ℕ, fun _ ↦ True, fun n ↦ B.cylinder (x.prefixPath n),
      fun n _ ↦ B.isClopen_cylinder (x.prefixPath n), B.hasBasis_nhds_cylinder x⟩

/-- A subset of `B.PathSpace` is dense if and only if it meets every cylinder set. -/
theorem dense_iff_forall_cylinder (B : BratteliDiagram.{u, v}) {S : Set B.PathSpace} :
    Dense S ↔ ∀ (n : ℕ) (p : B.RootPath n), (S ∩ B.cylinder p).Nonempty := by
  rw [dense_iff_inter_open]
  refine ⟨fun hd n p ↦ inter_comm S _ ▸
    hd (B.cylinder p) (B.isClopen_cylinder p).isOpen (B.nonempty_cylinder p), fun h U hUo ⟨x, hx⟩ ↦
      let ⟨n, hnU⟩ := (B.isOpen_iff_forall_exists_cylinder.1 hUo) x hx
      let ⟨y, hyS, hyC⟩ := h n (x.prefixPath n); ⟨y, hnU hyC, hyS⟩⟩

/-- Borel measurable space on `B.PathSpace`. -/
instance instMeasurableSpacePathSpace (B : BratteliDiagram.{u, v}) :
    MeasurableSpace B.PathSpace := borel B.PathSpace

/-- `B.PathSpace` is a `BorelSpace`. -/
instance instBorelSpacePathSpace (B : BratteliDiagram.{u, v}) : BorelSpace B.PathSpace := ⟨rfl⟩

/-- Every cylinder set is Borel measurable in `B.PathSpace`. -/
@[measurability]
theorem measurableSet_cylinder (B : BratteliDiagram.{u, v}) {n : ℕ} (p : B.RootPath n) :
    MeasurableSet (B.cylinder p) := (B.isClopen_cylinder p).isOpen.measurableSet

/-- Every vertex cylinder is Borel measurable in `B.PathSpace`. -/
@[measurability]
theorem measurableSet_vertCylinder (B : BratteliDiagram.{u, v}) (n : ℕ) (w : B.V n) :
    MeasurableSet (B.vertCylinder n w) := (B.isClopen_vertCylinder n w).isOpen.measurableSet

end CylindersAndTopology

/-! ### 4. Tail equivalence relation, cylinder measures, and topological transitivity TFAE -/

section TailEquivalence

variable (B : BratteliDiagram.{u, v})

/-- Tail equivalence relation on `B.PathSpace`: two infinite paths are tail-equivalent if they
agree on all edges at sufficiently deep levels. -/
def tailSetoid : Setoid B.PathSpace where
  r x y := ∃ N : ℕ, ∀ n ≥ N, x.edge n = y.edge n
  iseqv :=
    { refl := fun _ ↦ ⟨0, fun _ _ ↦ rfl⟩
      symm := fun ⟨N, hN⟩ ↦ ⟨N, fun n hn ↦ (hN n hn).symm⟩
      trans := fun ⟨N₁, h₁⟩ ⟨N₂, h₂⟩ ↦ ⟨max N₁ N₂, fun n hn ↦
        (h₁ n ((le_max_left _ _).trans hn)).trans (h₂ n ((le_max_right _ _).trans hn))⟩ }

@[grind =] theorem tailSetoid_iff {x y : B.PathSpace} :
    B.tailSetoid x y ↔ ∃ N : ℕ, ∀ n ≥ N, x.edge n = y.edge n := Iff.rfl

theorem tailSetoid_replacePrefix (x : B.PathSpace) {n : ℕ} (p : B.FinPath n (x.vert n)) :
    B.tailSetoid x (x.replacePrefix p) :=
  ⟨n, fun _ hk ↦ (x.replacePrefix_edge_of_ge p hk).symm⟩

/-- Tail-equivalence orbit $[x]_B = \{y \in X_B \mid x \sim_{\mathrm{tail}} y\}$ of `x`. -/
def tailOrbit (x : B.PathSpace) : Set B.PathSpace := {y | B.tailSetoid x y}
theorem tailOrbit_def (x : B.PathSpace) : B.tailOrbit x = {y | B.tailSetoid x y} := by rfl
@[simp, grind =] theorem mem_tailOrbit_iff {x y : B.PathSpace} :
    y ∈ B.tailOrbit x ↔ B.tailSetoid x y := Iff.rfl
theorem self_mem_tailOrbit (x : B.PathSpace) : x ∈ B.tailOrbit x := B.tailSetoid.refl x

/-- Every tail orbit is countable. -/
theorem countable_tailOrbit (x : B.PathSpace) : (B.tailOrbit x).Countable := by
  have heq : B.tailOrbit x =
      ⋃ n : ℕ, range (fun p : B.FinPath n (x.vert n) ↦ x.replacePrefix p) := by
    ext y
    simp only [mem_tailOrbit_iff, tailSetoid_iff, mem_iUnion, mem_range]
    refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun ⟨n, p, hp⟩ ↦ hp ▸ B.tailSetoid_replacePrefix x p⟩
    have hv : y.vert n = x.vert n := by rw [← y.src_edge n, ← hn n le_rfl, x.src_edge n]
    let py : B.FinPath n (x.vert n) := ⟨y.prefixPath n, (y.prefixPath_target n).trans hv⟩
    refine ⟨n, py, PathSpace.ext_edge fun k ↦ ?_⟩
    by_cases hk : k < n
    · exact x.replacePrefix_edge_of_lt py hk
    · rw [x.replacePrefix_edge_of_ge py (Nat.le_of_not_lt hk), hn k (Nat.le_of_not_lt hk)]
  rw [heq]
  exact countable_iUnion fun _ ↦ countable_range _

/-- `B.tailSetoid` is a countable Borel equivalence relation on `B.PathSpace`. -/
instance instIsCountableBorelTailSetoid : B.tailSetoid.IsCountableBorel where
  measurableSet_graph := by
    let _ (k : ℕ) : TopologicalSpace (B.E k) := ⊥
    have _ (k : ℕ) : DiscreteTopology (B.E k) := ⟨rfl⟩
    have heq : {q : B.PathSpace × B.PathSpace | B.tailSetoid q.1 q.2} =
        ⋃ N : ℕ, ⋂ n : ℕ, ⋂ (_ : N ≤ n),
          ⋃ e : B.E n, {x : B.PathSpace | x.edge n = e} ×ˢ {x : B.PathSpace | x.edge n = e} := by
      ext ⟨x, y⟩
      simp only [mem_ofPred_eq, tailSetoid_iff, mem_iUnion, mem_iInter, mem_prod]
      exact ⟨fun ⟨N, hN⟩ ↦ ⟨N, fun n hn ↦ ⟨x.edge n, rfl, (hN n hn).symm⟩⟩,
        fun ⟨N, hN⟩ ↦ ⟨N, fun n hn ↦ let ⟨e, hx, hy⟩ := hN n hn; hx.trans hy.symm⟩⟩
    rw [heq]
    refine MeasurableSet.iUnion fun _ ↦ MeasurableSet.iInter fun n ↦
      MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun e ↦ ?_
    have ho : IsOpen {x : B.PathSpace | x.edge n = e} :=
      (isOpen_discrete ({e} : Set (B.E n))).preimage (continuous_edge_apply B n)
    exact ho.measurableSet.prod ho.measurableSet
  countable_equivClass := B.countable_tailOrbit

/-- The tail saturation $\{x \in X_B \mid \exists y \in U,\; x \sim_{\mathrm{tail}} y\}$ of any
open set $U \subseteq X_B$ is open. -/
theorem isOpen_tailSaturation {U : Set B.PathSpace} (hU : IsOpen U) :
    IsOpen {x : B.PathSpace | ∃ y ∈ U, B.tailSetoid x y} := by
  rw [B.isOpen_iff_forall_exists_cylinder]
  rintro x ⟨y, hyU, N, hxy⟩
  obtain ⟨M, hyM⟩ := (B.isOpen_iff_forall_exists_cylinder.1 hU) y hyU
  refine ⟨max N M, fun z hz ↦ ?_⟩
  have hxv : x.vert (max N M) = y.vert (max N M) := by
    rw [← x.src_edge, hxy (max N M) (le_max_left N M), y.src_edge]
  have hzv : z.vert (max N M) = y.vert (max N M) := by
    rw [← z.prefixPath_target, mem_cylinder_iff.1 hz, x.prefixPath_target, hxv]
  let p : B.FinPath (max N M) (z.vert (max N M)) :=
    ⟨y.prefixPath (max N M), (y.prefixPath_target _).trans hzv.symm⟩
  refine ⟨z.replacePrefix p, hyM ?_, B.tailSetoid_replacePrefix z p⟩
  rw [mem_cylinder_iff, ← (z.replacePrefix p).prefixPath_take (le_max_right N M),
    z.replacePrefix_prefixPath p, y.prefixPath_take (le_max_right N M)]

/-- Continuous total map replacing the length-$n$ prefix on `B.vertCylinder n w` by `p` and fixing
its complement. -/
noncomputable def swapPrefix {n : ℕ} {w : B.V n} (p : B.FinPath n w) (x : B.PathSpace) :
    B.PathSpace := by
  classical
  exact if hx : x.vert n = w then x.replacePrefix ⟨p.1, p.2.trans hx.symm⟩ else x

theorem swapPrefix_of_vert_eq {n : ℕ} {w : B.V n} (p : B.FinPath n w) {x : B.PathSpace}
    (hx : x.vert n = w) :
    B.swapPrefix p x = x.replacePrefix ⟨p.1, p.2.trans hx.symm⟩ := by
  classical simp [swapPrefix, hx]

/-- `B.swapPrefix p` is continuous on `B.PathSpace`. -/
theorem continuous_swapPrefix {n : ℕ} {w : B.V n} (p : B.FinPath n w) :
    Continuous (B.swapPrefix p) := by
  classical
  let _ (k : ℕ) : TopologicalSpace (B.E k) := ⊥
  have _ (k : ℕ) : DiscreteTopology (B.E k) := ⟨rfl⟩
  have hind : Topology.IsInducing (PathSpace.edge : B.PathSpace → ∀ k : ℕ, B.E k) := ⟨rfl⟩
  rw [hind.continuous_iff, continuous_pi_iff]
  intro k
  by_cases hk : k < n
  · refine continuous_def.2 fun V _ ↦ ?_
    have hpre : (fun x : B.PathSpace ↦ (B.swapPrefix p x).edge k) ⁻¹' V =
        (B.vertCylinder n w ∩ (fun _ : B.PathSpace ↦ p.1.edge ⟨k, hk⟩) ⁻¹' V) ∪
          ((B.vertCylinder n w)ᶜ ∩ (fun x : B.PathSpace ↦ x.edge k) ⁻¹' V) := by
      ext x
      by_cases hx : x.vert n = w <;> simp [mem_vertCylinder_iff, hx, swapPrefix, hk]
    change IsOpen ((fun x : B.PathSpace ↦ (B.swapPrefix p x).edge k) ⁻¹' V)
    rw [hpre]
    exact ((B.isClopen_vertCylinder n w).isOpen.inter
      (continuous_const.isOpen_preimage _ (isOpen_discrete _))).union
      ((B.isClopen_vertCylinder n w).compl.isOpen.inter
        ((continuous_edge_apply B k).isOpen_preimage _ (isOpen_discrete _)))
  · have htail : (fun x : B.PathSpace ↦ (B.swapPrefix p x).edge k) = fun x ↦ x.edge k := by
      ext x; by_cases hx : x.vert n = w <;> simp [swapPrefix, hx, hk]
    change Continuous fun x : B.PathSpace ↦ (B.swapPrefix p x).edge k
    rw [htail]; exact continuous_edge_apply B k

private lemma swapPrefix_map_cylinder {n : ℕ} {w : B.V n} (p₁ p₂ : B.FinPath n w)
    {x : B.PathSpace} (hx : x ∈ B.cylinder p₁.1) : B.swapPrefix p₂ x ∈ B.cylinder p₂.1 := by
  have hv : x.vert n = w := (x.prefixPath_target n).symm.trans (mem_cylinder_iff.1 hx ▸ p₁.2)
  rw [mem_cylinder_iff, B.swapPrefix_of_vert_eq p₂ hv, x.replacePrefix_prefixPath]

private lemma swapPrefix_inv_of_mem_cylinder {n : ℕ} {w : B.V n} (p₁ p₂ : B.FinPath n w)
    {x : B.PathSpace} (hx : x ∈ B.cylinder p₁.1) :
    B.swapPrefix p₁ (B.swapPrefix p₂ x) = x := by
  have hv : x.vert n = w := (x.prefixPath_target n).symm.trans (mem_cylinder_iff.1 hx ▸ p₁.2)
  have hv' : (B.swapPrefix p₂ x).vert n = w := by
    rw [B.swapPrefix_of_vert_eq p₂ hv, x.replacePrefix_vert_self, hv]
  refine PathSpace.ext_edge fun k ↦ ?_
  rw [B.swapPrefix_of_vert_eq p₁ hv']
  by_cases hk : k < n
  · rw [PathSpace.replacePrefix_edge_of_lt _ _ hk]
    exact (congrArg (fun r ↦ r.edge ⟨k, hk⟩) (mem_cylinder_iff.1 hx)).symm
  · rw [PathSpace.replacePrefix_edge_of_ge _ _ (Nat.le_of_not_lt hk),
      B.swapPrefix_of_vert_eq p₂ hv, PathSpace.replacePrefix_edge_of_ge _ _ (Nat.le_of_not_lt hk)]

/-- Prefix-swapping partial Borel equivalence in `[[B.tailSetoid]]` mapping `B.cylinder p₁.1`
bijectively onto `B.cylinder p₂.1` for `p₁ p₂ : B.FinPath n w`. -/
noncomputable def prefixSwap {n : ℕ} {w : B.V n} (p₁ p₂ : B.FinPath n w) :
    Setoid.PartialBorelEquiv B.tailSetoid where
  toPartialEquiv :=
    { toFun := B.swapPrefix p₂
      invFun := B.swapPrefix p₁
      source := B.cylinder p₁.1
      target := B.cylinder p₂.1
      map_source' := fun _ hx ↦ by exact swapPrefix_map_cylinder B p₁ p₂ hx
      map_target' := fun _ hy ↦ by exact swapPrefix_map_cylinder B p₂ p₁ hy
      left_inv' := fun _ hx ↦ by exact swapPrefix_inv_of_mem_cylinder B p₁ p₂ hx
      right_inv' := fun _ hy ↦ by exact swapPrefix_inv_of_mem_cylinder B p₂ p₁ hy }
  measurableSet_source := B.measurableSet_cylinder p₁.1
  measurableSet_target := B.measurableSet_cylinder p₂.1
  measurable_toFun := (B.continuous_swapPrefix p₂).measurable.comp measurable_subtype_coe
  measurable_invFun := (B.continuous_swapPrefix p₁).measurable.comp measurable_subtype_coe
  rel_toFun x hx := by
    have hv : x.vert n = w := (x.prefixPath_target n).symm.trans (mem_cylinder_iff.1 hx ▸ p₁.2)
    rw [B.swapPrefix_of_vert_eq p₂ hv]; exact B.tailSetoid_replacePrefix x _

@[simp, grind =] theorem source_prefixSwap {n : ℕ} {w : B.V n} (p₁ p₂ : B.FinPath n w) :
    (B.prefixSwap p₁ p₂).source = B.cylinder p₁.1 := by rfl
@[simp, grind =] theorem target_prefixSwap {n : ℕ} {w : B.V n} (p₁ p₂ : B.FinPath n w) :
    (B.prefixSwap p₁ p₂).target = B.cylinder p₂.1 := by rfl
@[simp] theorem symm_prefixSwap {n : ℕ} {w : B.V n} (p₁ p₂ : B.FinPath n w) :
    (B.prefixSwap p₁ p₂).symm = B.prefixSwap p₂ p₁ := by rfl

theorem prefixSwap_apply_of_vert_eq {n : ℕ} {w : B.V n} (p₁ p₂ : B.FinPath n w)
    {x : B.PathSpace} (hx : x.vert n = w) :
    B.prefixSwap p₁ p₂ x = x.replacePrefix ⟨p₂.1, p₂.2.trans hx.symm⟩ :=
  B.swapPrefix_of_vert_eq p₂ hx

/-- Any `B.tailSetoid`-preserving Borel measure assigns equal measure to any two cylinders
terminating at the same vertex. -/
theorem measure_cylinder_eq_of_isMeasurePreserving {μ : Measure B.PathSpace}
    (hμ : B.tailSetoid.IsMeasurePreserving μ) (n : ℕ) (w : B.V n) (p₁ p₂ : B.FinPath n w) :
    μ (B.cylinder p₁.1) = μ (B.cylinder p₂.1) := by
  simpa using (hμ.measure_target_eq_measure_source (B.prefixSwap p₁ p₂)).symm

/-- For any `B.tailSetoid`-preserving Borel measure `μ` and any finite path `p : B.FinPath n w`,
`(B.dim n w : ℝ≥0∞) * μ (B.cylinder p.1) = μ (B.vertCylinder n w)`. -/
theorem dim_mul_measure_cylinder_eq_of_isMeasurePreserving {μ : Measure B.PathSpace}
    (hμ : B.tailSetoid.IsMeasurePreserving μ) (n : ℕ) (w : B.V n) (p : B.FinPath n w) :
    (B.dim n w : ℝ≥0∞) * μ (B.cylinder p.1) = μ (B.vertCylinder n w) := by
  let _ : Fintype (B.FinPath n w) := Fintype.ofFinite (B.FinPath n w)
  have hdisj : Pairwise (Disjoint on fun q : B.FinPath n w ↦ B.cylinder q.1) :=
    fun _ _ hne ↦ B.cylinder_disjoint_of_ne (Subtype.coe_ne_coe.2 hne)
  rw [B.vertCylinder_eq_iUnion_finPath n w,
    measure_iUnion hdisj (fun q ↦ B.measurableSet_cylinder q.1), tsum_fintype,
    Finset.sum_congr rfl fun q _ ↦ B.measure_cylinder_eq_of_isMeasurePreserving hμ n w q p,
    Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, ← B.dim_def, nsmul_eq_mul]

private def cylinderPiSystem : Set (Set B.PathSpace) :=
  {∅} ∪ {S | ∃ (m : ℕ) (r : B.RootPath m), S = B.cylinder r}

private lemma isPiSystem_cylinderPiSystem : IsPiSystem (cylinderPiSystem B) := by
  rintro S₁ (rfl | ⟨m₁, r₁, rfl⟩) S₂ (rfl | ⟨m₂, r₂, rfl⟩) _
  · exact Or.inl (empty_inter _)
  · exact Or.inl (empty_inter _)
  · exact Or.inl (inter_empty _)
  · rcases le_total m₁ m₂ with hle | hle
    · by_cases h : r₂.take m₁ hle = r₁
      · rw [B.cylinder_inter_eq_of_take_eq hle h]; exact Or.inr ⟨m₂, r₂, rfl⟩
      · rw [B.cylinder_inter_eq_empty_of_take_ne hle h]; exact Or.inl rfl
    · rw [inter_comm]
      by_cases h : r₁.take m₂ hle = r₂
      · rw [B.cylinder_inter_eq_of_take_eq hle h]; exact Or.inr ⟨m₁, r₁, rfl⟩
      · rw [B.cylinder_inter_eq_empty_of_take_ne hle h]; exact Or.inl rfl

private lemma borel_eq_generateFrom_cylinderPiSystem :
    (inferInstance : MeasurableSpace B.PathSpace) =
      MeasurableSpace.generateFrom (cylinderPiSystem B) := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
  · change borel B.PathSpace ≤ MeasurableSpace.generateFrom (cylinderPiSystem B)
    refine MeasurableSpace.generateFrom_le fun U hU ↦ ?_
    let Idx := {mr : Σ m : ℕ, B.RootPath m // B.cylinder mr.2 ⊆ U}
    have hUeq : U = ⋃ mr : Idx, B.cylinder mr.1.2 :=
      Subset.antisymm (fun x hx ↦ let ⟨n, hn⟩ := (B.isOpen_iff_forall_exists_cylinder.1 hU) x hx
        mem_iUnion.2 ⟨⟨⟨n, x.prefixPath n⟩, hn⟩, rfl⟩) (iUnion_subset fun mr ↦ mr.2)
    rw [hUeq]
    exact @MeasurableSet.iUnion _ _ (MeasurableSpace.generateFrom (cylinderPiSystem B)) _ _
      fun mr ↦ MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨mr.1.1, mr.1.2, rfl⟩)
  · rintro S (rfl | ⟨m, r, rfl⟩)
    · exact MeasurableSet.empty
    · exact B.measurableSet_cylinder r

private lemma prefixSwap_image_cylinder_of_le {n m : ℕ} {w : B.V n} (p₁ p₂ : B.FinPath n w)
    (hnm : n ≤ m) (q : B.RootPath m) (hq : q.take n hnm = p₁.1) :
    ∃ q' : B.RootPath m, q'.target = q.target ∧
      (B.prefixSwap p₁ p₂).toPartialEquiv '' B.cylinder q = B.cylinder q' := by
  obtain ⟨x₀, hx₀⟩ := B.nonempty_cylinder q
  have hx₀_p₁ : x₀ ∈ B.cylinder p₁.1 := hq ▸ B.cylinder_subset_cylinder_take hnm q hx₀
  have hv₀ : x₀.vert n = w := (x₀.prefixPath_target n).symm.trans (hx₀_p₁ ▸ p₁.2)
  let y₀ := B.prefixSwap p₁ p₂ x₀
  refine ⟨y₀.prefixPath m, ?_, Subset.antisymm ?_ ?_⟩
  · rw [y₀.prefixPath_target m, ← mem_cylinder_iff.1 hx₀, x₀.prefixPath_target m]
    change (B.prefixSwap p₁ p₂ x₀).vert m = x₀.vert m
    rw [B.prefixSwap_apply_of_vert_eq p₁ p₂ hv₀, PathSpace.replacePrefix_vert_of_ge _ _ hnm]
  · rintro _ ⟨x, hx, rfl⟩
    have hx_p₁ : x ∈ B.cylinder p₁.1 := hq ▸ B.cylinder_subset_cylinder_take hnm q hx
    have hv : x.vert n = w := (x.prefixPath_target n).symm.trans (hx_p₁ ▸ p₁.2)
    rw [Setoid.PartialBorelEquiv.coe_toPartialEquiv, mem_cylinder_iff]
    refine RootPath.ext_edge fun k ↦ ?_
    change (B.prefixSwap p₁ p₂ x).edge k.1 = (B.prefixSwap p₁ p₂ x₀).edge k.1
    rw [B.prefixSwap_apply_of_vert_eq p₁ p₂ hv, B.prefixSwap_apply_of_vert_eq p₁ p₂ hv₀]
    by_cases hk : k.1 < n
    · simp [hk]
    · rw [PathSpace.replacePrefix_edge_of_ge _ _ (Nat.le_of_not_lt hk),
        PathSpace.replacePrefix_edge_of_ge _ _ (Nat.le_of_not_lt hk)]
      exact congrArg (fun r ↦ r.edge k)
        ((mem_cylinder_iff.1 hx).trans (mem_cylinder_iff.1 hx₀).symm)
  · intro y hy
    have hy₀_p₂ : y₀ ∈ B.cylinder p₂.1 := (B.prefixSwap p₁ p₂).map_source hx₀_p₁
    have hy_p₂ : y ∈ B.cylinder p₂.1 := by
      have ht := B.cylinder_subset_cylinder_take hnm (y₀.prefixPath m) hy
      rwa [y₀.prefixPath_take hnm, mem_cylinder_iff.1 hy₀_p₂] at ht
    have hv_y : y.vert n = w := (y.prefixPath_target n).symm.trans (hy_p₂ ▸ p₂.2)
    refine ⟨(B.prefixSwap p₁ p₂).symm y, ?_, (B.prefixSwap p₁ p₂).right_inv hy_p₂⟩
    rw [mem_cylinder_iff, ← mem_cylinder_iff.1 hx₀]
    refine RootPath.ext_edge fun k ↦ ?_
    change (B.prefixSwap p₂ p₁ y).edge k.1 = x₀.edge k.1
    rw [B.prefixSwap_apply_of_vert_eq p₂ p₁ hv_y]
    by_cases hk : k.1 < n
    · simp only [PathSpace.replacePrefix_edge, hk, ↓reduceDIte]
      exact (congrArg (fun r ↦ r.edge ⟨k.1, hk⟩) (mem_cylinder_iff.1 hx₀_p₁)).symm
    · simp only [PathSpace.replacePrefix_edge, hk, ↓reduceDIte]
      have hyk : y.edge k.1 = y₀.edge k.1 := congrArg (fun r ↦ r.edge k) (mem_cylinder_iff.1 hy)
      rw [hyk]
      change (B.prefixSwap p₁ p₂ x₀).edge k.1 = x₀.edge k.1
      rw [B.prefixSwap_apply_of_vert_eq p₁ p₂ hv₀,
        PathSpace.replacePrefix_edge_of_ge _ _ (Nat.le_of_not_lt hk)]

private lemma measure_prefixSwap_image_eq_of_cylinder_eq {μ : Measure B.PathSpace}
    [IsFiniteMeasure μ]
    (hcyl : ∀ (n : ℕ) (w : B.V n) (p₁ p₂ : B.FinPath n w),
      μ (B.cylinder p₁.1) = μ (B.cylinder p₂.1))
    {n : ℕ} {w : B.V n} (p₁ p₂ : B.FinPath n w) {A : Set B.PathSpace}
    (hA : MeasurableSet A) (hsub : A ⊆ B.cylinder p₁.1) :
    μ ((B.prefixSwap p₁ p₂).toPartialEquiv '' A) = μ A := by
  let φ := B.prefixSwap p₁ p₂
  let ν₁ : Measure B.PathSpace := μ.restrict (B.cylinder p₁.1)
  let ν₂ : Measure B.PathSpace := (μ.restrict (B.cylinder p₂.1)).map (B.swapPrefix p₁)
  have hpre_eq : ∀ S : Set B.PathSpace,
      B.swapPrefix p₁ ⁻¹' S ∩ B.cylinder p₂.1 = φ.toPartialEquiv '' (S ∩ B.cylinder p₁.1) := by
    intro S; ext y; constructor
    · rintro ⟨hyS, hy₂⟩
      exact ⟨φ.symm y, ⟨hyS, φ.map_target hy₂⟩, φ.right_inv hy₂⟩
    · rintro ⟨x, ⟨hxS, hx₁⟩, rfl⟩
      have hleft : B.swapPrefix p₁ (φ x) = x := φ.left_inv hx₁
      exact ⟨by simpa [hleft] using hxS, φ.map_source hx₁⟩
  have hν₂_apply : ∀ {S : Set B.PathSpace}, MeasurableSet S →
      ν₂ S = μ (φ.toPartialEquiv '' (S ∩ B.cylinder p₁.1)) := fun hS ↦ by
    rw [Measure.map_apply (B.continuous_swapPrefix p₁).measurable hS,
      Measure.restrict_apply ((B.continuous_swapPrefix p₁).measurable hS), hpre_eq]
  have hν_eq : ν₁ = ν₂ := by
    refine ext_of_generate_finite (cylinderPiSystem B) (borel_eq_generateFrom_cylinderPiSystem B)
      (isPiSystem_cylinderPiSystem B) (fun S hS ↦ ?_) ?_
    · rcases hS with rfl | ⟨m, q, rfl⟩
      · simp
      · rw [Measure.restrict_apply (B.measurableSet_cylinder q),
          hν₂_apply (B.measurableSet_cylinder q)]
        rcases le_total m n with hmn | hnm
        · by_cases h : p₁.1.take m hmn = q
          · rw [B.cylinder_inter_eq_of_take_eq hmn h]
            change μ (B.cylinder p₁.1) = μ (φ.toPartialEquiv '' φ.source)
            rw [φ.toPartialEquiv.image_source_eq_target]; exact hcyl n w p₁ p₂
          · rw [B.cylinder_inter_eq_empty_of_take_ne hmn h]; simp
        · rw [inter_comm]
          by_cases h : q.take n hnm = p₁.1
          · obtain ⟨q', hq't, hq'img⟩ := prefixSwap_image_cylinder_of_le B p₁ p₂ hnm q h
            rw [B.cylinder_inter_eq_of_take_eq hnm h, hq'img]
            exact hcyl m q.target ⟨q, rfl⟩ ⟨q', hq't⟩
          · rw [B.cylinder_inter_eq_empty_of_take_ne hnm h]; simp
    · rw [Measure.restrict_apply MeasurableSet.univ, hν₂_apply MeasurableSet.univ, univ_inter]
      change μ (B.cylinder p₁.1) = μ (φ.toPartialEquiv '' φ.source)
      rw [φ.toPartialEquiv.image_source_eq_target]; exact hcyl n w p₁ p₂
  have heval := congrArg (fun ν : Measure B.PathSpace ↦ ν A) hν_eq
  dsimp only [ν₁] at heval
  rw [Measure.restrict_apply hA, hν₂_apply hA, inter_eq_self_of_subset_left hsub] at heval
  exact heval.symm

/-- A finite Borel measure `μ` on `B.PathSpace` preserves `B.tailSetoid` if and only if any two
cylinder sets terminating at the same vertex have equal `μ`-measure. -/
theorem isMeasurePreserving_tailSetoid_iff (μ : Measure B.PathSpace) [IsFiniteMeasure μ] :
    B.tailSetoid.IsMeasurePreserving μ ↔
      ∀ (n : ℕ) (w : B.V n) (p₁ p₂ : B.FinPath n w),
        μ (B.cylinder p₁.1) = μ (B.cylinder p₂.1) := by
  refine ⟨B.measure_cylinder_eq_of_isMeasurePreserving, fun hcyl ↦ ?_⟩
  rw [Setoid.isMeasurePreserving_def]
  intro θ C hC hsub
  classical
  let Idx := Σ (n : ℕ) (w : B.V n), B.FinPath n w × B.FinPath n w
  have _ : Nonempty Idx :=
    ⟨⟨0, B.root, (B.finPathZeroUnique B.root).default, (B.finPathZeroUnique B.root).default⟩⟩
  obtain ⟨γ, hγ⟩ := exists_surjective_nat Idx
  let φ : ℕ → Setoid.PartialBorelEquiv B.tailSetoid :=
    fun k ↦ B.prefixSwap (γ k).2.2.1 (γ k).2.2.2
  let fC : C → B.PathSpace := fun x ↦ θ (⟨x.1, hsub x.2⟩ : θ.source)
  have hfC : Measurable fC := θ.measurable_toFun.comp (Measurable.subtype_mk measurable_subtype_coe)
  let matchSet : ℕ → Set C := fun k ↦ {x : C | x.1 ∈ (φ k).source ∧ fC x = φ k x.1}
  have hmatch_meas : ∀ k, MeasurableSet (matchSet k) := fun k ↦ by
    change MeasurableSet
      (Subtype.val ⁻¹' (φ k).source ∩ {x : C | fC x = B.swapPrefix (γ k).2.2.2 x.1})
    exact ((φ k).measurableSet_source.preimage measurable_subtype_coe).inter
      (measurableSet_eq_fun hfC ((B.continuous_swapPrefix (γ k).2.2.2).measurable.comp
        measurable_subtype_coe))
  let D : ℕ → Set C := fun k ↦ matchSet k \ ⋃ j : Fin k, matchSet j.1
  let Cseq : ℕ → Set B.PathSpace := fun k ↦ Subtype.val '' D k
  have hCseq_meas : ∀ k, MeasurableSet (Cseq k) := fun k ↦
    (MeasurableEmbedding.subtype_coe hC).measurableSet_image.2
      ((hmatch_meas k).diff (MeasurableSet.iUnion fun j : Fin k ↦ hmatch_meas j.1))
  have hCseq_sub : ∀ k, Cseq k ⊆ C := by rintro _ _ ⟨x, _, rfl⟩; exact x.2
  have hCseq_disj : Pairwise (Disjoint on Cseq) := by
    intro i j hij; rw [Function.onFun, Set.disjoint_left]
    rintro _ ⟨x, hxi, rfl⟩ ⟨y, hyj, hxy⟩
    obtain rfl : x = y := Subtype.ext hxy.symm
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hyj.2 (mem_iUnion.2 ⟨⟨i, hlt⟩, hxi.1⟩)
    · exact hxi.2 (mem_iUnion.2 ⟨⟨j, hgt⟩, hyj.1⟩)
  have hCseq_union : ⋃ k, Cseq k = C := by
    refine Subset.antisymm (iUnion_subset hCseq_sub) fun x hx ↦ ?_
    obtain ⟨n, hn⟩ := θ.rel_apply (hsub hx)
    have hv : (θ x).vert n = x.vert n := by rw [← (θ x).src_edge n, ← hn n le_rfl, x.src_edge n]
    let p₁ : B.FinPath n (x.vert n) := x.finPrefix n
    let p₂ : B.FinPath n (x.vert n) := ⟨(θ x).prefixPath n, ((θ x).prefixPath_target n).trans hv⟩
    obtain ⟨m, hm⟩ := hγ ⟨n, x.vert n, p₁, p₂⟩
    have hex : ∃ k : ℕ, (⟨x, hx⟩ : C) ∈ matchSet k := ⟨m, by
      change x ∈ (φ m).source ∧ θ x = φ m x
      dsimp only [φ]; rw [hm]
      refine ⟨rfl, PathSpace.ext_edge fun j ↦ ?_⟩
      rw [B.prefixSwap_apply_of_vert_eq p₁ p₂ rfl]
      by_cases hj : j < n
      · rw [PathSpace.replacePrefix_edge_of_lt _ _ hj]; rfl
      · rw [PathSpace.replacePrefix_edge_of_ge _ _ (Nat.le_of_not_lt hj)]
        exact (hn j (Nat.le_of_not_lt hj)).symm⟩
    refine mem_iUnion.2 ⟨Nat.find hex, ⟨x, hx⟩, ⟨Nat.find_spec hex, fun hmem ↦ ?_⟩, rfl⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 hmem
    exact Nat.find_min hex j.2 hj
  have himg_eq : ∀ k, θ.toPartialEquiv '' Cseq k = (φ k).toPartialEquiv '' Cseq k := fun k ↦ by
    ext y; constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z.1, ⟨z, hz, rfl⟩, hz.1.2.symm⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z.1, ⟨z, hz, rfl⟩, hz.1.2⟩
  have himg_disj : Pairwise (Disjoint on fun k ↦ θ.toPartialEquiv '' Cseq k) := by
    intro i j hij; rw [Function.onFun, Set.disjoint_left]
    rintro _ ⟨x, hxi, rfl⟩ ⟨y, hyj, hxy⟩
    obtain rfl : x = y := θ.toPartialEquiv.injOn (hsub (hCseq_sub i hxi))
      (hsub (hCseq_sub j hyj)) hxy.symm
    exact Set.disjoint_left.1 (hCseq_disj hij) hxi hyj
  have himg_meas : ∀ k, MeasurableSet (θ.toPartialEquiv '' Cseq k) := fun k ↦
    θ.measurableSet_image_of_subset_source (hCseq_meas k) ((hCseq_sub k).trans hsub)
  calc
    μ (θ.toPartialEquiv '' C) = μ (⋃ k, θ.toPartialEquiv '' Cseq k) := by
      rw [← image_iUnion, hCseq_union]
    _ = ∑' k, μ (θ.toPartialEquiv '' Cseq k) := measure_iUnion himg_disj himg_meas
    _ = ∑' k, μ (Cseq k) := by
      congr 1; ext k; rw [himg_eq k]
      exact measure_prefixSwap_image_eq_of_cylinder_eq B hcyl (γ k).2.2.1 (γ k).2.2.2
        (hCseq_meas k) (fun _ ⟨z, hz, hzx⟩ ↦ hzx ▸ hz.1.1)
    _ = μ (⋃ k, Cseq k) := (measure_iUnion hCseq_disj hCseq_meas).symm
    _ = μ C := by rw [hCseq_union]

/-! ### 5. Topological transitivity and five-way connectivity characterization -/

/-- Topological transitivity of `B.tailSetoid` on `B.PathSpace`. -/
def IsTopologicallyTransitive : Prop :=
  ∀ U V : Set B.PathSpace, IsOpen U → IsOpen V → U.Nonempty → V.Nonempty →
    ∃ x ∈ U, ∃ y ∈ V, B.tailSetoid x y

theorem isTopologicallyTransitive_def :
    B.IsTopologicallyTransitive =
      ∀ U V : Set B.PathSpace, IsOpen U → IsOpen V → U.Nonempty → V.Nonempty →
        ∃ x ∈ U, ∃ y ∈ V, B.tailSetoid x y := by rfl

@[grind =]
theorem isTopologicallyTransitive_iff :
    B.IsTopologicallyTransitive ↔
      ∀ U V : Set B.PathSpace, IsOpen U → IsOpen V → U.Nonempty → V.Nonempty →
        ∃ x ∈ U, ∃ y ∈ V, B.tailSetoid x y := Iff.rfl

private lemma isTopologicallyTransitive_of_isConnected (h : B.IsConnected) :
    B.IsTopologicallyTransitive := by
  intro U V hUo hVo ⟨x₀, hx₀⟩ ⟨y₀, hy₀⟩
  obtain ⟨n₁, hn₁⟩ := (B.isOpen_iff_forall_exists_cylinder.1 hUo) x₀ hx₀
  obtain ⟨n₂, hn₂⟩ := (B.isOpen_iff_forall_exists_cylinder.1 hVo) y₀ hy₀
  let n := max n₁ n₂
  obtain ⟨m, _, w, hr₁, hr₂⟩ := h n (x₀.vert n) (y₀.vert n)
  obtain ⟨q₁, hq₁⟩ := hr₁.exists_finPath_take_eq (x₀.finPrefix n)
  obtain ⟨q₂, hq₂⟩ := hr₂.exists_finPath_take_eq (y₀.finPrefix n)
  let x := q₁.1.extend
  have hx_pre : x.prefixPath m = q₁.1 := q₁.1.extend_prefixPath
  have hx_vert : x.vert m = w := (x.prefixPath_target m).symm.trans (hx_pre ▸ q₁.2)
  have hxU : x ∈ U := hn₁ (B.cylinder_subset_cylinder_take (le_max_left n₁ n₂) (x₀.prefixPath n)
    (by rw [mem_cylinder_iff, ← x.prefixPath_take hr₁.le, hx_pre, hq₁, x₀.coe_finPrefix]))
  let q₂' : B.FinPath m (x.vert m) := ⟨q₂.1, q₂.2.trans hx_vert.symm⟩
  refine ⟨x, hxU, x.replacePrefix q₂', hn₂ (B.cylinder_subset_cylinder_take (le_max_right n₁ n₂)
    (y₀.prefixPath n) ?_), B.tailSetoid_replacePrefix x q₂'⟩
  rw [mem_cylinder_iff, ← (x.replacePrefix q₂').prefixPath_take hr₂.le,
    x.replacePrefix_prefixPath q₂', hq₂, y₀.coe_finPrefix]

private lemma isConnected_of_isTopologicallyTransitive (h : B.IsTopologicallyTransitive) :
    B.IsConnected := by
  intro n v₁ v₂
  obtain ⟨x, hx₁, y, hy₂, N, hxy⟩ := h (B.vertCylinder n v₁) (B.vertCylinder n v₂)
    (B.isClopen_vertCylinder n v₁).isOpen (B.isClopen_vertCylinder n v₂).isOpen
    (B.nonempty_vertCylinder n v₁) (B.nonempty_vertCylinder n v₂)
  let m := max (n + 1) N
  have hm : m > n := Nat.lt_of_succ_le (le_max_left (n + 1) N)
  have hnm : n ≤ m := Nat.le_of_lt hm
  have hvw : x.vert m = y.vert m := by
    rw [← x.src_edge m, hxy m (le_max_right (n + 1) N), y.src_edge m]
  refine ⟨m, hm, x.vert m, ?_, ?_⟩
  · have hr := (x.prefixPath m).reaches_take_target hnm
    rwa [x.prefixPath_take hnm, x.prefixPath_target, x.prefixPath_target,
      mem_vertCylinder_iff.1 hx₁] at hr
  · have hr := (y.prefixPath m).reaches_take_target hnm
    rwa [y.prefixPath_take hnm, y.prefixPath_target, y.prefixPath_target,
      mem_vertCylinder_iff.1 hy₂, ← hvw] at hr

/-- Five-way equivalence characterizing connectivity of a Bratteli diagram via topological
transitivity of `B.tailSetoid`, nowhere density of proper closed tail-invariant sets, existence of
a dense tail orbit, and residuality of points with dense tail orbit. -/
theorem isConnected_tfae :
    List.TFAE
      [B.IsConnected,
       B.IsTopologicallyTransitive,
       ∀ F : Set B.PathSpace, IsClosed F → B.tailSetoid.IsInvariantSet F → F ≠ univ →
         IsNowhereDense F,
       ∃ x : B.PathSpace, Dense (B.tailOrbit x),
       {x : B.PathSpace | Dense (B.tailOrbit x)} ∈ residual B.PathSpace] := by
  tfae_have 1 → 2 := B.isTopologicallyTransitive_of_isConnected
  tfae_have 2 → 1 := B.isConnected_of_isTopologicallyTransitive
  tfae_have 2 → 3 := by
    intro htrans F hFc hFinv hFne
    rw [IsNowhereDense, hFc.closure_eq, eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨y, hy⟩ := (ne_univ_iff_exists_notMem F).1 hFne
    obtain ⟨u, hu, v, hv, huv⟩ := htrans (interior F) Fᶜ isOpen_interior hFc.isOpen_compl
      ⟨x, hx⟩ ⟨y, hy⟩
    exact hv (hFinv huv (interior_subset hu))
  tfae_have 3 → 2 := by
    intro hnowhere U V hUo hVo hUne hVne
    let S : Set B.PathSpace := {x | ∃ y ∈ U, B.tailSetoid x y}
    have hSo : IsOpen S := B.isOpen_tailSaturation hUo
    have hSinv : B.tailSetoid.IsInvariantSet S :=
      fun _ _ hxy ⟨z, hzU, hxz⟩ ↦ ⟨z, hzU, B.tailSetoid.trans (B.tailSetoid.symm hxy) hxz⟩
    have hSne : Sᶜ ≠ univ := by
      obtain ⟨u, hu⟩ := hUne; intro hall
      exact (eq_univ_iff_forall.1 hall u) ⟨u, hu, B.tailSetoid.refl u⟩
    have hnd := hnowhere Sᶜ hSo.isClosed_compl hSinv.compl hSne
    rw [IsNowhereDense, hSo.isClosed_compl.closure_eq] at hnd
    by_contra! hdisj
    have hsub : V ⊆ Sᶜ := fun v hv ⟨u, hu, hvu⟩ ↦ hdisj u hu v hv (B.tailSetoid.symm hvu)
    obtain ⟨v, hv⟩ := hVne
    have hv_int : v ∈ interior Sᶜ := interior_maximal hsub hVo hv
    rw [hnd] at hv_int; exact hv_int
  tfae_have 2 → 5 := by
    intro htrans
    let Idx := Σ n : ℕ, B.RootPath n
    let G : Idx → Set B.PathSpace := fun np ↦ {x | ∃ y ∈ B.cylinder np.2, B.tailSetoid x y}
    have hGo : ∀ np, IsOpen (G np) := fun np ↦
      B.isOpen_tailSaturation (B.isClopen_cylinder np.2).isOpen
    have hGd : ∀ np, Dense (G np) := fun np ↦ dense_iff_inter_open.2 fun U hUo hUne ↦
      let ⟨x, hxU, y, hyC, hxy⟩ := htrans U (B.cylinder np.2) hUo
        (B.isClopen_cylinder np.2).isOpen hUne (B.nonempty_cylinder np.2)
      ⟨x, hxU, y, hyC, hxy⟩
    have heq : {x : B.PathSpace | Dense (B.tailOrbit x)} = ⋂ np : Idx, G np := by
      ext x
      simp only [mem_ofPred_eq, B.dense_iff_forall_cylinder, mem_iInter, G, tailOrbit_def,
        Set.Nonempty, mem_inter_iff]
      exact ⟨fun h ⟨n, p⟩ ↦ let ⟨y, hx, hp⟩ := h n p; ⟨y, hp, hx⟩,
        fun h n p ↦ let ⟨y, hp, hx⟩ := h ⟨n, p⟩; ⟨y, hx, hp⟩⟩
    rw [heq]
    exact residual_of_dense_Gδ (.iInter_of_isOpen hGo) (dense_iInter_of_isOpen hGo hGd)
  tfae_have 5 → 4 := fun hres ↦ (dense_of_mem_residual hres).nonempty
  tfae_have 4 → 2 := by
    rintro ⟨x₀, hd⟩ U V hUo hVo hUne hVne
    obtain ⟨x, hxU, hx₀⟩ := hd.inter_open_nonempty U hUo hUne
    obtain ⟨y, hyV, hy₀⟩ := hd.inter_open_nonempty V hVo hVne
    exact ⟨x, hxU, y, hyV, B.tailSetoid.trans (B.tailSetoid.symm hx₀) hy₀⟩
  tfae_finish

/-- A Bratteli diagram is connected if and only if its tail equivalence relation is topologically
transitive. -/
theorem isConnected_iff_isTopologicallyTransitive :
    B.IsConnected ↔ B.IsTopologicallyTransitive :=
  ⟨B.isTopologicallyTransitive_of_isConnected, B.isConnected_of_isTopologicallyTransitive⟩

end TailEquivalence

/-- A connected Bratteli diagram has topologically transitive tail equivalence relation. -/
theorem IsConnected.isTopologicallyTransitive {B : BratteliDiagram.{u, v}} (h : B.IsConnected) :
    B.IsTopologicallyTransitive :=
  isTopologicallyTransitive_of_isConnected B h

/-- In a connected Bratteli diagram, the set of paths with dense tail orbit is residual. -/
theorem IsConnected.dense_tailOrbit_mem_residual {B : BratteliDiagram.{u, v}}
    (h : B.IsConnected) :
    {x : B.PathSpace | Dense (B.tailOrbit x)} ∈ residual B.PathSpace :=
  ((B.isConnected_tfae).out 1 5).1 h

end BratteliDiagram

/-! ### 6. Concrete `[Nontrivial]` connected and disconnected witnesses -/

section Examples

/-- The dyadic Bratteli diagram with one vertex at every level (`Unit`) and two parallel edges
(`Bool`) between consecutive levels, realizing Cantor space `ℕ → Bool` and $E_0$. -/
@[expose] def dyadicDiagram : BratteliDiagram where
  V _ := Unit; E _ := Bool; src _ _ := (); tgt _ _ := ()
  finite_V _ := inferInstance; finite_E _ := inferInstance
  nonempty_root := ⟨()⟩; subsingleton_root := inferInstance
  surjective_src _ := fun () ↦ ⟨false, rfl⟩; surjective_tgt _ := fun () ↦ ⟨false, rfl⟩

/-- Constant infinite path in `dyadicDiagram.PathSpace` repeating edge `b : Bool`. -/
def dyadicConstPath (b : Bool) : dyadicDiagram.PathSpace where
  edge _ := b; tgt_eq_src _ := rfl

@[simp, grind =] theorem dyadicConstPath_edge (b : Bool) (n : ℕ) :
    (dyadicConstPath b).edge n = b := by rfl

/-- `dyadicDiagram.PathSpace` is `[Nontrivial]`. -/
instance instNontrivialDyadicDiagramPathSpace : Nontrivial dyadicDiagram.PathSpace :=
  ⟨⟨dyadicConstPath false, dyadicConstPath true, fun h ↦
    Bool.false_ne_true (congrArg (fun x ↦ x.edge 0) h)⟩⟩

/-- `dyadicDiagram` is connected. -/
theorem dyadicDiagram_isConnected : dyadicDiagram.IsConnected :=
  fun n () () ↦ ⟨n + 1, Nat.lt_succ_self n, (),
    (BratteliDiagram.Reaches.refl (B := dyadicDiagram) (n := n) ()).step false rfl,
    (BratteliDiagram.Reaches.refl (B := dyadicDiagram) (n := n) ()).step false rfl⟩

/-- `dyadicDiagram` is topologically transitive. -/
theorem dyadicDiagram_isTopologicallyTransitive : dyadicDiagram.IsTopologicallyTransitive :=
  dyadicDiagram_isConnected.isTopologicallyTransitive

/-- Every tail orbit in `dyadicDiagram.PathSpace` is dense. -/
theorem dense_tailOrbit_dyadicDiagram (x : dyadicDiagram.PathSpace) :
    Dense (dyadicDiagram.tailOrbit x) := by
  rw [dyadicDiagram.dense_iff_forall_cylinder]
  intro n p
  let p' : dyadicDiagram.FinPath n (x.vert n) := ⟨p, rfl⟩
  exact ⟨x.replacePrefix p', dyadicDiagram.tailSetoid_replacePrefix x p',
    x.replacePrefix_prefixPath p'⟩

/-- Dirac point masses on `dyadicDiagram.PathSpace` do not preserve `dyadicDiagram.tailSetoid`. -/
theorem not_isMeasurePreserving_tailSetoid_dirac_dyadicDiagram (b : Bool) :
    ¬ dyadicDiagram.tailSetoid.IsMeasurePreserving (Measure.dirac (dyadicConstPath b)) := by
  intro hmp
  let p₁ : dyadicDiagram.FinPath 1 () := ⟨(dyadicConstPath b).prefixPath 1, rfl⟩
  let p₂ : dyadicDiagram.FinPath 1 () := ⟨(dyadicConstPath (!b)).prefixPath 1, rfl⟩
  have heq := dyadicDiagram.measure_cylinder_eq_of_isMeasurePreserving hmp 1 () p₁ p₂
  rw [Measure.dirac_apply' _ (dyadicDiagram.measurableSet_cylinder p₁.1),
    Measure.dirac_apply' _ (dyadicDiagram.measurableSet_cylinder p₂.1)] at heq
  have hmem₁ : dyadicConstPath b ∈ dyadicDiagram.cylinder p₁.1 := rfl
  have hmem₂ : dyadicConstPath b ∉ dyadicDiagram.cylinder p₂.1 := fun hm ↦ by
    have h0 : b = !b := congrArg (fun r : dyadicDiagram.RootPath 1 ↦ r.edge ⟨0, Nat.zero_lt_one⟩) hm
    cases b <;> cases h0
  rw [indicator_of_mem hmem₁, indicator_of_notMem hmem₂] at heq
  exact one_ne_zero heq

/-- Disconnected two-strand Bratteli diagram with unique root `Unit` at level $0$, two vertices
`Bool` at every level $n + 1$, two root edges `Bool` at level $0$, and two parallel
strand-preserving edges `Bool × Bool` (`(b, _)` connecting `b` to `b`) at every level $n + 1$. -/
@[expose] def twoStrandDiagram : BratteliDiagram where
  V | 0 => Unit | _ + 1 => Bool
  E | 0 => Bool | _ + 1 => Bool × Bool
  src | 0 => fun _ ↦ () | _ + 1 => Prod.fst
  tgt | 0 => id | _ + 1 => Prod.fst
  finite_V | 0 => inferInstanceAs (Finite Unit) | _ + 1 => inferInstanceAs (Finite Bool)
  finite_E | 0 => inferInstanceAs (Finite Bool) | _ + 1 => inferInstanceAs (Finite (Bool × Bool))
  nonempty_root := ⟨()⟩
  subsingleton_root := inferInstanceAs (Subsingleton Unit)
  surjective_src | 0 => fun () ↦ ⟨false, rfl⟩ | _ + 1 => fun b ↦ ⟨(b, false), rfl⟩
  surjective_tgt | 0 => fun b ↦ ⟨b, rfl⟩ | _ + 1 => fun b ↦ ⟨(b, false), rfl⟩

/-- Canonical strand path in `twoStrandDiagram.PathSpace` staying on strand `b : Bool`. -/
def twoStrandPath (b : Bool) : twoStrandDiagram.PathSpace where
  edge | 0 => b | _ + 1 => (b, false)
  tgt_eq_src | 0 => rfl | _ + 1 => rfl

/-- `twoStrandDiagram.PathSpace` is `[Nontrivial]`. -/
instance instNontrivialTwoStrandDiagramPathSpace : Nontrivial twoStrandDiagram.PathSpace :=
  ⟨⟨twoStrandPath false, twoStrandPath true, fun h ↦
    Bool.false_ne_true (congrArg (fun x ↦ x.edge 0) h)⟩⟩

private def twoStrandTag : ∀ (n : ℕ), twoStrandDiagram.V n → Option Bool
  | 0, _ => none
  | _ + 1, b => some b

private lemma twoStrandTag_step :
    ∀ {k : ℕ}, 1 ≤ k → ∀ {u : twoStrandDiagram.V k} (e : twoStrandDiagram.E k),
      twoStrandDiagram.src k e = u →
      twoStrandTag k u = twoStrandTag (k + 1) (twoStrandDiagram.tgt k e)
  | 0, hk, _, _, _ => absurd hk (Nat.not_succ_le_zero 0)
  | _ + 1, _, _, _, he => by rw [← he]; rfl

private lemma twoStrandTag_eq_of_reaches {m n : ℕ} {v : twoStrandDiagram.V m}
    {w : twoStrandDiagram.V n} (h : twoStrandDiagram.Reaches m n v w) (hm : 1 ≤ m) :
    twoStrandTag m v = twoStrandTag n w := by
  induction h with
  | refl => rfl
  | step h' e he ih => exact ih.trans (twoStrandTag_step (hm.trans h'.le) e he)

/-- `twoStrandDiagram` is not connected because vertices `false` and `true` at level $1$ have
disjoint downward reachable sets. -/
theorem not_isConnected_twoStrandDiagram : ¬ twoStrandDiagram.IsConnected := by
  intro hconn
  obtain ⟨_, _, _, hr_f, hr_t⟩ := hconn 1 (false : Bool) (true : Bool)
  have hf := twoStrandTag_eq_of_reaches hr_f le_rfl
  have ht := twoStrandTag_eq_of_reaches hr_t le_rfl
  exact Option.some_injective Bool (hf.trans ht.symm) |> Bool.false_ne_true

/-- `twoStrandDiagram` is not topologically transitive. -/
theorem not_isTopologicallyTransitive_twoStrandDiagram :
    ¬ twoStrandDiagram.IsTopologicallyTransitive := by
  rw [← twoStrandDiagram.isConnected_iff_isTopologicallyTransitive]
  exact not_isConnected_twoStrandDiagram

end Examples

end PaperLib.Dynamics
