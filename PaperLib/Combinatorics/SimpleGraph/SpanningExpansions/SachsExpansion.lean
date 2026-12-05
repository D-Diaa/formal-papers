module

public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

import PaperLib.Combinatorics.SimpleGraph.Kneser
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.LinearAlgebra.Matrix.Charpoly.Reverse

/-!
# Elementary Graphs, Elementary Subgraphs, and the Sachs Coefficient Theorem

This module formalizes elementary graphs (`SimpleGraph.IsElemGraph`), isomorphism classes of
`r`-vertex elementary graphs (`SimpleGraph.ElemIsoClass r`), elementary subgraphs
(`SimpleGraph.ElemSubgraph`, `SimpleGraph.IsElemSubgraph`), and the Sachs coefficient theorem for
`det (1 - X A(G))` and `det (X I - A(G))` over any commutative ring.

## Main declarations

* `SimpleGraph.IsElemGraph`, `SimpleGraph.isElemGraph_def`, `SimpleGraph.isElemGraph_iff`,
  `SimpleGraph.Iso.isElemGraph_iff`, `SimpleGraph.edgeCompCount`, `SimpleGraph.cycleCompCount`,
  `SimpleGraph.not_isElemGraph_top_fin_one`, `SimpleGraph.not_isElemGraph_pathGraph_three`:
  elementary graphs (components `K₂` or `cycleGraph m`, `m ≥ 3`) and component counts.
* `SimpleGraph.ElemIsoClass`, `SimpleGraph.ElemIsoClass.mk`, `SimpleGraph.ElemIsoClass.copyCount`,
  `SimpleGraph.ElemIsoClass.autCount`, `SimpleGraph.ElemIsoClass.copyCount_mul_autCount`:
  isomorphism classes of `r`-vertex elementary graphs and copy/automorphism counts.
* `SimpleGraph.ElemSubgraph`, `SimpleGraph.IsDicycle`, `SimpleGraph.IsElemSubgraph`,
  `SimpleGraph.toElemSubgraph`, `SimpleGraph.elemSubgraphs`, `SimpleGraph.mem_elemSubgraphs_iff`:
  elementary subgraphs of `G` on `r` vertices as disjoint unions of edges and undirected cycles.
* `SimpleGraph.coeff_charpolyRev_adjMatrix_eq_sum_elemSubgraphs`,
  `SimpleGraph.coeff_charpolyRev_adjMatrix_eq_sum_elemIsoClass`,
  `SimpleGraph.coeff_charpolyRev_adjMatrix`, `SimpleGraph.coeff_charpoly_adjMatrix_card_sub`,
  `SimpleGraph.coeff_charpolyRev_adjMatrix_top_fin_two`,
  `SimpleGraph.coeff_charpolyRev_adjMatrix_top_fin_three`:
  the Sachs coefficient theorem over `ℤ` and over an arbitrary commutative ring `R`, together with
  explicit evaluations on `K₂` and `K₃`.
-/

public section

open Finset Function Matrix Polynomial

namespace SimpleGraph

/-! ### 1. Elementary Graphs and Component Counts -/

section ElemGraphs

/-- A simple graph `H` is an *elementary graph* (or Sachs graph) if every connected component of
`H` is isomorphic either to `K₂` (`⊤ : SimpleGraph (Fin 2)`) or to `cycleGraph m` (`m ≥ 3`). -/
def IsElemGraph {W : Type*} (H : SimpleGraph W) : Prop :=
  ∀ c : H.ConnectedComponent, Nonempty (c.toSimpleGraph ≃g (⊤ : SimpleGraph (Fin 2))) ∨
    ∃ m ≥ 3, Nonempty (c.toSimpleGraph ≃g cycleGraph m)

/-- Definitional unfolding of `SimpleGraph.IsElemGraph`. -/
theorem isElemGraph_def {W : Type*} (H : SimpleGraph W) :
    H.IsElemGraph = (∀ c : H.ConnectedComponent, Nonempty (c.toSimpleGraph ≃g
      (⊤ : SimpleGraph (Fin 2))) ∨ ∃ m ≥ 3, Nonempty (c.toSimpleGraph ≃g cycleGraph m)) := by rfl

/-- Characterization of `SimpleGraph.IsElemGraph`. -/
theorem isElemGraph_iff {W : Type*} {H : SimpleGraph W} :
    H.IsElemGraph ↔ ∀ c : H.ConnectedComponent, Nonempty (c.toSimpleGraph ≃g
      (⊤ : SimpleGraph (Fin 2))) ∨ ∃ m ≥ 3, Nonempty (c.toSimpleGraph ≃g cycleGraph m) := by rfl

private def connectedComponentIsoToSimpleGraph {W₁ W₂ : Type*}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (e : H₁ ≃g H₂) (c : H₁.ConnectedComponent) :
    c.toSimpleGraph ≃g (e.connectedComponentEquiv c).toSimpleGraph where
  toEquiv := ConnectedComponent.isoEquivSupp e c; map_rel_iff' := e.map_rel_iff

/-- `SimpleGraph.IsElemGraph` is invariant under graph isomorphism. -/
theorem Iso.isElemGraph_iff {W₁ W₂ : Type*} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (e : H₁ ≃g H₂) : H₁.IsElemGraph ↔ H₂.IsElemGraph := by
  refine ⟨fun h c₂ ↦ ?_, fun h c₁ ↦ ?_⟩
  · let c₁ := e.connectedComponentEquiv.symm c₂
    have hcomp : c₁.toSimpleGraph ≃g c₂.toSimpleGraph := by
      have hc := connectedComponentIsoToSimpleGraph e c₁
      rwa [e.connectedComponentEquiv.apply_symm_apply] at hc
    rcases h c₁ with f | ⟨m, hm, f⟩
    exacts [Or.inl (f.map fun φ ↦ hcomp.symm.trans φ),
      Or.inr ⟨m, hm, f.map fun φ ↦ hcomp.symm.trans φ⟩]
  · have hcomp := connectedComponentIsoToSimpleGraph e c₁
    rcases h (e.connectedComponentEquiv c₁) with f | ⟨m, hm, f⟩
    exacts [Or.inl (f.map fun φ ↦ hcomp.trans φ), Or.inr ⟨m, hm, f.map fun φ ↦ hcomp.trans φ⟩]

/-- The number of connected components of `H` isomorphic to `K₂` (`⊤ : SimpleGraph (Fin 2)`). -/
noncomputable def edgeCompCount {W : Type*} (H : SimpleGraph W) : ℕ :=
  Nat.card {c : H.ConnectedComponent // Nonempty (c.toSimpleGraph ≃g (⊤ : SimpleGraph (Fin 2)))}

/-- Definitional unfolding of `SimpleGraph.edgeCompCount`. -/
theorem edgeCompCount_def {W : Type*} (H : SimpleGraph W) :
    H.edgeCompCount = Nat.card {c : H.ConnectedComponent //
      Nonempty (c.toSimpleGraph ≃g (⊤ : SimpleGraph (Fin 2)))} := by rfl

/-- The number of connected components of `H` isomorphic to `cycleGraph m` (`m ≥ 3`). -/
noncomputable def cycleCompCount {W : Type*} (H : SimpleGraph W) : ℕ :=
  Nat.card {c : H.ConnectedComponent // ∃ m ≥ 3, Nonempty (c.toSimpleGraph ≃g cycleGraph m)}

/-- Definitional unfolding of `SimpleGraph.cycleCompCount`. -/
theorem cycleCompCount_def {W : Type*} (H : SimpleGraph W) :
    H.cycleCompCount = Nat.card {c : H.ConnectedComponent //
      ∃ m ≥ 3, Nonempty (c.toSimpleGraph ≃g cycleGraph m)} := by rfl

/-- Graph isomorphisms preserve `SimpleGraph.edgeCompCount`. -/
theorem edgeCompCount_congr_iso {W₁ W₂ : Type*} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (e : H₁ ≃g H₂) : H₁.edgeCompCount = H₂.edgeCompCount := by
  rw [edgeCompCount_def, edgeCompCount_def]
  refine Nat.card_congr (Equiv.subtypeEquiv e.connectedComponentEquiv fun c ↦ ?_)
  have hc := connectedComponentIsoToSimpleGraph e c
  exact ⟨fun ⟨f⟩ ↦ ⟨hc.symm.trans f⟩, fun ⟨f⟩ ↦ ⟨hc.trans f⟩⟩

/-- Graph isomorphisms preserve `SimpleGraph.cycleCompCount`. -/
theorem cycleCompCount_congr_iso {W₁ W₂ : Type*} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (e : H₁ ≃g H₂) : H₁.cycleCompCount = H₂.cycleCompCount := by
  rw [cycleCompCount_def, cycleCompCount_def]
  refine Nat.card_congr (Equiv.subtypeEquiv e.connectedComponentEquiv fun c ↦ ?_)
  have hc := connectedComponentIsoToSimpleGraph e c
  exact ⟨fun ⟨m, hm, ⟨f⟩⟩ ↦ ⟨m, hm, ⟨hc.symm.trans f⟩⟩, fun ⟨m, hm, ⟨f⟩⟩ ↦ ⟨m, hm, ⟨hc.trans f⟩⟩⟩

/-- Any graph on an empty vertex type is vacuously an elementary graph. -/
theorem isElemGraph_of_isEmpty {W : Type*} [IsEmpty W] (H : SimpleGraph W) : H.IsElemGraph :=
  fun c ↦ isEmptyElim c

/-- `K₂` (`⊤ : SimpleGraph (Fin 2)`) is an elementary graph. -/
theorem isElemGraph_top_fin_two : (⊤ : SimpleGraph (Fin 2)).IsElemGraph := fun c ↦
  Or.inl ⟨⟨Equiv.subtypeUnivEquiv (fun x ↦ by
    change x ∈ c.supp; rw [ConnectedComponent.top_supp_eq_univ]; trivial), fun {_ _} ↦ Iff.rfl⟩⟩

/-- Every cycle graph `cycleGraph m` with `m ≥ 3` is an elementary graph. -/
theorem isElemGraph_cycleGraph {m : ℕ} (hm : 3 ≤ m) : (cycleGraph m).IsElemGraph := fun c ↦
  Or.inr ⟨m, hm, ⟨⟨Equiv.subtypeUnivEquiv (fun x ↦ by
    obtain ⟨u, rfl⟩ := c.exists_rep
    exact ConnectedComponent.sound (preconnected_cycleGraph x u)), fun {_ _} ↦ Iff.rfl⟩⟩⟩

/-- The `3`-cycle `cycleGraph 3` is an elementary graph. -/
theorem isElemGraph_cycleGraph_three : (cycleGraph 3).IsElemGraph := isElemGraph_cycleGraph le_rfl

/-- `K₁` (`⊤ : SimpleGraph (Fin 1)`) is not an elementary graph. -/
theorem not_isElemGraph_top_fin_one : ¬ (⊤ : SimpleGraph (Fin 1)).IsElemGraph := fun h ↦ by
  have hc := h ((⊤ : SimpleGraph (Fin 1)).connectedComponentMk 0)
  have hle : Nat.card ((⊤ : SimpleGraph (Fin 1)).connectedComponentMk 0) ≤ 1 :=
    (Nat.card_le_card_of_injective (Subtype.val : _ → Fin 1) Subtype.val_injective).trans_eq
      (Nat.card_fin 1)
  rcases hc with f | ⟨m, hm, f⟩ <;>
    exact f.elim fun φ ↦ by have := Nat.card_congr φ.toEquiv; rw [Nat.card_fin] at this; omega

/-- The `3`-vertex path `pathGraph 3` is not an elementary graph. -/
theorem not_isElemGraph_pathGraph_three : ¬ (pathGraph 3).IsElemGraph := fun h ↦ by
  let K := (pathGraph 3).connectedComponentMk 0
  have hc_iso : (pathGraph 3) ≃g K.toSimpleGraph :=
    ⟨(Equiv.subtypeUnivEquiv
      (fun x ↦ ConnectedComponent.sound (preconnected_pathGraph 3 x 0))).symm, Iff.rfl⟩
  rcases h K with f | ⟨m, hm, f⟩ <;> refine f.elim fun φ ↦ ?_
  · have := Nat.card_congr (hc_iso.trans φ).toEquiv; rw [Nat.card_fin, Nat.card_fin] at this; omega
  · have hcard := Nat.card_congr (hc_iso.trans φ).toEquiv
    rw [Nat.card_fin, Nat.card_fin] at hcard; have heq : m = 3 := hcard.symm; subst heq
    let g : pathGraph 3 ≃g (⊤ : SimpleGraph (Fin 3)) := by
      have hg := hc_iso.trans φ; rwa [cycleGraph_three_eq_top] at hg
    have hne : g 0 ≠ g 2 := fun h02 ↦ by have := g.injective h02; revert this; decide
    have hadj : (pathGraph 3).Adj 0 2 := g.map_rel_iff.mp hne; revert hadj; decide

end ElemGraphs

/-! ### 2. Isomorphism Classes of Elementary Graphs on `r` Vertices -/

section ElemIsoClass

/-- Setoid on `r`-vertex elementary graphs on `Fin r` given by graph isomorphism. -/
def elemGraphSetoid (r : ℕ) : Setoid {H : SimpleGraph (Fin r) // H.IsElemGraph} where
  r p q := Nonempty (p.1 ≃g q.1)
  iseqv := ⟨fun _ ↦ ⟨Iso.refl⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩

/-- Isomorphism classes of `r`-vertex elementary simple graphs. -/
@[expose] def ElemIsoClass (r : ℕ) : Type := Quotient (elemGraphSetoid r)

/-- `SimpleGraph.ElemIsoClass r` is finite for every `r : ℕ`. -/
noncomputable instance instFintypeElemIsoClass (r : ℕ) : Fintype (ElemIsoClass r) := by
  classical
  exact Quotient.fintype (elemGraphSetoid r)

/-- Construct an `ElemIsoClass r` from an elementary graph on `Fin r`. -/
def ElemIsoClass.mk {r : ℕ} (H : SimpleGraph (Fin r)) (hH : H.IsElemGraph) : ElemIsoClass r :=
  Quotient.mk (elemGraphSetoid r) ⟨H, hH⟩

/-- Two representatives define the same `ElemIsoClass r` iff they are isomorphic. -/
theorem ElemIsoClass.mk_eq_mk_iff {r : ℕ} {H₁ H₂ : SimpleGraph (Fin r)}
    {hH₁ : H₁.IsElemGraph} {hH₂ : H₂.IsElemGraph} :
    ElemIsoClass.mk H₁ hH₁ = ElemIsoClass.mk H₂ hH₂ ↔ Nonempty (H₁ ≃g H₂) := by
  exact Quotient.eq

/-- Every `ElemIsoClass r` is represented by some elementary graph on `Fin r`. -/
theorem ElemIsoClass.exists_graph {r : ℕ} (c : ElemIsoClass r) :
    ∃ (H : SimpleGraph (Fin r)) (hH : H.IsElemGraph), c = ElemIsoClass.mk H hH := by
  induction c using Quotient.ind with | _ p => exact ⟨p.1, p.2, rfl⟩

private lemma copyCount_eq_natCard_subgraph {V W : Type*} [Fintype V]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    G.copyCount H = Nat.card {G' : G.Subgraph // Nonempty (H ≃g G'.coe)} := by
  classical
  rw [copyCount, Nat.card_eq_fintype_card, Fintype.card_subtype]

private lemma copyCount_congr_iso {V W₁ W₂ : Type*} [Fintype V]
    (G : SimpleGraph V) {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (e : H₁ ≃g H₂) :
    G.copyCount H₁ = G.copyCount H₂ := by
  rw [copyCount_eq_natCard_subgraph, copyCount_eq_natCard_subgraph]
  exact Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _) fun _ ↦
    ⟨fun ⟨f⟩ ↦ ⟨e.symm.trans f⟩, fun ⟨f⟩ ↦ ⟨e.trans f⟩⟩)

private lemma labelledCopyCount_congr_iso {V W₁ W₂ : Type*} [Fintype V] [Fintype W₁] [Fintype W₂]
    (G : SimpleGraph V) {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (e : H₁ ≃g H₂) :
    G.labelledCopyCount H₁ = G.labelledCopyCount H₂ := by
  classical
  rw [labelledCopyCount, labelledCopyCount]
  exact Fintype.card_congr ⟨fun c ↦ c.comp e.symm.toCopy, fun c ↦ c.comp e.toCopy,
    fun _ ↦ Copy.ext fun _ ↦ by simp, fun _ ↦ Copy.ext fun _ ↦ by simp⟩

private lemma autCount_congr_iso {W₁ W₂ : Type*} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (e : H₁ ≃g H₂) : Nat.card (H₁ ≃g H₁) = Nat.card (H₂ ≃g H₂) :=
  Nat.card_congr ⟨fun φ ↦ (e.symm.trans φ).trans e, fun ψ ↦ (e.trans ψ).trans e.symm,
    fun _ ↦ RelIso.ext fun _ ↦ by simp, fun _ ↦ RelIso.ext fun _ ↦ by simp⟩

/-- Number of `K₂` connected components of any representative of `c : ElemIsoClass r`. -/
noncomputable def ElemIsoClass.edgeCompCount {r : ℕ} (c : ElemIsoClass r) : ℕ :=
  Quotient.liftOn c (fun p ↦ p.1.edgeCompCount) fun _ _ ⟨e⟩ ↦ edgeCompCount_congr_iso e

/-- Number of cycle connected components (length `≥ 3`) of `c : ElemIsoClass r`. -/
noncomputable def ElemIsoClass.cycleCompCount {r : ℕ} (c : ElemIsoClass r) : ℕ :=
  Quotient.liftOn c (fun p ↦ p.1.cycleCompCount) fun _ _ ⟨e⟩ ↦ cycleCompCount_congr_iso e

/-- Unlabeled subgraph copy count of `c : ElemIsoClass r` in `G`. -/
noncomputable def ElemIsoClass.copyCount {V : Type*} [Fintype V] {r : ℕ}
    (c : ElemIsoClass r) (G : SimpleGraph V) : ℕ :=
  Quotient.liftOn c (fun p ↦ G.copyCount p.1) fun _ _ ⟨e⟩ ↦ copyCount_congr_iso G e

/-- Labelled subgraph copy count of `c : ElemIsoClass r` in `G`. -/
noncomputable def ElemIsoClass.labelledCopyCount {V : Type*} [Fintype V] {r : ℕ}
    (c : ElemIsoClass r) (G : SimpleGraph V) : ℕ :=
  Quotient.liftOn c (fun p ↦ G.labelledCopyCount p.1) fun _ _ ⟨e⟩ ↦ labelledCopyCount_congr_iso G e

/-- Automorphism group cardinality `|Aut(H)|` of any representative of `c : ElemIsoClass r`. -/
noncomputable def ElemIsoClass.autCount {r : ℕ} (c : ElemIsoClass r) : ℕ :=
  Quotient.liftOn c (fun p ↦ Nat.card (p.1 ≃g p.1)) fun _ _ ⟨e⟩ ↦ autCount_congr_iso e

@[simp] theorem ElemIsoClass.edgeCompCount_mk {r : ℕ} (H : SimpleGraph (Fin r))
    (hH : H.IsElemGraph) : (ElemIsoClass.mk H hH).edgeCompCount = H.edgeCompCount := by rfl

@[simp] theorem ElemIsoClass.cycleCompCount_mk {r : ℕ} (H : SimpleGraph (Fin r))
    (hH : H.IsElemGraph) : (ElemIsoClass.mk H hH).cycleCompCount = H.cycleCompCount := by rfl

@[simp] theorem ElemIsoClass.copyCount_mk {V : Type*} [Fintype V] {r : ℕ}
    (H : SimpleGraph (Fin r)) (hH : H.IsElemGraph) (G : SimpleGraph V) :
    (ElemIsoClass.mk H hH).copyCount G = G.copyCount H := by rfl

@[simp] theorem ElemIsoClass.labelledCopyCount_mk {V : Type*} [Fintype V] {r : ℕ}
    (H : SimpleGraph (Fin r)) (hH : H.IsElemGraph) (G : SimpleGraph V) :
    (ElemIsoClass.mk H hH).labelledCopyCount G = G.labelledCopyCount H := by rfl

@[simp] theorem ElemIsoClass.autCount_mk {r : ℕ} (H : SimpleGraph (Fin r))
    (hH : H.IsElemGraph) : (ElemIsoClass.mk H hH).autCount = Nat.card (H ≃g H) := by rfl

/-- Orbit-stabilizer identity: `c.copyCount G * c.autCount = c.labelledCopyCount G`. -/
theorem ElemIsoClass.copyCount_mul_autCount {V : Type*} [Fintype V] {r : ℕ}
    (c : ElemIsoClass r) (G : SimpleGraph V) :
    c.copyCount G * c.autCount = c.labelledCopyCount G := by
  induction c using Quotient.ind with | _ p => exact G.copyCount_mul_card_aut p.1

/-- Every isomorphism class `c : ElemIsoClass r` has strictly positive automorphism count. -/
theorem ElemIsoClass.autCount_pos {r : ℕ} (c : ElemIsoClass r) : 0 < c.autCount := by
  induction c using Quotient.ind with | _ p =>
    change 0 < Nat.card (p.1 ≃g p.1)
    have _ : Finite (p.1 ≃g p.1) :=
      Finite.of_injective (fun e ↦ e.toEquiv) fun _ _ h ↦ RelIso.ext (Equiv.congr_fun h)
    have _ : Nonempty (p.1 ≃g p.1) := ⟨Iso.refl⟩; exact Nat.card_pos

end ElemIsoClass

/-! ### 3. Elementary Subgraphs and Permutations -/

section ElemSubgraphs

variable {V : Type*}

/-- Pure-data representation of an elementary subgraph, consisting of undirected edges (`K₂`
components) and undirected cycles of length `≥ 3` represented as pairs `{c, c⁻¹}`. -/
@[ext] structure ElemSubgraph (V : Type*) where
  /-- The undirected edges (`K₂` components) of the elementary subgraph. -/
  edges : Finset (Sym2 V)
  /-- The undirected cycles (pairs `s(c, c⁻¹)` of length `≥ 3`) of the elementary subgraph. -/
  cycles : Finset (Sym2 (Equiv.Perm V))

variable [Fintype V] [DecidableEq V]

/-- Decidable equality on `SimpleGraph.ElemSubgraph V`. -/
instance instDecidableEqElemSubgraph : DecidableEq (ElemSubgraph V) :=
  fun U₁ U₂ ↦ decidable_of_iff (U₁.edges = U₂.edges ∧ U₁.cycles = U₂.cycles)
    ⟨fun ⟨h1, h2⟩ ↦ ElemSubgraph.ext h1 h2, fun h ↦ h ▸ ⟨rfl, rfl⟩⟩

/-- `SimpleGraph.ElemSubgraph V` is finite whenever `V` is finite with decidable equality. -/
noncomputable instance instFintypeElemSubgraph : Fintype (ElemSubgraph V) :=
  Fintype.ofEquiv (Finset (Sym2 V) × Finset (Sym2 (Equiv.Perm V)))
    ⟨fun p ↦ ⟨p.1, p.2⟩, fun U ↦ (U.edges, U.cycles), fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩

/-- The vertex support of an unordered pair of permutations, defined via `Sym2.lift`. -/
def ElemSubgraph.cycleSupport (C : Sym2 (Equiv.Perm V)) : Finset V :=
  C.lift ⟨fun c₁ c₂ ↦ c₁.support ∪ c₂.support, fun _ _ ↦ Finset.union_comm _ _⟩

/-- Definitional unfolding of `SimpleGraph.ElemSubgraph.cycleSupport`. -/
theorem ElemSubgraph.cycleSupport_def (C : Sym2 (Equiv.Perm V)) : ElemSubgraph.cycleSupport C =
    C.lift ⟨fun c₁ c₂ ↦ c₁.support ∪ c₂.support, fun _ _ ↦ Finset.union_comm _ _⟩ := by rfl

/-- Evaluation of `SimpleGraph.ElemSubgraph.cycleSupport` on an explicit pair `s(c₁, c₂)`. -/
theorem ElemSubgraph.cycleSupport_mk (c₁ c₂ : Equiv.Perm V) :
    ElemSubgraph.cycleSupport s(c₁, c₂) = c₁.support ∪ c₂.support := by rfl

/-- For an undirected cycle pair `s(c, c⁻¹)`, `ElemSubgraph.cycleSupport` equals `c.support`. -/
@[simp] theorem ElemSubgraph.cycleSupport_pair_inv (c : Equiv.Perm V) :
    ElemSubgraph.cycleSupport s(c, c⁻¹) = c.support := by
  simp [ElemSubgraph.cycleSupport_mk, Equiv.Perm.support_inv]

/-- A permutation `c : Equiv.Perm V` is a *directed cycle* (of length at least `3`) in `G` if it is
a single cycle with `3 ≤ #c.support` and every arc `u → c u` on its support is an edge of `G`. -/
def IsDicycle (G : SimpleGraph V) (c : Equiv.Perm V) : Prop :=
  c.IsCycle ∧ 3 ≤ #c.support ∧ ∀ u ∈ c.support, G.Adj u (c u)

/-- Definitional unfolding of `SimpleGraph.IsDicycle`. -/
theorem isDicycle_def (G : SimpleGraph V) (c : Equiv.Perm V) :
    G.IsDicycle c = (c.IsCycle ∧ 3 ≤ #c.support ∧ ∀ u ∈ c.support, G.Adj u (c u)) := by rfl

/-- Characterization of `SimpleGraph.IsDicycle`. -/
theorem isDicycle_iff {G : SimpleGraph V} {c : Equiv.Perm V} :
    G.IsDicycle c ↔ c.IsCycle ∧ 3 ≤ #c.support ∧ ∀ u ∈ c.support, G.Adj u (c u) := by rfl

namespace IsDicycle
variable {G : SimpleGraph V} {c : Equiv.Perm V}
/-- A directed cycle is a cycle permutation. -/
theorem isCycle (hc : G.IsDicycle c) : c.IsCycle := hc.1

/-- A directed cycle has support of cardinality at least `3`. -/
theorem three_le_card_support (hc : G.IsDicycle c) : 3 ≤ #c.support := hc.2.1

/-- Every vertex in the support of a directed cycle is adjacent to its image under `c`. -/
theorem adj_apply (hc : G.IsDicycle c) {u : V} (hu : u ∈ c.support) : G.Adj u (c u) := hc.2.2 u hu

/-- Reversing a directed cycle yields a directed cycle. -/
theorem inv (hc : G.IsDicycle c) : G.IsDicycle c⁻¹ :=
  ⟨hc.isCycle.inv, by simpa using hc.three_le_card_support, fun u hu ↦ by
    have hcu : c⁻¹ u ∈ c.support := Equiv.Perm.support_inv c ▸ Equiv.Perm.apply_mem_support.mpr hu
    simpa using (hc.adj_apply hcu).symm⟩

/-- A directed cycle is distinct from its inverse (as its length is at least `3`). -/
theorem inv_ne_self (hc : G.IsDicycle c) : c⁻¹ ≠ c := fun h ↦ by
  have := hc.isCycle.orderOf ▸ Nat.le_of_dvd (by decide : 0 < 2)
    (orderOf_dvd_of_pow_eq_one (by rw [sq]; nth_rw 1 [← h]; exact inv_mul_cancel c))
  linarith [hc.three_le_card_support]

/-- No vertex in the support of a directed cycle is mapped back to itself in two steps. -/
theorem apply_apply_ne_self (hc : G.IsDicycle c) {u : V} (hu : u ∈ c.support) : c (c u) ≠ u :=
  fun h ↦ by
    have := hc.isCycle.orderOf ▸ Nat.le_of_dvd (by decide : 0 < 2) (orderOf_dvd_of_pow_eq_one <|
      (hc.isCycle.pow_eq_one_iff' (Equiv.Perm.mem_support.mp hu)).mpr (by simpa [sq] using h))
    linarith [hc.three_le_card_support]
end IsDicycle

/-- `finRotate 3` is a directed cycle of `cycleGraph 3`. -/
theorem isDicycle_finRotate_three : (cycleGraph 3).IsDicycle (finRotate 3) :=
  ⟨isCycle_finRotate, by simp [support_finRotate], fun u _ ↦ by fin_cases u <;> decide⟩

/-- The identity permutation `1` is not a directed cycle of `cycleGraph 3`. -/
theorem not_isDicycle_one_fin_three : ¬ (cycleGraph 3).IsDicycle (1 : Equiv.Perm (Fin 3)) :=
  fun h ↦ Equiv.Perm.not_isCycle_one h.isCycle

/-- Predicate characterizing when `U : ElemSubgraph V` is an elementary subgraph of `G` on `r`
vertices: edges in `G`, cycles `s(c, c⁻¹)` of length `≥ 3` in `G`, pairwise vertex-disjoint
components, and covered vertex count `r`. -/
def IsElemSubgraph (G : SimpleGraph V) (r : ℕ) (U : ElemSubgraph V) : Prop :=
  (∀ e ∈ U.edges, e ∈ G.edgeSet) ∧ (∀ C ∈ U.cycles, ∃ c, G.IsDicycle c ∧ C = s(c, c⁻¹)) ∧
    (∀ ⦃e₁⦄, e₁ ∈ U.edges → ∀ ⦃e₂⦄, e₂ ∈ U.edges → e₁ ≠ e₂ → Disjoint e₁.toFinset e₂.toFinset) ∧
    (∀ ⦃C₁⦄, C₁ ∈ U.cycles → ∀ ⦃C₂⦄, C₂ ∈ U.cycles → C₁ ≠ C₂ →
      Disjoint (ElemSubgraph.cycleSupport C₁) (ElemSubgraph.cycleSupport C₂)) ∧
    (∀ ⦃e⦄, e ∈ U.edges → ∀ ⦃C⦄, C ∈ U.cycles → Disjoint e.toFinset (ElemSubgraph.cycleSupport C)) ∧
    #(U.edges.biUnion Sym2.toFinset ∪ U.cycles.biUnion ElemSubgraph.cycleSupport) = r

/-- Definitional unfolding of `SimpleGraph.IsElemSubgraph`. -/
theorem isElemSubgraph_def (G : SimpleGraph V) (r : ℕ) (U : ElemSubgraph V) :
    G.IsElemSubgraph r U = ((∀ e ∈ U.edges, e ∈ G.edgeSet) ∧
      (∀ C ∈ U.cycles, ∃ c, G.IsDicycle c ∧ C = s(c, c⁻¹)) ∧
      (∀ ⦃e₁⦄, e₁ ∈ U.edges → ∀ ⦃e₂⦄, e₂ ∈ U.edges → e₁ ≠ e₂ → Disjoint e₁.toFinset e₂.toFinset) ∧
      (∀ ⦃C₁⦄, C₁ ∈ U.cycles → ∀ ⦃C₂⦄, C₂ ∈ U.cycles → C₁ ≠ C₂ →
        Disjoint (ElemSubgraph.cycleSupport C₁) (ElemSubgraph.cycleSupport C₂)) ∧
      (∀ ⦃e⦄, e ∈ U.edges → ∀ ⦃C⦄, C ∈ U.cycles →
        Disjoint e.toFinset (ElemSubgraph.cycleSupport C)) ∧
      #(U.edges.biUnion Sym2.toFinset ∪ U.cycles.biUnion ElemSubgraph.cycleSupport) = r) := by rfl

/-- Characterization of `SimpleGraph.IsElemSubgraph`. -/
theorem isElemSubgraph_iff {G : SimpleGraph V} {r : ℕ} {U : ElemSubgraph V} :
    G.IsElemSubgraph r U ↔ (∀ e ∈ U.edges, e ∈ G.edgeSet) ∧
      (∀ C ∈ U.cycles, ∃ c, G.IsDicycle c ∧ C = s(c, c⁻¹)) ∧
      (∀ ⦃e₁⦄, e₁ ∈ U.edges → ∀ ⦃e₂⦄, e₂ ∈ U.edges → e₁ ≠ e₂ → Disjoint e₁.toFinset e₂.toFinset) ∧
      (∀ ⦃C₁⦄, C₁ ∈ U.cycles → ∀ ⦃C₂⦄, C₂ ∈ U.cycles → C₁ ≠ C₂ →
        Disjoint (ElemSubgraph.cycleSupport C₁) (ElemSubgraph.cycleSupport C₂)) ∧
      (∀ ⦃e⦄, e ∈ U.edges → ∀ ⦃C⦄, C ∈ U.cycles →
        Disjoint e.toFinset (ElemSubgraph.cycleSupport C)) ∧
      #(U.edges.biUnion Sym2.toFinset ∪ U.cycles.biUnion ElemSubgraph.cycleSupport) = r := by rfl

/-- Extract the underlying elementary subgraph of a permutation `σ`, sending its `2`-cycles to
undirected edges and its cycles of length `≥ 3` to undirected pairs `s(c, c⁻¹)`. -/
def toElemSubgraph (σ : Equiv.Perm V) : ElemSubgraph V where
  edges := (σ.cycleFactorsFinset.filter (fun c ↦ #c.support = 2)).biUnion
    (fun c ↦ c.support.image (fun u ↦ s(u, c u)))
  cycles := (σ.cycleFactorsFinset.filter (fun c ↦ 3 ≤ #c.support)).image (fun c ↦ s(c, c⁻¹))

/-- Definitional unfolding of `SimpleGraph.toElemSubgraph`. -/
theorem toElemSubgraph_def (σ : Equiv.Perm V) : toElemSubgraph σ =
    ⟨(σ.cycleFactorsFinset.filter (fun c ↦ #c.support = 2)).biUnion
      (fun c ↦ c.support.image (fun u ↦ s(u, c u))),
     (σ.cycleFactorsFinset.filter (fun c ↦ 3 ≤ #c.support)).image (fun c ↦ s(c, c⁻¹))⟩ := by rfl

/-- The finite set of all `r`-vertex elementary subgraphs of `G`. -/
noncomputable def elemSubgraphs (G : SimpleGraph V) (r : ℕ) : Finset (ElemSubgraph V) :=
  (@Finset.filter _ (fun σ : Equiv.Perm V ↦ #σ.support = r ∧ ∀ u ∈ σ.support, G.Adj u (σ u))
    (Classical.decPred _) Finset.univ).image toElemSubgraph

/-- Definitional unfolding of `SimpleGraph.elemSubgraphs`. -/
theorem elemSubgraphs_def (G : SimpleGraph V) (r : ℕ) : G.elemSubgraphs r =
    (@Finset.filter _ (fun σ : Equiv.Perm V ↦ #σ.support = r ∧ ∀ u ∈ σ.support, G.Adj u (σ u))
      (Classical.decPred _) Finset.univ).image toElemSubgraph := by rfl

private noncomputable def validPerms (G : SimpleGraph V) (r : ℕ) : Finset (Equiv.Perm V) :=
  @Finset.filter _ (fun σ : Equiv.Perm V ↦ #σ.support = r ∧ ∀ u ∈ σ.support, G.Adj u (σ u))
    (Classical.decPred _) Finset.univ

private lemma elemSubgraphs_eq_image_validPerms (G : SimpleGraph V) (r : ℕ) :
    G.elemSubgraphs r = (validPerms G r).image toElemSubgraph := rfl

private lemma mem_validPerms_iff {G : SimpleGraph V} {r : ℕ} {σ : Equiv.Perm V} :
    σ ∈ validPerms G r ↔ #σ.support = r ∧ ∀ u ∈ σ.support, G.Adj u (σ u) := by simp [validPerms]

private def swapOfEdge (e : Sym2 V) : Equiv.Perm V := e.lift ⟨Equiv.swap, Equiv.swap_comm⟩

omit [Fintype V] in
private lemma sym2_eq_of_toFinset_eq {e₁ e₂ : Sym2 V} (h : e₁.toFinset = e₂.toFinset) :
    e₁ = e₂ := Sym2.ext fun x ↦ by simp only [← Sym2.mem_toFinset, h]

omit [Fintype V] [DecidableEq V] in
private lemma not_disjoint_self_of_pos {s : Finset V} (h : 0 < #s) : ¬ Disjoint s s := fun hd ↦
  let ⟨_, hu⟩ := Finset.card_pos.mp h; Finset.disjoint_left.mp hd hu hu

omit [Fintype V] in
private lemma isCycle_swapOfEdge {e : Sym2 V} (he : ¬ e.IsDiag) : (swapOfEdge e).IsCycle :=
  Sym2.ind (fun _ _ h ↦ Equiv.Perm.isCycle_swap (Sym2.mk_isDiag_iff.not.mp h)) e he

private lemma support_swapOfEdge {e : Sym2 V} (he : ¬ e.IsDiag) :
    (swapOfEdge e).support = e.toFinset := Sym2.ind (fun _ _ h ↦
  (Equiv.Perm.support_swap (Sym2.mk_isDiag_iff.not.mp h)).trans Sym2.toFinset_mk_eq.symm) e he

private lemma card_support_swapOfEdge {e : Sym2 V} (he : ¬ e.IsDiag) :
    #(swapOfEdge e).support = 2 := by
  rw [support_swapOfEdge he, Sym2.card_toFinset_of_not_isDiag e he]

private lemma adj_swapOfEdge {G : SimpleGraph V} {e : Sym2 V} (he : e ∈ G.edgeSet)
    {u : V} (hu : u ∈ (swapOfEdge e).support) : G.Adj u (swapOfEdge e u) :=
  Sym2.ind (fun a b (hab : G.Adj a b) hu ↦ by
    rw [swapOfEdge, Sym2.lift_mk, Equiv.Perm.support_swap (G.ne_of_adj hab)] at hu
    rcases Finset.mem_insert.mp hu with rfl | h
    · simpa [swapOfEdge] using hab
    · rw [Finset.mem_singleton.mp h]; simpa [swapOfEdge] using hab.symm) e he hu

private lemma isCycle_eq_swap_of_card_two {c : Equiv.Perm V} (hc : c.IsCycle)
    (h2 : #c.support = 2) {u : V} (hu : u ∈ c.support) : c = Equiv.swap u (c u) :=
  hc.eq_swap_of_apply_apply_eq_self (Equiv.Perm.mem_support.mp hu) (by
    have hsq : c ^ 2 = 1 := by rw [← h2, ← hc.orderOf, pow_orderOf_eq_one]
    simpa [sq] using DFunLike.congr_fun hsq u)

private lemma mem_toElemSubgraph_edges_iff {σ : Equiv.Perm V} {e : Sym2 V} :
    e ∈ (toElemSubgraph σ).edges ↔ ¬ e.IsDiag ∧ swapOfEdge e ∈ σ.cycleFactorsFinset := by
  simp only [toElemSubgraph, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image]
  refine ⟨fun ⟨c, ⟨hm, h2⟩, u, hu, hEq⟩ ↦ hEq ▸ ⟨by
    simpa [Sym2.mk_isDiag_iff] using (Equiv.Perm.mem_support.mp hu).symm, by
      change Equiv.swap u (c u) ∈ σ.cycleFactorsFinset
      rwa [← isCycle_eq_swap_of_card_two (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hm).1 h2 hu]⟩,
    fun ⟨hnd, hm⟩ ↦ Sym2.ind (fun u v hnd hm ↦ by
      rw [Sym2.mk_isDiag_iff] at hnd
      exact ⟨Equiv.swap u v, ⟨hm, by rw [Equiv.Perm.support_swap hnd, Finset.card_pair hnd]⟩,
        u, by simp [hnd], by simp⟩) e hnd hm⟩

private lemma mem_toElemSubgraph_cycles_iff {σ : Equiv.Perm V} {C : Sym2 (Equiv.Perm V)} :
    C ∈ (toElemSubgraph σ).cycles ↔
      ∃ c ∈ σ.cycleFactorsFinset, 3 ≤ #c.support ∧ C = s(c, c⁻¹) := by
  simp only [toElemSubgraph, Finset.mem_image, Finset.mem_filter]
  exact ⟨fun ⟨c, ⟨hm, h3⟩, hEq⟩ ↦ ⟨c, hm, h3, hEq.symm⟩,
    fun ⟨c, hm, h3, hEq⟩ ↦ ⟨c, ⟨hm, h3⟩, hEq.symm⟩⟩

private lemma isElemSubgraph_toElemSubgraph {G : SimpleGraph V} {r : ℕ}
    {σ : Equiv.Perm V} (hσ : σ ∈ validPerms G r) : G.IsElemSubgraph r (toElemSubgraph σ) := by
  obtain ⟨hcard, hadj⟩ := mem_validPerms_iff.mp hσ
  have hcadj : ∀ c ∈ σ.cycleFactorsFinset, ∀ u ∈ c.support, G.Adj u (c u) := fun c hc u hu ↦ by
    rw [(Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2 u hu]
    exact hadj u (Equiv.Perm.mem_cycleFactorsFinset_support_le hc hu)
  have hdisj := Equiv.Perm.cycleFactorsFinset_pairwise_disjoint σ
  refine ⟨fun e he ↦ ?_, fun C hC ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ ?_,
    fun C₁ hC₁ C₂ hC₂ hne ↦ ?_, fun e he C hC ↦ ?_, ?_⟩
  · obtain ⟨hnd, hm⟩ := mem_toElemSubgraph_edges_iff.mp he
    induction e using Sym2.ind with | _ u v =>
    rw [Sym2.mk_isDiag_iff] at hnd
    simpa [Equiv.swap_apply_left] using hcadj (Equiv.swap u v) hm u (by simp [hnd])
  · obtain ⟨c, hm, h3, rfl⟩ := mem_toElemSubgraph_cycles_iff.mp hC
    exact ⟨c, ⟨(Equiv.Perm.mem_cycleFactorsFinset_iff.mp hm).1, h3, hcadj c hm⟩, rfl⟩
  · obtain ⟨h1, hm₁⟩ := mem_toElemSubgraph_edges_iff.mp he₁
    obtain ⟨h2, hm₂⟩ := mem_toElemSubgraph_edges_iff.mp he₂
    rw [← support_swapOfEdge h1, ← support_swapOfEdge h2]
    exact (hdisj hm₁ hm₂ fun hEq ↦ hne <| sym2_eq_of_toFinset_eq <| by
      rw [← support_swapOfEdge h1, ← support_swapOfEdge h2, hEq]).disjoint_support
  · obtain ⟨c₁, hm₁, _, rfl⟩ := mem_toElemSubgraph_cycles_iff.mp hC₁
    obtain ⟨c₂, hm₂, _, rfl⟩ := mem_toElemSubgraph_cycles_iff.mp hC₂
    rw [ElemSubgraph.cycleSupport_pair_inv, ElemSubgraph.cycleSupport_pair_inv]
    exact (hdisj hm₁ hm₂ fun hEq ↦ hne (hEq ▸ rfl)).disjoint_support
  · obtain ⟨hnd, hme⟩ := mem_toElemSubgraph_edges_iff.mp he
    obtain ⟨c, hmc, _, rfl⟩ := mem_toElemSubgraph_cycles_iff.mp hC
    rw [← support_swapOfEdge hnd, ElemSubgraph.cycleSupport_pair_inv]
    exact (hdisj hme hmc fun hEq ↦ by
      have := card_support_swapOfEdge hnd; rw [hEq] at this; omega).disjoint_support
  · rw [← hcard]; congr 1; ext u
    rw [Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset]
    simp only [Finset.mem_union, Finset.mem_biUnion]
    refine ⟨fun h ↦ h.elim (fun ⟨e, he, hu⟩ ↦ let ⟨hnd, hme⟩ := mem_toElemSubgraph_edges_iff.mp he
        ⟨swapOfEdge e, hme, by rwa [support_swapOfEdge hnd]⟩)
      (fun ⟨C, hC, hu⟩ ↦ let ⟨c, hmc, _, hEq⟩ := mem_toElemSubgraph_cycles_iff.mp hC
        ⟨c, hmc, by simpa [hEq, ElemSubgraph.cycleSupport_pair_inv] using hu⟩),
      fun ⟨c, hmc, hu⟩ ↦ ?_⟩
    have h2le := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hmc).1.two_le_card_support
    by_cases h2 : #c.support = 2
    · exact Or.inl ⟨s(u, c u), mem_toElemSubgraph_edges_iff.mpr
        ⟨by simpa [Sym2.mk_isDiag_iff] using (Equiv.Perm.mem_support.mp hu).symm, by
          change Equiv.swap u (c u) ∈ σ.cycleFactorsFinset
          rwa [← isCycle_eq_swap_of_card_two
            (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hmc).1 h2 hu]⟩, by simp⟩
    · exact Or.inr ⟨s(c, c⁻¹), mem_toElemSubgraph_cycles_iff.mpr ⟨c, hmc, by omega, rfl⟩,
        by simpa [ElemSubgraph.cycleSupport_pair_inv] using hu⟩

private lemma exists_validPerm_of_subset {G : SimpleGraph V} {r : ℕ} {U : ElemSubgraph V}
    (hU : G.IsElemSubgraph r U) (orient : Sym2 (Equiv.Perm V) → Equiv.Perm V)
    (horient : ∀ C ∈ U.cycles, G.IsDicycle (orient C) ∧ C = s(orient C, (orient C)⁻¹)) :
    ∃ σ ∈ validPerms G r,
      σ.cycleFactorsFinset = U.edges.image swapOfEdge ∪ U.cycles.image orient ∧
        toElemSubgraph σ = U := by
  classical
  let s : Finset (Equiv.Perm V) := U.edges.image swapOfEdge ∪ U.cycles.image orient
  have hnd : ∀ e ∈ U.edges, ¬ e.IsDiag := fun e he ↦ G.not_isDiag_of_mem_edgeSet (hU.1 e he)
  have hsw : ∀ e ∈ U.edges, (swapOfEdge e).support = e.toFinset :=
    fun e he ↦ support_swapOfEdge (hnd e he)
  have hcs : ∀ C ∈ U.cycles, (orient C).support = ElemSubgraph.cycleSupport C := fun C hC ↦ by
    conv_rhs => rw [(horient C hC).2, ElemSubgraph.cycleSupport_pair_inv]
  have hcyc : ∀ c ∈ s, c.IsCycle := fun c hc ↦ by
    rcases Finset.mem_union.mp hc with h | h
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h; exact isCycle_swapOfEdge (hnd e he)
    · obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp h; exact (horient C hC).1.isCycle
  have hdisj : (s : Set (Equiv.Perm V)).Pairwise Equiv.Perm.Disjoint := fun c₁ hc₁ c₂ hc₂ hne ↦ by
    rw [Equiv.Perm.disjoint_iff_disjoint_support]
    simp only [Finset.mem_coe, s, Finset.mem_union, Finset.mem_image] at hc₁ hc₂
    rcases hc₁ with ⟨e₁, he₁, rfl⟩ | ⟨C₁, hC₁, rfl⟩ <;>
      rcases hc₂ with ⟨e₂, he₂, rfl⟩ | ⟨C₂, hC₂, rfl⟩
    · rw [hsw e₁ he₁, hsw e₂ he₂]; exact hU.2.2.1 he₁ he₂ fun h ↦ hne (by rw [h])
    · rw [hsw e₁ he₁, hcs C₂ hC₂]; exact hU.2.2.2.2.1 he₁ hC₂
    · rw [hcs C₁ hC₁, hsw e₂ he₂]; exact (hU.2.2.2.2.1 he₂ hC₁).symm
    · rw [hcs C₁ hC₁, hcs C₂ hC₂]; exact hU.2.2.2.1 hC₁ hC₂ fun h ↦ hne (by rw [h])
  let σ : Equiv.Perm V := s.noncommProd id (hdisj.mono' fun _ _ h ↦ h.commute)
  have hcf : σ.cycleFactorsFinset = s :=
    Equiv.Perm.cycleFactorsFinset_eq_finset.mpr ⟨hcyc, hdisj, rfl⟩
  have hsupp :
      σ.support = U.edges.biUnion Sym2.toFinset ∪ U.cycles.biUnion ElemSubgraph.cycleSupport := by
    ext u; rw [Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset, hcf]
    simp only [s, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion]
    exact ⟨fun ⟨_, h, hu⟩ ↦ h.elim (fun ⟨e, he, hEq⟩ ↦ Or.inl ⟨e, he, hsw e he ▸ hEq ▸ hu⟩)
        (fun ⟨C, hC, hEq⟩ ↦ Or.inr ⟨C, hC, hcs C hC ▸ hEq ▸ hu⟩),
      fun h ↦ h.elim (fun ⟨e, he, hu⟩ ↦ ⟨swapOfEdge e, Or.inl ⟨e, he, rfl⟩, (hsw e he).symm ▸ hu⟩)
        (fun ⟨C, hC, hu⟩ ↦ ⟨orient C, Or.inr ⟨C, hC, rfl⟩, (hcs C hC).symm ▸ hu⟩)⟩
  refine ⟨σ, mem_validPerms_iff.mpr ⟨by rw [hsupp, hU.2.2.2.2.2], fun u hu ↦ ?_⟩, hcf, ?_⟩
  · obtain ⟨c, hc, huc⟩ := Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset.mp hu
    rw [← (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2 u huc]; rw [hcf] at hc
    rcases Finset.mem_union.mp hc with h | h
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h; exact adj_swapOfEdge (hU.1 e he) huc
    · obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp h; exact (horient C hC).1.adj_apply huc
  · ext e
    · rw [mem_toElemSubgraph_edges_iff, hcf]; simp only [s, Finset.mem_union, Finset.mem_image]
      refine ⟨?_, fun he ↦ ⟨hnd e he, Or.inl ⟨e, he, rfl⟩⟩⟩
      rintro ⟨he_nd, h⟩; rcases h with ⟨e', he', hEq⟩ | ⟨C, hC, hEq⟩
      · exact (sym2_eq_of_toFinset_eq <| (hsw e' he').symm.trans
          (by rw [hEq, support_swapOfEdge he_nd])) ▸ he'
      · have h2 := card_support_swapOfEdge he_nd; rw [← hEq] at h2
        linarith [(horient C hC).1.three_le_card_support]
    · rw [mem_toElemSubgraph_cycles_iff, hcf]; simp only [s, Finset.mem_union, Finset.mem_image]
      refine ⟨?_, fun hC ↦ ⟨orient e, Or.inr ⟨e, hC, rfl⟩,
        (horient e hC).1.three_le_card_support, (horient e hC).2⟩⟩
      rintro ⟨c, h, h3, rfl⟩; rcases h with ⟨e', he', hEq'⟩ | ⟨C', hC', rfl⟩
      · have := card_support_swapOfEdge (hnd e' he'); rw [hEq'] at this; omega
      · exact (horient C' hC').2 ▸ hC'

/-- Membership in `G.elemSubgraphs r` is equivalent to `G.IsElemSubgraph r`. -/
@[simp, grind =] theorem mem_elemSubgraphs_iff {G : SimpleGraph V} {r : ℕ} {U : ElemSubgraph V} :
    U ∈ G.elemSubgraphs r ↔ G.IsElemSubgraph r U := by
  rw [elemSubgraphs_eq_image_validPerms, Finset.mem_image]
  refine ⟨fun ⟨_, hσ, hEq⟩ ↦ hEq ▸ isElemSubgraph_toElemSubgraph hσ, fun hU ↦ ?_⟩
  classical
  let orient : Sym2 (Equiv.Perm V) → Equiv.Perm V := fun C ↦
    if hC : C ∈ U.cycles then (hU.2.1 C hC).choose else 1
  obtain ⟨σ, hσ, _, hto⟩ := exists_validPerm_of_subset hU orient fun C hC ↦ by
    simp only [orient, hC, ↓reduceDIte]; exact (hU.2.1 C hC).choose_spec
  exact ⟨σ, hσ, hto⟩

/-- The single `3`-cycle of `cycleGraph 3` is a `3`-vertex elementary subgraph of
`cycleGraph 3`. -/
theorem isElemSubgraph_three_cycle_fin_three :
    (cycleGraph 3).IsElemSubgraph 3 ⟨∅, {s(finRotate 3, (finRotate 3)⁻¹)}⟩ :=
  ⟨fun _ h ↦ (Finset.notMem_empty _ h).elim,
    fun C hC ↦ ⟨finRotate 3, isDicycle_finRotate_three, Finset.mem_singleton.mp hC⟩,
    fun _ h ↦ (Finset.notMem_empty _ h).elim, fun _ h₁ _ h₂ hne ↦
      (hne ((Finset.mem_singleton.mp h₁).trans (Finset.mem_singleton.mp h₂).symm)).elim,
    fun _ h ↦ (Finset.notMem_empty _ h).elim, by simp [support_finRotate]⟩

/-- The empty elementary subgraph does not cover `2` vertices. -/
theorem not_isElemSubgraph_two_empty_fin_two :
    ¬ (⊤ : SimpleGraph (Fin 2)).IsElemSubgraph 2 ⟨∅, ∅⟩ := fun h ↦ by
  have := h.2.2.2.2.2; simp at this

end ElemSubgraphs

/-! ### 4. Sachs Expansion via Elementary Subgraphs -/

section SachsSubgraphExpansion

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma sum_minors_adjMatrix_eq_sum_validPerms (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℕ) :
    ∑ s ∈ Finset.univ.powersetCard r,
        ((G.adjMatrix ℤ).submatrix (Subtype.val : s → V) (Subtype.val : s → V)).det =
      ∑ σ ∈ validPerms G r, (Equiv.Perm.sign σ : ℤ) := by
  classical
  have hsingle : ∀ s ∈ Finset.univ.powersetCard r,
      ((G.adjMatrix ℤ).submatrix (Subtype.val : s → V) (Subtype.val : s → V)).det =
        ∑ σ ∈ (validPerms G r).filter (fun σ ↦ σ.support = s), (Equiv.Perm.sign σ : ℤ) := by
    intro s hs; have hscard : #s = r := (Finset.mem_powersetCard.mp hs).2
    rw [← Matrix.det_transpose, Matrix.det_apply]; simp only [transpose_apply, submatrix_apply]
    let T : Finset (Equiv.Perm s) := Finset.univ.filter fun τ ↦ ∀ x : s, G.Adj x.1 (τ x).1
    have hsupp_of : ∀ τ ∈ T, τ.ofSubtype.support = s := fun τ hτ ↦ Finset.ext fun u ↦ by
      rw [Equiv.Perm.mem_support]; by_cases hu : u ∈ s
      · rw [Equiv.Perm.ofSubtype_apply_of_mem τ hu]
        simp [hu, (G.ne_of_adj ((Finset.mem_filter.mp hτ).2 ⟨u, hu⟩)).symm]
      · simp [Equiv.Perm.ofSubtype_apply_of_not_mem τ hu, hu]
    rw [← Finset.sum_subset (Finset.subset_univ T) fun τ _ hnot ↦ by
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hnot
        obtain ⟨x, hx⟩ := hnot
        rw [Finset.prod_eq_zero (Finset.mem_univ x) (by simp [hx]), smul_zero],
      Finset.sum_congr rfl fun τ hτ ↦ by
        rw [Finset.prod_eq_one fun x _ ↦ by simp [(Finset.mem_filter.mp hτ).2 x],
          Units.smul_def, smul_eq_mul, mul_one]]
    refine Finset.sum_nbij (fun τ : Equiv.Perm s ↦ τ.ofSubtype)
      (fun τ hτ ↦ Finset.mem_filter.mpr ⟨mem_validPerms_iff.mpr ⟨by rw [hsupp_of τ hτ, hscard],
        fun u hu ↦ by rw [hsupp_of τ hτ] at hu; rw [Equiv.Perm.ofSubtype_apply_of_mem τ hu]
                      exact (Finset.mem_filter.mp hτ).2 ⟨u, hu⟩⟩, hsupp_of τ hτ⟩)
      (fun τ₁ _ τ₂ _ hEq ↦ Equiv.ext fun x ↦ Subtype.ext <| by
        simpa only [Equiv.Perm.ofSubtype_apply_of_mem _ x.2] using DFunLike.congr_fun hEq x.1)
      (fun σ hσ ↦ by
        obtain ⟨hval, hsuppσ⟩ := Finset.mem_filter.mp hσ
        refine ⟨σ.subtypePerm fun x ↦ by rw [← hsuppσ, Equiv.Perm.apply_mem_support],
          Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun x ↦ (mem_validPerms_iff.mp hval).2 x.1 (hsuppσ ▸ x.2)⟩), Equiv.ext fun x ↦ ?_⟩
        by_cases hx : x ∈ s
        · simp [Equiv.Perm.ofSubtype_apply_of_mem _ hx]
        · rw [Equiv.Perm.ofSubtype_apply_of_not_mem _ hx]
          exact (Equiv.Perm.notMem_support.mp (hsuppσ ▸ hx)).symm)
      (fun τ _ ↦ by rw [Equiv.Perm.sign_ofSubtype])
  rw [Finset.sum_congr rfl hsingle]; exact Finset.sum_fiberwise_of_maps_to
    (fun σ hσ ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (mem_validPerms_iff.mp hσ).1⟩) _

private lemma neg_one_pow_card_support_mul_sign (σ : Equiv.Perm V) :
    (-1 : ℤ) ^ #σ.support * (Equiv.Perm.sign σ : ℤ) =
      (-1 : ℤ) ^ #(toElemSubgraph σ).edges * (-1 : ℤ) ^ #(toElemSubgraph σ).cycles := by
  have hpow : (-1 : ℤ) ^ #σ.support = ∏ c ∈ σ.cycleFactorsFinset, (-1 : ℤ) ^ #c.support := by
    rw [Finset.prod_pow_eq_pow_sum]; congr 1
    rw [show σ.support = σ.cycleFactorsFinset.biUnion Equiv.Perm.support from Finset.ext fun _ ↦
      by rw [Finset.mem_biUnion, Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset]]
    exact Finset.card_biUnion fun _ h₁ _ h₂ hne ↦
      (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint σ h₁ h₂ hne).disjoint_support
  have hsign : (Equiv.Perm.sign σ : ℤ) = ∏ c ∈ σ.cycleFactorsFinset, (Equiv.Perm.sign c : ℤ) := by
    have h1 := congrArg ((Units.coeHom ℤ).comp Equiv.Perm.sign)
      (Equiv.Perm.cycleFactorsFinset_noncommProd σ)
    rw [Finset.map_noncommProd, Finset.noncommProd_eq_prod] at h1; simpa using h1.symm
  have hprod :
      (-1 : ℤ) ^ #σ.support * (Equiv.Perm.sign σ : ℤ) = (-1 : ℤ) ^ #σ.cycleFactorsFinset := by
    rw [hpow, hsign, ← Finset.prod_mul_distrib, ← Finset.prod_const]
    refine Finset.prod_congr rfl fun c hc ↦ ?_
    rw [(Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1.sign, Units.val_neg,
      Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, mul_neg, ← pow_add,
      show #c.support + #c.support = 2 * #c.support by ring, pow_mul,
      show (-1 : ℤ) ^ 2 = 1 by norm_num, one_pow]
  rw [hprod, ← pow_add]; congr 1
  let F₂ := σ.cycleFactorsFinset.filter (fun c ↦ #c.support = 2)
  let F₃ := σ.cycleFactorsFinset.filter (fun c ↦ 3 ≤ #c.support)
  have hpart : σ.cycleFactorsFinset = F₂ ∪ F₃ := Finset.ext fun c ↦ by
    simp only [F₂, F₃, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun hc ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    have := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1.two_le_card_support
    by_cases h2 : #c.support = 2 <;> [exact Or.inl ⟨hc, h2⟩; exact Or.inr ⟨hc, by omega⟩]
  have hdisj : Disjoint F₂ F₃ := Finset.disjoint_left.mpr fun c h₂ h₃ ↦ by
    have := (Finset.mem_filter.mp h₂).2; have := (Finset.mem_filter.mp h₃).2; omega
  have hcard₂ : #F₂ = #(toElemSubgraph σ).edges := by
    symm; refine Finset.card_nbij swapOfEdge
      (fun e he ↦ let ⟨hnd, hm⟩ := mem_toElemSubgraph_edges_iff.mp he
        Finset.mem_filter.mpr ⟨hm, card_support_swapOfEdge hnd⟩)
      (fun e₁ he₁ e₂ he₂ hEq ↦ sym2_eq_of_toFinset_eq <|
        (support_swapOfEdge (mem_toElemSubgraph_edges_iff.mp he₁).1).symm.trans
          (hEq ▸ support_swapOfEdge (mem_toElemSubgraph_edges_iff.mp he₂).1))
      (fun c hc ↦ by
        obtain ⟨hm, hc2⟩ := Finset.mem_filter.mp hc
        obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < #c.support)
        have hswap : swapOfEdge s(u, c u) = c :=
          (isCycle_eq_swap_of_card_two (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hm).1 hc2 hu).symm
        exact ⟨s(u, c u), Finset.mem_coe.mpr (mem_toElemSubgraph_edges_iff.mpr
          ⟨by simpa [Sym2.mk_isDiag_iff] using (Equiv.Perm.mem_support.mp hu).symm,
            hswap.symm ▸ hm⟩), hswap⟩)
  have hcard₃ : #F₃ = #(toElemSubgraph σ).cycles := Finset.card_nbij (fun c ↦ s(c, c⁻¹))
    (fun c hc ↦ mem_toElemSubgraph_cycles_iff.mpr
      ⟨c, (Finset.mem_filter.mp hc).1, (Finset.mem_filter.mp hc).2, rfl⟩)
    (fun c₁ hc₁ c₂ hc₂ hEq ↦ by
      by_contra hne
      have hd := (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint σ
        (Finset.mem_filter.mp hc₁).1 (Finset.mem_filter.mp hc₂).1 hne).disjoint_support
      have hsup : c₁.support = c₂.support := by
        simpa [ElemSubgraph.cycleSupport_pair_inv] using congrArg ElemSubgraph.cycleSupport hEq
      exact not_disjoint_self_of_pos (by linarith [(Finset.mem_filter.mp hc₂).2]) (hsup ▸ hd))
    (fun C hC ↦ let ⟨c, hm, h3, hEq⟩ := mem_toElemSubgraph_cycles_iff.mp hC
      ⟨c, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hm, h3⟩), hEq.symm⟩)
  rw [hpart, Finset.card_union_of_disjoint hdisj, hcard₂, hcard₃]

private lemma card_fiber_toElemSubgraph {G : SimpleGraph V} {r : ℕ} {U : ElemSubgraph V}
    (hU : G.IsElemSubgraph r U) :
    #((validPerms G r).filter (fun σ ↦ toElemSubgraph σ = U)) = 2 ^ #U.cycles := by
  classical
  let base (C : Sym2 (Equiv.Perm V)) : Equiv.Perm V :=
    if hC : C ∈ U.cycles then (hU.2.1 C hC).choose else 1
  have hbase : ∀ C ∈ U.cycles, G.IsDicycle (base C) ∧ C = s(base C, (base C)⁻¹) :=
    fun C hC ↦ by simp only [base, hC, ↓reduceDIte]; exact (hU.2.1 C hC).choose_spec
  let orientA (A : Finset (Sym2 (Equiv.Perm V))) (C : Sym2 (Equiv.Perm V)) : Equiv.Perm V :=
    if C ∈ A then (base C)⁻¹ else base C
  have horientA : ∀ A, ∀ C ∈ U.cycles,
      G.IsDicycle (orientA A C) ∧ C = s(orientA A C, (orientA A C)⁻¹) := fun A C hC ↦ by
    by_cases hCA : C ∈ A
    · simp only [orientA, hCA, ↓reduceIte]
      exact ⟨(hbase C hC).1.inv, by rw [inv_inv, Sym2.eq_swap]; exact (hbase C hC).2⟩
    · simp only [orientA, hCA, ↓reduceIte]; exact hbase C hC
  let build (A : Finset (Sym2 (Equiv.Perm V))) : Equiv.Perm V :=
    (exists_validPerm_of_subset hU (orientA A) (horientA A)).choose
  have hbuild : ∀ A, build A ∈ validPerms G r ∧
      (build A).cycleFactorsFinset = U.edges.image swapOfEdge ∪ U.cycles.image (orientA A) ∧
      toElemSubgraph (build A) = U :=
    fun A ↦ (exists_validPerm_of_subset hU (orientA A) (horientA A)).choose_spec
  rw [← Finset.card_powerset U.cycles]; symm
  refine Finset.card_nbij build (fun A _ ↦ Finset.mem_filter.mpr ⟨(hbuild A).1, (hbuild A).2.2⟩)
    (fun A₁ hA₁ A₂ hA₂ hEq ↦ ?_) (fun σ hσ ↦ ?_)
  · have hmem_iff : ∀ A, ∀ C ∈ U.cycles, (base C)⁻¹ ∈ (build A).cycleFactorsFinset ↔ C ∈ A :=
      fun A C hC ↦ by
        rw [(hbuild A).2.1]; simp only [Finset.mem_union, Finset.mem_image]
        refine ⟨fun h ↦ h.elim (fun ⟨e, he, hE⟩ ↦ by
            have := card_support_swapOfEdge (G.not_isDiag_of_mem_edgeSet (hU.1 e he))
            rw [hE, Equiv.Perm.support_inv] at this
            linarith [(hbase C hC).1.three_le_card_support])
          (fun ⟨C', hC', hE⟩ ↦ by
            have hCeq : C' = C := by
              by_contra hne
              have h1 : ElemSubgraph.cycleSupport C' = (orientA A C').support := by
                conv_lhs => rw [(horientA A C' hC').2, ElemSubgraph.cycleSupport_pair_inv]
              have h2 : ElemSubgraph.cycleSupport C = (base C)⁻¹.support := by
                conv_lhs => rw [(hbase C hC).2, ElemSubgraph.cycleSupport_pair_inv]
                rw [Equiv.Perm.support_inv]
              have hd := hU.2.2.2.1 hC' hC hne; rw [h1, h2, hE] at hd
              exact not_disjoint_self_of_pos
                (by rw [Equiv.Perm.support_inv]; linarith [(hbase C hC).1.three_le_card_support]) hd
            rcases hCeq with rfl; by_contra hnot; simp only [orientA, hnot, ↓reduceIte] at hE
            exact (hbase C' hC').1.inv_ne_self hE.symm),
          fun hCA ↦ Or.inr ⟨C, hC, by simp [orientA, hCA]⟩⟩
    ext C; by_cases hC : C ∈ U.cycles
    · rw [← hmem_iff A₁ C hC, ← hmem_iff A₂ C hC, hEq]
    · exact iff_of_false (fun h ↦ hC (Finset.mem_powerset.mp hA₁ h))
        (fun h ↦ hC (Finset.mem_powerset.mp hA₂ h))
  · obtain ⟨_, hto⟩ := Finset.mem_filter.mp hσ
    let A := U.cycles.filter (fun C ↦ (base C)⁻¹ ∈ σ.cycleFactorsFinset)
    refine ⟨A, Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
    have hcf_eq : (build A).cycleFactorsFinset = σ.cycleFactorsFinset := by
      rw [(hbuild A).2.1]; ext c; simp only [Finset.mem_union, Finset.mem_image]
      refine ⟨fun h ↦ h.elim
        (fun ⟨e, he, hEq⟩ ↦ hEq ▸ (mem_toElemSubgraph_edges_iff.mp (hto ▸ he)).2)
        (fun ⟨C, hC, hEq⟩ ↦ by
          subst hEq
          by_cases hCA : C ∈ A
          · simp only [orientA, hCA, ↓reduceIte]; exact (Finset.mem_filter.mp hCA).2
          · simp only [orientA, hCA, ↓reduceIte]
            obtain ⟨c', hc', _, hCeq⟩ := mem_toElemSubgraph_cycles_iff.mp (hto.symm ▸ hC)
            rw [(hbase C hC).2] at hCeq; rcases Sym2.eq_iff.mp hCeq with ⟨h1, _⟩ | ⟨h1, _⟩
            · rwa [h1]
            · exact (hCA (Finset.mem_filter.mpr ⟨hC, h1 ▸ hc'⟩)).elim), fun hc ↦ ?_⟩
      have hcyc := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
      have h2le := hcyc.two_le_card_support
      by_cases h2 : #c.support = 2
      · obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < #c.support)
        have hswap : swapOfEdge s(u, c u) = c := (isCycle_eq_swap_of_card_two hcyc h2 hu).symm
        exact Or.inl ⟨s(u, c u), hto ▸ mem_toElemSubgraph_edges_iff.mpr
          ⟨by simpa [Sym2.mk_isDiag_iff] using (Equiv.Perm.mem_support.mp hu).symm,
            hswap.symm ▸ hc⟩, hswap⟩
      · have hC : s(c, c⁻¹) ∈ U.cycles :=
          hto ▸ mem_toElemSubgraph_cycles_iff.mpr ⟨c, hc, by omega, rfl⟩
        refine Or.inr ⟨s(c, c⁻¹), hC, ?_⟩
        have hb := hbase _ hC
        rcases Sym2.eq_iff.mp hb.2 with ⟨h1, _⟩ | ⟨h1, _⟩
        · have hnot : s(c, c⁻¹) ∉ A := fun hm' ↦ by
            have hd := (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint σ
              (Finset.mem_filter.mp hm').2 hc
              (fun hEq ↦ hb.1.inv_ne_self (hEq.trans h1))).disjoint_support
            rw [Equiv.Perm.support_inv, ← h1] at hd
            exact not_disjoint_self_of_pos (by omega) hd
          simp only [orientA, hnot, ↓reduceIte]; exact h1.symm
        · have hmemA : s(c, c⁻¹) ∈ A := Finset.mem_filter.mpr ⟨hC, h1 ▸ hc⟩
          simp only [orientA, hmemA, ↓reduceIte]; exact h1.symm
    rw [← Equiv.Perm.cycleFactorsFinset_noncommProd (build A),
      ← Equiv.Perm.cycleFactorsFinset_noncommProd σ]; congr 1

/-- **Sachs Coefficient Theorem (elementary-subgraph form)**: for any finite simple graph `G`
and any `r : ℕ`, the `r`-th coefficient of `det (1 - X A(G))` over `ℤ` equals
`∑_{U ∈ elemSubgraphs G r} (-1)^|U.edges| (-2)^|U.cycles|`. -/
theorem coeff_charpolyRev_adjMatrix_eq_sum_elemSubgraphs (G : SimpleGraph V)
    [DecidableRel G.Adj] (r : ℕ) :
    ((G.adjMatrix ℤ).charpolyRev.coeff r) =
      ∑ U ∈ G.elemSubgraphs r, (-1 : ℤ) ^ #U.edges * (-2 : ℤ) ^ #U.cycles := by
  classical
  rw [Matrix.coeff_charpolyRev, sum_minors_adjMatrix_eq_sum_validPerms, Finset.mul_sum]
  have hwt : ∀ σ ∈ validPerms G r, (-1 : ℤ) ^ r * (Equiv.Perm.sign σ : ℤ) =
      (-1 : ℤ) ^ #(toElemSubgraph σ).edges * (-1 : ℤ) ^ #(toElemSubgraph σ).cycles :=
    fun σ hσ ↦ (mem_validPerms_iff.mp hσ).1 ▸ neg_one_pow_card_support_mul_sign σ
  rw [Finset.sum_congr rfl hwt, elemSubgraphs_eq_image_validPerms,
    ← Finset.sum_fiberwise_of_maps_to (g := toElemSubgraph)
      (t := (validPerms G r).image toElemSubgraph) (fun σ hσ ↦ Finset.mem_image_of_mem _ hσ)]
  refine Finset.sum_congr rfl fun U hU ↦ ?_
  have hU' : G.IsElemSubgraph r U :=
    mem_elemSubgraphs_iff.mp ((elemSubgraphs_eq_image_validPerms G r).symm ▸ hU)
  rw [Finset.sum_congr rfl fun σ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2],
    Finset.sum_const, nsmul_eq_mul, card_fiber_toElemSubgraph hU', Nat.cast_pow, Nat.cast_ofNat]
  calc (2 : ℤ) ^ #U.cycles * ((-1 : ℤ) ^ #U.edges * (-1 : ℤ) ^ #U.cycles)
      = (-1 : ℤ) ^ #U.edges * ((2 : ℤ) ^ #U.cycles * (-1 : ℤ) ^ #U.cycles) := by ring
    _ = (-1 : ℤ) ^ #U.edges * (-2 : ℤ) ^ #U.cycles := by
        rw [← mul_pow, show (2 : ℤ) * -1 = -2 by norm_num]

end SachsSubgraphExpansion

/-! ### 5. Bridge to `ElemIsoClass` and General Ring Formulations -/

section SachsIsoClassExpansion

variable {V : Type*}

private lemma exists_nat_pow_of_sameCycle [Finite V] {c : Equiv.Perm V} (hc : c.IsCycle)
    {u z : V} (h : c.SameCycle u z) : ∃ k : ℕ, (c ^ k) u = z := by
  classical
  have _ : Fintype V := Fintype.ofFinite V; obtain ⟨k, rfl⟩ := h
  have hm : 0 < (orderOf c : ℤ) := by rw [hc.orderOf]; have := hc.two_le_card_support; omega
  refine ⟨(k % (orderOf c : ℤ)).toNat, ?_⟩
  have hdiv : c ^ k = c ^ (k % (orderOf c : ℤ)) := by
    have hk := Int.mul_ediv_add_emod k (orderOf c : ℤ)
    conv_lhs => rw [← hk, zpow_add, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow, one_mul]
  rw [hdiv]; conv_lhs => rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg k hm.ne')]

private lemma connectedComponent_supp_eq_of_closed {W : Type*} {H : SimpleGraph W}
    {S : Set W} {u₀ : W} (hu₀ : u₀ ∈ S) (hclosed : ∀ u ∈ S, ∀ v, H.Adj u v → v ∈ S)
    (hconn : (H.induce S).Preconnected) : (H.connectedComponentMk u₀).supp = S := by
  ext v; rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, reachable_comm]
  refine ⟨fun ⟨w⟩ ↦ ?_, fun hv ↦ (hconn ⟨u₀, hu₀⟩ ⟨v, hv⟩).map (Embedding.induce S).toHom⟩
  suffices h : ∀ {a b : W} (p : H.Walk a b), a ∈ S → b ∈ S from h w hu₀
  intro a b p ha
  induction p with
  | nil => exact ha
  | @cons _ y _ hxy _ ih => exact ih (hclosed _ ha y hxy)

private lemma fin_sub_val_eq_one_iff {m : ℕ} [NeZero m] (hm : 1 < m) (i j : Fin m) :
    (j - i).val = 1 ↔ j = i + 1 := by
  have h1 : (1 : Fin m).val = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt hm
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, add_sub_cancel_left, h1]⟩
  rw [add_comm]; exact eq_add_of_sub_eq (Fin.ext (h.trans h1.symm))

private def isoOfSetEq {W : Type*} {H : SimpleGraph W} {S₁ S₂ : Set W} (h : S₁ = S₂) :
    H.induce S₁ ≃g H.induce S₂ where
  toEquiv := ⟨fun x ↦ ⟨x.1, h ▸ x.2⟩, fun x ↦ ⟨x.1, h.symm ▸ x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  map_rel_iff' := Iff.rfl

variable [Fintype V] [DecidableEq V]

private def cycleEdges (C : Sym2 (Equiv.Perm V)) : Finset (Sym2 V) :=
  C.lift ⟨fun c₁ c₂ ↦ c₁.support.image (fun u ↦ s(u, c₁ u)) ∪
    c₂.support.image (fun u ↦ s(u, c₂ u)), fun _ _ ↦ Finset.union_comm _ _⟩

private lemma cycleEdges_pair_inv (c : Equiv.Perm V) :
    cycleEdges s(c, c⁻¹) = c.support.image (fun u ↦ s(u, c u)) := by
  refine Finset.union_eq_left.mpr fun e he ↦ ?_
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp he
  have hcv : c⁻¹ v ∈ c.support := by
    rw [← Equiv.Perm.support_inv]; exact Equiv.Perm.apply_mem_support.mpr hv
  exact Finset.mem_image.mpr ⟨c⁻¹ v, hcv, by simp [Sym2.eq_swap]⟩

private lemma mem_cycleEdges_pair_inv_iff {c : Equiv.Perm V} {u v : V} :
    s(u, v) ∈ cycleEdges s(c, c⁻¹) ↔ u ∈ c.support ∧ (v = c u ∨ u = c v) := by
  rw [cycleEdges_pair_inv, Finset.mem_image]
  refine ⟨fun ⟨x, hx, hEq⟩ ↦ (Sym2.eq_iff.mp hEq).elim
      (fun ⟨h1, h2⟩ ↦ ⟨h1 ▸ hx, Or.inl (by rw [← h1, h2])⟩)
      (fun ⟨h1, h2⟩ ↦ ⟨h2 ▸ Equiv.Perm.apply_mem_support.mpr hx, Or.inr (by rw [← h2, h1])⟩),
    fun ⟨hu, h⟩ ↦ h.elim (fun hEq ↦ ⟨u, hu, hEq ▸ rfl⟩)
      (fun hEq ↦ ⟨v, Equiv.Perm.apply_mem_support.mp (hEq ▸ hu), by rw [hEq, Sym2.eq_swap]⟩)⟩

private def elemVerts (U : ElemSubgraph V) : Finset V :=
  U.edges.biUnion Sym2.toFinset ∪ U.cycles.biUnion ElemSubgraph.cycleSupport

private def elemAllEdges (U : ElemSubgraph V) : Finset (Sym2 V) :=
  U.edges ∪ U.cycles.biUnion cycleEdges

private def elemToSubgraph {G : SimpleGraph V} {r : ℕ} {U : ElemSubgraph V}
    (hU : G.IsElemSubgraph r U) : G.Subgraph where
  verts := (elemVerts U : Set V)
  Adj u v := s(u, v) ∈ elemAllEdges U
  adj_sub {u v} huv := by
    simp only [elemAllEdges, Finset.mem_union, Finset.mem_biUnion] at huv
    rcases huv with he | ⟨C, hC, hmem⟩
    · exact G.mem_edgeSet.mp (hU.1 s(u, v) he)
    · obtain ⟨c, hc, rfl⟩ := hU.2.1 C hC
      obtain ⟨hu, rfl | rfl⟩ := mem_cycleEdges_pair_inv_iff.mp hmem
      exacts [hc.adj_apply hu, (hc.adj_apply (Equiv.Perm.apply_mem_support.mp hu)).symm]
  edge_vert {u v} huv := by
    simp only [elemAllEdges, Finset.mem_union, Finset.mem_biUnion] at huv
    simp only [elemVerts, Finset.mem_coe, Finset.mem_union, Finset.mem_biUnion]
    rcases huv with he | ⟨C, hC, hmem⟩
    · exact Or.inl ⟨s(u, v), he, Sym2.mem_toFinset.mpr (Sym2.mem_mk_left u v)⟩
    · obtain ⟨c, _, rfl⟩ := hU.2.1 C hC
      exact Or.inr ⟨s(c, c⁻¹), hC, by
        simpa [ElemSubgraph.cycleSupport_pair_inv] using (mem_cycleEdges_pair_inv_iff.mp hmem).1⟩
  symm := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩

private lemma elemToSubgraph_verts_card {G : SimpleGraph V} {r : ℕ} {U : ElemSubgraph V}
    (hU : G.IsElemSubgraph r U) : Nat.card (elemToSubgraph hU).verts = r := by
  dsimp only [elemToSubgraph]; rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]; exact hU.2.2.2.2.2

private lemma elemToSubgraph_adj_of_mem_edges {G : SimpleGraph V} {r : ℕ} {U : ElemSubgraph V}
    (hU : G.IsElemSubgraph r U) {e : Sym2 V} (he : e ∈ U.edges) {u : V} (hu : u ∈ e) (v : V) :
    (elemToSubgraph hU).Adj u v ↔ s(u, v) = e := by
  refine ⟨fun huv ↦ ?_, fun hEq ↦ by
      change s(u, v) ∈ elemAllEdges U; rw [hEq]; exact Finset.mem_union_left _ he⟩
  change s(u, v) ∈ elemAllEdges U at huv
  simp only [elemAllEdges, Finset.mem_union, Finset.mem_biUnion] at huv
  rcases huv with he' | ⟨C, hC, hmem⟩
  · by_contra hne; exact Finset.disjoint_left.mp (hU.2.2.1 he he' (Ne.symm hne))
      (Sym2.mem_toFinset.mpr hu) (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left u v))
  · exfalso; obtain ⟨c, _, rfl⟩ := hU.2.1 C hC
    exact Finset.disjoint_left.mp (hU.2.2.2.2.1 he hC) (Sym2.mem_toFinset.mpr hu)
      (by simpa [ElemSubgraph.cycleSupport_pair_inv] using (mem_cycleEdges_pair_inv_iff.mp hmem).1)

private lemma elemToSubgraph_adj_of_mem_cycles {G : SimpleGraph V} {r : ℕ} {U : ElemSubgraph V}
    (hU : G.IsElemSubgraph r U) {c : Equiv.Perm V} (hC : s(c, c⁻¹) ∈ U.cycles) {u : V}
    (hu : u ∈ c.support) (v : V) : (elemToSubgraph hU).Adj u v ↔ v = c u ∨ v = c⁻¹ u := by
  have hcyc : ∀ x y : V, x = c y ↔ y = c⁻¹ x :=
    fun x y ↦ ⟨fun h ↦ by rw [h]; simp, fun h ↦ by rw [h]; simp⟩
  refine ⟨fun huv ↦ ?_, fun hv ↦ ?_⟩
  · change s(u, v) ∈ elemAllEdges U at huv
    simp only [elemAllEdges, Finset.mem_union, Finset.mem_biUnion] at huv
    rcases huv with he | ⟨C', hC', hmem⟩
    · exfalso; exact Finset.disjoint_left.mp (hU.2.2.2.2.1 he hC)
        (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left u v))
        (by simpa [ElemSubgraph.cycleSupport_pair_inv] using hu)
    · by_cases heq : C' = s(c, c⁻¹)
      · rw [heq] at hmem
        exact (mem_cycleEdges_pair_inv_iff.mp hmem).2.imp id (fun h ↦ (hcyc u v).mp h)
      · exfalso; obtain ⟨c', _, rfl⟩ := hU.2.1 C' hC'
        exact Finset.disjoint_left.mp (hU.2.2.2.1 hC hC' (Ne.symm heq))
          (by simpa [ElemSubgraph.cycleSupport_pair_inv] using hu) (by
            simpa [ElemSubgraph.cycleSupport_pair_inv] using
              (mem_cycleEdges_pair_inv_iff.mp hmem).1)
  · change s(u, v) ∈ elemAllEdges U
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨s(c, c⁻¹), hC, ?_⟩)
    rw [mem_cycleEdges_pair_inv_iff]; exact ⟨hu, hv.imp id (fun h ↦ (hcyc u v).mpr h)⟩

private lemma elemToSubgraph_isElemGraph {G : SimpleGraph V} {r : ℕ} {U : ElemSubgraph V}
    (hU : G.IsElemSubgraph r U) : (elemToSubgraph hU).coe.IsElemGraph := by
  classical
  intro K; obtain ⟨⟨v, hv⟩, hvc⟩ := K.exists_rep; have hv' := hv
  simp only [elemToSubgraph, elemVerts, Finset.mem_coe, Finset.mem_union, Finset.mem_biUnion] at hv'
  rcases hv' with ⟨e, he, hve⟩ | ⟨C, hC, hvC⟩
  · induction e using Sym2.ind with | _ a b =>
    have hab : a ≠ b := G.ne_of_adj (G.mem_edgeSet.mp (hU.1 s(a, b) he))
    have ha : a ∈ (elemToSubgraph hU).verts :=
      Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨s(a, b), he, by simp⟩))
    have hb : b ∈ (elemToSubgraph hU).verts :=
      Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨s(a, b), he, by simp⟩))
    let S : Set (elemToSubgraph hU).verts := {x | x.1 ∈ s(a, b).toFinset}
    have hclosed : ∀ u ∈ S, ∀ w, (elemToSubgraph hU).coe.Adj u w → w ∈ S := fun u hu w huw ↦ by
      have hEq := (elemToSubgraph_adj_of_mem_edges hU he (Sym2.mem_toFinset.mp hu) w.1).mp huw
      change w.1 ∈ s(a, b).toFinset; rw [← hEq]; exact Sym2.mem_toFinset.mpr (Sym2.mem_mk_right _ _)
    let toFin2 : S ≃ Fin 2 := ⟨fun x ↦ if x.1.1 = a then 0 else 1,
      fun i ↦ if i = 0 then ⟨⟨a, ha⟩, by simp [S]⟩ else ⟨⟨b, hb⟩, by simp [S]⟩,
      fun ⟨⟨x, _⟩, hx⟩ ↦ by
        rcases (by simpa [S] using hx : x = a ∨ x = b) with rfl | rfl <;> simp [hab.symm],
      fun i ↦ by fin_cases i <;> simp [hab.symm]⟩
    have hadj_iff : ∀ x y : S, s(x.1.1, y.1.1) = s(a, b) ↔ x ≠ y := fun x y ↦ by
      rcases (by simpa [S] using x.2 : x.1.1 = a ∨ x.1.1 = b) with h1 | h1 <;>
        rcases (by simpa [S] using y.2 : y.1.1 = a ∨ y.1.1 = b) with h2 | h2
      · have : x = y := Subtype.ext (Subtype.ext (h1.trans h2.symm)); simp [this, h2, hab]
      · simp [h1, h2, show x ≠ y from fun h ↦ hab (h1.symm.trans
          ((congrArg (fun z : S ↦ z.1.1) h).trans h2))]
      · simp [h1, h2, Sym2.eq_swap, show x ≠ y from fun h ↦ hab.symm (h1.symm.trans
          ((congrArg (fun z : S ↦ z.1.1) h).trans h2))]
      · have : x = y := Subtype.ext (Subtype.ext (h1.trans h2.symm)); simp [this, h2, hab.symm]
    have hS_iso : ((elemToSubgraph hU).coe.induce S) ≃g (⊤ : SimpleGraph (Fin 2)) :=
      { toEquiv := toFin2
        map_rel_iff' := fun {x y} ↦ by
          change toFin2 x ≠ toFin2 y ↔ (elemToSubgraph hU).Adj x.1.1 y.1.1
          rw [toFin2.injective.ne_iff,
            elemToSubgraph_adj_of_mem_edges hU he (Sym2.mem_toFinset.mp x.2), hadj_iff x y] }
    have hsupp := connectedComponent_supp_eq_of_closed (u₀ := ⟨a, ha⟩) (by simp [S]) hclosed
      (hS_iso.preconnected_iff.mpr preconnected_top)
    have hsame : K = (elemToSubgraph hU).coe.connectedComponentMk ⟨a, ha⟩ := by
      rw [← hvc]; rcases (by simpa using hve : v = a ∨ v = b) with rfl | rfl
      exacts [rfl, ConnectedComponent.sound (Adj.reachable ((elemToSubgraph_adj_of_mem_edges hU he
        (Sym2.mem_mk_right a v) a).mpr Sym2.eq_swap))]
    rw [hsame]; exact Or.inl ⟨(isoOfSetEq hsupp).trans hS_iso⟩
  · obtain ⟨c, hc, rfl⟩ := hU.2.1 C hC; rw [ElemSubgraph.cycleSupport_pair_inv] at hvC
    have hmem_v : ∀ x ∈ c.support, x ∈ (elemToSubgraph hU).verts := fun x hx ↦
      Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨s(c, c⁻¹), hC, (ElemSubgraph.cycleSupport_pair_inv c).symm ▸ hx⟩))
    let S : Set (elemToSubgraph hU).verts := {x | x.1 ∈ c.support}
    have hclosed : ∀ u ∈ S, ∀ w, (elemToSubgraph hU).coe.Adj u w → w ∈ S := fun u hu w huw ↦ by
      rcases (elemToSubgraph_adj_of_mem_cycles hU hC hu w.1).mp huw with hw | hw
      · change w.1 ∈ c.support; rw [hw]; exact Equiv.Perm.apply_mem_support.mpr hu
      · by_contra hnot; have h1 : c w.1 = u.1 := by rw [hw]; simp
        have hu' : u.1 ∈ c.support := hu; rw [← h1, Equiv.Perm.notMem_support.mp hnot] at hu'
        exact hnot hu'
    let m := #c.support; have hm3 : 3 ≤ m := hc.three_le_card_support
    let _ : NeZero m := ⟨by omega⟩
    let mapVert : Fin m → S := fun i ↦
      ⟨⟨(c ^ i.val) v, hmem_v _ (Equiv.Perm.pow_apply_mem_support.mpr hvC)⟩,
        Equiv.Perm.pow_apply_mem_support.mpr hvC⟩
    have hord : orderOf c = m := hc.isCycle.orderOf
    have hinj : Function.Injective mapVert := by
      have hsub (a b : ℕ) (hab : a ≤ b) (hb : b < m) (hEq : (c ^ a) v = (c ^ b) v) : a = b := by
        have hba : (c ^ (b - a)) v = v := (c ^ a).injective <| by
          rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hab, hEq]
        have := Nat.eq_zero_of_dvd_of_lt (hord ▸ orderOf_dvd_of_pow_eq_one
          ((hc.isCycle.pow_eq_one_iff' (Equiv.Perm.mem_support.mp hvC)).mpr hba)) (by omega)
        omega
      intro i j hij
      have hEq : (c ^ i.val) v = (c ^ j.val) v := congrArg (fun z : S ↦ z.1.1) hij
      rcases le_total i.val j.val with h | h
      exacts [Fin.ext (hsub i.val j.val h j.isLt hEq),
        Fin.ext (hsub j.val i.val h i.isLt hEq.symm).symm]
    have hbij : Function.Bijective mapVert := (Fintype.bijective_iff_injective_and_card mapVert).mpr
      ⟨hinj, by
        have heqv : S ≃ {x : V // x ∈ c.support} := ⟨fun x ↦ ⟨x.1.1, x.2⟩,
          fun x ↦ ⟨⟨x.1, hmem_v x.1 x.2⟩, x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
        rw [Fintype.card_fin, Fintype.card_congr heqv, Fintype.card_coe]⟩
    have hsucc : ∀ k : Fin m, c ((c ^ k.val) v) = (c ^ (k + 1).val) v := fun k ↦ by
      have hpow1 : (c ^ (k.val + 1)) v = c ((c ^ k.val) v) := pow_succ' c k.val ▸ rfl
      have h1 : (1 : Fin m).val = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
      by_cases hlt : k.val + 1 < m
      · rw [show (k + 1).val = k.val + 1 by rw [Fin.val_add, h1, Nat.mod_eq_of_lt hlt], hpow1]
      · rw [show (k + 1).val = 0 by rw [Fin.val_add, h1, show k.val + 1 = m by omega, Nat.mod_self],
          pow_zero, Equiv.Perm.coe_one, id_eq, ← hpow1, show k.val + 1 = m by omega, ← hord,
          pow_orderOf_eq_one, Equiv.Perm.coe_one, id_eq]
    have hS_iso : cycleGraph m ≃g ((elemToSubgraph hU).coe.induce S) :=
      { toEquiv := Equiv.ofBijective mapVert hbij
        map_rel_iff' := fun {i j} ↦ by
          change (elemToSubgraph hU).Adj ((c ^ i.val) v) ((c ^ j.val) v) ↔ (cycleGraph m).Adj i j
          rw [elemToSubgraph_adj_of_mem_cycles hU hC (Equiv.Perm.pow_apply_mem_support.mpr hvC),
            show (c ^ j.val) v = c ((c ^ i.val) v) ↔ j = i + 1 from
              (hsucc i) ▸ ⟨fun h ↦ hinj (Subtype.ext (Subtype.ext h)), fun h ↦ by rw [h]⟩,
            show (c ^ j.val) v = c⁻¹ ((c ^ i.val) v) ↔ i = j + 1 from
              (show (c ^ j.val) v = c⁻¹ ((c ^ i.val) v) ↔ (c ^ i.val) v = c ((c ^ j.val) v) from
                ⟨fun h ↦ by rw [h]; simp, fun h ↦ by rw [h]; simp⟩).trans
                ((hsucc j) ▸ ⟨fun h ↦ hinj (Subtype.ext (Subtype.ext h)), fun h ↦ by rw [h]⟩),
            cycleGraph_adj', fin_sub_val_eq_one_iff (by omega) i j,
            fin_sub_val_eq_one_iff (by omega) j i, or_comm] }
    have hsupp := connectedComponent_supp_eq_of_closed (u₀ := ⟨v, hv⟩)
      (by simpa only [S, Set.mem_ofPred_eq] using hvC) hclosed
      (hS_iso.preconnected_iff.mp preconnected_cycleGraph)
    rw [← hvc]; exact Or.inr ⟨m, hm3, ⟨(isoOfSetEq hsupp).trans hS_iso.symm⟩⟩

private lemma elemToSubgraph_injective {G : SimpleGraph V} {r : ℕ}
    {U₁ U₂ : ElemSubgraph V} (hU₁ : G.IsElemSubgraph r U₁) (hU₂ : G.IsElemSubgraph r U₂)
    (hEq : elemToSubgraph hU₁ = elemToSubgraph hU₂) : U₁ = U₂ := by
  have hcyc_two : ∀ (U : ElemSubgraph V) (hU : G.IsElemSubgraph r U) (c : Equiv.Perm V),
      G.IsDicycle c → s(c, c⁻¹) ∈ U.cycles → ∀ x ∈ c.support,
        (elemToSubgraph hU).Adj x (c x) ∧ (elemToSubgraph hU).Adj x (c⁻¹ x) ∧ c x ≠ c⁻¹ x :=
    fun U hU c hc hC x hx ↦
      ⟨(elemToSubgraph_adj_of_mem_cycles hU hC hx _).mpr (Or.inl rfl),
       (elemToSubgraph_adj_of_mem_cycles hU hC hx _).mpr (Or.inr rfl),
       fun h ↦ hc.apply_apply_ne_self hx (by simpa using congrArg c h)⟩
  have hnot_edge_cyc : ∀ {W₁ W₂ : ElemSubgraph V} (hW₁ : G.IsElemSubgraph r W₁)
      (hW₂ : G.IsElemSubgraph r W₂),
      (∀ u v, (elemToSubgraph hW₁).Adj u v ↔ (elemToSubgraph hW₂).Adj u v) →
      ∀ {e : Sym2 V}, e ∈ W₁.edges → ∀ {C : Sym2 (Equiv.Perm V)}, C ∈ W₂.cycles →
        ∀ x, x ∈ e → x ∈ ElemSubgraph.cycleSupport C → False :=
    fun {_ _} hW₁ hW₂ hadj {_} he {_} hC x hxe hxC ↦ by
      obtain ⟨c, hc, rfl⟩ := hW₂.2.1 _ hC; rw [ElemSubgraph.cycleSupport_pair_inv] at hxC
      obtain ⟨h1, h2, hne⟩ := hcyc_two _ hW₂ c hc hC x hxC
      have hs := ((elemToSubgraph_adj_of_mem_edges hW₁ he hxe (c x)).mp ((hadj _ _).mpr h1)).trans
        ((elemToSubgraph_adj_of_mem_edges hW₁ he hxe (c⁻¹ x)).mp ((hadj _ _).mpr h2)).symm
      rcases Sym2.eq_iff.mp hs with ⟨_, h⟩ | ⟨h1', h2'⟩ <;> [exact hne h; exact hne (h2'.trans h1')]
  have hedge_sub : ∀ {W₁ W₂ : ElemSubgraph V} (hW₁ : G.IsElemSubgraph r W₁)
      (hW₂ : G.IsElemSubgraph r W₂),
      (∀ u v, (elemToSubgraph hW₁).Adj u v ↔ (elemToSubgraph hW₂).Adj u v) →
      W₁.edges ⊆ W₂.edges := fun {W₁ W₂} hW₁ hW₂ hadj e he ↦ by
    induction e using Sym2.ind with | _ a b =>
    have h1 : s(a, b) ∈ elemAllEdges W₂ :=
      (hadj a b).mp (show (elemToSubgraph hW₁).Adj a b from Finset.mem_union_left _ he)
    simp only [elemAllEdges, Finset.mem_union, Finset.mem_biUnion] at h1
    rcases h1 with he₂ | ⟨C, hC, hmem⟩
    · exact he₂
    · obtain ⟨c, _, rfl⟩ := hW₂.2.1 C hC
      exact False.elim (hnot_edge_cyc hW₁ hW₂ hadj he hC a (Sym2.mem_mk_left a b)
        ((ElemSubgraph.cycleSupport_pair_inv c).symm ▸ (mem_cycleEdges_pair_inv_iff.mp hmem).1))
  have hcyc_sub : ∀ {W₁ W₂ : ElemSubgraph V} (hW₁ : G.IsElemSubgraph r W₁)
      (hW₂ : G.IsElemSubgraph r W₂),
      (∀ u v, (elemToSubgraph hW₁).Adj u v ↔ (elemToSubgraph hW₂).Adj u v) →
      W₁.cycles ⊆ W₂.cycles := fun {W₁ W₂} hW₁ hW₂ hadj C hC ↦ by
    obtain ⟨c, hc, rfl⟩ := hW₁.2.1 C hC
    obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by linarith [hc.three_le_card_support] : 0 < #c.support)
    have h0 : s(u₀, c u₀) ∈ elemAllEdges W₂ := (hadj u₀ (c u₀)).mp (hcyc_two _ hW₁ c hc hC u₀ hu₀).1
    simp only [elemAllEdges, Finset.mem_union, Finset.mem_biUnion] at h0
    rcases h0 with he₂ | ⟨C', hC', hmem⟩
    · exact False.elim (hnot_edge_cyc hW₂ hW₁ (fun u v ↦ (hadj u v).symm) he₂ hC u₀
        (Sym2.mem_mk_left u₀ (c u₀)) ((ElemSubgraph.cycleSupport_pair_inv c).symm ▸ hu₀))
    · obtain ⟨c', hc', rfl⟩ := hW₂.2.1 C' hC'
      obtain ⟨hu₀', hstep0⟩ := mem_cycleEdges_pair_inv_iff.mp hmem
      have halign : ∀ d : Equiv.Perm V, G.IsDicycle d → s(d, d⁻¹) ∈ W₂.cycles →
          u₀ ∈ d.support → d u₀ = c u₀ → s(c, c⁻¹) = s(d, d⁻¹) := fun d hd hdmem hdu0 hd0 ↦ by
        have hstep_all : ∀ k : ℕ, (c ^ k) u₀ ∈ d.support ∧ d ((c ^ k) u₀) = c ((c ^ k) u₀) := by
          intro k; induction k with
          | zero => exact ⟨hdu0, hd0⟩
          | succ k ih =>
            set x := (c ^ k) u₀; set y := (c ^ (k + 1)) u₀
            have hy_eq : y = c x := by dsimp only [y, x]; rw [pow_succ', Equiv.Perm.mul_apply]
            have hy_in : y ∈ d.support := by
              rw [hy_eq, ← ih.2]; exact Equiv.Perm.apply_mem_support.mpr ih.1
            have hadj_y : (elemToSubgraph hW₂).Adj y (c y) := (hadj y (c y)).mp
              (hcyc_two _ hW₁ c hc hC y (Equiv.Perm.pow_apply_mem_support.mpr hu₀)).1
            rcases (elemToSubgraph_adj_of_mem_cycles hW₂ hdmem hy_in (c y)).mp hadj_y with h | h
            · exact ⟨hy_in, h.symm⟩
            · exfalso; have hcy : d (c y) = y := by rw [h]; simp
              have hcy_eq : c y = x := d.injective (hcy.trans (ih.2.trans hy_eq.symm).symm)
              rw [hy_eq] at hcy_eq
              exact hc.apply_apply_ne_self (Equiv.Perm.pow_apply_mem_support.mpr hu₀) hcy_eq
        have hagree : ∀ z ∈ c.support, d z = c z := fun z hz ↦ by
          obtain ⟨k, hk⟩ := exists_nat_pow_of_sameCycle hc.isCycle
            (hc.isCycle.sameCycle (Equiv.Perm.mem_support.mp hu₀) (Equiv.Perm.mem_support.mp hz))
          rw [← hk]; exact (hstep_all k).2
        have hsupp_eq : d.support = c.support := Finset.Subset.antisymm (fun z hz ↦ by
          obtain ⟨k, hk⟩ := exists_nat_pow_of_sameCycle hd.isCycle
            (hd.isCycle.sameCycle (Equiv.Perm.mem_support.mp hdu0) (Equiv.Perm.mem_support.mp hz))
          have hk' : ∀ j : ℕ, (d ^ j) u₀ = (c ^ j) u₀ := fun j ↦ Nat.rec rfl (fun j ihj ↦ by
            rw [pow_succ', Equiv.Perm.mul_apply, ihj, hagree _
              (Equiv.Perm.pow_apply_mem_support.mpr hu₀), ← Equiv.Perm.mul_apply, ← pow_succ']) j
          rw [← hk, hk' k]; exact Equiv.Perm.pow_apply_mem_support.mpr hu₀) (fun z hz ↦ by
            obtain ⟨k, hk⟩ := exists_nat_pow_of_sameCycle hc.isCycle
              (hc.isCycle.sameCycle (Equiv.Perm.mem_support.mp hu₀) (Equiv.Perm.mem_support.mp hz))
            rw [← hk]; exact (hstep_all k).1)
        rw [show c = d from Equiv.ext fun z ↦ if hz : z ∈ c.support then (hagree z hz).symm else by
          rw [Equiv.Perm.notMem_support.mp hz, Equiv.Perm.notMem_support.mp (hsupp_eq ▸ hz)]]
      rcases hstep0 with h0 | h0
      · exact (halign c' hc' hC' hu₀' h0.symm) ▸ hC'
      · have hinv_eq := halign (c')⁻¹ hc'.inv (by simpa [Sym2.eq_swap] using hC')
          (by simpa [Equiv.Perm.support_inv] using hu₀') (by conv_lhs => rw [h0]; simp)
        rw [show s((c')⁻¹, ((c')⁻¹)⁻¹) = s(c', (c')⁻¹) by rw [inv_inv, Sym2.eq_swap]] at hinv_eq
        exact hinv_eq ▸ hC'
  exact ElemSubgraph.ext
    (Finset.Subset.antisymm (hedge_sub hU₁ hU₂ fun _ _ ↦ by rw [hEq])
      (hedge_sub hU₂ hU₁ fun _ _ ↦ by rw [hEq]))
    (Finset.Subset.antisymm (hcyc_sub hU₁ hU₂ fun _ _ ↦ by rw [hEq])
      (hcyc_sub hU₂ hU₁ fun _ _ ↦ by rw [hEq]))

private lemma exists_elemSubgraph_toSubgraph_eq {G : SimpleGraph V} {r : ℕ}
    (G' : G.Subgraph) (hElem : G'.coe.IsElemGraph) (hCard : Nat.card G'.verts = r) :
    ∃ (U : ElemSubgraph V) (hU : G.IsElemSubgraph r U),
      elemToSubgraph hU = G' ∧
        #U.edges = G'.coe.edgeCompCount ∧ #U.cycles = G'.coe.cycleCompCount := by
  classical
  let isEdge (K : G'.coe.ConnectedComponent) : Prop :=
    Nonempty (K.toSimpleGraph ≃g (⊤ : SimpleGraph (Fin 2)))
  let edgeOf (K : G'.coe.ConnectedComponent) : Sym2 V :=
    if h : isEdge K then s((h.some.symm 0).1.1, (h.some.symm 1).1.1)
    else s(K.exists_rep.choose.1, K.exists_rep.choose.1)
  have hedgeOf : ∀ K (h : isEdge K), edgeOf K ∈ G.edgeSet ∧
      ((edgeOf K).toFinset : Set V) = (K.supp.image Subtype.val : Set V) ∧
      (∀ u v, u ∈ (K.supp.image Subtype.val : Set V) →
        v ∈ (K.supp.image Subtype.val : Set V) → (G'.Adj u v ↔ s(u, v) = edgeOf K)) := by
    intro K h; dsimp only [edgeOf]; split_ifs
    let φ := h.some; let u := (φ.symm 0).1.1; let v := (φ.symm 1).1.1
    have hadjG' : G'.Adj u v :=
      φ.symm.map_rel_iff.mpr (by decide : (⊤ : SimpleGraph (Fin 2)).Adj 0 1)
    have hne : u ≠ v := G.ne_of_adj (G'.adj_sub hadjG')
    have hset : ((s(u, v)).toFinset : Set V) = (K.supp.image Subtype.val : Set V) := by
      ext x; simp only [Sym2.mem_toFinset, Sym2.mem_iff, Set.mem_image, SetLike.mem_coe]
      refine ⟨fun hx ↦ hx.elim (fun h1 ↦ ⟨(φ.symm 0).1, (φ.symm 0).2, h1.symm⟩)
          (fun h2 ↦ ⟨(φ.symm 1).1, (φ.symm 1).2, h2.symm⟩),
        fun ⟨w, hw, hwEq⟩ ↦ (by omega : φ ⟨w, hw⟩ = 0 ∨ φ ⟨w, hw⟩ = 1).elim
          (fun h0 ↦ Or.inl (hwEq.symm.trans
            (congrArg (fun z : K ↦ z.1.1) (φ.symm_apply_eq.mpr h0.symm).symm)))
          (fun h1 ↦ Or.inr (hwEq.symm.trans
            (congrArg (fun z : K ↦ z.1.1) (φ.symm_apply_eq.mpr h1.symm).symm)))⟩
    refine ⟨G'.edgeSet_subset hadjG', hset, fun x y hx hy ↦ ?_⟩
    have hdiag : ∀ z, s(z, z) ≠ s(u, v) := fun z h' ↦ (Sym2.eq_iff.mp h').elim
      (fun ⟨h1, h2⟩ ↦ hne (h1.symm.trans h2)) (fun ⟨h1, h2⟩ ↦ hne (h2.symm.trans h1))
    rcases (by simpa [← hset] using hx : x = u ∨ x = v) with rfl | rfl <;>
      rcases (by simpa [← hset] using hy : y = u ∨ y = v) with rfl | rfl
    exacts [⟨fun h' ↦ absurd h' (G'.loopless.irrefl _), fun h' ↦ absurd h' (hdiag _)⟩,
      ⟨fun _ ↦ rfl, fun _ ↦ hadjG'⟩, ⟨fun _ ↦ Sym2.eq_swap, fun _ ↦ hadjG'.symm⟩,
      ⟨fun h' ↦ absurd h' (G'.loopless.irrefl _), fun h' ↦ absurd h' (hdiag _)⟩]
  let cycleOfComp (K : G'.coe.ConnectedComponent) : Equiv.Perm V :=
    if h : ¬ isEdge K then
      have hex := (hElem K).resolve_left h
      (List.ofFn (fun i : Fin hex.choose ↦ (hex.choose_spec.2.some.symm i).1.1)).formPerm
    else 1
  have hcycleOfComp : ∀ K (h : ¬ isEdge K), G.IsDicycle (cycleOfComp K) ∧
      ((cycleOfComp K).support : Set V) = (K.supp.image Subtype.val : Set V) ∧
      (∀ u v, u ∈ (K.supp.image Subtype.val : Set V) → v ∈ (K.supp.image Subtype.val : Set V) →
        (G'.Adj u v ↔ s(u, v) ∈ cycleEdges s(cycleOfComp K, (cycleOfComp K)⁻¹))) := by
    intro K h; dsimp only [cycleOfComp]; split_ifs
    have hex := (hElem K).resolve_left h; set m := hex.choose
    have hm : 3 ≤ m := hex.choose_spec.1; let _ : NeZero m := ⟨by omega⟩
    let φ : cycleGraph m ≃g K.toSimpleGraph := hex.choose_spec.2.some.symm
    let L : List V := List.ofFn (fun i : Fin m ↦ (φ i).1.1)
    have hlen : L.length = m := List.length_ofFn
    have hinj : Function.Injective (fun i : Fin m ↦ (φ i).1.1) := fun i j hij ↦
      φ.injective (Subtype.ext (Subtype.ext hij))
    have hL_nodup : L.Nodup := List.nodup_ofFn.mpr hinj
    have hcyc : L.formPerm.IsCycle := List.isCycle_formPerm hL_nodup (by omega)
    have hsupp : L.formPerm.support = L.toFinset := List.support_formPerm_of_nodup L hL_nodup
      fun _ hx ↦ by rw [hx] at hlen; simp at hlen; omega
    have hcard : #L.formPerm.support = m := by
      rw [hsupp, List.toFinset_card_of_nodup hL_nodup, hlen]
    have hset : (L.formPerm.support : Set V) = (K.supp.image Subtype.val : Set V) := by
      ext x; simp only [hsupp, List.mem_toFinset, List.mem_ofFn, Set.mem_image, SetLike.mem_coe, L]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨(φ i).1, (φ i).2, hi⟩,
        fun ⟨w, hw, hwEq⟩ ↦ ⟨φ.symm ⟨w, hw⟩, by rw [φ.apply_symm_apply]; exact hwEq⟩⟩
    have hstep : ∀ i : Fin m, L.formPerm ((φ i).1.1) = (φ (i + 1)).1.1 := fun i ↦ by
      have hi : i.val < L.length := hlen.symm ▸ i.isLt
      have hget : L[i.val]'hi = (φ i).1.1 := by simp [L]
      rw [← hget, List.formPerm_apply_getElem L hL_nodup i.val hi]
      have hmod : (i.val + 1) % L.length = (i + 1).val := by
        rw [hlen, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < m)]
      simp only [L, hmod, List.getElem_ofFn]
    have hφ_eq : ∀ w (hw : w ∈ K.supp), w.1 = (φ (φ.symm ⟨w, hw⟩)).1.1 :=
      fun w hw ↦ congrArg (fun z : K ↦ z.1.1) (φ.apply_symm_apply ⟨w, hw⟩).symm
    have hadj : ∀ u ∈ L.formPerm.support, G.Adj u (L.formPerm u) := fun u hu ↦ by
      obtain ⟨w, hw, hwEq⟩ :=
        (hset ▸ Finset.mem_coe.mpr hu : u ∈ (K.supp.image Subtype.val : Set V))
      subst hwEq; rw [hφ_eq w hw, hstep]
      exact G'.adj_sub (φ.map_rel_iff.mpr (TauCeti.cycleGraph_adj_add_one hm _))
    refine ⟨⟨hcyc, show 3 ≤ #L.formPerm.support by omega, hadj⟩, hset,
      fun u v ⟨wu, hwu, hwEq⟩ ⟨wv, hwv, hvEq⟩ ↦ ?_⟩
    subst hwEq; subst hvEq; let i := φ.symm ⟨wu, hwu⟩; let j := φ.symm ⟨wv, hwv⟩
    rw [hφ_eq wu hwu, hφ_eq wv hwv, mem_cycleEdges_pair_inv_iff, hstep i, hstep j,
      and_iff_right (Finset.mem_coe.mp (hset.symm ▸ ⟨(φ i).1, (φ i).2, rfl⟩)),
      show (φ j).1.1 = (φ (i + 1)).1.1 ↔ j = i + 1 from ⟨fun h ↦ hinj h, fun h ↦ by rw [h]⟩,
      show (φ i).1.1 = (φ (j + 1)).1.1 ↔ i = j + 1 from ⟨fun h ↦ hinj h, fun h ↦ by rw [h]⟩]
    change K.toSimpleGraph.Adj (φ i) (φ j) ↔ _
    rw [φ.map_rel_iff, cycleGraph_adj', fin_sub_val_eq_one_iff (by omega) i j,
      fin_sub_val_eq_one_iff (by omega) j i, or_comm]
  let U : ElemSubgraph V :=
    { edges := (Finset.univ.filter isEdge).image edgeOf
      cycles := (Finset.univ.filter (fun K ↦ ¬ isEdge K)).image
        (fun K ↦ s(cycleOfComp K, (cycleOfComp K)⁻¹)) }
  have hdisj_comp : ∀ K₁ K₂ : G'.coe.ConnectedComponent, K₁ ≠ K₂ →
      Disjoint (K₁.supp.image Subtype.val) (K₂.supp.image Subtype.val) := fun K₁ K₂ hne ↦
    Set.disjoint_left.mpr fun _ ⟨⟨y₁, hy₁⟩, h1, hEq1⟩ ⟨⟨y₂, hy₂⟩, h2, hEq2⟩ ↦ hne <|
      ConnectedComponent.eq_of_common_vertex h1 <|
        (show (⟨y₂, hy₂⟩ : G'.verts) = ⟨y₁, hy₁⟩ from Subtype.ext (hEq2.trans hEq1.symm)) ▸ h2
  have hsupp_inj : ∀ K₁ K₂ : G'.coe.ConnectedComponent,
      (K₁.supp.image Subtype.val : Set V) = K₂.supp.image Subtype.val → K₁ = K₂ :=
    fun K₁ K₂ hEq ↦ by
      by_contra hne; obtain ⟨w, hw⟩ := K₁.nonempty_supp
      exact Set.disjoint_left.mp (hdisj_comp K₁ K₂ hne) ⟨w, hw, rfl⟩ (hEq ▸ ⟨w, hw, rfl⟩)
  have hverts_eq : (elemVerts U : Set V) = G'.verts := by
    ext x; simp only [elemVerts, U, Finset.coe_union, Finset.coe_biUnion, Set.mem_union,
      Set.mem_iUnion, Finset.mem_coe, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and]
    refine ⟨fun h ↦ h.elim (fun ⟨_, ⟨K, hK, rfl⟩, hxe⟩ ↦ by
        obtain ⟨w, _, hwEq⟩ := (hedgeOf K hK).2.1 ▸ Finset.mem_coe.mpr hxe; exact hwEq ▸ w.2)
      (fun ⟨_, ⟨K, hK, rfl⟩, hxC⟩ ↦ by
        rw [ElemSubgraph.cycleSupport_pair_inv] at hxC
        obtain ⟨w, _, hwEq⟩ := (hcycleOfComp K hK).2.1 ▸ Finset.mem_coe.mpr hxC; exact hwEq ▸ w.2),
      fun hx ↦ ?_⟩
    let K := G'.coe.connectedComponentMk ⟨x, hx⟩
    have hxin : x ∈ (K.supp.image Subtype.val : Set V) :=
      ⟨⟨x, hx⟩, ConnectedComponent.connectedComponentMk_mem, rfl⟩
    by_cases h : isEdge K
    · exact Or.inl ⟨edgeOf K, ⟨K, h, rfl⟩, Finset.mem_coe.mp ((hedgeOf K h).2.1.symm ▸ hxin)⟩
    · exact Or.inr ⟨s(cycleOfComp K, (cycleOfComp K)⁻¹), ⟨K, h, rfl⟩,
        (ElemSubgraph.cycleSupport_pair_inv (cycleOfComp K)).symm ▸
          Finset.mem_coe.mp ((hcycleOfComp K h).2.1.symm ▸ hxin)⟩
  have hU : G.IsElemSubgraph r U := by
    refine ⟨fun e he ↦ ?_, fun C hC ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ ?_,
      fun C₁ hC₁ C₂ hC₂ hne ↦ ?_, fun e he C hC ↦ ?_, ?_⟩
    · obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp he; exact (hedgeOf K (Finset.mem_filter.mp hK).2).1
    · obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp hC
      exact ⟨cycleOfComp K, (hcycleOfComp K (Finset.mem_filter.mp hK).2).1, rfl⟩
    · obtain ⟨K₁, hc₁, rfl⟩ := Finset.mem_image.mp he₁
      obtain ⟨K₂, hc₂, rfl⟩ := Finset.mem_image.mp he₂
      rw [← Finset.disjoint_coe, (hedgeOf K₁ (Finset.mem_filter.mp hc₁).2).2.1,
        (hedgeOf K₂ (Finset.mem_filter.mp hc₂).2).2.1]
      exact hdisj_comp K₁ K₂ fun hEq ↦ hne (hEq ▸ rfl)
    · obtain ⟨K₁, hc₁, rfl⟩ := Finset.mem_image.mp hC₁
      obtain ⟨K₂, hc₂, rfl⟩ := Finset.mem_image.mp hC₂
      rw [ElemSubgraph.cycleSupport_pair_inv, ElemSubgraph.cycleSupport_pair_inv,
        ← Finset.disjoint_coe, (hcycleOfComp K₁ (Finset.mem_filter.mp hc₁).2).2.1,
        (hcycleOfComp K₂ (Finset.mem_filter.mp hc₂).2).2.1]
      exact hdisj_comp K₁ K₂ fun hEq ↦ hne (hEq ▸ rfl)
    · obtain ⟨K₁, hc₁, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨K₂, hc₂, rfl⟩ := Finset.mem_image.mp hC
      rw [ElemSubgraph.cycleSupport_pair_inv, ← Finset.disjoint_coe,
        (hedgeOf K₁ (Finset.mem_filter.mp hc₁).2).2.1,
        (hcycleOfComp K₂ (Finset.mem_filter.mp hc₂).2).2.1]
      exact hdisj_comp K₁ K₂ fun hEq ↦
        (Finset.mem_filter.mp hc₂).2 (hEq ▸ (Finset.mem_filter.mp hc₁).2)
    · rw [← hCard, Nat.card_coe_set_eq, ← Set.ncard_coe_finset]
      exact congrArg Set.ncard (by simpa [elemVerts] using hverts_eq)
  have hsub_eq : elemToSubgraph hU = G' := by
    ext u v
    · exact Set.ext_iff.mp hverts_eq u
    · change s(u, v) ∈ elemAllEdges U ↔ G'.Adj u v
      simp only [elemAllEdges, U, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image,
        Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun h ↦ h.elim (fun ⟨K, hK, hEq⟩ ↦ ((hedgeOf K hK).2.2 u v
          ((hedgeOf K hK).2.1 ▸ hEq ▸ Sym2.mem_toFinset.mpr (Sym2.mem_mk_left u v))
          ((hedgeOf K hK).2.1 ▸ hEq ▸ Sym2.mem_toFinset.mpr (Sym2.mem_mk_right u v))).mpr hEq.symm)
        (fun ⟨_, ⟨K, hK, rfl⟩, hmem⟩ ↦ by
          have hu' : u ∈ ((cycleOfComp K).support : Set V) :=
            (mem_cycleEdges_pair_inv_iff.mp hmem).1
          have hv' : v ∈ ((cycleOfComp K).support : Set V) :=
            (mem_cycleEdges_pair_inv_iff.mp hmem).2.elim
              (fun h ↦ h ▸ Equiv.Perm.apply_mem_support.mpr hu') (fun h ↦ by
                by_contra hn; rw [h, Equiv.Perm.notMem_support.mp hn] at hu'; exact hn hu')
          exact ((hcycleOfComp K hK).2.2 u v ((hcycleOfComp K hK).2.1 ▸ hu')
            ((hcycleOfComp K hK).2.1 ▸ hv')).mpr hmem), fun huv ↦ ?_⟩
      let K := G'.coe.connectedComponentMk ⟨u, G'.edge_vert huv⟩
      have huin : u ∈ (K.supp.image Subtype.val : Set V) :=
        ⟨⟨u, G'.edge_vert huv⟩, ConnectedComponent.connectedComponentMk_mem, rfl⟩
      have hvin : v ∈ (K.supp.image Subtype.val : Set V) := ⟨⟨v, G'.edge_vert huv.symm⟩,
        ConnectedComponent.sound (Adj.reachable (show G'.coe.Adj _ _ from huv.symm)), rfl⟩
      by_cases h : isEdge K
      · exact Or.inl ⟨K, h, ((hedgeOf K h).2.2 u v huin hvin).mp huv |>.symm⟩
      · exact Or.inr ⟨s(cycleOfComp K, (cycleOfComp K)⁻¹), ⟨K, h, rfl⟩,
          ((hcycleOfComp K h).2.2 u v huin hvin).mp huv⟩
  have hec : #U.edges = G'.coe.edgeCompCount := by
    rw [edgeCompCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact Finset.card_image_of_injOn fun K₁ h1 K₂ h2 hEq ↦ hsupp_inj K₁ K₂ (by
      rw [← (hedgeOf K₁ (Finset.mem_filter.mp h1).2).2.1,
        ← (hedgeOf K₂ (Finset.mem_filter.mp h2).2).2.1, hEq])
  have hcc : #U.cycles = G'.coe.cycleCompCount := by
    rw [cycleCompCount_def, Nat.card_eq_fintype_card]
    have heqv : {K : G'.coe.ConnectedComponent //
        ∃ m ≥ 3, Nonempty (K.toSimpleGraph ≃g cycleGraph m)} ≃
        {K : G'.coe.ConnectedComponent // ¬ isEdge K} :=
      Equiv.subtypeEquiv (Equiv.refl _) fun K ↦ ⟨fun ⟨m, hm, ⟨g⟩⟩ ⟨f⟩ ↦ by
          have := Nat.card_congr (f.symm.trans g).toEquiv; rw [Nat.card_fin, Nat.card_fin] at this
          omega, fun hn ↦ (hElem K).resolve_left hn⟩
    rw [Fintype.card_congr heqv, Fintype.card_subtype]
    exact Finset.card_image_of_injOn fun K₁ h1 K₂ h2 hEq ↦ hsupp_inj K₁ K₂ (by
      rw [← (hcycleOfComp K₁ (Finset.mem_filter.mp h1).2).2.1,
        ← (hcycleOfComp K₂ (Finset.mem_filter.mp h2).2).2.1]
      simpa [ElemSubgraph.cycleSupport_pair_inv] using
        congrArg (fun C ↦ (ElemSubgraph.cycleSupport C : Set V)) hEq)
  exact ⟨U, hU, hsub_eq, hec, hcc⟩

/-- **Sachs Coefficient Theorem (`ElemIsoClass` form over `ℤ`)**: for any finite simple graph `G`
and any `r : ℕ`, the `r`-th coefficient of `det (1 - X A(G))` over `ℤ` equals
`∑_{c ∈ ElemIsoClass r} (-1)^{edgeCompCount c} (-2)^{cycleCompCount c} copyCount c G`. -/
theorem coeff_charpolyRev_adjMatrix_eq_sum_elemIsoClass (G : SimpleGraph V)
    [DecidableRel G.Adj] (r : ℕ) :
    ((G.adjMatrix ℤ).charpolyRev.coeff r) =
      ∑ c : ElemIsoClass r,
        (-1 : ℤ) ^ c.edgeCompCount * (-2 : ℤ) ^ c.cycleCompCount * (c.copyCount G : ℤ) := by
  classical
  rw [G.coeff_charpolyRev_adjMatrix_eq_sum_elemSubgraphs r]
  let GoodU := {U : ElemSubgraph V // G.IsElemSubgraph r U}
  let GoodG' := {G' : G.Subgraph // G'.coe.IsElemGraph ∧ Nat.card G'.verts = r}
  have hsum_sub : (∑ U ∈ G.elemSubgraphs r, (-1 : ℤ) ^ #U.edges * (-2 : ℤ) ^ #U.cycles) =
      ∑ U : GoodU, (-1 : ℤ) ^ #U.1.edges * (-2 : ℤ) ^ #U.1.cycles := by
    rw [← Finset.sum_coe_sort (G.elemSubgraphs r)]
    exact Fintype.sum_equiv ⟨fun ⟨U, hU⟩ ↦ ⟨U, mem_elemSubgraphs_iff.mp hU⟩,
      fun ⟨U, hU⟩ ↦ ⟨U, mem_elemSubgraphs_iff.mpr hU⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ _ _ fun _ ↦ rfl
  let fromG' (G' : GoodG') : GoodU :=
    let res := exists_elemSubgraph_toSubgraph_eq G'.1 G'.2.1 G'.2.2
    ⟨res.choose, res.choose_spec.choose⟩
  let toG' (U : GoodU) : GoodG' :=
    ⟨elemToSubgraph U.2, elemToSubgraph_isElemGraph U.2, elemToSubgraph_verts_card U.2⟩
  have hright : ∀ G' : GoodG', toG' (fromG' G') = G' := fun G' ↦
    Subtype.ext (exists_elemSubgraph_toSubgraph_eq G'.1 G'.2.1 G'.2.2).choose_spec.choose_spec.1
  let heqv_UG' : GoodG' ≃ GoodU := ⟨fromG', toG', hright, fun U ↦ Subtype.ext
    (elemToSubgraph_injective (fromG' (toG' U)).2 U.2 (congrArg Subtype.val (hright (toG' U))))⟩
  let finIso (G' : G.Subgraph) (hCard : Nat.card G'.verts = r) :
      Σ H : SimpleGraph (Fin r), G'.coe ≃g H :=
    let _ : Fintype G'.verts := Fintype.ofFinite _
    let e : G'.verts ≃ Fin r :=
      Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card]; exact hCard)
    ⟨G'.coe.comap e.symm, ⟨e, fun {_ _} ↦ by simp⟩⟩
  let classOf (G' : GoodG') : ElemIsoClass r :=
    ElemIsoClass.mk (finIso G'.1 G'.2.2).1 ((finIso G'.1 G'.2.2).2.isElemGraph_iff.mp G'.2.1)
  rw [hsum_sub, show (∑ U : GoodU, (-1 : ℤ) ^ #U.1.edges * (-2 : ℤ) ^ #U.1.cycles) =
      ∑ G' : GoodG', (-1 : ℤ) ^ G'.1.coe.edgeCompCount * (-2 : ℤ) ^ G'.1.coe.cycleCompCount from
    (Fintype.sum_equiv heqv_UG' _ _ fun G' ↦ by
      have hsp := (exists_elemSubgraph_toSubgraph_eq G'.1 G'.2.1 G'.2.2).choose_spec.choose_spec
      simp only [heqv_UG', Equiv.coe_fn_mk, fromG', hsp.2.1, hsp.2.2]).symm,
    ← Fintype.sum_fiberwise classOf
      (fun G' : GoodG' ↦ (-1 : ℤ) ^ G'.1.coe.edgeCompCount * (-2 : ℤ) ^ G'.1.coe.cycleCompCount)]
  refine Finset.sum_congr rfl fun c _ ↦ ?_; obtain ⟨H, hH, rfl⟩ := c.exists_graph
  rw [ElemIsoClass.edgeCompCount_mk, ElemIsoClass.cycleCompCount_mk, ElemIsoClass.copyCount_mk,
    copyCount_eq_natCard_subgraph, Nat.card_eq_fintype_card]
  have hfib_equiv : {G' : GoodG' // classOf G' = ElemIsoClass.mk H hH} ≃
      {G' : G.Subgraph // Nonempty (H ≃g G'.coe)} :=
    ⟨fun G' ↦ ⟨G'.1.1, let ⟨f⟩ := ElemIsoClass.mk_eq_mk_iff.mp G'.2
        ⟨((finIso G'.1.1 G'.1.2.2).2.trans f).symm⟩⟩,
      fun ⟨G', he⟩ ↦
        have hCard : Nat.card G'.verts = r :=
          he.elim fun e ↦ by rw [← Nat.card_congr e.toEquiv, Nat.card_fin]
        ⟨⟨G', he.elim fun e ↦ e.isElemGraph_iff.mp hH, hCard⟩,
          ElemIsoClass.mk_eq_mk_iff.mpr (he.map fun e ↦ (finIso G' hCard).2.symm.trans e.symm)⟩,
      fun _ ↦ Subtype.ext (Subtype.ext rfl), fun _ ↦ Subtype.ext rfl⟩
  rw [Finset.sum_congr rfl fun G' _ ↦ by
      obtain ⟨f⟩ := ElemIsoClass.mk_eq_mk_iff.mp G'.2
      rw [edgeCompCount_congr_iso ((finIso G'.1.1 G'.1.2.2).2.trans f),
        cycleCompCount_congr_iso ((finIso G'.1.1 G'.1.2.2).2.trans f)],
    Finset.sum_const, Finset.card_univ, Fintype.card_congr hfib_equiv, nsmul_eq_mul, mul_comm]

/-- **Sachs Coefficient Theorem (`charpolyRev` over an arbitrary commutative ring)**: for any
commutative ring `R`, finite simple graph `G`, and `r : ℕ`, the `r`-th coefficient of
`det (1 - X A(G))` over `R` equals
`∑_{c ∈ ElemIsoClass r} (-1)^{edgeCompCount c} (-2)^{cycleCompCount c} copyCount c G`. -/
theorem coeff_charpolyRev_adjMatrix {R : Type*} [CommRing R] (G : SimpleGraph V)
    [DecidableRel G.Adj] (r : ℕ) :
    ((G.adjMatrix R).charpolyRev.coeff r) =
      ∑ c : ElemIsoClass r,
        (-1 : R) ^ c.edgeCompCount * (-2 : R) ^ c.cycleCompCount * (c.copyCount G : R) := by
  have hmap : (G.adjMatrix ℤ).map (Int.castRingHom R) = G.adjMatrix R := by
    ext i j; by_cases h : G.Adj i j <;> simp [h]
  rw [← hmap, Matrix.charpolyRev_map, Polynomial.coeff_map,
    G.coeff_charpolyRev_adjMatrix_eq_sum_elemIsoClass r, map_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp only [map_mul, map_pow, map_neg, map_one, map_natCast, eq_intCast]; norm_cast

/-- **Sachs Coefficient Theorem (`charpoly` over an arbitrary commutative ring)**: for any
commutative ring `R`, finite simple graph `G`, and `r ≤ Fintype.card V`, the coefficient of
`X^{|V| - r}` in `(G.adjMatrix R).charpoly` equals
`∑_{c ∈ ElemIsoClass r} (-1)^{edgeCompCount c} (-2)^{cycleCompCount c} copyCount c G`. -/
theorem coeff_charpoly_adjMatrix_card_sub {R : Type*} [CommRing R] (G : SimpleGraph V)
    [DecidableRel G.Adj] {r : ℕ} (hr : r ≤ Fintype.card V) :
    ((G.adjMatrix R).charpoly.coeff (Fintype.card V - r)) =
      ∑ c : ElemIsoClass r,
        (-1 : R) ^ c.edgeCompCount * (-2 : R) ^ c.cycleCompCount * (c.copyCount G : R) := by
  have href : (G.adjMatrix R).charpolyRev.coeff r =
      (G.adjMatrix R).charpoly.coeff (Fintype.card V - r) := by
    rw [Matrix.charpolyRev_eq_reflect, Polynomial.coeff_reflect, Polynomial.revAt_le hr]
  rw [← href]; exact G.coeff_charpolyRev_adjMatrix r

/-! ### 6. Concrete Benchmark Evaluations -/

private lemma coeff_charpolyRev_adjMatrix_fin_self {n : ℕ} (H : SimpleGraph (Fin n))
    [DecidableRel H.Adj] :
    ((H.adjMatrix ℤ).charpolyRev.coeff n) = (-1 : ℤ) ^ n * (H.adjMatrix ℤ).det := by
  let e : (Finset.univ : Finset (Fin n)) ≃ Fin n := Equiv.subtypeUnivEquiv fun _ ↦ Finset.mem_univ _
  rw [Matrix.coeff_charpolyRev, show Finset.univ.powersetCard n = {Finset.univ} from Finset.ext
      fun s ↦ by simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.mem_singleton]; exact ⟨fun h ↦ Finset.eq_univ_of_card s (by simpa using h),
        fun h ↦ by simp [h]⟩, Finset.sum_singleton]
  exact congrArg ((-1 : ℤ) ^ n * ·) (Matrix.det_submatrix_equiv_self e (H.adjMatrix ℤ))

/-- Benchmark on `K₂`: `[X^2] det (1 - X A(K₂)) = -1`. -/
theorem coeff_charpolyRev_adjMatrix_top_fin_two :
    (((⊤ : SimpleGraph (Fin 2)).adjMatrix ℤ).charpolyRev.coeff 2) = -1 := by
  rw [coeff_charpolyRev_adjMatrix_fin_self, Matrix.det_fin_two]; decide

/-- Benchmark on `K₃`: `[X^3] det (1 - X A(K₃)) = -2`. -/
theorem coeff_charpolyRev_adjMatrix_top_fin_three :
    (((⊤ : SimpleGraph (Fin 3)).adjMatrix ℤ).charpolyRev.coeff 3) = -2 := by
  rw [coeff_charpolyRev_adjMatrix_fin_self, Matrix.det_fin_three]; decide

end SachsIsoClassExpansion

end SimpleGraph
