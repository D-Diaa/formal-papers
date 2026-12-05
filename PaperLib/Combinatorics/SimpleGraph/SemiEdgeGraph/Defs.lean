/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import TauCeti.Combinatorics.Graph.Serre.Basic
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Generalized Graphs with Semi-Edges, Tensor Products, and $(1, 2)$-Factorizations

This module develops the dart-involution foundation for generalized graphs allowing multiple edges,
self-loops, and semi-edges (dangling half-edges fixed by the dart involution), following the
combinatorial framework of Malnič, Nedela, and Škoviera (2000) and Mednykh and Nedela (2006).

## Main definitions

* `PaperLib.SemiEdgeGraph`: dart-involution generalized graph on vertices `V` and darts `D` with
  incidence map `inc : D → V` and involutive permutation `mate : Equiv.Perm D`.
* `PaperLib.SemiEdgeGraph.dartSet`, `PaperLib.SemiEdgeGraph.eDegree`,
  `PaperLib.SemiEdgeGraph.degree`, `PaperLib.SemiEdgeGraph.IsRegularOfDegree`: dart neighborhoods,
  extended and natural vertex degrees, and `d`-regularity.
* `PaperLib.SemiEdgeGraph.IsSemiEdge`, `PaperLib.SemiEdgeGraph.IsLoopDart`,
  `PaperLib.SemiEdgeGraph.IsOrdinaryDart`, `PaperLib.SemiEdgeGraph.NoSemiEdges`,
  `PaperLib.SemiEdgeGraph.Loopless`, `PaperLib.SemiEdgeGraph.NoParallelEdges`,
  `PaperLib.SemiEdgeGraph.IsSimple`: dart trichotomy and graph-level structural predicates.
* `PaperLib.SemiEdgeGraph.ofSimpleGraph`, `PaperLib.SemiEdgeGraph.toSimpleGraph`,
  `PaperLib.SemiEdgeGraph.toSerreGraph`, `PaperLib.SemiEdgeGraph.ofSerreGraph`: bridges between
  generalized graphs, `SimpleGraph`, and `TauCeti.SerreGraph`.
* `PaperLib.SemiEdgeGraph.tensorProd`: categorical (tensor) product `G.tensorProd H`.
* `PaperLib.SemiEdgeGraph.IsMateClosed`, `PaperLib.SemiEdgeGraph.restrictDarts`,
  `PaperLib.SemiEdgeGraph.deleteDarts`, `PaperLib.SemiEdgeGraph.IsOneFactor`,
  `PaperLib.SemiEdgeGraph.IsOneFactor.dartAt`, `PaperLib.SemiEdgeGraph.IsOneFactor.vertPerm`,
  `PaperLib.SemiEdgeGraph.IsCycleTwoFactor`, `PaperLib.SemiEdgeGraph.HasABFactorization`:
  spanning dart restriction/deletion and `(a, b)`-factorizations.
* `PaperLib.SemiEdgeGraph.dipole`, `PaperLib.SemiEdgeGraph.bouquet`: concrete finite `d`-regular
  dipole and single-vertex loop/semi-edge bouquet benchmarks.

## Main results

* `PaperLib.SemiEdgeGraph.sum_degree_eq_card_darts`: handshaking identity relating the sum of
  vertex degrees to `Fintype.card D`.
* `PaperLib.SemiEdgeGraph.isSemiEdge_or_isLoopDart_or_isOrdinaryDart`: exact trichotomy of darts
  and mate-invariance of each class.
* `PaperLib.SemiEdgeGraph.isSimple_ofSimpleGraph`,
  `PaperLib.SemiEdgeGraph.toSimpleGraph_ofSimpleGraph`,
  `PaperLib.SemiEdgeGraph.IsSimple.isRegularOfDegree_toSimpleGraph_iff`,
  `PaperLib.SemiEdgeGraph.toSerreGraph_ofSerreGraph`: canonical correspondences with simple graphs
  and `TauCeti.SerreGraph`.
* `PaperLib.SemiEdgeGraph.eDegree_tensorProd`,
  `PaperLib.SemiEdgeGraph.isRegularOfDegree_tensorProd`,
  `PaperLib.SemiEdgeGraph.noSemiEdges_tensorProd_left`,
  `PaperLib.SemiEdgeGraph.loopless_tensorProd_left`: degree multiplicativity and elimination of
  semi-edges and loops in tensor products.
* `PaperLib.SemiEdgeGraph.IsOneFactor.vertPerm_apply_eq_self_iff_isSemiEdge`,
  `PaperLib.SemiEdgeGraph.isRegularOfDegree_deleteDarts_of_isOneFactor`,
  `PaperLib.SemiEdgeGraph.HasABFactorization.isRegularOfDegree`: induced vertex involutions of
  `1`-factors, degree reduction upon deletion, and `(a + 2 * b)`-regularity of `(a, b)`-factors.

## References

* Malnič, A., Nedela, R., & Škoviera, M. (2000). Lifting graph automorphisms by voltage
  assignments. *European Journal of Combinatorics*, 21(7), 927–947. DOI: `10.1006/eujc.2000.0390`.
* Mednykh, A., & Nedela, R. (2006). Enumeration of unrooted maps of a given genus. *Journal of
  Combinatorial Theory, Series B*, 96(5), 706–729. DOI: `10.1016/j.jctb.2006.01.005`.
* Bondy, J. A., & Murty, U. S. R. (2007). *Graph Theory*. Springer.
  DOI: `10.1007/978-1-84628-970-5`.
* Chartrand, G., Lesniak, L., & Zhang, P. (2015). *Graphs & Digraphs*. CRC Press.
  DOI: `10.1201/b19731`.
-/

public section

namespace PaperLib

open scoped Function

universe u v u₁ v₁ u₂ v₂

/-- A generalized graph (graph with semi-edges) on vertex type `V` and dart type `D`, given by an
incidence map `inc : D → V` and an involutive dart-pairing permutation `mate : Equiv.Perm D`.
Fixed points `mate d = d` represent semi-edges, non-fixed pairs with equal incident vertices
represent loops, and pairs with distinct incident vertices represent ordinary edges. -/
@[ext]
structure SemiEdgeGraph (V : Type u) (D : Type v) : Type (max u v) where
  /-- The vertex incident to a dart. -/
  inc : D → V
  /-- The dart-pairing involution. -/
  mate : Equiv.Perm D
  /-- Applying the dart pairing twice is the identity on darts. -/
  mate_involutive : Function.Involutive mate

namespace SemiEdgeGraph

/-! ### 1. Basic involution API -/

section Mate

variable {V : Type u} {D : Type v} (G : SemiEdgeGraph V D)

@[simp, grind =] theorem mate_mate (d : D) : G.mate (G.mate d) = d := G.mate_involutive d

@[simp] theorem mate_symm : G.mate.symm = G.mate :=
  Equiv.ext fun d ↦ G.mate.symm_apply_eq.mpr (G.mate_mate d).symm

/-- The dart-pairing involution is injective. -/
theorem mate_injective : Function.Injective G.mate := G.mate.injective

/-- The dart-pairing involution is surjective. -/
theorem mate_surjective : Function.Surjective G.mate := G.mate.surjective

/-- Two darts correspond under `mate` if and only if they correspond in the reverse direction. -/
theorem mate_eq_iff {G : SemiEdgeGraph V D} {d₁ d₂ : D} :
    G.mate d₁ = d₂ ↔ d₁ = G.mate d₂ :=
  ⟨fun h ↦ h ▸ (G.mate_mate d₁).symm, fun h ↦ h ▸ G.mate_mate d₂⟩

end Mate

/-! ### 2. Dart neighborhoods, degrees, regularity, and handshaking -/

section Degrees

variable {V : Type u} {D : Type v}

/-- The dart neighborhood $\Gamma_G(v) = \{d \in D : \mathrm{inc}(d) = v\}$ of a vertex `v`. -/
@[expose] def dartSet (G : SemiEdgeGraph V D) (v : V) : Set D := {d | G.inc d = v}

theorem dartSet_def (G : SemiEdgeGraph V D) (v : V) : G.dartSet v = {d | G.inc d = v} := rfl

@[simp, grind =] theorem mem_dartSet {G : SemiEdgeGraph V D} {v : V} {d : D} :
    d ∈ G.dartSet v ↔ G.inc d = v := Iff.rfl

theorem inc_mem_dartSet (G : SemiEdgeGraph V D) (d : D) : d ∈ G.dartSet (G.inc d) := rfl

/-- Distinct vertices have disjoint dart neighborhoods. -/
theorem pairwise_disjoint_dartSet (G : SemiEdgeGraph V D) : Pairwise (Disjoint on G.dartSet) := by
  intro u v huv
  rw [Function.onFun_apply, Set.disjoint_left]
  exact fun _ hdu hdv ↦ huv (hdu.symm.trans hdv)

@[simp] theorem iUnion_dartSet (G : SemiEdgeGraph V D) : (⋃ v : V, G.dartSet v) = Set.univ :=
  Set.ext fun _ ↦ by simp

/-- The extended degree $|\Gamma_G(v)| \in \mathbb{N}\infty$ of a vertex `v`. -/
noncomputable def eDegree (G : SemiEdgeGraph V D) (v : V) : ℕ∞ := (G.dartSet v).encard

theorem eDegree_def (G : SemiEdgeGraph V D) (v : V) : G.eDegree v = (G.dartSet v).encard := by
  rw [eDegree]

/-- The natural-number degree of a vertex `v`, defined as `(G.dartSet v).ncard`. -/
noncomputable def degree (G : SemiEdgeGraph V D) (v : V) : ℕ := (G.dartSet v).ncard

theorem degree_def (G : SemiEdgeGraph V D) (v : V) : G.degree v = (G.dartSet v).ncard := by
  rw [degree]

@[simp] theorem coe_degree_eq_eDegree [Finite D] (G : SemiEdgeGraph V D) (v : V) :
    (G.degree v : ℕ∞) = G.eDegree v := Set.coe_ncard_eq_encard (G.dartSet v)

/-- A generalized graph `G` is regular of degree `d` if every vertex dart neighborhood has extended
cardinality `d`. -/
@[expose] def IsRegularOfDegree (G : SemiEdgeGraph V D) (d : ℕ) : Prop :=
  ∀ v : V, (G.dartSet v).encard = d

theorem isRegularOfDegree_def (G : SemiEdgeGraph V D) (d : ℕ) :
    G.IsRegularOfDegree d = ∀ v : V, (G.dartSet v).encard = d := rfl

@[grind =] theorem isRegularOfDegree_iff {G : SemiEdgeGraph V D} {d : ℕ} :
    G.IsRegularOfDegree d ↔ ∀ v : V, (G.dartSet v).encard = d := Iff.rfl

theorem IsRegularOfDegree.eDegree_eq {G : SemiEdgeGraph V D} {d : ℕ}
    (h : G.IsRegularOfDegree d) (v : V) : G.eDegree v = d := h v

/-- Every vertex in a `d`-regular generalized graph has natural degree `d`. -/
theorem IsRegularOfDegree.degree_eq {G : SemiEdgeGraph V D} {d : ℕ}
    (h : G.IsRegularOfDegree d) (v : V) : G.degree v = d := by
  rw [degree_def, Set.ncard_def, h v, ENat.toNat_natCast]

/-- When `D` is finite, `G` is `d`-regular if and only if every vertex has natural degree `d`. -/
theorem isRegularOfDegree_iff_degree_eq [Finite D] {G : SemiEdgeGraph V D} {d : ℕ} :
    G.IsRegularOfDegree d ↔ ∀ v : V, G.degree v = d :=
  ⟨fun h v ↦ h.degree_eq v, fun h v ↦ by rw [← eDegree_def, ← G.coe_degree_eq_eDegree v, h v]⟩

/-- Handshaking identity for generalized graphs: on finite vertex and dart types, the sum of vertex
degrees equals the total number of darts. -/
theorem sum_degree_eq_card_darts [Fintype V] [Fintype D] (G : SemiEdgeGraph V D) :
    ∑ v : V, G.degree v = Fintype.card D := by
  classical
  have hdeg : ∀ v : V, G.degree v = (Finset.univ.filter fun d : D ↦ G.inc d = v).card := fun v ↦ by
    rw [degree_def, Set.ncard_eq_toFinset_card']
    congr 1; ext d; simp
  simp_rw [hdeg]
  simpa using (Finset.card_eq_sum_card_fiberwise
    (f := G.inc) (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)).symm

/-- In a finite `d`-regular generalized graph, `|D| = |V| * d`. -/
theorem IsRegularOfDegree.card_darts_eq [Fintype V] [Fintype D]
    {G : SemiEdgeGraph V D} {d : ℕ} (h : G.IsRegularOfDegree d) :
    Fintype.card D = Fintype.card V * d := by
  rw [← G.sum_degree_eq_card_darts]; simp [h.degree_eq]

end Degrees

/-! ### 3. Dart and graph classification -/

section Classification

variable {V : Type u} {D : Type v}

/-- A dart `d` is a semi-edge if it is fixed by the dart involution (`G.mate d = d`). -/
@[expose] def IsSemiEdge (G : SemiEdgeGraph V D) (d : D) : Prop := G.mate d = d

theorem isSemiEdge_def (G : SemiEdgeGraph V D) (d : D) : G.IsSemiEdge d = (G.mate d = d) := rfl

@[simp, grind =] theorem isSemiEdge_iff {G : SemiEdgeGraph V D} {d : D} :
    G.IsSemiEdge d ↔ G.mate d = d := Iff.rfl

/-- A dart `d` is a loop dart if `G.mate d ≠ d` and `G.mate d` is incident to `G.inc d`. -/
@[expose] def IsLoopDart (G : SemiEdgeGraph V D) (d : D) : Prop :=
  G.mate d ≠ d ∧ G.inc (G.mate d) = G.inc d

theorem isLoopDart_def (G : SemiEdgeGraph V D) (d : D) :
    G.IsLoopDart d = (G.mate d ≠ d ∧ G.inc (G.mate d) = G.inc d) := rfl

@[grind =] theorem isLoopDart_iff {G : SemiEdgeGraph V D} {d : D} :
    G.IsLoopDart d ↔ G.mate d ≠ d ∧ G.inc (G.mate d) = G.inc d := Iff.rfl

/-- A dart `d` is an ordinary dart if its mate is incident to a vertex distinct from `G.inc d`. -/
@[expose] def IsOrdinaryDart (G : SemiEdgeGraph V D) (d : D) : Prop := G.inc (G.mate d) ≠ G.inc d

theorem isOrdinaryDart_def (G : SemiEdgeGraph V D) (d : D) :
    G.IsOrdinaryDart d = (G.inc (G.mate d) ≠ G.inc d) := rfl

@[simp, grind =] theorem isOrdinaryDart_iff {G : SemiEdgeGraph V D} {d : D} :
    G.IsOrdinaryDart d ↔ G.inc (G.mate d) ≠ G.inc d := Iff.rfl

/-- Every ordinary dart is distinct from its mate. -/
theorem IsOrdinaryDart.mate_ne {G : SemiEdgeGraph V D} {d : D} (h : G.IsOrdinaryDart d) :
    G.mate d ≠ d := fun heq ↦ h (congrArg G.inc heq)

/-- Semi-edges are preserved by `mate`. -/
theorem isSemiEdge_mate {G : SemiEdgeGraph V D} {d : D} :
    G.IsSemiEdge (G.mate d) ↔ G.IsSemiEdge d := by
  rw [isSemiEdge_iff, G.mate_mate, isSemiEdge_iff, eq_comm]

theorem IsSemiEdge.mate {G : SemiEdgeGraph V D} {d : D} (h : G.IsSemiEdge d) :
    G.IsSemiEdge (G.mate d) := isSemiEdge_mate.mpr h

/-- Loop darts are preserved by `mate`. -/
theorem isLoopDart_mate {G : SemiEdgeGraph V D} {d : D} :
    G.IsLoopDart (G.mate d) ↔ G.IsLoopDart d := by
  rw [isLoopDart_iff, G.mate_mate, isLoopDart_iff, ne_comm, eq_comm (a := G.inc d)]

theorem IsLoopDart.mate {G : SemiEdgeGraph V D} {d : D} (h : G.IsLoopDart d) :
    G.IsLoopDart (G.mate d) := isLoopDart_mate.mpr h

/-- Ordinary darts are preserved by `mate`. -/
theorem isOrdinaryDart_mate {G : SemiEdgeGraph V D} {d : D} :
    G.IsOrdinaryDart (G.mate d) ↔ G.IsOrdinaryDart d := by
  rw [isOrdinaryDart_iff, G.mate_mate, isOrdinaryDart_iff, ne_comm]

theorem IsOrdinaryDart.mate {G : SemiEdgeGraph V D} {d : D} (h : G.IsOrdinaryDart d) :
    G.IsOrdinaryDart (G.mate d) := isOrdinaryDart_mate.mpr h

theorem IsSemiEdge.not_isLoopDart {G : SemiEdgeGraph V D} {d : D} (h : G.IsSemiEdge d) :
    ¬ G.IsLoopDart d := fun hl ↦ hl.1 h

theorem IsSemiEdge.not_isOrdinaryDart {G : SemiEdgeGraph V D} {d : D} (h : G.IsSemiEdge d) :
    ¬ G.IsOrdinaryDart d := fun ho ↦ ho.mate_ne h

theorem IsLoopDart.not_isSemiEdge {G : SemiEdgeGraph V D} {d : D} (h : G.IsLoopDart d) :
    ¬ G.IsSemiEdge d := h.1

theorem IsLoopDart.not_isOrdinaryDart {G : SemiEdgeGraph V D} {d : D} (h : G.IsLoopDart d) :
    ¬ G.IsOrdinaryDart d := fun ho ↦ ho h.2

theorem IsOrdinaryDart.not_isSemiEdge {G : SemiEdgeGraph V D} {d : D} (h : G.IsOrdinaryDart d) :
    ¬ G.IsSemiEdge d := h.mate_ne

theorem IsOrdinaryDart.not_isLoopDart {G : SemiEdgeGraph V D} {d : D} (h : G.IsOrdinaryDart d) :
    ¬ G.IsLoopDart d := fun hl ↦ h hl.2

/-- Exact dart trichotomy: every dart in a generalized graph is a semi-edge, a loop dart, or an
ordinary dart. -/
theorem isSemiEdge_or_isLoopDart_or_isOrdinaryDart (G : SemiEdgeGraph V D) (d : D) :
    G.IsSemiEdge d ∨ G.IsLoopDart d ∨ G.IsOrdinaryDart d := by
  by_cases hinc : G.inc (G.mate d) = G.inc d
  · by_cases hm : G.mate d = d <;> [exact Or.inl hm; exact Or.inr (Or.inl ⟨hm, hinc⟩)]
  · exact Or.inr (Or.inr hinc)

/-- `G.NoSemiEdges` states that no dart of `G` is a semi-edge. -/
@[expose] def NoSemiEdges (G : SemiEdgeGraph V D) : Prop := ∀ d : D, ¬ G.IsSemiEdge d

theorem noSemiEdges_def (G : SemiEdgeGraph V D) : G.NoSemiEdges = ∀ d : D, ¬ G.IsSemiEdge d := rfl

@[grind =] theorem noSemiEdges_iff {G : SemiEdgeGraph V D} :
    G.NoSemiEdges ↔ ∀ d : D, ¬ G.IsSemiEdge d := Iff.rfl

/-- `G.Loopless` states that no dart of `G` is a loop dart. -/
@[expose] def Loopless (G : SemiEdgeGraph V D) : Prop := ∀ d : D, ¬ G.IsLoopDart d

theorem loopless_def (G : SemiEdgeGraph V D) : G.Loopless = ∀ d : D, ¬ G.IsLoopDart d := rfl

@[grind =] theorem loopless_iff {G : SemiEdgeGraph V D} :
    G.Loopless ↔ ∀ d : D, ¬ G.IsLoopDart d := Iff.rfl

/-- In a loopless generalized graph without semi-edges, every dart is ordinary. -/
theorem isOrdinaryDart_of_noSemiEdges_of_loopless {G : SemiEdgeGraph V D}
    (hNS : G.NoSemiEdges) (hL : G.Loopless) (d : D) : G.IsOrdinaryDart d :=
  (G.isSemiEdge_or_isLoopDart_or_isOrdinaryDart d).elim (fun hs ↦ absurd hs (hNS d))
    (fun h ↦ h.elim (fun hl ↦ absurd hl (hL d)) id)

/-- `G.NoParallelEdges` states that at most one ordinary dart connects any ordered vertex pair. -/
@[expose] def NoParallelEdges (G : SemiEdgeGraph V D) : Prop :=
  ∀ ⦃d₁ d₂ : D⦄, G.IsOrdinaryDart d₁ → G.IsOrdinaryDart d₂ →
    G.inc d₁ = G.inc d₂ → G.inc (G.mate d₁) = G.inc (G.mate d₂) → d₁ = d₂

theorem noParallelEdges_def (G : SemiEdgeGraph V D) :
    G.NoParallelEdges = ∀ ⦃d₁ d₂ : D⦄, G.IsOrdinaryDart d₁ → G.IsOrdinaryDart d₂ →
      G.inc d₁ = G.inc d₂ → G.inc (G.mate d₁) = G.inc (G.mate d₂) → d₁ = d₂ := rfl

/-- A generalized graph `G` is simple if it has no semi-edges, no loop darts, and no parallel
ordinary edges. -/
@[expose] def IsSimple (G : SemiEdgeGraph V D) : Prop :=
  G.NoSemiEdges ∧ G.Loopless ∧ G.NoParallelEdges

theorem isSimple_def (G : SemiEdgeGraph V D) :
    G.IsSimple = (G.NoSemiEdges ∧ G.Loopless ∧ G.NoParallelEdges) := rfl

@[grind =] theorem isSimple_iff {G : SemiEdgeGraph V D} :
    G.IsSimple ↔ G.NoSemiEdges ∧ G.Loopless ∧ G.NoParallelEdges := Iff.rfl

theorem IsSimple.noSemiEdges {G : SemiEdgeGraph V D} (h : G.IsSimple) : G.NoSemiEdges := h.1

theorem IsSimple.loopless {G : SemiEdgeGraph V D} (h : G.IsSimple) : G.Loopless := h.2.1

theorem IsSimple.noParallelEdges {G : SemiEdgeGraph V D} (h : G.IsSimple) : G.NoParallelEdges :=
  h.2.2

theorem IsSimple.isOrdinaryDart {G : SemiEdgeGraph V D} (h : G.IsSimple) (d : D) :
    G.IsOrdinaryDart d :=
  isOrdinaryDart_of_noSemiEdges_of_loopless h.noSemiEdges h.loopless d

theorem IsSimple.eq_of_inc_eq {G : SemiEdgeGraph V D} (h : G.IsSimple) {d₁ d₂ : D}
    (h₁ : G.inc d₁ = G.inc d₂) (h₂ : G.inc (G.mate d₁) = G.inc (G.mate d₂)) : d₁ = d₂ :=
  h.noParallelEdges (h.isOrdinaryDart d₁) (h.isOrdinaryDart d₂) h₁ h₂

/-- A generalized graph is simple if and only if it has no semi-edges, no loops, and every dart is
uniquely determined by its source and mate endpoints. -/
theorem isSimple_iff_forall_inc_eq {G : SemiEdgeGraph V D} :
    G.IsSimple ↔ G.NoSemiEdges ∧ G.Loopless ∧
      ∀ ⦃d₁ d₂ : D⦄, G.inc d₁ = G.inc d₂ → G.inc (G.mate d₁) = G.inc (G.mate d₂) → d₁ = d₂ :=
  ⟨fun h ↦ ⟨h.noSemiEdges, h.loopless, fun _ _ ↦ h.eq_of_inc_eq⟩,
    fun ⟨hNS, hL, hinj⟩ ↦ ⟨hNS, hL, fun _ _ _ _ h₁ h₂ ↦ hinj h₁ h₂⟩⟩

end Classification

/-! ### 4. Bridges to `SimpleGraph` and `TauCeti.SerreGraph` -/

section Bridges

variable {V : Type u} {D : Type v}

/-- The generalized graph associated to a `SimpleGraph V`, with dart type `H.Dart`, incidence
`d ↦ d.fst`, and pairing `SimpleGraph.Dart.symm`. -/
@[expose] def ofSimpleGraph (H : SimpleGraph V) : SemiEdgeGraph V H.Dart where
  inc d := d.fst
  mate :=
    { toFun := SimpleGraph.Dart.symm
      invFun := SimpleGraph.Dart.symm
      left_inv := SimpleGraph.Dart.symm_symm
      right_inv := SimpleGraph.Dart.symm_symm }
  mate_involutive := SimpleGraph.Dart.symm_involutive

@[simp, grind =] theorem ofSimpleGraph_inc (H : SimpleGraph V) (d : H.Dart) :
    (ofSimpleGraph H).inc d = d.fst := rfl

@[simp, grind =] theorem ofSimpleGraph_mate (H : SimpleGraph V) (d : H.Dart) :
    (ofSimpleGraph H).mate d = d.symm := rfl

/-- The generalized graph constructed from any `SimpleGraph` is simple. -/
theorem isSimple_ofSimpleGraph (H : SimpleGraph V) : (ofSimpleGraph H).IsSimple := by
  rw [isSimple_iff_forall_inc_eq]
  exact ⟨fun d hd ↦ d.symm_ne hd, fun d hd ↦ d.snd_ne_fst hd.2,
    fun _ _ h₁ h₂ ↦ SimpleGraph.Dart.ext _ _ (Prod.ext h₁ h₂)⟩

/-- Canonical equivalence between the dart neighborhood of `v` in `ofSimpleGraph H` and the vertex
neighborhood `H.neighborSet v`. -/
@[expose] def dartSetOfSimpleGraphEquivNeighborSet (H : SimpleGraph V) (v : V) :
    (ofSimpleGraph H).dartSet v ≃ H.neighborSet v where
  toFun := fun ⟨d, hd⟩ ↦ ⟨d.snd, hd ▸ d.adj⟩
  invFun w := ⟨H.dartOfNeighborSet v w, rfl⟩
  left_inv := fun ⟨_, hd⟩ ↦ Subtype.ext <| SimpleGraph.Dart.ext _ _ (Prod.ext hd.symm rfl)
  right_inv _ := rfl

@[simp] theorem eDegree_ofSimpleGraph (H : SimpleGraph V) (v : V) :
    (ofSimpleGraph H).eDegree v = (H.neighborSet v).encard := by
  rw [eDegree_def, Set.encard, Set.encard]
  exact ENat.card_congr (dartSetOfSimpleGraphEquivNeighborSet H v)

@[simp] theorem degree_ofSimpleGraph (H : SimpleGraph V) (v : V) [Fintype (H.neighborSet v)] :
    (ofSimpleGraph H).degree v = H.degree v := by
  rw [degree_def, Set.ncard_def, ← eDegree_def, eDegree_ofSimpleGraph, H.encard_neighborSet,
    ENat.toNat_natCast]

/-- For a locally finite simple graph `H`, `ofSimpleGraph H` is `d`-regular if and only if `H` is
`d`-regular. -/
theorem isRegularOfDegree_ofSimpleGraph_iff (H : SimpleGraph V) [H.LocallyFinite] (d : ℕ) :
    (ofSimpleGraph H).IsRegularOfDegree d ↔ H.IsRegularOfDegree d := by
  simp only [isRegularOfDegree_iff, SimpleGraph.IsRegularOfDegree]
  refine forall_congr' fun v ↦ ?_
  rw [← eDegree_def, eDegree_ofSimpleGraph, H.encard_neighborSet, Nat.cast_inj]

/-- The underlying `SimpleGraph V` of a generalized graph `G`, joining distinct vertices `u ≠ v`
whenever some dart has source `u` and mate incident to `v`. -/
@[expose] def toSimpleGraph (G : SemiEdgeGraph V D) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ d : D, G.inc d = u ∧ G.inc (G.mate d) = v
  symm := ⟨fun _ _ ⟨hne, d, hu, hv⟩ ↦ ⟨hne.symm, G.mate d, hv, by rw [G.mate_mate, hu]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

@[grind =] theorem toSimpleGraph_adj {G : SemiEdgeGraph V D} {u v : V} :
    G.toSimpleGraph.Adj u v ↔ u ≠ v ∧ ∃ d : D, G.inc d = u ∧ G.inc (G.mate d) = v := Iff.rfl

@[simp] theorem toSimpleGraph_ofSimpleGraph (H : SimpleGraph V) :
    (ofSimpleGraph H).toSimpleGraph = H := by
  ext u v
  exact ⟨fun ⟨_, d, hu, hv⟩ ↦ hu ▸ hv ▸ d.adj, fun hadj ↦ ⟨hadj.ne, ⟨(u, v), hadj⟩, rfl, rfl⟩⟩

/-- When `G` is simple, adjacency in `G.toSimpleGraph` omits the redundant `u ≠ v` guard. -/
theorem IsSimple.toSimpleGraph_adj {G : SemiEdgeGraph V D} (hS : G.IsSimple) {u v : V} :
    G.toSimpleGraph.Adj u v ↔ ∃ d : D, G.inc d = u ∧ G.inc (G.mate d) = v := by
  rw [SemiEdgeGraph.toSimpleGraph_adj]
  exact ⟨fun h ↦ h.2, fun ⟨d, hu, hv⟩ ↦ ⟨hu ▸ hv ▸ (hS.isOrdinaryDart d).symm, d, hu, hv⟩⟩

/-- When `G` is simple, `G.dartSet v` is in bijection with `G.toSimpleGraph.neighborSet v` via
`d ↦ G.inc (G.mate d)`. -/
noncomputable def IsSimple.dartSetEquivNeighborSet {G : SemiEdgeGraph V D}
    (hS : G.IsSimple) (v : V) : G.dartSet v ≃ G.toSimpleGraph.neighborSet v :=
  Equiv.ofBijective
    (fun d ↦ ⟨G.inc (G.mate d.1), (hS.toSimpleGraph_adj).mpr ⟨d.1, d.2, rfl⟩⟩)
    ⟨fun d₁ d₂ heq ↦ Subtype.ext <|
        hS.eq_of_inc_eq (d₁.2.trans d₂.2.symm) (congrArg Subtype.val heq),
      fun ⟨_, hw⟩ ↦ let ⟨d, hdv, hdw⟩ := (hS.toSimpleGraph_adj).mp hw
        ⟨⟨d, hdv⟩, Subtype.ext hdw⟩⟩

theorem IsSimple.encard_neighborSet_toSimpleGraph {G : SemiEdgeGraph V D}
    (hS : G.IsSimple) (v : V) : (G.toSimpleGraph.neighborSet v).encard = G.eDegree v := by
  rw [eDegree_def, Set.encard, Set.encard]
  exact ENat.card_congr (hS.dartSetEquivNeighborSet v).symm

/-- For a simple generalized graph `G` whose underlying simple graph is locally finite,
`G.toSimpleGraph` is `d`-regular if and only if `G` is `d`-regular. -/
theorem IsSimple.isRegularOfDegree_toSimpleGraph_iff {G : SemiEdgeGraph V D}
    (hS : G.IsSimple) [G.toSimpleGraph.LocallyFinite] {d : ℕ} :
    G.toSimpleGraph.IsRegularOfDegree d ↔ G.IsRegularOfDegree d := by
  simp only [SimpleGraph.IsRegularOfDegree, isRegularOfDegree_iff]
  refine forall_congr' fun v ↦ ?_
  rw [← Nat.cast_inj (R := ℕ∞), ← G.toSimpleGraph.encard_neighborSet v,
    hS.encard_neighborSet_toSimpleGraph v, eDegree_def]

/-- View a semi-edge-free generalized graph as a `TauCeti.SerreGraph`. -/
@[expose] def toSerreGraph (G : SemiEdgeGraph V D) (h : G.NoSemiEdges) :
    TauCeti.SerreGraph.{u, v} where
  V := V
  E := D
  src := G.inc
  rev := G.mate
  rev_rev := G.mate_mate
  rev_ne := h

@[simp] theorem toSerreGraph_src (G : SemiEdgeGraph V D) (h : G.NoSemiEdges) (d : D) :
    (G.toSerreGraph h).src d = G.inc d := rfl

@[simp] theorem toSerreGraph_rev (G : SemiEdgeGraph V D) (h : G.NoSemiEdges) (d : D) :
    (G.toSerreGraph h).rev d = G.mate d := rfl

@[simp] theorem toSerreGraph_tgt (G : SemiEdgeGraph V D) (h : G.NoSemiEdges) (d : D) :
    (G.toSerreGraph h).tgt d = G.inc (G.mate d) :=
  (TauCeti.SerreGraph.tgt_def (G.toSerreGraph h) d).trans rfl

/-- View a `TauCeti.SerreGraph` as a generalized graph without semi-edges. -/
@[expose] def ofSerreGraph (Γ : TauCeti.SerreGraph.{u, v}) : SemiEdgeGraph Γ.V Γ.E where
  inc := Γ.src
  mate := { toFun := Γ.rev, invFun := Γ.rev, left_inv := Γ.rev_rev, right_inv := Γ.rev_rev }
  mate_involutive := Γ.rev_rev

@[simp, grind =] theorem ofSerreGraph_inc (Γ : TauCeti.SerreGraph.{u, v}) (e : Γ.E) :
    (ofSerreGraph Γ).inc e = Γ.src e := rfl

@[simp, grind =] theorem ofSerreGraph_mate (Γ : TauCeti.SerreGraph.{u, v}) (e : Γ.E) :
    (ofSerreGraph Γ).mate e = Γ.rev e := rfl

/-- Every generalized graph arising from a `TauCeti.SerreGraph` has no semi-edges. -/
theorem noSemiEdges_ofSerreGraph (Γ : TauCeti.SerreGraph.{u, v}) :
    (ofSerreGraph Γ).NoSemiEdges := Γ.rev_ne

@[simp] theorem toSerreGraph_ofSerreGraph (Γ : TauCeti.SerreGraph.{u, v}) :
    (ofSerreGraph Γ).toSerreGraph (noSemiEdges_ofSerreGraph Γ) = Γ := by cases Γ; rfl

@[simp] theorem ofSerreGraph_toSerreGraph (G : SemiEdgeGraph V D) (h : G.NoSemiEdges) :
    ofSerreGraph (G.toSerreGraph h) = G := by ext <;> rfl

end Bridges

/-! ### 5. Categorical / tensor product -/

section TensorProd

variable {V₁ : Type u₁} {D₁ : Type v₁} {V₂ : Type u₂} {D₂ : Type v₂}

/-- The tensor (categorical) product $G \times H$ of two generalized graphs, with vertex type
`V₁ × V₂`, dart type `D₁ × D₂`, coordinatewise incidence, and coordinatewise dart involution. -/
@[expose] def tensorProd (G : SemiEdgeGraph V₁ D₁) (H : SemiEdgeGraph V₂ D₂) :
    SemiEdgeGraph (V₁ × V₂) (D₁ × D₂) where
  inc p := (G.inc p.1, H.inc p.2)
  mate := G.mate.prodCongr H.mate
  mate_involutive p := Prod.ext (G.mate_mate p.1) (H.mate_mate p.2)

@[simp, grind =] theorem tensorProd_inc (G : SemiEdgeGraph V₁ D₁) (H : SemiEdgeGraph V₂ D₂)
    (p : D₁ × D₂) : (G.tensorProd H).inc p = (G.inc p.1, H.inc p.2) := rfl

@[simp, grind =] theorem tensorProd_mate (G : SemiEdgeGraph V₁ D₁) (H : SemiEdgeGraph V₂ D₂)
    (p : D₁ × D₂) : (G.tensorProd H).mate p = (G.mate p.1, H.mate p.2) := rfl

@[simp] theorem dartSet_tensorProd (G : SemiEdgeGraph V₁ D₁) (H : SemiEdgeGraph V₂ D₂)
    (u : V₁) (v : V₂) : (G.tensorProd H).dartSet (u, v) = G.dartSet u ×ˢ H.dartSet v := by
  ext ⟨d₁, d₂⟩; simp [Prod.ext_iff]

@[simp] theorem eDegree_tensorProd (G : SemiEdgeGraph V₁ D₁) (H : SemiEdgeGraph V₂ D₂)
    (u : V₁) (v : V₂) : (G.tensorProd H).eDegree (u, v) = G.eDegree u * H.eDegree v := by
  rw [eDegree_def, dartSet_tensorProd, Set.encard_prod, eDegree_def, eDegree_def]

@[simp] theorem degree_tensorProd (G : SemiEdgeGraph V₁ D₁) (H : SemiEdgeGraph V₂ D₂)
    (u : V₁) (v : V₂) : (G.tensorProd H).degree (u, v) = G.degree u * H.degree v := by
  rw [degree_def, dartSet_tensorProd, Set.ncard_prod, degree_def, degree_def]

/-- The tensor product of a `d₁`-regular graph and a `d₂`-regular graph is `(d₁ * d₂)`-regular. -/
theorem isRegularOfDegree_tensorProd {G : SemiEdgeGraph V₁ D₁} {H : SemiEdgeGraph V₂ D₂}
    {d₁ d₂ : ℕ} (hG : G.IsRegularOfDegree d₁) (hH : H.IsRegularOfDegree d₂) :
    (G.tensorProd H).IsRegularOfDegree (d₁ * d₂) := by
  rintro ⟨u, v⟩
  rw [dartSet_tensorProd, Set.encard_prod, hG u, hH v, Nat.cast_mul]

theorem isSemiEdge_tensorProd_iff {G : SemiEdgeGraph V₁ D₁} {H : SemiEdgeGraph V₂ D₂}
    {p : D₁ × D₂} : (G.tensorProd H).IsSemiEdge p ↔ G.IsSemiEdge p.1 ∧ H.IsSemiEdge p.2 := by
  simp [Prod.ext_iff]

/-- If `G` has no semi-edges, then `G.tensorProd H` has no semi-edges. -/
theorem noSemiEdges_tensorProd_left {G : SemiEdgeGraph V₁ D₁} {H : SemiEdgeGraph V₂ D₂}
    (hG : G.NoSemiEdges) : (G.tensorProd H).NoSemiEdges :=
  fun p hp ↦ hG p.1 (isSemiEdge_tensorProd_iff.mp hp).1

/-- If `H` has no semi-edges, then `G.tensorProd H` has no semi-edges. -/
theorem noSemiEdges_tensorProd_right {G : SemiEdgeGraph V₁ D₁} {H : SemiEdgeGraph V₂ D₂}
    (hH : H.NoSemiEdges) : (G.tensorProd H).NoSemiEdges :=
  fun p hp ↦ hH p.2 (isSemiEdge_tensorProd_iff.mp hp).2

/-- If `G` has neither semi-edges nor loops, then `G.tensorProd H` is loopless for every `H`. -/
theorem loopless_tensorProd_left {G : SemiEdgeGraph V₁ D₁} {H : SemiEdgeGraph V₂ D₂}
    (hG₁ : G.NoSemiEdges) (hG₂ : G.Loopless) : (G.tensorProd H).Loopless :=
  fun p hp ↦ isOrdinaryDart_of_noSemiEdges_of_loopless hG₁ hG₂ p.1 (congrArg Prod.fst hp.2)

/-- If `H` has neither semi-edges nor loops, then `G.tensorProd H` is loopless for every `G`. -/
theorem loopless_tensorProd_right {G : SemiEdgeGraph V₁ D₁} {H : SemiEdgeGraph V₂ D₂}
    (hH₁ : H.NoSemiEdges) (hH₂ : H.Loopless) : (G.tensorProd H).Loopless :=
  fun p hp ↦ isOrdinaryDart_of_noSemiEdges_of_loopless hH₁ hH₂ p.2 (congrArg Prod.snd hp.2)

/-- If both `G` and `H` are loopless, then `G.tensorProd H` is loopless. -/
theorem loopless_tensorProd {G : SemiEdgeGraph V₁ D₁} {H : SemiEdgeGraph V₂ D₂}
    (hG : G.Loopless) (hH : H.Loopless) : (G.tensorProd H).Loopless := by
  rintro ⟨d₁, d₂⟩ ⟨hne, hinc⟩
  exact hne (Prod.ext
    (by_contra fun hn₁ ↦ hG d₁ ⟨hn₁, congrArg Prod.fst hinc⟩)
    (by_contra fun hn₂ ↦ hH d₂ ⟨hn₂, congrArg Prod.snd hinc⟩))

/-- The tensor product of two simple generalized graphs is simple. -/
theorem isSimple_tensorProd {G : SemiEdgeGraph V₁ D₁} {H : SemiEdgeGraph V₂ D₂}
    (hG : G.IsSimple) (hH : H.IsSimple) : (G.tensorProd H).IsSimple := by
  rw [isSimple_iff_forall_inc_eq]
  refine ⟨noSemiEdges_tensorProd_left hG.noSemiEdges,
    loopless_tensorProd hG.loopless hH.loopless, ?_⟩
  rintro ⟨d₁, d₂⟩ ⟨d₁', d₂'⟩ hsrc htgt
  exact Prod.ext
    (hG.eq_of_inc_eq (congrArg Prod.fst hsrc) (congrArg Prod.fst htgt))
    (hH.eq_of_inc_eq (congrArg Prod.snd hsrc) (congrArg Prod.snd htgt))

end TensorProd

/-! ### 6. Dart restriction, deletion, and $(a, b)$-factorizations -/

section Factorizations

variable {V : Type u} {D : Type v}

/-- A dart subset `S : Set D` is mate-closed if `d ∈ S` implies `G.mate d ∈ S`. -/
@[expose] def IsMateClosed (G : SemiEdgeGraph V D) (S : Set D) : Prop :=
  ∀ ⦃d : D⦄, d ∈ S → G.mate d ∈ S

theorem isMateClosed_def (G : SemiEdgeGraph V D) (S : Set D) :
    G.IsMateClosed S = ∀ ⦃d : D⦄, d ∈ S → G.mate d ∈ S := rfl

theorem IsMateClosed.mem_mate_iff {G : SemiEdgeGraph V D} {S : Set D}
    (hS : G.IsMateClosed S) {d : D} : G.mate d ∈ S ↔ d ∈ S :=
  ⟨fun h ↦ G.mate_mate d ▸ hS h, fun h ↦ hS h⟩

/-- The complement of a mate-closed dart set is mate-closed. -/
theorem IsMateClosed.compl {G : SemiEdgeGraph V D} {S : Set D} (hS : G.IsMateClosed S) :
    G.IsMateClosed Sᶜ := fun d hd hmd ↦ hd (G.mate_mate d ▸ hS hmd)

@[simp] theorem isMateClosed_empty (G : SemiEdgeGraph V D) : G.IsMateClosed ∅ :=
  fun _ hd ↦ False.elim hd

@[simp] theorem isMateClosed_univ (G : SemiEdgeGraph V D) : G.IsMateClosed Set.univ :=
  fun _ _ ↦ trivial

/-- Spanning subgraph obtained by restricting `G` to a mate-closed dart set `S`. -/
@[expose] def restrictDarts (G : SemiEdgeGraph V D) (S : Set D) (hS : G.IsMateClosed S) :
    SemiEdgeGraph V S where
  inc d := G.inc d.1
  mate :=
    { toFun := fun d ↦ ⟨G.mate d.1, hS d.2⟩
      invFun := fun d ↦ ⟨G.mate d.1, hS d.2⟩
      left_inv := fun d ↦ Subtype.ext (G.mate_mate d.1)
      right_inv := fun d ↦ Subtype.ext (G.mate_mate d.1) }
  mate_involutive d := Subtype.ext (G.mate_mate d.1)

@[simp, grind =] theorem restrictDarts_inc (G : SemiEdgeGraph V D) (S : Set D)
    (hS : G.IsMateClosed S) (d : S) : (G.restrictDarts S hS).inc d = G.inc d.1 := rfl

@[simp, grind =] theorem restrictDarts_mate_coe (G : SemiEdgeGraph V D) (S : Set D)
    (hS : G.IsMateClosed S) (d : S) : ((G.restrictDarts S hS).mate d : D) = G.mate d.1 := rfl

theorem isSemiEdge_restrictDarts_iff {G : SemiEdgeGraph V D} {S : Set D}
    {hS : G.IsMateClosed S} {d : S} :
    (G.restrictDarts S hS).IsSemiEdge d ↔ G.IsSemiEdge d.1 := by simp [Subtype.ext_iff]

theorem isLoopDart_restrictDarts_iff {G : SemiEdgeGraph V D} {S : Set D}
    {hS : G.IsMateClosed S} {d : S} :
    (G.restrictDarts S hS).IsLoopDart d ↔ G.IsLoopDart d.1 := by
  simp [isLoopDart_iff, Subtype.ext_iff]

theorem isOrdinaryDart_restrictDarts_iff {G : SemiEdgeGraph V D} {S : Set D}
    {hS : G.IsMateClosed S} {d : S} :
    (G.restrictDarts S hS).IsOrdinaryDart d ↔ G.IsOrdinaryDart d.1 := Iff.rfl

theorem NoSemiEdges.restrictDarts {G : SemiEdgeGraph V D} (hG : G.NoSemiEdges)
    {S : Set D} (hS : G.IsMateClosed S) : (G.restrictDarts S hS).NoSemiEdges :=
  fun d hd ↦ hG d.1 (isSemiEdge_restrictDarts_iff.mp hd)

theorem Loopless.restrictDarts {G : SemiEdgeGraph V D} (hG : G.Loopless)
    {S : Set D} (hS : G.IsMateClosed S) : (G.restrictDarts S hS).Loopless :=
  fun d hd ↦ hG d.1 (isLoopDart_restrictDarts_iff.mp hd)

/-- Equivalence identifying `(G.restrictDarts S hS).dartSet v` with `G.dartSet v ∩ S`. -/
@[expose] def dartSetRestrictDartsEquiv (G : SemiEdgeGraph V D) (S : Set D) (hS : G.IsMateClosed S)
    (v : V) : (G.restrictDarts S hS).dartSet v ≃ ↑(G.dartSet v ∩ S) where
  toFun d := ⟨d.1.1, d.2, d.1.2⟩
  invFun d := ⟨⟨d.1, d.2.2⟩, d.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem eDegree_restrictDarts (G : SemiEdgeGraph V D) (S : Set D) (hS : G.IsMateClosed S)
    (v : V) : (G.restrictDarts S hS).eDegree v = (G.dartSet v ∩ S).encard := by
  rw [eDegree_def, Set.encard, Set.encard]
  exact ENat.card_congr (G.dartSetRestrictDartsEquiv S hS v)

@[simp] theorem degree_restrictDarts (G : SemiEdgeGraph V D) (S : Set D) (hS : G.IsMateClosed S)
    (v : V) : (G.restrictDarts S hS).degree v = (G.dartSet v ∩ S).ncard := by
  rw [degree_def, Set.ncard_def, ← eDegree_def, eDegree_restrictDarts, ← Set.ncard_def]

/-- Spanning subgraph `G - S` obtained by deleting a mate-closed dart set `S`. -/
@[expose] def deleteDarts (G : SemiEdgeGraph V D) (S : Set D) (hS : G.IsMateClosed S) :
    SemiEdgeGraph V ↥Sᶜ := G.restrictDarts Sᶜ hS.compl

@[simp, grind =] theorem deleteDarts_inc (G : SemiEdgeGraph V D) (S : Set D)
    (hS : G.IsMateClosed S) (d : ↥Sᶜ) : (G.deleteDarts S hS).inc d = G.inc d.1 := rfl

@[simp, grind =] theorem deleteDarts_mate_coe (G : SemiEdgeGraph V D) (S : Set D)
    (hS : G.IsMateClosed S) (d : ↥Sᶜ) : ((G.deleteDarts S hS).mate d : D) = G.mate d.1 := rfl

theorem isSemiEdge_deleteDarts_iff {G : SemiEdgeGraph V D} {S : Set D}
    {hS : G.IsMateClosed S} {d : ↥Sᶜ} :
    (G.deleteDarts S hS).IsSemiEdge d ↔ G.IsSemiEdge d.1 := isSemiEdge_restrictDarts_iff

@[simp] theorem eDegree_deleteDarts (G : SemiEdgeGraph V D) (S : Set D) (hS : G.IsMateClosed S)
    (v : V) : (G.deleteDarts S hS).eDegree v = (G.dartSet v \ S).encard :=
  G.eDegree_restrictDarts Sᶜ hS.compl v

@[simp] theorem degree_deleteDarts (G : SemiEdgeGraph V D) (S : Set D) (hS : G.IsMateClosed S)
    (v : V) : (G.deleteDarts S hS).degree v = (G.dartSet v \ S).ncard :=
  G.degree_restrictDarts Sᶜ hS.compl v

/-- Deleting a mate-closed dart set containing every semi-edge eliminates all semi-edges. -/
theorem noSemiEdges_deleteDarts_of_subset {G : SemiEdgeGraph V D} {F : Set D}
    (hF : G.IsMateClosed F) (hsub : ∀ d : D, G.IsSemiEdge d → d ∈ F) :
    (G.deleteDarts F hF).NoSemiEdges :=
  fun d hd ↦ d.2 (hsub d.1 (isSemiEdge_deleteDarts_iff.mp hd))

/-- A dart subset `F` is a `1`-factor of `G` if `F` is mate-closed and meets each vertex dart
neighborhood in a unique dart. -/
@[expose] def IsOneFactor (G : SemiEdgeGraph V D) (F : Set D) : Prop :=
  G.IsMateClosed F ∧ ∀ v : V, ∃! d : D, d ∈ F ∧ G.inc d = v

theorem isOneFactor_def (G : SemiEdgeGraph V D) (F : Set D) :
    G.IsOneFactor F = (G.IsMateClosed F ∧ ∀ v : V, ∃! d : D, d ∈ F ∧ G.inc d = v) := rfl

@[grind =] theorem isOneFactor_iff {G : SemiEdgeGraph V D} {F : Set D} :
    G.IsOneFactor F ↔ G.IsMateClosed F ∧ ∀ v : V, ∃! d : D, d ∈ F ∧ G.inc d = v := Iff.rfl

theorem IsOneFactor.isMateClosed {G : SemiEdgeGraph V D} {F : Set D} (hF : G.IsOneFactor F) :
    G.IsMateClosed F := hF.1

/-- The unique dart of a `1`-factor `F` incident to `v`. -/
noncomputable def IsOneFactor.dartAt {G : SemiEdgeGraph V D} {F : Set D}
    (hF : G.IsOneFactor F) (v : V) : D := (hF.2 v).choose

@[simp] theorem IsOneFactor.dartAt_mem {G : SemiEdgeGraph V D} {F : Set D}
    (hF : G.IsOneFactor F) (v : V) : hF.dartAt v ∈ F := (hF.2 v).choose_spec.1.1

@[simp, grind =] theorem IsOneFactor.dartAt_inc {G : SemiEdgeGraph V D} {F : Set D}
    (hF : G.IsOneFactor F) (v : V) : G.inc (hF.dartAt v) = v := (hF.2 v).choose_spec.1.2

theorem IsOneFactor.dartAt_unique {G : SemiEdgeGraph V D} {F : Set D}
    (hF : G.IsOneFactor F) {v : V} {d : D} (hdF : d ∈ F) (hdv : G.inc d = v) :
    d = hF.dartAt v := (hF.2 v).choose_spec.2 d ⟨hdF, hdv⟩

@[simp] theorem IsOneFactor.dartAt_inc_eq_self {G : SemiEdgeGraph V D} {F : Set D}
    (hF : G.IsOneFactor F) {d : D} (hdF : d ∈ F) : hF.dartAt (G.inc d) = d :=
  (hF.dartAt_unique hdF rfl).symm

/-- For a `1`-factor `F`, the mate of `hF.dartAt v` is the unique `F`-dart at its target vertex. -/
theorem IsOneFactor.mate_dartAt {G : SemiEdgeGraph V D} {F : Set D}
    (hF : G.IsOneFactor F) (v : V) :
    G.mate (hF.dartAt v) = hF.dartAt (G.inc (G.mate (hF.dartAt v))) :=
  (hF.dartAt_inc_eq_self (hF.isMateClosed (hF.dartAt_mem v))).symm

theorem IsOneFactor.dartSet_inter_eq_singleton {G : SemiEdgeGraph V D} {F : Set D}
    (hF : G.IsOneFactor F) (v : V) : G.dartSet v ∩ F = {hF.dartAt v} := by
  ext d
  simp only [Set.mem_inter_iff, mem_dartSet, Set.mem_singleton_iff]
  exact ⟨fun ⟨hdv, hdF⟩ ↦ hF.dartAt_unique hdF hdv, fun h ↦ h ▸ ⟨hF.dartAt_inc v, hF.dartAt_mem v⟩⟩

theorem IsOneFactor.encard_dartSet_inter {G : SemiEdgeGraph V D} {F : Set D}
    (hF : G.IsOneFactor F) (v : V) : (G.dartSet v ∩ F).encard = 1 := by
  rw [hF.dartSet_inter_eq_singleton v, Set.encard_singleton]

/-- The involutive vertex permutation induced by a `1`-factor `F`, sending `v` to the vertex
incident to `G.mate (hF.dartAt v)`. -/
noncomputable def IsOneFactor.vertPerm {G : SemiEdgeGraph V D} {F : Set D}
    (hF : G.IsOneFactor F) : Equiv.Perm V where
  toFun v := G.inc (G.mate (hF.dartAt v))
  invFun v := G.inc (G.mate (hF.dartAt v))
  left_inv v := by dsimp only; rw [← hF.mate_dartAt v, G.mate_mate, hF.dartAt_inc]
  right_inv v := by dsimp only; rw [← hF.mate_dartAt v, G.mate_mate, hF.dartAt_inc]

theorem IsOneFactor.vertPerm_apply {G : SemiEdgeGraph V D} {F : Set D}
    (hF : G.IsOneFactor F) (v : V) : hF.vertPerm v = G.inc (G.mate (hF.dartAt v)) := by
  simp [IsOneFactor.vertPerm]

@[simp] theorem IsOneFactor.dartAt_vertPerm {G : SemiEdgeGraph V D} {F : Set D}
    (hF : G.IsOneFactor F) (v : V) : hF.dartAt (hF.vertPerm v) = G.mate (hF.dartAt v) :=
  (hF.mate_dartAt v).symm

/-- The vertex permutation induced by a `1`-factor is involutive. -/
theorem IsOneFactor.vertPerm_involutive {G : SemiEdgeGraph V D} {F : Set D}
    (hF : G.IsOneFactor F) : Function.Involutive hF.vertPerm := hF.vertPerm.left_inv

@[simp, grind =] theorem IsOneFactor.vertPerm_vertPerm {G : SemiEdgeGraph V D} {F : Set D}
    (hF : G.IsOneFactor F) (v : V) : hF.vertPerm (hF.vertPerm v) = v := hF.vertPerm_involutive v

@[simp] theorem IsOneFactor.vertPerm_symm {G : SemiEdgeGraph V D} {F : Set D}
    (hF : G.IsOneFactor F) : hF.vertPerm.symm = hF.vertPerm := Equiv.ext fun _ ↦ rfl

/-- Fixed points of the vertex involution of a `1`-factor correspond exactly to semi-edges in that
`1`-factor. -/
theorem IsOneFactor.vertPerm_apply_eq_self_iff_isSemiEdge {G : SemiEdgeGraph V D} {F : Set D}
    (hF : G.IsOneFactor F) (v : V) : hF.vertPerm v = v ↔ G.IsSemiEdge (hF.dartAt v) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hd := congrArg hF.dartAt h
    rw [hF.dartAt_vertPerm v] at hd
    exact hd
  · rw [hF.vertPerm_apply, isSemiEdge_iff.mp h, hF.dartAt_inc]

/-- Deleting a `1`-factor from a `(d + 1)`-regular generalized graph produces a `d`-regular
generalized graph. -/
theorem isRegularOfDegree_deleteDarts_of_isOneFactor {G : SemiEdgeGraph V D} {F : Set D} {d : ℕ}
    (hG : G.IsRegularOfDegree (d + 1)) (hF : G.IsOneFactor F) :
    (G.deleteDarts F hF.isMateClosed).IsRegularOfDegree d := by
  intro v
  rw [← eDegree_def, eDegree_deleteDarts]
  have hsum : (G.dartSet v \ F).encard + 1 = (d : ℕ∞) + 1 :=
    calc
      (G.dartSet v \ F).encard + 1
        = (G.dartSet v \ F).encard + (G.dartSet v ∩ F).encard := by rw [hF.encard_dartSet_inter v]
      _ = (G.dartSet v).encard := Set.encard_sdiff_add_encard_inter (G.dartSet v) F
      _ = (d : ℕ∞) + 1 := by rw [hG v, Nat.cast_add, Nat.cast_one]
  exact (ENat.addLECancellable_of_ne_top ENat.one_ne_top).inj_left.mp hsum

/-- A dart subset `C` is a cycle `2`-factor (without semi-edges) of `G` if `C` is mate-closed,
contains no semi-edges, and meets every vertex dart neighborhood in `2` darts. -/
@[expose] def IsCycleTwoFactor (G : SemiEdgeGraph V D) (C : Set D) : Prop :=
  G.IsMateClosed C ∧ (∀ d ∈ C, ¬ G.IsSemiEdge d) ∧ ∀ v : V, (G.dartSet v ∩ C).encard = 2

theorem isCycleTwoFactor_def (G : SemiEdgeGraph V D) (C : Set D) :
    G.IsCycleTwoFactor C =
      (G.IsMateClosed C ∧ (∀ d ∈ C, ¬ G.IsSemiEdge d) ∧ ∀ v : V, (G.dartSet v ∩ C).encard = 2) :=
  rfl

@[grind =] theorem isCycleTwoFactor_iff {G : SemiEdgeGraph V D} {C : Set D} :
    G.IsCycleTwoFactor C ↔
      G.IsMateClosed C ∧ (∀ d ∈ C, ¬ G.IsSemiEdge d) ∧ ∀ v : V, (G.dartSet v ∩ C).encard = 2 :=
  Iff.rfl

theorem IsCycleTwoFactor.isMateClosed {G : SemiEdgeGraph V D} {C : Set D}
    (hC : G.IsCycleTwoFactor C) : G.IsMateClosed C := hC.1

theorem IsCycleTwoFactor.not_isSemiEdge {G : SemiEdgeGraph V D} {C : Set D}
    (hC : G.IsCycleTwoFactor C) {d : D} (hd : d ∈ C) : ¬ G.IsSemiEdge d := hC.2.1 d hd

theorem IsCycleTwoFactor.encard_dartSet_inter {G : SemiEdgeGraph V D} {C : Set D}
    (hC : G.IsCycleTwoFactor C) (v : V) : (G.dartSet v ∩ C).encard = 2 := hC.2.2 v

/-- `G.HasABFactorization a b` states that the darts of `G` partition into `a` pairwise disjoint
`1`-factors and `b` pairwise disjoint cycle `2`-factors without semi-edges. -/
@[expose] def HasABFactorization (G : SemiEdgeGraph V D) (a b : ℕ) : Prop :=
  ∃ (F : Fin a → Set D) (C : Fin b → Set D),
    (∀ i, G.IsOneFactor (F i)) ∧ (∀ j, G.IsCycleTwoFactor (C j)) ∧
    Pairwise (Disjoint on F) ∧ Pairwise (Disjoint on C) ∧
    (∀ i j, Disjoint (F i) (C j)) ∧ (⋃ i, F i) ∪ (⋃ j, C j) = Set.univ

theorem hasABFactorization_def (G : SemiEdgeGraph V D) (a b : ℕ) :
    G.HasABFactorization a b =
      ∃ (F : Fin a → Set D) (C : Fin b → Set D),
        (∀ i, G.IsOneFactor (F i)) ∧ (∀ j, G.IsCycleTwoFactor (C j)) ∧
        Pairwise (Disjoint on F) ∧ Pairwise (Disjoint on C) ∧
        (∀ i j, Disjoint (F i) (C j)) ∧ (⋃ i, F i) ∪ (⋃ j, C j) = Set.univ := rfl

@[grind =] theorem hasABFactorization_iff {G : SemiEdgeGraph V D} {a b : ℕ} :
    G.HasABFactorization a b ↔
      ∃ (F : Fin a → Set D) (C : Fin b → Set D),
        (∀ i, G.IsOneFactor (F i)) ∧ (∀ j, G.IsCycleTwoFactor (C j)) ∧
        Pairwise (Disjoint on F) ∧ Pairwise (Disjoint on C) ∧
        (∀ i j, Disjoint (F i) (C j)) ∧ (⋃ i, F i) ∪ (⋃ j, C j) = Set.univ := Iff.rfl

/-- Every generalized graph admitting an `(a, b)`-factorization is `(a + 2 * b)`-regular. -/
theorem HasABFactorization.isRegularOfDegree {G : SemiEdgeGraph V D} {a b : ℕ}
    (h : G.HasABFactorization a b) : G.IsRegularOfDegree (a + 2 * b) := by
  obtain ⟨F, C, hF, hC, hdF, hdC, hdFC, huniv⟩ := h
  intro v
  have hpart : G.dartSet v = (⋃ i, G.dartSet v ∩ F i) ∪ (⋃ j, G.dartSet v ∩ C j) := by
    rw [← Set.inter_iUnion, ← Set.inter_iUnion, ← Set.inter_union_distrib_left, huniv,
      Set.inter_univ]
  have hdisjFC : Disjoint (⋃ i, G.dartSet v ∩ F i) (⋃ j, G.dartSet v ∩ C j) :=
    Set.disjoint_iUnion_left.mpr fun i ↦ Set.disjoint_iUnion_right.mpr fun j ↦
      (hdFC i j).mono Set.inter_subset_right Set.inter_subset_right
  have hpF : Pairwise (Disjoint on fun i ↦ G.dartSet v ∩ F i) :=
    fun _ _ hne ↦ (hdF hne).mono Set.inter_subset_right Set.inter_subset_right
  have hpC : Pairwise (Disjoint on fun j ↦ G.dartSet v ∩ C j) :=
    fun _ _ hne ↦ (hdC hne).mono Set.inter_subset_right Set.inter_subset_right
  rw [hpart, Set.encard_union_eq hdisjFC, Set.encard_iUnion_of_finite hpF,
    Set.encard_iUnion_of_finite hpC]
  simp [(hF _).encard_dartSet_inter v, (hC _).encard_dartSet_inter v, finsum_eq_sum_of_fintype,
    Nat.cast_add, Nat.cast_mul, mul_comm (b : ℕ∞) 2]

end Factorizations

/-! ### 7. Concrete benchmark witnesses: dipoles and bouquets -/

section Witnesses

/-- The `d`-regular dipole graph on `Fin 2`, with `d` parallel ordinary edges joining `0` and `1`
and dart type `Fin 2 × Fin d`. -/
@[expose] def dipole (d : ℕ) : SemiEdgeGraph (Fin 2) (Fin 2 × Fin d) where
  inc p := p.1
  mate :=
    { toFun := fun p ↦ (1 - p.1, p.2)
      invFun := fun p ↦ (1 - p.1, p.2)
      left_inv := by rintro ⟨⟨_ | ⟨_ | _⟩, _⟩, _⟩ <;> first | rfl | omega
      right_inv := by rintro ⟨⟨_ | ⟨_ | _⟩, _⟩, _⟩ <;> first | rfl | omega }
  mate_involutive := by rintro ⟨⟨_ | ⟨_ | _⟩, _⟩, _⟩ <;> first | rfl | omega

@[simp, grind =] theorem dipole_inc (d : ℕ) (p : Fin 2 × Fin d) : (dipole d).inc p = p.1 := rfl

@[simp, grind =] theorem dipole_mate (d : ℕ) (p : Fin 2 × Fin d) :
    (dipole d).mate p = (1 - p.1, p.2) := rfl

/-- The dipole `dipole d` is `d`-regular. -/
theorem isRegularOfDegree_dipole (d : ℕ) : (dipole d).IsRegularOfDegree d := by
  intro v
  have hset : (dipole d).dartSet v = ({v} : Set (Fin 2)) ×ˢ (Set.univ : Set (Fin d)) := by
    ext ⟨u, i⟩; simp [eq_comm]
  rw [hset, Set.encard_prod, Set.encard_singleton, one_mul, Set.encard_univ,
    ENat.card_eq_coe_fintype_card, Fintype.card_fin]

/-- The dipole `dipole d` has no semi-edges. -/
theorem noSemiEdges_dipole (d : ℕ) : (dipole d).NoSemiEdges := by
  rintro ⟨⟨_ | ⟨_ | _⟩, _⟩, _⟩ h <;> [simp at h; simp at h; omega]

/-- The dipole `dipole d` is loopless. -/
theorem loopless_dipole (d : ℕ) : (dipole d).Loopless := by
  rintro ⟨⟨_ | ⟨_ | _⟩, _⟩, _⟩ ⟨_, hinc⟩ <;> [simp at hinc; simp at hinc; omega]

/-- The `1`-regular dipole `dipole 1` ($K_2$) is simple. -/
theorem isSimple_dipole_one : (dipole 1).IsSimple :=
  isSimple_iff_forall_inc_eq.mpr ⟨noSemiEdges_dipole 1, loopless_dipole 1,
    fun _ _ h₁ _ ↦ Prod.ext h₁ (Subsingleton.elim _ _)⟩

/-- The dipole `dipole d` decomposes into `d` pairwise disjoint `1`-factors (`(d, 0)`-factorizable).
-/
theorem hasABFactorization_dipole_zero (d : ℕ) : (dipole d).HasABFactorization d 0 := by
  refine ⟨fun i ↦ (Set.univ : Set (Fin 2)) ×ˢ ({i} : Set (Fin d)), Fin.elim0,
    fun i ↦ ⟨fun _ hp ↦ ⟨trivial, hp.2⟩,
      fun v ↦ ⟨(v, i), ⟨⟨trivial, rfl⟩, rfl⟩, fun ⟨_, _⟩ ⟨⟨_, hi⟩, hv⟩ ↦ Prod.ext hv hi⟩⟩,
    fun j ↦ j.elim0, ?_, fun j ↦ j.elim0, fun _ j ↦ j.elim0, by ext ⟨_, _⟩; simp⟩
  intro _ _ hne
  rw [Function.onFun_apply, Set.disjoint_left]
  exact fun _ h₁ h₂ ↦ hne (h₁.2.symm.trans h₂.2)

/-- For `d ≥ 2`, `dipole d` has parallel ordinary edges. -/
theorem not_noParallelEdges_dipole {d : ℕ} (hd : 2 ≤ d) : ¬ (dipole d).NoParallelEdges := by
  intro hpar
  let d₀ : Fin 2 × Fin d := (0, ⟨0, by omega⟩)
  let d₁ : Fin 2 × Fin d := (0, ⟨1, by omega⟩)
  have ho := isOrdinaryDart_of_noSemiEdges_of_loopless (noSemiEdges_dipole d) (loopless_dipole d)
  have h01 : (0 : ℕ) = 1 := congrArg (fun p ↦ p.2.val) (hpar (ho d₀) (ho d₁) rfl rfl)
  omega

/-- The single-vertex bouquet graph with `loops` loops (`2 * loops` paired loop darts) and `semis`
semi-edges. -/
@[expose] def bouquet (loops semis : ℕ) : SemiEdgeGraph Unit (Fin loops × Bool ⊕ Fin semis) where
  inc _ := ()
  mate :=
    { toFun := Sum.elim (fun p ↦ Sum.inl (p.1, !p.2)) Sum.inr
      invFun := Sum.elim (fun p ↦ Sum.inl (p.1, !p.2)) Sum.inr
      left_inv := by rintro (⟨_, _⟩ | _) <;> simp
      right_inv := by rintro (⟨_, _⟩ | _) <;> simp }
  mate_involutive := by rintro (⟨_, _⟩ | _) <;> simp

@[simp, grind =] theorem bouquet_inc (loops semis : ℕ) (d : Fin loops × Bool ⊕ Fin semis) :
    (bouquet loops semis).inc d = () := rfl

@[simp, grind =] theorem bouquet_mate_inl (loops semis : ℕ) (p : Fin loops × Bool) :
    (bouquet loops semis).mate (Sum.inl p) = Sum.inl (p.1, !p.2) := rfl

@[simp, grind =] theorem bouquet_mate_inr (loops semis : ℕ) (i : Fin semis) :
    (bouquet loops semis).mate (Sum.inr i) = Sum.inr i := rfl

theorem isSemiEdge_bouquet_inl (loops semis : ℕ) (p : Fin loops × Bool) :
    ¬ (bouquet loops semis).IsSemiEdge (Sum.inl p) := by rcases p with ⟨_, _ | _⟩ <;> simp

theorem isSemiEdge_bouquet_inr (loops semis : ℕ) (i : Fin semis) :
    (bouquet loops semis).IsSemiEdge (Sum.inr i) := rfl

theorem isLoopDart_bouquet_inl (loops semis : ℕ) (p : Fin loops × Bool) :
    (bouquet loops semis).IsLoopDart (Sum.inl p) := by
  rcases p with ⟨_, _ | _⟩ <;> simp [isLoopDart_iff]

theorem isLoopDart_bouquet_inr (loops semis : ℕ) (i : Fin semis) :
    ¬ (bouquet loops semis).IsLoopDart (Sum.inr i) := by simp [isLoopDart_iff]

/-- A bouquet with `0` semi-edges has no semi-edges. -/
theorem noSemiEdges_bouquet_zero (b : ℕ) : (bouquet b 0).NoSemiEdges :=
  Sum.rec (isSemiEdge_bouquet_inl b 0) fun i ↦ i.elim0

/-- The bouquet `bouquet b a` with `b` loops and `a` semi-edges is `(a + 2 * b)`-regular. -/
theorem isRegularOfDegree_bouquet (b a : ℕ) : (bouquet b a).IsRegularOfDegree (a + 2 * b) := by
  intro ⟨⟩
  have huniv : (bouquet b a).dartSet () = Set.univ := Set.ext fun _ ↦ by simp
  rw [huniv, Set.encard_univ, ENat.card_eq_coe_fintype_card]
  norm_cast; simp [Fintype.card_sum, Fintype.card_prod]; omega

/-- The bouquet `bouquet b a` with `b` loops and `a` semi-edges admits an `(a, b)`-factorization. -/
theorem hasABFactorization_bouquet (b a : ℕ) : (bouquet b a).HasABFactorization a b := by
  let F : Fin a → Set (Fin b × Bool ⊕ Fin a) := fun i ↦ {Sum.inr i}
  let C : Fin b → Set (Fin b × Bool ⊕ Fin a) := fun j ↦ {Sum.inl (j, false), Sum.inl (j, true)}
  refine ⟨F, C, fun i ↦ ⟨by rintro _ rfl; rfl, fun ⟨⟩ ↦ ⟨Sum.inr i, ⟨rfl, rfl⟩, fun _ hd ↦ hd.1⟩⟩,
    fun j ↦ ⟨by rintro _ (rfl | rfl) <;> [exact Or.inr rfl; exact Or.inl rfl],
      by rintro _ (rfl | rfl) <;> simp, fun ⟨⟩ ↦ ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [Set.inter_eq_self_of_subset_right fun _ _ ↦ rfl]
    exact Set.encard_pair (by simp)
  · intro _ _ hne; rw [Function.onFun_apply, Set.disjoint_singleton]; simp [hne]
  · intro _ _ hne; rw [Function.onFun_apply, Set.disjoint_left]
    rintro _ (rfl | rfl) (h | h) <;> simp [hne] at h
  · intro _ _; rw [Set.disjoint_singleton_left]; rintro (h | h) <;> cases h
  · ext (⟨j, _ | _⟩ | i)
    · exact ⟨fun _ ↦ trivial, fun _ ↦ Or.inr (Set.mem_iUnion.mpr ⟨j, Or.inl rfl⟩)⟩
    · exact ⟨fun _ ↦ trivial, fun _ ↦ Or.inr (Set.mem_iUnion.mpr ⟨j, Or.inr rfl⟩)⟩
    · exact ⟨fun _ ↦ trivial, fun _ ↦ Or.inl (Set.mem_iUnion.mpr ⟨i, rfl⟩)⟩

end Witnesses

end SemiEdgeGraph

end PaperLib
