module

public import PaperLib.Combinatorics.SimpleGraph.LocalLimit.MarkedRootedGraph
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Doubly-Rooted Combinatorial Balls and Truncated Discrepancies

Develops the common combinatorial and metric infrastructure for closed balls around two
distinguished vertices (`SimpleGraph.biBallSet`), edge-set pushforwards along graph isomorphisms
(`SimpleGraph.isoMapEdge`), induced-subgraph edge inclusions (`SimpleGraph.induceEdge`,
`SimpleGraph.liftSubEdge`), doubly-rooted ball isomorphisms (`SimpleGraph.BiRootedBallIso`), and
the truncated radius-`k` vertex-edge mark discrepancy (`SimpleGraph.biBallDiscrepancy`), together
with its pseudometric inequalities, Kőnig ball-tower gluing lemma, and geometric discrepancy-series
bounds under standard Lean axioms.

## Main declarations

* `SimpleGraph.biBallSet`, `SimpleGraph.biBallSet_def`, `SimpleGraph.mem_biBallSet_iff`,
  `SimpleGraph.biBallSet_self`, `SimpleGraph.biBallSet_comm`, `SimpleGraph.finite_biBallSet`,
  `SimpleGraph.biBallSet_mono`, `SimpleGraph.metricBall_subset_biBallSet_left`,
  `SimpleGraph.metricBall_subset_biBallSet_right`.
* `SimpleGraph.isoMapEdge`, `SimpleGraph.isoMapEdge_def`, `SimpleGraph.isoMapEdge_coe`,
  `SimpleGraph.isoMapEdge_mk`, `SimpleGraph.isoMapEdge_id`, `SimpleGraph.isoMapEdge_trans`,
  `SimpleGraph.isoMapEdge_apply_symm`, `SimpleGraph.forall_isoMapEdge_eq_iff`,
  `SimpleGraph.induceEdge`, `SimpleGraph.induceEdge_def`, `SimpleGraph.induceEdge_coe`,
  `SimpleGraph.induceEdge_mk`, `SimpleGraph.liftSubEdge`, `SimpleGraph.liftSubEdge_def`,
  `SimpleGraph.liftSubEdge_coe`, `SimpleGraph.induceEdge_liftSubEdge`,
  `SimpleGraph.edist_induce_le_iff_mem_metricBall`.
* `SimpleGraph.BiRootedBallIso`, `SimpleGraph.BiRootedBallIso.symm`,
  `SimpleGraph.BiRootedBallIso.trans`, `SimpleGraph.BiRootedBallIso.swap`,
  `SimpleGraph.finite_biRootedBallIso`, `SimpleGraph.restrictBiRootedBallIso`,
  `SimpleGraph.isoInduceBiBall`.
* `SimpleGraph.biBallDiscrepancy`, `SimpleGraph.biBallDiscrepancy_def`,
  `SimpleGraph.biBallDiscrepancy_nonneg`, `SimpleGraph.biBallDiscrepancy_le_one`,
  `SimpleGraph.biBallDiscrepancy_mono`, `SimpleGraph.biBallDiscrepancy_self`,
  `SimpleGraph.biBallDiscrepancy_symm`, `SimpleGraph.biBallDiscrepancy_swap_le`,
  `SimpleGraph.biBallDiscrepancy_triangle`, `SimpleGraph.biBallDiscrepancy_congr`,
  `SimpleGraph.biBallDiscrepancy_of_isEmpty`, `SimpleGraph.biBallDiscrepancy_lt_iff`,
  `SimpleGraph.eq_of_tsum_biBallDiscrepancy_eq_zero`,
  `SimpleGraph.exists_delta_biBallDiscrepancy_mapMarks_lt`,
  `SimpleGraph.summable_discrepancy_series`, `SimpleGraph.dist_le_of_discrepancy_series_le`.
-/

public section

universe u u' v v₁ v₂ w w' z

namespace SimpleGraph

/-! ### 1. Doubly-Rooted Balls and Edge Pushforwards -/

section BiBallGeometry

/-- Closed combinatorial ball of radius `k` around roots `(o₁, o₂)` in `G`:
`G.metricBall o₁ k ∪ G.metricBall o₂ k`. -/
def biBallSet {V : Type v} (G : SimpleGraph V) (o₁ o₂ : V) (k : ℕ) : Set V :=
  G.metricBall o₁ k ∪ G.metricBall o₂ k

/-- Definitional unfolding of `SimpleGraph.biBallSet`. -/
theorem biBallSet_def {V : Type v} (G : SimpleGraph V) (o₁ o₂ : V) (k : ℕ) :
    G.biBallSet o₁ o₂ k = G.metricBall o₁ k ∪ G.metricBall o₂ k := by rfl

/-- Membership characterization of `SimpleGraph.biBallSet`. -/
@[simp, grind =]
theorem mem_biBallSet_iff {V : Type v} {G : SimpleGraph V} {o₁ o₂ u : V} {k : ℕ} :
    u ∈ G.biBallSet o₁ o₂ k ↔ u ∈ G.metricBall o₁ k ∨ u ∈ G.metricBall o₂ k := Iff.rfl

/-- When both roots coincide, `biBallSet` reduces to `metricBall`. -/
@[simp]
theorem biBallSet_self {V : Type v} (G : SimpleGraph V) (o : V) (k : ℕ) :
    G.biBallSet o o k = G.metricBall o k := Set.union_self _

/-- Symmetry of `biBallSet` in its two root vertices. -/
theorem biBallSet_comm {V : Type v} (G : SimpleGraph V) (o₁ o₂ : V) (k : ℕ) :
    G.biBallSet o₁ o₂ k = G.biBallSet o₂ o₁ k := Set.union_comm _ _

/-- Every doubly-rooted ball in a locally finite simple graph is finite. -/
theorem finite_biBallSet {V : Type v} (G : SimpleGraph V) [G.LocallyFinite]
    (o₁ o₂ : V) (k : ℕ) : (G.biBallSet o₁ o₂ k).Finite :=
  (G.finite_metricBall o₁ k).union (G.finite_metricBall o₂ k)

/-- Doubly-rooted combinatorial balls are monotone in the radius `k`. -/
theorem biBallSet_mono {V : Type v} {G : SimpleGraph V} {o₁ o₂ : V} {k n : ℕ}
    (hkn : k ≤ n) : G.biBallSet o₁ o₂ k ⊆ G.biBallSet o₁ o₂ n :=
  Set.union_subset_union (G.metricBall_mono hkn) (G.metricBall_mono hkn)

/-- Inclusion of the first root's closed `k`-ball into `biBallSet`. -/
theorem metricBall_subset_biBallSet_left {V : Type v} (G : SimpleGraph V) (o₁ o₂ : V) (k : ℕ) :
    G.metricBall o₁ k ⊆ G.biBallSet o₁ o₂ k := Set.subset_union_left

/-- Inclusion of the second root's closed `k`-ball into `biBallSet`. -/
theorem metricBall_subset_biBallSet_right {V : Type v} (G : SimpleGraph V) (o₁ o₂ : V) (k : ℕ) :
    G.metricBall o₂ k ⊆ G.biBallSet o₁ o₂ k := Set.subset_union_right

/-- Pushforward of an undirected edge `e : G₁.edgeSet` along a graph isomorphism
`φ : G₁ ≃g G₂`. -/
def isoMapEdge {V₁ : Type v₁} {V₂ : Type v₂} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (φ : G₁ ≃g G₂) (e : G₁.edgeSet) : G₂.edgeSet :=
  ⟨e.1.map φ, by
    obtain ⟨ev, he⟩ := e; induction ev using Sym2.ind with
    | _ u w => exact G₂.mem_edgeSet.mpr (φ.map_rel_iff'.mpr (G₁.mem_edgeSet.mp he))⟩

/-- Definitional unfolding of `SimpleGraph.isoMapEdge`. -/
theorem isoMapEdge_def {V₁ : Type v₁} {V₂ : Type v₂} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (φ : G₁ ≃g G₂) (e : G₁.edgeSet) :
    isoMapEdge φ e = ⟨e.1.map φ, by
      obtain ⟨ev, he⟩ := e; induction ev using Sym2.ind with
      | _ u w => exact G₂.mem_edgeSet.mpr (φ.map_rel_iff'.mpr (G₁.mem_edgeSet.mp he))⟩ := by rfl

/-- Underlying unordered pair of `isoMapEdge φ e`. -/
@[simp]
theorem isoMapEdge_coe {V₁ : Type v₁} {V₂ : Type v₂} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (φ : G₁ ≃g G₂) (e : G₁.edgeSet) : (isoMapEdge φ e).1 = e.1.map φ := by rfl

/-- Action of `isoMapEdge φ` on an explicit edge `⟨s(u, v), h⟩`. -/
@[simp]
theorem isoMapEdge_mk {V₁ : Type v₁} {V₂ : Type v₂} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (φ : G₁ ≃g G₂) (u v : V₁) (h : G₁.Adj u v) :
    isoMapEdge φ ⟨s(u, v), h⟩ = ⟨s(φ u, φ v), φ.map_rel_iff.mpr h⟩ := by rfl

/-- The identity graph isomorphism acts trivially on `G.edgeSet`. -/
@[simp]
theorem isoMapEdge_id {V : Type v} {G : SimpleGraph V} (e : G.edgeSet) :
    isoMapEdge (Iso.refl : G ≃g G) e = e := Subtype.ext (congrFun Sym2.map_id e.1)

/-- Functoriality of `isoMapEdge` under composition of graph isomorphisms. -/
theorem isoMapEdge_trans {V₁ : Type v₁} {V₂ : Type v₂} {V₃ : Type z}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {G₃ : SimpleGraph V₃}
    (φ₁ : G₁ ≃g G₂) (φ₂ : G₂ ≃g G₃) (e : G₁.edgeSet) :
    isoMapEdge (φ₁.trans φ₂) e = isoMapEdge φ₂ (isoMapEdge φ₁ e) :=
  Subtype.ext (Sym2.map_map (g := φ₂) (f := φ₁) e.1).symm

/-- Cancellation of `isoMapEdge φ` and `isoMapEdge φ.symm`. -/
@[simp]
theorem isoMapEdge_apply_symm {V₁ : Type v₁} {V₂ : Type v₂}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (φ : G₁ ≃g G₂) (e : G₂.edgeSet) :
    isoMapEdge φ (isoMapEdge φ.symm e) = e := by
  rw [← isoMapEdge_trans, show φ.symm.trans φ = Iso.refl by ext; simp, isoMapEdge_id]

/-- Cancellation of `isoMapEdge φ.symm` and `isoMapEdge φ`. -/
@[simp]
theorem isoMapEdge_symm_apply {V₁ : Type v₁} {V₂ : Type v₂}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (φ : G₁ ≃g G₂) (e : G₁.edgeSet) :
    isoMapEdge φ.symm (isoMapEdge φ e) = e := by
  rw [← isoMapEdge_trans, show φ.trans φ.symm = Iso.refl by ext; simp, isoMapEdge_id]

/-- Equivalence between edge-mark preservation on `G₁.edgeSet` and pointwise preservation on
adjacent pairs `G₁.Adj u v`. -/
theorem forall_isoMapEdge_eq_iff {Y : Type w} {V₁ : Type v₁} {V₂ : Type v₂}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (φ : G₁ ≃g G₂)
    (y₁ : G₁.edgeSet → Y) (y₂ : G₂.edgeSet → Y) :
    (∀ e : G₁.edgeSet, y₂ (isoMapEdge φ e) = y₁ e) ↔
      ∀ u v (h : G₁.Adj u v), y₂ ⟨s(φ u, φ v), φ.map_rel_iff.mpr h⟩ = y₁ ⟨s(u, v), h⟩ :=
  ⟨fun he u v h ↦ by simpa [isoMapEdge] using he ⟨s(u, v), G₁.mem_edgeSet.mpr h⟩,
   fun huv ⟨ev, he⟩ ↦ by
     induction ev using Sym2.ind with | _ u v => simpa [isoMapEdge] using huv u v he⟩

/-- Canonical inclusion of an induced-subgraph edge into the ambient edge set `G.edgeSet`. -/
def induceEdge {V : Type v} {G : SimpleGraph V} {s : Set V}
    (e : (G.induce s).edgeSet) : G.edgeSet :=
  ⟨e.1.map Subtype.val, by
    obtain ⟨ev, he⟩ := e; induction ev using Sym2.ind with | _ u w => exact G.mem_edgeSet.mpr he⟩

/-- Definitional unfolding of `SimpleGraph.induceEdge`. -/
theorem induceEdge_def {V : Type v} {G : SimpleGraph V} {s : Set V}
    (e : (G.induce s).edgeSet) :
    induceEdge e = ⟨e.1.map Subtype.val, by
      obtain ⟨ev, he⟩ := e; induction ev using Sym2.ind with
      | _ u w => exact G.mem_edgeSet.mpr he⟩ := by rfl

/-- Underlying unordered pair of `induceEdge e`. -/
@[simp]
theorem induceEdge_coe {V : Type v} {G : SimpleGraph V} {s : Set V}
    (e : (G.induce s).edgeSet) : (induceEdge e).1 = e.1.map Subtype.val := by rfl

/-- Action of `induceEdge` on an explicit induced edge `⟨s(u, v), h⟩`. -/
@[simp]
theorem induceEdge_mk {V : Type v} {G : SimpleGraph V} {s : Set V}
    (u v : s) (h : (G.induce s).Adj u v) :
    induceEdge ⟨s(u, v), h⟩ = ⟨s(u.1, v.1), h⟩ := by rfl

/-- Inclusion of edges along a subset inclusion `s₁ ⊆ s₂` of induced subgraphs. -/
def liftSubEdge {V : Type v} {G : SimpleGraph V} {s₁ s₂ : Set V} (hsub : s₁ ⊆ s₂)
    (e : (G.induce s₁).edgeSet) : (G.induce s₂).edgeSet :=
  ⟨e.1.map fun u ↦ ⟨u.1, hsub u.2⟩, by
    obtain ⟨ev, he⟩ := e; induction ev using Sym2.ind with | _ a b => exact he⟩

/-- Definitional unfolding of `SimpleGraph.liftSubEdge`. -/
theorem liftSubEdge_def {V : Type v} {G : SimpleGraph V} {s₁ s₂ : Set V} (hsub : s₁ ⊆ s₂)
    (e : (G.induce s₁).edgeSet) :
    liftSubEdge hsub e = ⟨e.1.map fun u ↦ ⟨u.1, hsub u.2⟩, by
      obtain ⟨ev, he⟩ := e; induction ev using Sym2.ind with | _ a b => exact he⟩ := by rfl

/-- Underlying unordered pair of `liftSubEdge hsub e`. -/
@[simp]
theorem liftSubEdge_coe {V : Type v} {G : SimpleGraph V} {s₁ s₂ : Set V} (hsub : s₁ ⊆ s₂)
    (e : (G.induce s₁).edgeSet) :
    (liftSubEdge hsub e).1 = e.1.map fun u ↦ ⟨u.1, hsub u.2⟩ := by rfl

/-- Lifting an induced edge to a larger induced subgraph preserves its ambient edge in `G`. -/
@[simp]
theorem induceEdge_liftSubEdge {V : Type v} {G : SimpleGraph V} {s₁ s₂ : Set V} (hsub : s₁ ⊆ s₂)
    (e : (G.induce s₁).edgeSet) : induceEdge (liftSubEdge hsub e) = induceEdge e := by
  apply Subtype.ext; obtain ⟨ev, _⟩ := e; induction ev using Sym2.ind with | _ a b => rfl

/-- Whenever `s` contains `G.metricBall o k`, extended distance from `o` inside `G.induce s`
is at most `k` if and only if the vertex lies in `G.metricBall o k`. -/
theorem edist_induce_le_iff_mem_metricBall {V : Type v} {G : SimpleGraph V} {s : Set V}
    {o : V} {k : ℕ} (hsub : G.metricBall o k ⊆ s) (u : s) :
    (G.induce s).edist ⟨o, hsub (G.self_mem_metricBall o k)⟩ u ≤ k ↔ u.1 ∈ G.metricBall o k := by
  refine ⟨fun hu ↦ mem_metricBall_iff.mpr
    (((Embedding.induce (G := G) s).toHom.edist_le _ u).trans hu), fun hu ↦ ?_⟩
  obtain ⟨p, hp⟩ := mem_metricBall_iff_exists_walk.mp hu
  have hsup : ∀ z ∈ p.support, z ∈ s := fun z hz ↦ by
    classical exact hsub (mem_metricBall_iff_exists_walk.mpr
      ⟨p.takeUntil z hz, (p.length_takeUntil_le_length hz).trans hp⟩)
  have hlen : ∀ {a b : V} (r : G.Walk a b) (hr : ∀ z ∈ r.support, z ∈ s),
      (r.induce s hr).length = r.length := by
    intro a b r; induction r with
    | nil => intro _; rfl
    | cons _ _ ih => intro hr; exact congrArg (· + 1) (ih fun z hz ↦ hr z (.tail _ hz))
  exact (p.induce s hsup).edist_le.trans (by rw [hlen p hsup]; exact Nat.cast_le.mpr hp)

/-- Doubly-rooted graph isomorphism between the induced closed `k`-balls around `(o₁, v₁)` in
`G₁` and `(o₂, v₂)` in `G₂`. -/
abbrev BiRootedBallIso {V₁ : Type v₁} {V₂ : Type v₂}
    (G₁ : SimpleGraph V₁) (o₁ v₁ : V₁) (G₂ : SimpleGraph V₂) (o₂ v₂ : V₂) (k : ℕ) :=
  { φ : G₁.induce (G₁.biBallSet o₁ v₁ k) ≃g G₂.induce (G₂.biBallSet o₂ v₂ k) //
    φ ⟨o₁, mem_biBallSet_iff.mpr (Or.inl (G₁.self_mem_metricBall o₁ k))⟩ =
      ⟨o₂, mem_biBallSet_iff.mpr (Or.inl (G₂.self_mem_metricBall o₂ k))⟩ ∧
    φ ⟨v₁, mem_biBallSet_iff.mpr (Or.inr (G₁.self_mem_metricBall v₁ k))⟩ =
      ⟨v₂, mem_biBallSet_iff.mpr (Or.inr (G₂.self_mem_metricBall v₂ k))⟩ }

/-- Inverse of a doubly-rooted `k`-ball isomorphism. -/
def BiRootedBallIso.symm {V₁ : Type v₁} {V₂ : Type v₂} {G₁ : SimpleGraph V₁}
    {o₁ v₁ : V₁} {G₂ : SimpleGraph V₂} {o₂ v₂ : V₂} {k : ℕ}
    (φ : BiRootedBallIso G₁ o₁ v₁ G₂ o₂ v₂ k) : BiRootedBallIso G₂ o₂ v₂ G₁ o₁ v₁ k :=
  ⟨φ.1.symm, (RelIso.symm_apply_eq φ.1).mpr φ.2.1.symm,
    (RelIso.symm_apply_eq φ.1).mpr φ.2.2.symm⟩

/-- Composition of two doubly-rooted `k`-ball isomorphisms. -/
def BiRootedBallIso.trans {V₁ : Type v₁} {V₂ : Type v₂} {V₃ : Type z}
    {G₁ : SimpleGraph V₁} {o₁ v₁ : V₁} {G₂ : SimpleGraph V₂} {o₂ v₂ : V₂}
    {G₃ : SimpleGraph V₃} {o₃ v₃ : V₃} {k : ℕ}
    (φ₁ : BiRootedBallIso G₁ o₁ v₁ G₂ o₂ v₂ k) (φ₂ : BiRootedBallIso G₂ o₂ v₂ G₃ o₃ v₃ k) :
    BiRootedBallIso G₁ o₁ v₁ G₃ o₃ v₃ k :=
  ⟨φ₁.1.trans φ₂.1, by change φ₂.1 (φ₁.1 _) = _; rw [φ₁.2.1, φ₂.2.1],
    by change φ₂.1 (φ₁.1 _) = _; rw [φ₁.2.2, φ₂.2.2]⟩

/-- Swapping the order of the two distinguished roots in a doubly-rooted `k`-ball isomorphism. -/
def BiRootedBallIso.swap {V₁ : Type v₁} {V₂ : Type v₂} {G₁ : SimpleGraph V₁}
    {o₁ v₁ : V₁} {G₂ : SimpleGraph V₂} {o₂ v₂ : V₂} {k : ℕ}
    (φ : BiRootedBallIso G₁ o₁ v₁ G₂ o₂ v₂ k) : BiRootedBallIso G₁ v₁ o₁ G₂ v₂ o₂ k :=
  let s₁ : G₁.induce (G₁.biBallSet v₁ o₁ k) ≃g G₁.induce (G₁.biBallSet o₁ v₁ k) :=
    { toFun := fun u ↦ ⟨u.1, mem_biBallSet_iff.mpr (Or.symm (mem_biBallSet_iff.mp u.2))⟩,
      invFun := fun u ↦ ⟨u.1, mem_biBallSet_iff.mpr (Or.symm (mem_biBallSet_iff.mp u.2))⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
  let s₂ : G₂.induce (G₂.biBallSet o₂ v₂ k) ≃g G₂.induce (G₂.biBallSet v₂ o₂ k) :=
    { toFun := fun u ↦ ⟨u.1, mem_biBallSet_iff.mpr (Or.symm (mem_biBallSet_iff.mp u.2))⟩,
      invFun := fun u ↦ ⟨u.1, mem_biBallSet_iff.mpr (Or.symm (mem_biBallSet_iff.mp u.2))⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
  ⟨(s₁.trans φ.1).trans s₂,
    ⟨Subtype.ext (by change (φ.1 _).1 = v₂; exact congrArg Subtype.val φ.2.2),
     Subtype.ext (by change (φ.1 _).1 = o₂; exact congrArg Subtype.val φ.2.1)⟩⟩

/-- Between locally finite graphs, the set of doubly-rooted `k`-ball isomorphisms is finite. -/
theorem finite_biRootedBallIso {V₁ : Type v₁} {V₂ : Type v₂}
    (G₁ : SimpleGraph V₁) [G₁.LocallyFinite] (o₁ v₁ : V₁)
    (G₂ : SimpleGraph V₂) [G₂.LocallyFinite] (o₂ v₂ : V₂) (k : ℕ) :
    Finite (BiRootedBallIso G₁ o₁ v₁ G₂ o₂ v₂ k) := by
  have := (G₁.finite_biBallSet o₁ v₁ k).to_subtype
  have := (G₂.finite_biBallSet o₂ v₂ k).to_subtype
  exact Finite.of_injective (fun φ : BiRootedBallIso G₁ o₁ v₁ G₂ o₂ v₂ k ↦ (φ.1 : _ → _))
    fun _ _ h ↦ Subtype.ext (RelIso.ext fun u ↦ congrFun h u)

private lemma biBallMapMem {V₁ : Type v₁} {V₂ : Type v₂}
    {G₁ : SimpleGraph V₁} {o₁ v₁ : V₁} {G₂ : SimpleGraph V₂} {o₂ v₂ : V₂} {k n : ℕ}
    (hkn : k ≤ n) (ψ : BiRootedBallIso G₁ o₁ v₁ G₂ o₂ v₂ n) (u : G₁.biBallSet o₁ v₁ k) :
    (ψ.1 ⟨u.1, biBallSet_mono hkn u.2⟩).1 ∈ G₂.biBallSet o₂ v₂ k := by
  rcases u.2 with ha | hb
  · left
    have hd := (edist_induce_le_iff_mem_metricBall
      ((G₁.metricBall_mono hkn).trans Set.subset_union_left)
      ⟨u.1, biBallSet_mono hkn u.2⟩).mpr ha
    change (G₁.induce (G₁.biBallSet o₁ v₁ n)).edist
      ⟨o₁, Or.inl (G₁.self_mem_metricBall o₁ n)⟩ ⟨u.1, biBallSet_mono hkn u.2⟩ ≤ k at hd
    rw [← ψ.1.edist_eq, ψ.2.1] at hd
    exact (edist_induce_le_iff_mem_metricBall
      ((G₂.metricBall_mono hkn).trans Set.subset_union_left) _).mp hd
  · right
    have hd := (edist_induce_le_iff_mem_metricBall
      ((G₁.metricBall_mono hkn).trans Set.subset_union_right)
      ⟨u.1, biBallSet_mono hkn u.2⟩).mpr hb
    change (G₁.induce (G₁.biBallSet o₁ v₁ n)).edist
      ⟨v₁, Or.inr (G₁.self_mem_metricBall v₁ n)⟩ ⟨u.1, biBallSet_mono hkn u.2⟩ ≤ k at hd
    rw [← ψ.1.edist_eq, ψ.2.2] at hd
    exact (edist_induce_le_iff_mem_metricBall
      ((G₂.metricBall_mono hkn).trans Set.subset_union_right) _).mp hd

/-- Restricts a doubly-rooted `n`-ball isomorphism to radius `k ≤ n`. -/
def restrictBiRootedBallIso {V₁ : Type v₁} {V₂ : Type v₂}
    {G₁ : SimpleGraph V₁} {o₁ v₁ : V₁} {G₂ : SimpleGraph V₂} {o₂ v₂ : V₂} {k n : ℕ}
    (hkn : k ≤ n) (φ : BiRootedBallIso G₁ o₁ v₁ G₂ o₂ v₂ n) :
    BiRootedBallIso G₁ o₁ v₁ G₂ o₂ v₂ k :=
  ⟨{ toFun := fun u ↦ ⟨(φ.1 ⟨u.1, biBallSet_mono hkn u.2⟩).1, biBallMapMem hkn φ u⟩,
     invFun := fun w ↦ ⟨(φ.symm.1 ⟨w.1, biBallSet_mono hkn w.2⟩).1, biBallMapMem hkn φ.symm w⟩,
     left_inv := fun u ↦ Subtype.ext <| by
       change (φ.1.symm ⟨(φ.1 ⟨u.1, biBallSet_mono hkn u.2⟩).1, _⟩).1 = u.1
       rw [show (⟨(φ.1 ⟨u.1, biBallSet_mono hkn u.2⟩).1, _⟩ :
           G₂.biBallSet o₂ v₂ n) = φ.1 ⟨u.1, biBallSet_mono hkn u.2⟩ from Subtype.ext rfl,
         RelIso.symm_apply_apply],
     right_inv := fun w ↦ Subtype.ext <| by
       change (φ.1 ⟨(φ.symm.1 ⟨w.1, biBallSet_mono hkn w.2⟩).1, _⟩).1 = w.1
       rw [show (⟨(φ.symm.1 ⟨w.1, biBallSet_mono hkn w.2⟩).1, _⟩ :
           G₁.biBallSet o₁ v₁ n) = φ.1.symm ⟨w.1, biBallSet_mono hkn w.2⟩ from Subtype.ext rfl,
         RelIso.apply_symm_apply],
     map_rel_iff' := @fun u w ↦ φ.1.map_rel_iff' (a := ⟨u.1, biBallSet_mono hkn u.2⟩)
       (b := ⟨w.1, biBallSet_mono hkn w.2⟩) },
   ⟨Subtype.ext <| by change (φ.1 _).1 = _; exact congrArg Subtype.val φ.2.1,
    Subtype.ext <| by change (φ.1 _).1 = _; exact congrArg Subtype.val φ.2.2⟩⟩

/-- Restricts a global doubly-rooted graph isomorphism to induced closed `k`-balls. -/
def isoInduceBiBall {V₁ : Type v₁} {V₂ : Type v₂} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (φ : G₁ ≃g G₂) {o₁ v₁ : V₁} {o₂ v₂ : V₂} (ho : φ o₁ = o₂) (hv : φ v₁ = v₂) (k : ℕ) :
    BiRootedBallIso G₁ o₁ v₁ G₂ o₂ v₂ k :=
  ⟨{ toFun := fun u ↦ ⟨φ u.1, u.2.elim
       (fun h ↦ Or.inl (mem_metricBall_iff.mpr
         ((ho ▸ φ.edist_eq o₁ u.1) ▸ mem_metricBall_iff.mp h)))
       (fun h ↦ Or.inr (mem_metricBall_iff.mpr
         ((hv ▸ φ.edist_eq v₁ u.1) ▸ mem_metricBall_iff.mp h)))⟩,
     invFun := fun w ↦ ⟨φ.symm w.1, w.2.elim
       (fun h ↦ Or.inl (mem_metricBall_iff.mpr
         ((((RelIso.symm_apply_eq φ).mpr ho.symm) ▸ φ.symm.edist_eq o₂ w.1) ▸
           mem_metricBall_iff.mp h)))
       (fun h ↦ Or.inr (mem_metricBall_iff.mpr
         ((((RelIso.symm_apply_eq φ).mpr hv.symm) ▸ φ.symm.edist_eq v₂ w.1) ▸
           mem_metricBall_iff.mp h)))⟩,
     left_inv := fun u ↦ Subtype.ext (RelIso.symm_apply_apply φ u.1),
     right_inv := fun w ↦ Subtype.ext (RelIso.apply_symm_apply φ w.1),
     map_rel_iff' := φ.map_rel_iff' }, ⟨Subtype.ext ho, Subtype.ext hv⟩⟩

end BiBallGeometry

/-! ### 2. Truncated Vertex-Edge Ball Discrepancy and Series Bounds -/

section BiBallDiscrepancyEngine

private noncomputable def isoBiBallCost {X : Type u} {Y : Type w}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {V₁ : Type v₁} {V₂ : Type v₂}
    {G₁ : SimpleGraph V₁} {o₁ v₁ : V₁} {G₂ : SimpleGraph V₂} {o₂ v₂ : V₂}
    (x₁ : V₁ → X) (y₁ : G₁.edgeSet → Y) (x₂ : V₂ → X) (y₂ : G₂.edgeSet → Y) {k : ℕ}
    (φ : BiRootedBallIso G₁ o₁ v₁ G₂ o₂ v₂ k) : ℝ := by
  classical exact min 1 (max (⨆ u : G₁.biBallSet o₁ v₁ k, Dist.dist (x₁ u.1) (x₂ (φ.1 u).1))
    (if Nonempty (G₁.induce (G₁.biBallSet o₁ v₁ k)).edgeSet then
      ⨆ e : (G₁.induce (G₁.biBallSet o₁ v₁ k)).edgeSet,
        Dist.dist (y₁ (induceEdge e)) (y₂ (induceEdge (isoMapEdge φ.1 e))) else 0))

private lemma isoBiBallCost_nonneg {X : Type u} {Y : Type w}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {V₁ : Type v₁} {V₂ : Type v₂}
    {G₁ : SimpleGraph V₁} [G₁.LocallyFinite] {o₁ v₁ : V₁} {G₂ : SimpleGraph V₂} {o₂ v₂ : V₂}
    (x₁ : V₁ → X) (y₁ : G₁.edgeSet → Y) (x₂ : V₂ → X) (y₂ : G₂.edgeSet → Y) {k : ℕ}
    (φ : BiRootedBallIso G₁ o₁ v₁ G₂ o₂ v₂ k) : 0 ≤ isoBiBallCost x₁ y₁ x₂ y₂ φ := by
  classical have := (G₁.finite_biBallSet o₁ v₁ k).to_subtype
  exact le_min zero_le_one (le_max_of_le_left
    (le_ciSup_of_le (Set.finite_range _).bddAbove ⟨o₁, Or.inl (G₁.self_mem_metricBall _ _)⟩
      dist_nonneg))

private lemma isoBiBallCost_le_iff {X : Type u} {Y : Type w}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {V₁ : Type v₁} {V₂ : Type v₂}
    {G₁ : SimpleGraph V₁} [G₁.LocallyFinite] {o₁ v₁ : V₁} {G₂ : SimpleGraph V₂} {o₂ v₂ : V₂}
    (x₁ : V₁ → X) (y₁ : G₁.edgeSet → Y) (x₂ : V₂ → X) (y₂ : G₂.edgeSet → Y) {k : ℕ}
    (φ : BiRootedBallIso G₁ o₁ v₁ G₂ o₂ v₂ k) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    isoBiBallCost x₁ y₁ x₂ y₂ φ ≤ c ↔
      (∀ u : G₁.biBallSet o₁ v₁ k, Dist.dist (x₁ u.1) (x₂ (φ.1 u).1) ≤ c) ∧
      ∀ e : (G₁.induce (G₁.biBallSet o₁ v₁ k)).edgeSet,
        Dist.dist (y₁ (induceEdge e)) (y₂ (induceEdge (isoMapEdge φ.1 e))) ≤ c := by
  classical have := (G₁.finite_biBallSet o₁ v₁ k).to_subtype
  have : Nonempty (G₁.biBallSet o₁ v₁ k) := ⟨⟨o₁, Or.inl (G₁.self_mem_metricBall _ _)⟩⟩
  simp only [isoBiBallCost, min_le_iff, not_le.mpr hc1, false_or, max_le_iff,
    ciSup_le_iff (Set.finite_range _).bddAbove]
  refine and_congr Iff.rfl ?_; split_ifs with hne
  · have : Nonempty (G₁.induce (G₁.biBallSet o₁ v₁ k)).edgeSet := hne
    have : Finite (G₁.induce (G₁.biBallSet o₁ v₁ k)).edgeSet := Subtype.finite
    exact ciSup_le_iff (Set.finite_range _).bddAbove
  · exact ⟨fun _ e ↦ (hne ⟨e⟩).elim, fun _ ↦ hc0⟩

private lemma isoBiBallCost_lt_iff {X : Type u} {Y : Type w}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {V₁ : Type v₁} {V₂ : Type v₂}
    {G₁ : SimpleGraph V₁} [G₁.LocallyFinite] {o₁ v₁ : V₁} {G₂ : SimpleGraph V₂} {o₂ v₂ : V₂}
    (x₁ : V₁ → X) (y₁ : G₁.edgeSet → Y) (x₂ : V₂ → X) (y₂ : G₂.edgeSet → Y) {k : ℕ}
    (φ : BiRootedBallIso G₁ o₁ v₁ G₂ o₂ v₂ k) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    isoBiBallCost x₁ y₁ x₂ y₂ φ < c ↔
      (∀ u : G₁.biBallSet o₁ v₁ k, Dist.dist (x₁ u.1) (x₂ (φ.1 u).1) < c) ∧
      ∀ e : (G₁.induce (G₁.biBallSet o₁ v₁ k)).edgeSet,
        Dist.dist (y₁ (induceEdge e)) (y₂ (induceEdge (isoMapEdge φ.1 e))) < c := by
  classical have := (G₁.finite_biBallSet o₁ v₁ k).to_subtype
  have : Nonempty (G₁.biBallSet o₁ v₁ k) := ⟨⟨o₁, Or.inl (G₁.self_mem_metricBall _ _)⟩⟩
  simp only [isoBiBallCost, min_lt_iff, not_lt.mpr hc1, false_or, max_lt_iff]
  have finLt : ∀ {α : Type _} [Finite α] [Nonempty α] (f : α → ℝ), (⨆ a, f a < c ↔ ∀ a, f a < c) :=
    fun f ↦ ⟨fun h a ↦ (le_ciSup (Set.finite_range f).bddAbove a).trans_lt h, fun h ↦ by
      obtain ⟨a₀, ha₀⟩ := Finite.exists_max f; exact (ciSup_le ha₀).trans_lt (h a₀)⟩
  refine and_congr (finLt _) ?_; split_ifs with hne
  · have : Nonempty (G₁.induce (G₁.biBallSet o₁ v₁ k)).edgeSet := hne
    have : Finite (G₁.induce (G₁.biBallSet o₁ v₁ k)).edgeSet := Subtype.finite
    exact finLt _
  · exact ⟨fun _ e ↦ (hne ⟨e⟩).elim, fun _ ↦ hc0⟩

/-- Truncated radius-`k` doubly-rooted vertex-edge mark discrepancy between `(G₁, o₁, v₁, x₁, y₁)`
and `(G₂, o₂, v₂, x₂, y₂)`, capped at `1`. -/
noncomputable def biBallDiscrepancy {X : Type u} {Y : Type w}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {V₁ : Type v₁} {V₂ : Type v₂}
    (G₁ : SimpleGraph V₁) (o₁ v₁ : V₁) (x₁ : V₁ → X) (y₁ : G₁.edgeSet → Y)
    (G₂ : SimpleGraph V₂) (o₂ v₂ : V₂) (x₂ : V₂ → X) (y₂ : G₂.edgeSet → Y) (k : ℕ) : ℝ := by
  classical exact if Nonempty (BiRootedBallIso G₁ o₁ v₁ G₂ o₂ v₂ k) then
    ⨅ φ : BiRootedBallIso G₁ o₁ v₁ G₂ o₂ v₂ k, isoBiBallCost x₁ y₁ x₂ y₂ φ else 1

/-- Definitional unfolding of `SimpleGraph.biBallDiscrepancy` when no doubly-rooted `k`-ball
isomorphism exists. -/
theorem biBallDiscrepancy_of_isEmpty {X : Type u} {Y : Type w}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {V₁ : Type v₁} {V₂ : Type v₂}
    {G₁ : SimpleGraph V₁} {o₁ v₁ : V₁} (x₁ : V₁ → X) (y₁ : G₁.edgeSet → Y)
    {G₂ : SimpleGraph V₂} {o₂ v₂ : V₂} (x₂ : V₂ → X) (y₂ : G₂.edgeSet → Y) {k : ℕ}
    (h : ¬ Nonempty (BiRootedBallIso G₁ o₁ v₁ G₂ o₂ v₂ k)) :
    biBallDiscrepancy G₁ o₁ v₁ x₁ y₁ G₂ o₂ v₂ x₂ y₂ k = 1 := by
  classical unfold biBallDiscrepancy; split_ifs; rfl

/-- `biBallDiscrepancy` is nonnegative. -/
theorem biBallDiscrepancy_nonneg {X : Type u} {Y : Type w}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {V₁ : Type v₁} {V₂ : Type v₂}
    (G₁ : SimpleGraph V₁) [G₁.LocallyFinite] (o₁ v₁ : V₁) (x₁ : V₁ → X) (y₁ : G₁.edgeSet → Y)
    (G₂ : SimpleGraph V₂) (o₂ v₂ : V₂) (x₂ : V₂ → X) (y₂ : G₂.edgeSet → Y) (k : ℕ) :
    0 ≤ biBallDiscrepancy G₁ o₁ v₁ x₁ y₁ G₂ o₂ v₂ x₂ y₂ k := by
  classical unfold biBallDiscrepancy; split_ifs
  · exact le_ciInf fun φ ↦ isoBiBallCost_nonneg x₁ y₁ x₂ y₂ φ
  · exact zero_le_one

/-- `biBallDiscrepancy` is bounded above by `1`. -/
theorem biBallDiscrepancy_le_one {X : Type u} {Y : Type w}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {V₁ : Type v₁} {V₂ : Type v₂}
    (G₁ : SimpleGraph V₁) [G₁.LocallyFinite] (o₁ v₁ : V₁) (x₁ : V₁ → X) (y₁ : G₁.edgeSet → Y)
    (G₂ : SimpleGraph V₂) [G₂.LocallyFinite] (o₂ v₂ : V₂) (x₂ : V₂ → X) (y₂ : G₂.edgeSet → Y)
    (k : ℕ) : biBallDiscrepancy G₁ o₁ v₁ x₁ y₁ G₂ o₂ v₂ x₂ y₂ k ≤ 1 := by
  classical unfold biBallDiscrepancy; split_ifs with h
  · obtain ⟨φ⟩ := h; have := finite_biRootedBallIso G₁ o₁ v₁ G₂ o₂ v₂ k
    exact (ciInf_le (Set.finite_range _).bddBelow φ).trans (min_le_left _ _)
  · exact le_rfl

private lemma biBallDiscrepancy_le_of_iso {X : Type u} {Y : Type w}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {V₁ : Type v₁} {V₂ : Type v₂}
    {G₁ : SimpleGraph V₁} [G₁.LocallyFinite] {o₁ v₁ : V₁} (x₁ : V₁ → X) (y₁ : G₁.edgeSet → Y)
    {G₂ : SimpleGraph V₂} [G₂.LocallyFinite] {o₂ v₂ : V₂} (x₂ : V₂ → X) (y₂ : G₂.edgeSet → Y)
    {k : ℕ} (φ : BiRootedBallIso G₁ o₁ v₁ G₂ o₂ v₂ k) :
    biBallDiscrepancy G₁ o₁ v₁ x₁ y₁ G₂ o₂ v₂ x₂ y₂ k ≤ isoBiBallCost x₁ y₁ x₂ y₂ φ := by
  classical unfold biBallDiscrepancy; split_ifs with h
  · have := finite_biRootedBallIso G₁ o₁ v₁ G₂ o₂ v₂ k
    exact ciInf_le (Set.finite_range _).bddBelow φ
  · exact (h ⟨φ⟩).elim

private lemma exists_iso_eq_biBallDiscrepancy {X : Type u} {Y : Type w}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {V₁ : Type v₁} {V₂ : Type v₂}
    {G₁ : SimpleGraph V₁} [G₁.LocallyFinite] {o₁ v₁ : V₁} (x₁ : V₁ → X) (y₁ : G₁.edgeSet → Y)
    {G₂ : SimpleGraph V₂} [G₂.LocallyFinite] {o₂ v₂ : V₂} (x₂ : V₂ → X) (y₂ : G₂.edgeSet → Y)
    {k : ℕ} (h : Nonempty (BiRootedBallIso G₁ o₁ v₁ G₂ o₂ v₂ k)) :
    ∃ φ : BiRootedBallIso G₁ o₁ v₁ G₂ o₂ v₂ k,
      isoBiBallCost x₁ y₁ x₂ y₂ φ = biBallDiscrepancy G₁ o₁ v₁ x₁ y₁ G₂ o₂ v₂ x₂ y₂ k := by
  classical have := h; have := finite_biRootedBallIso G₁ o₁ v₁ G₂ o₂ v₂ k
  obtain ⟨φ₀, hφ₀⟩ := Finite.exists_min
    (fun φ : BiRootedBallIso G₁ o₁ v₁ G₂ o₂ v₂ k ↦ isoBiBallCost x₁ y₁ x₂ y₂ φ)
  refine ⟨φ₀, le_antisymm ?_ (biBallDiscrepancy_le_of_iso x₁ y₁ x₂ y₂ φ₀)⟩
  unfold biBallDiscrepancy; split_ifs; exact le_ciInf hφ₀

/-- Characterization of strict upper bounds `biBallDiscrepancy < c` (for `0 < c ≤ 1`) in terms
of doubly-rooted `k`-ball isomorphisms with pointwise vertex and edge mark distances `< c`. -/
theorem biBallDiscrepancy_lt_iff {X : Type u} {Y : Type w}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {V₁ : Type v₁} {V₂ : Type v₂}
    {G₁ : SimpleGraph V₁} [G₁.LocallyFinite] {o₁ v₁ : V₁} {x₁ : V₁ → X} {y₁ : G₁.edgeSet → Y}
    {G₂ : SimpleGraph V₂} [G₂.LocallyFinite] {o₂ v₂ : V₂} {x₂ : V₂ → X} {y₂ : G₂.edgeSet → Y}
    {k : ℕ} {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    biBallDiscrepancy G₁ o₁ v₁ x₁ y₁ G₂ o₂ v₂ x₂ y₂ k < c ↔
      ∃ φ : BiRootedBallIso G₁ o₁ v₁ G₂ o₂ v₂ k,
        (∀ u : G₁.biBallSet o₁ v₁ k, Dist.dist (x₁ u.1) (x₂ (φ.1 u).1) < c) ∧
        ∀ e : (G₁.induce (G₁.biBallSet o₁ v₁ k)).edgeSet,
          Dist.dist (y₁ (induceEdge e)) (y₂ (induceEdge (isoMapEdge φ.1 e))) < c := by
  constructor
  · intro hlt
    have hne : Nonempty (BiRootedBallIso G₁ o₁ v₁ G₂ o₂ v₂ k) := by
      by_contra he; rw [biBallDiscrepancy_of_isEmpty x₁ y₁ x₂ y₂ he] at hlt; linarith
    obtain ⟨φ, hφ⟩ := exists_iso_eq_biBallDiscrepancy x₁ y₁ x₂ y₂ hne
    rw [← hφ, isoBiBallCost_lt_iff x₁ y₁ x₂ y₂ φ hc0 hc1] at hlt
    exact ⟨φ, hlt⟩
  · rintro ⟨φ, hφ⟩
    exact (biBallDiscrepancy_le_of_iso x₁ y₁ x₂ y₂ φ).trans_lt
      ((isoBiBallCost_lt_iff x₁ y₁ x₂ y₂ φ hc0 hc1).mpr hφ)

/-- Diagonal vanishing of `biBallDiscrepancy`. -/
theorem biBallDiscrepancy_self {X : Type u} {Y : Type w}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {V : Type v}
    (G : SimpleGraph V) [G.LocallyFinite] (o₁ v₁ : V) (x : V → X) (y : G.edgeSet → Y) (k : ℕ) :
    biBallDiscrepancy G o₁ v₁ x y G o₁ v₁ x y k = 0 :=
  le_antisymm ((biBallDiscrepancy_le_of_iso x y x y ⟨Iso.refl, rfl, rfl⟩).trans
    ((isoBiBallCost_le_iff x y x y ⟨Iso.refl, rfl, rfl⟩ le_rfl zero_lt_one).mpr
      ⟨fun _ ↦ by simp, fun e ↦ by dsimp; rw [isoMapEdge_id, _root_.dist_self]⟩))
    (biBallDiscrepancy_nonneg G o₁ v₁ x y G o₁ v₁ x y k)

private lemma biBallDiscrepancy_symm_le {X : Type u} {Y : Type w}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {V₁ : Type v₁} {V₂ : Type v₂}
    (G₁ : SimpleGraph V₁) [G₁.LocallyFinite] (o₁ v₁ : V₁) (x₁ : V₁ → X) (y₁ : G₁.edgeSet → Y)
    (G₂ : SimpleGraph V₂) [G₂.LocallyFinite] (o₂ v₂ : V₂) (x₂ : V₂ → X) (y₂ : G₂.edgeSet → Y)
    (k : ℕ) :
    biBallDiscrepancy G₁ o₁ v₁ x₁ y₁ G₂ o₂ v₂ x₂ y₂ k ≤
      biBallDiscrepancy G₂ o₂ v₂ x₂ y₂ G₁ o₁ v₁ x₁ y₁ k := by
  by_cases h : Nonempty (BiRootedBallIso G₂ o₂ v₂ G₁ o₁ v₁ k)
  · obtain ⟨φ, hφ⟩ := exists_iso_eq_biBallDiscrepancy x₂ y₂ x₁ y₁ h
    refine (biBallDiscrepancy_le_of_iso x₁ y₁ x₂ y₂ φ.symm).trans (hφ ▸ ?_)
    by_cases hc1 : 1 ≤ isoBiBallCost x₂ y₂ x₁ y₁ φ
    · exact (min_le_left _ _).trans hc1
    · push Not at hc1; have hc0 := isoBiBallCost_nonneg x₂ y₂ x₁ y₁ φ
      obtain ⟨hv, he⟩ := (isoBiBallCost_le_iff x₂ y₂ x₁ y₁ φ hc0 hc1).mp le_rfl
      refine (isoBiBallCost_le_iff x₁ y₁ x₂ y₂ φ.symm hc0 hc1).mpr ⟨fun u ↦ ?_, fun e ↦ ?_⟩
      · have hinv : (φ.1 (φ.symm.1 u)).1 = u.1 :=
          congrArg Subtype.val (RelIso.apply_symm_apply φ.1 u)
        rw [_root_.dist_comm, ← hinv]; exact hv (φ.symm.1 u)
      · have hsub := he (isoMapEdge φ.1.symm e)
        have hinv : isoMapEdge φ.1 (isoMapEdge φ.1.symm e) = e := isoMapEdge_apply_symm φ.1 e
        change Dist.dist (y₂ (induceEdge (isoMapEdge φ.1.symm e)))
          (y₁ (induceEdge (isoMapEdge φ.1 (isoMapEdge φ.1.symm e)))) ≤ _ at hsub
        rw [hinv, _root_.dist_comm] at hsub; exact hsub
  · rw [biBallDiscrepancy_of_isEmpty x₂ y₂ x₁ y₁ h]
    exact biBallDiscrepancy_le_one G₁ o₁ v₁ x₁ y₁ G₂ o₂ v₂ x₂ y₂ k

/-- Symmetry of `biBallDiscrepancy`. -/
theorem biBallDiscrepancy_symm {X : Type u} {Y : Type w}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {V₁ : Type v₁} {V₂ : Type v₂}
    (G₁ : SimpleGraph V₁) [G₁.LocallyFinite] (o₁ v₁ : V₁) (x₁ : V₁ → X) (y₁ : G₁.edgeSet → Y)
    (G₂ : SimpleGraph V₂) [G₂.LocallyFinite] (o₂ v₂ : V₂) (x₂ : V₂ → X) (y₂ : G₂.edgeSet → Y)
    (k : ℕ) :
    biBallDiscrepancy G₁ o₁ v₁ x₁ y₁ G₂ o₂ v₂ x₂ y₂ k =
      biBallDiscrepancy G₂ o₂ v₂ x₂ y₂ G₁ o₁ v₁ x₁ y₁ k :=
  le_antisymm (biBallDiscrepancy_symm_le ..) (biBallDiscrepancy_symm_le ..)

/-- Root-swapping does not increase `biBallDiscrepancy`. -/
theorem biBallDiscrepancy_swap_le {X : Type u} {Y : Type w}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {V₁ : Type v₁} {V₂ : Type v₂}
    (G₁ : SimpleGraph V₁) [G₁.LocallyFinite] (o₁ v₁ : V₁) (x₁ : V₁ → X) (y₁ : G₁.edgeSet → Y)
    (G₂ : SimpleGraph V₂) [G₂.LocallyFinite] (o₂ v₂ : V₂) (x₂ : V₂ → X) (y₂ : G₂.edgeSet → Y)
    (k : ℕ) :
    biBallDiscrepancy G₁ v₁ o₁ x₁ y₁ G₂ v₂ o₂ x₂ y₂ k ≤
      biBallDiscrepancy G₁ o₁ v₁ x₁ y₁ G₂ o₂ v₂ x₂ y₂ k := by
  by_cases h : Nonempty (BiRootedBallIso G₁ o₁ v₁ G₂ o₂ v₂ k)
  · obtain ⟨φ, hφ⟩ := exists_iso_eq_biBallDiscrepancy x₁ y₁ x₂ y₂ h
    refine (biBallDiscrepancy_le_of_iso x₁ y₁ x₂ y₂ φ.swap).trans (hφ ▸ ?_)
    by_cases hc1 : 1 ≤ isoBiBallCost x₁ y₁ x₂ y₂ φ
    · exact (min_le_left _ _).trans hc1
    · push Not at hc1; have hc0 := isoBiBallCost_nonneg x₁ y₁ x₂ y₂ φ
      obtain ⟨hv, he⟩ := (isoBiBallCost_le_iff x₁ y₁ x₂ y₂ φ hc0 hc1).mp le_rfl
      refine (isoBiBallCost_le_iff x₁ y₁ x₂ y₂ φ.swap hc0 hc1).mpr
        ⟨fun u ↦ hv ⟨u.1, (biBallSet_comm G₁ v₁ o₁ k).subset u.2⟩, fun e ↦ ?_⟩
      let lE := liftSubEdge (biBallSet_comm G₁ v₁ o₁ k).subset e
      have h1 : induceEdge lE = induceEdge e := induceEdge_liftSubEdge _ e
      have h2 : induceEdge (isoMapEdge φ.1 lE) = induceEdge (isoMapEdge φ.swap.1 e) := by
        apply Subtype.ext; obtain ⟨ev, _⟩ := e; induction ev using Sym2.ind with | _ a b => rfl
      rw [← h1, ← h2]; exact he lE
  · rw [biBallDiscrepancy_of_isEmpty x₁ y₁ x₂ y₂ h]
    exact biBallDiscrepancy_le_one G₁ v₁ o₁ x₁ y₁ G₂ v₂ o₂ x₂ y₂ k

/-- Triangle inequality for `biBallDiscrepancy`. -/
theorem biBallDiscrepancy_triangle {X : Type u} {Y : Type w}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {V₁ : Type v₁} {V₂ : Type v₂} {V₃ : Type z}
    (G₁ : SimpleGraph V₁) [G₁.LocallyFinite] (o₁ v₁ : V₁) (x₁ : V₁ → X) (y₁ : G₁.edgeSet → Y)
    (G₂ : SimpleGraph V₂) [G₂.LocallyFinite] (o₂ v₂ : V₂) (x₂ : V₂ → X) (y₂ : G₂.edgeSet → Y)
    (G₃ : SimpleGraph V₃) [G₃.LocallyFinite] (o₃ v₃ : V₃) (x₃ : V₃ → X) (y₃ : G₃.edgeSet → Y)
    (k : ℕ) :
    biBallDiscrepancy G₁ o₁ v₁ x₁ y₁ G₃ o₃ v₃ x₃ y₃ k ≤
      biBallDiscrepancy G₁ o₁ v₁ x₁ y₁ G₂ o₂ v₂ x₂ y₂ k +
        biBallDiscrepancy G₂ o₂ v₂ x₂ y₂ G₃ o₃ v₃ x₃ y₃ k := by
  by_cases h₁₂ : Nonempty (BiRootedBallIso G₁ o₁ v₁ G₂ o₂ v₂ k)
  · by_cases h₂₃ : Nonempty (BiRootedBallIso G₂ o₂ v₂ G₃ o₃ v₃ k)
    · obtain ⟨φ₁, hφ₁⟩ := exists_iso_eq_biBallDiscrepancy x₁ y₁ x₂ y₂ h₁₂
      obtain ⟨φ₂, hφ₂⟩ := exists_iso_eq_biBallDiscrepancy x₂ y₂ x₃ y₃ h₂₃
      refine (biBallDiscrepancy_le_of_iso x₁ y₁ x₃ y₃ (φ₁.trans φ₂)).trans (hφ₁ ▸ hφ₂ ▸ ?_)
      by_cases hc : 1 ≤ isoBiBallCost x₁ y₁ x₂ y₂ φ₁ + isoBiBallCost x₂ y₂ x₃ y₃ φ₂
      · exact (min_le_left _ _).trans hc
      · push Not at hc
        have c1 := isoBiBallCost_nonneg x₁ y₁ x₂ y₂ φ₁
        have c2 := isoBiBallCost_nonneg x₂ y₂ x₃ y₃ φ₂
        obtain ⟨hv₁, he₁⟩ := (isoBiBallCost_le_iff x₁ y₁ x₂ y₂ φ₁ c1 (by linarith)).mp le_rfl
        obtain ⟨hv₂, he₂⟩ := (isoBiBallCost_le_iff x₂ y₂ x₃ y₃ φ₂ c2 (by linarith)).mp le_rfl
        refine (isoBiBallCost_le_iff x₁ y₁ x₃ y₃ (φ₁.trans φ₂) (add_nonneg c1 c2) hc).mpr
          ⟨fun u ↦ (_root_.dist_triangle _ (x₂ (φ₁.1 u).1) _).trans
            (add_le_add (hv₁ u) (hv₂ (φ₁.1 u))), fun e ↦ ?_⟩
        change Dist.dist _ (y₃ (induceEdge (isoMapEdge (φ₁.1.trans φ₂.1) e))) ≤ _
        rw [isoMapEdge_trans]
        exact (_root_.dist_triangle _ (y₂ (induceEdge (isoMapEdge φ₁.1 e))) _).trans
          (add_le_add (he₁ e) (he₂ (isoMapEdge φ₁.1 e)))
    · rw [biBallDiscrepancy_of_isEmpty x₂ y₂ x₃ y₃ h₂₃]
      linarith [biBallDiscrepancy_le_one G₁ o₁ v₁ x₁ y₁ G₃ o₃ v₃ x₃ y₃ k,
        biBallDiscrepancy_nonneg G₁ o₁ v₁ x₁ y₁ G₂ o₂ v₂ x₂ y₂ k]
  · rw [biBallDiscrepancy_of_isEmpty x₁ y₁ x₂ y₂ h₁₂]
    linarith [biBallDiscrepancy_le_one G₁ o₁ v₁ x₁ y₁ G₃ o₃ v₃ x₃ y₃ k,
      biBallDiscrepancy_nonneg G₂ o₂ v₂ x₂ y₂ G₃ o₃ v₃ x₃ y₃ k]

private lemma biBallDiscrepancy_eq_zero_of_iso {X : Type u} {Y : Type w}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {V₁ : Type v₁} {V₂ : Type v₂}
    {G₁ : SimpleGraph V₁} [G₁.LocallyFinite] {o₁ v₁ : V₁} {x₁ : V₁ → X} {y₁ : G₁.edgeSet → Y}
    {G₂ : SimpleGraph V₂} [G₂.LocallyFinite] {o₂ v₂ : V₂} {x₂ : V₂ → X} {y₂ : G₂.edgeSet → Y}
    (φ : G₁ ≃g G₂) (ho : φ o₁ = o₂) (hv : φ v₁ = v₂)
    (hx : ∀ u, x₂ (φ u) = x₁ u) (hy : ∀ e, y₂ (isoMapEdge φ e) = y₁ e) (k : ℕ) :
    biBallDiscrepancy G₁ o₁ v₁ x₁ y₁ G₂ o₂ v₂ x₂ y₂ k = 0 := by
  let bIso := isoInduceBiBall φ ho hv k
  refine le_antisymm ((biBallDiscrepancy_le_of_iso x₁ y₁ x₂ y₂ bIso).trans
    ((isoBiBallCost_le_iff x₁ y₁ x₂ y₂ bIso le_rfl zero_lt_one).mpr ⟨fun u ↦ ?_, fun e ↦ ?_⟩))
    (biBallDiscrepancy_nonneg G₁ o₁ v₁ x₁ y₁ G₂ o₂ v₂ x₂ y₂ k)
  · change Dist.dist (x₁ u.1) (x₂ (φ u.1)) ≤ 0; rw [hx u.1, _root_.dist_self]
  · have heq : induceEdge (isoMapEdge bIso.1 e) = isoMapEdge φ (induceEdge e) := by
      apply Subtype.ext; obtain ⟨ev, _⟩ := e; induction ev using Sym2.ind with | _ a b => rfl
    rw [heq, hy (induceEdge e), _root_.dist_self]

/-- Invariance of `biBallDiscrepancy` under doubly-rooted mark-preserving graph isomorphisms. -/
theorem biBallDiscrepancy_congr {X : Type u} {Y : Type w}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {V₁ : Type v₁} {V₁' : Type z} {V₂ : Type v₂} {V₂' : Type v}
    {G₁ : SimpleGraph V₁} [G₁.LocallyFinite] {o₁ v₁ : V₁} {x₁ : V₁ → X} {y₁ : G₁.edgeSet → Y}
    {G₁' : SimpleGraph V₁'} [G₁'.LocallyFinite] {o₁' v₁' : V₁'}
    {x₁' : V₁' → X} {y₁' : G₁'.edgeSet → Y}
    {G₂ : SimpleGraph V₂} [G₂.LocallyFinite] {o₂ v₂ : V₂} {x₂ : V₂ → X} {y₂ : G₂.edgeSet → Y}
    {G₂' : SimpleGraph V₂'} [G₂'.LocallyFinite] {o₂' v₂' : V₂'}
    {x₂' : V₂' → X} {y₂' : G₂'.edgeSet → Y}
    (φ₁ : G₁ ≃g G₁') (ho₁ : φ₁ o₁ = o₁') (hv₁ : φ₁ v₁ = v₁')
    (hx₁ : ∀ u, x₁' (φ₁ u) = x₁ u) (hy₁ : ∀ e, y₁' (isoMapEdge φ₁ e) = y₁ e)
    (φ₂ : G₂ ≃g G₂') (ho₂ : φ₂ o₂ = o₂') (hv₂ : φ₂ v₂ = v₂')
    (hx₂ : ∀ u, x₂' (φ₂ u) = x₂ u) (hy₂ : ∀ e, y₂' (isoMapEdge φ₂ e) = y₂ e) (k : ℕ) :
    biBallDiscrepancy G₁ o₁ v₁ x₁ y₁ G₂ o₂ v₂ x₂ y₂ k =
      biBallDiscrepancy G₁' o₁' v₁' x₁' y₁' G₂' o₂' v₂' x₂' y₂' k := by
  have e1 := biBallDiscrepancy_eq_zero_of_iso φ₁ ho₁ hv₁ hx₁ hy₁ k
  have e2 := biBallDiscrepancy_eq_zero_of_iso φ₂ ho₂ hv₂ hx₂ hy₂ k
  have e1' : biBallDiscrepancy G₁' o₁' v₁' x₁' y₁' G₁ o₁ v₁ x₁ y₁ k = 0 :=
    (biBallDiscrepancy_symm ..).trans e1
  have e2' : biBallDiscrepancy G₂' o₂' v₂' x₂' y₂' G₂ o₂ v₂ x₂ y₂ k = 0 :=
    (biBallDiscrepancy_symm ..).trans e2
  have t1 := biBallDiscrepancy_triangle G₁ o₁ v₁ x₁ y₁ G₁' o₁' v₁' x₁' y₁' G₂ o₂ v₂ x₂ y₂ k
  have t2 := biBallDiscrepancy_triangle G₁' o₁' v₁' x₁' y₁' G₂' o₂' v₂' x₂' y₂' G₂ o₂ v₂ x₂ y₂ k
  have t3 := biBallDiscrepancy_triangle G₁' o₁' v₁' x₁' y₁' G₁ o₁ v₁ x₁ y₁ G₂' o₂' v₂' x₂' y₂' k
  have t4 := biBallDiscrepancy_triangle G₁ o₁ v₁ x₁ y₁ G₂ o₂ v₂ x₂ y₂ G₂' o₂' v₂' x₂' y₂' k
  rw [e1, zero_add] at t1; rw [e2', add_zero] at t2
  rw [e1', zero_add] at t3; rw [e2, add_zero] at t4
  exact le_antisymm (t1.trans t2) (t3.trans t4)

/-- Monotonicity of `biBallDiscrepancy` in the ball radius `k`. -/
theorem biBallDiscrepancy_mono {X : Type u} {Y : Type w}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {V₁ : Type v₁} {V₂ : Type v₂}
    (G₁ : SimpleGraph V₁) [G₁.LocallyFinite] (o₁ v₁ : V₁) (x₁ : V₁ → X) (y₁ : G₁.edgeSet → Y)
    (G₂ : SimpleGraph V₂) [G₂.LocallyFinite] (o₂ v₂ : V₂) (x₂ : V₂ → X) (y₂ : G₂.edgeSet → Y)
    {k n : ℕ} (hkn : k ≤ n) :
    biBallDiscrepancy G₁ o₁ v₁ x₁ y₁ G₂ o₂ v₂ x₂ y₂ k ≤
      biBallDiscrepancy G₁ o₁ v₁ x₁ y₁ G₂ o₂ v₂ x₂ y₂ n := by
  by_cases h : Nonempty (BiRootedBallIso G₁ o₁ v₁ G₂ o₂ v₂ n)
  · obtain ⟨φ, hφ⟩ := exists_iso_eq_biBallDiscrepancy x₁ y₁ x₂ y₂ h
    refine (biBallDiscrepancy_le_of_iso x₁ y₁ x₂ y₂ (restrictBiRootedBallIso hkn φ)).trans
      (hφ ▸ ?_)
    by_cases hc1 : 1 ≤ isoBiBallCost x₁ y₁ x₂ y₂ φ
    · exact (min_le_left _ _).trans hc1
    · push Not at hc1; have hc0 := isoBiBallCost_nonneg x₁ y₁ x₂ y₂ φ
      obtain ⟨hv, he⟩ := (isoBiBallCost_le_iff x₁ y₁ x₂ y₂ φ hc0 hc1).mp le_rfl
      refine (isoBiBallCost_le_iff x₁ y₁ x₂ y₂ (restrictBiRootedBallIso hkn φ) hc0 hc1).mpr
        ⟨fun u ↦ hv ⟨u.1, biBallSet_mono hkn u.2⟩, fun e ↦ ?_⟩
      let lE := liftSubEdge (biBallSet_mono hkn) e
      have h1 : induceEdge lE = induceEdge e := induceEdge_liftSubEdge _ e
      have h2 : induceEdge (isoMapEdge φ.1 lE) =
          induceEdge (isoMapEdge (restrictBiRootedBallIso hkn φ).1 e) := by
        apply Subtype.ext; obtain ⟨ev, _⟩ := e; induction ev using Sym2.ind with | _ a b => rfl
      rw [← h1, ← h2]; exact he lE
  · rw [biBallDiscrepancy_of_isEmpty x₁ y₁ x₂ y₂ h]
    exact biBallDiscrepancy_le_one G₁ o₁ v₁ x₁ y₁ G₂ o₂ v₂ x₂ y₂ k

/-- Kőnig compactness gluing lemma: if the geometric series of `biBallDiscrepancy` vanishes for two
connected locally finite vertex-edge-marked doubly-rooted graphs over metric mark spaces `X` and
`Y`, then they are globally isomorphic by a mark-preserving doubly-rooted graph isomorphism. -/
theorem eq_of_tsum_biBallDiscrepancy_eq_zero {X : Type u} {Y : Type w}
    [MetricSpace X] [MetricSpace Y] {V₁ : Type v₁} {V₂ : Type v₂}
    {G₁ : SimpleGraph V₁} [G₁.LocallyFinite] (h₁ : G₁.Connected) (o₁ v₁ : V₁)
    (x₁ : V₁ → X) (y₁ : G₁.edgeSet → Y)
    {G₂ : SimpleGraph V₂} [G₂.LocallyFinite] (h₂ : G₂.Connected) (o₂ v₂ : V₂)
    (x₂ : V₂ → X) (y₂ : G₂.edgeSet → Y)
    (hsum : Summable fun k : ℕ ↦
      (2 : ℝ)⁻¹ ^ (k + 1) * biBallDiscrepancy G₁ o₁ v₁ x₁ y₁ G₂ o₂ v₂ x₂ y₂ (k + 1))
    (hz : ∑' k : ℕ,
      (2 : ℝ)⁻¹ ^ (k + 1) * biBallDiscrepancy G₁ o₁ v₁ x₁ y₁ G₂ o₂ v₂ x₂ y₂ (k + 1) = 0) :
    ∃ ψ : G₁ ≃g G₂, ψ o₁ = o₂ ∧ ψ v₁ = v₂ ∧
      (∀ u, x₂ (ψ u) = x₁ u) ∧ ∀ e, y₂ (isoMapEdge ψ e) = y₁ e := by
  have hex : ∀ k : ℕ, ∃ φ : BiRootedBallIso G₁ o₁ v₁ G₂ o₂ v₂ (k + 1),
      (∀ u : G₁.biBallSet o₁ v₁ (k + 1), x₂ (φ.1 u).1 = x₁ u.1) ∧
      ∀ e : (G₁.induce (G₁.biBallSet o₁ v₁ (k + 1))).edgeSet,
        y₂ (induceEdge (isoMapEdge φ.1 e)) = y₁ (induceEdge e) := fun k ↦ by
    have hnn : ∀ n : ℕ, 0 ≤ (2 : ℝ)⁻¹ ^ (n + 1) *
        biBallDiscrepancy G₁ o₁ v₁ x₁ y₁ G₂ o₂ v₂ x₂ y₂ (n + 1) := fun n ↦
      mul_nonneg (by positivity) (biBallDiscrepancy_nonneg G₁ o₁ v₁ x₁ y₁ G₂ o₂ v₂ x₂ y₂ _)
    have h0 := (mul_eq_zero.mp (le_antisymm
      ((hsum.le_tsum k fun n _ ↦ hnn n).trans_eq hz) (hnn k))).resolve_left (by positivity)
    have hne : Nonempty (BiRootedBallIso G₁ o₁ v₁ G₂ o₂ v₂ (k + 1)) := by
      by_contra he; rw [biBallDiscrepancy_of_isEmpty x₁ y₁ x₂ y₂ he] at h0; norm_num at h0
    obtain ⟨φ, hφ⟩ := exists_iso_eq_biBallDiscrepancy x₁ y₁ x₂ y₂ hne
    obtain ⟨hdv, hde⟩ :=
      (isoBiBallCost_le_iff x₁ y₁ x₂ y₂ φ le_rfl zero_lt_one).mp (hφ.trans h0).le
    exact ⟨φ, fun u ↦ (_root_.dist_eq_zero.mp (le_antisymm (hdv u) dist_nonneg)).symm,
      fun e ↦ (_root_.dist_eq_zero.mp (le_antisymm (hde e) dist_nonneg)).symm⟩
  let J (k : ℕ) := { φ : BiRootedBallIso G₁ o₁ v₁ G₂ o₂ v₂ (k + 1) //
    (∀ u : G₁.biBallSet o₁ v₁ (k + 1), x₂ (φ.1 u).1 = x₁ u.1) ∧
    ∀ e : (G₁.induce (G₁.biBallSet o₁ v₁ (k + 1))).edgeSet,
      y₂ (induceEdge (isoMapEdge φ.1 e)) = y₁ (induceEdge e) }
  let _ : ∀ k, TopologicalSpace (J k) := fun _ ↦ ⊥
  let _ : ∀ k, DiscreteTopology (J k) := fun _ ↦ ⟨rfl⟩
  have : ∀ k, Finite (J k) := fun k ↦ by
    have := finite_biRootedBallIso G₁ o₁ v₁ G₂ o₂ v₂ (k + 1); exact Subtype.finite
  have : ∀ k, CompactSpace (J k) := fun _ ↦ Finite.compactSpace
  let C (N : ℕ) : Set (∀ k, J k) :=
    { f | ∀ k < N, restrictBiRootedBallIso (Nat.le_succ (k + 1)) (f (k + 1)).1 = (f k).1 }
  have hC_closed : ∀ N, IsClosed (C N) := fun N ↦ by
    rw [show C N = ⋂ k : Fin N, { f : ∀ n, J n |
        restrictBiRootedBallIso (Nat.le_succ (k.1 + 1)) (f (k.1 + 1)).1 = (f k.1).1 } by
      ext f; simp [C, Fin.forall_iff]]
    refine isClosed_iInter fun k ↦ ?_
    let _ : TopologicalSpace (BiRootedBallIso G₁ o₁ v₁ G₂ o₂ v₂ (k.1 + 1)) := ⊥
    let _ : DiscreteTopology (BiRootedBallIso G₁ o₁ v₁ G₂ o₂ v₂ (k.1 + 1)) := ⟨rfl⟩
    exact isClosed_eq
      ((continuous_of_discreteTopology (f := fun z : J (k.1 + 1) ↦
        restrictBiRootedBallIso (Nat.le_succ (k.1 + 1)) z.1)).comp (continuous_apply (k.1 + 1)))
      ((continuous_of_discreteTopology (f := fun z : J k.1 ↦ z.1)).comp (continuous_apply k.1))
  have hC_ne : ∀ N, (C N).Nonempty := fun N ↦ by
    obtain ⟨φN, hφNv, hφNe⟩ := hex N
    refine ⟨fun k ↦ if hk : k ≤ N then
      ⟨restrictBiRootedBallIso (Nat.add_le_add_right hk 1) φN,
        ⟨fun u ↦ hφNv ⟨u.1, _⟩, fun e ↦ ?_⟩⟩
      else ⟨(hex k).choose, (hex k).choose_spec⟩, fun k hk ↦ ?_⟩
    · let lE := liftSubEdge (biBallSet_mono (Nat.add_le_add_right hk 1)) e
      have h1 : induceEdge lE = induceEdge e := induceEdge_liftSubEdge _ e
      have h2 : induceEdge (isoMapEdge φN.1 lE) =
          induceEdge (isoMapEdge (restrictBiRootedBallIso (Nat.add_le_add_right hk 1) φN).1 e) :=
        by apply Subtype.ext; obtain ⟨ev, _⟩ := e; induction ev using Sym2.ind with | _ a b => rfl
      rw [← h1, ← h2]; exact hφNe lE
    · dsimp only; split_ifs <;> try omega
      exact Subtype.ext (RelIso.ext fun _ ↦ Subtype.ext rfl)
  obtain ⟨f, hf⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C
    (fun N g hg k hk ↦ hg k (lt_of_lt_of_le hk (Nat.le_succ N))) hC_ne
    (hC_closed 0).isCompact hC_closed
  have hcoh : ∀ {m n : ℕ} (hmn : m ≤ n),
      restrictBiRootedBallIso (Nat.add_le_add_right hmn 1) (f n).1 = (f m).1 := fun {m n} hmn ↦ by
    induction hmn with
    | refl => exact Subtype.ext (RelIso.ext fun _ ↦ Subtype.ext rfl)
    | @step n _ ih =>
      rw [← ih, ← (Set.mem_iInter.mp hf (n + 1)) n (Nat.lt_succ_self n)]
      exact Subtype.ext (RelIso.ext fun _ ↦ Subtype.ext rfl)
  have hr₁ : ∀ u : V₁, ∃ k : ℕ, u ∈ G₁.biBallSet o₁ v₁ (k + 1) := fun u ↦
    let ⟨p⟩ := h₁ o₁ u; ⟨p.length, Or.inl (mem_metricBall_iff_exists_walk.mpr ⟨p, Nat.le_succ _⟩)⟩
  have hr₂ : ∀ w : V₂, ∃ k : ℕ, w ∈ G₂.biBallSet o₂ v₂ (k + 1) := fun w ↦
    let ⟨p⟩ := h₂ o₂ w; ⟨p.length, Or.inl (mem_metricBall_iff_exists_walk.mpr ⟨p, Nat.le_succ _⟩)⟩
  let toF (u : V₁) : V₂ := ((f (hr₁ u).choose).1.1 ⟨u, (hr₁ u).choose_spec⟩).1
  let invF (w : V₂) : V₁ := ((f (hr₂ w).choose).1.1.symm ⟨w, (hr₂ w).choose_spec⟩).1
  have hto : ∀ {k : ℕ} (u : V₁) (hu : u ∈ G₁.biBallSet o₁ v₁ (k + 1)),
      toF u = ((f k).1.1 ⟨u, hu⟩).1 := fun {k} u hu ↦
    (congrArg (fun ψ : BiRootedBallIso G₁ o₁ v₁ G₂ o₂ v₂ _ ↦ (ψ.1 ⟨u, (hr₁ u).choose_spec⟩).1)
      (hcoh (le_max_left (hr₁ u).choose k))).symm.trans
      (congrArg (fun ψ : BiRootedBallIso G₁ o₁ v₁ G₂ o₂ v₂ _ ↦ (ψ.1 ⟨u, hu⟩).1)
        (hcoh (le_max_right (hr₁ u).choose k)))
  have hinv : ∀ {k : ℕ} (w : V₂) (hw : w ∈ G₂.biBallSet o₂ v₂ (k + 1)),
      invF w = ((f k).1.1.symm ⟨w, hw⟩).1 := fun {k} w hw ↦
    (congrArg (fun ψ : BiRootedBallIso G₁ o₁ v₁ G₂ o₂ v₂ _ ↦
      (ψ.1.symm ⟨w, (hr₂ w).choose_spec⟩).1) (hcoh (le_max_left (hr₂ w).choose k))).symm.trans
      (congrArg (fun ψ : BiRootedBallIso G₁ o₁ v₁ G₂ o₂ v₂ _ ↦ (ψ.1.symm ⟨w, hw⟩).1)
        (hcoh (le_max_right (hr₂ w).choose k)))
  let ψ : G₁ ≃g G₂ :=
    { toFun := toF, invFun := invF,
      left_inv := fun u ↦ by
        let k := (hr₁ u).choose; have hu := (hr₁ u).choose_spec; have hfw := hto u hu
        rw [hinv (toF u) (hfw ▸ ((f k).1.1 ⟨u, hu⟩).2)]
        rw [show (⟨toF u, hfw ▸ ((f k).1.1 ⟨u, hu⟩).2⟩ :
            G₂.biBallSet o₂ v₂ (k + 1)) = (f k).1.1 ⟨u, hu⟩ from Subtype.ext hfw,
          RelIso.symm_apply_apply],
      right_inv := fun w ↦ by
        let k := (hr₂ w).choose; have hw := (hr₂ w).choose_spec; have hfv := hinv w hw
        rw [hto (invF w) (hfv ▸ ((f k).1.1.symm ⟨w, hw⟩).2)]
        rw [show (⟨invF w, hfv ▸ ((f k).1.1.symm ⟨w, hw⟩).2⟩ :
            G₁.biBallSet o₁ v₁ (k + 1)) = (f k).1.1.symm ⟨w, hw⟩ from Subtype.ext hfv,
          RelIso.apply_symm_apply],
      map_rel_iff' := @fun a b ↦ by
        let k := max (hr₁ a).choose (hr₁ b).choose
        have ha : a ∈ G₁.biBallSet o₁ v₁ (k + 1) :=
          biBallSet_mono (Nat.add_le_add_right (le_max_left _ _) 1) (hr₁ a).choose_spec
        have hb : b ∈ G₁.biBallSet o₁ v₁ (k + 1) :=
          biBallSet_mono (Nat.add_le_add_right (le_max_right _ _) 1) (hr₁ b).choose_spec
        change G₂.Adj (toF a) (toF b) ↔ G₁.Adj a b; rw [hto a ha, hto b hb]
        exact (f k).1.1.map_rel_iff' (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) }
  refine ⟨ψ, ?_, ?_, fun u ↦ ?_, (forall_isoMapEdge_eq_iff ψ y₁ y₂).mpr fun a b hab ↦ ?_⟩
  · change toF o₁ = o₂; rw [hto (k := 0) o₁ (Or.inl (G₁.self_mem_metricBall o₁ 1))]
    exact congrArg Subtype.val (f 0).1.2.1
  · change toF v₁ = v₂; rw [hto (k := 0) v₁ (Or.inr (G₁.self_mem_metricBall v₁ 1))]
    exact congrArg Subtype.val (f 0).1.2.2
  · change x₂ (toF u) = x₁ u; rw [hto u (hr₁ u).choose_spec]
    exact (f (hr₁ u).choose).2.1 ⟨u, _⟩
  · let k := max (hr₁ a).choose (hr₁ b).choose
    have ha : a ∈ G₁.biBallSet o₁ v₁ (k + 1) :=
      biBallSet_mono (Nat.add_le_add_right (le_max_left _ _) 1) (hr₁ a).choose_spec
    have hb : b ∈ G₁.biBallSet o₁ v₁ (k + 1) :=
      biBallSet_mono (Nat.add_le_add_right (le_max_right _ _) 1) (hr₁ b).choose_spec
    let eInd : (G₁.induce (G₁.biBallSet o₁ v₁ (k + 1))).edgeSet :=
      ⟨s(⟨a, ha⟩, ⟨b, hb⟩), (G₁.induce _).mem_edgeSet.mpr hab⟩
    have heq : (⟨s(ψ a, ψ b), ψ.map_rel_iff.mpr hab⟩ : G₂.edgeSet) =
        induceEdge (isoMapEdge (f k).1.1 eInd) := by
      apply Subtype.ext
      change s(toF a, toF b) = s(((f k).1.1 ⟨a, ha⟩).1, ((f k).1.1 ⟨b, hb⟩).1)
      rw [hto a ha, hto b hb]
    rw [heq]; exact (f k).2.2 eInd

private lemma summable_inv_two_pow_shift_ve (m : ℕ) :
    Summable fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + m + 1) :=
  (summable_geometric_of_lt_one (by positivity) (by norm_num : (2 : ℝ)⁻¹ < 1)).comp_injective
    fun _ _ h ↦ by omega

private lemma tsum_inv_two_pow_shift_ve (m : ℕ) :
    ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + m + 1) = (2 : ℝ)⁻¹ ^ m := by
  have h : (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + m + 1)) =
      fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (m + 1) * (2 : ℝ)⁻¹ ^ k := funext fun k ↦ by
    rw [← pow_add]; congr 1; omega
  rw [h, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num), pow_succ]; ring

/-- Summability of the geometrically weighted discrepancy series for any `[0, 1]`-valued sequence.
-/
theorem summable_discrepancy_series {d : ℕ → ℝ} (hd0 : ∀ k, 0 ≤ d k) (hd1 : ∀ k, d k ≤ 1) :
    Summable fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + 1) * d (k + 1) :=
  Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (by positivity) (hd0 (k + 1)))
    (fun k ↦ mul_le_of_le_one_right (by positivity) (hd1 (k + 1))) (summable_inv_two_pow_shift_ve 0)

/-- Tail-truncation upper bound for the geometrically weighted discrepancy series of a monotone
`[0, 1]`-valued sequence. -/
theorem dist_le_of_discrepancy_series_le {d : ℕ → ℝ} (hd0 : ∀ k, 0 ≤ d k) (hd1 : ∀ k, d k ≤ 1)
    (hd_mono : ∀ {k n}, k ≤ n → d k ≤ d n) {N : ℕ} {ε : ℝ} (hN : d (N + 1) ≤ ε) :
    (∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1) * d (k + 1)) ≤ ε + (2 : ℝ)⁻¹ ^ (N + 1) := by
  have hsum := summable_discrepancy_series hd0 hd1; rw [← hsum.sum_add_tsum_nat_add (N + 1)]
  have hhead : ∑ k ∈ Finset.range (N + 1), (2 : ℝ)⁻¹ ^ (k + 1) * d (k + 1) ≤ ε :=
    calc ∑ k ∈ Finset.range (N + 1), (2 : ℝ)⁻¹ ^ (k + 1) * d (k + 1)
        ≤ ∑ k ∈ Finset.range (N + 1), (2 : ℝ)⁻¹ ^ (k + 1) * ε := Finset.sum_le_sum fun k hk ↦
          mul_le_mul_of_nonneg_left ((hd_mono (Nat.add_le_add_right
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) 1)).trans hN) (by positivity)
      _ = (∑ k ∈ Finset.range (N + 1), (2 : ℝ)⁻¹ ^ (k + 1)) * ε := (Finset.sum_mul ..).symm
      _ ≤ 1 * ε := mul_le_mul_of_nonneg_right (((summable_inv_two_pow_shift_ve 0).sum_le_tsum
          (Finset.range (N + 1)) (fun _ _ ↦ by positivity)).trans_eq
          (by simpa using tsum_inv_two_pow_shift_ve 0)) ((hd0 (N + 1)).trans hN)
      _ = ε := one_mul ε
  have htail :
      ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + (N + 1) + 1) * d (k + (N + 1) + 1) ≤ (2 : ℝ)⁻¹ ^ (N + 1) :=
    (hsum.comp_injective (fun _ _ h ↦ by omega)).tsum_le_tsum
      (fun k ↦ mul_le_of_le_one_right (by positivity) (hd1 _))
      (summable_inv_two_pow_shift_ve (N + 1)) |>.trans_eq (tsum_inv_two_pow_shift_ve (N + 1))
  exact add_le_add hhead htail

/-- Modulus of continuity for `biBallDiscrepancy` under continuous vertex and edge mark maps. -/
theorem exists_delta_biBallDiscrepancy_mapMarks_lt {X : Type u} {Y : Type w}
    {X' : Type u'} {Y' : Type w'}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace X'] [PseudoMetricSpace Y']
    {fX : X → X'} {fY : Y → Y'} (hfX : Continuous fX) (hfY : Continuous fY)
    {V : Type v} (G : SimpleGraph V) [G.LocallyFinite] (o₁ o₂ : V) (x : V → X) (y : G.edgeSet → Y)
    (k : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ {V' : Type v₁} {G' : SimpleGraph V'} [G'.LocallyFinite] {o₁' o₂' : V'}
      {x' : V' → X} {y' : G'.edgeSet → Y},
      biBallDiscrepancy G' o₁' o₂' x' y' G o₁ o₂ x y k < min δ 1 →
      biBallDiscrepancy G' o₁' o₂' (fX ∘ x') (fY ∘ y') G o₁ o₂ (fX ∘ x) (fY ∘ y) k <
        min η 1 := by
  classical
  have hδX : ∀ v : G.biBallSet o₁ o₂ k, ∃ δ > 0, ∀ a : X, Dist.dist a (x v.1) < δ →
      Dist.dist (fX a) (fX (x v.1)) < min η 1 :=
    fun _ ↦ Metric.continuousAt_iff.mp hfX.continuousAt _ (lt_min hη zero_lt_one)
  have hδY : ∀ e : (G.induce (G.biBallSet o₁ o₂ k)).edgeSet, ∃ δ > 0, ∀ b : Y,
      Dist.dist b (y (induceEdge e)) < δ → Dist.dist (fY b) (fY (y (induceEdge e))) < min η 1 :=
    fun _ ↦ Metric.continuousAt_iff.mp hfY.continuousAt _ (lt_min hη zero_lt_one)
  let _ : Fintype (G.biBallSet o₁ o₂ k) := (G.finite_biBallSet o₁ o₂ k).fintype
  let _ : Fintype (G.induce (G.biBallSet o₁ o₂ k)).edgeSet := Subtype.fintype _
  let SX := Finset.univ.image (fun v ↦ (hδX v).choose)
  let SY := Finset.univ.image (fun e ↦ (hδY e).choose)
  have hSX : SX.Nonempty :=
    ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨o₁, Or.inl (G.self_mem_metricBall _ _)⟩)⟩
  have hδX_pos : 0 < SX.min' hSX := by
    obtain ⟨v, _, hv⟩ := Finset.mem_image.mp (Finset.min'_mem SX hSX); rw [← hv]
    exact (hδX v).choose_spec.1
  let δ : ℝ := if hSY : SY.Nonempty then min (SX.min' hSX) (SY.min' hSY) else SX.min' hSX
  have hδ_pos : 0 < δ := by
    dsimp only [δ]; split_ifs with hSY
    · refine lt_min hδX_pos ?_
      obtain ⟨e, _, he⟩ := Finset.mem_image.mp (Finset.min'_mem SY hSY); rw [← he]
      exact (hδY e).choose_spec.1
    · exact hδX_pos
  refine ⟨δ, hδ_pos, fun {V'} {G'} _ {o₁' o₂'} {x' y'} hlt ↦ ?_⟩
  have hne : Nonempty (BiRootedBallIso G' o₁' o₂' G o₁ o₂ k) := by
    by_contra he; rw [biBallDiscrepancy_of_isEmpty x' y' x y he] at hlt
    exact (hlt.trans_le (min_le_right _ _)).false
  obtain ⟨φ, hφ⟩ := exists_iso_eq_biBallDiscrepancy x' y' x y hne
  rw [← hφ, isoBiBallCost_lt_iff x' y' x y φ (lt_min hδ_pos zero_lt_one) (min_le_right _ _)]
    at hlt
  refine (biBallDiscrepancy_le_of_iso (fX ∘ x') (fY ∘ y') (fX ∘ x) (fY ∘ y) φ).trans_lt ?_
  refine (isoBiBallCost_lt_iff (fX ∘ x') (fY ∘ y') (fX ∘ x) (fY ∘ y) φ
    (lt_min hη zero_lt_one) (min_le_right _ _)).mpr ⟨fun v ↦ ?_, fun e ↦ ?_⟩
  · have hle : δ ≤ SX.min' hSX := by
      dsimp only [δ]; split_ifs <;> [exact min_le_left _ _; exact le_rfl]
    exact (hδX (φ.1 v)).choose_spec.2 (x' v.1) ((hlt.1 v).trans_le ((min_le_left _ _).trans
      (hle.trans (Finset.min'_le SX _ (Finset.mem_image_of_mem _ (Finset.mem_univ (φ.1 v)))))))
  · let eInd := isoMapEdge φ.1 e
    have hSY : SY.Nonempty := ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ eInd)⟩
    have hd : δ ≤ SY.min' hSY := by dsimp only [δ]; split_ifs; exact min_le_right _ _
    exact (hδY eInd).choose_spec.2 (y' (induceEdge e)) ((hlt.2 e).trans_le ((min_le_left _ _).trans
      (hd.trans (Finset.min'_le SY _ (Finset.mem_image_of_mem _ (Finset.mem_univ eInd))))))

end BiBallDiscrepancyEngine

end SimpleGraph

end
