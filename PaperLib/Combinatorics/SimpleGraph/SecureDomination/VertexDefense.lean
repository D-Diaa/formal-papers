module

public import PaperLib.Combinatorics.Domination.Product
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite

import Mathlib.Tactic.FinCases

/-!
# Secure Domination in Graphs

Foundational theory of secure domination in simple graphs on canonical Mathlib `SimpleGraph`
carriers under standard Lean axioms.

A vertex `v ∉ D` is defended by `u ∈ D` if `u` is adjacent to `v` and replacing `u` by `v` in `D`
(forming `insert v (D \ {u})`) yields a dominating set. A dominating set `S` is a **secure
dominating set** if every vertex outside `S` is defended by at least one vertex in `S`. The
**secure domination number** $\gamma_s(G)$ of a finite graph `G` is the minimum cardinality of a
secure dominating set in `G`.

## Main declarations

- **External private neighborhoods**: `SimpleGraph.epn`, `SimpleGraph.epn_def`,
  `SimpleGraph.mem_epn`, `SimpleGraph.mem_epn_iff_unique_neighbor`, `SimpleGraph.epn_subset_sdiff`,
  `SimpleGraph.epn_eq_empty_of_notMem`, `SimpleGraph.epn_mono_left`,
  `SimpleGraph.epn_disjoint_of_ne`, `SimpleGraph.Iso.image_epn`.
- **Vertex defense**: `SimpleGraph.IsDefendedBy`, `SimpleGraph.isDefendedBy_def`,
  `SimpleGraph.isDefendedBy_iff`, `SimpleGraph.IsDefendedBy.mono`,
  `SimpleGraph.IsDominatingSet.isDefendedBy_iff_epn_subset_closedNeighborSet`,
  `SimpleGraph.IsDominatingSet.isDefendedBy_of_epn_eq_empty`, `SimpleGraph.IsDefended`,
  `SimpleGraph.isDefended_def`, `SimpleGraph.isDefended_iff`, `SimpleGraph.IsDefended.mono`,
  `SimpleGraph.IsDominatingSet.isDefended_of_epn_eq_empty`, `SimpleGraph.Iso.isDefended_iff`,
  `SimpleGraph.decidableIsDefendedCoe`.
- **Secure dominating sets**: `SimpleGraph.IsVertexSecureDominatingSet`,
  `SimpleGraph.isVertexSecureDominatingSet_def`, `SimpleGraph.isVertexSecureDominatingSet_iff`,
  `SimpleGraph.isVertexSecureDominatingSet_univ`,
  `SimpleGraph.isVertexSecureDominatingSet_empty_iff`,
  `SimpleGraph.IsVertexSecureDominatingSet.mono`,
  `SimpleGraph.IsDominatingSet.isVertexSecureDominatingSet_of_forall_epn_eq_empty`,
  `SimpleGraph.Iso.isVertexSecureDominatingSet_image_iff`,
  `SimpleGraph.decidableIsVertexSecureDominatingSetCoe`,
  `SimpleGraph.isVertexSecureDominatingSet_sum_iff`,
  `SimpleGraph.isVertexSecureDominatingSet_sigmaGraph_iff`.
- **Secure domination number**: `SimpleGraph.vertexSecureDominationNumber`,
  `SimpleGraph.vertexSecureDominationNumber_def`,
  `SimpleGraph.exists_isVertexSecureDominatingSet_card_eq_vertexSecureDominationNumber`,
  `SimpleGraph.dominationNumber_le_vertexSecureDominationNumber`,
  `SimpleGraph.Iso.vertexSecureDominationNumber_eq`,
  `SimpleGraph.vertexSecureDominationNumber_top`, `SimpleGraph.vertexSecureDominationNumber_bot`,
  `SimpleGraph.vertexSecureDominationNumber_sum`,
  `SimpleGraph.vertexSecureDominationNumber_sigmaGraph`,
  `SimpleGraph.vertexSecureDominationNumber_eq_sum_connectedComponents`.
- **Independent sets and complete multipartite graphs**:
  `SimpleGraph.IsIndepSet.isDominatingSet_of_maximal`,
  `SimpleGraph.IsMaximumIndepSet.isDominatingSet`, `SimpleGraph.dominationNumber_le_indepNum`,
  `SimpleGraph.IsMaximumIndepSet.epn_isClique`,
  `SimpleGraph.IsCompleteMultipartite.isVertexSecureDominatingSet_of_isMaximumIndepSet`,
  `SimpleGraph.IsCompleteMultipartite.vertexSecureDominationNumber_le_indepNum`.
- **Concrete witnesses**: `SimpleGraph.vertexSecureDominationNumber_cycleGraph_five`,
  `SimpleGraph.dominationNumber_lt_and_indepNum_lt_vertexSecureDominationNumber_cycleGraph_five`,
  `SimpleGraph.vertexSecureDominationNumber_completeBipartiteGraph_two_three`,
  `SimpleGraph.vertexSecureDominationNumber_sum_cycleGraph_five_top_fin_two`.
-/

public section

namespace SimpleGraph

/-! ### 1. External Private Neighborhoods -/

section Epn

variable {V W : Type*}

/-- The **external private neighborhood** $\mathrm{epn}(u, D)$ of `u` with respect to `D` in `G`:
all vertices outside `D` whose unique neighbor in `D` is `u`. -/
def epn (G : SimpleGraph V) (D : Set V) (u : V) : Set V :=
  {v | v ∉ D ∧ G.neighborSet v ∩ D = {u}}

/-- Definitional expansion of `SimpleGraph.epn`. -/
lemma epn_def (G : SimpleGraph V) (D : Set V) (u : V) :
    G.epn D u = {v | v ∉ D ∧ G.neighborSet v ∩ D = {u}} := by rfl

/-- Membership characterization for `SimpleGraph.epn`. -/
@[simp, grind =]
lemma mem_epn (G : SimpleGraph V) (D : Set V) (u v : V) :
    v ∈ G.epn D u ↔ v ∉ D ∧ G.neighborSet v ∩ D = {u} := Iff.rfl

/-- Elementwise unique-neighbor characterization of `SimpleGraph.epn`. -/
theorem mem_epn_iff_unique_neighbor (G : SimpleGraph V) (D : Set V) (u v : V) :
    v ∈ G.epn D u ↔ v ∉ D ∧ u ∈ D ∧ G.Adj v u ∧ ∀ w ∈ D, G.Adj v w → w = u := by
  rw [mem_epn, Set.eq_singleton_iff_unique_mem]
  simp only [Set.mem_inter_iff, mem_neighborSet, and_assoc]
  constructor
  · rintro ⟨hv, hvu, hu, huniq⟩
    exact ⟨hv, hu, hvu, fun w hw hvw ↦ huniq w ⟨hvw, hw⟩⟩
  · rintro ⟨hv, hu, hvu, huniq⟩
    exact ⟨hv, hvu, hu, fun w ⟨hvw, hw⟩ ↦ huniq w hw hvw⟩

/-- Every `D`-external private neighbor of `u` lies in `G.neighborSet u \ D`. -/
lemma epn_subset_sdiff (G : SimpleGraph V) (D : Set V) (u : V) :
    G.epn D u ⊆ G.neighborSet u \ D := by
  intro v hv
  rw [mem_epn_iff_unique_neighbor] at hv
  exact ⟨hv.2.2.1.symm, hv.1⟩

/-- If `u ∉ D`, then the external private neighborhood of `u` with respect to `D` is empty. -/
lemma epn_eq_empty_of_notMem (G : SimpleGraph V) {D : Set V} {u : V} (hu : u ∉ D) :
    G.epn D u = ∅ := by
  ext v
  simp only [mem_epn_iff_unique_neighbor, Set.mem_empty_iff_false, iff_false]
  intro h
  exact hu h.2.1

/-- Antitonicity of `epn` in `D` when `u ∈ D`. -/
lemma epn_mono_left (G : SimpleGraph V) {D D' : Set V} (hDD' : D ⊆ D') {u : V} (hu : u ∈ D) :
    G.epn D' u ⊆ G.epn D u := by
  intro v hv
  rw [mem_epn_iff_unique_neighbor] at hv ⊢
  exact ⟨fun hmem ↦ hv.1 (hDD' hmem), hu, hv.2.2.1, fun w hw hadj ↦ hv.2.2.2 w (hDD' hw) hadj⟩

/-- Distinct vertices have disjoint external private neighborhoods with respect to `D`. -/
lemma epn_disjoint_of_ne (G : SimpleGraph V) (D : Set V) {u₁ u₂ : V} (hne : u₁ ≠ u₂) :
    Disjoint (G.epn D u₁) (G.epn D u₂) := by
  rw [Set.disjoint_left]
  intro v h₁ h₂
  rw [mem_epn] at h₁ h₂
  have heq : ({u₁} : Set V) = {u₂} := h₁.2.symm.trans h₂.2
  exact hne (Set.singleton_injective heq)

/-- Graph isomorphisms preserve external private neighborhoods. -/
lemma Iso.image_epn {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (D : Set V) (u : V) :
    e '' G.epn D u = H.epn (e '' D) (e u) := by
  ext w
  rw [Set.mem_image]
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [mem_epn_iff_unique_neighbor] at hv ⊢
    refine ⟨fun ⟨x, hx, hxe⟩ ↦ hv.1 (e.injective hxe ▸ hx), ⟨u, hv.2.1, rfl⟩,
      e.map_adj_iff.mpr hv.2.2.1, ?_⟩
    rintro y ⟨x, hx, rfl⟩ hadj
    exact congrArg e (hv.2.2.2 x hx (e.map_adj_iff.mp hadj))
  · intro hw
    rw [mem_epn_iff_unique_neighbor] at hw
    obtain ⟨x, hx, hxe⟩ := hw.2.1
    have hxu : x = u := e.injective hxe
    subst hxu
    refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
    rw [mem_epn_iff_unique_neighbor]
    refine ⟨fun hmem ↦ hw.1 ⟨e.symm w, hmem, e.apply_symm_apply w⟩, hx,
      e.map_adj_iff.mp (by simpa using hw.2.2.1), ?_⟩
    intro z hz hadj
    exact e.injective (hw.2.2.2 (e z) ⟨z, hz, rfl⟩ (by simpa using e.map_adj_iff.mpr hadj))

end Epn

/-! ### 2. Vertex Defense -/

section Defense

variable {V W : Type*}

/-- A vertex `v ∉ D` is **defended by** `u ∈ D` in `G` if `G.Adj v u` and swapping `u` for `v`
(`insert v (D \ {u})`) still yields a dominating set of `G`. -/
def IsDefendedBy (G : SimpleGraph V) (D : Set V) (v u : V) : Prop :=
  v ∉ D ∧ u ∈ D ∧ G.Adj v u ∧ G.IsDominatingSet (insert v (D \ {u}))

/-- Definitional expansion of `SimpleGraph.IsDefendedBy`. -/
lemma isDefendedBy_def (G : SimpleGraph V) (D : Set V) (v u : V) :
    G.IsDefendedBy D v u =
      (v ∉ D ∧ u ∈ D ∧ G.Adj v u ∧ G.IsDominatingSet (insert v (D \ {u}))) := by rfl

/-- Logical characterization of `SimpleGraph.IsDefendedBy`. -/
@[grind =]
lemma isDefendedBy_iff (G : SimpleGraph V) (D : Set V) (v u : V) :
    G.IsDefendedBy D v u ↔
      v ∉ D ∧ u ∈ D ∧ G.Adj v u ∧ G.IsDominatingSet (insert v (D \ {u})) := Iff.rfl

lemma IsDefendedBy.not_mem {G : SimpleGraph V} {D : Set V} {v u : V}
    (h : G.IsDefendedBy D v u) : v ∉ D := h.1

lemma IsDefendedBy.mem {G : SimpleGraph V} {D : Set V} {v u : V}
    (h : G.IsDefendedBy D v u) : u ∈ D := h.2.1

lemma IsDefendedBy.adj {G : SimpleGraph V} {D : Set V} {v u : V}
    (h : G.IsDefendedBy D v u) : G.Adj v u := h.2.2.1

lemma IsDefendedBy.isDominatingSet_insert_sdiff {G : SimpleGraph V} {D : Set V} {v u : V}
    (h : G.IsDefendedBy D v u) : G.IsDominatingSet (insert v (D \ {u})) := h.2.2.2

/-- Monotonicity of `IsDefendedBy` under enlargement of `D` not capturing `v`. -/
lemma IsDefendedBy.mono {G : SimpleGraph V} {D D' : Set V} {v u : V}
    (h : G.IsDefendedBy D v u) (hDD' : D ⊆ D') (hv : v ∉ D') : G.IsDefendedBy D' v u := by
  refine ⟨hv, hDD' h.mem, h.adj, h.isDominatingSet_insert_sdiff.mono ?_⟩
  exact Set.insert_subset_insert (Set.sdiff_subset_sdiff_left hDD')

/-- Graph isomorphisms preserve and reflect `IsDefendedBy`. -/
lemma Iso.isDefendedBy_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (D : Set V) (v u : V) :
    H.IsDefendedBy (e '' D) (e v) (e u) ↔ G.IsDefendedBy D v u := by
  have himg : e '' insert v (D \ {u}) = insert (e v) ((e '' D) \ {e u}) := by
    rw [Set.image_insert_eq, Set.image_sdiff e.injective, Set.image_singleton]
  simp only [SimpleGraph.isDefendedBy_iff, e.injective.mem_set_image, e.map_adj_iff, ← himg,
    e.isDominatingSet_image_iff]

/-- Cockayne--Grobler--Grundlingh--Munganga--van Vuuren characterization of vertex defense:
if `D` dominates `G`, `v ∉ D`, `u ∈ D`, and `G.Adj v u`, then `u` defends `v` iff
`G.epn D u ⊆ G.closedNeighborSet v`. -/
theorem IsDominatingSet.isDefendedBy_iff_epn_subset_closedNeighborSet
    {G : SimpleGraph V} {D : Set V} (hD : G.IsDominatingSet D) {v u : V}
    (hv : v ∉ D) (hu : u ∈ D) (hadj : G.Adj v u) :
    G.IsDefendedBy D v u ↔ G.epn D u ⊆ G.closedNeighborSet v := by
  rw [isDefendedBy_iff]
  refine ⟨fun h w hw ↦ ?_, fun hsub ↦ ⟨hv, hu, hadj, fun w hw ↦ ?_⟩⟩
  · by_cases hwv : w = v
    · exact (G.mem_closedNeighborSet v w).mpr (Or.inl hwv)
    · rw [mem_epn_iff_unique_neighbor] at hw
      have hw_notMem : w ∉ insert v (D \ {u}) := by
        simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff, not_or, not_and]
        exact ⟨hwv, fun hmem _ ↦ hw.1 hmem⟩
      obtain ⟨z, hz, hadj_wz⟩ := h.2.2.2 w hw_notMem
      rcases hz with heq | ⟨hzD, hzu⟩
      · exact (G.mem_closedNeighborSet v w).mpr (Or.inr (heq ▸ hadj_wz.symm))
      · exact absurd (hw.2.2.2 z hzD hadj_wz) hzu
  · by_cases hwu : w = u
    · subst hwu
      exact ⟨v, Set.mem_insert v _, hadj.symm⟩
    · have hwv : w ≠ v := fun heq ↦ hw (by simp [heq])
      have hwD : w ∉ D := fun hmem ↦ hw (Set.mem_insert_of_mem v ⟨hmem, hwu⟩)
      classical
      by_cases hother : ∃ z ∈ D, z ≠ u ∧ G.Adj w z
      · obtain ⟨z, hzD, hzu, hadj_wz⟩ := hother
        exact ⟨z, Set.mem_insert_of_mem v ⟨hzD, hzu⟩, hadj_wz⟩
      · obtain ⟨z₀, hz₀D, hadj_wz₀⟩ := hD w hwD
        have hz₀u : z₀ = u := by
          by_contra hne
          exact hother ⟨z₀, hz₀D, hne, hadj_wz₀⟩
        rw [hz₀u] at hadj_wz₀
        have hw_epn : w ∈ G.epn D u := by
          rw [mem_epn_iff_unique_neighbor]
          refine ⟨hwD, hu, hadj_wz₀, fun z hzD hadj_wz ↦ ?_⟩
          by_contra hne
          exact hother ⟨z, hzD, hne, hadj_wz⟩
        have hw_closed := hsub hw_epn
        rw [mem_closedNeighborSet] at hw_closed
        rcases hw_closed with heq | hadj_vw
        · exact absurd heq hwv
        · exact ⟨v, Set.mem_insert v _, hadj_vw.symm⟩

/-- If `D` dominates `G` and `u ∈ D` is adjacent to `v ∉ D` with `G.epn D u = ∅`, then `u`
defends `v`. -/
theorem IsDominatingSet.isDefendedBy_of_epn_eq_empty {G : SimpleGraph V} {D : Set V}
    (hD : G.IsDominatingSet D) {v u : V} (hv : v ∉ D) (hu : u ∈ D) (hadj : G.Adj v u)
    (hepn : G.epn D u = ∅) : G.IsDefendedBy D v u :=
  (hD.isDefendedBy_iff_epn_subset_closedNeighborSet hv hu hadj).mpr (hepn ▸ Set.empty_subset _)

/-- A vertex `v` is **defended** with respect to `D` in `G` if some `u ∈ D` defends `v`. -/
def IsDefended (G : SimpleGraph V) (D : Set V) (v : V) : Prop :=
  ∃ u, G.IsDefendedBy D v u

/-- Definitional expansion of `SimpleGraph.IsDefended`. -/
lemma isDefended_def (G : SimpleGraph V) (D : Set V) (v : V) :
    G.IsDefended D v = ∃ u, G.IsDefendedBy D v u := by rfl

/-- Logical characterization of `SimpleGraph.IsDefended`. -/
@[simp, grind =]
lemma isDefended_iff (G : SimpleGraph V) (D : Set V) (v : V) :
    G.IsDefended D v ↔ ∃ u, G.IsDefendedBy D v u := Iff.rfl

lemma IsDefended.not_mem {G : SimpleGraph V} {D : Set V} {v : V} (h : G.IsDefended D v) :
    v ∉ D :=
  let ⟨_, hu⟩ := h
  hu.not_mem

/-- Monotonicity of `IsDefended` under enlargement of `D` not capturing `v`. -/
lemma IsDefended.mono {G : SimpleGraph V} {D D' : Set V} {v : V}
    (h : G.IsDefended D v) (hDD' : D ⊆ D') (hv : v ∉ D') : G.IsDefended D' v :=
  let ⟨u, hu⟩ := h
  ⟨u, hu.mono hDD' hv⟩

/-- If `D` dominates `G` and `u ∈ D` is adjacent to `v ∉ D` with `G.epn D u = ∅`, then `v` is
defended with respect to `D`. -/
theorem IsDominatingSet.isDefended_of_epn_eq_empty {G : SimpleGraph V} {D : Set V}
    (hD : G.IsDominatingSet D) {v u : V} (hv : v ∉ D) (hu : u ∈ D) (hadj : G.Adj v u)
    (hepn : G.epn D u = ∅) : G.IsDefended D v :=
  ⟨u, hD.isDefendedBy_of_epn_eq_empty hv hu hadj hepn⟩

/-- If `D` dominates `G` and every neighbor `u ∈ D` of `v ∉ D` has empty external private
neighborhood, then `v` is defended with respect to `D`. -/
theorem IsDominatingSet.isDefended_of_forall_epn_eq_empty {G : SimpleGraph V} {D : Set V}
    (hD : G.IsDominatingSet D) {v : V} (hv : v ∉ D)
    (hepn : ∀ u ∈ D, G.Adj v u → G.epn D u = ∅) : G.IsDefended D v := by
  obtain ⟨u, hu, hadj⟩ := hD v hv
  exact hD.isDefended_of_epn_eq_empty hv hu hadj (hepn u hu hadj)

/-- Graph isomorphisms preserve and reflect vertex defense. -/
lemma Iso.isDefended_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (D : Set V) (v : V) :
    H.IsDefended (e '' D) (e v) ↔ G.IsDefended D v := by
  simp only [SimpleGraph.isDefended_iff]
  exact (e.toEquiv.exists_congr fun u ↦ (e.isDefendedBy_iff D v u).symm).symm

/-- Decidability of `IsDefendedBy` for a finset in a finite decidable graph. -/
instance decidableIsDefendedByCoe [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) (v u : V) :
    Decidable (G.IsDefendedBy (S : Set V) v u) :=
  decidable_of_iff
    (v ∉ S ∧ u ∈ S ∧ G.Adj v u ∧ G.IsDominatingSet ((insert v (S.erase u) : Finset V) : Set V))
    (by
      rw [isDefendedBy_iff, Finset.mem_coe, Finset.mem_coe, Finset.coe_insert, Finset.coe_erase])

/-- Decidability of `IsDefended` for a finset in a finite decidable graph. -/
instance decidableIsDefendedCoe [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) (v : V) : Decidable (G.IsDefended (S : Set V) v) :=
  decidable_of_iff (∃ u ∈ S, G.IsDefendedBy (S : Set V) v u) <| by
    rw [isDefended_iff]
    exact ⟨fun ⟨u, _, hu⟩ ↦ ⟨u, hu⟩, fun ⟨u, hu⟩ ↦ ⟨u, hu.mem, hu⟩⟩

end Defense

/-! ### 3. Secure Dominating Sets and Disjoint Sums -/

section SecureDominatingSet

variable {V W : Type*}

/-- A set of vertices `S` is a **secure dominating set** of `G` if `S` dominates `G` and every
vertex outside `S` is defended with respect to `S`. -/
def IsVertexSecureDominatingSet (G : SimpleGraph V) (S : Set V) : Prop :=
  G.IsDominatingSet S ∧ ∀ v ∉ S, G.IsDefended S v

/-- Definitional expansion of `SimpleGraph.IsVertexSecureDominatingSet`. -/
lemma isVertexSecureDominatingSet_def (G : SimpleGraph V) (S : Set V) :
    G.IsVertexSecureDominatingSet S = (G.IsDominatingSet S ∧ ∀ v ∉ S, G.IsDefended S v) := by rfl

/-- Logical characterization of `SimpleGraph.IsVertexSecureDominatingSet`. -/
@[grind =]
lemma isVertexSecureDominatingSet_iff (G : SimpleGraph V) (S : Set V) :
    G.IsVertexSecureDominatingSet S ↔ G.IsDominatingSet S ∧ ∀ v ∉ S, G.IsDefended S v := Iff.rfl

@[simp]
lemma isVertexSecureDominatingSet_univ (G : SimpleGraph V)
    : G.IsVertexSecureDominatingSet Set.univ :=
  ⟨G.isDominatingSet_univ, fun _ hv ↦ absurd (Set.mem_univ _) hv⟩

@[simp]
lemma isVertexSecureDominatingSet_empty_iff (G : SimpleGraph V) :
    G.IsVertexSecureDominatingSet ∅ ↔ IsEmpty V :=
  ⟨fun h ↦ (G.isDominatingSet_empty_iff).mp h.1,
    fun _ ↦ ⟨(G.isDominatingSet_empty_iff).mpr ‹_›, fun v ↦ isEmptyElim v⟩⟩

lemma IsVertexSecureDominatingSet.isDominatingSet {G : SimpleGraph V} {S : Set V}
    (hS : G.IsVertexSecureDominatingSet S) : G.IsDominatingSet S := hS.1

lemma IsVertexSecureDominatingSet.isDefended {G : SimpleGraph V} {S : Set V}
    (hS : G.IsVertexSecureDominatingSet S) {v : V} (hv : v ∉ S) : G.IsDefended S v :=
  hS.2 v hv

/-- Any superset of a secure dominating set is a secure dominating set. -/
lemma IsVertexSecureDominatingSet.mono {G : SimpleGraph V} {S T : Set V}
    (hS : G.IsVertexSecureDominatingSet S) (hST : S ⊆ T) : G.IsVertexSecureDominatingSet T :=
  ⟨hS.isDominatingSet.mono hST, fun _ hv ↦ (hS.isDefended fun h ↦ hv (hST h)).mono hST hv⟩

/-- Spanning supergraphs preserve secure dominating sets. -/
lemma IsVertexSecureDominatingSet.of_le {G H : SimpleGraph V} {S : Set V}
    (hS : G.IsVertexSecureDominatingSet S) (hGH : G ≤ H) : H.IsVertexSecureDominatingSet S :=
  ⟨hS.isDominatingSet.of_le hGH, fun v hv ↦ by
    obtain ⟨u, hvn, hu, hadj, hdom⟩ := hS.isDefended hv
    exact ⟨u, hvn, hu, hGH hadj, hdom.of_le hGH⟩⟩

/-- If `S` dominates `G` and every vertex in `S` has empty external private neighborhood, then `S`
is a secure dominating set of `G`. -/
theorem IsDominatingSet.isVertexSecureDominatingSet_of_forall_epn_eq_empty {G : SimpleGraph V}
    {S : Set V} (hS : G.IsDominatingSet S) (hepn : ∀ u ∈ S, G.epn S u = ∅) :
    G.IsVertexSecureDominatingSet S :=
  ⟨hS, fun _ hv ↦ hS.isDefended_of_forall_epn_eq_empty hv fun u hu _ ↦ hepn u hu⟩

/-- Graph isomorphisms preserve and reflect secure dominating sets. -/
lemma Iso.isVertexSecureDominatingSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (S : Set V) :
    H.IsVertexSecureDominatingSet (e '' S) ↔ G.IsVertexSecureDominatingSet S := by
  simp only [isVertexSecureDominatingSet_iff, e.isDominatingSet_image_iff]
  refine and_congr_right fun _ ↦ ⟨fun h v hv ↦ ?_, fun h w hw ↦ ?_⟩
  · exact (e.isDefended_iff S v).mp (h (e v) fun ⟨x, hx, hxe⟩ ↦ hv (e.injective hxe ▸ hx))
  · have hmem : e.symm w ∉ S := fun hmem ↦ hw ⟨e.symm w, hmem, e.apply_symm_apply w⟩
    simpa using (e.isDefended_iff S (e.symm w)).mpr (h (e.symm w) hmem)

/-- Decidability of secure domination for a finset in a finite decidable graph. -/
instance decidableIsVertexSecureDominatingSetCoe [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) : Decidable (G.IsVertexSecureDominatingSet (S : Set V)) :=
  decidable_of_iff (G.IsDominatingSet (S : Set V) ∧ ∀ v : V, v ∉ S → G.IsDefended (S : Set V) v)
    (by simp [isVertexSecureDominatingSet_iff])

/-- Positive witness for `SimpleGraph.IsVertexSecureDominatingSet`: `Set.univ` is securely
dominating
and nontrivial on any nontrivial vertex type. -/
theorem exists_isVertexSecureDominatingSet_nontrivial [Nontrivial V] (G : SimpleGraph V) :
    ∃ S : Set V, S.Nontrivial ∧ G.IsVertexSecureDominatingSet S :=
  ⟨Set.univ, let ⟨x, y, hxy⟩ := exists_pair_ne V; ⟨x, trivial, y, trivial, hxy⟩,
    G.isVertexSecureDominatingSet_univ⟩

/-- Negative witness for `SimpleGraph.IsVertexSecureDominatingSet`: `∅` is never securely dominating
on
a nontrivial vertex type. -/
theorem exists_not_isVertexSecureDominatingSet_nontrivial [Nontrivial V] (G : SimpleGraph V) :
    ∃ S : Set V, ¬ G.IsVertexSecureDominatingSet S := ⟨∅, by simp [not_isEmpty_of_nonempty]⟩

private lemma preimage_inl_insert_sdiff_inl (S : Set (V ⊕ W)) (v u : V) :
    Sum.inl ⁻¹' insert (.inl v) (S \ {.inl u}) = insert v ((Sum.inl ⁻¹' S) \ {u}) := by
  ext x; simp

private lemma preimage_inr_insert_sdiff_inl (S : Set (V ⊕ W)) (v u : V) :
    Sum.inr ⁻¹' insert (.inl v) (S \ {.inl u}) = Sum.inr ⁻¹' S := by
  ext y; simp

private lemma preimage_inl_insert_sdiff_inr (S : Set (V ⊕ W)) (v u : W) :
    Sum.inl ⁻¹' insert (.inr v) (S \ {.inr u}) = Sum.inl ⁻¹' S := by
  ext x; simp

private lemma preimage_inr_insert_sdiff_inr (S : Set (V ⊕ W)) (v u : W) :
    Sum.inr ⁻¹' insert (.inr v) (S \ {.inr u}) = insert v ((Sum.inr ⁻¹' S) \ {u}) := by
  ext y; simp

/-- A vertex set `S` securely dominates `G ⊕g H` iff its left and right preimages securely
dominate `G` and `H`. -/
@[simp]
theorem isVertexSecureDominatingSet_sum_iff (G : SimpleGraph V) (H : SimpleGraph W)
    (S : Set (V ⊕ W)) :
    (G ⊕g H).IsVertexSecureDominatingSet S ↔
      G.IsVertexSecureDominatingSet (Sum.inl ⁻¹' S) ∧
        H.IsVertexSecureDominatingSet (Sum.inr ⁻¹' S) := by
  simp only [isVertexSecureDominatingSet_iff, isDominatingSet_sum_iff]
  refine ⟨fun ⟨⟨hG, hH⟩, hdef⟩ ↦ ⟨⟨hG, fun v hv ↦ ?_⟩, ⟨hH, fun w hw ↦ ?_⟩⟩,
    fun ⟨⟨hG, hdefG⟩, ⟨hH, hdefH⟩⟩ ↦ ⟨⟨hG, hH⟩, fun x hx ↦ ?_⟩⟩
  · obtain ⟨y, _, hyS, hadj, hdom⟩ := hdef (.inl v) hv
    rcases y with u | u
    · refine ⟨u, hv, hyS, sum_adj_inl.mp hadj, ?_⟩
      simpa [preimage_inl_insert_sdiff_inl] using ((G.isDominatingSet_sum_iff H _).mp hdom).1
    · simp at hadj
  · obtain ⟨y, _, hyS, hadj, hdom⟩ := hdef (.inr w) hw
    rcases y with u | u
    · simp at hadj
    · refine ⟨u, hw, hyS, sum_adj_inr.mp hadj, ?_⟩
      simpa [preimage_inr_insert_sdiff_inr] using ((G.isDominatingSet_sum_iff H _).mp hdom).2
  · rcases x with v | w
    · obtain ⟨u, _, huS, hadj, hdom⟩ := hdefG v hx
      refine ⟨.inl u, hx, huS, sum_adj_inl.mpr hadj, (G.isDominatingSet_sum_iff H _).mpr ⟨?_, ?_⟩⟩
      · simpa [preimage_inl_insert_sdiff_inl] using hdom
      · simpa [preimage_inr_insert_sdiff_inl] using hH
    · obtain ⟨u, _, huS, hadj, hdom⟩ := hdefH w hx
      refine ⟨.inr u, hx, huS, sum_adj_inr.mpr hadj, (G.isDominatingSet_sum_iff H _).mpr ⟨?_, ?_⟩⟩
      · simpa [preimage_inl_insert_sdiff_inr] using hG
      · simpa [preimage_inr_insert_sdiff_inr] using hdom

private lemma preimage_inl_coe_disjSum (s : Finset V) (t : Finset W) :
    Sum.inl ⁻¹' ((s.disjSum t : Finset (V ⊕ W)) : Set (V ⊕ W)) = (s : Set V) := by ext; simp

private lemma preimage_inr_coe_disjSum (s : Finset V) (t : Finset W) :
    Sum.inr ⁻¹' ((s.disjSum t : Finset (V ⊕ W)) : Set (V ⊕ W)) = (t : Set W) := by ext; simp

private lemma preimage_inl_coe_finset (S : Finset (V ⊕ W)) :
    Sum.inl ⁻¹' (S : Set (V ⊕ W)) = (S.toLeft : Set V) := by ext; simp

private lemma preimage_inr_coe_finset (S : Finset (V ⊕ W)) :
    Sum.inr ⁻¹' (S : Set (V ⊕ W)) = (S.toRight : Set W) := by ext; simp

/-- A disjoint-sum finset `s.disjSum t` securely dominates `G ⊕g H` iff `s` securely dominates
`G` and `t` securely dominates `H`. -/
lemma isVertexSecureDominatingSet_sum_disjSum_iff (G : SimpleGraph V) (H : SimpleGraph W)
    (s : Finset V) (t : Finset W) :
    (G ⊕g H).IsVertexSecureDominatingSet ((s.disjSum t : Finset (V ⊕ W)) : Set (V ⊕ W)) ↔
      G.IsVertexSecureDominatingSet (s : Set V) ∧ H.IsVertexSecureDominatingSet (t : Set W) := by
  rw [isVertexSecureDominatingSet_sum_iff, preimage_inl_coe_disjSum, preimage_inr_coe_disjSum]

private lemma preimage_sigmaMk_insert_sdiff_self {ι : Type*} {U : ι → Type*}
    (S : Set (Σ i, U i)) (i : ι) (v u : U i) :
    Sigma.mk i ⁻¹' insert ⟨i, v⟩ (S \ {⟨i, u⟩}) = insert v ((Sigma.mk i ⁻¹' S) \ {u}) := by
  ext x; simp

private lemma preimage_sigmaMk_insert_sdiff_of_ne {ι : Type*} {U : ι → Type*}
    (S : Set (Σ i, U i)) {i j : ι} (hij : i ≠ j) (v u : U i) :
    Sigma.mk j ⁻¹' insert ⟨i, v⟩ (S \ {⟨i, u⟩}) = Sigma.mk j ⁻¹' S := by
  ext x; simp [hij.symm]

/-- A vertex set `S` securely dominates `sigmaGraph G` iff for every index `i`,
`Sigma.mk i ⁻¹' S` securely dominates `G i`. -/
@[simp]
theorem isVertexSecureDominatingSet_sigmaGraph_iff {ι : Type*} {U : ι → Type*}
    (G : ∀ i, SimpleGraph (U i)) (S : Set (Σ i, U i)) :
    (sigmaGraph G).IsVertexSecureDominatingSet S ↔
      ∀ i, (G i).IsVertexSecureDominatingSet (Sigma.mk i ⁻¹' S) := by
  simp only [isVertexSecureDominatingSet_iff, isDominatingSet_sigmaGraph_iff]
  refine ⟨fun ⟨hdom, hdef⟩ i ↦ ⟨hdom i, fun v hv ↦ ?_⟩,
    fun h ↦ ⟨fun i ↦ (h i).1, fun ⟨i, v⟩ hx ↦ ?_⟩⟩
  · obtain ⟨⟨j, u⟩, _, hyS, hadj, hdom'⟩ := hdef ⟨i, v⟩ hv
    obtain ⟨rfl, hadj'⟩ := (sigmaGraph_adj_mk G v u).mp hadj
    refine ⟨u, hv, hyS, hadj', ?_⟩
    simpa [preimage_sigmaMk_insert_sdiff_self] using
      ((isDominatingSet_sigmaGraph_iff G _).mp hdom') i
  · obtain ⟨u, _, huS, hadj, hdom'⟩ := (h i).2 v hx
    refine ⟨⟨i, u⟩, hx, huS, (sigmaGraph_adj_mk_mk G v u).mpr hadj,
      (isDominatingSet_sigmaGraph_iff G _).mpr fun j ↦ ?_⟩
    by_cases hij : i = j
    · subst hij
      simpa [preimage_sigmaMk_insert_sdiff_self] using hdom'
    · simpa [preimage_sigmaMk_insert_sdiff_of_ne S hij] using (h j).1

private lemma preimage_sigmaMk_coe_finset {ι : Type*} {U : ι → Type*}
    (S : Finset (Σ i, U i)) (i : ι) :
    Sigma.mk i ⁻¹' (S : Set (Σ i, U i)) =
      ((S.preimage (Sigma.mk i) sigma_mk_injective.injOn : Finset (U i)) : Set (U i)) := by
  ext; simp

private lemma preimage_sigmaMk_coe_sigma {ι : Type*} [Fintype ι] {U : ι → Type*}
    (f : ∀ i, Finset (U i)) (i : ι) :
    Sigma.mk i ⁻¹' ((Finset.univ.sigma f : Finset (Σ i, U i)) : Set (Σ i, U i)) =
      (f i : Set (U i)) := by
  ext; simp

end SecureDominatingSet

/-! ### 4. Secure Domination Number and Connected-Component Additivity -/

section SecureDominationNumber

variable {V W : Type*}

/-- The **secure domination number** $\gamma_s(G)$ of a finite graph `G`: the minimum cardinality
of a secure dominating set in `G`. Because `Finset.univ` is always securely dominating, the infimum
is taken over a nonempty set of natural numbers. -/
noncomputable def vertexSecureDominationNumber [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {k | k ≤ Fintype.card V ∧ ∃ S : Finset V, G.IsVertexSecureDominatingSet (S : Set V) ∧
    S.card = k}

/-- Definitional expansion of `SimpleGraph.vertexSecureDominationNumber`. -/
lemma vertexSecureDominationNumber_def [Fintype V] (G : SimpleGraph V) :
    G.vertexSecureDominationNumber =
      sInf {k | ∃ S : Finset V, G.IsVertexSecureDominatingSet (S : Set V) ∧ S.card = k} := by
  rw [vertexSecureDominationNumber]
  congr 1; ext k
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨S, hS, hc⟩ ↦ ⟨hc ▸ S.card_le_univ, S, hS, hc⟩⟩

/-- Every finite graph admits a secure dominating finset achieving its secure domination
number. -/
theorem exists_isVertexSecureDominatingSet_card_eq_vertexSecureDominationNumber [Fintype V]
    (G : SimpleGraph V) :
    ∃ S : Finset V, G.IsVertexSecureDominatingSet (S : Set V) ∧
      S.card = G.vertexSecureDominationNumber := by
  rw [vertexSecureDominationNumber_def]
  exact Nat.sInf_mem
    (s := {k | ∃ S : Finset V, G.IsVertexSecureDominatingSet (S : Set V) ∧ S.card = k})
    ⟨Fintype.card V, Finset.univ, by simp, Finset.card_univ⟩

lemma vertexSecureDominationNumber_le_of_isVertexSecureDominatingSet [Fintype V] {G : SimpleGraph V}
    {S : Finset V} (hS : G.IsVertexSecureDominatingSet (S : Set V)) :
    G.vertexSecureDominationNumber ≤ S.card := by
  rw [vertexSecureDominationNumber_def]
  exact Nat.sInf_le ⟨S, hS, rfl⟩

/-- The domination number never exceeds the secure domination number: $\gamma(G) \le \gamma_s(G)$.
-/
theorem dominationNumber_le_vertexSecureDominationNumber [Fintype V] (G : SimpleGraph V) :
    G.dominationNumber ≤ G.vertexSecureDominationNumber := by
  obtain ⟨S, hS, hcard⟩ := G.exists_isVertexSecureDominatingSet_card_eq_vertexSecureDominationNumber
  exact (G.dominationNumber_le_of_isDominatingSet hS.isDominatingSet).trans_eq hcard

lemma vertexSecureDominationNumber_le_card [Fintype V] (G : SimpleGraph V) :
    G.vertexSecureDominationNumber ≤ Fintype.card V :=
  (G.vertexSecureDominationNumber_le_of_isVertexSecureDominatingSet (S := Finset.univ)
    (by simp)).trans_eq Finset.card_univ

lemma one_le_vertexSecureDominationNumber_of_nonempty [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ G.vertexSecureDominationNumber :=
  G.one_le_dominationNumber_of_nonempty.trans G.dominationNumber_le_vertexSecureDominationNumber

@[simp]
lemma vertexSecureDominationNumber_of_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V) :
    G.vertexSecureDominationNumber = 0 :=
  Nat.eq_zero_of_le_zero (G.vertexSecureDominationNumber_le_card.trans_eq Fintype.card_eq_zero)

@[grind =]
lemma vertexSecureDominationNumber_eq_zero_iff [Fintype V] (G : SimpleGraph V) :
    G.vertexSecureDominationNumber = 0 ↔ IsEmpty V :=
  ⟨fun h ↦ not_nonempty_iff.mp fun _ ↦ by
    have := G.one_le_vertexSecureDominationNumber_of_nonempty
    omega,
    fun _ ↦ G.vertexSecureDominationNumber_of_isEmpty⟩

/-- Graph isomorphisms preserve the secure domination number. -/
lemma Iso.vertexSecureDominationNumber_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    G.vertexSecureDominationNumber = H.vertexSecureDominationNumber := by
  rw [vertexSecureDominationNumber_def, vertexSecureDominationNumber_def]
  congr 1; ext k
  refine ⟨fun ⟨S, hS, hc⟩ ↦ ⟨S.map e.toEquiv.toEmbedding, ?_, by simpa using hc⟩,
    fun ⟨T, hT, hc⟩ ↦ ⟨T.map e.symm.toEquiv.toEmbedding, ?_, by simpa using hc⟩⟩
  · simpa [Finset.coe_map] using (e.isVertexSecureDominatingSet_image_iff (S : Set V)).mpr hS
  · simpa [Finset.coe_map] using (e.symm.isVertexSecureDominatingSet_image_iff (T : Set W)).mpr hT

/-- Every nonempty finite complete graph has secure domination number `1`. -/
@[simp]
theorem vertexSecureDominationNumber_top [Fintype V] [Nonempty V] :
    (⊤ : SimpleGraph V).vertexSecureDominationNumber = 1 := by
  refine le_antisymm ?_ (⊤ : SimpleGraph V).one_le_vertexSecureDominationNumber_of_nonempty
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hsec : (⊤ : SimpleGraph V).IsVertexSecureDominatingSet (({v₀} : Finset V) : Set V) := by
    rw [isVertexSecureDominatingSet_iff]
    refine ⟨fun u hu ↦ ⟨v₀, by simp, by simpa using hu⟩, fun u hu ↦ ?_⟩
    refine ⟨v₀, hu, by simp, by simpa using hu, fun w hw ↦ ?_⟩
    have hwu : w ≠ u := fun heq ↦ hw (heq ▸ Set.mem_insert _ _)
    exact ⟨u, Set.mem_insert _ _, hwu⟩
  exact ((⊤ : SimpleGraph V).vertexSecureDominationNumber_le_of_isVertexSecureDominatingSet
  hsec).trans_eq
    (Finset.card_singleton v₀)

/-- Every finite edgeless graph has secure domination number equal to its vertex count. -/
@[simp]
theorem vertexSecureDominationNumber_bot [Fintype V] :
    (⊥ : SimpleGraph V).vertexSecureDominationNumber = Fintype.card V := by
  refine le_antisymm (⊥ : SimpleGraph V).vertexSecureDominationNumber_le_card ?_
  obtain ⟨S, hS, hcard⟩ :=
    (⊥ : SimpleGraph V).exists_isVertexSecureDominatingSet_card_eq_vertexSecureDominationNumber
  have huniv : S = Finset.univ := Finset.eq_univ_iff_forall.mpr fun u ↦ by
    by_contra hu
    obtain ⟨v, _, hadj⟩ := hS.isDominatingSet u hu
    exact (bot_adj u v).mp hadj
  rw [← hcard, huniv, Finset.card_univ]

/-- The secure domination number is additive over binary disjoint sums:
$\gamma_s(G \oplus H) = \gamma_s(G) + \gamma_s(H)$. -/
theorem vertexSecureDominationNumber_sum [Fintype V] [Fintype W] (G : SimpleGraph V)
    (H : SimpleGraph W) :
    (G ⊕g H).vertexSecureDominationNumber =
      G.vertexSecureDominationNumber + H.vertexSecureDominationNumber := by
  refine le_antisymm ?_ ?_
  · obtain ⟨S₁, hS₁, hcard₁⟩ :=
    G.exists_isVertexSecureDominatingSet_card_eq_vertexSecureDominationNumber
    obtain ⟨S₂, hS₂, hcard₂⟩ :=
      H.exists_isVertexSecureDominatingSet_card_eq_vertexSecureDominationNumber
    have hsec :
        (G ⊕g H).IsVertexSecureDominatingSet ((S₁.disjSum S₂ : Finset (V ⊕ W)) : Set (V ⊕ W)) :=
      (G.isVertexSecureDominatingSet_sum_disjSum_iff H S₁ S₂).mpr ⟨hS₁, hS₂⟩
    exact ((G ⊕g H).vertexSecureDominationNumber_le_of_isVertexSecureDominatingSet hsec).trans_eq
      (by rw [Finset.card_disjSum, hcard₁, hcard₂])
  · obtain ⟨S, hS, hcard⟩ :=
    (G ⊕g H).exists_isVertexSecureDominatingSet_card_eq_vertexSecureDominationNumber
    have hLR := (G.isVertexSecureDominatingSet_sum_iff H (S : Set (V ⊕ W))).mp hS
    rw [preimage_inl_coe_finset, preimage_inr_coe_finset] at hLR
    have h₁ := G.vertexSecureDominationNumber_le_of_isVertexSecureDominatingSet hLR.1
    have h₂ := H.vertexSecureDominationNumber_le_of_isVertexSecureDominatingSet hLR.2
    rw [← hcard, ← Finset.card_toLeft_add_card_toRight (u := S)]
    exact Nat.add_le_add h₁ h₂

/-- The secure domination number is additive over finite indexed disjoint unions:
$\gamma_s(\bigsqcup_i G_i) = \sum_i \gamma_s(G_i)$. -/
theorem vertexSecureDominationNumber_sigmaGraph {ι : Type*} [Fintype ι] {U : ι → Type*}
    [∀ i, Fintype (U i)] (G : ∀ i, SimpleGraph (U i)) :
    (sigmaGraph G).vertexSecureDominationNumber = ∑ i : ι, (G i).vertexSecureDominationNumber := by
  refine le_antisymm ?_ ?_
  · classical
    choose f hf hcard using
      fun i ↦ (G i).exists_isVertexSecureDominatingSet_card_eq_vertexSecureDominationNumber
    have hsec : (sigmaGraph G).IsVertexSecureDominatingSet
        ((Finset.univ.sigma f : Finset (Σ i, U i)) : Set (Σ i, U i)) :=
      (isVertexSecureDominatingSet_sigmaGraph_iff G _).mpr fun i ↦ by
        rw [preimage_sigmaMk_coe_sigma]
        exact hf i
    exact ((sigmaGraph G).vertexSecureDominationNumber_le_of_isVertexSecureDominatingSet
    hsec).trans_eq <| by
      simp [Finset.card_sigma, hcard]
  · obtain ⟨S, hS, hcard⟩ :=
      (sigmaGraph G).exists_isVertexSecureDominatingSet_card_eq_vertexSecureDominationNumber
    have hfib := (isVertexSecureDominatingSet_sigmaGraph_iff G (S : Set (Σ i, U i))).mp hS
    have hle : ∀ i, (G i).vertexSecureDominationNumber ≤
        (S.preimage (Sigma.mk i) sigma_mk_injective.injOn).card := fun i ↦ by
      have hi := hfib i
      rw [preimage_sigmaMk_coe_finset] at hi
      exact (G i).vertexSecureDominationNumber_le_of_isVertexSecureDominatingSet hi
    have hsum : (Finset.univ.sigma fun i ↦
        S.preimage (Sigma.mk i) sigma_mk_injective.injOn) = S := Finset.coe_injective <| by
      rw [Finset.coe_sigma]; ext ⟨i, u⟩; simp
    calc
      ∑ i : ι, (G i).vertexSecureDominationNumber
          ≤ ∑ i : ι, (S.preimage (Sigma.mk i) sigma_mk_injective.injOn).card :=
        Finset.sum_le_sum fun i _ ↦ hle i
      _ = (Finset.univ.sigma fun i ↦
            S.preimage (Sigma.mk i) sigma_mk_injective.injOn).card :=
        (Finset.card_sigma _ _).symm
      _ = S.card := by rw [hsum]
      _ = (sigmaGraph G).vertexSecureDominationNumber := hcard

/-- The secure domination number of a finite graph equals the sum of the secure domination numbers
of its connected components. -/
theorem vertexSecureDominationNumber_eq_sum_connectedComponents [Fintype V] (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] [∀ c : G.ConnectedComponent, Fintype c.supp] :
    G.vertexSecureDominationNumber =
      ∑ c : G.ConnectedComponent, (G.induce c.supp).vertexSecureDominationNumber := by
  rw [G.connectedComponentSigmaIso.vertexSecureDominationNumber_eq,
    vertexSecureDominationNumber_sigmaGraph]
  rfl

/-- Connected-component additivity of `vertexSecureDominationNumber` stated via
`ConnectedComponent.toSimpleGraph`. -/
theorem vertexSecureDominationNumber_eq_sum_toSimpleGraph [Fintype V] (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] [∀ c : G.ConnectedComponent, Fintype c] :
    G.vertexSecureDominationNumber =
      ∑ c : G.ConnectedComponent, c.toSimpleGraph.vertexSecureDominationNumber :=
  by rw [G.connectedComponentSigmaIso.vertexSecureDominationNumber_eq,
    vertexSecureDominationNumber_sigmaGraph]

end SecureDominationNumber

/-! ### 5. Independent Sets, Private Cliques, and Complete Multipartite Graphs -/

section IndependenceAndMultipartite

variable {V : Type*}

/-- Every maximal independent set in a simple graph is a dominating set. -/
theorem IsIndepSet.isDominatingSet_of_maximal {G : SimpleGraph V} {I : Set V}
    (hI : Maximal G.IsIndepSet I) : G.IsDominatingSet I := by
  intro v hv
  by_contra! hno
  have hind : G.IsIndepSet (insert v I) := by
    intro x hx y hy hxy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact absurd rfl hxy
    · exact hno y hy
    · exact fun hadj ↦ hno x hx hadj.symm
    · exact hI.prop hx hy hxy
  exact hv (hI.le_of_ge hind (Set.subset_insert v I) (Set.mem_insert v I))

/-- Every maximum independent set in a finite graph is a dominating set. -/
theorem IsMaximumIndepSet.isDominatingSet [Finite V] {G : SimpleGraph V} {I : Finset V}
    (hI : G.IsMaximumIndepSet I) : G.IsDominatingSet (I : Set V) :=
  IsIndepSet.isDominatingSet_of_maximal hI.isMaximalIndepSet

/-- For any maximum independent set `I` of a finite graph `G` and any vertex `u`, the external
private neighborhood `G.epn (I : Set V) u` is a clique in `G`. -/
theorem IsMaximumIndepSet.epn_isClique [Finite V] {G : SimpleGraph V} {I : Finset V}
    (hI : G.IsMaximumIndepSet I) (u : V) : G.IsClique (G.epn (I : Set V) u) := by
  classical
  intro x hx y hy hxy
  by_contra hnadj
  rw [mem_epn_iff_unique_neighbor] at hx hy
  have huI : u ∈ I := hx.2.1
  have hI' : G.IsIndepSet ((insert x (insert y (I.erase u)) : Finset V) : Set V) := by
    intro a ha b hb hab
    simp only [Finset.coe_insert, Finset.coe_erase, Set.mem_insert_iff, Set.mem_sdiff,
      Finset.mem_coe, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | ⟨haI, hau⟩ <;> rcases hb with rfl | rfl | ⟨hbI, hbu⟩
    · exact absurd rfl hab
    · exact hnadj
    · exact fun hadj ↦ hbu (hx.2.2.2 b hbI hadj)
    · exact fun hadj ↦ hnadj hadj.symm
    · exact absurd rfl hab
    · exact fun hadj ↦ hbu (hy.2.2.2 b hbI hadj)
    · exact fun hadj ↦ hau (hx.2.2.2 a haI hadj.symm)
    · exact fun hadj ↦ hau (hy.2.2.2 a haI hadj.symm)
    · exact hI.isIndepSet haI hbI hab
  have hcard : (insert x (insert y (I.erase u))).card = I.card + 1 := by
    have hxI : x ∉ I := hx.1
    have hyI : y ∉ I := hy.1
    have hx_not : x ∉ insert y (I.erase u) := by simp [hxy, hxI]
    have hy_not : y ∉ I.erase u := by simp [hyI]
    rw [Finset.card_insert_of_notMem hx_not, Finset.card_insert_of_notMem hy_not,
      Finset.card_erase_of_mem huI]
    have hpos : 0 < I.card := Finset.card_pos.mpr ⟨u, huI⟩
    omega
  have hle := hI.maximum _ hI'
  omega

private lemma isCompleteMultipartite_adj_of_notMem [Finite V] {G : SimpleGraph V}
    (hG : G.IsCompleteMultipartite) {I : Finset V} (hI : G.IsMaximumIndepSet I)
    {v u : V} (hv : v ∉ I) (hu : u ∈ I) : G.Adj v u := by
  by_contra hnadj
  have hind : G.IsIndepSet (insert v (I : Set V)) := by
    intro a ha b hb hab
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact absurd rfl hab
    · by_cases hbu : b = u
      · exact hbu ▸ hnadj
      · exact hG.trans a u b hnadj (hI.isIndepSet hu hb (Ne.symm hbu))
    · by_cases hau : a = u
      · exact fun hadj ↦ hnadj (hau ▸ hadj.symm)
      · exact fun hadj ↦ hG.trans b u a (fun h ↦ hnadj h)
          (hI.isIndepSet hu ha (Ne.symm hau)) hadj.symm
    · exact hI.isIndepSet ha hb hab
  exact hv (hI.isMaximalIndepSet.le_of_ge hind (Set.subset_insert v _) (Set.mem_insert v _))

/-- In any finite complete multipartite graph, every maximum independent set is a secure
dominating set. -/
theorem IsCompleteMultipartite.isVertexSecureDominatingSet_of_isMaximumIndepSet [Finite V]
    {G : SimpleGraph V} (hG : G.IsCompleteMultipartite) {I : Finset V}
    (hI : G.IsMaximumIndepSet I) : G.IsVertexSecureDominatingSet (I : Set V) := by
  rw [isVertexSecureDominatingSet_iff]
  refine ⟨hI.isDominatingSet, fun v hv ↦ ?_⟩
  have hvI : v ∉ I := by simpa using hv
  have hI_ne : I.Nonempty := by
    classical
    have h1 : ({v} : Finset V).card ≤ I.card := hI.maximum {v} (by simp [IsIndepSet])
    rw [Finset.card_singleton] at h1
    exact Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one h1)
  obtain ⟨u, hu⟩ := hI_ne
  refine ⟨u, hv, hu, isCompleteMultipartite_adj_of_notMem hG hI hvI hu, fun w hw ↦ ?_⟩
  by_cases hwu : w = u
  · subst hwu
    exact ⟨v, Set.mem_insert v _, (isCompleteMultipartite_adj_of_notMem hG hI hvI hu).symm⟩
  · have hwv : w ≠ v := fun heq ↦ hw (by simp [heq])
    have hwI : w ∉ I := fun hmem ↦ hw (Set.mem_insert_of_mem v ⟨hmem, hwu⟩)
    classical
    by_cases hother : ∃ u' ∈ I, u' ≠ u
    · obtain ⟨u', hu'I, hu'u⟩ := hother
      exact ⟨u', Set.mem_insert_of_mem v ⟨hu'I, hu'u⟩,
        isCompleteMultipartite_adj_of_notMem hG hI hwI hu'I⟩
    · have hI_le_one : I.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ by
        have hau : a = u := by by_contra hne; exact hother ⟨a, ha, hne⟩
        have hbu : b = u := by by_contra hne; exact hother ⟨b, hb, hne⟩
        exact hau.trans hbu.symm
      have hadj_wv : G.Adj w v := by
        by_contra hnadj
        have hind2 : G.IsIndepSet (({w, v} : Finset V) : Set V) := by
          intro a ha b hb hab
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact absurd rfl hab
          · exact hnadj
          · exact fun h ↦ hnadj h.symm
          · exact absurd rfl hab
        have h2 : ({w, v} : Finset V).card ≤ I.card := hI.maximum {w, v} hind2
        rw [Finset.card_pair hwv] at h2
        omega
      exact ⟨v, Set.mem_insert v _, hadj_wv⟩

/-- Cockayne--Grobler--Grundlingh--Munganga--van Vuuren (2005): for every finite complete
multipartite graph `G`, the secure domination number is at most the independence number:
$\gamma_s(G) \le \alpha(G)$. -/
theorem IsCompleteMultipartite.vertexSecureDominationNumber_le_indepNum [Fintype V]
    {G : SimpleGraph V} (hG : G.IsCompleteMultipartite) :
    G.vertexSecureDominationNumber ≤ G.indepNum := by
  obtain ⟨I, hI⟩ := G.maximumIndepSet_exists
  exact (G.vertexSecureDominationNumber_le_of_isVertexSecureDominatingSet
    (hG.isVertexSecureDominatingSet_of_isMaximumIndepSet hI)).trans_eq
    (G.maximumIndepSet_card_eq_indepNum I hI)

end IndependenceAndMultipartite

/-! ### 6. Concrete Witnesses and Strict Separations -/

section Witnesses

private lemma cycleGraph_five_adj_01 : (cycleGraph 5).Adj 0 1 := by decide

private lemma cycleGraph_five_adj_04 : (cycleGraph 5).Adj 0 4 := by decide

private lemma cycleGraph_five_adj_12 : (cycleGraph 5).Adj 1 2 := by decide

private lemma cycleGraph_five_adj_23 : (cycleGraph 5).Adj 2 3 := by decide

private lemma cycleGraph_five_adj_34 : (cycleGraph 5).Adj 3 4 := by decide

private lemma isDominatingSet_cycleGraph_five_013 :
    (cycleGraph 5).IsDominatingSet (({0, 1, 3} : Finset (Fin 5)) : Set (Fin 5)) := by
  intro u hu
  fin_cases u
  · simp at hu
  · simp at hu
  · exact ⟨1, by simp, cycleGraph_five_adj_12.symm⟩
  · simp at hu
  · exact ⟨0, by simp, cycleGraph_five_adj_04.symm⟩

private lemma isDominatingSet_cycleGraph_five_023 :
    (cycleGraph 5).IsDominatingSet (({0, 2, 3} : Finset (Fin 5)) : Set (Fin 5)) := by
  intro u hu
  fin_cases u
  · simp at hu
  · exact ⟨0, by simp, cycleGraph_five_adj_01.symm⟩
  · simp at hu
  · simp at hu
  · exact ⟨0, by simp, cycleGraph_five_adj_04.symm⟩

private lemma isDominatingSet_cycleGraph_five_134 :
    (cycleGraph 5).IsDominatingSet (({1, 3, 4} : Finset (Fin 5)) : Set (Fin 5)) := by
  intro u hu
  fin_cases u
  · exact ⟨1, by simp, cycleGraph_five_adj_01⟩
  · simp at hu
  · exact ⟨1, by simp, cycleGraph_five_adj_12.symm⟩
  · simp at hu
  · simp at hu

private lemma not_isVertexSecureDominatingSet_cycleGraph_five_pair (a b : Fin 5) :
    ¬ (cycleGraph 5).IsVertexSecureDominatingSet (({a, b} : Finset (Fin 5)) : Set (Fin 5)) := by
  fin_cases a <;> fin_cases b <;> decide

/-- Nontrivial witness for secure domination: $\gamma_s(C_5) = 3$. -/
theorem vertexSecureDominationNumber_cycleGraph_five :
    (cycleGraph 5).vertexSecureDominationNumber = 3 := by
  refine le_antisymm ?_ ?_
  · have hsec :
        (cycleGraph 5).IsVertexSecureDominatingSet (({0, 1,
          3} : Finset (Fin 5)) : Set (Fin 5)) := by
      rw [isVertexSecureDominatingSet_iff]
      refine ⟨isDominatingSet_cycleGraph_five_013, fun v hv ↦ ?_⟩
      fin_cases v
      · simp at hv
      · simp at hv
      · refine ⟨1, hv, by simp, cycleGraph_five_adj_12.symm, ?_⟩
        convert isDominatingSet_cycleGraph_five_023 using 1
        ext x; fin_cases x <;> simp
      · simp at hv
      · refine ⟨0, hv, by simp, cycleGraph_five_adj_04.symm, ?_⟩
        convert isDominatingSet_cycleGraph_five_134 using 1
        ext x; fin_cases x <;> simp
    exact ((cycleGraph 5).vertexSecureDominationNumber_le_of_isVertexSecureDominatingSet
    hsec).trans_eq
      (by decide)
  · obtain ⟨S, hS, hcard⟩ :=
      (cycleGraph 5).exists_isVertexSecureDominatingSet_card_eq_vertexSecureDominationNumber
    rw [← hcard]
    by_contra! hlt
    have hle : S.card ≤ 2 := Nat.lt_succ_iff.mp hlt
    have hne : S.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h0
      rw [h0, Finset.coe_empty, isVertexSecureDominatingSet_empty_iff] at hS
      exact hS.false 0
    have hpos : 0 < S.card := Finset.card_pos.mpr hne
    rcases (by omega : S.card = 1 ∨ S.card = 2) with h1 | h2
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
      have hpair : ({a, a} : Finset (Fin 5)) = {a} := Finset.pair_eq_singleton a
      rw [← hpair] at hS
      exact not_isVertexSecureDominatingSet_cycleGraph_five_pair a a hS
    · obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.mp h2
      exact not_isVertexSecureDominatingSet_cycleGraph_five_pair a b hS

/-- The domination number of $C_5$ is `2`, strictly below $\gamma_s(C_5) = 3$. -/
private lemma dominationNumber_cycleGraph_five : (cycleGraph 5).dominationNumber = 2 := by
  refine le_antisymm ?_ ?_
  · have hdom : (cycleGraph 5).IsDominatingSet (({0, 2} : Finset (Fin 5)) : Set (Fin 5)) := by
      intro u hu
      fin_cases u
      · simp at hu
      · exact ⟨0, by simp, cycleGraph_five_adj_01.symm⟩
      · simp at hu
      · exact ⟨2, by simp, cycleGraph_five_adj_23.symm⟩
      · exact ⟨0, by simp, cycleGraph_five_adj_04.symm⟩
    exact ((cycleGraph 5).dominationNumber_le_of_isDominatingSet hdom).trans_eq (by decide)
  · obtain ⟨S, hS, hcard⟩ := (cycleGraph 5).exists_isDominatingSet_card_eq_dominationNumber
    rw [← hcard]
    by_contra! hlt
    have hle1 : S.card ≤ 1 := Nat.lt_succ_iff.mp hlt
    have hne : S.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h0
      rw [h0, Finset.coe_empty, isDominatingSet_empty_iff] at hS
      exact hS.false 0
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (Nat.le_antisymm hle1 (Finset.card_pos.mpr hne))
    have hnot :
        ∀ x : Fin 5, ¬ (cycleGraph 5).IsDominatingSet (({x} : Finset (Fin 5)) : Set (Fin 5)) := by
      decide
    exact hnot a hS

private lemma indepNum_cycleGraph_five : (cycleGraph 5).indepNum = 2 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨I, hI⟩ := (cycleGraph 5).maximumIndepSet_exists
    rw [← (cycleGraph 5).maximumIndepSet_card_eq_indepNum I hI]
    by_contra! hgt
    have hnot : ∀ S : Finset (Fin 5), 3 ≤ S.card →
        ¬ (cycleGraph 5).IsIndepSet (S : Set (Fin 5)) := by decide
    exact hnot I hgt hI.isIndepSet
  · have hind : (cycleGraph 5).IsIndepSet (({0, 2} : Finset (Fin 5)) : Set (Fin 5)) := by decide
    exact le_trans (by decide : 2 ≤ ({0, 2} : Finset (Fin 5)).card) hind.card_le_indepNum

/-- Strict separation on $C_5$: $\gamma(C_5) < \gamma_s(C_5)$ and $\alpha(C_5) < \gamma_s(C_5)$. -/
theorem dominationNumber_lt_and_indepNum_lt_vertexSecureDominationNumber_cycleGraph_five :
    (cycleGraph 5).dominationNumber < (cycleGraph 5).vertexSecureDominationNumber ∧
      (cycleGraph 5).indepNum < (cycleGraph 5).vertexSecureDominationNumber := by
  rw [dominationNumber_cycleGraph_five, indepNum_cycleGraph_five,
    vertexSecureDominationNumber_cycleGraph_five]
  decide

/-- Concrete witness for `IsCompleteMultipartite.vertexSecureDominationNumber_le_indepNum` and
strict
inequality on $K_{2,3}$: $\gamma_s(K_{2,3}) = 2 < 3 = \alpha(K_{2,3})$. -/
theorem vertexSecureDominationNumber_completeBipartiteGraph_two_three :
    (completeBipartiteGraph (Fin 2) (Fin 3)).vertexSecureDominationNumber = 2 := by
  let G := completeBipartiteGraph (Fin 2) (Fin 3)
  let S : Finset (Fin 2 ⊕ Fin 3) := {.inl 0, .inl 1}
  refine le_antisymm ?_ ?_
  · have hdom : G.IsDominatingSet (S : Set (Fin 2 ⊕ Fin 3)) := by
      rintro (i | j) hx
      · fin_cases i <;> simp [S] at hx
      · exact ⟨.inl 0, by simp [S], by simp [G]⟩
    have hsec : G.IsVertexSecureDominatingSet (S : Set (Fin 2 ⊕ Fin 3)) := by
      rw [isVertexSecureDominatingSet_iff]
      refine ⟨hdom, ?_⟩
      rintro (i | j) hx
      · fin_cases i <;> simp [S] at hx
      · refine ⟨.inl 0, hx, by simp [S], by simp [G], ?_⟩
        rintro (i' | j') hw
        · exact ⟨.inr j, by simp, by simp [G]⟩
        · exact ⟨.inl 1, by simp [S], by simp [G]⟩
    exact (G.vertexSecureDominationNumber_le_of_isVertexSecureDominatingSet hsec).trans_eq (by
    decide)
  · obtain ⟨T, hT, hcard⟩ :=
    G.exists_isVertexSecureDominatingSet_card_eq_vertexSecureDominationNumber
    rw [← hcard]
    by_contra! hlt
    have hle1 : T.card ≤ 1 := Nat.lt_succ_iff.mp hlt
    have hne : T.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h0
      rw [h0, Finset.coe_empty, isVertexSecureDominatingSet_empty_iff] at hT
      exact hT.false (.inl 0)
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (Nat.le_antisymm hle1 (Finset.card_pos.mpr hne))
    rcases a with i | j
    · fin_cases i
      · obtain ⟨v, hv, hadj⟩ := hT.isDominatingSet (.inl 1) (by simp)
        simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hv
        subst hv
        simp [G] at hadj
      · obtain ⟨v, hv, hadj⟩ := hT.isDominatingSet (.inl 0) (by simp)
        simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hv
        subst hv
        simp [G] at hadj
    · fin_cases j
      · obtain ⟨v, hv, hadj⟩ := hT.isDominatingSet (.inr 1) (by simp)
        simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hv
        subst hv
        simp [G] at hadj
      · obtain ⟨v, hv, hadj⟩ := hT.isDominatingSet (.inr 0) (by simp)
        simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hv
        subst hv
        simp [G] at hadj
      · obtain ⟨v, hv, hadj⟩ := hT.isDominatingSet (.inr 0) (by simp)
        simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hv
        subst hv
        simp [G] at hadj

/-- Disconnected witness for `vertexSecureDominationNumber_sum` and component additivity:
$\gamma_s(C_5 \oplus K_2) = 4$. -/
theorem vertexSecureDominationNumber_sum_cycleGraph_five_top_fin_two :
    ((cycleGraph 5) ⊕g (⊤ : SimpleGraph (Fin 2))).vertexSecureDominationNumber = 4 := by
  rw [vertexSecureDominationNumber_sum, vertexSecureDominationNumber_cycleGraph_five,
    vertexSecureDominationNumber_top]

end Witnesses

end SimpleGraph
