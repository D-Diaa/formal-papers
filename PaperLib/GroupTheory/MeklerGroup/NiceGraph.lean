module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Mekler-Nice Graphs, Common Neighbor Sets, and Complement Connectivity

This module defines Mekler-nice simple graphs (`SimpleGraph.IsMeklerNice`), the common neighbor
set $T_\Gamma(S)$ of a vertex subset (`SimpleGraph.commonNeighborsSet`), and connectivity in the
induced complement graph $\Gamma^c|_S$ (`SimpleGraph.ComplConnectedIn`), together with their
fundamental structural combinatorics and non-vacuity witnesses.

## Main declarations

- `SimpleGraph.IsMeklerNice`: A simple graph $\Gamma = (V, E)$ is nice in the sense of Mekler if
  $V$ has at least two distinct vertices, for every $u \ne v$ there exists $w \notin \{u, v\}$
  adjacent to $u$ and not adjacent to $v$, $\Gamma$ is triangle-free, and any two distinct
  vertices have at most one common neighbor (no $4$-cycles).
- `SimpleGraph.commonNeighborsSet`: The set
  $T_\Gamma(S) = \{w \in V \mid \forall u \in S,\, \Gamma.\mathrm{Adj}\,w\,u\}$ of common
  neighbors in $\Gamma$ of a vertex subset $S \subseteq V$.
- `SimpleGraph.ComplConnectedIn`: Equivalence closure on a subset $S \subseteq V$ of the
  non-adjacency relation $\{(x, y) \in S \times S \mid \neg \Gamma.\mathrm{Adj}\,x\,y\}$,
  characterizing connectivity in $\Gamma^c|_S$.
- `SimpleGraph.Iso.isMeklerNice_iff`: Invariance of Mekler niceness under graph isomorphisms.
- `SimpleGraph.complConnectedIn_iff_reachable_compl_induce`: Equivalence between
  `SimpleGraph.ComplConnectedIn` on $S$ and `SimpleGraph.Reachable` in $\Gamma^c|_S$.
- `SimpleGraph.IsMeklerNice.complConnectedIn_of_not_complConnectedIn`: Any induced complement
  subgraph $\Gamma^c|_S$ of a Mekler-nice graph has at most two connected components.
- `SimpleGraph.cycleGraph_five_isMeklerNice`: Concrete witness that the $5$-cycle graph $C_5$ is
  Mekler-nice.
-/

@[expose] public section

namespace SimpleGraph

section Basic

variable {V : Type*}

/-- A simple graph $\Gamma = (V, E)$ is **nice** in the sense of Mekler if $V$ has at least two
distinct vertices, for every pair of distinct vertices $u \ne v$ there exists a vertex
$w \notin \{u, v\}$ adjacent to $u$ and not adjacent to $v$, $\Gamma$ has no triangles, and any
two distinct vertices have at most one common neighbor (no $4$-cycles). -/
def IsMeklerNice (Γ : SimpleGraph V) : Prop :=
  (∃ u v : V, u ≠ v) ∧
  (∀ ⦃u v : V⦄, u ≠ v → ∃ w : V, w ≠ u ∧ w ≠ v ∧ Γ.Adj u w ∧ ¬ Γ.Adj v w) ∧
  (∀ ⦃u v w : V⦄, Γ.Adj u v → Γ.Adj v w → ¬ Γ.Adj u w) ∧
  (∀ ⦃u v w₁ w₂ : V⦄, u ≠ v →
    Γ.Adj u w₁ → Γ.Adj v w₁ → Γ.Adj u w₂ → Γ.Adj v w₂ → w₁ = w₂)

/-- Definitional unfolding of `SimpleGraph.IsMeklerNice`. -/
lemma isMeklerNice_def (Γ : SimpleGraph V) :
    Γ.IsMeklerNice =
      ((∃ u v : V, u ≠ v) ∧
      (∀ ⦃u v : V⦄, u ≠ v → ∃ w : V, w ≠ u ∧ w ≠ v ∧ Γ.Adj u w ∧ ¬ Γ.Adj v w) ∧
      (∀ ⦃u v w : V⦄, Γ.Adj u v → Γ.Adj v w → ¬ Γ.Adj u w) ∧
      (∀ ⦃u v w₁ w₂ : V⦄, u ≠ v →
        Γ.Adj u w₁ → Γ.Adj v w₁ → Γ.Adj u w₂ → Γ.Adj v w₂ → w₁ = w₂)) :=
  rfl

/-- Characterization of `SimpleGraph.IsMeklerNice` in terms of its four axioms. -/
@[simp, grind =]
lemma isMeklerNice_iff {Γ : SimpleGraph V} :
    Γ.IsMeklerNice ↔
      (∃ u v : V, u ≠ v) ∧
      (∀ ⦃u v : V⦄, u ≠ v → ∃ w : V, w ≠ u ∧ w ≠ v ∧ Γ.Adj u w ∧ ¬ Γ.Adj v w) ∧
      (∀ ⦃u v w : V⦄, Γ.Adj u v → Γ.Adj v w → ¬ Γ.Adj u w) ∧
      (∀ ⦃u v w₁ w₂ : V⦄, u ≠ v →
        Γ.Adj u w₁ → Γ.Adj v w₁ → Γ.Adj u w₂ → Γ.Adj v w₂ → w₁ = w₂) :=
  Iff.rfl

/-- The vertex type of a Mekler-nice graph is nontrivial. -/
lemma IsMeklerNice.nontrivial {Γ : SimpleGraph V} (hΓ : Γ.IsMeklerNice) : Nontrivial V :=
  ⟨hΓ.1⟩

/-- For any two distinct vertices $u \ne v$ in a Mekler-nice graph $\Gamma$, there exists a vertex
$w \notin \{u, v\}$ adjacent to $u$ and not adjacent to $v$. -/
lemma IsMeklerNice.exists_adj_not_adj {Γ : SimpleGraph V} (hΓ : Γ.IsMeklerNice)
    {u v : V} (huv : u ≠ v) :
    ∃ w : V, w ≠ u ∧ w ≠ v ∧ Γ.Adj u w ∧ ¬ Γ.Adj v w :=
  hΓ.2.1 huv

/-- A Mekler-nice graph is triangle-free: if $u \sim v$ and $v \sim w$, then $u \not\sim w$. -/
lemma IsMeklerNice.not_adj_of_adj_of_adj {Γ : SimpleGraph V} (hΓ : Γ.IsMeklerNice)
    {u v w : V} (huv : Γ.Adj u v) (hvw : Γ.Adj v w) : ¬ Γ.Adj u w :=
  hΓ.2.2.1 huv hvw

/-- In a Mekler-nice graph, any two distinct vertices have at most one common neighbor. -/
lemma IsMeklerNice.eq_of_common_adj {Γ : SimpleGraph V} (hΓ : Γ.IsMeklerNice)
    {u v w₁ w₂ : V} (huv : u ≠ v)
    (hu₁ : Γ.Adj u w₁) (hv₁ : Γ.Adj v w₁) (hu₂ : Γ.Adj u w₂) (hv₂ : Γ.Adj v w₂) :
    w₁ = w₂ :=
  hΓ.2.2.2 huv hu₁ hv₁ hu₂ hv₂

/-- Every vertex in a Mekler-nice graph $\Gamma = (V, E)$ has at least one distinct
non-neighbor. -/
lemma IsMeklerNice.exists_ne_not_adj {Γ : SimpleGraph V} (hΓ : Γ.IsMeklerNice) (v : V) :
    ∃ w : V, w ≠ v ∧ ¬ Γ.Adj v w := by
  have : Nontrivial V := hΓ.nontrivial
  obtain ⟨u, huv⟩ := exists_ne v
  obtain ⟨w, _, hwv, _, hnadj⟩ := hΓ.exists_adj_not_adj huv
  exact ⟨w, hwv, hnadj⟩

/-- The set $T_\Gamma(S) = \{w \in V \mid \forall u \in S,\, \Gamma.\mathrm{Adj}\,w\,u\}$ of
common neighbors in $\Gamma$ of all vertices in a subset $S \subseteq V$. -/
def commonNeighborsSet (Γ : SimpleGraph V) (S : Set V) : Set V :=
  {w : V | ∀ u ∈ S, Γ.Adj w u}

/-- Definitional unfolding of `SimpleGraph.commonNeighborsSet`. -/
lemma commonNeighborsSet_def (Γ : SimpleGraph V) (S : Set V) :
    Γ.commonNeighborsSet S = {w : V | ∀ u ∈ S, Γ.Adj w u} :=
  rfl

/-- Membership characterization for `SimpleGraph.commonNeighborsSet`. -/
@[simp, grind =]
lemma mem_commonNeighborsSet_iff {Γ : SimpleGraph V} {S : Set V} {w : V} :
    w ∈ Γ.commonNeighborsSet S ↔ ∀ u ∈ S, Γ.Adj w u :=
  Iff.rfl

/-- The common neighbor set of the empty set is the entire vertex set. -/
@[simp]
lemma commonNeighborsSet_empty (Γ : SimpleGraph V) :
    Γ.commonNeighborsSet ∅ = Set.univ := by
  ext w
  simp

/-- The common neighbor set of a singleton $\{v\}$ is the neighbor set $N_\Gamma(v)$
(`SimpleGraph.neighborSet`). -/
@[simp]
lemma commonNeighborsSet_singleton (Γ : SimpleGraph V) (v : V) :
    Γ.commonNeighborsSet {v} = Γ.neighborSet v := by
  ext w
  simp [mem_neighborSet, adj_comm]

/-- The common neighbor set of a pair $\{u, v\}$ is `SimpleGraph.commonNeighbors` at $(u, v)$. -/
@[simp]
lemma commonNeighborsSet_pair (Γ : SimpleGraph V) (u v : V) :
    Γ.commonNeighborsSet {u, v} = Γ.commonNeighbors u v := by
  ext w
  simp [mem_commonNeighbors, adj_comm]

/-- The common neighbor set of $S \subseteq V$ is the intersection $\bigcap_{u \in S} N_\Gamma(u)$
of the neighbor sets of vertices in $S$. -/
lemma commonNeighborsSet_eq_biInter (Γ : SimpleGraph V) (S : Set V) :
    Γ.commonNeighborsSet S = ⋂ u ∈ S, Γ.neighborSet u := by
  ext w
  simp [mem_neighborSet, adj_comm]

/-- `SimpleGraph.commonNeighborsSet` is antitone with respect to subset inclusion. -/
lemma commonNeighborsSet_anti (Γ : SimpleGraph V) : Antitone Γ.commonNeighborsSet :=
  fun _ _ hsub _ hw u hu ↦ hw u (hsub hu)

/-- For any simple graph $\Gamma$ and vertex subset $S \subseteq V$, the common neighbor set
$T_\Gamma(S)$ is disjoint from $S$. -/
lemma disjoint_commonNeighborsSet (Γ : SimpleGraph V) (S : Set V) :
    Disjoint (Γ.commonNeighborsSet S) S :=
  Set.disjoint_left.mpr fun u hw hu ↦ Γ.loopless.irrefl u (hw u hu)

/-- Two vertices $u, v \in V$ are connected in the induced complement graph $\Gamma^c|_S$ on a
subset $S \subseteq V$ if $(u, v)$ lies in the equivalence closure of the non-adjacency relation
$\{(x, y) \in S \times S \mid \neg \Gamma.\mathrm{Adj}\,x\,y\}$. -/
def ComplConnectedIn (Γ : SimpleGraph V) (S : Set V) (u v : V) : Prop :=
  Relation.EqvGen (fun x y : V ↦ x ∈ S ∧ y ∈ S ∧ ¬ Γ.Adj x y) u v

/-- Definitional unfolding of `SimpleGraph.ComplConnectedIn`. -/
lemma complConnectedIn_def (Γ : SimpleGraph V) (S : Set V) (u v : V) :
    Γ.ComplConnectedIn S u v =
      Relation.EqvGen (fun x y : V ↦ x ∈ S ∧ y ∈ S ∧ ¬ Γ.Adj x y) u v :=
  rfl

/-- Characterization of `SimpleGraph.ComplConnectedIn` via `Relation.EqvGen`. -/
@[simp, grind =]
theorem complConnectedIn_iff {Γ : SimpleGraph V} {S : Set V} {u v : V} :
    Γ.ComplConnectedIn S u v ↔
      Relation.EqvGen (fun x y : V ↦ x ∈ S ∧ y ∈ S ∧ ¬ Γ.Adj x y) u v :=
  Iff.rfl

/-- Complement connectivity in $\Gamma^c|_S$ is reflexive on $V$. -/
@[refl]
lemma ComplConnectedIn.refl (Γ : SimpleGraph V) (S : Set V) (u : V) :
    Γ.ComplConnectedIn S u u :=
  Relation.EqvGen.refl u

/-- Complement connectivity in $\Gamma^c|_S$ is symmetric. -/
@[symm]
lemma ComplConnectedIn.symm {Γ : SimpleGraph V} {S : Set V} {u v : V}
    (h : Γ.ComplConnectedIn S u v) : Γ.ComplConnectedIn S v u :=
  Relation.EqvGen.symm u v h

/-- Complement connectivity in $\Gamma^c|_S$ is transitive. -/
@[trans]
lemma ComplConnectedIn.trans {Γ : SimpleGraph V} {S : Set V} {u v w : V}
    (huv : Γ.ComplConnectedIn S u v) (hvw : Γ.ComplConnectedIn S v w) :
    Γ.ComplConnectedIn S u w :=
  Relation.EqvGen.trans u v w huv hvw

/-- Any two non-adjacent vertices in $S$ are connected in $\Gamma^c|_S$. -/
lemma complConnectedIn_of_not_adj {Γ : SimpleGraph V} {S : Set V} {u v : V}
    (hu : u ∈ S) (hv : v ∈ S) (h : ¬ Γ.Adj u v) :
    Γ.ComplConnectedIn S u v :=
  Relation.EqvGen.rel u v ⟨hu, hv, h⟩

/-- If $u$ and $v$ are connected in $\Gamma^c|_S$, then either $u = v$ or both $u, v \in S$. -/
lemma ComplConnectedIn.eq_or_mem {Γ : SimpleGraph V} {S : Set V} {u v : V}
    (h : Γ.ComplConnectedIn S u v) : u = v ∨ (u ∈ S ∧ v ∈ S) := by
  induction h with
  | rel x y hxy => exact Or.inr ⟨hxy.1, hxy.2.1⟩
  | refl _ => exact Or.inl rfl
  | symm _ _ _ ih =>
    rcases ih with rfl | ⟨hx, hy⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hy, hx⟩
  | trans _ _ _ _ _ ih₁ ih₂ =>
    rcases ih₁ with rfl | ⟨hx, hy⟩
    · exact ih₂
    · rcases ih₂ with rfl | ⟨_, hz⟩
      · exact Or.inr ⟨hx, hy⟩
      · exact Or.inr ⟨hx, hz⟩

/-- If two distinct vertices $u \ne v$ are connected in $\Gamma^c|_S$, then $u \in S$. -/
lemma ComplConnectedIn.mem_left_of_ne {Γ : SimpleGraph V} {S : Set V} {u v : V}
    (huv : u ≠ v) (h : Γ.ComplConnectedIn S u v) : u ∈ S :=
  (h.eq_or_mem.resolve_left huv).1

/-- If two distinct vertices $u \ne v$ are connected in $\Gamma^c|_S$, then $v \in S$. -/
lemma ComplConnectedIn.mem_right_of_ne {Γ : SimpleGraph V} {S : Set V} {u v : V}
    (huv : u ≠ v) (h : Γ.ComplConnectedIn S u v) : v ∈ S :=
  (h.eq_or_mem.resolve_left huv).2

/-- If $v \in S$ and $u$ is connected to $v$ in $\Gamma^c|_S$, then $u \in S$. -/
lemma ComplConnectedIn.mem_left_of_mem_right {Γ : SimpleGraph V} {S : Set V} {u v : V}
    (hv : v ∈ S) (h : Γ.ComplConnectedIn S u v) : u ∈ S := by
  rcases h.eq_or_mem with rfl | ⟨hu, _⟩
  · exact hv
  · exact hu

/-- If $u \in S$ and $u$ is connected to $v$ in $\Gamma^c|_S$, then $v \in S$. -/
lemma ComplConnectedIn.mem_right_of_mem_left {Γ : SimpleGraph V} {S : Set V} {u v : V}
    (hu : u ∈ S) (h : Γ.ComplConnectedIn S u v) : v ∈ S :=
  h.symm.mem_left_of_mem_right hu

end Basic

section Combinatorics

variable {V V' : Type*}

/-- Every Mekler-nice graph is triangle-free (`SimpleGraph.CliqueFree` at $3$). -/
lemma IsMeklerNice.cliqueFree_three {Γ : SimpleGraph V} (hΓ : Γ.IsMeklerNice) :
    Γ.CliqueFree 3 := by
  classical
  intro t ht
  rw [is3Clique_iff] at ht
  rcases ht with ⟨a, b, c, hab, hac, hbc, _⟩
  exact hΓ.not_adj_of_adj_of_adj hab hbc hac

/-- In a Mekler-nice graph, any two distinct vertices have at most one common neighbor in
`SimpleGraph.commonNeighbors`. -/
lemma IsMeklerNice.subsingleton_commonNeighbors {Γ : SimpleGraph V} (hΓ : Γ.IsMeklerNice)
    {u v : V} (huv : u ≠ v) : (Γ.commonNeighbors u v).Subsingleton := by
  intro w₁ hw₁ w₂ hw₂
  rw [mem_commonNeighbors] at hw₁ hw₂
  exact hΓ.eq_of_common_adj huv hw₁.1 hw₁.2 hw₂.1 hw₂.2

/-- Being a Mekler-nice graph is preserved along graph isomorphisms
$\varphi : \Gamma \simeq_g \Gamma'$. -/
lemma Iso.isMeklerNice {Γ : SimpleGraph V} {Γ' : SimpleGraph V'} (φ : Γ ≃g Γ')
    (hΓ : Γ.IsMeklerNice) : Γ'.IsMeklerNice := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases hΓ.1 with ⟨u, v, huv⟩
    exact ⟨φ u, φ v, φ.injective.ne huv⟩
  · intro u' v' huv'
    obtain ⟨w, hwu, hwv, hadj, hnadj⟩ :=
      hΓ.exists_adj_not_adj (φ.symm.injective.ne huv')
    refine ⟨φ w, ?_, ?_, ?_, ?_⟩
    · intro h
      exact hwu (by simpa using congrArg φ.symm h)
    · intro h
      exact hwv (by simpa using congrArg φ.symm h)
    · simpa using (φ.map_adj_iff (v := φ.symm u') (w := w)).mpr hadj
    · simpa using (φ.map_adj_iff (v := φ.symm v') (w := w)).not.mpr hnadj
  · intro u' v' w' huv' hvw' huw'
    exact hΓ.not_adj_of_adj_of_adj (φ.symm.map_adj_iff.mpr huv')
      (φ.symm.map_adj_iff.mpr hvw') (φ.symm.map_adj_iff.mpr huw')
  · intro u' v' w₁' w₂' huv' hu₁ hv₁ hu₂ hv₂
    have heq := hΓ.eq_of_common_adj (φ.symm.injective.ne huv')
      (φ.symm.map_adj_iff.mpr hu₁) (φ.symm.map_adj_iff.mpr hv₁)
      (φ.symm.map_adj_iff.mpr hu₂) (φ.symm.map_adj_iff.mpr hv₂)
    exact φ.symm.injective heq

/-- Two isomorphic simple graphs are simultaneously Mekler-nice or not. -/
lemma Iso.isMeklerNice_iff {Γ : SimpleGraph V} {Γ' : SimpleGraph V'} (φ : Γ ≃g Γ') :
    Γ.IsMeklerNice ↔ Γ'.IsMeklerNice :=
  ⟨φ.isMeklerNice, φ.symm.isMeklerNice⟩

/-- Every vertex in a Mekler-nice graph $\Gamma = (V, E)$ has at least two distinct neighbors
that are not adjacent to each other. -/
lemma IsMeklerNice.exists_two_neighbors {Γ : SimpleGraph V} (hΓ : Γ.IsMeklerNice) (v : V) :
    ∃ w₁ w₂ : V, w₁ ≠ w₂ ∧ Γ.Adj v w₁ ∧ Γ.Adj v w₂ ∧ ¬ Γ.Adj w₁ w₂ := by
  have : Nontrivial V := hΓ.nontrivial
  obtain ⟨u, huv⟩ := exists_ne v
  obtain ⟨w₁, hw₁v, _, hadj₁, _⟩ := hΓ.exists_adj_not_adj huv.symm
  obtain ⟨w₂, _, hw₂w₁, hadj₂, hnadj⟩ := hΓ.exists_adj_not_adj hw₁v.symm
  exact ⟨w₁, w₂, hw₂w₁.symm, hadj₁, hadj₂, hnadj⟩

/-- In a Mekler-nice graph $\Gamma$, any subset $S \subseteq V$ containing at least two distinct
vertices $u \ne v$ has at most one common neighbor. -/
lemma IsMeklerNice.subsingleton_commonNeighborsSet {Γ : SimpleGraph V} (hΓ : Γ.IsMeklerNice)
    {S : Set V} {u v : V} (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v) :
    (Γ.commonNeighborsSet S).Subsingleton := by
  intro w₁ hw₁ w₂ hw₂
  exact hΓ.eq_of_common_adj huv (hw₁ u hu).symm (hw₁ v hv).symm
    (hw₂ u hu).symm (hw₂ v hv).symm

/-- In a Mekler-nice graph $\Gamma$, among any three vertices $u_1, u_2, u_3 \in V$, at least one
pair is not adjacent in $\Gamma$. -/
lemma IsMeklerNice.not_adj_or_not_adj_or_not_adj {Γ : SimpleGraph V} (hΓ : Γ.IsMeklerNice)
    (u₁ u₂ u₃ : V) :
    ¬ Γ.Adj u₁ u₂ ∨ ¬ Γ.Adj u₂ u₃ ∨ ¬ Γ.Adj u₁ u₃ := by
  by_cases h12 : Γ.Adj u₁ u₂
  · by_cases h23 : Γ.Adj u₂ u₃
    · exact Or.inr (Or.inr (hΓ.not_adj_of_adj_of_adj h12 h23))
    · exact Or.inr (Or.inl h23)
  · exact Or.inl h12

/-- For vertices $u, v \in S$, `SimpleGraph.ComplConnectedIn` is equivalent to
`SimpleGraph.Reachable` in the induced complement graph $\Gamma^c|_S$ (`SimpleGraph.induce`). -/
lemma complConnectedIn_iff_reachable_compl_induce {Γ : SimpleGraph V} {S : Set V} (u v : S) :
    Γ.ComplConnectedIn S u.1 v.1 ↔ (Γᶜ.induce S).Reachable u v := by
  constructor
  · intro h
    suffices ∀ x y : V, Γ.ComplConnectedIn S x y →
        ∀ (hx : x ∈ S) (hy : y ∈ S), (Γᶜ.induce S).Reachable ⟨x, hx⟩ ⟨y, hy⟩ from
      this u.1 v.1 h u.2 v.2
    intro x y hxy
    induction hxy with
    | rel a b hab =>
      intro ha hb
      by_cases hab_eq : a = b
      · subst hab_eq
        exact Reachable.refl _
      · exact Adj.reachable (induce_adj.mpr ((Γ.compl_adj a b).mpr ⟨hab_eq, hab.2.2⟩))
    | refl a =>
      intro ha _
      exact Reachable.refl (G := Γᶜ.induce S) ⟨a, ha⟩
    | symm _ _ _ ih =>
      intro ha hb
      exact (ih hb ha).symm
    | trans a b c h₁ _ ih₁ ih₂ =>
      intro ha hc
      have hb : b ∈ S := ComplConnectedIn.mem_right_of_mem_left ha h₁
      exact (ih₁ ha hb).trans (ih₂ hb hc)
  · rintro ⟨w⟩
    induction w with
    | nil => exact ComplConnectedIn.refl Γ S _
    | cons hadj _ ih =>
      have hne_nadj := (Γ.compl_adj _ _).mp (induce_adj.mp hadj)
      exact (complConnectedIn_of_not_adj
        (Subtype.prop _) (Subtype.prop _) hne_nadj.2).trans ih

/-- If $u, v \in S$ lie in different connected components of the induced complement graph
$\Gamma^c|_S$ relative to a base vertex $u_0 \in S$, then $u$ and $v$ are adjacent in $\Gamma$. -/
lemma adj_of_complConnectedIn_of_not_complConnectedIn {Γ : SimpleGraph V} {S : Set V}
    {u₀ u v : V} (hu : u ∈ S) (hv : v ∈ S)
    (hu₀u : Γ.ComplConnectedIn S u₀ u) (hnu₀v : ¬ Γ.ComplConnectedIn S u₀ v) :
    Γ.Adj u v := by
  by_contra hnadj
  exact hnu₀v (hu₀u.trans (complConnectedIn_of_not_adj hu hv hnadj))

/-- In a Mekler-nice graph $\Gamma$, for any subset $S \subseteq V$ and base vertex $u_0 \in S$,
any two vertices $v_1, v_2 \in S$ outside the $\Gamma^c|_S$-component of $u_0$ are non-adjacent
in $\Gamma$. -/
lemma IsMeklerNice.not_adj_of_not_complConnectedIn {Γ : SimpleGraph V} (hΓ : Γ.IsMeklerNice)
    {S : Set V} {u₀ v₁ v₂ : V} (hu₀ : u₀ ∈ S) (hv₁ : v₁ ∈ S) (hv₂ : v₂ ∈ S)
    (hn₁ : ¬ Γ.ComplConnectedIn S u₀ v₁) (hn₂ : ¬ Γ.ComplConnectedIn S u₀ v₂) :
    ¬ Γ.Adj v₁ v₂ := by
  have hadj₁ : Γ.Adj u₀ v₁ :=
    adj_of_complConnectedIn_of_not_complConnectedIn hu₀ hv₁ (ComplConnectedIn.refl Γ S u₀) hn₁
  have hadj₂ : Γ.Adj u₀ v₂ :=
    adj_of_complConnectedIn_of_not_complConnectedIn hu₀ hv₂ (ComplConnectedIn.refl Γ S u₀) hn₂
  exact hΓ.not_adj_of_adj_of_adj hadj₁.symm hadj₂

/-- Consequently, in a Mekler-nice graph $\Gamma$, the induced complement graph $\Gamma^c|_S$ on
any subset $S \subseteq V$ has at most two connected components: any two vertices $v_1, v_2 \in S$
outside the component of $u_0 \in S$ lie in the same $\Gamma^c|_S$-component. -/
lemma IsMeklerNice.complConnectedIn_of_not_complConnectedIn {Γ : SimpleGraph V}
    (hΓ : Γ.IsMeklerNice) {S : Set V} {u₀ v₁ v₂ : V}
    (hu₀ : u₀ ∈ S) (hv₁ : v₁ ∈ S) (hv₂ : v₂ ∈ S)
    (hn₁ : ¬ Γ.ComplConnectedIn S u₀ v₁) (hn₂ : ¬ Γ.ComplConnectedIn S u₀ v₂) :
    Γ.ComplConnectedIn S v₁ v₂ :=
  complConnectedIn_of_not_adj hv₁ hv₂
    (hΓ.not_adj_of_not_complConnectedIn hu₀ hv₁ hv₂ hn₁ hn₂)

end Combinatorics

section Witnesses

/-- The $5$-cycle graph $C_5$ (`SimpleGraph.cycleGraph` on $5$ vertices) is Mekler-nice. -/
theorem cycleGraph_five_isMeklerNice : (SimpleGraph.cycleGraph 5).IsMeklerNice :=
  ⟨⟨0, 1, by decide⟩, by decide, by decide, by decide⟩

/-- Non-vacuity witness: there exists a nontrivial vertex type equipped with a Mekler-nice simple
graph. -/
theorem exists_isMeklerNice :
    ∃ (V : Type) (Γ : SimpleGraph V), Nontrivial V ∧ Γ.IsMeklerNice :=
  ⟨Fin 5, SimpleGraph.cycleGraph 5, inferInstance, cycleGraph_five_isMeklerNice⟩

/-- The complete graph $\top$ on $2$ vertices is not Mekler-nice, since no third vertex exists to
separate the two vertices. -/
theorem not_isMeklerNice_top : ¬ (⊤ : SimpleGraph (Fin 2)).IsMeklerNice := by
  intro h
  obtain ⟨w, hw0, hw1, _, _⟩ := h.exists_adj_not_adj (by decide : (0 : Fin 2) ≠ 1)
  rcases w with ⟨_ | _ | n, hn⟩
  · exact hw0 rfl
  · exact hw1 rfl
  · omega

/-- Non-tautology witness: there exists a nontrivial vertex type with a simple graph that is not
Mekler-nice. -/
theorem exists_not_isMeklerNice :
    ∃ (V : Type) (Γ : SimpleGraph V), Nontrivial V ∧ ¬ Γ.IsMeklerNice :=
  ⟨Fin 2, ⊤, inferInstance, not_isMeklerNice_top⟩

/-- In the $5$-cycle graph $C_5$ (`SimpleGraph.cycleGraph` on $5$ vertices), the distinct vertices
$0$ and $2$ are connected in the induced complement graph on $\{0, 2\}$. -/
theorem cycleGraph_five_complConnectedIn :
    (SimpleGraph.cycleGraph 5).ComplConnectedIn ({0, 2} : Set (Fin 5)) 0 2 :=
  complConnectedIn_of_not_adj (by simp) (by simp) (by decide)

/-- Non-vacuity witness for `SimpleGraph.ComplConnectedIn` on distinct vertices of a nontrivial
carrier. -/
theorem exists_complConnectedIn :
    ∃ (V : Type) (Γ : SimpleGraph V) (S : Set V) (u v : V),
      Nontrivial V ∧ u ∈ S ∧ v ∈ S ∧ u ≠ v ∧ Γ.ComplConnectedIn S u v :=
  ⟨Fin 5, SimpleGraph.cycleGraph 5, {0, 2}, 0, 2,
    inferInstance, by simp, by simp, by decide, cycleGraph_five_complConnectedIn⟩

/-- In the $5$-cycle graph $C_5$ (`SimpleGraph.cycleGraph` on $5$ vertices), the adjacent vertices
$0$ and $1$ are not connected in the induced complement graph on $\{0, 1\}$. -/
theorem cycleGraph_five_not_complConnectedIn :
    ¬ (SimpleGraph.cycleGraph 5).ComplConnectedIn ({0, 1} : Set (Fin 5)) 0 1 := by
  intro h
  have heq : ∀ u v : Fin 5,
      (SimpleGraph.cycleGraph 5).ComplConnectedIn ({0, 1} : Set (Fin 5)) u v → u = v := by
    intro u v huv
    induction huv with
    | rel x y hxy =>
      rcases hxy with ⟨hx, hy, hnadj⟩
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · rfl
      · exact (hnadj (by decide)).elim
      · exact (hnadj (by decide)).elim
      · rfl
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact (by decide : (0 : Fin 5) ≠ 1) (heq 0 1 h)

/-- Non-tautology witness for `SimpleGraph.ComplConnectedIn` on distinct elements of a subset of a
nontrivial carrier. -/
theorem exists_not_complConnectedIn :
    ∃ (V : Type) (Γ : SimpleGraph V) (S : Set V) (u v : V),
      Nontrivial V ∧ u ∈ S ∧ v ∈ S ∧ u ≠ v ∧ ¬ Γ.ComplConnectedIn S u v :=
  ⟨Fin 5, SimpleGraph.cycleGraph 5, {0, 1}, 0, 1,
    inferInstance, by simp, by simp, by decide, cycleGraph_five_not_complConnectedIn⟩

end Witnesses

end SimpleGraph
