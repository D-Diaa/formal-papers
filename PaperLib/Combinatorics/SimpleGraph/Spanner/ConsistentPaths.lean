module

public import PaperLib.Combinatorics.SimpleGraph.Spanner.Basic

/-!
# Consistent Path Families and the Coppersmith--Elkin Edge Bound

Reusable Layer-3 infrastructure for consistent families of simple paths in a graph, the
Coppersmith--Elkin (2006) edge-count bound for unions of consistent paths, deterministic
weight-perturbation construction of a canonical consistent shortest-path system, and the resulting
distance preserver sparsity bounds.

## Main declarations

* `SimpleGraph.Walk.subpathBetween`: contiguous subpath between two vertices on a walk, together
  with `IsPath.subpathBetween`, `IsPath.subpathBetween_reverse`, `IsPath.eq_of_edgeSet_eq`,
  `IsPath.eq_subpathBetween_of_isSubwalk`, and `Walk.length_subpathBetween_eq_dist`.
* `SimpleGraph.IsConsistentPathFamily`, `SimpleGraph.isConsistentPathFamily_def`,
  `SimpleGraph.isConsistentPathFamily_iff`, and closure/subpath APIs.
* `SimpleGraph.pathFamilyGraph`, `SimpleGraph.pathFamilyGraph_def`,
  `SimpleGraph.pathFamilyGraph_adj`, `SimpleGraph.edgeSet_pathFamilyGraph`,
  `SimpleGraph.pathFamilyGraph_le`, `SimpleGraph.edist_pathFamilyGraph_le_length`,
  `SimpleGraph.dist_pathFamilyGraph_le_length`.
* `SimpleGraph.card_edgeFinset_pathFamilyGraph_univ_le` and
  `SimpleGraph.card_edgeFinset_pathFamilyGraph_le`: Coppersmith--Elkin edge-count bound
  `|E(H)| ≤ n + √(2n) · |P|` for any consistent path family.
* `SimpleGraph.exists_consistent_shortest_path_family`: proved under standard Lean axioms,
  weight-perturbation construction of
  a canonical, symmetric, subpath-closed consistent shortest-path family covering all reachable
  vertex pairs.
* `SimpleGraph.exists_distPreserver_card_le` and
  `SimpleGraph.exists_distPreserver_subset_card_le`: distance preserver edge-count bounds for
  arbitrary demand pair sets and terminal subsets `S × S`.
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*}

/-! ### Subpaths between vertices and path uniqueness from edge sets -/

section Subpaths

namespace Walk

/-- Given a walk `p : G.Walk a b` and vertices `u, v ∈ p.support`, `p.subpathBetween hu hv` is
the contiguous subwalk of `p` between `u` and `v` (oriented from `u` to `v` if `u` appears at or
before `v` in `p.support`, and reversed from the `v`-to-`u` subwalk otherwise). -/
noncomputable def subpathBetween {G : SimpleGraph V} {a b : V} (p : G.Walk a b) {u v : V}
    (hu : u ∈ p.support) (hv : v ∈ p.support) : G.Walk u v :=
  have _ : DecidableEq V := Classical.decEq V
  if h : p.support.idxOf u ≤ p.support.idxOf v then
    ((p.drop (p.support.idxOf u)).take (p.support.idxOf v - p.support.idxOf u)).copy
      (p.getVert_support_idxOf hu)
      ((Walk.drop_getVert p (p.support.idxOf u)
        (p.support.idxOf v - p.support.idxOf u)).trans (by
          rw [Nat.add_sub_of_le h]
          exact p.getVert_support_idxOf hv))
  else
    ((p.drop (p.support.idxOf v)).take (p.support.idxOf u - p.support.idxOf v)).reverse.copy
      ((Walk.drop_getVert p (p.support.idxOf v)
        (p.support.idxOf u - p.support.idxOf v)).trans (by
          rw [Nat.add_sub_of_le (Nat.le_of_not_ge h)]
          exact p.getVert_support_idxOf hu))
      (p.getVert_support_idxOf hv)

private lemma idxOf_le_length {G : SimpleGraph V} {a b u : V} [DecidableEq V]
    (p : G.Walk a b) (hu : u ∈ p.support) : p.support.idxOf u ≤ p.length := by
  have hlt : p.support.idxOf u < p.support.length := List.idxOf_lt_length_of_mem hu
  rw [length_support] at hlt
  omega

/-- Every `p.subpathBetween hu hv` or its reverse is a contiguous subwalk of `p`. -/
theorem subpathBetween_isSubwalk_or_reverse {G : SimpleGraph V} {a b u v : V} (p : G.Walk a b)
    (hu : u ∈ p.support) (hv : v ∈ p.support) :
    (p.subpathBetween hu hv).IsSubwalk p ∨ (p.subpathBetween hu hv).reverse.IsSubwalk p := by
  let _ : DecidableEq V := Classical.decEq V
  rw [Walk.subpathBetween]
  split_ifs with h
  · left
    have hsub : ((p.drop (p.support.idxOf u)).take
        (p.support.idxOf v - p.support.idxOf u)).IsSubwalk p :=
      (isSubwalk_take _ _).trans (isSubwalk_drop _ _)
    exact (hsub.copy _ _ rfl rfl).trans (by simp)
  · right
    have hsub : ((p.drop (p.support.idxOf v)).take
        (p.support.idxOf u - p.support.idxOf v)).IsSubwalk p :=
      (isSubwalk_take _ _).trans (isSubwalk_drop _ _)
    rw [reverse_copy, reverse_reverse]
    exact (hsub.copy _ _ rfl rfl).trans (by simp)

/-- Any subpath of a simple path `p` extracted via `subpathBetween` is itself a simple path. -/
theorem IsPath.subpathBetween {G : SimpleGraph V} {a b u v : V} {p : G.Walk a b} (hp : p.IsPath)
    (hu : u ∈ p.support) (hv : v ∈ p.support) : (p.subpathBetween hu hv).IsPath := by
  rcases p.subpathBetween_isSubwalk_or_reverse hu hv with hsub | hsub
  · exact isPath_of_isSubwalk hsub hp
  · exact (isPath_reverse_iff _).mp (isPath_of_isSubwalk hsub hp)

/-- The vertex support of `p.subpathBetween hu hv` is contained in `p.support`. -/
theorem support_subpathBetween_subset {G : SimpleGraph V} {a b u v : V} (p : G.Walk a b)
    (hu : u ∈ p.support) (hv : v ∈ p.support) :
    (p.subpathBetween hu hv).support ⊆ p.support := by
  rcases p.subpathBetween_isSubwalk_or_reverse hu hv with hsub | hsub
  · exact hsub.support_subset
  · intro w hw
    exact hsub.support_subset (by simpa using hw)

/-- The edge list of `p.subpathBetween hu hv` is contained in `p.edges`. -/
theorem edges_subpathBetween_subset {G : SimpleGraph V} {a b u v : V} (p : G.Walk a b)
    (hu : u ∈ p.support) (hv : v ∈ p.support) :
    (p.subpathBetween hu hv).edges ⊆ p.edges := by
  rcases p.subpathBetween_isSubwalk_or_reverse hu hv with hsub | hsub
  · exact hsub.edges_subset
  · intro e he
    exact hsub.edges_subset (by simpa using he)

/-- The edge set of `p.subpathBetween hu hv` is contained in `p.edgeSet`. -/
theorem edgeSet_subpathBetween_subset {G : SimpleGraph V} {a b u v : V} (p : G.Walk a b)
    (hu : u ∈ p.support) (hv : v ∈ p.support) :
    (p.subpathBetween hu hv).edgeSet ⊆ p.edgeSet :=
  fun _ he ↦ p.edges_subpathBetween_subset hu hv he

/-- On a simple path, the subpath from a vertex to itself is `Walk.nil`. -/
@[simp]
theorem IsPath.subpathBetween_self {G : SimpleGraph V} {a b u : V} {p : G.Walk a b}
    (hp : p.IsPath) (hu : u ∈ p.support) : p.subpathBetween hu hu = Walk.nil :=
  (isPath_iff_nil.mp (hp.subpathBetween hu hu)).eq_nil

/-- Reversing `p.subpathBetween hu hv` on a simple path yields `p.subpathBetween hv hu`. -/
theorem IsPath.subpathBetween_reverse {G : SimpleGraph V} {a b u v : V} {p : G.Walk a b}
    (hp : p.IsPath) (hu : u ∈ p.support) (hv : v ∈ p.support) :
    (p.subpathBetween hu hv).reverse = p.subpathBetween hv hu := by
  let _ : DecidableEq V := Classical.decEq V
  rcases lt_trichotomy (p.support.idxOf u) (p.support.idxOf v) with hlt | heq | hgt
  · rw [Walk.subpathBetween, Walk.subpathBetween]
    have hle : p.support.idxOf u ≤ p.support.idxOf v := hlt.le
    have hnot : ¬ p.support.idxOf v ≤ p.support.idxOf u := Nat.not_le_of_gt hlt
    rw [dite_eq_left_of_eq_true (eq_true hle), dite_eq_right_of_eq_false (eq_false hnot),
      reverse_copy]
  · have huv : u = v := by
      have hu' := p.getVert_support_idxOf hu
      have hv' := p.getVert_support_idxOf hv
      rw [← hu', ← hv', heq]
    subst huv
    simp [hp.subpathBetween_self hu]
  · rw [Walk.subpathBetween, Walk.subpathBetween]
    have hnot : ¬ p.support.idxOf u ≤ p.support.idxOf v := Nat.not_le_of_gt hgt
    have hle : p.support.idxOf v ≤ p.support.idxOf u := hgt.le
    rw [dite_eq_right_of_eq_false (eq_false hnot), dite_eq_left_of_eq_true (eq_true hle),
      reverse_copy, reverse_reverse]

/-- On a simple path, the edge set of `p.subpathBetween hu hv` is symmetric in `u` and `v`. -/
theorem IsPath.edgeSet_subpathBetween_comm {G : SimpleGraph V} {a b u v : V} {p : G.Walk a b}
    (hp : p.IsPath) (hu : u ∈ p.support) (hv : v ∈ p.support) :
    (p.subpathBetween hu hv).edgeSet = (p.subpathBetween hv hu).edgeSet := by
  rw [← hp.subpathBetween_reverse hu hv, edgeSet_reverse]

/-- Two simple paths between the same endpoints with equal edge sets are identical. -/
theorem IsPath.eq_of_edgeSet_eq {G : SimpleGraph V} {u v : V} {p q : G.Walk u v}
    (hp : p.IsPath) (hq : q.IsPath) (he : p.edgeSet = q.edgeSet) : p = q := by
  induction p with
  | nil =>
    exact (isPath_iff_nil.mp hq).eq_nil.symm
  | @cons x z y hadj p' ih =>
    have hmem : s(x, z) ∈ q.edges := by
      have : s(x, z) ∈ (Walk.cons hadj p').edgeSet := by simp
      rw [he] at this
      exact this
    have hzsnd : z = q.snd := hq.eq_snd_of_mem_edges hmem
    rcases q with _ | @⟨_, z', _, hadj', q'⟩
    · simp at hmem
    · have hzz' : z = z' := by simpa [Walk.snd] using hzsnd
      subst hzz'
      have hp_not : s(x, z) ∉ p'.edges := by
        have htr := hp.isTrail.edges_nodup
        rw [edges_cons, List.nodup_cons] at htr
        exact htr.1
      have hq_not : s(x, z) ∉ q'.edges := by
        have htr := hq.isTrail.edges_nodup
        rw [edges_cons, List.nodup_cons] at htr
        exact htr.1
      have he' : p'.edgeSet = q'.edgeSet := by
        ext e
        have he_mem : e ∈ (Walk.cons hadj p').edgeSet ↔ e ∈ (Walk.cons hadj' q').edgeSet := by
          rw [he]
        simp only [mem_edgeSet, edges_cons, List.mem_cons] at he_mem
        constructor
        · intro hep
          have hne : e ≠ s(x, z) := fun h ↦ hp_not (h ▸ hep)
          rcases he_mem.mp (Or.inr hep) with h | h
          · exact absurd h hne
          · exact h
        · intro heq
          have hne : e ≠ s(x, z) := fun h ↦ hq_not (h ▸ heq)
          rcases he_mem.mpr (Or.inr heq) with h | h
          · exact absurd h hne
          · exact h
      congr 1
      exact ih hp.of_cons hq.of_cons he'

/-- If `q : G.Walk u v` is a contiguous subwalk of a simple path `p`, then
`q = p.subpathBetween hu hv`. -/
theorem IsPath.eq_subpathBetween_of_isSubwalk {G : SimpleGraph V} {a b u v : V}
    {p : G.Walk a b} (hp : p.IsPath) {q : G.Walk u v} (hq : q.IsSubwalk p)
    (hu : u ∈ p.support := hq.support_subset q.start_mem_support)
    (hv : v ∈ p.support := hq.support_subset q.end_mem_support) :
    q = p.subpathBetween hu hv := by
  let _ : DecidableEq V := Classical.decEq V
  obtain ⟨ru, rv, rfl⟩ := hq
  let p' : G.Walk a b := (ru.append q).append rv
  have hru_le : ru.length ≤ p'.length := by
    simp only [p', length_append]
    omega
  have hruq_le : ru.length + q.length ≤ p'.length := by
    simp only [p', length_append]
    omega
  have hi : p'.support.idxOf u = ru.length := by
    refine hp.getVert_injOn (idxOf_le_length p' hu) hru_le ?_
    rw [p'.getVert_support_idxOf hu, Walk.getVert_append]
    have hlt_or_eq : ru.length < (ru.append q).length ∨ ru.length = (ru.append q).length := by
      simp only [length_append]
      omega
    rcases hlt_or_eq with hlt | heq
    · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hlt hnot, getVert_append]
      have hnot2 : ¬ ru.length < ru.length := Nat.lt_irrefl _
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot2, Nat.sub_self, getVert_zero]
    · have hq0 : q.length = 0 := by
        simp only [length_append] at heq
        omega
      have huv : u = v := (length_eq_zero_iff.mp hq0).eq
      have hnot : ¬ ru.length < (ru.append q).length := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, ← heq, Nat.sub_self, getVert_zero, huv]
  have hj : p'.support.idxOf v = ru.length + q.length := by
    refine hp.getVert_injOn (idxOf_le_length p' hv) hruq_le ?_
    rw [p'.getVert_support_idxOf hv, Walk.getVert_append]
    have hnot : ¬ ru.length + q.length < (ru.append q).length := by
      simp [length_append]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, length_append, Nat.sub_self, getVert_zero]
  have hij : p'.support.idxOf u ≤ p'.support.idxOf v := by
    rw [hi, hj]
    exact Nat.le_add_right _ _
  apply ext_support
  change q.support = (p'.subpathBetween hu hv).support
  rw [Walk.subpathBetween, dite_eq_left_of_eq_true (eq_true hij), support_copy, support_take,
    drop_support_eq_support_drop_min, hi, hj, Nat.add_sub_cancel_left, min_eq_left hru_le]
  have hsupp : p'.support = ru.support.dropLast ++ (q.support ++ rv.support.tail) := by
    change ((ru.append q).append rv).support = _
    rw [support_append, support_append_eq_support_dropLast_append, List.append_assoc]
  rw [hsupp, List.drop_append]
  have hdrop_len : (ru.support.dropLast).length = ru.length := by
    simp [length_support]
  rw [hdrop_len, Nat.sub_self, List.drop_zero, List.drop_eq_nil_of_le hdrop_len.le,
    List.nil_append, List.take_append_of_le_length (by simp [length_support])]
  simp [length_support]

/-- If the reverse of `q : G.Walk u v` is a contiguous subwalk of a simple path `p`, then
`q = p.subpathBetween hu hv`. -/
theorem IsPath.eq_subpathBetween_of_reverse_isSubwalk {G : SimpleGraph V} {a b u v : V}
    {p : G.Walk a b} (hp : p.IsPath) {q : G.Walk u v} (hq : q.reverse.IsSubwalk p)
    (hu : u ∈ p.support := hq.support_subset (by simp))
    (hv : v ∈ p.support := hq.support_subset (by simp)) :
    q = p.subpathBetween hu hv := by
  have hrev : q.reverse = p.subpathBetween hv hu := hp.eq_subpathBetween_of_isSubwalk hq hv hu
  rw [← reverse_reverse q, hrev, hp.subpathBetween_reverse hv hu]

/-- Any subpath extracted via `subpathBetween` from a shortest walk is itself a shortest walk. -/
theorem length_subpathBetween_eq_dist {G : SimpleGraph V} {a b u v : V} {p : G.Walk a b}
    (hp : p.length = G.dist a b) (hu : u ∈ p.support) (hv : v ∈ p.support) :
    (p.subpathBetween hu hv).length = G.dist u v := by
  rcases p.subpathBetween_isSubwalk_or_reverse hu hv with hsub | hsub
  · exact length_eq_dist_of_subwalk hp hsub
  · rw [← length_reverse, length_eq_dist_of_subwalk hp hsub, dist_comm]

end Walk

end Subpaths

/-! ### Consistent path families and path-family subgraphs -/

section ConsistentPaths

/-- An indexed family `π : ι → Σ p : V × V, G.Walk p.1 p.2` of walks in `G` is a **consistent
path family** if every `(π i).2` is a simple path and whenever two vertices `u, v` belong to both
`(π i).2.support` and `(π j).2.support`, the subpaths `(π i).2.subpathBetween` and
`(π j).2.subpathBetween` between `u` and `v` are equal (equivalently, have the same edge set). -/
def IsConsistentPathFamily (G : SimpleGraph V) {ι : Type*}
    (π : ι → Σ p : V × V, G.Walk p.1 p.2) : Prop :=
  (∀ i : ι, (π i).2.IsPath) ∧
  ∀ (i j : ι) {u v : V} (hu₁ : u ∈ (π i).2.support) (hv₁ : v ∈ (π i).2.support)
    (hu₂ : u ∈ (π j).2.support) (hv₂ : v ∈ (π j).2.support),
    (π i).2.subpathBetween hu₁ hv₁ = (π j).2.subpathBetween hu₂ hv₂

/-- Definitional expansion of `SimpleGraph.IsConsistentPathFamily`. -/
lemma isConsistentPathFamily_def (G : SimpleGraph V) {ι : Type*}
    (π : ι → Σ p : V × V, G.Walk p.1 p.2) :
    G.IsConsistentPathFamily π =
      ((∀ i : ι, (π i).2.IsPath) ∧
        ∀ (i j : ι) {u v : V} (hu₁ : u ∈ (π i).2.support) (hv₁ : v ∈ (π i).2.support)
          (hu₂ : u ∈ (π j).2.support) (hv₂ : v ∈ (π j).2.support),
          (π i).2.subpathBetween hu₁ hv₁ = (π j).2.subpathBetween hu₂ hv₂) := rfl

/-- Logical characterization of `SimpleGraph.IsConsistentPathFamily`. -/
@[simp, grind =]
lemma isConsistentPathFamily_iff {G : SimpleGraph V} {ι : Type*}
    {π : ι → Σ p : V × V, G.Walk p.1 p.2} :
    G.IsConsistentPathFamily π ↔
      (∀ i : ι, (π i).2.IsPath) ∧
        ∀ (i j : ι) {u v : V} (hu₁ : u ∈ (π i).2.support) (hv₁ : v ∈ (π i).2.support)
          (hu₂ : u ∈ (π j).2.support) (hv₂ : v ∈ (π j).2.support),
          (π i).2.subpathBetween hu₁ hv₁ = (π j).2.subpathBetween hu₂ hv₂ := Iff.rfl

/-- Equivalent edge-set characterization of `SimpleGraph.IsConsistentPathFamily`. -/
theorem isConsistentPathFamily_iff_edgeSet {G : SimpleGraph V} {ι : Type*}
    {π : ι → Σ p : V × V, G.Walk p.1 p.2} :
    G.IsConsistentPathFamily π ↔
      (∀ i : ι, (π i).2.IsPath) ∧
        ∀ (i j : ι) {u v : V} (hu₁ : u ∈ (π i).2.support) (hv₁ : v ∈ (π i).2.support)
          (hu₂ : u ∈ (π j).2.support) (hv₂ : v ∈ (π j).2.support),
          ((π i).2.subpathBetween hu₁ hv₁).edgeSet = ((π j).2.subpathBetween hu₂ hv₂).edgeSet := by
  refine ⟨fun ⟨hp, hsub⟩ ↦ ⟨hp, fun i j {_ _} hu₁ hv₁ hu₂ hv₂ ↦
    by rw [hsub i j hu₁ hv₁ hu₂ hv₂]⟩,
    fun ⟨hp, he⟩ ↦ ⟨hp, fun i j {_ _} hu₁ hv₁ hu₂ hv₂ ↦ ?_⟩⟩
  exact ((hp i).subpathBetween hu₁ hv₁).eq_of_edgeSet_eq ((hp j).subpathBetween hu₂ hv₂)
    (he i j hu₁ hv₁ hu₂ hv₂)

/-- Precomposing a consistent path family with any index map preserves consistency. -/
lemma IsConsistentPathFamily.comp {G : SimpleGraph V} {ι κ : Type*}
    {π : ι → Σ p : V × V, G.Walk p.1 p.2} (hπ : G.IsConsistentPathFamily π) (f : κ → ι) :
    G.IsConsistentPathFamily (π ∘ f) :=
  ⟨fun k ↦ hπ.1 (f k), fun k₁ k₂ {_ _} hu₁ hv₁ hu₂ hv₂ ↦ hπ.2 (f k₁) (f k₂) hu₁ hv₁ hu₂ hv₂⟩

/-- Every empty-indexed path family is vacuously consistent. -/
lemma isConsistentPathFamily_of_isEmpty (G : SimpleGraph V) {ι : Type*} [IsEmpty ι]
    (π : ι → Σ p : V × V, G.Walk p.1 p.2) : G.IsConsistentPathFamily π :=
  ⟨IsEmpty.elim ‹_›, fun i ↦ IsEmpty.elim ‹_› i⟩

/-- Any single simple path (indexed over a `Subsingleton` index type) forms a consistent path
family. -/
lemma isConsistentPathFamily_of_subsingleton {G : SimpleGraph V} {ι : Type*} [Subsingleton ι]
    {π : ι → Σ p : V × V, G.Walk p.1 p.2} (hp : ∀ i : ι, (π i).2.IsPath) :
    G.IsConsistentPathFamily π := by
  refine ⟨hp, fun i j {_ _} hu₁ hv₁ hu₂ hv₂ ↦ ?_⟩
  cases Subsingleton.elim i j
  rfl

/-- The subgraph of `G` formed by the union of edges of an indexed walk family `π`. -/
def pathFamilyGraph (G : SimpleGraph V) {ι : Type*}
    (π : ι → Σ p : V × V, G.Walk p.1 p.2) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (⋃ i : ι, (π i).2.edgeSet)

/-- Definitional expansion of `SimpleGraph.pathFamilyGraph`. -/
lemma pathFamilyGraph_def (G : SimpleGraph V) {ι : Type*}
    (π : ι → Σ p : V × V, G.Walk p.1 p.2) :
    G.pathFamilyGraph π = SimpleGraph.fromEdgeSet (⋃ i : ι, (π i).2.edgeSet) := rfl

/-- Adjacency characterization of `SimpleGraph.pathFamilyGraph`. -/
@[simp, grind =]
lemma pathFamilyGraph_adj {G : SimpleGraph V} {ι : Type*}
    {π : ι → Σ p : V × V, G.Walk p.1 p.2} {u v : V} :
    (G.pathFamilyGraph π).Adj u v ↔ ∃ i : ι, s(u, v) ∈ (π i).2.edges := by
  simp only [pathFamilyGraph, fromEdgeSet_adj, Set.mem_iUnion, Walk.mem_edgeSet]
  refine ⟨fun ⟨⟨i, hi⟩, _⟩ ↦ ⟨i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨⟨i, hi⟩, ?_⟩⟩
  exact G.ne_of_adj ((π i).2.adj_of_mem_edges hi)

/-- Edge-set characterization of `SimpleGraph.pathFamilyGraph`. -/
@[simp]
theorem edgeSet_pathFamilyGraph (G : SimpleGraph V) {ι : Type*}
    (π : ι → Σ p : V × V, G.Walk p.1 p.2) :
    (G.pathFamilyGraph π).edgeSet = ⋃ i : ι, (π i).2.edgeSet := by
  ext e
  induction e using Sym2.ind with
  | _ u v => simp

/-- Membership in `(G.pathFamilyGraph π).edgeSet`. -/
@[grind =]
lemma mem_edgeSet_pathFamilyGraph_iff {G : SimpleGraph V} {ι : Type*}
    {π : ι → Σ p : V × V, G.Walk p.1 p.2} {e : Sym2 V} :
    e ∈ (G.pathFamilyGraph π).edgeSet ↔ ∃ i : ι, e ∈ (π i).2.edges := by
  simp [edgeSet_pathFamilyGraph]

/-- Every path-family graph is a subgraph of the ambient graph `G`. -/
theorem pathFamilyGraph_le (G : SimpleGraph V) {ι : Type*}
    (π : ι → Σ p : V × V, G.Walk p.1 p.2) : G.pathFamilyGraph π ≤ G := by
  intro u v huv
  obtain ⟨i, hi⟩ := pathFamilyGraph_adj.mp huv
  exact (π i).2.adj_of_mem_edges hi

/-- For each index `i`, the extended distance in `G.pathFamilyGraph π` between the endpoints of
`π i` is at most `(π i).2.length`. -/
theorem edist_pathFamilyGraph_le_length (G : SimpleGraph V) {ι : Type*}
    (π : ι → Σ p : V × V, G.Walk p.1 p.2) (i : ι) :
    (G.pathFamilyGraph π).edist (π i).1.1 (π i).1.2 ≤ (π i).2.length := by
  have hmem : ∀ e, e ∈ (π i).2.edges → e ∈ (G.pathFamilyGraph π).edgeSet :=
    fun _ he ↦ mem_edgeSet_pathFamilyGraph_iff.mpr ⟨i, he⟩
  have hwalk := ((π i).2.transfer (G.pathFamilyGraph π) hmem).edist_le
  simpa using hwalk

/-- For each index `i`, the endpoints of `π i` are reachable in `G.pathFamilyGraph π`. -/
theorem reachable_pathFamilyGraph (G : SimpleGraph V) {ι : Type*}
    (π : ι → Σ p : V × V, G.Walk p.1 p.2) (i : ι) :
    (G.pathFamilyGraph π).Reachable (π i).1.1 (π i).1.2 := by
  refine ⟨(π i).2.transfer (G.pathFamilyGraph π) fun _ he ↦ ?_⟩
  exact mem_edgeSet_pathFamilyGraph_iff.mpr ⟨i, he⟩

/-- For each index `i`, the natural-number distance in `G.pathFamilyGraph π` between the endpoints
of `π i` is at most `(π i).2.length`. -/
theorem dist_pathFamilyGraph_le_length (G : SimpleGraph V) {ι : Type*}
    (π : ι → Σ p : V × V, G.Walk p.1 p.2) (i : ι) :
    (G.pathFamilyGraph π).dist (π i).1.1 (π i).1.2 ≤ (π i).2.length := by
  have hmem : ∀ e, e ∈ (π i).2.edges → e ∈ (G.pathFamilyGraph π).edgeSet :=
    fun _ he ↦ mem_edgeSet_pathFamilyGraph_iff.mpr ⟨i, he⟩
  have hwalk := SimpleGraph.dist_le ((π i).2.transfer (G.pathFamilyGraph π) hmem)
  simpa using hwalk

end ConsistentPaths

/-! ### Coppersmith--Elkin edge-count bound for consistent path families -/

section CoppersmithElkin

private def walkIncEdges [DecidableEq V] {G : SimpleGraph V} {a b : V} (p : G.Walk a b) (v : V) :
    Finset (Sym2 V) :=
  p.edges.toFinset.filter (fun e ↦ v ∈ e)

private lemma mem_walkIncEdges_iff [DecidableEq V] {G : SimpleGraph V} {a b : V}
    {p : G.Walk a b} {v : V} {e : Sym2 V} :
    e ∈ walkIncEdges p v ↔ e ∈ p.edges ∧ v ∈ e := by
  simp [walkIncEdges]

private lemma card_walkIncEdges_le_two [DecidableEq V] {G : SimpleGraph V} {a b : V}
    {p : G.Walk a b} (hp : p.IsPath) (v : V) :
    (walkIncEdges p v).card ≤ 2 := by
  by_cases hv : v ∈ p.support
  · let k := p.support.idxOf v
    have hk_le : k ≤ p.length := Walk.idxOf_le_length p hv
    have hk_get : p.getVert k = v := p.getVert_support_idxOf hv
    let cand : Finset (Sym2 V) :=
      (if 0 < k then {s(p.getVert (k - 1), v)} else ∅) ∪
      (if k < p.length then {s(v, p.getVert (k + 1))} else ∅)
    have hsub : walkIncEdges p v ⊆ cand := by
      intro e he
      obtain ⟨he_mem, hve⟩ := mem_walkIncEdges_iff.mp he
      obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hve
      obtain ⟨i, hi, heq⟩ := (p.mk_mem_edges_iff_exists).mp he_mem
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hik : i = k :=
          hp.getVert_injOn (Nat.le_of_lt hi) hk_le (h1.trans hk_get.symm)
        subst hik
        subst h2
        exact Finset.mem_union_right _ (by simp [hi])
      · have hik : i + 1 = k :=
          hp.getVert_injOn (Nat.succ_le_of_lt hi) hk_le (h2.trans hk_get.symm)
        have hkpos : 0 < k := by omega
        have hik' : k - 1 = i := by omega
        subst h1
        refine Finset.mem_union_left _ ?_
        simp only [hkpos, ↓reduceIte, Finset.mem_singleton, hik']
        exact Sym2.eq_swap
    have hcard1 :
        (if 0 < k then ({s(p.getVert (k - 1), v)} : Finset (Sym2 V)) else ∅).card ≤ 1 := by
      split_ifs <;> simp
    have hcard2 : (if k < p.length then ({s(v, p.getVert (k + 1))} : Finset (Sym2 V))
        else ∅).card ≤ 1 := by
      split_ifs <;> simp
    calc (walkIncEdges p v).card
        ≤ cand.card := Finset.card_le_card hsub
      _ ≤ (if 0 < k then ({s(p.getVert (k - 1), v)} : Finset (Sym2 V)) else ∅).card +
          (if k < p.length then ({s(v, p.getVert (k + 1))} : Finset (Sym2 V)) else ∅).card :=
          Finset.card_union_le _ _
      _ ≤ 1 + 1 := Nat.add_le_add hcard1 hcard2
      _ = 2 := rfl
  · have hemp : walkIncEdges p v = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ ?_
      obtain ⟨he_mem, hve⟩ := mem_walkIncEdges_iff.mp he
      exact hv (p.mem_support_of_mem_edges he_mem hve)
    simp [hemp]

private lemma walkIncEdges_subset_subpath_of_strict_between [DecidableEq V]
    {G : SimpleGraph V} {a b x y v : V} {p : G.Walk a b} (hp : p.IsPath)
    (hx : x ∈ p.support) (hy : y ∈ p.support) (hv : v ∈ p.support)
    (hxv : p.support.idxOf x < p.support.idxOf v)
    (hvy : p.support.idxOf v < p.support.idxOf y) :
    walkIncEdges p v ⊆ ((p.subpathBetween hx hy).edges.toFinset.filter (fun e ↦ v ∈ e)) := by
  have hdec : ‹DecidableEq V› = Classical.decEq V := Subsingleton.elim _ _
  subst hdec
  let _ : DecidableEq V := Classical.decEq V
  intro e he
  obtain ⟨he_mem, hve⟩ := mem_walkIncEdges_iff.mp he
  refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ?_, hve⟩
  obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hve
  obtain ⟨m, hm, heq⟩ := p.mk_mem_edges_iff_exists.mp he_mem
  have hk_le : p.support.idxOf v ≤ p.length := Walk.idxOf_le_length p hv
  have hy_le : p.support.idxOf y ≤ p.length := Walk.idxOf_le_length p hy
  have hk_get : p.getVert (p.support.idxOf v) = v := p.getVert_support_idxOf hv
  have hxy : p.support.idxOf x ≤ p.support.idxOf y := (hxv.trans hvy).le
  have hm_bounds : p.support.idxOf x ≤ m ∧ m < p.support.idxOf y := by
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
    · have hmk : m = p.support.idxOf v :=
        hp.getVert_injOn (Nat.le_of_lt hm) hk_le (h1.trans hk_get.symm)
      omega
    · have hmk : m + 1 = p.support.idxOf v :=
        hp.getVert_injOn (Nat.succ_le_of_lt hm) hk_le (h2.trans hk_get.symm)
      omega
  rw [Walk.subpathBetween, dite_eq_left_of_eq_true (eq_true hxy), Walk.edges_copy,
    Walk.edges_take, Walk.edges_drop]
  let idx := m - p.support.idxOf x
  have hdrop_len : idx < (p.edges.drop (p.support.idxOf x)).length := by
    simp only [List.length_drop, Walk.length_edges]
    omega
  have htake_len : idx < ((p.edges.drop (p.support.idxOf x)).take
      (p.support.idxOf y - p.support.idxOf x)).length := by
    simp only [List.length_take, List.length_drop, Walk.length_edges]
    omega
  have hget : ((p.edges.drop (p.support.idxOf x)).take
      (p.support.idxOf y - p.support.idxOf x))[idx]'htake_len = s(v, w) := by
    rw [List.getElem_take, List.getElem_drop]
    have hidx : p.support.idxOf x + idx = m := by omega
    have hm_edges : m < p.edges.length := by simpa [Walk.length_edges] using hm
    have h1 : p.edges[p.support.idxOf x + idx]'(hidx ▸ hm_edges) = p.edges[m]'hm_edges := by
      congr 1
    rw [h1, Walk.getElem_edges hm_edges, heq]
  exact hget ▸ List.getElem_mem htake_len

private lemma card_walkIncEdges_eq_two_of_strict_interior [DecidableEq V]
    {G : SimpleGraph V} {a b v : V} {p : G.Walk a b} (hp : p.IsPath)
    (hv : v ∈ p.support) (h0 : 0 < p.support.idxOf v)
    (hlt : p.support.idxOf v < p.length) :
    (walkIncEdges p v).card = 2 := by
  let k := p.support.idxOf v
  have hk_le : k ≤ p.length := Nat.le_of_lt hlt
  have hk_get : p.getVert k = v := p.getVert_support_idxOf hv
  let e₁ : Sym2 V := s(p.getVert (k - 1), v)
  let e₂ : Sym2 V := s(v, p.getVert (k + 1))
  have he₁_mem : e₁ ∈ walkIncEdges p v := by
    refine mem_walkIncEdges_iff.mpr ⟨?_, Sym2.mem_mk_right _ _⟩
    refine p.mk_mem_edges_iff_exists.mpr ⟨k - 1, by omega, ?_⟩
    have h1 : k - 1 + 1 = k := by omega
    rw [h1, hk_get]
  have he₂_mem : e₂ ∈ walkIncEdges p v := by
    refine mem_walkIncEdges_iff.mpr ⟨?_, Sym2.mem_mk_left _ _⟩
    refine p.mk_mem_edges_iff_exists.mpr ⟨k, hlt, ?_⟩
    rw [hk_get]
  have hne : e₁ ≠ e₂ := by
    intro heq
    have hne_prev_next : p.getVert (k - 1) ≠ p.getVert (k + 1) := by
      intro hget
      have hidx_eq := hp.getVert_injOn (by change k - 1 ≤ p.length; omega)
        (by change k + 1 ≤ p.length; omega) hget
      omega
    have hne_prev_v : p.getVert (k - 1) ≠ v := by
      intro hget
      have hidx_eq := hp.getVert_injOn (by change k - 1 ≤ p.length; omega) hk_le
        (hget.trans hk_get.symm)
      omega
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hne_prev_v h1
    · exact hne_prev_next h1
  have hsub : ({e₁, e₂} : Finset (Sym2 V)) ⊆ walkIncEdges p v := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl | he'
    · exact he₁_mem
    · exact (Finset.mem_singleton.mp he') ▸ he₂_mem
  have h2le : 2 ≤ (walkIncEdges p v).card := by
    calc 2 = ({e₁, e₂} : Finset (Sym2 V)).card := (Finset.card_pair hne).symm
      _ ≤ (walkIncEdges p v).card := Finset.card_le_card hsub
  exact le_antisymm (card_walkIncEdges_le_two hp v) h2le

private lemma card_disagree_walkIncEdges_le_two [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {a₁ b₁ a₂ b₂ : V} {p : G.Walk a₁ b₁} {q : G.Walk a₂ b₂}
    (hp : p.IsPath) (hq : q.IsPath)
    (hcons : ∀ {u v : V} (hu₁ : u ∈ p.support) (hv₁ : v ∈ p.support)
      (hu₂ : u ∈ q.support) (hv₂ : v ∈ q.support),
      p.subpathBetween hu₁ hv₁ = q.subpathBetween hu₂ hv₂) :
    (Finset.univ.filter (fun v : V ↦
      v ∈ p.support ∧ v ∈ q.support ∧ walkIncEdges p v ≠ walkIncEdges q v)).card ≤ 2 := by
  let S : Finset V := Finset.univ.filter (fun v : V ↦ v ∈ p.support ∧ v ∈ q.support)
  let D : Finset V := Finset.univ.filter (fun v : V ↦
    v ∈ p.support ∧ v ∈ q.support ∧ walkIncEdges p v ≠ walkIncEdges q v)
  change D.card ≤ 2
  by_cases hS : S.Nonempty
  · obtain ⟨x, hxS, hxmin⟩ := S.exists_min_image (fun v ↦ p.support.idxOf v) hS
    obtain ⟨y, hyS, hymax⟩ := S.exists_max_image (fun v ↦ p.support.idxOf v) hS
    obtain ⟨hxp, hxq⟩ := (Finset.mem_filter.mp hxS).2
    obtain ⟨hyp, hyq⟩ := (Finset.mem_filter.mp hyS).2
    have hDsub : D ⊆ {x, y} := by
      intro v hvD
      obtain ⟨hvp, hvq, hne⟩ := (Finset.mem_filter.mp hvD).2
      have hvS : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvp, hvq⟩
      by_contra hnotxy
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnotxy
      obtain ⟨hvx, hvy⟩ := hnotxy
      have hidx_ne_x : p.support.idxOf x ≠ p.support.idxOf v := fun heq ↦ hvx <| by
        rw [← p.getVert_support_idxOf hvp, ← p.getVert_support_idxOf hxp, heq]
      have hidx_ne_y : p.support.idxOf v ≠ p.support.idxOf y := fun heq ↦ hvy <| by
        rw [← p.getVert_support_idxOf hvp, ← p.getVert_support_idxOf hyp, heq]
      have hxv : p.support.idxOf x < p.support.idxOf v :=
        lt_of_le_of_ne (hxmin v hvS) hidx_ne_x
      have hvy' : p.support.idxOf v < p.support.idxOf y :=
        lt_of_le_of_ne (hymax v hvS) hidx_ne_y
      have hy_le : p.support.idxOf y ≤ p.length := Walk.idxOf_le_length p hyp
      have h0 : 0 < p.support.idxOf v := Nat.lt_of_le_of_lt (Nat.zero_le _) hxv
      have hlt : p.support.idxOf v < p.length := lt_of_lt_of_le hvy' hy_le
      have hsub_eq : p.subpathBetween hxp hyp = q.subpathBetween hxq hyq :=
        hcons hxp hyp hxq hyq
      have hsub_inc : walkIncEdges p v ⊆ walkIncEdges q v := by
        intro e he
        have he1 := walkIncEdges_subset_subpath_of_strict_between hp hxp hyp hvp hxv hvy' he
        rw [hsub_eq] at he1
        obtain ⟨he_sub, hve⟩ := Finset.mem_filter.mp he1
        exact mem_walkIncEdges_iff.mpr
          ⟨q.edges_subpathBetween_subset hxq hyq (List.mem_toFinset.mp he_sub), hve⟩
      have hcard_p : (walkIncEdges p v).card = 2 :=
        card_walkIncEdges_eq_two_of_strict_interior hp hvp h0 hlt
      have hcard_le : (walkIncEdges q v).card ≤ (walkIncEdges p v).card := by
        rw [hcard_p]
        exact card_walkIncEdges_le_two hq v
      exact hne (Finset.eq_of_subset_of_card_le hsub_inc hcard_le)
    exact (Finset.card_le_card hDsub).trans Finset.card_le_two
  · have hDemp : D = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun v hvD ↦ hS ⟨v, ?_⟩
      obtain ⟨hvp, hvq, _⟩ := (Finset.mem_filter.mp hvD).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvp, hvq⟩
    simp [hDemp]

/-- **Coppersmith--Elkin edge-count bound** (finite index type version): for any finite graph `G`
on `n` vertices and any consistent family `π : ι → Σ p : V × V, G.Walk p.1 p.2` indexed by a finite
type `ι`, the union subgraph `G.pathFamilyGraph π` has at most `n + √(2n) · |ι|` edges. -/
theorem card_edgeFinset_pathFamilyGraph_univ_le (G : SimpleGraph V) [Fintype V]
    {ι : Type*} [Fintype ι] {π : ι → Σ p : V × V, G.Walk p.1 p.2}
    (hπ : G.IsConsistentPathFamily π)
    [Fintype (G.pathFamilyGraph π).edgeSet] :
    ((G.pathFamilyGraph π).edgeFinset.card : ℝ) ≤
      (Fintype.card V : ℝ) + Real.sqrt (2 * (Fintype.card V : ℝ)) * (Fintype.card ι : ℝ) := by
  classical
  let H := G.pathFamilyGraph π
  let C : V → Finset (Finset (Sym2 V)) := fun v ↦
    (Finset.univ.image (fun i : ι ↦ walkIncEdges (π i).2 v)).filter Finset.Nonempty
  let kv : V → ℕ := fun v ↦ (C v).card
  have hdeg_le_twice : ∀ v : V, H.degree v ≤ 2 * kv v := by
    intro v
    have hsub : H.incidenceFinset v ⊆ (C v).biUnion id := by
      intro e he
      rw [mem_incidenceFinset] at he
      obtain ⟨heH, hve⟩ : e ∈ H.edgeSet ∧ v ∈ e := he
      obtain ⟨i, hi⟩ := mem_edgeSet_pathFamilyGraph_iff.mp heH
      have he_inc : e ∈ walkIncEdges (π i).2 v := mem_walkIncEdges_iff.mpr ⟨hi, hve⟩
      refine Finset.mem_biUnion.mpr ⟨walkIncEdges (π i).2 v, ?_, he_inc⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩, ⟨e, he_inc⟩⟩
    rw [← H.card_incidenceFinset_eq_degree v]
    calc (H.incidenceFinset v).card
        ≤ ((C v).biUnion id).card := Finset.card_le_card hsub
      _ ≤ ∑ A ∈ C v, A.card := Finset.card_biUnion_le
      _ ≤ ∑ _A ∈ C v, 2 := by
          refine Finset.sum_le_sum fun A hA ↦ ?_
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hA).1
          exact card_walkIncEdges_le_two (hπ.1 i) v
      _ = 2 * kv v := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hdeg_le_sub : ∀ v : V, H.degree v ≤ 2 + 2 * (kv v - 1) := by
    intro v
    have := hdeg_le_twice v
    omega
  let P_all : Finset (ι × ι) := Finset.univ.filter (fun p : ι × ι ↦ p.1 ≠ p.2)
  let badAt : V → ι × ι → Prop := fun v p ↦
    v ∈ (π p.1).2.support ∧ v ∈ (π p.2).2.support ∧
      walkIncEdges (π p.1).2 v ≠ walkIncEdges (π p.2).2 v
  have hkv_pairs : ∀ v : V, kv v * (kv v - 1) ≤ (P_all.filter (badAt v)).card := by
    intro v
    have hexists_rep : ∀ A ∈ C v, ∃ i : ι, walkIncEdges (π i).2 v = A ∧ v ∈ (π i).2.support := by
      intro A hA
      obtain ⟨himg, e, he⟩ := Finset.mem_filter.mp hA
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp himg
      rw [← hi] at he
      obtain ⟨he_edges, hve⟩ := mem_walkIncEdges_iff.mp he
      exact ⟨i, hi, (π i).2.mem_support_of_mem_edges he_edges hve⟩
    let rep : C v → ι := fun A ↦ Classical.choose (hexists_rep A.1 A.2)
    have hrep_spec : ∀ A : C v,
        walkIncEdges (π (rep A)).2 v = A.1 ∧ v ∈ (π (rep A)).2.support :=
      fun A ↦ Classical.choose_spec (hexists_rep A.1 A.2)
    have hrep_inj : Function.Injective rep := by
      intro A B hAB
      apply Subtype.ext
      rw [← (hrep_spec A).1, ← (hrep_spec B).1, hAB]
    let offDiagCv : Finset (C v × C v) := (Finset.univ : Finset (C v)).offDiag
    have hoff_card : offDiagCv.card = kv v * (kv v - 1) := by
      rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_coe]
      change kv v * kv v - kv v = kv v * (kv v - 1)
      rcases kv v with _ | m
      · simp
      · rw [Nat.add_sub_cancel, Nat.mul_add, Nat.mul_one, Nat.add_sub_cancel]
    rw [← hoff_card]
    refine Finset.card_le_card_of_injOn (fun ab ↦ (rep ab.1, rep ab.2)) ?_ ?_
    · intro ab hab
      have hneAB : ab.1 ≠ ab.2 := (Finset.mem_offDiag.mp hab).2.2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · exact fun h ↦ hneAB (hrep_inj h)
      · refine ⟨(hrep_spec ab.1).2, (hrep_spec ab.2).2, ?_⟩
        rw [(hrep_spec ab.1).1, (hrep_spec ab.2).1]
        exact fun h ↦ hneAB (Subtype.ext h)
    · intro ab₁ _ ab₂ _ heq
      exact Prod.ext (hrep_inj (Prod.mk.inj heq).1) (hrep_inj (Prod.mk.inj heq).2)
  have hdouble_count : ∑ v : V, kv v * (kv v - 1) ≤ 2 * (Fintype.card ι) ^ 2 := by
    calc ∑ v : V, kv v * (kv v - 1)
        ≤ ∑ v : V, (P_all.filter (badAt v)).card :=
          Finset.sum_le_sum fun v _ ↦ hkv_pairs v
      _ = ∑ v : V, ∑ p ∈ P_all, (if badAt v p then 1 else 0) := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [Finset.card_filter]
      _ = ∑ p ∈ P_all, ∑ v : V, (if badAt v p then 1 else 0) := Finset.sum_comm
      _ = ∑ p ∈ P_all, (Finset.univ.filter (fun v : V ↦ badAt v p)).card := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.card_filter]
      _ ≤ ∑ _p ∈ P_all, 2 := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          exact card_disagree_walkIncEdges_le_two (hπ.1 p.1) (hπ.1 p.2)
            fun hu₁ hv₁ hu₂ hv₂ ↦ hπ.2 p.1 p.2 hu₁ hv₁ hu₂ hv₂
      _ = 2 * P_all.card := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ 2 * (Finset.univ : Finset (ι × ι)).card :=
          Nat.mul_le_mul_left 2 (Finset.card_le_card (Finset.subset_univ _))
      _ = 2 * (Fintype.card ι) ^ 2 := by
          simp [Fintype.card_prod, sq]
  have hsum_sq_nat : ∑ v : V, (kv v - 1) ^ 2 ≤ 2 * (Fintype.card ι) ^ 2 := by
    refine (Finset.sum_le_sum fun v _ ↦ ?_).trans hdouble_count
    rcases kv v with _ | m
    · simp
    · simp only [Nat.add_sub_cancel, sq]
      exact Nat.mul_le_mul_right m (Nat.le_succ m)
  have hcs : (∑ v : V, ((kv v - 1 : ℕ) : ℝ)) ≤
      Real.sqrt (2 * (Fintype.card V : ℝ)) * (Fintype.card ι : ℝ) := by
    have hsq : (∑ v : V, ((kv v - 1 : ℕ) : ℝ)) ^ 2 ≤
        (Real.sqrt (2 * (Fintype.card V : ℝ)) * (Fintype.card ι : ℝ)) ^ 2 := by
      have hcs1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V)
        (fun _ ↦ (1 : ℝ)) (fun v ↦ ((kv v - 1 : ℕ) : ℝ))
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_one] at hcs1
      have hsq_real : ∑ v : V, ((kv v - 1 : ℕ) : ℝ) ^ 2 ≤ 2 * (Fintype.card ι : ℝ) ^ 2 := by
        exact_mod_cast hsum_sq_nat
      have h2n_nonneg : (0 : ℝ) ≤ 2 * (Fintype.card V : ℝ) := by positivity
      calc (∑ v : V, ((kv v - 1 : ℕ) : ℝ)) ^ 2
          ≤ (Fintype.card V : ℝ) * ∑ v : V, ((kv v - 1 : ℕ) : ℝ) ^ 2 := hcs1
        _ ≤ (Fintype.card V : ℝ) * (2 * (Fintype.card ι : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hsq_real (Nat.cast_nonneg _)
        _ = (2 * (Fintype.card V : ℝ)) * (Fintype.card ι : ℝ) ^ 2 := by ring
        _ = (Real.sqrt (2 * (Fintype.card V : ℝ))) ^ 2 * (Fintype.card ι : ℝ) ^ 2 := by
            rw [Real.sq_sqrt h2n_nonneg]
        _ = (Real.sqrt (2 * (Fintype.card V : ℝ)) * (Fintype.card ι : ℝ)) ^ 2 := by ring
    have hrhs_nonneg : 0 ≤ Real.sqrt (2 * (Fintype.card V : ℝ)) * (Fintype.card ι : ℝ) := by
      positivity
    exact le_of_sq_le_sq hsq hrhs_nonneg
  have hfintype_eq : ‹Fintype H.edgeSet› = H.fintypeEdgeSet := Subsingleton.elim _ _
  have hcard_eq : (@edgeFinset V H ‹Fintype H.edgeSet›).card =
      (@edgeFinset V H H.fintypeEdgeSet).card := by
    congr 2
  have h2edges_nat : 2 * (@edgeFinset V H ‹Fintype H.edgeSet›).card ≤
      2 * Fintype.card V + 2 * ∑ v : V, (kv v - 1) := by
    rw [hcard_eq]
    calc 2 * (@edgeFinset V H H.fintypeEdgeSet).card
        = ∑ v : V, H.degree v := H.sum_degrees_eq_twice_card_edges.symm
      _ ≤ ∑ v : V, (2 + 2 * (kv v - 1)) := Finset.sum_le_sum fun v _ ↦ hdeg_le_sub v
      _ = 2 * Fintype.card V + 2 * ∑ v : V, (kv v - 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
            mul_comm _ 2, ← Finset.mul_sum]
  have h2edges_real : 2 * ((@edgeFinset V H ‹Fintype H.edgeSet›).card : ℝ) ≤
      2 * (Fintype.card V : ℝ) + 2 * ∑ v : V, ((kv v - 1 : ℕ) : ℝ) := by
    exact_mod_cast h2edges_nat
  linarith

/-- **Coppersmith--Elkin edge-count bound** (`Finset` index version): for any finite graph `G` on
`n` vertices, any finite index set `s : Finset ι`, and any consistent path family `π`, the union
subgraph of `{π i | i ∈ s}` has at most `n + √(2n) · |s|` edges. -/
theorem card_edgeFinset_pathFamilyGraph_le (G : SimpleGraph V) [Fintype V]
    {ι : Type*} (s : Finset ι) {π : ι → Σ p : V × V, G.Walk p.1 p.2}
    (hπ : G.IsConsistentPathFamily π)
    [Fintype (G.pathFamilyGraph (fun i : s ↦ π i.1)).edgeSet] :
    ((G.pathFamilyGraph (fun i : s ↦ π i.1)).edgeFinset.card : ℝ) ≤
      (Fintype.card V : ℝ) + Real.sqrt (2 * (Fintype.card V : ℝ)) * (s.card : ℝ) := by
  have h := G.card_edgeFinset_pathFamilyGraph_univ_le (π := fun i : s ↦ π i.1)
    (hπ.comp Subtype.val)
  simpa using h

end CoppersmithElkin

/-! ### Canonical consistent shortest-path system and distance preservers -/

section CanonicalShortestPaths

private lemma sum_range_two_pow_lt (n : ℕ) : ∑ k ∈ Finset.range n, 2 ^ k < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.pow_succ]
    omega

private lemma sum_two_pow_fin_lt (m : ℕ) (S : Finset (Fin m)) :
    ∑ i ∈ S, 2 ^ (i : ℕ) < 2 ^ m := by
  have hsub : S.image Fin.val ⊆ Finset.range m := fun _ hk ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_range.mpr i.2
  calc ∑ i ∈ S, 2 ^ (i : ℕ)
      = ∑ k ∈ S.image Fin.val, 2 ^ k := (Finset.sum_image fun _ _ _ _ h ↦ Fin.ext h).symm
    _ ≤ ∑ k ∈ Finset.range m, 2 ^ k := Finset.sum_le_sum_of_subset hsub
    _ < 2 ^ m := sum_range_two_pow_lt m

private lemma finset_eq_of_sum_two_pow_eq :
    ∀ {m : ℕ} {S T : Finset ℕ},
      (∀ i ∈ S, i < m) → (∀ i ∈ T, i < m) →
      ∑ i ∈ S, 2 ^ i = ∑ i ∈ T, 2 ^ i → S = T
  | 0, S, T, hS, hT, _ => by
    have hSe : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦ by have := hS i hi; omega
    have hTe : T = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦ by have := hT i hi; omega
    rw [hSe, hTe]
  | m + 1, S, T, hS, hT, hsum => by
    have hbound : ∀ U : Finset ℕ, (∀ i ∈ U, i < m + 1) → m ∉ U → ∑ i ∈ U, 2 ^ i < 2 ^ m := by
      intro U hU hmU
      have hsub : U ⊆ Finset.range m := fun i hi ↦ by
        have hlt := hU i hi
        have hne : i ≠ m := fun h ↦ hmU (h ▸ hi)
        exact Finset.mem_range.mpr (by omega)
      exact (Finset.sum_le_sum_of_subset hsub).trans_lt (sum_range_two_pow_lt m)
    have hm_iff : m ∈ S ↔ m ∈ T :=
      ⟨fun hmS ↦ by
        by_contra hmT
        have hge := Finset.single_le_sum (f := fun i ↦ 2 ^ i) (fun _ _ ↦ Nat.zero_le _) hmS
        have hlt := hbound T hT hmT
        omega,
       fun hmT ↦ by
        by_contra hmS
        have hge := Finset.single_le_sum (f := fun i ↦ 2 ^ i) (fun _ _ ↦ Nat.zero_le _) hmT
        have hlt := hbound S hS hmS
        omega⟩
    by_cases hmS : m ∈ S
    · have hmT : m ∈ T := hm_iff.mp hmS
      have hS_er : ∀ i ∈ S.erase m, i < m := fun i hi ↦ by
        have := hS i (Finset.mem_of_mem_erase hi); have := Finset.ne_of_mem_erase hi; omega
      have hT_er : ∀ i ∈ T.erase m, i < m := fun i hi ↦ by
        have := hT i (Finset.mem_of_mem_erase hi); have := Finset.ne_of_mem_erase hi; omega
      have hsum_er : ∑ i ∈ S.erase m, 2 ^ i = ∑ i ∈ T.erase m, 2 ^ i := by
        have h1 := Finset.add_sum_erase S (fun i ↦ 2 ^ i) hmS
        have h2 := Finset.add_sum_erase T (fun i ↦ 2 ^ i) hmT
        omega
      rw [← Finset.insert_erase hmS, ← Finset.insert_erase hmT,
        finset_eq_of_sum_two_pow_eq hS_er hT_er hsum_er]
    · have hmT : m ∉ T := fun h ↦ hmS (hm_iff.mpr h)
      have hS' : ∀ i ∈ S, i < m := fun i hi ↦ by
        have := hS i hi; have : i ≠ m := fun h ↦ hmS (h ▸ hi); omega
      have hT' : ∀ i ∈ T, i < m := fun i hi ↦ by
        have := hT i hi; have : i ≠ m := fun h ↦ hmT (h ▸ hi); omega
      exact finset_eq_of_sum_two_pow_eq hS' hT' hsum

private def perturbedEdgeWt [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]
    (eIdx : G.edgeFinset ≃ Fin G.edgeFinset.card) (e : Sym2 V) : ℕ :=
  if he : e ∈ G.edgeFinset then 2 ^ G.edgeFinset.card + 2 ^ (eIdx ⟨e, he⟩ : ℕ) else 0

private def perturbedWalkWt [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]
    (eIdx : G.edgeFinset ≃ Fin G.edgeFinset.card) {u v : V} (p : G.Walk u v) : ℕ :=
  ∑ e ∈ p.edges.toFinset, perturbedEdgeWt eIdx e

private lemma perturbedWalkWt_split [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]
    (eIdx : G.edgeFinset ≃ Fin G.edgeFinset.card) {u v : V} {p : G.Walk u v} (hp : p.IsPath) :
    let hmem : ∀ e ∈ p.edges.toFinset, e ∈ G.edgeFinset := fun _ he ↦
      G.mem_edgeFinset.mpr (p.edges_subset_edgeSet (List.mem_toFinset.mp he))
    perturbedWalkWt eIdx p =
      p.length * 2 ^ G.edgeFinset.card +
        ∑ i ∈ p.edges.toFinset.attach.image (fun e ↦ eIdx ⟨e.1, hmem e.1 e.2⟩), 2 ^ (i : ℕ) := by
  intro hmem
  have hcard : p.edges.toFinset.card = p.length := by
    rw [List.toFinset_card_of_nodup hp.isTrail.edges_nodup, Walk.length_edges]
  rw [Finset.sum_image fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj (eIdx.injective h))]
  calc perturbedWalkWt eIdx p
      = ∑ e ∈ p.edges.toFinset.attach, perturbedEdgeWt eIdx e.1 := (Finset.sum_attach _ _).symm
    _ = ∑ e ∈ p.edges.toFinset.attach,
          (2 ^ G.edgeFinset.card + 2 ^ (eIdx ⟨e.1, hmem e.1 e.2⟩ : ℕ)) := by
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        dsimp only [perturbedEdgeWt]
        rw [dite_eq_left_of_eq_true (eq_true (hmem e.1 e.2))]
    _ = p.length * 2 ^ G.edgeFinset.card +
          ∑ e ∈ p.edges.toFinset.attach, 2 ^ (eIdx ⟨e.1, hmem e.1 e.2⟩ : ℕ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_attach, hcard, smul_eq_mul]

private lemma perturbedWalkWt_lt_of_length_lt [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (eIdx : G.edgeFinset ≃ Fin G.edgeFinset.card)
    {u₁ v₁ u₂ v₂ : V} {p : G.Walk u₁ v₁} {q : G.Walk u₂ v₂}
    (hp : p.IsPath) (hq : q.IsPath) (hlen : p.length < q.length) :
    perturbedWalkWt eIdx p < perturbedWalkWt eIdx q := by
  rw [perturbedWalkWt_split eIdx hp, perturbedWalkWt_split eIdx hq]
  have hlt := sum_two_pow_fin_lt G.edgeFinset.card
    (p.edges.toFinset.attach.image (fun e ↦
      eIdx ⟨e.1, G.mem_edgeFinset.mpr (p.edges_subset_edgeSet (List.mem_toFinset.mp e.2))⟩))
  have hle : (p.length + 1) * 2 ^ G.edgeFinset.card ≤ q.length * 2 ^ G.edgeFinset.card :=
    Nat.mul_le_mul_right _ hlen
  rw [Nat.add_mul, Nat.one_mul] at hle
  omega

private lemma edgeSet_eq_of_perturbedWalkWt_eq [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (eIdx : G.edgeFinset ≃ Fin G.edgeFinset.card)
    {u₁ v₁ u₂ v₂ : V} {p : G.Walk u₁ v₁} {q : G.Walk u₂ v₂}
    (hp : p.IsPath) (hq : q.IsPath) (hwt : perturbedWalkWt eIdx p = perturbedWalkWt eIdx q) :
    p.edgeSet = q.edgeSet := by
  have hlen_eq : p.length = q.length := by
    rcases lt_trichotomy p.length q.length with hlt | heq | hgt
    · exact absurd hwt (ne_of_lt (perturbedWalkWt_lt_of_length_lt eIdx hp hq hlt))
    · exact heq
    · exact absurd hwt (ne_of_gt (perturbedWalkWt_lt_of_length_lt eIdx hq hp hgt))
  let hmemGp : ∀ e ∈ p.edges.toFinset, e ∈ G.edgeFinset := fun _ he ↦
    G.mem_edgeFinset.mpr (p.edges_subset_edgeSet (List.mem_toFinset.mp he))
  let hmemGq : ∀ e ∈ q.edges.toFinset, e ∈ G.edgeFinset := fun _ he ↦
    G.mem_edgeFinset.mpr (q.edges_subset_edgeSet (List.mem_toFinset.mp he))
  let Ip := p.edges.toFinset.attach.image (fun e ↦ eIdx ⟨e.1, hmemGp e.1 e.2⟩)
  let Iq := q.edges.toFinset.attach.image (fun e ↦ eIdx ⟨e.1, hmemGq e.1 e.2⟩)
  have hsum_eq : ∑ k ∈ Ip.image Fin.val, 2 ^ k = ∑ k ∈ Iq.image Fin.val, 2 ^ k := by
    rw [Finset.sum_image fun _ _ _ _ h ↦ Fin.ext h, Finset.sum_image fun _ _ _ _ h ↦ Fin.ext h]
    have hsplit := hwt
    rw [perturbedWalkWt_split eIdx hp, perturbedWalkWt_split eIdx hq, hlen_eq] at hsplit
    exact Nat.add_left_cancel hsplit
  have hIpIq_val : Ip.image Fin.val = Iq.image Fin.val :=
    finset_eq_of_sum_two_pow_eq
      (fun _ hk ↦ by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk; exact i.2)
      (fun _ hk ↦ by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk; exact i.2)
      hsum_eq
  ext e
  simp only [Walk.mem_edgeSet, ← List.mem_toFinset]
  constructor
  · intro hep
    have hk : (eIdx ⟨e, hmemGp e hep⟩ : ℕ) ∈ Iq.image Fin.val := by
      rw [← hIpIq_val]
      exact Finset.mem_image.mpr ⟨eIdx ⟨e, hmemGp e hep⟩,
        Finset.mem_image.mpr ⟨⟨e, hep⟩, Finset.mem_attach _ _, rfl⟩, rfl⟩
    obtain ⟨i, hiIq, hival⟩ := Finset.mem_image.mp hk
    obtain ⟨e', _, rfl⟩ := Finset.mem_image.mp hiIq
    have heeq := eIdx.injective (Fin.ext hival.symm)
    exact (Subtype.mk.inj heeq) ▸ e'.2
  · intro heq
    have hk : (eIdx ⟨e, hmemGq e heq⟩ : ℕ) ∈ Ip.image Fin.val := by
      rw [hIpIq_val]
      exact Finset.mem_image.mpr ⟨eIdx ⟨e, hmemGq e heq⟩,
        Finset.mem_image.mpr ⟨⟨e, heq⟩, Finset.mem_attach _ _, rfl⟩, rfl⟩
    obtain ⟨i, hiIp, hival⟩ := Finset.mem_image.mp hk
    obtain ⟨e', _, rfl⟩ := Finset.mem_image.mp hiIp
    have heeq := eIdx.injective (Fin.ext hival.symm)
    exact (Subtype.mk.inj heeq) ▸ e'.2

private lemma perturbedWalkWt_subwalk_le [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]
    (eIdx : G.edgeFinset ≃ Fin G.edgeFinset.card)
    {a b u v : V} {p : G.Walk a b} (hp : p.IsPath)
    (hp_min : ∀ P : G.Walk a b, P.IsPath → perturbedWalkWt eIdx p ≤ perturbedWalkWt eIdx P)
    {q : G.Walk u v} (hq_sub : q.IsSubwalk p) (r : G.Walk u v) :
    perturbedWalkWt eIdx q ≤ perturbedWalkWt eIdx r := by
  obtain ⟨ru, rv, rfl⟩ := hq_sub
  let p_full : G.Walk a b := (ru.append q).append rv
  by_contra hlt_not
  have hlt : perturbedWalkWt eIdx r < perturbedWalkWt eIdx q := Nat.lt_of_not_ge hlt_not
  let w' : G.Walk a b := (ru.append r).append rv
  let p' : G.Walk a b := w'.bypass
  have hdisj_ru_q : Disjoint ru.edges.toFinset q.edges.toFinset :=
    List.disjoint_toFinset_iff_disjoint.mpr
      (Walk.isTrail_append ru q |>.mp hp.isTrail.of_append_left).2.2
  have hdisj_ruq_rv : Disjoint (ru.edges.toFinset ∪ q.edges.toFinset) rv.edges.toFinset := by
    have hd := (Walk.isTrail_append (ru.append q) rv |>.mp hp.isTrail).2.2
    have h1 : (ru.append q).edges.toFinset = ru.edges.toFinset ∪ q.edges.toFinset := by
      ext e; simp
    exact h1 ▸ List.disjoint_toFinset_iff_disjoint.mpr hd
  have hp_edges_eq : p_full.edges.toFinset =
      (ru.edges.toFinset ∪ rv.edges.toFinset) ∪ q.edges.toFinset := by
    ext e
    simp only [p_full, Walk.edges_append, List.mem_toFinset, List.mem_append, Finset.mem_union]
    tauto
  have hdisj_out_q : Disjoint (ru.edges.toFinset ∪ rv.edges.toFinset) q.edges.toFinset :=
    Finset.disjoint_union_left.mpr
      ⟨hdisj_ru_q, (Finset.disjoint_union_left.mp hdisj_ruq_rv).2.symm⟩
  have hp_wt : perturbedWalkWt eIdx p_full =
      (∑ e ∈ ru.edges.toFinset ∪ rv.edges.toFinset, perturbedEdgeWt eIdx e) +
        perturbedWalkWt eIdx q := by
    simp only [perturbedWalkWt]
    rw [hp_edges_eq, Finset.sum_union hdisj_out_q]
  have hp'_sub : p'.edges.toFinset ⊆
      (ru.edges.toFinset ∪ rv.edges.toFinset) ∪ r.edges.toFinset := by
    intro e he
    have he_w' : e ∈ w'.edges := w'.edges_bypass_subset_edges (List.mem_toFinset.mp he)
    simp only [w', Walk.edges_append, List.mem_append] at he_w'
    simp only [Finset.mem_union, List.mem_toFinset]
    tauto
  have hsum_union :
      ∑ e ∈ (ru.edges.toFinset ∪ rv.edges.toFinset) ∪ r.edges.toFinset, perturbedEdgeWt eIdx e ≤
        (∑ e ∈ ru.edges.toFinset ∪ rv.edges.toFinset, perturbedEdgeWt eIdx e) +
          perturbedWalkWt eIdx r := by
    have h := Finset.sum_union_inter
      (s₁ := ru.edges.toFinset ∪ rv.edges.toFinset) (s₂ := r.edges.toFinset)
      (f := perturbedEdgeWt eIdx)
    simp only [perturbedWalkWt]
    omega
  have hp'_wt : perturbedWalkWt eIdx p' ≤
      (∑ e ∈ ru.edges.toFinset ∪ rv.edges.toFinset, perturbedEdgeWt eIdx e) +
        perturbedWalkWt eIdx r :=
    (Finset.sum_le_sum_of_subset hp'_sub).trans hsum_union
  have hmin_le : perturbedWalkWt eIdx p_full ≤ perturbedWalkWt eIdx p' :=
    hp_min p' w'.bypass_isPath
  omega

/-- **Canonical consistent shortest-path system**: every graph `G` on a finite vertex type `V`
admits a family of shortest simple paths `π` indexed by all reachable pairs `(u, v)` that is
consistent, symmetric under path reversal, and closed under taking `subpathBetween` subpaths. -/
theorem exists_consistent_shortest_path_family (G : SimpleGraph V) [Finite V] :
    ∃ π : {p : V × V // G.Reachable p.1 p.2} → Σ p : V × V, G.Walk p.1 p.2,
      (∀ r : {p : V × V // G.Reachable p.1 p.2}, (π r).1 = r.1) ∧
      (∀ r : {p : V × V // G.Reachable p.1 p.2}, (π r).2.length = G.dist r.1.1 r.1.2) ∧
      G.IsConsistentPathFamily π ∧
      ∀ (r : {p : V × V // G.Reachable p.1 p.2}) {u v : V}
        (hu : u ∈ (π r).2.support) (hv : v ∈ (π r).2.support),
        ((π r).2.subpathBetween hu hv).edgeSet =
          (π ⟨(u, v), (π r).2.subpathBetween hu hv |>.reachable⟩).2.edgeSet := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let eIdx : G.edgeFinset ≃ Fin G.edgeFinset.card := G.edgeFinset.equivFin
  have hexists_min_path : ∀ (u v : V), G.Reachable u v →
      ∃ p : G.Walk u v, p.IsPath ∧
        ∀ q : G.Walk u v, q.IsPath → perturbedWalkWt eIdx p ≤ perturbedWalkWt eIdx q := by
    intro u v hreach
    let Wset : Set ℕ := {w : ℕ | ∃ p : G.Walk u v, p.IsPath ∧ perturbedWalkWt eIdx p = w}
    obtain ⟨p₀, hp₀, _⟩ := hreach.exists_path_of_dist
    obtain ⟨p, hp, hp_eq⟩ := Nat.sInf_mem (⟨perturbedWalkWt eIdx p₀, p₀, hp₀, rfl⟩ : Wset.Nonempty)
    exact ⟨p, hp, fun q hq ↦ hp_eq ▸ Nat.sInf_le ⟨q, hq, rfl⟩⟩
  let minPath : ∀ r : {p : V × V // G.Reachable p.1 p.2}, G.Walk r.1.1 r.1.2 :=
    fun r ↦ Classical.choose (hexists_min_path r.1.1 r.1.2 r.2)
  have hminPath_spec : ∀ r : {p : V × V // G.Reachable p.1 p.2},
      (minPath r).IsPath ∧
        ∀ q : G.Walk r.1.1 r.1.2, q.IsPath →
          perturbedWalkWt eIdx (minPath r) ≤ perturbedWalkWt eIdx q :=
    fun r ↦ Classical.choose_spec (hexists_min_path r.1.1 r.1.2 r.2)
  have hwt_rev : ∀ {u v : V} (p : G.Walk u v),
      perturbedWalkWt eIdx p.reverse = perturbedWalkWt eIdx p := by
    intro u v p
    have hset : p.reverse.edges.toFinset = p.edges.toFinset := by ext; simp
    simp only [perturbedWalkWt, hset]
  have hsubpath_edgeSet : ∀ (r : {p : V × V // G.Reachable p.1 p.2}) {u v : V}
      (hu : u ∈ (minPath r).support) (hv : v ∈ (minPath r).support),
      ((minPath r).subpathBetween hu hv).edgeSet =
        (minPath ⟨(u, v), ((minPath r).subpathBetween hu hv).reachable⟩).edgeSet := by
    intro r u v hu hv
    let sub := (minPath r).subpathBetween hu hv
    let r_uv : {p : V × V // G.Reachable p.1 p.2} := ⟨(u, v), sub.reachable⟩
    have hsub_path : sub.IsPath := (hminPath_spec r).1.subpathBetween hu hv
    have hsub_wt_le : perturbedWalkWt eIdx sub ≤ perturbedWalkWt eIdx (minPath r_uv) := by
      rcases (minPath r).subpathBetween_isSubwalk_or_reverse hu hv with hsw | hsw
      · exact perturbedWalkWt_subwalk_le eIdx (hminPath_spec r).1 (hminPath_spec r).2 hsw
          (minPath r_uv)
      · rw [← hwt_rev sub, ← hwt_rev (minPath r_uv)]
        exact perturbedWalkWt_subwalk_le eIdx (hminPath_spec r).1 (hminPath_spec r).2 hsw
          (minPath r_uv).reverse
    have hmin_wt_le := (hminPath_spec r_uv).2 sub hsub_path
    exact edgeSet_eq_of_perturbedWalkWt_eq eIdx hsub_path (hminPath_spec r_uv).1
      (le_antisymm hsub_wt_le hmin_wt_le)
  let π : {p : V × V // G.Reachable p.1 p.2} → Σ p : V × V, G.Walk p.1 p.2 :=
    fun r ↦ ⟨r.1, minPath r⟩
  refine ⟨π, fun _ ↦ rfl, ?_, ?_, fun r _ _ hu hv ↦ hsubpath_edgeSet r hu hv⟩
  · intro r
    obtain ⟨q, hq_path, hq_len⟩ := r.2.exists_path_of_dist
    have hle : (minPath r).length ≤ q.length := by
      by_contra hnot
      have hwt_lt := perturbedWalkWt_lt_of_length_lt eIdx hq_path (hminPath_spec r).1
        (Nat.lt_of_not_ge hnot)
      have hwt_le := (hminPath_spec r).2 q hq_path
      omega
    exact le_antisymm (hq_len ▸ hle) (SimpleGraph.dist_le (minPath r))
  · refine isConsistentPathFamily_iff_edgeSet.mpr ⟨fun r ↦ (hminPath_spec r).1, ?_⟩
    intro r₁ r₂ u v hu₁ hv₁ hu₂ hv₂
    have h1 := hsubpath_edgeSet r₁ hu₁ hv₁
    have h2 := hsubpath_edgeSet r₂ hu₂ hv₂
    have hr_eq : (⟨(u, v), ((minPath r₁).subpathBetween hu₁ hv₁).reachable⟩ :
        {p : V × V // G.Reachable p.1 p.2}) =
        ⟨(u, v), ((minPath r₂).subpathBetween hu₂ hv₂).reachable⟩ := rfl
    exact h1.trans (hr_eq ▸ h2.symm)

/-- **Pairwise distance preserver edge-count bound**: for any finite graph `G` on `n` vertices and
any finite set of demand pairs `P : Finset (V × V)`, there exists a distance preserver `H ≤ G` for
`P` with at most `n + √(2n) · |P|` edges. -/
theorem exists_distPreserver_card_le (G : SimpleGraph V) [Fintype V]
    (P : Finset (V × V)) :
    ∃ H : SimpleGraph V,
      G.IsDistPreserver (P : Set (V × V)) H ∧
      ∀ [Fintype H.edgeSet],
        (H.edgeFinset.card : ℝ) ≤
          (Fintype.card V : ℝ) + Real.sqrt (2 * (Fintype.card V : ℝ)) * (P.card : ℝ) := by
  classical
  obtain ⟨π, hπ_fst, hπ_len, hπ_cons, _⟩ := G.exists_consistent_shortest_path_family
  let Preach : Finset {p : V × V // G.Reachable p.1 p.2} :=
    P.attach.biUnion fun p ↦
      if hr : G.Reachable p.1.1 p.1.2 then {⟨p.1, hr⟩} else ∅
  have hPreach_card : Preach.card ≤ P.card := by
    calc Preach.card
        ≤ ∑ p ∈ P.attach,
            (if hr : G.Reachable p.1.1 p.1.2 then
              ({⟨p.1, hr⟩} : Finset {p : V × V // G.Reachable p.1 p.2}) else ∅).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ P.attach, 1 := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          split_ifs <;> simp
      _ = P.card := by simp
  let H : SimpleGraph V := G.pathFamilyGraph (fun r : Preach ↦ π r.1)
  refine ⟨H, ⟨G.pathFamilyGraph_le _, ?_⟩, ?_⟩
  · intro p hp
    have hp_fin : p ∈ P := Finset.mem_coe.mp hp
    by_cases hr : G.Reachable p.1 p.2
    · refine le_antisymm ?_ (edist_anti (G.pathFamilyGraph_le _))
      have hmem : (⟨p, hr⟩ : {q : V × V // G.Reachable q.1 q.2}) ∈ Preach := by
        refine Finset.mem_biUnion.mpr ⟨⟨p, hp_fin⟩, Finset.mem_attach _ _, ?_⟩
        simp [hr]
      let idx : Preach := ⟨⟨p, hr⟩, hmem⟩
      have hed := G.edist_pathFamilyGraph_le_length (fun r : Preach ↦ π r.1) idx
      have hfst : (π idx.1).1 = p := hπ_fst idx.1
      have hp1 : (π idx.1).1.1 = p.1 := congrArg Prod.fst hfst
      have hp2 : (π idx.1).1.2 = p.2 := congrArg Prod.snd hfst
      calc H.edist p.1 p.2
          = H.edist (π idx.1).1.1 (π idx.1).1.2 := by rw [hp1, hp2]
        _ ≤ (π idx.1).2.length := hed
        _ = G.dist p.1 p.2 := by rw [hπ_len idx.1]
        _ = G.edist p.1 p.2 := hr.coe_dist_eq_edist
    · have hnotH : ¬ H.Reachable p.1 p.2 := fun hrH ↦ hr (hrH.mono (G.pathFamilyGraph_le _))
      rw [edist_eq_top_of_not_reachable hr, edist_eq_top_of_not_reachable hnotH]
  · intro _
    have hbound := G.card_edgeFinset_pathFamilyGraph_le Preach hπ_cons
    have hcard_le : (Preach.card : ℝ) ≤ (P.card : ℝ) := Nat.cast_le.mpr hPreach_card
    have hsqrt_nn : 0 ≤ Real.sqrt (2 * (Fintype.card V : ℝ)) := Real.sqrt_nonneg _
    have hmul : Real.sqrt (2 * (Fintype.card V : ℝ)) * (Preach.card : ℝ) ≤
        Real.sqrt (2 * (Fintype.card V : ℝ)) * (P.card : ℝ) :=
      mul_le_mul_of_nonneg_left hcard_le hsqrt_nn
    linarith

/-- **Subset distance preserver edge-count bound**: for any finite graph `G` on `n` vertices and
any vertex subset `S : Finset V`, there exists a distance preserver `H ≤ G` for `S ×ˢ S` with at
most `n + √(2n) · |S|²` edges. -/
theorem exists_distPreserver_subset_card_le (G : SimpleGraph V) [Fintype V]
    (S : Finset V) :
    ∃ H : SimpleGraph V,
      G.IsDistPreserver ((S ×ˢ S : Finset (V × V)) : Set (V × V)) H ∧
      ∀ [Fintype H.edgeSet],
        (H.edgeFinset.card : ℝ) ≤
          (Fintype.card V : ℝ) + Real.sqrt (2 * (Fintype.card V : ℝ)) * (S.card : ℝ) ^ 2 := by
  obtain ⟨H, hpres, hcard⟩ := G.exists_distPreserver_card_le (S ×ˢ S)
  refine ⟨H, hpres, fun [Fintype H.edgeSet] ↦ ?_⟩
  have h := hcard
  have hprod : ((S ×ˢ S).card : ℝ) = (S.card : ℝ) ^ 2 := by
    rw [Finset.card_product]
    push_cast
    ring
  rwa [hprod] at h

end CanonicalShortestPaths

/-! ### Non-vacuity `[Nontrivial]` witnesses -/

section Witnesses

private lemma cycleGraph4_adj_01 : (cycleGraph 4).Adj 0 1 := by decide

private lemma cycleGraph4_adj_12 : (cycleGraph 4).Adj 1 2 := by decide

private lemma cycleGraph4_adj_03 : (cycleGraph 4).Adj 0 3 := by decide

private lemma cycleGraph4_adj_32 : (cycleGraph 4).Adj 3 2 := by decide

private def c4TopPath : (cycleGraph 4).Walk 0 2 :=
  Walk.cons cycleGraph4_adj_01 (Walk.cons cycleGraph4_adj_12 Walk.nil)

private def c4BotPath : (cycleGraph 4).Walk 0 2 :=
  Walk.cons cycleGraph4_adj_03 (Walk.cons cycleGraph4_adj_32 Walk.nil)

private def c4HalfPath : (cycleGraph 4).Walk 0 1 :=
  Walk.cons cycleGraph4_adj_01 Walk.nil

private lemma c4TopPath_isPath : c4TopPath.IsPath :=
  Walk.IsPath.mk' (by decide)

private lemma c4BotPath_isPath : c4BotPath.IsPath :=
  Walk.IsPath.mk' (by decide)

private lemma c4HalfPath_isPath : c4HalfPath.IsPath :=
  Walk.IsPath.mk' (by decide)

private lemma c4Half_top_subpath_edgeSet_eq {u v : Fin 4}
    (hu₁ : u ∈ c4HalfPath.support) (hv₁ : v ∈ c4HalfPath.support)
    (hu₂ : u ∈ c4TopPath.support) (hv₂ : v ∈ c4TopPath.support) :
    (c4HalfPath.subpathBetween hu₁ hv₁).edgeSet =
      (c4TopPath.subpathBetween hu₂ hv₂).edgeSet := by
  have hsub_half : c4HalfPath.IsSubwalk c4TopPath :=
    ⟨Walk.nil, Walk.cons cycleGraph4_adj_12 Walk.nil, rfl⟩
  have hu_mem : u = 0 ∨ u = 1 := by
    simpa [c4HalfPath] using hu₁
  have hv_mem : v = 0 ∨ v = 1 := by
    simpa [c4HalfPath] using hv₁
  rcases hu_mem with rfl | rfl <;> rcases hv_mem with rfl | rfl
  · simp [c4HalfPath_isPath.subpathBetween_self, c4TopPath_isPath.subpathBetween_self]
  · rw [← c4HalfPath_isPath.eq_subpathBetween_of_isSubwalk (Walk.isSubwalk_rfl _) hu₁ hv₁,
        ← c4TopPath_isPath.eq_subpathBetween_of_isSubwalk hsub_half hu₂ hv₂]
  · rw [c4HalfPath_isPath.edgeSet_subpathBetween_comm hu₁ hv₁,
        c4TopPath_isPath.edgeSet_subpathBetween_comm hu₂ hv₂,
        ← c4HalfPath_isPath.eq_subpathBetween_of_isSubwalk (Walk.isSubwalk_rfl _) hv₁ hu₁,
        ← c4TopPath_isPath.eq_subpathBetween_of_isSubwalk hsub_half hv₂ hu₂]
  · simp [c4HalfPath_isPath.subpathBetween_self, c4TopPath_isPath.subpathBetween_self]

/-- Positive nontrivial witness for `IsConsistentPathFamily`: the two distinct simple paths
`0 - 1 - 2` and `0 - 1` in `cycleGraph 4` form a consistent path family. -/
theorem exists_nontrivial_isConsistentPathFamily_witness :
    ∃ (G : SimpleGraph (Fin 4)) (π : Bool → Σ p : Fin 4 × Fin 4, G.Walk p.1 p.2),
      π true ≠ π false ∧ G.IsConsistentPathFamily π := by
  let π : Bool → Σ p : Fin 4 × Fin 4, (cycleGraph 4).Walk p.1 p.2 :=
    fun b ↦ Bool.rec ⟨(0, 1), c4HalfPath⟩ ⟨(0, 2), c4TopPath⟩ b
  refine ⟨cycleGraph 4, π, ?_, ?_⟩
  · intro heq
    have h1 : (π true).1.2 = (π false).1.2 := congrArg (fun x ↦ x.1.2) heq
    exact absurd h1 (by decide)
  · refine isConsistentPathFamily_iff_edgeSet.mpr ⟨?_, ?_⟩
    · intro b
      cases b
      · exact c4HalfPath_isPath
      · exact c4TopPath_isPath
    · intro i j u v hu₁ hv₁ hu₂ hv₂
      cases i <;> cases j
      · rfl
      · exact c4Half_top_subpath_edgeSet_eq hu₁ hv₁ hu₂ hv₂
      · exact (c4Half_top_subpath_edgeSet_eq hu₂ hv₂ hu₁ hv₁).symm
      · rfl

/-- Negative nontrivial witness for `IsConsistentPathFamily`: the two shortest paths `0 - 1 - 2`
and `0 - 3 - 2` between `0` and `2` in `cycleGraph 4` are simple paths whose two-element family is
not consistent. -/
theorem exists_nontrivial_not_isConsistentPathFamily_witness :
    ∃ (G : SimpleGraph (Fin 4)) (π : Bool → Σ p : Fin 4 × Fin 4, G.Walk p.1 p.2),
      (∀ b : Bool, (π b).2.IsPath) ∧ ¬ G.IsConsistentPathFamily π := by
  let π : Bool → Σ p : Fin 4 × Fin 4, (cycleGraph 4).Walk p.1 p.2 :=
    fun b ↦ Bool.rec ⟨(0, 2), c4BotPath⟩ ⟨(0, 2), c4TopPath⟩ b
  refine ⟨cycleGraph 4, π, ?_, ?_⟩
  · intro b
    cases b
    · exact c4BotPath_isPath
    · exact c4TopPath_isPath
  · intro hcons
    have h0_top : (0 : Fin 4) ∈ c4TopPath.support := c4TopPath.start_mem_support
    have h2_top : (2 : Fin 4) ∈ c4TopPath.support := c4TopPath.end_mem_support
    have h0_bot : (0 : Fin 4) ∈ c4BotPath.support := c4BotPath.start_mem_support
    have h2_bot : (2 : Fin 4) ∈ c4BotPath.support := c4BotPath.end_mem_support
    have heq := hcons.2 true false h0_top h2_top h0_bot h2_bot
    have htop : c4TopPath.subpathBetween h0_top h2_top = c4TopPath :=
      (c4TopPath_isPath.eq_subpathBetween_of_isSubwalk
        (Walk.isSubwalk_rfl c4TopPath) h0_top h2_top).symm
    have hbot : c4BotPath.subpathBetween h0_bot h2_bot = c4BotPath :=
      (c4BotPath_isPath.eq_subpathBetween_of_isSubwalk
        (Walk.isSubwalk_rfl c4BotPath) h0_bot h2_bot).symm
    change c4TopPath.subpathBetween h0_top h2_top =
      c4BotPath.subpathBetween h0_bot h2_bot at heq
    rw [htop, hbot] at heq
    have h1_mem : (1 : Fin 4) ∈ c4TopPath.support := by simp [c4TopPath]
    rw [heq] at h1_mem
    simp [c4BotPath] at h1_mem

end Witnesses

end SimpleGraph
