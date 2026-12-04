module

public import PaperLib.Probability.AncestralGraph.Basic
public import PaperLib.Probability.AncestralGraph.Defs

/-!
# Districts, Markov Blankets, and the Ordered Local Markov Property

Districts (bidirected connected components), induced districts, set-level parent operators,
ancestral Markov blankets, topological predecessor sets, and Richardson's ordered local Markov
equivalence for directed ancestral graphs under disjoint-subset semi-graphoid axioms, together with
the Pearl–Verma single-blanket specialization on directed acyclic graphs and the four-vertex
bidirected collider chain witness demonstrating sharpness of quantifying over all ancestral subsets.

## Main declarations

- `ProbabilityTheory.DirectedMixedGraph.district`,
  `ProbabilityTheory.DirectedMixedGraph.districtIn`,
  `ProbabilityTheory.DirectedMixedGraph.parentsSet`,
  `ProbabilityTheory.DirectedMixedGraph.markovBlanket`
- `ProbabilityTheory.pastSet`,
  `ProbabilityTheory.DirectedMixedGraph.IsOrderedLocalMarkov`
- `ProbabilityTheory.DirectedMixedGraph.mem_district_self`,
  `ProbabilityTheory.DirectedMixedGraph.districtIn_subset`,
  `ProbabilityTheory.DirectedMixedGraph.markovBlanket_subset`,
  `ProbabilityTheory.DirectedMixedGraph.notMem_markovBlanket`,
  `ProbabilityTheory.DirectedMixedGraph.augmentedGraph_adj_iff_mem_markovBlanket`,
  `ProbabilityTheory.DirectedMixedGraph.augmentedGraph_isClique_markovBlanket`,
  `ProbabilityTheory.DirectedMixedGraph.IsAncestral.mSeparated_markovBlanket`
- `ProbabilityTheory.DirectedMixedGraph.IsAncestralMarkov.isOrderedLocalMarkov`,
  `ProbabilityTheory.DirectedMixedGraph.IsAncestral.isOrderedLocalMarkov_iff_isAncestralMarkov`,
  `DirectedMixedGraph.IsAncestral.isOrderedLocalMarkov_iff_isAncestralMarkov_of_isSemiGraphoid`
- `ProbabilityTheory.DirectedMixedGraph.IsDAG.isOrderedLocalMarkov_iff_forall_pastSet`,
  `ProbabilityTheory.DirectedMixedGraph.IsDAG.isAncestralMarkov_iff_forall_pastSet`
- `ProbabilityTheory.bidirectedChainGraph`, `ProbabilityTheory.bidirectedChainOrder`,
  `ProbabilityTheory.bidirectedChainExtraGraph`,
  `ProbabilityTheory.bidirectedChainGraph_orderedLocalMarkov_witness`,
  `ProbabilityTheory.bidirectedChainGraph_pastSet_only_sharpness`
-/

@[expose] public section

open Function Relation

namespace ProbabilityTheory

/-! ### 1. Districts, Markov Blankets, Predecessor Sets, and Ordered Local Markov Definitions -/

section PastSet
variable {V : Type*}

/-- The causal predecessor set $\{j \in V : i \le j\}$ of `i` under a linear order `lo` on `V`
(aligned with `DirectedMixedGraph.IsTopologicalOrder`, where `u → v` implies `lo.lt v u` so parents
and ancestors lie at or above `i`). -/
def pastSet (lo : LinearOrder V) (i : V) : Set V := {j : V | lo.le i j}

lemma pastSet_def (lo : LinearOrder V) (i : V) : pastSet lo i = {j : V | lo.le i j} := rfl

@[simp, grind =] theorem mem_pastSet_iff {lo : LinearOrder V} {i j : V} :
    j ∈ pastSet lo i ↔ lo.le i j := .rfl

/-- Every vertex belongs to its own `pastSet`. -/
theorem mem_pastSet_self (lo : LinearOrder V) (i : V) : i ∈ pastSet lo i :=
  @le_refl V lo.toPreorder i

/-- Antitonicity of `pastSet lo` in the base vertex: `lo.le i j` implies
`pastSet lo j ⊆ pastSet lo i`. -/
theorem pastSet_anti {lo : LinearOrder V} {i j : V} (hij : lo.le i j) :
    pastSet lo j ⊆ pastSet lo i :=
  fun _ hjk ↦ @le_trans V lo.toPreorder _ _ _ hij hjk

end PastSet

namespace DirectedMixedGraph

section BlanketDefs
variable {V : Type*}

/-- The *district* (bidirected connected component) $\mathrm{dis}_G(i)$ of `i` in `G`, consisting
of all vertices reachable from `i` via bidirected arcs `G.arc.Adj`. -/
def district (G : DirectedMixedGraph V) (i : V) : Set V := {j | ReflTransGen G.arc.Adj i j}

lemma district_def (G : DirectedMixedGraph V) (i : V) :
    G.district i = {j | ReflTransGen G.arc.Adj i j} := rfl

@[simp, grind =] theorem mem_district_iff {G : DirectedMixedGraph V} {i j : V} :
    j ∈ G.district i ↔ ReflTransGen G.arc.Adj i j := .rfl

/-- Every vertex belongs to its own district in `G`. -/
theorem mem_district_self (G : DirectedMixedGraph V) (i : V) : i ∈ G.district i := .refl

/-- Symmetry of district membership in `G`. -/
theorem mem_district_comm {G : DirectedMixedGraph V} {i j : V} :
    j ∈ G.district i ↔ i ∈ G.district j := by
  have aux : ∀ {a b : V}, ReflTransGen G.arc.Adj a b → ReflTransGen G.arc.Adj b a := by
    intro a b h; induction h with
    | refl => exact .refl
    | tail _ hbc ih => exact ReflTransGen.head hbc.symm ih
  exact ⟨aux, aux⟩

/-- Two vertices in the same district share identical districts in `G`. -/
theorem district_eq_of_mem {G : DirectedMixedGraph V} {i j : V} (hij : j ∈ G.district i) :
    G.district i = G.district j := by
  ext k; exact ⟨fun hik ↦ (mem_district_comm.mp hij).trans hik, fun hjk ↦ hij.trans hjk⟩

/-- The *induced district* $\mathrm{dis}_{G[A]}(i)$ of `i` within the induced subgraph `G.induce A`
(empty whenever `i ∉ A`). -/
def districtIn (G : DirectedMixedGraph V) (A : Set V) (i : V) : Set V :=
  {j | ∃ (hi : i ∈ A) (hj : j ∈ A), ReflTransGen (G.induce A).arc.Adj ⟨i, hi⟩ ⟨j, hj⟩}

lemma districtIn_def (G : DirectedMixedGraph V) (A : Set V) (i : V) :
    G.districtIn A i =
      {j | ∃ (hi : i ∈ A) (hj : j ∈ A), ReflTransGen (G.induce A).arc.Adj ⟨i, hi⟩ ⟨j, hj⟩} := rfl

@[simp, grind =] theorem mem_districtIn_iff {G : DirectedMixedGraph V} {A : Set V} {i j : V} :
    j ∈ G.districtIn A i ↔
      ∃ (hi : i ∈ A) (hj : j ∈ A), ReflTransGen (G.induce A).arc.Adj ⟨i, hi⟩ ⟨j, hj⟩ := .rfl

/-- Every vertex `i ∈ A` belongs to its own induced district `G.districtIn A i`. -/
theorem mem_districtIn_self {G : DirectedMixedGraph V} {A : Set V} {i : V} (hi : i ∈ A) :
    i ∈ G.districtIn A i := ⟨hi, hi, .refl⟩

/-- When `i ∉ A`, the induced district `G.districtIn A i` is empty. -/
theorem districtIn_eq_empty_of_notMem {G : DirectedMixedGraph V} {A : Set V} {i : V}
    (hi : i ∉ A) : G.districtIn A i = ∅ := by
  ext j; simp only [mem_districtIn_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hi', _, _⟩; exact hi hi'

/-- The induced district `G.districtIn A i` is always contained in `A`. -/
theorem districtIn_subset (G : DirectedMixedGraph V) (A : Set V) (i : V) :
    G.districtIn A i ⊆ A := fun _ ⟨_, hj, _⟩ ↦ hj

/-- Every vertex in `G.districtIn A i` belongs to the full district `G.district i`. -/
theorem districtIn_subset_district (G : DirectedMixedGraph V) (A : Set V) (i : V) :
    G.districtIn A i ⊆ G.district i := by
  rintro j ⟨hi, hj, hrel⟩; rw [mem_district_iff]
  have aux : ∀ {u v : A}, ReflTransGen (G.induce A).arc.Adj u v →
      ReflTransGen G.arc.Adj u.1 v.1 := by
    intro u v h; induction h with | refl => exact .refl | tail _ hbc ih => exact ih.tail hbc
  exact aux hrel

/-- Monotonicity of `G.districtIn A i` with respect to the inducing vertex set `A`. -/
theorem districtIn_mono {G : DirectedMixedGraph V} {A B : Set V} (hAB : A ⊆ B) (i : V) :
    G.districtIn A i ⊆ G.districtIn B i := by
  rintro j ⟨hi, hj, hrel⟩; refine ⟨hAB hi, hAB hj, ?_⟩
  have aux : ∀ {u v : A}, ReflTransGen (G.induce A).arc.Adj u v →
      ReflTransGen (G.induce B).arc.Adj ⟨u.1, hAB u.2⟩ ⟨v.1, hAB v.2⟩ := by
    intro u v h; induction h with | refl => exact .refl | tail _ hbc ih => exact ih.tail hbc
  exact aux hrel

/-- On `Set.univ`, `G.districtIn Set.univ i` coincides with `G.district i`. -/
@[simp] theorem districtIn_univ (G : DirectedMixedGraph V) (i : V) :
    G.districtIn Set.univ i = G.district i := by
  ext j
  refine ⟨fun h ↦ districtIn_subset_district G Set.univ i h, fun h ↦ ⟨trivial, trivial, ?_⟩⟩
  rw [mem_district_iff] at h
  have aux : ∀ {a b : V}, ReflTransGen G.arc.Adj a b →
      ReflTransGen (G.induce Set.univ).arc.Adj ⟨a, trivial⟩ ⟨b, trivial⟩ := by
    intro a b hab; induction hab with | refl => exact .refl | tail _ hbc ih => exact ih.tail hbc
  exact aux h

/-- The set-level parent operator $\mathrm{pa}_G(S) = \{u \in V : \exists v \in S,\, u \to v\}$. -/
def parentsSet (G : DirectedMixedGraph V) (S : Set V) : Set V := {u : V | ∃ v ∈ S, G.arrow u v}

lemma parentsSet_def (G : DirectedMixedGraph V) (S : Set V) :
    G.parentsSet S = {u : V | ∃ v ∈ S, G.arrow u v} := rfl

@[simp, grind =] theorem mem_parentsSet_iff {G : DirectedMixedGraph V} {S : Set V} {u : V} :
    u ∈ G.parentsSet S ↔ ∃ v ∈ S, G.arrow u v := .rfl

@[simp] theorem parentsSet_empty (G : DirectedMixedGraph V) : G.parentsSet ∅ = ∅ := by ext; simp

@[simp] theorem parentsSet_singleton (G : DirectedMixedGraph V) (v : V) :
    G.parentsSet {v} = G.parents v := by ext; simp

@[simp] theorem parentsSet_union (G : DirectedMixedGraph V) (S T : Set V) :
    G.parentsSet (S ∪ T) = G.parentsSet S ∪ G.parentsSet T := by
  ext; simp [or_and_right, exists_or]

/-- Monotonicity of `G.parentsSet` with respect to subset inclusion. -/
theorem parentsSet_mono {G : DirectedMixedGraph V} {S T : Set V} (h : S ⊆ T) :
    G.parentsSet S ⊆ G.parentsSet T := fun _ ⟨v, hv, harr⟩ ↦ ⟨v, h hv, harr⟩

/-- Richardson's *Markov blanket* $\mathrm{mb}_G(i, A)$ of `i` in `G` relative to a vertex set `A`:
`(A ∩ G.parentsSet (G.districtIn A i)) ∪ (G.districtIn A i \ {i})`. -/
def markovBlanket (G : DirectedMixedGraph V) (i : V) (A : Set V) : Set V :=
  (A ∩ G.parentsSet (G.districtIn A i)) ∪ (G.districtIn A i \ {i})

lemma markovBlanket_def (G : DirectedMixedGraph V) (i : V) (A : Set V) :
    G.markovBlanket i A =
      (A ∩ G.parentsSet (G.districtIn A i)) ∪ (G.districtIn A i \ {i}) := rfl

@[simp, grind =] theorem mem_markovBlanket_iff {G : DirectedMixedGraph V} {i : V} {A : Set V}
    {u : V} :
    u ∈ G.markovBlanket i A ↔
      (u ∈ A ∧ u ∈ G.parentsSet (G.districtIn A i)) ∨ (u ∈ G.districtIn A i ∧ u ≠ i) := by
  simp [markovBlanket]

/-- The Markov blanket `G.markovBlanket i A` is always contained in `A`. -/
theorem markovBlanket_subset (G : DirectedMixedGraph V) (i : V) (A : Set V) :
    G.markovBlanket i A ⊆ A := by
  rintro u (⟨huA, -⟩ | ⟨huD, -⟩)
  exacts [huA, G.districtIn_subset A i huD]

/-- When `i` has no children in `A` (`∀ v ∈ A, ¬ G.arrow i v`), `i` does not belong to
`G.markovBlanket i A`. -/
theorem notMem_markovBlanket {G : DirectedMixedGraph V} {i : V} {A : Set V}
    (hch : ∀ v ∈ A, ¬ G.arrow i v) : i ∉ G.markovBlanket i A := by
  rw [mem_markovBlanket_iff]
  rintro (⟨-, v, hvD, harr⟩ | ⟨-, hne⟩)
  · exact hch v (G.districtIn_subset A i hvD) harr
  · exact hne rfl

/-- For an ancestral subset `A`, all parents of `G.districtIn A i` automatically lie in `A`. -/
theorem IsAncestralSet.parentsSet_districtIn_subset {G : DirectedMixedGraph V} {A : Set V}
    (hA : G.IsAncestralSet A) (i : V) :
    G.parentsSet (G.districtIn A i) ⊆ A :=
  fun _ ⟨_, hvD, harr⟩ ↦ hA harr (G.districtIn_subset A i hvD)

/-- For an ancestral subset `A`, `G.markovBlanket i A` simplifies to
`G.parentsSet (G.districtIn A i) ∪ (G.districtIn A i \ {i})`. -/
theorem IsAncestralSet.markovBlanket_eq {G : DirectedMixedGraph V} {A : Set V}
    (hA : G.IsAncestralSet A) (i : V) :
    G.markovBlanket i A = G.parentsSet (G.districtIn A i) ∪ (G.districtIn A i \ {i}) := by
  rw [markovBlanket_def, Set.inter_eq_self_of_subset_right (hA.parentsSet_districtIn_subset i)]

/-- Along any topological linear order `lo` of `G`, `pastSet lo i` is an ancestral set in `G`. -/
theorem IsTopologicalOrder.isAncestralSet_pastSet {G : DirectedMixedGraph V} {lo : LinearOrder V}
    (hlo : G.IsTopologicalOrder lo) (i : V) :
    G.IsAncestralSet (pastSet lo i) :=
  fun _ _ harr hv ↦ @le_trans V lo.toPreorder _ _ _ hv (@le_of_lt V lo.toPreorder _ _ (hlo harr))

/-- Along any topological linear order `lo` of `G`, if `A ⊆ pastSet lo i`, then `i` has no children
in `A`. -/
theorem IsTopologicalOrder.not_arrow_of_subset_pastSet {G : DirectedMixedGraph V}
    {lo : LinearOrder V} (hlo : G.IsTopologicalOrder lo) {i v : V} {A : Set V}
    (hA : A ⊆ pastSet lo i) (hv : v ∈ A) : ¬ G.arrow i v :=
  fun harr ↦ @not_lt_of_ge V lo.toPreorder _ _ (hA hv) (hlo harr)

/-- Richardson's *ordered local Markov property* for an independence model `J` with respect to a
directed mixed graph `G` and a linear order `lo`: for every ancestral set `A` containing `i` with
`A ⊆ pastSet lo i`, `i` is conditionally independent of `A \ insert i (G.markovBlanket i A)` given
`G.markovBlanket i A`. -/
def IsOrderedLocalMarkov (G : DirectedMixedGraph V) (lo : LinearOrder V)
    (J : Set V → Set V → Set V → Prop) : Prop :=
  ∀ (i : V) (A : Set V), G.IsAncestralSet A → i ∈ A → A ⊆ pastSet lo i →
    J {i} (A \ insert i (G.markovBlanket i A)) (G.markovBlanket i A)

lemma isOrderedLocalMarkov_def (G : DirectedMixedGraph V) (lo : LinearOrder V)
    (J : Set V → Set V → Set V → Prop) :
    G.IsOrderedLocalMarkov lo J =
      ∀ (i : V) (A : Set V), G.IsAncestralSet A → i ∈ A → A ⊆ pastSet lo i →
        J {i} (A \ insert i (G.markovBlanket i A)) (G.markovBlanket i A) := rfl

@[simp, grind =] theorem isOrderedLocalMarkov_iff {G : DirectedMixedGraph V} {lo : LinearOrder V}
    {J : Set V → Set V → Set V → Prop} :
    G.IsOrderedLocalMarkov lo J ↔
      ∀ (i : V) (A : Set V), G.IsAncestralSet A → i ∈ A → A ⊆ pastSet lo i →
        J {i} (A \ insert i (G.markovBlanket i A)) (G.markovBlanket i A) := .rfl

/-- On a DAG `G`, every district is a singleton `{i}`. -/
theorem IsDAG.district_eq_singleton {G : DirectedMixedGraph V} (hG : G.IsDAG) (i : V) :
    G.district i = {i} := by
  ext j; simp only [mem_district_iff, hG.2, Set.mem_singleton_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ .refl⟩
  induction h with | refl => rfl | tail _ hbc _ => exact False.elim hbc

/-- On a DAG `G`, every induced district of `i ∈ A` is `{i}`. -/
theorem IsDAG.districtIn_eq_singleton {G : DirectedMixedGraph V} (hG : G.IsDAG) {A : Set V}
    {i : V} (hi : i ∈ A) : G.districtIn A i = {i} :=
  Set.Subset.antisymm ((G.districtIn_subset_district A i).trans (hG.district_eq_singleton i).subset)
    (Set.singleton_subset_iff.mpr (mem_districtIn_self hi))

/-- On a DAG `G`, `G.markovBlanket i A = A ∩ G.parents i` whenever `i ∈ A`. -/
theorem IsDAG.markovBlanket_eq_inter_parents {G : DirectedMixedGraph V} (hG : G.IsDAG)
    {A : Set V} {i : V} (hi : i ∈ A) :
    G.markovBlanket i A = A ∩ G.parents i := by
  rw [markovBlanket_def, hG.districtIn_eq_singleton hi, parentsSet_singleton, Set.sdiff_self,
    Set.union_empty]

/-- On a DAG `G`, `G.markovBlanket i A = G.parents i` for every ancestral set `A` containing `i`. -/
theorem IsDAG.markovBlanket_eq_parents {G : DirectedMixedGraph V} (hG : G.IsDAG) {A : Set V}
    (hA : G.IsAncestralSet A) {i : V} (hi : i ∈ A) :
    G.markovBlanket i A = G.parents i := by
  rw [hG.markovBlanket_eq_inter_parents hi]
  exact Set.inter_eq_self_of_subset_right fun _ hu ↦ hA hu hi

end BlanketDefs

/-! ### 2. Augmented-Graph Neighborhoods, Simpliciality, and Local Markov Soundness -/

section AugmentedBlanket
variable {V : Type*}

private lemma reachable_of_reflTransGen {W : Type*} {Γ : SimpleGraph W} {u v : W}
    (h : ReflTransGen Γ.Adj u v) : Γ.Reachable u v := by
  induction h with | refl => exact .rfl | tail _ hbc ih => exact ih.trans hbc.reachable

private lemma reflTransGen_of_reachable {W : Type*} {Γ : SimpleGraph W} {u v : W}
    (h : Γ.Reachable u v) : ReflTransGen Γ.Adj u v := by
  obtain ⟨w⟩ := h
  induction w with | nil => exact .refl | cons hadj _ ih => exact .head hadj ih

private lemma reflTransGen_arc_of_isColliderWalk {H : DirectedMixedGraph V} {u v : V}
    {w : H.skeleton.Walk u v} (hw : H.IsColliderWalk w) (hch : ∀ z, ¬ H.arrow u z) :
    ∀ r : ℕ, r < w.length → ReflTransGen H.arc.Adj u (w.getVert r) := by
  intro r hr; induction r with
  | zero => simp only [SimpleGraph.Walk.getVert_zero]; exact .refl
  | succ r' ih =>
    rcases eq_or_lt_of_le (Nat.zero_le r') with rfl | hr'pos
    · have hh0 : H.HasHead (w.getVert 0) (w.getVert 1) := (hw.2 0 hr).1
      rw [SimpleGraph.Walk.getVert_zero] at hh0
      exact hh0.elim (fun harr ↦ (hch _ harr).elim) .single
    · exact (ih (by omega)).tail (hw.arc_of_interior hr'pos hr)

private lemma arc_walk_to_skeleton {H : DirectedMixedGraph V} {u v : V} (q : H.arc.Walk u v) :
    ∃ p : H.skeleton.Walk u v, p.support = q.support ∧ p.length = q.length ∧
      (q.IsPath → p.IsPath) ∧
      ∀ k < p.length, H.arc.Adj (p.getVert k) (p.getVert (k + 1)) := by
  let φ : H.arc →g H.skeleton := ⟨id, fun h ↦ .inr (.inr h)⟩
  refine ⟨q.map φ, ?_, q.length_map φ, fun hq ↦ hq.map injective_id, fun k hk ↦ ?_⟩
  · induction q with
    | nil => rfl
    | cons _ _ ih => exact congrArg (_ :: ·) ih
  · rw [SimpleGraph.Walk.length_map] at hk
    rw [SimpleGraph.Walk.getVert_map, SimpleGraph.Walk.getVert_map]
    exact q.adj_getVert_succ hk

private lemma isColliderPath_of_arc_path {H : DirectedMixedGraph V} {u v : V} (hne : u ≠ v)
    (q : H.arc.Walk u v) (hq : q.IsPath) :
    ∃ p : H.skeleton.Walk u v, H.IsColliderPath p ∧ p.support = q.support ∧
      H.arc.Adj u (p.getVert 1) ∧ H.arc.Adj (p.getVert (p.length - 1)) v := by
  obtain ⟨p, hsupp, _, hp_path, hp_arc⟩ := arc_walk_to_skeleton q
  have hpos : 1 ≤ p.length := by
    rcases Nat.eq_zero_or_pos p.length with h0 | hpos
    · exact (hne (SimpleGraph.Walk.eq_of_length_eq_zero h0)).elim
    · exact hpos
  have h01 : H.arc.Adj u (p.getVert 1) := by simpa using hp_arc 0 hpos
  have hend : H.arc.Adj (p.getVert (p.length - 1)) v := by
    have h := hp_arc (p.length - 1) (by omega)
    rwa [show p.length - 1 + 1 = p.length by omega, p.getVert_length] at h
  refine ⟨p, ⟨hp_path hq, hpos, fun k hk ↦ ?_⟩, hsupp, h01, hend⟩
  exact ⟨.inr (hp_arc k (by omega)), .inr (hp_arc (k + 1) hk).symm⟩

private lemma isColliderPath_cons_of_hasHead {H : DirectedMixedGraph V} {x u v : V}
    {hadj : H.skeleton.Adj x u} (hh : H.HasHead x u) {w : H.skeleton.Walk u v}
    (hxw : x ∉ w.support)
    (hw : w.IsPath ∧ (w.length = 0 ∨ (H.IsColliderWalk w ∧ H.HasHead (w.getVert 1) u))) :
    H.IsColliderPath (.cons hadj w) := by
  refine ⟨hw.1.cons hxw, by simp, fun k hk ↦ ?_⟩
  simp only [SimpleGraph.Walk.length_cons] at hk
  rcases hw.2 with h0 | ⟨hw_col, hw_head⟩
  · omega
  · cases k with
    | zero => simpa using ⟨hh, hw_head⟩
    | succ k' => exact hw_col.2 k' (by omega)

/-- **Augmented-graph neighborhood characterization of Markov blankets**: for any subset `A ⊆ V`
and vertices `i, j ∈ A` such that `i` has no children in `A` (`∀ v ∈ A, ¬ G.arrow i v`), `⟨i, hi⟩`
and `⟨j, hj⟩` are adjacent in `(G.induce A).augmentedGraph` if and only if
`j ∈ G.markovBlanket i A`. -/
theorem augmentedGraph_adj_iff_mem_markovBlanket {G : DirectedMixedGraph V} {A : Set V} {i j : V}
    (hi : i ∈ A) (hj : j ∈ A) (hch : ∀ v ∈ A, ¬ G.arrow i v) :
    (G.induce A).augmentedGraph.Adj ⟨i, hi⟩ ⟨j, hj⟩ ↔ j ∈ G.markovBlanket i A := by
  constructor
  · rintro ⟨hne, p, _, hp_col⟩
    have hij : j ≠ i := fun heq ↦ hne (Subtype.ext heq.symm)
    rcases eq_or_lt_of_le hp_col.1 with hlen1 | hlen2
    · have hadj : G.skeleton.Adj i j := by
        have h01 := p.adj_getVert_succ (by omega : 0 < p.length)
        have h1 : p.getVert 1 = ⟨j, hj⟩ := by rw [hlen1]; exact p.getVert_length
        rw [SimpleGraph.Walk.getVert_zero, h1] at h01; exact h01
      rcases hadj with harr_ij | harr_ji | harc_ij
      · exact (hch j hj harr_ij).elim
      · exact mem_markovBlanket_iff.mpr (.inl ⟨hj, ⟨i, mem_districtIn_self hi, harr_ji⟩⟩)
      · exact mem_markovBlanket_iff.mpr (.inr ⟨⟨hi, hj, .single harc_ij⟩, hij⟩)
    · have hch_ind : ∀ z : A, ¬ (G.induce A).arrow ⟨i, hi⟩ z := fun z hz ↦ hch z.1 z.2 hz
      have hdis : (p.getVert (p.length - 1)).1 ∈ G.districtIn A i :=
        ⟨hi, (p.getVert (p.length - 1)).2,
          reflTransGen_arc_of_isColliderWalk hp_col hch_ind (p.length - 1) (by omega)⟩
      have hlast : (G.induce A).HasHead ⟨j, hj⟩ (p.getVert (p.length - 1)) := by
        have hc := (hp_col.2 (p.length - 2) (by omega)).2
        rwa [show p.length - 2 + 2 = p.length by omega,
          show p.length - 2 + 1 = p.length - 1 by omega, p.getVert_length] at hc
      rcases hlast with harr | harc
      · exact mem_markovBlanket_iff.mpr (.inl ⟨hj, ⟨_, hdis, harr⟩⟩)
      · obtain ⟨_, _, hrel⟩ := hdis
        exact mem_markovBlanket_iff.mpr (.inr ⟨⟨hi, hj, hrel.tail harc.symm⟩, hij⟩)
  · intro hjK
    classical
    have hij : ⟨i, hi⟩ ≠ (⟨j, hj⟩ : A) := by
      intro heq
      have hji : j = i := (congrArg Subtype.val heq).symm
      exact notMem_markovBlanket hch (hji ▸ hjK)
    by_cases hjD : j ∈ G.districtIn A i
    · obtain ⟨_, _, hrel⟩ := hjD
      obtain ⟨w⟩ := reachable_of_reflTransGen hrel
      obtain ⟨p, hp, -, -, -⟩ := isColliderPath_of_arc_path hij w.toPath.1 w.toPath.2
      exact ⟨hij, p, hp⟩
    · rw [mem_markovBlanket_iff] at hjK
      rcases hjK with ⟨-, v, hvD, harr_jv⟩ | ⟨hjD', -⟩
      · obtain ⟨_, hvA, hrel⟩ := hvD
        by_cases hvi : (⟨v, hvA⟩ : A) = ⟨i, hi⟩
        · have hvi' : v = i := congrArg Subtype.val hvi
          exact (G.induce A).skeleton_le_augmentedGraph (.inr (.inl (hvi' ▸ harr_jv)))
        · obtain ⟨w⟩ := reachable_of_reflTransGen hrel
          let q := w.reverse.toPath.1
          obtain ⟨p, hp, hp_supp, hp_arc, -⟩ :=
            isColliderPath_of_arc_path hvi q w.reverse.toPath.2
          have hj_not_supp : (⟨j, hj⟩ : A) ∉ p.support := by
            rw [hp_supp]; intro hjq
            have hrel_vj := reflTransGen_of_reachable (q.takeUntil ⟨j, hj⟩ hjq).reachable
            exact hjD ⟨hi, hj, hrel.trans hrel_vj⟩
          have hadj_jv : (G.induce A).skeleton.Adj ⟨j, hj⟩ ⟨v, hvA⟩ := .inl harr_jv
          have hh_jv : (G.induce A).HasHead ⟨j, hj⟩ ⟨v, hvA⟩ := .inl harr_jv
          have hcol := isColliderPath_cons_of_hasHead (H := G.induce A) (hadj := hadj_jv)
            hh_jv hj_not_supp ⟨hp.1, .inr ⟨hp.2, .inr hp_arc.symm⟩⟩
          exact SimpleGraph.Adj.symm ⟨hij.symm, .cons hadj_jv p, hcol⟩
      · exact (hjD hjD').elim

/-- For `i ∈ A` having no children in `A`, the neighbor set of `⟨i, hi⟩` in
`(G.induce A).augmentedGraph` is the preimage `Subtype.val ⁻¹' (G.markovBlanket i A)`. -/
theorem augmentedGraph_neighborSet_eq_markovBlanket {G : DirectedMixedGraph V} {A : Set V}
    {i : V} (hi : i ∈ A) (hch : ∀ v ∈ A, ¬ G.arrow i v) :
    (G.induce A).augmentedGraph.neighborSet ⟨i, hi⟩ =
      Subtype.val ⁻¹' (G.markovBlanket i A) := by
  ext u; exact augmentedGraph_adj_iff_mem_markovBlanket hi u.2 hch

/-- **Simpliciality of childless vertices in the augmented graph**: for any subset `A ⊆ V` and
vertex `i ∈ A`, any two distinct vertices of `G.markovBlanket i A` are adjacent in
`(G.induce A).augmentedGraph`. -/
theorem augmentedGraph_isClique_markovBlanket {G : DirectedMixedGraph V} {A : Set V} {i : V}
    (hi : i ∈ A) {u v : A} (hu : u.1 ∈ G.markovBlanket i A) (hv : v.1 ∈ G.markovBlanket i A)
    (huv : u ≠ v) :
    (G.induce A).augmentedGraph.Adj u v := by
  classical
  have anchor : ∀ w : A, w.1 ∈ G.markovBlanket i A →
      ∃ d : A, d.1 ∈ G.districtIn A i ∧
        (w = d ∨ (w.1 ∉ G.districtIn A i ∧ (G.induce A).arrow w d)) := by
    intro w hw
    by_cases hwD : w.1 ∈ G.districtIn A i
    · exact ⟨w, hwD, .inl rfl⟩
    · rw [mem_markovBlanket_iff] at hw
      rcases hw with ⟨-, y, hyD, harr⟩ | ⟨hwD', -⟩
      · exact ⟨⟨y, G.districtIn_subset A i hyD⟩, hyD, .inr ⟨hwD, harr⟩⟩
      · exact (hwD hwD').elim
  obtain ⟨du, hduD, hu_cases⟩ := anchor u hu
  obtain ⟨dv, hdvD, hv_cases⟩ := anchor v hv
  have ⟨_, _, hrel_u⟩ := hduD
  have ⟨_, _, hrel_v⟩ := hdvD
  have hrel_u_symm : ReflTransGen (G.induce A).arc.Adj du ⟨i, hi⟩ :=
    (mem_district_comm (G := G.induce A)).mp hrel_u
  have hrel_uv : ReflTransGen (G.induce A).arc.Adj du dv := hrel_u_symm.trans hrel_v
  obtain ⟨w_arc⟩ := reachable_of_reflTransGen hrel_uv
  let q := w_arc.toPath.1
  have hq_path : q.IsPath := w_arc.toPath.2
  have hq_in_D : ∀ z ∈ q.support, z.1 ∈ G.districtIn A i := fun z hz ↦
    ⟨hi, z.2, hrel_u.trans (reflTransGen_of_reachable (q.takeUntil z hz).reachable)⟩
  rcases hu_cases with rfl | ⟨hu_notD, harr_u⟩
  · rcases hv_cases with rfl | ⟨hv_notD, harr_v⟩
    · obtain ⟨p, hp, -, -, -⟩ := isColliderPath_of_arc_path huv q hq_path
      exact ⟨huv, p, hp⟩
    · by_cases hduv : u = dv
      · subst hduv; exact (G.induce A).skeleton_le_augmentedGraph (.inr (.inl harr_v))
      · obtain ⟨p, hp, hp_supp, hp_arc, -⟩ :=
          isColliderPath_of_arc_path (Ne.symm hduv) q.reverse hq_path.reverse
        have hv_not_supp : v ∉ p.support := by
          rw [hp_supp, SimpleGraph.Walk.support_reverse, List.mem_reverse]
          exact fun h ↦ hv_notD (hq_in_D v h)
        have hadj_v : (G.induce A).skeleton.Adj v dv := .inl harr_v
        have hh_v : (G.induce A).HasHead v dv := .inl harr_v
        have hcol := isColliderPath_cons_of_hasHead (H := G.induce A) (hadj := hadj_v)
          hh_v hv_not_supp ⟨hp.1, .inr ⟨hp.2, .inr hp_arc.symm⟩⟩
        exact SimpleGraph.Adj.symm ⟨huv.symm, .cons hadj_v p, hcol⟩
  · have hadj_u : (G.induce A).skeleton.Adj u du := .inl harr_u
    have hh_u : (G.induce A).HasHead u du := .inl harr_u
    rcases hv_cases with rfl | ⟨hv_notD, harr_v⟩
    · by_cases hduv : du = v
      · subst hduv; exact (G.induce A).skeleton_le_augmentedGraph hadj_u
      · obtain ⟨p, hp, hp_supp, hp_arc, -⟩ := isColliderPath_of_arc_path hduv q hq_path
        have hu_not_supp : u ∉ p.support := by
          rw [hp_supp]; exact fun h ↦ hu_notD (hq_in_D u h)
        have hcol := isColliderPath_cons_of_hasHead (H := G.induce A) (hadj := hadj_u)
          hh_u hu_not_supp ⟨hp.1, .inr ⟨hp.2, .inr hp_arc.symm⟩⟩
        exact ⟨huv, .cons hadj_u p, hcol⟩
    · by_cases hduv : du = dv
      · subst hduv
        have hvdu : v ≠ du := fun h ↦ hv_notD (h ▸ hduD)
        have hadj_duv : (G.induce A).skeleton.Adj du v := .inr (.inl harr_v)
        have hh_v : (G.induce A).HasHead v du := .inl harr_v
        let w₁ : (G.induce A).skeleton.Walk du v := hadj_duv.toWalk
        have hw₁_col : (G.induce A).IsColliderPath w₁ := isColliderPath_toWalk hadj_duv
        have hu_not_w₁ : u ∉ w₁.support := by
          intro hmem
          simp only [w₁, SimpleGraph.Adj.toWalk, SimpleGraph.Walk.support_cons,
            SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | h
          exacts [hu_notD hduD, huv h]
        have hw₁_head : (G.induce A).HasHead (w₁.getVert 1) du := by simpa [w₁] using hh_v
        have hcol := isColliderPath_cons_of_hasHead (H := G.induce A) (hadj := hadj_u)
          hh_u hu_not_w₁ ⟨hw₁_col.1, .inr ⟨hw₁_col.2, hw₁_head⟩⟩
        exact ⟨huv, .cons hadj_u w₁, hcol⟩
      · obtain ⟨p, hp, hp_supp, hp_arc, hp_end⟩ :=
          isColliderPath_of_arc_path (Ne.symm hduv) q.reverse hq_path.reverse
        have hv_not_supp : v ∉ p.support := by
          rw [hp_supp, SimpleGraph.Walk.support_reverse, List.mem_reverse]
          exact fun h ↦ hv_notD (hq_in_D v h)
        have hadj_v : (G.induce A).skeleton.Adj v dv := .inl harr_v
        have hh_v : (G.induce A).HasHead v dv := .inl harr_v
        let r₀ : (G.induce A).skeleton.Walk v du := .cons hadj_v p
        have hr₀ : (G.induce A).IsColliderPath r₀ :=
          isColliderPath_cons_of_hasHead (H := G.induce A) (hadj := hadj_v)
            hh_v hv_not_supp ⟨hp.1, .inr ⟨hp.2, .inr hp_arc.symm⟩⟩
        let r : (G.induce A).skeleton.Walk du v := r₀.reverse
        have hr : (G.induce A).IsColliderPath r := hr₀.reverse
        have hu_not_r : u ∉ r.support := by
          intro hmem
          rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hmem
          change u ∈ v :: p.support at hmem
          rcases List.mem_cons.mp hmem with h | h
          · exact huv h
          · rw [hp_supp, SimpleGraph.Walk.support_reverse, List.mem_reverse] at h
            exact hu_notD (hq_in_D u h)
        have hr_head : (G.induce A).HasHead (r.getVert 1) du := by
          have hp_pos : 1 ≤ p.length := hp.2.1
          have hget : r.getVert 1 = p.getVert (p.length - 1) := by
            rw [SimpleGraph.Walk.getVert_reverse]
            have hidx : r₀.length - 1 = p.length - 1 + 1 := by
              change p.length + 1 - 1 = p.length - 1 + 1; omega
            rw [hidx]; rfl
          rw [hget]
          exact .inr hp_end
        have hcol := isColliderPath_cons_of_hasHead (H := G.induce A) (hadj := hadj_u)
          hh_u hu_not_r ⟨hr.1, .inr ⟨hr.2, hr_head⟩⟩
        exact ⟨huv, .cons hadj_u r, hcol⟩

/-- **Local Markov soundness of $m$-separation**: in an ancestral graph `G`, for every ancestral
set `A` containing `i` such that `i` has no children in `A`, `{i}` is $m$-separated from
`A \ insert i (G.markovBlanket i A)` given `G.markovBlanket i A`. -/
theorem IsAncestral.mSeparated_markovBlanket {G : DirectedMixedGraph V} (hG : G.IsAncestral)
    {A : Set V} (hA : G.IsAncestralSet A) {i : V} (hi : i ∈ A) (hch : ∀ v ∈ A, ¬ G.arrow i v) :
    G.MSeparated {i} (A \ insert i (G.markovBlanket i A)) (G.markovBlanket i A) := by
  let K := G.markovBlanket i A
  have hKsub : K ⊆ A := G.markovBlanket_subset i A
  have hunion : {i} ∪ (A \ insert i K) ∪ K = A := by
    ext x
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_insert_iff, not_or]
    refine ⟨?_, fun hxA ↦ ?_⟩
    · rintro ((rfl | ⟨hxA, -⟩) | hxK); exacts [hi, hxA, hKsub hxK]
    · by_cases hxi : x = i
      · exact .inl (.inl hxi)
      · by_cases hxK : x ∈ K
        · exact .inr hxK
        · exact .inl (.inr ⟨hxA, hxi, hxK⟩)
  have hU : G.ancestralHull ({i} ∪ (A \ insert i K) ∪ K) = A := by
    rw [hunion, isAncestralSet_iff_ancestralHull_eq.mp hA]
  rw [hG.mSeparated_iff_separates_augmented_induce, hU]
  have hsing : (Subtype.val : A → V) ⁻¹' {i} = {⟨i, hi⟩} := by ext u; simp [Subtype.ext_iff]
  have hnbr : (Subtype.val : A → V) ⁻¹' K = (G.induce A).augmentedGraph.neighborSet ⟨i, hi⟩ :=
    (augmentedGraph_neighborSet_eq_markovBlanket hi hch).symm
  have hcompl : (Subtype.val : A → V) ⁻¹' (A \ insert i K) =
      Set.univ \ ({⟨i, hi⟩} ∪ (G.induce A).augmentedGraph.neighborSet ⟨i, hi⟩) := by
    ext u
    simp only [Set.mem_preimage, Set.mem_sdiff, Set.mem_insert_iff, u.2, true_and, Set.mem_univ,
      Set.mem_union, Set.mem_singleton_iff, Subtype.ext_iff]
    rw [← augmentedGraph_adj_iff_mem_markovBlanket hi u.2 hch]; rfl
  rw [hsing, hnbr, hcompl]
  exact SimpleGraph.separates_singleton_neighborSet _ _

end AugmentedBlanket

/-! ### 3. Richardson's Ordered Local Markov Equivalence and DAG Specialization -/

section OrderedLocalEquivalence
variable {V : Type*}

/-- Global ancestral Markovianity implies the ordered local Markov property along any topological
linear order `lo` of an ancestral graph `G`. -/
theorem IsAncestralMarkov.isOrderedLocalMarkov {G : DirectedMixedGraph V} (hG : G.IsAncestral)
    {lo : LinearOrder V} (hlo : G.IsTopologicalOrder lo) {J : Set V → Set V → Set V → Prop}
    (hGM : G.IsAncestralMarkov J) :
    G.IsOrderedLocalMarkov lo J := by
  intro i A hA hi hpast
  have hch : ∀ v ∈ A, ¬ G.arrow i v := fun v hv ↦ hlo.not_arrow_of_subset_pastSet hpast hv
  have hiK : i ∉ G.markovBlanket i A := notMem_markovBlanket hch
  have hdisj₁ : Disjoint {i} (A \ insert i (G.markovBlanket i A)) := by simp
  have hdisj₂ : Disjoint {i} (G.markovBlanket i A) := Set.disjoint_singleton_left.mpr hiK
  have hdisj₃ : Disjoint (A \ insert i (G.markovBlanket i A)) (G.markovBlanket i A) :=
    Set.disjoint_sdiff_left.mono_right (Set.subset_insert _ _)
  exact hGM hdisj₁ hdisj₂ hdisj₃ (hG.mSeparated_markovBlanket hA hi hch)

private lemma ncard_sdiff_singleton_lt [Finite V] {S : Set V} {w : V} (hw : w ∈ S) :
    (S \ {w}).ncard < S.ncard := by
  rw [Set.ncard_sdiff_singleton_of_mem hw]
  have hne0 : S.ncard ≠ 0 :=
    fun h0 ↦ Set.notMem_empty w (((Set.ncard_eq_zero (s := S)).mp h0) ▸ hw)
  omega

private lemma exists_le_of_linearOrder {S : Set V} (hfin : S.Finite) (hne : S.Nonempty)
    (lo : LinearOrder V) : ∃ z ∈ S, ∀ x ∈ S, lo.le z x := by
  refine Set.Finite.induction_on S hfin
    (motive := fun T _ ↦ T.Nonempty → ∃ z ∈ T, ∀ x ∈ T, lo.le z x)
    (fun h ↦ (Set.not_nonempty_empty h).elim) (fun {a T} _ _ ih _ ↦ ?_) hne
  rcases T.eq_empty_or_nonempty with rfl | hTne
  · refine ⟨a, Set.mem_insert a ∅, fun x hx ↦ ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_empty_iff_false, or_false] at hx
    exact hx ▸ @le_refl V lo.toPreorder a
  · obtain ⟨z, hzT, hzle⟩ := ih hTne
    rcases @le_total V lo a z with haz | hza
    · refine ⟨a, Set.mem_insert a T, fun x hx ↦ ?_⟩
      rcases Set.mem_insert_iff.mp hx with heq | hxT
      exacts [heq ▸ @le_refl V lo.toPreorder a, @le_trans V lo.toPreorder _ _ _ haz (hzle x hxT)]
    · refine ⟨z, Set.mem_insert_of_mem a hzT, fun x hx ↦ ?_⟩
      rcases Set.mem_insert_iff.mp hx with heq | hxT
      exacts [heq ▸ hza, hzle x hxT]

private lemma exists_walk_avoiding_of_clique_neighborSet {W : Type*} {H : SimpleGraph W} {x : W}
    (hclique : ∀ ⦃u v : W⦄, H.Adj x u → H.Adj x v → u ≠ v → H.Adj u v) :
    ∀ (n : ℕ) {a b : W} (w : H.Walk a b), w.length ≤ n → a ≠ x → b ≠ x →
      ∃ q : H.Walk a b, ∀ z ∈ q.support, z ∈ w.support ∧ z ≠ x
  | _, _, _, .nil, _, hax, _ => ⟨.nil, by simp [hax]⟩
  | n, a, b, .cons (v := y) h₁ w₁, hlen, hax, hbx => by
    by_cases hyx : y = x
    · subst hyx
      cases w₁ with
      | nil => exact (hbx rfl).elim
      | @cons _ z _ h₂ w₂ =>
        obtain ⟨q₂, hq₂⟩ := exists_walk_avoiding_of_clique_neighborSet hclique (n - 2) w₂
          (by simp at hlen; omega) h₂.ne.symm hbx
        by_cases haz : a = z
        · subst haz
          exact ⟨q₂, fun u hu ↦ ⟨by simp [(hq₂ u hu).1], (hq₂ u hu).2⟩⟩
        · exact ⟨.cons (hclique h₁.symm h₂ haz) q₂, fun u hu ↦ by
            simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hu ⊢
            rcases hu with rfl | hu
            · exact ⟨.inl rfl, hax⟩
            · exact ⟨.inr (.inr (hq₂ u hu).1), (hq₂ u hu).2⟩⟩
    · obtain ⟨q₁, hq₁⟩ := exists_walk_avoiding_of_clique_neighborSet hclique (n - 1) w₁
        (by simp at hlen; omega) hyx hbx
      exact ⟨.cons h₁ q₁, fun u hu ↦ by
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hu ⊢
        rcases hu with rfl | hu
        · exact ⟨.inl rfl, hax⟩
        · exact ⟨.inr (hq₁ u hu).1, (hq₁ u hu).2⟩⟩

private lemma separates_of_separates_insert_simplicial {W : Type*} {H : SimpleGraph W} {x : W}
    (hclique : ∀ ⦃u v : W⦄, H.Adj x u → H.Adj x v → u ≠ v → H.Adj u v)
    {A B C' : Set W} (hxA : x ∉ A) (hxB : x ∉ B) (hsep : H.SetSeparates A B (insert x C')) :
    H.SetSeparates A B C' := by
  rw [SimpleGraph.setSeparates_iff] at hsep ⊢
  intro a ha b hb w
  have hax : a ≠ x := fun h ↦ hxA (h ▸ ha)
  have hbx : b ≠ x := fun h ↦ hxB (h ▸ hb)
  obtain ⟨q, hq⟩ := exists_walk_avoiding_of_clique_neighborSet hclique w.length w le_rfl hax hbx
  obtain ⟨z, hzq, hzC⟩ := hsep ha hb q
  rcases Set.mem_insert_iff.mp hzC with rfl | hzC'
  · exact ((hq z hzq).2 rfl).elim
  · exact ⟨z, (hq z hzq).1, hzC'⟩

private lemma reduce_to_partition [Finite V] {U : Set V} (H : SimpleGraph U)
    {I : Set V → Set V → Set V → Prop} (hI : IsSemiGraphoid I)
    (hpart : ∀ ⦃A B C : Set V⦄, Disjoint A B → Disjoint A C → Disjoint B C → A ∪ B ∪ C = U →
      H.SetSeparates (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' B) (Subtype.val ⁻¹' C) → I A B C) :
    ∀ (k : ℕ) ⦃A B C : Set V⦄, (U \ (A ∪ B ∪ C)).ncard ≤ k → A ⊆ U → B ⊆ U → C ⊆ U →
      Disjoint A B → Disjoint A C → Disjoint B C →
      H.SetSeparates (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' B) (Subtype.val ⁻¹' C) → I A B C := by
  intro k; induction k with
  | zero =>
    intro A B C hk hAU hBU hCU hAB hAC hBC hsep
    have hdiff_empty : U \ (A ∪ B ∪ C) = ∅ :=
      (Set.ncard_eq_zero (s := U \ (A ∪ B ∪ C))).mp (Nat.eq_zero_of_le_zero hk)
    have hunion : A ∪ B ∪ C = U :=
      Set.Subset.antisymm (Set.union_subset (Set.union_subset hAU hBU) hCU)
        (Set.sdiff_eq_empty.mp hdiff_empty)
    exact hpart hAB hAC hBC hunion hsep
  | succ k ih =>
    intro A B C hk hAU hBU hCU hAB hAC hBC hsep
    rcases (U \ (A ∪ B ∪ C)).eq_empty_or_nonempty with hdiff_empty | ⟨w, hwU, hw_not⟩
    · have hunion : A ∪ B ∪ C = U :=
        Set.Subset.antisymm (Set.union_subset (Set.union_subset hAU hBU) hCU)
          (Set.sdiff_eq_empty.mp hdiff_empty)
      exact hpart hAB hAC hBC hunion hsep
    · simp only [Set.mem_union, not_or] at hw_not
      obtain ⟨⟨hwA, hwB⟩, hwC⟩ := hw_not
      have hcard_lt : ((U \ (A ∪ B ∪ C)) \ {w}).ncard < (U \ (A ∪ B ∪ C)).ncard :=
        ncard_sdiff_singleton_lt ⟨hwU, by simp [hwA, hwB, hwC]⟩
      rcases hsep.union_singleton_left_or_right ⟨w, hwU⟩ with hsepL | hsepR
      · have hpreL : (Subtype.val : U → V) ⁻¹' (A ∪ {w}) =
            (Subtype.val ⁻¹' A) ∪ {⟨w, hwU⟩} := by ext u; simp [Subtype.ext_iff]
        have hdiffL : U \ ((A ∪ {w}) ∪ B ∪ C) = (U \ (A ∪ B ∪ C)) \ {w} := by
          ext x; simp only [Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff]; tauto
        refine hI.decomp_left (ih (by rw [hdiffL]; omega)
          (Set.union_subset hAU (Set.singleton_subset_iff.mpr hwU)) hBU hCU ?_ ?_ hBC
          (hpreL ▸ hsepL))
        · exact Disjoint.union_left hAB (Set.disjoint_singleton_left.mpr hwB)
        · exact Disjoint.union_left hAC (Set.disjoint_singleton_left.mpr hwC)
      · have hpreR : (Subtype.val : U → V) ⁻¹' (B ∪ {w}) =
            (Subtype.val ⁻¹' B) ∪ {⟨w, hwU⟩} := by ext u; simp [Subtype.ext_iff]
        have hdiffR : U \ (A ∪ (B ∪ {w}) ∪ C) = (U \ (A ∪ B ∪ C)) \ {w} := by
          ext x; simp only [Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff]; tauto
        refine hI.decomp (ih (by rw [hdiffR]; omega)
          hAU (Set.union_subset hBU (Set.singleton_subset_iff.mpr hwU)) hCU ?_ hAC ?_
          (hpreR ▸ hsepR))
        · exact Disjoint.union_right hAB (Set.disjoint_singleton_right.mpr hwA)
        · exact Disjoint.union_left hBC (Set.disjoint_singleton_left.mpr hwC)

private lemma separates_induce_subset {G : DirectedMixedGraph V} {W U : Set V} (hWU : W ⊆ U)
    {A B C : Set V}
    (hsep : (G.induce U).augmentedGraph.SetSeparates
      (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' B) (Subtype.val ⁻¹' C)) :
    (G.induce W).augmentedGraph.SetSeparates
      (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' B) (Subtype.val ⁻¹' C) := by
  rw [SimpleGraph.setSeparates_iff] at hsep ⊢
  intro a ha b hb w
  let φ : (G.induce W).augmentedGraph →g (G.induce U).augmentedGraph :=
    ⟨fun u ↦ ⟨u.1, hWU u.2⟩, fun h ↦ augmentedGraph_induce_mono hWU h⟩
  obtain ⟨v, hvw, hvC⟩ := hsep ha hb (w.map φ)
  rw [SimpleGraph.Walk.support_map, List.mem_map] at hvw
  obtain ⟨u, huw, rfl⟩ := hvw
  exact ⟨u, huw, hvC⟩

private lemma indep_singleton_of_markovBlanket_subset {I : Set V → Set V → Set V → Prop}
    (hI : IsSemiGraphoid I) {U' K X Y Z : Set V} {x : V}
    (hloc : I {x} (U' \ K) K) (hpart : X ∪ Y ∪ Z = U') (hdisjY : Disjoint Y (X ∪ Z))
    (hK : K ⊆ X ∪ Z) :
    I Y {x} (X ∪ Z) := by
  have hsdiff : U' \ K = Y ∪ ((X ∪ Z) \ K) := by
    ext w; simp only [← hpart, Set.mem_sdiff, Set.mem_union]
    refine ⟨fun ⟨hw, hwK⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases hw with (hwX | hwY) | hwZ
      exacts [.inr ⟨.inl hwX, hwK⟩, .inl hwY, .inr ⟨.inr hwZ, hwK⟩]
    · rcases h with hwY | ⟨hwXZ, hwK⟩
      · exact ⟨.inl (.inr hwY), fun hwK ↦ Set.disjoint_left.mp hdisjY hwY (hK hwK)⟩
      · rcases hwXZ with hwX | hwZ
        exacts [⟨.inl (.inl hwX), hwK⟩, ⟨.inr hwZ, hwK⟩]
  have hKunion : K ∪ ((X ∪ Z) \ K) = X ∪ Z := Set.union_sdiff_cancel hK
  exact hI.symm (hKunion ▸ hI.weak_union (hsdiff ▸ hloc))

/-- **Richardson's Ordered Local Markov Equivalence**: on a finite vertex type `V`, for any
directed ancestral graph `G`, topological linear order `lo` of `G`, and disjoint-subset
semi-graphoid `J`, `J` satisfies the ordered local Markov property `G.IsOrderedLocalMarkov lo J`
if and only if `J` satisfies the global ancestral Markov property `G.IsAncestralMarkov J`. -/
theorem IsAncestral.isOrderedLocalMarkov_iff_isAncestralMarkov [Finite V]
    {G : DirectedMixedGraph V} (hG : G.IsAncestral) {lo : LinearOrder V}
    (hlo : G.IsTopologicalOrder lo) {J : Set V → Set V → Set V → Prop}
    (hJ : IsDisjointSemiGraphoid J) :
    G.IsOrderedLocalMarkov lo J ↔ G.IsAncestralMarkov J := by
  refine ⟨fun hOLM ↦ ?_, fun hGM ↦ hGM.isOrderedLocalMarkov hG hlo⟩
  let I := sdiffIndep J
  have hI : IsSemiGraphoid I := isSemiGraphoid_sdiffIndep_iff.mpr hJ
  have main_ind : ∀ (n : ℕ) ⦃U : Set V⦄, G.IsAncestralSet U → U.ncard ≤ n →
      ∀ ⦃A B C : Set V⦄, A ⊆ U → B ⊆ U → C ⊆ U →
        Disjoint A B → Disjoint A C → Disjoint B C →
        (G.induce U).augmentedGraph.SetSeparates
          (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' B) (Subtype.val ⁻¹' C) →
        I A B C := by
    intro n; induction n with
    | zero =>
      intro U _ hUnc A B C hAU _ _ _ _ _ _
      have hU0 : U = ∅ := (Set.ncard_eq_zero (s := U)).mp (Nat.eq_zero_of_le_zero hUnc)
      have hA0 : A = ∅ := Set.subset_empty_iff.mp (hU0 ▸ hAU)
      rw [hA0]; exact hI.trivial_left B C
    | succ n ih =>
      intro U hU hUnc A₀ B₀ C₀ hA₀ hB₀ hC₀ hAB₀ hAC₀ hBC₀ hsep₀
      rcases U.eq_empty_or_nonempty with rfl | hUne
      · have hA0 : A₀ = ∅ := Set.subset_empty_iff.mp hA₀
        rw [hA0]; exact hI.trivial_left B₀ C₀
      obtain ⟨x, hxU, hxmin⟩ := exists_le_of_linearOrder U.toFinite hUne lo
      let U' := U \ {x}
      have hU'nc : U'.ncard ≤ n := by
        have hlt : U'.ncard < U.ncard := ncard_sdiff_singleton_lt hxU
        omega
      have hpast : U ⊆ pastSet lo x := fun y hy ↦ hxmin y hy
      have hch : ∀ v ∈ U, ¬ G.arrow x v :=
        fun v hv ↦ hlo.not_arrow_of_subset_pastSet hpast hv
      have hU' : G.IsAncestralSet U' := by
        intro u v harr hv; refine ⟨hU harr hv.1, ?_⟩
        rintro rfl; exact hch v hv.1 harr
      let K := G.markovBlanket x U
      have hxK : x ∉ K := notMem_markovBlanket hch
      have hKU' : K ⊆ U' :=
        fun y hy ↦ ⟨G.markovBlanket_subset x U hy, fun hyx ↦ hxK (hyx ▸ hy)⟩
      have hloc : I {x} (U' \ K) K := by
        have hJ_loc := hOLM x U hU hxU hpast
        have heq : U \ insert x K = U' \ K := by
          ext w; simp [U', not_or, and_assoc, and_left_comm]
        rw [heq] at hJ_loc
        exact (sdiffIndep_of_disjoint J
          (Set.disjoint_singleton_left.mpr fun (h : x ∈ (U \ {x}) \ K) ↦ h.1.2 rfl)
          (Set.disjoint_singleton_left.mpr hxK)
          Set.disjoint_sdiff_left).mpr hJ_loc
      have ih_sub : ∀ ⦃A' B' C' : Set V⦄, A' ⊆ U' → B' ⊆ U' → C' ⊆ U' →
          Disjoint A' B' → Disjoint A' C' → Disjoint B' C' →
          (G.induce U).augmentedGraph.SetSeparates
            (Subtype.val ⁻¹' A') (Subtype.val ⁻¹' B') (Subtype.val ⁻¹' C') →
          I A' B' C' := fun A' B' C' hA' hB' hC' dAB dAC dBC hs ↦
        ih hU' hU'nc hA' hB' hC' dAB dAC dBC (separates_induce_subset Set.sdiff_subset hs)
      refine reduce_to_partition (G.induce U).augmentedGraph hI ?_
        (U \ (A₀ ∪ B₀ ∪ C₀)).ncard le_rfl hA₀ hB₀ hC₀ hAB₀ hAC₀ hBC₀ hsep₀
      intro A B C hAB hAC hBC hpart hsep
      have case_end : ∀ ⦃X Y : Set V⦄, Disjoint X Y → Disjoint X C → Disjoint Y C →
          X ∪ Y ∪ C = U → x ∈ X →
          (G.induce U).augmentedGraph.SetSeparates
            (Subtype.val ⁻¹' X) (Subtype.val ⁻¹' Y) (Subtype.val ⁻¹' C) →
          I X Y C := by
        intro X Y dXY dXC dYC hXYC hxX hsXY
        let X' := X \ {x}
        have hxY : x ∉ Y := Set.disjoint_left.mp dXY hxX
        have hxC : x ∉ C := Set.disjoint_left.mp dXC hxX
        have hX'U' : X' ⊆ U' := fun w hw ↦ ⟨hXYC ▸ .inl (.inl hw.1), hw.2⟩
        have hYU' : Y ⊆ U' := fun w hw ↦ ⟨hXYC ▸ .inl (.inr hw), fun hwx ↦ hxY (hwx ▸ hw)⟩
        have hCU' : C ⊆ U' := fun w hw ↦ ⟨hXYC ▸ .inr hw, fun hwx ↦ hxC (hwx ▸ hw)⟩
        have hpart' : X' ∪ Y ∪ C = U' := by
          ext w
          simp only [X', U', ← hXYC, Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff]
          refine ⟨fun h ↦ ?_, fun ⟨hw, hwx⟩ ↦ ?_⟩
          · rcases h with (⟨hwX, hwx⟩ | hwY) | hwC
            exacts [⟨.inl (.inl hwX), hwx⟩, ⟨.inl (.inr hwY), fun h ↦ hxY (h ▸ hwY)⟩,
              ⟨.inr hwC, fun h ↦ hxC (h ▸ hwC)⟩]
          · rcases hw with (hwX | hwY) | hwC
            exacts [.inl (.inl ⟨hwX, hwx⟩), .inl (.inr hwY), .inr hwC]
        have hK_sub : K ⊆ X' ∪ C := by
          intro y hyK
          rcases (hpart' ▸ hKU' hyK) with (hyX' | hyY) | hyC
          · exact .inl hyX'
          · exfalso
            have hyU : y ∈ U := (hKU' hyK).1
            have hadj := (augmentedGraph_adj_iff_mem_markovBlanket hxU hyU hch).mpr hyK
            obtain ⟨z, hzw, hzC⟩ := SimpleGraph.setSeparates_iff.mp hsXY hxX hyY hadj.toWalk
            simp only [SimpleGraph.Adj.toWalk, SimpleGraph.Walk.support_cons,
              SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hzw
            rcases hzw with rfl | rfl
            · exact hxC hzC
            · exact Set.disjoint_left.mp dYC hyY hzC
          · exact .inr hyC
        have hYx : I Y {x} (X' ∪ C) :=
          indep_singleton_of_markovBlanket_subset hI hloc hpart'
            (Disjoint.union_right (dXY.mono_left Set.sdiff_subset).symm dYC) hK_sub
        have hX'Y : I X' Y C :=
          ih_sub hX'U' hYU' hCU' (dXY.mono_left Set.sdiff_subset)
            (dXC.mono_left Set.sdiff_subset) dYC
            (hsXY.mono_left (Set.preimage_mono Set.sdiff_subset))
        have hYX : I Y (X' ∪ {x}) C := hI.contraction (hI.symm hX'Y) hYx
        have hXeq : X' ∪ {x} = X := Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr hxX)
        exact hI.symm (hXeq ▸ hYX)
      have hxABC : x ∈ A ∪ B ∪ C := hpart.symm ▸ hxU
      rcases hxABC with (hxA | hxB) | hxC
      · exact case_end hAB hAC hBC hpart hxA hsep
      · have hBAU : B ∪ A ∪ C = U := by rw [Set.union_comm B A]; exact hpart
        exact hI.symm (case_end hAB.symm hBC hAC hBAU hxB hsep.symm)
      · let C' := C \ {x}
        have hxA : x ∉ A := Set.disjoint_right.mp hAC hxC
        have hxB : x ∉ B := Set.disjoint_right.mp hBC hxC
        have hAU' : A ⊆ U' := fun w hw ↦ ⟨hpart ▸ .inl (.inl hw), fun hwx ↦ hxA (hwx ▸ hw)⟩
        have hBU' : B ⊆ U' := fun w hw ↦ ⟨hpart ▸ .inl (.inr hw), fun hwx ↦ hxB (hwx ▸ hw)⟩
        have hC'U' : C' ⊆ U' := fun w hw ↦ ⟨hpart ▸ .inr hw.1, hw.2⟩
        have hpart' : A ∪ B ∪ C' = U' := by
          ext w
          simp only [C', U', ← hpart, Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff]
          refine ⟨fun h ↦ ?_, fun ⟨hw, hwx⟩ ↦ ?_⟩
          · rcases h with (hwA | hwB) | ⟨hwC, hwx⟩
            exacts [⟨.inl (.inl hwA), fun h ↦ hxA (h ▸ hwA)⟩,
              ⟨.inl (.inr hwB), fun h ↦ hxB (h ▸ hwB)⟩, ⟨.inr hwC, hwx⟩]
          · rcases hw with (hwA | hwB) | hwC
            exacts [.inl (.inl hwA), .inl (.inr hwB), .inr ⟨hwC, hwx⟩]
        have hclique : ∀ ⦃u v : U⦄,
            (G.induce U).augmentedGraph.Adj ⟨x, hxU⟩ u →
            (G.induce U).augmentedGraph.Adj ⟨x, hxU⟩ v →
            u ≠ v → (G.induce U).augmentedGraph.Adj u v :=
          fun u v hu hv huv ↦ augmentedGraph_isClique_markovBlanket hxU
            ((augmentedGraph_adj_iff_mem_markovBlanket hxU u.2 hch).mp hu)
            ((augmentedGraph_adj_iff_mem_markovBlanket hxU v.2 hch).mp hv) huv
        have hpreC : (Subtype.val : U → V) ⁻¹' C =
            insert ⟨x, hxU⟩ ((Subtype.val : U → V) ⁻¹' C') := by
          ext u
          simp only [C', Set.mem_preimage, Set.mem_insert_iff, Set.mem_sdiff,
            Set.mem_singleton_iff, Subtype.ext_iff]
          exact ⟨fun huC ↦ by by_cases h : u.1 = x <;> [exact .inl h; exact .inr ⟨huC, h⟩],
            fun h ↦ h.elim (fun hux ↦ hux ▸ hxC) And.left⟩
        have hsepC' : (G.induce U).augmentedGraph.SetSeparates
            (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' B) (Subtype.val ⁻¹' C') :=
          separates_of_separates_insert_simplicial hclique hxA hxB (hpreC ▸ hsep)
        have hAB_C' : I A B C' :=
          ih_sub hAU' hBU' hC'U' hAB (hAC.mono_right Set.sdiff_subset)
            (hBC.mono_right Set.sdiff_subset) hsepC'
        have case_sep_side : ∀ ⦃X Y : Set V⦄, Disjoint X Y → Disjoint X C' → Disjoint Y C' →
            X ∪ Y ∪ C' = U' → Disjoint K Y → I X Y C' → I X Y C := by
          intro X Y dXY dXC' dYC' hXYC' dKY hXY_C'
          have hK_sub : K ⊆ X ∪ C' := by
            intro y hyK
            rcases (hXYC' ▸ hKU' hyK) with (hyX | hyY) | hyC'
            exacts [.inl hyX, (Set.disjoint_left.mp dKY hyK hyY).elim, .inr hyC']
          have hYx : I Y {x} (X ∪ C') :=
            indep_singleton_of_markovBlanket_subset hI hloc hXYC'
              (Disjoint.union_right dXY.symm dYC') hK_sub
          have hYXx : I Y (X ∪ {x}) C' := hI.contraction (hI.symm hXY_C') hYx
          have hYX_C : I Y X (C' ∪ {x}) := hI.weak_union hYXx
          have hCeq : C' ∪ {x} = C := Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr hxC)
          exact hI.symm (hCeq ▸ hYX_C)
        by_cases hKB : Disjoint K B
        · exact case_sep_side hAB (hAC.mono_right Set.sdiff_subset)
            (hBC.mono_right Set.sdiff_subset) hpart' hKB hAB_C'
        · have hKA : Disjoint K A := by
            rw [Set.disjoint_left]
            intro a haK haA
            rw [Set.not_disjoint_iff] at hKB
            obtain ⟨b, hbK, hbB⟩ := hKB
            have haU : a ∈ U := (hKU' haK).1
            have hbU : b ∈ U := (hKU' hbK).1
            have hab : (⟨a, haU⟩ : U) ≠ ⟨b, hbU⟩ := by
              intro heq
              have hab_eq : a = b := congrArg Subtype.val heq
              exact Set.disjoint_left.mp hAB haA (hab_eq.symm ▸ hbB)
            have hadj := augmentedGraph_isClique_markovBlanket hxU haK hbK hab
            obtain ⟨z, hzw, hzC⟩ := SimpleGraph.setSeparates_iff.mp hsep haA hbB hadj.toWalk
            simp only [SimpleGraph.Adj.toWalk, SimpleGraph.Walk.support_cons,
              SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hzw
            rcases hzw with rfl | rfl
            · exact Set.disjoint_left.mp hAC haA hzC
            · exact Set.disjoint_left.mp hBC hbB hzC
          have hBAU' : B ∪ A ∪ C' = U' := by rw [Set.union_comm B A]; exact hpart'
          exact hI.symm (case_sep_side hAB.symm (hBC.mono_right Set.sdiff_subset)
            (hAC.mono_right Set.sdiff_subset) hBAU' hKA (hI.symm hAB_C'))
  intro A B C hAB hAC hBC hMSep
  let U := G.ancestralHull (A ∪ B ∪ C)
  have hAU : A ⊆ U := (Set.subset_union_left.trans Set.subset_union_left).trans
    (G.subset_ancestralHull _)
  have hBU : B ⊆ U := (Set.subset_union_right.trans Set.subset_union_left).trans
    (G.subset_ancestralHull _)
  have hCU : C ⊆ U := Set.subset_union_right.trans (G.subset_ancestralHull _)
  have hI_ABC : I A B C := main_ind U.ncard (G.isAncestralSet_ancestralHull _) le_rfl
    hAU hBU hCU hAB hAC hBC ((hG.mSeparated_iff_separates_augmented_induce A B C).mp hMSep)
  exact (sdiffIndep_of_disjoint J hAB hAC hBC).mp hI_ABC

/-- Specialization of Richardson's ordered local Markov equivalence to unrestricted semi-graphoids
`IsSemiGraphoid J` (such as conditional independence of measurable random variables under any
finite measure). -/
theorem IsAncestral.isOrderedLocalMarkov_iff_isAncestralMarkov_of_isSemiGraphoid [Finite V]
    {G : DirectedMixedGraph V} (hG : G.IsAncestral) {lo : LinearOrder V}
    (hlo : G.IsTopologicalOrder lo) {J : Set V → Set V → Set V → Prop}
    (hJ : IsSemiGraphoid J) :
    G.IsOrderedLocalMarkov lo J ↔ G.IsAncestralMarkov J :=
  hG.isOrderedLocalMarkov_iff_isAncestralMarkov hlo hJ.isDisjointSemiGraphoid

/-- **Pearl–Verma single-blanket reduction on DAGs**: on a DAG `G` with topological linear order
`lo` and disjoint-subset semi-graphoid `J`, `G.IsOrderedLocalMarkov lo J` is equivalent to the
single-blanket local condition `J {i} (pastSet lo i \ insert i (G.parents i)) (G.parents i)` for
every `i : V`. -/
theorem IsDAG.isOrderedLocalMarkov_iff_forall_pastSet {G : DirectedMixedGraph V} (hG : G.IsDAG)
    {lo : LinearOrder V} (hlo : G.IsTopologicalOrder lo) {J : Set V → Set V → Set V → Prop}
    (hJ : IsDisjointSemiGraphoid J) :
    G.IsOrderedLocalMarkov lo J ↔
      ∀ i : V, J {i} (pastSet lo i \ insert i (G.parents i)) (G.parents i) := by
  refine ⟨fun h i ↦ ?_, fun h i A hA hi hpast ↦ ?_⟩
  · have hA := hlo.isAncestralSet_pastSet i
    have hi := mem_pastSet_self lo i
    have hmb := hG.markovBlanket_eq_parents hA hi
    simpa [hmb] using h i (pastSet lo i) hA hi Set.Subset.rfl
  · rw [hG.markovBlanket_eq_parents hA hi]
    have hI : IsSemiGraphoid (sdiffIndep J) := isSemiGraphoid_sdiffIndep_iff.mpr hJ
    have hi_np : i ∉ G.parents i := fun hp ↦ G.loopless_arrow i hp
    have hdisj_past : Disjoint (pastSet lo i \ insert i (G.parents i)) (G.parents i) :=
      Set.disjoint_sdiff_left.mono_right (Set.subset_insert _ _)
    have hdisj_A : Disjoint (A \ insert i (G.parents i)) (G.parents i) :=
      Set.disjoint_sdiff_left.mono_right (Set.subset_insert _ _)
    have hI_past : sdiffIndep J {i} (pastSet lo i \ insert i (G.parents i)) (G.parents i) :=
      (sdiffIndep_of_disjoint J (by simp) (Set.disjoint_singleton_left.mpr hi_np)
        hdisj_past).mpr (h i)
    have hsub : A \ insert i (G.parents i) ⊆ pastSet lo i \ insert i (G.parents i) :=
      Set.sdiff_subset_sdiff_left hpast
    exact (sdiffIndep_of_disjoint J (by simp) (Set.disjoint_singleton_left.mpr hi_np)
      hdisj_A).mp (hI.mono_right hsub hI_past)

/-- On a finite DAG `G` with topological linear order `lo` and disjoint-subset semi-graphoid `J`,
global Markovianity `G.IsAncestralMarkov J` is equivalent to the Pearl–Verma single-blanket ordered
local Markov condition `∀ i, J {i} (pastSet lo i \ insert i (G.parents i)) (G.parents i)`. -/
theorem IsDAG.isAncestralMarkov_iff_forall_pastSet [Finite V] {G : DirectedMixedGraph V}
    (hG : G.IsDAG) {lo : LinearOrder V} (hlo : G.IsTopologicalOrder lo)
    {J : Set V → Set V → Set V → Prop} (hJ : IsDisjointSemiGraphoid J) :
    G.IsAncestralMarkov J ↔
      ∀ i : V, J {i} (pastSet lo i \ insert i (G.parents i)) (G.parents i) :=
  (hG.isAncestral.isOrderedLocalMarkov_iff_isAncestralMarkov hlo hJ).symm.trans
    (hG.isOrderedLocalMarkov_iff_forall_pastSet hlo hJ)

end OrderedLocalEquivalence

end DirectedMixedGraph

/-! ### 4. Four-Vertex Bidirected Collider Chain Witness and Ancestral-Subset Sharpness -/

section BidirectedChainWitness
open DirectedMixedGraph

/-- Richardson's canonical 4-vertex directed ancestral graph on `Fin 4` with directed arrows
`0 → 1`, `3 → 2` and bidirected arc `1 ↔ 2` (`0 → 1 ↔ 2 ← 3`). -/
def bidirectedChainGraph : DirectedMixedGraph (Fin 4) where
  toDigraph := ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 3 ∧ v = 2)⟩
  arc :=
    { Adj u v := (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
      symm := ⟨by intro u v; fin_cases u <;> fin_cases v <;> simp⟩
      loopless := ⟨by intro v; fin_cases v <;> simp⟩ }
  loopless_arrow := by intro v; fin_cases v <;> simp
  antisymm_arrow := by intro u v; fin_cases u <;> fin_cases v <;> simp
  disjoint_arrow_arc := by intro u v; fin_cases u <;> fin_cases v <;> simp

lemma bidirectedChainGraph_def :
    bidirectedChainGraph.arrow = (fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 3 ∧ v = 2)) := rfl

@[simp, grind =] theorem bidirectedChainGraph_arrow (u v : Fin 4) :
    bidirectedChainGraph.arrow u v ↔ (u = 0 ∧ v = 1) ∨ (u = 3 ∧ v = 2) := .rfl

@[simp, grind =] theorem bidirectedChainGraph_arc_adj (u v : Fin 4) :
    bidirectedChainGraph.arc.Adj u v ↔ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) := .rfl

/-- `bidirectedChainGraph` is a directed ancestral graph (`IsAncestral`). -/
theorem isAncestral_bidirectedChainGraph : bidirectedChainGraph.IsAncestral := by
  have htr : ∀ {a b : Fin 4}, TransGen bidirectedChainGraph.arrow a b →
      bidirectedChainGraph.arrow a b := by
    intro a b hab; induction hab with
    | single h => exact h
    | @tail c d _ hcd ih => rcases ih with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp at hcd
  rw [isAncestral_iff, isAcyclic_iff]
  refine ⟨fun v hv ↦ bidirectedChainGraph.loopless_arrow v (htr hv), fun u v harc hanc ↦ ?_⟩
  exact bidirectedChainGraph.disjoint_arrow_arc u v (htr (mem_ancestors_iff.mp hanc)) harc

/-- `bidirectedChainGraph` is not a DAG (`¬ IsDAG`), witnessed by the bidirected arc `1 ↔ 2`. -/
theorem not_isDAG_bidirectedChainGraph : ¬ bidirectedChainGraph.IsDAG := by
  rw [isDAG_iff]; rintro ⟨-, harc⟩
  have h12 : bidirectedChainGraph.arc.Adj 1 2 := by simp
  rw [harc] at h12; exact h12

/-- Topological rank function on `Fin 4` inducing `2 < 1 < 3 < 0`. -/
def bidirectedChainRank (x : Fin 4) : ℕ :=
  if x = 2 then 0 else if x = 1 then 1 else if x = 3 then 2 else 3

lemma bidirectedChainRank_def (x : Fin 4) :
    bidirectedChainRank x =
      if x = 2 then 0 else if x = 1 then 1 else if x = 3 then 2 else 3 := rfl

/-- Topological linear order `2 < 1 < 3 < 0` on `Fin 4` compatible with `bidirectedChainGraph`. -/
@[instance_reducible]
def bidirectedChainOrder : LinearOrder (Fin 4) :=
  LinearOrder.lift' bidirectedChainRank
    (by intro a b h; fin_cases a <;> fin_cases b <;> simp [bidirectedChainRank] at h ⊢)

theorem bidirectedChainOrder_le_iff {u v : Fin 4} :
    bidirectedChainOrder.le u v ↔ bidirectedChainRank u ≤ bidirectedChainRank v := .rfl

theorem bidirectedChainOrder_lt_iff {u v : Fin 4} :
    bidirectedChainOrder.lt u v ↔ bidirectedChainRank u < bidirectedChainRank v := .rfl

/-- `bidirectedChainOrder` is a topological linear order for `bidirectedChainGraph`. -/
theorem isTopologicalOrder_bidirectedChainOrder :
    bidirectedChainGraph.IsTopologicalOrder bidirectedChainOrder := by
  intro u v harr
  rw [bidirectedChainOrder_lt_iff]
  rcases harr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- The 4-vertex supergraph of `bidirectedChainGraph` obtained by adding the directed arrow `0 → 2`
(`0 → 1`, `0 → 2`, `3 → 2`, and `1 ↔ 2`). -/
def bidirectedChainExtraGraph : DirectedMixedGraph (Fin 4) where
  toDigraph := ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 3 ∧ v = 2)⟩
  arc := bidirectedChainGraph.arc
  loopless_arrow := by intro v; fin_cases v <;> simp
  antisymm_arrow := by intro u v; fin_cases u <;> fin_cases v <;> simp
  disjoint_arrow_arc := by intro u v; fin_cases u <;> fin_cases v <;> simp

lemma bidirectedChainExtraGraph_def :
    bidirectedChainExtraGraph.arrow =
      (fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 3 ∧ v = 2)) := rfl

@[simp, grind =] theorem bidirectedChainExtraGraph_arrow (u v : Fin 4) :
    bidirectedChainExtraGraph.arrow u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 3 ∧ v = 2) := .rfl

@[simp, grind =] theorem bidirectedChainExtraGraph_arc_adj (u v : Fin 4) :
    bidirectedChainExtraGraph.arc.Adj u v ↔ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) := .rfl

/-- `bidirectedChainExtraGraph` is a directed ancestral graph (`IsAncestral`). -/
theorem isAncestral_bidirectedChainExtraGraph : bidirectedChainExtraGraph.IsAncestral := by
  have htr : ∀ {a b : Fin 4}, TransGen bidirectedChainExtraGraph.arrow a b →
      bidirectedChainExtraGraph.arrow a b := by
    intro a b hab; induction hab with
    | single h => exact h
    | @tail c d _ hcd ih => rcases ih with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp at hcd
  rw [isAncestral_iff, isAcyclic_iff]
  refine ⟨fun v hv ↦ bidirectedChainExtraGraph.loopless_arrow v (htr hv), fun u v harc hanc ↦ ?_⟩
  exact bidirectedChainExtraGraph.disjoint_arrow_arc u v (htr (mem_ancestors_iff.mp hanc)) harc

private lemma districtIn_singleton_of_notMem_arc {S : Set (Fin 4)} {i : Fin 4} (hi : i ∈ S)
    (hno : ∀ v ∈ S, ¬ bidirectedChainGraph.arc.Adj i v) :
    bidirectedChainGraph.districtIn S i = {i} := by
  ext y; simp only [mem_districtIn_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨_, _, h⟩ ↦ ?_, fun hy ↦ hy.symm ▸ ⟨hi, hi, .refl⟩⟩
  have aux : ∀ {u v : S},
      ReflTransGen (bidirectedChainGraph.induce S).arc.Adj u v → u.1 = i → v.1 = i := by
    intro u v huv; induction huv with
    | refl => exact id
    | @tail c d _ hcd ih =>
      intro hu; have hc := ih hu
      have hcd' : bidirectedChainGraph.arc.Adj c.1 d.1 := hcd
      exact (hno d.1 d.2 (hc ▸ hcd')).elim
  exact aux h rfl

private lemma markovBlanket_two_univ_bidirectedChainGraph :
    bidirectedChainGraph.markovBlanket 2 Set.univ = {0, 1, 3} := by
  ext x; rw [mem_markovBlanket_iff, districtIn_univ]
  have hdis : bidirectedChainGraph.district 2 = {1, 2} := by
    ext y; simp only [mem_district_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · induction h with
      | refl => exact .inr rfl
      | @tail c d _ hcd ih => rcases ih with rfl | rfl <;> simp at hcd <;> omega
    · rcases h with rfl | rfl
      exacts [.single (by simp), .refl]
  rw [hdis]; fin_cases x <;> simp

private lemma markovBlanket_two_sub_bidirectedChainGraph :
    bidirectedChainGraph.markovBlanket 2 {0, 2, 3} = {3} := by
  have hdis : bidirectedChainGraph.districtIn {0, 2, 3} 2 = {2} :=
    districtIn_singleton_of_notMem_arc (by simp) (by intro v hv; fin_cases v <;> simp at hv ⊢)
  ext x; rw [mem_markovBlanket_iff, hdis]; fin_cases x <;> simp

/-- **Concrete 4-vertex non-DAG witness for Richardson's ordered local Markov theorem**: on
`bidirectedChainGraph` (`0 → 1 ↔ 2 ← 3`), `MSeparated` is an unrestricted semi-graphoid satisfying
both `IsOrderedLocalMarkov bidirectedChainOrder` and `IsAncestralMarkov`, while the Markov blanket
of `2` shrinks from `{0, 1, 3}` on `Set.univ` to `{3}` on the ancestral subset `{0, 2, 3}`,
yielding `MSeparated {2} {0} {3}` despite `¬ MSeparated {2} {0} {1}`. -/
theorem bidirectedChainGraph_orderedLocalMarkov_witness :
    let G := bidirectedChainGraph
    let lo := bidirectedChainOrder
    let J := G.MSeparated
    G.IsAncestral ∧ ¬ G.IsDAG ∧ G.IsTopologicalOrder lo ∧ IsSemiGraphoid J ∧
      (G.IsOrderedLocalMarkov lo J ∧ G.IsAncestralMarkov J) ∧
      G.markovBlanket 2 Set.univ = {0, 1, 3} ∧
      G.markovBlanket 2 {0, 2, 3} = {3} ∧
      G.MSeparated {2} {0} {3} ∧ ¬ G.MSeparated {2} {0} {1} := by
  dsimp only
  have hG := isAncestral_bidirectedChainGraph
  have hlo := isTopologicalOrder_bidirectedChainOrder
  have hSG : IsSemiGraphoid bidirectedChainGraph.MSeparated :=
    hG.isCompositionalGraphoid_mSeparated.isSemiGraphoid
  have hAM : bidirectedChainGraph.IsAncestralMarkov bidirectedChainGraph.MSeparated :=
    fun _ _ _ _ _ _ h ↦ h
  have hOLM := (hG.isOrderedLocalMarkov_iff_isAncestralMarkov_of_isSemiGraphoid hlo hSG).mpr hAM
  have hA023 : bidirectedChainGraph.IsAncestralSet {0, 2, 3} := by
    intro u v harr hv; rcases harr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at hv ⊢
  have hpast2 : ({0, 2, 3} : Set (Fin 4)) ⊆ pastSet bidirectedChainOrder 2 := by
    intro x _; rw [mem_pastSet_iff, bidirectedChainOrder_le_iff]; fin_cases x <;> decide
  have hsep203 : bidirectedChainGraph.MSeparated {2} {0} {3} := by
    have h := hOLM 2 {0, 2, 3} hA023 (by simp) hpast2
    rw [markovBlanket_two_sub_bidirectedChainGraph] at h
    have hsdiff : ({0, 2, 3} : Set (Fin 4)) \ insert 2 {3} = {0} := by
      ext x; fin_cases x <;> simp
    rwa [hsdiff] at h
  have hnot201 : ¬ bidirectedChainGraph.MSeparated {2} {0} {1} := by
    intro hsep
    let p : bidirectedChainGraph.skeleton.Walk 2 0 :=
      .cons (by simp : bidirectedChainGraph.skeleton.Adj 2 1)
        (.cons (by simp : bidirectedChainGraph.skeleton.Adj 1 0) .nil)
    refine hsep rfl rfl p (by simp [p]) ⟨by simp, by simp, fun k hk ↦ ?_⟩
    change k + 1 < 2 at hk; obtain rfl : k = 0 := by omega
    exact ⟨fun _ ↦ bidirectedChainGraph.subset_ancestralHull {1} (by simp [p]),
      fun hnc ↦ (hnc ⟨by simp [p], by simp [p]⟩).elim⟩
  exact ⟨hG, not_isDAG_bidirectedChainGraph, hlo, hSG, ⟨hOLM, hAM⟩,
    markovBlanket_two_univ_bidirectedChainGraph, markovBlanket_two_sub_bidirectedChainGraph,
    hsep203, hnot201⟩

/-- **Sharpness of quantifying over all ancestral subsets `A ⊆ pastSet lo i`**: for
`G := bidirectedChainGraph`, `lo := bidirectedChainOrder`, and
`J := bidirectedChainExtraGraph.MSeparated`, `J` is an unrestricted compositional graphoid that
satisfies the single-blanket condition
`J {i} (pastSet lo i \ insert i (G.markovBlanket i (pastSet lo i)))
  (G.markovBlanket i (pastSet lo i))`
for every vertex `i : Fin 4`, yet fails both `G.IsOrderedLocalMarkov lo J` and
`G.IsAncestralMarkov J`. -/
theorem bidirectedChainGraph_pastSet_only_sharpness :
    let G := bidirectedChainGraph
    let lo := bidirectedChainOrder
    let J := bidirectedChainExtraGraph.MSeparated
    IsCompositionalGraphoid J ∧
      (∀ i : Fin 4,
        J {i} (pastSet lo i \ insert i (G.markovBlanket i (pastSet lo i)))
          (G.markovBlanket i (pastSet lo i))) ∧
      ¬ G.IsOrderedLocalMarkov lo J ∧
      ¬ G.IsAncestralMarkov J := by
  dsimp only
  have hCG : IsCompositionalGraphoid bidirectedChainExtraGraph.MSeparated :=
    isAncestral_bidirectedChainExtraGraph.isCompositionalGraphoid_mSeparated
  have h2_collider : ∀ {u v : Fin 4}, bidirectedChainExtraGraph.skeleton.Adj u 2 →
      bidirectedChainExtraGraph.skeleton.Adj 2 v →
      bidirectedChainExtraGraph.HasHead u 2 ∧ bidirectedChainExtraGraph.HasHead v 2 := by
    intro u v hu hv; fin_cases u <;> fin_cases v <;> simp at hu hv ⊢
  have h3_unique : ∀ {u : Fin 4}, bidirectedChainExtraGraph.skeleton.Adj 3 u → u = 2 := by
    intro u hu; fin_cases u <;> simp at hu ⊢
  have hmsep_three : ∀ {a : Fin 4} {C : Set (Fin 4)}, a ≠ 2 → a ≠ 3 →
      (2 : Fin 4) ∉ bidirectedChainExtraGraph.ancestralHull C →
      bidirectedChainExtraGraph.MSeparated {a} {3} C := by
    intro a C ha2 ha3 h2not x hx y hy p _ hconn
    rw [Set.mem_singleton_iff] at hx hy; subst hx hy
    have hpos : 0 < p.length := by
      rcases Nat.eq_zero_or_pos p.length with h0 | hpos
      · exact (ha3 (SimpleGraph.Walk.eq_of_length_eq_zero h0)).elim
      · exact hpos
    have hlast_adj : bidirectedChainExtraGraph.skeleton.Adj (p.getVert (p.length - 1)) 3 := by
      have hadj := p.adj_getVert_succ (by omega : p.length - 1 < p.length)
      rwa [show p.length - 1 + 1 = p.length by omega, p.getVert_length] at hadj
    have hpen2 : p.getVert (p.length - 1) = 2 := h3_unique hlast_adj.symm
    have hlen2 : 2 ≤ p.length := by
      by_contra hlt2; have hlen1 : p.length = 1 := by omega
      rw [hlen1, Nat.sub_self, SimpleGraph.Walk.getVert_zero] at hpen2; exact ha2 hpen2
    have hprev_adj : bidirectedChainExtraGraph.skeleton.Adj
        (p.getVert (p.length - 2)) (p.getVert (p.length - 1)) := by
      have hadj := p.adj_getVert_succ (by omega : p.length - 2 < p.length)
      rwa [show p.length - 2 + 1 = p.length - 1 by omega] at hadj
    have hcol2 : bidirectedChainExtraGraph.HasHead (p.getVert (p.length - 2))
        (p.getVert (p.length - 1)) ∧
        bidirectedChainExtraGraph.HasHead (p.getVert (p.length - 2 + 2))
        (p.getVert (p.length - 2 + 1)) := by
      have hidx1 : p.length - 2 + 1 = p.length - 1 := by omega
      have hidx2 : p.length - 2 + 2 = p.length := by omega
      rw [hidx1, hidx2, p.getVert_length]; rw [hpen2] at hprev_adj hlast_adj ⊢
      exact h2_collider hprev_adj hlast_adj
    have hmem2 := (hconn.2.2 (p.length - 2) (by omega)).1
      (by simpa [show p.length - 2 + 1 = p.length - 1 by omega] using hcol2)
    rw [show p.length - 2 + 1 = p.length - 1 by omega, hpen2] at hmem2
    exact h2not hmem2
  have hanc0 : bidirectedChainExtraGraph.ancestralHull {0} = {0} :=
    isAncestralSet_iff_ancestralHull_eq.mp fun u v harr hv ↦ by
      fin_cases v <;> fin_cases u <;> simp at hv harr
  have hnotJ203 : ¬ bidirectedChainExtraGraph.MSeparated {2} {0} {3} := by
    intro hsep
    have hadj : bidirectedChainExtraGraph.skeleton.Adj 2 0 := by simp
    exact hsep rfl rfl hadj.toWalk (isColliderPath_toWalk hadj).1
      ⟨by simp, by simp, fun _ hk ↦ by simp at hk⟩
  have hnotOLM : ¬ bidirectedChainGraph.IsOrderedLocalMarkov bidirectedChainOrder
      bidirectedChainExtraGraph.MSeparated := by
    intro hOLM
    have hA023 : bidirectedChainGraph.IsAncestralSet {0, 2, 3} := by
      intro u v harr hv; rcases harr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at hv ⊢
    have hpast2 : ({0, 2, 3} : Set (Fin 4)) ⊆ pastSet bidirectedChainOrder 2 := by
      intro x _; rw [mem_pastSet_iff, bidirectedChainOrder_le_iff]; fin_cases x <;> decide
    have h := hOLM 2 {0, 2, 3} hA023 (by simp) hpast2
    rw [markovBlanket_two_sub_bidirectedChainGraph] at h
    have hsdiff : ({0, 2, 3} : Set (Fin 4)) \ insert 2 {3} = {0} := by
      ext x; fin_cases x <;> simp
    exact hnotJ203 (hsdiff ▸ h)
  have hnotAM : ¬ bidirectedChainGraph.IsAncestralMarkov bidirectedChainExtraGraph.MSeparated :=
    fun hAM ↦ hnotOLM (hAM.isOrderedLocalMarkov isAncestral_bidirectedChainGraph
      isTopologicalOrder_bidirectedChainOrder)
  refine ⟨hCG, fun i ↦ ?_, hnotOLM, hnotAM⟩
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
  · have hpast0 : pastSet bidirectedChainOrder 0 = {0} := by
      ext x; rw [mem_pastSet_iff, bidirectedChainOrder_le_iff]; fin_cases x <;> decide
    have hsdiff0 : pastSet bidirectedChainOrder 0 \
        insert 0 (bidirectedChainGraph.markovBlanket 0 (pastSet bidirectedChainOrder 0)) = ∅ := by
      rw [hpast0]; ext x; fin_cases x <;> simp
    rw [hsdiff0]; exact hCG.isSemiGraphoid.trivial_right _ _
  · have hpast1 : pastSet bidirectedChainOrder 1 = {0, 1, 3} := by
      ext x; rw [mem_pastSet_iff, bidirectedChainOrder_le_iff]; fin_cases x <;> decide
    have hdis1 : bidirectedChainGraph.districtIn {0, 1, 3} 1 = {1} :=
      districtIn_singleton_of_notMem_arc (by simp) (by intro v hv; fin_cases v <;> simp at hv ⊢)
    have hmb1 : bidirectedChainGraph.markovBlanket 1 {0, 1, 3} = {0} := by
      ext x; rw [mem_markovBlanket_iff, hdis1]; fin_cases x <;> simp
    rw [hpast1, hmb1]
    have hsdiff1 : ({0, 1, 3} : Set (Fin 4)) \ insert 1 {0} = {3} := by
      ext x; fin_cases x <;> simp
    rw [hsdiff1]; exact hmsep_three (by decide) (by decide) (by rw [hanc0]; simp)
  · have hpast2 : pastSet bidirectedChainOrder 2 = Set.univ := by
      ext x; rw [mem_pastSet_iff, bidirectedChainOrder_le_iff]; fin_cases x <;> decide
    rw [hpast2, markovBlanket_two_univ_bidirectedChainGraph]
    have hsdiff2 : (Set.univ : Set (Fin 4)) \ insert 2 {0, 1, 3} = ∅ := by
      ext x; fin_cases x <;> simp
    rw [hsdiff2]; exact hCG.isSemiGraphoid.trivial_right _ _
  · have hpast3 : pastSet bidirectedChainOrder 3 = {0, 3} := by
      ext x; rw [mem_pastSet_iff, bidirectedChainOrder_le_iff]; fin_cases x <;> decide
    have hdis3 : bidirectedChainGraph.districtIn {0, 3} 3 = {3} :=
      districtIn_singleton_of_notMem_arc (by simp) (by intro v hv; fin_cases v <;> simp at hv ⊢)
    have hmb3 : bidirectedChainGraph.markovBlanket 3 {0, 3} = ∅ := by
      ext x; rw [mem_markovBlanket_iff, hdis3]; fin_cases x <;> simp
    rw [hpast3, hmb3]
    have hsdiff3 : ({0, 3} : Set (Fin 4)) \ insert 3 ∅ = {0} := by
      ext x; fin_cases x <;> simp
    rw [hsdiff3]; exact (hmsep_three (by decide) (by decide) (by simp)).symm

end BidirectedChainWitness

end ProbabilityTheory
