/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.MetricBall
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Order.Lattice.Nat

/-!
# Induced Metric Balls, Distance-$h$ Degrees, and $(k, h)$-Core Numbers

Foundations of distance-$h$ $k$-cores on simple undirected graphs (`SimpleGraph V`) under standard
Lean axioms:

1. **Induced closed $h$-balls**: `PaperLib.SimpleGraph.induceMetricBall` (defined via walks of
   length at most `h` whose support stays inside `S`, together with a computable finset version
   `PaperLib.SimpleGraph.induceMetricBallFinset`), subtype correspondence with
   `(G.induce S).metricBall`, monotonicity in `S` and `h`, and radius step recurrences.
2. **Induced distance-$h$ degrees**: `PaperLib.SimpleGraph.induceDistDegree` and
   `PaperLib.SimpleGraph.distDegree`, base evaluations at `h = 0` and `h = 1`, cardinality
   identities, monotonicity on finite subsets, and strict cardinality bounds.
3. **$(k, h)$-core sets, subgraphs, and core numbers**: `PaperLib.SimpleGraph.IsDistCoreSet`,
   `PaperLib.SimpleGraph.distCoreVerts`, `PaperLib.SimpleGraph.distCore`, and
   `PaperLib.SimpleGraph.distCoreNumber`, including union closure on finite graphs, radius and
   threshold monotonicity, vanishing above `Nat.card V`, the $h = 1$ equivalence with the classical
   $k$-core lattice supremum, exact membership characterization
   `v ∈ distCoreVerts G h k ↔ k ≤ distCoreNumber G h v`, and the nonempty subset
   minimum-$h$-degree witness.

## Main definitions

* `PaperLib.SimpleGraph.induceMetricBall`: closed `h`-ball around `v` in the subgraph induced on
  `S`.
* `PaperLib.SimpleGraph.induceMetricBallFinset`: computable `Finset` realization of
  `induceMetricBall` on finite decidable graphs.
* `PaperLib.SimpleGraph.induceDistDegree`: induced distance-`h` degree of `v` in `S`.
* `PaperLib.SimpleGraph.distDegree`: ambient distance-`h` degree of `v` in `G`.
* `PaperLib.SimpleGraph.IsDistCoreSet`: predicate for `(k, h)`-core vertex subsets.
* `PaperLib.SimpleGraph.distCoreVerts`: vertex set of the distance-`h` `k`-core.
* `PaperLib.SimpleGraph.distCore`: induced distance-`h` `k`-core subgraph of `G`.
* `PaperLib.SimpleGraph.distCoreNumber`: distance-`h` core number of a vertex in `G`.

## Main results

* `PaperLib.SimpleGraph.coe_induceMetricBallFinset`,
  `PaperLib.SimpleGraph.mem_induceMetricBallFinset_iff`,
  `PaperLib.SimpleGraph.subtype_mem_induceMetricBall_iff`,
  `PaperLib.SimpleGraph.induceMetricBall_succ`.
* `PaperLib.SimpleGraph.induceDistDegree_one`,
  `PaperLib.SimpleGraph.ncard_induceMetricBall_eq_add_one`,
  `PaperLib.SimpleGraph.card_erase_induceMetricBallFinset`,
  `PaperLib.SimpleGraph.induceDistDegree_mono_set`,
  `PaperLib.SimpleGraph.induceDistDegree_mono_radius`.
* `PaperLib.SimpleGraph.isDistCoreSet_sUnion`,
  `PaperLib.SimpleGraph.isDistCoreSet_distCoreVerts`,
  `PaperLib.SimpleGraph.distCore_one_eq_sSup`,
  `PaperLib.SimpleGraph.mem_distCoreVerts_iff_le_distCoreNumber`,
  `PaperLib.SimpleGraph.exists_mem_induceDistDegree_le_distCoreNumber`.

## References

* R. Diestel, *Graph Theory*, 5th ed., Graduate Texts in Mathematics, vol. 173, Springer, 2017.
  DOI: `10.1007/978-3-662-53622-3`.
* B. Bollobás, *Modern Graph Theory*, Graduate Texts in Mathematics, vol. 184, Springer, 1998.
  DOI: `10.1007/978-1-4612-0619-4`.
* S. B. Seidman, *Network structure and minimum degree*, Social Networks 5 (1983), no. 3,
  269–287. DOI: `10.1016/0378-8733(83)90028-x`.
* B. Pittel, J. Spencer, and N. Wormald, *Sudden emergence of a giant $k$-core in a random graph*,
  J. Combin. Theory Ser. B 67 (1996), no. 1, 111–151. DOI: `10.1006/jctb.1996.0036`.
* V. Batagelj and M. Zaveršnik, *Fast algorithms for determining (generalized) core groups in
  social networks*, Adv. Data Anal. Classif. 5 (2010), no. 2, 129–145.
  DOI: `10.1007/s11634-010-0079-y`.
* F. Bonchi, A. Khan, and L. Severini, *Distance-generalized core decomposition*, Proc. ACM
  SIGMOD 2019, 1006–1023. DOI: `10.1145/3299869.3324962`.

## Tags

simple graph, metric ball, distance-h core, k-core, core number, graph degeneracy
-/

public section

open SimpleGraph

namespace PaperLib.SimpleGraph

/-! ### 1. Induced Closed $h$-Balls -/

section InduceMetricBall

variable {V : Type*}

/-- The closed `h`-ball around `v` in the induced subgraph on `S`, consisting of all vertices `u`
reachable from `v` by a walk in `G` of length at most `h` whose support lies entirely in `S`.
Equals `∅` whenever `v ∉ S`. -/
def induceMetricBall (G : SimpleGraph V) (S : Set V) (v : V) (h : ℕ) : Set V :=
  {u : V | ∃ p : G.Walk v u, p.length ≤ h ∧ ∀ w ∈ p.support, w ∈ S}

/-- Definitional expansion of `PaperLib.SimpleGraph.induceMetricBall`. -/
lemma induceMetricBall_def (G : SimpleGraph V) (S : Set V) (v : V) (h : ℕ) :
    induceMetricBall G S v h =
      {u : V | ∃ p : G.Walk v u, p.length ≤ h ∧ ∀ w ∈ p.support, w ∈ S} := by rfl

/-- Membership characterization of `PaperLib.SimpleGraph.induceMetricBall`. -/
@[grind =]
lemma mem_induceMetricBall_iff {G : SimpleGraph V} {S : Set V} {v u : V} {h : ℕ} :
    u ∈ induceMetricBall G S v h ↔
      ∃ p : G.Walk v u, p.length ≤ h ∧ ∀ w ∈ p.support, w ∈ S := Iff.rfl

/-- Every vertex in `induceMetricBall G S v h` belongs to `S`. -/
lemma induceMetricBall_subset (G : SimpleGraph V) (S : Set V) (v : V) (h : ℕ) :
    induceMetricBall G S v h ⊆ S := fun u ⟨p, _, hp⟩ ↦ hp u p.end_mem_support

/-- When `v ∉ S`, `induceMetricBall G S v h` is empty. -/
@[simp]
lemma induceMetricBall_of_notMem {G : SimpleGraph V} {S : Set V} {v : V} (hv : v ∉ S) (h : ℕ) :
    induceMetricBall G S v h = ∅ := by
  ext u
  simp only [mem_induceMetricBall_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro p _ hp
  exact hv (hp v p.start_mem_support)

/-- Every vertex `v ∈ S` belongs to its own induced `h`-ball. -/
lemma self_mem_induceMetricBall {G : SimpleGraph V} {S : Set V} {v : V} (hv : v ∈ S) (h : ℕ) :
    v ∈ induceMetricBall G S v h :=
  ⟨Walk.nil, Nat.zero_le h, by simp [hv]⟩

/-- Symmetry of membership in induced closed `h`-balls. -/
lemma symm_mem_induceMetricBall {G : SimpleGraph V} {S : Set V} {v u : V} {h : ℕ}
    (hu : u ∈ induceMetricBall G S v h) : v ∈ induceMetricBall G S u h := by
  obtain ⟨p, hlen, hp⟩ := hu
  refine ⟨p.reverse, by simpa using hlen, fun w hw ↦ hp w ?_⟩
  simpa using hw

/-- Symmetric equivalence for membership in induced closed `h`-balls. -/
lemma mem_induceMetricBall_comm {G : SimpleGraph V} {S : Set V} {v u : V} {h : ℕ} :
    u ∈ induceMetricBall G S v h ↔ v ∈ induceMetricBall G S u h :=
  ⟨symm_mem_induceMetricBall, symm_mem_induceMetricBall⟩

/-- On `Set.univ`, `induceMetricBall G Set.univ v h` coincides with `G.metricBall v h`. -/
@[simp]
lemma induceMetricBall_univ (G : SimpleGraph V) (v : V) (h : ℕ) :
    induceMetricBall G Set.univ v h = G.metricBall v h := by
  ext u
  rw [mem_induceMetricBall_iff, mem_metricBall_iff_exists_walk]
  simp

/-- Subtype equivalence between `induceMetricBall G S v h` and
`(G.induce S).metricBall ⟨v, hv⟩ h`. -/
lemma subtype_mem_induceMetricBall_iff {G : SimpleGraph V} {S : Set V} {v : V} (hv : v ∈ S)
    (u : S) (h : ℕ) :
    (u : V) ∈ induceMetricBall G S v h ↔ u ∈ (G.induce S).metricBall ⟨v, hv⟩ h := by
  rw [mem_induceMetricBall_iff, mem_metricBall_iff_exists_walk]
  constructor
  · rintro ⟨p, hlen, hp⟩
    refine ⟨p.induce S hp, ?_⟩
    have hlen' : (p.induce S hp).length = p.length := by
      rw [← Walk.length_map (Embedding.induce S).toHom (p.induce S hp), p.map_induce]
      rfl
    exact hlen'.trans_le hlen
  · rintro ⟨q, hq⟩
    have hlen : (q.map (Embedding.induce S).toHom).length ≤ h := by
      rw [Walk.length_map]
      exact hq
    have hsup : ∀ w ∈ (q.map (Embedding.induce S).toHom).support, w ∈ S := by
      intro w hw
      rw [Walk.support_map, List.mem_map] at hw
      obtain ⟨z, _, rfl⟩ := hw
      exact z.2
    exact ⟨q.map (Embedding.induce S).toHom, hlen, hsup⟩

/-- Membership in `induceMetricBall G S v h` expressed via `(G.induce S).metricBall`. -/
lemma mem_induceMetricBall_iff_mem_metricBall_induce {G : SimpleGraph V} {S : Set V} {v : V}
    (hv : v ∈ S) {u : V} {h : ℕ} :
    u ∈ induceMetricBall G S v h ↔
      ∃ hu : u ∈ S, ⟨u, hu⟩ ∈ (G.induce S).metricBall ⟨v, hv⟩ h :=
  ⟨fun hu ↦ ⟨induceMetricBall_subset G S v h hu,
      (subtype_mem_induceMetricBall_iff hv ⟨u, _⟩ h).mp hu⟩,
    fun ⟨hu, hball⟩ ↦ (subtype_mem_induceMetricBall_iff hv ⟨u, hu⟩ h).mpr hball⟩

/-- `induceMetricBall G S v h` is the subtype image of `(G.induce S).metricBall ⟨v, hv⟩ h`. -/
lemma induceMetricBall_eq_image_metricBall_induce {G : SimpleGraph V} {S : Set V} {v : V}
    (hv : v ∈ S) (h : ℕ) :
    induceMetricBall G S v h = Subtype.val '' (G.induce S).metricBall ⟨v, hv⟩ h := by
  ext u
  constructor
  · intro hu
    have huS : u ∈ S := induceMetricBall_subset G S v h hu
    exact ⟨⟨u, huS⟩, (subtype_mem_induceMetricBall_iff hv ⟨u, huS⟩ h).mp hu, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact (subtype_mem_induceMetricBall_iff hv z h).mpr hz

/-- Induced closed `h`-balls are monotone in the restricting vertex set. -/
lemma induceMetricBall_mono_set {G : SimpleGraph V} {S T : Set V} (hST : S ⊆ T) (v : V) (h : ℕ) :
    induceMetricBall G S v h ⊆ induceMetricBall G T v h :=
  fun _ ⟨p, hlen, hp⟩ ↦ ⟨p, hlen, fun w hw ↦ hST (hp w hw)⟩

/-- Induced closed `h`-balls are monotone in the radius. -/
lemma induceMetricBall_mono_radius {G : SimpleGraph V} (S : Set V) (v : V) {h₁ h₂ : ℕ}
    (hh : h₁ ≤ h₂) : induceMetricBall G S v h₁ ⊆ induceMetricBall G S v h₂ :=
  fun _ ⟨p, hlen, hp⟩ ↦ ⟨p, hlen.trans hh, hp⟩

/-- For `v ∈ S`, the induced closed `0`-ball around `v` is `{v}`. -/
@[simp]
lemma induceMetricBall_zero {G : SimpleGraph V} {S : Set V} {v : V} (hv : v ∈ S) :
    induceMetricBall G S v 0 = {v} := by
  ext u
  simp only [mem_induceMetricBall_iff, Nat.le_zero, Walk.length_eq_zero_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨p, hp, _⟩
    exact hp.eq.symm
  · rintro rfl
    exact ⟨Walk.nil, Walk.nil_nil, fun _ hw ↦ by simp_all⟩

/-- For `v ∈ S`, the induced closed `1`-ball around `v` is `insert v (G.neighborSet v ∩ S)`. -/
lemma induceMetricBall_one {G : SimpleGraph V} {S : Set V} {v : V} (hv : v ∈ S) :
    induceMetricBall G S v 1 = insert v (G.neighborSet v ∩ S) := by
  ext u
  simp only [mem_induceMetricBall_iff, Set.mem_insert_iff, Set.mem_inter_iff, mem_neighborSet]
  constructor
  · rintro ⟨p, hlen, hp⟩
    cases p with
    | nil => exact Or.inl rfl
    | @cons _ w _ hadj q =>
      have hq0 : q.length = 0 := by
        simp only [Walk.length_cons] at hlen
        omega
      obtain rfl := Walk.eq_of_length_eq_zero hq0
      exact Or.inr ⟨hadj, hp w (by simp)⟩
  · rintro (rfl | ⟨hadj, hu⟩)
    · exact ⟨Walk.nil, by simp, fun _ hw ↦ by simp_all⟩
    · refine ⟨hadj.toWalk, by simp, fun z hz ↦ ?_⟩
      simp only [Adj.support_toWalk, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl <;> assumption

/-- Inductive characterization of `induceMetricBall G S v (h + 1)` as `insert v` of the union of
radius-`h` induced balls around neighbors of `v` in `S`. -/
lemma induceMetricBall_succ {G : SimpleGraph V} {S : Set V} {v : V} (hv : v ∈ S) (h : ℕ) :
    induceMetricBall G S v (h + 1) =
      insert v (⋃ w ∈ G.neighborSet v ∩ S, induceMetricBall G S w h) := by
  ext u
  simp only [mem_induceMetricBall_iff, Set.mem_insert_iff, Set.mem_iUnion, Set.mem_inter_iff,
    mem_neighborSet, exists_prop]
  constructor
  · rintro ⟨p, hlen, hp⟩
    cases p with
    | nil => exact Or.inl rfl
    | @cons _ w _ hadj q =>
      refine Or.inr ⟨w, ⟨hadj, hp w (by simp)⟩, q, ?_, fun z hz ↦ hp z (by simp [hz])⟩
      simpa using hlen
  · rintro (rfl | ⟨w, ⟨hadj, _⟩, q, hlen, hq⟩)
    · exact ⟨Walk.nil, by simp, fun _ hw ↦ by simp_all⟩
    · refine ⟨Walk.cons hadj q, by simpa using hlen, fun z hz ↦ ?_⟩
      simp only [Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact hv
      · exact hq z hz

/-- Union form of `induceMetricBall_succ`. -/
lemma induceMetricBall_succ_eq_union {G : SimpleGraph V} {S : Set V} {v : V} (hv : v ∈ S) (h : ℕ) :
    induceMetricBall G S v (h + 1) =
      induceMetricBall G S v h ∪ ⋃ w ∈ G.neighborSet v ∩ S, induceMetricBall G S w h := by
  apply Set.Subset.antisymm
  · rw [induceMetricBall_succ hv h]
    exact Set.insert_subset (Set.mem_union_left _ (self_mem_induceMetricBall hv h))
      Set.subset_union_right
  · refine Set.union_subset (induceMetricBall_mono_radius S v (Nat.le_succ h)) ?_
    rw [induceMetricBall_succ hv h]
    exact Set.subset_insert _ _

/-- Computable `Finset` realization of `induceMetricBall G (F : Set V) v h` on finite graphs. -/
@[expose]
def induceMetricBallFinset (G : SimpleGraph V) [DecidableEq V] [Fintype V] [DecidableRel G.Adj]
    (F : Finset V) (v : V) : ℕ → Finset V
  | 0 => if v ∈ F then {v} else ∅
  | i + 1 =>
    if v ∈ F then
      insert v ((G.neighborFinset v ∩ F).biUnion fun w ↦ induceMetricBallFinset G F w i)
    else ∅

/-- Radius-`0` equation for `PaperLib.SimpleGraph.induceMetricBallFinset`. -/
lemma induceMetricBallFinset_zero (G : SimpleGraph V) [DecidableEq V] [Fintype V]
    [DecidableRel G.Adj] (F : Finset V) (v : V) :
    induceMetricBallFinset G F v 0 = if v ∈ F then {v} else ∅ := rfl

/-- Step equation for `PaperLib.SimpleGraph.induceMetricBallFinset`. -/
lemma induceMetricBallFinset_succ (G : SimpleGraph V) [DecidableEq V] [Fintype V]
    [DecidableRel G.Adj] (F : Finset V) (v : V) (i : ℕ) :
    induceMetricBallFinset G F v (i + 1) =
      if v ∈ F then
        insert v ((G.neighborFinset v ∩ F).biUnion fun w ↦ induceMetricBallFinset G F w i)
      else ∅ := rfl

/-- When `v ∉ F`, `induceMetricBallFinset G F v h` is empty. -/
@[simp]
lemma induceMetricBallFinset_of_notMem {G : SimpleGraph V} [DecidableEq V] [Fintype V]
    [DecidableRel G.Adj] {F : Finset V} {v : V} (hv : v ∉ F) (h : ℕ) :
    induceMetricBallFinset G F v h = ∅ := by
  cases h <;> simp [induceMetricBallFinset_zero, induceMetricBallFinset_succ, hv]

/-- Coercion of `induceMetricBallFinset G F v h` to `Set V` equals
`induceMetricBall G (F : Set V) v h`. -/
@[simp]
lemma coe_induceMetricBallFinset (G : SimpleGraph V) [DecidableEq V] [Fintype V]
    [DecidableRel G.Adj] (F : Finset V) (v : V) (h : ℕ) :
    (induceMetricBallFinset G F v h : Set V) = induceMetricBall G (F : Set V) v h := by
  induction h generalizing v with
  | zero =>
    by_cases hv : v ∈ F <;> simp [induceMetricBallFinset_zero, hv]
  | succ i ih =>
    by_cases hv : v ∈ F
    · rw [induceMetricBallFinset_succ, induceMetricBall_succ (Finset.mem_coe.mpr hv) i]
      simp only [hv, ↓reduceIte, Finset.coe_insert, Finset.coe_biUnion, Finset.mem_inter,
        mem_neighborFinset, Finset.mem_coe, Set.mem_inter_iff, mem_neighborSet]
      congr 1
      ext u
      simp [ih]
    · simp [hv]

/-- Membership equivalence between `induceMetricBallFinset G F v h` and
`induceMetricBall G (F : Set V) v h`. -/
@[simp, grind =]
lemma mem_induceMetricBallFinset_iff {G : SimpleGraph V} [DecidableEq V] [Fintype V]
    [DecidableRel G.Adj] {F : Finset V} {v u : V} {h : ℕ} :
    u ∈ induceMetricBallFinset G F v h ↔ u ∈ induceMetricBall G (F : Set V) v h := by
  rw [← Finset.mem_coe, coe_induceMetricBallFinset]

end InduceMetricBall

/-! ### 2. Induced Distance-$h$ Degrees -/

section InduceDistDegree

variable {V : Type*}

/-- The distance-`h` degree of `v` inside the induced subgraph on `S`, defined as the cardinality
of `induceMetricBall G S v h \ {v}`. -/
noncomputable def induceDistDegree (G : SimpleGraph V) (S : Set V) (h : ℕ) (v : V) : ℕ :=
  (induceMetricBall G S v h \ {v}).ncard

/-- Definitional expansion of `PaperLib.SimpleGraph.induceDistDegree`. -/
lemma induceDistDegree_def (G : SimpleGraph V) (S : Set V) (h : ℕ) (v : V) :
    induceDistDegree G S h v = (induceMetricBall G S v h \ {v}).ncard := by rfl

/-- The ambient distance-`h` degree of `v` in `G`. -/
noncomputable def distDegree (G : SimpleGraph V) (h : ℕ) (v : V) : ℕ :=
  induceDistDegree G Set.univ h v

/-- Definitional expansion of `PaperLib.SimpleGraph.distDegree`. -/
lemma distDegree_def (G : SimpleGraph V) (h : ℕ) (v : V) :
    distDegree G h v = induceDistDegree G Set.univ h v := by rfl

/-- Ambient distance-`h` degree expressed via `G.metricBall v h`. -/
lemma distDegree_eq_ncard_metricBall_sdiff (G : SimpleGraph V) (h : ℕ) (v : V) :
    distDegree G h v = (G.metricBall v h \ {v}).ncard := by
  rw [distDegree_def, induceDistDegree_def, induceMetricBall_univ]

/-- When `v ∉ S`, `induceDistDegree G S h v = 0`. -/
@[simp]
lemma induceDistDegree_of_notMem {G : SimpleGraph V} {S : Set V} {v : V} (hv : v ∉ S) (h : ℕ) :
    induceDistDegree G S h v = 0 := by
  simp [induceDistDegree_def, hv]

/-- At radius `0`, `induceDistDegree G S 0 v = 0`. -/
@[simp]
lemma induceDistDegree_zero (G : SimpleGraph V) (S : Set V) (v : V) :
    induceDistDegree G S 0 v = 0 := by
  rw [induceDistDegree_def]
  by_cases hv : v ∈ S <;> simp [hv]

/-- At radius `0`, `distDegree G 0 v = 0`. -/
@[simp]
lemma distDegree_zero (G : SimpleGraph V) (v : V) : distDegree G 0 v = 0 :=
  induceDistDegree_zero G Set.univ v

/-- For `v ∈ S`, `induceDistDegree G S 1 v` equals `(G.neighborSet v ∩ S).ncard`. -/
lemma induceDistDegree_one {G : SimpleGraph V} {S : Set V} {v : V} (hv : v ∈ S) :
    induceDistDegree G S 1 v = (G.neighborSet v ∩ S).ncard := by
  rw [induceDistDegree_def, induceMetricBall_one hv, Set.insert_sdiff_self_of_notMem]
  exact fun hmem ↦ G.loopless.irrefl v hmem.1

/-- At radius `1`, `distDegree G 1 v` equals `(G.neighborSet v).ncard`. -/
lemma distDegree_one (G : SimpleGraph V) (v : V) :
    distDegree G 1 v = (G.neighborSet v).ncard := by
  rw [distDegree_def, induceDistDegree_one (Set.mem_univ v), Set.inter_univ]

/-- For finite `S` and `v ∈ S`, the size of `induceMetricBall G S v h` is
`induceDistDegree G S h v + 1`. -/
lemma ncard_induceMetricBall_eq_add_one {G : SimpleGraph V} {S : Set V} (hS : S.Finite)
    {v : V} (hv : v ∈ S) (h : ℕ) :
    (induceMetricBall G S v h).ncard = induceDistDegree G S h v + 1 := by
  rw [induceDistDegree_def,
    Set.ncard_sdiff_singleton_add_one (self_mem_induceMetricBall hv h)
      (hS.subset (induceMetricBall_subset G S v h))]

/-- Finset cardinality evaluation of `induceMetricBallFinset G F v h` for `v ∈ F`. -/
lemma card_induceMetricBallFinset_eq_add_one {G : SimpleGraph V} [DecidableEq V] [Fintype V]
    [DecidableRel G.Adj] {F : Finset V} {v : V} (hv : v ∈ F) (h : ℕ) :
    (induceMetricBallFinset G F v h).card = induceDistDegree G (F : Set V) h v + 1 := by
  rw [← Set.ncard_coe_finset, coe_induceMetricBallFinset]
  exact ncard_induceMetricBall_eq_add_one F.finite_toSet hv h

/-- Finset cardinality evaluation of `induceDistDegree G (F : Set V) h v`. -/
lemma card_erase_induceMetricBallFinset (G : SimpleGraph V) [DecidableEq V] [Fintype V]
    [DecidableRel G.Adj] (F : Finset V) (v : V) (h : ℕ) :
    ((induceMetricBallFinset G F v h).erase v).card = induceDistDegree G (F : Set V) h v := by
  rw [← Set.ncard_coe_finset, Finset.coe_erase, coe_induceMetricBallFinset, induceDistDegree_def]

/-- Monotonicity of `induceDistDegree` in the restricting finite vertex set. -/
lemma induceDistDegree_mono_set {G : SimpleGraph V} {S T : Set V} (hST : S ⊆ T) (v : V) (h : ℕ)
    (hT : T.Finite := by apply Set.toFinite) :
    induceDistDegree G S h v ≤ induceDistDegree G T h v :=
  Set.ncard_le_ncard (Set.sdiff_subset_sdiff_left (induceMetricBall_mono_set hST v h))
    (hT.subset (induceMetricBall_subset G T v h)).sdiff

/-- Monotonicity of `induceDistDegree` in the radius on finite vertex sets. -/
lemma induceDistDegree_mono_radius {G : SimpleGraph V} {S : Set V} (v : V) {h₁ h₂ : ℕ}
    (hh : h₁ ≤ h₂) (hS : S.Finite := by apply Set.toFinite) :
    induceDistDegree G S h₁ v ≤ induceDistDegree G S h₂ v :=
  Set.ncard_le_ncard (Set.sdiff_subset_sdiff_left (induceMetricBall_mono_radius S v hh))
    (hS.subset (induceMetricBall_subset G S v h₂)).sdiff

/-- Strict cardinality bound `induceDistDegree G S h v < S.ncard` for finite `S` and `v ∈ S`. -/
lemma induceDistDegree_lt_ncard {G : SimpleGraph V} {S : Set V} (hS : S.Finite)
    {v : V} (hv : v ∈ S) (h : ℕ) : induceDistDegree G S h v < S.ncard := by
  have hle : induceDistDegree G S h v + 1 ≤ S.ncard := by
    rw [← ncard_induceMetricBall_eq_add_one hS hv h]
    exact Set.ncard_le_ncard (induceMetricBall_subset G S v h) hS
  omega

/-- On a finite vertex type, `distDegree G h v < Nat.card V` for every vertex `v`. -/
lemma distDegree_lt_natCard [Finite V] (G : SimpleGraph V) (h : ℕ) (v : V) :
    distDegree G h v < Nat.card V := by
  rw [distDegree_def, ← Set.ncard_univ]
  exact induceDistDegree_lt_ncard Set.finite_univ (Set.mem_univ v) h

end InduceDistDegree

/-! ### 3. $(k, h)$-Core Sets, Subgraphs, and Core Numbers -/

section DistCore

variable {V : Type*}

/-- A subset `S ⊆ V` is a `(k, h)`-core set in `G` if every vertex `v ∈ S` has induced
distance-`h` degree at least `k` inside `S`. -/
def IsDistCoreSet (G : SimpleGraph V) (h k : ℕ) (S : Set V) : Prop :=
  ∀ v ∈ S, k ≤ induceDistDegree G S h v

/-- Definitional expansion of `PaperLib.SimpleGraph.IsDistCoreSet`. -/
lemma isDistCoreSet_def (G : SimpleGraph V) (h k : ℕ) (S : Set V) :
    IsDistCoreSet G h k S = (∀ v ∈ S, k ≤ induceDistDegree G S h v) := by rfl

/-- Logical characterization of `PaperLib.SimpleGraph.IsDistCoreSet`. -/
@[grind =]
lemma isDistCoreSet_iff {G : SimpleGraph V} {h k : ℕ} {S : Set V} :
    IsDistCoreSet G h k S ↔ ∀ v ∈ S, k ≤ induceDistDegree G S h v := Iff.rfl

/-- The empty vertex set is a `(k, h)`-core set for every `h` and `k`. -/
lemma isDistCoreSet_empty (G : SimpleGraph V) (h k : ℕ) : IsDistCoreSet G h k ∅ :=
  fun _ hv ↦ hv.elim

/-- Every vertex set is a `(0, h)`-core set. -/
lemma isDistCoreSet_zero (G : SimpleGraph V) (h : ℕ) (S : Set V) : IsDistCoreSet G h 0 S :=
  fun _ _ ↦ Nat.zero_le _

/-- The vertex set of the distance-`h` `k`-core of `G`, defined as the union of all
`(k, h)`-core sets. -/
def distCoreVerts (G : SimpleGraph V) (h k : ℕ) : Set V :=
  ⋃₀ {S : Set V | IsDistCoreSet G h k S}

/-- Definitional expansion of `PaperLib.SimpleGraph.distCoreVerts`. -/
lemma distCoreVerts_def (G : SimpleGraph V) (h k : ℕ) :
    distCoreVerts G h k = ⋃₀ {S : Set V | IsDistCoreSet G h k S} := by rfl

/-- The distance-`h` `k`-core subgraph of `G`, induced on `distCoreVerts G h k`. -/
def distCore (G : SimpleGraph V) (h k : ℕ) : G.Subgraph :=
  (⊤ : G.Subgraph).induce (distCoreVerts G h k)

/-- Definitional expansion of `PaperLib.SimpleGraph.distCore`. -/
lemma distCore_def (G : SimpleGraph V) (h k : ℕ) :
    distCore G h k = (⊤ : G.Subgraph).induce (distCoreVerts G h k) := by rfl

/-- Every `(k, h)`-core set is contained in `distCoreVerts G h k`. -/
lemma subset_distCoreVerts_of_isDistCoreSet {G : SimpleGraph V} {h k : ℕ} {S : Set V}
    (hS : IsDistCoreSet G h k S) : S ⊆ distCoreVerts G h k :=
  Set.subset_sUnion_of_mem hS

/-- `distCore G h k` is an induced subgraph of `G`. -/
lemma distCore_isInduced (G : SimpleGraph V) (h k : ℕ) : (distCore G h k).IsInduced :=
  fun _ hu _ hv huv ↦ ⟨hu, hv, huv⟩

/-- The vertex set of `distCore G h k` is `distCoreVerts G h k`. -/
@[simp]
lemma distCore_verts (G : SimpleGraph V) (h k : ℕ) :
    (distCore G h k).verts = distCoreVerts G h k := by rfl

/-- Adjacency characterization of `distCore G h k`. -/
@[grind =]
lemma distCore_adj_iff (G : SimpleGraph V) (h k : ℕ) {u v : V} :
    (distCore G h k).Adj u v ↔
      u ∈ distCoreVerts G h k ∧ v ∈ distCoreVerts G h k ∧ G.Adj u v := Iff.rfl

/-- At threshold `k = 0`, `distCoreVerts G h 0 = Set.univ`. -/
@[simp]
lemma distCoreVerts_zero (G : SimpleGraph V) (h : ℕ) : distCoreVerts G h 0 = Set.univ :=
  Set.eq_univ_of_forall fun v ↦
    subset_distCoreVerts_of_isDistCoreSet (isDistCoreSet_zero G h Set.univ) (Set.mem_univ v)

/-- At threshold `k = 0`, `distCore G h 0 = ⊤`. -/
@[simp]
lemma distCore_zero (G : SimpleGraph V) (h : ℕ) : distCore G h 0 = ⊤ := by
  rw [distCore_def, distCoreVerts_zero]
  ext <;> simp

/-- `distCoreVerts G h k` is antitone in the threshold `k`. -/
lemma distCoreVerts_anti (G : SimpleGraph V) (h : ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    distCoreVerts G h k₂ ⊆ distCoreVerts G h k₁ :=
  fun _ ⟨S, hS, hvS⟩ ↦ ⟨S, fun w hw ↦ hk.trans (hS w hw), hvS⟩

/-- `distCore G h k` is antitone in the threshold `k`. -/
lemma distCore_anti (G : SimpleGraph V) (h : ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    distCore G h k₂ ≤ distCore G h k₁ :=
  Subgraph.induce_mono_right (distCoreVerts_anti G h hk)

/-- At radius `h = 0` and positive threshold `k`, `distCoreVerts G 0 k = ∅`. -/
@[simp]
lemma distCoreVerts_zero_of_pos (G : SimpleGraph V) {k : ℕ} (hk : 0 < k) :
    distCoreVerts G 0 k = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro v ⟨S, hS, hvS⟩
  have hle := hS v hvS
  rw [induceDistDegree_zero G S v] at hle
  omega

/-- At radius `h = 0` and positive threshold `k`, `distCore G 0 k = ⊥`. -/
@[simp]
lemma distCore_zero_of_pos (G : SimpleGraph V) {k : ℕ} (hk : 0 < k) :
    distCore G 0 k = ⊥ := by
  rw [distCore_def, distCoreVerts_zero_of_pos G hk, Subgraph.induce_empty]

/-- On a finite vertex type, any union of `(k, h)`-core sets is again a `(k, h)`-core set. -/
theorem isDistCoreSet_sUnion [Finite V] {G : SimpleGraph V} {h k : ℕ} {𝒞 : Set (Set V)}
    (h𝒞 : ∀ S ∈ 𝒞, IsDistCoreSet G h k S) : IsDistCoreSet G h k (⋃₀ 𝒞) := by
  rintro v ⟨S, hS𝒞, hvS⟩
  exact (h𝒞 S hS𝒞 v hvS).trans
    (induceDistDegree_mono_set (Set.subset_sUnion_of_mem hS𝒞) v h)

/-- On a finite vertex type, `distCoreVerts G h k` is itself a `(k, h)`-core set. -/
theorem isDistCoreSet_distCoreVerts [Finite V] (G : SimpleGraph V) (h k : ℕ) :
    IsDistCoreSet G h k (distCoreVerts G h k) :=
  isDistCoreSet_sUnion fun _ hS ↦ hS

/-- On a finite vertex type, `distCoreVerts G h k` is monotone in the radius `h`. -/
lemma distCoreVerts_mono_radius [Finite V] (G : SimpleGraph V) {h₁ h₂ : ℕ} (hh : h₁ ≤ h₂)
    (k : ℕ) : distCoreVerts G h₁ k ⊆ distCoreVerts G h₂ k :=
  subset_distCoreVerts_of_isDistCoreSet fun v hv ↦
    (isDistCoreSet_distCoreVerts G h₁ k v hv).trans
      (induceDistDegree_mono_radius v hh)

/-- On a finite vertex type, `distCore G h k` is monotone in the radius `h`. -/
lemma distCore_mono_radius [Finite V] (G : SimpleGraph V) {h₁ h₂ : ℕ} (hh : h₁ ≤ h₂)
    (k : ℕ) : distCore G h₁ k ≤ distCore G h₂ k :=
  Subgraph.induce_mono_right (distCoreVerts_mono_radius G hh k)

/-- On a finite vertex type, `distCoreVerts G h k` is empty whenever `Nat.card V ≤ k`. -/
theorem distCoreVerts_eq_empty_of_natCard_le [Finite V] (G : SimpleGraph V) (h : ℕ) {k : ℕ}
    (hk : Nat.card V ≤ k) : distCoreVerts G h k = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro v hv
  have hge := isDistCoreSet_distCoreVerts G h k v hv
  have hlt := induceDistDegree_lt_ncard (G := G) (Set.toFinite _) hv h
  have hcard : (distCoreVerts G h k).ncard ≤ Nat.card V := Set.ncard_le_card _
  omega

/-- On a finite vertex type, `distCore G h k = ⊥` whenever `Nat.card V ≤ k`. -/
theorem distCore_eq_bot_of_natCard_le [Finite V] (G : SimpleGraph V) (h : ℕ) {k : ℕ}
    (hk : Nat.card V ≤ k) : distCore G h k = ⊥ := by
  rw [distCore_def, distCoreVerts_eq_empty_of_natCard_le G h hk, Subgraph.induce_empty]

/-- Classical $k$-core bridge: for `h = 1` on a finite vertex type, `distCore G 1 k` equals
the supremum of all subgraphs `H` in which every vertex has at least `k` neighbors in `H`. -/
theorem distCore_one_eq_sSup [Finite V] (G : SimpleGraph V) (k : ℕ) :
    distCore G 1 k = sSup {H : G.Subgraph | ∀ v ∈ H.verts, k ≤ (H.neighborSet v).ncard} := by
  apply le_antisymm
  · refine le_sSup ?_
    intro v hv
    have hv' : v ∈ distCoreVerts G 1 k := hv
    have hdeg := isDistCoreSet_distCoreVerts G 1 k v hv'
    rw [induceDistDegree_one hv'] at hdeg
    have hnbr : (distCore G 1 k).neighborSet v = G.neighborSet v ∩ distCoreVerts G 1 k := by
      ext w
      simp [distCore_adj_iff, hv', and_comm]
    rwa [hnbr]
  · refine sSup_le ?_
    intro H hH
    have hcore : IsDistCoreSet G 1 k H.verts := by
      intro v hv
      rw [induceDistDegree_one hv]
      have hsub : H.neighborSet v ⊆ G.neighborSet v ∩ H.verts := fun w hw ↦
        ⟨H.adj_sub hw, H.edge_vert (H.adj_symm hw)⟩
      exact (hH v hv).trans (Set.ncard_le_ncard hsub (Set.toFinite _))
    have hverts : H.verts ⊆ distCoreVerts G 1 k := subset_distCoreVerts_of_isDistCoreSet hcore
    exact ⟨hverts, fun {u v} huv ↦ ⟨hverts huv.fst_mem, hverts huv.snd_mem, H.adj_sub huv⟩⟩

/-- The $(k, h)$-core number (distance-`h` core number) of `v` in `G`:
the largest `k` such that `v` belongs to the distance-`h` `k`-core of `G`. -/
noncomputable def distCoreNumber (G : SimpleGraph V) (h : ℕ) (v : V) : ℕ :=
  sSup {k : ℕ | v ∈ distCoreVerts G h k}

/-- Definitional expansion of `PaperLib.SimpleGraph.distCoreNumber`. -/
lemma distCoreNumber_def (G : SimpleGraph V) (h : ℕ) (v : V) :
    distCoreNumber G h v = sSup {k : ℕ | v ∈ distCoreVerts G h k} := by rfl

/-- The set `{k : ℕ | v ∈ distCoreVerts G h k}` is bounded above by `Nat.card V`. -/
lemma bddAbove_distCoreVerts_set (G : SimpleGraph V) [Finite V] (h : ℕ) (v : V) :
    BddAbove {k : ℕ | v ∈ distCoreVerts G h k} := by
  refine ⟨Nat.card V, fun k hk ↦ ?_⟩
  by_contra hlt
  have hkge : Nat.card V ≤ k := Nat.le_of_not_le hlt
  have hemp := distCoreVerts_eq_empty_of_natCard_le G h hkge
  change v ∈ distCoreVerts G h k at hk
  rw [hemp] at hk
  exact hk

/-- Strict upper bound `distCoreNumber G h v < Nat.card V`. -/
theorem distCoreNumber_lt_natCard (G : SimpleGraph V) [Finite V] (h : ℕ) (v : V) :
    distCoreNumber G h v < Nat.card V := by
  by_contra hle
  have hkge : Nat.card V ≤ distCoreNumber G h v := Nat.le_of_not_lt hle
  have hmem : distCoreNumber G h v ∈ {k : ℕ | v ∈ distCoreVerts G h k} :=
    Nat.sSup_mem ⟨0, by simp⟩ (bddAbove_distCoreVerts_set G h v)
  have hemp := distCoreVerts_eq_empty_of_natCard_le G h hkge
  change v ∈ distCoreVerts G h (distCoreNumber G h v) at hmem
  rw [hemp] at hmem
  exact hmem

/-- Exact characterization of core membership via `PaperLib.SimpleGraph.distCoreNumber`:
`v ∈ distCoreVerts G h k ↔ k ≤ distCoreNumber G h v`. -/
@[simp, grind =]
theorem mem_distCoreVerts_iff_le_distCoreNumber {G : SimpleGraph V} [Finite V] {h k : ℕ}
    {v : V} : v ∈ distCoreVerts G h k ↔ k ≤ distCoreNumber G h v := by
  constructor
  · intro hv
    exact le_csSup (bddAbove_distCoreVerts_set G h v) hv
  · intro hk
    have hmem : distCoreNumber G h v ∈ {m : ℕ | v ∈ distCoreVerts G h m} :=
      Nat.sSup_mem ⟨0, by simp⟩ (bddAbove_distCoreVerts_set G h v)
    exact distCoreVerts_anti G h hk hmem

/-- At radius `0`, every vertex has distance-`0` core number `0`. -/
@[simp]
theorem distCoreNumber_zero (G : SimpleGraph V) [Finite V] (v : V) :
    distCoreNumber G 0 v = 0 := by
  by_contra hne
  have hpos : 0 < distCoreNumber G 0 v := Nat.pos_of_ne_zero hne
  have hv : v ∈ distCoreVerts G 0 1 := mem_distCoreVerts_iff_le_distCoreNumber.mpr hpos
  simp at hv

/-- Every vertex belongs to its own optimal distance-`h` core
`distCoreVerts G h (distCoreNumber G h v)`. -/
theorem self_mem_distCoreVerts_distCoreNumber (G : SimpleGraph V) [Finite V] (h : ℕ) (v : V) :
    v ∈ distCoreVerts G h (distCoreNumber G h v) :=
  mem_distCoreVerts_iff_le_distCoreNumber.mpr le_rfl

/-- `distCoreNumber G h v` is bounded above by the induced distance-`h` degree of `v` in its
optimal core `distCoreVerts G h (distCoreNumber G h v)`. -/
theorem distCoreNumber_le_induceDistDegree_distCoreVerts (G : SimpleGraph V) [Finite V]
    (h : ℕ) (v : V) :
    distCoreNumber G h v ≤
      induceDistDegree G (distCoreVerts G h (distCoreNumber G h v)) h v :=
  isDistCoreSet_distCoreVerts G h (distCoreNumber G h v) v
    (self_mem_distCoreVerts_distCoreNumber G h v)

/-- Whenever `v ∈ distCoreVerts G h k`, `distCoreNumber G h v` is bounded above by the induced
distance-`h` degree of `v` inside `distCoreVerts G h k`. -/
theorem distCoreNumber_le_of_mem_distCoreVerts {G : SimpleGraph V} [Finite V] {h k : ℕ} {v : V}
    (hv : v ∈ distCoreVerts G h k) :
    distCoreNumber G h v ≤ induceDistDegree G (distCoreVerts G h k) h v := by
  have hk : k ≤ distCoreNumber G h v := mem_distCoreVerts_iff_le_distCoreNumber.mp hv
  exact (distCoreNumber_le_induceDistDegree_distCoreVerts G h v).trans
    (induceDistDegree_mono_set (distCoreVerts_anti G h hk) v h)

/-- The distance-`h` core number of `v` never exceeds its ambient distance-`h` degree
`distDegree G h v`. -/
theorem distCoreNumber_le_distDegree (G : SimpleGraph V) [Finite V] (h : ℕ) (v : V) :
    distCoreNumber G h v ≤ distDegree G h v :=
  (distCoreNumber_le_induceDistDegree_distCoreVerts G h v).trans
    (induceDistDegree_mono_set (Set.subset_univ _) v h)

/-- The distance-`h` core number is monotone in the radius `h`. -/
theorem distCoreNumber_mono_radius (G : SimpleGraph V) [Finite V] {h₁ h₂ : ℕ} (hh : h₁ ≤ h₂)
    (v : V) : distCoreNumber G h₁ v ≤ distCoreNumber G h₂ v :=
  mem_distCoreVerts_iff_le_distCoreNumber.mp
    (distCoreVerts_mono_radius G hh _ (self_mem_distCoreVerts_distCoreNumber G h₁ v))

/-- Every nonempty subset `S ⊆ V` of a finite graph contains a vertex whose induced
distance-`h` degree inside `S` is at most its distance-`h` core number. -/
theorem exists_mem_induceDistDegree_le_distCoreNumber {G : SimpleGraph V} [Finite V] (h : ℕ)
    {S : Set V} (hS : S.Nonempty) :
    ∃ u ∈ S, induceDistDegree G S h u ≤ distCoreNumber G h u := by
  classical
  by_contra hnot
  push Not at hnot
  have hFne : Set.Finite.toFinset (Set.toFinite S) |>.Nonempty := by
    simpa using hS
  obtain ⟨u₀, hu₀F, hu₀min⟩ :=
    Finset.exists_min_image (Set.toFinite S).toFinset (distCoreNumber G h) hFne
  have hu₀S : u₀ ∈ S := (Set.Finite.mem_toFinset _).mp hu₀F
  let m := distCoreNumber G h u₀
  have hcore : IsDistCoreSet G h (m + 1) S := by
    intro u hu
    have hmin : m ≤ distCoreNumber G h u := hu₀min u ((Set.Finite.mem_toFinset _).mpr hu)
    have hlt : distCoreNumber G h u < induceDistDegree G S h u := hnot u hu
    omega
  have hle : m + 1 ≤ distCoreNumber G h u₀ :=
    mem_distCoreVerts_iff_le_distCoreNumber.mp (subset_distCoreVerts_of_isDistCoreSet hcore hu₀S)
  change m + 1 ≤ m at hle
  omega

end DistCore

end PaperLib.SimpleGraph
