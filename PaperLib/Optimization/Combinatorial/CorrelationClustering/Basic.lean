module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Density
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Nat.Choose.Sum

/-!
# Correlation Clustering, Cluster Cost, and the Cluster LP

Foundational definitions and identities for Correlation Clustering, self-loop-inclusive degrees,
cluster cost, optimal clusterings, and the Cluster Linear Program (Cluster LP) on a finite simple
graph $G = (V, E^+)$, formulated directly on `SimpleGraph V` and
`Finpartition (Finset.univ : Finset V)`. All results are proved under standard Lean axioms.

## Main declarations

- `posDeg`, `negDegIn`, `posDegIn`: positive degree $d^+(v) = \deg_G(v) + 1$ (accounting for the
  positive self-loop $vv$), relative negative degree $d^-(v, S)$, and relative positive degree
  $d^+(v, S)$, together with the partition identity `posDegIn_add_negDegIn_eq_card`.
- `clusterCost`: cluster cost $\mathrm{cost}(S) = \frac{1}{2}|E^+(S, V \setminus S)| + |E^-(S)|$
  expressed via `SimpleGraph.interedges` of $G$ and its complement $G^c$.
- `clusteringCost`, `optCost`, `exists_optClustering`, `optClustering`: total cost of a partition
  of $V$, existence of an optimal clustering, and attainment of the minimum cost.
- `lpSupport`, `IsClusterLPFeasible`, `lpSep`, `toClusterLP`, `lpObj`, `lpCost`,
  `lpObj_lpSep_eq_lpCost`: Cluster LP feasibility, pairwise separation variables, integral
  clustering embeddings, pairwise and cluster-variable objectives, and their exact equivalence.
-/

public section

namespace PaperLib.Optimization.CorrelationClustering

open Finset SimpleGraph

private lemma card_interedges_eq_sum {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (A B : Finset V) :
    #(H.interedges A B) = ∑ v ∈ A, #(H.neighborFinset v ∩ B) := by
  simp only [SimpleGraph.interedges_def, card_eq_sum_ones, sum_filter, sum_product]
  refine sum_congr rfl fun v _ ↦ ?_
  rw [← sum_filter]; congr 1; ext u; simp [and_comm]

/-! ### Self-loop-inclusive positive and negative degrees -/

section PosDeg

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Positive degree $d^+(v) = \deg_G(v) + 1$ of a vertex $v$ in a correlation clustering instance
$G$, accounting for the positive self-loop $vv$. -/
@[expose] def posDeg (v : V) : ℕ := G.degree v + 1

lemma posDeg_def (v : V) : posDeg G v = G.degree v + 1 := rfl

lemma one_le_posDeg (v : V) : 1 ≤ posDeg G v := Nat.le_add_left 1 (G.degree v)

lemma posDeg_pos (v : V) : 0 < posDeg G v := one_le_posDeg G v

end PosDeg

section NegDeg

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Relative negative degree $d^-(v, S)$ of a vertex $v$ into a finite subset $S \subseteq V$:
the number of vertices $u \in S$ distinct from $v$ and non-adjacent to $v$ in $G$. -/
@[expose] def negDegIn (v : V) (S : Finset V) : ℕ :=
  #(S.filter fun u ↦ u ≠ v ∧ ¬ G.Adj v u)

lemma negDegIn_def (v : V) (S : Finset V) :
    negDegIn G v S = #(S.filter fun u ↦ u ≠ v ∧ ¬ G.Adj v u) := rfl

@[simp] lemma negDegIn_empty (v : V) : negDegIn G v ∅ = 0 := by simp [negDegIn_def]

@[simp] lemma negDegIn_singleton_self (v : V) : negDegIn G v {v} = 0 := by simp [negDegIn_def]

lemma negDegIn_le_card (v : V) (S : Finset V) : negDegIn G v S ≤ #S := card_filter_le S _

lemma negDegIn_mono (v : V) {A B : Finset V} (hAB : A ⊆ B) :
    negDegIn G v A ≤ negDegIn G v B := card_le_card (filter_subset_filter _ hAB)

lemma negDegIn_union_of_disjoint (v : V) {A B : Finset V} (hAB : Disjoint A B) :
    negDegIn G v (A ∪ B) = negDegIn G v A + negDegIn G v B := by
  simp only [negDegIn_def, filter_union]
  exact card_union_of_disjoint (disjoint_filter_filter hAB)

end NegDeg

section FiniteDegrees

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Relative positive degree $d^+(v, S)$ of a vertex $v$ into a finite subset $S \subseteq V$,
counting positive neighbors of $v$ in $S$ together with the self-loop $vv$ when $v \in S$. -/
@[expose] def posDegIn (v : V) (S : Finset V) : ℕ :=
  #(G.neighborFinset v ∩ S) + if v ∈ S then 1 else 0

lemma posDegIn_def (v : V) (S : Finset V) :
    posDegIn G v S = #(G.neighborFinset v ∩ S) + if v ∈ S then 1 else 0 := rfl

/-- Characterization of `posDegIn` as the cardinality of `{u ∈ S | u = v ∨ G.Adj v u}`. -/
lemma posDegIn_eq_card_filter (v : V) (S : Finset V) :
    posDegIn G v S = #(S.filter fun u ↦ u = v ∨ G.Adj v u) := by
  rw [posDegIn_def]
  have hnotmem : v ∉ G.neighborFinset v ∩ S := by simp
  by_cases hv : v ∈ S
  · have hfilt : (S.filter fun u ↦ u = v ∨ G.Adj v u) = insert v (G.neighborFinset v ∩ S) := by
      ext u; simp only [mem_filter, mem_insert, mem_inter, mem_neighborFinset]
      exact ⟨fun ⟨huS, h⟩ ↦ h.imp id fun ha ↦ ⟨ha, huS⟩,
        fun h ↦ h.elim (fun hu ↦ hu.symm ▸ ⟨hv, Or.inl rfl⟩) fun ⟨ha, huS⟩ ↦ ⟨huS, Or.inr ha⟩⟩
    simp only [hv, ↓reduceIte, hfilt, card_insert_of_notMem hnotmem]
  · have hfilt : (S.filter fun u ↦ u = v ∨ G.Adj v u) = G.neighborFinset v ∩ S := by
      ext u; simp only [mem_filter, mem_inter, mem_neighborFinset]
      exact ⟨fun ⟨huS, h⟩ ↦ ⟨h.resolve_left (fun hu ↦ hv (hu ▸ huS)), huS⟩,
        fun ⟨ha, huS⟩ ↦ ⟨huS, Or.inr ha⟩⟩
    simp only [hv, ↓reduceIte, add_zero, hfilt]

/-- Relative positive and negative degrees of a vertex $v$ into $S$ partition $S$:
$d^+(v, S) + d^-(v, S) = |S|$. -/
@[simp]
lemma posDegIn_add_negDegIn_eq_card (v : V) (S : Finset V) :
    posDegIn G v S + negDegIn G v S = #S := by
  rw [posDegIn_eq_card_filter, negDegIn_def]
  rw [show (S.filter fun u ↦ u ≠ v ∧ ¬ G.Adj v u) = S.filter fun u ↦ ¬ (u = v ∨ G.Adj v u) from
    filter_congr fun _ _ ↦ not_or.symm]
  exact card_filter_add_card_filter_not _

@[simp] lemma posDegIn_univ (v : V) : posDegIn G v Finset.univ = posDeg G v := by
  simp [posDegIn_def, posDeg_def, card_neighborFinset_eq_degree]

@[simp] lemma posDegIn_empty (v : V) : posDegIn G v ∅ = 0 := by simp [posDegIn_def]

@[simp]
lemma posDegIn_singleton_self (v : V) : posDegIn G v {v} = 1 := by
  have hdisj : G.neighborFinset v ∩ {v} = ∅ := by
    ext u; simp only [mem_inter, mem_neighborFinset, mem_singleton, notMem_empty, iff_false,
      not_and]
    rintro hadj rfl; exact G.loopless.irrefl _ hadj
  simp [posDegIn_def, hdisj]

lemma posDegIn_mono (v : V) {A B : Finset V} (hAB : A ⊆ B) :
    posDegIn G v A ≤ posDegIn G v B := by
  rw [posDegIn_eq_card_filter, posDegIn_eq_card_filter]
  exact card_le_card (filter_subset_filter _ hAB)

lemma posDegIn_le_posDeg (v : V) (S : Finset V) : posDegIn G v S ≤ posDeg G v := by
  rw [← posDegIn_univ]; exact posDegIn_mono G v (subset_univ S)

lemma posDegIn_le_card (v : V) (S : Finset V) : posDegIn G v S ≤ #S := by
  rw [posDegIn_eq_card_filter]; exact card_filter_le S _

lemma one_le_posDegIn_of_mem {v : V} {S : Finset V} (hv : v ∈ S) : 1 ≤ posDegIn G v S := by
  simp only [posDegIn_def, hv, ↓reduceIte]; exact Nat.le_add_left 1 _

lemma posDegIn_union_of_disjoint (v : V) {A B : Finset V} (hAB : Disjoint A B) :
    posDegIn G v (A ∪ B) = posDegIn G v A + posDegIn G v B := by
  simp only [posDegIn_eq_card_filter, filter_union]
  exact card_union_of_disjoint (disjoint_filter_filter hAB)

lemma posDegIn_sdiff (v : V) {A B : Finset V} (hAB : A ⊆ B) :
    posDegIn G v (B \ A) = posDegIn G v B - posDegIn G v A := by
  have h := posDegIn_union_of_disjoint G v (disjoint_sdiff_self_right : Disjoint A (B \ A))
  rw [union_sdiff_of_subset hAB] at h; omega

end FiniteDegrees

/-! ### Cluster cost, clustering cost, and optimal clustering -/

section ClusterCost

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Cluster cost contribution $\mathrm{cost}(S) = \frac{1}{2}|E^+(S, V \setminus S)| + |E^-(S)|$
expressed via `SimpleGraph.interedges` of $G$ and its complement $G^c$. -/
@[expose] noncomputable def clusterCost (S : Finset V) : ℝ :=
  ((#(G.interedges S Sᶜ) : ℝ) + (#(Gᶜ.interedges S S) : ℝ)) / 2

lemma clusterCost_def (S : Finset V) :
    clusterCost G S = ((#(G.interedges S Sᶜ) : ℝ) + (#(Gᶜ.interedges S S) : ℝ)) / 2 := rfl

lemma clusterCost_nonneg (S : Finset V) : 0 ≤ clusterCost G S := by
  rw [clusterCost_def]; positivity

@[simp] lemma clusterCost_empty : clusterCost G ∅ = 0 := by simp [clusterCost_def]

@[simp]
lemma clusterCost_singleton (v : V) : clusterCost G {v} = (G.degree v : ℝ) / 2 := by
  have h1 : #(G.interedges {v} ({v} : Finset V)ᶜ) = G.degree v := by
    rw [card_interedges_eq_sum, sum_singleton]
    have hsub : G.neighborFinset v ⊆ ({v} : Finset V)ᶜ := fun u hu ↦ by
      simp only [mem_neighborFinset] at hu; simp [(G.ne_of_adj hu).symm]
    rw [inter_eq_left.mpr hsub, card_neighborFinset_eq_degree]
  have h2 : Gᶜ.interedges {v} {v} = ∅ := by
    ext ⟨a, b⟩; simp only [mk_mem_interedges_iff, mem_singleton, notMem_empty, iff_false, not_and]
    rintro rfl rfl hadj; exact Gᶜ.loopless.irrefl _ hadj
  simp [clusterCost_def, h1, h2]

lemma clusterCost_singleton_eq_posDeg (v : V) :
    clusterCost G {v} = ((posDeg G v : ℝ) - 1) / 2 := by
  rw [clusterCost_singleton, posDeg_def]; push_cast; ring

end ClusterCost

section ClusteringCost

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Total correlation clustering cost $\mathrm{cost}(\mathcal{C}) =
\sum_{S \in \mathcal{C}} \mathrm{cost}(S)$ of a partition
$\mathcal{C} \in \mathrm{Finpartition}(\mathrm{univ})$. -/
@[expose] noncomputable def clusteringCost (C : Finpartition (Finset.univ : Finset V)) : ℝ :=
  ∑ S ∈ C.parts, clusterCost G S

lemma clusteringCost_def (C : Finpartition (Finset.univ : Finset V)) :
    clusteringCost G C = ∑ S ∈ C.parts, clusterCost G S := rfl

lemma clusteringCost_nonneg (C : Finpartition (Finset.univ : Finset V)) :
    0 ≤ clusteringCost G C :=
  sum_nonneg fun S _ ↦ clusterCost_nonneg G S

/-- The singleton clustering `⊥` cuts every positive edge and contains no internal negative edges,
so its cost equals $|E^+(G)|$. -/
@[simp]
theorem clusteringCost_bot :
    clusteringCost G (⊥ : Finpartition (Finset.univ : Finset V)) = (#G.edgeFinset : ℝ) := by
  rw [clusteringCost_def, Finpartition.parts_bot, sum_map]
  simp only [Function.Embedding.coeFn_mk, clusterCost_singleton, ← sum_div]
  have hdeg : (∑ v : V, (G.degree v : ℝ)) = 2 * (#G.edgeFinset : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  rw [hdeg]; ring

/-- Optimal correlation clustering cost $\mathrm{cost}(\mathrm{OPT}) =
\inf_{\mathcal{C}} \mathrm{cost}(\mathcal{C})$. -/
@[expose] noncomputable def optCost : ℝ := sInf (Set.range (clusteringCost G))

lemma optCost_def : optCost G = sInf (Set.range (clusteringCost G)) := rfl

/-- The infimum `optCost G` is attained by some finite partition of `Finset.univ`. -/
theorem exists_optClustering :
    ∃ C : Finpartition (Finset.univ : Finset V), clusteringCost G C = optCost G := by
  rcases exists_min_image (univ : Finset (Finpartition (univ : Finset V))) (clusteringCost G)
      ⟨⊥, mem_univ _⟩ with ⟨C, _, hC⟩
  have hleast : IsLeast (Set.range (clusteringCost G)) (clusteringCost G C) :=
    ⟨⟨C, rfl⟩, by rintro _ ⟨C', rfl⟩; exact hC C' (mem_univ _)⟩
  exact ⟨C, hleast.csInf_eq.symm⟩

/-- An optimal clustering achieving `optCost G`. -/
@[expose] noncomputable def optClustering : Finpartition (Finset.univ : Finset V) :=
  (exists_optClustering G).choose

@[simp]
lemma clusteringCost_optClustering : clusteringCost G (optClustering G) = optCost G :=
  (exists_optClustering G).choose_spec

/-- Every clustering has cost at least `optCost G`. -/
lemma optCost_le (C : Finpartition (Finset.univ : Finset V)) :
    optCost G ≤ clusteringCost G C :=
  csInf_le (Set.finite_range _).bddBelow ⟨C, rfl⟩

lemma clusteringCost_optClustering_le (C : Finpartition (Finset.univ : Finset V)) :
    clusteringCost G (optClustering G) ≤ clusteringCost G C := by
  rw [clusteringCost_optClustering]; exact optCost_le G C

lemma optCost_nonneg : 0 ≤ optCost G := by
  rw [← clusteringCost_optClustering G]; exact clusteringCost_nonneg G (optClustering G)

/-- The optimal clustering cost is at most the number of positive edges (achieved by `⊥`). -/
lemma optCost_le_card_edgeFinset : optCost G ≤ (#G.edgeFinset : ℝ) := by
  rw [← clusteringCost_bot G]; exact optCost_le G ⊥

end ClusteringCost

/-! ### The Cluster LP -/

section ClusterLP

variable {V : Type*} [Fintype V]

/-- Support $\mathrm{supp}(z) = \{S \subseteq V \mid z_S \ne 0\}$ of a Cluster LP assignment $z$. -/
@[expose] noncomputable def lpSupport (z : Finset V → ℝ) : Finset (Finset V) := by
  classical exact Finset.univ.filter fun S ↦ z S ≠ 0

@[simp]
lemma mem_lpSupport_iff (z : Finset V → ℝ) (S : Finset V) :
    S ∈ lpSupport z ↔ z S ≠ 0 := by classical simp [lpSupport]

section ClusterLPDecidable

variable [DecidableEq V]

/-- Feasibility predicate for the Cluster LP: $z_\emptyset = 0$, $z_S \ge 0$ for all
$S \subseteq V$, and $\sum_{S \ni u} z_S = 1$ for every vertex $u \in V$. -/
@[expose] def IsClusterLPFeasible (z : Finset V → ℝ) : Prop :=
  z ∅ = 0 ∧ (∀ S : Finset V, 0 ≤ z S) ∧ (∀ u : V, ∑ S ∈ Finset.univ.filter (u ∈ ·), z S = 1)

lemma isClusterLPFeasible_iff (z : Finset V → ℝ) :
    IsClusterLPFeasible z ↔
      z ∅ = 0 ∧ (∀ S : Finset V, 0 ≤ z S) ∧
        (∀ u : V, ∑ S ∈ Finset.univ.filter (u ∈ ·), z S = 1) := Iff.rfl

lemma IsClusterLPFeasible.empty {z : Finset V → ℝ} (hz : IsClusterLPFeasible z) : z ∅ = 0 := hz.1

lemma IsClusterLPFeasible.nonneg {z : Finset V → ℝ} (hz : IsClusterLPFeasible z) (S : Finset V) :
    0 ≤ z S := hz.2.1 S

lemma IsClusterLPFeasible.sum_eq_one {z : Finset V → ℝ} (hz : IsClusterLPFeasible z) (u : V) :
    ∑ S ∈ Finset.univ.filter (u ∈ ·), z S = 1 := hz.2.2 u

/-- Pairwise separation variable $x_{uv} = 1 - \sum_{S \supseteq \{u, v\}} z_S$ induced by a
Cluster LP assignment $z$. -/
@[expose] def lpSep (z : Finset V → ℝ) (u v : V) : ℝ :=
  1 - ∑ S ∈ Finset.univ.filter (fun S ↦ u ∈ S ∧ v ∈ S), z S

lemma lpSep_def (z : Finset V → ℝ) (u v : V) :
    lpSep z u v = 1 - ∑ S ∈ Finset.univ.filter (fun S ↦ u ∈ S ∧ v ∈ S), z S := rfl

@[simp]
lemma one_sub_lpSep (z : Finset V → ℝ) (u v : V) :
    1 - lpSep z u v = ∑ S ∈ Finset.univ.filter (fun S ↦ u ∈ S ∧ v ∈ S), z S := by
  simp [lpSep_def]

lemma lpSep_symm (z : Finset V → ℝ) (u v : V) : lpSep z u v = lpSep z v u := by
  simp only [lpSep_def, sub_right_inj]
  exact sum_congr (by ext S; simp [and_comm]) fun _ _ ↦ rfl

lemma lpSep_self {z : Finset V → ℝ} (hz : IsClusterLPFeasible z) (u : V) : lpSep z u u = 0 := by
  rw [lpSep_def, show Finset.univ.filter (fun S : Finset V ↦ u ∈ S ∧ u ∈ S) =
    Finset.univ.filter (u ∈ ·) by ext S; simp, hz.sum_eq_one u, sub_self]

/-- For any Cluster LP feasible solution $z$, every pairwise separation variable $x_{uv}$ lies
in $[0, 1]$. -/
lemma lpSep_mem_Icc {z : Finset V → ℝ} (hz : IsClusterLPFeasible z) (u v : V) :
    0 ≤ lpSep z u v ∧ lpSep z u v ≤ 1 := by
  rw [lpSep_def]
  have hle : ∑ S ∈ Finset.univ.filter (fun S ↦ u ∈ S ∧ v ∈ S), z S ≤ 1 := by
    rw [← hz.sum_eq_one u]
    refine sum_le_sum_of_subset_of_nonneg (fun S hS ↦ ?_) fun S _ _ ↦ hz.nonneg S
    simp only [mem_filter, mem_univ, true_and] at hS ⊢; exact hS.1
  have hnn : 0 ≤ ∑ S ∈ Finset.univ.filter (fun S ↦ u ∈ S ∧ v ∈ S), z S :=
    sum_nonneg fun S _ ↦ hz.nonneg S
  exact ⟨by linarith, by linarith⟩

/-- For a Cluster LP feasible solution $z$, $x_{uv} = \sum_{S : u \in S, v \notin S} z_S$. -/
lemma lpSep_eq_sum_filter_notMem {z : Finset V → ℝ} (hz : IsClusterLPFeasible z) (u v : V) :
    lpSep z u v = ∑ S ∈ Finset.univ.filter (fun S ↦ u ∈ S ∧ v ∉ S), z S := by
  have hunion : Finset.univ.filter (u ∈ ·) =
      Finset.univ.filter (fun S : Finset V ↦ u ∈ S ∧ v ∈ S) ∪
        Finset.univ.filter (fun S : Finset V ↦ u ∈ S ∧ v ∉ S) := by
    ext S; simp only [mem_filter, mem_univ, true_and, mem_union]; tauto
  have hdisj : Disjoint (Finset.univ.filter (fun S : Finset V ↦ u ∈ S ∧ v ∈ S))
      (Finset.univ.filter (fun S : Finset V ↦ u ∈ S ∧ v ∉ S)) :=
    disjoint_filter.mpr fun _ _ h1 h2 ↦ h2.2 h1.2
  rw [lpSep_def, ← hz.sum_eq_one u, hunion, sum_union hdisj]; ring

/-- Indicator Cluster LP assignment $z_S = \mathbf{1}_{S \in \mathcal{C}}$ associated to a
clustering $\mathcal{C} \in \mathrm{Finpartition}(\mathrm{univ})$. -/
@[expose] def toClusterLP (C : Finpartition (Finset.univ : Finset V)) : Finset V → ℝ :=
  fun S ↦ if S ∈ C.parts then 1 else 0

lemma toClusterLP_def (C : Finpartition (Finset.univ : Finset V)) (S : Finset V) :
    toClusterLP C S = if S ∈ C.parts then 1 else 0 := rfl

@[simp] lemma lpSupport_toClusterLP (C : Finpartition (Finset.univ : Finset V)) :
    lpSupport (toClusterLP C) = C.parts := by ext S; simp [toClusterLP_def]

/-- Every finite partition of `Finset.univ` induces a feasible Cluster LP solution. -/
theorem isClusterLPFeasible_toClusterLP (C : Finpartition (Finset.univ : Finset V)) :
    IsClusterLPFeasible (toClusterLP C) := by
  refine ⟨by simp [toClusterLP_def],
    fun S ↦ by simp only [toClusterLP_def]; split_ifs <;> linarith, fun u ↦ ?_⟩
  have hfilt : (Finset.univ.filter (u ∈ ·)).filter (· ∈ C.parts) = {C.part u} := by
    ext S; simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun ⟨huS, hS⟩ ↦ (C.part_eq_of_mem hS huS).symm,
      fun h ↦ h ▸ ⟨C.mem_part (mem_univ u), C.part_mem.mpr (mem_univ u)⟩⟩
  simp_rw [toClusterLP_def]; rw [← sum_filter, hfilt, sum_singleton]

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Pairwise objective $\mathrm{obj}(x) = \sum_{uv \in E^+} x_{uv} +
\sum_{uv \in E^-} (1 - x_{uv})$ of the Cluster LP, written as half the ordered-pair sum. -/
@[expose] noncomputable def lpObj (x : V → V → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∑ u : V, ∑ v ∈ G.neighborFinset u, x u v +
    ∑ u : V, ∑ v ∈ Gᶜ.neighborFinset u, (1 - x u v))

lemma lpObj_def (x : V → V → ℝ) :
    lpObj G x = (1 / 2 : ℝ) * (∑ u : V, ∑ v ∈ G.neighborFinset u, x u v +
      ∑ u : V, ∑ v ∈ Gᶜ.neighborFinset u, (1 - x u v)) := rfl

/-- Cluster-variable objective $\mathrm{cost}(z) = \sum_{S \subseteq V} \mathrm{cost}(S) z_S$
of the Cluster LP. -/
@[expose] noncomputable def lpCost (z : Finset V → ℝ) : ℝ := ∑ S : Finset V, clusterCost G S * z S

lemma lpCost_def (z : Finset V → ℝ) : lpCost G z = ∑ S : Finset V, clusterCost G S * z S := rfl

lemma lpCost_nonneg {z : Finset V → ℝ} (hz : ∀ S : Finset V, 0 ≤ z S) : 0 ≤ lpCost G z :=
  sum_nonneg fun S _ ↦ mul_nonneg (clusterCost_nonneg G S) (hz S)

private lemma sum_neighbor_lp_swap (H : SimpleGraph V) [DecidableRel H.Adj]
    (z : Finset V → ℝ) (T : Finset V → Finset V) :
    ∑ u : V, ∑ v ∈ H.neighborFinset u, ∑ S ∈ Finset.univ.filter (fun S ↦ u ∈ S ∧ v ∈ T S), z S =
      ∑ S : Finset V, (#(H.interedges S (T S)) : ℝ) * z S := by
  have h1 : ∀ u : V,
      ∑ v ∈ H.neighborFinset u, ∑ S ∈ Finset.univ.filter (fun S ↦ u ∈ S ∧ v ∈ T S), z S =
        ∑ S : Finset V, if u ∈ S then (#(H.neighborFinset u ∩ T S) : ℝ) * z S else 0 := by
    intro u; simp_rw [sum_filter]; rw [sum_comm]
    refine sum_congr rfl fun S _ ↦ ?_
    by_cases hu : u ∈ S
    · simp only [hu, true_and, ↓reduceIte]
      rw [← sum_filter, show (H.neighborFinset u).filter (· ∈ T S) = H.neighborFinset u ∩ T S by
        ext v; simp, sum_const, nsmul_eq_mul]
    · simp [hu]
  simp_rw [h1]; rw [sum_comm]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [← sum_filter, filter_univ_mem, ← sum_mul, card_interedges_eq_sum H S (T S)]
  push_cast; rfl

/-- Equivalence of the pairwise Cluster LP objective and the cluster-variable objective for any
feasible Cluster LP solution $z$. -/
theorem lpObj_lpSep_eq_lpCost {z : Finset V → ℝ} (hz : IsClusterLPFeasible z) :
    lpObj G (lpSep z) = lpCost G z := by
  have hpos : ∑ u : V, ∑ v ∈ G.neighborFinset u, lpSep z u v =
      ∑ S : Finset V, (#(G.interedges S Sᶜ) : ℝ) * z S := by
    have hrew : ∀ u v : V, lpSep z u v =
        ∑ S ∈ Finset.univ.filter (fun S ↦ u ∈ S ∧ v ∈ Sᶜ), z S := fun u v ↦ by
      rw [lpSep_eq_sum_filter_notMem hz u v]; exact sum_congr (by ext S; simp) fun _ _ ↦ rfl
    simp_rw [hrew]; exact sum_neighbor_lp_swap G z (·ᶜ)
  have hneg : ∑ u : V, ∑ v ∈ Gᶜ.neighborFinset u, (1 - lpSep z u v) =
      ∑ S : Finset V, (#(Gᶜ.interedges S S) : ℝ) * z S := by
    simp_rw [one_sub_lpSep]; exact sum_neighbor_lp_swap Gᶜ z id
  rw [lpObj_def, hpos, hneg, lpCost_def, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun S _ ↦ by rw [clusterCost_def]; ring

@[simp]
theorem lpCost_toClusterLP (C : Finpartition (Finset.univ : Finset V)) :
    lpCost G (toClusterLP C) = clusteringCost G C := by
  simp only [lpCost_def, toClusterLP_def, mul_ite, mul_one, mul_zero, ← sum_filter,
    filter_univ_mem, clusteringCost_def]

lemma optCost_le_lpCost_toClusterLP (C : Finpartition (Finset.univ : Finset V)) :
    optCost G ≤ lpCost G (toClusterLP C) := by
  rw [lpCost_toClusterLP]; exact optCost_le G C

end ClusterLPDecidable

end ClusterLP

/-! ### Cluster-LP triple-join variables -/

section LPTriJoin

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Cluster-LP triple-join probability $y_{uvw} = \sum_{S \supseteq \{u, v, w\}} z_S$. -/
@[expose] def lpTriJoin (z : Finset V → ℝ) (u v w : V) : ℝ :=
  ∑ S ∈ Finset.univ.filter (fun S ↦ u ∈ S ∧ v ∈ S ∧ w ∈ S), z S

lemma lpTriJoin_def (z : Finset V → ℝ) (u v w : V) :
    lpTriJoin z u v w = ∑ S ∈ Finset.univ.filter (fun S ↦ u ∈ S ∧ v ∈ S ∧ w ∈ S), z S := rfl

lemma lpTriJoin_le_one_sub {z : Finset V → ℝ} (hz : IsClusterLPFeasible z) (u v w : V) :
    lpTriJoin z u v w ≤ 1 - lpSep z u v := by
  rw [lpTriJoin, one_sub_lpSep]
  exact sum_le_sum_of_subset_of_nonneg (fun S hS ↦ by
    simp only [mem_filter, mem_univ, true_and] at hS ⊢; exact ⟨hS.1, hS.2.1⟩)
    fun S _ _ ↦ hz.nonneg S

lemma lpTriJoin_rot (z : Finset V → ℝ) (u v w : V) : lpTriJoin z u v w = lpTriJoin z v w u :=
  sum_congr (by ext S; simp only [mem_filter, mem_univ, true_and]; tauto) fun _ _ ↦ rfl

lemma lpTriJoin_swap23 (z : Finset V → ℝ) (u v w : V) : lpTriJoin z u v w = lpTriJoin z u w v :=
  sum_congr (by ext S; simp only [mem_filter, mem_univ, true_and]; tauto) fun _ _ ↦ rfl

lemma one_sub_lpSep_sub_le_lpTriJoin {z : Finset V → ℝ} (hz : IsClusterLPFeasible z) (u v w : V) :
    1 - lpSep z u v - lpSep z u w ≤ lpTriJoin z u v w := by
  rw [sub_eq_add_neg, one_sub_lpSep, lpSep_eq_sum_filter_notMem hz u w, lpTriJoin]
  have h1 : ∑ S ∈ Finset.univ.filter (fun S : Finset V ↦ u ∈ S ∧ v ∈ S), z S =
      ∑ S ∈ Finset.univ.filter (fun S : Finset V ↦ u ∈ S ∧ v ∈ S ∧ w ∈ S), z S +
      ∑ S ∈ Finset.univ.filter (fun S : Finset V ↦ u ∈ S ∧ v ∈ S ∧ w ∉ S), z S := by
    rw [← sum_filter_add_sum_filter_not _ (w ∈ ·)]
    congr 1 <;> exact sum_congr (by ext S; simp only [mem_filter, mem_univ, true_and]; tauto)
      fun _ _ ↦ rfl
  have h2 : ∑ S ∈ Finset.univ.filter (fun S : Finset V ↦ u ∈ S ∧ v ∈ S ∧ w ∉ S), z S ≤
      ∑ S ∈ Finset.univ.filter (fun S : Finset V ↦ u ∈ S ∧ w ∉ S), z S :=
    sum_le_sum_of_subset_of_nonneg (fun S hS ↦ by
      simp only [mem_filter, mem_univ, true_and] at hS ⊢; exact ⟨hS.1, hS.2.2⟩)
      fun S _ _ ↦ hz.nonneg S
  linarith

end LPTriJoin

/-! ### Hybrid rounding 1.485-approximation analysis -/

section HybridRoundingAnalysis

private abbrev I01 : Set ℝ := Set.Icc (0 : ℝ) 1

private def evalPoly3 (terms : List (ℕ × ℕ × ℕ × ℤ)) (t₁ t₂ t₃ : ℝ) : ℝ :=
  (terms.map fun ⟨p, q, r, c⟩ ↦ (c : ℝ) * t₁ ^ p * t₂ ^ q * t₃ ^ r).sum

private def bernCoeff3 (d₁ d₂ d₃ : ℕ) (terms : List (ℕ × ℕ × ℕ × ℤ)) (i j k : ℕ) : ℤ :=
  (terms.map fun ⟨p, q, r, c⟩ ↦
    if p ≤ i ∧ q ≤ j ∧ r ≤ k then
      c * ((Nat.choose (d₁ - p) (i - p) * Nat.choose (d₂ - q) (j - q) *
        Nat.choose (d₃ - r) (k - r) : ℕ) : ℤ)
    else 0).sum

private def checkBern3 (d₁ d₂ d₃ : ℕ) (terms : List (ℕ × ℕ × ℕ × ℤ)) : Bool :=
  (terms.all fun ⟨p, q, r, _⟩ ↦ decide (p ≤ d₁ ∧ q ≤ d₂ ∧ r ≤ d₃)) &&
  (List.range (d₁ + 1)).all fun i ↦ (List.range (d₂ + 1)).all fun j ↦
    (List.range (d₃ + 1)).all fun k ↦ decide (bernCoeff3 d₁ d₂ d₃ terms i j k ≤ 0)

private lemma pow_eq_bernstein_sum {d p : ℕ} (hp : p ≤ d) (t : ℝ) :
    t ^ p = ∑ i ∈ range (d + 1),
      (if p ≤ i then (Nat.choose (d - p) (i - p) : ℝ) else 0) * t ^ i * (1 - t) ^ (d - i) := by
  have h1 : t ^ p = t ^ p * (t + (1 - t)) ^ (d - p) := by rw [add_sub_cancel, one_pow, mul_one]
  rw [h1, add_pow, mul_sum]; symm
  rw [← sum_filter_add_sum_filter_not (range (d + 1)) (p ≤ ·)]
  have hzero : ∑ i ∈ (range (d + 1)).filter (fun i ↦ ¬ p ≤ i),
      (if p ≤ i then (Nat.choose (d - p) (i - p) : ℝ) else 0) * t ^ i * (1 - t) ^ (d - i) = 0 :=
    sum_eq_zero fun i hi ↦ by simp [(mem_filter.mp hi).2]
  rw [hzero, add_zero]
  refine sum_nbij (fun i ↦ i - p) ?_ ?_ ?_ ?_
  · intro i hi; rcases mem_filter.mp hi with ⟨hir, hpi⟩; rw [mem_range] at hir ⊢; omega
  · intro i hi j hj hij; dsimp only at hij
    have hpi := (mem_filter.mp hi).2; have hpj := (mem_filter.mp hj).2; omega
  · intro m hm; rw [mem_coe, mem_range] at hm
    refine ⟨m + p, mem_coe.mpr (mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩), ?_⟩
    dsimp only; omega
  · intro i hi; rcases mem_filter.mp hi with ⟨hir, hpi⟩; rw [mem_range] at hir
    have hsub : d - p - (i - p) = d - i := by omega
    have hpow : t ^ p * t ^ (i - p) = t ^ i := by rw [← pow_add]; congr 1; omega
    simp only [hpi, ↓reduceIte, hsub]
    calc (Nat.choose (d - p) (i - p) : ℝ) * t ^ i * (1 - t) ^ (d - i)
        = t ^ p * (t ^ (i - p) * (1 - t) ^ (d - i) * (Nat.choose (d - p) (i - p) : ℝ)) := by
          rw [← hpow]; ring

private lemma evalPoly3_eq_bernstein {d₁ d₂ d₃ : ℕ} (terms : List (ℕ × ℕ × ℕ × ℤ))
    (hdeg : ∀ x ∈ terms, x.1 ≤ d₁ ∧ x.2.1 ≤ d₂ ∧ x.2.2.1 ≤ d₃) (t₁ t₂ t₃ : ℝ) :
    evalPoly3 terms t₁ t₂ t₃ =
      ∑ i ∈ range (d₁ + 1), ∑ j ∈ range (d₂ + 1), ∑ k ∈ range (d₃ + 1),
        (bernCoeff3 d₁ d₂ d₃ terms i j k : ℝ) * (t₁ ^ i * (1 - t₁) ^ (d₁ - i)) *
          (t₂ ^ j * (1 - t₂) ^ (d₂ - j)) * (t₃ ^ k * (1 - t₃) ^ (d₃ - k)) := by
  induction terms with
  | nil => simp [evalPoly3, bernCoeff3]
  | cons hd tl ih =>
    rcases hd with ⟨p, q, r, c⟩
    have hhd := hdeg (p, q, r, c) List.mem_cons_self
    have htl : ∀ x ∈ tl, x.1 ≤ d₁ ∧ x.2.1 ≤ d₂ ∧ x.2.2.1 ≤ d₃ :=
      fun x hx ↦ hdeg x (List.mem_cons_of_mem _ hx)
    simp only [evalPoly3, bernCoeff3, List.map_cons, List.sum_cons, Int.cast_add] at ih ⊢
    rw [ih htl]
    have hsingle : (c : ℝ) * t₁ ^ p * t₂ ^ q * t₃ ^ r =
        ∑ i ∈ range (d₁ + 1), ∑ j ∈ range (d₂ + 1), ∑ k ∈ range (d₃ + 1),
          ((if p ≤ i ∧ q ≤ j ∧ r ≤ k then
              c * ((Nat.choose (d₁ - p) (i - p) * Nat.choose (d₂ - q) (j - q) *
                Nat.choose (d₃ - r) (k - r) : ℕ) : ℤ)
            else 0 : ℤ) : ℝ) * (t₁ ^ i * (1 - t₁) ^ (d₁ - i)) *
            (t₂ ^ j * (1 - t₂) ^ (d₂ - j)) * (t₃ ^ k * (1 - t₃) ^ (d₃ - k)) := by
      rw [pow_eq_bernstein_sum hhd.1 t₁, mul_sum, sum_mul, sum_mul]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [pow_eq_bernstein_sum hhd.2.1 t₂, mul_sum, sum_mul]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [pow_eq_bernstein_sum hhd.2.2 t₃, mul_sum]
      refine sum_congr rfl fun k _ ↦ ?_
      by_cases h1 : p ≤ i <;> by_cases h2 : q ≤ j <;> by_cases h3 : r ≤ k
      · simp [h1, h2, h3]; ring
      · simp [h1, h2, h3]
      · simp [h1, h2, h3]
      · simp [h1, h2, h3]
      · simp [h1, h2, h3]
      · simp [h1, h2, h3]
      · simp [h1, h2, h3]
      · simp [h1, h2, h3]
    rw [hsingle]; simp_rw [add_mul, sum_add_distrib]

private lemma bernBox (d₁ d₂ d₃ : ℕ) (terms : List (ℕ × ℕ × ℕ × ℤ))
    (hcheck : checkBern3 d₁ d₂ d₃ terms = true) (f : ℝ → ℝ → ℝ → ℝ)
    (D : ℝ) (b₁ b₂ b₃ : ℝ × ℝ) (x₁ x₂ x₃ : ℝ)
    (hpos : 0 < D ∧ 0 < b₁.2 ∧ 0 < b₂.2 ∧ 0 < b₃.2)
    (hmem : (b₁.1 ≤ x₁ ∧ x₁ ≤ b₁.1 + b₁.2) ∧ (b₂.1 ≤ x₂ ∧ x₂ ≤ b₂.1 + b₂.2) ∧
      (b₃.1 ≤ x₃ ∧ x₃ ≤ b₃.1 + b₃.2))
    (heq : ∀ t₁ t₂ t₃ : ℝ,
      D * f (b₁.1 + b₁.2 * t₁) (b₂.1 + b₂.2 * t₂) (b₃.1 + b₃.2 * t₃) =
        evalPoly3 terms t₁ t₂ t₃) :
    f x₁ x₂ x₃ ≤ 0 := by
  have hsc : ∀ {a w x : ℝ}, 0 < w → a ≤ x ∧ x ≤ a + w →
      (x - a) / w ∈ I01 ∧ a + w * ((x - a) / w) = x := fun hw hx ↦
    ⟨⟨div_nonneg (sub_nonneg.mpr hx.1) hw.le, (div_le_one hw).mpr (by linarith [hx.2])⟩,
      by field_simp [hw.ne']; ring⟩
  obtain ⟨ht₁, he₁⟩ := hsc hpos.2.1 hmem.1
  obtain ⟨ht₂, he₂⟩ := hsc hpos.2.2.1 hmem.2.1
  obtain ⟨ht₃, he₃⟩ := hsc hpos.2.2.2 hmem.2.2
  simp only [checkBern3, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.mem_range] at hcheck
  have hev : evalPoly3 terms ((x₁ - b₁.1) / b₁.2)
      ((x₂ - b₂.1) / b₂.2) ((x₃ - b₃.1) / b₃.2) ≤ 0 := by
    rw [evalPoly3_eq_bernstein terms hcheck.1]
    refine sum_nonpos fun i hi ↦ sum_nonpos fun j hj ↦ sum_nonpos fun k hk ↦ ?_
    have hc : (bernCoeff3 d₁ d₂ d₃ terms i j k : ℝ) ≤ 0 := by
      exact_mod_cast hcheck.2 i (mem_range.mp hi) j (mem_range.mp hj) k (mem_range.mp hk)
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hc
        (mul_nonneg (pow_nonneg ht₁.1 i) (pow_nonneg (sub_nonneg.mpr ht₁.2) _)))
      (mul_nonneg (pow_nonneg ht₂.1 j) (pow_nonneg (sub_nonneg.mpr ht₂.2) _)))
      (mul_nonneg (pow_nonneg ht₃.1 k) (pow_nonneg (sub_nonneg.mpr ht₃.2) _))
  have hmul := heq ((x₁ - b₁.1) / b₁.2) ((x₂ - b₂.1) / b₂.2) ((x₃ - b₃.1) / b₃.2)
  rw [he₁, he₂, he₃] at hmul; nlinarith [hpos.1]

/-- Per-edge pivot charging budget $\frac{594 x^2}{103(1 + x)}$ on positive edges. -/
@[expose] noncomputable def pivotPosBudget (x : ℝ) : ℝ := (594 / 103) * x ^ 2 / (1 + x)

lemma pivotPosBudget_def (x : ℝ) : pivotPosBudget x = (594 / 103) * x ^ 2 / (1 + x) := rfl

/-- Per-edge pivot charging budget $\frac{297(1 - x)(1 + 2x)}{103(1 + x)}$ on negative pairs. -/
@[expose] noncomputable def pivotNegBudget (x : ℝ) : ℝ :=
  (297 / 103) * (1 - x) * (1 + 2 * x) / (1 + x)

lemma pivotNegBudget_def (x : ℝ) :
    pivotNegBudget x = (297 / 103) * (1 - x) * (1 + 2 * x) / (1 + x) := rfl

private noncomputable def polyPosBudget (x : ℝ) : ℝ := (64 / 25) * x ^ 2 * (2 - x)

private noncomputable def polyNegBudget (x : ℝ) : ℝ := (18 / 25) * (1 - x) * (4 + 3 * x - x ^ 2)

private lemma polyPosBudget_le_pivotPosBudget {x : ℝ} (hx : 0 ≤ x) :
    polyPosBudget x ≤ pivotPosBudget x := by
  rw [polyPosBudget, pivotPosBudget, le_div_iff₀ (by linarith)]
  nlinarith [sq_nonneg (x - 1 / 2), sq_nonneg x]

private lemma polyNegBudget_le_pivotNegBudget {x : ℝ} (hx : x ∈ I01) :
    polyNegBudget x ≤ pivotNegBudget x := by
  rw [polyNegBudget, pivotNegBudget, le_div_iff₀ (by linarith [hx.1])]
  nlinarith [mul_nonneg hx.1 (sq_nonneg (1 - x)), sub_nonneg.mpr hx.2]

private lemma two_mul_one_sub_sq_le_pivotNegBudget {x : ℝ} (hx : x ∈ I01) :
    2 * (1 - x ^ 2) ≤ pivotNegBudget x := by
  rw [pivotNegBudget, le_div_iff₀ (by linarith [hx.1])]
  have hq : 2 * (1 + x) ^ 2 ≤ (297 / 103 : ℝ) * (1 + 2 * x) := by nlinarith [hx.1, hx.2]
  have hm := mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr hx.2); linarith

private lemma self_le_pivotPosBudget {x : ℝ} (hx : 2 / 5 ≤ x) : x ≤ pivotPosBudget x := by
  rw [pivotPosBudget, le_div_iff₀ (by linarith)]; nlinarith

private lemma three_sq_le_pivotPosBudget {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 2 / 5) :
    3 * x ^ 2 ≤ pivotPosBudget x := by
  rw [pivotPosBudget, le_div_iff₀ (by linarith)]; nlinarith [sq_nonneg x]

private inductive EdgeReg | L | M | H | N

private noncomputable def regProb : EdgeReg → ℝ → ℝ
  | .L, _ => 1 | .M, x => 1 - x | .H, x => 1 - x | .N, x => 1 - x ^ 2

private noncomputable def regWt : EdgeReg → ℝ → ℝ
  | .L, x => (15 / 8) * x | .M, _ => 3 / 4 | .H, _ => 3 / 4 | .N, _ => 0

private noncomputable def regBud : EdgeReg → ℝ → ℝ
  | .N, x => polyNegBudget x | _, x => polyPosBudget x

private noncomputable def regJoint : EdgeReg → EdgeReg → ℝ → ℝ → ℝ → ℝ
  | .M, .M, _, _, y => y | r₁, r₂, x₁, x₂, _ => regProb r₁ x₁ * regProb r₂ x₂

private noncomputable def regTriTerm (r₁ r₂ r₃ : EdgeReg) (x₁ x₂ x₃ y : ℝ) : ℝ :=
  let p₁ := regProb r₁ x₁; let p₂ := regProb r₂ x₂; let q := regJoint r₁ r₂ x₁ x₂ y
  (match r₃ with | .N => q | _ => p₁ + p₂ - 2 * q) - (p₁ + p₂ - q) * regBud r₃ x₃ +
    2 * regWt r₁ x₁ * regWt r₂ x₂ * (y - (1 - x₁) * (1 - x₂))

private noncomputable def regTriPoly (r₁ r₂ r₃ : EdgeReg) (x₁ x₂ x₃ y : ℝ) : ℝ :=
  regTriTerm r₁ r₂ r₃ x₁ x₂ x₃ y + regTriTerm r₃ r₁ r₂ x₃ x₁ x₂ y +
    regTriTerm r₂ r₃ r₁ x₂ x₃ x₁ y

private noncomputable def regTermYCoeff (r₁ r₂ r₃ : EdgeReg) (x₁ x₂ x₃ : ℝ) : ℝ :=
  (match r₁, r₂ with
    | .M, .M => match r₃ with | .N => 1 + polyNegBudget x₃ | _ => -2 + polyPosBudget x₃
    | _, _ => 0) + 2 * regWt r₁ x₁ * regWt r₂ x₂

private noncomputable def regYCoeff (r₁ r₂ r₃ : EdgeReg) (x₁ x₂ x₃ : ℝ) : ℝ :=
  regTermYCoeff r₁ r₂ r₃ x₁ x₂ x₃ + regTermYCoeff r₃ r₁ r₂ x₃ x₁ x₂ +
    regTermYCoeff r₂ r₃ r₁ x₂ x₃ x₁

private lemma regTriTerm_sub_y (r₁ r₂ r₃ : EdgeReg) (x₁ x₂ x₃ y y' : ℝ) :
    regTriTerm r₁ r₂ r₃ x₁ x₂ x₃ y - regTriTerm r₁ r₂ r₃ x₁ x₂ x₃ y' =
      regTermYCoeff r₁ r₂ r₃ x₁ x₂ x₃ * (y - y') := by
  cases r₁ <;> cases r₂ <;> cases r₃ <;> simp only [regTriTerm, regTermYCoeff, regJoint, regBud] <;>
    ring

private lemma regTriPoly_sub_y (r₁ r₂ r₃ : EdgeReg) (x₁ x₂ x₃ y y' : ℝ) :
    regTriPoly r₁ r₂ r₃ x₁ x₂ x₃ y - regTriPoly r₁ r₂ r₃ x₁ x₂ x₃ y' =
      regYCoeff r₁ r₂ r₃ x₁ x₂ x₃ * (y - y') := by
  unfold regTriPoly regYCoeff
  rw [show ∀ a b c a' b' c' : ℝ, (a + b + c) - (a' + b' + c') = (a - a') + (b - b') + (c - c')
    by intros; ring, regTriTerm_sub_y, regTriTerm_sub_y, regTriTerm_sub_y]; ring

/-- Marginal inclusion probability in one step of Pivot-Based Rounding. -/
@[expose] noncomputable def pivotProb (s : Bool) (x : ℝ) : ℝ := by
  classical exact if s then (if x ≤ 2 / 5 then 1 else 1 - x) else 1 - x ^ 2

/-- Nonnegative variance-charging weight used in the quadratic factor $Q_u \ge 0$. -/
@[expose] noncomputable def pivotVarWt (s : Bool) (x : ℝ) : ℝ := by
  classical exact if s then (if x ≤ 2 / 5 then (15 / 8) * x else 3 / 4) else 0

/-- Signed per-pair pivot charging budget (`pivotPosBudget` for positive, `pivotNegBudget` for
negative pairs). -/
@[expose] noncomputable def pivotPairBudget (s : Bool) (x : ℝ) : ℝ :=
  if s then pivotPosBudget x else pivotNegBudget x

private noncomputable def polyPairBudget (s : Bool) (x : ℝ) : ℝ :=
  if s then polyPosBudget x else polyNegBudget x

/-- Joint inclusion probability of two vertices $v, w$ in one step of Pivot-Based Rounding,
correlated on mid-range positive neighbors and independent otherwise. -/
@[expose] noncomputable def pivotJointProb (s₁ s₂ : Bool) (x₁ x₂ y : ℝ) : ℝ := by
  classical
  exact if (s₁ ∧ 2 / 5 < x₁ ∧ x₁ ≤ 57 / 100) ∧ (s₂ ∧ 2 / 5 < x₂ ∧ x₂ ≤ 57 / 100) then y
    else pivotProb s₁ x₁ * pivotProb s₂ x₂

/-- Oriented triangle charging contribution of pivot $u$ on triangle $(u, v, w)$ including the
cross-covariance term from $Q_u \ge 0$. -/
@[expose] noncomputable def pivotTriTerm (bud : Bool → ℝ → ℝ)
    (s₁ s₂ s₃ : Bool) (x₁ x₂ x₃ y : ℝ) : ℝ :=
  let p₁ := pivotProb s₁ x₁; let p₂ := pivotProb s₂ x₂; let q := pivotJointProb s₁ s₂ x₁ x₂ y
  (if s₃ then p₁ + p₂ - 2 * q else q) - (p₁ + p₂ - q) * bud s₃ x₃ +
    2 * pivotVarWt s₁ x₁ * pivotVarWt s₂ x₂ * (y - (1 - x₁) * (1 - x₂))

/-- Cyclic sum of `pivotTriTerm` over all three choices of pivot in a triangle. -/
@[expose] noncomputable def triSum (bud : Bool → ℝ → ℝ)
    (s₁ s₂ s₃ : Bool) (x₁ x₂ x₃ y : ℝ) : ℝ :=
  pivotTriTerm bud s₁ s₂ s₃ x₁ x₂ x₃ y + pivotTriTerm bud s₃ s₁ s₂ x₃ x₁ x₂ y +
    pivotTriTerm bud s₂ s₃ s₁ x₂ x₃ x₁ y

lemma pivotProb_true_of_le {x : ℝ} (hx : x ≤ 2 / 5) : pivotProb true x = 1 := by
  classical simp [pivotProb, hx]

lemma pivotProb_true_of_gt {x : ℝ} (hx : 2 / 5 < x) : pivotProb true x = 1 - x := by
  classical simp [pivotProb, not_le.mpr hx]

lemma pivotProb_false (x : ℝ) : pivotProb false x = 1 - x ^ 2 := by
  classical simp [pivotProb]

lemma pivotPairBudget_true (x : ℝ) : pivotPairBudget true x = pivotPosBudget x := rfl

lemma pivotPairBudget_false (x : ℝ) : pivotPairBudget false x = pivotNegBudget x := rfl

lemma pivotJointProb_of_mid {s₁ s₂ : Bool} {x₁ x₂ y : ℝ}
    (h₁ : s₁ = true ∧ 2 / 5 < x₁ ∧ x₁ ≤ 57 / 100)
    (h₂ : s₂ = true ∧ 2 / 5 < x₂ ∧ x₂ ≤ 57 / 100) :
    pivotJointProb s₁ s₂ x₁ x₂ y = y := by
  classical simp [pivotJointProb, h₁, h₂]

lemma pivotJointProb_of_not_mid_left {s₁ s₂ : Bool} {x₁ x₂ y : ℝ}
    (h₁ : ¬ (s₁ = true ∧ 2 / 5 < x₁ ∧ x₁ ≤ 57 / 100)) :
    pivotJointProb s₁ s₂ x₁ x₂ y = pivotProb s₁ x₁ * pivotProb s₂ x₂ := by
  classical simp [pivotJointProb, h₁]

lemma pivotJointProb_of_not_mid_right {s₁ s₂ : Bool} {x₁ x₂ y : ℝ}
    (h₂ : ¬ (s₂ = true ∧ 2 / 5 < x₂ ∧ x₂ ≤ 57 / 100)) :
    pivotJointProb s₁ s₂ x₁ x₂ y = pivotProb s₁ x₁ * pivotProb s₂ x₂ := by
  classical simp [pivotJointProb, h₂]

lemma pivotTriTerm_def (bud : Bool → ℝ → ℝ) (s₁ s₂ s₃ : Bool) (x₁ x₂ x₃ y : ℝ) :
    pivotTriTerm bud s₁ s₂ s₃ x₁ x₂ x₃ y =
      (if s₃ then pivotProb s₁ x₁ + pivotProb s₂ x₂ - 2 * pivotJointProb s₁ s₂ x₁ x₂ y
        else pivotJointProb s₁ s₂ x₁ x₂ y) -
      (pivotProb s₁ x₁ + pivotProb s₂ x₂ - pivotJointProb s₁ s₂ x₁ x₂ y) * bud s₃ x₃ +
      2 * pivotVarWt s₁ x₁ * pivotVarWt s₂ x₂ * (y - (1 - x₁) * (1 - x₂)) := rfl

lemma triSum_def (bud : Bool → ℝ → ℝ) (s₁ s₂ s₃ : Bool) (x₁ x₂ x₃ y : ℝ) :
    triSum bud s₁ s₂ s₃ x₁ x₂ x₃ y =
      pivotTriTerm bud s₁ s₂ s₃ x₁ x₂ x₃ y + pivotTriTerm bud s₃ s₁ s₂ x₃ x₁ x₂ y +
      pivotTriTerm bud s₂ s₃ s₁ x₂ x₃ x₁ y := rfl

private lemma pivotProb_mem_I01 (s : Bool) {x : ℝ} (hx : x ∈ I01) : pivotProb s x ∈ I01 := by
  classical cases s <;> simp only [pivotProb, Bool.false_eq_true, ↓reduceIte]
  · exact ⟨by nlinarith [hx.1, hx.2], by nlinarith [hx.1, hx.2]⟩
  · split_ifs <;> exact ⟨by linarith [hx.2], by linarith [hx.1]⟩

private lemma pivotTriTerm_symm12 (bud : Bool → ℝ → ℝ) (s₁ s₂ s₃ : Bool) (x₁ x₂ x₃ y : ℝ) :
    pivotTriTerm bud s₁ s₂ s₃ x₁ x₂ x₃ y = pivotTriTerm bud s₂ s₁ s₃ x₂ x₁ x₃ y := by
  classical
  have hq : pivotJointProb s₁ s₂ x₁ x₂ y = pivotJointProb s₂ s₁ x₂ x₁ y := by
    simp only [pivotJointProb]
    by_cases h1 : s₁ = true ∧ 2 / 5 < x₁ ∧ x₁ ≤ 57 / 100 <;>
      by_cases h2 : s₂ = true ∧ 2 / 5 < x₂ ∧ x₂ ≤ 57 / 100 <;> simp [h1, h2, mul_comm]
  simp only [pivotTriTerm, hq]; split_ifs <;> ring

private lemma triSum_rot (bud : Bool → ℝ → ℝ) (s₁ s₂ s₃ : Bool) (x₁ x₂ x₃ y : ℝ) :
    triSum bud s₁ s₂ s₃ x₁ x₂ x₃ y = triSum bud s₃ s₁ s₂ x₃ x₁ x₂ y := by unfold triSum; ring

private lemma triSum_swap12 (bud : Bool → ℝ → ℝ) (s₁ s₂ s₃ : Bool) (x₁ x₂ x₃ y : ℝ) :
    triSum bud s₁ s₂ s₃ x₁ x₂ x₃ y = triSum bud s₂ s₁ s₃ x₂ x₁ x₃ y := by
  unfold triSum; rw [pivotTriTerm_symm12 bud s₁ s₂ s₃ x₁ x₂ x₃ y,
    pivotTriTerm_symm12 bud s₃ s₁ s₂ x₃ x₁ x₂ y, pivotTriTerm_symm12 bud s₂ s₃ s₁ x₂ x₃ x₁ y]; ring

private lemma pivotTriTerm_pivot_le_poly {s₁ s₂ s₃ : Bool} {x₁ x₂ x₃ y : ℝ}
    (hx₁ : x₁ ∈ I01) (hx₂ : x₂ ∈ I01) (hx₃ : x₃ ∈ I01) (hy₁ : y ≤ 1 - x₁) :
    pivotTriTerm pivotPairBudget s₁ s₂ s₃ x₁ x₂ x₃ y ≤
      pivotTriTerm polyPairBudget s₁ s₂ s₃ x₁ x₂ x₃ y := by
  have hp₁ := pivotProb_mem_I01 s₁ hx₁; have hp₂ := pivotProb_mem_I01 s₂ hx₂
  have hu : 0 ≤ pivotProb s₁ x₁ + pivotProb s₂ x₂ - pivotJointProb s₁ s₂ x₁ x₂ y := by
    classical simp only [pivotJointProb]; split_ifs with h
    · have : pivotProb s₁ x₁ = 1 - x₁ := by simp [pivotProb, h.1.1, not_le.mpr h.1.2.1]
      linarith [hp₂.1]
    · nlinarith [hp₁.1, hp₁.2, hp₂.1, hp₂.2]
  have hb : polyPairBudget s₃ x₃ ≤ pivotPairBudget s₃ x₃ := by
    cases s₃
    · exact polyNegBudget_le_pivotNegBudget hx₃
    · exact polyPosBudget_le_pivotPosBudget hx₃.1
  unfold pivotTriTerm; nlinarith

private lemma triSum_pivot_le_poly {s₁ s₂ s₃ : Bool} {x₁ x₂ x₃ y : ℝ}
    (hx₁ : x₁ ∈ I01) (hx₂ : x₂ ∈ I01) (hx₃ : x₃ ∈ I01)
    (hy₁ : y ≤ 1 - x₁) (hy₂ : y ≤ 1 - x₂) (hy₃ : y ≤ 1 - x₃) :
    triSum pivotPairBudget s₁ s₂ s₃ x₁ x₂ x₃ y ≤ triSum polyPairBudget s₁ s₂ s₃ x₁ x₂ x₃ y := by
  unfold triSum
  linarith [pivotTriTerm_pivot_le_poly (s₁ := s₁) (s₂ := s₂) (s₃ := s₃) hx₁ hx₂ hx₃ hy₁,
    pivotTriTerm_pivot_le_poly (s₁ := s₃) (s₂ := s₁) (s₃ := s₂) hx₃ hx₁ hx₂ hy₃,
    pivotTriTerm_pivot_le_poly (s₁ := s₂) (s₂ := s₃) (s₃ := s₁) hx₂ hx₃ hx₁ hy₂]

private def InReg : EdgeReg → Bool → ℝ → Prop
  | .L, s, x => s = true ∧ x ≤ 2 / 5
  | .M, s, x => s = true ∧ 2 / 5 < x ∧ x ≤ 57 / 100
  | .H, s, x => s = true ∧ 57 / 100 < x
  | .N, s, _ => s = false

private lemma triSum_eq_regTriPoly {r₁ r₂ r₃ : EdgeReg} {s₁ s₂ s₃ : Bool} {x₁ x₂ x₃ y : ℝ}
    (h₁ : InReg r₁ s₁ x₁) (h₂ : InReg r₂ s₂ x₂) (h₃ : InReg r₃ s₃ x₃) :
    triSum polyPairBudget s₁ s₂ s₃ x₁ x₂ x₃ y = regTriPoly r₁ r₂ r₃ x₁ x₂ x₃ y := by
  have hp : ∀ {r s x}, InReg r s x → pivotProb s x = regProb r x := fun {r s x} hr ↦ by
    classical cases r
    · rcases hr with ⟨rfl, hx⟩; simp [pivotProb, regProb, hx]
    · rcases hr with ⟨rfl, hx, _⟩; simp [pivotProb, regProb, not_le.mpr hx]
    · rcases hr with ⟨rfl, hx⟩
      simp [pivotProb, regProb, not_le.mpr (by linarith : (2 / 5 : ℝ) < x)]
    · rw [InReg] at hr; subst hr; simp [pivotProb, regProb]
  have hw : ∀ {r s x}, InReg r s x → pivotVarWt s x = regWt r x := fun {r s x} hr ↦ by
    classical cases r
    · rcases hr with ⟨rfl, hx⟩; simp [pivotVarWt, regWt, hx]
    · rcases hr with ⟨rfl, hx, _⟩; simp [pivotVarWt, regWt, not_le.mpr hx]
    · rcases hr with ⟨rfl, hx⟩
      simp [pivotVarWt, regWt, not_le.mpr (by linarith : (2 / 5 : ℝ) < x)]
    · rw [InReg] at hr; subst hr; simp [pivotVarWt, regWt]
  have hm : ∀ {r s x}, InReg r s x → ((s = true ∧ 2 / 5 < x ∧ x ≤ 57 / 100) ↔ r = .M) :=
    fun {r s x} hr ↦ by
      cases r
      · rcases hr with ⟨rfl, hx⟩; simp [not_lt.mpr hx]
      · rcases hr with ⟨rfl, h1, h2⟩; simp [h1, h2]
      · rcases hr with ⟨rfl, hx⟩; simp [not_le.mpr hx]
      · rw [InReg] at hr; subst hr; simp
  have hterm : ∀ {a b c sa sb sc xa xb xc}, InReg a sa xa → InReg b sb xb → InReg c sc xc →
      pivotTriTerm polyPairBudget sa sb sc xa xb xc y = regTriTerm a b c xa xb xc y := by
    intro a b c sa sb sc xa xb xc ha hb hc; classical
    have hq : pivotJointProb sa sb xa xb y = regJoint a b xa xb y := by
      simp only [pivotJointProb, hm ha, hm hb, hp ha, hp hb]
      cases a <;> cases b <;> simp [regJoint]
    have hbu : polyPairBudget sc xc = regBud c xc := by
      cases c
      · rcases hc with ⟨rfl, _⟩; rfl
      · rcases hc with ⟨rfl, _⟩; rfl
      · rcases hc with ⟨rfl, _⟩; rfl
      · rw [InReg] at hc; subst hc; rfl
    cases c
    · rcases hc with ⟨rfl, _⟩
      simp only [pivotTriTerm, regTriTerm, hp ha, hp hb, hw ha, hw hb, hbu, hq, ↓reduceIte]
    · rcases hc with ⟨rfl, _⟩
      simp only [pivotTriTerm, regTriTerm, hp ha, hp hb, hw ha, hw hb, hbu, hq, ↓reduceIte]
    · rcases hc with ⟨rfl, _⟩
      simp only [pivotTriTerm, regTriTerm, hp ha, hp hb, hw ha, hw hb, hbu, hq, ↓reduceIte]
    · rw [InReg] at hc; subst hc
      simp only [pivotTriTerm, regTriTerm, hp ha, hp hb, hw ha, hw hb, hbu, hq,
        Bool.false_eq_true, ↓reduceIte]
  unfold triSum regTriPoly; rw [hterm h₁ h₂ h₃, hterm h₃ h₁ h₂, hterm h₂ h₃ h₁]

private lemma triSum_ppn_nonpos {x₁ x₂ x₃ y : ℝ}
    (hx₁ : x₁ ∈ I01) (hx₂ : x₂ ∈ I01) (hx₃ : x₃ ∈ I01) (h12 : x₁ ≤ x₂)
    (hy₁ : y ≤ 1 - x₁) (hy₂ : y ≤ 1 - x₂) (hy₃ : y ≤ 1 - x₃)
    (hl₁₂ : 1 - x₁ - x₂ ≤ y) (hl₁₃ : 1 - x₁ - x₃ ≤ y) :
    triSum pivotPairBudget true true false x₁ x₂ x₃ y ≤ 0 := by
  refine (triSum_pivot_le_poly hx₁ hx₂ hx₃ hy₁ hy₂ hy₃).trans ?_
  have htri₃ : 0 ≤ x₁ + x₂ - x₃ := by linarith
  have htri₂ : 0 ≤ x₁ + x₃ - x₂ := by linarith
  have hbn : 0 ≤ polyNegBudget x₃ :=
    mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hx₃.2)) (by nlinarith [hx₃.1, hx₃.2])
  by_cases h2L : x₂ ≤ 2 / 5
  · have h1L : x₁ ≤ 2 / 5 := h12.trans h2L
    rw [triSum_eq_regTriPoly (r₁ := .L) (r₂ := .L) (r₃ := .N) ⟨rfl, h1L⟩ ⟨rfl, h2L⟩ rfl]
    have hy := regTriPoly_sub_y .L .L .N x₁ x₂ x₃ y (1 - x₃)
    have hc : 0 ≤ regYCoeff .L .L .N x₁ x₂ x₃ := by
      simp only [regYCoeff, regTermYCoeff, regWt]; nlinarith [mul_nonneg hx₁.1 hx₂.1]
    have hb := bernBox 3 3 3
      [(0,0,0,-23500),(0,0,1,-22800),(0,0,2,39040),(0,0,3,-4608),(0,1,0,15000),(0,2,0,-10240),
       (0,3,0,2048),(1,0,0,15000),(1,1,1,-11250),(1,2,0,5625),(2,0,0,-10240),(2,1,0,5625),
       (2,2,0,-2250),(3,0,0,2048)]
      (by decide) (fun a b c ↦ regTriPoly .L .L .N a b c (1 - c) + 3 * (a + b - c))
      (12500 : ℝ) (0, 2 / 5) (0, 2 / 5) (0, 4 / 5) x₁ x₂ x₃
      (by norm_num)
      (⟨⟨hx₁.1, by linarith⟩, ⟨hx₂.1, by linarith⟩, ⟨hx₃.1, by linarith⟩⟩)
      fun t₁ t₂ t₃ ↦ by
        simp only [evalPoly3, regTriPoly, regTriTerm, regProb, regWt, regBud, regJoint,
          polyPosBudget, polyNegBudget, List.map, List.sum_cons, List.sum_nil]; ring
    nlinarith
  · push Not at h2L
    by_cases h1L : x₁ ≤ 2 / 5
    · have hreg : triSum polyPairBudget true true false x₁ x₂ x₃ y =
          regTriPoly .L .H .N x₁ x₂ x₃ y := by
        by_cases h2M : x₂ ≤ 57 / 100
        · exact triSum_eq_regTriPoly (r₁ := .L) (r₂ := .M) (r₃ := .N) ⟨rfl, h1L⟩ ⟨rfl, h2L, h2M⟩ rfl
        · exact triSum_eq_regTriPoly (r₁ := .L) (r₂ := .H) (r₃ := .N) ⟨rfl, h1L⟩
            ⟨rfl, by linarith⟩ rfl
      rw [hreg]
      have hc : 0 ≤ regYCoeff .L .H .N x₁ x₂ x₃ := by
        simp only [regYCoeff, regTermYCoeff, regWt]; nlinarith [hx₁.1]
      by_cases h32 : x₃ ≤ x₂
      · have hy := regTriPoly_sub_y .L .H .N x₁ x₂ x₃ y (1 - x₂)
        have hb := bernBox 3 3 3
          [(0,0,0,-2563500),(0,0,1,-2274000),(0,0,2,804000),(0,0,3,72000),(0,1,0,423000),
           (0,1,1,-1812000),(0,1,2,-624000),(0,2,0,-243000),(0,2,1,1386000),(0,3,0,-54000),
           (2,0,0,-776205),(2,0,1,-163840),(2,0,2,81920),(2,1,0,-53235),(2,1,1,-491520),
           (2,1,2,122880),(2,2,0,552960),(2,2,1,-368640),(2,3,0,276480),(3,0,0,239616),
           (3,0,1,32768),(3,0,2,-16384),(3,1,0,-73728),(3,1,1,98304),(3,1,2,-24576),
           (3,2,0,-110592),(3,2,1,73728),(3,3,0,-55296)]
          (by decide) (fun a b d ↦ regTriPoly .L .H .N a b (b - d) (1 - b))
          (1562500 : ℝ) (0, 2 / 5) (2 / 5, 3 / 5) (0, 2 / 5) x₁ x₂ (x₂ - x₃)
          (by norm_num)
          (⟨⟨hx₁.1, by linarith⟩, ⟨h2L.le, by linarith [hx₂.2]⟩, ⟨by linarith, by linarith⟩⟩)
          fun t₁ t₂ t₃ ↦ by
            simp only [evalPoly3, regTriPoly, regTriTerm, regProb, regWt, regBud, regJoint,
              polyPosBudget, polyNegBudget, List.map, List.sum_cons, List.sum_nil]; ring
        rw [show x₂ - (x₂ - x₃) = x₃ by ring] at hb; nlinarith
      · have hy := regTriPoly_sub_y .L .H .N x₁ x₂ x₃ y (1 - x₃)
        by_cases h2M : x₂ ≤ 57 / 100
        · have hb := bernBox 3 3 3
            [(0,0,0,-102540000),(0,0,1,-13560000),(0,0,2,72360000),(0,0,3,-9720000),
             (0,1,0,8636000),(0,1,1,-10200000),(0,1,2,-7650000),(0,2,0,-3699200),(0,3,0,786080),
             (1,0,0,100000000),(1,0,1,-42187500),(1,1,0,11953125),(2,0,0,-31048200),
             (2,0,1,9830400),(2,0,2,7372800),(2,1,0,-3388610),(2,1,1,4177920),(2,1,2,3133440),
             (3,0,0,9584640),(3,0,1,-1966080),(3,0,2,-1474560),(3,1,0,-278528),(3,1,1,-835584),
             (3,1,2,-626688)]
            (by decide) (fun a b c ↦ regTriPoly .L .M .N a b c (1 - c) + 4 * (a + b - c))
            (62500000 : ℝ) (0, 2 / 5) (2 / 5, 17 / 100) (2 / 5, 3 / 5) x₁ x₂ x₃
            (by norm_num)
            (⟨⟨hx₁.1, by linarith⟩, ⟨h2L.le, by linarith⟩, ⟨by linarith, by linarith [hx₃.2]⟩⟩)
            fun t₁ t₂ t₃ ↦ by
              simp only [evalPoly3, regTriPoly, regTriTerm, regProb, regWt, regBud, regJoint,
                polyPosBudget, polyNegBudget, List.map, List.sum_cons, List.sum_nil]; ring
          change regTriPoly .L .H .N x₁ x₂ x₃ (1 - x₃) + 4 * (x₁ + x₂ - x₃) ≤ 0 at hb; nlinarith
        · have hb := bernBox 3 3 3
            [(0,0,0,-102129620),(0,0,1,-5010000),(0,0,2,64710000),(0,0,3,-9720000),
             (0,1,0,-4342140),(0,1,1,-25800000),(0,1,2,-19350000),(0,2,0,-8579360),
             (0,3,0,12721120),(1,0,0,99453125),(1,0,1,-42187500),(1,1,0,30234375),
             (2,0,0,-34436810),(2,0,1,14008320),(2,0,2,10506240),(2,1,0,-8571190),(2,1,1,10567680),
             (2,1,2,7925760),(3,0,0,9306112),(3,0,1,-2801664),(3,0,2,-2101248),(3,1,0,-704512),
             (3,1,1,-2113536),(3,1,2,-1585152)]
            (by decide) (fun a b c ↦ regTriPoly .L .H .N a b c (1 - c) + (7 / 2) * (a + b - c))
            (62500000 : ℝ) (0, 2 / 5) (57 / 100, 43 / 100) (2 / 5, 3 / 5) x₁ x₂ x₃
            (by norm_num)
            (⟨⟨hx₁.1, by linarith⟩,
              ⟨by linarith, by linarith [hx₂.2]⟩, ⟨by linarith, by linarith [hx₃.2]⟩⟩)
            fun t₁ t₂ t₃ ↦ by
              simp only [evalPoly3, regTriPoly, regTriTerm, regProb, regWt, regBud, regJoint,
                polyPosBudget, polyNegBudget, List.map, List.sum_cons, List.sum_nil]; ring
          nlinarith
    · push Not at h1L
      by_cases h3M : x₃ ≤ 57 / 100
      · by_cases h2M : x₂ ≤ 57 / 100
        · have h1M : x₁ ≤ 57 / 100 := h12.trans h2M
          rw [triSum_eq_regTriPoly (r₁ := .M) (r₂ := .M) (r₃ := .N)
            ⟨rfl, h1L, h1M⟩ ⟨rfl, h2L, h2M⟩ rfl]
          have hy := regTriPoly_sub_y .M .M .N x₁ x₂ x₃ y (1 - x₂)
          have hc : 0 ≤ regYCoeff .M .M .N x₁ x₂ x₃ := by
            simp only [regYCoeff, regTermYCoeff, regWt]; linarith
          have hb := bernBox 3 3 3
            [(0,0,0,-1069312500000),(0,0,1,192375000000),(0,0,2,673225290000),(0,0,3,-62502637500),
             (0,1,0,-440565625000),(0,1,2,-8533498500),(0,2,0,-46240000000),(0,2,2,6009350400),
             (0,3,0,9826000000),(0,3,2,-1276986960),(1,0,0,224160937500),(1,0,1,-54506250000),
             (1,0,2,-132807748500),(1,0,3,17709080625),(1,1,0,-25400390625),(1,1,2,42065452800),
             (1,2,2,2553973920),(1,3,2,-542719458),(2,0,0,-46240000000),(2,0,2,6009350400),
             (2,1,2,2553973920),(3,0,0,9826000000),(3,0,2,-1276986960),(3,1,2,-542719458)]
            (by decide) (fun a b c ↦ regTriPoly .M .M .N a b c (1 - b))
            (781250000000 : ℝ) (2 / 5, 17 / 100) (2 / 5, 17 / 100) (0, 57 / 100) x₁ x₂ x₃
            (by norm_num)
            (⟨⟨h1L.le, by linarith⟩, ⟨h2L.le, by linarith⟩, ⟨hx₃.1, by linarith⟩⟩)
            fun t₁ t₂ t₃ ↦ by
              simp only [evalPoly3, regTriPoly, regTriTerm, regProb, regWt, regBud, regJoint,
                polyPosBudget, polyNegBudget, List.map, List.sum_cons, List.sum_nil]; ring
          nlinarith
        · push Not at h2M
          have hreg : triSum polyPairBudget true true false x₁ x₂ x₃ y =
              regTriPoly .H .H .N x₁ x₂ x₃ y := by
            by_cases h1M : x₁ ≤ 57 / 100
            · exact triSum_eq_regTriPoly (r₁ := .M) (r₂ := .H) (r₃ := .N)
                ⟨rfl, h1L, h1M⟩ ⟨rfl, h2M⟩ rfl
            · exact triSum_eq_regTriPoly (r₁ := .H) (r₂ := .H) (r₃ := .N)
                ⟨rfl, by linarith⟩ ⟨rfl, h2M⟩ rfl
          rw [hreg]
          have hy := regTriPoly_sub_y .H .H .N x₁ x₂ x₃ y (1 - x₂)
          have hc : 0 ≤ regYCoeff .H .H .N x₁ x₂ x₃ := by
            simp only [regYCoeff, regTermYCoeff, regWt]; norm_num
          have hb := bernBox 3 3 3
            [(0,0,0,-413533425000),(0,0,1,49504500000),(0,0,2,159032090988),(0,0,3,-16084012050),
             (0,1,0,-150470975000),(0,1,1,-11029500000),(0,1,2,-25322173164),(0,1,3,3583484550),
             (0,2,0,-21448400000),(0,2,2,2787434064),(0,3,0,31802800000),(0,3,2,-4133091888),
             (1,0,0,-16110937500),(1,0,1,-21930750000),(1,0,2,-24912786168),(1,0,3,7125300675),
             (1,1,0,111060937500),(1,1,1,-16544250000),(1,1,2,43598642904),(1,1,3,5375226825),
             (1,2,2,4181151096),(1,3,2,-6199637832),(2,0,0,-115200000000),(2,0,2,21334233600),
             (2,1,2,16094246400),(3,0,0,86400000000),(3,0,2,-16000675200),(3,1,2,-12070684800)]
            (by decide) (fun a b c ↦ regTriPoly .H .H .N a b c (1 - b))
            (156250000000 : ℝ) (2 / 5, 3 / 5) (57 / 100, 43 / 100) (0, 57 / 100) x₁ x₂ x₃
            (by norm_num)
            (⟨⟨h1L.le, by linarith [hx₁.2]⟩, ⟨h2M.le, by linarith [hx₂.2]⟩, ⟨hx₃.1, by linarith⟩⟩)
            fun t₁ t₂ t₃ ↦ by
              simp only [evalPoly3, regTriPoly, regTriTerm, regProb, regWt, regBud, regJoint,
                polyPosBudget, polyNegBudget, List.map, List.sum_cons, List.sum_nil]; ring
          nlinarith
      · push Not at h3M
        by_cases h2M : x₂ ≤ 57 / 100
        · have h1M : x₁ ≤ 57 / 100 := h12.trans h2M
          rw [triSum_eq_regTriPoly (r₁ := .M) (r₂ := .M) (r₃ := .N)
            ⟨rfl, h1L, h1M⟩ ⟨rfl, h2L, h2M⟩ rfl]
          have hy := regTriPoly_sub_y .M .M .N x₁ x₂ x₃ y (1 - x₃)
          have hc : 0 ≤ regYCoeff .M .M .N x₁ x₂ x₃ := by
            simp only [regYCoeff, regTermYCoeff, regWt]; linarith
          have hb := bernBox 3 3 4
            [(0,0,0,-680026240625),(0,0,1,-233963107500),(0,0,2,793810368750),(0,0,3,67978485000),
             (0,0,4,-19230755625),(0,1,0,120962269625),(0,1,1,-201416907375),(0,1,2,-45346031625),
             (0,1,3,7602856875),(0,2,0,-40230649600),(0,2,1,9066739200),(0,2,2,3419910400),
             (0,3,0,8549013040),(0,3,1,-1926682080),(0,3,2,-726730960),(1,0,0,120962269625),
             (1,0,1,-201416907375),(1,0,2,-45346031625),(1,0,3,7602856875),(1,1,0,16665062175),
             (1,1,1,63467174400),(1,1,2,23939372800),(1,2,0,2553973920),(1,2,1,3853364160),
             (1,2,2,1453461920),(1,3,0,-542719458),(1,3,1,-818839884),(1,3,2,-308860658),
             (2,0,0,-40230649600),(2,0,1,9066739200),(2,0,2,3419910400),(2,1,0,2553973920),
             (2,1,1,3853364160),(2,1,2,1453461920),(3,0,0,8549013040),(3,0,1,-1926682080),
             (3,0,2,-726730960),(3,1,0,-542719458),(3,1,1,-818839884),(3,1,2,-308860658)]
            (by decide) (fun a b c ↦ regTriPoly .M .M .N a b c (1 - c) + (1 / 2) * (a + b - c))
            (781250000000 : ℝ) (2 / 5, 17 / 100) (2 / 5, 17 / 100) (57 / 100, 43 / 100) x₁ x₂ x₃
            (by norm_num)
            (⟨⟨h1L.le, by linarith⟩, ⟨h2L.le, by linarith⟩, ⟨h3M.le, by linarith [hx₃.2]⟩⟩)
            fun t₁ t₂ t₃ ↦ by
              simp only [evalPoly3, regTriPoly, regTriTerm, regProb, regWt, regBud, regJoint,
                polyPosBudget, polyNegBudget, List.map, List.sum_cons, List.sum_nil]; ring
          nlinarith
        · push Not at h2M
          by_cases h1M : x₁ ≤ 57 / 100
          · rw [triSum_eq_regTriPoly (r₁ := .M) (r₂ := .H) (r₃ := .N)
              ⟨rfl, h1L, h1M⟩ ⟨rfl, h2M⟩ rfl]
            have hy := regTriPoly_sub_y .M .H .N x₁ x₂ x₃ y (1 - x₃)
            have hc : 0 ≤ regYCoeff .M .H .N x₁ x₂ x₃ := by
              simp only [regYCoeff, regTermYCoeff, regWt]; norm_num
            have hb := bernBox 3 3 3
              [(0,0,0,-3171616921240),(0,0,1,1962291169480),(0,0,2,1260894560760),
               (0,0,3,-138103659000),(0,1,0,-809314522280),(0,1,1,-768317854440),
               (0,1,2,-165854782280),(0,1,3,30769209000),(0,2,0,-373219318720),(0,2,1,84112045440),
               (0,2,2,31726473280),(0,3,0,553394162240),(0,3,1,-124717860480),(0,3,2,-47042701760),
               (1,0,0,214884686373),(1,0,1,-215368931271),(1,0,2,-11406061277),(1,0,3,17334513675),
               (1,1,0,813113157631),(1,1,1,370966325163),(1,1,2,192604355881),(1,1,3,13076913825),
               (1,2,0,23693189544),(1,2,1,35747619312),(1,2,2,13483751144),(1,3,0,-35131281048),
               (1,3,1,-53005090704),(1,3,2,-19993148248),(2,0,0,-150706702720),(2,0,1,51680413440),
               (2,0,2,19493489280),(2,1,0,25840206720),(2,1,1,38986978560),(2,1,2,14705614720),
               (3,0,0,32025174328),(3,0,1,-10982087856),(3,0,2,-4142366472),(3,1,0,-5491043928),
               (3,1,1,-8284732944),(3,1,2,-3124943128)]
              (by decide) (fun a b c ↦ regTriPoly .M .H .N a b c (1 - c) + (a + b - c))
              (3125000000000 : ℝ) (2 / 5, 17 / 100) (57 / 100, 43 / 100) (57 / 100, 43 / 100)
                x₁ x₂ x₃
              (by norm_num)
              (⟨⟨h1L.le, by linarith⟩,
                ⟨h2M.le, by linarith [hx₂.2]⟩, ⟨h3M.le, by linarith [hx₃.2]⟩⟩)
              fun t₁ t₂ t₃ ↦ by
                simp only [evalPoly3, regTriPoly, regTriTerm, regProb, regWt, regBud, regJoint,
                  polyPosBudget, polyNegBudget, List.map, List.sum_cons, List.sum_nil]; ring
            nlinarith
          · push Not at h1M
            rw [triSum_eq_regTriPoly (r₁ := .H) (r₂ := .H) (r₃ := .N) ⟨rfl, h1M⟩ ⟨rfl, h2M⟩ rfl]
            have hy := regTriPoly_sub_y .H .H .N x₁ x₂ x₃ y (1 - x₃)
            have hc : 0 ≤ regYCoeff .H .H .N x₁ x₂ x₃ := by
              simp only [regYCoeff, regTermYCoeff, regWt]; norm_num
            have hb := bernBox 3 3 3
              [(0,0,0,-4856663763259),(0,0,1,3131370563793),(0,0,2,1264839622291),
               (0,0,3,-120769145325),(0,1,0,-1319602201857),(0,1,1,-366649283661),
               (0,1,2,38330245193),(0,1,3,43846122825),(0,2,0,-349526129176),(0,2,1,119859664752),
               (0,2,2,45210224424),(0,3,0,518262881192),(0,3,1,-177722951184),(0,3,2,-67035850008),
               (1,0,0,-1319602201857),(1,0,1,-366649283661),(1,0,2,38330245193),
               (1,0,3,43846122825),(1,1,0,2145751699373),(1,1,1,1072688328729),
               (1,1,2,537856029723),(1,1,3,33076899675),(1,2,0,59929832376),(1,2,1,90420448848),
               (1,2,2,34105958776),(1,3,0,-88861475592),(1,3,1,-134071700016),(1,3,2,-50570904392),
               (2,0,0,-349526129176),(2,0,1,119859664752),(2,0,2,45210224424),(2,1,0,59929832376),
               (2,1,1,90420448848),(2,1,2,34105958776),(3,0,0,518262881192),(3,0,1,-177722951184),
               (3,0,2,-67035850008),(3,1,0,-88861475592),(3,1,1,-134071700016),
               (3,1,2,-50570904392)]
              (by decide) (fun a b c ↦ regTriPoly .H .H .N a b c (1 - c))
              (3125000000000 : ℝ) (57 / 100, 43 / 100) (57 / 100, 43 / 100) (57 / 100, 43 / 100)
                x₁ x₂ x₃
              (by norm_num)
              (⟨⟨h1M.le, by linarith [hx₁.2]⟩,
                ⟨h2M.le, by linarith [hx₂.2]⟩, ⟨h3M.le, by linarith [hx₃.2]⟩⟩)
              fun t₁ t₂ t₃ ↦ by
                simp only [evalPoly3, regTriPoly, regTriTerm, regProb, regWt, regBud, regJoint,
                  polyPosBudget, polyNegBudget, List.map, List.sum_cons, List.sum_nil]; ring
            nlinarith

private lemma triSum_ppp_MH_nonpos {x₁ x₂ x₃ y : ℝ}
    (hx₁ : x₁ ∈ I01) (hx₂ : x₂ ∈ I01) (hx₃ : x₃ ∈ I01) (h12 : x₁ ≤ x₂) (h23 : x₂ ≤ x₃)
    (h1L : 2 / 5 < x₁) (h2L : 2 / 5 < x₂) (h3L : 2 / 5 < x₃)
    (hy₃ : y ≤ 1 - x₃) (hl₁₂ : 1 - x₁ - x₂ ≤ y) :
    triSum polyPairBudget true true true x₁ x₂ x₃ y ≤ 0 := by
  by_cases h3M : x₃ ≤ 57 / 100
  · have h2M : x₂ ≤ 57 / 100 := h23.trans h3M; have h1M : x₁ ≤ 57 / 100 := h12.trans h2M
    rw [triSum_eq_regTriPoly (r₁ := .M) (r₂ := .M) (r₃ := .M)
      ⟨rfl, h1L, h1M⟩ ⟨rfl, h2L, h2M⟩ ⟨rfl, h3L, h3M⟩]
    by_cases hc : 0 ≤ regYCoeff .M .M .M x₁ x₂ x₃
    · have hy := regTriPoly_sub_y .M .M .M x₁ x₂ x₃ y (1 - x₃)
      have hb := bernBox 3 3 4
        [(0,0,0,-462060000),(0,0,1,-85144500),(0,0,2,-147968000),(0,0,3,-3144320),
         (0,0,4,2672672),(0,1,0,-225165000),(0,1,1,62936975),(0,1,2,12577280),
         (0,1,3,-2672672),(0,2,0,-44390400),(0,3,0,9432960),(1,0,0,-225165000),
         (1,0,1,62936975),(1,0,2,12577280),(1,0,3,-2672672),(1,1,0,166514575),
         (1,2,0,12577280),(1,3,0,-2672672),(2,0,0,-44390400),(2,1,0,12577280),
         (3,0,0,9432960),(3,1,0,-2672672)]
        (by decide) (fun a b c ↦ regTriPoly .M .M .M a b c (1 - c))
        (1250000000 : ℝ) (2 / 5, 17 / 100) (2 / 5, 17 / 100) (2 / 5, 17 / 100) x₁ x₂ x₃
        (by norm_num)
        (⟨⟨h1L.le, by linarith⟩, ⟨h2L.le, by linarith⟩, ⟨h3L.le, by linarith⟩⟩)
        fun t₁ t₂ t₃ ↦ by
          simp only [evalPoly3, regTriPoly, regTriTerm, regProb, regWt, regBud, regJoint,
            polyPosBudget, List.map, List.sum_cons, List.sum_nil]; ring
      nlinarith
    · have hy := regTriPoly_sub_y .M .M .M x₁ x₂ x₃ y (1 - x₁ - x₂)
      have hb := bernBox 4 4 3
        [(0,0,0,-132600000),(0,0,1,-468877000),(0,0,2,-73984000),(0,0,3,15721600),
         (0,1,0,-328856500),(0,1,1,62936975),(0,2,0,-177561600),(0,2,1,12577280),
         (0,3,0,3144320),(0,3,1,-2672672),(0,4,0,2672672),(1,0,0,-328856500),
         (1,0,1,62936975),(1,1,0,-40640625),(2,0,0,-177561600),(2,0,1,12577280),
         (3,0,0,3144320),(3,0,1,-2672672),(4,0,0,2672672)]
        (by decide) (fun a b c ↦ regTriPoly .M .M .M a b c (1 - a - b))
        (1250000000 : ℝ) (2 / 5, 17 / 100) (2 / 5, 17 / 100) (2 / 5, 17 / 100) x₁ x₂ x₃
        (by norm_num)
        (⟨⟨h1L.le, by linarith⟩, ⟨h2L.le, by linarith⟩, ⟨h3L.le, by linarith⟩⟩)
        fun t₁ t₂ t₃ ↦ by
          simp only [evalPoly3, regTriPoly, regTriTerm, regProb, regWt, regBud, regJoint,
            polyPosBudget, List.map, List.sum_cons, List.sum_nil]; ring
      nlinarith
  · push Not at h3M
    by_cases h2M : x₂ ≤ 57 / 100
    · have h1M : x₁ ≤ 57 / 100 := h12.trans h2M
      rw [triSum_eq_regTriPoly (r₁ := .M) (r₂ := .M) (r₃ := .H)
        ⟨rfl, h1L, h1M⟩ ⟨rfl, h2L, h2M⟩ ⟨rfl, h3M⟩]
      have hy := regTriPoly_sub_y .M .M .H x₁ x₂ x₃ y (1 - x₃)
      have hc : 0 ≤ regYCoeff .M .M .H x₁ x₂ x₃ := by
        simp only [regYCoeff, regTermYCoeff, regWt, polyPosBudget]
        nlinarith [sq_nonneg x₃, hx₃.2]
      have hb := bernBox 3 3 4
        [(0,0,0,-2936223700),(0,0,1,-38473084700),(0,0,2,-22611051200),(0,0,3,3053068800),
         (0,0,4,2735040800),(0,1,0,-3356327425),(0,1,1,4611714525),(0,1,2,729245600),
         (0,1,3,-1081295200),(0,2,0,-1427891200),(0,2,1,318131200),(0,3,0,303426880),
         (0,3,1,-67602880),(1,0,0,-3356327425),(1,0,1,4611714525),(1,0,2,729245600),
         (1,0,3,-1081295200),(1,1,0,1935945975),(1,1,1,2226918400),(1,2,0,179226240),
         (1,2,1,135205760),(1,3,0,-38085576),(1,3,1,-28731224),(2,0,0,-1427891200),
         (2,0,1,318131200),(2,1,0,179226240),(2,1,1,135205760),(3,0,0,303426880),
         (3,0,1,-67602880),(3,1,0,-38085576),(3,1,1,-28731224)]
        (by decide) (fun a b c ↦ regTriPoly .M .M .H a b c (1 - c))
        (31250000000 : ℝ) (2 / 5, 17 / 100) (2 / 5, 17 / 100) (57 / 100, 43 / 100) x₁ x₂ x₃
        (by norm_num)
        (⟨⟨h1L.le, by linarith⟩, ⟨h2L.le, by linarith⟩, ⟨h3M.le, by linarith [hx₃.2]⟩⟩)
        fun t₁ t₂ t₃ ↦ by
          simp only [evalPoly3, regTriPoly, regTriTerm, regProb, regWt, regBud, regJoint,
            polyPosBudget, List.map, List.sum_cons, List.sum_nil]; ring
      nlinarith
    · push Not at h2M
      by_cases h1M : x₁ ≤ 57 / 100
      · rw [triSum_eq_regTriPoly (r₁ := .M) (r₂ := .H) (r₃ := .H)
          ⟨rfl, h1L, h1M⟩ ⟨rfl, h2M⟩ ⟨rfl, h3M⟩]
        have hy := regTriPoly_sub_y .M .H .H x₁ x₂ x₃ y (1 - x₃)
        have hc : 0 ≤ regYCoeff .M .H .H x₁ x₂ x₃ := by
          simp only [regYCoeff, regTermYCoeff, regWt]; norm_num
        have hb := bernBox 3 3 3
          [(0,0,0,-3060007765),(0,0,1,-52226560095),(0,0,2,-3311632960),(0,0,3,4910352320),
           (0,1,0,-6874997595),(0,1,1,1176509455),(0,1,2,737824960),(0,1,3,-1094016320),
           (0,2,0,-3311632960),(0,2,1,737824960),(0,3,0,4910352320),(0,3,1,-1094016320),
           (1,0,0,572487478),(1,0,1,3662747869),(1,0,2,415669992),(1,0,3,-616338264),
           (1,1,0,3662747869),(1,1,1,9381115984),(1,1,2,313575608),(1,1,3,-464956936),
           (1,2,0,415669992),(1,2,1,313575608),(1,3,0,-616338264),(1,3,1,-464956936),
           (2,0,0,-1248664960),(2,0,1,453336960),(2,1,0,453336960),(2,1,1,341991040),
           (3,0,0,265341304),(3,0,1,-96334104),(3,1,0,-96334104),(3,1,1,-72673096)]
          (by decide) (fun a b c ↦ regTriPoly .M .H .H a b c (1 - c))
          (31250000000 : ℝ) (2 / 5, 17 / 100) (57 / 100, 43 / 100) (57 / 100, 43 / 100)
            x₁ x₂ x₃
          (by norm_num)
          (⟨⟨h1L.le, by linarith⟩,
            ⟨h2M.le, by linarith [hx₂.2]⟩, ⟨h3M.le, by linarith [hx₃.2]⟩⟩)
          fun t₁ t₂ t₃ ↦ by
            simp only [evalPoly3, regTriPoly, regTriTerm, regProb, regWt, regBud, regJoint,
              polyPosBudget, List.map, List.sum_cons, List.sum_nil]; ring
        nlinarith
      · push Not at h1M
        rw [triSum_eq_regTriPoly (r₁ := .H) (r₂ := .H) (r₃ := .H)
          ⟨rfl, h1M⟩ ⟨rfl, h2M⟩ ⟨rfl, h3M⟩]
        have hy := regTriPoly_sub_y .H .H .H x₁ x₂ x₃ y (1 - x₃)
        have hc : 0 ≤ regYCoeff .H .H .H x₁ x₂ x₃ := by
          simp only [regYCoeff, regTermYCoeff, regWt]; norm_num
        have hb := bernBox 3 3 3
          [(0,0,0,-3470843943),(0,0,1,-34769309370),(0,0,2,-2895962968),(0,0,3,4294014056),
           (0,1,0,-9573996870),(0,1,1,10826943383),(0,1,2,1051400568),(0,1,3,-1558973256),
           (0,2,0,-2895962968),(0,2,1,1051400568),(0,3,0,4294014056),(0,3,1,-1558973256),
           (1,0,0,-9573996870),(1,0,1,10826943383),(1,0,2,1051400568),(1,0,3,-1558973256),
           (1,1,0,10826943383),(1,1,1,24907316904),(1,1,2,793161832),(1,1,3,-1176067544),
           (1,2,0,1051400568),(1,2,1,793161832),(1,3,0,-1558973256),(1,3,1,-1176067544),
           (2,0,0,-2895962968),(2,0,1,1051400568),(2,1,0,1051400568),(2,1,1,793161832),
           (3,0,0,4294014056),(3,0,1,-1558973256),(3,1,0,-1558973256),(3,1,1,-1176067544)]
          (by decide)
          (fun a b c ↦ regTriPoly .H .H .H a b c (1 - c) + (1 / 2) * ((c - b) + (c - a)))
          (31250000000 : ℝ) (57 / 100, 43 / 100) (57 / 100, 43 / 100) (57 / 100, 43 / 100)
            x₁ x₂ x₃
          (by norm_num)
          (⟨⟨h1M.le, by linarith [hx₁.2]⟩,
            ⟨h2M.le, by linarith [hx₂.2]⟩, ⟨h3M.le, by linarith [hx₃.2]⟩⟩)
          fun t₁ t₂ t₃ ↦ by
            simp only [evalPoly3, regTriPoly, regTriTerm, regProb, regWt, regBud, regJoint,
              polyPosBudget, List.map, List.sum_cons, List.sum_nil]; ring
        nlinarith


private lemma triSum_ppp_nonpos {x₁ x₂ x₃ y : ℝ}
    (hx₁ : x₁ ∈ I01) (hx₂ : x₂ ∈ I01) (hx₃ : x₃ ∈ I01) (h12 : x₁ ≤ x₂) (h23 : x₂ ≤ x₃)
    (hy₁ : y ≤ 1 - x₁) (hy₂ : y ≤ 1 - x₂) (hy₃ : y ≤ 1 - x₃) (hl₁₂ : 1 - x₁ - x₂ ≤ y) :
    triSum pivotPairBudget true true true x₁ x₂ x₃ y ≤ 0 := by
  by_cases h3L : x₃ ≤ 2 / 5
  · have h2L : x₂ ≤ 2 / 5 := h23.trans h3L; have h1L : x₁ ≤ 2 / 5 := h12.trans h2L
    have heq : triSum pivotPairBudget true true true x₁ x₂ x₃ y =
        2 * ((15 / 8) * x₁) * ((15 / 8) * x₂) * (y - (1 - x₁) * (1 - x₂)) +
        2 * ((15 / 8) * x₃) * ((15 / 8) * x₁) * (y - (1 - x₃) * (1 - x₁)) +
        2 * ((15 / 8) * x₂) * ((15 / 8) * x₃) * (y - (1 - x₂) * (1 - x₃)) -
        (pivotPosBudget x₃ + pivotPosBudget x₂ + pivotPosBudget x₁) := by
      classical simp only [triSum, pivotTriTerm, pivotProb, pivotVarWt, pivotJointProb,
        pivotPairBudget, h1L, h2L, h3L, not_lt.mpr h1L, not_lt.mpr h2L, not_lt.mpr h3L,
        ↓reduceIte, false_and, and_false]; ring
    rw [heq]
    have hc12 : y - (1 - x₁) * (1 - x₂) ≤ 2 / 5 := by nlinarith [hx₁.1, hx₂.1]
    have hc31 : y - (1 - x₃) * (1 - x₁) ≤ 2 / 5 := by nlinarith [hx₃.1, hx₁.1]
    have hc23 : y - (1 - x₂) * (1 - x₃) ≤ 2 / 5 := by nlinarith [hx₂.1, hx₃.1]
    nlinarith [three_sq_le_pivotPosBudget hx₁.1 h1L, three_sq_le_pivotPosBudget hx₂.1 h2L,
      three_sq_le_pivotPosBudget hx₃.1 h3L, mul_nonneg hx₁.1 hx₂.1, mul_nonneg hx₃.1 hx₁.1,
      mul_nonneg hx₂.1 hx₃.1, sq_nonneg (x₁ - x₂), sq_nonneg (x₂ - x₃), sq_nonneg (x₃ - x₁)]
  · push Not at h3L
    refine (triSum_pivot_le_poly hx₁ hx₂ hx₃ hy₁ hy₂ hy₃).trans ?_
    have htri₃ : 0 ≤ x₁ + x₂ - x₃ := by linarith
    by_cases h2L : x₂ ≤ 2 / 5
    · have h1L : x₁ ≤ 2 / 5 := h12.trans h2L
      have hreg : triSum polyPairBudget true true true x₁ x₂ x₃ y =
          regTriPoly .L .L .H x₁ x₂ x₃ y := by
        by_cases h3M : x₃ ≤ 57 / 100
        · exact triSum_eq_regTriPoly (r₁ := .L) (r₂ := .L) (r₃ := .M)
            ⟨rfl, h1L⟩ ⟨rfl, h2L⟩ ⟨rfl, h3L, h3M⟩
        · exact triSum_eq_regTriPoly (r₁ := .L) (r₂ := .L) (r₃ := .H)
            ⟨rfl, h1L⟩ ⟨rfl, h2L⟩ ⟨rfl, by linarith⟩
      rw [hreg]
      have hy := regTriPoly_sub_y .L .L .H x₁ x₂ x₃ y (1 - x₃)
      have hc : 0 ≤ regYCoeff .L .L .H x₁ x₂ x₃ := by
        simp only [regYCoeff, regTermYCoeff, regWt]
        nlinarith [mul_nonneg hx₁.1 hx₂.1, hx₁.1, hx₂.1]
      have hb := bernBox 3 3 3
        [(0,0,0,-1942),(0,0,1,-8086),(0,0,2,-4096),(0,0,3,2048),(0,1,0,3750),(0,2,0,-6865),
         (0,2,1,-2250),(0,3,0,2048),(1,0,0,3750),(1,1,0,-5625),(1,1,1,-5625),(1,2,0,5625),
         (2,0,0,-6865),(2,0,1,-2250),(2,1,0,5625),(2,2,0,-2250),(3,0,0,2048)]
        (by decide) (fun a b c ↦ regTriPoly .L .L .H a b c (1 - c) + (3 / 4) * (a + b - c))
        (12500 : ℝ) (0, 2 / 5) (0, 2 / 5) (2 / 5, 2 / 5) x₁ x₂ x₃
        (by norm_num)
        (⟨⟨hx₁.1, by linarith⟩, ⟨hx₂.1, by linarith⟩, ⟨h3L.le, by linarith⟩⟩)
        fun t₁ t₂ t₃ ↦ by
          simp only [evalPoly3, regTriPoly, regTriTerm, regProb, regWt, regBud, regJoint,
            polyPosBudget, List.map, List.sum_cons, List.sum_nil]; ring
      nlinarith
    · push Not at h2L
      by_cases h1L : x₁ ≤ 2 / 5
      · by_cases h3M : x₃ ≤ 57 / 100
        · have h2M : x₂ ≤ 57 / 100 := h23.trans h3M
          rw [triSum_eq_regTriPoly (r₁ := .L) (r₂ := .M) (r₃ := .M)
            ⟨rfl, h1L⟩ ⟨rfl, h2L, h2M⟩ ⟨rfl, h3L, h3M⟩]
          by_cases hc : 0 ≤ regYCoeff .L .M .M x₁ x₂ x₃
          · have hy := regTriPoly_sub_y .L .M .M x₁ x₂ x₃ y (1 - x₃)
            have hb := bernBox 3 3 3
              [(0,0,0,-12036000),(0,0,1,-11196200),(0,0,2,-2959360),(0,0,3,628864),
               (0,1,0,-18633700),(0,1,1,-1625625),(0,2,0,-2959360),(0,3,0,628864),(1,0,1,-9562500),
               (1,1,0,9562500),(2,0,0,2424000),(2,0,1,-3825000),(2,1,0,3138200),(3,0,0,4915200),
               (3,1,0,-1392640)]
              (by decide) (fun a b c ↦ regTriPoly .L .M .M a b c (1 - c))
              (50000000 : ℝ) (0, 2 / 5) (2 / 5, 17 / 100) (2 / 5, 17 / 100) x₁ x₂ x₃
              (by norm_num)
              (⟨⟨hx₁.1, by linarith⟩, ⟨h2L.le, by linarith⟩, ⟨h3L.le, by linarith⟩⟩)
              fun t₁ t₂ t₃ ↦ by
                simp only [evalPoly3, regTriPoly, regTriTerm, regProb, regWt, regBud, regJoint,
                  polyPosBudget, List.map, List.sum_cons, List.sum_nil]; ring
            nlinarith
          · have hy := regTriPoly_sub_y .L .M .M x₁ x₂ x₃ y (1 - x₁ - x₂)
            have hb := bernBox 4 3 3
              [(0,0,0,-12036000),(0,0,1,-18633700),(0,0,2,-2959360),(0,0,3,628864),
               (0,1,0,-11196200),(0,1,1,-1625625),(0,2,0,-2959360),(0,3,0,628864),(1,0,0,17500000),
               (1,0,1,9562500),(1,1,0,-9562500),(2,0,0,-42576000),(2,0,1,3138200),(2,1,0,-3825000),
               (3,0,0,-11468800),(3,0,1,-1392640),(4,0,0,3276800)]
              (by decide) (fun a b c ↦ regTriPoly .L .M .M a b c (1 - a - b))
              (50000000 : ℝ) (0, 2 / 5) (2 / 5, 17 / 100) (2 / 5, 17 / 100) x₁ x₂ x₃
              (by norm_num)
              (⟨⟨hx₁.1, by linarith⟩, ⟨h2L.le, by linarith⟩, ⟨h3L.le, by linarith⟩⟩)
              fun t₁ t₂ t₃ ↦ by
                simp only [evalPoly3, regTriPoly, regTriTerm, regProb, regWt, regBud, regJoint,
                  polyPosBudget, List.map, List.sum_cons, List.sum_nil]; ring
            nlinarith
        · push Not at h3M
          have hreg : triSum polyPairBudget true true true x₁ x₂ x₃ y =
              regTriPoly .L .H .H x₁ x₂ x₃ y := by
            by_cases h2M : x₂ ≤ 57 / 100
            · exact triSum_eq_regTriPoly (r₁ := .L) (r₂ := .M) (r₃ := .H)
                ⟨rfl, h1L⟩ ⟨rfl, h2L, h2M⟩ ⟨rfl, h3M⟩
            · exact triSum_eq_regTriPoly (r₁ := .L) (r₂ := .H) (r₃ := .H)
                ⟨rfl, h1L⟩ ⟨rfl, by linarith⟩ ⟨rfl, h3M⟩
          rw [hreg]
          have hy := regTriPoly_sub_y .L .H .H x₁ x₂ x₃ y (1 - x₃)
          have hc : 0 ≤ regYCoeff .L .H .H x₁ x₂ x₃ := by
            simp only [regYCoeff, regTermYCoeff, regWt]; nlinarith [hx₁.1]
          have hb := bernBox 3 3 3
            [(0,0,0,-2090674),(0,0,1,-13929678),(0,0,2,-1715872),(0,0,3,2544224),(0,1,0,-11425875),
             (0,1,1,-10078125),(0,2,0,-9216000),(0,3,0,6912000),(1,0,0,-2390625),(1,0,1,-6046875),
             (1,1,0,8437500),(2,0,0,-2111530),(2,0,1,-657470),(2,1,0,127080),(2,1,1,2641920),
             (3,0,0,1581056),(3,0,1,-352256),(3,1,0,-700416),(3,1,1,-528384)]
            (by decide) (fun a b c ↦ regTriPoly .L .H .H a b c (1 - c))
            (12500000 : ℝ) (0, 2 / 5) (2 / 5, 3 / 5) (57 / 100, 43 / 100) x₁ x₂ x₃
            (by norm_num)
            (⟨⟨hx₁.1, by linarith⟩, ⟨h2L.le, by linarith [hx₂.2]⟩, ⟨h3M.le, by linarith [hx₃.2]⟩⟩)
            fun t₁ t₂ t₃ ↦ by
              simp only [evalPoly3, regTriPoly, regTriTerm, regProb, regWt, regBud, regJoint,
                polyPosBudget, List.map, List.sum_cons, List.sum_nil]; ring
          nlinarith
      · push Not at h1L
        exact triSum_ppp_MH_nonpos hx₁ hx₂ hx₃ h12 h23 h1L h2L h3L hy₃ hl₁₂

private lemma triSum_nnn_nonpos {x₁ x₂ x₃ y : ℝ}
    (hx₁ : x₁ ∈ I01) (hx₂ : x₂ ∈ I01) (hx₃ : x₃ ∈ I01) :
    triSum pivotPairBudget false false false x₁ x₂ x₃ y ≤ 0 := by
  set p₁ := 1 - x₁ ^ 2; set p₂ := 1 - x₂ ^ 2; set p₃ := 1 - x₃ ^ 2
  have hp₁ : p₁ ∈ I01 := ⟨by nlinarith [hx₁.1, hx₁.2], by nlinarith [hx₁.1]⟩
  have hp₂ : p₂ ∈ I01 := ⟨by nlinarith [hx₂.1, hx₂.2], by nlinarith [hx₂.1]⟩
  have hp₃ : p₃ ∈ I01 := ⟨by nlinarith [hx₃.1, hx₃.2], by nlinarith [hx₃.1]⟩
  have heq : triSum pivotPairBudget false false false x₁ x₂ x₃ y =
      (p₁ * p₂ - (p₁ + p₂ - p₁ * p₂) * pivotNegBudget x₃) +
      (p₃ * p₁ - (p₃ + p₁ - p₃ * p₁) * pivotNegBudget x₂) +
      (p₂ * p₃ - (p₂ + p₃ - p₂ * p₃) * pivotNegBudget x₁) := by
    classical simp only [triSum, pivotTriTerm, pivotProb, pivotVarWt, pivotJointProb,
      pivotPairBudget, Bool.false_eq_true, ↓reduceIte, false_and, mul_zero, zero_mul, add_zero]
    ring
  rw [heq]
  have hu₁₂ : 0 ≤ p₁ + p₂ - p₁ * p₂ := by nlinarith [hp₁.1, hp₁.2, hp₂.1, hp₂.2]
  have hu₃₁ : 0 ≤ p₃ + p₁ - p₃ * p₁ := by nlinarith [hp₃.1, hp₃.2, hp₁.1, hp₁.2]
  have hu₂₃ : 0 ≤ p₂ + p₃ - p₂ * p₃ := by nlinarith [hp₂.1, hp₂.2, hp₃.1, hp₃.2]
  have h1 := mul_le_mul_of_nonneg_left (two_mul_one_sub_sq_le_pivotNegBudget hx₃) hu₁₂
  have h2 := mul_le_mul_of_nonneg_left (two_mul_one_sub_sq_le_pivotNegBudget hx₂) hu₃₁
  have h3 := mul_le_mul_of_nonneg_left (two_mul_one_sub_sq_le_pivotNegBudget hx₁) hu₂₃
  change (p₁ + p₂ - p₁ * p₂) * (2 * p₃) ≤ _ at h1
  change (p₃ + p₁ - p₃ * p₁) * (2 * p₂) ≤ _ at h2
  change (p₂ + p₃ - p₂ * p₃) * (2 * p₁) ≤ _ at h3
  nlinarith [mul_nonneg (mul_nonneg hp₁.1 hp₂.1) (sub_nonneg.mpr hp₃.2),
    mul_nonneg (mul_nonneg hp₂.1 hp₃.1) (sub_nonneg.mpr hp₁.2),
    mul_nonneg (mul_nonneg hp₃.1 hp₁.1) (sub_nonneg.mpr hp₂.2),
    mul_nonneg hp₁.1 hp₂.1, mul_nonneg hp₂.1 hp₃.1, mul_nonneg hp₃.1 hp₁.1]

private lemma triSum_pnn_nonpos {x₁ x₂ x₃ y : ℝ}
    (hx₁ : x₁ ∈ I01) (hx₂ : x₂ ∈ I01) (hx₃ : x₃ ∈ I01) :
    triSum pivotPairBudget true false false x₁ x₂ x₃ y ≤ 0 := by
  set p₁ := pivotProb true x₁; set p₂ := 1 - x₂ ^ 2; set p₃ := 1 - x₃ ^ 2
  have hp₁ : p₁ ∈ I01 := pivotProb_mem_I01 true hx₁
  have hp₂ : p₂ ∈ I01 := ⟨by nlinarith [hx₂.1, hx₂.2], by nlinarith [hx₂.1]⟩
  have hp₃ : p₃ ∈ I01 := ⟨by nlinarith [hx₃.1, hx₃.2], by nlinarith [hx₃.1]⟩
  have heq : triSum pivotPairBudget true false false x₁ x₂ x₃ y =
      (p₁ * p₂ - (p₁ + p₂ - p₁ * p₂) * pivotNegBudget x₃) +
      (p₃ * p₁ - (p₃ + p₁ - p₃ * p₁) * pivotNegBudget x₂) +
      (p₂ + p₃ - 2 * (p₂ * p₃) - (p₂ + p₃ - p₂ * p₃) * pivotPosBudget x₁) := by
    classical
    have hp₂e : pivotProb false x₂ = p₂ := by simp [p₂, pivotProb]
    have hp₃e : pivotProb false x₃ = p₃ := by simp [p₃, pivotProb]
    simp only [triSum, pivotTriTerm, pivotVarWt, pivotJointProb, pivotPairBudget,
      Bool.false_eq_true, ↓reduceIte, false_and, and_false, mul_zero, zero_mul, add_zero,
      hp₂e, hp₃e]
    change _ = _; ring
  rw [heq]
  have hu₁₂ : 0 ≤ p₁ + p₂ - p₁ * p₂ := by nlinarith [hp₁.1, hp₁.2, hp₂.1, hp₂.2]
  have hu₃₁ : 0 ≤ p₃ + p₁ - p₃ * p₁ := by nlinarith [hp₃.1, hp₃.2, hp₁.1, hp₁.2]
  have hu₂₃ : 0 ≤ p₂ + p₃ - p₂ * p₃ := by nlinarith [hp₂.1, hp₂.2, hp₃.1, hp₃.2]
  have hm₃ := mul_le_mul_of_nonneg_left (two_mul_one_sub_sq_le_pivotNegBudget hx₃) hu₁₂
  have hm₂ := mul_le_mul_of_nonneg_left (two_mul_one_sub_sq_le_pivotNegBudget hx₂) hu₃₁
  change (p₁ + p₂ - p₁ * p₂) * (2 * p₃) ≤ _ at hm₃
  change (p₃ + p₁ - p₃ * p₁) * (2 * p₂) ≤ _ at hm₂
  by_cases h1L : x₁ ≤ 2 / 5
  · have hp1e : p₁ = 1 := by classical simp [p₁, pivotProb, h1L]
    have hbp : 0 ≤ pivotPosBudget x₁ := by
      unfold pivotPosBudget; exact div_nonneg (by positivity) (by linarith [hx₁.1])
    have hm₁ := mul_nonneg hu₂₃ hbp
    rw [hp1e] at hm₃ hm₂ ⊢; nlinarith [mul_nonneg hp₂.1 hp₃.1]
  · push Not at h1L
    have hp1e : p₁ = 1 - x₁ := by classical simp [p₁, pivotProb, not_le.mpr h1L]
    have hbp : 1 - p₁ ≤ pivotPosBudget x₁ := by
      rw [hp1e, sub_sub_cancel]; exact self_le_pivotPosBudget h1L.le
    have hm₁ := mul_le_mul_of_nonneg_left hbp hu₂₃
    nlinarith [mul_nonneg (mul_nonneg hp₂.1 hp₃.1) (sub_nonneg.mpr hp₁.2),
      mul_nonneg hp₁.1 (sub_nonneg.mpr hp₂.2), mul_nonneg hp₁.1 (sub_nonneg.mpr hp₃.2),
      mul_nonneg hp₂.1 hp₃.1]

/-- Two-vertex pivot charging inequality (with diagonal variance weight) on any signed edge. -/
theorem two_vertex_term_nonpos (s : Bool) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (if s then 1 - pivotProb s x else pivotProb s x) - pivotPairBudget s x +
      (pivotVarWt s x) ^ 2 * (x * (1 - x)) ≤ 0 := by
  classical cases s
  · simp only [Bool.false_eq_true, ↓reduceIte, pivotProb, pivotPairBudget, pivotVarWt]
    nlinarith [two_mul_one_sub_sq_le_pivotNegBudget hx, hx.1, hx.2]
  · simp only [↓reduceIte, pivotProb, pivotPairBudget, pivotVarWt]
    by_cases hL : x ≤ 2 / 5
    · simp only [hL, ↓reduceIte, sub_self, zero_sub]
      nlinarith [three_sq_le_pivotPosBudget hx.1 hL, sq_nonneg x, hx.1, hx.2]
    · simp only [hL, ↓reduceIte, sub_sub_cancel]
      have hb : x + (3 / 4 : ℝ) ^ 2 * (x * (1 - x)) ≤ pivotPosBudget x := by
        rw [pivotPosBudget, le_div_iff₀ (by linarith [hx.1])]
        nlinarith [hx.1, hx.2, lt_of_not_ge hL]
      linarith

/-- Three-vertex cyclic pivot charging inequality on any signed triangle with feasible Cluster LP
separations $x_1, x_2, x_3 \in [0, 1]$ and triple-join value $y$. -/
theorem triSum_nonpos (s₁ s₂ s₃ : Bool) {x₁ x₂ x₃ y : ℝ}
    (hx₁ : x₁ ∈ Set.Icc (0 : ℝ) 1) (hx₂ : x₂ ∈ Set.Icc (0 : ℝ) 1) (hx₃ : x₃ ∈ Set.Icc (0 : ℝ) 1)
    (hy₁ : y ≤ 1 - x₁) (hy₂ : y ≤ 1 - x₂) (hy₃ : y ≤ 1 - x₃)
    (hl₁₂ : 1 - x₁ - x₂ ≤ y) (hl₁₃ : 1 - x₁ - x₃ ≤ y) (hl₂₃ : 1 - x₂ - x₃ ≤ y) :
    triSum pivotPairBudget s₁ s₂ s₃ x₁ x₂ x₃ y ≤ 0 := by
  have hppn : ∀ {a b c : ℝ}, a ∈ I01 → b ∈ I01 → c ∈ I01 →
      y ≤ 1 - a → y ≤ 1 - b → y ≤ 1 - c → 1 - a - b ≤ y → 1 - a - c ≤ y → 1 - b - c ≤ y →
      triSum pivotPairBudget true true false a b c y ≤ 0 :=
      fun {a b c} ha hb hc hya hyb hyc hab hac hbc ↦ by
    rcases le_total a b with h | h
    · exact triSum_ppn_nonpos ha hb hc h hya hyb hyc hab hac
    · rw [triSum_swap12]
      exact triSum_ppn_nonpos hb ha hc h hyb hya hyc (by linarith) hbc
  cases s₁ <;> cases s₂ <;> cases s₃
  · exact triSum_nnn_nonpos hx₁ hx₂ hx₃
  · rw [triSum_rot]; exact triSum_pnn_nonpos hx₃ hx₁ hx₂
  · rw [triSum_rot, triSum_rot]; exact triSum_pnn_nonpos hx₂ hx₃ hx₁
  · rw [triSum_rot, triSum_rot]; exact hppn hx₂ hx₃ hx₁ hy₂ hy₃ hy₁ hl₂₃ (by linarith) (by linarith)
  · exact triSum_pnn_nonpos hx₁ hx₂ hx₃
  · rw [triSum_rot]; exact hppn hx₃ hx₁ hx₂ hy₃ hy₁ hy₂ (by linarith) (by linarith) hl₁₂
  · exact hppn hx₁ hx₂ hx₃ hy₁ hy₂ hy₃ hl₁₂ hl₁₃ hl₂₃
  · rcases le_total x₁ x₂ with h12 | h21
    · rcases le_total x₂ x₃ with h23 | h32
      · exact triSum_ppp_nonpos hx₁ hx₂ hx₃ h12 h23 hy₁ hy₂ hy₃ hl₁₂
      · rcases le_total x₁ x₃ with h13 | h31
        · rw [triSum_rot, triSum_swap12]
          exact triSum_ppp_nonpos hx₁ hx₃ hx₂ h13 h32 hy₁ hy₃ hy₂ hl₁₃
        · rw [triSum_rot]
          exact triSum_ppp_nonpos hx₃ hx₁ hx₂ h31 h12 hy₃ hy₁ hy₂ (by linarith)
    · rcases le_total x₁ x₃ with h13 | h31
      · rw [triSum_swap12]
        exact triSum_ppp_nonpos hx₂ hx₁ hx₃ h21 h13 hy₂ hy₁ hy₃ (by linarith)
      · rcases le_total x₂ x₃ with h23 | h32
        · rw [triSum_rot, triSum_rot]
          exact triSum_ppp_nonpos hx₂ hx₃ hx₁ h23 h31 hy₂ hy₃ hy₁ hl₂₃
        · rw [triSum_swap12, triSum_rot]
          exact triSum_ppp_nonpos hx₃ hx₂ hx₁ h32 h21 hy₃ hy₂ hy₁ (by linarith)

end HybridRoundingAnalysis

end PaperLib.Optimization.CorrelationClustering
