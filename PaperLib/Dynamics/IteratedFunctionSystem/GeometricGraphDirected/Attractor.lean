module

public import PaperLib.Dynamics.IteratedFunctionSystem.EuclideanSimilarity
public import Mathlib.Data.Matrix.Mul

import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Geometric Graph-Directed Constructions and Attractors

This module develops Mauldin–Williams geometric graph-directed constructions on metric spaces
(and in particular finite-dimensional real inner product spaces):

1. **Directed vertex paths, path compositions, and ratio products**: `Dynamics.IsDirectedPath`,
   `Dynamics.ggdcPathCompose`, `Dynamics.ggdcPathRatio`, concatenation laws, positivity, and
   similarity closure along directed paths.
2. **Geometric graph-directed constructions and weighted adjacency matrices**:
   `Dynamics.IsGeometricGraphDirected` (compact pieces $J_i$ indexed by a vertex type $V$
   with nonempty pairwise disjoint interiors, edge similarities $T_{ij}$ with ratios $t_{ij}$,
   outgoing edge nonemptiness, child containment $T_{ij}(J_j) \subseteq J_i$ with disjoint
   interiors, and strict cycle contraction $\prod t_{i_k i_{k+1}} < 1$; finiteness of $V$ is
   assumed separately in the decay and attractor theorems), together with the parameterized
   weighted adjacency matrix `Dynamics.ggdcWeightMatrix` ($A_{G,\beta}$).
3. **Cycle excision and uniform geometric ratio decay**: simple-cycle peeling shows that every
   directed path $\sigma$ satisfies $\mathrm{ratio}(\sigma) \le C r^{|\sigma|-1}$ with $r < 1$
   (`Dynamics.IsGeometricGraphDirected.exists_pathRatio_decay`).
4. **Graph-directed Hutchinson operator and Mauldin–Williams attractor theorem**: an iterate
   of the graph-directed hyperspace operator `Dynamics.ggdcCompactOp` is a strict contraction,
   yielding existence and uniqueness of the nonempty compact attractor family
   `Dynamics.ggdcAttractor` (`Dynamics.existsUnique_ggdcAttractor`) and the level-$p$ path
   intersection formula `Dynamics.ggdcAttractorUnion_eq_iInter_pathImage`.
5. **Positive and negative non-vacuity witnesses**: a concrete two-vertex binary Cantor GGDC on
   $\mathbb{R}$ (`Dynamics.twoBranchIntervalJ`, `Dynamics.twoBranchIntervalT`,
   `Dynamics.isGeometricGraphDirected_twoBranchInterval`) and a unit-ratio non-contracting
   negative witness (`Dynamics.not_isGeometricGraphDirected_identity`).

## Main declarations

- `Dynamics.IsDirectedPath`, `Dynamics.ggdcPathCompose`, `Dynamics.ggdcPathRatio`:
  finite nonempty directed paths, composed maps, and similarity ratio products.
- `Dynamics.IsGeometricGraphDirected`, `Dynamics.ggdcWeightMatrix`:
  Mauldin–Williams geometric graph-directed constructions and $\beta$-weighted adjacency matrices.
- `Dynamics.IsGeometricGraphDirected.exists_pathRatio_decay`,
  `Dynamics.IsGeometricGraphDirected.exists_contracting_iterate`:
  uniform geometric decay of path scaling ratios from cycle contraction.
- `Dynamics.ggdcAttractor`, `Dynamics.ggdcAttractorUnion`,
  `Dynamics.existsUnique_ggdcAttractor`, `Dynamics.ggdcAttractor_eq_biUnion`,
  `Dynamics.ggdcAttractor_subset`, `Dynamics.ggdcAttractor_eq_iInter_pathImage`,
  `Dynamics.ggdcAttractorUnion_eq_iInter_pathImage`:
  unique nonempty compact attractor family and path-intersection formula.
- `Dynamics.isGeometricGraphDirected_twoBranchInterval`,
  `Dynamics.not_isGeometricGraphDirected_identity`: positive and negative witnesses on $\mathbb{R}$.

## Source correspondence

- R. D. Mauldin and S. C. Williams, *Hausdorff dimension in graph directed constructions*,
  Trans. Amer. Math. Soc. 309 (1988), no. 2, 811–829, Theorem 1.
-/

@[expose] public section

namespace Dynamics

open Set Filter TopologicalSpace Metric
open scoped BigOperators NNReal

/-! ### 1. Directed paths, compositions, and ratio products -/

section DirectedPaths

variable {V E : Type*}

/-- A nonempty finite list `σ : List V` is a directed path for edge relation `adj` if `σ ≠ []`
and consecutive elements are related by `adj`. -/
def IsDirectedPath (adj : V → V → Prop) (σ : List V) : Prop :=
  σ ≠ [] ∧ List.IsChain adj σ

/-- Definitional equality for `Dynamics.IsDirectedPath`. -/
lemma isDirectedPath_def (adj : V → V → Prop) (σ : List V) :
    IsDirectedPath adj σ = (σ ≠ [] ∧ List.IsChain adj σ) :=
  rfl

/-- Characterization of `Dynamics.IsDirectedPath`. -/
@[simp, grind =]
lemma isDirectedPath_iff {adj : V → V → Prop} {σ : List V} :
    IsDirectedPath adj σ ↔ σ ≠ [] ∧ List.IsChain adj σ :=
  Iff.rfl

lemma IsDirectedPath.ne_nil {adj : V → V → Prop} {σ : List V} (h : IsDirectedPath adj σ) :
    σ ≠ [] :=
  h.1

lemma IsDirectedPath.isChain {adj : V → V → Prop} {σ : List V} (h : IsDirectedPath adj σ) :
    List.IsChain adj σ :=
  h.2

lemma isDirectedPath_singleton (adj : V → V → Prop) (v : V) : IsDirectedPath adj [v] :=
  ⟨List.cons_ne_nil _ _, List.isChain_singleton v⟩

lemma IsDirectedPath.cons {adj : V → V → Prop} {u : V} {σ : List V}
    (h : IsDirectedPath adj σ) (hadj : adj u (σ.head h.ne_nil)) :
    IsDirectedPath adj (u :: σ) := by
  cases σ with
  | nil => exact absurd rfl h.ne_nil
  | cons v t =>
    exact ⟨List.cons_ne_nil _ _, List.isChain_cons_cons.mpr ⟨hadj, h.isChain⟩⟩

lemma IsDirectedPath.tail {adj : V → V → Prop} {u v : V} {t : List V}
    (h : IsDirectedPath adj (u :: v :: t)) :
    IsDirectedPath adj (v :: t) :=
  ⟨List.cons_ne_nil _ _, (List.isChain_cons_cons.mp h.isChain).2⟩

lemma IsDirectedPath.head_adj {adj : V → V → Prop} {u v : V} {t : List V}
    (h : IsDirectedPath adj (u :: v :: t)) : adj u v :=
  (List.isChain_cons_cons.mp h.isChain).1

lemma IsDirectedPath.append_singleton {adj : V → V → Prop} {σ : List V}
    (h : IsDirectedPath adj σ) {w : V} (hadj : adj (σ.getLast h.ne_nil) w) :
    IsDirectedPath adj (σ ++ [w]) := by
  refine ⟨List.append_ne_nil_of_right_ne_nil σ (List.cons_ne_nil _ _), ?_⟩
  refine List.IsChain.append h.isChain (List.isChain_singleton w) fun x hx y hy ↦ ?_
  rw [List.getLast?_eq_some_getLast h.ne_nil, Option.mem_some_iff] at hx
  rw [List.head?_cons, Option.mem_some_iff] at hy
  exact hx ▸ hy ▸ hadj

lemma IsDirectedPath.dropLast {adj : V → V → Prop} {u v : V} {t : List V}
    (h : IsDirectedPath adj (u :: v :: t)) :
    IsDirectedPath adj (u :: v :: t).dropLast := by
  have hlen : 0 < (u :: v :: t).dropLast.length := by simp
  refine ⟨List.ne_nil_of_length_pos hlen, ?_⟩
  rw [List.dropLast_eq_take]
  exact h.isChain.take _

lemma IsDirectedPath.getLast_dropLast_adj {adj : V → V → Prop} {u v : V} {t : List V}
    (h : IsDirectedPath adj (u :: v :: t)) :
    adj ((u :: v :: t).dropLast.getLast (IsDirectedPath.dropLast h).ne_nil)
      ((u :: v :: t).getLast (List.cons_ne_nil _ _)) := by
  have hlen : (u :: v :: t).length ≥ 2 := by simp
  have hchain := List.isChain_iff_getElem.mp h.isChain ((u :: v :: t).length - 2) (by omega)
  have h1 : ((u :: v :: t).dropLast.getLast (IsDirectedPath.dropLast h).ne_nil) =
      (u :: v :: t)[(u :: v :: t).length - 2] := by
    simp only [List.dropLast_eq_take, List.getLast_eq_getElem]
    rw [List.getElem_take]
    congr 1
    simp
  have h2 : (u :: v :: t).getLast (List.cons_ne_nil _ _) =
      (u :: v :: t)[(u :: v :: t).length - 2 + 1] := by
    rw [List.getLast_eq_getElem]
    congr 1
  rw [h1, h2]
  exact hchain

/-- Composed map $T_{\sigma(0)\sigma(1)} \circ \dots \circ T_{\sigma(p-1)\sigma(p)}$ along a
finite vertex list `σ`. Empty and singleton lists act as the identity. -/
def ggdcPathCompose (T : V → V → E → E) : List V → E → E
  | [] => id
  | [_] => id
  | u :: v :: w => T u v ∘ ggdcPathCompose T (v :: w)

lemma ggdcPathCompose_def (T : V → V → E → E) (σ : List V) :
    ggdcPathCompose T σ = match σ with
      | [] => id
      | [_] => id
      | u :: v :: w => T u v ∘ ggdcPathCompose T (v :: w) := by
  cases σ with
  | nil => rfl
  | cons _ t => cases t <;> rfl

@[simp, grind =]
lemma ggdcPathCompose_nil (T : V → V → E → E) : ggdcPathCompose T [] = id := rfl

@[simp, grind =]
lemma ggdcPathCompose_singleton (T : V → V → E → E) (v : V) :
    ggdcPathCompose T [v] = id := rfl

@[simp, grind =]
lemma ggdcPathCompose_cons_cons (T : V → V → E → E) (u v : V) (w : List V) :
    ggdcPathCompose T (u :: v :: w) = T u v ∘ ggdcPathCompose T (v :: w) := rfl

lemma ggdcPathCompose_append_singleton (T : V → V → E → E) :
    ∀ (σ : List V) (w : V) (h : σ ≠ []),
      ggdcPathCompose T (σ ++ [w]) = ggdcPathCompose T σ ∘ T (σ.getLast h) w
  | [], _, h => absurd rfl h
  | [_], _, _ => rfl
  | u :: v :: t, w, _ => by
    simp only [List.cons_append, ggdcPathCompose_cons_cons, List.getLast_cons_cons]
    rw [← List.cons_append, ggdcPathCompose_append_singleton T (v :: t) w (List.cons_ne_nil _ _),
      Function.comp_assoc]

lemma ggdcPathCompose_append_cons (T : V → V → E → E) (σ₁ : List V) (x : V) (σ₂ : List V) :
    ggdcPathCompose T (σ₁ ++ x :: σ₂) =
      ggdcPathCompose T (σ₁ ++ [x]) ∘ ggdcPathCompose T (x :: σ₂) := by
  induction σ₁ with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b t' =>
      simp only [List.cons_append, ggdcPathCompose_cons_cons] at ih ⊢
      rw [ih, Function.comp_assoc]

/-- Product of edge ratios $\prod_{r=0}^{p-1} t_{\sigma(r)\sigma(r+1)}$ along a finite vertex
list `σ`. Empty and singleton lists have ratio `1`. -/
def ggdcPathRatio (t : V → V → ℝ) : List V → ℝ
  | [] => 1
  | [_] => 1
  | u :: v :: w => t u v * ggdcPathRatio t (v :: w)

lemma ggdcPathRatio_def (t : V → V → ℝ) (σ : List V) :
    ggdcPathRatio t σ = match σ with
      | [] => 1
      | [_] => 1
      | u :: v :: w => t u v * ggdcPathRatio t (v :: w) := by
  cases σ with
  | nil => rfl
  | cons _ t' => cases t' <;> rfl

@[simp, grind =]
lemma ggdcPathRatio_nil (t : V → V → ℝ) : ggdcPathRatio t [] = 1 := rfl

@[simp, grind =]
lemma ggdcPathRatio_singleton (t : V → V → ℝ) (v : V) : ggdcPathRatio t [v] = 1 := rfl

@[simp, grind =]
lemma ggdcPathRatio_cons_cons (t : V → V → ℝ) (u v : V) (w : List V) :
    ggdcPathRatio t (u :: v :: w) = t u v * ggdcPathRatio t (v :: w) := rfl

lemma ggdcPathRatio_append_singleton (t : V → V → ℝ) :
    ∀ (σ : List V) (w : V) (h : σ ≠ []),
      ggdcPathRatio t (σ ++ [w]) = ggdcPathRatio t σ * t (σ.getLast h) w
  | [], _, h => absurd rfl h
  | [_], _, _ => by simp
  | u :: v :: s, w, _ => by
    simp only [List.cons_append, ggdcPathRatio_cons_cons, List.getLast_cons_cons]
    rw [← List.cons_append, ggdcPathRatio_append_singleton t (v :: s) w (List.cons_ne_nil _ _),
      mul_assoc]

lemma ggdcPathRatio_append_cons (t : V → V → ℝ) (σ₁ : List V) (x : V) (σ₂ : List V) :
    ggdcPathRatio t (σ₁ ++ x :: σ₂) =
      ggdcPathRatio t (σ₁ ++ [x]) * ggdcPathRatio t (x :: σ₂) := by
  induction σ₁ with
  | nil => simp
  | cons a s ih =>
    cases s with
    | nil => simp
    | cons b s' =>
      simp only [List.cons_append, ggdcPathRatio_cons_cons] at ih ⊢
      rw [ih, mul_assoc]

lemma ggdcPathRatio_pos {adj : V → V → Prop} {t : V → V → ℝ}
    (ht : ∀ i j : V, adj i j → 0 < t i j) :
    ∀ {σ : List V}, IsDirectedPath adj σ → 0 < ggdcPathRatio t σ
  | [], h => absurd rfl h.ne_nil
  | [_], _ => zero_lt_one
  | u :: v :: _, h =>
    mul_pos (ht u v h.head_adj) (ggdcPathRatio_pos ht h.tail)

lemma isSimilarity_ggdcPathCompose [PseudoMetricSpace E] {adj : V → V → Prop}
    {T : V → V → E → E} {t : V → V → ℝ}
    (hsim : ∀ i j : V, adj i j → IsSimilarity (t i j) (T i j)) :
    ∀ {σ : List V}, IsDirectedPath adj σ →
      IsSimilarity (ggdcPathRatio t σ) (ggdcPathCompose T σ)
  | [], h => absurd rfl h.ne_nil
  | [_], _ => isSimilarity_id
  | u :: v :: _, h =>
    (hsim u v h.head_adj).comp (isSimilarity_ggdcPathCompose hsim h.tail)

end DirectedPaths

/-! ### 2. Geometric graph-directed constructions and weighted adjacency matrices -/

section GGDCDefinition

variable {V E : Type*}

/-- A *geometric graph-directed construction* (`IsGeometricGraphDirected`) on a vertex type `V`
and metric space `E` consists of (finiteness of `V` is passed separately where needed):
1. compact vertex pieces `J i` with nonempty pairwise disjoint interiors;
2. similarity maps `T i j` with ratios `t i j` on directed edges `adj i j`;
3. at least one outgoing edge from every vertex;
4. containment `T i j '' J j ⊆ J i` and pairwise disjoint child interiors for each vertex;
5. strict cycle contraction: every nonempty directed cycle has similarity ratio product `< 1`. -/
def IsGeometricGraphDirected [MetricSpace E] (adj : V → V → Prop) (T : V → V → E → E)
    (t : V → V → ℝ) (J : V → Set E) : Prop :=
  (∀ i : V, IsCompact (J i) ∧ (interior (J i)).Nonempty) ∧
    (Pairwise fun i j : V ↦ Disjoint (interior (J i)) (interior (J j))) ∧
    (∀ i j : V, adj i j → IsSimilarity (t i j) (T i j)) ∧
    (∀ i : V, ∃ j : V, adj i j) ∧
    (∀ i j : V, adj i j → T i j '' J j ⊆ J i) ∧
    (∀ i : V, Pairwise fun j₁ j₂ : {j : V // adj i j} ↦
      Disjoint (interior (T i j₁.1 '' J j₁.1)) (interior (T i j₂.1 '' J j₂.1))) ∧
    (∀ (v : V) (w : List V), IsDirectedPath adj (v :: (w ++ [v])) →
      ggdcPathRatio t (v :: (w ++ [v])) < 1)

/-- Definitional equality for `Dynamics.IsGeometricGraphDirected`. -/
lemma isGeometricGraphDirected_def [MetricSpace E] (adj : V → V → Prop) (T : V → V → E → E)
    (t : V → V → ℝ) (J : V → Set E) :
    IsGeometricGraphDirected adj T t J =
      ((∀ i : V, IsCompact (J i) ∧ (interior (J i)).Nonempty) ∧
        (Pairwise fun i j : V ↦ Disjoint (interior (J i)) (interior (J j))) ∧
        (∀ i j : V, adj i j → IsSimilarity (t i j) (T i j)) ∧
        (∀ i : V, ∃ j : V, adj i j) ∧
        (∀ i j : V, adj i j → T i j '' J j ⊆ J i) ∧
        (∀ i : V, Pairwise fun j₁ j₂ : {j : V // adj i j} ↦
          Disjoint (interior (T i j₁.1 '' J j₁.1)) (interior (T i j₂.1 '' J j₂.1))) ∧
        (∀ (v : V) (w : List V), IsDirectedPath adj (v :: (w ++ [v])) →
          ggdcPathRatio t (v :: (w ++ [v])) < 1)) :=
  rfl

/-- Characterization of `Dynamics.IsGeometricGraphDirected`. -/
lemma isGeometricGraphDirected_iff [MetricSpace E] {adj : V → V → Prop}
    {T : V → V → E → E} {t : V → V → ℝ} {J : V → Set E} :
    IsGeometricGraphDirected adj T t J ↔
      (∀ i : V, IsCompact (J i) ∧ (interior (J i)).Nonempty) ∧
        (Pairwise fun i j : V ↦ Disjoint (interior (J i)) (interior (J j))) ∧
        (∀ i j : V, adj i j → IsSimilarity (t i j) (T i j)) ∧
        (∀ i : V, ∃ j : V, adj i j) ∧
        (∀ i j : V, adj i j → T i j '' J j ⊆ J i) ∧
        (∀ i : V, Pairwise fun j₁ j₂ : {j : V // adj i j} ↦
          Disjoint (interior (T i j₁.1 '' J j₁.1)) (interior (T i j₂.1 '' J j₂.1))) ∧
        (∀ (v : V) (w : List V), IsDirectedPath adj (v :: (w ++ [v])) →
          ggdcPathRatio t (v :: (w ++ [v])) < 1) :=
  Iff.rfl

namespace IsGeometricGraphDirected

variable [MetricSpace E] {adj : V → V → Prop} {T : V → V → E → E} {t : V → V → ℝ} {J : V → Set E}

lemma isCompact (h : IsGeometricGraphDirected adj T t J) (i : V) : IsCompact (J i) :=
  (h.1 i).1

lemma interior_nonempty (h : IsGeometricGraphDirected adj T t J) (i : V) :
    (interior (J i)).Nonempty :=
  (h.1 i).2

lemma nonempty (h : IsGeometricGraphDirected adj T t J) (i : V) : (J i).Nonempty :=
  (h.interior_nonempty i).mono interior_subset

lemma pairwise_disjoint_interior (h : IsGeometricGraphDirected adj T t J) :
    Pairwise fun i j : V ↦ Disjoint (interior (J i)) (interior (J j)) :=
  h.2.1

lemma isSimilarity (h : IsGeometricGraphDirected adj T t J) {i j : V} (hij : adj i j) :
    IsSimilarity (t i j) (T i j) :=
  h.2.2.1 i j hij

lemma ratio_pos (h : IsGeometricGraphDirected adj T t J) {i j : V} (hij : adj i j) : 0 < t i j :=
  (h.isSimilarity hij).pos

lemma exists_edge (h : IsGeometricGraphDirected adj T t J) (i : V) : ∃ j : V, adj i j :=
  h.2.2.2.1 i

lemma image_subset (h : IsGeometricGraphDirected adj T t J) {i j : V} (hij : adj i j) :
    T i j '' J j ⊆ J i :=
  h.2.2.2.2.1 i j hij

lemma pairwise_disjoint_child_interior (h : IsGeometricGraphDirected adj T t J) (i : V) :
    Pairwise fun j₁ j₂ : {j : V // adj i j} ↦
      Disjoint (interior (T i j₁.1 '' J j₁.1)) (interior (T i j₂.1 '' J j₂.1)) :=
  h.2.2.2.2.2.1 i

lemma cycle_ratio_lt_one (h : IsGeometricGraphDirected adj T t J) {v : V} {w : List V}
    (hc : IsDirectedPath adj (v :: (w ++ [v]))) : ggdcPathRatio t (v :: (w ++ [v])) < 1 :=
  h.2.2.2.2.2.2 v w hc

end IsGeometricGraphDirected

/-- The $\beta$-weighted adjacency matrix $A_{G, \beta} = \{t_{ij}^\beta\}_{i,j \in V}$ (with
entry $0$ whenever there is no edge `adj i j`). Using an explicit `if adj i j` guard avoids
the $0^0 = 1$ totalization at $\beta = 0$. -/
noncomputable def ggdcWeightMatrix (adj : V → V → Prop) (t : V → V → ℝ) (β : ℝ) :
    Matrix V V ℝ := by
  classical
  exact Matrix.of fun i j ↦ if adj i j then (t i j) ^ β else 0

lemma ggdcWeightMatrix_def (adj : V → V → Prop) (t : V → V → ℝ) (β : ℝ) :
    ggdcWeightMatrix adj t β = by
      classical
      exact Matrix.of fun i j ↦ if adj i j then (t i j) ^ β else 0 :=
  rfl

@[simp, grind =]
lemma ggdcWeightMatrix_apply (adj : V → V → Prop) (t : V → V → ℝ) (β : ℝ) (i j : V)
    [Decidable (adj i j)] :
    ggdcWeightMatrix adj t β i j = if adj i j then (t i j) ^ β else 0 := by
  classical
  simp [ggdcWeightMatrix]

lemma ggdcWeightMatrix_nonneg {adj : V → V → Prop} {t : V → V → ℝ}
    (ht : ∀ i j : V, adj i j → 0 ≤ t i j) (β : ℝ) (i j : V) :
    0 ≤ ggdcWeightMatrix adj t β i j := by
  classical
  rw [ggdcWeightMatrix_apply]
  split_ifs with h
  · exact Real.rpow_nonneg (ht i j h) β
  · exact le_rfl

end GGDCDefinition

/-! ### 3. Cycle excision and uniform geometric ratio decay -/

section ContractionDecay

variable {V E : Type*}

private lemma exists_simple_cycle_split {L : List V} (hnot : ¬ L.Nodup) :
    ∃ (p mid q : List V) (x : V),
      L = p ++ x :: (mid ++ x :: q) ∧ (x :: mid).Nodup := by
  induction L with
  | nil => exact absurd List.nodup_nil hnot
  | cons a t ih =>
    by_cases ht : t.Nodup
    · have ha : a ∈ t := by
        by_contra hna
        exact hnot (List.nodup_cons.mpr ⟨hna, ht⟩)
      obtain ⟨mid, q, rfl⟩ := List.append_of_mem ha
      have hmid_nd : mid.Nodup :=
        ht.sublist (List.sublist_append_left mid (a :: q))
      have ha_mid : a ∉ mid := fun ham ↦ by
        rw [List.nodup_append] at ht
        exact ht.2.2 a ham a List.mem_cons_self rfl
      exact ⟨[], mid, q, a, rfl, List.nodup_cons.mpr ⟨ha_mid, hmid_nd⟩⟩
    · obtain ⟨p, mid, q, x, heq, hnd⟩ := ih ht
      exact ⟨a :: p, mid, q, x, by rw [heq]; rfl, hnd⟩

private lemma isDirectedPath_split_cycle {adj : V → V → Prop} {p mid q : List V} {x : V}
    (h : IsDirectedPath adj (p ++ x :: (mid ++ x :: q))) :
    IsDirectedPath adj (p ++ x :: q) ∧ IsDirectedPath adj (x :: (mid ++ [x])) := by
  have h1 : IsDirectedPath adj (p ++ [x]) := by
    have hpre : IsDirectedPath adj ((p ++ [x]) ++ (mid ++ x :: q)) := by
      simpa [List.append_assoc] using h
    refine ⟨List.append_ne_nil_of_right_ne_nil p (List.cons_ne_nil _ _), ?_⟩
    exact hpre.isChain.prefix (List.prefix_append _ _)
  have h2 : IsDirectedPath adj (x :: q) := by
    have hsuf : IsDirectedPath adj ((p ++ x :: mid) ++ (x :: q)) := by
      simpa [List.append_assoc] using h
    refine ⟨List.cons_ne_nil _ _, ?_⟩
    exact hsuf.isChain.suffix (List.suffix_append _ _)
  have hpath_rem : IsDirectedPath adj (p ++ x :: q) := by
    refine ⟨List.append_ne_nil_of_right_ne_nil p (List.cons_ne_nil _ _), ?_⟩
    have ha := h1.isChain
    have hb := h2.isChain
    cases q with
    | nil => simpa using ha
    | cons y q' =>
      have hadj : adj x y := (List.isChain_cons_cons.mp hb).1
      have htail : List.IsChain adj (y :: q') := (List.isChain_cons_cons.mp hb).2
      have hcon := List.IsChain.append ha htail fun a ha' b hb' ↦ by
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
          List.getLast?_singleton, Option.mem_some_iff] at ha'
        rw [List.head?_cons, Option.mem_some_iff] at hb'
        exact ha' ▸ hb' ▸ hadj
      simpa [List.append_assoc] using hcon
  have hcyc : IsDirectedPath adj (x :: (mid ++ [x])) := by
    have htail : IsDirectedPath adj (x :: (mid ++ x :: q)) :=
      ⟨List.cons_ne_nil _ _, h.isChain.suffix (List.suffix_append _ _)⟩
    have hpre : x :: (mid ++ [x]) <+: x :: (mid ++ x :: q) :=
      ⟨q, by simp [List.append_assoc]⟩
    exact ⟨List.cons_ne_nil _ _, htail.isChain.prefix hpre⟩
  exact ⟨hpath_rem, hcyc⟩

private lemma ratio_split_via_nodup_and_cycles {adj : V → V → Prop} {t : V → V → ℝ}
    (ht_pos : ∀ i j : V, adj i j → 0 < t i j)
    {M : ℝ} (hM_pos : 0 < M)
    (hM_path : ∀ τ : List V, τ.Nodup → IsDirectedPath adj τ → ggdcPathRatio t τ ≤ M)
    {c : ℝ} (hc_pos : 0 ≤ c)
    (hcyc : ∀ (v : V) (w : List V), (v :: w).Nodup →
      IsDirectedPath adj (v :: (w ++ [v])) →
      ggdcPathRatio t (v :: (w ++ [v])) ≤ c ^ ((v :: w).length)) :
    ∀ (k : ℕ) (σ : List V), σ.length = k → IsDirectedPath adj σ →
      ∃ τ : List V, τ.Nodup ∧ IsDirectedPath adj τ ∧ τ.length ≤ σ.length ∧
        ggdcPathRatio t σ ≤ M * c ^ (σ.length - τ.length) := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro σ hlen hpath
    by_cases hnd : σ.Nodup
    · refine ⟨σ, hnd, hpath, le_rfl, ?_⟩
      rw [Nat.sub_self, pow_zero, mul_one]
      exact hM_path σ hnd hpath
    · obtain ⟨p, mid, q, x, heq, hnd_cyc⟩ := exists_simple_cycle_split hnd
      have hsplit : IsDirectedPath adj (p ++ x :: (mid ++ x :: q)) := heq ▸ hpath
      obtain ⟨hrem, hcycle⟩ := isDirectedPath_split_cycle hsplit
      let σ' := p ++ x :: q
      have hlen_lt : σ'.length < k := by
        subst hlen heq
        simp only [σ', List.length_append, List.length_cons]
        omega
      have hlen_eq : σ.length = σ'.length + (x :: mid).length := by
        rw [heq]
        simp only [σ', List.length_append, List.length_cons]
        omega
      obtain ⟨τ, hτ_nd, hτ_path, hτ_len, hτ_bnd⟩ := ih σ'.length hlen_lt σ' rfl hrem
      refine ⟨τ, hτ_nd, hτ_path, hτ_len.trans (by omega), ?_⟩
      have hsub_eq : σ.length - τ.length = (σ'.length - τ.length) + (x :: mid).length := by
        omega
      rw [hsub_eq, pow_add, ← mul_assoc]
      have hratio_eq : ggdcPathRatio t σ =
          ggdcPathRatio t σ' * ggdcPathRatio t (x :: (mid ++ [x])) := by
        rw [heq, ggdcPathRatio_append_cons, ggdcPathRatio_append_cons t p x q]
        have hmid : ggdcPathRatio t (x :: (mid ++ x :: q)) =
            ggdcPathRatio t (x :: (mid ++ [x])) * ggdcPathRatio t (x :: q) := by
          change ggdcPathRatio t ((x :: mid) ++ x :: q) =
            ggdcPathRatio t ((x :: mid) ++ [x]) * ggdcPathRatio t (x :: q)
          exact ggdcPathRatio_append_cons t (x :: mid) x q
        rw [hmid]
        ring
      rw [hratio_eq]
      exact mul_le_mul hτ_bnd (hcyc x mid hnd_cyc hcycle) (ggdcPathRatio_pos ht_pos hcycle).le
        (mul_nonneg hM_pos.le (pow_nonneg hc_pos _))

private lemma exists_finset_nodup_lists [Finite V] :
    ∃ F : Finset (List V), ∀ L : List V, L.Nodup → L ∈ F := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  let n := Fintype.card V
  let allLists : ℕ → Finset (List V) := fun k ↦
    (Finset.univ : Finset (Fin k → V)).image List.ofFn
  refine ⟨(Finset.range (n + 1)).biUnion allLists, fun L hnd ↦ ?_⟩
  refine Finset.mem_biUnion.mpr ⟨L.length, Finset.mem_range.mpr (Nat.lt_succ_of_le
    hnd.length_le_card), ?_⟩
  refine Finset.mem_image.mpr ⟨fun i ↦ L[i], Finset.mem_univ _, ?_⟩
  exact List.ofFn_getElem

/-- **Uniform geometric decay of path scaling ratios** (`Mauldin & Williams 1988, Lemma`):
for any finite GGDC, there exist $C > 0$ and $r \in (0, 1)$ such that every directed path
$\sigma$ satisfies $\mathrm{ratio}(\sigma) \le C\,r^{|\sigma|-1}$. -/
theorem IsGeometricGraphDirected.exists_pathRatio_decay [MetricSpace E] [Finite V]
    {adj : V → V → Prop} {T : V → V → E → E} {t : V → V → ℝ} {J : V → Set E}
    (hG : IsGeometricGraphDirected adj T t J) :
    ∃ C > 0, ∃ r ∈ Set.Ioo (0 : ℝ) 1,
      ∀ {σ : List V}, IsDirectedPath adj σ → ggdcPathRatio t σ ≤ C * r ^ (σ.length - 1) := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  by_cases hV : IsEmpty V
  · refine ⟨1, zero_lt_one, 1 / 2, ⟨by norm_num, by norm_num⟩, fun {σ} hσ ↦ ?_⟩
    cases σ with
    | nil => exact absurd rfl hσ.ne_nil
    | cons v _ => exact False.elim (hV.false v)
  have _ : Nonempty V := not_isEmpty_iff.mp hV
  obtain ⟨F, hF⟩ := exists_finset_nodup_lists (V := V)
  let F_path := F.filter (IsDirectedPath adj)
  have hF_path_ne : F_path.Nonempty := by
    let v₀ := Classical.arbitrary V
    exact ⟨[v₀], Finset.mem_filter.mpr
      ⟨hF [v₀] (List.nodup_singleton v₀), isDirectedPath_singleton adj v₀⟩⟩
  let M : ℝ := F_path.sup' hF_path_ne (ggdcPathRatio t)
  have hM_pos : 0 < M := by
    let v₀ := Classical.arbitrary V
    have hmem : [v₀] ∈ F_path := Finset.mem_filter.mpr
      ⟨hF [v₀] (List.nodup_singleton v₀), isDirectedPath_singleton adj v₀⟩
    have h1 : ggdcPathRatio t [v₀] ≤ M := Finset.le_sup' (ggdcPathRatio t) hmem
    rw [ggdcPathRatio_singleton] at h1
    linarith
  have hM_path : ∀ τ : List V, τ.Nodup → IsDirectedPath adj τ → ggdcPathRatio t τ ≤ M :=
    fun τ hnd hpath ↦
      Finset.le_sup' (ggdcPathRatio t) (Finset.mem_filter.mpr ⟨hF τ hnd, hpath⟩)
  let simpleCyc := F.filter fun L ↦ ∃ v w, L = v :: w ∧ IsDirectedPath adj (v :: (w ++ [v]))
  let rootBound : List V → ℝ := fun L ↦
    if hL : L ≠ [] then
      (ggdcPathRatio t (L ++ [L.head hL])) ^ ((L.length : ℝ)⁻¹)
    else 0
  have hroot_lt : ∀ L ∈ simpleCyc, rootBound L < 1 ∧ 0 < rootBound L := by
    intro L hL
    rcases Finset.mem_filter.mp hL with ⟨_, v, w, rfl, hcyc⟩
    have hne : (v :: w) ≠ [] := List.cons_ne_nil v w
    have hlt1 : ggdcPathRatio t (v :: (w ++ [v])) < 1 := hG.cycle_ratio_lt_one hcyc
    have hpos : 0 < ggdcPathRatio t (v :: (w ++ [v])) :=
      ggdcPathRatio_pos (fun _ _ h ↦ hG.ratio_pos h) hcyc
    have hexp : 0 < ((v :: w).length : ℝ)⁻¹ :=
      inv_pos.mpr (Nat.cast_pos.mpr (List.length_pos_of_ne_nil hne))
    have heq : rootBound (v :: w) =
        (ggdcPathRatio t (v :: (w ++ [v]))) ^ (((v :: w).length : ℝ)⁻¹) := by
      simp [rootBound, hne]
    rw [heq]
    exact ⟨Real.rpow_lt_one hpos.le hlt1 hexp, Real.rpow_pos_of_pos hpos _⟩
  let r : ℝ := if hsc : simpleCyc.Nonempty then max (simpleCyc.sup' hsc rootBound) (1 / 2)
    else 1 / 2
  have hr_mem : r ∈ Set.Ioo (0 : ℝ) 1 := by
    by_cases hsc : simpleCyc.Nonempty
    · have hsup_lt : simpleCyc.sup' hsc rootBound < 1 :=
        (Finset.sup'_lt_iff hsc).mpr fun L hL ↦ (hroot_lt L hL).1
      refine ⟨?_, ?_⟩
      · simp only [r, hsc, ↓reduceDIte, lt_max_iff]
        right; norm_num
      · simp only [r, hsc, ↓reduceDIte, max_lt_iff]
        exact ⟨hsup_lt, by norm_num⟩
    · simp only [r, hsc, ↓reduceDIte, Set.mem_Ioo]
      norm_num
  have hcyc_le : ∀ (v : V) (w : List V), (v :: w).Nodup →
      IsDirectedPath adj (v :: (w ++ [v])) →
      ggdcPathRatio t (v :: (w ++ [v])) ≤ r ^ ((v :: w).length) := by
    intro v w hnd hcyc
    have hmem : v :: w ∈ simpleCyc :=
      Finset.mem_filter.mpr ⟨hF _ hnd, v, w, rfl, hcyc⟩
    have hsc : simpleCyc.Nonempty := ⟨v :: w, hmem⟩
    have hle_sup : rootBound (v :: w) ≤ simpleCyc.sup' hsc rootBound :=
      Finset.le_sup' rootBound hmem
    have hle_r : rootBound (v :: w) ≤ r := by
      simp only [r, hsc, ↓reduceDIte, le_max_iff]
      exact Or.inl hle_sup
    have hpos_val : 0 < ggdcPathRatio t (v :: (w ++ [v])) :=
      ggdcPathRatio_pos (fun _ _ h ↦ hG.ratio_pos h) hcyc
    have heq_root : rootBound (v :: w) =
        (ggdcPathRatio t (v :: (w ++ [v]))) ^ (((v :: w).length : ℝ)⁻¹) := by
      simp [rootBound]
    have hlen_ne : ((v :: w).length : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (List.length_pos_of_ne_nil (List.cons_ne_nil v w)).ne'
    have hpow := pow_le_pow_left₀ (hroot_lt _ hmem).2.le (heq_root ▸ hle_r) (v :: w).length
    have h1 : (ggdcPathRatio t (v :: (w ++ [v])) ^ (((v :: w).length : ℝ)⁻¹)) ^
        (v :: w).length = ggdcPathRatio t (v :: (w ++ [v])) := by
      rw [← Real.rpow_natCast _ (v :: w).length, ← Real.rpow_mul hpos_val.le,
        inv_mul_cancel₀ hlen_ne, Real.rpow_one]
    exact h1 ▸ hpow
  let N := Fintype.card V
  let C := M / r ^ N
  have hC_pos : 0 < C := div_pos hM_pos (pow_pos hr_mem.1 N)
  refine ⟨C, hC_pos, r, hr_mem, fun {σ} hσ ↦ ?_⟩
  obtain ⟨τ, hτ_nd, hτ_path, hτ_len, hτ_bnd⟩ :=
    ratio_split_via_nodup_and_cycles (fun _ _ h ↦ hG.ratio_pos h) hM_pos hM_path
      hr_mem.1.le hcyc_le σ.length σ rfl hσ
  have hτ_pos_len : 1 ≤ τ.length := List.length_pos_of_ne_nil hτ_path.ne_nil
  have hτ_le_N : τ.length ≤ N := hτ_nd.length_le_card
  have hexp_le : σ.length - 1 ≤ (σ.length - τ.length) + N := by omega
  have hpow_le : r ^ ((σ.length - τ.length) + N) ≤ r ^ (σ.length - 1) :=
    pow_le_pow_of_le_one hr_mem.1.le hr_mem.2.le hexp_le
  have hpow_le' : r ^ (σ.length - τ.length) ≤ (1 / r ^ N) * r ^ (σ.length - 1) := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (pow_pos hr_mem.1 N), ← pow_add]
    exact hpow_le
  calc ggdcPathRatio t σ ≤ M * r ^ (σ.length - τ.length) := hτ_bnd
    _ ≤ M * ((1 / r ^ N) * r ^ (σ.length - 1)) :=
        mul_le_mul_of_nonneg_left hpow_le' hM_pos.le
    _ = C * r ^ (σ.length - 1) := by simp only [C]; ring

/-- There exists $m \ge 1$ such that every directed path of length $m + 1$ (i.e. $m$ edges)
has composed similarity ratio strictly less than a common factor $q \in (0, 1)$. -/
theorem IsGeometricGraphDirected.exists_contracting_iterate [MetricSpace E] [Finite V]
    {adj : V → V → Prop} {T : V → V → E → E} {t : V → V → ℝ} {J : V → Set E}
    (hG : IsGeometricGraphDirected adj T t J) :
    ∃ m ≥ 1, ∃ q ∈ Set.Ioo (0 : ℝ) 1,
      ∀ {σ : List V}, IsDirectedPath adj σ → σ.length = m + 1 → ggdcPathRatio t σ ≤ q := by
  obtain ⟨C, hC_pos, r, hr_mem, hdec⟩ := hG.exists_pathRatio_decay
  have htend : Tendsto (fun m : ℕ ↦ C * r ^ m) atTop (nhds 0) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hr_mem.1.le hr_mem.2
    simpa only [mul_zero] using tendsto_const_nhds.mul hpow
  obtain ⟨m₀, hm₀⟩ := (htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
  let m := max m₀ 1
  refine ⟨m, le_max_right _ _, 1 / 2, ⟨by norm_num, by norm_num⟩, fun {σ} hσ hlen ↦ ?_⟩
  have hm_le : C * r ^ m ≤ C * r ^ m₀ :=
    mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hr_mem.1.le hr_mem.2.le (le_max_left m₀ 1)) hC_pos.le
  calc ggdcPathRatio t σ ≤ C * r ^ (σ.length - 1) := hdec hσ
    _ = C * r ^ m := by rw [hlen, Nat.add_sub_cancel]
    _ ≤ C * r ^ m₀ := hm_le
    _ ≤ 1 / 2 := hm₀.le

end ContractionDecay

/-! ### 4. Graph-directed Hutchinson operator and Mauldin–Williams attractor theorem -/

section GGDCAttractor

open scoped Topology

variable {V E : Type*}

/-- The graph-directed hyperspace operator on `V → NonemptyCompacts E`, mapping $(A_i)_{i \in V}$
to $(\bigcup_{ij \in E(G)} T_{ij}(A_j))_{i \in V}$. -/
noncomputable def ggdcCompactOp [Fintype V] [MetricSpace E]
    (adj : V → V → Prop) (T : V → V → E → E) (t : V → V → ℝ)
    (hsim : ∀ i j : V, adj i j → IsSimilarity (t i j) (T i j))
    (hout : ∀ i : V, ∃ j : V, adj i j)
    (A : V → NonemptyCompacts E) : V → NonemptyCompacts E :=
  fun i ↦ by
    classical
    let S : Finset V := Finset.univ.filter (adj i)
    have hSne : S.Nonempty :=
      let ⟨j, hj⟩ := hout i; ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
    refine ⟨⟨⋃ j ∈ S, T i j '' (A j : Set E), ?_⟩, ?_⟩
    · exact S.isCompact_biUnion fun j hj ↦
        (A j).isCompact.image (hsim i j (Finset.mem_filter.mp hj).2).continuous
    · obtain ⟨j₀, hj₀⟩ := hSne
      exact ((A j₀).nonempty.image (T i j₀)).mono
        (subset_biUnion_of_mem (u := fun j ↦ T i j '' (A j : Set E)) hj₀)

@[simp]
lemma coe_ggdcCompactOp [Fintype V] [MetricSpace E]
    (adj : V → V → Prop) (T : V → V → E → E) (t : V → V → ℝ)
    (hsim : ∀ i j : V, adj i j → IsSimilarity (t i j) (T i j))
    (hout : ∀ i : V, ∃ j : V, adj i j)
    (A : V → NonemptyCompacts E) (i : V) :
    (ggdcCompactOp adj T t hsim hout A i : Set E) =
      ⋃ j : {j : V // adj i j}, T i j.1 '' (A j.1 : Set E) := by
  classical
  ext x
  simp [ggdcCompactOp]

private lemma coe_iterate_ggdcCompactOp [Fintype V] [MetricSpace E]
    (adj : V → V → Prop) (T : V → V → E → E) (t : V → V → ℝ)
    (hsim : ∀ i j : V, adj i j → IsSimilarity (t i j) (T i j))
    (hout : ∀ i : V, ∃ j : V, adj i j) :
    ∀ (m : ℕ) (A : V → NonemptyCompacts E) (i : V) (x : E),
      x ∈ ((ggdcCompactOp adj T t hsim hout)^[m] A i : Set E) ↔
        ∃ σ : List V, ∃ hσ : IsDirectedPath adj σ, σ.length = m + 1 ∧ σ.head? = some i ∧
          ∃ y ∈ (A (σ.getLast hσ.ne_nil) : Set E), ggdcPathCompose T σ y = x := by
  intro m
  induction m with
  | zero =>
    intro A i x
    simp only [Function.iterate_zero, id_eq, zero_add, SetLike.mem_coe]
    constructor
    · intro hx
      refine ⟨[i], isDirectedPath_singleton adj i, rfl, rfl, x, hx, rfl⟩
    · rintro ⟨σ, _, hlen, hhead, y, hy, rfl⟩
      rcases List.length_eq_one_iff.mp hlen with ⟨a, rfl⟩
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      simpa using hy
  | succ m ih =>
    intro A i x
    rw [Function.iterate_succ_apply', coe_ggdcCompactOp]
    simp only [mem_iUnion, Subtype.exists]
    constructor
    · rintro ⟨j, hij, z, hz, rfl⟩
      obtain ⟨σ, hpath, hlen, hhead, y, hy, rfl⟩ := (ih A j z).mp hz
      have hne : σ ≠ [] := hpath.ne_nil
      have hhead_eq : σ.head hne = j := by
        cases σ with
        | nil => exact absurd rfl hne
        | cons a _ =>
          simp only [List.head?_cons, Option.some.injEq] at hhead
          exact hhead
      refine ⟨i :: σ, hpath.cons (hhead_eq ▸ hij), by simp [hlen], rfl, y, ?_, ?_⟩
      · simpa [List.getLast_cons hne] using hy
      · cases σ with
        | nil => exact absurd rfl hne
        | cons a _ =>
          simp only [List.head?_cons, Option.some.injEq] at hhead
          subst hhead
          rfl
    · rintro ⟨σ, hpath, hlen, hhead, y, hy, rfl⟩
      cases σ with
      | nil => exact absurd rfl hpath.ne_nil
      | cons a σ' =>
        cases σ' with
        | nil => simp at hlen
        | cons j t' =>
          simp only [List.head?_cons, Option.some.injEq] at hhead
          subst hhead
          refine ⟨j, hpath.head_adj, ggdcPathCompose T (j :: t') y, ?_, rfl⟩
          exact (ih A j _).mpr ⟨j :: t', hpath.tail, by simpa using hlen, rfl, y, hy, rfl⟩

private lemma hausdorffEDist_iterate_ggdcCompactOp_le [Fintype V] [MetricSpace E]
    {adj : V → V → Prop} {T : V → V → E → E} {t : V → V → ℝ} {J : V → Set E}
    (hG : IsGeometricGraphDirected adj T t J)
    {m : ℕ} {q : ℝ}
    (hm : ∀ {σ : List V}, IsDirectedPath adj σ → σ.length = m + 1 → ggdcPathRatio t σ ≤ q) :
    LipschitzWith (Real.toNNReal q) ((ggdcCompactOp adj T t hG.2.2.1 hG.2.2.2.1)^[m]) := by
  intro A B
  let F := ggdcCompactOp adj T t hG.2.2.1 hG.2.2.2.1
  change edist (F^[m] A) (F^[m] B) ≤ ((Real.toNNReal q : ℝ≥0) : ENNReal) * edist A B
  rw [edist_pi_def]
  refine Finset.sup_le fun i _ ↦ ?_
  rw [NonemptyCompacts.edist_eq]
  refine hausdorffEDist_le_of_infEDist ?_ ?_
  · intro x hx
    obtain ⟨σ, hpath, hlen, hhead, y, hyA, rfl⟩ :=
      (coe_iterate_ggdcCompactOp adj T t hG.2.2.1 hG.2.2.2.1 m A i x).mp hx
    let j := σ.getLast hpath.ne_nil
    have hsim := isSimilarity_ggdcPathCompose (fun _ _ h ↦ hG.isSimilarity h) hpath
    have hmap : ggdcPathCompose T σ '' (B j : Set E) ⊆ (F^[m] B i : Set E) := by
      rintro _ ⟨z, hzB, rfl⟩
      exact (coe_iterate_ggdcCompactOp adj T t hG.2.2.1 hG.2.2.2.1 m B i _).mpr
        ⟨σ, hpath, hlen, hhead, z, hzB, rfl⟩
    calc infEDist (ggdcPathCompose T σ y) (F^[m] B i : Set E)
        ≤ infEDist (ggdcPathCompose T σ y) (ggdcPathCompose T σ '' (B j : Set E)) :=
          infEDist_anti hmap
      _ ≤ (Real.toNNReal (ggdcPathRatio t σ) : ENNReal) * infEDist y (B j : Set E) :=
          hsim.lipschitzWith.infEDist_image_le y (B j).nonempty
      _ ≤ (Real.toNNReal q : ENNReal) * edist (A j) (B j) := by
          refine mul_le_mul' ?_ (infEDist_le_hausdorffEDist_of_mem hyA)
          exact ENNReal.coe_le_coe.mpr (Real.toNNReal_mono (hm hpath hlen))
      _ ≤ (Real.toNNReal q : ENNReal) * edist A B :=
          mul_le_mul_right (edist_le_pi_edist A B j) _
  · intro x hx
    obtain ⟨σ, hpath, hlen, hhead, y, hyB, rfl⟩ :=
      (coe_iterate_ggdcCompactOp adj T t hG.2.2.1 hG.2.2.2.1 m B i x).mp hx
    let j := σ.getLast hpath.ne_nil
    have hsim := isSimilarity_ggdcPathCompose (fun _ _ h ↦ hG.isSimilarity h) hpath
    have hmap : ggdcPathCompose T σ '' (A j : Set E) ⊆ (F^[m] A i : Set E) := by
      rintro _ ⟨z, hzA, rfl⟩
      exact (coe_iterate_ggdcCompactOp adj T t hG.2.2.1 hG.2.2.2.1 m A i _).mpr
        ⟨σ, hpath, hlen, hhead, z, hzA, rfl⟩
    calc infEDist (ggdcPathCompose T σ y) (F^[m] A i : Set E)
        ≤ infEDist (ggdcPathCompose T σ y) (ggdcPathCompose T σ '' (A j : Set E)) :=
          infEDist_anti hmap
      _ ≤ (Real.toNNReal (ggdcPathRatio t σ) : ENNReal) * infEDist y (A j : Set E) :=
          hsim.lipschitzWith.infEDist_image_le y (A j).nonempty
      _ ≤ (Real.toNNReal q : ENNReal) * edist (A j) (B j) := by
          refine mul_le_mul' ?_ ?_
          · exact ENNReal.coe_le_coe.mpr (Real.toNNReal_mono (hm hpath hlen))
          · rw [NonemptyCompacts.edist_eq, hausdorffEDist_comm]
            exact infEDist_le_hausdorffEDist_of_mem hyB
      _ ≤ (Real.toNNReal q : ENNReal) * edist A B :=
          mul_le_mul_right (edist_le_pi_edist A B j) _

/-- **Mauldin–Williams Attractor Existence and Uniqueness** (`Mauldin & Williams 1988, Theorem 1`):
for every finite GGDC on a complete metric space $E$, there exists a unique family
$(K_i)_{i \in V}$ of nonempty compact subsets of $E$ satisfying
$K_i = \bigcup_{ij \in E(G)} T_{ij}(K_j)$. -/
theorem existsUnique_ggdcAttractor [Finite V] [MetricSpace E] [CompleteSpace E]
    {adj : V → V → Prop} {T : V → V → E → E} {t : V → V → ℝ} {J : V → Set E}
    (hG : IsGeometricGraphDirected adj T t J) :
    ∃! K : V → NonemptyCompacts E,
      ∀ i : V, (K i : Set E) = ⋃ j : {j : V // adj i j}, T i j.1 '' (K j.1 : Set E) := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  let F := ggdcCompactOp adj T t hG.2.2.1 hG.2.2.2.1
  obtain ⟨m, _, q, hq_mem, hqm⟩ := hG.exists_contracting_iterate
  have hcontr : ContractingWith (Real.toNNReal q) (F^[m]) :=
    ⟨Real.toNNReal_lt_one.mpr hq_mem.2,
      hausdorffEDist_iterate_ggdcCompactOp_le hG hqm⟩
  have hne_pi : Nonempty (V → NonemptyCompacts E) :=
    ⟨fun i ↦ ⟨⟨J i, hG.isCompact i⟩, hG.nonempty i⟩⟩
  let K := hcontr.fixedPoint (F^[m])
  have hFmK : F^[m] K = K := hcontr.fixedPoint_isFixedPt
  have hFK : F K = K := by
    have hcomm : F^[m] (F K) = F K := by
      calc F^[m] (F K) = F (F^[m] K) := (Function.iterate_succ_apply F m K).symm.trans
            (Function.iterate_succ_apply' F m K)
        _ = F K := congrArg F hFmK
    exact hcontr.fixedPoint_unique hcomm
  refine ⟨K, fun i ↦ ?_, fun K' hK' ↦ ?_⟩
  · exact (congr_arg (fun G : V → NonemptyCompacts E ↦ (G i : Set E)) hFK).symm.trans
      (coe_ggdcCompactOp adj T t hG.2.2.1 hG.2.2.2.1 K i)
  · have hFK' : F K' = K' := funext fun i ↦ NonemptyCompacts.ext
      ((coe_ggdcCompactOp adj T t hG.2.2.1 hG.2.2.2.1 K' i).trans (hK' i).symm)
    have hFmK' : F^[m] K' = K' := Function.IsFixedPt.iterate hFK' m
    exact hcontr.fixedPoint_unique hFmK'

/-- Canonical nonempty compact attractor family $(K_i)_{i \in V}$ of a finite GGDC on a complete
metric space $E$. -/
noncomputable def ggdcAttractor [Finite V] [MetricSpace E] [CompleteSpace E]
    {adj : V → V → Prop} {T : V → V → E → E} {t : V → V → ℝ} {J : V → Set E}
    (hG : IsGeometricGraphDirected adj T t J) : V → NonemptyCompacts E :=
  (existsUnique_ggdcAttractor hG).choose

/-- Characterization of `Dynamics.ggdcAttractor`: $K_i = \bigcup_{ij \in E(G)} T_{ij}(K_j)$. -/
theorem ggdcAttractor_eq_biUnion [Finite V] [MetricSpace E] [CompleteSpace E]
    {adj : V → V → Prop} {T : V → V → E → E} {t : V → V → ℝ} {J : V → Set E}
    (hG : IsGeometricGraphDirected adj T t J) (i : V) :
    (ggdcAttractor hG i : Set E) =
      ⋃ j : {j : V // adj i j}, T i j.1 '' (ggdcAttractor hG j.1 : Set E) :=
  (existsUnique_ggdcAttractor hG).choose_spec.1 i

/-- Any fixed family $(K'_i)_{i \in V}$ of nonempty compact sets satisfying
$K'_i = \bigcup_{ij \in E(G)} T_{ij}(K'_j)$ equals `Dynamics.ggdcAttractor hG`. -/
theorem eq_ggdcAttractor_of_eq_biUnion [Finite V] [MetricSpace E] [CompleteSpace E]
    {adj : V → V → Prop} {T : V → V → E → E} {t : V → V → ℝ} {J : V → Set E}
    (hG : IsGeometricGraphDirected adj T t J) {K' : V → NonemptyCompacts E}
    (hK' : ∀ i : V, (K' i : Set E) = ⋃ j : {j : V // adj i j}, T i j.1 '' (K' j.1 : Set E)) :
    K' = ggdcAttractor hG :=
  (existsUnique_ggdcAttractor hG).choose_spec.2 K' hK'

/-- Every attractor piece $K_i$ is contained in its defining compact piece $J_i$
($K_i \subseteq J_i$). -/
theorem ggdcAttractor_subset [Finite V] [MetricSpace E] [CompleteSpace E]
    {adj : V → V → Prop} {T : V → V → E → E} {t : V → V → ℝ} {J : V → Set E}
    (hG : IsGeometricGraphDirected adj T t J) (i : V) :
    (ggdcAttractor hG i : Set E) ⊆ J i := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  let J_comp : V → NonemptyCompacts E := fun j ↦ ⟨⟨J j, hG.isCompact j⟩, hG.nonempty j⟩
  let F := ggdcCompactOp adj T t hG.2.2.1 hG.2.2.2.1
  have hFJ_le : ∀ m : ℕ, ∀ j : V, ((F^[m] J_comp) j : Set E) ⊆ J j := by
    intro m
    induction m with
    | zero => intro j; exact Subset.rfl
    | succ m ih =>
      intro j
      rw [Function.iterate_succ_apply', coe_ggdcCompactOp]
      refine iUnion_subset fun ⟨k, hjk⟩ ↦ ?_
      exact (image_mono (ih k)).trans (hG.image_subset hjk)
  obtain ⟨m, _, q, hq_mem, hqm⟩ := hG.exists_contracting_iterate
  have hcontr : ContractingWith (Real.toNNReal q) (F^[m]) :=
    ⟨Real.toNNReal_lt_one.mpr hq_mem.2,
      hausdorffEDist_iterate_ggdcCompactOp_le hG hqm⟩
  have hne_pi : Nonempty (V → NonemptyCompacts E) := ⟨J_comp⟩
  have htend : Tendsto (fun n ↦ (F^[m])^[n] J_comp) atTop (𝓝 (ggdcAttractor hG)) := by
    have hfix : F^[m] (ggdcAttractor hG) = ggdcAttractor hG := by
      have hFK : F (ggdcAttractor hG) = ggdcAttractor hG := funext fun j ↦ NonemptyCompacts.ext
        ((coe_ggdcCompactOp adj T t hG.2.2.1 hG.2.2.2.1 (ggdcAttractor hG) j).trans
          (ggdcAttractor_eq_biUnion hG j).symm)
      exact Function.IsFixedPt.iterate hFK m
    have hfp : hcontr.fixedPoint (F^[m]) = ggdcAttractor hG :=
      (hcontr.fixedPoint_unique hfix).symm
    rw [← hfp]
    exact hcontr.tendsto_iterate_fixedPoint J_comp
  have htend_i : Tendsto (fun n ↦ ((F^[m])^[n] J_comp) i) atTop (𝓝 (ggdcAttractor hG i)) :=
    (continuous_apply i).tendsto _ |>.comp htend
  intro x hx
  rw [mem_iff_infEDist_zero_of_closed (hG.isCompact i).isClosed]
  have hed : Tendsto (fun n ↦ edist (((F^[m])^[n] J_comp) i) (ggdcAttractor hG i)) atTop (𝓝 0) :=
    ENNReal.tendsto_nhds_zero.mpr fun ε hε ↦
      (EMetric.tendsto_nhds.mp htend_i ε hε).mono fun _ hn ↦ hn.le
  refine le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds hed fun n ↦ ?_) zero_le
  rw [NonemptyCompacts.edist_eq, hausdorffEDist_comm]
  have hsub_n : (((F^[m])^[n] J_comp) i : Set E) ⊆ J i := by
    rw [← Function.iterate_mul]
    exact hFJ_le (m * n) i
  exact (infEDist_anti hsub_n).trans (infEDist_le_hausdorffEDist_of_mem hx)

/-- **Path intersection formula for individual attractor pieces** (`Mauldin & Williams 1988`):
for every $i \in V$,
$K_i = \bigcap_{p=1}^\infty \bigcup_{|\sigma|=p+1, \sigma_0=i} T_\sigma(J_{\sigma_p})$. -/
theorem ggdcAttractor_eq_iInter_pathImage [Finite V] [MetricSpace E] [CompleteSpace E]
    {adj : V → V → Prop} {T : V → V → E → E} {t : V → V → ℝ} {J : V → Set E}
    (hG : IsGeometricGraphDirected adj T t J) (i : V) :
    (ggdcAttractor hG i : Set E) =
      ⋂ p : ℕ, ⋃ σ : {σ : List V // σ.length = p + 2 ∧ σ.head? = some i ∧ IsDirectedPath adj σ},
        ggdcPathCompose T σ.1 '' J (σ.1.getLast σ.2.2.2.ne_nil) := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  let J_comp : V → NonemptyCompacts E := fun j ↦ ⟨⟨J j, hG.isCompact j⟩, hG.nonempty j⟩
  let F := ggdcCompactOp adj T t hG.2.2.1 hG.2.2.2.1
  have hF_eq : ∀ p : ℕ, ((F^[p + 1] J_comp) i : Set E) =
      ⋃ σ : {σ : List V // σ.length = p + 2 ∧ σ.head? = some i ∧ IsDirectedPath adj σ},
        ggdcPathCompose T σ.1 '' J (σ.1.getLast σ.2.2.2.ne_nil) := by
    intro p
    ext x
    rw [coe_iterate_ggdcCompactOp]
    simp only [mem_iUnion, Subtype.exists, J_comp]
    exact ⟨fun ⟨σ, hpath, hlen, hhead, y, hy, heq⟩ ↦ ⟨σ, ⟨hlen, hhead, hpath⟩, y, hy, heq⟩,
      fun ⟨σ, ⟨hlen, hhead, hpath⟩, y, hy, heq⟩ ↦ ⟨σ, hpath, hlen, hhead, y, hy, heq⟩⟩
  have hK_eq_F : ∀ p : ℕ, (ggdcAttractor hG i : Set E) =
      ((F^[p + 1] (ggdcAttractor hG)) i : Set E) := by
    intro p
    have hFK : F (ggdcAttractor hG) = ggdcAttractor hG := funext fun j ↦ NonemptyCompacts.ext
      ((coe_ggdcCompactOp adj T t hG.2.2.1 hG.2.2.2.1 (ggdcAttractor hG) j).trans
        (ggdcAttractor_eq_biUnion hG j).symm)
    rw [Function.IsFixedPt.iterate hFK (p + 1)]
  ext x
  constructor
  · intro hx
    rw [mem_iInter]
    intro p
    rw [← hF_eq p, coe_iterate_ggdcCompactOp]
    have hx' := hx
    rw [hK_eq_F p, coe_iterate_ggdcCompactOp] at hx'
    rcases hx' with ⟨σ, hpath, hlen, hhead, y, hyK, rfl⟩
    exact ⟨σ, hpath, hlen, hhead, y, ggdcAttractor_subset hG _ hyK, rfl⟩
  · intro hx
    rw [mem_iInter] at hx
    obtain ⟨C, hC_pos, r, hr_mem, hdec⟩ := hG.exists_pathRatio_decay
    let d_max := Finset.univ.sup'
      (by have : Nonempty V := ⟨i⟩; exact Finset.univ_nonempty)
      (fun j : V ↦ Metric.diam (J j))
    have hK_dist_le : ∀ p : ℕ,
        infDist x (ggdcAttractor hG i : Set E) ≤ C * d_max * r ^ (p + 1) := by
      intro p
      have hxp := hx p
      rw [← hF_eq p, coe_iterate_ggdcCompactOp] at hxp
      rcases hxp with ⟨σ, hpath, hlen, hhead, y, hyJ, rfl⟩
      let j := σ.getLast hpath.ne_nil
      obtain ⟨z, hzK⟩ := (ggdcAttractor hG j).nonempty
      have hz_mem : ggdcPathCompose T σ z ∈ (ggdcAttractor hG i : Set E) := by
        rw [hK_eq_F p, coe_iterate_ggdcCompactOp]
        exact ⟨σ, hpath, hlen, hhead, z, hzK, rfl⟩
      have hsim := isSimilarity_ggdcPathCompose (fun _ _ h ↦ hG.isSimilarity h) hpath
      have hdist_yz : dist y z ≤ d_max :=
        (Metric.dist_le_diam_of_mem (hG.isCompact j).isBounded hyJ
          (ggdcAttractor_subset hG j hzK)).trans
          (Finset.le_sup' (fun v : V ↦ Metric.diam (J v)) (Finset.mem_univ j))
      calc infDist (ggdcPathCompose T σ y) (ggdcAttractor hG i : Set E)
          ≤ dist (ggdcPathCompose T σ y) (ggdcPathCompose T σ z) :=
            infDist_le_dist_of_mem hz_mem
        _ = ggdcPathRatio t σ * dist y z := hsim.dist_eq y z
        _ ≤ (C * r ^ (p + 1)) * d_max := by
            refine mul_le_mul ?_ hdist_yz dist_nonneg
              (mul_nonneg hC_pos.le (pow_nonneg hr_mem.1.le _))
            have hdec' := hdec hpath
            simpa [hlen] using hdec'
        _ = C * d_max * r ^ (p + 1) := by ring
    have htend0 : Tendsto (fun p : ℕ ↦ C * d_max * r ^ (p + 1)) atTop (𝓝 0) := by
      have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one hr_mem.1.le hr_mem.2).comp
        (tendsto_add_atTop_nat 1)
      have hmul : Tendsto (fun p : ℕ ↦ C * d_max * r ^ (p + 1)) atTop (𝓝 (C * d_max * 0)) :=
        tendsto_const_nhds.mul hpow
      simpa only [mul_zero] using hmul
    have hinf0 : infDist x (ggdcAttractor hG i : Set E) = 0 :=
      le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds htend0 hK_dist_le)
        infDist_nonneg
    refine ((ggdcAttractor hG i).isCompact.isClosed.mem_iff_infDist_zero
      (ggdcAttractor hG i).nonempty).mpr hinf0

/-- The union attractor $K = \bigcup_{i \in V} K_i$ of a geometric graph-directed construction. -/
noncomputable def ggdcAttractorUnion [Finite V] [MetricSpace E] [CompleteSpace E]
    {adj : V → V → Prop} {T : V → V → E → E} {t : V → V → ℝ} {J : V → Set E}
    (hG : IsGeometricGraphDirected adj T t J) : Set E :=
  ⋃ i : V, (ggdcAttractor hG i : Set E)

/-- Characterization of membership in `Dynamics.ggdcAttractorUnion`. -/
@[simp, grind =]
lemma mem_ggdcAttractorUnion_iff [Finite V] [MetricSpace E] [CompleteSpace E]
    {adj : V → V → Prop} {T : V → V → E → E} {t : V → V → ℝ} {J : V → Set E}
    (hG : IsGeometricGraphDirected adj T t J) {x : E} :
    x ∈ ggdcAttractorUnion hG ↔ ∃ i : V, x ∈ (ggdcAttractor hG i : Set E) :=
  mem_iUnion

/-- Every union attractor of a finite GGDC is compact. -/
theorem isCompact_ggdcAttractorUnion [Finite V] [MetricSpace E] [CompleteSpace E]
    {adj : V → V → Prop} {T : V → V → E → E} {t : V → V → ℝ} {J : V → Set E}
    (hG : IsGeometricGraphDirected adj T t J) :
    IsCompact (ggdcAttractorUnion hG) :=
  isCompact_iUnion fun i ↦ (ggdcAttractor hG i).isCompact

private lemma take_ne_nil_of_length {α : Type*} {σ : List α} {k : ℕ}
    (hk : 1 ≤ k) (hσ : k ≤ σ.length) : σ.take k ≠ [] := by
  intro h
  have h0 := congrArg List.length h
  rw [List.length_take, List.length_nil, Nat.min_eq_left hσ] at h0
  omega

private lemma path_mem_prefix [MetricSpace E] {adj : V → V → Prop} {T : V → V → E → E}
    {t : V → V → ℝ} {J : V → Set E} (hG : IsGeometricGraphDirected adj T t J) :
    ∀ (m : ℕ) (p : ℕ) (σ : List V) (hne : σ ≠ []) (hlen : σ.length = (p + m) + 2),
      IsDirectedPath adj σ →
      ggdcPathCompose T σ '' J (σ.getLast hne) ⊆
        ggdcPathCompose T (σ.take (p + 2)) ''
          J ((σ.take (p + 2)).getLast (take_ne_nil_of_length (by omega) (by omega))) := by
  intro m
  induction m with
  | zero =>
    intro p σ hne hlen _
    have htake : σ.take (p + 2) = σ := List.take_of_length_le (by omega)
    simp only [htake]
    exact Subset.rfl
  | succ m ih =>
    intro p σ hne hlen hpath
    have hlen_ge2 : 2 ≤ σ.length := by omega
    rcases σ with _ | ⟨u, _ | ⟨v, l⟩⟩
    · exact absurd rfl hne
    · simp at hlen_ge2
    · have hne_drop : (u :: v :: l).dropLast ≠ [] := (hpath.dropLast).ne_nil
      have hpath_drop : IsDirectedPath adj (u :: v :: l).dropLast := hpath.dropLast
      have hadj_last : adj ((u :: v :: l).dropLast.getLast hne_drop)
          ((u :: v :: l).getLast (List.cons_ne_nil _ _)) :=
        hpath.getLast_dropLast_adj
      have hdrop_eq : (u :: v :: l).dropLast ++ [(u :: v :: l).getLast (List.cons_ne_nil _ _)] =
          u :: v :: l := List.dropLast_append_getLast (List.cons_ne_nil _ _)
      have hcomp_eq : ggdcPathCompose T (u :: v :: l) =
          ggdcPathCompose T (u :: v :: l).dropLast ∘
            T ((u :: v :: l).dropLast.getLast hne_drop)
              ((u :: v :: l).getLast (List.cons_ne_nil _ _)) := by
        conv_lhs => rw [← hdrop_eq]
        exact ggdcPathCompose_append_singleton T _ _ hne_drop
      have hsub_step : ggdcPathCompose T (u :: v :: l) ''
            J ((u :: v :: l).getLast (List.cons_ne_nil _ _)) ⊆
          ggdcPathCompose T ((u :: v :: l).dropLast) ''
            J ((u :: v :: l).dropLast.getLast hne_drop) := by
        rw [hcomp_eq, Set.image_comp]
        exact Set.image_mono (hG.image_subset hadj_last)
      have hlen_drop : (u :: v :: l).dropLast.length = (p + m) + 2 := by
        simp only [List.length_dropLast, List.length_cons] at hlen ⊢
        omega
      have htake_drop : (u :: v :: l).dropLast.take (p + 2) = (u :: v :: l).take (p + 2) := by
        rw [List.dropLast_eq_take, List.take_take]
        congr 1
        simp only [List.length_cons] at hlen ⊢
        omega
      have hih := ih p (u :: v :: l).dropLast hne_drop hlen_drop hpath_drop
      have hsub := hsub_step.trans hih
      simpa only [htake_drop] using hsub

/-- **Path intersection formula for the construction object**
(Mauldin & Williams 1988, Theorem 1):
$K = \bigcap_{p=1}^\infty \bigcup_{\sigma \in G(p)} T_\sigma(J_{\sigma(p)})$. -/
theorem ggdcAttractorUnion_eq_iInter_pathImage [Finite V] [MetricSpace E] [CompleteSpace E]
    {adj : V → V → Prop} {T : V → V → E → E} {t : V → V → ℝ} {J : V → Set E}
    (hG : IsGeometricGraphDirected adj T t J) :
    ggdcAttractorUnion hG =
      ⋂ p : ℕ, ⋃ σ : {σ : List V // σ.length = p + 2 ∧ IsDirectedPath adj σ},
        ggdcPathCompose T σ.1 '' J (σ.1.getLast σ.2.2.ne_nil) := by
  ext x
  constructor
  · intro hx
    rcases mem_ggdcAttractorUnion_iff hG |>.mp hx with ⟨i, hi⟩
    rw [ggdcAttractor_eq_iInter_pathImage hG i, mem_iInter] at hi
    rw [mem_iInter]
    intro p
    rcases mem_iUnion.mp (hi p) with ⟨⟨σ, hlen, _, hpath⟩, hmem⟩
    exact mem_iUnion.mpr ⟨⟨σ, hlen, hpath⟩, hmem⟩
  · intro hx
    rw [mem_iInter] at hx
    classical
    have _ : Fintype V := Fintype.ofFinite V
    have hmem_head : ∃ i : V, ∀ p : ℕ, ∃ σ : List V, ∃ hσ : IsDirectedPath adj σ,
        σ.length = p + 2 ∧ σ.head? = some i ∧
        x ∈ ggdcPathCompose T σ '' J (σ.getLast hσ.ne_nil) := by
      by_contra hnot
      push Not at hnot
      choose P hP using hnot
      let P_max := Finset.univ.sup P
      obtain ⟨⟨σ, hlen, hpath⟩, hxσ⟩ := mem_iUnion.mp (hx P_max)
      have hne : σ ≠ [] := hpath.ne_nil
      let i := σ.head hne
      have hhead : σ.head? = some i := List.head?_eq_some_head hne
      have hPle : P i ≤ P_max := Finset.le_sup (Finset.mem_univ i)
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hPle
      have hlen' : σ.length = (P i + m) + 2 := by rw [hlen, hm]
      have hsub := path_mem_prefix hG m (P i) σ hne hlen' hpath
      have hxtake := hsub hxσ
      have htake_len : (σ.take (P i + 2)).length = P i + 2 := by
        rw [List.length_take, hlen']
        omega
      have htake_head : (σ.take (P i + 2)).head? = some i := by
        cases σ with
        | nil => exact absurd rfl hne
        | cons a l =>
          simp only [List.head?_cons, Option.some.injEq] at hhead
          simp only [List.take_succ_cons, List.head?_cons, hhead]
      have htake_path : IsDirectedPath adj (σ.take (P i + 2)) :=
        ⟨List.ne_nil_of_length_pos (by rw [htake_len]; omega), hpath.isChain.take _⟩
      exact hP i (σ.take (P i + 2)) htake_path htake_len htake_head hxtake
    obtain ⟨i, hi⟩ := hmem_head
    refine mem_ggdcAttractorUnion_iff hG |>.mpr ⟨i, ?_⟩
    rw [ggdcAttractor_eq_iInter_pathImage hG i, mem_iInter]
    intro p
    obtain ⟨σ, hpath, hlen, hhead, hxσ⟩ := hi p
    exact mem_iUnion.mpr ⟨⟨σ, hlen, hhead, hpath⟩, hxσ⟩

end GGDCAttractor

/-! ### 5. Concrete positive and negative witnesses on $\mathbb{R}$ -/

section GGDCWitnesses

/-- Interval pieces $J_0 = [0, 1/3]$ and $J_1 = [2/3, 1]$ on $\mathbb{R}$ for the two-vertex
ternary Cantor GGDC. -/
noncomputable def twoBranchIntervalJ : Fin 2 → Set ℝ
  | 0 => Set.Icc 0 (1 / 3)
  | 1 => Set.Icc (2 / 3) 1

/-- Similarity maps $T_{0 j}(x) = x / 3$ and $T_{1 j}(x) = x / 3 + 2 / 3$ on $\mathbb{R}$. -/
noncomputable def twoBranchIntervalT : Fin 2 → Fin 2 → ℝ → ℝ
  | 0, _, x => x / 3
  | 1, _, x => x / 3 + 2 / 3

/-- Positive witness: `(Fin 2, (fun _ _ ↦ True), twoBranchIntervalT, (fun _ _ ↦ 1/3),
twoBranchIntervalJ)` is a geometric graph-directed construction on $\mathbb{R}$. -/
theorem isGeometricGraphDirected_twoBranchInterval :
    IsGeometricGraphDirected (fun _ _ : Fin 2 ↦ True) twoBranchIntervalT
      (fun _ _ : Fin 2 ↦ (1 / 3 : ℝ)) twoBranchIntervalJ := by
  refine ⟨fun i ↦ ⟨?_, ?_⟩, ?_, fun i j _ ↦ ?_, fun _ ↦ ⟨0, trivial⟩,
    fun i j _ ↦ ?_, fun i ↦ ?_, fun v w _ ↦ ?_⟩
  · fin_cases i <;> exact isCompact_Icc
  · fin_cases i
    · simp only [twoBranchIntervalJ, interior_Icc]
      exact nonempty_Ioo.mpr (by norm_num)
    · simp only [twoBranchIntervalJ, interior_Icc]
      exact nonempty_Ioo.mpr (by norm_num)
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simp only [twoBranchIntervalJ, interior_Icc, Set.disjoint_left]
      intro x hx1 hx2
      linarith [hx1.2, hx2.1]
    · simp only [twoBranchIntervalJ, interior_Icc, Set.disjoint_left]
      intro x hx1 hx2
      linarith [hx1.1, hx2.2]
    · exact absurd rfl hij
  · refine ⟨by norm_num, fun x y ↦ ?_⟩
    fin_cases i <;> simp only [twoBranchIntervalT, Real.dist_eq]
    · have hsub : x / 3 - y / 3 = (1 / 3 : ℝ) * (x - y) := by ring
      rw [hsub, abs_mul, abs_of_nonneg (by positivity)]
    · have hsub : x / 3 + 2 / 3 - (y / 3 + 2 / 3) = (1 / 3 : ℝ) * (x - y) := by ring
      rw [hsub, abs_mul, abs_of_nonneg (by positivity)]
  · rintro _ ⟨y, hy, rfl⟩
    have hy01 : y ∈ Set.Icc (0 : ℝ) 1 := by
      fin_cases j
      · exact ⟨hy.1, hy.2.trans (by norm_num)⟩
      · exact ⟨(by norm_num : (0 : ℝ) ≤ 2 / 3).trans hy.1, hy.2⟩
    fin_cases i <;> simp only [twoBranchIntervalT, twoBranchIntervalJ, Set.mem_Icc] at hy01 ⊢
    · constructor <;> linarith [hy01.1, hy01.2]
    · constructor <;> linarith [hy01.1, hy01.2]
  · intro ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ hne
    have hne' : j₁ ≠ j₂ := fun h ↦ hne (Subtype.ext h)
    rw [Set.disjoint_left]
    intro x hx1 hx2
    have hmem : ∀ (j : Fin 2) (z : ℝ),
        z ∈ interior (twoBranchIntervalT i j '' twoBranchIntervalJ j) →
        match j with
        | 0 => z ≤ 1 / 9 + (if i = 0 then 0 else 2 / 3)
        | 1 => 2 / 9 + (if i = 0 then 0 else 2 / 3) ≤ z := by
      intro j z hz
      obtain ⟨y, hy, rfl⟩ := interior_subset hz
      fin_cases j
      · have hy' : 0 ≤ y ∧ y ≤ 1 / 3 := by simpa [twoBranchIntervalJ] using hy
        fin_cases i
        · change y / 3 ≤ 1 / 9 + 0
          linarith
        · change y / 3 + 2 / 3 ≤ 1 / 9 + 2 / 3
          linarith
      · have hy' : 2 / 3 ≤ y ∧ y ≤ 1 := by simpa [twoBranchIntervalJ] using hy
        fin_cases i
        · change 2 / 9 + 0 ≤ y / 3
          linarith
        · change 2 / 9 + 2 / 3 ≤ y / 3 + 2 / 3
          linarith
    have hm1 := hmem j₁ x hx1
    have hm2 := hmem j₂ x hx2
    fin_cases j₁ <;> fin_cases j₂
    · exact hne' rfl
    · simp only at hm1 hm2; linarith
    · simp only at hm1 hm2; linarith
    · exact hne' rfl
  · have hcyc : ∀ (a : Fin 2) (u : List (Fin 2)),
        ggdcPathRatio (fun _ _ : Fin 2 ↦ (1 / 3 : ℝ)) (a :: (u ++ [v])) ≤ 1 / 3 := by
      intro a u
      induction u generalizing a with
      | nil =>
        simp only [List.nil_append, ggdcPathRatio_cons_cons, ggdcPathRatio_singleton, mul_one]
        exact le_rfl
      | cons b u' ih =>
        simp only [List.cons_append, ggdcPathRatio_cons_cons]
        have ihb := ih b
        nlinarith
    exact (hcyc v w).trans_lt (by norm_num)

/-- Negative witness: constant ratio `1` with identity maps cannot form a GGDC on a finite nonempty
vertex set over a metric space. -/
theorem not_isGeometricGraphDirected_identity {V E : Type*} [MetricSpace E] [Finite V]
    [Nonempty V] (adj : V → V → Prop) (J : V → Set E) :
    ¬ IsGeometricGraphDirected adj (fun _ _ x ↦ x) (fun _ _ ↦ (1 : ℝ)) J := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  intro hG
  let next : V → V := fun v ↦ (hG.exists_edge v).choose
  have hnext : ∀ v : V, adj v (next v) := fun v ↦ (hG.exists_edge v).choose_spec
  let seq : ℕ → V := fun n ↦ next^[n] (Classical.arbitrary V)
  have hlt_card : Fintype.card V < Fintype.card (Fin (Fintype.card V + 1)) := by simp
  obtain ⟨a, b, hab_ne, hab_eq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (Fintype.card V + 1) ↦ seq i.1) hlt_card
  have ha_ne_b : a.1 ≠ b.1 := Fin.val_ne_of_ne hab_ne
  wlog hab : a.1 < b.1 generalizing a b
  · exact this b a hab_ne.symm hab_eq.symm ha_ne_b.symm
      (lt_of_le_of_ne (not_lt.mp hab) ha_ne_b.symm)
  let m := b.1 - a.1
  have hm_pos : 0 < m := Nat.sub_pos_of_lt hab
  have hseq_step : ∀ k : ℕ, adj (seq k) (seq (k + 1)) := fun k ↦ by
    simpa only [seq, Function.iterate_succ_apply'] using hnext (seq k)
  let v := seq a.1
  let w : List V := List.ofFn fun i : Fin (m - 1) ↦ seq (a.1 + i.1 + 1)
  have hpath : IsDirectedPath adj (v :: (w ++ [v])) := by
    let all : List V := List.ofFn fun i : Fin (m + 1) ↦ seq (a.1 + i.1)
    have hall_eq : all = v :: (w ++ [v]) := by
      refine List.ext_getElem ?_ fun k hk1 hk2 ↦ ?_
      · simp [all, w, m]; omega
      · simp only [all, List.getElem_ofFn]
        cases k with
        | zero => simp [v]
        | succ k' =>
          by_cases hklt : k' < w.length
          · rw [List.getElem_cons_succ, List.getElem_append_left hklt]
            simp only [w, List.getElem_ofFn]
            have hidx : a.1 + k' + 1 = a.1 + (k' + 1) := by omega
            rw [hidx]
          · rw [List.getElem_cons_succ, List.getElem_append_right (Nat.le_of_not_lt hklt)]
            have hlen_w : w.length = m - 1 := List.length_ofFn
            have hlen_all : all.length = m + 1 := List.length_ofFn
            have hk1' : k' < m := by
              rw [hlen_all] at hk1
              omega
            have hge : m - 1 ≤ k' := by
              rw [← hlen_w]
              exact Nat.le_of_not_lt hklt
            have hk_m1 : k' = m - 1 := by omega
            have hk_eq : k' - w.length = 0 := by rw [hlen_w, hk_m1, Nat.sub_self]
            simp only [hk_eq, List.getElem_singleton, v]
            have hkb : a.1 + (k' + 1) = b.1 := by
              rw [hk_m1]
              dsimp [m]
              omega
            rw [hkb, hab_eq]
    rw [← hall_eq]
    refine ⟨List.ne_nil_of_length_pos (by simp [all]), ?_⟩
    rw [List.isChain_iff_getElem]
    intro k hk
    simp only [all, List.getElem_ofFn]
    have hidx : a.1 + (k + 1) = a.1 + k + 1 := by omega
    rw [hidx]
    exact hseq_step (a.1 + k)
  have hlt := hG.cycle_ratio_lt_one hpath
  have hone : ∀ L : List V, ggdcPathRatio (fun _ _ : V ↦ (1 : ℝ)) L = 1 := fun L ↦ by
    induction L with
    | nil => rfl
    | cons x t ih =>
      cases t with
      | nil => rfl
      | cons y s =>
        rw [ggdcPathRatio_cons_cons, one_mul]
        exact ih
  rw [hone] at hlt
  linarith

end GGDCWitnesses

end Dynamics

