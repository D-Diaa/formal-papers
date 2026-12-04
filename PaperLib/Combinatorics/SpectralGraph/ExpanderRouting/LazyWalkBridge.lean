module

public import PaperLib.Combinatorics.ExpanderRouting.Basic
public import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import CslibFrontier.Foundations.Combinatorics.Expander.Lazy
import CslibFrontier.Foundations.Combinatorics.Expander.SimpleGraph
import CslibFrontier.Foundations.Combinatorics.Expander.Walk
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.LocalLemma
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Lazy Random-Walk Bridges and Bundle-LLL Path Selection on Edge Expanders

This module develops two probabilistic routing primitives on finite regular edge expanders:

1. **Graph BFS balls (`PaperLib.ExpanderRouting.graphBall`)**: closed hop-radius balls
   `graphBall G u r`, their characterization by walks of length at most `r`, symmetry, triangle
   inequality, and the `(d + 1) ^ r` volume bound on `d`-regular graphs.
2. **Lazy random-walk bridges (`PaperLib.ExpanderRouting.exists_lazy_walk_bridge`)**: given a
   finite `d`-regular `β`-edge-expander `G` (`2 ≤ d`, `0 < β`, `3 ≤ |V|`), constructs the `t`-step
   lazy walk kernel `P t u v` with mixing gap `γ = β ^ 2 / (4 d ^ 2)`, mixing horizon
   `T = ⌈2 log |V| / γ⌉₊`, and a bridge distribution `bridge x y : PMF (G.Path x y)` supported on
   simple paths of length at most `2 * T` whose expected traversal count on any edge
   `s(u, v) ∈ G.edgeFinset` is bounded by
   `(1 / d) * ∑ t < T, (P t x u + P t x v + P t y u + P t y v)`.
3. **Bundle sampling and symmetric Lovász Local Lemma rounding
   (`PaperLib.ExpanderRouting.exists_paths_of_pmf_family_lll`)**: converts an independent family of
   hop-bounded simple-path distributions into a deterministic simple-path selection with bounded
   edge congestion by first drawing bundles of size `r = ⌈4 log |V| / μ⌉₊` via Chernoff
   concentration and then selecting one path per commodity via the symmetric Lovász Local Lemma.

## Main declarations

- `PaperLib.ExpanderRouting.graphBall`, `PaperLib.ExpanderRouting.mem_graphBall_zero`,
  `PaperLib.ExpanderRouting.mem_graphBall_succ`, `PaperLib.ExpanderRouting.mem_graphBall_self`,
  `PaperLib.ExpanderRouting.graphBall_mono`,
  `PaperLib.ExpanderRouting.mem_graphBall_iff_exists_walk`,
  `PaperLib.ExpanderRouting.mem_graphBall_symm`, `PaperLib.ExpanderRouting.mem_graphBall_trans`,
  `PaperLib.ExpanderRouting.card_graphBall_le`.
- `PaperLib.ExpanderRouting.exists_lazy_walk_bridge`.
- `PaperLib.ExpanderRouting.exists_paths_of_pmf_family_lll`.

## References

- A. Z. Broder, A. M. Frieze, and E. Upfal, *Static and Dynamic Path Selection on Expander Graphs:
  A Random Walk Approach*, Random Structures & Algorithms **14** (1999), no. 1, 87--109.
- S. Hoory, N. Linial, and A. Wigderson, *Expander graphs and their applications*, Bull. Amer.
  Math. Soc. (N.S.) **43** (2006), no. 4, 439--561.
- N. Alon and J. H. Spencer, *The Probabilistic Method*, 4th ed., Wiley, 2016.
-/

public section

open Finset SimpleGraph
open scoped BigOperators

namespace PaperLib.ExpanderRouting

/-! ### 1. Closed BFS Balls in Finite Simple Graphs -/

section GraphBalls

/-- The closed hop-radius ball `graphBall G u r` around vertex `u` in `G`: all vertices reachable
from `u` by a walk of length at most `r`. -/
def graphBall {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u : V) : ℕ → Finset V
  | 0 => {u}
  | r + 1 =>
    graphBall G u r ∪ (graphBall G u r).biUnion (fun w ↦ G.neighborFinset w)

/-- The radius-`0` ball around `u` is the singleton `{u}`. -/
@[simp]
theorem mem_graphBall_zero {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v : V} :
    v ∈ graphBall G u 0 ↔ v = u := by
  simp [graphBall]

/-- Recursive membership characterization for `graphBall G u (r + 1)`. -/
theorem mem_graphBall_succ {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v : V} {r : ℕ} :
    v ∈ graphBall G u (r + 1) ↔
      v ∈ graphBall G u r ∨ ∃ w ∈ graphBall G u r, G.Adj w v := by
  simp [graphBall, SimpleGraph.mem_neighborFinset]

/-- Every vertex belongs to its own closed ball of any radius. -/
theorem mem_graphBall_self {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) (r : ℕ) :
    u ∈ graphBall G u r := by
  induction r with
  | zero => exact mem_graphBall_zero.mpr rfl
  | succ r ih => exact mem_graphBall_succ.mpr (Or.inl ih)

/-- Closed balls are monotone in the radius. -/
theorem graphBall_mono {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    graphBall G u r₁ ⊆ graphBall G u r₂ := by
  induction h with
  | refl => exact Subset.rfl
  | @step m _ ih => exact ih.trans fun v hv ↦ mem_graphBall_succ.mpr (Or.inl hv)

/-- A vertex `v` belongs to `graphBall G u r` if and only if there is a walk from `u` to `v` of
length at most `r`. -/
theorem mem_graphBall_iff_exists_walk {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} {r : ℕ} :
    v ∈ graphBall G u r ↔ ∃ p : G.Walk u v, p.length ≤ r := by
  induction r generalizing v with
  | zero =>
    constructor
    · intro hv
      rcases mem_graphBall_zero.mp hv with rfl
      exact ⟨Walk.nil, le_rfl⟩
    · rintro ⟨p, hp⟩
      rcases Walk.eq_of_length_eq_zero (Nat.le_zero.mp hp) with rfl
      exact mem_graphBall_zero.mpr rfl
  | succ r ih =>
    constructor
    · intro hv
      rcases mem_graphBall_succ.mp hv with hv' | ⟨w, hw, hadj⟩
      · obtain ⟨p, hp⟩ := ih.mp hv'
        exact ⟨p, hp.trans (Nat.le_succ r)⟩
      · obtain ⟨p, hp⟩ := ih.mp hw
        exact ⟨p.concat hadj, by simpa [Walk.length_concat] using Nat.succ_le_succ hp⟩
    · rintro ⟨p, hp⟩
      by_cases hle : p.length ≤ r
      · exact mem_graphBall_succ.mpr (Or.inl (ih.mpr ⟨p, hle⟩))
      · have hrev : p.reverse.length = p.length := Walk.length_reverse p
        cases hq : p.reverse with
        | nil =>
          simp [hq] at hrev
          omega
        | @cons _ w _ hadj q =>
          have hqlen : q.length ≤ r := by
            have : q.length + 1 = p.length := by simpa [hq] using hrev
            omega
          refine mem_graphBall_succ.mpr (Or.inr ⟨w, ih.mpr ⟨q.reverse, ?_⟩, hadj.symm⟩)
          simpa [Walk.length_reverse] using hqlen

/-- Closed ball membership is symmetric in the two vertices. -/
theorem mem_graphBall_symm {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v : V} {r : ℕ} :
    v ∈ graphBall G u r ↔ u ∈ graphBall G v r := by
  simp only [mem_graphBall_iff_exists_walk]
  exact ⟨fun ⟨p, hp⟩ ↦ ⟨p.reverse, by simpa using hp⟩,
    fun ⟨p, hp⟩ ↦ ⟨p.reverse, by simpa using hp⟩⟩

/-- Triangle inequality for closed balls. -/
theorem mem_graphBall_trans {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v w : V} {r₁ r₂ : ℕ}
    (huv : v ∈ graphBall G u r₁) (hvw : w ∈ graphBall G v r₂) :
    w ∈ graphBall G u (r₁ + r₂) := by
  obtain ⟨p, hp⟩ := mem_graphBall_iff_exists_walk.mp huv
  obtain ⟨q, hq⟩ := mem_graphBall_iff_exists_walk.mp hvw
  exact mem_graphBall_iff_exists_walk.mpr ⟨p.append q, by simpa using Nat.add_le_add hp hq⟩

/-- On a `d`-regular graph, every closed ball of radius `r` has size at most `(d + 1) ^ r`. -/
theorem card_graphBall_le {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) (u : V) (r : ℕ) :
    #(graphBall G u r) ≤ (d + 1) ^ r := by
  induction r with
  | zero => simp [graphBall]
  | succ r ih =>
    have hbi : #((graphBall G u r).biUnion (fun w ↦ G.neighborFinset w)) ≤
        #(graphBall G u r) * d := by
      calc
        #((graphBall G u r).biUnion (fun w ↦ G.neighborFinset w))
          ≤ ∑ w ∈ graphBall G u r, #(G.neighborFinset w) := card_biUnion_le
        _ = ∑ _w ∈ graphBall G u r, d :=
            sum_congr rfl fun w _ ↦ by rw [G.card_neighborFinset_eq_degree, hreg w]
        _ = #(graphBall G u r) * d := by rw [sum_const, smul_eq_mul]
    calc
      #(graphBall G u (r + 1))
        ≤ #(graphBall G u r) + #((graphBall G u r).biUnion (fun w ↦ G.neighborFinset w)) :=
          card_union_le _ _
      _ ≤ #(graphBall G u r) + #(graphBall G u r) * d := Nat.add_le_add_left hbi _
      _ = #(graphBall G u r) * (d + 1) := by ring
      _ ≤ (d + 1) ^ r * (d + 1) := Nat.mul_le_mul_right _ ih
      _ = (d + 1) ^ (r + 1) := by rw [pow_succ]

end GraphBalls

/-! ### 2. Lazy Random-Walk Mixing Kernel and Bridge Distributions -/

section LazyWalkBridge

private lemma card_edgeBoundaryFinset_eq_card_interedges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    #(G.edgeBoundaryFinset S) = #(G.interedges S Sᶜ) := by
  symm
  refine Finset.card_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_
  · intro p hp
    obtain ⟨h1, h2, hadj⟩ := G.mem_interedges_iff.mp hp
    exact sym2_mem_edgeBoundaryFinset_iff.mpr ⟨hadj, Or.inl ⟨h1, Finset.mem_compl.mp h2⟩⟩
  · intro p hp q hq heq
    obtain ⟨hp1, hp2, _⟩ := G.mem_interedges_iff.mp hp
    obtain ⟨hq1, hq2, _⟩ := G.mem_interedges_iff.mp hq
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exact absurd (h1 ▸ hp1) (Finset.mem_compl.mp hq2)
  · intro e he
    induction e using Sym2.inductionOn with
    | _ u v =>
      obtain ⟨hadj, (⟨hu, hv⟩ | ⟨hv, hu⟩)⟩ := sym2_mem_edgeBoundaryFinset_iff.mp he
      · exact ⟨(u, v), G.mk_mem_interedges_iff.mpr ⟨hu, Finset.mem_compl.mpr hv, hadj⟩, rfl⟩
      · exact ⟨(v, u), G.mk_mem_interedges_iff.mpr ⟨hv, Finset.mem_compl.mpr hu, hadj.symm⟩,
          Sym2.eq_swap⟩

/-- Convert a `t`-step lazy walk on a simple rotation map `R` into a `G`-walk of length at most `t`
by dropping self-loops. -/
private def lazyWalkToWalk {V : Type*} {d : ℕ} {G : SimpleGraph V}
    (R : Cslib.RotationMap V (Fin d)) (hR : R.IsSimple) (hRG : R.toSimpleGraph = G) :
    ∀ {t : ℕ} (u : V) (k : Fin t → Fin d ⊕ Fin d), G.Walk u (R.lazy.walkAt (u, k) t)
  | 0, u, _ => Walk.nil
  | t + 1, u, k =>
    match hk0 : k 0 with
    | Sum.inl i =>
      have hadj : G.Adj u (R.neighbor u i) := hRG ▸ hR.toSimpleGraph_adj_iff.mpr ⟨i, rfl⟩
      have hstep : R.lazy.walkAt (R.neighbor u i, Fin.tail k) t =
          R.lazy.walkAt (u, k) (t + 1) := by
        rw [← R.neighbor_lazy_inl u i, ← R.lazy.walkAt_cons_succ u (.inl i) (Fin.tail k) t,
          ← hk0, Fin.cons_self_tail]
      (Walk.cons hadj (lazyWalkToWalk R hR hRG (R.neighbor u i) (Fin.tail k))).copy rfl hstep
    | Sum.inr i =>
      have hstep : R.lazy.walkAt (u, Fin.tail k) t = R.lazy.walkAt (u, k) (t + 1) := by
        conv_lhs => rw [← R.neighbor_lazy_inr u i]
        rw [← R.lazy.walkAt_cons_succ u (.inr i) (Fin.tail k) t, ← hk0, Fin.cons_self_tail]
      (lazyWalkToWalk R hR hRG u (Fin.tail k)).copy rfl hstep

private lemma lazyWalkToWalk_length_le {V : Type*} {d : ℕ} {G : SimpleGraph V}
    (R : Cslib.RotationMap V (Fin d)) (hR : R.IsSimple) (hRG : R.toSimpleGraph = G) :
    ∀ {t : ℕ} (u : V) (k : Fin t → Fin d ⊕ Fin d),
      (lazyWalkToWalk R hR hRG u k).length ≤ t
  | 0, _, _ => le_rfl
  | t + 1, u, k => by
    unfold lazyWalkToWalk
    split
    · simpa [Walk.length_copy] using
        Nat.succ_le_succ (lazyWalkToWalk_length_le R hR hRG (R.neighbor u _) (Fin.tail k))
    · simpa [Walk.length_copy] using
        (lazyWalkToWalk_length_le R hR hRG u (Fin.tail k)).trans (Nat.le_succ t)

private lemma lazyWalkToWalk_edges_count {V : Type*} [DecidableEq V] {d : ℕ} {G : SimpleGraph V}
    (R : Cslib.RotationMap V (Fin d)) (hR : R.IsSimple) (hRG : R.toSimpleGraph = G)
    {u₀ v₀ : V} {j_uv j_vu : Fin d}
    (huv : R.neighbor u₀ j_uv = v₀) (hvu : R.neighbor v₀ j_vu = u₀) :
    ∀ {t : ℕ} (u : V) (k : Fin t → Fin d ⊕ Fin d),
      (lazyWalkToWalk R hR hRG u k).edges.count s(u₀, v₀) =
        #{i : Fin t | R.lazy.walkDart (u, k) i = (u₀, (Sum.inl j_uv : Fin d ⊕ Fin d))} +
          #{i : Fin t | R.lazy.walkDart (u, k) i = (v₀, (Sum.inl j_vu : Fin d ⊕ Fin d))}
  | 0, _, _ => by simp [lazyWalkToWalk]
  | t + 1, u, k => by
    let q₁ : V × (Fin d ⊕ Fin d) := (u₀, Sum.inl j_uv)
    let q₂ : V × (Fin d ⊕ Fin d) := (v₀, Sum.inl j_vu)
    have hsplit (q : V × (Fin d ⊕ Fin d)) (a : Fin d ⊕ Fin d) (ha : k 0 = a) (w : V)
        (hw : R.lazy.neighbor u a = w) :
        #{i : Fin (t + 1) | R.lazy.walkDart (u, k) i = q} =
          (if (u, a) = q then 1 else 0) +
            #{i : Fin t | R.lazy.walkDart (w, Fin.tail k) i = q} := by
      subst hw
      simp only [Finset.card_filter, Fin.sum_univ_succ]
      congr 1
      · simp [Cslib.RotationMap.walkDart, ha]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hd : R.lazy.walkDart (u, k) i.succ =
            R.lazy.walkDart (R.lazy.neighbor u a, Fin.tail k) i := by
          conv_lhs => rw [← Fin.cons_self_tail k, ha]
          exact R.lazy.walkDart_cons_succ u a (Fin.tail k) i
        rw [hd]
    unfold lazyWalkToWalk
    split
    · rename_i j hj
      rw [Walk.edges_copy, Walk.edges_cons, List.count_cons,
        lazyWalkToWalk_edges_count R hR hRG huv hvu (R.neighbor u j) (Fin.tail k),
        hsplit (u₀, Sum.inl j_uv) (Sum.inl j) hj (R.neighbor u j) (R.neighbor_lazy_inl u j),
        hsplit (v₀, Sum.inl j_vu) (Sum.inl j) hj (R.neighbor u j) (R.neighbor_lazy_inl u j)]
      have hne : u₀ ≠ v₀ := huv ▸ (hR.neighbor_ne u₀ j_uv).symm
      have h1 : (s(u, R.neighbor u j) == s(u₀, v₀)) = true ↔
          (u, (Sum.inl j : Fin d ⊕ Fin d)) = q₁ ∨ (u, (Sum.inl j : Fin d ⊕ Fin d)) = q₂ := by
        simp only [q₁, q₂, beq_iff_eq, Sym2.eq_iff, Prod.mk.injEq, Sum.inl.injEq]
        constructor
        · rintro (⟨rfl, h2⟩ | ⟨rfl, h2⟩)
          · exact Or.inl ⟨rfl, hR.neighbor_injective u (h2.trans huv.symm)⟩
          · exact Or.inr ⟨rfl, hR.neighbor_injective u (h2.trans hvu.symm)⟩
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact Or.inl ⟨rfl, huv⟩
          · exact Or.inr ⟨rfl, hvu⟩
      have hq_ne : q₁ ≠ q₂ := fun h ↦ hne (congrArg Prod.fst h)
      have hq_ne' : (u₀, (Sum.inl j_uv : Fin d ⊕ Fin d)) ≠ (v₀, Sum.inl j_vu) := hq_ne
      by_cases hL : (u, (Sum.inl j : Fin d ⊕ Fin d)) = q₁
      · have hb : (s(u, R.neighbor u j) == s(u₀, v₀)) = true := h1.mpr (Or.inl hL)
        have hL' : (u, (Sum.inl j : Fin d ⊕ Fin d)) = (u₀, Sum.inl j_uv) := hL
        simp only [hL', hq_ne', hb, ↓reduceIte]
        omega
      · by_cases hR' : (u, (Sum.inl j : Fin d ⊕ Fin d)) = q₂
        · have hb : (s(u, R.neighbor u j) == s(u₀, v₀)) = true := h1.mpr (Or.inr hR')
          have hR'' : (u, (Sum.inl j : Fin d ⊕ Fin d)) = (v₀, Sum.inl j_vu) := hR'
          simp only [hR'', hq_ne'.symm, hb, ↓reduceIte]
          omega
        · have hb : (s(u, R.neighbor u j) == s(u₀, v₀)) = false :=
            Bool.eq_false_iff.mpr fun h ↦ (h1.mp h).elim hL hR'
          have hL' : (u, (Sum.inl j : Fin d ⊕ Fin d)) ≠ (u₀, Sum.inl j_uv) := hL
          have hR'' : (u, (Sum.inl j : Fin d ⊕ Fin d)) ≠ (v₀, Sum.inl j_vu) := hR'
          simp only [hL', hR'', hb, ↓reduceIte, Bool.false_eq_true]
          omega
    · rename_i j hj
      rw [Walk.edges_copy,
        lazyWalkToWalk_edges_count R hR hRG huv hvu u (Fin.tail k),
        hsplit (u₀, Sum.inl j_uv) (Sum.inr j) hj u (R.neighbor_lazy_inr u j),
        hsplit (v₀, Sum.inl j_vu) (Sum.inr j) hj u (R.neighbor_lazy_inr u j)]
      simp only [Prod.mk.injEq, reduceCtorEq, and_false, ↓reduceIte, zero_add]

private lemma toPath_edges_count_le {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u v : V} (p : G.Walk u v) (e : Sym2 V) :
    p.toPath.1.edges.count e ≤ p.edges.count e := by
  by_cases he : e ∈ p.bypass.edges
  · have h1 : p.bypass.edges.count e = 1 :=
      List.count_eq_one_of_mem p.bypass_isPath.isTrail.edges_nodup he
    have h2 : 1 ≤ p.edges.count e :=
      Nat.succ_le_of_lt (List.count_pos_iff.mpr (Walk.edges_bypass_subset_edges p he))
    simpa [Walk.toPath, h1] using h2
  · simp [Walk.toPath, List.count_eq_zero.mpr he]

private lemma card_filter_lazy_walk_dart {V D : Type*} [Finite V] [DecidableEq V]
    [Fintype D] [DecidableEq D] (W : Cslib.RotationMap V D) {L : ℕ} (i : Fin L)
    (x y : V) (q : V × D) :
    #{k : Fin L → D | W.walkAt (x, k) L = y ∧ W.walkDart (x, k) i = q} =
      #{r : Fin i → D | W.walkAt (q.1, r) i = x} *
        #{s : Fin (L - (i + 1)) → D | W.walkAt ((W.rot q).1, s) (L - (i + 1)) = y} := by
  let _ : Fintype V := Fintype.ofFinite V
  let P_pred : V × D → (Fin i → D) → Prop := fun q' r ↦ q' = q ∧ W.walkAt (q.1, r) i = x
  let Q_pred : V × D → (Fin (L - (i + 1)) → D) → Prop :=
    fun q' s ↦ W.walkAt ((W.rot q').1, s) (L - (i + 1)) = y
  have hsplit := W.card_filter_splitWalk i P_pred Q_pred
  have hrhs : ∑ q' : V × D, #{r : Fin i → D | P_pred q' r} *
        #{s : Fin (L - (i + 1)) → D | Q_pred q' s} =
      #{r : Fin i → D | W.walkAt (q.1, r) i = x} *
        #{s : Fin (L - (i + 1)) → D | W.walkAt ((W.rot q).1, s) (L - (i + 1)) = y} := by
    rw [Finset.sum_eq_single q]
    · simp [P_pred, Q_pred]
    · intro q' _ hq'
      simp [P_pred, hq']
    · intro hq
      exact absurd (Finset.mem_univ q) hq
  rw [← hrhs, ← hsplit]
  refine Finset.card_bij (fun k _ ↦ (x, k)) ?_ (fun _ _ _ _ h ↦ (Prod.mk.inj h).2) ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    rcases hk with ⟨hend, hdart⟩
    have hback : W.walkAt (q.1, ((W.pow i).rot (x, Fin.take i i.isLt.le k)).2) i = x := by
      have hfst : ((W.pow i).rot (x, Fin.take i i.isLt.le k)).1 = q.1 := by
        rw [W.fst_rot_pow_take (x, k) i.isLt.le, ← W.walkDart_fst, hdart]
      have hpair : (q.1, ((W.pow i).rot (x, Fin.take i i.isLt.le k)).2) =
          (W.pow i).rot (x, Fin.take i i.isLt.le k) := Prod.ext hfst.symm rfl
      rw [hpair, W.walkAt_rot_pow_take (x, k) i.isLt.le le_rfl, Nat.sub_self, W.walkAt_zero]
    have hfwd : W.walkAt ((W.rot (W.walkDart (x, k) i)).1, (W.walkDrop (x, k) (i + 1)).2)
        (L - (i + 1)) = y := by
      have hfst : (W.rot (W.walkDart (x, k) i)).1 = (W.walkDrop (x, k) (i + 1)).1 := by
        rw [W.fst_rot_walkDart, W.walkDrop_fst]
      have hpair : ((W.rot (W.walkDart (x, k) i)).1, (W.walkDrop (x, k) (i + 1)).2) =
          W.walkDrop (x, k) (i + 1) := Prod.ext hfst rfl
      rw [hpair, W.walkAt_walkDrop, Nat.add_sub_of_le i.isLt, hend]
    exact ⟨⟨hdart, hback⟩, hfwd⟩
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, P_pred, Q_pred] at hp
    rcases hp with ⟨⟨hdart, hback⟩, hfwd⟩
    have hp1 : p.1 = x := by
      have hfst : ((W.pow i).rot (p.1, Fin.take i i.isLt.le p.2)).1 = q.1 := by
        rw [W.fst_rot_pow_take p i.isLt.le, ← W.walkDart_fst, hdart]
      have hpair : (q.1, ((W.pow i).rot (p.1, Fin.take i i.isLt.le p.2)).2) =
          (W.pow i).rot (p.1, Fin.take i i.isLt.le p.2) := Prod.ext hfst.symm rfl
      rw [hpair, W.walkAt_rot_pow_take p i.isLt.le le_rfl, Nat.sub_self, W.walkAt_zero] at hback
      exact hback
    have hpend : W.walkAt p L = y := by
      have hfst : (W.rot (W.walkDart p i)).1 = (W.walkDrop p (i + 1)).1 := by
        rw [W.fst_rot_walkDart, W.walkDrop_fst]
      have hpair : ((W.rot (W.walkDart p i)).1, (W.walkDrop p (i + 1)).2) =
          W.walkDrop p (i + 1) := Prod.ext hfst rfl
      rw [hpair, W.walkAt_walkDrop, Nat.add_sub_of_le i.isLt] at hfwd
      exact hfwd
    refine ⟨p.2, ?_, Prod.ext hp1.symm rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hp1, Prod.mk.eta]
    exact ⟨hpend, hdart⟩

private noncomputable def uniformFinsetPMF {α : Type*} [Fintype α] [DecidableEq α]
    (s : Finset α) (hs : s.Nonempty) : PMF α :=
  PMF.ofFintype (fun a ↦ if a ∈ s then (#s : ENNReal)⁻¹ else 0) (by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hs.card_pos.ne')
      (ENNReal.natCast_ne_top _))

private lemma uniformFinsetPMF_apply {α : Type*} [Fintype α] [DecidableEq α]
    (s : Finset α) (hs : s.Nonempty) (a : α) :
    uniformFinsetPMF s hs a = if a ∈ s then (#s : ENNReal)⁻¹ else 0 :=
  rfl

private lemma mem_support_uniformFinsetPMF_iff {α : Type*} [Fintype α] [DecidableEq α]
    (s : Finset α) (hs : s.Nonempty) (a : α) :
    a ∈ (uniformFinsetPMF s hs).support ↔ a ∈ s := by
  rw [PMF.mem_support_iff, uniformFinsetPMF_apply]
  by_cases ha : a ∈ s
  · simp [ha, ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)]
  · simp [ha]

private lemma bridge_edge_hit_bound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d T : ℕ} (hd : 2 ≤ d)
    (R : Cslib.RotationMap V (Fin d)) (hR : R.IsSimple) (hRG : R.toSimpleGraph = G)
    (P : ℕ → V → V → ℝ)
    (hP_eq : ∀ t u v, P t u v =
      (#{k : Fin t → Fin d ⊕ Fin d | R.lazy.walkAt (u, k) t = v} : ℝ) /
        ((Fintype.card (Fin d ⊕ Fin d) : ℝ) ^ t))
    (hP_nn : ∀ t u v, 0 ≤ P t u v)
    (hP_symm : ∀ t u v, P t u v = P t v u)
    (hP_ge_T : ∀ t ≥ T, ∀ u v, 2 / (3 * (Fintype.card V : ℝ)) ≤ P t u v ∧
      P t u v ≤ 4 / (3 * (Fintype.card V : ℝ)))
    (hn_pos : (0 : ℝ) < (Fintype.card V : ℝ))
    (x y u v : V) (hadj : G.Adj u v)
    (hS_ne : (Finset.univ.filter fun k : Fin (2 * T) → Fin d ⊕ Fin d ↦
      R.lazy.walkAt (x, k) (2 * T) = y).Nonempty)
    (pathOf : (Fin (2 * T) → Fin d ⊕ Fin d) → G.Path x y)
    (hpathOf : ∀ (k : Fin (2 * T) → Fin d ⊕ Fin d) (hk : R.lazy.walkAt (x, k) (2 * T) = y),
      pathOf k = ((lazyWalkToWalk R hR hRG x k).copy rfl hk).toPath) :
    ∑ p : G.Path x y,
        ((uniformFinsetPMF (Finset.univ.filter fun k : Fin (2 * T) → Fin d ⊕ Fin d ↦
            R.lazy.walkAt (x, k) (2 * T) = y) hS_ne).map pathOf p).toReal *
          (p.1.edges.count s(u, v) : ℝ) ≤
      (1 / (d : ℝ)) * ∑ t ∈ Finset.range T, (P t x u + P t x v + P t y u + P t y v) := by
  classical
  let D' := Fin d ⊕ Fin d
  let W : Cslib.RotationMap V D' := R.lazy
  let S_xy : Finset (Fin (2 * T) → D') :=
    Finset.univ.filter (fun k ↦ W.walkAt (x, k) (2 * T) = y)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcardD' : Fintype.card D' = 2 * d := by
    simp [D', Fintype.card_sum, Fintype.card_fin, two_mul]
  have hcardD'_pos : (0 : ℝ) < (Fintype.card D' : ℝ) := by
    rw [hcardD']
    positivity
  obtain ⟨j_uv, hj_uv⟩ := hR.toSimpleGraph_adj_iff.mp (hRG.symm ▸ hadj)
  obtain ⟨j_vu, hj_vu⟩ := hR.toSimpleGraph_adj_iff.mp (hRG.symm ▸ hadj.symm)
  let q₁ : V × D' := (u, Sum.inl j_uv)
  let q₂ : V × D' := (v, Sum.inl j_vu)
  have hrot1 : (W.rot q₁).1 = v := by
    change (R.lazy.rot (u, .inl j_uv)).1 = v
    rw [R.rot_lazy_inl]
    exact hj_uv
  have hrot2 : (W.rot q₂).1 = u := by
    change (R.lazy.rot (v, .inl j_vu)).1 = u
    rw [R.rot_lazy_inl]
    exact hj_vu
  have hexp_bridge : ∑ p : G.Path x y,
      ((uniformFinsetPMF S_xy hS_ne).map pathOf p).toReal * (p.1.edges.count s(u, v) : ℝ) ≤
      (1 / (#S_xy : ℝ)) * ∑ k ∈ S_xy,
        ((lazyWalkToWalk R hR hRG x k).edges.count s(u, v) : ℝ) := by
    have hmap_sum : ∑ p : G.Path x y,
        ((uniformFinsetPMF S_xy hS_ne).map pathOf p).toReal * (p.1.edges.count s(u, v) : ℝ) =
        (1 / (#S_xy : ℝ)) * ∑ k ∈ S_xy, ((pathOf k).1.edges.count s(u, v) : ℝ) := by
      have hpt : ∀ p : G.Path x y,
          ((uniformFinsetPMF S_xy hS_ne).map pathOf p).toReal =
            ∑ k ∈ S_xy, if p = pathOf k then 1 / (#S_xy : ℝ) else 0 := by
        intro p
        rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
        · rw [← Finset.sum_subset (Finset.subset_univ S_xy)]
          · refine Finset.sum_congr rfl fun k hk ↦ ?_
            rw [uniformFinsetPMF_apply, ite_eq_left hk]
            split_ifs <;> simp [one_div]
          · intro k _ hk
            rw [uniformFinsetPMF_apply, ite_eq_right hk]
            simp
        · intro k _
          split_ifs
          · exact PMF.apply_ne_top _ _
          · exact ENNReal.zero_ne_top
      simp_rw [hpt, Finset.sum_mul]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_eq_single (pathOf k)]
      · simp
      · intro p _ hp; simp [hp]
      · intro hp; exact absurd (Finset.mem_univ (pathOf k)) hp
    rw [hmap_sum]
    gcongr with k hk
    have hwk : W.walkAt (x, k) (2 * T) = y := (Finset.mem_filter.mp hk).2
    rw [hpathOf k hwk]
    exact_mod_cast (toPath_edges_count_le _ s(u, v)).trans_eq (by rw [Walk.edges_copy])
  have hcount_sum : ∑ k ∈ S_xy, ((lazyWalkToWalk R hR hRG x k).edges.count s(u, v) : ℝ) =
      ∑ i : Fin (2 * T),
        ((#{k : Fin (2 * T) → D' |
            W.walkAt (x, k) (2 * T) = y ∧ W.walkDart (x, k) i = q₁} : ℝ) +
         (#{k : Fin (2 * T) → D' |
            W.walkAt (x, k) (2 * T) = y ∧ W.walkDart (x, k) i = q₂} : ℝ)) := by
    have hpt : ∀ k ∈ S_xy,
        ((lazyWalkToWalk R hR hRG x k).edges.count s(u, v) : ℝ) =
        ∑ i : Fin (2 * T),
          ((if W.walkDart (x, k) i = q₁ then (1 : ℝ) else 0) +
           (if W.walkDart (x, k) i = q₂ then (1 : ℝ) else 0)) := fun k _ ↦ by
      rw [lazyWalkToWalk_edges_count R hR hRG hj_uv hj_vu x k]
      push_cast
      simp only [Finset.card_filter, Finset.sum_add_distrib, Nat.cast_sum, q₁, q₂, W]
      congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
    rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_add_distrib]
    have hcard (q : V × D') :
        ∑ k ∈ S_xy, (if W.walkDart (x, k) i = q then (1 : ℝ) else 0) =
          (#{k : Fin (2 * T) → D' |
            W.walkAt (x, k) (2 * T) = y ∧ W.walkDart (x, k) i = q} : ℝ) := by
      simp only [S_xy, Finset.sum_filter, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by
        by_cases h1 : W.walkAt (x, k) (2 * T) = y <;> by_cases h2 : W.walkDart (x, k) i = q <;>
          simp [h1, h2]
    rw [hcard q₁, hcard q₂]
  have hS_card_eq : (#S_xy : ℝ) = P (2 * T) x y * ((Fintype.card D' : ℝ) ^ (2 * T)) := by
    rw [hP_eq, div_mul_cancel₀ _ (pow_ne_zero (2 * T) hcardD'_pos.ne')]
  have hterm_eq : ∀ (i : Fin (2 * T)) (q : V × D'),
      (#{k : Fin (2 * T) → D' | W.walkAt (x, k) (2 * T) = y ∧ W.walkDart (x, k) i = q} : ℝ) /
          (#S_xy : ℝ) =
        (1 / (2 * (d : ℝ))) *
          (P i.1 x q.1 * P (2 * T - (i.1 + 1)) y (W.rot q).1 / P (2 * T) x y) := by
    intro i q
    rw [card_filter_lazy_walk_dart W i x y q, hS_card_eq, Nat.cast_mul]
    have hpow : (Fintype.card D' : ℝ) ^ (2 * T) =
        (Fintype.card D' : ℝ) * (Fintype.card D' : ℝ) ^ i.1 *
          (Fintype.card D' : ℝ) ^ (2 * T - (i.1 + 1)) := by
      rw [← pow_succ', ← pow_add]
      congr 1
      omega
    have hP1 : P i.1 x q.1 =
        (#{r : Fin i.1 → D' | W.walkAt (q.1, r) i.1 = x} : ℝ) /
          ((Fintype.card D' : ℝ) ^ i.1) := by
      rw [hP_symm, hP_eq]
    have hP2 : P (2 * T - (i.1 + 1)) y (W.rot q).1 =
        (#{s : Fin (2 * T - (i.1 + 1)) → D' |
          W.walkAt ((W.rot q).1, s) (2 * T - (i.1 + 1)) = y} : ℝ) /
          ((Fintype.card D' : ℝ) ^ (2 * T - (i.1 + 1))) := by
      rw [hP_symm, hP_eq]
    have hP2T_pos : 0 < P (2 * T) x y :=
      lt_of_lt_of_le (by positivity) (hP_ge_T (2 * T) (by omega) x y).1
    have hD'_eq : (Fintype.card D' : ℝ) = 2 * (d : ℝ) := by
      rw [hcardD']
      push_cast
      rfl
    have ha_ne : (Fintype.card D' : ℝ) ^ i.1 ≠ 0 := pow_ne_zero _ hcardD'_pos.ne'
    have hb_ne : (Fintype.card D' : ℝ) ^ (2 * T - (i.1 + 1)) ≠ 0 := pow_ne_zero _ hcardD'_pos.ne'
    rw [hpow, hP1, hP2, hD'_eq]
    have hnum : ∀ (A B C1 C2 C3 C4 : ℝ), C1 ≠ 0 → C2 ≠ 0 → C3 ≠ 0 → C4 ≠ 0 →
        (A * B) / (C4 * (C1 * C2 * C3)) = (1 / C1) * ((A / C2) * (B / C3) / C4) := by
      intro A B C1 C2 C3 C4 h1 h2 h3 h4
      field_simp [h1, h2, h3, h4]
    exact hnum _ _ (2 * (d : ℝ)) ((2 * (d : ℝ)) ^ i.1) ((2 * (d : ℝ)) ^ (2 * T - (i.1 + 1)))
      (P (2 * T) x y) (by positivity) (by rwa [← hD'_eq]) (by rwa [← hD'_eq]) hP2T_pos.ne'
  have hratio_le : ∀ t ≥ T, ∀ a b, P t a b / P (2 * T) x y ≤ 2 := fun t ht a b ↦ by
    have hlo := (hP_ge_T (2 * T) (by omega) x y).1
    have hhi := (hP_ge_T t ht a b).2
    rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hlo)]
    have h2 : 2 * (2 / (3 * (Fintype.card V : ℝ))) = 4 / (3 * (Fintype.card V : ℝ)) := by ring
    linarith
  have hstep_le : ∀ i : Fin (2 * T),
      ((#{k : Fin (2 * T) → D' | W.walkAt (x, k) (2 * T) = y ∧ W.walkDart (x, k) i = q₁} : ℝ) +
       (#{k : Fin (2 * T) → D' | W.walkAt (x, k) (2 * T) = y ∧ W.walkDart (x, k) i = q₂} : ℝ)) /
          (#S_xy : ℝ) ≤
        if i.1 < T then
          (1 / (d : ℝ)) * (P i.1 x u + P i.1 x v)
        else
          (1 / (d : ℝ)) * (P (2 * T - (i.1 + 1)) y v + P (2 * T - (i.1 + 1)) y u) := by
    intro i
    rw [add_div, hterm_eq i q₁, hterm_eq i q₂, hrot1, hrot2]
    dsimp only [q₁, q₂]
    split_ifs with hi
    · have h1 := hratio_le (2 * T - (i.1 + 1)) (by omega) y v
      have h2 := hratio_le (2 * T - (i.1 + 1)) (by omega) y u
      have hnn1 : 0 ≤ P i.1 x u := hP_nn _ _ _
      have hnn2 : 0 ≤ P i.1 x v := hP_nn _ _ _
      calc
        (1 / (2 * (d : ℝ))) * (P i.1 x u * P (2 * T - (i.1 + 1)) y v / P (2 * T) x y) +
          (1 / (2 * (d : ℝ))) * (P i.1 x v * P (2 * T - (i.1 + 1)) y u / P (2 * T) x y)
          = (1 / (2 * (d : ℝ))) * (P i.1 x u * (P (2 * T - (i.1 + 1)) y v / P (2 * T) x y) +
              P i.1 x v * (P (2 * T - (i.1 + 1)) y u / P (2 * T) x y)) := by ring
        _ ≤ (1 / (2 * (d : ℝ))) * (P i.1 x u * 2 + P i.1 x v * 2) := by gcongr
        _ = (1 / (d : ℝ)) * (P i.1 x u + P i.1 x v) := by field_simp
    · have h1 := hratio_le i.1 (by omega) x u
      have h2 := hratio_le i.1 (by omega) x v
      have hnn1 : 0 ≤ P (2 * T - (i.1 + 1)) y v := hP_nn _ _ _
      have hnn2 : 0 ≤ P (2 * T - (i.1 + 1)) y u := hP_nn _ _ _
      calc
        (1 / (2 * (d : ℝ))) * (P i.1 x u * P (2 * T - (i.1 + 1)) y v / P (2 * T) x y) +
          (1 / (2 * (d : ℝ))) * (P i.1 x v * P (2 * T - (i.1 + 1)) y u / P (2 * T) x y)
          = (1 / (2 * (d : ℝ))) * ((P i.1 x u / P (2 * T) x y) * P (2 * T - (i.1 + 1)) y v +
              (P i.1 x v / P (2 * T) x y) * P (2 * T - (i.1 + 1)) y u) := by ring
        _ ≤ (1 / (2 * (d : ℝ))) * (2 * P (2 * T - (i.1 + 1)) y v +
              2 * P (2 * T - (i.1 + 1)) y u) := by gcongr
        _ = (1 / (d : ℝ)) * (P (2 * T - (i.1 + 1)) y v + P (2 * T - (i.1 + 1)) y u) := by
            field_simp
  calc
    ∑ p : G.Path x y,
        ((uniformFinsetPMF S_xy hS_ne).map pathOf p).toReal * (p.1.edges.count s(u, v) : ℝ)
      ≤ (1 / (#S_xy : ℝ)) * ∑ k ∈ S_xy,
          ((lazyWalkToWalk R hR hRG x k).edges.count s(u, v) : ℝ) := hexp_bridge
    _ = ∑ i : Fin (2 * T),
          ((#{k : Fin (2 * T) → D' | W.walkAt (x, k) (2 * T) = y ∧ W.walkDart (x, k) i = q₁} : ℝ) +
           (#{k : Fin (2 * T) → D' | W.walkAt (x, k) (2 * T) = y ∧ W.walkDart (x, k) i = q₂} : ℝ)) /
            (#S_xy : ℝ) := by
          rw [hcount_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ ∑ i : Fin (2 * T),
          (if i.1 < T then
            (1 / (d : ℝ)) * (P i.1 x u + P i.1 x v)
          else
            (1 / (d : ℝ)) * (P (2 * T - (i.1 + 1)) y v + P (2 * T - (i.1 + 1)) y u)) :=
          Finset.sum_le_sum fun i _ ↦ hstep_le i
    _ = (1 / (d : ℝ)) * ∑ t ∈ Finset.range T, (P t x u + P t x v + P t y u + P t y v) := by
          rw [Finset.sum_ite]
          have hleft : ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * T) ↦ i.1 < T),
              (1 / (d : ℝ)) * (P i.1 x u + P i.1 x v) =
              (1 / (d : ℝ)) * ∑ t ∈ Finset.range T, (P t x u + P t x v) := by
            rw [← Finset.mul_sum]
            congr 1
            refine Finset.sum_bij (fun i _ ↦ i.1) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_
              (fun _ _ ↦ rfl)
            · intro i hi
              exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
            · intro t ht
              have ht' : t < T := Finset.mem_range.mp ht
              exact ⟨⟨t, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht'⟩, rfl⟩
          have hright : ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * T) ↦ ¬i.1 < T),
              (1 / (d : ℝ)) * (P (2 * T - (i.1 + 1)) y v + P (2 * T - (i.1 + 1)) y u) =
              (1 / (d : ℝ)) * ∑ t ∈ Finset.range T, (P t y u + P t y v) := by
            rw [← Finset.mul_sum]
            congr 1
            refine Finset.sum_bij (fun i _ ↦ 2 * T - (i.1 + 1)) ?_ ?_ ?_ (fun _ _ ↦ add_comm _ _)
            · intro i hi
              have hi' : ¬i.1 < T := (Finset.mem_filter.mp hi).2
              exact Finset.mem_range.mpr (by omega)
            · intro i₁ hi₁ i₂ hi₂ heq
              have h1 : ¬i₁.1 < T := (Finset.mem_filter.mp hi₁).2
              have h2 : ¬i₂.1 < T := (Finset.mem_filter.mp hi₂).2
              exact Fin.ext (by omega)
            · intro t ht
              have ht' : t < T := Finset.mem_range.mp ht
              refine ⟨⟨2 * T - 1 - t, by omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
                by dsimp only; omega⟩
          rw [hleft, hright, ← mul_add, ← Finset.sum_add_distrib]
          congr 1
          refine Finset.sum_congr rfl fun t _ ↦ by ring

/-- **Lazy Random-Walk Bridge Lemma**: on every finite `d`-regular `β`-edge-expander `G` with
`2 ≤ d`, `0 < β`, and `3 ≤ Fintype.card V`, setting `γ = β ^ 2 / (4 * d ^ 2)` and
`T = ⌈2 * log |V| / γ⌉₊`, there exist a symmetric stochastic transition kernel `P : ℕ → V → V → ℝ`
and simple-path bridge distributions `bridge x y : PMF (G.Path x y)` satisfying:
1. `0 ≤ P t u v`, `P t u v = P t v u`, `∑ v, P t u v = 1`,
2. pointwise exponential mixing `|P t u v - 1 / |V|| ≤ (1 - γ) ^ t`,
3. finite-speed propagation `v ∉ graphBall G u t → P t u v = 0`,
4. hop-length support bound `p ∈ (bridge x y).support → p.1.length ≤ 2 * T`,
5. expected edge-hit bound on every edge `s(u, v) ∈ G.edgeFinset`:
   `∑ p, (bridge x y p).toReal * (p.1.edges.count s(u, v) : ℝ) ≤
      (1 / d) * ∑ t ∈ Finset.range T, (P t x u + P t x v + P t y u + P t y v)`. -/
theorem exists_lazy_walk_bridge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} {β : ℝ}
    (hreg : G.IsRegularOfDegree d) (hd : 2 ≤ d)
    (hexp : G.IsEdgeExpander β) (hβ : 0 < β) (hn : 3 ≤ Fintype.card V) :
    let γ : ℝ := β ^ 2 / (4 * (d : ℝ) ^ 2)
    let T : ℕ := ⌈2 * Real.log (Fintype.card V : ℝ) / γ⌉₊
    ∃ (P : ℕ → V → V → ℝ) (bridge : ∀ x y : V, PMF (G.Path x y)),
      (∀ t u v, 0 ≤ P t u v) ∧
      (∀ t u v, P t u v = P t v u) ∧
      (∀ t u, ∑ v : V, P t u v = 1) ∧
      (∀ t u v, |P t u v - 1 / (Fintype.card V : ℝ)| ≤ (1 - γ) ^ t) ∧
      (∀ t u v, v ∉ graphBall G u t → P t u v = 0) ∧
      (∀ x y (p : G.Path x y), p ∈ (bridge x y).support → p.1.length ≤ 2 * T) ∧
      (∀ x y u v, G.Adj u v →
        ∑ p : G.Path x y, (bridge x y p).toReal * (p.1.edges.count s(u, v) : ℝ) ≤
          (1 / (d : ℝ)) * ∑ t ∈ Finset.range T,
            (P t x u + P t x v + P t y u + P t y v)) := by
  classical
  intro γ T
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hβ_le_d : β ≤ (d : ℝ) := hexp.le_of_isRegularOfDegree hreg (by omega)
  have hγ_pos : 0 < γ := by
    dsimp only [γ]
    positivity
  have hγ_le : γ ≤ 1 / 4 := by
    dsimp only [γ]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have h1mγ_nn : 0 ≤ 1 - γ := by linarith
  have hT_ge : 2 * Real.log (Fintype.card V : ℝ) / γ ≤ (T : ℝ) := Nat.le_ceil _
  obtain ⟨R, hR, hRG⟩ := Cslib.RotationMap.exists_isSimple_toSimpleGraph_eq hreg
  let D' := Fin d ⊕ Fin d
  let W : Cslib.RotationMap V D' := R.lazy
  have hD'_nonempty : Nonempty D' := ⟨Sum.inl ⟨0, by omega⟩⟩
  have hcardD' : Fintype.card D' = 2 * d := by
    simp [D', Fintype.card_sum, Fintype.card_fin, two_mul]
  have hcardD'_pos : (0 : ℝ) < (Fintype.card D' : ℝ) := by
    rw [hcardD']
    positivity
  have hNontriv : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hspec : W.spectralExpansion ≤ 1 - γ := by
    have hexpR : ∀ S : Finset V, 2 * #S ≤ Fintype.card V →
        β * (#S : ℝ) ≤ (#(R.interedges S Sᶜ) : ℝ) := fun S hS ↦ by
      rcases Nat.eq_zero_or_pos #S with h0 | hpos
      · simp [h0]
      · have hcut := hexp S hpos hS
        have heq : #(G.interedges S Sᶜ) = #(R.interedges S Sᶜ) := by
          cases hRG
          convert hR.card_interedges S Sᶜ
        rw [card_edgeBoundaryFinset_eq_card_interedges G S, heq] at hcut
        exact hcut
    simpa [W, γ, Fintype.card_fin] using
      R.spectralExpansion_lazy_le_of_mul_card_le_card_interedges_compl hβ.le hexpR
  let P : ℕ → V → V → ℝ := fun t u v ↦
    (W.walk ^ t) (fun w ↦ if w = v then (1 : ℝ) else 0) u
  have hP_eq_card : ∀ t u v, P t u v =
      (#{k : Fin t → D' | W.walkAt (u, k) t = v} : ℝ) / ((Fintype.card D' : ℝ) ^ t) := by
    intro t u v
    dsimp only [P]
    rw [← W.expect_walkAt_length u (fun w ↦ if w = v then (1 : ℝ) else 0),
      Fintype.expect_eq_sum_div_card, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Nat.cast_pow, Finset.sum_boole]
  have hP_nn : ∀ t u v, 0 ≤ P t u v := fun t u v ↦ by
    rw [hP_eq_card]
    positivity
  have hP_symm : ∀ t u v, P t u v = P t v u := fun t u v ↦ by
    rw [hP_eq_card, hP_eq_card]
    congr 1
    have hcard_eq : #{k : Fin t → D' | W.walkAt (u, k) t = v} =
        #{k : Fin t → D' | W.walkAt (v, k) t = u} := by
      have h1 : #{k : Fin t → D' | W.walkAt (u, k) t = v} =
          #{p : V × (Fin t → D') | p.1 = u ∧ W.walkAt p t = v} := by
        refine Finset.card_bij (fun k _ ↦ (u, k)) ?_ (fun _ _ _ _ h ↦ (Prod.mk.inj h).2) ?_
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
          exact hk
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          refine ⟨p.2, ?_, Prod.ext hp.1.symm rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← hp.1, Prod.mk.eta]
          exact hp.2
      have h2 : #{k : Fin t → D' | W.walkAt (v, k) t = u} =
          #{p : V × (Fin t → D') | p.1 = v ∧ W.walkAt p t = u} := by
        refine Finset.card_bij (fun k _ ↦ (v, k)) ?_ (fun _ _ _ _ h ↦ (Prod.mk.inj h).2) ?_
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
          exact hk
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          refine ⟨p.2, ?_, Prod.ext hp.1.symm rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← hp.1, Prod.mk.eta]
          exact hp.2
      rw [h1, h2]
      refine Finset.card_bij (fun p _ ↦ (W.pow t).rot p) ?_
        (fun p _ q _ h ↦ by simpa [Cslib.RotationMap.rot_rot] using congrArg (W.pow t).rot h) ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        refine ⟨?_, ?_⟩
        · have hfst : ((W.pow t).rot p).1 = W.walkAt p t := by
            rw [W.walkAt_length]; rfl
          exact hfst.trans hp.2
        · rw [W.walkAt_rot_pow p le_rfl, Nat.sub_self, W.walkAt_zero]
          exact hp.1
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        refine ⟨(W.pow t).rot q, ?_, Cslib.RotationMap.rot_rot _ _⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, ?_⟩
        · have hfst : ((W.pow t).rot q).1 = W.walkAt q t := by
            rw [W.walkAt_length]; rfl
          exact hfst.trans hq.2
        · rw [W.walkAt_rot_pow q le_rfl, Nat.sub_self, W.walkAt_zero]
          exact hq.1
    exact_mod_cast hcard_eq
  have hP_sum : ∀ t u, ∑ v : V, P t u v = 1 := fun t u ↦ by
    simp_rw [hP_eq_card]
    rw [← Finset.sum_div, ← Nat.cast_sum]
    have hpart : ∑ v : V, #{k : Fin t → D' | W.walkAt (u, k) t = v} =
        Fintype.card (Fin t → D') := by
      rw [← Finset.card_biUnion]
      · convert Finset.card_univ
        ext k
        simp
      · intro v₁ _ v₂ _ hne
        exact Finset.disjoint_left.mpr fun k h1 h2 ↦
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hpart, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Nat.cast_pow, div_self (pow_ne_zero t hcardD'_pos.ne')]
  have hP_mix : ∀ t u v, |P t u v - 1 / (Fintype.card V : ℝ)| ≤ (1 - γ) ^ t := fun t u v ↦ by
    let f : V → ℝ := fun w ↦ if w = u then 1 else 0
    let g : V → ℝ := fun w ↦ if w = v then 1 else 0
    have hmix := W.sq_expect_mul_walk_pow_sub_le t f g
    have hf_exp : 𝔼 w : V, f w = 1 / (Fintype.card V : ℝ) := by
      rw [Fintype.expect_eq_sum_div_card]
      simp [f]
    have hg_exp : 𝔼 w : V, g w = 1 / (Fintype.card V : ℝ) := by
      rw [Fintype.expect_eq_sum_div_card]
      simp [g]
    have hf_sq : 𝔼 w : V, f w ^ 2 = 1 / (Fintype.card V : ℝ) := by
      rw [Fintype.expect_eq_sum_div_card]
      have : (fun w ↦ f w ^ 2) = f := funext fun w ↦ by by_cases hw : w = u <;> simp [f, hw]
      rw [this]
      simp [f]
    have hg_sq : 𝔼 w : V, g w ^ 2 = 1 / (Fintype.card V : ℝ) := by
      rw [Fintype.expect_eq_sum_div_card]
      have : (fun w ↦ g w ^ 2) = g := funext fun w ↦ by by_cases hw : w = v <;> simp [g, hw]
      rw [this]
      simp [g]
    have hcorr : 𝔼 w : V, f w * (W.walk ^ t) g w = P t u v / (Fintype.card V : ℝ) := by
      rw [Fintype.expect_eq_sum_div_card]
      have : ∑ w : V, f w * (W.walk ^ t) g w = P t u v := by
        rw [Finset.sum_eq_single u]
        · simp [f, g, P]
        · intro w _ hwu; simp [f, hwu]
        · intro hu; exact absurd (Finset.mem_univ u) hu
      rw [this]
    rw [hcorr, hf_exp, hg_exp, hf_sq, hg_sq] at hmix
    have hvar : 1 / (Fintype.card V : ℝ) - (1 / (Fintype.card V : ℝ)) ^ 2 ≤
        1 / (Fintype.card V : ℝ) := sub_le_self _ (sq_nonneg _)
    have hvar_nn : 0 ≤ 1 / (Fintype.card V : ℝ) - (1 / (Fintype.card V : ℝ)) ^ 2 := by
      have : (1 / (Fintype.card V : ℝ)) ^ 2 ≤ 1 / (Fintype.card V : ℝ) := by
        rw [sq]
        exact mul_le_of_le_one_left (by positivity)
          ((div_le_one hn_pos).mpr (by exact_mod_cast (by omega : 1 ≤ Fintype.card V)))
      linarith
    have hspec_pow : W.spectralExpansion ^ (2 * t) ≤ ((1 - γ) ^ t) ^ 2 := by
      rw [mul_comm, pow_mul]
      exact pow_le_pow_left₀ (pow_nonneg W.spectralExpansion_nonneg t)
        (pow_le_pow_left₀ W.spectralExpansion_nonneg hspec t) 2
    have hsq_le : (P t u v - 1 / (Fintype.card V : ℝ)) ^ 2 ≤ ((1 - γ) ^ t) ^ 2 := by
      have h1 : ((P t u v - 1 / (Fintype.card V : ℝ)) / (Fintype.card V : ℝ)) ^ 2 =
          (P t u v / (Fintype.card V : ℝ) -
            1 / (Fintype.card V : ℝ) * (1 / (Fintype.card V : ℝ))) ^ 2 := by
        ring
      have h2 : (P t u v / (Fintype.card V : ℝ) -
            1 / (Fintype.card V : ℝ) * (1 / (Fintype.card V : ℝ))) ^ 2 ≤
          ((1 - γ) ^ t) ^ 2 * (1 / (Fintype.card V : ℝ)) ^ 2 := by
        calc
          _ ≤ W.spectralExpansion ^ (2 * t) *
                (1 / (Fintype.card V : ℝ) - (1 / (Fintype.card V : ℝ)) ^ 2) *
                (1 / (Fintype.card V : ℝ) - (1 / (Fintype.card V : ℝ)) ^ 2) := hmix
          _ ≤ ((1 - γ) ^ t) ^ 2 * (1 / (Fintype.card V : ℝ)) * (1 / (Fintype.card V : ℝ)) := by
              gcongr
          _ = ((1 - γ) ^ t) ^ 2 * (1 / (Fintype.card V : ℝ)) ^ 2 := by ring
      rw [← h1, div_pow] at h2
      have h3 : (P t u v - 1 / (Fintype.card V : ℝ)) ^ 2 / (Fintype.card V : ℝ) ^ 2 ≤
          ((1 - γ) ^ t) ^ 2 / (Fintype.card V : ℝ) ^ 2 := by
        simpa [one_div, div_eq_mul_inv] using h2
      exact le_of_mul_le_mul_right (by
        simpa [div_eq_mul_inv] using h3) (inv_pos.mpr (pow_pos hn_pos 2))
    exact abs_le_of_sq_le_sq hsq_le (pow_nonneg h1mγ_nn t)
  have hP_ball : ∀ t u v, v ∉ graphBall G u t → P t u v = 0 := fun t u v hv ↦ by
    rw [hP_eq_card]
    have hempty : ({k : Fin t → D' | W.walkAt (u, k) t = v} : Finset (Fin t → D')) = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun k hk ↦ ?_
      have heq : W.walkAt (u, k) t = v := (Finset.mem_filter.mp hk).2
      let hwalk := (lazyWalkToWalk R hR hRG u k).copy rfl heq
      have hlen : hwalk.length ≤ t := by
        dsimp only [hwalk]
        rw [Walk.length_copy]
        exact lazyWalkToWalk_length_le R hR hRG u k
      exact hv (mem_graphBall_iff_exists_walk.mpr ⟨hwalk, hlen⟩)
    simp [hempty]
  have hmix_T : (1 - γ) ^ T ≤ 1 / (3 * (Fintype.card V : ℝ)) := by
    have h1 : (1 - γ) ^ T ≤ Real.exp (-γ * (T : ℝ)) := by
      calc
        (1 - γ) ^ T ≤ (Real.exp (-γ)) ^ T :=
          pow_le_pow_left₀ h1mγ_nn (by linarith [Real.add_one_le_exp (-γ)]) T
        _ = Real.exp ((T : ℝ) * (-γ)) := by rw [← Real.exp_nat_mul]
        _ = Real.exp (-γ * (T : ℝ)) := by ring_nf
    have h2 : -γ * (T : ℝ) ≤ -2 * Real.log (Fintype.card V : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hT_ge hγ_pos.le
      rw [mul_div_cancel₀ _ hγ_pos.ne'] at hmul
      linarith
    have h3 : Real.exp (-2 * Real.log (Fintype.card V : ℝ)) = 1 / (Fintype.card V : ℝ) ^ 2 := by
      rw [show -2 * Real.log (Fintype.card V : ℝ) = -(2 * Real.log (Fintype.card V : ℝ)) by ring,
        Real.exp_neg, two_mul, Real.exp_add, Real.exp_log hn_pos, sq, one_div]
    have h4 : 1 / (Fintype.card V : ℝ) ^ 2 ≤ 1 / (3 * (Fintype.card V : ℝ)) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      have hn3 : (3 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
      nlinarith
    exact h1.trans ((Real.exp_le_exp.mpr h2).trans (h3.le.trans h4))
  have hP_ge_T : ∀ t ≥ T, ∀ u v, 2 / (3 * (Fintype.card V : ℝ)) ≤ P t u v ∧
      P t u v ≤ 4 / (3 * (Fintype.card V : ℝ)) := fun t ht u v ↦ by
    have hpow : (1 - γ) ^ t ≤ (1 - γ) ^ T :=
      pow_le_pow_of_le_one h1mγ_nn (by linarith) ht
    have habs := (hP_mix t u v).trans (hpow.trans hmix_T)
    rw [abs_sub_le_iff] at habs
    have h3 : 1 / (Fintype.card V : ℝ) = 3 / (3 * (Fintype.card V : ℝ)) := by
      field_simp [hn_pos.ne']
    have h2 : 2 / (3 * (Fintype.card V : ℝ)) =
        3 / (3 * (Fintype.card V : ℝ)) - 1 / (3 * (Fintype.card V : ℝ)) := by ring
    have h4 : 4 / (3 * (Fintype.card V : ℝ)) =
        3 / (3 * (Fintype.card V : ℝ)) + 1 / (3 * (Fintype.card V : ℝ)) := by ring
    constructor <;> linarith [habs.1, habs.2]
  let S_xy : V → V → Finset (Fin (2 * T) → D') := fun x y ↦
    Finset.univ.filter (fun k ↦ W.walkAt (x, k) (2 * T) = y)
  have hS_ne : ∀ x y, (S_xy x y).Nonempty := fun x y ↦ by
    have hpos : 0 < P (2 * T) x y := lt_of_lt_of_le (by positivity)
      (hP_ge_T (2 * T) (by omega) x y).1
    rw [hP_eq_card] at hpos
    have hcard_pos : (0 : ℝ) < (#(S_xy x y) : ℝ) := by
      have hmul := mul_pos hpos (pow_pos hcardD'_pos (2 * T))
      rwa [div_mul_cancel₀ _ (pow_ne_zero (2 * T) hcardD'_pos.ne')] at hmul
    exact Finset.card_pos.mp (Nat.cast_pos.mp hcard_pos)
  let pathOf : ∀ x y : V, (Fin (2 * T) → D') → G.Path x y := fun x y k ↦
    if hk : W.walkAt (x, k) (2 * T) = y then
      ((lazyWalkToWalk R hR hRG x k).copy rfl hk).toPath
    else
      ((lazyWalkToWalk R hR hRG x (hS_ne x y).choose).copy rfl
        (Finset.mem_filter.mp (hS_ne x y).choose_spec).2).toPath
  let bridge : ∀ x y : V, PMF (G.Path x y) := fun x y ↦
    (uniformFinsetPMF (S_xy x y) (hS_ne x y)).map (pathOf x y)
  refine ⟨P, bridge, hP_nn, hP_symm, hP_sum, hP_mix, hP_ball, ?_, ?_⟩
  · intro x y p hp
    simp only [bridge, PMF.mem_support_map_iff, mem_support_uniformFinsetPMF_iff] at hp
    obtain ⟨k, hkS, rfl⟩ := hp
    have hk : W.walkAt (x, k) (2 * T) = y := (Finset.mem_filter.mp hkS).2
    simp only [pathOf, dite_eq_left hk]
    exact (Walk.length_bypass_le_length _).trans (by
      simpa [Walk.length_copy] using lazyWalkToWalk_length_le R hR hRG x k)
  · intro x y u v hadj
    exact bridge_edge_hit_bound hd R hR hRG P hP_eq_card hP_nn hP_symm hP_ge_T hn_pos x y u v
      hadj (hS_ne x y) (pathOf x y) fun k hk ↦ by
        dsimp only [pathOf, W]
        exact dite_eq_left hk

end LazyWalkBridge

/-! ### 3. Bundle Sampling and Symmetric Lovász Local Lemma Path Selection -/

section BundleLLL

private lemma toOuterMeasure_biUnion_toReal_le {α ι : Type*} (p : PMF α) (s : Finset ι)
    (E : ι → Set α) :
    (p.toOuterMeasure (⋃ i ∈ s, E i)).toReal ≤
      ∑ i ∈ s, (p.toOuterMeasure (E i)).toReal := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hsub : (⋃ i ∈ insert a s, E i) = E a ∪ (⋃ i ∈ s, E i) := by
      ext x; simp
    rw [hsub]
    have hle := MeasureTheory.measure_union_le (μ := p.toOuterMeasure) (E a) (⋃ i ∈ s, E i)
    exact (ENNReal.toReal_le_add hle
      (Cslib.Probability.PMF.toOuterMeasure_ne_top p _)
      (Cslib.Probability.PMF.toOuterMeasure_ne_top p _)).trans (add_le_add le_rfl ih)

/-- **Bundle-Sampling + Symmetric LLL Path Selection**: given independent simple-path distributions
`p i : PMF (G.Path (a i) (b i))` supported on paths of length at most `L_len`, a set of "far"
commodities `I_far e` per edge leaving at most `B_near` near commodities, and expected far edge
load at most `μ > 0`, if `M ≥ 4 * e ^ 2 * μ` satisfies the symmetric LLL criterion with bundle size
`r = ⌈4 * log |V| / μ⌉₊` and dependency degree `D = ⌊4 * e * r * μ⌋₊ * (r * L_len)`, then there
exist deterministic simple paths `P i` of length at most `L_len` with total congestion at most
`B_near + M` on every edge of `G`. -/
theorem exists_paths_of_pmf_family_lll {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d K L_len B_near : ℕ}
    (hreg : G.IsRegularOfDegree d) (hn : d + 3 ≤ Fintype.card V)
    {a b : Fin K → V} (p : ∀ i : Fin K, PMF (G.Path (a i) (b i)))
    (hlen : ∀ i (q : G.Path (a i) (b i)), q ∈ (p i).support → q.1.length ≤ L_len)
    (I_far : Sym2 V → Finset (Fin K))
    (hnear : ∀ e ∈ G.edgeFinset, #(Finset.univ \ I_far e) ≤ B_near)
    {μ M : ℝ} (hμ : 0 < μ)
    (hload : ∀ e ∈ G.edgeFinset,
      ∑ i ∈ I_far e, ((p i).toOuterMeasure {q | e ∈ q.1.edges}).toReal ≤ μ)
    (hM_low : 4 * Real.exp 1 ^ 2 * μ ≤ M)
    (hlll :
      let r := ⌈4 * Real.log (Fintype.card V : ℝ) / μ⌉₊
      let D := ⌊4 * Real.exp 1 * (r : ℝ) * μ⌋₊ * (r * L_len)
      Real.exp 1 * Real.exp (-M * Real.log (M / (4 * Real.exp 1 ^ 2 * μ))) *
        ((D : ℝ) + 1) ≤ 1) :
    ∃ P : ∀ i : Fin K, G.Path (a i) (b i),
      (∀ i, (P i).1.length ≤ L_len) ∧
      ∀ e ∈ G.edgeFinset,
        ((∑ i : Fin K, (P i).1.edges.count e : ℕ) : ℝ) ≤ (B_near : ℝ) + M := by
  classical
  let n : ℕ := Fintype.card V
  have hn3 : 3 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_gt1 : 1 < Real.log (n : ℝ) := one_lt_log_of_three_le hn3
  let r : ℕ := ⌈4 * Real.log (n : ℝ) / μ⌉₊
  have hr_ge : 4 * Real.log (n : ℝ) / μ ≤ (r : ℝ) := Nat.le_ceil _
  have hr_pos : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  have hrmu : 4 * Real.log (n : ℝ) ≤ (r : ℝ) * μ := by
    have := mul_le_mul_of_nonneg_right hr_ge hμ.le
    rwa [div_mul_cancel₀ _ hμ.ne'] at this
  -- Step 1: Sample a bundle of `r` independent paths per commodity via Chernoff + union bound.
  let π₁ : PMF (∀ ij : Fin K × Fin r, G.Path (a ij.1) (b ij.1)) :=
    Cslib.Probability.PMF.pi (fun ij ↦ p ij.1)
  let score₁ : Sym2 V → ∀ ij : Fin K × Fin r, G.Path (a ij.1) (b ij.1) → ℝ :=
    fun e ij q ↦ if ij.1 ∈ I_far e ∧ e ∈ q.1.edges then 1 else 0
  let B_bad : Sym2 V → Set (∀ ij : Fin K × Fin r, G.Path (a ij.1) (b ij.1)) :=
    fun e ↦ {ω | 4 * Real.exp 1 * ((r : ℝ) * μ) ≤ ∑ ij : Fin K × Fin r, score₁ e ij (ω ij)}
  have hB_prob : ∀ e ∈ G.edgeFinset, (π₁.toOuterMeasure (B_bad e)).toReal ≤ 1 / (n : ℝ) ^ 4 := by
    intro e he
    have hscore : ∀ (ij : Fin K × Fin r) (q : G.Path (a ij.1) (b ij.1)),
        q ∈ (p ij.1).support → score₁ e ij q ∈ Set.Icc 0 1 := by
      intro ij q _
      dsimp only [score₁]
      split_ifs <;> norm_num
    have hmean : ∑ ij : Fin K × Fin r, ∑ q : G.Path (a ij.1) (b ij.1),
        (p ij.1 q).toReal * score₁ e ij q ≤ (r : ℝ) * μ := by
      have hrewrite : ∀ ij : Fin K × Fin r, ∑ q : G.Path (a ij.1) (b ij.1),
          (p ij.1 q).toReal * score₁ e ij q =
          if ij.1 ∈ I_far e then ((p ij.1).toOuterMeasure {q | e ∈ q.1.edges}).toReal else 0 := by
        intro ij
        by_cases hi : ij.1 ∈ I_far e
        · rw [ite_eq_left hi, Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          simp [score₁, hi]
        · rw [ite_eq_right hi]
          refine Finset.sum_eq_zero fun q _ ↦ ?_
          simp [score₁, hi]
      rw [Finset.sum_congr rfl fun ij _ ↦ hrewrite ij, Fintype.sum_prod_type]
      have hinner : ∀ i : Fin K,
          ∑ _j : Fin r, (if i ∈ I_far e then
            ((p i).toOuterMeasure {q | e ∈ q.1.edges}).toReal else 0) =
          (r : ℝ) * (if i ∈ I_far e then
            ((p i).toOuterMeasure {q | e ∈ q.1.edges}).toReal else 0) := fun i ↦ by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [Finset.sum_congr rfl fun i _ ↦ hinner i, ← Finset.mul_sum, Finset.sum_ite_mem,
        Finset.univ_inter]
      exact mul_le_mul_of_nonneg_left (hload e he) (Nat.cast_nonneg r)
    have he1 : 1 < Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hδ : 0 ≤ 4 * Real.exp 1 - 1 := by linarith
    have hch := Cslib.Probability.PMF.pi_sum_ge_one_add_mul_le_exp_log
      (fun ij : Fin K × Fin r ↦ p ij.1) (score₁ e) hscore hmean hδ
    have h1d : 1 + (4 * Real.exp 1 - 1) = 4 * Real.exp 1 := by ring
    rw [h1d] at hch
    refine hch.trans ?_
    have hexp_le : (r : ℝ) * μ * ((4 * Real.exp 1 - 1) -
        4 * Real.exp 1 * Real.log (4 * Real.exp 1)) ≤ -4 * Real.log (n : ℝ) := by
      have hlog4e : Real.log (4 * Real.exp 1) = Real.log 4 + 1 := by
        rw [Real.log_mul (by norm_num) (Real.exp_pos 1).ne', Real.log_exp]
      have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      have hbrack : (4 * Real.exp 1 - 1) - 4 * Real.exp 1 * Real.log (4 * Real.exp 1) ≤ -1 := by
        rw [hlog4e]
        nlinarith [Real.exp_pos 1]
      calc
        (r : ℝ) * μ * ((4 * Real.exp 1 - 1) - 4 * Real.exp 1 * Real.log (4 * Real.exp 1))
          ≤ (r : ℝ) * μ * (-1) := mul_le_mul_of_nonneg_left hbrack (by positivity)
        _ = -((r : ℝ) * μ) := by ring
        _ ≤ -4 * Real.log (n : ℝ) := by linarith
    calc
      Real.exp ((r : ℝ) * μ * ((4 * Real.exp 1 - 1) -
          4 * Real.exp 1 * Real.log (4 * Real.exp 1)))
        ≤ Real.exp (-4 * Real.log (n : ℝ)) := Real.exp_le_exp.mpr hexp_le
      _ = 1 / (n : ℝ) ^ 4 := by
          rw [show -4 * Real.log (n : ℝ) = -((4 : ℕ) * Real.log (n : ℝ)) by norm_num,
            Real.exp_neg, Real.exp_nat_mul, Real.exp_log hn_pos, one_div]
  have hunion_lt : (π₁.toOuterMeasure (⋃ e ∈ G.edgeFinset, B_bad e)).toReal < 1 := by
    have hedge_card : (#G.edgeFinset : ℝ) = (n : ℝ) * (d : ℝ) / 2 := by
      have hhand : ∑ v : V, G.degree v = 2 * #G.edgeFinset := G.sum_degrees_eq_twice_card_edges
      have hsum : ∑ v : V, G.degree v = n * d := by
        rw [Finset.sum_congr rfl fun v _ ↦ hreg v, Finset.sum_const, Finset.card_univ, smul_eq_mul]
      have : (2 : ℝ) * (#G.edgeFinset : ℝ) = (n : ℝ) * (d : ℝ) := by
        exact_mod_cast hhand.symm.trans hsum
      linarith
    calc
      (π₁.toOuterMeasure (⋃ e ∈ G.edgeFinset, B_bad e)).toReal
        ≤ ∑ e ∈ G.edgeFinset, (π₁.toOuterMeasure (B_bad e)).toReal :=
          toOuterMeasure_biUnion_toReal_le π₁ G.edgeFinset B_bad
      _ ≤ ∑ _e ∈ G.edgeFinset, (1 / (n : ℝ) ^ 4) := Finset.sum_le_sum hB_prob
      _ = (#G.edgeFinset : ℝ) * (1 / (n : ℝ) ^ 4) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = (d : ℝ) / (2 * (n : ℝ) ^ 3) := by
          rw [hedge_card]
          field_simp [hn_pos.ne']
      _ < 1 := by
          rw [div_lt_one (by positivity)]
          have hd_lt_n : (d : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : d < n)
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
          have hnsq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
          have hn_le_cube : (n : ℝ) ≤ (n : ℝ) ^ 3 := by
            calc
              (n : ℝ) = (n : ℝ) * 1 := (mul_one _).symm
              _ ≤ (n : ℝ) * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hnsq hn_pos.le
              _ = (n : ℝ) ^ 3 := by ring
          linarith
  have hcompl_pos : 0 < (π₁.toOuterMeasure (⋃ e ∈ G.edgeFinset, B_bad e)ᶜ).toReal := by
    linarith [Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl π₁
      (⋃ e ∈ G.edgeFinset, B_bad e)]
  obtain ⟨ω, hω_good, hω_supp⟩ :=
    (Cslib.Probability.PMF.toOuterMeasure_toReal_pos_iff π₁ _).mp hcompl_pos
  have hω_len : ∀ i j, (ω (i, j)).1.length ≤ L_len := fun i j ↦
    hlen i (ω (i, j)) ((Cslib.Probability.PMF.mem_support_pi_iff _ _).mp hω_supp (i, j))
  have hω_load : ∀ e ∈ G.edgeFinset,
      (#(Finset.univ.filter fun ij : Fin K × Fin r ↦ ij.1 ∈ I_far e ∧ e ∈ (ω ij).1.edges) : ℝ) <
        4 * Real.exp 1 * ((r : ℝ) * μ) := by
    intro e he
    have hnot : ω ∉ B_bad e := fun h ↦ hω_good (Set.mem_biUnion he h)
    simp only [B_bad, Set.mem_ofPred_eq, not_le] at hnot
    convert hnot using 1
    simp only [Finset.card_filter, Nat.cast_sum, score₁]
    refine Finset.sum_congr rfl fun ij _ ↦ by split_ifs <;> simp
  -- Step 2: Select one path per commodity uniformly from its bundle using the symmetric LLL.
  have hr_nonempty : (Finset.univ : Finset (Fin r)).Nonempty := ⟨⟨0, hr_pos⟩, Finset.mem_univ _⟩
  let unifR : PMF (Fin r) := uniformFinsetPMF Finset.univ hr_nonempty
  let π₂ : PMF (Fin K → Fin r) := Cslib.Probability.PMF.pi (fun _ : Fin K ↦ unifR)
  let EdgeIdx := {e : Sym2 V // e ∈ G.edgeFinset}
  let vbl : EdgeIdx → Finset (Fin K) := fun e ↦
    (I_far e.1).filter (fun i ↦ ∃ j : Fin r, e.1 ∈ (ω (i, j)).1.edges)
  let A_bad : EdgeIdx → Set (Fin K → Fin r) := fun e ↦
    {J | M < (#((I_far e.1).filter fun i ↦ e.1 ∈ (ω (i, J i)).1.edges) : ℝ)}
  have hA_dep : ∀ e : EdgeIdx, DependsOn (· ∈ A_bad e) (vbl e : Set (Fin K)) := by
    intro e J₁ J₂ hagree
    have hfilt : (I_far e.1).filter (fun i ↦ e.1 ∈ (ω (i, J₁ i)).1.edges) =
        (I_far e.1).filter (fun i ↦ e.1 ∈ (ω (i, J₂ i)).1.edges) := by
      ext i
      simp only [Finset.mem_filter, and_congr_right_iff]
      intro hi
      by_cases hv : i ∈ vbl e
      · rw [hagree i hv]
      · simp only [vbl, Finset.mem_filter, hi, true_and, not_exists] at hv
        simp [hv (J₁ i), hv (J₂ i)]
    simp [A_bad, hfilt]
  let D : ℕ := ⌊4 * Real.exp 1 * (r : ℝ) * μ⌋₊ * (r * L_len)
  have hvbl_card : ∀ e : EdgeIdx, #(vbl e) ≤ ⌊4 * Real.exp 1 * (r : ℝ) * μ⌋₊ := by
    intro e
    have hle_N : #(vbl e) ≤
        #(Finset.univ.filter fun ij : Fin K × Fin r ↦ ij.1 ∈ I_far e.1 ∧ e.1 ∈ (ω ij).1.edges) := by
      refine Finset.card_le_card_of_injOn (fun i ↦
        (i, if h : ∃ j : Fin r, e.1 ∈ (ω (i, j)).1.edges then h.choose else ⟨0, hr_pos⟩)) ?_ ?_
      · intro i hi
        simp only [Finset.mem_coe, vbl, Finset.mem_filter] at hi
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [dite_eq_left hi.2]
        exact ⟨hi.1, hi.2.choose_spec⟩
      · intro i₁ _ i₂ _ h
        exact congrArg Prod.fst h
    have hlt := hω_load e.1 e.2
    exact hle_N.trans (Nat.le_floor (by linarith))
  have hi_deg : ∀ i : Fin K, #{e : EdgeIdx | i ∈ vbl e} ≤ r * L_len := by
    intro i
    let edgeSet : Finset (Sym2 V) :=
      Finset.univ.biUnion (fun j : Fin r ↦ (ω (i, j)).1.edges.toFinset)
    have hsub : #{e : EdgeIdx | i ∈ vbl e} ≤ #edgeSet := by
      refine Finset.card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ h ↦ Subtype.ext h)
      intro e he
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, vbl] at he
      obtain ⟨j, hj⟩ := he.2
      exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
        ⟨j, Finset.mem_univ j, List.mem_toFinset.mpr hj⟩)
    calc
      #{e : EdgeIdx | i ∈ vbl e} ≤ #edgeSet := hsub
      _ ≤ ∑ j : Fin r, #(ω (i, j)).1.edges.toFinset := Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin r, L_len := Finset.sum_le_sum fun j _ ↦
          (List.toFinset_card_le _).trans (by rw [Walk.length_edges]; exact hω_len i j)
      _ = r * L_len := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hdeg_lll : ∀ e : EdgeIdx,
      #{e' : EdgeIdx | e' ≠ e ∧ ¬Disjoint (vbl e) (vbl e')} ≤ D := by
    intro e
    have hsub : Finset.univ.filter (fun e' : EdgeIdx ↦ e' ≠ e ∧ ¬Disjoint (vbl e) (vbl e')) ⊆
        (vbl e).biUnion (fun i ↦ Finset.univ.filter (fun e' : EdgeIdx ↦ i ∈ vbl e')) := by
      intro e' he'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he'
      obtain ⟨i, hi1, hi2⟩ := Finset.not_disjoint_iff.mp he'.2
      exact Finset.mem_biUnion.mpr ⟨i, hi1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi2⟩⟩
    calc
      #{e' : EdgeIdx | e' ≠ e ∧ ¬Disjoint (vbl e) (vbl e')}
        ≤ #((vbl e).biUnion (fun i ↦ Finset.univ.filter (fun e' : EdgeIdx ↦ i ∈ vbl e'))) :=
          Finset.card_le_card hsub
      _ ≤ ∑ i ∈ vbl e, #{e' : EdgeIdx | i ∈ vbl e'} := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ vbl e, (r * L_len) := Finset.sum_le_sum fun i _ ↦ hi_deg i
      _ = #(vbl e) * (r * L_len) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ D := Nat.mul_le_mul_right _ (hvbl_card e)
  let q_lll : ℝ := Real.exp (-M * Real.log (M / (4 * Real.exp 1 ^ 2 * μ)))
  have hA_prob : ∀ e : EdgeIdx, (π₂.toOuterMeasure (A_bad e)).toReal ≤ q_lll := by
    intro e
    let score₂ : Fin K → Fin r → ℝ :=
      fun i j ↦ if i ∈ I_far e.1 ∧ e.1 ∈ (ω (i, j)).1.edges then 1 else 0
    have hscore₂ : ∀ i j, j ∈ unifR.support → score₂ i j ∈ Set.Icc 0 1 := by
      intro i j _
      dsimp only [score₂]
      split_ifs <;> norm_num
    let μ₂ : ℝ := 4 * Real.exp 1 * μ
    have hμ₂_pos : 0 < μ₂ := by dsimp only [μ₂]; positivity
    have hmean₂ : ∑ i : Fin K, ∑ j : Fin r, (unifR j).toReal * score₂ i j ≤ μ₂ := by
      have hsum_eq : ∑ i : Fin K, ∑ j : Fin r, (unifR j).toReal * score₂ i j =
          (1 / (r : ℝ)) * (#(Finset.univ.filter fun ij : Fin K × Fin r ↦
            ij.1 ∈ I_far e.1 ∧ e.1 ∈ (ω ij).1.edges) : ℝ) := by
        simp only [unifR, uniformFinsetPMF_apply, Finset.mem_univ, ↓reduceIte, Finset.card_univ,
          Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast, ← Finset.mul_sum]
        rw [← one_div]
        congr 1
        rw [show (∑ i : Fin K, ∑ j : Fin r, score₂ i j) =
            ∑ ij : Fin K × Fin r, score₂ ij.1 ij.2 from
          (Fintype.sum_prod_type fun ij : Fin K × Fin r ↦ score₂ ij.1 ij.2).symm]
        simp only [Finset.card_filter, Nat.cast_sum, score₂]
        refine Finset.sum_congr rfl fun ij _ ↦ by split_ifs <;> simp
      rw [hsum_eq]
      have hlt := (hω_load e.1 e.2).le
      calc
        (1 / (r : ℝ)) * (#(Finset.univ.filter fun ij : Fin K × Fin r ↦
            ij.1 ∈ I_far e.1 ∧ e.1 ∈ (ω ij).1.edges) : ℝ)
          ≤ (1 / (r : ℝ)) * (4 * Real.exp 1 * ((r : ℝ) * μ)) :=
            mul_le_mul_of_nonneg_left hlt (by positivity)
        _ = μ₂ := by
            dsimp only [μ₂]
            have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            field_simp [hr0]
    let δ₂ : ℝ := M / μ₂ - 1
    have h1d₂ : 1 + δ₂ = M / μ₂ := by ring
    have hM_div_ge : Real.exp 1 ≤ M / μ₂ := by
      rw [le_div_iff₀ hμ₂_pos]
      dsimp only [μ₂]
      linarith [show Real.exp 1 * (4 * Real.exp 1 * μ) = 4 * Real.exp 1 ^ 2 * μ by ring]
    have hδ₂_nn : 0 ≤ δ₂ := by
      have : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      linarith
    have hsub_ev : A_bad e ⊆ {J : Fin K → Fin r | (1 + δ₂) * μ₂ ≤ ∑ i : Fin K, score₂ i (J i)} := by
      intro J hJ
      simp only [A_bad, Set.mem_ofPred_eq] at hJ ⊢
      rw [h1d₂, div_mul_cancel₀ _ hμ₂_pos.ne']
      have hsum_eq : ∑ i : Fin K, score₂ i (J i) =
          (#((I_far e.1).filter fun i ↦ e.1 ∈ (ω (i, J i)).1.edges) : ℝ) := by
        rw [← Finset.sum_subset (Finset.subset_univ (I_far e.1))]
        · simp only [Finset.card_filter, Nat.cast_sum, score₂]
          refine Finset.sum_congr rfl fun i hi ↦ by
            by_cases h2 : e.1 ∈ (ω (i, J i)).1.edges <;> simp [hi, h2]
        · intro i _ hi
          simp [score₂, hi]
      rw [hsum_eq]
      exact hJ.le
    have hmono : (π₂.toOuterMeasure (A_bad e)).toReal ≤
        (π₂.toOuterMeasure {J : Fin K → Fin r |
          (1 + δ₂) * μ₂ ≤ ∑ i : Fin K, score₂ i (J i)}).toReal :=
      ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top π₂ _)
        (MeasureTheory.measure_mono hsub_ev)
    have hch := Cslib.Probability.PMF.pi_sum_ge_one_add_mul_le_exp_log
      (fun _ : Fin K ↦ unifR) score₂ hscore₂ hmean₂ hδ₂_nn
    refine (hmono.trans hch).trans (Real.exp_le_exp.mpr ?_)
    have hlog_eq : Real.log (1 + δ₂) = 1 + Real.log (M / (4 * Real.exp 1 ^ 2 * μ)) := by
      have hratio : 1 + δ₂ = Real.exp 1 * (M / (4 * Real.exp 1 ^ 2 * μ)) := by
        rw [h1d₂]
        dsimp only [μ₂]
        field_simp [hμ.ne', (Real.exp_pos 1).ne']
      have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) hM_low
      rw [hratio, Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
    rw [hlog_eq]
    have hcalc : μ₂ * (δ₂ - (1 + δ₂) * (1 + Real.log (M / (4 * Real.exp 1 ^ 2 * μ)))) =
        -μ₂ - M * Real.log (M / (4 * Real.exp 1 ^ 2 * μ)) := by
      have hmul : (1 + δ₂) * μ₂ = M := by rw [h1d₂, div_mul_cancel₀ _ hμ₂_pos.ne']
      linear_combination -Real.log (M / (4 * Real.exp 1 ^ 2 * μ)) * hmul
    linarith
  have hlll_pos := Cslib.Probability.PMF.pi_iInter_compl_pos
    (fun _ : Fin K ↦ unifR) A_bad vbl hA_dep hdeg_lll hA_prob hlll
  obtain ⟨J, hJ_good, _⟩ :=
    (Cslib.Probability.PMF.toOuterMeasure_toReal_pos_iff π₂ _).mp hlll_pos
  refine ⟨fun i ↦ ω (i, J i), fun i ↦ hω_len i (J i), fun e he ↦ ?_⟩
  have hnotA : J ∉ A_bad ⟨e, he⟩ := by
    have := Set.mem_iInter.mp hJ_good ⟨e, he⟩
    simpa only [Set.mem_compl_iff] using this
  simp only [A_bad, Set.mem_ofPred_eq, not_lt] at hnotA
  have hcount_eq : ∑ i : Fin K, (ω (i, J i)).1.edges.count e =
      #{i : Fin K | e ∈ (ω (i, J i)).1.edges} := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hm : e ∈ (ω (i, J i)).1.edges
    · rw [ite_eq_left hm, List.count_eq_one_of_mem (ω (i, J i)).2.isTrail.edges_nodup hm]
    · rw [ite_eq_right hm, List.count_eq_zero.mpr hm]
  have hsplit_card : #{i : Fin K | e ∈ (ω (i, J i)).1.edges} ≤
      #(Finset.univ \ I_far e) + #((I_far e).filter fun i ↦ e ∈ (ω (i, J i)).1.edges) := by
    have hsub : Finset.univ.filter (fun i : Fin K ↦ e ∈ (ω (i, J i)).1.edges) ⊆
        (Finset.univ \ I_far e) ∪ (I_far e).filter (fun i ↦ e ∈ (ω (i, J i)).1.edges) := by
      intro i hi
      by_cases hfar : i ∈ I_far e
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hfar, (Finset.mem_filter.mp hi).2⟩)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hfar⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hnat_le : ((∑ i : Fin K, (ω (i, J i)).1.edges.count e : ℕ) : ℝ) ≤
      (B_near : ℝ) + (#((I_far e).filter fun i ↦ e ∈ (ω (i, J i)).1.edges) : ℝ) := by
    have h1 : ∑ i : Fin K, (ω (i, J i)).1.edges.count e ≤
        B_near + #((I_far e).filter fun i ↦ e ∈ (ω (i, J i)).1.edges) :=
      hcount_eq.le.trans (hsplit_card.trans (Nat.add_le_add_right (hnear e he) _))
    exact_mod_cast h1
  linarith

end BundleLLL

end PaperLib.ExpanderRouting
