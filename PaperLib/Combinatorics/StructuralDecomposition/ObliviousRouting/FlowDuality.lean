module

public import PaperLib.Combinatorics.ObliviousRouting.RackeTree

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Finite-Dimensional Flow–Cut Duality and Weighted Shortest-Path Distances

This module establishes the finite-dimensional linear-programming duality tools used in the
Harrelson–Hildrum–Rao (`[HHR03]`) hierarchical oblivious-routing proof:

1. **Weighted shortest-path distances**: Bellman–Ford `|U|`-step dynamic programming
   `PaperLib.SimpleGraph.weightedDist` on finite simple graphs, yielding nonnegativity, symmetry,
   triangle inequality, edge-Lipschitzness, and existence of achieving simple paths.
2. **Level-set cut decomposition**: `PaperLib.SimpleGraph.sum_mul_le_of_cut_bound`, decomposing
   nonnegative vertex potentials into nested level sets without sorting.
3. **Multicommodity flow–cut duality**:
   `PaperLib.SimpleGraph.exists_multicommodity_flow_of_dist_le`, proved directly via
   finite-dimensional Hahn–Banach separation.
4. **Per-source sink-capacity flow duality**:
   `PaperLib.SimpleGraph.exists_perSource_sink_flow_of_cut_le`, routing vertex supplies into sink
   capacities under edge capacities with per-source flow decomposition directly from cut bounds.

## References

- C. Harrelson, K. Hildrum, and S. Rao, *A polynomial-time tree decomposition to minimize
  congestion*, Proc. 15th Annual ACM Symposium on Parallelism in Algorithms and Architectures
  (SPAA), 2003, pp. 34–43.
- T. Leighton and S. Rao, *Multicommodity max-flow min-cut theorems and their use in designing
  approximation algorithms*, J. ACM **46** (1999), no. 6, 787–832.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph Finset Function
open scoped BigOperators

section WalkLength

variable {U : Type*}

/-- Total edge length of a walk `p` under a symmetric edge-length function `ℓ : Sym2 U → ℝ`. -/
@[expose] def walkLength {H : SimpleGraph U} (ℓ : Sym2 U → ℝ) {u v : U}
    (p : H.Walk u v) : ℝ :=
  (p.edges.map ℓ).sum

/-- Definitional expansion of `walkLength`. -/
theorem walkLength_def {H : SimpleGraph U} (ℓ : Sym2 U → ℝ) {u v : U} (p : H.Walk u v) :
    walkLength ℓ p = (p.edges.map ℓ).sum := rfl

/-- The nil walk has length `0`. -/
@[simp] theorem walkLength_nil {H : SimpleGraph U} (ℓ : Sym2 U → ℝ) (u : U) :
    walkLength ℓ (Walk.nil (G := H) (u := u)) = 0 := rfl

/-- Length of a `cons` walk splits off the first edge. -/
@[simp] theorem walkLength_cons {H : SimpleGraph U} (ℓ : Sym2 U → ℝ) {u v w : U}
    (h : H.Adj u v) (p : H.Walk v w) :
    walkLength ℓ (Walk.cons h p) = ℓ s(u, v) + walkLength ℓ p := rfl

/-- `walkLength` is additive under walk concatenation. -/
theorem walkLength_append {H : SimpleGraph U} (ℓ : Sym2 U → ℝ) {u v w : U}
    (p : H.Walk u v) (q : H.Walk v w) :
    walkLength ℓ (p.append q) = walkLength ℓ p + walkLength ℓ q := by
  simp [walkLength_def, Walk.edges_append]

/-- Reversing a walk preserves its weighted length. -/
theorem walkLength_reverse {H : SimpleGraph U} (ℓ : Sym2 U → ℝ) {u v : U} (p : H.Walk u v) :
    walkLength ℓ p.reverse = walkLength ℓ p := by
  simp [walkLength_def, Walk.edges_reverse]

/-- Nonnegative edge lengths give nonnegative walk lengths. -/
theorem walkLength_nonneg {H : SimpleGraph U} {ℓ : Sym2 U → ℝ} (hℓ : ∀ e, 0 ≤ ℓ e)
    {u v : U} (p : H.Walk u v) : 0 ≤ walkLength ℓ p := by
  induction p with
  | nil => simp
  | cons h _ ih => exact add_nonneg (hℓ _) ih

/-- Mapping a walk along a subgraph inclusion preserves its weighted length. -/
theorem walkLength_mapLe {H₁ H₂ : SimpleGraph U} (hsub : H₁ ≤ H₂) (ℓ : Sym2 U → ℝ)
    {u v : U} (p : H₁.Walk u v) :
    walkLength ℓ (p.mapLe hsub) = walkLength ℓ p := by
  induction p with
  | nil => rfl
  | cons h w ih => exact congrArg (ℓ s(_, _) + ·) ih

private lemma sum_toFinset_le_list_sum_map {α : Type*} [DecidableEq α] (f : α → ℝ)
    (hf : ∀ x, 0 ≤ f x) (l : List α) :
    ∑ x ∈ l.toFinset, f x ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.toFinset_cons, List.map_cons, List.sum_cons]
    by_cases ha : a ∈ t.toFinset
    · rw [Finset.insert_eq_of_mem ha]
      linarith [hf a]
    · rw [Finset.sum_insert ha]
      linarith

/-- Bypassing cycles in a walk does not increase weighted length when `ℓ ≥ 0`. -/
theorem walkLength_bypass_le [DecidableEq U] {H : SimpleGraph U} {ℓ : Sym2 U → ℝ}
    (hℓ : ∀ e, 0 ≤ ℓ e) {u v : U} (p : H.Walk u v) :
    walkLength ℓ p.bypass ≤ walkLength ℓ p := by
  rw [walkLength_def, walkLength_def]
  have hnodup : p.bypass.edges.Nodup := p.bypass_isPath.isTrail.edges_nodup
  have hsub : p.bypass.edges.toFinset ⊆ p.edges.toFinset := by
    intro e he
    rw [List.mem_toFinset] at he ⊢
    exact p.edges_bypass_subset_edges he
  calc (p.bypass.edges.map ℓ).sum
      = ∑ e ∈ p.bypass.edges.toFinset, ℓ e := (List.sum_toFinset _ hnodup).symm
    _ ≤ ∑ e ∈ p.edges.toFinset, ℓ e :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ ↦ hℓ e
    _ ≤ (p.edges.map ℓ).sum := sum_toFinset_le_list_sum_map ℓ hℓ p.edges

end WalkLength

section WeightedDist

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- `k`-step Bellman–Ford dynamic programming distance in `WithTop ℝ`. -/
@[expose] def bfDist (H : SimpleGraph U) [DecidableRel H.Adj] (ℓ : Sym2 U → ℝ) :
    ℕ → U → U → WithTop ℝ
  | 0, u, v => if u = v then (0 : ℝ) else ⊤
  | k + 1, u, v =>
      min (bfDist H ℓ k u v)
        ((H.neighborFinset u).inf fun w ↦ (ℓ s(u, w) : WithTop ℝ) + bfDist H ℓ k w v)

private lemma bfDist_mono (H : SimpleGraph U) [DecidableRel H.Adj] (ℓ : Sym2 U → ℝ)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (u v : U) :
    bfDist H ℓ k₂ u v ≤ bfDist H ℓ k₁ u v := by
  induction hk with
  | refl => exact le_rfl
  | step _ ih => exact (min_le_left _ _).trans ih

private lemma bfDist_step_le (H : SimpleGraph U) [DecidableRel H.Adj] (ℓ : Sym2 U → ℝ)
    (k : ℕ) (u w v : U) (hadj : H.Adj u w) :
    bfDist H ℓ (k + 1) u v ≤ (ℓ s(u, w) : WithTop ℝ) + bfDist H ℓ k w v := by
  refine (min_le_right _ _).trans ?_
  have hw : w ∈ H.neighborFinset u := (mem_neighborFinset H u w).mpr hadj
  exact Finset.inf_le hw

private lemma bfDist_le_walkLength_aux {H : SimpleGraph U} [DecidableRel H.Adj]
    (ℓ : Sym2 U → ℝ) {u v : U} (p : H.Walk u v) :
    bfDist H ℓ p.length u v ≤ (walkLength ℓ p : WithTop ℝ) := by
  induction p with
  | nil => simp [bfDist]
  | @cons u w v h p ih =>
    rw [Walk.length_cons, walkLength_cons]
    have h1 := bfDist_step_le H ℓ p.length u w v h
    have h2 : (ℓ s(u, w) : WithTop ℝ) + bfDist H ℓ p.length w v ≤
        (ℓ s(u, w) : WithTop ℝ) + (walkLength ℓ p : WithTop ℝ) :=
      add_le_add le_rfl ih
    exact h1.trans (by simpa [WithTop.coe_add] using h2)

/-- Every walk of length at most `k` upper-bounds `bfDist H ℓ k`. -/
theorem bfDist_le_walkLength {H : SimpleGraph U} [DecidableRel H.Adj] (ℓ : Sym2 U → ℝ)
    {k : ℕ} {u v : U} (p : H.Walk u v) (hlen : p.length ≤ k) :
    bfDist H ℓ k u v ≤ (walkLength ℓ p : WithTop ℝ) :=
  (bfDist_mono H ℓ hlen u v).trans (bfDist_le_walkLength_aux ℓ p)

private lemma exists_walk_of_bfDist_eq {H : SimpleGraph U} [DecidableRel H.Adj]
    (ℓ : Sym2 U → ℝ) (k : ℕ) (u v : U) (d : ℝ) (hd : bfDist H ℓ k u v = (d : WithTop ℝ)) :
    ∃ p : H.Walk u v, p.length ≤ k ∧ walkLength ℓ p = d := by
  induction k generalizing u d with
  | zero =>
    simp only [bfDist] at hd
    split_ifs at hd with huv
    · subst huv
      exact ⟨Walk.nil, le_rfl, WithTop.coe_eq_coe.mp hd⟩
    · exact absurd hd WithTop.top_ne_coe
  | succ k ih =>
    simp only [bfDist] at hd
    set s := (H.neighborFinset u).inf fun w ↦ (ℓ s(u, w) : WithTop ℝ) + bfDist H ℓ k w v
    rcases le_total (bfDist H ℓ k u v) s with hle | hle
    · rw [min_eq_left hle] at hd
      obtain ⟨p, hlen, hp⟩ := ih u d hd
      exact ⟨p, hlen.trans (Nat.le_succ k), hp⟩
    · rw [min_eq_right hle] at hd
      have hne : (H.neighborFinset u).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        simp [s, hemp] at hd
      obtain ⟨w, hw, hw_eq⟩ := Finset.exists_mem_eq_inf (H.neighborFinset u) hne
        (fun w ↦ (ℓ s(u, w) : WithTop ℝ) + bfDist H ℓ k w v)
      have hw_val : (ℓ s(u, w) : WithTop ℝ) + bfDist H ℓ k w v = (d : WithTop ℝ) := by
        rw [← hw_eq]; exact hd
      cases hbf : bfDist H ℓ k w v with
      | top =>
        rw [hbf, WithTop.add_top] at hw_val
        exact absurd hw_val WithTop.top_ne_coe
      | coe dw =>
        rw [hbf, ← WithTop.coe_add, WithTop.coe_eq_coe] at hw_val
        obtain ⟨p, hlen, hp⟩ := ih w dw hbf
        have hadj : H.Adj u w := (mem_neighborFinset H u w).mp hw
        refine ⟨Walk.cons hadj p, ?_, ?_⟩
        · rw [Walk.length_cons]; omega
        · rw [walkLength_cons, hp, hw_val]

/-- Weighted shortest-path distance in a finite graph `H` under edge lengths `ℓ : Sym2 U → ℝ`
(returns `0` if `u` and `v` are unreachable). -/
@[expose] noncomputable def weightedDist (H : SimpleGraph U) [DecidableRel H.Adj]
    (ℓ : Sym2 U → ℝ) (u v : U) : ℝ :=
  (bfDist H ℓ (Fintype.card U) u v).untopD 0

/-- `bfDist` at step `|U|` is finite iff `u` and `v` are reachable in `H`. -/
theorem bfDist_card_ne_top_iff {H : SimpleGraph U} [DecidableRel H.Adj]
    (ℓ : Sym2 U → ℝ) {u v : U} :
    bfDist H ℓ (Fintype.card U) u v ≠ ⊤ ↔ H.Reachable u v := by
  constructor
  · intro hne
    cases h : bfDist H ℓ (Fintype.card U) u v with
    | top => exact absurd h hne
    | coe d =>
      obtain ⟨p, -, -⟩ := exists_walk_of_bfDist_eq ℓ (Fintype.card U) u v d h
      exact ⟨p⟩
  · intro ⟨p⟩ htop
    have hle := bfDist_le_walkLength ℓ p.bypass (le_of_lt p.bypass_isPath.length_lt)
    rw [htop] at hle
    exact WithTop.not_top_le_coe _ hle

/-- On reachable pairs, `bfDist H ℓ |U| u v` equals `(weightedDist H ℓ u v : WithTop ℝ)`. -/
theorem bfDist_card_eq_coe_weightedDist {H : SimpleGraph U} [DecidableRel H.Adj]
    (ℓ : Sym2 U → ℝ) {u v : U} (hreach : H.Reachable u v) :
    bfDist H ℓ (Fintype.card U) u v = (weightedDist H ℓ u v : WithTop ℝ) := by
  have hne := (bfDist_card_ne_top_iff ℓ).mpr hreach
  cases h : bfDist H ℓ (Fintype.card U) u v with
  | top => exact absurd h hne
  | coe d => simp [weightedDist, h]

/-- For `ℓ ≥ 0`, `weightedDist H ℓ u v` is at most the length of any `u`-to-`v` walk in `H`. -/
theorem weightedDist_le_walkLength {H : SimpleGraph U} [DecidableRel H.Adj]
    {ℓ : Sym2 U → ℝ} (hℓ : ∀ e, 0 ≤ ℓ e) {u v : U} (p : H.Walk u v) :
    weightedDist H ℓ u v ≤ walkLength ℓ p := by
  have hreach : H.Reachable u v := ⟨p⟩
  have h1 := bfDist_le_walkLength ℓ p.bypass (le_of_lt p.bypass_isPath.length_lt)
  rw [bfDist_card_eq_coe_weightedDist ℓ hreach, WithTop.coe_le_coe] at h1
  exact h1.trans (walkLength_bypass_le hℓ p)

/-- Whenever `u` and `v` are reachable in `H` and `ℓ ≥ 0`, there is a simple path achieving
`weightedDist H ℓ u v`. -/
theorem exists_path_walkLength_eq_weightedDist {H : SimpleGraph U} [DecidableRel H.Adj]
    {ℓ : Sym2 U → ℝ} (hℓ : ∀ e, 0 ≤ ℓ e) {u v : U} (hreach : H.Reachable u v) :
    ∃ p : H.Path u v, walkLength ℓ p.1 = weightedDist H ℓ u v := by
  have hcoe := bfDist_card_eq_coe_weightedDist ℓ hreach
  obtain ⟨p, -, hp⟩ := exists_walk_of_bfDist_eq ℓ (Fintype.card U) u v (weightedDist H ℓ u v) hcoe
  refine ⟨⟨p.bypass, p.bypass_isPath⟩, le_antisymm ?_ ?_⟩
  · exact (walkLength_bypass_le hℓ p).trans hp.le
  · exact weightedDist_le_walkLength hℓ p.bypass

/-- Distance from a vertex to itself is `0` whenever `ℓ ≥ 0`. -/
theorem weightedDist_self {H : SimpleGraph U} [DecidableRel H.Adj]
    {ℓ : Sym2 U → ℝ} (hℓ : ∀ e, 0 ≤ ℓ e) (u : U) :
    weightedDist H ℓ u u = 0 := by
  obtain ⟨p, hp⟩ := exists_path_walkLength_eq_weightedDist hℓ (Reachable.refl (G := H) u)
  exact le_antisymm (by simpa using weightedDist_le_walkLength hℓ (Walk.nil (G := H) (u := u)))
    (hp ▸ walkLength_nonneg hℓ p.1)

/-- Nonnegativity of `weightedDist` when `ℓ ≥ 0`. -/
theorem weightedDist_nonneg {H : SimpleGraph U} [DecidableRel H.Adj]
    {ℓ : Sym2 U → ℝ} (hℓ : ∀ e, 0 ≤ ℓ e) (u v : U) :
    0 ≤ weightedDist H ℓ u v := by
  by_cases hreach : H.Reachable u v
  · obtain ⟨p, hp⟩ := exists_path_walkLength_eq_weightedDist hℓ hreach
    exact hp ▸ walkLength_nonneg hℓ p.1
  · cases h : bfDist H ℓ (Fintype.card U) u v with
    | top => simp [weightedDist, h]
    | coe d =>
      obtain ⟨p, -, -⟩ := exists_walk_of_bfDist_eq ℓ (Fintype.card U) u v d h
      exact absurd ⟨p⟩ hreach

/-- Symmetry of `weightedDist` on reachable pairs when `ℓ ≥ 0`. -/
theorem weightedDist_symm {H : SimpleGraph U} [DecidableRel H.Adj]
    {ℓ : Sym2 U → ℝ} (hℓ : ∀ e, 0 ≤ ℓ e) {u v : U} (hreach : H.Reachable u v) :
    weightedDist H ℓ u v = weightedDist H ℓ v u := by
  obtain ⟨p, hp⟩ := exists_path_walkLength_eq_weightedDist hℓ hreach
  obtain ⟨q, hq⟩ := exists_path_walkLength_eq_weightedDist hℓ hreach.symm
  refine le_antisymm ?_ ?_
  · calc weightedDist H ℓ u v ≤ walkLength ℓ q.1.reverse := weightedDist_le_walkLength hℓ _
      _ = weightedDist H ℓ v u := by rw [walkLength_reverse, hq]
  · calc weightedDist H ℓ v u ≤ walkLength ℓ p.1.reverse := weightedDist_le_walkLength hℓ _
      _ = weightedDist H ℓ u v := by rw [walkLength_reverse, hp]

/-- Triangle inequality for `weightedDist` on reachable pairs when `ℓ ≥ 0`. -/
theorem weightedDist_triangle {H : SimpleGraph U} [DecidableRel H.Adj]
    {ℓ : Sym2 U → ℝ} (hℓ : ∀ e, 0 ≤ ℓ e) {u v w : U}
    (huv : H.Reachable u v) (hvw : H.Reachable v w) :
    weightedDist H ℓ u w ≤ weightedDist H ℓ u v + weightedDist H ℓ v w := by
  obtain ⟨p, hp⟩ := exists_path_walkLength_eq_weightedDist hℓ huv
  obtain ⟨q, hq⟩ := exists_path_walkLength_eq_weightedDist hℓ hvw
  calc weightedDist H ℓ u w ≤ walkLength ℓ (p.1.append q.1) := weightedDist_le_walkLength hℓ _
    _ = weightedDist H ℓ u v + weightedDist H ℓ v w := by rw [walkLength_append, hp, hq]

/-- Edge-Lipschitz bound: `|weightedDist H ℓ u x - weightedDist H ℓ u y| ≤ ℓ s(x, y)` for adjacent
vertices `x, y` reachable from `u`. -/
theorem abs_weightedDist_sub_le {H : SimpleGraph U} [DecidableRel H.Adj]
    {ℓ : Sym2 U → ℝ} (hℓ : ∀ e, 0 ≤ ℓ e) {u x y : U}
    (hux : H.Reachable u x) (hxy : H.Adj x y) :
    |weightedDist H ℓ u x - weightedDist H ℓ u y| ≤ ℓ s(x, y) := by
  have huy : H.Reachable u y := hux.trans hxy.reachable
  have h1 : weightedDist H ℓ u y ≤ weightedDist H ℓ u x + ℓ s(x, y) := by
    have hxy_d : weightedDist H ℓ x y ≤ ℓ s(x, y) := by
      simpa using weightedDist_le_walkLength hℓ (Walk.cons hxy Walk.nil)
    linarith [weightedDist_triangle hℓ hux hxy.reachable]
  have h2 : weightedDist H ℓ u x ≤ weightedDist H ℓ u y + ℓ s(x, y) := by
    have hyx_d : weightedDist H ℓ y x ≤ ℓ s(x, y) := by
      simpa [Sym2.eq_swap] using weightedDist_le_walkLength hℓ (Walk.cons hxy.symm Walk.nil)
    linarith [weightedDist_triangle hℓ huy hxy.symm.reachable]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Monotonicity of `weightedDist` under spanning subgraph inclusion `H₁ ≤ H₂`. -/
theorem weightedDist_anti {H₁ H₂ : SimpleGraph U} [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
    (hsub : H₁ ≤ H₂) {ℓ : Sym2 U → ℝ} (hℓ : ∀ e, 0 ≤ ℓ e) {u v : U}
    (hreach : H₁.Reachable u v) :
    weightedDist H₂ ℓ u v ≤ weightedDist H₁ ℓ u v := by
  obtain ⟨p, hp⟩ := exists_path_walkLength_eq_weightedDist hℓ hreach
  exact (weightedDist_le_walkLength hℓ (p.1.mapLe hsub)).trans_eq
    ((walkLength_mapLe hsub ℓ p.1).trans hp)

/-- Antitonicity of `bfDist` at step `|U|` under spanning subgraph inclusion `H₁ ≤ H₂`. -/
theorem bfDist_card_anti {H₁ H₂ : SimpleGraph U} [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
    (hsub : H₁ ≤ H₂) {ℓ : Sym2 U → ℝ} (hℓ : ∀ e, 0 ≤ ℓ e) (u v : U) :
    bfDist H₂ ℓ (Fintype.card U) u v ≤ bfDist H₁ ℓ (Fintype.card U) u v := by
  by_cases hreach : H₁.Reachable u v
  · have hreach₂ : H₂.Reachable u v := by
      obtain ⟨p⟩ := hreach
      exact ⟨p.mapLe hsub⟩
    rw [bfDist_card_eq_coe_weightedDist ℓ hreach, bfDist_card_eq_coe_weightedDist ℓ hreach₂,
      WithTop.coe_le_coe]
    exact weightedDist_anti hsub hℓ hreach
  · have htop : bfDist H₁ ℓ (Fintype.card U) u v = ⊤ :=
      not_ne_iff.mp fun hne ↦ hreach ((bfDist_card_ne_top_iff ℓ).mp hne)
    rw [htop]
    exact le_top

end WeightedDist

section LevelSetCut

/-- Symmetric absolute difference `|φ x - φ y|` lifted to unordered pairs `Sym2 U`. -/
@[expose] def sym2AbsDiff {U : Type*} (φ : U → ℝ) : Sym2 U → ℝ :=
  Sym2.lift ⟨fun x y ↦ |φ x - φ y|, fun x y ↦ abs_sub_comm (φ x) (φ y)⟩

/-- Evaluation of `sym2AbsDiff` on `s(x, y)`. -/
@[simp] theorem sym2AbsDiff_mk {U : Type*} (φ : U → ℝ) (x y : U) :
    sym2AbsDiff φ s(x, y) = |φ x - φ y| := rfl

variable {U : Type*} [Fintype U] [DecidableEq U]

private lemma sum_mul_le_of_cut_bound_aux {H : SimpleGraph U} [DecidableRel H.Adj]
    (μ c : U → ℝ) (M : ℝ)
    (n : ℕ) :
    ∀ (φ : U → ℝ), (∀ u, 0 ≤ φ u) →
      (Finset.univ.filter fun u ↦ 0 < φ u).card ≤ n →
      (∀ T : Finset U, T.Nonempty → (∀ u ∈ T, 0 < φ u) →
        ∑ u ∈ T, μ u ≤ ∑ u ∈ T, c u + M * ((H.edgeBoundaryFinset T).card : ℝ)) →
      ∑ u, μ u * φ u ≤ ∑ u, c u * φ u + M * ∑ e ∈ H.edgeFinset, sym2AbsDiff φ e := by
  induction n with
  | zero =>
    intro φ hφ hcard _
    have hzero : ∀ u, φ u = 0 := fun u ↦ by
      have hemp : Finset.univ.filter (fun v ↦ 0 < φ v) = ∅ :=
        Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
      have hnot : ¬(0 < φ u) := by
        intro hpos
        have hmem : u ∈ Finset.univ.filter (fun v ↦ 0 < φ v) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ u, hpos⟩
        rw [hemp] at hmem
        exact Finset.notMem_empty u hmem
      linarith [hφ u]
    simp only [hzero, mul_zero, Finset.sum_const_zero]
    have hcongr : ∑ e ∈ H.edgeFinset, sym2AbsDiff φ e = 0 := by
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      induction e using Sym2.ind with
      | _ x y => simp [sym2AbsDiff_mk, hzero]
    rw [hcongr, mul_zero, add_zero]
  | succ n ih =>
    intro φ hφ hcard hcut
    set T := Finset.univ.filter fun u ↦ 0 < φ u
    by_cases hT : T.Nonempty
    · obtain ⟨u₀, hu₀T, hu₀min⟩ := Finset.exists_min_image T φ hT
      set m := φ u₀
      have hm_pos : 0 < m := (Finset.mem_filter.mp hu₀T).2
      let φ' : U → ℝ := fun u ↦ if u ∈ T then φ u - m else 0
      have hφ'_nonneg : ∀ u, 0 ≤ φ' u := fun u ↦ by
        dsimp only [φ']
        split_ifs with hu
        · linarith [hu₀min u hu]
        · exact le_rfl
      have hφ_eq : ∀ u, φ u = φ' u + if u ∈ T then m else 0 := fun u ↦ by
        dsimp only [φ']
        split_ifs with hu
        · ring
        · have hnot : ¬(0 < φ u) := fun hpos ↦ hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hpos⟩)
          linarith [hφ u]
      have hsupp_sub : (Finset.univ.filter fun u ↦ 0 < φ' u) ⊂ T := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨fun u hu ↦ ?_, fun heq ↦ ?_⟩
        · have hpos := (Finset.mem_filter.mp hu).2
          by_contra huT
          simp [φ', huT] at hpos
        · have hmem : u₀ ∈ Finset.univ.filter fun u ↦ 0 < φ' u := heq ▸ hu₀T
          have hpos := (Finset.mem_filter.mp hmem).2
          simp [φ', hu₀T, m] at hpos
      have hcard' : (Finset.univ.filter fun u ↦ 0 < φ' u).card ≤ n := by
        have := Finset.card_lt_card hsupp_sub
        omega
      have hcut' : ∀ S : Finset U, S.Nonempty → (∀ u ∈ S, 0 < φ' u) →
          ∑ u ∈ S, μ u ≤ ∑ u ∈ S, c u + M * ((H.edgeBoundaryFinset S).card : ℝ) := by
        intro S hS hSpos
        refine hcut S hS fun u hu ↦ ?_
        have hu' : u ∈ Finset.univ.filter fun v ↦ 0 < φ' v :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ u, hSpos u hu⟩
        exact (Finset.mem_filter.mp (hsupp_sub.subset hu')).2
      have hIH := ih φ' hφ'_nonneg hcard' hcut'
      have hcutT := hcut T hT fun u hu ↦ (Finset.mem_filter.mp hu).2
      have hedge : ∑ e ∈ H.edgeFinset, sym2AbsDiff φ e =
          (∑ e ∈ H.edgeFinset, sym2AbsDiff φ' e) + m * ((H.edgeBoundaryFinset T).card : ℝ) := by
        have hstep : ∀ e ∈ H.edgeFinset,
            sym2AbsDiff φ e =
              sym2AbsDiff φ' e + if e ∈ H.edgeBoundaryFinset T then m else 0 := by
          intro e he
          induction e using Sym2.ind with
          | _ x y =>
            have hxy : H.Adj x y := mem_edgeFinset.mp he
            rw [sym2AbsDiff_mk, sym2AbsDiff_mk]
            have hmem : (s(x, y) ∈ H.edgeBoundaryFinset T) ↔
                (x ∈ T ∧ y ∉ T ∨ y ∈ T ∧ x ∉ T) := by
              rw [sym2_mem_edgeBoundaryFinset_iff]; simp [hxy]
            simp only [hmem]
            by_cases hx : x ∈ T <;> by_cases hy : y ∈ T
            · simp [φ', hx, hy]
            · have hy0 : φ y = 0 := by
                have hnot : ¬(0 < φ y) := fun h ↦ hy (Finset.mem_filter.mpr ⟨Finset.mem_univ y, h⟩)
                linarith [hφ y]
              have hxm : m ≤ φ x := hu₀min x hx
              simp only [φ', hx, hy, ↓reduceIte, hy0, sub_zero, true_and, not_false_eq_true,
                true_or]
              rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
              ring
            · have hx0 : φ x = 0 := by
                have hnot : ¬(0 < φ x) := fun h ↦ hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩)
                linarith [hφ x]
              have hym : m ≤ φ y := hu₀min y hy
              simp only [φ', hx, hy, ↓reduceIte, hx0, zero_sub, abs_neg, not_false_eq_true,
                and_true, or_true]
              rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
              ring
            · have hx0 : φ x = 0 := by
                have hnot : ¬(0 < φ x) := fun h ↦ hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩)
                linarith [hφ x]
              have hy0 : φ y = 0 := by
                have hnot : ¬(0 < φ y) := fun h ↦ hy (Finset.mem_filter.mpr ⟨Finset.mem_univ y, h⟩)
                linarith [hφ y]
              simp [φ', hx, hy, hx0, hy0]
        rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
        congr 1
        have hsub : H.edgeBoundaryFinset T ⊆ H.edgeFinset := fun e he ↦
          mem_edgeFinset.mpr (mem_edgeBoundaryFinset_iff.mp he).1
        rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub, Finset.sum_const, nsmul_eq_mul,
          mul_comm]
      have hsum_μ : ∑ u, μ u * φ u = (∑ u, μ u * φ' u) + m * ∑ u ∈ T, μ u := by
        have h1 : ∀ u, μ u * φ u = μ u * φ' u + if u ∈ T then μ u * m else 0 := fun u ↦ by
          rw [hφ_eq u]; split_ifs <;> ring
        rw [Finset.sum_congr rfl (fun u _ ↦ h1 u), Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_mul, mul_comm]
      have hsum_c : ∑ u, c u * φ u = (∑ u, c u * φ' u) + m * ∑ u ∈ T, c u := by
        have h1 : ∀ u, c u * φ u = c u * φ' u + if u ∈ T then c u * m else 0 := fun u ↦ by
          rw [hφ_eq u]; split_ifs <;> ring
        rw [Finset.sum_congr rfl (fun u _ ↦ h1 u), Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_mul, mul_comm]
      rw [hsum_μ, hsum_c, hedge]
      nlinarith [mul_le_mul_of_nonneg_left hcutT hm_pos.le]
    · have hemp : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hT
      have hcard0 : T.card ≤ n := by rw [hemp]; exact Nat.zero_le n
      exact ih φ hφ hcard0 hcut

/-- **Level-set cut decomposition**: if every nonempty subset `T` of `{u | 0 < φ u}` satisfies
`∑ u ∈ T, μ u ≤ ∑ u ∈ T, c u + M * |∂_H T|`, then
`∑ u, μ u * φ u ≤ ∑ u, c u * φ u + M * ∑ e ∈ H.edgeFinset, |φ e.1 - φ e.2|`. -/
theorem sum_mul_le_of_cut_bound {H : SimpleGraph U} [DecidableRel H.Adj]
    (μ c φ : U → ℝ) (M : ℝ) (hφ : ∀ u, 0 ≤ φ u)
    (hcut : ∀ T : Finset U, T.Nonempty → (∀ u ∈ T, 0 < φ u) →
      ∑ u ∈ T, μ u ≤ ∑ u ∈ T, c u + M * ((H.edgeBoundaryFinset T).card : ℝ)) :
    ∑ u, μ u * φ u ≤ ∑ u, c u * φ u + M * ∑ e ∈ H.edgeFinset, sym2AbsDiff φ e :=
  sum_mul_le_of_cut_bound_aux μ c M (Fintype.card U) φ hφ
    ((Finset.card_le_univ _).trans_eq rfl) hcut

end LevelSetCut

section HahnBanachHelpers

private lemma linearMap_apply_eq_sum_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : (ι → ℝ) →L[ℝ] ℝ) (x : ι → ℝ) :
    φ x = ∑ i, φ (Pi.single i 1) * x i := by
  have hx : x = ∑ i : ι, x i • Pi.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm]

private lemma coeff_nonneg_of_bdd_below_box {ι : Type*} [DecidableEq ι]
    (φ : (ι → ℝ) →L[ℝ] ℝ) (cap : ι → ℝ) (t : ℝ)
    (h : ∀ y : ι → ℝ, (∀ i, y i ≤ cap i) → t < φ y) (i : ι) :
    φ (Pi.single i 1) ≤ 0 := by
  by_contra hpos
  push Not at hpos
  let R : ℝ := max 0 ((φ cap - t) / φ (Pi.single i 1) + 1)
  have hR : 0 ≤ R := le_max_left _ _
  let y : ι → ℝ := cap - R • Pi.single i 1
  have hy : ∀ j, y j ≤ cap j := fun j ↦ by
    simp only [y, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    split_ifs
    · linarith
    · linarith
  have hlt := h y hy
  have hval : φ y = φ cap - R * φ (Pi.single i 1) := by
    simp [y, map_sub, map_smul, smul_eq_mul]
  rw [hval] at hlt
  have hR_ge : (φ cap - t) / φ (Pi.single i 1) + 1 ≤ R := le_max_right _ _
  have hmul : φ cap - t + φ (Pi.single i 1) ≤ R * φ (Pi.single i 1) := by
    have := mul_le_mul_of_nonneg_right hR_ge hpos.le
    rwa [add_mul, div_mul_cancel₀ _ hpos.ne', one_mul] at this
  linarith

end HahnBanachHelpers

section MulticommodityDuality

variable {U : Type*} [Fintype U] [DecidableEq U]

private abbrev EdgeIdx (H : SimpleGraph U) [DecidableRel H.Adj] := {e : Sym2 U // e ∈ H.edgeFinset}

private abbrev FlowSpace (U : Type*) := U → U → ℝ

private def unitFlowLoadSet (H : SimpleGraph U) [DecidableRel H.Adj] (u v : U) :
    Set (FlowSpace U × (EdgeIdx H → ℝ)) :=
  {p | H.IsUnitFlow u v p.1 ∧
    (∀ x y, (h : H.Adj x y) → |p.1 x y| ≤ p.2 ⟨s(x, y), mem_edgeFinset.mpr h⟩) ∧
    ∀ e, 0 ≤ p.2 e ∧ p.2 e ≤ 1}

private lemma unitFlowLoadSet_convex (H : SimpleGraph U) [DecidableRel H.Adj] (u v : U) :
    Convex ℝ (unitFlowLoadSet H u v) := by
  intro ⟨f₁, b₁⟩ h₁ ⟨f₂, b₂⟩ h₂ a b ha hb hab
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · exact (h₁.1.1.smul a).add (h₂.1.1.smul b)
  · intro x
    change flowDiv (a • f₁ + b • f₂) x = _
    rw [flowDiv_add, flowDiv_smul, flowDiv_smul, h₁.1.2 x, h₂.1.2 x]
    have h1 : a * ((if x = u then 1 else 0) - (if x = v then 1 else 0)) +
        b * ((if x = u then 1 else 0) - (if x = v then 1 else 0)) =
        (a + b) * ((if x = u then 1 else 0) - (if x = v then 1 else 0)) := by ring
    rw [h1, hab, one_mul]
  · intro x y hadj
    change |a * f₁ x y + b * f₂ x y| ≤ a * b₁ _ + b * b₂ _
    calc |a * f₁ x y + b * f₂ x y|
        ≤ |a * f₁ x y| + |b * f₂ x y| := abs_add_le _ _
      _ = a * |f₁ x y| + b * |f₂ x y| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * b₁ ⟨s(x, y), mem_edgeFinset.mpr hadj⟩ +
            b * b₂ ⟨s(x, y), mem_edgeFinset.mpr hadj⟩ :=
          add_le_add (mul_le_mul_of_nonneg_left (h₁.2.1 x y hadj) ha)
            (mul_le_mul_of_nonneg_left (h₂.2.1 x y hadj) hb)
  · intro e
    change 0 ≤ a * b₁ e + b * b₂ e ∧ a * b₁ e + b * b₂ e ≤ 1
    exact ⟨add_nonneg (mul_nonneg ha (h₁.2.2 e).1) (mul_nonneg hb (h₂.2.2 e).1), by
      nlinarith [(h₁.2.2 e).2, (h₂.2.2 e).2]⟩

private lemma unitFlowLoadSet_isCompact (H : SimpleGraph U) [DecidableRel H.Adj] (u v : U) :
    IsCompact (unitFlowLoadSet H u v) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have h1 : IsClosed {p : FlowSpace U × (EdgeIdx H → ℝ) | ∀ x y, p.1 y x = -p.1 x y} := by
      simp_rw [Set.ofPred_forall]
      refine isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ isClosed_eq ?_ ?_
      · fun_prop
      · fun_prop
    have h2 : IsClosed {p : FlowSpace U × (EdgeIdx H → ℝ) | ∀ x y, ¬H.Adj x y → p.1 x y = 0} := by
      simp_rw [Set.ofPred_forall]
      refine isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ isClosed_iInter fun _ ↦
        isClosed_eq (by fun_prop) continuous_const
    have h3 : IsClosed {p : FlowSpace U × (EdgeIdx H → ℝ) |
        ∀ x, flowDiv p.1 x = (if x = u then 1 else 0) - (if x = v then 1 else 0)} := by
      simp_rw [Set.ofPred_forall]
      refine isClosed_iInter fun x ↦ isClosed_eq ?_ continuous_const
      unfold flowDiv; fun_prop
    have h4 : IsClosed {p : FlowSpace U × (EdgeIdx H → ℝ) |
        ∀ x y, (h : H.Adj x y) → |p.1 x y| ≤ p.2 ⟨s(x, y), mem_edgeFinset.mpr h⟩} := by
      simp_rw [Set.ofPred_forall]
      refine isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ isClosed_iInter fun h ↦
        isClosed_le (by fun_prop) (by fun_prop)
    have h5 : IsClosed {p : FlowSpace U × (EdgeIdx H → ℝ) | ∀ e, 0 ≤ p.2 e ∧ p.2 e ≤ 1} := by
      simp_rw [Set.ofPred_forall]
      refine isClosed_iInter fun e ↦ IsClosed.inter
        (isClosed_le continuous_const ((continuous_apply e).comp continuous_snd))
        (isClosed_le ((continuous_apply e).comp continuous_snd) continuous_const)
    have heq : unitFlowLoadSet H u v =
        ({p | ∀ x y, p.1 y x = -p.1 x y} ∩ {p | ∀ x y, ¬H.Adj x y → p.1 x y = 0}) ∩
        {p | ∀ x, flowDiv p.1 x = (if x = u then 1 else 0) - (if x = v then 1 else 0)} ∩
        {p | ∀ x y, (h : H.Adj x y) → |p.1 x y| ≤ p.2 ⟨s(x, y), mem_edgeFinset.mpr h⟩} ∩
        {p | ∀ e, 0 ≤ p.2 e ∧ p.2 e ≤ 1} := by
      ext p; simp [unitFlowLoadSet, isUnitFlow_def, isGraphFlow_def, and_assoc]
    rw [heq]
    exact (((h1.inter h2).inter h3).inter h4).inter h5
  · rw [Metric.isBounded_iff_subset_closedBall (0 : FlowSpace U × (EdgeIdx H → ℝ))]
    refine ⟨1, fun p hp ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
    refine ⟨?_, ?_⟩
    · refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun x ↦
        (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun y ↦ ?_
      rw [Real.norm_eq_abs]
      by_cases hadj : H.Adj x y
      · exact (hp.2.1 x y hadj).trans (hp.2.2 _).2
      · rw [hp.1.1.eq_zero_of_not_adj hadj, abs_zero]; exact zero_le_one
    · refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun e ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (hp.2.2 e).1]
      exact (hp.2.2 e).2

private lemma path_mem_unitFlowLoadSet {H : SimpleGraph U} [DecidableRel H.Adj]
    {u v : U} (p : H.Path u v) :
    (p.1.toUnitFlow, fun e : EdgeIdx H ↦ if e.1 ∈ p.1.edges then (1 : ℝ) else 0) ∈
      unitFlowLoadSet H u v := by
  refine ⟨p.1.isUnitFlow_toUnitFlow, fun x y _ ↦ ?_, fun e ↦ ?_⟩
  · rw [p.2.isTrail.abs_toUnitFlow_eq_ite x y]
  · dsimp only; split_ifs <;> norm_num

/-- **Multicommodity flow–cut LP duality**: on a finite connected simple graph `H`, a nonnegative
demand matrix `D` can be routed with edge congestion at most `lam ≥ 0` if (and only if) for every
nonnegative edge-length function `ℓ : Sym2 U → ℝ`,
`∑ u, ∑ v, D u v * weightedDist H ℓ u v ≤ lam * ∑ e ∈ H.edgeFinset, ℓ e`. -/
theorem exists_multicommodity_flow_of_dist_le {H : SimpleGraph U} [DecidableRel H.Adj]
    (hconn : H.Connected) (D : U → U → ℝ) (hD : ∀ u v, 0 ≤ D u v) {lam : ℝ} (hlam : 0 ≤ lam)
    (hdual : ∀ ℓ : Sym2 U → ℝ, (∀ e, 0 ≤ ℓ e) →
      ∑ u, ∑ v, D u v * weightedDist H ℓ u v ≤ lam * ∑ e ∈ H.edgeFinset, ℓ e) :
    ∃ f : U → U → U → U → ℝ,
      (∀ u v, H.IsUnitFlow u v (f u v)) ∧
      ∀ x y, ∑ u, ∑ v, D u v * |f u v x y| ≤ lam := by
  let P : Set ((U × U) → FlowSpace U × (EdgeIdx H → ℝ)) :=
    Set.univ.pi fun uv ↦ unitFlowLoadSet H uv.1 uv.2
  have hP_conv : Convex ℝ P := convex_pi fun uv _ ↦ unitFlowLoadSet_convex H uv.1 uv.2
  have hP_comp : IsCompact P := isCompact_univ_pi fun uv ↦ unitFlowLoadSet_isCompact H uv.1 uv.2
  let Lmap : ((U × U) → FlowSpace U × (EdgeIdx H → ℝ)) →ₗ[ℝ] (EdgeIdx H → ℝ) :=
    { toFun := fun z e ↦ ∑ u, ∑ v, D u v * (z (u, v)).2 e
      map_add' := fun z₁ z₂ ↦ by
        ext e; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c z ↦ by
        ext e; simp only [Pi.smul_apply, Prod.smul_snd, smul_eq_mul, RingHom.id_apply,
          Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by
            ring }
  let S : Set (EdgeIdx H → ℝ) := Lmap '' P
  have hS_conv : Convex ℝ S := hP_conv.linear_image Lmap
  have hS_comp : IsCompact S := hP_comp.image Lmap.continuous_of_finiteDimensional
  let B : Set (EdgeIdx H → ℝ) := {c | ∀ e, c e ≤ lam}
  have hB_conv : Convex ℝ B := by
    intro c₁ hc₁ c₂ hc₂ a b ha hb hab e
    change a * c₁ e + b * c₂ e ≤ lam
    nlinarith [hc₁ e, hc₂ e]
  have hB_closed : IsClosed B := by
    simp only [B, Set.ofPred_forall]
    exact isClosed_iInter fun e ↦ isClosed_le (continuous_apply e) continuous_const
  by_cases hdisj : Disjoint S B
  · exfalso
    obtain ⟨φ, t₁, t₂, hS_lt, ht, hB_gt⟩ :=
      geometric_hahn_banach_compact_closed hS_conv hS_comp hB_conv hB_closed hdisj
    have hcoeff_le : ∀ e : EdgeIdx H, φ (Pi.single e 1) ≤ 0 := fun e ↦
      coeff_nonneg_of_bdd_below_box φ (fun _ ↦ lam) t₂ (fun y hy ↦ hB_gt y hy) e
    let ℓ : Sym2 U → ℝ := fun e ↦
      if h : e ∈ H.edgeFinset then -φ (Pi.single ⟨e, h⟩ 1) else 0
    have hℓ_nonneg : ∀ e, 0 ≤ ℓ e := fun e ↦ by
      dsimp only [ℓ]; split_ifs with h
      · linarith [hcoeff_le ⟨e, h⟩]
      · exact le_rfl
    have hφ_eq : ∀ y : EdgeIdx H → ℝ, φ y = -∑ e : EdgeIdx H, ℓ e.1 * y e := fun y ↦ by
      rw [linearMap_apply_eq_sum_single φ y, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      have he : ℓ e.1 = -φ (Pi.single e 1) := by
        dsimp only [ℓ]; split_ifs with h
        · rfl
        · exact absurd e.2 h
      rw [he]; ring
    have hlam_gt : t₂ < -(lam * ∑ e ∈ H.edgeFinset, ℓ e) := by
      have hmem : (fun _ : EdgeIdx H ↦ lam) ∈ B := fun _ ↦ le_rfl
      have hgt := hB_gt _ hmem
      rw [hφ_eq] at hgt
      have hsum : ∑ e : EdgeIdx H, ℓ e.1 * lam = lam * ∑ e ∈ H.edgeFinset, ℓ e := by
        rw [← Finset.sum_mul, mul_comm, Finset.sum_coe_sort H.edgeFinset ℓ]
      rwa [hsum] at hgt
    have hex_path : ∀ u v : U, ∃ p : H.Path u v, walkLength ℓ p.1 = weightedDist H ℓ u v :=
      fun u v ↦ exists_path_walkLength_eq_weightedDist hℓ_nonneg (hconn.preconnected u v)
    choose p hp using hex_path
    let z : (U × U) → FlowSpace U × (EdgeIdx H → ℝ) := fun uv ↦
      ((p uv.1 uv.2).1.toUnitFlow, fun e : EdgeIdx H ↦
        if e.1 ∈ (p uv.1 uv.2).1.edges then (1 : ℝ) else 0)
    have hzP : z ∈ P := fun uv _ ↦ path_mem_unitFlowLoadSet (p uv.1 uv.2)
    have hlt := hS_lt (Lmap z) ⟨z, hzP, rfl⟩
    rw [hφ_eq] at hlt
    have hobj : ∑ e : EdgeIdx H, ℓ e.1 * Lmap z e =
        ∑ u, ∑ v, D u v * weightedDist H ℓ u v := by
      have h1 : ∀ u v : U, ∑ e : EdgeIdx H, ℓ e.1 *
          (if e.1 ∈ (p u v).1.edges then (1 : ℝ) else 0) = weightedDist H ℓ u v := fun u v ↦ by
        rw [← hp u v, walkLength_def]
        have hnodup : (p u v).1.edges.Nodup := (p u v).2.isTrail.edges_nodup
        rw [← List.sum_toFinset _ hnodup]
        have hsub : (p u v).1.edges.toFinset ⊆ H.edgeFinset := fun e he ↦ by
          rw [List.mem_toFinset] at he
          exact mem_edgeFinset.mpr ((p u v).1.edges_subset_edgeSet he)
        have hcoe : ∑ e : EdgeIdx H, ℓ e.1 * (if e.1 ∈ (p u v).1.edges then (1 : ℝ) else 0) =
            ∑ e ∈ H.edgeFinset, ℓ e * (if e ∈ (p u v).1.edges.toFinset then (1 : ℝ) else 0) := by
          rw [← Finset.sum_coe_sort H.edgeFinset]
          refine Finset.sum_congr rfl fun e _ ↦ by simp [List.mem_toFinset]
        rw [hcoe]
        simp_rw [mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub]
      calc ∑ e : EdgeIdx H, ℓ e.1 * ∑ u, ∑ v, D u v *
            (if e.1 ∈ (p u v).1.edges then (1 : ℝ) else 0)
          = ∑ e : EdgeIdx H, ∑ u, ∑ v,
              D u v * (ℓ e.1 * (if e.1 ∈ (p u v).1.edges then (1 : ℝ) else 0)) := by
            refine Finset.sum_congr rfl fun e _ ↦ ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ by ring
        _ = ∑ u, ∑ v, D u v * ∑ e : EdgeIdx H,
              ℓ e.1 * (if e.1 ∈ (p u v).1.edges then (1 : ℝ) else 0) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun v _ ↦ (Finset.mul_sum _ _ _).symm
        _ = ∑ u, ∑ v, D u v * weightedDist H ℓ u v :=
            Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by rw [h1 u v]
    rw [hobj] at hlt
    linarith [hdual ℓ hℓ_nonneg]
  · rw [Set.not_disjoint_iff] at hdisj
    obtain ⟨y, ⟨z, hzP, rfl⟩, hyB⟩ := hdisj
    refine ⟨fun u v ↦ (z (u, v)).1, fun u v ↦ (hzP (u, v) trivial).1, fun x y ↦ ?_⟩
    by_cases hadj : H.Adj x y
    · have hle := hyB ⟨s(x, y), mem_edgeFinset.mpr hadj⟩
      refine le_trans ?_ hle
      exact Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦
        mul_le_mul_of_nonneg_left ((hzP (u, v) trivial).2.1 x y hadj) (hD u v)
    · have hzero : ∑ u, ∑ v, D u v * |(z (u, v)).1 x y| = 0 :=
        Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ by
          have hz0 : (z (u, v)).1 x y = 0 := (hzP (u, v) trivial).1.1.eq_zero_of_not_adj hadj
          rw [hz0, abs_zero, mul_zero]
      rwa [hzero]

end MulticommodityDuality

section PerSourceSinkDuality

variable {U : Type*} [Fintype U] [DecidableEq U]

private def sourceFlowSet (H : SimpleGraph U) [DecidableRel H.Adj] (u : U) (supply : ℝ) :
    Set (FlowSpace U × (U → ℝ) × (EdgeIdx H → ℝ)) :=
  {p | H.IsGraphFlow p.1 ∧
    (∀ x, flowDiv p.1 x = (if x = u then supply else 0) - p.2.1 x) ∧
    (∀ x, 0 ≤ p.2.1 x ∧ p.2.1 x ≤ supply) ∧
    (∀ x y, (h : H.Adj x y) → |p.1 x y| ≤ p.2.2 ⟨s(x, y), mem_edgeFinset.mpr h⟩) ∧
    ∀ e, 0 ≤ p.2.2 e ∧ p.2.2 e ≤ supply}

private lemma sourceFlowSet_convex (H : SimpleGraph U) [DecidableRel H.Adj] (u : U) (supply : ℝ) :
    Convex ℝ (sourceFlowSet H u supply) := by
  intro ⟨f₁, s₁, b₁⟩ h₁ ⟨f₂, s₂, b₂⟩ h₂ a b ha hb hab
  refine ⟨(h₁.1.smul a).add (h₂.1.smul b), ?_, ?_, ?_, ?_⟩
  · intro x
    change flowDiv (a • f₁ + b • f₂) x =
      (if x = u then supply else 0) - (a * s₁ x + b * s₂ x)
    rw [flowDiv_add, flowDiv_smul, flowDiv_smul, h₁.2.1 x, h₂.2.1 x]
    have h1 : a * ((if x = u then supply else 0) - s₁ x) +
        b * ((if x = u then supply else 0) - s₂ x) =
        (a + b) * (if x = u then supply else 0) - (a * s₁ x + b * s₂ x) := by ring
    rw [h1, hab, one_mul]
  · intro x
    change 0 ≤ a * s₁ x + b * s₂ x ∧ a * s₁ x + b * s₂ x ≤ supply
    refine ⟨add_nonneg (mul_nonneg ha (h₁.2.2.1 x).1) (mul_nonneg hb (h₂.2.2.1 x).1), ?_⟩
    calc a * s₁ x + b * s₂ x
        ≤ a * supply + b * supply :=
          add_le_add (mul_le_mul_of_nonneg_left (h₁.2.2.1 x).2 ha)
            (mul_le_mul_of_nonneg_left (h₂.2.2.1 x).2 hb)
      _ = (a + b) * supply := by ring
      _ = supply := by rw [hab, one_mul]
  · intro x y hadj
    change |a * f₁ x y + b * f₂ x y| ≤ a * b₁ _ + b * b₂ _
    calc |a * f₁ x y + b * f₂ x y|
        ≤ |a * f₁ x y| + |b * f₂ x y| := abs_add_le _ _
      _ = a * |f₁ x y| + b * |f₂ x y| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * b₁ ⟨s(x, y), mem_edgeFinset.mpr hadj⟩ +
            b * b₂ ⟨s(x, y), mem_edgeFinset.mpr hadj⟩ :=
          add_le_add (mul_le_mul_of_nonneg_left (h₁.2.2.2.1 x y hadj) ha)
            (mul_le_mul_of_nonneg_left (h₂.2.2.2.1 x y hadj) hb)
  · intro e
    change 0 ≤ a * b₁ e + b * b₂ e ∧ a * b₁ e + b * b₂ e ≤ supply
    refine ⟨add_nonneg (mul_nonneg ha (h₁.2.2.2.2 e).1) (mul_nonneg hb (h₂.2.2.2.2 e).1), ?_⟩
    calc a * b₁ e + b * b₂ e
        ≤ a * supply + b * supply :=
          add_le_add (mul_le_mul_of_nonneg_left (h₁.2.2.2.2 e).2 ha)
            (mul_le_mul_of_nonneg_left (h₂.2.2.2.2 e).2 hb)
      _ = (a + b) * supply := by ring
      _ = supply := by rw [hab, one_mul]

private lemma sourceFlowSet_isCompact (H : SimpleGraph U) [DecidableRel H.Adj] (u : U)
    {supply : ℝ} (hsup : 0 ≤ supply) :
    IsCompact (sourceFlowSet H u supply) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have h1 : IsClosed {p : FlowSpace U × (U → ℝ) × (EdgeIdx H → ℝ) |
        ∀ x y, p.1 y x = -p.1 x y} := by
      simp_rw [Set.ofPred_forall]
      exact isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
        isClosed_eq (by fun_prop) (by fun_prop)
    have h2 : IsClosed {p : FlowSpace U × (U → ℝ) × (EdgeIdx H → ℝ) |
        ∀ x y, ¬H.Adj x y → p.1 x y = 0} := by
      simp_rw [Set.ofPred_forall]
      exact isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ isClosed_iInter fun _ ↦
        isClosed_eq (by fun_prop) continuous_const
    have h3 : IsClosed {p : FlowSpace U × (U → ℝ) × (EdgeIdx H → ℝ) |
        ∀ x, flowDiv p.1 x = (if x = u then supply else 0) - p.2.1 x} := by
      simp_rw [Set.ofPred_forall]
      refine isClosed_iInter fun x ↦ isClosed_eq ?_ (by fun_prop)
      unfold flowDiv; fun_prop
    have h4 : IsClosed {p : FlowSpace U × (U → ℝ) × (EdgeIdx H → ℝ) |
        ∀ x, 0 ≤ p.2.1 x ∧ p.2.1 x ≤ supply} := by
      simp_rw [Set.ofPred_forall]
      exact isClosed_iInter fun x ↦ IsClosed.inter
        (isClosed_le continuous_const
          ((continuous_apply x).comp (continuous_fst.comp continuous_snd)))
        (isClosed_le ((continuous_apply x).comp (continuous_fst.comp continuous_snd))
          continuous_const)
    have h5 : IsClosed {p : FlowSpace U × (U → ℝ) × (EdgeIdx H → ℝ) |
        ∀ x y, (h : H.Adj x y) → |p.1 x y| ≤ p.2.2 ⟨s(x, y), mem_edgeFinset.mpr h⟩} := by
      simp_rw [Set.ofPred_forall]
      exact isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ isClosed_iInter fun h ↦
        isClosed_le (by fun_prop) (by fun_prop)
    have h6 : IsClosed {p : FlowSpace U × (U → ℝ) × (EdgeIdx H → ℝ) |
        ∀ e, 0 ≤ p.2.2 e ∧ p.2.2 e ≤ supply} := by
      simp_rw [Set.ofPred_forall]
      exact isClosed_iInter fun e ↦ IsClosed.inter
        (isClosed_le continuous_const
          ((continuous_apply e).comp (continuous_snd.comp continuous_snd)))
        (isClosed_le ((continuous_apply e).comp (continuous_snd.comp continuous_snd))
          continuous_const)
    have heq : sourceFlowSet H u supply =
        ({p | ∀ x y, p.1 y x = -p.1 x y} ∩ {p | ∀ x y, ¬H.Adj x y → p.1 x y = 0}) ∩
        {p | ∀ x, flowDiv p.1 x = (if x = u then supply else 0) - p.2.1 x} ∩
        {p | ∀ x, 0 ≤ p.2.1 x ∧ p.2.1 x ≤ supply} ∩
        {p | ∀ x y, (h : H.Adj x y) → |p.1 x y| ≤ p.2.2 ⟨s(x, y), mem_edgeFinset.mpr h⟩} ∩
        {p | ∀ e, 0 ≤ p.2.2 e ∧ p.2.2 e ≤ supply} := by
      ext p; simp [sourceFlowSet, isGraphFlow_def, and_assoc]
    rw [heq]
    exact ((((h1.inter h2).inter h3).inter h4).inter h5).inter h6
  · rw [Metric.isBounded_iff_subset_closedBall (0 : FlowSpace U × (U → ℝ) × (EdgeIdx H → ℝ))]
    refine ⟨supply, fun p hp ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
    refine ⟨?_, ?_⟩
    · refine (pi_norm_le_iff_of_nonneg hsup).mpr fun x ↦
        (pi_norm_le_iff_of_nonneg hsup).mpr fun y ↦ ?_
      rw [Real.norm_eq_abs]
      by_cases hadj : H.Adj x y
      · exact (hp.2.2.2.1 x y hadj).trans (hp.2.2.2.2 _).2
      · rw [hp.1.eq_zero_of_not_adj hadj, abs_zero]; exact hsup
    · rw [Prod.norm_def, max_le_iff]
      refine ⟨(pi_norm_le_iff_of_nonneg hsup).mpr fun x ↦ ?_,
        (pi_norm_le_iff_of_nonneg hsup).mpr fun e ↦ ?_⟩
      · rw [Real.norm_eq_abs, abs_of_nonneg (hp.2.2.1 x).1]; exact (hp.2.2.1 x).2
      · rw [Real.norm_eq_abs, abs_of_nonneg (hp.2.2.2.2 e).1]; exact (hp.2.2.2.2 e).2

private lemma path_mem_sourceFlowSet {H : SimpleGraph U} [DecidableRel H.Adj]
    {u v : U} {supply : ℝ} (hsup : 0 ≤ supply) (p : H.Path u v) :
    (supply • p.1.toUnitFlow,
      (fun x ↦ if x = v then supply else 0),
      (fun e : EdgeIdx H ↦ if e.1 ∈ p.1.edges then supply else 0)) ∈
        sourceFlowSet H u supply := by
  refine ⟨p.1.isGraphFlow_toUnitFlow.smul supply, fun x ↦ ?_, fun x ↦ ?_,
    fun x y _ ↦ ?_, fun e ↦ ?_⟩
  · change flowDiv (supply • p.1.toUnitFlow) x =
      (if x = u then supply else 0) - (if x = v then supply else 0)
    rw [flowDiv_smul, p.1.isUnitFlow_toUnitFlow.2 x]
    split_ifs <;> ring
  · dsimp only; exact ⟨by split_ifs <;> linarith, by split_ifs <;> linarith⟩
  · change |supply * p.1.toUnitFlow x y| ≤ if s(x, y) ∈ p.1.edges then supply else 0
    rw [abs_mul, abs_of_nonneg hsup, p.2.isTrail.abs_toUnitFlow_eq_ite x y]
    split_ifs <;> linarith
  · dsimp only; exact ⟨by split_ifs <;> linarith, by split_ifs <;> linarith⟩

/-- **Per-source sink-capacity flow duality**: on a finite connected simple graph `H`, if vertex
supplies `μ ≥ 0` and sink capacities `c ≥ 0` satisfy the cut bound
`∑ u ∈ T, μ u ≤ ∑ u ∈ T, c u + M * |∂_H T|` for every `T : Finset U` (with `M ≥ 0`), then there
exist per-source flows `F u` and nonnegative sink shares `s u` routing each `μ u` into `s u` with
total sink load `∑ u, s u v ≤ c v` and total edge load `∑ u, |F u x y| ≤ M`. -/
theorem exists_perSource_sink_flow_of_cut_le {H : SimpleGraph U} [DecidableRel H.Adj]
    (hconn : H.Connected) (μ c : U → ℝ) (hμ : ∀ u, 0 ≤ μ u) (hc : ∀ u, 0 ≤ c u)
    {M : ℝ} (hM : 0 ≤ M)
    (hcut : ∀ T : Finset U,
      ∑ u ∈ T, μ u ≤ ∑ u ∈ T, c u + M * ((H.edgeBoundaryFinset T).card : ℝ)) :
    ∃ (F : U → U → U → ℝ) (s : U → U → ℝ),
      (∀ u, H.IsGraphFlow (F u)) ∧
      (∀ u x, flowDiv (F u) x = (if x = u then μ u else 0) - s u x) ∧
      (∀ u x, 0 ≤ s u x) ∧
      (∀ v, ∑ u, s u v ≤ c v) ∧
      (∀ x y, ∑ u, |F u x y| ≤ M) := by
  let P : Set (U → FlowSpace U × (U → ℝ) × (EdgeIdx H → ℝ)) :=
    Set.univ.pi fun u ↦ sourceFlowSet H u (μ u)
  have hP_conv : Convex ℝ P := convex_pi fun u _ ↦ sourceFlowSet_convex H u (μ u)
  have hP_comp : IsCompact P := isCompact_univ_pi fun u ↦ sourceFlowSet_isCompact H u (hμ u)
  let Lmap : (U → FlowSpace U × (U → ℝ) × (EdgeIdx H → ℝ)) →ₗ[ℝ]
      (U ⊕ EdgeIdx H → ℝ) :=
    { toFun := fun z idx ↦ match idx with
        | Sum.inl v => ∑ u, (z u).2.1 v
        | Sum.inr e => ∑ u, (z u).2.2 e
      map_add' := fun z₁ z₂ ↦ by
        ext idx; cases idx <;> simp [Finset.sum_add_distrib]
      map_smul' := fun a z ↦ by
        ext idx; cases idx <;>
          simp [Pi.smul_apply, smul_eq_mul, Finset.mul_sum] }
  let cap : U ⊕ EdgeIdx H → ℝ := fun idx ↦ match idx with
    | Sum.inl v => c v
    | Sum.inr _ => M
  let S : Set (U ⊕ EdgeIdx H → ℝ) := Lmap '' P
  have hS_conv : Convex ℝ S := hP_conv.linear_image Lmap
  have hS_comp : IsCompact S := hP_comp.image Lmap.continuous_of_finiteDimensional
  let B : Set (U ⊕ EdgeIdx H → ℝ) := {y | ∀ idx, y idx ≤ cap idx}
  have hB_conv : Convex ℝ B := by
    intro y₁ hy₁ y₂ hy₂ a b ha hb hab idx
    change a * y₁ idx + b * y₂ idx ≤ cap idx
    calc a * y₁ idx + b * y₂ idx
        ≤ a * cap idx + b * cap idx :=
          add_le_add (mul_le_mul_of_nonneg_left (hy₁ idx) ha)
            (mul_le_mul_of_nonneg_left (hy₂ idx) hb)
      _ = (a + b) * cap idx := by ring
      _ = cap idx := by rw [hab, one_mul]
  have hB_closed : IsClosed B := by
    simp only [B, Set.ofPred_forall]
    exact isClosed_iInter fun idx ↦ isClosed_le (continuous_apply idx) continuous_const
  by_cases hdisj : Disjoint S B
  · exfalso
    obtain ⟨φ, t₁, t₂, hS_lt, ht, hB_gt⟩ :=
      geometric_hahn_banach_compact_closed hS_conv hS_comp hB_conv hB_closed hdisj
    have hcoeff_le : ∀ idx : U ⊕ EdgeIdx H, φ (Pi.single idx 1) ≤ 0 := fun idx ↦
      coeff_nonneg_of_bdd_below_box φ cap t₂ (fun y hy ↦ hB_gt y hy) idx
    let π : U → ℝ := fun v ↦ -φ (Pi.single (Sum.inl v) 1)
    let ℓ : Sym2 U → ℝ := fun e ↦
      if h : e ∈ H.edgeFinset then -φ (Pi.single (Sum.inr ⟨e, h⟩) 1) else 0
    have hπ_nonneg : ∀ v, 0 ≤ π v := fun v ↦ by linarith [hcoeff_le (Sum.inl v)]
    have hℓ_nonneg : ∀ e, 0 ≤ ℓ e := fun e ↦ by
      dsimp only [ℓ]; split_ifs with h
      · linarith [hcoeff_le (Sum.inr ⟨e, h⟩)]
      · exact le_rfl
    have hφ_eq : ∀ y : U ⊕ EdgeIdx H → ℝ,
        φ y = -(∑ v : U, π v * y (Sum.inl v) + ∑ e : EdgeIdx H, ℓ e.1 * y (Sum.inr e)) :=
      fun y ↦ by
        rw [linearMap_apply_eq_sum_single φ y, Fintype.sum_sum_type, neg_add,
          ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
        congr 1
        · refine Finset.sum_congr rfl fun v _ ↦ by simp [π]
        · refine Finset.sum_congr rfl fun e _ ↦ ?_
          have he : ℓ e.1 = -φ (Pi.single (Sum.inr e) 1) := by
            dsimp only [ℓ]; split_ifs with h
            · rfl
            · exact absurd e.2 h
          rw [he]; ring
    have hcap_gt : t₂ < -(∑ v : U, π v * c v + M * ∑ e ∈ H.edgeFinset, ℓ e) := by
      have hgt := hB_gt cap (fun _ ↦ le_rfl)
      rw [hφ_eq] at hgt
      have h1 : ∑ e : EdgeIdx H, ℓ e.1 * M = M * ∑ e ∈ H.edgeFinset, ℓ e := by
        rw [← Finset.sum_mul, mul_comm, Finset.sum_coe_sort H.edgeFinset ℓ]
      have h2 : ∑ v : U, π v * cap (Sum.inl v) = ∑ v : U, π v * c v := rfl
      have h3 : ∑ e : EdgeIdx H, ℓ e.1 * cap (Sum.inr e) = M * ∑ e ∈ H.edgeFinset, ℓ e := h1
      rw [h2, h3] at hgt
      exact hgt
    have hex_min : ∀ u : U, ∃ v : U,
        ∀ w : U, weightedDist H ℓ u v + π v ≤ weightedDist H ℓ u w + π w := fun u ↦ by
      obtain ⟨v, -, hv⟩ := Finset.exists_min_image Finset.univ
        (fun w ↦ weightedDist H ℓ u w + π w) ⟨hconn.nonempty.some, Finset.mem_univ _⟩
      exact ⟨v, fun w ↦ hv w (Finset.mem_univ w)⟩
    choose vstar hvstar using hex_min
    let ψ : U → ℝ := fun u ↦ weightedDist H ℓ u (vstar u) + π (vstar u)
    have hψ_nonneg : ∀ u, 0 ≤ ψ u := fun u ↦
      add_nonneg (weightedDist_nonneg hℓ_nonneg u (vstar u)) (hπ_nonneg (vstar u))
    have hψ_le_π : ∀ u, ψ u ≤ π u := fun u ↦ by
      have := hvstar u u
      rwa [weightedDist_self hℓ_nonneg u, zero_add] at this
    have hψ_lip : ∀ x y, H.Adj x y → |ψ x - ψ y| ≤ ℓ s(x, y) := fun x y hxy ↦ by
      have hxy_d : weightedDist H ℓ x y ≤ ℓ s(x, y) := by
        simpa using weightedDist_le_walkLength hℓ_nonneg (Walk.cons hxy Walk.nil)
      have hyx_d : weightedDist H ℓ y x ≤ ℓ s(x, y) := by
        simpa [Sym2.eq_swap] using
          weightedDist_le_walkLength hℓ_nonneg (Walk.cons hxy.symm Walk.nil)
      have h1 : ψ x ≤ ψ y + ℓ s(x, y) := by
        have htri := weightedDist_triangle hℓ_nonneg (hconn.preconnected x y)
          (hconn.preconnected y (vstar y))
        have hmin := hvstar x (vstar y)
        linarith
      have h2 : ψ y ≤ ψ x + ℓ s(x, y) := by
        have htri := weightedDist_triangle hℓ_nonneg (hconn.preconnected y x)
          (hconn.preconnected x (vstar x))
        have hmin := hvstar y (vstar x)
        linarith
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hex_path : ∀ u : U, ∃ p : H.Path u (vstar u),
        walkLength ℓ p.1 = weightedDist H ℓ u (vstar u) := fun u ↦
      exists_path_walkLength_eq_weightedDist hℓ_nonneg (hconn.preconnected u (vstar u))
    choose p hp using hex_path
    let z : U → FlowSpace U × (U → ℝ) × (EdgeIdx H → ℝ) := fun u ↦
      (μ u • (p u).1.toUnitFlow,
        (fun x ↦ if x = vstar u then μ u else 0),
        (fun e : EdgeIdx H ↦ if e.1 ∈ (p u).1.edges then μ u else 0))
    have hzP : z ∈ P := fun u _ ↦ path_mem_sourceFlowSet (hμ u) (p u)
    have hlt := hS_lt (Lmap z) ⟨z, hzP, rfl⟩
    rw [hφ_eq] at hlt
    have hsum_sink : ∑ v : U, π v * Lmap z (Sum.inl v) = ∑ u, μ u * π (vstar u) := by
      change ∑ v : U, π v * ∑ u : U, (if v = vstar u then μ u else 0) = _
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      simp [mul_comm]
    have hsum_edge : ∑ e : EdgeIdx H, ℓ e.1 * Lmap z (Sum.inr e) =
        ∑ u, μ u * weightedDist H ℓ u (vstar u) := by
      change ∑ e : EdgeIdx H, ℓ e.1 * ∑ u : U, (if e.1 ∈ (p u).1.edges then μ u else 0) = _
      have h1 : ∀ u : U, ∑ e : EdgeIdx H, ℓ e.1 * (if e.1 ∈ (p u).1.edges then μ u else 0) =
          μ u * weightedDist H ℓ u (vstar u) := fun u ↦ by
        rw [← hp u, walkLength_def]
        have hnodup : (p u).1.edges.Nodup := (p u).2.isTrail.edges_nodup
        rw [← List.sum_toFinset _ hnodup]
        have hsub : (p u).1.edges.toFinset ⊆ H.edgeFinset := fun e he ↦ by
          rw [List.mem_toFinset] at he
          exact mem_edgeFinset.mpr ((p u).1.edges_subset_edgeSet he)
        have hcoe : ∑ e : EdgeIdx H, ℓ e.1 * (if e.1 ∈ (p u).1.edges then μ u else 0) =
            ∑ e ∈ H.edgeFinset, (if e ∈ (p u).1.edges.toFinset then μ u * ℓ e else 0) := by
          rw [← Finset.sum_coe_sort H.edgeFinset]
          refine Finset.sum_congr rfl fun e _ ↦ by
            simp only [List.mem_toFinset]; split_ifs <;> ring
        rw [hcoe, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub, ← Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun u _ ↦ h1 u
    have hobj : ∑ v : U, π v * Lmap z (Sum.inl v) +
        ∑ e : EdgeIdx H, ℓ e.1 * Lmap z (Sum.inr e) = ∑ u, μ u * ψ u := by
      rw [hsum_sink, hsum_edge, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ by dsimp only [ψ]; ring
    rw [hobj] at hlt
    have hlevel := sum_mul_le_of_cut_bound μ c ψ M hψ_nonneg (fun T _ _ ↦ hcut T)
    have hc_le : ∑ u, c u * ψ u ≤ ∑ u, π u * c u :=
      Finset.sum_le_sum fun u _ ↦ by
        rw [mul_comm (π u) (c u)]
        exact mul_le_mul_of_nonneg_left (hψ_le_π u) (hc u)
    have hlip_sum : ∑ e ∈ H.edgeFinset, sym2AbsDiff ψ e ≤ ∑ e ∈ H.edgeFinset, ℓ e := by
      refine Finset.sum_le_sum fun e he ↦ ?_
      induction e using Sym2.ind with
      | _ x y => exact hψ_lip x y (mem_edgeFinset.mp he)
    have hbound : ∑ u, μ u * ψ u ≤ ∑ v, π v * c v + M * ∑ e ∈ H.edgeFinset, ℓ e := by
      nlinarith [mul_le_mul_of_nonneg_left hlip_sum hM]
    linarith
  · rw [Set.not_disjoint_iff] at hdisj
    obtain ⟨y, ⟨z, hzP, rfl⟩, hyB⟩ := hdisj
    refine ⟨fun u ↦ (z u).1, fun u ↦ (z u).2.1,
      fun u ↦ (hzP u trivial).1,
      fun u x ↦ (hzP u trivial).2.1 x,
      fun u x ↦ (hzP u trivial).2.2.1 x |>.1,
      fun v ↦ hyB (Sum.inl v),
      fun x y ↦ ?_⟩
    by_cases hadj : H.Adj x y
    · have hle := hyB (Sum.inr ⟨s(x, y), mem_edgeFinset.mpr hadj⟩)
      exact (Finset.sum_le_sum fun u _ ↦ (hzP u trivial).2.2.2.1 x y hadj).trans hle
    · have hzero : ∑ u, |(z u).1 x y| = 0 :=
        Finset.sum_eq_zero fun u _ ↦ by
          have hz0 : (z u).1 x y = 0 := (hzP u trivial).1.eq_zero_of_not_adj hadj
          rw [hz0, abs_zero]
      rwa [hzero]

end PerSourceSinkDuality

end PaperLib.SimpleGraph
