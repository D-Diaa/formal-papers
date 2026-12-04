module

public import PaperLib.Probability.StochasticGeometry.EuclideanTour.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Data.Finset.Sort

/-!
# Minimum Euclidean Spanning Tree Length and Steele--Snyder Worst-Case Bound

This module defines the total edge length `ProbabilityTheory.treeEdgeLength` of a simple graph
on `Fin n` embedded in a pseudometric space `(X, dist)` and the minimum spanning tree length
`ProbabilityTheory.euclideanMSTLength`, proves the classical factor-$2$ deterministic sandwich
inequalities relating minimum spanning trees and shortest closed tours, establishes the
Steele--Snyder worst-case upper bound $4\sqrt{d}\,n^{1 - 1/d}$ on the $d$-dimensional unit
hypercube $[0, 1]^d$, and provides a linear-size edge-set lower bound for thresholded edge counts.

## Main declarations

* **Spanning tree edge length and minimum spanning tree length** (`namespace ProbabilityTheory`):
  - `ProbabilityTheory.treeEdgeLength`, `ProbabilityTheory.treeEdgeLength_def`,
    `ProbabilityTheory.treeEdgeLength_nonneg`, `ProbabilityTheory.treeEdgeLength_zero`,
    `ProbabilityTheory.treeEdgeLength_one`.
  - `ProbabilityTheory.euclideanMSTLength`, `ProbabilityTheory.euclideanMSTLength_def`,
    `ProbabilityTheory.euclideanMSTLength_nonneg`, `ProbabilityTheory.euclideanMSTLength_zero`,
    `ProbabilityTheory.euclideanMSTLength_one`, `ProbabilityTheory.euclideanMSTLength_two`,
    `ProbabilityTheory.euclideanMSTLength_le_treeEdgeLength`,
    `ProbabilityTheory.exists_isTree_euclideanMSTLength_eq`.
* **Deterministic MST vs. TSP comparison bounds** (`namespace ProbabilityTheory`):
  - `ProbabilityTheory.euclideanMSTLength_le_euclideanTourLength`: deleting one closing edge from an
    optimal cyclic tour produces a spanning path tree of total length at most
    `ProbabilityTheory.euclideanTourLength`.
  - `ProbabilityTheory.euclideanTourLength_le_two_mul_euclideanMSTLength`: doubling a minimum
    spanning tree produces an Eulerian closed walk of length twice the tree length, which shortcuts
    by the triangle inequality to a tour of length at most `2 * euclideanMSTLength x`.
* **Steele--Snyder worst-case hypercube upper bound** (`namespace ProbabilityTheory`):
  - `ProbabilityTheory.euclideanMSTLength_le_of_mem_unitCube`: for $d \ge 2$ and $n \ge 1$, any
    $n$ points in $[0, 1]^d$ admit a spanning tree of total Euclidean length at most
    $4\sqrt{d}\,n^{1 - 1/d}$.
* **Thresholded edge-set lower bound and planar witness** (`namespace ProbabilityTheory`):
  - `ProbabilityTheory.sum_pairDist_ge_of_card_le`: lower bound $((|E| - k)\,\delta)$ when at most
    $k$ edges in an ordered edge set $E$ have length at most $\delta \ge 0$.
  - `ProbabilityTheory.euclideanMSTLength_unitSquareCorners`: exact evaluation
    `euclideanMSTLength unitSquareCorners = 3` on the four corners of $[0, 1]^2$.
-/

@[expose] public section

namespace ProbabilityTheory

/-! ### 1. Spanning tree edge length and minimum spanning tree length -/

section SpanningTree

variable {X : Type*} [PseudoMetricSpace X]

/-- The total edge length of a simple graph `T` on `Fin n` with vertex positions `x : Fin n → X`,
summed over all unordered edges `{i, j}` represented with `i < j`. -/
noncomputable def treeEdgeLength {n : ℕ} (T : SimpleGraph (Fin n)) (x : Fin n → X) : ℝ := by
  classical
  exact ∑ i : Fin n, ∑ j : Fin n, if i < j ∧ T.Adj i j then dist (x i) (x j) else 0

/-- Definitional expansion of `ProbabilityTheory.treeEdgeLength`. -/
theorem treeEdgeLength_def {n : ℕ} (T : SimpleGraph (Fin n)) (x : Fin n → X) :
    treeEdgeLength T x =
      by classical
         exact ∑ i : Fin n, ∑ j : Fin n, if i < j ∧ T.Adj i j then dist (x i) (x j) else 0 :=
  rfl

/-- The total edge length of any simple graph is nonnegative. -/
theorem treeEdgeLength_nonneg {n : ℕ} (T : SimpleGraph (Fin n)) (x : Fin n → X) :
    0 ≤ treeEdgeLength T x := by
  classical
  rw [treeEdgeLength_def]
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  split_ifs
  · exact dist_nonneg
  · exact le_rfl

@[simp, grind =]
theorem treeEdgeLength_zero (T : SimpleGraph (Fin 0)) (x : Fin 0 → X) :
    treeEdgeLength T x = 0 := by
  simp [treeEdgeLength_def]

@[simp, grind =]
theorem treeEdgeLength_one (T : SimpleGraph (Fin 1)) (x : Fin 1 → X) :
    treeEdgeLength T x = 0 := by
  simp [treeEdgeLength_def]

private noncomputable def orderedEdges {n : ℕ} (T : SimpleGraph (Fin n)) :
    Finset (Fin n × Fin n) := by
  classical
  exact Finset.univ.filter fun e : Fin n × Fin n ↦ e.1 < e.2 ∧ T.Adj e.1 e.2

private lemma treeEdgeLength_eq_sum_orderedEdges {n : ℕ} (T : SimpleGraph (Fin n)) (x : Fin n → X) :
    treeEdgeLength T x = ∑ e ∈ orderedEdges T, dist (x e.1) (x e.2) := by
  classical
  rw [treeEdgeLength_def, ← Fintype.sum_prod_type', orderedEdges, Finset.sum_filter]

private lemma card_orderedEdges_eq_card_edgeFinset {n : ℕ} (T : SimpleGraph (Fin n))
    [DecidableRel T.Adj] :
    (orderedEdges T).card = T.edgeFinset.card := by
  classical
  refine Finset.card_bij (fun e _ ↦ s(e.1, e.2)) ?_ ?_ ?_
  · intro e he
    simp only [orderedEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
    simpa [SimpleGraph.mem_edgeFinset] using he.2
  · intro e₁ he₁ e₂ he₂ h
    simp only [orderedEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exfalso; exact lt_irrefl e₁.1 (he₁.1.trans (h2 ▸ he₂.1.trans_eq h1.symm))
  · intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ a b =>
      have hadj : T.Adj a b := he
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · refine ⟨(a, b), ?_, rfl⟩
        simp [orderedEdges, hlt, hadj]
      · exact absurd hadj (T.loopless.irrefl a)
      · refine ⟨(b, a), ?_, Sym2.eq_swap⟩
        simp [orderedEdges, hgt, hadj.symm]

private lemma treeEdgeLength_mono {n : ℕ} {T₁ T₂ : SimpleGraph (Fin n)} (hle : T₁ ≤ T₂)
    (x : Fin n → X) : treeEdgeLength T₁ x ≤ treeEdgeLength T₂ x := by
  classical
  rw [treeEdgeLength_def, treeEdgeLength_def]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd ⟨h1.1, hle h1.2⟩ h2
  · exact dist_nonneg
  · exact le_rfl

private lemma treeEdgeLength_two_of_isTree {T : SimpleGraph (Fin 2)} (hT : T.IsTree)
    (x : Fin 2 → X) : treeEdgeLength T x = dist (x 0) (x 1) := by
  classical
  have hadj : T.Adj 0 1 := by
    obtain ⟨w⟩ := hT.connected 0 1
    cases w with
    | @cons _ v _ huv _ =>
      fin_cases v
      · exact absurd huv (T.loopless.irrefl 0)
      · exact huv
  rw [treeEdgeLength_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [hadj]

/-- The minimum spanning tree length of `n` points `x : Fin n → X` in a pseudometric space,
defined as the infimum of `treeEdgeLength T x` over all trees `T` on `Fin n` when `1 ≤ n`, and `0`
when `n = 0`. -/
noncomputable def euclideanMSTLength {n : ℕ} (x : Fin n → X) : ℝ :=
  if 1 ≤ n then sInf {treeEdgeLength T x | (T : SimpleGraph (Fin n)) (_ : T.IsTree)} else 0

/-- Definitional expansion of `ProbabilityTheory.euclideanMSTLength`. -/
theorem euclideanMSTLength_def {n : ℕ} (x : Fin n → X) :
    euclideanMSTLength x =
      if 1 ≤ n then sInf {treeEdgeLength T x | (T : SimpleGraph (Fin n)) (_ : T.IsTree)} else 0 :=
  rfl

private lemma treeLengthSet_nonempty {n : ℕ} (hn : 1 ≤ n) (x : Fin n → X) :
    {treeEdgeLength T x | (T : SimpleGraph (Fin n)) (_ : T.IsTree)}.Nonempty :=
  ⟨treeEdgeLength (SimpleGraph.pathGraph n) x, SimpleGraph.pathGraph n,
    SimpleGraph.isTree_pathGraph.mpr (by omega), rfl⟩

private lemma treeLengthSet_finite {n : ℕ} (x : Fin n → X) :
    {treeEdgeLength T x | (T : SimpleGraph (Fin n)) (_ : T.IsTree)}.Finite := by
  refine (Set.finite_range fun T : SimpleGraph (Fin n) ↦ treeEdgeLength T x).subset ?_
  rintro _ ⟨T, _, rfl⟩
  exact ⟨T, rfl⟩

/-- For `1 ≤ n`, the minimum spanning tree length is attained by at least one spanning tree `T` on
`Fin n`. -/
theorem exists_isTree_euclideanMSTLength_eq {n : ℕ} (hn : 1 ≤ n) (x : Fin n → X) :
    ∃ T : SimpleGraph (Fin n), T.IsTree ∧ treeEdgeLength T x = euclideanMSTLength x := by
  classical
  rw [euclideanMSTLength_def, ite_eq_left_iff.mpr (fun h ↦ absurd hn h)]
  let F : Finset ℝ := (treeLengthSet_finite x).toFinset
  have hF : F.Nonempty :=
    (treeLengthSet_finite x).toFinset_nonempty.mpr (treeLengthSet_nonempty hn x)
  have hmem : F.min' hF ∈ F := Finset.min'_mem F hF
  have hcs :
      sInf {treeEdgeLength T x | (T : SimpleGraph (Fin n)) (_ : T.IsTree)} = F.min' hF := by
    refine le_antisymm ?_ ?_
    · exact csInf_le (treeLengthSet_finite x).bddBelow
        ((treeLengthSet_finite x).mem_toFinset.mp hmem)
    · refine le_csInf (treeLengthSet_nonempty hn x) fun y hy ↦ ?_
      exact Finset.min'_le F y ((treeLengthSet_finite x).mem_toFinset.mpr hy)
  obtain ⟨T, hT, hTeq⟩ := (treeLengthSet_finite x).mem_toFinset.mp hmem
  exact ⟨T, hT, hTeq.trans hcs.symm⟩

/-- The minimum spanning tree length is bounded above by the total edge length of any spanning
tree `T`. -/
theorem euclideanMSTLength_le_treeEdgeLength {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree)
    (x : Fin n → X) : euclideanMSTLength x ≤ treeEdgeLength T x := by
  have hn : 1 ≤ n := by
    have hpos : 0 < Fintype.card (Fin n) := Fintype.card_pos_iff.mpr hT.nonempty
    exact Nat.succ_le_of_lt (by simpa using hpos)
  rw [euclideanMSTLength_def, ite_eq_left_iff.mpr (fun h ↦ absurd hn h)]
  exact csInf_le (treeLengthSet_finite x).bddBelow ⟨T, hT, rfl⟩

/-- The minimum spanning tree length is always nonnegative. -/
theorem euclideanMSTLength_nonneg {n : ℕ} (x : Fin n → X) : 0 ≤ euclideanMSTLength x := by
  by_cases hn : 1 ≤ n
  · obtain ⟨T, _, hT⟩ := exists_isTree_euclideanMSTLength_eq hn x
    rw [← hT]
    exact treeEdgeLength_nonneg T x
  · rw [euclideanMSTLength_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hn)]

@[simp, grind =]
theorem euclideanMSTLength_zero (x : Fin 0 → X) : euclideanMSTLength x = 0 := by
  simp [euclideanMSTLength_def]

@[simp, grind =]
theorem euclideanMSTLength_one (x : Fin 1 → X) : euclideanMSTLength x = 0 := by
  refine le_antisymm ?_ (euclideanMSTLength_nonneg x)
  have htree : (SimpleGraph.pathGraph 1).IsTree := SimpleGraph.isTree_pathGraph.mpr (by decide)
  exact (euclideanMSTLength_le_treeEdgeLength htree x).trans_eq (treeEdgeLength_one _ x)

/-- For two points `x : Fin 2 → X`, the minimum spanning tree length equals `dist (x 0) (x 1)`. -/
theorem euclideanMSTLength_two (x : Fin 2 → X) :
    euclideanMSTLength x = dist (x 0) (x 1) := by
  obtain ⟨T, hT, hTeq⟩ := exists_isTree_euclideanMSTLength_eq (by decide : 1 ≤ 2) x
  rw [← hTeq, treeEdgeLength_two_of_isTree hT x]

end SpanningTree

/-! ### 2. Deterministic MST vs. TSP comparison inequalities -/

section MSTAndTour

variable {X : Type*} [PseudoMetricSpace X]

private def permPathGraph {n : ℕ} (σ : Equiv.Perm (Fin n)) : SimpleGraph (Fin n) where
  Adj u v := (SimpleGraph.pathGraph n).Adj (σ⁻¹ u) (σ⁻¹ v)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ (SimpleGraph.pathGraph n).loopless.irrefl _ h⟩

private lemma isTree_permPathGraph {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) :
    (permPathGraph σ).IsTree := by
  let iso : SimpleGraph.pathGraph n ≃g permPathGraph σ :=
    { toEquiv := σ
      map_rel_iff' := by simp [permPathGraph] }
  exact iso.isTree_iff.mp (SimpleGraph.isTree_pathGraph.mpr (by omega))

private lemma treeEdgeLength_permPathGraph {m : ℕ} (x : Fin (m + 1) → X)
    (σ : Equiv.Perm (Fin (m + 1))) :
    treeEdgeLength (permPathGraph σ) x =
      ∑ k : Fin m, dist (x (σ k.castSucc)) (x (σ k.succ)) := by
  classical
  rw [treeEdgeLength_def]
  have hreidx :
      (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        if i < j ∧ (permPathGraph σ).Adj i j then dist (x i) (x j) else 0) =
      ∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
        if σ a < σ b ∧ (SimpleGraph.pathGraph (m + 1)).Adj a b then
          dist (x (σ a)) (x (σ b)) else 0 := by
    refine (Fintype.sum_equiv σ
      (fun a ↦ ∑ b : Fin (m + 1),
        if σ a < σ b ∧ (SimpleGraph.pathGraph (m + 1)).Adj a b then
          dist (x (σ a)) (x (σ b)) else 0)
      (fun i ↦ ∑ j : Fin (m + 1),
        if i < j ∧ (permPathGraph σ).Adj i j then dist (x i) (x j) else 0)
      fun a ↦ ?_).symm
    refine Fintype.sum_equiv σ
      (fun b ↦ if σ a < σ b ∧ (SimpleGraph.pathGraph (m + 1)).Adj a b then
        dist (x (σ a)) (x (σ b)) else 0)
      (fun j ↦ if σ a < j ∧ (permPathGraph σ).Adj (σ a) j then dist (x (σ a)) (x j) else 0)
      fun b ↦ ?_
    simp [permPathGraph]
  rw [hreidx]
  have hpair : ∀ a b : Fin (m + 1),
      (if σ a < σ b ∧ (SimpleGraph.pathGraph (m + 1)).Adj a b then
        dist (x (σ a)) (x (σ b)) else 0) +
      (if σ b < σ a ∧ (SimpleGraph.pathGraph (m + 1)).Adj b a then
        dist (x (σ b)) (x (σ a)) else 0) =
      if (SimpleGraph.pathGraph (m + 1)).Adj a b then dist (x (σ a)) (x (σ b)) else 0 := by
    intro a b
    by_cases hadj : (SimpleGraph.pathGraph (m + 1)).Adj a b
    · have hne : σ a ≠ σ b := σ.injective.ne hadj.ne
      rcases lt_trichotomy (σ a) (σ b) with hlt | heq | hgt
      · simp [hadj, hlt, hlt.not_gt]
      · exact absurd heq hne
      · simp [hadj, hadj.symm, hgt, hgt.not_gt, dist_comm]
    · simp [hadj, mt SimpleGraph.Adj.symm hadj]
  have hdouble :
      2 * (∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
        if σ a < σ b ∧ (SimpleGraph.pathGraph (m + 1)).Adj a b then
          dist (x (σ a)) (x (σ b)) else 0) =
      ∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
        if (SimpleGraph.pathGraph (m + 1)).Adj a b then dist (x (σ a)) (x (σ b)) else 0 := by
    rw [two_mul]
    nth_rw 2 [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ ↦ hpair a b
  have hpath :
      (∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
        if (SimpleGraph.pathGraph (m + 1)).Adj a b then dist (x (σ a)) (x (σ b)) else 0) =
      2 * ∑ k : Fin m, dist (x (σ k.castSucc)) (x (σ k.succ)) := by
    have hsplit : ∀ a : Fin (m + 1),
        (∑ b : Fin (m + 1),
          if (SimpleGraph.pathGraph (m + 1)).Adj a b then dist (x (σ a)) (x (σ b)) else 0) =
        (∑ b : Fin (m + 1), if a.1 + 1 = b.1 then dist (x (σ a)) (x (σ b)) else 0) +
        (∑ b : Fin (m + 1), if b.1 + 1 = a.1 then dist (x (σ a)) (x (σ b)) else 0) := by
      intro a
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp_rw [SimpleGraph.pathGraph_adj]
      by_cases h1 : a.1 + 1 = b.1 <;> by_cases h2 : b.1 + 1 = a.1
      · omega
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib]
    have hsplit1 :
        (∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
          if a.1 + 1 = b.1 then dist (x (σ a)) (x (σ b)) else 0) =
        (∑ k : Fin m, ∑ b : Fin (m + 1),
          if k.castSucc.1 + 1 = b.1 then dist (x (σ k.castSucc)) (x (σ b)) else 0) +
        (∑ b : Fin (m + 1),
          if (Fin.last m).1 + 1 = b.1 then dist (x (σ (Fin.last m))) (x (σ b)) else 0) :=
      Fin.sum_univ_castSucc _
    have hsplit2 :
        (∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
          if b.1 + 1 = a.1 then dist (x (σ a)) (x (σ b)) else 0) =
        (∑ b : Fin (m + 1),
          if b.1 + 1 = (0 : Fin (m + 1)).1 then dist (x (σ 0)) (x (σ b)) else 0) +
        (∑ k : Fin m, ∑ b : Fin (m + 1),
          if b.1 + 1 = k.succ.1 then dist (x (σ k.succ)) (x (σ b)) else 0) :=
      Fin.sum_univ_succ _
    have hlast0 : (∑ b : Fin (m + 1),
        if (Fin.last m).1 + 1 = b.1 then dist (x (σ (Fin.last m))) (x (σ b)) else 0) = 0 := by
      refine Finset.sum_eq_zero fun b _ ↦ ite_eq_right_iff.mpr fun h ↦ ?_
      simp only [Fin.val_last] at h; omega
    have hzero0 : (∑ b : Fin (m + 1),
        if b.1 + 1 = (0 : Fin (m + 1)).1 then dist (x (σ 0)) (x (σ b)) else 0) = 0 := by
      refine Finset.sum_eq_zero fun b _ ↦ ite_eq_right_iff.mpr fun h ↦ ?_
      simp at h
    have hfwd : ∀ k : Fin m,
        (∑ b : Fin (m + 1),
          if k.castSucc.1 + 1 = b.1 then dist (x (σ k.castSucc)) (x (σ b)) else 0) =
        dist (x (σ k.castSucc)) (x (σ k.succ)) := by
      intro k
      rw [Finset.sum_eq_single k.succ]
      · simp
      · intro b _ hb
        refine ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext ?_) hb
        simpa using h.symm
      · intro h; exact absurd (Finset.mem_univ _) h
    have hbwd : ∀ k : Fin m,
        (∑ b : Fin (m + 1),
          if b.1 + 1 = k.succ.1 then dist (x (σ k.succ)) (x (σ b)) else 0) =
        dist (x (σ k.castSucc)) (x (σ k.succ)) := by
      intro k
      rw [Finset.sum_eq_single k.castSucc]
      · simp [dist_comm]
      · intro b _ hb
        refine ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext ?_) hb
        simp only [Fin.val_succ, Fin.val_castSucc] at h ⊢
        omega
      · intro h; exact absurd (Finset.mem_univ _) h
    have hfwd_sum :
        (∑ k : Fin m, ∑ b : Fin (m + 1),
          if k.castSucc.1 + 1 = b.1 then dist (x (σ k.castSucc)) (x (σ b)) else 0) =
        ∑ k : Fin m, dist (x (σ k.castSucc)) (x (σ k.succ)) :=
      Finset.sum_congr rfl fun k _ ↦ hfwd k
    have hbwd_sum :
        (∑ k : Fin m, ∑ b : Fin (m + 1),
          if b.1 + 1 = k.succ.1 then dist (x (σ k.succ)) (x (σ b)) else 0) =
        ∑ k : Fin m, dist (x (σ k.castSucc)) (x (σ k.succ)) :=
      Finset.sum_congr rfl fun k _ ↦ hbwd k
    rw [hsplit1, hsplit2, hfwd_sum, hbwd_sum, hlast0, hzero0]
    ring
  linarith

/-- Deleting the closing edge from an optimal cyclic tour yields a spanning path tree of total
edge length at most `ProbabilityTheory.euclideanTourLength`. -/
theorem euclideanMSTLength_le_euclideanTourLength {n : ℕ} (x : Fin n → X) :
    euclideanMSTLength x ≤ euclideanTourLength x := by
  cases n with
  | zero => simp
  | succ m =>
    obtain ⟨σ, hσ⟩ := exists_perm_euclideanTourLength_eq x
    calc
      euclideanMSTLength x ≤ treeEdgeLength (permPathGraph σ) x :=
        euclideanMSTLength_le_treeEdgeLength (isTree_permPathGraph (Nat.succ_pos m) σ) x
      _ = ∑ k : Fin m, dist (x (σ k.castSucc)) (x (σ k.succ)) :=
        treeEdgeLength_permPathGraph x σ
      _ ≤ (∑ k : Fin m, dist (x (σ k.castSucc)) (x (σ k.succ))) +
            dist (x (σ (Fin.last m))) (x (σ 0)) :=
        le_add_of_nonneg_right dist_nonneg
      _ = cycleTourLength x σ := by
        rw [cycleTourLength_def, Fin.sum_univ_castSucc]
        refine congrArg₂ (· + ·) ?_ ?_
        · refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hmod : (⟨(k.castSucc.1 + 1) % (m + 1),
              Nat.mod_lt _ (Nat.succ_pos m)⟩ : Fin (m + 1)) = k.succ := by
            ext; exact Nat.mod_eq_of_lt k.succ.2
          rw [hmod]
        · have hmod : (⟨((Fin.last m).1 + 1) % (m + 1),
              Nat.mod_lt _ (Nat.succ_pos m)⟩ : Fin (m + 1)) = 0 := by
            ext; simp
          rw [hmod]
      _ = euclideanTourLength x := hσ

private def deleteLeafTree {m : ℕ} (T : SimpleGraph (Fin (m + 2))) (v : Fin (m + 2)) :
    SimpleGraph (Fin (m + 1)) where
  Adj a b := T.Adj (v.succAbove a) (v.succAbove b)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ T.loopless.irrefl _ h⟩

private lemma isTree_deleteLeafTree {m : ℕ} {T : SimpleGraph (Fin (m + 2))} [DecidableRel T.Adj]
    (hT : T.IsTree) {v : Fin (m + 2)} (hv : T.degree v = 1) : (deleteLeafTree T v).IsTree := by
  let e : Fin (m + 1) ≃ ({v}ᶜ : Set (Fin (m + 2))) :=
    { toFun := fun a ↦ ⟨v.succAbove a, Fin.succAbove_ne v a⟩
      invFun := fun y ↦ Classical.choose (Fin.exists_succAbove_eq y.2)
      left_inv := fun a ↦
        Fin.succAbove_right_injective
          (Classical.choose_spec (Fin.exists_succAbove_eq (Fin.succAbove_ne v a)))
      right_inv := fun y ↦
        Subtype.ext (Classical.choose_spec (Fin.exists_succAbove_eq y.2)) }
  let iso : deleteLeafTree T v ≃g (T.induce ({v}ᶜ : Set (Fin (m + 2)))) :=
    { toEquiv := e
      map_rel_iff' := Iff.rfl }
  have hind : (T.induce ({v}ᶜ : Set (Fin (m + 2)))).IsTree :=
    ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hv, hT.isAcyclic.induce _⟩
  exact iso.isTree_iff.mpr hind

private lemma treeEdgeLength_eq_deleteLeafTree_add {m : ℕ} (T : SimpleGraph (Fin (m + 2)))
    {v u : Fin (m + 2)} (hu : ∀ w, T.Adj v w ↔ w = u) (x : Fin (m + 2) → X) :
    treeEdgeLength T x =
      treeEdgeLength (deleteLeafTree T v) (x ∘ v.succAbove) + dist (x v) (x u) := by
  classical
  have huv : v ≠ u := by
    intro h
    exact T.loopless.irrefl v ((hu v).mpr h)
  have hadj_vu : T.Adj v u := (hu u).mpr rfl
  rw [treeEdgeLength_def, treeEdgeLength_def, Fin.sum_univ_succAbove _ v]
  have hoff :
      (∑ a : Fin (m + 1), ∑ j : Fin (m + 2),
        if v.succAbove a < j ∧ T.Adj (v.succAbove a) j then dist (x (v.succAbove a)) (x j) else 0) =
      (∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
        if a < b ∧ (deleteLeafTree T v).Adj a b then
          dist ((x ∘ v.succAbove) a) ((x ∘ v.succAbove) b) else 0) +
      (∑ a : Fin (m + 1),
        if v.succAbove a < v ∧ T.Adj (v.succAbove a) v then
          dist (x (v.succAbove a)) (x v) else 0) := by
    simp_rw [Fin.sum_univ_succAbove _ v]
    rw [Finset.sum_add_distrib, add_comm]
    refine congrArg₂ (· + ·) ?_ rfl
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    congr 1
    simp [deleteLeafTree, Fin.succAbove_lt_succAbove_iff]
  rw [hoff, add_left_comm]
  congr 1
  have h1 : (∑ j : Fin (m + 2),
      if v < j ∧ T.Adj v j then dist (x v) (x j) else 0) =
      if v < u then dist (x v) (x u) else 0 := by
    rw [Finset.sum_eq_single u]
    · simp [hadj_vu]
    · intro j _ hju
      refine ite_eq_right_iff.mpr fun h ↦ absurd ((hu j).mp h.2) hju
    · intro h; exact absurd (Finset.mem_univ _) h
  have h2 : (∑ a : Fin (m + 1),
      if v.succAbove a < v ∧ T.Adj (v.succAbove a) v then
        dist (x (v.succAbove a)) (x v) else 0) =
      if u < v then dist (x v) (x u) else 0 := by
    obtain ⟨au, hau⟩ := Fin.exists_succAbove_eq huv.symm
    rw [Finset.sum_eq_single au]
    · simp [hau, hadj_vu.symm, dist_comm]
    · intro a _ ha
      refine ite_eq_right_iff.mpr fun h ↦
        absurd (Fin.succAbove_right_injective (p := v) ?_) ha
      rw [hau]
      exact (hu (v.succAbove a)).mp h.2.symm
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1, h2]
  rcases lt_trichotomy v u with hlt | heq | hgt
  · simp [hlt, hlt.not_gt]
  · exact absurd heq huv
  · simp [hgt, hgt.not_gt]

private lemma euclideanTourLength_le_two_mul_treeEdgeLength :
    ∀ {n : ℕ} (T : SimpleGraph (Fin n)), T.IsTree → ∀ (x : Fin n → X),
      euclideanTourLength x ≤ 2 * treeEdgeLength T x
  | 0, _, _, _ => by simp
  | 1, _, _, _ => by simp
  | m + 2, T, hT, x => by
    classical
    obtain ⟨v, hv⟩ := hT.exists_vert_degree_one_of_nontrivial
    obtain ⟨u, hadj_vu, hu⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hv
    have hu_iff : ∀ w, T.Adj v w ↔ w = u := fun w ↦ ⟨hu w, fun h ↦ h ▸ hadj_vu⟩
    have huv : u ≠ v := fun h ↦ T.loopless.irrefl v (h ▸ hadj_vu)
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq huv
    have hT' : (deleteLeafTree T v).IsTree := isTree_deleteLeafTree hT hv
    have ih :=
      euclideanTourLength_le_two_mul_treeEdgeLength (deleteLeafTree T v) hT' (x ∘ v.succAbove)
    have hsplit := treeEdgeLength_eq_deleteLeafTree_add T hu_iff x
    calc
      euclideanTourLength x
          ≤ euclideanTourLength (x ∘ v.succAbove) + 2 * dist (x v) (x (v.succAbove j)) :=
            euclideanTourLength_le_comp_succAbove_add_two_mul_dist x v j
      _ ≤ 2 * treeEdgeLength (deleteLeafTree T v) (x ∘ v.succAbove) + 2 * dist (x v) (x u) := by
            rw [hj]; linarith
      _ = 2 * treeEdgeLength T x := by linarith

/-- Doubling a minimum spanning tree yields an Eulerian closed walk of length
`2 * euclideanMSTLength x`, which shortcuts by the triangle inequality to
`euclideanTourLength x ≤ 2 * euclideanMSTLength x`. -/
theorem euclideanTourLength_le_two_mul_euclideanMSTLength {n : ℕ} (x : Fin n → X) :
    euclideanTourLength x ≤ 2 * euclideanMSTLength x := by
  cases n with
  | zero => simp
  | succ m =>
    obtain ⟨T, hT, hTeq⟩ := exists_isTree_euclideanMSTLength_eq (Nat.succ_pos m) x
    rw [← hTeq]
    exact euclideanTourLength_le_two_mul_treeEdgeLength T hT x

end MSTAndTour

/-! ### 3. Steele--Snyder worst-case hypercube upper bound -/

section SteeleSnyder

private def snakeCell : (d m : ℕ) → 1 ≤ m → Fin (m ^ d) → (Fin d → Fin m)
  | 0, _, _, _ => Fin.elim0
  | d + 1, m, hm, k =>
    let q : ℕ := k.1 / m
    let r : ℕ := k.1 % m
    have hm_pos : 0 < m := Nat.lt_of_lt_of_le Nat.zero_lt_one hm
    have hq : q < m ^ d := (Nat.div_lt_iff_lt_mul hm_pos).mpr (by simpa [pow_succ] using k.2)
    have hr : r < m := Nat.mod_lt k.1 hm_pos
    Fin.cons
      (if Even q then ⟨r, hr⟩ else ⟨m - 1 - r, by omega⟩)
      (snakeCell d m hm ⟨q, hq⟩)

private lemma snakeCell_injective :
    ∀ (d m : ℕ) (hm : 1 ≤ m), Function.Injective (snakeCell d m hm)
  | 0, m, hm, k₁, k₂, _ => by
    ext
    have h1 : k₁.1 < 1 := by simpa using k₁.2
    have h2 : k₂.1 < 1 := by simpa using k₂.2
    omega
  | d + 1, m, hm, k₁, k₂, h => by
    have hm_pos : 0 < m := Nat.lt_of_lt_of_le Nat.zero_lt_one hm
    have hq_lt₁ : k₁.1 / m < m ^ d :=
      (Nat.div_lt_iff_lt_mul hm_pos).mpr (by simpa [pow_succ] using k₁.2)
    have hq_lt₂ : k₂.1 / m < m ^ d :=
      (Nat.div_lt_iff_lt_mul hm_pos).mpr (by simpa [pow_succ] using k₂.2)
    have htail : snakeCell d m hm ⟨k₁.1 / m, hq_lt₁⟩ = snakeCell d m hm ⟨k₂.1 / m, hq_lt₂⟩ := by
      ext j
      have hj := congr_fun h j.succ
      simp only [snakeCell, Fin.cons_succ] at hj
      exact congr_arg Fin.val hj
    have hq_eq : k₁.1 / m = k₂.1 / m :=
      congr_arg Fin.val (snakeCell_injective d m hm htail)
    have h0 := congr_arg Fin.val (congr_fun h 0)
    simp only [snakeCell, Fin.cons_zero] at h0
    have hr₁ : k₁.1 % m < m := Nat.mod_lt k₁.1 hm_pos
    have hr₂ : k₂.1 % m < m := Nat.mod_lt k₂.1 hm_pos
    have hr_eq : k₁.1 % m = k₂.1 % m := by
      by_cases hev : Even (k₁.1 / m)
      · have hev2 : Even (k₂.1 / m) := hq_eq ▸ hev
        simp only [hev, hev2, ↓reduceIte] at h0
        omega
      · have hev2 : ¬ Even (k₂.1 / m) := hq_eq ▸ hev
        simp only [hev, hev2, ↓reduceIte] at h0
        omega
    have hk₁_eq : k₁.1 = m * (k₁.1 / m) + k₁.1 % m := (Nat.div_add_mod k₁.1 m).symm
    have hk₂_eq : k₂.1 = m * (k₂.1 / m) + k₂.1 % m := (Nat.div_add_mod k₂.1 m).symm
    ext
    rw [hk₁_eq, hk₂_eq, hq_eq, hr_eq]

private noncomputable def snakeEquiv (d m : ℕ) (hm : 1 ≤ m) :
    Fin (m ^ d) ≃ (Fin d → Fin m) :=
  Equiv.ofBijective (snakeCell d m hm)
    ((Fintype.bijective_iff_injective_and_card (snakeCell d m hm)).mpr
      ⟨snakeCell_injective d m hm, by simp⟩)

private lemma snakeCell_step :
    ∀ (d m : ℕ) (hm : 1 ≤ m) (k : ℕ) (hk : k + 1 < m ^ d),
      ∃ c₀ : Fin d,
        (∀ c : Fin d, c ≠ c₀ →
          snakeCell d m hm ⟨k, Nat.lt_of_succ_lt hk⟩ c = snakeCell d m hm ⟨k + 1, hk⟩ c) ∧
        |((snakeCell d m hm ⟨k, Nat.lt_of_succ_lt hk⟩ c₀ : ℕ) : ℝ) -
          ((snakeCell d m hm ⟨k + 1, hk⟩ c₀ : ℕ) : ℝ)| = 1
  | 0, m, hm, k, hk => by
    exfalso
    simp at hk
  | d + 1, m, hm, k, hk => by
    have hm_pos : 0 < m := Nat.lt_of_lt_of_le Nat.zero_lt_one hm
    let q : ℕ := k / m
    let r : ℕ := k % m
    have hr : r < m := Nat.mod_lt k hm_pos
    have hk_eq : k = m * q + r := (Nat.div_add_mod k m).symm
    by_cases hrm : r + 1 < m
    · refine ⟨0, ?_, ?_⟩
      · have hq1 : (k + 1) / m = q := by
          rw [show k + 1 = m * q + (r + 1) by omega]
          rw [Nat.mul_add_div hm_pos, Nat.div_eq_of_lt hrm, add_zero]
        intro c hc
        obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hc
        simp only [snakeCell, Fin.cons_succ]
        congr 1
        exact Fin.ext hq1.symm
      · have hq1 : (k + 1) / m = q := by
          rw [show k + 1 = m * q + (r + 1) by omega]
          rw [Nat.mul_add_div hm_pos, Nat.div_eq_of_lt hrm, add_zero]
        have hr1 : (k + 1) % m = r + 1 := by
          rw [show k + 1 = m * q + (r + 1) by omega]
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrm]
        simp only [snakeCell, Fin.cons_zero, hq1, hr1]
        split_ifs
        · push_cast
          rw [abs_of_nonpos (by linarith)]
          ring
        · have hsub1 : ((m - 1 - r : ℕ) : ℝ) = (m : ℝ) - 1 - (r : ℝ) := by
            rw [Nat.cast_sub (by omega), Nat.cast_sub hm, Nat.cast_one]
          have hsub2 : ((m - 1 - (r + 1) : ℕ) : ℝ) = (m : ℝ) - 1 - ((r : ℝ) + 1) := by
            rw [Nat.cast_sub (by omega), Nat.cast_sub hm, Nat.cast_one, Nat.cast_add, Nat.cast_one]
          rw [hsub1, hsub2, abs_of_nonneg (by linarith)]
          ring
    · have hr_eq : r = m - 1 := by omega
      have hk1 : k + 1 = m * (q + 1) := by
        rw [hk_eq, hr_eq, Nat.mul_succ]
        omega
      have hq1 : (k + 1) / m = q + 1 := by
        rw [hk1, Nat.mul_div_right _ hm_pos]
      have hr1 : (k + 1) % m = 0 := by
        rw [hk1, Nat.mul_mod_right]
      have hq_succ_lt : q + 1 < m ^ d := by
        rw [← hq1]
        exact (Nat.div_lt_iff_lt_mul hm_pos).mpr (by simpa [pow_succ] using hk)
      obtain ⟨j₀, hj_eq, hj_diff⟩ := snakeCell_step d m hm q hq_succ_lt
      refine ⟨j₀.succ, ?_, ?_⟩
      · intro c hc
        cases c using Fin.cases with
        | zero =>
          simp only [snakeCell, Fin.cons_zero, hq1, hr1]
          change (if Even q then (⟨r, hr⟩ : Fin m) else ⟨m - 1 - r, by omega⟩) =
            if Even (q + 1) then ⟨0, hm_pos⟩ else ⟨m - 1 - 0, by omega⟩
          simp only [hr_eq]
          by_cases hev : Even q
          · have hodd : ¬ Even (q + 1) := by
              rw [Nat.even_add_one]; exact not_not.mpr hev
            simp [hev, hodd]
          · have hev1 : Even (q + 1) := by
              rw [Nat.even_add_one]; exact hev
            simp [hev, hev1]
        | succ j =>
          have hjne : j ≠ j₀ := fun h ↦ hc (congrArg Fin.succ h)
          simp only [snakeCell, Fin.cons_succ]
          have hq_proof : (⟨(k + 1) / m, (Nat.div_lt_iff_lt_mul hm_pos).mpr
              (by simpa [pow_succ] using hk)⟩ : Fin (m ^ d)) = ⟨q + 1, hq_succ_lt⟩ :=
            Fin.ext hq1
          rw [hq_proof]
          exact hj_eq j hjne
      · simp only [snakeCell, Fin.cons_succ]
        have hq_proof : (⟨(k + 1) / m, (Nat.div_lt_iff_lt_mul hm_pos).mpr
            (by simpa [pow_succ] using hk)⟩ : Fin (m ^ d)) = ⟨q + 1, hq_succ_lt⟩ :=
          Fin.ext hq1
        rw [hq_proof]
        exact hj_diff

private noncomputable def gridCellOf {d m : ℕ} (hm : 1 ≤ m) (p : EuclideanSpace ℝ (Fin d)) :
    Fin d → Fin m :=
  fun c ↦ ⟨min (Nat.floor ((m : ℝ) * p c)) (m - 1), by omega⟩

private noncomputable def gridCenter {d m : ℕ} (c : Fin d → Fin m) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j ↦ ((c j : ℕ) : ℝ) / (m : ℝ)

private lemma gridCellOf_gridCenter {d m : ℕ} (hm : 1 ≤ m) (c : Fin d → Fin m) :
    gridCellOf hm (gridCenter c) = c := by
  ext j
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  simp only [gridCellOf, gridCenter]
  rw [mul_div_cancel₀ _ hm_pos.ne', Nat.floor_natCast]
  exact Nat.min_eq_left (Nat.le_pred_of_lt (c j).2)

private lemma dist_le_sqrt_div_of_gridCellOf_eq {d m : ℕ} (hm : 1 ≤ m)
    {p q : EuclideanSpace ℝ (Fin d)} (hp : p ∈ EuclideanSpace.unitCube d)
    (hq : q ∈ EuclideanSpace.unitCube d) (hcell : gridCellOf hm p = gridCellOf hm q) :
    dist p q ≤ Real.sqrt d / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hcoord : ∀ c : Fin d, |p c - q c| ≤ 1 / (m : ℝ) := by
    intro c
    have heq : min (Nat.floor ((m : ℝ) * p c)) (m - 1) =
        min (Nat.floor ((m : ℝ) * q c)) (m - 1) :=
      congr_arg Fin.val (congr_fun hcell c)
    let r : ℕ := min (Nat.floor ((m : ℝ) * p c)) (m - 1)
    have hmem : ∀ y : EuclideanSpace ℝ (Fin d), y ∈ EuclideanSpace.unitCube d →
        min (Nat.floor ((m : ℝ) * y c)) (m - 1) = r →
        (r : ℝ) ≤ (m : ℝ) * y c ∧ (m : ℝ) * y c ≤ (r : ℝ) + 1 := by
      intro y hy hyr
      have hyc := hy c
      have hnn : 0 ≤ (m : ℝ) * y c := mul_nonneg hm_pos.le hyc.1
      have hle_m : (m : ℝ) * y c ≤ (m : ℝ) := by nlinarith [hyc.2]
      by_cases hlt : Nat.floor ((m : ℝ) * y c) ≤ m - 1
      · have hfr : Nat.floor ((m : ℝ) * y c) = r := by rw [← hyr, min_eq_left hlt]
        rw [← hfr]
        exact ⟨Nat.floor_le hnn, (Nat.lt_floor_add_one _).le⟩
      · have hfr : m - 1 = r := by rw [← hyr, min_eq_right (Nat.le_of_not_ge hlt)]
        have hfl_ge : m - 1 ≤ Nat.floor ((m : ℝ) * y c) := by omega
        have hr_cast : (r : ℝ) + 1 = (m : ℝ) := by
          rw [← hfr, Nat.cast_sub hm, Nat.cast_one]; ring
        refine ⟨?_, hr_cast.symm ▸ hle_m⟩
        exact (Nat.cast_le.mpr (hfr ▸ hfl_ge)).trans (Nat.floor_le hnn)
    have hp_b := hmem p hp rfl
    have hq_b := hmem q hq heq.symm
    have hmul : |(m : ℝ) * (p c - q c)| ≤ 1 := by
      rw [mul_sub, abs_le]
      exact ⟨by linarith, by linarith⟩
    rw [abs_mul, abs_of_pos hm_pos] at hmul
    exact (le_div_iff₀' hm_pos).mpr (by linarith)
  rw [EuclideanSpace.dist_eq]
  have hsum : ∑ c : Fin d, dist (p c) (q c) ^ 2 ≤ (d : ℝ) / (m : ℝ) ^ 2 := by
    calc
      ∑ c : Fin d, dist (p c) (q c) ^ 2 ≤ ∑ _c : Fin d, (1 / (m : ℝ)) ^ 2 := by
        refine Finset.sum_le_sum fun c _ ↦ ?_
        rw [Real.dist_eq, sq_abs]
        have hc := hcoord c
        nlinarith [sq_abs (p c - q c), abs_nonneg (p c - q c)]
      _ = (d : ℝ) / (m : ℝ) ^ 2 := by simp [div_eq_mul_inv]
  calc
    Real.sqrt (∑ c : Fin d, dist (p c) (q c) ^ 2)
        ≤ Real.sqrt ((d : ℝ) / (m : ℝ) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt d / (m : ℝ) := by
        rw [Real.sqrt_div (Nat.cast_nonneg d), Real.sqrt_sq hm_pos.le]

private lemma dist_gridCenter_snakeCell_le {d m : ℕ} (hm : 1 ≤ m) {a b : ℕ} (hab : a ≤ b)
    (hb : b < m ^ d) :
    dist (gridCenter (snakeCell d m hm ⟨a, Nat.lt_of_le_of_lt hab hb⟩))
      (gridCenter (snakeCell d m hm ⟨b, hb⟩)) ≤ ((b : ℝ) - (a : ℝ)) / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction t with
  | zero => simp
  | succ t ih =>
    have hbt : a + t < m ^ d := Nat.lt_of_succ_lt hb
    have hstep_dist :
        dist (gridCenter (snakeCell d m hm ⟨a + t, hbt⟩))
          (gridCenter (snakeCell d m hm ⟨a + t + 1, hb⟩)) = 1 / (m : ℝ) := by
      obtain ⟨c₀, hc_eq, hc_diff⟩ := snakeCell_step d m hm (a + t) hb
      rw [EuclideanSpace.dist_eq]
      have hsum :
          (∑ c : Fin d,
            dist (gridCenter (snakeCell d m hm ⟨a + t, hbt⟩) c)
              (gridCenter (snakeCell d m hm ⟨a + t + 1, hb⟩) c) ^ 2) =
          (1 / (m : ℝ)) ^ 2 := by
        rw [Finset.sum_eq_single c₀]
        · simp only [gridCenter, Real.dist_eq, sq_abs]
          rw [← sub_div, div_pow, ← sq_abs, hc_diff]
          ring
        · intro c _ hc
          have hce := hc_eq c hc
          simp [gridCenter, hce]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum, Real.sqrt_sq (by positivity)]
    calc
      dist (gridCenter (snakeCell d m hm ⟨a, Nat.lt_of_le_of_lt hab hb⟩))
          (gridCenter (snakeCell d m hm ⟨a + (t + 1), hb⟩))
          ≤ dist (gridCenter (snakeCell d m hm ⟨a, Nat.lt_of_le_of_lt hab hb⟩))
              (gridCenter (snakeCell d m hm ⟨a + t, hbt⟩)) +
            dist (gridCenter (snakeCell d m hm ⟨a + t, hbt⟩))
              (gridCenter (snakeCell d m hm ⟨a + t + 1, hb⟩)) := dist_triangle _ _ _
      _ ≤ (((a + t : ℕ) : ℝ) - (a : ℝ)) / (m : ℝ) + 1 / (m : ℝ) :=
            add_le_add (ih (Nat.le_add_right a t) hbt) hstep_dist.le
      _ = (((a + (t + 1) : ℕ) : ℝ) - (a : ℝ)) / (m : ℝ) := by
            push_cast; ring

private lemma sum_fin_succ_sub_castSucc {r : ℕ} (f : Fin (r + 1) → ℝ) :
    ∑ k : Fin r, (f k.succ - f k.castSucc) = f (Fin.last r) - f 0 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.sum_univ_castSucc]
    have hstep : ∀ i : Fin r, f i.castSucc.succ = f i.succ.castSucc := fun _ ↦ rfl
    simp_rw [hstep]
    rw [ih (fun i : Fin (r + 1) ↦ f i.castSucc)]
    have hzero : (0 : Fin (r + 1)).castSucc = (0 : Fin (r + 2)) := rfl
    have hsucc : (Fin.last r).succ = Fin.last (r + 1) := rfl
    rw [hzero, hsucc]
    ring

private lemma euclideanMSTLength_le_grid_bound {d m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : ∀ i, x i ∈ EuclideanSpace.unitCube d) :
    euclideanMSTLength x ≤ 2 * (n : ℝ) * Real.sqrt d / (m : ℝ) + (m : ℝ) ^ (d - 1) := by
  obtain ⟨r, hr_eq⟩ := Nat.exists_eq_add_of_le hn
  have hn_eq : n = r + 1 := hr_eq.trans (Nat.add_comm 1 r)
  subst hn_eq
  let snakeIdx : Fin (r + 1) → Fin (m ^ d) := fun i ↦ (snakeEquiv d m hm).symm (gridCellOf hm (x i))
  let emb : Fin (r + 1) ↪ Fin (m ^ d) ×ₗ Fin (r + 1) :=
    ⟨fun i ↦ toLex (snakeIdx i, i), fun i j h ↦ (Prod.mk.inj (ofLex.injective h)).2⟩
  let S : Finset (Fin (m ^ d) ×ₗ Fin (r + 1)) := Finset.univ.map emb
  have hS_card : S.card = r + 1 := by simp [S]
  let ordIso : Fin (r + 1) ≃o S := (S.orderIsoOfFin hS_card).symm.symm
  let πf : Fin (r + 1) → Fin (r + 1) := fun k ↦ (ofLex (ordIso k).1).2
  have hπ_emb : ∀ k : Fin (r + 1), emb (πf k) = (ordIso k).1 := by
    intro k
    have hmem : (ordIso k).1 ∈ S := (ordIso k).2
    rcases Finset.mem_map.mp hmem with ⟨i, _, hi⟩
    have hi_eq : i = πf k := congr_arg (fun z ↦ (ofLex z).2) hi
    exact hi_eq ▸ hi
  have hπf_inj : Function.Injective πf := fun k₁ k₂ h ↦ by
    have h1 : (ordIso k₁).1 = (ordIso k₂).1 := by rw [← hπ_emb k₁, ← hπ_emb k₂, h]
    exact ordIso.injective (Subtype.ext h1)
  let π : Equiv.Perm (Fin (r + 1)) :=
    Equiv.ofBijective πf ((Fintype.bijective_iff_injective_and_card πf).mpr ⟨hπf_inj, rfl⟩)
  have hπ_mono : ∀ {k₁ k₂ : Fin (r + 1)}, k₁ ≤ k₂ → snakeIdx (π k₁) ≤ snakeIdx (π k₂) := by
    intro k₁ k₂ hk
    have hle : (ordIso k₁).1 ≤ (ordIso k₂).1 := ordIso.monotone hk
    rw [← hπ_emb k₁, ← hπ_emb k₂] at hle
    rcases Prod.Lex.le_iff.mp hle with hlt | ⟨heq, _⟩
    · exact le_of_lt hlt
    · exact le_of_eq heq
  have hstep_bound : ∀ k : Fin r,
      dist (x (π k.castSucc)) (x (π k.succ)) ≤
        2 * Real.sqrt d / (m : ℝ) +
          (((snakeIdx (π k.succ)).1 : ℝ) - ((snakeIdx (π k.castSucc)).1 : ℝ)) / (m : ℝ) := by
    intro k
    let u := π k.castSucc
    let v := π k.succ
    let a := (snakeIdx u).1
    let b := (snakeIdx v).1
    have hab : a ≤ b := hπ_mono (Fin.castSucc_le_succ k)
    have hcell_u : gridCellOf hm (x u) = snakeCell d m hm ⟨a, (snakeIdx u).2⟩ :=
      ((snakeEquiv d m hm).apply_symm_apply (gridCellOf hm (x u))).symm
    have hcell_v : gridCellOf hm (x v) = snakeCell d m hm ⟨b, (snakeIdx v).2⟩ :=
      ((snakeEquiv d m hm).apply_symm_apply (gridCellOf hm (x v))).symm
    have hdu : dist (x u) (gridCenter (snakeCell d m hm ⟨a, (snakeIdx u).2⟩)) ≤
        Real.sqrt d / (m : ℝ) := by
      refine dist_le_sqrt_div_of_gridCellOf_eq hm (hx u) ?_ ?_
      · intro j
        simp only [gridCenter]
        have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
        refine ⟨div_nonneg (Nat.cast_nonneg _) hm_pos.le, (div_le_one hm_pos).mpr ?_⟩
        exact Nat.cast_le.mpr (Nat.le_of_lt (snakeCell d m hm ⟨a, (snakeIdx u).2⟩ j).2)
      · rw [gridCellOf_gridCenter, hcell_u]
    have hdv : dist (gridCenter (snakeCell d m hm ⟨b, (snakeIdx v).2⟩)) (x v) ≤
        Real.sqrt d / (m : ℝ) := by
      rw [dist_comm]
      refine dist_le_sqrt_div_of_gridCellOf_eq hm (hx v) ?_ ?_
      · intro j
        simp only [gridCenter]
        have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
        refine ⟨div_nonneg (Nat.cast_nonneg _) hm_pos.le, (div_le_one hm_pos).mpr ?_⟩
        exact Nat.cast_le.mpr (Nat.le_of_lt (snakeCell d m hm ⟨b, (snakeIdx v).2⟩ j).2)
      · rw [gridCellOf_gridCenter, hcell_v]
    have hmid := dist_gridCenter_snakeCell_le hm hab (snakeIdx v).2
    have htri := dist_triangle4 (x u)
      (gridCenter (snakeCell d m hm ⟨a, (snakeIdx u).2⟩))
      (gridCenter (snakeCell d m hm ⟨b, (snakeIdx v).2⟩)) (x v)
    have h2sd : 2 * Real.sqrt d / (m : ℝ) = Real.sqrt d / (m : ℝ) + Real.sqrt d / (m : ℝ) := by
      ring
    linarith
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have htele :
      (∑ k : Fin r,
        (((snakeIdx (π k.succ)).1 : ℝ) - ((snakeIdx (π k.castSucc)).1 : ℝ)) / (m : ℝ)) ≤
      (m : ℝ) ^ (d - 1) := by
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul,
      sum_fin_succ_sub_castSucc (fun i : Fin (r + 1) ↦ ((snakeIdx (π i)).1 : ℝ))]
    have hdiff_le : ((snakeIdx (π (Fin.last r))).1 : ℝ) - ((snakeIdx (π 0)).1 : ℝ) ≤
        (m : ℝ) ^ d := by
      have hlt : ((snakeIdx (π (Fin.last r))).1 : ℝ) ≤ (m : ℝ) ^ d := by
        exact_mod_cast (snakeIdx (π (Fin.last r))).2.le
      linarith [show (0 : ℝ) ≤ ((snakeIdx (π 0)).1 : ℝ) from Nat.cast_nonneg _]
    calc
      (((snakeIdx (π (Fin.last r))).1 : ℝ) - ((snakeIdx (π 0)).1 : ℝ)) * (m : ℝ)⁻¹
          ≤ (m : ℝ) ^ d * (m : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_right hdiff_le (inv_nonneg.mpr hm_pos.le)
      _ ≤ (m : ℝ) ^ (d - 1) := by
            rcases d with _ | d'
            · simp only [Nat.zero_sub, pow_zero, one_mul]
              exact inv_le_one_of_one_le₀ (by exact_mod_cast hm)
            · simp [pow_succ, mul_assoc, mul_inv_cancel₀ hm_pos.ne']
  calc
    euclideanMSTLength x ≤ treeEdgeLength (permPathGraph π) x :=
      euclideanMSTLength_le_treeEdgeLength (isTree_permPathGraph (Nat.succ_pos r) π) x
    _ = ∑ k : Fin r, dist (x (π k.castSucc)) (x (π k.succ)) :=
      treeEdgeLength_permPathGraph x π
    _ ≤ ∑ k : Fin r,
          (2 * Real.sqrt d / (m : ℝ) +
            (((snakeIdx (π k.succ)).1 : ℝ) - ((snakeIdx (π k.castSucc)).1 : ℝ)) / (m : ℝ)) :=
      Finset.sum_le_sum fun k _ ↦ hstep_bound k
    _ = (r : ℝ) * (2 * Real.sqrt d / (m : ℝ)) +
          ∑ k : Fin r,
            (((snakeIdx (π k.succ)).1 : ℝ) - ((snakeIdx (π k.castSucc)).1 : ℝ)) / (m : ℝ) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    _ ≤ 2 * ((r + 1 : ℕ) : ℝ) * Real.sqrt d / (m : ℝ) + (m : ℝ) ^ (d - 1) := by
      have hr_le : (r : ℝ) * (2 * Real.sqrt d / (m : ℝ)) ≤
          2 * ((r + 1 : ℕ) : ℝ) * Real.sqrt d / (m : ℝ) := by
        rw [← mul_div_assoc, div_le_div_iff_of_pos_right hm_pos]
        push_cast
        linarith [Real.sqrt_nonneg d]
      linarith

/-- **Steele--Snyder worst-case hypercube upper bound**: for `d ≥ 2` and `1 ≤ n`, the minimum
spanning tree length of any `n` points in the $d$-dimensional unit hypercube $[0, 1]^d$ is at most
`4 * √d * n ^ (1 - 1 / d)`. -/
theorem euclideanMSTLength_le_of_mem_unitCube {d n : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : ∀ i, x i ∈ EuclideanSpace.unitCube d) :
    euclideanMSTLength x ≤ 4 * Real.sqrt d * (n : ℝ) ^ (1 - 1 / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsd_ge1 : (1 : ℝ) ≤ Real.sqrt d := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ d))
  have hsplit_pow : (n : ℝ) = (n : ℝ) ^ (1 - 1 / (d : ℝ)) * (n : ℝ) ^ (1 / (d : ℝ)) := by
    rw [← Real.rpow_add hn_pos]
    simp
  by_cases hsmall : n ≤ 3 ^ d
  · have hsmall_real : (n : ℝ) ≤ (3 : ℝ) ^ d := by exact_mod_cast hsmall
    have hrpow_le : (n : ℝ) ^ (1 / (d : ℝ)) ≤ 3 := by
      calc
        (n : ℝ) ^ (1 / (d : ℝ)) ≤ ((3 : ℝ) ^ d) ^ (1 / (d : ℝ)) :=
          Real.rpow_le_rpow hn_pos.le hsmall_real (by positivity)
        _ = (3 : ℝ) ^ ((d : ℝ) * (1 / (d : ℝ))) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        _ = 3 := by
          rw [mul_one_div_cancel hd_pos.ne', Real.rpow_one]
    have hn_le : (n : ℝ) ≤ 3 * (n : ℝ) ^ (1 - 1 / (d : ℝ)) := by
      have hpow_nonneg : 0 ≤ (n : ℝ) ^ (1 - 1 / (d : ℝ)) := Real.rpow_nonneg hn_pos.le _
      calc
        (n : ℝ) = (n : ℝ) ^ (1 - 1 / (d : ℝ)) * (n : ℝ) ^ (1 / (d : ℝ)) := hsplit_pow
        _ ≤ (n : ℝ) ^ (1 - 1 / (d : ℝ)) * 3 := mul_le_mul_of_nonneg_left hrpow_le hpow_nonneg
        _ = 3 * (n : ℝ) ^ (1 - 1 / (d : ℝ)) := mul_comm _ _
    calc
      euclideanMSTLength x ≤ euclideanTourLength x := euclideanMSTLength_le_euclideanTourLength x
      _ ≤ (n : ℝ) * Real.sqrt d := euclideanTourLength_le_of_mem_unitCube hx
      _ ≤ (3 * (n : ℝ) ^ (1 - 1 / (d : ℝ))) * Real.sqrt d :=
          mul_le_mul_of_nonneg_right hn_le (Real.sqrt_nonneg d)
      _ = 3 * Real.sqrt d * (n : ℝ) ^ (1 - 1 / (d : ℝ)) := by ring
      _ ≤ 4 * Real.sqrt d * (n : ℝ) ^ (1 - 1 / (d : ℝ)) := by
          have : 0 ≤ Real.sqrt d * (n : ℝ) ^ (1 - 1 / (d : ℝ)) := by positivity
          linarith
  · push Not at hsmall
    have hbig_real : (3 : ℝ) ^ d ≤ (n : ℝ) := by exact_mod_cast hsmall.le
    have hrpow_ge3 : (3 : ℝ) ≤ (n : ℝ) ^ (1 / (d : ℝ)) := by
      calc
        (3 : ℝ) = ((3 : ℝ) ^ d) ^ (1 / (d : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
            mul_one_div_cancel hd_pos.ne', Real.rpow_one]
        _ ≤ (n : ℝ) ^ (1 / (d : ℝ)) :=
          Real.rpow_le_rpow (by positivity) hbig_real (by positivity)
    let m : ℕ := Nat.floor ((n : ℝ) ^ (1 / (d : ℝ)))
    have hm3 : 3 ≤ m := Nat.le_floor hrpow_ge3
    have hm1 : 1 ≤ m := by omega
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
    have hm_le : (m : ℝ) ≤ (n : ℝ) ^ (1 / (d : ℝ)) :=
      Nat.floor_le (Real.rpow_nonneg hn_pos.le _)
    have hlt_m1 : (n : ℝ) ^ (1 / (d : ℝ)) < (m : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hrpow_le_m : (n : ℝ) ^ (1 / (d : ℝ)) ≤ (4 / 3 : ℝ) * (m : ℝ) := by
      have hm_ge3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
      linarith
    have hterm1 : 2 * (n : ℝ) * Real.sqrt d / (m : ℝ) ≤
        (8 / 3 : ℝ) * Real.sqrt d * (n : ℝ) ^ (1 - 1 / (d : ℝ)) := by
      have hdiv_le : (n : ℝ) / (m : ℝ) ≤ (4 / 3 : ℝ) * (n : ℝ) ^ (1 - 1 / (d : ℝ)) := by
        rw [div_le_iff₀ hm_pos]
        calc
          (n : ℝ) = (n : ℝ) ^ (1 - 1 / (d : ℝ)) * (n : ℝ) ^ (1 / (d : ℝ)) := hsplit_pow
          _ ≤ (n : ℝ) ^ (1 - 1 / (d : ℝ)) * ((4 / 3 : ℝ) * (m : ℝ)) :=
              mul_le_mul_of_nonneg_left hrpow_le_m (Real.rpow_nonneg hn_pos.le _)
          _ = (4 / 3 : ℝ) * (n : ℝ) ^ (1 - 1 / (d : ℝ)) * (m : ℝ) := by ring
      calc
        2 * (n : ℝ) * Real.sqrt d / (m : ℝ)
            = 2 * Real.sqrt d * ((n : ℝ) / (m : ℝ)) := by ring
        _ ≤ 2 * Real.sqrt d * ((4 / 3 : ℝ) * (n : ℝ) ^ (1 - 1 / (d : ℝ))) :=
            mul_le_mul_of_nonneg_left hdiv_le (by positivity)
        _ = (8 / 3 : ℝ) * Real.sqrt d * (n : ℝ) ^ (1 - 1 / (d : ℝ)) := by ring
    have hterm2 : (m : ℝ) ^ (d - 1) ≤ Real.sqrt d * (n : ℝ) ^ (1 - 1 / (d : ℝ)) := by
      have hpow_le : (m : ℝ) ^ (d - 1) ≤ (n : ℝ) ^ (1 - 1 / (d : ℝ)) := by
        calc
          (m : ℝ) ^ (d - 1) ≤ ((n : ℝ) ^ (1 / (d : ℝ))) ^ (d - 1) :=
            pow_le_pow_left₀ hm_pos.le hm_le (d - 1)
          _ = (n : ℝ) ^ ((1 / (d : ℝ)) * ((d - 1 : ℕ) : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
          _ = (n : ℝ) ^ (1 - 1 / (d : ℝ)) := by
            congr 1
            rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
            field_simp [hd_pos.ne']
      calc
        (m : ℝ) ^ (d - 1) ≤ 1 * (n : ℝ) ^ (1 - 1 / (d : ℝ)) := by simpa using hpow_le
        _ ≤ Real.sqrt d * (n : ℝ) ^ (1 - 1 / (d : ℝ)) :=
            mul_le_mul_of_nonneg_right hsd_ge1 (Real.rpow_nonneg hn_pos.le _)
    have hgrid := euclideanMSTLength_le_grid_bound hm1 hn hx
    have hnonneg : 0 ≤ Real.sqrt d * (n : ℝ) ^ (1 - 1 / (d : ℝ)) := by positivity
    linarith

end SteeleSnyder

/-! ### 4. Linear-size edge-set lower bound and unit-square witness -/

section EdgeLowerBoundAndWitness

variable {X : Type*} [PseudoMetricSpace X]

/-- **Thresholded edge-set lower bound**: if `E` is a finite set of ordered pairs `(i, j)` with
`i < j` and at most `k` pairs in `E` have distance at most `δ` (`0 ≤ δ`), then the sum of edge
distances over `E` is at least `((E.card : ℝ) - k) * δ`. -/
theorem sum_pairDist_ge_of_card_le {n k : ℕ} (x : Fin n → X)
    (E : Finset (Fin n × Fin n)) (hE : ∀ e ∈ E, e.1 < e.2)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hk : (E.filter fun e ↦ dist (x e.1) (x e.2) ≤ δ).card ≤ k) :
    ((E.card : ℝ) - (k : ℝ)) * δ ≤ ∑ e ∈ E, dist (x e.1) (x e.2) := by
  let S : Finset (Fin n × Fin n) := E.filter fun e ↦ e.1 < e.2 ∧ dist (x e.1) (x e.2) ≤ δ
  have hS_eq : S = E.filter fun e ↦ dist (x e.1) (x e.2) ≤ δ := by
    ext e
    simp only [S, Finset.mem_filter]
    exact ⟨fun ⟨he, _, hd⟩ ↦ ⟨he, hd⟩, fun ⟨he, hd⟩ ↦ ⟨he, hE e he, hd⟩⟩
  have hS_sub : S ⊆ E := Finset.filter_subset _ _
  have hS_card : S.card ≤ k := hS_eq ▸ hk
  have hpart := (Finset.sum_sdiff hS_sub (f := fun e : Fin n × Fin n ↦ dist (x e.1) (x e.2))).symm
  have hS_nonneg : 0 ≤ ∑ e ∈ S, dist (x e.1) (x e.2) :=
    Finset.sum_nonneg fun _ _ ↦ dist_nonneg
  have hrem_ge : ((E \ S).card : ℝ) * δ ≤ ∑ e ∈ E \ S, dist (x e.1) (x e.2) := by
    calc
      ((E \ S).card : ℝ) * δ = ∑ _e ∈ E \ S, δ := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ e ∈ E \ S, dist (x e.1) (x e.2) := by
        refine Finset.sum_le_sum fun e he ↦ ?_
        rw [Finset.mem_sdiff] at he
        have hnot : ¬ (e.1 < e.2 ∧ dist (x e.1) (x e.2) ≤ δ) := by
          simpa [S, he.1] using he.2
        have hgt : δ < dist (x e.1) (x e.2) := by
          by_contra hle
          exact hnot ⟨hE e he.1, not_lt.mp hle⟩
        exact hgt.le
  have hcard_sdiff : ((E \ S).card : ℝ) = (E.card : ℝ) - (S.card : ℝ) := by
    rw [Finset.card_sdiff_of_subset hS_sub, Nat.cast_sub (Finset.card_le_card hS_sub)]
  have hS_card_real : (S.card : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hS_card
  have hsub_le : ((E.card : ℝ) - (k : ℝ)) * δ ≤ ((E \ S).card : ℝ) * δ := by
    rw [hcard_sdiff]
    exact mul_le_mul_of_nonneg_right (by linarith) hδ
  linarith

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: the four unit-square corners
`(0, 0), (1, 0), (1, 1), (0, 1)` have minimum spanning tree length equal to `3`. -/
theorem euclideanMSTLength_unitSquareCorners :
    euclideanMSTLength unitSquareCorners = 3 := by
  classical
  let pts : Fin 4 → EuclideanSpace ℝ (Fin 2)
    | ⟨0, _⟩ => WithLp.toLp 2 ![0, 0]
    | ⟨1, _⟩ => WithLp.toLp 2 ![1, 0]
    | ⟨2, _⟩ => WithLp.toLp 2 ![1, 1]
    | ⟨3, _⟩ => WithLp.toLp 2 ![0, 1]
  have hpts : unitSquareCorners = pts := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [hpts]
  have hdist_ge : ∀ i j : Fin 4, i ≠ j →
      (1 : ℝ) ≤ dist (pts i) (pts j) := by
    intro i j hij
    rw [EuclideanSpace.dist_eq]
    have hsq :
        (1 : ℝ) ≤ ∑ c : Fin 2, dist (pts i c) (pts j c) ^ 2 := by
      fin_cases i <;> fin_cases j <;>
        first
        | exact absurd rfl hij
        | simp [pts, Fin.sum_univ_two]
    simpa [Real.sqrt_one] using Real.sqrt_le_sqrt hsq
  have hupper : treeEdgeLength (SimpleGraph.pathGraph 4) pts = 3 := by
    have hpath := treeEdgeLength_permPathGraph pts (1 : Equiv.Perm (Fin 4))
    have heq : permPathGraph (1 : Equiv.Perm (Fin 4)) = SimpleGraph.pathGraph 4 := by
      ext u v; simp [permPathGraph]
    rw [heq, Fin.sum_univ_three] at hpath
    have h01 : dist (pts 0) (pts 1) = 1 := by
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]; simp [pts]
    have h12 : dist (pts 1) (pts 2) = 1 := by
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]; simp [pts]
    have h23 : dist (pts 2) (pts 3) = 1 := by
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]; simp [pts]
    have h0c : (Fin.castSucc (0 : Fin 3) : Fin 4) = 0 := rfl
    have h0s : (Fin.succ (0 : Fin 3) : Fin 4) = 1 := rfl
    have h1c : (Fin.castSucc (1 : Fin 3) : Fin 4) = 1 := rfl
    have h1s : (Fin.succ (1 : Fin 3) : Fin 4) = 2 := rfl
    have h2c : (Fin.castSucc (2 : Fin 3) : Fin 4) = 2 := rfl
    have h2s : (Fin.succ (2 : Fin 3) : Fin 4) = 3 := rfl
    simp only [Equiv.Perm.one_apply] at hpath
    rw [h0c, h0s, h1c, h1s, h2c, h2s, h01, h12, h23] at hpath
    linarith
  refine le_antisymm ?_ ?_
  · exact (euclideanMSTLength_le_treeEdgeLength
      (SimpleGraph.isTree_pathGraph.mpr (by decide)) pts).trans_eq hupper
  · obtain ⟨T, hT, hTeq⟩ :=
      exists_isTree_euclideanMSTLength_eq (by decide : 1 ≤ 4) pts
    rw [← hTeq, treeEdgeLength_eq_sum_orderedEdges]
    have hcard : (orderedEdges T).card = 3 := by
      rw [card_orderedEdges_eq_card_edgeFinset]
      have htree_card := hT.card_edgeFinset
      simp only [Fintype.card_fin] at htree_card
      omega
    calc
      (3 : ℝ) = ((orderedEdges T).card : ℝ) * 1 := by rw [hcard]; norm_num
      _ = ∑ _e ∈ orderedEdges T, (1 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ e ∈ orderedEdges T, dist (pts e.1) (pts e.2) := by
        refine Finset.sum_le_sum fun e he ↦ hdist_ge e.1 e.2 ?_
        simp only [orderedEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
        exact he.1.ne

end EdgeLowerBoundAndWitness

end ProbabilityTheory
