module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Euclidean Spanning Trees, Bounded-Degree MSTs, and Rooted-Path Reduction

This module develops metric-graph and Euclidean infrastructure for degree-constrained minimum
spanning trees: edge and tree lengths, unrestricted and bounded-degree MST lengths, rooted
Hamiltonian paths, the doubled-tree factor-2 bound, the child-star rooted-path reduction,
dimension-free degree-3 ratios, and planar separation witnesses.

## Main definitions

* `PaperLib.SimpleGraph.edgeLength`, `PaperLib.SimpleGraph.treeLength`: metric edge and tree
  lengths under a vertex map.
* `PaperLib.SimpleGraph.pathOnSeq`: path graph induced by an injective vertex sequence.
* `PaperLib.EuclideanGeometry.mstLength`, `PaperLib.EuclideanGeometry.boundedDegreeMstLength`:
  unrestricted and bounded-degree minimum spanning tree lengths of a finite point set.
* `PaperLib.EuclideanGeometry.rootedPathLength`, `PaperLib.EuclideanGeometry.appendPerm`: rooted
  Hamiltonian path length and permutation concatenation.
* `PaperLib.EuclideanGeometry.degreeThreeRatio`, `PaperLib.EuclideanGeometry.degreeThreeSupRatio`:
  worst-case degree-3 MST ratios in `EuclideanSpace ℝ (Fin D)` and across dimensions `D ≥ 1`.
* `PaperLib.EuclideanGeometry.rightTriangleWitness`, `PaperLib.EuclideanGeometry.starFiveWitness`:
  planar configuration witnesses on `EuclideanSpace ℝ (Fin 2)`.

## Main results

* `PaperLib.SimpleGraph.IsTree.exists_cyclicTour_le`,
  `PaperLib.SimpleGraph.IsTree.exists_rooted_path_tour_le`: cyclic and rooted-path tree tours.
* `PaperLib.EuclideanGeometry.boundedDegreeMstLength_two_le_two_mul_mstLength`,
  `PaperLib.EuclideanGeometry.boundedDegreeMstLength_three_le_two_mul_mstLength`: doubled-tree
  factor-2 bounds.
* `PaperLib.EuclideanGeometry.mstThree_le_mul_mst_of_forall_rootedPath`: rooted-path reduction for
  degree-3 spanning trees.
* `PaperLib.EuclideanGeometry.div_le_degreeThreeRatio`,
  `PaperLib.EuclideanGeometry.degreeThreeRatio_mono`: ratio bounds and dimensional monotonicity.

## References

* T. M. Chan, *Euclidean Bounded-Degree Spanning Tree Ratios*, Discrete Comput. Geom. 32 (2004),
  doi:10.1007/s00454-004-1117-3.
* G. Robins and J. S. Salowe, *Low-degree minimum spanning trees*, Discrete Comput. Geom. 14
  (1995), doi:10.1007/bf02570700.
* P. K. Agarwal, H. Edelsbrunner, O. Schwarzkopf, and E. Welzl, *Euclidean minimum spanning trees
  and bichromatic closest pairs*, Discrete Comput. Geom. 6 (1991), doi:10.1007/bf02574698.
* H. J. Prömel and A. Steger, *The Steiner Tree Problem*, Vieweg+Teubner (2002),
  doi:10.1007/978-3-322-80291-0.
* J. Matoušek, *Lectures on Discrete Geometry*, Springer (2002), doi:10.1007/978-1-4613-0039-7.
-/

public section

open Finset

namespace PaperLib.SimpleGraph

section EdgeAndTreeLength

/-- The metric length of an unordered vertex pair `e : Sym2 V` under a map `f : V → E`. -/
@[expose] noncomputable def edgeLength {V E : Type*} [PseudoMetricSpace E] (f : V → E)
    (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨fun u v ↦ Dist.dist (f u) (f v), fun _ _ ↦ _root_.dist_comm _ _⟩ e

theorem edgeLength_def {V E : Type*} [PseudoMetricSpace E] (f : V → E) (e : Sym2 V) :
    edgeLength f e =
      Sym2.lift ⟨fun u v ↦ Dist.dist (f u) (f v), fun _ _ ↦ _root_.dist_comm _ _⟩ e := rfl

@[simp, grind =]
theorem edgeLength_mk {V E : Type*} [PseudoMetricSpace E] (f : V → E) (u v : V) :
    edgeLength f s(u, v) = Dist.dist (f u) (f v) := rfl

theorem edgeLength_nonneg {V E : Type*} [PseudoMetricSpace E] (f : V → E) (e : Sym2 V) :
    0 ≤ edgeLength f e := by induction e using Sym2.ind with | _ u v => exact dist_nonneg

theorem edgeLength_pos_of_ne {V E : Type*} [MetricSpace E]
    {f : V → E} (hf : Function.Injective f) {e : Sym2 V} (he : ¬ e.IsDiag) :
    0 < edgeLength f e := by
  induction e using Sym2.ind with | _ u v =>
    rw [edgeLength_mk, dist_pos]; exact hf.ne (Sym2.mk_isDiag_iff.not.mp he)

theorem edgeLength_comp_isometry {V E E' : Type*} [PseudoMetricSpace E] [PseudoMetricSpace E']
    {ι : E → E'} (hι : Isometry ι) (f : V → E) (e : Sym2 V) :
    edgeLength (ι ∘ f) e = edgeLength f e := by
  induction e using Sym2.ind with | _ u v => exact hι.dist_eq (f u) (f v)

/-- The total length of a simple graph `T` on a finite vertex type `V` mapped via `f : V → E`. -/
@[expose] noncomputable def treeLength {V E : Type*} [PseudoMetricSpace E] [Fintype V]
    (f : V → E) (T : SimpleGraph V) : ℝ :=
  @Finset.sum (Sym2 V) ℝ _ (@SimpleGraph.edgeFinset V T (Fintype.ofFinite T.edgeSet))
    (edgeLength f)

theorem treeLength_def {V E : Type*} [PseudoMetricSpace E] [Fintype V] (f : V → E)
    (T : SimpleGraph V) : treeLength f T =
      ∑ e ∈ @SimpleGraph.edgeFinset V T (Fintype.ofFinite T.edgeSet), edgeLength f e := rfl

theorem treeLength_eq_sum {V E : Type*} [PseudoMetricSpace E] [Fintype V] (f : V → E)
    (T : SimpleGraph V) [Fintype T.edgeSet] :
    treeLength f T = ∑ e ∈ T.edgeFinset, edgeLength f e := by
  rw [treeLength_def]; exact Finset.sum_congr (by ext e; simp) fun _ _ ↦ rfl

theorem treeLength_nonneg {V E : Type*} [PseudoMetricSpace E] [Fintype V]
    (f : V → E) (T : SimpleGraph V) : 0 ≤ treeLength f T := by
  classical
  have := Fintype.ofFinite T.edgeSet; rw [treeLength_eq_sum]; exact Finset.sum_nonneg fun e _ ↦
    edgeLength_nonneg f e

@[simp]
theorem treeLength_bot {V E : Type*} [PseudoMetricSpace E] [Fintype V] (f : V → E) :
    treeLength f (⊥ : SimpleGraph V) = 0 := by
  rw [treeLength_eq_sum, SimpleGraph.edgeFinset_bot, Finset.sum_empty]

theorem treeLength_comp_isometry {V E E' : Type*} [PseudoMetricSpace E] [PseudoMetricSpace E']
    [Fintype V] {ι : E → E'} (hι : Isometry ι) (f : V → E) (T : SimpleGraph V) :
    treeLength (ι ∘ f) T = treeLength f T := by
  classical
  have := Fintype.ofFinite T.edgeSet; simp [treeLength_eq_sum, edgeLength_comp_isometry hι]

theorem treeLength_comap_equiv {V V' E : Type*} [PseudoMetricSpace E] [Fintype V] [Fintype V']
    (e : V' ≃ V) (f : V → E) (T : SimpleGraph V) :
    treeLength (f ∘ e) (T.comap e) = treeLength f T := by
  classical
  have := Fintype.ofFinite T.edgeSet; have := Fintype.ofFinite (T.comap e).edgeSet
  rw [treeLength_eq_sum, treeLength_eq_sum]
  refine Finset.sum_bij (fun x _ ↦ x.map e) (fun x hx ↦ ?_)
    (fun _ _ _ _ h ↦ Sym2.map.injective e.injective h) (fun y hy ↦ ?_) (fun x _ ↦ ?_)
  · induction x using Sym2.ind with | _ u v => simpa using hx
  · induction y using Sym2.ind with | _ u v =>
      exact ⟨s(e.symm u, e.symm v), by simpa using hy, by simp⟩
  · induction x using Sym2.ind with | _ u v => simp

theorem treeLength_sup_of_disjoint {V E : Type*} [PseudoMetricSpace E] [Fintype V]
    (f : V → E) {G₁ G₂ : SimpleGraph V} (hd : Disjoint G₁ G₂) :
    treeLength f (G₁ ⊔ G₂) = treeLength f G₁ + treeLength f G₂ := by
  classical
  have := Fintype.ofFinite G₁.edgeSet; have := Fintype.ofFinite G₂.edgeSet
  have := Fintype.ofFinite (G₁ ⊔ G₂).edgeSet
  rw [treeLength_eq_sum, treeLength_eq_sum, treeLength_eq_sum, SimpleGraph.edgeFinset_sup]
  exact Finset.sum_union (SimpleGraph.disjoint_edgeFinset.mpr hd)

theorem treeLength_finset_sup_of_pairwiseDisjoint {ι V E : Type*} [PseudoMetricSpace E]
    [Fintype V] (s : Finset ι) (R : ι → SimpleGraph V)
    (hs : (s : Set ι).Pairwise fun i j ↦ Disjoint (R i) (R j)) (f : V → E) :
    treeLength f (s.sup R) = ∑ i ∈ s, treeLength f (R i) := by
  classical
  induction s using Finset.induction_on with | empty => simp | @insert a s ha ih =>
    rw [Finset.coe_insert, Set.pairwise_insert] at hs
    have hdisj : Disjoint (R a) (s.sup R) :=
      Finset.disjoint_sup_right.mpr fun i hi ↦ (hs.2 i hi (ne_of_mem_of_not_mem hi ha).symm).1
    rw [Finset.sup_insert, treeLength_sup_of_disjoint f hdisj, Finset.sum_insert ha, ih hs.1]

theorem card_edgeSet_finset_sup_of_pairwiseDisjoint {ι V : Type*} [Finite V]
    (s : Finset ι) (R : ι → SimpleGraph V)
    (hs : (s : Set ι).Pairwise fun i j ↦ Disjoint (R i) (R j)) :
    (s.sup R).edgeSet.ncard = ∑ i ∈ s, (R i).edgeSet.ncard := by
  classical
  induction s using Finset.induction_on with | empty => simp | @insert a s ha ih =>
    rw [Finset.coe_insert, Set.pairwise_insert] at hs
    have hdisj : Disjoint (R a) (s.sup R) :=
      Finset.disjoint_sup_right.mpr fun i hi ↦ (hs.2 i hi (ne_of_mem_of_not_mem hi ha).symm).1
    rw [Finset.sup_insert, SimpleGraph.edgeSet_sup,
      Set.ncard_union_eq (SimpleGraph.disjoint_edgeSet.mpr hdisj) (Set.toFinite _) (Set.toFinite _),
      Finset.sum_insert ha, ih hs.1]

theorem degree_finset_sup_of_pairwiseDisjoint {ι V : Type*} [Fintype V]
    (s : Finset ι) (R : ι → SimpleGraph V)
    (hs : (s : Set ι).Pairwise fun i j ↦ Disjoint (R i) (R j)) (v : V) :
    (by classical exact (s.sup R).degree v = ∑ i ∈ s, (R i).degree v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.coe_insert, Set.pairwise_insert] at hs
    have hdisj : Disjoint (R a) (s.sup R) :=
      Finset.disjoint_sup_right.mpr fun i hi ↦ (hs.2 i hi (ne_of_mem_of_not_mem hi ha).symm).1
    simp only [← SimpleGraph.ncard_neighborSet] at ih ⊢
    rw [Finset.sup_insert, SimpleGraph.neighborSet_sup,
      Set.ncard_union_eq _ (Set.toFinite _) (Set.toFinite _), Finset.sum_insert ha, ih hs.1]
    rw [← SimpleGraph.disjoint_edgeSet] at hdisj
    exact Set.disjoint_left.mpr fun w h1 h2 ↦
      Set.disjoint_left.mp hdisj ((R a).mem_edgeSet.mpr h1) ((s.sup R).mem_edgeSet.mpr h2)

end EdgeAndTreeLength

section PathOnSeq

/-- The path graph on the image of an injective sequence `seq : Fin (n + 1) → V`. -/
@[expose] def pathOnSeq {V : Type*} {n : ℕ} (seq : Fin (n + 1) → V)
    (hseq : Function.Injective seq) : SimpleGraph V where
  Adj x y := ∃ i : Fin n, s(x, y) = s(seq i.castSucc, seq i.succ)
  symm := ⟨fun _ _ ⟨i, h⟩ ↦ ⟨i, Sym2.eq_swap.trans h⟩⟩
  loopless := ⟨fun _ ⟨i, h⟩ ↦
    (Sym2.mk_isDiag_iff.not.mpr (hseq.ne (Fin.castSucc_lt_succ (i := i)).ne))
      (h ▸ Sym2.mk_isDiag_iff.mpr rfl)⟩

/-- Adjacency criterion for `pathOnSeq`. -/
theorem pathOnSeq_adj {V : Type*} {n : ℕ} {seq : Fin (n + 1) → V}
    (hseq : Function.Injective seq) {x y : V} :
    (pathOnSeq seq hseq).Adj x y ↔ ∃ i : Fin n, s(x, y) = s(seq i.castSucc, seq i.succ) :=
  Iff.rfl

private lemma pathOnSeq_edge_bij {V : Type*} {n : ℕ}
    (seq : Fin (n + 1) → V) (hseq : Function.Injective seq)
    [Fintype (pathOnSeq seq hseq).edgeSet] :
    (∀ i : Fin n, s(seq i.castSucc, seq i.succ) ∈ (pathOnSeq seq hseq).edgeFinset) ∧
    (∀ i j : Fin n, s(seq i.castSucc, seq i.succ) = s(seq j.castSucc, seq j.succ) → i = j) ∧
    (∀ e ∈ (pathOnSeq seq hseq).edgeFinset,
      ∃ i : Fin n, s(seq i.castSucc, seq i.succ) = e) := by
  refine ⟨fun i ↦ (pathOnSeq seq hseq).mem_edgeFinset.mpr ⟨i, rfl⟩, fun i j hij ↦ ?_, fun e he ↦ ?_⟩
  · rw [Sym2.eq_iff] at hij
    rcases hij with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact Fin.ext (congrArg (Fin.val : Fin (n + 1) → ℕ) (hseq h1))
    · have hi := congrArg (Fin.val : Fin (n + 1) → ℕ) (hseq h1)
      have hj := congrArg (Fin.val : Fin (n + 1) → ℕ) (hseq h2)
      simp only [Fin.val_castSucc, Fin.val_succ] at hi hj; omega
  · induction e using Sym2.ind with | _ u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, pathOnSeq_adj] at he
      rcases he with ⟨i, hi⟩; exact ⟨i, hi.symm⟩

private lemma pathOnSeq_edgeFinset_card {V : Type*} {n : ℕ}
    (seq : Fin (n + 1) → V) (hseq : Function.Injective seq)
    [Fintype (pathOnSeq seq hseq).edgeSet] : #(pathOnSeq seq hseq).edgeFinset = n := by
  obtain ⟨hmem, hinj, hsurj⟩ := pathOnSeq_edge_bij seq hseq
  refine (Finset.card_bij (fun i _ ↦ s(seq i.castSucc, seq i.succ))
    (fun i _ ↦ hmem i) (fun i _ j _ h ↦ hinj i j h) (fun e he ↦ ?_)).symm.trans (Finset.card_fin n)
  obtain ⟨i, hi⟩ := hsurj e he; exact ⟨i, Finset.mem_univ i, hi⟩

private lemma treeLength_pathOnSeq {V E : Type*} [PseudoMetricSpace E] [Fintype V] {n : ℕ}
    (f : V → E) (seq : Fin (n + 1) → V) (hseq : Function.Injective seq) :
    treeLength f (pathOnSeq seq hseq) =
      ∑ i : Fin n, Dist.dist (f (seq i.castSucc)) (f (seq i.succ)) := by
  classical
  have := Fintype.ofFinite (pathOnSeq seq hseq).edgeSet
  obtain ⟨hmem, hinj, hsurj⟩ := pathOnSeq_edge_bij seq hseq; rw [treeLength_eq_sum]
  exact Eq.symm (Finset.sum_bij (fun i _ ↦ s(seq i.castSucc, seq i.succ)) (fun i _ ↦ hmem i)
    (fun i _ j _ h ↦ hinj i j h) (fun e he ↦ by
      obtain ⟨i, hi⟩ := hsurj e he; exact ⟨i, Finset.mem_univ i, hi⟩) (fun _ _ ↦ by simp))

private lemma pathOnSeq_reachable {V : Type*} {n : ℕ} (seq : Fin (n + 1) → V)
    (hseq : Function.Injective seq) (i : Fin (n + 1)) :
    (pathOnSeq seq hseq).Reachable (seq 0) (seq i) := by
  rcases i with ⟨m, hm⟩; induction m with
  | zero => exact SimpleGraph.Reachable.refl _
  | succ m ih => exact (ih (by omega)).trans (SimpleGraph.Adj.reachable ⟨⟨m, by omega⟩, rfl⟩)

private lemma pathOnSeq_degree_zero_le_one {V : Type*} {n : ℕ}
    (seq : Fin (n + 1) → V) (hseq : Function.Injective seq)
    [Fintype ((pathOnSeq seq hseq).neighborSet (seq 0))] :
    (pathOnSeq seq hseq).degree (seq 0) ≤ 1 := by
  classical
  rw [← SimpleGraph.ncard_neighborSet]; by_cases hn : 0 < n
  · refine (Set.ncard_le_ncard (t := {seq ⟨1, by omega⟩}) fun y hy ↦ ?_).trans (by simp)
    rcases (SimpleGraph.mem_neighborSet _ _ _).mp hy with ⟨i, hi⟩; rw [Sym2.eq_iff] at hi
    rcases hi with ⟨h1, h2⟩ | ⟨h1, _⟩
    · have hi0 : i.1 = 0 := (congrArg (Fin.val : Fin (n + 1) → ℕ) (hseq h1)).symm
      rw [h2]; exact Set.mem_singleton_iff.mpr (congrArg seq (Fin.ext (by simp [hi0])))
    · have := congrArg (Fin.val : Fin (n + 1) → ℕ) (hseq h1); simp at this
  · have hemp : (pathOnSeq seq hseq).neighborSet (seq 0) = ∅ := Set.eq_empty_of_forall_notMem
      fun y hy ↦ by rcases (SimpleGraph.mem_neighborSet _ _ _).mp hy with ⟨i, _⟩; exact hn i.pos
    simp [hemp]

private lemma pathOnSeq_degree_le_two {V : Type*} {n : ℕ}
    (seq : Fin (n + 1) → V) (hseq : Function.Injective seq) (v : V)
    [Fintype ((pathOnSeq seq hseq).neighborSet v)] : (pathOnSeq seq hseq).degree v ≤ 2 := by
  classical
  rw [← SimpleGraph.ncard_neighborSet]; by_cases hv : ∃ j : Fin (n + 1), seq j = v
  · rcases hv with ⟨j, rfl⟩
    let S : Set V := {seq ⟨j.1 - 1, by omega⟩, seq ⟨min (j.1 + 1) n, by omega⟩}
    refine (Set.ncard_le_ncard (t := S) fun y hy ↦ ?_).trans
      ((Set.ncard_insert_le _ _).trans (by simp))
    rcases (SimpleGraph.mem_neighborSet _ _ _).mp hy with ⟨i, hi⟩; rw [Sym2.eq_iff] at hi
    rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hij := congrArg (Fin.val : Fin (n + 1) → ℕ) (hseq h1)
      simp only [Fin.val_castSucc] at hij
      right; rw [h2]; exact congrArg seq (Fin.ext (by simp; omega))
    · have hij := congrArg (Fin.val : Fin (n + 1) → ℕ) (hseq h1); simp only [Fin.val_succ] at hij
      left; rw [h2]; exact congrArg seq (Fin.ext (by simp; omega))
  · have hemp : (pathOnSeq seq hseq).neighborSet v = ∅ := Set.eq_empty_of_forall_notMem
      fun y hy ↦ by
        rcases (SimpleGraph.mem_neighborSet _ _ _).mp hy with ⟨i, hi⟩; rw [Sym2.eq_iff] at hi
        rcases hi with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hv ⟨i.castSucc, h1.symm⟩
        · exact hv ⟨i.succ, h1.symm⟩
    simp [hemp]

private lemma pathOnSeq_degree_notMem_range {V : Type*} {n : ℕ}
    (seq : Fin (n + 1) → V) (hseq : Function.Injective seq) {v : V}
    (hv : v ∉ Set.range seq) [Fintype ((pathOnSeq seq hseq).neighborSet v)] :
    (pathOnSeq seq hseq).degree v = 0 := by
  rw [SimpleGraph.degree_eq_zero]; rintro y ⟨i, hi⟩; rw [Sym2.eq_iff] at hi
  rcases hi with ⟨h1, _⟩ | ⟨h1, _⟩; exacts [hv ⟨i.castSucc, h1.symm⟩, hv ⟨i.succ, h1.symm⟩]

private lemma pathOnSeq_isTree_of_surj {V : Type*} {n : ℕ}
    (seq : Fin (n + 1) → V) (hseq : Function.Injective seq) (hsurj : Function.Surjective seq) :
    (pathOnSeq seq hseq).IsTree := by
  classical
  have : Finite V := Finite.of_surjective seq hsurj; have := Fintype.ofFinite V
  have := Fintype.ofFinite (pathOnSeq seq hseq).edgeSet; have hne : Nonempty V := ⟨seq 0⟩
  rw [SimpleGraph.isTree_iff_connected_and_card]; refine ⟨⟨fun u v ↦ ?_⟩, ?_⟩
  · obtain ⟨i, rfl⟩ := hsurj u; obtain ⟨j, rfl⟩ := hsurj v
    exact (pathOnSeq_reachable seq hseq i).symm.trans (pathOnSeq_reachable seq hseq j)
  · rw [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet, pathOnSeq_edgeFinset_card seq hseq,
      Nat.card_eq_fintype_card, ← Fintype.card_fin (n + 1), Fintype.card_of_bijective ⟨hseq, hsurj⟩]

end PathOnSeq

end PaperLib.SimpleGraph

namespace PaperLib.EuclideanGeometry

section MinimumSpanningTree

private lemma csInf_mem_of_finite {S : Set ℝ} (hfin : S.Finite) (hne : S.Nonempty) :
    sInf S ∈ S := by
  obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image hfin.toFinset id (hfin.toFinset_nonempty.mpr hne)
  have hle : m ≤ sInf S := le_csInf hne fun x hx ↦ hmin x (hfin.mem_toFinset.mpr hx)
  have hge : sInf S ≤ m := csInf_le hfin.bddBelow (hfin.mem_toFinset.mp hm)
  rw [le_antisymm hge hle]; exact hfin.mem_toFinset.mp hm

/-- The minimum total length of a spanning tree on a finite point set `X`. -/
@[expose] noncomputable def mstLength {E : Type*} [PseudoMetricSpace E] (X : Finset E) : ℝ :=
  sInf {l : ℝ | ∃ T : SimpleGraph X, T.IsTree ∧ SimpleGraph.treeLength Subtype.val T = l}

theorem mstLength_def {E : Type*} [PseudoMetricSpace E] (X : Finset E) : mstLength X =
    sInf {l : ℝ | ∃ T : SimpleGraph X, T.IsTree ∧ SimpleGraph.treeLength Subtype.val T = l} := rfl

theorem mstLength_nonneg {E : Type*} [PseudoMetricSpace E] (X : Finset E) : 0 ≤ mstLength X := by
  rw [mstLength_def]; refine Real.sInf_nonneg ?_
  rintro l ⟨T, _, rfl⟩; exact SimpleGraph.treeLength_nonneg _ _

theorem mstLength_le_of_isTree {E : Type*} [PseudoMetricSpace E] {X : Finset E}
    {T : SimpleGraph X} (hT : T.IsTree) : mstLength X ≤ SimpleGraph.treeLength Subtype.val T := by
  rw [mstLength_def]; refine csInf_le ⟨0, ?_⟩ ⟨T, hT, rfl⟩
  rintro l ⟨T', _, rfl⟩; exact SimpleGraph.treeLength_nonneg _ _

theorem exists_isTree_treeLength_eq_mstLength {E : Type*} [PseudoMetricSpace E]
    {X : Finset E} (hX : X.Nonempty) :
    ∃ T : SimpleGraph X, T.IsTree ∧ SimpleGraph.treeLength Subtype.val T = mstLength X := by
  classical
  have : Nonempty X := hX.to_subtype
  have hfin : {l : ℝ | ∃ T : SimpleGraph X,
      T.IsTree ∧ SimpleGraph.treeLength Subtype.val T = l}.Finite := by
    refine ((Set.finite_univ : (Set.univ : Set (SimpleGraph X)).Finite).image
      (SimpleGraph.treeLength Subtype.val)).subset ?_
    rintro l ⟨T, _, rfl⟩; exact ⟨T, Set.mem_univ T, rfl⟩
  have hne : {l : ℝ | ∃ T : SimpleGraph X,
      T.IsTree ∧ SimpleGraph.treeLength Subtype.val T = l}.Nonempty := by
    obtain ⟨T, -, hT⟩ := (SimpleGraph.connected_top (V := X)).exists_isTree_le
    exact ⟨_, T, hT, rfl⟩
  exact csInf_mem_of_finite hfin hne

theorem mstLength_eq_zero_of_card_le_one {E : Type*} [PseudoMetricSpace E]
    {X : Finset E} (hcard : X.card ≤ 1) : mstLength X = 0 := by
  rcases Nat.eq_zero_or_pos X.card with h0 | hpos
  · have hemp : X = ∅ := Finset.card_eq_zero.mp h0; subst hemp
    have hset : {l : ℝ | ∃ T : SimpleGraph (∅ : Finset E),
        T.IsTree ∧ SimpleGraph.treeLength Subtype.val T = l} = ∅ :=
      Set.eq_empty_of_forall_notMem fun l ⟨T, hT, _⟩ ↦
        hT.connected.nonempty.elim fun x ↦ Finset.notMem_empty x.1 x.2
    rw [mstLength_def, hset, Real.sInf_empty]
  · have hsub : Subsingleton X := by
      rw [← Fintype.card_le_one_iff_subsingleton, Fintype.card_coe]; exact hcard
    have hne : Nonempty X := (Finset.card_pos.mp hpos).to_subtype
    have hle : mstLength X ≤ 0 := by
      simpa using mstLength_le_of_isTree (T := (⊥ : SimpleGraph X))
        SimpleGraph.IsTree.of_subsingleton
    exact le_antisymm hle (mstLength_nonneg X)

theorem mstLength_pos_of_two_le {E : Type*} [MetricSpace E]
    {X : Finset E} (hcard : 2 ≤ X.card) : 0 < mstLength X := by
  classical
  obtain ⟨T, hT, hTlen⟩ := exists_isTree_treeLength_eq_mstLength
    (Finset.card_pos.mp (by omega : 0 < X.card))
  have := Fintype.ofFinite T.edgeSet
  have hTcard : #T.edgeFinset + 1 = X.card := by simpa [Fintype.card_coe] using hT.card_edgeFinset
  obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (by omega : 0 < #T.edgeFinset)
  rw [← hTlen, SimpleGraph.treeLength_eq_sum]
  exact lt_of_lt_of_le (SimpleGraph.edgeLength_pos_of_ne Subtype.val_injective
    (T.not_isDiag_of_mem_edgeFinset he₀))
    (Finset.single_le_sum (fun e _ ↦ SimpleGraph.edgeLength_nonneg _ e) he₀)

private noncomputable def isometryFinsetEquiv {E E' : Type*} [MetricSpace E] [PseudoMetricSpace E']
    [DecidableEq E'] {ι : E → E'} (hι : Isometry ι) (X : Finset E) : X ≃ (X.image ι) where
  toFun x := ⟨ι x.1, Finset.mem_image_of_mem ι x.2⟩
  invFun y := ⟨(Finset.mem_image.mp y.2).choose, (Finset.mem_image.mp y.2).choose_spec.1⟩
  left_inv x := Subtype.ext (hι.injective (Finset.mem_image.mp
    (Finset.mem_image_of_mem ι x.2)).choose_spec.2)
  right_inv y := Subtype.ext (Finset.mem_image.mp y.2).choose_spec.2

theorem mstLength_image_of_isometry {E E' : Type*} [MetricSpace E] [PseudoMetricSpace E']
    [DecidableEq E'] {ι : E → E'} (hι : Isometry ι) (X : Finset E) :
    mstLength (X.image ι) = mstLength X := by
  let e := isometryFinsetEquiv hι X
  have he_val : (Subtype.val : (X.image ι) → E') ∘ e = ι ∘ Subtype.val := rfl
  have he_val' : (Subtype.val : (X.image ι) → E') = (ι ∘ Subtype.val) ∘ e.symm :=
    funext fun y ↦ congrArg Subtype.val (e.apply_symm_apply y).symm
  rw [mstLength_def, mstLength_def]; congr 1; ext l
  constructor
  · rintro ⟨T, hT, rfl⟩
    refine ⟨T.comap e, (SimpleGraph.Iso.isTree_iff ⟨e, Iff.rfl⟩).mpr hT, ?_⟩
    rw [← SimpleGraph.treeLength_comp_isometry hι Subtype.val (T.comap e), ← he_val,
      SimpleGraph.treeLength_comap_equiv]
  · rintro ⟨T, hT, rfl⟩
    refine ⟨T.comap e.symm, (SimpleGraph.Iso.isTree_iff ⟨e.symm, Iff.rfl⟩).mpr hT, ?_⟩
    rw [he_val', SimpleGraph.treeLength_comap_equiv, SimpleGraph.treeLength_comp_isometry hι]

/-- The minimum total length of a spanning tree of `X` with every vertex degree at most `d`. -/
@[expose] noncomputable def boundedDegreeMstLength {E : Type*} [PseudoMetricSpace E]
    (d : ℕ) (X : Finset E) : ℝ :=
  sInf {l : ℝ | ∃ T : SimpleGraph X, T.IsTree ∧
    (∀ v : X, (by classical exact T.degree v ≤ d)) ∧
    SimpleGraph.treeLength Subtype.val T = l}

theorem boundedDegreeMstLength_def {E : Type*} [PseudoMetricSpace E]
    (d : ℕ) (X : Finset E) :
    boundedDegreeMstLength d X =
      sInf {l : ℝ | ∃ T : SimpleGraph X, T.IsTree ∧
        (∀ v : X, (by classical exact T.degree v ≤ d)) ∧
        SimpleGraph.treeLength Subtype.val T = l} := rfl

theorem forall_degree_le_iff_maxDegree_le {V : Type*} [Fintype V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (d : ℕ) : (∀ v : V, T.degree v ≤ d) ↔ T.maxDegree ≤ d :=
  ⟨T.maxDegree_le_of_forall_degree_le d, fun h v ↦ (T.degree_le_maxDegree v).trans h⟩

theorem boundedDegreeMstLength_eq_sInf_maxDegree {E : Type*} [PseudoMetricSpace E]
    (d : ℕ) (X : Finset E) :
    boundedDegreeMstLength d X =
      sInf {l : ℝ | ∃ T : SimpleGraph X, T.IsTree ∧
        (by classical exact T.maxDegree ≤ d) ∧
        SimpleGraph.treeLength Subtype.val T = l} := by
  classical
  rw [boundedDegreeMstLength_def]; congr 1; ext l
  constructor <;> rintro ⟨T, hT, hdeg, rfl⟩
  · exact ⟨T, hT, (forall_degree_le_iff_maxDegree_le T d).mp fun v ↦ by
      simpa only [← SimpleGraph.ncard_neighborSet] using hdeg v, rfl⟩
  · exact ⟨T, hT, fun v ↦ by
      simpa only [← SimpleGraph.ncard_neighborSet] using
        ((forall_degree_le_iff_maxDegree_le T d).mpr hdeg) v, rfl⟩

theorem boundedDegreeMstLength_nonneg {E : Type*} [PseudoMetricSpace E]
    (d : ℕ) (X : Finset E) : 0 ≤ boundedDegreeMstLength d X := by
  rw [boundedDegreeMstLength_def]; refine Real.sInf_nonneg ?_
  rintro l ⟨T, _, _, rfl⟩; exact SimpleGraph.treeLength_nonneg _ _

theorem boundedDegreeMstLength_le_of_isTree {E : Type*} [PseudoMetricSpace E]
    {d : ℕ} {X : Finset E} {T : SimpleGraph X} (hT : T.IsTree)
    (hdeg : ∀ v : X, (by classical exact T.degree v ≤ d)) :
    boundedDegreeMstLength d X ≤ SimpleGraph.treeLength Subtype.val T := by
  rw [boundedDegreeMstLength_def]; refine csInf_le ⟨0, ?_⟩ ⟨T, hT, hdeg, rfl⟩
  rintro l ⟨T', _, _, rfl⟩; exact SimpleGraph.treeLength_nonneg _ _

theorem boundedDegreeMstLength_le_of_isTree_maxDegree {E : Type*} [PseudoMetricSpace E]
    {d : ℕ} {X : Finset E} {T : SimpleGraph X} [DecidableRel T.Adj]
    (hT : T.IsTree) (hdeg : T.maxDegree ≤ d) :
    boundedDegreeMstLength d X ≤ SimpleGraph.treeLength Subtype.val T :=
  boundedDegreeMstLength_le_of_isTree hT fun v ↦ by
    classical
    simpa only [← SimpleGraph.ncard_neighborSet] using
      ((forall_degree_le_iff_maxDegree_le T d).mpr hdeg) v

theorem exists_isTree_maxDegree_le_treeLength_eq {E : Type*} [PseudoMetricSpace E]
    {d : ℕ} {X : Finset E} (hX : X.Nonempty) (hd : 2 ≤ d ∨ X.card ≤ 1) :
    ∃ T : SimpleGraph X, T.IsTree ∧ (by classical exact T.maxDegree ≤ d) ∧
      SimpleGraph.treeLength Subtype.val T = boundedDegreeMstLength d X := by
  classical
  have : Nonempty X := hX.to_subtype
  have hfin : {l : ℝ | ∃ T : SimpleGraph X, T.IsTree ∧
      (by classical exact T.maxDegree ≤ d) ∧ SimpleGraph.treeLength Subtype.val T = l}.Finite := by
    refine ((Set.finite_univ : (Set.univ : Set (SimpleGraph X)).Finite).image
      (SimpleGraph.treeLength Subtype.val)).subset ?_
    rintro l ⟨T, _, _, rfl⟩; exact ⟨T, Set.mem_univ T, rfl⟩
  have hne : {l : ℝ | ∃ T : SimpleGraph X, T.IsTree ∧ (by classical exact T.maxDegree ≤ d) ∧
      SimpleGraph.treeLength Subtype.val T = l}.Nonempty := by
    rcases hd with hd2 | hcard1
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr hX).ne'
      let e : Fin (k + 1) ≃ X := (Fintype.equivFinOfCardEq (by simp [hk])).symm
      refine ⟨_, SimpleGraph.pathOnSeq e e.injective,
        SimpleGraph.pathOnSeq_isTree_of_surj e e.injective e.surjective, ?_, rfl⟩
      rw [← forall_degree_le_iff_maxDegree_le]
      exact fun v ↦ (SimpleGraph.pathOnSeq_degree_le_two e e.injective v).trans hd2
    · have hsub : Subsingleton X := by
        rw [← Fintype.card_le_one_iff_subsingleton, Fintype.card_coe]; exact hcard1
      exact ⟨0, ⊥, SimpleGraph.IsTree.of_subsingleton, by simp, by simp⟩
  rw [boundedDegreeMstLength_eq_sInf_maxDegree]; exact csInf_mem_of_finite hfin hne

theorem mstLength_le_boundedDegreeMstLength {E : Type*} [PseudoMetricSpace E]
    {d : ℕ} {X : Finset E} (hd : 2 ≤ d ∨ X.card ≤ 1) :
    mstLength X ≤ boundedDegreeMstLength d X := by
  rcases X.eq_empty_or_nonempty with rfl | hne
  · rw [mstLength_eq_zero_of_card_le_one (by simp)]; exact boundedDegreeMstLength_nonneg d ∅
  · obtain ⟨T, hT, _, hTlen⟩ := exists_isTree_maxDegree_le_treeLength_eq hne hd
    rw [← hTlen]; exact mstLength_le_of_isTree hT

theorem boundedDegreeMstLength_eq_zero_of_card_le_one {E : Type*} [PseudoMetricSpace E]
    (d : ℕ) {X : Finset E} (hcard : X.card ≤ 1) : boundedDegreeMstLength d X = 0 := by
  rcases Nat.eq_zero_or_pos X.card with h0 | hpos
  · have hemp : X = ∅ := Finset.card_eq_zero.mp h0; subst hemp
    have hset : {l : ℝ | ∃ T : SimpleGraph (∅ : Finset E), T.IsTree ∧
        (∀ v : (∅ : Finset E), (by classical exact T.degree v ≤ d)) ∧
        SimpleGraph.treeLength Subtype.val T = l} = ∅ :=
      Set.eq_empty_of_forall_notMem fun l ⟨T, hT, _, _⟩ ↦
        hT.connected.nonempty.elim fun x ↦ Finset.notMem_empty x.1 x.2
    rw [boundedDegreeMstLength_def, hset, Real.sInf_empty]
  · have hsub : Subsingleton X := by
      rw [← Fintype.card_le_one_iff_subsingleton, Fintype.card_coe]; exact hcard
    have hne : Nonempty X := (Finset.card_pos.mp hpos).to_subtype
    have hle : boundedDegreeMstLength d X ≤ 0 := by
      simpa using boundedDegreeMstLength_le_of_isTree (T := (⊥ : SimpleGraph X))
        SimpleGraph.IsTree.of_subsingleton fun v ↦ by classical simp
    exact le_antisymm hle (boundedDegreeMstLength_nonneg d X)

theorem boundedDegreeMstLength_le_of_le {E : Type*} [PseudoMetricSpace E]
    {d₁ d₂ : ℕ} (hle : d₁ ≤ d₂) {X : Finset E} (hd : 2 ≤ d₁ ∨ X.card ≤ 1) :
    boundedDegreeMstLength d₂ X ≤ boundedDegreeMstLength d₁ X := by
  rcases X.eq_empty_or_nonempty with rfl | hne
  · rw [boundedDegreeMstLength_eq_zero_of_card_le_one d₁ (by simp),
      boundedDegreeMstLength_eq_zero_of_card_le_one d₂ (by simp)]
  · obtain ⟨T, hT, hdeg, hTlen⟩ := exists_isTree_maxDegree_le_treeLength_eq hne hd
    rw [← hTlen]
    classical
    exact boundedDegreeMstLength_le_of_isTree_maxDegree hT (hdeg.trans hle)

theorem boundedDegreeMstLength_image_of_isometry {E E' : Type*} [MetricSpace E]
    [PseudoMetricSpace E'] [DecidableEq E'] {ι : E → E'} (hι : Isometry ι)
    (d : ℕ) (X : Finset E) : boundedDegreeMstLength d (X.image ι) = boundedDegreeMstLength d X := by
  classical
  let e := isometryFinsetEquiv hι X
  have he_val : (Subtype.val : (X.image ι) → E') ∘ e = ι ∘ Subtype.val := rfl
  have he_val' : (Subtype.val : (X.image ι) → E') = (ι ∘ Subtype.val) ∘ e.symm :=
    funext fun y ↦ congrArg Subtype.val (e.apply_symm_apply y).symm
  rw [boundedDegreeMstLength_def, boundedDegreeMstLength_def]; congr 1; ext l
  constructor
  · rintro ⟨T, hT, hdeg, rfl⟩
    refine ⟨T.comap e, (SimpleGraph.Iso.isTree_iff ⟨e, Iff.rfl⟩).mpr hT, fun v ↦ ?_, ?_⟩
    · have hc : ((T.comap e).neighborSet v).ncard = (T.neighborSet (e v)).ncard :=
        Set.ncard_congr (fun x _ ↦ e x) (fun _ h ↦ h) (fun _ _ _ _ h ↦ e.injective h)
          (fun w hw ↦ ⟨e.symm w, by simpa using hw, by simp⟩)
      simpa only [← SimpleGraph.ncard_neighborSet, hc] using hdeg (e v)
    · rw [← SimpleGraph.treeLength_comp_isometry hι Subtype.val (T.comap e), ← he_val,
        SimpleGraph.treeLength_comap_equiv]
  · rintro ⟨T, hT, hdeg, rfl⟩
    refine ⟨T.comap e.symm, (SimpleGraph.Iso.isTree_iff ⟨e.symm, Iff.rfl⟩).mpr hT, fun w ↦ ?_, ?_⟩
    · have hc : ((T.comap e.symm).neighborSet w).ncard = (T.neighborSet (e.symm w)).ncard :=
        Set.ncard_congr (fun x _ ↦ e.symm x) (fun _ h ↦ h) (fun _ _ _ _ h ↦ e.symm.injective h)
          (fun v hv ↦ ⟨e v, by simpa using hv, by simp⟩)
      simpa only [← SimpleGraph.ncard_neighborSet, hc] using hdeg (e.symm w)
    · rw [he_val', SimpleGraph.treeLength_comap_equiv, SimpleGraph.treeLength_comp_isometry hι]

end MinimumSpanningTree

section RootedPath

/-- Length of the Hamiltonian path from `v` through `a (σ 0), ..., a (σ (m - 1))`. -/
@[expose] noncomputable def rootedPathLength {E : Type*} [PseudoMetricSpace E]
    (v : E) {m : ℕ} (a : Fin m → E) (σ : Equiv.Perm (Fin m)) : ℝ :=
  match m with
  | 0 => 0
  | k + 1 => dist v (a (σ 0)) + ∑ i : Fin k, dist (a (σ i.castSucc)) (a (σ i.succ))

@[simp, grind =]
theorem rootedPathLength_zero {E : Type*} [PseudoMetricSpace E] (v : E) (a : Fin 0 → E)
    (σ : Equiv.Perm (Fin 0)) : rootedPathLength v a σ = 0 := rfl

theorem rootedPathLength_succ {E : Type*} [PseudoMetricSpace E] (v : E) {k : ℕ}
    (a : Fin (k + 1) → E) (σ : Equiv.Perm (Fin (k + 1))) : rootedPathLength v a σ =
      dist v (a (σ 0)) + ∑ i : Fin k, dist (a (σ i.castSucc)) (a (σ i.succ)) := rfl

theorem rootedPathLength_nonneg {E : Type*} [PseudoMetricSpace E] (v : E) {m : ℕ} (a : Fin m → E)
    (σ : Equiv.Perm (Fin m)) : 0 ≤ rootedPathLength v a σ := by
  cases m with
  | zero => simp
  | succ k => exact add_nonneg dist_nonneg (Finset.sum_nonneg fun _ _ ↦ dist_nonneg)

@[simp]
theorem rootedPathLength_one {E : Type*} [PseudoMetricSpace E] (v : E) (a : Fin 1 → E)
    (σ : Equiv.Perm (Fin 1)) : rootedPathLength v a σ = dist v (a 0) := by
  rw [rootedPathLength_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero, Fin.eq_zero (σ 0)]

theorem rootedPathLength_two {E : Type*} [PseudoMetricSpace E] (v : E) (a : Fin 2 → E)
    (σ : Equiv.Perm (Fin 2)) :
    rootedPathLength v a σ = dist v (a (σ 0)) + dist (a (σ 0)) (a (σ 1)) := by
  rw [rootedPathLength_succ, Fin.sum_univ_one]; rfl

theorem rootedPathLength_add_right {E : Type*} [NormedAddCommGroup E] (v w : E) {m : ℕ}
    (a : Fin m → E) (σ : Equiv.Perm (Fin m)) :
    rootedPathLength (v + w) (fun i ↦ a i + w) σ = rootedPathLength v a σ := by
  cases m with | zero => simp | succ k => simp [rootedPathLength_succ, dist_add_right]

theorem rootedPathLength_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℝ}
    (hr : 0 ≤ r) (v : E) {m : ℕ} (a : Fin m → E) (σ : Equiv.Perm (Fin m)) :
    rootedPathLength (r • v) (fun i ↦ r • a i) σ = r * rootedPathLength v a σ := by
  cases m with
  | zero => simp
  | succ k =>
    simp only [rootedPathLength_succ, dist_smul₀, Real.norm_of_nonneg hr]
    rw [← Finset.mul_sum, ← mul_add]

theorem rootedPathLength_sub_le {E : Type*} [PseudoMetricSpace E] (v : E) {m : ℕ}
    (a a' : Fin m → E) (σ : Equiv.Perm (Fin m)) :
    rootedPathLength v a σ - rootedPathLength v a' σ ≤ 2 * ∑ i : Fin m, dist (a i) (a' i) := by
  cases m with
  | zero => simp
  | succ k =>
    rw [rootedPathLength_succ, rootedPathLength_succ]
    have h0 : dist v (a (σ 0)) ≤ dist v (a' (σ 0)) + dist (a (σ 0)) (a' (σ 0)) := by
      rw [dist_comm (a (σ 0)) (a' (σ 0))]; exact dist_triangle _ _ _
    have hi : ∀ i : Fin k, dist (a (σ i.castSucc)) (a (σ i.succ)) ≤
        dist (a' (σ i.castSucc)) (a' (σ i.succ)) +
          dist (a (σ i.castSucc)) (a' (σ i.castSucc)) + dist (a (σ i.succ)) (a' (σ i.succ)) :=
      fun i ↦ by
        have := dist_triangle4 (a (σ i.castSucc)) (a' (σ i.castSucc)) (a' (σ i.succ)) (a (σ i.succ))
        rw [dist_comm (a' (σ i.succ)) (a (σ i.succ))] at this; linarith
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hi i
    simp only [Finset.sum_add_distrib] at hsum
    have hs1 : dist (a (σ 0)) (a' (σ 0)) + ∑ i : Fin k, dist (a (σ i.succ)) (a' (σ i.succ)) =
        ∑ i : Fin (k + 1), dist (a (σ i)) (a' (σ i)) :=
      (Fin.sum_univ_succ fun i ↦ dist (a (σ i)) (a' (σ i))).symm
    have hs2 : ∑ i : Fin k, dist (a (σ i.castSucc)) (a' (σ i.castSucc)) ≤
        ∑ i : Fin (k + 1), dist (a (σ i)) (a' (σ i)) :=
      (Fin.sum_univ_castSucc (fun i ↦ dist (a (σ i)) (a' (σ i)))).symm ▸
        le_add_of_nonneg_right dist_nonneg
    have hperm : ∑ i : Fin (k + 1), dist (a (σ i)) (a' (σ i)) =
        ∑ i : Fin (k + 1), dist (a i) (a' i) := Equiv.sum_comp σ fun i ↦ dist (a i) (a' i)
    linarith

/-- Concatenate permutations on `Fin m` and `Fin n` into a permutation on `Fin (m + n)`. -/
def appendPerm {m n : ℕ} (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (m + n)) :=
  finSumFinEquiv.symm.trans ((σ.sumCongr τ).trans finSumFinEquiv)

@[simp]
theorem appendPerm_castAdd {m n : ℕ} (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n))
    (i : Fin m) : appendPerm σ τ (Fin.castAdd n i) = Fin.castAdd n (σ i) := by simp [appendPerm]

@[simp]
theorem appendPerm_natAdd {m n : ℕ} (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n))
    (j : Fin n) : appendPerm σ τ (Fin.natAdd m j) = Fin.natAdd m (τ j) := by simp [appendPerm]

theorem rootedPathLength_append {E : Type*} [PseudoMetricSpace E] (v : E) {k l : ℕ}
    (a : Fin (k + 1) → E) (b : Fin (l + 1) → E) (σ : Equiv.Perm (Fin (k + 1)))
    (τ : Equiv.Perm (Fin (l + 1))) :
    rootedPathLength v (Fin.append a b) (appendPerm σ τ) =
      rootedPathLength v a σ + dist (a (σ (Fin.last k))) (b (τ 0)) +
        ∑ i : Fin l, dist (b (τ i.castSucc)) (b (τ i.succ)) := by
  let c : Fin (k + 1 + l + 1) → E := fun i ↦ Fin.append a b (appendPerm σ τ i)
  have hc_cast : ∀ i : Fin (k + 1), c (Fin.castAdd (l + 1) i) = a (σ i) := fun i ↦ by simp [c]
  have hc_nat : ∀ j : Fin (l + 1), c (Fin.natAdd (k + 1) j) = b (τ j) := fun j ↦ by simp [c]
  have hc0 : c 0 = a (σ 0) := by
    have : (0 : Fin (k + 1 + l + 1)) = Fin.castAdd (l + 1) 0 := rfl; rw [this, hc_cast]
  change dist v (c 0) + ∑ i : Fin (k + 1 + l), dist (c i.castSucc) (c i.succ) = _
  rw [hc0, rootedPathLength_succ]
  have hcast : k + (1 + l) = k + 1 + l := by omega
  let g : Fin (k + 1 + l) → ℝ := fun i ↦ dist (c i.castSucc) (c i.succ)
  have hsplit : ∑ i : Fin (k + 1 + l), g i =
      (∑ i : Fin k, dist (a (σ i.castSucc)) (a (σ i.succ))) +
        dist (a (σ (Fin.last k))) (b (τ 0)) +
        ∑ j : Fin l, dist (b (τ j.castSucc)) (b (τ j.succ)) := by
    rw [← Equiv.sum_comp (finCongr hcast) g, Fin.sum_univ_add, Fin.sum_univ_add, Fin.sum_univ_one]
    have hp1 : ∑ i : Fin k, g (finCongr hcast (Fin.castAdd (1 + l) i)) =
        ∑ i : Fin k, dist (a (σ i.castSucc)) (a (σ i.succ)) := Finset.sum_congr rfl fun i _ ↦ by
      have h1 : (finCongr hcast (Fin.castAdd (1 + l) i)).castSucc =
          Fin.castAdd (l + 1) i.castSucc := Fin.ext rfl
      have h2 : (finCongr hcast (Fin.castAdd (1 + l) i)).succ =
          Fin.castAdd (l + 1) i.succ := Fin.ext rfl
      dsimp [g]; rw [h1, h2, hc_cast, hc_cast]
    have hp2 : g (finCongr hcast (Fin.natAdd k (Fin.castAdd l 0))) =
        dist (a (σ (Fin.last k))) (b (τ 0)) := by
      have h1 : (finCongr hcast (Fin.natAdd k (Fin.castAdd l 0))).castSucc =
          Fin.castAdd (l + 1) (Fin.last k) := Fin.ext (by simp)
      have h2 : (finCongr hcast (Fin.natAdd k (Fin.castAdd l 0))).succ =
          Fin.natAdd (k + 1) (0 : Fin (l + 1)) := Fin.ext (by simp)
      dsimp [g]; rw [h1, h2, hc_cast, hc_nat]
    have hp3 : ∑ j : Fin l, g (finCongr hcast (Fin.natAdd k (Fin.natAdd 1 j))) =
        ∑ j : Fin l, dist (b (τ j.castSucc)) (b (τ j.succ)) := Finset.sum_congr rfl fun j _ ↦ by
      have h1 : (finCongr hcast (Fin.natAdd k (Fin.natAdd 1 j))).castSucc =
          Fin.natAdd (k + 1) j.castSucc := Fin.ext (by simp; omega)
      have h2 : (finCongr hcast (Fin.natAdd k (Fin.natAdd 1 j))).succ =
          Fin.natAdd (k + 1) j.succ := Fin.ext (by simp; omega)
      dsimp [g]; rw [h1, h2, hc_nat, hc_nat]
    rw [hp1, hp2, hp3]; ring
  change dist v (a (σ 0)) + ∑ i : Fin (k + 1 + l), g i = _; rw [hsplit]; ring

theorem rootedPathLength_append_le {E : Type*} [PseudoMetricSpace E] (v : E) {k l : ℕ}
    (a : Fin (k + 1) → E) (b : Fin (l + 1) → E) (σ : Equiv.Perm (Fin (k + 1)))
    (τ : Equiv.Perm (Fin (l + 1))) : rootedPathLength v (Fin.append a b) (appendPerm σ τ) ≤
      rootedPathLength v a σ + dist (a (σ (Fin.last k))) v + rootedPathLength v b τ := by
  rw [rootedPathLength_append, rootedPathLength_succ (a := b)]
  linarith [dist_triangle (a (σ (Fin.last k))) v (b (τ 0))]

end RootedPath

end PaperLib.EuclideanGeometry

namespace PaperLib.SimpleGraph

section DoubledTree

private lemma fin_add_one_val {m : ℕ} {i : Fin (m + 1)} (hi : i ≠ Fin.last m) :
    (i + 1).1 = i.1 + 1 := by
  have hlt : i.1 < m := lt_of_le_of_ne (Fin.is_le i) (fun h ↦ hi (Fin.ext h))
  have hm1 : 1 < m + 1 := by
    cases m with | zero => exact absurd hlt (Nat.not_lt_zero _) | succ m => exact by omega
  rw [Fin.val_add, show (1 : Fin (m + 1)).1 = 1 from Nat.mod_eq_of_lt hm1]
  exact Nat.mod_eq_of_lt (Nat.succ_lt_succ hlt)

private lemma fin_last_add_one {m : ℕ} : Fin.last m + 1 = (0 : Fin (m + 1)) := by
  cases m with
  | zero => rfl
  | succ m =>
    apply Fin.ext
    rw [Fin.val_add, Fin.val_last,
      show (1 : Fin (m + 2)).1 = 1 from Nat.mod_eq_of_lt (Nat.one_lt_succ_succ m)]
    simp

private lemma cyclic_sum_insertNth_le {V E : Type*} [PseudoMetricSpace E]
    {n : ℕ} (f : V → E) (g : Fin (n + 1) → V) (ℓ : V) (j : Fin (n + 1)) :
    ∑ i : Fin (n + 2),
        Dist.dist (f (Fin.insertNth (α := fun _ ↦ V) j.succ ℓ g i))
          (f (Fin.insertNth (α := fun _ ↦ V) j.succ ℓ g (i + 1))) ≤
      (∑ i : Fin (n + 1), Dist.dist (f (g i)) (f (g (i + 1)))) +
        2 * Dist.dist (f (g j)) (f ℓ) := by
  let q := Fin.insertNth (α := fun _ ↦ V) j.succ ℓ g; rw [Fin.sum_univ_succAbove _ j.succ]
  have hsucc_above_add : ∀ i : Fin (n + 1), i ≠ j →
      j.succ.succAbove i + 1 = j.succ.succAbove (i + 1) := by
    intro i hij; rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hne : i ≠ Fin.last n := fun h ↦ by subst h; exact absurd hlt (Fin.le_last j).not_gt
      have hi1 := fin_add_one_val hne
      have h1 : j.succ.succAbove i = i.castSucc :=
        Fin.succAbove_of_castSucc_lt _ _ (Nat.lt_trans hlt (Nat.lt_succ_self _))
      have h2 : j.succ.succAbove (i + 1) = (i + 1).castSucc :=
        Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by
          change (i + 1).1 < j.1 + 1; rw [hi1]; exact Nat.succ_lt_succ hlt))
      rw [h1, h2]; exact Fin.ext
        ((fin_add_one_val (Fin.ne_of_lt (Fin.castSucc_lt_last i))).trans (by simp [hi1]))
    · have h1 : j.succ.succAbove i = i.succ := Fin.succAbove_of_le_castSucc _ _ hgt
      by_cases hilast : i = Fin.last n
      · subst hilast
        rw [h1, show (Fin.last n).succ = Fin.last (n + 1) from rfl, fin_last_add_one,
          fin_last_add_one, Fin.succAbove_of_castSucc_lt j.succ (0 : Fin (n + 1))
            (Fin.lt_def.mpr (Nat.zero_lt_succ j.1))]; rfl
      · have hi1 := fin_add_one_val hilast
        have hlt_n : i.1 < n := lt_of_le_of_ne (Fin.is_le i) (fun h ↦ hilast (Fin.ext h))
        have h2 : j.succ.succAbove (i + 1) = (i + 1).succ :=
          Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by
            change j.1 + 1 ≤ (i + 1).1; rw [hi1]; exact Nat.le_succ_of_le hgt))
        rw [h1, h2]
        have hne_last : i.succ ≠ Fin.last (n + 1) :=
          Fin.ne_of_lt (Fin.lt_def.mpr (Nat.succ_lt_succ hlt_n) : i.succ < Fin.last (n + 1))
        exact Fin.ext ((fin_add_one_val hne_last).trans (by simp [hi1]))
  have hjsucc_add : j.succ + 1 = j.succ.succAbove (j + 1) := by
    by_cases hjlast : j = Fin.last n
    · subst hjlast; rw [show (Fin.last n).succ = Fin.last (n + 1) from rfl, fin_last_add_one,
        fin_last_add_one, Fin.succAbove_of_castSucc_lt (Fin.last (n + 1)) (0 : Fin (n + 1))
          (Fin.lt_def.mpr (Nat.zero_lt_succ _))]; rfl
    · have hj1 := fin_add_one_val hjlast
      have hlt_n : j.1 < n := lt_of_le_of_ne (Fin.is_le j) (fun h ↦ hjlast (Fin.ext h))
      have h2 : j.succ.succAbove (j + 1) = (j + 1).succ :=
        Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by change j.1 + 1 ≤ (j + 1).1; rw [hj1]))
      rw [h2]
      have hne_last : j.succ ≠ Fin.last (n + 1) :=
        Fin.ne_of_lt (Fin.lt_def.mpr (Nat.succ_lt_succ hlt_n) : j.succ < Fin.last (n + 1))
      exact Fin.ext ((fin_add_one_val hne_last).trans (by simp [hj1]))
  have h_self : Dist.dist (f (q j.succ)) (f (q (j.succ + 1))) =
      Dist.dist (f ℓ) (f (g (j + 1))) := by
    dsimp [q]; rw [Fin.insertNth_apply_same, hjsucc_add, Fin.insertNth_apply_succAbove]
  have h_j : Dist.dist (f (q (j.succ.succAbove j))) (f (q (j.succ.succAbove j + 1))) =
      Dist.dist (f (g j)) (f ℓ) := by
    dsimp [q]
    have hjj1 : j.succ.succAbove j = j.castSucc :=
      Fin.succAbove_of_castSucc_lt _ _ Fin.castSucc_lt_succ
    have hjj2 : j.succ.succAbove j + 1 = j.succ := by
      rw [hjj1]
      exact Fin.ext ((fin_add_one_val (Fin.ne_of_lt (Fin.castSucc_lt_last j))).trans (by simp))
    rw [hjj2, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]
  have h_rest : ∑ i ∈ Finset.univ.erase j,
        Dist.dist (f (q (j.succ.succAbove i))) (f (q (j.succ.succAbove i + 1))) =
      ∑ i ∈ Finset.univ.erase j, Dist.dist (f (g i)) (f (g (i + 1))) :=
    Finset.sum_congr rfl fun i hi ↦ by
      dsimp [q]; rw [Fin.insertNth_apply_succAbove, hsucc_above_add i (Finset.ne_of_mem_erase hi),
        Fin.insertNth_apply_succAbove]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase Finset.univ
      (fun i : Fin (n + 1) ↦ Dist.dist (f (g i)) (f (g (i + 1)))) (Finset.mem_univ j),
    h_self, h_j, h_rest]
  have htri := _root_.dist_triangle (f ℓ) (f (g j)) (f (g (j + 1)))
  rw [_root_.dist_comm (f ℓ) (f (g j))] at htri; linarith

private lemma treeLength_eq_induce_compl_add {V E : Type*} [PseudoMetricSpace E] [Fintype V]
    {T : SimpleGraph V} (f : V → E) {ℓ u : V} [Fintype (T.neighborSet ℓ)]
    [Fintype ↥({ℓ}ᶜ : Set V)] (hdeg : T.degree ℓ = 1) (hadj : T.Adj u ℓ) : treeLength f T =
      treeLength (f ∘ Subtype.val) (T.induce ({ℓ}ᶜ : Set V)) + Dist.dist (f u) (f ℓ) := by
  classical
  have := Fintype.ofFinite T.edgeSet; have := Fintype.ofFinite (T.induce ({ℓ}ᶜ : Set V)).edgeSet
  have huniq : ∀ w : V, T.Adj ℓ w → w = u := by
    obtain ⟨u', _, hu'⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdeg
    have h1 := hu' u hadj.symm; subst h1; exact fun w hw ↦ hu' w hw
  have hmem : s(u, ℓ) ∈ T.edgeFinset := T.mem_edgeFinset.mpr hadj
  rw [treeLength_eq_sum, treeLength_eq_sum, ← Finset.sum_erase_add T.edgeFinset (edgeLength f) hmem]
  congr 1; refine Eq.symm (Finset.sum_bij (fun e _ ↦ e.map Subtype.val) ?_ ?_ ?_ ?_)
  · intro e he; induction e using Sym2.ind with | _ x y =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      rw [Finset.mem_erase, SimpleGraph.mem_edgeFinset, Sym2.map_mk, SimpleGraph.mem_edgeSet]
      refine ⟨fun hxy ↦ ?_, he⟩; rw [Sym2.eq_iff] at hxy
      rcases hxy with ⟨_, h2⟩ | ⟨h1, _⟩
      exacts [y.2 (Set.mem_singleton_iff.mpr h2), x.2 (Set.mem_singleton_iff.mpr h1)]
  · exact fun _ _ _ _ h ↦ Sym2.map.injective Subtype.val_injective h
  · intro e he; induction e using Sym2.ind with | _ x y =>
      rw [Finset.mem_erase, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      have hx : x ≠ ℓ := fun h ↦ by subst h; exact he.1 (by rw [huniq y he.2, Sym2.eq_swap])
      have hy : y ≠ ℓ := fun h ↦ by subst h; exact he.1 (by rw [huniq x he.2.symm])
      exact ⟨s(⟨x, hx⟩, ⟨y, hy⟩), (T.induce ({ℓ}ᶜ : Set V)).mem_edgeFinset.mpr he.2, rfl⟩
  · intro e _; induction e using Sym2.ind with | _ x y => simp

private lemma exists_cyclicTour_le_aux {E : Type*} [PseudoMetricSpace E]
    (n : ℕ) : ∀ {V : Type*} [Fintype V] {T : SimpleGraph V}, T.IsTree →
    Fintype.card V = n + 1 → ∀ (f : V → E) (r : V), ∃ g : Fin (n + 1) ≃ V, g 0 = r ∧
      ∑ i : Fin (n + 1), Dist.dist (f (g i)) (f (g (i + 1))) ≤ 2 * treeLength f T := by
  induction n with
  | zero =>
    intro V _ T _ hcard f r
    have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    let g : Fin 1 ≃ V :=
      { toFun := fun _ ↦ r, invFun := fun _ ↦ 0,
        left_inv := fun i ↦ (Fin.eq_zero i).symm,
        right_inv := fun v ↦ @Subsingleton.elim V hsub r v }
    exact ⟨g, rfl, by simp [g, treeLength_nonneg]⟩
  | succ n ih =>
    intro V _ T hT hcard f r
    classical
    have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨ℓ₁, ℓ₂, hne, hd1, hd2⟩ := hT.exists_ne_and_degree_eq_one
    obtain ⟨ℓ, hℓr, hdegℓ⟩ : ∃ ℓ : V, ℓ ≠ r ∧ T.degree ℓ = 1 :=
      if h : ℓ₁ = r then ⟨ℓ₂, h ▸ hne.symm, hd2⟩ else ⟨ℓ₁, h, hd1⟩
    obtain ⟨u, hadj, _⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdegℓ
    let V' := ↥({ℓ}ᶜ : Set V)
    have : Finite V' := Subtype.finite; have : Fintype V' := Fintype.ofFinite V'
    let T' : SimpleGraph V' := T.induce ({ℓ}ᶜ : Set V)
    have hT' : T'.IsTree := ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hdegℓ,
      hT.isAcyclic.comap (SimpleGraph.Embedding.induce {ℓ}ᶜ).toHom Subtype.val_injective⟩
    have hcard' : Fintype.card V' = n + 1 := by
      have hcompl : Fintype.card V' + 1 = Fintype.card V := by
        simpa [V', Fintype.card_subtype_compl] using
          Nat.sub_add_cancel (by omega : 1 ≤ Fintype.card V)
      omega
    obtain ⟨g', hg'0, hg'len⟩ := ih hT' hcard' (f ∘ Subtype.val) ⟨r, hℓr.symm⟩
    obtain ⟨j, hj⟩ := g'.surjective ⟨u, hadj.ne.symm⟩
    let q : Fin (n + 2) → V := Fin.insertNth (α := fun _ ↦ V) j.succ ℓ (Subtype.val ∘ g')
    have hq0 : q 0 = r := by
      dsimp [q]
      have h0 : (0 : Fin (n + 2)) = j.succ.succAbove 0 := (Fin.succAbove_of_castSucc_lt j.succ
        (0 : Fin (n + 1)) (Fin.lt_def.mpr (Nat.zero_lt_succ j.1))).symm
      rw [h0, Fin.insertNth_apply_succAbove]; exact congrArg Subtype.val hg'0
    have hqinj : Function.Injective q := by
      intro a b hab; rcases Fin.eq_self_or_eq_succAbove j.succ a with rfl | ⟨a', rfl⟩ <;>
        rcases Fin.eq_self_or_eq_succAbove j.succ b with rfl | ⟨b', rfl⟩
      · rfl
      · exfalso; dsimp [q] at hab; rw [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
          at hab; exact (g' b').2 hab.symm
      · exfalso; dsimp [q] at hab; rw [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
          at hab; exact (g' a').2 hab
      · dsimp [q] at hab; rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove] at hab
        exact congrArg j.succ.succAbove (g'.injective (Subtype.ext hab))
    refine ⟨Equiv.ofBijective q ((Fintype.bijective_iff_injective_and_card q).mpr
      ⟨hqinj, by simp [hcard]⟩), hq0, ?_⟩
    have hc := cyclic_sum_insertNth_le f (Subtype.val ∘ g') ℓ j
    have hgj : (Subtype.val ∘ g') j = u := congrArg Subtype.val hj
    have hc' : ∑ i : Fin (n + 2), Dist.dist (f (q i)) (f (q (i + 1))) ≤ (∑ i : Fin (n + 1),
        Dist.dist (f ((Subtype.val ∘ g') i)) (f ((Subtype.val ∘ g') (i + 1)))) +
        2 * Dist.dist (f u) (f ℓ) := by rw [← hgj]; exact hc
    have htlen := treeLength_eq_induce_compl_add f hdegℓ hadj.symm
    change ∑ i : Fin (n + 2), Dist.dist (f (q i)) (f (q (i + 1))) ≤ 2 * treeLength f T
    calc ∑ i : Fin (n + 2), Dist.dist (f (q i)) (f (q (i + 1)))
        ≤ (∑ i : Fin (n + 1),
            Dist.dist (f ((Subtype.val ∘ g') i)) (f ((Subtype.val ∘ g') (i + 1)))) +
            2 * Dist.dist (f u) (f ℓ) := hc'
      _ ≤ 2 * treeLength (f ∘ Subtype.val) T' + 2 * Dist.dist (f u) (f ℓ) := by
            have hle := hg'len; simp only [Function.comp_apply] at hle ⊢; gcongr
      _ = 2 * treeLength f T := by rw [htlen]; ring

/-- Every finite tree admits a cyclic tour starting at `r` of length at most
`2 * treeLength f T`. -/
theorem IsTree.exists_cyclicTour_le {V E : Type*} [PseudoMetricSpace E]
    [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) (f : V → E) (r : V) :
    ∃ (n : ℕ) (_ : Fintype.card V = n + 1) (g : Fin (n + 1) ≃ V),
      g 0 = r ∧
      ∑ i : Fin (n + 1), Dist.dist (f (g i)) (f (g (i + 1))) ≤ 2 * treeLength f T := by
  have : Nonempty V := hT.connected.nonempty
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := V))
  obtain ⟨g, hg0, hlen⟩ := exists_cyclicTour_le_aux n hT hn f r; exact ⟨n, hn, g, hg0, hlen⟩

/-- Every finite tree admits a rooted Hamiltonian ordering starting at `r` whose path plus
return edge has length at most `2 * treeLength f T`. -/
theorem IsTree.exists_rooted_path_tour_le {V E : Type*} [PseudoMetricSpace E]
    [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) (f : V → E) (r : V) :
    ∃ (n : ℕ) (_ : Fintype.card V = n + 1) (g : Fin (n + 1) ≃ V), g 0 = r ∧
      (∑ i : Fin n, Dist.dist (f (g i.castSucc)) (f (g i.succ))) +
        Dist.dist (f (g (Fin.last n))) (f r) ≤ 2 * treeLength f T := by
  obtain ⟨n, hn, g, hg0, hlen⟩ := PaperLib.SimpleGraph.IsTree.exists_cyclicTour_le hT f r
  refine ⟨n, hn, g, hg0, ?_⟩
  have hsum : ∑ i : Fin (n + 1), Dist.dist (f (g i)) (f (g (i + 1))) =
      (∑ i : Fin n, Dist.dist (f (g i.castSucc)) (f (g i.succ))) +
        Dist.dist (f (g (Fin.last n))) (f r) := by
    rw [Fin.sum_univ_castSucc]; congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ congrArg (fun x ↦ Dist.dist (f (g i.castSucc)) (f (g x)))
        (Fin.ext ((fin_add_one_val (Fin.ne_of_lt (Fin.castSucc_lt_last i))).trans rfl))
    · rw [fin_last_add_one, hg0]
  linarith

end DoubledTree

end PaperLib.SimpleGraph

namespace PaperLib.EuclideanGeometry

/-- Doubled-tree factor-2 bound for degree-2 spanning trees. -/
theorem boundedDegreeMstLength_two_le_two_mul_mstLength {E : Type*} [PseudoMetricSpace E]
    (X : Finset E) : boundedDegreeMstLength 2 X ≤ 2 * mstLength X := by
  rcases X.eq_empty_or_nonempty with rfl | hne
  · rw [boundedDegreeMstLength_eq_zero_of_card_le_one 2 (by simp),
      mstLength_eq_zero_of_card_le_one (by simp), mul_zero]
  · obtain ⟨T, hT, hTlen⟩ := exists_isTree_treeLength_eq_mstLength hne
    obtain ⟨n, _, g, _, htour⟩ := PaperLib.SimpleGraph.IsTree.exists_rooted_path_tour_le
      hT Subtype.val ⟨hne.choose, hne.choose_spec⟩
    let P := SimpleGraph.pathOnSeq g g.injective
    have hPtree : P.IsTree := SimpleGraph.pathOnSeq_isTree_of_surj g g.injective g.surjective
    have hPdeg : ∀ v : X, (by classical exact P.degree v ≤ 2) := fun v ↦ by
      classical
      exact SimpleGraph.pathOnSeq_degree_le_two g g.injective v
    have hPlen : SimpleGraph.treeLength Subtype.val P ≤ 2 * mstLength X := by
      rw [SimpleGraph.treeLength_pathOnSeq, ← hTlen]
      linarith [dist_nonneg (x := (g (Fin.last n) : E)) (y := hne.choose)]
    exact (boundedDegreeMstLength_le_of_isTree hPtree hPdeg).trans hPlen

/-- Doubled-tree factor-2 bound for degree-3 spanning trees. -/
theorem boundedDegreeMstLength_three_le_two_mul_mstLength {E : Type*} [PseudoMetricSpace E]
    (X : Finset E) : boundedDegreeMstLength 3 X ≤ 2 * mstLength X :=
  (boundedDegreeMstLength_le_of_le (by norm_num) (Or.inl le_rfl)).trans
    (boundedDegreeMstLength_two_le_two_mul_mstLength X)

section RootedPathReduction

private lemma tree_parent_existsUnique {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (r : V) {w : V} (hw : w ≠ r) :
    ∃! v : V, T.Adj v w ∧ T.dist r w = T.dist r v + 1 := by
  classical
  obtain ⟨p, hp, hplen⟩ := (hT.connected r w).exists_path_of_dist
  have hrev_ne : ∀ q : T.Walk w r, (∃ v : V, T.Adj w v ∧ ∃ q' : T.Walk v r,
      q.length = q'.length + 1) := fun q ↦ by
    cases q with | nil => exact absurd rfl hw | cons hadj' q' => exact ⟨_, hadj', q', rfl⟩
  obtain ⟨v, hadj', q', hqlen⟩ := hrev_ne p.reverse
  have hadj : T.Adj v w := hadj'.symm
  have hdv_le : T.dist r v ≤ T.dist r w - 1 := by
    have := SimpleGraph.dist_le q'.reverse
    rw [SimpleGraph.Walk.length_reverse] at this hqlen; omega
  have hdw : T.dist r w = T.dist r v + 1 := by
    rcases hT.dist_eq_dist_add_one_of_adj r hadj with h | h <;> omega
  refine ⟨v, ⟨hadj, hdw⟩, fun v' ⟨hadj', hdw'⟩ ↦ ?_⟩
  obtain ⟨p₁, hp₁, hp₁_len⟩ := (hT.connected r v).exists_path_of_dist
  obtain ⟨p₂, hp₂, hp₂_len⟩ := (hT.connected r v').exists_path_of_dist
  have hw₁ : w ∉ p₁.support := fun hm ↦ by
    have h1 := SimpleGraph.dist_le (p₁.takeUntil w hm)
    have h2 := SimpleGraph.Walk.length_takeUntil_le_length p₁ hm; linarith [h1, h2, hp₁_len, hdw]
  have hw₂ : w ∉ p₂.support := fun hm ↦ by
    have h1 := SimpleGraph.dist_le (p₂.takeUntil w hm)
    have h2 := SimpleGraph.Walk.length_takeUntil_le_length p₂ hm; linarith [h1, h2, hp₂_len, hdw']
  have heq := (hT.existsUnique_path r w).unique (hp₁.concat hw₁ hadj) (hp₂.concat hw₂ hadj')
  simpa [SimpleGraph.Walk.penultimate_concat] using (congrArg SimpleGraph.Walk.penultimate heq).symm

private noncomputable def treeChildren {V : Type*} [Fintype V] (T : SimpleGraph V) (r v : V) :
    Finset V :=
  by classical exact Finset.univ.filter fun w ↦ T.Adj v w ∧ T.dist r w = T.dist r v + 1

private lemma treeChildren_mem {V : Type*} [Fintype V] {T : SimpleGraph V} {r v w : V} :
    w ∈ treeChildren T r v ↔ T.Adj v w ∧ T.dist r w = T.dist r v + 1 := by
  classical
  simp [treeChildren]

private lemma treeChildren_card_sum {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) : ∑ v : V, (treeChildren T r v).card = Fintype.card V - 1 := by
  classical
  rw [← Finset.card_sigma (s := Finset.univ) (t := treeChildren T r)]
  have hbij : (Finset.univ.sigma (treeChildren T r)).card = (Finset.univ.erase r).card := by
    refine Finset.card_bij (fun p _ ↦ p.2) (fun p hp ↦ ?_)
      (fun p₁ hp₁ p₂ hp₂ h ↦ ?_) (fun w hw ↦ ?_)
    · rw [Finset.mem_sigma, treeChildren_mem] at hp
      exact Finset.mem_erase.mpr ⟨fun h ↦ by simp [h] at hp, Finset.mem_univ _⟩
    · rw [Finset.mem_sigma, treeChildren_mem] at hp₁ hp₂
      have hp1 : p₁.1 = p₂.1 :=
        (tree_parent_existsUnique hT r (fun h ↦ by simp [h] at hp₁)).unique hp₁.2 (h ▸ hp₂.2)
      exact Sigma.ext hp1 (by rw [h])
    · rw [Finset.mem_erase] at hw
      obtain ⟨v, hv, _⟩ := tree_parent_existsUnique hT r hw.1
      exact ⟨⟨v, w⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ v, treeChildren_mem.mpr hv⟩, rfl⟩
  rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]

private lemma treeLength_eq_sum_treeChildren {V E : Type*} [PseudoMetricSpace E] [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (r : V) (f : V → E) :
    SimpleGraph.treeLength f T = ∑ v : V, ∑ w ∈ treeChildren T r v, dist (f w) (f v) := by
  classical
  have := Fintype.ofFinite T.edgeSet
  rw [SimpleGraph.treeLength_eq_sum,
    Finset.sum_sigma' (s := Finset.univ) (t := treeChildren T r) (f := fun v w ↦ dist (f w) (f v))]
  refine Eq.symm (Finset.sum_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_ ?_)
  · intro p hp; rw [Finset.mem_sigma, treeChildren_mem] at hp; exact T.mem_edgeFinset.mpr hp.2.1
  · intro p₁ hp₁ p₂ hp₂ h
    rw [Finset.mem_sigma, treeChildren_mem] at hp₁ hp₂; rw [Sym2.eq_iff] at h
    rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Sigma.ext ha (by rw [hb])
    · exfalso; rw [ha, hb] at hp₁; omega
  · intro e he; induction e using Sym2.ind with
    | _ x y =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      rcases hT.dist_eq_dist_add_one_of_adj r he with h | h
      · exact ⟨⟨y, x⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ y,
          treeChildren_mem.mpr ⟨he.symm, h⟩⟩, Sym2.eq_swap⟩
      · exact ⟨⟨x, y⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ x,
          treeChildren_mem.mpr ⟨he, h⟩⟩, rfl⟩
  · intro p _; simp [dist_comm]

private lemma exists_child_path_replacement {E V : Type*} [PseudoMetricSpace E] [Fintype V]
    {T : SimpleGraph V} (r : V) (f : V → E) {C : ℝ}
    (hpath : ∀ (m : ℕ) (v : E) (a : Fin m → E),
      ∃ σ : Equiv.Perm (Fin m), rootedPathLength v a σ ≤ C * ∑ i : Fin m, dist (a i) v)
    (v : V) :
    ∃ R : SimpleGraph V,
      (∀ e ∈ R.edgeSet, ∃ x y : V, e = s(x, y) ∧
        ((x ∈ treeChildren T r v ∧ y ∈ treeChildren T r v) ∨
          (x = v ∧ y ∈ treeChildren T r v))) ∧
      (∀ w ∈ treeChildren T r v, R.Reachable v w) ∧
      (by classical exact R.degree v ≤ 1) ∧
      (∀ w ∈ treeChildren T r v, (by classical exact R.degree w ≤ 2)) ∧
      (∀ u : V, u ≠ v → u ∉ treeChildren T r v → (by classical exact R.degree u = 0)) ∧
      R.edgeSet.ncard = (treeChildren T r v).card ∧
      SimpleGraph.treeLength f R ≤ C * ∑ w ∈ treeChildren T r v, dist (f w) (f v) := by
  classical
  let ch := treeChildren T r v
  have hself : v ∉ ch := fun hv ↦ (treeChildren_mem.mp hv).1.ne rfl
  rcases Nat.eq_zero_or_pos ch.card with hm0 | hmpos
  · have hemp : ch = ∅ := Finset.card_eq_zero.mp hm0
    refine ⟨⊥, by simp, fun w hw ↦ by simp [ch, hemp] at hw, by simp,
      fun w hw ↦ by simp [ch, hemp] at hw, fun _ _ _ ↦ by simp,
      by simp [ch, hm0], by simp [ch, hemp]⟩
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hmpos.ne'
    let enum : Fin (k + 1) ≃ ch := (ch.equivFinOfCardEq hk).symm
    let a : Fin (k + 1) → E := fun i ↦ f (enum i).1; obtain ⟨σ, hσ⟩ := hpath (k + 1) (f v) a
    let seq : Fin (k + 2) → V := Fin.cons v fun i ↦ (enum (σ i)).1
    have hseq_inj : Function.Injective seq := fun i j hij ↦ by
      induction i using Fin.cases with
      | zero => induction j using Fin.cases with
        | zero => rfl
        | succ j => exfalso; simp only [seq, Fin.cons_zero, Fin.cons_succ] at hij
                    exact hself (hij ▸ (enum (σ j)).2)
      | succ i => induction j using Fin.cases with
        | zero => exfalso; simp only [seq, Fin.cons_zero, Fin.cons_succ] at hij
                  exact hself (hij.symm ▸ (enum (σ i)).2)
        | succ j => simp only [seq, Fin.cons_succ] at hij
                    exact congrArg Fin.succ (σ.injective (enum.injective (Subtype.ext hij)))
    let R := SimpleGraph.pathOnSeq seq hseq_inj; have := Fintype.ofFinite R.edgeSet
    refine ⟨R, ?_, ?_, ?_, fun w _ ↦ SimpleGraph.pathOnSeq_degree_le_two seq hseq_inj w, ?_, ?_, ?_⟩
    · intro e he; induction e using Sym2.ind with | _ x y =>
        rw [SimpleGraph.mem_edgeSet] at he; rcases he with ⟨i, hi⟩
        induction i using Fin.cases with
        | zero => exact ⟨v, (enum (σ 0)).1, hi, Or.inr ⟨rfl, (enum (σ 0)).2⟩⟩
        | succ i => exact ⟨(enum (σ i.castSucc)).1, (enum (σ i.succ)).1, hi,
            Or.inl ⟨(enum (σ i.castSucc)).2, (enum (σ i.succ)).2⟩⟩
    · intro w hw; obtain ⟨j, hj⟩ := (σ.trans enum).surjective ⟨w, hw⟩
      have hseqj : seq j.succ = w := congrArg Subtype.val hj
      exact hseqj ▸ SimpleGraph.pathOnSeq_reachable seq hseq_inj j.succ
    · change (SimpleGraph.pathOnSeq seq hseq_inj).degree (seq 0) ≤ 1
      exact SimpleGraph.pathOnSeq_degree_zero_le_one seq hseq_inj
    · intro u huv huc; refine SimpleGraph.pathOnSeq_degree_notMem_range seq hseq_inj ?_
      rintro ⟨j, rfl⟩; induction j using Fin.cases with
      | zero => exact huv rfl | succ j => exact huc (enum (σ j)).2
    · rw [← R.coe_edgeFinset, Set.ncard_coe_finset, SimpleGraph.pathOnSeq_edgeFinset_card, hk]
    · have hlenR : SimpleGraph.treeLength f R = rootedPathLength (f v) a σ := by
        rw [SimpleGraph.treeLength_pathOnSeq, Fin.sum_univ_succ, rootedPathLength_succ]
        simp [seq, a]
      have hsum_a : ∑ i : Fin (k + 1), dist (a i) (f v) = ∑ w ∈ ch, dist (f w) (f v) :=
        Finset.sum_bij (fun i _ ↦ (enum i).1) (fun i _ ↦ (enum i).2)
          (fun _ _ _ _ h ↦ enum.injective (Subtype.ext h)) (fun w hw ↦ by
            obtain ⟨i, hi⟩ := enum.surjective ⟨w, hw⟩
            exact ⟨i, Finset.mem_univ i, congrArg Subtype.val hi⟩) (fun _ _ ↦ rfl)
      rw [hlenR, ← hsum_a]; exact hσ

/-- Rooted-path reduction: a universal rooted-path bound with constant `C` implies
`boundedDegreeMstLength 3 X ≤ C * mstLength X` for every finite set `X`. -/
theorem mstThree_le_mul_mst_of_forall_rootedPath {E : Type*} [PseudoMetricSpace E]
    {C : ℝ} (hpath : ∀ (m : ℕ) (v : E) (a : Fin m → E),
      ∃ σ : Equiv.Perm (Fin m), rootedPathLength v a σ ≤ C * ∑ i : Fin m, dist (a i) v)
    (X : Finset E) : boundedDegreeMstLength 3 X ≤ C * mstLength X := by
  classical
  by_cases hcard : X.card ≤ 1
  · simp [boundedDegreeMstLength_eq_zero_of_card_le_one 3 hcard,
      mstLength_eq_zero_of_card_le_one hcard]
  have hne : X.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨T, hT, hTlen⟩ := exists_isTree_treeLength_eq_mstLength hne
  let r : X := ⟨hne.choose, hne.choose_spec⟩
  have hchild_uniq : ∀ {v₁ v₂ w : X}, w ∈ treeChildren T r v₁ →
      w ∈ treeChildren T r v₂ → v₁ = v₂ := fun hv₁ hv₂ ↦ by
    rw [treeChildren_mem] at hv₁ hv₂
    exact (tree_parent_existsUnique hT r (fun h ↦ by subst h; simp at hv₁)).unique hv₁ hv₂
  choose R hR_edge hR_reach hR_degv hR_degc hR_dego hR_card hR_len using
    fun v : X ↦ exists_child_path_replacement (T := T) r (Subtype.val : X → E) hpath v
  have hdisj : (Set.univ : Set X).Pairwise fun v₁ v₂ ↦ Disjoint (R v₁) (R v₂) := by
    intro v₁ _ v₂ _ hvne; rw [← SimpleGraph.disjoint_edgeSet, Set.disjoint_iff]
    intro e ⟨he₁, he₂⟩; obtain ⟨x₁, y₁, heq₁, hcase₁⟩ := hR_edge v₁ e he₁
    obtain ⟨x₂, y₂, heq₂, hcase₂⟩ := hR_edge v₂ e he₂
    have hmax_side : ∀ {v x y : X}, e = s(x, y) →
        ((x ∈ treeChildren T r v ∧ y ∈ treeChildren T r v) ∨ (x = v ∧ y ∈ treeChildren T r v)) →
        ∃ z ∈ e, z ∈ treeChildren T r v ∧ ∀ w ∈ e, T.dist r w ≤ T.dist r z := by
      intro v x y he hcase; rcases hcase with ⟨hx, hy⟩ | ⟨rfl, hy⟩
      · rcases le_total (T.dist r x) (T.dist r y) with hle | hle
        · exact ⟨y, by simp [he], hy, fun w hw ↦ by
            rw [he, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> omega⟩
        · exact ⟨x, by simp [he], hx, fun w hw ↦ by
            rw [he, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> omega⟩
      · refine ⟨y, by simp [he], hy, fun w hw ↦ ?_⟩
        rw [he, Sym2.mem_iff] at hw; have := (treeChildren_mem.mp hy).2
        rcases hw with rfl | rfl <;> omega
    obtain ⟨z₁, hz₁mem, hz₁c, hz₁max⟩ := hmax_side heq₁ hcase₁
    obtain ⟨z₂, hz₂mem, hz₂c, hz₂max⟩ := hmax_side heq₂ hcase₂; by_cases h12 : z₁ = z₂
    · exact hvne (hchild_uniq hz₁c (h12 ▸ hz₂c))
    · have hdz : T.dist r z₁ = T.dist r z₂ := le_antisymm (hz₂max z₁ hz₁mem) (hz₁max z₂ hz₂mem)
      have hz₂_in_v₁ : z₂ ∈ treeChildren T r v₁ := by
        have hdz₁ := (treeChildren_mem.mp hz₁c).2; rcases hcase₁ with ⟨hx₁, hy₁⟩ | ⟨rfl, hy₁⟩
        · rw [heq₁, Sym2.mem_iff] at hz₂mem; rcases hz₂mem with rfl | rfl <;> assumption
        · rw [heq₁, Sym2.mem_iff] at hz₁mem hz₂mem; rcases hz₁mem with rfl | rfl
          · exfalso; have := hz₁max y₁ (by simp [heq₁]); omega
          · rcases hz₂mem with rfl | rfl
            · exfalso; omega
            · exact absurd rfl h12
      exact hvne (hchild_uniq hz₂_in_v₁ hz₂c)
  let T' : SimpleGraph X := Finset.univ.sup R
  have hdisj' : ((Finset.univ : Finset X) : Set X).Pairwise fun v₁ v₂ ↦ Disjoint (R v₁) (R v₂) :=
    Finset.coe_univ (α := X) ▸ hdisj
  have hT'card : Nat.card T'.edgeSet + 1 = Nat.card X := by
    have := Fintype.ofFinite T'.edgeSet; have h1 : Nat.card T'.edgeSet = T'.edgeSet.ncard := by
      rw [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet, ← Set.ncard_coe_finset T'.edgeFinset,
        T'.coe_edgeFinset]
    rw [h1, SimpleGraph.card_edgeSet_finset_sup_of_pairwiseDisjoint
        (Finset.univ : Finset X) R hdisj',
      Finset.sum_congr rfl (fun v (_ : v ∈ Finset.univ) ↦ hR_card v), treeChildren_card_sum hT r,
      Nat.card_eq_fintype_card (α := X), Fintype.card_coe]; omega
  have hT'reach : ∀ d : ℕ, ∀ x : X, T.dist r x = d → T'.Reachable r x := fun d ↦ by
    induction d with
    | zero => intro x hx; rw [(hT.connected.dist_eq_zero_iff).mp hx]
    | succ d ih => intro x hx; have hxr : x ≠ r := by rintro rfl; simp at hx
                   obtain ⟨v, hv, _⟩ := tree_parent_existsUnique hT r hxr
                   exact (ih v (by omega)).trans ((hR_reach v x (treeChildren_mem.mpr hv)).mono
                     (Finset.le_sup (f := R) (Finset.mem_univ v)))
  have : Nonempty X := hne.to_subtype
  have hT'tree : T'.IsTree := SimpleGraph.isTree_iff_connected_and_card.mpr
    ⟨⟨fun u v ↦ (hT'reach _ u rfl).symm.trans (hT'reach _ v rfl)⟩, hT'card⟩
  have hT'deg : ∀ u : X, T'.degree u ≤ 3 := fun u ↦ by
    have hsum_deg : T'.degree u = ∑ v : X, (R v).degree u := by
      convert SimpleGraph.degree_finset_sup_of_pairwiseDisjoint (Finset.univ : Finset X) R hdisj' u
    rw [hsum_deg]; by_cases hur : u = r
    · subst hur; rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
      have hrest : ∑ v ∈ Finset.univ.erase r, (R v).degree r = 0 := Finset.sum_eq_zero fun v hv ↦
        hR_dego v r (Finset.ne_of_mem_erase hv).symm (fun h ↦ by simp [treeChildren_mem] at h)
      rw [hrest, add_zero]; exact (hR_degv r).trans (by norm_num)
    · obtain ⟨p, hp, _⟩ := tree_parent_existsUnique hT r hur; have hpc := treeChildren_mem.mpr hp
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u),
        ← Finset.add_sum_erase (Finset.univ.erase u) _
          (Finset.mem_erase.mpr ⟨hp.1.ne, Finset.mem_univ p⟩)]
      have hrest : ∑ v ∈ (Finset.univ.erase u).erase p, (R v).degree u = 0 :=
        Finset.sum_eq_zero fun v hv ↦ by
          rw [Finset.mem_erase, Finset.mem_erase] at hv
          exact hR_dego v u hv.2.1.symm fun huc ↦ hv.1 (hchild_uniq huc hpc)
      rw [hrest, add_zero]; have hdu := hR_degv u; have hdp := hR_degc p u hpc; omega
  have hT'len : SimpleGraph.treeLength Subtype.val T' ≤ C * mstLength X := by
    rw [SimpleGraph.treeLength_finset_sup_of_pairwiseDisjoint (Finset.univ : Finset X) R hdisj']
    calc ∑ v : X, SimpleGraph.treeLength Subtype.val (R v)
        ≤ ∑ v : X, C * ∑ w ∈ treeChildren T r v, dist (w : E) (v : E) :=
          Finset.sum_le_sum fun v _ ↦ hR_len v
      _ = C * ∑ v : X, ∑ w ∈ treeChildren T r v, dist (w : E) (v : E) := (Finset.mul_sum _ _ _).symm
      _ = C * mstLength X := by rw [← treeLength_eq_sum_treeChildren hT r Subtype.val, hTlen]
  exact (boundedDegreeMstLength_le_of_isTree hT'tree hT'deg).trans hT'len

end RootedPathReduction

section Ratios

/-- Worst-case ratio `boundedDegreeMstLength 3 X / mstLength X` in `EuclideanSpace ℝ (Fin D)`. -/
noncomputable def degreeThreeRatio (D : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ X : Finset (EuclideanSpace ℝ (Fin D)), 2 ≤ X.card ∧
    r = boundedDegreeMstLength 3 X / mstLength X}

/-- The dimension-free supremum of `degreeThreeRatio D` over `D ≥ 1`. -/
noncomputable def degreeThreeSupRatio : ℝ :=
  sSup {r : ℝ | ∃ D : ℕ, 1 ≤ D ∧ r = degreeThreeRatio D}

theorem degreeThreeRatio_bddAbove (D : ℕ) :
    BddAbove {r : ℝ | ∃ X : Finset (EuclideanSpace ℝ (Fin D)), 2 ≤ X.card ∧
      r = boundedDegreeMstLength 3 X / mstLength X} := by
  refine ⟨2, ?_⟩; rintro r ⟨X, hcard, rfl⟩
  exact (div_le_iff₀ (mstLength_pos_of_two_le hcard)).mpr
    (boundedDegreeMstLength_three_le_two_mul_mstLength X)

theorem degreeThreeRatio_nonneg (D : ℕ) : 0 ≤ degreeThreeRatio D := by
  rw [degreeThreeRatio]; refine Real.sSup_nonneg ?_
  rintro r ⟨X, _, rfl⟩; exact div_nonneg (boundedDegreeMstLength_nonneg 3 X) (mstLength_nonneg X)

theorem degreeThreeRatio_le_of_forall {D : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ X : Finset (EuclideanSpace ℝ (Fin D)), 2 ≤ X.card →
      boundedDegreeMstLength 3 X ≤ C * mstLength X) : degreeThreeRatio D ≤ C := by
  rw [degreeThreeRatio]; refine Real.sSup_le ?_ hC
  rintro r ⟨X, hcard, rfl⟩; exact (div_le_iff₀ (mstLength_pos_of_two_le hcard)).mpr (h X hcard)

private def embedEuclidean (D₁ D₂ : ℕ) :
    EuclideanSpace ℝ (Fin D₁) → EuclideanSpace ℝ (Fin D₂) :=
  fun x ↦ WithLp.toLp 2 fun j : Fin D₂ ↦ if hj : j.1 < D₁ then x ⟨j.1, hj⟩ else 0

private lemma isometry_embedEuclidean {D₁ D₂ : ℕ} (h : D₁ ≤ D₂) :
    Isometry (embedEuclidean D₁ D₂) := by
  rw [isometry_iff_dist_eq]; intro x y
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq]
  refine Eq.symm (Finset.sum_bij_ne_zero (fun i _ _ ↦ Fin.castLE h i)
    (fun _ _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ _ _ hij ↦ Fin.castLE_injective h hij)
    (fun j _ hj ↦ ?_) (fun i _ _ ↦ ?_))
  · by_cases hlt : j.1 < D₁
    · exact ⟨⟨j.1, hlt⟩, Finset.mem_univ _, by simpa [embedEuclidean, hlt] using hj, rfl⟩
    · exfalso; simp [embedEuclidean, hlt] at hj
  · simp [embedEuclidean, i.2]

theorem degreeThreeRatio_mono {D₁ D₂ : ℕ} (h1 : 1 ≤ D₁) (hle : D₁ ≤ D₂) :
    degreeThreeRatio D₁ ≤ degreeThreeRatio D₂ := by
  have hne : {r : ℝ | ∃ X : Finset (EuclideanSpace ℝ (Fin D₁)), 2 ≤ X.card ∧
      r = boundedDegreeMstLength 3 X / mstLength X}.Nonempty := by
    let p₀ : EuclideanSpace ℝ (Fin D₁) := 0
    let p₁ : EuclideanSpace ℝ (Fin D₁) := WithLp.toLp 2 fun i : Fin D₁ ↦ if i.1 = 0 then 1 else 0
    have hpne : p₀ ≠ p₁ := fun h ↦ by
      have h0 : p₀ ⟨0, h1⟩ = p₁ ⟨0, h1⟩ := congrFun (congrArg WithLp.ofLp h) ⟨0, h1⟩
      simp [p₀, p₁] at h0
    exact ⟨boundedDegreeMstLength 3 {p₀, p₁} / mstLength {p₀, p₁},
      {p₀, p₁}, by simp [Finset.card_pair hpne], rfl⟩
  refine csSup_le_csSup (degreeThreeRatio_bddAbove D₂) hne ?_; rintro r ⟨X, hcard, rfl⟩
  let ι := embedEuclidean D₁ D₂; have hι := isometry_embedEuclidean hle
  refine ⟨X.image ι, ?_, ?_⟩
  · rw [Finset.card_image_of_injective X hι.injective]; exact hcard
  · rw [boundedDegreeMstLength_image_of_isometry hι, mstLength_image_of_isometry hι]

theorem div_le_degreeThreeRatio {D : ℕ} (X : Finset (EuclideanSpace ℝ (Fin D)))
    (hcard : 2 ≤ X.card) : boundedDegreeMstLength 3 X / mstLength X ≤ degreeThreeRatio D :=
  le_csSup (degreeThreeRatio_bddAbove D) ⟨X, hcard, rfl⟩

theorem degreeThreeSupRatio_bddAbove :
    BddAbove {r : ℝ | ∃ D : ℕ, 1 ≤ D ∧ r = degreeThreeRatio D} := by
  refine ⟨2, ?_⟩; rintro r ⟨D, _, rfl⟩
  exact degreeThreeRatio_le_of_forall (by norm_num) fun X _ ↦
    boundedDegreeMstLength_three_le_two_mul_mstLength X

theorem le_degreeThreeSupRatio {D : ℕ} (hD : 1 ≤ D) : degreeThreeRatio D ≤ degreeThreeSupRatio :=
  le_csSup degreeThreeSupRatio_bddAbove ⟨D, hD, rfl⟩

theorem degreeThreeSupRatio_le_of_forall {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ D : ℕ, 1 ≤ D → degreeThreeRatio D ≤ C) : degreeThreeSupRatio ≤ C := by
  rw [degreeThreeSupRatio]; refine Real.sSup_le ?_ hC; rintro r ⟨D, hD, rfl⟩; exact h D hD

end Ratios

section PlanarWitnesses

private lemma planar_ne_of_coord {a b c d : ℝ} (h : a ≠ c ∨ b ≠ d) :
    (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[c, d] := fun heq ↦
  h.elim (fun hac ↦ hac (congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) heq))
    (fun hbd ↦ hbd (congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) heq))

private lemma sum_edgeLength_ge_card {X : Finset (EuclideanSpace ℝ (Fin 2))}
    (S : Finset (Sym2 X)) (hS : ∀ e ∈ S, ¬ e.IsDiag)
    (hdist : ∀ u v : X, u ≠ v → 1 ≤ dist (u : _) (v : _)) :
    (S.card : ℝ) ≤ ∑ e ∈ S, SimpleGraph.edgeLength (Subtype.val : X → _) e := by
  have h1 : (S.card : ℝ) = ∑ _ ∈ S, (1 : ℝ) := by simp
  rw [h1]; refine Finset.sum_le_sum fun e he ↦ ?_
  induction e using Sym2.ind with | _ u v =>
    exact hdist u v (Sym2.mk_isDiag_iff.not.mp (hS s(u, v) he))

/-- A 3-point right triangle witness `{(0, 0), (1, 0), (0, 1)}` in `ℝ²`. -/
noncomputable def rightTriangleWitness : Finset (EuclideanSpace ℝ (Fin 2)) :=
  {!₂[0, 0], !₂[1, 0], !₂[0, 1]}

private lemma rightTriangleWitness_pairwise_ne :
    (!₂[(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[1, 0] ∧
    (!₂[(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[0, 1] ∧
    (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[0, 1] :=
  ⟨planar_ne_of_coord (by norm_num), planar_ne_of_coord (by norm_num),
    planar_ne_of_coord (by norm_num)⟩

theorem card_rightTriangleWitness : rightTriangleWitness.card = 3 := by
  have ⟨h01, h02, h12⟩ := rightTriangleWitness_pairwise_ne
  simp [rightTriangleWitness, Finset.card_insert_of_notMem, h01, h02, h12]

private lemma dist_rightTriangle_ge_one {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ rightTriangleWitness) (hy : y ∈ rightTriangleWitness) (hxy : x ≠ y) :
    1 ≤ dist x y := by
  have hsq : 1 ≤ dist x y ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    simp only [rightTriangleWitness, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | exact absurd rfl hxy | norm_num [Real.dist_eq]
  nlinarith [dist_nonneg (x := x) (y := y)]

private lemma exists_rightTriangle_tree_deg_two_len_two :
    ∃ T : SimpleGraph rightTriangleWitness, T.IsTree ∧
      (∀ v : rightTriangleWitness, (by classical exact T.degree v ≤ 2)) ∧
      SimpleGraph.treeLength Subtype.val T = 2 := by
  classical
  let p0 : rightTriangleWitness := ⟨!₂[0, 0], by simp [rightTriangleWitness]⟩
  let p1 : rightTriangleWitness := ⟨!₂[1, 0], by simp [rightTriangleWitness]⟩
  let p2 : rightTriangleWitness := ⟨!₂[0, 1], by simp [rightTriangleWitness]⟩
  let seq : Fin 3 → rightTriangleWitness := ![p1, p0, p2]
  have hseq_inj : Function.Injective seq := by
    have ⟨h01, h02, h12⟩ := rightTriangleWitness_pairwise_ne
    intro i j hij; fin_cases i <;> fin_cases j <;>
      simp [seq, p0, p1, p2, Subtype.ext_iff, h01, h01.symm, h02, h02.symm, h12, h12.symm] at hij ⊢
  have hseq_surj : Function.Surjective seq := by
    rintro ⟨x, hx⟩; simp only [rightTriangleWitness, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl; exacts [⟨1, rfl⟩, ⟨0, rfl⟩, ⟨2, rfl⟩]
  refine ⟨SimpleGraph.pathOnSeq seq hseq_inj,
    SimpleGraph.pathOnSeq_isTree_of_surj seq hseq_inj hseq_surj,
    fun v ↦ by classical exact SimpleGraph.pathOnSeq_degree_le_two seq hseq_inj v, ?_⟩
  rw [SimpleGraph.treeLength_pathOnSeq, Fin.sum_univ_two]
  have hd10 : dist (p1 : EuclideanSpace ℝ (Fin 2)) (p0 : EuclideanSpace ℝ (Fin 2)) = 1 := by
    rw [← sq_eq_sq₀ dist_nonneg (by norm_num), EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    norm_num [p0, p1, Real.dist_eq]
  have hd02 : dist (p0 : EuclideanSpace ℝ (Fin 2)) (p2 : EuclideanSpace ℝ (Fin 2)) = 1 := by
    rw [← sq_eq_sq₀ dist_nonneg (by norm_num), EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    norm_num [p0, p2, Real.dist_eq]
  change dist (p1 : EuclideanSpace ℝ (Fin 2)) (p0 : EuclideanSpace ℝ (Fin 2)) +
    dist (p0 : EuclideanSpace ℝ (Fin 2)) (p2 : EuclideanSpace ℝ (Fin 2)) = 2
  linarith [hd10, hd02]

theorem mstLength_rightTriangleWitness : mstLength rightTriangleWitness = 2 := by
  classical
  have hne : rightTriangleWitness.Nonempty :=
    Finset.card_pos.mp (by rw [card_rightTriangleWitness]; norm_num)
  obtain ⟨T₀, hT₀, _, hT₀len⟩ := exists_rightTriangle_tree_deg_two_len_two
  have hge : 2 ≤ mstLength rightTriangleWitness := by
    obtain ⟨T, hT, hTlen⟩ := exists_isTree_treeLength_eq_mstLength hne
    have := Fintype.ofFinite T.edgeSet; have hcard : #T.edgeFinset = 2 := by
      have hcs := hT.card_edgeFinset; rw [Fintype.card_coe, card_rightTriangleWitness] at hcs; omega
    rw [← hTlen, SimpleGraph.treeLength_eq_sum]
    simpa [hcard] using sum_edgeLength_ge_card T.edgeFinset
      (fun e he ↦ T.not_isDiag_of_mem_edgeFinset he)
      (fun u v huv ↦ dist_rightTriangle_ge_one u.2 v.2 (Subtype.coe_ne_coe.mpr huv))
  exact le_antisymm (hT₀len ▸ mstLength_le_of_isTree hT₀) hge

theorem boundedDegreeMstLength_three_rightTriangleWitness :
    boundedDegreeMstLength 3 rightTriangleWitness = 2 := by
  have hge : 2 ≤ boundedDegreeMstLength 3 rightTriangleWitness := by
    rw [← mstLength_rightTriangleWitness]
    exact mstLength_le_boundedDegreeMstLength (Or.inl (by norm_num))
  obtain ⟨T₀, hT₀, hdeg₀, hT₀len⟩ := exists_rightTriangle_tree_deg_two_len_two
  exact le_antisymm
    (hT₀len ▸ boundedDegreeMstLength_le_of_isTree hT₀ fun v ↦ (hdeg₀ v).trans (by norm_num)) hge

/-- A 5-point star witness `{(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1)}` in `ℝ²`. -/
noncomputable def starFiveWitness : Finset (EuclideanSpace ℝ (Fin 2)) :=
  {!₂[0, 0], !₂[1, 0], !₂[-1, 0], !₂[0, 1], !₂[0, -1]}

private lemma starFiveWitness_pairwise_ne :
    let q0 : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]; let q1 : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let q2 : EuclideanSpace ℝ (Fin 2) := !₂[-1, 0]; let q3 : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
    let q4 : EuclideanSpace ℝ (Fin 2) := !₂[0, -1]
    q0 ≠ q1 ∧ q0 ≠ q2 ∧ q0 ≠ q3 ∧ q0 ≠ q4 ∧
    q1 ≠ q2 ∧ q1 ≠ q3 ∧ q1 ≠ q4 ∧ q2 ≠ q3 ∧ q2 ≠ q4 ∧ q3 ≠ q4 :=
  ⟨planar_ne_of_coord (by norm_num), planar_ne_of_coord (by norm_num),
    planar_ne_of_coord (by norm_num), planar_ne_of_coord (by norm_num),
    planar_ne_of_coord (by norm_num), planar_ne_of_coord (by norm_num),
    planar_ne_of_coord (by norm_num), planar_ne_of_coord (by norm_num),
    planar_ne_of_coord (by norm_num), planar_ne_of_coord (by norm_num)⟩

theorem card_starFiveWitness : starFiveWitness.card = 5 := by
  rcases starFiveWitness_pairwise_ne with ⟨h01, h02, h03, h04, h12, h13, h14, h23, h24, h34⟩
  simp [starFiveWitness, Finset.card_insert_of_notMem, h01, h02, h03, h04, h12, h13, h14,
    h23, h24, h34]

private lemma dist_starFive_ge_one {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ starFiveWitness) (hy : y ∈ starFiveWitness) (hxy : x ≠ y) : 1 ≤ dist x y := by
  have hsq : 1 ≤ dist x y ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    simp only [starFiveWitness, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl | rfl <;>
      rcases hy with rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hxy | norm_num [Real.dist_eq]
  nlinarith [dist_nonneg (x := x) (y := y)]

private lemma dist_starFive_noncenter_ge_sqrt_two {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ starFiveWitness) (hy : y ∈ starFiveWitness) (hxy : x ≠ y)
    (hx0 : x ≠ !₂[0, 0]) (hy0 : y ≠ !₂[0, 0]) : Real.sqrt 2 ≤ dist x y := by
  have hsq : 2 ≤ dist x y ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    simp only [starFiveWitness, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl | rfl <;>
      rcases hy with rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hxy | exact absurd rfl hx0 | exact absurd rfl hy0 |
        norm_num [Real.dist_eq]
  rw [Real.sqrt_le_iff]; exact ⟨dist_nonneg, hsq⟩

theorem mstLength_starFiveWitness : mstLength starFiveWitness = 4 := by
  classical
  have hne : starFiveWitness.Nonempty := Finset.card_pos.mp (by rw [card_starFiveWitness]; norm_num)
  have hle : mstLength starFiveWitness ≤ 4 := by
    let c : starFiveWitness := ⟨!₂[0, 0], by simp [starFiveWitness]⟩
    let T := SimpleGraph.starGraph c; have hT := SimpleGraph.isTree_starGraph c
    have := Fintype.ofFinite T.edgeSet; have hcard : #T.edgeFinset = 4 := by
      have hcs := hT.ncard_edgeSet_add_one
      rw [← T.coe_edgeFinset, Set.ncard_coe_finset, Nat.card_eq_fintype_card, Fintype.card_coe,
        card_starFiveWitness] at hcs; omega
    have hlen : SimpleGraph.treeLength Subtype.val T = 4 := by
      rw [SimpleGraph.treeLength_eq_sum]
      have hd_one : ∀ v : starFiveWitness, v ≠ c →
          dist (v : EuclideanSpace ℝ (Fin 2)) (c : EuclideanSpace ℝ (Fin 2)) = 1 := by
        rintro ⟨v, hv⟩ hvc
        simp only [starFiveWitness, Finset.mem_insert, Finset.mem_singleton] at hv
        have hsq : dist v (c : EuclideanSpace ℝ (Fin 2)) ^ 2 = 1 := by
          rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
          rcases hv with rfl | rfl | rfl | rfl | rfl
          · exact absurd rfl hvc
          all_goals norm_num [c, Real.dist_eq]
        nlinarith [dist_nonneg (x := v) (y := (c : EuclideanSpace ℝ (Fin 2)))]
      have heq : ∀ e ∈ T.edgeFinset, SimpleGraph.edgeLength Subtype.val e = 1 := fun e he ↦ by
        induction e using Sym2.ind with | _ u v =>
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.starGraph_adj] at he
          rcases he.2 with rfl | rfl
          · rw [SimpleGraph.edgeLength_mk, dist_comm]; exact hd_one v he.1.symm
          · rw [SimpleGraph.edgeLength_mk]; exact hd_one u he.1
      rw [Finset.sum_congr rfl heq, Finset.sum_const, hcard]; norm_num
    exact hlen ▸ mstLength_le_of_isTree hT
  have hge : 4 ≤ mstLength starFiveWitness := by
    obtain ⟨T, hT, hTlen⟩ := exists_isTree_treeLength_eq_mstLength hne
    have := Fintype.ofFinite T.edgeSet; have hcard : #T.edgeFinset = 4 := by
      have hcs := hT.card_edgeFinset; rw [Fintype.card_coe, card_starFiveWitness] at hcs; omega
    rw [← hTlen, SimpleGraph.treeLength_eq_sum]
    simpa [hcard] using sum_edgeLength_ge_card T.edgeFinset
      (fun e he ↦ T.not_isDiag_of_mem_edgeFinset he)
      (fun u v huv ↦ dist_starFive_ge_one u.2 v.2 (Subtype.coe_ne_coe.mpr huv))
  exact le_antisymm hle hge

theorem three_add_sqrt_two_le_boundedDegreeMstLength_three_starFiveWitness :
    3 + Real.sqrt 2 ≤ boundedDegreeMstLength 3 starFiveWitness := by
  classical
  have hne : starFiveWitness.Nonempty := Finset.card_pos.mp (by rw [card_starFiveWitness]; norm_num)
  obtain ⟨T, hT, hTdeg, hTlen⟩ :=
    exists_isTree_maxDegree_le_treeLength_eq (d := 3) hne (Or.inl (by norm_num))
  have := Fintype.ofFinite T.edgeSet
  let c : starFiveWitness := ⟨!₂[0, 0], by simp [starFiveWitness]⟩
  have hcard : #T.edgeFinset = 4 := by
    have hcs := hT.card_edgeFinset; rw [Fintype.card_coe, card_starFiveWitness] at hcs; omega
  have hinc_card : #(T.edgeFinset.filter fun e ↦ c ∈ e) ≤ 3 := by
    have hbij : (T.edgeFinset.filter fun e ↦ c ∈ e).card = (T.neighborFinset c).card := by
      refine Eq.symm (Finset.card_bij (fun w _ ↦ s(c, w)) ?_ ?_ ?_)
      · intro w hw; exact Finset.mem_filter.mpr
          ⟨T.mem_edgeFinset.mpr ((SimpleGraph.mem_neighborFinset T c w).mp hw), by simp⟩
      · intro w₁ hw₁ w₂ hw₂ h; rw [SimpleGraph.mem_neighborFinset] at hw₁ hw₂; rw [Sym2.eq_iff] at h
        rcases h with ⟨_, h2⟩ | ⟨h1, _⟩; exacts [h2, absurd h1 (SimpleGraph.Adj.ne hw₂)]
      · intro e he; induction e using Sym2.ind with | _ u v =>
          rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Sym2.mem_iff]
            at he
          rcases he.2 with rfl | rfl
          · exact ⟨v, (SimpleGraph.mem_neighborFinset T c v).mpr he.1, rfl⟩
          · exact ⟨u, (SimpleGraph.mem_neighborFinset T c u).mpr he.1.symm, Sym2.eq_swap⟩
    rw [hbij, SimpleGraph.card_neighborFinset_eq_degree]
    exact (forall_degree_le_iff_maxDegree_le T 3).mpr hTdeg c
  have hnot : (T.edgeFinset.filter fun e ↦ c ∉ e).Nonempty := by
    rw [← Finset.card_pos]
    have := Finset.card_filter_add_card_filter_not (p := fun e ↦ c ∈ e) (s := T.edgeFinset); omega
  obtain ⟨e₀, he₀⟩ := hnot; rw [Finset.mem_filter] at he₀
  have he₀_len : Real.sqrt 2 ≤ SimpleGraph.edgeLength (Subtype.val : starFiveWitness → _) e₀ := by
    induction e₀ using Sym2.ind with | _ u v =>
      rw [SimpleGraph.edgeLength_mk]
      exact dist_starFive_noncenter_ge_sqrt_two u.2 v.2
        (Subtype.coe_ne_coe.mpr (T.mem_edgeFinset.mp he₀.1).ne)
        (fun h ↦ he₀.2 (by simp [show u = c from Subtype.ext h]))
        (fun h ↦ he₀.2 (by simp [show v = c from Subtype.ext h]))
  have hrest_len : (3 : ℝ) ≤ ∑ e ∈ T.edgeFinset.erase e₀,
      SimpleGraph.edgeLength (Subtype.val : starFiveWitness → _) e := by
    have hcard_erase : #(T.edgeFinset.erase e₀) = 3 := by rw [Finset.card_erase_of_mem he₀.1, hcard]
    simpa [hcard_erase] using sum_edgeLength_ge_card (T.edgeFinset.erase e₀)
      (fun e he ↦ T.not_isDiag_of_mem_edgeFinset (Finset.mem_of_mem_erase he))
      (fun u v huv ↦ dist_starFive_ge_one u.2 v.2 (Subtype.coe_ne_coe.mpr huv))
  rw [← hTlen, SimpleGraph.treeLength_eq_sum, ← Finset.add_sum_erase T.edgeFinset _ he₀.1]; linarith

theorem four_lt_boundedDegreeMstLength_three_starFiveWitness :
    4 < boundedDegreeMstLength 3 starFiveWitness := by
  have h1 : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith [three_add_sqrt_two_le_boundedDegreeMstLength_three_starFiveWitness]

end PlanarWitnesses

end PaperLib.EuclideanGeometry
