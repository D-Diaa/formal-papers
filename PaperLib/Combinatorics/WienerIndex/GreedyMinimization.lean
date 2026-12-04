module

public import PaperLib.Combinatorics.WienerIndex.BranchTransfer
public import PaperLib.Combinatorics.WienerIndex.GreedyCharacterization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Greedy Trees Uniquely Minimize the Wiener Index for Given Degree Sequence

This file proves Hua Wang's greedy minimization theorem: among all finite trees with a prescribed
degree multiset (equivalently, prescribed order and non-leaf degree sequence), the Wiener index is
minimized **if and only if** the tree is a greedy tree, and every centroid of a Wiener-minimizing
tree serves as a greedy BFS root.

## Main declarations

- `SimpleGraph.IsTree.sum_two_mul_sub_card_pathSlice_eq_distSum_sub`: along any indexed tree path
  `p : Fin (L + 1) → V`, `∑ r, (2 r - L) |pathSlice p r| = g_T(p 0) - g_T(p L)`.
- `SimpleGraph.IsTree.degree_le_of_distSum_le_of_wienerIndex_minimal`: in any Wiener-minimal tree
  `T`, `T.distSum x ≤ T.distSum y → T.degree y ≤ T.degree x`.
- `SimpleGraph.IsTree.card_pathSlice_le_of_distSum_le_of_wienerIndex_minimal`: in any
  Wiener-minimal tree `T`, `T.distSum (p L) ≤ T.distSum (p 0) → |pathSlice p 0| ≤ |pathSlice p L|`.
- `SimpleGraph.IsTree.wienerIndex_tailSwapGraph_sub_distSum`: expresses the tail-swap Wiener-index
  change along `p : Fin (L + 3) → V` directly in terms of `T.distSum (p 1) - T.distSum (p (L + 1))`.
- `SimpleGraph.IsTree.card_pathSlice_and_distSum_le_of_tailSwap_minimal`: in any Wiener-minimal
  tree `T`, `T.distSum (p 1) ≤ T.distSum (p (L + 1))` forces both
  `|pathSlice p (L + 2)| ≤ |pathSlice p 0|` and `T.distSum (p 0) ≤ T.distSum (p (L + 2))`.
- `SimpleGraph.IsTree.isGreedyTree_of_wienerIndex_minimal_of_isTreeCentroid`: every centroid `r` of
  a Wiener-minimizing tree `T` satisfies `T.IsGreedyTree r` (covering both unique-centroid and
  bicentroid trees uniformly).
- `SimpleGraph.IsUnrootedGreedyTree.wienerIndex_le`: for any greedy tree `T₁` on `V₁` and any tree
  `T₂` on `V₂` with `T₁.degreeMultiset = T₂.degreeMultiset`, `T₁.wienerIndex ≤ T₂.wienerIndex`.
- `SimpleGraph.IsUnrootedGreedyTree.wienerIndex_le_of_nonLeafDegreeSeq_eq`: same bound under equal
  vertex count and equal `nonLeafDegreeSeq`.
- `SimpleGraph.IsTree.forall_wienerIndex_le_iff_isUnrootedGreedyTree`: exact characterization of
  Wiener-minimizing trees within a degree sequence (`↔ T.IsUnrootedGreedyTree`).
- `SimpleGraph.IsGreedyBFSOrder.antitone_card_rootedSubtreeFinset`: along any greedy BFS order `e`
  of `(T, r)`, rooted subtree sizes `|T(e i)|` are antitone.
- `SimpleGraph.wienerIndex_starGraph_le_fin4`: concrete `[Nontrivial]` witness on `Fin 4`.
-/

@[expose] public section

namespace SimpleGraph

section PathDistSumIdentities

private lemma telescope_fin_sub : ∀ (M : ℕ) (f : Fin (M + 1) → ℤ),
    ∑ i : Fin M, (f i.castSucc - f i.succ) = f 0 - f (Fin.last M)
  | 0, f => by simp
  | M + 1, f => by
      rw [Fin.sum_univ_castSucc]
      simp only [← Fin.castSucc_succ]
      rw [telescope_fin_sub M (fun k ↦ f k.castSucc)]
      simp only [Fin.castSucc_zero]
      change (f 0 - f (Fin.castSucc (Fin.last M))) +
        (f (Fin.castSucc (Fin.last M)) - f (Fin.last (M + 1))) = f 0 - f (Fin.last (M + 1))
      ring

private lemma sum_slice_weights_fin (M : ℕ) (m : Fin (M + 1) → ℤ) :
    (∑ i : Fin M,
      ((∑ r ∈ Finset.univ.filter (fun r : Fin (M + 1) ↦ i.succ ≤ r), m r) -
        ∑ r ∈ Finset.univ.filter (fun r : Fin (M + 1) ↦ r ≤ i.castSucc), m r)) =
      ∑ r : Fin (M + 1), (2 * (r.val : ℤ) - M) * m r := by
  have hterm : ∀ i : Fin M,
      ((∑ r ∈ Finset.univ.filter (fun r : Fin (M + 1) ↦ i.succ ≤ r), m r) -
        ∑ r ∈ Finset.univ.filter (fun r : Fin (M + 1) ↦ r ≤ i.castSucc), m r) =
      ∑ r : Fin (M + 1), (if i.val < r.val then m r else -m r) := fun i ↦ by
    have hpart : (Finset.univ : Finset (Fin (M + 1))) =
        Finset.univ.filter (fun r : Fin (M + 1) ↦ i.succ ≤ r) ∪
          Finset.univ.filter (fun r : Fin (M + 1) ↦ r ≤ i.castSucc) := by
      ext r
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff,
        Fin.le_def, Fin.val_succ, Fin.val_castSucc]
      omega
    have hdisj : Disjoint
        (Finset.univ.filter (fun r : Fin (M + 1) ↦ i.succ ≤ r))
        (Finset.univ.filter (fun r : Fin (M + 1) ↦ r ≤ i.castSucc)) :=
      Finset.disjoint_left.mpr fun r h1 h2 ↦ by
        have v1 := (Finset.mem_filter.mp h1).2
        have v2 := (Finset.mem_filter.mp h2).2
        simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc] at v1 v2
        omega
    conv_rhs => rw [hpart, Finset.sum_union hdisj]
    have hs1 : ∑ x ∈ Finset.univ.filter (fun r : Fin (M + 1) ↦ i.succ ≤ r),
        (if i.val < x.val then m x else -m x) =
        ∑ x ∈ Finset.univ.filter (fun r : Fin (M + 1) ↦ i.succ ≤ r), m x :=
      Finset.sum_congr rfl fun x hx ↦ by
        have vx := (Finset.mem_filter.mp hx).2
        simp only [Fin.le_def, Fin.val_succ] at vx
        have hlt : i.val < x.val := by omega
        simp [hlt]
    have hs2 : ∑ x ∈ Finset.univ.filter (fun r : Fin (M + 1) ↦ r ≤ i.castSucc),
        (if i.val < x.val then m x else -m x) =
        -(∑ x ∈ Finset.univ.filter (fun r : Fin (M + 1) ↦ r ≤ i.castSucc), m x) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun x hx ↦ by
        have vx := (Finset.mem_filter.mp hx).2
        simp only [Fin.le_def, Fin.val_castSucc] at vx
        have hge : ¬(i.val < x.val) := by omega
        simp [hge]
    rw [hs1, hs2, sub_eq_add_neg]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hpart_i : (Finset.univ : Finset (Fin M)) =
      Finset.univ.filter (fun i : Fin M ↦ i.val < r.val) ∪
        Finset.univ.filter (fun i : Fin M ↦ ¬(i.val < r.val)) := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    exact em _
  have hdisj_i : Disjoint
      (Finset.univ.filter (fun i : Fin M ↦ i.val < r.val))
      (Finset.univ.filter (fun i : Fin M ↦ ¬(i.val < r.val))) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hc_lt : (Finset.univ.filter (fun i : Fin M ↦ i.val < r.val)).card = r.val := by
    have hr_le : r.val ≤ M := Nat.le_of_lt_succ r.isLt
    refine Finset.card_bij (fun i _ ↦ i.val)
      (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ ⟨⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) hr_le⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩) |>.trans
      (Finset.card_range r.val)
  have hc_ge : (Finset.univ.filter (fun i : Fin M ↦ ¬(i.val < r.val))).card = M - r.val := by
    have hcard := congrArg Finset.card hpart_i
    rw [Finset.card_fin, Finset.card_union_of_disjoint hdisj_i, hc_lt] at hcard
    omega
  rw [hpart_i, Finset.sum_union hdisj_i]
  have hs_pos : ∑ x ∈ Finset.univ.filter (fun i : Fin M ↦ i.val < r.val),
      (if x.val < r.val then m r else -m r) = (r.val : ℤ) * m r := by
    have hcongr : ∑ x ∈ Finset.univ.filter (fun i : Fin M ↦ i.val < r.val),
        (if x.val < r.val then m r else -m r) =
        ∑ _x ∈ Finset.univ.filter (fun i : Fin M ↦ i.val < r.val), m r :=
      Finset.sum_congr rfl fun x hx ↦ by simp [(Finset.mem_filter.mp hx).2]
    rw [hcongr, Finset.sum_const, hc_lt, nsmul_eq_mul]
  have hs_neg : ∑ x ∈ Finset.univ.filter (fun i : Fin M ↦ ¬(i.val < r.val)),
      (if x.val < r.val then m r else -m r) = -(((M - r.val : ℕ) : ℤ) * m r) := by
    have hcongr : ∑ x ∈ Finset.univ.filter (fun i : Fin M ↦ ¬(i.val < r.val)),
        (if x.val < r.val then m r else -m r) =
        ∑ _x ∈ Finset.univ.filter (fun i : Fin M ↦ ¬(i.val < r.val)), (-m r) :=
      Finset.sum_congr rfl fun x hx ↦ by simp [(Finset.mem_filter.mp hx).2]
    rw [hcongr, Finset.sum_const, hc_ge, nsmul_eq_mul, mul_neg]
  have hr_le : r.val ≤ M := Nat.le_of_lt_succ r.isLt
  rw [hs_pos, hs_neg, Nat.cast_sub hr_le]
  ring

/-- Along any indexed tree path `p : Fin (L + 1) → V`, the weighted slice sum
`∑ r, (2 * r - L) * |pathSlice p r|` equals `T.distSum (p 0) - T.distSum (p (Fin.last L))`. -/
theorem IsTree.sum_two_mul_sub_card_pathSlice_eq_distSum_sub {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {L : ℕ} {p : Fin (L + 1) → V}
    (hp : T.IsIndexedTreePath p) :
    ∑ r : Fin (L + 1), (2 * (r.val : ℤ) - L) * (T.pathSlice p r).card =
      (T.distSum (p 0) : ℤ) - T.distSum (p (Fin.last L)) := by
  classical
  rw [← sum_slice_weights_fin L (fun r ↦ ((T.pathSlice p r).card : ℤ)),
    ← telescope_fin_sub L (fun r ↦ (T.distSum (p r) : ℤ))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hadj : T.Adj (p i.succ) (p i.castSucc) := (hp.2 i).symm
  rw [hT.distSum_sub_distSum_eq hadj, hT.card_edgeSide_succ_eq_sum_pathSlice hp i,
    hT.card_edgeSide_castSucc_eq_sum_pathSlice hp i]
  push_cast
  rfl

open scoped Classical in
/-- **Master Lemma A (`distSum → degree` Antitonicity)**: in any tree `T` minimizing `wienerIndex`
for its `degreeMultiset`, smaller or equal vertex transmission `T.distSum x ≤ T.distSum y` forces
larger or equal vertex degree `T.degree y ≤ T.degree x`. -/
theorem IsTree.degree_le_of_distSum_le_of_wienerIndex_minimal {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree)
    (hmin : ∀ T' : SimpleGraph V, T'.IsTree → T'.degreeMultiset = T.degreeMultiset →
      T.wienerIndex ≤ T'.wienerIndex)
    {x y : V} (hg : T.distSum x ≤ T.distSum y) :
    T.degree y ≤ T.degree x := by
  classical
  by_cases hxy : x = y
  · rw [hxy]
  · by_contra hdeg_gt
    obtain ⟨q, hq_len⟩ := (hT.connected y x).exists_walk_length_eq_dist
    have hq_path : q.IsPath := Walk.isPath_of_length_eq_dist q hq_len
    have hL_pos : 1 ≤ q.length := by
      rw [hq_len]
      have hne0 : T.dist y x ≠ 0 := fun h0 ↦ hxy (hT.connected.dist_eq_zero_iff.mp h0).symm
      omega
    let p : Fin (q.length + 1) → V := fun i ↦ q.getVert i.val
    have hp : T.IsIndexedTreePath p := hq_path.isIndexedTreePath_getVert
    have hp0 : p 0 = y := q.getVert_zero
    have hpL : p (Fin.last q.length) = x := q.getVert_length
    have hdeg_lt : T.degree (p (Fin.last q.length)) < T.degree (p 0) := by
      rw [hp0, hpL]; omega
    obtain ⟨Ny, _, _, hB_pos, _, hT', _, _, _, hdm', _, hdiff⟩ :=
      hT.exists_branchTransfer_of_degree_lt hL_pos hp hdeg_lt
    have hle_w : T.wienerIndex ≤
        (T.branchSwapGraph (p 0) (p (Fin.last q.length)) Ny ∅).wienerIndex :=
      hmin _ hT' hdm'
    rw [hT.sum_two_mul_sub_card_pathSlice_eq_distSum_sub hp] at hdiff
    let Bnat : ℕ := (Ny.biUnion fun w ↦ T.edgeSide w (p 0)).card
    have hB1 : (1 : ℤ) ≤ (Bnat : ℤ) := by exact_mod_cast hB_pos
    have hL1 : (1 : ℤ) ≤ (q.length : ℤ) := by exact_mod_cast hL_pos
    have hg_z : (0 : ℤ) ≤ (T.distSum (p 0) : ℤ) - T.distSum (p (Fin.last q.length)) := by
      rw [hp0, hpL]; omega
    have hpos_inner :
        1 ≤ ((T.distSum (p 0) : ℤ) - T.distSum (p (Fin.last q.length))) +
          (q.length : ℤ) * (Bnat : ℤ) := by nlinarith
    have hneg :
        -(Bnat : ℤ) * (((T.distSum (p 0) : ℤ) - T.distSum (p (Fin.last q.length))) +
          (q.length : ℤ) * (Bnat : ℤ)) < 0 := by nlinarith
    have hdiff' : (((T.branchSwapGraph (p 0) (p (Fin.last q.length)) Ny ∅).wienerIndex : ℤ) -
        T.wienerIndex) =
        -(Bnat : ℤ) * (((T.distSum (p 0) : ℤ) - T.distSum (p (Fin.last q.length))) +
          (q.length : ℤ) * (Bnat : ℤ)) := hdiff
    omega

/-- **Master Lemma B (`distSum → pathSlice` Monotonicity)**: along any indexed path `p` (`1 ≤ L`) in
a Wiener-minimal tree `T`, `T.distSum (p L) ≤ T.distSum (p 0)` forces
`(T.pathSlice p 0).card ≤ (T.pathSlice p (Fin.last L)).card`. -/
theorem IsTree.card_pathSlice_le_of_distSum_le_of_wienerIndex_minimal {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree)
    (hmin : ∀ T' : SimpleGraph V, T'.IsTree → T'.degreeMultiset = T.degreeMultiset →
      T.wienerIndex ≤ T'.wienerIndex)
    {L : ℕ} (hL : 1 ≤ L) {p : Fin (L + 1) → V} (hp : T.IsIndexedTreePath p)
    (hg : T.distSum (p (Fin.last L)) ≤ T.distSum (p 0)) :
    (T.pathSlice p 0).card ≤ (T.pathSlice p (Fin.last L)).card := by
  classical
  by_contra hlt_s
  obtain ⟨hT', hdm', _, hdiff⟩ := hT.wienerIndex_fullBranchSwap_sub hL hp
  have hle_w := hmin _ hT' hdm'
  let mid : Finset (Fin (L + 1)) :=
    Finset.univ.filter (fun r : Fin (L + 1) ↦ 0 < r.val ∧ r.val < L)
  have huniv : (Finset.univ : Finset (Fin (L + 1))) = insert 0 (insert (Fin.last L) mid) := by
    ext r
    simp only [mid, Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
    by_cases hr0 : r.val = 0
    · exact Or.inl (Fin.ext hr0)
    · by_cases hrL : r.val = L
      · exact Or.inr (Or.inl (Fin.ext hrL))
      · have := r.isLt; exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  have h0_not : (0 : Fin (L + 1)) ∉ insert (Fin.last L) mid := by
    simp only [mid, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, not_or]
    exact ⟨fun h ↦ by have hv := congrArg Fin.val h; dsimp [Fin.last] at hv; omega,
      fun h ↦ Nat.lt_irrefl 0 h.1⟩
  have hL_not : Fin.last L ∉ mid := by
    simp only [mid, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_last]
    exact fun h ↦ Nat.lt_irrefl L h.2
  have htot := hT.sum_two_mul_sub_card_pathSlice_eq_distSum_sub hp
  conv at htot =>
    lhs
    rw [huniv, Finset.sum_insert h0_not, Finset.sum_insert hL_not]
  simp only [Fin.val_zero, Fin.val_last, Nat.cast_zero] at htot
  let δ : ℤ := ((T.pathSlice p (Fin.last L)).card : ℤ) - (T.pathSlice p 0).card
  have hmid_eq : ∑ r ∈ mid, (2 * (r.val : ℤ) - L) * (T.pathSlice p r).card =
      ((T.distSum (p 0) : ℤ) - T.distSum (p (Fin.last L))) - (L : ℤ) * δ := by
    dsimp only [δ]
    linear_combination htot
  change (_ : ℤ) - T.wienerIndex = δ * ∑ r ∈ mid, (2 * (r.val : ℤ) - L) * (T.pathSlice p r).card
    at hdiff
  rw [hmid_eq] at hdiff
  have hδ_neg : δ ≤ -1 := by dsimp only [δ]; omega
  have hL_int : (1 : ℤ) ≤ L := by exact_mod_cast hL
  have hpos_factor : 1 ≤ ((T.distSum (p 0) : ℤ) - T.distSum (p (Fin.last L))) - (L : ℤ) * δ := by
    nlinarith
  have hprod_neg : δ * (((T.distSum (p 0) : ℤ) - T.distSum (p (Fin.last L))) - (L : ℤ) * δ) < 0 :=
    by nlinarith
  omega

/-- Expresses `wienerIndex_tailSwapGraph_sub` directly in terms of
`T.distSum (p 1) - T.distSum (p ⟨L + 1, _⟩)`. -/
theorem IsTree.wienerIndex_tailSwapGraph_sub_distSum {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {L : ℕ} (hL : 1 ≤ L)
    {p : Fin (L + 3) → V} (hp : T.IsIndexedTreePath p) :
    (((T.tailSwapGraph (p 1) (p 0) (p ⟨L + 1, by omega⟩) (p ⟨L + 2, by omega⟩)).wienerIndex : ℤ) -
      T.wienerIndex) =
      (((T.pathSlice p (Fin.last (L + 2))).card : ℤ) - (T.pathSlice p 0).card) *
        (((T.distSum (p 1) : ℤ) - T.distSum (p ⟨L + 1, by omega⟩)) -
          (L : ℤ) * (((T.pathSlice p (Fin.last (L + 2))).card : ℤ) -
            (T.pathSlice p 0).card)) := by
  classical
  rw [hT.wienerIndex_tailSwapGraph_sub hL hp]
  congr 1
  have htot := hT.sum_two_mul_sub_card_pathSlice_eq_distSum_sub hp
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc] at htot
  have h1_eq : (1 : Fin (L + 3)) = ⟨1, by omega⟩ :=
    Fin.ext (Nat.mod_eq_of_lt (a := 1) (b := L + 3) (by omega))
  have hadj0 : T.Adj (p ⟨1, by omega⟩) (p 0) := (hp.2 0).symm
  have hadjL : T.Adj (p ⟨L + 1, by omega⟩) (p (Fin.last (L + 2))) := hp.2 ⟨L + 1, by omega⟩
  have hg0 := hT.distSum_sub_distSum_eq hadj0
  have hgL := hT.distSum_sub_distSum_eq hadjL
  have hs0 : T.pathSlice p 0 = T.edgeSide (p 0) (p ⟨1, by omega⟩) :=
    pathSlice_zero_eq_edgeSide (by omega)
  have hsL : T.pathSlice p (Fin.last (L + 2)) =
      T.edgeSide (p (Fin.last (L + 2))) (p ⟨L + 1, by omega⟩) :=
    pathSlice_last_eq_edgeSide (by omega)
  have hc0 := hT.card_edgeSide_add_card_edgeSide hadj0
  have hcL := hT.card_edgeSide_add_card_edgeSide hadjL
  rw [← hs0] at hg0 hc0
  rw [← hsL] at hgL hcL
  have hmid_sum : ∑ j : Fin (L + 1),
      (2 * ((Fin.succ (Fin.castSucc j)).val : ℤ) - ↑(L + 2)) *
        (T.pathSlice p (Fin.succ (Fin.castSucc j))).card =
      ∑ j : Fin (L + 1),
        (2 * (j.val : ℤ) - L) * (T.pathSlice p ⟨j.val + 1, by omega⟩).card :=
    Finset.sum_congr rfl fun j _ ↦ by
      have hj_eq : Fin.succ (Fin.castSucc j) = ⟨j.val + 1, by omega⟩ :=
        Fin.ext (by simp [Fin.val_succ, Fin.val_castSucc])
      rw [hj_eq]
      simp only [Nat.cast_add, Nat.cast_ofNat]
      ring
  have hlast_eq : Fin.succ (Fin.last (L + 1)) = Fin.last (L + 2) :=
    Fin.ext (by simp [Fin.val_last])
  rw [hmid_sum, hlast_eq] at htot
  simp only [Fin.val_zero, Fin.val_last, Nat.cast_zero, Nat.cast_add, Nat.cast_ofNat] at htot
  rw [h1_eq]
  have hc0' : ((T.pathSlice p 0).card : ℤ) + (T.edgeSide (p ⟨1, by omega⟩) (p 0)).card =
      Fintype.card V := by exact_mod_cast (by omega :
        (T.pathSlice p 0).card + (T.edgeSide (p ⟨1, by omega⟩) (p 0)).card = Fintype.card V)
  have hcL' : ((T.edgeSide (p ⟨L + 1, by omega⟩) (p (Fin.last (L + 2)))).card : ℤ) +
      (T.pathSlice p (Fin.last (L + 2))).card = Fintype.card V := by exact_mod_cast hcL
  linarith

/-- **Master Lemma C (`tailSwap` Child Dominance)**: along `p : Fin (L + 3) → V` (`1 ≤ L`) in a
Wiener-minimal tree `T`, if `T.distSum (p 1) ≤ T.distSum (p ⟨L + 1, _⟩)`, then
`(T.pathSlice p (Fin.last (L + 2))).card ≤ (T.pathSlice p 0).card` and
`T.distSum (p 0) ≤ T.distSum (p (Fin.last (L + 2)))`. -/
theorem IsTree.card_pathSlice_and_distSum_le_of_tailSwap_minimal {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree)
    (hmin : ∀ T' : SimpleGraph V, T'.IsTree → T'.degreeMultiset = T.degreeMultiset →
      T.wienerIndex ≤ T'.wienerIndex)
    {L : ℕ} (hL : 1 ≤ L) {p : Fin (L + 3) → V} (hp : T.IsIndexedTreePath p)
    (hg : T.distSum (p 1) ≤ T.distSum (p ⟨L + 1, by omega⟩)) :
    (T.pathSlice p (Fin.last (L + 2))).card ≤ (T.pathSlice p 0).card ∧
      T.distSum (p 0) ≤ T.distSum (p (Fin.last (L + 2))) := by
  classical
  have hcard_le : (T.pathSlice p (Fin.last (L + 2))).card ≤ (T.pathSlice p 0).card := by
    by_contra hgt
    let T' := T.tailSwapGraph (p 1) (p 0) (p ⟨L + 1, by omega⟩) (p ⟨L + 2, by omega⟩)
    have hT' : T'.IsTree := hT.isTree_tailSwapGraph hL hp
    have hdm' : T'.degreeMultiset = T.degreeMultiset :=
      (degreeMultiset_eq_of_equiv_degree (Equiv.refl V)
        fun v ↦ hT.degree_tailSwapGraph hL hp v).symm
    have hle_w := hmin T' hT' hdm'
    have hdiff := hT.wienerIndex_tailSwapGraph_sub_distSum hL hp
    let δ : ℤ := ((T.pathSlice p (Fin.last (L + 2))).card : ℤ) - (T.pathSlice p 0).card
    have hδ_pos : 1 ≤ δ := by dsimp only [δ]; omega
    have hL_int : (1 : ℤ) ≤ L := by exact_mod_cast hL
    have hneg_factor :
        ((T.distSum (p 1) : ℤ) - T.distSum (p ⟨L + 1, by omega⟩)) - (L : ℤ) * δ ≤ -1 := by
      nlinarith
    have hprod_neg :
        δ * (((T.distSum (p 1) : ℤ) - T.distSum (p ⟨L + 1, by omega⟩)) - (L : ℤ) * δ) < 0 := by
      nlinarith
    change (T'.wienerIndex : ℤ) - T.wienerIndex =
      δ * (((T.distSum (p 1) : ℤ) - T.distSum (p ⟨L + 1, by omega⟩)) - (L : ℤ) * δ) at hdiff
    omega
  refine ⟨hcard_le, ?_⟩
  have h1_eq : (1 : Fin (L + 3)) = ⟨1, by omega⟩ :=
    Fin.ext (Nat.mod_eq_of_lt (a := 1) (b := L + 3) (by omega))
  have hadj0 : T.Adj (p ⟨1, by omega⟩) (p 0) := (hp.2 0).symm
  have hadjL : T.Adj (p ⟨L + 1, by omega⟩) (p (Fin.last (L + 2))) := hp.2 ⟨L + 1, by omega⟩
  have hg0 := hT.distSum_sub_distSum_eq hadj0
  have hgL := hT.distSum_sub_distSum_eq hadjL
  have hs0 : T.pathSlice p 0 = T.edgeSide (p 0) (p ⟨1, by omega⟩) :=
    pathSlice_zero_eq_edgeSide (by omega)
  have hsL : T.pathSlice p (Fin.last (L + 2)) =
      T.edgeSide (p (Fin.last (L + 2))) (p ⟨L + 1, by omega⟩) :=
    pathSlice_last_eq_edgeSide (by omega)
  have hc0 := hT.card_edgeSide_add_card_edgeSide hadj0
  have hcL := hT.card_edgeSide_add_card_edgeSide hadjL
  rw [← hs0] at hg0 hc0
  rw [← hsL] at hgL hcL
  rw [h1_eq] at hg
  omega

end PathDistSumIdentities

section CentroidGreedyProof

/-- Moving from parent `p` to child `v` away from a centroid `r` never decreases `distSum`. -/
theorem IsTree.distSum_le_of_isTreeParent_of_isTreeCentroid {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {r : V} (hr : T.IsTreeCentroid r)
    {p v : V} (hpv : T.IsTreeParent r p v) :
    T.distSum p ≤ T.distSum v := by
  classical
  have hvr : v ≠ r := fun heq ↦ by
    have := hpv.2; rw [heq, dist_self] at this; omega
  have hv_pos : 0 < T.treeRootHeight r v := hT.connected.treeRootHeight_pos_iff.mpr hvr
  obtain ⟨c₁, hc₁_v, hc₁_h⟩ := hT.exists_isTreeAncestor_of_le r v (k := 1) hv_pos
  have hadj_rc₁ : T.Adj r c₁ := by
    rw [treeRootHeight_def] at hc₁_h
    exact T.dist_eq_one_iff_adj.mp hc₁_h
  have hc₁_par : T.IsTreeParent r r c₁ :=
    ⟨hadj_rc₁, by rw [dist_self, zero_add]; exact hc₁_h.symm⟩
  have hsub : T.edgeSide v p ⊆ T.edgeSide c₁ r := by
    intro x hx
    have hpeq : p = hT.treeParent r v := hT.eq_treeParent_of_isTreeParent hpv
    have hmem_v : x ∈ hT.rootedSubtreeFinset r v := by
      rwa [hT.rootedSubtreeFinset_of_ne hvr, ← hpeq]
    have hvx : T.IsTreeAncestor r v x := (hT.mem_rootedSubtreeFinset_iff r v x).mp hmem_v
    have hc₁x : T.IsTreeAncestor r c₁ x := hT.isTreeAncestor_trans hc₁_v hvx
    have hc₁r_ne : c₁ ≠ r := hT.connected.treeRootHeight_pos_iff.mp (by omega)
    have hmem_c₁ : x ∈ hT.rootedSubtreeFinset r c₁ :=
      (hT.mem_rootedSubtreeFinset_iff r c₁ x).mpr hc₁x
    rwa [hT.rootedSubtreeFinset_of_ne hc₁r_ne,
      ← hT.eq_treeParent_of_isTreeParent hc₁_par] at hmem_c₁
  have hc₁_le : (T.edgeSide c₁ r).card ≤ (T.edgeSide r c₁).card :=
    (hT.isTreeCentroid_iff_forall_adj_card_edgeSide_le.mp hr) c₁ hadj_rc₁
  have hcard_vp_le : (T.edgeSide v p).card ≤ (T.edgeSide c₁ r).card := Finset.card_le_card hsub
  have hsum_rc₁ := hT.card_edgeSide_add_card_edgeSide hadj_rc₁
  have hsum_pv := hT.card_edgeSide_add_card_edgeSide hpv.1
  have hg_sub := hT.distSum_sub_distSum_eq hpv.1
  omega

/-- Moving from ancestor `x` to descendant `y` relative to centroid `r` never decreases
`distSum`. -/
theorem IsTree.distSum_le_of_isTreeAncestor_of_isTreeCentroid {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {r : V} (hr : T.IsTreeCentroid r)
    {x y : V} (hxy : T.IsTreeAncestor r x y) :
    T.distSum x ≤ T.distSum y := by
  suffices ∀ m : ℕ, ∀ {z : V}, T.IsTreeAncestor r x z →
      T.treeRootHeight r z = T.treeRootHeight r x + m → T.distSum x ≤ T.distSum z by
    have hle : T.treeRootHeight r x ≤ T.treeRootHeight r y := by
      simp only [treeRootHeight_def]; rw [isTreeAncestor_iff] at hxy; omega
    exact this (T.treeRootHeight r y - T.treeRootHeight r x) hxy (by omega)
  intro m
  induction m with
  | zero =>
    intro z hxz hzh
    have hzx : z = x := (hT.eq_of_isTreeAncestor_of_height_eq hxz
      (T.isTreeAncestor_refl r z) (by omega)).symm
    rw [hzx]
  | succ m ih =>
    intro z hxz hzh
    have hzr : z ≠ r := hT.connected.treeRootHeight_pos_iff.mp (by omega)
    have hpz := hT.isTreeParent_treeParent hzr
    have hpz_h : T.treeRootHeight r (hT.treeParent r z) = T.treeRootHeight r x + m := by
      have := hpz.2; simp only [treeRootHeight_def] at hzh ⊢; omega
    have hxp : T.IsTreeAncestor r x (hT.treeParent r z) :=
      hT.isTreeAncestor_of_isTreeAncestor_of_height_le hxz
        (isTreeParent_imp_isTreeAncestor hpz) (by omega)
    exact (ih hxp hpz_h).trans (hT.distSum_le_of_isTreeParent_of_isTreeCentroid hr hpz)

/-- Extends the unique path between distinct parents `pa ≠ pb` by children `a` and `b` whenever
neither parent lies in the other child's rooted subtree. -/
private lemma IsTree.exists_tailSwap_path_of_parents {V : Type*} [Finite V]
    {T : SimpleGraph V} (hT : T.IsTree) {r pa a pb b : V}
    (hpa : T.IsTreeParent r pa a) (hpb : T.IsTreeParent r pb b)
    (hp_ne : pa ≠ pb) (hab_ne : a ≠ b)
    (hnot_ab : ¬ T.IsTreeAncestor r a pb) (hnot_ba : ¬ T.IsTreeAncestor r b pa) :
    ∃ L : ℕ, 1 ≤ L ∧ ∃ p : Fin (L + 3) → V,
      T.IsIndexedTreePath p ∧ p 0 = a ∧ p 1 = pa ∧
        p ⟨L + 1, by omega⟩ = pb ∧ p (Fin.last (L + 2)) = b := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have har : a ≠ r := fun heq ↦ by have := hpa.2; rw [heq, dist_self] at this; omega
  have hbr : b ≠ r := fun heq ↦ by have := hpb.2; rw [heq, dist_self] at this; omega
  have hpb_side : pb ∈ T.edgeSide pa a := by
    have hnot_in : pb ∉ T.edgeSide a pa := by
      intro hin
      have hmem : pb ∈ hT.rootedSubtreeFinset r a := by
        rwa [hT.rootedSubtreeFinset_of_ne har, ← hT.eq_treeParent_of_isTreeParent hpa]
      exact hnot_ab ((hT.mem_rootedSubtreeFinset_iff r a pb).mp hmem)
    exact (Finset.mem_union.mp (Finset.eq_univ_iff_forall.mp
      (hT.edgeSide_union_edgeSide pa a) pb)).resolve_right hnot_in
  have hpa_side : pa ∈ T.edgeSide pb b := by
    have hnot_in : pa ∉ T.edgeSide b pb := by
      intro hin
      have hmem : pa ∈ hT.rootedSubtreeFinset r b := by
        rwa [hT.rootedSubtreeFinset_of_ne hbr, ← hT.eq_treeParent_of_isTreeParent hpb]
      exact hnot_ba ((hT.mem_rootedSubtreeFinset_iff r b pa).mp hmem)
    exact (Finset.mem_union.mp (Finset.eq_univ_iff_forall.mp
      (hT.edgeSide_union_edgeSide pb b) pa)).resolve_right hnot_in
  obtain ⟨q, hq_len⟩ := (hT.connected pa pb).exists_walk_length_eq_dist
  have hq_path : q.IsPath := Walk.isPath_of_length_eq_dist q hq_len
  have hL : 1 ≤ q.length := by
    rw [hq_len]
    have h0 : T.dist pa pb ≠ 0 := fun hz ↦ hp_ne (hT.connected.dist_eq_zero_iff.mp hz)
    omega
  have ha_not_q : a ∉ q.support := fun ha_in ↦ by
    have hdrop_len : (q.dropUntil a ha_in).length = T.dist a pb :=
      hT.isAcyclic.length_eq_dist_of_isPath (hq_path.dropUntil ha_in)
    have hsum := congrArg Walk.length (q.take_spec ha_in)
    rw [Walk.length_append, hdrop_len, hq_len] at hsum
    have hd_apb : T.dist a pb = T.dist pa pb + 1 :=
      hT.dist_eq_add_one_of_mem_edgeSide hpa.1 hpb_side
    omega
  have hb_not_q : b ∉ q.support := fun hb_in ↦ by
    have htake_len : (q.takeUntil b hb_in).length = T.dist pa b :=
      hT.isAcyclic.length_eq_dist_of_isPath (hq_path.takeUntil hb_in)
    have hsum := congrArg Walk.length (q.take_spec hb_in)
    rw [Walk.length_append, htake_len, hq_len] at hsum
    have hd_bpa : T.dist b pa = T.dist pb pa + 1 :=
      hT.dist_eq_add_one_of_mem_edgeSide hpb.1 hpa_side
    rw [T.dist_comm (u := b) (v := pa), T.dist_comm (u := pb) (v := pa)] at hd_bpa
    omega
  let q₁ : T.Walk a pb := Walk.cons hpa.1.symm q
  have hq₁_path : q₁.IsPath := (Walk.cons_isPath_iff hpa.1.symm q).mpr ⟨hq_path, ha_not_q⟩
  have hb_not_q₁ : b ∉ q₁.support := by
    simp only [q₁, Walk.support_cons, List.mem_cons, not_or]
    exact ⟨hab_ne.symm, hb_not_q⟩
  let q₂ : T.Walk a b := q₁.concat hpb.1
  have hq₂_path : q₂.IsPath := (q₁.isPath_concat hpb.1).mpr ⟨hq₁_path, hb_not_q₁⟩
  have hq₂_len : q₂.length = q.length + 2 := by
    simp [q₂, q₁]
  let p : Fin (q.length + 3) → V := fun i ↦ q₂.getVert i.val
  have hp : T.IsIndexedTreePath p := by
    have hp_raw := hq₂_path.isIndexedTreePath_getVert
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · have hi : i.val < q₂.length + 1 := by have := i.isLt; omega
      have hj : j.val < q₂.length + 1 := by have := j.isLt; omega
      have hfin_eq : (⟨i.val, hi⟩ : Fin (q₂.length + 1)) = ⟨j.val, hj⟩ :=
        @hp_raw.1 ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij
      exact Fin.ext (Fin.mk.inj_iff.mp hfin_eq)
    · have := i.isLt
      exact q₂.adj_getVert_succ (by simp only [Fin.val_castSucc]; omega)
  have hval1 : (1 : Fin (q.length + 3)).val = 1 :=
    Nat.mod_eq_of_lt (a := 1) (b := q.length + 3) (by omega)
  have hp0 : p 0 = a := q₂.getVert_zero
  have hp1 : p 1 = pa := by
    change q₂.getVert (1 : Fin (q.length + 3)).val = pa
    rw [hval1]
    simp [q₂, q₁, Walk.concat_eq_append]
  have hpL1 : p ⟨q.length + 1, by omega⟩ = pb := by
    change q₂.getVert (q.length + 1) = pb
    simp [q₂, q₁, Walk.concat_eq_append, Walk.getVert_append]
  have hpL2 : p (Fin.last (q.length + 2)) = b := by
    change q₂.getVert (q.length + 2) = b
    rw [← hq₂_len, Walk.getVert_length]
  exact ⟨q.length, hL, p, hp, hp0, hp1, hpL1, hpL2⟩

/-- In any finite tree `T` that minimizes `wienerIndex` among trees on `V` with
`T.degreeMultiset`, **every** centroid `r` of `T` is a greedy root (`T.IsGreedyTree r`). -/
theorem IsTree.isGreedyTree_of_wienerIndex_minimal_of_isTreeCentroid {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree)
    (hmin : ∀ T' : SimpleGraph V, T'.IsTree → T'.degreeMultiset = T.degreeMultiset →
      T.wienerIndex ≤ T'.wienerIndex)
    {r : V} (hr : T.IsTreeCentroid r) :
    T.IsGreedyTree r := by
  classical
  -- Step 1: Across consecutive levels `k` and `k + 1`, `T.distSum w ≤ T.distSum u`.
  have hstep_g : ∀ (k : ℕ) {w u : V},
      T.treeRootHeight r w = k → T.treeRootHeight r u = k + 1 →
      T.distSum w ≤ T.distSum u := by
    intro k
    induction k with
    | zero =>
      intro w u hw0 _
      have hwr : w = r := by
        by_contra hnr
        have := hT.connected.treeRootHeight_pos_iff.mpr hnr
        omega
      rw [hwr]
      exact hr u
    | succ k ih =>
      intro w u hwk huk
      have hwr : w ≠ r := hT.connected.treeRootHeight_pos_iff.mp (by omega)
      have hur : u ≠ r := hT.connected.treeRootHeight_pos_iff.mp (by omega)
      have hpw := hT.isTreeParent_treeParent hwr
      have hpu := hT.isTreeParent_treeParent hur
      have hpw_h : T.treeRootHeight r (hT.treeParent r w) = k := by
        have := hpw.2; simp only [treeRootHeight_def] at hwk ⊢; omega
      have hpu_h : T.treeRootHeight r (hT.treeParent r u) = k + 1 := by
        have := hpu.2; simp only [treeRootHeight_def] at huk ⊢; omega
      by_cases hw_pu : w = hT.treeParent r u
      · rw [hw_pu]
        exact hT.distSum_le_of_isTreeParent_of_isTreeCentroid hr hpu
      · have hp_ne : hT.treeParent r w ≠ hT.treeParent r u := fun heq ↦ by
          rw [heq] at hpw_h; omega
        have hwu_ne : w ≠ u := fun heq ↦ by rw [heq] at hwk; omega
        have hnot_w_pu : ¬ T.IsTreeAncestor r w (hT.treeParent r u) := fun hanc ↦
          hw_pu (hT.eq_of_isTreeAncestor_of_height_eq hanc
            (T.isTreeAncestor_refl r (hT.treeParent r u)) (hwk.trans hpu_h.symm))
        have hnot_u_pw : ¬ T.IsTreeAncestor r u (hT.treeParent r w) := fun hanc ↦ by
          rw [isTreeAncestor_iff] at hanc
          simp only [treeRootHeight_def] at huk hpw_h
          omega
        obtain ⟨L, hL, p, hp, hp0, hp1, hpL1, hpL2⟩ :=
          hT.exists_tailSwap_path_of_parents hpw hpu hp_ne hwu_ne hnot_w_pu hnot_u_pw
        have hg_par : T.distSum (p 1) ≤ T.distSum (p ⟨L + 1, by omega⟩) := by
          rw [hp1, hpL1]
          exact ih hpw_h hpu_h
        have hres := (hT.card_pathSlice_and_distSum_le_of_tailSwap_minimal hmin hL hp hg_par).2
        rwa [hp0, hpL2] at hres
  -- Step 2: Strict height order implies `distSum` order (`h(w) < h(u) → g(w) ≤ g(u)`).
  have hheight_g : ∀ {w u : V}, T.treeRootHeight r w < T.treeRootHeight r u →
      T.distSum w ≤ T.distSum u := fun {w u} hlt ↦ by
    obtain ⟨u₁, hu₁_u, hu₁_h⟩ := hT.exists_isTreeAncestor_of_le r u
      (k := T.treeRootHeight r w + 1) hlt
    exact (hstep_g (T.treeRootHeight r w) rfl hu₁_h).trans
      (hT.distSum_le_of_isTreeAncestor_of_isTreeCentroid hr hu₁_u)
  -- Step 3: Equal-height descendant `distSum` preservation.
  have hdesc_g : ∀ {a₀ b₀ : V}, a₀ ≠ b₀ →
      T.treeRootHeight r a₀ = T.treeRootHeight r b₀ →
      T.distSum a₀ ≤ T.distSum b₀ →
      ∀ {a b : V}, T.IsTreeAncestor r a₀ a → T.IsTreeAncestor r b₀ b →
        T.treeRootHeight r a = T.treeRootHeight r b →
        T.distSum a ≤ T.distSum b := by
    intro a₀ b₀ hne₀ hh₀ hg₀
    suffices ∀ m : ℕ, ∀ {a b : V}, T.IsTreeAncestor r a₀ a → T.IsTreeAncestor r b₀ b →
        T.treeRootHeight r a = T.treeRootHeight r a₀ + m →
        T.treeRootHeight r b = T.treeRootHeight r a₀ + m →
        T.distSum a ≤ T.distSum b by
      intro a b ha hb hhab
      have hle : T.treeRootHeight r a₀ ≤ T.treeRootHeight r a := by
        simp only [treeRootHeight_def]; rw [isTreeAncestor_iff] at ha; omega
      exact this (T.treeRootHeight r a - T.treeRootHeight r a₀) ha hb (by omega) (by omega)
    intro m
    induction m with
    | zero =>
      intro a b ha hb hha hhb
      have ha_eq : a = a₀ := (hT.eq_of_isTreeAncestor_of_height_eq ha
        (T.isTreeAncestor_refl r a) (by omega)).symm
      have hb_eq : b = b₀ := (hT.eq_of_isTreeAncestor_of_height_eq hb
        (T.isTreeAncestor_refl r b) (by omega)).symm
      rw [ha_eq, hb_eq]
      exact hg₀
    | succ m ih =>
      intro a b ha hb hha hhb
      have har : a ≠ r := hT.connected.treeRootHeight_pos_iff.mp (by omega)
      have hbr : b ≠ r := hT.connected.treeRootHeight_pos_iff.mp (by omega)
      have hpa := hT.isTreeParent_treeParent har
      have hpb := hT.isTreeParent_treeParent hbr
      have hpa_h : T.treeRootHeight r (hT.treeParent r a) = T.treeRootHeight r a₀ + m := by
        have := hpa.2; simp only [treeRootHeight_def] at hha ⊢; omega
      have hpb_h : T.treeRootHeight r (hT.treeParent r b) = T.treeRootHeight r a₀ + m := by
        have := hpb.2; simp only [treeRootHeight_def] at hhb ⊢; omega
      have ha₀_pa : T.IsTreeAncestor r a₀ (hT.treeParent r a) :=
        hT.isTreeAncestor_of_isTreeAncestor_of_height_le ha
          (isTreeParent_imp_isTreeAncestor hpa) (by omega)
      have hb₀_pb : T.IsTreeAncestor r b₀ (hT.treeParent r b) :=
        hT.isTreeAncestor_of_isTreeAncestor_of_height_le hb
          (isTreeParent_imp_isTreeAncestor hpb) (by omega)
      have hp_ne : hT.treeParent r a ≠ hT.treeParent r b := fun heq ↦ hne₀ <| by
        rw [heq] at ha₀_pa
        exact hT.eq_of_isTreeAncestor_of_height_eq ha₀_pa hb₀_pb hh₀
      have hab_ne : a ≠ b := fun heq ↦ hp_ne (by rw [heq])
      have hnot_ab : ¬ T.IsTreeAncestor r a (hT.treeParent r b) := fun hanc ↦ by
        rw [isTreeAncestor_iff] at hanc; simp only [treeRootHeight_def] at hha hpb_h; omega
      have hnot_ba : ¬ T.IsTreeAncestor r b (hT.treeParent r a) := fun hanc ↦ by
        rw [isTreeAncestor_iff] at hanc; simp only [treeRootHeight_def] at hhb hpa_h; omega
      obtain ⟨L, hL, p, hp, hp0, hp1, hpL1, hpL2⟩ :=
        hT.exists_tailSwap_path_of_parents hpa hpb hp_ne hab_ne hnot_ab hnot_ba
      have hg_par : T.distSum (p 1) ≤ T.distSum (p ⟨L + 1, by omega⟩) := by
        rw [hp1, hpL1]
        exact ih ha₀_pa hb₀_pb hpa_h hpb_h
      have hres := (hT.card_pathSlice_and_distSum_le_of_tailSwap_minimal hmin hL hp hg_par).2
      rwa [hp0, hpL2] at hres
  -- Step 4: Assemble `IsRepairedGreedyCharacterized` and conclude `IsGreedyTree`.
  have hi : ∀ u : V, T.degree u ≤ T.degree r := fun u ↦
    hT.degree_le_of_distSum_le_of_wienerIndex_minimal hmin (hr u)
  have hiii : ∀ u w : V, T.treeRootHeight r w < T.treeRootHeight r u →
      T.degree u ≤ T.degree w := fun u w hlt ↦
    hT.degree_le_of_distSum_le_of_wienerIndex_minimal hmin (hheight_g hlt)
  have hii : ∀ u w : V, T.degree u = 1 → T.degree w = 1 →
      T.treeRootHeight r u ≤ T.treeRootHeight r w + 1 := fun u w _ hw ↦
    hT.leaf_height_balance_of_root_max_of_height_antitone hi hiii u hw
  have hiv : ∀ u₀ w₀ : V, u₀ ≠ w₀ → T.treeRootHeight r u₀ = T.treeRootHeight r w₀ →
      T.SubtreeBeats r u₀ w₀ →
      ∀ u' w' : V, T.IsTreeAncestor r u₀ u' → T.IsTreeAncestor r w₀ w' →
        T.treeRootHeight r u' = T.treeRootHeight r w' → T.degree w' ≤ T.degree u' := by
    intro u₀ w₀ hne₀ hh₀ hbeats u' w' hu' hw' hhuw'
    obtain ⟨u, w, hu, hw, hhuw, hdeg_lt⟩ := (T.subtreeBeats_iff r u₀ w₀).mp hbeats
    have hgu₀_lt : T.distSum u₀ < T.distSum w₀ := by
      by_contra hnot
      have hgw_le_gu : T.distSum w ≤ T.distSum u :=
        hdesc_g hne₀.symm hh₀.symm (le_of_not_gt hnot) hw hu hhuw.symm
      have hdu_le_dw := hT.degree_le_of_distSum_le_of_wienerIndex_minimal hmin hgw_le_gu
      omega
    exact hT.degree_le_of_distSum_le_of_wienerIndex_minimal hmin
      (hdesc_g hne₀ hh₀ (le_of_lt hgu₀_lt) hu' hw' hhuw')
  exact hT.isGreedyTree_of_isRepairedGreedyCharacterized
    ((T.isRepairedGreedyCharacterized_iff r).mpr ⟨hi, hii, hiii, hiv⟩)

/-- **Greedy Tree Minimization of the Wiener Index**: any unrooted greedy tree `T₁` has Wiener
index at most that of any finite tree `T₂` with the same `degreeMultiset`. -/
theorem IsUnrootedGreedyTree.wienerIndex_le {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂}
    (h₁ : T₁.IsUnrootedGreedyTree) (h₂ : T₂.IsTree)
    (hdm : T₁.degreeMultiset = T₂.degreeMultiset) :
    T₁.wienerIndex ≤ T₂.wienerIndex := by
  classical
  obtain ⟨r₁, hr₁⟩ := h₁
  let _ : Nonempty V₂ := h₂.connected.nonempty
  let S : Finset (SimpleGraph V₂) :=
    Finset.univ.filter (fun G : SimpleGraph V₂ ↦ G.IsTree ∧ G.degreeMultiset = T₂.degreeMultiset)
  have hT₂_mem : T₂ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ T₂, h₂, rfl⟩
  obtain ⟨T_min, hmin_mem, hmin_le⟩ :=
    Finset.exists_min_image S SimpleGraph.wienerIndex ⟨T₂, hT₂_mem⟩
  obtain ⟨hT_min, hdm_min⟩ := (Finset.mem_filter.mp hmin_mem).2
  obtain ⟨r_min, hr_min⟩ := T_min.exists_isTreeCentroid
  have hgreedy_min : T_min.IsGreedyTree r_min :=
    hT_min.isGreedyTree_of_wienerIndex_minimal_of_isTreeCentroid
      (fun T' hT' hdm' ↦ hmin_le T'
        (Finset.mem_filter.mpr ⟨Finset.mem_univ T', hT', hdm'.trans hdm_min⟩))
      hr_min
  rw [hr₁.wienerIndex_eq_of_degreeMultiset_eq hgreedy_min (hdm.trans hdm_min.symm)]
  exact hmin_le T₂ hT₂_mem

/-- **Wang's Main Minimization Theorem for Non-Leaf Degree Sequences**: any greedy tree `T₁` has
Wiener index at most that of any tree `T₂` of the same order and `nonLeafDegreeSeq`. -/
theorem IsUnrootedGreedyTree.wienerIndex_le_of_nonLeafDegreeSeq_eq
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂}
    (h₁ : T₁.IsUnrootedGreedyTree) (h₂ : T₂.IsTree)
    (hcard : Fintype.card V₁ = Fintype.card V₂)
    (hseq : T₁.nonLeafDegreeSeq = T₂.nonLeafDegreeSeq) :
    T₁.wienerIndex ≤ T₂.wienerIndex := by
  obtain ⟨r₁, hr₁⟩ := h₁
  exact hr₁.isUnrootedGreedyTree.wienerIndex_le h₂
    ((hr₁.isTree.degreeMultiset_eq_iff_nonLeafDegreeSeq_eq h₂ hcard).mpr hseq)

/-- **Exact Characterization of Wiener-Minimizing Trees**: a finite tree `T` minimizes the
Wiener index among all trees on `V` with `T.degreeMultiset` if and only if `T` is an unrooted
greedy tree (`T.IsUnrootedGreedyTree`). -/
theorem IsTree.forall_wienerIndex_le_iff_isUnrootedGreedyTree {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) :
    (∀ T' : SimpleGraph V, T'.IsTree → T'.degreeMultiset = T.degreeMultiset →
      T.wienerIndex ≤ T'.wienerIndex) ↔ T.IsUnrootedGreedyTree := by
  constructor
  · intro hmin
    let _ : Nonempty V := hT.connected.nonempty
    obtain ⟨r, hr⟩ := T.exists_isTreeCentroid
    exact (hT.isGreedyTree_of_wienerIndex_minimal_of_isTreeCentroid hmin hr).isUnrootedGreedyTree
  · intro hgreedy T' hT' hdm'
    exact hgreedy.wienerIndex_le hT' hdm'.symm

private lemma card_rootedSubtreeFinset_eq_one_add_sum_children {V : Type*} [Fintype V]
    [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {r x : V}
    (hxr : x ≠ r) :
    (hT.rootedSubtreeFinset r x).card =
      1 + ∑ c ∈ (T.neighborFinset x).erase (hT.treeParent r x),
        (hT.rootedSubtreeFinset r c).card := by
  have hpx := hT.isTreeParent_treeParent hxr
  have hp_of : ∀ {c : V}, c ∈ (T.neighborFinset x).erase (hT.treeParent r x) →
      T.IsTreeParent r x c := fun {c} hc ↦ by
    obtain ⟨hc_ne, hc_adj⟩ := Finset.mem_erase.mp hc
    rw [T.mem_neighborFinset x c] at hc_adj
    rcases (hT.adj_iff_isTreeParent_or r x c).mp hc_adj with hp | hp
    · exact hp
    · exact (hc_ne (hT.eq_treeParent_of_isTreeParent hp)).elim
  have hset_eq : hT.rootedSubtreeFinset r x =
      insert x (((T.neighborFinset x).erase (hT.treeParent r x)).biUnion
        fun c ↦ hT.rootedSubtreeFinset r c) := by
    rw [hT.rootedSubtreeFinset_of_ne hxr, hT.edgeSide_eq_insert_biUnion_erase hpx.1.symm]
    congr 1
    refine Finset.biUnion_congr rfl fun c hc ↦ ?_
    have hxc := hp_of hc
    have hcr : c ≠ r := fun heq ↦ by have := hxc.2; rw [heq, dist_self] at this; omega
    rw [hT.rootedSubtreeFinset_of_ne hcr, ← hT.eq_treeParent_of_isTreeParent hxc]
  have hx_not : x ∉ ((T.neighborFinset x).erase (hT.treeParent r x)).biUnion
      (fun c ↦ hT.rootedSubtreeFinset r c) := by
    simp only [Finset.mem_biUnion, hT.mem_rootedSubtreeFinset_iff, not_exists, not_and]
    intro c hc hcx
    have := (hp_of hc).2; rw [isTreeAncestor_iff] at hcx; omega
  have hdisj_c : (((T.neighborFinset x).erase (hT.treeParent r x)) : Set V).PairwiseDisjoint
      (fun c ↦ hT.rootedSubtreeFinset r c) :=
    fun c₁ hc₁ c₂ hc₂ hne_c ↦ Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ by
      have hp₁ := hp_of hc₁
      have hp₂ := hp_of hc₂
      have hh_eq : T.treeRootHeight r c₁ = T.treeRootHeight r c₂ := by
        have := hp₁.2; have := hp₂.2; simp only [treeRootHeight_def]; omega
      rw [hT.mem_rootedSubtreeFinset_iff] at hz₁ hz₂
      exact hne_c (hT.eq_of_isTreeAncestor_of_height_eq hz₁ hz₂ hh_eq)
  rw [hset_eq, Finset.card_insert_of_notMem hx_not, Finset.card_biUnion hdisj_c, add_comm]

/-- Along any greedy BFS order `e` of `(T, r)`, rooted subtree sizes `|T(e i)|` are antitone. -/
theorem IsGreedyBFSOrder.antitone_card_rootedSubtreeFinset {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} {r : V} {e : Fin (Fintype.card V) ≃ V}
    (he : T.IsGreedyBFSOrder r e) :
    Antitone (fun i : Fin (Fintype.card V) ↦ (he.1.rootedSubtreeFinset r (e i)).card) := by
  classical
  have ⟨hT, he0, he_lt, he_mono, he_anti⟩ := he
  let n := Fintype.card V
  suffices ∀ (m : ℕ) (i j : Fin n), n - j.val ≤ m → i ≤ j →
      (hT.rootedSubtreeFinset r (e j)).card ≤ (hT.rootedSubtreeFinset r (e i)).card by
    intro i j hij
    exact this (n - j.val) i j le_rfl hij
  intro m
  induction m with
  | zero =>
    intro i j hj0 _
    have := j.isLt; dsimp only [n] at hj0; omega
  | succ m ih =>
    intro i j hjm hij
    rcases eq_or_lt_of_le hij with rfl | hlt_ij
    · exact le_rfl
    · by_cases hi0 : i.val = 0
      · have h0 : 0 < n := Nat.zero_lt_of_lt i.isLt
        have hi_eq : i = ⟨0, h0⟩ := Fin.ext hi0
        rw [hi_eq, he0 h0]
        have hr_univ : hT.rootedSubtreeFinset r r = Finset.univ :=
          hT.rootedSubtreeFinset_root r
        rw [hr_univ, Finset.card_univ]
        exact Finset.card_le_univ _
      · have hi_pos : 0 < i.val := Nat.pos_of_ne_zero hi0
        have hj_pos : 0 < j.val := lt_trans hi_pos (Fin.lt_def.mp hlt_ij)
        have h0 : 0 < n := Nat.zero_lt_of_lt i.isLt
        have hei_r : e i ≠ r := fun heq ↦
          Nat.ne_of_gt hi_pos (congrArg Fin.val (e.injective (heq.trans (he0 h0).symm)))
        have hej_r : e j ≠ r := fun heq ↦
          Nat.ne_of_gt hj_pos (congrArg Fin.val (e.injective (heq.trans (he0 h0).symm)))
        rw [card_rootedSubtreeFinset_eq_one_add_sum_children hT hej_r,
          card_rootedSubtreeFinset_eq_one_add_sum_children hT hei_r]
        let Ci := (T.neighborFinset (e i)).erase (hT.treeParent r (e i))
        let Cj := (T.neighborFinset (e j)).erase (hT.treeParent r (e j))
        have hCi_card : Ci.card = T.degree (e i) - 1 := by
          rw [Finset.card_erase_of_mem
            ((T.mem_neighborFinset (e i) _).mpr (hT.isTreeParent_treeParent hei_r).1.symm),
            T.card_neighborFinset_eq_degree]
        have hCj_card : Cj.card = T.degree (e j) - 1 := by
          rw [Finset.card_erase_of_mem
            ((T.mem_neighborFinset (e j) _).mpr (hT.isTreeParent_treeParent hej_r).1.symm),
            T.card_neighborFinset_eq_degree]
        have hcard_c_le : Cj.card ≤ Ci.card := by
          have hdeg_le := he_anti hij
          dsimp only at hdeg_le
          have hdeg_le' : T.degree (e j) ≤ T.degree (e i) := by convert hdeg_le
          omega
        by_cases hCj_empty : Cj = ∅
        · change 1 + ∑ c ∈ Cj, (hT.rootedSubtreeFinset r c).card ≤
            1 + ∑ c ∈ Ci, (hT.rootedSubtreeFinset r c).card
          rw [hCj_empty, Finset.sum_empty]
          omega
        · obtain ⟨c_max, hcm_mem, hcm_sup⟩ := Finset.exists_mem_eq_sup Cj
            (Finset.nonempty_iff_ne_empty.mpr hCj_empty) (fun c ↦ (hT.rootedSubtreeFinset r c).card)
          let D := (hT.rootedSubtreeFinset r c_max).card
          have hp_cm : T.IsTreeParent r (e j) c_max := by
            obtain ⟨hc_ne, hc_adj⟩ := Finset.mem_erase.mp hcm_mem
            rw [T.mem_neighborFinset (e j) c_max] at hc_adj
            rcases (hT.adj_iff_isTreeParent_or r (e j) c_max).mp hc_adj with hp | hp
            · exact hp
            · exact (hc_ne (hT.eq_treeParent_of_isTreeParent hp)).elim
          have hcm_r : c_max ≠ r := fun heq ↦ by
            have := hp_cm.2; rw [heq, dist_self] at this; omega
          have hcm_pos : 0 < (e.symm c_max).val := by
            by_contra hz
            have heq0 : e.symm c_max = ⟨0, h0⟩ := Fin.ext (Nat.eq_zero_of_le_zero (not_lt.mp hz))
            exact hcm_r (by rw [← e.apply_symm_apply c_max, heq0, he0 h0])
          have hj_lt_cm : j < e.symm c_max := by
            have hlt_p := he_lt (e.symm c_max) hcm_pos
            rw [e.apply_symm_apply, ← hT.eq_treeParent_of_isTreeParent hp_cm,
              e.symm_apply_apply] at hlt_p
            exact hlt_p
          have h1 : ∑ c ∈ Cj, (hT.rootedSubtreeFinset r c).card ≤ Cj.card * D := by
            simpa using Finset.sum_le_card_nsmul Cj (fun c ↦ (hT.rootedSubtreeFinset r c).card) D
              fun c hc ↦
                (Finset.le_sup (f := fun z ↦ (hT.rootedSubtreeFinset r z).card) hc).trans_eq
                  hcm_sup
          have h2 : Cj.card * D ≤ Ci.card * D := Nat.mul_le_mul_right D hcard_c_le
          have h3 : Ci.card * D ≤ ∑ c ∈ Ci, (hT.rootedSubtreeFinset r c).card := by
            simpa using Finset.card_nsmul_le_sum Ci (fun c ↦ (hT.rootedSubtreeFinset r c).card) D
              fun ci hci ↦ by
                have hp_ci : T.IsTreeParent r (e i) ci := by
                  obtain ⟨hc_ne, hc_adj⟩ := Finset.mem_erase.mp hci
                  rw [T.mem_neighborFinset (e i) ci] at hc_adj
                  rcases (hT.adj_iff_isTreeParent_or r (e i) ci).mp hc_adj with hp | hp
                  · exact hp
                  · exact (hc_ne (hT.eq_treeParent_of_isTreeParent hp)).elim
                have hci_lt_cm : e.symm ci ≤ e.symm c_max := by
                  by_contra hgt_c
                  have hle_par :=
                    he_mono (e.symm c_max) (e.symm ci) hcm_pos (le_of_lt (not_le.mp hgt_c))
                  rw [e.apply_symm_apply, e.apply_symm_apply,
                    ← hT.eq_treeParent_of_isTreeParent hp_cm,
                    ← hT.eq_treeParent_of_isTreeParent hp_ci,
                    e.symm_apply_apply, e.symm_apply_apply] at hle_par
                  exact not_lt_of_ge hle_par hlt_ij
                have hj_lt_val : j.val < (e.symm c_max).val := Fin.lt_def.mp hj_lt_cm
                have hres := ih (e.symm ci) (e.symm c_max)
                  (by dsimp only [n] at hjm ⊢; omega) hci_lt_cm
                rwa [e.apply_symm_apply, e.apply_symm_apply] at hres
          change 1 + ∑ c ∈ Cj, (hT.rootedSubtreeFinset r c).card ≤
            1 + ∑ c ∈ Ci, (hT.rootedSubtreeFinset r c).card
          omega

/-- Concrete `[Nontrivial]` non-vacuity witness on `Fin 4`: `starGraph (0 : Fin 4)` minimizes the
Wiener index across all trees on `Fin 4` with the same degree multiset. -/
theorem wienerIndex_starGraph_le_fin4 (T : SimpleGraph (Fin 4)) (hT : T.IsTree)
    (hdm : T.degreeMultiset = (starGraph (0 : Fin 4)).degreeMultiset) :
    (starGraph (0 : Fin 4)).wienerIndex ≤ T.wienerIndex :=
  isGreedyTree_starGraph_fin4.isUnrootedGreedyTree.wienerIndex_le hT hdm.symm

end CentroidGreedyProof

end SimpleGraph
