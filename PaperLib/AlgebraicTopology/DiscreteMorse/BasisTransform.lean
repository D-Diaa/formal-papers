module

public import PaperLib.AlgebraicTopology.DiscreteMorse.BasisReduction

/-!
# Triangular Block Reduction, Incremental Collapse, Back Substitution, and Discrete Potentials

Upper-triangularity and invertibility of the matched pivot block `matchedSubmatrix`, matched and
critical index splittings and block-triangular rank decomposition
`rank_coboundaryMatrix_reduceAlongList`, incremental greedy sequential collapses
`IsIncrementalCollapseSeq` / `incrementalCollapse`, backward-recursive back substitution
`backSubstitute` and discrete potentials `discretePotential` for complete acyclic matchings, and
concrete non-degenerate rational witnesses on the two-triangle planar simplicial complex.

## Main declarations

- `DiscreteMorse.critColFinset`, `DiscreteMorse.critRowFinset`, `DiscreteMorse.matchedSubmatrix`,
  `DiscreteMorse.nodup_map_fst_of_pairwise`, `DiscreteMorse.nodup_map_snd_of_pairwise`,
  `DiscreteMorse.matchedSubmatrix_isUpperTriangular`, `DiscreteMorse.det_matchedSubmatrix_ne_zero`,
  `DiscreteMorse.isUnit_det_matchedSubmatrix`, `DiscreteMorse.isUnit_matchedSubmatrix`,
  `DiscreteMorse.matchedSubmatrixInvertible`, `DiscreteMorse.matchedSubmatrix_reduceAlongList`.
- `DiscreteMorse.colSplitEquiv`, `DiscreteMorse.rowSplitEquiv`,
  `DiscreteMorse.upperRightSubmatrix`, `DiscreteMorse.criticalSubmatrix`,
  `DiscreteMorse.coboundaryMatrix_reduceAlongList_submatrix`,
  `DiscreteMorse.coboundaryMatrix_reduceAlongList_eq_reindex`,
  `DiscreteMorse.rank_coboundaryMatrix_reduceAlongList`.
- `DiscreteMorse.IsRawIncrementalSeq`, `DiscreteMorse.IsIncrementalCollapseSeq`,
  `DiscreteMorse.incrementalCollapse`, `DiscreteMorse.span_incrementalCollapse_eq`,
  `DiscreteMorse.pairwise_not_framePrec_incrementalCollapse`,
  `DiscreteMorse.matchedSubmatrix_incrementalCollapse_isUpperTriangular`,
  `DiscreteMorse.isUnit_matchedSubmatrix_incrementalCollapse`,
  `DiscreteMorse.frameIncidence_incrementalCollapse_eq_zero`.
- `DiscreteMorse.backSubstitute`, `DiscreteMorse.backSubstitute_eq`,
  `DiscreteMorse.matchedSubmatrix_mulVec_backSubstitute`,
  `DiscreteMorse.backSubstitute_eq_inv_mulVec`,
  `DiscreteMorse.eq_inv_mulVec_iff_forall_backSubstitute`,
  `DiscreteMorse.extendFromMatched`, `DiscreteMorse.sum_Ioi_eq_sum_boundarySet_sdiff`,
  `DiscreteMorse.discretePotential`,
  `DiscreteMorse.mem_range_coboundaryMatrix_iff_mulVec_discretePotential`,
  `DiscreteMorse.mulVec_discretePotential_of_mem_range`, `DiscreteMorse.discretePotential_unique`.
- `DiscreteMorse.twoTriangleComplex`, `DiscreteMorse.twoTriangleFrame`,
  `DiscreteMorse.twoTriangleInternalCollapse`, `DiscreteMorse.twoTriangleCompleteList`,
  `DiscreteMorse.twoTriangle_backSubstitute_complete_potential`.
-/

@[expose] public section

namespace DiscreteMorse

open scoped Matrix

/-! ### 1. Matched upper-triangular submatrix and block rank decomposition -/

section BlockReduction

variable {F : Type*} [Field F] {C : PairedChainComplex F}

/-- Critical column finset `B.idx k \ D_k(L)`. -/
noncomputable def critColFinset (B : GradedFrame C) (k : ℕ)
    (L : List (B.idx k × B.idx (k + 1))) : Finset (B.idx k) :=
  @Finset.filter (B.idx k) (fun σ ↦ σ ∉ listDownSet L) (Classical.decPred _) Finset.univ

@[simp, grind =] theorem mem_critColFinset_iff {B : GradedFrame C} {k : ℕ}
    {L : List (B.idx k × B.idx (k + 1))} {σ : B.idx k} :
    σ ∈ critColFinset B k L ↔ σ ∉ listDownSet L := by
  simp [critColFinset, @Finset.mem_filter _ _ (Classical.decPred _)]

/-- Critical row finset `B.idx (k + 1) \ U_{k+1}(L)`. -/
noncomputable def critRowFinset (B : GradedFrame C) (k : ℕ)
    (L : List (B.idx k × B.idx (k + 1))) : Finset (B.idx (k + 1)) :=
  @Finset.filter (B.idx (k + 1)) (fun τ ↦ τ ∉ listUpSet L) (Classical.decPred _) Finset.univ

@[simp, grind =] theorem mem_critRowFinset_iff {B : GradedFrame C} {k : ℕ}
    {L : List (B.idx k × B.idx (k + 1))} {τ : B.idx (k + 1)} :
    τ ∈ critRowFinset B k L ↔ τ ∉ listUpSet L := by
  simp [critRowFinset, @Finset.mem_filter _ _ (Classical.decPred _)]

/-- Matched `L.length × L.length` submatrix `𝔻_k(B)|_{U_{k+1} × D_k}` ordered by `L`. -/
def matchedSubmatrix (B : GradedFrame C) (k : ℕ) (L : List (B.idx k × B.idx (k + 1))) :
    Matrix (Fin L.length) (Fin L.length) F :=
  Matrix.of fun r c ↦ frameIncidence B k L[c].1 L[r].2

@[simp, grind =] theorem matchedSubmatrix_apply (B : GradedFrame C) (k : ℕ)
    (L : List (B.idx k × B.idx (k + 1))) (r c : Fin L.length) :
    matchedSubmatrix B k L r c = frameIncidence B k L[c].1 L[r].2 := by rfl

/-- The matched pivot submatrix `𝔻_k|_{U_{k+1} × D_k}` is unchanged by `reduceAlongList`. -/
@[simp] theorem matchedSubmatrix_reduceAlongList (B : GradedFrame C) (k : ℕ)
    (L : List (B.idx k × B.idx (k + 1))) (hinc : ∀ p ∈ L, frameIncidence B k p.1 p.2 ≠ 0) :
    matchedSubmatrix (reduceAlongList B k L hinc) k L = matchedSubmatrix B k L := by
  ext r c
  exact frameIncidence_reduceAlongList_of_mem B k L hinc L[c].1 ⟨L[r], List.getElem_mem r.isLt, rfl⟩

/-- Duplicate-free first coordinates from topological ordering. -/
theorem nodup_map_fst_of_pairwise {B : GradedFrame C} {k : ℕ}
    {L : List (B.idx k × B.idx (k + 1))} (hinc : ∀ p ∈ L, frameIncidence B k p.1 p.2 ≠ 0)
    (hpw : L.Pairwise (fun p q ↦ ¬ framePrec B k p.1 q.2)) : (L.map Prod.fst).Nodup := by
  rw [List.nodup_iff_getElem?_ne_getElem?]
  intro i j hij hjlen heq
  have hilen : i < L.length := by simp at hjlen; omega
  have hjlen' : j < L.length := by simpa using hjlen
  simp only [List.getElem?_eq_getElem (by simpa : i < (L.map Prod.fst).length),
    List.getElem?_eq_getElem hjlen, Option.some.injEq, List.getElem_map] at heq
  have hnot := List.pairwise_iff_getElem.mp hpw i j hilen hjlen' hij
  rw [framePrec_iff, heq] at hnot
  exact hnot (hinc L[j] (List.getElem_mem hjlen'))

/-- Duplicate-free second coordinates from topological ordering. -/
theorem nodup_map_snd_of_pairwise {B : GradedFrame C} {k : ℕ}
    {L : List (B.idx k × B.idx (k + 1))} (hinc : ∀ p ∈ L, frameIncidence B k p.1 p.2 ≠ 0)
    (hpw : L.Pairwise (fun p q ↦ ¬ framePrec B k p.1 q.2)) : (L.map Prod.snd).Nodup := by
  rw [List.nodup_iff_getElem?_ne_getElem?]
  intro i j hij hjlen heq
  have hilen : i < L.length := by simp at hjlen; omega
  have hjlen' : j < L.length := by simpa using hjlen
  simp only [List.getElem?_eq_getElem (by simpa : i < (L.map Prod.snd).length),
    List.getElem?_eq_getElem hjlen, Option.some.injEq, List.getElem_map] at heq
  have hnot := List.pairwise_iff_getElem.mp hpw i j hilen hjlen' hij
  rw [framePrec_iff, ← heq] at hnot
  exact hnot (hinc L[i] (List.getElem_mem hilen))

/-- In the topological order `Fin L.length`, `matchedSubmatrix B k L` is upper triangular. -/
theorem matchedSubmatrix_isUpperTriangular {B : GradedFrame C} {k : ℕ}
    {L : List (B.idx k × B.idx (k + 1))}
    (hpw : L.Pairwise (fun p q ↦ ¬ framePrec B k p.1 q.2)) :
    (matchedSubmatrix B k L).IsUpperTriangular := fun r c hcr ↦ by
  simpa [matchedSubmatrix_apply, framePrec_iff] using
    List.pairwise_iff_getElem.mp hpw c.1 r.1 c.isLt r.isLt hcr

/-- Every diagonal entry of `matchedSubmatrix B k L` is nonzero. -/
theorem matchedSubmatrix_diag_ne_zero {B : GradedFrame C} {k : ℕ}
    {L : List (B.idx k × B.idx (k + 1))} (hinc : ∀ p ∈ L, frameIncidence B k p.1 p.2 ≠ 0)
    (i : Fin L.length) : matchedSubmatrix B k L i i ≠ 0 := hinc L[i] (List.getElem_mem i.isLt)

/-- For a topologically ordered list `L` of incident pairs, `(matchedSubmatrix B k L).det ≠ 0`. -/
theorem det_matchedSubmatrix_ne_zero {B : GradedFrame C} {k : ℕ}
    {L : List (B.idx k × B.idx (k + 1))} (hinc : ∀ p ∈ L, frameIncidence B k p.1 p.2 ≠ 0)
    (hpw : L.Pairwise (fun p q ↦ ¬ framePrec B k p.1 q.2)) :
    (matchedSubmatrix B k L).det ≠ 0 := by
  rw [Matrix.det_of_isUpperTriangular (matchedSubmatrix_isUpperTriangular hpw)]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ matchedSubmatrix_diag_ne_zero hinc i

/-- For a topologically ordered list `L`, `IsUnit (matchedSubmatrix B k L).det`. -/
theorem isUnit_det_matchedSubmatrix {B : GradedFrame C} {k : ℕ}
    {L : List (B.idx k × B.idx (k + 1))} (hinc : ∀ p ∈ L, frameIncidence B k p.1 p.2 ≠ 0)
    (hpw : L.Pairwise (fun p q ↦ ¬ framePrec B k p.1 q.2)) :
    IsUnit (matchedSubmatrix B k L).det := (det_matchedSubmatrix_ne_zero hinc hpw).isUnit

/-- For a topologically ordered list `L` of incident pairs, `IsUnit (matchedSubmatrix B k L)`. -/
theorem isUnit_matchedSubmatrix {B : GradedFrame C} {k : ℕ}
    {L : List (B.idx k × B.idx (k + 1))} (hinc : ∀ p ∈ L, frameIncidence B k p.1 p.2 ≠ 0)
    (hpw : L.Pairwise (fun p q ↦ ¬ framePrec B k p.1 q.2)) :
    IsUnit (matchedSubmatrix B k L) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_det_matchedSubmatrix hinc hpw)

/-- Bundled `Invertible` witness on `matchedSubmatrix B k L`. -/
@[instance_reducible] noncomputable def matchedSubmatrixInvertible {B : GradedFrame C} {k : ℕ}
    {L : List (B.idx k × B.idx (k + 1))} (hinc : ∀ p ∈ L, frameIncidence B k p.1 p.2 ≠ 0)
    (hpw : L.Pairwise (fun p q ↦ ¬ framePrec B k p.1 q.2)) :
    Invertible (matchedSubmatrix B k L) :=
  Matrix.invertibleOfIsUnitDet _ (isUnit_det_matchedSubmatrix hinc hpw)

/-- Index-splitting equivalence `Fin n ⊕ S ≃ α` for an injective embedding `f : Fin n → α` and
its complement `S`. -/
noncomputable def splitRangeEquiv {α : Type*} {n : ℕ} (f : Fin n → α)
    (hf : Function.Injective f) (S : Finset α) (hS : ∀ x, x ∈ S ↔ x ∉ Set.range f) :
    Fin n ⊕ S ≃ α where
  toFun := Sum.elim f Subtype.val
  invFun a :=
    @dite _ (a ∈ Set.range f) (Classical.propDecidable _)
      (fun ha ↦ Sum.inl (Classical.choose ha)) (fun ha ↦ Sum.inr ⟨a, (hS a).mpr ha⟩)
  left_inv x := by
    rcases x with i | y
    · have hi : f i ∈ Set.range f := ⟨i, rfl⟩
      dsimp only [Sum.elim_inl]
      by_cases h : f i ∈ Set.range f
      · rw [dite_eq_left_of_eq_true (eq_true h)]
        exact congrArg Sum.inl (hf (Classical.choose_spec h))
      · exact absurd hi h
    · have hy : y.1 ∉ Set.range f := (hS y.1).mp y.2
      dsimp only [Sum.elim_inr]
      by_cases h : y.1 ∈ Set.range f
      · exact absurd h hy
      · rw [dite_eq_right_of_eq_false (eq_false h)]
  right_inv a := by
    dsimp only
    by_cases ha : a ∈ Set.range f
    · rw [dite_eq_left_of_eq_true (eq_true ha)]; exact Classical.choose_spec ha
    · rw [dite_eq_right_of_eq_false (eq_false ha)]; rfl

/-- Equivalence `Fin L.length ⊕ C_k(L) ≃ B.idx k` splitting columns into matched and critical
sets. -/
noncomputable def colSplitEquiv (B : GradedFrame C) (k : ℕ)
    (L : List (B.idx k × B.idx (k + 1))) (hfst : (L.map Prod.fst).Nodup) :
    Fin L.length ⊕ critColFinset B k L ≃ B.idx k :=
  splitRangeEquiv (fun c : Fin L.length ↦ L[c].1)
    (fun i j hij ↦ Fin.ext <|
      (@List.Nodup.getElem_inj_iff _ (L.map Prod.fst) hfst i.1 (by simp) j.1 (by simp)).mp
        (by simpa using hij))
    (critColFinset B k L)
    (fun σ ↦ by
      rw [mem_critColFinset_iff, mem_listDownSet_iff, Set.mem_range]
      exact not_congr ⟨fun ⟨p, hp, hσ⟩ ↦
        let ⟨c, hc, hpc⟩ := List.getElem_of_mem hp; ⟨⟨c, hc⟩, hpc ▸ hσ⟩,
        fun ⟨c, hσ⟩ ↦ ⟨L[c], List.getElem_mem c.isLt, hσ⟩⟩)

@[simp] theorem colSplitEquiv_inl (B : GradedFrame C) (k : ℕ)
    (L : List (B.idx k × B.idx (k + 1))) (hfst : (L.map Prod.fst).Nodup) (c : Fin L.length) :
    colSplitEquiv B k L hfst (Sum.inl c) = L[c].1 := by rfl

@[simp] theorem colSplitEquiv_inr (B : GradedFrame C) (k : ℕ)
    (L : List (B.idx k × B.idx (k + 1))) (hfst : (L.map Prod.fst).Nodup)
    (j : critColFinset B k L) : colSplitEquiv B k L hfst (Sum.inr j) = j.1 := by rfl

/-- Equivalence `Fin L.length ⊕ C_{k+1}(L) ≃ B.idx (k + 1)` splitting rows into matched and
critical sets. -/
noncomputable def rowSplitEquiv (B : GradedFrame C) (k : ℕ)
    (L : List (B.idx k × B.idx (k + 1))) (hsnd : (L.map Prod.snd).Nodup) :
    Fin L.length ⊕ critRowFinset B k L ≃ B.idx (k + 1) :=
  splitRangeEquiv (fun r : Fin L.length ↦ L[r].2)
    (fun i j hij ↦ Fin.ext <|
      (@List.Nodup.getElem_inj_iff _ (L.map Prod.snd) hsnd i.1 (by simp) j.1 (by simp)).mp
        (by simpa using hij))
    (critRowFinset B k L)
    (fun τ ↦ by
      rw [mem_critRowFinset_iff, mem_listUpSet_iff, Set.mem_range]
      exact not_congr ⟨fun ⟨p, hp, hτ⟩ ↦
        let ⟨r, hr, hpr⟩ := List.getElem_of_mem hp; ⟨⟨r, hr⟩, hpr ▸ hτ⟩,
        fun ⟨r, hτ⟩ ↦ ⟨L[r], List.getElem_mem r.isLt, hτ⟩⟩)

@[simp] theorem rowSplitEquiv_inl (B : GradedFrame C) (k : ℕ)
    (L : List (B.idx k × B.idx (k + 1))) (hsnd : (L.map Prod.snd).Nodup) (r : Fin L.length) :
    rowSplitEquiv B k L hsnd (Sum.inl r) = L[r].2 := by rfl

@[simp] theorem rowSplitEquiv_inr (B : GradedFrame C) (k : ℕ)
    (L : List (B.idx k × B.idx (k + 1))) (hsnd : (L.map Prod.snd).Nodup)
    (i : critRowFinset B k L) : rowSplitEquiv B k L hsnd (Sum.inr i) = i.1 := by rfl

/-- Upper-right coupling block `𝔻_k(B')|_{U_{k+1} × C_k}` of `B'` relative to `L`. -/
noncomputable def upperRightSubmatrix {B : GradedFrame C} (B' : GradedFrame C)
    (hidx : B'.idx = B.idx) (k : ℕ) (L : List (B.idx k × B.idx (k + 1))) :
    Matrix (Fin L.length) (critColFinset B k L) F :=
  Matrix.of fun r c ↦ coboundaryMatrix B' k (hidx ▸ L[r].2) (hidx ▸ c.1)

/-- Critical residual block `𝔻_k(B')|_{C_{k+1} × C_k}` of `B'` relative to `L`. -/
noncomputable def criticalSubmatrix {B : GradedFrame C} (B' : GradedFrame C)
    (hidx : B'.idx = B.idx) (k : ℕ) (L : List (B.idx k × B.idx (k + 1))) :
    Matrix (critRowFinset B k L) (critColFinset B k L) F :=
  Matrix.of fun r c ↦ coboundaryMatrix B' k (hidx ▸ r.1) (hidx ▸ c.1)

@[simp] theorem criticalSubmatrix_apply (B : GradedFrame C) (k : ℕ)
    (L : List (B.idx k × B.idx (k + 1))) (hinc : ∀ p ∈ L, frameIncidence B k p.1 p.2 ≠ 0)
    (r : critRowFinset B k L) (c : critColFinset B k L) :
    criticalSubmatrix (reduceAlongList B k L hinc) (reduceAlongList_idx B k L hinc) k L r c =
      coboundaryMatrix (reduceAlongList B k L hinc) k r.1 c.1 := by rfl

/-- Block-triangular decomposition of `coboundaryMatrix (reduceAlongList B k L hinc) k`. -/
theorem coboundaryMatrix_reduceAlongList_submatrix {B : GradedFrame C} {k : ℕ}
    {L : List (B.idx k × B.idx (k + 1))} (hinc : ∀ p ∈ L, frameIncidence B k p.1 p.2 ≠ 0)
    (hpw : L.Pairwise (fun p q ↦ ¬ framePrec B k p.1 q.2)) :
    let B' := reduceAlongList B k L hinc
    (coboundaryMatrix B' k).submatrix
        (rowSplitEquiv B k L (nodup_map_snd_of_pairwise hinc hpw))
        (colSplitEquiv B k L (nodup_map_fst_of_pairwise hinc hpw)) =
      Matrix.fromBlocks (matchedSubmatrix B k L)
        (upperRightSubmatrix B' (reduceAlongList_idx B k L hinc) k L)
        0 (criticalSubmatrix B' (reduceAlongList_idx B k L hinc) k L) := by
  intro B'
  ext (r | r) (c | c)
  · simp only [Matrix.fromBlocks_apply₁₁, matchedSubmatrix_apply]
    change frameIncidence B' k L[c].1 L[r].2 = frameIncidence B k L[c].1 L[r].2
    exact frameIncidence_reduceAlongList_of_mem B k L hinc L[c].1
      ⟨L[r], List.getElem_mem r.isLt, rfl⟩
  · rfl
  · simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
    change frameIncidence B' k L[c].1 r.1 = 0
    exact frameIncidence_reduceAlongList_eq_zero_of_notMem hinc hpw (List.getElem_mem c.isLt)
      (mem_critRowFinset_iff.mp r.2)
  · rfl

/-- Reindexed `Matrix.fromBlocks` form of `coboundaryMatrix (reduceAlongList B k L hinc) k`. -/
theorem coboundaryMatrix_reduceAlongList_eq_reindex {B : GradedFrame C} {k : ℕ}
    {L : List (B.idx k × B.idx (k + 1))} (hinc : ∀ p ∈ L, frameIncidence B k p.1 p.2 ≠ 0)
    (hpw : L.Pairwise (fun p q ↦ ¬ framePrec B k p.1 q.2)) :
    let B' := reduceAlongList B k L hinc
    coboundaryMatrix B' k =
      (Matrix.fromBlocks (matchedSubmatrix B k L)
        (upperRightSubmatrix B' (reduceAlongList_idx B k L hinc) k L)
        0 (criticalSubmatrix B' (reduceAlongList_idx B k L hinc) k L)).reindex
        (rowSplitEquiv B k L (nodup_map_snd_of_pairwise hinc hpw))
        (colSplitEquiv B k L (nodup_map_fst_of_pairwise hinc hpw)) := by
  intro B'
  rw [← coboundaryMatrix_reduceAlongList_submatrix hinc hpw]
  ext i j
  change coboundaryMatrix B' k i j =
    (coboundaryMatrix B' k)
      ((rowSplitEquiv B k L (nodup_map_snd_of_pairwise hinc hpw))
        ((rowSplitEquiv B k L (nodup_map_snd_of_pairwise hinc hpw)).symm i))
      ((colSplitEquiv B k L (nodup_map_fst_of_pairwise hinc hpw))
        ((colSplitEquiv B k L (nodup_map_fst_of_pairwise hinc hpw)).symm j))
  exact congrArg₂ (coboundaryMatrix B' k)
    ((rowSplitEquiv B k L (nodup_map_snd_of_pairwise hinc hpw)).apply_symm_apply i).symm
    ((colSplitEquiv B k L (nodup_map_fst_of_pairwise hinc hpw)).apply_symm_apply j).symm

private lemma rank_fromBlocks_one_zero {m₁ m₂ n₂ : Type*} [Fintype m₁] [Fintype n₂]
    [DecidableEq m₁] (R : Matrix m₂ n₂ F) :
    (Matrix.fromBlocks (1 : Matrix m₁ m₁ F) (0 : Matrix m₁ n₂ F) 0 R).rank =
      Fintype.card m₁ + R.rank := by
  let M := Matrix.fromBlocks (1 : Matrix m₁ m₁ F) (0 : Matrix m₁ n₂ F) 0 R
  let e : LinearMap.range M.mulVecLin ≃ₗ[F] (m₁ → F) × LinearMap.range R.mulVecLin :=
    { toFun := fun y ↦ (fun i ↦ y.1 (Sum.inl i), ⟨fun i ↦ y.1 (Sum.inr i), by
        rcases y.2 with ⟨x, hx⟩
        refine ⟨fun j ↦ x (Sum.inr j), funext fun i ↦ ?_⟩
        have hxi := congrFun hx (Sum.inr i)
        have hsplit : x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) := by ext (a | b) <;> rfl
        rw [hsplit] at hxi
        simpa [M, Matrix.fromBlocks_mulVec, Function.comp_def] using hxi⟩)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun p ↦ ⟨Sum.elim p.1 p.2.1, by
        rcases p.2.2 with ⟨x₂, hx₂⟩
        refine ⟨Sum.elim p.1 x₂, ?_⟩
        have hx₂' : R *ᵥ x₂ = p.2.1 := hx₂
        change M *ᵥ Sum.elim p.1 x₂ = Sum.elim p.1 p.2.1
        ext (i₁ | i₂)
        · simp [M, Matrix.fromBlocks_mulVec]
        · simp [M, Matrix.fromBlocks_mulVec, hx₂']⟩
      left_inv := fun y ↦ Subtype.ext <| by ext (a | b) <;> rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
  rw [Matrix.rank, e.finrank_eq, Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
    Matrix.rank]

private lemma rank_fromBlocks_zero₂₁_of_isUnit_det {m₁ m₂ n₂ : Type*} [Fintype m₁] [Finite m₂]
    [Fintype n₂] [DecidableEq m₁] (U : Matrix m₁ m₁ F) (Bmat : Matrix m₁ n₂ F)
    (R : Matrix m₂ n₂ F) (hU : IsUnit U.det) :
    (Matrix.fromBlocks U Bmat 0 R).rank = Fintype.card m₁ + R.rank := by
  classical
  let _ : Fintype m₂ := Fintype.ofFinite m₂
  let S_col : Matrix (m₁ ⊕ n₂) (m₁ ⊕ n₂) F := Matrix.fromBlocks 1 (-(U⁻¹ * Bmat)) 0 1
  have hS_col_det : IsUnit S_col.det := by simp [S_col, Matrix.det_fromBlocks_zero₂₁]
  let S_row : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) F := Matrix.fromBlocks U⁻¹ 0 0 1
  have hS_row_det : IsUnit S_row.det := by
    simpa [S_row, Matrix.det_fromBlocks_zero₂₁, Matrix.det_nonsing_inv] using hU.ringInverse
  have hmul₁ : Matrix.fromBlocks U Bmat 0 R * S_col = Matrix.fromBlocks U 0 0 R := by
    simp only [S_col, Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.mul_zero, add_zero,
      Matrix.mul_neg]
    congr 1
    · rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv U hU, Matrix.one_mul, neg_add_cancel]
    · simp
  have hmul₂ : S_row * Matrix.fromBlocks U 0 0 R =
      Matrix.fromBlocks (1 : Matrix m₁ m₁ F) 0 0 R := by
    simp [S_row, Matrix.fromBlocks_multiply, Matrix.nonsing_inv_mul U hU]
  rw [← Matrix.rank_mul_eq_left_of_isUnit_det S_col _ hS_col_det, hmul₁,
    ← Matrix.rank_mul_eq_right_of_isUnit_det S_row _ hS_row_det, hmul₂,
    rank_fromBlocks_one_zero R]

/-- Rank decomposition theorem (`\label{thm:dm-block-reduction}(2)`): for
`B' = reduceAlongList B k L hinc`,
`(coboundaryMatrix B' k).rank = L.length + (criticalSubmatrix B' ... k L).rank`. -/
theorem rank_coboundaryMatrix_reduceAlongList {B : GradedFrame C} {k : ℕ}
    {L : List (B.idx k × B.idx (k + 1))} (hinc : ∀ p ∈ L, frameIncidence B k p.1 p.2 ≠ 0)
    (hpw : L.Pairwise (fun p q ↦ ¬ framePrec B k p.1 q.2)) :
    (coboundaryMatrix (reduceAlongList B k L hinc) k).rank =
      L.length +
        (criticalSubmatrix (reduceAlongList B k L hinc)
          (reduceAlongList_idx B k L hinc) k L).rank := by
  have hre := coboundaryMatrix_reduceAlongList_eq_reindex hinc hpw
  change (coboundaryMatrix (reduceAlongList B k L hinc) k).rank = _
  rw [hre]
  change (Matrix.reindex (rowSplitEquiv B k L (nodup_map_snd_of_pairwise hinc hpw))
    (colSplitEquiv B k L (nodup_map_fst_of_pairwise hinc hpw)) _).rank = _
  rw [Matrix.rank_reindex,
    rank_fromBlocks_zero₂₁_of_isUnit_det _ _ _ (isUnit_det_matchedSubmatrix hinc hpw),
    Fintype.card_fin]

end BlockReduction

/-! ### 2. Incremental sequential collapses -/

section IncrementalCollapse

variable {F : Type*} [Field F] {C : PairedChainComplex F}

/-- Raw incremental collapse sequence `rawIncremental` along `steps` starting from preserved
set `P₀`. -/
noncomputable def rawIncremental {idx : ℕ → Type*} (elem : ∀ m, idx m → C.space m)
    (k : ℕ) (P₀ : Set (idx (k + 1))) :
    List (idx k × idx (k + 1)) → ∀ m, idx m → C.space m
  | [] => elem
  | p :: rest => rawIncremental (rawShear elem k p.1 p.2 (insert p.2 P₀)) k (insert p.2 P₀) rest

theorem rawIncremental_linearIndependent {idx : ℕ → Type*} [∀ m, Finite (idx m)]
    {elem : ∀ m, idx m → C.space m} (hli : ∀ m, LinearIndependent F (elem m))
    (k : ℕ) (P₀ : Set (idx (k + 1))) :
    ∀ (steps : List (idx k × idx (k + 1))) (m : ℕ),
      LinearIndependent F (rawIncremental elem k P₀ steps m)
  | [], m => hli m
  | p :: rest, m => rawIncremental_linearIndependent
      (rawShear_linearIndependent hli k p.1 p.2 (insert p.2 P₀) (Set.mem_insert _ _))
      k (insert p.2 P₀) rest m

theorem rawIncremental_span_eq {idx : ℕ → Type*} (elem : ∀ m, idx m → C.space m)
    (k : ℕ) (P₀ : Set (idx (k + 1))) :
    ∀ (steps : List (idx k × idx (k + 1))) (m : ℕ),
      Submodule.span F (Set.range (rawIncremental elem k P₀ steps m)) =
        Submodule.span F (Set.range (elem m))
  | [], _ => rfl
  | p :: rest, m => by
    rw [rawIncremental, rawIncremental_span_eq _ k (insert p.2 P₀) rest m,
      rawShear_span_eq elem k p.1 p.2 (insert p.2 P₀) (Set.mem_insert _ _) m]

theorem rawIncremental_of_ne {idx : ℕ → Type*} (elem : ∀ m, idx m → C.space m)
    (k : ℕ) (P₀ : Set (idx (k + 1))) :
    ∀ (steps : List (idx k × idx (k + 1))) {m : ℕ}, m ≠ k + 1 →
      rawIncremental elem k P₀ steps m = elem m
  | [], _, _ => rfl
  | p :: rest, _, hm => by
    rw [rawIncremental, rawIncremental_of_ne _ k (insert p.2 P₀) rest hm,
      rawShear_of_ne elem k p.1 p.2 (insert p.2 P₀) hm]

theorem rawIncremental_succ_of_mem {idx : ℕ → Type*} (elem : ∀ m, idx m → C.space m)
    (k : ℕ) (P₀ : Set (idx (k + 1))) :
    ∀ (steps : List (idx k × idx (k + 1))) {i : idx (k + 1)}, i ∈ P₀ →
      rawIncremental elem k P₀ steps (k + 1) i = elem (k + 1) i
  | [], _, _ => rfl
  | p :: rest, i, hi => by
    have hi' : i ∈ insert p.2 P₀ := Set.mem_insert_of_mem p.2 hi
    rw [rawIncremental, rawIncremental_succ_of_mem _ k (insert p.2 P₀) rest hi', rawShear_succ]
    exact ite_eq_left hi'

/-- Validity predicate for an incremental sequential collapse on a raw frame family `elem` starting
with preserved set `P₀`. -/
def IsRawIncrementalSeq {idx : ℕ → Type*} (elem : ∀ m, idx m → C.space m) (k : ℕ)
    (P₀ : Set (idx (k + 1))) : List (idx k × idx (k + 1)) → Prop
  | [] => True
  | p :: rest =>
    p.2 ∉ P₀ ∧ C.pairing k (elem k p.1) (C.d k (elem (k + 1) p.2)) ≠ 0 ∧
      IsRawIncrementalSeq (rawShear elem k p.1 p.2 (insert p.2 P₀)) k (insert p.2 P₀) rest

/-- Step-by-step validity predicate for an incremental sequential collapse `steps` on `B`. -/
def IsIncrementalCollapseSeq (B : GradedFrame C) (k : ℕ)
    (steps : List (B.idx k × B.idx (k + 1))) : Prop :=
  IsRawIncrementalSeq B.elem k ∅ steps

theorem isIncrementalCollapseSeq_def (B : GradedFrame C) (k : ℕ)
    (steps : List (B.idx k × B.idx (k + 1))) :
    IsIncrementalCollapseSeq B k steps ↔ IsRawIncrementalSeq B.elem k ∅ steps := by rfl

@[simp] theorem isIncrementalCollapseSeq_nil (B : GradedFrame C) (k : ℕ) :
    IsIncrementalCollapseSeq B k [] := trivial

/-- Incremental sequential collapse `B^{(n)}` along `steps` holding `P_m = {τ_1, ..., τ_m}` fixed
at step `m`. -/
noncomputable def incrementalCollapse (B : GradedFrame C) (k : ℕ)
    (steps : List (B.idx k × B.idx (k + 1)))
    (hsteps : IsIncrementalCollapseSeq B k steps) : GradedFrame C where
  idx := B.idx
  fintypeIdx := B.fintypeIdx
  elem :=
    let _ := hsteps
    rawIncremental B.elem k ∅ steps
  linearIndependent := rawIncremental_linearIndependent B.linearIndependent k ∅ steps

@[simp] theorem incrementalCollapse_idx (B : GradedFrame C) (k : ℕ)
    (steps : List (B.idx k × B.idx (k + 1))) (hsteps : IsIncrementalCollapseSeq B k steps) :
    (incrementalCollapse B k steps hsteps).idx = B.idx := by rfl

/-- `incrementalCollapse` preserves the `F`-linear span of `B.elem m` in every degree `m`. -/
theorem span_incrementalCollapse_eq (B : GradedFrame C) (k : ℕ)
    (steps : List (B.idx k × B.idx (k + 1))) (hsteps : IsIncrementalCollapseSeq B k steps)
    (m : ℕ) :
    Submodule.span F (Set.range ((incrementalCollapse B k steps hsteps).elem m)) =
      Submodule.span F (Set.range (B.elem m)) :=
  rawIncremental_span_eq B.elem k ∅ steps m

private lemma snd_notMem_of_isRawIncremental {idx : ℕ → Type*} {elem : ∀ m, idx m → C.space m}
    {k : ℕ} {P₀ : Set (idx (k + 1))} {steps : List (idx k × idx (k + 1))}
    (h : IsRawIncrementalSeq elem k P₀ steps) : ∀ q ∈ steps, q.2 ∉ P₀ := by
  induction steps generalizing elem P₀ with
  | nil => intro _ hq; exact False.elim (List.not_mem_nil hq)
  | cons p rest ih =>
    rcases h with ⟨hpP₀, _, hrest⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq_rest
    · exact hpP₀
    · exact fun hqP₀ ↦ ih hrest q hq_rest (Set.mem_insert_of_mem p.2 hqP₀)

private lemma rawShear_incidence_of_mem {idx : ℕ → Type*} (elem : ∀ m, idx m → C.space m)
    (k : ℕ) (σ : idx k) (τ : idx (k + 1)) (P : Set (idx (k + 1))) (σ' : idx k)
    {i : idx (k + 1)} (hi : i ∈ P) :
    C.pairing k (rawShear elem k σ τ P k σ') (C.d k (rawShear elem k σ τ P (k + 1) i)) =
      C.pairing k (elem k σ') (C.d k (elem (k + 1) i)) := by
  rw [rawShear_of_ne _ _ _ _ _ (Nat.ne_of_lt (Nat.lt_succ_self k)), rawShear_succ, ite_eq_left hi]

private lemma rawShear_incidence_of_notMem {idx : ℕ → Type*} (elem : ∀ m, idx m → C.space m)
    (k : ℕ) (σ : idx k) (τ : idx (k + 1)) (P : Set (idx (k + 1))) (σ' : idx k)
    {i : idx (k + 1)} (hi : i ∉ P) :
    C.pairing k (rawShear elem k σ τ P k σ') (C.d k (rawShear elem k σ τ P (k + 1) i)) =
      C.pairing k (elem k σ') (C.d k (elem (k + 1) i)) -
        (C.pairing k (elem k σ) (C.d k (elem (k + 1) i)) /
          C.pairing k (elem k σ) (C.d k (elem (k + 1) τ))) *
          C.pairing k (elem k σ') (C.d k (elem (k + 1) τ)) := by
  rw [rawShear_of_ne _ _ _ _ _ (Nat.ne_of_lt (Nat.lt_succ_self k)), rawShear_succ, ite_eq_right hi]
  simp [smul_eq_mul]

private lemma rawIncremental_zero_invariant {idx : ℕ → Type*} {elem : ∀ m, idx m → C.space m}
    {k : ℕ} {P₀ Q : Set (idx (k + 1))} {steps : List (idx k × idx (k + 1))}
    (h : IsRawIncrementalSeq elem k P₀ steps) (hQP : Q ⊆ P₀) {σ : idx k}
    (hzero : ∀ ρ : idx (k + 1), ρ ∉ Q → C.pairing k (elem k σ) (C.d k (elem (k + 1) ρ)) = 0) :
    ∀ ρ : idx (k + 1), ρ ∉ Q →
      C.pairing k (rawIncremental elem k P₀ steps k σ)
        (C.d k (rawIncremental elem k P₀ steps (k + 1) ρ)) = 0 := by
  induction steps generalizing elem P₀ with
  | nil => exact hzero
  | cons p rest ih =>
    rcases h with ⟨hpP₀, _, hrest⟩
    have hpQ : p.2 ∉ Q := fun hp ↦ hpP₀ (hQP hp)
    have hzero₁ : ∀ ρ : idx (k + 1), ρ ∉ Q →
        C.pairing k (rawShear elem k p.1 p.2 (insert p.2 P₀) k σ)
          (C.d k (rawShear elem k p.1 p.2 (insert p.2 P₀) (k + 1) ρ)) = 0 := fun ρ hρQ ↦ by
      by_cases hρP : ρ ∈ insert p.2 P₀
      · rw [rawShear_incidence_of_mem elem k p.1 p.2 (insert p.2 P₀) σ hρP]; exact hzero ρ hρQ
      · rw [rawShear_incidence_of_notMem elem k p.1 p.2 (insert p.2 P₀) σ hρP,
          hzero ρ hρQ, hzero p.2 hpQ, mul_zero, sub_zero]
    exact ih hrest (hQP.trans (Set.subset_insert p.2 P₀)) hzero₁

private lemma incrementalAux_properties {idx : ℕ → Type*} {elem : ∀ m, idx m → C.space m}
    {k : ℕ} {P₀ : Set (idx (k + 1))} {steps : List (idx k × idx (k + 1))}
    (h : IsRawIncrementalSeq elem k P₀ steps) :
    let e_fin := rawIncremental elem k P₀ steps
    steps.Pairwise (fun p q ↦ C.pairing k (e_fin k p.1) (C.d k (e_fin (k + 1) q.2)) = 0) ∧
      (∀ p ∈ steps, C.pairing k (e_fin k p.1) (C.d k (e_fin (k + 1) p.2)) ≠ 0) ∧
      (∀ p ∈ steps, ∀ ρ : idx (k + 1), ρ ∉ P₀ ∪ listUpSet steps →
        C.pairing k (e_fin k p.1) (C.d k (e_fin (k + 1) ρ)) = 0) := by
  induction steps generalizing elem P₀ with
  | nil => exact ⟨List.Pairwise.nil, fun _ hp ↦ False.elim (List.not_mem_nil hp),
      fun _ hp ↦ False.elim (List.not_mem_nil hp)⟩
  | cons p rest ih =>
    rcases h with ⟨hpP₀, hpinc, hrest⟩
    let e₁ := rawShear elem k p.1 p.2 (insert p.2 P₀)
    obtain ⟨hpw_rest, hdiag_rest, hcrit_rest⟩ := ih hrest
    have hzero_e₁ : ∀ ρ : idx (k + 1), ρ ∉ insert p.2 P₀ →
        C.pairing k (e₁ k p.1) (C.d k (e₁ (k + 1) ρ)) = 0 := fun ρ hρ ↦ by
      rw [rawShear_incidence_of_notMem elem k p.1 p.2 (insert p.2 P₀) p.1 hρ,
        div_mul_cancel₀ _ hpinc, sub_self]
    have hzero_fin := rawIncremental_zero_invariant hrest Set.Subset.rfl hzero_e₁
    have hp_diag : C.pairing k (rawIncremental e₁ k (insert p.2 P₀) rest k p.1)
        (C.d k (rawIncremental e₁ k (insert p.2 P₀) rest (k + 1) p.2)) ≠ 0 := by
      rw [rawIncremental_of_ne e₁ k (insert p.2 P₀) rest (Nat.ne_of_lt (Nat.lt_succ_self k)),
        rawIncremental_succ_of_mem e₁ k (insert p.2 P₀) rest (Set.mem_insert p.2 P₀),
        rawShear_incidence_of_mem elem k p.1 p.2 (insert p.2 P₀) p.1 (Set.mem_insert _ _)]
      exact hpinc
    refine ⟨List.pairwise_cons.mpr ⟨fun q hq ↦ hzero_fin q.2
        (snd_notMem_of_isRawIncremental hrest q hq), hpw_rest⟩,
      fun q hq ↦ ?_, fun q hq ρ hρ ↦ ?_⟩
    · rcases List.mem_cons.mp hq with rfl | hq_rest
      · exact hp_diag
      · exact hdiag_rest q hq_rest
    · rcases List.mem_cons.mp hq with rfl | hq_rest
      · refine hzero_fin ρ fun hρ_ins ↦ hρ ?_
        rcases Set.mem_insert_iff.mp hρ_ins with rfl | hρP₀
        · exact Or.inr (mem_listUpSet_iff.mpr ⟨q, List.mem_cons_self, rfl⟩)
        · exact Or.inl hρP₀
      · refine hcrit_rest q hq_rest ρ fun hρ' ↦ hρ ?_
        rcases hρ' with hρ_ins | ⟨r, hr, rfl⟩
        · rcases Set.mem_insert_iff.mp hρ_ins with rfl | hρP₀
          · exact Or.inr (mem_listUpSet_iff.mpr ⟨p, List.mem_cons_self, rfl⟩)
          · exact Or.inl hρP₀
        · exact Or.inr (mem_listUpSet_iff.mpr ⟨r, List.mem_cons_of_mem p hr, rfl⟩)

/-- In `B^{(n)} = incrementalCollapse B k steps hsteps`, `steps` satisfies
`steps.Pairwise (fun p q ↦ ¬ framePrec B^{(n)} k p.1 q.2)`. -/
theorem pairwise_not_framePrec_incrementalCollapse {B : GradedFrame C} {k : ℕ}
    {steps : List (B.idx k × B.idx (k + 1))} (hsteps : IsIncrementalCollapseSeq B k steps) :
    steps.Pairwise (fun p q ↦ ¬ framePrec (incrementalCollapse B k steps hsteps) k p.1 q.2) := by
  simpa [framePrec_iff, frameIncidence_def, incrementalCollapse] using
    (incrementalAux_properties hsteps).1

/-- Every step pair `p ∈ steps` remains incident in `incrementalCollapse B k steps hsteps`. -/
theorem frameIncidence_incrementalCollapse_self_ne_zero {B : GradedFrame C} {k : ℕ}
    {steps : List (B.idx k × B.idx (k + 1))} (hsteps : IsIncrementalCollapseSeq B k steps) :
    ∀ p ∈ steps, frameIncidence (incrementalCollapse B k steps hsteps) k p.1 p.2 ≠ 0 := by
  intro p hp
  change C.pairing k (rawIncremental B.elem k ∅ steps k p.1)
    (C.d k (rawIncremental B.elem k ∅ steps (k + 1) p.2)) ≠ 0
  exact (incrementalAux_properties hsteps).2.1 p hp

/-- In `B^{(n)} = incrementalCollapse B k steps hsteps`, `U_{k+1} × D_k` is upper triangular. -/
theorem matchedSubmatrix_incrementalCollapse_isUpperTriangular {B : GradedFrame C} {k : ℕ}
    {steps : List (B.idx k × B.idx (k + 1))} (hsteps : IsIncrementalCollapseSeq B k steps) :
    (matchedSubmatrix (incrementalCollapse B k steps hsteps) k steps).IsUpperTriangular :=
  matchedSubmatrix_isUpperTriangular (pairwise_not_framePrec_incrementalCollapse hsteps)

/-- In `B^{(n)} = incrementalCollapse B k steps hsteps`, `U_{k+1} × D_k` is invertible. -/
theorem isUnit_matchedSubmatrix_incrementalCollapse {B : GradedFrame C} {k : ℕ}
    {steps : List (B.idx k × B.idx (k + 1))} (hsteps : IsIncrementalCollapseSeq B k steps) :
    IsUnit (matchedSubmatrix (incrementalCollapse B k steps hsteps) k steps).det ∧
      IsUnit (matchedSubmatrix (incrementalCollapse B k steps hsteps) k steps) :=
  ⟨isUnit_det_matchedSubmatrix (frameIncidence_incrementalCollapse_self_ne_zero hsteps)
      (pairwise_not_framePrec_incrementalCollapse hsteps),
    isUnit_matchedSubmatrix (frameIncidence_incrementalCollapse_self_ne_zero hsteps)
      (pairwise_not_framePrec_incrementalCollapse hsteps)⟩

/-- In `B^{(n)} = incrementalCollapse B k steps hsteps`, the lower-left `C_{k+1} × D_k` block
vanishes (`frameIncidence B^{(n)} k p.1 ρ = 0` for all `p ∈ steps` and `ρ ∉ listUpSet steps`). -/
theorem frameIncidence_incrementalCollapse_eq_zero {B : GradedFrame C} {k : ℕ}
    {steps : List (B.idx k × B.idx (k + 1))} (hsteps : IsIncrementalCollapseSeq B k steps)
    {p : B.idx k × B.idx (k + 1)} (hp : p ∈ steps) {ρ : B.idx (k + 1)}
    (hρ : ρ ∉ listUpSet steps) :
    frameIncidence (incrementalCollapse B k steps hsteps) k p.1 ρ = 0 := by
  change C.pairing k (rawIncremental B.elem k ∅ steps k p.1)
    (C.d k (rawIncremental B.elem k ∅ steps (k + 1) ρ)) = 0
  exact (incrementalAux_properties hsteps).2.2 p hp ρ (by simp [hρ])

end IncrementalCollapse

/-! ### 3. Back substitution and discrete potentials for complete acyclic matchings -/

section BackSubstitution

variable {F : Type*} [Field F] {C : PairedChainComplex F}

/-- Backward-recursive back-substitution solver over `Fin L.length` (row `L.length - 1` down to
`0`) for the upper-triangular matched system `U *ᵥ u = b`. -/
noncomputable def backSubstitute (B : GradedFrame C) (k : ℕ)
    (L : List (B.idx k × B.idx (k + 1))) (b : Fin L.length → F) (i : Fin L.length) : F :=
  (frameIncidence B k L[i].1 L[i].2)⁻¹ *
    (b i - ∑ j ∈ (Finset.Ioi i).attach,
      frameIncidence B k L[j.1].1 L[i].2 * backSubstitute B k L b j.1)
termination_by L.length - i.1
decreasing_by
  have hj := Finset.mem_Ioi.mp j.2
  have _hlt := j.1.isLt
  omega

/-- Explicit backward recurrence satisfied by `backSubstitute` over `Finset.Ioi i`. -/
theorem backSubstitute_eq (B : GradedFrame C) (k : ℕ) (L : List (B.idx k × B.idx (k + 1)))
    (b : Fin L.length → F) (i : Fin L.length) :
    backSubstitute B k L b i =
      (frameIncidence B k L[i].1 L[i].2)⁻¹ *
        (b i - ∑ j ∈ Finset.Ioi i,
          frameIncidence B k L[j.1].1 L[i].2 * backSubstitute B k L b j) := by
  rw [backSubstitute]
  congr 2
  exact Finset.sum_attach (Finset.Ioi i) (fun j ↦
    frameIncidence B k L[j.1].1 L[i].2 * backSubstitute B k L b j)

private lemma upperTriangular_row_mulVec {n : ℕ} {U : Matrix (Fin n) (Fin n) F}
    (hU : U.IsUpperTriangular) (u : Fin n → F) (i : Fin n) :
    (U *ᵥ u) i = U i i * u i + ∑ j ∈ Finset.Ioi i, U i j * u j := by
  simp only [Matrix.mulVec, dotProduct]
  have hpart : (Finset.univ : Finset (Fin n)) = Finset.Iio i ∪ (insert i (Finset.Ioi i)) := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_Iio, Finset.mem_insert,
      Finset.mem_Ioi, true_iff]
    rcases lt_trichotomy j i with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hdisj₁ : Disjoint (Finset.Iio i) (insert i (Finset.Ioi i)) := by
    rw [Finset.disjoint_left]
    intro j hj₁ hj₂
    rcases Finset.mem_insert.mp hj₂ with rfl | hj₃
    · exact lt_irrefl _ (Finset.mem_Iio.mp hj₁)
    · exact lt_asymm (Finset.mem_Iio.mp hj₁) (Finset.mem_Ioi.mp hj₃)
  have hzero : ∑ j ∈ Finset.Iio i, U i j * u j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by rw [hU (Finset.mem_Iio.mp hj), zero_mul]
  rw [hpart, Finset.sum_union hdisj₁, hzero, zero_add,
    Finset.sum_insert Finset.notMem_Ioi_self]

/-- `backSubstitute B k L b` solves `(matchedSubmatrix B k L) *ᵥ u = b`. -/
theorem matchedSubmatrix_mulVec_backSubstitute {B : GradedFrame C} {k : ℕ}
    {L : List (B.idx k × B.idx (k + 1))} (hinc : ∀ p ∈ L, frameIncidence B k p.1 p.2 ≠ 0)
    (hpw : L.Pairwise (fun p q ↦ ¬ framePrec B k p.1 q.2)) (b : Fin L.length → F) :
    matchedSubmatrix B k L *ᵥ backSubstitute B k L b = b := by
  ext i
  rw [upperTriangular_row_mulVec (matchedSubmatrix_isUpperTriangular hpw), backSubstitute_eq]
  have hdiag := matchedSubmatrix_diag_ne_zero hinc i
  simp only [matchedSubmatrix_apply] at hdiag ⊢
  rw [← mul_assoc, mul_inv_cancel₀ hdiag, one_mul]
  have hcongr : ∑ j ∈ Finset.Ioi i, frameIncidence B k L[j].1 L[i].2 * backSubstitute B k L b j =
      ∑ j ∈ Finset.Ioi i, frameIncidence B k L[j.1].1 L[i].2 * backSubstitute B k L b j := rfl
  rw [hcongr, sub_add_cancel]

/-- Uniqueness of `backSubstitute`: `backSubstitute B k L b = (matchedSubmatrix B k L)⁻¹ *ᵥ b`. -/
theorem backSubstitute_eq_inv_mulVec {B : GradedFrame C} {k : ℕ}
    {L : List (B.idx k × B.idx (k + 1))} (hinc : ∀ p ∈ L, frameIncidence B k p.1 p.2 ≠ 0)
    (hpw : L.Pairwise (fun p q ↦ ¬ framePrec B k p.1 q.2)) (b : Fin L.length → F) :
    backSubstitute B k L b = (matchedSubmatrix B k L)⁻¹ *ᵥ b := by
  have hdet := isUnit_det_matchedSubmatrix hinc hpw
  have hmul := matchedSubmatrix_mulVec_backSubstitute hinc hpw b
  calc backSubstitute B k L b
      = (1 : Matrix (Fin L.length) (Fin L.length) F) *ᵥ backSubstitute B k L b :=
        (Matrix.one_mulVec _).symm
    _ = ((matchedSubmatrix B k L)⁻¹ * matchedSubmatrix B k L) *ᵥ backSubstitute B k L b := by
        rw [Matrix.nonsing_inv_mul _ hdet]
    _ = (matchedSubmatrix B k L)⁻¹ *ᵥ (matchedSubmatrix B k L *ᵥ backSubstitute B k L b) := by
        rw [Matrix.mulVec_mulVec]
    _ = (matchedSubmatrix B k L)⁻¹ *ᵥ b := by rw [hmul]

/-- Equivalence between `u = (matchedSubmatrix B k L)⁻¹ *ᵥ b` and the backward-substitution
recurrence (`\label{thm:dm-complete-matching-potential}(1)`). -/
theorem eq_inv_mulVec_iff_forall_backSubstitute {B : GradedFrame C} {k : ℕ}
    {L : List (B.idx k × B.idx (k + 1))} (hinc : ∀ p ∈ L, frameIncidence B k p.1 p.2 ≠ 0)
    (hpw : L.Pairwise (fun p q ↦ ¬ framePrec B k p.1 q.2)) (b u : Fin L.length → F) :
    u = (matchedSubmatrix B k L)⁻¹ *ᵥ b ↔
      ∀ i : Fin L.length, u i = (frameIncidence B k L[i].1 L[i].2)⁻¹ *
        (b i - ∑ j ∈ Finset.Ioi i, frameIncidence B k L[j].1 L[i].2 * u j) := by
  have hdet := isUnit_det_matchedSubmatrix hinc hpw
  refine ⟨fun hu i ↦ ?_, fun hrec ↦ ?_⟩
  · subst hu; rw [← backSubstitute_eq_inv_mulVec hinc hpw b]; exact backSubstitute_eq B k L b i
  · have hmul : matchedSubmatrix B k L *ᵥ u = b := by
      ext i
      rw [upperTriangular_row_mulVec (matchedSubmatrix_isUpperTriangular hpw), hrec i]
      have hdiag := matchedSubmatrix_diag_ne_zero hinc i
      simp only [matchedSubmatrix_apply] at hdiag ⊢
      rw [← mul_assoc, mul_inv_cancel₀ hdiag, one_mul, sub_add_cancel]
    rw [← hmul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- Extension of `u : Fin L.length → F` by `0` outside `listDownSet L` to `B.idx k → F`. -/
noncomputable def extendFromMatched {α γ : Type*} (L : List (α × γ)) (u : Fin L.length → F)
    (σ : α) : F :=
  @dite _ (∃ c : Fin L.length, L[c].1 = σ) (Classical.propDecidable _)
    (fun h ↦ u (Classical.choose h)) (fun _ ↦ 0)

/-- On a matched element `L[c].1`, `extendFromMatched L u` evaluates to `u c`. -/
theorem extendFromMatched_getElem {α γ : Type*} {L : List (α × γ)}
    (hfst : (L.map Prod.fst).Nodup) (u : Fin L.length → F) (c : Fin L.length) :
    extendFromMatched L u L[c].1 = u c := by
  have hex : ∃ c' : Fin L.length, L[c'].1 = L[c].1 := ⟨c, rfl⟩
  dsimp [extendFromMatched]
  split_ifs with h
  · exact congrArg u <| Fin.ext <| (@List.Nodup.getElem_inj_iff _ (L.map Prod.fst) hfst
      (Classical.choose h).1 (by simp) c.1 (by simp)).mp (by simpa using Classical.choose_spec h)
  · exact absurd hex h

@[simp] theorem extendFromMatched_of_notMem {α γ : Type*} {L : List (α × γ)}
    (u : Fin L.length → F) {σ : α} (hσ : σ ∉ listDownSet L) :
    extendFromMatched L u σ = 0 := by
  have hno : ¬ ∃ c : Fin L.length, L[c].1 = σ := fun ⟨c, hc⟩ ↦
    hσ ⟨L[c], List.getElem_mem c.isLt, hc⟩
  dsimp [extendFromMatched]
  exact dite_eq_right (fun h ↦ absurd h hno)

private lemma sum_Ioi_eq_sum_univ_erase {B : GradedFrame C} {k : ℕ}
    {L : List (B.idx k × B.idx (k + 1))} (hfst : (L.map Prod.fst).Nodup)
    (hpw : L.Pairwise (fun p q ↦ ¬ framePrec B k p.1 q.2))
    (u : Fin L.length → F) (i : Fin L.length) [DecidableEq (B.idx k)] :
    ∑ j ∈ Finset.Ioi i, frameIncidence B k L[j].1 L[i].2 * u j =
      ∑ σ ∈ Finset.univ.erase L[i].1, frameIncidence B k σ L[i].2 * extendFromMatched L u σ := by
  have hinj : ∀ c₁ c₂ : Fin L.length, L[c₁].1 = L[c₂].1 → c₁ = c₂ := fun c₁ c₂ h ↦
    Fin.ext <| (@List.Nodup.getElem_inj_iff _ (L.map Prod.fst) hfst
      c₁.1 (by simp) c₂.1 (by simp)).mp (by simpa using h)
  let img : Finset (B.idx k) := (Finset.Ioi i).image (fun j : Fin L.length ↦ L[j].1)
  have himg_sum : ∑ σ ∈ img, frameIncidence B k σ L[i].2 * extendFromMatched L u σ =
      ∑ j ∈ Finset.Ioi i, frameIncidence B k L[j].1 L[i].2 * u j := by
    rw [Finset.sum_image (fun a _ b _ hab ↦ hinj a b hab)]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [extendFromMatched_getElem hfst u j]
  have himg_sub : img ⊆ Finset.univ.erase L[i].1 := fun σ hσ ↦ by
    rcases Finset.mem_image.mp hσ with ⟨j, hj, rfl⟩
    exact Finset.mem_erase.mpr ⟨fun heq ↦ (Finset.mem_Ioi.mp hj).ne' (hinj j i heq),
      Finset.mem_univ _⟩
  rw [← himg_sum]
  refine Finset.sum_subset himg_sub fun σ hσ hnot ↦ ?_
  by_cases hmem : σ ∈ listDownSet L
  · rcases hmem with ⟨p, hp, rfl⟩
    obtain ⟨c, hc, hpc⟩ := List.getElem_of_mem hp
    let c' : Fin L.length := ⟨c, hc⟩
    have hc'_eq : L[c'].1 = p.1 := by simpa [c'] using congrArg Prod.fst hpc
    have hc_ne : c' ≠ i := fun hci ↦ (Finset.mem_erase.mp hσ).1 (hc'_eq.symm.trans (hci ▸ rfl))
    have hnot_gt : ¬ i < c' := fun hgt ↦
      hnot (Finset.mem_image.mpr ⟨c', Finset.mem_Ioi.mpr hgt, hc'_eq⟩)
    have hlt : c' < i := lt_of_le_of_ne (not_lt.mp hnot_gt) hc_ne
    have hnp := List.pairwise_iff_getElem.mp hpw c'.1 i.1 c'.isLt i.isLt hlt
    rw [framePrec_iff, not_not] at hnp
    change frameIncidence B k p.1 L[i].2 * extendFromMatched L u p.1 = 0
    have hnp' : frameIncidence B k p.1 L[i].2 = 0 := by rwa [← hc'_eq]
    rw [hnp', zero_mul]
  · rw [extendFromMatched_of_notMem u hmem, mul_zero]

/-- Sparse boundary-sum identity (`\label{thm:dm-complete-matching-potential}(1)`): when extending
`u` by `0` outside `D_k` via `extendFromMatched L u`, the tail sum over `j > i` equals the sum
over `boundarySet (framePrec B k) Finset.univ L[i].2 \ {L[i].1}`. -/
theorem sum_Ioi_eq_sum_boundarySet_sdiff {B : GradedFrame C} {k : ℕ}
    {L : List (B.idx k × B.idx (k + 1))} (hinc : ∀ p ∈ L, frameIncidence B k p.1 p.2 ≠ 0)
    (hpw : L.Pairwise (fun p q ↦ ¬ framePrec B k p.1 q.2))
    (u : Fin L.length → F) (i : Fin L.length) [DecidableEq (B.idx k)] :
    ∑ j ∈ Finset.Ioi i, frameIncidence B k L[j].1 L[i].2 * u j =
      ∑ σ ∈ boundarySet (framePrec B k) Finset.univ L[i].2 \ {L[i].1},
        frameIncidence B k σ L[i].2 * extendFromMatched L u σ := by
  rw [sum_Ioi_eq_sum_univ_erase (nodup_map_fst_of_pairwise hinc hpw) hpw u i]; symm
  refine Finset.sum_subset
    (fun σ hσ ↦ Finset.mem_erase.mpr ⟨Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hσ).2,
      Finset.mem_univ σ⟩)
    fun σ hσ hnot ↦ ?_
  have hne : σ ≠ L[i].1 := (Finset.mem_erase.mp hσ).1
  have hnbd : σ ∉ boundarySet (framePrec B k) Finset.univ L[i].2 := fun hbd ↦
    hnot (Finset.mem_sdiff.mpr ⟨hbd, Finset.notMem_singleton.mpr hne⟩)
  have hzero : frameIncidence B k σ L[i].2 = 0 := by
    by_contra hnz; exact hnbd (mem_boundarySet_iff.mpr ⟨Finset.mem_univ σ, hnz⟩)
  rw [hzero, zero_mul]

private lemma coboundaryMatrix_mulVec_extendFromMatched_getElem {B : GradedFrame C} {k : ℕ}
    {L : List (B.idx k × B.idx (k + 1))} (hinc : ∀ p ∈ L, frameIncidence B k p.1 p.2 ≠ 0)
    (hpw : L.Pairwise (fun p q ↦ ¬ framePrec B k p.1 q.2))
    (u : Fin L.length → F) (r : Fin L.length) :
    (coboundaryMatrix B k *ᵥ extendFromMatched L u) L[r].2 = (matchedSubmatrix B k L *ᵥ u) r := by
  classical
  have hfst := nodup_map_fst_of_pairwise hinc hpw
  rw [upperTriangular_row_mulVec (matchedSubmatrix_isUpperTriangular hpw)]
  simp only [Matrix.mulVec, dotProduct, coboundaryMatrix_apply, matchedSubmatrix_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ L[r].1),
    extendFromMatched_getElem hfst u r, ← sum_Ioi_eq_sum_univ_erase hfst hpw u r]

/-- Discrete potential `v : B.idx k → F` of `w : B.idx (k + 1) → F` computed on `B` along `L` by
applying `backSubstitute` on `U_{k+1}` and extending by `0` on `C_k`. -/
noncomputable def discretePotential (B : GradedFrame C) (k : ℕ)
    (L : List (B.idx k × B.idx (k + 1))) (w : B.idx (k + 1) → F) : B.idx k → F :=
  extendFromMatched L (backSubstitute B k L (fun r ↦ w L[r].2))

theorem discretePotential_def (B : GradedFrame C) (k : ℕ) (L : List (B.idx k × B.idx (k + 1)))
    (w : B.idx (k + 1) → F) :
    discretePotential B k L w = extendFromMatched L (backSubstitute B k L (fun r ↦ w L[r].2)) :=
  by rfl

/-- On a matched element `L[c].1`, `discretePotential B k L w` agrees with `backSubstitute`. -/
theorem discretePotential_getElem {B : GradedFrame C} {k : ℕ}
    {L : List (B.idx k × B.idx (k + 1))} (hinc : ∀ p ∈ L, frameIncidence B k p.1 p.2 ≠ 0)
    (hpw : L.Pairwise (fun p q ↦ ¬ framePrec B k p.1 q.2))
    (w : B.idx (k + 1) → F) (c : Fin L.length) :
    discretePotential B k L w L[c].1 = backSubstitute B k L (fun r ↦ w L[r].2) c :=
  extendFromMatched_getElem (nodup_map_fst_of_pairwise hinc hpw) _ c

@[simp] theorem discretePotential_of_notMem (B : GradedFrame C) (k : ℕ)
    (L : List (B.idx k × B.idx (k + 1))) (w : B.idx (k + 1) → F) {σ : B.idx k}
    (hσ : σ ∉ listDownSet L) : discretePotential B k L w σ = 0 :=
  extendFromMatched_of_notMem _ hσ

/-- Completeness and discrete-potential theorem (`\label{thm:dm-complete-matching-potential}(2)`):
when `L` is complete (`L.length = (coboundaryMatrix B k).rank`),
`w ∈ LinearMap.range (coboundaryMatrix B k).mulVecLin` holds iff
`coboundaryMatrix B k *ᵥ discretePotential B k L w = w`. -/
theorem mem_range_coboundaryMatrix_iff_mulVec_discretePotential {B : GradedFrame C} {k : ℕ}
    {L : List (B.idx k × B.idx (k + 1))} (hinc : ∀ p ∈ L, frameIncidence B k p.1 p.2 ≠ 0)
    (hpw : L.Pairwise (fun p q ↦ ¬ framePrec B k p.1 q.2))
    (hcomplete : L.length = (coboundaryMatrix B k).rank) (w : B.idx (k + 1) → F) :
    w ∈ LinearMap.range (coboundaryMatrix B k).mulVecLin ↔
      coboundaryMatrix B k *ᵥ discretePotential B k L w = w := by
  let A := coboundaryMatrix B k; let U := matchedSubmatrix B k L; let v := discretePotential B k L w
  refine ⟨fun ⟨z, hz⟩ ↦ ?_, fun hv ↦ ⟨v, hv⟩⟩
  have hz' : A *ᵥ z = w := hz
  have hv_matched : ∀ r : Fin L.length, (A *ᵥ v) L[r].2 = w L[r].2 := fun r ↦ by
    change (coboundaryMatrix B k *ᵥ extendFromMatched L (backSubstitute B k L (fun i ↦ w L[i].2)))
      L[r].2 = w L[r].2
    rw [coboundaryMatrix_mulVec_extendFromMatched_getElem hinc hpw,
      matchedSubmatrix_mulVec_backSubstitute hinc hpw]
  let f : Fin L.length → (B.idx k → F) := fun r ↦ A.row L[r].2
  have hf_li : LinearIndependent F f := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hUt : Uᵀ *ᵥ c = 0 := by
      ext j; simpa [f, U, Matrix.mulVec, dotProduct, Matrix.transpose_apply, A, mul_comm] using
        congrFun hc L[j].1
    have hUt_det : IsUnit Uᵀ.det := by
      rw [Matrix.det_transpose]; exact isUnit_det_matchedSubmatrix hinc hpw
    have hc_eq : c = (Uᵀ)⁻¹ *ᵥ (Uᵀ *ᵥ c) := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hUt_det, Matrix.one_mulVec]
    rw [hUt, Matrix.mulVec_zero] at hc_eq; exact fun r ↦ congrFun hc_eq r
  have hspan_eq : Submodule.span F (Set.range f) = Submodule.span F (Set.range A.row) :=
    Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_mono (by rintro _ ⟨r, rfl⟩; exact ⟨L[r].2, rfl⟩))
      (by rw [finrank_span_eq_card hf_li, Fintype.card_fin, ← Matrix.rank_eq_finrank_span_row A,
            ← hcomplete])
  let diffLin : (B.idx k → F) →ₗ[F] F :=
    { toFun := fun row ↦ dotProduct row v - dotProduct row z
      map_add' := fun x y ↦ by simp [add_dotProduct]; ring
      map_smul' := fun c x ↦ by simp [smul_dotProduct, mul_sub] }
  have hker_f : Submodule.span F (Set.range f) ≤ LinearMap.ker diffLin :=
    Submodule.span_le.mpr <| by
      rintro _ ⟨r, rfl⟩; rw [SetLike.mem_coe, LinearMap.mem_ker]
      change (A *ᵥ v) L[r].2 - (A *ᵥ z) L[r].2 = 0; rw [hv_matched r, hz', sub_self]
  ext i
  have hmem_row : A.row i ∈ LinearMap.ker diffLin :=
    hker_f (hspan_eq.symm ▸ Submodule.subset_span ⟨i, rfl⟩)
  rw [LinearMap.mem_ker] at hmem_row
  have hi_eq : (A *ᵥ v) i - (A *ᵥ z) i = 0 := hmem_row
  rw [hz'] at hi_eq; exact sub_eq_zero.mp hi_eq

/-- Existence corollary: when `L.length = (coboundaryMatrix B k).rank` and `w` lies in the range
of `coboundaryMatrix B k`, `discretePotential B k L w` solves `coboundaryMatrix B k *ᵥ v = w`. -/
theorem mulVec_discretePotential_of_mem_range {B : GradedFrame C} {k : ℕ}
    {L : List (B.idx k × B.idx (k + 1))} (hinc : ∀ p ∈ L, frameIncidence B k p.1 p.2 ≠ 0)
    (hpw : L.Pairwise (fun p q ↦ ¬ framePrec B k p.1 q.2))
    (hcomplete : L.length = (coboundaryMatrix B k).rank) {w : B.idx (k + 1) → F}
    (hw : w ∈ LinearMap.range (coboundaryMatrix B k).mulVecLin) :
    coboundaryMatrix B k *ᵥ discretePotential B k L w = w :=
  (mem_range_coboundaryMatrix_iff_mulVec_discretePotential hinc hpw hcomplete w).mp hw

/-- `discretePotential B k L w` is the unique solution of `coboundaryMatrix B k *ᵥ v' = w`
supported on `listDownSet L`. -/
theorem discretePotential_unique {B : GradedFrame C} {k : ℕ}
    {L : List (B.idx k × B.idx (k + 1))} (hinc : ∀ p ∈ L, frameIncidence B k p.1 p.2 ≠ 0)
    (hpw : L.Pairwise (fun p q ↦ ¬ framePrec B k p.1 q.2))
    {w : B.idx (k + 1) → F} {v' : B.idx k → F}
    (hsupp : ∀ σ : B.idx k, σ ∉ listDownSet L → v' σ = 0)
    (hmul : coboundaryMatrix B k *ᵥ v' = w) : v' = discretePotential B k L w := by
  have hfst := nodup_map_fst_of_pairwise hinc hpw
  let u' : Fin L.length → F := fun c ↦ v' L[c].1
  have hv'_eq : v' = extendFromMatched L u' := by
    ext σ; by_cases hσ : σ ∈ listDownSet L
    · rcases hσ with ⟨p, hp, rfl⟩; obtain ⟨c, hc, hpc⟩ := List.getElem_of_mem hp
      have hc' : p.1 = L[(⟨c, hc⟩ : Fin L.length)].1 := by simpa using (congrArg Prod.fst hpc).symm
      rw [hc', extendFromMatched_getElem hfst u' ⟨c, hc⟩]
    · rw [hsupp σ hσ, extendFromMatched_of_notMem u' hσ]
  have hUu' : matchedSubmatrix B k L *ᵥ u' = fun r ↦ w L[r].2 := by
    ext r; rw [← coboundaryMatrix_mulVec_extendFromMatched_getElem hinc hpw u' r, ← hv'_eq, hmul]
  have hu'_eq : u' = backSubstitute B k L (fun r ↦ w L[r].2) := by
    rw [backSubstitute_eq_inv_mulVec hinc hpw, ← hUu', Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (isUnit_det_matchedSubmatrix hinc hpw), Matrix.one_mulVec]
  rw [hv'_eq, hu'_eq, discretePotential_def]

end BackSubstitution

/-! ### 4. Concrete non-degenerate rational witnesses on the two-triangle planar complex -/

section PlanarWitness

/-- Cell counts `(4, 5, 2, 0, ...)` of the two-triangle planar complex (`v₁..v₄`, `e₁..e₅`,
`f₁, f₂`). -/
def twoTriangleDim : ℕ → ℕ
  | 0 => 4
  | 1 => 5
  | 2 => 2
  | _ => 0

@[simp] theorem twoTriangleDim_zero : twoTriangleDim 0 = 4 := by rfl

@[simp] theorem twoTriangleDim_one : twoTriangleDim 1 = 5 := by rfl

@[simp] theorem twoTriangleDim_two : twoTriangleDim 2 = 2 := by rfl

/-- Boundary matrix `∂₁ : ℚ^5 → ℚ^4` of `e₁..e₅`. -/
def twoTriangleD1 : Matrix (Fin 4) (Fin 5) ℚ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -1 | 0, 3 => -1 | 0, 4 => -1
    | 1, 0 => 1  | 1, 1 => -1
    | 2, 1 => 1  | 2, 2 => -1 | 2, 4 => 1
    | 3, 2 => 1  | 3, 3 => 1
    | _, _ => 0

/-- Boundary matrix `∂₂ : ℚ^2 → ℚ^5` of `f₁ = e₁ + e₂ - e₅` and `f₂ = e₅ + e₃ - e₄`. -/
def twoTriangleD2 : Matrix (Fin 5) (Fin 2) ℚ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 1, 0 => 1 | 4, 0 => -1
    | 2, 1 => 1 | 3, 1 => -1 | 4, 1 => 1
    | _, _ => 0

private lemma twoTriangleD1_mul_D2 : twoTriangleD1 * twoTriangleD2 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [twoTriangleD1, twoTriangleD2, Matrix.mul_apply, Fin.sum_univ_five]

/-- Standard dot-product pairing `(Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ) →ₗ[ℚ] ℚ`. -/
def dotPairing (n : ℕ) : (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ) →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ dotProduct (fun x y z ↦ add_dotProduct x y z)
    (fun c x y ↦ smul_dotProduct c x y) (fun x y z ↦ dotProduct_add x y z)
    (fun c x y ↦ dotProduct_smul c x y)

/-- Concrete `PairedChainComplex ℚ` of the two-triangle planar complex (`v₁..v₄`, `e₁..e₅`,
`f₁, f₂`). -/
def twoTriangleComplex : PairedChainComplex ℚ where
  space k := Fin (twoTriangleDim k) → ℚ
  d
    | 0 => twoTriangleD1.mulVecLin
    | 1 => twoTriangleD2.mulVecLin
    | _ + 2 => 0
  d_comp
    | 0 => by
      change twoTriangleD1.mulVecLin.comp twoTriangleD2.mulVecLin = 0
      rw [← Matrix.mulVecLin_mul, twoTriangleD1_mul_D2, Matrix.mulVecLin_zero]
    | 1 => LinearMap.comp_zero _
    | _ + 2 => LinearMap.comp_zero _
  pairing k := dotPairing (twoTriangleDim k)

/-- Non-degeneracy (`Nontrivial`) of `twoTriangleComplex.space 0`. -/
instance instNontrivialTwoTriangleSpace0 : Nontrivial (twoTriangleComplex.space 0) :=
  inferInstanceAs (Nontrivial (Fin 4 → ℚ))

/-- Non-degeneracy (`Nontrivial`) of `twoTriangleComplex.space 1`. -/
instance instNontrivialTwoTriangleSpace1 : Nontrivial (twoTriangleComplex.space 1) :=
  inferInstanceAs (Nontrivial (Fin 5 → ℚ))

/-- Non-degeneracy (`Nontrivial`) of `twoTriangleComplex.space 2`. -/
instance instNontrivialTwoTriangleSpace2 : Nontrivial (twoTriangleComplex.space 2) :=
  inferInstanceAs (Nontrivial (Fin 2 → ℚ))

/-- Canonical orthonormal cellular `GradedFrame` of `twoTriangleComplex`. -/
noncomputable def twoTriangleFrame : GradedFrame twoTriangleComplex where
  idx k := Fin (twoTriangleDim k)
  elem k := Pi.basisFun ℚ (Fin (twoTriangleDim k))
  linearIndependent k := (Pi.basisFun ℚ (Fin (twoTriangleDim k))).linearIndependent

@[simp] theorem twoTriangleFrame_idx (k : ℕ) :
    twoTriangleFrame.idx k = Fin (twoTriangleDim k) := by rfl

@[simp] theorem twoTriangleFrame_elem (k : ℕ) :
    twoTriangleFrame.elem k = Pi.basisFun ℚ (Fin (twoTriangleDim k)) := by rfl

@[simp] theorem twoTriangleComplex_space (k : ℕ) :
    twoTriangleComplex.space k = (Fin (twoTriangleDim k) → ℚ) := by rfl

@[simp] theorem twoTriangleComplex_d1 :
    twoTriangleComplex.d 1 = twoTriangleD2.mulVecLin := by rfl

@[simp] theorem twoTriangleComplex_pairing (k : ℕ) :
    twoTriangleComplex.pairing k = dotPairing (twoTriangleDim k) := by rfl

/-- Explicit `2 × 5` curl coboundary matrix
`C = coboundaryMatrix twoTriangleFrame 1 = twoTriangleD2ᵀ`. -/
theorem coboundaryMatrix_twoTriangleFrame_deg1 :
    coboundaryMatrix twoTriangleFrame 1 = twoTriangleD2ᵀ := by
  ext i j
  change dotPairing 5 (Pi.basisFun ℚ (Fin 5) j)
      (twoTriangleD2.mulVecLin (Pi.basisFun ℚ (Fin 2) i)) = twoTriangleD2 j i
  change Fin 2 at i
  change Fin 5 at j
  simp only [dotPairing, LinearMap.mk₂_apply, Matrix.mulVecLin_apply, dotProduct, Matrix.mulVec,
    Fin.sum_univ_two, Fin.sum_univ_five, Pi.basisFun_apply]
  fin_cases i <;> fin_cases j <;> simp [twoTriangleD2]

/-- Boundary edge `e₁` (`0 : Fin 5`) is free (`degree = 1`) in `twoTriangleFrame`, whereas the
shared diagonal `e₅` (`4 : Fin 5`) is flat and internal (`degree = 2`). -/
theorem isFree_and_isInternal_twoTriangleFrame :
    IsFree (framePrec twoTriangleFrame 1) Finset.univ (0 : Fin 5) ∧
      IsFlat (framePrec twoTriangleFrame 1) Finset.univ (4 : Fin 5) ∧
      IsInternal (framePrec twoTriangleFrame 1) Finset.univ (4 : Fin 5) := by
  have hinc_iff : ∀ (σ : Fin 5) (τ : Fin 2),
      framePrec twoTriangleFrame 1 σ τ ↔ twoTriangleD2 σ τ ≠ 0 := fun σ τ ↦ by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 5) ℚ ↦ M τ σ)
      coboundaryMatrix_twoTriangleFrame_deg1
    change frameIncidence twoTriangleFrame 1 σ τ = twoTriangleD2 σ τ at h
    exact (framePrec_iff (B := twoTriangleFrame) (k := 1) (σ := σ) (τ := τ)).trans (by rw [h])
  have h0 : coboundarySet (framePrec twoTriangleFrame 1) Finset.univ (0 : Fin 5) =
      ({0} : Finset (Fin 2)) := by
    refine Finset.ext fun τ ↦ ?_
    change Fin 2 at τ
    have hmem := mem_coboundarySet_iff (r := framePrec twoTriangleFrame 1) (T := Finset.univ)
      (x := (0 : Fin 5)) (y := τ)
    refine hmem.trans ⟨fun ⟨_, hrel⟩ ↦ ?_, fun hτ ↦ ?_⟩
    · have hrel' : twoTriangleD2 0 τ ≠ 0 := (hinc_iff 0 τ).mp hrel
      change τ ∈ ({0} : Finset (Fin 2))
      rw [Finset.mem_singleton]
      fin_cases τ
      · rfl
      · exact absurd rfl hrel'
    · change τ ∈ ({0} : Finset (Fin 2)) at hτ
      rw [Finset.mem_singleton] at hτ
      rw [hτ]
      exact ⟨Finset.mem_univ _, (hinc_iff 0 0).mpr (by decide)⟩
  have h4 : coboundarySet (framePrec twoTriangleFrame 1) Finset.univ (4 : Fin 5) =
      ({0, 1} : Finset (Fin 2)) := by
    refine Finset.ext fun τ ↦ ?_
    change Fin 2 at τ
    have hmem := mem_coboundarySet_iff (r := framePrec twoTriangleFrame 1) (T := Finset.univ)
      (x := (4 : Fin 5)) (y := τ)
    refine hmem.trans ⟨fun _ ↦ ?_, fun hτ ↦ ?_⟩
    · change τ ∈ ({0, 1} : Finset (Fin 2))
      rw [Finset.mem_insert, Finset.mem_singleton]
      fin_cases τ <;> simp
    · change τ ∈ ({0, 1} : Finset (Fin 2)) at hτ
      rw [Finset.mem_insert, Finset.mem_singleton] at hτ
      rcases hτ with rfl | rfl
      · exact ⟨Finset.mem_univ _, (hinc_iff 4 0).mpr (by decide)⟩
      · exact ⟨Finset.mem_univ _, (hinc_iff 4 1).mpr (by decide)⟩
  have hflat : IsFlat (framePrec twoTriangleFrame 1) Finset.univ (4 : Fin 5) := by
    rw [isFlat_iff (r := framePrec twoTriangleFrame 1) (T := Finset.univ) (x := (4 : Fin 5)),
      degree_def (r := framePrec twoTriangleFrame 1) (T := Finset.univ) (x := (4 : Fin 5)), h4]
    decide
  refine ⟨?_, hflat, hflat.isInternal⟩
  rw [isFree_iff (r := framePrec twoTriangleFrame 1) (T := Finset.univ) (x := (0 : Fin 5)),
    degree_def (r := framePrec twoTriangleFrame 1) (T := Finset.univ) (x := (0 : Fin 5)), h0]
  decide

private lemma twoTriangle_inc_e5_f2 :
    frameIncidence twoTriangleFrame 1 (4 : Fin 5) (1 : Fin 2) ≠ 0 := by
  have h := congrArg (fun M : Matrix (Fin 2) (Fin 5) ℚ ↦ M 1 4)
    coboundaryMatrix_twoTriangleFrame_deg1
  change frameIncidence twoTriangleFrame 1 (4 : Fin 5) (1 : Fin 2) = twoTriangleD2 4 1 at h
  rw [h]; decide

/-- Reduced frame obtained from `twoTriangleFrame` by the internal collapse `(e₅, f₂)`. -/
noncomputable def twoTriangleInternalCollapse : GradedFrame twoTriangleComplex :=
  reduceAlongList twoTriangleFrame 1 [((4 : Fin 5), (1 : Fin 2))]
    (by intro p hp; obtain rfl := List.mem_singleton.mp hp; exact twoTriangle_inc_e5_f2)

/-- Internal collapse `(e₅, f₂)` maps `f₁` (`0 : Fin 2`) to `f₁ + f₂` and annihilates both
`frameIncidence` and the `C_2 × D_1` block entry at `(e₅, f₁ + f₂)`. -/
theorem twoTriangleInternalCollapse_properties :
    twoTriangleInternalCollapse.elem 2 (0 : Fin 2) =
        twoTriangleFrame.elem 2 (0 : Fin 2) + twoTriangleFrame.elem 2 (1 : Fin 2) ∧
      frameIncidence twoTriangleInternalCollapse 1 (4 : Fin 5) (0 : Fin 2) = 0 ∧
      (coboundaryMatrix twoTriangleInternalCollapse 1) (0 : Fin 2) (4 : Fin 5) = 0 := by
  have h40 : frameIncidence twoTriangleFrame 1 (4 : Fin 5) (0 : Fin 2) = -1 := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 5) ℚ ↦ M 0 4)
      coboundaryMatrix_twoTriangleFrame_deg1
    change frameIncidence twoTriangleFrame 1 (4 : Fin 5) (0 : Fin 2) = twoTriangleD2 4 0 at h
    exact h
  have h41 : frameIncidence twoTriangleFrame 1 (4 : Fin 5) (1 : Fin 2) = 1 := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 5) ℚ ↦ M 1 4)
      coboundaryMatrix_twoTriangleFrame_deg1
    change frameIncidence twoTriangleFrame 1 (4 : Fin 5) (1 : Fin 2) = twoTriangleD2 4 1 at h
    exact h
  have h0_notMem : (0 : Fin 2) ∉ listUpSet [((4 : Fin 5), (1 : Fin 2))] := by simp
  have helem : twoTriangleInternalCollapse.elem 2 (0 : Fin 2) =
      twoTriangleFrame.elem 2 (0 : Fin 2) + twoTriangleFrame.elem 2 (1 : Fin 2) := by
    have hsing := congrFun (reduceAlongList_singleton_elem twoTriangleFrame 1
      ((4 : Fin 5), (1 : Fin 2))
      (by intro q hq; obtain rfl := List.mem_singleton.mp hq; exact twoTriangle_inc_e5_f2)) 2
    have hsing0 := congrFun hsing (0 : Fin 2)
    change (reduceAlongList twoTriangleFrame 1 [((4 : Fin 5), (1 : Fin 2))] _).elem 2 (0 : Fin 2)
      = _
    rw [hsing0]
    change (collapseStep twoTriangleFrame 1 (4 : Fin 5) (1 : Fin 2)
      (listUpSet [((4 : Fin 5), (1 : Fin 2))]) ⟨((4 : Fin 5), (1 : Fin 2)),
        List.mem_singleton_self _, rfl⟩ twoTriangle_inc_e5_f2).elem (1 + 1) (0 : Fin 2) = _
    rw [collapseStep_elem_succ_of_notMem twoTriangleFrame 1 (4 : Fin 5) (1 : Fin 2)
      (listUpSet [((4 : Fin 5), (1 : Fin 2))]) ⟨((4 : Fin 5), (1 : Fin 2)),
        List.mem_singleton_self _, rfl⟩ twoTriangle_inc_e5_f2 h0_notMem, h40, h41]
    funext m
    change Fin 2 at m
    change (twoTriangleFrame.elem 2 (0 : Fin 2) m -
        (-1 / 1) * twoTriangleFrame.elem 2 (1 : Fin 2) m) =
      (twoTriangleFrame.elem 2 (0 : Fin 2) m + twoTriangleFrame.elem 2 (1 : Fin 2) m)
    ring
  have hpw : [((4 : Fin 5), (1 : Fin 2))].Pairwise
      (fun p q ↦ ¬ framePrec twoTriangleFrame 1 p.1 q.2) := List.pairwise_singleton _ _
  have hvanish : frameIncidence twoTriangleInternalCollapse 1 (4 : Fin 5) (0 : Fin 2) = 0 :=
    frameIncidence_reduceAlongList_eq_zero_of_notMem
      (B := twoTriangleFrame) (k := 1) (L := [((4 : Fin 5), (1 : Fin 2))])
      (by intro p hp; obtain rfl := List.mem_singleton.mp hp; exact twoTriangle_inc_e5_f2)
      hpw (List.mem_singleton_self _) h0_notMem
  exact ⟨helem, hvanish, hvanish⟩

/-- Complete 2-pair topologically ordered matching `[(e₁, f₁), (e₅, f₂)] = [(0, 0), (4, 1)]`. -/
def twoTriangleCompleteList : List (Fin 5 × Fin 2) := [(0, 0), (4, 1)]

/-- `twoTriangleCompleteList` is topologically ordered and complete (`length = 2 = rank`), with
upper-triangular matched block `[[1, -1], [0, 1]]`, and `backSubstitute` / `discretePotential`
solves `C h = ![3, 5]` explicitly with `h = ![8, 0, 0, 0, 5]`. -/
theorem twoTriangle_backSubstitute_complete_potential :
    let Cmat := coboundaryMatrix twoTriangleFrame 1
    let iVec : Fin 2 → ℚ := ![3, 5]
    let hVec := discretePotential twoTriangleFrame 1 twoTriangleCompleteList iVec
    (∀ p ∈ twoTriangleCompleteList, frameIncidence twoTriangleFrame 1 p.1 p.2 ≠ 0) ∧
      twoTriangleCompleteList.Pairwise (fun p q ↦ ¬ framePrec twoTriangleFrame 1 p.1 q.2) ∧
      twoTriangleCompleteList.length = Cmat.rank ∧
      matchedSubmatrix twoTriangleFrame 1 twoTriangleCompleteList =
        (Matrix.of fun r c : Fin 2 ↦ match r, c with
          | 0, 0 => 1 | 0, 1 => -1 | 1, 0 => 0 | 1, 1 => 1) ∧
      backSubstitute twoTriangleFrame 1 twoTriangleCompleteList iVec = ![8, 5] ∧
      hVec = ![8, 0, 0, 0, 5] ∧
      Cmat *ᵥ hVec = iVec := by
  intro Cmat iVec hVec
  have hentry : ∀ (r : Fin 2) (c : Fin 5),
      frameIncidence twoTriangleFrame 1 c r = twoTriangleD2 c r := fun r c ↦ by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 5) ℚ ↦ M r c)
      coboundaryMatrix_twoTriangleFrame_deg1
    change frameIncidence twoTriangleFrame 1 c r = twoTriangleD2 c r at h
    exact h
  have hinc : ∀ p ∈ twoTriangleCompleteList, frameIncidence twoTriangleFrame 1 p.1 p.2 ≠ 0 := by
    intro p hp; simp only [twoTriangleCompleteList, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> simp [hentry, twoTriangleD2]
  have hpw : twoTriangleCompleteList.Pairwise
      (fun p q ↦ ¬ framePrec twoTriangleFrame 1 p.1 q.2) := by
    rw [twoTriangleCompleteList, List.pairwise_cons]
    refine ⟨fun q hq ↦ ?_, List.pairwise_singleton _ _⟩
    obtain rfl := List.mem_singleton.mp hq
    change ¬ frameIncidence twoTriangleFrame 1 (0 : Fin 5) (1 : Fin 2) ≠ 0
    rw [not_not, hentry 1 0]
    rfl
  have hU : matchedSubmatrix twoTriangleFrame 1 twoTriangleCompleteList =
      Matrix.of fun r c : Fin 2 ↦ match r, c with
        | 0, 0 => 1 | 0, 1 => -1 | 1, 0 => 0 | 1, 1 => 1 := by
    ext r c
    fin_cases r <;> fin_cases c
    · change frameIncidence twoTriangleFrame 1 (0 : Fin 5) (0 : Fin 2) = 1; rw [hentry 0 0]; rfl
    · change frameIncidence twoTriangleFrame 1 (4 : Fin 5) (0 : Fin 2) = -1; rw [hentry 0 4]; rfl
    · change frameIncidence twoTriangleFrame 1 (0 : Fin 5) (1 : Fin 2) = 0; rw [hentry 1 0]; rfl
    · change frameIncidence twoTriangleFrame 1 (4 : Fin 5) (1 : Fin 2) = 1; rw [hentry 1 4]; rfl
  have hrank : twoTriangleCompleteList.length = Cmat.rank := by
    have hrow_li : LinearIndependent ℚ Cmat.row := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hg0 := congrFun hg (0 : Fin 5)
      have hg2 := congrFun hg (2 : Fin 5)
      change (∑ i : Fin 2, g i • coboundaryMatrix twoTriangleFrame 1 i) (0 : Fin 5) = 0 at hg0
      change (∑ i : Fin 2, g i • coboundaryMatrix twoTriangleFrame 1 i) (2 : Fin 5) = 0 at hg2
      rw [coboundaryMatrix_twoTriangleFrame_deg1] at hg0 hg2
      have h0_eval : (∑ i : Fin 2, g i • twoTriangleD2ᵀ i) (0 : Fin 5) = g (0 : Fin 2) := by
        simp [twoTriangleD2, Fin.sum_univ_two, Function.swap]
      have h2_eval : (∑ i : Fin 2, g i • twoTriangleD2ᵀ i) (2 : Fin 5) = g (1 : Fin 2) := by
        simp [twoTriangleD2, Fin.sum_univ_two, Function.swap]
      have hg0' : g (0 : Fin 2) = 0 := h0_eval.symm.trans hg0
      have hg2' : g (1 : Fin 2) = 0 := h2_eval.symm.trans hg2
      intro i
      change Fin 2 at i
      fin_cases i
      · exact hg0'
      · exact hg2'
    rw [LinearIndependent.rank_matrix hrow_li]; rfl
  have hbs1 : backSubstitute twoTriangleFrame 1 twoTriangleCompleteList iVec
      ⟨1, by decide⟩ = 5 := by
    have hback := backSubstitute_eq twoTriangleFrame 1
      (twoTriangleCompleteList : List (twoTriangleFrame.idx 1 × twoTriangleFrame.idx 2))
      iVec ⟨1, by decide⟩
    have hIoi1 : Finset.Ioi (⟨1, by decide⟩ : Fin twoTriangleCompleteList.length) = ∅ := by
      ext ⟨j, hj⟩
      simp only [Finset.mem_Ioi, Fin.lt_def, Finset.notMem_empty, iff_false, not_lt]
      have hj' : j < 2 := hj
      omega
    have hback1 : backSubstitute twoTriangleFrame 1 twoTriangleCompleteList iVec
        ⟨1, by decide⟩ =
        (frameIncidence twoTriangleFrame 1 (4 : Fin 5) (1 : Fin 2))⁻¹ *
          (iVec 1 - ∑ j ∈ Finset.Ioi (⟨1, by decide⟩ : Fin twoTriangleCompleteList.length),
            frameIncidence twoTriangleFrame 1 twoTriangleCompleteList[j].1 (1 : Fin 2) *
              backSubstitute twoTriangleFrame 1 twoTriangleCompleteList iVec j) :=
      hback
    rw [hIoi1, Finset.sum_empty, sub_zero, hentry 1 4] at hback1
    rw [hback1]; norm_num [twoTriangleD2, iVec]
  have hbs0 : backSubstitute twoTriangleFrame 1 twoTriangleCompleteList iVec
      ⟨0, by decide⟩ = 8 := by
    have hback := backSubstitute_eq twoTriangleFrame 1
      (twoTriangleCompleteList : List (twoTriangleFrame.idx 1 × twoTriangleFrame.idx 2))
      iVec ⟨0, by decide⟩
    have hIoi0 : Finset.Ioi (⟨0, by decide⟩ : Fin twoTriangleCompleteList.length) =
        {⟨1, by decide⟩} := by
      ext ⟨j, hj⟩
      simp only [Finset.mem_Ioi, Fin.lt_def, Finset.mem_singleton, Fin.ext_iff]
      have hj' : j < 2 := hj
      omega
    have hback0 : backSubstitute twoTriangleFrame 1 twoTriangleCompleteList iVec
        ⟨0, by decide⟩ =
        (frameIncidence twoTriangleFrame 1 (0 : Fin 5) (0 : Fin 2))⁻¹ *
          (iVec 0 - ∑ j ∈ Finset.Ioi (⟨0, by decide⟩ : Fin twoTriangleCompleteList.length),
            frameIncidence twoTriangleFrame 1 twoTriangleCompleteList[j].1 (0 : Fin 2) *
              backSubstitute twoTriangleFrame 1 twoTriangleCompleteList iVec j) :=
      hback
    rw [hIoi0, Finset.sum_singleton] at hback0
    have hback0' : backSubstitute twoTriangleFrame 1 twoTriangleCompleteList iVec
        ⟨0, by decide⟩ =
        (frameIncidence twoTriangleFrame 1 (0 : Fin 5) (0 : Fin 2))⁻¹ *
          (iVec 0 - frameIncidence twoTriangleFrame 1 (4 : Fin 5) (0 : Fin 2) *
            backSubstitute twoTriangleFrame 1 twoTriangleCompleteList iVec
              ⟨1, by decide⟩) :=
      hback0
    rw [hback0', hbs1, hentry 0 0, hentry 0 4]; norm_num [twoTriangleD2, iVec]
  have hbs : backSubstitute twoTriangleFrame 1 twoTriangleCompleteList iVec = ![8, 5] := by
    ext r
    fin_cases r
    · exact hbs0
    · exact hbs1
  have hnot_mem : ∀ c : Fin 5, c ≠ 0 → c ≠ 4 → c ∉ listDownSet twoTriangleCompleteList := by
    intro c hc0 hc4 ⟨p, hp, hp1⟩
    simp only [twoTriangleCompleteList, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact hc0 hp1.symm
    · exact hc4 hp1.symm
  have hsnd_eq : (fun r : Fin twoTriangleCompleteList.length ↦ iVec twoTriangleCompleteList[r].2) =
      iVec := by
    ext r; fin_cases r <;> rfl
  have hhVec : hVec = ![8, 0, 0, 0, 5] := by
    ext c
    change Fin 5 at c
    fin_cases c
    · have hget := discretePotential_getElem (B := twoTriangleFrame) (k := 1)
        (L := twoTriangleCompleteList) hinc hpw iVec ⟨0, by decide⟩
      have hget' : discretePotential twoTriangleFrame 1 twoTriangleCompleteList iVec (0 : Fin 5) =
          backSubstitute twoTriangleFrame 1 twoTriangleCompleteList iVec ⟨0, by decide⟩ := by
        calc discretePotential twoTriangleFrame 1 twoTriangleCompleteList iVec (0 : Fin 5)
            = backSubstitute twoTriangleFrame 1 twoTriangleCompleteList
                (fun r ↦ iVec twoTriangleCompleteList[r].2) ⟨0, by decide⟩ := hget
          _ = backSubstitute twoTriangleFrame 1 twoTriangleCompleteList iVec ⟨0, by decide⟩ :=
              congrArg (fun f ↦ backSubstitute twoTriangleFrame 1 twoTriangleCompleteList f
                ⟨0, by decide⟩) hsnd_eq
      exact hget'.trans hbs0
    · exact discretePotential_of_notMem twoTriangleFrame 1 twoTriangleCompleteList iVec
        (hnot_mem 1 (by decide) (by decide))
    · exact discretePotential_of_notMem twoTriangleFrame 1 twoTriangleCompleteList iVec
        (hnot_mem 2 (by decide) (by decide))
    · exact discretePotential_of_notMem twoTriangleFrame 1 twoTriangleCompleteList iVec
        (hnot_mem 3 (by decide) (by decide))
    · have hget := discretePotential_getElem (B := twoTriangleFrame) (k := 1)
        (L := twoTriangleCompleteList) hinc hpw iVec ⟨1, by decide⟩
      have hget' : discretePotential twoTriangleFrame 1 twoTriangleCompleteList iVec (4 : Fin 5) =
          backSubstitute twoTriangleFrame 1 twoTriangleCompleteList iVec ⟨1, by decide⟩ := by
        calc discretePotential twoTriangleFrame 1 twoTriangleCompleteList iVec (4 : Fin 5)
            = backSubstitute twoTriangleFrame 1 twoTriangleCompleteList
                (fun r ↦ iVec twoTriangleCompleteList[r].2) ⟨1, by decide⟩ := hget
          _ = backSubstitute twoTriangleFrame 1 twoTriangleCompleteList iVec ⟨1, by decide⟩ :=
              congrArg (fun f ↦ backSubstitute twoTriangleFrame 1 twoTriangleCompleteList f
                ⟨1, by decide⟩) hsnd_eq
      exact hget'.trans hbs1
  have hrange : iVec ∈ LinearMap.range Cmat.mulVecLin := by
    refine ⟨![8, 0, 0, 0, 5], ?_⟩
    ext r
    change (coboundaryMatrix twoTriangleFrame 1 *ᵥ ![8, 0, 0, 0, 5]) r = iVec r
    rw [coboundaryMatrix_twoTriangleFrame_deg1]
    change (twoTriangleD2ᵀ *ᵥ ![8, 0, 0, 0, 5]) r = iVec r
    have hmul : twoTriangleD2ᵀ *ᵥ ![8, 0, 0, 0, 5] = ![3, 5] := by
      ext j
      fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, twoTriangleD2]; norm_num
    exact congrFun hmul r
  exact ⟨hinc, hpw, hrank, hU, hbs, hhVec,
    mulVec_discretePotential_of_mem_range hinc hpw hrank hrange⟩

end PlanarWitness

end DiscreteMorse
