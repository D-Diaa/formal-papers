module

public import PaperLib.Analysis.Matrix.CompactSVD

/-!
# Leading Rank Truncation and Exact-Rank Real Singular Value Decompositions

Building on `PaperLib.Analysis.Matrix.CompactSVD`, this module develops leading singular-triple
truncation (`Matrix.CompactSVD.take`) and canonical exact-rank compact singular value
decompositions (`Matrix.canonicalRankSVD`) for real `m × n` matrices, establishing exact matrix
reconstruction for all inner dimensions `A.rank ≤ k ≤ min m n`, strict positivity and monotonicity
of the `A.rank` retained singular values, and sharpness of the rank threshold `A.rank ≤ k`.

## Main declarations

* `Matrix.CompactSVD.take`, `Matrix.CompactSVD.IsCompactSVD.take_isOrthonormalCols_U`,
  `Matrix.CompactSVD.IsCompactSVD.take_isOrthonormalCols_V`: leading `k ≤ r` truncation of a
  compact SVD and preservation of left and right column orthonormality.
* `Matrix.CompactSVD.IsOrderedThinSVD.isCompactSVD_take`, `Matrix.exists_compactSVD_of_rank_le`:
  lossless exact reconstruction when truncating an ordered thin SVD to `k` terms with
  `A.rank ≤ k ≤ min m n`.
* `Matrix.canonicalRankSVD`, `Matrix.canonicalRankSVD_s_eq`,
  `Matrix.isCompactSVD_canonicalRankSVD`, `Matrix.canonicalRankSVD_s_pos`,
  `Matrix.canonicalRankSVD_s_antitone`, `Matrix.exists_pos_compactSVD_rank`: canonical exact-rank
  compact SVD of inner dimension `A.rank` with strictly positive nonincreasing singular values.
* `Matrix.exists_isCompactSVD_take_rank_one_fin_two`,
  `Matrix.exists_not_isCompactSVD_take_of_lt_rank_fin_two`: explicit `Fin 2` non-vacuity and
  rank-threshold sharpness witnesses.
-/

public section

namespace Matrix

/-! ### 1. Leading singular-triple truncation -/

section Take

/-- Truncate a compact SVD of inner rank `r` to its leading `k ≤ r` singular vectors and
singular values. -/
def CompactSVD.take {m n r k : ℕ} (hk : k ≤ r) (D : CompactSVD m n r) : CompactSVD m n k :=
  ⟨D.U.submatrix id (Fin.castLE hk), D.s ∘ Fin.castLE hk, D.V.submatrix id (Fin.castLE hk)⟩

/-- Definitional expansion of `CompactSVD.take`. -/
theorem CompactSVD.take_def {m n r k : ℕ} (hk : k ≤ r) (D : CompactSVD m n r) :
    D.take hk =
      ⟨D.U.submatrix id (Fin.castLE hk), D.s ∘ Fin.castLE hk,
        D.V.submatrix id (Fin.castLE hk)⟩ := by
  rw [take]

@[simp, grind =]
theorem CompactSVD.take_U {m n r k : ℕ} (hk : k ≤ r) (D : CompactSVD m n r) :
    (D.take hk).U = D.U.submatrix id (Fin.castLE hk) := by
  rw [take]

@[simp, grind =]
theorem CompactSVD.take_s {m n r k : ℕ} (hk : k ≤ r) (D : CompactSVD m n r) :
    (D.take hk).s = D.s ∘ Fin.castLE hk := by
  rw [take]

@[simp, grind =]
theorem CompactSVD.take_V {m n r k : ℕ} (hk : k ≤ r) (D : CompactSVD m n r) :
    (D.take hk).V = D.V.submatrix id (Fin.castLE hk) := by
  rw [take]

private lemma isOrthonormalCols_submatrix_castLE {p r k : ℕ} (hk : k ≤ r)
    {Q : Matrix (Fin p) (Fin r) ℝ} (hQ : Q.IsOrthonormalCols) :
    (Q.submatrix id (Fin.castLE hk)).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff] at hQ ⊢
  ext a b
  have hab : (Qᵀ * Q) (Fin.castLE hk a) (Fin.castLE hk b) =
      (1 : Matrix (Fin r) (Fin r) ℝ) (Fin.castLE hk a) (Fin.castLE hk b) :=
    congrFun (congrFun hQ _) _
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
    Matrix.one_apply] at hab ⊢
  simpa only [(Fin.castLE_injective hk).eq_iff] using hab

/-- Taking the leading `k ≤ r` columns preserves left singular vector orthonormality. -/
theorem CompactSVD.IsCompactSVD.take_isOrthonormalCols_U {m n r k : ℕ} (hk : k ≤ r)
    {D : CompactSVD m n r} {A : Matrix (Fin m) (Fin n) ℝ} (h : D.IsCompactSVD A) :
    (D.take hk).U.IsOrthonormalCols :=
  isOrthonormalCols_submatrix_castLE hk h.1

/-- Taking the leading `k ≤ r` columns preserves right singular vector orthonormality. -/
theorem CompactSVD.IsCompactSVD.take_isOrthonormalCols_V {m n r k : ℕ} (hk : k ≤ r)
    {D : CompactSVD m n r} {A : Matrix (Fin m) (Fin n) ℝ} (h : D.IsCompactSVD A) :
    (D.take hk).V.IsOrthonormalCols :=
  isOrthonormalCols_submatrix_castLE hk h.2.1

end Take

/-! ### 2. Lossless rank truncation and canonical exact-rank compact SVD -/

section RankSVD

private lemma rank_le_min {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : A.rank ≤ min m n :=
  le_min (by simpa only [Fintype.card_fin] using A.rank_le_card_height)
    (by simpa only [Fintype.card_fin] using A.rank_le_card_width)

/-- Truncating an ordered thin SVD of `A` to `k` terms with `A.rank ≤ k ≤ min m n` yields a
compact SVD of `A` of inner rank `k`. -/
theorem CompactSVD.IsOrderedThinSVD.isCompactSVD_take {m n k : ℕ}
    {D : CompactSVD m n (min m n)} {A : Matrix (Fin m) (Fin n) ℝ}
    (h : D.IsOrderedThinSVD A) (hrank : A.rank ≤ k) (hk : k ≤ min m n) :
    (D.take hk).IsCompactSVD A := by
  refine ⟨h.1.take_isOrthonormalCols_U hk, h.1.take_isOrthonormalCols_V hk,
    fun i ↦ h.1.2.2.1 _, ?_⟩
  rw [h.1.eq_sum_smul_vecMulVec, CompactSVD.eval_eq_sum_vecMulVec]
  have hzero : ∀ l ∈ (Finset.univ : Finset (Fin (min m n))),
      l ∉ Finset.univ.image (Fin.castLE hk) →
        D.s l • Matrix.vecMulVec (fun i ↦ D.U i l) (fun j ↦ D.V j l) = 0 := by
    intro l _ hl
    have hkl : k ≤ (l : ℕ) := by
      by_contra hlt
      push Not at hlt
      exact hl (Finset.mem_image.mpr ⟨⟨l.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    have hsl0 : D.s l = 0 := by
      have hnpos : ¬ 0 < D.s l := by
        rw [h.singularValues_pos_iff_lt_rank]
        omega
      exact le_antisymm (not_lt.mp hnpos) (h.1.2.2.1 l)
    simp [hsl0]
  rw [← Finset.sum_subset (Finset.subset_univ _) hzero]
  refine (Finset.sum_bij (fun (l : Fin k) _ ↦ Fin.castLE hk l)
    (fun _ _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ _))
    (fun _ _ _ _ heq ↦ Fin.castLE_injective hk heq)
    (fun _ hb ↦ by
      rcases Finset.mem_image.mp hb with ⟨a, _, ha⟩
      exact ⟨a, Finset.mem_univ _, ha⟩)
    (fun _ _ ↦ rfl)).symm

/-- Every real `m × n` matrix admits a compact SVD of any inner rank `k` satisfying
`A.rank ≤ k ≤ min m n`. -/
theorem exists_compactSVD_of_rank_le {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hrank : A.rank ≤ k) (hk : k ≤ min m n) :
    ∃ D : CompactSVD m n k, D.IsCompactSVD A ∧ Antitone D.s :=
  ⟨(canonicalThinSVD A).take hk,
    (isOrderedThinSVD_canonicalThinSVD A).isCompactSVD_take hrank hk,
    fun _ _ hij ↦ (isOrderedThinSVD_canonicalThinSVD A).2 hij⟩

/-- Canonical exact-rank compact SVD of `A`, obtained by keeping the leading `A.rank` singular
triples of `canonicalThinSVD A`. -/
noncomputable def canonicalRankSVD {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    CompactSVD m n A.rank :=
  (canonicalThinSVD A).take (rank_le_min A)

/-- Each singular value of `canonicalRankSVD A` equals the corresponding operator singular value
`(toEuclideanLin A).singularValues i`. -/
theorem canonicalRankSVD_s_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin A.rank) :
    (canonicalRankSVD A).s i = (toEuclideanLin A).singularValues i := by
  simpa [canonicalRankSVD] using
    (isOrderedThinSVD_canonicalThinSVD A).singularValues_eq (Fin.castLE (rank_le_min A) i)

/-- `canonicalRankSVD A` is a compact SVD of `A` of inner rank `A.rank`. -/
theorem isCompactSVD_canonicalRankSVD {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (canonicalRankSVD A).IsCompactSVD A :=
  (isOrderedThinSVD_canonicalThinSVD A).isCompactSVD_take le_rfl (rank_le_min A)

/-- Every singular value retained in `canonicalRankSVD A` is strictly positive. -/
theorem canonicalRankSVD_s_pos {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin A.rank) :
    0 < (canonicalRankSVD A).s i :=
  ((isOrderedThinSVD_canonicalThinSVD A).singularValues_pos_iff_lt_rank
    (Fin.castLE (rank_le_min A) i)).mpr i.2

/-- Singular values of `canonicalRankSVD A` are nonincreasing. -/
theorem canonicalRankSVD_s_antitone {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Antitone (canonicalRankSVD A).s :=
  fun _ _ hij ↦ (isOrderedThinSVD_canonicalThinSVD A).2 hij

/-- Every real `m × n` matrix admits a compact SVD of inner rank `A.rank` whose singular values
are all strictly positive and nonincreasing. -/
theorem exists_pos_compactSVD_rank {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ D : CompactSVD m n A.rank, D.IsCompactSVD A ∧ (∀ i, 0 < D.s i) ∧ Antitone D.s :=
  ⟨canonicalRankSVD A, isCompactSVD_canonicalRankSVD A, canonicalRankSVD_s_pos A,
    canonicalRankSVD_s_antitone A⟩

end RankSVD

/-! ### 3. Explicit non-vacuity and rank-threshold sharpness witnesses on `Fin 2` -/

section Witnesses

/-- Non-vacuity witness for rank truncation (`CompactSVD.IsOrderedThinSVD.isCompactSVD_take`):
on `diag(2, 0) : Matrix (Fin 2) (Fin 2) ℝ` of rank `1`, keeping the leading singular triple yields
a `CompactSVD 2 2 1` with strictly positive singular value `2`. -/
theorem exists_isCompactSVD_take_rank_one_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (D : CompactSVD 2 2 1),
      A.rank = 1 ∧ D.IsCompactSVD A ∧ ∀ i, 0 < D.s i := by
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then (2 : ℝ) else 0
  let s₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 0
  let D₀ : CompactSVD 2 2 2 := ⟨1, s₀, 1⟩
  let Dfull : CompactSVD 2 2 (min 2 2) := D₀.castRank (by simp : (2 : ℕ) = min 2 2)
  have hanti : Antitone Dfull.s := by
    intro ⟨i, hi⟩ ⟨j, hj⟩ hij
    have hi2 : i < 2 := by simpa using hi
    have hj2 : j < 2 := by simpa using hj
    have hij' : i ≤ j := hij
    simp only [Dfull, CompactSVD.castRank_s, Function.comp_apply, D₀]
    interval_cases i <;> interval_cases j <;> simp only [s₀] <;> norm_num
  have hDfull : Dfull.IsOrderedThinSVD A := by
    have hD₀ : D₀.IsCompactSVD A := by
      refine ⟨Matrix.isOrthonormalCols_one, Matrix.isOrthonormalCols_one,
        fun i ↦ by fin_cases i <;> simp [D₀, s₀], ?_⟩
      simp [D₀, CompactSVD.eval_def, A, s₀]
    exact ⟨hD₀.castRank _, hanti⟩
  have hfilt : (Finset.univ.filter fun i : Fin (min 2 2) ↦ 0 < Dfull.s i) = {⟨0, by decide⟩} := by
    ext ⟨i, hi⟩
    have hi2 : i < 2 := by simpa using hi
    interval_cases i <;> simp [Dfull, D₀, s₀]
  have hrank : A.rank = 1 := by
    rw [← hDfull.card_pos_eq_rank, hfilt, Finset.card_singleton]
  exact ⟨A, Dfull.take (by decide : 1 ≤ min 2 2), hrank,
    hDfull.isCompactSVD_take hrank.le (by decide), fun i ↦ by fin_cases i; simp [Dfull, D₀, s₀]⟩

/-- Sharpness of the rank threshold `A.rank ≤ k` in
`CompactSVD.IsOrderedThinSVD.isCompactSVD_take`: for the rank-`2` identity matrix
`1 : Matrix (Fin 2) (Fin 2) ℝ`, truncating an ordered thin SVD to `k = 1 < A.rank` fails to
reconstruct `A`. -/
theorem exists_not_isCompactSVD_take_of_lt_rank_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (D : CompactSVD 2 2 (min 2 2)) (hk : 1 ≤ min 2 2),
      D.IsOrderedThinSVD A ∧ 1 < A.rank ∧ ¬ (D.take hk).IsCompactSVD A := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let D₀ : CompactSVD 2 2 2 := ⟨1, fun _ ↦ 1, 1⟩
  let D : CompactSVD 2 2 (min 2 2) := D₀.castRank (by simp : (2 : ℕ) = min 2 2)
  have hD : D.IsOrderedThinSVD A := by
    have hD₀ : D₀.IsCompactSVD A :=
      ⟨Matrix.isOrthonormalCols_one, Matrix.isOrthonormalCols_one, fun _ ↦ zero_le_one, by
        simp [D₀, CompactSVD.eval_def, A]⟩
    exact ⟨hD₀.castRank _, fun _ _ _ ↦ le_rfl⟩
  have hrank : A.rank = 2 := by
    rw [← hD.card_pos_eq_rank]
    have hfilt : (Finset.univ.filter fun i : Fin (min 2 2) ↦ 0 < D.s i) = Finset.univ := by
      ext ⟨i, hi⟩
      have hi2 : i < 2 := by simpa using hi
      interval_cases i <;> simp [D, D₀]
    simp [hfilt]
  refine ⟨A, D, by decide, hD, by omega, fun htake ↦ ?_⟩
  have h11 : A 1 1 = (D.take (by decide : 1 ≤ min 2 2)).eval 1 1 :=
    congrFun (congrFun htake.2.2.2 1) 1
  simp [A, D, D₀, CompactSVD.take_def] at h11

end Witnesses

end Matrix
