module

public import PaperLib.LinearAlgebra.TensorProduct.TuckerOperator
public import PaperLib.LinearAlgebra.TensorProduct.TensorTrain
public import TauCeti.Analysis.InnerProductSpace.SingularValues
public import TauCeti.Analysis.Matrix.EuclideanLin

import PaperLib.NumericalAnalysis.LinearAlgebra.RankReduction.UnitarySVD

/-!
# Frobenius Error-Truncated SVD, Orthogonal Expansion, and Row Zero-Padding

This module develops Frobenius error-truncated singular value decompositions
(`PaperLib.Matrix.IsFrobTruncatedSVD`), unconditional existence and column-space inclusion,
incremental orthogonal column expansion
(`PaperLib.Matrix.concatCols_isOrthonormalCols_of_isFrobTruncatedSVD`), and row zero-padding
(`PaperLib.Matrix.zeroPadRows`, `PaperLib.Matrix.padPairRows`) inside `namespace PaperLib.Matrix`.

## Main definitions

* `PaperLib.Matrix.frobTruncTailSum`: tail sum of squared singular values beyond rank `r`.
* `PaperLib.Matrix.frobTruncRank`: minimal truncation rank at Frobenius tolerance `tol`.
* `PaperLib.Matrix.IsFrobTruncatedSVD`: Frobenius error-truncated SVD column basis predicate.
* `PaperLib.Matrix.zeroPadRows`, `PaperLib.Matrix.padPairRows`: row zero-padding operators.

## Main results

* `PaperLib.Matrix.exists_isFrobTruncatedSVD`, `PaperLib.Matrix.exists_svd_pair_approx`:
  unconditional existence of one-sided and two-sided Frobenius truncated SVDs.
* `PaperLib.Matrix.frobenius_inner_proj_residual_eq_zero`,
  `PaperLib.Matrix.frobeniusNorm_proj_eq`, `PaperLib.Matrix.sq_frobeniusNorm_sub_proj_eq_sub_sq`:
  orthogonal projection and Pythagorean identities.
* `PaperLib.Matrix.concatCols_mul_transpose`,
  `PaperLib.Matrix.concatCols_isOrthonormalCols_of_orth`,
  `PaperLib.Matrix.concatCols_isOrthonormalCols_of_isFrobTruncatedSVD`: incremental orthogonal
  column expansion.

## References

* Gene H. Golub and Charles F. Van Loan, *Matrix Computations*, 4th ed., Johns Hopkins University
  Press, 2013 (`doi:10.56021/9781421407944`).
* Roger A. Horn and Charles R. Johnson, *Matrix Analysis*, Cambridge University Press, 1985
  (`doi:10.1017/cbo9780511810817`).
* Lars Grasedyck, *Hierarchical Singular Value Decomposition of Tensors*, SIAM J. Matrix Anal.
  Appl. **31** (2010), no. 4, 2029–2054 (`doi:10.1137/090764189`).
-/

public section

open _root_.Matrix
open scoped _root_.Matrix

namespace PaperLib.Matrix

open scoped _root_.Matrix.Norms.Frobenius Kronecker InnerProductSpace

section FrobeniusNormHelpers

private lemma frobenius_norm_sq_eq_sum_sq {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α β ℝ) : ‖A‖ ^ 2 = ∑ i : α, ∑ j : β, (A i j) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]; simp_rw [sq]

private lemma frobenius_norm_transpose_eq {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α β ℝ) : ‖Aᵀ‖ = ‖A‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq]; exact Finset.sum_comm

private lemma frobenius_norm_submatrix_equiv {α α' β β' : Type*} [Fintype α] [Fintype α']
    [Fintype β] [Fintype β'] (e₁ : α' ≃ α) (e₂ : β' ≃ β) (A : Matrix α β ℝ) :
    ‖A.submatrix e₁ e₂‖ = ‖A‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq,
      ← e₁.sum_comp (fun i ↦ ∑ j : β, (A i j) ^ 2)]
    exact Finset.sum_congr rfl fun i _ ↦ e₂.sum_comp (fun j ↦ (A (e₁ i) j) ^ 2)

private lemma isOrthonormalCols_of_mem_unitaryGroup_real {m : ℕ} {U : Matrix (Fin m) (Fin m) ℝ}
    (hU : U ∈ unitaryGroup (Fin m) ℝ) : U.IsOrthonormalCols :=
  isOrthonormalCols_iff.mpr <| by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      mem_unitaryGroup_iff'.mp hU

private lemma isOrthonormalCols_submatrix_castLE_real {p q : ℕ} (hqp : q ≤ p)
    {U : Matrix (Fin p) (Fin p) ℝ} (hU : U ∈ unitaryGroup (Fin p) ℝ) :
    (U.submatrix id (Fin.castLE hqp)).IsOrthonormalCols := by
  rw [isOrthonormalCols_iff]; ext a b
  have hUU : (Uᵀ * U) (Fin.castLE hqp a) (Fin.castLE hqp b) =
      (1 : Matrix (Fin p) (Fin p) ℝ) (Fin.castLE hqp a) (Fin.castLE hqp b) := by
    rw [isOrthonormalCols_iff.mp (isOrthonormalCols_of_mem_unitaryGroup_real hU)]
  simpa only [Matrix.mul_apply, transpose_apply, submatrix_apply, id_eq, Matrix.one_apply,
    Fin.castLE_inj] using hUU

private lemma frobenius_norm_sq_unitary_mul {m n : ℕ} {U : Matrix (Fin m) (Fin m) ℝ}
    {V : Matrix (Fin n) (Fin n) ℝ} (hU : U ∈ unitaryGroup (Fin m) ℝ)
    (hV : V ∈ unitaryGroup (Fin n) ℝ) (M : Matrix (Fin m) (Fin n) ℝ) :
    ‖U * M * Vᵀ‖ ^ 2 = ‖M‖ ^ 2 := by
  rw [Matrix.mul_assoc, (isOrthonormalCols_of_mem_unitaryGroup_real hU).frobenius_norm_mul_left,
    ← frobenius_norm_transpose_eq, transpose_mul, transpose_transpose,
    (isOrthonormalCols_of_mem_unitaryGroup_real hV).frobenius_norm_mul_left,
    frobenius_norm_transpose_eq]

private lemma submatrix_castLE_mul_transpose {p q : ℕ} (hqp : q ≤ p)
    (U : Matrix (Fin p) (Fin p) ℝ) :
    U.submatrix id (Fin.castLE hqp) * (U.submatrix id (Fin.castLE hqp))ᵀ =
      U * diagonal (fun i : Fin p ↦ if i.1 < q then (1 : ℝ) else 0) * Uᵀ := by
  ext i j
  simp only [Matrix.mul_apply, transpose_apply, submatrix_apply, id_eq, diagonal_apply, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ite_mul, zero_mul]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hqp)))]
  · rw [Finset.sum_image fun a _ b _ hab ↦ Fin.castLE_injective hqp hab]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [k.isLt]
  · intro k _ hnot
    have hge : q ≤ k.1 := not_lt.mp fun hlt ↦
      hnot (Finset.mem_image.mpr ⟨⟨k.1, hlt⟩, Finset.mem_univ _, rfl⟩)
    simp [not_lt.mpr hge]

end FrobeniusNormHelpers

section FrobeniusTruncatedSVD

/-- Tail sum `∑_{j ≥ r} σ_j(A) ^ 2` of squared singular values of `A` beyond rank `r`. -/
noncomputable def frobTruncTailSum {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (r : ℕ) : ℝ :=
  ∑ j : Fin (min m n), if r ≤ j.1 then ((toEuclideanLin A).singularValues j) ^ 2 else 0

private lemma frobTruncTailSum_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (r : ℕ) :
    frobTruncTailSum A r =
      ∑ j : Fin (min m n), if r ≤ j.1 then ((toEuclideanLin A).singularValues j) ^ 2 else 0 := rfl

/-- `PaperLib.Matrix.frobTruncTailSum` is nonnegative. -/
theorem frobTruncTailSum_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (r : ℕ) :
    0 ≤ frobTruncTailSum A r := Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity

/-- `PaperLib.Matrix.frobTruncTailSum A r` vanishes when `min m n ≤ r`. -/
theorem frobTruncTailSum_eq_zero_of_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {r : ℕ}
    (hr : min m n ≤ r) : frobTruncTailSum A r = 0 :=
  Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun hle ↦ by omega

@[simp, grind =] theorem frobTruncTailSum_min {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    frobTruncTailSum A (min m n) = 0 := frobTruncTailSum_eq_zero_of_le A le_rfl

/-- `PaperLib.Matrix.frobTruncTailSum A` is antitone in the truncation rank `r`. -/
theorem frobTruncTailSum_antitone {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Antitone (frobTruncTailSum A) := fun _ _ hr ↦
  Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> first | exact le_rfl | positivity | omega

/-- Splitting one term off the head of `PaperLib.Matrix.frobTruncTailSum`. -/
theorem frobTruncTailSum_eq_add_succ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {r : ℕ}
    (hr : r < min m n) :
    frobTruncTailSum A r =
      ((toEuclideanLin A).singularValues r) ^ 2 + frobTruncTailSum A (r + 1) := by
  let rfin : Fin (min m n) := ⟨r, hr⟩
  rw [frobTruncTailSum_def, frobTruncTailSum_def,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ rfin),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ rfin)]
  simp only [rfin, le_refl, ↓reduceIte, Nat.add_one_le_iff, lt_irrefl, zero_add]
  congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hne : j.1 ≠ r := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
  split_ifs <;> first | rfl | omega

@[simp, grind =] theorem frobTruncTailSum_rank {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    frobTruncTailSum A A.rank = 0 :=
  Finset.sum_eq_zero fun j _ ↦ by
    split_ifs with hle
    · simp [(toEuclideanLin A).singularValues_eq_zero_iff_le_finrank_range.mpr
        (rank_eq_finrank_range_toEuclideanLin (A := A) ▸ hle)]
    · rfl

private lemma rectDiagMatrix_tail_sq_trace {m n r : ℕ} (σ : Fin (min m n) → ℝ) :
    let D := diagonal fun i : Fin m ↦ if i.1 < r then (0 : ℝ) else 1
    ((D * rectDiagMatrix σ) * (D * rectDiagMatrix σ)ᵀ).trace =
      ∑ j : Fin (min m n), if r ≤ j.1 then σ j ^ 2 else 0 := by
  intro D
  rw [show (D * rectDiagMatrix σ) * (D * rectDiagMatrix σ)ᵀ =
      D * (rectDiagMatrix σ * (rectDiagMatrix σ)ᴴ) * D by
    rw [transpose_mul, conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc,
      Matrix.mul_assoc, diagonal_transpose, Matrix.mul_assoc],
    rectDiagMatrix_mul_conjTranspose, trace]
  have hdiag : ∀ i : Fin m,
      (D * diagonal (fun i : Fin m ↦
          if h : i.1 < min m n then σ ⟨i.1, h⟩ * star (σ ⟨i.1, h⟩) else 0) * D).diag i =
        if h : i.1 < min m n then (if r ≤ i.1 then σ ⟨i.1, h⟩ ^ 2 else 0) else 0 := by
    intro i; simp only [diag_apply, diagonal_mul_diagonal, diagonal_apply, ↓reduceIte, D]
    by_cases hmin : i.1 < min m n
    · rw [dite_eq_left hmin, dite_eq_left hmin]
      by_cases hi : i.1 < r
      · simp [hi, show ¬ r ≤ i.1 by omega]
      · simp [hi, show r ≤ i.1 by omega, sq]
    · rw [dite_eq_right hmin, dite_eq_right hmin]; simp
  change (∑ i : Fin m, _) = _; simp_rw [hdiag]
  have hm : min m n ≤ m := min_le_left m n
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hm)))]
  · rw [Finset.sum_image fun a _ b _ hab ↦ Fin.castLE_injective hm hab]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [j.isLt]
  · intro i _ hnot
    have hge : min m n ≤ i.1 := not_lt.mp fun hlt ↦
      hnot (Finset.mem_image.mpr ⟨⟨i.1, hlt⟩, Finset.mem_univ _, rfl⟩)
    rw [dite_eq_right (not_lt.mpr hge)]

private lemma frobenius_norm_sq_sub_proj_of_isUnitaryFullSVD {m n r : ℕ} (hr : r ≤ min m n)
    {A : Matrix (Fin m) (Fin n) ℝ} {Ufull : unitaryGroup (Fin m) ℝ}
    {σ : Fin (min m n) → ℝ} {Vfull : unitaryGroup (Fin n) ℝ}
    (hsvd : IsUnitaryFullSVD A Ufull σ Vfull) :
    let U := Ufull.1.submatrix id (Fin.castLE (hr.trans (min_le_left m n)))
    let V := Vfull.1.submatrix id (Fin.castLE (hr.trans (min_le_right m n)))
    ‖(1 - U * Uᵀ) * A‖ ^ 2 = frobTruncTailSum A r ∧
      ‖A - U * (Uᵀ * A * V) * Vᵀ‖ ^ 2 = frobTruncTailSum A r := by
  intro U V
  have hA : A = Ufull.1 * rectDiagMatrix σ * Vfull.1ᵀ := by
    simpa [conjTranspose_eq_transpose_of_trivial] using
      ((isUnitaryFullSVD_def A Ufull σ Vfull).mp hsvd).2.2
  have hσ := singularValues_eq_of_isUnitaryFullSVD hsvd
  have hUU : Ufull.1ᵀ * Ufull.1 = 1 :=
    isOrthonormalCols_iff.mp (isOrthonormalCols_of_mem_unitaryGroup_real Ufull.2)
  have hVV : Vfull.1ᵀ * Vfull.1 = 1 :=
    isOrthonormalCols_iff.mp (isOrthonormalCols_of_mem_unitaryGroup_real Vfull.2)
  let D_m := diagonal fun i : Fin m ↦ if i.1 < r then (1 : ℝ) else 0
  let D_n := diagonal fun i : Fin n ↦ if i.1 < r then (1 : ℝ) else 0
  let D_t := diagonal fun i : Fin m ↦ if i.1 < r then (0 : ℝ) else 1
  have hUm : U * Uᵀ = Ufull.1 * D_m * Ufull.1ᵀ :=
    submatrix_castLE_mul_transpose (hr.trans (min_le_left m n)) Ufull.1
  have hVn : V * Vᵀ = Vfull.1 * D_n * Vfull.1ᵀ :=
    submatrix_castLE_mul_transpose (hr.trans (min_le_right m n)) Vfull.1
  have hDsum : (1 : Matrix (Fin m) (Fin m) ℝ) - D_m = D_t := by
    ext i j; by_cases hij : i = j
    · subst hij; by_cases h : i.1 < r <;> simp [D_m, D_t, h]
    · simp [D_m, D_t, hij]
  have hp1 : (1 - U * Uᵀ) * A = Ufull.1 * (D_t * rectDiagMatrix σ) * Vfull.1ᵀ := by
    have h1U : (1 - U * Uᵀ) * Ufull.1 = Ufull.1 * D_t := by
      rw [Matrix.sub_mul, Matrix.one_mul, hUm, Matrix.mul_assoc, Matrix.mul_assoc, hUU,
        Matrix.mul_one, ← hDsum, Matrix.mul_sub, Matrix.mul_one]
    rw [hA]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (1 - U * Uᵀ) Ufull.1 _, h1U, Matrix.mul_assoc]
  have hp2 : A - U * (Uᵀ * A * V) * Vᵀ = (1 - U * Uᵀ) * A := by
    have hhead : D_m * rectDiagMatrix σ * D_n = D_m * rectDiagMatrix σ := by
      ext i j; simp only [Matrix.mul_apply, diagonal_apply, mul_ite, mul_zero, mul_one,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ite_mul, zero_mul, one_mul,
        rectDiagMatrix_apply, D_m, D_n]
      by_cases hij : (i : ℕ) = (j : ℕ)
      · have hj : j.1 < r ↔ i.1 < r := by omega
        by_cases hi : i.1 < r
        · simp [hij, hj.mpr hi]
        · simp [hij, show ¬ j.1 < r from fun h ↦ hi (hj.mp h)]
      · simp [hij]
    have hUV : U * (Uᵀ * A * V) * Vᵀ = (U * Uᵀ) * A := by
      calc U * (Uᵀ * A * V) * Vᵀ = (U * Uᵀ) * A * (V * Vᵀ) := by simp only [Matrix.mul_assoc]
        _ = Ufull.1 * D_m * (Ufull.1ᵀ * Ufull.1) * rectDiagMatrix σ *
              (Vfull.1ᵀ * Vfull.1) * D_n * Vfull.1ᵀ := by
            rw [hUm, hVn, hA]; simp only [Matrix.mul_assoc]
        _ = Ufull.1 * (D_m * rectDiagMatrix σ * D_n) * Vfull.1ᵀ := by
            rw [hUU, hVV, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (U * Uᵀ) * A := by
            rw [hhead, hUm, hA]; simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc Ufull.1ᵀ Ufull.1 _, hUU, Matrix.one_mul]
    rw [hUV, Matrix.sub_mul, Matrix.one_mul]
  have hnorm : ‖(1 - U * Uᵀ) * A‖ ^ 2 = frobTruncTailSum A r := by
    rw [hp1, frobenius_norm_sq_unitary_mul Ufull.2 Vfull.2, ← real_inner_self_eq_norm_sq,
      frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial,
      trace_mul_comm, rectDiagMatrix_tail_sq_trace, frobTruncTailSum_def]
    exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> [rw [hσ j]; rfl]
  exact ⟨hnorm, hp2.symm ▸ hnorm⟩

@[simp, grind =] theorem frobTruncTailSum_zero_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    frobTruncTailSum A 0 = ‖A‖ ^ 2 := by
  obtain ⟨Ufull, Vfull, σ, hsvd, -⟩ := exists_unitary_full_svd A
  have h := (frobenius_norm_sq_sub_proj_of_isUnitaryFullSVD (Nat.zero_le _) hsvd).1
  have hU0 : (Ufull.1.submatrix id (Fin.castLE ((Nat.zero_le _).trans (min_le_left m n)))) *
      (Ufull.1.submatrix id (Fin.castLE ((Nat.zero_le _).trans (min_le_left m n))))ᵀ = 0 := by
    ext i j; simp [Matrix.mul_apply]
  rw [hU0, sub_zero, Matrix.one_mul] at h; exact h.symm

/-- Minimal truncation rank `r ≤ min m n` with `frobTruncTailSum A r ≤ tol ^ 2`. -/
noncomputable def frobTruncRank {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (tol : ℝ) : ℕ :=
  @Nat.find (fun r ↦ r ≤ min m n ∧ frobTruncTailSum A r ≤ tol ^ 2) (Classical.decPred _)
    ⟨min m n, le_rfl, by rw [frobTruncTailSum_min]; exact sq_nonneg tol⟩

/-- `PaperLib.Matrix.frobTruncRank A tol` never exceeds `min m n`. -/
theorem frobTruncRank_le_min {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (tol : ℝ) :
    frobTruncRank A tol ≤ min m n :=
  (@Nat.find_spec (fun r ↦ r ≤ min m n ∧ frobTruncTailSum A r ≤ tol ^ 2)
    (Classical.decPred _) _).1

/-- The Frobenius tail sum at `frobTruncRank A tol` is at most `tol ^ 2`. -/
theorem frobTruncTailSum_frobTruncRank_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (tol : ℝ) :
    frobTruncTailSum A (frobTruncRank A tol) ≤ tol ^ 2 :=
  (@Nat.find_spec (fun r ↦ r ≤ min m n ∧ frobTruncTailSum A r ≤ tol ^ 2)
    (Classical.decPred _) _).2

/-- Any rank strictly below `frobTruncRank A tol` has Frobenius tail sum exceeding `tol ^ 2`. -/
theorem lt_frobTruncTailSum_of_lt_frobTruncRank {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (tol : ℝ) {r : ℕ} (hr : r < frobTruncRank A tol) : tol ^ 2 < frobTruncTailSum A r :=
  not_le.mp fun htail ↦ @Nat.find_min (fun s ↦ s ≤ min m n ∧ frobTruncTailSum A s ≤ tol ^ 2)
    (Classical.decPred _) _ r hr ⟨(Nat.le_of_lt hr).trans (frobTruncRank_le_min A tol), htail⟩

/-- `frobTruncRank A tol ≤ r` if and only if `frobTruncTailSum A r ≤ tol ^ 2`. -/
theorem frobTruncRank_le_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (tol : ℝ) (r : ℕ) :
    frobTruncRank A tol ≤ r ↔ frobTruncTailSum A r ≤ tol ^ 2 := by
  refine ⟨fun hr ↦ (frobTruncTailSum_antitone A hr).trans (frobTruncTailSum_frobTruncRank_le A tol),
    fun htail ↦ ?_⟩
  by_cases hmin : min m n ≤ r
  · exact (frobTruncRank_le_min A tol).trans hmin
  · exact @Nat.find_min' (fun s ↦ s ≤ min m n ∧ frobTruncTailSum A s ≤ tol ^ 2)
      (Classical.decPred _) _ r ⟨(not_le.mp hmin).le, htail⟩

/-- `r < frobTruncRank A tol` if and only if `tol ^ 2 < frobTruncTailSum A r`. -/
theorem lt_frobTruncRank_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (tol : ℝ) (r : ℕ) :
    r < frobTruncRank A tol ↔ tol ^ 2 < frobTruncTailSum A r := by
  rw [← not_le, ← not_le, frobTruncRank_le_iff]

/-- `frobTruncRank A tol` never exceeds `A.rank`. -/
theorem frobTruncRank_le_rank {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (tol : ℝ) :
    frobTruncRank A tol ≤ A.rank := by
  rw [frobTruncRank_le_iff, frobTruncTailSum_rank]; exact sq_nonneg tol

/-- Every singular value indexed below `frobTruncRank A tol` is strictly positive. -/
theorem singularValues_pos_of_lt_frobTruncRank {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {tol : ℝ} {j : ℕ} (hj : j < frobTruncRank A tol) :
    0 < (toEuclideanLin A).singularValues j := by
  let r₀ := frobTruncRank A tol - 1
  have hr₀_lt : r₀ < frobTruncRank A tol := by omega
  have hgt := lt_frobTruncTailSum_of_lt_frobTruncRank A tol hr₀_lt
  have hle := (show r₀ + 1 = frobTruncRank A tol by omega) ▸ frobTruncTailSum_frobTruncRank_le A tol
  rw [frobTruncTailSum_eq_add_succ A (lt_of_lt_of_le hr₀_lt (frobTruncRank_le_min A tol))] at hgt
  have hsq : 0 < ((toEuclideanLin A).singularValues r₀) ^ 2 := by linarith
  have hpos : 0 < (toEuclideanLin A).singularValues r₀ := by
    by_contra hle0
    rw [le_antisymm (not_lt.mp hle0) (LinearMap.singularValues_nonneg _ _),
      zero_pow two_ne_zero] at hsq
    exact lt_irrefl _ hsq
  exact lt_of_lt_of_le hpos ((toEuclideanLin A).singularValues_antitone (by omega))

/-- Predicate asserting that `U : Matrix (Fin m) (Fin r) ℝ` is a Frobenius error-truncated SVD
column basis of `A` at tolerance `tol`. -/
def IsFrobTruncatedSVD {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (tol : ℝ) {r : ℕ}
    (U : Matrix (Fin m) (Fin r) ℝ) : Prop :=
  0 ≤ tol ∧ r = frobTruncRank A tol ∧ U.IsOrthonormalCols ∧
    ‖(1 - U * Uᵀ) * A‖ ≤ tol ∧
    ∀ {k : ℕ} (W : Matrix (Fin m) (Fin k) ℝ), Wᵀ * A = 0 → Wᵀ * U = 0

/-- Characterization of `PaperLib.Matrix.IsFrobTruncatedSVD` with explicit `Uᵀ * U = 1`. -/
@[grind =] theorem isFrobTruncatedSVD_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {tol : ℝ} {r : ℕ} {U : Matrix (Fin m) (Fin r) ℝ} :
    IsFrobTruncatedSVD A tol U ↔
      0 ≤ tol ∧ r = frobTruncRank A tol ∧ Uᵀ * U = 1 ∧
        ‖(1 - U * Uᵀ) * A‖ ≤ tol ∧
        ∀ {k : ℕ} (W : Matrix (Fin m) (Fin k) ℝ), Wᵀ * A = 0 → Wᵀ * U = 0 := by
  simp only [IsFrobTruncatedSVD, isOrthonormalCols_iff]

/-- Nonnegativity of tolerance in `PaperLib.Matrix.IsFrobTruncatedSVD`. -/
theorem IsFrobTruncatedSVD.nonneg_tol {m n r : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {tol : ℝ}
    {U : Matrix (Fin m) (Fin r) ℝ} (h : IsFrobTruncatedSVD A tol U) : 0 ≤ tol := h.1

/-- Minimal truncation rank equality in `PaperLib.Matrix.IsFrobTruncatedSVD`. -/
theorem IsFrobTruncatedSVD.eq_frobTruncRank {m n r : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {tol : ℝ}
    {U : Matrix (Fin m) (Fin r) ℝ} (h : IsFrobTruncatedSVD A tol U) : r = frobTruncRank A tol :=
  h.2.1

/-- Column orthonormality of `U` in `PaperLib.Matrix.IsFrobTruncatedSVD`. -/
theorem IsFrobTruncatedSVD.isOrthonormalCols {m n r : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {tol : ℝ} {U : Matrix (Fin m) (Fin r) ℝ} (h : IsFrobTruncatedSVD A tol U) :
    U.IsOrthonormalCols := h.2.2.1

/-- Frobenius projection residual bound in `PaperLib.Matrix.IsFrobTruncatedSVD`. -/
theorem IsFrobTruncatedSVD.norm_residual_le {m n r : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {tol : ℝ}
    {U : Matrix (Fin m) (Fin r) ℝ} (h : IsFrobTruncatedSVD A tol U) :
    ‖(1 - U * Uᵀ) * A‖ ≤ tol := h.2.2.2.1

/-- Subspace inclusion `range(U) ⊆ range(A)` in orthogonal form. -/
theorem IsFrobTruncatedSVD.orth_of_transpose_mul_eq_zero {m n r : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {tol : ℝ} {U : Matrix (Fin m) (Fin r) ℝ}
    (h : IsFrobTruncatedSVD A tol U) {k : ℕ} {W : Matrix (Fin m) (Fin k) ℝ}
    (hW : Wᵀ * A = 0) : Wᵀ * U = 0 := h.2.2.2.2 W hW

end FrobeniusTruncatedSVD

section ProjectionIdentities

/-- Orthogonality of the projection `U * (Uᵀ * A)` and residual `(1 - U * Uᵀ) * A`. -/
theorem frobenius_inner_proj_residual_eq_zero {m n r : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [Fintype r] [DecidableEq r] {U : Matrix m r ℝ} (hU : U.IsOrthonormalCols)
    (A : Matrix m n ℝ) : ⟪U * (Uᵀ * A), (1 - U * Uᵀ) * A⟫_ℝ = 0 := by
  rw [frobenius_inner_mul_left_adj, ← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one,
    ← Matrix.mul_assoc, isOrthonormalCols_iff.mp hU, Matrix.one_mul, sub_self,
    Matrix.zero_mul, inner_zero_right]

/-- Frobenius norm preservation under left multiplication by an orthonormal-column matrix. -/
theorem frobeniusNorm_proj_eq {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq r] {U : Matrix m r ℝ} (hU : U.IsOrthonormalCols) (A : Matrix m n ℝ) :
    ‖U * (Uᵀ * A)‖ = ‖Uᵀ * A‖ := hU.frobenius_norm_mul_left (Uᵀ * A)

/-- Pythagorean identity `‖(1 - U * Uᵀ) * A‖ ^ 2 = ‖A‖ ^ 2 - ‖Uᵀ * A‖ ^ 2`. -/
theorem sq_frobeniusNorm_sub_proj_eq_sub_sq {m n r : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [Fintype r] [DecidableEq r] {U : Matrix m r ℝ} (hU : U.IsOrthonormalCols)
    (A : Matrix m n ℝ) : ‖(1 - U * Uᵀ) * A‖ ^ 2 = ‖A‖ ^ 2 - ‖Uᵀ * A‖ ^ 2 := by
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hU.frobenius_norm_sq_sub_mul A (Uᵀ * A),
    sub_self, norm_zero, zero_pow two_ne_zero, zero_add]

end ProjectionIdentities

section ExistenceAndIncremental

/-- **Existence of Frobenius error-truncated SVD** for any `A` and `0 ≤ tol`. -/
theorem exists_isFrobTruncatedSVD {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {tol : ℝ}
    (htol : 0 ≤ tol) :
    ∃ U : Matrix (Fin m) (Fin (frobTruncRank A tol)) ℝ, IsFrobTruncatedSVD A tol U := by
  obtain ⟨Ufull, Vfull, σ, hsvd, hσ⟩ := exists_unitary_full_svd A
  have hr := frobTruncRank_le_min A tol
  have hrm := hr.trans (min_le_left m n); have hrn := hr.trans (min_le_right m n)
  let U := Ufull.1.submatrix id (Fin.castLE hrm)
  have hU := isOrthonormalCols_submatrix_castLE_real hrm Ufull.2
  have hres : ‖(1 - U * Uᵀ) * A‖ ≤ tol := (sq_le_sq₀ (norm_nonneg _) htol).mp <|
    (frobenius_norm_sq_sub_proj_of_isUnitaryFullSVD hr hsvd).1.symm ▸
      frobTruncTailSum_frobTruncRank_le A tol
  have hA := ((isUnitaryFullSVD_def A Ufull σ Vfull).mp hsvd).2.2
  have hVfull := isOrthonormalCols_of_mem_unitaryGroup_real Vfull.2
  let V := Vfull.1.submatrix id (Fin.castLE hrn)
  let Dinv : Matrix (Fin (frobTruncRank A tol)) (Fin (frobTruncRank A tol)) ℝ :=
    diagonal fun j ↦ (σ (Fin.castLE hr j))⁻¹
  have hAZ : A * (V * Dinv) = U := by
    have hVV : Vfull.1ᵀ * V = Matrix.of fun (a : Fin n) (b : Fin (frobTruncRank A tol)) ↦
        if a.1 = b.1 then (1 : ℝ) else 0 := by
      ext a b
      have hVV' : (Vfull.1ᵀ * Vfull.1) a (Fin.castLE hrn b) =
          (1 : Matrix (Fin n) (Fin n) ℝ) a (Fin.castLE hrn b) := by
        rw [isOrthonormalCols_iff.mp hVfull]
      simpa only [Matrix.mul_apply, transpose_apply, V, submatrix_apply, id_eq, Matrix.one_apply,
        Fin.ext_iff, Fin.val_castLE, Matrix.of_apply] using hVV'
    have hSD : rectDiagMatrix (fun i ↦ (σ i : ℝ)) * (Vfull.1ᵀ * V) * Dinv =
        Matrix.of fun (a : Fin m) (b : Fin (frobTruncRank A tol)) ↦
          if a.1 = b.1 then (1 : ℝ) else 0 := by
      ext a b; rw [Matrix.mul_diagonal, Matrix.mul_apply, hVV]
      simp only [Matrix.of_apply, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single (Fin.castLE hrn b)]
      · simp only [Fin.val_castLE, ↓reduceIte, rectDiagMatrix_apply]
        by_cases hab : a.1 = b.1
        · simp only [hab, ↓reduceDIte, ↓reduceIte]
          have hσpos : 0 < σ (Fin.castLE hr b) :=
            (hσ _).symm ▸ singularValues_pos_of_lt_frobTruncRank b.isLt
          exact mul_inv_cancel₀ hσpos.ne'
        · simp [hab]
      · intro c _ hcb; simp [show c.1 ≠ b.1 from fun h ↦ hcb (Fin.ext h)]
      · intro h; exact absurd (Finset.mem_univ _) h
    calc A * (V * Dinv)
        = (Ufull.1 * rectDiagMatrix σ * Vfull.1ᴴ) * (V * Dinv) :=
          congrArg (· * (V * Dinv)) hA
      _ = Ufull.1 * (rectDiagMatrix σ * (Vfull.1ᵀ * V) * Dinv) := by
          rw [conjTranspose_eq_transpose_of_trivial]
          simp only [Matrix.mul_assoc]
      _ = Ufull.1 * (Matrix.of fun (a : Fin m) (b : Fin (frobTruncRank A tol)) ↦
            if a.1 = b.1 then (1 : ℝ) else 0) := by rw [hSD]
      _ = U := by
          ext i b; rw [Matrix.mul_apply]; simp only [Matrix.of_apply, mul_ite, mul_one, mul_zero]
          rw [Finset.sum_eq_single (Fin.castLE hrm b)]
          · simp [U]
          · intro c _ hcb; simp [show c.1 ≠ b.1 from fun h ↦ hcb (Fin.ext h)]
          · intro h; exact absurd (Finset.mem_univ _) h
  exact ⟨U, htol, rfl, hU, hres, fun W hW ↦ by rw [← hAZ, ← Matrix.mul_assoc, hW, Matrix.zero_mul]⟩

/-- Existence of a two-sided orthonormal Frobenius error-truncated SVD pair `(UL, UR)` for a matrix
`M : Matrix α₁ α₂ ℝ` at tolerance `tol ≥ 0`. -/
theorem exists_svd_pair_approx {α₁ α₂ : Type*} [Fintype α₁] [Fintype α₂]
    (M : Matrix α₁ α₂ ℝ) {tol : ℝ} (htol : 0 ≤ tol) :
    ∃ (rk : ℕ) (UL : Matrix α₁ (Fin rk) ℝ) (UR : Matrix α₂ (Fin rk) ℝ),
      UL.IsOrthonormalCols ∧ UR.IsOrthonormalCols ∧ ‖M - UL * (ULᵀ * M * UR) * URᵀ‖ ≤ tol := by
  let eL := Fintype.equivFin α₁; let eR := Fintype.equivFin α₂
  let M_flat := M.submatrix eL.symm eR.symm
  obtain ⟨Ufull, Vfull, σ, hsvd, -⟩ := exists_unitary_full_svd M_flat
  let rk := frobTruncRank M_flat tol; have hrk := frobTruncRank_le_min M_flat tol
  let U_flat := Ufull.1.submatrix id (Fin.castLE (hrk.trans (min_le_left _ _)))
  let V_flat := Vfull.1.submatrix id (Fin.castLE (hrk.trans (min_le_right _ _)))
  let UL := U_flat.submatrix eL id; let UR := V_flat.submatrix eR id
  have hUL : UL.IsOrthonormalCols :=
    (isOrthonormalCols_submatrix_castLE_real (hrk.trans (min_le_left _ _))
      Ufull.2).submatrix_left eL
  have hUR : UR.IsOrthonormalCols :=
    (isOrthonormalCols_submatrix_castLE_real (hrk.trans (min_le_right _ _))
      Vfull.2).submatrix_left eR
  have hcore : ULᵀ * M * UR = U_flatᵀ * M_flat * V_flat := by
    ext k₁ k₂; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      UL, UR, M_flat]
    rw [← eR.sum_comp]; refine Finset.sum_congr rfl fun b _ ↦ ?_; congr 1
    rw [← eL.sum_comp]; refine Finset.sum_congr rfl fun a _ ↦ ?_; simp [eL, eR]
  have hsub : M - UL * (ULᵀ * M * UR) * URᵀ =
      (M_flat - U_flat * (U_flatᵀ * M_flat * V_flat) * V_flatᵀ).submatrix eL eR := by
    rw [hcore]; ext p q
    simp [Matrix.sub_apply, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply,
      UL, UR, M_flat]
  refine ⟨rk, UL, UR, hUL, hUR, (sq_le_sq₀ (norm_nonneg _) htol).mp ?_⟩
  rw [hsub, frobenius_norm_submatrix_equiv eL eR,
    (frobenius_norm_sq_sub_proj_of_isUnitaryFullSVD hrk hsvd).2]
  exact frobTruncTailSum_frobTruncRank_le M_flat tol

/-- Outer-product sum decomposition for `[U₁ | U₂] * [U₁ | U₂]ᵀ`. -/
theorem concatCols_mul_transpose {m r₁ r₂ : ℕ} {R : Type*} [Semiring R]
    (U₁ : Matrix (Fin m) (Fin r₁) R) (U₂ : Matrix (Fin m) (Fin r₂) R) :
    concatCols U₁ U₂ * (concatCols U₁ U₂)ᵀ = U₁ * U₁ᵀ + U₂ * U₂ᵀ := by
  ext i j; simp only [Matrix.mul_apply, Matrix.add_apply, transpose_apply]; rw [Fin.sum_univ_add]
  congr 1 <;> exact Finset.sum_congr rfl fun k _ ↦ by simp

/-- Column concatenation `[U₁ | U₂]` of mutually orthogonal orthonormal-column matrices has
orthonormal columns. -/
theorem concatCols_isOrthonormalCols_of_orth {m r₁ r₂ : ℕ} {R : Type*} [CommSemiring R]
    {U₁ : Matrix (Fin m) (Fin r₁) R} {U₂ : Matrix (Fin m) (Fin r₂) R}
    (h₁ : U₁.IsOrthonormalCols) (h₂ : U₂.IsOrthonormalCols) (horth : U₁ᵀ * U₂ = 0) :
    (concatCols U₁ U₂).IsOrthonormalCols := by
  rw [isOrthonormalCols_iff]; ext ⟨a, ha_lt⟩ ⟨b, hb_lt⟩
  rw [Matrix.mul_apply]; simp only [transpose_apply]
  by_cases ha1 : a < r₁ <;> by_cases hb1 : b < r₁
  · rw [show (∑ k, concatCols U₁ U₂ k ⟨a, ha_lt⟩ * concatCols U₁ U₂ k ⟨b, hb_lt⟩) =
        (U₁ᵀ * U₁) ⟨a, ha1⟩ ⟨b, hb1⟩ from by
      rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [concatCols_apply_lt U₁ U₂ k ha1, concatCols_apply_lt U₁ U₂ k hb1, transpose_apply],
      isOrthonormalCols_iff.mp h₁]; simp [Matrix.one_apply, Fin.ext_iff]
  · rw [show (∑ k, concatCols U₁ U₂ k ⟨a, ha_lt⟩ * concatCols U₁ U₂ k ⟨b, hb_lt⟩) =
        (U₁ᵀ * U₂) ⟨a, ha1⟩ ⟨b - r₁, by omega⟩ from by
      rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [concatCols_apply_lt U₁ U₂ k ha1, concatCols_apply_ge U₁ U₂ k (not_lt.mp hb1),
        transpose_apply],
      horth, Matrix.zero_apply, Matrix.one_apply_ne (by simp [Fin.ext_iff]; omega)]
  · rw [show (∑ k, concatCols U₁ U₂ k ⟨a, ha_lt⟩ * concatCols U₁ U₂ k ⟨b, hb_lt⟩) =
        (U₁ᵀ * U₂) ⟨b, hb1⟩ ⟨a - r₁, by omega⟩ from by
      rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [concatCols_apply_ge U₁ U₂ k (not_lt.mp ha1), concatCols_apply_lt U₁ U₂ k hb1,
        transpose_apply, mul_comm],
      horth, Matrix.zero_apply, Matrix.one_apply_ne (by simp [Fin.ext_iff]; omega)]
  · rw [show (∑ k, concatCols U₁ U₂ k ⟨a, ha_lt⟩ * concatCols U₁ U₂ k ⟨b, hb_lt⟩) =
        (U₂ᵀ * U₂) ⟨a - r₁, by omega⟩ ⟨b - r₁, by omega⟩ from by
      rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [concatCols_apply_ge U₁ U₂ k (not_lt.mp ha1),
        concatCols_apply_ge U₁ U₂ k (not_lt.mp hb1), transpose_apply],
      isOrthonormalCols_iff.mp h₂]
    simp [Matrix.one_apply, show (⟨a, ha_lt⟩ : Fin (r₁ + r₂)) = ⟨b, hb_lt⟩ ↔
      (⟨a - r₁, by omega⟩ : Fin r₂) = ⟨b - r₁, by omega⟩ by simp [Fin.ext_iff]; omega]

/-- **Incremental orthogonal column expansion**: expanding `U_old` by a Frobenius error-truncated
SVD `U_R` of the orthogonal residual `(1 - U_old * U_oldᵀ) * A` preserves orthonormality and
bounds the expanded residual by `tol`. -/
theorem concatCols_isOrthonormalCols_of_isFrobTruncatedSVD {m n r_old r_R : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {tol : ℝ}
    {U_old : Matrix (Fin m) (Fin r_old) ℝ} {U_R : Matrix (Fin m) (Fin r_R) ℝ}
    (hU : U_old.IsOrthonormalCols)
    (hR : IsFrobTruncatedSVD ((1 - U_old * U_oldᵀ) * A) tol U_R) :
    U_oldᵀ * U_R = 0 ∧ (concatCols U_old U_R).IsOrthonormalCols ∧
      (1 - concatCols U_old U_R * (concatCols U_old U_R)ᵀ) * A =
        (1 - U_R * U_Rᵀ) * ((1 - U_old * U_oldᵀ) * A) ∧
      ‖(1 - concatCols U_old U_R * (concatCols U_old U_R)ᵀ) * A‖ ≤ tol := by
  have horth : U_oldᵀ * U_R = 0 := hR.orth_of_transpose_mul_eq_zero <| by
    rw [← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
      isOrthonormalCols_iff.mp hU, Matrix.one_mul, sub_self, Matrix.zero_mul]
  have hUR_old : U_Rᵀ * U_old = 0 := by
    simpa [Matrix.transpose_mul] using congrArg Matrix.transpose horth
  have hproj : (1 - concatCols U_old U_R * (concatCols U_old U_R)ᵀ) * A =
      (1 - U_R * U_Rᵀ) * ((1 - U_old * U_oldᵀ) * A) := by
    rw [concatCols_mul_transpose, ← Matrix.mul_assoc]; congr 1
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc U_R,
      ← Matrix.mul_assoc U_Rᵀ U_old, hUR_old, Matrix.zero_mul, Matrix.mul_zero, sub_zero]; abel
  refine ⟨horth, concatCols_isOrthonormalCols_of_orth hU hR.isOrthonormalCols horth, hproj,
    hproj ▸ hR.norm_residual_le⟩

/-- Zero-pad rows of `M : Matrix (Fin a) (Fin c) R` to `Matrix (Fin (a + da)) (Fin c) R`. -/
def zeroPadRows {a da c : ℕ} {R : Type*} [Zero R] (M : Matrix (Fin a) (Fin c) R) :
    Matrix (Fin (a + da)) (Fin c) R :=
  Matrix.of fun i j ↦ if h : i.1 < a then M ⟨i.1, h⟩ j else 0

/-- Entry formula for `PaperLib.Matrix.zeroPadRows`. -/
@[grind =] theorem zeroPadRows_apply {a da c : ℕ} {R : Type*} [Zero R]
    (M : Matrix (Fin a) (Fin c) R) (i : Fin (a + da)) (j : Fin c) :
    zeroPadRows (da := da) M i j = if h : i.1 < a then M ⟨i.1, h⟩ j else 0 := by
  simp only [zeroPadRows, Matrix.of_apply]

/-- Zero-padding rows preserves Gram inner products `Mᵀ * N`. -/
theorem zeroPadRows_transpose_mul_zeroPadRows {a da c₁ c₂ : ℕ} {R : Type*} [Semiring R]
    (M : Matrix (Fin a) (Fin c₁) R) (N : Matrix (Fin a) (Fin c₂) R) :
    (zeroPadRows (da := da) M)ᵀ * zeroPadRows (da := da) N = Mᵀ * N := by
  ext j₁ j₂; simp only [Matrix.mul_apply, transpose_apply, zeroPadRows_apply]
  rw [Fin.sum_univ_add]; simp [Fin.is_lt]

/-- Row zero-padding preserves column orthonormality. -/
theorem IsOrthonormalCols.zeroPadRows {a da c : ℕ} {R : Type*} [Semiring R]
    {M : Matrix (Fin a) (Fin c) R} (hM : M.IsOrthonormalCols) :
    (zeroPadRows (da := da) M).IsOrthonormalCols := by
  rw [isOrthonormalCols_iff, zeroPadRows_transpose_mul_zeroPadRows, isOrthonormalCols_iff.mp hM]

/-- Multiplying `[U | V]` on the right by zero-padded `zeroPadRows M` cancels `V`. -/
theorem concatCols_mul_zeroPadRows {m a da c : ℕ} {R : Type*} [Semiring R]
    (U : Matrix (Fin m) (Fin a) R) (V : Matrix (Fin m) (Fin da) R)
    (M : Matrix (Fin a) (Fin c) R) : concatCols U V * zeroPadRows (da := da) M = U * M := by
  ext i j; simp only [Matrix.mul_apply]; rw [Fin.sum_univ_add]; simp [zeroPadRows_apply, Fin.is_lt]

/-- Zero-pad paired rows of `M : Matrix (Fin a × Fin b) (Fin c) R`. -/
def padPairRows {a da b db c : ℕ} {R : Type*} [Zero R]
    (M : Matrix (Fin a × Fin b) (Fin c) R) :
    Matrix (Fin (a + da) × Fin (b + db)) (Fin c) R :=
  Matrix.of fun ij k ↦
    if h : ij.1.1 < a ∧ ij.2.1 < b then M (⟨ij.1.1, h.1⟩, ⟨ij.2.1, h.2⟩) k else 0

/-- Entry formula for `PaperLib.Matrix.padPairRows`. -/
@[grind =] theorem padPairRows_apply {a da b db c : ℕ} {R : Type*} [Zero R]
    (M : Matrix (Fin a × Fin b) (Fin c) R) (ij : Fin (a + da) × Fin (b + db)) (k : Fin c) :
    padPairRows (da := da) (db := db) M ij k =
      if h : ij.1.1 < a ∧ ij.2.1 < b then M (⟨ij.1.1, h.1⟩, ⟨ij.2.1, h.2⟩) k else 0 := by
  simp only [padPairRows, Matrix.of_apply]

/-- Paired row zero-padding preserves Gram inner products `Mᵀ * N`. -/
theorem padPairRows_transpose_mul_padPairRows {a da b db c₁ c₂ : ℕ} {R : Type*} [Semiring R]
    (M : Matrix (Fin a × Fin b) (Fin c₁) R) (N : Matrix (Fin a × Fin b) (Fin c₂) R) :
    (padPairRows (da := da) (db := db) M)ᵀ * padPairRows (da := da) (db := db) N = Mᵀ * N := by
  ext k₁ k₂; simp only [Matrix.mul_apply, transpose_apply, Fintype.sum_prod_type, padPairRows_apply]
  rw [Fin.sum_univ_add]; simp [Fin.sum_univ_add, Fin.is_lt]

/-- Paired row zero-padding preserves column orthonormality. -/
theorem IsOrthonormalCols.padPairRows {a da b db c : ℕ} {R : Type*} [Semiring R]
    {M : Matrix (Fin a × Fin b) (Fin c) R} (hM : M.IsOrthonormalCols) :
    (padPairRows (da := da) (db := db) M).IsOrthonormalCols := by
  rw [isOrthonormalCols_iff, padPairRows_transpose_mul_padPairRows, isOrthonormalCols_iff.mp hM]

/-- Contracting `([U₁ | V₁] ⊗ₖ [U₂ | V₂])` with `padPairRows M` cancels `V₁` and `V₂`. -/
theorem kronecker_concatCols_mul_padPairRows {m₁ m₂ a da b db c : ℕ} {R : Type*} [Semiring R]
    (U₁ : Matrix (Fin m₁) (Fin a) R) (V₁ : Matrix (Fin m₁) (Fin da) R)
    (U₂ : Matrix (Fin m₂) (Fin b) R) (V₂ : Matrix (Fin m₂) (Fin db) R)
    (M : Matrix (Fin a × Fin b) (Fin c) R) :
    (concatCols U₁ V₁ ⊗ₖ concatCols U₂ V₂) * padPairRows (da := da) (db := db) M =
      (U₁ ⊗ₖ U₂) * M := by
  ext ⟨i₁, i₂⟩ k
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply, padPairRows_apply]
  rw [Fin.sum_univ_add]; simp [Fin.sum_univ_add, Fin.is_lt]

end ExistenceAndIncremental

section Witnesses

private def witnessRankTwoMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 12 else -12) else (if j = 0 then 16 else 9)

private theorem isUnitaryFullSVD_witnessRankTwoMat :
    let U : unitaryGroup (Fin 2) ℝ :=
      ⟨givensFinTwo, by
        rw [mem_unitaryGroup_iff', star_eq_conjTranspose,
          conjTranspose_eq_transpose_of_trivial]
        exact isOrthonormalCols_iff.mp isOrthonormalCols_givensFinTwo⟩
    let σ : Fin (min 2 2) → ℝ := fun i ↦ if i.1 = 0 then 20 else 15
    IsUnitaryFullSVD witnessRankTwoMat U σ 1 := by
  intro U σ; rw [isUnitaryFullSVD_iff]
  refine ⟨fun i ↦ by fin_cases i <;> simp [σ],
    fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> simp only [σ, Fin.zero_eta, Fin.mk_one, Fin.val_zero,
        Fin.val_one, ↓reduceIte, one_ne_zero] at hab ⊢
      · norm_num
      · norm_num
      · norm_num at hab
      · norm_num,
    ?_⟩
  ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    (simp only [U, σ, givensFinTwo_def, rectDiagMatrix_apply, Matrix.of_apply,
      Fin.zero_eta, Fin.mk_one, Fin.val_zero, Fin.val_one, ↓reduceIte, zero_ne_one, one_ne_zero,
      witnessRankTwoMat]; norm_num)

private theorem singularValues_witnessRankTwoMat :
    (toEuclideanLin witnessRankTwoMat).singularValues 0 = 20 ∧
      (toEuclideanLin witnessRankTwoMat).singularValues 1 = 15 := by
  have h := singularValues_eq_of_isUnitaryFullSVD isUnitaryFullSVD_witnessRankTwoMat
  exact ⟨(h ⟨0, by decide⟩).symm, (h ⟨1, by decide⟩).symm⟩

private theorem frobenius_norm_witnessRankTwoMat : ‖witnessRankTwoMat‖ = 25 :=
  (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp <| by
    rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul, Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, witnessRankTwoMat, Matrix.of_apply, Fin.isValue, ↓reduceIte,
      one_ne_zero]
    norm_num

private theorem frobTruncTailSum_witnessRankTwoMat :
    frobTruncTailSum witnessRankTwoMat 0 = 625 ∧
      frobTruncTailSum witnessRankTwoMat 1 = 225 ∧
      frobTruncTailSum witnessRankTwoMat 2 = 0 := by
  obtain ⟨h0, h1⟩ := singularValues_witnessRankTwoMat
  refine ⟨?_, ?_, frobTruncTailSum_min witnessRankTwoMat⟩
  · rw [frobTruncTailSum_def, show min 2 2 = 2 from rfl, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, zero_le, ↓reduceIte, h0, h1]
    norm_num
  · rw [frobTruncTailSum_def, show min 2 2 = 2 from rfl, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, nonpos_iff_eq_zero, one_ne_zero, le_refl, ↓reduceIte, h1]
    norm_num

private theorem frobTruncRank_witnessRankTwoMat_lt_fifteen {tol : ℝ} (htol : 0 ≤ tol)
    (hlt : tol < 15) : frobTruncRank witnessRankTwoMat tol = 2 := by
  have hle := frobTruncRank_le_min witnessRankTwoMat tol
  have hgt : 1 < frobTruncRank witnessRankTwoMat tol := by
    rw [lt_frobTruncRank_iff, frobTruncTailSum_witnessRankTwoMat.2.1]; nlinarith
  omega

private theorem fifteen_le_frobenius_norm_proj_sub_witnessRankTwoMat (Q : Matrix (Fin 2) (Fin 1) ℝ)
    (hQ : Q.IsOrthonormalCols) : 15 ≤ ‖(1 - Q * Qᵀ) * witnessRankTwoMat‖ := by
  rw [← sq_le_sq₀ (by norm_num) (norm_nonneg _),
    sq_frobeniusNorm_sub_proj_eq_sub_sq hQ, frobenius_norm_witnessRankTwoMat]
  have hunit : Q 0 0 ^ 2 + Q 1 0 ^ 2 = 1 := by
    have h00 := congr_fun (congr_fun (isOrthonormalCols_iff.mp hQ) 0) 0
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, sq] using h00
  have hQT : ‖Qᵀ * witnessRankTwoMat‖ ^ 2 =
      (12 * Q 0 0 + 16 * Q 1 0) ^ 2 + (-12 * Q 0 0 + 9 * Q 1 0) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
    simp [witnessRankTwoMat, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, sq]; ring
  rw [hQT]; nlinarith [sq_nonneg (4 * Q 0 0 - 3 * Q 1 0)]

private noncomputable def witnessRankOneCol : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 0 then 3 / 5 else 4 / 5

private theorem frobTruncRank_witnessRankTwoMat_between {tol : ℝ} (hlo : 15 ≤ tol)
    (hhi : tol < 25) :
    frobTruncRank witnessRankTwoMat tol = 1 ∧
      IsFrobTruncatedSVD witnessRankTwoMat tol witnessRankOneCol ∧
      ‖(1 - witnessRankOneCol * witnessRankOneColᵀ) * witnessRankTwoMat‖ = 15 := by
  have hrk : frobTruncRank witnessRankTwoMat tol = 1 := by
    have hle : frobTruncRank witnessRankTwoMat tol ≤ 1 := by
      rw [frobTruncRank_le_iff, frobTruncTailSum_witnessRankTwoMat.2.1]; nlinarith
    have hgt : 0 < frobTruncRank witnessRankTwoMat tol := by
      rw [lt_frobTruncRank_iff, frobTruncTailSum_witnessRankTwoMat.1]; nlinarith
    omega
  have hU : witnessRankOneCol.IsOrthonormalCols := by
    rw [isOrthonormalCols_iff]; ext i j; fin_cases i; fin_cases j
    simp only [witnessRankOneCol, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      Matrix.of_apply, ↓reduceIte, Fin.isValue, one_ne_zero, Matrix.one_apply]
    norm_num
  have hres : ‖(1 - witnessRankOneCol * witnessRankOneColᵀ) * witnessRankTwoMat‖ = 15 :=
    (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp <| by
      rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
      simp only [witnessRankOneCol, witnessRankTwoMat, Matrix.sub_apply, Matrix.one_apply,
        Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.of_apply, Fin.isValue,
        ↓reduceIte, zero_ne_one, one_ne_zero]
      norm_num
  have hZ : witnessRankTwoMat * (Matrix.of fun (j : Fin 2) (_ : Fin 1) ↦
      if j = 0 then (1 : ℝ) / 20 else 0) = witnessRankOneCol := by
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp only [witnessRankOneCol, witnessRankTwoMat, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero]; norm_num)
  refine ⟨hrk, ⟨by linarith, hrk.symm, hU, hres ▸ hlo, fun W hW ↦ ?_⟩, hres⟩
  rw [← hZ, ← Matrix.mul_assoc, hW, Matrix.zero_mul]

private theorem frobTruncRank_witnessRankTwoMat_ge_twentyfive {tol : ℝ} (hlo : 25 ≤ tol) :
    frobTruncRank witnessRankTwoMat tol = 0 ∧
      IsFrobTruncatedSVD witnessRankTwoMat tol (0 : Matrix (Fin 2) (Fin 0) ℝ) := by
  have hrk : frobTruncRank witnessRankTwoMat tol = 0 := by
    apply Nat.eq_zero_of_le_zero
    rw [frobTruncRank_le_iff, frobTruncTailSum_witnessRankTwoMat.1]; nlinarith
  refine ⟨hrk, ⟨by linarith, hrk.symm, ?_, ?_, fun _ _ ↦ by ext i j; exact Fin.elim0 j⟩⟩
  · rw [isOrthonormalCols_iff]; ext i; exact Fin.elim0 i
  · simpa [frobenius_norm_witnessRankTwoMat] using hlo

end Witnesses

end PaperLib.Matrix
