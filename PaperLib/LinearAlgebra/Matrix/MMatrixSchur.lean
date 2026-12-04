module

public import PaperLib.LinearAlgebra.Matrix.HMatrixSplitting
public import PaperLib.LinearAlgebra.Matrix.InverseMMatrix
public import PaperLib.LinearAlgebra.Matrix.MMatrix
public import PaperLib.LinearAlgebra.Matrix.MMatrixInverse
import PaperLib.LinearAlgebra.Matrix.NonsymmetricLaplacian.Sector

import PaperLib.LinearAlgebra.Matrix.SmallGain
import Mathlib.Data.Matrix.ColumnRowPartitioned
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# M-Matrix Inverse Nonnegativity, Comparison, and Schur Complements

Inverse nonnegativity, positive-vector characterizations, diagonal scaling, principal submatrix
inheritance, entrywise comparison, block and `Finset`-indexed Schur complement closure, and the
Crabtree–Haynsworth iterated disjoint Schur elimination formula for real M-matrices, extending
`PaperLib.LinearAlgebra.Matrix.InverseMMatrix`,
`PaperLib.LinearAlgebra.Matrix.MMatrixInverse`, and
`PaperLib.LinearAlgebra.Matrix.HMatrixSplitting`.

## Main declarations

* Submatrix & transpose (`\label{prop:la-mmatrix-submatrix}`): `IsZMatrix.submatrix_injective`,
  `IsAlmostNonsingularMMatrix.transpose`, `isAlmostNonsingularMMatrix_transpose_iff`,
  `isMMatrix_iff_isZMatrix_and_forall_principalMinor_nonneg`,
  `isNonsingularMMatrix_iff_isMMatrix_and_isUnit`, `IsNonsingularMMatrix.submatrix_injective`,
  `IsNonsingularMMatrix.submatrix_equiv`,
  `IsMMatrix.submatrix_equiv`,
  `IsAlmostNonsingularMMatrix.submatrix_injective_isNonsingularMMatrix`,
  `IsAlmostNonsingularMMatrix.submatrix_injective`,
  `isAlmostNonsingularMMatrix_submatrix_equiv_iff` (building on `IsNonsingularMMatrix.transpose`,
  `IsMMatrix.transpose`, `IsMMatrix.submatrix_injective`,
  `isNonsingularMMatrix_submatrix_equiv_iff`, and `isMMatrix_submatrix_equiv_iff`).
* Inverse nonnegativity, TFAE, & scaling (`\label{thm:la-mmatrix-inv-nonneg}`):
  `IsNonsingularMMatrix.exists_pos_vecMul_pos`,
  `IsZMatrix.isNonsingularMMatrix_of_exists_pos_mulVec_pos`,
  `IsZMatrix.isNonsingularMMatrix_of_inv_isEntrywiseNonneg`, `IsZMatrix.tfae_isNonsingularMMatrix`,
  `IsNonsingularMMatrix.mul_diagonal`, `IsMMatrix.add_diagonal`, `IsMMatrix.mul_diagonal`
  (building on `inv_diag_pos`, `inv_isEntrywiseNonneg`, `inv_nonneg`, and `exists_pos_mulVec_pos`).
* Comparison & diagonal dominance (`\label{prop:la-mmatrix-comparison}`):
  `IsNonsingularMMatrix.inv_le_inv_of_le`, `IsZMatrix.isNonsingularMMatrix_of_rowSum_pos`,
  `IsZMatrix.isNonsingularMMatrix_of_isStrictlyRowDiagDominant_of_diag_pos`,
  `IsZMatrix.isMMatrix_of_colSum_nonneg` (building on `IsNonsingularMMatrix.of_le_of_isZMatrix` and
  `IsMMatrix.of_le_of_isZMatrix`).
* Block Schur & sum preservation (`\label{thm:la-mmatrix-block-schur}`,
  `\label{prop:la-mmatrix-schur-colsum}`): `fromBlocks_isZMatrix_iff`,
  `det_fromBlocks_eq_mul_schurComplement₁₁`, `IsZMatrix.schurComplement₁₁_of_fromBlocks`,
  `IsNonsingularMMatrix.schurComplement₁₁`, `IsMMatrix.schurComplement₁₁`,
  `isNonsingularMMatrix_fromBlocks_iff_of_isZMatrix₁₁`, `isMMatrix_fromBlocks_iff_of_isZMatrix₁₁`,
  `IsAlmostNonsingularMMatrix.schurComplement₁₁`, `schurComplement₁₁_colSum_nonneg`,
  `schurComplement₁₁_colSum_eq_zero`, `schurComplement₁₁_rowSum_nonneg`.
* `Finset`-indexed & iterated Schur (`\label{thm:la-mmatrix-iterated-schur}`): `finsetComplEquiv`,
  `finsetSchurComplement`, `det_eq_principalMinor_mul_det_finsetSchurComplement`,
  `IsNonsingularMMatrix.finsetSchurComplement`, `IsMMatrix.finsetSchurComplement`,
  `IsAlmostNonsingularMMatrix.finsetSchurComplement`, `complSubtypeComplEquiv`,
  `finsetSchurComplement_finsetSchurComplement`.
* Witnesses (`\label{prop:la-mmatrix-schur-witnesses}`):
  `exists_isNonsingularMMatrix_inv_pos_fin_two`,
  `exists_isNonsingularMMatrix_iterated_schur_fin_three`,
  `exists_isSingularMMatrix_colSum_zero_schur_fin_three`, `exists_isPMatrix_inv_neg_fin_two`.
-/

@[expose] public section

open Filter
open scoped Matrix Topology

namespace Matrix

private lemma isUnit_inv_of_isUnit {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    {A : Matrix ι ι R} (hu : IsUnit A) : IsUnit A⁻¹ := by
  cases hu.nonempty_invertible; exact isUnit_of_invertible A⁻¹

/-! ### 1. Principal submatrix and transpose inheritance -/

section SubmatrixAndTranspose
/-- Any principal submatrix of a Z-matrix along an injective index map is a Z-matrix. -/
theorem IsZMatrix.submatrix_injective {ι κ R : Type*} [LE R] [Zero R] {A : Matrix ι ι R}
    (hA : A.IsZMatrix) {f : κ → ι} (hf : Function.Injective f) :
    (A.submatrix f f).IsZMatrix :=
  isZMatrix_iff.mpr fun _ _ hij ↦ hA.offDiag_nonpos (hf.ne hij)

section RealHierarchy
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- Transposing an almost non-singular M-matrix yields an almost non-singular M-matrix. -/
theorem IsAlmostNonsingularMMatrix.transpose {A : Matrix ι ι ℝ}
    (hA : A.IsAlmostNonsingularMMatrix) : Aᵀ.IsAlmostNonsingularMMatrix :=
  isAlmostNonsingularMMatrix_iff.mpr ⟨hA.isZMatrix.transpose,
    by rw [det_transpose]; exact hA.det_nonneg,
    fun s hs hs_ne ↦ by rw [principalMinor_transpose]; exact hA.principalMinor_pos hs hs_ne⟩

/-- A real square matrix is an almost non-singular M-matrix iff its transpose is. -/
@[grind =]
theorem isAlmostNonsingularMMatrix_transpose_iff {A : Matrix ι ι ℝ} :
    Aᵀ.IsAlmostNonsingularMMatrix ↔ A.IsAlmostNonsingularMMatrix :=
  ⟨fun h ↦ by simpa using h.transpose, IsAlmostNonsingularMMatrix.transpose⟩

/-- **Principal-minor characterization of M-matrices**: a real square matrix is an M-matrix iff it
is a Z-matrix whose principal minors are all nonnegative. -/
theorem isMMatrix_iff_isZMatrix_and_forall_principalMinor_nonneg {A : Matrix ι ι ℝ} :
    A.IsMMatrix ↔ A.IsZMatrix ∧ ∀ s : Finset ι, 0 ≤ A.principalMinor s := by
  refine ⟨fun hA ↦ ⟨hA.isZMatrix, hA.principalMinor_nonneg⟩, fun ⟨hZ, hmin⟩ ↦ ?_⟩
  rw [isMMatrix_iff_isZMatrix_and_forall_add_smul_one]
  refine ⟨hZ, fun ε hε ↦ isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr
    ⟨by rw [smul_one_eq_diagonal]; exact hZ.add (isZMatrix_diagonal _), ?_⟩⟩
  rw [isPMatrix_iff]; intro s _
  have hsub : (A + ε • (1 : Matrix ι ι ℝ)).submatrix (Subtype.val : s → ι) Subtype.val =
      A.submatrix (Subtype.val : s → ι) Subtype.val + diagonal (fun _ : s ↦ ε) := by
    ext r c; by_cases hrc : r = c <;> simp [hrc, show r ≠ c → (r : ι) ≠ c from fun h ↦
      fun hc ↦ h (Subtype.ext hc)]
  rw [principalMinor_def, hsub, det_add_diagonal]
  refine Finset.sum_pos' (fun t _ ↦ mul_nonneg (Finset.prod_nonneg fun _ _ ↦ hε.le) ?_)
    ⟨Finset.univ, Finset.mem_univ _, by
      simp only [Finset.compl_univ, principalMinor_empty, mul_one, Finset.prod_const]
      exact pow_pos hε _⟩
  let emb : s ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
  change 0 ≤ (A.submatrix emb emb).principalMinor tᶜ; rw [principalMinor_submatrix]; exact hmin _

/-- **Unit characterization of nonsingular M-matrices**: a real square matrix is a nonsingular
M-matrix iff it is an invertible M-matrix. -/
theorem isNonsingularMMatrix_iff_isMMatrix_and_isUnit {A : Matrix ι ι ℝ} :
    A.IsNonsingularMMatrix ↔ A.IsMMatrix ∧ IsUnit A := by
  refine ⟨fun hA ↦ ⟨hA.isMMatrix, hA.isUnit⟩, fun ⟨hM, hu⟩ ↦ ?_⟩
  rcases isEmpty_or_nonempty ι with _ | _
  · exact isNonsingularMMatrix_iff.mpr ⟨1, 0, zero_le_one, isEntrywiseNonneg_zero,
      by rw [perronRoot_eq_zero_of_isEmpty]; exact zero_lt_one, Subsingleton.elim _ _⟩
  · obtain ⟨α, N, hα, hN, hρ, rfl⟩ := isMMatrix_iff.mp hM
    refine isNonsingularMMatrix_iff.mpr ⟨α, N, hα, hN, hρ.lt_of_ne ?_, rfl⟩
    intro hEq
    obtain ⟨r, hr0, hspec, v, _, hvne, hNv⟩ :=
      exists_mulVec_eq_smul_of_nonneg (fun i j ↦ hN.apply i j)
    have hAv : (α • (1 : Matrix ι ι ℝ) - N) *ᵥ v = 0 := by
      rw [sub_mulVec, smul_mulVec, one_mulVec, hNv,
        ← (by rw [perronRoot_def, hspec, ENNReal.toReal_ofReal hr0] : perronRoot N = r),
        hEq, sub_self]
    exact ((isUnit_iff_isUnit_det _).mp hu).ne_zero (exists_mulVec_eq_zero_iff.mp ⟨v, hvne, hAv⟩)

/-- A real square matrix is a nonsingular M-matrix iff it is an M-matrix with nonzero
determinant. -/
theorem isNonsingularMMatrix_iff_isMMatrix_and_det_ne_zero {A : Matrix ι ι ℝ} :
    A.IsNonsingularMMatrix ↔ A.IsMMatrix ∧ A.det ≠ 0 := by
  rw [isNonsingularMMatrix_iff_isMMatrix_and_isUnit, isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

/-- Every M-matrix is either a nonsingular M-matrix or a singular M-matrix. -/
theorem isMMatrix_iff_isNonsingularMMatrix_or_isSingularMMatrix {A : Matrix ι ι ℝ} :
    A.IsMMatrix ↔ A.IsNonsingularMMatrix ∨ A.IsSingularMMatrix :=
  ⟨fun hM ↦ if hdet : A.det = 0 then Or.inr (isSingularMMatrix_iff.mpr ⟨hM, hdet⟩)
    else Or.inl (isNonsingularMMatrix_iff_isMMatrix_and_det_ne_zero.mpr ⟨hM, hdet⟩),
    fun h ↦ h.elim IsNonsingularMMatrix.isMMatrix IsSingularMMatrix.isMMatrix⟩

variable [Fintype κ] [DecidableEq κ]

/-- Any principal submatrix of a nonsingular M-matrix along an injective map is a nonsingular
M-matrix. -/
theorem IsNonsingularMMatrix.submatrix_injective {A : Matrix ι ι ℝ}
    (hA : A.IsNonsingularMMatrix) {f : κ → ι} (hf : Function.Injective f) :
    (A.submatrix f f).IsNonsingularMMatrix :=
  isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr
    ⟨hA.isZMatrix.submatrix_injective hf, hA.isPMatrix.submatrix_injective hf⟩

/-- Simultaneous reindexing along a bijection preserves nonsingular M-matrix status. -/
theorem IsNonsingularMMatrix.submatrix_equiv {A : Matrix ι ι ℝ}
    (hA : A.IsNonsingularMMatrix) (e : κ ≃ ι) : (A.submatrix e e).IsNonsingularMMatrix :=
  hA.submatrix_injective e.injective

/-- Simultaneous reindexing along a bijection preserves M-matrix status. -/
theorem IsMMatrix.submatrix_equiv {A : Matrix ι ι ℝ} (hA : A.IsMMatrix) (e : κ ≃ ι) :
    (A.submatrix e e).IsMMatrix := PaperLib.Matrix.IsMMatrix.submatrix_injective hA e.injective

/-- Every proper principal submatrix of an almost non-singular M-matrix (along a non-surjective
injective map) is a nonsingular M-matrix. -/
theorem IsAlmostNonsingularMMatrix.submatrix_injective_isNonsingularMMatrix {A : Matrix ι ι ℝ}
    (hA : A.IsAlmostNonsingularMMatrix) {f : κ → ι} (hf : Function.Injective f)
    (hnsurj : ∃ i : ι, i ∉ Set.range f) : (A.submatrix f f).IsNonsingularMMatrix := by
  refine isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr
    ⟨hA.isZMatrix.submatrix_injective hf, isPMatrix_iff.mpr fun s hs ↦ ?_⟩
  let emb : κ ↪ ι := ⟨f, hf⟩; change 0 < (A.submatrix emb emb).principalMinor s
  rw [principalMinor_submatrix]; refine hA.principalMinor_pos (hs.map (f := emb)) fun huniv ↦ ?_
  obtain ⟨i₀, hi₀⟩ := hnsurj
  exact hi₀ (by obtain ⟨k, _, hk⟩ := Finset.mem_map.mp (huniv ▸ Finset.mem_univ i₀); exact ⟨k, hk⟩)

/-- Every principal submatrix of an almost non-singular M-matrix along an injective map is an
almost non-singular M-matrix. -/
theorem IsAlmostNonsingularMMatrix.submatrix_injective {A : Matrix ι ι ℝ}
    (hA : A.IsAlmostNonsingularMMatrix) {f : κ → ι} (hf : Function.Injective f) :
    (A.submatrix f f).IsAlmostNonsingularMMatrix := by
  by_cases hsurj : Function.Surjective f
  · let e : κ ≃ ι := Equiv.ofBijective f ⟨hf, hsurj⟩
    refine isAlmostNonsingularMMatrix_iff.mpr ⟨hA.isZMatrix.submatrix_injective hf,
      by change 0 ≤ (A.submatrix e e).det; rw [det_submatrix_equiv_self e]; exact hA.det_nonneg,
      fun s hs hs_ne ↦ ?_⟩
    let emb : κ ↪ ι := ⟨f, hf⟩; change 0 < (A.submatrix emb emb).principalMinor s
    rw [principalMinor_submatrix]; refine hA.principalMinor_pos (hs.map (f := emb)) fun huniv ↦ ?_
    refine hs_ne (Finset.eq_univ_iff_forall.mpr fun k ↦ ?_)
    obtain ⟨k', hk', hfk⟩ := Finset.mem_map.mp (huniv ▸ Finset.mem_univ (f k)); exact (hf hfk) ▸ hk'
  · exact (hA.submatrix_injective_isNonsingularMMatrix hf (by
      by_contra hall; push Not at hall; exact hsurj fun i ↦ hall i)).isAlmostNonsingularMMatrix

/-- Simultaneous reindexing along a bijection preserves/reflects almost non-singular M-matrices. -/
@[grind =]
theorem isAlmostNonsingularMMatrix_submatrix_equiv_iff {A : Matrix ι ι ℝ} (e : κ ≃ ι) :
    (A.submatrix e e).IsAlmostNonsingularMMatrix ↔ A.IsAlmostNonsingularMMatrix :=
  ⟨fun h ↦ by simpa using h.submatrix_injective e.symm.injective,
    fun h ↦ h.submatrix_injective e.injective⟩
end RealHierarchy
end SubmatrixAndTranspose

/-! ### 2. Inverse nonnegativity, positive-vector TFAE, and diagonal scaling -/
section InverseNonnegAndTFAE
section Helpers
private lemma exists_shift_nonneg_of_isZMatrix {ι : Type*} [Finite ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hZ : A.IsZMatrix) :
    ∃ α : ℝ, 0 < α ∧ (∀ i, A i i < α) ∧ (α • (1 : Matrix ι ι ℝ) - A).IsEntrywiseNonneg := by
  let _ := Fintype.ofFinite ι
  let α : ℝ := 1 + ∑ i : ι, max (A i i) 0
  have hα_pos : 0 < α := by
    have : 0 ≤ ∑ i : ι, max (A i i) 0 := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _; linarith
  have hα_gt : ∀ i : ι, A i i < α := fun i ↦ by
    have : A i i ≤ ∑ j : ι, max (A j j) 0 := (le_max_left (A i i) 0).trans <|
      Finset.single_le_sum (fun j _ ↦ le_max_right (A j j) 0) (Finset.mem_univ i)
    linarith
  refine ⟨α, hα_pos, hα_gt, isEntrywiseNonneg_iff.mpr fun i j ↦ ?_⟩
  change 0 ≤ α * (1 : Matrix ι ι ℝ) i j - A i j
  by_cases hij : i = j
  · subst hij; rw [Matrix.one_apply_eq, mul_one]; exact (sub_pos.mpr (hα_gt i)).le
  · rw [Matrix.one_apply_ne hij, mul_zero, zero_sub, neg_nonneg]; exact hZ.offDiag_nonpos hij

private lemma mulVec_one_pos_of_isUnit_of_isEntrywiseNonneg {ι : Type*} [Fintype ι]
    [DecidableEq ι] {B : Matrix ι ι ℝ} (hu : IsUnit B) (hB : B.IsEntrywiseNonneg) (i : ι) :
    0 < (B *ᵥ (fun _ ↦ 1)) i := by
  obtain ⟨j, hj⟩ : ∃ j, B i j ≠ 0 := by
    by_contra hall; push Not at hall
    exact ((isUnit_iff_isUnit_det B).mp hu).ne_zero (det_eq_zero_of_row_eq_zero i hall)
  rw [show (B *ᵥ (fun _ ↦ 1)) i = ∑ k, B i k by simp [mulVec, dotProduct]]
  exact Finset.sum_pos' (fun k _ ↦ hB.apply i k)
    ⟨j, Finset.mem_univ j, lt_of_le_of_ne (hB.apply i j) hj.symm⟩
end Helpers
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every nonsingular M-matrix admits a strictly positive left vector `w` with `w ᵥ* A` strictly
positive in every coordinate. -/
theorem IsNonsingularMMatrix.exists_pos_vecMul_pos {A : Matrix ι ι ℝ}
    (hA : A.IsNonsingularMMatrix) : ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧ ∀ j, 0 < (w ᵥ* A) j :=
  let ⟨w, hw, hTw⟩ := hA.transpose.exists_pos_mulVec_pos
  ⟨w, hw, fun j ↦ by simpa [mulVec_transpose] using hTw j⟩

/-- A Z-matrix admitting a strictly positive vector `w` with `A *ᵥ w > 0` everywhere is a
nonsingular M-matrix. -/
theorem IsZMatrix.isNonsingularMMatrix_of_exists_pos_mulVec_pos {A : Matrix ι ι ℝ}
    (hZ : A.IsZMatrix) (hw : ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧ ∀ i, 0 < (A *ᵥ w) i) :
    A.IsNonsingularMMatrix := by
  obtain ⟨w, hw_pos, hAw_pos⟩ := hw
  obtain ⟨α, hα, _, hN⟩ := exists_shift_nonneg_of_isZMatrix hZ
  have hw' : ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧
      ∀ i, ((α • (1 : Matrix ι ι ℝ) - A) *ᵥ w) i < α * w i := ⟨w, hw_pos, fun i ↦ by
    rw [sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linarith [hAw_pos i]⟩
  simpa [sub_sub_cancel] using (((tfae_perronRoot_lt hN hα).out 4 2).mp hw' :
    (α • (1 : Matrix ι ι ℝ) - (α • (1 : Matrix ι ι ℝ) - A)).IsNonsingularMMatrix)

/-- A Z-matrix that is invertible with entrywise nonnegative inverse is a nonsingular M-matrix. -/
theorem IsZMatrix.isNonsingularMMatrix_of_inv_isEntrywiseNonneg {A : Matrix ι ι ℝ}
    (hZ : A.IsZMatrix) (hu : IsUnit A) (hinv : A⁻¹.IsEntrywiseNonneg) :
    A.IsNonsingularMMatrix :=
  hZ.isNonsingularMMatrix_of_exists_pos_mulVec_pos
    ⟨A⁻¹ *ᵥ (fun _ ↦ 1),
      mulVec_one_pos_of_isUnit_of_isEntrywiseNonneg (isUnit_inv_of_isUnit hu) hinv, fun i ↦ by
        rw [mulVec_mulVec, mul_nonsing_inv A ((isUnit_iff_isUnit_det A).mp hu), one_mulVec]
        exact zero_lt_one⟩

/-- **Five-way Z-matrix characterization of nonsingular M-matrices**: for any real Z-matrix `A`,
`A.IsNonsingularMMatrix`, `A.IsPMatrix`, `IsUnit A ∧ A⁻¹.IsEntrywiseNonneg`,
`∃ w > 0, A *ᵥ w > 0`, and `∃ w > 0, Aᵀ *ᵥ w > 0` are equivalent. -/
theorem IsZMatrix.tfae_isNonsingularMMatrix {A : Matrix ι ι ℝ} (hZ : A.IsZMatrix) :
    List.TFAE
      [ A.IsNonsingularMMatrix, A.IsPMatrix, IsUnit A ∧ A⁻¹.IsEntrywiseNonneg,
        ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧ ∀ i, 0 < (A *ᵥ w) i,
        ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧ ∀ i, 0 < (Aᵀ *ᵥ w) i ] := by
  tfae_have 1 → 2 := fun h ↦ h.isPMatrix
  tfae_have 2 → 1 := fun h ↦ isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr ⟨hZ, h⟩
  tfae_have 1 → 3 := fun h ↦ ⟨h.isUnit, h.inv_isEntrywiseNonneg⟩
  tfae_have 3 → 4 := fun ⟨hu, hinv⟩ ↦
    (hZ.isNonsingularMMatrix_of_inv_isEntrywiseNonneg hu hinv).exists_pos_mulVec_pos
  tfae_have 4 → 1 := fun h ↦ hZ.isNonsingularMMatrix_of_exists_pos_mulVec_pos h
  tfae_have 1 → 5 := fun h ↦ h.transpose.exists_pos_mulVec_pos
  tfae_have 5 → 1 := fun h ↦
    (hZ.transpose.isNonsingularMMatrix_of_exists_pos_mulVec_pos h).transpose
  tfae_finish

/-- Characterization via Z-matrix structure, unit invertibility, and inverse nonnegativity. -/
theorem isNonsingularMMatrix_iff_isZMatrix_and_inv_isEntrywiseNonneg {A : Matrix ι ι ℝ} :
    A.IsNonsingularMMatrix ↔ A.IsZMatrix ∧ IsUnit A ∧ A⁻¹.IsEntrywiseNonneg :=
  ⟨fun h ↦ ⟨h.isZMatrix, h.isUnit, h.inv_isEntrywiseNonneg⟩,
    fun ⟨hZ, hu, hinv⟩ ↦ hZ.isNonsingularMMatrix_of_inv_isEntrywiseNonneg hu hinv⟩

/-- Characterization via Z-matrix structure and existence of `w > 0` with `A *ᵥ w > 0`. -/
theorem isNonsingularMMatrix_iff_isZMatrix_and_exists_pos_mulVec_pos {A : Matrix ι ι ℝ} :
    A.IsNonsingularMMatrix ↔ A.IsZMatrix ∧ ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧ ∀ i, 0 < (A *ᵥ w) i :=
  ⟨fun h ↦ ⟨h.isZMatrix, h.exists_pos_mulVec_pos⟩,
    fun ⟨hZ, hw⟩ ↦ hZ.isNonsingularMMatrix_of_exists_pos_mulVec_pos hw⟩

section DiagonalScaling
section ZMatrixDiag
variable {R : Type*}

/-- Right multiplication by a nonnegative diagonal matrix preserves `Matrix.IsZMatrix`. -/
theorem IsZMatrix.mul_diagonal [Semiring R] [PartialOrder R] [IsOrderedRing R]
    {A : Matrix ι ι R} (hA : A.IsZMatrix) {d : ι → R} (hd : ∀ i, 0 ≤ d i) :
    (A * diagonal d).IsZMatrix :=
  isZMatrix_iff.mpr fun _ j hij ↦ by
    rw [Matrix.mul_diagonal]; exact mul_nonpos_of_nonpos_of_nonneg (hA.offDiag_nonpos hij) (hd j)

/-- Left multiplication by a nonnegative diagonal matrix preserves `Matrix.IsZMatrix`. -/
theorem IsZMatrix.diagonal_mul [Semiring R] [PartialOrder R] [IsOrderedRing R]
    {A : Matrix ι ι R} (hA : A.IsZMatrix) {d : ι → R} (hd : ∀ i, 0 ≤ d i) :
    (diagonal d * A).IsZMatrix :=
  isZMatrix_iff.mpr fun i _ hij ↦ by
    rw [Matrix.diagonal_mul]; exact mul_nonpos_of_nonneg_of_nonpos (hd i) (hA.offDiag_nonpos hij)

/-- Right multiplication by a strictly positive diagonal matrix preserves/reflects `IsZMatrix`. -/
theorem isZMatrix_mul_diagonal_iff [Semiring R] [LinearOrder R] [IsStrictOrderedRing R]
    {A : Matrix ι ι R} {d : ι → R} (hd : ∀ i, 0 < d i) :
    (A * diagonal d).IsZMatrix ↔ A.IsZMatrix :=
  ⟨fun h ↦ isZMatrix_iff.mpr fun i j hij ↦ le_of_not_gt fun hpos ↦
    (by simpa [Matrix.mul_diagonal] using h.offDiag_nonpos hij : A i j * d j ≤ 0).not_gt
      (mul_pos hpos (hd j)), fun h ↦ h.mul_diagonal fun i ↦ (hd i).le⟩

/-- Left multiplication by a strictly positive diagonal matrix preserves/reflects `IsZMatrix`. -/
theorem isZMatrix_diagonal_mul_iff [Semiring R] [LinearOrder R] [IsStrictOrderedRing R]
    {A : Matrix ι ι R} {d : ι → R} (hd : ∀ i, 0 < d i) :
    (diagonal d * A).IsZMatrix ↔ A.IsZMatrix :=
  ⟨fun h ↦ isZMatrix_iff.mpr fun i j hij ↦ le_of_not_gt fun hpos ↦
    (by simpa [Matrix.diagonal_mul] using h.offDiag_nonpos hij : d i * A i j ≤ 0).not_gt
      (mul_pos (hd i) hpos), fun h ↦ h.diagonal_mul fun i ↦ (hd i).le⟩
end ZMatrixDiag

/-- Right scaling by a strictly positive diagonal matrix preserves nonsingular M-matrices. -/
theorem IsNonsingularMMatrix.mul_diagonal {A : Matrix ι ι ℝ} (hA : A.IsNonsingularMMatrix)
    {d : ι → ℝ} (hd : ∀ i, 0 < d i) : (A * diagonal d).IsNonsingularMMatrix :=
  isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr
    ⟨hA.isZMatrix.mul_diagonal fun i ↦ (hd i).le, hA.isPMatrix.mul_diagonal hd⟩

/-- Left scaling by a strictly positive diagonal matrix preserves nonsingular M-matrices. -/
theorem IsNonsingularMMatrix.diagonal_mul {A : Matrix ι ι ℝ} (hA : A.IsNonsingularMMatrix)
    {d : ι → ℝ} (hd : ∀ i, 0 < d i) : (diagonal d * A).IsNonsingularMMatrix :=
  isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr
    ⟨hA.isZMatrix.diagonal_mul fun i ↦ (hd i).le, hA.isPMatrix.diagonal_mul hd⟩

/-- Right scaling by a positive diagonal matrix preserves/reflects nonsingular M-matrices. -/
theorem isNonsingularMMatrix_mul_diagonal_iff {A : Matrix ι ι ℝ} {d : ι → ℝ}
    (hd : ∀ i, 0 < d i) : (A * diagonal d).IsNonsingularMMatrix ↔ A.IsNonsingularMMatrix := by
  simp only [isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix, isZMatrix_mul_diagonal_iff hd,
    isPMatrix_mul_diagonal_iff hd]

/-- Left scaling by a positive diagonal matrix preserves/reflects nonsingular M-matrices. -/
theorem isNonsingularMMatrix_diagonal_mul_iff {A : Matrix ι ι ℝ} {d : ι → ℝ}
    (hd : ∀ i, 0 < d i) : (diagonal d * A).IsNonsingularMMatrix ↔ A.IsNonsingularMMatrix := by
  simp only [isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix, isZMatrix_diagonal_mul_iff hd,
    isPMatrix_diagonal_mul_iff hd]

/-- Adding a nonnegative diagonal matrix preserves M-matrix status. -/
theorem IsMMatrix.add_diagonal {A : Matrix ι ι ℝ} (hA : A.IsMMatrix) {d : ι → ℝ}
    (hd : 0 ≤ d) : (A + diagonal d).IsMMatrix := by
  rw [isMMatrix_iff_isZMatrix_and_forall_add_smul_one] at hA ⊢
  exact ⟨hA.1.add (isZMatrix_diagonal d),
    fun ε hε ↦ by rw [add_right_comm]; exact (hA.2 ε hε).add_diagonal hd⟩

/-- Right multiplication by a nonnegative diagonal matrix preserves M-matrix status. -/
theorem IsMMatrix.mul_diagonal {A : Matrix ι ι ℝ} (hA : A.IsMMatrix) {d : ι → ℝ}
    (hd : ∀ i, 0 ≤ d i) : (A * diagonal d).IsMMatrix := by
  rw [isMMatrix_iff_isZMatrix_and_forall_principalMinor_nonneg]
  refine ⟨hA.isZMatrix.mul_diagonal hd, fun s ↦ ?_⟩
  rw [principalMinor_def, show (A * diagonal d).submatrix (Subtype.val : s → ι) Subtype.val =
      A.submatrix (Subtype.val : s → ι) Subtype.val * diagonal (fun i : s ↦ d i.1) by ext r c; simp,
    det_mul, det_diagonal, ← principalMinor_def]
  exact mul_nonneg (hA.principalMinor_nonneg s) (Finset.prod_nonneg fun i _ ↦ hd i.1)

/-- Left multiplication by a nonnegative diagonal matrix preserves M-matrix status. -/
theorem IsMMatrix.diagonal_mul {A : Matrix ι ι ℝ} (hA : A.IsMMatrix) {d : ι → ℝ}
    (hd : ∀ i, 0 ≤ d i) : (diagonal d * A).IsMMatrix := by
  simpa [transpose_mul, diagonal_transpose] using (hA.transpose.mul_diagonal hd).transpose

/-- Right scaling by a strictly positive diagonal matrix preserves and reflects M-matrix status. -/
theorem isMMatrix_mul_diagonal_iff {A : Matrix ι ι ℝ} {d : ι → ℝ} (hd : ∀ i, 0 < d i) :
    (A * diagonal d).IsMMatrix ↔ A.IsMMatrix :=
  ⟨fun h ↦ by simpa [Matrix.mul_assoc, diagonal_mul_diagonal, mul_inv_cancel₀ (hd _).ne'] using
    h.mul_diagonal fun i ↦ (inv_pos.mpr (hd i)).le, fun h ↦ h.mul_diagonal fun i ↦ (hd i).le⟩

/-- Left scaling by a strictly positive diagonal matrix preserves and reflects M-matrix status. -/
theorem isMMatrix_diagonal_mul_iff {A : Matrix ι ι ℝ} {d : ι → ℝ} (hd : ∀ i, 0 < d i) :
    (diagonal d * A).IsMMatrix ↔ A.IsMMatrix := by
  rw [← isMMatrix_transpose_iff, transpose_mul, diagonal_transpose,
    isMMatrix_mul_diagonal_iff hd, isMMatrix_transpose_iff]
end DiagonalScaling
end InverseNonnegAndTFAE

/-! ### 3. Entrywise comparison and diagonal-dominance criteria -/
section ComparisonAndDiagDom
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Inverse monotonicity**: if `A` is a nonsingular M-matrix, `B` is a Z-matrix, and `A ≤ B`
entrywise, then `B⁻¹ ≤ A⁻¹` entrywise. -/
theorem IsNonsingularMMatrix.inv_le_inv_of_le {A B : Matrix ι ι ℝ}
    (hA : A.IsNonsingularMMatrix) (hB : B.IsZMatrix) (hle : ∀ i j, A i j ≤ B i j) (i j : ι) :
    B⁻¹ i j ≤ A⁻¹ i j :=
  hA.inv_anti hB hle i j

/-- Every strictly row diagonally dominant real Z-matrix with positive diagonal is a nonsingular
M-matrix. -/
theorem IsZMatrix.isNonsingularMMatrix_of_isStrictlyRowDiagDominant_of_diag_pos
    {A : Matrix ι ι ℝ} (hZ : A.IsZMatrix) (hdom : A.IsStrictlyRowDiagDominant)
    (hdiag : ∀ i, 0 < A i i) : A.IsNonsingularMMatrix :=
  isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr
    ⟨hZ, isPMatrix_of_isStrictlyRowDiagDominant_of_diag_pos hdom hdiag⟩

/-- Every strictly column diagonally dominant real Z-matrix with positive diagonal is a nonsingular
M-matrix. -/
theorem IsZMatrix.isNonsingularMMatrix_of_isStrictlyColDiagDominant_of_diag_pos
    {A : Matrix ι ι ℝ} (hZ : A.IsZMatrix) (hdom : A.IsStrictlyColDiagDominant)
    (hdiag : ∀ i, 0 < A i i) : A.IsNonsingularMMatrix :=
  isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr
    ⟨hZ, isPMatrix_of_isStrictlyColDiagDominant_of_diag_pos hdom hdiag⟩

/-- Every real Z-matrix with strictly positive row sums is a nonsingular M-matrix. -/
theorem IsZMatrix.isNonsingularMMatrix_of_rowSum_pos {A : Matrix ι ι ℝ} (hZ : A.IsZMatrix)
    (hrow : ∀ i, 0 < ∑ j, A i j) : A.IsNonsingularMMatrix :=
  hZ.isNonsingularMMatrix_of_exists_pos_mulVec_pos
    ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, fun i ↦ by simpa [mulVec, dotProduct] using hrow i⟩

/-- Every real Z-matrix with strictly positive column sums is a nonsingular M-matrix. -/
theorem IsZMatrix.isNonsingularMMatrix_of_colSum_pos {A : Matrix ι ι ℝ} (hZ : A.IsZMatrix)
    (hcol : ∀ j, 0 < ∑ i, A i j) : A.IsNonsingularMMatrix :=
  (hZ.transpose.isNonsingularMMatrix_of_rowSum_pos hcol).transpose

/-- Every real Z-matrix with nonnegative row sums is an M-matrix. -/
theorem IsZMatrix.isMMatrix_of_rowSum_nonneg {A : Matrix ι ι ℝ} (hZ : A.IsZMatrix)
    (hrow : ∀ i, 0 ≤ ∑ j, A i j) : A.IsMMatrix := by
  rw [isMMatrix_iff_isZMatrix_and_forall_add_smul_one]
  refine ⟨hZ, fun ε hε ↦ (by rw [smul_one_eq_diagonal]; exact hZ.add (isZMatrix_diagonal _) :
    (A + ε • (1 : Matrix ι ι ℝ)).IsZMatrix).isNonsingularMMatrix_of_rowSum_pos fun i ↦ ?_⟩
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  linarith [hrow i]

/-- Every real Z-matrix with nonnegative column sums is an M-matrix. -/
theorem IsZMatrix.isMMatrix_of_colSum_nonneg {A : Matrix ι ι ℝ} (hZ : A.IsZMatrix)
    (hcol : ∀ j, 0 ≤ ∑ i, A i j) : A.IsMMatrix :=
  (hZ.transpose.isMMatrix_of_rowSum_nonneg hcol).transpose
end ComparisonAndDiagDom

/-! ### 4. Block Schur complement closure and column/row-sum preservation -/
section BlockSchur
/-- Block characterization of `Matrix.IsZMatrix` for `Matrix.fromBlocks A B C D`. -/
@[simp, grind =]
theorem fromBlocks_isZMatrix_iff {m n R : Type*} [LE R] [Zero R] {A : Matrix m m R}
    {B : Matrix m n R} {C : Matrix n m R} {D : Matrix n n R} :
    (fromBlocks A B C D).IsZMatrix ↔
      A.IsZMatrix ∧ D.IsZMatrix ∧ (∀ i j, B i j ≤ 0) ∧ (∀ i j, C i j ≤ 0) := by
  rw [isZMatrix_iff, isZMatrix_iff, isZMatrix_iff]
  refine ⟨fun h ↦ ⟨fun _ _ hij ↦ h (Sum.inl_injective.ne hij),
    fun _ _ hij ↦ h (Sum.inr_injective.ne hij),
    fun _ _ ↦ h Sum.inl_ne_inr, fun _ _ ↦ h Sum.inr_ne_inl⟩, ?_⟩
  rintro ⟨hA, hD, hB, hC⟩ (i | i) (j | j) hij
  · exact hA fun heq ↦ hij (by subst heq; rfl)
  · exact hB i j
  · exact hC i j
  · exact hD fun heq ↦ hij (by subst heq; rfl)

section BlockAlgebra
section DetAndInv
variable {m n R : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [CommRing R]

/-- Block determinant factorization around an invertible top-left block `A` in terms of `A⁻¹`. -/
theorem det_fromBlocks_eq_mul_schurComplement₁₁ (A : Matrix m m R) (B : Matrix m n R)
    (C : Matrix n m R) (D : Matrix n n R) (hA : IsUnit A) :
    (fromBlocks A B C D).det = A.det * (D - C * A⁻¹ * B).det := by
  cases hA.nonempty_invertible; simpa [invOf_eq_nonsing_inv] using det_fromBlocks₁₁ A B C D

/-- Block determinant factorization around an invertible bottom-right block `D` in terms of
`D⁻¹`. -/
theorem det_fromBlocks_eq_mul_schurComplement₂₂ (A : Matrix m m R) (B : Matrix m n R)
    (C : Matrix n m R) (D : Matrix n n R) (hD : IsUnit D) :
    (fromBlocks A B C D).det = D.det * (A - B * D⁻¹ * C).det := by
  cases hD.nonempty_invertible; simpa [invOf_eq_nonsing_inv] using det_fromBlocks₂₂ A B C D

/-- Under invertibility of `A` and `fromBlocks A B C D`, `D - C * A⁻¹ * B` is invertible and
equals the inverse of the `(2, 2)` block of `(fromBlocks A B C D)⁻¹`. -/
theorem inv_fromBlocks_toBlocks₂₂_of_isUnit (A : Matrix m m R) (B : Matrix m n R)
    (C : Matrix n m R) (D : Matrix n n R) (hA : IsUnit A) (hM : IsUnit (fromBlocks A B C D)) :
    IsUnit (D - C * A⁻¹ * B) ∧ (fromBlocks A B C D)⁻¹.toBlocks₂₂ = (D - C * A⁻¹ * B)⁻¹ := by
  cases hA.nonempty_invertible; cases hM.nonempty_invertible
  let _ : Invertible (D - C * ⅟A * B) := invertibleOfFromBlocks₁₁Invertible A B C D
  have hinv := invOf_fromBlocks₁₁_eq A B C D; simp only [invOf_eq_nonsing_inv] at hinv
  exact ⟨by simpa [invOf_eq_nonsing_inv] using isUnit_of_invertible (D - C * ⅟A * B),
    by rw [hinv, toBlocks_fromBlocks₂₂]⟩
end DetAndInv

section VecIdentities
variable {m n R : Type*} [Fintype m] [DecidableEq m] [Fintype n] [CommRing R]

/-- Right vector identity for the Schur complement `D - C * A⁻¹ * B` around an invertible `A`. -/
theorem schurComplement₁₁_mulVec (A : Matrix m m R) (B : Matrix m n R) (C : Matrix n m R)
    (D : Matrix n n R) (hA : IsUnit A) (r₁ : m → R) (r₂ : n → R) :
    (D - C * A⁻¹ * B) *ᵥ r₂ = (C *ᵥ r₁ + D *ᵥ r₂) - C *ᵥ (A⁻¹ *ᵥ (A *ᵥ r₁ + B *ᵥ r₂)) := by
  rw [mulVec_add, mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det A).mp hA), one_mulVec,
    mulVec_add, sub_mulVec, ← mulVec_mulVec r₂ (C * A⁻¹) B, ← mulVec_mulVec (B *ᵥ r₂) C A⁻¹]
  abel

/-- Left vector identity for the Schur complement `D - C * A⁻¹ * B` around an invertible `A`. -/
theorem vecMul_schurComplement₁₁ (A : Matrix m m R) (B : Matrix m n R) (C : Matrix n m R)
    (D : Matrix n n R) (hA : IsUnit A) (l₁ : m → R) (l₂ : n → R) :
    l₂ ᵥ* (D - C * A⁻¹ * B) = (l₁ ᵥ* B + l₂ ᵥ* D) - ((l₁ ᵥ* A + l₂ ᵥ* C) ᵥ* A⁻¹) ᵥ* B := by
  rw [add_vecMul, vecMul_vecMul, mul_nonsing_inv _ ((isUnit_iff_isUnit_det A).mp hA), vecMul_one,
    add_vecMul, vecMul_sub, ← vecMul_vecMul l₂ (C * A⁻¹) B, ← vecMul_vecMul l₂ C A⁻¹]
  abel

/-- Annihilation of a block vector by `fromBlocks A B C D` passes to `D - C * A⁻¹ * B`. -/
theorem schurComplement₁₁_mulVec_eq_zero_of_fromBlocks_mulVec_eq_zero {A : Matrix m m R}
    {B : Matrix m n R} {C : Matrix n m R} {D : Matrix n n R} (hA : IsUnit A)
    {r₁ : m → R} {r₂ : n → R} (hzero : fromBlocks A B C D *ᵥ Sum.elim r₁ r₂ = 0) :
    (D - C * A⁻¹ * B) *ᵥ r₂ = 0 := by
  rw [schurComplement₁₁_mulVec A B C D hA r₁ r₂,
    (funext fun i ↦ by simpa [fromBlocks_mulVec] using congrFun hzero (Sum.inl i) :
      A *ᵥ r₁ + B *ᵥ r₂ = 0),
    (funext fun i ↦ by simpa [fromBlocks_mulVec] using congrFun hzero (Sum.inr i) :
      C *ᵥ r₁ + D *ᵥ r₂ = 0), mulVec_zero, mulVec_zero, sub_zero]

/-- Left annihilation of a block vector by `fromBlocks A B C D` passes to `D - C * A⁻¹ * B`. -/
theorem vecMul_schurComplement₁₁_eq_zero_of_vecMul_fromBlocks_eq_zero {A : Matrix m m R}
    {B : Matrix m n R} {C : Matrix n m R} {D : Matrix n n R} (hA : IsUnit A)
    {l₁ : m → R} {l₂ : n → R} (hzero : Sum.elim l₁ l₂ ᵥ* fromBlocks A B C D = 0) :
    l₂ ᵥ* (D - C * A⁻¹ * B) = 0 := by
  rw [vecMul_schurComplement₁₁ A B C D hA l₁ l₂,
    (funext fun i ↦ by simpa [vecMul_fromBlocks] using congrFun hzero (Sum.inl i) :
      l₁ ᵥ* A + l₂ ᵥ* C = 0),
    (funext fun j ↦ by simpa [vecMul_fromBlocks] using congrFun hzero (Sum.inr j) :
      l₁ ᵥ* B + l₂ ᵥ* D = 0), zero_vecMul, zero_vecMul, sub_zero]
end VecIdentities
end BlockAlgebra

section BlockMMatrix
section BlockZMatrixSchur
variable {m n : Type*} [Fintype m] [DecidableEq m]

/-- Entrywise upper bound: when `fromBlocks A B C D` is a Z-matrix and `A` is a nonsingular
M-matrix, `(C * A⁻¹ * B)` is entrywise nonnegative, so `D - C * A⁻¹ * B ≤ D` entrywise. -/
theorem IsZMatrix.schurComplement₁₁_le_toBlocks₂₂ {A : Matrix m m ℝ} {B : Matrix m n ℝ}
    {C : Matrix n m ℝ} {D : Matrix n n ℝ} (hZ : (fromBlocks A B C D).IsZMatrix)
    (hA : A.IsNonsingularMMatrix) (i j : n) : (D - C * A⁻¹ * B) i j ≤ D i j := by
  obtain ⟨_, _, hB, hC⟩ := fromBlocks_isZMatrix_iff.mp hZ
  have hCAB : (C * A⁻¹ * B).IsEntrywiseNonneg := by
    rw [show C * A⁻¹ * B = (-C) * A⁻¹ * (-B) by simp [Matrix.neg_mul, Matrix.mul_neg]]
    exact ((isEntrywiseNonneg_iff.mpr fun r c ↦ neg_nonneg.mpr (hC r c)).mul
      hA.inv_isEntrywiseNonneg).mul (isEntrywiseNonneg_iff.mpr fun r c ↦ neg_nonneg.mpr (hB r c))
  exact sub_le_self _ (hCAB.apply i j)

/-- The Schur complement `D - C * A⁻¹ * B` of a block Z-matrix around a nonsingular M-matrix
pivot `A` is a Z-matrix. -/
theorem IsZMatrix.schurComplement₁₁_of_fromBlocks {A : Matrix m m ℝ} {B : Matrix m n ℝ}
    {C : Matrix n m ℝ} {D : Matrix n n ℝ} (hZ : (fromBlocks A B C D).IsZMatrix)
    (hA : A.IsNonsingularMMatrix) : (D - C * A⁻¹ * B).IsZMatrix :=
  isZMatrix_iff.mpr fun i j hij ↦
    (hZ.schurComplement₁₁_le_toBlocks₂₂ hA i j).trans
      ((fromBlocks_isZMatrix_iff.mp hZ).2.1.offDiag_nonpos hij)
end BlockZMatrixSchur

/-- The complementary Schur complement `A - B * D⁻¹ * C` of a block Z-matrix around a nonsingular
M-matrix pivot `D` is a Z-matrix. -/
theorem IsZMatrix.schurComplement₂₂_of_fromBlocks {m n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix m m ℝ} {B : Matrix m n ℝ} {C : Matrix n m ℝ} {D : Matrix n n ℝ}
    (hZ : (fromBlocks A B C D).IsZMatrix) (hD : D.IsNonsingularMMatrix) :
    (A - B * D⁻¹ * C).IsZMatrix :=
  (by simpa [fromBlocks_submatrix_sum_swap_sum_swap] using
    (isZMatrix_submatrix_equiv (Equiv.sumComm n m)).mpr hZ :
      (fromBlocks D C B A).IsZMatrix).schurComplement₁₁_of_fromBlocks hD

section BlockBoth
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- The Schur complement `D - C * A⁻¹ * B` of a block nonsingular M-matrix is a nonsingular
M-matrix. -/
theorem IsNonsingularMMatrix.schurComplement₁₁ {A : Matrix m m ℝ} {B : Matrix m n ℝ}
    {C : Matrix n m ℝ} {D : Matrix n n ℝ} (hM : (fromBlocks A B C D).IsNonsingularMMatrix) :
    (D - C * A⁻¹ * B).IsNonsingularMMatrix := by
  have hA : A.IsNonsingularMMatrix := hM.submatrix_injective Sum.inl_injective
  obtain ⟨hu, hinv_eq⟩ := inv_fromBlocks_toBlocks₂₂_of_isUnit A B C D hA.isUnit hM.isUnit
  exact
    (hM.isZMatrix.schurComplement₁₁_of_fromBlocks hA).isNonsingularMMatrix_of_inv_isEntrywiseNonneg
      hu (by rw [← hinv_eq]; exact isEntrywiseNonneg_iff.mpr fun i j ↦ hM.inv_nonneg _ _)

/-- The complementary Schur complement `A - B * D⁻¹ * C` of a block nonsingular M-matrix is a
nonsingular M-matrix. -/
theorem IsNonsingularMMatrix.schurComplement₂₂ {A : Matrix m m ℝ} {B : Matrix m n ℝ}
    {C : Matrix n m ℝ} {D : Matrix n n ℝ} (hM : (fromBlocks A B C D).IsNonsingularMMatrix) :
    (A - B * D⁻¹ * C).IsNonsingularMMatrix :=
  (by simpa [fromBlocks_submatrix_sum_swap_sum_swap] using
    hM.submatrix_equiv (Equiv.sumComm n m) :
      (fromBlocks D C B A).IsNonsingularMMatrix).schurComplement₁₁

/-- **Block Schur characterization of nonsingular M-matrices**: if `M = fromBlocks A B C D` is a
Z-matrix and `A` is a nonsingular M-matrix, then `M` is a nonsingular M-matrix iff `D - C * A⁻¹ * B`
is a nonsingular M-matrix. -/
theorem isNonsingularMMatrix_fromBlocks_iff_of_isZMatrix₁₁ {A : Matrix m m ℝ} {B : Matrix m n ℝ}
    {C : Matrix n m ℝ} {D : Matrix n n ℝ} (hZ : (fromBlocks A B C D).IsZMatrix)
    (hA : A.IsNonsingularMMatrix) :
    (fromBlocks A B C D).IsNonsingularMMatrix ↔ (D - C * A⁻¹ * B).IsNonsingularMMatrix := by
  refine ⟨IsNonsingularMMatrix.schurComplement₁₁, fun hS ↦ ?_⟩
  cases hA.isUnit.nonempty_invertible; cases hS.isUnit.nonempty_invertible
  have hinv_S : Invertible (D - C * ⅟A * B) := by rw [invOf_eq_nonsing_inv]; infer_instance
  let _ : Invertible (fromBlocks A B C D) := fromBlocks₁₁Invertible A B C D
  have hinv_eq := invOf_fromBlocks₁₁_eq A B C D; simp only [invOf_eq_nonsing_inv] at hinv_eq
  obtain ⟨_, _, hB, hC⟩ := fromBlocks_isZMatrix_iff.mp hZ
  have hnegB : (-B).IsEntrywiseNonneg := isEntrywiseNonneg_iff.mpr fun r c ↦ neg_nonneg.mpr (hB r c)
  have hnegC : (-C).IsEntrywiseNonneg := isEntrywiseNonneg_iff.mpr fun r c ↦ neg_nonneg.mpr (hC r c)
  have hAinv := hA.inv_isEntrywiseNonneg; have hSinv := hS.inv_isEntrywiseNonneg
  refine hZ.isNonsingularMMatrix_of_inv_isEntrywiseNonneg (isUnit_of_invertible _) ?_
  rw [hinv_eq, isEntrywiseNonneg_iff]
  rintro (i | i) (j | j)
  · refine (show (A⁻¹ + A⁻¹ * B * (D - C * A⁻¹ * B)⁻¹ * C * A⁻¹).IsEntrywiseNonneg from by
      rw [show A⁻¹ * B * (D - C * A⁻¹ * B)⁻¹ * C * A⁻¹ =
        A⁻¹ * (-B) * (D - C * A⁻¹ * B)⁻¹ * (-C) * A⁻¹ by simp [Matrix.mul_neg, Matrix.neg_mul]]
      exact hAinv.add ((((hAinv.mul hnegB).mul hSinv).mul hnegC).mul hAinv)).apply i j
  · refine (show (-(A⁻¹ * B * (D - C * A⁻¹ * B)⁻¹)).IsEntrywiseNonneg from by
      rw [show -(A⁻¹ * B * (D - C * A⁻¹ * B)⁻¹) = A⁻¹ * (-B) * (D - C * A⁻¹ * B)⁻¹ by
        simp [Matrix.mul_neg, Matrix.neg_mul]]
      exact (hAinv.mul hnegB).mul hSinv).apply i j
  · refine (show (-((D - C * A⁻¹ * B)⁻¹ * C * A⁻¹)).IsEntrywiseNonneg from by
      rw [show -((D - C * A⁻¹ * B)⁻¹ * C * A⁻¹) = (D - C * A⁻¹ * B)⁻¹ * (-C) * A⁻¹ by
        simp [Matrix.mul_neg, Matrix.neg_mul]]
      exact (hSinv.mul hnegC).mul hAinv).apply i j
  · exact hSinv.apply i j

/-- Complementary block Schur characterization of nonsingular M-matrices around `D`. -/
theorem isNonsingularMMatrix_fromBlocks_iff_of_isZMatrix₂₂ {A : Matrix m m ℝ} {B : Matrix m n ℝ}
    {C : Matrix n m ℝ} {D : Matrix n n ℝ} (hZ : (fromBlocks A B C D).IsZMatrix)
    (hD : D.IsNonsingularMMatrix) :
    (fromBlocks A B C D).IsNonsingularMMatrix ↔ (A - B * D⁻¹ * C).IsNonsingularMMatrix := by
  have heq : (fromBlocks A B C D).IsNonsingularMMatrix ↔
      (fromBlocks D C B A).IsNonsingularMMatrix := by
    simpa [fromBlocks_submatrix_sum_swap_sum_swap] using
      (isNonsingularMMatrix_submatrix_equiv_iff (A := fromBlocks A B C D) (Equiv.sumComm n m)).symm
  exact heq.trans <| isNonsingularMMatrix_fromBlocks_iff_of_isZMatrix₁₁ (by
    simpa [fromBlocks_submatrix_sum_swap_sum_swap] using
      (isZMatrix_submatrix_equiv (Equiv.sumComm n m)).mpr hZ) hD

/-- If `fromBlocks A B C D` is an M-matrix and `A` is a nonsingular M-matrix, then the Schur
complement `D - C * A⁻¹ * B` is an M-matrix. -/
theorem IsMMatrix.schurComplement₁₁ {A : Matrix m m ℝ} {B : Matrix m n ℝ}
    {C : Matrix n m ℝ} {D : Matrix n n ℝ} (hM : (fromBlocks A B C D).IsMMatrix)
    (hA : A.IsNonsingularMMatrix) : (D - C * A⁻¹ * B).IsMMatrix := by
  rw [isMMatrix_iff_isZMatrix_and_forall_principalMinor_nonneg]
  refine ⟨hM.isZMatrix.schurComplement₁₁_of_fromBlocks hA, fun s ↦ ?_⟩
  let S : ℝ → Matrix n n ℝ := fun δ ↦
    (D + δ • (1 : Matrix n n ℝ)) - C * (A + δ • (1 : Matrix m m ℝ))⁻¹ * B
  have hS_pos : ∀ δ : ℝ, 0 < δ → 0 ≤ (S δ).principalMinor s := fun δ hδ ↦ by
    have hadd : fromBlocks A B C D + δ • (1 : Matrix (m ⊕ n) (m ⊕ n) ℝ) =
        fromBlocks (A + δ • 1) B C (D + δ • 1) := by ext (i | i) (j | j) <;> simp [Matrix.one_apply]
    have hMδ := (isMMatrix_iff_isZMatrix_and_forall_add_smul_one.mp hM).2 δ hδ
    rw [hadd] at hMδ; exact hMδ.schurComplement₁₁.isMMatrix.principalMinor_nonneg s
  have hcontAt_inv : ContinuousAt (fun δ : ℝ ↦ (A + δ • (1 : Matrix m m ℝ))⁻¹) 0 :=
    ContinuousAt.comp (continuousAt_matrix_inv (A + (0 : ℝ) • 1) (by
      rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from Ring.inverse_eq_inv']
      exact continuousAt_inv₀ (by simpa using hA.det_ne_zero)))
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
  have hS_contAt : ContinuousAt S 0 :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousAt.sub
      (((continuous_const.matrix_mul continuous_id).matrix_mul
        continuous_const).continuousAt.comp hcontAt_inv)
  have hsub_contAt : ContinuousAt (fun δ : ℝ ↦
      (S δ).submatrix (Subtype.val : s → n) (Subtype.val : s → n)) 0 :=
    continuousAt_pi.mpr fun r ↦ continuousAt_pi.mpr fun c ↦
      (continuous_apply_apply r.1 c.1).continuousAt.comp hS_contAt
  have htend : Tendsto (fun δ : ℝ ↦ (S δ).principalMinor s) (𝓝[>] 0)
      (𝓝 ((D - C * A⁻¹ * B).principalMinor s)) := by
    rw [show D - C * A⁻¹ * B = S 0 by simp [S]]; simp only [principalMinor_def]
    exact (continuous_id.matrix_det.continuousAt.comp hsub_contAt).continuousWithinAt
  exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall hS_pos)

/-- Complementary Schur complement closure for M-matrices around `D`. -/
theorem IsMMatrix.schurComplement₂₂ {A : Matrix m m ℝ} {B : Matrix m n ℝ}
    {C : Matrix n m ℝ} {D : Matrix n n ℝ} (hM : (fromBlocks A B C D).IsMMatrix)
    (hD : D.IsNonsingularMMatrix) : (A - B * D⁻¹ * C).IsMMatrix :=
  (by simpa [fromBlocks_submatrix_sum_swap_sum_swap] using
    hM.submatrix_equiv (Equiv.sumComm n m) : (fromBlocks D C B A).IsMMatrix).schurComplement₁₁ hD

/-- **Block Schur characterization of M-matrices**: if `M = fromBlocks A B C D` is a Z-matrix and
`A` is a nonsingular M-matrix, then `M` is an M-matrix iff `D - C * A⁻¹ * B` is an M-matrix. -/
theorem isMMatrix_fromBlocks_iff_of_isZMatrix₁₁ {A : Matrix m m ℝ} {B : Matrix m n ℝ}
    {C : Matrix n m ℝ} {D : Matrix n n ℝ} (hZ : (fromBlocks A B C D).IsZMatrix)
    (hA : A.IsNonsingularMMatrix) :
    (fromBlocks A B C D).IsMMatrix ↔ (D - C * A⁻¹ * B).IsMMatrix := by
  refine ⟨fun hM ↦ hM.schurComplement₁₁ hA, fun hS ↦ ?_⟩
  rw [isMMatrix_iff_isZMatrix_and_forall_add_smul_one]; refine ⟨hZ, fun ε hε ↦ ?_⟩
  have hadd : fromBlocks A B C D + ε • (1 : Matrix (m ⊕ n) (m ⊕ n) ℝ) =
      fromBlocks (A + ε • 1) B C (D + ε • 1) := by ext (i | i) (j | j) <;> simp [Matrix.one_apply]
  have hZε : (fromBlocks (A + ε • (1 : Matrix m m ℝ)) B C
      (D + ε • (1 : Matrix n n ℝ))).IsZMatrix := by
    rw [← hadd, smul_one_eq_diagonal]; exact hZ.add (isZMatrix_diagonal _)
  have hAε : (A + ε • (1 : Matrix m m ℝ)).IsNonsingularMMatrix := by
    rw [smul_one_eq_diagonal]; exact hA.add_diagonal fun _ ↦ hε.le
  rw [hadd, isNonsingularMMatrix_fromBlocks_iff_of_isZMatrix₁₁ hZε hAε]
  obtain ⟨_, _, hB, hC⟩ := fromBlocks_isZMatrix_iff.mp hZ
  have hinv_diff : (A⁻¹ - (A + ε • (1 : Matrix m m ℝ))⁻¹).IsEntrywiseNonneg :=
    isEntrywiseNonneg_iff.mpr fun r c ↦ sub_nonneg.mpr <| hA.inv_le_inv_of_le hAε.isZMatrix
      (fun a b ↦ by by_cases hab : a = b <;> simp [hab, hε.le]) r c
  have hdiff_eq : (D + ε • (1 : Matrix n n ℝ) - C * (A + ε • (1 : Matrix m m ℝ))⁻¹ * B) -
      (D - C * A⁻¹ * B + ε • (1 : Matrix n n ℝ)) =
      (-C) * (A⁻¹ - (A + ε • (1 : Matrix m m ℝ))⁻¹) * (-B) := by
    simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_sub, Matrix.sub_mul]; abel
  refine ((isMMatrix_iff_isZMatrix_and_forall_add_smul_one.mp hS).2 ε hε).of_le_of_isZMatrix
    (hZε.schurComplement₁₁_of_fromBlocks hAε) fun i j ↦ sub_nonneg.mp <| by
      change 0 ≤ ((D + ε • (1 : Matrix n n ℝ) - C * (A + ε • (1 : Matrix m m ℝ))⁻¹ * B) -
        (D - C * A⁻¹ * B + ε • (1 : Matrix n n ℝ))) i j
      rw [hdiff_eq]; exact (((isEntrywiseNonneg_iff.mpr fun r c ↦ neg_nonneg.mpr (hC r c)).mul
        hinv_diff).mul (isEntrywiseNonneg_iff.mpr fun r c ↦ neg_nonneg.mpr (hB r c))).apply i j

/-- Complementary block Schur characterization of M-matrices around `D`. -/
theorem isMMatrix_fromBlocks_iff_of_isZMatrix₂₂ {A : Matrix m m ℝ} {B : Matrix m n ℝ}
    {C : Matrix n m ℝ} {D : Matrix n n ℝ} (hZ : (fromBlocks A B C D).IsZMatrix)
    (hD : D.IsNonsingularMMatrix) :
    (fromBlocks A B C D).IsMMatrix ↔ (A - B * D⁻¹ * C).IsMMatrix := by
  have heq : (fromBlocks A B C D).IsMMatrix ↔ (fromBlocks D C B A).IsMMatrix := by
    simpa [fromBlocks_submatrix_sum_swap_sum_swap] using
      (isMMatrix_submatrix_equiv_iff (A := fromBlocks A B C D) (Equiv.sumComm n m)).symm
  exact heq.trans <| isMMatrix_fromBlocks_iff_of_isZMatrix₁₁ (by
    simpa [fromBlocks_submatrix_sum_swap_sum_swap] using
      (isZMatrix_submatrix_equiv (Equiv.sumComm n m)).mpr hZ) hD

/-- When `[Nonempty n]` and `fromBlocks A B C D` is an almost non-singular M-matrix, `A` is a
nonsingular M-matrix and `D - C * A⁻¹ * B` is an almost non-singular M-matrix (with `det = 0` and
block-irreducibility preserved whenever `(fromBlocks A B C D).det = 0`). -/
theorem IsAlmostNonsingularMMatrix.schurComplement₁₁ [Nonempty n] {A : Matrix m m ℝ}
    {B : Matrix m n ℝ} {C : Matrix n m ℝ} {D : Matrix n n ℝ}
    (hM : (fromBlocks A B C D).IsAlmostNonsingularMMatrix) :
    A.IsNonsingularMMatrix ∧ (D - C * A⁻¹ * B).IsAlmostNonsingularMMatrix ∧
      ((fromBlocks A B C D).det = 0 →
        (D - C * A⁻¹ * B).det = 0 ∧ (D - C * A⁻¹ * B).IsBlockIrreducible) := by
  obtain ⟨j₀⟩ := ‹Nonempty n›
  have hA : A.IsNonsingularMMatrix := hM.submatrix_injective_isNonsingularMMatrix Sum.inl_injective
    ⟨Sum.inr j₀, by rintro ⟨_, h⟩; cases h⟩
  have hSZ := hM.isZMatrix.schurComplement₁₁_of_fromBlocks hA
  have hdet_eq := det_fromBlocks_eq_mul_schurComplement₁₁ A B C D hA.isUnit
  have hS_almost : (D - C * A⁻¹ * B).IsAlmostNonsingularMMatrix := by
    refine isAlmostNonsingularMMatrix_iff.mpr ⟨hSZ,
      nonneg_of_mul_nonneg_right (hdet_eq ▸ hM.det_nonneg) hA.det_pos, fun s _ hs_ne ↦ ?_⟩
    obtain ⟨j₁, hj₁⟩ : ∃ j : n, j ∉ s := by
      by_contra hall; push Not at hall; exact hs_ne (Finset.eq_univ_iff_forall.mpr hall)
    let f : m ⊕ s → m ⊕ n := Sum.map id Subtype.val
    have hnsurj : ∃ x : m ⊕ n, x ∉ Set.range f := ⟨Sum.inr j₁, by
      rintro ⟨x | x, hx⟩ <;> [cases hx; exact hj₁ ((Sum.inr.inj hx) ▸ x.2)]⟩
    have hsub_det := (hM.submatrix_injective_isNonsingularMMatrix
      (Sum.map_injective.mpr ⟨Function.injective_id, Subtype.val_injective⟩) hnsurj).det_pos
    rw [show (fromBlocks A B C D).submatrix f f = fromBlocks A (B.submatrix id Subtype.val)
        (C.submatrix Subtype.val id) (D.submatrix Subtype.val Subtype.val) by
          ext (r | r) (c | c) <;> rfl,
      det_fromBlocks_eq_mul_schurComplement₁₁ _ _ _ _ hA.isUnit,
      show D.submatrix (Subtype.val : s → n) (Subtype.val : s → n) -
        C.submatrix (Subtype.val : s → n) id * A⁻¹ * B.submatrix id (Subtype.val : s → n) =
        (D - C * A⁻¹ * B).submatrix (Subtype.val : s → n) (Subtype.val : s → n) by
          ext r c; simp [Matrix.mul_apply], ← principalMinor_def] at hsub_det
    exact pos_of_mul_pos_right hsub_det hA.det_pos.le
  refine ⟨hA, hS_almost, fun hdet0 ↦ ?_⟩
  have hSdet0 : (D - C * A⁻¹ * B).det = 0 := by
    rw [hdet0] at hdet_eq; exact (mul_eq_zero.mp hdet_eq.symm).resolve_left hA.det_ne_zero
  exact ⟨hSdet0, ((hSZ.isAlmostNonsingularMMatrix_and_det_eq_zero_iff).mp ⟨hS_almost, hSdet0⟩).1⟩

end BlockBoth

section ColumnAndRowSums

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]

/-- When `fromBlocks A B C D` is a Z-matrix and `A` is a nonsingular M-matrix, every vector
`Sum.elim r₁ r₂` mapped into the nonnegative orthant yields
`C *ᵥ r₁ + D *ᵥ r₂ ≤ (D - C * A⁻¹ * B) *ᵥ r₂` and `0 ≤ (D - C * A⁻¹ * B) *ᵥ r₂`. -/
theorem schurComplement₁₁_mulVec_nonneg {A : Matrix m m ℝ} {B : Matrix m n ℝ}
    {C : Matrix n m ℝ} {D : Matrix n n ℝ} (hZ : (fromBlocks A B C D).IsZMatrix)
    (hA : A.IsNonsingularMMatrix) {r₁ : m → ℝ} {r₂ : n → ℝ}
    (hr : ∀ x, 0 ≤ (fromBlocks A B C D *ᵥ Sum.elim r₁ r₂) x) :
    (∀ i, (C *ᵥ r₁ + D *ᵥ r₂) i ≤ ((D - C * A⁻¹ * B) *ᵥ r₂) i) ∧
      ∀ i, 0 ≤ ((D - C * A⁻¹ * B) *ᵥ r₂) i := by
  have h1 : ∀ i, 0 ≤ (A *ᵥ r₁ + B *ᵥ r₂) i := fun i ↦ by
    simpa [fromBlocks_mulVec] using hr (Sum.inl i)
  have h2 : ∀ i, 0 ≤ (C *ᵥ r₁ + D *ᵥ r₂) i := fun i ↦ by
    simpa [fromBlocks_mulVec] using hr (Sum.inr i)
  have hterm : ∀ i, 0 ≤ ((-C * A⁻¹) *ᵥ (A *ᵥ r₁ + B *ᵥ r₂)) i :=
    ((isEntrywiseNonneg_iff.mpr fun r c ↦ neg_nonneg.mpr
      ((fromBlocks_isZMatrix_iff.mp hZ).2.2.2 r c)).mul hA.inv_isEntrywiseNonneg).mulVec_nonneg h1
  have hle : ∀ i, (C *ᵥ r₁ + D *ᵥ r₂) i ≤ ((D - C * A⁻¹ * B) *ᵥ r₂) i := fun i ↦ by
    rw [schurComplement₁₁_mulVec A B C D hA.isUnit r₁ r₂, Pi.sub_apply,
      mulVec_mulVec (A *ᵥ r₁ + B *ᵥ r₂) C A⁻¹]
    have hneg : -((C * A⁻¹) *ᵥ (A *ᵥ r₁ + B *ᵥ r₂)) i =
        ((-C * A⁻¹) *ᵥ (A *ᵥ r₁ + B *ᵥ r₂)) i := by simp [Matrix.neg_mul, neg_mulVec]
    linarith [hterm i]
  exact ⟨hle, fun i ↦ (h2 i).trans (hle i)⟩

/-- Dual left-vector inequality: when `fromBlocks A B C D` is a Z-matrix and `A` is a nonsingular
M-matrix, every left vector `Sum.elim l₁ l₂` with `0 ≤ Sum.elim l₁ l₂ ᵥ* fromBlocks A B C D`
gives `l₁ ᵥ* B + l₂ ᵥ* D ≤ l₂ ᵥ* (D - C * A⁻¹ * B)` and `0 ≤ l₂ ᵥ* (D - C * A⁻¹ * B)`. -/
theorem vecMul_schurComplement₁₁_nonneg {A : Matrix m m ℝ} {B : Matrix m n ℝ}
    {C : Matrix n m ℝ} {D : Matrix n n ℝ} (hZ : (fromBlocks A B C D).IsZMatrix)
    (hA : A.IsNonsingularMMatrix) {l₁ : m → ℝ} {l₂ : n → ℝ}
    (hl : ∀ j, 0 ≤ (Sum.elim l₁ l₂ ᵥ* fromBlocks A B C D) j) :
    (∀ j, (l₁ ᵥ* B + l₂ ᵥ* D) j ≤ (l₂ ᵥ* (D - C * A⁻¹ * B)) j) ∧
      ∀ j, 0 ≤ (l₂ ᵥ* (D - C * A⁻¹ * B)) j := by
  have hres := schurComplement₁₁_mulVec_nonneg (fromBlocks_transpose _ _ _ _ ▸ hZ.transpose)
    hA.transpose fun i ↦ by rw [← fromBlocks_transpose, mulVec_transpose]; exact hl i
  have htr : l₂ ᵥ* (D - C * A⁻¹ * B) = (Dᵀ - Bᵀ * Aᵀ⁻¹ * Cᵀ) *ᵥ l₂ := by
    rw [← mulVec_transpose, transpose_sub, transpose_mul, transpose_mul, transpose_nonsing_inv,
      Matrix.mul_assoc]
  exact ⟨fun j ↦ by simpa [htr, mulVec_transpose] using hres.1 j,
    fun j ↦ by simpa [htr] using hres.2 j⟩

/-- **Column-sum nonnegativity under Schur elimination**: if `fromBlocks A B C D` is a Z-matrix
with nonnegative column sums and `A` is a nonsingular M-matrix, then `D - C * A⁻¹ * B` has
nonnegative column sums. -/
theorem schurComplement₁₁_colSum_nonneg {A : Matrix m m ℝ} {B : Matrix m n ℝ}
    {C : Matrix n m ℝ} {D : Matrix n n ℝ} (hZ : (fromBlocks A B C D).IsZMatrix)
    (hA : A.IsNonsingularMMatrix)
    (hcol₁ : ∀ j : m, 0 ≤ (∑ i : m, A i j) + ∑ i : n, C i j)
    (hcol₂ : ∀ j : n, 0 ≤ (∑ i : m, B i j) + ∑ i : n, D i j) (j : n) :
    0 ≤ ∑ i : n, (D - C * A⁻¹ * B) i j := by
  simpa [vecMul, dotProduct] using (vecMul_schurComplement₁₁_nonneg hZ hA
    (l₁ := fun _ ↦ 1) (l₂ := fun _ ↦ 1) (by
      rintro (k | k) <;> simpa [vecMul_fromBlocks, vecMul, dotProduct] using
        (by first | exact hcol₁ k | exact hcol₂ k))).2 j

/-- **Zero column-sum preservation under Schur elimination**: if `fromBlocks A B C D` has zero
column sums and `A` is invertible, then `D - C * A⁻¹ * B` has zero column sums. -/
theorem schurComplement₁₁_colSum_eq_zero {R : Type*} [CommRing R] {A : Matrix m m R}
    {B : Matrix m n R} {C : Matrix n m R} {D : Matrix n n R} (hA : IsUnit A)
    (hcol₁ : ∀ j : m, (∑ i : m, A i j) + ∑ i : n, C i j = 0)
    (hcol₂ : ∀ j : n, (∑ i : m, B i j) + ∑ i : n, D i j = 0) (j : n) :
    ∑ i : n, (D - C * A⁻¹ * B) i j = 0 := by
  simpa [vecMul, dotProduct] using
    congrFun (vecMul_schurComplement₁₁_eq_zero_of_vecMul_fromBlocks_eq_zero hA
      (l₁ := fun _ ↦ 1) (l₂ := fun _ ↦ 1) (by
        ext (k | k) <;> simpa [vecMul_fromBlocks, vecMul, dotProduct] using
          (by first | exact hcol₁ k | exact hcol₂ k))) j

/-- **Row-sum nonnegativity under Schur elimination**: if `fromBlocks A B C D` is a Z-matrix with
nonnegative row sums and `A` is a nonsingular M-matrix, then `D - C * A⁻¹ * B` has nonnegative
row sums. -/
theorem schurComplement₁₁_rowSum_nonneg {A : Matrix m m ℝ} {B : Matrix m n ℝ}
    {C : Matrix n m ℝ} {D : Matrix n n ℝ} (hZ : (fromBlocks A B C D).IsZMatrix)
    (hA : A.IsNonsingularMMatrix)
    (hrow₁ : ∀ i : m, 0 ≤ (∑ j : m, A i j) + ∑ j : n, B i j)
    (hrow₂ : ∀ i : n, 0 ≤ (∑ j : m, C i j) + ∑ j : n, D i j) (i : n) :
    0 ≤ ∑ j : n, (D - C * A⁻¹ * B) i j := by
  simpa [mulVec, dotProduct] using (schurComplement₁₁_mulVec_nonneg hZ hA
    (r₁ := fun _ ↦ 1) (r₂ := fun _ ↦ 1) (by
      rintro (k | k) <;> simpa [fromBlocks_mulVec, mulVec, dotProduct] using
        (by first | exact hrow₁ k | exact hrow₂ k))).2 i

/-- **Zero row-sum preservation under Schur elimination**: if `fromBlocks A B C D` has zero row
sums and `A` is invertible, then `D - C * A⁻¹ * B` has zero row sums. -/
theorem schurComplement₁₁_rowSum_eq_zero {R : Type*} [CommRing R] {A : Matrix m m R}
    {B : Matrix m n R} {C : Matrix n m R} {D : Matrix n n R} (hA : IsUnit A)
    (hrow₁ : ∀ i : m, (∑ j : m, A i j) + ∑ j : n, B i j = 0)
    (hrow₂ : ∀ i : n, (∑ j : m, C i j) + ∑ j : n, D i j = 0) (i : n) :
    ∑ j : n, (D - C * A⁻¹ * B) i j = 0 := by
  simpa [mulVec, dotProduct] using
    congrFun (schurComplement₁₁_mulVec_eq_zero_of_fromBlocks_mulVec_eq_zero hA
      (r₁ := fun _ ↦ 1) (r₂ := fun _ ↦ 1) (by
        ext (k | k) <;> simpa [fromBlocks_mulVec, mulVec, dotProduct] using
          (by first | exact hrow₁ k | exact hrow₂ k))) i
end ColumnAndRowSums
end BlockMMatrix
end BlockSchur

/-! ### 5. `Finset`-indexed Schur complement and iterated disjoint elimination -/
section FinsetSchur
section FinsetDef
variable {ι R : Type*} [Fintype ι] [DecidableEq ι]

/-- Canonical splitting equivalence `↥S ⊕ ↥(Sᶜ : Finset ι) ≃ ι` induced by a `Finset ι`. -/
def finsetComplEquiv (S : Finset ι) : ↥S ⊕ ↥(Sᶜ : Finset ι) ≃ ι where
  toFun := Sum.elim Subtype.val Subtype.val
  invFun x := if hx : x ∈ S then Sum.inl ⟨x, hx⟩ else Sum.inr ⟨x, Finset.mem_compl.mpr hx⟩
  left_inv | Sum.inl x => by simp [x.2] | Sum.inr x => by simp [Finset.mem_compl.mp x.2]
  right_inv x := by by_cases hx : x ∈ S <;> simp [hx]

/-- Evaluating `Matrix.finsetComplEquiv` on the left summand `S`. -/
@[simp, grind =]
theorem finsetComplEquiv_inl (S : Finset ι) (x : S) : finsetComplEquiv S (Sum.inl x) = x.1 := rfl

/-- Evaluating `Matrix.finsetComplEquiv` on the right summand `Sᶜ`. -/
@[simp, grind =]
theorem finsetComplEquiv_inr (S : Finset ι) (x : (Sᶜ : Finset ι)) :
    finsetComplEquiv S (Sum.inr x) = x.1 := rfl

/-- Reindexing `A` along `finsetComplEquiv S` yields `[A_{SS}, A_{SSᶜ}; A_{SᶜS}, A_{SᶜSᶜ}]`. -/
theorem submatrix_finsetComplEquiv (A : Matrix ι ι R) (S : Finset ι) :
    A.submatrix (finsetComplEquiv S) (finsetComplEquiv S) =
      fromBlocks (A.submatrix (Subtype.val : S → ι) (Subtype.val : S → ι))
        (A.submatrix (Subtype.val : S → ι) (Subtype.val : (Sᶜ : Finset ι) → ι))
        (A.submatrix (Subtype.val : (Sᶜ : Finset ι) → ι) (Subtype.val : S → ι))
        (A.submatrix (Subtype.val : (Sᶜ : Finset ι) → ι) (Subtype.val : (Sᶜ : Finset ι) → ι)) := by
  ext (r | r) (c | c) <;> rfl

variable [CommRing R]

/-- The `Finset`-indexed Schur complement of the principal block `S` in `A : Matrix ι ι R`,
producing a square matrix on `↥(Sᶜ : Finset ι)`. -/
noncomputable def finsetSchurComplement (A : Matrix ι ι R) (S : Finset ι) :
    Matrix (Sᶜ : Finset ι) (Sᶜ : Finset ι) R :=
  A.submatrix Subtype.val Subtype.val -
    A.submatrix (Subtype.val : (Sᶜ : Finset ι) → ι) (Subtype.val : S → ι) *
      (A.submatrix (Subtype.val : S → ι) (Subtype.val : S → ι))⁻¹ *
      A.submatrix (Subtype.val : S → ι) (Subtype.val : (Sᶜ : Finset ι) → ι)

/-- Definitional expansion of `Matrix.finsetSchurComplement`. -/
theorem finsetSchurComplement_def (A : Matrix ι ι R) (S : Finset ι) :
    finsetSchurComplement A S =
      A.submatrix Subtype.val Subtype.val -
        A.submatrix (Subtype.val : (Sᶜ : Finset ι) → ι) (Subtype.val : S → ι) *
          (A.submatrix (Subtype.val : S → ι) (Subtype.val : S → ι))⁻¹ *
          A.submatrix (Subtype.val : S → ι) (Subtype.val : (Sᶜ : Finset ι) → ι) := rfl

/-- Entrywise evaluation formula for `Matrix.finsetSchurComplement`. -/
@[simp, grind =]
theorem finsetSchurComplement_apply (A : Matrix ι ι R) (S : Finset ι) (i j : (Sᶜ : Finset ι)) :
    finsetSchurComplement A S i j =
      A i.1 j.1 -
        (A.submatrix (Subtype.val : (Sᶜ : Finset ι) → ι) (Subtype.val : S → ι) *
          (A.submatrix (Subtype.val : S → ι) (Subtype.val : S → ι))⁻¹ *
          A.submatrix (Subtype.val : S → ι) (Subtype.val : (Sᶜ : Finset ι) → ι)) i j := rfl

/-- Eliminating the empty index set recovers the principal restriction of `A` to `∅ᶜ`. -/
@[simp, grind =]
theorem finsetSchurComplement_empty (A : Matrix ι ι R) :
    finsetSchurComplement A ∅ =
      A.submatrix (Subtype.val : ((∅ : Finset ι)ᶜ : Finset ι) → ι) Subtype.val := by
  ext i j; simp [finsetSchurComplement_apply, Matrix.mul_apply]

/-- Negation commutes with `Matrix.finsetSchurComplement`. -/
theorem finsetSchurComplement_neg (A : Matrix ι ι R) (S : Finset ι) :
    finsetSchurComplement (-A) S = -finsetSchurComplement A S := by
  let M : Matrix S S R := A.submatrix Subtype.val Subtype.val
  have hsub : (-M)⁻¹ = -M⁻¹ := by
    by_cases hM : IsUnit M
    · exact Matrix.inv_eq_right_inv <| by
        rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg,
          mul_nonsing_inv M ((isUnit_iff_isUnit_det M).mp hM)]
    · have hneg : ¬ IsUnit (-M) := fun h ↦ hM (by simpa using h.neg)
      rw [nonsing_inv_eq_ringInverse, nonsing_inv_eq_ringInverse,
        Ring.inverse_non_unit _ hM, Ring.inverse_non_unit _ hneg, neg_zero]
  have h0 : (-A).submatrix (Subtype.val : (Sᶜ : Finset ι) → ι)
      (Subtype.val : (Sᶜ : Finset ι) → ι) = -(A.submatrix Subtype.val Subtype.val) := rfl
  have h1 : (-A).submatrix (Subtype.val : (Sᶜ : Finset ι) → ι) (Subtype.val : S → ι) =
      -(A.submatrix Subtype.val Subtype.val) := rfl
  have h2 : (-A).submatrix (Subtype.val : S → ι) (Subtype.val : (Sᶜ : Finset ι) → ι) =
      -(A.submatrix Subtype.val Subtype.val) := rfl
  rw [finsetSchurComplement_def, finsetSchurComplement_def,
    show (-A).submatrix (Subtype.val : S → ι) (Subtype.val : S → ι) = -M from rfl,
    hsub, h0, h1, h2]
  simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]; abel

/-- Transposition commutes with `Matrix.finsetSchurComplement`. -/
theorem finsetSchurComplement_transpose (A : Matrix ι ι R) (S : Finset ι) :
    finsetSchurComplement Aᵀ S = (finsetSchurComplement A S)ᵀ := by
  rw [finsetSchurComplement_def, finsetSchurComplement_def, transpose_sub, transpose_mul,
    transpose_mul, Matrix.mul_assoc]
  simp only [transpose_submatrix, transpose_nonsing_inv]

/-- Determinant factorization `A.det = A.principalMinor S * (finsetSchurComplement A S).det`
whenever `A[S, S]` is invertible. -/
theorem det_eq_principalMinor_mul_det_finsetSchurComplement (A : Matrix ι ι R) (S : Finset ι)
    (hS : IsUnit (A.submatrix (Subtype.val : S → ι) (Subtype.val : S → ι))) :
    A.det = A.principalMinor S * (finsetSchurComplement A S).det := by
  rw [← det_submatrix_equiv_self (finsetComplEquiv S), submatrix_finsetComplEquiv,
    det_fromBlocks_eq_mul_schurComplement₁₁ _ _ _ _ hS, principalMinor_def,
    finsetSchurComplement_def]
end FinsetDef

section FinsetMMatrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma sum_finsetComplEquiv_eq {R : Type*} [AddCommMonoid R] (f : ι → R) (S : Finset ι) :
    (∑ x : S, f x.1) + ∑ x : (Sᶜ : Finset ι), f x.1 = ∑ x : ι, f x := by
  rw [← Equiv.sum_comp (finsetComplEquiv S), Fintype.sum_sum_type]; rfl

/-- For a Z-matrix `A` with `A[S, S]` a nonsingular M-matrix, `A.finsetSchurComplement S` is a
Z-matrix. -/
theorem IsZMatrix.finsetSchurComplement {A : Matrix ι ι ℝ} (hZ : A.IsZMatrix) (S : Finset ι)
    (hS : (A.submatrix (Subtype.val : S → ι) (Subtype.val : S → ι)).IsNonsingularMMatrix) :
    (Matrix.finsetSchurComplement A S).IsZMatrix := by
  have hZblocks : (A.submatrix (finsetComplEquiv S) (finsetComplEquiv S)).IsZMatrix :=
    (isZMatrix_submatrix_equiv (finsetComplEquiv S)).mpr hZ
  rw [submatrix_finsetComplEquiv] at hZblocks; exact hZblocks.schurComplement₁₁_of_fromBlocks hS

/-- For any nonsingular M-matrix `A` and `S : Finset ι`, `A.finsetSchurComplement S` is a
nonsingular M-matrix. -/
theorem IsNonsingularMMatrix.finsetSchurComplement {A : Matrix ι ι ℝ}
    (hA : A.IsNonsingularMMatrix) (S : Finset ι) :
    (Matrix.finsetSchurComplement A S).IsNonsingularMMatrix := by
  have hblocks := hA.submatrix_equiv (finsetComplEquiv S)
  rw [submatrix_finsetComplEquiv] at hblocks; exact hblocks.schurComplement₁₁

/-- For any M-matrix `A` and `S : Finset ι` with invertible `A[S, S]`, `A.finsetSchurComplement S`
is an M-matrix. -/
theorem IsMMatrix.finsetSchurComplement {A : Matrix ι ι ℝ} (hA : A.IsMMatrix) (S : Finset ι)
    (hS : IsUnit (A.submatrix (Subtype.val : S → ι) (Subtype.val : S → ι))) :
    (Matrix.finsetSchurComplement A S).IsMMatrix := by
  have hblocks := hA.submatrix_equiv (finsetComplEquiv S)
  rw [submatrix_finsetComplEquiv] at hblocks
  exact hblocks.schurComplement₁₁ (isNonsingularMMatrix_iff_isMMatrix_and_isUnit.mpr
    ⟨PaperLib.Matrix.IsMMatrix.submatrix_injective hA Subtype.val_injective, hS⟩)

/-- For an almost non-singular M-matrix `A` and proper `S ≠ Finset.univ`,
`A.finsetSchurComplement S` is an almost non-singular M-matrix (preserving `det = 0` and
block-irreducibility). -/
theorem IsAlmostNonsingularMMatrix.finsetSchurComplement {A : Matrix ι ι ℝ}
    (hA : A.IsAlmostNonsingularMMatrix) {S : Finset ι} (hS : S ≠ Finset.univ) :
    (A.submatrix (Subtype.val : S → ι) (Subtype.val : S → ι)).IsNonsingularMMatrix ∧
      (Matrix.finsetSchurComplement A S).IsAlmostNonsingularMMatrix ∧
      (A.det = 0 → (Matrix.finsetSchurComplement A S).det = 0 ∧
        (Matrix.finsetSchurComplement A S).IsBlockIrreducible) := by
  have hne : Nonempty (Sᶜ : Finset ι) := by
    obtain ⟨x, hx⟩ : ∃ x : ι, x ∉ S := by
      by_contra hall; push Not at hall; exact hS (Finset.eq_univ_iff_forall.mpr hall)
    exact ⟨⟨x, Finset.mem_compl.mpr hx⟩⟩
  have hblocks := (isAlmostNonsingularMMatrix_submatrix_equiv_iff (finsetComplEquiv S)).mpr hA
  rw [submatrix_finsetComplEquiv] at hblocks
  obtain ⟨hS_ns, hsc, hdet⟩ := hblocks.schurComplement₁₁
  exact ⟨hS_ns, hsc, fun hA0 ↦ hdet (by
    rw [← submatrix_finsetComplEquiv, det_submatrix_equiv_self (finsetComplEquiv S)]; exact hA0)⟩

/-- Column-sum nonnegativity for `Matrix.finsetSchurComplement`. -/
theorem finsetSchurComplement_colSum_nonneg {A : Matrix ι ι ℝ} (hZ : A.IsZMatrix) (S : Finset ι)
    (hS : (A.submatrix (Subtype.val : S → ι) (Subtype.val : S → ι)).IsNonsingularMMatrix)
    (hcol : ∀ j : ι, 0 ≤ ∑ i : ι, A i j) (j : (Sᶜ : Finset ι)) :
    0 ≤ ∑ i : (Sᶜ : Finset ι), finsetSchurComplement A S i j := by
  have hZblocks : (A.submatrix (finsetComplEquiv S) (finsetComplEquiv S)).IsZMatrix :=
    (isZMatrix_submatrix_equiv (finsetComplEquiv S)).mpr hZ
  rw [submatrix_finsetComplEquiv] at hZblocks
  refine schurComplement₁₁_colSum_nonneg hZblocks hS ?_ ?_ j <;> exact fun k ↦ by
    simp only [submatrix_apply]; rw [sum_finsetComplEquiv_eq (fun i ↦ A i k.1)]; exact hcol k.1

/-- Zero column-sum preservation for `Matrix.finsetSchurComplement`. -/
theorem finsetSchurComplement_colSum_eq_zero {R : Type*} [CommRing R] {A : Matrix ι ι R}
    (S : Finset ι) (hS : IsUnit (A.submatrix (Subtype.val : S → ι) (Subtype.val : S → ι)))
    (hcol : ∀ j : ι, ∑ i : ι, A i j = 0) (j : (Sᶜ : Finset ι)) :
    ∑ i : (Sᶜ : Finset ι), finsetSchurComplement A S i j = 0 := by
  refine schurComplement₁₁_colSum_eq_zero hS ?_ ?_ j <;>
    exact fun k ↦ by
      simp only [submatrix_apply]; rw [sum_finsetComplEquiv_eq (fun i ↦ A i k.1)]; exact hcol k.1

/-- Row-sum nonnegativity for `Matrix.finsetSchurComplement`. -/
theorem finsetSchurComplement_rowSum_nonneg {A : Matrix ι ι ℝ} (hZ : A.IsZMatrix) (S : Finset ι)
    (hS : (A.submatrix (Subtype.val : S → ι) (Subtype.val : S → ι)).IsNonsingularMMatrix)
    (hrow : ∀ i : ι, 0 ≤ ∑ j : ι, A i j) (i : (Sᶜ : Finset ι)) :
    0 ≤ ∑ j : (Sᶜ : Finset ι), finsetSchurComplement A S i j := by
  have heq : ∑ j : (Sᶜ : Finset ι), finsetSchurComplement A S i j =
      ∑ j : (Sᶜ : Finset ι), finsetSchurComplement Aᵀ S j i :=
    Finset.sum_congr rfl fun j _ ↦ by rw [finsetSchurComplement_transpose, transpose_apply]
  rw [heq]; exact finsetSchurComplement_colSum_nonneg hZ.transpose S hS.transpose hrow i

/-- Zero row-sum preservation for `Matrix.finsetSchurComplement`. -/
theorem finsetSchurComplement_rowSum_eq_zero {R : Type*} [CommRing R] {A : Matrix ι ι R}
    (S : Finset ι) (hS : IsUnit (A.submatrix (Subtype.val : S → ι) (Subtype.val : S → ι)))
    (hrow : ∀ i : ι, ∑ j : ι, A i j = 0) (i : (Sᶜ : Finset ι)) :
    ∑ j : (Sᶜ : Finset ι), finsetSchurComplement A S i j = 0 := by
  have hST : IsUnit (Aᵀ.submatrix (Subtype.val : S → ι) (Subtype.val : S → ι)) := by
    rw [← transpose_submatrix, isUnit_iff_isUnit_det, det_transpose, ← isUnit_iff_isUnit_det]
    exact hS
  have heq : ∑ j : (Sᶜ : Finset ι), finsetSchurComplement A S i j =
      ∑ j : (Sᶜ : Finset ι), finsetSchurComplement Aᵀ S j i :=
    Finset.sum_congr rfl fun j _ ↦ by rw [finsetSchurComplement_transpose, transpose_apply]
  rw [heq]; exact finsetSchurComplement_colSum_eq_zero S hST hrow i

/-- Nullvector preservation for `Matrix.finsetSchurComplement`. -/
theorem finsetSchurComplement_mulVec_eq_zero {R : Type*} [CommRing R] {A : Matrix ι ι R}
    (S : Finset ι) (hS : IsUnit (A.submatrix (Subtype.val : S → ι) (Subtype.val : S → ι)))
    {r : ι → R} (hr : A *ᵥ r = 0) :
    finsetSchurComplement A S *ᵥ (fun i : (Sᶜ : Finset ι) ↦ r i.1) = 0 := by
  refine schurComplement₁₁_mulVec_eq_zero_of_fromBlocks_mulVec_eq_zero
    (r₁ := fun i : S ↦ r i.1) hS ?_
  rw [fromBlocks_mulVec]; ext (i | i) <;>
    · simp only [Sum.elim_inl, Sum.elim_inr, Pi.add_apply, mulVec, dotProduct, submatrix_apply,
        Function.comp_apply, Pi.zero_apply]
      rw [sum_finsetComplEquiv_eq (fun j ↦ A i.1 j * r j) S]; exact congrFun hr i.1

/-- Left nullvector preservation for `Matrix.finsetSchurComplement`. -/
theorem vecMul_finsetSchurComplement_eq_zero {R : Type*} [CommRing R] {A : Matrix ι ι R}
    (S : Finset ι) (hS : IsUnit (A.submatrix (Subtype.val : S → ι) (Subtype.val : S → ι)))
    {l : ι → R} (hl : l ᵥ* A = 0) :
    (fun i : (Sᶜ : Finset ι) ↦ l i.1) ᵥ* finsetSchurComplement A S = 0 := by
  refine vecMul_schurComplement₁₁_eq_zero_of_vecMul_fromBlocks_eq_zero
    (l₁ := fun i : S ↦ l i.1) hS ?_
  rw [vecMul_fromBlocks]; ext (j | j) <;>
    · simp only [Sum.elim_inl, Sum.elim_inr, Pi.add_apply, vecMul, dotProduct, submatrix_apply,
        Function.comp_apply, Pi.zero_apply]
      rw [sum_finsetComplEquiv_eq (fun i ↦ l i * A i j.1) S]; exact congrFun hl j.1
end FinsetMMatrix

section IteratedElimination
section BlockQuotient
variable {m₁ m₂ m₃ R : Type*}
variable [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂] [CommRing R]
private lemma schurComplement₁₁_schurComplement₁₁
    (A₁₁ : Matrix m₁ m₁ R) (A₁₂ : Matrix m₁ m₂ R) (A₁₃ : Matrix m₁ m₃ R)
    (A₂₁ : Matrix m₂ m₁ R) (A₂₂ : Matrix m₂ m₂ R) (A₂₃ : Matrix m₂ m₃ R)
    (A₃₁ : Matrix m₃ m₁ R) (A₃₂ : Matrix m₃ m₂ R) (A₃₃ : Matrix m₃ m₃ R)
    (h₁₁ : IsUnit A₁₁) (h₁₂ : IsUnit (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂)) :
    (A₃₃ - A₃₁ * A₁₁⁻¹ * A₁₃) -
      (A₃₂ - A₃₁ * A₁₁⁻¹ * A₁₂) * (A₂₂ - A₂₁ * A₁₁⁻¹ * A₁₂)⁻¹ * (A₂₃ - A₂₁ * A₁₁⁻¹ * A₁₃) =
      A₃₃ - fromCols A₃₁ A₃₂ * (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂)⁻¹ * fromRows A₁₃ A₂₃ := by
  cases h₁₁.nonempty_invertible; cases h₁₂.nonempty_invertible
  let _ : Invertible (A₂₂ - A₂₁ * ⅟A₁₁ * A₁₂) := invertibleOfFromBlocks₁₁Invertible A₁₁ A₁₂ A₂₁ A₂₂
  have hinv := invOf_fromBlocks₁₁_eq A₁₁ A₁₂ A₂₁ A₂₂; simp only [invOf_eq_nonsing_inv] at hinv
  rw [hinv, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]; abel
end BlockQuotient

variable {ι R : Type*} [Fintype ι] [DecidableEq ι]

/-- Canonical subtype equivalence identifying `↥((J.subtype (· ∈ Iᶜ))ᶜ)` inside `Iᶜ` with
`↥((I ∪ J)ᶜ)`. -/
def complSubtypeComplEquiv (I J : Finset ι) :
    ↥(((J.subtype (· ∈ (Iᶜ : Finset ι)))ᶜ : Finset ↥(Iᶜ : Finset ι))) ≃ ↥((I ∪ J)ᶜ : Finset ι) where
  toFun x := ⟨x.1.1, by
    rw [Finset.mem_compl, Finset.mem_union]; rintro (hI | hJ)
    · exact Finset.mem_compl.mp x.1.2 hI
    · exact Finset.mem_compl.mp x.2 (Finset.mem_subtype.mpr hJ)⟩
  invFun y := ⟨⟨y.1, by
    rw [Finset.mem_compl]; exact fun hI ↦ Finset.mem_compl.mp y.2 (Finset.mem_union_left J hI)⟩,
    by rw [Finset.mem_compl, Finset.mem_subtype]
       exact fun hJ ↦ Finset.mem_compl.mp y.2 (Finset.mem_union_right I hJ)⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl

/-- Underlying index value of `Matrix.complSubtypeComplEquiv I J`. -/
@[simp, grind =]
theorem complSubtypeComplEquiv_apply_val (I J : Finset ι)
    (x : ↥(((J.subtype (· ∈ (Iᶜ : Finset ι)))ᶜ : Finset ↥(Iᶜ : Finset ι)))) :
    ((complSubtypeComplEquiv I J x : ↥((I ∪ J)ᶜ : Finset ι)) : ι) = x.1.1 := rfl

private def unionSplitEquiv (I J : Finset ι) :
    ↥I ⊕ ↥(J.subtype (· ∈ (Iᶜ : Finset ι))) ≃ ↥(I ∪ J) where
  toFun | Sum.inl x => ⟨x.1, Finset.mem_union_left J x.2⟩
        | Sum.inr x => ⟨x.1.1, Finset.mem_union_right I (Finset.mem_subtype.mp x.2)⟩
  invFun y := if hy : y.1 ∈ I then Sum.inl ⟨y.1, hy⟩ else
    Sum.inr ⟨⟨y.1, Finset.mem_compl.mpr hy⟩,
      Finset.mem_subtype.mpr ((Finset.mem_union.mp y.2).resolve_left hy)⟩
  left_inv | Sum.inl x => by simp [x.2] | Sum.inr x => by simp [Finset.mem_compl.mp x.1.2]
  right_inv y := by by_cases hy : y.1 ∈ I <;> simp [hy]

/-- **Crabtree–Haynsworth iterated Schur elimination (quotient formula)**: eliminating `I` first
and then `J` (restricted to `Iᶜ`) equals eliminating `I ∪ J`, up to `complSubtypeComplEquiv I J`. -/
theorem finsetSchurComplement_finsetSchurComplement [CommRing R] (A : Matrix ι ι R)
    {I J : Finset ι} (hI : IsUnit (A.submatrix (Subtype.val : I → ι) (Subtype.val : I → ι)))
    (hIJ : IsUnit (A.submatrix (Subtype.val : ↥(I ∪ J) → ι) (Subtype.val : ↥(I ∪ J) → ι))) :
    Matrix.finsetSchurComplement (Matrix.finsetSchurComplement A I)
        (J.subtype (· ∈ (Iᶜ : Finset ι))) =
      (Matrix.finsetSchurComplement A (I ∪ J)).submatrix
        (complSubtypeComplEquiv I J) (complSubtypeComplEquiv I J) := by
  let J' : Finset ↥(Iᶜ : Finset ι) := J.subtype (· ∈ (Iᶜ : Finset ι))
  let e₁₂ : ↥I ⊕ ↥J' ≃ ↥(I ∪ J) := unionSplitEquiv I J
  let eK : ↥(J'ᶜ : Finset ↥(Iᶜ : Finset ι)) ≃ ↥((I ∪ J)ᶜ : Finset ι) := complSubtypeComplEquiv I J
  let A₁₁ : Matrix ↥I ↥I R := A.submatrix Subtype.val Subtype.val
  let A₁₂ : Matrix ↥I ↥J' R := A.submatrix Subtype.val (fun x ↦ x.1.1)
  let A₁₃ : Matrix ↥I ↥(J'ᶜ) R := A.submatrix Subtype.val (fun x ↦ x.1.1)
  let A₂₁ : Matrix ↥J' ↥I R := A.submatrix (fun x ↦ x.1.1) Subtype.val
  let A₂₂ : Matrix ↥J' ↥J' R := A.submatrix (fun x ↦ x.1.1) (fun x ↦ x.1.1)
  let A₂₃ : Matrix ↥J' ↥(J'ᶜ) R := A.submatrix (fun x ↦ x.1.1) (fun x ↦ x.1.1)
  let A₃₁ : Matrix ↥(J'ᶜ) ↥I R := A.submatrix (fun x ↦ x.1.1) Subtype.val
  let A₃₂ : Matrix ↥(J'ᶜ) ↥J' R := A.submatrix (fun x ↦ x.1.1) (fun x ↦ x.1.1)
  let A₃₃ : Matrix ↥(J'ᶜ) ↥(J'ᶜ) R := A.submatrix (fun x ↦ x.1.1) (fun x ↦ x.1.1)
  have hblocks_eq : (A.submatrix (Subtype.val : ↥(I ∪ J) → ι) Subtype.val).submatrix e₁₂ e₁₂ =
      fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ := by ext (r | r) (c | c) <;> rfl
  have hq := schurComplement₁₁_schurComplement₁₁ A₁₁ A₁₂ A₁₃ A₂₁ A₂₂ A₂₃ A₃₁ A₃₂ A₃₃ hI
    (by rw [← hblocks_eq, isUnit_submatrix_equiv]; exact hIJ)
  have hlhs : Matrix.finsetSchurComplement (Matrix.finsetSchurComplement A I) J' =
      (A₃₃ - A₃₁ * A₁₁⁻¹ * A₁₃) - (A₃₂ - A₃₁ * A₁₁⁻¹ * A₁₂) * (A₂₂ - A₂₁ * A₁₁⁻¹ * A₁₂)⁻¹ *
        (A₂₃ - A₂₁ * A₁₁⁻¹ * A₁₃) := rfl
  have hprod : fromCols A₃₁ A₃₂ * (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂)⁻¹ * fromRows A₁₃ A₂₃ =
      (A.submatrix (Subtype.val : ↥((I ∪ J)ᶜ) → ι) (Subtype.val : ↥(I ∪ J) → ι) *
        (A.submatrix (Subtype.val : ↥(I ∪ J) → ι) (Subtype.val : ↥(I ∪ J) → ι))⁻¹ *
        A.submatrix (Subtype.val : ↥(I ∪ J) → ι) (Subtype.val : ↥((I ∪ J)ᶜ) → ι)).submatrix
        eK eK := by
    rw [show fromCols A₃₁ A₃₂ = (A.submatrix (Subtype.val : ↥((I ∪ J)ᶜ) → ι)
        (Subtype.val : ↥(I ∪ J) → ι)).submatrix eK e₁₂ by ext r (c | c) <;> rfl,
      show fromRows A₁₃ A₂₃ = (A.submatrix (Subtype.val : ↥(I ∪ J) → ι)
        (Subtype.val : ↥((I ∪ J)ᶜ) → ι)).submatrix e₁₂ eK by ext (r | r) c <;> rfl,
      show (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂)⁻¹ = (A.submatrix (Subtype.val : ↥(I ∪ J) → ι)
        (Subtype.val : ↥(I ∪ J) → ι))⁻¹.submatrix e₁₂ e₁₂ by rw [← hblocks_eq, inv_submatrix_equiv],
      submatrix_mul_equiv, submatrix_mul_equiv]
  rw [hlhs, hq, hprod]; ext r c; simp [finsetSchurComplement_apply, A₃₃, eK]

/-- Iterated Schur elimination for nonsingular M-matrices needs no explicit invertibility. -/
theorem IsNonsingularMMatrix.finsetSchurComplement_finsetSchurComplement {A : Matrix ι ι ℝ}
    (hA : A.IsNonsingularMMatrix) (I J : Finset ι) :
    Matrix.finsetSchurComplement (Matrix.finsetSchurComplement A I)
        (J.subtype (· ∈ (Iᶜ : Finset ι))) =
      (Matrix.finsetSchurComplement A (I ∪ J)).submatrix
        (complSubtypeComplEquiv I J) (complSubtypeComplEquiv I J) :=
  _root_.Matrix.finsetSchurComplement_finsetSchurComplement A
    (hA.submatrix_injective Subtype.val_injective).isUnit
    (hA.submatrix_injective Subtype.val_injective).isUnit

/-- Iterated Schur elimination for M-matrices requires only invertibility of the `(I ∪ J)`-block.
-/
theorem IsMMatrix.finsetSchurComplement_finsetSchurComplement {A : Matrix ι ι ℝ}
    (hA : A.IsMMatrix) {I J : Finset ι}
    (hIJ : IsUnit (A.submatrix (Subtype.val : ↥(I ∪ J) → ι) (Subtype.val : ↥(I ∪ J) → ι))) :
    Matrix.finsetSchurComplement (Matrix.finsetSchurComplement A I)
        (J.subtype (· ∈ (Iᶜ : Finset ι))) =
      (Matrix.finsetSchurComplement A (I ∪ J)).submatrix
        (complSubtypeComplEquiv I J) (complSubtypeComplEquiv I J) := by
  let f : ↥I → ↥(I ∪ J) := fun x ↦ ⟨x.1, Finset.mem_union_left J x.2⟩
  have hI_ns : (A.submatrix (Subtype.val : I → ι) (Subtype.val : I → ι)).IsNonsingularMMatrix :=
    ((isNonsingularMMatrix_iff_isMMatrix_and_isUnit.mpr
      ⟨PaperLib.Matrix.IsMMatrix.submatrix_injective hA Subtype.val_injective,
        hIJ⟩).submatrix_injective (f := f) fun _ _ h ↦
        Subtype.ext (congrArg (fun z : ↥(I ∪ J) ↦ z.1) h) :
      ((A.submatrix (Subtype.val : ↥(I ∪ J) → ι)
        (Subtype.val : ↥(I ∪ J) → ι)).submatrix f f).IsNonsingularMMatrix)
  exact _root_.Matrix.finsetSchurComplement_finsetSchurComplement A hI_ns.isUnit hIJ
end IteratedElimination
end FinsetSchur

/-! ### 6. Concrete `Fin 2` and `Fin 3` witnesses and sharpness counterexamples -/
section Witnesses
private lemma fin_two_isZMatrix_of_offDiag {A : Matrix (Fin 2) (Fin 2) ℝ}
    (h01 : A 0 1 ≤ 0) (h10 : A 1 0 ≤ 0) : A.IsZMatrix :=
  isZMatrix_iff.mpr fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | assumption

private lemma fin_three_isZMatrix_of_offDiag {A : Matrix (Fin 3) (Fin 3) ℝ}
    (h01 : A 0 1 ≤ 0) (h02 : A 0 2 ≤ 0) (h10 : A 1 0 ≤ 0) (h12 : A 1 2 ≤ 0)
    (h20 : A 2 0 ≤ 0) (h21 : A 2 1 ≤ 0) : A.IsZMatrix :=
  isZMatrix_iff.mpr fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | assumption

private lemma fin_two_proper_nonempty_eq' {s : Finset (Fin 2)} (hs : s.Nonempty)
    (hs_ne : s ≠ Finset.univ) : s = {0} ∨ s = {1} := by
  have hcard : s.card < 2 := by simpa using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hs_ne)
  have hpos : 0 < s.card := Finset.card_pos.mpr hs
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (by omega : s.card = 1)
  fin_cases a <;> [exact Or.inl rfl; exact Or.inr rfl]

/-- Non-vacuity witness on `Fin 2`: the non-symmetric Z-matrix `![![2, -1], ![-3, 2]]` is a
nonsingular M-matrix whose explicit inverse `![![2, 1], ![3, 2]]` is strictly positive. -/
theorem exists_isNonsingularMMatrix_inv_pos_fin_two :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsNonsingularMMatrix ∧ ¬ A.IsSymm ∧
        A⁻¹ = Matrix.of ![![(2 : ℝ), 1], ![3, 2]] ∧ (∀ i j, 0 < A⁻¹ i j) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), -1], ![-3, 2]]
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), 1], ![3, 2]]
  have hZ : A.IsZMatrix := fin_two_isZMatrix_of_offDiag (by norm_num [A]) (by norm_num [A])
  have hinv : A⁻¹ = B := Matrix.inv_eq_right_inv (by ext i j; fin_cases i <;> fin_cases j <;>
    simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num)
  have hns : A.IsNonsingularMMatrix := hZ.isNonsingularMMatrix_of_exists_pos_mulVec_pos ⟨![3, 5],
    fun i ↦ by fin_cases i <;> norm_num,
    fun i ↦ by fin_cases i <;> (simp [A, mulVec, dotProduct, Fin.sum_univ_two]; norm_num)⟩
  exact ⟨A, hns, fun h ↦ by
    have h01 : A 1 0 = A 0 1 := congrFun (congrFun h 0) 1; norm_num [A] at h01,
    hinv, fun i j ↦ by rw [hinv]; fin_cases i <;> fin_cases j <;> norm_num [B]⟩

/-- Concrete `Fin 3` witness for comparison, inverse monotonicity, Schur complement closure, and
iterated disjoint Schur elimination (`I = {0}`, `J = {1}` vs `I ∪ J = {0, 1}`). -/
theorem exists_isNonsingularMMatrix_iterated_schur_fin_three :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℝ, A.IsNonsingularMMatrix ∧ B.IsNonsingularMMatrix ∧
        (∀ i j, A i j ≤ B i j) ∧ (∀ i j, B⁻¹ i j ≤ A⁻¹ i j) ∧
        (finsetSchurComplement A ({0} : Finset (Fin 3))).IsNonsingularMMatrix ∧
        ∀ x, finsetSchurComplement (finsetSchurComplement A ({0} : Finset (Fin 3)))
          (({1} : Finset (Fin 3)).subtype (· ∈ (({0} : Finset (Fin 3))ᶜ : Finset (Fin 3)))) x x =
            8 / 5 ∧
          finsetSchurComplement A ({0} ∪ {1} : Finset (Fin 3))
            (complSubtypeComplEquiv {0} {1} x) (complSubtypeComplEquiv {0} {1} x) = 8 / 5 := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![(2 : ℝ), -1, 0], ![-1, 3, -1], ![0, -1, 2]]
  let B : Matrix (Fin 3) (Fin 3) ℝ := A + diagonal ![1, 0, 0]
  have hAZ : A.IsZMatrix := fin_three_isZMatrix_of_offDiag (by norm_num [A]) (by norm_num [A])
    (by norm_num [A]) (by norm_num [A]) (by norm_num [A]) (by norm_num [A])
  have hBZ : B.IsZMatrix := hAZ.add (isZMatrix_diagonal _)
  have hA_ns : A.IsNonsingularMMatrix := hAZ.isNonsingularMMatrix_of_rowSum_pos fun i ↦ by
    fin_cases i <;> simp [A, Fin.sum_univ_three]; norm_num
  have hle : ∀ i j, A i j ≤ B i j := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; fin_cases i <;> simp [B, A]
    · simp [B, hij]
  refine ⟨A, B, hA_ns, hA_ns.of_le_of_isZMatrix hBZ hle, hle,
    hA_ns.inv_le_inv_of_le hBZ hle, hA_ns.finsetSchurComplement {0}, fun x ↦ ?_⟩
  have hx_val : x.1.1 = 2 := by
    have h0' : x.1.1 ≠ 0 := by simpa using Finset.mem_compl.mp x.1.2
    have h1' : x.1.1 ≠ 1 := fun h1 ↦
      (Finset.mem_compl.mp x.2) (Finset.mem_subtype.mpr (by simp [h1]))
    have hlt := x.1.1.isLt
    have h0 : x.1.1.val ≠ 0 := fun h ↦ h0' (Fin.ext h)
    have h1 : x.1.1.val ≠ 1 := fun h ↦ h1' (Fin.ext h)
    exact Fin.ext (by omega)
  have hit := congrFun (congrFun
    (hA_ns.finsetSchurComplement_finsetSchurComplement ({0} : Finset (Fin 3)) {1}) x) x
  have hval : finsetSchurComplement A ({0} ∪ {1} : Finset (Fin 3))
      (complSubtypeComplEquiv {0} {1} x) (complSubtypeComplEquiv {0} {1} x) = 8 / 5 := by
    let e : Fin 2 ≃ ↥({0} ∪ {1} : Finset (Fin 3)) :=
      { toFun := fun | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩
        invFun := fun y ↦ if y.1 = 0 then 0 else 1
        left_inv := fun i ↦ by fin_cases i <;> rfl
        right_inv := fun ⟨y, hy⟩ ↦ by rcases Finset.mem_union.mp hy with h | h <;> simp_all }
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), -1], ![-1, 3]]
    let Minv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(3 : ℝ) / 5, 1 / 5], ![1 / 5, 2 / 5]]
    have hM_eq : (A.submatrix (Subtype.val : ↥({0} ∪ {1} : Finset (Fin 3)) → Fin 3)
        Subtype.val).submatrix e e = M := by ext i j; fin_cases i <;> fin_cases j <;> rfl
    have hM_inv : M⁻¹ = Minv := Matrix.inv_eq_right_inv (by ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, Minv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num)
    have hA12_inv : (A.submatrix (Subtype.val : ↥({0} ∪ {1} : Finset (Fin 3)) → Fin 3)
        (Subtype.val : ↥({0} ∪ {1} : Finset (Fin 3)) → Fin 3))⁻¹ =
        Minv.submatrix e.symm e.symm := by
      rw [← hM_inv, ← hM_eq, inv_submatrix_equiv, submatrix_submatrix, Equiv.self_comp_symm,
        submatrix_id_id]
    have hsum : ∀ f : ↥({0} ∪ {1} : Finset (Fin 3)) → ℝ, ∑ i, f i = f (e 0) + f (e 1) :=
      fun f ↦ by rw [← Equiv.sum_comp e, Fin.sum_univ_two]
    rw [finsetSchurComplement_apply, complSubtypeComplEquiv_apply_val, hx_val, hA12_inv]
    simp only [Matrix.mul_apply, submatrix_apply, complSubtypeComplEquiv_apply_val, hx_val]
    rw [hsum]; simp only [hsum]
    change (2 : ℝ) - ((A 2 0 * Minv 0 0 + A 2 1 * Minv 1 0) * A 0 2 +
      (A 2 0 * Minv 0 1 + A 2 1 * Minv 1 1) * A 1 2) = 8 / 5
    simp [A, Minv]; norm_num
  exact ⟨by simpa using hit.trans hval, hval⟩

/-- Concrete non-symmetric `Fin 3` singular almost non-singular M-matrix with zero column sums
whose `{0}`-Schur complement remains a singular almost non-singular M-matrix with zero column sums.
-/
theorem exists_isSingularMMatrix_colSum_zero_schur_fin_three :
    ∃ M : Matrix (Fin 3) (Fin 3) ℝ,
      M.IsAlmostNonsingularMMatrix ∧ M.IsSingularMMatrix ∧ (∀ j, ∑ i, M i j = 0) ∧
        (finsetSchurComplement M ({0} : Finset (Fin 3))).IsAlmostNonsingularMMatrix ∧
        (finsetSchurComplement M ({0} : Finset (Fin 3))).IsSingularMMatrix ∧
        (finsetSchurComplement M ({0} : Finset (Fin 3))).IsBlockIrreducible ∧
        ∀ j : (({0} : Finset (Fin 3))ᶜ : Finset (Fin 3)),
          ∑ i : (({0} : Finset (Fin 3))ᶜ : Finset (Fin 3)),
            finsetSchurComplement M ({0} : Finset (Fin 3)) i j = 0 := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![(2 : ℝ), -1, 0], ![-1, 2, -1], ![-1, -1, 1]]
  have hZ : M.IsZMatrix := fin_three_isZMatrix_of_offDiag (by norm_num [M]) (by norm_num [M])
    (by norm_num [M]) (by norm_num [M]) (by norm_num [M]) (by norm_num [M])
  have hcol : ∀ j : Fin 3, ∑ i : Fin 3, M i j = 0 := fun j ↦ by
    fin_cases j <;> simp [M, Fin.sum_univ_three] <;> norm_num
  have hirr : M.IsBlockIrreducible := by
    refine ⟨inferInstance, fun ⟨s, hs, hs_ne, hzero⟩ ↦ ?_⟩
    by_cases h0 : (0 : Fin 3) ∈ s <;> by_cases h1 : (1 : Fin 3) ∈ s <;>
      by_cases h2 : (2 : Fin 3) ∈ s
    · apply hs_ne; ext i; fin_cases i <;> simp [h0, h1, h2]
    · exact absurd (hzero 2 h2 0 h0) (by norm_num [M])
    · exact absurd (hzero 1 h1 0 h0) (by norm_num [M])
    · exact absurd (hzero 1 h1 0 h0) (by norm_num [M])
    · exact absurd (hzero 0 h0 1 h1) (by norm_num [M])
    · exact absurd (hzero 0 h0 1 h1) (by norm_num [M])
    · exact absurd (hzero 1 h1 2 h2) (by norm_num [M])
    · obtain ⟨j, hj⟩ := hs; fin_cases j <;> contradiction
  have hker : M *ᵥ ![1, 2, 3] = 0 := by
    ext i; fin_cases i <;> simp [M, mulVec, dotProduct, Fin.sum_univ_three]; all_goals norm_num
  obtain ⟨hMalmost, hMdet⟩ := (hZ.isAlmostNonsingularMMatrix_and_det_eq_zero_iff).mpr
    ⟨hirr, ![1, 2, 3], fun i ↦ by fin_cases i <;> norm_num, hker⟩
  obtain ⟨hS0_ns, hS_almost, hS_det_irr⟩ := hMalmost.finsetSchurComplement
    (by decide : ({0} : Finset (Fin 3)) ≠ Finset.univ)
  obtain ⟨hS_det, hS_irr⟩ := hS_det_irr hMdet
  exact ⟨M, hMalmost, isSingularMMatrix_iff.mpr ⟨hMalmost.isMMatrix, hMdet⟩, hcol, hS_almost,
    isSingularMMatrix_iff.mpr ⟨hS_almost.isMMatrix, hS_det⟩, hS_irr,
    finsetSchurComplement_colSum_eq_zero {0} hS0_ns.isUnit hcol⟩

/-- Sharpness counterexample: dropping `IsZMatrix` breaks inverse nonnegativity. The invertible
P-matrix `![![1, 1], ![-1, 1]]` has a strictly negative `(0, 1)`-entry in its inverse. -/
theorem exists_isPMatrix_inv_neg_fin_two :
    ∃ B : Matrix (Fin 2) (Fin 2) ℝ,
      B.IsPMatrix ∧ IsUnit B ∧ ¬ B.IsZMatrix ∧ ¬ B⁻¹.IsEntrywiseNonneg ∧ B⁻¹ 0 1 < 0 := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1], ![-1, 1]]
  let Binv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ) / 2, -1 / 2], ![1 / 2, 1 / 2]]
  have hinv : B⁻¹ = Binv := Matrix.inv_eq_right_inv (by ext i j; fin_cases i <;> fin_cases j <;>
    simp [B, Binv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num)
  have hdet : B.det = 2 := by rw [det_fin_two]; norm_num [B]
  have hP : B.IsPMatrix := by
    rw [isPMatrix_iff]; intro s hs
    by_cases hsu : s = Finset.univ
    · subst hsu; rw [principalMinor_univ, hdet]; norm_num
    · rcases fin_two_proper_nonempty_eq' hs hsu with rfl | rfl <;>
        simp [principalMinor_singleton, B]
  have hneg : B⁻¹ 0 1 < 0 := by rw [hinv]; norm_num [Binv]
  exact ⟨B, hP, by rw [isUnit_iff_isUnit_det, hdet]; norm_num,
    fun hZ ↦ by have := hZ.offDiag_nonpos (by decide : (0 : Fin 2) ≠ 1); norm_num [B] at this,
    fun hnn ↦ hneg.not_ge (hnn.apply 0 1), hneg⟩
end Witnesses
end Matrix
