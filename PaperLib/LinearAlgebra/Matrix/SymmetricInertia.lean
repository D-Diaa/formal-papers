module

public import PaperLib.LinearAlgebra.Matrix.HermitianPerturbation.InertiaHomotopy
public import PaperLib.NumericalAnalysis.SaddlePoint.Inertia
public import TauCeti.LinearAlgebra.Matrix.Signature

import PaperLib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Spectral-Quadratic Inertia Bridge, Haynsworth Additivity, and Saddle-Point Blocks

This module connects the quadratic-form inertia triple `PaperLib.Matrix.inertia` (from
`PaperLib.LinearAlgebra.Matrix.HermitianPerturbation.InertiaHomotopy`) with the spectral
eigenvalue count triple `Matrix.matrixInertia` (from
`PaperLib.NumericalAnalysis.SaddlePoint.Inertia`), and establishes reindexing invariance, diagonal
and identity formulas, definiteness and spectral-shift regularization characterizations,
generalized singular-pivot and classical Haynsworth inertia additivity for full triples
`(n₊, n₋, n₀)`, and the block-size-only `(card ι, card ι, 0)` inertia and explicit block inverse
of symmetric saddle-point matrices `fromBlocks A Bᵀ B 0` with invertible `B` (without assuming `A`
is invertible).

## Main declarations

* `Matrix.IsHermitian.inertia_fst_eq_posEigCount`,
  `Matrix.IsHermitian.inertia_snd_eq_negEigCount`,
  `Matrix.IsHermitian.inertia_thd_eq_zeroEigCount`,
  `Matrix.IsHermitian.inertia_eq_matrixInertia`,
  `Matrix.IsSymm.inertia_eq_matrixInertia`: bridge equating `PaperLib.Matrix.inertia M` with
  `Matrix.matrixInertia` (`(posEigCount, negEigCount, zeroEigCount)`).
* `Matrix.zeroEigCount_eq_card_sub_rank`, `Matrix.zeroEigCount_eq_finrank_ker`,
  `Matrix.posEigCount_sub_negEigCount_eq_signature`: rank, kernel-nullity, and `Matrix.signature`
  identities.
* `Matrix.isSymm_congr`, `Matrix.inertia_submatrix_equiv_self`, `Matrix.inertia_diagonal`,
  `Matrix.inertia_one`: symmetry under congruence, reindexing invariance, and diagonal/identity
  evaluations of `PaperLib.Matrix.inertia`.
* `Matrix.posDef_iff_inertia_eq`, `Matrix.posSemidef_iff_inertia_snd_eq_zero`,
  `Matrix.isUnit_iff_inertia_thd_eq_zero`, `Matrix.posDef_iff_inertia_snd_and_thd_eq_zero`,
  `Matrix.posDef_add_smul_one_iff`, `Matrix.exists_nonneg_posDef_add_smul_one`: definiteness,
  invertibility, and diagonal spectral-shift regularization.
* `Matrix.inertia_fromBlocks_of_mul_eq`, `Matrix.inertia_fromBlocks_of_isUnit₁₁`,
  `Matrix.inertia_fromBlocks_of_isUnit₂₂`: generalized singular-pivot and classical `(1,1)`/`(2,2)`
  Haynsworth inertia additivity for `PaperLib.Matrix.inertia`.
* `Matrix.isUnit_fromBlocks_saddlePoint`, `Matrix.inv_fromBlocks_saddlePoint`,
  `Matrix.inertia_fromBlocks_saddlePoint`: invertibility, explicit block inverse, and
  `(card ι, card ι, 0)` inertia of symmetric saddle-point blocks `fromBlocks A Bᵀ B 0`.
* `Matrix.exists_inertia_posDef_fin_two`, `Matrix.exists_inertia_singular_psd_fin_two`,
  `Matrix.exists_inertia_saddlePoint_fin_two`, `Matrix.exists_inertia_congr_sharpness_fin_two`:
  active positive-definite, singular PSD, saddle-point, and congruence-sharpness witnesses.
-/

@[expose] public section

namespace Matrix

open scoped Matrix
open PaperLib.Matrix (inertia inertia_def inertia_eq_of_equivalent inertia_congr
  inertia_fromBlocks_zero)

/-! ### 1. Spectral-Quadratic Inertia Bridge, Reindexing, and Diagonal Evaluations -/

section SpectralBridge

variable {ι κ : Type*} [Fintype ι]

/-- For a real symmetric (`IsHermitian`) matrix `M`, the positive index `(inertia M).1` equals the
strictly positive eigenvalue count `posEigCount hM`. -/
theorem IsHermitian.inertia_fst_eq_posEigCount [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : M.IsHermitian) :
    (inertia M).1 = posEigCount hM := by
  have hS : M.IsSymm := isHermitian_iff_isSymm.mp hM
  rw [inertia_def, PaperLib.Matrix.IsSymm.sigPos_eq_card_pos hS, posEigCount_def]

/-- For a real symmetric (`IsHermitian`) matrix `M`, the negative index `(inertia M).2.1` equals
the strictly negative eigenvalue count `negEigCount hM`. -/
theorem IsHermitian.inertia_snd_eq_negEigCount [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : M.IsHermitian) :
    (inertia M).2.1 = negEigCount hM := by
  have hS : M.IsSymm := isHermitian_iff_isSymm.mp hM
  rw [inertia_def, PaperLib.Matrix.IsSymm.sigNeg_eq_card_neg hS, negEigCount_def]

/-- For a real symmetric (`IsHermitian`) matrix `M`, the radical dimension `(inertia M).2.2` equals
the zero eigenvalue count `zeroEigCount hM`. -/
theorem IsHermitian.inertia_thd_eq_zeroEigCount [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : M.IsHermitian) :
    (inertia M).2.2 = zeroEigCount hM := by
  have hS : M.IsSymm := isHermitian_iff_isSymm.mp hM
  rw [inertia_def, PaperLib.Matrix.IsSymm.finrank_radical_eq_card_zero hS, zeroEigCount_def]

/-- **Spectral-Quadratic Inertia Bridge (`IsHermitian`)**: for any real symmetric matrix `M`,
`inertia M` coincides with `matrixInertia hM = (posEigCount hM, negEigCount hM, zeroEigCount hM)`.
-/
theorem IsHermitian.inertia_eq_matrixInertia [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : M.IsHermitian) :
    inertia M = matrixInertia hM := by
  rw [matrixInertia_def, ← hM.inertia_fst_eq_posEigCount, ← hM.inertia_snd_eq_negEigCount,
    ← hM.inertia_thd_eq_zeroEigCount]

/-- **Spectral-Quadratic Inertia Bridge (`IsSymm`)**: for any real symmetric matrix `M`,
`inertia M` coincides with `matrixInertia (isHermitian_iff_isSymm.mpr hM)`. -/
theorem IsSymm.inertia_eq_matrixInertia [DecidableEq ι] {M : Matrix ι ι ℝ} (hM : M.IsSymm) :
    inertia M = matrixInertia (isHermitian_iff_isSymm.mpr hM) :=
  (isHermitian_iff_isSymm.mpr hM).inertia_eq_matrixInertia

/-- The zero eigenvalue count of a real symmetric matrix equals `Fintype.card ι - M.rank`. -/
theorem zeroEigCount_eq_card_sub_rank [DecidableEq ι] {M : Matrix ι ι ℝ} (hM : M.IsHermitian) :
    zeroEigCount hM = Fintype.card ι - M.rank := by
  have hsum := posEigCount_add_negEigCount_add_zeroEigCount hM
  have hrk := posEigCount_add_negEigCount_eq_rank hM
  omega

/-- The zero eigenvalue count of a real symmetric matrix equals the kernel nullity
`Module.finrank ℝ (LinearMap.ker M.mulVecLin)`. -/
theorem zeroEigCount_eq_finrank_ker [DecidableEq ι] {M : Matrix ι ι ℝ} (hM : M.IsHermitian) :
    zeroEigCount hM = Module.finrank ℝ (LinearMap.ker M.mulVecLin) := by
  have hrk := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [← Matrix.rank, Module.finrank_pi] at hrk
  have hz := zeroEigCount_eq_card_sub_rank hM
  omega

/-- The difference `posEigCount hM - negEigCount hM` equals `M.signature`. -/
theorem posEigCount_sub_negEigCount_eq_signature [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : M.IsHermitian) :
    (posEigCount hM : ℤ) - (negEigCount hM : ℤ) = M.signature := by
  rw [← hM.inertia_fst_eq_posEigCount, ← hM.inertia_snd_eq_negEigCount, inertia_def,
    Matrix.signature_def]

/-- Congruence by any matrix `P` preserves symmetry `IsSymm`. -/
theorem isSymm_congr (P : Matrix ι ι ℝ) {M : Matrix ι ι ℝ} (hM : M.IsSymm) :
    (P * M * Pᵀ).IsSymm := by
  change (P * M * Pᵀ)ᵀ = P * M * Pᵀ
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hM.eq,
    Matrix.mul_assoc]

/-- Reindexing rows and columns along an equivalence `e : ι ≃ κ` preserves
`PaperLib.Matrix.inertia`. -/
theorem inertia_submatrix_equiv_self [Fintype κ] (e : ι ≃ κ) (M : Matrix ι ι ℝ) :
    inertia (M.submatrix e.symm e.symm) = inertia M := by
  classical
  exact inertia_eq_of_equivalent ⟨Matrix.isometryEquivReindex e M⟩

/-- Explicit inertia triple of a real diagonal matrix `Matrix.diagonal d`. -/
@[simp]
theorem inertia_diagonal [DecidableEq ι] (d : ι → ℝ) :
    inertia (Matrix.diagonal d) =
      ((Finset.univ.filter fun i ↦ 0 < d i).card,
       (Finset.univ.filter fun i ↦ d i < 0).card,
       (Finset.univ.filter fun i ↦ d i = 0).card) := by
  have hpos : _root_.sigPos (Matrix.diagonal d).toQuadraticForm' =
      (Finset.univ.filter fun i ↦ 0 < d i).card := by
    rw [Matrix.toQuadraticForm'_diagonal, QuadraticForm.sigPos_weightedSumSquares,
      Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
  have hneg : _root_.sigNeg (Matrix.diagonal d).toQuadraticForm' =
      (Finset.univ.filter fun i ↦ d i < 0).card := by
    rw [Matrix.toQuadraticForm'_diagonal, QuadraticForm.sigNeg_weightedSumSquares,
      Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
  have htot : _root_.sigPos (Matrix.diagonal d).toQuadraticForm' +
      _root_.sigNeg (Matrix.diagonal d).toQuadraticForm' +
      Module.finrank ℝ (Matrix.diagonal d).toQuadraticForm'.radical = Fintype.card ι := by
    simpa [Module.finrank_pi] using
      QuadraticForm.sigPos_add_sigNeg_add_radical (Q := (Matrix.diagonal d).toQuadraticForm')
  have hpart : (Finset.univ.filter fun i ↦ 0 < d i).card +
      (Finset.univ.filter fun i ↦ d i < 0).card +
      (Finset.univ.filter fun i ↦ d i = 0).card = Fintype.card ι := by
    have h1 : (Finset.univ.filter fun i ↦ 0 < d i).card +
        (Finset.univ.filter fun i ↦ ¬ 0 < d i).card = Fintype.card ι :=
      Finset.card_filter_add_card_filter_not _
    have hdisj : Disjoint (Finset.univ.filter fun i ↦ d i < 0)
        (Finset.univ.filter fun i ↦ d i = 0) :=
      Finset.disjoint_filter.mpr fun _ _ hlt heq ↦ hlt.ne heq
    have hunion : (Finset.univ.filter fun i ↦ ¬ 0 < d i) =
        (Finset.univ.filter fun i ↦ d i < 0) ∪ (Finset.univ.filter fun i ↦ d i = 0) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and, not_lt]
      exact le_iff_lt_or_eq
    rw [← h1, hunion, Finset.card_union_of_disjoint hdisj, add_assoc]
  have hzero : Module.finrank ℝ (Matrix.diagonal d).toQuadraticForm'.radical =
      (Finset.univ.filter fun i ↦ d i = 0).card := by omega
  rw [inertia_def, hpos, hneg, hzero]

/-- The identity matrix on `ι` has inertia `(Fintype.card ι, 0, 0)`. -/
@[simp]
theorem inertia_one [DecidableEq ι] :
    inertia (1 : Matrix ι ι ℝ) = (Fintype.card ι, 0, 0) := by
  rw [← Matrix.diagonal_one, inertia_diagonal]
  simp

end SpectralBridge

/-! ### 2. Definiteness, Invertibility, and Spectral Shift Regularization -/

section DefinitenessAndShift

private theorem spectral_factorization {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (hM : M.IsSymm) :
    ∃ U : Matrix ι ι ℝ, U * Uᵀ = 1 ∧ IsUnit U ∧
      U * diagonal (isHermitian_iff_isSymm.mpr hM).eigenvalues * Uᵀ = M := by
  let hH : M.IsHermitian := isHermitian_iff_isSymm.mpr hM
  let U : Matrix ι ι ℝ := hH.eigenvectorUnitary
  have hU_mul : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hU_unit : IsUnit U := isUnit_iff_exists_inv.mpr ⟨Uᵀ, hU_mul⟩
  have hspec : U * diagonal hH.eigenvalues * Uᵀ = M := by
    have hs := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    have hdiag : diagonal (RCLike.ofReal ∘ hH.eigenvalues) = diagonal hH.eigenvalues := rfl
    have hstar : (star (hH.eigenvectorUnitary : Matrix ι ι ℝ)) = Uᵀ := by
      simp [U, Matrix.star_eq_conjTranspose]
    rw [hdiag, hstar] at hs
    exact hs.symm
  exact ⟨U, hU_mul, hU_unit, hspec⟩

/-- A real symmetric matrix is positive definite iff `inertia M = (Fintype.card ι, 0, 0)`. -/
theorem posDef_iff_inertia_eq {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} (hM : M.IsSymm) :
    M.PosDef ↔ inertia M = (Fintype.card ι, 0, 0) := by
  classical
  rw [hM.inertia_eq_matrixInertia, (matrixInertia_eq_card_iff_posDef _).symm]

/-- A real symmetric matrix is positive semidefinite iff `(inertia M).2.1 = 0`. -/
theorem posSemidef_iff_inertia_snd_eq_zero {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : M.IsSymm) :
    M.PosSemidef ↔ (inertia M).2.1 = 0 := by
  classical
  let hH : M.IsHermitian := isHermitian_iff_isSymm.mpr hM
  rw [hH.inertia_snd_eq_negEigCount, negEigCount_eq_zero_iff_posSemidef]

/-- A real symmetric matrix is invertible iff `(inertia M).2.2 = 0`. -/
theorem isUnit_iff_inertia_thd_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsSymm) :
    IsUnit M ↔ (inertia M).2.2 = 0 := by
  let hH : M.IsHermitian := isHermitian_iff_isSymm.mpr hM
  rw [hH.inertia_thd_eq_zeroEigCount, zeroEigCount_eq_zero_iff_isUnit]

/-- A real symmetric matrix is positive definite iff both `(inertia M).2.1 = 0` and
`(inertia M).2.2 = 0`. -/
theorem posDef_iff_inertia_snd_and_thd_eq_zero {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hM : M.IsSymm) :
    M.PosDef ↔ (inertia M).2.1 = 0 ∧ (inertia M).2.2 = 0 := by
  classical
  rw [← posSemidef_iff_inertia_snd_eq_zero hM, ← isUnit_iff_inertia_thd_eq_zero hM]
  exact ⟨fun h ↦ ⟨h.posSemidef, h.isUnit⟩, fun ⟨hsd, hu⟩ ↦ hsd.posDef_iff_isUnit.mpr hu⟩

/-- Spectral characterization of diagonal shift regularization: `M + δ • 1` is positive definite
iff `-δ < λ_i(M)` for every eigenvalue `λ_i(M)` of `M`. -/
theorem posDef_add_smul_one_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (hM : M.IsSymm) {δ : ℝ} :
    (M + δ • (1 : Matrix ι ι ℝ)).PosDef ↔
      ∀ i, -δ < (isHermitian_iff_isSymm.mpr hM).eigenvalues i := by
  obtain ⟨U, hU_mul, hU_unit, hspec⟩ := spectral_factorization M hM
  let hH : M.IsHermitian := isHermitian_iff_isSymm.mpr hM
  have hstar : star U = Uᵀ := by simp [Matrix.star_eq_conjTranspose]
  have hshift : M + δ • (1 : Matrix ι ι ℝ) =
      U * diagonal (fun i ↦ hH.eigenvalues i + δ) * star U := by
    have hdiag_add : diagonal hH.eigenvalues + δ • (1 : Matrix ι ι ℝ) =
        diagonal (fun i ↦ hH.eigenvalues i + δ) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    calc
      M + δ • (1 : Matrix ι ι ℝ)
          = U * diagonal hH.eigenvalues * Uᵀ + δ • (U * 1 * Uᵀ) := by
              rw [hspec, Matrix.mul_one, hU_mul]
      _ = U * diagonal hH.eigenvalues * Uᵀ + U * (δ • (1 : Matrix ι ι ℝ)) * Uᵀ := by
              rw [Matrix.mul_smul, Matrix.smul_mul]
      _ = U * (diagonal hH.eigenvalues + δ • (1 : Matrix ι ι ℝ)) * Uᵀ := by
              rw [Matrix.mul_add, Matrix.add_mul]
      _ = U * diagonal (fun i ↦ hH.eigenvalues i + δ) * star U := by
              rw [hdiag_add, hstar]
  rw [hshift, Matrix.IsUnit.posDef_star_right_conjugate_iff hU_unit, Matrix.posDef_diagonal_iff]
  exact forall_congr' fun i ↦ by constructor <;> intro hi <;> linarith

/-- Every real symmetric matrix on a finite index set becomes positive definite under a
sufficiently large nonnegative diagonal shift `δ • 1`. -/
theorem exists_nonneg_posDef_add_smul_one {ι : Type*} [Finite ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (hM : M.IsSymm) :
    ∃ δ : ℝ, 0 ≤ δ ∧ (M + δ • (1 : Matrix ι ι ℝ)).PosDef := by
  cases nonempty_fintype ι
  let hH : M.IsHermitian := isHermitian_iff_isSymm.mpr hM
  let δ : ℝ := 1 + ∑ i : ι, |hH.eigenvalues i|
  have hδ : 0 ≤ δ := by positivity
  refine ⟨δ, hδ, (posDef_add_smul_one_iff M hM).mpr fun i ↦ ?_⟩
  have hle : |hH.eigenvalues i| ≤ ∑ j : ι, |hH.eigenvalues j| :=
    Finset.single_le_sum (f := fun j ↦ |hH.eigenvalues j|) (fun j _ ↦ abs_nonneg _)
      (Finset.mem_univ i)
  have habs := neg_abs_le (hH.eigenvalues i)
  linarith

end DefinitenessAndShift

/-! ### 3. Full-Triple Haynsworth Inertia Additivity and Symmetric Saddle-Point Blocks -/

section HaynsworthAndSaddlePoint

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **Generalized singular-pivot Haynsworth inertia additivity** for the full triple:
if `A` and `G` are symmetric and `A * G * B = B`, then
`I([A B; Bᵀ D]) = I(A) + I(D - Bᵀ * G * B)`. -/
theorem inertia_fromBlocks_of_mul_eq
    {A G : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} (D : Matrix κ κ ℝ)
    (hA : A.IsSymm) (hG : G.IsSymm) (hAGB : A * G * B = B) :
    inertia (fromBlocks A B Bᵀ D) =
      ((inertia A).1 + (inertia (D - Bᵀ * G * B)).1,
       (inertia A).2.1 + (inertia (D - Bᵀ * G * B)).2.1,
       (inertia A).2.2 + (inertia (D - Bᵀ * G * B)).2.2) := by
  classical
  let P : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := fromBlocks 1 0 (-(Bᵀ * G)) 1
  have hP : IsUnit P := by
    rw [Matrix.isUnit_fromBlocks_zero₁₂]
    exact ⟨isUnit_one, isUnit_one⟩
  have hPdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  have hBGA : Bᵀ * G * A = Bᵀ := by
    have ht := congrArg Matrix.transpose hAGB
    simpa [Matrix.transpose_mul, hG.eq, hA.eq, Matrix.mul_assoc] using ht
  have hPT : Pᵀ = fromBlocks 1 (-(G * B)) 0 1 := by
    simp [P, Matrix.fromBlocks_transpose, Matrix.transpose_mul, hG.eq]
  have hcongr : P * fromBlocks A B Bᵀ D * Pᵀ = fromBlocks A 0 0 (D - Bᵀ * G * B) := by
    have hmul : P * fromBlocks A B Bᵀ D = fromBlocks A B 0 (D - Bᵀ * G * B) := by
      simp [P, Matrix.fromBlocks_multiply, hBGA, sub_eq_add_neg, add_comm, Matrix.mul_assoc]
    rw [hmul, hPT]
    simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      neg_zero, Matrix.mul_one, Matrix.mul_neg]
    congr 1
    rw [← Matrix.mul_assoc, hAGB, neg_add_cancel]
  rw [← inertia_congr hPdet (fromBlocks A B Bᵀ D), hcongr, inertia_fromBlocks_zero]

/-- **Classical Haynsworth inertia additivity** around an invertible `(1,1)` block `A`:
`I([A B; Bᵀ D]) = I(A) + I(D - Bᵀ * A⁻¹ * B)` as full triples `(n₊, n₋, n₀)`. -/
theorem inertia_fromBlocks_of_isUnit₁₁ [DecidableEq ι]
    {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} (D : Matrix κ κ ℝ)
    (hA : A.IsSymm) (hu : IsUnit A) :
    inertia (fromBlocks A B Bᵀ D) =
      ((inertia A).1 + (inertia (D - Bᵀ * A⁻¹ * B)).1,
       (inertia A).2.1 + (inertia (D - Bᵀ * A⁻¹ * B)).2.1,
       (inertia A).2.2 + (inertia (D - Bᵀ * A⁻¹ * B)).2.2) := by
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hu
  have hAB : A * A⁻¹ * B = B := by
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left A B hAdet]
  exact inertia_fromBlocks_of_mul_eq D hA hA.inv hAB

/-- Dual `(2,2)` **classical Haynsworth inertia additivity** around an invertible `(2,2)` block
`D`: `I([A B; Bᵀ D]) = I(A - B * D⁻¹ * Bᵀ) + I(D)` as full triples `(n₊, n₋, n₀)`. -/
theorem inertia_fromBlocks_of_isUnit₂₂ [DecidableEq κ]
    (A : Matrix ι ι ℝ) {B : Matrix ι κ ℝ} {D : Matrix κ κ ℝ}
    (hD : D.IsSymm) (hu : IsUnit D) :
    inertia (fromBlocks A B Bᵀ D) =
      ((inertia (A - B * D⁻¹ * Bᵀ)).1 + (inertia D).1,
       (inertia (A - B * D⁻¹ * Bᵀ)).2.1 + (inertia D).2.1,
       (inertia (A - B * D⁻¹ * Bᵀ)).2.2 + (inertia D).2.2) := by
  have hswap : (fromBlocks D Bᵀ (Bᵀ)ᵀ A).submatrix (Equiv.sumComm κ ι).symm
      (Equiv.sumComm κ ι).symm = fromBlocks A B Bᵀ D := by
    rw [Equiv.sumComm_symm, Equiv.sumComm_apply, fromBlocks_submatrix_sum_swap_sum_swap,
      Matrix.transpose_transpose]
  calc
    inertia (fromBlocks A B Bᵀ D)
        = inertia ((fromBlocks D Bᵀ (Bᵀ)ᵀ A).submatrix (Equiv.sumComm κ ι).symm
            (Equiv.sumComm κ ι).symm) := by rw [hswap]
    _ = inertia (fromBlocks D Bᵀ (Bᵀ)ᵀ A) :=
        inertia_submatrix_equiv_self (Equiv.sumComm κ ι) _
    _ = ((inertia (A - B * D⁻¹ * Bᵀ)).1 + (inertia D).1,
         (inertia (A - B * D⁻¹ * Bᵀ)).2.1 + (inertia D).2.1,
         (inertia (A - B * D⁻¹ * Bᵀ)).2.2 + (inertia D).2.2) := by
        rw [inertia_fromBlocks_of_isUnit₁₁ A hD hu, Matrix.transpose_transpose]
        simp only [add_comm]

private lemma saddlePoint_mul_inv [DecidableEq ι] (A : Matrix ι ι ℝ) {B : Matrix ι ι ℝ}
    (hB : IsUnit B) :
    fromBlocks A Bᵀ B 0 * fromBlocks 0 B⁻¹ (Bᵀ)⁻¹ (-(Bᵀ)⁻¹ * A * B⁻¹) = 1 := by
  have hBdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB
  have hBTdet : IsUnit Bᵀ.det := by rwa [Matrix.det_transpose]
  have h11 : Bᵀ * (Bᵀ)⁻¹ = 1 := Matrix.mul_nonsing_inv Bᵀ hBTdet
  have h22 : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B hBdet
  have h12 : A * B⁻¹ + Bᵀ * (-(Bᵀ)⁻¹ * A * B⁻¹) = 0 := by
    calc
      A * B⁻¹ + Bᵀ * (-(Bᵀ)⁻¹ * A * B⁻¹)
          = A * B⁻¹ - (Bᵀ * (Bᵀ)⁻¹) * (A * B⁻¹) := by
              rw [Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc,
                Matrix.mul_assoc, sub_eq_add_neg]
      _ = 0 := by rw [h11, Matrix.one_mul, sub_self]
  simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  rw [h11, h22, h12, Matrix.fromBlocks_one]

/-- Invertibility of a symmetric saddle-point block matrix `fromBlocks A Bᵀ B 0` with square
invertible off-diagonal block `B`. -/
theorem isUnit_fromBlocks_saddlePoint [DecidableEq ι] (A : Matrix ι ι ℝ) {B : Matrix ι ι ℝ}
    (hB : IsUnit B) :
    IsUnit (fromBlocks A Bᵀ B 0) :=
  isUnit_iff_exists_inv.mpr ⟨_, saddlePoint_mul_inv A hB⟩

/-- Explicit inverse formula for a symmetric saddle-point block matrix `fromBlocks A Bᵀ B 0` with
invertible `B`: `(fromBlocks A Bᵀ B 0)⁻¹ = fromBlocks 0 B⁻¹ (Bᵀ)⁻¹ (-(Bᵀ)⁻¹ * A * B⁻¹)`. -/
theorem inv_fromBlocks_saddlePoint [DecidableEq ι] (A : Matrix ι ι ℝ) {B : Matrix ι ι ℝ}
    (hB : IsUnit B) :
    (fromBlocks A Bᵀ B 0)⁻¹ = fromBlocks 0 B⁻¹ (Bᵀ)⁻¹ (-(Bᵀ)⁻¹ * A * B⁻¹) :=
  Matrix.inv_eq_right_inv (saddlePoint_mul_inv A hB)

/-- **Saddle-point block inertia**: for any symmetric `A : Matrix ι ι ℝ` and invertible
`B : Matrix ι ι ℝ`, `inertia (fromBlocks A Bᵀ B 0) = (Fintype.card ι, Fintype.card ι, 0)`
independently of `A` and `B` (in particular without assuming `A` is invertible). -/
theorem inertia_fromBlocks_saddlePoint [DecidableEq ι] {A B : Matrix ι ι ℝ}
    (hA : A.IsSymm) (hB : IsUnit B) :
    inertia (fromBlocks A Bᵀ B 0) = (Fintype.card ι, Fintype.card ι, 0) := by
  have hBdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB
  have hBinv : IsUnit B⁻¹ := (Matrix.isUnit_nonsing_inv_iff).mpr hB
  have hBT_inv : Bᵀ * (B⁻¹)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hBdet, Matrix.transpose_one]
  let P₁ : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := fromBlocks 1 ((-(1 / 2 : ℝ)) • A * B⁻¹) 0 1
  have hP₁ : IsUnit P₁.det := (Matrix.isUnit_iff_isUnit_det P₁).mp <| by
    rw [Matrix.isUnit_fromBlocks_zero₂₁]; exact ⟨isUnit_one, isUnit_one⟩
  have hM₁ : P₁ * fromBlocks A Bᵀ B 0 * P₁ᵀ = fromBlocks 0 Bᵀ B 0 := by
    have hPT : P₁ᵀ = fromBlocks 1 0 ((-(1 / 2 : ℝ)) • (B⁻¹)ᵀ * A) 1 := by
      simp [P₁, Matrix.fromBlocks_transpose, Matrix.transpose_mul, hA.eq, Matrix.transpose_smul]
    have hmul : A * B⁻¹ * B = A := by
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hBdet, Matrix.mul_one]
    have hleft : P₁ * fromBlocks A Bᵀ B 0 =
        fromBlocks (A + (-(1 / 2 : ℝ)) • A) Bᵀ B 0 := by
      simp [P₁, Matrix.fromBlocks_multiply, hmul]
    have hright : Bᵀ * ((-(1 / 2 : ℝ)) • (B⁻¹)ᵀ * A) = (-(1 / 2 : ℝ)) • A := by
      rw [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, hBT_inv, Matrix.one_mul]
    rw [hleft, hPT]
    simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.mul_one]
    congr 1
    rw [hright]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
    ring
  let P₂ : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := fromBlocks 1 0 0 B⁻¹
  have hP₂ : IsUnit P₂.det := (Matrix.isUnit_iff_isUnit_det P₂).mp <| by
    rw [Matrix.isUnit_fromBlocks_zero₁₂]; exact ⟨isUnit_one, hBinv⟩
  have hM₂ : P₂ * fromBlocks 0 Bᵀ B 0 * P₂ᵀ = fromBlocks 0 1 1 0 := by
    have hPT : P₂ᵀ = fromBlocks 1 0 0 (B⁻¹)ᵀ := by simp [P₂, Matrix.fromBlocks_transpose]
    rw [hPT]
    simp [P₂, Matrix.fromBlocks_multiply, Matrix.nonsing_inv_mul _ hBdet, hBT_inv]
  let P₃ : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := fromBlocks (1 : Matrix ι ι ℝ) 1 1 (-1)
  have hP₃ : IsUnit P₃.det := (Matrix.isUnit_iff_isUnit_det P₃).mp <| by
    refine isUnit_iff_exists_inv.mpr ⟨(1 / 2 : ℝ) • P₃, ?_⟩
    rw [Matrix.mul_smul]
    ext (i | i) (j | j) <;>
      simp [P₃, Matrix.fromBlocks_multiply, Matrix.one_apply, smul_eq_mul] <;>
      by_cases hij : i = j <;> simp [hij] <;> norm_num
  let d : ι ⊕ ι → ℝ := Sum.elim (fun _ ↦ (2 : ℝ)) (fun _ ↦ (-2 : ℝ))
  have hM₃ : P₃ * fromBlocks 0 1 1 0 * P₃ᵀ = Matrix.diagonal d := by
    have hPT : P₃ᵀ = P₃ := by simp [P₃, Matrix.fromBlocks_transpose]
    rw [hPT]
    ext (i | i) (j | j) <;>
      simp [P₃, d, Matrix.fromBlocks_multiply, Matrix.one_apply] <;>
      by_cases hij : i = j <;> simp [hij] <;> norm_num
  rw [← inertia_congr hP₁, hM₁, ← inertia_congr hP₂, hM₂, ← inertia_congr hP₃, hM₃,
    inertia_diagonal]
  have hpos_set : (Finset.univ.filter fun x : ι ⊕ ι ↦ 0 < d x) =
      Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext (x | x) <;> simp [d]
  have hneg_set : (Finset.univ.filter fun x : ι ⊕ ι ↦ d x < 0) =
      Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext (x | x) <;> simp [d]
  have hzero_set : (Finset.univ.filter fun x : ι ⊕ ι ↦ d x = 0) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    rintro (x | x) _ <;> norm_num [d]
  rw [hpos_set, hneg_set, hzero_set, Finset.card_map, Finset.card_map, Finset.card_univ,
    Finset.card_empty]

end HaynsworthAndSaddlePoint

/-! ### 4. Concrete Inertia and Sharpness Witnesses -/

section Witnesses

/-- Concrete `Fin 2` positive-definite inertia witness `[[2, 1], [1, 2]]` with inertia `(2, 0, 0)`.
-/
theorem exists_inertia_posDef_fin_two :
    ∃ M : Matrix (Fin 2) (Fin 2) ℝ,
      M.IsSymm ∧ M.PosDef ∧ inertia M = (2, 0, 0) := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then (2 : ℝ) else 1
  have hM : M.IsSymm := by ext i j; simp [M, eq_comm]
  have hpos : M.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hM) fun x hx ↦ ?_
    have hval : star x ⬝ᵥ M *ᵥ x = (x 0 + x 1) ^ 2 + (x 0) ^ 2 + (x 1) ^ 2 := by
      simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    rw [hval]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (funext fun i ↦ by fin_cases i <;> simp [h])
    rcases hne with h0 | h1 <;> positivity
  refine ⟨M, hM, hpos, ?_⟩
  simpa using (posDef_iff_inertia_eq hM).mp hpos

/-- Concrete singular PSD `Fin 2` witness `[[1, 1], [1, 1]]` with `PosSemidef`, `¬ PosDef`,
`¬ IsUnit`, and inertia `(1, 0, 1)`. -/
theorem exists_inertia_singular_psd_fin_two :
    ∃ M : Matrix (Fin 2) (Fin 2) ℝ,
      M.IsSymm ∧ M.PosSemidef ∧ ¬ M.PosDef ∧ ¬ IsUnit M ∧ inertia M = (1, 0, 1) := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
  have hM : M.IsSymm := by ext i j; rfl
  let hH : M.IsHermitian := isHermitian_iff_isSymm.mpr hM
  let u : Fin 2 → ℝ := fun _ ↦ 1
  have houter : M = Matrix.vecMulVec u u := by ext i j; simp [M, u, Matrix.vecMulVec_apply]
  have hpsd : M.PosSemidef := by
    rw [houter]
    simpa [star_trivial] using Matrix.posSemidef_vecMulVec_self_star u
  have hdet0 : M.det = 0 := by rw [Matrix.det_fin_two]; simp [M]
  have hnotUnit : ¬ IsUnit M := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]; exact not_not.mpr hdet0
  have hnotDef : ¬ M.PosDef := fun h ↦ hnotUnit h.isUnit
  have hrk : M.rank = 1 := by
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 then (1 : ℝ) else if i = 1 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0
    have hPdet : IsUnit P.det := by
      rw [Matrix.det_fin_two, isUnit_iff_ne_zero]; simp [P]
    have hPM : P * M * Pᵀ = Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (4 : ℝ) else 0) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [P, M, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    have hrank_eq : M.rank = (P * M * Pᵀ).rank := by
      rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ (by rwa [Matrix.det_transpose]),
        Matrix.rank_mul_eq_right_of_isUnit_det _ _ hPdet]
    rw [hrank_eq, hPM, Matrix.rank_diagonal, Fintype.card_subtype, Finset.card_eq_one]
    exact ⟨0, by ext x; fin_cases x <;> simp⟩
  have hneg0 : negEigCount hH = 0 := (negEigCount_eq_zero_iff_posSemidef hH).mpr hpsd
  have hrkSum := posEigCount_add_negEigCount_eq_rank hH
  have hzero1 : zeroEigCount hH = 1 := by
    rw [zeroEigCount_eq_card_sub_rank hH, hrk, Fintype.card_fin]
  have hpos1 : posEigCount hH = 1 := by omega
  refine ⟨M, hM, hpsd, hnotDef, hnotUnit, ?_⟩
  rw [hH.inertia_eq_matrixInertia, matrixInertia_def, hpos1, hneg0, hzero1]

/-- Concrete saddle-point `2 × 2` block matrix witness (`A = [3]`, `B = [2]`) with inertia
`(1, 1, 0)` and explicit inverse. -/
theorem exists_inertia_saddlePoint_fin_two :
    let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 3
    let B : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 2
    let M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := fromBlocks A Bᵀ B 0
    M.IsSymm ∧
    IsUnit M ∧
    inertia M = (1, 1, 0) ∧
    M⁻¹ = fromBlocks 0 B⁻¹ (Bᵀ)⁻¹ (-(Bᵀ)⁻¹ * A * B⁻¹) := by
  intro A B M
  have hA : A.IsSymm := by ext i j; rfl
  have hM : M.IsSymm := Matrix.isSymm_fromBlocks_iff.mpr ⟨hA, rfl, rfl, Matrix.isSymm_zero⟩
  have hB : IsUnit B := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    simp [B]
  refine ⟨hM, isUnit_fromBlocks_saddlePoint A hB, ?_, inv_fromBlocks_saddlePoint A hB⟩
  simpa using inertia_fromBlocks_saddlePoint hA hB

/-- Congruence sharpness witness: non-invertible congruence `P` (`¬ IsUnit P`) fails to preserve
the inertia triple of the `2 × 2` identity matrix (`(2, 0, 0)` vs `(1, 0, 1)`). -/
theorem exists_inertia_congr_sharpness_fin_two :
    ∃ P : Matrix (Fin 2) (Fin 2) ℝ,
      (P * 1 * Pᵀ).IsSymm ∧
      ¬ IsUnit P ∧
      inertia (1 : Matrix (Fin 2) (Fin 2) ℝ) = (2, 0, 0) ∧
      inertia (P * 1 * Pᵀ) = (1, 0, 1) ∧
      inertia (P * 1 * Pᵀ) ≠ inertia (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  let P : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0)
  have hPnot : ¬ IsUnit P := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_diagonal]
    simp
  have hP1P_eq : P * (1 : Matrix (Fin 2) (Fin 2) ℝ) * Pᵀ = P := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two]
  have hP1P_symm : (P * (1 : Matrix (Fin 2) (Fin 2) ℝ) * Pᵀ).IsSymm :=
    isSymm_congr P Matrix.isSymm_one
  have hInP : inertia (P * (1 : Matrix (Fin 2) (Fin 2) ℝ) * Pᵀ) = (1, 0, 1) := by
    rw [hP1P_eq, inertia_diagonal]
    have hpos : (Finset.univ.filter fun i : Fin 2 ↦ (0 : ℝ) < if i = 0 then 1 else 0).card = 1 :=
      Finset.card_eq_one.mpr ⟨0, by ext x; fin_cases x <;> simp⟩
    have hneg :
        (Finset.univ.filter fun i : Fin 2 ↦ (if i = 0 then (1 : ℝ) else 0) < 0).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x _; fin_cases x <;> norm_num
    have hzero :
        (Finset.univ.filter fun i : Fin 2 ↦ (if i = 0 then (1 : ℝ) else 0) = 0).card = 1 :=
      Finset.card_eq_one.mpr ⟨1, by ext x; fin_cases x <;> simp⟩
    rw [hpos, hneg, hzero]
  refine ⟨P, hP1P_symm, hPnot, ?_, hInP, ?_⟩
  · simp
  · rw [hInP]; simp

end Witnesses

end Matrix
