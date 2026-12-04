module

public import PaperLib.Analysis.Matrix.UnitarySVD

import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Positive-Definite Upper/Lower Cholesky Inverses, Diagonal Scaling, and Gram–Schmidt Uniqueness

For finite positive-definite matrices over an `RCLike` scalar field `𝕜` ($\mathbb{R}$ or
$\mathbb{C}$), this module develops:

1. **Lower-triangular Gram Cholesky factorization**: uniqueness
   `Matrix.IsLowerTriangular.eq_of_conjTranspose_mul_self_eq`, `∃!` existence
   `Matrix.PosDef.existsUnique_isLowerTriangular_conjTranspose_mul_self`, and the canonical factor
   `Matrix.PosDef.choleskyLowerFactor` constructed via `OrderDual` from
   `Matrix.PosDef.choleskyUpper`.
2. **Upper and lower Cholesky inverse API**: triangularity, positivity, and reciprocal
   identities on the diagonal, invertibility, precision-matrix factorizations
   `M⁻¹ = L⁻¹ * (L⁻¹)ᴴ`, and whitening identities `(L⁻¹)ᴴ * M * L⁻¹ = 1`.
3. **Congruence diagonal scaling**: exact transformation laws for `choleskyUpper`,
   `choleskyLowerFactor`, and their inverses under positive real diagonal congruence
   `Dᴴ * B * D`.
4. **Gram–Schmidt column uniqueness**: characterization of the columns of `hM.choleskyUpper⁻¹`
   and `hM.choleskyLowerFactor⁻¹` via triangularity, diagonal positivity, and `M`-orthonormality.

- `\label{cgs:def:cholesky-lower}`: `Matrix.PosDef.choleskyLowerFactor`,
  `Matrix.PosDef.choleskyLowerFactor_def`.
- `\label{cgs:thm:cholesky-inverses}`: `Matrix.IsLowerTriangular.eq_of_conjTranspose_mul_self_eq`,
  `Matrix.PosDef.existsUnique_isLowerTriangular_conjTranspose_mul_self`,
  `Matrix.PosDef.choleskyUpper_inv_isUpperTriangular`,
  `Matrix.PosDef.choleskyUpper_inv_apply_diag`, `Matrix.PosDef.choleskyUpper_inv_pos_diag`,
  `Matrix.PosDef.conjTranspose_choleskyUpper_inv_mul_self_mul`,
  `Matrix.PosDef.isLowerTriangular_choleskyLowerFactor`,
  `Matrix.PosDef.choleskyLowerFactor_diag_pos`,
  `Matrix.PosDef.conjTranspose_choleskyLowerFactor_mul_self`,
  `Matrix.PosDef.eq_choleskyLowerFactor_of_isLowerTriangular`,
  `Matrix.PosDef.choleskyLowerFactor_eq_dual`,
  `Matrix.PosDef.choleskyLowerFactor_inv_eq_dual`, `Matrix.PosDef.isUnit_choleskyLowerFactor`,
  `Matrix.PosDef.inv_eq_choleskyLowerFactor_inv_mul_conjTranspose`,
  `Matrix.PosDef.isLowerTriangular_choleskyLowerFactor_inv`,
  `Matrix.PosDef.choleskyLowerFactor_inv_apply_diag`,
  `Matrix.PosDef.choleskyLowerFactor_inv_diag_pos`,
  `Matrix.PosDef.conjTranspose_choleskyLowerFactor_inv_mul_self_mul`.
- `\label{cgs:prop:diagonal-scaling}`: `Matrix.PosDef.posDef_conjTranspose_diagonal_mul_self`,
  `Matrix.PosDef.choleskyUpper_conjTranspose_diagonal_mul_self`,
  `Matrix.PosDef.choleskyLowerFactor_conjTranspose_diagonal_mul_self`,
  `Matrix.PosDef.choleskyUpper_inv_conjTranspose_diagonal_mul_self`,
  `Matrix.PosDef.choleskyLowerFactor_inv_conjTranspose_diagonal_mul_self`.
- `\label{cgs:thm:gram-schmidt-uniqueness}`:
  `Matrix.PosDef.sum_conj_choleskyUpper_inv_mul_eq_ite`,
  `Matrix.PosDef.eq_choleskyUpper_inv_of_isUpperTriangular_orthonormal`,
  `Matrix.PosDef.eq_choleskyUpper_inv_of_isUpperTriangular_orthonormal_complex`,
  `Matrix.PosDef.eq_choleskyLowerFactor_inv_of_isLowerTriangular_orthonormal`.
-/

public section

open scoped ComplexOrder Matrix

namespace Matrix

noncomputable section PosDefCholesky

open OrderDual

private lemma submatrix_conjTranspose_mul_self {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    (A : Matrix m m 𝕜) (e : n ≃ m) :
    (A.submatrix e e)ᴴ * A.submatrix e e = (Aᴴ * A).submatrix e e := by
  rw [← submatrix_mul_equiv Aᴴ A e e e]; rfl

private lemma pos_mul_ofReal {𝕜 : Type*} [RCLike 𝕜] {x : 𝕜} {r : ℝ} (hx : 0 < x) (hr : 0 < r) :
    0 < x * (r : 𝕜) := by
  obtain ⟨s, hs, h⟩ := RCLike.pos_iff_exists_ofReal.mp hx
  rw [← h, ← RCLike.ofReal_mul]; exact RCLike.ofReal_pos.mpr (mul_pos hs hr)

private lemma inv_of_pos_rclike {𝕜 : Type*} [RCLike 𝕜] {x : 𝕜} (hx : 0 < x) : 0 < x⁻¹ := by
  obtain ⟨r, hr, h⟩ := RCLike.pos_iff_exists_ofReal.mp hx
  rw [← h, ← RCLike.ofReal_inv]; exact RCLike.ofReal_pos.mpr (inv_pos.mpr hr)

/-- **Uniqueness of lower-triangular Gram Cholesky factors over `ℝ` or `ℂ`**. -/
theorem IsLowerTriangular.eq_of_conjTranspose_mul_self_eq {𝕜 n : Type*} [RCLike 𝕜]
    [Fintype n] [LinearOrder n] {G₁ G₂ : Matrix n n 𝕜} (hG₁ : G₁.IsLowerTriangular)
    (hG₂ : G₂.IsLowerTriangular) (hG₁pos : ∀ i, 0 < G₁ i i) (hG₂pos : ∀ i, 0 < G₂ i i)
    (hgram : G₁ᴴ * G₁ = G₂ᴴ * G₂) : G₁ = G₂ := by
  have hR := IsUpperTriangular.eq_of_conjTranspose_mul_self_eq
    (R₁ := G₁.submatrix ofDual ofDual) (R₂ := G₂.submatrix ofDual ofDual)
    (fun _ _ h ↦ hG₁ h) (fun _ _ h ↦ hG₂ h) (fun _ ↦ hG₁pos _) (fun _ ↦ hG₂pos _)
    (by simp only [submatrix_conjTranspose_mul_self, hgram])
  ext i j; exact congrFun (congrFun hR (toDual i)) (toDual j)

/-- **Existence and uniqueness of the positive-definite lower Gram Cholesky factor**. -/
theorem PosDef.existsUnique_isLowerTriangular_conjTranspose_mul_self {𝕜 n : Type*} [RCLike 𝕜]
    [LinearOrder n] [Fintype n] {M : Matrix n n 𝕜} (hM : M.PosDef) :
    ∃! G : Matrix n n 𝕜, G.IsLowerTriangular ∧ (∀ i, 0 < G i i) ∧ Gᴴ * G = M := by
  let hM' := hM.submatrix ofDual.injective
  let G := hM'.choleskyUpper.submatrix toDual toDual
  have hGgram : Gᴴ * G = M := by
    dsimp [G]
    rw [submatrix_conjTranspose_mul_self, hM'.conjTranspose_choleskyUpper_mul_self]; ext; rfl
  exact ⟨G, ⟨fun _ _ h ↦ hM'.isUpperTriangular_choleskyUpper h,
    fun i ↦ hM'.choleskyUpper_diag_pos (toDual i), hGgram⟩, fun G' ⟨h1, h2, h3⟩ ↦
    h1.eq_of_conjTranspose_mul_self_eq (fun _ _ h ↦ hM'.isUpperTriangular_choleskyUpper h) h2
      (fun i ↦ hM'.choleskyUpper_diag_pos (toDual i)) (h3.trans hGgram.symm)⟩

namespace PosDef

section CholeskyFactors

variable {𝕜 n : Type*} [RCLike 𝕜] [LinearOrder n] [Fintype n]

private lemma conj_inv_mul_self {M G : Matrix n n 𝕜} (hG : IsUnit G) (hGM : Gᴴ * G = M) :
    (G⁻¹)ᴴ * M * G⁻¹ = 1 := by
  have hd := (Matrix.isUnit_iff_isUnit_det G).mp hG
  rw [← hGM, Matrix.mul_assoc, Matrix.mul_assoc _ G G⁻¹, Matrix.mul_nonsing_inv _ hd,
    Matrix.mul_one, ← conjTranspose_mul, Matrix.mul_nonsing_inv _ hd, conjTranspose_one]

private lemma inv_diag_eq_of_upper {R : Matrix n n 𝕜} (hR : R.IsUpperTriangular)
    (hRpos : ∀ i, 0 < R i i) (hRu : IsUnit R) (i : n) : R⁻¹ i i = (R i i)⁻¹ := by
  have hdet := (Matrix.isUnit_iff_isUnit_det R).mp hRu
  let _ := Matrix.invertibleOfIsUnitDet R hdet
  have hm := congrArg (fun A : Matrix n n 𝕜 ↦ A i i) (Matrix.nonsing_inv_mul R hdet)
  rw [mul_apply_diag_of_isUpperTriangular (Matrix.blockTriangular_inv_of_blockTriangular hR) hR i,
    Matrix.one_apply_eq] at hm
  exact mul_right_cancel₀ (hRpos i).ne' (hm.trans (inv_mul_cancel₀ (hRpos i).ne').symm)

/-- The inverse `(hM.choleskyUpper)⁻¹` of an upper Cholesky factor over `𝕜` is upper
triangular. -/
theorem choleskyUpper_inv_isUpperTriangular {M : Matrix n n 𝕜} (hM : M.PosDef) :
    hM.choleskyUpper⁻¹.IsUpperTriangular := by
  let _ := Matrix.invertibleOfIsUnitDet _
    ((Matrix.isUnit_iff_isUnit_det _).mp hM.isUnit_choleskyUpper)
  exact Matrix.blockTriangular_inv_of_blockTriangular hM.isUpperTriangular_choleskyUpper

/-- Each diagonal entry of `hM.choleskyUpper⁻¹` equals `(hM.choleskyUpper i i)⁻¹`. -/
@[simp, grind =]
theorem choleskyUpper_inv_apply_diag {M : Matrix n n 𝕜} (hM : M.PosDef) (i : n) :
    hM.choleskyUpper⁻¹ i i = (hM.choleskyUpper i i)⁻¹ :=
  inv_diag_eq_of_upper hM.isUpperTriangular_choleskyUpper hM.choleskyUpper_diag_pos
    hM.isUnit_choleskyUpper i

/-- Every diagonal entry of `hM.choleskyUpper⁻¹` over `𝕜` is strictly positive. -/
theorem choleskyUpper_inv_pos_diag {M : Matrix n n 𝕜} (hM : M.PosDef) (i : n) :
    0 < hM.choleskyUpper⁻¹ i i :=
  (hM.choleskyUpper_inv_apply_diag i).symm ▸ inv_of_pos_rclike (hM.choleskyUpper_diag_pos i)

/-- Whitening identity `(hM.choleskyUpper⁻¹)ᴴ * M * hM.choleskyUpper⁻¹ = 1`. -/
@[simp, grind =]
theorem conjTranspose_choleskyUpper_inv_mul_self_mul {M : Matrix n n 𝕜} (hM : M.PosDef) :
    (hM.choleskyUpper⁻¹)ᴴ * M * hM.choleskyUpper⁻¹ = 1 :=
  conj_inv_mul_self hM.isUnit_choleskyUpper hM.conjTranspose_choleskyUpper_mul_self

/-- The unique lower-triangular positive-diagonal Gram Cholesky factor `G` (`Gᴴ * G = M`). -/
def choleskyLowerFactor {M : Matrix n n 𝕜} (hM : M.PosDef) : Matrix n n 𝕜 :=
  hM.existsUnique_isLowerTriangular_conjTranspose_mul_self.choose

/-- Definitional expansion of `Matrix.PosDef.choleskyLowerFactor`. -/
theorem choleskyLowerFactor_def {M : Matrix n n 𝕜} (hM : M.PosDef) : hM.choleskyLowerFactor =
    hM.existsUnique_isLowerTriangular_conjTranspose_mul_self.choose := by rfl

/-- `hM.choleskyLowerFactor` is lower triangular. -/
theorem isLowerTriangular_choleskyLowerFactor {M : Matrix n n 𝕜} (hM : M.PosDef) :
    hM.choleskyLowerFactor.IsLowerTriangular :=
  hM.existsUnique_isLowerTriangular_conjTranspose_mul_self.choose_spec.1.1

/-- Every diagonal entry of `hM.choleskyLowerFactor` is strictly positive. -/
theorem choleskyLowerFactor_diag_pos {M : Matrix n n 𝕜} (hM : M.PosDef) (i : n) :
    0 < hM.choleskyLowerFactor i i :=
  hM.existsUnique_isLowerTriangular_conjTranspose_mul_self.choose_spec.1.2.1 i

/-- Gram reconstruction identity `hM.choleskyLowerFactorᴴ * hM.choleskyLowerFactor = M`. -/
@[simp, grind =]
theorem conjTranspose_choleskyLowerFactor_mul_self {M : Matrix n n 𝕜} (hM : M.PosDef) :
    hM.choleskyLowerFactorᴴ * hM.choleskyLowerFactor = M :=
  hM.existsUnique_isLowerTriangular_conjTranspose_mul_self.choose_spec.1.2.2

/-- Any lower-triangular positive-diagonal matrix `G` with `Gᴴ * G = M` equals
`hM.choleskyLowerFactor`. -/
theorem eq_choleskyLowerFactor_of_isLowerTriangular {M G : Matrix n n 𝕜} (hM : M.PosDef)
    (hG : G.IsLowerTriangular) (hGpos : ∀ i, 0 < G i i) (hGgram : Gᴴ * G = M) :
    G = hM.choleskyLowerFactor :=
  hM.existsUnique_isLowerTriangular_conjTranspose_mul_self.choose_spec.2 G ⟨hG, hGpos, hGgram⟩

/-- Dual-order identification of `hM.choleskyLowerFactor` in terms of `choleskyUpper`. -/
theorem choleskyLowerFactor_eq_dual {M : Matrix n n 𝕜} (hM : M.PosDef) :
    hM.choleskyLowerFactor =
      (hM.submatrix ofDual.injective).choleskyUpper.submatrix toDual toDual := by
  let hM' := hM.submatrix ofDual.injective; symm
  refine hM.eq_choleskyLowerFactor_of_isLowerTriangular
    (fun _ _ h ↦ hM'.isUpperTriangular_choleskyUpper h) (fun i ↦ hM'.choleskyUpper_diag_pos _) ?_
  rw [submatrix_conjTranspose_mul_self, hM'.conjTranspose_choleskyUpper_mul_self]; ext; rfl

/-- Dual-order identification of `hM.choleskyLowerFactor⁻¹` in terms of `choleskyUpper⁻¹`. -/
theorem choleskyLowerFactor_inv_eq_dual {M : Matrix n n 𝕜} (hM : M.PosDef) :
    hM.choleskyLowerFactor⁻¹ =
      (hM.submatrix ofDual.injective).choleskyUpper⁻¹.submatrix toDual toDual := by
  let hM' := hM.submatrix ofDual.injective
  let R := hM'.choleskyUpper
  refine Matrix.inv_eq_right_inv ?_; rw [hM.choleskyLowerFactor_eq_dual]
  change R.submatrix toDual toDual * R⁻¹.submatrix toDual toDual = 1
  rw [submatrix_mul_equiv R R⁻¹ toDual toDual toDual,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hM'.isUnit_choleskyUpper)]
  ext; simp [Matrix.one_apply, toDual.injective.eq_iff]

/-- `hM.choleskyLowerFactor` is invertible. -/
theorem isUnit_choleskyLowerFactor {M : Matrix n n 𝕜} (hM : M.PosDef) :
    IsUnit hM.choleskyLowerFactor := by
  rw [Matrix.isUnit_iff_isUnit_det,
    det_of_isLowerTriangular _ hM.isLowerTriangular_choleskyLowerFactor]
  exact IsUnit.mk0 _
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hM.choleskyLowerFactor_diag_pos i).ne')

/-- Precision-matrix factorization
`M⁻¹ = hM.choleskyLowerFactor⁻¹ * (hM.choleskyLowerFactor⁻¹)ᴴ`. -/
theorem inv_eq_choleskyLowerFactor_inv_mul_conjTranspose {M : Matrix n n 𝕜} (hM : M.PosDef) :
    M⁻¹ = hM.choleskyLowerFactor⁻¹ * (hM.choleskyLowerFactor⁻¹)ᴴ :=
  inv_eq_inv_mul_conjTranspose_of_eq_conjTranspose_mul_self
    hM.conjTranspose_choleskyLowerFactor_mul_self.symm

/-- `hM.choleskyLowerFactor⁻¹` is lower triangular. -/
theorem isLowerTriangular_choleskyLowerFactor_inv {M : Matrix n n 𝕜} (hM : M.PosDef) :
    hM.choleskyLowerFactor⁻¹.IsLowerTriangular :=
  hM.choleskyLowerFactor_inv_eq_dual ▸
    fun _ _ h ↦ (hM.submatrix ofDual.injective).choleskyUpper_inv_isUpperTriangular h

/-- Each diagonal entry of `hM.choleskyLowerFactor⁻¹` equals `(hM.choleskyLowerFactor i i)⁻¹`. -/
@[simp, grind =]
theorem choleskyLowerFactor_inv_apply_diag {M : Matrix n n 𝕜} (hM : M.PosDef) (i : n) :
    hM.choleskyLowerFactor⁻¹ i i = (hM.choleskyLowerFactor i i)⁻¹ := by
  rw [hM.choleskyLowerFactor_inv_eq_dual, hM.choleskyLowerFactor_eq_dual]
  exact (hM.submatrix ofDual.injective).choleskyUpper_inv_apply_diag (toDual i)

/-- Every diagonal entry of `hM.choleskyLowerFactor⁻¹` is strictly positive. -/
theorem choleskyLowerFactor_inv_diag_pos {M : Matrix n n 𝕜} (hM : M.PosDef) (i : n) :
    0 < hM.choleskyLowerFactor⁻¹ i i :=
  hM.choleskyLowerFactor_inv_eq_dual ▸
    (hM.submatrix ofDual.injective).choleskyUpper_inv_pos_diag _

/-- Whitening identity `(hM.choleskyLowerFactor⁻¹)ᴴ * M * hM.choleskyLowerFactor⁻¹ = 1`. -/
@[simp, grind =]
theorem conjTranspose_choleskyLowerFactor_inv_mul_self_mul {M : Matrix n n 𝕜} (hM : M.PosDef) :
    (hM.choleskyLowerFactor⁻¹)ᴴ * M * hM.choleskyLowerFactor⁻¹ = 1 :=
  conj_inv_mul_self hM.isUnit_choleskyLowerFactor hM.conjTranspose_choleskyLowerFactor_mul_self

end CholeskyFactors

section DiagonalScalingAndGramSchmidt

/-- Positive real diagonal congruence preserves positive definiteness over `𝕜`. -/
theorem posDef_conjTranspose_diagonal_mul_self {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {B : Matrix n n 𝕜} (hB : B.PosDef) {d : n → ℝ} (hd : ∀ i, 0 < d i) :
    ((diagonal (fun i ↦ (d i : 𝕜)))ᴴ * B * diagonal (fun i ↦ (d i : 𝕜))).PosDef := by
  refine hB.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit ?_)
  rw [Matrix.isUnit_iff_isUnit_det, det_diagonal]
  exact IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ RCLike.ofReal_ne_zero.mpr (hd i).ne')

variable {𝕜 n : Type*} [RCLike 𝕜] [LinearOrder n] [Fintype n]

/-- **Upper Cholesky diagonal scaling**: `hM.choleskyUpper = hB.choleskyUpper * D`. -/
theorem choleskyUpper_conjTranspose_diagonal_mul_self {B M : Matrix n n 𝕜} (hB : B.PosDef)
    (hM : M.PosDef) {d : n → ℝ} (hd : ∀ i, 0 < d i)
    (hMB : M = (diagonal (fun i ↦ (d i : 𝕜)))ᴴ * B * diagonal (fun i ↦ (d i : 𝕜))) :
    hM.choleskyUpper = hB.choleskyUpper * diagonal (fun i ↦ (d i : 𝕜)) := by
  symm
  let D : Matrix n n 𝕜 := diagonal (fun i ↦ (d i : 𝕜))
  have hD : D.IsUpperTriangular := fun _ _ hab ↦ diagonal_apply_ne _ hab.ne'
  refine hM.eq_choleskyUpper_of_isUpperTriangular (hB.isUpperTriangular_choleskyUpper.mul hD)
    (fun i ↦ ?_) (by
      simp only [conjTranspose_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc _ hB.choleskyUpper, hB.conjTranspose_choleskyUpper_mul_self, hMB,
        Matrix.mul_assoc])
  rw [mul_apply_diag_of_isUpperTriangular hB.isUpperTriangular_choleskyUpper hD i]
  dsimp [D]; rw [diagonal_apply_eq]; exact pos_mul_ofReal (hB.choleskyUpper_diag_pos i) (hd i)

/-- **Lower Cholesky diagonal scaling**: `hM.choleskyLowerFactor = hB.choleskyLowerFactor * D`. -/
theorem choleskyLowerFactor_conjTranspose_diagonal_mul_self {B M : Matrix n n 𝕜} (hB : B.PosDef)
    (hM : M.PosDef) {d : n → ℝ} (hd : ∀ i, 0 < d i)
    (hMB : M = (diagonal (fun i ↦ (d i : 𝕜)))ᴴ * B * diagonal (fun i ↦ (d i : 𝕜))) :
    hM.choleskyLowerFactor = hB.choleskyLowerFactor * diagonal (fun i ↦ (d i : 𝕜)) := by
  symm
  let D : Matrix n n 𝕜 := diagonal (fun i ↦ (d i : 𝕜))
  have hD : D.IsLowerTriangular := fun a b hab ↦ diagonal_apply_ne _ (show a < b from hab).ne
  refine hM.eq_choleskyLowerFactor_of_isLowerTriangular
    (hB.isLowerTriangular_choleskyLowerFactor.mul hD) (fun i ↦ ?_) (by
      simp only [conjTranspose_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc _ hB.choleskyLowerFactor,
        hB.conjTranspose_choleskyLowerFactor_mul_self, hMB, Matrix.mul_assoc])
  rw [mul_apply_diag_of_isLowerTriangular hB.isLowerTriangular_choleskyLowerFactor hD i]
  dsimp [D]; rw [diagonal_apply_eq]
  exact pos_mul_ofReal (hB.choleskyLowerFactor_diag_pos i) (hd i)

/-- **Upper Cholesky inverse diagonal scaling**:
`hM.choleskyUpper⁻¹ = D⁻¹ * hB.choleskyUpper⁻¹`. -/
theorem choleskyUpper_inv_conjTranspose_diagonal_mul_self {B M : Matrix n n 𝕜} (hB : B.PosDef)
    (hM : M.PosDef) {d : n → ℝ} (hd : ∀ i, 0 < d i)
    (hMB : M = (diagonal (fun i ↦ (d i : 𝕜)))ᴴ * B * diagonal (fun i ↦ (d i : 𝕜))) :
    hM.choleskyUpper⁻¹ = (diagonal (fun i ↦ (d i : 𝕜)))⁻¹ * hB.choleskyUpper⁻¹ := by
  rw [choleskyUpper_conjTranspose_diagonal_mul_self hB hM hd hMB, Matrix.mul_inv_rev]

/-- **Lower Cholesky inverse diagonal scaling**:
`hM.choleskyLowerFactor⁻¹ = D⁻¹ * hB.choleskyLowerFactor⁻¹`. -/
theorem choleskyLowerFactor_inv_conjTranspose_diagonal_mul_self {B M : Matrix n n 𝕜}
    (hB : B.PosDef) (hM : M.PosDef) {d : n → ℝ} (hd : ∀ i, 0 < d i)
    (hMB : M = (diagonal (fun i ↦ (d i : 𝕜)))ᴴ * B * diagonal (fun i ↦ (d i : 𝕜))) :
    hM.choleskyLowerFactor⁻¹ = (diagonal (fun i ↦ (d i : 𝕜)))⁻¹ * hB.choleskyLowerFactor⁻¹ := by
  rw [choleskyLowerFactor_conjTranspose_diagonal_mul_self hB hM hd hMB, Matrix.mul_inv_rev]

/-- Columns of `hM.choleskyUpper⁻¹` are `M`-orthonormal. -/
theorem sum_conj_choleskyUpper_inv_mul_eq_ite {M : Matrix n n 𝕜} (hM : M.PosDef) (j k : n) :
    (∑ a, ∑ b, star (hM.choleskyUpper⁻¹ a j) * M a b * hM.choleskyUpper⁻¹ b k) =
      if j = k then 1 else 0 := by
  rw [← Matrix.one_apply, ← congrArg (fun A : Matrix n n 𝕜 ↦ A j k)
    hM.conjTranspose_choleskyUpper_inv_mul_self_mul]
  simp only [Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul]; rw [Finset.sum_comm]

/-- **Gram–Schmidt / Cholesky column uniqueness characterization**. -/
theorem eq_choleskyUpper_inv_of_isUpperTriangular_orthonormal {M : Matrix n n 𝕜} (hM : M.PosDef)
    {c : n → n → 𝕜} (htri : ∀ k i, k < i → c k i = 0) (hpos : ∀ k, 0 < c k k)
    (horth : ∀ j k, (∑ a, ∑ b, star (c j a) * M a b * c k b) = if j = k then 1 else 0)
    (k i : n) : c k i = hM.choleskyUpper⁻¹ i k := by
  let C : Matrix n n 𝕜 := Matrix.of fun a b ↦ c b a
  have hCtri : C.IsUpperTriangular := fun a b hab ↦ htri b a hab
  have hCdet : IsUnit C.det := det_of_isUpperTriangular hCtri ▸
    IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr fun a _ ↦ (hpos a).ne')
  let _ := Matrix.invertibleOfIsUnitDet C hCdet
  have hCMC : Cᴴ * M * C = 1 := by
    ext j' k'; rw [Matrix.one_apply, ← horth j' k']
    simp only [C, Matrix.mul_apply, conjTranspose_apply, of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  have hRgram : (C⁻¹)ᴴ * C⁻¹ = M := by
    calc (C⁻¹)ᴴ * C⁻¹ = (C * C⁻¹)ᴴ * M * (C * C⁻¹) := by
          rw [← Matrix.mul_one (C⁻¹)ᴴ, ← hCMC]; simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = M := by rw [Matrix.mul_nonsing_inv C hCdet, conjTranspose_one, one_mul, mul_one]
  have hCeq : C = hM.choleskyUpper⁻¹ := by
    rw [← hM.eq_choleskyUpper_of_isUpperTriangular
      (Matrix.blockTriangular_inv_of_blockTriangular hCtri)
      (fun a ↦ (inv_diag_eq_of_upper hCtri hpos
        ((Matrix.isUnit_iff_isUnit_det C).mpr hCdet) a).symm ▸ inv_of_pos_rclike (hpos a))
      hRgram, Matrix.nonsing_inv_nonsing_inv C hCdet]
  exact congrArg (fun A : Matrix n n 𝕜 ↦ A i k) hCeq

/-- Complex variant of `eq_choleskyUpper_inv_of_isUpperTriangular_orthonormal` using real-part
positivity and vanishing imaginary parts on the diagonal. -/
theorem eq_choleskyUpper_inv_of_isUpperTriangular_orthonormal_complex {M : Matrix n n ℂ}
    (hM : M.PosDef) {c : n → n → ℂ} (htri : ∀ k i, k < i → c k i = 0)
    (hre : ∀ k, 0 < (c k k).re) (him : ∀ k, (c k k).im = 0)
    (horth : ∀ j k, (∑ a, ∑ b, star (c j a) * M a b * c k b) = if j = k then 1 else 0)
    (k i : n) : c k i = hM.choleskyUpper⁻¹ i k :=
  hM.eq_choleskyUpper_inv_of_isUpperTriangular_orthonormal htri
    (fun k ↦ Complex.pos_iff.mpr ⟨hre k, (him k).symm⟩) horth k i

/-- **Lower-triangular Gram–Schmidt / Cholesky column uniqueness characterization**. -/
theorem eq_choleskyLowerFactor_inv_of_isLowerTriangular_orthonormal {M : Matrix n n 𝕜}
    (hM : M.PosDef) {c : n → n → 𝕜} (htri : ∀ k i, i < k → c k i = 0) (hpos : ∀ k, 0 < c k k)
    (horth : ∀ j k, (∑ a, ∑ b, star (c j a) * M a b * c k b) = if j = k then 1 else 0)
    (k i : n) : c k i = hM.choleskyLowerFactor⁻¹ i k := by
  rw [hM.choleskyLowerFactor_inv_eq_dual]
  refine (hM.submatrix ofDual.injective).eq_choleskyUpper_inv_of_isUpperTriangular_orthonormal
    (c := fun k' i' ↦ c (ofDual k') (ofDual i')) (fun _ _ h ↦ htri _ _ h) (fun _ ↦ hpos _)
    (fun j' k' ↦ ?_) (toDual k) (toDual i)
  refine (Equiv.sum_comp toDual _).symm.trans ((Finset.sum_congr rfl fun _ _ ↦
    (Equiv.sum_comp toDual _).symm).trans ?_)
  simpa [submatrix_apply] using horth (ofDual j') (ofDual k')

end DiagonalScalingAndGramSchmidt

end PosDef

end PosDefCholesky

end Matrix
