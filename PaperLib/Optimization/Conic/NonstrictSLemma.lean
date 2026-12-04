module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.Optimization.Conic.MatrixSLemma

import PaperLib.LinearAlgebra.Matrix.AlbertSchur
import PaperLib.Analysis.Matrix.PrincipalPivot.Basic
import PaperLib.Optimization.Conic.YakubovichSLemma
import PaperLib.Optimization.Conic.SProcedure

/-!
# Non-Strict Matrix $\mathcal{S}$-Lemma and Column Projection

For real finite-dimensional matrices, this module develops the non-strict matrix
$\mathcal{S}$-lemma and the generalized-inverse Schur-complement theory for quadratic matrix
inequalities `quadMatForm N Z ≥ 0` without assuming strict negative definiteness `(-N₂₂).PosDef`
or `(-M₂₂).PosDef` (van Waarde–Camlibel–Eising–Trentelman 2023, Theorem 3.4 & Theorem 4.7):

1. **Pseudoinverse Schur completion (`Matrix.quadMatForm_eq_schur_sub_pinv`)**: for symmetric `N`
   satisfying the kernel inclusion `ker(N.toBlocks₂₂) ⊆ ker(N.toBlocks₁₂)`, setting
   `P₂ := -N.toBlocks₂₂`, `Zc := P₂.pinv * N.toBlocks₁₂ᵀ`, and
   `Q := N.toBlocks₁₁ + N.toBlocks₁₂ * P₂.pinv * N.toBlocks₁₂ᵀ` yields the exact algebraic
   identity `quadMatForm N Z = Q - (Z - Zc)ᵀ * P₂ * (Z - Zc)`, the vector identity
   `dotProduct_mulVec_eq_schur_sub_pinv`, symmetry `isSymm_schur_pinv`, center value
   `quadMatForm_schur_center_eq`, and Loewner maximality `quadMatForm_le_schur_center` when
   `N.toBlocks₂₂ ≤ 0`.
2. **Vector-to-matrix lift and Non-Strict Matrix $\mathcal{S}$-Lemma
   (`Matrix.sLemma_matrix_nonStrict_iff`)**: under `N.IsSymm`, `M.IsSymm`, `N.toBlocks₂₂ ≤ 0`,
   `ker(N.toBlocks₂₂) ⊆ ker(N.toBlocks₁₂)`, nonemptiness `∃ Z₀, (quadMatForm N Z₀).PosSemidef`,
   and vector strict feasibility `∃ z₀, 0 < z₀ ⬝ᵥ N *ᵥ z₀` (equivalently a positive eigenvalue
   of `N`), the non-strict matrix implication
   `∀ Z, (quadMatForm N Z).PosSemidef → (quadMatForm M Z).PosSemidef` holds if and only if
   `∃ α ≥ 0, (M - α • N).PosSemidef`, together with the factorized specialization
   `Matrix.sLemma_matrix_nonStrict_of_upperTri_factor_iff`.
3. **Column projection (`Matrix.quadMatSlice`, `Matrix.quadMatForm_quadMatSlice_image_eq`)**:
   compressing `N` along a nonzero vector `c : n → ℝ` via `quadMatSlice N c` reduces the image
   `{Z *ᵥ c | (quadMatForm N Z).PosSemidef}` to a `Unit`-indexed QMI.
4. **Non-vacuity and sharpness witnesses**: concrete finite-dimensional witnesses demonstrating
   singular blocks `N₂₂ ≠ 0` and `M₂₂`, sharpness of the positive-eigenvalue Slater hypothesis
   (`N ≤ 0`), and sharpness of nonemptiness (`Z(N) = ∅` with a positive eigenvalue).

## Main declarations

- `Matrix.quadMatForm_eq_schur_sub_pinv`, `Matrix.dotProduct_mulVec_eq_schur_sub_pinv`,
  `Matrix.quadMatForm_schur_center_eq`, `Matrix.isSymm_schur_pinv`,
  `Matrix.quadMatForm_le_schur_pinv`, `Matrix.quadMatForm_le_schur_center`.
- `Matrix.exists_quadMatForm_posSemidef_mulVec_eq`,
  `Matrix.exists_pos_dotProduct_mulVec_iff_exists_pos_eigenvalue`,
  `Matrix.sLemma_matrix_nonStrict_iff`, `Matrix.sLemma_matrix_nonStrict_of_eigenvalue_iff`,
  `Matrix.toBlocks₂₂_nonpos_of_upperTri_factor`,
  `Matrix.ker_toBlocks₂₂_le_ker_toBlocks₁₂_of_upperTri_factor`,
  `Matrix.sLemma_matrix_nonStrict_of_upperTri_factor_iff`.
- `Matrix.quadMatSlice`, `Matrix.quadMatSlice_def`, `Matrix.quadMatSlice_toBlocks₁₁`,
  `Matrix.quadMatSlice_toBlocks₁₂`, `Matrix.quadMatSlice_toBlocks₂₁`,
  `Matrix.quadMatSlice_toBlocks₂₂`, `Matrix.IsSymm.quadMatSlice`,
  `Matrix.quadMatSlice_toBlocks₂₂_nonpos`, `Matrix.quadMatSlice_ker_subset`,
  `Matrix.quadMatSlice_schur_center`, `Matrix.quadMatSlice_schur_value`,
  `Matrix.quadMatForm_unit_posSemidef_iff`, `Matrix.quadMatForm_quadMatSlice_image_eq`.
- `Matrix.exists_sLemma_matrix_nonStrict_singular_fin_two`,
  `Matrix.exists_sLemma_matrix_nonStrict_no_pos_eig_sharpness`,
  `Matrix.exists_sLemma_matrix_nonStrict_empty_sharpness`.
-/

public section

noncomputable section

open Set
open scoped Matrix MatrixOrder

namespace Matrix

/-! ### Helper Algebra and Pseudoinverse Schur Completion -/

section Helpers

private lemma real_dotProduct_self_nonneg {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)

private lemma real_dotProduct_self_pos {ι : Type*} [Fintype ι] {x : ι → ℝ} (hx : x ≠ 0) :
    0 < x ⬝ᵥ x := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (x i))
    ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩

private lemma isSymm_transpose_mul_mul_real {m p : Type*} [Fintype m]
    (B : Matrix m p ℝ) {A : Matrix m m ℝ} (hA : A.IsSymm) : (Bᵀ * A * B).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hA.eq, Matrix.mul_assoc]

private lemma isSymm_mul_mul_transpose_real {m p : Type*} [Fintype p]
    (B : Matrix m p ℝ) {A : Matrix p p ℝ} (hA : A.IsSymm) : (B * A * Bᵀ).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hA.eq, Matrix.mul_assoc]

private lemma isSymm_toBlocks₁₁ {n k : Type*} {N : Matrix (n ⊕ k) (n ⊕ k) ℝ}
    (hN : N.IsSymm) : N.toBlocks₁₁.IsSymm := by
  ext i j
  simpa [toBlocks₁₁] using hN.apply (Sum.inl i) (Sum.inl j)

private lemma isSymm_toBlocks₂₂ {n k : Type*} {N : Matrix (n ⊕ k) (n ⊕ k) ℝ}
    (hN : N.IsSymm) : N.toBlocks₂₂.IsSymm := by
  ext i j
  simpa [toBlocks₂₂] using hN.apply (Sum.inr i) (Sum.inr j)

private lemma toBlocks₂₁_eq_transpose_toBlocks₁₂ {n k : Type*} {N : Matrix (n ⊕ k) (n ⊕ k) ℝ}
    (hN : N.IsSymm) : N.toBlocks₂₁ = N.toBlocks₁₂ᵀ := by
  ext i j
  simpa [toBlocks₂₁, toBlocks₁₂] using (hN.apply (Sum.inr i) (Sum.inl j)).symm

private lemma mul_pinv_mul_toBlocks₁₂_eq_self {n k : Type*} [Fintype k]
    {N : Matrix (n ⊕ k) (n ⊕ k) ℝ}
    (hker : ∀ y : k → ℝ, N.toBlocks₂₂ *ᵥ y = 0 → N.toBlocks₁₂ *ᵥ y = 0) :
    N.toBlocks₁₂ * (-N.toBlocks₂₂).pinv * (-N.toBlocks₂₂) = N.toBlocks₁₂ := by
  refine ker_mulVecLin_le_iff_mul_pinv_mul_eq_self.mp fun y hy ↦ ?_
  rw [LinearMap.mem_ker, mulVecLin_apply] at hy ⊢
  refine hker y ?_
  have hneg : -(N.toBlocks₂₂ *ᵥ y) = 0 := by rwa [← neg_mulVec]
  exact neg_eq_zero.mp hneg

private lemma one_sub_mul_pinv_toBlocks₁₂_transpose_eq_zero {n k : Type*}
    [Fintype k] [DecidableEq k] {N : Matrix (n ⊕ k) (n ⊕ k) ℝ} (hN : N.IsSymm)
    (hker : ∀ y : k → ℝ, N.toBlocks₂₂ *ᵥ y = 0 → N.toBlocks₁₂ *ᵥ y = 0) :
    (1 - (-N.toBlocks₂₂) * (-N.toBlocks₂₂).pinv) * N.toBlocks₁₂ᵀ = 0 := by
  have hP₂ : (-N.toBlocks₂₂).IsSymm := (isSymm_toBlocks₂₂ hN).neg
  exact (hP₂.one_sub_mul_pinv_transpose_eq_zero_iff N.toBlocks₁₂).mpr
    (mul_pinv_mul_toBlocks₁₂_eq_self hker)

private lemma cauchySchwarz_posSemidef {n : Type*} [Fintype n] {Q : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (w x : n → ℝ) :
    (w ⬝ᵥ Q *ᵥ x) ^ 2 ≤ (w ⬝ᵥ Q *ᵥ w) * (x ⬝ᵥ Q *ᵥ x) := by
  have hQsym : Q.IsSymm := isHermitian_iff_isSymm.mp hQ.isHermitian
  have hsym : x ⬝ᵥ Q *ᵥ w = w ⬝ᵥ Q *ᵥ x := hQsym.dotProduct_mulVec_comm
  have hquad : ∀ t : ℝ, 0 ≤ (w ⬝ᵥ Q *ᵥ w) * t ^ 2 + 2 * (w ⬝ᵥ Q *ᵥ x) * t +
      x ⬝ᵥ Q *ᵥ x := fun t ↦ by
    have h0 := hQ.dotProduct_mulVec_nonneg (t • w + x)
    simp only [star_trivial, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, hsym] at h0
    linarith
  have hw0 : 0 ≤ w ⬝ᵥ Q *ᵥ w := by
    simpa only [star_trivial] using hQ.dotProduct_mulVec_nonneg w
  rcases eq_or_lt_of_le hw0 with hweq | hwpos
  · have hlin : ∀ t : ℝ, 0 ≤ 2 * (w ⬝ᵥ Q *ᵥ x) * t + x ⬝ᵥ Q *ᵥ x := fun t ↦ by
      simpa [← hweq] using hquad t
    have hwx0 : w ⬝ᵥ Q *ᵥ x = 0 := by
      by_contra hne
      have h0 := hlin (-(x ⬝ᵥ Q *ᵥ x + 1) / (2 * (w ⬝ᵥ Q *ᵥ x)))
      have hcancel : 2 * (w ⬝ᵥ Q *ᵥ x) * (-(x ⬝ᵥ Q *ᵥ x + 1) / (2 * (w ⬝ᵥ Q *ᵥ x))) =
          -(x ⬝ᵥ Q *ᵥ x + 1) := by
        field_simp [hne]
      linarith
    simp [← hweq, hwx0]
  · have hmin := hquad (-(w ⬝ᵥ Q *ᵥ x) / (w ⬝ᵥ Q *ᵥ w))
    have hcalc : (w ⬝ᵥ Q *ᵥ w) * (-(w ⬝ᵥ Q *ᵥ x) / (w ⬝ᵥ Q *ᵥ w)) ^ 2 +
        2 * (w ⬝ᵥ Q *ᵥ x) * (-(w ⬝ᵥ Q *ᵥ x) / (w ⬝ᵥ Q *ᵥ w)) + x ⬝ᵥ Q *ᵥ x =
        ((w ⬝ᵥ Q *ᵥ w) * (x ⬝ᵥ Q *ᵥ x) - (w ⬝ᵥ Q *ᵥ x) ^ 2) / (w ⬝ᵥ Q *ᵥ w) := by
      field_simp [hwpos.ne']
      ring
    rw [hcalc, div_nonneg_iff] at hmin
    rcases hmin with ⟨hnum, _⟩ | ⟨_, hden⟩
    · linarith
    · linarith

end Helpers

section SchurPinV

variable {n k : Type*}

/-- Symmetry of the Moore–Penrose Schur complement
`Q = N.toBlocks₁₁ + N.toBlocks₁₂ * (-N.toBlocks₂₂).pinv * N.toBlocks₁₂ᵀ` when `N` is symmetric. -/
theorem isSymm_schur_pinv [Fintype k] {N : Matrix (n ⊕ k) (n ⊕ k) ℝ} (hN : N.IsSymm) :
    (N.toBlocks₁₁ + N.toBlocks₁₂ * (-N.toBlocks₂₂).pinv * N.toBlocks₁₂ᵀ).IsSymm := by
  have hP₂_sym : (-N.toBlocks₂₂).IsSymm := (isSymm_toBlocks₂₂ hN).neg
  have hpinv_sym : (-N.toBlocks₂₂).pinv.IsSymm :=
    isHermitian_iff_isSymm.mp (isHermitian_iff_isSymm.mpr hP₂_sym).pinv_isHermitian
  exact (isSymm_toBlocks₁₁ hN).add (isSymm_mul_mul_transpose_real N.toBlocks₁₂ hpinv_sym)

/-- Algebraic Schur completion of `Matrix.quadMatForm N Z` using the Moore–Penrose
pseudoinverse when `N` is symmetric and `ker(N.toBlocks₂₂) ⊆ ker(N.toBlocks₁₂)`:
letting `P₂ := -N.toBlocks₂₂`, `Zc := P₂.pinv * N.toBlocks₁₂ᵀ`, and
`Q := N.toBlocks₁₁ + N.toBlocks₁₂ * P₂.pinv * N.toBlocks₁₂ᵀ`, one has
`quadMatForm N Z = Q - (Z - Zc)ᵀ * P₂ * (Z - Zc)`. -/
theorem quadMatForm_eq_schur_sub_pinv [Fintype n] [Fintype k] [DecidableEq n]
    {N : Matrix (n ⊕ k) (n ⊕ k) ℝ} (hN : N.IsSymm)
    (hker : ∀ y : k → ℝ, N.toBlocks₂₂ *ᵥ y = 0 → N.toBlocks₁₂ *ᵥ y = 0)
    (Z : Matrix k n ℝ) :
    let P₂ := -N.toBlocks₂₂
    let Zc := P₂.pinv * N.toBlocks₁₂ᵀ
    let Q := N.toBlocks₁₁ + N.toBlocks₁₂ * P₂.pinv * N.toBlocks₁₂ᵀ
    quadMatForm N Z = Q - (Z - Zc)ᵀ * P₂ * (Z - Zc) := by
  classical
  intro P₂ Zc Q
  have h21 : N.toBlocks₂₁ = N.toBlocks₁₂ᵀ := toBlocks₂₁_eq_transpose_toBlocks₁₂ hN
  have hN22 : N.toBlocks₂₂ = -P₂ := (neg_neg N.toBlocks₂₂).symm
  have hP₂_sym : P₂.IsSymm := (isSymm_toBlocks₂₂ hN).neg
  have hpinv_sym : P₂.pinv.IsSymm :=
    isHermitian_iff_isSymm.mp (isHermitian_iff_isSymm.mpr hP₂_sym).pinv_isHermitian
  have hZcT : Zcᵀ = N.toBlocks₁₂ * P₂.pinv := by
    rw [transpose_mul, transpose_transpose, hpinv_sym.eq]
  have hright : N.toBlocks₁₂ * P₂.pinv * P₂ = N.toBlocks₁₂ :=
    mul_pinv_mul_toBlocks₁₂_eq_self hker
  have hleft : P₂ * P₂.pinv * N.toBlocks₁₂ᵀ = N.toBlocks₁₂ᵀ := by
    dsimp [P₂]
    have h0 := one_sub_mul_pinv_toBlocks₁₂_transpose_eq_zero hN hker
    rwa [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero, eq_comm] at h0
  have h1 : Zcᵀ * P₂ * Z = N.toBlocks₁₂ * Z := by
    rw [hZcT, hright]
  have h2 : Zᵀ * P₂ * Zc = Zᵀ * N.toBlocks₁₂ᵀ := by
    dsimp [Zc]
    rw [Matrix.mul_assoc Zᵀ P₂ (P₂.pinv * N.toBlocks₁₂ᵀ), ← Matrix.mul_assoc P₂ P₂.pinv,
      hleft]
  have h3 : Zcᵀ * P₂ * Zc = N.toBlocks₁₂ * P₂.pinv * N.toBlocks₁₂ᵀ := by
    dsimp [Zc]
    rw [hZcT, hright, ← Matrix.mul_assoc]
  rw [quadMatForm_eq_add, h21, hN22]
  simp only [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.neg_mul, Matrix.mul_neg]
  rw [h1, h2, h3]
  dsimp [Q]
  abel

/-- Vector quadratic-form Schur completion without invertibility of `-N.toBlocks₂₂`:
`(x ⊕ᵥ y) ⬝ᵥ N *ᵥ (x ⊕ᵥ y) = x ⬝ᵥ Q *ᵥ x - (y - Zc *ᵥ x) ⬝ᵥ P₂ *ᵥ (y - Zc *ᵥ x)`
for symmetric `N` with `ker(N.toBlocks₂₂) ⊆ ker(N.toBlocks₁₂)`. -/
theorem dotProduct_mulVec_eq_schur_sub_pinv [Fintype n] [Fintype k]
    {N : Matrix (n ⊕ k) (n ⊕ k) ℝ} (hN : N.IsSymm)
    (hker : ∀ y : k → ℝ, N.toBlocks₂₂ *ᵥ y = 0 → N.toBlocks₁₂ *ᵥ y = 0)
    (x : n → ℝ) (y : k → ℝ) :
    let P₂ := -N.toBlocks₂₂
    let Zc := P₂.pinv * N.toBlocks₁₂ᵀ
    let Q := N.toBlocks₁₁ + N.toBlocks₁₂ * P₂.pinv * N.toBlocks₁₂ᵀ
    (x ⊕ᵥ y) ⬝ᵥ N *ᵥ (x ⊕ᵥ y) = x ⬝ᵥ Q *ᵥ x - (y - Zc *ᵥ x) ⬝ᵥ P₂ *ᵥ (y - Zc *ᵥ x) := by
  classical
  intro P₂ Zc Q
  have hP₂_sym : P₂.IsSymm := (isSymm_toBlocks₂₂ hN).neg
  have h21 : N.toBlocks₂₁ = N.toBlocks₁₂ᵀ := toBlocks₂₁_eq_transpose_toBlocks₁₂ hN
  have hleft : P₂ * P₂.pinv * N.toBlocks₁₂ᵀ = N.toBlocks₁₂ᵀ := by
    dsimp [P₂]
    have h0 := one_sub_mul_pinv_toBlocks₁₂_transpose_eq_zero hN hker
    rwa [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero, eq_comm] at h0
  have hP₂_Zc : P₂ *ᵥ (Zc *ᵥ x) = N.toBlocks₁₂ᵀ *ᵥ x := by
    dsimp [Zc]
    rw [mulVec_mulVec, ← Matrix.mul_assoc, hleft]
  have hZcT_N₁₂ : (Zc *ᵥ x) ⬝ᵥ P₂ *ᵥ y = x ⬝ᵥ N.toBlocks₁₂ *ᵥ y := by
    rw [hP₂_sym.dotProduct_mulVec_comm, hP₂_Zc, mulVec_transpose, dotProduct_comm,
      ← dotProduct_mulVec]
  have hZc_self : (Zc *ᵥ x) ⬝ᵥ P₂ *ᵥ (Zc *ᵥ x) =
      x ⬝ᵥ (N.toBlocks₁₂ * P₂.pinv * N.toBlocks₁₂ᵀ) *ᵥ x := by
    rw [hP₂_Zc, dotProduct_comm, mulVec_transpose, ← dotProduct_mulVec]
    dsimp [Zc]
    rw [mulVec_mulVec x N.toBlocks₁₂ (P₂.pinv * N.toBlocks₁₂ᵀ), ← Matrix.mul_assoc]
  have hN_exp : (x ⊕ᵥ y) ⬝ᵥ N *ᵥ (x ⊕ᵥ y) =
      x ⬝ᵥ N.toBlocks₁₁ *ᵥ x + 2 * (x ⬝ᵥ N.toBlocks₁₂ *ᵥ y) - y ⬝ᵥ P₂ *ᵥ y := by
    conv_lhs => rw [← fromBlocks_toBlocks N]
    rw [fromBlocks_mulVec, sumElim_dotProduct_sumElim]
    have hcross : y ⬝ᵥ N.toBlocks₂₁ *ᵥ x = x ⬝ᵥ N.toBlocks₁₂ *ᵥ y := by
      rw [h21, mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]
    have hneg22 : N.toBlocks₂₂ *ᵥ y = -(P₂ *ᵥ y) := by
      dsimp [P₂]
      rw [neg_mulVec, neg_neg]
    change x ⬝ᵥ (N.toBlocks₁₁ *ᵥ x + N.toBlocks₁₂ *ᵥ y) +
        y ⬝ᵥ (N.toBlocks₂₁ *ᵥ x + N.toBlocks₂₂ *ᵥ y) = _
    simp only [dotProduct_add, hneg22, dotProduct_neg, hcross]
    ring
  have hu_exp : (y - Zc *ᵥ x) ⬝ᵥ P₂ *ᵥ (y - Zc *ᵥ x) =
      y ⬝ᵥ P₂ *ᵥ y - 2 * (x ⬝ᵥ N.toBlocks₁₂ *ᵥ y) +
        x ⬝ᵥ (N.toBlocks₁₂ * P₂.pinv * N.toBlocks₁₂ᵀ) *ᵥ x := by
    have hsym_uy : y ⬝ᵥ P₂ *ᵥ (Zc *ᵥ x) = (Zc *ᵥ x) ⬝ᵥ P₂ *ᵥ y :=
      hP₂_sym.dotProduct_mulVec_comm
    simp only [mulVec_sub, dotProduct_sub, sub_dotProduct, hsym_uy, hZcT_N₁₂, hZc_self]
    ring
  rw [hN_exp, hu_exp]
  dsimp [Q]
  simp only [add_mulVec, dotProduct_add]
  ring

/-- Evaluation of `Matrix.quadMatForm N` at the pseudoinverse Schur center
`Zc := (-N.toBlocks₂₂).pinv * N.toBlocks₁₂ᵀ`. -/
theorem quadMatForm_schur_center_eq [Fintype n] [Fintype k] [DecidableEq n]
    {N : Matrix (n ⊕ k) (n ⊕ k) ℝ} (hN : N.IsSymm)
    (hker : ∀ y : k → ℝ, N.toBlocks₂₂ *ᵥ y = 0 → N.toBlocks₁₂ *ᵥ y = 0) :
    let P₂ := -N.toBlocks₂₂
    let Zc := P₂.pinv * N.toBlocks₁₂ᵀ
    let Q := N.toBlocks₁₁ + N.toBlocks₁₂ * P₂.pinv * N.toBlocks₁₂ᵀ
    quadMatForm N Zc = Q := by
  intro P₂ Zc Q
  rw [quadMatForm_eq_schur_sub_pinv hN hker Zc, sub_self, transpose_zero, Matrix.zero_mul,
    Matrix.zero_mul, sub_zero]

/-- Loewner upper bound `quadMatForm N Z ≤ Q` for symmetric `N` with `N.toBlocks₂₂ ≤ 0` and
`ker(N.toBlocks₂₂) ⊆ ker(N.toBlocks₁₂)`. -/
theorem quadMatForm_le_schur_pinv [Fintype n] [Fintype k] [DecidableEq n]
    {N : Matrix (n ⊕ k) (n ⊕ k) ℝ} (hN : N.IsSymm) (hN₂₂ : N.toBlocks₂₂ ≤ 0)
    (hker : ∀ y : k → ℝ, N.toBlocks₂₂ *ᵥ y = 0 → N.toBlocks₁₂ *ᵥ y = 0)
    (Z : Matrix k n ℝ) :
    let P₂ := -N.toBlocks₂₂
    let Q := N.toBlocks₁₁ + N.toBlocks₁₂ * P₂.pinv * N.toBlocks₁₂ᵀ
    quadMatForm N Z ≤ Q := by
  intro P₂ Q
  let Zc := P₂.pinv * N.toBlocks₁₂ᵀ
  dsimp only [P₂, Q]
  rw [quadMatForm_eq_schur_sub_pinv hN hker Z, Matrix.le_iff, sub_sub_cancel]
  have hP₂_psd : P₂.PosSemidef := by
    simpa only [Matrix.le_iff, zero_sub] using hN₂₂
  exact hP₂_psd.conjTranspose_mul_mul_same (Z - Zc)

/-- Loewner maximality of the pseudoinverse Schur center: `quadMatForm N Z ≤ quadMatForm N Zc`
whenever `N.IsSymm`, `N.toBlocks₂₂ ≤ 0`, and `ker(N.toBlocks₂₂) ⊆ ker(N.toBlocks₁₂)`. -/
theorem quadMatForm_le_schur_center [Fintype n] [Fintype k] [DecidableEq n]
    {N : Matrix (n ⊕ k) (n ⊕ k) ℝ} (hN : N.IsSymm) (hN₂₂ : N.toBlocks₂₂ ≤ 0)
    (hker : ∀ y : k → ℝ, N.toBlocks₂₂ *ᵥ y = 0 → N.toBlocks₁₂ *ᵥ y = 0)
    (Z : Matrix k n ℝ) :
    quadMatForm N Z ≤ quadMatForm N ((-N.toBlocks₂₂).pinv * N.toBlocks₁₂ᵀ) := by
  rw [quadMatForm_schur_center_eq hN hker]
  exact quadMatForm_le_schur_pinv hN hN₂₂ hker Z

end SchurPinV

/-! ### Vector-to-Matrix Lift and Non-Strict Matrix $\mathcal{S}$-Lemma -/

section NonStrictMatrixSLemma

variable {n k : Type*}

/-- **Vector-to-matrix lift without `-N₂₂` invertibility**: when `N` is symmetric with
`N.toBlocks₂₂ ≤ 0`, `ker(N.toBlocks₂₂) ⊆ ker(N.toBlocks₁₂)`, `Q.PosSemidef`, and `x ≠ 0`, any
vector `(x, y)` satisfying `0 ≤ (x ⊕ᵥ y) ⬝ᵥ N *ᵥ (x ⊕ᵥ y)` lifts to a matrix `Z` with
`Z *ᵥ x = y` and `(quadMatForm N Z).PosSemidef`. -/
theorem exists_quadMatForm_posSemidef_mulVec_eq [Fintype n] [Fintype k] [DecidableEq n]
    {N : Matrix (n ⊕ k) (n ⊕ k) ℝ} (hN : N.IsSymm) (hN₂₂ : N.toBlocks₂₂ ≤ 0)
    (hker : ∀ y : k → ℝ, N.toBlocks₂₂ *ᵥ y = 0 → N.toBlocks₁₂ *ᵥ y = 0)
    (hQ : (N.toBlocks₁₁ + N.toBlocks₁₂ * (-N.toBlocks₂₂).pinv * N.toBlocks₁₂ᵀ).PosSemidef)
    {x : n → ℝ} {y : k → ℝ} (hx : x ≠ 0) (hxy : 0 ≤ (x ⊕ᵥ y) ⬝ᵥ N *ᵥ (x ⊕ᵥ y)) :
    ∃ Z : Matrix k n ℝ, Z *ᵥ x = y ∧ (quadMatForm N Z).PosSemidef := by
  let P₂ := -N.toBlocks₂₂
  let Zc := P₂.pinv * N.toBlocks₁₂ᵀ
  let Q := N.toBlocks₁₁ + N.toBlocks₁₂ * P₂.pinv * N.toBlocks₁₂ᵀ
  let u := y - Zc *ᵥ x
  have hP₂_psd : P₂.PosSemidef := by
    simpa only [Matrix.le_iff, zero_sub] using hN₂₂
  have hquad_decomp := dotProduct_mulVec_eq_schur_sub_pinv hN hker x y
  dsimp only at hquad_decomp
  rw [hquad_decomp] at hxy
  have hu_le : u ⬝ᵥ P₂ *ᵥ u ≤ x ⬝ᵥ Q *ᵥ x := by
    change (y - Zc *ᵥ x) ⬝ᵥ P₂ *ᵥ (y - Zc *ᵥ x) ≤ x ⬝ᵥ Q *ᵥ x
    linarith
  have hQnn : 0 ≤ x ⬝ᵥ Q *ᵥ x := by
    simpa only [star_trivial] using hQ.dotProduct_mulVec_nonneg x
  rcases eq_or_lt_of_le hQnn with hQ0 | hQpos
  · have hu_quad0 : u ⬝ᵥ P₂ *ᵥ u = 0 := by
      have hu_nn : 0 ≤ u ⬝ᵥ P₂ *ᵥ u := by
        simpa only [star_trivial] using hP₂_psd.dotProduct_mulVec_nonneg u
      linarith
    have hP₂u : P₂ *ᵥ u = 0 := by
      rw [← hP₂_psd.dotProduct_mulVec_zero_iff]
      simpa only [star_trivial] using hu_quad0
    let c : ℝ := x ⬝ᵥ x
    have hc_pos : 0 < c := real_dotProduct_self_pos hx
    let Δ : Matrix k n ℝ := c⁻¹ • vecMulVec u x
    refine ⟨Zc + Δ, ?_, ?_⟩
    · ext i
      rw [add_mulVec, Pi.add_apply]
      have hΔx : (Δ *ᵥ x) i = u i := by
        dsimp [Δ]
        rw [smul_mulVec, vecMulVec_mulVec]
        simp [c, hc_pos.ne']
      rw [hΔx]
      dsimp [u]
      ring
    · rw [quadMatForm_eq_schur_sub_pinv hN hker (Zc + Δ), add_sub_cancel_left]
      have hP₂Δ : P₂ * Δ = 0 := by
        ext i j
        dsimp [Δ]
        rw [Matrix.mul_smul, Matrix.smul_apply, Matrix.mul_apply]
        have hsum : ∑ r : k, P₂ i r * vecMulVec u x r j = (P₂ *ᵥ u) i * x j := by
          calc ∑ r : k, P₂ i r * vecMulVec u x r j
              = ∑ r : k, P₂ i r * (u r * x j) := rfl
            _ = (∑ r : k, P₂ i r * u r) * x j := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ ↦ by ring
            _ = (P₂ *ᵥ u) i * x j := rfl
        rw [hsum, hP₂u, Pi.zero_apply, zero_mul, smul_zero]
      rw [Matrix.mul_assoc Δᵀ P₂ Δ, hP₂Δ, Matrix.mul_zero, sub_zero]
      exact hQ
  · let c : ℝ := x ⬝ᵥ Q *ᵥ x
    let Δ : Matrix k n ℝ := c⁻¹ • vecMulVec u (Q *ᵥ x)
    refine ⟨Zc + Δ, ?_, ?_⟩
    · ext i
      rw [add_mulVec, Pi.add_apply]
      have hΔx : (Δ *ᵥ x) i = u i := by
        dsimp [Δ]
        rw [smul_mulVec, vecMulVec_mulVec]
        simp [c, dotProduct_comm (Q *ᵥ x) x, hQpos.ne']
      rw [hΔx]
      dsimp [u]
      ring
    · rw [quadMatForm_eq_schur_sub_pinv hN hker (Zc + Δ), add_sub_cancel_left]
      have hSymm : (Q - Δᵀ * P₂ * Δ).IsSymm :=
        (isHermitian_iff_isSymm.mp hQ.isHermitian).sub
          (isSymm_transpose_mul_mul_real Δ (isHermitian_iff_isSymm.mp hP₂_psd.isHermitian))
      refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr hSymm)
        fun w ↦ ?_
      rw [star_trivial, sub_mulVec, dotProduct_sub, sub_nonneg]
      have hΔw : Δ *ᵥ w = ((w ⬝ᵥ Q *ᵥ x) / c) • u := by
        dsimp [Δ]
        rw [smul_mulVec, vecMulVec_mulVec]
        ext i
        simp only [Pi.smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
          dotProduct_comm (Q *ᵥ x) w, div_eq_mul_inv]
        ring
      have hquad_Δ : w ⬝ᵥ (Δᵀ * P₂ * Δ) *ᵥ w = ((w ⬝ᵥ Q *ᵥ x) / c) ^ 2 * (u ⬝ᵥ P₂ *ᵥ u) := by
        rw [Matrix.mul_assoc Δᵀ P₂ Δ, ← mulVec_mulVec w Δᵀ (P₂ * Δ), ← mulVec_mulVec w P₂ Δ,
          dotProduct_mulVec, vecMul_transpose, hΔw, mulVec_smul, dotProduct_smul, smul_dotProduct,
          smul_eq_mul]
        ring
      rw [hquad_Δ]
      have hcs := cauchySchwarz_posSemidef hQ w x
      calc ((w ⬝ᵥ Q *ᵥ x) / c) ^ 2 * (u ⬝ᵥ P₂ *ᵥ u)
          ≤ ((w ⬝ᵥ Q *ᵥ x) / c) ^ 2 * c := mul_le_mul_of_nonneg_left hu_le (sq_nonneg _)
        _ = (w ⬝ᵥ Q *ᵥ x) ^ 2 / c := by
            rw [div_pow, div_mul_eq_mul_div, sq c, mul_div_mul_right _ _ hQpos.ne']
        _ ≤ ((w ⬝ᵥ Q *ᵥ w) * c) / c := div_le_div_of_nonneg_right hcs hQpos.le
        _ = w ⬝ᵥ Q *ᵥ w := mul_div_cancel_right₀ _ hQpos.ne'

/-- Equivalence between vector strict feasibility `∃ z, 0 < z ⬝ᵥ A *ᵥ z` and existence of a
strictly positive eigenvalue for a real symmetric matrix `A`. -/
theorem exists_pos_dotProduct_mulVec_iff_exists_pos_eigenvalue
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    (∃ z : ι → ℝ, 0 < z ⬝ᵥ A *ᵥ z) ↔
      ∃ i : ι, 0 < (isHermitian_iff_isSymm.mpr hA).eigenvalues i := by
  let hH : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
  refine ⟨fun ⟨z, hz⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
  · by_contra! hle
    have hneg_diag : (diagonal (-hH.eigenvalues)).PosSemidef :=
      posSemidef_diagonal_iff.mpr fun i ↦ neg_nonneg.mpr (hle i)
    have hneg_A : (-A).PosSemidef := by
      have hspec : A = Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) hH.eigenvectorUnitary
          (diagonal hH.eigenvalues) := by
        simpa using hH.spectral_theorem
      have hneg_eq : -A = Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) hH.eigenvectorUnitary
          (diagonal (-hH.eigenvalues)) := by
        conv_lhs => rw [hspec]
        rw [← map_neg]
        congr 1
        ext i j
        by_cases hij : i = j <;> simp [hij]
      rw [hneg_eq, Unitary.conjStarAlgAut_apply]
      exact hneg_diag.mul_mul_conjTranspose_same _
    have hnn := hneg_A.dotProduct_mulVec_nonneg z
    rw [star_trivial, neg_mulVec, dotProduct_neg] at hnn
    linarith
  · refine ⟨⇑(hH.eigenvectorBasis i), ?_⟩
    have heq := hH.eigenvalues_eq i
    simp only [RCLike.re_to_real, star_trivial] at heq
    linarith

private lemma nonempty_of_exists_pos_toBlocks₂₂_nonpos [Fintype n] [Fintype k]
    {N : Matrix (n ⊕ k) (n ⊕ k) ℝ} (hN₂₂ : N.toBlocks₂₂ ≤ 0)
    (hPos : ∃ z₀ : n ⊕ k → ℝ, 0 < z₀ ⬝ᵥ N *ᵥ z₀) : Nonempty n := by
  by_contra hEmpty
  have : IsEmpty n := not_nonempty_iff.mp hEmpty
  obtain ⟨z₀, hz₀⟩ := hPos
  have hx0 : (z₀ ∘ Sum.inl) = 0 := by ext i; exact isEmptyElim i
  have hz_eq : z₀ = (0 : n → ℝ) ⊕ᵥ (z₀ ∘ Sum.inr) := by
    ext (i | j)
    · exact isEmptyElim i
    · rfl
  have hP₂_psd : (-N.toBlocks₂₂).PosSemidef := by
    simpa only [Matrix.le_iff, zero_sub] using hN₂₂
  have hquad : z₀ ⬝ᵥ N *ᵥ z₀ = -((z₀ ∘ Sum.inr) ⬝ᵥ (-N.toBlocks₂₂) *ᵥ (z₀ ∘ Sum.inr)) := by
    conv_lhs => rw [hz_eq, ← fromBlocks_toBlocks N]
    rw [fromBlocks_mulVec, sumElim_dotProduct_sumElim]
    change (0 : n → ℝ) ⬝ᵥ _ + (z₀ ∘ Sum.inr) ⬝ᵥ
        (N.toBlocks₂₁ *ᵥ 0 + N.toBlocks₂₂ *ᵥ (z₀ ∘ Sum.inr)) = _
    simp only [mulVec_zero, zero_add, zero_dotProduct, neg_mulVec, dotProduct_neg, neg_neg]
  have hnn := hP₂_psd.dotProduct_mulVec_nonneg (z₀ ∘ Sum.inr)
  rw [star_trivial] at hnn
  linarith

private lemma vector_nonneg_of_matrix_imp [Fintype n] [Fintype k] [DecidableEq n]
    {M N : Matrix (n ⊕ k) (n ⊕ k) ℝ} (hM : M.IsSymm) (hN : N.IsSymm)
    (hN₂₂ : N.toBlocks₂₂ ≤ 0)
    (hker : ∀ y : k → ℝ, N.toBlocks₂₂ *ᵥ y = 0 → N.toBlocks₁₂ *ᵥ y = 0)
    (hne : ∃ Z₀ : Matrix k n ℝ, (quadMatForm N Z₀).PosSemidef)
    (hPos : ∃ z₀ : n ⊕ k → ℝ, 0 < z₀ ⬝ᵥ N *ᵥ z₀)
    (himp : ∀ Z : Matrix k n ℝ, (quadMatForm N Z).PosSemidef → (quadMatForm M Z).PosSemidef)
    (z : n ⊕ k → ℝ) (hz : 0 ≤ z ⬝ᵥ N *ᵥ z) :
    0 ≤ z ⬝ᵥ M *ᵥ z := by
  classical
  have : Nonempty n := nonempty_of_exists_pos_toBlocks₂₂_nonpos hN₂₂ hPos
  let P₂ := -N.toBlocks₂₂
  let Zc := P₂.pinv * N.toBlocks₁₂ᵀ
  let Q := N.toBlocks₁₁ + N.toBlocks₁₂ * P₂.pinv * N.toBlocks₁₂ᵀ
  have hP₂_psd : P₂.PosSemidef := by
    simpa only [Matrix.le_iff, zero_sub] using hN₂₂
  have hQ_psd : Q.PosSemidef := by
    obtain ⟨Z₀, hZ₀⟩ := hne
    have hle : quadMatForm N Z₀ ≤ Q := quadMatForm_le_schur_pinv hN hN₂₂ hker Z₀
    have h0le : (0 : Matrix n n ℝ) ≤ Q :=
      le_trans (Matrix.nonneg_iff_posSemidef.mpr hZ₀) hle
    exact Matrix.nonneg_iff_posSemidef.mp h0le
  let x : n → ℝ := z ∘ Sum.inl
  let y : k → ℝ := z ∘ Sum.inr
  have hz_eq : z = x ⊕ᵥ y := by ext (i | j) <;> rfl
  rw [hz_eq] at hz ⊢
  by_cases hx : x = 0
  · rw [hx] at hz ⊢
    have h0 : (0 ⊕ᵥ y) ⬝ᵥ N *ᵥ (0 ⊕ᵥ y) = -(y ⬝ᵥ P₂ *ᵥ y) := by
      conv_lhs => rw [← fromBlocks_toBlocks N]
      rw [fromBlocks_mulVec, sumElim_dotProduct_sumElim]
      change 0 ⬝ᵥ _ + y ⬝ᵥ (N.toBlocks₂₁ *ᵥ 0 + N.toBlocks₂₂ *ᵥ y) = _
      simp only [mulVec_zero, zero_add, zero_dotProduct, neg_mulVec, dotProduct_neg, neg_neg, P₂]
    have hyP₂_0 : y ⬝ᵥ P₂ *ᵥ y = 0 := by
      have hnn := hP₂_psd.dotProduct_mulVec_nonneg y
      rw [star_trivial] at hnn
      linarith
    have hP₂y : P₂ *ᵥ y = 0 := by
      rw [← hP₂_psd.dotProduct_mulVec_zero_iff]
      simpa only [star_trivial] using hyP₂_0
    have hN₂₂_y : N.toBlocks₂₂ *ᵥ y = 0 := by
      have hneg : -(N.toBlocks₂₂ *ᵥ y) = 0 := by simpa [P₂, neg_mulVec] using hP₂y
      exact neg_eq_zero.mp hneg
    have hN₁₂_y : N.toBlocks₁₂ *ᵥ y = 0 := hker y hN₂₂_y
    let i₀ : n := Classical.arbitrary n
    let x₀ : n → ℝ := Pi.single i₀ 1
    have hx₀_dot : x₀ ⬝ᵥ x₀ = 1 := by simp [x₀]
    let E : Matrix k n ℝ := vecMulVec y x₀
    have hE_mul : E *ᵥ x₀ = y := by
      dsimp [E]
      rw [vecMulVec_mulVec]
      simp [hx₀_dot]
    have hN₁₂_E : N.toBlocks₁₂ * E = 0 := by
      ext i j
      dsimp [E]
      rw [Matrix.mul_apply]
      calc ∑ r : k, N.toBlocks₁₂ i r * (y r * x₀ j)
          = (∑ r : k, N.toBlocks₁₂ i r * y r) * x₀ j := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ ↦ by ring
        _ = (N.toBlocks₁₂ *ᵥ y) i * x₀ j := rfl
        _ = 0 := by rw [hN₁₂_y, Pi.zero_apply, zero_mul]
    have hN₂₂_E : N.toBlocks₂₂ * E = 0 := by
      ext i j
      dsimp [E]
      rw [Matrix.mul_apply]
      calc ∑ r : k, N.toBlocks₂₂ i r * (y r * x₀ j)
          = (∑ r : k, N.toBlocks₂₂ i r * y r) * x₀ j := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ ↦ by ring
        _ = (N.toBlocks₂₂ *ᵥ y) i * x₀ j := rfl
        _ = 0 := by rw [hN₂₂_y, Pi.zero_apply, zero_mul]
    have hN_const : ∀ t : ℝ, quadMatForm N (Zc + t • E) = quadMatForm N Zc := fun t ↦ by
      have h21 := toBlocks₂₁_eq_transpose_toBlocks₁₂ hN
      have hET_21 : Eᵀ * N.toBlocks₂₁ = 0 := by
        rw [← transpose_transpose N.toBlocks₂₁, ← transpose_mul, h21, transpose_transpose,
          hN₁₂_E, transpose_zero]
      have hET_22 : Eᵀ * N.toBlocks₂₂ = 0 := by
        rw [← (isSymm_toBlocks₂₂ hN).eq, ← transpose_mul, hN₂₂_E, transpose_zero]
      have hZ_E : Zcᵀ * N.toBlocks₂₂ * E = 0 := by
        rw [Matrix.mul_assoc, hN₂₂_E, Matrix.mul_zero]
      have hE_Z : Eᵀ * N.toBlocks₂₂ * Zc = 0 := by rw [hET_22, Matrix.zero_mul]
      have hE_E : Eᵀ * N.toBlocks₂₂ * E = 0 := by rw [hET_22, Matrix.zero_mul]
      rw [quadMatForm_eq_add, quadMatForm_eq_add]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.transpose_add, Matrix.transpose_smul,
        Matrix.mul_smul, Matrix.smul_mul, hN₁₂_E, hET_21, hZ_E, hE_Z, hE_E, smul_zero, add_zero]
    have hNZc : (quadMatForm N Zc).PosSemidef := by
      rw [quadMatForm_schur_center_eq hN hker]
      exact hQ_psd
    have hM_nn : ∀ t : ℝ, 0 ≤ x₀ ⬝ᵥ quadMatForm M (Zc + t • E) *ᵥ x₀ := fun t ↦ by
      have hMt := himp (Zc + t • E) (by rw [hN_const t]; exact hNZc)
      simpa only [star_trivial] using hMt.dotProduct_mulVec_nonneg x₀
    have hM_quad : ∀ t : ℝ,
        x₀ ⬝ᵥ quadMatForm M (Zc + t • E) *ᵥ x₀ =
          (y ⬝ᵥ M.toBlocks₂₂ *ᵥ y) * t ^ 2 +
            2 * (y ⬝ᵥ (M.toBlocks₂₁ *ᵥ x₀ + M.toBlocks₂₂ *ᵥ (Zc *ᵥ x₀))) * t +
            x₀ ⬝ᵥ quadMatForm M Zc *ᵥ x₀ := fun t ↦ by
      rw [dotProduct_quadMatForm_mulVec, add_mulVec, smul_mulVec, hE_mul]
      have hsum : x₀ ⊕ᵥ (Zc *ᵥ x₀ + t • y) =
          (x₀ ⊕ᵥ (Zc *ᵥ x₀)) + t • ((0 : n → ℝ) ⊕ᵥ y) := by
        ext (i | j) <;> simp
      rw [hsum, mulVec_add, mulVec_smul]
      simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
        ← dotProduct_quadMatForm_mulVec]
      have hsym_m : ((0 : n → ℝ) ⊕ᵥ y) ⬝ᵥ M *ᵥ (x₀ ⊕ᵥ (Zc *ᵥ x₀)) =
          (x₀ ⊕ᵥ (Zc *ᵥ x₀)) ⬝ᵥ M *ᵥ ((0 : n → ℝ) ⊕ᵥ y) :=
        hM.dotProduct_mulVec_comm
      have hq2 : ((0 : n → ℝ) ⊕ᵥ y) ⬝ᵥ M *ᵥ ((0 : n → ℝ) ⊕ᵥ y) =
          y ⬝ᵥ M.toBlocks₂₂ *ᵥ y := by
        rw [← fromBlocks_toBlocks M, fromBlocks_mulVec, sumElim_dotProduct_sumElim]
        simp [toBlocks₂₂]
      have hq1 : ((0 : n → ℝ) ⊕ᵥ y) ⬝ᵥ M *ᵥ (x₀ ⊕ᵥ (Zc *ᵥ x₀)) =
          y ⬝ᵥ (M.toBlocks₂₁ *ᵥ x₀ + M.toBlocks₂₂ *ᵥ (Zc *ᵥ x₀)) := by
        rw [← fromBlocks_toBlocks M, fromBlocks_mulVec, sumElim_dotProduct_sumElim]
        simp [toBlocks₂₁, toBlocks₂₂]
      rw [← hsym_m, hq2, hq1, dotProduct_add]
      ring
    have hM_top : 0 ≤ y ⬝ᵥ M.toBlocks₂₂ *ᵥ y := by
      by_contra! ha_neg
      let a := y ⬝ᵥ M.toBlocks₂₂ *ᵥ y
      let b := y ⬝ᵥ (M.toBlocks₂₁ *ᵥ x₀ + M.toBlocks₂₂ *ᵥ (Zc *ᵥ x₀))
      let c := x₀ ⬝ᵥ quadMatForm M Zc *ᵥ x₀
      let t : ℝ := max 1 ((2 * |b| + |c| + 1) / (-a))
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hdiv : (2 * |b| + |c| + 1) / (-a) ≤ t := le_max_right _ _
      have hta : 2 * |b| + |c| + 1 ≤ (-a) * t := by
        have := (div_le_iff₀ (neg_pos.mpr ha_neg)).mp hdiv
        linarith
      have hpoly := hM_nn t
      rw [hM_quad t] at hpoly
      have h1 : |c| + 1 ≤ (-a) * t - 2 * |b| := by linarith
      have h2 : t * (|c| + 1) ≤ t * ((-a) * t - 2 * |b|) :=
        mul_le_mul_of_nonneg_left h1 ht_pos.le
      have h3 : 1 ≤ t * (|c| + 1) - |c| := by
        have ht1 : 1 ≤ t := le_max_left _ _
        nlinarith [abs_nonneg c]
      have hbt : b * t ≤ |b| * t := mul_le_mul_of_nonneg_right (le_abs_self b) ht_pos.le
      have hct : c ≤ |c| := le_abs_self c
      nlinarith
    have hM0y : (0 ⊕ᵥ y) ⬝ᵥ M *ᵥ (0 ⊕ᵥ y) = y ⬝ᵥ M.toBlocks₂₂ *ᵥ y := by
      rw [← fromBlocks_toBlocks M, fromBlocks_mulVec, sumElim_dotProduct_sumElim]
      simp [toBlocks₂₂]
    rwa [hM0y]
  · obtain ⟨Z, hZc, hNZ⟩ := exists_quadMatForm_posSemidef_mulVec_eq hN hN₂₂ hker hQ_psd hx hz
    rw [← hZc, ← dotProduct_quadMatForm_mulVec]
    simpa only [star_trivial] using (himp Z hNZ).dotProduct_mulVec_nonneg x

private lemma posSemidef_quadMatForm_of_nonStrict_lmi [Fintype n] [Fintype k] [DecidableEq n]
    {M N : Matrix (n ⊕ k) (n ⊕ k) ℝ} (hM : M.IsSymm) {α : ℝ} (hα : 0 ≤ α)
    (hLMI : (M - α • N).PosSemidef) {Z : Matrix k n ℝ} (hNZ : (quadMatForm N Z).PosSemidef) :
    (quadMatForm M Z).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr (hM.quadMatForm Z))
    fun x ↦ ?_
  have hLMI_nn := hLMI.dotProduct_mulVec_nonneg (x ⊕ᵥ (Z *ᵥ x))
  have hN_nn : 0 ≤ x ⬝ᵥ quadMatForm N Z *ᵥ x := by
    simpa only [star_trivial] using hNZ.dotProduct_mulVec_nonneg x
  have hexp : (x ⊕ᵥ (Z *ᵥ x)) ⬝ᵥ (M - α • N) *ᵥ (x ⊕ᵥ (Z *ᵥ x)) =
      x ⬝ᵥ quadMatForm M Z *ᵥ x - α * (x ⬝ᵥ quadMatForm N Z *ᵥ x) := by
    simp only [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      ← dotProduct_quadMatForm_mulVec]
  rw [star_trivial, hexp] at hLMI_nn
  rw [star_trivial]
  nlinarith

/-- **Non-Strict Matrix $\mathcal{S}$-Lemma** (van Waarde–Camlibel–Eising–Trentelman 2023,
Theorem 4.7): for real symmetric matrices `M, N : Matrix (n ⊕ k) (n ⊕ k) ℝ` with
`N.toBlocks₂₂ ≤ 0`, `ker(N.toBlocks₂₂) ⊆ ker(N.toBlocks₁₂)`, nonemptiness
`∃ Z₀, (quadMatForm N Z₀).PosSemidef`, and vector strict feasibility
`∃ z₀, 0 < z₀ ⬝ᵥ N *ᵥ z₀`, the non-strict quadratic matrix implication
`∀ Z, (quadMatForm N Z).PosSemidef → (quadMatForm M Z).PosSemidef` holds if and only if
there exists `α ≥ 0` such that `(M - α • N).PosSemidef`. -/
theorem sLemma_matrix_nonStrict_iff [Fintype n] [Fintype k] [DecidableEq n]
    {M N : Matrix (n ⊕ k) (n ⊕ k) ℝ} (hM : M.IsSymm) (hN : N.IsSymm)
    (hN₂₂ : N.toBlocks₂₂ ≤ 0)
    (hker : ∀ y : k → ℝ, N.toBlocks₂₂ *ᵥ y = 0 → N.toBlocks₁₂ *ᵥ y = 0)
    (hne : ∃ Z₀ : Matrix k n ℝ, (quadMatForm N Z₀).PosSemidef)
    (hPos : ∃ z₀ : n ⊕ k → ℝ, 0 < z₀ ⬝ᵥ N *ᵥ z₀) :
    (∀ Z : Matrix k n ℝ, (quadMatForm N Z).PosSemidef → (quadMatForm M Z).PosSemidef) ↔
      ∃ α : ℝ, 0 ≤ α ∧ (M - α • N).PosSemidef := by
  refine ⟨fun himp ↦ ?_, fun ⟨α, hα, hLMI⟩ Z hNZ ↦
    posSemidef_quadMatForm_of_nonStrict_lmi hM hα hLMI hNZ⟩
  have hvec : ∀ z : n ⊕ k → ℝ, z ⬝ᵥ (-N) *ᵥ z ≤ 0 → z ⬝ᵥ (-M) *ᵥ z ≤ 0 := fun z hz ↦ by
    have hzN : 0 ≤ z ⬝ᵥ N *ᵥ z := by
      simpa only [neg_mulVec, dotProduct_neg, neg_nonpos] using hz
    have hzM := vector_nonneg_of_matrix_imp hM hN hN₂₂ hker hne hPos himp z hzN
    simpa only [neg_mulVec, dotProduct_neg, neg_nonpos] using hzM
  have hSlater : ∃ z₀ : n ⊕ k → ℝ, z₀ ⬝ᵥ (-N) *ᵥ z₀ < 0 := by
    obtain ⟨z₀, hz₀⟩ := hPos
    exact ⟨z₀, by simpa only [neg_mulVec, dotProduct_neg, neg_lt_zero] using hz₀⟩
  obtain ⟨α, hα, hLMI⟩ := (sLemma_homog_iff hM.neg hN.neg hSlater).mp hvec
  refine ⟨α, hα, ?_⟩
  rw [Matrix.le_iff, zero_sub] at hLMI
  have heq : -(-M - α • (-N)) = M - α • N := by
    simp only [smul_neg, neg_add_rev, neg_neg, sub_eq_add_neg, add_comm]
  rwa [← heq]

/-- Eigenvalue-condition formulation of `Matrix.sLemma_matrix_nonStrict_iff`: replaces vector
strict feasibility `∃ z₀, 0 < z₀ ⬝ᵥ N *ᵥ z₀` with existence of a positive eigenvalue of `N`. -/
theorem sLemma_matrix_nonStrict_of_eigenvalue_iff [Fintype n] [Fintype k]
    [DecidableEq n] [DecidableEq k]
    {M N : Matrix (n ⊕ k) (n ⊕ k) ℝ} (hM : M.IsSymm) (hN : N.IsSymm)
    (hN₂₂ : N.toBlocks₂₂ ≤ 0)
    (hker : ∀ y : k → ℝ, N.toBlocks₂₂ *ᵥ y = 0 → N.toBlocks₁₂ *ᵥ y = 0)
    (hne : ∃ Z₀ : Matrix k n ℝ, (quadMatForm N Z₀).PosSemidef)
    (hEig : ∃ i : n ⊕ k, 0 < (isHermitian_iff_isSymm.mpr hN).eigenvalues i) :
    (∀ Z : Matrix k n ℝ, (quadMatForm N Z).PosSemidef → (quadMatForm M Z).PosSemidef) ↔
      ∃ α : ℝ, 0 ≤ α ∧ (M - α • N).PosSemidef :=
  sLemma_matrix_nonStrict_iff hM hN hN₂₂ hker hne
    ((exists_pos_dotProduct_mulVec_iff_exists_pos_eigenvalue hN).mpr hEig)

private lemma toBlocks₂₂_upperTri_factor_eq {p T : Type*} [Fintype p] [Fintype T]
    (Φ : Matrix (p ⊕ T) (p ⊕ T) ℝ) (H₁₁ : Matrix n p ℝ) (H₁₂ : Matrix n T ℝ)
    (H₂₂ : Matrix k T ℝ) :
    (fromBlocks H₁₁ H₁₂ 0 H₂₂ * Φ * (fromBlocks H₁₁ H₁₂ 0 H₂₂)ᵀ).toBlocks₂₂ =
      H₂₂ * Φ.toBlocks₂₂ * H₂₂ᵀ := by
  conv_lhs => arg 1; arg 1; arg 2; rw [← fromBlocks_toBlocks Φ]
  rw [fromBlocks_transpose, transpose_zero, fromBlocks_multiply, fromBlocks_multiply]
  ext i j
  simp [toBlocks₂₂, Matrix.mul_assoc]

private lemma toBlocks₁₂_upperTri_factor_eq {p T : Type*} [Fintype p] [Fintype T]
    (Φ : Matrix (p ⊕ T) (p ⊕ T) ℝ) (H₁₁ : Matrix n p ℝ) (H₁₂ : Matrix n T ℝ)
    (H₂₂ : Matrix k T ℝ) :
    (fromBlocks H₁₁ H₁₂ 0 H₂₂ * Φ * (fromBlocks H₁₁ H₁₂ 0 H₂₂)ᵀ).toBlocks₁₂ =
      (H₁₁ * Φ.toBlocks₁₂ + H₁₂ * Φ.toBlocks₂₂) * H₂₂ᵀ := by
  conv_lhs => arg 1; arg 1; arg 2; rw [← fromBlocks_toBlocks Φ]
  rw [fromBlocks_transpose, transpose_zero, fromBlocks_multiply, fromBlocks_multiply]
  ext i j
  simp [toBlocks₁₂, Matrix.mul_assoc, Matrix.add_mul]

/-- Automatic `N.toBlocks₂₂ ≤ 0` for block-upper-triangular congruence factorizations
`N = H * Φ * Hᵀ` with `H = fromBlocks H₁₁ H₁₂ 0 H₂₂` and `(-Φ.toBlocks₂₂).PosDef`. -/
theorem toBlocks₂₂_nonpos_of_upperTri_factor {p T : Type*} [Fintype p] [Fintype T]
    {Φ : Matrix (p ⊕ T) (p ⊕ T) ℝ} (hΦ₂₂ : (-Φ.toBlocks₂₂).PosDef)
    (H₁₁ : Matrix n p ℝ) (H₁₂ : Matrix n T ℝ) (H₂₂ : Matrix k T ℝ) :
    (fromBlocks H₁₁ H₁₂ 0 H₂₂ * Φ * (fromBlocks H₁₁ H₁₂ 0 H₂₂)ᵀ).toBlocks₂₂ ≤ 0 := by
  rw [toBlocks₂₂_upperTri_factor_eq, Matrix.le_iff, zero_sub]
  have hneg : -(H₂₂ * Φ.toBlocks₂₂ * H₂₂ᵀ) = H₂₂ * (-Φ.toBlocks₂₂) * H₂₂ᴴ := by
    simp [conjTranspose_eq_transpose_of_trivial]
  rw [hneg]
  exact hΦ₂₂.posSemidef.mul_mul_conjTranspose_same H₂₂

/-- Automatic kernel inclusion `ker(N.toBlocks₂₂) ⊆ ker(N.toBlocks₁₂)` for
block-upper-triangular congruence factorizations `N = H * Φ * Hᵀ` with
`H = fromBlocks H₁₁ H₁₂ 0 H₂₂` and `(-Φ.toBlocks₂₂).PosDef`. -/
theorem ker_toBlocks₂₂_le_ker_toBlocks₁₂_of_upperTri_factor {p T : Type*}
    [Fintype k] [Fintype p] [Fintype T]
    {Φ : Matrix (p ⊕ T) (p ⊕ T) ℝ} (hΦ₂₂ : (-Φ.toBlocks₂₂).PosDef)
    (H₁₁ : Matrix n p ℝ) (H₁₂ : Matrix n T ℝ) (H₂₂ : Matrix k T ℝ) :
    ∀ y : k → ℝ,
      (fromBlocks H₁₁ H₁₂ 0 H₂₂ * Φ * (fromBlocks H₁₁ H₁₂ 0 H₂₂)ᵀ).toBlocks₂₂ *ᵥ y = 0 →
      (fromBlocks H₁₁ H₁₂ 0 H₂₂ * Φ * (fromBlocks H₁₁ H₁₂ 0 H₂₂)ᵀ).toBlocks₁₂ *ᵥ y = 0 := by
  intro y hy
  rw [toBlocks₂₂_upperTri_factor_eq] at hy
  have hquad : (H₂₂ᵀ *ᵥ y) ⬝ᵥ (-Φ.toBlocks₂₂) *ᵥ (H₂₂ᵀ *ᵥ y) = 0 := by
    have hmul : (H₂₂ᵀ *ᵥ y) ⬝ᵥ (-Φ.toBlocks₂₂) *ᵥ (H₂₂ᵀ *ᵥ y) =
        -(y ⬝ᵥ (H₂₂ * Φ.toBlocks₂₂ * H₂₂ᵀ) *ᵥ y) := by
      rw [neg_mulVec, dotProduct_neg, Matrix.mul_assoc H₂₂ Φ.toBlocks₂₂ H₂₂ᵀ,
        ← mulVec_mulVec y H₂₂ (Φ.toBlocks₂₂ * H₂₂ᵀ), ← mulVec_mulVec y Φ.toBlocks₂₂ H₂₂ᵀ,
        dotProduct_mulVec y H₂₂ _, ← mulVec_transpose H₂₂ y]
    rw [hmul, hy, dotProduct_zero, neg_zero]
  have hHy : H₂₂ᵀ *ᵥ y = 0 := by
    by_contra hne_H
    have hpos := hΦ₂₂.dotProduct_mulVec_pos hne_H
    rw [star_trivial] at hpos
    linarith
  rw [toBlocks₁₂_upperTri_factor_eq, ← mulVec_mulVec y _ H₂₂ᵀ, hHy, mulVec_zero]

/-- Factorized specialization of `Matrix.sLemma_matrix_nonStrict_iff`: when `N = H * Φ * Hᵀ`
with `H = fromBlocks H₁₁ H₁₂ 0 H₂₂` and symmetric `Φ` satisfying `(-Φ.toBlocks₂₂).PosDef`, both
`N.toBlocks₂₂ ≤ 0` and `ker(N.toBlocks₂₂) ⊆ ker(N.toBlocks₁₂)` hold automatically. -/
theorem sLemma_matrix_nonStrict_of_upperTri_factor_iff {p T : Type*}
    [Fintype n] [Fintype k] [DecidableEq n] [Fintype p] [Fintype T]
    {M : Matrix (n ⊕ k) (n ⊕ k) ℝ} (hM : M.IsSymm)
    {Φ : Matrix (p ⊕ T) (p ⊕ T) ℝ} (hΦ : Φ.IsSymm) (hΦ₂₂ : (-Φ.toBlocks₂₂).PosDef)
    (H₁₁ : Matrix n p ℝ) (H₁₂ : Matrix n T ℝ) (H₂₂ : Matrix k T ℝ)
    (hne : ∃ Z₀ : Matrix k n ℝ,
      (quadMatForm (fromBlocks H₁₁ H₁₂ 0 H₂₂ * Φ * (fromBlocks H₁₁ H₁₂ 0 H₂₂)ᵀ) Z₀).PosSemidef)
    (hPos : ∃ z₀ : n ⊕ k → ℝ,
      0 < z₀ ⬝ᵥ (fromBlocks H₁₁ H₁₂ 0 H₂₂ * Φ * (fromBlocks H₁₁ H₁₂ 0 H₂₂)ᵀ) *ᵥ z₀) :
    let H : Matrix (n ⊕ k) (p ⊕ T) ℝ := fromBlocks H₁₁ H₁₂ 0 H₂₂
    let N : Matrix (n ⊕ k) (n ⊕ k) ℝ := H * Φ * Hᵀ
    (∀ Z : Matrix k n ℝ, (quadMatForm N Z).PosSemidef → (quadMatForm M Z).PosSemidef) ↔
      ∃ α : ℝ, 0 ≤ α ∧ (M - α • N).PosSemidef := by
  intro H N
  have hN_sym : N.IsSymm := isSymm_mul_mul_transpose_real H hΦ
  exact sLemma_matrix_nonStrict_iff hM hN_sym
    (toBlocks₂₂_nonpos_of_upperTri_factor hΦ₂₂ H₁₁ H₁₂ H₂₂)
    (ker_toBlocks₂₂_le_ker_toBlocks₁₂_of_upperTri_factor hΦ₂₂ H₁₁ H₁₂ H₂₂)
    hne hPos

end NonStrictMatrixSLemma

/-! ### Column Projection of Quadratic Matrix Inequalities -/

section ColumnProjection

variable {n k : Type*}

/-- Compression of a block matrix `N : Matrix (n ⊕ k) (n ⊕ k) ℝ` along a column vector
`c : n → ℝ` to a `(Unit ⊕ k) × (Unit ⊕ k)` block matrix
`blockdiag(c, I_k)ᵀ * N * blockdiag(c, I_k)`. -/
def quadMatSlice [Fintype n] [Fintype k] [DecidableEq k]
    (N : Matrix (n ⊕ k) (n ⊕ k) ℝ) (c : n → ℝ) :
    Matrix (Unit ⊕ k) (Unit ⊕ k) ℝ :=
  (fromBlocks (replicateCol Unit c) 0 0 (1 : Matrix k k ℝ))ᵀ * N *
    fromBlocks (replicateCol Unit c) 0 0 (1 : Matrix k k ℝ)

/-- Definitional expansion of `Matrix.quadMatSlice`. -/
theorem quadMatSlice_def [Fintype n] [Fintype k] [DecidableEq k]
    (N : Matrix (n ⊕ k) (n ⊕ k) ℝ) (c : n → ℝ) :
    quadMatSlice N c =
      (fromBlocks (replicateCol Unit c) 0 0 (1 : Matrix k k ℝ))ᵀ * N *
        fromBlocks (replicateCol Unit c) 0 0 (1 : Matrix k k ℝ) := by
  rfl

private lemma quadMatSlice_eq_fromBlocks [Fintype n] [Fintype k] [DecidableEq k]
    (N : Matrix (n ⊕ k) (n ⊕ k) ℝ) (c : n → ℝ) :
    quadMatSlice N c = fromBlocks
      (Matrix.of fun _ _ : Unit ↦ c ⬝ᵥ N.toBlocks₁₁ *ᵥ c)
      (replicateRow Unit (c ᵥ* N.toBlocks₁₂))
      (replicateCol Unit (N.toBlocks₂₁ *ᵥ c))
      N.toBlocks₂₂ := by
  rw [quadMatSlice_def]
  conv_lhs => arg 1; arg 2; rw [← fromBlocks_toBlocks N]
  rw [fromBlocks_transpose]
  simp only [transpose_zero, transpose_one, transpose_replicateCol, fromBlocks_multiply,
    Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, Matrix.one_mul, Matrix.mul_one]
  rw [Matrix.mul_assoc, ← replicateCol_mulVec, replicateRow_mul_replicateCol,
    ← replicateRow_vecMul, ← replicateCol_mulVec]

/-- Top-left `(1, 1)` block of `Matrix.quadMatSlice N c`. -/
@[simp]
theorem quadMatSlice_toBlocks₁₁ [Fintype n] [Fintype k] [DecidableEq k]
    (N : Matrix (n ⊕ k) (n ⊕ k) ℝ) (c : n → ℝ) :
    (quadMatSlice N c).toBlocks₁₁ = Matrix.of fun _ _ : Unit ↦ c ⬝ᵥ N.toBlocks₁₁ *ᵥ c := by
  rw [quadMatSlice_eq_fromBlocks, toBlocks_fromBlocks₁₁]

/-- Top-right `(1, 2)` block of `Matrix.quadMatSlice N c`. -/
@[simp]
theorem quadMatSlice_toBlocks₁₂ [Fintype n] [Fintype k] [DecidableEq k]
    (N : Matrix (n ⊕ k) (n ⊕ k) ℝ) (c : n → ℝ) :
    (quadMatSlice N c).toBlocks₁₂ = replicateRow Unit (c ᵥ* N.toBlocks₁₂) := by
  rw [quadMatSlice_eq_fromBlocks, toBlocks_fromBlocks₁₂]

/-- Bottom-left `(2, 1)` block of `Matrix.quadMatSlice N c`. -/
@[simp]
theorem quadMatSlice_toBlocks₂₁ [Fintype n] [Fintype k] [DecidableEq k]
    (N : Matrix (n ⊕ k) (n ⊕ k) ℝ) (c : n → ℝ) :
    (quadMatSlice N c).toBlocks₂₁ = replicateCol Unit (N.toBlocks₂₁ *ᵥ c) := by
  rw [quadMatSlice_eq_fromBlocks, toBlocks_fromBlocks₂₁]

/-- Bottom-right `(2, 2)` block of `Matrix.quadMatSlice N c`. -/
@[simp]
theorem quadMatSlice_toBlocks₂₂ [Fintype n] [Fintype k] [DecidableEq k]
    (N : Matrix (n ⊕ k) (n ⊕ k) ℝ) (c : n → ℝ) :
    (quadMatSlice N c).toBlocks₂₂ = N.toBlocks₂₂ := by
  rw [quadMatSlice_eq_fromBlocks, toBlocks_fromBlocks₂₂]

/-- Symmetry of `Matrix.quadMatSlice N c` whenever `N` is symmetric. -/
theorem IsSymm.quadMatSlice [Fintype n] [Fintype k] [DecidableEq k]
    {N : Matrix (n ⊕ k) (n ⊕ k) ℝ} (hN : N.IsSymm) (c : n → ℝ) :
    (quadMatSlice N c).IsSymm := by
  rw [quadMatSlice_def]
  exact isSymm_transpose_mul_mul_real _ hN

/-- Nonpositivity of the `(2, 2)` block is inherited by `Matrix.quadMatSlice N c`. -/
theorem quadMatSlice_toBlocks₂₂_nonpos [Fintype n] [Fintype k] [DecidableEq k]
    {N : Matrix (n ⊕ k) (n ⊕ k) ℝ} (hN₂₂ : N.toBlocks₂₂ ≤ 0) (c : n → ℝ) :
    (quadMatSlice N c).toBlocks₂₂ ≤ 0 := by
  simpa only [quadMatSlice_toBlocks₂₂] using hN₂₂

/-- Kernel inclusion `ker(N.toBlocks₂₂) ⊆ ker(N.toBlocks₁₂)` is inherited by
`Matrix.quadMatSlice N c`. -/
theorem quadMatSlice_ker_subset [Fintype n] [Fintype k] [DecidableEq k]
    {N : Matrix (n ⊕ k) (n ⊕ k) ℝ}
    (hker : ∀ y : k → ℝ, N.toBlocks₂₂ *ᵥ y = 0 → N.toBlocks₁₂ *ᵥ y = 0)
    (c : n → ℝ) :
    ∀ y : k → ℝ, (quadMatSlice N c).toBlocks₂₂ *ᵥ y = 0 →
      (quadMatSlice N c).toBlocks₁₂ *ᵥ y = 0 := by
  intro y hy
  rw [quadMatSlice_toBlocks₂₂] at hy
  rw [quadMatSlice_toBlocks₁₂]
  ext u
  rw [replicateRow_mulVec_eq_const, Function.const_apply, ← dotProduct_mulVec, hker y hy,
    dotProduct_zero, Pi.zero_apply]

/-- The pseudoinverse Schur center of `quadMatSlice N c` equals `replicateCol Unit (Zc *ᵥ c)`. -/
theorem quadMatSlice_schur_center [Fintype n] [Fintype k] [DecidableEq k]
    (N : Matrix (n ⊕ k) (n ⊕ k) ℝ) (c : n → ℝ) :
    (-(quadMatSlice N c).toBlocks₂₂).pinv * (quadMatSlice N c).toBlocks₁₂ᵀ =
      replicateCol Unit (((-N.toBlocks₂₂).pinv * N.toBlocks₁₂ᵀ) *ᵥ c) := by
  rw [quadMatSlice_toBlocks₂₂, quadMatSlice_toBlocks₁₂, transpose_replicateRow,
    ← mulVec_transpose, replicateCol_mulVec, ← Matrix.mul_assoc]
  rfl

/-- The pseudoinverse Schur complement of `quadMatSlice N c` equals the `1 × 1` matrix with entry
`c ⬝ᵥ Q *ᵥ c`. -/
theorem quadMatSlice_schur_value [Fintype n] [Fintype k] [DecidableEq k]
    (N : Matrix (n ⊕ k) (n ⊕ k) ℝ) (c : n → ℝ) :
    (quadMatSlice N c).toBlocks₁₁ + (quadMatSlice N c).toBlocks₁₂ *
        (-(quadMatSlice N c).toBlocks₂₂).pinv * (quadMatSlice N c).toBlocks₁₂ᵀ =
      Matrix.of fun _ _ : Unit ↦
        c ⬝ᵥ (N.toBlocks₁₁ + N.toBlocks₁₂ * (-N.toBlocks₂₂).pinv * N.toBlocks₁₂ᵀ) *ᵥ c := by
  rw [quadMatSlice_toBlocks₁₁, quadMatSlice_toBlocks₂₂, quadMatSlice_toBlocks₁₂,
    transpose_replicateRow]
  ext u v
  simp only [Matrix.add_apply, Matrix.of_apply, add_mulVec, dotProduct_add]
  congr 1
  rw [Matrix.mul_assoc, ← replicateCol_mulVec, replicateRow_mul_replicateCol_apply,
    ← dotProduct_mulVec, ← mulVec_transpose N.toBlocks₁₂ c, mulVec_mulVec, mulVec_mulVec]

/-- For `n = Unit`, positive semidefiniteness of `quadMatForm N Z` reduces to nonnegativity of
its single entry `quadMatForm N Z () ()`. -/
theorem quadMatForm_unit_posSemidef_iff [Fintype k]
    (N : Matrix (Unit ⊕ k) (Unit ⊕ k) ℝ) (Z : Matrix k Unit ℝ) :
    (quadMatForm N Z).PosSemidef ↔ 0 ≤ quadMatForm N Z () () := by
  refine ⟨fun h ↦ h.diag_nonneg, fun hnn ↦ ?_⟩
  have hsym : (quadMatForm N Z).IsSymm := by
    ext ⟨⟩ ⟨⟩
    rfl
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr hsym) fun x ↦ ?_
  have hval : x ⬝ᵥ quadMatForm N Z *ᵥ x = x () * x () * quadMatForm N Z () () := by
    simp [dotProduct, mulVec]
    ring
  rw [star_trivial, hval]
  exact mul_nonneg (mul_self_nonneg (x ())) hnn

private lemma quadMatForm_quadMatSlice_replicateCol_posSemidef_iff
    [Fintype n] [Fintype k] [DecidableEq k]
    (N : Matrix (n ⊕ k) (n ⊕ k) ℝ) (c : n → ℝ) (y : k → ℝ) :
    (quadMatForm (quadMatSlice N c) (replicateCol Unit y)).PosSemidef ↔
      0 ≤ (c ⊕ᵥ y) ⬝ᵥ N *ᵥ (c ⊕ᵥ y) := by
  rw [quadMatForm_unit_posSemidef_iff]
  have heq : quadMatForm (quadMatSlice N c) (replicateCol Unit y) () () =
      (c ⊕ᵥ y) ⬝ᵥ N *ᵥ (c ⊕ᵥ y) := by
    let e : Unit → ℝ := fun _ ↦ 1
    have h1 : quadMatForm (quadMatSlice N c) (replicateCol Unit y) () () =
        e ⬝ᵥ quadMatForm (quadMatSlice N c) (replicateCol Unit y) *ᵥ e := by
      simp [e, dotProduct, mulVec]
    have hZ : replicateCol Unit y *ᵥ e = y := by
      ext i
      simp [e, mulVec, dotProduct]
    have hB : fromBlocks (replicateCol Unit c) 0 0 (1 : Matrix k k ℝ) *ᵥ (e ⊕ᵥ y) = c ⊕ᵥ y := by
      rw [fromBlocks_mulVec]
      ext (i | j)
      · simp [e, mulVec, dotProduct]
      · simp
    rw [h1, dotProduct_quadMatForm_mulVec, hZ, quadMatSlice_def, ← mulVec_mulVec, hB,
      ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, hB]
  rw [heq]

/-- **Column projection of quadratic matrix inequalities**
(van Waarde–Camlibel–Eising–Trentelman 2023, Theorem 3.4):
when `N` is symmetric with `N.toBlocks₂₂ ≤ 0`, `ker(N.toBlocks₂₂) ⊆ ker(N.toBlocks₁₂)`,
`Q.PosSemidef`, and `c ≠ 0`, a vector `y : k → ℝ` equals `Z *ᵥ c` for some `Z` satisfying
`(quadMatForm N Z).PosSemidef` if and only if
`(quadMatForm (quadMatSlice N c) (replicateCol Unit y)).PosSemidef`. -/
theorem quadMatForm_quadMatSlice_image_eq [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]
    {N : Matrix (n ⊕ k) (n ⊕ k) ℝ} (hN : N.IsSymm) (hN₂₂ : N.toBlocks₂₂ ≤ 0)
    (hker : ∀ y : k → ℝ, N.toBlocks₂₂ *ᵥ y = 0 → N.toBlocks₁₂ *ᵥ y = 0)
    (hQ : (N.toBlocks₁₁ + N.toBlocks₁₂ * (-N.toBlocks₂₂).pinv * N.toBlocks₁₂ᵀ).PosSemidef)
    {c : n → ℝ} (hc : c ≠ 0) :
    ∀ y : k → ℝ,
      (quadMatForm (quadMatSlice N c) (replicateCol Unit y)).PosSemidef ↔
        ∃ Z : Matrix k n ℝ, (quadMatForm N Z).PosSemidef ∧ Z *ᵥ c = y := by
  intro y
  rw [quadMatForm_quadMatSlice_replicateCol_posSemidef_iff]
  refine ⟨fun hcy ↦ ?_, fun ⟨Z, hNZ, hZc⟩ ↦ ?_⟩
  · obtain ⟨Z, hZc, hNZ⟩ := exists_quadMatForm_posSemidef_mulVec_eq hN hN₂₂ hker hQ hc hcy
    exact ⟨Z, hNZ, hZc⟩
  · rw [← hZc, ← dotProduct_quadMatForm_mulVec]
    simpa only [star_trivial] using hNZ.dotProduct_mulVec_nonneg c

end ColumnProjection

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness on `Fin 2 ⊕ Fin 2` for `Matrix.sLemma_matrix_nonStrict_iff` with
singular blocks `N.toBlocks₂₂ ≠ 0` (`det = 0`) and singular `M.toBlocks₂₂ ≠ 0` (`det = 0`). -/
theorem exists_sLemma_matrix_nonStrict_singular_fin_two :
    ∃ (M N : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ),
      M.IsSymm ∧ N.IsSymm ∧ N.toBlocks₂₂ ≤ 0 ∧
      N.toBlocks₂₂ ≠ 0 ∧ N.toBlocks₂₂.det = 0 ∧ M.toBlocks₂₂.det = 0 ∧
      (∀ y : Fin 2 → ℝ, N.toBlocks₂₂ *ᵥ y = 0 → N.toBlocks₁₂ *ᵥ y = 0) ∧
      (∃ Z₀ : Matrix (Fin 2) (Fin 2) ℝ, (quadMatForm N Z₀).PosSemidef) ∧
      (∃ z₀ : Fin 2 ⊕ Fin 2 → ℝ, 0 < z₀ ⬝ᵥ N *ᵥ z₀) ∧
      (∀ Z : Matrix (Fin 2) (Fin 2) ℝ,
        (quadMatForm N Z).PosSemidef → (quadMatForm M Z).PosSemidef) ∧
      ∃ α : ℝ, 0 ≤ α ∧ (M - α • N).PosSemidef := by
  let D₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
  let N : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := fromBlocks 1 D₁ D₁ (-D₁)
  let M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
    fromBlocks (Matrix.diagonal ![2, 3]) ((2 : ℝ) • D₁) ((2 : ℝ) • D₁) ((-2 : ℝ) • D₁)
  have hD₁_sym : D₁.IsSymm := isSymm_diagonal _
  have hM_sym : M.IsSymm := by
    rw [IsSymm, fromBlocks_transpose, (isSymm_diagonal _).eq, transpose_smul, transpose_smul,
      hD₁_sym.eq]
  have hN_sym : N.IsSymm := by
    rw [IsSymm, fromBlocks_transpose, transpose_one, hD₁_sym.eq, transpose_neg, hD₁_sym.eq]
  have hN₂₂ : N.toBlocks₂₂ ≤ 0 := by
    change -D₁ ≤ 0
    rw [Matrix.le_iff, zero_sub, neg_neg]
    exact PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hN₂₂_ne : N.toBlocks₂₂ ≠ 0 := by
    intro h0
    have h00 := congrFun (congrFun h0 0) 0
    simp [N, D₁] at h00
  have hN₂₂_det : N.toBlocks₂₂.det = 0 := by
    change (-D₁).det = 0
    have hdiag : -D₁ = Matrix.diagonal ![-1, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [D₁]
    rw [hdiag, det_diagonal]
    simp
  have hM₂₂_det : M.toBlocks₂₂.det = 0 := by
    change ((-2 : ℝ) • D₁).det = 0
    have hdiag : (-2 : ℝ) • D₁ = Matrix.diagonal ![-2, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [D₁]
    rw [hdiag, det_diagonal]
    simp
  have hker : ∀ y : Fin 2 → ℝ, N.toBlocks₂₂ *ᵥ y = 0 → N.toBlocks₁₂ *ᵥ y = 0 := by
    intro y hy
    change (-D₁) *ᵥ y = 0 at hy
    have hDy : D₁ *ᵥ y = 0 := by
      have := congrArg Neg.neg hy
      rwa [← neg_mulVec, neg_neg, neg_zero] at this
    exact hDy
  have hne : ∃ Z₀ : Matrix (Fin 2) (Fin 2) ℝ, (quadMatForm N Z₀).PosSemidef := by
    refine ⟨0, ?_⟩
    rw [quadMatForm_eq_add]
    have h11 : N.toBlocks₁₁ = 1 := by rfl
    rw [h11]
    simp only [Matrix.mul_zero, transpose_zero, Matrix.zero_mul, add_zero]
    exact PosDef.one.posSemidef
  have hPos : ∃ z₀ : Fin 2 ⊕ Fin 2 → ℝ, 0 < z₀ ⬝ᵥ N *ᵥ z₀ := by
    refine ⟨![1, 0] ⊕ᵥ ![0, 0], ?_⟩
    simp [N, dotProduct, mulVec, Fin.sum_univ_two]
  have himp : ∀ Z : Matrix (Fin 2) (Fin 2) ℝ,
      (quadMatForm N Z).PosSemidef → (quadMatForm M Z).PosSemidef := fun Z hNZ ↦ by
    have hdiff : quadMatForm M Z = (2 : ℝ) • quadMatForm N Z + Matrix.diagonal ![0, 1] := by
      rw [quadMatForm_eq_add, quadMatForm_eq_add]
      have hN11 : N.toBlocks₁₁ = 1 := by rfl
      have hN12 : N.toBlocks₁₂ = D₁ := by rfl
      have hN21 : N.toBlocks₂₁ = D₁ := by rfl
      have hN22' : N.toBlocks₂₂ = -D₁ := by rfl
      have hM11 : M.toBlocks₁₁ = Matrix.diagonal ![2, 3] := by rfl
      have hM12 : M.toBlocks₁₂ = (2 : ℝ) • D₁ := by rfl
      have hM21 : M.toBlocks₂₁ = (2 : ℝ) • D₁ := by rfl
      have hM22 : M.toBlocks₂₂ = (-2 : ℝ) • D₁ := by rfl
      rw [hN11, hN12, hN21, hN22', hM11, hM12, hM21, hM22]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [D₁, Matrix.mul_apply, Fin.sum_univ_two]; ring
    rw [hdiff]
    have h2N : ((2 : ℝ) • quadMatForm N Z).PosSemidef := hNZ.smul (by norm_num)
    have hdiag : (Matrix.diagonal ![0, (1 : ℝ)]).PosSemidef :=
      PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
    exact h2N.add hdiag
  exact ⟨M, N, hM_sym, hN_sym, hN₂₂, hN₂₂_ne, hN₂₂_det, hM₂₂_det, hker, hne, hPos, himp,
    (sLemma_matrix_nonStrict_iff hM_sym hN_sym hN₂₂ hker hne hPos).mp himp⟩

/-- Sharpness of the positive-eigenvalue Slater hypothesis in
`Matrix.sLemma_matrix_nonStrict_iff` on `Fin 1 ⊕ Fin 1`: taking `N = fromBlocks 0 0 0 (-1) ≤ 0`
and `M = fromBlocks 0 1 1 0`, the implication holds (only `Z = 0` is feasible), `N` has no
positive eigenvalue, and no `α ≥ 0` satisfies `(M - α • N).PosSemidef`. -/
theorem exists_sLemma_matrix_nonStrict_no_pos_eig_sharpness :
    ∃ (M N : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) (hN : N.IsSymm),
      M.IsSymm ∧ N ≤ 0 ∧ N.toBlocks₂₂ ≤ 0 ∧
      (∀ y : Fin 1 → ℝ, N.toBlocks₂₂ *ᵥ y = 0 → N.toBlocks₁₂ *ᵥ y = 0) ∧
      (∃ Z₀ : Matrix (Fin 1) (Fin 1) ℝ, (quadMatForm N Z₀).PosSemidef) ∧
      (∀ i : Fin 1 ⊕ Fin 1, (isHermitian_iff_isSymm.mpr hN).eigenvalues i ≤ 0) ∧
      (∀ Z : Matrix (Fin 1) (Fin 1) ℝ,
        (quadMatForm N Z).PosSemidef → (quadMatForm M Z).PosSemidef) ∧
      ¬ ∃ α : ℝ, 0 ≤ α ∧ (M - α • N).PosSemidef := by
  let N : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := fromBlocks 0 0 0 (-1)
  let M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := fromBlocks 0 1 1 0
  have hM_sym : M.IsSymm := by
    rw [IsSymm, fromBlocks_transpose, transpose_zero, transpose_one]
  have hN_sym : N.IsSymm := by
    rw [IsSymm, fromBlocks_transpose, transpose_zero, transpose_neg, transpose_one]
  have hN_le : N ≤ 0 := by
    rw [Matrix.le_iff, zero_sub]
    have hnegN : -N = fromBlocks 0 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext (i | i) (j | j) <;> simp [N]
    rw [hnegN]
    exact PosSemidef.fromBlocks_diagonal_iff.mpr ⟨PosSemidef.zero, PosDef.one.posSemidef⟩
  have hN₂₂ : N.toBlocks₂₂ ≤ 0 := by
    change (-1 : Matrix (Fin 1) (Fin 1) ℝ) ≤ 0
    rw [Matrix.le_iff, zero_sub, neg_neg]
    exact PosDef.one.posSemidef
  have hker : ∀ y : Fin 1 → ℝ, N.toBlocks₂₂ *ᵥ y = 0 → N.toBlocks₁₂ *ᵥ y = 0 := fun y _ ↦ by
    change (0 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ y = 0
    simp
  have hne : ∃ Z₀ : Matrix (Fin 1) (Fin 1) ℝ, (quadMatForm N Z₀).PosSemidef := by
    refine ⟨0, ?_⟩
    rw [quadMatForm_eq_add]
    have h11 : N.toBlocks₁₁ = 0 := by rfl
    rw [h11]
    simp [PosSemidef.zero]
  have hno_eig : ∀ i : Fin 1 ⊕ Fin 1,
      (isHermitian_iff_isSymm.mpr hN_sym).eigenvalues i ≤ 0 := by
    by_contra! hpos
    obtain ⟨z₀, hz₀⟩ := (exists_pos_dotProduct_mulVec_iff_exists_pos_eigenvalue hN_sym).mpr hpos
    have hnegN_psd : (-N).PosSemidef := by
      simpa only [Matrix.le_iff, zero_sub] using hN_le
    have hnn := hnegN_psd.dotProduct_mulVec_nonneg z₀
    rw [star_trivial, neg_mulVec, dotProduct_neg] at hnn
    linarith
  have himp : ∀ Z : Matrix (Fin 1) (Fin 1) ℝ,
      (quadMatForm N Z).PosSemidef → (quadMatForm M Z).PosSemidef := fun Z hNZ ↦ by
    have hNZ_eq : quadMatForm N Z = -(Zᵀ * Z) := by
      rw [quadMatForm_eq_add]
      have h11 : N.toBlocks₁₁ = 0 := by rfl
      have h12 : N.toBlocks₁₂ = 0 := by rfl
      have h21 : N.toBlocks₂₁ = 0 := by rfl
      have h22 : N.toBlocks₂₂ = -1 := by rfl
      rw [h11, h12, h21, h22]
      simp
    rw [hNZ_eq] at hNZ
    have h00 : 0 ≤ (-(Zᵀ * Z)) 0 0 := hNZ.diag_nonneg
    have hZ00 : Z 0 0 = 0 := by
      simp only [Matrix.neg_apply, Matrix.mul_apply, transpose_apply, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, neg_nonneg] at h00
      exact mul_self_eq_zero.mp (le_antisymm h00 (mul_self_nonneg (Z 0 0)))
    have hZ0 : Z = 0 := by
      ext i j; fin_cases i; fin_cases j; exact hZ00
    subst hZ0
    rw [quadMatForm_eq_add]
    have hM11 : M.toBlocks₁₁ = 0 := by rfl
    rw [hM11]
    simp [PosSemidef.zero]
  refine ⟨M, N, hN_sym, hM_sym, hN_le, hN₂₂, hker, hne, hno_eig, himp, ?_⟩
  rintro ⟨α, hα, hLMI⟩
  let v : Fin 1 ⊕ Fin 1 → ℝ := ![-(α + 1)] ⊕ᵥ ![1]
  have hnn := hLMI.dotProduct_mulVec_nonneg v
  have hval : star v ⬝ᵥ (M - α • N) *ᵥ v = -α - 2 := by
    simp only [star_trivial, v, M, N, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, fromBlocks_mulVec, sumElim_dotProduct_sumElim]
    simp [dotProduct, mulVec]
    ring
  rw [hval] at hnn
  linarith

/-- Sharpness of the nonemptiness hypothesis `∃ Z₀, (quadMatForm N Z₀).PosSemidef` in
`Matrix.sLemma_matrix_nonStrict_iff` on `Fin 2 ⊕ Fin 1`: taking
`N = fromBlocks (diagonal ![1, -1]) 0 0 (-1)` and `M = fromBlocks 1 0 0 (-2)`, `N` has a positive
eigenvalue, yet `{Z | (quadMatForm N Z).PosSemidef}` is empty (so the implication holds
vacuously), while no `α ≥ 0` satisfies `(M - α • N).PosSemidef`. -/
theorem exists_sLemma_matrix_nonStrict_empty_sharpness :
    ∃ (M N : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ) (hN : N.IsSymm),
      M.IsSymm ∧ N.toBlocks₂₂ ≤ 0 ∧
      (∀ y : Fin 1 → ℝ, N.toBlocks₂₂ *ᵥ y = 0 → N.toBlocks₁₂ *ᵥ y = 0) ∧
      (∃ i : Fin 2 ⊕ Fin 1, 0 < (isHermitian_iff_isSymm.mpr hN).eigenvalues i) ∧
      (¬ ∃ Z₀ : Matrix (Fin 1) (Fin 2) ℝ, (quadMatForm N Z₀).PosSemidef) ∧
      (∀ Z : Matrix (Fin 1) (Fin 2) ℝ,
        (quadMatForm N Z).PosSemidef → (quadMatForm M Z).PosSemidef) ∧
      ¬ ∃ α : ℝ, 0 ≤ α ∧ (M - α • N).PosSemidef := by
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -1]
  let N : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ := fromBlocks Q 0 0 (-1)
  let M : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ := fromBlocks 1 0 0 ((-2 : ℝ) • 1)
  have hM_sym : M.IsSymm := by
    simp only [IsSymm, M, fromBlocks_transpose, transpose_one, transpose_zero, transpose_smul]
  have hQ_sym : Q.IsSymm := isSymm_diagonal _
  have hN_sym : N.IsSymm := by
    simp only [IsSymm, N, fromBlocks_transpose, hQ_sym.eq, transpose_zero, transpose_neg,
      transpose_one]
  have hN₂₂ : N.toBlocks₂₂ ≤ 0 := by
    change (-1 : Matrix (Fin 1) (Fin 1) ℝ) ≤ 0
    rw [Matrix.le_iff, zero_sub, neg_neg]
    exact PosDef.one.posSemidef
  have hker : ∀ y : Fin 1 → ℝ, N.toBlocks₂₂ *ᵥ y = 0 → N.toBlocks₁₂ *ᵥ y = 0 := fun y _ ↦ by
    change (0 : Matrix (Fin 2) (Fin 1) ℝ) *ᵥ y = 0
    simp
  have hPos_vec : ∃ z₀ : Fin 2 ⊕ Fin 1 → ℝ, 0 < z₀ ⬝ᵥ N *ᵥ z₀ := by
    refine ⟨![1, 0] ⊕ᵥ ![0], ?_⟩
    simp [N, Q, dotProduct, mulVec, Fin.sum_univ_two]
  have hPos_eig : ∃ i : Fin 2 ⊕ Fin 1,
      0 < (isHermitian_iff_isSymm.mpr hN_sym).eigenvalues i :=
    (exists_pos_dotProduct_mulVec_iff_exists_pos_eigenvalue hN_sym).mp hPos_vec
  have h_empty : ¬ ∃ Z₀ : Matrix (Fin 1) (Fin 2) ℝ, (quadMatForm N Z₀).PosSemidef := by
    rintro ⟨Z₀, hZ₀⟩
    have hform : quadMatForm N Z₀ = Q - Z₀ᵀ * Z₀ := by
      rw [quadMatForm_eq_add]
      have h11 : N.toBlocks₁₁ = Q := by rfl
      have h12 : N.toBlocks₁₂ = 0 := by rfl
      have h21 : N.toBlocks₂₁ = 0 := by rfl
      have h22 : N.toBlocks₂₂ = -1 := by rfl
      rw [h11, h12, h21, h22]
      simp [sub_eq_add_neg]
    rw [hform] at hZ₀
    have h11 := hZ₀.diag_nonneg (i := 1)
    simp only [Matrix.sub_apply, Q, Matrix.diagonal_apply_eq, Matrix.cons_val_one,
      Matrix.cons_val_zero, Matrix.mul_apply, transpose_apply, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton] at h11
    nlinarith [sq_nonneg (Z₀ 0 1)]
  refine ⟨M, N, hN_sym, hM_sym, hN₂₂, hker, hPos_eig, h_empty,
    fun Z hNZ ↦ False.elim (h_empty ⟨Z, hNZ⟩), ?_⟩
  rintro ⟨α, _, hLMI⟩
  have h00 := hLMI.diag_nonneg (i := Sum.inl 0)
  have h22 := hLMI.diag_nonneg (i := Sum.inr 0)
  simp [M, N, Q] at h00 h22
  linarith

end Witnesses

end Matrix
