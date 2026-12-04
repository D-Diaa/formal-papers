module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-!
# Gram-Determinant Orthogonalization and Unit-Anchor Centering

This module develops Gram-determinant orthogonalization, triangular matrix factorizations, modal
reconstruction, and unit-anchor centering on real inner product spaces on top of
`InnerProductSpace.gramSchmidt` and `Matrix.gram`:

1. **Prefix and bordered Gram matrices (`gramPrefixMatrix`, `gramBorderedMatrix`, `extendFinZero`,
   `gramSchmidt_comp_val_eq`, `gramSchmidt_extendFinZero_coe`)**: `k × k` leading principal Gram
   matrices and `(k + 1) × (k + 1)` bordered Gram matrices of sequences `v : ℕ → E`, together with
   zero-extension of finite tuples `v : Fin N → E` and compatibility with `gramSchmidt`.
2. **Triangular factorization and determinant identities (`gramSchmidtUpperTri`,
   `gramBorderedLowerTri`, `gramPrefixMatrix_eq_transpose_mul_diagonal_mul`,
   `gramBorderedMatrix_eq_mul_gramSchmidtUpperTri`, `det_gramPrefixMatrix_eq_prod`,
   `det_gramPrefixMatrix_succ`, `det_gramBorderedMatrix`,
   `det_gramPrefixMatrix_pos_iff_linearIndependent`, `norm_gramSchmidt_sq_eq_det_div`,
   `inner_gramSchmidt_eq_det_div`)**: unconditional unit upper-triangular transition factorization
   of `gramPrefixMatrix` and lower/upper factorization of `gramBorderedMatrix`, yielding exact
   squared-norm and inner-product determinant formulas.
3. **Closed-form determinant Gram–Schmidt formula and modal inversion
   (`gramSchmidt_eq_sub_sum_det_div`, `apply_eq_gramSchmidt_add_sum_det_div`)**: under prefix
   linear independence, `gramSchmidt ℝ v j` and `v l` are expressed in terms of ratios of bordered
   and principal Gram determinants.
4. **Unit-anchor centering equivalence and sharpness (`anchorAugment`, `anchorCenter`,
   `linearIndependent_anchorAugment_iff`, `linearIndependent_anchorAugment_iff_anchorCenter`,
   `linearIndependent_anchorAugment_fin_iff`,
   `linearIndependent_anchorAugment_fin_iff_anchorCenter`, `gramSchmidt_anchorAugment_zero`,
   `gramSchmidt_anchorAugment_succ`, `gramSchmidt_anchorAugment_succ_eq_sub_sum_det_div`,
   `exists_unit_anchor_counterexample`)**: prepending a unit vector `e₀` (`‖e₀‖ = 1`) at index `0`
   commutes with Gram–Schmidt after subtracting `⟪e₀, w m⟫_ℝ • e₀`, reducing `(k + 1)`-st
   orthogonalization to `k`-th centered Gram determinants, together with a 3-dimensional Euclidean
   counterexample demonstrating the necessity of full joint linear independence with the anchor.

## Main declarations

- `InnerProductSpace.gramPrefixMatrix`, `InnerProductSpace.gramBorderedMatrix`,
  `InnerProductSpace.extendFinZero`, `InnerProductSpace.gramSchmidt_comp_val_eq`,
  `InnerProductSpace.gramSchmidt_extendFinZero_coe`.
- `InnerProductSpace.gramSchmidtUpperTri`, `InnerProductSpace.gramBorderedLowerTri`,
  `InnerProductSpace.apply_eq_sum_gramSchmidtUpperTri_smul`,
  `InnerProductSpace.gramPrefixMatrix_eq_transpose_mul_diagonal_mul`,
  `InnerProductSpace.gramBorderedMatrix_eq_mul_gramSchmidtUpperTri`.
- `InnerProductSpace.det_gramPrefixMatrix_eq_prod`,
  `InnerProductSpace.det_gramPrefixMatrix_succ`, `InnerProductSpace.det_gramBorderedMatrix`,
  `InnerProductSpace.det_gramPrefixMatrix_pos_iff_linearIndependent`,
  `InnerProductSpace.norm_gramSchmidt_sq_eq_det_div`,
  `InnerProductSpace.inner_gramSchmidt_eq_det_div`.
- `InnerProductSpace.gramSchmidt_eq_sub_sum_det_div`,
  `InnerProductSpace.apply_eq_gramSchmidt_add_sum_det_div`.
- `InnerProductSpace.anchorAugment`, `InnerProductSpace.anchorCenter`,
  `InnerProductSpace.linearIndependent_sub_inner_smul_iff`,
  `InnerProductSpace.linearIndependent_anchorAugment_iff`,
  `InnerProductSpace.linearIndependent_anchorAugment_iff_anchorCenter`,
  `InnerProductSpace.linearIndependent_anchorAugment_fin_iff`,
  `InnerProductSpace.linearIndependent_anchorAugment_fin_iff_anchorCenter`,
  `InnerProductSpace.gramSchmidt_anchorAugment_zero`,
  `InnerProductSpace.gramSchmidt_anchorAugment_succ`,
  `InnerProductSpace.det_gramPrefixMatrix_anchorAugment_succ`,
  `InnerProductSpace.det_gramBorderedMatrix_anchorAugment_succ`,
  `InnerProductSpace.gramSchmidt_anchorAugment_succ_eq_sub_sum_det_div`,
  `InnerProductSpace.gramSchmidt_anchorAugment_succ_eq_sub_sum_det_div_anchorAugment`,
  `InnerProductSpace.exists_unit_anchor_counterexample`.
-/

open Matrix Submodule
open scoped InnerProductSpace

namespace InnerProductSpace

/-! ### Prefix and Bordered Gram Matrices -/

section Inner

variable {E : Type*} [Inner ℝ E]

/-- The `k × k` leading principal Gram matrix of a sequence `v : ℕ → E`, with `(a, b)`-entry
`⟪v a, v b⟫_ℝ` for `a, b : Fin k`. -/
@[expose] public def gramPrefixMatrix (v : ℕ → E) (k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.gram ℝ (fun a : Fin k ↦ v a)

public theorem gramPrefixMatrix_def (v : ℕ → E) (k : ℕ) :
    gramPrefixMatrix v k = Matrix.gram ℝ (fun a : Fin k ↦ v a) :=
  rfl

@[simp, grind =]
public theorem gramPrefixMatrix_apply (v : ℕ → E) (k : ℕ) (a b : Fin k) :
    gramPrefixMatrix v k a b = ⟪v a, v b⟫_ℝ :=
  rfl

/-- The `0 × 0` leading principal Gram determinant equals `1`. -/
@[grind =]
public theorem det_gramPrefixMatrix_zero (v : ℕ → E) : (gramPrefixMatrix v 0).det = 1 :=
  Matrix.det_fin_zero

/-- The `(k + 1) × (k + 1)` bordered Gram matrix of `v : ℕ → E` whose first `k` rows coincide with
rows `0, …, k - 1` of the Gram matrix of `v` and whose last row has entries `⟪v j, v b⟫_ℝ` for
`b : Fin (k + 1)`. -/
@[expose]
public def gramBorderedMatrix (v : ℕ → E) (k j : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  Matrix.of fun a b : Fin (k + 1) ↦ if (a : ℕ) < k then ⟪v a, v b⟫_ℝ else ⟪v j, v b⟫_ℝ

public theorem gramBorderedMatrix_def (v : ℕ → E) (k j : ℕ) :
    gramBorderedMatrix v k j =
      Matrix.of fun a b : Fin (k + 1) ↦ if (a : ℕ) < k then ⟪v a, v b⟫_ℝ else ⟪v j, v b⟫_ℝ :=
  rfl

@[simp, grind =]
public theorem gramBorderedMatrix_apply (v : ℕ → E) (k j : ℕ) (a b : Fin (k + 1)) :
    gramBorderedMatrix v k j a b = if (a : ℕ) < k then ⟪v a, v b⟫_ℝ else ⟪v j, v b⟫_ℝ :=
  rfl

/-- When the bordering index equals `k`, the bordered Gram matrix `gramBorderedMatrix v k k`
equals the `(k + 1) × (k + 1)` leading principal Gram matrix `gramPrefixMatrix v (k + 1)`. -/
@[simp]
public theorem gramBorderedMatrix_self (v : ℕ → E) (k : ℕ) :
    gramBorderedMatrix v k k = gramPrefixMatrix v (k + 1) := by
  ext a b
  simp only [gramBorderedMatrix_apply, gramPrefixMatrix_apply]
  split_ifs with h
  · rfl
  · have ha : (a : ℕ) = k := by omega
    rw [ha]

end Inner

/-! ### Finite-Tuple Extension to Countable Sequences -/

section ExtendFinZero

variable {E : Type*} [Zero E]

/-- Extend a finite tuple `v : Fin N → E` to `ℕ → E` by `0` at all indices `n ≥ N`. -/
@[expose] public def extendFinZero {N : ℕ} (v : Fin N → E) : ℕ → E :=
  fun n ↦ if h : n < N then v ⟨n, h⟩ else 0

public theorem extendFinZero_def {N : ℕ} (v : Fin N → E) :
    extendFinZero v = fun n ↦ if h : n < N then v ⟨n, h⟩ else 0 :=
  rfl

public theorem extendFinZero_apply {N : ℕ} (v : Fin N → E) (n : ℕ) :
    extendFinZero v n = if h : n < N then v ⟨n, h⟩ else 0 :=
  rfl

@[simp, grind =]
public theorem extendFinZero_coe {N : ℕ} (v : Fin N → E) (i : Fin N) :
    extendFinZero v i = v i := by
  simp [extendFinZero, i.isLt]

@[simp, grind =]
public theorem extendFinZero_of_le {N : ℕ} (v : Fin N → E) {n : ℕ} (hn : N ≤ n) :
    extendFinZero v n = 0 := by
  have hnot : ¬(n < N) := not_lt.mpr hn
  simp [extendFinZero, hnot]

end ExtendFinZero

section PrefixBridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

@[simp]
public theorem gramPrefixMatrix_extendFinZero_eq_gram {N : ℕ} (v : Fin N → E) :
    gramPrefixMatrix (extendFinZero v) N = Matrix.gram ℝ v := by
  ext a b
  simp

/-- The `n`-th Gram–Schmidt vector depends only on the values of the input sequence on
`{0, …, n}`. -/
public theorem gramSchmidt_congr_Iic {u v : ℕ → E} {n : ℕ} (h : ∀ m ≤ n, u m = v m) :
    gramSchmidt ℝ u n = gramSchmidt ℝ v n := by
  revert h
  refine Nat.strong_induction_on n fun n ih h ↦ ?_
  rw [gramSchmidt_def, gramSchmidt_def, h n le_rfl]
  congr 1
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmn : m < n := Finset.mem_Iio.mp hm
  rw [ih m hmn fun k hk ↦ h k (hk.trans hmn.le)]

/-- Restricting a sequence `v : ℕ → E` to a finite prefix `Fin N` commutes with `gramSchmidt ℝ`. -/
public theorem gramSchmidt_comp_val_eq {N : ℕ} (v : ℕ → E) (i : Fin N) :
    gramSchmidt ℝ (fun a : Fin N ↦ v a) i = gramSchmidt ℝ v i := by
  apply wellFounded_lt.induction i
  intro i ih
  rw [gramSchmidt_def, gramSchmidt_def, sub_right_inj]
  refine Finset.sum_nbij (fun a : Fin N ↦ (a : ℕ)) ?_ ?_ ?_ ?_
  · intro a ha
    exact Finset.mem_Iio.mpr (Fin.lt_def.mp (Finset.mem_Iio.mp ha))
  · intro a _ b _ hab
    exact Fin.ext hab
  · intro m hm
    have hmi : m < (i : ℕ) := Finset.mem_Iio.mp hm
    exact ⟨⟨m, hmi.trans i.isLt⟩, Finset.mem_Iio.mpr (Fin.lt_def.mpr hmi), rfl⟩
  · intro a ha
    rw [ih a (Finset.mem_Iio.mp ha)]

/-- Evaluating `gramSchmidt ℝ` on the zero-extension `extendFinZero v` of `v : Fin N → E` at any
index `i : Fin N` agrees with `gramSchmidt ℝ v i`. -/
@[simp]
public theorem gramSchmidt_extendFinZero_coe {N : ℕ} (v : Fin N → E) (i : Fin N) :
    gramSchmidt ℝ (extendFinZero v) i = gramSchmidt ℝ v i := by
  have hfun : (fun a : Fin N ↦ extendFinZero v a) = v := funext (extendFinZero_coe v)
  rw [← gramSchmidt_comp_val_eq (extendFinZero v) i, hfun]

end PrefixBridge

/-! ### Triangular Factorization and Determinant Identities -/

section Factorization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The `k × k` unit upper-triangular Gram–Schmidt transition matrix associated with `v : ℕ → E`,
whose `(b, a)`-entry is `1` for `b = a`, `⟪gramSchmidt ℝ v b, v a⟫_ℝ / ‖gramSchmidt ℝ v b‖ ^ 2`
for `b < a`, and `0` for `a < b`. -/
@[expose]
public noncomputable def gramSchmidtUpperTri (v : ℕ → E) (k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun b a : Fin k ↦
    if (b : ℕ) = a then 1
    else if (b : ℕ) < a then ⟪gramSchmidt ℝ v b, v a⟫_ℝ / ‖gramSchmidt ℝ v b‖ ^ 2
    else 0

public theorem gramSchmidtUpperTri_def (v : ℕ → E) (k : ℕ) :
    gramSchmidtUpperTri v k =
      Matrix.of fun b a : Fin k ↦
        if (b : ℕ) = a then 1
        else if (b : ℕ) < a then ⟪gramSchmidt ℝ v b, v a⟫_ℝ / ‖gramSchmidt ℝ v b‖ ^ 2
        else 0 :=
  rfl

@[simp, grind =]
public theorem gramSchmidtUpperTri_apply (v : ℕ → E) (k : ℕ) (b a : Fin k) :
    gramSchmidtUpperTri v k b a =
      if (b : ℕ) = a then 1
      else if (b : ℕ) < a then ⟪gramSchmidt ℝ v b, v a⟫_ℝ / ‖gramSchmidt ℝ v b‖ ^ 2
      else 0 :=
  rfl

/-- The Gram–Schmidt transition matrix `gramSchmidtUpperTri v k` is upper-triangular. -/
public theorem gramSchmidtUpperTri_isUpperTriangular (v : ℕ → E) (k : ℕ) :
    (gramSchmidtUpperTri v k).IsUpperTriangular := by
  intro b a hba
  have hab : (a : ℕ) < b := Fin.lt_def.mp hba
  have hne : (b : ℕ) ≠ a := by omega
  have hlt : ¬((b : ℕ) < a) := by omega
  simp [hne, hlt]

/-- The unit upper-triangular transition matrix `gramSchmidtUpperTri v k` has determinant `1`. -/
@[simp]
public theorem det_gramSchmidtUpperTri (v : ℕ → E) (k : ℕ) :
    (gramSchmidtUpperTri v k).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (gramSchmidtUpperTri_isUpperTriangular v k)]
  simp

/-- Unconditional upper-triangular expansion of `v a` in terms of `gramSchmidt ℝ v` for any
`a : Fin k`. -/
public theorem apply_eq_sum_gramSchmidtUpperTri_smul (v : ℕ → E) {k : ℕ} (a : Fin k) :
    v a = ∑ b : Fin k, gramSchmidtUpperTri v k b a • gramSchmidt ℝ v b := by
  have hgs := gramSchmidt_def'' ℝ v (a : ℕ)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  have hdiag : gramSchmidtUpperTri v k a a • gramSchmidt ℝ v a = gramSchmidt ℝ v a := by simp
  rw [hdiag, hgs]
  congr 1
  have hfilter :
      ∑ b ∈ Finset.univ.erase a, gramSchmidtUpperTri v k b a • gramSchmidt ℝ v b =
        ∑ b ∈ Finset.Iio a,
          (⟪gramSchmidt ℝ v b, v a⟫_ℝ / ‖gramSchmidt ℝ v b‖ ^ 2) • gramSchmidt ℝ v b := by
    rw [← Finset.sum_filter_of_ne (p := fun b : Fin k ↦ (b : ℕ) < a)]
    · refine Finset.sum_congr ?_ fun b hb ↦ ?_
      · ext b
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_Iio,
          Fin.lt_def]
        omega
      · have hlt : (b : ℕ) < a := Fin.lt_def.mp (Finset.mem_Iio.mp hb)
        have hne : (b : ℕ) ≠ a := hlt.ne
        simp [hne, hlt]
    · intro b hb hnonzero
      by_contra hnotlt
      have hne : (b : ℕ) ≠ a := Fin.val_ne_of_ne (Finset.ne_of_mem_erase hb)
      exact hnonzero (by simp [hne, hnotlt])
  rw [hfilter]
  refine (Finset.sum_nbij (fun b : Fin k ↦ (b : ℕ)) ?_ ?_ ?_ ?_).symm
  · intro b hb
    exact Finset.mem_Iio.mpr (Fin.lt_def.mp (Finset.mem_Iio.mp hb))
  · intro b₁ _ b₂ _ hb
    exact Fin.ext hb
  · intro m hm
    have hma : m < (a : ℕ) := Finset.mem_Iio.mp hm
    exact ⟨⟨m, hma.trans a.isLt⟩, Finset.mem_Iio.mpr (Fin.lt_def.mpr hma), rfl⟩
  · intro b _
    rfl

/-- Unconditional Cholesky-type factorization `G_k = R_kᵀ D_k R_k` of the leading principal Gram
matrix `gramPrefixMatrix v k` into the transpose of `gramSchmidtUpperTri v k`, the diagonal matrix
of squared Gram–Schmidt norms, and `gramSchmidtUpperTri v k`. -/
public theorem gramPrefixMatrix_eq_transpose_mul_diagonal_mul (v : ℕ → E) (k : ℕ) :
    gramPrefixMatrix v k =
      (gramSchmidtUpperTri v k)ᵀ *
        Matrix.diagonal (fun b : Fin k ↦ ‖gramSchmidt ℝ v b‖ ^ 2) *
        gramSchmidtUpperTri v k := by
  ext a c
  rw [gramPrefixMatrix_apply, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
  conv_lhs =>
    rw [apply_eq_sum_gramSchmidtUpperTri_smul v a, apply_eq_sum_gramSchmidtUpperTri_smul v c]
  rw [sum_inner]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [real_inner_smul_left, inner_sum,
    Finset.sum_eq_single b (fun d _ hdb ↦ ?_) (fun hb ↦ absurd (Finset.mem_univ b) hb)]
  · rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  · rw [real_inner_smul_right, gramSchmidt_orthogonal ℝ v (Fin.val_ne_of_ne hdb.symm), mul_zero]

/-- The `(k + 1) × (k + 1)` lower-triangular factor of the bordered Gram matrix
`gramBorderedMatrix v k j`, with `(a, b)`-entry `gramSchmidtUpperTri v (k + 1) b a * ‖u b‖ ^ 2`
for `(a : ℕ) < k` and `⟪v j, u b⟫_ℝ` on the last row `(a : ℕ) = k`. -/
@[expose]
public noncomputable def gramBorderedLowerTri (v : ℕ → E) (k j : ℕ) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  Matrix.of fun a b : Fin (k + 1) ↦
    if (a : ℕ) < k then gramSchmidtUpperTri v (k + 1) b a * ‖gramSchmidt ℝ v b‖ ^ 2
    else ⟪v j, gramSchmidt ℝ v b⟫_ℝ

public theorem gramBorderedLowerTri_def (v : ℕ → E) (k j : ℕ) :
    gramBorderedLowerTri v k j =
      Matrix.of fun a b : Fin (k + 1) ↦
        if (a : ℕ) < k then gramSchmidtUpperTri v (k + 1) b a * ‖gramSchmidt ℝ v b‖ ^ 2
        else ⟪v j, gramSchmidt ℝ v b⟫_ℝ :=
  rfl

@[simp, grind =]
public theorem gramBorderedLowerTri_apply (v : ℕ → E) (k j : ℕ) (a b : Fin (k + 1)) :
    gramBorderedLowerTri v k j a b =
      if (a : ℕ) < k then gramSchmidtUpperTri v (k + 1) b a * ‖gramSchmidt ℝ v b‖ ^ 2
      else ⟪v j, gramSchmidt ℝ v b⟫_ℝ :=
  rfl

/-- `gramBorderedLowerTri v k j` is lower-triangular for all `v`, `k`, and `j`. -/
public theorem gramBorderedLowerTri_isLowerTriangular (v : ℕ → E) (k j : ℕ) :
    (gramBorderedLowerTri v k j).IsLowerTriangular := by
  intro a b hab
  have hab' : a < b := hab
  have hak : (a : ℕ) < k := by
    have hlt : (a : ℕ) < b := Fin.lt_def.mp hab'
    omega
  have hzero : gramSchmidtUpperTri v (k + 1) b a = 0 :=
    gramSchmidtUpperTri_isUpperTriangular v (k + 1) hab'
  simp only [gramBorderedLowerTri_apply, hak, ↓reduceIte, hzero, zero_mul]

/-- Unconditional LU factorization `gramBorderedMatrix v k j = L * gramSchmidtUpperTri v (k + 1)`
of the bordered Gram matrix. -/
public theorem gramBorderedMatrix_eq_mul_gramSchmidtUpperTri (v : ℕ → E) (k j : ℕ) :
    gramBorderedMatrix v k j = gramBorderedLowerTri v k j * gramSchmidtUpperTri v (k + 1) := by
  ext a c
  simp only [gramBorderedMatrix_apply, Matrix.mul_apply, gramBorderedLowerTri_apply]
  split_ifs with hak
  · have hpref :=
      congr_fun (congr_fun (gramPrefixMatrix_eq_transpose_mul_diagonal_mul v (k + 1)) a) c
    rw [gramPrefixMatrix_apply, Matrix.mul_apply] at hpref
    simpa only [Matrix.mul_diagonal, Matrix.transpose_apply] using hpref
  · conv_lhs => rw [apply_eq_sum_gramSchmidtUpperTri_smul v c]
    rw [inner_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [real_inner_smul_right, mul_comm]

/-- Unconditional product formula for the `k × k` leading principal Gram determinant:
`(gramPrefixMatrix v k).det = ∏ b : Fin k, ‖gramSchmidt ℝ v b‖ ^ 2`. -/
theorem det_gramPrefixMatrix_eq_prod (v : ℕ → E) (k : ℕ) :
    (gramPrefixMatrix v k).det = ∏ b : Fin k, ‖gramSchmidt ℝ v b‖ ^ 2 := by
  rw [gramPrefixMatrix_eq_transpose_mul_diagonal_mul, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, det_gramSchmidtUpperTri, Matrix.det_diagonal, one_mul, mul_one]

/-- Every leading principal Gram determinant `(gramPrefixMatrix v k).det` is nonnegative. -/
theorem det_gramPrefixMatrix_nonneg (v : ℕ → E) (k : ℕ) :
    0 ≤ (gramPrefixMatrix v k).det := by
  rw [det_gramPrefixMatrix_eq_prod]
  exact Finset.prod_nonneg fun _ _ ↦ sq_nonneg _

/-- Unconditional multiplicative recurrence for consecutive leading principal Gram determinants:
`(gramPrefixMatrix v (k + 1)).det = (gramPrefixMatrix v k).det * ‖gramSchmidt ℝ v k‖ ^ 2`. -/
theorem det_gramPrefixMatrix_succ (v : ℕ → E) (k : ℕ) :
    (gramPrefixMatrix v (k + 1)).det =
      (gramPrefixMatrix v k).det * ‖gramSchmidt ℝ v k‖ ^ 2 := by
  rw [det_gramPrefixMatrix_eq_prod, det_gramPrefixMatrix_eq_prod, Fin.prod_univ_castSucc]
  rfl

/-- Unconditional determinant identity for the bordered Gram matrix:
`(gramBorderedMatrix v k j).det = (gramPrefixMatrix v k).det * ⟪v j, gramSchmidt ℝ v k⟫_ℝ`. -/
theorem det_gramBorderedMatrix (v : ℕ → E) (k j : ℕ) :
    (gramBorderedMatrix v k j).det =
      (gramPrefixMatrix v k).det * ⟪v j, gramSchmidt ℝ v k⟫_ℝ := by
  rw [gramBorderedMatrix_eq_mul_gramSchmidtUpperTri, Matrix.det_mul, det_gramSchmidtUpperTri,
    mul_one, Matrix.det_of_isLowerTriangular _ (gramBorderedLowerTri_isLowerTriangular v k j),
    Fin.prod_univ_castSucc, det_gramPrefixMatrix_eq_prod]
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp
  · simp

/-- Positivity of the `k × k` leading principal Gram determinant characterizes linear independence
of the first `k` vectors `fun a : Fin k ↦ v a`. -/
theorem det_gramPrefixMatrix_pos_iff_linearIndependent (v : ℕ → E) (k : ℕ) :
    0 < (gramPrefixMatrix v k).det ↔ LinearIndependent ℝ (fun a : Fin k ↦ v a) := by
  rw [← Matrix.det_gram_ne_zero_iff_linearIndependent (𝕜 := ℝ), ← gramPrefixMatrix_def]
  exact ⟨ne_of_gt, fun h ↦ lt_of_le_of_ne (det_gramPrefixMatrix_nonneg v k) h.symm⟩

/-- Under linear independence of the first `k` vectors of `v`, the squared norm of the `k`-th
Gram–Schmidt vector equals the ratio of consecutive principal Gram determinants. -/
theorem norm_gramSchmidt_sq_eq_det_div (v : ℕ → E) {k : ℕ}
    (hli : LinearIndependent ℝ (fun a : Fin k ↦ v a)) :
    ‖gramSchmidt ℝ v k‖ ^ 2 =
      (gramPrefixMatrix v (k + 1)).det / (gramPrefixMatrix v k).det := by
  have hpos : 0 < (gramPrefixMatrix v k).det :=
    (det_gramPrefixMatrix_pos_iff_linearIndependent v k).mpr hli
  rw [det_gramPrefixMatrix_succ, mul_div_cancel_left₀ _ hpos.ne']

/-- Under linear independence of the first `k` vectors of `v`, the inner product
`⟪v j, gramSchmidt ℝ v k⟫_ℝ` equals
`(gramBorderedMatrix v k j).det / (gramPrefixMatrix v k).det`. -/
theorem inner_gramSchmidt_eq_det_div (v : ℕ → E) {k : ℕ} (j : ℕ)
    (hli : LinearIndependent ℝ (fun a : Fin k ↦ v a)) :
    ⟪v j, gramSchmidt ℝ v k⟫_ℝ =
      (gramBorderedMatrix v k j).det / (gramPrefixMatrix v k).det := by
  have hpos : 0 < (gramPrefixMatrix v k).det :=
    (det_gramPrefixMatrix_pos_iff_linearIndependent v k).mpr hli
  rw [det_gramBorderedMatrix, mul_div_cancel_left₀ _ hpos.ne']

/-- Under linear independence of the first `k + 1` vectors of `v`, the `k`-th Gram–Schmidt
projection coefficient of `v j` equals
`(gramBorderedMatrix v k j).det / (gramPrefixMatrix v (k + 1)).det`. -/
theorem inner_div_norm_gramSchmidt_sq_eq_det_div (v : ℕ → E) {k : ℕ} (j : ℕ)
    (hli : LinearIndependent ℝ (fun a : Fin (k + 1) ↦ v a)) :
    ⟪gramSchmidt ℝ v k, v j⟫_ℝ / ‖gramSchmidt ℝ v k‖ ^ 2 =
      (gramBorderedMatrix v k j).det / (gramPrefixMatrix v (k + 1)).det := by
  have hli_k : LinearIndependent ℝ (fun a : Fin k ↦ v a) :=
    hli.comp (Fin.castLE (Nat.le_succ k)) (Fin.castLE_injective (Nat.le_succ k))
  have hpos_k : 0 < (gramPrefixMatrix v k).det :=
    (det_gramPrefixMatrix_pos_iff_linearIndependent v k).mpr hli_k
  rw [real_inner_comm, inner_gramSchmidt_eq_det_div v j hli_k,
    norm_gramSchmidt_sq_eq_det_div v hli_k, div_div_div_cancel_right₀ hpos_k.ne']

end Factorization

/-! ### Closed-Form Determinant Formula for Gram–Schmidt and Modal Inversion -/

section DeterminantGramSchmidt

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Closed-form Gram-determinant formula for the `j`-th Gram–Schmidt vector under linear
independence of the preceding prefix `fun a : Fin j ↦ v a`. -/
theorem gramSchmidt_eq_sub_sum_det_div (v : ℕ → E) {j : ℕ}
    (hli : LinearIndependent ℝ (fun a : Fin j ↦ v a)) :
    gramSchmidt ℝ v j =
      v j -
        ∑ k : Fin j,
          ((gramBorderedMatrix v k j).det / (gramPrefixMatrix v (k + 1)).det) •
            gramSchmidt ℝ v k := by
  rw [eq_sub_iff_add_eq]
  conv_rhs => rw [gramSchmidt_def'' ℝ v j]
  congr 1
  refine Finset.sum_nbij (fun k : Fin j ↦ (k : ℕ)) ?_ ?_ ?_ ?_
  · intro k _
    exact Finset.mem_Iio.mpr k.isLt
  · intro k₁ _ k₂ _ hk
    exact Fin.ext hk
  · intro m hm
    exact ⟨⟨m, Finset.mem_Iio.mp hm⟩, Finset.mem_univ _, rfl⟩
  · intro k _
    have hk_le : (k : ℕ) + 1 ≤ j := k.isLt
    have hli_k1 : LinearIndependent ℝ (fun a : Fin ((k : ℕ) + 1) ↦ v a) :=
      hli.comp (Fin.castLE hk_le) (Fin.castLE_injective hk_le)
    rw [← inner_div_norm_gramSchmidt_sq_eq_det_div v j hli_k1]
    simp

/-- Finite triangular modal reconstruction: under linear independence of `fun a : Fin l ↦ v a`,
`v l` decomposes into `gramSchmidt ℝ v l` plus the Gram-determinant linear combination of the
preceding orthogonal vectors. -/
theorem apply_eq_gramSchmidt_add_sum_det_div (v : ℕ → E) {l : ℕ}
    (hli : LinearIndependent ℝ (fun a : Fin l ↦ v a)) :
    v l =
      gramSchmidt ℝ v l +
        ∑ k : Fin l,
          ((gramBorderedMatrix v k l).det / (gramPrefixMatrix v (k + 1)).det) •
            gramSchmidt ℝ v k := by
  rw [gramSchmidt_eq_sub_sum_det_div v hli, sub_add_cancel]

end DeterminantGramSchmidt

/-! ### Unit-Anchor Centering Equivalence and Sharpness -/

section AnchorAugment

/-- Prepend an anchor vector `e₀` at index `0` to a sequence `w : ℕ → E`. -/
def anchorAugment {E : Type*} (e₀ : E) (w : ℕ → E) : ℕ → E
  | 0 => e₀
  | m + 1 => w m

theorem anchorAugment_def {E : Type*} (e₀ : E) (w : ℕ → E) (n : ℕ) :
    anchorAugment e₀ w n = Nat.casesOn n e₀ w := by
  cases n <;> rfl

@[simp, grind =]
theorem anchorAugment_zero {E : Type*} (e₀ : E) (w : ℕ → E) :
    anchorAugment e₀ w 0 = e₀ :=
  rfl

@[simp, grind =]
theorem anchorAugment_succ {E : Type*} (e₀ : E) (w : ℕ → E) (m : ℕ) :
    anchorAugment e₀ w (m + 1) = w m :=
  rfl

end AnchorAugment

section UnitAnchor

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Center a sequence `w : ℕ → E` orthogonally against an anchor `e₀` via
`m ↦ w m - ⟪e₀, w m⟫_ℝ • e₀`. -/
def anchorCenter (e₀ : E) (w : ℕ → E) : ℕ → E :=
  fun m ↦ w m - ⟪e₀, w m⟫_ℝ • e₀

theorem anchorCenter_def (e₀ : E) (w : ℕ → E) :
    anchorCenter e₀ w = fun m ↦ w m - ⟪e₀, w m⟫_ℝ • e₀ :=
  rfl

@[simp, grind =]
theorem anchorCenter_apply (e₀ : E) (w : ℕ → E) (m : ℕ) :
    anchorCenter e₀ w m = w m - ⟪e₀, w m⟫_ℝ • e₀ :=
  rfl

/-- For a unit vector `e₀` (`‖e₀‖ = 1`), every centered vector `anchorCenter e₀ w m` is orthogonal
to `e₀`. -/
theorem inner_anchorCenter_self_left {e₀ : E} (he₀ : ‖e₀‖ = 1) (w : ℕ → E) (m : ℕ) :
    ⟪e₀, anchorCenter e₀ w m⟫_ℝ = 0 := by
  rw [anchorCenter_apply, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    he₀, one_pow, mul_one, sub_self]

/-- Symmetric form of `inner_anchorCenter_self_left`: `⟪anchorCenter e₀ w m, e₀⟫_ℝ = 0` when
`‖e₀‖ = 1`. -/
theorem inner_anchorCenter_self_right {e₀ : E} (he₀ : ‖e₀‖ = 1) (w : ℕ → E) (m : ℕ) :
    ⟪anchorCenter e₀ w m, e₀⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_anchorCenter_self_left he₀]

private def natEquivOption : ℕ ≃ Option ℕ where
  toFun
    | 0 => none
    | m + 1 => some m
  invFun
    | none => 0
    | some m => m + 1
  left_inv n := by cases n <;> rfl
  right_inv o := by cases o <;> rfl

/-- Linear independence of the anchor-augmented sequence `anchorAugment e₀ w` is equivalent to
linear independence of `w` together with `e₀ ∉ Submodule.span ℝ (Set.range w)`. -/
theorem linearIndependent_anchorAugment_iff (e₀ : E) (w : ℕ → E) :
    LinearIndependent ℝ (anchorAugment e₀ w) ↔
      LinearIndependent ℝ w ∧ e₀ ∉ Submodule.span ℝ (Set.range w) := by
  have hcomp : anchorAugment e₀ w = (fun o : Option ℕ ↦ o.casesOn' e₀ w) ∘ natEquivOption := by
    ext n
    cases n <;> rfl
  rw [hcomp, linearIndependent_equiv natEquivOption, linearIndependent_option', and_comm]

/-- For a unit anchor `e₀` (`‖e₀‖ = 1`) and any indexed family `f : ι → E`, linear independence of
the centered family `fun i ↦ f i - ⟪e₀, f i⟫_ℝ • e₀` is equivalent to linear independence of `f`
together with `e₀ ∉ Submodule.span ℝ (Set.range f)`. -/
theorem linearIndependent_sub_inner_smul_iff {ι : Type*} {e₀ : E} (he₀ : ‖e₀‖ = 1) (f : ι → E) :
    LinearIndependent ℝ (fun i ↦ f i - ⟪e₀, f i⟫_ℝ • e₀) ↔
      LinearIndependent ℝ f ∧ e₀ ∉ Submodule.span ℝ (Set.range f) := by
  constructor
  · intro hcent
    refine ⟨?_, ?_⟩
    · rw [linearIndependent_iff'] at hcent ⊢
      intro s c hsum i hi
      have hinner : ∑ m ∈ s, c m * ⟪e₀, f m⟫_ℝ = 0 := by
        have h0 : ⟪e₀, ∑ m ∈ s, c m • f m⟫_ℝ = 0 := by rw [hsum, inner_zero_right]
        simpa [inner_sum, real_inner_smul_right] using h0
      have hcent_sum : ∑ m ∈ s, c m • (f m - ⟪e₀, f m⟫_ℝ • e₀) = 0 := by
        calc
          ∑ m ∈ s, c m • (f m - ⟪e₀, f m⟫_ℝ • e₀) =
              ∑ m ∈ s, c m • f m - (∑ m ∈ s, c m * ⟪e₀, f m⟫_ℝ) • e₀ := by
            simp [smul_sub, Finset.sum_sub_distrib, Finset.sum_smul, mul_smul]
          _ = 0 := by rw [hsum, hinner, zero_smul, sub_zero]
      exact hcent s c hcent_sum i hi
    · intro he₀_mem
      rw [Finsupp.mem_span_range_iff_exists_finsupp] at he₀_mem
      obtain ⟨c, hc⟩ := he₀_mem
      have hcent_sum : (c.sum fun m r ↦ r • (f m - ⟪e₀, f m⟫_ℝ • e₀)) = 0 := by
        have h1 :
            (c.sum fun m r ↦ r • (f m - ⟪e₀, f m⟫_ℝ • e₀)) =
              (c.sum fun m r ↦ r • f m) - (c.sum fun m r ↦ (r * ⟪e₀, f m⟫_ℝ) • e₀) := by
          simp [Finsupp.sum, smul_sub, Finset.sum_sub_distrib, mul_smul]
        have hinner : (c.sum fun m r ↦ r * ⟪e₀, f m⟫_ℝ) = 1 := by
          have h2 : ⟪e₀, c.sum fun m r ↦ r • f m⟫_ℝ = ⟪e₀, e₀⟫_ℝ := by rw [hc]
          simpa [Finsupp.sum, inner_sum, real_inner_smul_right, real_inner_self_eq_norm_sq,
            he₀] using h2
        have hsmul :
            (c.sum fun m r ↦ (r * ⟪e₀, f m⟫_ℝ) • e₀) =
              (c.sum fun m r ↦ r * ⟪e₀, f m⟫_ℝ) • e₀ := by
          simp [Finsupp.sum, Finset.sum_smul]
        rw [h1, hc, hsmul, hinner, one_smul, sub_self]
      have hc0 : c = 0 := linearIndependent_iff.mp hcent c hcent_sum
      rw [hc0, Finsupp.sum_zero_index] at hc
      simp [← hc] at he₀
  · rintro ⟨hf, he₀_notMem⟩
    rw [linearIndependent_iff'] at hf ⊢
    intro s c hsum i hi
    have hexpand :
        ∑ m ∈ s, c m • f m = (∑ m ∈ s, c m * ⟪e₀, f m⟫_ℝ) • e₀ := by
      have hsub : ∑ m ∈ s, c m • f m - (∑ m ∈ s, c m * ⟪e₀, f m⟫_ℝ) • e₀ = 0 := by
        simpa [smul_sub, Finset.sum_sub_distrib, Finset.sum_smul, mul_smul] using hsum
      exact sub_eq_zero.mp hsub
    have hcoeff_zero : ∑ m ∈ s, c m * ⟪e₀, f m⟫_ℝ = 0 := by
      by_contra hne
      apply he₀_notMem
      have he₀_eq : e₀ = (∑ m ∈ s, c m * ⟪e₀, f m⟫_ℝ)⁻¹ • ∑ m ∈ s, c m • f m := by
        rw [hexpand, inv_smul_smul₀ hne]
      rw [he₀_eq]
      exact Submodule.smul_mem _ _
        (Submodule.sum_mem _ fun m _ ↦ Submodule.smul_mem _ _ (subset_span ⟨m, rfl⟩))
    rw [hcoeff_zero, zero_smul] at hexpand
    exact hf s c hexpand i hi

/-- For a unit anchor `e₀` (`‖e₀‖ = 1`), linear independence of `anchorAugment e₀ w` is equivalent
to linear independence of the centered sequence `anchorCenter e₀ w`. -/
theorem linearIndependent_anchorAugment_iff_anchorCenter {e₀ : E} (he₀ : ‖e₀‖ = 1) (w : ℕ → E) :
    LinearIndependent ℝ (anchorAugment e₀ w) ↔
      LinearIndependent ℝ (anchorCenter e₀ w) := by
  rw [linearIndependent_anchorAugment_iff, anchorCenter_def,
    linearIndependent_sub_inner_smul_iff he₀]

/-- Finite prefix linear independence of `fun a : Fin (P + 1) ↦ anchorAugment e₀ w a` is equivalent
to linear independence of `fun m : Fin P ↦ w m` together with
`e₀ ∉ Submodule.span ℝ (Set.range fun m : Fin P ↦ w m)`. -/
theorem linearIndependent_anchorAugment_fin_iff (e₀ : E) (w : ℕ → E) (P : ℕ) :
    LinearIndependent ℝ (fun a : Fin (P + 1) ↦ anchorAugment e₀ w a) ↔
      LinearIndependent ℝ (fun m : Fin P ↦ w m) ∧
        e₀ ∉ Submodule.span ℝ (Set.range fun m : Fin P ↦ w m) := by
  constructor
  · intro hli
    refine ⟨hli.comp Fin.succ (Fin.succ_injective P), fun he₀_mem ↦ ?_⟩
    rw [mem_span_range_iff_exists_fun] at he₀_mem
    obtain ⟨c, hc⟩ := he₀_mem
    let d : Fin (P + 1) → ℝ := Fin.cons (-1) c
    have hd : ∑ a : Fin (P + 1), d a • anchorAugment e₀ w a = 0 := by
      rw [Fin.sum_univ_succ]
      simp [d, hc]
    have hd0 : d 0 = 0 := Fintype.linearIndependent_iff.mp hli d hd 0
    simp [d] at hd0
  · rintro ⟨hw, he₀_notMem⟩
    rw [Fintype.linearIndependent_iff]
    intro d hd
    simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, anchorAugment_zero,
      anchorAugment_succ] at hd
    have hd0 : d 0 = 0 := by
      by_contra hne
      apply he₀_notMem
      have h1 : d 0 • e₀ = -(∑ m : Fin P, d m.succ • w m) := eq_neg_of_add_eq_zero_left hd
      have he₀_eq : e₀ = (-d 0)⁻¹ • ∑ m : Fin P, d m.succ • w m := by
        calc
          e₀ = (d 0)⁻¹ • (d 0 • e₀) := (inv_smul_smul₀ hne e₀).symm
          _ = (-d 0)⁻¹ • ∑ m : Fin P, d m.succ • w m := by
            rw [h1, smul_neg, inv_neg, neg_smul]
      rw [he₀_eq]
      exact Submodule.smul_mem _ _
        (Submodule.sum_mem _ fun m _ ↦ Submodule.smul_mem _ _ (subset_span ⟨m, rfl⟩))
    have hrest : ∑ m : Fin P, d m.succ • w m = 0 := by simpa [hd0] using hd
    have hm : ∀ m : Fin P, d m.succ = 0 :=
      Fintype.linearIndependent_iff.mp hw (fun m ↦ d m.succ) hrest
    exact fun a ↦ Fin.cases hd0 hm a

/-- For a unit anchor `e₀` (`‖e₀‖ = 1`), finite prefix linear independence of
`fun a : Fin (P + 1) ↦ anchorAugment e₀ w a` is equivalent to linear independence of the centered
prefix `fun m : Fin P ↦ anchorCenter e₀ w m`. -/
theorem linearIndependent_anchorAugment_fin_iff_anchorCenter {e₀ : E} (he₀ : ‖e₀‖ = 1)
    (w : ℕ → E) (P : ℕ) :
    LinearIndependent ℝ (fun a : Fin (P + 1) ↦ anchorAugment e₀ w a) ↔
      LinearIndependent ℝ (fun m : Fin P ↦ anchorCenter e₀ w m) := by
  rw [linearIndependent_anchorAugment_fin_iff,
    ← linearIndependent_sub_inner_smul_iff he₀ (fun m : Fin P ↦ w m)]
  rfl

/-- At index `0`, Gram–Schmidt on `anchorAugment e₀ w` returns the anchor `e₀`. -/
@[simp]
theorem gramSchmidt_anchorAugment_zero (e₀ : E) (w : ℕ → E) :
    gramSchmidt ℝ (anchorAugment e₀ w) 0 = e₀ :=
  gramSchmidt_bot ℝ (anchorAugment e₀ w)

/-- Unit-anchor centering equivalence: for a unit vector `e₀` (`‖e₀‖ = 1`), the `(m + 1)`-st
Gram–Schmidt vector of `anchorAugment e₀ w` coincides unconditionally with the `m`-th Gram–Schmidt
vector of the centered sequence `anchorCenter e₀ w`. -/
theorem gramSchmidt_anchorAugment_succ {e₀ : E} (he₀ : ‖e₀‖ = 1) (w : ℕ → E) (m : ℕ) :
    gramSchmidt ℝ (anchorAugment e₀ w) (m + 1) = gramSchmidt ℝ (anchorCenter e₀ w) m := by
  refine Nat.strong_induction_on m fun m ih ↦ ?_
  rw [gramSchmidt_def, gramSchmidt_def, anchorAugment_succ, Nat.Iio_eq_range, Nat.Iio_eq_range,
    Finset.sum_range_succ']
  have h0 :
      (ℝ ∙ gramSchmidt ℝ (anchorAugment e₀ w) 0).starProjection (w m) = ⟪e₀, w m⟫_ℝ • e₀ := by
    simp [gramSchmidt_anchorAugment_zero, starProjection_singleton, he₀]
  rw [h0, add_comm, ← sub_sub, ← anchorCenter_apply]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k < m := Finset.mem_range.mp hk
  have horth : ⟪gramSchmidt ℝ (anchorCenter e₀ w) k, e₀⟫_ℝ = 0 := by
    have hgs := gramSchmidt_orthogonal ℝ (anchorAugment e₀ w) (Nat.succ_ne_zero k)
    rwa [ih k hkm, gramSchmidt_anchorAugment_zero] at hgs
  rw [ih k hkm, starProjection_singleton, starProjection_singleton, anchorCenter_apply,
    inner_sub_right, real_inner_smul_right, horth, mul_zero, sub_zero]

/-- For a unit anchor `e₀` (`‖e₀‖ = 1`), the `(k + 1) × (k + 1)` leading principal Gram determinant
of `anchorAugment e₀ w` equals the `k × k` leading principal Gram determinant of
`anchorCenter e₀ w`. -/
theorem det_gramPrefixMatrix_anchorAugment_succ {e₀ : E} (he₀ : ‖e₀‖ = 1) (w : ℕ → E) (k : ℕ) :
    (gramPrefixMatrix (anchorAugment e₀ w) (k + 1)).det =
      (gramPrefixMatrix (anchorCenter e₀ w) k).det := by
  rw [det_gramPrefixMatrix_eq_prod, det_gramPrefixMatrix_eq_prod, Fin.prod_univ_succ]
  simp [he₀, gramSchmidt_anchorAugment_succ he₀]

/-- For a unit anchor `e₀` (`‖e₀‖ = 1`), the `(k + 2) × (k + 2)` bordered Gram determinant
`(gramBorderedMatrix (anchorAugment e₀ w) (k + 1) (j + 1)).det` equals the `(k + 1) × (k + 1)`
centered bordered Gram determinant `(gramBorderedMatrix (anchorCenter e₀ w) k j).det`. -/
theorem det_gramBorderedMatrix_anchorAugment_succ {e₀ : E} (he₀ : ‖e₀‖ = 1)
    (w : ℕ → E) (k j : ℕ) :
    (gramBorderedMatrix (anchorAugment e₀ w) (k + 1) (j + 1)).det =
      (gramBorderedMatrix (anchorCenter e₀ w) k j).det := by
  rw [det_gramBorderedMatrix, det_gramBorderedMatrix,
    det_gramPrefixMatrix_anchorAugment_succ he₀, anchorAugment_succ,
    gramSchmidt_anchorAugment_succ he₀]
  congr 1
  have horth : ⟪e₀, gramSchmidt ℝ (anchorCenter e₀ w) k⟫_ℝ = 0 := by
    have hgs := gramSchmidt_orthogonal ℝ (anchorAugment e₀ w) (Nat.zero_ne_add_one k)
    rwa [gramSchmidt_anchorAugment_zero, gramSchmidt_anchorAugment_succ he₀] at hgs
  rw [anchorCenter_apply, inner_sub_left, real_inner_smul_left, horth, mul_zero, sub_zero]

/-- Centered Gram-determinant formula for the `(j + 1)`-st Gram–Schmidt vector of
`anchorAugment e₀ w` under unit-norm `‖e₀‖ = 1` and prefix linear independence of
`fun a : Fin (j + 1) ↦ anchorAugment e₀ w a`. -/
theorem gramSchmidt_anchorAugment_succ_eq_sub_sum_det_div {e₀ : E} (he₀ : ‖e₀‖ = 1)
    (w : ℕ → E) {j : ℕ}
    (hli : LinearIndependent ℝ (fun a : Fin (j + 1) ↦ anchorAugment e₀ w a)) :
    gramSchmidt ℝ (anchorAugment e₀ w) (j + 1) =
      anchorCenter e₀ w j -
        ∑ k : Fin j,
          ((gramBorderedMatrix (anchorCenter e₀ w) k j).det /
              (gramPrefixMatrix (anchorCenter e₀ w) (k + 1)).det) •
            gramSchmidt ℝ (anchorCenter e₀ w) k := by
  have hli' : LinearIndependent ℝ (fun m : Fin j ↦ anchorCenter e₀ w m) :=
    (linearIndependent_anchorAugment_fin_iff_anchorCenter he₀ w j).mp hli
  rw [gramSchmidt_anchorAugment_succ he₀, gramSchmidt_eq_sub_sum_det_div (anchorCenter e₀ w) hli']

/-- Recursive form of `gramSchmidt_anchorAugment_succ_eq_sub_sum_det_div` expressing the
`(j + 1)`-st Gram–Schmidt vector of `anchorAugment e₀ w` in terms of the preceding augmented
Gram–Schmidt vectors `gramSchmidt ℝ (anchorAugment e₀ w) (k + 1)`. -/
theorem gramSchmidt_anchorAugment_succ_eq_sub_sum_det_div_anchorAugment {e₀ : E} (he₀ : ‖e₀‖ = 1)
    (w : ℕ → E) {j : ℕ}
    (hli : LinearIndependent ℝ (fun a : Fin (j + 1) ↦ anchorAugment e₀ w a)) :
    gramSchmidt ℝ (anchorAugment e₀ w) (j + 1) =
      anchorCenter e₀ w j -
        ∑ k : Fin j,
          ((gramBorderedMatrix (anchorCenter e₀ w) k j).det /
              (gramPrefixMatrix (anchorCenter e₀ w) (k + 1)).det) •
            gramSchmidt ℝ (anchorAugment e₀ w) (k + 1) := by
  rw [gramSchmidt_anchorAugment_succ_eq_sub_sum_det_div he₀ w hli]
  simp_rw [gramSchmidt_anchorAugment_succ he₀]

end UnitAnchor

/-! ### Sharpness of Joint Linear Independence with the Unit Anchor -/

section Counterexample

/-- Sharpness of the `e₀ ∉ span(w)` hypothesis in unit-anchor orthogonalization: in
`EuclideanSpace ℝ (Fin 3)`, there exist a unit vector `e₀` and a linearly independent pair
`w : Fin 2 → EuclideanSpace ℝ (Fin 3)` such that neither `w 0` nor `w 1` lies in `ℝ ∙ e₀` and the
first centered Gram determinant `(gramPrefixMatrix (anchorCenter e₀ (extendFinZero w)) 1).det` is
strictly positive, yet `e₀ ∈ span {w 0, w 1}`, causing
`gramSchmidt ℝ (anchorAugment e₀ (extendFinZero w)) 2 = 0` and linear dependence of the augmented
triple. -/
theorem exists_unit_anchor_counterexample :
    ∃ (e₀ : EuclideanSpace ℝ (Fin 3)) (w : Fin 2 → EuclideanSpace ℝ (Fin 3)),
      ‖e₀‖ = 1 ∧
        LinearIndependent ℝ w ∧
        (∀ i : Fin 2, w i ∉ Submodule.span ℝ ({e₀} : Set (EuclideanSpace ℝ (Fin 3)))) ∧
        0 < (gramPrefixMatrix (anchorCenter e₀ (extendFinZero w)) 1).det ∧
        gramSchmidt ℝ (anchorAugment e₀ (extendFinZero w)) 2 = 0 ∧
        ¬LinearIndependent ℝ (fun a : Fin 3 ↦ anchorAugment e₀ (extendFinZero w) a) := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  let w : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![e₁, e₀ + e₁]
  have he₀ : ‖e₀‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).1 0
  have he₁ : ‖e₁‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).1 1
  have he₀₁ : ⟪e₀, e₁⟫_ℝ = 0 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).2 (by decide : (0 : Fin 3) ≠ 1)
  have hw_li : LinearIndependent ℝ w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 : (∑ j : Fin 2, c j • w j) 0 = 0 := by rw [hc]; rfl
    have h1 : (∑ j : Fin 2, c j • w j) 1 = 0 := by rw [hc]; rfl
    simp [Fin.sum_univ_two, w, e₀, e₁] at h0 h1
    fin_cases i <;> dsimp <;> linarith
  have hw_not_span :
      ∀ i : Fin 2, w i ∉ Submodule.span ℝ ({e₀} : Set (EuclideanSpace ℝ (Fin 3))) := by
    intro i hmem
    rw [Submodule.mem_span_singleton] at hmem
    obtain ⟨r, hr⟩ := hmem
    have hcoord := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hr
    fin_cases i <;> simp [w, e₀, e₁] at hcoord
  have hcent0 : anchorCenter e₀ (extendFinZero w) 0 = e₁ := by
    have h0 : extendFinZero w 0 = e₁ := extendFinZero_coe w 0
    rw [anchorCenter_apply, h0, he₀₁, zero_smul, sub_zero]
  have hcent1 : anchorCenter e₀ (extendFinZero w) 1 = e₁ := by
    have h1 : extendFinZero w 1 = e₀ + e₁ := extendFinZero_coe w 1
    rw [anchorCenter_apply, h1, inner_add_right, real_inner_self_eq_norm_sq, he₀, he₀₁]
    simp
  have hdet1 : 0 < (gramPrefixMatrix (anchorCenter e₀ (extendFinZero w)) 1).det := by
    rw [Matrix.det_fin_one, gramPrefixMatrix_apply, Fin.val_zero, hcent0,
      real_inner_self_eq_norm_sq, he₁]
    norm_num
  have hgs2 : gramSchmidt ℝ (anchorAugment e₀ (extendFinZero w)) 2 = 0 := by
    have hgs0 : gramSchmidt ℝ (anchorCenter e₀ (extendFinZero w)) 0 = e₁ :=
      (gramSchmidt_bot ℝ (anchorCenter e₀ (extendFinZero w))).trans hcent0
    rw [gramSchmidt_anchorAugment_succ he₀ (extendFinZero w) 1, gramSchmidt_def, Nat.Iio_eq_range,
      Finset.sum_range_one, hgs0, hcent1, starProjection_singleton, real_inner_self_eq_norm_sq,
      he₁]
    simp
  have hnot_li :
      ¬LinearIndependent ℝ (fun a : Fin 3 ↦ anchorAugment e₀ (extendFinZero w) a) := by
    intro hli3
    have hpos3 : 0 < (gramPrefixMatrix (anchorAugment e₀ (extendFinZero w)) 3).det :=
      (det_gramPrefixMatrix_pos_iff_linearIndependent _ 3).mpr hli3
    rw [det_gramPrefixMatrix_succ, hgs2, norm_zero] at hpos3
    norm_num at hpos3
  exact ⟨e₀, w, he₀, hw_li, hw_not_span, hdet1, hgs2, hnot_li⟩

end Counterexample

end InnerProductSpace
