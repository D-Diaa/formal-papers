module

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation

import PaperLib.Probability.RandomMatrix.RandomRoundingNet

/-!
# Almost Orthogonal Vector Tuples

This module formalizes `ν`-almost orthogonal tuples of vectors in `EuclideanSpace ℝ (Fin n)`,
defined via the extreme singular values of their column-normalized matrix.

## Main declarations

* `Matrix.colNormalizedMatrix`: the `n × l` matrix whose `j`-th column is `‖v j‖⁻¹ • v j`,
  together with its entrywise, column, Gram-entry, and Euclidean linear-map API.
* `Matrix.IsAlmostOrthogonal`: predicate stating that all vectors in a tuple are nonzero and
  the singular values of its column-normalized matrix lie in `[1 - ν, 1 + ν]`.
* `Matrix.isAlmostOrthogonal_iff_norm_bounds`, `Matrix.isAlmostOrthogonal_iff_gram_bounds`:
  equivalence of `ν`-almost orthogonality with two-sided Euclidean norm bounds and Gram quadratic
  form bounds on the column-normalized matrix.
* `Matrix.IsAlmostOrthogonal.norm_linearComb_bounds`,
  `Matrix.IsAlmostOrthogonal.norm_linearComb_le_mul_max`,
  `Matrix.IsAlmostOrthogonal.le_norm_linearComb_mul_min`: norm-equivalence inequalities for
  arbitrary linear combinations of a `ν`-almost orthogonal tuple.
* `Matrix.IsAlmostOrthogonal.mono`, `Matrix.IsAlmostOrthogonal.of_orthonormal`,
  `Matrix.isAlmostOrthogonal_zero_iff_orthonormal_normalized`,
  `Matrix.IsAlmostOrthogonal.linearIndependent`, `Matrix.IsAlmostOrthogonal.card_le_dim`,
  `Matrix.IsAlmostOrthogonal.comp_embedding`, `Matrix.IsAlmostOrthogonal.smul_nonzero`:
  structural properties of almost orthogonal tuples.
* `Matrix.exists_isAlmostOrthogonal_nonorthonormal_witness`,
  `Matrix.not_isAlmostOrthogonal_collinear`: concrete positive and negative witnesses.

## Implementation notes

All proofs in this module use only standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Matrix

open scoped InnerProductSpace

/-! ### Column-Normalized Matrix -/

/-- Given a tuple `v : Fin l → EuclideanSpace ℝ (Fin n)`, `colNormalizedMatrix v` is the `n × l`
real matrix whose `j`-th column is `‖v j‖⁻¹ • v j`. -/
noncomputable def colNormalizedMatrix {n l : ℕ} (v : Fin l → EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin l) ℝ :=
  Matrix.of fun i j ↦ (‖v j‖)⁻¹ * (v j).ofLp i

/-- Definitional expansion of `Matrix.colNormalizedMatrix`. -/
theorem colNormalizedMatrix_def {n l : ℕ} (v : Fin l → EuclideanSpace ℝ (Fin n)) :
    colNormalizedMatrix v = Matrix.of fun i j ↦ (‖v j‖)⁻¹ * (v j).ofLp i := by rfl

/-- Entrywise formula for `Matrix.colNormalizedMatrix`. -/
@[simp, grind =]
theorem colNormalizedMatrix_apply {n l : ℕ} (v : Fin l → EuclideanSpace ℝ (Fin n))
    (i : Fin n) (j : Fin l) :
    colNormalizedMatrix v i j = (‖v j‖)⁻¹ * (v j).ofLp i := by rfl

/-- The `j`-th column of `colNormalizedMatrix v` as a vector in `EuclideanSpace ℝ (Fin n)` is
`‖v j‖⁻¹ • v j`. -/
theorem colNormalizedMatrix_col {n l : ℕ} (v : Fin l → EuclideanSpace ℝ (Fin n)) (j : Fin l) :
    (WithLp.toLp 2 ((colNormalizedMatrix v).col j) : EuclideanSpace ℝ (Fin n)) =
      (‖v j‖)⁻¹ • v j := by
  ext i
  simp [Matrix.col_apply]

/-- Every nonzero vector in `v` produces a unit-norm column in `colNormalizedMatrix v`. -/
theorem norm_col_colNormalizedMatrix {n l : ℕ} {v : Fin l → EuclideanSpace ℝ (Fin n)} {j : Fin l}
    (hv : v j ≠ 0) :
    ‖(WithLp.toLp 2 ((colNormalizedMatrix v).col j) : EuclideanSpace ℝ (Fin n))‖ = 1 := by
  rw [colNormalizedMatrix_col, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr
    (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

/-- Action of `(colNormalizedMatrix v).toEuclideanLin` on a coefficient vector `θ`. -/
theorem colNormalizedMatrix_toEuclideanLin_apply {n l : ℕ}
    (v : Fin l → EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin l)) :
    (colNormalizedMatrix v).toEuclideanLin θ = ∑ j : Fin l, (θ.ofLp j / ‖v j‖) • v j := by
  ext i
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    colNormalizedMatrix_apply, WithLp.ofLp_toLp, WithLp.ofLp_sum, WithLp.ofLp_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Applying `(colNormalizedMatrix v).toEuclideanLin` to the `j`-th standard basis vector yields
the normalized `j`-th column `‖v j‖⁻¹ • v j`. -/
theorem colNormalizedMatrix_toEuclideanLin_single {n l : ℕ}
    (v : Fin l → EuclideanSpace ℝ (Fin n)) (j : Fin l) :
    (colNormalizedMatrix v).toEuclideanLin (EuclideanSpace.single j (1 : ℝ)) =
      (‖v j‖)⁻¹ • v j := by
  rw [colNormalizedMatrix_toEuclideanLin_apply]
  rw [Finset.sum_eq_single j]
  · simp [EuclideanSpace.single, div_eq_mul_inv]
  · intro k _ hkj
    simp [EuclideanSpace.single, hkj]
  · intro hj
    exact False.elim (hj (Finset.mem_univ j))

/-- Entries of the normalized Gram matrix `(colNormalizedMatrix v)ᵀ * colNormalizedMatrix v`. -/
theorem colNormalizedMatrix_transpose_mul_self_apply {n l : ℕ}
    (v : Fin l → EuclideanSpace ℝ (Fin n)) (j k : Fin l) :
    ((colNormalizedMatrix v)ᵀ * colNormalizedMatrix v) j k =
      (‖v j‖)⁻¹ * (‖v k‖)⁻¹ * ⟪v j, v k⟫_ℝ := by
  rw [Matrix.mul_apply, PiLp.inner_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.transpose_apply, colNormalizedMatrix_apply, RCLike.inner_apply,
    conj_trivial]
  ring

/-- Diagonal entries of the normalized Gram matrix are `1` at nonzero vectors. -/
theorem colNormalizedMatrix_transpose_mul_self_diag {n l : ℕ}
    {v : Fin l → EuclideanSpace ℝ (Fin n)} {j : Fin l} (hv : v j ≠ 0) :
    ((colNormalizedMatrix v)ᵀ * colNormalizedMatrix v) j j = 1 := by
  rw [colNormalizedMatrix_transpose_mul_self_apply, real_inner_self_eq_norm_sq]
  have hne : ‖v j‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  field_simp [hne]

private theorem inner_transpose_mul_self_toEuclideanLin {n l : ℕ}
    (W : Matrix (Fin n) (Fin l) ℝ) (θ : EuclideanSpace ℝ (Fin l)) :
    ⟪θ, (Wᵀ * W).toEuclideanLin θ⟫_ℝ = ‖W.toEuclideanLin θ‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_right,
    ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  congr 1
  simp [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]

private theorem inner_single_single {l : ℕ} (i j : Fin l) :
    ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)⟫_ℝ =
      if i = j then 1 else 0 := by
  rw [PiLp.inner_apply]
  split_ifs with h
  · subst h
    rw [Finset.sum_eq_single i]
    · simp [EuclideanSpace.single]
    · intro k _ hki
      simp [EuclideanSpace.single, hki]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  · refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hki : k = i
    · subst hki
      simp [EuclideanSpace.single, h]
    · simp [EuclideanSpace.single, hki]

/-! ### Almost Orthogonal Tuples -/

/-- A tuple `v : Fin l → EuclideanSpace ℝ (Fin n)` is `ν`-almost orthogonal if all vectors are
nonzero and the singular values of its column-normalized matrix lie in `[1 - ν, 1 + ν]`. -/
def IsAlmostOrthogonal {n l : ℕ} (ν : ℝ) (v : Fin l → EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ j, v j ≠ 0) ∧
    (1 ≤ l → 1 - ν ≤ (colNormalizedMatrix v).singularValue (l - 1)) ∧
    (colNormalizedMatrix v).singularValue 0 ≤ 1 + ν

/-- Definitional expansion of `Matrix.IsAlmostOrthogonal`. -/
theorem isAlmostOrthogonal_def {n l : ℕ} (ν : ℝ) (v : Fin l → EuclideanSpace ℝ (Fin n)) :
    IsAlmostOrthogonal ν v ↔
      (∀ j, v j ≠ 0) ∧
        (1 ≤ l → 1 - ν ≤ (colNormalizedMatrix v).singularValue (l - 1)) ∧
        (colNormalizedMatrix v).singularValue 0 ≤ 1 + ν := Iff.rfl

/-- Characterization of `Matrix.IsAlmostOrthogonal`. -/
@[simp, grind =]
theorem isAlmostOrthogonal_iff {n l : ℕ} {ν : ℝ} {v : Fin l → EuclideanSpace ℝ (Fin n)} :
    IsAlmostOrthogonal ν v ↔
      (∀ j, v j ≠ 0) ∧
        (1 ≤ l → 1 - ν ≤ (colNormalizedMatrix v).singularValue (l - 1)) ∧
        (colNormalizedMatrix v).singularValue 0 ≤ 1 + ν := Iff.rfl

/-- Every vector in an almost orthogonal tuple is nonzero. -/
theorem IsAlmostOrthogonal.ne_zero {n l : ℕ} {ν : ℝ} {v : Fin l → EuclideanSpace ℝ (Fin n)}
    (hv : IsAlmostOrthogonal ν v) (j : Fin l) : v j ≠ 0 :=
  (isAlmostOrthogonal_iff.mp hv).1 j

/-- Every vector in an almost orthogonal tuple has positive norm. -/
theorem IsAlmostOrthogonal.norm_pos {n l : ℕ} {ν : ℝ} {v : Fin l → EuclideanSpace ℝ (Fin n)}
    (hv : IsAlmostOrthogonal ν v) (j : Fin l) : 0 < ‖v j‖ :=
  norm_pos_iff.mpr (hv.ne_zero j)

/-- Smallest singular value lower bound for a nonempty almost orthogonal tuple. -/
theorem IsAlmostOrthogonal.singularValue_ge {n l : ℕ} {ν : ℝ}
    {v : Fin l → EuclideanSpace ℝ (Fin n)} (hv : IsAlmostOrthogonal ν v) (hl : 1 ≤ l) :
    1 - ν ≤ (colNormalizedMatrix v).singularValue (l - 1) :=
  (isAlmostOrthogonal_iff.mp hv).2.1 hl

/-- Largest singular value upper bound for an almost orthogonal tuple. -/
theorem IsAlmostOrthogonal.singularValue_zero_le {n l : ℕ} {ν : ℝ}
    {v : Fin l → EuclideanSpace ℝ (Fin n)} (hv : IsAlmostOrthogonal ν v) :
    (colNormalizedMatrix v).singularValue 0 ≤ 1 + ν :=
  (isAlmostOrthogonal_iff.mp hv).2.2

/-- Spectral norm upper bound for the column-normalized matrix of an almost orthogonal tuple. -/
theorem IsAlmostOrthogonal.spectralNorm_le {n l : ℕ} {ν : ℝ}
    {v : Fin l → EuclideanSpace ℝ (Fin n)} (hv : IsAlmostOrthogonal ν v) :
    spectralNorm (colNormalizedMatrix v) ≤ 1 + ν := by
  rw [← Matrix.singularValue_zero_eq_spectralNorm]
  exact hv.singularValue_zero_le

/-- The parameter `ν` of any almost orthogonal tuple satisfies `0 ≤ 1 + ν`. -/
theorem IsAlmostOrthogonal.one_add_nonneg {n l : ℕ} {ν : ℝ}
    {v : Fin l → EuclideanSpace ℝ (Fin n)} (hv : IsAlmostOrthogonal ν v) :
    0 ≤ 1 + ν :=
  le_trans (Matrix.singularValue_nonneg _ 0) hv.singularValue_zero_le

/-- Any nonempty `ν`-almost orthogonal tuple satisfies `0 ≤ ν`. -/
theorem IsAlmostOrthogonal.nonneg {n l : ℕ} {ν : ℝ}
    {v : Fin l → EuclideanSpace ℝ (Fin n)} (hl : 1 ≤ l) (hv : IsAlmostOrthogonal ν v) :
    0 ≤ ν := by
  have hlow : 1 - ν ≤ (colNormalizedMatrix v).singularValue (l - 1) := hv.singularValue_ge hl
  have hmono : (colNormalizedMatrix v).singularValue (l - 1) ≤
      (colNormalizedMatrix v).singularValue 0 :=
    Matrix.singularValue_antitone _ (Nat.zero_le _)
  have hup : (colNormalizedMatrix v).singularValue 0 ≤ 1 + ν := hv.singularValue_zero_le
  linarith

/-- Every singular value of index `k < l` of a `ν`-almost orthogonal tuple lies in
`[1 - ν, 1 + ν]`. -/
theorem IsAlmostOrthogonal.singularValue_mem_Icc {n l : ℕ} {ν : ℝ}
    {v : Fin l → EuclideanSpace ℝ (Fin n)} (hv : IsAlmostOrthogonal ν v) {k : ℕ} (hk : k < l) :
    1 - ν ≤ (colNormalizedMatrix v).singularValue k ∧
      (colNormalizedMatrix v).singularValue k ≤ 1 + ν := by
  have hl : 1 ≤ l := by omega
  have hkl : k ≤ l - 1 := by omega
  refine ⟨le_trans (hv.singularValue_ge hl) (Matrix.singularValue_antitone _ hkl),
    le_trans (Matrix.singularValue_antitone _ (Nat.zero_le k)) hv.singularValue_zero_le⟩

/-! ### Norm-Equivalence and Quadratic Characterizations -/

/-- Upper Euclidean norm bound for the column-normalized matrix of a `ν`-almost orthogonal
tuple. -/
theorem IsAlmostOrthogonal.norm_toEuclideanLin_le {n l : ℕ} {ν : ℝ}
    {v : Fin l → EuclideanSpace ℝ (Fin n)} (hv : IsAlmostOrthogonal ν v)
    (θ : EuclideanSpace ℝ (Fin l)) :
    ‖(colNormalizedMatrix v).toEuclideanLin θ‖ ≤ (1 + ν) * ‖θ‖ := by
  calc
    ‖(colNormalizedMatrix v).toEuclideanLin θ‖
      ≤ spectralNorm (colNormalizedMatrix v) * ‖θ‖ :=
        Matrix.norm_toEuclideanLin_le_spectralNorm _ θ
    _ ≤ (1 + ν) * ‖θ‖ :=
        mul_le_mul_of_nonneg_right hv.spectralNorm_le (norm_nonneg θ)

/-- Lower Euclidean norm bound for the column-normalized matrix of a `ν`-almost orthogonal
tuple. -/
theorem IsAlmostOrthogonal.le_norm_toEuclideanLin {n l : ℕ} {ν : ℝ}
    {v : Fin l → EuclideanSpace ℝ (Fin n)} (hv : IsAlmostOrthogonal ν v)
    (θ : EuclideanSpace ℝ (Fin l)) :
    (1 - ν) * ‖θ‖ ≤ ‖(colNormalizedMatrix v).toEuclideanLin θ‖ := by
  by_cases hl : 1 ≤ l
  · calc
      (1 - ν) * ‖θ‖
        ≤ (colNormalizedMatrix v).singularValue (l - 1) * ‖θ‖ :=
          mul_le_mul_of_nonneg_right (hv.singularValue_ge hl) (norm_nonneg θ)
      _ ≤ ‖(colNormalizedMatrix v).toEuclideanLin θ‖ :=
          Matrix.singularValue_min_mul_norm_le_norm_apply hl _ θ
  · have hl0 : l = 0 := by omega
    subst hl0
    have hθ : θ = 0 := Subsingleton.elim θ 0
    simp [hθ]

/-- Two-sided Euclidean norm-equivalence characterization of `ν`-almost orthogonality for
nonempty tuples (`1 ≤ l`). -/
theorem isAlmostOrthogonal_iff_norm_bounds {n l : ℕ} (hl : 1 ≤ l) {ν : ℝ}
    {v : Fin l → EuclideanSpace ℝ (Fin n)} :
    IsAlmostOrthogonal ν v ↔
      (∀ j, v j ≠ 0) ∧
        ∀ θ : EuclideanSpace ℝ (Fin l),
          (1 - ν) * ‖θ‖ ≤ ‖(colNormalizedMatrix v).toEuclideanLin θ‖ ∧
            ‖(colNormalizedMatrix v).toEuclideanLin θ‖ ≤ (1 + ν) * ‖θ‖ := by
  refine ⟨fun hv ↦ ⟨hv.ne_zero, fun θ ↦ ⟨hv.le_norm_toEuclideanLin θ,
    hv.norm_toEuclideanLin_le θ⟩⟩, ?_⟩
  rintro ⟨hne, hbounds⟩
  rw [isAlmostOrthogonal_iff]
  have hfin : l - 1 < Module.finrank ℝ (EuclideanSpace ℝ (Fin l)) := by
    rw [finrank_euclideanSpace_fin]
    omega
  let W := colNormalizedMatrix v
  let idx : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin l))) := ⟨l - 1, hfin⟩
  let x : EuclideanSpace ℝ (Fin l) := W.toEuclideanLin.rightSingularBasis idx
  have hxnorm : ‖x‖ = 1 := W.toEuclideanLin.rightSingularBasis.orthonormal.1 idx
  have hxapply : ‖W.toEuclideanLin x‖ = W.singularValue (l - 1) := by
    rw [Matrix.singularValue_def]
    simp [x, idx]
  have hlow : 1 - ν ≤ W.singularValue (l - 1) := by
    have h1 := (hbounds x).1
    rw [hxnorm, mul_one, hxapply] at h1
    exact h1
  have h1ν : 0 ≤ 1 + ν := by
    have h2 := (hbounds x).2
    rw [hxnorm, mul_one] at h2
    exact le_trans (norm_nonneg _) h2
  have hup : W.singularValue 0 ≤ 1 + ν := by
    rw [Matrix.singularValue_zero_eq_spectralNorm, Matrix.spectralNorm_le_iff h1ν]
    exact fun θ ↦ (hbounds θ).2
  exact ⟨hne, fun _ ↦ hlow, hup⟩

/-- Quadratic (normalized Gram matrix) characterization of `ν`-almost orthogonality for
nonempty tuples (`1 ≤ l`) with `ν ≤ 1`. -/
theorem isAlmostOrthogonal_iff_gram_bounds {n l : ℕ} (hl : 1 ≤ l) {ν : ℝ} (hν : ν ≤ 1)
    {v : Fin l → EuclideanSpace ℝ (Fin n)} :
    IsAlmostOrthogonal ν v ↔
      (∀ j, v j ≠ 0) ∧
        ∀ θ : EuclideanSpace ℝ (Fin l),
          (1 - ν) ^ 2 * ‖θ‖ ^ 2 ≤
              ⟪θ, ((colNormalizedMatrix v)ᵀ * colNormalizedMatrix v).toEuclideanLin θ⟫_ℝ ∧
            ⟪θ, ((colNormalizedMatrix v)ᵀ * colNormalizedMatrix v).toEuclideanLin θ⟫_ℝ ≤
              (1 + ν) ^ 2 * ‖θ‖ ^ 2 := by
  rw [isAlmostOrthogonal_iff_norm_bounds hl]
  refine ⟨?_, ?_⟩
  · rintro ⟨hne, hb⟩
    refine ⟨hne, fun θ ↦ ?_⟩
    rw [inner_transpose_mul_self_toEuclideanLin]
    have h1ν : 0 ≤ 1 - ν := by linarith
    obtain ⟨hlo, hhi⟩ := hb θ
    refine ⟨?_, ?_⟩
    · have hmul : ((1 - ν) * ‖θ‖) ^ 2 ≤ ‖(colNormalizedMatrix v).toEuclideanLin θ‖ ^ 2 :=
        sq_le_sq' (by
          nlinarith [norm_nonneg θ, norm_nonneg ((colNormalizedMatrix v).toEuclideanLin θ)]) hlo
      linarith [mul_pow (1 - ν) ‖θ‖ 2]
    · have hmul : ‖(colNormalizedMatrix v).toEuclideanLin θ‖ ^ 2 ≤ ((1 + ν) * ‖θ‖) ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg ((colNormalizedMatrix v).toEuclideanLin θ)]) hhi
      linarith [mul_pow (1 + ν) ‖θ‖ 2]
  · rintro ⟨hne, hb⟩
    have h0 : 0 ≤ ν := by
      let e0 : EuclideanSpace ℝ (Fin l) := EuclideanSpace.single ⟨0, hl⟩ 1
      have he0 : ‖e0‖ = 1 := by simp [e0]
      obtain ⟨hlo, hhi⟩ := hb e0
      rw [he0, one_pow, mul_one] at hlo hhi
      nlinarith
    have h1m : 0 ≤ 1 - ν := by linarith
    have h1p : 0 ≤ 1 + ν := by linarith
    refine ⟨hne, fun θ ↦ ?_⟩
    obtain ⟨hlo, hhi⟩ := hb θ
    rw [inner_transpose_mul_self_toEuclideanLin] at hlo hhi
    refine ⟨?_, ?_⟩
    · have hsq : ((1 - ν) * ‖θ‖) ^ 2 ≤ ‖(colNormalizedMatrix v).toEuclideanLin θ‖ ^ 2 := by
        linarith [mul_pow (1 - ν) ‖θ‖ 2]
      nlinarith [norm_nonneg θ, norm_nonneg ((colNormalizedMatrix v).toEuclideanLin θ)]
    · have hsq : ‖(colNormalizedMatrix v).toEuclideanLin θ‖ ^ 2 ≤ ((1 + ν) * ‖θ‖) ^ 2 := by
        linarith [mul_pow (1 + ν) ‖θ‖ 2]
      nlinarith [mul_nonneg h1p (norm_nonneg θ),
        norm_nonneg ((colNormalizedMatrix v).toEuclideanLin θ)]

/-- Two-sided norm equivalence for arbitrary real linear combinations of a `ν`-almost orthogonal
tuple, weighted by the Euclidean norms of its vectors. -/
theorem IsAlmostOrthogonal.norm_linearComb_bounds {n l : ℕ} {ν : ℝ}
    {v : Fin l → EuclideanSpace ℝ (Fin n)} (hv : IsAlmostOrthogonal ν v) (θ : Fin l → ℝ) :
    (1 - ν) * Real.sqrt (∑ j : Fin l, (θ j * ‖v j‖) ^ 2) ≤ ‖∑ j : Fin l, θ j • v j‖ ∧
      ‖∑ j : Fin l, θ j • v j‖ ≤ (1 + ν) * Real.sqrt (∑ j : Fin l, (θ j * ‖v j‖) ^ 2) := by
  let η : EuclideanSpace ℝ (Fin l) := WithLp.toLp 2 fun j ↦ θ j * ‖v j‖
  have hηnorm : ‖η‖ = Real.sqrt (∑ j : Fin l, (θ j * ‖v j‖) ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [η, Real.norm_eq_abs, mul_pow]
  have hηapply : (colNormalizedMatrix v).toEuclideanLin η = ∑ j : Fin l, θ j • v j := by
    rw [colNormalizedMatrix_toEuclideanLin_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hne : ‖v j‖ ≠ 0 := norm_ne_zero_iff.mpr (hv.ne_zero j)
    simp [η, mul_div_cancel_right₀ _ hne]
  rw [← hηnorm, ← hηapply]
  exact ⟨hv.le_norm_toEuclideanLin η, hv.norm_toEuclideanLin_le η⟩

/-- Upper norm bound for linear combinations of a `ν`-almost orthogonal tuple with uniform column
norm upper bound `M`. -/
theorem IsAlmostOrthogonal.norm_linearComb_le_mul_max {n l : ℕ} {ν M : ℝ}
    {v : Fin l → EuclideanSpace ℝ (Fin n)} (hv : IsAlmostOrthogonal ν v)
    (hM : ∀ j, ‖v j‖ ≤ M) (θ : EuclideanSpace ℝ (Fin l)) :
    ‖∑ j : Fin l, θ.ofLp j • v j‖ ≤ (1 + ν) * M * ‖θ‖ := by
  by_cases hl : 1 ≤ l
  · have hMnonneg : 0 ≤ M := le_trans (norm_nonneg _) (hM ⟨0, hl⟩)
    have h1p : 0 ≤ 1 + ν := hv.one_add_nonneg
    have hsum : ∑ j : Fin l, (θ.ofLp j * ‖v j‖) ^ 2 ≤ M ^ 2 * ∑ j : Fin l, ‖θ.ofLp j‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hvsq : ‖v j‖ ^ 2 ≤ M ^ 2 := by
        nlinarith [norm_nonneg (v j), hM j]
      have hθsq : 0 ≤ (θ.ofLp j) ^ 2 := sq_nonneg _
      calc
        (θ.ofLp j * ‖v j‖) ^ 2 = (θ.ofLp j) ^ 2 * ‖v j‖ ^ 2 := mul_pow _ _ 2
        _ ≤ (θ.ofLp j) ^ 2 * M ^ 2 := mul_le_mul_of_nonneg_left hvsq hθsq
        _ = M ^ 2 * ‖θ.ofLp j‖ ^ 2 := by simp [mul_comm]
    have hsqrt : Real.sqrt (∑ j : Fin l, (θ.ofLp j * ‖v j‖) ^ 2) ≤ M * ‖θ‖ := by
      calc
        Real.sqrt (∑ j : Fin l, (θ.ofLp j * ‖v j‖) ^ 2)
          ≤ Real.sqrt (M ^ 2 * ∑ j : Fin l, ‖θ.ofLp j‖ ^ 2) := Real.sqrt_le_sqrt hsum
        _ = Real.sqrt (M ^ 2) * Real.sqrt (∑ j : Fin l, ‖θ.ofLp j‖ ^ 2) :=
            Real.sqrt_mul (sq_nonneg M) _
        _ = M * ‖θ‖ := by
            rw [Real.sqrt_sq hMnonneg, ← EuclideanSpace.norm_eq]
    calc
      ‖∑ j : Fin l, θ.ofLp j • v j‖
        ≤ (1 + ν) * Real.sqrt (∑ j : Fin l, (θ.ofLp j * ‖v j‖) ^ 2) :=
          (hv.norm_linearComb_bounds θ.ofLp).2
      _ ≤ (1 + ν) * (M * ‖θ‖) := mul_le_mul_of_nonneg_left hsqrt h1p
      _ = (1 + ν) * M * ‖θ‖ := (mul_assoc _ _ _).symm
  · have hl0 : l = 0 := by omega
    subst hl0
    have hθ : θ = 0 := Subsingleton.elim θ 0
    simp [hθ]

/-- Lower norm bound for linear combinations of a `ν`-almost orthogonal tuple (`ν ≤ 1`) with
uniform column norm lower bound `m ≥ 0`. -/
theorem IsAlmostOrthogonal.le_norm_linearComb_mul_min {n l : ℕ} {ν m : ℝ}
    {v : Fin l → EuclideanSpace ℝ (Fin n)} (hv : IsAlmostOrthogonal ν v)
    (hν : ν ≤ 1) (hm0 : 0 ≤ m) (hm : ∀ j, m ≤ ‖v j‖) (θ : EuclideanSpace ℝ (Fin l)) :
    (1 - ν) * m * ‖θ‖ ≤ ‖∑ j : Fin l, θ.ofLp j • v j‖ := by
  have h1m : 0 ≤ 1 - ν := by linarith
  have hsum : m ^ 2 * ∑ j : Fin l, ‖θ.ofLp j‖ ^ 2 ≤ ∑ j : Fin l, (θ.ofLp j * ‖v j‖) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hvsq : m ^ 2 ≤ ‖v j‖ ^ 2 := by
      nlinarith [norm_nonneg (v j), hm j]
    have hθsq : 0 ≤ (θ.ofLp j) ^ 2 := sq_nonneg _
    calc
      m ^ 2 * ‖θ.ofLp j‖ ^ 2 = (θ.ofLp j) ^ 2 * m ^ 2 := by simp [mul_comm]
      _ ≤ (θ.ofLp j) ^ 2 * ‖v j‖ ^ 2 := mul_le_mul_of_nonneg_left hvsq hθsq
      _ = (θ.ofLp j * ‖v j‖) ^ 2 := (mul_pow _ _ 2).symm
  have hsqrt : m * ‖θ‖ ≤ Real.sqrt (∑ j : Fin l, (θ.ofLp j * ‖v j‖) ^ 2) := by
    calc
      m * ‖θ‖
        = Real.sqrt (m ^ 2) * Real.sqrt (∑ j : Fin l, ‖θ.ofLp j‖ ^ 2) := by
          rw [Real.sqrt_sq hm0, EuclideanSpace.norm_eq]
      _ = Real.sqrt (m ^ 2 * ∑ j : Fin l, ‖θ.ofLp j‖ ^ 2) :=
          (Real.sqrt_mul (sq_nonneg m) _).symm
      _ ≤ Real.sqrt (∑ j : Fin l, (θ.ofLp j * ‖v j‖) ^ 2) := Real.sqrt_le_sqrt hsum
  calc
    (1 - ν) * m * ‖θ‖
      = (1 - ν) * (m * ‖θ‖) := mul_assoc _ _ _
    _ ≤ (1 - ν) * Real.sqrt (∑ j : Fin l, (θ.ofLp j * ‖v j‖) ^ 2) :=
        mul_le_mul_of_nonneg_left hsqrt h1m
    _ ≤ ‖∑ j : Fin l, θ.ofLp j • v j‖ := (hv.norm_linearComb_bounds θ.ofLp).1

/-! ### Structural Properties -/

/-- Almost orthogonality is monotone in the distortion parameter `ν`. -/
theorem IsAlmostOrthogonal.mono {n l : ℕ} {ν₁ ν₂ : ℝ} {v : Fin l → EuclideanSpace ℝ (Fin n)}
    (hν : ν₁ ≤ ν₂) (hv : IsAlmostOrthogonal ν₁ v) :
    IsAlmostOrthogonal ν₂ v := by
  rw [isAlmostOrthogonal_iff] at hv ⊢
  refine ⟨hv.1, fun hl ↦ by linarith [hv.2.1 hl], by linarith [hv.2.2]⟩

/-- Any orthonormal tuple is `ν`-almost orthogonal for every `ν ≥ 0`. -/
theorem IsAlmostOrthogonal.of_orthonormal {n l : ℕ} {ν : ℝ}
    {v : Fin l → EuclideanSpace ℝ (Fin n)} (hv : Orthonormal ℝ v) (hν : 0 ≤ ν) :
    IsAlmostOrthogonal ν v := by
  have hne : ∀ j, v j ≠ 0 := fun j ↦ by
    intro h0
    have h1 := hv.1 j
    simp [h0] at h1
  have hcol : ∀ j, (WithLp.toLp 2 ((colNormalizedMatrix v).col j) :
      EuclideanSpace ℝ (Fin n)) = v j := fun j ↦ by
    rw [colNormalizedMatrix_col, hv.1 j, inv_one, one_smul]
  have hframe : (colNormalizedMatrix v).IsOrthonormalFrame := by
    rw [Matrix.isOrthonormalFrame_iff_orthonormal_col]
    simpa [hcol] using hv
  by_cases hl : 1 ≤ l
  · rw [isAlmostOrthogonal_iff_norm_bounds hl]
    refine ⟨hne, fun θ ↦ ?_⟩
    rw [hframe.norm_toEuclideanLin]
    exact ⟨by nlinarith [norm_nonneg θ], by nlinarith [norm_nonneg θ]⟩
  · have hl0 : l = 0 := by omega
    subst hl0
    rw [isAlmostOrthogonal_iff]
    have hW0 : colNormalizedMatrix v = 0 := Subsingleton.elim _ _
    refine ⟨hne, fun h ↦ by omega, ?_⟩
    rw [hW0, Matrix.singularValue_zero]
    linarith

/-- A tuple is `0`-almost orthogonal if and only if every vector is nonzero and the normalized
vectors are orthonormal. -/
theorem isAlmostOrthogonal_zero_iff_orthonormal_normalized {n l : ℕ}
    {v : Fin l → EuclideanSpace ℝ (Fin n)} :
    IsAlmostOrthogonal 0 v ↔
      (∀ j, v j ≠ 0) ∧ Orthonormal ℝ (fun j : Fin l ↦ (‖v j‖)⁻¹ • v j) := by
  refine ⟨fun hv ↦ ⟨hv.ne_zero, ?_⟩, ?_⟩
  · rw [orthonormal_iff_ite]
    intro i j
    have hnorm : ∀ θ : EuclideanSpace ℝ (Fin l),
        ‖(colNormalizedMatrix v).toEuclideanLin θ‖ = ‖θ‖ := fun θ ↦ by
      have hlo := hv.le_norm_toEuclideanLin θ
      have hhi := hv.norm_toEuclideanLin_le θ
      linarith
    have hinner : ∀ θ₁ θ₂ : EuclideanSpace ℝ (Fin l),
        ⟪(colNormalizedMatrix v).toEuclideanLin θ₁,
          (colNormalizedMatrix v).toEuclideanLin θ₂⟫_ℝ = ⟪θ₁, θ₂⟫_ℝ := fun θ₁ θ₂ ↦ by
      have hadd := hnorm (θ₁ + θ₂)
      have h1 := hnorm θ₁
      have h2 := hnorm θ₂
      have hsq1 : ‖(colNormalizedMatrix v).toEuclideanLin (θ₁ + θ₂)‖ ^ 2 = ‖θ₁ + θ₂‖ ^ 2 := by
        rw [hadd]
      rw [map_add, norm_add_sq_real, norm_add_sq_real, h1, h2] at hsq1
      linarith
    have hij := hinner (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))
    rw [colNormalizedMatrix_toEuclideanLin_single,
      colNormalizedMatrix_toEuclideanLin_single] at hij
    rw [hij, inner_single_single]
  · rintro ⟨hne, horth⟩
    have hframe : (colNormalizedMatrix v).IsOrthonormalFrame := by
      rw [Matrix.isOrthonormalFrame_iff_orthonormal_col]
      simpa [colNormalizedMatrix_col] using horth
    by_cases hl : 1 ≤ l
    · rw [isAlmostOrthogonal_iff_norm_bounds hl]
      refine ⟨hne, fun θ ↦ ?_⟩
      rw [hframe.norm_toEuclideanLin]
      simp
    · have hl0 : l = 0 := by omega
      subst hl0
      rw [isAlmostOrthogonal_iff]
      have hW0 : colNormalizedMatrix v = 0 := Subsingleton.elim _ _
      refine ⟨hne, fun h ↦ by omega, ?_⟩
      rw [hW0, Matrix.singularValue_zero]
      norm_num

/-- Every `ν`-almost orthogonal tuple with `ν < 1` is linearly independent over `ℝ`. -/
theorem IsAlmostOrthogonal.linearIndependent {n l : ℕ} {ν : ℝ}
    {v : Fin l → EuclideanSpace ℝ (Fin n)} (hν : ν < 1) (hv : IsAlmostOrthogonal ν v) :
    LinearIndependent ℝ v := by
  rw [Fintype.linearIndependent_iff]
  intro θ hsum
  have hlo := (hv.norm_linearComb_bounds θ).1
  rw [hsum, norm_zero] at hlo
  have h1m : 0 < 1 - ν := by linarith
  have hsqrt0 : Real.sqrt (∑ j : Fin l, (θ j * ‖v j‖) ^ 2) = 0 := by
    have hle : Real.sqrt (∑ j : Fin l, (θ j * ‖v j‖) ^ 2) ≤ 0 := by nlinarith
    exact le_antisymm hle (Real.sqrt_nonneg _)
  have hnonneg : 0 ≤ ∑ j : Fin l, (θ j * ‖v j‖) ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hsum0 : ∑ j : Fin l, (θ j * ‖v j‖) ^ 2 = 0 := by
    rwa [Real.sqrt_eq_zero hnonneg] at hsqrt0
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _)] at hsum0
  intro j
  have hterm : (θ j * ‖v j‖) ^ 2 = 0 := hsum0 j (Finset.mem_univ j)
  have hmul0 : θ j * ‖v j‖ = 0 := sq_eq_zero_iff.mp hterm
  rcases mul_eq_zero.mp hmul0 with hθ | hvn
  · exact hθ
  · exact False.elim (norm_ne_zero_iff.mpr (hv.ne_zero j) hvn)

/-- A `ν`-almost orthogonal tuple with `ν < 1` in `ℝ^n` has cardinality at most `n`. -/
theorem IsAlmostOrthogonal.card_le_dim {n l : ℕ} {ν : ℝ}
    {v : Fin l → EuclideanSpace ℝ (Fin n)} (hν : ν < 1) (hv : IsAlmostOrthogonal ν v) :
    l ≤ n := by
  simpa [finrank_euclideanSpace_fin] using (hv.linearIndependent hν).fintype_card_le_finrank

private noncomputable def embedEuclidean {l m : ℕ} (e : Fin m ↪ Fin l)
    (θ : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin l) :=
  ∑ k : Fin m, θ.ofLp k • EuclideanSpace.single (e k) (1 : ℝ)

private theorem norm_embedEuclidean {l m : ℕ} (e : Fin m ↪ Fin l)
    (θ : EuclideanSpace ℝ (Fin m)) :
    ‖embedEuclidean e θ‖ = ‖θ‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, embedEuclidean, sum_inner, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum, Finset.sum_eq_single i]
  · rw [inner_smul_left, inner_smul_right, inner_single_single]
    simp [sq]
  · intro j _ hji
    rw [inner_smul_left, inner_smul_right, inner_single_single]
    have hne : e i ≠ e j := fun heq ↦ hji (e.injective heq).symm
    simp [hne]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

private theorem colNormalizedMatrix_comp_toEuclideanLin {n l m : ℕ}
    (v : Fin l → EuclideanSpace ℝ (Fin n)) (e : Fin m ↪ Fin l)
    (θ : EuclideanSpace ℝ (Fin m)) :
    (colNormalizedMatrix (v ∘ e)).toEuclideanLin θ =
      (colNormalizedMatrix v).toEuclideanLin (embedEuclidean e θ) := by
  rw [embedEuclidean, map_sum, colNormalizedMatrix_toEuclideanLin_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, colNormalizedMatrix_toEuclideanLin_single, smul_smul, div_eq_mul_inv]
  rfl

/-- Any subtuple of a `ν`-almost orthogonal tuple (indexed via an embedding `Fin m ↪ Fin l`) is
again `ν`-almost orthogonal. -/
theorem IsAlmostOrthogonal.comp_embedding {n l m : ℕ} {ν : ℝ}
    {v : Fin l → EuclideanSpace ℝ (Fin n)} (e : Fin m ↪ Fin l) (hv : IsAlmostOrthogonal ν v) :
    IsAlmostOrthogonal ν (v ∘ e) := by
  by_cases hm : 1 ≤ m
  · rw [isAlmostOrthogonal_iff_norm_bounds hm]
    refine ⟨fun k ↦ hv.ne_zero (e k), fun θ ↦ ?_⟩
    rw [colNormalizedMatrix_comp_toEuclideanLin, ← norm_embedEuclidean e θ]
    exact ⟨hv.le_norm_toEuclideanLin _, hv.norm_toEuclideanLin_le _⟩
  · have hm0 : m = 0 := by omega
    subst hm0
    rw [isAlmostOrthogonal_iff]
    have hW0 : colNormalizedMatrix (v ∘ e) = 0 := Subsingleton.elim _ _
    refine ⟨fun k ↦ hv.ne_zero (e k), fun h ↦ by omega, ?_⟩
    rw [hW0, Matrix.singularValue_zero]
    exact hv.one_add_nonneg

/-- Reindexing a `ν`-almost orthogonal tuple by an equivalence preserves `ν`-almost
orthogonality. -/
theorem IsAlmostOrthogonal.comp_equiv {n l m : ℕ} {ν : ℝ}
    {v : Fin l → EuclideanSpace ℝ (Fin n)} (e : Fin m ≃ Fin l) (hv : IsAlmostOrthogonal ν v) :
    IsAlmostOrthogonal ν (v ∘ e) :=
  hv.comp_embedding e.toEmbedding

/-- Rescaling each vector of a `ν`-almost orthogonal tuple by a nonzero scalar preserves
`ν`-almost orthogonality. -/
theorem IsAlmostOrthogonal.smul_nonzero {n l : ℕ} {ν : ℝ}
    {v : Fin l → EuclideanSpace ℝ (Fin n)} {c : Fin l → ℝ} (hc : ∀ j, c j ≠ 0)
    (hv : IsAlmostOrthogonal ν v) :
    IsAlmostOrthogonal ν (fun j ↦ c j • v j) := by
  have hne : ∀ j, c j • v j ≠ 0 := fun j ↦ smul_ne_zero (hc j) (hv.ne_zero j)
  by_cases hl : 1 ≤ l
  · rw [isAlmostOrthogonal_iff_norm_bounds hl]
    refine ⟨hne, fun θ ↦ ?_⟩
    let θ' : EuclideanSpace ℝ (Fin l) := WithLp.toLp 2 fun j ↦ (c j / |c j|) * θ.ofLp j
    have hsign : ∀ j, abs (c j / |c j|) = 1 := fun j ↦ by
      rw [abs_div, abs_abs, div_self (abs_ne_zero.mpr (hc j))]
    have hθnorm : ‖θ'‖ = ‖θ‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [θ', Real.norm_eq_abs, abs_mul, hsign j, one_mul]
    have hlin : (colNormalizedMatrix (fun j ↦ c j • v j)).toEuclideanLin θ =
        (colNormalizedMatrix v).toEuclideanLin θ' := by
      rw [colNormalizedMatrix_toEuclideanLin_apply, colNormalizedMatrix_toEuclideanLin_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_smul, norm_smul, Real.norm_eq_abs]
      congr 1
      simp only [θ']
      have habs : |c j| ≠ 0 := abs_ne_zero.mpr (hc j)
      have hvn : ‖v j‖ ≠ 0 := norm_ne_zero_iff.mpr (hv.ne_zero j)
      field_simp [habs, hvn]
    rw [hlin, ← hθnorm]
    exact ⟨hv.le_norm_toEuclideanLin θ', hv.norm_toEuclideanLin_le θ'⟩
  · have hl0 : l = 0 := by omega
    subst hl0
    rw [isAlmostOrthogonal_iff]
    have hW0 : colNormalizedMatrix (fun j ↦ c j • v j) = 0 := Subsingleton.elim _ _
    refine ⟨hne, fun h ↦ by omega, ?_⟩
    rw [hW0, Matrix.singularValue_zero]
    exact hv.one_add_nonneg

/-! ### Positive and Negative Witnesses -/

/-- Non-vacuity and sharpness witness: there exist two non-orthogonal, non-unit vectors in `ℝ^3`
that form a `(1 / 4)`-almost orthogonal tuple and are not orthonormal. -/
theorem exists_isAlmostOrthogonal_nonorthonormal_witness :
    ∃ v : Fin 2 → EuclideanSpace ℝ (Fin 3),
      IsAlmostOrthogonal (1 / 4) v ∧ ¬ Orthonormal ℝ v ∧ ⟪v 0, v 1⟫_ℝ ≠ 0 := by
  let v₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, 0, 0]
  let v₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![7, 24, 0]
  let v : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![v₀, v₁]
  have hv₀norm : ‖v₀‖ = 2 := by
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin 3, ‖v₀.ofLp i‖ ^ 2 = (2 : ℝ) ^ 2 := by
      simp [v₀, Fin.sum_univ_three]
    rw [hsum, Real.sqrt_sq (by norm_num)]
  have hv₁norm : ‖v₁‖ = 25 := by
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin 3, ‖v₁.ofLp i‖ ^ 2 = (25 : ℝ) ^ 2 := by
      simp [v₁, Fin.sum_univ_three]
      norm_num
    rw [hsum, Real.sqrt_sq (by norm_num)]
  have hinner : ⟪v 0, v 1⟫_ℝ = 14 := by
    rw [PiLp.inner_apply]
    simp [v, v₀, v₁, Fin.sum_univ_three]
    norm_num
  have hne : ∀ j : Fin 2, v j ≠ 0 := fun j ↦ by
    fin_cases j
    · intro h0
      have h : ‖v₀‖ = 0 := by simpa [v] using congrArg norm h0
      linarith
    · intro h0
      have h : ‖v₁‖ = 0 := by simpa [v] using congrArg norm h0
      linarith
  have haorth : IsAlmostOrthogonal (1 / 4) v := by
    rw [isAlmostOrthogonal_iff_norm_bounds (by decide : 1 ≤ 2)]
    refine ⟨hne, fun θ ↦ ?_⟩
    set a : ℝ := θ.ofLp 0
    set b : ℝ := θ.ofLp 1
    have hθsq : ‖θ‖ ^ 2 = a ^ 2 + b ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [a, b]
    have hWsq : ‖(colNormalizedMatrix v).toEuclideanLin θ‖ ^ 2 =
        a ^ 2 + (14 / 25 : ℝ) * a * b + b ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [colNormalizedMatrix_toEuclideanLin_apply, Fin.sum_univ_two, WithLp.ofLp_add,
        WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs]
      simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, hv₀norm, hv₁norm]
      change ((a / 2) * 2 + (b / 25) * 7) ^ 2 + ((a / 2) * 0 + (b / 25) * 24) ^ 2 +
        ((a / 2) * 0 + (b / 25) * 0) ^ 2 = a ^ 2 + (14 / 25 : ℝ) * a * b + b ^ 2
      ring
    have hlo_sq :
        ((1 - 1 / 4 : ℝ) * ‖θ‖) ^ 2 ≤ ‖(colNormalizedMatrix v).toEuclideanLin θ‖ ^ 2 := by
      rw [mul_pow, hθsq, hWsq]
      nlinarith [sq_nonneg (a + b), sq_nonneg a, sq_nonneg b]
    have hhi_sq :
        ‖(colNormalizedMatrix v).toEuclideanLin θ‖ ^ 2 ≤ ((1 + 1 / 4 : ℝ) * ‖θ‖) ^ 2 := by
      rw [mul_pow, hθsq, hWsq]
      nlinarith [sq_nonneg (a - b), sq_nonneg a, sq_nonneg b]
    refine ⟨?_, ?_⟩
    · nlinarith [norm_nonneg θ, norm_nonneg ((colNormalizedMatrix v).toEuclideanLin θ)]
    · nlinarith [norm_nonneg θ, norm_nonneg ((colNormalizedMatrix v).toEuclideanLin θ)]
  have hnot_orth : ¬ Orthonormal ℝ v := fun horth ↦ by
    have h0 := horth.2 (by decide : (0 : Fin 2) ≠ 1)
    linarith
  exact ⟨v, haorth, hnot_orth, by linarith⟩

/-- Negative witness: two equal vectors cannot be `ν`-almost orthogonal for any `ν < 1`. -/
theorem not_isAlmostOrthogonal_collinear {n : ℕ} (u : EuclideanSpace ℝ (Fin n))
    {ν : ℝ} (hν : ν < 1) :
    ¬ IsAlmostOrthogonal ν (fun _ : Fin 2 ↦ u) := fun hv ↦ by
  have hinj := (hv.linearIndependent hν).injective
  have h01 : (0 : Fin 2) = 1 := hinj rfl
  exact absurd h01 (by decide)

end Matrix

end
