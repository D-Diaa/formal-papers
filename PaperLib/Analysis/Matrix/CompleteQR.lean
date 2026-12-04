module

public import PaperLib.Analysis.Matrix.MatrixQR

import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Complete Rectangular QR Factorization and Uniqueness

Building on `PaperLib.Analysis.Matrix.MatrixQR`, this module introduces the canonical coordinate
inclusion matrix `Matrix.coordInclude`, extends unitary and real orthogonal QR factorizations
`A = Q * R` to matrices `A : Matrix (Fin N) (Fin M) 𝕜` of completely arbitrary shape (both tall
`M ≤ N` and wide `N < M`, without any rank hypothesis), establishes the complete QR factorization
`A = Q * coordInclude (min_le_left N M) * R` with `Q ∈ Matrix.unitaryGroup (Fin N) 𝕜` and
`R : Matrix (Fin (min N M)) (Fin M) 𝕜` rectangular upper triangular with nonnegative real leading
diagonal entries, proves uniqueness of square unitary and orthogonal QR factorizations under
nonsingularity and strictly positive real diagonals, and exhibits concrete `Fin 2 × Fin 3` wide QR
and `Fin 2 × Fin 2` uniqueness witnesses. All proofs use only standard Lean axioms.

## Main declarations

- `Matrix.coordInclude`, `Matrix.coordInclude_def`, `Matrix.coordInclude_apply`,
  `Matrix.coordInclude_rfl`, `Matrix.coordInclude_mulVec`,
  `Matrix.conjTranspose_coordInclude_mul_coordInclude`, `Matrix.coordInclude_transpose_mul_self`,
  `Matrix.coordInclude_mul_apply`, `Matrix.IsUpperTriangularRect.coordInclude_mul`: canonical
  coordinate inclusion matrix $J_{k, n} \in M_{n \times k}(\alpha)$ for $k \le n$ and its
  action on vectors and upper-triangular factors.
- `Matrix.exists_unitary_mul_isUpperTriangularRect_any`,
  `Matrix.exists_orthogonal_mul_isUpperTriangularRect_any`: arbitrary-shape unitary and real
  orthogonal QR factorizations `A = Q * R` with no assumption comparing `M` and `N`.
- `Matrix.exists_completeQR`, `Matrix.exists_completeQR_real`: complete QR factorization
  `A = Q * coordInclude (min_le_left N M) * R` with `Q` unitary (resp. real orthogonal) and
  `R : Matrix (Fin (min N M)) (Fin M) 𝕜` rectangular upper triangular with nonnegative real
  diagonal entries.
- `Matrix.unique_unitary_qr_pos_diag`, `Matrix.unique_orthogonal_qr_pos_diag`: uniqueness of
  `A = Q * R` when `IsUnit A.det`, `Q` is unitary (resp. real orthogonal), and `R` is upper
  triangular with strictly positive real diagonal entries.
- `Matrix.completeQRWitnessAFinTwoThree`, `Matrix.completeQRWitnessQFinTwo`,
  `Matrix.completeQRWitnessRFinTwoThree`, `Matrix.exists_completeQR_witness_fin_two_three`,
  `Matrix.completeQRWitnessAFinTwoTwo`, `Matrix.completeQRWitnessRFinTwoTwo`,
  `Matrix.unique_orthogonal_qr_pos_diag_witness_fin_two`: concrete `Fin 2 × Fin 3` wide complete
  QR factorization and `Fin 2 × Fin 2` uniqueness witnesses.
-/

public section

open scoped Matrix ComplexOrder

namespace Matrix

/-! ### Canonical Coordinate Inclusion Matrix -/

section CoordinateInclusion

/-- Canonical coordinate inclusion matrix `Matrix.coordInclude hkn : Matrix (Fin n) (Fin k) α`
for `k ≤ n`, equal to `1` on `(Fin.castLE hkn j, j)` and `0` elsewhere. -/
def coordInclude {k n : ℕ} {α : Type*} [Zero α] [One α] (hkn : k ≤ n) :
    Matrix (Fin n) (Fin k) α :=
  Matrix.of fun i j ↦ if i = Fin.castLE hkn j then 1 else 0

/-- Unfolded definition of `Matrix.coordInclude`. -/
theorem coordInclude_def {k n : ℕ} {α : Type*} [Zero α] [One α] (hkn : k ≤ n) :
    coordInclude (α := α) hkn =
      Matrix.of fun i j ↦ if i = Fin.castLE hkn j then 1 else 0 := by rfl

/-- Entrywise evaluation of `Matrix.coordInclude`. -/
@[simp]
theorem coordInclude_apply {k n : ℕ} {α : Type*} [Zero α] [One α] (hkn : k ≤ n)
    (i : Fin n) (j : Fin k) :
    coordInclude (α := α) hkn i j = if i = Fin.castLE hkn j then 1 else 0 := by rfl

/-- When `k = n`, `Matrix.coordInclude` is the identity matrix. -/
@[simp]
theorem coordInclude_rfl {n : ℕ} {α : Type*} [Zero α] [One α] {hn : n ≤ n} :
    coordInclude (α := α) hn = (1 : Matrix (Fin n) (Fin n) α) := by
  ext i j; simp [Matrix.one_apply, Fin.ext_iff]

/-- Left-multiplication of `x : Fin k → α` by `coordInclude hkn` embeds `x` into `Fin n → α`
padded with zeros on indices `k ≤ i < n`. -/
theorem coordInclude_mulVec {k n : ℕ} {α : Type*} [NonAssocSemiring α]
    (hkn : k ≤ n) (x : Fin k → α) :
    coordInclude hkn *ᵥ x = fun i : Fin n ↦ if hi : (i : ℕ) < k then x ⟨i, hi⟩ else 0 := by
  ext i
  rw [Matrix.mulVec]
  by_cases hi : (i : ℕ) < k
  · simp only [hi, ↓reduceDIte, dotProduct]
    rw [Finset.sum_eq_single ⟨i, hi⟩
      (fun j _ hji ↦ by simp [Fin.ext_iff, (Fin.val_ne_of_ne hji).symm])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp
  · simp only [hi, ↓reduceDIte, dotProduct]
    exact Finset.sum_eq_zero fun j _ ↦ by
      have hne : i ≠ Fin.castLE hkn j :=
        fun h ↦ by have : (i : ℕ) = (j : ℕ) := congrArg Fin.val h; omega
      simp [hne]

/-- `coordInclude hkn` has orthonormal columns under conjugate transpose:
`(coordInclude hkn)ᴴ * coordInclude hkn = 1`. -/
@[simp]
theorem conjTranspose_coordInclude_mul_coordInclude {k n : ℕ} {α : Type*}
    [NonAssocSemiring α] [StarRing α] (hkn : k ≤ n) :
    (coordInclude (α := α) hkn)ᴴ * coordInclude (α := α) hkn = 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.castLE hkn i)]
  · by_cases hij : i = j
    · subst hij; simp
    · simp [hij, (Fin.castLE_injective hkn).ne hij]
  · intro r _ hri; simp [Matrix.conjTranspose_apply, hri]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- `coordInclude hkn` has orthonormal columns under transpose:
`(coordInclude hkn)ᵀ * coordInclude hkn = 1`. -/
@[simp]
theorem coordInclude_transpose_mul_self {k n : ℕ} {α : Type*}
    [NonAssocSemiring α] (hkn : k ≤ n) :
    (coordInclude (α := α) hkn)ᵀ * coordInclude (α := α) hkn = 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.castLE hkn i)]
  · by_cases hij : i = j
    · subst hij; simp
    · simp [hij, (Fin.castLE_injective hkn).ne hij]
  · intro r _ hri; simp [Matrix.transpose_apply, hri]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Entrywise evaluation of `coordInclude hkn * R`, padding `R` with zero rows below row `k`. -/
theorem coordInclude_mul_apply {k n M : ℕ} {α : Type*} [NonAssocSemiring α]
    (hkn : k ≤ n) (R : Matrix (Fin k) (Fin M) α) (r : Fin n) (j : Fin M) :
    (coordInclude (α := α) hkn * R) r j =
      if hr : (r : ℕ) < k then R ⟨r, hr⟩ j else 0 := by
  rw [Matrix.mul_apply]
  by_cases hr : (r : ℕ) < k
  · simp only [hr, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨r, hr⟩
      (fun i _ hir ↦ by simp [Fin.ext_iff, (Fin.val_ne_of_ne hir).symm])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp
  · simp only [hr, ↓reduceDIte]
    exact Finset.sum_eq_zero fun i _ ↦ by
      have hne : r ≠ Fin.castLE hkn i :=
        fun h ↦ by have : (r : ℕ) = (i : ℕ) := congrArg Fin.val h; omega
      simp [hne]

/-- Padding a rectangular upper-triangular matrix `R : Matrix (Fin k) (Fin M) α` on the left by
`coordInclude hkn` (`k ≤ n`) preserves rectangular upper triangularity. -/
theorem IsUpperTriangularRect.coordInclude_mul {k n M : ℕ} {α : Type*} [NonAssocSemiring α]
    (hkn : k ≤ n) {R : Matrix (Fin k) (Fin M) α} (hR : R.IsUpperTriangularRect) :
    (coordInclude (α := α) hkn * R).IsUpperTriangularRect := by
  intro r j hjr
  rw [coordInclude_mul_apply]
  split_ifs with hr
  · exact hR.apply (i := ⟨r, hr⟩) (j := j) hjr
  · rfl

end CoordinateInclusion

/-! ### Arbitrary-Shape and Complete QR Factorization -/

noncomputable section CompleteQR

/-- **Arbitrary-shape unitary QR factorization**: every matrix `A : Matrix (Fin N) (Fin M) 𝕜`
over an `RCLike` field `𝕜`, without any restriction comparing `M` and `N`, factors as `A = Q * R`
with `Q ∈ Matrix.unitaryGroup (Fin N) 𝕜` and `R` rectangular upper triangular with nonnegative
real diagonal entries along the leading `min N M` positions. -/
theorem exists_unitary_mul_isUpperTriangularRect_any {𝕜 : Type*} [RCLike 𝕜] {N M : ℕ}
    (A : Matrix (Fin N) (Fin M) 𝕜) :
    ∃ Q ∈ unitaryGroup (Fin N) 𝕜, ∃ R : Matrix (Fin N) (Fin M) 𝕜,
      R.IsUpperTriangularRect ∧
      (∀ i : Fin (min N M),
        0 ≤ RCLike.re
          (R (Fin.castLE (min_le_left N M) i) (Fin.castLE (min_le_right N M) i)) ∧
        RCLike.im
          (R (Fin.castLE (min_le_left N M) i) (Fin.castLE (min_le_right N M) i)) = 0) ∧
      A = Q * R := by
  by_cases hMN : M ≤ N
  · obtain ⟨Q, hQ, R, hR, hdiag, hA⟩ := exists_unitary_mul_isUpperTriangularRect hMN A
    refine ⟨Q, hQ, R, hR, fun i ↦ ?_, hA⟩
    let m : Fin M := ⟨i, lt_of_lt_of_le i.isLt (min_le_right N M)⟩
    have hl : Fin.castLE (min_le_left N M) i = Fin.castLE hMN m := Fin.ext rfl
    have hr : Fin.castLE (min_le_right N M) i = m := Fin.ext rfl
    rw [hl, hr]
    exact RCLike.nonneg_iff.mp (hdiag m)
  · have hNM : N ≤ M := Nat.le_of_not_le hMN
    let A₁ : Matrix (Fin N) (Fin N) 𝕜 := A.submatrix id (Fin.castLE hNM)
    obtain ⟨Q, hQ, R₁, hR₁, hdiag₁, hA₁⟩ := exists_unitary_mul_isUpperTriangular A₁
    let R : Matrix (Fin N) (Fin M) 𝕜 := Qᴴ * A
    have hQQH : Q * Qᴴ = 1 := by
      simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff).mp hQ
    have hQHQ : Qᴴ * Q = 1 := by
      simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff').mp hQ
    have hR_sub : ∀ i j' : Fin N, R i (Fin.castLE hNM j') = R₁ i j' := fun i j' ↦ by
      have hmul : (Qᴴ * A).submatrix id (Fin.castLE hNM) = Qᴴ * A₁ := by
        ext r s; simp [A₁, Matrix.mul_apply]
      have hsub_eq : R.submatrix id (Fin.castLE hNM) = R₁ := by
        dsimp only [R]; rw [hmul, hA₁, ← Matrix.mul_assoc, hQHQ, Matrix.one_mul]
      exact congrFun (congrFun hsub_eq i) j'
    refine ⟨Q, hQ, R, ?_, ?_, by dsimp only [R]; rw [← Matrix.mul_assoc, hQQH, Matrix.one_mul]⟩
    · intro i j hij
      let j' : Fin N := ⟨j, lt_trans hij i.isLt⟩
      have hj_eq : j = Fin.castLE hNM j' := Fin.ext rfl
      rw [hj_eq, hR_sub i j']
      exact hR₁ (Fin.lt_def.mpr hij)
    · intro i
      let i' : Fin N := ⟨i, lt_of_lt_of_le i.isLt (min_le_left N M)⟩
      have hl : Fin.castLE (min_le_left N M) i = i' := Fin.ext rfl
      have hr : Fin.castLE (min_le_right N M) i = Fin.castLE hNM i' := Fin.ext rfl
      rw [hl, hr, hR_sub i' i']
      exact RCLike.nonneg_iff.mp (hdiag₁ i')

/-- **Arbitrary-shape real orthogonal QR factorization**: every real matrix
`A : Matrix (Fin N) (Fin M) ℝ`, without any restriction comparing `M` and `N`, factors as
`A = Q * R` with `Q ∈ Matrix.orthogonalGroup (Fin N) ℝ` and `R` rectangular upper triangular with
nonnegative diagonal entries along the leading `min N M` positions. -/
theorem exists_orthogonal_mul_isUpperTriangularRect_any {N M : ℕ}
    (A : Matrix (Fin N) (Fin M) ℝ) :
    ∃ Q ∈ orthogonalGroup (Fin N) ℝ, ∃ R : Matrix (Fin N) (Fin M) ℝ,
      R.IsUpperTriangularRect ∧
      (∀ i : Fin (min N M),
        0 ≤ R (Fin.castLE (min_le_left N M) i) (Fin.castLE (min_le_right N M) i)) ∧
      A = Q * R := by
  obtain ⟨Q, hQ, R, hR, hdiag, hA⟩ := exists_unitary_mul_isUpperTriangularRect_any A
  refine ⟨Q, (mem_orthogonalGroup_iff (Fin N) ℝ).mpr ?_, R, hR,
    fun i ↦ by simpa only [RCLike.re_to_real] using (hdiag i).1, hA⟩
  simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    (mem_unitaryGroup_iff).mp hQ

/-- **Complete unitary QR factorization**: for arbitrary `N, M : ℕ`, every matrix
`A : Matrix (Fin N) (Fin M) 𝕜` over an `RCLike` field `𝕜` factors as
`A = Q * coordInclude (min_le_left N M) * R` with `Q ∈ Matrix.unitaryGroup (Fin N) 𝕜` and
`R : Matrix (Fin (min N M)) (Fin M) 𝕜` rectangular upper triangular with nonnegative real leading
diagonal entries. -/
theorem exists_completeQR {𝕜 : Type*} [RCLike 𝕜] {N M : ℕ} (A : Matrix (Fin N) (Fin M) 𝕜) :
    ∃ Q ∈ unitaryGroup (Fin N) 𝕜, ∃ R : Matrix (Fin (min N M)) (Fin M) 𝕜,
      R.IsUpperTriangularRect ∧
      (∀ i : Fin (min N M),
        0 ≤ RCLike.re (R i (Fin.castLE (min_le_right N M) i)) ∧
        RCLike.im (R i (Fin.castLE (min_le_right N M) i)) = 0) ∧
      A = Q * coordInclude (min_le_left N M) * R := by
  obtain ⟨Q, hQ, R_full, hR_full, hdiag, hA⟩ := exists_unitary_mul_isUpperTriangularRect_any A
  let R : Matrix (Fin (min N M)) (Fin M) 𝕜 :=
    R_full.submatrix (Fin.castLE (min_le_left N M)) id
  refine ⟨Q, hQ, R,
    fun i j hij ↦ hR_full.apply (i := Fin.castLE (min_le_left N M) i) (j := j) hij,
    hdiag, ?_⟩
  have hcoord : coordInclude (α := 𝕜) (min_le_left N M) * R = R_full := by
    ext r j
    rw [coordInclude_mul_apply]
    split_ifs with hr
    · rfl
    · have hjr : (j : ℕ) < (r : ℕ) := by
        have := not_lt.mp hr; have := j.isLt; have := r.isLt; omega
      exact (hR_full.apply hjr).symm
  rw [Matrix.mul_assoc, hcoord, hA]

/-- **Complete real orthogonal QR factorization**: for arbitrary `N, M : ℕ`, every real matrix
`A : Matrix (Fin N) (Fin M) ℝ` factors as `A = Q * coordInclude (min_le_left N M) * R` with
`Q ∈ Matrix.orthogonalGroup (Fin N) ℝ` and `R : Matrix (Fin (min N M)) (Fin M) ℝ` rectangular
upper triangular with nonnegative diagonal entries. -/
theorem exists_completeQR_real {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ) :
    ∃ Q ∈ orthogonalGroup (Fin N) ℝ, ∃ R : Matrix (Fin (min N M)) (Fin M) ℝ,
      R.IsUpperTriangularRect ∧
      (∀ i : Fin (min N M), 0 ≤ R i (Fin.castLE (min_le_right N M) i)) ∧
      A = Q * coordInclude (min_le_left N M) * R := by
  obtain ⟨Q, hQ, R, hR, hdiag, hA⟩ := exists_completeQR A
  refine ⟨Q, (mem_orthogonalGroup_iff (Fin N) ℝ).mpr ?_, R, hR, ?_, hA⟩
  · simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      (mem_unitaryGroup_iff).mp hQ
  · intro i
    simpa only [RCLike.re_to_real] using (hdiag i).1

end CompleteQR

/-! ### Uniqueness of Square QR Factorization with Positive Diagonal -/

section QRUniqueness

private lemma eq_one_of_mem_unitaryGroup_of_isUpperTriangular_pos_diag {𝕜 : Type*} [RCLike 𝕜]
    {n : ℕ} {U : Matrix (Fin n) (Fin n) 𝕜} (hU : U ∈ unitaryGroup (Fin n) 𝕜)
    (hU_tri : U.IsUpperTriangular)
    (hU_diag : ∀ i : Fin n, 0 < RCLike.re (U i i) ∧ RCLike.im (U i i) = 0) : U = 1 := by
  have hUUH : U * Uᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff).mp hU
  let _ : Invertible U := invertibleOfRightInverse U Uᴴ hUUH
  have hUH_tri : Uᴴ.IsUpperTriangular := by
    rw [(Matrix.inv_eq_right_inv hUUH).symm]
    exact Matrix.blockTriangular_inv_of_blockTriangular hU_tri
  ext i j
  rcases lt_trichotomy i j with hij | rfl | hij
  · have hzero : Uᴴ j i = 0 := hUH_tri hij
    rw [Matrix.conjTranspose_apply, star_eq_zero] at hzero
    rw [hzero, Matrix.one_apply_ne hij.ne]
  · have hii : U i i * star (U i i) = 1 := by
      calc U i i * star (U i i)
          = U i i * Uᴴ i i := rfl
        _ = (U * Uᴴ) i i := (Matrix.mul_apply_diag_of_isUpperTriangular hU_tri hUH_tri i).symm
        _ = 1 := by rw [hUUH, Matrix.one_apply_eq]
    let r : ℝ := RCLike.re (U i i)
    have hre_pos : 0 < r := (hU_diag i).1
    have hU_real : U i i = (r : 𝕜) := by
      have h := RCLike.re_add_im (U i i)
      rw [(hU_diag i).2, RCLike.ofReal_zero, zero_mul, add_zero] at h
      exact h.symm
    have hstar : star (U i i) = (r : 𝕜) := by
      rw [hU_real, RCLike.star_def, RCLike.conj_ofReal]
    have hre_sq : r * r = 1 := by
      have hmul : (r : 𝕜) * (r : 𝕜) = U i i * star (U i i) :=
        congrArg₂ (· * ·) hU_real.symm hstar.symm
      have h1 : ((r * r : ℝ) : 𝕜) = (1 : 𝕜) := by
        rw [RCLike.ofReal_mul, hmul, hii]
      exact RCLike.ofReal_inj.mp (by simpa only [RCLike.ofReal_one] using h1)
    have hre_one : r = 1 := by nlinarith
    rw [Matrix.one_apply_eq, hU_real, hre_one, RCLike.ofReal_one]
  · rw [hU_tri hij, Matrix.one_apply_ne hij.ne']

/-- **Uniqueness of square unitary QR factorization with positive real diagonal**: if
`A : Matrix (Fin n) (Fin n) 𝕜` is nonsingular (`IsUnit A.det`), and `A = Q₁ * R₁ = Q₂ * R₂` with
`Q₁, Q₂ ∈ Matrix.unitaryGroup (Fin n) 𝕜` and `R₁, R₂` upper triangular with strictly positive real
diagonal entries, then `Q₁ = Q₂` and `R₁ = R₂`. -/
theorem unique_unitary_qr_pos_diag {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {A : Matrix (Fin n) (Fin n) 𝕜}
    (hA : IsUnit A.det) {Q₁ Q₂ : Matrix (Fin n) (Fin n) 𝕜}
    (hQ₁ : Q₁ ∈ unitaryGroup (Fin n) 𝕜) (hQ₂ : Q₂ ∈ unitaryGroup (Fin n) 𝕜)
    {R₁ R₂ : Matrix (Fin n) (Fin n) 𝕜}
    (hR₁ : R₁.IsUpperTriangular) (hR₂ : R₂.IsUpperTriangular)
    (hdiag₁ : ∀ i : Fin n, 0 < RCLike.re (R₁ i i) ∧ RCLike.im (R₁ i i) = 0)
    (hdiag₂ : ∀ i : Fin n, 0 < RCLike.re (R₂ i i) ∧ RCLike.im (R₂ i i) = 0)
    (hA₁ : Q₁ * R₁ = A) (hA₂ : Q₂ * R₂ = A) :
    Q₁ = Q₂ ∧ R₁ = R₂ := by
  have hQ₁H : Q₁ᴴ * Q₁ = 1 := by
    simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff').mp hQ₁
  have hQ₂H : Q₂ᴴ * Q₂ = 1 := by
    simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff').mp hQ₂
  have hQ₂Q₂H : Q₂ * Q₂ᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff).mp hQ₂
  have hQ₁H_det : IsUnit Q₁ᴴ.det := by
    rw [Matrix.det_conjTranspose]
    exact (UnitaryGroup.det_isUnit ⟨Q₁, hQ₁⟩).star
  have hR₁_det : IsUnit R₁.det := by
    have hR₁_eq : R₁ = Q₁ᴴ * A := by
      rw [← hA₁, ← Matrix.mul_assoc, hQ₁H, Matrix.one_mul]
    rw [hR₁_eq, Matrix.det_mul]
    exact hQ₁H_det.mul hA
  let _ : Invertible R₁ := Matrix.invertibleOfIsUnitDet R₁ hR₁_det
  have hR₁_inv_tri : R₁⁻¹.IsUpperTriangular := Matrix.blockTriangular_inv_of_blockTriangular hR₁
  let U : Matrix (Fin n) (Fin n) 𝕜 := Q₂ᴴ * Q₁
  have hU_mem : U ∈ unitaryGroup (Fin n) 𝕜 := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
    have hQ₁Q₁H : Q₁ * Q₁ᴴ = 1 := by
      simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff).mp hQ₁
    calc (Q₂ᴴ * Q₁) * (Q₂ᴴ * Q₁)ᴴ
        = Q₂ᴴ * (Q₁ * Q₁ᴴ) * Q₂ := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            Matrix.mul_assoc]
      _ = 1 := by rw [hQ₁Q₁H, Matrix.mul_one, hQ₂H]
  have hU_eq : U = R₂ * R₁⁻¹ := by
    have hmul : U * R₁ = R₂ := by
      calc U * R₁
          = Q₂ᴴ * (Q₁ * R₁) := Matrix.mul_assoc Q₂ᴴ Q₁ R₁
        _ = (Q₂ᴴ * Q₂) * R₂ := by rw [hA₁, ← hA₂, Matrix.mul_assoc]
        _ = R₂ := by rw [hQ₂H, Matrix.one_mul]
    calc U
        = (U * R₁) * R₁⁻¹ := by rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv R₁ hR₁_det,
            Matrix.mul_one]
      _ = R₂ * R₁⁻¹ := by rw [hmul]
  have hU_tri : U.IsUpperTriangular := by rw [hU_eq]; exact hR₂.mul hR₁_inv_tri
  have hU_diag : ∀ i : Fin n, 0 < RCLike.re (U i i) ∧ RCLike.im (U i i) = 0 := by
    intro i
    have hdiag_mul : U i i = R₂ i i * R₁⁻¹ i i := by
      rw [hU_eq]; exact Matrix.mul_apply_diag_of_isUpperTriangular hR₂ hR₁_inv_tri i
    have hinv_mul : R₁⁻¹ i i * R₁ i i = 1 :=
      Matrix.inv_apply_diag_mul_of_isUpperTriangular hR₁ i
    let r₁ : ℝ := RCLike.re (R₁ i i)
    let r₂ : ℝ := RCLike.re (R₂ i i)
    have hr₁_pos : 0 < r₁ := (hdiag₁ i).1
    have hR₁_real : R₁ i i = (r₁ : 𝕜) := by
      have h := RCLike.re_add_im (R₁ i i)
      rw [(hdiag₁ i).2, RCLike.ofReal_zero, zero_mul, add_zero] at h
      exact h.symm
    have hR₂_real : R₂ i i = (r₂ : 𝕜) := by
      have h := RCLike.re_add_im (R₂ i i)
      rw [(hdiag₂ i).2, RCLike.ofReal_zero, zero_mul, add_zero] at h
      exact h.symm
    have hR₁_inv_eq : R₁⁻¹ i i = ((r₁⁻¹ : ℝ) : 𝕜) := by
      apply mul_right_cancel₀ (RCLike.ofReal_ne_zero.mpr hr₁_pos.ne')
      calc R₁⁻¹ i i * (r₁ : 𝕜)
          = R₁⁻¹ i i * R₁ i i := by rw [← hR₁_real]
        _ = 1 := hinv_mul
        _ = ((r₁⁻¹ * r₁ : ℝ) : 𝕜) := by rw [inv_mul_cancel₀ hr₁_pos.ne', RCLike.ofReal_one]
        _ = ((r₁⁻¹ : ℝ) : 𝕜) * (r₁ : 𝕜) := RCLike.ofReal_mul r₁⁻¹ r₁
    have hU_real : U i i = ((r₂ * r₁⁻¹ : ℝ) : 𝕜) := by
      rw [hdiag_mul, hR₂_real, hR₁_inv_eq, RCLike.ofReal_mul]
    rw [hU_real, RCLike.ofReal_re, RCLike.ofReal_im]
    exact ⟨mul_pos (hdiag₂ i).1 (inv_pos.mpr hr₁_pos), rfl⟩
  have hQ_eq : Q₁ = Q₂ := by
    have hU_one : U = 1 :=
      eq_one_of_mem_unitaryGroup_of_isUpperTriangular_pos_diag hU_mem hU_tri hU_diag
    calc Q₁
        = (Q₂ * Q₂ᴴ) * Q₁ := by rw [hQ₂Q₂H, Matrix.one_mul]
      _ = Q₂ * U := Matrix.mul_assoc Q₂ Q₂ᴴ Q₁
      _ = Q₂ := by rw [hU_one, Matrix.mul_one]
  refine ⟨hQ_eq, ?_⟩
  calc R₁
      = (Q₁ᴴ * Q₁) * R₁ := by rw [hQ₁H, Matrix.one_mul]
    _ = Q₂ᴴ * A := by rw [Matrix.mul_assoc, hA₁, hQ_eq]
    _ = (Q₂ᴴ * Q₂) * R₂ := by rw [← hA₂, Matrix.mul_assoc]
    _ = R₂ := by rw [hQ₂H, Matrix.one_mul]

/-- **Uniqueness of square real orthogonal QR factorization with positive diagonal**: if
`A : Matrix (Fin n) (Fin n) ℝ` is nonsingular (`IsUnit A.det`), and `A = Q₁ * R₁ = Q₂ * R₂` with
`Q₁, Q₂ ∈ Matrix.orthogonalGroup (Fin n) ℝ` and `R₁, R₂` upper triangular with strictly positive
diagonal entries, then `Q₁ = Q₂` and `R₁ = R₂`. -/
theorem unique_orthogonal_qr_pos_diag {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUnit A.det) {Q₁ Q₂ : Matrix (Fin n) (Fin n) ℝ}
    (hQ₁ : Q₁ ∈ orthogonalGroup (Fin n) ℝ) (hQ₂ : Q₂ ∈ orthogonalGroup (Fin n) ℝ)
    {R₁ R₂ : Matrix (Fin n) (Fin n) ℝ}
    (hR₁ : R₁.IsUpperTriangular) (hR₂ : R₂.IsUpperTriangular)
    (hdiag₁ : ∀ i : Fin n, 0 < R₁ i i) (hdiag₂ : ∀ i : Fin n, 0 < R₂ i i)
    (hA₁ : Q₁ * R₁ = A) (hA₂ : Q₂ * R₂ = A) :
    Q₁ = Q₂ ∧ R₁ = R₂ := by
  have hQ₁u : Q₁ ∈ unitaryGroup (Fin n) ℝ := (mem_unitaryGroup_iff).mpr
    (by simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      (mem_orthogonalGroup_iff (Fin n) ℝ).mp hQ₁)
  have hQ₂u : Q₂ ∈ unitaryGroup (Fin n) ℝ := (mem_unitaryGroup_iff).mpr
    (by simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      (mem_orthogonalGroup_iff (Fin n) ℝ).mp hQ₂)
  exact unique_unitary_qr_pos_diag hA hQ₁u hQ₂u hR₁ hR₂
    (fun i ↦ ⟨by simpa using hdiag₁ i, rfl⟩)
    (fun i ↦ ⟨by simpa using hdiag₂ i, rfl⟩) hA₁ hA₂

end QRUniqueness

/-! ### Concrete Wide Complete QR and Uniqueness Witnesses -/

noncomputable section Witnesses

/-- Concrete wide $2 \times 3$ real matrix witness `!![(3 : ℝ), -1, 2; 4, 7, 11]`. -/
def completeQRWitnessAFinTwoThree : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of ![![(3 : ℝ), -1, 2], ![4, 7, 11]]

/-- Unfolded definition of `Matrix.completeQRWitnessAFinTwoThree`. -/
theorem completeQRWitnessAFinTwoThree_def :
    completeQRWitnessAFinTwoThree = Matrix.of ![![(3 : ℝ), -1, 2], ![4, 7, 11]] := by rfl

/-- Entrywise evaluation of `Matrix.completeQRWitnessAFinTwoThree`. -/
@[simp, grind =]
theorem completeQRWitnessAFinTwoThree_apply (i : Fin 2) (j : Fin 3) :
    completeQRWitnessAFinTwoThree i j = ![![(3 : ℝ), -1, 2], ![4, 7, 11]] i j := by rfl

/-- Explicit $2 \times 2$ real orthogonal factor `!![(3 : ℝ) / 5, -4 / 5; 4 / 5, 3 / 5]`. -/
def completeQRWitnessQFinTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(3 : ℝ) / 5, -4 / 5], ![4 / 5, 3 / 5]]

/-- Unfolded definition of `Matrix.completeQRWitnessQFinTwo`. -/
theorem completeQRWitnessQFinTwo_def :
    completeQRWitnessQFinTwo = Matrix.of ![![(3 : ℝ) / 5, -4 / 5], ![4 / 5, 3 / 5]] := by rfl

/-- Entrywise evaluation of `Matrix.completeQRWitnessQFinTwo`. -/
@[simp, grind =]
theorem completeQRWitnessQFinTwo_apply (i j : Fin 2) :
    completeQRWitnessQFinTwo i j = ![![(3 : ℝ) / 5, -4 / 5], ![4 / 5, 3 / 5]] i j := by rfl

/-- Explicit $2 \times 3$ wide rectangular upper-triangular factor `!![(5 : ℝ), 5, 10; 0, 5, 5]`. -/
def completeQRWitnessRFinTwoThree : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of ![![(5 : ℝ), 5, 10], ![0, 5, 5]]

/-- Unfolded definition of `Matrix.completeQRWitnessRFinTwoThree`. -/
theorem completeQRWitnessRFinTwoThree_def :
    completeQRWitnessRFinTwoThree = Matrix.of ![![(5 : ℝ), 5, 10], ![0, 5, 5]] := by rfl

/-- Entrywise evaluation of `Matrix.completeQRWitnessRFinTwoThree`. -/
@[simp, grind =]
theorem completeQRWitnessRFinTwoThree_apply (i : Fin 2) (j : Fin 3) :
    completeQRWitnessRFinTwoThree i j = ![![(5 : ℝ), 5, 10], ![0, 5, 5]] i j := by rfl

private lemma completeQRWitnessQFinTwo_mem_orthogonalGroup :
    completeQRWitnessQFinTwo ∈ orthogonalGroup (Fin 2) ℝ := by
  rw [mem_orthogonalGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- Concrete `Fin 2 × Fin 3` wide complete QR factorization witness. -/
theorem exists_completeQR_witness_fin_two_three :
    completeQRWitnessQFinTwo ∈ orthogonalGroup (Fin 2) ℝ ∧
      completeQRWitnessQFinTwo ∈ unitaryGroup (Fin 2) ℝ ∧
      completeQRWitnessRFinTwoThree.IsUpperTriangularRect ∧
      (∀ i : Fin (min 2 3),
        0 ≤ completeQRWitnessRFinTwoThree i (Fin.castLE (min_le_right 2 3) i)) ∧
      completeQRWitnessAFinTwoThree =
        completeQRWitnessQFinTwo * coordInclude (min_le_left 2 3) *
          completeQRWitnessRFinTwoThree := by
  have hQ := completeQRWitnessQFinTwo_mem_orthogonalGroup
  have hQu : completeQRWitnessQFinTwo ∈ unitaryGroup (Fin 2) ℝ :=
    (mem_unitaryGroup_iff).mpr
      (by simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
        (mem_orthogonalGroup_iff (Fin 2) ℝ).mp hQ)
  refine ⟨hQ, hQu, fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢,
    fun i ↦ by fin_cases i <;> norm_num, ?_⟩
  rw [Matrix.mul_assoc, coordInclude_rfl, Matrix.one_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- Concrete nonsingular $2 \times 2$ real matrix witness `!![(3 : ℝ), -1; 4, 7]`. -/
def completeQRWitnessAFinTwoTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(3 : ℝ), -1], ![4, 7]]

/-- Unfolded definition of `Matrix.completeQRWitnessAFinTwoTwo`. -/
theorem completeQRWitnessAFinTwoTwo_def :
    completeQRWitnessAFinTwoTwo = Matrix.of ![![(3 : ℝ), -1], ![4, 7]] := by rfl

/-- Entrywise evaluation of `Matrix.completeQRWitnessAFinTwoTwo`. -/
@[simp, grind =]
theorem completeQRWitnessAFinTwoTwo_apply (i j : Fin 2) :
    completeQRWitnessAFinTwoTwo i j = ![![(3 : ℝ), -1], ![4, 7]] i j := by rfl

/-- Explicit $2 \times 2$ positive-diagonal upper-triangular factor `!![(5 : ℝ), 5; 0, 5]`. -/
def completeQRWitnessRFinTwoTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(5 : ℝ), 5], ![0, 5]]

/-- Unfolded definition of `Matrix.completeQRWitnessRFinTwoTwo`. -/
theorem completeQRWitnessRFinTwoTwo_def :
    completeQRWitnessRFinTwoTwo = Matrix.of ![![(5 : ℝ), 5], ![0, 5]] := by rfl

/-- Entrywise evaluation of `Matrix.completeQRWitnessRFinTwoTwo`. -/
@[simp, grind =]
theorem completeQRWitnessRFinTwoTwo_apply (i j : Fin 2) :
    completeQRWitnessRFinTwoTwo i j = ![![(5 : ℝ), 5], ![0, 5]] i j := by rfl

/-- Concrete `Fin 2 × Fin 2` orthogonal QR uniqueness witness. -/
theorem unique_orthogonal_qr_pos_diag_witness_fin_two :
    IsUnit completeQRWitnessAFinTwoTwo.det ∧
      completeQRWitnessQFinTwo ∈ orthogonalGroup (Fin 2) ℝ ∧
      completeQRWitnessRFinTwoTwo.IsUpperTriangular ∧
      (∀ i : Fin 2, 0 < completeQRWitnessRFinTwoTwo i i) ∧
      completeQRWitnessQFinTwo * completeQRWitnessRFinTwoTwo = completeQRWitnessAFinTwoTwo ∧
      ∀ Q R : Matrix (Fin 2) (Fin 2) ℝ,
        Q ∈ orthogonalGroup (Fin 2) ℝ → R.IsUpperTriangular →
        (∀ i : Fin 2, 0 < R i i) → Q * R = completeQRWitnessAFinTwoTwo →
        Q = completeQRWitnessQFinTwo ∧ R = completeQRWitnessRFinTwoTwo := by
  have hdet : IsUnit completeQRWitnessAFinTwoTwo.det := by rw [Matrix.det_fin_two]; norm_num
  have hQ := completeQRWitnessQFinTwo_mem_orthogonalGroup
  have hR : completeQRWitnessRFinTwoTwo.IsUpperTriangular :=
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢
  have hdiag : ∀ i : Fin 2, 0 < completeQRWitnessRFinTwoTwo i i :=
    fun i ↦ by fin_cases i <;> norm_num
  have hQR :
      completeQRWitnessQFinTwo * completeQRWitnessRFinTwoTwo = completeQRWitnessAFinTwoTwo := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  exact ⟨hdet, hQ, hR, hdiag, hQR,
    fun Q R hQ' hR' hdiag' hQR' ↦
      unique_orthogonal_qr_pos_diag hdet hQ' hQ hR' hR hdiag' hdiag hQR' hQR⟩

end Witnesses

end Matrix
