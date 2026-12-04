module

public import PaperLib.Analysis.Spectral.BandOperator.Basic

/-!
# Triangular $LU$ Factorization, Krylov Factors, and Hankel Determinant Formulas

Finite and infinite triangular $LU$ factorization and uniqueness for matrices with nonvanishing
leading principal minors, triangular inverses, left and right Krylov factorizations of generalized
Hankel matrices of $(r, q)$-band matrices, exact product formulas for generalized Hankel
determinants, and determinant reconstruction of the extreme $q$-th subdiagonal.

## Main declarations

- `IsLowerTriangularInf`, `IsLowerUnitriangularInf`, `IsUpperTriangularInf`,
  `IsUpperNonsingularInf`: triangularity and nonsingularity predicates on `Matrix ℕ ℕ R`.
- `leadingSubmatrix`, `eq_of_isLowerTriangular_mul_eq`, `luFin`, `exists_lu_fin_iff`,
  `det_leadingSubmatrix_eq_prod_of_lu`, `luLower`, `luUpper`, `isLowerUnitriangularInf_luLower`,
  `isUpperNonsingularInf_luUpper`, `lu_mul_apply`, `luUpper_zero_zero`, `luUpper_diag_mul_det`,
  `luUpper_diag_eq_det_div`, `det_submatrix_eq_prod_luUpper_diag`, `eq_luLower_and_eq_luUpper`.
- `invLowerUnitriangular`, `isLowerUnitriangularInf_invLowerUnitriangular`,
  `sum_invLowerUnitriangular_mul`, `sum_mul_invLowerUnitriangular`,
  `eq_invLowerUnitriangular_of_sum_mul_eq`, `invUpperNonsingular`,
  `isUpperNonsingularInf_invUpperNonsingular`, `invUpperNonsingular_diag`,
  `sum_invUpperNonsingular_mul`, `sum_mul_invUpperNonsingular`,
  `eq_invUpperNonsingular_of_sum_mul_eq`.
- `leftKrylov`, `rightKrylov`, `isLowerUnitriangularInf_leftKrylov`,
  `rightKrylov_apply_eq_zero_of_gt`, `isUpperTriangularInf_rightKrylov`, `rightKrylov_diag`,
  `rightKrylov_diag_eq_prod_sub`, `rightKrylov_diag_add_q`, `rightKrylov_diag_ne_zero`,
  `isUpperNonsingularInf_rightKrylov`, `hankelEntry_moment_eq_krylov_mul`,
  `leftKrylov_eq_luLower`, `rightKrylov_eq_luUpper`, `hankelDet_moment_eq_prod_rightKrylov`,
  `hankelDetExt_moment_eq_prod_rightKrylov`, `hankelDet_moment_ne_zero`, `hankelDet_moment_lt_q`,
  `hankelDet_moment_add_q_eq_prod`, `hankelDet_moment_add_q_eq_block_prod`,
  `hankelDet_moment_q_one`, `hankelDetExt_moment_add_q`, `subdiag_eq_hankelDet_div`,
  `subdiag_eq_hankelDet_div_of_pos`, `subdiag_zero_eq_hankelDet`.
- `witnessJacobiLinear`, `isBandMatrix_witnessJacobiLinear`, `hankelDet_witnessJacobiLinear_two`,
  `subdiag_witnessJacobiLinear_one`, `not_isLowerUnitriangularInf_zero`,
  `not_isUpperNonsingularInf_zero`.
-/

public section

noncomputable section

namespace BandOperator

/-! ### Triangular Matrix Predicates on `Matrix ℕ ℕ R` -/

section TriangularInf

variable {R : Type*}

/-- An infinite matrix `A : Matrix ℕ ℕ R` is lower-triangular if `A i j = 0` for all `i < j`. -/
def IsLowerTriangularInf [Zero R] (A : Matrix ℕ ℕ R) : Prop := ∀ i j, i < j → A i j = 0

theorem isLowerTriangularInf_def [Zero R] (A : Matrix ℕ ℕ R) :
    IsLowerTriangularInf A = (∀ i j, i < j → A i j = 0) := by rfl

@[simp, grind =] theorem isLowerTriangularInf_iff [Zero R] {A : Matrix ℕ ℕ R} :
    IsLowerTriangularInf A ↔ ∀ i j, i < j → A i j = 0 := Iff.rfl

theorem IsLowerTriangularInf.apply_eq_zero [Zero R] {A : Matrix ℕ ℕ R}
    (hA : IsLowerTriangularInf A) {i j : ℕ} (hij : i < j) : A i j = 0 := hA i j hij

/-- Every lower-triangular `Matrix ℕ ℕ R` is row-finite. -/
theorem IsLowerTriangularInf.isRowFinite [Zero R] {A : Matrix ℕ ℕ R}
    (hA : IsLowerTriangularInf A) : A.IsRowFinite := fun i ↦
  (Finset.range (i + 1)).finite_toSet.subset fun _ hj ↦ by
    rw [Finset.mem_coe, Finset.mem_range]; by_contra h; exact hj (hA.apply_eq_zero (by omega))

/-- An infinite matrix `A : Matrix ℕ ℕ R` is lower-unitriangular if `A i j = 0` for `i < j` and
`A i i = 1` for all `i`. -/
def IsLowerUnitriangularInf [Zero R] [One R] (A : Matrix ℕ ℕ R) : Prop :=
  (∀ i j, i < j → A i j = 0) ∧ ∀ i, A i i = 1

theorem isLowerUnitriangularInf_def [Zero R] [One R] (A : Matrix ℕ ℕ R) :
    IsLowerUnitriangularInf A = ((∀ i j, i < j → A i j = 0) ∧ ∀ i, A i i = 1) := by rfl

@[simp, grind =] theorem isLowerUnitriangularInf_iff [Zero R] [One R] {A : Matrix ℕ ℕ R} :
    IsLowerUnitriangularInf A ↔ (∀ i j, i < j → A i j = 0) ∧ ∀ i, A i i = 1 := Iff.rfl

theorem IsLowerUnitriangularInf.apply_eq_zero [Zero R] [One R] {A : Matrix ℕ ℕ R}
    (hA : IsLowerUnitriangularInf A) {i j : ℕ} (hij : i < j) : A i j = 0 := hA.1 i j hij

theorem IsLowerUnitriangularInf.diag [Zero R] [One R] {A : Matrix ℕ ℕ R}
    (hA : IsLowerUnitriangularInf A) (i : ℕ) : A i i = 1 := hA.2 i

theorem IsLowerUnitriangularInf.isLowerTriangularInf [Zero R] [One R] {A : Matrix ℕ ℕ R}
    (hA : IsLowerUnitriangularInf A) : IsLowerTriangularInf A := hA.1

/-- Every lower-unitriangular `Matrix ℕ ℕ R` is row-finite. -/
theorem IsLowerUnitriangularInf.isRowFinite [Zero R] [One R] {A : Matrix ℕ ℕ R}
    (hA : IsLowerUnitriangularInf A) : A.IsRowFinite := hA.isLowerTriangularInf.isRowFinite

/-- An infinite matrix `B : Matrix ℕ ℕ R` is upper-triangular if `B i j = 0` for all `j < i`. -/
def IsUpperTriangularInf [Zero R] (B : Matrix ℕ ℕ R) : Prop := ∀ i j, j < i → B i j = 0

theorem isUpperTriangularInf_def [Zero R] (B : Matrix ℕ ℕ R) :
    IsUpperTriangularInf B = (∀ i j, j < i → B i j = 0) := by rfl

@[simp, grind =] theorem isUpperTriangularInf_iff [Zero R] {B : Matrix ℕ ℕ R} :
    IsUpperTriangularInf B ↔ ∀ i j, j < i → B i j = 0 := Iff.rfl

theorem IsUpperTriangularInf.apply_eq_zero [Zero R] {B : Matrix ℕ ℕ R}
    (hB : IsUpperTriangularInf B) {i j : ℕ} (hji : j < i) : B i j = 0 := hB i j hji

/-- Every upper-triangular `Matrix ℕ ℕ R` is column-finite. -/
theorem IsUpperTriangularInf.isColFinite [Zero R] {B : Matrix ℕ ℕ R}
    (hB : IsUpperTriangularInf B) : B.IsColFinite := fun j ↦
  (Finset.range (j + 1)).finite_toSet.subset fun _ hi ↦ by
    rw [Finset.mem_coe, Finset.mem_range]; by_contra h; exact hi (hB.apply_eq_zero (by omega))

/-- An infinite matrix `B : Matrix ℕ ℕ K` over a field `K` is upper-nonsingular if it is
upper-triangular and all its diagonal entries are nonzero. -/
def IsUpperNonsingularInf {K : Type*} [Field K] (B : Matrix ℕ ℕ K) : Prop :=
  (∀ i j, j < i → B i j = 0) ∧ ∀ j, B j j ≠ 0

theorem isUpperNonsingularInf_def {K : Type*} [Field K] (B : Matrix ℕ ℕ K) :
    IsUpperNonsingularInf B = ((∀ i j, j < i → B i j = 0) ∧ ∀ j, B j j ≠ 0) := by rfl

@[simp, grind =] theorem isUpperNonsingularInf_iff {K : Type*} [Field K] {B : Matrix ℕ ℕ K} :
    IsUpperNonsingularInf B ↔ (∀ i j, j < i → B i j = 0) ∧ ∀ j, B j j ≠ 0 := Iff.rfl

theorem IsUpperNonsingularInf.apply_eq_zero {K : Type*} [Field K] {B : Matrix ℕ ℕ K}
    (hB : IsUpperNonsingularInf B) {i j : ℕ} (hji : j < i) : B i j = 0 := hB.1 i j hji

theorem IsUpperNonsingularInf.diag_ne_zero {K : Type*} [Field K] {B : Matrix ℕ ℕ K}
    (hB : IsUpperNonsingularInf B) (j : ℕ) : B j j ≠ 0 := hB.2 j

theorem IsUpperNonsingularInf.isUpperTriangularInf {K : Type*} [Field K] {B : Matrix ℕ ℕ K}
    (hB : IsUpperNonsingularInf B) : IsUpperTriangularInf B := hB.1

/-- Every upper-nonsingular `Matrix ℕ ℕ K` is column-finite. -/
theorem IsUpperNonsingularInf.isColFinite {K : Type*} [Field K] {B : Matrix ℕ ℕ K}
    (hB : IsUpperNonsingularInf B) : B.IsColFinite := hB.isUpperTriangularInf.isColFinite

end TriangularInf

/-! ### Finite and Infinite $LU$ Factorization and Uniqueness -/

section LUFactorization

/-- The `(k + 1) × (k + 1)` leading principal submatrix of `H : Matrix ℕ ℕ R`. -/
def leadingSubmatrix {R : Type*} (H : Matrix ℕ ℕ R) (k : ℕ) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) R := Matrix.of fun i j ↦ H i.1 j.1

theorem leadingSubmatrix_def {R : Type*} (H : Matrix ℕ ℕ R) (k : ℕ) :
    leadingSubmatrix H k = Matrix.of fun i j ↦ H i.1 j.1 := by rfl

@[simp, grind =] theorem leadingSubmatrix_apply {R : Type*} (H : Matrix ℕ ℕ R) (k : ℕ)
    (i j : Fin (k + 1)) : leadingSubmatrix H k i j = H i.1 j.1 := by rfl

theorem leadingSubmatrix_hankelMatrix {R : Type*} (r q : ℕ) (S : ℕ → ℕ → ℕ → R) (k : ℕ) :
    leadingSubmatrix (hankelMatrix r q S) k = hankelSubmatrix r q S k := by ext i j; simp

private lemma sum_fin_eq_sum_finset {R : Type*} [AddCommMonoid R] {n : ℕ} (S : Finset ℕ)
    (hS : ∀ s ∈ S, s < n) (f : ℕ → R) (g : Fin n → R)
    (hg : ∀ s (hs : s < n), s ∈ S → g ⟨s, hs⟩ = f s) (hg0 : ∀ s : Fin n, s.1 ∉ S → g s = 0) :
    ∑ s : Fin n, g s = ∑ s ∈ S, f s := by
  classical
  rw [Finset.sum_congr rfl fun s _ ↦ (by by_cases hs : s.1 ∈ S <;> simp [hs, hg s.1 s.isLt, hg0 s] :
      g s = if s.1 ∈ S then f s.1 else 0),
    Fin.sum_univ_eq_sum_range fun x ↦ if x ∈ S then f x else 0,
    ← Finset.sum_subset fun s hs ↦ Finset.mem_range.mpr (hS s hs)]
  · exact Finset.sum_congr rfl fun s hs ↦ by simp [hs]
  · intro s _ hnot; simp [hnot]

private lemma sum_fin_castLE_eq {R : Type*} [AddCommMonoid R] {k n : ℕ} (hkn : k ≤ n)
    (g : Fin n → R) (hg0 : ∀ s : Fin n, k ≤ s.1 → g s = 0) :
    ∑ s : Fin k, g (Fin.castLE hkn s) = ∑ s : Fin n, g s := by
  let emb : Fin k ↪ Fin n := ⟨Fin.castLE hkn, Fin.castLE_injective hkn⟩
  rw [show ∑ s : Fin k, g (Fin.castLE hkn s) = ∑ x ∈ Finset.univ.map emb, g x from
    (Finset.sum_map Finset.univ emb g).symm]
  refine Finset.sum_subset (Finset.subset_univ _) fun s _ hnot ↦ hg0 s (by
    by_contra hlt
    exact hnot (Finset.mem_map.mpr ⟨⟨s.1, Nat.lt_of_not_le hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩))

private lemma mul_apply_eq_sum_range_min {R : Type*} [CommRing R] {k : ℕ}
    {A B : Matrix (Fin (k + 1)) (Fin (k + 1)) R} (hA : A.IsLowerTriangular)
    (hB : B.IsUpperTriangular) {i j : ℕ} (hi : i ≤ k) (hj : j ≤ k) (f : ℕ → R)
    (hf : ∀ s (hs : s ≤ min i j),
      f s = A ⟨i, by omega⟩ ⟨s, by omega⟩ * B ⟨s, by omega⟩ ⟨j, by omega⟩) :
    ∑ s ∈ Finset.range (min i j + 1), f s = (A * B) ⟨i, by omega⟩ ⟨j, by omega⟩ := by
  rw [Matrix.mul_apply]
  exact (sum_fin_eq_sum_finset (Finset.range (min i j + 1))
    (fun s hs ↦ by rw [Finset.mem_range] at hs; omega) f
    (fun s ↦ A ⟨i, by omega⟩ s * B s ⟨j, by omega⟩)
    (fun s _ hm ↦ (hf s (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))).symm)
    (fun s hnot ↦ by
      rw [Finset.mem_range, not_lt] at hnot; rcases lt_or_ge i s.1 with his | _
      · rw [hA (Fin.mk_lt_mk.mpr his), zero_mul]
      · rw [hB (Fin.mk_lt_mk.mpr (by omega : j < s.1)), mul_zero])).symm

private lemma det_eq_one_of_isLowerTriangular {R : Type*} [CommRing R] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsLowerTriangular) (hdiag : ∀ i, A i i = 1) :
    A.det = 1 := by rw [Matrix.det_of_isLowerTriangular A hA]; simp [hdiag]

variable {K : Type*} [Field K]

private lemma isUnit_det_lower {n : ℕ} {A : Matrix (Fin n) (Fin n) K}
    (hA : A.IsLowerTriangular) (hdiag : ∀ i, A i i ≠ 0) : IsUnit A.det :=
  isUnit_iff_ne_zero.mpr (by rw [Matrix.det_of_isLowerTriangular A hA]
                             exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hdiag i)

private lemma isUnit_det_upper {n : ℕ} {B : Matrix (Fin n) (Fin n) K}
    (hB : B.IsUpperTriangular) (hdiag : ∀ j, B j j ≠ 0) : IsUnit B.det :=
  isUnit_iff_ne_zero.mpr (by rw [Matrix.det_of_isUpperTriangular hB]
                             exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ hdiag j)

/-- Uniqueness of finite triangular $LU$ factorizations over a field `K`: if `A₁, A₂` are
lower-unitriangular and `B₁, B₂` are upper-triangular with `B₁` having nonzero diagonal and
`A₁ * B₁ = A₂ * B₂`, then `A₁ = A₂` and `B₁ = B₂`. -/
theorem eq_of_isLowerTriangular_mul_eq {n : ℕ} {A₁ A₂ B₁ B₂ : Matrix (Fin n) (Fin n) K}
    (hA₁ : A₁.IsLowerTriangular) (hA₁_diag : ∀ i, A₁ i i = 1)
    (hA₂ : A₂.IsLowerTriangular) (hA₂_diag : ∀ i, A₂ i i = 1)
    (hB₁ : B₁.IsUpperTriangular) (hB₁_diag : ∀ j, B₁ j j ≠ 0)
    (hB₂ : B₂.IsUpperTriangular) (heq : A₁ * B₁ = A₂ * B₂) : A₁ = A₂ ∧ B₁ = B₂ := by
  have hA₂_det := isUnit_det_lower hA₂ fun i ↦ by rw [hA₂_diag i]; exact one_ne_zero
  have hB₁_det := isUnit_det_upper hB₁ hB₁_diag
  have hD_eq : A₂⁻¹ * A₁ = B₂ * B₁⁻¹ := by
    calc A₂⁻¹ * A₁ = A₂⁻¹ * ((A₁ * B₁) * B₁⁻¹) := by
          rw [Matrix.mul_assoc A₁ B₁ B₁⁻¹, Matrix.mul_nonsing_inv B₁ hB₁_det, Matrix.mul_one]
      _ = (A₂⁻¹ * A₂) * (B₂ * B₁⁻¹) := by rw [heq]; simp only [Matrix.mul_assoc]
      _ = B₂ * B₁⁻¹ := by rw [Matrix.nonsing_inv_mul A₂ hA₂_det, Matrix.one_mul]
  cases (A₂.isUnit_iff_isUnit_det.mpr hA₂_det).nonempty_invertible
  cases (B₁.isUnit_iff_isUnit_det.mpr hB₁_det).nonempty_invertible
  have hA₂_inv := Matrix.blockTriangular_inv_of_blockTriangular hA₂
  have hB₁_inv := Matrix.blockTriangular_inv_of_blockTriangular hB₁
  have hdm : ∀ {X Y : Matrix (Fin n) (Fin n) K}, X.IsLowerTriangular → Y.IsLowerTriangular →
      ∀ i, (X * Y) i i = X i i * Y i i := fun hX hY i ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · intro s _ hs; rcases lt_or_gt_of_ne hs with h | h
      · rw [hY h, mul_zero]
      · rw [hX h, zero_mul]
    · intro h; exact False.elim (h (Finset.mem_univ i))
  have hD_one : A₂⁻¹ * A₁ = 1 := by
    ext i j; rcases lt_trichotomy i j with hij | rfl | hij
    · rw [(hA₂_inv.mul hA₁) hij, Matrix.one_apply_ne hij.ne]
    · rw [hdm hA₂_inv hA₁ i, hA₁_diag i, mul_one, Matrix.one_apply_eq]
      have h1 : (A₂⁻¹ * A₂) i i = 1 := by
        rw [Matrix.nonsing_inv_mul A₂ hA₂_det, Matrix.one_apply_eq]
      rwa [hdm hA₂_inv hA₂ i, hA₂_diag i, mul_one] at h1
    · rw [hD_eq, (hB₂.mul hB₁_inv) hij, Matrix.one_apply_ne hij.ne']
  exact ⟨by calc A₁ = (A₂ * A₂⁻¹) * A₁ := by rw [Matrix.mul_nonsing_inv A₂ hA₂_det, Matrix.one_mul]
      _ = A₂ := by rw [Matrix.mul_assoc, hD_one, Matrix.mul_one],
    by calc B₁ = 1 * B₁ := (Matrix.one_mul _).symm
      _ = (B₂ * B₁⁻¹) * B₁ := by rw [← hD_eq.symm.trans hD_one]
      _ = B₂ := by rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul B₁ hB₁_det, Matrix.mul_one]⟩

/-- Canonical inductive construction of the `(k + 1) × (k + 1)` leading $LU$ factor pair
`(A_k, B_k)` for `H : Matrix ℕ ℕ K` via bordering and Schur complement. -/
def luFin (H : Matrix ℕ ℕ K) :
    (k : ℕ) → Matrix (Fin (k + 1)) (Fin (k + 1)) K × Matrix (Fin (k + 1)) (Fin (k + 1)) K
  | 0 => (1, leadingSubmatrix H 0)
  | k + 1 =>
    let p := luFin H k
    let u : Matrix (Fin (k + 1)) (Fin 1) K := Matrix.of fun i _ ↦ H i.1 (k + 1)
    let v : Matrix (Fin 1) (Fin (k + 1)) K := Matrix.of fun _ j ↦ H (k + 1) j.1
    let d : Matrix (Fin 1) (Fin 1) K := Matrix.of fun _ _ ↦ H (k + 1) (k + 1)
    (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks p.1 0 (v * p.2⁻¹) 1),
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks p.2 (p.1⁻¹ * u) 0 (d - v * p.2⁻¹ * p.1⁻¹ * u)))

private lemma luFin_tri (H : Matrix ℕ ℕ K) (k : ℕ) :
    ((luFin H k).1.IsLowerTriangular ∧ ∀ i, (luFin H k).1 i i = 1) ∧
      (luFin H k).2.IsUpperTriangular := by
  induction k with
  | zero => exact ⟨⟨fun i j h ↦ absurd (show i < j from h) (by omega), fun _ ↦ by simp [luFin]⟩,
      fun i j h ↦ absurd (show j < i from h) (by omega)⟩
  | succ k ih =>
    refine ⟨⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩, fun i j hij ↦ ?_⟩
    · induction i using Fin.lastCases with
      | last => induction j using Fin.lastCases with
        | last => exact absurd hij (lt_irrefl _)
        | cast j => exact absurd hij (Nat.not_lt.mpr (Nat.le_of_lt j.isLt))
      | cast i => induction j using Fin.lastCases with
        | last => simp [luFin, Matrix.reindex_apply, finSumFinEquiv_symm_apply_castSucc,
            finSumFinEquiv_symm_last]
        | cast j =>
          simp only [luFin, Matrix.reindex_apply, Matrix.submatrix_apply,
            finSumFinEquiv_symm_apply_castSucc, Matrix.fromBlocks_apply₁₁]
          exact ih.1.1 (Fin.castSucc_lt_castSucc_iff.mp hij)
    · induction i using Fin.lastCases <;> simp [luFin, Matrix.reindex_apply,
        finSumFinEquiv_symm_apply_castSucc, finSumFinEquiv_symm_last, ih.1.2]
    · induction i using Fin.lastCases with
      | last => induction j using Fin.lastCases with
        | last => exact absurd hij (lt_irrefl _)
        | cast j => simp [luFin, Matrix.reindex_apply, finSumFinEquiv_symm_apply_castSucc,
            finSumFinEquiv_symm_last]
      | cast i => induction j using Fin.lastCases with
        | last => exact absurd hij (Nat.not_lt.mpr (Nat.le_of_lt i.isLt))
        | cast j =>
          simp only [luFin, Matrix.reindex_apply, Matrix.submatrix_apply,
            finSumFinEquiv_symm_apply_castSucc, Matrix.fromBlocks_apply₁₁]
          exact ih.2 (Fin.castSucc_lt_castSucc_iff.mp hij)

private lemma luFin_le (H : Matrix ℕ ℕ K) {k m : ℕ} (hkm : k ≤ m) {i j : ℕ} (hi : i ≤ k)
    (hj : j ≤ k) :
    (luFin H m).1 ⟨i, by omega⟩ ⟨j, by omega⟩ = (luFin H k).1 ⟨i, by omega⟩ ⟨j, by omega⟩ ∧
      (luFin H m).2 ⟨i, by omega⟩ ⟨j, by omega⟩ = (luFin H k).2 ⟨i, by omega⟩ ⟨j, by omega⟩ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm; induction d with
  | zero => exact ⟨rfl, rfl⟩
  | succ d ih =>
    have hs : ∀ x y : Fin (k + d + 1),
        (luFin H (k + d + 1)).1 x.castSucc y.castSucc = (luFin H (k + d)).1 x y ∧
        (luFin H (k + d + 1)).2 x.castSucc y.castSucc = (luFin H (k + d)).2 x y := fun _ _ ↦ by
      simp [luFin, Matrix.reindex_apply, finSumFinEquiv_symm_apply_castSucc]
    exact ⟨(hs ⟨i, by omega⟩ ⟨j, by omega⟩).1.trans (ih (by omega)).1,
      (hs ⟨i, by omega⟩ ⟨j, by omega⟩).2.trans (ih (by omega)).2⟩

private lemma luFin_mul_and_diag_ne_zero {H : Matrix ℕ ℕ K} :
    ∀ k : ℕ, (∀ m ≤ k, (leadingSubmatrix H m).det ≠ 0) →
      (luFin H k).1 * (luFin H k).2 = leadingSubmatrix H k ∧ ∀ j, (luFin H k).2 j j ≠ 0
  | 0, hH => by
    refine ⟨by simp [luFin], fun j ↦ ?_⟩
    obtain rfl : j = 0 := Fin.ext (Nat.lt_one_iff.mp j.isLt)
    have h0 := hH 0 (le_refl 0); rwa [Matrix.det_fin_one, leadingSubmatrix_apply] at h0
  | k + 1, hH => by
    obtain ⟨hmul_k, hdiag_k⟩ := luFin_mul_and_diag_ne_zero k fun m hm ↦ hH m (Nat.le_succ_of_le hm)
    have hA_u := isUnit_det_lower (luFin_tri H k).1.1 fun i ↦ by
      rw [(luFin_tri H k).1.2 i]; exact one_ne_zero
    have hB_u := isUnit_det_upper (luFin_tri H k).2 hdiag_k
    have hmul_s : (luFin H (k + 1)).1 * (luFin H (k + 1)).2 = leadingSubmatrix H (k + 1) := by
      let u : Matrix (Fin (k + 1)) (Fin 1) K := Matrix.of fun i _ ↦ H i.1 (k + 1)
      let v : Matrix (Fin 1) (Fin (k + 1)) K := Matrix.of fun _ j ↦ H (k + 1) j.1
      let d : Matrix (Fin 1) (Fin 1) K := Matrix.of fun _ _ ↦ H (k + 1) (k + 1)
      change Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (luFin H k).1 0 (v * (luFin H k).2⁻¹) 1) *
        Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks (luFin H k).2
          ((luFin H k).1⁻¹ * u) 0 (d - v * (luFin H k).2⁻¹ * (luFin H k).1⁻¹ * u)) = _
      rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
        Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, Matrix.one_mul]
      rw [hmul_k, Matrix.mul_nonsing_inv_cancel_left _ _ hA_u,
        Matrix.nonsing_inv_mul_cancel_right _ _ hB_u,
        ← Matrix.mul_assoc (v * (luFin H k).2⁻¹) (luFin H k).1⁻¹ u, add_sub_cancel]
      ext i j; induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
        simp [u, v, d, Matrix.submatrix_apply, finSumFinEquiv_symm_apply_castSucc,
          finSumFinEquiv_symm_last]
    refine ⟨hmul_s, fun j ↦ ?_⟩
    have hdet : (luFin H (k + 1)).2.det ≠ 0 := by
      have hm : (luFin H (k + 1)).1.det * (luFin H (k + 1)).2.det =
          (leadingSubmatrix H (k + 1)).det := by rw [← Matrix.det_mul, hmul_s]
      rw [det_eq_one_of_isLowerTriangular (luFin_tri H (k + 1)).1.1 (luFin_tri H (k + 1)).1.2,
        one_mul] at hm
      rw [hm]; exact hH (k + 1) (le_refl (k + 1))
    rw [Matrix.det_of_isUpperTriangular (luFin_tri H (k + 1)).2, Finset.prod_ne_zero_iff] at hdet
    exact hdet j (Finset.mem_univ j)

/-- If `leadingSubmatrix H k` factors as `A * B` with `A` lower-unitriangular and `B`
upper-triangular, then for `m ≤ k`, `(leadingSubmatrix H m).det = ∏ j, B j j`. -/
theorem det_leadingSubmatrix_eq_prod_of_lu {H : Matrix ℕ ℕ K} {k : ℕ}
    {A B : Matrix (Fin (k + 1)) (Fin (k + 1)) K}
    (hA : A.IsLowerTriangular) (hA_diag : ∀ i, A i i = 1)
    (hB : B.IsUpperTriangular) (hAB : A * B = leadingSubmatrix H k) {m : ℕ} (hm : m ≤ k) :
    (leadingSubmatrix H m).det =
      ∏ j : Fin (m + 1), B (Fin.castLE (Nat.succ_le_succ hm) j)
        (Fin.castLE (Nat.succ_le_succ hm) j) := by
  let f : Fin (m + 1) → Fin (k + 1) := Fin.castLE (Nat.succ_le_succ hm)
  have hsub : leadingSubmatrix H m = (A.submatrix f f) * (B.submatrix f f) := by
    have hmul : (A.submatrix f f) * (B.submatrix f f) = (A * B).submatrix f f := by
      ext i j; rw [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.mul_apply]
      exact sum_fin_castLE_eq (Nat.succ_le_succ hm) (fun s ↦ A (f i) s * B s (f j)) fun s hs ↦ by
        rw [hA (by change i.1 < s.1; omega), zero_mul]
    rw [hmul, hAB]; ext i j; rfl
  have hAm : (A.submatrix f f).IsLowerTriangular := fun _ _ h ↦ hA h
  have hBm : (B.submatrix f f).IsUpperTriangular := fun _ _ h ↦ hB h
  rw [hsub, Matrix.det_mul, det_eq_one_of_isLowerTriangular hAm (fun i ↦ hA_diag (f i)),
    one_mul, Matrix.det_of_isUpperTriangular hBm]; rfl

/-- Finite $LU$ characterization: `leadingSubmatrix H k` admits a factorization `A * B` with `A`
lower-unitriangular and `B` upper-triangular with nonzero diagonal iff all minors `m ≤ k` are
nonzero. -/
theorem exists_lu_fin_iff (H : Matrix ℕ ℕ K) (k : ℕ) :
    (∃ A B : Matrix (Fin (k + 1)) (Fin (k + 1)) K,
      A.IsLowerTriangular ∧ (∀ i, A i i = 1) ∧
      B.IsUpperTriangular ∧ (∀ j, B j j ≠ 0) ∧ A * B = leadingSubmatrix H k) ↔
      ∀ m ≤ k, (leadingSubmatrix H m).det ≠ 0 :=
  ⟨fun ⟨_, _, hA, hAd, hB, hBd, hAB⟩ m hm ↦ by
      rw [det_leadingSubmatrix_eq_prod_of_lu hA hAd hB hAB hm]
      exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hBd _,
   fun hH ↦ ⟨(luFin H k).1, (luFin H k).2, (luFin_tri H k).1.1, (luFin_tri H k).1.2,
      (luFin_tri H k).2, (luFin_mul_and_diag_ne_zero k hH).2,
      (luFin_mul_and_diag_ne_zero k hH).1⟩⟩

/-- Canonical infinite lower-unitriangular $LU$ factor `luLower H : Matrix ℕ ℕ K`. -/
def luLower (H : Matrix ℕ ℕ K) : Matrix ℕ ℕ K :=
  Matrix.of fun i j ↦ (luFin H (max i j)).1 ⟨i, Nat.lt_succ_of_le (le_max_left i j)⟩
    ⟨j, Nat.lt_succ_of_le (le_max_right i j)⟩

theorem luLower_def (H : Matrix ℕ ℕ K) (i j : ℕ) :
    luLower H i j = (luFin H (max i j)).1 ⟨i, Nat.lt_succ_of_le (le_max_left i j)⟩
      ⟨j, Nat.lt_succ_of_le (le_max_right i j)⟩ := by rfl

/-- Canonical infinite upper-triangular $LU$ factor `luUpper H : Matrix ℕ ℕ K`. -/
def luUpper (H : Matrix ℕ ℕ K) : Matrix ℕ ℕ K :=
  Matrix.of fun i j ↦ (luFin H (max i j)).2 ⟨i, Nat.lt_succ_of_le (le_max_left i j)⟩
    ⟨j, Nat.lt_succ_of_le (le_max_right i j)⟩

theorem luUpper_def (H : Matrix ℕ ℕ K) (i j : ℕ) :
    luUpper H i j = (luFin H (max i j)).2 ⟨i, Nat.lt_succ_of_le (le_max_left i j)⟩
      ⟨j, Nat.lt_succ_of_le (le_max_right i j)⟩ := by rfl

theorem luLower_eq_luFin (H : Matrix ℕ ℕ K) {k i j : ℕ} (hi : i ≤ k) (hj : j ≤ k) :
    luLower H i j = (luFin H k).1 ⟨i, by omega⟩ ⟨j, by omega⟩ :=
  luLower_def H i j ▸ (luFin_le H (max_le hi hj) (le_max_left i j) (le_max_right i j)).1.symm

theorem luUpper_eq_luFin (H : Matrix ℕ ℕ K) {k i j : ℕ} (hi : i ≤ k) (hj : j ≤ k) :
    luUpper H i j = (luFin H k).2 ⟨i, by omega⟩ ⟨j, by omega⟩ :=
  luUpper_def H i j ▸ (luFin_le H (max_le hi hj) (le_max_left i j) (le_max_right i j)).2.symm

/-- `luLower H` is always lower-unitriangular. -/
theorem isLowerUnitriangularInf_luLower (H : Matrix ℕ ℕ K) : IsLowerUnitriangularInf (luLower H) :=
  ⟨fun i j hij ↦ by rw [luLower_def]; exact (luFin_tri H (max i j)).1.1 (Fin.mk_lt_mk.mpr hij),
   fun i ↦ by rw [luLower_def]; exact (luFin_tri H (max i i)).1.2 _⟩

/-- If all leading principal minors of `H` are nonzero, `luUpper H` is upper-nonsingular. -/
theorem isUpperNonsingularInf_luUpper {H : Matrix ℕ ℕ K}
    (hH : ∀ k, (leadingSubmatrix H k).det ≠ 0) : IsUpperNonsingularInf (luUpper H) :=
  ⟨fun i j hji ↦ by rw [luUpper_def]; exact (luFin_tri H (max i j)).2 (Fin.mk_lt_mk.mpr hji),
   fun j ↦ by
     rw [luUpper_def]; exact (luFin_mul_and_diag_ne_zero (max j j) fun m _ ↦ hH m).2 _⟩

/-- Entrywise finite-sum factorization `∑ s ≤ min i j, luLower H i s * luUpper H s j = H i j`. -/
theorem lu_mul_apply {H : Matrix ℕ ℕ K} (hH : ∀ k, (leadingSubmatrix H k).det ≠ 0) (i j : ℕ) :
    ∑ s ∈ Finset.range (min i j + 1), luLower H i s * luUpper H s j = H i j := by
  let k := max i j
  rw [mul_apply_eq_sum_range_min (luFin_tri H k).1.1 (luFin_tri H k).2 (le_max_left i j)
    (le_max_right i j) _ fun s hs ↦ by
      rw [luLower_eq_luFin H (le_max_left i j) (by omega),
        luUpper_eq_luFin H (by omega) (le_max_right i j)],
    (luFin_mul_and_diag_ne_zero k fun m _ ↦ hH m).1, leadingSubmatrix_apply]

/-- Determinant product formula `det H_k = ∏ j ≤ k, luUpper H j j`. -/
theorem det_submatrix_eq_prod_luUpper_diag {H : Matrix ℕ ℕ K}
    (hH : ∀ k, (leadingSubmatrix H k).det ≠ 0) (k : ℕ) :
    (leadingSubmatrix H k).det = ∏ j ∈ Finset.range (k + 1), luUpper H j j := by
  rw [det_leadingSubmatrix_eq_prod_of_lu (H := H) (k := k) (luFin_tri H k).1.1 (luFin_tri H k).1.2
    (luFin_tri H k).2 (luFin_mul_and_diag_ne_zero k fun m _ ↦ hH m).1 (le_refl k)]
  simp_rw [fun j : Fin (k + 1) ↦
    (luUpper_eq_luFin H (Nat.le_of_lt_succ j.isLt) (Nat.le_of_lt_succ j.isLt)).symm]
  exact Fin.prod_univ_eq_prod_range (fun j ↦ luUpper H j j) (k + 1)

/-- Base diagonal entry `luUpper H 0 0 = det H_0`. -/
theorem luUpper_zero_zero (H : Matrix ℕ ℕ K) : luUpper H 0 0 = (leadingSubmatrix H 0).det := by
  rw [luUpper_eq_luFin H (le_refl 0) (le_refl 0)]; simp [luFin]

/-- Inductive determinant ratio formula `luUpper H (k + 1) (k + 1) * det H_k = det H_{k+1}`. -/
theorem luUpper_diag_mul_det {H : Matrix ℕ ℕ K} (hH : ∀ k, (leadingSubmatrix H k).det ≠ 0)
    (k : ℕ) :
    luUpper H (k + 1) (k + 1) * (leadingSubmatrix H k).det = (leadingSubmatrix H (k + 1)).det := by
  rw [det_submatrix_eq_prod_luUpper_diag hH (k + 1), Finset.prod_range_succ,
    ← det_submatrix_eq_prod_luUpper_diag hH k, mul_comm]

/-- Quotient expression `luUpper H (k + 1) (k + 1) = det H_{k+1} / det H_k`. -/
theorem luUpper_diag_eq_det_div {H : Matrix ℕ ℕ K} (hH : ∀ k, (leadingSubmatrix H k).det ≠ 0)
    (k : ℕ) :
    luUpper H (k + 1) (k + 1) = (leadingSubmatrix H (k + 1)).det / (leadingSubmatrix H k).det :=
  eq_div_of_mul_eq (hH k) (luUpper_diag_mul_det hH k)

/-- Uniqueness of the infinite $LU$ factorization `H = A * B`. -/
theorem eq_luLower_and_eq_luUpper {H A B : Matrix ℕ ℕ K}
    (hH : ∀ k, (leadingSubmatrix H k).det ≠ 0) (hA : IsLowerUnitriangularInf A)
    (hB : IsUpperTriangularInf B)
    (hAB : ∀ i j, ∑ s ∈ Finset.range (min i j + 1), A i s * B s j = H i j) :
    A = luLower H ∧ B = luUpper H := by
  have hfin : ∀ k : ℕ, leadingSubmatrix A k = (luFin H k).1 ∧
      leadingSubmatrix B k = (luFin H k).2 := fun k ↦ by
    have hAk : (leadingSubmatrix A k).IsLowerTriangular := fun _ _ hij ↦ hA.apply_eq_zero hij
    have hBk : (leadingSubmatrix B k).IsUpperTriangular := fun _ _ hij ↦ hB.apply_eq_zero hij
    have hmul : leadingSubmatrix A k * leadingSubmatrix B k = leadingSubmatrix H k := by
      ext i j; rw [← mul_apply_eq_sum_range_min hAk hBk (Nat.le_of_lt_succ i.isLt)
        (Nat.le_of_lt_succ j.isLt) (fun s ↦ A i.1 s * B s j.1) (fun _ _ ↦ rfl), hAB i.1 j.1]; rfl
    exact (eq_of_isLowerTriangular_mul_eq (luFin_tri H k).1.1 (luFin_tri H k).1.2 hAk
      (fun i ↦ hA.diag i.1) (luFin_tri H k).2 (luFin_mul_and_diag_ne_zero k fun m _ ↦ hH m).2 hBk
      ((luFin_mul_and_diag_ne_zero k fun m _ ↦ hH m).1.trans hmul.symm)).imp Eq.symm Eq.symm
  exact ⟨Matrix.ext fun i j ↦ by
      simpa [leadingSubmatrix_apply, luLower_def] using
        congrFun (congrFun (hfin (max i j)).1 ⟨i, Nat.lt_succ_of_le (le_max_left i j)⟩)
          ⟨j, Nat.lt_succ_of_le (le_max_right i j)⟩,
    Matrix.ext fun i j ↦ by
      simpa [leadingSubmatrix_apply, luUpper_def] using
        congrFun (congrFun (hfin (max i j)).2 ⟨i, Nat.lt_succ_of_le (le_max_left i j)⟩)
          ⟨j, Nat.lt_succ_of_le (le_max_right i j)⟩⟩

end LUFactorization

/-! ### Infinite Triangular Inverses -/

section TriangularInverses

variable {K : Type*} [Field K]

private def triInv (M : Matrix ℕ ℕ K) : Matrix ℕ ℕ K :=
  Matrix.of fun i j ↦ (leadingSubmatrix M (max i j))⁻¹
    ⟨i, Nat.lt_succ_of_le (le_max_left i j)⟩ ⟨j, Nat.lt_succ_of_le (le_max_right i j)⟩

private lemma leadingSubmatrix_triInv {M : Matrix ℕ ℕ K} (hM : IsLowerTriangularInf M)
    (hMd : ∀ i, M i i ≠ 0) (k : ℕ) : leadingSubmatrix (triInv M) k = (leadingSubmatrix M k)⁻¹ := by
  ext a b
  have hkm : max a.1 b.1 ≤ k := max_le (Nat.le_of_lt_succ a.isLt) (Nat.le_of_lt_succ b.isLt)
  let A := leadingSubmatrix M k; let f := Fin.castLE (Nat.succ_le_succ hkm)
  have hA : A.IsLowerTriangular := fun _ _ h ↦ hM.apply_eq_zero h
  have hA_det := isUnit_det_lower hA fun x ↦ hMd x.1
  cases (A.isUnit_iff_isUnit_det.mpr hA_det).nonempty_invertible
  have hA_inv := Matrix.blockTriangular_inv_of_blockTriangular hA
  have hsub : (A.submatrix f f)⁻¹ = A⁻¹.submatrix f f :=
    Matrix.inv_eq_left_inv (Matrix.ext fun i j ↦ by
      have hp : (A⁻¹ * A) (f i) (f j) = if i = j then 1 else 0 := by
        rw [Matrix.nonsing_inv_mul A hA_det, Matrix.one_apply]; simp [f, Fin.ext_iff]
      rw [Matrix.mul_apply, Matrix.one_apply, ← hp, Matrix.mul_apply]
      exact sum_fin_castLE_eq (Nat.succ_le_succ hkm) (fun s ↦ A⁻¹ (f i) s * A s (f j)) fun s hs ↦ by
        have h0 : A⁻¹ (f i) s = 0 := hA_inv (by change i.1 < s.1; omega)
        rw [h0, zero_mul])
  have hle : A.submatrix f f = leadingSubmatrix M (max a.1 b.1) := by ext x y; rfl
  rw [hle] at hsub
  simpa [triInv, A, f] using congrFun (congrFun hsub ⟨a.1, Nat.lt_succ_of_le (le_max_left a.1 b.1)⟩)
    ⟨b.1, Nat.lt_succ_of_le (le_max_right a.1 b.1)⟩

private lemma isLowerTriangularInf_triInv {M : Matrix ℕ ℕ K} (hM : IsLowerTriangularInf M)
    (hMd : ∀ i, M i i ≠ 0) : IsLowerTriangularInf (triInv M) := fun i j hij ↦ by
  let Mm := leadingSubmatrix M (max i j)
  have hMm : Mm.IsLowerTriangular := fun _ _ hab ↦ hM.apply_eq_zero hab
  cases (Mm.isUnit_iff_isUnit_det.mpr (isUnit_det_lower hMm fun a ↦ hMd a.1)).nonempty_invertible
  exact Matrix.blockTriangular_inv_of_blockTriangular hMm (Fin.mk_lt_mk.mpr hij)

private lemma sum_Icc_eq_mul_leading {P Q : Matrix ℕ ℕ K} (hP : IsLowerTriangularInf P)
    (hQ : IsLowerTriangularInf Q) {i j k : ℕ} (hi : i ≤ k) (hj : j ≤ k) :
    ∑ s ∈ Finset.Icc j i, P i s * Q s j =
      (leadingSubmatrix P k * leadingSubmatrix Q k) ⟨i, by omega⟩ ⟨j, by omega⟩ := by
  by_cases hji : j ≤ i
  · rw [Matrix.mul_apply]
    exact (sum_fin_eq_sum_finset (Finset.Icc j i) (fun s hs ↦ by rw [Finset.mem_Icc] at hs; omega)
      (fun s ↦ P i s * Q s j)
      (fun s ↦ leadingSubmatrix P k ⟨i, by omega⟩ s * leadingSubmatrix Q k s ⟨j, by omega⟩)
      (fun _ _ _ ↦ rfl) (fun s hnot ↦ by
        rw [Finset.mem_Icc, not_and_or] at hnot; rcases lt_or_ge s.1 j with h | _
        · simp [hQ.apply_eq_zero h]
        · simp [hP.apply_eq_zero (by omega : i < s.1)])).symm
  · have hPk : (leadingSubmatrix P k).IsLowerTriangular := fun _ _ h ↦ hP.apply_eq_zero h
    have hQk : (leadingSubmatrix Q k).IsLowerTriangular := fun _ _ h ↦ hQ.apply_eq_zero h
    rw [Finset.Icc_eq_empty hji, Finset.sum_empty,
      ((hPk.mul hQk) (Fin.mk_lt_mk.mpr (by omega : i < j)))]

private lemma sum_triInv_mul {M : Matrix ℕ ℕ K} (hM : IsLowerTriangularInf M)
    (hMd : ∀ i, M i i ≠ 0) (i j : ℕ) :
    ∑ s ∈ Finset.Icc j i, triInv M i s * M s j = if i = j then 1 else 0 := by
  have hMk : (leadingSubmatrix M (max i j)).IsLowerTriangular := fun _ _ h ↦ hM.apply_eq_zero h
  rw [sum_Icc_eq_mul_leading (isLowerTriangularInf_triInv hM hMd) hM (le_max_left i j)
    (le_max_right i j), leadingSubmatrix_triInv hM hMd (max i j),
    Matrix.nonsing_inv_mul _ (isUnit_det_lower hMk fun a ↦ hMd a.1), Matrix.one_apply]
  simp [Fin.ext_iff]

private lemma sum_mul_triInv {M : Matrix ℕ ℕ K} (hM : IsLowerTriangularInf M)
    (hMd : ∀ i, M i i ≠ 0) (i j : ℕ) :
    ∑ s ∈ Finset.Icc j i, M i s * triInv M s j = if i = j then 1 else 0 := by
  have hMk : (leadingSubmatrix M (max i j)).IsLowerTriangular := fun _ _ h ↦ hM.apply_eq_zero h
  rw [sum_Icc_eq_mul_leading hM (isLowerTriangularInf_triInv hM hMd) (le_max_left i j)
    (le_max_right i j), leadingSubmatrix_triInv hM hMd (max i j),
    Matrix.mul_nonsing_inv _ (isUnit_det_lower hMk fun a ↦ hMd a.1), Matrix.one_apply]
  simp [Fin.ext_iff]

private lemma leadingSubmatrix_mul_eq_one_of_tri {P Q : Matrix ℕ ℕ K}
    (hP : IsLowerTriangularInf P) (hQ : IsLowerTriangularInf Q)
    (hPQ : ∀ i j, ∑ s ∈ Finset.Icc j i, P i s * Q s j = if i = j then 1 else 0) (k : ℕ) :
    leadingSubmatrix P k * leadingSubmatrix Q k = 1 := by
  ext a b; rw [← sum_Icc_eq_mul_leading hP hQ (Nat.le_of_lt_succ a.isLt) (Nat.le_of_lt_succ b.isLt),
    hPQ a.1 b.1, Matrix.one_apply]; simp [Fin.ext_iff]

/-- Canonical lower-unitriangular two-sided inverse `invLowerUnitriangular A : Matrix ℕ ℕ K`. -/
def invLowerUnitriangular (A : Matrix ℕ ℕ K) : Matrix ℕ ℕ K := triInv A

theorem invLowerUnitriangular_def (A : Matrix ℕ ℕ K) (i j : ℕ) :
    invLowerUnitriangular A i j = (leadingSubmatrix A (max i j))⁻¹
      ⟨i, Nat.lt_succ_of_le (le_max_left i j)⟩ ⟨j, Nat.lt_succ_of_le (le_max_right i j)⟩ := by
  rfl

/-- `invLowerUnitriangular A` is lower-unitriangular whenever `A` is lower-unitriangular. -/
theorem isLowerUnitriangularInf_invLowerUnitriangular {A : Matrix ℕ ℕ K}
    (hA : IsLowerUnitriangularInf A) : IsLowerUnitriangularInf (invLowerUnitriangular A) :=
  ⟨isLowerTriangularInf_triInv hA.isLowerTriangularInf fun i ↦ by rw [hA.diag]; exact one_ne_zero,
   fun i ↦ by
     simpa [invLowerUnitriangular, hA.diag] using
       sum_triInv_mul hA.isLowerTriangularInf (fun j ↦ by rw [hA.diag]; exact one_ne_zero) i i⟩

/-- Finite-sum left inverse identity for `invLowerUnitriangular A`. -/
theorem sum_invLowerUnitriangular_mul {A : Matrix ℕ ℕ K} (hA : IsLowerUnitriangularInf A)
    (i j : ℕ) :
    ∑ s ∈ Finset.Icc j i, invLowerUnitriangular A i s * A s j = if i = j then 1 else 0 :=
  sum_triInv_mul hA.isLowerTriangularInf (fun k ↦ by rw [hA.diag]; exact one_ne_zero) i j

/-- Finite-sum right inverse identity for `invLowerUnitriangular A`. -/
theorem sum_mul_invLowerUnitriangular {A : Matrix ℕ ℕ K} (hA : IsLowerUnitriangularInf A)
    (i j : ℕ) :
    ∑ s ∈ Finset.Icc j i, A i s * invLowerUnitriangular A s j = if i = j then 1 else 0 :=
  sum_mul_triInv hA.isLowerTriangularInf (fun k ↦ by rw [hA.diag]; exact one_ne_zero) i j

/-- Uniqueness of a lower-triangular left inverse to a lower-unitriangular infinite matrix `A`. -/
theorem eq_invLowerUnitriangular_of_sum_mul_eq {A L : Matrix ℕ ℕ K}
    (hA : IsLowerUnitriangularInf A) (hL : IsLowerTriangularInf L)
    (hLA : ∀ i j, ∑ s ∈ Finset.Icc j i, L i s * A s j = if i = j then 1 else 0) :
    L = invLowerUnitriangular A := by
  ext i j
  have h1 := leadingSubmatrix_mul_eq_one_of_tri hL hA.isLowerTriangularInf hLA (max i j)
  have h2 := leadingSubmatrix_triInv hA.isLowerTriangularInf
    (fun k ↦ by rw [hA.diag]; exact one_ne_zero) (max i j)
  exact (congrFun (congrFun (h2.trans (Matrix.inv_eq_left_inv h1))
    ⟨i, Nat.lt_succ_of_le (le_max_left i j)⟩) ⟨j, Nat.lt_succ_of_le (le_max_right i j)⟩).symm

/-- Canonical upper-triangular two-sided inverse `invUpperNonsingular B : Matrix ℕ ℕ K`. -/
def invUpperNonsingular (B : Matrix ℕ ℕ K) : Matrix ℕ ℕ K :=
  Matrix.transpose (triInv (Matrix.transpose B))

theorem invUpperNonsingular_def (B : Matrix ℕ ℕ K) (i j : ℕ) :
    invUpperNonsingular B i j = (leadingSubmatrix B (max i j))⁻¹
      ⟨i, Nat.lt_succ_of_le (le_max_left i j)⟩ ⟨j, Nat.lt_succ_of_le (le_max_right i j)⟩ := by
  have haux : ∀ {m n : ℕ}, m = n → ∀ (hi : i ≤ m) (hj : j ≤ m) (hi' : i ≤ n) (hj' : j ≤ n),
      (leadingSubmatrix (Matrix.transpose B) m)⁻¹ ⟨j, Nat.lt_succ_of_le hj⟩
        ⟨i, Nat.lt_succ_of_le hi⟩ =
        (leadingSubmatrix B n)⁻¹ ⟨i, Nat.lt_succ_of_le hi'⟩ ⟨j, Nat.lt_succ_of_le hj'⟩ := by
    rintro m _ rfl _ _ _ _
    rw [show leadingSubmatrix (Matrix.transpose B) m =
      Matrix.transpose (leadingSubmatrix B m) from rfl, ← Matrix.transpose_nonsing_inv]; rfl
  exact haux (max_comm j i) (le_max_right j i) (le_max_left j i)
    (le_max_left i j) (le_max_right i j)

/-- Diagonal entries of `invUpperNonsingular B` equal `(B j j)⁻¹`. -/
theorem invUpperNonsingular_diag {B : Matrix ℕ ℕ K} (hB : IsUpperNonsingularInf B) (j : ℕ) :
    invUpperNonsingular B j j = (B j j)⁻¹ := by
  have h := sum_triInv_mul (M := Matrix.transpose B) (fun _ _ hab ↦ hB.apply_eq_zero hab)
    hB.diag_ne_zero j j
  simp only [Finset.Icc_self, Finset.sum_singleton, ↓reduceIte] at h
  exact eq_inv_of_mul_eq_one_left h

/-- `invUpperNonsingular B` is upper-nonsingular whenever `B` is upper-nonsingular. -/
theorem isUpperNonsingularInf_invUpperNonsingular {B : Matrix ℕ ℕ K}
    (hB : IsUpperNonsingularInf B) : IsUpperNonsingularInf (invUpperNonsingular B) :=
  ⟨fun i j hji ↦ isLowerTriangularInf_triInv (M := Matrix.transpose B)
     (fun _ _ hab ↦ hB.apply_eq_zero hab) hB.diag_ne_zero j i hji,
   fun j ↦ by rw [invUpperNonsingular_diag hB j]; exact inv_ne_zero (hB.diag_ne_zero j)⟩

/-- Finite-sum left inverse identity for `invUpperNonsingular B`. -/
theorem sum_invUpperNonsingular_mul {B : Matrix ℕ ℕ K} (hB : IsUpperNonsingularInf B)
    (i j : ℕ) :
    ∑ s ∈ Finset.Icc i j, invUpperNonsingular B i s * B s j = if i = j then 1 else 0 := by
  simpa only [invUpperNonsingular, Matrix.transpose_apply, mul_comm, eq_comm] using
    sum_mul_triInv (M := Matrix.transpose B) (fun _ _ hab ↦ hB.apply_eq_zero hab)
      hB.diag_ne_zero j i

/-- Finite-sum right inverse identity for `invUpperNonsingular B`. -/
theorem sum_mul_invUpperNonsingular {B : Matrix ℕ ℕ K} (hB : IsUpperNonsingularInf B)
    (i j : ℕ) :
    ∑ s ∈ Finset.Icc i j, B i s * invUpperNonsingular B s j = if i = j then 1 else 0 := by
  simpa only [invUpperNonsingular, Matrix.transpose_apply, mul_comm, eq_comm] using
    sum_triInv_mul (M := Matrix.transpose B) (fun _ _ hab ↦ hB.apply_eq_zero hab)
      hB.diag_ne_zero j i

/-- Uniqueness of an upper-triangular left inverse to an upper-nonsingular infinite matrix `B`. -/
theorem eq_invUpperNonsingular_of_sum_mul_eq {B U : Matrix ℕ ℕ K}
    (hB : IsUpperNonsingularInf B) (hU : IsUpperTriangularInf U)
    (hUB : ∀ i j, ∑ s ∈ Finset.Icc i j, U i s * B s j = if i = j then 1 else 0) :
    U = invUpperNonsingular B := by
  ext i j
  have h1 := leadingSubmatrix_mul_eq_one_of_tri (P := Matrix.transpose B) (Q := Matrix.transpose U)
    (fun _ _ hab ↦ hB.apply_eq_zero hab) (fun _ _ hab ↦ hU.apply_eq_zero hab)
    (fun a b ↦ by simpa only [Matrix.transpose_apply, mul_comm, eq_comm] using hUB b a) (max j i)
  have h2 := leadingSubmatrix_triInv (M := Matrix.transpose B) (fun _ _ hab ↦ hB.apply_eq_zero hab)
    hB.diag_ne_zero (max j i)
  exact (congrFun (congrFun (h2.trans (Matrix.inv_eq_right_inv h1))
    ⟨j, Nat.lt_succ_of_le (le_max_left j i)⟩) ⟨i, Nat.lt_succ_of_le (le_max_right j i)⟩).symm

end TriangularInverses

/-! ### Left and Right Krylov Matrices and Determinant Product Formulas -/

section KrylovAndDeterminants

variable {R : Type*}

/-- Left Krylov matrix `A` associated to an `(r, q)`-banded matrix `M`:
`A i s = ((toColFinite M hM) ^ (i / r)) (i % r) s`. -/
def leftKrylov [Ring R] (r q : ℕ) (M : Matrix ℕ ℕ R) (hM : IsBanded r q M) : Matrix ℕ ℕ R :=
  Matrix.of fun i s ↦ ((toColFinite M hM) ^ (i / r)) (i % r) s

theorem leftKrylov_def [Ring R] (r q : ℕ) (M : Matrix ℕ ℕ R) (hM : IsBanded r q M) :
    leftKrylov r q M hM = Matrix.of fun i s ↦ ((toColFinite M hM) ^ (i / r)) (i % r) s := by rfl

@[simp, grind =] theorem leftKrylov_apply [Ring R] (r q : ℕ) (M : Matrix ℕ ℕ R)
    (hM : IsBanded r q M) (i s : ℕ) :
    leftKrylov r q M hM i s = ((toColFinite M hM) ^ (i / r)) (i % r) s := by rfl

/-- Right Krylov matrix `B` associated to an `(r, q)`-banded matrix `M`:
`B s j = ((toColFinite M hM) ^ (j / q)) s (j % q)`. -/
def rightKrylov [Ring R] (r q : ℕ) (M : Matrix ℕ ℕ R) (hM : IsBanded r q M) : Matrix ℕ ℕ R :=
  Matrix.of fun s j ↦ ((toColFinite M hM) ^ (j / q)) s (j % q)

theorem rightKrylov_def [Ring R] (r q : ℕ) (M : Matrix ℕ ℕ R) (hM : IsBanded r q M) :
    rightKrylov r q M hM = Matrix.of fun s j ↦ ((toColFinite M hM) ^ (j / q)) s (j % q) := by rfl

@[simp, grind =] theorem rightKrylov_apply [Ring R] (r q : ℕ) (M : Matrix ℕ ℕ R)
    (hM : IsBanded r q M) (s j : ℕ) :
    rightKrylov r q M hM s j = ((toColFinite M hM) ^ (j / q)) s (j % q) := by rfl

/-- The left Krylov matrix of any normalized `(r, q)`-band matrix is lower-unitriangular. -/
theorem isLowerUnitriangularInf_leftKrylov [Ring R] {r q : ℕ} {M : Matrix ℕ ℕ R}
    (hM : IsBandMatrix r q M) : IsLowerUnitriangularInf (leftKrylov r q M hM.isBanded) := by
  have hM_cf : IsBanded r q (toColFinite M hM.isBanded).toMatrix := by simpa using hM.isBanded
  have hdiv : ∀ i, i % r + (i / r) * r = i := fun i ↦ by
    rw [add_comm, Nat.mul_comm, Nat.div_add_mod]
  refine ⟨fun i s his ↦ ?_, fun i ↦ ?_⟩
  · have h0 := (isBanded_pow hM_cf (i / r)).apply_eq_zero_of_upper (by rw [hdiv i]; exact his)
    rw [Matrix.ColFinite.toMatrix_apply] at h0; simpa [leftKrylov_apply] using h0
  · have hsup := pow_apply_superdiag hM (i % r) (i / r)
    rw [hdiv i] at hsup; simpa [leftKrylov_apply] using hsup

/-- Entries of `rightKrylov r q M hM.isBanded` below the diagonal (`j < s`) vanish. -/
theorem rightKrylov_apply_eq_zero_of_gt [Ring R] {r q : ℕ} {M : Matrix ℕ ℕ R}
    (hM : IsBandMatrix r q M) {s j : ℕ} (hjs : j < s) :
    rightKrylov r q M hM.isBanded s j = 0 := by
  have hM_cf : IsBanded r q (toColFinite M hM.isBanded).toMatrix := by simpa using hM.isBanded
  have hdiv : j % q + j / q * q = j := by rw [add_comm, Nat.mul_comm, Nat.div_add_mod]
  have h0 := (isBanded_pow hM_cf (j / q)).apply_eq_zero_of_lower (by omega : j % q + j / q * q < s)
  rw [Matrix.ColFinite.toMatrix_apply] at h0; simpa [rightKrylov_apply] using h0

/-- The right Krylov matrix of any normalized `(r, q)`-band matrix is upper-triangular. -/
theorem isUpperTriangularInf_rightKrylov [Ring R] {r q : ℕ} {M : Matrix ℕ ℕ R}
    (hM : IsBandMatrix r q M) : IsUpperTriangularInf (rightKrylov r q M hM.isBanded) :=
  fun _ _ hjs ↦ rightKrylov_apply_eq_zero_of_gt hM hjs

/-- Exact diagonal formula for `rightKrylov` over a commutative ring. -/
theorem rightKrylov_diag [CommRing R] {r q : ℕ} {M : Matrix ℕ ℕ R} (hM : IsBandMatrix r q M)
    (j : ℕ) :
    rightKrylov r q M hM.isBanded j j =
      ∏ t ∈ Finset.range (j / q), M (j % q + (t + 1) * q) (j % q + t * q) := by
  rw [rightKrylov_apply]
  have hdiv : j % q + (j / q) * q = j := by rw [add_comm, Nat.mul_comm, Nat.div_add_mod]
  conv_lhs => arg 2; rw [← hdiv]
  exact pow_apply_subdiag hM (j % q) (j / q)

/-- Reindexed diagonal formula for `rightKrylov`:
`rightKrylov r q M hM.isBanded j j = ∏ t ∈ range (j / q), M (j - t * q) (j - (t + 1) * q)`. -/
theorem rightKrylov_diag_eq_prod_sub [CommRing R] {r q : ℕ} {M : Matrix ℕ ℕ R}
    (hM : IsBandMatrix r q M) (j : ℕ) :
    rightKrylov r q M hM.isBanded j j =
      ∏ t ∈ Finset.range (j / q), M (j - t * q) (j - (t + 1) * q) := by
  rw [rightKrylov_diag hM j, ← Finset.prod_range_reflect]
  have hdiv : j % q + (j / q) * q = j := by rw [add_comm, Nat.mul_comm, Nat.div_add_mod]
  have hsub : ∀ a ≤ j / q, j % q + (j / q - a) * q = j - a * q := fun a ha ↦ by
    rw [Nat.sub_mul]; have := Nat.mul_le_mul_right q ha; conv_rhs => rw [← hdiv]
    omega
  refine Finset.prod_congr rfl fun t ht ↦ ?_; rw [Finset.mem_range] at ht
  rw [show j / q - 1 - t + 1 = j / q - t by omega, show j / q - 1 - t = j / q - (t + 1) by omega,
    hsub t ht.le, hsub (t + 1) ht]

/-- Shift recurrence for the diagonal of `rightKrylov`:
`rightKrylov r q M hM.isBanded (i + q) (i + q) = M (i + q) i * rightKrylov r q M hM.isBanded i i`.
-/
theorem rightKrylov_diag_add_q [CommRing R] {r q : ℕ} {M : Matrix ℕ ℕ R} (hM : IsBandMatrix r q M)
    (i : ℕ) :
    rightKrylov r q M hM.isBanded (i + q) (i + q) =
      M (i + q) i * rightKrylov r q M hM.isBanded i i := by
  rw [rightKrylov_diag hM (i + q), rightKrylov_diag hM i, Nat.add_div_right i hM.q_pos,
    Nat.add_mod_right, Finset.prod_range_succ, mul_comm]
  have hdiv : i % q + (i / q) * q = i := by rw [add_comm, Nat.mul_comm, Nat.div_add_mod]
  rw [show i % q + (i / q + 1) * q = i + q by rw [add_mul, one_mul, ← add_assoc, hdiv], hdiv]

/-- Over an integral domain, every diagonal entry of `rightKrylov` is nonzero. -/
theorem rightKrylov_diag_ne_zero [CommRing R] [IsDomain R] {r q : ℕ} {M : Matrix ℕ ℕ R}
    (hM : IsBandMatrix r q M) (j : ℕ) : rightKrylov r q M hM.isBanded j j ≠ 0 := by
  rw [rightKrylov_diag hM j, Finset.prod_ne_zero_iff]
  intro t _; rw [show j % q + (t + 1) * q = (j % q + t * q) + q by ring]
  exact hM.apply_subdiag_ne_zero _

/-- Over a field, `rightKrylov r q M hM.isBanded` is upper-nonsingular. -/
theorem isUpperNonsingularInf_rightKrylov {K : Type*} [Field K] {r q : ℕ} {M : Matrix ℕ ℕ K}
    (hM : IsBandMatrix r q M) : IsUpperNonsingularInf (rightKrylov r q M hM.isBanded) :=
  ⟨fun _ _ hjs ↦ rightKrylov_apply_eq_zero_of_gt hM hjs, rightKrylov_diag_ne_zero hM⟩

/-- Krylov factorization of generalized Hankel entries of the moments of `M`:
`hankelEntry r q (moment _) i j = ∑ s ≤ min i j, leftKrylov ... i s * rightKrylov ... s j`. -/
theorem hankelEntry_moment_eq_krylov_mul [Ring R] {r q : ℕ} {M : Matrix ℕ ℕ R}
    (hM : IsBandMatrix r q M) (i j : ℕ) :
    hankelEntry r q (moment (toColFinite M hM.isBanded)) i j =
      ∑ s ∈ Finset.range (min i j + 1),
        leftKrylov r q M hM.isBanded i s * rightKrylov r q M hM.isBanded s j := by
  let M_cf := toColFinite M hM.isBanded
  have hmul : (M_cf ^ (i / r) * M_cf ^ (j / q)) (i % r) (j % q) =
      hankelEntry r q (moment M_cf) i j := by rw [← pow_add, ← moment_apply, hankelEntry_def]
  rw [← hmul, Matrix.ColFinite.mul_apply_eq_sum_finset (M_cf ^ (i / r)) (M_cf ^ (j / q))
    (i % r) (j % q) (s := Finset.range (j + 1))]
  · rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (min_le_right i j)))]
    · exact Finset.sum_congr rfl fun s _ ↦ by rw [leftKrylov_apply, rightKrylov_apply]
    · intro s hs hnot; rw [Finset.mem_range] at hs hnot
      have h0 := (isLowerUnitriangularInf_leftKrylov hM).apply_eq_zero (i := i) (j := s) (by omega)
      rw [leftKrylov_apply] at h0; rw [h0, zero_mul]
  · intro s hs; rw [Finset.mem_range]; by_contra hle
    have h0 := rightKrylov_apply_eq_zero_of_gt hM (s := s) (j := j) (by omega)
    rw [rightKrylov_apply] at h0; exact hs h0

/-- Over a commutative ring, the `k`-th generalized Hankel determinant of `moment M` equals the
product of the first `k + 1` diagonal entries of `rightKrylov`. -/
theorem hankelDet_moment_eq_prod_rightKrylov [CommRing R] {r q : ℕ} {M : Matrix ℕ ℕ R}
    (hM : IsBandMatrix r q M) (k : ℕ) :
    hankelDet r q (moment (toColFinite M hM.isBanded)) k =
      ∏ j ∈ Finset.range (k + 1), rightKrylov r q M hM.isBanded j j := by
  let A_k : Matrix (Fin (k + 1)) (Fin (k + 1)) R :=
    Matrix.of fun i s ↦ leftKrylov r q M hM.isBanded i.1 s.1
  let B_k : Matrix (Fin (k + 1)) (Fin (k + 1)) R :=
    Matrix.of fun s j ↦ rightKrylov r q M hM.isBanded s.1 j.1
  have hAk : A_k.IsLowerTriangular := fun _ _ h ↦
    (isLowerUnitriangularInf_leftKrylov hM).apply_eq_zero h
  have hBk : B_k.IsUpperTriangular := fun _ _ h ↦ rightKrylov_apply_eq_zero_of_gt hM h
  have hsub : hankelSubmatrix r q (moment (toColFinite M hM.isBanded)) k = A_k * B_k := by
    ext i j; rw [hankelSubmatrix_apply, hankelEntry_moment_eq_krylov_mul hM i.1 j.1]
    exact mul_apply_eq_sum_range_min hAk hBk (Nat.le_of_lt_succ i.isLt)
      (Nat.le_of_lt_succ j.isLt) _ fun _ _ ↦ rfl
  rw [hankelDet_def, hsub, Matrix.det_mul,
    det_eq_one_of_isLowerTriangular hAk (fun i ↦ (isLowerUnitriangularInf_leftKrylov hM).diag i.1),
    one_mul, Matrix.det_of_isUpperTriangular hBk]
  exact Fin.prod_univ_eq_prod_range (fun j ↦ rightKrylov r q M hM.isBanded j j) (k + 1)

/-- Auxiliary product formula for `hankelDetExt` in terms of `rightKrylov` diagonals. -/
theorem hankelDetExt_moment_eq_prod_rightKrylov [CommRing R] {r q : ℕ} {M : Matrix ℕ ℕ R}
    (hM : IsBandMatrix r q M) (k : ℕ) :
    hankelDetExt r q (moment (toColFinite M hM.isBanded)) k =
      ∏ j ∈ Finset.range k, rightKrylov r q M hM.isBanded j j := by
  cases k with
  | zero => simp
  | succ k => rw [hankelDetExt_succ, hankelDet_moment_eq_prod_rightKrylov hM k]

/-- Over an integral domain, all principal Hankel determinants of `moment M` are nonzero. -/
theorem hankelDet_moment_ne_zero [CommRing R] [IsDomain R] {r q : ℕ} {M : Matrix ℕ ℕ R}
    (hM : IsBandMatrix r q M) (k : ℕ) :
    hankelDet r q (moment (toColFinite M hM.isBanded)) k ≠ 0 := by
  rw [hankelDet_moment_eq_prod_rightKrylov hM k, Finset.prod_ne_zero_iff]
  exact fun j _ ↦ rightKrylov_diag_ne_zero hM j

private lemma krylov_eq_lu {K : Type*} [Field K] {r q : ℕ} {M : Matrix ℕ ℕ K}
    (hM : IsBandMatrix r q M) :
    leftKrylov r q M hM.isBanded =
        luLower (hankelMatrix r q (moment (toColFinite M hM.isBanded))) ∧
      rightKrylov r q M hM.isBanded =
        luUpper (hankelMatrix r q (moment (toColFinite M hM.isBanded))) := by
  refine eq_luLower_and_eq_luUpper (fun k ↦ ?_) (isLowerUnitriangularInf_leftKrylov hM)
    (isUpperTriangularInf_rightKrylov hM) fun i j ↦ ?_
  · rw [leadingSubmatrix_hankelMatrix, ← hankelDet_def]; exact hankelDet_moment_ne_zero hM k
  · rw [hankelMatrix_apply, hankelEntry_moment_eq_krylov_mul hM i j]

theorem leftKrylov_eq_luLower {K : Type*} [Field K] {r q : ℕ} {M : Matrix ℕ ℕ K}
    (hM : IsBandMatrix r q M) :
    leftKrylov r q M hM.isBanded =
      luLower (hankelMatrix r q (moment (toColFinite M hM.isBanded))) := (krylov_eq_lu hM).1

theorem rightKrylov_eq_luUpper {K : Type*} [Field K] {r q : ℕ} {M : Matrix ℕ ℕ K}
    (hM : IsBandMatrix r q M) :
    rightKrylov r q M hM.isBanded =
      luUpper (hankelMatrix r q (moment (toColFinite M hM.isBanded))) := (krylov_eq_lu hM).2

/-- For `k < q`, `hankelDet r q (moment _) k = 1`. -/
theorem hankelDet_moment_lt_q [CommRing R] {r q : ℕ} {M : Matrix ℕ ℕ R}
    (hM : IsBandMatrix r q M) {k : ℕ} (hkq : k < q) :
    hankelDet r q (moment (toColFinite M hM.isBanded)) k = 1 :=
  hankelDet_eq_one_of_lt hM.r_pos (isNormalizedMoments_moment hM) hkq

/-- Exact product formula for `Δ_{i + q}` in terms of the extreme subdiagonal entries `M (s + q) s`:
`hankelDet r q S_M (i + q) = ∏ s ∈ Finset.range (i + 1), M (s + q) s ^ (1 + (i - s) / q)`. -/
theorem hankelDet_moment_add_q_eq_prod [CommRing R] {r q : ℕ} {M : Matrix ℕ ℕ R}
    (hM : IsBandMatrix r q M) (i : ℕ) :
    hankelDet r q (moment (toColFinite M hM.isBanded)) (i + q) =
      ∏ s ∈ Finset.range (i + 1), M (s + q) s ^ (1 + (i - s) / q) := by
  have hq : 0 < q := hM.q_pos
  rw [hankelDet_moment_eq_prod_rightKrylov hM (i + q)]
  simp_rw [rightKrylov_diag hM, Finset.prod_sigma']
  have hrhs : ∏ s ∈ Finset.range (i + 1), M (s + q) s ^ (1 + (i - s) / q) =
      ∏ p ∈ (Finset.range (i + 1)).sigma (fun s ↦ Finset.range (1 + (i - s) / q)),
        M (p.1 + q) p.1 := by
    have hp : ∏ s ∈ Finset.range (i + 1), M (s + q) s ^ (1 + (i - s) / q) =
        ∏ s ∈ Finset.range (i + 1), ∏ _m ∈ Finset.range (1 + (i - s) / q), M (s + q) s :=
      Finset.prod_congr rfl fun s _ ↦ by rw [Finset.prod_const, Finset.card_range]
    rw [hp, Finset.prod_sigma']
  rw [hrhs]
  refine Finset.prod_nbij' (fun p ↦ ⟨p.1 % q + p.2 * q, p.1 / q - p.2 - 1⟩)
    (fun p' ↦ ⟨p'.1 + (p'.2 + 1) * q, p'.1 / q⟩)
    (fun p hp ↦ ?_) (fun p' hp' ↦ ?_) (fun p hp ↦ ?_) (fun p' _ ↦ ?_) fun p _ ↦ ?_
  · simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
    have hdiv : p.1 % q + (p.1 / q) * q = p.1 := by rw [add_comm, Nat.mul_comm, Nat.div_add_mod]
    have hle : p.1 % q + p.2 * q + q ≤ p.1 := by
      have := Nat.add_le_add_left (Nat.mul_le_mul_right q hp.2) (p.1 % q); linarith
    have hm : (p.1 / q - p.2 - 1) * q ≤ i - (p.1 % q + p.2 * q) := by
      have : (p.1 / q - p.2 - 1) * q + p.2 * q + q = (p.1 / q) * q := by
        rw [show (p.1 / q - p.2 - 1) * q + p.2 * q + q = (p.1 / q - p.2 - 1 + p.2 + 1) * q by ring]
        congr 1; omega
      omega
    rw [add_comm 1]; exact ⟨by omega, Nat.lt_add_one_iff.mpr ((Nat.le_div_iff_mul_le hq).mpr hm)⟩
  · simp only [Finset.mem_sigma, Finset.mem_range] at hp' ⊢
    have hm := (Nat.le_div_iff_mul_le hq).mp
      (Nat.lt_add_one_iff.mp (by rw [add_comm 1] at hp'; exact hp'.2))
    have hmul : p'.1 + (p'.2 + 1) * q = p'.1 + p'.2 * q + q := by ring
    have hdiv := Nat.add_mul_div_right p'.1 (p'.2 + 1) hq; exact ⟨by omega, by omega⟩
  · simp only [Finset.mem_sigma, Finset.mem_range] at hp
    have hdiv : (p.1 % q + p.2 * q) / q = p.2 := by
      rw [Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt (Nat.mod_lt _ hq), zero_add]
    have hmod : p.1 % q + (p.1 / q) * q = p.1 := by rw [add_comm, Nat.mul_comm, Nat.div_add_mod]
    exact Sigma.ext (by
      rw [show p.1 % q + p.2 * q + (p.1 / q - p.2 - 1 + 1) * q =
        p.1 % q + (p.2 + (p.1 / q - p.2 - 1 + 1)) * q by ring,
        show p.2 + (p.1 / q - p.2 - 1 + 1) = p.1 / q by have := hp.2; omega, hmod])
      (heq_of_eq hdiv)
  · have hmod := Nat.add_mul_mod_self_right p'.1 (p'.2 + 1) q
    have hdiv := Nat.add_mul_div_right p'.1 (p'.2 + 1) hq
    exact Sigma.ext (by rw [hmod, add_comm, Nat.mul_comm, Nat.div_add_mod])
      (heq_of_eq (by dsimp only; rw [hdiv]; omega))
  · rw [show p.1 % q + p.2 * q + q = p.1 % q + (p.2 + 1) * q by ring]

/-- Block-grouped determinant formula: with `h := (i + q) / q = i / q + 1`,
`hankelDet r q S_M (i + q)` factors into `t`-th power blocks for `1 ≤ t < h` and an `h`-th power
prefix block on `Finset.range (i + 1 - (h - 1) * q)`. -/
theorem hankelDet_moment_add_q_eq_block_prod [CommRing R] {r q : ℕ} {M : Matrix ℕ ℕ R}
    (hM : IsBandMatrix r q M) (i : ℕ) :
    let h := (i + q) / q
    hankelDet r q (moment (toColFinite M hM.isBanded)) (i + q) =
      (∏ t ∈ Finset.Ico 1 h,
        (∏ s ∈ Finset.Icc (i + 1 - t * q) (i - (t - 1) * q), M (s + q) s) ^ t) *
        (∏ s ∈ Finset.range (i + 1 - (h - 1) * q), M (s + q) s) ^ h := by
  intro h; have hq : 0 < q := hM.q_pos; have hh : h = i / q + 1 := Nat.add_div_right i hq
  have hh_pos : 1 ≤ h := hh ▸ Nat.le_add_left 1 (i / q)
  rw [hankelDet_moment_add_q_eq_prod hM i]
  have hmaps : ∀ s ∈ Finset.range (i + 1), 1 + (i - s) / q ∈ Finset.Icc 1 h := fun s hs ↦ by
    rw [Finset.mem_range] at hs; rw [Finset.mem_Icc]
    have := Nat.div_le_div_right (c := q) (by omega : i - s ≤ i)
    exact ⟨Nat.le_add_right 1 _, by omega⟩
  rw [← Finset.prod_fiberwise_of_maps_to hmaps,
    show Finset.Icc 1 h = insert h (Finset.Ico 1 h) by
      ext t; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega,
    Finset.prod_insert (by simp), mul_comm]
  have hdiv_iff : ∀ a b, a / q = b ↔ b * q ≤ a ∧ a < (b + 1) * q := fun a b ↦
    ⟨fun he ↦ ⟨he ▸ Nat.div_mul_le_self a q, (Nat.div_lt_iff_lt_mul hq).mp (by omega)⟩,
     fun ⟨h1, h2⟩ ↦ by
       have := (Nat.le_div_iff_mul_le hq).mpr h1; have := (Nat.div_lt_iff_lt_mul hq).mpr h2; omega⟩
  congr 1
  · refine Finset.prod_congr rfl fun t ht ↦ ?_; rw [Finset.mem_Ico] at ht
    have hflt : (Finset.range (i + 1)).filter (fun s ↦ 1 + (i - s) / q = t) =
        Finset.Icc (i + 1 - t * q) (i - (t - 1) * q) := by
      ext s; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
      have htq := (Nat.mul_le_mul_right q (by omega : t ≤ i / q)).trans (Nat.div_mul_le_self i q)
      have heq : 1 + (i - s) / q = t ↔ (t - 1) * q ≤ i - s ∧ i - s < t * q := by
        have h1 := hdiv_iff (i - s) (t - 1); rw [show t - 1 + 1 = t by omega] at h1
        exact ⟨fun h ↦ h1.mp (by omega), fun h ↦ by have := h1.mpr h; omega⟩
      rw [heq]; omega
    rw [← hflt, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun s hs ↦ by rw [(Finset.mem_filter.mp hs).2]
  · have hflt : (Finset.range (i + 1)).filter (fun s ↦ 1 + (i - s) / q = h) =
        Finset.range (i + 1 - (h - 1) * q) := by
      ext s; simp only [Finset.mem_filter, Finset.mem_range]
      have hhq : (h - 1) * q ≤ i := by rw [hh]; simpa using Nat.div_mul_le_self i q
      constructor
      · rintro ⟨_, he⟩; have := (hdiv_iff (i - s) (h - 1)).mp (by omega); omega
      · intro hs
        have h1 := (Nat.le_div_iff_mul_le hq).mpr (by omega : (h - 1) * q ≤ i - s)
        have h2 := Nat.div_le_div_right (c := q) (by omega : i - s ≤ i); exact ⟨by omega, by omega⟩
    rw [← hflt, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun s hs ↦ by rw [(Finset.mem_filter.mp hs).2]

/-- Specialization `q = 1`: `hankelDet r 1 S_M k = ∏ s ∈ Finset.range k, M (s + 1) s ^ (k - s)`.
-/
theorem hankelDet_moment_q_one [CommRing R] {r : ℕ} {M : Matrix ℕ ℕ R} (hM : IsBandMatrix r 1 M)
    (k : ℕ) :
    hankelDet r 1 (moment (toColFinite M hM.isBanded)) k =
      ∏ s ∈ Finset.range k, M (s + 1) s ^ (k - s) := by
  cases k with
  | zero => simp [hankelDet_moment_lt_q hM zero_lt_one]
  | succ i =>
    rw [hankelDet_moment_add_q_eq_prod hM i]
    exact Finset.prod_congr rfl fun s hs ↦ by
      rw [Finset.mem_range] at hs; rw [Nat.div_one, show 1 + (i - s) = i + 1 - s by omega]

/-- For `1 ≤ q`, `hankelDetExt r q S_M (i + q) = hankelDet r q S_M (i + q - 1)`. -/
theorem hankelDetExt_moment_add_q [CommRing R] {r q : ℕ} {M : Matrix ℕ ℕ R}
    (hM : IsBandMatrix r q M) (i : ℕ) :
    hankelDetExt r q (moment (toColFinite M hM.isBanded)) (i + q) =
      hankelDet r q (moment (toColFinite M hM.isBanded)) (i + q - 1) := by
  have hq : 0 < q := hM.q_pos; have hk : i + q = (i + q - 1) + 1 := by omega
  conv_lhs => arg 4; rw [hk]
  rw [hankelDetExt_succ]

/-- Subdiagonal reconstruction identity over a field `K`:
`M (i + q) i = Δ_{i+q} * Δ_{i-1} / (Δ_{i+q-1} * Δ_i)` for all `i : ℕ`. -/
theorem subdiag_eq_hankelDet_div {K : Type*} [Field K] {r q : ℕ} {M : Matrix ℕ ℕ K}
    (hM : IsBandMatrix r q M) (i : ℕ) :
    let S_M := moment (toColFinite M hM.isBanded)
    M (i + q) i =
      hankelDet r q S_M (i + q) * hankelDetExt r q S_M i /
        (hankelDetExt r q S_M (i + q) * hankelDet r q S_M i) := by
  intro S_M
  have hden : hankelDetExt r q S_M (i + q) * hankelDet r q S_M i ≠ 0 :=
    mul_ne_zero (by rw [hankelDetExt_moment_add_q hM i]; exact hankelDet_moment_ne_zero hM _)
      (hankelDet_moment_ne_zero hM i)
  refine (eq_div_iff hden).mpr ?_
  have hprod : ∀ n, hankelDet r q S_M n =
      rightKrylov r q M hM.isBanded n n * hankelDetExt r q S_M n := fun n ↦ by
    rw [hankelDet_moment_eq_prod_rightKrylov hM n, hankelDetExt_moment_eq_prod_rightKrylov hM n,
      Finset.prod_range_succ, mul_comm]
  rw [hprod (i + q), rightKrylov_diag_add_q hM i, hprod i]; ring

/-- Subdiagonal reconstruction for `1 ≤ i` written directly using `hankelDet`. -/
theorem subdiag_eq_hankelDet_div_of_pos {K : Type*} [Field K] {r q : ℕ} {M : Matrix ℕ ℕ K}
    (hM : IsBandMatrix r q M) {i : ℕ} (hi : 1 ≤ i) :
    let S_M := moment (toColFinite M hM.isBanded)
    M (i + q) i =
      hankelDet r q S_M (i + q) * hankelDet r q S_M (i - 1) /
        (hankelDet r q S_M (i + q - 1) * hankelDet r q S_M i) := by
  intro S_M; have h := subdiag_eq_hankelDet_div hM i; dsimp only at h
  have hi_eq : hankelDetExt r q S_M i = hankelDet r q S_M (i - 1) := by
    have hk : i = (i - 1) + 1 := by omega
    conv_lhs => arg 4; rw [hk]
    rw [hankelDetExt_succ]
  rwa [hankelDetExt_moment_add_q hM i, hi_eq] at h

/-- Base subdiagonal entry `M q 0 = hankelDet r q S_M q`. -/
theorem subdiag_zero_eq_hankelDet {K : Type*} [Field K] {r q : ℕ} {M : Matrix ℕ ℕ K}
    (hM : IsBandMatrix r q M) :
    M q 0 = hankelDet r q (moment (toColFinite M hM.isBanded)) q := by
  have h0 := subdiag_eq_hankelDet_div hM 0; dsimp only at h0
  have hadd := hankelDetExt_moment_add_q hM 0; rw [zero_add] at h0 hadd
  rw [hankelDetExt_zero, mul_one, hadd, hankelDet_moment_lt_q hM (Nat.sub_lt hM.q_pos one_pos),
    hankelDet_moment_lt_q hM hM.q_pos, mul_one, div_one] at h0
  exact h0

end KrylovAndDeterminants

/-! ### Non-Vacuity and Negative Witnesses -/

section Witnesses

/-- Concrete `(1, 1)`-band matrix over `ℚ` with linear subdiagonal `a_{j+1, j} = j + 2`. -/
def witnessJacobiLinear : Matrix ℕ ℕ ℚ :=
  Matrix.of fun i j ↦ if j = i + 1 then 1 else if i = j + 1 then (j + 2 : ℚ) else 0

/-- `witnessJacobiLinear` satisfies `IsBandMatrix 1 1`. -/
theorem isBandMatrix_witnessJacobiLinear : IsBandMatrix 1 1 witnessJacobiLinear := by
  rw [isBandMatrix_iff, isBanded_iff]
  refine ⟨le_refl 1, le_refl 1, ⟨fun i k hik ↦ ?_, fun i k hik ↦ ?_⟩,
    fun i ↦ by simp [witnessJacobiLinear], fun i ↦ ?_⟩
  · simp only [witnessJacobiLinear, Matrix.of_apply]; split_ifs <;> first | omega | rfl
  · simp only [witnessJacobiLinear, Matrix.of_apply]; split_ifs <;> first | omega | rfl
  · simp only [witnessJacobiLinear, Matrix.of_apply]
    split_ifs with h1
    · omega
    · positivity

/-- Determinant check matching `\eqref{dela}`: `Δ_2 = a_{2,1} * a_{1,0}^2 = 3 * 2^2 = 12`. -/
theorem hankelDet_witnessJacobiLinear_two :
    hankelDet 1 1
      (moment (toColFinite witnessJacobiLinear isBandMatrix_witnessJacobiLinear.isBanded)) 2 =
      12 := by
  rw [hankelDet_moment_q_one isBandMatrix_witnessJacobiLinear 2, Finset.prod_range_succ,
    Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
  norm_num [witnessJacobiLinear]

/-- Subdiagonal reconstruction check on `witnessJacobiLinear`: `a_{2,1} = 3`. -/
theorem subdiag_witnessJacobiLinear_one :
    let S := moment (toColFinite witnessJacobiLinear isBandMatrix_witnessJacobiLinear.isBanded)
    witnessJacobiLinear 2 1 =
      hankelDet 1 1 S 2 * hankelDet 1 1 S 0 / (hankelDet 1 1 S 1 * hankelDet 1 1 S 1) := by
  simpa using subdiag_eq_hankelDet_div_of_pos isBandMatrix_witnessJacobiLinear (i := 1) (le_refl 1)

/-- Negative witness: the zero matrix is not lower-unitriangular. -/
theorem not_isLowerUnitriangularInf_zero : ¬ IsLowerUnitriangularInf (0 : Matrix ℕ ℕ ℚ) := fun h ↦
  one_ne_zero (h.diag 0).symm

/-- Negative witness: the zero matrix is not upper-nonsingular. -/
theorem not_isUpperNonsingularInf_zero : ¬ IsUpperNonsingularInf (0 : Matrix ℕ ℕ ℚ) := fun h ↦
  h.diag_ne_zero 0 rfl

end Witnesses

end BandOperator
