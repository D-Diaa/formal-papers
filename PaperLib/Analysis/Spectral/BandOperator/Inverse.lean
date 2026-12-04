module

public import PaperLib.Analysis.Spectral.BandOperator.Factorization
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Inverse Moment Criterion, Uniqueness, and Sparsity for Infinite $(r, q)$-Band Matrices

Infinite-order inverse spectral theory for nonsymmetric half-line $(r, q)$-band matrices over a
field $K$: shifted generalized Hankel matrices, explicit reconstruction
$M = A^{-1} \widetilde{H} B^{-1}$ from the infinite $LU$ factorization $H = A B$, boundary
characterizations of $A$ and $B$ under band-normalization, Krylov shift identities, moment
recovery, uniqueness, the $r = 1$ specialization, unbounded rank of leading Hankel submatrices,
a modular-support sparsity criterion for $(r, q)$-band matrices, and a sharpness witness for
$(r, q) = (3, 1)$ showing necessity of the lower-band normalization condition.

## Main declarations

- `shiftedHankelEntry`, `shiftedHankelMatrix`, `shiftedHankelEntry_eq_hankelEntry_row`,
  `shiftedHankelEntry_eq_hankelEntry_col`, `reconstructBandMatrix`: shifted generalized Hankel
  matrices, row/column shift identities, and explicit finite-sum band matrix reconstruction.
- `luUpper_eq_one_of_lt_q`, `luLower_eq_one_of_lt_r`, `reconstructBandMatrix_eq_invLower_shift`,
  `reconstructBandMatrix_eq_shift_invUpper`, `reconstructBandMatrix_subdiag`,
  `isBandMatrix_reconstructBandMatrix`, `leftKrylov_reconstructBandMatrix_mul`,
  `leftKrylov_reconstructBandMatrix_pow`, `moment_reconstructBandMatrix`,
  `eq_reconstructBandMatrix_of_moment_eq`, `exists_isBandMatrix_iff`, `existsUnique_isBandMatrix`,
  `existsUnique_isBandMatrix_iff`, `existsUnique_isBandMatrix_r_one_iff`,
  `rank_hankelSubmatrix_eq`, `rank_hankelSubmatrix_moment_eq`: complete infinite-order inverse
  moment solvability, uniqueness, $r = 1$ specialization, and full-rank leading Hankel submatrices.
- `IsSparseBandMatrix`, `ModSupported`, `modSupported_luLower`, `modSupported_luUpper`,
  `modSupported_invLowerUnitriangular`, `modSupported_invUpperNonsingular`,
  `modSupported_hankelMatrix_of_isSparseBandMatrix`, `isSparseBandMatrix_iff_modSupported_hankel`,
  `isSparseBandMatrix_q_one_iff`, `isSparseBandMatrix_r_one_iff`: modular-support preservation
  under $LU$ factorization and triangular inversion, and the sparsity characterization for
  $(r, q)$-band matrices and their $q = 1$ and $r = 1$ specializations.
- `witnessThreeOne`, `isBandMatrix_witnessThreeOne`, `isSparseBandMatrix_witnessThreeOne`,
  `witnessThreeOneBadMoments`, `witnessThreeOneBadMoments_zero`,
  `witnessThreeOneBadMoments_upper_norm`, `hankelDet_witnessThreeOneBadMoments`,
  `witnessThreeOneBadMoments_one_two_zero`, `not_exists_isBandMatrix_witnessThreeOneBadMoments`:
  concrete $(3, 1)$ sparse witness and sharpness counterexample showing that nonvanishing
  principal Hankel determinants and upper-band normalization alone do not suffice for $r \ge 3$.
-/

public section

noncomputable section

namespace BandOperator

/-! ### Shifted Generalized Hankel Matrix and Reconstructed Band Matrix -/

section ShiftedHankel

variable {R : Type*}

/-- Entry `(i, j)` of the shifted generalized `(r, q)`-Hankel array associated with a moment family
`S : ℕ → ℕ → ℕ → R`, given by `S (i / r + j / q + 1) (i % r) (j % q)`. -/
def shiftedHankelEntry (r q : ℕ) (S : ℕ → ℕ → ℕ → R) (i j : ℕ) : R :=
  S (i / r + j / q + 1) (i % r) (j % q)

theorem shiftedHankelEntry_def (r q : ℕ) (S : ℕ → ℕ → ℕ → R) (i j : ℕ) :
    shiftedHankelEntry r q S i j = S (i / r + j / q + 1) (i % r) (j % q) := by rfl

/-- The infinite shifted generalized `(r, q)`-Hankel matrix `\widetilde{H}` associated with `S`. -/
def shiftedHankelMatrix (r q : ℕ) (S : ℕ → ℕ → ℕ → R) : Matrix ℕ ℕ R :=
  Matrix.of (shiftedHankelEntry r q S)

theorem shiftedHankelMatrix_def (r q : ℕ) (S : ℕ → ℕ → ℕ → R) :
    shiftedHankelMatrix r q S = Matrix.of (shiftedHankelEntry r q S) := by rfl

@[simp, grind =] theorem shiftedHankelMatrix_apply (r q : ℕ) (S : ℕ → ℕ → ℕ → R) (i j : ℕ) :
    shiftedHankelMatrix r q S i j = shiftedHankelEntry r q S i j := by rfl

/-- Row-shift identity: for `0 < r`, `shiftedHankelEntry r q S i j = hankelEntry r q S (i + r) j`.
-/
theorem shiftedHankelEntry_eq_hankelEntry_row {r q : ℕ} (hr : 0 < r) (S : ℕ → ℕ → ℕ → R)
    (i j : ℕ) : shiftedHankelEntry r q S i j = hankelEntry r q S (i + r) j := by
  rw [shiftedHankelEntry_def, hankelEntry_def, Nat.add_div_right i hr, Nat.add_mod_right,
    add_right_comm]

/-- Column-shift identity: for `0 < q`,
`shiftedHankelEntry r q S i j = hankelEntry r q S i (j + q)`. -/
theorem shiftedHankelEntry_eq_hankelEntry_col {r q : ℕ} (hq : 0 < q) (S : ℕ → ℕ → ℕ → R)
    (i j : ℕ) : shiftedHankelEntry r q S i j = hankelEntry r q S i (j + q) := by
  rw [shiftedHankelEntry_def, hankelEntry_def, Nat.add_div_right j hq, Nat.add_mod_right, add_assoc]

end ShiftedHankel

section Reconstruction

variable {K : Type*} [Field K]

/-- Explicit reconstructed band matrix `A⁻¹ H̃ B⁻¹` from the infinite `LU` factors `A = luLower H`
and `B = luUpper H` of `H = hankelMatrix r q S`, defined via the finite double sum over
`u ≤ i` and `v ≤ k`. -/
def reconstructBandMatrix (r q : ℕ) (S : ℕ → ℕ → ℕ → K) : Matrix ℕ ℕ K :=
  Matrix.of fun i k ↦
    ∑ u ∈ Finset.range (i + 1), ∑ v ∈ Finset.range (k + 1),
      invLowerUnitriangular (luLower (hankelMatrix r q S)) i u *
        shiftedHankelEntry r q S u v *
        invUpperNonsingular (luUpper (hankelMatrix r q S)) v k

theorem reconstructBandMatrix_def (r q : ℕ) (S : ℕ → ℕ → ℕ → K) :
    reconstructBandMatrix r q S =
      Matrix.of fun i k ↦
        ∑ u ∈ Finset.range (i + 1), ∑ v ∈ Finset.range (k + 1),
          invLowerUnitriangular (luLower (hankelMatrix r q S)) i u *
            shiftedHankelEntry r q S u v *
            invUpperNonsingular (luUpper (hankelMatrix r q S)) v k := by rfl

theorem reconstructBandMatrix_apply (r q : ℕ) (S : ℕ → ℕ → ℕ → K) (i k : ℕ) :
    reconstructBandMatrix r q S i k =
      ∑ u ∈ Finset.range (i + 1), ∑ v ∈ Finset.range (k + 1),
        invLowerUnitriangular (luLower (hankelMatrix r q S)) i u *
          shiftedHankelEntry r q S u v *
          invUpperNonsingular (luUpper (hankelMatrix r q S)) v k := by rfl

end Reconstruction

/-! ### Inverse Moment Solvability and Uniqueness Theorem -/

section InverseSpectral

variable {K : Type*} [Field K]

private lemma det_leadingSubmatrix_hankel_ne_zero {r q : ℕ} {S : ℕ → ℕ → ℕ → K}
    (hdet : ∀ k, hankelDet r q S k ≠ 0) (k : ℕ) :
    (leadingSubmatrix (hankelMatrix r q S) k).det ≠ 0 := by
  rw [leadingSubmatrix_hankelMatrix, ← hankelDet_def]; exact hdet k

private lemma lu_mul_apply_range {H : Matrix ℕ ℕ K} (hH : ∀ k, (leadingSubmatrix H k).det ≠ 0)
    {i j N : ℕ} (hN : min i j ≤ N) :
    ∑ s ∈ Finset.range (N + 1), luLower H i s * luUpper H s j = H i j := by
  have hA := isLowerUnitriangularInf_luLower H
  have hB := isUpperNonsingularInf_luUpper hH
  rw [← lu_mul_apply hH i j]; symm
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hN)) fun s _ hnot ↦ ?_
  rw [Finset.mem_range, not_lt] at hnot
  rcases lt_or_ge i s with his | _
  · rw [hA.apply_eq_zero his, zero_mul]
  · rw [hB.apply_eq_zero (by omega : j < s), mul_zero]

private lemma sum_range_of_lower_inv {P Q : Matrix ℕ ℕ K} (hP : IsLowerTriangularInf P)
    (hQ : IsLowerTriangularInf Q) {i j N : ℕ} (hiN : i ≤ N)
    (hPQ : ∑ s ∈ Finset.Icc j i, P i s * Q s j = if i = j then 1 else 0) :
    ∑ s ∈ Finset.range (N + 1), P i s * Q s j = if i = j then 1 else 0 := by
  by_cases hji : j ≤ i
  · rw [← hPQ]; symm
    refine Finset.sum_subset (fun s hs ↦ by rw [Finset.mem_Icc] at hs; rw [Finset.mem_range]; omega)
      fun s _ hnot ↦ by
        rw [Finset.mem_Icc, not_and_or] at hnot
        rcases hnot with hsj | his
        · rw [hQ.apply_eq_zero (by omega : s < j), mul_zero]
        · rw [hP.apply_eq_zero (by omega : i < s), zero_mul]
  · rw [ite_eq_right (by omega)]
    exact Finset.sum_eq_zero fun s _ ↦ by
      rcases lt_or_ge i s with his | _
      · rw [hP.apply_eq_zero his, zero_mul]
      · rw [hQ.apply_eq_zero (by omega : s < j), mul_zero]

private lemma sum_range_invLower_mul {A : Matrix ℕ ℕ K} (hA : IsLowerUnitriangularInf A)
    {i j N : ℕ} (hiN : i ≤ N) :
    ∑ s ∈ Finset.range (N + 1), invLowerUnitriangular A i s * A s j = if i = j then 1 else 0 :=
  sum_range_of_lower_inv (isLowerUnitriangularInf_invLowerUnitriangular hA).isLowerTriangularInf
    hA.isLowerTriangularInf hiN (sum_invLowerUnitriangular_mul hA i j)

private lemma sum_range_mul_invLower {A : Matrix ℕ ℕ K} (hA : IsLowerUnitriangularInf A)
    {i j N : ℕ} (hiN : i ≤ N) :
    ∑ s ∈ Finset.range (N + 1), A i s * invLowerUnitriangular A s j = if i = j then 1 else 0 :=
  sum_range_of_lower_inv hA.isLowerTriangularInf
    (isLowerUnitriangularInf_invLowerUnitriangular hA).isLowerTriangularInf hiN
    (sum_mul_invLowerUnitriangular hA i j)

private lemma sum_range_mul_invUpper {B : Matrix ℕ ℕ K} (hB : IsUpperNonsingularInf B)
    {i j N : ℕ} (hjN : j ≤ N) :
    ∑ s ∈ Finset.range (N + 1), B i s * invUpperNonsingular B s j = if i = j then 1 else 0 := by
  have hBi := isUpperNonsingularInf_invUpperNonsingular hB
  by_cases hij : i ≤ j
  · rw [← sum_mul_invUpperNonsingular hB i j]; symm
    refine Finset.sum_subset (fun s hs ↦ by rw [Finset.mem_Icc] at hs; rw [Finset.mem_range]; omega)
      fun s _ hnot ↦ by
        rw [Finset.mem_Icc, not_and_or] at hnot
        rcases hnot with hsi | hjs
        · rw [hB.apply_eq_zero (by omega : s < i), zero_mul]
        · rw [hBi.apply_eq_zero (by omega : j < s), mul_zero]
  · rw [ite_eq_right (by omega)]
    exact Finset.sum_eq_zero fun s _ ↦ by
      rcases lt_or_ge s i with hsi | _
      · rw [hB.apply_eq_zero hsi, zero_mul]
      · rw [hBi.apply_eq_zero (by omega : j < s), mul_zero]

private lemma mul_colFinite_eq_sum_range {r q : ℕ} {M : Matrix ℕ ℕ K} (hM : IsBanded r q M)
    (X : Matrix.ColFinite ℕ K) {i k N : ℕ} (hkN : k + q ≤ N) :
    (X * toColFinite M hM) i k = ∑ s ∈ Finset.range (N + 1), X i s * M s k := by
  have hM_cf : IsBanded r q (toColFinite M hM).toMatrix := by rw [toMatrix_toColFinite]; exact hM
  rw [mul_apply_eq_sum_Icc_right X (toColFinite M hM) hM_cf i k]
  simp_rw [toColFinite_apply]
  refine Finset.sum_subset (fun s hs ↦ by rw [Finset.mem_Icc] at hs; rw [Finset.mem_range]; omega)
    fun s _ hnot ↦ ?_
  rw [Finset.mem_Icc, not_and_or] at hnot
  rcases hnot with hs1 | hs2
  · rw [hM.apply_eq_zero_of_upper (by omega), mul_zero]
  · rw [hM.apply_eq_zero_of_lower (by omega), mul_zero]

private lemma sum_range_mul_ite (k : ℕ) (f : ℕ → K) :
    ∑ s ∈ Finset.range (k + 1), f s * (if s = k then 1 else 0) = f k := by
  rw [Finset.sum_eq_single k (fun _ _ hs ↦ by rw [ite_eq_right hs, mul_zero])
    (fun hk ↦ False.elim (hk (Finset.mem_range.mpr (Nat.lt_succ_self k)))),
    ite_eq_left rfl, mul_one]

private lemma sum_range_ite_mul (i : ℕ) (f : ℕ → K) :
    ∑ s ∈ Finset.range (i + 1), (if i = s then 1 else 0) * f s = f i := by
  rw [Finset.sum_eq_single i (fun _ _ hs ↦ by rw [ite_eq_right hs.symm, zero_mul])
    (fun hi ↦ False.elim (hi (Finset.mem_range.mpr (Nat.lt_succ_self i)))),
    ite_eq_left rfl, one_mul]

/-- Boundary columns of `luUpper (hankelMatrix r q S)`: under band-normalization and nonvanishing
principal Hankel determinants, `luUpper H s j = δ_{s, j}` for every `j < q` and `s : ℕ`. -/
theorem luUpper_eq_one_of_lt_q {r q : ℕ} (hr : 0 < r) {S : ℕ → ℕ → ℕ → K}
    (hS : IsNormalizedMoments r q S) (hdet : ∀ k, hankelDet r q S k ≠ 0) {s j : ℕ} (hj : j < q) :
    luUpper (hankelMatrix r q S) s j = if s = j then 1 else 0 := by
  have hdet' := det_leadingSubmatrix_hankel_ne_zero hdet
  have hA := isLowerUnitriangularInf_luLower (hankelMatrix r q S)
  have hB := isUpperNonsingularInf_luUpper hdet'
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    rcases lt_or_ge j s with hjs | hsj
    · rw [ite_eq_right hjs.ne', hB.apply_eq_zero hjs]
    · have hlu := lu_mul_apply hdet' s j
      rw [min_eq_left hsj, Finset.sum_range_succ, hA.diag s, one_mul, hankelMatrix_apply,
        hankelEntry_def] at hlu
      have hzero : ∑ t ∈ Finset.range s,
          luLower (hankelMatrix r q S) s t * luUpper (hankelMatrix r q S) t j = 0 :=
        Finset.sum_eq_zero fun t ht ↦ by
          rw [Finset.mem_range] at ht; rw [ih t ht, ite_eq_right (by omega), mul_zero]
      rw [hzero, zero_add] at hlu
      have hdivj : j / q = 0 := Nat.div_eq_of_lt hj
      have hmodj : j % q = j := Nat.mod_eq_of_lt hj
      have hsr : s % r + (s / r + j / q) * r = s := by
        rw [hdivj, add_zero, add_comm, Nat.mul_comm, Nat.div_add_mod]
      have hval := (isNormalizedMoments_iff.mp hS).1 (s / r + j / q) (s % r) (j % q)
        (Nat.mod_lt s hr) (by rw [hmodj]; exact hj) (Or.inr (by rw [hsr, hmodj]; exact hsj))
      rw [hlu, hval, hsr, hmodj]

/-- Boundary rows of `luLower (hankelMatrix r q S)`: under band-normalization and nonvanishing
principal Hankel determinants, `luLower H i s = δ_{i, s}` for every `i < r` and `s : ℕ`. -/
theorem luLower_eq_one_of_lt_r {r q : ℕ} (hq : 0 < q) {S : ℕ → ℕ → ℕ → K}
    (hS : IsNormalizedMoments r q S) (hdet : ∀ k, hankelDet r q S k ≠ 0) {i s : ℕ} (hi : i < r) :
    luLower (hankelMatrix r q S) i s = if i = s then 1 else 0 := by
  have hdet' := det_leadingSubmatrix_hankel_ne_zero hdet
  have hA := isLowerUnitriangularInf_luLower (hankelMatrix r q S)
  have hB := isUpperNonsingularInf_luUpper hdet'
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    rcases lt_trichotomy i s with his | rfl | hsi
    · rw [ite_eq_right his.ne, hA.apply_eq_zero his]
    · rw [ite_eq_left rfl, hA.diag i]
    · rw [ite_eq_right hsi.ne']
      have hlu := lu_mul_apply hdet' i s
      rw [min_eq_right hsi.le, Finset.sum_range_succ, hankelMatrix_apply, hankelEntry_def] at hlu
      have hzero : ∑ t ∈ Finset.range s,
          luLower (hankelMatrix r q S) i t * luUpper (hankelMatrix r q S) t s = 0 :=
        Finset.sum_eq_zero fun t ht ↦ by
          rw [Finset.mem_range] at ht; rw [ih t ht, ite_eq_right (by omega), zero_mul]
      have hdivi : i / r = 0 := Nat.div_eq_of_lt hi
      have hmodi : i % r = i := Nat.mod_eq_of_lt hi
      have hsq : s % q + (i / r + s / q) * q = s := by
        rw [hdivi, zero_add, add_comm, Nat.mul_comm, Nat.div_add_mod]
      have hH0 : S (i / r + s / q) (i % r) (s % q) = 0 :=
        (isNormalizedMoments_iff.mp hS).2 (i / r + s / q) (i % r) (s % q) (by rw [hmodi]; exact hi)
          (Nat.mod_lt s hq) (by rw [hsq, hmodi]; exact hsi)
      rw [hzero, zero_add, hH0] at hlu
      exact (mul_eq_zero.mp hlu).resolve_right (hB.diag_ne_zero s)

/-- Left-shift representation `M = A⁻¹ shift_r(A)` of the reconstructed band matrix. -/
theorem reconstructBandMatrix_eq_invLower_shift {r q : ℕ} (hr : 0 < r) {S : ℕ → ℕ → ℕ → K}
    (hdet : ∀ k, hankelDet r q S k ≠ 0) (i k : ℕ) :
    reconstructBandMatrix r q S i k =
      ∑ u ∈ Finset.range (i + 1),
        invLowerUnitriangular (luLower (hankelMatrix r q S)) i u *
          luLower (hankelMatrix r q S) (u + r) k := by
  have hdet' := det_leadingSubmatrix_hankel_ne_zero hdet
  have hB := isUpperNonsingularInf_luUpper hdet'
  rw [reconstructBandMatrix_apply]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hstep : ∀ v ∈ Finset.range (k + 1),
      invLowerUnitriangular (luLower (hankelMatrix r q S)) i u * shiftedHankelEntry r q S u v *
          invUpperNonsingular (luUpper (hankelMatrix r q S)) v k =
        ∑ s ∈ Finset.range (k + 1),
          invLowerUnitriangular (luLower (hankelMatrix r q S)) i u *
            luLower (hankelMatrix r q S) (u + r) s *
            (luUpper (hankelMatrix r q S) s v *
              invUpperNonsingular (luUpper (hankelMatrix r q S)) v k) := fun v hv ↦ by
    rw [Finset.mem_range] at hv
    have hsh : shiftedHankelEntry r q S u v = ∑ s ∈ Finset.range (k + 1),
        luLower (hankelMatrix r q S) (u + r) s * luUpper (hankelMatrix r q S) s v := by
      rw [shiftedHankelEntry_eq_hankelEntry_row hr, ← hankelMatrix_apply,
        lu_mul_apply_range hdet' (le_trans (min_le_right _ _) (Nat.lt_succ_iff.mp hv))]
    rw [hsh, Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_range_mul_invUpper hB (le_refl k)]
  exact sum_range_mul_ite k _

/-- Right-shift representation `M = shift_q(B) B⁻¹` of the reconstructed band matrix. -/
theorem reconstructBandMatrix_eq_shift_invUpper {r q : ℕ} (hq : 0 < q) {S : ℕ → ℕ → ℕ → K}
    (hdet : ∀ k, hankelDet r q S k ≠ 0) (i k : ℕ) :
    reconstructBandMatrix r q S i k =
      ∑ v ∈ Finset.range (k + 1),
        luUpper (hankelMatrix r q S) i (v + q) *
          invUpperNonsingular (luUpper (hankelMatrix r q S)) v k := by
  have hdet' := det_leadingSubmatrix_hankel_ne_zero hdet
  have hA := isLowerUnitriangularInf_luLower (hankelMatrix r q S)
  rw [reconstructBandMatrix_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hstep : ∀ u ∈ Finset.range (i + 1),
      invLowerUnitriangular (luLower (hankelMatrix r q S)) i u * shiftedHankelEntry r q S u v *
          invUpperNonsingular (luUpper (hankelMatrix r q S)) v k =
        ∑ s ∈ Finset.range (i + 1),
          (invLowerUnitriangular (luLower (hankelMatrix r q S)) i u *
            luLower (hankelMatrix r q S) u s) *
            (luUpper (hankelMatrix r q S) s (v + q) *
              invUpperNonsingular (luUpper (hankelMatrix r q S)) v k) := fun u hu ↦ by
    rw [Finset.mem_range] at hu
    have hsh : shiftedHankelEntry r q S u v = ∑ s ∈ Finset.range (i + 1),
        luLower (hankelMatrix r q S) u s * luUpper (hankelMatrix r q S) s (v + q) := by
      rw [shiftedHankelEntry_eq_hankelEntry_col hq, ← hankelMatrix_apply,
        lu_mul_apply_range hdet' (le_trans (min_le_left _ _) (Nat.lt_succ_iff.mp hu))]
    rw [hsh, Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
  simp_rw [← Finset.sum_mul, sum_range_invLower_mul hA (le_refl i)]
  exact sum_range_ite_mul i _

/-- Extreme `q`-th subdiagonal formula for the reconstructed band matrix:
`reconstructBandMatrix r q S (k + q) k = luUpper H (k + q) (k + q) / luUpper H k k`. -/
theorem reconstructBandMatrix_subdiag {r q : ℕ} (hq : 0 < q) {S : ℕ → ℕ → ℕ → K}
    (hdet : ∀ k, hankelDet r q S k ≠ 0) (k : ℕ) :
    reconstructBandMatrix r q S (k + q) k =
      luUpper (hankelMatrix r q S) (k + q) (k + q) / luUpper (hankelMatrix r q S) k k := by
  have hB := isUpperNonsingularInf_luUpper (det_leadingSubmatrix_hankel_ne_zero hdet)
  rw [reconstructBandMatrix_eq_shift_invUpper hq hdet (k + q) k, Finset.sum_eq_single k
    (fun v hv hvk ↦ by rw [Finset.mem_range] at hv; rw [hB.apply_eq_zero (by omega), zero_mul])
    (fun hk ↦ False.elim (hk (Finset.mem_range.mpr (Nat.lt_succ_self k)))),
    invUpperNonsingular_diag hB k, div_eq_mul_inv]

/-- Whenever `1 ≤ r`, `1 ≤ q`, and all principal Hankel determinants are nonzero, the reconstructed
matrix `reconstructBandMatrix r q S` is a normalized `(r, q)`-band matrix. -/
theorem isBandMatrix_reconstructBandMatrix {r q : ℕ} (hr : 1 ≤ r) (hq : 1 ≤ q)
    {S : ℕ → ℕ → ℕ → K} (hdet : ∀ k, hankelDet r q S k ≠ 0) :
    IsBandMatrix r q (reconstructBandMatrix r q S) := by
  have hA := isLowerUnitriangularInf_luLower (hankelMatrix r q S)
  have hAi := isLowerUnitriangularInf_invLowerUnitriangular hA
  have hB := isUpperNonsingularInf_luUpper (det_leadingSubmatrix_hankel_ne_zero hdet)
  rw [isBandMatrix_iff, isBanded_iff]
  refine ⟨hr, hq, ⟨fun i k hik ↦ ?_, fun i k hik ↦ ?_⟩, fun i ↦ ?_, fun k ↦ ?_⟩
  · rw [reconstructBandMatrix_eq_invLower_shift hr hdet i k]
    exact Finset.sum_eq_zero fun u hu ↦ by
      rw [Finset.mem_range] at hu; rw [hA.apply_eq_zero (by omega : u + r < k), mul_zero]
  · rw [reconstructBandMatrix_eq_shift_invUpper hq hdet i k]
    exact Finset.sum_eq_zero fun v hv ↦ by
      rw [Finset.mem_range] at hv; rw [hB.apply_eq_zero (by omega : v + q < i), zero_mul]
  · rw [reconstructBandMatrix_eq_invLower_shift hr hdet i (i + r), Finset.sum_eq_single i
      (fun u hu hui ↦ by rw [Finset.mem_range] at hu; rw [hA.apply_eq_zero (by omega), mul_zero])
      (fun hi ↦ False.elim (hi (Finset.mem_range.mpr (Nat.lt_succ_self i)))),
      hAi.diag i, hA.diag (i + r), one_mul]
  · rw [reconstructBandMatrix_subdiag hq hdet k]
    exact div_ne_zero (hB.diag_ne_zero (k + q)) (hB.diag_ne_zero k)

/-- Left Krylov shift identity `A M = shift_r(A)` for the reconstructed band matrix. -/
theorem leftKrylov_reconstructBandMatrix_mul {r q : ℕ} (hr : 0 < r) {S : ℕ → ℕ → ℕ → K}
    (hdet : ∀ k, hankelDet r q S k ≠ 0) (i k : ℕ) :
    ∑ t ∈ Finset.range (i + 1),
        luLower (hankelMatrix r q S) i t * reconstructBandMatrix r q S t k =
      luLower (hankelMatrix r q S) (i + r) k := by
  have hA := isLowerUnitriangularInf_luLower (hankelMatrix r q S)
  have hAi := isLowerUnitriangularInf_invLowerUnitriangular hA
  have hinner : ∀ t ∈ Finset.range (i + 1),
      luLower (hankelMatrix r q S) i t * reconstructBandMatrix r q S t k =
        ∑ u ∈ Finset.range (i + 1),
          luLower (hankelMatrix r q S) i t *
            invLowerUnitriangular (luLower (hankelMatrix r q S)) t u *
            luLower (hankelMatrix r q S) (u + r) k := fun t ht ↦ by
    rw [Finset.mem_range] at ht
    rw [reconstructBandMatrix_eq_invLower_shift hr hdet t k, Finset.mul_sum]
    refine (Finset.sum_subset (Finset.range_mono (by omega : t + 1 ≤ i + 1)) fun u _ hnot ↦ ?_)
      |>.trans (Finset.sum_congr rfl fun _ _ ↦ by ring)
    rw [Finset.mem_range] at hnot; rw [hAi.apply_eq_zero (by omega : t < u), zero_mul, mul_zero]
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  simp_rw [← Finset.sum_mul, sum_range_mul_invLower hA (le_refl i)]
  exact sum_range_ite_mul i _

/-- Iterated left Krylov shift identity `A M^n = shift_{n r}(A)` for the reconstructed band matrix.
-/
theorem leftKrylov_reconstructBandMatrix_pow {r q : ℕ} (hr : 1 ≤ r) (hq : 1 ≤ q)
    {S : ℕ → ℕ → ℕ → K} (hdet : ∀ k, hankelDet r q S k ≠ 0) (n i k : ℕ) :
    let hM := isBandMatrix_reconstructBandMatrix hr hq hdet
    ∑ t ∈ Finset.range (i + 1), luLower (hankelMatrix r q S) i t *
        ((toColFinite (reconstructBandMatrix r q S) hM.isBanded) ^ n) t k =
      luLower (hankelMatrix r q S) (i + n * r) k := by
  intro hM
  have hA := isLowerUnitriangularInf_luLower (hankelMatrix r q S)
  induction n generalizing k with
  | zero =>
    rw [pow_zero, zero_mul, add_zero]
    by_cases hki : k ≤ i
    · rw [Finset.sum_eq_single k (fun _ _ htk ↦ by rw [Matrix.ColFinite.one_apply_ne htk, mul_zero])
        (fun hk ↦ False.elim (hk (Finset.mem_range.mpr (Nat.lt_succ_of_le hki))))]
      simp
    · rw [hA.apply_eq_zero (by omega : i < k)]
      exact Finset.sum_eq_zero fun t ht ↦ by
        rw [Finset.mem_range] at ht; rw [Matrix.ColFinite.one_apply_ne (by omega : t ≠ k), mul_zero]
  | succ n ih =>
    let N := max (i + n * r) (k + q)
    have hpow : ∀ t, ((toColFinite (reconstructBandMatrix r q S) hM.isBanded) ^ (n + 1)) t k =
        ∑ s ∈ Finset.range (N + 1),
          ((toColFinite (reconstructBandMatrix r q S) hM.isBanded) ^ n) t s *
            reconstructBandMatrix r q S s k := fun t ↦ by
      rw [pow_succ]; exact mul_colFinite_eq_sum_range hM.isBanded _ (le_max_right _ _)
    have hstep : ∑ t ∈ Finset.range (i + 1), luLower (hankelMatrix r q S) i t *
          ((toColFinite (reconstructBandMatrix r q S) hM.isBanded) ^ (n + 1)) t k =
        ∑ s ∈ Finset.range (N + 1),
          luLower (hankelMatrix r q S) (i + n * r) s * reconstructBandMatrix r q S s k := by
      simp_rw [hpow, Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun s _ ↦ by simp_rw [← mul_assoc, ← Finset.sum_mul, ih s]
    have htrunc : ∑ s ∈ Finset.range (N + 1),
          luLower (hankelMatrix r q S) (i + n * r) s * reconstructBandMatrix r q S s k =
        ∑ s ∈ Finset.range (i + n * r + 1),
          luLower (hankelMatrix r q S) (i + n * r) s * reconstructBandMatrix r q S s k := by
      symm
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_left _ _)))
        fun s _ hnot ↦ ?_
      rw [Finset.mem_range, not_lt] at hnot; rw [hA.apply_eq_zero (by omega), zero_mul]
    rw [hstep, htrunc, leftKrylov_reconstructBandMatrix_mul hr hdet (i + n * r) k,
      show i + n * r + r = i + (n + 1) * r by ring]

/-- Moment recovery: under band-normalization and nonvanishing principal Hankel determinants, the
reconstructed band matrix `reconstructBandMatrix r q S` has moment sequence `S`. -/
theorem moment_reconstructBandMatrix {r q : ℕ} (hr : 1 ≤ r) (hq : 1 ≤ q) {S : ℕ → ℕ → ℕ → K}
    (hS : IsNormalizedMoments r q S) (hdet : ∀ k, hankelDet r q S k ≠ 0) (k m n : ℕ) (hm : m < r)
    (hn : n < q) :
    moment (toColFinite (reconstructBandMatrix r q S)
        (isBandMatrix_reconstructBandMatrix hr hq hdet).isBanded) k m n = S k m n := by
  have hdet' := det_leadingSubmatrix_hankel_ne_zero hdet
  have h1 : ((toColFinite (reconstructBandMatrix r q S)
        (isBandMatrix_reconstructBandMatrix hr hq hdet).isBanded) ^ k) m n =
      ∑ t ∈ Finset.range (m + 1), luLower (hankelMatrix r q S) m t *
        ((toColFinite (reconstructBandMatrix r q S)
          (isBandMatrix_reconstructBandMatrix hr hq hdet).isBanded) ^ k) t n := by
    simp_rw [luLower_eq_one_of_lt_r hq hS hdet hm]; symm; exact sum_range_ite_mul m _
  have h2 := leftKrylov_reconstructBandMatrix_pow hr hq hdet k m n
  have h3 : luLower (hankelMatrix r q S) (m + k * r) n = hankelMatrix r q S (m + k * r) n := by
    rw [← lu_mul_apply_range hdet' (min_le_right (m + k * r) n)]
    simp_rw [luUpper_eq_one_of_lt_q hr hS hdet hn]; symm; exact sum_range_mul_ite n _
  have h4 : hankelMatrix r q S (m + k * r) n = S k m n := by
    rw [hankelMatrix_apply, hankelEntry_def, Nat.add_mul_div_right m k hr, Nat.div_eq_of_lt hm,
      zero_add, Nat.div_eq_of_lt hn, add_zero, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hm,
      Nat.mod_eq_of_lt hn]
  rw [moment_apply, h1, h2, h3, h4]

private lemma hankelMatrix_eq_of_moment_eq {R : Type*} {r q : ℕ} (hr : 0 < r) (hq : 0 < q)
    {S₁ S₂ : ℕ → ℕ → ℕ → R} (hS : ∀ k m n, m < r → n < q → S₁ k m n = S₂ k m n) :
    hankelMatrix r q S₁ = hankelMatrix r q S₂ := by
  ext i j
  rw [hankelMatrix_apply, hankelMatrix_apply, hankelEntry_def, hankelEntry_def]
  exact hS _ _ _ (Nat.mod_lt i hr) (Nat.mod_lt j hq)

/-- Uniqueness of the infinite inverse moment solution: any `(r, q)`-band matrix `M` whose moments
match `S` coincides with `reconstructBandMatrix r q S`. -/
theorem eq_reconstructBandMatrix_of_moment_eq {r q : ℕ} {M : Matrix ℕ ℕ K} (hM : IsBandMatrix r q M)
    {S : ℕ → ℕ → ℕ → K}
    (hS : ∀ k m n, m < r → n < q → moment (toColFinite M hM.isBanded) k m n = S k m n) :
    M = reconstructBandMatrix r q S := by
  have hH_eq : hankelMatrix r q (moment (toColFinite M hM.isBanded)) = hankelMatrix r q S :=
    hankelMatrix_eq_of_moment_eq hM.r_pos hM.q_pos hS
  have hdet : ∀ k, hankelDet r q S k ≠ 0 := fun k ↦ by
    rw [hankelDet_def, ← leadingSubmatrix_hankelMatrix, ← hH_eq, leadingSubmatrix_hankelMatrix,
      ← hankelDet_def]
    exact hankelDet_moment_ne_zero hM k
  have hA_eq : luLower (hankelMatrix r q S) = leftKrylov r q M hM.isBanded := by
    rw [← hH_eq, leftKrylov_eq_luLower hM]
  have hA := isLowerUnitriangularInf_leftKrylov hM
  have hshift : ∀ u k, leftKrylov r q M hM.isBanded (u + r) k =
      ∑ s ∈ Finset.range (u + 1), leftKrylov r q M hM.isBanded u s * M s k := fun u k ↦ by
    rw [leftKrylov_apply, Nat.add_div_right u hM.r_pos, Nat.add_mod_right, pow_succ,
      mul_colFinite_eq_sum_range hM.isBanded _ (le_max_right u (k + q))]
    simp_rw [← leftKrylov_apply]; symm
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_left u (k + q))))
      fun s _ hnot ↦ ?_
    rw [Finset.mem_range, not_lt] at hnot; rw [hA.apply_eq_zero (by omega : u < s), zero_mul]
  ext i k; symm
  rw [reconstructBandMatrix_eq_invLower_shift hM.r_pos hdet i k, hA_eq]
  have hinner : ∀ u ∈ Finset.range (i + 1),
      invLowerUnitriangular (leftKrylov r q M hM.isBanded) i u *
          leftKrylov r q M hM.isBanded (u + r) k =
        ∑ s ∈ Finset.range (i + 1),
          (invLowerUnitriangular (leftKrylov r q M hM.isBanded) i u *
            leftKrylov r q M hM.isBanded u s) * M s k := fun u hu ↦ by
    rw [Finset.mem_range] at hu; rw [hshift u k, Finset.mul_sum]
    refine (Finset.sum_subset (Finset.range_mono (by omega : u + 1 ≤ i + 1)) fun s _ hnot ↦ ?_)
      |>.trans (Finset.sum_congr rfl fun _ _ ↦ by ring)
    rw [Finset.mem_range] at hnot; rw [hA.apply_eq_zero (by omega : u < s), zero_mul, mul_zero]
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  simp_rw [← Finset.sum_mul, sum_range_invLower_mul hA (le_refl i)]
  exact sum_range_ite_mul i _

/-- Infinite-order inverse moment solvability characterization for `(r, q)`-band matrices. -/
theorem exists_isBandMatrix_iff {r q : ℕ} (hr : 1 ≤ r) (hq : 1 ≤ q) (S : ℕ → ℕ → ℕ → K) :
    (∃ M : Matrix ℕ ℕ K, ∃ hM : IsBandMatrix r q M,
        ∀ k m n, m < r → n < q → moment (toColFinite M hM.isBanded) k m n = S k m n) ↔
      IsNormalizedMoments r q S ∧ ∀ k, hankelDet r q S k ≠ 0 := by
  refine ⟨fun ⟨M, hM, hS⟩ ↦ ?_, fun ⟨hS, hdet⟩ ↦
    ⟨reconstructBandMatrix r q S, isBandMatrix_reconstructBandMatrix hr hq hdet,
      moment_reconstructBandMatrix hr hq hS hdet⟩⟩
  have hnorm := isNormalizedMoments_iff.mp (isNormalizedMoments_moment hM)
  refine ⟨isNormalizedMoments_iff.mpr
    ⟨fun l m n hm hn hc ↦ by rw [← hS l m n hm hn]; exact hnorm.1 l m n hm hn hc,
     fun l m n hm hn hc ↦ by rw [← hS l m n hm hn]; exact hnorm.2 l m n hm hn hc⟩, fun k ↦ ?_⟩
  have hH_eq := hankelMatrix_eq_of_moment_eq hM.r_pos hM.q_pos hS
  rw [hankelDet_def, ← leadingSubmatrix_hankelMatrix, ← hH_eq, leadingSubmatrix_hankelMatrix,
    ← hankelDet_def]
  exact hankelDet_moment_ne_zero hM k

/-- Existence and uniqueness of the reconstructed `(r, q)`-band matrix for any normalized moment
sequence with nonvanishing principal Hankel determinants. -/
theorem existsUnique_isBandMatrix {r q : ℕ} (hr : 1 ≤ r) (hq : 1 ≤ q) {S : ℕ → ℕ → ℕ → K}
    (hS : IsNormalizedMoments r q S) (hdet : ∀ k, hankelDet r q S k ≠ 0) :
    ∃! M : Matrix ℕ ℕ K, ∃ hM : IsBandMatrix r q M,
      ∀ k m n, m < r → n < q → moment (toColFinite M hM.isBanded) k m n = S k m n :=
  ⟨reconstructBandMatrix r q S,
    ⟨isBandMatrix_reconstructBandMatrix hr hq hdet, moment_reconstructBandMatrix hr hq hS hdet⟩,
    fun _ ⟨hM, hM_mom⟩ ↦ eq_reconstructBandMatrix_of_moment_eq hM hM_mom⟩

/-- Headline iff characterization of unique solvability for the infinite-order `(r, q)` inverse
moment problem. -/
theorem existsUnique_isBandMatrix_iff {r q : ℕ} (hr : 1 ≤ r) (hq : 1 ≤ q) (S : ℕ → ℕ → ℕ → K) :
    (∃! M : Matrix ℕ ℕ K, ∃ hM : IsBandMatrix r q M,
        ∀ k m n, m < r → n < q → moment (toColFinite M hM.isBanded) k m n = S k m n) ↔
      IsNormalizedMoments r q S ∧ ∀ k, hankelDet r q S k ≠ 0 :=
  ⟨fun ⟨M, h, _⟩ ↦ (exists_isBandMatrix_iff hr hq S).mp ⟨M, h⟩,
   fun ⟨hS, hdet⟩ ↦ existsUnique_isBandMatrix hr hq hS hdet⟩

/-- Single-row (`r = 1`) specialization of the infinite-order inverse moment theorem. -/
theorem existsUnique_isBandMatrix_r_one_iff {q : ℕ} (hq : 1 ≤ q) (S : ℕ → ℕ → ℕ → K) :
    (∃! M : Matrix ℕ ℕ K, ∃ hM : IsBandMatrix 1 q M,
        ∀ k n, n < q → moment (toColFinite M hM.isBanded) k 0 n = S k 0 n) ↔
      (∀ l n, n < q → l ≤ n → S l 0 n = if l = n then 1 else 0) ∧
        ∀ k, hankelDet 1 q S k ≠ 0 := by
  have heq : ∀ M : Matrix ℕ ℕ K,
      (∃ hM : IsBandMatrix 1 q M,
        ∀ k n, n < q → moment (toColFinite M hM.isBanded) k 0 n = S k 0 n) ↔
      (∃ hM : IsBandMatrix 1 q M,
        ∀ k m n, m < 1 → n < q → moment (toColFinite M hM.isBanded) k m n = S k m n) := fun _ ↦
    ⟨fun ⟨hM, h⟩ ↦ ⟨hM, fun k m n hm hn ↦ by rw [Nat.lt_one_iff.mp hm]; exact h k n hn⟩,
     fun ⟨hM, h⟩ ↦ ⟨hM, fun k n hn ↦ h k 0 n zero_lt_one hn⟩⟩
  simp_rw [existsUnique_congr heq, existsUnique_isBandMatrix_iff (le_refl 1) hq S,
    isNormalizedMoments_r_one_iff]

/-- Infinite rank consequence: whenever `hankelDet r q S n ≠ 0` over an integral domain, the
leading `(n + 1) × (n + 1)` generalized Hankel submatrix has full rank `n + 1`. -/
theorem rank_hankelSubmatrix_eq {R : Type*} [CommRing R] [IsDomain R] {r q : ℕ}
    {S : ℕ → ℕ → ℕ → R} {n : ℕ} (hdet : hankelDet r q S n ≠ 0) :
    (hankelSubmatrix r q S n).rank = n + 1 := by
  rw [Matrix.rank_of_det_ne_zero (by rwa [← hankelDet_def]), Fintype.card_fin]

/-- For every `(r, q)`-band matrix `M` over an integral domain and every `n : ℕ`, the leading
`(n + 1) × (n + 1)` generalized Hankel submatrix of its moments has full rank `n + 1` (hence the
generalized Hankel matrix has unbounded rank). -/
theorem rank_hankelSubmatrix_moment_eq {R : Type*} [CommRing R] [IsDomain R] {r q : ℕ}
    {M : Matrix ℕ ℕ R} (hM : IsBandMatrix r q M) (n : ℕ) :
    (hankelSubmatrix r q (moment (toColFinite M hM.isBanded)) n).rank = n + 1 :=
  rank_hankelSubmatrix_eq (hankelDet_moment_ne_zero hM n)

end InverseSpectral

/-! ### Sparsity Criterion via Modular Support -/

section Sparsity

variable {R : Type*}

/-- A normalized `(r, q)`-band matrix `M` is sparse if all interior diagonals vanish, i.e.,
`M i k = 0` whenever `k < i + r` and `i < k + q`. -/
def IsSparseBandMatrix [Zero R] [One R] (r q : ℕ) (M : Matrix ℕ ℕ R) : Prop :=
  IsBandMatrix r q M ∧ ∀ i k, k < i + r → i < k + q → M i k = 0

theorem isSparseBandMatrix_def [Zero R] [One R] (r q : ℕ) (M : Matrix ℕ ℕ R) :
    IsSparseBandMatrix r q M =
      (IsBandMatrix r q M ∧ ∀ i k, k < i + r → i < k + q → M i k = 0) := by rfl

@[simp, grind =] theorem isSparseBandMatrix_iff [Zero R] [One R] {r q : ℕ} {M : Matrix ℕ ℕ R} :
    IsSparseBandMatrix r q M ↔
      IsBandMatrix r q M ∧ ∀ i k, k < i + r → i < k + q → M i k = 0 := Iff.rfl

theorem IsSparseBandMatrix.isBandMatrix [Zero R] [One R] {r q : ℕ} {M : Matrix ℕ ℕ R}
    (hM : IsSparseBandMatrix r q M) : IsBandMatrix r q M := hM.1

theorem IsSparseBandMatrix.apply_eq_zero_of_inner [Zero R] [One R] {r q : ℕ} {M : Matrix ℕ ℕ R}
    (hM : IsSparseBandMatrix r q M) {i k : ℕ} (h1 : k < i + r) (h2 : i < k + q) :
    M i k = 0 := hM.2 i k h1 h2

/-- An infinite matrix `A : Matrix ℕ ℕ R` is supported on congruence classes modulo `d` if
`A i j = 0` whenever `i % d ≠ j % d`. -/
def ModSupported [Zero R] (d : ℕ) (A : Matrix ℕ ℕ R) : Prop :=
  ∀ i j, i % d ≠ j % d → A i j = 0

theorem modSupported_def [Zero R] (d : ℕ) (A : Matrix ℕ ℕ R) :
    ModSupported d A = (∀ i j, i % d ≠ j % d → A i j = 0) := by rfl

@[simp, grind =] theorem modSupported_iff [Zero R] {d : ℕ} {A : Matrix ℕ ℕ R} :
    ModSupported d A ↔ ∀ i j, i % d ≠ j % d → A i j = 0 := Iff.rfl

private lemma modSupported_lu_both {K : Type*} [Field K] {d : ℕ} {H : Matrix ℕ ℕ K}
    (hdet : ∀ k, (leadingSubmatrix H k).det ≠ 0) (hH : ModSupported d H) :
    ModSupported d (luLower H) ∧ ModSupported d (luUpper H) := by
  have hA := isLowerUnitriangularInf_luLower H
  have hB := isUpperNonsingularInf_luUpper hdet
  have hmain : ∀ m i j, min i j = m → i % d ≠ j % d → luLower H i j = 0 ∧ luUpper H i j = 0 :=
    fun m ↦ by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro i j hmin hne
      have hsum : ∑ s ∈ Finset.range m, luLower H i s * luUpper H s j = 0 :=
        Finset.sum_eq_zero fun s hs ↦ by
          rw [Finset.mem_range] at hs
          by_cases his : i % d = s % d
          · rw [(ih s hs s j (min_eq_left (by omega)) (by omega)).2, mul_zero]
          · rw [(ih s hs i s (min_eq_right (by omega)) his).1, zero_mul]
      have hlu := lu_mul_apply hdet i j
      rw [hmin, Finset.sum_range_succ, hsum, zero_add, hH i j hne] at hlu
      rcases lt_or_gt_of_ne (fun h : i = j ↦ hne (h ▸ rfl)) with hij | hji
      · have hmi : m = i := by rw [← hmin, min_eq_left hij.le]
        rw [hmi, hA.diag i, one_mul] at hlu
        exact ⟨hA.apply_eq_zero hij, hlu⟩
      · have hmj : m = j := by rw [← hmin, min_eq_right hji.le]
        rw [hmj] at hlu
        exact ⟨(mul_eq_zero.mp hlu).resolve_right (hB.diag_ne_zero j), hB.apply_eq_zero hji⟩
  exact ⟨fun i j hne ↦ (hmain (min i j) i j rfl hne).1,
    fun i j hne ↦ (hmain (min i j) i j rfl hne).2⟩

/-- Modular support is preserved by the lower-unitriangular `LU` factor `luLower H`. -/
theorem modSupported_luLower {K : Type*} [Field K] {d : ℕ} {H : Matrix ℕ ℕ K}
    (hdet : ∀ k, (leadingSubmatrix H k).det ≠ 0) (hH : ModSupported d H) :
    ModSupported d (luLower H) := (modSupported_lu_both hdet hH).1

/-- Modular support is preserved by the upper-triangular `LU` factor `luUpper H`. -/
theorem modSupported_luUpper {K : Type*} [Field K] {d : ℕ} {H : Matrix ℕ ℕ K}
    (hdet : ∀ k, (leadingSubmatrix H k).det ≠ 0) (hH : ModSupported d H) :
    ModSupported d (luUpper H) := (modSupported_lu_both hdet hH).2

/-- Modular support is preserved by the lower-unitriangular inverse `invLowerUnitriangular A`. -/
theorem modSupported_invLowerUnitriangular {K : Type*} [Field K] {d : ℕ} {A : Matrix ℕ ℕ K}
    (hA : IsLowerUnitriangularInf A) (hAd : ModSupported d A) :
    ModSupported d (invLowerUnitriangular A) := by
  have hAi := isLowerUnitriangularInf_invLowerUnitriangular hA
  have hmain : ∀ k i j, i - j = k → i % d ≠ j % d → invLowerUnitriangular A i j = 0 := fun k ↦ by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro i j hsub hne
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact hAi.apply_eq_zero hij
      · exact False.elim (hne rfl)
      · have hinv := sum_invLowerUnitriangular_mul hA i j
        rw [ite_eq_right hji.ne', Finset.sum_eq_single j (fun s hs hsj ↦ by
            rw [Finset.mem_Icc] at hs
            by_cases his : i % d = s % d
            · rw [hAd s j (by omega), mul_zero]
            · rw [ih (i - s) (by omega) i s rfl his, zero_mul])
          (fun hj ↦ False.elim (hj (Finset.mem_Icc.mpr ⟨le_refl j, hji.le⟩))),
          hA.diag j, mul_one] at hinv
        exact hinv
  exact fun i j hne ↦ hmain (i - j) i j rfl hne

/-- Modular support is preserved by the upper-nonsingular inverse `invUpperNonsingular B`. -/
theorem modSupported_invUpperNonsingular {K : Type*} [Field K] {d : ℕ} {B : Matrix ℕ ℕ K}
    (hB : IsUpperNonsingularInf B) (hBd : ModSupported d B) :
    ModSupported d (invUpperNonsingular B) := by
  have hBi := isUpperNonsingularInf_invUpperNonsingular hB
  have hmain : ∀ k i j, j - i = k → i % d ≠ j % d → invUpperNonsingular B i j = 0 := fun k ↦ by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro i j hsub hne
      rcases lt_trichotomy i j with hij | rfl | hji
      · have hinv := sum_invUpperNonsingular_mul hB i j
        rw [ite_eq_right hij.ne, Finset.sum_eq_single j (fun s hs hsj ↦ by
            rw [Finset.mem_Icc] at hs
            by_cases his : i % d = s % d
            · rw [hBd s j (by omega), mul_zero]
            · rw [ih (s - i) (by omega) i s rfl his, zero_mul])
          (fun hj ↦ False.elim (hj (Finset.mem_Icc.mpr ⟨hij.le, le_refl j⟩)))] at hinv
        exact (mul_eq_zero.mp hinv).resolve_right (hB.diag_ne_zero j)
      · exact False.elim (hne rfl)
      · exact hBi.apply_eq_zero hji
  exact fun i j hne ↦ hmain (j - i) i j rfl hne

private lemma pow_apply_eq_zero_of_isSparseBandMatrix [Ring R] {r q : ℕ} {M : Matrix ℕ ℕ R}
    (hM : IsSparseBandMatrix r q M) (n i j : ℕ) (hne : (i + n * r) % (q + r) ≠ j % (q + r)) :
    (toColFinite M hM.isBandMatrix.isBanded ^ n) i j = 0 := by
  let M_cf := toColFinite M hM.isBandMatrix.isBanded
  have hM_cf : IsBanded r q M_cf.toMatrix := by rw [toMatrix_toColFinite]; exact hM.1.isBanded
  change (M_cf ^ n) i j = 0
  induction n generalizing j with
  | zero =>
    rw [pow_zero]; rw [zero_mul, add_zero] at hne
    exact Matrix.ColFinite.one_apply_ne fun h ↦ hne (h ▸ rfl)
  | succ n ih =>
    rw [pow_succ, mul_apply_eq_sum_Icc_right (M_cf ^ n) M_cf hM_cf i j]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    by_cases hs : (s + r) % (q + r) = j % (q + r)
    · have hne' : (i + n * r) % (q + r) ≠ s % (q + r) := fun heq ↦ hne <| by
        rw [show i + (n + 1) * r = i + n * r + r by ring, Nat.add_mod, heq, ← Nat.add_mod, hs]
      rw [ih s hne', zero_mul]
    · have hMs : M s j = 0 := by
        rcases lt_trichotomy j (s + r) with h1 | rfl | h1
        · rcases lt_trichotomy s (j + q) with h2 | rfl | h2
          · exact hM.apply_eq_zero_of_inner h1 h2
          · exfalso; apply hs; rw [show j + q + r = j + (q + r) by ring, Nat.add_mod_right]
          · exact hM.isBandMatrix.apply_eq_zero_of_lower h2
        · exact False.elim (hs rfl)
        · exact hM.isBandMatrix.apply_eq_zero_of_upper h1
      rw [toColFinite_apply, hMs, mul_zero]

/-- The generalized Hankel matrix of any sparse `(r, q)`-band matrix is supported modulo `q + r`.
-/
theorem modSupported_hankelMatrix_of_isSparseBandMatrix [Ring R] {r q : ℕ} {M : Matrix ℕ ℕ R}
    (hM : IsSparseBandMatrix r q M) :
    ModSupported (q + r) (hankelMatrix r q (moment (toColFinite M hM.isBandMatrix.isBanded))) := by
  intro i j hne; rw [hankelMatrix_apply, hankelEntry_def, moment_apply]
  refine pow_apply_eq_zero_of_isSparseBandMatrix hM (i / r + j / q) (i % r) (j % q) fun heq ↦ hne ?_
  have hi : i % r + (i / r) * r = i := by rw [add_comm, Nat.mul_comm, Nat.div_add_mod]
  have hj : j % q + (j / q) * q = j := by rw [add_comm, Nat.mul_comm, Nat.div_add_mod]
  have hlhs : (i % r + (i / r + j / q) * r) + (j / q) * q = i + (j / q) * (q + r) := by linarith
  rw [← Nat.add_mul_mod_self_right i (j / q) (q + r), ← hlhs, Nat.add_mod, heq, ← Nat.add_mod, hj]

private lemma add_mod_ne_of_lt_lt {a b d : ℕ} (h1 : b < a) (h2 : a < b + d) :
    a % d ≠ b % d := fun heq ↦ by
  have ha := Nat.div_add_mod a d; have hb := Nat.div_add_mod b d
  rcases lt_or_ge (a / d) (b / d) with hlt | hge
  · have := Nat.mul_le_mul_left d hlt; rw [Nat.mul_succ] at this; omega
  · rcases eq_or_lt_of_le hge with he | hgt
    · rw [← he, heq] at ha; omega
    · have := Nat.mul_le_mul_left d hgt; rw [Nat.mul_succ] at this; omega

/-- Sparsity criterion for `(r, q)`-band matrices over a field `K`: a normalized `(r, q)`-band
matrix `M` is sparse iff the generalized Hankel matrix of its moments is supported modulo `q + r`.
-/
theorem isSparseBandMatrix_iff_modSupported_hankel {K : Type*} [Field K] {r q : ℕ}
    {M : Matrix ℕ ℕ K} (hM : IsBandMatrix r q M) :
    IsSparseBandMatrix r q M ↔
      ModSupported (q + r) (hankelMatrix r q (moment (toColFinite M hM.isBanded))) := by
  refine ⟨modSupported_hankelMatrix_of_isSparseBandMatrix, fun hH ↦ ?_⟩
  have hdet := hankelDet_moment_ne_zero hM
  have hA_mod := modSupported_luLower (det_leadingSubmatrix_hankel_ne_zero hdet) hH
  have hAi_mod := modSupported_invLowerUnitriangular
    (isLowerUnitriangularInf_luLower (hankelMatrix r q (moment (toColFinite M hM.isBanded)))) hA_mod
  have hM_eq : M = reconstructBandMatrix r q (moment (toColFinite M hM.isBanded)) :=
    eq_reconstructBandMatrix_of_moment_eq hM fun _ _ _ _ _ ↦ rfl
  refine ⟨hM, fun i k h1 h2 ↦ ?_⟩
  rw [hM_eq, reconstructBandMatrix_eq_invLower_shift hM.r_pos hdet i k]
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  by_cases hiu : i % (q + r) = u % (q + r)
  · have huk : (u + r) % (q + r) ≠ k % (q + r) := by
      rw [Nat.add_mod, ← hiu, ← Nat.add_mod]; exact add_mod_ne_of_lt_lt h1 (by omega)
    rw [hA_mod (u + r) k huk, mul_zero]
  · rw [hAi_mod i u hiu, zero_mul]

private lemma mod_eq_iff_add_mod_eq (a b c d : ℕ) :
    a % d = b % d ↔ (a + c) % d = (b + c) % d :=
  ⟨fun h ↦ by rw [Nat.add_mod, h, ← Nat.add_mod], fun h ↦ by
    cases d with | zero => simpa using h | succ d => exact Nat.ModEq.add_right_cancel' c h⟩

/-- Sparsity criterion specialized to `q = 1`: `M` is sparse iff `moment M_cf k m 0 = 0` whenever
`m < r` and `k % (r + 1) ≠ m`. -/
theorem isSparseBandMatrix_q_one_iff {K : Type*} [Field K] {r : ℕ} {M : Matrix ℕ ℕ K}
    (hM : IsBandMatrix r 1 M) :
    IsSparseBandMatrix r 1 M ↔
      ∀ k m, m < r → k % (r + 1) ≠ m → moment (toColFinite M hM.isBanded) k m 0 = 0 := by
  rw [isSparseBandMatrix_iff_modSupported_hankel hM, modSupported_iff]
  have hrel : ∀ i j, i % (1 + r) = j % (1 + r) ↔ (i / r + j) % (r + 1) = i % r := fun i j ↦ by
    have h1 : i + i / r = i % r + (i / r) * (r + 1) := by
      have hi : i % r + (i / r) * r = i := by rw [add_comm, Nat.mul_comm, Nat.div_add_mod]
      linarith
    rw [show 1 + r = r + 1 by omega, mod_eq_iff_add_mod_eq i j (i / r) (r + 1), h1,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Nat.lt_succ_of_lt (Nat.mod_lt i hM.r_pos)),
      add_comm j (i / r), eq_comm]
  refine ⟨fun h k m hm hne ↦ ?_, fun h i j hne ↦ ?_⟩
  · have h0 := h m k fun heq ↦ hne <| by
      have h' := (hrel m k).mp heq; rwa [Nat.div_eq_of_lt hm, zero_add, Nat.mod_eq_of_lt hm] at h'
    simpa [hankelMatrix_apply, hankelEntry_def, Nat.div_eq_of_lt hm, Nat.mod_eq_of_lt hm,
      Nat.mod_one] using h0
  · rw [hankelMatrix_apply, hankelEntry_def, Nat.div_one, Nat.mod_one]
    exact h (i / r + j) (i % r) (Nat.mod_lt i hM.r_pos) fun heq ↦ hne ((hrel i j).mpr heq)

/-- Sparsity criterion specialized to `r = 1`: `M` is sparse iff `moment M_cf k 0 n = 0` whenever
`n < q` and `k % (q + 1) ≠ n`. -/
theorem isSparseBandMatrix_r_one_iff {K : Type*} [Field K] {q : ℕ} {M : Matrix ℕ ℕ K}
    (hM : IsBandMatrix 1 q M) :
    IsSparseBandMatrix 1 q M ↔
      ∀ k n, n < q → k % (q + 1) ≠ n → moment (toColFinite M hM.isBanded) k 0 n = 0 := by
  rw [isSparseBandMatrix_iff_modSupported_hankel hM, modSupported_iff]
  have hrel : ∀ i j, i % (q + 1) = j % (q + 1) ↔ (i + j / q) % (q + 1) = j % q := fun i j ↦ by
    have h1 : j + j / q = j % q + (j / q) * (q + 1) := by
      have hj : j % q + (j / q) * q = j := by rw [add_comm, Nat.mul_comm, Nat.div_add_mod]
      linarith
    rw [mod_eq_iff_add_mod_eq i j (j / q) (q + 1), h1, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (Nat.lt_succ_of_lt (Nat.mod_lt j hM.q_pos))]
  refine ⟨fun h k n hn hne ↦ ?_, fun h i j hne ↦ ?_⟩
  · have h0 := h k n fun heq ↦ hne <| by
      have h' := (hrel k n).mp heq; rwa [Nat.div_eq_of_lt hn, add_zero, Nat.mod_eq_of_lt hn] at h'
    simpa [hankelMatrix_apply, hankelEntry_def, Nat.div_eq_of_lt hn, Nat.mod_eq_of_lt hn,
      Nat.mod_one] using h0
  · rw [hankelMatrix_apply, hankelEntry_def, Nat.div_one, Nat.mod_one]
    exact h (i + j / q) (j % q) (Nat.mod_lt j hM.q_pos) fun heq ↦ hne ((hrel i j).mpr heq)

end Sparsity

/-! ### Sharpness Witness for `(r, q) = (3, 1)` -/

section SharpnessWitness

/-- Concrete sparse `(3, 1)`-band matrix `M₀` over `ℂ` with `M₀ i j = 1` iff
`j = i + 3` or `i = j + 1`. -/
def witnessThreeOne : Matrix ℕ ℕ ℂ :=
  Matrix.of fun i j ↦ if j = i + 3 ∨ i = j + 1 then 1 else 0

theorem witnessThreeOne_def :
    witnessThreeOne = Matrix.of fun i j ↦ if j = i + 3 ∨ i = j + 1 then (1 : ℂ) else 0 := by rfl

@[simp, grind =]
theorem witnessThreeOne_apply (i j : ℕ) :
    witnessThreeOne i j = if j = i + 3 ∨ i = j + 1 then 1 else 0 := by rfl

/-- `witnessThreeOne` is a normalized `(3, 1)`-band matrix. -/
theorem isBandMatrix_witnessThreeOne : IsBandMatrix 3 1 witnessThreeOne := by
  rw [isBandMatrix_iff, isBanded_iff]
  refine ⟨by norm_num, le_refl 1, ⟨fun i k hik ↦ ?_, fun i k hik ↦ ?_⟩, fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [witnessThreeOne_apply, ite_eq_right (by omega)]
  · rw [witnessThreeOne_apply, ite_eq_right (by omega)]
  · rw [witnessThreeOne_apply, ite_eq_left (Or.inl rfl)]
  · rw [witnessThreeOne_apply, ite_eq_left (Or.inr rfl)]; exact one_ne_zero

/-- `witnessThreeOne` is a sparse `(3, 1)`-band matrix. -/
theorem isSparseBandMatrix_witnessThreeOne : IsSparseBandMatrix 3 1 witnessThreeOne :=
  ⟨isBandMatrix_witnessThreeOne, fun i k h1 h2 ↦ by
    rw [witnessThreeOne_apply, ite_eq_right (by omega)]⟩

/-- Perturbed `(3, 1)` moment sequence `S_bad` obtained from `witnessThreeOne` by adding row `m = 1`
into row `m = 2`: it satisfies `S_bad 0 m 0 = δ_{m, 0}` and `hankelDet 3 1 S_bad k = 1` for all
`k`, yet violates the lower-band condition `S_bad 1 2 0 = 0`. -/
def witnessThreeOneBadMoments (k m n : ℕ) : ℂ :=
  let S₀ := moment (toColFinite witnessThreeOne isBandMatrix_witnessThreeOne.isBanded)
  if n = 0 then
    if m = 0 then S₀ k 0 0
    else if m = 1 then S₀ k 1 0
    else if m = 2 then S₀ k 2 0 + S₀ k 1 0
    else 0
  else 0

theorem witnessThreeOneBadMoments_def (k m n : ℕ) :
    witnessThreeOneBadMoments k m n =
      let S₀ := moment (toColFinite witnessThreeOne isBandMatrix_witnessThreeOne.isBanded)
      if n = 0 then
        if m = 0 then S₀ k 0 0
        else if m = 1 then S₀ k 1 0
        else if m = 2 then S₀ k 2 0 + S₀ k 1 0
        else 0
      else 0 := by rfl

/-- `witnessThreeOneBadMoments` satisfies the `k = 0` normalization `S_bad 0 m 0 = δ_{m, 0}` for
all `m < 3`. -/
theorem witnessThreeOneBadMoments_zero {m : ℕ} (hm : m < 3) :
    witnessThreeOneBadMoments 0 m 0 = if m = 0 then 1 else 0 := by
  rw [witnessThreeOneBadMoments_def]
  interval_cases m
  · simp [moment_apply]
  · simp only [↓reduceIte, one_ne_zero, moment_apply, pow_zero]
    exact Matrix.ColFinite.one_apply_ne (by omega)
  · simp only [↓reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, moment_apply, pow_zero]
    rw [Matrix.ColFinite.one_apply_ne (by omega), Matrix.ColFinite.one_apply_ne (by omega),
      add_zero]

/-- `witnessThreeOneBadMoments` satisfies the entire upper-band normalization clause of
`IsNormalizedMoments 3 1`. -/
theorem witnessThreeOneBadMoments_upper_norm (l m n : ℕ) (hm : m < 3) (hn : n < 1)
    (hcond : l = 0 ∨ m + l * 3 ≤ n) :
    witnessThreeOneBadMoments l m n = if m + l * 3 = n then 1 else 0 := by
  obtain rfl : n = 0 := Nat.lt_one_iff.mp hn
  obtain rfl : l = 0 := by omega
  simpa using witnessThreeOneBadMoments_zero hm

/-- All principal generalized Hankel determinants of `witnessThreeOneBadMoments` equal `1`
(hence are everywhere nonzero). -/
theorem hankelDet_witnessThreeOneBadMoments (k : ℕ) :
    hankelDet 3 1 witnessThreeOneBadMoments k = 1 := by
  let E : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
    Matrix.of fun i s ↦ if s = i then 1 else if i.1 % 3 = 2 ∧ s.1 + 1 = i.1 then 1 else 0
  have hE : ∀ i s, E i s =
      if s = i then 1 else if i.1 % 3 = 2 ∧ s.1 + 1 = i.1 then 1 else 0 := fun _ _ ↦ rfl
  have hE_tri : E.IsLowerTriangular := fun i s his ↦ by
    rw [hE, ite_eq_right (fun h ↦ absurd (h ▸ his) (lt_irrefl _)),
      ite_eq_right (fun h ↦ by have : i.1 < s.1 := his; omega)]
  have hE_det : E.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular E hE_tri]
    exact Finset.prod_eq_one fun i _ ↦ by rw [hE, ite_eq_left rfl]
  have hH_mul : hankelSubmatrix 3 1 witnessThreeOneBadMoments k =
      E * hankelSubmatrix 3 1
        (moment (toColFinite witnessThreeOne isBandMatrix_witnessThreeOne.isBanded)) k := by
    ext i j
    rw [hankelSubmatrix_apply, hankelEntry_def, Matrix.mul_apply, witnessThreeOneBadMoments_def]
    simp only [Nat.div_one, Nat.mod_one, ↓reduceIte]
    have hmod : i.1 % 3 < 3 := Nat.mod_lt i.1 (by norm_num)
    by_cases h2 : i.1 % 3 = 2
    · let i' : Fin (k + 1) := ⟨i.1 - 1, by omega⟩
      have hi'_ne : i' ≠ i := fun h ↦ by
        have := congrArg Fin.val h; dsimp only [i'] at this; omega
      have hEii : E i i = 1 := by rw [hE, ite_eq_left rfl]
      have hEii' : E i i' = 1 := by
        rw [hE, ite_eq_right hi'_ne, ite_eq_left ⟨h2, by dsimp only [i']; omega⟩]
      rw [← Finset.sum_subset (s₁ := {i, i'}) (Finset.subset_univ _), Finset.sum_pair hi'_ne.symm,
        hEii, hEii', one_mul, one_mul, hankelSubmatrix_apply, hankelSubmatrix_apply,
        hankelEntry_def, hankelEntry_def, Nat.div_one, Nat.mod_one,
        show i'.1 / 3 = i.1 / 3 by dsimp only [i']; omega,
        show i'.1 % 3 = 1 by dsimp only [i']; omega, h2]
      · norm_num
      · intro s _ hs
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
        rw [hE, ite_eq_right hs.1,
          ite_eq_right fun h ↦ hs.2 (Fin.ext (by dsimp only [i']; omega)), zero_mul]
    · have hEii : E i i = 1 := by rw [hE, ite_eq_left rfl]
      rw [Finset.sum_eq_single i
        (fun s _ hsi ↦ by rw [hE, ite_eq_right hsi, ite_eq_right fun h ↦ h2 h.1, zero_mul])
        (fun hi ↦ False.elim (hi (Finset.mem_univ i))),
        hEii, one_mul, hankelSubmatrix_apply, hankelEntry_def, Nat.div_one, Nat.mod_one]
      interval_cases h : i.1 % 3
      · simp
      · simp
      · exact False.elim (h2 rfl)
  have hdet0 : hankelDet 3 1
      (moment (toColFinite witnessThreeOne isBandMatrix_witnessThreeOne.isBanded)) k = 1 := by
    rw [hankelDet_moment_q_one isBandMatrix_witnessThreeOne k]
    exact Finset.prod_eq_one fun s _ ↦ by
      rw [witnessThreeOne_apply, ite_eq_left (Or.inr rfl), one_pow]
  rw [hankelDet_def, hH_mul, Matrix.det_mul, hE_det, one_mul, ← hankelDet_def, hdet0]

/-- Concrete lower-band violation `witnessThreeOneBadMoments 1 2 0 = 1`. -/
theorem witnessThreeOneBadMoments_one_two_zero : witnessThreeOneBadMoments 1 2 0 = 1 := by
  rw [witnessThreeOneBadMoments_def]
  simp only [↓reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, moment_apply, pow_one,
    toColFinite_apply, witnessThreeOne_apply]
  norm_num

/-- Sharpness witness: no `(3, 1)`-band matrix over `ℂ` realizes `witnessThreeOneBadMoments`, even
though it satisfies `S_bad 0 m 0 = δ_{m, 0}` and `hankelDet 3 1 S_bad k = 1 ≠ 0` for all `k`. -/
theorem not_exists_isBandMatrix_witnessThreeOneBadMoments :
    ¬ ∃ M : Matrix ℕ ℕ ℂ, ∃ hM : IsBandMatrix 3 1 M,
      ∀ k m, m < 3 →
        moment (toColFinite M hM.isBanded) k m 0 = witnessThreeOneBadMoments k m 0 := by
  rintro ⟨M, hM, hS⟩
  have h12 := hS 1 2 (by norm_num)
  rw [moment_apply, pow_one, toColFinite_apply, witnessThreeOneBadMoments_one_two_zero,
    hM.apply_eq_zero_of_lower (by norm_num : 0 + 1 < 2)] at h12
  exact zero_ne_one h12

end SharpnessWitness

end BandOperator
