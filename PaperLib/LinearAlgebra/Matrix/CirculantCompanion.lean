/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.Matrix.CompanionMatrix
public import PaperLib.LinearAlgebra.Matrix.CirculantSpectral
public import PaperLib.LinearAlgebra.Matrix.CriticalGroup
public import PaperLib.LinearAlgebra.Matrix.SmithNormalForm

import TauCeti.LinearAlgebra.Matrix.Divisibility
import TauCeti.LinearAlgebra.Matrix.InvariantFactor

/-!
# Cyclic Shift Matrices, Transpose Cokernel Invariance, and Mednykh's Companion Isomorphism

This module develops reusable integer-matrix infrastructure connecting cyclic shift operators,
transpose invariance of integral cokernels and critical groups, minor-gcd Smith normal form
invariant-factor formulas, and Mednykh's cokernel-companion isomorphism:

1. **Cyclic left-shift matrix**: `Matrix.leftShift R n` defined as
   `rowCirculant (Pi.single 1 1)`, with its evaluation, matrix-vector action, powers, order `n`,
   invertibility over any semiring, unit determinant over commutative rings, and transpose.
2. **Transpose invariance**: `Matrix.intCokerTransposeEquiv` and
   `Matrix.intCriticalGroupTransposeEquiv`, proved via `exists_rect_smith_normal_form` and
   `rectDiagonal_transpose`.
3. **Minor-gcd Smith normal form helpers**: `Matrix.minorGcdAt`, its evaluation and vanishing
   under rectangular Smith normal form (`Matrix.minorGcdAt_eq_prod_of_snf`,
   `Matrix.minorGcdAt_eq_zero_of_lt`), the full invariant-factor characterization
   `Matrix.exists_snf_invariantFactors_of_minorGcdAt`, and explicit `Fin 2` (`det ≠ 0`) and
   `Fin 4` (`det = 0`, `minorGcdAt M 3 ≠ 0`) corollaries.
4. **Mednykh's cokernel-companion isomorphism**: for any monic polynomial `p : ℤ[X]` of degree
   `m + 1` and any `n > 0`, `ℤ`-linear equivalences
   `(Polynomial.aeval (leftShift ℤ n) p).intCokernel ≃ₗ[ℤ]`
   `(companion (m + 1) p ^ n - 1).intCokernel` and
   `((companion (m + 1) p)ᵀ ^ n - 1).intCokernel ≃ₗ[ℤ]`
   `(Polynomial.aeval (leftShift ℤ n) p).intCokernel`, together with critical-group counterparts and
   the Laurent-shift helper `Matrix.intCokerLeftShiftPowMulEquiv`.
5. **Concrete integer witnesses**: `n = 3, p = X ^ 2 - 5 * X + 1` (nonsingular `ZMod 6 × ZMod 18`
   cokernel of cardinality `108`, plus Laurent-shift invariance) and a corank-one `Fin 4`
   invariant-factor witness.

## Main declarations

* `Matrix.leftShift`, `Matrix.leftShift_def`, `Matrix.leftShift_apply`, `Matrix.leftShift_mulVec`,
  `Matrix.leftShift_pow`, `Matrix.leftShift_pow_mulVec`, `Matrix.leftShift_pow_card`,
  `Matrix.isUnit_leftShift`, `Matrix.isUnit_det_leftShift`, `Matrix.leftShift_transpose`,
  `Matrix.leftShift_transpose_eq_pow`, `Matrix.leftShift_transpose_mulVec`.
* `Matrix.intCokerTransposeEquiv`, `Matrix.intCriticalGroupTransposeEquiv`.
* `Matrix.minorGcdAt`, `Matrix.minorGcdAt_def`, `Matrix.dvd_minorGcdAt_iff`,
  `Matrix.minorGcdAt_dvd_det_submatrix`, `Matrix.minorGcdAt_zero`, `Matrix.minorGcdAt_self`,
  `Matrix.minorGcdAt_transpose`, `Matrix.minorGcdAt_mul_of_isUnit_det`,
  `Matrix.minorGcdAt_eq_prod_of_snf`, `Matrix.minorGcdAt_eq_zero_of_lt`,
  `Matrix.exists_snf_invariantFactors_of_minorGcdAt`,
  `Matrix.fin_two_minorGcdAt_sq_dvd_det`,
  `Matrix.nonempty_intCoker_fin_two_addEquiv_zmod_prod_of_det_ne_zero`,
  `Matrix.nonempty_intCriticalGroup_fin_two_addEquiv_zmod_prod_of_det_ne_zero`,
  `Matrix.nonempty_intCoker_fin_four_addEquiv_of_det_eq_zero`,
  `Matrix.natCard_intCriticalGroup_fin_four_of_det_eq_zero`.
* `Matrix.intCokerAevalLeftShiftEquivCompanion`,
  `Matrix.intCokerCompanionTransposeEquivAevalLeftShift`,
  `Matrix.intCriticalGroupAevalLeftShiftEquivCompanion`,
  `Matrix.intCriticalGroupCompanionTransposeEquivAevalLeftShift`,
  `Matrix.isUnit_det_leftShift_pow`, `Matrix.isUnit_det_neg_leftShift_pow`,
  `Matrix.intCokerLeftShiftPowMulEquiv`,
  `Matrix.intCriticalGroupLeftShiftPowMulEquiv`.
* `Matrix.circulantCompanion_fin3_quadratic_witness`,
  `Matrix.circulantCompanion_fin3_laurent_witness`,
  `Matrix.circulantCompanion_fin4_corank_one_witness`.
-/

@[expose] public section


open PaperLib PaperLib.Matrix
open scoped Matrix Polynomial
open Polynomial

namespace Matrix

/-! ### 1. Cyclic left-shift matrix -/

section LeftShift

/-- The `n × n` cyclic left-shift matrix over `R`, defined as `rowCirculant (Pi.single 1 1)`,
so that `(leftShift R n) i j = 1` when `j = i + 1` and `0` otherwise. -/
def leftShift (R : Type*) [Zero R] [One R] (n : ℕ) [NeZero n] : Matrix (Fin n) (Fin n) R :=
  rowCirculant (Pi.single 1 1)

/-- Definitional equation for `Matrix.leftShift`. -/
theorem leftShift_def (R : Type*) [Zero R] [One R] (n : ℕ) [NeZero n] :
    leftShift R n = rowCirculant (Pi.single 1 1) :=
  rfl

@[simp, grind =]
theorem leftShift_apply (R : Type*) [Zero R] [One R] (n : ℕ) [NeZero n] (i j : Fin n) :
    leftShift R n i j = if j = i + 1 then 1 else 0 := by
  rw [leftShift_def, rowCirculant_apply, Pi.single_apply]
  congr 1
  exact propext (by rw [sub_eq_iff_eq_add, add_comm 1 i])

/-- Multiplying a vector on the left by `leftShift R n` shifts coordinates cyclically by `+1`. -/
@[simp]
theorem leftShift_mulVec {R : Type*} [Semiring R] {n : ℕ} [NeZero n] (x : Fin n → R) :
    leftShift R n *ᵥ x = fun i ↦ x (i + 1) := by
  ext i
  rw [mulVec, dotProduct, Fintype.sum_eq_single (i + 1)]
  · simp [leftShift_apply]
  · intro j hj
    simp [leftShift_apply, hj]

/-- The `k`-th power of `leftShift R n` is `rowCirculant (Pi.single (Fin.ofNat n k) 1)`. -/
theorem leftShift_pow {R : Type*} [Semiring R] (n : ℕ) [NeZero n] (k : ℕ) :
    leftShift R n ^ k = rowCirculant (Pi.single (Fin.ofNat n k) 1) := by
  induction k with
  | zero =>
    change (1 : Matrix (Fin n) (Fin n) R) = rowCirculant (Pi.single 0 1)
    rw [rowCirculant_single_one]
  | succ k ih =>
    rw [pow_succ, ih]
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_eq_single (j - 1)]
    · rw [leftShift_apply, ite_eq_left (by rw [sub_add_cancel]), mul_one, rowCirculant_apply,
        rowCirculant_apply, Pi.single_apply, Pi.single_apply]
      have hsucc : Fin.ofNat n (k + 1) = Fin.ofNat n k + 1 := by
        ext
        simp [Fin.ofNat_eq_cast, Fin.val_add]
      have heq : j - 1 - i = Fin.ofNat n k ↔ j - i = Fin.ofNat n (k + 1) := by
        rw [hsucc, sub_eq_iff_eq_add, sub_eq_iff_eq_add, sub_eq_iff_eq_add]
        constructor
        · intro h
          rw [h]
          abel
        · intro h
          rw [h]
          abel
      simp [Fin.ofNat_eq_cast] at heq ⊢
      simp [heq]
    · intro t ht
      have hne : j ≠ t + 1 := fun h ↦ ht (by rw [h, add_sub_cancel_right])
      simp [leftShift_apply, hne]

/-- Multiplying a vector on the left by `leftShift R n ^ k` shifts coordinates cyclically by
`Fin.ofNat n k`. -/
@[simp]
theorem leftShift_pow_mulVec {R : Type*} [Semiring R] {n : ℕ} [NeZero n] (k : ℕ) (x : Fin n → R) :
    (leftShift R n ^ k) *ᵥ x = fun i ↦ x (i + Fin.ofNat n k) := by
  induction k with
  | zero =>
    rw [pow_zero, one_mulVec]
    ext i
    rw [show Fin.ofNat n 0 = 0 from rfl, add_zero]
  | succ k ih =>
    rw [pow_succ', ← mulVec_mulVec, leftShift_mulVec, ih]
    ext i
    have hadd : Fin.ofNat n (k + 1) = 1 + Fin.ofNat n k := by
      ext
      simp [Fin.ofNat_eq_cast, Fin.val_add, add_comm]
    rw [hadd, ← add_assoc]

/-- Raising `leftShift R n` to the dimension `n` yields the identity matrix. -/
@[simp]
theorem leftShift_pow_card (R : Type*) [Semiring R] (n : ℕ) [NeZero n] :
    leftShift R n ^ n = 1 := by
  rw [leftShift_pow, show Fin.ofNat n n = 0 from Fin.ext (Nat.mod_self n),
    rowCirculant_single_one]

/-- `leftShift R n` is a unit in `Matrix (Fin n) (Fin n) R` over any semiring `R`. -/
theorem isUnit_leftShift (R : Type*) [Semiring R] (n : ℕ) [NeZero n] :
    IsUnit (leftShift R n) := by
  refine ⟨⟨leftShift R n, leftShift R n ^ (n - 1), ?_, ?_⟩, rfl⟩
  · rw [← pow_succ', Nat.sub_add_cancel (NeZero.pos n), leftShift_pow_card]
  · rw [← pow_succ, Nat.sub_add_cancel (NeZero.pos n), leftShift_pow_card]

/-- Over any commutative ring `R`, `(leftShift R n).det` is a unit. -/
theorem isUnit_det_leftShift (R : Type*) [CommRing R] (n : ℕ) [NeZero n] :
    IsUnit (leftShift R n).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_leftShift R n)

/-- Transposing `leftShift R n` gives the column-circulant shift
`Matrix.circulant (Pi.single 1 1)`. -/
@[simp]
theorem leftShift_transpose (R : Type*) [Zero R] [One R] (n : ℕ) [NeZero n] :
    (leftShift R n)ᵀ = Matrix.circulant (Pi.single 1 1) := by
  rw [leftShift_def, transpose_rowCirculant]

/-- Over any semiring `R`, `(leftShift R n)ᵀ = leftShift R n ^ (n - 1)`. -/
theorem leftShift_transpose_eq_pow (R : Type*) [Semiring R] (n : ℕ) [NeZero n] :
    (leftShift R n)ᵀ = leftShift R n ^ (n - 1) := by
  rw [leftShift_pow]
  ext i j
  rw [transpose_apply, leftShift_apply, rowCirculant_apply, Pi.single_apply]
  have hcast : Fin.ofNat n (n - 1) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    ext
    have hpos : 0 < n := NeZero.pos n
    simp [Fin.ofNat_eq_cast, Fin.val_add, Nat.sub_add_cancel hpos]
  rw [hcast]
  have hiff : i = j + 1 ↔ j - i = -1 := by
    rw [sub_eq_iff_eq_add, neg_add_eq_sub, eq_sub_iff_add_eq, eq_comm]
  simp [hiff]

/-- Multiplying a vector on the left by `(leftShift R n)ᵀ` shifts coordinates cyclically by `-1`. -/
theorem leftShift_transpose_mulVec {R : Type*} [Semiring R] {n : ℕ} [NeZero n] (x : Fin n → R) :
    (leftShift R n)ᵀ *ᵥ x = fun i ↦ x (i - 1) := by
  ext i
  rw [mulVec, dotProduct, Fintype.sum_eq_single (i - 1)]
  · simp [transpose_apply, leftShift_apply]
  · intro j hj
    have hne : i ≠ j + 1 := fun h ↦ hj (by rw [h, add_sub_cancel_right])
    simp [transpose_apply, leftShift_apply, hne]

end LeftShift

/-! ### 2. Transpose invariance of integral cokernels and critical groups -/

section TransposeInvariance

private lemma nonempty_intCokerTransposeEquiv {ι : Type*} [Fintype ι] (M : Matrix ι ι ℤ) :
    Nonempty (Mᵀ.intCokernel ≃ₗ[ℤ] M.intCokernel) := by
  let k := Fintype.card ι
  let e : Fin k ≃ ι := (Fintype.equivFin ι).symm
  let A : Matrix (Fin k) (Fin k) ℤ := M.submatrix e e
  obtain ⟨r, -, -, U, V, d, -, -, hsnf⟩ := exists_rect_smith_normal_form A
  have hU : IsUnit (U : Matrix (Fin k) (Fin k) ℤ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp U.isUnit
  have hV : IsUnit (V : Matrix (Fin k) (Fin k) ℤ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp V.isUnit
  have hUT : IsUnit (U : Matrix (Fin k) (Fin k) ℤ)ᵀ.det := by
    rw [det_transpose]
    exact hU
  have hVT : IsUnit (V : Matrix (Fin k) (Fin k) ℤ)ᵀ.det := by
    rw [det_transpose]
    exact hV
  have hsnfT : (V : Matrix (Fin k) (Fin k) ℤ)ᵀ * Aᵀ * (U : Matrix (Fin k) (Fin k) ℤ)ᵀ =
      rectDiagonal k k d := by
    calc (V : Matrix (Fin k) (Fin k) ℤ)ᵀ * Aᵀ * (U : Matrix (Fin k) (Fin k) ℤ)ᵀ
        = ((U : Matrix (Fin k) (Fin k) ℤ) * A * (V : Matrix (Fin k) (Fin k) ℤ))ᵀ := by
          simp only [transpose_mul, Matrix.mul_assoc]
      _ = (rectDiagonal k k d)ᵀ := by rw [hsnf]
      _ = rectDiagonal k k d := rectDiagonal_transpose k k d
  have hAT : Aᵀ = Mᵀ.submatrix e e := (transpose_submatrix M e e).symm
  exact ⟨(((intCokerSubmatrixEquiv Mᵀ e).symm.trans (intCokerEquivOfEq hAT.symm)).trans
    (intCokerEquivOfIsUnitDet hVT hUT hsnfT)).trans
    ((intCokerEquivOfIsUnitDet hU hV hsnf).symm.trans (intCokerSubmatrixEquiv M e))⟩

/-- Transpose invariance for integral cokernels: `Mᵀ.intCokernel ≃ₗ[ℤ] M.intCokernel` for any
square integer matrix `M`. -/
noncomputable def intCokerTransposeEquiv {ι : Type*} [Fintype ι] (M : Matrix ι ι ℤ) :
    Mᵀ.intCokernel ≃ₗ[ℤ] M.intCokernel :=
  Classical.choice (by exact nonempty_intCokerTransposeEquiv M)

/-- Transpose invariance for critical groups: `Mᵀ.intCriticalGroup ≃ₗ[ℤ] M.intCriticalGroup` for
any square integer matrix `M`. -/
noncomputable def intCriticalGroupTransposeEquiv {ι : Type*} [Fintype ι] (M : Matrix ι ι ℤ) :
    Mᵀ.intCriticalGroup ≃ₗ[ℤ] M.intCriticalGroup :=
  (intCokerTransposeEquiv M).mapTorsion

end TransposeInvariance

/-! ### 3. Minor-gcd Smith normal form helpers -/

section MinorGcdAt

/-- The greatest common divisor of the absolute values of all `m × m` minors of a square integer
matrix `M : Matrix (Fin k) (Fin k) ℤ`. -/
def minorGcdAt {k : ℕ} (M : Matrix (Fin k) (Fin k) ℤ) (m : ℕ) : ℕ :=
  Finset.univ.gcd fun p : (Fin m → Fin k) × (Fin m → Fin k) ↦ (M.submatrix p.1 p.2).det.natAbs

/-- Definitional equation for `Matrix.minorGcdAt`. -/
theorem minorGcdAt_def {k : ℕ} (M : Matrix (Fin k) (Fin k) ℤ) (m : ℕ) :
    M.minorGcdAt m =
      Finset.univ.gcd fun p : (Fin m → Fin k) × (Fin m → Fin k) ↦
        (M.submatrix p.1 p.2).det.natAbs :=
  rfl

@[simp, grind =]
theorem dvd_minorGcdAt_iff {k : ℕ} (M : Matrix (Fin k) (Fin k) ℤ) (m d : ℕ) :
    d ∣ M.minorGcdAt m ↔ ∀ f g : Fin m → Fin k, d ∣ (M.submatrix f g).det.natAbs := by
  rw [minorGcdAt_def, Finset.dvd_gcd_iff]
  exact ⟨fun h f g ↦ h (f, g) (Finset.mem_univ _), fun h ⟨f, g⟩ _ ↦ h f g⟩

/-- `M.minorGcdAt m` divides the absolute value of every `m × m` minor `(M.submatrix f g).det`. -/
theorem minorGcdAt_dvd_det_submatrix {k : ℕ} (M : Matrix (Fin k) (Fin k) ℤ) {m : ℕ}
    (f g : Fin m → Fin k) :
    M.minorGcdAt m ∣ (M.submatrix f g).det.natAbs :=
  (dvd_minorGcdAt_iff M m (M.minorGcdAt m)).mp dvd_rfl f g

/-- The `0 × 0` minor gcd of any square integer matrix is `1`. -/
@[simp]
theorem minorGcdAt_zero {k : ℕ} (M : Matrix (Fin k) (Fin k) ℤ) : M.minorGcdAt 0 = 1 := by
  apply Nat.dvd_antisymm
  · simpa [det_isEmpty] using minorGcdAt_dvd_det_submatrix M Fin.elim0 Fin.elim0
  · exact one_dvd _

/-- The full-size `k × k` minor gcd of `M : Matrix (Fin k) (Fin k) ℤ` equals `M.det.natAbs`. -/
@[simp]
theorem minorGcdAt_self {k : ℕ} (M : Matrix (Fin k) (Fin k) ℤ) :
    M.minorGcdAt k = M.det.natAbs := by
  apply Nat.dvd_antisymm
  · simpa using minorGcdAt_dvd_det_submatrix M id id
  · rw [dvd_minorGcdAt_iff]
    intro f g
    by_cases hf : Function.Injective f
    · by_cases hg : Function.Injective g
      · let σf : Equiv.Perm (Fin k) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
        let σg : Equiv.Perm (Fin k) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg)
        have hsub : M.submatrix f g = (M.submatrix σf id).submatrix id σg := by
          ext i j
          rfl
        have hdet : (M.submatrix f g).det =
            ((Equiv.Perm.sign σg : ℤˣ) : ℤ) * (((Equiv.Perm.sign σf : ℤˣ) : ℤ) * M.det) := by
          rw [hsub, ← det_transpose, transpose_submatrix, det_permute, det_transpose, det_permute]
          rfl
        rw [hdet, Int.natAbs_mul, Int.natAbs_mul]
        exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
      · obtain ⟨j₁, j₂, hgeq, hne⟩ := Function.not_injective_iff.mp hg
        have hcol : ∀ i : Fin k, (M.submatrix f g) i j₁ = (M.submatrix f g) i j₂ := fun i ↦ by
          simp [hgeq]
        rw [det_zero_of_column_eq hne hcol, Int.natAbs_zero]
        exact dvd_zero _
    · obtain ⟨i₁, i₂, hfeq, hne⟩ := Function.not_injective_iff.mp hf
      have hrow : (M.submatrix f g) i₁ = (M.submatrix f g) i₂ := by
        ext j
        simp [hfeq]
      rw [det_zero_of_row_eq hne hrow, Int.natAbs_zero]
      exact dvd_zero _

/-- Transposition preserves `Matrix.minorGcdAt`. -/
@[simp]
theorem minorGcdAt_transpose {k : ℕ} (M : Matrix (Fin k) (Fin k) ℤ) (m : ℕ) :
    Mᵀ.minorGcdAt m = M.minorGcdAt m := by
  apply Nat.dvd_antisymm
  · rw [dvd_minorGcdAt_iff]
    intro f g
    have hdet : (M.submatrix f g).det = (Mᵀ.submatrix g f).det := by
      rw [← det_transpose, transpose_submatrix]
    rw [hdet]
    exact Mᵀ.minorGcdAt_dvd_det_submatrix g f
  · rw [dvd_minorGcdAt_iff]
    intro f g
    have hdet : (Mᵀ.submatrix f g).det = (M.submatrix g f).det := by
      rw [← det_transpose, transpose_submatrix, transpose_transpose]
    rw [hdet]
    exact M.minorGcdAt_dvd_det_submatrix g f

private lemma minorGcdAt_dvd_mul_mul {k : ℕ} (U M V : Matrix (Fin k) (Fin k) ℤ) (m : ℕ) :
    M.minorGcdAt m ∣ (U * M * V).minorGcdAt m := by
  rw [dvd_minorGcdAt_iff]
  intro f g
  rw [← Int.natCast_dvd]
  exact dvd_det_submatrix_mul_mul
    (fun f' g' ↦ Int.natCast_dvd.mpr (M.minorGcdAt_dvd_det_submatrix f' g')) U V f g

/-- Two-sided unimodular multiplication preserves `Matrix.minorGcdAt`. -/
theorem minorGcdAt_mul_of_isUnit_det {k : ℕ} {U M V : Matrix (Fin k) (Fin k) ℤ}
    (hU : IsUnit U.det) (hV : IsUnit V.det) (m : ℕ) :
    (U * M * V).minorGcdAt m = M.minorGcdAt m := by
  apply Nat.dvd_antisymm
  · have h := minorGcdAt_dvd_mul_mul U⁻¹ (U * M * V) V⁻¹ m
    have hM : U⁻¹ * (U * M * V) * V⁻¹ = M := by
      calc U⁻¹ * (U * M * V) * V⁻¹
          = (U⁻¹ * U) * M * (V * V⁻¹) := by simp [Matrix.mul_assoc]
        _ = M := by rw [nonsing_inv_mul U hU, mul_nonsing_inv V hV, Matrix.one_mul, Matrix.mul_one]
    rwa [hM] at h
  · exact minorGcdAt_dvd_mul_mul U M V m

private lemma rectDiagonal_eq_diagonal_pad {k r : ℕ} (d : Fin r → ℤ) :
    rectDiagonal k k d = diagonal (fun i : Fin k ↦ if h : i.1 < r then d ⟨i.1, h⟩ else 0) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    by_cases hi : (i : ℕ) < r
    · rw [rectDiagonal_apply_same k k d i i rfl hi, diagonal_apply_eq, dite_eq_left hi]
    · rw [rectDiagonal_apply_of_ge k k d (Nat.le_of_not_lt hi), diagonal_apply_eq,
        dite_eq_right hi]
  · rw [rectDiagonal_apply_ne k k d (Fin.val_ne_of_ne hij), diagonal_apply_ne _ hij]

private lemma isUnit_det_gl_int {k : ℕ} (U : GL (Fin k) ℤ) :
    IsUnit (U : Matrix (Fin k) (Fin k) ℤ).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp U.isUnit

/-- When `M : Matrix (Fin k) (Fin k) ℤ` has rectangular Smith normal form `U * M * V =
rectDiagonal k k d` of rank `r ≤ k` and `m ≤ r`, `M.minorGcdAt m` equals the product of the
first `m` invariant factors `∏ j : Fin m, (d (Fin.castLE hm j)).natAbs`. -/
theorem minorGcdAt_eq_prod_of_snf {k r m : ℕ} (hr : r ≤ k) (hm : m ≤ r)
    {M : Matrix (Fin k) (Fin k) ℤ} {U V : GL (Fin k) ℤ} {d : Fin r → ℤ}
    (hd_dvd : ∀ i j : Fin r, i ≤ j → d i ∣ d j)
    (hsnf : (U : Matrix (Fin k) (Fin k) ℤ) * M * (V : Matrix (Fin k) (Fin k) ℤ) =
      rectDiagonal k k d) :
    M.minorGcdAt m = ∏ j : Fin m, (d (Fin.castLE hm j)).natAbs := by
  let s : Fin k → ℤ := fun i ↦ if h : i.1 < r then d ⟨i.1, h⟩ else 0
  have hsnf' : (U : Matrix (Fin k) (Fin k) ℤ) * M * (V : Matrix (Fin k) (Fin k) ℤ) =
      diagonal s :=
    hsnf.trans (rectDiagonal_eq_diagonal_pad d)
  have hmn : m ≤ k := le_trans hm hr
  have hs : ∀ ⦃i j : Fin k⦄, i ≤ j → s i ∣ s j := fun i j hij ↦ by
    by_cases hj : j.1 < r
    · have hi : i.1 < r := lt_of_le_of_lt hij hj
      simp only [s, hi, hj, ↓reduceDIte]
      exact hd_dvd ⟨i.1, hi⟩ ⟨j.1, hj⟩ hij
    · simp [s, hj]
  have hpeq : (∏ j : Fin m, s (Fin.castLE hmn j)).natAbs =
      ∏ j : Fin m, (d (Fin.castLE hm j)).natAbs := by
    rw [Int.natAbs_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [s, Fin.val_castLE, dite_eq_left (lt_of_lt_of_le j.2 hm)]
    rfl
  rw [← hpeq]
  apply Nat.dvd_antisymm
  · rw [← Int.natCast_dvd, ← Int.natAbs_dvd]
    exact dvd_prod_of_mul_mul_eq_diagonal hsnf' hmn
      fun f g ↦ Int.natCast_dvd.mpr (M.minorGcdAt_dvd_det_submatrix f g)
  · rw [dvd_minorGcdAt_iff]
    intro f g
    rw [← Int.natCast_dvd, Int.natAbs_dvd]
    exact prod_dvd_det_submatrix_of_mul_mul_eq_diagonal
      (isUnit_det_gl_int U) (isUnit_det_gl_int V) hs hsnf' hmn f g

/-- When `M` has rectangular Smith normal form of rank `r < m`, all `m × m` minors vanish, so
`M.minorGcdAt m = 0`. -/
theorem minorGcdAt_eq_zero_of_lt {k r m : ℕ} (hrm : r < m)
    {M : Matrix (Fin k) (Fin k) ℤ} {U V : GL (Fin k) ℤ} {d : Fin r → ℤ}
    (hsnf : (U : Matrix (Fin k) (Fin k) ℤ) * M * (V : Matrix (Fin k) (Fin k) ℤ) =
      rectDiagonal k k d) :
    M.minorGcdAt m = 0 := by
  rw [← minorGcdAt_mul_of_isUnit_det (isUnit_det_gl_int U) (isUnit_det_gl_int V) m, hsnf,
    minorGcdAt_def, Finset.gcd_eq_zero_iff]
  rintro ⟨f, g⟩ _
  rw [Int.natAbs_eq_zero]
  by_cases hf : Function.Injective f
  · have hnot : ¬ ∀ i : Fin m, (f i : ℕ) < r := fun hall ↦ by
      let f' : Fin m → Fin r := fun i ↦ ⟨(f i : ℕ), hall i⟩
      have hf' : Function.Injective f' := fun i j h ↦
        hf (Fin.ext (by simpa [f', Fin.ext_iff] using h))
      have hle := Fintype.card_le_of_injective f' hf'
      simp only [Fintype.card_fin] at hle
      omega
    push Not at hnot
    obtain ⟨i₀, hi₀⟩ := hnot
    exact det_eq_zero_of_row_eq_zero i₀ fun j ↦ by
      simp only [submatrix_apply]
      exact rectDiagonal_apply_of_ge k k d hi₀
  · obtain ⟨i₁, i₂, hfeq, hne⟩ := Function.not_injective_iff.mp hf
    refine det_zero_of_row_eq hne ?_
    ext j
    simp [hfeq]

private def piEquivOfEquivAdd {α β : Type*} (φ : β → Type*) [∀ b, AddCommMonoid (φ b)]
    (e : α ≃ β) : (∀ b, φ b) ≃+ (∀ a, φ (e a)) where
  toFun f a := f (e a)
  invFun g b := (e.apply_symm_apply b) ▸ g (e.symm b)
  map_add' _ _ := rfl
  left_inv f := funext fun b ↦ by
    dsimp only
    have h : e (e.symm b) = b := e.apply_symm_apply b
    have hgen : ∀ (b' : β) (hb : b' = b), hb ▸ f b' = f b := fun b' hb ↦ by
      subst hb
      rfl
    exact hgen (e (e.symm b)) h
  right_inv g := funext fun a ↦ by
    dsimp only
    have hgen : ∀ (a' : α) (ha : e a' = e a) (h : a' = a),
        ha ▸ g a' = g a := by
      rintro a' _ rfl
      rfl
    exact hgen (e.symm (e a)) (e.apply_symm_apply (e a)) (e.symm_apply_apply a)

private noncomputable def intCokerRectDiagonalEquiv {k r : ℕ} (hr : r ≤ k) (d : Fin r → ℤ) :
    (rectDiagonal k k d).intCokernel ≃+
      (Fin (k - r) → ℤ) × (∀ i : Fin r, ZMod (d i).natAbs) := by
  let s : Fin k → ℤ := fun i ↦ if h : i.1 < r then d ⟨i.1, h⟩ else 0
  have hs_eq : rectDiagonal k k d = diagonal s := rectDiagonal_eq_diagonal_pad d
  let eSplit : Fin k ≃ Fin (k - r) ⊕ Fin r :=
    { toFun := fun i ↦ if h : (i : ℕ) < r then Sum.inr ⟨i, h⟩ else Sum.inl ⟨i - r, by omega⟩
      invFun := Sum.elim (fun j ↦ ⟨r + j.1, by omega⟩) (Fin.castLE hr)
      left_inv := fun i ↦ by
        by_cases h : (i : ℕ) < r
        · simp [h]
        · simp only [h, ↓reduceDIte, Sum.elim_inl]
          ext
          dsimp
          omega
      right_inv := fun x ↦ by
        cases x with
        | inl j =>
          simp only [Sum.elim_inl, show ¬ (r + j.1 < r) by omega, ↓reduceDIte]
          congr 1
          ext
          dsimp
          omega
        | inr i =>
          simp [i.2] }
  let e1 := (intCokerEquivOfEq hs_eq).toAddEquiv.trans (intCokerDiagonalEquiv s).toAddEquiv
  let e2 := piEquivOfEquivAdd (fun i : Fin k ↦ ℤ ⧸ Ideal.span ({s i} : Set ℤ)) eSplit.symm
  let eSum : (∀ x : Fin (k - r) ⊕ Fin r, ℤ ⧸ Ideal.span ({s (eSplit.symm x)} : Set ℤ)) ≃+
      (∀ j : Fin (k - r), ℤ ⧸ Ideal.span ({s (eSplit.symm (Sum.inl j))} : Set ℤ)) ×
      (∀ i : Fin r, ℤ ⧸ Ideal.span ({s (eSplit.symm (Sum.inr i))} : Set ℤ)) :=
    { toFun := fun f ↦ (fun j ↦ f (Sum.inl j), fun i ↦ f (Sum.inr i))
      invFun := fun p x ↦ Sum.casesOn x p.1 p.2
      map_add' := fun _ _ ↦ rfl
      left_inv := fun f ↦ funext fun x ↦ Sum.casesOn x (fun _ ↦ rfl) (fun _ ↦ rfl)
      right_inv := fun _ ↦ rfl }
  let eLeft (j : Fin (k - r)) :
      (ℤ ⧸ Ideal.span ({s (eSplit.symm (Sum.inl j))} : Set ℤ)) ≃+ ℤ := by
    have hs0 : s (eSplit.symm (Sum.inl j)) = 0 := by
      simp [eSplit, s]
    have hbot : Ideal.span ({s (eSplit.symm (Sum.inl j))} : Set ℤ) = ⊥ := by
      rw [hs0, Ideal.span_singleton_eq_bot]
    exact ((Submodule.quotEquivOfEq _ _ hbot).trans (Submodule.quotEquivOfEqBot ⊥ rfl)).toAddEquiv
  let eRight (i : Fin r) :
      (ℤ ⧸ Ideal.span ({s (eSplit.symm (Sum.inr i))} : Set ℤ)) ≃+ ZMod (d i).natAbs := by
    have hsi : s (eSplit.symm (Sum.inr i)) = d i := by
      simp [eSplit, s, i.2]
    exact ((Submodule.quotEquivOfEq _ _ (by rw [hsi])).toAddEquiv).trans
      (Int.quotientSpanEquivZMod (d i)).toAddEquiv
  exact ((e1.trans e2).trans eSum).trans
    (AddEquiv.prodCongr (AddEquiv.piCongrRight eLeft) (AddEquiv.piCongrRight eRight))

private def zmodAddEquivOfEq {a b : ℤ} (h : a = b) : ZMod a.natAbs ≃+ ZMod b.natAbs :=
  AddEquiv.cast (congrArg Int.natAbs h)

/-- Full Smith normal form invariant-factor characterization of `M : Matrix (Fin k) (Fin k) ℤ` in
terms of `Matrix.minorGcdAt`: there exist `r ≤ k` and positive invariant factors `d : Fin r → ℤ`
(`i ≤ j → d i ∣ d j`) giving both `intCokernel` and `intCriticalGroup` decompositions, with
`∏ j < m, (d j).natAbs = M.minorGcdAt m` for `m ≤ r` and `M.minorGcdAt m = 0` for `r < m`. -/
theorem exists_snf_invariantFactors_of_minorGcdAt {k : ℕ} (M : Matrix (Fin k) (Fin k) ℤ) :
    ∃ (r : ℕ) (_ : r ≤ k) (d : Fin r → ℤ),
      (∀ i, 0 < d i) ∧
      (∀ i j : Fin r, i ≤ j → d i ∣ d j) ∧
      Nonempty (M.intCokernel ≃+ (Fin (k - r) → ℤ) × (∀ i : Fin r, ZMod (d i).natAbs)) ∧
      Nonempty (M.intCriticalGroup ≃+ ∀ i : Fin r, ZMod (d i).natAbs) ∧
      (∀ (m : ℕ) (hm : m ≤ r), ∏ j : Fin m, (d (Fin.castLE hm j)).natAbs = M.minorGcdAt m) ∧
      (∀ m : ℕ, r < m → M.minorGcdAt m = 0) := by
  obtain ⟨r, hr, -, U, V, d, hd_pos, hd_dvd, hsnf⟩ := exists_rect_smith_normal_form M
  let eCoker : M.intCokernel ≃+ (Fin (k - r) → ℤ) × (∀ i : Fin r, ZMod (d i).natAbs) :=
    (intCokerEquivOfIsUnitDet (isUnit_det_gl_int U) (isUnit_det_gl_int V) hsnf).toAddEquiv.trans
      (intCokerRectDiagonalEquiv hr d)
  let s : Fin k → ℤ := fun i ↦ if h : i.1 < r then d ⟨i.1, h⟩ else 0
  have hsnf' : (U : Matrix (Fin k) (Fin k) ℤ) * M * (V : Matrix (Fin k) (Fin k) ℤ) =
      diagonal s :=
    hsnf.trans (rectDiagonal_eq_diagonal_pad d)
  let eSub : {i : Fin k // s i ≠ 0} ≃ Fin r :=
    { toFun := fun i ↦ ⟨i.1.1, by
        by_contra h
        exact i.2 (by simp [s, h])⟩
      invFun := fun i ↦ ⟨Fin.castLE hr i, by
        simp [s, i.2, (hd_pos i).ne']⟩
      left_inv := fun i ↦ Subtype.ext (Fin.ext rfl)
      right_inv := fun i ↦ Fin.ext rfl }
  have hsi : ∀ i : Fin r, s (eSub.symm i).1 = d i := fun i ↦ by
    simp [eSub, s, i.2]
  let e1 := (intCriticalGroupEquivOfIsUnitDet (isUnit_det_gl_int U) (isUnit_det_gl_int V)
    hsnf').toAddEquiv.trans (intCriticalGroupDiagonalAddEquivZMod s)
  let ePi1 := piEquivOfEquivAdd (fun i : {i : Fin k // s i ≠ 0} ↦ ZMod (s i.1).natAbs) eSub.symm
  let ePi2 : (∀ i : Fin r, ZMod (s (eSub.symm i).1).natAbs) ≃+
      (∀ i : Fin r, ZMod (d i).natAbs) :=
    AddEquiv.piCongrRight fun i ↦ zmodAddEquivOfEq (hsi i)
  refine ⟨r, hr, d, hd_pos, hd_dvd, ⟨eCoker⟩, ⟨(e1.trans ePi1).trans ePi2⟩, ?_, ?_⟩
  · intro m hm
    exact (minorGcdAt_eq_prod_of_snf hr hm hd_dvd hsnf).symm
  · intro m hm
    exact minorGcdAt_eq_zero_of_lt hm hsnf

/-- For any `M : Matrix (Fin 2) (Fin 2) ℤ`, `(M.minorGcdAt 1) ^ 2 ∣ M.det.natAbs`. -/
theorem fin_two_minorGcdAt_sq_dvd_det (M : Matrix (Fin 2) (Fin 2) ℤ) :
    (M.minorGcdAt 1) ^ 2 ∣ M.det.natAbs := by
  obtain ⟨r, hr, d, hd_pos, hd_dvd, _, _, hprod, hzero⟩ :=
    exists_snf_invariantFactors_of_minorGcdAt M
  by_cases h2 : 2 ≤ r
  · have h1 : (d (Fin.castLE h2 0)).natAbs = M.minorGcdAt 1 := by
      have hp := hprod 1 (by omega)
      rw [Fin.prod_univ_one] at hp
      exact hp
    have h2' : (d (Fin.castLE h2 0)).natAbs * (d (Fin.castLE h2 1)).natAbs = M.det.natAbs := by
      have hp := hprod 2 h2
      rw [Fin.prod_univ_two, minorGcdAt_self] at hp
      exact hp
    rw [← h1, ← h2', sq]
    exact mul_dvd_mul_left _ (Int.natAbs_dvd_natAbs.mpr (hd_dvd (Fin.castLE h2 0) (Fin.castLE h2 1)
      (by simp [Fin.le_def])))
  · have hlt : r < 2 := Nat.lt_of_not_le h2
    have hdet : M.det.natAbs = 0 := by
      rw [← minorGcdAt_self M]
      exact hzero 2 hlt
    rw [hdet]
    exact dvd_zero _

/-- For any nonsingular `2 × 2` integer matrix `M` (`M.det ≠ 0`), its integral cokernel is
additively isomorphic to `ZMod (M.minorGcdAt 1) × ZMod (M.det.natAbs / M.minorGcdAt 1)`. -/
theorem nonempty_intCoker_fin_two_addEquiv_zmod_prod_of_det_ne_zero
    {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : M.det ≠ 0) :
    Nonempty (M.intCokernel ≃+
      ZMod (M.minorGcdAt 1) × ZMod (M.det.natAbs / M.minorGcdAt 1)) := by
  obtain ⟨r, hr, d, hd_pos, hd_dvd, ⟨eCoker⟩, _, hprod, hzero⟩ :=
    exists_snf_invariantFactors_of_minorGcdAt M
  have hr2 : r = 2 := by
    by_contra hne
    have hlt : r < 2 := lt_of_le_of_ne hr hne
    have h0 := hzero 2 hlt
    rw [minorGcdAt_self, Int.natAbs_eq_zero] at h0
    exact hM h0
  subst hr2
  have h1 : (d 0).natAbs = M.minorGcdAt 1 := by
    simpa [Fin.prod_univ_one] using hprod 1 (by omega)
  have h2 : (d 0).natAbs * (d 1).natAbs = M.det.natAbs := by
    have hp := hprod 2 (le_refl 2)
    rw [Fin.prod_univ_two, minorGcdAt_self] at hp
    exact hp
  have hd0_pos : 0 < (d 0).natAbs := Int.natAbs_pos.mpr (hd_pos 0).ne'
  have hd1 : (d 1).natAbs = M.det.natAbs / M.minorGcdAt 1 := by
    rw [← h1, ← h2, Nat.mul_div_cancel_left _ hd0_pos]
  let eFin0 : (Fin (2 - 2) → ℤ) × (∀ i : Fin 2, ZMod (d i).natAbs) ≃+
      ZMod (d 0).natAbs × ZMod (d 1).natAbs :=
    { toFun := fun p ↦ (p.2 0, p.2 1)
      invFun := fun q ↦ (Fin.elim0, fun i ↦ match i with
        | ⟨0, _⟩ => q.1
        | ⟨1, _⟩ => q.2)
      map_add' := fun _ _ ↦ rfl
      left_inv := fun p ↦ Prod.ext (funext fun i ↦ Fin.elim0 i)
        (funext fun i ↦ match i with
          | ⟨0, _⟩ => rfl
          | ⟨1, _⟩ => rfl)
      right_inv := fun _ ↦ rfl }
  let eCast := (zmodAddEquivOfEq (congrArg Int.ofNat h1)).prodCongr
    (zmodAddEquivOfEq (congrArg Int.ofNat hd1))
  exact ⟨(eCoker.trans eFin0).trans eCast⟩

/-- For any nonsingular `2 × 2` integer matrix `M` (`M.det ≠ 0`), its critical group is
additively isomorphic to `ZMod (M.minorGcdAt 1) × ZMod (M.det.natAbs / M.minorGcdAt 1)`. -/
theorem nonempty_intCriticalGroup_fin_two_addEquiv_zmod_prod_of_det_ne_zero
    {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : M.det ≠ 0) :
    Nonempty (M.intCriticalGroup ≃+
      ZMod (M.minorGcdAt 1) × ZMod (M.det.natAbs / M.minorGcdAt 1)) := by
  obtain ⟨e⟩ := nonempty_intCoker_fin_two_addEquiv_zmod_prod_of_det_ne_zero hM
  exact ⟨(intCriticalGroupLinearEquivIntCokernel hM).toAddEquiv.trans e⟩

/-- For a corank-one `4 × 4` integer matrix `M` (`M.det = 0`, `M.minorGcdAt 3 ≠ 0`), there exist
positive invariant factors `d₀ ∣ d₁ ∣ d₂` with `d₀ = M.minorGcdAt 1`, `d₀ * d₁ = M.minorGcdAt 2`,
`d₀ * d₁ * d₂ = M.minorGcdAt 3`, and `M.intCokernel ≃+ ℤ × ZMod d₀ × ZMod d₁ × ZMod d₂`. -/
theorem nonempty_intCoker_fin_four_addEquiv_of_det_eq_zero {M : Matrix (Fin 4) (Fin 4) ℤ}
    (hdet : M.det = 0) (hm3 : M.minorGcdAt 3 ≠ 0) :
    ∃ d₀ d₁ d₂ : ℕ, 0 < d₀ ∧ d₀ ∣ d₁ ∧ d₁ ∣ d₂ ∧
      d₀ = M.minorGcdAt 1 ∧ d₀ * d₁ = M.minorGcdAt 2 ∧ d₀ * d₁ * d₂ = M.minorGcdAt 3 ∧
      Nonempty (M.intCokernel ≃+ ℤ × ZMod d₀ × ZMod d₁ × ZMod d₂) := by
  obtain ⟨r, hr, d, hd_pos, hd_dvd, ⟨eCoker⟩, _, hprod, hzero⟩ :=
    exists_snf_invariantFactors_of_minorGcdAt M
  have hr_le3 : r ≤ 3 := by
    by_contra hgt
    have hr4 : r = 4 := by omega
    subst hr4
    have h4 := hprod 4 (le_refl 4)
    rw [minorGcdAt_self, hdet, Int.natAbs_zero] at h4
    have hpos : 0 < ∏ j : Fin 4, (d (Fin.castLE (le_refl 4) j)).natAbs :=
      Finset.prod_pos fun j _ ↦ Int.natAbs_pos.mpr (hd_pos _).ne'
    omega
  have hr_ge3 : 3 ≤ r := by
    by_contra hlt
    exact hm3 (hzero 3 (Nat.lt_of_not_le hlt))
  have hr3 : r = 3 := le_antisymm hr_le3 hr_ge3
  subst hr3
  refine ⟨(d 0).natAbs, (d 1).natAbs, (d 2).natAbs, Int.natAbs_pos.mpr (hd_pos 0).ne',
    Int.natAbs_dvd_natAbs.mpr (hd_dvd 0 1 (by decide)),
    Int.natAbs_dvd_natAbs.mpr (hd_dvd 1 2 (by decide)), ?_, ?_, ?_, ?_⟩
  · simpa [Fin.prod_univ_one] using hprod 1 (by omega)
  · simpa [Fin.prod_univ_two] using hprod 2 (by omega)
  · simpa [Fin.prod_univ_three, mul_assoc] using hprod 3 (le_refl 3)
  · let eSplit : (Fin (4 - 3) → ℤ) × (∀ i : Fin 3, ZMod (d i).natAbs) ≃+
        ℤ × ZMod (d 0).natAbs × ZMod (d 1).natAbs × ZMod (d 2).natAbs :=
      { toFun := fun p ↦ (p.1 0, p.2 0, p.2 1, p.2 2)
        invFun := fun q ↦ (fun _ ↦ q.1, fun i ↦ match i with
          | ⟨0, _⟩ => q.2.1
          | ⟨1, _⟩ => q.2.2.1
          | ⟨2, _⟩ => q.2.2.2)
        map_add' := fun _ _ ↦ rfl
        left_inv := fun p ↦ Prod.ext
          (funext fun i ↦ match i with
            | ⟨0, _⟩ => rfl)
          (funext fun i ↦ match i with
            | ⟨0, _⟩ => rfl
            | ⟨1, _⟩ => rfl
            | ⟨2, _⟩ => rfl)
        right_inv := fun _ ↦ rfl }
    exact ⟨eCoker.trans eSplit⟩

/-- For a corank-one `4 × 4` integer matrix `M` (`M.det = 0`, `M.minorGcdAt 3 ≠ 0`), the
cardinality of its critical group equals `M.minorGcdAt 3`. -/
theorem natCard_intCriticalGroup_fin_four_of_det_eq_zero {M : Matrix (Fin 4) (Fin 4) ℤ}
    (hdet : M.det = 0) (hm3 : M.minorGcdAt 3 ≠ 0) :
    Nat.card M.intCriticalGroup = M.minorGcdAt 3 := by
  obtain ⟨r, hr, d, hd_pos, _, _, ⟨eTor⟩, hprod, hzero⟩ :=
    exists_snf_invariantFactors_of_minorGcdAt M
  have hr3 : r = 3 := by
    have hr_le3 : r ≤ 3 := by
      by_contra hgt
      have hr4 : r = 4 := by omega
      subst hr4
      have h4 := hprod 4 (le_refl 4)
      rw [minorGcdAt_self, hdet, Int.natAbs_zero] at h4
      have hpos : 0 < ∏ j : Fin 4, (d (Fin.castLE (le_refl 4) j)).natAbs :=
        Finset.prod_pos fun j _ ↦ Int.natAbs_pos.mpr (hd_pos _).ne'
      omega
    have hr_ge3 : 3 ≤ r := by
      by_contra hlt
      exact hm3 (hzero 3 (Nat.lt_of_not_le hlt))
    exact le_antisymm hr_le3 hr_ge3
  subst hr3
  have hne : ∀ i : Fin 3, NeZero (d i).natAbs := fun i ↦ ⟨Int.natAbs_ne_zero.mpr (hd_pos i).ne'⟩
  rw [Nat.card_congr eTor.toEquiv, Nat.card_pi]
  simp_rw [Nat.card_zmod]
  exact hprod 3 (le_refl 3)

end MinorGcdAt

/-! ### 4. Mednykh's cokernel-companion isomorphism -/

section MednykhIsomorphism

private lemma transpose_aeval_matrix {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι R) (p : R[X]) :
    (Polynomial.aeval A p)ᵀ = Polynomial.aeval Aᵀ p := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add, transpose_add, map_add, hf, hg]
  | monomial k a =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, transpose_smul,
      transpose_mul, transpose_pow, transpose_one]
    rw [smul_mul_assoc, one_mul, mul_smul_comm, mul_one]

private lemma modByMonic_X_pow_sub_one_eq_sum (n : ℕ) [NeZero n] (r : ℤ[X]) :
    r %ₘ (X ^ n - 1 : ℤ[X]) =
      ∑ j : Fin n, C ((r %ₘ (X ^ n - 1 : ℤ[X])).coeff j.1) * X ^ j.1 := by
  have hdegX : (X ^ n - 1 : ℤ[X]).degree = (n : ℕ) := by
    simpa [map_one] using Polynomial.degree_X_pow_sub_C (NeZero.pos n) (1 : ℤ)
  have hlt : (r %ₘ (X ^ n - 1 : ℤ[X])).degree < (n : ℕ) :=
    hdegX ▸ Polynomial.degree_modByMonic_lt r (Polynomial.monic_X_pow_sub_C 1 (NeZero.ne n))
  ext k
  rw [coeff_sum_fin_C_mul_X_pow]
  split_ifs with hk
  · rfl
  · exact coeff_eq_zero_of_degree_lt
      (lt_of_lt_of_le hlt (WithBot.coe_le_coe.mpr (Nat.not_lt.mp hk)))

private lemma aeval_leftShift_transpose_eq_poly (n : ℕ) [NeZero n] (q : ℤ[X])
    (y : Fin n → ℤ) :
    ∑ i : Fin n, C ((Polynomial.aeval (leftShift ℤ n)ᵀ q *ᵥ y) i) * X ^ i.1 =
      (q * ∑ j : Fin n, C (y j) * X ^ j.1) %ₘ (X ^ n - 1 : ℤ[X]) := by
  have hpowT : Polynomial.aeval (leftShift ℤ n)ᵀ (X ^ n - 1 : ℤ[X]) = 0 := by
    rw [map_sub, map_pow, aeval_X, map_one, ← transpose_pow, leftShift_pow_card, transpose_one,
      sub_self]
  have hqmod : Polynomial.aeval (leftShift ℤ n)ᵀ q =
      Polynomial.aeval (leftShift ℤ n)ᵀ (q %ₘ (X ^ n - 1 : ℤ[X])) :=
    (aeval_modByMonic_eq_self_of_root hpowT).symm
  let r := q %ₘ (X ^ n - 1 : ℤ[X])
  have hr : r = ∑ k : Fin n, C (r.coeff k.1) * X ^ k.1 := modByMonic_X_pow_sub_one_eq_sum n q
  have hmonic : (X ^ n - 1 : ℤ[X]).Monic := by
    rw [← show (C 1 : ℤ[X]) = 1 from map_one C]
    exact Polynomial.monic_X_pow_sub_C 1 (NeZero.ne n)
  have hmod_eq : (q * ∑ j : Fin n, C (y j) * X ^ j.1) %ₘ (X ^ n - 1 : ℤ[X]) =
      (r * ∑ j : Fin n, C (y j) * X ^ j.1) %ₘ (X ^ n - 1 : ℤ[X]) := by
    have heq : q * ∑ j : Fin n, C (y j) * X ^ j.1 =
        r * ∑ j : Fin n, C (y j) * X ^ j.1 +
          (X ^ n - 1) * ((q /ₘ (X ^ n - 1 : ℤ[X])) * ∑ j : Fin n, C (y j) * X ^ j.1) := by
      calc q * ∑ j : Fin n, C (y j) * X ^ j.1
          = (q %ₘ (X ^ n - 1) + (X ^ n - 1) * (q /ₘ (X ^ n - 1))) *
              ∑ j : Fin n, C (y j) * X ^ j.1 := by rw [modByMonic_add_div]
        _ = r * ∑ j : Fin n, C (y j) * X ^ j.1 +
              (X ^ n - 1) * ((q /ₘ (X ^ n - 1)) * ∑ j : Fin n, C (y j) * X ^ j.1) := by ring
    rw [heq, add_modByMonic, self_mul_modByMonic hmonic, add_zero]
  rw [hmod_eq]
  have hdegX : (X ^ n - 1 : ℤ[X]).degree = (n : ℕ) := by
    simpa [map_one] using Polynomial.degree_X_pow_sub_C (NeZero.pos n) (1 : ℤ)
  have hXmod : ∀ k j : Fin n,
      (X ^ (k.1 + j.1) : ℤ[X]) %ₘ (X ^ n - 1 : ℤ[X]) = X ^ (k + j).1 := by
    intro k j
    rcases lt_or_ge (k.1 + j.1) n with hlt | hge
    · have hval : (k + j).1 = k.1 + j.1 := by simp [Fin.val_add, Nat.mod_eq_of_lt hlt]
      rw [hval]
      apply (modByMonic_eq_self_iff hmonic).mpr
      rw [hdegX, degree_X_pow]
      exact WithBot.coe_lt_coe.mpr hlt
    · have hlt2 : k.1 + j.1 - n < n := by omega
      have hval : (k + j).1 = k.1 + j.1 - n := by
        rw [Fin.val_add]
        have hsum : (k.1 + j.1) % n = k.1 + j.1 - n := by
          rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2]
        exact hsum
      rw [hval]
      have heq : (X ^ (k.1 + j.1) : ℤ[X]) =
          X ^ (k.1 + j.1 - n) + (X ^ n - 1) * X ^ (k.1 + j.1 - n) := by
        have hmul : (X ^ n - 1 : ℤ[X]) * X ^ (k.1 + j.1 - n) =
            X ^ (k.1 + j.1) - X ^ (k.1 + j.1 - n) := by
          rw [sub_mul, one_mul, ← pow_add, show n + (k.1 + j.1 - n) = k.1 + j.1 by omega]
        rw [hmul, add_sub_cancel]
      rw [heq, add_modByMonic, self_mul_modByMonic hmonic, add_zero]
      apply (modByMonic_eq_self_iff hmonic).mpr
      rw [hdegX, degree_X_pow]
      exact WithBot.coe_lt_coe.mpr hlt2
  have hrhs : (r * ∑ j : Fin n, C (y j) * X ^ j.1) %ₘ (X ^ n - 1 : ℤ[X]) =
      ∑ k : Fin n, ∑ j : Fin n, C (r.coeff k.1 * y j) * X ^ (k + j).1 := by
    conv_lhs => rw [hr, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    change (Polynomial.modByMonicHom (X ^ n - 1 : ℤ[X]))
      (∑ x : Fin n, ∑ x_1 : Fin n, C (r.coeff x.1) * X ^ x.1 * (C (y x_1) * X ^ x_1.1)) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hmul : (C (r.coeff k.1) * X ^ k.1) * (C (y j) * X ^ j.1) =
        (r.coeff k.1 * y j) • X ^ (k.1 + j.1) := by
      rw [smul_eq_C_mul, C_mul, pow_add]
      ring
    change (C (r.coeff k.1) * X ^ k.1 * (C (y j) * X ^ j.1)) %ₘ (X ^ n - 1 : ℤ[X]) = _
    rw [hmul, smul_modByMonic, hXmod k j, smul_eq_C_mul]
  rw [hrhs]
  have hlhs : Polynomial.aeval (leftShift ℤ n)ᵀ r *ᵥ y =
      fun i ↦ ∑ k : Fin n, r.coeff k.1 * y (i - k) := by
    ext i
    conv_lhs => rw [hr]
    rw [map_sum, sum_mulVec]
    simp only [Finset.sum_apply, map_mul, aeval_C, map_pow, aeval_X,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_mulVec]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul, ← transpose_pow]
    have hrow : ((leftShift ℤ n ^ k.1)ᵀ *ᵥ y) i = y (i - k) := by
      rw [leftShift_pow, transpose_rowCirculant, mulVec, dotProduct, Fintype.sum_eq_single (i - k)]
      · rw [circulant_apply, Pi.single_apply, ite_eq_left (by
          rw [show Fin.ofNat n k.1 = k from Fin.ext (Nat.mod_eq_of_lt k.2), sub_sub_cancel]),
          one_mul]
      · intro t ht
        rw [circulant_apply, Pi.single_apply, ite_eq_right (fun h ↦ ht (by
          rw [show Fin.ofNat n k.1 = k from Fin.ext (Nat.mod_eq_of_lt k.2)] at h
          rw [← h, sub_sub_cancel]))]
        simp
    rw [hrow]
  rw [hqmod, hlhs]
  simp_rw [map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  refine Fintype.sum_equiv (Equiv.subRight k) _ _ fun i ↦ ?_
  simp only [Equiv.subRight_apply, add_sub_cancel]

private lemma range_aeval_leftShift_transpose_iff {n : ℕ} [NeZero n] (p : ℤ[X])
    (x : Fin n → ℤ) :
    x ∈ LinearMap.range (Polynomial.aeval (leftShift ℤ n)ᵀ p).mulVecLin ↔
      Ideal.Quotient.mk (Ideal.span {p, X ^ n - 1} : Ideal ℤ[X])
        (∑ i : Fin n, C (x i) * X ^ i.1) = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_pair]
  have hmonic : (X ^ n - 1 : ℤ[X]).Monic := by
    rw [← show (C 1 : ℤ[X]) = 1 from map_one C]
    exact Polynomial.monic_X_pow_sub_C 1 (NeZero.ne n)
  have hdegX : (X ^ n - 1 : ℤ[X]).degree = (n : ℕ) := by
    simpa [map_one] using Polynomial.degree_X_pow_sub_C (NeZero.pos n) (1 : ℤ)
  have hdeg_lt : ∀ z : Fin n → ℤ,
      (∑ i : Fin n, C (z i) * X ^ i.1).degree < (X ^ n - 1 : ℤ[X]).degree := fun z ↦ by
    rw [hdegX]
    exact (degree_sum_le _ _).trans_lt <| (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).2
      fun j _ ↦ (degree_C_mul_X_pow_le j.1 (z j)).trans_lt (WithBot.coe_lt_coe.mpr j.2)
  constructor
  · rintro ⟨y, hy⟩
    have hpoly := congrArg (fun z : Fin n → ℤ ↦ ∑ i : Fin n, C (z i) * X ^ i.1) hy
    change ∑ i : Fin n, C ((Polynomial.aeval (leftShift ℤ n)ᵀ p *ᵥ y) i) * X ^ i.1 =
      ∑ i : Fin n, C (x i) * X ^ i.1 at hpoly
    rw [aeval_leftShift_transpose_eq_poly n p y, modByMonic_eq_sub_mul_div] at hpoly
    let qy : ℤ[X] := ∑ j : Fin n, C (y j) * X ^ j.1
    refine ⟨qy, -((p * qy) /ₘ (X ^ n - 1 : ℤ[X])), ?_⟩
    rw [← hpoly]
    ring
  · rintro ⟨a, b, hab⟩
    let r : ℤ[X] := a %ₘ (X ^ n - 1 : ℤ[X])
    refine ⟨fun j ↦ r.coeff j.1, ?_⟩
    have hr_sum : ∑ j : Fin n, C (r.coeff j.1) * X ^ j.1 = r :=
      (modByMonic_X_pow_sub_one_eq_sum n a).symm
    have hmod_x : (∑ i : Fin n, C (x i) * X ^ i.1) %ₘ (X ^ n - 1 : ℤ[X]) =
        ∑ i : Fin n, C (x i) * X ^ i.1 :=
      (modByMonic_eq_self_iff hmonic).mpr (hdeg_lt x)
    have hmod_rhs : (p * r) %ₘ (X ^ n - 1 : ℤ[X]) = ∑ i : Fin n, C (x i) * X ^ i.1 := by
      have ha_div := modByMonic_add_div a (X ^ n - 1 : ℤ[X])
      have heq : a * p + b * (X ^ n - 1) =
          p * r + (X ^ n - 1) * (p * (a /ₘ (X ^ n - 1)) + b) := by
        calc a * p + b * (X ^ n - 1)
            = (r + (X ^ n - 1) * (a /ₘ (X ^ n - 1))) * p + b * (X ^ n - 1) := by
              rw [ha_div]
          _ = p * r + (X ^ n - 1) * (p * (a /ₘ (X ^ n - 1)) + b) := by ring
      rw [← hab, heq, add_modByMonic, self_mul_modByMonic hmonic, add_zero] at hmod_x
      exact hmod_x.trans (heq.symm.trans hab)
    have hpoly_eq : ∑ i : Fin n, C ((Polynomial.aeval (leftShift ℤ n)ᵀ p *ᵥ
        fun j ↦ r.coeff j.1) i) * X ^ i.1 = ∑ i : Fin n, C (x i) * X ^ i.1 := by
      rw [aeval_leftShift_transpose_eq_poly n p _, hr_sum, hmod_rhs]
    ext i
    have hcoeff := congrArg (fun f : ℤ[X] ↦ f.coeff i.1) hpoly_eq
    change (∑ k : Fin n, C (((Polynomial.aeval (leftShift ℤ n)ᵀ) p *ᵥ
        fun j ↦ r.coeff j.1) k) * X ^ k.1).coeff i.1 =
      (∑ k : Fin n, C (x k) * X ^ k.1).coeff i.1 at hcoeff
    rw [coeff_sum_fin_C_mul_X_pow, dite_eq_left i.2,
      coeff_sum_fin_C_mul_X_pow, dite_eq_left i.2] at hcoeff
    exact hcoeff

private lemma aeval_companion_pow_sub_one_eq (m n : ℕ) (p : ℤ[X]) (q : ℤ[X]) :
    (Polynomial.aeval (companion (m + 1) p) ((X ^ n - 1) * q)) *ᵥ Pi.single 0 1 =
      (companion (m + 1) p ^ n - 1) *ᵥ
        ((Polynomial.aeval (companion (m + 1) p) q) *ᵥ Pi.single 0 1) := by
  rw [map_mul, map_sub, map_pow, aeval_X, map_one, mulVec_mulVec]

private lemma range_companion_pow_sub_one_iff {m : ℕ} {p : ℤ[X]} (hp : p.Monic)
    (hdeg : p.degree = (m + 1 : ℕ)) (n : ℕ) (q : ℤ[X]) :
    (fun i : Fin (m + 1) ↦ (q %ₘ p).coeff i.1) ∈
        LinearMap.range (companion (m + 1) p ^ n - 1).mulVecLin ↔
      q ∈ (Ideal.span {p, X ^ n - 1} : Ideal ℤ[X]) := by
  have hp_eval : Polynomial.aeval (companion (m + 1) p) p = 0 :=
    (aeval_companion_eq_zero_iff_dvd hp hdeg p).mpr dvd_rfl
  have hmod_vec : (fun i : Fin (m + 1) ↦ (q %ₘ p).coeff i.1) =
      (Polynomial.aeval (companion (m + 1) p) q) *ᵥ Pi.single 0 1 := by
    have hmod_eval : Polynomial.aeval (companion (m + 1) p) (q %ₘ p) =
        Polynomial.aeval (companion (m + 1) p) q :=
      aeval_modByMonic_eq_self_of_root hp_eval
    rw [← hmod_eval]
    ext i
    exact (aeval_companion_mulVec_single_zero_of_degree_lt p
      (hdeg ▸ degree_modByMonic_lt q hp) i).symm
  rw [hmod_vec, LinearMap.mem_range, Ideal.mem_span_pair]
  simp only [mulVecLin_apply]
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨b, hb⟩ := surjective_aeval_companion_mulVec_single_zero m p v
    have hb' : Polynomial.aeval (companion (m + 1) p) b *ᵥ Pi.single 0 1 = v := hb
    have hdiff : Polynomial.aeval (companion (m + 1) p) ((X ^ n - 1) * b - q) *ᵥ
        Pi.single 0 1 = 0 := by
      rw [map_sub, sub_mulVec, aeval_companion_pow_sub_one_eq m n p b, hb', hv, sub_self]
    have hrem : ((X ^ n - 1) * b - q) %ₘ p = 0 := by
      have hmod0 : Polynomial.aeval (companion (m + 1) p) (((X ^ n - 1) * b - q) %ₘ p) *ᵥ
          Pi.single 0 1 = 0 := by
        rw [aeval_modByMonic_eq_self_of_root hp_eval, hdiff]
      ext k
      rw [coeff_zero]
      by_cases hk : k < m + 1
      · have hi := aeval_companion_mulVec_single_zero_of_degree_lt p
          (hdeg ▸ degree_modByMonic_lt ((X ^ n - 1) * b - q) hp) ⟨k, hk⟩
        rw [hmod0, Pi.zero_apply] at hi
        exact hi.symm
      · have hlt : (((X ^ n - 1) * b - q) %ₘ p).degree < (m + 1 : ℕ) :=
          hdeg ▸ degree_modByMonic_lt _ hp
        exact coeff_eq_zero_of_degree_lt
          (lt_of_lt_of_le hlt (WithBot.coe_le_coe.mpr (Nat.not_lt.mp hk)))
    obtain ⟨a, ha⟩ := (modByMonic_eq_zero_iff_dvd hp).mp hrem
    refine ⟨-a, b, ?_⟩
    have hadd : (X ^ n - 1) * b = p * a + q := by
      calc (X ^ n - 1) * b
          = ((X ^ n - 1) * b - q) + q := (sub_add_cancel _ _).symm
        _ = p * a + q := by rw [ha]
    calc (-a) * p + b * (X ^ n - 1)
        = (X ^ n - 1) * b - p * a := by ring
      _ = q := by rw [hadd, add_sub_cancel_left]
  · rintro ⟨a, b, hab⟩
    refine ⟨(Polynomial.aeval (companion (m + 1) p) b) *ᵥ Pi.single 0 1, ?_⟩
    rw [← aeval_companion_pow_sub_one_eq m n p b]
    have hq_eval : Polynomial.aeval (companion (m + 1) p) q =
        Polynomial.aeval (companion (m + 1) p) ((X ^ n - 1) * b) := by
      rw [← hab, map_add, map_mul, hp_eval, mul_zero, zero_add, mul_comm b (X ^ n - 1)]
    rw [hq_eval]

private noncomputable def intCokerAevalLeftShiftTransposeEquivQuot {n : ℕ} [NeZero n]
    (p : ℤ[X]) :
    (Polynomial.aeval (leftShift ℤ n)ᵀ p).intCokernel ≃ₗ[ℤ]
      ℤ[X] ⧸ (Ideal.span {p, X ^ n - 1} : Ideal ℤ[X]) := by
  let Q := ℤ[X] ⧸ (Ideal.span {p, X ^ n - 1} : Ideal ℤ[X])
  let φ : (Fin n → ℤ) →ₗ[ℤ] Q :=
    { toFun := fun x ↦ Ideal.Quotient.mk _ (∑ i : Fin n, C (x i) * X ^ i.1)
      map_add' := fun x y ↦ by
        rw [← map_add]
        congr 1
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Pi.add_apply, map_add, add_mul]
      map_smul' := fun c x ↦ by
        rw [RingHom.id_apply]
        change Ideal.Quotient.mk _ (∑ i : Fin n, C (c * x i) * X ^ i.1) =
          c • Ideal.Quotient.mk _ (∑ i : Fin n, C (x i) * X ^ i.1)
        have hsmul : ∑ i : Fin n, C (c * x i) * X ^ i.1 =
            C c * ∑ i : Fin n, C (x i) * X ^ i.1 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_mul, mul_assoc]
        rw [hsmul, map_mul]
        change Ideal.Quotient.mk _ (C (c : ℤ)) * Ideal.Quotient.mk _ _ =
          c • Ideal.Quotient.mk _ _
        rw [show (C c : ℤ[X]) = (c : ℤ[X]) from C_eq_intCast c, map_intCast, zsmul_eq_mul] }
  have hsurj : Function.Surjective φ := by
    intro z
    induction z using Quotient.inductionOn' with | _ f
    let r := f %ₘ (X ^ n - 1 : ℤ[X])
    refine ⟨fun i ↦ r.coeff i.1, ?_⟩
    change Ideal.Quotient.mk _ (∑ i : Fin n, C (r.coeff i.1) * X ^ i.1) = Ideal.Quotient.mk _ f
    rw [← modByMonic_X_pow_sub_one_eq_sum n f, Ideal.Quotient.eq, Ideal.mem_span_pair]
    obtain ⟨t, ht⟩ := dvd_modByMonic_sub f (X ^ n - 1 : ℤ[X])
    exact ⟨0, t, by rw [zero_mul, zero_add, mul_comm, ← ht]⟩
  have hker : LinearMap.range (Polynomial.aeval (leftShift ℤ n)ᵀ p).mulVecLin =
      LinearMap.ker φ := by
    ext x
    rw [LinearMap.mem_ker]
    exact range_aeval_leftShift_transpose_iff p x
  exact (Submodule.quotEquivOfEq _ _ hker).trans (φ.quotKerEquivOfSurjective hsurj)

private noncomputable def quotEquivIntCokerCompanion {m n : ℕ} {p : ℤ[X]}
    (hp : p.Monic) (hdeg : p.degree = (m + 1 : ℕ)) :
    (ℤ[X] ⧸ (Ideal.span {p, X ^ n - 1} : Ideal ℤ[X])) ≃ₗ[ℤ]
      (companion (m + 1) p ^ n - 1).intCokernel := by
  let Q := ℤ[X] ⧸ (Ideal.span {p, X ^ n - 1} : Ideal ℤ[X])
  let ψ : ℤ[X] →ₗ[ℤ] (companion (m + 1) p ^ n - 1).intCokernel :=
    (LinearMap.range (companion (m + 1) p ^ n - 1).mulVecLin).mkQ.comp
      { toFun := fun q ↦ fun i ↦ (q %ₘ p).coeff i.1
        map_add' := fun f g ↦ funext fun i ↦ by simp [add_modByMonic]
        map_smul' := fun c f ↦ funext fun i ↦ by
          rw [RingHom.id_apply]
          change ((c • f) %ₘ p).coeff i.1 = (c • fun j ↦ (f %ₘ p).coeff j.1) i
          rw [smul_modByMonic, AddMonoidAlgebra.coeff_smul_apply, Pi.smul_apply] }
  have hsurj : Function.Surjective ψ := by
    intro z
    induction z using Submodule.Quotient.induction_on with | _ v
    refine ⟨∑ i : Fin (m + 1), C (v i) * X ^ i.1, ?_⟩
    have hdeg_lt : (∑ i : Fin (m + 1), C (v i) * X ^ i.1).degree < p.degree := by
      rw [hdeg]
      exact (degree_sum_le _ _).trans_lt <| (Finset.sup_lt_iff (WithBot.bot_lt_coe (m + 1))).2
        fun j _ ↦ (degree_C_mul_X_pow_le j.1 (v j)).trans_lt (WithBot.coe_lt_coe.mpr j.2)
    change Submodule.Quotient.mk (fun i ↦
      ((∑ j : Fin (m + 1), C (v j) * X ^ j.1) %ₘ p).coeff i.1) = Submodule.Quotient.mk v
    rw [(modByMonic_eq_self_iff hp).mpr hdeg_lt]
    congr 1
    ext i
    rw [coeff_sum_fin_C_mul_X_pow, dite_eq_left i.2]
  have hker : LinearMap.ker ψ =
      (Ideal.span {p, X ^ n - 1} : Ideal ℤ[X]).restrictScalars ℤ := by
    ext q
    rw [LinearMap.mem_ker]
    change Submodule.Quotient.mk (fun i : Fin (m + 1) ↦ (q %ₘ p).coeff i.1) = 0 ↔
      q ∈ (Ideal.span {p, X ^ n - 1} : Ideal ℤ[X])
    rw [Submodule.Quotient.mk_eq_zero]
    exact range_companion_pow_sub_one_iff hp hdeg n q
  let eQ : Q ≃ₗ[ℤ] ℤ[X] ⧸ (Ideal.span {p, X ^ n - 1} : Ideal ℤ[X]).restrictScalars ℤ :=
    (Submodule.Quotient.restrictScalarsEquiv ℤ (Ideal.span {p, X ^ n - 1} : Ideal ℤ[X])).symm
  exact (eQ.trans (Submodule.quotEquivOfEq _ _ hker.symm)).trans
    (ψ.quotKerEquivOfSurjective hsurj)

private lemma nonempty_intCokerAevalLeftShiftEquivCompanion {m n : ℕ} [NeZero n] {p : ℤ[X]}
    (hp : p.Monic) (hdeg : p.natDegree = m + 1) :
    Nonempty ((Polynomial.aeval (leftShift ℤ n) p).intCokernel ≃ₗ[ℤ]
      (companion (m + 1) p ^ n - 1).intCokernel) := by
  have hdeg' : p.degree = (m + 1 : ℕ) := by
    rw [Polynomial.degree_eq_natDegree hp.ne_zero, hdeg]
  have hT : (Polynomial.aeval (leftShift ℤ n) p)ᵀ = Polynomial.aeval (leftShift ℤ n)ᵀ p :=
    transpose_aeval_matrix (leftShift ℤ n) p
  exact ⟨((intCokerTransposeEquiv (Polynomial.aeval (leftShift ℤ n) p)).symm.trans
    (intCokerEquivOfEq hT)).trans
      ((intCokerAevalLeftShiftTransposeEquivQuot p).trans
        (quotEquivIntCokerCompanion hp hdeg'))⟩

/-- **Mednykh's Cokernel-Companion Isomorphism**: for any monic polynomial `p : ℤ[X]` of degree
`m + 1` and any positive integer `n`, the integral cokernels of `Polynomial.aeval (leftShift ℤ n) p`
and `companion (m + 1) p ^ n - 1` are `ℤ`-linearly equivalent. -/
noncomputable def intCokerAevalLeftShiftEquivCompanion {m n : ℕ} [NeZero n] {p : ℤ[X]}
    (hp : p.Monic) (hdeg : p.natDegree = m + 1) :
    (Polynomial.aeval (leftShift ℤ n) p).intCokernel ≃ₗ[ℤ]
      (companion (m + 1) p ^ n - 1).intCokernel :=
  Classical.choice (by exact nonempty_intCokerAevalLeftShiftEquivCompanion hp hdeg)

/-- Transposed companion form of Mednykh's cokernel isomorphism:
`((companion (m + 1) p)ᵀ ^ n - 1).intCokernel ≃ₗ[ℤ]`
`(Polynomial.aeval (leftShift ℤ n) p).intCokernel`. -/
noncomputable def intCokerCompanionTransposeEquivAevalLeftShift {m n : ℕ} [NeZero n] {p : ℤ[X]}
    (hp : p.Monic) (hdeg : p.natDegree = m + 1) :
    ((companion (m + 1) p)ᵀ ^ n - 1).intCokernel ≃ₗ[ℤ]
      (Polynomial.aeval (leftShift ℤ n) p).intCokernel :=
  have hT : (companion (m + 1) p ^ n - 1)ᵀ = (companion (m + 1) p)ᵀ ^ n - 1 := by
    rw [transpose_sub, transpose_pow, transpose_one]
  ((intCokerEquivOfEq hT.symm).trans (intCokerTransposeEquiv (companion (m + 1) p ^ n - 1))).trans
    (intCokerAevalLeftShiftEquivCompanion hp hdeg).symm

/-- Critical-group form of Mednykh's cokernel-companion isomorphism:
`(Polynomial.aeval (leftShift ℤ n) p).intCriticalGroup ≃ₗ[ℤ]`
`(companion (m + 1) p ^ n - 1).intCriticalGroup`. -/
noncomputable def intCriticalGroupAevalLeftShiftEquivCompanion {m n : ℕ} [NeZero n] {p : ℤ[X]}
    (hp : p.Monic) (hdeg : p.natDegree = m + 1) :
    (Polynomial.aeval (leftShift ℤ n) p).intCriticalGroup ≃ₗ[ℤ]
      (companion (m + 1) p ^ n - 1).intCriticalGroup :=
  (intCokerAevalLeftShiftEquivCompanion hp hdeg).mapTorsion

/-- Transposed companion critical-group form of Mednykh's isomorphism:
`((companion (m + 1) p)ᵀ ^ n - 1).intCriticalGroup ≃ₗ[ℤ]`
`(Polynomial.aeval (leftShift ℤ n) p).intCriticalGroup`. -/
noncomputable def intCriticalGroupCompanionTransposeEquivAevalLeftShift {m n : ℕ} [NeZero n]
    {p : ℤ[X]} (hp : p.Monic) (hdeg : p.natDegree = m + 1) :
    ((companion (m + 1) p)ᵀ ^ n - 1).intCriticalGroup ≃ₗ[ℤ]
      (Polynomial.aeval (leftShift ℤ n) p).intCriticalGroup :=
  (intCokerCompanionTransposeEquivAevalLeftShift hp hdeg).mapTorsion

/-- Every power `leftShift ℤ n ^ d` has unit determinant. -/
theorem isUnit_det_leftShift_pow (n d : ℕ) [NeZero n] :
    IsUnit ((leftShift ℤ n ^ d).det) := by
  rw [det_pow]
  exact (isUnit_det_leftShift ℤ n).pow d

/-- Every signed power `-(leftShift ℤ n ^ d)` has unit determinant. -/
theorem isUnit_det_neg_leftShift_pow (n d : ℕ) [NeZero n] :
    IsUnit ((-(leftShift ℤ n ^ d)).det) := by
  rw [det_neg, det_pow, Fintype.card_fin]
  exact isUnit_one.neg.pow n |>.mul ((isUnit_det_leftShift ℤ n).pow d)

/-- Laurent-shift cokernel invariance: if `U * M = Polynomial.aeval (leftShift ℤ n) p` with
`IsUnit U.det` (for instance `U = leftShift ℤ n ^ d` or `U = -(leftShift ℤ n ^ d)`), then
`M.intCokernel ≃ₗ[ℤ] ((companion (m + 1) p)ᵀ ^ n - 1).intCokernel`. -/
noncomputable def intCokerLeftShiftPowMulEquiv {m n : ℕ} [NeZero n] {p : ℤ[X]}
    (hp : p.Monic) (hdeg : p.natDegree = m + 1) {U M : Matrix (Fin n) (Fin n) ℤ}
    (hU : IsUnit U.det) (hUM : U * M = Polynomial.aeval (leftShift ℤ n) p) :
    M.intCokernel ≃ₗ[ℤ] ((companion (m + 1) p)ᵀ ^ n - 1).intCokernel :=
  (intCokerEquivOfIsUnitDet hU (by simp : IsUnit (1 : Matrix (Fin n) (Fin n) ℤ).det)
    (by rw [Matrix.mul_one, hUM] : U * M * 1 = Polynomial.aeval (leftShift ℤ n) p)).trans
    (intCokerCompanionTransposeEquivAevalLeftShift hp hdeg).symm

/-- Laurent-shift critical-group invariance: if `U * M = Polynomial.aeval (leftShift ℤ n) p` with
`IsUnit U.det`, then
`M.intCriticalGroup ≃ₗ[ℤ] ((companion (m + 1) p)ᵀ ^ n - 1).intCriticalGroup`. -/
noncomputable def intCriticalGroupLeftShiftPowMulEquiv {m n : ℕ} [NeZero n] {p : ℤ[X]}
    (hp : p.Monic) (hdeg : p.natDegree = m + 1) {U M : Matrix (Fin n) (Fin n) ℤ}
    (hU : IsUnit U.det) (hUM : U * M = Polynomial.aeval (leftShift ℤ n) p) :
    M.intCriticalGroup ≃ₗ[ℤ] ((companion (m + 1) p)ᵀ ^ n - 1).intCriticalGroup :=
  (intCokerLeftShiftPowMulEquiv hp hdeg hU hUM).mapTorsion

end MednykhIsomorphism

/-! ### 5. Concrete integer witnesses -/

section Witnesses

/-- Concrete Mednykh witness for `n = 3` and `p = X ^ 2 - 5 * X + 1`:
`aeval (leftShift ℤ 3) p` is unimodularly linked via `intCokerAevalLeftShiftEquivCompanion` to
`companion 2 p ^ 3 - 1`, whose determinant is `-108`, whose `1 × 1` minor gcd is `6`, and whose
integral cokernel and critical group are isomorphic to `ZMod 6 × ZMod 18` of cardinality `108`. -/
theorem circulantCompanion_fin3_quadratic_witness :
    let p : ℤ[X] := X ^ 2 - C 5 * X + 1
    let A := Polynomial.aeval (leftShift ℤ 3) p
    let B := companion 2 p ^ 3 - 1
    B.det = -108 ∧ B.minorGcdAt 1 = 6 ∧
      Nonempty (A.intCokernel ≃+ ZMod 6 × ZMod 18) ∧
      Nat.card A.intCokernel = 108 := by
  intro p A B
  have hp : p.Monic := by
    have hp' : p = X ^ 2 + (-C 5 * X + 1) := by ring
    rw [hp']
    exact Polynomial.monic_X_pow_add (by compute_degree!)
  have hdeg : p.natDegree = 1 + 1 := by
    have hcoeff : p.coeff 2 = 1 := by
      simp [p, coeff_X, coeff_one]
    have hle : p.natDegree ≤ 2 := by
      rw [show p = X ^ 2 + (-C 5 * X + 1) by ring]
      exact (natDegree_add_le _ _).trans (max_le (by compute_degree!) (by compute_degree!))
    have hge : 2 ≤ p.natDegree := le_natDegree_of_ne_zero (by
      rw [hcoeff]
      decide)
    omega
  have hcomp : companion 2 p = Matrix.of ![![0, -1], ![1, 5]] := by
    rw [show p = X ^ 2 - C 5 * X + C 1 by simp [p]]
    rw [companion_two_eq_companionFinTwo 5 1, TauCeti.companionFinTwo_def]
  have hB : B = Matrix.of ![![-6, -24], ![24, 114]] := by
    rw [show B = companion 2 p ^ 3 - 1 from rfl, hcomp, pow_succ, sq]
    decide
  have hdet : B.det = -108 := by
    rw [hB, det_fin_two]
    decide
  have hdet_ne : B.det ≠ 0 := by
    rw [hdet]
    decide
  have hm1 : B.minorGcdAt 1 = 6 := by
    apply Nat.dvd_antisymm
    · have h01 := B.minorGcdAt_dvd_det_submatrix (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 1)
      have h00 := B.minorGcdAt_dvd_det_submatrix (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 0)
      rw [det_unique, submatrix_apply, hB, of_apply] at h01 h00
      have hdiv := Nat.dvd_gcd h00 h01
      norm_num at hdiv
      rw [← hB] at hdiv
      exact hdiv
    · rw [dvd_minorGcdAt_iff]
      intro f g
      rw [det_unique, submatrix_apply, hB, of_apply]
      exact (show ∀ r c : Fin 2, 6 ∣ (![![(-6 : ℤ), -24], ![24, 114]] r c).natAbs by decide)
        (f 0) (g 0)
  obtain ⟨eB⟩ := nonempty_intCoker_fin_two_addEquiv_zmod_prod_of_det_ne_zero hdet_ne
  have eAB := (intCokerAevalLeftShiftEquivCompanion hp hdeg).toAddEquiv.trans eB
  have hdiv : B.det.natAbs / B.minorGcdAt 1 = 18 := by
    rw [hdet, hm1]
    decide
  have eCast : ZMod (B.minorGcdAt 1) × ZMod (B.det.natAbs / B.minorGcdAt 1) ≃+
      ZMod 6 × ZMod 18 :=
    (AddEquiv.cast (M := ZMod) hm1).prodCongr (AddEquiv.cast (M := ZMod) hdiv)
  have eFinal := eAB.trans eCast
  have hcard : Nat.card A.intCokernel = 108 := by
    rw [Nat.card_congr eFinal.toEquiv, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
  exact ⟨hdet, hm1, ⟨eFinal⟩, hcard⟩

/-- Concrete Laurent-shift witness for `n = 3` and `p = X ^ 2 - 5 * X + 1`: multiplying
`M = (leftShift ℤ 3) ^ 2 - 5 • (leftShift ℤ 3) ^ 1 + 1` on the left by `U = leftShift ℤ 3`
recovers `aeval (leftShift ℤ 3) (X ^ 2 - 5 * X + 1)`, so `M.intCokernel` is isomorphic to
`((companion 2 p)ᵀ ^ 3 - 1).intCokernel` and has cardinality `108`. -/
theorem circulantCompanion_fin3_laurent_witness :
    let p : ℤ[X] := X ^ 2 - C 5 * X + 1
    let T := leftShift ℤ 3
    let M : Matrix (Fin 3) (Fin 3) ℤ := T - 5 • (1 : Matrix (Fin 3) (Fin 3) ℤ) + T ^ 2
    Nonempty (M.intCokernel ≃ₗ[ℤ] ((companion 2 p)ᵀ ^ 3 - 1).intCokernel) ∧
      Nat.card M.intCokernel = 108 := by
  intro p T M
  have hp : p.Monic := by
    have hp' : p = X ^ 2 + (-C 5 * X + 1) := by ring
    rw [hp']
    exact Polynomial.monic_X_pow_add (by compute_degree!)
  have hdeg : p.natDegree = 1 + 1 := by
    have hcoeff : p.coeff 2 = 1 := by
      simp [p, coeff_X, coeff_one]
    have hle : p.natDegree ≤ 2 := by
      rw [show p = X ^ 2 + (-C 5 * X + 1) by ring]
      exact (natDegree_add_le _ _).trans (max_le (by compute_degree!) (by compute_degree!))
    have hge : 2 ≤ p.natDegree := le_natDegree_of_ne_zero (by
      rw [hcoeff]
      decide)
    omega
  have hT3 : T ^ 3 = 1 := leftShift_pow_card ℤ 3
  have hUM : T * M = Polynomial.aeval T p := by
    have hmul : T * M = T ^ 2 - 5 • T + T ^ 3 := by
      rw [mul_add, mul_sub, mul_smul_comm, mul_one, ← sq, ← pow_succ']
    rw [hmul, hT3]
    simp only [p, map_add, map_sub, map_pow, map_mul, aeval_X, map_one, eq_intCast,
      Int.cast_ofNat]
    have h5eval : (aeval T) (5 : ℤ[X]) = (5 : ℤ) • 1 := by
      rw [show (5 : ℤ[X]) = ((5 : ℤ) : ℤ[X]) from rfl, map_intCast,
        ← Algebra.algebraMap_eq_smul_one]
      rfl
    rw [h5eval, smul_mul_assoc, one_mul]
    abel
  have hU : IsUnit T.det := isUnit_det_leftShift ℤ 3
  let e := intCokerLeftShiftPowMulEquiv hp hdeg hU hUM
  have hcard : Nat.card M.intCokernel = 108 := by
    have e' : M.intCokernel ≃ₗ[ℤ] (Polynomial.aeval T p).intCokernel :=
      intCokerEquivOfIsUnitDet hU (by simp : IsUnit (1 : Matrix (Fin 3) (Fin 3) ℤ).det)
        (by rw [Matrix.mul_one, hUM] : T * M * 1 = Polynomial.aeval T p)
    rw [Nat.card_congr e'.toEquiv]
    exact circulantCompanion_fin3_quadratic_witness.2.2.2
  exact ⟨⟨e⟩, hcard⟩

/-- Concrete corank-one `4 × 4` witness for `nonempty_intCoker_fin_four_addEquiv_of_det_eq_zero`
and `natCard_intCriticalGroup_fin_four_of_det_eq_zero`: `M = diagonal ![2, 6, 12, 0]` has
`det = 0`, `minorGcdAt M 1 = 2`, `minorGcdAt M 2 = 12`, `minorGcdAt M 3 = 144`,
`intCokernel ≃+ ℤ × ZMod 2 × ZMod 6 × ZMod 12`, and `Nat.card intCriticalGroup = 144`. -/
theorem circulantCompanion_fin4_corank_one_witness :
    let M : Matrix (Fin 4) (Fin 4) ℤ := diagonal ![2, 6, 12, 0]
    M.det = 0 ∧ M.minorGcdAt 1 = 2 ∧ M.minorGcdAt 2 = 12 ∧ M.minorGcdAt 3 = 144 ∧
      Nonempty (M.intCokernel ≃+ ℤ × ZMod 2 × ZMod 6 × ZMod 12) ∧
      Nat.card M.intCriticalGroup = 144 := by
  intro M
  have hdet : M.det = 0 := by
    rw [det_diagonal, Fin.prod_univ_four]
    decide
  have hm3_ne : M.minorGcdAt 3 ≠ 0 := by
    intro h0
    have hdvd := M.minorGcdAt_dvd_det_submatrix (Fin.castLE (by decide : 3 ≤ 4))
      (Fin.castLE (by decide : 3 ≤ 4))
    rw [h0, zero_dvd_iff] at hdvd
    have hsub : (M.submatrix (Fin.castLE (by decide : 3 ≤ 4))
        (Fin.castLE (by decide : 3 ≤ 4))).det = 144 := by
      rw [submatrix_diagonal _ _ (Fin.castLE_injective (by decide : 3 ≤ 4)), det_diagonal,
        Fin.prod_univ_three]
      decide
    rw [hsub] at hdvd
    simp at hdvd
  have hsnf : ((1 : GL (Fin 4) ℤ) : Matrix (Fin 4) (Fin 4) ℤ) * M *
      ((1 : GL (Fin 4) ℤ) : Matrix (Fin 4) (Fin 4) ℤ) = rectDiagonal 4 4 ![2, 6, 12] := by
    simp only [Units.val_one, Matrix.one_mul, Matrix.mul_one]
    ext i j
    dsimp only [M]
    by_cases hij : i = j
    · subst hij
      fin_cases i
      · simp [rectDiagonal_def]
      · simp [rectDiagonal_def]
      · simp [rectDiagonal_def]
      · simp
    · rw [diagonal_apply_ne _ hij, rectDiagonal_apply_ne 4 4 _ (Fin.val_ne_of_ne hij)]
  have hd_dvd : ∀ i j : Fin 3, i ≤ j → (![2, 6, 12] : Fin 3 → ℤ) i ∣ ![2, 6, 12] j := by
    decide
  have hm1 : M.minorGcdAt 1 = 2 := by
    rw [minorGcdAt_eq_prod_of_snf (by decide : 3 ≤ 4) (by decide : 1 ≤ 3) hd_dvd hsnf,
      Fin.prod_univ_one]
    decide
  have hm2 : M.minorGcdAt 2 = 12 := by
    rw [minorGcdAt_eq_prod_of_snf (by decide : 3 ≤ 4) (by decide : 2 ≤ 3) hd_dvd hsnf,
      Fin.prod_univ_two]
    decide
  have hm3 : M.minorGcdAt 3 = 144 := by
    rw [minorGcdAt_eq_prod_of_snf (by decide : 3 ≤ 4) (by decide : 3 ≤ 3) hd_dvd hsnf,
      Fin.prod_univ_three]
    decide
  obtain ⟨d₀, d₁, d₂, _, _, _, hd₀, hd₁, hd₂, ⟨eCoker⟩⟩ :=
    nonempty_intCoker_fin_four_addEquiv_of_det_eq_zero hdet hm3_ne
  have h0 : d₀ = 2 := hd₀.trans hm1
  have h1 : d₁ = 6 := by
    have hm' : 2 * d₁ = 12 := by rw [← h0, hd₁, hm2]
    omega
  have h2 : d₂ = 12 := by
    have hm' : 2 * 6 * d₂ = 144 := by rw [← h0, ← h1, hd₂, hm3]
    omega
  have eCast : ℤ × ZMod d₀ × ZMod d₁ × ZMod d₂ ≃+ ℤ × ZMod 2 × ZMod 6 × ZMod 12 :=
    (AddEquiv.refl ℤ).prodCongr ((AddEquiv.cast (M := ZMod) h0).prodCongr
      ((AddEquiv.cast (M := ZMod) h1).prodCongr (AddEquiv.cast (M := ZMod) h2)))
  have hcard : Nat.card M.intCriticalGroup = 144 := by
    rw [natCard_intCriticalGroup_fin_four_of_det_eq_zero hdet hm3_ne, hm3]
  exact ⟨hdet, hm1, hm2, hm3, ⟨eCoker.trans eCast⟩, hcard⟩

end Witnesses

end Matrix
