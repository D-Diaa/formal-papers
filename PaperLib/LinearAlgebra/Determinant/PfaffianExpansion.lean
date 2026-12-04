module

public import PaperLib.LinearAlgebra.Determinant.Pfaffian
public import PaperLib.LinearAlgebra.Determinant.PfaffianPath
public import PaperLib.LinearAlgebra.ExteriorPower.Pfaffian.Principal
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Order.Hom.PowersetCard

import PaperLib.LinearAlgebra.Determinant.LaplaceExpansion
import PaperLib.LinearAlgebra.ExteriorPower.Pfaffian.Adjugate
import PaperLib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Pfaffian Block Expansions, Inverses, Schur Complements, and Minor Summation

Over arbitrary commutative rings `R` (and fields `K` for division-form inverse formulas), this
module extends `PaperLib.LinearAlgebra.Determinant.Pfaffian`,
`PaperLib.LinearAlgebra.ExteriorPower.Pfaffian.Principal`,
`PaperLib.LinearAlgebra.Determinant.LaplaceExpansion`, and
`PaperLib.LinearAlgebra.Matrix.SchurComplement` with block-matrix and minor-summation
identities for the characteristic-free Pfaffian:

1. **Alternating block constructions and inverses**: `Matrix.IsAlternating.fromBlocks_skew` for
   `fromBlocks A B (-Bᵀ) D`, the reindexed `Fin` constructor `Matrix.altFromBlocksFin`, inverse
   closure `Matrix.IsAlternating.inv`, and Schur-complement alternating closure
   `Matrix.IsAlternating.add_transpose_mul_inv_mul` and
   `Matrix.IsAlternating.add_mul_inv_mul_transpose`.
2. **Off-diagonal block Pfaffian**: `Matrix.IsAlternating.pfaffian_fromBlocks_zero_skew`, proving
   `Pf(fromBlocks 0 B (-Bᵀ) 0) = (-1) ^ (n * (n - 1) / 2) * det B` by congruence reduction to
   `PaperLib.Matrix.symplecticSplit`.
3. **Pfaffian of the inverse**: `Matrix.IsAlternating.isUnit_pfaffian`,
   `Matrix.IsAlternating.pfaffian_inv_mul_pfaffian` (`Pf(A⁻¹) * Pf(A) = (-1)^m`), and the field
   formula `Matrix.IsAlternating.pfaffian_inv` (`Pf(A⁻¹) = (-1)^m / Pf(A)`).
4. **Block-matrix Schur complement Pfaffian factorizations**:
   `Matrix.IsAlternating.pfaffian_fromBlocks_schur₁₁` and
   `Matrix.IsAlternating.pfaffian_fromBlocks_schur₂₂`, established via congruence with the
   unitriangular block shears `Matrix.blockUpperShear` and `Matrix.blockLowerShear`.
5. **Laplace-type bordered Pfaffian expansion**: `Matrix.IsAlternating.pfaffian_fromBlocks_border`
   for `fromBlocks Z W (-Wᵀ) 0` (`n ≤ m`, `m - n = 2r`), expressing the Pfaffian as a signed sum
   over `(2r)`-subsets `I ⊆ Fin m` of `Z.principalSubPfaffian I` times the complementary `n × n`
   minor determinant of `W`.
6. **Cauchy–Binet-type Pfaffian minor summation**:
   `Matrix.IsAlternating.pfaffian_mul_transpose_mul` for `Pf(W * Z * Wᵀ)` and the bordered
   generalization `Matrix.IsAlternating.pfaffian_fromBlocks_congr_border` for
   `fromBlocks (W * Z * Wᵀ) X (-Xᵀ) 0` (including the exact border sign
   `(-1) ^ (l * (l - 1) / 2)`), together with concrete non-vacuity and sign witnesses.

## Main declarations

* `Matrix.IsAlternating.fromBlocks_skew`, `Matrix.altFromBlocksFin`,
  `Matrix.altFromBlocksFin_def`, `Matrix.altFromBlocksFin_apply`,
  `Matrix.IsAlternating.altFromBlocksFin`, `Matrix.IsAlternating.inv`,
  `Matrix.IsAlternating.add_transpose_mul_inv_mul`,
  `Matrix.IsAlternating.add_mul_inv_mul_transpose`
* `Matrix.IsAlternating.pfaffian_fromBlocks_zero_skew`
* `Matrix.IsAlternating.isUnit_pfaffian`, `Matrix.IsAlternating.pfaffian_inv_mul_pfaffian`,
  `Matrix.IsAlternating.pfaffian_inv`
* `Matrix.IsAlternating.pfaffian_fromBlocks_schur₁₁`,
  `Matrix.IsAlternating.pfaffian_fromBlocks_schur₂₂`
* `Matrix.IsAlternating.pfaffian_fromBlocks_border`
* `Matrix.IsAlternating.pfaffian_mul_transpose_mul`,
  `Matrix.IsAlternating.pfaffian_fromBlocks_congr_border`
* `Matrix.pfaffian_inv_four_witness`, `Matrix.pfaffian_fromBlocks_schur₁₁_witness`,
  `Matrix.pfaffian_fromBlocks_border_three_one_witness`,
  `Matrix.pfaffian_fromBlocks_congr_border_three_three_one_witness`,
  `Matrix.pfaffian_fromBlocks_congr_border_two_two_sign_witness`
-/

public section

namespace Matrix

/-! ### 1. Alternating block constructions, inverses, and Schur closure -/

section BlockAndInv

/-- A `2 × 2` block matrix `fromBlocks A B (-Bᵀ) D` is alternating whenever `A` and `D` are
alternating. -/
theorem IsAlternating.fromBlocks_skew {m n R : Type*} [AddGroup R]
    {A : Matrix m m R} {D : Matrix n n R} (hA : A.IsAlternating) (hD : D.IsAlternating)
    (B : Matrix m n R) : (fromBlocks A B (-Bᵀ) D).IsAlternating :=
  isAlternating_iff.mpr
    ⟨by rw [fromBlocks_transpose, hA.transpose_eq_neg, hD.transpose_eq_neg,
        transpose_neg, transpose_transpose, fromBlocks_neg, neg_neg],
     by rintro (i | j)
        · exact hA.diag_eq_zero i
        · exact hD.diag_eq_zero j⟩

/-- Reindexed `Fin k × Fin k` block matrix built from `fromBlocks A B (-Bᵀ) D` along
`finSumFinEquiv.trans (finCongr hmn)` for `hmn : m + n = k`. -/
@[expose] def altFromBlocksFin {m n k : ℕ} {R : Type*} [Neg R] (hmn : m + n = k)
    (A : Matrix (Fin m) (Fin m) R) (B : Matrix (Fin m) (Fin n) R)
    (D : Matrix (Fin n) (Fin n) R) : Matrix (Fin k) (Fin k) R :=
  let e : Fin m ⊕ Fin n ≃ Fin k := finSumFinEquiv.trans (finCongr hmn)
  reindex e e (fromBlocks A B (-Bᵀ) D)

/-- Definitional unfolding of `Matrix.altFromBlocksFin`. -/
theorem altFromBlocksFin_def {m n k : ℕ} {R : Type*} [Neg R] (hmn : m + n = k)
    (A : Matrix (Fin m) (Fin m) R) (B : Matrix (Fin m) (Fin n) R)
    (D : Matrix (Fin n) (Fin n) R) :
    altFromBlocksFin hmn A B D =
      reindex (finSumFinEquiv.trans (finCongr hmn)) (finSumFinEquiv.trans (finCongr hmn))
        (fromBlocks A B (-Bᵀ) D) :=
  rfl

/-- Entrywise formula for `Matrix.altFromBlocksFin`. -/
@[simp, grind =]
theorem altFromBlocksFin_apply {m n k : ℕ} {R : Type*} [Neg R] (hmn : m + n = k)
    (A : Matrix (Fin m) (Fin m) R) (B : Matrix (Fin m) (Fin n) R)
    (D : Matrix (Fin n) (Fin n) R) (i j : Fin k) :
    altFromBlocksFin hmn A B D i j =
      if hi : (i : ℕ) < m then
        if hj : (j : ℕ) < m then A ⟨i, hi⟩ ⟨j, hj⟩
        else B ⟨i, hi⟩ ⟨(j : ℕ) - m, by omega⟩
      else
        if hj : (j : ℕ) < m then -B ⟨j, hj⟩ ⟨(i : ℕ) - m, by omega⟩
        else D ⟨(i : ℕ) - m, by omega⟩ ⟨(j : ℕ) - m, by omega⟩ := by
  let e : Fin m ⊕ Fin n ≃ Fin k := finSumFinEquiv.trans (finCongr hmn)
  obtain ⟨x, rfl⟩ := e.surjective i
  obtain ⟨y, rfl⟩ := e.surjective j
  rw [altFromBlocksFin_def, reindex_apply, submatrix_apply, e.symm_apply_apply,
    e.symm_apply_apply]
  rcases x with a | a <;> rcases y with b | b
  · simp [e, a.2, b.2]
  · simp only [e, Equiv.trans_apply, finCongr_apply, Fin.val_cast, finSumFinEquiv_apply_left,
      Fin.val_castAdd, finSumFinEquiv_apply_right, Fin.val_natAdd, fromBlocks_apply₁₂, a.2,
      ↓reduceDIte, show ¬ (m + (b : ℕ) < m) by omega]
    congr 1; exact Fin.ext (by simp)
  · simp only [e, Equiv.trans_apply, finCongr_apply, Fin.val_cast, finSumFinEquiv_apply_right,
      Fin.val_natAdd, finSumFinEquiv_apply_left, Fin.val_castAdd, fromBlocks_apply₂₁,
      Matrix.neg_apply, transpose_apply, show ¬ (m + (a : ℕ) < m) by omega, ↓reduceDIte, b.2]
    congr 2; exact Fin.ext (by simp)
  · simp only [e, Equiv.trans_apply, finCongr_apply, Fin.val_cast, finSumFinEquiv_apply_right,
      Fin.val_natAdd, fromBlocks_apply₂₂, show ¬ (m + (a : ℕ) < m) by omega,
      show ¬ (m + (b : ℕ) < m) by omega, ↓reduceDIte]
    congr 1 <;> exact Fin.ext (by simp)

/-- `Matrix.altFromBlocksFin hmn A B D` is alternating whenever `A` and `D` are alternating. -/
theorem IsAlternating.altFromBlocksFin {m n k : ℕ} {R : Type*} [AddGroup R]
    (hmn : m + n = k) {A : Matrix (Fin m) (Fin m) R} {D : Matrix (Fin n) (Fin n) R}
    (hA : A.IsAlternating) (hD : D.IsAlternating) (B : Matrix (Fin m) (Fin n) R) :
    (Matrix.altFromBlocksFin hmn A B D).IsAlternating := by
  rw [altFromBlocksFin_def]; exact (hA.fromBlocks_skew hD B).reindex _

/-- The nonsingular inverse of an alternating matrix over a commutative ring is alternating. -/
theorem IsAlternating.inv {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R]
    {A : Matrix m m R} (hA : A.IsAlternating) (hu : IsUnit A.det) :
    A⁻¹.IsAlternating := by
  have htr : A⁻¹ᵀ = -A⁻¹ := by
    have hmul : (-A⁻¹ᵀ) * A = 1 := by
      rw [Matrix.neg_mul, ← Matrix.mul_neg, ← hA.transpose_eq_neg, ← transpose_mul,
        mul_nonsing_inv A hu, transpose_one]
    rw [← neg_neg A⁻¹ᵀ, show -A⁻¹ᵀ = A⁻¹ by
      rw [← Matrix.mul_one (-A⁻¹ᵀ), ← mul_nonsing_inv A hu, ← Matrix.mul_assoc, hmul,
        Matrix.one_mul]]
  rw [show A⁻¹ = -(A⁻¹ᵀ * A * A⁻¹) by
    rw [Matrix.mul_assoc, mul_nonsing_inv A hu, Matrix.mul_one, htr, neg_neg]]
  exact (hA.congr A⁻¹).neg

/-- The `(1,1)` skew-symmetric Schur complement `D + Bᵀ * A⁻¹ * B` is alternating whenever `A`
and `D` are alternating and `IsUnit A.det`. -/
theorem IsAlternating.add_transpose_mul_inv_mul {m n R : Type*} [Fintype m] [DecidableEq m]
    [CommRing R] {A : Matrix m m R} {D : Matrix n n R} (hA : A.IsAlternating)
    (hu : IsUnit A.det) (hD : D.IsAlternating) (B : Matrix m n R) :
    (D + Bᵀ * A⁻¹ * B).IsAlternating :=
  hD.add ((hA.inv hu).congr B)

/-- The `(2,2)` skew-symmetric Schur complement `A + B * D⁻¹ * Bᵀ` is alternating whenever `A`
and `D` are alternating and `IsUnit D.det`. -/
theorem IsAlternating.add_mul_inv_mul_transpose {m n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] {A : Matrix m m R} {D : Matrix n n R} (hA : A.IsAlternating)
    (hD : D.IsAlternating) (hu : IsUnit D.det) (B : Matrix m n R) :
    (A + B * D⁻¹ * Bᵀ).IsAlternating :=
  hA.add ((hD.inv hu).congr Bᵀ)

end BlockAndInv

/-! ### 2. Off-diagonal block Pfaffian -/

section OffDiagonalBlock

private lemma reindex_mul_self {m n R : Type*} [Fintype m] [Fintype n] [Mul R] [AddCommMonoid R]
    (e : m ≃ n) (A B : Matrix m m R) :
    Matrix.reindex e e A * Matrix.reindex e e B = Matrix.reindex e e (A * B) := by
  simp only [reindex_apply]
  exact (submatrix_mul A B e.symm e.symm e.symm e.symm.bijective).symm

private lemma finSumCongr_symm_of_lt {m n k : ℕ} (h : m + n = k) (i : Fin k)
    (hi : (i : ℕ) < m) :
    (finSumFinEquiv.trans (finCongr h)).symm i = Sum.inl ⟨i, hi⟩ := by
  apply (finSumFinEquiv.trans (finCongr h)).injective
  ext; rw [Equiv.apply_symm_apply, Equiv.trans_apply, finCongr_apply, Fin.val_cast,
    finSumFinEquiv_apply_left, Fin.val_castAdd]

private lemma finSumFinEquiv_symm_eq {m n : ℕ} (i : Fin (m + n)) :
    finSumFinEquiv.symm i =
      if hi : (i : ℕ) < m then Sum.inl ⟨i, hi⟩ else Sum.inr ⟨(i : ℕ) - m, by omega⟩ := by
  apply finSumFinEquiv.injective
  split_ifs with hi
  · ext; simp
  · ext; simp; omega

private lemma card_compl_finset {m k n : ℕ} {J : Finset (Fin m)} (hJ : J.card = k)
    (h : m = n + k) : Jᶜ.card = n := by
  rw [Finset.card_compl, Fintype.card_fin, hJ]; omega

private lemma card_erase_orderEmb {n k : ℕ} (I : Set.powersetCard (Fin n) (k + 1))
    (q : Fin (k + 1)) :
    (I.1.erase (I.1.orderEmbOfFin (Set.powersetCard.card_eq I) q)).card = k := by
  rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem I.1 _ q),
    Set.powersetCard.card_eq I]; omega

private lemma even_powersetCard {n m : ℕ} (I : Set.powersetCard (Fin n) (2 * m)) :
    Even I.1.card :=
  ⟨m, by rw [Set.powersetCard.card_eq I, two_mul]⟩

private lemma reindex_fromBlocks_symplecticSplit (n : ℕ) (R : Type*) [CommRing R] :
    reindex (finSumFinEquiv.trans (finCongr (two_mul n).symm))
        (finSumFinEquiv.trans (finCongr (two_mul n).symm))
        (fromBlocks (0 : Matrix (Fin n) (Fin n) R) 1 (-1) 0) =
      PaperLib.Matrix.symplecticSplit R n := by
  let e : Fin n ⊕ Fin n ≃ Fin (2 * n) := finSumFinEquiv.trans (finCongr (two_mul n).symm)
  ext i j
  obtain ⟨x, rfl⟩ := e.surjective i; obtain ⟨y, rfl⟩ := e.surjective j
  rw [reindex_apply, submatrix_apply, e.symm_apply_apply, e.symm_apply_apply]
  rcases x with a | a <;> rcases y with b | b <;>
    simp only [e, Equiv.trans_apply, finCongr_apply, Fin.val_cast, finSumFinEquiv_apply_left,
      finSumFinEquiv_apply_right, Fin.val_castAdd, Fin.val_natAdd, fromBlocks_apply₁₁,
      fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply,
      Matrix.neg_apply, Matrix.one_apply, PaperLib.Matrix.symplecticSplit_apply]
  · split_ifs <;> first | rfl | omega
  · by_cases hab : a = b
    · subst hab; simp [show (a : ℕ) + n = n + a by omega]
    · have hne : (a : ℕ) ≠ (b : ℕ) := fun h ↦ hab (Fin.ext h)
      simp only [hab, ↓reduceIte]; split_ifs <;> first | rfl | omega
  · by_cases hab : a = b
    · subst hab; simp [show ¬ ((n + (a : ℕ)) + n = (a : ℕ)) by omega,
        show (a : ℕ) + n = n + a by omega]
    · have hne : (a : ℕ) ≠ (b : ℕ) := fun h ↦ hab (Fin.ext h)
      simp only [hab, ↓reduceIte, neg_zero]; split_ifs <;> first | rfl | omega
  · split_ifs <;> first | rfl | omega

/-- **Off-diagonal block Pfaffian**: for any `n × n` matrix `B` over a commutative ring `R`,
the `2n × 2n` alternating matrix `fromBlocks 0 B (-Bᵀ) 0` (reindexed along `finSumFinEquiv`) has
Pfaffian `(-1 : R) ^ (n * (n - 1) / 2) * B.det`. -/
theorem IsAlternating.pfaffian_fromBlocks_zero_skew {n : ℕ} {R : Type*} [CommRing R]
    (B : Matrix (Fin n) (Fin n) R) :
    ((isAlternating_zero.fromBlocks_skew isAlternating_zero B).reindex
      (finSumFinEquiv.trans (finCongr (two_mul n).symm))).pfaffian =
      (-1 : R) ^ (n * (n - 1) / 2) * B.det := by
  let e : Fin n ⊕ Fin n ≃ Fin (2 * n) := finSumFinEquiv.trans (finCongr (two_mul n).symm)
  let P0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R := fromBlocks 1 0 0 B
  let P : Matrix (Fin (2 * n)) (Fin (2 * n)) R := Matrix.reindex e e P0
  have hP_det : P.det = B.det := by rw [det_reindex_self, det_fromBlocks_zero₂₁, det_one, one_mul]
  have hcongr_blk :
      P0ᵀ * fromBlocks (0 : Matrix (Fin n) (Fin n) R) 1 (-1) 0 * P0 = fromBlocks 0 B (-Bᵀ) 0 := by
    rw [show P0 = fromBlocks 1 0 0 B from rfl, fromBlocks_transpose, fromBlocks_multiply,
      fromBlocks_multiply]
    simp
  have hcongr :
      Pᵀ * PaperLib.Matrix.symplecticSplit R n * P =
        Matrix.reindex e e (fromBlocks 0 B (-Bᵀ) 0) := by
    rw [← reindex_fromBlocks_symplecticSplit n R]
    change (Matrix.reindex e e P0)ᵀ * Matrix.reindex e e _ * Matrix.reindex e e P0 = _
    rw [transpose_reindex, reindex_mul_self, reindex_mul_self, hcongr_blk]
  have hpf := (PaperLib.Matrix.isAlternating_symplecticSplit R n).pfaffian_congr P
  rw [pfaffian_eq_of_eq _ ((isAlternating_zero.fromBlocks_skew isAlternating_zero B).reindex e)
      rfl (fun i j ↦ congrFun (congrFun hcongr i) j)] at hpf
  rw [hpf, hP_det, PaperLib.Matrix.pfaffian_symplecticSplit, mul_comm]

end OffDiagonalBlock

/-! ### 3. Pfaffian of the inverse -/

section InversePfaffian

/-- If a `2m × 2m` alternating matrix `A` has unit determinant, then `hA.pfaffian` is a unit. -/
theorem IsAlternating.isUnit_pfaffian {m : ℕ} {R : Type*} [CommRing R]
    {A : Matrix (Fin (2 * m)) (Fin (2 * m)) R} (hA : A.IsAlternating) (hu : IsUnit A.det) :
    IsUnit hA.pfaffian := by
  rw [← hA.pfaffian_sq_eq_det, sq] at hu
  exact isUnit_of_mul_isUnit_left hu

/-- **Pfaffian inverse product identity**: over any commutative ring `R`, if
`A : Matrix (Fin (2 * m)) (Fin (2 * m)) R` is alternating with `IsUnit A.det`, then
`(hA.inv hu).pfaffian * hA.pfaffian = (-1 : R) ^ m`. -/
theorem IsAlternating.pfaffian_inv_mul_pfaffian {m : ℕ} {R : Type*} [CommRing R]
    {A : Matrix (Fin (2 * m)) (Fin (2 * m)) R} (hA : A.IsAlternating) (hu : IsUnit A.det) :
    (hA.inv hu).pfaffian * hA.pfaffian = (-1 : R) ^ m := by
  have hcongr : Aᵀ * A⁻¹ * A = -A := by
    rw [hA.transpose_eq_neg, Matrix.neg_mul, mul_nonsing_inv A hu, Matrix.neg_mul, Matrix.one_mul]
  have hpf := (hA.inv hu).pfaffian_congr A
  rw [pfaffian_eq_of_eq _ hA.neg rfl (fun i j ↦ congrFun (congrFun hcongr i) j),
    hA.pfaffian_neg, ← hA.pfaffian_sq_eq_det, sq, mul_assoc,
    mul_comm ((-1 : R) ^ m) hA.pfaffian] at hpf
  rw [mul_comm]
  exact (hA.isUnit_pfaffian hu).mul_left_cancel hpf.symm

/-- **Pfaffian of the inverse over a field**: if `A : Matrix (Fin (2 * m)) (Fin (2 * m)) K` is
alternating with `A.det ≠ 0`, then `(hA.inv _).pfaffian = (-1 : K) ^ m / hA.pfaffian`. -/
theorem IsAlternating.pfaffian_inv {m : ℕ} {K : Type*} [Field K]
    {A : Matrix (Fin (2 * m)) (Fin (2 * m)) K} (hA : A.IsAlternating) (hdet : A.det ≠ 0) :
    (hA.inv (isUnit_iff_ne_zero.mpr hdet)).pfaffian = (-1 : K) ^ m / hA.pfaffian := by
  have hpf_ne : hA.pfaffian ≠ 0 := fun h0 ↦ hdet <| by
    rw [← hA.pfaffian_sq_eq_det, h0]; simp
  exact eq_div_of_mul_eq hpf_ne (hA.pfaffian_inv_mul_pfaffian (isUnit_iff_ne_zero.mpr hdet))

end InversePfaffian

/-! ### 4. Block-matrix Schur complement Pfaffian factorizations -/

section SchurPfaffian

/-- **Schur complement Pfaffian factorization around the `(1,1)` block**: for alternating
`2p × 2p` matrix `A` with `IsUnit A.det`, alternating `2q × 2q` matrix `D`, and `2p × 2q` matrix
`B`, the reindexed `2(p + q) × 2(p + q)` alternating matrix `fromBlocks A B (-Bᵀ) D` has Pfaffian
`hA.pfaffian * (hA.add_transpose_mul_inv_mul hu hD B).pfaffian`. -/
theorem IsAlternating.pfaffian_fromBlocks_schur₁₁ {p q : ℕ} {R : Type*} [CommRing R]
    {A : Matrix (Fin (2 * p)) (Fin (2 * p)) R} (hA : A.IsAlternating) (hu : IsUnit A.det)
    {D : Matrix (Fin (2 * q)) (Fin (2 * q)) R} (hD : D.IsAlternating)
    (B : Matrix (Fin (2 * p)) (Fin (2 * q)) R) :
    ((hA.fromBlocks_skew hD B).reindex
      (finSumFinEquiv.trans (finCongr (Nat.mul_add 2 p q).symm))).pfaffian =
      hA.pfaffian * (hA.add_transpose_mul_inv_mul hu hD B).pfaffian := by
  let e : Fin (2 * p) ⊕ Fin (2 * q) ≃ Fin (2 * (p + q)) :=
    finSumFinEquiv.trans (finCongr (Nat.mul_add 2 p q).symm)
  let P0 : Matrix (Fin (2 * p) ⊕ Fin (2 * q)) (Fin (2 * p) ⊕ Fin (2 * q)) R :=
    blockUpperShear (-(A⁻¹ * B))
  let P : Matrix (Fin (2 * (p + q))) (Fin (2 * (p + q))) R := Matrix.reindex e e P0
  have hP_det : P.det = 1 := by rw [det_reindex_self, det_blockUpperShear]
  have hP0T : P0ᵀ = blockLowerShear (Bᵀ * A⁻¹) := by
    rw [transpose_blockUpperShear, transpose_neg, transpose_mul,
      (hA.inv hu).transpose_eq_neg, Matrix.mul_neg, neg_neg]
  have hC : (-Bᵀ) * A⁻¹ * A = -Bᵀ := nonsing_inv_mul_cancel_right A (-Bᵀ) hu
  have hB : A * A⁻¹ * B = B := by rw [mul_nonsing_inv A hu, Matrix.one_mul]
  have haitken : P0ᵀ * fromBlocks A B (-Bᵀ) D * P0 = fromBlocks A 0 0 (D + Bᵀ * A⁻¹ * B) := by
    rw [hP0T, show Bᵀ * A⁻¹ = -((-Bᵀ) * A⁻¹) by rw [Matrix.neg_mul, neg_neg]]
    simpa [genSchurComplement₁₁_def, Matrix.neg_mul, sub_eq_add_neg, neg_neg] using
      blockLowerShear_mul_fromBlocks_mul_blockUpperShear D hC hB
  have hcongr : Pᵀ * Matrix.reindex e e (fromBlocks A B (-Bᵀ) D) * P =
      Matrix.blockDiagEven A (D + Bᵀ * A⁻¹ * B) := by
    change (Matrix.reindex e e P0)ᵀ * Matrix.reindex e e _ * Matrix.reindex e e P0 = _
    rw [transpose_reindex, reindex_mul_self, reindex_mul_self, haitken, blockDiagEven_def]
  have hpf := ((hA.fromBlocks_skew hD B).reindex e).pfaffian_congr P
  rw [hP_det, one_mul,
    pfaffian_eq_of_eq _ (hA.blockDiagEven (hA.add_transpose_mul_inv_mul hu hD B))
      rfl (fun i j ↦ congrFun (congrFun hcongr i) j),
    hA.pfaffian_blockDiagEven (hA.add_transpose_mul_inv_mul hu hD B)] at hpf
  exact hpf.symm

/-- **Schur complement Pfaffian factorization around the `(2,2)` block**: for alternating
`2p × 2p` matrix `A`, alternating `2q × 2q` matrix `D` with `IsUnit D.det`, and `2p × 2q` matrix
`B`, the reindexed `2(p + q) × 2(p + q)` alternating matrix `fromBlocks A B (-Bᵀ) D` has Pfaffian
`hD.pfaffian * (hA.add_mul_inv_mul_transpose hD hu B).pfaffian`. -/
theorem IsAlternating.pfaffian_fromBlocks_schur₂₂ {p q : ℕ} {R : Type*} [CommRing R]
    {A : Matrix (Fin (2 * p)) (Fin (2 * p)) R} (hA : A.IsAlternating)
    {D : Matrix (Fin (2 * q)) (Fin (2 * q)) R} (hD : D.IsAlternating) (hu : IsUnit D.det)
    (B : Matrix (Fin (2 * p)) (Fin (2 * q)) R) :
    ((hA.fromBlocks_skew hD B).reindex
      (finSumFinEquiv.trans (finCongr (Nat.mul_add 2 p q).symm))).pfaffian =
      hD.pfaffian * (hA.add_mul_inv_mul_transpose hD hu B).pfaffian := by
  let e : Fin (2 * p) ⊕ Fin (2 * q) ≃ Fin (2 * (p + q)) :=
    finSumFinEquiv.trans (finCongr (Nat.mul_add 2 p q).symm)
  let Q0 : Matrix (Fin (2 * p) ⊕ Fin (2 * q)) (Fin (2 * p) ⊕ Fin (2 * q)) R :=
    blockLowerShear (D⁻¹ * Bᵀ)
  let Q : Matrix (Fin (2 * (p + q))) (Fin (2 * (p + q))) R := Matrix.reindex e e Q0
  have hQ_det : Q.det = 1 := by rw [det_reindex_self, det_blockLowerShear]
  have hQ0T : Q0ᵀ = blockUpperShear (-(B * D⁻¹)) := by
    rw [transpose_blockLowerShear, transpose_mul, transpose_transpose,
      (hD.inv hu).transpose_eq_neg, Matrix.mul_neg]
  have hB : B * D⁻¹ * D = B := nonsing_inv_mul_cancel_right D B hu
  have hC : D * D⁻¹ * (-Bᵀ) = -Bᵀ := by rw [mul_nonsing_inv D hu, Matrix.one_mul]
  have haitken : Q0ᵀ * fromBlocks A B (-Bᵀ) D * Q0 = fromBlocks (A + B * D⁻¹ * Bᵀ) 0 0 D := by
    rw [hQ0T, show Q0 = blockLowerShear (-(D⁻¹ * (-Bᵀ))) by simp [Q0, Matrix.mul_neg]]
    simpa [genSchurComplement₂₂_def, Matrix.mul_neg, sub_eq_add_neg, neg_neg] using
      blockUpperShear_mul_fromBlocks_mul_blockLowerShear A hB hC
  have hcongr : Qᵀ * Matrix.reindex e e (fromBlocks A B (-Bᵀ) D) * Q =
      Matrix.blockDiagEven (A + B * D⁻¹ * Bᵀ) D := by
    change (Matrix.reindex e e Q0)ᵀ * Matrix.reindex e e _ * Matrix.reindex e e Q0 = _
    rw [transpose_reindex, reindex_mul_self, reindex_mul_self, haitken, blockDiagEven_def]
  have hpf := ((hA.fromBlocks_skew hD B).reindex e).pfaffian_congr Q
  rw [hQ_det, one_mul,
    pfaffian_eq_of_eq _ ((hA.add_mul_inv_mul_transpose hD hu B).blockDiagEven hD) rfl
      (fun i j ↦ congrFun (congrFun hcongr i) j),
    (hA.add_mul_inv_mul_transpose hD hu B).pfaffian_blockDiagEven hD, mul_comm] at hpf
  exact hpf.symm

end SchurPfaffian

/-! ### 5. Laplace-type bordered Pfaffian expansion -/

section BorderedLaplace

private lemma neg_one_pow_add_two_mul {R : Type*} [Ring R] (a b : ℕ) :
    (-1 : R) ^ (a + 2 * b) = (-1 : R) ^ a := by
  rw [pow_add, pow_mul, neg_one_sq, one_pow, mul_one]

private lemma sum_fin_val_eq (k : ℕ) : ∑ a : Fin k, (a : ℕ) = k * (k - 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun x : ℕ ↦ x), Finset.sum_range_id]

private lemma card_filter_lt_fin {m : ℕ} (i : Fin m) :
    (Finset.univ.filter (fun x : Fin m ↦ x < i)).card = (i : ℕ) := by
  rw [show Finset.univ.filter (fun x : Fin m ↦ x < i) = Finset.Iio i by ext x; simp,
    Fin.card_Iio]

private lemma map_preimage_succAbove {m : ℕ} (I : Finset (Fin (m + 1))) {i : Fin (m + 1)}
    (hi : i ∉ I) :
    (I.preimage i.succAbove Fin.succAbove_right_injective.injOn).map i.succAboveEmb = I := by
  ext x; simp only [Finset.mem_map, Finset.mem_preimage]
  refine ⟨fun ⟨_, ha, h⟩ ↦ h ▸ ha, fun hx ↦ ?_⟩
  obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq (fun h : x = i ↦ hi (h ▸ hx))
  exact ⟨a, ha.symm ▸ hx, ha⟩

private lemma card_preimage_succAbove {m : ℕ} (I : Finset (Fin (m + 1))) {i : Fin (m + 1)}
    (hi : i ∉ I) :
    (I.preimage i.succAbove Fin.succAbove_right_injective.injOn).card = I.card := by
  rw [← Finset.card_map i.succAboveEmb, map_preimage_succAbove I hi]

private lemma orderEmb_compl_succAbove_eq {m n r : ℕ} (hm : m + 1 = n + 1 + 2 * r)
    (I : Set.powersetCard (Fin (m + 1)) (2 * r)) (pos : Fin (n + 1)) :
    let hIc := card_compl_finset (Set.powersetCard.card_eq I) hm
    let i : Fin (m + 1) := I.1ᶜ.orderEmbOfFin hIc pos
    let J : Finset (Fin m) := I.1.preimage i.succAbove Fin.succAbove_right_injective.injOn
    have hJ : J.card = 2 * r :=
      (card_preimage_succAbove I.1
        (Finset.mem_compl.mp (Finset.orderEmbOfFin_mem I.1ᶜ hIc pos))).trans
        (Set.powersetCard.card_eq I)
    ((I.1ᶜ.orderEmbOfFin hIc) ∘ pos.succAbove) =
      i.succAbove ∘ Jᶜ.orderEmbOfFin (card_compl_finset hJ (by omega)) := by
  intro hIc i J hJ
  have hIc' : (I.1ᶜ.erase i).card = n := by
    rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem I.1ᶜ hIc pos), hIc]; omega
  have hJc := card_compl_finset hJ (by omega : m = n + 2 * r)
  have hc : ((I.1ᶜ.orderEmbOfFin hIc) ∘ pos.succAbove) = ⇑((I.1ᶜ.erase i).orderEmbOfFin hIc') :=
    Finset.orderEmbOfFin_unique hIc'
      (fun a ↦ Finset.mem_erase.mpr
        ⟨fun heq ↦ Fin.succAbove_ne pos a ((I.1ᶜ.orderEmbOfFin hIc).injective heq),
         Finset.orderEmbOfFin_mem I.1ᶜ hIc (pos.succAbove a)⟩)
      ((I.1ᶜ.orderEmbOfFin hIc).strictMono.comp (Fin.strictMono_succAbove pos))
  have heq_set : Jᶜ.map i.succAboveEmb = I.1ᶜ.erase i := by
    ext x; simp only [Finset.mem_map, Finset.mem_compl, Finset.mem_preimage, Finset.mem_erase, J]
    refine ⟨fun ⟨a, ha, h⟩ ↦ h ▸ ⟨Fin.succAbove_ne i a, ha⟩, fun ⟨hxi, hx⟩ ↦ ?_⟩
    obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hxi
    exact ⟨a, ha.symm ▸ hx, ha⟩
  have hmono : StrictMono (i.succAbove ∘ ⇑(Jᶜ.orderEmbOfFin hJc)) :=
    (Fin.strictMono_succAbove i).comp (Jᶜ.orderEmbOfFin hJc).strictMono
  have hmem : ∀ a : Fin n, (i.succAbove ∘ ⇑(Jᶜ.orderEmbOfFin hJc)) a ∈ I.1ᶜ.erase i := fun a ↦ by
    rw [← heq_set]; exact Finset.mem_map.mpr ⟨_, Finset.orderEmbOfFin_mem Jᶜ hJc a, rfl⟩
  rw [hc, Finset.orderEmbOfFin_unique hIc' hmem hmono]

private lemma border_sign_parity_aux {m n r : ℕ} (hm : m + 1 = n + 1 + 2 * r)
    (I : Set.powersetCard (Fin (m + 1)) (2 * r)) (pos : Fin (n + 1)) :
    let hIc := card_compl_finset (Set.powersetCard.card_eq I) hm
    let i : Fin (m + 1) := I.1ᶜ.orderEmbOfFin hIc pos
    let J : Finset (Fin m) := I.1.preimage i.succAbove Fin.succAbove_right_injective.injOn
    ∃ a b : ℕ,
      ∑ x ∈ I.1, (x : ℕ) + (m + 1) * m / 2 + (pos : ℕ) + n + 2 * a =
        (i : ℕ) + ∑ y ∈ J, (y : ℕ) + m * (m - 1) / 2 + 2 * b := by
  intro hIc i J
  have hi_notMem : i ∉ I.1 := Finset.mem_compl.mp (Finset.orderEmbOfFin_mem I.1ᶜ hIc pos)
  have hmap : J.map i.succAboveEmb = I.1 := map_preimage_succAbove I.1 hi_notMem
  let kI := (I.1.filter (· < i)).card
  let gI := (I.1.filter (i < ·)).card
  have hkg : kI + gI = 2 * r := by
    have hpart : I.1.filter (· < i) ∪ I.1.filter (i < ·) = I.1 := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter]
      refine ⟨fun h ↦ h.elim And.left And.left, fun hx ↦ ?_⟩
      rcases lt_trichotomy x i with hlt | rfl | hgt
      · exact Or.inl ⟨hx, hlt⟩
      · exact absurd hx hi_notMem
      · exact Or.inr ⟨hx, hgt⟩
    have hdisj : Disjoint (I.1.filter (· < i)) (I.1.filter (i < ·)) :=
      Finset.disjoint_left.mpr fun _ h1 h2 ↦
        lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    rw [← Finset.card_union_of_disjoint hdisj, hpart, Set.powersetCard.card_eq I]
  have hpos_eq : kI + (pos : ℕ) = (i : ℕ) := by
    have hIc_lt : (I.1ᶜ.filter (· < i)).card = (pos : ℕ) := by
      let emb := I.1ᶜ.orderEmbOfFin hIc
      have hbij : (Finset.Iio pos).card = (I.1ᶜ.filter (· < emb pos)).card := by
        refine Finset.card_bij (fun a _ ↦ emb a)
          (fun a ha ↦ Finset.mem_filter.mpr
            ⟨Finset.orderEmbOfFin_mem I.1ᶜ hIc a, emb.lt_iff_lt.mpr (Finset.mem_Iio.mp ha)⟩)
          (fun _ _ _ _ h ↦ emb.injective h) (fun x hx ↦ ?_)
        have hx' := Finset.mem_filter.mp hx
        obtain ⟨a, rfl⟩ : x ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hx'.1
        exact ⟨a, Finset.mem_Iio.mpr (emb.lt_iff_lt.mp hx'.2), rfl⟩
      rw [← hbij, Fin.card_Iio]
    have hpart : I.1.filter (· < i) ∪ I.1ᶜ.filter (· < i) = Finset.univ.filter (· < i) := by
      ext x; by_cases hx : x ∈ I.1 <;> simp [hx]
    have hdisj : Disjoint (I.1.filter (· < i)) (I.1ᶜ.filter (· < i)) :=
      Finset.disjoint_left.mpr fun _ h1 h2 ↦
        (Finset.mem_compl.mp (Finset.mem_filter.mp h2).1) (Finset.mem_filter.mp h1).1
    dsimp [kI]; rw [← hIc_lt, ← Finset.card_union_of_disjoint hdisj, hpart, card_filter_lt_fin]
  have hsumI : ∑ x ∈ I.1, (x : ℕ) = ∑ y ∈ J, (y : ℕ) + gI := by
    rw [← hmap, Finset.sum_map]
    have hsplit : ∑ y ∈ J, ((i.succAbove y : Fin (m + 1)) : ℕ) =
        ∑ y ∈ J, ((y : ℕ) + if (i : ℕ) ≤ (y : ℕ) then 1 else 0) := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hy : y.castSucc < i
      · rw [Fin.succAbove_of_castSucc_lt i y hy]
        have hlt : (y : ℕ) < (i : ℕ) := hy; simp [hlt.not_ge]
      · rw [Fin.succAbove_of_le_castSucc i y (not_lt.mp hy)]
        have hle : (i : ℕ) ≤ (y : ℕ) := not_lt.mp hy; simp [hle]
    have hg_eq : gI = ∑ y ∈ J, if (i : ℕ) ≤ (y : ℕ) then 1 else 0 := by
      have hfilt : (J.filter (fun y : Fin m ↦ (i : ℕ) ≤ (y : ℕ))).map i.succAboveEmb =
          I.1.filter (i < ·) := by
        ext x; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_preimage, J]
        constructor
        · rintro ⟨y, ⟨hy, hle⟩, rfl⟩; refine ⟨hy, ?_⟩
          change i < i.succAbove y; rw [Fin.succAbove_of_le_castSucc i y hle]
          exact Fin.lt_def.mpr (by simp; omega)
        · rintro ⟨hxI, hix⟩
          obtain ⟨y, hy_eq⟩ := Fin.exists_succAbove_eq hix.ne'; subst hy_eq
          have hle : (i : ℕ) ≤ (y : ℕ) := by
            by_contra hlt; have hy_lt : y.castSucc < i := Fin.lt_def.mpr (not_le.mp hlt)
            rw [Fin.succAbove_of_castSucc_lt i y hy_lt] at hix; exact lt_asymm hix hy_lt
          exact ⟨y, ⟨hxI, hle⟩, rfl⟩
      rw [show gI = (I.1.filter (i < ·)).card from rfl, ← hfilt, Finset.card_map,
        Finset.card_filter]
    change ∑ y ∈ J, ((i.succAbove y : Fin (m + 1)) : ℕ) = _
    rw [hsplit, Finset.sum_add_distrib, ← hg_eq]
  have htri : (m + 1) * m / 2 = m * (m - 1) / 2 + m := by
    rcases m with _ | m'
    · simp
    · refine Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) ?_
      have h1 := Nat.mul_div_cancel' (Nat.even_mul_pred_self (m' + 1)).two_dvd
      have h2 := Nat.mul_div_cancel' (Nat.even_mul_pred_self (m' + 1 + 1)).two_dvd
      simp only [Nat.add_sub_cancel] at h1 h2 ⊢; rw [Nat.mul_add 2, h2, h1]; ring
  refine ⟨kI, n + 2 * r, ?_⟩; omega

private lemma pfaffian_fromBlocks_border_aux :
    ∀ (n : ℕ) {m k r : ℕ} {R : Type*} [CommRing R]
      (hmn : m + n = 2 * k) (hn : n ≤ m) (hr : m - n = 2 * r)
      {Z : Matrix (Fin m) (Fin m) R} (hZ : Z.IsAlternating) (W : Matrix (Fin m) (Fin n) R),
      ((hZ.fromBlocks_skew isAlternating_zero W).reindex
        (finSumFinEquiv.trans (finCongr hmn))).pfaffian =
        ∑ I : Set.powersetCard (Fin m) (2 * r),
          (-1 : R) ^ (∑ i ∈ I.1, (i : ℕ) + m * (m - 1) / 2) *
            Z.principalSubPfaffian ⟨I.1, even_powersetCard I⟩ *
            (W.submatrix (I.1ᶜ.orderEmbOfFin
              (card_compl_finset (Set.powersetCard.card_eq I) (by omega))) id).det
  | 0, m, k, r, R, _, hmn, hn, hr, Z, hZ, W => by
    have hm : m = 2 * k := by omega
    have hrk : r = k := by omega
    subst hm hrk
    let e : Fin (2 * r) ⊕ Fin 0 ≃ Fin (2 * r) := finSumFinEquiv.trans (finCongr hmn)
    have hM_eq : Matrix.reindex e e (fromBlocks Z W (-Wᵀ) 0) = Z := by
      ext i j; rw [reindex_apply, submatrix_apply, finSumCongr_symm_of_lt hmn i (by omega),
        finSumCongr_symm_of_lt hmn j (by omega), fromBlocks_apply₁₁]
    rw [IsAlternating.pfaffian_eq_of_eq _ hZ rfl (fun i j ↦ congrFun (congrFun hM_eq i) j)]
    let I0 : Set.powersetCard (Fin (2 * r)) (2 * r) :=
      ⟨Finset.univ, Set.powersetCard.mem_iff.mpr (by simp)⟩
    have huniq : ∀ I : Set.powersetCard (Fin (2 * r)) (2 * r), I = I0 := fun I ↦
      Subtype.ext
        (Finset.eq_univ_of_card I.1 (by rw [Set.powersetCard.card_eq I, Fintype.card_fin]))
    rw [Finset.sum_eq_single I0]
    · have hsum_univ : ∑ i ∈ I0.1, (i : ℕ) = (2 * r) * (2 * r - 1) / 2 := by
        simp [I0, sum_fin_val_eq]
      have hdet1 : (W.submatrix (I0.1ᶜ.orderEmbOfFin
          (card_compl_finset (Set.powersetCard.card_eq I0) (by omega))) id).det = 1 :=
        det_eq_one_of_card_eq_zero (by simp)
      have hpf : Z.principalSubPfaffian ⟨I0.1, even_powersetCard I0⟩ = hZ.pfaffian := by
        rw [show (⟨I0.1, even_powersetCard I0⟩ : EvenFinset (2 * r)) = EvenFinset.univ from
            Subtype.ext rfl, principalSubPfaffian_univ,
          ← PaperLib.Matrix.IsAlternating.pfaffian_eq_pfaffian hZ]
      rw [hsum_univ, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul, hdet1, mul_one, hpf]
    · intro I _ hne; exact absurd (huniq I) hne
    · intro h; exact absurd (Finset.mem_univ I0) h
  | n + 1, m, k, r, R, _, hmn, hn, hr, Z, hZ, W => by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    let e : Fin (m' + 1) ⊕ Fin (n + 1) ≃ Fin (2 * (k' + 1)) := finSumFinEquiv.trans (finCongr hmn)
    let M : Matrix (Fin (2 * (k' + 1))) (Fin (2 * (k' + 1))) R :=
      Matrix.reindex e e (fromBlocks Z W (-Wᵀ) 0)
    have hM_alt : M.IsAlternating := (hZ.fromBlocks_skew isAlternating_zero W).reindex e
    let p : Fin (2 * (k' + 1)) := Fin.last (2 * k' + 1)
    let σ : Equiv.Perm (Fin (2 * (k' + 1))) := p.cycleRange.symm
    have hperm := pfaffian_submatrix_perm_of_isAlt hM_alt.transpose_eq_neg hM_alt.diag_eq_zero σ
    have hsign : ((Equiv.Perm.sign σ : ℤ) : R) = -1 := by
      rw [show Equiv.Perm.sign σ = (-1 : ℤˣ) ^ (p : ℕ) by
        rw [Equiv.Perm.sign_symm, Fin.sign_cycleRange]]
      simp [p, Odd.neg_one_pow ⟨k', rfl⟩]
    rw [hsign, neg_one_mul] at hperm
    have hM_pf : hM_alt.pfaffian = -(hM_alt.submatrix σ).pfaffian := by
      rw [PaperLib.Matrix.IsAlternating.pfaffian_eq_pfaffian hM_alt,
        PaperLib.Matrix.IsAlternating.pfaffian_eq_pfaffian (hM_alt.submatrix σ), hperm, neg_neg]
    rw [show ((hZ.fromBlocks_skew isAlternating_zero W).reindex e).pfaffian = hM_alt.pfaffian from
      rfl, hM_pf, (hM_alt.submatrix σ).pfaffian_succ, ← Finset.sum_neg_distrib]
    let emb : Fin (m' + 1) → Fin (2 * k' + 1) := fun i ↦ ⟨i.1, by omega⟩
    have hemb : Function.Injective emb := fun _ _ h ↦ Fin.ext (Fin.mk.inj_iff.mp h)
    have hep : e.symm p = Sum.inr (Fin.last n) := by
      apply e.injective; apply Fin.ext; simp [e, p]; omega
    have hsum_emb :
        (∑ j : Fin (2 * k' + 1), -((-1 : R) ^ (j : ℕ) *
          (M.submatrix σ σ) 0 (Fin.cast (by omega) j.succ) *
          ((hM_alt.submatrix σ).submatrix (fun a : Fin (2 * k') ↦
            Fin.cast (by omega) (j.succAbove a).succ)).pfaffian)) =
          ∑ i : Fin (m' + 1), (-1 : R) ^ (i : ℕ) * W i (Fin.last n) *
            ((hM_alt.submatrix σ).submatrix (fun a : Fin (2 * k') ↦
              Fin.cast (by omega) ((emb i).succAbove a).succ)).pfaffian := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb)),
        Finset.sum_image (fun _ _ _ _ h ↦ hemb h)]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        have h0 : (M.submatrix σ σ) 0 (Fin.cast (by omega) (emb i).succ) = -W i (Fin.last n) := by
          rw [submatrix_apply]
          change M (σ 0) (σ (Fin.cast (by omega) (emb i).succ)) = -W i (Fin.last n)
          have hσi : σ (Fin.cast (by omega) (emb i).succ) = (emb i).castSucc := by
            change p.cycleRange.symm (emb i).succ = _
            rw [Fin.cycleRange_symm_succ,
              Fin.succAbove_of_castSucc_lt p (emb i) (Fin.castSucc_lt_last _)]
          have hei : e.symm (emb i).castSucc = Sum.inl i := by
            apply e.injective; apply Fin.ext; simp [e, emb]
          rw [Fin.cycleRange_symm_zero, hσi]
          change fromBlocks Z W (-Wᵀ) 0 (e.symm p) (e.symm (emb i).castSucc) = -W i (Fin.last n)
          rw [hep, hei, fromBlocks_apply₂₁, Matrix.neg_apply, transpose_apply]
        rw [h0]; change -((-1 : R) ^ ((emb i : Fin (2 * k' + 1)) : ℕ) * -W i (Fin.last n) * _) = _
        have hiv : ((emb i : Fin (2 * k' + 1)) : ℕ) = (i : ℕ) := rfl
        rw [hiv]; ring
      · intro j _ hj
        have hge : m' + 1 ≤ (j : ℕ) := by
          by_contra hlt
          exact hj (Finset.mem_image.mpr ⟨⟨j.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        have h0 : (M.submatrix σ σ) 0 (Fin.cast (by omega) j.succ) = 0 := by
          rw [submatrix_apply]
          change M (σ 0) (σ (Fin.cast (by omega) j.succ)) = 0
          have hσj : σ (Fin.cast (by omega) j.succ) = j.castSucc := by
            change p.cycleRange.symm j.succ = _
            rw [Fin.cycleRange_symm_succ,
              Fin.succAbove_of_castSucc_lt p j (Fin.castSucc_lt_last _)]
          have hej : e.symm j.castSucc = Sum.inr ⟨(j : ℕ) - (m' + 1), by omega⟩ := by
            apply e.injective; apply Fin.ext; simp [e]; omega
          rw [Fin.cycleRange_symm_zero, hσj]
          change fromBlocks Z W (-Wᵀ) 0 (e.symm p) (e.symm j.castSucc) = 0
          rw [hep, hej, fromBlocks_apply₂₂]; rfl
        rw [h0, mul_zero, zero_mul, neg_zero]
    rw [hsum_emb]
    have hsub_eq (i : Fin (m' + 1)) :
        ((hM_alt.submatrix σ).submatrix (fun a : Fin (2 * k') ↦
          Fin.cast (by omega) ((emb i).succAbove a).succ)).pfaffian =
          (((hZ.submatrix i.succAbove).fromBlocks_skew isAlternating_zero
              (W.submatrix i.succAbove Fin.castSucc)).reindex
            (finSumFinEquiv.trans (finCongr (show m' + n = 2 * k' by omega)))).pfaffian := by
      refine IsAlternating.pfaffian_eq_of_eq _ _ rfl fun a b ↦ ?_
      let e' : Fin m' ⊕ Fin n ≃ Fin (2 * k') :=
        finSumFinEquiv.trans (finCongr (show m' + n = 2 * k' by omega))
      have hidx (x : Fin (2 * k')) :
          e.symm (σ (Fin.cast (by omega) ((emb i).succAbove x).succ)) =
            Sum.map i.succAbove Fin.castSucc (e'.symm x) := by
        have hσx : σ (Fin.cast (by omega) ((emb i).succAbove x).succ) =
            ((emb i).succAbove x).castSucc := by
          change p.cycleRange.symm ((emb i).succAbove x).succ = _
          rw [Fin.cycleRange_symm_succ,
            Fin.succAbove_of_castSucc_lt p _ (Fin.castSucc_lt_last _)]
        rw [hσx]; obtain ⟨u | u, hu⟩ := e'.surjective x <;> subst hu
        · have hxu : (e' (Sum.inl u) : ℕ) = (u : ℕ) := by simp [e']
          have hval : (((emb i).succAbove (e' (Sum.inl u)) : Fin (2 * k' + 1)) : ℕ) =
              (i.succAbove u : ℕ) := by
            by_cases hui : (u : ℕ) < (i : ℕ)
            · have h1 : (e' (Sum.inl u)).castSucc < emb i := by
                rw [Fin.lt_def, Fin.val_castSucc, hxu]; exact hui
              rw [Fin.succAbove_of_castSucc_lt _ _ h1,
                Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by simp [hui]))]; exact hxu
            · have h1 : emb i ≤ (e' (Sum.inl u)).castSucc := by
                rw [Fin.le_def, Fin.val_castSucc, hxu]; exact not_lt.mp hui
              rw [Fin.succAbove_of_le_castSucc _ _ h1,
                Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp [not_lt.mp hui]))]
              simp [hxu]
          rw [e'.symm_apply_apply, Sum.map_inl]; apply e.injective; apply Fin.ext
          simp only [e, Equiv.apply_symm_apply, Equiv.trans_apply, finCongr_apply,
            finSumFinEquiv_apply_left, Fin.val_cast, Fin.val_castAdd, Fin.val_castSucc, hval]
        · have hxu : (e' (Sum.inr u) : ℕ) = m' + (u : ℕ) := by simp [e']
          have hge : emb i ≤ (e' (Sum.inr u)).castSucc := by
            rw [Fin.le_def, Fin.val_castSucc, hxu]
            change (i : ℕ) ≤ m' + (u : ℕ); have := i.isLt; omega
          have hval : (((emb i).succAbove (e' (Sum.inr u)) : Fin (2 * k' + 1)) : ℕ) =
              (m' + 1) + (u : ℕ) := by
            rw [Fin.succAbove_of_le_castSucc _ _ hge, Fin.val_succ, hxu]; omega
          rw [e'.symm_apply_apply, Sum.map_inr]; apply e.injective; apply Fin.ext
          simp only [e, Equiv.apply_symm_apply, Equiv.trans_apply, finCongr_apply,
            finSumFinEquiv_apply_right, Fin.val_cast, Fin.val_natAdd, Fin.val_castSucc, hval]
      simp only [submatrix_apply, reindex_apply, M]
      change fromBlocks Z W (-Wᵀ) 0 (e.symm (σ _)) (e.symm (σ _)) =
        fromBlocks (Z.submatrix i.succAbove i.succAbove)
          (W.submatrix i.succAbove Fin.castSucc) (-(W.submatrix i.succAbove Fin.castSucc)ᵀ) 0
          (e'.symm a) (e'.symm b)
      rw [hidx a, hidx b]
      rcases e'.symm a with x | x <;> rcases e'.symm b with y | y <;> simp
    have hsum_ih :
        (∑ i : Fin (m' + 1), (-1 : R) ^ (i : ℕ) * W i (Fin.last n) *
          ((hM_alt.submatrix σ).submatrix (fun a : Fin (2 * k') ↦
            Fin.cast (by omega) ((emb i).succAbove a).succ)).pfaffian) =
          ∑ i : Fin (m' + 1), ∑ J : Set.powersetCard (Fin m') (2 * r),
            (-1 : R) ^ (i : ℕ) * W i (Fin.last n) *
              ((-1 : R) ^ (∑ y ∈ J.1, (y : ℕ) + m' * (m' - 1) / 2) *
                (Z.submatrix i.succAbove i.succAbove).principalSubPfaffian
                  ⟨J.1, even_powersetCard J⟩ *
                ((W.submatrix i.succAbove Fin.castSucc).submatrix
                  (J.1ᶜ.orderEmbOfFin (card_compl_finset (Set.powersetCard.card_eq J) (by omega)))
                  id).det) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hsub_eq i, pfaffian_fromBlocks_border_aux n (m := m') (k := k') (r := r) (by omega)
        (by omega) (by omega) (hZ.submatrix i.succAbove) (W.submatrix i.succAbove Fin.castSucc),
        Finset.mul_sum]
    rw [hsum_ih, ← Finset.sum_product']
    let cEmb (I : Set.powersetCard (Fin (m' + 1)) (2 * r)) : Fin (n + 1) ↪o Fin (m' + 1) :=
      I.1ᶜ.orderEmbOfFin (card_compl_finset (Set.powersetCard.card_eq I) (by omega))
    have hrhs_expand :
        (∑ I : Set.powersetCard (Fin (m' + 1)) (2 * r),
          (-1 : R) ^ (∑ i ∈ I.1, (i : ℕ) + (m' + 1) * m' / 2) *
            Z.principalSubPfaffian ⟨I.1, even_powersetCard I⟩ * (W.submatrix (cEmb I) id).det) =
          ∑ p : Σ _ : Set.powersetCard (Fin (m' + 1)) (2 * r), Fin (n + 1),
            (-1 : R) ^ (∑ i ∈ p.1.1, (i : ℕ) + (m' + 1) * m' / 2) *
              Z.principalSubPfaffian ⟨p.1.1, even_powersetCard p.1⟩ *
              ((-1 : R) ^ ((p.2 : ℕ) + n) * W (cEmb p.1 p.2) (Fin.last n) *
                (W.submatrix (cEmb p.1 ∘ p.2.succAbove) Fin.castSucc).det) := by
      refine Eq.trans ?_ (Fintype.sum_sigma _).symm
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      rw [det_succ_column (W.submatrix (cEmb I) id) (Fin.last n), Finset.mul_sum]
      refine Finset.sum_congr rfl fun pos _ ↦ ?_
      simp only [Fin.val_last, submatrix_apply, id_eq, Fin.succAbove_last, submatrix_submatrix,
        Function.id_comp]
    simp only [Nat.add_sub_cancel]; rw [hrhs_expand]; symm
    refine Finset.sum_bij
      (fun (q : Σ _ : Set.powersetCard (Fin (m' + 1)) (2 * r), Fin (n + 1)) _ ↦
        let i := cEmb q.1 q.2
        let J : Finset (Fin m') := q.1.1.preimage i.succAbove Fin.succAbove_right_injective.injOn
        have hJ : J ∈ Set.powersetCard (Fin m') (2 * r) := Set.powersetCard.mem_iff.mpr <|
          (card_preimage_succAbove q.1.1
            (Finset.mem_compl.mp (Finset.orderEmbOfFin_mem q.1.1ᶜ _ q.2))).trans
            (Set.powersetCard.card_eq q.1)
        (i, ⟨J, hJ⟩))
      (fun _ _ ↦ Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩) ?_ ?_ ?_
    · rintro ⟨I₁, pos₁⟩ _ ⟨I₂, pos₂⟩ _ heq
      dsimp only at heq; obtain ⟨hi_eq, hJ_eq⟩ := Prod.mk.inj heq
      have hI_eq : I₁ = I₂ := by
        apply Subtype.ext
        have hc₁ := card_compl_finset (Set.powersetCard.card_eq I₁)
          (by omega : m' + 1 = n + 1 + 2 * r)
        have hc₂ := card_compl_finset (Set.powersetCard.card_eq I₂)
          (by omega : m' + 1 = n + 1 + 2 * r)
        have hi₁ := Finset.mem_compl.mp (Finset.orderEmbOfFin_mem I₁.1ᶜ hc₁ pos₁)
        have hi₂ := Finset.mem_compl.mp (Finset.orderEmbOfFin_mem I₂.1ᶜ hc₂ pos₂)
        have hJ' : I₁.1.preimage (cEmb I₁ pos₁).succAbove Fin.succAbove_right_injective.injOn =
            I₂.1.preimage (cEmb I₂ pos₂).succAbove Fin.succAbove_right_injective.injOn :=
          Subtype.ext_iff.mp hJ_eq
        rw [← map_preimage_succAbove I₁.1 hi₁, ← map_preimage_succAbove I₂.1 hi₂, hJ', hi_eq]
      subst hI_eq; obtain rfl : pos₁ = pos₂ := (cEmb I₁).injective hi_eq; rfl
    · rintro ⟨i, J⟩ _
      let I : Set.powersetCard (Fin (m' + 1)) (2 * r) := ⟨J.1.map i.succAboveEmb,
        Set.powersetCard.mem_iff.mpr (by rw [Finset.card_map, Set.powersetCard.card_eq J])⟩
      have hiIc : i ∈ I.1ᶜ := by rw [Finset.mem_compl]; simp [I, Fin.succAbove_ne]
      obtain ⟨pos, hpos⟩ : i ∈ Set.range (cEmb I) := by
        rw [Finset.range_orderEmbOfFin]; exact hiIc
      refine ⟨⟨I, pos⟩, Finset.mem_univ _, ?_⟩
      ext : 1
      · exact hpos
      · apply Subtype.ext; ext x; rw [Finset.mem_preimage, hpos]; simp only [I, Finset.mem_map]
        exact ⟨fun ⟨a, ha, h⟩ ↦ Fin.succAbove_right_injective h ▸ ha, fun hx ↦ ⟨x, hx, rfl⟩⟩
    · rintro ⟨I, pos⟩ _
      dsimp only; set c := cEmb I; set i := c pos
      set J : Finset (Fin m') := I.1.preimage i.succAbove Fin.succAbove_right_injective.injOn
      have hJ : J.card = 2 * r :=
        (card_preimage_succAbove I.1
          (Finset.mem_compl.mp (Finset.orderEmbOfFin_mem I.1ᶜ _ pos))).trans
          (Set.powersetCard.card_eq I)
      have hsub_pf :
          (Z.submatrix i.succAbove i.succAbove).principalSubPfaffian ⟨J, ⟨r, by omega⟩⟩ =
            Z.principalSubPfaffian ⟨I.1, even_powersetCard I⟩ := by
        rw [principalSubPfaffian_eq_of_strictMono (Z.submatrix i.succAbove i.succAbove) _
            (J.orderEmbOfFin hJ).strictMono (fun a ↦ Finset.orderEmbOfFin_mem J hJ a) hJ,
          principalSubPfaffian_eq_of_strictMono Z _
            ((Fin.strictMono_succAbove i).comp (J.orderEmbOfFin hJ).strictMono)
            (fun a ↦ show i.succAbove (J.orderEmbOfFin hJ a) ∈ I.1 from
              (Finset.mem_preimage (s := I.1) (f := i.succAbove)).mp
                (Finset.orderEmbOfFin_mem J hJ a))
            (Set.powersetCard.card_eq I)]
        rfl
      have hdet_eq :
          ((W.submatrix i.succAbove Fin.castSucc).submatrix
              (Jᶜ.orderEmbOfFin (card_compl_finset hJ (by omega))) id).det =
            (W.submatrix (c ∘ pos.succAbove) Fin.castSucc).det := by
        congr 1; ext a b; simp only [submatrix_apply, id_eq, Function.comp_apply]
        rw [show i.succAbove (Jᶜ.orderEmbOfFin _ a) = c (pos.succAbove a) from
          congrFun (orderEmb_compl_succAbove_eq (by omega) I pos).symm a]
      obtain ⟨a, b, hpar⟩ := border_sign_parity_aux (by omega) I pos
      have hpar' : (∑ x ∈ I.1, (x : ℕ) + (m' + 1) * m' / 2) + ((pos : ℕ) + n) + 2 * a =
          (i : ℕ) + (∑ y ∈ J, (y : ℕ) + m' * (m' - 1) / 2) + 2 * b := by
        dsimp only [i, c, cEmb, J] at hpar ⊢; simpa only [add_assoc] using hpar
      have hsign_eq :
          (-1 : R) ^ (∑ x ∈ I.1, (x : ℕ) + (m' + 1) * m' / 2) * (-1 : R) ^ ((pos : ℕ) + n) =
            (-1 : R) ^ (i : ℕ) * (-1 : R) ^ (∑ y ∈ J, (y : ℕ) + m' * (m' - 1) / 2) := by
        rw [← pow_add, ← pow_add,
          ← neg_one_pow_add_two_mul
            (∑ x ∈ I.1, (x : ℕ) + (m' + 1) * m' / 2 + ((pos : ℕ) + n)) a,
          ← neg_one_pow_add_two_mul ((i : ℕ) + (∑ y ∈ J, (y : ℕ) + m' * (m' - 1) / 2)) b, hpar']
      rw [hsub_pf, hdet_eq]
      calc (-1 : R) ^ (∑ x ∈ I.1, (x : ℕ) + (m' + 1) * m' / 2) *
              Z.principalSubPfaffian ⟨I.1, even_powersetCard I⟩ *
              ((-1 : R) ^ ((pos : ℕ) + n) * W i (Fin.last n) *
                (W.submatrix (c ∘ pos.succAbove) Fin.castSucc).det)
          = ((-1 : R) ^ (∑ x ∈ I.1, (x : ℕ) + (m' + 1) * m' / 2) * (-1 : R) ^ ((pos : ℕ) + n)) *
              W i (Fin.last n) * (Z.principalSubPfaffian ⟨I.1, even_powersetCard I⟩ *
                (W.submatrix (c ∘ pos.succAbove) Fin.castSucc).det) := by ring
        _ = (-1 : R) ^ (i : ℕ) * W i (Fin.last n) *
              ((-1 : R) ^ (∑ y ∈ J, (y : ℕ) + m' * (m' - 1) / 2) *
                Z.principalSubPfaffian ⟨I.1, even_powersetCard I⟩ *
                (W.submatrix (c ∘ pos.succAbove) Fin.castSucc).det) := by rw [hsign_eq]; ring

/-- **Laplace-type Pfaffian expansion for bordered alternating matrices (Okada)**: for `n ≤ m`
with `m + n = 2 * k` and `m - n = 2 * r`, an alternating `m × m` matrix `Z`, and an `m × n`
matrix `W`, the Pfaffian of `fromBlocks Z W (-Wᵀ) 0` (reindexed to `Fin (2 * k)`) expands as
`∑ I : Set.powersetCard (Fin m) (2 * r),`
`(-1) ^ (∑ i ∈ I, i + m * (m - 1) / 2) * Z.principalSubPfaffian I * det(W[Iᶜ, :])`. -/
theorem IsAlternating.pfaffian_fromBlocks_border {m n k r : ℕ} {R : Type*} [CommRing R]
    (hmn : m + n = 2 * k) (hn : n ≤ m) (hr : m - n = 2 * r)
    {Z : Matrix (Fin m) (Fin m) R} (hZ : Z.IsAlternating) (W : Matrix (Fin m) (Fin n) R) :
    ((hZ.fromBlocks_skew isAlternating_zero W).reindex
      (finSumFinEquiv.trans (finCongr hmn))).pfaffian =
      ∑ I : Set.powersetCard (Fin m) (2 * r),
        (-1 : R) ^ (∑ i ∈ I.1, (i : ℕ) + m * (m - 1) / 2) *
          Z.principalSubPfaffian ⟨I.1, ⟨r, by rw [Set.powersetCard.card_eq I, two_mul]⟩⟩ *
          (W.submatrix (I.1ᶜ.orderEmbOfFin
            (by rw [Finset.card_compl, Fintype.card_fin, Set.powersetCard.card_eq I]; omega))
            id).det :=
  pfaffian_fromBlocks_border_aux n hmn hn hr hZ W

end BorderedLaplace

/-! ### 6. Cauchy–Binet-type Pfaffian minor summation -/

section CauchyBinetPfaffian

private lemma cycleRange_symm_cast {n₁ n₂ : ℕ} (h : n₁ = n₂) (q : Fin n₁) (u : Fin n₂) :
    ((Fin.cast h q).cycleRange.symm u : ℕ) = (q.cycleRange.symm (Fin.cast h.symm u) : ℕ) := by
  subst h; rfl

private lemma removeNth_erase_orderEmb_eq {n k : ℕ}
    (I : Set.powersetCard (Fin n) (k + 1)) (q : Fin (k + 1)) :
    q.removeNth (I.1.orderEmbOfFin (Set.powersetCard.card_eq I)) =
      (I.1.erase (I.1.orderEmbOfFin (Set.powersetCard.card_eq I) q)).orderEmbOfFin
        (card_erase_orderEmb I q) := by
  refine Finset.orderEmbOfFin_unique _ (fun j ↦ ?_) ?_
  · exact Finset.mem_erase.mpr
      ⟨fun h ↦ Fin.succAbove_ne q j ((I.1.orderEmbOfFin _).injective h),
       Finset.orderEmbOfFin_mem I.1 _ (q.succAbove j)⟩
  · exact (I.1.orderEmbOfFin _).strictMono.comp (Fin.strictMono_succAbove q)

private lemma cons_erase_orderEmb_eq {n k : ℕ}
    (I : Set.powersetCard (Fin n) (k + 1)) (q : Fin (k + 1)) :
    Fin.cons (I.1.orderEmbOfFin (Set.powersetCard.card_eq I) q)
        ((I.1.erase (I.1.orderEmbOfFin (Set.powersetCard.card_eq I) q)).orderEmbOfFin
          (card_erase_orderEmb I q)) =
      (I.1.orderEmbOfFin (Set.powersetCard.card_eq I)) ∘ q.cycleRange.symm := by
  rw [← removeNth_erase_orderEmb_eq I q]
  exact Fin.cons_removeNth_eq_comp_cycleRange_symm
    (I.1.orderEmbOfFin (Set.powersetCard.card_eq I)) q

private lemma sum_filter_powersetCard_eq_sigma {n k : ℕ} {R : Type*} [AddCommMonoid R]
    (f : Set.powersetCard (Fin n) k → Fin n → R) :
    (∑ x ∈ (Finset.univ : Finset (Set.powersetCard (Fin n) k × Fin n)).filter
        (fun x ↦ x.2 ∉ x.1.1), f x.1 x.2) =
      ∑ p : Σ _ : Set.powersetCard (Fin n) (k + 1), Fin (k + 1),
        let b := p.1.1.orderEmbOfFin (Set.powersetCard.card_eq p.1) p.2
        f ⟨p.1.1.erase b, Set.powersetCard.mem_iff.mpr (card_erase_orderEmb p.1 p.2)⟩ b := by
  symm
  refine Finset.sum_bij
    (fun (p : Σ _ : Set.powersetCard (Fin n) (k + 1), Fin (k + 1)) _ ↦
      (⟨p.1.1.erase (p.1.1.orderEmbOfFin (Set.powersetCard.card_eq p.1) p.2),
        Set.powersetCard.mem_iff.mpr (card_erase_orderEmb p.1 p.2)⟩,
        p.1.1.orderEmbOfFin (Set.powersetCard.card_eq p.1) p.2))
    (fun p _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase _ _⟩)
    ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨T₁, q₁⟩ _ ⟨T₂, q₂⟩ _ heq
    dsimp only at heq; obtain ⟨hJ, hb⟩ := Prod.mk.inj heq
    have hJ' : T₁.1.erase (T₁.1.orderEmbOfFin (Set.powersetCard.card_eq T₁) q₁) =
        T₂.1.erase (T₂.1.orderEmbOfFin (Set.powersetCard.card_eq T₂) q₂) :=
      congrArg Subtype.val hJ
    have hT : T₁ = T₂ := by
      apply Subtype.ext
      have h1 := Finset.insert_erase
        (Finset.orderEmbOfFin_mem T₁.1 (Set.powersetCard.card_eq T₁) q₁)
      have h2 := Finset.insert_erase
        (Finset.orderEmbOfFin_mem T₂.1 (Set.powersetCard.card_eq T₂) q₂)
      rw [← h1, ← h2, hJ', hb]
    subst hT; obtain rfl : q₁ = q₂ := (T₁.1.orderEmbOfFin _).injective hb; rfl
  · rintro ⟨J, b⟩ hJb
    have hb : b ∉ J.1 := (Finset.mem_filter.mp hJb).2
    let T : Set.powersetCard (Fin n) (k + 1) := ⟨insert b J.1,
      Set.powersetCard.mem_iff.mpr (by rw [Finset.card_insert_of_notMem hb,
        Set.powersetCard.card_eq J])⟩
    obtain ⟨q, hq⟩ : b ∈ Set.range (T.1.orderEmbOfFin (Set.powersetCard.card_eq T)) := by
      rw [Finset.range_orderEmbOfFin]; exact Finset.mem_insert_self b J.1
    refine ⟨⟨T, q⟩, Finset.mem_univ _, ?_⟩
    ext : 1
    · apply Subtype.ext; simp [T, hq, Finset.erase_insert hb]
    · exact hq

private lemma pfaffian_mul_transpose_mul_aux :
    ∀ (m : ℕ) {n : ℕ} {R : Type*} [CommRing R]
      {Z : Matrix (Fin n) (Fin n) R} (hZ : Z.IsAlternating)
      (W : Matrix (Fin (2 * m)) (Fin n) R),
      (hZ.congr Wᵀ).pfaffian =
        ∑ I : Set.powersetCard (Fin n) (2 * m),
          Z.principalSubPfaffian ⟨I.1, even_powersetCard I⟩ *
            (W.submatrix id (I.1.orderEmbOfFin (Set.powersetCard.card_eq I))).det
  | 0, n, R, _, Z, hZ, W => by
    rw [IsAlternating.pfaffian_zero]
    let I0 : Set.powersetCard (Fin n) (2 * 0) := ⟨∅, Set.powersetCard.mem_iff.mpr rfl⟩
    rw [Finset.sum_eq_single I0]
    · rw [show (⟨I0.1, even_powersetCard I0⟩ : EvenFinset n) = EvenFinset.empty from
          Subtype.ext rfl,
        principalSubPfaffian_empty, det_eq_one_of_card_eq_zero (by simp), mul_one]
    · intro I _ hne
      exact absurd (Subtype.ext (Finset.card_eq_zero.mp (Set.powersetCard.card_eq I))) hne
    · intro h; exact absurd (Finset.mem_univ I0) h
  | m + 1, n, R, _, Z, hZ, W => by
    rw [(hZ.congr Wᵀ).pfaffian_succ]
    have hterm (k : Fin (2 * m + 1)) :
        ((hZ.congr Wᵀ).submatrix (fun j : Fin (2 * m) ↦
          Fin.cast (by omega) (k.succAbove j).succ)).pfaffian =
          (hZ.congr (W.submatrix (Fin.succ ∘ k.succAbove) id)ᵀ).pfaffian := by
      refine IsAlternating.pfaffian_eq_of_eq _ _ rfl fun a b ↦ ?_; simp [Matrix.mul_apply]
    have h0entry (k : Fin (2 * m + 1)) :
        (Wᵀᵀ * Z * Wᵀ) 0 (Fin.cast (by omega) k.succ) =
          ∑ a : Fin n, ∑ b : Fin n, W 0 a * Z a b * W k.succ b := by
      simp only [transpose_transpose, Matrix.mul_apply, transpose_apply, Finset.sum_mul,
        Fin.cast_eq_self]
      rw [Finset.sum_comm]
    let fTA (T : Set.powersetCard (Fin n) (2 * m + 1)) (a : Fin n) :
        Fin (2 * (m + 1)) → Fin n :=
      Fin.cons a (T.1.orderEmbOfFin (Set.powersetCard.card_eq T))
    calc ∑ k : Fin (2 * m + 1),
            (-1 : R) ^ (k : ℕ) * (Wᵀᵀ * Z * Wᵀ) 0 (Fin.cast (by omega) k.succ) *
              ((hZ.congr Wᵀ).submatrix (fun j : Fin (2 * m) ↦
                Fin.cast (by omega) (k.succAbove j).succ)).pfaffian
        = ∑ k : Fin (2 * m + 1),
            (-1 : R) ^ (k : ℕ) * (∑ a : Fin n, ∑ b : Fin n, W 0 a * Z a b * W k.succ b) *
              ∑ J : Set.powersetCard (Fin n) (2 * m),
                Z.principalSubPfaffian ⟨J.1, even_powersetCard J⟩ *
                  (W.submatrix (Fin.succ ∘ k.succAbove)
                    (J.1.orderEmbOfFin (Set.powersetCard.card_eq J))).det := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [h0entry k, hterm k,
            pfaffian_mul_transpose_mul_aux m hZ (W.submatrix (Fin.succ ∘ k.succAbove) id)]
          simp only [submatrix_submatrix, Function.comp_id, Function.id_comp]
      _ = ∑ J : Set.powersetCard (Fin n) (2 * m), ∑ a : Fin n, ∑ b : Fin n,
            Z.principalSubPfaffian ⟨J.1, even_powersetCard J⟩ * Z a b * W 0 a *
              (∑ k : Fin (2 * m + 1), (-1 : R) ^ (k : ℕ) * W k.succ b *
                (W.submatrix (Fin.succ ∘ k.succAbove)
                  (J.1.orderEmbOfFin (Set.powersetCard.card_eq J))).det) := by
          simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun J _ ↦ ?_; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ J : Set.powersetCard (Fin n) (2 * m), ∑ a : Fin n, ∑ b : Fin n,
            Z.principalSubPfaffian ⟨J.1, even_powersetCard J⟩ * Z a b * W 0 a *
              (W.submatrix Fin.succ
                (Fin.cons b (J.1.orderEmbOfFin (Set.powersetCard.card_eq J)))).det := by
          refine Finset.sum_congr rfl fun J _ ↦ Finset.sum_congr rfl fun a _ ↦
            Finset.sum_congr rfl fun b _ ↦ congrArg _ ?_
          exact (det_succ_column_zero (W.submatrix Fin.succ
            (Fin.cons b (J.1.orderEmbOfFin (Set.powersetCard.card_eq J))))).symm
      _ = ∑ p : Σ (T : Set.powersetCard (Fin n) (2 * m + 1)), Fin (2 * m + 1), ∑ a : Fin n,
            W 0 a * (W.submatrix Fin.succ
              (p.1.1.orderEmbOfFin (Set.powersetCard.card_eq p.1))).det *
              ((-1 : R) ^ (p.2 : ℕ) *
                Z a (p.1.1.orderEmbOfFin (Set.powersetCard.card_eq p.1) p.2) *
                Z.principalSubPfaffian
                  ⟨p.1.1.erase (p.1.1.orderEmbOfFin (Set.powersetCard.card_eq p.1) p.2),
                    ⟨m, by rw [card_erase_orderEmb p.1 p.2, two_mul]⟩⟩) := by
          have hzero_b (J : Set.powersetCard (Fin n) (2 * m)) (b : Fin n) (hb : b ∈ J.1) :
              (W.submatrix Fin.succ
                (Fin.cons b (J.1.orderEmbOfFin (Set.powersetCard.card_eq J)))).det = 0 := by
            obtain ⟨q, hq⟩ : b ∈ Set.range (J.1.orderEmbOfFin (Set.powersetCard.card_eq J)) := by
              rw [Finset.range_orderEmbOfFin]; exact hb
            exact det_zero_of_column_eq (Fin.succ_ne_zero q).symm fun r ↦ by
              simp only [submatrix_apply, Fin.cons_zero, Fin.cons_succ]; rw [hq]
          have hsub_b :
              (∑ J : Set.powersetCard (Fin n) (2 * m), ∑ a : Fin n, ∑ b : Fin n,
                Z.principalSubPfaffian ⟨J.1, even_powersetCard J⟩ * Z a b * W 0 a *
                  (W.submatrix Fin.succ
                    (Fin.cons b (J.1.orderEmbOfFin (Set.powersetCard.card_eq J)))).det) =
                ∑ a : Fin n, ∑ x ∈
                  (Finset.univ : Finset (Set.powersetCard (Fin n) (2 * m) × Fin n)).filter
                    (fun x ↦ x.2 ∉ x.1.1),
                  Z.principalSubPfaffian ⟨x.1.1, even_powersetCard x.1⟩ * Z a x.2 * W 0 a *
                    (W.submatrix Fin.succ
                      (Fin.cons x.2 (x.1.1.orderEmbOfFin
                        (Set.powersetCard.card_eq x.1)))).det := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [← Finset.sum_product']; symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun ⟨J, b⟩ _ hnot ↦ ?_
            have hb : b ∈ J.1 := by simpa [Finset.mem_filter] using hnot
            rw [hzero_b J b hb, mul_zero]
          rw [hsub_b]; conv_rhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [sum_filter_powersetCard_eq_sigma (fun J b ↦
            Z.principalSubPfaffian ⟨J.1, even_powersetCard J⟩ * Z a b * W 0 a *
              (W.submatrix Fin.succ
                (Fin.cons b (J.1.orderEmbOfFin (Set.powersetCard.card_eq J)))).det)]
          refine Finset.sum_congr rfl fun ⟨T, q⟩ _ ↦ ?_
          dsimp only
          have hsub :
              W.submatrix Fin.succ (Fin.cons
                (T.1.orderEmbOfFin (Set.powersetCard.card_eq T) q)
                ((T.1.erase (T.1.orderEmbOfFin (Set.powersetCard.card_eq T) q)).orderEmbOfFin
                  (card_erase_orderEmb T q))) =
                (W.submatrix Fin.succ
                  (T.1.orderEmbOfFin (Set.powersetCard.card_eq T))).submatrix
                    id q.cycleRange.symm := by
            ext x y; simp [cons_erase_orderEmb_eq T q]
          rw [hsub, Matrix.det_permute', show Equiv.Perm.sign q.cycleRange.symm =
            (-1 : ℤˣ) ^ (q : ℕ) by rw [Equiv.Perm.sign_symm, Fin.sign_cycleRange]]
          simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Int.cast_pow,
            Int.cast_neg, Int.cast_one]
          ring
      _ = ∑ T : Set.powersetCard (Fin n) (2 * m + 1), ∑ a : Fin n,
            W 0 a * (W.submatrix Fin.succ
              (T.1.orderEmbOfFin (Set.powersetCard.card_eq T))).det *
              (hZ.submatrix (fTA T a)).pfaffian := by
          refine (Fintype.sum_sigma _).trans ?_
          refine Finset.sum_congr rfl fun T _ ↦ ?_; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          dsimp only
          rw [← Finset.mul_sum Finset.univ
            (fun q : Fin (2 * m + 1) ↦
              (-1 : R) ^ (q : ℕ) * Z a (T.1.orderEmbOfFin (Set.powersetCard.card_eq T) q) *
                Z.principalSubPfaffian
                  ⟨T.1.erase (T.1.orderEmbOfFin (Set.powersetCard.card_eq T) q),
                    ⟨m, by rw [card_erase_orderEmb T q, two_mul]⟩⟩)
            (W 0 a *
              (W.submatrix Fin.succ (T.1.orderEmbOfFin (Set.powersetCard.card_eq T))).det)]
          congr 1; symm
          have hZaT := hZ.submatrix (fTA T a)
          rw [hZaT.pfaffian_succ]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          have h0q : (Z.submatrix (fTA T a) (fTA T a)) 0 (Fin.cast (by omega) q.succ) =
              Z a (T.1.orderEmbOfFin (Set.powersetCard.card_eq T) q) := by
            simp [fTA, Fin.cast_eq_self]
          have hminor :
              (hZaT.submatrix (fun j : Fin (2 * m) ↦
                Fin.cast (by omega) (q.succAbove j).succ)).pfaffian =
                Z.principalSubPfaffian
                  ⟨T.1.erase (T.1.orderEmbOfFin (Set.powersetCard.card_eq T) q),
                    ⟨m, by rw [card_erase_orderEmb T q, two_mul]⟩⟩ := by
            rw [PaperLib.Matrix.IsAlternating.pfaffian_eq_pfaffian]; symm
            let f : Fin (2 * m) → Fin n :=
              T.1.orderEmbOfFin (Set.powersetCard.card_eq T) ∘ q.succAbove
            have hf : StrictMono f :=
              (T.1.orderEmbOfFin _).strictMono.comp (Fin.strictMono_succAbove q)
            have hrange : ∀ j, f j ∈
                T.1.erase (T.1.orderEmbOfFin (Set.powersetCard.card_eq T) q) := fun j ↦
              Finset.mem_erase.mpr
                ⟨fun heq ↦ Fin.succAbove_ne q j ((T.1.orderEmbOfFin _).injective heq),
                  Finset.orderEmbOfFin_mem T.1 _ (q.succAbove j)⟩
            rw [principalSubPfaffian_eq_of_strictMono Z _ hf hrange (card_erase_orderEmb T q)]
            rfl
          rw [h0q, hminor]
      _ = ∑ I : Set.powersetCard (Fin n) (2 * (m + 1)),
            Z.principalSubPfaffian ⟨I.1, even_powersetCard I⟩ *
              (W.submatrix id (I.1.orderEmbOfFin (Set.powersetCard.card_eq I))).det := by
          have hzero_a (T : Set.powersetCard (Fin n) (2 * m + 1)) (a : Fin n) (ha : a ∈ T.1) :
              (hZ.submatrix (fTA T a)).pfaffian = 0 := by
            obtain ⟨q, hq⟩ : a ∈ Set.range (T.1.orderEmbOfFin (Set.powersetCard.card_eq T)) := by
              rw [Finset.range_orderEmbOfFin]; exact ha
            rw [PaperLib.Matrix.IsAlternating.pfaffian_eq_pfaffian]
            exact pfaffian_eq_zero_of_row_eq (hZ.submatrix (fTA T a)) (Fin.succ_ne_zero q).symm
              fun r ↦ by simp only [fTA, submatrix_apply, Fin.cons_zero, Fin.cons_succ]; rw [hq]
          have hsub_a :
              (∑ T : Set.powersetCard (Fin n) (2 * m + 1), ∑ a : Fin n,
                W 0 a * (W.submatrix Fin.succ
                  (T.1.orderEmbOfFin (Set.powersetCard.card_eq T))).det *
                  (hZ.submatrix (fTA T a)).pfaffian) =
                ∑ x ∈ (Finset.univ :
                    Finset (Set.powersetCard (Fin n) (2 * m + 1) × Fin n)).filter
                    (fun x ↦ x.2 ∉ x.1.1),
                  W 0 x.2 * (W.submatrix Fin.succ
                    (x.1.1.orderEmbOfFin (Set.powersetCard.card_eq x.1))).det *
                    (hZ.submatrix (fTA x.1 x.2)).pfaffian := by
            rw [← Finset.sum_product']; symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun ⟨T, a⟩ _ hnot ↦ ?_
            have ha : a ∈ T.1 := by simpa [Finset.mem_filter] using hnot
            rw [hzero_a T a ha, mul_zero]
          have hrhs_expand :
              (∑ I : Set.powersetCard (Fin n) (2 * (m + 1)),
                Z.principalSubPfaffian ⟨I.1, even_powersetCard I⟩ *
                  (W.submatrix id (I.1.orderEmbOfFin (Set.powersetCard.card_eq I))).det) =
                ∑ p : Σ (I : Set.powersetCard (Fin n) (2 * (m + 1))), Fin (2 * (m + 1)),
                  Z.principalSubPfaffian ⟨p.1.1, even_powersetCard p.1⟩ *
                    ((-1 : R) ^ (p.2 : ℕ) *
                      W 0 (p.1.1.orderEmbOfFin (Set.powersetCard.card_eq p.1) p.2) *
                      (W.submatrix Fin.succ
                        (p.1.1.orderEmbOfFin (Set.powersetCard.card_eq p.1) ∘
                          p.2.succAbove)).det) := by
            refine Eq.trans ?_ (Fintype.sum_sigma _).symm
            refine Finset.sum_congr rfl fun I _ ↦ ?_
            rw [det_succ_row_zero
              (W.submatrix id (I.1.orderEmbOfFin (Set.powersetCard.card_eq I))), Finset.mul_sum]
            rfl
          rw [hsub_a, hrhs_expand]
          refine (sum_filter_powersetCard_eq_sigma (fun T a ↦ W 0 a * (W.submatrix Fin.succ
            (T.1.orderEmbOfFin (Set.powersetCard.card_eq T))).det *
            (hZ.submatrix (fTA T a)).pfaffian)).trans ?_
          refine Finset.sum_congr rfl fun ⟨I, q⟩ _ ↦ ?_
          dsimp only
          have hm_eq : Nat.mul 2 m + 1 + 1 = 2 * (m + 1) := by
            change 2 * m + 1 + 1 = 2 * (m + 1); omega
          have hI_even : Even I.1.card := ⟨m + 1, by rw [Set.powersetCard.card_eq I, hm_eq]; omega⟩
          have hI_card : I.1.card = 2 * (m + 1) := by rw [Set.powersetCard.card_eq I, hm_eq]
          let q' : Fin (2 * (m + 1)) := Fin.cast hm_eq q
          have hsubZ :
              Z.submatrix
                  (fTA ⟨I.1.erase (I.1.orderEmbOfFin (Set.powersetCard.card_eq I) q),
                    Set.powersetCard.mem_iff.mpr (card_erase_orderEmb I q)⟩
                    (I.1.orderEmbOfFin (Set.powersetCard.card_eq I) q))
                  (fTA ⟨I.1.erase (I.1.orderEmbOfFin (Set.powersetCard.card_eq I) q),
                    Set.powersetCard.mem_iff.mpr (card_erase_orderEmb I q)⟩
                    (I.1.orderEmbOfFin (Set.powersetCard.card_eq I) q)) =
                (Z.submatrix (I.1.orderEmbOfFin hI_card) (I.1.orderEmbOfFin hI_card)).submatrix
                  q'.cycleRange.symm q'.cycleRange.symm := by
            ext x y
            have hcons := cons_erase_orderEmb_eq I q
            have hfTA (u : Fin (2 * (m + 1))) :
                fTA ⟨I.1.erase (I.1.orderEmbOfFin (Set.powersetCard.card_eq I) q),
                    Set.powersetCard.mem_iff.mpr (card_erase_orderEmb I q)⟩
                  (I.1.orderEmbOfFin (Set.powersetCard.card_eq I) q) u =
                  I.1.orderEmbOfFin hI_card (q'.cycleRange.symm u) := by
              have h1 := congrFun hcons u
              dsimp only [fTA, Function.comp_apply] at h1 ⊢
              rw [h1, Finset.orderEmbOfFin_eq_orderEmbOfFin_iff]
              exact (cycleRange_symm_cast hm_eq q u).symm
            simp only [submatrix_apply, hfTA]
          have hI_alt : (Z.submatrix (I.1.orderEmbOfFin hI_card)
              (I.1.orderEmbOfFin hI_card)).IsAlternating := hZ.submatrix _
          have hZ_pf :
              (hZ.submatrix
                (fTA ⟨I.1.erase (I.1.orderEmbOfFin (Set.powersetCard.card_eq I) q),
                  Set.powersetCard.mem_iff.mpr (card_erase_orderEmb I q)⟩
                  (I.1.orderEmbOfFin (Set.powersetCard.card_eq I) q))).pfaffian =
                (-1 : R) ^ (q : ℕ) * Z.principalSubPfaffian ⟨I.1, hI_even⟩ := by
            rw [IsAlternating.pfaffian_eq_of_eq _ (hI_alt.submatrix q'.cycleRange.symm) rfl
                (fun x y ↦ congrFun (congrFun hsubZ x) y),
              PaperLib.Matrix.IsAlternating.pfaffian_eq_pfaffian,
              pfaffian_submatrix_perm_of_isAlt hI_alt.transpose_eq_neg
                hI_alt.diag_eq_zero q'.cycleRange.symm,
              show Equiv.Perm.sign q'.cycleRange.symm = (-1 : ℤˣ) ^ (q' : ℕ) by
                rw [Equiv.Perm.sign_symm, Fin.sign_cycleRange],
              principalSubPfaffian_eq_of_strictMono Z ⟨I.1, hI_even⟩
                (I.1.orderEmbOfFin hI_card).strictMono
                (fun j ↦ Finset.orderEmbOfFin_mem I.1 hI_card j) hI_card]
            simp [q']
          have hW_sub :
              W.submatrix Fin.succ ((I.1.erase
                  (I.1.orderEmbOfFin (Set.powersetCard.card_eq I) q)).orderEmbOfFin
                    (card_erase_orderEmb I q)) =
                W.submatrix Fin.succ
                  (I.1.orderEmbOfFin (Set.powersetCard.card_eq I) ∘ q.succAbove) := by
            congr 1; exact (removeNth_erase_orderEmb_eq I q).symm
          rw [hZ_pf, hW_sub]; ring

/-- **Cauchy–Binet-type Pfaffian minor summation formula (Ishikawa–Wakayama)**: for an
alternating `n × n` matrix `Z` and a `(2m) × n` matrix `W` over any commutative ring `R`,
`Pf(W * Z * Wᵀ) = ∑ I : Set.powersetCard (Fin n) (2 * m),`
`Z.principalSubPfaffian I * det(W[:, I])`. -/
theorem IsAlternating.pfaffian_mul_transpose_mul {m n : ℕ} {R : Type*} [CommRing R]
    {Z : Matrix (Fin n) (Fin n) R} (hZ : Z.IsAlternating)
    (W : Matrix (Fin (2 * m)) (Fin n) R) :
    (hZ.congr Wᵀ).pfaffian =
      ∑ I : Set.powersetCard (Fin n) (2 * m),
        Z.principalSubPfaffian ⟨I.1, ⟨m, by rw [Set.powersetCard.card_eq I, two_mul]⟩⟩ *
          (W.submatrix id (I.1.orderEmbOfFin (Set.powersetCard.card_eq I))).det :=
  pfaffian_mul_transpose_mul_aux m hZ W

private lemma m_choose_tri_parity {r l m : ℕ} (hm : 2 * r + l = m) :
    ∃ a b : ℕ,
      m * (m - 1) / 2 + 2 * a = (2 * r) * (2 * r - 1) / 2 + l * (l - 1) / 2 + 2 * b := by
  subst hm
  have hm2 := Nat.mul_div_cancel' (Nat.even_mul_pred_self (2 * r + l)).two_dvd
  have hr2 := Nat.mul_div_cancel' (Nat.even_mul_pred_self (2 * r)).two_dvd
  have hl2 := Nat.mul_div_cancel' (Nat.even_mul_pred_self l).two_dvd
  have hmul : (2 * r + l) * (2 * r + l - 1) =
      (2 * r) * (2 * r - 1) + l * (l - 1) + 4 * r * l := by
    rcases r with _ | r <;> rcases l with _ | l
    · simp
    · simp
    · simp [Nat.mul_add]
    · simp only [show 2 * (r + 1) + (l + 1) - 1 = 2 * r + l + 2 by omega,
        show 2 * (r + 1) - 1 = 2 * r + 1 by omega, show l + 1 - 1 = l by omega]
      ring
  refine ⟨0, r * l, Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) ?_⟩
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, hm2, hr2, hl2, hmul]; ring

/-- **Bordered Cauchy–Binet-type Pfaffian minor summation formula (Ishikawa–Wakayama / Okada)**:
for `l ≤ m` with `m + l = 2 * k` and `m - l = 2 * r`, an alternating `n × n` matrix `Z`,
`W : Matrix (Fin m) (Fin n) R`, and `X : Matrix (Fin m) (Fin l) R`, the Pfaffian of
`fromBlocks (W * Z * Wᵀ) X (-Xᵀ) 0` (reindexed to `Fin (2 * k)`) equals
`(-1) ^ (l * (l - 1) / 2) * ∑ I : Set.powersetCard (Fin n) (2 * r),`
`Z.principalSubPfaffian I * det([W[:, I] | X])`. -/
theorem IsAlternating.pfaffian_fromBlocks_congr_border {m n l k r : ℕ} {R : Type*} [CommRing R]
    (hlm : l ≤ m) (hml : m + l = 2 * k) (hr : m - l = 2 * r)
    {Z : Matrix (Fin n) (Fin n) R} (hZ : Z.IsAlternating)
    (W : Matrix (Fin m) (Fin n) R) (X : Matrix (Fin m) (Fin l) R) :
    (((hZ.congr Wᵀ).fromBlocks_skew isAlternating_zero X).reindex
      (finSumFinEquiv.trans (finCongr hml))).pfaffian =
      (-1 : R) ^ (l * (l - 1) / 2) *
        ∑ I : Set.powersetCard (Fin n) (2 * r),
          Z.principalSubPfaffian ⟨I.1, ⟨r, by rw [Set.powersetCard.card_eq I, two_mul]⟩⟩ *
            ((fromCols (W.submatrix id (I.1.orderEmbOfFin (Set.powersetCard.card_eq I)))
                X).reindex (Equiv.refl (Fin m))
              (finSumFinEquiv.trans (finCongr (show 2 * r + l = m by omega)))).det := by
  rw [(hZ.congr Wᵀ).pfaffian_fromBlocks_border hml hlm hr X]
  have hsub_pf (J : Set.powersetCard (Fin m) (2 * r)) :
      (Wᵀᵀ * Z * Wᵀ).principalSubPfaffian ⟨J.1, even_powersetCard J⟩ =
        ∑ I : Set.powersetCard (Fin n) (2 * r),
          Z.principalSubPfaffian ⟨I.1, even_powersetCard I⟩ *
            ((W.submatrix (J.1.orderEmbOfFin (Set.powersetCard.card_eq J)) id).submatrix id
              (I.1.orderEmbOfFin (Set.powersetCard.card_eq I))).det := by
    let WJ : Matrix (Fin (2 * r)) (Fin n) R :=
      W.submatrix (J.1.orderEmbOfFin (Set.powersetCard.card_eq J)) id
    have hcongr_eq : WJᵀᵀ * Z * WJᵀ =
        (Wᵀᵀ * Z * Wᵀ).submatrix (J.1.orderEmbOfFin (Set.powersetCard.card_eq J))
          (J.1.orderEmbOfFin (Set.powersetCard.card_eq J)) := by
      ext a b; simp [WJ, Matrix.mul_apply]
    rw [principalSubPfaffian_eq_of_strictMono _ _
        (J.1.orderEmbOfFin (Set.powersetCard.card_eq J)).strictMono
        (fun a ↦ Finset.orderEmbOfFin_mem J.1 _ a) (Set.powersetCard.card_eq J),
      ← PaperLib.Matrix.IsAlternating.pfaffian_eq_pfaffian ((hZ.congr Wᵀ).submatrix _),
      IsAlternating.pfaffian_eq_of_eq _ (hZ.congr WJᵀ) rfl
        (fun a b ↦ congrFun (congrFun hcongr_eq.symm a) b)]
    exact hZ.pfaffian_mul_transpose_mul WJ
  simp_rw [hsub_pf, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [show (∑ J : Set.powersetCard (Fin m) (2 * r),
      (-1 : R) ^ (∑ j ∈ J.1, (j : ℕ) + m * (m - 1) / 2) *
        (Z.principalSubPfaffian ⟨I.1, even_powersetCard I⟩ *
          ((W.submatrix (J.1.orderEmbOfFin (Set.powersetCard.card_eq J)) id).submatrix id
            (I.1.orderEmbOfFin (Set.powersetCard.card_eq I))).det) *
        (X.submatrix (J.1ᶜ.orderEmbOfFin
          (card_compl_finset (Set.powersetCard.card_eq J) (by omega))) id).det) =
      Z.principalSubPfaffian ⟨I.1, even_powersetCard I⟩ *
        ∑ J : Set.powersetCard (Fin m) (2 * r),
          (-1 : R) ^ (∑ j ∈ J.1, (j : ℕ) + m * (m - 1) / 2) *
            (((W.submatrix (J.1.orderEmbOfFin (Set.powersetCard.card_eq J)) id).submatrix id
              (I.1.orderEmbOfFin (Set.powersetCard.card_eq I))).det *
            (X.submatrix (J.1ᶜ.orderEmbOfFin
              (card_compl_finset (Set.powersetCard.card_eq J) (by omega))) id).det) by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun J _ ↦ by ring]
  rw [mul_left_comm ((-1 : R) ^ (l * (l - 1) / 2))]; congr 1
  let eCol : Fin (2 * r) ⊕ Fin l ≃ Fin m :=
    finSumFinEquiv.trans (finCongr (show 2 * r + l = m by omega))
  let A : Matrix (Fin m) (Fin m) R :=
    (fromCols (W.submatrix id (I.1.orderEmbOfFin (Set.powersetCard.card_eq I))) X).reindex
      (Equiv.refl (Fin m)) eCol
  let H : Finset (Fin m) := Finset.univ.filter (fun j : Fin m ↦ (j : ℕ) < 2 * r)
  have hH : H.card = 2 * r := by
    rw [show H = Finset.univ.image (Fin.castLE (show 2 * r ≤ m by omega)) by
      ext j; simp only [H, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hj ↦ ⟨⟨j.1, hj⟩, Fin.ext rfl⟩, fun ⟨a, ha⟩ ↦ by subst ha; exact a.2⟩,
      Finset.card_image_of_injective _ (Fin.castLE_injective _), Finset.card_fin]
  have hinit : ∀ j : Fin m, j ∈ H ↔ (j : ℕ) < 2 * r := fun j ↦ by simp [H]
  rw [det_eq_columnMinorSum_of_forall_mem_iff_lt A H hH hinit, columnMinorSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  have hsignJ : (Set.powersetCard.sign J : R) =
      (-1 : R) ^ (∑ j ∈ J.1, (j : ℕ) + (2 * r) * (2 * r - 1) / 2) := by
    rw [Set.powersetCard.sign_eq_neg_one_pow_sum, sum_fin_val_eq]; simp
  have hpow_eq :
      (-1 : R) ^ (∑ j ∈ J.1, (j : ℕ) + m * (m - 1) / 2) =
        (-1 : R) ^ (l * (l - 1) / 2) * (Set.powersetCard.sign J : R) := by
    rw [hsignJ, ← pow_add]
    obtain ⟨a, b, hpar⟩ := m_choose_tri_parity (show 2 * r + l = m by omega)
    have hexp :
        (∑ j ∈ J.1, (j : ℕ) + m * (m - 1) / 2) + 2 * a =
          (l * (l - 1) / 2 + (∑ j ∈ J.1, (j : ℕ) + (2 * r) * (2 * r - 1) / 2)) + 2 * b := by
      omega
    rw [← neg_one_pow_add_two_mul (∑ j ∈ J.1, (j : ℕ) + m * (m - 1) / 2) a,
      ← neg_one_pow_add_two_mul
        (l * (l - 1) / 2 + (∑ j ∈ J.1, (j : ℕ) + (2 * r) * (2 * r - 1) / 2)) b, hexp]
  have hH_emb (a : Fin (2 * r)) : H.orderEmbOfFin hH a = Fin.castLE (by omega) a := by
    let g : Fin (2 * r) ↪o Fin m := OrderEmbedding.ofStrictMono
      (Fin.castLE (by omega)) (fun _ _ h ↦ h)
    have huniq : H.orderEmbOfFin hH = g :=
      (Finset.orderEmbOfFin_unique' hH (fun x ↦ (hinit _).mpr x.2)).symm
    rw [huniq]; rfl
  have hHc : Hᶜ.card = m - 2 * r := by rw [Finset.card_compl, Fintype.card_fin, hH]
  have hHc_emb (b : Fin l) :
      Hᶜ.orderEmbOfFin hHc (finCongr (by omega) b) = ⟨2 * r + (b : ℕ), by omega⟩ := by
    let g : Fin (m - 2 * r) ↪o Fin m := OrderEmbedding.ofStrictMono
      (fun u ↦ ⟨2 * r + (u : ℕ), by omega⟩) (fun u v huv ↦ Fin.mk_lt_mk.mpr (by omega))
    have huniq : Hᶜ.orderEmbOfFin hHc = g :=
      (Finset.orderEmbOfFin_unique' hHc (fun u ↦ by
        change (⟨2 * r + (u : ℕ), by omega⟩ : Fin m) ∈ Hᶜ; rw [Finset.mem_compl, hinit]; simp)).symm
    rw [huniq]; rfl
  have hblk1 :
      (W.submatrix (J.1.orderEmbOfFin (Set.powersetCard.card_eq J)) id).submatrix id
          (I.1.orderEmbOfFin (Set.powersetCard.card_eq I)) =
        A.submatrix (J.1.orderEmbOfFin (Set.powersetCard.card_eq J)) (H.orderEmbOfFin hH) := by
    ext x y
    simp only [A, reindex_apply, submatrix_apply, Equiv.refl_symm, Equiv.refl_apply, id_eq, hH_emb]
    have he : eCol.symm (Fin.castLE (by omega) y) = Sum.inl y := by
      apply eCol.injective; apply Fin.ext; simp [eCol]
    rw [he, fromCols_apply_inl, submatrix_apply, id_eq]
  have hblk2 :
      (X.submatrix (J.1ᶜ.orderEmbOfFin
          (card_compl_finset (Set.powersetCard.card_eq J) (by omega))) id).det =
        (A.submatrix (J.1ᶜ.orderEmbOfFin
          (by rw [Finset.card_compl, Fintype.card_fin, Set.powersetCard.card_eq J]))
          (Hᶜ.orderEmbOfFin hHc)).det := by
    let e' : Fin l ≃ Fin (m - 2 * r) := finCongr (by omega)
    rw [← det_submatrix_equiv_self e'.symm]
    congr 1; ext x y
    simp only [A, reindex_apply, submatrix_apply, Equiv.refl_symm, Equiv.refl_apply, id_eq]
    have hrow : J.1ᶜ.orderEmbOfFin (card_compl_finset (Set.powersetCard.card_eq J) (by omega))
        (e'.symm x) = J.1ᶜ.orderEmbOfFin
          (by rw [Finset.card_compl, Fintype.card_fin, Set.powersetCard.card_eq J]) x :=
      Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr (by simp [e'])
    have hcol : eCol.symm (Hᶜ.orderEmbOfFin hHc y) = Sum.inr (e'.symm y) := by
      have hy : y = finCongr (by omega) (e'.symm y) := (e'.apply_symm_apply y).symm
      rw [hy, hHc_emb]
      apply eCol.injective; apply Fin.ext; simp [eCol, e']
    rw [hrow, hcol, fromCols_apply_inr]
  rw [Units.smul_def, zsmul_eq_mul, hpow_eq, hblk1, hblk2]; ring

end CauchyBinetPfaffian

/-! ### 7. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete `4 × 4` alternating inverse witness over `ℚ`: `A` has entries `A 0 1 = 1`,
`A 0 2 = 2`, `A 1 3 = 3`, `A 2 3 = 1`, `A 0 3 = A 1 2 = 0`, giving `Pf(A) = -5 ≠ 0`, `det A = 25`,
and `Pf(A⁻¹) = -1 / 5`. -/
theorem pfaffian_inv_four_witness :
    let A : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℚ := ofStrictUpper fun p ↦
      if p.1 = (0, 1) then 1 else if p.1 = (0, 2) then 2
      else if p.1 = (1, 3) then 3 else if p.1 = (2, 3) then 1 else 0
    have hA : A.IsAlternating := isAlternating_ofStrictUpper _
    hA.pfaffian = -5 ∧ A.det = 25 ∧
      (hA.inv (isUnit_iff_ne_zero.mpr (by
        rw [← hA.pfaffian_sq_eq_det, hA.pfaffian_two]
        simp [A, ofStrictUpper_apply]; norm_num : A.det ≠ 0))).pfaffian = -1 / 5 := by
  intro A hA
  have hpf : hA.pfaffian = -5 := by rw [hA.pfaffian_two]; simp [A, ofStrictUpper_apply]; norm_num
  have hdet : A.det = 25 := by rw [← hA.pfaffian_sq_eq_det, hpf]; norm_num
  refine ⟨hpf, hdet, ?_⟩
  rw [hA.pfaffian_inv (by rw [hdet]; norm_num), hpf]; norm_num

/-- Concrete `4 × 4` Schur complement Pfaffian witness over `ℚ` (`p = 1, q = 1`): with
`A = [[0, 2], [-2, 0]]`, `D = [[0, 3], [-3, 0]]`, and `B = [[1, 5], [7, 11]]`, both the block
Pfaffian and `Pf(A) * Pf(D + Bᵀ * A⁻¹ * B)` evaluate to `30` (`Pf(A) = 2`,
`Pf(D + Bᵀ * A⁻¹ * B) = 15`). -/
theorem pfaffian_fromBlocks_schur₁₁_witness :
    let A : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℚ := (2 : ℚ) • PaperLib.Matrix.symplecticSplit ℚ 1
    let D : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℚ := (3 : ℚ) • PaperLib.Matrix.symplecticSplit ℚ 1
    let B : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℚ :=
      Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else 5) else (if j = 0 then 7 else 11)
    have hA : A.IsAlternating := (PaperLib.Matrix.isAlternating_symplecticSplit ℚ 1).smul 2
    have hD : D.IsAlternating := (PaperLib.Matrix.isAlternating_symplecticSplit ℚ 1).smul 3
    have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr <| by
      rw [← hA.pfaffian_sq_eq_det,
        (PaperLib.Matrix.isAlternating_symplecticSplit ℚ 1).pfaffian_smul 2,
        PaperLib.Matrix.pfaffian_symplecticSplit]; norm_num
    ((hA.fromBlocks_skew hD B).reindex
      (finSumFinEquiv.trans (finCongr (Nat.mul_add 2 1 1).symm))).pfaffian = 30 ∧
      hA.pfaffian * (hA.add_transpose_mul_inv_mul hu hD B).pfaffian = 30 := by
  intro A D B hA hD hu
  have hlhs :
      ((hA.fromBlocks_skew hD B).reindex
        (finSumFinEquiv.trans (finCongr (Nat.mul_add 2 1 1).symm))).pfaffian = 30 := by
    rw [IsAlternating.pfaffian_two]
    simp only [reindex_apply, submatrix_apply, Equiv.symm_trans_apply, finCongr_symm,
      finCongr_apply, finSumFinEquiv_symm_eq]
    simp only [A, D, B]; norm_num
  refine ⟨hlhs, ?_⟩
  rw [← hA.pfaffian_fromBlocks_schur₁₁ hu hD B]; exact hlhs

/-- Concrete `(m = 3, n = 1)` Laplace-type bordered Pfaffian witness over `ℤ`: bordering the
`3 × 3` alternating matrix with strict-upper entries `(2, 3, 5)` by the column `(7, 11, 13)ᵀ`
yields Pfaffian `2 * 13 - 3 * 11 + 5 * 7 = 28`, matching
`IsAlternating.pfaffian_fromBlocks_border`. -/
theorem pfaffian_fromBlocks_border_three_one_witness :
    let Z : Matrix (Fin 3) (Fin 3) ℤ := ofStrictUpper fun p ↦
      if p.1 = (0, 1) then 2 else if p.1 = (0, 2) then 3 else 5
    let W : Matrix (Fin 3) (Fin 1) ℤ :=
      Matrix.of fun i _ ↦ if i = 0 then 7 else if i = 1 then 11 else 13
    have hZ : Z.IsAlternating := isAlternating_ofStrictUpper _
    ((hZ.fromBlocks_skew isAlternating_zero W).reindex
      (finSumFinEquiv.trans (finCongr (by decide : 3 + 1 = 2 * 2)))).pfaffian = 28 := by
  dsimp only; rw [IsAlternating.pfaffian_two]
  simp only [reindex_apply, submatrix_apply, Equiv.symm_trans_apply, finCongr_symm,
    finCongr_apply, finSumFinEquiv_symm_eq]
  simp [ofStrictUpper_apply]

/-- Concrete `(m = 3, n = 3, l = 1)` Cauchy–Binet-type bordered Pfaffian witness over `ℤ` with
non-identity `W`, verifying both nonvanishing and exact evaluation of
`IsAlternating.pfaffian_fromBlocks_congr_border`. -/
theorem pfaffian_fromBlocks_congr_border_three_three_one_witness :
    let Z : Matrix (Fin 3) (Fin 3) ℤ := ofStrictUpper fun p ↦
      if p.1 = (0, 1) then 1 else if p.1 = (0, 2) then 2 else 3
    let W : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun i j ↦
      if i = j then 1 else if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 2 then 2 else 0
    let X : Matrix (Fin 3) (Fin 1) ℤ :=
      Matrix.of fun i _ ↦ if i = 0 then 1 else if i = 1 then 0 else 1
    have hZ : Z.IsAlternating := isAlternating_ofStrictUpper _
    (((hZ.congr Wᵀ).fromBlocks_skew isAlternating_zero X).reindex
      (finSumFinEquiv.trans (finCongr (by decide : 3 + 1 = 2 * 2)))).pfaffian = 14 := by
  dsimp only; rw [IsAlternating.pfaffian_two]
  simp only [reindex_apply, submatrix_apply, Equiv.symm_trans_apply, finCongr_symm,
    finCongr_apply, finSumFinEquiv_symm_eq]
  simp [Matrix.mul_apply, ofStrictUpper_apply, Fin.sum_univ_three, Function.swap]

/-- Concrete `(m = 2, n = 0, l = 2)` border-sign witness over any commutative ring `R` with
`(2 : R) ≠ 0`, showing that the prefactor `(-1) ^ (l * (l - 1) / 2) = -1` in
`IsAlternating.pfaffian_fromBlocks_congr_border` is sharp and cannot be omitted. -/
theorem pfaffian_fromBlocks_congr_border_two_two_sign_witness {R : Type*} [CommRing R]
    (h2 : (2 : R) ≠ 0) :
    let Z : Matrix (Fin 0) (Fin 0) R := 0
    let W : Matrix (Fin 2) (Fin 0) R := 0
    let X : Matrix (Fin 2) (Fin 2) R := 1
    have hZ : Z.IsAlternating := isAlternating_zero
    (((hZ.congr Wᵀ).fromBlocks_skew isAlternating_zero X).reindex
      (finSumFinEquiv.trans (finCongr (by decide : 2 + 2 = 2 * 2)))).pfaffian = -1 ∧
      (((hZ.congr Wᵀ).fromBlocks_skew isAlternating_zero X).reindex
        (finSumFinEquiv.trans (finCongr (by decide : 2 + 2 = 2 * 2)))).pfaffian ≠ 1 := by
  intro Z W X hZ
  have hpf : (((hZ.congr Wᵀ).fromBlocks_skew isAlternating_zero X).reindex
      (finSumFinEquiv.trans (finCongr (by decide : 2 + 2 = 2 * 2)))).pfaffian = -1 := by
    rw [hZ.pfaffian_fromBlocks_congr_border (by decide : 2 ≤ 2) (by decide)
      (by decide : 2 - 2 = 2 * 0) W X]
    let I0 : Set.powersetCard (Fin 0) (2 * 0) := ⟨∅, Set.powersetCard.mem_iff.mpr rfl⟩
    rw [Finset.sum_eq_single I0]
    · have heq : (fromCols (W.submatrix id (I0.1.orderEmbOfFin (Set.powersetCard.card_eq I0)))
          X).reindex (Equiv.refl (Fin 2))
          (finSumFinEquiv.trans (finCongr (by decide : 2 * 0 + 2 = 2))) =
          (1 : Matrix (Fin 2) (Fin 2) R) := by
        ext i j
        rw [reindex_apply, submatrix_apply, Equiv.refl_symm, Equiv.refl_apply,
          show (finSumFinEquiv.trans (finCongr (by decide : 2 * 0 + 2 = 2))).symm j =
            Sum.inr j from by
              rw [Equiv.symm_apply_eq]; apply Fin.ext
              rw [Equiv.trans_apply, finCongr_apply, Fin.val_cast, finSumFinEquiv_apply_right,
                Fin.val_natAdd, mul_zero, zero_add],
          fromCols_apply_inr]
      rw [show (⟨I0.1, even_powersetCard I0⟩ : EvenFinset 0) = EvenFinset.empty from
          Subtype.ext rfl, principalSubPfaffian_empty, heq, det_one]; norm_num
    · intro I _ hne; exact absurd (Subtype.ext (Subsingleton.elim _ _)) hne
    · intro h; exact absurd (Finset.mem_univ I0) h
  refine ⟨hpf, fun h1 ↦ h2 ?_⟩
  rw [hpf] at h1
  calc (2 : R) = 1 + 1 := one_add_one_eq_two.symm
    _ = -1 + 1 := by rw [h1]
    _ = 0 := neg_add_cancel 1

end Witnesses

end Matrix
