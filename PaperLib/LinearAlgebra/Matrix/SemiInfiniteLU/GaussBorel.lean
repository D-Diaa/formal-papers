/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.Matrix.SemiInfiniteLU.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Field.Rat
import TauCeti.LinearAlgebra.Matrix.LDU

/-!
# Semi-Infinite Gauss–Borel Factorization and Block-Splitting Identities

Gauss–Borel (semi-infinite LU) factorization (`mulFin S g = Sbar`, equivalently
`g = mulFin (lowerUnitriangInv S) Sbar`) over semirings, rings, and commutative rings with its
leading-principal-minor existence and uniqueness characterization, the general semi-infinite
block-splitting Christoffel–Darboux identity for row- and column-finite operators, and private
nontrivial sanity checks over `ℚ`.

## Main definitions

* `PaperLib.Matrix.SemiInfinite.IsGaussBorelFactorization`: Gauss–Borel (semi-infinite LU)
  factorization predicate `mulFin S g = Sbar`.

## Main results

* `PaperLib.Matrix.SemiInfinite.isGaussBorelFactorization_iff_eq_mulFin_inv`,
  `PaperLib.Matrix.SemiInfinite.IsGaussBorelFactorization.eq_of_isGaussBorelFactorization`,
  `PaperLib.Matrix.SemiInfinite.IsGaussBorelFactorization.isUnit_det_leadingSubmatrix`,
  `PaperLib.Matrix.SemiInfinite.existsUnique_isGaussBorelFactorization_iff`.
* `PaperLib.Matrix.SemiInfinite.sub_mul_sum_eq_block_diff`,
  `PaperLib.Matrix.SemiInfinite.sub_mul_sum_eq_block_diff_of_one_le`.

## References

* M. E. H. Ismail, *Classical and Quantum Orthogonal Polynomials in One Variable*, Cambridge
  University Press, 2005 (DOI `10.1017/cbo9781107325982`).
* I. C. Gohberg and I. A. Feldman, *Convolution Equations and Projection Methods for Their
  Solution*, Translations of Mathematical Monographs, vol. 41, AMS, 1974
  (DOI `10.1090/mmono/041`).
* G. H. Golub and C. F. Van Loan, *Matrix Computations*, 4th ed., Johns Hopkins University Press,
  2013 (DOI `10.56021/9781421407944`).
-/

public section

open scoped Matrix

namespace PaperLib.Matrix

namespace SemiInfinite

/-! ### 1. Gauss–Borel / Semi-infinite LU factorization -/

section GaussBorel

section Semiring

variable {R : Type*} [Semiring R]

/-- A pair `(S, Sbar)` is a Gauss–Borel (semi-infinite LU) factorization of `g : Matrix ℕ ℕ R`
if `S` is lower unitriangular, `Sbar` is upper invertible, and `mulFin S g = Sbar`. -/
@[expose] def IsGaussBorelFactorization (g S Sbar : Matrix ℕ ℕ R) : Prop :=
  IsLowerUnitriangular S ∧ IsUpperInvertible Sbar ∧ mulFin S g = Sbar

theorem isGaussBorelFactorization_def (g S Sbar : Matrix ℕ ℕ R) :
    IsGaussBorelFactorization g S Sbar =
      (IsLowerUnitriangular S ∧ IsUpperInvertible Sbar ∧ mulFin S g = Sbar) := rfl

@[grind =] theorem isGaussBorelFactorization_iff {g S Sbar : Matrix ℕ ℕ R} :
    IsGaussBorelFactorization g S Sbar ↔
      IsLowerUnitriangular S ∧ IsUpperInvertible Sbar ∧ mulFin S g = Sbar := Iff.rfl

/-- The left factor `S` of a Gauss–Borel factorization is lower unitriangular. -/
theorem IsGaussBorelFactorization.isLowerUnitriangular {g S Sbar : Matrix ℕ ℕ R}
    (h : IsGaussBorelFactorization g S Sbar) : IsLowerUnitriangular S := h.1

/-- The right factor `Sbar` of a Gauss–Borel factorization is upper invertible. -/
theorem IsGaussBorelFactorization.isUpperInvertible {g S Sbar : Matrix ℕ ℕ R}
    (h : IsGaussBorelFactorization g S Sbar) : IsUpperInvertible Sbar := h.2.1

/-- The defining product identity `mulFin S g = Sbar` of a Gauss–Borel factorization. -/
theorem IsGaussBorelFactorization.mulFin_eq {g S Sbar : Matrix ℕ ℕ R}
    (h : IsGaussBorelFactorization g S Sbar) : mulFin S g = Sbar := h.2.2

/-- Truncating `mulFin S g = Sbar` to the leading `n × n` block yields
`leadingSubmatrix S n * leadingSubmatrix g n = leadingSubmatrix Sbar n`. -/
theorem IsGaussBorelFactorization.leadingSubmatrix_mul {g S Sbar : Matrix ℕ ℕ R}
    (h : IsGaussBorelFactorization g S Sbar) (n : ℕ) :
    leadingSubmatrix S n * leadingSubmatrix g n = leadingSubmatrix Sbar n := by
  rw [← leadingSubmatrix_mulFin_of_isLowerTriangular h.1.1 g n, h.2.2]

end Semiring

section Ring

variable {R : Type*} [Ring R]

/-- Recover `g = mulFin (lowerUnitriangInv S) Sbar` from `IsGaussBorelFactorization g S Sbar`. -/
theorem IsGaussBorelFactorization.eq_mulFin_inv {g S Sbar : Matrix ℕ ℕ R}
    (h : IsGaussBorelFactorization g S Sbar) : g = mulFin (lowerUnitriangInv S) Sbar := by
  have hX := isLowerUnitriangular_lowerUnitriangInv S
  calc g = mulFin (mulFin (lowerUnitriangInv S) S) g := by
          rw [mulFin_lowerUnitriangInv_left h.1, mulFin_one_left]
    _ = mulFin (lowerUnitriangInv S) (mulFin S g) :=
        mulFin_assoc_of_isRowFinite g
          (isRowFinite_of_isLowerTriangular hX.1) (isRowFinite_of_isLowerTriangular h.1.1)
    _ = mulFin (lowerUnitriangInv S) Sbar := by rw [h.2.2]

/-- Multiplying `(mulFin S g)` on the right by `upperInv Sbar` produces the identity matrix. -/
theorem IsGaussBorelFactorization.mulFin_inv_eq_one {g S Sbar : Matrix ℕ ℕ R}
    (h : IsGaussBorelFactorization g S Sbar) : mulFin (mulFin S g) (upperInv Sbar) = 1 := by
  rw [h.2.2, mulFin_upperInv_right h.2.1]

/-- Associative grouping `mulFin S (mulFin g (upperInv Sbar)) = 1`. -/
theorem IsGaussBorelFactorization.mulFin_mulFin_upperInv_eq_one {g S Sbar : Matrix ℕ ℕ R}
    (h : IsGaussBorelFactorization g S Sbar) : mulFin S (mulFin g (upperInv Sbar)) = 1 := by
  have hV := isUpperInvertible_upperInv h.2.1
  rw [← mulFin_assoc_of_isRowFinite_of_isColFinite g
    (isRowFinite_of_isLowerTriangular h.1.1) (isColFinite_of_isUpperTriangular hV.1),
    h.mulFin_inv_eq_one]

/-- Equivalence between `mulFin S g = Sbar` and `g = mulFin (lowerUnitriangInv S) Sbar`. -/
theorem isGaussBorelFactorization_iff_eq_mulFin_inv {g S Sbar : Matrix ℕ ℕ R} :
    IsGaussBorelFactorization g S Sbar ↔
      IsLowerUnitriangular S ∧ IsUpperInvertible Sbar ∧ g = mulFin (lowerUnitriangInv S) Sbar := by
  refine ⟨fun h ↦ ⟨h.1, h.2.1, h.eq_mulFin_inv⟩, fun ⟨hS, hSbar, hg⟩ ↦ ⟨hS, hSbar, ?_⟩⟩
  have hX := isLowerUnitriangular_lowerUnitriangInv S
  rw [hg, ← mulFin_assoc_of_isRowFinite Sbar
    (isRowFinite_of_isLowerTriangular hS.1) (isRowFinite_of_isLowerTriangular hX.1),
    mulFin_lowerUnitriangInv_right hS, mulFin_one_left]

/-- Uniqueness of Gauss–Borel factorization over any ring. -/
theorem IsGaussBorelFactorization.eq_of_isGaussBorelFactorization
    {g S₁ Sbar₁ S₂ Sbar₂ : Matrix ℕ ℕ R}
    (h₁ : IsGaussBorelFactorization g S₁ Sbar₁) (h₂ : IsGaussBorelFactorization g S₂ Sbar₂) :
    S₁ = S₂ ∧ Sbar₁ = Sbar₂ := by
  have hX₁ := isLowerUnitriangular_lowerUnitriangInv S₁
  have hV₁ := isUpperInvertible_upperInv h₁.2.1
  have hSL : mulFin (mulFin S₂ (lowerUnitriangInv S₁)) Sbar₁ = Sbar₂ := by
    rw [mulFin_assoc_of_isRowFinite Sbar₁
      (isRowFinite_of_isLowerTriangular h₂.1.1) (isRowFinite_of_isLowerTriangular hX₁.1),
      ← h₁.eq_mulFin_inv, h₂.2.2]
  have hSV : mulFin S₂ (lowerUnitriangInv S₁) = mulFin Sbar₂ (upperInv Sbar₁) := by
    calc mulFin S₂ (lowerUnitriangInv S₁)
          = mulFin (mulFin (mulFin S₂ (lowerUnitriangInv S₁)) Sbar₁) (upperInv Sbar₁) := by
              rw [mulFin_assoc_of_isRowFinite_of_isColFinite Sbar₁
                (isRowFinite_of_isLowerTriangular (isLowerTriangular_mulFin h₂.1.1 hX₁.1))
                (isColFinite_of_isUpperTriangular hV₁.1),
                mulFin_upperInv_right h₁.2.1, mulFin_one_right]
      _ = mulFin Sbar₂ (upperInv Sbar₁) := by rw [hSL]
  have hprod_one : mulFin S₂ (lowerUnitriangInv S₁) = 1 :=
    eq_one_of_isLowerUnitriangular_of_isUpperTriangular
      (h₂.1.mulFin hX₁) (hSV ▸ isUpperTriangular_mulFin h₂.2.1.1 hV₁.1)
  have hS : S₁ = S₂ := by
    calc S₁ = mulFin S₂ (mulFin (lowerUnitriangInv S₁) S₁) := by
          rw [← mulFin_assoc_of_isRowFinite S₁
            (isRowFinite_of_isLowerTriangular h₂.1.1) (isRowFinite_of_isLowerTriangular hX₁.1),
            hprod_one, mulFin_one_left]
      _ = S₂ := by rw [mulFin_lowerUnitriangInv_left h₁.1, mulFin_one_right]
  exact ⟨hS, by rw [← h₁.2.2, ← h₂.2.2, hS]⟩

end Ring

section CommRing

variable {R : Type*} [CommRing R]

/-- Every leading principal minor of a matrix admitting a Gauss–Borel factorization is a unit. -/
theorem IsGaussBorelFactorization.isUnit_det_leadingSubmatrix {g S Sbar : Matrix ℕ ℕ R}
    (h : IsGaussBorelFactorization g S Sbar) (n : ℕ) : IsUnit (leadingSubmatrix g n).det := by
  have hdet :
      (leadingSubmatrix S n).det * (leadingSubmatrix g n).det = (leadingSubmatrix Sbar n).det := by
    rw [← Matrix.det_mul, h.leadingSubmatrix_mul n]
  have hSdet : (leadingSubmatrix S n).det = 1 := by
    rw [Matrix.det_of_isLowerTriangular (leadingSubmatrix S n)
      (isLowerTriangular_leadingSubmatrix h.1.1 n)]
    exact Finset.prod_eq_one fun i _ ↦ h.1.2 i.1
  have hSbardet : IsUnit (leadingSubmatrix Sbar n).det := by
    rw [Matrix.det_of_isUpperTriangular (isUpperTriangular_leadingSubmatrix h.2.1.1 n)]
    exact Finset.prod_induction _ IsUnit (fun _ _ ha hb ↦ ha.mul hb) isUnit_one
      fun i _ ↦ h.2.1.2 i.1
  rw [hSdet, one_mul] at hdet; rwa [hdet]

private theorem isUnit_of_prod_univ {n : ℕ} {f : Fin n → R} (h : IsUnit (∏ i : Fin n, f i))
    (i : Fin n) : IsUnit (f i) := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i)] at h
  exact isUnit_of_mul_isUnit_left h

private theorem finite_lu_exists_of_isUnit_det (g : Matrix ℕ ℕ R)
    (hg : ∀ n : ℕ, IsUnit (leadingSubmatrix g n).det) (n : ℕ) :
    ∃ Sₙ Sbarₙ : Matrix (Fin n) (Fin n) R,
      Sₙ.IsLowerTriangular ∧ (∀ i, Sₙ i i = 1) ∧
      Sbarₙ.IsUpperTriangular ∧ (∀ i, IsUnit (Sbarₙ i i)) ∧
      Sₙ * leadingSubmatrix g n = Sbarₙ := by
  let M : Matrix (Fin n) (Fin n) R := leadingSubmatrix g n
  have hminors : ∀ i : Fin n, IsUnit (M.toSquareBlockProp fun j ↦ j ≤ i).det := fun i ↦ by
    let e : Fin (i.1 + 1) ≃ {j : Fin n // j ≤ i} :=
      { toFun := fun k ↦ ⟨Fin.castLE (by omega) k, Fin.le_iff_val_le_val.mpr (by simp; omega)⟩
        invFun := fun j ↦ ⟨j.1.1, by have := Fin.le_iff_val_le_val.mp j.2; omega⟩
        left_inv := fun _ ↦ Fin.ext rfl
        right_inv := fun _ ↦ Subtype.ext (Fin.ext rfl) }
    have hdet : (M.toSquareBlockProp fun j ↦ j ≤ i).det = (leadingSubmatrix g (i.1 + 1)).det := by
      rw [← Matrix.det_submatrix_equiv_self e]; rfl
    rw [hdet]; exact hg (i.1 + 1)
  obtain ⟨L, D, U, hL, hD, _, hU, hDdet, hLDU⟩ :=
    (Matrix.exists_blockLDU_iff (b := (id : Fin n → Fin n)) M).mp hminors
  have hLinv := hL.inv
  have hLtri : L⁻¹.IsLowerTriangular := fun i j hij ↦
    hLinv.blockTriangular (OrderDual.toDual_lt_toDual.mpr hij)
  have hLdiag : ∀ i, L⁻¹ i i = 1 := fun i ↦ by
    simpa [Matrix.one_apply] using hLinv.apply_of_eq (i := i) (j := i) rfl
  have hDunit : ∀ i, IsUnit (D i i) :=
    isUnit_of_prod_univ ((Matrix.det_of_isUpperTriangular hD).symm ▸ hDdet)
  have hDUtri : (D * U).IsUpperTriangular := hD.mul hU.blockTriangular
  have hDUdiag : ∀ i, IsUnit ((D * U) i i) := fun i ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · have hUii : U i i = 1 := by
        simpa [Matrix.one_apply] using hU.apply_of_eq (i := i) (j := i) rfl
      rw [hUii, mul_one]; exact hDunit i
    · intro k _ hki; rcases lt_or_gt_of_ne hki with hki | hik
      · rw [hD hki, zero_mul]
      · rw [hU.blockTriangular hik, mul_zero]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  refine ⟨L⁻¹, D * U, hLtri, hLdiag, hDUtri, hDUdiag, ?_⟩
  calc L⁻¹ * M = L⁻¹ * (L * D * U) := by rw [hLDU]
    _ = (L⁻¹ * L) * (D * U) := by simp only [Matrix.mul_assoc]
    _ = D * U := by rw [Matrix.nonsing_inv_mul L hL.isUnit_det, Matrix.one_mul]

private theorem finite_lu_unique {n : ℕ} {M S₁ Sbar₁ S₂ Sbar₂ : Matrix (Fin n) (Fin n) R}
    (hS₁ : S₁.IsLowerTriangular) (hS₁d : ∀ i, S₁ i i = 1)
    (hSb₁ : Sbar₁.IsUpperTriangular) (hSb₁d : ∀ i, IsUnit (Sbar₁ i i)) (hM₁ : S₁ * M = Sbar₁)
    (hS₂ : S₂.IsLowerTriangular) (hS₂d : ∀ i, S₂ i i = 1)
    (hSb₂ : Sbar₂.IsUpperTriangular) (hM₂ : S₂ * M = Sbar₂) : S₁ = S₂ ∧ Sbar₁ = Sbar₂ := by
  have toB : ∀ {A : Matrix (Fin n) (Fin n) R}, A.IsLowerTriangular → (∀ i, A i i = 1) →
      A.BlockUnitriangular (OrderDual.toDual ∘ (id : Fin n → Fin n)) := fun hA hAd ↦
    Matrix.blockUnitriangular_iff.mpr ⟨fun _ _ h ↦ hA (OrderDual.toDual_lt_toDual.mp h),
      fun i j hij ↦ by
        rcases eq_or_ne i j with rfl | hne
        · simp [hAd i]
        · rw [Matrix.one_apply_ne hne]
          rcases lt_or_gt_of_ne hne with h | h <;>
            [exact hA h; exact absurd (OrderDual.toDual_inj.mp hij) h.ne']⟩
  have hS₁b := toB hS₁ hS₁d
  have hS₂b := toB hS₂ hS₂d
  have hS₁det : IsUnit S₁.det := hS₁b.isUnit_det
  have hSb₁det : IsUnit Sbar₁.det := by
    rw [Matrix.det_of_isUpperTriangular hSb₁]
    exact Finset.prod_induction _ IsUnit (fun _ _ ha hb ↦ ha.mul hb) isUnit_one fun i _ ↦ hSb₁d i
  let _ : Invertible S₁ := Matrix.invertibleOfIsUnitDet S₁ hS₁det
  let _ : Invertible Sbar₁ := Matrix.invertibleOfIsUnitDet Sbar₁ hSb₁det
  have hSV : S₂ * S₁⁻¹ = Sbar₂ * Sbar₁⁻¹ := by
    calc S₂ * S₁⁻¹ = (S₂ * S₁⁻¹) * (Sbar₁ * Sbar₁⁻¹) := by
          rw [Matrix.mul_nonsing_inv Sbar₁ hSb₁det, Matrix.mul_one]
      _ = (S₂ * ((S₁⁻¹ * S₁) * M)) * Sbar₁⁻¹ := by rw [← hM₁]; simp only [Matrix.mul_assoc]
      _ = Sbar₂ * Sbar₁⁻¹ := by rw [Matrix.nonsing_inv_mul S₁ hS₁det, Matrix.one_mul, hM₂]
  have hLb := hS₂b.mul hS₁b.inv
  have hUtri : (S₂ * S₁⁻¹).IsUpperTriangular := by
    rw [hSV]; exact hSb₂.mul (Matrix.blockTriangular_inv_of_blockTriangular hSb₁)
  have hprod_one : S₂ * S₁⁻¹ = 1 := by
    ext i j; rcases lt_trichotomy i j with hij | rfl | hij
    · rw [hLb.blockTriangular (OrderDual.toDual_lt_toDual.mpr hij), Matrix.one_apply_ne hij.ne]
    · simpa [Matrix.one_apply] using hLb.apply_of_eq (i := i) (j := i) rfl
    · rw [hUtri hij, Matrix.one_apply_ne hij.ne']
  have hS : S₁ = S₂ := by
    calc S₁ = (S₂ * S₁⁻¹) * S₁ := by rw [hprod_one, Matrix.one_mul]
      _ = S₂ := by rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul S₁ hS₁det, Matrix.mul_one]
  exact ⟨hS, by rw [← hM₁, ← hM₂, hS]⟩

private theorem submatrix_castLE_mul_of_isLowerTriangular {m n : ℕ} (hmn : m ≤ n)
    {A B : Matrix (Fin n) (Fin n) R} (hA : A.IsLowerTriangular) :
    (A * B).submatrix (Fin.castLE hmn) (Fin.castLE hmn) =
      A.submatrix (Fin.castLE hmn) (Fin.castLE hmn) *
        B.submatrix (Fin.castLE hmn) (Fin.castLE hmn) := by
  ext i j; simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  refine (Fintype.sum_of_injective (Fin.castLE hmn) (Fin.castLE_injective hmn) _ _ ?_
    (fun _ ↦ rfl)).symm
  intro k hk
  have hlt : Fin.castLE hmn i < k := by
    by_contra hle
    exact hk ⟨⟨k.1, lt_of_le_of_lt (Fin.le_iff_val_le_val.mp (not_lt.mp hle)) i.isLt⟩,
      Fin.ext rfl⟩
  have h0 : A (Fin.castLE hmn i) k = 0 := hA hlt; rw [h0, zero_mul]

/-- **Existence and uniqueness of Gauss–Borel factorization.** Over any commutative ring `R`, a
semi-infinite matrix `g : Matrix ℕ ℕ R` admits a unique factorization `S * g = Sbar` (with `S`
lower unitriangular and `Sbar` upper invertible) if and only if every leading principal minor
`(leadingSubmatrix g n).det` is a unit. -/
theorem existsUnique_isGaussBorelFactorization_iff (g : Matrix ℕ ℕ R) :
    (∃! p : Matrix ℕ ℕ R × Matrix ℕ ℕ R, IsGaussBorelFactorization g p.1 p.2) ↔
      ∀ n : ℕ, IsUnit (leadingSubmatrix g n).det := by
  constructor
  · rintro ⟨⟨S, Sbar⟩, h, -⟩ n; exact h.isUnit_det_leadingSubmatrix n
  · intro hg
    classical
    choose Sₙ Sbarₙ hSₙ_tri hSₙ_diag hSbₙ_tri hSbₙ_diag hmulₙ using
      finite_lu_exists_of_isUnit_det g hg
    have hcompat :
        ∀ {m n : ℕ} (hmn : m ≤ n) (i j : Fin m),
          Sₙ n (Fin.castLE hmn i) (Fin.castLE hmn j) = Sₙ m i j ∧
            Sbarₙ n (Fin.castLE hmn i) (Fin.castLE hmn j) = Sbarₙ m i j := by
      intro m n hmn i j
      have hM' :
          (Sₙ n).submatrix (Fin.castLE hmn) (Fin.castLE hmn) * leadingSubmatrix g m =
            (Sbarₙ n).submatrix (Fin.castLE hmn) (Fin.castLE hmn) := by
        rw [← leadingSubmatrix_submatrix_castLE g hmn,
          ← submatrix_castLE_mul_of_isLowerTriangular hmn (hSₙ_tri n), hmulₙ n]
      have hSsub : ((Sₙ n).submatrix (Fin.castLE hmn) (Fin.castLE hmn)).IsLowerTriangular :=
        fun a b (hab : a < b) ↦ hSₙ_tri n (Fin.lt_def.mpr hab)
      have hSbsub :
          ((Sbarₙ n).submatrix (Fin.castLE hmn) (Fin.castLE hmn)).IsUpperTriangular :=
        fun a b (hab : b < a) ↦ hSbₙ_tri n (Fin.lt_def.mpr hab)
      have heq := finite_lu_unique (hSₙ_tri m) (hSₙ_diag m) (hSbₙ_tri m) (hSbₙ_diag m) (hmulₙ m)
        hSsub (fun a ↦ hSₙ_diag n (Fin.castLE hmn a)) hSbsub hM'
      exact ⟨congrFun (congrFun heq.1.symm i) j, congrFun (congrFun heq.2.symm i) j⟩
    let S : Matrix ℕ ℕ R := Matrix.of fun i j ↦ Sₙ (max i j + 1) ⟨i, by omega⟩ ⟨j, by omega⟩
    let Sbar : Matrix ℕ ℕ R := Matrix.of fun i j ↦
      Sbarₙ (max i j + 1) ⟨i, by omega⟩ ⟨j, by omega⟩
    have hS_agree : ∀ (n : ℕ) (i j : Fin n), S i.1 j.1 = Sₙ n i j := fun n i j ↦
      (hcompat (by omega) ⟨i.1, by omega⟩ ⟨j.1, by omega⟩).1.symm
    have hSb_agree : ∀ (n : ℕ) (i j : Fin n), Sbar i.1 j.1 = Sbarₙ n i j := fun n i j ↦
      (hcompat (by omega) ⟨i.1, by omega⟩ ⟨j.1, by omega⟩).2.symm
    have hS_tri : S.IsLowerTriangular := fun i j (hij : i < j) ↦ by
      rw [hS_agree (max i j + 1) ⟨i, by omega⟩ ⟨j, by omega⟩]
      exact hSₙ_tri (max i j + 1) (Fin.lt_def.mpr hij)
    have hS_unit : IsLowerUnitriangular S := ⟨hS_tri, fun i ↦ by
      rw [hS_agree (i + 1) ⟨i, by omega⟩ ⟨i, by omega⟩]; exact hSₙ_diag (i + 1) _⟩
    have hSb_inv : IsUpperInvertible Sbar :=
      ⟨fun i j (hij : j < i) ↦ by
        rw [hSb_agree (max i j + 1) ⟨i, by omega⟩ ⟨j, by omega⟩]
        exact hSbₙ_tri (max i j + 1) (Fin.lt_def.mpr hij),
      fun i ↦ by rw [hSb_agree (i + 1) ⟨i, by omega⟩ ⟨i, by omega⟩]; exact hSbₙ_diag (i + 1) _⟩
    have hmul : mulFin S g = Sbar := by
      ext i j; let n : ℕ := max i j + 1
      have hlead : leadingSubmatrix (mulFin S g) n = leadingSubmatrix Sbar n := by
        rw [leadingSubmatrix_mulFin_of_isLowerTriangular hS_tri g n,
          show leadingSubmatrix S n = Sₙ n from Matrix.ext (hS_agree n),
          show leadingSubmatrix Sbar n = Sbarₙ n from Matrix.ext (hSb_agree n), hmulₙ n]
      simpa using congrFun (congrFun hlead ⟨i, by omega⟩) ⟨j, by omega⟩
    refine ⟨(S, Sbar), ⟨hS_unit, hSb_inv, hmul⟩, ?_⟩
    rintro ⟨S', Sbar'⟩ h'
    have heq := h'.eq_of_isGaussBorelFactorization ⟨hS_unit, hSb_inv, hmul⟩
    exact Prod.ext heq.1 heq.2

end CommRing

end GaussBorel

/-! ### 2. General semi-infinite block-splitting Christoffel–Darboux identity -/

section ChristoffelDarboux

private theorem sum_Ico_sum_range_eq_Icc_Ico {R : Type*} [CommRing R] (f : ℕ → ℕ → R)
    {l m M N : ℕ} (hMN : M + 1 ≤ N) (hvan : ∀ j < l, ∀ i ≥ l, ¬(m ≤ j ∧ i ≤ M) → f j i = 0) :
    ∑ i ∈ Finset.Ico l N, ∑ j ∈ Finset.range l, f j i =
      ∑ i ∈ Finset.Icc l M, ∑ j ∈ Finset.Ico m l, f j i := by
  trans ∑ i ∈ Finset.Icc l M, ∑ j ∈ Finset.range l, f j i
  · refine (Finset.sum_subset (fun i hi ↦ by rw [Finset.mem_Icc] at hi; rw [Finset.mem_Ico]; omega)
      fun i hi hnot ↦ ?_).symm
    rw [Finset.mem_Ico] at hi; rw [Finset.mem_Icc, not_and_or] at hnot
    refine Finset.sum_eq_zero fun j hj ↦ ?_; rw [Finset.mem_range] at hj
    exact hvan j hj i hi.1 fun ⟨_, _⟩ ↦ by rcases hnot with h | h <;> omega
  · refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [Finset.mem_Icc] at hi
    refine (Finset.sum_subset
      (fun j hj ↦ by rw [Finset.mem_Ico] at hj; exact Finset.mem_range.mpr hj.2)
      fun j hj hnot ↦ ?_).symm
    rw [Finset.mem_range] at hj; rw [Finset.mem_Ico, not_and_or] at hnot
    exact hvan j hj i hi.1 fun ⟨_, _⟩ ↦ by rcases hnot with h | h <;> omega

/-- **General semi-infinite block-splitting Christoffel–Darboux algebraic identity.**
For a row- and column-finite matrix `J : Matrix ℕ ℕ R` over a commutative ring `R`, right and left
eigenvectors `q` and `qbar`, and block support bounds `m₁ ≤ j, i ≤ M₁` for `j < l ≤ i` and
`j ≤ M₂, m₂ ≤ i` for `i < l ≤ j`, `(y - x) * ∑ k < l, qbar k * q k` equals the difference of
the upper-right and lower-left boundary block pairings. -/
theorem sub_mul_sum_eq_block_diff {R : Type*} [CommRing R]
    (J : Matrix ℕ ℕ R) (hJrow : J.IsRowFinite) (hJcol : J.IsColFinite)
    (q qbar : ℕ → R) (x y : R)
    (hq : mulVecFin J q = fun i ↦ y * q i) (hqbar : vecMulFin qbar J = fun j ↦ x * qbar j)
    (l m₁ M₁ m₂ M₂ : ℕ)
    (hUR : ∀ j i, j < l → l ≤ i → J j i ≠ 0 → m₁ ≤ j ∧ i ≤ M₁)
    (hLL : ∀ j i, l ≤ j → i < l → J j i ≠ 0 → j ≤ M₂ ∧ m₂ ≤ i) :
    (y - x) * (∑ k ∈ Finset.range l, qbar k * q k) =
      (∑ i ∈ Finset.Icc l M₁, ∑ j ∈ Finset.Ico m₁ l, qbar j * J j i * q i) -
        (∑ i ∈ Finset.Ico m₂ l, ∑ j ∈ Finset.Icc l M₂, qbar j * J j i * q i) := by
  classical
  let Urow : Finset ℕ := (Finset.range l).biUnion fun j ↦ (hJrow j).toFinset
  let Ucol : Finset ℕ := (Finset.range l).biUnion fun i ↦ (hJcol i).toFinset
  let N : ℕ := max l (max (M₁ + 1) (max (M₂ + 1) (max (Urow.sup id + 1) (Ucol.sup id + 1))))
  have hlN : l ≤ N := le_max_left _ _
  have hM₁N : M₁ + 1 ≤ N := by omega
  have hM₂N : M₂ + 1 ≤ N := by omega
  have hrow_sub : ∀ j ∈ Finset.range l, ∀ i, J j i * q i ≠ 0 → i ∈ Finset.range N :=
    fun j hj i hne ↦ Finset.mem_range.mpr (lt_of_le_of_lt (Finset.le_sup (f := id)
      (Finset.mem_biUnion.mpr ⟨j, hj, (hJrow j).mem_toFinset.mpr fun h0 ↦
        hne (by rw [h0, zero_mul])⟩)) (by omega : Urow.sup id < N))
  have hcol_sub : ∀ i ∈ Finset.range l, ∀ j, qbar j * J j i ≠ 0 → j ∈ Finset.range N :=
    fun i hi j hne ↦ Finset.mem_range.mpr (lt_of_le_of_lt (Finset.le_sup (f := id)
      (Finset.mem_biUnion.mpr ⟨i, hi, (hJcol i).mem_toFinset.mpr fun h0 ↦
        hne (by rw [h0, mul_zero])⟩)) (by omega : Ucol.sup id < N))
  have hsplit : ∀ f : ℕ → R,
      ∑ k ∈ Finset.range N, f k = (∑ k ∈ Finset.range l, f k) + ∑ k ∈ Finset.Ico l N, f k :=
    fun f ↦ by
      rw [Finset.range_eq_Ico, Finset.range_eq_Ico, Finset.sum_Ico_consecutive f (by omega) hlN]
  have hy_sum : y * (∑ k ∈ Finset.range l, qbar k * q k) =
      (∑ j ∈ Finset.range l, ∑ i ∈ Finset.range l, qbar j * J j i * q i) +
        (∑ j ∈ Finset.range l, ∑ i ∈ Finset.Ico l N, qbar j * J j i * q i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    calc y * (qbar j * q j) = qbar j * mulVecFin J q j := by rw [congrFun hq j]; ring
      _ = qbar j * ∑ i ∈ Finset.range N, J j i * q i := by
          rw [mulVecFin_eq_sum_of_support_subset J q j (hrow_sub j hj)]
      _ = ∑ i ∈ Finset.range N, qbar j * J j i * q i := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ (mul_assoc _ _ _).symm
      _ = _ := hsplit _
  have hx_sum : x * (∑ k ∈ Finset.range l, qbar k * q k) =
      (∑ i ∈ Finset.range l, ∑ j ∈ Finset.range l, qbar j * J j i * q i) +
        (∑ i ∈ Finset.range l, ∑ j ∈ Finset.Ico l N, qbar j * J j i * q i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    calc x * (qbar i * q i) = vecMulFin qbar J i * q i := by rw [congrFun hqbar i]; ring
      _ = (∑ j ∈ Finset.range N, qbar j * J j i) * q i := by
          rw [vecMulFin_eq_sum_of_support_subset qbar J i (hcol_sub i hi)]
      _ = ∑ j ∈ Finset.range N, qbar j * J j i * q i := Finset.sum_mul _ _ _
      _ = _ := hsplit _
  have hUR_eq : ∑ j ∈ Finset.range l, ∑ i ∈ Finset.Ico l N, qbar j * J j i * q i =
      ∑ i ∈ Finset.Icc l M₁, ∑ j ∈ Finset.Ico m₁ l, qbar j * J j i * q i := by
    rw [Finset.sum_comm]
    exact sum_Ico_sum_range_eq_Icc_Ico (fun j i ↦ qbar j * J j i * q i) hM₁N
      fun j hj i hi hnot ↦ by
        by_cases hJ0 : J j i = 0
        · rw [hJ0, mul_zero, zero_mul]
        · exact absurd (hUR j i hj hi hJ0) hnot
  have hLL_eq : ∑ i ∈ Finset.range l, ∑ j ∈ Finset.Ico l N, qbar j * J j i * q i =
      ∑ i ∈ Finset.Ico m₂ l, ∑ j ∈ Finset.Icc l M₂, qbar j * J j i * q i := by
    rw [Finset.sum_comm]
    calc ∑ j ∈ Finset.Ico l N, ∑ i ∈ Finset.range l, qbar j * J j i * q i
        = ∑ j ∈ Finset.Icc l M₂, ∑ i ∈ Finset.Ico m₂ l, qbar j * J j i * q i :=
          sum_Ico_sum_range_eq_Icc_Ico (fun i j ↦ qbar j * J j i * q i) hM₂N
            fun i hi j hj hnot ↦ by
              by_cases hJ0 : J j i = 0
              · rw [hJ0, mul_zero, zero_mul]
              · have h := hLL j i hj hi hJ0; exact absurd ⟨h.2, h.1⟩ hnot
      _ = ∑ i ∈ Finset.Ico m₂ l, ∑ j ∈ Finset.Icc l M₂, qbar j * J j i * q i := Finset.sum_comm
  rw [sub_mul, hy_sum, hx_sum, ← hUR_eq, ← hLL_eq,
    Finset.sum_comm (s := Finset.range l) (t := Finset.range l)]; ring

/-- Closed-interval (`Finset.Icc _ (l - 1)`) form of `sub_mul_sum_eq_block_diff` for `1 ≤ l`. -/
theorem sub_mul_sum_eq_block_diff_of_one_le {R : Type*} [CommRing R]
    (J : Matrix ℕ ℕ R) (hJrow : J.IsRowFinite) (hJcol : J.IsColFinite)
    (q qbar : ℕ → R) (x y : R)
    (hq : mulVecFin J q = fun i ↦ y * q i) (hqbar : vecMulFin qbar J = fun j ↦ x * qbar j)
    {l : ℕ} (hl : 1 ≤ l) (m₁ M₁ m₂ M₂ : ℕ)
    (hUR : ∀ j i, j < l → l ≤ i → J j i ≠ 0 → m₁ ≤ j ∧ i ≤ M₁)
    (hLL : ∀ j i, l ≤ j → i < l → J j i ≠ 0 → j ≤ M₂ ∧ m₂ ≤ i) :
    (y - x) * (∑ k ∈ Finset.range l, qbar k * q k) =
      (∑ i ∈ Finset.Icc l M₁, ∑ j ∈ Finset.Icc m₁ (l - 1), qbar j * J j i * q i) -
        (∑ i ∈ Finset.Icc m₂ (l - 1), ∑ j ∈ Finset.Icc l M₂, qbar j * J j i * q i) := by
  have hico₁ : Finset.Ico m₁ l = Finset.Icc m₁ (l - 1) := by ext k; simp; omega
  have hico₂ : Finset.Ico m₂ l = Finset.Icc m₂ (l - 1) := by ext k; simp; omega
  rw [← hico₁, ← hico₂]
  exact sub_mul_sum_eq_block_diff J hJrow hJcol q qbar x y hq hqbar l m₁ M₁ m₂ M₂ hUR hLL

end ChristoffelDarboux

/-! ### 3. Concrete nontrivial witnesses -/

section Witnesses

/-- Backward-difference lower unitriangular matrix over `ℚ`. -/
private def witnessLowerDiff : Matrix ℕ ℕ ℚ :=
  Matrix.of fun i j ↦ if i = j then 1 else if i = j + 1 then -1 else 0

/-- Bidiagonal upper-invertible matrix over `ℚ` with diagonal `2` and superdiagonal `1`. -/
private def witnessUpperBand : Matrix ℕ ℕ ℚ :=
  Matrix.of fun i j ↦ if i = j then 2 else if j = i + 1 then 1 else 0

/-- Explicit infinite non-triangular matrix `g = (witnessLowerDiff)⁻¹ * witnessUpperBand` over `ℚ`
with `g 0 1 ≠ 0` and `g 1 0 ≠ 0`. -/
private def witnessMatrix : Matrix ℕ ℕ ℚ :=
  Matrix.of fun i j ↦ if j = 0 then 2 else if j ≤ i then 3 else if j = i + 1 then 1 else 0

/-- The backward-difference matrix `witnessLowerDiff` is lower unitriangular. -/
private theorem witnessLowerDiff_isLowerUnitriangular : IsLowerUnitriangular witnessLowerDiff := by
  refine ⟨fun i j (hij : i < j) ↦ ?_, fun i ↦ by simp [witnessLowerDiff]⟩
  simp only [witnessLowerDiff, Matrix.of_apply]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij.ne,
    ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]

/-- The bidiagonal matrix `witnessUpperBand` is upper invertible. -/
private theorem witnessUpperBand_isUpperInvertible : IsUpperInvertible witnessUpperBand := by
  refine ⟨fun i j (hji : j < i) ↦ ?_, fun i ↦ ?_⟩
  · simp only [witnessUpperBand, Matrix.of_apply]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hji.ne',
      ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
  · simp only [witnessUpperBand, Matrix.of_apply, ↓reduceIte]
    exact isUnit_iff_ne_zero.mpr (by norm_num)

/-- Superdiagonal entry `witnessMatrix 0 1` is nonzero (`witnessMatrix` is not lower
triangular). -/
private theorem witnessMatrix_zero_one_ne_zero : witnessMatrix 0 1 ≠ 0 := by
  norm_num [witnessMatrix]

/-- Subdiagonal entry `witnessMatrix 1 0` is nonzero (`witnessMatrix` is not upper triangular). -/
private theorem witnessMatrix_one_zero_ne_zero : witnessMatrix 1 0 ≠ 0 := by
  norm_num [witnessMatrix]

private theorem sum_witnessLowerDiff_succ (f : ℕ → ℚ) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1 + 1), witnessLowerDiff (m + 1) k * f k = f (m + 1) - f m := by
  rw [Finset.sum_range_succ, Finset.sum_eq_single m]
  · simp [witnessLowerDiff]; ring
  · intro k hk hkm; rw [Finset.mem_range] at hk
    have h0 : witnessLowerDiff (m + 1) k = 0 := by
      simp only [witnessLowerDiff, Matrix.of_apply]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
        ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
    rw [h0, zero_mul]
  · intro hm; exact False.elim (hm (Finset.mem_range.mpr (Nat.lt_succ_self m)))

/-- Explicit Gauss–Borel factorization witness on an infinite non-triangular matrix over `ℚ`
with nonvanishing entries on both sides of the diagonal. -/
private theorem witnessMatrix_isGaussBorelFactorization :
    IsGaussBorelFactorization witnessMatrix witnessLowerDiff witnessUpperBand := by
  refine ⟨witnessLowerDiff_isLowerUnitriangular, witnessUpperBand_isUpperInvertible, ?_⟩
  ext i j
  rw [mulFin_eq_sum_of_isLowerTriangular witnessLowerDiff_isLowerUnitriangular.1]
  cases i with
  | zero =>
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, witnessLowerDiff,
      witnessMatrix, witnessUpperBand, Matrix.of_apply, ↓reduceIte, one_mul]
    rcases eq_or_ne j 0 with rfl | hj0
    · simp
    · rcases eq_or_ne j 1 with rfl | hj1
      · simp
      · simp [hj0, hj1, Ne.symm hj0]
  | succ m =>
    rw [sum_witnessLowerDiff_succ fun k ↦ witnessMatrix k j]
    simp only [witnessMatrix, witnessUpperBand, Matrix.of_apply]
    by_cases hj0 : j = 0
    · subst hj0; simp
    · by_cases hj1 : j ≤ m
      · simp [hj1, show j ≤ m + 1 by omega, show m + 1 ≠ j by omega, show j ≠ m + 2 by omega]
      · by_cases hj2 : j = m + 1
        · subst hj2; simp [hj1]; norm_num
        · by_cases hj3 : j = m + 2
          · subst hj3; simp [hj1, show ¬m + 2 ≤ m + 1 by omega]
          · simp [hj0, hj1, hj2, hj3, show ¬j ≤ m + 1 by omega, show m + 1 ≠ j by omega]

/-- Explicit entrywise formula for `lowerUnitriangInv witnessLowerDiff`: all `1`s on and below
the diagonal. -/
private theorem lowerUnitriangInv_witnessLowerDiff (i j : ℕ) :
    lowerUnitriangInv witnessLowerDiff i j = if j ≤ i then 1 else 0 := by
  symm
  let M : Matrix ℕ ℕ ℚ := Matrix.of fun a b ↦ if b ≤ a then 1 else 0
  have hmul : mulFin witnessLowerDiff M = 1 := by
    ext a b
    rw [mulFin_eq_sum_of_isLowerTriangular witnessLowerDiff_isLowerUnitriangular.1]
    cases a with
    | zero =>
      simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, witnessLowerDiff,
        Matrix.of_apply, ↓reduceIte, one_mul, M, Matrix.one_apply]
      by_cases hb : b = 0 <;> simp [hb, Ne.symm]
    | succ m =>
      rw [sum_witnessLowerDiff_succ fun k ↦ M k b]
      simp only [M, Matrix.of_apply, Matrix.one_apply]
      by_cases hbm : b ≤ m
      · simp [hbm, show b ≤ m + 1 by omega, show m + 1 ≠ b by omega]
      · by_cases hbe : b = m + 1
        · subst hbe; simp
        · simp [hbm, show ¬b ≤ m + 1 by omega, Ne.symm hbe]
  exact congrFun (congrFun (eq_lowerUnitriangInv_of_mulFin_eq_one M
    witnessLowerDiff_isLowerUnitriangular hmul) i) j

/-- Negative sharpness witness: a matrix with zero `(0, 0)` entry fails the leading-minor
criterion and therefore admits no Gauss–Borel factorization. -/
private theorem not_exists_isGaussBorelFactorization_zero_corner :
    ¬ ∃ S Sbar : Matrix ℕ ℕ ℚ,
      IsGaussBorelFactorization
        (Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 0 else if i = j then 1 else 0)
        S Sbar := by
  rintro ⟨S, Sbar, h⟩
  have hdet := h.isUnit_det_leadingSubmatrix 1
  have hzero :
      (leadingSubmatrix
        (Matrix.of fun i j : ℕ ↦ if i = 0 ∧ j = 0 then (0 : ℚ) else if i = j then 1 else 0)
        1).det = 0 := by rw [Matrix.det_fin_one]; simp
  rw [hzero] at hdet; exact not_isUnit_zero hdet

/-- Non-vacuity witness for `sub_mul_sum_eq_block_diff`: on the semi-infinite tridiagonal Jacobi
shift `J` over `ℚ`, `q k = k + 1` (`y = 2`) and `qbar k = (-1) ^ k * (k + 1)` (`x = -2`) satisfy
the full semi-infinite eigenvector equations and evaluate `sub_mul_sum_eq_block_diff` at `l = 2`. -/
private theorem witness_christoffel_darboux :
    let J : Matrix ℕ ℕ ℚ := Matrix.of fun j i ↦ if i = j + 1 ∨ j = i + 1 then 1 else 0
    let q : ℕ → ℚ := fun k ↦ (k : ℚ) + 1
    let qbar : ℕ → ℚ := fun k ↦ (-1 : ℚ) ^ k * ((k : ℚ) + 1)
    mulVecFin J q = (fun i ↦ (2 : ℚ) * q i) ∧
      vecMulFin qbar J = (fun j ↦ (-2 : ℚ) * qbar j) ∧
      ((2 : ℚ) - (-2)) * (∑ k ∈ Finset.range 2, qbar k * q k) =
        (∑ i ∈ Finset.Icc 2 2, ∑ j ∈ Finset.Ico 1 2, qbar j * J j i * q i) -
          (∑ i ∈ Finset.Ico 1 2, ∑ j ∈ Finset.Icc 2 2, qbar j * J j i * q i) ∧
      ((2 : ℚ) - (-2)) * (∑ k ∈ Finset.range 2, qbar k * q k) = -12 := by
  intro J q qbar
  have hJsymm : Jᵀ = J := by ext a b; simp [J, or_comm]
  have hJsupp : ∀ a b, J a b ≠ 0 → b ∈ ({a - 1, a + 1} : Finset ℕ) := fun a b hne ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra hnot; push Not at hnot
    exact hne (by simp only [J, Matrix.of_apply]; split_ifs with h <;> [omega; rfl])
  have hJrow : J.IsRowFinite := fun j ↦ ({j - 1, j + 1} : Finset ℕ).finite_toSet.subset
    fun i hi ↦ hJsupp j i hi
  have hJcol : J.IsColFinite := isRowFinite_transpose_iff.mp (hJsymm.symm ▸ hJrow)
  have hq : mulVecFin J q = fun i ↦ (2 : ℚ) * q i := by
    ext j
    rw [mulVecFin_eq_sum_of_support_subset J q j (s := {j - 1, j + 1})
      fun k hk ↦ hJsupp j k fun h0 ↦ hk (by rw [h0, zero_mul])]
    cases j with
    | zero => simp [J, q]; norm_num
    | succ m =>
      rw [Nat.add_sub_cancel, Finset.sum_pair (by omega : m ≠ m + 2),
        show J (m + 1) m = 1 by simp [J], show J (m + 1) (m + 2) = 1 by simp [J]]
      simp only [q, one_mul]; push_cast; ring
  have hqbar : vecMulFin qbar J = fun j ↦ (-2 : ℚ) * qbar j := by
    ext i
    rw [vecMulFin_eq_sum_of_support_subset qbar J i (s := {i - 1, i + 1})
      fun k hk ↦ hJsupp i k fun h0 ↦ hk (by
        have hJi : J k i = J i k := congrFun (congrFun hJsymm i) k
        rw [hJi, h0, mul_zero])]
    cases i with
    | zero => simp [J, qbar]; norm_num
    | succ m =>
      rw [Nat.add_sub_cancel, Finset.sum_pair (by omega : m ≠ m + 2),
        show J m (m + 1) = 1 by simp [J], show J (m + 2) (m + 1) = 1 by simp [J]]
      have hp : (-1 : ℚ) ^ (m + 2) = (-1 : ℚ) ^ m := by
        rw [pow_add, show (-1 : ℚ) ^ 2 = 1 by norm_num, mul_one]
      simp only [qbar, mul_one, hp, pow_succ]; push_cast; ring
  have hcd := sub_mul_sum_eq_block_diff J hJrow hJcol q qbar (-2) 2 hq hqbar 2 1 2 1 2
    (fun j i hj hi hne ↦ by
      have := hJsupp j i hne; simp only [Finset.mem_insert, Finset.mem_singleton] at this; omega)
    (fun j i hj hi hne ↦ by
      have := hJsupp j i hne; simp only [Finset.mem_insert, Finset.mem_singleton] at this; omega)
  refine ⟨hq, hqbar, hcd, ?_⟩; norm_num [q, qbar, Finset.sum_range_succ]

end Witnesses

end SemiInfinite

end PaperLib.Matrix
