/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Matrix.PZeroMatrix

/-!
# Principal Pivot Transforms and Tucker's Principal Minor Formula

For `A : Matrix ι ι R` over a commutative ring `R` and `s : Finset ι`, this module defines the
**principal pivot transform** `PaperLib.Matrix.principalPivotTransform A s` and proves under
standard Lean axioms:

1. Entrywise/boundary `@[simp]` formulas, finite-superset restriction, and canonical `2 × 2`
   Schur-complement block decompositions.
2. The coordinate-swap linear-system characterization `y = A *ᵥ x ↔ s.piecewise x y =
   principalPivotTransform A s *ᵥ s.piecewise y x`, uniqueness, involution, and transpose
   conjugation.
3. Diagonal-projection factorization and **Tucker's principal minor formula** over commutative rings
   and fields, together with determinant and principal-minor subset-sum corollaries.
4. Closure of `Matrix.IsPMatrix` and `Matrix.IsP0Matrix` under principal pivot transforms and
   concrete `Fin 2` and `[Nontrivial ι]` separation and sharpness witnesses.

## Main definitions

* `PaperLib.Matrix.principalPivotTransform`: the principal pivot transform of `A` on `s`.

## Main results

* Entrywise, boundary, and block formulas: `PaperLib.Matrix.principalPivotTransform_def`,
  `PaperLib.Matrix.principalPivotTransform_apply_mem_mem`,
  `PaperLib.Matrix.principalPivotTransform_apply_mem_notMem`,
  `PaperLib.Matrix.principalPivotTransform_apply_notMem_mem`,
  `PaperLib.Matrix.principalPivotTransform_apply_notMem_notMem`,
  `PaperLib.Matrix.submatrix_principalPivotTransform_self`,
  `PaperLib.Matrix.principalPivotTransform_empty`,
  `PaperLib.Matrix.principalPivotTransform_univ`,
  `PaperLib.Matrix.isUnit_submatrix_coe_iff_isUnit_principalMinor`,
  `PaperLib.Matrix.principalPivotTransform_submatrix_of_subset`,
  `PaperLib.Matrix.principalPivotTransform_submatrix_sumCompl`,
  `PaperLib.Matrix.fromBlocks_principalPivotTransform_inl`.
* Coordinate swap, uniqueness, involution, and transpose:
  `PaperLib.Matrix.mulVec_eq_iff_principalPivotTransform_mulVec_eq`,
  `PaperLib.Matrix.eq_principalPivotTransform_of_forall_mulVec_iff`,
  `PaperLib.Matrix.principalMinor_principalPivotTransform_self_mul`,
  `PaperLib.Matrix.mul_principalMinor_principalPivotTransform_self`,
  `PaperLib.Matrix.isUnit_principalMinor_principalPivotTransform_self`,
  `PaperLib.Matrix.principalPivotTransform_principalPivotTransform`,
  `PaperLib.Matrix.transpose_principalPivotTransform`.
* Projection factorization and Tucker's formula:
  `PaperLib.Matrix.det_diagonal_compl_sub_mul_diagonal`,
  `PaperLib.Matrix.diagonal_compl_sub_mul_diagonal_mul_principalPivotTransform`,
  `PaperLib.Matrix.diagonal_compl_sub_mul_principalPivotTransform_sub`,
  `PaperLib.Matrix.principalMinor_mul_principalMinor_principalPivotTransform`,
  `PaperLib.Matrix.principalMinor_principalPivotTransform_mul`,
  `PaperLib.Matrix.principalMinor_mul_det_principalPivotTransform`,
  `PaperLib.Matrix.principalMinor_mul_sum_principalMinor_principalPivotTransform`,
  `PaperLib.Matrix.principalMinor_principalPivotTransform`,
  `PaperLib.Matrix.det_principalPivotTransform`.
* `P`-matrix and `P₀`-matrix closure and concrete witnesses:
  `PaperLib.Matrix.IsPMatrix.principalMinor_pos_of_finset`,
  `PaperLib.Matrix.IsPMatrix.isUnit_principalMinor`,
  `PaperLib.Matrix.IsPMatrix.principalPivotTransform`,
  `PaperLib.Matrix.IsP0Matrix.principalMinor_pos_of_ne_zero`,
  `PaperLib.Matrix.IsP0Matrix.principalPivotTransform`,
  `PaperLib.Matrix.principalPivotTransform_ones_fin_two`,
  `PaperLib.Matrix.exists_principalPivotTransform_ones_fin_two_not_isPMatrix`,
  `PaperLib.Matrix.exists_isPMatrix_principalPivotTransform_ne`,
  `PaperLib.Matrix.exists_principalPivotTransform_principalPivotTransform_ne`.

## References

* A. W. Tucker, *A combinatorial equivalence of matrices*, Proc. Sympos. Appl. Math. **10**
  (1960), 129–140, `doi:10.1090/psapm/010/0114760`.
* M. J. Tsatsomeros, *Principal pivot transforms: properties and applications*, Linear Algebra
  Appl. **307** (2000), 151–165, `doi:10.1016/s0024-3795(99)00281-5`.
* F. Zhang, *The Schur Complement and Its Applications*, Springer, New York, 2005,
  `doi:10.1007/b105056`.
* A. Berman and R. J. Plemmons, *Nonnegative Matrices in the Mathematical Sciences*, Classics in
  Applied Mathematics **9**, SIAM, Philadelphia, 1994, `doi:10.1137/1.9781611971262`.

## Tags

principal pivot transform, Tucker formula, Schur complement, P-matrix, P0-matrix
-/

public section

open _root_.Matrix
open scoped Matrix

namespace PaperLib.Matrix

/-! ### Definition, entry formulas, and `2 × 2` block decomposition -/

section Definition

variable {ι R : Type*} [DecidableEq ι] [CommRing R]

/-- The **principal pivot transform** of `A : Matrix ι ι R` with respect to `s : Finset ι`. -/
@[expose] noncomputable def principalPivotTransform (A : Matrix ι ι R) (s : Finset ι) :
    Matrix ι ι R :=
  let A_s : Matrix s s R := A.submatrix Subtype.val Subtype.val
  of fun i j ↦
    if hi : i ∈ s then
      if hj : j ∈ s then A_s⁻¹ ⟨i, hi⟩ ⟨j, hj⟩ else -((A_s⁻¹ *ᵥ fun k : s ↦ A k.1 j) ⟨i, hi⟩)
    else
      if hj : j ∈ s then (vecMul (fun k : s ↦ A i k.1) A_s⁻¹) ⟨j, hj⟩
      else A i j - dotProduct (fun k : s ↦ A i k.1) (A_s⁻¹ *ᵥ fun k : s ↦ A k.1 j)

/-- Definitional expansion of `PaperLib.Matrix.principalPivotTransform`. -/
theorem principalPivotTransform_def (A : Matrix ι ι R) (s : Finset ι) :
    principalPivotTransform A s = let A_s : Matrix s s R := A.submatrix Subtype.val Subtype.val
      of fun i j ↦ if hi : i ∈ s then
          if hj : j ∈ s then A_s⁻¹ ⟨i, hi⟩ ⟨j, hj⟩ else -((A_s⁻¹ *ᵥ fun k : s ↦ A k.1 j) ⟨i, hi⟩)
        else if hj : j ∈ s then (vecMul (fun k : s ↦ A i k.1) A_s⁻¹) ⟨j, hj⟩
          else A i j - dotProduct (fun k : s ↦ A i k.1) (A_s⁻¹ *ᵥ fun k : s ↦ A k.1 j) := rfl

/-- Entry of `principalPivotTransform A s` on `s × s`. -/
@[simp, grind =]
theorem principalPivotTransform_apply_mem_mem (A : Matrix ι ι R) {s : Finset ι} {i j : ι}
    (hi : i ∈ s) (hj : j ∈ s) : principalPivotTransform A s i j =
      (A.submatrix (Subtype.val : s → ι) (Subtype.val : s → ι))⁻¹ ⟨i, hi⟩ ⟨j, hj⟩ := by
  simp [principalPivotTransform_def, hi, hj]

/-- Entry of `principalPivotTransform A s` on `s × sᶜ`. -/
@[simp, grind =]
theorem principalPivotTransform_apply_mem_notMem (A : Matrix ι ι R) {s : Finset ι} {i j : ι}
    (hi : i ∈ s) (hj : j ∉ s) : principalPivotTransform A s i j =
      -(((A.submatrix (Subtype.val : s → ι) (Subtype.val : s → ι))⁻¹ *ᵥ
        fun k : s ↦ A k.1 j) ⟨i, hi⟩) := by simp [principalPivotTransform_def, hi, hj]

/-- Entry of `principalPivotTransform A s` on `sᶜ × s`. -/
@[simp, grind =]
theorem principalPivotTransform_apply_notMem_mem (A : Matrix ι ι R) {s : Finset ι} {i j : ι}
    (hi : i ∉ s) (hj : j ∈ s) : principalPivotTransform A s i j =
      (vecMul (fun k : s ↦ A i k.1)
        (A.submatrix (Subtype.val : s → ι) (Subtype.val : s → ι))⁻¹) ⟨j, hj⟩ := by
  simp [principalPivotTransform_def, hi, hj]

/-- Entry of `principalPivotTransform A s` on `sᶜ × sᶜ`. -/
@[simp, grind =]
theorem principalPivotTransform_apply_notMem_notMem (A : Matrix ι ι R) {s : Finset ι} {i j : ι}
    (hi : i ∉ s) (hj : j ∉ s) : principalPivotTransform A s i j =
      A i j - dotProduct (fun k : s ↦ A i k.1)
        ((A.submatrix (Subtype.val : s → ι) (Subtype.val : s → ι))⁻¹ *ᵥ fun k : s ↦ A k.1 j) := by
  simp [principalPivotTransform_def, hi, hj]

/-- The `s × s` principal submatrix of `principalPivotTransform A s` is `(A[s, s])⁻¹`. -/
@[simp, grind =]
theorem submatrix_principalPivotTransform_self (A : Matrix ι ι R) (s : Finset ι) :
    (principalPivotTransform A s).submatrix (Subtype.val : s → ι) (Subtype.val : s → ι) =
      (A.submatrix (Subtype.val : s → ι) (Subtype.val : s → ι))⁻¹ := by
  ext i j; exact principalPivotTransform_apply_mem_mem A i.2 j.2

/-- Pivoting on `∅` leaves `A` unchanged. -/
@[simp, grind =]
theorem principalPivotTransform_empty (A : Matrix ι ι R) : principalPivotTransform A ∅ = A := by
  ext i j; simp [dotProduct]

/-- Pivoting on `Finset.univ` yields `A⁻¹`. -/
@[simp, grind =]
theorem principalPivotTransform_univ [Fintype ι] (A : Matrix ι ι R) :
    principalPivotTransform A Finset.univ = A⁻¹ := by
  let e : ↥(Finset.univ : Finset ι) ≃ ι := Equiv.subtypeUnivEquiv Finset.mem_univ
  ext i j; rw [principalPivotTransform_apply_mem_mem A (Finset.mem_univ i) (Finset.mem_univ j)]
  exact congr_fun₂ (A.inv_submatrix_equiv e e) ⟨i, Finset.mem_univ i⟩ ⟨j, Finset.mem_univ j⟩

/-- The `s × s` principal submatrix of `A` is a unit iff `A.principalMinor s` is a unit in `R`. -/
theorem isUnit_submatrix_coe_iff_isUnit_principalMinor (A : Matrix ι ι R) (s : Finset ι) :
    IsUnit (A.submatrix (Subtype.val : s → ι) (Subtype.val : s → ι)) ↔
      IsUnit (A.principalMinor s) := by rw [isUnit_iff_isUnit_det, principalMinor_def]

/-- When `A.principalMinor s` is a unit, `(principalPivotTransform A s).principalMinor s *
A.principalMinor s = 1`. -/
theorem principalMinor_principalPivotTransform_self_mul {A : Matrix ι ι R} {s : Finset ι}
    (hs : IsUnit (A.principalMinor s)) :
    (principalPivotTransform A s).principalMinor s * A.principalMinor s = 1 := by
  rw [principalMinor_def] at hs ⊢
  rw [submatrix_principalPivotTransform_self A s, principalMinor_def]
  exact (A.submatrix (Subtype.val : s → ι) (Subtype.val : s → ι)).det_nonsing_inv_mul_det hs

/-- Commuted form of `PaperLib.Matrix.principalMinor_principalPivotTransform_self_mul`. -/
theorem mul_principalMinor_principalPivotTransform_self {A : Matrix ι ι R} {s : Finset ι}
    (hs : IsUnit (A.principalMinor s)) :
    A.principalMinor s * (principalPivotTransform A s).principalMinor s = 1 := by
  rw [mul_comm, principalMinor_principalPivotTransform_self_mul hs]

/-- When `A.principalMinor s` is a unit, `(principalPivotTransform A s).principalMinor s` is a
unit. -/
theorem isUnit_principalMinor_principalPivotTransform_self {A : Matrix ι ι R} {s : Finset ι}
    (hs : IsUnit (A.principalMinor s)) : IsUnit ((principalPivotTransform A s).principalMinor s) :=
  .of_mul_eq_one _ (principalMinor_principalPivotTransform_self_mul hs)

/-- Restricting `principalPivotTransform A s` to `u ⊇ s` agrees with pivoting `A[u, u]` on
`s.subtype (· ∈ u)`. -/
theorem principalPivotTransform_submatrix_of_subset (A : Matrix ι ι R) {s u : Finset ι}
    (hsu : s ⊆ u) :
    (principalPivotTransform A s).submatrix (Subtype.val : u → ι) (Subtype.val : u → ι) =
      principalPivotTransform (A.submatrix (Subtype.val : u → ι) (Subtype.val : u → ι))
        (s.subtype (· ∈ u)) := by
  let s' : Finset u := s.subtype (· ∈ u)
  let Ms : Matrix s s R := A.submatrix Subtype.val Subtype.val
  let f : s' ≃ s := ⟨fun k ↦ ⟨k.1.1, Finset.mem_subtype.mp k.2⟩,
    fun k ↦ ⟨⟨k.1, hsu k.2⟩, Finset.mem_subtype.mpr k.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hinv : ((A.submatrix (Subtype.val : u → ι) (Subtype.val : u → ι)).submatrix
      (Subtype.val : s' → u) (Subtype.val : s' → u))⁻¹ = Ms⁻¹.submatrix f f :=
    Ms.inv_submatrix_equiv f f
  ext i j; change principalPivotTransform A s i.1 j.1 =
    principalPivotTransform (A.submatrix (Subtype.val : u → ι) (Subtype.val : u → ι)) s' i j
  by_cases hi : i.1 ∈ s <;> by_cases hj : j.1 ∈ s
  · rw [principalPivotTransform_apply_mem_mem _ hi hj, principalPivotTransform_apply_mem_mem _
      (Finset.mem_subtype.mpr hi) (Finset.mem_subtype.mpr hj), hinv]; rfl
  · rw [principalPivotTransform_apply_mem_notMem _ hi hj, principalPivotTransform_apply_mem_notMem _
      (Finset.mem_subtype.mpr hi) (fun h ↦ hj (Finset.mem_subtype.mp h)), hinv]
    simp only [mulVec, dotProduct, submatrix_apply, neg_inj]
    exact (f.sum_comp fun k : s ↦ Ms⁻¹ ⟨i.1, hi⟩ k * A k.1 j.1).symm
  · rw [principalPivotTransform_apply_notMem_mem _ hi hj, principalPivotTransform_apply_notMem_mem _
      (fun h ↦ hi (Finset.mem_subtype.mp h)) (Finset.mem_subtype.mpr hj), hinv]
    simp only [vecMul, dotProduct, submatrix_apply]
    exact (f.sum_comp fun k : s ↦ A i.1 k.1 * Ms⁻¹ k ⟨j.1, hj⟩).symm
  · rw [principalPivotTransform_apply_notMem_notMem _ hi hj,
      principalPivotTransform_apply_notMem_notMem _ (fun h ↦ hi (Finset.mem_subtype.mp h))
        (fun h ↦ hj (Finset.mem_subtype.mp h)), hinv]
    simp only [submatrix_apply, sub_right_inj, mulVec, dotProduct]
    refine (f.sum_comp fun k : s ↦ A i.1 k.1 * ∑ l : s, Ms⁻¹ k l * A l.1 j.1).symm.trans ?_
    exact Finset.sum_congr rfl fun k _ ↦ congrArg (A i.1 k.1.1 * ·)
      (f.sum_comp fun l : s ↦ Ms⁻¹ (f k) l * A l.1 j.1).symm

/-- Canonical `2 × 2` block decomposition of `principalPivotTransform A s` under
`Equiv.sumCompl (· ∈ s) : {i // i ∈ s} ⊕ {i // i ∉ s} ≃ ι`. -/
theorem principalPivotTransform_submatrix_sumCompl (A : Matrix ι ι R) (s : Finset ι) :
    let A₁₁ : Matrix {i // i ∈ s} {i // i ∈ s} R := A.submatrix Subtype.val Subtype.val
    let A₁₂ : Matrix {i // i ∈ s} {i // i ∉ s} R := A.submatrix Subtype.val Subtype.val
    let A₂₁ : Matrix {i // i ∉ s} {i // i ∈ s} R := A.submatrix Subtype.val Subtype.val
    let A₂₂ : Matrix {i // i ∉ s} {i // i ∉ s} R := A.submatrix Subtype.val Subtype.val
    (principalPivotTransform A s).submatrix (Equiv.sumCompl (· ∈ s)) (Equiv.sumCompl (· ∈ s)) =
      fromBlocks A₁₁⁻¹ (-(A₁₁⁻¹ * A₁₂)) (A₂₁ * A₁₁⁻¹) (A₂₂ - A₂₁ * A₁₁⁻¹ * A₁₂) := by
  intro A₁₁ A₁₂ A₂₁ A₂₂; ext (i | i) (j | j)
  · exact principalPivotTransform_apply_mem_mem A i.2 j.2
  · exact principalPivotTransform_apply_mem_notMem A i.2 j.2
  · exact principalPivotTransform_apply_notMem_mem A i.2 j.2
  · change principalPivotTransform A s i.1 j.1 = A₂₂ i j - (A₂₁ * A₁₁⁻¹ * A₁₂) i j
    rw [principalPivotTransform_apply_notMem_notMem A i.2 j.2, dotProduct_mulVec]; rfl

/-- Canonical `2 × 2` block formula for
`principalPivotTransform (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂)` with respect to
`Finset.univ.map Function.Embedding.inl`. -/
theorem fromBlocks_principalPivotTransform_inl {κ₁ κ₂ : Type*} [Fintype κ₁] [DecidableEq κ₁]
    [DecidableEq κ₂] (A₁₁ : Matrix κ₁ κ₁ R) (A₁₂ : Matrix κ₁ κ₂ R) (A₂₁ : Matrix κ₂ κ₁ R)
    (A₂₂ : Matrix κ₂ κ₂ R) :
    principalPivotTransform (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂)
        (Finset.univ.map Function.Embedding.inl) =
      fromBlocks A₁₁⁻¹ (-(A₁₁⁻¹ * A₁₂)) (A₂₁ * A₁₁⁻¹) (A₂₂ - A₂₁ * A₁₁⁻¹ * A₁₂) := by
  let M := fromBlocks A₁₁ A₁₂ A₂₁ A₂₂; let s : Finset (κ₁ ⊕ κ₂) := Finset.univ.map .inl
  let e₁ : κ₁ ≃ {x // x ∈ s} := ⟨fun i ↦ ⟨Sum.inl i, Finset.mem_map_of_mem _ (Finset.mem_univ i)⟩,
    fun x ↦ (Finset.mem_map.mp x.2).choose, fun i ↦ Sum.inl.inj (Finset.mem_map.mp
      (Finset.mem_map_of_mem Function.Embedding.inl (Finset.mem_univ i))).choose_spec.2,
    fun x ↦ Subtype.ext (Finset.mem_map.mp x.2).choose_spec.2⟩
  let e₂ : κ₂ ≃ {x // x ∉ s} := ⟨fun j ↦ ⟨Sum.inr j, by simp [s]⟩, fun x ↦ match h : x.1 with
      | Sum.inl i => (x.2 (h ▸ Finset.mem_map_of_mem _ (Finset.mem_univ i))).elim | Sum.inr j => j,
    fun _ ↦ rfl, fun ⟨x, hx⟩ ↦ by
      rcases x with i | j; exacts [(hx (Finset.mem_map_of_mem _ (Finset.mem_univ i))).elim, rfl]⟩
  have hre : principalPivotTransform M s = ((principalPivotTransform M s).submatrix
      (Equiv.sumCompl (· ∈ s)) (Equiv.sumCompl (· ∈ s))).submatrix
      (Equiv.sumCongr e₁ e₂) (Equiv.sumCongr e₁ e₂) := by ext (x | x) (y | y) <;> rfl
  change principalPivotTransform M s = _
  rw [hre, principalPivotTransform_submatrix_sumCompl M s]
  have hinv11 : (M.submatrix (Subtype.val : s → κ₁ ⊕ κ₂) (Subtype.val : s → κ₁ ⊕ κ₂))⁻¹.submatrix
      e₁ e₁ = A₁₁⁻¹ := by rw [← inv_submatrix_equiv]; rfl
  ext (i | i) (j | j)
  · exact congr_fun₂ hinv11 i j
  · exact congrArg Neg.neg (congr_fun₂ ((submatrix_mul_equiv _ _ _ e₁ _).symm.trans
      (congr_arg₂ _ hinv11 rfl)) i j)
  · exact congr_fun₂ ((submatrix_mul_equiv _ _ _ e₁ _).symm.trans (congr_arg₂ _ rfl hinv11)) i j
  · refine congr_arg₂ Sub.sub rfl (congr_fun₂ ((submatrix_mul_equiv _ _ _ e₁ _).symm.trans ?_) i j)
    exact congr_arg₂ _ ((submatrix_mul_equiv _ _ _ e₁ _).symm.trans (congr_arg₂ _ rfl hinv11)) rfl

end Definition

/-! ### Coordinate-swap characterization, uniqueness, involution, and transpose -/

section CoordinateSwap

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

omit [DecidableEq ι] in
private lemma submatrix_equiv_mulVec {κ : Type*} [Fintype κ] (M : Matrix ι ι R) (e : κ ≃ ι)
    (v : ι → R) : (M.submatrix e e) *ᵥ (v ∘ e) = (M *ᵥ v) ∘ e := by
  ext r; simp only [mulVec, dotProduct, submatrix_apply, Function.comp_apply]
  exact e.sum_comp (fun c ↦ M (e r) c * v c)

omit [Fintype ι] [CommRing R] in
private lemma piecewise_piecewise_swap_left {α : Type*} (s : Finset ι) (z w : ι → α) :
    s.piecewise (s.piecewise z w) (s.piecewise w z) = z := by
  ext i; by_cases hi : i ∈ s <;> simp [hi]

omit [Fintype ι] [CommRing R] in
private lemma piecewise_piecewise_swap_right {α : Type*} (s : Finset ι) (z w : ι → α) :
    s.piecewise (s.piecewise w z) (s.piecewise z w) = w := by
  ext i; by_cases hi : i ∈ s <;> simp [hi]

/-- **Coordinate-swap characterization of the principal pivot transform**: when
`A.principalMinor s` is a unit, `y = A *ᵥ x` holds iff
`s.piecewise x y = principalPivotTransform A s *ᵥ s.piecewise y x`. -/
theorem mulVec_eq_iff_principalPivotTransform_mulVec_eq {A : Matrix ι ι R} {s : Finset ι}
    (hs : IsUnit (A.principalMinor s)) (x y : ι → R) :
    y = A *ᵥ x ↔ s.piecewise x y = principalPivotTransform A s *ᵥ s.piecewise y x := by
  -- Step 1: Decompose `A`, `x`, and `y` along `Equiv.sumCompl (· ∈ s)`.
  let e : {i // i ∈ s} ⊕ {i // i ∉ s} ≃ ι := Equiv.sumCompl (· ∈ s)
  let A₁₁ : Matrix {i // i ∈ s} {i // i ∈ s} R := A.submatrix Subtype.val Subtype.val
  let A₁₂ : Matrix {i // i ∈ s} {i // i ∉ s} R := A.submatrix Subtype.val Subtype.val
  let A₂₁ : Matrix {i // i ∉ s} {i // i ∈ s} R := A.submatrix Subtype.val Subtype.val
  let A₂₂ : Matrix {i // i ∉ s} {i // i ∉ s} R := A.submatrix Subtype.val Subtype.val
  have hA₁₁ : IsUnit A₁₁.det := by simpa [A₁₁, principalMinor_def] using hs
  let x₁ (i : {i // i ∈ s}) := x i.1; let x₂ (i : {i // i ∉ s}) := x i.1
  let y₁ (i : {i // i ∈ s}) := y i.1; let y₂ (i : {i // i ∉ s}) := y i.1
  have hx : x ∘ e = Sum.elim x₁ x₂ := by ext (i | i) <;> rfl
  have hy : y ∘ e = Sum.elim y₁ y₂ := by ext (i | i) <;> rfl
  have hxy : s.piecewise x y ∘ e = Sum.elim x₁ y₂ := by
    ext (i | i); exacts [s.piecewise_eq_of_mem x y i.2, s.piecewise_eq_of_notMem x y i.2]
  have hyx : s.piecewise y x ∘ e = Sum.elim y₁ x₂ := by
    ext (i | i); exacts [s.piecewise_eq_of_mem y x i.2, s.piecewise_eq_of_notMem y x i.2]
  have hcomp_eq (u v : ι → R) : (u = v) ↔ (u ∘ e = v ∘ e) :=
    ⟨fun h ↦ h ▸ rfl, fun h ↦ funext fun i ↦ by simpa using congr_fun h (e.symm i)⟩
  have hsum_eq (u₁ v₁ : {i // i ∈ s} → R) (u₂ v₂ : {i // i ∉ s} → R) :
      (Sum.elim u₁ u₂ = Sum.elim v₁ v₂) ↔ (u₁ = v₁ ∧ u₂ = v₂) :=
    ⟨fun h ↦ ⟨funext fun i ↦ congr_fun h (Sum.inl i), funext fun i ↦ congr_fun h (Sum.inr i)⟩,
      fun ⟨h₁, h₂⟩ ↦ funext fun | Sum.inl i => congr_fun h₁ i | Sum.inr i => congr_fun h₂ i⟩
  have hA_sub : A.submatrix e e = fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ := by ext (i | i) (j | j) <;> rfl
  -- Step 2: Reduce both systems to equivalent `2 × 2` block equations.
  have hlhs : (y = A *ᵥ x) ↔ (y₁ = A₁₁ *ᵥ x₁ + A₁₂ *ᵥ x₂ ∧ y₂ = A₂₁ *ᵥ x₁ + A₂₂ *ᵥ x₂) := by
    rw [hcomp_eq, ← submatrix_equiv_mulVec A e x, hx, hy, hA_sub, fromBlocks_mulVec, hsum_eq]; rfl
  have hrhs : (s.piecewise x y = principalPivotTransform A s *ᵥ s.piecewise y x) ↔
      (x₁ = A₁₁⁻¹ *ᵥ y₁ + -(A₁₁⁻¹ * A₁₂) *ᵥ x₂ ∧
        y₂ = (A₂₁ * A₁₁⁻¹) *ᵥ y₁ + (A₂₂ - A₂₁ * A₁₁⁻¹ * A₁₂) *ᵥ x₂) := by
    rw [hcomp_eq, ← submatrix_equiv_mulVec _ e, hxy, hyx,
      principalPivotTransform_submatrix_sumCompl A s, fromBlocks_mulVec, hsum_eq]; rfl
  -- Step 3: Invert the `A₁₁` block and verify both implications.
  rw [hlhs, hrhs]; refine ⟨fun ⟨h₁, h₂⟩ ↦ ⟨?_, ?_⟩, fun ⟨h₁, h₂⟩ ↦ ⟨?_, ?_⟩⟩
  · rw [h₁, mulVec_add, mulVec_mulVec, mulVec_mulVec, neg_mulVec, A₁₁.nonsing_inv_mul hA₁₁,
      one_mulVec, add_neg_cancel_right]
  · rw [h₁, h₂, mulVec_add, sub_eq_add_neg, add_mulVec, neg_mulVec, mulVec_mulVec, mulVec_mulVec,
      _root_.Matrix.mul_assoc, A₁₁.nonsing_inv_mul hA₁₁, _root_.Matrix.mul_one]; abel
  · rw [h₁, mulVec_add, neg_mulVec, mulVec_neg, mulVec_mulVec, A₁₁.mul_nonsing_inv hA₁₁, one_mulVec,
      mulVec_mulVec, ← _root_.Matrix.mul_assoc, A₁₁.mul_nonsing_inv hA₁₁, _root_.Matrix.one_mul]
    abel
  · rw [h₁, h₂, mulVec_add, neg_mulVec, mulVec_neg, sub_eq_add_neg, add_mulVec, neg_mulVec,
      mulVec_mulVec, mulVec_mulVec, _root_.Matrix.mul_assoc]; abel

/-- **Uniqueness of the principal pivot transform**: any matrix `B` satisfying
`y = A *ᵥ x ↔ s.piecewise x y = B *ᵥ s.piecewise y x` for all `x, y` equals
`principalPivotTransform A s`. -/
theorem eq_principalPivotTransform_of_forall_mulVec_iff {A : Matrix ι ι R} {s : Finset ι}
    (hs : IsUnit (A.principalMinor s)) {B : Matrix ι ι R}
    (hB : ∀ x y : ι → R, y = A *ᵥ x ↔ s.piecewise x y = B *ᵥ s.piecewise y x) :
    B = principalPivotTransform A s := by
  have hmulVec : ∀ w : ι → R, B *ᵥ w = principalPivotTransform A s *ᵥ w := fun w ↦ by
    let z : ι → R := principalPivotTransform A s *ᵥ w
    let x : ι → R := s.piecewise z w; let y : ι → R := s.piecewise w z
    have hxy : s.piecewise x y = z := piecewise_piecewise_swap_left s z w
    have hyx : s.piecewise y x = w := piecewise_piecewise_swap_right s z w
    have hy : y = A *ᵥ x :=
      (mulVec_eq_iff_principalPivotTransform_mulVec_eq hs x y).mpr (by rw [hxy, hyx])
    have hBz : s.piecewise x y = B *ᵥ s.piecewise y x := (hB x y).mp hy
    rw [hxy, hyx] at hBz; exact hBz.symm
  ext i j; simpa [mulVec_single_one] using congr_fun (hmulVec (Pi.single j 1)) i

/-- Transposition conjugates `PaperLib.Matrix.principalPivotTransform` by
`diagonal (s.piecewise (-1) 1)`. -/
theorem transpose_principalPivotTransform (A : Matrix ι ι R) (s : Finset ι) :
    (principalPivotTransform A s)ᵀ =
      diagonal (s.piecewise (-1 : ι → R) 1) * principalPivotTransform Aᵀ s *
        diagonal (s.piecewise (-1 : ι → R) 1) := by
  let A_s : Matrix s s R := A.submatrix Subtype.val Subtype.val
  have hAs_inv : (Aᵀ.submatrix (Subtype.val : s → ι) (Subtype.val : s → ι))⁻¹ = A_s⁻¹ᵀ :=
    (transpose_nonsing_inv A_s).symm
  ext i j; rw [transpose_apply, mul_diagonal, diagonal_mul]
  by_cases hi : i ∈ s <;> by_cases hj : j ∈ s
  · simp [hi, hj, hAs_inv, A_s]
  · simp only [principalPivotTransform_apply_notMem_mem A hj hi,
      principalPivotTransform_apply_mem_notMem Aᵀ hi hj, hAs_inv, s.piecewise_eq_of_mem _ _ hi,
      s.piecewise_eq_of_notMem _ _ hj, Pi.neg_apply, Pi.one_apply, vecMul, mulVec, dotProduct,
      transpose_apply, A_s, neg_one_mul, neg_neg, mul_one]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  · simp only [principalPivotTransform_apply_mem_notMem A hj hi,
      principalPivotTransform_apply_notMem_mem Aᵀ hi hj, hAs_inv, s.piecewise_eq_of_notMem _ _ hi,
      s.piecewise_eq_of_mem _ _ hj, Pi.neg_apply, Pi.one_apply, vecMul, mulVec, dotProduct,
      transpose_apply, A_s, one_mul, mul_neg_one, neg_inj]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  · simp only [principalPivotTransform_apply_notMem_notMem A hj hi,
      principalPivotTransform_apply_notMem_notMem Aᵀ hi hj, hAs_inv,
      s.piecewise_eq_of_notMem _ _ hi, s.piecewise_eq_of_notMem _ _ hj, Pi.one_apply, one_mul,
      mul_one, transpose_apply, sub_right_inj, mulVec, dotProduct, A_s, Finset.mul_sum]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      ring

end CoordinateSwap

section Involution

variable {ι R : Type*} [DecidableEq ι] [CommRing R]

private lemma map_subtype_eq_of_subset {t u : Finset ι} (htu : t ⊆ u) :
    (t.subtype (· ∈ u)).map ⟨Subtype.val, Subtype.val_injective⟩ = t := by
  ext x; simp only [Finset.mem_map, Finset.mem_subtype, Function.Embedding.coeFn_mk]
  exact ⟨fun ⟨_, ha, hax⟩ ↦ hax ▸ ha, fun hx ↦ ⟨⟨x, htu hx⟩, hx, rfl⟩⟩

private lemma principalMinor_submatrix_subtype (A : Matrix ι ι R) {t u : Finset ι} (htu : t ⊆ u) :
    (A.submatrix (Subtype.val : u → ι) (Subtype.val : u → ι)).principalMinor (t.subtype (· ∈ u)) =
      A.principalMinor t := by
  let emb : u ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
  change (A.submatrix emb emb).principalMinor (t.subtype (· ∈ u)) = _
  rw [principalMinor_submatrix, map_subtype_eq_of_subset htu]

/-- **Involution property**: applying `principalPivotTransform · s` twice when
`A.principalMinor s` is a unit recovers `A` (for arbitrary index types `ι`). -/
theorem principalPivotTransform_principalPivotTransform {A : Matrix ι ι R} {s : Finset ι}
    (hs : IsUnit (A.principalMinor s)) :
    principalPivotTransform (principalPivotTransform A s) s = A := by
  ext i j; let u : Finset ι := s ∪ {i, j}
  have hsu : s ⊆ u := Finset.subset_union_left
  let s' : Finset u := s.subtype (· ∈ u)
  let A_u : Matrix u u R := A.submatrix Subtype.val Subtype.val
  have hs' : IsUnit (A_u.principalMinor s') := by
    simpa [A_u, s', principalMinor_submatrix_subtype A hsu] using hs
  have hfin : principalPivotTransform (principalPivotTransform A_u s') s' = A_u := by
    symm; refine eq_principalPivotTransform_of_forall_mulVec_iff
      (isUnit_principalMinor_principalPivotTransform_self hs') fun x y ↦ ?_
    have hpx := piecewise_piecewise_swap_left s' y x
    have hpy := piecewise_piecewise_swap_right s' y x
    simpa [hpx, hpy] using (mulVec_eq_iff_principalPivotTransform_mulVec_eq hs'
      (s'.piecewise y x) (s'.piecewise x y)).symm
  have h3 := congr_fun₂ (principalPivotTransform_submatrix_of_subset
    (principalPivotTransform A s) hsu) ⟨i, Finset.mem_union_right _ (by simp)⟩
    ⟨j, Finset.mem_union_right _ (by simp)⟩
  rw [principalPivotTransform_submatrix_of_subset A hsu, hfin] at h3; exact h3

end Involution

/-! ### Projection factorization and Tucker's principal minor formula -/

section TuckerFintype

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- Block-triangular determinant evaluation: for any `M : Matrix ι ι R` and `u : Finset ι`,
`det (E_{uᶜ} - M E_u) = (-1) ^ u.card * M.principalMinor u`. -/
theorem det_diagonal_compl_sub_mul_diagonal (M : Matrix ι ι R) (u : Finset ι) :
    (diagonal (u.piecewise (0 : ι → R) 1) - M * diagonal (u.piecewise (1 : ι → R) 0)).det =
      (-1 : R) ^ u.card * M.principalMinor u := by
  let e : {i // i ∈ u} ⊕ {i // i ∉ u} ≃ ι := Equiv.sumCompl (· ∈ u)
  rw [← det_submatrix_equiv_self e]
  have hblocks : (diagonal (u.piecewise (0 : ι → R) 1) -
      M * diagonal (u.piecewise (1 : ι → R) 0)).submatrix e e =
      fromBlocks (-(M.submatrix (Subtype.val : u → ι) (Subtype.val : u → ι))) 0
        (-(M.submatrix (Subtype.val : {i // i ∉ u} → ι) (Subtype.val : u → ι))) 1 := by
    ext (r | r) (c | c)
    · change diagonal (u.piecewise (0 : ι → R) 1) r.1 c.1 -
          (M * diagonal (u.piecewise (1 : ι → R) 0)) r.1 c.1 = -M r.1 c.1
      by_cases hrc : r.1 = c.1 <;> simp [mul_diagonal, hrc, c.2]
    · change diagonal (u.piecewise (0 : ι → R) 1) r.1 c.1 -
          (M * diagonal (u.piecewise (1 : ι → R) 0)) r.1 c.1 = 0
      simp [mul_diagonal, diagonal_apply_ne _ (fun h : r.1 = c.1 ↦ c.2 (h ▸ r.2)), c.2]
    · change diagonal (u.piecewise (0 : ι → R) 1) r.1 c.1 -
          (M * diagonal (u.piecewise (1 : ι → R) 0)) r.1 c.1 = -M r.1 c.1
      simp [mul_diagonal, diagonal_apply_ne _ (fun h : r.1 = c.1 ↦ r.2 (h.symm ▸ c.2)), c.2]
    · change diagonal (u.piecewise (0 : ι → R) 1) r.1 c.1 -
          (M * diagonal (u.piecewise (1 : ι → R) 0)) r.1 c.1 =
        (1 : Matrix {i // i ∉ u} {i // i ∉ u} R) r c
      by_cases hrc : r = c
      · subst hrc; simp [mul_diagonal, r.2]
      · simp [mul_diagonal, diagonal_apply_ne _ (Subtype.coe_ne_coe.mpr hrc), one_apply_ne hrc, c.2]
  rw [hblocks, det_fromBlocks_zero₁₂, det_one, mul_one, det_neg, Fintype.card_coe,
    ← principalMinor_def]

/-- Linear-projection relation `(E_{sᶜ} - A E_s) * principalPivotTransform A s = -E_s + A E_{sᶜ}`
when `A.principalMinor s` is a unit. -/
theorem diagonal_compl_sub_mul_diagonal_mul_principalPivotTransform {A : Matrix ι ι R}
    {s : Finset ι} (hs : IsUnit (A.principalMinor s)) :
    (diagonal (s.piecewise (0 : ι → R) 1) - A * diagonal (s.piecewise (1 : ι → R) 0)) *
        principalPivotTransform A s =
      -diagonal (s.piecewise (1 : ι → R) 0) + A * diagonal (s.piecewise (0 : ι → R) 1) := by
  let e₀ : ι → R := s.piecewise 0 1; let e₁ : ι → R := s.piecewise 1 0
  have hmulVec : ∀ w : ι → R,
      ((diagonal e₀ - A * diagonal e₁) * principalPivotTransform A s) *ᵥ w =
        (-diagonal e₁ + A * diagonal e₀) *ᵥ w := fun w ↦ by
    let z : ι → R := principalPivotTransform A s *ᵥ w
    let x : ι → R := s.piecewise z w; let y : ι → R := s.piecewise w z
    have hxy : s.piecewise x y = z := piecewise_piecewise_swap_left s z w
    have hyx : s.piecewise y x = w := piecewise_piecewise_swap_right s z w
    have hy : y = A *ᵥ x :=
      (mulVec_eq_iff_principalPivotTransform_mulVec_eq hs x y).mpr (by rw [hxy, hyx])
    have hx_d : x = diagonal e₁ *ᵥ z + diagonal e₀ *ᵥ w := by
      ext i; by_cases hi : i ∈ s <;> simp [x, e₀, e₁, hi, mulVec_diagonal]
    have hy_d : y = diagonal e₁ *ᵥ w + diagonal e₀ *ᵥ z := by
      ext i; by_cases hi : i ∈ s <;> simp [y, e₀, e₁, hi, mulVec_diagonal]
    rw [hx_d, hy_d, A.mulVec_add, mulVec_mulVec z A, mulVec_mulVec w A] at hy
    rw [← mulVec_mulVec, sub_eq_add_neg, add_mulVec, neg_mulVec, add_mulVec, neg_mulVec]
    change diagonal e₀ *ᵥ z + -((A * diagonal e₁) *ᵥ z) =
      -(diagonal e₁ *ᵥ w) + (A * diagonal e₀) *ᵥ w
    ext i; have hi := congr_fun hy i
    simp only [Pi.add_apply, Pi.neg_apply] at hi ⊢; linear_combination hi
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · simpa [e₀, e₁, mulVec_single_one, diagonal_apply, Pi.single_apply] using
      congr_fun (hmulVec (Pi.single i 1)) i
  · simpa [e₀, e₁, mulVec_single_one, diagonal_apply, Pi.single_apply, hij, hij.symm] using
      congr_fun (hmulVec (Pi.single j 1)) i

/-- Symmetric-difference projection factorization:
`(E_{sᶜ} - A E_s)(E_{tᶜ} - principalPivotTransform A s * E_t) = E_{(s ∆ t)ᶜ} - A E_{s ∆ t}`
when `A.principalMinor s` is a unit. -/
theorem diagonal_compl_sub_mul_principalPivotTransform_sub {A : Matrix ι ι R} {s : Finset ι}
    (hs : IsUnit (A.principalMinor s)) (t : Finset ι) :
    (diagonal (s.piecewise (0 : ι → R) 1) - A * diagonal (s.piecewise (1 : ι → R) 0)) *
        (diagonal (t.piecewise (0 : ι → R) 1) -
          principalPivotTransform A s * diagonal (t.piecewise (1 : ι → R) 0)) =
      diagonal ((symmDiff s t).piecewise (0 : ι → R) 1) -
        A * diagonal ((symmDiff s t).piecewise (1 : ι → R) 0) := by
  have hdiag_compl : diagonal (s.piecewise (0 : ι → R) 1) * diagonal (t.piecewise (0 : ι → R) 1) +
      diagonal (s.piecewise (1 : ι → R) 0) * diagonal (t.piecewise (1 : ι → R) 0) =
      diagonal ((symmDiff s t).piecewise (0 : ι → R) 1) := by
    ext i j; rcases eq_or_ne i j with rfl | hij
    · by_cases his : i ∈ s <;> by_cases hit : i ∈ t <;> simp [Finset.mem_symmDiff, his, hit]
    · simp [hij]
  have hdiag_symm : diagonal (s.piecewise (1 : ι → R) 0) * diagonal (t.piecewise (0 : ι → R) 1) +
      diagonal (s.piecewise (0 : ι → R) 1) * diagonal (t.piecewise (1 : ι → R) 0) =
      diagonal ((symmDiff s t).piecewise (1 : ι → R) 0) := by
    ext i j; rcases eq_or_ne i j with rfl | hij
    · by_cases his : i ∈ s <;> by_cases hit : i ∈ t <;> simp [Finset.mem_symmDiff, his, hit]
    · simp [hij]
  rw [_root_.Matrix.mul_sub, _root_.Matrix.sub_mul, ← _root_.Matrix.mul_assoc,
    diagonal_compl_sub_mul_diagonal_mul_principalPivotTransform hs, _root_.Matrix.add_mul,
    _root_.Matrix.neg_mul, _root_.Matrix.mul_assoc, _root_.Matrix.mul_assoc, ← hdiag_compl,
    ← hdiag_symm, _root_.Matrix.mul_add]; abel

end TuckerFintype

section TuckerCommRing

variable {ι R : Type*} [DecidableEq ι] [CommRing R]

/-- **Tucker's principal minor formula**: when `A.principalMinor s` is a unit in a commutative
ring `R`, `A.principalMinor s * (principalPivotTransform A s).principalMinor t =
A.principalMinor (symmDiff s t)`. -/
theorem principalMinor_mul_principalMinor_principalPivotTransform {A : Matrix ι ι R} {s : Finset ι}
    (hs : IsUnit (A.principalMinor s)) (t : Finset ι) :
    A.principalMinor s * (principalPivotTransform A s).principalMinor t =
      A.principalMinor (symmDiff s t) := by
  -- Step 1: Restrict `A` and `principalPivotTransform A s` to the finite union `u = s ∪ t`.
  let u : Finset ι := s ∪ t
  have hsu : s ⊆ u := Finset.subset_union_left; have htu : t ⊆ u := Finset.subset_union_right
  let s' : Finset u := s.subtype (· ∈ u); let t' : Finset u := t.subtype (· ∈ u)
  let A_u : Matrix u u R := A.submatrix Subtype.val Subtype.val
  have hs_eq : A_u.principalMinor s' = A.principalMinor s :=
    principalMinor_submatrix_subtype A hsu
  have ht_eq : (principalPivotTransform A_u s').principalMinor t' =
      (principalPivotTransform A s).principalMinor t := by
    rw [← principalPivotTransform_submatrix_of_subset A hsu]
    exact principalMinor_submatrix_subtype (principalPivotTransform A s) htu
  have hst_eq : A_u.principalMinor (symmDiff s' t') = A.principalMinor (symmDiff s t) := by
    have hsymm : symmDiff s' t' = (symmDiff s t).subtype (· ∈ u) := by
      ext x; simp [s', t', Finset.mem_symmDiff]
    rw [hsymm]
    exact principalMinor_submatrix_subtype A Finset.symmDiff_subset_union
  -- Step 2: Apply the finite projection factorization and cancel signs `(-1) ^ |s' ∆ t'|`.
  rw [← hs_eq, ← ht_eq, ← hst_eq]; have hs' : IsUnit (A_u.principalMinor s') := hs_eq.symm ▸ hs
  have hcard : s'.card + t'.card = (symmDiff s' t').card + 2 * (s' ∩ t').card := by
    have h1 := Finset.card_sdiff_add_card_inter s' t'
    have h2 := Finset.card_sdiff_add_card_inter t' s'
    have h3 : (symmDiff s' t').card = (s' \ t').card + (t' \ s').card := by
      rw [Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
    rw [Finset.inter_comm] at h2; omega
  have hsign : (-1 : R) ^ (s'.card + t'.card) = (-1 : R) ^ (symmDiff s' t').card := by
    rw [hcard, pow_add, pow_mul]; simp
  have hdet :=
    congrArg _root_.Matrix.det (diagonal_compl_sub_mul_principalPivotTransform_sub hs' t')
  rw [det_mul, det_diagonal_compl_sub_mul_diagonal, det_diagonal_compl_sub_mul_diagonal,
    det_diagonal_compl_sub_mul_diagonal] at hdet
  have hdet' : (-1 : R) ^ (symmDiff s' t').card *
      (A_u.principalMinor s' * (principalPivotTransform A_u s').principalMinor t') =
      (-1 : R) ^ (symmDiff s' t').card * A_u.principalMinor (symmDiff s' t') :=
    (by rw [← hsign, pow_add]; ring : _ = ((-1 : R) ^ s'.card * A_u.principalMinor s') *
      ((-1 : R) ^ t'.card * (principalPivotTransform A_u s').principalMinor t')).trans hdet
  have hcancel (x : R) : (-1 : R) ^ (symmDiff s' t').card *
      ((-1 : R) ^ (symmDiff s' t').card * x) = x := by
    rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  rw [← hcancel (A_u.principalMinor s' * _), hdet', hcancel]

/-- Commuted form of **Tucker's principal minor formula**. -/
theorem principalMinor_principalPivotTransform_mul {A : Matrix ι ι R} {s : Finset ι}
    (hs : IsUnit (A.principalMinor s)) (t : Finset ι) :
    (principalPivotTransform A s).principalMinor t * A.principalMinor s =
      A.principalMinor (symmDiff s t) := by
  rw [mul_comm, principalMinor_mul_principalMinor_principalPivotTransform hs t]

/-- Full-determinant specialization of Tucker's formula (`t = Finset.univ`). -/
theorem principalMinor_mul_det_principalPivotTransform [Fintype ι] {A : Matrix ι ι R}
    {s : Finset ι} (hs : IsUnit (A.principalMinor s)) :
    A.principalMinor s * (principalPivotTransform A s).det = A.principalMinor sᶜ := by
  rw [← principalMinor_univ, principalMinor_mul_principalMinor_principalPivotTransform hs]
  congr 1; ext x; simp [Finset.mem_symmDiff]

/-- Principal-minor subset-sum identity for `PaperLib.Matrix.principalPivotTransform`. -/
theorem principalMinor_mul_sum_principalMinor_principalPivotTransform [Fintype ι]
    {A : Matrix ι ι R} {s : Finset ι} (hs : IsUnit (A.principalMinor s)) :
    A.principalMinor s * ∑ t : Finset ι, (principalPivotTransform A s).principalMinor t =
      ∑ u : Finset ι, A.principalMinor u := by
  rw [Finset.mul_sum]; simp_rw [principalMinor_mul_principalMinor_principalPivotTransform hs]
  let e : Finset ι ≃ Finset ι :=
    ⟨symmDiff s, symmDiff s, symmDiff_symmDiff_cancel_left s, symmDiff_symmDiff_cancel_left s⟩
  exact Fintype.sum_equiv e (fun t ↦ A.principalMinor (e t)) (fun u ↦ A.principalMinor u)
    fun _ ↦ rfl

end TuckerCommRing

section TuckerField

variable {ι F : Type*} [DecidableEq ι] [Field F]

/-- **Tucker's principal minor formula over a field**. -/
theorem principalMinor_principalPivotTransform {A : Matrix ι ι F} {s : Finset ι}
    (hs : A.principalMinor s ≠ 0) (t : Finset ι) : (principalPivotTransform A s).principalMinor t =
      A.principalMinor (symmDiff s t) / A.principalMinor s := by
  rw [eq_div_iff hs, principalMinor_principalPivotTransform_mul hs.isUnit t]

/-- **Determinant of a principal pivot transform over a field**. -/
theorem det_principalPivotTransform [Fintype ι] {A : Matrix ι ι F} {s : Finset ι}
    (hs : A.principalMinor s ≠ 0) :
    (principalPivotTransform A s).det = A.principalMinor sᶜ / A.principalMinor s := by
  rw [eq_div_iff hs, mul_comm, principalMinor_mul_det_principalPivotTransform hs.isUnit]

end TuckerField

/-! ### `Matrix.IsPMatrix` closure and concrete witnesses -/

section PMatrixClosure

/-- Every finite principal minor of a P-matrix over an ordered commutative ring with `0 < 1` is
strictly positive. -/
theorem IsPMatrix.principalMinor_pos_of_finset {ι R : Type*} [DecidableEq ι] [CommRing R]
    [PartialOrder R] [ZeroLEOneClass R] [NeZero (1 : R)] {A : Matrix ι ι R} (hA : A.IsPMatrix)
    (s : Finset ι) : 0 < A.principalMinor s :=
  s.eq_empty_or_nonempty.elim (fun h ↦ h ▸ principalMinor_empty A ▸ zero_lt_one)
    hA.principalMinor_pos

/-- Over a linearly ordered field, every finite principal minor of a P-matrix is a unit. -/
theorem IsPMatrix.isUnit_principalMinor {ι R : Type*} [DecidableEq ι] [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] {A : Matrix ι ι R} (hA : A.IsPMatrix) (s : Finset ι) :
    IsUnit (A.principalMinor s) := (IsPMatrix.principalMinor_pos_of_finset hA s).ne'.isUnit

/-- **Invariance of P-matrices under principal pivot transforms**. -/
theorem IsPMatrix.principalPivotTransform {ι R : Type*} [DecidableEq ι] [Field R]
    [LinearOrder R] [IsStrictOrderedRing R] {A : Matrix ι ι R} (hA : A.IsPMatrix)
    (s : Finset ι) : (principalPivotTransform A s).IsPMatrix := by
  rw [isPMatrix_iff]; intro t _
  have hs := IsPMatrix.principalMinor_pos_of_finset hA s
  rw [principalMinor_principalPivotTransform hs.ne' t]
  exact div_pos (IsPMatrix.principalMinor_pos_of_finset hA (symmDiff s t)) hs

/-- Every nonzero finite principal minor of a P₀-matrix over a linearly ordered ring is strictly
positive. -/
theorem IsP0Matrix.principalMinor_pos_of_ne_zero {ι R : Type*} [DecidableEq ι] [CommRing R]
    [LinearOrder R] {A : Matrix ι ι R} (hA : A.IsP0Matrix) {s : Finset ι}
    (hs : A.principalMinor s ≠ 0) : 0 < A.principalMinor s :=
  lt_of_le_of_ne (hA.principalMinor_nonneg s) hs.symm

/-- **Invariance of P₀-matrices under principal pivot transforms** with nonsingular pivot block. -/
theorem IsP0Matrix.principalPivotTransform {ι R : Type*} [DecidableEq ι] [Field R]
    [LinearOrder R] [IsStrictOrderedRing R] {A : Matrix ι ι R} (hA : A.IsP0Matrix)
    {s : Finset ι} (hs : A.principalMinor s ≠ 0) : (principalPivotTransform A s).IsP0Matrix := by
  rw [isP0Matrix_iff]; intro t
  rw [principalMinor_principalPivotTransform hs t]
  exact div_nonneg (hA.principalMinor_nonneg (symmDiff s t))
    (IsP0Matrix.principalMinor_pos_of_ne_zero hA hs).le

end PMatrixClosure

section Witnesses

/-- Concrete `Fin 2` evaluation: `principalPivotTransform (Matrix.of ![![1, 1], ![1, 1]]) {0} =
Matrix.of ![![1, -1], ![1, 0]]`. -/
theorem principalPivotTransform_ones_fin_two :
    principalPivotTransform (Matrix.of ![![(1 : ℝ), 1], ![1, 1]]) {0} =
      Matrix.of ![![(1 : ℝ), -1], ![1, 0]] := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1], ![1, 1]]
  let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), -1], ![1, 0]]
  have hu : IsUnit (B.principalMinor {0}) := by simp [B]
  symm; refine eq_principalPivotTransform_of_forall_mulVec_iff hu fun x y ↦ ?_
  have hpw0 (u v : Fin 2 → ℝ) : ({0} : Finset (Fin 2)).piecewise u v 0 = u 0 :=
    Finset.piecewise_eq_of_mem _ _ _ (by simp)
  have hpw1 (u v : Fin 2 → ℝ) : ({0} : Finset (Fin 2)).piecewise u v 1 = v 1 :=
    Finset.piecewise_eq_of_notMem _ _ _ (by decide)
  constructor <;> intro h <;> ext i <;> fin_cases i <;>
    have h0 := congr_fun h 0 <;> have h1 := congr_fun h 1 <;>
    dsimp only [B, C] at h0 h1 ⊢ <;>
    simp only [mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, of_apply, cons_val,
      Fin.zero_eta, Fin.mk_one, hpw0, hpw1] at h0 h1 ⊢ <;>
    linarith

/-- Separation witness on `Matrix (Fin 2) (Fin 2) ℝ`: `B = Matrix.of ![![1, 1], ![1, 1]]` is
singular with unit `{0}`-principal minor, and `principalPivotTransform B {0}` has nonnegative
principal minors yet is neither symmetric nor a P-matrix. -/
theorem exists_principalPivotTransform_ones_fin_two_not_isPMatrix :
    ∃ B : Matrix (Fin 2) (Fin 2) ℝ, B.det = 0 ∧ IsUnit (B.principalMinor {0}) ∧
      (∀ u : Finset (Fin 2), 0 ≤ (principalPivotTransform B {0}).principalMinor u) ∧
      ¬ (principalPivotTransform B {0}).IsSymm ∧ ¬ (principalPivotTransform B {0}).IsPMatrix := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1], ![1, 1]]
  have hdet : B.det = 0 := by rw [det_fin_two]; norm_num [B]
  have hb0 : B.principalMinor {0} = 1 := by simp [B]
  refine ⟨B, hdet, hb0 ▸ one_ne_zero.isUnit, fun u ↦ ?_, ?_, ?_⟩
  · rw [principalMinor_principalPivotTransform (by rw [hb0]; exact one_ne_zero) u, hb0, div_one]
    let v : Finset (Fin 2) := symmDiff {0} u; change 0 ≤ B.principalMinor v
    rcases v.eq_empty_or_nonempty with he | hv
    · rw [he]; simp
    · by_cases hcard : v.card = 1
      · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard
        rw [hi]; fin_cases i <;> norm_num [B, principalMinor_singleton]
      · have hle : v.card ≤ 2 := by simpa [Fintype.card_fin] using Finset.card_le_univ v
        have hpos : 0 < v.card := Finset.Nonempty.card_pos hv
        rw [Finset.eq_univ_of_card v (by rw [Fintype.card_fin]; omega), principalMinor_univ, hdet]
  · rw [principalPivotTransform_ones_fin_two]
    exact fun hsymm ↦ by have h01 := congr_fun₂ hsymm 0 1; norm_num at h01
  · rw [principalPivotTransform_ones_fin_two]
    exact fun hP ↦ by have h11 := hP.diag_pos 1; norm_num at h11

/-- Generic `[Nontrivial]` non-vacuity witness: every finite nontrivial index type `ι` admits a
real P-matrix `A` and nonempty proper `s` whose principal pivot transform is a P-matrix distinct
from both `A` and `A⁻¹`. -/
theorem exists_isPMatrix_principalPivotTransform_ne {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nontrivial ι] :
    ∃ (A : Matrix ι ι ℝ) (s : Finset ι),
      s.Nonempty ∧ s ≠ Finset.univ ∧ A.IsPMatrix ∧ (principalPivotTransform A s).IsPMatrix ∧
        principalPivotTransform A s ≠ A ∧ principalPivotTransform A s ≠ A⁻¹ := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne ι
  let A : Matrix ι ι ℝ := diagonal fun _ ↦ (2 : ℝ); let s : Finset ι := {a}
  have hP : A.IsPMatrix := isPMatrix_diagonal_iff.mpr fun _ ↦ by norm_num
  have hne_A : principalPivotTransform A s ≠ A := fun h ↦ by
    have hm := mul_principalMinor_principalPivotTransform_self
      (IsPMatrix.isUnit_principalMinor hP s)
    rw [h] at hm; norm_num [s, A, principalMinor_singleton] at hm
  have hne_inv : principalPivotTransform A s ≠ A⁻¹ := fun h ↦ by
    have hbb := congr_fun₂ h b b
    have hb_not : b ∉ s := by simp [s, hab.symm]
    have hrow : (fun k : s ↦ A b k.1) = 0 := funext fun k ↦ by
      simp [A, Finset.mem_singleton.mp k.2, hab.symm]
    have hinv : A⁻¹ = diagonal fun _ ↦ (2⁻¹ : ℝ) :=
      inv_eq_left_inv (by dsimp [A]; rw [diagonal_mul_diagonal]; simp [← diagonal_one])
    rw [principalPivotTransform_apply_notMem_notMem A hb_not hb_not, hrow, zero_dotProduct,
      sub_zero, hinv] at hbb; norm_num [A] at hbb
  have hs_proper : s ≠ Finset.univ := fun h ↦
    hab.symm (Finset.mem_singleton.mp (by have hb : b ∈ s := h.symm ▸ Finset.mem_univ b; exact hb))
  exact ⟨A, s, Finset.singleton_nonempty a, hs_proper, hP, IsPMatrix.principalPivotTransform hP s,
    hne_A, hne_inv⟩

/-- Hypothesis-sharpness witness: dropping `IsUnit (A.principalMinor s)` breaks the involution law
`principalPivotTransform (principalPivotTransform A s) s = A`. -/
theorem exists_principalPivotTransform_principalPivotTransform_ne :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (s : Finset (Fin 2)),
      ¬ IsUnit (A.principalMinor s) ∧
        principalPivotTransform (principalPivotTransform A s) s ≠ A := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 1], ![1, 0]]
  let s : Finset (Fin 2) := {0}
  have hAs : A.submatrix (Subtype.val : s → Fin 2) (Subtype.val : s → Fin 2) = 0 := by
    ext r c; simp [A, Finset.mem_singleton.mp r.2, Finset.mem_singleton.mp c.2]
  have hppt_s : (principalPivotTransform A s).submatrix
      (Subtype.val : s → Fin 2) (Subtype.val : s → Fin 2) = 0 := by simp [hAs]
  have h1 : (1 : Fin 2) ∉ s := by decide
  have hppt_01 : principalPivotTransform A s 0 1 = 0 := by
    rw [principalPivotTransform_apply_mem_notMem A (Finset.mem_singleton_self 0) h1, hAs]; simp
  refine ⟨A, s, by simp [A, s], fun heq ↦ ?_⟩
  have h01 := congr_fun₂ heq 0 1
  rw [principalPivotTransform_apply_mem_notMem _ (Finset.mem_singleton_self 0) h1, hppt_s] at h01
  norm_num [A, hppt_01] at h01

end Witnesses

end PaperLib.Matrix
