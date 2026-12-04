/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Matrix.PZeroMatrix

import Mathlib.Analysis.Matrix.PosDef
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Determinant Expansions, Unit Shifts, and PSD/Dominance Criteria for P₀-Matrices

Building on `Matrix.IsP0Matrix` (`PaperLib.LinearAlgebra.Matrix.PZeroMatrix`), this module
develops multilinear diagonal-shift and row-combination determinant expansions, unit-shift
invertibility of `1 + A`, diagonal convex-combination determinant bounds, the equivalence between
`Matrix.PosSemidef` and `Matrix.IsP0Matrix` for real symmetric matrices, and weak
diagonal-dominance sufficient conditions, together with separation counterexamples. All results are
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `Matrix.det_diagonal_mul_add_diagonal_mul`,
  `Matrix.det_add_diagonal_eq_sum_prod_compl_mul_principalMinor`,
  `Matrix.det_diagonal_add_eq_sum_principalMinor`, `Matrix.det_diagonal_add_mul_diagonal`,
  `Matrix.det_one_add_eq_sum_principalMinor`, `Matrix.det_add_one_eq_sum_principalMinor`,
  `Matrix.principalMinor_add_diagonal`, `Matrix.principalMinor_diagonal_add`: multilinear
  row-combination, diagonal-shift, and principal-minor determinant expansions over arbitrary
  commutative rings.
* `Matrix.IsP0Matrix.one_le_det_one_add`, `Matrix.IsP0Matrix.one_le_det_add_one`,
  `Matrix.IsP0Matrix.det_one_add_pos`, `Matrix.IsP0Matrix.det_add_one_pos`,
  `Matrix.IsP0Matrix.det_one_add_ne_zero`, `Matrix.IsP0Matrix.det_add_one_ne_zero`,
  `Matrix.IsP0Matrix.isUnit_one_add`, `Matrix.IsP0Matrix.isUnit_add_one`: unit-shift determinant
  lower bounds and invertibility of `1 + A` and `A + 1` for finite P₀-matrices.
* `Matrix.IsP0Matrix.det_diagonal_add_mul_one_sub_diagonal_nonneg`,
  `Matrix.IsP0Matrix.det_diagonal_add_mul_one_sub_diagonal_pos`: nonnegativity and strict positivity
  of `(diagonal d + A * diagonal (fun i ↦ 1 - d i)).det` for P₀-matrices.
* `Matrix.isP0Matrix_of_posSemidef`, `Matrix.IsSymm.posSemidef_iff_isP0Matrix`,
  `Matrix.isP0Matrix_of_isRowDiagDominant_of_diag_nonneg`,
  `Matrix.isP0Matrix_of_isColDiagDominant_of_diag_nonneg`: positive-semidefinite equivalence for
  real symmetric matrices and weak diagonal-dominance sufficient criteria.
* `Matrix.exists_isP0Matrix_det_eq_zero_twoByTwo`, `Matrix.exists_isP0Matrix_not_isPMatrix`:
  singular `2 × 2` and generic `[Nontrivial ι]` separation counterexamples distinguishing
  P₀-matrices from P-matrices.

## References

* R. W. Cottle, J.-S. Pang, and R. E. Stone, *The Linear Complementarity Problem*, Classics in
  Applied Mathematics 60, SIAM, 2009, `doi:10.1137/1.9780898719000`.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  Section 0.8, Section 6.1, and Chapter 7, `doi:10.1017/cbo9781139020411`.
* M. Fiedler and V. Pták, *Some generalizations of positive definiteness and monotonicity*,
  Numerische Mathematik **9** (1966), 163–172, `doi:10.1007/bf02166034`.

## Tags

P0-matrix, determinant expansion, diagonal shift, positive semidefinite, diagonal dominance
-/

public section

namespace Matrix

/-! ### Diagonal-shift and row-combination determinant expansions -/

section DetSum

private lemma prod_ite_mem {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommMonoid R]
    (s : Finset ι) (f g : ι → R) :
    (∏ i : ι, if i ∈ s then f i else g i) = (∏ i ∈ s, f i) * ∏ i ∈ sᶜ, g i := by
  rw [Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.filter_notMem_eq_sdiff, Finset.compl_eq_univ_sdiff]

private lemma det_add_eq_sum_ite {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (M₁ M₂ : Matrix ι ι R) :
    (M₁ + M₂).det = ∑ s : Finset ι, (of fun i j ↦ if i ∈ s then M₁ i j else M₂ i j).det := by
  rw [← det_transpose, det_apply]
  have hrow (σ : Equiv.Perm ι) : (∏ i : ι, (M₁ + M₂)ᵀ (σ i) i) =
      ∑ s : Finset ι, ∏ i : ι, if i ∈ s then M₁ i (σ i) else M₂ i (σ i) := by
    change (∏ i : ι, (M₁ i (σ i) + M₂ i (σ i))) = _
    rw [Fintype.prod_add]
    exact Finset.sum_congr rfl fun s _ ↦
      (prod_ite_mem s (fun i ↦ M₁ i (σ i)) (fun i ↦ M₂ i (σ i))).symm
  simp_rw [hrow, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← det_transpose (of fun i j ↦ if i ∈ s then M₁ i j else M₂ i j), det_apply]
  rfl

private def memComplEquiv {ι : Type*} [Fintype ι] [DecidableEq ι] (s : Finset ι) :
    ↥s ⊕ ↥(sᶜ) ≃ ι where
  toFun := Sum.elim Subtype.val Subtype.val
  invFun x := if hx : x ∈ s then Sum.inl ⟨x, hx⟩ else Sum.inr ⟨x, Finset.mem_compl.mpr hx⟩
  left_inv
    | Sum.inl ⟨x, hx⟩ => by simp [hx]
    | Sum.inr ⟨x, hx⟩ => by simp [Finset.mem_compl.mp hx]
  right_inv x := by by_cases hx : x ∈ s <;> simp [hx]

section FintypeCommRing

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- **Row-combination determinant expansion** of `diagonal p * B + diagonal q * C`. -/
theorem det_diagonal_mul_add_diagonal_mul (p q : ι → R) (B C : Matrix ι ι R) :
    (diagonal p * B + diagonal q * C).det =
      ∑ s : Finset ι, (∏ i ∈ s, p i) * (∏ i ∈ sᶜ, q i) *
        (diagonal (s.piecewise (1 : ι → R) 0) * B +
          diagonal (s.piecewise (0 : ι → R) 1) * C).det := by
  rw [det_add_eq_sum_ite]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hmat : (of fun i j ↦ if i ∈ s then (diagonal p * B) i j else (diagonal q * C) i j) =
      of fun i j ↦ (if i ∈ s then p i else q i) *
        (diagonal (s.piecewise (1 : ι → R) 0) * B +
          diagonal (s.piecewise (0 : ι → R) 1) * C) i j := by
    ext i j
    change (if i ∈ s then (diagonal p * B) i j else (diagonal q * C) i j) =
      (if i ∈ s then p i else q i) * ((diagonal (s.piecewise (1 : ι → R) 0) * B) i j +
        (diagonal (s.piecewise (0 : ι → R) 1) * C) i j)
    by_cases hi : i ∈ s <;> simp [hi, diagonal_mul]
  rw [hmat, det_mul_column, prod_ite_mem]

private lemma det_piecewise_mul_add_piecewise (A : Matrix ι ι R) (s : Finset ι) :
    (diagonal (s.piecewise (1 : ι → R) 0) * A +
        diagonal (s.piecewise (0 : ι → R) 1) * 1).det = A.principalMinor s := by
  let M : Matrix ι ι R :=
    diagonal (s.piecewise (1 : ι → R) 0) * A + diagonal (s.piecewise (0 : ι → R) 1) * 1
  have hblocks : M.submatrix (memComplEquiv s) (memComplEquiv s) =
      fromBlocks (A.submatrix (Subtype.val : ↥s → ι) Subtype.val)
        (A.submatrix (Subtype.val : ↥s → ι) (Subtype.val : ↥(sᶜ) → ι)) 0 1 := by
    ext (r | r) (c | c)
    · by_cases hrc : (r : ι) = c <;> simp [M, memComplEquiv, r.2, hrc, diagonal_mul]
    · have hne : (r : ι) ≠ c := fun h ↦ Finset.mem_compl.mp c.2 (h ▸ r.2)
      simp [M, memComplEquiv, r.2, hne, diagonal_mul]
    · have hr : r.1 ∉ s := Finset.mem_compl.mp r.2
      have hne : (r : ι) ≠ c := fun h ↦ hr (h ▸ c.2)
      simp [M, memComplEquiv, hr, hne, diagonal_mul]
    · have hr : r.1 ∉ s := Finset.mem_compl.mp r.2
      by_cases hrc : r = c
      · subst hrc
        simp [M, memComplEquiv, hr, diagonal_mul]
      · have hne : (r : ι) ≠ c := fun h ↦ hrc (Subtype.ext h)
        simp [M, memComplEquiv, hr, hrc, hne, diagonal_mul]
  change M.det = A.principalMinor s
  rw [← det_submatrix_equiv_self (memComplEquiv s), hblocks, det_fromBlocks_zero₂₁, det_one,
    mul_one, ← principalMinor_def]

/-- **Diagonal-shift determinant expansion** of `A + diagonal d`. -/
theorem det_add_diagonal_eq_sum_prod_compl_mul_principalMinor (A : Matrix ι ι R) (d : ι → R) :
    (A + diagonal d).det = ∑ s : Finset ι, (∏ i ∈ sᶜ, d i) * A.principalMinor s := by
  have heq : A + diagonal d = diagonal (fun _ : ι ↦ (1 : R)) * A + diagonal d * 1 := by
    rw [diagonal_one, Matrix.one_mul, Matrix.mul_one]
  rw [heq, det_diagonal_mul_add_diagonal_mul]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [det_piecewise_mul_add_piecewise, Finset.prod_const_one, one_mul]

/-- **Diagonal-shift determinant expansion** of `diagonal d + A`. -/
theorem det_diagonal_add_eq_sum_principalMinor (d : ι → R) (A : Matrix ι ι R) :
    (diagonal d + A).det = ∑ s : Finset ι, (∏ i ∈ sᶜ, d i) * A.principalMinor s := by
  rw [add_comm, det_add_diagonal_eq_sum_prod_compl_mul_principalMinor]

/-- Determinant expansion of `diagonal p + A * diagonal q` in terms of principal minors of `A`. -/
theorem det_diagonal_add_mul_diagonal (p q : ι → R) (A : Matrix ι ι R) :
    (diagonal p + A * diagonal q).det =
      ∑ s : Finset ι, (∏ i ∈ s, q i) * (∏ i ∈ sᶜ, p i) * A.principalMinor s := by
  have htr : (diagonal p + A * diagonal q)ᵀ = diagonal q * Aᵀ + diagonal p * 1 := by
    rw [transpose_add, diagonal_transpose, transpose_mul, diagonal_transpose, Matrix.mul_one,
      add_comm]
  rw [← det_transpose, htr, det_diagonal_mul_add_diagonal_mul]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [det_piecewise_mul_add_piecewise, principalMinor_transpose]

/-- Determinant of `1 + A` as the sum of all principal minors of `A`. -/
theorem det_one_add_eq_sum_principalMinor (A : Matrix ι ι R) :
    (1 + A).det = ∑ s : Finset ι, A.principalMinor s := by
  rw [← diagonal_one, det_diagonal_add_eq_sum_principalMinor]
  simp only [Finset.prod_const_one, one_mul]

/-- Determinant of `A + 1` as the sum of all principal minors of `A`. -/
theorem det_add_one_eq_sum_principalMinor (A : Matrix ι ι R) :
    (A + 1).det = ∑ s : Finset ι, A.principalMinor s := by
  rw [add_comm, det_one_add_eq_sum_principalMinor]

end FintypeCommRing

/-- Principal minor expansion of `A + diagonal d` on an arbitrary finite subset `s : Finset ι`. -/
theorem principalMinor_add_diagonal {ι R : Type*} [DecidableEq ι] [CommRing R] (A : Matrix ι ι R)
    (d : ι → R) (s : Finset ι) :
    (A + diagonal d).principalMinor s =
      ∑ t ∈ s.powerset, (∏ i ∈ s \ t, d i) * A.principalMinor t := by
  let emb : s ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
  have hsub : (A + diagonal d).submatrix (Subtype.val : s → ι) Subtype.val =
      A.submatrix emb emb + diagonal (fun j : s ↦ d j.1) := by
    ext r c
    by_cases hrc : r = c
    · subst hrc
      simp [emb]
    · simp [emb, hrc, Subtype.coe_ne_coe.mpr hrc]
  rw [principalMinor_def, hsub, det_add_diagonal_eq_sum_prod_compl_mul_principalMinor]
  refine Finset.sum_bij (fun (u : Finset s) _ ↦ u.map emb)
    (fun u _ ↦ Finset.mem_powerset.mpr fun x hx ↦ by
      rcases Finset.mem_map.mp hx with ⟨j, _, rfl⟩
      exact j.2)
    (fun _ _ _ _ h ↦ Finset.map_inj.mp h) (fun t ht ↦ ?_) (fun u _ ↦ ?_)
  · refine ⟨s.attach.filter (fun j : s ↦ j.1 ∈ t), Finset.mem_univ _, ?_⟩
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and, emb,
      Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨_, hj, hjeq⟩ ↦ hjeq ▸ hj,
      fun hxt ↦ ⟨⟨x, Finset.mem_powerset.mp ht hxt⟩, hxt, rfl⟩⟩
  · rw [principalMinor_submatrix A emb u]
    congr 1
    refine Finset.prod_bij (fun (j : s) _ ↦ j.1)
      (fun j hj ↦ Finset.mem_sdiff.mpr ⟨j.2, fun hmem ↦ (Finset.mem_compl.mp hj) ?_⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun x hx ↦ ⟨⟨x, (Finset.mem_sdiff.mp hx).1⟩, Finset.mem_compl.mpr fun hu ↦
        (Finset.mem_sdiff.mp hx).2 (Finset.mem_map.mpr ⟨_, hu, rfl⟩), rfl⟩) (fun _ _ ↦ rfl)
    rcases Finset.mem_map.mp hmem with ⟨k, hk, hkeq⟩
    exact (Subtype.ext hkeq : k = j) ▸ hk

/-- Principal minor expansion of `diagonal d + A` on an arbitrary finite subset `s : Finset ι`. -/
theorem principalMinor_diagonal_add {ι R : Type*} [DecidableEq ι] [CommRing R] (d : ι → R)
    (A : Matrix ι ι R) (s : Finset ι) :
    (diagonal d + A).principalMinor s =
      ∑ t ∈ s.powerset, (∏ i ∈ s \ t, d i) * A.principalMinor t := by
  rw [add_comm, principalMinor_add_diagonal]

section UnitShift

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For a finite P₀-matrix `A`, `1 ≤ (1 + A).det`. -/
theorem IsP0Matrix.one_le_det_one_add {R : Type*} [CommRing R] [PartialOrder R]
    [IsOrderedAddMonoid R] {A : Matrix ι ι R} (hA : A.IsP0Matrix) : 1 ≤ (1 + A).det := by
  rw [det_one_add_eq_sum_principalMinor,
    ← Finset.add_sum_erase Finset.univ A.principalMinor (Finset.mem_univ ∅), principalMinor_empty]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun s _ ↦ hA s)

/-- For a finite P₀-matrix `A`, `1 ≤ (A + 1).det`. -/
theorem IsP0Matrix.one_le_det_add_one {R : Type*} [CommRing R] [PartialOrder R]
    [IsOrderedAddMonoid R] {A : Matrix ι ι R} (hA : A.IsP0Matrix) : 1 ≤ (A + 1).det := by
  rw [add_comm]
  exact hA.one_le_det_one_add

/-- Over an ordered commutative ring with `0 < 1`, `0 < (1 + A).det` for any finite P₀-matrix. -/
theorem IsP0Matrix.det_one_add_pos {R : Type*} [CommRing R] [PartialOrder R] [IsOrderedAddMonoid R]
    [ZeroLEOneClass R] [NeZero (1 : R)] {A : Matrix ι ι R} (hA : A.IsP0Matrix) :
    0 < (1 + A).det := zero_lt_one.trans_le hA.one_le_det_one_add

/-- Over an ordered commutative ring with `0 < 1`, `0 < (A + 1).det` for any finite P₀-matrix. -/
theorem IsP0Matrix.det_add_one_pos {R : Type*} [CommRing R] [PartialOrder R] [IsOrderedAddMonoid R]
    [ZeroLEOneClass R] [NeZero (1 : R)] {A : Matrix ι ι R} (hA : A.IsP0Matrix) :
    0 < (A + 1).det := zero_lt_one.trans_le hA.one_le_det_add_one

/-- Over an ordered commutative ring with `0 < 1`, `(1 + A).det ≠ 0` for any finite P₀-matrix. -/
theorem IsP0Matrix.det_one_add_ne_zero {R : Type*} [CommRing R] [PartialOrder R]
    [IsOrderedAddMonoid R] [ZeroLEOneClass R] [NeZero (1 : R)] {A : Matrix ι ι R}
    (hA : A.IsP0Matrix) : (1 + A).det ≠ 0 := hA.det_one_add_pos.ne'

/-- Over an ordered commutative ring with `0 < 1`, `(A + 1).det ≠ 0` for any finite P₀-matrix. -/
theorem IsP0Matrix.det_add_one_ne_zero {R : Type*} [CommRing R] [PartialOrder R]
    [IsOrderedAddMonoid R] [ZeroLEOneClass R] [NeZero (1 : R)] {A : Matrix ι ι R}
    (hA : A.IsP0Matrix) : (A + 1).det ≠ 0 := hA.det_add_one_pos.ne'

/-- Over a partially ordered field, `1 + A` is invertible whenever `A` is a P₀-matrix. -/
theorem IsP0Matrix.isUnit_one_add {R : Type*} [Field R] [PartialOrder R] [IsOrderedAddMonoid R]
    [ZeroLEOneClass R] {A : Matrix ι ι R} (hA : A.IsP0Matrix) : IsUnit (1 + A) :=
  (1 + A).isUnit_iff_isUnit_det.mpr hA.det_one_add_ne_zero.isUnit

/-- Over a partially ordered field, `A + 1` is invertible whenever `A` is a P₀-matrix. -/
theorem IsP0Matrix.isUnit_add_one {R : Type*} [Field R] [PartialOrder R] [IsOrderedAddMonoid R]
    [ZeroLEOneClass R] {A : Matrix ι ι R} (hA : A.IsP0Matrix) : IsUnit (A + 1) := by
  rw [add_comm]
  exact hA.isUnit_one_add

/-- **Diagonal convex-combination determinant nonnegativity** for P₀-matrices (`d i ∈ [0, 1]`). -/
theorem IsP0Matrix.det_diagonal_add_mul_one_sub_diagonal_nonneg {R : Type*} [CommRing R]
    [PartialOrder R] [IsOrderedRing R] {A : Matrix ι ι R} (hA : A.IsP0Matrix) {d : ι → R}
    (hd : ∀ i, d i ∈ Set.Icc (0 : R) 1) :
    0 ≤ (diagonal d + A * diagonal (fun i ↦ 1 - d i)).det := by
  rw [det_diagonal_add_mul_diagonal]
  exact Finset.sum_nonneg fun s _ ↦ mul_nonneg (mul_nonneg
    (Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (hd i).2)
    (Finset.prod_nonneg fun i _ ↦ (hd i).1)) (hA s)

/-- **Diagonal convex-combination determinant positivity** for P₀-matrices (`d i ∈ (0, 1]`). -/
theorem IsP0Matrix.det_diagonal_add_mul_one_sub_diagonal_pos {R : Type*} [CommRing R]
    [PartialOrder R] [IsStrictOrderedRing R] {A : Matrix ι ι R} (hA : A.IsP0Matrix) {d : ι → R}
    (hd : ∀ i, d i ∈ Set.Ioc (0 : R) 1) :
    0 < (diagonal d + A * diagonal (fun i ↦ 1 - d i)).det := by
  rw [det_diagonal_add_mul_diagonal]
  refine Finset.sum_pos' (fun s _ ↦ mul_nonneg (mul_nonneg
      (Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (hd i).2)
      (Finset.prod_nonneg fun i _ ↦ (hd i).1.le)) (hA s)) ⟨∅, Finset.mem_univ ∅, ?_⟩
  rw [Finset.prod_empty, one_mul, Finset.compl_empty, principalMinor_empty, mul_one]
  exact Finset.prod_pos fun i _ ↦ (hd i).1

end UnitShift

end DetSum

/-! ### Symmetric positive-semidefinite equivalence and weak diagonal dominance -/

section RealCriteria

/-- Every real positive-semidefinite matrix is a P₀-matrix. -/
theorem isP0Matrix_of_posSemidef {ι : Type*} [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.PosSemidef) : A.IsP0Matrix := by
  intro s
  rw [principalMinor_def]
  exact (hA.submatrix Subtype.val).det_nonneg

private lemma isHermitian_posSemidef_of_isP0Matrix_finite {κ : Type*} [Finite κ] [DecidableEq κ]
    {B : Matrix κ κ ℝ} (hB : B.IsHermitian) (hP0 : B.IsP0Matrix) : B.PosSemidef := by
  have : Fintype κ := Fintype.ofFinite κ
  rw [hB.posSemidef_iff_eigenvalues_nonneg, Pi.le_def]
  intro i
  change 0 ≤ hB.eigenvalues i
  by_contra hlt
  push Not at hlt
  let ε : ℝ := -hB.eigenvalues i / 2
  let v : κ → ℝ := ⇑(hB.eigenvectorBasis i)
  have hv_ne : v ≠ 0 := fun hv0 ↦ by
    have hnorm := hB.eigenvectorBasis.orthonormal.1 i
    rw [show hB.eigenvectorBasis i = 0 by ext j; exact congrFun hv0 j, norm_zero] at hnorm
    exact zero_ne_one hnorm
  obtain ⟨k, hk⟩ := ((isP0Matrix_iff_forall_add_smul_one_isPMatrix.mp hP0) ε
    (by dsimp [ε]; linarith)).exists_mul_mulVec_pos hv_ne
  have hBv : B *ᵥ v = hB.eigenvalues i • v := hB.mulVec_eigenvectorBasis i
  have hact : ((B + ε • (1 : Matrix κ κ ℝ)) *ᵥ v) k = (hB.eigenvalues i + ε) * v k := by
    simp only [add_mulVec, smul_mulVec, one_mulVec, hBv, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hact, show v k * ((hB.eigenvalues i + ε) * v k) =
    (hB.eigenvalues i + ε) * (v k * v k) by ring] at hk
  exact not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (by dsimp [ε]; linarith)
    (mul_self_nonneg _)) hk

/-- A real symmetric matrix is positive semidefinite if and only if it is a P₀-matrix. -/
theorem IsSymm.posSemidef_iff_isP0Matrix {ι : Type*} [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsSymm) : A.PosSemidef ↔ A.IsP0Matrix := by
  refine ⟨isP0Matrix_of_posSemidef, fun hP0 ↦ ?_⟩
  have hH : A.IsHermitian := by rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial]
  exact TauCeti.posSemidef_of_support_posSemidef A hH fun _ ↦
    isHermitian_posSemidef_of_isP0Matrix_finite (hH.submatrix Subtype.val)
      (hP0.submatrix_injective Subtype.val_injective)

/-- Every weakly row diagonally dominant real matrix with nonnegative diagonal is a P₀-matrix. -/
theorem isP0Matrix_of_isRowDiagDominant_of_diag_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hdom : A.IsRowDiagDominant) (hdiag : ∀ i, 0 ≤ A i i) : A.IsP0Matrix := by
  refine isP0Matrix_iff_forall_add_smul_one_isPMatrix.mpr fun ε hε ↦
    isPMatrix_of_isStrictlyRowDiagDominant_of_diag_pos (fun i ↦ ?_) (fun i ↦ ?_)
  · have hoff : (A + ε • (1 : Matrix ι ι ℝ)).offDiagRowSum i = A.offDiagRowSum i := by
      rw [offDiagRowSum_def, offDiagRowSum_def]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      change ‖A i j + ε * (1 : Matrix ι ι ℝ) i j‖ = ‖A i j‖
      rw [one_apply_ne (Finset.mem_erase.mp hj).1.symm, mul_zero, add_zero]
    have hdiag_i : ‖(A + ε • (1 : Matrix ι ι ℝ)) i i‖ = A i i + ε := by
      change ‖A i i + ε * (1 : Matrix ι ι ℝ) i i‖ = A i i + ε
      rw [one_apply_eq, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith [hdiag i])]
    have hAii : ‖A i i‖ = A i i := by rw [Real.norm_eq_abs, abs_of_nonneg (hdiag i)]
    rw [hoff, hdiag_i]
    linarith [hdom i, hAii]
  · change 0 < A i i + ε * (1 : Matrix ι ι ℝ) i i
    rw [one_apply_eq, mul_one]
    linarith [hdiag i]

/-- Every weakly column diagonally dominant real matrix with nonnegative diagonal is a P₀-matrix. -/
theorem isP0Matrix_of_isColDiagDominant_of_diag_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hdom : A.IsColDiagDominant) (hdiag : ∀ i, 0 ≤ A i i) : A.IsP0Matrix :=
  isP0Matrix_transpose_iff.mp <| isP0Matrix_of_isRowDiagDominant_of_diag_nonneg
    (isColDiagDominant_iff_transpose.mp hdom) hdiag

end RealCriteria

/-! ### Separation counterexamples -/

section SeparationCounterexamples

/-- Singular P₀-matrix counterexample on `Matrix (Fin 2) (Fin 2) ℝ`: the all-ones `2 × 2`
matrix `Matrix.of fun _ _ ↦ (1 : ℝ)` is a P₀-matrix with zero determinant. -/
theorem exists_isP0Matrix_det_eq_zero_twoByTwo :
    ∃ B : Matrix (Fin 2) (Fin 2) ℝ, B.IsP0Matrix ∧ ¬ B.IsPMatrix ∧ B.det = 0 := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
  have hP0 : B.IsP0Matrix :=
    isP0Matrix_of_forall_exists_ne_zero_and_mul_mulVec_nonneg fun x hx ↦ by
      have hsum : x 0 * (B *ᵥ x) 0 + x 1 * (B *ᵥ x) 1 = (x 0 + x 1) ^ 2 := by
        simp only [B, mulVec, dotProduct, Fin.sum_univ_two, of_apply]
        ring
      by_cases hx0 : x 0 = 0
      · have hx1 : x 1 ≠ 0 := fun h1 ↦ hx (funext fun i ↦ by fin_cases i <;> assumption)
        rw [hx0, zero_mul, zero_add] at hsum
        exact ⟨1, hx1, by nlinarith [sq_nonneg (x 0 + x 1)]⟩
      · by_cases hx1 : x 1 = 0
        · rw [hx1, zero_mul, add_zero] at hsum
          exact ⟨0, hx0, by nlinarith [sq_nonneg (x 0 + x 1)]⟩
        · rcases le_total 0 (x 0 * (B *ᵥ x) 0) with h0 | h0
          · exact ⟨0, hx0, h0⟩
          · exact ⟨1, hx1, by linarith [sq_nonneg (x 0 + x 1)]⟩
  have hdet : B.det = 0 := by
    rw [det_fin_two]
    norm_num [B]
  exact ⟨B, hP0, fun hP ↦ hP.det_ne_zero hdet, hdet⟩

/-- Generic `[Nontrivial]` separation counterexample: every nontrivial index type `ι` admits a
nonzero real P₀-matrix that is not a P-matrix. -/
theorem exists_isP0Matrix_not_isPMatrix {ι : Type*} [DecidableEq ι] [Nontrivial ι] :
    ∃ A : Matrix ι ι ℝ, A.IsP0Matrix ∧ A ≠ 0 ∧ ¬ A.IsPMatrix := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne ι
  let A : Matrix ι ι ℝ := diagonal (fun i ↦ if i = a then 1 else 0)
  have hP0 : A.IsP0Matrix :=
    isP0Matrix_diagonal_iff.mpr fun i ↦ by by_cases hi : i = a <;> simp [hi]
  have hne0 : A ≠ 0 := fun h0 ↦ by
    have ha := congr_fun₂ h0 a a
    simp [A] at ha
  have hnP : ¬ A.IsPMatrix := fun hP ↦ by
    have hb := hP.diag_pos b
    simp [A, hab.symm] at hb
  exact ⟨A, hP0, hne0, hnP⟩

end SeparationCounterexamples

end Matrix
