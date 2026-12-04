/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Swap

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Orthogonal Projection Complements and Rank-One Updates

Orthogonal projection complement `Matrix.orthProjCompl Z = 1 - Z * (Zᴴ * Z)⁻¹ * Zᴴ` onto the
orthogonal complement of the column space of `Z : Matrix m n ℂ`, its basic algebraic and spectral
properties, its rank-one Gram–Schmidt column-append update, and unitary/isometry alignment lemmas.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Matrix.orthProjCompl`, `Matrix.orthProjCompl_def`, `Matrix.orthProjCompl_conjTranspose`
* `Matrix.orthProjCompl_mul_self_right`, `Matrix.conjTranspose_mul_orthProjCompl`,
  `Matrix.orthProjCompl_mul_orthProjCompl`, `Matrix.posSemidef_orthProjCompl`,
  `Matrix.trace_orthProjCompl`, `Matrix.orthProjCompl_mul_right_of_isUnit`,
  `Matrix.orthProjCompl_mul_left_unitary`, `Matrix.norm_orthProjCompl_apply_le_one`
* `Matrix.mergeLastCol`, `Matrix.mergeLastCol_def`, `Matrix.mergeLastCol_splitLastCol`,
  `Matrix.isUnit_det_mergeLastCol`, `Matrix.orthProjCompl_mergeLastCol_apply`
* `Matrix.exists_isometry_orthProjCompl`, `Matrix.exists_unitary_col_zero`,
  `Matrix.swap_mul_mul_swap_apply`
-/

public section

open scoped BigOperators ComplexOrder InnerProductSpace Matrix MatrixOrder

namespace Matrix

section OrthProjCompl

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Orthogonal projection onto the orthogonal complement of the column space of `Z`, defined by
`1 - Z * (Zᴴ * Z)⁻¹ * Zᴴ`. -/
noncomputable def orthProjCompl (Z : Matrix m n ℂ) : Matrix m m ℂ :=
  1 - Z * (Zᴴ * Z)⁻¹ * Zᴴ

/-- Definitional unfolding of `Matrix.orthProjCompl`. -/
theorem orthProjCompl_def (Z : Matrix m n ℂ) :
    orthProjCompl Z = 1 - Z * (Zᴴ * Z)⁻¹ * Zᴴ := by
  rfl

/-- `Matrix.orthProjCompl Z` is Hermitian for every matrix `Z`. -/
@[simp]
theorem orthProjCompl_conjTranspose (Z : Matrix m n ℂ) :
    (orthProjCompl Z)ᴴ = orthProjCompl Z := by
  have hA : (Zᴴ * Z)ᴴ = Zᴴ * Z := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  simp only [orthProjCompl_def, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_nonsing_inv, hA, Matrix.mul_assoc]

/-- Right multiplication by `Z` annihilates `Matrix.orthProjCompl Z` when `Zᴴ * Z` is
nonsingular. -/
theorem orthProjCompl_mul_self_right {Z : Matrix m n ℂ} (hZ : IsUnit (Zᴴ * Z).det) :
    orthProjCompl Z * Z = 0 := by
  simp only [orthProjCompl_def, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul (Zᴴ * Z) hZ, Matrix.mul_one, sub_self]

/-- Left multiplication by `Zᴴ` annihilates `Matrix.orthProjCompl Z` when `Zᴴ * Z` is
nonsingular. -/
theorem conjTranspose_mul_orthProjCompl {Z : Matrix m n ℂ} (hZ : IsUnit (Zᴴ * Z).det) :
    Zᴴ * orthProjCompl Z = 0 := by
  rw [← orthProjCompl_conjTranspose, ← Matrix.conjTranspose_mul,
    orthProjCompl_mul_self_right hZ, Matrix.conjTranspose_zero]

/-- `Matrix.orthProjCompl Z` is idempotent whenever `Zᴴ * Z` is nonsingular. -/
theorem orthProjCompl_mul_orthProjCompl {Z : Matrix m n ℂ} (hZ : IsUnit (Zᴴ * Z).det) :
    orthProjCompl Z * orthProjCompl Z = orthProjCompl Z := by
  calc
    orthProjCompl Z * orthProjCompl Z
        = orthProjCompl Z * 1 - (orthProjCompl Z * Z) * ((Zᴴ * Z)⁻¹ * Zᴴ) := by
          simp only [orthProjCompl_def, Matrix.mul_sub, Matrix.mul_assoc]
    _ = orthProjCompl Z := by
          rw [Matrix.mul_one, orthProjCompl_mul_self_right hZ, Matrix.zero_mul, sub_zero]

/-- `Matrix.orthProjCompl Z` is positive semidefinite whenever `Zᴴ * Z` is nonsingular. -/
theorem posSemidef_orthProjCompl {Z : Matrix m n ℂ} (hZ : IsUnit (Zᴴ * Z).det) :
    (orthProjCompl Z).PosSemidef := by
  have hP : (orthProjCompl Z)ᴴ * orthProjCompl Z = orthProjCompl Z := by
    rw [orthProjCompl_conjTranspose, orthProjCompl_mul_orthProjCompl hZ]
  rw [← hP]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- The trace of `Matrix.orthProjCompl Z` equals `card m - card n` whenever `Zᴴ * Z` is
nonsingular. -/
theorem trace_orthProjCompl {Z : Matrix m n ℂ} (hZ : IsUnit (Zᴴ * Z).det) :
    (orthProjCompl Z).trace = (Fintype.card m : ℂ) - (Fintype.card n : ℂ) := by
  rw [orthProjCompl_def, Matrix.trace_sub, Matrix.trace_one]
  have htr : (Z * (Zᴴ * Z)⁻¹ * Zᴴ).trace = (Fintype.card n : ℂ) := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv (Zᴴ * Z) hZ,
      Matrix.trace_one]
  rw [htr]

/-- Right multiplication by a nonsingular square matrix leaves `Matrix.orthProjCompl`
invariant. -/
theorem orthProjCompl_mul_right_of_isUnit (Z : Matrix m n ℂ) {R : Matrix n n ℂ}
    (hR : IsUnit R.det) :
    orthProjCompl (Z * R) = orthProjCompl Z := by
  have hRh : IsUnit Rᴴ.det := by rw [Matrix.det_conjTranspose]; exact hR.star
  simp only [orthProjCompl_def, Matrix.conjTranspose_mul]
  congr 1
  calc
    Z * R * (Rᴴ * Zᴴ * (Z * R))⁻¹ * (Rᴴ * Zᴴ)
        = Z * (R * (Rᴴ * (Zᴴ * Z) * R)⁻¹ * Rᴴ) * Zᴴ := by simp only [Matrix.mul_assoc]
    _ = Z * (R * (R⁻¹ * ((Zᴴ * Z)⁻¹ * (Rᴴ)⁻¹)) * Rᴴ) * Zᴴ := by
          rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev]
    _ = Z * ((R * R⁻¹) * (Zᴴ * Z)⁻¹ * ((Rᴴ)⁻¹ * Rᴴ)) * Zᴴ := by
          simp only [Matrix.mul_assoc]
    _ = Z * (Zᴴ * Z)⁻¹ * Zᴴ := by
          rw [Matrix.mul_nonsing_inv R hR, Matrix.nonsing_inv_mul Rᴴ hRh,
            Matrix.one_mul, Matrix.mul_one]

/-- Left multiplication by a unitary matrix conjugates `Matrix.orthProjCompl` by that unitary. -/
theorem orthProjCompl_mul_left_unitary (Z : Matrix m n ℂ) {U : Matrix m m ℂ}
    (hU : U * Uᴴ = 1) :
    orthProjCompl (U * Z) = U * orthProjCompl Z * Uᴴ := by
  have hUh : Uᴴ * U = 1 := _root_.mul_eq_one_comm.mp hU
  have hgram : (U * Z)ᴴ * (U * Z) = Zᴴ * Z := by
    calc
      (U * Z)ᴴ * (U * Z) = Zᴴ * (Uᴴ * U) * Z := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Zᴴ * Z := by rw [hUh, Matrix.mul_one]
  calc
    orthProjCompl (U * Z)
        = 1 - U * (Z * ((U * Z)ᴴ * (U * Z))⁻¹ * Zᴴ) * Uᴴ := by
          simp only [orthProjCompl_def, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = U * Uᴴ - U * (Z * (Zᴴ * Z)⁻¹ * Zᴴ) * Uᴴ := by rw [hgram, hU]
    _ = U * orthProjCompl Z * Uᴴ := by
          simp only [orthProjCompl_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
            Matrix.mul_assoc]

/-- Every entry of `Matrix.orthProjCompl Z` has norm at most `1` whenever `Zᴴ * Z` is
nonsingular. -/
theorem norm_orthProjCompl_apply_le_one {Z : Matrix m n ℂ} (hZ : IsUnit (Zᴴ * Z).det)
    (i j : m) :
    ‖orthProjCompl Z i j‖ ≤ 1 := by
  let P := orthProjCompl Z
  let A := Z * (Zᴴ * Z)⁻¹
  have hAh : Aᴴ = (Zᴴ * Z)⁻¹ * Zᴴ := by
    have hG : (Zᴴ * Z)ᴴ = Zᴴ * Z := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [A, Matrix.conjTranspose_mul, Matrix.conjTranspose_nonsing_inv, hG]
  have h1P : (1 - P) = A * (Zᴴ * Z) * Aᴴ := by
    have hAZ : A * (Zᴴ * Z) = Z := by
      simp only [A, Matrix.mul_assoc, Matrix.nonsing_inv_mul (Zᴴ * Z) hZ, Matrix.mul_one]
    rw [hAZ, hAh]
    simp only [P, orthProjCompl_def, sub_sub_cancel, Matrix.mul_assoc]
  have hpsd : (1 - P).PosSemidef := by
    rw [h1P]
    exact (Matrix.posSemidef_conjTranspose_mul_self Z).mul_mul_conjTranspose_same A
  have hdiag1 : 0 ≤ ((1 - P) j j).re := (RCLike.nonneg_iff.mp hpsd.diag_nonneg).1
  have hPjj : (P j j).re ≤ 1 := by
    have hsub : ((1 - P) j j).re = 1 - (P j j).re := by simp
    linarith
  have hsum : (P j j).re = ∑ k : m, ‖P k j‖ ^ 2 := by
    have h1 : P j j = (Pᴴ * P) j j := by
      rw [orthProjCompl_conjTranspose, orthProjCompl_mul_orthProjCompl hZ]
    rw [h1, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.conjTranspose_apply, Complex.star_def, mul_comm, Complex.mul_conj',
      ← Complex.ofReal_pow, Complex.ofReal_re]
  have hsq : ‖P i j‖ ^ 2 ≤ 1 :=
    (Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖P k j‖) (Finset.mem_univ i)).trans
      (hsum ▸ hPjj)
  exact (abs_le_of_sq_le_sq' (by simpa using hsq) zero_le_one).2

/-- Conjugating a matrix by a coordinate swap `Matrix.swap R p q` permutes its row and column
indices by `Equiv.swap p q`. -/
theorem swap_mul_mul_swap_apply {R : Type*} [Semiring R] (p q i j : m) (A : Matrix m m R) :
    (Matrix.swap R p q * A * Matrix.swap R p q) i j =
      A (Equiv.swap p q i) (Equiv.swap p q j) := by
  simp only [Matrix.swap, Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul,
    PEquiv.mul_toMatrix_toPEquiv, Matrix.submatrix_apply, id_eq, Equiv.symm_swap]

end OrthProjCompl

section ColumnUpdate

/-- Appending a column vector `p.2` as the last column of a matrix `p.1`. -/
noncomputable def mergeLastCol {M q : ℕ}
    (p : Matrix (Fin M) (Fin q) ℂ × (Fin M → ℂ)) : Matrix (Fin M) (Fin (q + 1)) ℂ :=
  Matrix.of fun r k ↦ Fin.lastCases (p.2 r) (fun j ↦ p.1 r j) k

/-- Definitional unfolding of `Matrix.mergeLastCol`. -/
theorem mergeLastCol_def {M q : ℕ} (p : Matrix (Fin M) (Fin q) ℂ × (Fin M → ℂ)) :
    mergeLastCol p = Matrix.of fun r k ↦ Fin.lastCases (p.2 r) (fun j ↦ p.1 r j) k := by
  rfl

/-- Splitting a `(q + 1)`-column matrix into its first `q` columns and last column and merging
returns the original matrix. -/
@[simp]
theorem mergeLastCol_splitLastCol {M q : ℕ} (Z : Matrix (Fin M) (Fin (q + 1)) ℂ) :
    mergeLastCol (Matrix.of fun r (j : Fin q) ↦ Z r j.castSucc, fun r ↦ Z r (Fin.last q)) = Z := by
  ext r k; induction k using Fin.lastCases <;> simp [mergeLastCol_def]

private lemma gram_mergeLastCol_mulVec_schurVec {M q : ℕ}
    {Z₀ : Matrix (Fin M) (Fin q) ℂ} (hZ₀ : IsUnit (Z₀ᴴ * Z₀).det) (z : Fin M → ℂ) :
    let Z := mergeLastCol (Z₀, z)
    let w : Fin (q + 1) → ℂ := Fin.lastCases 1 (- ((Z₀ᴴ * Z₀)⁻¹ *ᵥ (Z₀ᴴ *ᵥ z)))
    Z *ᵥ w = orthProjCompl Z₀ *ᵥ z ∧
      (Zᴴ * Z) *ᵥ w = fun k ↦
        if k = Fin.last q then star z ⬝ᵥ (orthProjCompl Z₀ *ᵥ z) else 0 := by
  intro Z w
  have hZw : Z *ᵥ w = orthProjCompl Z₀ *ᵥ z := by
    have hsplit_mul (r : Fin M) :
        (Z *ᵥ w) r = z r - (Z₀ *ᵥ ((Z₀ᴴ * Z₀)⁻¹ *ᵥ (Z₀ᴴ *ᵥ z))) r := by
      simp only [Z, w, mergeLastCol_def, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc,
        Fin.lastCases_castSucc, Fin.lastCases_last, Matrix.of_apply, Pi.neg_apply, mul_neg,
        Finset.sum_neg_distrib, mul_one]
      ring
    ext r; rw [hsplit_mul r]
    simp [orthProjCompl_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_assoc]
  refine ⟨hZw, ?_⟩
  ext k; rw [← Matrix.mulVec_mulVec, hZw]
  induction k using Fin.lastCases with
  | last =>
    simp only [↓reduceIte, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Z,
      mergeLastCol_def, Matrix.of_apply, Fin.lastCases_last, Pi.star_apply]
  | cast j =>
    have hne : j.castSucc ≠ Fin.last q := Fin.castSucc_ne_last j
    have h (row : Fin M) : (Zᴴ : Matrix (Fin (q + 1)) (Fin M) ℂ) j.castSucc row = (Z₀ᴴ) j row := by
      simp [Z, mergeLastCol_def]
    have h0 : (Z₀ᴴ *ᵥ (orthProjCompl Z₀ *ᵥ z)) j = 0 := by
      rw [Matrix.mulVec_mulVec, conjTranspose_mul_orthProjCompl hZ₀, Matrix.zero_mulVec,
        Pi.zero_apply]
    simp only [hne, ↓reduceIte, Matrix.mulVec, dotProduct, h]; exact h0

/-- Appending `z` to `Z₀` preserves full column rank whenever
`star z ⬝ᵥ orthProjCompl Z₀ *ᵥ z ≠ 0`. -/
theorem isUnit_det_mergeLastCol {M q : ℕ}
    {Z₀ : Matrix (Fin M) (Fin q) ℂ} (hZ₀ : IsUnit (Z₀ᴴ * Z₀).det) {z : Fin M → ℂ}
    (hs : star z ⬝ᵥ (orthProjCompl Z₀ *ᵥ z) ≠ 0) :
    IsUnit ((mergeLastCol (Z₀, z))ᴴ * mergeLastCol (Z₀, z)).det := by
  let Z := mergeLastCol (Z₀, z)
  let w : Fin (q + 1) → ℂ := Fin.lastCases 1 (- ((Z₀ᴴ * Z₀)⁻¹ *ᵥ (Z₀ᴴ *ᵥ z)))
  obtain ⟨_, hWw⟩ := gram_mergeLastCol_mulVec_schurVec hZ₀ z
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  change Function.Injective (Zᴴ * Z).mulVecLin
  rw [injective_iff_map_eq_zero]
  intro u hu; change (Zᴴ * Z) *ᵥ u = 0 at hu
  have hdot : star w ⬝ᵥ ((Zᴴ * Z) *ᵥ u) = 0 := by rw [hu, dotProduct_zero]
  have hsym : star w ⬝ᵥ ((Zᴴ * Z) *ᵥ u) =
      star (star z ⬝ᵥ (orthProjCompl Z₀ *ᵥ z)) * u (Fin.last q) := by
    have hH : (Zᴴ * Z)ᴴ = Zᴴ * Z := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have h1 : star w ⬝ᵥ ((Zᴴ * Z) *ᵥ u) = star ((Zᴴ * Z) *ᵥ w) ⬝ᵥ u := by
      rw [Matrix.dotProduct_mulVec, ← hH, ← Matrix.star_mulVec, hH]
    rw [h1, hWw]; simp [dotProduct, apply_ite star]
  have hulast : u (Fin.last q) = 0 := by
    rcases mul_eq_zero.mp (hsym.symm.trans hdot) with h | h
    · exact False.elim (hs (star_eq_zero.mp h))
    · exact h
  let u₀ : Fin q → ℂ := fun j ↦ u j.castSucc
  have hZu : Z *ᵥ u = Z₀ *ᵥ u₀ := by
    ext r; simp [Z, u₀, mergeLastCol_def, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, hulast]
  have hAu₀ : (Z₀ᴴ * Z₀) *ᵥ u₀ = 0 := by
    ext j; have hj := congrFun hu j.castSucc; rw [← Matrix.mulVec_mulVec, hZu] at hj
    have hj' : (Z₀ᴴ *ᵥ (Z₀ *ᵥ u₀)) j = 0 := by
      simpa [Z, mergeLastCol_def, Matrix.mulVec, dotProduct] using hj
    rwa [Matrix.mulVec_mulVec] at hj'
  have hu₀ : u₀ = 0 := by
    calc
      u₀ = ((Z₀ᴴ * Z₀)⁻¹ * (Z₀ᴴ * Z₀)) *ᵥ u₀ := by
            rw [Matrix.nonsing_inv_mul _ hZ₀, Matrix.one_mulVec]
      _ = (Z₀ᴴ * Z₀)⁻¹ *ᵥ ((Z₀ᴴ * Z₀) *ᵥ u₀) := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hAu₀, Matrix.mulVec_zero]
  ext k
  induction k using Fin.lastCases with | last => exact hulast | cast j => exact congrFun hu₀ j

/-- Rank-one Gram–Schmidt diagonal update formula for `Matrix.orthProjCompl` upon appending a
column vector `z` to `Z₀`. -/
theorem orthProjCompl_mergeLastCol_apply {M q : ℕ}
    {Z₀ : Matrix (Fin M) (Fin q) ℂ} (hZ₀ : IsUnit (Z₀ᴴ * Z₀).det) {z : Fin M → ℂ}
    (hs : star z ⬝ᵥ (orthProjCompl Z₀ *ᵥ z) ≠ 0) (r : Fin M) :
    orthProjCompl (mergeLastCol (Z₀, z)) r r =
      orthProjCompl Z₀ r r -
        (star z ⬝ᵥ (orthProjCompl Z₀ *ᵥ z))⁻¹ *
          ((orthProjCompl Z₀ *ᵥ z) r * star ((orthProjCompl Z₀ *ᵥ z) r)) := by
  let Z := mergeLastCol (Z₀, z)
  let Q₀ := orthProjCompl Z₀
  let s := star z ⬝ᵥ (Q₀ *ᵥ z)
  let v : Fin q → ℂ := - ((Z₀ᴴ * Z₀)⁻¹ *ᵥ (Z₀ᴴ *ᵥ z))
  let w : Fin (q + 1) → ℂ := Fin.lastCases 1 v
  let M₀ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ :=
    Matrix.of fun a b ↦
      Fin.lastCases (0 : ℂ) (fun i ↦ Fin.lastCases (0 : ℂ) (fun j ↦ (Z₀ᴴ * Z₀)⁻¹ i j) b) a
  let B : Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ :=
    M₀ + s⁻¹ • Matrix.vecMulVec w (star w)
  obtain ⟨hZw, hWw⟩ := gram_mergeLastCol_mulVec_schurVec hZ₀ z
  have hB : (Zᴴ * Z) * B = 1 := by
    ext a b; rw [Matrix.mul_apply]
    induction b using Fin.lastCases with
    | last =>
      have hcol : ∀ k : Fin (q + 1), B k (Fin.last q) = s⁻¹ * w k := by
        intro k; simp only [B, M₀, Matrix.add_apply, Matrix.of_apply, Fin.lastCases_last,
          Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
        induction k using Fin.lastCases <;> simp [w]
      simp_rw [hcol, ← mul_assoc, mul_comm _ s⁻¹, mul_assoc, ← Finset.mul_sum]
      have hmul : (∑ k : Fin (q + 1), (Zᴴ * Z) a k * w k) =
          if a = Fin.last q then s else 0 := by
        change ((Zᴴ * Z) *ᵥ Fin.lastCases 1 v) a = _
        simpa [Z, s, Q₀, v] using congrFun hWw a
      rw [hmul]
      induction a using Fin.lastCases with
      | last =>
        simp only [↓reduceIte, Matrix.one_apply_eq]
        exact inv_mul_cancel₀ hs
      | cast i => simp [Matrix.one_apply_ne (Fin.castSucc_ne_last i)]
    | cast j =>
      have hcol : ∀ k : Fin (q + 1), B k j.castSucc =
          Fin.lastCases 0 (fun i ↦ (Z₀ᴴ * Z₀)⁻¹ i j) k + (s⁻¹ * star (v j)) * w k := by
        intro k; simp only [B, M₀, Matrix.add_apply, Matrix.of_apply, Fin.lastCases_castSucc,
          Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, Pi.star_apply]
        induction k using Fin.lastCases <;> simp [w]
        ring
      simp_rw [hcol, mul_add, Finset.sum_add_distrib]
      have hM₀_mul : (∑ k : Fin (q + 1),
          (Zᴴ * Z) a k * Fin.lastCases 0 (fun i ↦ (Z₀ᴴ * Z₀)⁻¹ i j) k) =
          Fin.lastCases (- star (v j)) (fun i ↦ if i = j then 1 else 0) a := by
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.lastCases_last, mul_zero, add_zero, Fin.lastCases_castSucc]
        induction a using Fin.lastCases with
        | last =>
          have hlast_row : ∀ i : Fin q,
              (Zᴴ * Z) (Fin.last q) i.castSucc = star ((Z₀ᴴ *ᵥ z) i) := by
            intro i
            simp only [Z, mergeLastCol_def, Matrix.mul_apply, Matrix.conjTranspose_apply,
              Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc, Matrix.mulVec,
              dotProduct, star_sum, star_mul']
            refine Finset.sum_congr rfl fun row _ ↦ ?_
            rw [star_star, mul_comm]
          simp_rw [hlast_row]
          have hGh : ((Z₀ᴴ * Z₀)⁻¹)ᴴ = (Z₀ᴴ * Z₀)⁻¹ := by
            rw [Matrix.conjTranspose_nonsing_inv, Matrix.conjTranspose_mul,
              Matrix.conjTranspose_conjTranspose]
          have hvj : star (v j) = - ∑ i : Fin q, star ((Z₀ᴴ *ᵥ z) i) * (Z₀ᴴ * Z₀)⁻¹ i j := by
            have hv' : star (v j) = - ∑ i : Fin q, star ((Z₀ᴴ * Z₀)⁻¹ j i * (Z₀ᴴ *ᵥ z) i) := by
              simp only [v, Pi.neg_apply, Matrix.mulVec, dotProduct, star_neg, star_sum]
            rw [hv']; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hij : star ((Z₀ᴴ * Z₀)⁻¹ j i) = (Z₀ᴴ * Z₀)⁻¹ i j := by
              simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hGh i) j
            rw [star_mul, hij, mul_comm]
          simp [hvj]
        | cast i' =>
          have hblk : ∀ i : Fin q, (Zᴴ * Z) i'.castSucc i.castSucc = (Z₀ᴴ * Z₀) i' i := by
            intro i; simp [Z, mergeLastCol_def, Matrix.mul_apply]
          simp_rw [hblk]
          have hinv := congrFun (congrFun (Matrix.mul_nonsing_inv (Z₀ᴴ * Z₀) hZ₀) i') j
          simpa [Matrix.mul_apply, Matrix.one_apply] using hinv
      have hw_mul : (∑ k : Fin (q + 1), (Zᴴ * Z) a k * ((s⁻¹ * star (v j)) * w k)) =
          (s⁻¹ * star (v j)) * (if a = Fin.last q then s else 0) := by
        have h1 : (∑ k : Fin (q + 1), (Zᴴ * Z) a k * ((s⁻¹ * star (v j)) * w k)) =
            (s⁻¹ * star (v j)) * ∑ k : Fin (q + 1), (Zᴴ * Z) a k * w k := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
        rw [h1]
        have hmul : (∑ k : Fin (q + 1), (Zᴴ * Z) a k * w k) =
            if a = Fin.last q then s else 0 := by
          change ((Zᴴ * Z) *ᵥ Fin.lastCases 1 v) a = _
          simpa [Z, s, Q₀, v] using congrFun hWw a
        rw [hmul]
      rw [hM₀_mul, hw_mul]
      induction a using Fin.lastCases with
      | last =>
        simp only [Fin.lastCases_last, ↓reduceIte,
          Matrix.one_apply_ne (Fin.castSucc_ne_last j).symm]
        calc
          -star (v j) + s⁻¹ * star (v j) * s = -star (v j) + star (v j) * (s⁻¹ * s) := by ring
          _ = 0 := by rw [inv_mul_cancel₀ hs, mul_one, neg_add_cancel]
      | cast i' =>
        simp only [Fin.lastCases_castSucc, Fin.castSucc_ne_last, ↓reduceIte, mul_zero, add_zero]
        by_cases hij : i' = j
        · subst hij; simp [Matrix.one_apply_eq]
        · simp [hij, Matrix.one_apply_ne ((Fin.castSucc_injective q).ne hij)]
  have hinv_eq : (Zᴴ * Z)⁻¹ = B := Matrix.inv_eq_right_inv hB
  rw [orthProjCompl_def, Matrix.sub_apply, Matrix.one_apply_eq, hinv_eq]
  have hZMZ : (Z * M₀ * Zᴴ) r r = (Z₀ * (Z₀ᴴ * Z₀)⁻¹ * Z₀ᴴ) r r := by
    have hZM : ∀ a : Fin (q + 1), (Z * M₀) r a =
        Fin.lastCases (0 : ℂ) (fun j ↦ (Z₀ * (Z₀ᴴ * Z₀)⁻¹) r j) a := by
      intro a; rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
      induction a using Fin.lastCases with
      | last =>
        have h0 : ∀ y : Fin q, M₀ y.castSucc (Fin.last q) = 0 := fun y ↦ by simp [M₀]
        have h1 : M₀ (Fin.last q) (Fin.last q) = 0 := by simp [M₀]
        simp [h0, h1]
      | cast j =>
        have h0 : M₀ (Fin.last q) j.castSucc = 0 := by simp [M₀]
        have h1 : ∀ y : Fin q, M₀ y.castSucc j.castSucc = (Z₀ᴴ * Z₀)⁻¹ y j := fun y ↦ by simp [M₀]
        have h2 : ∀ y : Fin q, Z r y.castSucc = Z₀ r y := fun y ↦ by simp [Z, mergeLastCol_def]
        simp [h0, h1, h2, Matrix.mul_apply]
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    simp_rw [hZM]
    simp [Z, mergeLastCol_def, Matrix.mul_apply]
  have hZwZ : (Z * (s⁻¹ • Matrix.vecMulVec w (star w)) * Zᴴ) r r =
      s⁻¹ * ((Q₀ *ᵥ z) r * star ((Q₀ *ᵥ z) r)) := by
    have h1 : (Z * (s⁻¹ • Matrix.vecMulVec w (star w)) * Zᴴ) r r =
        s⁻¹ * ((Z *ᵥ w) r * star ((Z *ᵥ w) r)) := by
      simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
        Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct, Pi.star_apply, star_sum,
        star_mul', Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
    rw [h1, hZw]
  have hprod : (Z * B * Zᴴ) r r = (Z * M₀ * Zᴴ) r r +
      (Z * (s⁻¹ • Matrix.vecMulVec w (star w)) * Zᴴ) r r := by
    simp only [B, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
  rw [hprod, hZMZ, hZwZ]
  simp only [Q₀, orthProjCompl_def, Matrix.sub_apply, Matrix.one_apply_eq, s]; ring

/-- Existence of a partial isometry `U` whose rows form an orthonormal basis of the range of
`Matrix.orthProjCompl Z₀`. -/
theorem exists_isometry_orthProjCompl {M q : ℕ}
    {Z₀ : Matrix (Fin M) (Fin q) ℂ} (hZ₀ : IsUnit (Z₀ᴴ * Z₀).det) :
    ∃ U : Matrix (Fin (M - q)) (Fin M) ℂ,
      U * Uᴴ = 1 ∧ Uᴴ * U = orthProjCompl Z₀ := by
  let P := orthProjCompl Z₀
  let pL : EuclideanSpace ℂ (Fin M) →ₗ[ℂ] EuclideanSpace ℂ (Fin M) := Matrix.toEuclideanLin P
  let zL : EuclideanSpace ℂ (Fin q) →ₗ[ℂ] EuclideanSpace ℂ (Fin M) := Matrix.toEuclideanLin Z₀
  have hP_herm : Pᴴ = P := orthProjCompl_conjTranspose Z₀
  have hP_idem : P * P = P := orthProjCompl_mul_orthProjCompl hZ₀
  have hpL_apply (x : EuclideanSpace ℂ (Fin M)) : (pL x).ofLp = P *ᵥ x.ofLp := rfl
  have hzL_apply (x : EuclideanSpace ℂ (Fin q)) : (zL x).ofLp = Z₀ *ᵥ x.ofLp := rfl
  have hzL_inj : Function.Injective zL := by
    rw [injective_iff_map_eq_zero]; intro x hx
    have h0 : Z₀ *ᵥ x.ofLp = 0 := by simpa [hzL_apply] using congrArg WithLp.ofLp hx
    have h1 : x.ofLp = 0 := by
      calc
        x.ofLp = ((Z₀ᴴ * Z₀)⁻¹ * (Z₀ᴴ * Z₀)) *ᵥ x.ofLp := by
              rw [Matrix.nonsing_inv_mul _ hZ₀, Matrix.one_mulVec]
        _ = (Z₀ᴴ * Z₀)⁻¹ *ᵥ (Z₀ᴴ *ᵥ (Z₀ *ᵥ x.ofLp)) := by
              rw [← Matrix.mul_assoc, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        _ = 0 := by rw [h0, Matrix.mulVec_zero, Matrix.mulVec_zero]
    exact WithLp.ofLp_injective 2 h1
  have hker : LinearMap.ker pL = LinearMap.range zL := by
    ext x; constructor
    · intro hx
      have hPx : P *ᵥ x.ofLp = 0 := by simpa [hpL_apply] using congrArg WithLp.ofLp hx
      refine ⟨WithLp.toLp 2 (((Z₀ᴴ * Z₀)⁻¹ * Z₀ᴴ) *ᵥ x.ofLp), WithLp.ofLp_injective 2 ?_⟩
      have hsub : x.ofLp - Z₀ *ᵥ (((Z₀ᴴ * Z₀)⁻¹ * Z₀ᴴ) *ᵥ x.ofLp) = P *ᵥ x.ofLp := by
        simp [P, orthProjCompl_def, Matrix.sub_mulVec, Matrix.one_mulVec,
          Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [hzL_apply, WithLp.ofLp_toLp]; exact (sub_eq_zero.mp (hsub.trans hPx)).symm
    · rintro ⟨y, rfl⟩
      rw [LinearMap.mem_ker]; apply WithLp.ofLp_injective 2
      simp only [hpL_apply, hzL_apply, P, WithLp.ofLp_zero]
      rw [Matrix.mulVec_mulVec, orthProjCompl_mul_self_right hZ₀, Matrix.zero_mulVec]
  have hdim : Module.finrank ℂ (LinearMap.range pL) = M - q := by
    have h1 := LinearMap.finrank_range_add_finrank_ker pL
    rw [hker, LinearMap.finrank_range_of_inj hzL_inj, finrank_euclideanSpace_fin,
      finrank_euclideanSpace_fin] at h1
    omega
  let b : OrthonormalBasis (Fin (M - q)) ℂ (LinearMap.range pL) :=
    (stdOrthonormalBasis ℂ (LinearMap.range pL)).reindex (finCongr hdim)
  let U : Matrix (Fin (M - q)) (Fin M) ℂ :=
    Matrix.of fun i r ↦ star (((b i : LinearMap.range pL) : EuclideanSpace ℂ (Fin M)).ofLp r)
  have hinner_b (i : Fin (M - q)) (x : EuclideanSpace ℂ (Fin M)) :
      (U *ᵥ x.ofLp) i = ⟪(b i : LinearMap.range pL),
        (⟨pL x, LinearMap.mem_range_self pL x⟩ : LinearMap.range pL)⟫_ℂ := by
    obtain ⟨y, hy⟩ := (b i).2
    have hbi : P *ᵥ ((b i : LinearMap.range pL) : EuclideanSpace ℂ (Fin M)).ofLp =
        ((b i : LinearMap.range pL) : EuclideanSpace ℂ (Fin M)).ofLp := by
      have : pL (b i : EuclideanSpace ℂ (Fin M)) = (b i : EuclideanSpace ℂ (Fin M)) := by
        rw [← hy]; apply WithLp.ofLp_injective 2; simp only [hpL_apply]
        rw [Matrix.mulVec_mulVec, hP_idem]
      exact congrArg WithLp.ofLp this
    calc
      (U *ᵥ x.ofLp) i
          = star (((b i : LinearMap.range pL) : EuclideanSpace ℂ (Fin M)).ofLp) ⬝ᵥ x.ofLp := rfl
      _ = star (P *ᵥ ((b i : LinearMap.range pL) : EuclideanSpace ℂ (Fin M)).ofLp) ⬝ᵥ x.ofLp := by
          rw [hbi]
      _ = star (((b i : LinearMap.range pL) : EuclideanSpace ℂ (Fin M)).ofLp) ⬝ᵥ (P *ᵥ x.ofLp) := by
          rw [Matrix.star_mulVec, hP_herm, ← Matrix.dotProduct_mulVec]
      _ = ⟪(b i : LinearMap.range pL),
            (⟨pL x, LinearMap.mem_range_self pL x⟩ : LinearMap.range pL)⟫_ℂ := by
          simp [Submodule.coe_inner, EuclideanSpace.inner_eq_star_dotProduct, hpL_apply,
            dotProduct_comm]
  refine ⟨U, ?_, ?_⟩
  · ext i j
    simpa [U, Matrix.mul_apply, Matrix.one_apply, Submodule.coe_inner,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm] using
      orthonormal_iff_ite.mp b.orthonormal i j
  · ext r s
    let er : EuclideanSpace ℂ (Fin M) := WithLp.toLp 2 (Pi.single r (1 : ℂ))
    let es : EuclideanSpace ℂ (Fin M) := WithLp.toLp 2 (Pi.single s (1 : ℂ))
    let ur : LinearMap.range pL := ⟨pL er, LinearMap.mem_range_self pL er⟩
    let us : LinearMap.range pL := ⟨pL es, LinearMap.mem_range_self pL es⟩
    have hlhs : (Uᴴ * U) r s = ∑ i : Fin (M - q), ⟪ur, b i⟫_ℂ * ⟪b i, us⟫_ℂ := by
      rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h1 : (U *ᵥ er.ofLp) i = U i r := by
        change (U *ᵥ Pi.single r (1 : ℂ)) i = U i r
        simp [Matrix.mulVec_single]
      have h2 : (U *ᵥ es.ofLp) i = U i s := by
        change (U *ᵥ Pi.single s (1 : ℂ)) i = U i s
        simp [Matrix.mulVec_single]
      rw [Matrix.conjTranspose_apply, ← h1, ← h2, hinner_b i er, hinner_b i es]
      change (starRingEnd ℂ) ⟪b i, ur⟫_ℂ * ⟪b i, us⟫_ℂ = ⟪ur, b i⟫_ℂ * ⟪b i, us⟫_ℂ
      rw [inner_conj_symm]
    have hrhs : ⟪ur, us⟫_ℂ = P r s := by
      change ⟪pL er, pL es⟫_ℂ = P r s
      simp only [EuclideanSpace.inner_eq_star_dotProduct, hpL_apply, er, es]
      rw [dotProduct_comm, Matrix.star_mulVec, hP_herm, ← Matrix.dotProduct_mulVec,
        Matrix.mulVec_mulVec, hP_idem]
      change (star (Pi.single r (1 : ℂ)) ⬝ᵥ (P *ᵥ Pi.single s (1 : ℂ))) = P r s
      simp [Matrix.mulVec_single]
    exact hlhs.trans ((b.sum_inner_mul_inner ur us).trans hrhs)

/-- Existence of a unitary matrix `V` rotating a unit vector `e₀ : Fin m → ℂ` to the first
standard basis vector `Pi.single ⟨0, hm⟩ 1`. -/
theorem exists_unitary_col_zero {m : ℕ} (hm : 0 < m) (e₀ : Fin m → ℂ)
    (he₀ : star e₀ ⬝ᵥ e₀ = 1) :
    ∃ V : Matrix (Fin m) (Fin m) ℂ,
      V * Vᴴ = 1 ∧ V *ᵥ e₀ = Pi.single ⟨0, hm⟩ (1 : ℂ) := by
  classical
  let x₀ : EuclideanSpace ℂ (Fin m) := WithLp.toLp 2 e₀
  have hx₀_norm : ‖x₀‖ = 1 := by
    have hsq : ‖x₀‖ ^ 2 = (1 : ℝ) := by
      rw [EuclideanSpace.norm_sq_eq]
      have hre : (∑ i : Fin m, star (e₀ i) * e₀ i).re = 1 := by
        simpa [dotProduct] using congrArg Complex.re he₀
      rw [← hre, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change ‖e₀ i‖ ^ 2 = ((starRingEnd ℂ) (e₀ i) * e₀ i).re
      rw [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    have h1 := sq_eq_one_iff.mp hsq
    rcases h1 with h | h
    · exact h
    · exfalso; linarith [norm_nonneg x₀]
  have hx₀_ne : x₀ ≠ 0 := fun h ↦ by simp [h] at hx₀_norm
  let K : Submodule ℂ (EuclideanSpace ℂ (Fin m)) := ℂ ∙ x₀
  have hfin' : Module.finrank ℂ (EuclideanSpace ℂ (Fin m)) = (m - 1) + 1 := by
    rw [finrank_euclideanSpace_fin]; omega
  let _ : Fact (Module.finrank ℂ (EuclideanSpace ℂ (Fin m)) = (m - 1) + 1) := ⟨hfin'⟩
  have hfin : Module.finrank ℂ Kᗮ = m - 1 :=
    Submodule.finrank_orthogonal_span_singleton (n := m - 1) hx₀_ne
  let bK : OrthonormalBasis (Fin (m - 1)) ℂ Kᗮ :=
    (stdOrthonormalBasis ℂ Kᗮ).reindex (finCongr hfin)
  let eFin : Fin m ≃ Unit ⊕ Fin (m - 1) :=
    { toFun := fun i ↦ if h : i.1 = 0 then Sum.inl () else Sum.inr ⟨i.1 - 1, by omega⟩
      invFun := Sum.elim (fun _ ↦ ⟨0, hm⟩) (fun j ↦ ⟨j.1 + 1, by omega⟩)
      left_inv := fun i ↦ by
        dsimp only
        split_ifs with h
        · ext; exact h.symm
        · ext; dsimp; omega
      right_inv := by
        rintro (⟨⟩ | j)
        · change (if _ : (0 : ℕ) = 0 then Sum.inl () else _) = Sum.inl ()
          simp only [↓reduceDIte]
        · change (if _ : j.1 + 1 = 0 then Sum.inl () else
            Sum.inr ⟨j.1 + 1 - 1, by omega⟩) = Sum.inr j
          have hj : j.1 + 1 ≠ 0 := Nat.succ_ne_zero j.1
          simp only [hj, ↓reduceDIte, Nat.add_sub_cancel] }
  let v : Fin m → EuclideanSpace ℂ (Fin m) :=
    fun i ↦ Sum.elim (fun _ ↦ x₀) (fun j ↦ (bK j : EuclideanSpace ℂ (Fin m))) (eFin i)
  have hv : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]; intro a b
    rcases ha : eFin a with ⟨⟩ | ja <;> rcases hb : eFin b with ⟨⟩ | jb
    · have hab : a = b := eFin.injective (ha.trans hb.symm); subst hab; simp [v, ha, hx₀_norm]
    · have hab : a ≠ b := fun h ↦ by subst h; rw [ha] at hb; cases hb
      simp only [v, ha, hb, Sum.elim_inl, Sum.elim_inr, hab, ↓reduceIte]
      exact (bK jb).2 x₀ (Submodule.mem_span_singleton_self x₀)
    · have hab : a ≠ b := fun h ↦ by subst h; rw [ha] at hb; cases hb
      simp only [v, ha, hb, Sum.elim_inr, Sum.elim_inl, hab, ↓reduceIte]
      rw [inner_eq_zero_symm]; exact (bK ja).2 x₀ (Submodule.mem_span_singleton_self x₀)
    · have hab : (a = b) ↔ (ja = jb) := by rw [← eFin.injective.eq_iff, ha, hb]; simp
      simp only [v, ha, hb, Sum.elim_inr, hab]
      exact orthonormal_iff_ite.mp bK.orthonormal ja jb
  let V : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun a b ↦ star ((v a).ofLp b)
  refine ⟨V, ?_, ?_⟩
  · ext a b
    simpa [V, Matrix.mul_apply, Matrix.one_apply, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, mul_comm] using orthonormal_iff_ite.mp hv a b
  · ext a
    have h0 : eFin ⟨0, hm⟩ = Sum.inl () := by simp [eFin]
    have ha : (V *ᵥ e₀) a = ⟪v a, x₀⟫_ℂ := by
      simp only [V, Matrix.mulVec, dotProduct, Matrix.of_apply,
        EuclideanSpace.inner_eq_star_dotProduct, x₀]
      refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [ha]
    by_cases ha0 : a = ⟨0, hm⟩
    · subst ha0
      simpa [v, h0, Pi.single_eq_same] using orthonormal_iff_ite.mp hv ⟨0, hm⟩ ⟨0, hm⟩
    · simpa [v, h0, ha0, Pi.single_eq_of_ne ha0] using
        orthonormal_iff_ite.mp hv a ⟨0, hm⟩

end ColumnUpdate

end Matrix
