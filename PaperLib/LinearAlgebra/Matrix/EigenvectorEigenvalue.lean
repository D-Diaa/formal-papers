/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# The Eigenvector-Eigenvalue Identity for Hermitian Matrices

This module proves the eigenvector-eigenvalue identity of Denton, Parke, Tao, and Zhang
(Bull. Amer. Math. Soc. 59 (2022), 31-58, Theorem 1) for finite Hermitian matrices over an
arbitrary `RCLike` scalar field `𝕜` (in particular `ℝ` and `ℂ`), together with its underlying
polynomial adjugate identity and `Fin (n + 1)` specializations.

## Main declarations

- `Matrix.adjugate_conj_of_mul_eq_one`: conjugation invariance of the adjugate under two-sided
  inverse matrices over any commutative ring.
- `Matrix.IsHermitian.charmatrix_adjugate_diag_eq_sum`: polynomial identity expressing the
  characteristic polynomial of the `j`-deleted principal minor of `A` as a weighted sum over an
  orthonormal eigenbasis of `A`.
- `Matrix.IsHermitian.eigenvector_eigenvalue_identity`: the eigenvector-eigenvalue identity for an
  arbitrary orthonormal eigenbasis `(v, lam)` of a Hermitian matrix `A` and its `{k // k ≠ j}`
  principal minor.
- `Matrix.IsHermitian.eigenvector_eigenvalue_identity_fin`: specialization to `Fin (n + 1)`
  Hermitian matrices with `j.succAbove` principal minor.
- `Matrix.IsHermitian.eigenvectorBasis_eigenvalue_identity` and
  `Matrix.IsHermitian.eigenvectorBasis_eigenvalue_identity_fin`: specializations to Mathlib's
  canonical `hA.eigenvectorBasis` and `hA.eigenvalues`.
- `Matrix.IsHermitian.eigenvector_eigenvalue_fin_two_witness` and
  `Matrix.not_eigenvector_eigenvalue_of_nonHermitian_witness`: concrete non-vacuity and sharpness
  witnesses.
-/

public section

open scoped BigOperators Matrix Polynomial

namespace Matrix

section AdjugateHelpers

/-- Conjugation of any matrix `D` by mutually inverse matrices `U, V` (`U * V = 1`, `V * U = 1`)
commutes with `Matrix.adjugate` over any commutative ring. -/
theorem adjugate_conj_of_mul_eq_one {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U V D : Matrix ι ι R) (hUV : U * V = 1) (hVU : V * U = 1) :
    adjugate (U * D * V) = U * adjugate D * V := by
  have hAdjU : adjugate U = U.det • V := by
    calc
      adjugate U = adjugate U * 1 := (mul_one _).symm
      _ = adjugate U * (U * V) := by rw [hUV]
      _ = (adjugate U * U) * V := (Matrix.mul_assoc _ _ _).symm
      _ = (U.det • (1 : Matrix ι ι R)) * V := by rw [adjugate_mul]
      _ = U.det • V := by simp
  have hAdjV : adjugate V = V.det • U := by
    calc
      adjugate V = adjugate V * 1 := (mul_one _).symm
      _ = adjugate V * (V * U) := by rw [hVU]
      _ = (adjugate V * V) * U := (Matrix.mul_assoc _ _ _).symm
      _ = (V.det • (1 : Matrix ι ι R)) * U := by rw [adjugate_mul]
      _ = V.det • U := by simp
  have hDet : V.det * U.det = 1 := by
    rw [← det_mul, hVU, det_one]
  calc
    adjugate (U * D * V) = adjugate V * adjugate (U * D) := adjugate_mul_distrib (U * D) V
    _ = adjugate V * (adjugate D * adjugate U) := by rw [adjugate_mul_distrib U D]
    _ = (V.det • U) * adjugate D * (U.det • V) := by
          rw [hAdjV, hAdjU, Matrix.mul_assoc]
    _ = (V.det * U.det) • (U * adjugate D * V) := by
          simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm]
    _ = U * adjugate D * V := by rw [hDet, one_smul]

private lemma adjugate_diag_eq_det_submatrix_ne {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι R) (u : ι) :
    M.adjugate u u = (M.submatrix (Subtype.val : {v : ι // v ≠ u} → ι) Subtype.val).det := by
  let e : Unit ⊕ {v : ι // v ≠ u} ≃ ι :=
    { toFun := Sum.elim (fun _ ↦ u) Subtype.val
      invFun := fun v ↦ if h : v = u then Sum.inl () else Sum.inr ⟨v, h⟩
      left_inv := fun x ↦ by
        cases x with
        | inl x => cases x; simp
        | inr v => simp [v.2]
      right_inv := fun v ↦ by by_cases h : v = u <;> simp [h] }
  rw [adjugate_apply, ← det_submatrix_equiv_self e]
  have hblock :
      (M.updateRow u (Pi.single u 1)).submatrix e e =
        fromBlocks (1 : Matrix Unit Unit R) 0 (of fun v _ ↦ M v.1 u)
          (M.submatrix (Subtype.val : {v : ι // v ≠ u} → ι) Subtype.val) := by
    ext x y
    cases x with
    | inl x =>
      cases y with
      | inl y => cases x; cases y; simp [e]
      | inr y => simp [e, y.2]
    | inr x =>
      cases y with
      | inl y => simp [e, x.2]
      | inr y => simp [e, x.2]
  rw [hblock, det_fromBlocks_zero₁₂, det_one, one_mul]

private lemma charmatrix_submatrix_val {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι R) (j : ι) :
    A.charmatrix.submatrix (Subtype.val : {k : ι // k ≠ j} → ι) Subtype.val =
      (A.submatrix (Subtype.val : {k : ι // k ≠ j} → ι) Subtype.val).charmatrix := by
  ext ⟨a, ha⟩ ⟨b, hb⟩
  by_cases hab : a = b
  · subst hab
    simp [charmatrix_apply_eq]
  · have hab' : (⟨a, ha⟩ : {k : ι // k ≠ j}) ≠ ⟨b, hb⟩ := fun h ↦ hab (congrArg Subtype.val h)
    simp [charmatrix_apply_ne _ _ _ hab, charmatrix_apply_ne _ _ _ hab']

end AdjugateHelpers

namespace IsHermitian

section General

variable {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma eq_unitary_mul_diagonal_of_basis {A : Matrix ι ι 𝕜}
    (v : OrthonormalBasis ι 𝕜 (EuclideanSpace 𝕜 ι)) (lam : ι → ℝ)
    (hv : ∀ i : ι, A *ᵥ ⇑(v i) = (lam i : 𝕜) • ⇑(v i)) :
    let U : Matrix ι ι 𝕜 := (EuclideanSpace.basisFun ι 𝕜).toBasis.toMatrix v.toBasis
    U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧
      A = U * diagonal (fun k ↦ (lam k : 𝕜)) * Uᴴ := by
  classical
  let U : Matrix ι ι 𝕜 := (EuclideanSpace.basisFun ι 𝕜).toBasis.toMatrix v.toBasis
  have hUmem : U ∈ Matrix.unitaryGroup ι 𝕜 :=
    (EuclideanSpace.basisFun ι 𝕜).toMatrix_orthonormalBasis_mem_unitary v
  have hU1 : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff.mp hUmem)
  have hU2 : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff'.mp hUmem)
  have hUentry : ∀ r k : ι, U r k = ⇑(v k) r := by
    intro r k
    simp only [U, Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis]
    rfl
  have hUcol : ∀ k : ι, U *ᵥ Pi.single k 1 = ⇑(v k) := by
    intro k
    ext r
    simp [hUentry r k]
  have hAU_col : ∀ k : ι,
      (A * U) *ᵥ Pi.single k 1 = (U * diagonal (fun r ↦ (lam r : 𝕜))) *ᵥ Pi.single k 1 := by
    intro k
    calc
      (A * U) *ᵥ Pi.single k 1 = A *ᵥ (U *ᵥ Pi.single k 1) := by rw [mulVec_mulVec]
      _ = A *ᵥ ⇑(v k) := by rw [hUcol k]
      _ = (lam k : 𝕜) • ⇑(v k) := hv k
      _ = (lam k : 𝕜) • (U *ᵥ Pi.single k 1) := by rw [hUcol k]
      _ = U *ᵥ ((lam k : 𝕜) • Pi.single k 1) := (mulVec_smul _ _ _).symm
      _ = U *ᵥ (diagonal (fun r ↦ (lam r : 𝕜)) *ᵥ Pi.single k 1) := by
          rw [diagonal_mulVec_single]
          congr 1
          ext r
          by_cases hr : r = k <;> simp [hr]
      _ = (U * diagonal (fun r ↦ (lam r : 𝕜))) *ᵥ Pi.single k 1 := by rw [mulVec_mulVec]
  have hAU : A * U = U * diagonal (fun k ↦ (lam k : 𝕜)) := by
    ext r k
    have h := congrFun (hAU_col k) r
    simpa [mulVec_single_one] using h
  refine ⟨hU1, hU2, ?_⟩
  calc
    A = A * (U * Uᴴ) := by rw [hU1, mul_one]
    _ = (A * U) * Uᴴ := (Matrix.mul_assoc _ _ _).symm
    _ = U * diagonal (fun k ↦ (lam k : 𝕜)) * Uᴴ := by rw [hAU]

private lemma norm_sq_eq_mul_conj {a : 𝕜} :
    ((‖a‖ ^ 2 : ℝ) : 𝕜) = a * star a := by
  have h : ((‖a‖ : 𝕜) ^ 2) = (starRingEnd 𝕜) a * a := (RCLike.conj_mul a).symm
  have h1 : ((‖a‖ ^ 2 : ℝ) : 𝕜) = (‖a‖ : 𝕜) ^ 2 := by push_cast; rfl
  rw [h1, h, mul_comm, RCLike.star_def]

/-- **Polynomial adjugate form of the eigenvector-eigenvalue identity**: for any Hermitian matrix
`A`, orthonormal eigenbasis `(v, lam)`, and index `j`, the characteristic polynomial of the
`j`-deleted principal submatrix `A[{k // k ≠ j}, {k // k ≠ j}]` equals the weighted sum
`∑ i, ‖v i j‖² * ∏ k ≠ i, (X - lam k)`. -/
theorem charmatrix_adjugate_diag_eq_sum {A : Matrix ι ι 𝕜} (_hA : A.IsHermitian)
    (v : OrthonormalBasis ι 𝕜 (EuclideanSpace 𝕜 ι)) (lam : ι → ℝ)
    (hv : ∀ i : ι, A *ᵥ ⇑(v i) = (lam i : 𝕜) • ⇑(v i)) (j : ι) :
    (A.submatrix (Subtype.val : {k : ι // k ≠ j} → ι) Subtype.val).charpoly =
      ∑ i : ι, Polynomial.C ((‖⇑(v i) j‖ ^ 2 : ℝ) : 𝕜) *
        ∏ k ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (lam k : 𝕜)) := by
  classical
  let U : Matrix ι ι 𝕜 := (EuclideanSpace.basisFun ι 𝕜).toBasis.toMatrix v.toBasis
  obtain ⟨hU1, hU2, hAeq⟩ := eq_unitary_mul_diagonal_of_basis v lam hv
  let UC : Matrix ι ι 𝕜[X] := U.map Polynomial.C
  let VC : Matrix ι ι 𝕜[X] := Uᴴ.map Polynomial.C
  have hUC1 : UC * VC = 1 := by
    rw [← Matrix.map_mul, hU1, Matrix.map_one _ (by simp) (by simp)]
  have hUC2 : VC * UC = 1 := by
    rw [← Matrix.map_mul, hU2, Matrix.map_one _ (by simp) (by simp)]
  have hChar :
      A.charmatrix = UC * (diagonal (fun k ↦ (lam k : 𝕜))).charmatrix * VC := by
    have h1 : (diagonal (fun k ↦ (lam k : 𝕜))).charmatrix =
        scalar ι Polynomial.X - (diagonal (fun k ↦ (lam k : 𝕜))).map Polynomial.C := rfl
    have h2 : A.charmatrix = scalar ι Polynomial.X - A.map Polynomial.C := rfl
    rw [h1, h2]
    have hScalar : UC * scalar ι Polynomial.X * VC = scalar ι Polynomial.X := by
      ext a b
      simp only [Matrix.mul_apply, scalar_apply, diagonal_apply]
      have hsum :
          ∑ k : ι, (∑ r : ι, UC a r * if r = k then (Polynomial.X : 𝕜[X]) else 0) * VC k b =
            Polynomial.X * (UC * VC) a b := by
        rw [Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        ring
      have hUC1ab : (UC * VC) a b = if a = b then (1 : 𝕜[X]) else 0 := by
        rw [hUC1, Matrix.one_apply]
      rw [hsum, hUC1ab]
      split_ifs <;> simp
    have hAmap : A.map Polynomial.C =
        UC * (diagonal (fun k ↦ (lam k : 𝕜))).map Polynomial.C * VC := by
      conv_lhs => rw [hAeq]
      simp only [UC, VC, U, Matrix.map_mul]
    rw [Matrix.mul_sub, Matrix.sub_mul, hScalar, hAmap]
  have hAdj :
      A.charmatrix.adjugate j j =
        (UC * (diagonal (fun k ↦ (lam k : 𝕜))).charmatrix.adjugate * VC) j j := by
    rw [hChar, adjugate_conj_of_mul_eq_one UC VC _ hUC1 hUC2]
  have hLHS :
      A.charmatrix.adjugate j j =
        (A.submatrix (Subtype.val : {k : ι // k ≠ j} → ι) Subtype.val).charpoly := by
    rw [adjugate_diag_eq_det_submatrix_ne, charmatrix_submatrix_val]
    rfl
  rw [hLHS] at hAdj
  rw [hAdj, charmatrix_diagonal, adjugate_diagonal]
  simp only [Matrix.mul_apply, Matrix.diagonal_apply]
  calc
    ∑ x : ι, (∑ x_1 : ι, UC j x_1 * (if x_1 = x then
        ∏ k ∈ Finset.univ.erase x_1, (Polynomial.X - Polynomial.C (lam k : 𝕜)) else 0)) * VC x j
      = ∑ i : ι, UC j i * (∏ k ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (lam k : 𝕜))) *
          VC i j := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    _ = ∑ i : ι, Polynomial.C ((‖⇑(v i) j‖ ^ 2 : ℝ) : 𝕜) *
          ∏ k ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (lam k : 𝕜)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hUji : U j i = ⇑(v i) j := by
          simp only [U, Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis]
          rfl
        have hVij : Uᴴ i j = star (U j i) := rfl
        simp only [UC, VC, Matrix.map_apply, hVij, hUji]
        rw [norm_sq_eq_mul_conj, Polynomial.C_mul]
        ring

/-- **Eigenvector-eigenvalue identity** (Denton–Parke–Tao–Zhang): for a Hermitian matrix `A`
with orthonormal eigenbasis `(v, lam)`, and any indices `i, j`,
`‖v_i(j)‖² ∏_{k ≠ i} (λ_i(A) - λ_k(A)) = ∏_k (λ_i(A) - λ_k(M_j))`,
where `M_j` is the principal minor obtained by deleting row and column `j`. -/
theorem eigenvector_eigenvalue_identity {A : Matrix ι ι 𝕜} (hA : A.IsHermitian)
    (v : OrthonormalBasis ι 𝕜 (EuclideanSpace 𝕜 ι)) (lam : ι → ℝ)
    (hv : ∀ i : ι, A *ᵥ ⇑(v i) = (lam i : 𝕜) • ⇑(v i)) (i j : ι) :
    ‖⇑(v i) j‖ ^ 2 * ∏ k ∈ Finset.univ.erase i, (lam i - lam k) =
      ∏ k : {k : ι // k ≠ j}, (lam i - (hA.submatrix Subtype.val).eigenvalues k) := by
  classical
  let M : Matrix {k : ι // k ≠ j} {k : ι // k ≠ j} 𝕜 :=
    A.submatrix (Subtype.val : {k : ι // k ≠ j} → ι) Subtype.val
  have hM : M.IsHermitian := hA.submatrix Subtype.val
  have hPoly := hA.charmatrix_adjugate_diag_eq_sum v lam hv j
  have hEval := congrArg (Polynomial.evalRingHom (lam i : 𝕜)) hPoly
  rw [hM.charpoly_eq] at hEval
  simp only [Polynomial.coe_evalRingHom, map_prod, map_sub, Polynomial.eval_X,
    Polynomial.eval_C, map_sum, map_mul] at hEval
  have hSum :
      ∑ r : ι, ((‖⇑(v r) j‖ ^ 2 : ℝ) : 𝕜) *
          ∏ k ∈ Finset.univ.erase r, ((lam i : 𝕜) - (lam k : 𝕜)) =
        ((‖⇑(v i) j‖ ^ 2 : ℝ) : 𝕜) *
          ∏ k ∈ Finset.univ.erase i, ((lam i : 𝕜) - (lam k : 𝕜)) := by
    refine Finset.sum_eq_single i ?_ ?_
    · intro r _ hri
      have hiMem : i ∈ Finset.univ.erase r := Finset.mem_erase.mpr ⟨hri.symm, Finset.mem_univ i⟩
      rw [Finset.prod_eq_zero hiMem (sub_self _), mul_zero]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [hSum] at hEval
  apply RCLike.ofReal_injective (K := 𝕜)
  push_cast
  simpa only [RCLike.ofReal_pow] using hEval.symm

/-- `Fin (n + 1)` form of the **eigenvector-eigenvalue identity**, using `j.succAbove` for the
`n × n` principal minor `M_j` obtained by deleting row and column `j`. -/
theorem eigenvector_eigenvalue_identity_fin {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜}
    (hA : A.IsHermitian)
    (v : OrthonormalBasis (Fin (n + 1)) 𝕜 (EuclideanSpace 𝕜 (Fin (n + 1))))
    (lam : Fin (n + 1) → ℝ)
    (hv : ∀ i : Fin (n + 1), A *ᵥ ⇑(v i) = (lam i : 𝕜) • ⇑(v i))
    (i j : Fin (n + 1)) :
    ‖⇑(v i) j‖ ^ 2 * ∏ k ∈ Finset.univ.erase i, (lam i - lam k) =
      ∏ k : Fin n, (lam i - (hA.submatrix j.succAbove).eigenvalues k) := by
  classical
  let g : Fin n → {k : Fin (n + 1) // k ≠ j} := fun k ↦ ⟨j.succAbove k, Fin.succAbove_ne j k⟩
  have hg_inj : Function.Injective g := by
    intro a b hab
    exact Fin.succAbove_right_injective (congrArg Subtype.val hab)
  have hcard : Fintype.card (Fin n) = Fintype.card {k : Fin (n + 1) // k ≠ j} := by
    simp [Fintype.card_subtype_compl]
  let e : Fin n ≃ {k : Fin (n + 1) // k ≠ j} :=
    Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, hcard⟩)
  let M₁ : Matrix (Fin n) (Fin n) 𝕜 := A.submatrix j.succAbove j.succAbove
  let M₂ : Matrix {k : Fin (n + 1) // k ≠ j} {k : Fin (n + 1) // k ≠ j} 𝕜 :=
    A.submatrix Subtype.val Subtype.val
  have hM₁ : M₁.IsHermitian := hA.submatrix j.succAbove
  have hM₂ : M₂.IsHermitian := hA.submatrix Subtype.val
  have hCharEq : M₁.charpoly = M₂.charpoly := by
    have hM₂eq : M₂ = Matrix.reindex e e M₁ := by
      ext ⟨a, ha⟩ ⟨b, hb⟩
      have ha' : j.succAbove (e.symm ⟨a, ha⟩) = a :=
        congrArg Subtype.val (e.apply_symm_apply ⟨a, ha⟩)
      have hb' : j.succAbove (e.symm ⟨b, hb⟩) = b :=
        congrArg Subtype.val (e.apply_symm_apply ⟨b, hb⟩)
      simp [Matrix.reindex_apply, M₁, M₂, ha', hb']
    rw [hM₂eq, charpoly_reindex]
  have hEv :
      ∏ k : Fin n, ((lam i : 𝕜) - (hM₁.eigenvalues k : 𝕜)) =
        ∏ k : {k : Fin (n + 1) // k ≠ j}, ((lam i : 𝕜) - (hM₂.eigenvalues k : 𝕜)) := by
    have h := congrArg (Polynomial.eval (lam i : 𝕜)) hCharEq
    simpa only [hM₁.charpoly_eq, hM₂.charpoly_eq, Polynomial.eval_prod, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C] using h
  have hId := hA.eigenvector_eigenvalue_identity v lam hv i j
  have hEvReal :
      ∏ k : Fin n, (lam i - hM₁.eigenvalues k) =
        ∏ k : {k : Fin (n + 1) // k ≠ j}, (lam i - hM₂.eigenvalues k) := by
    apply RCLike.ofReal_injective (K := 𝕜)
    push_cast
    exact hEv
  exact hId.trans hEvReal.symm

/-- Canonical specialization of `eigenvector_eigenvalue_identity` to `hA.eigenvectorBasis` and
`hA.eigenvalues`. -/
theorem eigenvectorBasis_eigenvalue_identity {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) (i j : ι) :
    ‖⇑(hA.eigenvectorBasis i) j‖ ^ 2 *
        ∏ k ∈ Finset.univ.erase i, (hA.eigenvalues i - hA.eigenvalues k) =
      ∏ k : {k : ι // k ≠ j}, (hA.eigenvalues i - (hA.submatrix Subtype.val).eigenvalues k) :=
  hA.eigenvector_eigenvalue_identity hA.eigenvectorBasis hA.eigenvalues
    (fun k ↦ by simpa [RCLike.real_smul_eq_coe_smul] using hA.mulVec_eigenvectorBasis k) i j

/-- Canonical specialization of `eigenvector_eigenvalue_identity_fin` to `hA.eigenvectorBasis`
and `hA.eigenvalues`. -/
theorem eigenvectorBasis_eigenvalue_identity_fin {n : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜} (hA : A.IsHermitian) (i j : Fin (n + 1)) :
    ‖⇑(hA.eigenvectorBasis i) j‖ ^ 2 *
        ∏ k ∈ Finset.univ.erase i, (hA.eigenvalues i - hA.eigenvalues k) =
      ∏ k : Fin n, (hA.eigenvalues i - (hA.submatrix j.succAbove).eigenvalues k) :=
  hA.eigenvector_eigenvalue_identity_fin hA.eigenvectorBasis hA.eigenvalues
    (fun k ↦ by simpa [RCLike.real_smul_eq_coe_smul] using hA.mulVec_eigenvectorBasis k) i j

end General

section Witnesses

/-- Non-vacuity witness on a non-diagonal `2 × 2` real symmetric matrix: both sides of
`eigenvectorBasis_eigenvalue_identity_fin` evaluate cleanly on the deleted diagonal minors. -/
theorem eigenvector_eigenvalue_fin_two_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := of ![![0, 1], ![1, 0]]
    ∃ hA : A.IsHermitian,
      ∀ i j : Fin 2,
        ‖⇑(hA.eigenvectorBasis i) j‖ ^ 2 *
            ∏ k ∈ Finset.univ.erase i, (hA.eigenvalues i - hA.eigenvalues k) =
          ∏ k : Fin 1, (hA.eigenvalues i - (hA.submatrix j.succAbove).eigenvalues k) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := of ![![0, 1], ![1, 0]]
  have hA : A.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  exact ⟨hA, fun i j ↦ hA.eigenvectorBasis_eigenvalue_identity_fin i j⟩

end Witnesses

end IsHermitian

/-- Sharpness witness showing that the Hermitian / orthonormal-eigenbasis hypothesis cannot be
dropped: the non-Hermitian `2 × 2` matrix `![![1, 1], ![0, 2]]` has a basis of unit eigenvectors
`(1, 0)` and `(1/√2, 1/√2)` with eigenvalues `1, 2`, yet at `i = 1, j = 0` the
eigenvector-eigenvalue ratio gives `1/2 * (2 - 1) = 1/2 ≠ 0 = 2 - 2`. -/
theorem not_eigenvector_eigenvalue_of_nonHermitian_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := of ![![1, 1], ![0, 2]]
    let v : Fin 2 → Fin 2 → ℝ := ![ ![1, 0], ![1 / Real.sqrt 2, 1 / Real.sqrt 2] ]
    let lam : Fin 2 → ℝ := ![1, 2]
    ¬ A.IsHermitian ∧
      (∀ i, ‖WithLp.toLp 2 (v i)‖ = 1) ∧
      (∀ i, A *ᵥ v i = lam i • v i) ∧
      (v 1 0) ^ 2 * (lam 1 - lam 0) ≠
        (lam 1 - (A.submatrix (Fin.succAbove 0) (Fin.succAbove 0)) 0 0) := by
  intro A v lam
  have hnotH : ¬ A.IsHermitian := by
    intro hH
    have h01 := congrFun (congrFun hH.eq 0) 1
    simp [A] at h01
  have hnorm : ∀ i, ‖WithLp.toLp 2 (v i)‖ = 1 := by
    intro i
    fin_cases i
    · simp [v, EuclideanSpace.norm_eq]
    · simp only [v, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.isValue, Real.norm_eq_abs,
        sq_abs]
      change √((1 / √2) ^ 2 + (1 / √2) ^ 2) = 1
      have hsq : (1 / Real.sqrt 2) ^ 2 + (1 / Real.sqrt 2) ^ 2 = 1 := by
        rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      rw [hsq, Real.sqrt_one]
  have heig : ∀ i, A *ᵥ v i = lam i • v i := by
    intro i
    fin_cases i
    · ext r; fin_cases r <;> simp [A, v, lam, mulVec, dotProduct]
    · ext r; fin_cases r <;> simp [A, v, lam, mulVec, dotProduct]; ring
  have hneq : (v 1 0) ^ 2 * (lam 1 - lam 0) ≠
      (lam 1 - (A.submatrix (Fin.succAbove 0) (Fin.succAbove 0)) 0 0) := by
    simp only [v, lam, A, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.submatrix_apply, Fin.succAbove_zero, Fin.succ_zero_eq_one, Matrix.of_apply]
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  exact ⟨hnotH, hnorm, heig, hneq⟩

end Matrix
