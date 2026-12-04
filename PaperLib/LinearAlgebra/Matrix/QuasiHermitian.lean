/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Matrix.Hessenberg.Defs
public import PaperLib.LinearAlgebra.Matrix.PseudoHermitian
public import PaperLib.LinearAlgebra.Matrix.ShiftMatrix.Basic

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Quasi-Hermitian Matrices, Dyson Similarity, and Krylov Shift Obstructions

Extensions to `PaperLib.LinearAlgebra.Matrix.PseudoHermitian` covering eigenvector orthogonality
under `PaperLib.Matrix.kreinSesqForm`, Dyson similarity factorization `Θ = Ωᴴ * Ω`, Gram
eigenvector metric construction `Ψ * Ψᴴ`, the Dieudonné–Mostafazadeh characterization of
`PaperLib.Matrix.IsQuasiHermitian` via real diagonalizability over `RCLike` scalar fields, and the
reverse-ordered Krylov transition `Matrix.krylovTransition` conjugating nilpotent unreduced
upper-Hessenberg matrices to `TauCeti.superdiagonalShift` to establish Kato Jordan-block
non-observability, proved under standard Lean axioms.

## Main definitions

* `Matrix.krylovTransition`: the reverse-ordered Krylov transition matrix of an `N × N` matrix
  `M`, whose columns from left to right are `M ^ (N - 1) *ᵥ e₀, ..., M *ᵥ e₀, e₀`.

## Main results

* **Krein eigenvector orthogonality, Dyson similarity, and Gram metrics**:
  `Matrix.kreinSesqForm_eq_zero_of_conjTranspose_mul_eq`,
  `Matrix.IsQuasiHermitianWith.kreinSesqForm_eq_zero_of_ne`,
  `Matrix.isWeaklyPseudoHermitianWith_conjTranspose_mul_self_units_iff`,
  `Matrix.isQuasiHermitianWith_conjTranspose_mul_self_units_iff`,
  `Matrix.mul_eq_mul_diagonal_iff_forall_mulVec_col`,
  `Matrix.conjTranspose_mul_mul_conjTranspose_self_eq`,
  `Matrix.isQuasiHermitianWith_mul_conjTranspose_self_of_conjTranspose_mul`,
  `Matrix.isQuasiHermitian_units_conj_iff`.
* **Dyson factorization and Dieudonné–Mostafazadeh theorem**:
  `Matrix.PosDef.exists_units_conjTranspose_mul_self`,
  `Matrix.isQuasiHermitian_iff_exists_units_conj_real_diagonal`,
  `Matrix.IsQuasiHermitian.of_injective_isRoot_charpoly`,
  `Matrix.IsQuasiHermitian.of_injective_charpoly_eq`.
* **Krylov transition, superdiagonal shift similarity, and Kato Jordan obstruction**:
  `Matrix.pow_mulVec_single_zero_eq_zero_of_lt`, `Matrix.pow_mulVec_single_zero_eq_prod`,
  `Matrix.isUpperTriangular_submatrix_id_revPerm_krylovTransition`,
  `Matrix.submatrix_id_revPerm_krylovTransition_diag`,
  `Matrix.isLowerTriangular_submatrix_revPerm_id_krylovTransition`,
  `Matrix.isUnit_krylovTransition`,
  `Matrix.mul_krylovTransition_eq_krylovTransition_mul_superdiagonalShift_iff`,
  `Matrix.units_conj_krylovTransition_eq_superdiagonalShift`,
  `Matrix.charpoly_superdiagonalShift`,
  `Matrix.exists_units_conj_superdiagonalShift_iff_charpoly_eq`,
  `Matrix.not_isQuasiHermitian_superdiagonalShift`,
  `Matrix.not_isQuasiHermitian_of_units_conj_superdiagonalShift`,
  `Matrix.not_isQuasiHermitian_of_isUpperHessenberg_charpoly_eq`.
* **Dimension and positivity sharpness on the superdiagonal shift**:
  `Matrix.isQuasiHermitian_superdiagonalShift_one`, `Matrix.isHermitian_reversal`,
  `Matrix.isPseudoHermitianWith_reversal_superdiagonalShift`, `Matrix.not_posDef_reversal`.

## References

* F. G. Scholtz, H. B. Geyer, and F. J. W. Hahne, *Quasi-Hermitian operators in quantum
  mechanics and the variational principle*, Annals of Physics (1992),
  doi:10.1016/0003-4916(92)90284-s.
* A. Mostafazadeh, *Pseudo-Hermiticity versus PT-symmetry. II. A complete characterization of
  non-Hermitian Hamiltonians with a real spectrum*, J. Math. Phys. (2002),
  doi:10.1063/1.1461427.
* I. Gohberg, P. Lancaster, and L. Rodman, *Indefinite Linear Algebra and Applications*,
  Birkhäuser, Basel (2005), doi:10.1007/b137517.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press (2013),
  doi:10.1017/cbo9781139020411, ISBN 978-0-521-54823-6.
-/

public section

open scoped ComplexOrder Matrix
open Polynomial

namespace Matrix

open PaperLib.Matrix

/-! ### 1. Krein Orthogonality, Dyson Similarity Factorization, and Gram Metric Construction -/

section OrthogonalityAndDyson

/-- For matrices `Θ, H : Matrix n n R` satisfying `Hᴴ * Θ = Θ * H` over a commutative star ring
without zero divisors, eigenvectors `H *ᵥ u = μ₁ • u` and `H *ᵥ v = μ₂ • v` with `star μ₁ ≠ μ₂`
are orthogonal with respect to `kreinSesqForm Θ`. -/
theorem kreinSesqForm_eq_zero_of_conjTranspose_mul_eq {n R : Type*} [Fintype n] [CommRing R]
    [StarRing R] [NoZeroDivisors R] {Θ H : Matrix n n R} (hQH : Hᴴ * Θ = Θ * H) {u v : n → R}
    {μ₁ μ₂ : R} (hu : H *ᵥ u = μ₁ • u) (hv : H *ᵥ v = μ₂ • v) (hμ : star μ₁ ≠ μ₂) :
    kreinSesqForm Θ u v = 0 := by
  have hL : kreinSesqForm Θ (H *ᵥ u) v = star μ₁ * kreinSesqForm Θ u v := by
    simp only [kreinSesqForm_apply, hu, star_smul, smul_dotProduct, smul_eq_mul]
  have hR : kreinSesqForm Θ u (H *ᵥ v) = μ₂ * kreinSesqForm Θ u v := by
    simp only [kreinSesqForm_apply, hv, mulVec_smul, dotProduct_smul, smul_eq_mul]
  have hAdj : kreinSesqForm Θ (H *ᵥ u) v = kreinSesqForm Θ u (H *ᵥ v) := by
    simp only [kreinSesqForm_apply, star_mulVec, dotProduct_mulVec, vecMul_vecMul, hQH,
      mulVec_mulVec]
  have hsub : (star μ₁ - μ₂) * kreinSesqForm Θ u v = 0 := by
    rw [sub_mul, hL.symm.trans (hAdj.trans hR), sub_self]
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hμ)

/-- Under `IsQuasiHermitianWith H Θ` over a partially ordered commutative star ring without zero
divisors, eigenvectors `u` and `v` of `H` corresponding to distinct eigenvalues `μ₁ ≠ μ₂` are
`Θ`-orthogonal (`kreinSesqForm Θ u v = 0`). -/
theorem IsQuasiHermitianWith.kreinSesqForm_eq_zero_of_ne {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [PartialOrder R] [StarRing R] [NoZeroDivisors R] {H Θ : Matrix n n R}
    (hQH : IsQuasiHermitianWith H Θ) {u v : n → R} {μ₁ μ₂ : R} (hu : H *ᵥ u = μ₁ • u)
    (hv : H *ᵥ v = μ₂ • v) (hμ : μ₁ ≠ μ₂) : kreinSesqForm Θ u v = 0 := by
  by_cases hu0 : u = 0
  · subst hu0; simp
  · have hpos : kreinSesqForm Θ u u ≠ 0 := ne_of_gt (hQH.posDef_metric.dotProduct_mulVec_pos hu0)
    have hL : kreinSesqForm Θ (H *ᵥ u) u = star μ₁ * kreinSesqForm Θ u u := by
      simp only [kreinSesqForm_apply, hu, star_smul, smul_dotProduct, smul_eq_mul]
    have hR : kreinSesqForm Θ u (H *ᵥ u) = μ₁ * kreinSesqForm Θ u u := by
      simp only [kreinSesqForm_apply, hu, mulVec_smul, dotProduct_smul, smul_eq_mul]
    have hAdj : kreinSesqForm Θ (H *ᵥ u) u = kreinSesqForm Θ u (H *ᵥ u) := by
      have hself := (isWeaklyPseudoHermitianWith_iff_isSesqSelfAdjoint_kreinSesqForm
        hQH.isUnit).mp hQH.isWeaklyPseudoHermitianWith
      simpa only [toLin'_apply] using hself u u
    have hstar : star μ₁ = μ₁ := mul_right_cancel₀ hpos (hL.symm.trans (hAdj.trans hR))
    exact kreinSesqForm_eq_zero_of_conjTranspose_mul_eq hQH.conjTranspose_mul_eq hu hv
      (hstar.symm ▸ hμ)

/-- **Dyson similarity factorization** (weak pseudo-Hermitian units form): for any invertible unit
`Ω : (Matrix n n R)ˣ` over a commutative star ring `R`, `H` is weakly pseudo-Hermitian with
respect to `Ωᴴ * Ω` if and only if `Ω * H * Ω⁻¹` is Hermitian. -/
theorem isWeaklyPseudoHermitianWith_conjTranspose_mul_self_units_iff {n R : Type*} [Fintype n]
    [DecidableEq n] [CommRing R] [StarRing R] (Ω : (Matrix n n R)ˣ) (H : Matrix n n R) :
    IsWeaklyPseudoHermitianWith H ((Ω : Matrix n n R)ᴴ * (Ω : Matrix n n R)) ↔
      ((Ω : Matrix n n R) * H * (↑Ω⁻¹ : Matrix n n R)).IsHermitian := by
  have hUnit : IsUnit ((Ω : Matrix n n R)ᴴ * (Ω : Matrix n n R)) := by
    have hΩH : IsUnit (Ω : Matrix n n R)ᴴ := by
      simpa only [star_eq_conjTranspose] using Ω.isUnit.star
    exact hΩH.mul Ω.isUnit
  rw [isWeaklyPseudoHermitianWith_iff_conjTranspose_mul_eq, and_iff_right hUnit, IsHermitian]
  have hInvL : (↑Ω⁻¹ : Matrix n n R)ᴴ * (Ω : Matrix n n R)ᴴ = 1 := by
    rw [← conjTranspose_mul, Units.mul_inv, conjTranspose_one]
  have hInvR : (Ω : Matrix n n R)ᴴ * (↑Ω⁻¹ : Matrix n n R)ᴴ = 1 := by
    rw [← conjTranspose_mul, Units.inv_mul, conjTranspose_one]
  constructor <;> intro h
  · calc ((Ω : Matrix n n R) * H * (↑Ω⁻¹ : Matrix n n R))ᴴ
        = (↑Ω⁻¹ : Matrix n n R)ᴴ * Hᴴ * (Ω : Matrix n n R)ᴴ := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = (↑Ω⁻¹ : Matrix n n R)ᴴ * (Hᴴ * ((Ω : Matrix n n R)ᴴ * (Ω : Matrix n n R))) *
            (↑Ω⁻¹ : Matrix n n R) := by
          simp only [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
      _ = ((↑Ω⁻¹ : Matrix n n R)ᴴ * (Ω : Matrix n n R)ᴴ) * (Ω : Matrix n n R) * H *
            (↑Ω⁻¹ : Matrix n n R) := by rw [h]; simp only [Matrix.mul_assoc]
      _ = (Ω : Matrix n n R) * H * (↑Ω⁻¹ : Matrix n n R) := by rw [hInvL, Matrix.one_mul]
  · have h1 : (↑Ω⁻¹ : Matrix n n R)ᴴ * Hᴴ * (Ω : Matrix n n R)ᴴ =
        (Ω : Matrix n n R) * H * (↑Ω⁻¹ : Matrix n n R) := by
      simpa only [conjTranspose_mul, Matrix.mul_assoc] using h
    calc Hᴴ * ((Ω : Matrix n n R)ᴴ * (Ω : Matrix n n R))
        = ((Ω : Matrix n n R)ᴴ * (↑Ω⁻¹ : Matrix n n R)ᴴ) * Hᴴ * (Ω : Matrix n n R)ᴴ *
            (Ω : Matrix n n R) := by rw [hInvR, Matrix.one_mul, Matrix.mul_assoc]
      _ = (Ω : Matrix n n R)ᴴ * ((↑Ω⁻¹ : Matrix n n R)ᴴ * Hᴴ * (Ω : Matrix n n R)ᴴ) *
            (Ω : Matrix n n R) := by simp only [Matrix.mul_assoc]
      _ = ((Ω : Matrix n n R)ᴴ * (Ω : Matrix n n R)) * H := by
          rw [h1]; simp only [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]

/-- **Dyson similarity factorization** (weak pseudo-Hermitian `IsUnit` form): for an invertible
matrix `Ω`, `H` is weakly pseudo-Hermitian with respect to `Ωᴴ * Ω` if and only if
`Ω * H * Ω⁻¹` is Hermitian. -/
theorem IsUnit.isWeaklyPseudoHermitianWith_conjTranspose_mul_self_iff {n R : Type*} [Fintype n]
    [DecidableEq n] [CommRing R] [StarRing R] {Ω : Matrix n n R} (hΩ : IsUnit Ω)
    (H : Matrix n n R) :
    IsWeaklyPseudoHermitianWith H (Ωᴴ * Ω) ↔ (Ω * H * Ω⁻¹).IsHermitian := by
  let U : (Matrix n n R)ˣ := hΩ.unit
  have hUinv : (↑U⁻¹ : Matrix n n R) = Ω⁻¹ := by simp [U]
  simpa [U, hUinv] using isWeaklyPseudoHermitianWith_conjTranspose_mul_self_units_iff U H

/-- **Dyson similarity factorization** (quasi-Hermitian units form): over a proper star-ordered
commutative star ring, `H` is quasi-Hermitian with respect to `Ωᴴ * Ω` if and only if
`Ω * H * Ω⁻¹` is Hermitian. -/
theorem isQuasiHermitianWith_conjTranspose_mul_self_units_iff {n R : Type*} [Fintype n]
    [DecidableEq n] [CommRing R] [PartialOrder R] [StarRing R] [StarOrderedRing R] [IsProperStar R]
    (Ω : (Matrix n n R)ˣ) (H : Matrix n n R) :
    IsQuasiHermitianWith H ((Ω : Matrix n n R)ᴴ * (Ω : Matrix n n R)) ↔
      ((Ω : Matrix n n R) * H * (↑Ω⁻¹ : Matrix n n R)).IsHermitian := by
  have hPos : ((Ω : Matrix n n R)ᴴ * (Ω : Matrix n n R)).PosDef :=
    PosDef.conjTranspose_mul_self (Ω : Matrix n n R) (mulVec_injective_of_isUnit Ω.isUnit)
  rw [isQuasiHermitianWith_iff, and_iff_right hPos]
  exact isWeaklyPseudoHermitianWith_conjTranspose_mul_self_units_iff Ω H

/-- **Dyson similarity factorization** (quasi-Hermitian `IsUnit` form): over a proper star-ordered
commutative star ring, for invertible `Ω`, `H` is quasi-Hermitian with respect to `Ωᴴ * Ω` if and
only if `Ω * H * Ω⁻¹` is Hermitian. -/
theorem IsUnit.isQuasiHermitianWith_conjTranspose_mul_self_iff {n R : Type*} [Fintype n]
    [DecidableEq n] [CommRing R] [PartialOrder R] [StarRing R] [StarOrderedRing R] [IsProperStar R]
    {Ω : Matrix n n R} (hΩ : IsUnit Ω) (H : Matrix n n R) :
    IsQuasiHermitianWith H (Ωᴴ * Ω) ↔ (Ω * H * Ω⁻¹).IsHermitian := by
  let U : (Matrix n n R)ˣ := hΩ.unit
  have hUinv : (↑U⁻¹ : Matrix n n R) = Ω⁻¹ := by simp [U]
  simpa [U, hUinv] using isQuasiHermitianWith_conjTranspose_mul_self_units_iff U H

/-- Matrix-diagonal right multiplication `A * Ψ = Ψ * diagonal d` holds if and only if each
column `j` of `Ψ` is a `d j`-eigenvector of `A`. -/
theorem mul_eq_mul_diagonal_iff_forall_mulVec_col {n R : Type*} [Fintype n] [DecidableEq n]
    [CommSemiring R] (A Ψ : Matrix n n R) (d : n → R) :
    A * Ψ = Ψ * diagonal d ↔ ∀ j : n, A *ᵥ (fun i ↦ Ψ i j) = d j • (fun i ↦ Ψ i j) := by
  constructor
  · intro h j; ext i
    have hij := congrFun (congrFun h i) j
    rw [mul_diagonal] at hij
    simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
      mul_comm (Ψ i j) (d j)] using hij
  · intro h; ext i j
    rw [mul_diagonal]
    simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
      mul_comm (d j) (Ψ i j)] using congrFun (h j) i

/-- **Gram eigenvector metric intertwining**: if `Hᴴ * Ψ = Ψ * diagonal d` for self-conjugate
diagonal entries `∀ i, star (d i) = d i`, then `Hᴴ * (Ψ * Ψᴴ) = (Ψ * Ψᴴ) * H`. -/
theorem conjTranspose_mul_mul_conjTranspose_self_eq {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [StarRing R] {H Ψ : Matrix n n R} {d : n → R} (hd : ∀ i, star (d i) = d i)
    (hEig : Hᴴ * Ψ = Ψ * diagonal d) : Hᴴ * (Ψ * Ψᴴ) = (Ψ * Ψᴴ) * H := by
  let D : Matrix n n R := diagonal d
  have hD : Dᴴ = D := by
    ext i j
    by_cases h : i = j
    · subst h; simp [D, hd i]
    · simp [D, diagonal_apply_ne _ h, diagonal_apply_ne _ (Ne.symm h)]
  have hAdj : Ψᴴ * H = D * Ψᴴ := by
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, D, hD] using
      congrArg Matrix.conjTranspose hEig
  rw [← Matrix.mul_assoc, hEig, Matrix.mul_assoc, hAdj.symm, Matrix.mul_assoc]

/-- **Gram eigenvector metric construction** (matrix form): over `[RCLike 𝕜]`, if `Ψ` is
invertible and `Hᴴ * Ψ = Ψ * diagonal (fun i ↦ (E i : 𝕜))` for `E : n → ℝ`, then `H` is
quasi-Hermitian with respect to `Ψ * Ψᴴ`. -/
theorem isQuasiHermitianWith_mul_conjTranspose_self_of_conjTranspose_mul {n 𝕜 : Type*} [Fintype n]
    [DecidableEq n] [RCLike 𝕜] {H Ψ : Matrix n n 𝕜} (hΨ : IsUnit Ψ) {E : n → ℝ}
    (hEig : Hᴴ * Ψ = Ψ * diagonal (fun i ↦ (E i : 𝕜))) :
    IsQuasiHermitianWith H (Ψ * Ψᴴ) := by
  rw [isQuasiHermitianWith_iff_posDef_and_conjTranspose_mul_eq]
  refine ⟨PosDef.mul_conjTranspose_self Ψ (vecMul_injective_of_isUnit hΨ), ?_⟩
  exact conjTranspose_mul_mul_conjTranspose_self_eq (fun i ↦ by simp) hEig

/-- **Gram eigenvector metric construction** (columnwise form): over `[RCLike 𝕜]`, if `Ψ` is
invertible and each column `j` satisfies `Hᴴ *ᵥ (fun i ↦ Ψ i j) = (E j : 𝕜) • (fun i ↦ Ψ i j)`
for `E : n → ℝ`, then `H` is quasi-Hermitian with respect to `Ψ * Ψᴴ`. -/
theorem isQuasiHermitianWith_of_forall_conjTranspose_mulVec {n 𝕜 : Type*} [Fintype n]
    [DecidableEq n] [RCLike 𝕜] {H Ψ : Matrix n n 𝕜} (hΨ : IsUnit Ψ) {E : n → ℝ}
    (hEig : ∀ j : n, Hᴴ *ᵥ (fun i ↦ Ψ i j) = (E j : 𝕜) • (fun i ↦ Ψ i j)) :
    IsQuasiHermitianWith H (Ψ * Ψᴴ) :=
  isQuasiHermitianWith_mul_conjTranspose_self_of_conjTranspose_mul hΨ
    ((mul_eq_mul_diagonal_iff_forall_mulVec_col Hᴴ Ψ (fun i ↦ (E i : 𝕜))).mpr hEig)

/-- Existence of a positive-definite quasi-Hermitian metric is invariant under similarity
conjugation `H ↦ P⁻¹ * H * P`. -/
theorem isQuasiHermitian_units_conj_iff {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    [PartialOrder R] [StarRing R] (P : (Matrix n n R)ˣ) (H : Matrix n n R) :
    IsQuasiHermitian ((↑P⁻¹ : Matrix n n R) * H * (P : Matrix n n R)) ↔ IsQuasiHermitian H := by
  constructor
  · intro h
    have hconj := h.conj_mul_inv P.isUnit
    have hPinv : (↑P⁻¹ : Matrix n n R) = (P : Matrix n n R)⁻¹ :=
      Matrix.coe_units_inv P
    have hEq : (P : Matrix n n R) * ((↑P⁻¹ : Matrix n n R) * H * (P : Matrix n n R)) *
        (P : Matrix n n R)⁻¹ = H := by
      rw [← hPinv, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul,
        Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
    rwa [hEq] at hconj
  · intro h
    have hconj := h.conj_mul_inv P⁻¹.isUnit
    have hPinv : (↑P⁻¹ : Matrix n n R)⁻¹ = (P : Matrix n n R) := by
      have h1 : (↑(P⁻¹)⁻¹ : Matrix n n R) = ((↑P⁻¹ : Matrix n n R))⁻¹ :=
        Matrix.coe_units_inv P⁻¹
      simpa only [inv_inv] using h1.symm
    rwa [hPinv] at hconj

end OrthogonalityAndDyson

/-! ### 2. Dyson Factorization and the Dieudonné–Mostafazadeh Theorem -/

section DieudonneMostafazadeh

/-- Every positive-definite matrix `Θ` over an `RCLike` field factors as `Ωᴴ * Ω` for an
invertible matrix unit `Ω : (Matrix n n 𝕜)ˣ`. -/
theorem PosDef.exists_units_conjTranspose_mul_self {n 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [RCLike 𝕜] {Θ : Matrix n n 𝕜} (hΘ : Θ.PosDef) :
    ∃ Ω : (Matrix n n 𝕜)ˣ, (Ω : Matrix n n 𝕜)ᴴ * (Ω : Matrix n n 𝕜) = Θ := by
  let hH : Θ.IsHermitian := hΘ.isHermitian
  let d : n → ℝ := hH.eigenvalues
  have hd_pos : ∀ i : n, 0 < d i := hΘ.eigenvalues_pos
  have hs_ne : ∀ i : n, (RCLike.ofReal (Real.sqrt (d i)) : 𝕜) ≠ 0 := fun i ↦ by
    simp [ne_of_gt (Real.sqrt_pos.mpr (hd_pos i))]
  let S : (Matrix n n 𝕜)ˣ :=
    { val := diagonal fun i ↦ (RCLike.ofReal (Real.sqrt (d i)) : 𝕜)
      inv := diagonal fun i ↦ (RCLike.ofReal (Real.sqrt (d i)) : 𝕜)⁻¹
      val_inv := by
        rw [diagonal_mul_diagonal]; ext i j
        by_cases h : i = j
        · subst h; simp [mul_inv_cancel₀ (hs_ne i)]
        · simp [diagonal_apply_ne _ h, Matrix.one_apply_ne h]
      inv_val := by
        rw [diagonal_mul_diagonal]; ext i j
        by_cases h : i = j
        · subst h; simp [inv_mul_cancel₀ (hs_ne i)]
        · simp [diagonal_apply_ne _ h, Matrix.one_apply_ne h] }
  let Uu : (Matrix n n 𝕜)ˣ := Unitary.toUnits hH.eigenvectorUnitary
  refine ⟨S * Uu⁻¹, ?_⟩
  have hS_herm : (S : Matrix n n 𝕜)ᴴ = (S : Matrix n n 𝕜) := by
    ext i j
    by_cases h : i = j
    · subst h; simp [S]
    · simp [S, diagonal_apply_ne _ h, diagonal_apply_ne _ (Ne.symm h)]
  have hS_sq : (S : Matrix n n 𝕜) * (S : Matrix n n 𝕜) = diagonal (RCLike.ofReal ∘ d) := by
    change diagonal (fun i ↦ (RCLike.ofReal (Real.sqrt (d i)) : 𝕜)) *
        diagonal (fun i ↦ (RCLike.ofReal (Real.sqrt (d i)) : 𝕜)) = diagonal (RCLike.ofReal ∘ d)
    rw [diagonal_mul_diagonal]; congr 1; ext i
    rw [Function.comp_apply, ← map_mul, Real.mul_self_sqrt (hd_pos i).le]
  have hUu_inv : (↑Uu⁻¹ : Matrix n n 𝕜) = (hH.eigenvectorUnitary : Matrix n n 𝕜)ᴴ := rfl
  calc ((S * Uu⁻¹ : (Matrix n n 𝕜)ˣ) : Matrix n n 𝕜)ᴴ *
        ((S * Uu⁻¹ : (Matrix n n 𝕜)ˣ) : Matrix n n 𝕜)
      = (hH.eigenvectorUnitary : Matrix n n 𝕜) * ((S : Matrix n n 𝕜) * (S : Matrix n n 𝕜)) *
          (hH.eigenvectorUnitary : Matrix n n 𝕜)ᴴ := by
        simp only [Units.val_mul, hUu_inv, conjTranspose_mul, conjTranspose_conjTranspose,
          hS_herm, Matrix.mul_assoc]
    _ = (hH.eigenvectorUnitary : Matrix n n 𝕜) * diagonal (RCLike.ofReal ∘ d) *
          (hH.eigenvectorUnitary : Matrix n n 𝕜)ᴴ := by rw [hS_sq]
    _ = Θ := by
        simpa [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, d] using
          hH.spectral_theorem.symm

/-- **Dieudonné–Mostafazadeh characterization theorem**: over any `[RCLike 𝕜]` field (`ℝ` or `ℂ`),
a square matrix `H : Matrix n n 𝕜` is quasi-Hermitian (`IsQuasiHermitian H`) if and only if `H` is
diagonalizable over `𝕜` with real eigenvalues (`Q⁻¹ * H * Q = diagonal (fun i ↦ (E i : 𝕜))`). -/
theorem isQuasiHermitian_iff_exists_units_conj_real_diagonal {n 𝕜 : Type*} [Fintype n]
    [DecidableEq n] [RCLike 𝕜] (H : Matrix n n 𝕜) :
    IsQuasiHermitian H ↔
      ∃ (Q : (Matrix n n 𝕜)ˣ) (E : n → ℝ),
        (↑Q⁻¹ : Matrix n n 𝕜) * H * (Q : Matrix n n 𝕜) = diagonal (fun i ↦ (E i : 𝕜)) := by
  constructor
  · rintro ⟨Θ, hQH⟩
    obtain ⟨Ω, hΩ⟩ := hQH.posDef_metric.exists_units_conjTranspose_mul_self
    have hQH' : IsQuasiHermitianWith H ((Ω : Matrix n n 𝕜)ᴴ * (Ω : Matrix n n 𝕜)) := by
      rwa [hΩ]
    have hK : ((Ω : Matrix n n 𝕜) * H * (↑Ω⁻¹ : Matrix n n 𝕜)).IsHermitian :=
      (isQuasiHermitianWith_conjTranspose_mul_self_units_iff Ω H).mp hQH'
    let V : (Matrix n n 𝕜)ˣ := Unitary.toUnits hK.eigenvectorUnitary
    have hVinv : (↑V⁻¹ : Matrix n n 𝕜) = star (hK.eigenvectorUnitary : Matrix n n 𝕜) := rfl
    have hDiag : (↑V⁻¹ : Matrix n n 𝕜) * ((Ω : Matrix n n 𝕜) * H * (↑Ω⁻¹ : Matrix n n 𝕜)) *
        (V : Matrix n n 𝕜) = diagonal (fun i ↦ (hK.eigenvalues i : 𝕜)) := by
      simpa [V, hVinv, Unitary.conjStarAlgAut_star_apply, Function.comp_def] using
        hK.conjStarAlgAut_star_eigenvectorUnitary
    refine ⟨Ω⁻¹ * V, hK.eigenvalues, ?_⟩
    have hQinv : (↑(Ω⁻¹ * V)⁻¹ : Matrix n n 𝕜) = (↑V⁻¹ : Matrix n n 𝕜) * (Ω : Matrix n n 𝕜) := by
      simpa only [Units.val_mul, inv_inv] using congrArg Units.val (_root_.mul_inv_rev Ω⁻¹ V)
    rw [hQinv, Units.val_mul]
    simpa only [Matrix.mul_assoc] using hDiag
  · rintro ⟨Q, E, hQE⟩
    let Ω : (Matrix n n 𝕜)ˣ := Q⁻¹
    have hΩH : (Ω : Matrix n n 𝕜) * H * (↑Ω⁻¹ : Matrix n n 𝕜) =
        diagonal (fun i ↦ (E i : 𝕜)) := by simpa [Ω] using hQE
    have hDiagHerm : (diagonal (fun i ↦ (E i : 𝕜))).IsHermitian := by
      refine IsHermitian.ext fun i j ↦ ?_
      by_cases h : i = j
      · subst h; simp
      · simp [diagonal_apply_ne _ h, diagonal_apply_ne _ (Ne.symm h)]
    have hHerm : ((Ω : Matrix n n 𝕜) * H * (↑Ω⁻¹ : Matrix n n 𝕜)).IsHermitian := by rwa [hΩH]
    exact ⟨(Ω : Matrix n n 𝕜)ᴴ * (Ω : Matrix n n 𝕜),
      (isQuasiHermitianWith_conjTranspose_mul_self_units_iff Ω H).mpr hHerm⟩

/-- **Distinct real characteristic roots criterion**: over `[RCLike 𝕜]`, if `H : Matrix n n 𝕜`
admits an injective real family `E : n → ℝ` such that every `(E i : 𝕜)` is a root of
`H.charpoly`, then `H` is quasi-Hermitian (`IsQuasiHermitian H`). -/
theorem IsQuasiHermitian.of_injective_isRoot_charpoly {n 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [RCLike 𝕜] {H : Matrix n n 𝕜} {E : n → ℝ} (hE : Function.Injective E)
    (hRoot : ∀ i : n, H.charpoly.IsRoot (E i : 𝕜)) : IsQuasiHermitian H := by
  let f : Module.End 𝕜 (n → 𝕜) := H.toLin'
  have hex : ∀ i : n, ∃ v : n → 𝕜, f.HasEigenvector (E i : 𝕜) v := fun i ↦ by
    have hspec : (E i : 𝕜) ∈ spectrum 𝕜 f := by
      change (E i : 𝕜) ∈ spectrum 𝕜 H.toLin'
      rw [spectrum_toLin', mem_spectrum_iff_isRoot_charpoly]
      exact hRoot i
    exact (Module.End.hasUnifEigenvalue_iff_mem_spectrum.mpr hspec).exists_hasUnifEigenvector
  choose v hv using hex
  have hli : LinearIndependent 𝕜 v :=
    Module.End.eigenvectors_linearIndependent' f (fun i ↦ (E i : 𝕜))
      (RCLike.ofReal_injective.comp hE) v hv
  let Qmat : Matrix n n 𝕜 := Matrix.of fun k j ↦ v j k
  have hQ_inj : Function.Injective Qmat.mulVec := by
    intro x y hxy
    have h0 : Qmat *ᵥ (x - y) = 0 := by rw [mulVec_sub, hxy, sub_self]
    have hcomb : ∑ j : n, (x - y) j • v j = 0 := by
      ext k
      simpa only [Qmat, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, mul_comm (v _ k), Pi.zero_apply] using congrFun h0 k
    ext j
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli (x - y) hcomb j)
  let Q : (Matrix n n 𝕜)ˣ := (mulVec_injective_iff_isUnit.mp hQ_inj).unit
  have hHQ : H * (Q : Matrix n n 𝕜) = (Q : Matrix n n 𝕜) * diagonal (fun i ↦ (E i : 𝕜)) := by
    rw [mul_eq_mul_diagonal_iff_forall_mulVec_col]
    intro j
    simpa [Q, Qmat, f] using (hv j).apply_eq_smul
  refine (isQuasiHermitian_iff_exists_units_conj_real_diagonal H).mpr ⟨Q, E, ?_⟩
  rw [Matrix.mul_assoc, hHQ, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

/-- **Distinct real linear factorization criterion**: over `[RCLike 𝕜]`, if `H : Matrix n n 𝕜`
satisfies `H.charpoly = ∏ i, (X - C (E i : 𝕜))` for an injective family `E : n → ℝ`, then `H` is
quasi-Hermitian (`IsQuasiHermitian H`). -/
theorem IsQuasiHermitian.of_injective_charpoly_eq {n 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [RCLike 𝕜] {H : Matrix n n 𝕜} {E : n → ℝ} (hE : Function.Injective E)
    (hchar : H.charpoly = ∏ i : n, (X - C (E i : 𝕜))) : IsQuasiHermitian H := by
  refine IsQuasiHermitian.of_injective_isRoot_charpoly hE fun i ↦ ?_
  rw [Polynomial.IsRoot.def, hchar, Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

end DieudonneMostafazadeh

/-! ### 3. Unreduced Upper-Hessenberg Krylov Transition and Kato Jordan Obstruction -/

section KrylovTransition

/-- The reverse-ordered Krylov transition matrix of `M : Matrix (Fin N) (Fin N) R`, whose `(i, j)`
entry is `((M ^ (N - 1 - j.val)) *ᵥ e₀) i`. -/
@[expose]
def krylovTransition {N : ℕ} {R : Type*} [Semiring R]
    (M : Matrix (Fin N) (Fin N) R) : Matrix (Fin N) (Fin N) R :=
  Matrix.of fun i j ↦
    ((M ^ (N - 1 - j.val)) *ᵥ Pi.single ⟨0, Nat.zero_lt_of_lt j.isLt⟩ 1) i

/-- Definitional equation for `Matrix.krylovTransition`. -/
theorem krylovTransition_def {N : ℕ} {R : Type*} [Semiring R] (M : Matrix (Fin N) (Fin N) R) :
    krylovTransition M = Matrix.of fun i j ↦
      ((M ^ (N - 1 - j.val)) *ᵥ Pi.single ⟨0, Nat.zero_lt_of_lt j.isLt⟩ 1) i := rfl

@[simp, grind =]
theorem krylovTransition_apply {N : ℕ} {R : Type*} [Semiring R]
    (M : Matrix (Fin N) (Fin N) R) (i j : Fin N) :
    krylovTransition M i j =
      ((M ^ (N - 1 - j.val)) *ᵥ Pi.single ⟨0, Nat.zero_lt_of_lt j.isLt⟩ 1) i := rfl

/-- Entry formula for `krylovTransition M` using a uniform proof `hN : 0 < N`. -/
theorem krylovTransition_apply_of_pos {N : ℕ} {R : Type*} [Semiring R] (hN : 0 < N)
    (M : Matrix (Fin N) (Fin N) R) (i j : Fin N) :
    krylovTransition M i j = ((M ^ (N - 1 - j.val)) *ᵥ Pi.single ⟨0, hN⟩ 1) i := rfl

/-- For an upper-Hessenberg matrix `M : Matrix (Fin N) (Fin N) R`, the `m`-th Krylov vector
`(M ^ m) *ᵥ e₀` vanishes strictly below index `m` (`m < i.val`). -/
theorem pow_mulVec_single_zero_eq_zero_of_lt {N : ℕ} {R : Type*} [Semiring R] (hN : 0 < N)
    {M : Matrix (Fin N) (Fin N) R} (hHess : M.IsUpperHessenberg) :
    ∀ (m : ℕ) (i : Fin N), m < i.val → ((M ^ m) *ᵥ Pi.single ⟨0, hN⟩ 1) i = 0 := by
  intro m
  induction m with
  | zero =>
    intro i hi
    have hne : i ≠ ⟨0, hN⟩ := fun h ↦ by subst h; simp at hi
    rw [pow_zero, one_mulVec, Pi.single_eq_of_ne hne]
  | succ m ih =>
    intro i hi
    rw [pow_succ', ← mulVec_mulVec, Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hmk : m < k.val
    · rw [ih k hmk, mul_zero]
    · rw [isUpperHessenberg_fin_iff.mp hHess i k (by omega), zero_mul]

/-- For an upper-Hessenberg matrix `M` over a commutative semiring, the `m`-th entry (`i.val = m`)
of `(M ^ m) *ᵥ e₀` equals the subdiagonal product `∏ r : Fin m, M (r + 1) r`. -/
theorem pow_mulVec_single_zero_eq_prod {N : ℕ} {R : Type*} [CommSemiring R] (hN : 0 < N)
    {M : Matrix (Fin N) (Fin N) R} (hHess : M.IsUpperHessenberg) :
    ∀ (m : ℕ) (i : Fin N) (hi : i.val = m),
      ((M ^ m) *ᵥ Pi.single ⟨0, hN⟩ 1) i =
        ∏ r : Fin m, M ⟨r.val + 1, by omega⟩ ⟨r.val, by omega⟩ := by
  intro m
  induction m with
  | zero =>
    intro i hi
    have hi0 : i = ⟨0, hN⟩ := Fin.ext hi
    subst hi0; simp
  | succ m ih =>
    intro i hi
    let i' : Fin N := ⟨m, by omega⟩
    rw [pow_succ', ← mulVec_mulVec, Matrix.mulVec, dotProduct, Finset.sum_eq_single i']
    · have hMii : M i i' = M ⟨m + 1, by omega⟩ i' :=
        congrArg (fun x ↦ M x i') (Fin.ext hi)
      rw [hMii, ih i' rfl, Fin.prod_univ_castSucc, mul_comm]
      rfl
    · intro k _ hk
      by_cases hmk : m < k.val
      · rw [pow_mulVec_single_zero_eq_zero_of_lt hN hHess m k hmk, mul_zero]
      · have hk_ne : k.val ≠ m := fun heq ↦ hk (Fin.ext heq)
        rw [isUpperHessenberg_fin_iff.mp hHess i k (by omega), zero_mul]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ i'))

private lemma sub_sub_revPerm_val {N : ℕ} (k : Fin N) :
    N - 1 - (Fin.revPerm k).val = k.val := by
  change N - 1 - (Fin.rev k).val = k.val
  rw [Fin.val_rev]
  have := k.isLt
  omega

/-- Reindexing the columns of `krylovTransition M` by `Fin.revPerm` produces an upper-triangular
matrix whenever `M` is upper-Hessenberg. -/
theorem isUpperTriangular_submatrix_id_revPerm_krylovTransition {N : ℕ} {R : Type*} [Semiring R]
    {M : Matrix (Fin N) (Fin N) R} (hHess : M.IsUpperHessenberg) :
    ((krylovTransition M).submatrix id Fin.revPerm).IsUpperTriangular := by
  intro i j hij
  have hN : 0 < N := Nat.zero_lt_of_lt i.isLt
  change krylovTransition M i (Fin.revPerm j) = 0
  rw [krylovTransition_apply_of_pos hN, sub_sub_revPerm_val]
  exact pow_mulVec_single_zero_eq_zero_of_lt hN hHess j.val i hij

/-- Diagonal entries of `(krylovTransition M).submatrix id Fin.revPerm` equal the leading
subdiagonal products of `M`. -/
theorem submatrix_id_revPerm_krylovTransition_diag {N : ℕ} {R : Type*} [CommSemiring R]
    {M : Matrix (Fin N) (Fin N) R} (hHess : M.IsUpperHessenberg) (k : Fin N) :
    ((krylovTransition M).submatrix id Fin.revPerm) k k =
      ∏ r : Fin k.val, M ⟨r.val + 1, by omega⟩ ⟨r.val, by omega⟩ := by
  have hN : 0 < N := Nat.zero_lt_of_lt k.isLt
  change krylovTransition M k (Fin.revPerm k) = _
  rw [krylovTransition_apply_of_pos hN, sub_sub_revPerm_val]
  exact pow_mulVec_single_zero_eq_prod hN hHess k.val k rfl

/-- Reindexing the rows of `krylovTransition M` by `Fin.revPerm` produces a lower-triangular
matrix whenever `M` is upper-Hessenberg. -/
theorem isLowerTriangular_submatrix_revPerm_id_krylovTransition {N : ℕ} {R : Type*} [Semiring R]
    {M : Matrix (Fin N) (Fin N) R} (hHess : M.IsUpperHessenberg) :
    ((krylovTransition M).submatrix Fin.revPerm id).IsLowerTriangular := by
  intro i j hij
  have hN : 0 < N := Nat.zero_lt_of_lt i.isLt
  have hlt : N - 1 - j.val < (Fin.revPerm i).val := by
    change N - 1 - j.val < (Fin.rev i).val
    rw [Fin.val_rev]; have := i.isLt; have := j.isLt; have : i.val < j.val := hij; omega
  change krylovTransition M (Fin.revPerm i) j = 0
  rw [krylovTransition_apply_of_pos hN]
  exact pow_mulVec_single_zero_eq_zero_of_lt hN hHess (N - 1 - j.val) (Fin.revPerm i) hlt

/-- **Unconditional invertibility of the Krylov transition matrix**: if `M` is upper-Hessenberg
over a commutative ring `R` and every subdiagonal entry `M i j` (`j.val + 1 = i.val`) is a unit in
`R`, then `krylovTransition M` is a unit in `Matrix (Fin N) (Fin N) R`. -/
theorem isUnit_krylovTransition {N : ℕ} {R : Type*} [CommRing R]
    {M : Matrix (Fin N) (Fin N) R} (hHess : M.IsUpperHessenberg)
    (hSub : ∀ i j : Fin N, j.val + 1 = i.val → IsUnit (M i j)) :
    IsUnit (krylovTransition M) := by
  let U : Matrix (Fin N) (Fin N) R := (krylovTransition M).submatrix id Fin.revPerm
  have hU_tri : U.IsUpperTriangular :=
    isUpperTriangular_submatrix_id_revPerm_krylovTransition hHess
  have hU_det : IsUnit U.det := by
    rw [det_of_isUpperTriangular hU_tri]
    refine Finset.prod_induction _ IsUnit (fun _ _ ha hb ↦ ha.mul hb) isUnit_one fun k _ ↦ ?_
    change IsUnit (((krylovTransition M).submatrix id Fin.revPerm) k k)
    rw [submatrix_id_revPerm_krylovTransition_diag hHess k]
    exact Finset.prod_induction _ IsUnit (fun _ _ ha hb ↦ ha.mul hb) isUnit_one fun r _ ↦
      hSub ⟨r.val + 1, by omega⟩ ⟨r.val, by omega⟩ rfl
  have hdet_eq : U.det = ((1 : Matrix (Fin N) (Fin N) R).submatrix Fin.revPerm id).det *
      ((krylovTransition M).submatrix Fin.revPerm Fin.revPerm).det := by
    rw [← det_mul]
    congr 1
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.revPerm i)]
    · have h1 : (1 : Matrix (Fin N) (Fin N) R) (Fin.revPerm i) (Fin.revPerm i) = 1 :=
        Matrix.one_apply_eq (Fin.revPerm i)
      change U i j = (1 : Matrix (Fin N) (Fin N) R) (Fin.revPerm i) (Fin.revPerm i) *
          krylovTransition M (Fin.revPerm (Fin.revPerm i)) (Fin.revPerm j)
      rw [h1, one_mul]; simp [U]
    · intro b _ hb
      have hne : Fin.revPerm i ≠ b := hb.symm
      change (1 : Matrix (Fin N) (Fin N) R) (Fin.revPerm i) b *
          krylovTransition M (Fin.revPerm b) (Fin.revPerm j) = 0
      rw [Matrix.one_apply_ne hne, zero_mul]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  rw [det_submatrix_equiv_self Fin.revPerm (krylovTransition M)] at hdet_eq
  rw [isUnit_iff_isUnit_det]
  exact isUnit_of_mul_isUnit_right (hdet_eq ▸ hU_det)

/-- **Krylov shift intertwining identity**: for `0 < N` and any `M : Matrix (Fin N) (Fin N) R` over
any semiring `R`, `M * krylovTransition M = krylovTransition M * TauCeti.superdiagonalShift N`
holds if and only if `(M ^ N) *ᵥ e₀ = 0`. -/
theorem mul_krylovTransition_eq_krylovTransition_mul_superdiagonalShift_iff
    {N : ℕ} {R : Type*} [Semiring R] (hN : 0 < N) (M : Matrix (Fin N) (Fin N) R) :
    M * krylovTransition M =
        krylovTransition M * (TauCeti.superdiagonalShift N : Matrix (Fin N) (Fin N) R) ↔
      (M ^ N) *ᵥ Pi.single ⟨0, hN⟩ 1 = 0 := by
  let S : Matrix (Fin N) (Fin N) R := TauCeti.superdiagonalShift N
  have hMK : ∀ i j : Fin N,
      (M * krylovTransition M) i j = ((M ^ (N - j.val)) *ᵥ Pi.single ⟨0, hN⟩ 1) i := fun i j ↦ by
    have hexp : (N - 1 - j.val) + 1 = N - j.val := by have := j.isLt; omega
    change (M *ᵥ fun k ↦ krylovTransition M k j) i = _
    have hcol : (fun k ↦ krylovTransition M k j) =
        (M ^ (N - 1 - j.val)) *ᵥ Pi.single ⟨0, hN⟩ 1 := rfl
    rw [hcol, mulVec_mulVec, ← pow_succ', hexp]
  have hKS_zero : ∀ i : Fin N, (krylovTransition M * S) i ⟨0, hN⟩ = 0 := fun i ↦ by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    change _ * TauCeti.superdiagonalShift N k ⟨0, hN⟩ = 0
    rw [TauCeti.superdiagonalShift_apply]; simp
  have hKS_pos : ∀ (i j : Fin N), 0 < j.val →
      (krylovTransition M * S) i j =
        ((M ^ (N - j.val)) *ᵥ Pi.single ⟨0, hN⟩ 1) i := fun i j hj ↦ by
    let k₀ : Fin N := ⟨j.val - 1, by omega⟩
    rw [Matrix.mul_apply, Finset.sum_eq_single k₀]
    · have hk₀ : (j : ℕ) = (k₀ : ℕ) + 1 := by dsimp only [k₀]; omega
      have hexp : N - 1 - k₀.val = N - j.val := by dsimp only [k₀]; omega
      change krylovTransition M i k₀ * TauCeti.superdiagonalShift N k₀ j = _
      rw [TauCeti.superdiagonalShift_apply]
      simp only [hk₀, ↓reduceIte, mul_one, krylovTransition_apply_of_pos hN, hexp]
    · intro k _ hk
      have hne : (j : ℕ) ≠ (k : ℕ) + 1 := fun heq ↦ hk (Fin.ext (by dsimp only [k₀]; omega))
      change _ * TauCeti.superdiagonalShift N k j = 0
      rw [TauCeti.superdiagonalShift_apply]
      split_ifs with hc
      · exact False.elim (hne hc)
      · exact mul_zero _
    · intro hmem; exact False.elim (hmem (Finset.mem_univ k₀))
  constructor
  · intro h; ext i
    have hi := congrFun (congrFun h i) ⟨0, hN⟩
    rw [hMK i ⟨0, hN⟩, hKS_zero i] at hi
    simpa using hi
  · intro h0; ext i j
    by_cases hj : j.val = 0
    · have hj0 : j = ⟨0, hN⟩ := Fin.ext hj
      subst hj0; rw [hMK i ⟨0, hN⟩, hKS_zero i]; simpa using congrFun h0 i
    · rw [hMK i j, hKS_pos i j (Nat.pos_of_ne_zero hj)]

/-- **Cayley–Hamilton Krylov similarity to `TauCeti.superdiagonalShift`**: if `M` is
upper-Hessenberg over a commutative ring `R` with unit subdiagonal entries and
`M.charpoly = X ^ N`, then conjugating `M` by `(isUnit_krylovTransition hHess hSub).unit` yields
`TauCeti.superdiagonalShift N`. -/
theorem units_conj_krylovTransition_eq_superdiagonalShift {N : ℕ} {R : Type*} [CommRing R]
    {M : Matrix (Fin N) (Fin N) R} (hHess : M.IsUpperHessenberg)
    (hSub : ∀ i j : Fin N, j.val + 1 = i.val → IsUnit (M i j))
    (hchar : M.charpoly = X ^ N) :
    let Q : (Matrix (Fin N) (Fin N) R)ˣ := (isUnit_krylovTransition hHess hSub).unit
    (↑Q⁻¹ : Matrix (Fin N) (Fin N) R) * M * (Q : Matrix (Fin N) (Fin N) R) =
      TauCeti.superdiagonalShift N := by
  intro Q
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · ext i; exact Fin.elim0 i
  · have hMN : M ^ N = 0 := by
      have hCH := Matrix.aeval_self_charpoly M
      rwa [hchar, map_pow, aeval_X] at hCH
    have hInter : M * (Q : Matrix (Fin N) (Fin N) R) =
        (Q : Matrix (Fin N) (Fin N) R) * TauCeti.superdiagonalShift N :=
      (mul_krylovTransition_eq_krylovTransition_mul_superdiagonalShift_iff hN M).mpr
        (by rw [hMN, zero_mulVec])
    rw [Matrix.mul_assoc, hInter, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

/-- The characteristic polynomial of `TauCeti.superdiagonalShift N` over any commutative ring is
`X ^ N`. -/
theorem charpoly_superdiagonalShift {R : Type*} [CommRing R] (N : ℕ) :
    (TauCeti.superdiagonalShift N : Matrix (Fin N) (Fin N) R).charpoly = X ^ N := by
  have hTri : (TauCeti.superdiagonalShift N : Matrix (Fin N) (Fin N) R).IsUpperTriangular := by
    intro i j hij
    rw [TauCeti.superdiagonalShift_apply]
    split_ifs with hc
    · have : (j : ℕ) < (i : ℕ) := hij; omega
    · rfl
  rw [charpoly_of_isUpperTriangular _ hTri]
  have hdiag : ∀ i : Fin N,
      (TauCeti.superdiagonalShift N : Matrix (Fin N) (Fin N) R) i i = 0 := fun i ↦ by
    rw [TauCeti.superdiagonalShift_apply]
    split_ifs <;> first | rfl | omega
  simp [hdiag]

/-- Over any field `K`, an upper-Hessenberg matrix `M : Matrix (Fin N) (Fin N) K` with nonvanishing
subdiagonal is similar to `TauCeti.superdiagonalShift N` if and only if `M.charpoly = X ^ N`. -/
theorem exists_units_conj_superdiagonalShift_iff_charpoly_eq {N : ℕ} {K : Type*} [Field K]
    {M : Matrix (Fin N) (Fin N) K} (hHess : M.IsUpperHessenberg)
    (hSub : ∀ i j : Fin N, j.val + 1 = i.val → M i j ≠ 0) :
    (∃ Q : (Matrix (Fin N) (Fin N) K)ˣ,
        (↑Q⁻¹ : Matrix (Fin N) (Fin N) K) * M * (Q : Matrix (Fin N) (Fin N) K) =
          TauCeti.superdiagonalShift N) ↔
      M.charpoly = X ^ N := by
  constructor
  · rintro ⟨Q, hQ⟩
    have hQ' : (Q : Matrix (Fin N) (Fin N) K)⁻¹ * M * (Q : Matrix (Fin N) (Fin N) K) =
        TauCeti.superdiagonalShift N := by rwa [← Matrix.coe_units_inv]
    rw [← charpoly_units_conj' Q M, hQ', charpoly_superdiagonalShift]
  · intro hchar
    have hSubUnit : ∀ i j : Fin N, j.val + 1 = i.val → IsUnit (M i j) :=
      fun i j hij ↦ IsUnit.mk0 (M i j) (hSub i j hij)
    exact ⟨(isUnit_krylovTransition hHess hSubUnit).unit,
      units_conj_krylovTransition_eq_superdiagonalShift hHess hSubUnit hchar⟩

/-- **Kato Jordan-block non-observability** (shift form): over `[RCLike 𝕜]` and for `2 ≤ N`, the
nilpotent Jordan block `TauCeti.superdiagonalShift N` is not quasi-Hermitian
(`¬ IsQuasiHermitian _`). -/
theorem not_isQuasiHermitian_superdiagonalShift {N : ℕ} {𝕜 : Type*} [RCLike 𝕜] (hN : 2 ≤ N) :
    ¬ IsQuasiHermitian (TauCeti.superdiagonalShift N : Matrix (Fin N) (Fin N) 𝕜) := by
  intro ⟨Θ, hQH⟩
  let S : Matrix (Fin N) (Fin N) 𝕜 := TauCeti.superdiagonalShift N
  have hSN : (S - (0 : 𝕜) • 1) ^ N *ᵥ Pi.single ⟨1, by omega⟩ 1 = 0 := by
    rw [zero_smul, sub_zero, PaperLib.Matrix.superdiagonalShift_pow_self_eq_zero, zero_mulVec]
  have hS1 := hQH.sub_smul_one_mulVec_eq_zero_of_pow (by simp : star (0 : 𝕜) = 0) (by omega) hSN
  rw [zero_smul, sub_zero, mulVec_single_one] at hS1
  have h01 := congrFun hS1 ⟨0, by omega⟩
  change TauCeti.superdiagonalShift N ⟨0, by omega⟩ ⟨1, by omega⟩ = (0 : 𝕜) at h01
  rw [TauCeti.superdiagonalShift_apply] at h01
  simp at h01

/-- **Kato Jordan-block non-observability** (similarity form): over `[RCLike 𝕜]` and for `2 ≤ N`,
if `H` is similar to `TauCeti.superdiagonalShift N`, then `H` is not quasi-Hermitian
(`¬ IsQuasiHermitian H`). -/
theorem not_isQuasiHermitian_of_units_conj_superdiagonalShift {N : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (hN : 2 ≤ N) {H : Matrix (Fin N) (Fin N) 𝕜}
    (hSim : ∃ Q : (Matrix (Fin N) (Fin N) 𝕜)ˣ,
      (↑Q⁻¹ : Matrix (Fin N) (Fin N) 𝕜) * H * (Q : Matrix (Fin N) (Fin N) 𝕜) =
        TauCeti.superdiagonalShift N) :
    ¬ IsQuasiHermitian H := by
  obtain ⟨Q, hQ⟩ := hSim
  rw [← isQuasiHermitian_units_conj_iff Q H, hQ]
  exact not_isQuasiHermitian_superdiagonalShift hN

/-- **Kato exceptional-point obstruction for unreduced upper-Hessenberg matrices**: over
`[RCLike 𝕜]` and for `2 ≤ N`, no upper-Hessenberg matrix `H` with nonvanishing subdiagonal and
`H.charpoly = X ^ N` is quasi-Hermitian (`¬ IsQuasiHermitian H`). -/
theorem not_isQuasiHermitian_of_isUpperHessenberg_charpoly_eq {N : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (hN : 2 ≤ N) {H : Matrix (Fin N) (Fin N) 𝕜} (hHess : H.IsUpperHessenberg)
    (hSub : ∀ i j : Fin N, j.val + 1 = i.val → H i j ≠ 0) (hchar : H.charpoly = X ^ N) :
    ¬ IsQuasiHermitian H :=
  not_isQuasiHermitian_of_units_conj_superdiagonalShift hN
    ((exists_units_conj_superdiagonalShift_iff_charpoly_eq hHess hSub).mpr hchar)

end KrylovTransition

/-! ### 4. Sharpness Witnesses on the Superdiagonal Shift -/

section ShiftSharpness

/-- Sharpness of `2 ≤ N` in `not_isQuasiHermitian_superdiagonalShift`: at `N = 1`,
`TauCeti.superdiagonalShift 1 = 0` is quasi-Hermitian over any `[RCLike 𝕜]`. -/
theorem isQuasiHermitian_superdiagonalShift_one {𝕜 : Type*} [RCLike 𝕜] :
    IsQuasiHermitian (TauCeti.superdiagonalShift 1 : Matrix (Fin 1) (Fin 1) 𝕜) := by
  have h0 : (TauCeti.superdiagonalShift 1 : Matrix (Fin 1) (Fin 1) 𝕜) = 0 := by
    ext i j; fin_cases i; fin_cases j; rw [TauCeti.superdiagonalShift_apply]; simp
  exact h0.symm ▸ ⟨1, isQuasiHermitianWith_zero PosDef.one isUnit_one⟩

/-- Over any star semiring `R`, `PaperLib.Matrix.reversal n R` is Hermitian. -/
theorem isHermitian_reversal {n : ℕ} {R : Type*} [Semiring R] [StarRing R] :
    (reversal n R).IsHermitian := by
  refine IsHermitian.ext fun i j ↦ ?_
  rw [reversal_apply, reversal_apply]
  by_cases h : Fin.rev j = i
  · have h' : Fin.rev i = j := by rw [← h, Fin.rev_rev]
    simp [h, h']
  · have h' : Fin.rev i ≠ j := fun hc ↦ h (by rw [← hc, Fin.rev_rev])
    simp [h, h']

/-- Sharpness of `PosDef` vs indefinite pseudo-Hermiticity: over any commutative star ring `R`,
`TauCeti.superdiagonalShift N` is pseudo-Hermitian with respect to the Hermitian reversal
involution `PaperLib.Matrix.reversal N R`. -/
theorem isPseudoHermitianWith_reversal_superdiagonalShift (N : ℕ) {R : Type*} [CommRing R]
    [StarRing R] :
    IsPseudoHermitianWith (TauCeti.superdiagonalShift N : Matrix (Fin N) (Fin N) R)
      (reversal N R) := by
  have hUnit : IsUnit (reversal N R) :=
    (Units.mkOfMulEqOne (reversal N R) (reversal N R) (reversal_mul_self N R)).isUnit
  rw [isPseudoHermitianWith_iff_conjTranspose_mul_eq]
  refine ⟨isHermitian_reversal, hUnit, ?_⟩
  have hConj : (TauCeti.superdiagonalShift N : Matrix (Fin N) (Fin N) R)ᴴ =
      (TauCeti.superdiagonalShift N : Matrix (Fin N) (Fin N) R)ᵀ := by
    ext i j
    rw [conjTranspose_apply, transpose_apply, TauCeti.superdiagonalShift_apply]
    split_ifs <;> simp
  have hSwap := reversal_mul_superdiagonalShift_mul_reversal N R
  calc (TauCeti.superdiagonalShift N : Matrix (Fin N) (Fin N) R)ᴴ * reversal N R
      = (reversal N R * (TauCeti.superdiagonalShift N : Matrix (Fin N) (Fin N) R) *
          reversal N R) * reversal N R := by rw [hConj, hSwap]
    _ = reversal N R * (TauCeti.superdiagonalShift N : Matrix (Fin N) (Fin N) R) := by
        rw [Matrix.mul_assoc, reversal_mul_self, Matrix.mul_one]

/-- For `2 ≤ N`, `PaperLib.Matrix.reversal N R` is not positive definite (its `(0, 0)` entry
vanishes), showing why `IsPseudoHermitianWith (reversal N ℂ)` at `2 ≤ N` does not imply
`IsQuasiHermitian`. -/
theorem not_posDef_reversal {N : ℕ} (hN : 2 ≤ N) {R : Type*} [Ring R] [PartialOrder R]
    [StarRing R] [Nontrivial R] : ¬ (reversal N R).PosDef := by
  intro hPos
  have h00 : (0 : R) < reversal N R ⟨0, by omega⟩ ⟨0, by omega⟩ := hPos.diag_pos
  have hne : Fin.rev (⟨0, by omega⟩ : Fin N) ≠ ⟨0, by omega⟩ := by
    intro h
    have hv := congrArg Fin.val h
    rw [Fin.val_rev] at hv
    dsimp only at hv
    omega
  simp only [reversal_apply, hne, ↓reduceIte] at h00
  exact lt_irrefl (0 : R) h00

end ShiftSharpness

end Matrix
