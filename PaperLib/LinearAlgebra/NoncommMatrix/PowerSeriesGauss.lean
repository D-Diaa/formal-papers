/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.NoncommMatrix.Quasideterminant
public import Mathlib.RingTheory.PowerSeries.Inverse

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Gauss Decomposition of Formal Power Series Matrices over Associative Rings

This module develops the inductive Gauss decomposition $M = F \cdot D \cdot E$ for formal power
series matrices $M \in M_N(A\llbracket x \rrbracket)$ congruent to the identity matrix modulo $x$,
over an arbitrary (possibly noncommutative) unital associative ring $A$.

## Main declarations

* `Matrix.powerSeriesMatrixRingEquiv`: canonical ring isomorphism
  $M_N(A\llbracket x \rrbracket) \simeq+* M_N(A)\llbracket x \rrbracket$.
* `Matrix.IsUnitConstantMatrix`, `Matrix.isUnit_of_isUnitConstantMatrix`,
  `Matrix.powerSeriesMatrixInv`, `Matrix.mul_powerSeriesMatrixInv`,
  `Matrix.powerSeriesMatrixInv_mul`, `Matrix.isUnitConstantMatrix_powerSeriesMatrixInv`:
  unit-constant-term predicate $M \equiv I_N \pmod x$, invertibility, and explicit two-sided
  power series inverse.
* `Matrix.leadingSubmatrix`, `Matrix.isUnitConstantMatrix_leadingSubmatrix`,
  `Matrix.IsUpperTriangularUnipotent`, `Matrix.isUnit_of_isUpperTriangularUnipotent`,
  `Matrix.isUnitConstantMatrix_of_isLowerTriangularUnipotent`,
  `Matrix.isUnitConstantMatrix_of_isUpperTriangularUnipotent`:
  leading principal submatrices and upper/lower triangular unipotent matrices.
* `Matrix.gaussD`, `Matrix.gaussDInv`, `Matrix.gaussE`, `Matrix.gaussF`,
  `Matrix.gaussDMat`, `Matrix.gaussEMat`, `Matrix.gaussFMat`,
  `Matrix.gauss_decomposition_eq`, `Matrix.gauss_entry_diag`, `Matrix.gauss_entry_upper`,
  `Matrix.gauss_entry_lower`, `Matrix.gauss_decomposition_unique`:
  existence, entrywise recurrences, and uniqueness of the Gauss factorization
  $M = F \cdot D \cdot E$.

Quasideterminant formulas, functoriality, symmetry, and explicit noncommutative witnesses for the
Gauss decomposition are developed in `PaperLib.LinearAlgebra.NoncommMatrix.GaussSymmetry`.
-/

@[expose] public section

namespace Matrix

section PowerSeriesMatrix

variable {A : Type*} [Ring A]

/-- Canonical ring isomorphism
`Matrix (Fin N) (Fin N) (PowerSeries A) ≃+* PowerSeries (Matrix (Fin N) (Fin N) A)`
extracting coefficient matrices degree by degree. -/
noncomputable def powerSeriesMatrixRingEquiv (N : ℕ) :
    Matrix (Fin N) (Fin N) (PowerSeries A) ≃+* PowerSeries (Matrix (Fin N) (Fin N) A) where
  toFun M := PowerSeries.mk fun k ↦ of fun i j ↦ PowerSeries.coeff k (M i j)
  invFun P := of fun i j ↦ PowerSeries.mk fun k ↦ PowerSeries.coeff k P i j
  left_inv M := by
    ext i j k
    simp
  right_inv P := by
    ext k i j
    simp
  map_mul' M₁ M₂ := by
    ext k i j
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mk, of_apply, Matrix.mul_apply, map_sum]
    trans ∑ x : Fin N, ∑ y ∈ Finset.antidiagonal k,
        PowerSeries.coeff y.1 (M₁ i x) * PowerSeries.coeff y.2 (M₂ x j)
    · refine Finset.sum_congr rfl fun x _ ↦ PowerSeries.coeff_mul k (M₁ i x) (M₂ x j)
    · rw [Finset.sum_comm, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      rfl
  map_add' M₁ M₂ := by
    ext k i j
    simp

/-- Definitional expansion of `Matrix.powerSeriesMatrixRingEquiv`. -/
theorem powerSeriesMatrixRingEquiv_def (N : ℕ) :
    powerSeriesMatrixRingEquiv (A := A) N =
      { toFun := fun M ↦ PowerSeries.mk fun k ↦ of fun i j ↦ PowerSeries.coeff k (M i j)
        invFun := fun P ↦ of fun i j ↦ PowerSeries.mk fun k ↦ PowerSeries.coeff k P i j
        left_inv := fun M ↦ by ext i j k; simp
        right_inv := fun P ↦ by ext k i j; simp
        map_mul' := (powerSeriesMatrixRingEquiv (A := A) N).map_mul'
        map_add' := fun M₁ M₂ ↦ by ext k i j; simp } := rfl

@[simp, grind =]
theorem powerSeriesMatrixRingEquiv_apply_coeff (N : ℕ)
    (M : Matrix (Fin N) (Fin N) (PowerSeries A)) (k : ℕ) (i j : Fin N) :
    PowerSeries.coeff k (powerSeriesMatrixRingEquiv N M) i j = PowerSeries.coeff k (M i j) := by
  simp [powerSeriesMatrixRingEquiv]

@[simp, grind =]
theorem powerSeriesMatrixRingEquiv_symm_apply_coeff (N : ℕ)
    (P : PowerSeries (Matrix (Fin N) (Fin N) A)) (i j : Fin N) (k : ℕ) :
    PowerSeries.coeff k ((powerSeriesMatrixRingEquiv N).symm P i j) =
      PowerSeries.coeff k P i j := by
  simp [powerSeriesMatrixRingEquiv]

@[simp]
theorem powerSeriesMatrixRingEquiv_constantCoeff (N : ℕ)
    (M : Matrix (Fin N) (Fin N) (PowerSeries A)) (i j : Fin N) :
    PowerSeries.constantCoeff (powerSeriesMatrixRingEquiv N M) i j =
      PowerSeries.constantCoeff (M i j) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, powerSeriesMatrixRingEquiv_apply_coeff]

/-- A formal power series matrix `M : Matrix (Fin N) (Fin N) (PowerSeries A)` is congruent to the
identity matrix modulo `X`, i.e., `PowerSeries.constantCoeff (M i j) = if i = j then 1 else 0`. -/
def IsUnitConstantMatrix {N : ℕ} (M : Matrix (Fin N) (Fin N) (PowerSeries A)) : Prop :=
  ∀ i j : Fin N, PowerSeries.constantCoeff (M i j) = if i = j then 1 else 0

/-- Definitional expansion of `Matrix.IsUnitConstantMatrix`. -/
theorem isUnitConstantMatrix_def {N : ℕ} (M : Matrix (Fin N) (Fin N) (PowerSeries A)) :
    IsUnitConstantMatrix M ↔
      ∀ i j : Fin N, PowerSeries.constantCoeff (M i j) = if i = j then 1 else 0 :=
  Iff.rfl

theorem isUnitConstantMatrix_iff {N : ℕ} (M : Matrix (Fin N) (Fin N) (PowerSeries A)) :
    IsUnitConstantMatrix M ↔
      ∀ i j : Fin N, PowerSeries.constantCoeff (M i j) = if i = j then 1 else 0 :=
  Iff.rfl

theorem isUnitConstantMatrix_one (N : ℕ) :
    IsUnitConstantMatrix (1 : Matrix (Fin N) (Fin N) (PowerSeries A)) := by
  intro i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- Negative witness: the `1 × 1` zero matrix fails `IsUnitConstantMatrix` over any nontrivial
ring. -/
theorem not_isUnitConstantMatrix_zero [Nontrivial A] :
    ¬ IsUnitConstantMatrix (0 : Matrix (Fin 1) (Fin 1) (PowerSeries A)) := by
  intro h
  have h00 := h 0 0
  simp only [Matrix.zero_apply, map_zero, ↓reduceIte, zero_ne_one] at h00

theorem IsUnitConstantMatrix.constantCoeff_equiv_one {N : ℕ}
    {M : Matrix (Fin N) (Fin N) (PowerSeries A)} (hM : IsUnitConstantMatrix M) :
    PowerSeries.constantCoeff (powerSeriesMatrixRingEquiv N M) = 1 := by
  ext i j
  rw [powerSeriesMatrixRingEquiv_constantCoeff, hM i j]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- Every formal power series matrix `M ≡ I_N (mod X)` is a unit in
`Matrix (Fin N) (Fin N) (PowerSeries A)`. -/
theorem isUnit_of_isUnitConstantMatrix {N : ℕ} {M : Matrix (Fin N) (Fin N) (PowerSeries A)}
    (hM : IsUnitConstantMatrix M) : IsUnit M := by
  have hu : IsUnit (powerSeriesMatrixRingEquiv N M) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr ⟨1, hM.constantCoeff_equiv_one.symm⟩
  have hu' := RingHom.isUnit_map (powerSeriesMatrixRingEquiv (A := A) N).symm.toRingHom hu
  simpa using hu'

/-- Explicit two-sided power series inverse of `M : Matrix (Fin N) (Fin N) (PowerSeries A)`
computed via `PowerSeries.invOfUnit` under `powerSeriesMatrixRingEquiv`. -/
noncomputable def powerSeriesMatrixInv {N : ℕ}
    (M : Matrix (Fin N) (Fin N) (PowerSeries A)) : Matrix (Fin N) (Fin N) (PowerSeries A) :=
  (powerSeriesMatrixRingEquiv N).symm
    (PowerSeries.invOfUnit (powerSeriesMatrixRingEquiv N M) 1)

/-- Definitional expansion of `Matrix.powerSeriesMatrixInv`. -/
theorem powerSeriesMatrixInv_def {N : ℕ} (M : Matrix (Fin N) (Fin N) (PowerSeries A)) :
    powerSeriesMatrixInv M =
      (powerSeriesMatrixRingEquiv N).symm
        (PowerSeries.invOfUnit (powerSeriesMatrixRingEquiv N M) 1) :=
  rfl

@[simp, grind =]
theorem powerSeriesMatrixInv_apply_coeff {N : ℕ} (M : Matrix (Fin N) (Fin N) (PowerSeries A))
    (k : ℕ) (i j : Fin N) :
    PowerSeries.coeff k (powerSeriesMatrixInv M i j) =
      PowerSeries.coeff k (PowerSeries.invOfUnit (powerSeriesMatrixRingEquiv N M) 1) i j := by
  rw [powerSeriesMatrixInv_def, powerSeriesMatrixRingEquiv_symm_apply_coeff]

theorem mul_powerSeriesMatrixInv {N : ℕ} {M : Matrix (Fin N) (Fin N) (PowerSeries A)}
    (hM : IsUnitConstantMatrix M) :
    M * powerSeriesMatrixInv M = 1 := by
  apply (powerSeriesMatrixRingEquiv N).injective
  rw [map_mul, map_one, powerSeriesMatrixInv_def, RingEquiv.apply_symm_apply]
  exact PowerSeries.mul_invOfUnit _ 1 hM.constantCoeff_equiv_one

theorem powerSeriesMatrixInv_mul {N : ℕ} {M : Matrix (Fin N) (Fin N) (PowerSeries A)}
    (hM : IsUnitConstantMatrix M) :
    powerSeriesMatrixInv M * M = 1 := by
  apply (powerSeriesMatrixRingEquiv N).injective
  rw [map_mul, map_one, powerSeriesMatrixInv_def, RingEquiv.apply_symm_apply]
  exact PowerSeries.invOfUnit_mul _ 1 hM.constantCoeff_equiv_one

theorem isUnitConstantMatrix_powerSeriesMatrixInv {N : ℕ}
    {M : Matrix (Fin N) (Fin N) (PowerSeries A)} (hM : IsUnitConstantMatrix M) :
    IsUnitConstantMatrix (powerSeriesMatrixInv M) := by
  intro i j
  have hmul : PowerSeries.constantCoeff ((M * powerSeriesMatrixInv M) i j) =
      PowerSeries.constantCoeff ((1 : Matrix (Fin N) (Fin N) (PowerSeries A)) i j) := by
    rw [mul_powerSeriesMatrixInv hM]
  simp only [Matrix.mul_apply, map_sum, map_mul] at hmul
  have hsum : (∑ x : Fin N, PowerSeries.constantCoeff (M i x) *
      PowerSeries.constantCoeff (powerSeriesMatrixInv M x j)) =
      PowerSeries.constantCoeff (powerSeriesMatrixInv M i j) := by
    rw [Finset.sum_eq_single i]
    · rw [hM i i, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_mul]
    · intro x _ hxi
      rw [hM i x, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hxi), zero_mul]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [hsum] at hmul
  rw [hmul]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

end PowerSeriesMatrix

section LeadingAndTriangular

variable {R : Type*}

/-- Leading `k × k` principal submatrix `M.submatrix (Fin.castLE hk) (Fin.castLE hk)` of
`M : Matrix (Fin N) (Fin N) R` for `k ≤ N`. -/
def leadingSubmatrix {N : ℕ} (M : Matrix (Fin N) (Fin N) R) (k : ℕ) (hk : k ≤ N) :
    Matrix (Fin k) (Fin k) R :=
  M.submatrix (Fin.castLE hk) (Fin.castLE hk)

/-- Definitional expansion of `Matrix.leadingSubmatrix`. -/
theorem leadingSubmatrix_def {N : ℕ} (M : Matrix (Fin N) (Fin N) R) (k : ℕ) (hk : k ≤ N) :
    M.leadingSubmatrix k hk = M.submatrix (Fin.castLE hk) (Fin.castLE hk) := rfl

@[simp, grind =]
theorem leadingSubmatrix_apply {N : ℕ} (M : Matrix (Fin N) (Fin N) R) (k : ℕ) (hk : k ≤ N)
    (i j : Fin k) :
    M.leadingSubmatrix k hk i j = M (Fin.castLE hk i) (Fin.castLE hk j) := rfl

theorem leadingSubmatrix_leadingSubmatrix {N : ℕ} (M : Matrix (Fin N) (Fin N) R)
    {m k : ℕ} (hm : m ≤ k) (hk : k ≤ N) :
    (M.leadingSubmatrix k hk).leadingSubmatrix m hm = M.leadingSubmatrix m (hm.trans hk) :=
  rfl

theorem leadingSubmatrix_map {N : ℕ} {S : Type*} (M : Matrix (Fin N) (Fin N) R) (f : R → S)
    (k : ℕ) (hk : k ≤ N) :
    (M.map f).leadingSubmatrix k hk = (M.leadingSubmatrix k hk).map f := rfl

theorem leadingSubmatrix_transpose {N : ℕ} (M : Matrix (Fin N) (Fin N) R) (k : ℕ) (hk : k ≤ N) :
    Mᵀ.leadingSubmatrix k hk = (M.leadingSubmatrix k hk)ᵀ := rfl

theorem isUnitConstantMatrix_leadingSubmatrix {A : Type*} [Ring A] {N : ℕ}
    {M : Matrix (Fin N) (Fin N) (PowerSeries A)} (hM : IsUnitConstantMatrix M)
    (k : ℕ) (hk : k ≤ N) :
    IsUnitConstantMatrix (M.leadingSubmatrix k hk) := by
  intro i j
  rw [leadingSubmatrix_apply, hM (Fin.castLE hk i) (Fin.castLE hk j)]
  simp [Fin.castLE_inj]

/-- A matrix `E : Matrix (Fin N) (Fin N) R` is upper-triangular unipotent if `E i j = 0`
whenever `j < i` and `E i i = 1` for all `i`. -/
def IsUpperTriangularUnipotent [Zero R] [One R] {N : ℕ} (E : Matrix (Fin N) (Fin N) R) : Prop :=
  (∀ i j : Fin N, j < i → E i j = 0) ∧ (∀ i : Fin N, E i i = 1)

/-- Definitional expansion of `Matrix.IsUpperTriangularUnipotent`. -/
theorem isUpperTriangularUnipotent_def [Zero R] [One R] {N : ℕ}
    (E : Matrix (Fin N) (Fin N) R) :
    E.IsUpperTriangularUnipotent ↔
      (∀ i j : Fin N, j < i → E i j = 0) ∧ (∀ i : Fin N, E i i = 1) :=
  Iff.rfl

theorem isUpperTriangularUnipotent_iff [Zero R] [One R] {N : ℕ}
    (E : Matrix (Fin N) (Fin N) R) :
    E.IsUpperTriangularUnipotent ↔
      (∀ i j : Fin N, j < i → E i j = 0) ∧ (∀ i : Fin N, E i i = 1) :=
  Iff.rfl

theorem isUpperTriangularUnipotent_transpose_iff [Ring R] {N : ℕ}
    (E : Matrix (Fin N) (Fin N) R) :
    Eᵀ.IsUpperTriangularUnipotent ↔ E.IsLowerTriangularUnipotent := by
  simp only [isUpperTriangularUnipotent_def, isLowerTriangularUnipotent_def, transpose_apply]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i j hij ↦ h1 j i hij, h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun i j hij ↦ h1 j i hij, h2⟩⟩

theorem isLowerTriangularUnipotent_transpose_iff [Ring R] {N : ℕ}
    (F : Matrix (Fin N) (Fin N) R) :
    Fᵀ.IsLowerTriangularUnipotent ↔ F.IsUpperTriangularUnipotent := by
  rw [← isUpperTriangularUnipotent_transpose_iff, transpose_transpose]

/-- Every upper-triangular unipotent matrix over an arbitrary associative ring `R` admits an
explicit upper-triangular unipotent two-sided inverse. -/
theorem isUnit_of_isUpperTriangularUnipotent [Ring R] {N : ℕ} (E : Matrix (Fin N) (Fin N) R)
    (hE : E.IsUpperTriangularUnipotent) :
    ∃ W : Matrix (Fin N) (Fin N) R, W.IsUpperTriangularUnipotent ∧ E * W = 1 ∧ W * E = 1 := by
  let Eop : Matrix (Fin N) (Fin N) Rᵐᵒᵖ := Eᵀ.map MulOpposite.op
  have hEop : Eop.IsLowerTriangularUnipotent := by
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · simp [Eop, hE.1 j i hij]
    · simp [Eop, hE.2 i]
  obtain ⟨Vop, hVop, hEV, hVE⟩ := isUnit_of_isLowerTriangularUnipotent Eop hEop
  let W : Matrix (Fin N) (Fin N) R := Vopᵀ.map MulOpposite.unop
  have hW : W.IsUpperTriangularUnipotent := by
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · have h0 := hVop.1 j i hij
      simp [W, h0]
    · have h1 := hVop.2 i
      simp [W, h1]
  have hmopE : RingEquiv.mopMatrix Eop = MulOpposite.op E := by
    apply MulOpposite.unop_injective
    ext i j
    simp [Eop]
  have hmopV : RingEquiv.mopMatrix Vop = MulOpposite.op W := rfl
  refine ⟨W, hW, ?_, ?_⟩
  · have hmul : RingEquiv.mopMatrix (Vop * Eop) = RingEquiv.mopMatrix 1 := congrArg _ hVE
    rw [map_mul, hmopV, hmopE, map_one, ← MulOpposite.op_mul] at hmul
    exact MulOpposite.op_injective hmul
  · have hmul : RingEquiv.mopMatrix (Eop * Vop) = RingEquiv.mopMatrix 1 := congrArg _ hEV
    rw [map_mul, hmopE, hmopV, map_one, ← MulOpposite.op_mul] at hmul
    exact MulOpposite.op_injective hmul

theorem isUnitConstantMatrix_of_isLowerTriangularUnipotent {A : Type*} [Ring A] {N : ℕ}
    {F : Matrix (Fin N) (Fin N) (PowerSeries A)} (hF : F.IsLowerTriangularUnipotent)
    (hsub : ∀ i j : Fin N, j < i → PowerSeries.constantCoeff (F i j) = 0) :
    IsUnitConstantMatrix F := by
  intro i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [hF.1 i j hij, map_zero, ite_eq_right_iff.mpr (fun h ↦ absurd h hij.ne)]
  · rw [hF.2 i, map_one, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  · rw [hsub i j hji, ite_eq_right_iff.mpr (fun h ↦ absurd h hji.ne')]

theorem isUnitConstantMatrix_of_isUpperTriangularUnipotent {A : Type*} [Ring A] {N : ℕ}
    {E : Matrix (Fin N) (Fin N) (PowerSeries A)} (hE : E.IsUpperTriangularUnipotent)
    (hsup : ∀ i j : Fin N, i < j → PowerSeries.constantCoeff (E i j) = 0) :
    IsUnitConstantMatrix E := by
  intro i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [hsup i j hij, ite_eq_right_iff.mpr (fun h ↦ absurd h hij.ne)]
  · rw [hE.2 i, map_one, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  · rw [hE.1 i j hji, map_zero, ite_eq_right_iff.mpr (fun h ↦ absurd h hji.ne')]

end LeadingAndTriangular

section GaussDecomposition

variable {A : Type*} [Ring A]

/-- Diagonal entries `d_i` of the inductive Gauss decomposition `M = F * D * E` for
`M : Matrix (Fin N) (Fin N) (PowerSeries A)` with `IsUnitConstantMatrix M`. -/
noncomputable def gaussD {N : ℕ} (M : Matrix (Fin N) (Fin N) (PowerSeries A)) (i : Fin N) :
    PowerSeries A :=
  let M₀ : Matrix (Fin (i.val + 1)) (Fin (i.val + 1)) (PowerSeries A) :=
    M.leadingSubmatrix (i.val + 1) i.isLt
  let B := powerSeriesMatrixInv (M₀.minorSubmatrix (Fin.last i.val) (Fin.last i.val))
  M₀.quasiDetWith (Fin.last i.val) (Fin.last i.val) B

/-- Definitional expansion of `Matrix.gaussD`. -/
theorem gaussD_def {N : ℕ} (M : Matrix (Fin N) (Fin N) (PowerSeries A)) (i : Fin N) :
    gaussD M i =
      let M₀ := M.leadingSubmatrix (i.val + 1) i.isLt
      let B := powerSeriesMatrixInv (M₀.minorSubmatrix (Fin.last i.val) (Fin.last i.val))
      M₀.quasiDetWith (Fin.last i.val) (Fin.last i.val) B :=
  rfl

/-- Explicit two-sided inverse `(gaussD M i)⁻¹` computed via `PowerSeries.invOfUnit`. -/
noncomputable def gaussDInv {N : ℕ} (M : Matrix (Fin N) (Fin N) (PowerSeries A)) (i : Fin N) :
    PowerSeries A :=
  PowerSeries.invOfUnit (gaussD M i) 1

/-- Definitional expansion of `Matrix.gaussDInv`. -/
theorem gaussDInv_def {N : ℕ} (M : Matrix (Fin N) (Fin N) (PowerSeries A)) (i : Fin N) :
    gaussDInv M i = PowerSeries.invOfUnit (gaussD M i) 1 :=
  rfl

/-- Upper-triangular off-diagonal entries `E_{i, j}` (`i < j`) of the Gauss decomposition
`M = F * D * E`. -/
noncomputable def gaussE {N : ℕ} (M : Matrix (Fin N) (Fin N) (PowerSeries A)) (i j : Fin N) :
    PowerSeries A :=
  let M₀ := M.leadingSubmatrix (i.val + 1) i.isLt
  let B := powerSeriesMatrixInv (M₀.minorSubmatrix (Fin.last i.val) (Fin.last i.val))
  let col : Fin i.val → PowerSeries A := fun r ↦ M (Fin.castLE i.isLt r.castSucc) j
  let row : Fin i.val → PowerSeries A := M₀.deletedRow (Fin.last i.val) (Fin.last i.val)
  gaussDInv M i * (M i j - row ⬝ᵥ (B *ᵥ col))

/-- Definitional expansion of `Matrix.gaussE`. -/
theorem gaussE_def {N : ℕ} (M : Matrix (Fin N) (Fin N) (PowerSeries A)) (i j : Fin N) :
    gaussE M i j =
      let M₀ := M.leadingSubmatrix (i.val + 1) i.isLt
      let B := powerSeriesMatrixInv (M₀.minorSubmatrix (Fin.last i.val) (Fin.last i.val))
      let col : Fin i.val → PowerSeries A := fun r ↦ M (Fin.castLE i.isLt r.castSucc) j
      let row : Fin i.val → PowerSeries A := M₀.deletedRow (Fin.last i.val) (Fin.last i.val)
      gaussDInv M i * (M i j - row ⬝ᵥ (B *ᵥ col)) :=
  rfl

/-- Lower-triangular off-diagonal entries `F_{j, i}` (`i < j`) of the Gauss decomposition
`M = F * D * E`. -/
noncomputable def gaussF {N : ℕ} (M : Matrix (Fin N) (Fin N) (PowerSeries A)) (j i : Fin N) :
    PowerSeries A :=
  let M₀ := M.leadingSubmatrix (i.val + 1) i.isLt
  let B := powerSeriesMatrixInv (M₀.minorSubmatrix (Fin.last i.val) (Fin.last i.val))
  let row : Fin i.val → PowerSeries A := fun c ↦ M j (Fin.castLE i.isLt c.castSucc)
  let col : Fin i.val → PowerSeries A := M₀.deletedCol (Fin.last i.val) (Fin.last i.val)
  (M j i - row ⬝ᵥ (B *ᵥ col)) * gaussDInv M i

/-- Definitional expansion of `Matrix.gaussF`. -/
theorem gaussF_def {N : ℕ} (M : Matrix (Fin N) (Fin N) (PowerSeries A)) (j i : Fin N) :
    gaussF M j i =
      let M₀ := M.leadingSubmatrix (i.val + 1) i.isLt
      let B := powerSeriesMatrixInv (M₀.minorSubmatrix (Fin.last i.val) (Fin.last i.val))
      let row : Fin i.val → PowerSeries A := fun c ↦ M j (Fin.castLE i.isLt c.castSucc)
      let col : Fin i.val → PowerSeries A := M₀.deletedCol (Fin.last i.val) (Fin.last i.val)
      (M j i - row ⬝ᵥ (B *ᵥ col)) * gaussDInv M i :=
  rfl

/-- Diagonal matrix factor `D = diag(d_0, ..., d_{N-1})` in `M = F * D * E`. -/
noncomputable def gaussDMat {N : ℕ} (M : Matrix (Fin N) (Fin N) (PowerSeries A)) :
    Matrix (Fin N) (Fin N) (PowerSeries A) :=
  Matrix.diagonal (gaussD M)

/-- Definitional expansion of `Matrix.gaussDMat`. -/
theorem gaussDMat_def {N : ℕ} (M : Matrix (Fin N) (Fin N) (PowerSeries A)) :
    gaussDMat M = Matrix.diagonal (gaussD M) := rfl

@[simp, grind =]
theorem gaussDMat_apply {N : ℕ} (M : Matrix (Fin N) (Fin N) (PowerSeries A)) (i j : Fin N) :
    gaussDMat M i j = if i = j then gaussD M i else 0 := by
  simp [gaussDMat, Matrix.diagonal_apply]

/-- Upper-triangular unipotent matrix factor `E` in `M = F * D * E`. -/
noncomputable def gaussEMat {N : ℕ} (M : Matrix (Fin N) (Fin N) (PowerSeries A)) :
    Matrix (Fin N) (Fin N) (PowerSeries A) :=
  Matrix.of fun i j ↦ if i = j then 1 else if i < j then gaussE M i j else 0

/-- Definitional expansion of `Matrix.gaussEMat`. -/
theorem gaussEMat_def {N : ℕ} (M : Matrix (Fin N) (Fin N) (PowerSeries A)) :
    gaussEMat M =
      Matrix.of fun i j ↦ if i = j then 1 else if i < j then gaussE M i j else 0 :=
  rfl

@[simp, grind =]
theorem gaussEMat_apply {N : ℕ} (M : Matrix (Fin N) (Fin N) (PowerSeries A)) (i j : Fin N) :
    gaussEMat M i j = if i = j then 1 else if i < j then gaussE M i j else 0 :=
  rfl

/-- Lower-triangular unipotent matrix factor `F` in `M = F * D * E`. -/
noncomputable def gaussFMat {N : ℕ} (M : Matrix (Fin N) (Fin N) (PowerSeries A)) :
    Matrix (Fin N) (Fin N) (PowerSeries A) :=
  Matrix.of fun j i ↦ if j = i then 1 else if i < j then gaussF M j i else 0

/-- Definitional expansion of `Matrix.gaussFMat`. -/
theorem gaussFMat_def {N : ℕ} (M : Matrix (Fin N) (Fin N) (PowerSeries A)) :
    gaussFMat M =
      Matrix.of fun j i ↦ if j = i then 1 else if i < j then gaussF M j i else 0 :=
  rfl

@[simp, grind =]
theorem gaussFMat_apply {N : ℕ} (M : Matrix (Fin N) (Fin N) (PowerSeries A)) (j i : Fin N) :
    gaussFMat M j i = if j = i then 1 else if i < j then gaussF M j i else 0 :=
  rfl

theorem gaussFMat_isLowerTriangularUnipotent {N : ℕ}
    (M : Matrix (Fin N) (Fin N) (PowerSeries A)) :
    (gaussFMat M).IsLowerTriangularUnipotent := by
  refine ⟨fun j i hji ↦ ?_, fun i ↦ ?_⟩
  · rw [gaussFMat_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hji.ne),
      ite_eq_right_iff.mpr (fun h ↦ absurd (hji.trans h) (lt_irrefl _))]
  · rw [gaussFMat_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]

theorem gaussEMat_isUpperTriangularUnipotent {N : ℕ}
    (M : Matrix (Fin N) (Fin N) (PowerSeries A)) :
    (gaussEMat M).IsUpperTriangularUnipotent := by
  refine ⟨fun i j hji ↦ ?_, fun i ↦ ?_⟩
  · rw [gaussEMat_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hji.ne'),
      ite_eq_right_iff.mpr (fun h ↦ absurd (h.trans hji) (lt_irrefl _))]
  · rw [gaussEMat_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]

theorem minorSubmatrix_last_last_eq_leadingSubmatrix {R : Type*} {N : ℕ}
    (M : Matrix (Fin N) (Fin N) R) (i : Fin N) :
    (M.leadingSubmatrix (i.val + 1) i.isLt).minorSubmatrix (Fin.last i.val) (Fin.last i.val) =
      M.leadingSubmatrix i.val (Nat.le_of_lt i.isLt) := by
  ext a b
  simp only [minorSubmatrix_apply, leadingSubmatrix_apply, Fin.succAbove_last]
  rfl

theorem gaussD_constantCoeff {N : ℕ} {M : Matrix (Fin N) (Fin N) (PowerSeries A)}
    (hM : IsUnitConstantMatrix M) (i : Fin N) :
    PowerSeries.constantCoeff (gaussD M i) = 1 := by
  rw [gaussD_def, quasiDetWith_def]
  simp only [map_sub, dotProduct, mulVec, map_sum, map_mul, deletedRow_apply, deletedCol_apply,
    leadingSubmatrix_apply, Fin.succAbove_last]
  have hdiag : PowerSeries.constantCoeff
      (M (Fin.castLE i.isLt (Fin.last i.val)) (Fin.castLE i.isLt (Fin.last i.val))) = 1 := by
    rw [hM, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  have hrow : ∀ x : Fin i.val, PowerSeries.constantCoeff
      (M (Fin.castLE i.isLt (Fin.last i.val)) (Fin.castLE i.isLt x.castSucc)) = 0 := by
    intro x
    rw [hM, ite_eq_right_iff.mpr]
    intro h
    have hval := congrArg Fin.val h
    simp only [Fin.val_castLE, Fin.val_last, Fin.val_castSucc] at hval
    exact absurd hval x.isLt.ne'
  rw [hdiag, Finset.sum_eq_zero (fun x _ ↦ by rw [hrow x, zero_mul]), sub_zero]

theorem gaussD_mul_gaussDInv {N : ℕ} {M : Matrix (Fin N) (Fin N) (PowerSeries A)}
    (hM : IsUnitConstantMatrix M) (i : Fin N) :
    gaussD M i * gaussDInv M i = 1 :=
  PowerSeries.mul_invOfUnit (gaussD M i) 1 (gaussD_constantCoeff hM i)

theorem gaussDInv_mul_gaussD {N : ℕ} {M : Matrix (Fin N) (Fin N) (PowerSeries A)}
    (hM : IsUnitConstantMatrix M) (i : Fin N) :
    gaussDInv M i * gaussD M i = 1 :=
  PowerSeries.invOfUnit_mul (gaussD M i) 1 (gaussD_constantCoeff hM i)

theorem gaussDInv_constantCoeff {N : ℕ} (M : Matrix (Fin N) (Fin N) (PowerSeries A))
    (i : Fin N) :
    PowerSeries.constantCoeff (gaussDInv M i) = 1 := by
  rw [gaussDInv_def, PowerSeries.constantCoeff_invOfUnit, inv_one, Units.val_one]

theorem gaussE_constantCoeff_eq_zero {N : ℕ} {M : Matrix (Fin N) (Fin N) (PowerSeries A)}
    (hM : IsUnitConstantMatrix M) {i j : Fin N} (hij : i < j) :
    PowerSeries.constantCoeff (gaussE M i j) = 0 := by
  rw [gaussE_def]
  simp only [map_mul, map_sub, dotProduct, mulVec, map_sum, deletedRow_apply,
    leadingSubmatrix_apply, Fin.succAbove_last]
  have hij_cc : PowerSeries.constantCoeff (M i j) = 0 := by
    rw [hM, ite_eq_right_iff.mpr (fun h ↦ absurd h hij.ne)]
  have hrow : ∀ x : Fin i.val, PowerSeries.constantCoeff
      (M (Fin.castLE i.isLt (Fin.last i.val)) (Fin.castLE i.isLt x.castSucc)) = 0 := by
    intro x
    rw [hM, ite_eq_right_iff.mpr]
    intro h
    have hval := congrArg Fin.val h
    simp only [Fin.val_castLE, Fin.val_last, Fin.val_castSucc] at hval
    exact absurd hval x.isLt.ne'
  rw [hij_cc, Finset.sum_eq_zero (fun x _ ↦ by rw [hrow x, zero_mul]), sub_zero, mul_zero]

theorem gaussF_constantCoeff_eq_zero {N : ℕ} {M : Matrix (Fin N) (Fin N) (PowerSeries A)}
    (hM : IsUnitConstantMatrix M) {i j : Fin N} (hij : i < j) :
    PowerSeries.constantCoeff (gaussF M j i) = 0 := by
  rw [gaussF_def]
  simp only [map_mul, map_sub, dotProduct, mulVec, map_sum, deletedCol_apply,
    leadingSubmatrix_apply, Fin.succAbove_last]
  have hji_cc : PowerSeries.constantCoeff (M j i) = 0 := by
    rw [hM, ite_eq_right_iff.mpr (fun h ↦ absurd h hij.ne')]
  have hcol : ∀ x : Fin i.val, PowerSeries.constantCoeff
      (M (Fin.castLE i.isLt x.castSucc) (Fin.castLE i.isLt (Fin.last i.val))) = 0 := by
    intro x
    rw [hM, ite_eq_right_iff.mpr]
    intro h
    have hval := congrArg Fin.val h
    simp only [Fin.val_castLE, Fin.val_castSucc, Fin.val_last] at hval
    exact absurd hval x.isLt.ne
  have hsum : (∑ x : Fin i.val,
      PowerSeries.constantCoeff (M j (Fin.castLE i.isLt x.castSucc)) *
        ∑ y : Fin i.val,
          PowerSeries.constantCoeff (powerSeriesMatrixInv
            ((M.leadingSubmatrix (i.val + 1) i.isLt).minorSubmatrix
              (Fin.last i.val) (Fin.last i.val)) x y) *
          PowerSeries.constantCoeff
            (M (Fin.castLE i.isLt y.castSucc) (Fin.castLE i.isLt (Fin.last i.val)))) = 0 := by
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    rw [Finset.sum_eq_zero (fun y _ ↦ by rw [hcol y, mul_zero]), mul_zero]
  rw [hji_cc, hsum, sub_zero, zero_mul]

private lemma gaussD_leadingSubmatrix {N : ℕ} (M : Matrix (Fin N) (Fin N) (PowerSeries A))
    {k : ℕ} (hk : k ≤ N) (i : Fin k) :
    gaussD (M.leadingSubmatrix k hk) i = gaussD M (Fin.castLE hk i) := by
  rw [gaussD_def, gaussD_def, leadingSubmatrix_leadingSubmatrix]
  rfl

private lemma gaussDInv_leadingSubmatrix {N : ℕ} (M : Matrix (Fin N) (Fin N) (PowerSeries A))
    {k : ℕ} (hk : k ≤ N) (i : Fin k) :
    gaussDInv (M.leadingSubmatrix k hk) i = gaussDInv M (Fin.castLE hk i) := by
  rw [gaussDInv_def, gaussDInv_def, gaussD_leadingSubmatrix]

private lemma gaussE_leadingSubmatrix {N : ℕ} (M : Matrix (Fin N) (Fin N) (PowerSeries A))
    {k : ℕ} (hk : k ≤ N) (i j : Fin k) :
    gaussE (M.leadingSubmatrix k hk) i j = gaussE M (Fin.castLE hk i) (Fin.castLE hk j) := by
  rw [gaussE_def, gaussE_def, leadingSubmatrix_leadingSubmatrix, gaussDInv_leadingSubmatrix]
  rfl

private lemma gaussF_leadingSubmatrix {N : ℕ} (M : Matrix (Fin N) (Fin N) (PowerSeries A))
    {k : ℕ} (hk : k ≤ N) (j i : Fin k) :
    gaussF (M.leadingSubmatrix k hk) j i = gaussF M (Fin.castLE hk j) (Fin.castLE hk i) := by
  rw [gaussF_def, gaussF_def, leadingSubmatrix_leadingSubmatrix, gaussDInv_leadingSubmatrix]
  rfl

private lemma gaussDMat_leadingSubmatrix {N : ℕ} (M : Matrix (Fin N) (Fin N) (PowerSeries A))
    {k : ℕ} (hk : k ≤ N) :
    gaussDMat (M.leadingSubmatrix k hk) = (gaussDMat M).leadingSubmatrix k hk := by
  ext i j
  simp only [gaussDMat_apply, leadingSubmatrix_apply, Fin.castLE_inj, gaussD_leadingSubmatrix]

private lemma gaussEMat_leadingSubmatrix {N : ℕ} (M : Matrix (Fin N) (Fin N) (PowerSeries A))
    {k : ℕ} (hk : k ≤ N) :
    gaussEMat (M.leadingSubmatrix k hk) = (gaussEMat M).leadingSubmatrix k hk := by
  ext i j
  simp only [gaussEMat_apply, leadingSubmatrix_apply, Fin.castLE_inj, Fin.castLE_lt_castLE_iff,
    gaussE_leadingSubmatrix]

private lemma gaussFMat_leadingSubmatrix {N : ℕ} (M : Matrix (Fin N) (Fin N) (PowerSeries A))
    {k : ℕ} (hk : k ≤ N) :
    gaussFMat (M.leadingSubmatrix k hk) = (gaussFMat M).leadingSubmatrix k hk := by
  ext j i
  simp only [gaussFMat_apply, leadingSubmatrix_apply, Fin.castLE_inj, Fin.castLE_lt_castLE_iff,
    gaussF_leadingSubmatrix]

private lemma sum_filter_lt_eq_sum_castLE {M : Type*} [AddCommMonoid M] {N k : ℕ}
    (hk : k ≤ N) (f : Fin N → M) :
    (∑ x ∈ Finset.univ.filter (fun x : Fin N ↦ x.val < k), f x) =
      ∑ x : Fin k, f (Fin.castLE hk x) :=
  Finset.sum_bij (fun x hx ↦ ⟨x.val, (Finset.mem_filter.mp hx).2⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun x _ ↦ ⟨Fin.castLE hk x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.isLt⟩, rfl⟩)
    (fun _ _ ↦ rfl)

private lemma leadingSubmatrix_mul_of_lower {R : Type*} [Ring R] {N : ℕ}
    {F : Matrix (Fin N) (Fin N) R} (hF : F.IsLowerTriangularUnipotent)
    (B : Matrix (Fin N) (Fin N) R) (k : ℕ) (hk : k ≤ N) :
    (F * B).leadingSubmatrix k hk = F.leadingSubmatrix k hk * B.leadingSubmatrix k hk := by
  ext i j
  simp only [leadingSubmatrix_apply, Matrix.mul_apply]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin N ↦ x.val < k)]
  have hzero : (∑ x ∈ Finset.univ.filter (fun x : Fin N ↦ ¬ x.val < k),
      F (Fin.castLE hk i) x * B x (Fin.castLE hk j)) = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hlt : Fin.castLE hk i < x :=
      Fin.lt_def.mpr (lt_of_lt_of_le i.isLt (Nat.le_of_not_lt (Finset.mem_filter.mp hx).2))
    rw [hF.1 _ _ hlt, zero_mul]
  rw [hzero, add_zero]
  exact sum_filter_lt_eq_sum_castLE hk _

private lemma leadingSubmatrix_mul_of_upper {R : Type*} [Ring R] {N : ℕ}
    (B : Matrix (Fin N) (Fin N) R) {E : Matrix (Fin N) (Fin N) R}
    (hE : E.IsUpperTriangularUnipotent) (k : ℕ) (hk : k ≤ N) :
    (B * E).leadingSubmatrix k hk = B.leadingSubmatrix k hk * E.leadingSubmatrix k hk := by
  ext i j
  simp only [leadingSubmatrix_apply, Matrix.mul_apply]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin N ↦ x.val < k)]
  have hzero : (∑ x ∈ Finset.univ.filter (fun x : Fin N ↦ ¬ x.val < k),
      B (Fin.castLE hk i) x * E x (Fin.castLE hk j)) = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hlt : Fin.castLE hk j < x :=
      Fin.lt_def.mpr (lt_of_lt_of_le j.isLt (Nat.le_of_not_lt (Finset.mem_filter.mp hx).2))
    rw [hE.1 _ _ hlt, mul_zero]
  rw [hzero, add_zero]
  exact sum_filter_lt_eq_sum_castLE hk _

private lemma mul_diagonal_mul_apply {R : Type*} [Ring R] {N : ℕ}
    (F : Matrix (Fin N) (Fin N) R) (d : Fin N → R) (E : Matrix (Fin N) (Fin N) R) (i j : Fin N) :
    (F * Matrix.diagonal d * E) i j = ∑ k : Fin N, F i k * d k * E k j := by
  simp [Matrix.mul_apply, Matrix.diagonal]

private lemma gauss_entry_of_factorization {R : Type*} [Ring R] {N : ℕ}
    {M F E : Matrix (Fin N) (Fin N) R} {d : Fin N → R}
    (hF : F.IsLowerTriangularUnipotent) (hE : E.IsUpperTriangularUnipotent)
    (hM : M = F * Matrix.diagonal d * E) :
    (∀ i : Fin N, M i i = d i + ∑ k ∈ Finset.univ.filter (· < i), F i k * d k * E k i) ∧
    (∀ i j : Fin N, i < j →
      M i j = d i * E i j + ∑ k ∈ Finset.univ.filter (· < i), F i k * d k * E k j) ∧
    (∀ i j : Fin N, i < j →
      M j i = F j i * d i + ∑ k ∈ Finset.univ.filter (· < i), F j k * d k * E k i) := by
  have hentry (a b : Fin N) : M a b = ∑ k : Fin N, F a k * d k * E k b := by
    rw [hM, mul_diagonal_mul_apply]
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [hentry i i, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· < i)]
    have hge : (∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ ¬ k < i), F i k * d k * E k i) = d i := by
      rw [Finset.sum_eq_single i]
      · rw [hF.2 i, hE.2 i, one_mul, mul_one]
      · intro k hk hki
        have hik : i < k := lt_of_le_of_ne (not_lt.mp (Finset.mem_filter.mp hk).2) hki.symm
        rw [hF.1 i k hik, zero_mul, zero_mul]
      · intro hi
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, lt_irrefl i⟩) hi
    rw [hge, add_comm]
  · rw [hentry i j, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· < i)]
    have hge : (∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ ¬ k < i), F i k * d k * E k j) =
        d i * E i j := by
      rw [Finset.sum_eq_single i]
      · rw [hF.2 i, one_mul]
      · intro k hk hki
        have hik : i < k := lt_of_le_of_ne (not_lt.mp (Finset.mem_filter.mp hk).2) hki.symm
        rw [hF.1 i k hik, zero_mul, zero_mul]
      · intro hi
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, lt_irrefl i⟩) hi
    rw [hge, add_comm]
  · rw [hentry j i, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· < i)]
    have hge : (∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ ¬ k < i), F j k * d k * E k i) =
        F j i * d i := by
      rw [Finset.sum_eq_single i]
      · rw [hE.2 i, mul_one]
      · intro k hk hki
        have hik : i < k := lt_of_le_of_ne (not_lt.mp (Finset.mem_filter.mp hk).2) hki.symm
        rw [hE.1 k i hik, mul_zero]
      · intro hi
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, lt_irrefl i⟩) hi
    rw [hge, add_comm]

private lemma gauss_factorization_eq_of_isUnitConstantMatrix :
    ∀ (N : ℕ) (M : Matrix (Fin N) (Fin N) (PowerSeries A)),
      IsUnitConstantMatrix M →
        ∃ (F : Matrix (Fin N) (Fin N) (PowerSeries A))
          (d : Fin N → PowerSeries A)
          (E : Matrix (Fin N) (Fin N) (PowerSeries A)),
          F.IsLowerTriangularUnipotent ∧
          (∀ i : Fin N, PowerSeries.constantCoeff (d i) = 1) ∧
          E.IsUpperTriangularUnipotent ∧
          M = F * Matrix.diagonal d * E
  | 0, M, _ =>
    ⟨1, Fin.elim0, 1,
      ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩,
      fun i ↦ Fin.elim0 i,
      ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩,
      by ext i; exact Fin.elim0 i⟩
  | n + 1, M, hM => by
    let M₀ : Matrix (Fin n) (Fin n) (PowerSeries A) := M.leadingSubmatrix n (Nat.le_succ n)
    have hM₀ : IsUnitConstantMatrix M₀ := isUnitConstantMatrix_leadingSubmatrix hM n (Nat.le_succ n)
    obtain ⟨F₀, d₀, E₀, hF₀, hd₀, hE₀, hM₀_eq⟩ :=
      gauss_factorization_eq_of_isUnitConstantMatrix n M₀ hM₀
    obtain ⟨F₀Inv, hF₀Inv, hFF₀, hF₀F⟩ := isUnit_of_isLowerTriangularUnipotent F₀ hF₀
    obtain ⟨E₀Inv, hE₀Inv, hEE₀, hE₀E⟩ := isUnit_of_isUpperTriangularUnipotent E₀ hE₀
    let d₀Inv : Fin n → PowerSeries A := fun i ↦ PowerSeries.invOfUnit (d₀ i) 1
    let D₀Inv : Matrix (Fin n) (Fin n) (PowerSeries A) := Matrix.diagonal d₀Inv
    have hd₀_mul : ∀ i : Fin n, d₀ i * d₀Inv i = 1 :=
      fun i ↦ PowerSeries.mul_invOfUnit (d₀ i) 1 (hd₀ i)
    have hd₀_inv_mul : ∀ i : Fin n, d₀Inv i * d₀ i = 1 :=
      fun i ↦ PowerSeries.invOfUnit_mul (d₀ i) 1 (hd₀ i)
    have hDD₀ : Matrix.diagonal d₀ * D₀Inv = 1 := by
      ext i j
      simp only [D₀Inv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; simp [hd₀_mul i]
      · simp [hij]
    have hD₀D : D₀Inv * Matrix.diagonal d₀ = 1 := by
      ext i j
      simp only [D₀Inv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; simp [hd₀_inv_mul i]
      · simp [hij]
    let uCol : Fin n → PowerSeries A := fun r ↦ M r.castSucc (Fin.last n)
    let lRow : Fin n → PowerSeries A := fun c ↦ M (Fin.last n) c.castSucc
    let fVec : Fin n → PowerSeries A := (lRow ᵥ* E₀Inv) ᵥ* D₀Inv
    let eVec : Fin n → PowerSeries A := D₀Inv *ᵥ (F₀Inv *ᵥ uCol)
    let dn : PowerSeries A := M (Fin.last n) (Fin.last n) - fVec ⬝ᵥ (Matrix.diagonal d₀ *ᵥ eVec)
    let F : Matrix (Fin (n + 1)) (Fin (n + 1)) (PowerSeries A) :=
      Matrix.of (Fin.lastCases (Fin.lastCases 1 fVec) fun i ↦ Fin.lastCases 0 (F₀ i))
    let d : Fin (n + 1) → PowerSeries A := Fin.lastCases dn d₀
    let E : Matrix (Fin (n + 1)) (Fin (n + 1)) (PowerSeries A) :=
      Matrix.of (Fin.lastCases (Fin.lastCases 1 (fun _ ↦ 0)) fun i ↦ Fin.lastCases (eVec i) (E₀ i))
    have hF : F.IsLowerTriangularUnipotent := by
      refine ⟨fun a b hab ↦ ?_, fun a ↦ ?_⟩
      · cases a using Fin.lastCases with
        | last => exact absurd hab (not_lt.mpr (Fin.le_last b))
        | cast i =>
          cases b using Fin.lastCases with
          | last => simp [F]
          | cast j => simp [F, hF₀.1 i j (Fin.castSucc_lt_castSucc_iff.mp hab)]
      · cases a using Fin.lastCases with
        | last => simp [F]
        | cast i => simp [F, hF₀.2 i]
    have hE : E.IsUpperTriangularUnipotent := by
      refine ⟨fun a b hab ↦ ?_, fun a ↦ ?_⟩
      · cases a using Fin.lastCases with
        | last =>
          cases b using Fin.lastCases with
          | last => exact absurd hab (lt_irrefl _)
          | cast j => simp [E]
        | cast i =>
          cases b using Fin.lastCases with
          | last => exact absurd hab (not_lt.mpr (Fin.le_last i.castSucc))
          | cast j => simp [E, hE₀.1 i j (Fin.castSucc_lt_castSucc_iff.mp hab)]
      · cases a using Fin.lastCases with
        | last => simp [E]
        | cast i => simp [E, hE₀.2 i]
    have hlRow_cc : ∀ j : Fin n, PowerSeries.constantCoeff (lRow j) = 0 := fun j ↦ by
      rw [show lRow j = M (Fin.last n) j.castSucc from rfl,
        hM, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm (Fin.castSucc_ne_last j))]
    have hfVec_cc : ∀ j : Fin n, PowerSeries.constantCoeff (fVec j) = 0 := fun j ↦ by
      simp only [fVec, vecMul, dotProduct, map_sum, map_mul]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      rw [Finset.sum_eq_zero (fun y _ ↦ by rw [hlRow_cc y, zero_mul]), zero_mul]
    have hdn_cc : PowerSeries.constantCoeff dn = 1 := by
      simp only [dn, map_sub, dotProduct, mulVec, map_sum, map_mul]
      have hll : PowerSeries.constantCoeff (M (Fin.last n) (Fin.last n)) = 1 := by
        rw [hM, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      rw [hll, Finset.sum_eq_zero (fun x _ ↦ by rw [hfVec_cc x, zero_mul]), sub_zero]
    have hd : ∀ i : Fin (n + 1), PowerSeries.constantCoeff (d i) = 1 := fun i ↦ by
      cases i using Fin.lastCases with
      | last => simpa [d] using hdn_cc
      | cast i => simpa [d] using hd₀ i
    have hF_vec_eq : (fun x : Fin n ↦ fVec x * d₀ x) ᵥ* E₀ = lRow := by
      have h1 : (fun x : Fin n ↦ fVec x * d₀ x) = fVec ᵥ* Matrix.diagonal d₀ := by
        funext x
        simp [vecMul_diagonal]
      rw [h1]
      dsimp only [fVec]
      rw [vecMul_vecMul (lRow ᵥ* E₀Inv) D₀Inv (Matrix.diagonal d₀), hD₀D, vecMul_one,
        vecMul_vecMul, hE₀E, vecMul_one]
    have hE_vec_eq : F₀ *ᵥ (fun x : Fin n ↦ d₀ x * eVec x) = uCol := by
      have h1 : (fun x : Fin n ↦ d₀ x * eVec x) = Matrix.diagonal d₀ *ᵥ eVec := by
        funext x
        simp [mulVec_diagonal]
      rw [h1]
      dsimp only [eVec]
      rw [mulVec_mulVec (F₀Inv *ᵥ uCol) (Matrix.diagonal d₀) D₀Inv, hDD₀, one_mulVec,
        mulVec_mulVec uCol F₀ F₀Inv, hFF₀, one_mulVec]
    have hM_eq : M = F * Matrix.diagonal d * E := by
      refine Matrix.ext fun a b ↦ ?_
      rw [mul_diagonal_mul_apply, Fin.sum_univ_castSucc]
      cases a using Fin.lastCases <;> cases b using Fin.lastCases
      · simp only [F, E, d, Fin.lastCases_last, Fin.lastCases_castSucc, of_apply,
          mul_one, one_mul]
        dsimp only [dn]
        have hdot : (∑ x : Fin n, fVec x * d₀ x * eVec x) =
            fVec ⬝ᵥ (Matrix.diagonal d₀ *ᵥ eVec) := by
          simp only [dotProduct, mulVec_diagonal, mul_assoc]
        rw [hdot, add_comm, sub_add_cancel]
      · rename_i j
        simp only [F, E, d, Fin.lastCases_last, Fin.lastCases_castSucc, of_apply,
          mul_zero, add_zero]
        exact (congrFun hF_vec_eq j).symm
      · rename_i i
        simp only [F, E, d, Fin.lastCases_last, Fin.lastCases_castSucc, of_apply,
          zero_mul, add_zero]
        simpa [uCol, mulVec, dotProduct, mul_assoc] using (congrFun hE_vec_eq i).symm
      · rename_i i j
        have hij := congrFun (congrFun hM₀_eq i) j
        rw [mul_diagonal_mul_apply] at hij
        have hcast (x : Fin n) : Fin.castLE (Nat.le_succ n) x = x.castSucc := rfl
        simpa [M₀, leadingSubmatrix_apply, hcast, F, E, d] using hij
    exact ⟨F, d, E, hF, hd, hE, hM_eq⟩

private lemma leadingSubmatrix_inv_of_lower {R : Type*} [Ring R] {N : ℕ}
    {F FInv : Matrix (Fin N) (Fin N) R} (hFInv : FInv.IsLowerTriangularUnipotent)
    (hFF : FInv * F = 1) (k : ℕ) (hk : k ≤ N) :
    FInv.leadingSubmatrix k hk * F.leadingSubmatrix k hk = 1 := by
  have h := congrArg (fun X ↦ leadingSubmatrix X k hk) hFF
  rw [leadingSubmatrix_mul_of_lower hFInv F k hk] at h
  refine Matrix.ext fun a b ↦ ?_
  have hab := congrFun (congrFun h a) b
  simpa [leadingSubmatrix_apply, Matrix.one_apply, Fin.castLE_inj] using hab

private lemma leadingSubmatrix_inv_of_upper {R : Type*} [Ring R] {N : ℕ}
    {E EInv : Matrix (Fin N) (Fin N) R} (hEInv : EInv.IsUpperTriangularUnipotent)
    (hEE : E * EInv = 1) (k : ℕ) (hk : k ≤ N) :
    E.leadingSubmatrix k hk * EInv.leadingSubmatrix k hk = 1 := by
  have h := congrArg (fun X ↦ leadingSubmatrix X k hk) hEE
  rw [leadingSubmatrix_mul_of_upper E hEInv k hk] at h
  refine Matrix.ext fun a b ↦ ?_
  have hab := congrFun (congrFun h a) b
  simpa [leadingSubmatrix_apply, Matrix.one_apply, Fin.castLE_inj] using hab

private lemma powerSeriesMatrixInv_leadingSubmatrix_eq {N : ℕ}
    {M₀ F₀ F₀Inv E₀ E₀Inv : Matrix (Fin N) (Fin N) (PowerSeries A)}
    {d₀ d₀Inv : Fin N → PowerSeries A}
    (hM₀ : IsUnitConstantMatrix M₀) (hF₀ : F₀.IsLowerTriangularUnipotent)
    (hF₀Inv : F₀Inv.IsLowerTriangularUnipotent)
    (hE₀ : E₀.IsUpperTriangularUnipotent)
    (hM₀_fac : M₀ = F₀ * Matrix.diagonal d₀ * E₀)
    (hF₀F : F₀Inv * F₀ = 1) (hE₀E : E₀Inv * E₀ = 1)
    (hd₀_inv_mul : ∀ i : Fin N, d₀Inv i * d₀ i = 1)
    (k : ℕ) (hk : k ≤ N) :
    powerSeriesMatrixInv (M₀.leadingSubmatrix k hk) =
      (E₀Inv.leadingSubmatrix k hk *
        Matrix.diagonal (fun x : Fin k ↦ d₀Inv (Fin.castLE hk x))) *
        F₀Inv.leadingSubmatrix k hk := by
  let d_sub : Fin k → PowerSeries A := fun x ↦ d₀ (Fin.castLE hk x)
  let dInv_sub : Fin k → PowerSeries A := fun x ↦ d₀Inv (Fin.castLE hk x)
  have hM₀_sub_eq : M₀.leadingSubmatrix k hk =
      (F₀.leadingSubmatrix k hk * Matrix.diagonal d_sub) * E₀.leadingSubmatrix k hk := by
    have h := congrArg (fun X ↦ leadingSubmatrix X k hk) hM₀_fac
    rw [leadingSubmatrix_mul_of_upper _ hE₀ k hk, leadingSubmatrix_mul_of_lower hF₀ _ k hk] at h
    have hd_sub : (Matrix.diagonal d₀).leadingSubmatrix k hk = Matrix.diagonal d_sub := by
      refine Matrix.ext fun a b ↦ ?_
      simp [leadingSubmatrix_apply, Matrix.diagonal_apply, d_sub, Fin.castLE_inj]
    rwa [hd_sub] at h
  have hF_sub_inv := leadingSubmatrix_inv_of_lower hF₀Inv hF₀F k hk
  have hE_sub_inv : E₀Inv.leadingSubmatrix k hk * E₀.leadingSubmatrix k hk = 1 := by
    have h := congrArg (fun X ↦ leadingSubmatrix X k hk) hE₀E
    rw [leadingSubmatrix_mul_of_upper E₀Inv hE₀ k hk] at h
    refine Matrix.ext fun a b ↦ ?_
    have hab := congrFun (congrFun h a) b
    simpa [leadingSubmatrix_apply, Matrix.one_apply, Fin.castLE_inj] using hab
  have hD_sub_inv : Matrix.diagonal dInv_sub * Matrix.diagonal d_sub = 1 := by
    refine Matrix.ext fun a b ↦ ?_
    simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, dInv_sub, d_sub]
    by_cases hab : a = b
    · subst hab; simp [hd₀_inv_mul (Fin.castLE hk a)]
    · simp [hab]
  set B_sub := (E₀Inv.leadingSubmatrix k hk * Matrix.diagonal dInv_sub) *
    F₀Inv.leadingSubmatrix k hk
  have hprod : B_sub * M₀.leadingSubmatrix k hk = 1 := by
    rw [hM₀_sub_eq]
    calc B_sub * ((F₀.leadingSubmatrix k hk * Matrix.diagonal d_sub) *
          E₀.leadingSubmatrix k hk)
        = (E₀Inv.leadingSubmatrix k hk * Matrix.diagonal dInv_sub) *
            (F₀Inv.leadingSubmatrix k hk * F₀.leadingSubmatrix k hk) *
            Matrix.diagonal d_sub * E₀.leadingSubmatrix k hk := by
          simp only [B_sub, Matrix.mul_assoc]
      _ = E₀Inv.leadingSubmatrix k hk *
            (Matrix.diagonal dInv_sub * Matrix.diagonal d_sub) *
            E₀.leadingSubmatrix k hk := by
          rw [hF_sub_inv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hD_sub_inv, Matrix.mul_one, hE_sub_inv]
  have hM₀_sub_cc := isUnitConstantMatrix_leadingSubmatrix hM₀ k hk
  calc powerSeriesMatrixInv (M₀.leadingSubmatrix k hk)
      = 1 * powerSeriesMatrixInv (M₀.leadingSubmatrix k hk) := (Matrix.one_mul _).symm
    _ = (B_sub * M₀.leadingSubmatrix k hk) *
          powerSeriesMatrixInv (M₀.leadingSubmatrix k hk) := by rw [hprod]
    _ = B_sub * (M₀.leadingSubmatrix k hk *
          powerSeriesMatrixInv (M₀.leadingSubmatrix k hk)) := Matrix.mul_assoc _ _ _
    _ = B_sub := by rw [mul_powerSeriesMatrixInv hM₀_sub_cc, Matrix.mul_one]

private lemma gauss_unique_from_factorization :
    ∀ (N : ℕ) (M F : Matrix (Fin N) (Fin N) (PowerSeries A))
      (d : Fin N → PowerSeries A) (E : Matrix (Fin N) (Fin N) (PowerSeries A)),
      IsUnitConstantMatrix M →
      F.IsLowerTriangularUnipotent →
      (∀ i : Fin N, IsUnit (d i)) →
      E.IsUpperTriangularUnipotent →
      M = F * Matrix.diagonal d * E →
      F = gaussFMat M ∧ d = gaussD M ∧ E = gaussEMat M
  | 0, M, F, d, E, _, _, _, _, _ =>
    ⟨by ext i; exact Fin.elim0 i, by ext i; exact Fin.elim0 i, by ext i; exact Fin.elim0 i⟩
  | n + 1, M, F, d, E, hM, hF, hd, hE, hfac => by
    let M₀ : Matrix (Fin n) (Fin n) (PowerSeries A) := M.leadingSubmatrix n (Nat.le_succ n)
    let F₀ : Matrix (Fin n) (Fin n) (PowerSeries A) := F.leadingSubmatrix n (Nat.le_succ n)
    let d₀ : Fin n → PowerSeries A := fun i ↦ d i.castSucc
    let E₀ : Matrix (Fin n) (Fin n) (PowerSeries A) := E.leadingSubmatrix n (Nat.le_succ n)
    have hM₀ : IsUnitConstantMatrix M₀ := isUnitConstantMatrix_leadingSubmatrix hM n (Nat.le_succ n)
    have hF₀ : F₀.IsLowerTriangularUnipotent :=
      ⟨fun i j hij ↦ hF.1 i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij),
       fun i ↦ hF.2 i.castSucc⟩
    have hE₀ : E₀.IsUpperTriangularUnipotent :=
      ⟨fun i j hij ↦ hE.1 i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij),
       fun i ↦ hE.2 i.castSucc⟩
    have hd₀ : ∀ i : Fin n, IsUnit (d₀ i) := fun i ↦ hd i.castSucc
    have hM₀_fac : M₀ = F₀ * Matrix.diagonal d₀ * E₀ := by
      have h1 := congrArg (fun X ↦ leadingSubmatrix X n (Nat.le_succ n)) hfac
      rw [leadingSubmatrix_mul_of_upper _ hE n (Nat.le_succ n),
        leadingSubmatrix_mul_of_lower hF _ n (Nat.le_succ n)] at h1
      have hdiag : (Matrix.diagonal d).leadingSubmatrix n (Nat.le_succ n) = Matrix.diagonal d₀ := by
        refine Matrix.ext fun i j ↦ ?_
        simp only [leadingSubmatrix_apply, Matrix.diagonal_apply, d₀, Fin.castLE_inj]
        rfl
      rwa [hdiag] at h1
    obtain ⟨hF₀_eq, hd₀_eq, hE₀_eq⟩ :=
      gauss_unique_from_factorization n M₀ F₀ d₀ E₀ hM₀ hF₀ hd₀ hE₀ hM₀_fac
    obtain ⟨F₀Inv, hF₀Inv, hFF₀, hF₀F⟩ := isUnit_of_isLowerTriangularUnipotent F₀ hF₀
    obtain ⟨E₀Inv, hE₀Inv, hEE₀, hE₀E⟩ := isUnit_of_isUpperTriangularUnipotent E₀ hE₀
    let D₀Inv : Matrix (Fin n) (Fin n) (PowerSeries A) := Matrix.diagonal (gaussDInv M₀)
    have hd₀_mul : ∀ i : Fin n, d₀ i * gaussDInv M₀ i = 1 := fun i ↦ by
      rw [hd₀_eq]; exact gaussD_mul_gaussDInv hM₀ i
    have hd₀_inv_mul : ∀ i : Fin n, gaussDInv M₀ i * d₀ i = 1 := fun i ↦ by
      rw [hd₀_eq]; exact gaussDInv_mul_gaussD hM₀ i
    have hDD₀ : Matrix.diagonal (gaussD M₀) * D₀Inv = 1 := by
      refine Matrix.ext fun i j ↦ ?_
      simp only [D₀Inv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; simp [gaussD_mul_gaussDInv hM₀ i]
      · simp [hij]
    have hD₀D : D₀Inv * Matrix.diagonal (gaussD M₀) = 1 := by
      refine Matrix.ext fun i j ↦ ?_
      simp only [D₀Inv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; simp [gaussDInv_mul_gaussD hM₀ i]
      · simp [hij]
    have hB_inv2 : (E₀Inv * D₀Inv * F₀Inv) * M₀ = 1 := by
      rw [hM₀_fac, hF₀_eq, hd₀_eq, hE₀_eq]
      calc (E₀Inv * D₀Inv * F₀Inv) *
            (gaussFMat M₀ * Matrix.diagonal (gaussD M₀) * gaussEMat M₀)
          = E₀Inv * D₀Inv * (F₀Inv * gaussFMat M₀) *
              Matrix.diagonal (gaussD M₀) * gaussEMat M₀ := by simp only [Matrix.mul_assoc]
        _ = E₀Inv * (D₀Inv * Matrix.diagonal (gaussD M₀)) * gaussEMat M₀ := by
            rw [← hF₀_eq, hF₀F, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hD₀D, Matrix.mul_one, ← hE₀_eq, hE₀E]
    have hB_eq : powerSeriesMatrixInv M₀ = E₀Inv * D₀Inv * F₀Inv := by
      calc powerSeriesMatrixInv M₀
          = 1 * powerSeriesMatrixInv M₀ := (Matrix.one_mul _).symm
        _ = ((E₀Inv * D₀Inv * F₀Inv) * M₀) * powerSeriesMatrixInv M₀ := by rw [hB_inv2]
        _ = (E₀Inv * D₀Inv * F₀Inv) * (M₀ * powerSeriesMatrixInv M₀) := Matrix.mul_assoc _ _ _
        _ = E₀Inv * D₀Inv * F₀Inv := by rw [mul_powerSeriesMatrixInv hM₀, Matrix.mul_one]
    have hM_minor :
        (M.leadingSubmatrix (n + 1) (le_refl (n + 1))).minorSubmatrix (Fin.last n) (Fin.last n) =
          M₀ := by
      refine Matrix.ext fun a b ↦ ?_
      simp only [minorSubmatrix_apply, leadingSubmatrix_apply, Fin.succAbove_last]
      rfl
    let uCol : Fin n → PowerSeries A := fun r ↦ M r.castSucc (Fin.last n)
    let lRow : Fin n → PowerSeries A := fun c ↦ M (Fin.last n) c.castSucc
    let fVec : Fin n → PowerSeries A := fun j ↦ F (Fin.last n) j.castSucc
    let eVec : Fin n → PowerSeries A := fun i ↦ E i.castSucc (Fin.last n)
    have hlRow_eq : lRow = (fVec ᵥ* Matrix.diagonal d₀) ᵥ* E₀ := by
      funext j
      have h := congrFun (congrFun hfac (Fin.last n)) j.castSucc
      rw [mul_diagonal_mul_apply, Fin.sum_univ_castSucc] at h
      have hlast :
          F (Fin.last n) (Fin.last n) * d (Fin.last n) * E (Fin.last n) j.castSucc = 0 := by
        rw [hE.1 (Fin.last n) j.castSucc (Fin.castSucc_lt_last j), mul_zero]
      rw [hlast, add_zero] at h
      dsimp only [lRow]
      rw [h, vecMul, dotProduct]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [vecMul_diagonal]
      rfl
    have huCol_eq : uCol = F₀ *ᵥ (Matrix.diagonal d₀ *ᵥ eVec) := by
      funext i
      have h := congrFun (congrFun hfac i.castSucc) (Fin.last n)
      rw [mul_diagonal_mul_apply, Fin.sum_univ_castSucc] at h
      have hlast :
          F i.castSucc (Fin.last n) * d (Fin.last n) * E (Fin.last n) (Fin.last n) = 0 := by
        rw [hF.1 i.castSucc (Fin.last n) (Fin.castSucc_lt_last i), zero_mul, zero_mul]
      rw [hlast, add_zero] at h
      dsimp only [uCol]
      rw [h, mulVec, dotProduct]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [mulVec_diagonal, mul_assoc]
      rfl
    have hfVec_val : fVec = (lRow ᵥ* E₀Inv) ᵥ* D₀Inv := by
      rw [hlRow_eq, vecMul_vecMul (fVec ᵥ* Matrix.diagonal d₀) E₀ E₀Inv, hEE₀, vecMul_one,
        vecMul_vecMul, hd₀_eq, hDD₀, vecMul_one]
    have heVec_val : eVec = D₀Inv *ᵥ (F₀Inv *ᵥ uCol) := by
      rw [huCol_eq, mulVec_mulVec (Matrix.diagonal d₀ *ᵥ eVec) F₀Inv F₀, hF₀F, one_mulVec,
        mulVec_mulVec, hd₀_eq, hD₀D, one_mulVec]
    have hdn_val : d (Fin.last n) = gaussD M (Fin.last n) := by
      have hll := congrFun (congrFun hfac (Fin.last n)) (Fin.last n)
      rw [mul_diagonal_mul_apply, Fin.sum_univ_castSucc, hF.2 (Fin.last n), hE.2 (Fin.last n),
        one_mul, mul_one] at hll
      have hll' : d (Fin.last n) = M (Fin.last n) (Fin.last n) -
          ∑ x : Fin n, F (Fin.last n) x.castSucc * d x.castSucc * E x.castSucc (Fin.last n) :=
        eq_sub_of_add_eq' hll.symm
      have hquad :
          (∑ x : Fin n, F (Fin.last n) x.castSucc * d x.castSucc * E x.castSucc (Fin.last n)) =
          lRow ⬝ᵥ (powerSeriesMatrixInv M₀ *ᵥ uCol) := by
        have h1 :
            (∑ x : Fin n, F (Fin.last n) x.castSucc * d x.castSucc * E x.castSucc (Fin.last n)) =
            fVec ⬝ᵥ (Matrix.diagonal d₀ *ᵥ eVec) := by
          simp only [dotProduct, mulVec_diagonal, fVec, d₀, eVec, mul_assoc]
        rw [h1, hfVec_val, heVec_val, hd₀_eq,
          mulVec_mulVec (F₀Inv *ᵥ uCol) (Matrix.diagonal (gaussD M₀)) D₀Inv, hDD₀, one_mulVec,
          ← dotProduct_mulVec (lRow ᵥ* E₀Inv) D₀Inv (F₀Inv *ᵥ uCol),
          mulVec_mulVec uCol D₀Inv F₀Inv, ← dotProduct_mulVec lRow E₀Inv _,
          mulVec_mulVec uCol E₀Inv (D₀Inv * F₀Inv), ← Matrix.mul_assoc E₀Inv D₀Inv F₀Inv,
          ← hB_eq]
      rw [hll', hquad, gaussD_def, quasiDetWith_def]
      change M (Fin.last n) (Fin.last n) - lRow ⬝ᵥ powerSeriesMatrixInv M₀ *ᵥ uCol =
        M.leadingSubmatrix (n + 1) (le_refl (n + 1)) (Fin.last n) (Fin.last n) -
          (M.leadingSubmatrix (n + 1) (le_refl (n + 1))).deletedRow (Fin.last n) (Fin.last n) ⬝ᵥ
            powerSeriesMatrixInv
              ((M.leadingSubmatrix (n + 1) (le_refl (n + 1))).minorSubmatrix
                (Fin.last n) (Fin.last n)) *ᵥ
              (M.leadingSubmatrix (n + 1) (le_refl (n + 1))).deletedCol (Fin.last n) (Fin.last n)
      have hdelRow : (M.leadingSubmatrix (n + 1) (le_refl (n + 1))).deletedRow
          (Fin.last n) (Fin.last n) = lRow := by
        funext c
        simp only [deletedRow_apply, leadingSubmatrix_apply, Fin.succAbove_last, lRow]
        rfl
      have hdelCol : (M.leadingSubmatrix (n + 1) (le_refl (n + 1))).deletedCol
          (Fin.last n) (Fin.last n) = uCol := by
        funext r
        simp only [deletedCol_apply, leadingSubmatrix_apply, Fin.succAbove_last, uCol]
        rfl
      rw [hM_minor, hdelRow, hdelCol]
      rfl
    have hminor_eq (k : Fin n) :
        (M.leadingSubmatrix (k.val + 1) k.castSucc.isLt).minorSubmatrix
          (Fin.last k.val) (Fin.last k.val) =
          M₀.leadingSubmatrix k.val (Nat.le_of_lt k.isLt) := by
      refine Matrix.ext fun a b ↦ ?_
      simp only [minorSubmatrix_apply, leadingSubmatrix_apply, Fin.succAbove_last]
      rfl
    have hfVec_gauss : fVec = fun j ↦ gaussF M (Fin.last n) j.castSucc := by
      funext j
      rw [gaussF_def]
      have hk : j.val ≤ n := Nat.le_of_lt j.isLt
      have hB_sub : powerSeriesMatrixInv
          ((M.leadingSubmatrix (j.val + 1) j.castSucc.isLt).minorSubmatrix
            (Fin.last j.val) (Fin.last j.val)) =
          (E₀Inv.leadingSubmatrix j.val hk *
            Matrix.diagonal (fun x : Fin j.val ↦ gaussDInv M₀ (Fin.castLE hk x))) *
            F₀Inv.leadingSubmatrix j.val hk := by
        rw [hminor_eq j]
        exact powerSeriesMatrixInv_leadingSubmatrix_eq hM₀ hF₀ hF₀Inv hE₀ hM₀_fac hF₀F
          hE₀E hd₀_inv_mul j.val hk
      have hF_sub_inv := leadingSubmatrix_inv_of_lower hF₀Inv hF₀F j.val hk
      have hD_sub_inv : Matrix.diagonal (fun x : Fin j.val ↦ gaussDInv M₀ (Fin.castLE hk x)) *
          Matrix.diagonal (fun x : Fin j.val ↦ d₀ (Fin.castLE hk x)) = 1 := by
        refine Matrix.ext fun a b ↦ ?_
        simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
        by_cases hab : a = b
        · subst hab; simp [hd₀_inv_mul (Fin.castLE hk a)]
        · simp [hab]
      have hcol_eq : (M.leadingSubmatrix (j.val + 1) j.castSucc.isLt).deletedCol
          (Fin.last j.val) (Fin.last j.val) =
          F₀.leadingSubmatrix j.val hk *ᵥ
            (Matrix.diagonal (fun x : Fin j.val ↦ d₀ (Fin.castLE hk x)) *ᵥ
              fun x : Fin j.val ↦ E₀ (Fin.castLE hk x) j) := by
        funext r
        simp only [deletedCol_apply, leadingSubmatrix_apply, Fin.succAbove_last, mulVec, dotProduct,
          Matrix.diagonal_apply]
        have hm := congrFun (congrFun hM₀_fac (Fin.castLE hk r)) j
        rw [mul_diagonal_mul_apply] at hm
        have hm' : M₀ (Fin.castLE hk r) j =
            ∑ x : Fin j.val, F₀ (Fin.castLE hk r) (Fin.castLE hk x) *
              d₀ (Fin.castLE hk x) * E₀ (Fin.castLE hk x) j := by
          rw [hm,
            ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin n ↦ x.val < j.val)]
          have hzero : (∑ x ∈ Finset.univ.filter (fun x : Fin n ↦ ¬ x.val < j.val),
              F₀ (Fin.castLE hk r) x * d₀ x * E₀ x j) = 0 := by
            refine Finset.sum_eq_zero fun x hx ↦ ?_
            have hlt : Fin.castLE hk r < x :=
              Fin.lt_def.mpr (lt_of_lt_of_le r.isLt (Nat.le_of_not_lt (Finset.mem_filter.mp hx).2))
            rw [hF₀.1 _ _ hlt, zero_mul, zero_mul]
          rw [hzero, add_zero]
          exact sum_filter_lt_eq_sum_castLE hk _
        change M₀ (Fin.castLE hk r) j = _
        rw [hm']
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_eq_single x]
        · simp [mul_assoc]
        · intro y _ hyx
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hyx.symm), zero_mul]
        · intro hx
          exact absurd (Finset.mem_univ x) hx
      have hquad_f : (fun c : Fin j.val ↦ M (Fin.last n)
            (Fin.castLE j.castSucc.isLt c.castSucc)) ⬝ᵥ
          (powerSeriesMatrixInv
            ((M.leadingSubmatrix (j.val + 1) j.castSucc.isLt).minorSubmatrix
              (Fin.last j.val) (Fin.last j.val)) *ᵥ
            (M.leadingSubmatrix (j.val + 1) j.castSucc.isLt).deletedCol
              (Fin.last j.val) (Fin.last j.val)) =
          ∑ x : Fin j.val, fVec (Fin.castLE hk x) * d₀ (Fin.castLE hk x) *
            E₀ (Fin.castLE hk x) j := by
        rw [hB_sub, hcol_eq]
        have hmv : ((E₀Inv.leadingSubmatrix j.val hk *
            Matrix.diagonal (fun x : Fin j.val ↦ gaussDInv M₀ (Fin.castLE hk x))) *
            F₀Inv.leadingSubmatrix j.val hk) *ᵥ
            (F₀.leadingSubmatrix j.val hk *ᵥ
              (Matrix.diagonal (fun x : Fin j.val ↦ d₀ (Fin.castLE hk x)) *ᵥ
                fun x : Fin j.val ↦ E₀ (Fin.castLE hk x) j)) =
            E₀Inv.leadingSubmatrix j.val hk *ᵥ
              fun x : Fin j.val ↦ E₀ (Fin.castLE hk x) j := by
          rw [mulVec_mulVec _ _ (F₀.leadingSubmatrix j.val hk),
            Matrix.mul_assoc _ (F₀Inv.leadingSubmatrix j.val hk) _,
            hF_sub_inv, Matrix.mul_one,
            mulVec_mulVec _ _ (Matrix.diagonal _),
            Matrix.mul_assoc (E₀Inv.leadingSubmatrix j.val hk) _ _,
            hD_sub_inv, Matrix.mul_one]
        rw [hmv, dotProduct_mulVec]
        have hrow_Einv : (fun c : Fin j.val ↦ M (Fin.last n)
            (Fin.castLE j.castSucc.isLt c.castSucc)) ᵥ*
            E₀Inv.leadingSubmatrix j.val hk =
            fun x : Fin j.val ↦ fVec (Fin.castLE hk x) * d₀ (Fin.castLE hk x) := by
          funext x
          simp only [vecMul, dotProduct, leadingSubmatrix_apply]
          have h1 : (∑ y : Fin j.val, M (Fin.last n) (Fin.castLE j.castSucc.isLt y.castSucc) *
              E₀Inv (Fin.castLE hk y) (Fin.castLE hk x)) =
              (lRow ᵥ* E₀Inv) (Fin.castLE hk x) := by
            rw [vecMul, dotProduct,
              ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y : Fin n ↦ y.val < j.val)]
            have hzero : (∑ y ∈ Finset.univ.filter (fun y : Fin n ↦ ¬ y.val < j.val),
                lRow y * E₀Inv y (Fin.castLE hk x)) = 0 := by
              refine Finset.sum_eq_zero fun y hy ↦ ?_
              have hlt : Fin.castLE hk x < y :=
                Fin.lt_def.mpr (lt_of_lt_of_le x.isLt
                  (Nat.le_of_not_lt (Finset.mem_filter.mp hy).2))
              rw [hE₀Inv.1 y (Fin.castLE hk x) hlt, mul_zero]
            rw [hzero, add_zero]
            have hcast (y : Fin j.val) :
                Fin.castLE j.castSucc.isLt y.castSucc = (Fin.castLE hk y).castSucc := rfl
            simpa [lRow, hcast] using
              (sum_filter_lt_eq_sum_castLE hk (fun y ↦ lRow y * E₀Inv y (Fin.castLE hk x))).symm
          rw [h1, hlRow_eq, vecMul_vecMul, hEE₀, vecMul_one]
          simp [vecMul_diagonal]
        rw [hrow_Einv]
        simp [dotProduct]
      have hlRow_j : M (Fin.last n) j.castSucc =
          fVec j * d₀ j + ∑ x : Fin j.val,
            fVec (Fin.castLE hk x) * d₀ (Fin.castLE hk x) * E₀ (Fin.castLE hk x) j := by
        have h := congrFun hlRow_eq j
        dsimp only [lRow] at h
        rw [h, vecMul, dotProduct,
          ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin n ↦ x.val < j.val)]
        have hge : (∑ x ∈ Finset.univ.filter (fun x : Fin n ↦ ¬ x.val < j.val),
            (fVec ᵥ* Matrix.diagonal d₀) x * E₀ x j) = fVec j * d₀ j := by
          rw [Finset.sum_eq_single j]
          · rw [hE₀.2 j, mul_one]; simp [vecMul_diagonal]
          · intro x hx hxj
            have hjx : j < x := lt_of_le_of_ne (not_lt.mp (Finset.mem_filter.mp hx).2) hxj.symm
            rw [hE₀.1 x j hjx, mul_zero]
          · intro hj
            exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j, lt_irrefl j⟩) hj
        rw [hge, add_comm]
        congr 1
        simpa [vecMul_diagonal] using
          sum_filter_lt_eq_sum_castLE hk (fun x ↦ (fVec ᵥ* Matrix.diagonal d₀) x * E₀ x j)
      change fVec j =
        (M (Fin.last n) j.castSucc -
          (fun c : Fin j.val ↦ M (Fin.last n) (Fin.castLE j.castSucc.isLt c.castSucc)) ⬝ᵥ
            (powerSeriesMatrixInv
              ((M.leadingSubmatrix (j.val + 1) j.castSucc.isLt).minorSubmatrix
                (Fin.last j.val) (Fin.last j.val)) *ᵥ
              (M.leadingSubmatrix (j.val + 1) j.castSucc.isLt).deletedCol
                (Fin.last j.val) (Fin.last j.val))) *
          gaussDInv M j.castSucc
      rw [hquad_f, hlRow_j, add_sub_cancel_right]
      have hd_inv_j : gaussDInv M j.castSucc = gaussDInv M₀ j :=
        (gaussDInv_leadingSubmatrix M (Nat.le_succ n) j).symm
      rw [hd_inv_j, mul_assoc, hd₀_mul j, mul_one]
    have heVec_gauss : eVec = fun i ↦ gaussE M i.castSucc (Fin.last n) := by
      funext i
      rw [gaussE_def]
      have hk : i.val ≤ n := Nat.le_of_lt i.isLt
      have hB_sub : powerSeriesMatrixInv
          ((M.leadingSubmatrix (i.val + 1) i.castSucc.isLt).minorSubmatrix
            (Fin.last i.val) (Fin.last i.val)) =
          (E₀Inv.leadingSubmatrix i.val hk *
            Matrix.diagonal (fun x : Fin i.val ↦ gaussDInv M₀ (Fin.castLE hk x))) *
            F₀Inv.leadingSubmatrix i.val hk := by
        rw [hminor_eq i]
        exact powerSeriesMatrixInv_leadingSubmatrix_eq hM₀ hF₀ hF₀Inv hE₀ hM₀_fac hF₀F
          hE₀E hd₀_inv_mul i.val hk
      have hE_sub_inv := leadingSubmatrix_inv_of_upper hE₀Inv hEE₀ i.val hk
      have hD_sub_inv : Matrix.diagonal (fun x : Fin i.val ↦ d₀ (Fin.castLE hk x)) *
          Matrix.diagonal (fun x : Fin i.val ↦ gaussDInv M₀ (Fin.castLE hk x)) = 1 := by
        refine Matrix.ext fun a b ↦ ?_
        simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
        by_cases hab : a = b
        · subst hab; simp [hd₀_mul (Fin.castLE hk a)]
        · simp [hab]
      have hrow_eq : (M.leadingSubmatrix (i.val + 1) i.castSucc.isLt).deletedRow
          (Fin.last i.val) (Fin.last i.val) =
          (fun x : Fin i.val ↦ F₀ i (Fin.castLE hk x)) ᵥ*
            (Matrix.diagonal (fun x : Fin i.val ↦ d₀ (Fin.castLE hk x)) *
              E₀.leadingSubmatrix i.val hk) := by
        funext c
        simp only [deletedRow_apply, leadingSubmatrix_apply, Fin.succAbove_last, vecMul, dotProduct]
        have hm := congrFun (congrFun hM₀_fac i) (Fin.castLE hk c)
        rw [mul_diagonal_mul_apply] at hm
        have hm' : M₀ i (Fin.castLE hk c) =
            ∑ x : Fin i.val, F₀ i (Fin.castLE hk x) * d₀ (Fin.castLE hk x) *
              E₀ (Fin.castLE hk x) (Fin.castLE hk c) := by
          rw [hm,
            ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin n ↦ x.val < i.val)]
          have hzero : (∑ x ∈ Finset.univ.filter (fun x : Fin n ↦ ¬ x.val < i.val),
              F₀ i x * d₀ x * E₀ x (Fin.castLE hk c)) = 0 := by
            refine Finset.sum_eq_zero fun x hx ↦ ?_
            have hlt : Fin.castLE hk c < x :=
              Fin.lt_def.mpr (lt_of_lt_of_le c.isLt (Nat.le_of_not_lt (Finset.mem_filter.mp hx).2))
            rw [hE₀.1 _ _ hlt, mul_zero]
          rw [hzero, add_zero]
          exact sum_filter_lt_eq_sum_castLE hk _
        change M₀ i (Fin.castLE hk c) = _
        rw [hm']
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp only [Matrix.diagonal_mul, leadingSubmatrix_apply, mul_assoc]
      have hquad_e : (M.leadingSubmatrix (i.val + 1) i.castSucc.isLt).deletedRow
          (Fin.last i.val) (Fin.last i.val) ⬝ᵥ
          (powerSeriesMatrixInv
            ((M.leadingSubmatrix (i.val + 1) i.castSucc.isLt).minorSubmatrix
              (Fin.last i.val) (Fin.last i.val)) *ᵥ
            fun r : Fin i.val ↦ M (Fin.castLE i.castSucc.isLt r.castSucc) (Fin.last n)) =
          ∑ x : Fin i.val, F₀ i (Fin.castLE hk x) * d₀ (Fin.castLE hk x) *
            eVec (Fin.castLE hk x) := by
        rw [hB_sub, hrow_eq, dotProduct_mulVec]
        have hvm : ((fun x : Fin i.val ↦ F₀ i (Fin.castLE hk x)) ᵥ*
            (Matrix.diagonal (fun x : Fin i.val ↦ d₀ (Fin.castLE hk x)) *
              E₀.leadingSubmatrix i.val hk)) ᵥ*
            ((E₀Inv.leadingSubmatrix i.val hk *
              Matrix.diagonal (fun x : Fin i.val ↦ gaussDInv M₀ (Fin.castLE hk x))) *
              F₀Inv.leadingSubmatrix i.val hk) =
            (fun x : Fin i.val ↦ F₀ i (Fin.castLE hk x)) ᵥ*
              F₀Inv.leadingSubmatrix i.val hk := by
          rw [vecMul_vecMul _ _ (_ * F₀Inv.leadingSubmatrix i.val hk),
            ← Matrix.mul_assoc (_ * E₀.leadingSubmatrix i.val hk)
              (E₀Inv.leadingSubmatrix i.val hk * _) (F₀Inv.leadingSubmatrix i.val hk),
            Matrix.mul_assoc (Matrix.diagonal _) (E₀.leadingSubmatrix i.val hk) _,
            ← Matrix.mul_assoc (E₀.leadingSubmatrix i.val hk) (E₀Inv.leadingSubmatrix i.val hk) _,
            hE_sub_inv, Matrix.one_mul, hD_sub_inv, Matrix.one_mul]
        rw [hvm, ← dotProduct_mulVec]
        have hFinv_col : F₀Inv.leadingSubmatrix i.val hk *ᵥ
            (fun r : Fin i.val ↦ M (Fin.castLE i.castSucc.isLt r.castSucc) (Fin.last n)) =
            fun x : Fin i.val ↦ d₀ (Fin.castLE hk x) * eVec (Fin.castLE hk x) := by
          funext x
          simp only [mulVec, dotProduct, leadingSubmatrix_apply]
          have h1 : (∑ y : Fin i.val, F₀Inv (Fin.castLE hk x) (Fin.castLE hk y) *
              M (Fin.castLE i.castSucc.isLt y.castSucc) (Fin.last n)) =
              (F₀Inv *ᵥ uCol) (Fin.castLE hk x) := by
            rw [mulVec, dotProduct,
              ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y : Fin n ↦ y.val < i.val)]
            have hzero : (∑ y ∈ Finset.univ.filter (fun y : Fin n ↦ ¬ y.val < i.val),
                F₀Inv (Fin.castLE hk x) y * uCol y) = 0 := by
              refine Finset.sum_eq_zero fun y hy ↦ ?_
              have hlt : Fin.castLE hk x < y :=
                Fin.lt_def.mpr (lt_of_lt_of_le x.isLt
                  (Nat.le_of_not_lt (Finset.mem_filter.mp hy).2))
              rw [hF₀Inv.1 (Fin.castLE hk x) y hlt, zero_mul]
            rw [hzero, add_zero]
            have hcast (y : Fin i.val) :
                Fin.castLE i.castSucc.isLt y.castSucc = (Fin.castLE hk y).castSucc := rfl
            simpa [uCol, hcast] using
              (sum_filter_lt_eq_sum_castLE hk (fun y ↦ F₀Inv (Fin.castLE hk x) y * uCol y)).symm
          rw [h1, huCol_eq, mulVec_mulVec, hF₀F, one_mulVec]
          simp [mulVec_diagonal]
        rw [hFinv_col]
        simp [dotProduct, mul_assoc]
      have huCol_i : M i.castSucc (Fin.last n) =
          d₀ i * eVec i + ∑ x : Fin i.val,
            F₀ i (Fin.castLE hk x) * d₀ (Fin.castLE hk x) * eVec (Fin.castLE hk x) := by
        have h := congrFun huCol_eq i
        dsimp only [uCol] at h
        rw [h, mulVec, dotProduct,
          ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin n ↦ x.val < i.val)]
        have hge : (∑ x ∈ Finset.univ.filter (fun x : Fin n ↦ ¬ x.val < i.val),
            F₀ i x * (Matrix.diagonal d₀ *ᵥ eVec) x) = d₀ i * eVec i := by
          rw [Finset.sum_eq_single i]
          · rw [hF₀.2 i, one_mul]; simp [mulVec_diagonal]
          · intro x hx hxi
            have hix : i < x := lt_of_le_of_ne (not_lt.mp (Finset.mem_filter.mp hx).2) hxi.symm
            rw [hF₀.1 i x hix, zero_mul]
          · intro hi
            exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, lt_irrefl i⟩) hi
        rw [hge, add_comm]
        congr 1
        simpa [mulVec_diagonal, mul_assoc] using
          sum_filter_lt_eq_sum_castLE hk (fun x ↦ F₀ i x * (Matrix.diagonal d₀ *ᵥ eVec) x)
      change eVec i =
        gaussDInv M i.castSucc *
          (M i.castSucc (Fin.last n) -
            (M.leadingSubmatrix (i.val + 1) i.castSucc.isLt).deletedRow
              (Fin.last i.val) (Fin.last i.val) ⬝ᵥ
              (powerSeriesMatrixInv
                ((M.leadingSubmatrix (i.val + 1) i.castSucc.isLt).minorSubmatrix
                  (Fin.last i.val) (Fin.last i.val)) *ᵥ
                fun r : Fin i.val ↦ M (Fin.castLE i.castSucc.isLt r.castSucc) (Fin.last n)))
      rw [hquad_e, huCol_i, add_sub_cancel_right]
      have hd_inv_i : gaussDInv M i.castSucc = gaussDInv M₀ i :=
        (gaussDInv_leadingSubmatrix M (Nat.le_succ n) i).symm
      rw [hd_inv_i, ← mul_assoc, hd₀_inv_mul i, one_mul]
    have hcast (x : Fin n) : Fin.castLE (Nat.le_succ n) x = x.castSucc := rfl
    refine ⟨?_, ?_, ?_⟩
    · refine Matrix.ext fun a b ↦ ?_
      cases a using Fin.lastCases <;> cases b using Fin.lastCases
      · rw [hF.2 (Fin.last n), (gaussFMat_isLowerTriangularUnipotent M).2 (Fin.last n)]
      · rename_i j
        rw [gaussFMat_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (Fin.castSucc_ne_last j).symm),
          ite_eq_left_iff.mpr (fun h ↦ absurd (Fin.castSucc_lt_last j) h)]
        exact congrFun hfVec_gauss j
      · rename_i i
        rw [hF.1 i.castSucc (Fin.last n) (Fin.castSucc_lt_last i),
          (gaussFMat_isLowerTriangularUnipotent M).1 i.castSucc (Fin.last n)
            (Fin.castSucc_lt_last i)]
      · rename_i i j
        have h := congrFun (congrFun hF₀_eq i) j
        have h' := congrFun (congrFun (gaussFMat_leadingSubmatrix M (Nat.le_succ n)) i) j
        simpa [F₀, M₀, leadingSubmatrix_apply, hcast] using h.trans h'
    · funext a
      cases a using Fin.lastCases
      · exact hdn_val
      · rename_i i
        have h := congrFun hd₀_eq i
        have h' := gaussD_leadingSubmatrix M (Nat.le_succ n) i
        exact h.trans h'
    · refine Matrix.ext fun a b ↦ ?_
      cases a using Fin.lastCases <;> cases b using Fin.lastCases
      · rw [hE.2 (Fin.last n), (gaussEMat_isUpperTriangularUnipotent M).2 (Fin.last n)]
      · rename_i j
        rw [hE.1 (Fin.last n) j.castSucc (Fin.castSucc_lt_last j),
          (gaussEMat_isUpperTriangularUnipotent M).1 (Fin.last n) j.castSucc
            (Fin.castSucc_lt_last j)]
      · rename_i i
        rw [gaussEMat_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (Fin.castSucc_ne_last i)),
          ite_eq_left_iff.mpr (fun h ↦ absurd (Fin.castSucc_lt_last i) h)]
        exact congrFun heVec_gauss i
      · rename_i i j
        have h := congrFun (congrFun hE₀_eq i) j
        have h' := congrFun (congrFun (gaussEMat_leadingSubmatrix M (Nat.le_succ n)) i) j
        simpa [E₀, M₀, leadingSubmatrix_apply, hcast] using h.trans h'

/-- Main existence theorem for the inductive Gauss decomposition `M = F * D * E` over an
arbitrary associative ring `A`, whenever `IsUnitConstantMatrix M`. -/
theorem gauss_decomposition_eq {N : ℕ} {M : Matrix (Fin N) (Fin N) (PowerSeries A)}
    (hM : IsUnitConstantMatrix M) :
    M = gaussFMat M * gaussDMat M * gaussEMat M := by
  obtain ⟨F, d, E, hF, hd, hE, hfac⟩ := gauss_factorization_eq_of_isUnitConstantMatrix N M hM
  have hd_unit : ∀ i : Fin N, IsUnit (d i) :=
    fun i ↦ PowerSeries.isUnit_iff_constantCoeff.mpr ⟨1, (hd i).symm⟩
  obtain ⟨rfl, rfl, rfl⟩ := gauss_unique_from_factorization N M F d E hM hF hd_unit hE hfac
  exact hfac

theorem gauss_entry_diag {N : ℕ} {M : Matrix (Fin N) (Fin N) (PowerSeries A)}
    (hM : IsUnitConstantMatrix M) (i : Fin N) :
    M i i = gaussD M i +
      ∑ k ∈ Finset.univ.filter (· < i), gaussF M i k * gaussD M k * gaussE M k i := by
  have h := (gauss_entry_of_factorization (gaussFMat_isLowerTriangularUnipotent M)
    (gaussEMat_isUpperTriangularUnipotent M) (gauss_decomposition_eq hM)).1 i
  rw [h]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hki : k < i := (Finset.mem_filter.mp hk).2
  rw [gaussFMat_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hki.ne),
    ite_eq_left_iff.mpr (fun h ↦ absurd hki h),
    gaussEMat_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hki.ne),
    ite_eq_left_iff.mpr (fun h ↦ absurd hki h)]

theorem gauss_entry_upper {N : ℕ} {M : Matrix (Fin N) (Fin N) (PowerSeries A)}
    (hM : IsUnitConstantMatrix M) {i j : Fin N} (hij : i < j) :
    M i j = gaussD M i * gaussE M i j +
      ∑ k ∈ Finset.univ.filter (· < i), gaussF M i k * gaussD M k * gaussE M k j := by
  have h := (gauss_entry_of_factorization (gaussFMat_isLowerTriangularUnipotent M)
    (gaussEMat_isUpperTriangularUnipotent M) (gauss_decomposition_eq hM)).2.1 i j hij
  rw [h, gaussEMat_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hij.ne),
    ite_eq_left_iff.mpr (fun h ↦ absurd hij h)]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hki : k < i := (Finset.mem_filter.mp hk).2
  have hkj : k < j := hki.trans hij
  rw [gaussFMat_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hki.ne),
    ite_eq_left_iff.mpr (fun h ↦ absurd hki h),
    gaussEMat_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hkj.ne),
    ite_eq_left_iff.mpr (fun h ↦ absurd hkj h)]

theorem gauss_entry_lower {N : ℕ} {M : Matrix (Fin N) (Fin N) (PowerSeries A)}
    (hM : IsUnitConstantMatrix M) {i j : Fin N} (hij : i < j) :
    M j i = gaussF M j i * gaussD M i +
      ∑ k ∈ Finset.univ.filter (· < i), gaussF M j k * gaussD M k * gaussE M k i := by
  have h := (gauss_entry_of_factorization (gaussFMat_isLowerTriangularUnipotent M)
    (gaussEMat_isUpperTriangularUnipotent M) (gauss_decomposition_eq hM)).2.2 i j hij
  rw [h, gaussFMat_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hij.ne),
    ite_eq_left_iff.mpr (fun h ↦ absurd hij h)]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hki : k < i := (Finset.mem_filter.mp hk).2
  have hkj : k < j := hki.trans hij
  rw [gaussFMat_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hkj.ne),
    ite_eq_left_iff.mpr (fun h ↦ absurd hkj h),
    gaussEMat_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hki.ne),
    ite_eq_left_iff.mpr (fun h ↦ absurd hki h)]

/-- Uniqueness of the Gauss decomposition `M = F * Matrix.diagonal d * E` over an arbitrary
associative ring `A`. -/
theorem gauss_decomposition_unique {N : ℕ} {M : Matrix (Fin N) (Fin N) (PowerSeries A)}
    (hM : IsUnitConstantMatrix M)
    {F E : Matrix (Fin N) (Fin N) (PowerSeries A)} {d : Fin N → PowerSeries A}
    (hF : F.IsLowerTriangularUnipotent) (hd : ∀ i : Fin N, IsUnit (d i))
    (hE : E.IsUpperTriangularUnipotent) (hfac : M = F * Matrix.diagonal d * E) :
    F = gaussFMat M ∧ d = gaussD M ∧ E = gaussEMat M :=
  gauss_unique_from_factorization N M F d E hM hF hd hE hfac

end GaussDecomposition

end Matrix
