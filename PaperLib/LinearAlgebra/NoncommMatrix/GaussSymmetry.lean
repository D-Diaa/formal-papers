/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.NoncommMatrix.PowerSeriesGauss

import Mathlib.Tactic.FinCases

/-!
# Quasideterminant Formulas, Functoriality, and Symmetries of Gauss Decomposition

This module establishes the Gelfand–Retakh quasideterminant formulas, ring-homomorphism
functoriality, transpose-opposite anti-automorphism symmetry, leading-block Schur-complement
shift invariance, and explicit noncommutative sharpness witnesses for the formal power series
Gauss decomposition `M = F * D * E` developed in
`PaperLib.LinearAlgebra.NoncommMatrix.PowerSeriesGauss`.

## Main declarations

* `Matrix.gaussD_eq_quasiDet`, `Matrix.gaussE_eq_quasiDet`, `Matrix.gaussF_eq_quasiDet`:
  Gelfand–Retakh quasideterminant formulas for the diagonal and triangular Gauss factors.
* `Matrix.ringHom_map_gaussD`, `Matrix.ringHom_map_gaussE`, `Matrix.ringHom_map_gaussF`:
  functoriality of Gauss factors under arbitrary ring homomorphisms `f : A →+* B`.
* `Matrix.transpose_map_op_gaussD`, `Matrix.transpose_map_op_gaussE`,
  `Matrix.transpose_map_op_gaussF`: transpose-opposite anti-automorphism symmetry.
* `Matrix.gaussD_blockShift`, `Matrix.gaussE_blockShift`, `Matrix.gaussF_blockShift`:
  leading-block Schur-complement shift invariance.
* `Matrix.exists_noncomm_powerSeriesGauss_witness`, `Matrix.not_isUnitConstantMatrix_swap`:
  explicit noncommutative `2 × 2` witness over `M_2(ℚ)` and swap-matrix counterexample.
-/

@[expose] public section

namespace Matrix

section QuasideterminantAndSymmetry

private lemma mul_diagonal_mul_apply {R : Type*} [Ring R] {N : ℕ}
    (F : Matrix (Fin N) (Fin N) R) (d : Fin N → R) (E : Matrix (Fin N) (Fin N) R) (i j : Fin N) :
    (F * Matrix.diagonal d * E) i j = ∑ k : Fin N, F i k * d k * E k j := by
  simp [Matrix.mul_apply, Matrix.diagonal]

variable {A : Type*} [Ring A]

/-- Diagonal Gauss factor `gaussD M i` expressed as the Gelfand–Retakh quasideterminant of the
leading `(i + 1) × (i + 1)` principal submatrix of `M` at index `(i, i)`. -/
theorem gaussD_eq_quasiDet {N : ℕ} {M : Matrix (Fin N) (Fin N) (PowerSeries A)}
    (hM : IsUnitConstantMatrix M) (i : Fin N) :
    gaussD M i =
      (M.leadingSubmatrix (i.val + 1) i.isLt).quasiDet
        ⟨i.val, Nat.lt_succ_self _⟩ ⟨i.val, Nat.lt_succ_self _⟩ := by
  let M₀ := M.leadingSubmatrix (i.val + 1) i.isLt
  have hminor : IsUnitConstantMatrix (M₀.minorSubmatrix (Fin.last i.val) (Fin.last i.val)) := by
    rw [minorSubmatrix_last_last_eq_leadingSubmatrix]
    exact isUnitConstantMatrix_leadingSubmatrix hM i.val (Nat.le_of_lt i.isLt)
  have h1 : M₀.minorSubmatrix (Fin.last i.val) (Fin.last i.val) *
      powerSeriesMatrixInv (M₀.minorSubmatrix (Fin.last i.val) (Fin.last i.val)) = 1 :=
    mul_powerSeriesMatrixInv hminor
  have h2 : powerSeriesMatrixInv (M₀.minorSubmatrix (Fin.last i.val) (Fin.last i.val)) *
      M₀.minorSubmatrix (Fin.last i.val) (Fin.last i.val) = 1 :=
    powerSeriesMatrixInv_mul hminor
  rw [gaussD_def, quasiDetWith_def]
  change M₀.quasiDetWith (Fin.last i.val) (Fin.last i.val)
    (powerSeriesMatrixInv (M₀.minorSubmatrix (Fin.last i.val) (Fin.last i.val))) =
    M₀.quasiDet ⟨i.val, Nat.lt_succ_self _⟩ ⟨i.val, Nat.lt_succ_self _⟩
  rw [show (⟨i.val, Nat.lt_succ_self _⟩ : Fin (i.val + 1)) = Fin.last i.val from rfl,
    quasiDet_eq_of_mul_eq_one M₀ (Fin.last i.val) (Fin.last i.val) _ h1 h2]
  rfl

/-- Upper-triangular Gauss entry `gaussE M i j` expressed via Gelfand–Retakh quasideterminants of
the `(i + 1) × (i + 1)` submatrix obtained from rows `0..i` and columns `0..i-1, j`. -/
theorem gaussE_eq_quasiDet {N : ℕ} {M : Matrix (Fin N) (Fin N) (PowerSeries A)}
    (hM : IsUnitConstantMatrix M) (i j : Fin N) :
    gaussE M i j =
      gaussDInv M i *
        (Matrix.of (fun r c : Fin (i.val + 1) ↦
          M (Fin.castLE i.isLt r)
            (if h : c.val < i.val then ⟨c.val, h.trans i.isLt⟩ else j))).quasiDet
          ⟨i.val, Nat.lt_succ_self _⟩ ⟨i.val, Nat.lt_succ_self _⟩ := by
  let A_ij : Matrix (Fin (i.val + 1)) (Fin (i.val + 1)) (PowerSeries A) :=
    Matrix.of (fun r c : Fin (i.val + 1) ↦
      M (Fin.castLE i.isLt r) (if h : c.val < i.val then ⟨c.val, h.trans i.isLt⟩ else j))
  have hminor_eq : A_ij.minorSubmatrix (Fin.last i.val) (Fin.last i.val) =
      (M.leadingSubmatrix (i.val + 1) i.isLt).minorSubmatrix (Fin.last i.val) (Fin.last i.val) := by
    refine Matrix.ext fun a b ↦ ?_
    simp only [A_ij, minorSubmatrix_apply, of_apply, Fin.succAbove_last, Fin.val_castSucc,
      b.isLt, ↓reduceDIte, leadingSubmatrix_apply]
    rfl
  have hminor : IsUnitConstantMatrix (A_ij.minorSubmatrix (Fin.last i.val) (Fin.last i.val)) := by
    rw [hminor_eq, minorSubmatrix_last_last_eq_leadingSubmatrix]
    exact isUnitConstantMatrix_leadingSubmatrix hM i.val (Nat.le_of_lt i.isLt)
  let B := powerSeriesMatrixInv (A_ij.minorSubmatrix (Fin.last i.val) (Fin.last i.val))
  rw [show (⟨i.val, Nat.lt_succ_self _⟩ : Fin (i.val + 1)) = Fin.last i.val from rfl,
    quasiDet_eq_of_mul_eq_one A_ij (Fin.last i.val) (Fin.last i.val) B
      (mul_powerSeriesMatrixInv hminor) (powerSeriesMatrixInv_mul hminor),
    gaussE_def]
  have hdiag : A_ij (Fin.last i.val) (Fin.last i.val) = M i j := by
    simp only [A_ij, of_apply, Fin.val_last, lt_irrefl, ↓reduceDIte]
    rfl
  have hrow : A_ij.deletedRow (Fin.last i.val) (Fin.last i.val) =
      (M.leadingSubmatrix (i.val + 1) i.isLt).deletedRow (Fin.last i.val) (Fin.last i.val) := by
    funext c
    simp only [A_ij, deletedRow_apply, of_apply, Fin.succAbove_last, Fin.val_castSucc, c.isLt,
      ↓reduceDIte, leadingSubmatrix_apply]
    rfl
  have hcol : A_ij.deletedCol (Fin.last i.val) (Fin.last i.val) =
      fun r : Fin i.val ↦ M (Fin.castLE i.isLt r.castSucc) j := by
    funext r
    simp [A_ij, deletedCol_apply, Fin.succAbove_last, Fin.val_last]
  have hB : B = powerSeriesMatrixInv
      ((M.leadingSubmatrix (i.val + 1) i.isLt).minorSubmatrix (Fin.last i.val) (Fin.last i.val)) :=
    congrArg powerSeriesMatrixInv hminor_eq
  rw [hdiag, hrow, hcol, hB]

/-- Lower-triangular Gauss entry `gaussF M j i` expressed via Gelfand–Retakh quasideterminants of
the `(i + 1) × (i + 1)` submatrix obtained from rows `0..i-1, j` and columns `0..i`. -/
theorem gaussF_eq_quasiDet {N : ℕ} {M : Matrix (Fin N) (Fin N) (PowerSeries A)}
    (hM : IsUnitConstantMatrix M) (i j : Fin N) :
    gaussF M j i =
      (Matrix.of (fun r c : Fin (i.val + 1) ↦
        M (if h : r.val < i.val then ⟨r.val, h.trans i.isLt⟩ else j)
          (Fin.castLE i.isLt c))).quasiDet
          ⟨i.val, Nat.lt_succ_self _⟩ ⟨i.val, Nat.lt_succ_self _⟩ *
        gaussDInv M i := by
  let A_ji : Matrix (Fin (i.val + 1)) (Fin (i.val + 1)) (PowerSeries A) :=
    Matrix.of (fun r c : Fin (i.val + 1) ↦
      M (if h : r.val < i.val then ⟨r.val, h.trans i.isLt⟩ else j) (Fin.castLE i.isLt c))
  have hminor_eq : A_ji.minorSubmatrix (Fin.last i.val) (Fin.last i.val) =
      (M.leadingSubmatrix (i.val + 1) i.isLt).minorSubmatrix (Fin.last i.val) (Fin.last i.val) := by
    refine Matrix.ext fun a b ↦ ?_
    simp only [A_ji, minorSubmatrix_apply, of_apply, Fin.succAbove_last, Fin.val_castSucc,
      a.isLt, ↓reduceDIte, leadingSubmatrix_apply]
    rfl
  have hminor : IsUnitConstantMatrix (A_ji.minorSubmatrix (Fin.last i.val) (Fin.last i.val)) := by
    rw [hminor_eq, minorSubmatrix_last_last_eq_leadingSubmatrix]
    exact isUnitConstantMatrix_leadingSubmatrix hM i.val (Nat.le_of_lt i.isLt)
  let B := powerSeriesMatrixInv (A_ji.minorSubmatrix (Fin.last i.val) (Fin.last i.val))
  rw [show (⟨i.val, Nat.lt_succ_self _⟩ : Fin (i.val + 1)) = Fin.last i.val from rfl,
    quasiDet_eq_of_mul_eq_one A_ji (Fin.last i.val) (Fin.last i.val) B
      (mul_powerSeriesMatrixInv hminor) (powerSeriesMatrixInv_mul hminor),
    gaussF_def]
  have hdiag : A_ji (Fin.last i.val) (Fin.last i.val) = M j i := by
    simp only [A_ji, of_apply, Fin.val_last, lt_irrefl, ↓reduceDIte]
    rfl
  have hrow : A_ji.deletedRow (Fin.last i.val) (Fin.last i.val) =
      fun c : Fin i.val ↦ M j (Fin.castLE i.isLt c.castSucc) := by
    funext c
    simp [A_ji, deletedRow_apply, Fin.succAbove_last, Fin.val_last]
  have hcol : A_ji.deletedCol (Fin.last i.val) (Fin.last i.val) =
      (M.leadingSubmatrix (i.val + 1) i.isLt).deletedCol (Fin.last i.val) (Fin.last i.val) := by
    funext r
    simp only [A_ji, deletedCol_apply, of_apply, Fin.succAbove_last, Fin.val_castSucc, r.isLt,
      ↓reduceDIte, leadingSubmatrix_apply]
    rfl
  have hB : B = powerSeriesMatrixInv
      ((M.leadingSubmatrix (i.val + 1) i.isLt).minorSubmatrix (Fin.last i.val) (Fin.last i.val)) :=
    congrArg powerSeriesMatrixInv hminor_eq
  rw [hdiag, hrow, hcol, hB]

private lemma ringHom_map_isUnitConstantMatrix {B : Type*} [Ring B] (f : A →+* B)
    {N : ℕ} {M : Matrix (Fin N) (Fin N) (PowerSeries A)} (hM : IsUnitConstantMatrix M) :
    IsUnitConstantMatrix ((PowerSeries.map f).mapMatrix M) := by
  intro i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply, hM i j]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

private lemma ringHom_map_isLowerTriangularUnipotent {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    {N : ℕ} {F : Matrix (Fin N) (Fin N) R} (hF : F.IsLowerTriangularUnipotent) :
    (f.mapMatrix F).IsLowerTriangularUnipotent := by
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · simp [hF.1 i j hij]
  · simp [hF.2 i]

private lemma ringHom_map_isUpperTriangularUnipotent {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    {N : ℕ} {E : Matrix (Fin N) (Fin N) R} (hE : E.IsUpperTriangularUnipotent) :
    (f.mapMatrix E).IsUpperTriangularUnipotent := by
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · simp [hE.1 i j hij]
  · simp [hE.2 i]

private lemma ringHom_map_gaussFactors {B : Type*} [Ring B] (f : A →+* B)
    {N : ℕ} {M : Matrix (Fin N) (Fin N) (PowerSeries A)} (hM : IsUnitConstantMatrix M) :
    (PowerSeries.map f).mapMatrix (gaussFMat M) = gaussFMat ((PowerSeries.map f).mapMatrix M) ∧
    (fun i ↦ PowerSeries.map f (gaussD M i)) = gaussD ((PowerSeries.map f).mapMatrix M) ∧
    (PowerSeries.map f).mapMatrix (gaussEMat M) = gaussEMat ((PowerSeries.map f).mapMatrix M) := by
  have hfac := congrArg (PowerSeries.map f).mapMatrix (gauss_decomposition_eq hM)
  rw [map_mul, map_mul] at hfac
  have hdiag : (PowerSeries.map f).mapMatrix (gaussDMat M) =
      Matrix.diagonal (fun i ↦ PowerSeries.map f (gaussD M i)) := by
    refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij; simp [gaussDMat_apply]
    · simp [gaussDMat_apply, hij]
  rw [hdiag] at hfac
  have hd_unit : ∀ i : Fin N, IsUnit (PowerSeries.map f (gaussD M i)) :=
    fun i ↦ RingHom.isUnit_map (PowerSeries.map f)
      (PowerSeries.isUnit_iff_constantCoeff.mpr ⟨1, (gaussD_constantCoeff hM i).symm⟩)
  exact gauss_decomposition_unique (ringHom_map_isUnitConstantMatrix f hM)
    (ringHom_map_isLowerTriangularUnipotent (PowerSeries.map f)
      (gaussFMat_isLowerTriangularUnipotent M))
    hd_unit
    (ringHom_map_isUpperTriangularUnipotent (PowerSeries.map f)
      (gaussEMat_isUpperTriangularUnipotent M))
    hfac

/-- Functoriality of `gaussD` under ring homomorphisms `f : A →+* B`. -/
theorem ringHom_map_gaussD {B : Type*} [Ring B] (f : A →+* B)
    {N : ℕ} {M : Matrix (Fin N) (Fin N) (PowerSeries A)} (hM : IsUnitConstantMatrix M) (i : Fin N) :
    PowerSeries.map f (gaussD M i) = gaussD ((PowerSeries.map f).mapMatrix M) i :=
  congrFun (ringHom_map_gaussFactors f hM).2.1 i

/-- Functoriality of `gaussE` under ring homomorphisms `f : A →+* B`. -/
theorem ringHom_map_gaussE {B : Type*} [Ring B] (f : A →+* B)
    {N : ℕ} {M : Matrix (Fin N) (Fin N) (PowerSeries A)} (hM : IsUnitConstantMatrix M)
    {i j : Fin N} (hij : i < j) :
    PowerSeries.map f (gaussE M i j) = gaussE ((PowerSeries.map f).mapMatrix M) i j := by
  have h := congrFun (congrFun (ringHom_map_gaussFactors f hM).2.2 i) j
  simpa [gaussEMat_apply, hij.ne, hij] using h

/-- Functoriality of `gaussF` under ring homomorphisms `f : A →+* B`. -/
theorem ringHom_map_gaussF {B : Type*} [Ring B] (f : A →+* B)
    {N : ℕ} {M : Matrix (Fin N) (Fin N) (PowerSeries A)} (hM : IsUnitConstantMatrix M)
    {i j : Fin N} (hij : i < j) :
    PowerSeries.map f (gaussF M j i) = gaussF ((PowerSeries.map f).mapMatrix M) j i := by
  have h := congrFun (congrFun (ringHom_map_gaussFactors f hM).1 j) i
  simpa [gaussFMat_apply, hij.ne', hij] using h

private noncomputable def powerSeriesOpRingEquiv :
    (PowerSeries A)ᵐᵒᵖ ≃+* PowerSeries Aᵐᵒᵖ where
  toFun p := PowerSeries.mk fun k ↦ MulOpposite.op (PowerSeries.coeff k (MulOpposite.unop p))
  invFun q := MulOpposite.op (PowerSeries.mk fun k ↦ MulOpposite.unop (PowerSeries.coeff k q))
  left_inv p := by
    apply MulOpposite.unop_injective
    ext k
    simp
  right_inv q := by
    ext k
    simp
  map_mul' p₁ p₂ := by
    ext k
    simp only [PowerSeries.coeff_mul, PowerSeries.coeff_mk, MulOpposite.unop_mul]
    rw [← MulOpposite.opAddEquiv_apply, map_sum]
    refine Finset.sum_bij (fun x _ ↦ Prod.swap x)
      (fun x hx ↦ Finset.mem_antidiagonal.mpr
        (by rw [add_comm]; exact Finset.mem_antidiagonal.mp hx))
      (fun _ _ _ _ h ↦ Prod.swap_injective h)
      (fun x hx ↦ ⟨Prod.swap x,
        Finset.mem_antidiagonal.mpr (by rw [add_comm]; exact Finset.mem_antidiagonal.mp hx),
        Prod.swap_swap x⟩)
      (fun x _ ↦ by simp [MulOpposite.op_mul])
  map_add' p₁ p₂ := by
    ext k
    simp

private lemma transpose_map_op_gaussFactors {N : ℕ}
    {M : Matrix (Fin N) (Fin N) (PowerSeries A)} (hM : IsUnitConstantMatrix M) :
    let e := powerSeriesOpRingEquiv (A := A)
    let Mop : Matrix (Fin N) (Fin N) (PowerSeries Aᵐᵒᵖ) :=
      Mᵀ.map (fun x ↦ e (MulOpposite.op x))
    Mop.IsUnitConstantMatrix ∧
    (gaussEMat M)ᵀ.map (fun x ↦ e (MulOpposite.op x)) = gaussFMat Mop ∧
    (fun i ↦ e (MulOpposite.op (gaussD M i))) = gaussD Mop ∧
    (gaussFMat M)ᵀ.map (fun x ↦ e (MulOpposite.op x)) = gaussEMat Mop := by
  let e := powerSeriesOpRingEquiv (A := A)
  let Mop : Matrix (Fin N) (Fin N) (PowerSeries Aᵐᵒᵖ) :=
    Mᵀ.map (fun x ↦ e (MulOpposite.op x))
  have hMop : IsUnitConstantMatrix Mop := by
    intro i j
    simp only [Mop, Matrix.map_apply, transpose_apply,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      e, powerSeriesOpRingEquiv, RingEquiv.coe_mk, Equiv.coe_fn_mk, PowerSeries.coeff_mk,
      MulOpposite.unop_op]
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hM j i]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  let Fop : Matrix (Fin N) (Fin N) (PowerSeries Aᵐᵒᵖ) :=
    (gaussEMat M)ᵀ.map (fun x ↦ e (MulOpposite.op x))
  let Eop : Matrix (Fin N) (Fin N) (PowerSeries Aᵐᵒᵖ) :=
    (gaussFMat M)ᵀ.map (fun x ↦ e (MulOpposite.op x))
  let dop : Fin N → PowerSeries Aᵐᵒᵖ := fun i ↦ e (MulOpposite.op (gaussD M i))
  have hFop : Fop.IsLowerTriangularUnipotent := by
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · simp only [Fop, Matrix.map_apply, transpose_apply, gaussEMat_apply,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hij.ne'),
        ite_eq_right_iff.mpr (fun h ↦ absurd (hij.trans h) (lt_irrefl _)),
        MulOpposite.op_zero, map_zero]
    · simp [Fop]
  have hEop : Eop.IsUpperTriangularUnipotent := by
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · simp only [Eop, Matrix.map_apply, transpose_apply, gaussFMat_apply,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hij.ne),
        ite_eq_right_iff.mpr (fun h ↦ absurd (hij.trans h) (lt_irrefl _)),
        MulOpposite.op_zero, map_zero]
    · simp [Eop]
  have hdop_unit : ∀ i : Fin N, IsUnit (dop i) := fun i ↦ by
    have hu := PowerSeries.isUnit_iff_constantCoeff.mpr ⟨1, (gaussD_constantCoeff hM i).symm⟩
    exact RingHom.isUnit_map e.toRingHom hu.op
  have hfac : Mop = Fop * Matrix.diagonal dop * Eop := by
    refine Matrix.ext fun i j ↦ ?_
    have hij := congrFun (congrFun (gauss_decomposition_eq hM) j) i
    rw [gaussDMat_def, mul_diagonal_mul_apply] at hij
    rw [mul_diagonal_mul_apply]
    simp only [Mop, Matrix.map_apply, transpose_apply, hij, Fop, dop, Eop]
    rw [← MulOpposite.opAddEquiv_apply, map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [MulOpposite.opAddEquiv_apply, MulOpposite.op_mul, map_mul, mul_assoc]
  obtain ⟨h1, h2, h3⟩ := gauss_decomposition_unique hMop hFop hdop_unit hEop hfac
  exact ⟨hMop, h1, h2, h3⟩

/-- Transpose-opposite symmetry for `gaussD`: transposing `M` and reversing multiplication in `Aᵐᵒᵖ`
preserves the diagonal Gauss entries `gaussD`. -/
theorem transpose_map_op_gaussD {N : ℕ} {M : Matrix (Fin N) (Fin N) (PowerSeries A)}
    (hM : IsUnitConstantMatrix M) (i : Fin N) :
    PowerSeries.mk (fun k ↦ MulOpposite.op (PowerSeries.coeff k (gaussD M i))) =
      gaussD (Mᵀ.map fun x ↦ PowerSeries.mk (fun k ↦ MulOpposite.op (PowerSeries.coeff k x))) i :=
  congrFun (transpose_map_op_gaussFactors hM).2.2.1 i

/-- Transpose-opposite anti-homomorphism swapping `gaussE` and `gaussF`:
`(gaussE M i j)ᵒᵖ = gaussF (Mᵀᵒᵖ) j i` for `i < j`. -/
theorem transpose_map_op_gaussE {N : ℕ} {M : Matrix (Fin N) (Fin N) (PowerSeries A)}
    (hM : IsUnitConstantMatrix M) {i j : Fin N} (hij : i < j) :
    PowerSeries.mk (fun k ↦ MulOpposite.op (PowerSeries.coeff k (gaussE M i j))) =
      gaussF
        (Mᵀ.map fun x ↦ PowerSeries.mk (fun k ↦ MulOpposite.op (PowerSeries.coeff k x))) j i := by
  have h := congrFun (congrFun (transpose_map_op_gaussFactors hM).2.1 j) i
  dsimp only [powerSeriesOpRingEquiv, RingEquiv.coe_mk, Equiv.coe_fn_mk,
    MulOpposite.unop_op] at h
  simp only [gaussFMat_apply, ite_eq_right_iff.mpr (fun heq ↦ absurd heq hij.ne'),
    ite_eq_left_iff.mpr (fun hlt ↦ absurd hij hlt)] at h
  have he : (gaussEMat M)ᵀ.map
      (fun x ↦ PowerSeries.mk fun k ↦ MulOpposite.op (PowerSeries.coeff k x)) j i =
      PowerSeries.mk (fun k ↦ MulOpposite.op (PowerSeries.coeff k (gaussE M i j))) := by
    simp [gaussEMat_apply, hij.ne, hij]
  exact he.symm.trans h

/-- Transpose-opposite anti-homomorphism swapping `gaussF` and `gaussE`:
`(gaussF M j i)ᵒᵖ = gaussE (Mᵀᵒᵖ) i j` for `i < j`. -/
theorem transpose_map_op_gaussF {N : ℕ} {M : Matrix (Fin N) (Fin N) (PowerSeries A)}
    (hM : IsUnitConstantMatrix M) {i j : Fin N} (hij : i < j) :
    PowerSeries.mk (fun k ↦ MulOpposite.op (PowerSeries.coeff k (gaussF M j i))) =
      gaussE
        (Mᵀ.map fun x ↦ PowerSeries.mk (fun k ↦ MulOpposite.op (PowerSeries.coeff k x))) i j := by
  have h := congrFun (congrFun (transpose_map_op_gaussFactors hM).2.2.2 i) j
  dsimp only [powerSeriesOpRingEquiv, RingEquiv.coe_mk, Equiv.coe_fn_mk,
    MulOpposite.unop_op] at h
  simp only [gaussEMat_apply, ite_eq_right_iff.mpr (fun heq ↦ absurd heq hij.ne),
    ite_eq_left_iff.mpr (fun hlt ↦ absurd hij hlt)] at h
  have hf : (gaussFMat M)ᵀ.map
      (fun x ↦ PowerSeries.mk fun k ↦ MulOpposite.op (PowerSeries.coeff k x)) i j =
      PowerSeries.mk (fun k ↦ MulOpposite.op (PowerSeries.coeff k (gaussF M j i))) := by
    simp [gaussFMat_apply, hij.ne', hij]
  exact hf.symm.trans h

private lemma blockShift_gaussFactors {m k : ℕ}
    {M₁₁ : Matrix (Fin m) (Fin m) (PowerSeries A)}
    {M₁₂ : Matrix (Fin m) (Fin k) (PowerSeries A)}
    {M₂₁ : Matrix (Fin k) (Fin m) (PowerSeries A)}
    {M₂₂ : Matrix (Fin k) (Fin k) (PowerSeries A)}
    (hM₁₁ : IsUnitConstantMatrix M₁₁)
    (hM₁₂ : ∀ i : Fin m, ∀ j : Fin k, PowerSeries.constantCoeff (M₁₂ i j) = 0)
    (hM₂₁ : ∀ i : Fin k, ∀ j : Fin m, PowerSeries.constantCoeff (M₂₁ i j) = 0)
    (hM₂₂ : IsUnitConstantMatrix M₂₂) :
    let M : Matrix (Fin (m + k)) (Fin (m + k)) (PowerSeries A) :=
      (Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂).reindex finSumFinEquiv finSumFinEquiv
    let S : Matrix (Fin k) (Fin k) (PowerSeries A) :=
      M₂₂ - M₂₁ * powerSeriesMatrixInv M₁₁ * M₁₂
    IsUnitConstantMatrix M ∧
    IsUnitConstantMatrix S ∧
    (∀ i : Fin k, gaussD M (Fin.natAdd m i) = gaussD S i) ∧
    (∀ i j : Fin k, i < j → gaussE M (Fin.natAdd m i) (Fin.natAdd m j) = gaussE S i j) ∧
    (∀ i j : Fin k, i < j → gaussF M (Fin.natAdd m j) (Fin.natAdd m i) = gaussF S j i) := by
  let M : Matrix (Fin (m + k)) (Fin (m + k)) (PowerSeries A) :=
    (Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂).reindex finSumFinEquiv finSumFinEquiv
  let B₁₁ : Matrix (Fin m) (Fin m) (PowerSeries A) := powerSeriesMatrixInv M₁₁
  let S : Matrix (Fin k) (Fin k) (PowerSeries A) := M₂₂ - M₂₁ * B₁₁ * M₁₂
  have hM : IsUnitConstantMatrix M := by
    intro a b
    obtain ⟨sa, rfl⟩ := finSumFinEquiv.surjective a
    obtain ⟨sb, rfl⟩ := finSumFinEquiv.surjective b
    rcases sa with ia | ja <;> rcases sb with ib | jb
    · simp only [M, Matrix.reindex_apply, Matrix.submatrix_apply, finSumFinEquiv.symm_apply_apply,
        fromBlocks_apply₁₁, hM₁₁ ia ib, EmbeddingLike.apply_eq_iff_eq, Sum.inl.injEq]
    · simp only [M, Matrix.reindex_apply, Matrix.submatrix_apply, finSumFinEquiv.symm_apply_apply,
        fromBlocks_apply₁₂, hM₁₂ ia jb, EmbeddingLike.apply_eq_iff_eq, reduceCtorEq, ↓reduceIte]
    · simp only [M, Matrix.reindex_apply, Matrix.submatrix_apply, finSumFinEquiv.symm_apply_apply,
        fromBlocks_apply₂₁, hM₂₁ ja ib, EmbeddingLike.apply_eq_iff_eq, reduceCtorEq, ↓reduceIte]
    · simp only [M, Matrix.reindex_apply, Matrix.submatrix_apply, finSumFinEquiv.symm_apply_apply,
        fromBlocks_apply₂₂, hM₂₂ ja jb, EmbeddingLike.apply_eq_iff_eq, Sum.inr.injEq]
  have hS : IsUnitConstantMatrix S := by
    intro i j
    simp only [S, Matrix.sub_apply, map_sub, Matrix.mul_apply, map_sum, map_mul]
    have hzero : (∑ x : Fin m, (∑ y : Fin m,
        PowerSeries.constantCoeff (M₂₁ i y) * PowerSeries.constantCoeff (B₁₁ y x)) *
        PowerSeries.constantCoeff (M₁₂ x j)) = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      rw [hM₁₂ x j, mul_zero]
    rw [hzero, sub_zero, hM₂₂ i j]
  let F₁₁Inv := (isUnit_of_isLowerTriangularUnipotent (gaussFMat M₁₁)
    (gaussFMat_isLowerTriangularUnipotent M₁₁)).choose
  have hF₁₁_inv : gaussFMat M₁₁ * F₁₁Inv = 1 :=
    (isUnit_of_isLowerTriangularUnipotent (gaussFMat M₁₁)
      (gaussFMat_isLowerTriangularUnipotent M₁₁)).choose_spec.2.1
  have hF₁₁_inv' : F₁₁Inv * gaussFMat M₁₁ = 1 :=
    (isUnit_of_isLowerTriangularUnipotent (gaussFMat M₁₁)
      (gaussFMat_isLowerTriangularUnipotent M₁₁)).choose_spec.2.2
  let E₁₁Inv := (isUnit_of_isUpperTriangularUnipotent (gaussEMat M₁₁)
    (gaussEMat_isUpperTriangularUnipotent M₁₁)).choose
  have hE₁₁_inv : gaussEMat M₁₁ * E₁₁Inv = 1 :=
    (isUnit_of_isUpperTriangularUnipotent (gaussEMat M₁₁)
      (gaussEMat_isUpperTriangularUnipotent M₁₁)).choose_spec.2.1
  have hE₁₁_inv' : E₁₁Inv * gaussEMat M₁₁ = 1 :=
    (isUnit_of_isUpperTriangularUnipotent (gaussEMat M₁₁)
      (gaussEMat_isUpperTriangularUnipotent M₁₁)).choose_spec.2.2
  let D₁₁Inv : Matrix (Fin m) (Fin m) (PowerSeries A) := Matrix.diagonal (gaussDInv M₁₁)
  have hD₁₁_inv : gaussDMat M₁₁ * D₁₁Inv = 1 := by
    refine Matrix.ext fun a b ↦ ?_
    simp only [gaussDMat_def, D₁₁Inv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    by_cases hab : a = b
    · subst hab; simp [gaussD_mul_gaussDInv hM₁₁ a]
    · simp [hab]
  have hD₁₁_inv' : D₁₁Inv * gaussDMat M₁₁ = 1 := by
    refine Matrix.ext fun a b ↦ ?_
    simp only [gaussDMat_def, D₁₁Inv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    by_cases hab : a = b
    · subst hab; simp [gaussDInv_mul_gaussD hM₁₁ a]
    · simp [hab]
  have hB₁₁_eq : B₁₁ = E₁₁Inv * D₁₁Inv * F₁₁Inv := by
    have hprod : (E₁₁Inv * D₁₁Inv * F₁₁Inv) * M₁₁ = 1 := by
      rw [gauss_decomposition_eq hM₁₁]
      calc (E₁₁Inv * D₁₁Inv * F₁₁Inv) * (gaussFMat M₁₁ * gaussDMat M₁₁ * gaussEMat M₁₁)
          = E₁₁Inv * D₁₁Inv * (F₁₁Inv * gaussFMat M₁₁) * gaussDMat M₁₁ * gaussEMat M₁₁ := by
            simp only [Matrix.mul_assoc]
        _ = E₁₁Inv * (D₁₁Inv * gaussDMat M₁₁) * gaussEMat M₁₁ := by
            rw [hF₁₁_inv', Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hD₁₁_inv', Matrix.mul_one, hE₁₁_inv']
    calc B₁₁ = 1 * B₁₁ := (Matrix.one_mul _).symm
      _ = ((E₁₁Inv * D₁₁Inv * F₁₁Inv) * M₁₁) * B₁₁ := by rw [hprod]
      _ = (E₁₁Inv * D₁₁Inv * F₁₁Inv) * (M₁₁ * B₁₁) := Matrix.mul_assoc _ _ _
      _ = E₁₁Inv * D₁₁Inv * F₁₁Inv := by rw [mul_powerSeriesMatrixInv hM₁₁, Matrix.mul_one]
  let F_blk : Matrix (Fin (m + k)) (Fin (m + k)) (PowerSeries A) :=
    (Matrix.fromBlocks (gaussFMat M₁₁) 0 (M₂₁ * E₁₁Inv * D₁₁Inv) (gaussFMat S)).reindex
      finSumFinEquiv finSumFinEquiv
  let d_blk : Fin (m + k) → PowerSeries A :=
    Sum.elim (gaussD M₁₁) (gaussD S) ∘ finSumFinEquiv.symm
  let E_blk : Matrix (Fin (m + k)) (Fin (m + k)) (PowerSeries A) :=
    (Matrix.fromBlocks (gaussEMat M₁₁) (D₁₁Inv * F₁₁Inv * M₁₂) 0 (gaussEMat S)).reindex
      finSumFinEquiv finSumFinEquiv
  have hF_blk : F_blk.IsLowerTriangularUnipotent := by
    refine ⟨fun a b hab ↦ ?_, fun a ↦ ?_⟩
    · obtain ⟨sa, rfl⟩ := finSumFinEquiv.surjective a
      obtain ⟨sb, rfl⟩ := finSumFinEquiv.surjective b
      rcases sa with ia | ja <;> rcases sb with ib | jb
      · simp only [Fin.lt_def, finSumFinEquiv_apply_left, Fin.val_castAdd] at hab
        have hij : ia < ib := Fin.lt_def.mpr hab
        simp only [F_blk, Matrix.reindex_apply, Matrix.submatrix_apply,
          finSumFinEquiv.symm_apply_apply, fromBlocks_apply₁₁,
          (gaussFMat_isLowerTriangularUnipotent M₁₁).1 ia ib hij]
      · simp only [F_blk, Matrix.reindex_apply, Matrix.submatrix_apply,
          finSumFinEquiv.symm_apply_apply, fromBlocks_apply₁₂, Matrix.zero_apply]
      · simp only [Fin.lt_def, finSumFinEquiv_apply_right, finSumFinEquiv_apply_left,
          Fin.val_natAdd, Fin.val_castAdd] at hab
        omega
      · simp only [Fin.lt_def, finSumFinEquiv_apply_right, Fin.val_natAdd] at hab
        have hij : ja < jb := Fin.lt_def.mpr (Nat.lt_of_add_lt_add_left hab)
        simp only [F_blk, Matrix.reindex_apply, Matrix.submatrix_apply,
          finSumFinEquiv.symm_apply_apply, fromBlocks_apply₂₂,
          (gaussFMat_isLowerTriangularUnipotent S).1 ja jb hij]
    · obtain ⟨sa, rfl⟩ := finSumFinEquiv.surjective a
      rcases sa with ia | ja
      · simp only [F_blk, Matrix.reindex_apply, Matrix.submatrix_apply,
          finSumFinEquiv.symm_apply_apply, fromBlocks_apply₁₁,
          (gaussFMat_isLowerTriangularUnipotent M₁₁).2 ia]
      · simp only [F_blk, Matrix.reindex_apply, Matrix.submatrix_apply,
          finSumFinEquiv.symm_apply_apply, fromBlocks_apply₂₂,
          (gaussFMat_isLowerTriangularUnipotent S).2 ja]
  have hE_blk : E_blk.IsUpperTriangularUnipotent := by
    refine ⟨fun a b hab ↦ ?_, fun a ↦ ?_⟩
    · obtain ⟨sa, rfl⟩ := finSumFinEquiv.surjective a
      obtain ⟨sb, rfl⟩ := finSumFinEquiv.surjective b
      rcases sa with ia | ja <;> rcases sb with ib | jb
      · simp only [Fin.lt_def, finSumFinEquiv_apply_left, Fin.val_castAdd] at hab
        have hij : ib < ia := Fin.lt_def.mpr hab
        simp only [E_blk, Matrix.reindex_apply, Matrix.submatrix_apply,
          finSumFinEquiv.symm_apply_apply, fromBlocks_apply₁₁,
          (gaussEMat_isUpperTriangularUnipotent M₁₁).1 ia ib hij]
      · simp only [Fin.lt_def, finSumFinEquiv_apply_right, finSumFinEquiv_apply_left,
          Fin.val_natAdd, Fin.val_castAdd] at hab
        omega
      · simp only [E_blk, Matrix.reindex_apply, Matrix.submatrix_apply,
          finSumFinEquiv.symm_apply_apply, fromBlocks_apply₂₁, Matrix.zero_apply]
      · simp only [Fin.lt_def, finSumFinEquiv_apply_right, Fin.val_natAdd] at hab
        have hij : jb < ja := Fin.lt_def.mpr (Nat.lt_of_add_lt_add_left hab)
        simp only [E_blk, Matrix.reindex_apply, Matrix.submatrix_apply,
          finSumFinEquiv.symm_apply_apply, fromBlocks_apply₂₂,
          (gaussEMat_isUpperTriangularUnipotent S).1 ja jb hij]
    · obtain ⟨sa, rfl⟩ := finSumFinEquiv.surjective a
      rcases sa with ia | ja
      · simp only [E_blk, Matrix.reindex_apply, Matrix.submatrix_apply,
          finSumFinEquiv.symm_apply_apply, fromBlocks_apply₁₁,
          (gaussEMat_isUpperTriangularUnipotent M₁₁).2 ia]
      · simp only [E_blk, Matrix.reindex_apply, Matrix.submatrix_apply,
          finSumFinEquiv.symm_apply_apply, fromBlocks_apply₂₂,
          (gaussEMat_isUpperTriangularUnipotent S).2 ja]
  have hd_unit : ∀ a : Fin (m + k), IsUnit (d_blk a) := by
    intro a
    obtain ⟨sa, rfl⟩ := finSumFinEquiv.surjective a
    rcases sa with ia | ja
    · simp only [d_blk, Function.comp_apply, finSumFinEquiv.symm_apply_apply, Sum.elim_inl]
      exact PowerSeries.isUnit_iff_constantCoeff.mpr ⟨1, (gaussD_constantCoeff hM₁₁ ia).symm⟩
    · simp only [d_blk, Function.comp_apply, finSumFinEquiv.symm_apply_apply, Sum.elim_inr]
      exact PowerSeries.isUnit_iff_constantCoeff.mpr ⟨1, (gaussD_constantCoeff hS ja).symm⟩
  have hfac : M = F_blk * Matrix.diagonal d_blk * E_blk := by
    have hdiag_blk : Matrix.diagonal d_blk =
        (Matrix.fromBlocks (gaussDMat M₁₁) 0 0 (gaussDMat S)).reindex
          finSumFinEquiv finSumFinEquiv := by
      refine Matrix.ext fun a b ↦ ?_
      obtain ⟨sa, rfl⟩ := finSumFinEquiv.surjective a
      obtain ⟨sb, rfl⟩ := finSumFinEquiv.surjective b
      rcases sa with ia | ja <;> rcases sb with ib | jb
      · simp [d_blk, Matrix.diagonal_apply, gaussDMat_apply]
      · rw [Matrix.diagonal_apply_ne _ (fun h ↦ by cases finSumFinEquiv.injective h)]
        simp
      · rw [Matrix.diagonal_apply_ne _ (fun h ↦ by cases finSumFinEquiv.injective h)]
        simp
      · simp [d_blk, Matrix.diagonal_apply, gaussDMat_apply]
    rw [hdiag_blk]
    have hmul_blk : (fromBlocks (gaussFMat M₁₁) 0 (M₂₁ * E₁₁Inv * D₁₁Inv) (gaussFMat S) *
        fromBlocks (gaussDMat M₁₁) 0 0 (gaussDMat S)) *
        fromBlocks (gaussEMat M₁₁) (D₁₁Inv * F₁₁Inv * M₁₂) 0 (gaussEMat S) =
        fromBlocks M₁₁ M₁₂ M₂₁ M₂₂ := by
      rw [fromBlocks_multiply, fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
      have h11 : gaussFMat M₁₁ * gaussDMat M₁₁ * gaussEMat M₁₁ = M₁₁ :=
        (gauss_decomposition_eq hM₁₁).symm
      have h12 : gaussFMat M₁₁ * gaussDMat M₁₁ * (D₁₁Inv * F₁₁Inv * M₁₂) = M₁₂ := by
        calc gaussFMat M₁₁ * gaussDMat M₁₁ * (D₁₁Inv * F₁₁Inv * M₁₂)
            = gaussFMat M₁₁ * (gaussDMat M₁₁ * D₁₁Inv) * F₁₁Inv * M₁₂ := by
              simp only [Matrix.mul_assoc]
          _ = (gaussFMat M₁₁ * F₁₁Inv) * M₁₂ := by rw [hD₁₁_inv, Matrix.mul_one]
          _ = M₁₂ := by rw [hF₁₁_inv, Matrix.one_mul]
      have h21 : (M₂₁ * E₁₁Inv * D₁₁Inv) * gaussDMat M₁₁ * gaussEMat M₁₁ = M₂₁ := by
        calc (M₂₁ * E₁₁Inv * D₁₁Inv) * gaussDMat M₁₁ * gaussEMat M₁₁
            = M₂₁ * E₁₁Inv * (D₁₁Inv * gaussDMat M₁₁) * gaussEMat M₁₁ := by
              simp only [Matrix.mul_assoc]
          _ = M₂₁ * (E₁₁Inv * gaussEMat M₁₁) := by
              rw [hD₁₁_inv', Matrix.mul_one, Matrix.mul_assoc]
          _ = M₂₁ := by rw [hE₁₁_inv', Matrix.mul_one]
      have h22 : (M₂₁ * E₁₁Inv * D₁₁Inv) * gaussDMat M₁₁ * (D₁₁Inv * F₁₁Inv * M₁₂) +
          gaussFMat S * gaussDMat S * gaussEMat S = M₂₂ := by
        have hschur : (M₂₁ * E₁₁Inv * D₁₁Inv) * gaussDMat M₁₁ * (D₁₁Inv * F₁₁Inv * M₁₂) =
            M₂₁ * B₁₁ * M₁₂ := by
          calc (M₂₁ * E₁₁Inv * D₁₁Inv) * gaussDMat M₁₁ * (D₁₁Inv * F₁₁Inv * M₁₂)
              = M₂₁ * E₁₁Inv * (D₁₁Inv * gaussDMat M₁₁) * D₁₁Inv * F₁₁Inv * M₁₂ := by
                simp only [Matrix.mul_assoc]
            _ = M₂₁ * (E₁₁Inv * D₁₁Inv * F₁₁Inv) * M₁₂ := by
                rw [hD₁₁_inv', Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = M₂₁ * B₁₁ * M₁₂ := by rw [hB₁₁_eq]
        rw [hschur, ← gauss_decomposition_eq hS]
        simp [S]
      rw [h11, h12, h21, h22]
    calc M = (fromBlocks M₁₁ M₁₂ M₂₁ M₂₂).reindex finSumFinEquiv finSumFinEquiv := rfl
      _ = ((fromBlocks (gaussFMat M₁₁) 0 (M₂₁ * E₁₁Inv * D₁₁Inv) (gaussFMat S) *
            fromBlocks (gaussDMat M₁₁) 0 0 (gaussDMat S)) *
            fromBlocks (gaussEMat M₁₁) (D₁₁Inv * F₁₁Inv * M₁₂) 0 (gaussEMat S)).reindex
            finSumFinEquiv finSumFinEquiv := by rw [hmul_blk]
      _ = F_blk * (fromBlocks (gaussDMat M₁₁) 0 0 (gaussDMat S)).reindex
            finSumFinEquiv finSumFinEquiv * E_blk := by
          simp only [F_blk, E_blk, reindex_apply]
          rw [Matrix.submatrix_mul _ _ _ finSumFinEquiv.symm _ finSumFinEquiv.symm.bijective,
            Matrix.submatrix_mul _ _ _ finSumFinEquiv.symm _ finSumFinEquiv.symm.bijective]
  obtain ⟨hF_eq, hd_eq, hE_eq⟩ := gauss_decomposition_unique hM hF_blk hd_unit hE_blk hfac
  refine ⟨hM, hS, fun i ↦ ?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
  · have h := congrFun hd_eq (Fin.natAdd m i)
    have h' : d_blk (Fin.natAdd m i) = gaussD S i := by
      simp [d_blk]
    exact h.symm.trans h'
  · have h := congrFun (congrFun hE_eq (Fin.natAdd m i)) (Fin.natAdd m j)
    have hij' : Fin.natAdd m i < Fin.natAdd m j :=
      Fin.lt_def.mpr (Nat.add_lt_add_left hij m)
    have h1 : E_blk (Fin.natAdd m i) (Fin.natAdd m j) = gaussE S i j := by
      simp [E_blk, gaussEMat_apply, hij.ne, hij]
    have h2 : gaussEMat M (Fin.natAdd m i) (Fin.natAdd m j) =
        gaussE M (Fin.natAdd m i) (Fin.natAdd m j) := by
      simp [gaussEMat_apply, hij'.ne, hij']
    exact (h2.symm.trans h.symm).trans h1
  · have h := congrFun (congrFun hF_eq (Fin.natAdd m j)) (Fin.natAdd m i)
    have hij' : Fin.natAdd m i < Fin.natAdd m j :=
      Fin.lt_def.mpr (Nat.add_lt_add_left hij m)
    have h1 : F_blk (Fin.natAdd m j) (Fin.natAdd m i) = gaussF S j i := by
      simp [F_blk, gaussFMat_apply, hij.ne', hij]
    have h2 : gaussFMat M (Fin.natAdd m j) (Fin.natAdd m i) =
        gaussF M (Fin.natAdd m j) (Fin.natAdd m i) := by
      simp [gaussFMat_apply, hij'.ne', hij']
    exact (h2.symm.trans h.symm).trans h1

/-- Leading-block Schur-complement shift invariance for `gaussD`: in a `(m + k) × (m + k)`
block matrix `M = [[M₁₁, M₁₂], [M₂₁, M₂₂]]` congruent to `I` modulo `X`, the diagonal Gauss
entries `gaussD M (m + i)` equal `gaussD S i` on the Schur complement
`S = M₂₂ - M₂₁ * M₁₁⁻¹ * M₁₂`. -/
theorem gaussD_blockShift {m k : ℕ}
    {M₁₁ : Matrix (Fin m) (Fin m) (PowerSeries A)}
    {M₁₂ : Matrix (Fin m) (Fin k) (PowerSeries A)}
    {M₂₁ : Matrix (Fin k) (Fin m) (PowerSeries A)}
    {M₂₂ : Matrix (Fin k) (Fin k) (PowerSeries A)}
    (hM₁₁ : IsUnitConstantMatrix M₁₁)
    (hM₁₂ : ∀ i : Fin m, ∀ j : Fin k, PowerSeries.constantCoeff (M₁₂ i j) = 0)
    (hM₂₁ : ∀ i : Fin k, ∀ j : Fin m, PowerSeries.constantCoeff (M₂₁ i j) = 0)
    (hM₂₂ : IsUnitConstantMatrix M₂₂) (i : Fin k) :
    gaussD ((Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂).reindex finSumFinEquiv finSumFinEquiv)
      (Fin.natAdd m i) =
      gaussD (M₂₂ - M₂₁ * powerSeriesMatrixInv M₁₁ * M₁₂) i :=
  (blockShift_gaussFactors hM₁₁ hM₁₂ hM₂₁ hM₂₂).2.2.1 i

/-- Leading-block Schur-complement shift invariance for `gaussE`: for `i < j`,
`gaussE M (m + i) (m + j) = gaussE S i j` where `S = M₂₂ - M₂₁ * M₁₁⁻¹ * M₁₂`. -/
theorem gaussE_blockShift {m k : ℕ}
    {M₁₁ : Matrix (Fin m) (Fin m) (PowerSeries A)}
    {M₁₂ : Matrix (Fin m) (Fin k) (PowerSeries A)}
    {M₂₁ : Matrix (Fin k) (Fin m) (PowerSeries A)}
    {M₂₂ : Matrix (Fin k) (Fin k) (PowerSeries A)}
    (hM₁₁ : IsUnitConstantMatrix M₁₁)
    (hM₁₂ : ∀ i : Fin m, ∀ j : Fin k, PowerSeries.constantCoeff (M₁₂ i j) = 0)
    (hM₂₁ : ∀ i : Fin k, ∀ j : Fin m, PowerSeries.constantCoeff (M₂₁ i j) = 0)
    (hM₂₂ : IsUnitConstantMatrix M₂₂) {i j : Fin k} (hij : i < j) :
    gaussE ((Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂).reindex finSumFinEquiv finSumFinEquiv)
      (Fin.natAdd m i) (Fin.natAdd m j) =
      gaussE (M₂₂ - M₂₁ * powerSeriesMatrixInv M₁₁ * M₁₂) i j :=
  (blockShift_gaussFactors hM₁₁ hM₁₂ hM₂₁ hM₂₂).2.2.2.1 i j hij

/-- Leading-block Schur-complement shift invariance for `gaussF`: for `i < j`,
`gaussF M (m + j) (m + i) = gaussF S j i` where `S = M₂₂ - M₂₁ * M₁₁⁻¹ * M₁₂`. -/
theorem gaussF_blockShift {m k : ℕ}
    {M₁₁ : Matrix (Fin m) (Fin m) (PowerSeries A)}
    {M₁₂ : Matrix (Fin m) (Fin k) (PowerSeries A)}
    {M₂₁ : Matrix (Fin k) (Fin m) (PowerSeries A)}
    {M₂₂ : Matrix (Fin k) (Fin k) (PowerSeries A)}
    (hM₁₁ : IsUnitConstantMatrix M₁₁)
    (hM₁₂ : ∀ i : Fin m, ∀ j : Fin k, PowerSeries.constantCoeff (M₁₂ i j) = 0)
    (hM₂₁ : ∀ i : Fin k, ∀ j : Fin m, PowerSeries.constantCoeff (M₂₁ i j) = 0)
    (hM₂₂ : IsUnitConstantMatrix M₂₂) {i j : Fin k} (hij : i < j) :
    gaussF ((Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂).reindex finSumFinEquiv finSumFinEquiv)
      (Fin.natAdd m j) (Fin.natAdd m i) =
      gaussF (M₂₂ - M₂₁ * powerSeriesMatrixInv M₁₁ * M₁₂) j i :=
  (blockShift_gaussFactors hM₁₁ hM₁₂ hM₂₁ hM₂₂).2.2.2.2 i j hij

end QuasideterminantAndSymmetry

section Witnesses

/-- Explicit noncommutative `2 × 2` witness over `Matrix (Fin 2) (Fin 2) ℚ` verifying
`IsUnitConstantMatrix M`, the Gauss factorization `M = gaussFMat M * gaussDMat M * gaussEMat M`,
and non-commutativity of the Gauss factors `gaussD M 0 * gaussE M 0 1 ≠
  gaussE M 0 1 * gaussD M 0`. -/
theorem exists_noncomm_powerSeriesGauss_witness :
    ∃ (M : Matrix (Fin 2) (Fin 2) (PowerSeries (Matrix (Fin 2) (Fin 2) ℚ))),
      IsUnitConstantMatrix M ∧
      M = gaussFMat M * gaussDMat M * gaussEMat M ∧
      gaussD M 0 * gaussE M 0 1 ≠ gaussE M 0 1 * gaussD M 0 := by
  let e12 : Matrix (Fin 2) (Fin 2) ℚ := of fun i j ↦ match i, j with
    | 0, 1 => 1
    | _, _ => 0
  let e21 : Matrix (Fin 2) (Fin 2) ℚ := of fun i j ↦ match i, j with
    | 1, 0 => 1
    | _, _ => 0
  let M : Matrix (Fin 2) (Fin 2) (PowerSeries (Matrix (Fin 2) (Fin 2) ℚ)) :=
    of fun i j ↦ match i, j with
      | 0, 0 => 1 + PowerSeries.C e12 * PowerSeries.X
      | 0, 1 => PowerSeries.C e21 * PowerSeries.X
      | 1, 0 => 0
      | 1, 1 => 1
  have hM : IsUnitConstantMatrix M := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [M]
  refine ⟨M, hM, gauss_decomposition_eq hM, fun heq ↦ ?_⟩
  have hd0 : gaussD M 0 = 1 + PowerSeries.C e12 * PowerSeries.X := by
    rw [gaussD_def, quasiDetWith_def]
    simp [M, dotProduct]
  have hd0_inv : gaussDInv M 0 = 1 - PowerSeries.C e12 * PowerSeries.X := by
    have he12_sq : e12 * e12 = 0 := by
      refine Matrix.ext fun a b ↦ ?_
      fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two, e12]
    have hcomm12 : PowerSeries.X * PowerSeries.C e12 = PowerSeries.C e12 * PowerSeries.X :=
      (PowerSeries.commute_X (PowerSeries.C e12)).symm
    have hmul : (1 + PowerSeries.C e12 * PowerSeries.X) *
        (1 - PowerSeries.C e12 * PowerSeries.X) = 1 := by
      rw [mul_sub, add_mul, add_mul, one_mul, mul_one,
        ← mul_assoc (PowerSeries.C e12 * PowerSeries.X),
        mul_assoc (PowerSeries.C e12) PowerSeries.X (PowerSeries.C e12), hcomm12,
        ← mul_assoc (PowerSeries.C e12), ← map_mul, he12_sq, map_zero, zero_mul, zero_mul,
        add_zero, one_mul, add_sub_cancel_right]
    calc gaussDInv M 0
        = gaussDInv M 0 * 1 := (mul_one _).symm
      _ = gaussDInv M 0 * ((1 + PowerSeries.C e12 * PowerSeries.X) *
            (1 - PowerSeries.C e12 * PowerSeries.X)) := by rw [hmul]
      _ = (gaussDInv M 0 * gaussD M 0) * (1 - PowerSeries.C e12 * PowerSeries.X) := by
          rw [← hd0, mul_assoc]
      _ = 1 - PowerSeries.C e12 * PowerSeries.X := by rw [gaussDInv_mul_gaussD hM 0, one_mul]
  have he01 : gaussE M 0 1 = PowerSeries.C e21 * PowerSeries.X -
      PowerSeries.C (e12 * e21) * PowerSeries.X ^ 2 := by
    rw [gaussE_def]
    have hdot : (M.leadingSubmatrix ((0 : Fin 2).val + 1) (0 : Fin 2).isLt).deletedRow
          (Fin.last (0 : Fin 2).val) (Fin.last (0 : Fin 2).val) ⬝ᵥ
        (powerSeriesMatrixInv
          ((M.leadingSubmatrix ((0 : Fin 2).val + 1) (0 : Fin 2).isLt).minorSubmatrix
            (Fin.last (0 : Fin 2).val) (Fin.last (0 : Fin 2).val)) *ᵥ
          fun r : Fin (0 : Fin 2).val ↦
            M (Fin.castLE (0 : Fin 2).isLt r.castSucc) 1) = 0 := by
      simp [dotProduct]
    change gaussDInv M 0 * (M 0 1 - _) = _
    rw [hdot, sub_zero, hd0_inv]
    have hM01 : M 0 1 = PowerSeries.C e21 * PowerSeries.X := rfl
    have hcomm : PowerSeries.X * PowerSeries.C e21 = PowerSeries.C e21 * PowerSeries.X :=
      (PowerSeries.commute_X (PowerSeries.C e21)).symm
    rw [hM01, sub_mul, one_mul, mul_assoc (PowerSeries.C e12),
      ← mul_assoc PowerSeries.X (PowerSeries.C e21), hcomm,
      ← mul_assoc (PowerSeries.C e12), ← mul_assoc (PowerSeries.C e12), ← map_mul,
      mul_assoc (PowerSeries.C (e12 * e21)), ← sq]
  rw [hd0, he01] at heq
  have hcoeff2 := congrArg (PowerSeries.coeff 2) heq
  have hant : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, hant] at hcoeff2
  simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
    Prod.mk.injEq, Nat.reduceEqDiff, and_false, or_self, not_false_eq_true,
    map_add, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X, PowerSeries.coeff_X_pow] at hcoeff2
  have h00 := congrFun (congrFun hcoeff2 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two, e12, e21] at h00

/-- Negative sharpness witness: the swap matrix `![![0, 1], ![1, 0]]` over `PowerSeries A`
(for any nontrivial ring `A`) fails `IsUnitConstantMatrix` and admits no `F * D * E` factorization
with `F` lower-triangular unipotent. -/
theorem not_isUnitConstantMatrix_swap {A : Type*} [Ring A] [Nontrivial A] :
    let J : Matrix (Fin 2) (Fin 2) (PowerSeries A) := ![![0, 1], ![1, 0]]
    ¬ IsUnitConstantMatrix J ∧
    ¬ ∃ (F E : Matrix (Fin 2) (Fin 2) (PowerSeries A)) (d : Fin 2 → PowerSeries A),
        F.IsLowerTriangularUnipotent ∧ (∀ i : Fin 2, IsUnit (d i)) ∧
        E.IsUpperTriangularUnipotent ∧ J = F * Matrix.diagonal d * E := by
  intro J
  refine ⟨fun hJ ↦ ?_, fun ⟨F, E, d, hF, hd, hE, hfac⟩ ↦ ?_⟩
  · have h00 := hJ 0 0
    simp only [J, cons_val', cons_val_zero, empty_val', cons_val_fin_one,
      map_zero, ↓reduceIte, zero_ne_one] at h00
  · have h00 := congrFun (congrFun hfac 0) 0
    rw [mul_diagonal_mul_apply, Fin.sum_univ_two, hF.2 0, hE.2 0, one_mul, mul_one,
      hF.1 0 1 Fin.zero_lt_one, zero_mul, zero_mul, add_zero] at h00
    simp only [J, cons_val', cons_val_zero, empty_val', cons_val_fin_one] at h00
    obtain ⟨u, hu⟩ := hd 0
    have h1 : (1 : PowerSeries A) = 0 := by
      calc (1 : PowerSeries A) = u * u⁻¹ := u.mul_inv.symm
        _ = d 0 * u⁻¹ := by rw [hu]
        _ = 0 * u⁻¹ := by rw [← h00]
        _ = 0 := zero_mul _
    exact one_ne_zero h1

end Witnesses

end Matrix
