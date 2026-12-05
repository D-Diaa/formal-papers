/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.QuantumGroup.QuantumTorus.BarInvolution
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.ZMod.Basic
public import TauCeti.LinearAlgebra.Matrix.Cartan.Symmetrizable
public import TauCeti.LinearAlgebra.RootSystem.FiniteType.Diagram

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# `t`-Quantized Cartan Matrix and Inverse Laurent Series Coefficients

This module develops the `t`-quantized Cartan matrix `QuantizedCartan.tCartanMatrix A`, its
symmetrized form `QuantizedCartan.tSymmCartanMatrix A`, the integer inverse series recurrence
`QuantizedCartan.cInvMatrix A` and `QuantizedCartan.tusfb A`, truncated inverse identities
`QuantizedCartan.cInvTrunc A N` and `QuantizedCartan.bInvTrunc A N`, diagram-distance and parity
vanishing identities on `TauCeti.diagramGraph A.cartan`, and concrete witnesses on types `A_1` and
`B_2`.

All proofs use standard Lean axioms.

## Main declarations

* `QuantizedCartan.offDiagCartan`, `QuantizedCartan.tCartanMatrix`,
  `QuantizedCartan.tSymmCartanMatrix`, `QuantizedCartan.isSymm_tSymmCartanMatrix`
* `QuantizedCartan.cInvMatrix`, `QuantizedCartan.tusfb`, `QuantizedCartan.tusfb_symm`,
  `QuantizedCartan.cInvTrunc`, `QuantizedCartan.coeff_tCartanMatrix_mul_cInvTrunc`,
  `QuantizedCartan.bInvTrunc`, `QuantizedCartan.coeff_tSymmCartanMatrix_mul_bInvTrunc`
* `QuantizedCartan.diagramGraph_adj_iff`, `QuantizedCartan.exists_walk_of_cInvMatrix_ne_zero`,
  `QuantizedCartan.tusfb_eq_zero_of_le_dist`, `QuantizedCartan.tusfb_eq_zero_of_not_reachable`,
  `QuantizedCartan.walk_parity_zmod`, `QuantizedCartan.tusfb_eq_zero_of_same_parity`
* `QuantizedCartan.a1Datum`, `QuantizedCartan.not_isUnit_tCartanMatrix_a1`,
  `QuantizedCartan.not_isUnit_tSymmCartanMatrix_a1`, `QuantizedCartan.b2Datum`,
  `QuantizedCartan.tSymmCartanMatrix_b2_symm`
-/

public section

namespace QuantizedCartan

open QuantumTorus QuantumTorus.LatticeTorus LaurentPolynomial

/-! ### 1. `t`-Quantized Cartan Matrix and Symmetrized Form -/

section TQuantizedCartan

variable {I : Type*}

/-- The off-diagonal part of a symmetrizable generalized Cartan matrix `A`, obtained by zeroing
the diagonal entries. -/
def offDiagCartan [DecidableEq I] (A : TauCeti.SymmetrizableDatum I) : Matrix I I ℤ :=
  Matrix.of fun i j ↦ if i = j then 0 else A.cartan i j

/-- Unapplied definitional unfolding of `offDiagCartan`. -/
theorem offDiagCartan_def [DecidableEq I] (A : TauCeti.SymmetrizableDatum I) :
    offDiagCartan A = Matrix.of fun i j ↦ if i = j then 0 else A.cartan i j := by
  with_unfolding_all rfl

/-- Entrywise formula for `offDiagCartan`. -/
@[simp, grind =] theorem offDiagCartan_apply [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (i j : I) :
    offDiagCartan A i j = if i = j then 0 else A.cartan i j := by
  with_unfolding_all rfl

/-- Diagonal entries of `offDiagCartan A` vanish. -/
theorem offDiagCartan_diag [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (i : I) :
    offDiagCartan A i i = 0 := by
  simp

/-- Off-diagonal entries of `offDiagCartan A` agree with `A.cartan`. -/
theorem offDiagCartan_of_ne [DecidableEq I] (A : TauCeti.SymmetrizableDatum I)
    {i j : I} (hij : i ≠ j) : offDiagCartan A i j = A.cartan i j := by
  simp [hij]

/-- Left multiplication by the symmetrizer diagonal makes `offDiagCartan A` symmetric. -/
theorem isSymm_diag_mul_offDiagCartan [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) :
    (Matrix.diagonal (fun i ↦ (A.symmetrizer i : ℤ)) * offDiagCartan A).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.diagonal_mul]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp only [offDiagCartan_of_ne A hij, offDiagCartan_of_ne A hji]
    exact A.symmetrizes j i

/-- The `t`-quantized Cartan matrix `C_t` over `LaurentPolynomial ℤ`, with diagonal entries
`T 1 + T (-1)` and off-diagonal entries `C (A.cartan i j)`. -/
noncomputable def tCartanMatrix [DecidableEq I] (A : TauCeti.SymmetrizableDatum I) :
    Matrix I I (LaurentPolynomial ℤ) :=
  Matrix.of fun i j ↦
    if i = j then LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)
    else LaurentPolynomial.C (A.cartan i j)

/-- Unapplied definitional unfolding of `tCartanMatrix`. -/
theorem tCartanMatrix_def [DecidableEq I] (A : TauCeti.SymmetrizableDatum I) :
    tCartanMatrix A = Matrix.of fun i j ↦
      if i = j then LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)
      else LaurentPolynomial.C (A.cartan i j) := by
  with_unfolding_all rfl

/-- Entrywise formula for `tCartanMatrix`. -/
@[simp, grind =] theorem tCartanMatrix_apply [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (i j : I) :
    tCartanMatrix A i j =
      if i = j then LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)
      else LaurentPolynomial.C (A.cartan i j) := by
  with_unfolding_all rfl

/-- Diagonal entries of `tCartanMatrix A` equal `T 1 + T (-1)`. -/
theorem tCartanMatrix_diag [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (i : I) :
    tCartanMatrix A i i = LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) := by
  simp

/-- Off-diagonal entries of `tCartanMatrix A` equal `C (A.cartan i j)`. -/
theorem tCartanMatrix_of_ne [DecidableEq I] (A : TauCeti.SymmetrizableDatum I)
    {i j : I} (hij : i ≠ j) :
    tCartanMatrix A i j = LaurentPolynomial.C (A.cartan i j) := by
  simp [hij]

/-- Evaluating `tCartanMatrix A` at `T = 1` recovers the integer Cartan matrix `A.cartan`. -/
theorem evalOne_tCartanMatrix [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (i j : I) :
    LaurentPolynomial.evalOneHom ℤ (tCartanMatrix A i j) = A.cartan i j := by
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

private noncomputable def laurentIntToRat :
    LaurentPolynomial ℤ →+* LaurentPolynomial ℚ :=
  AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ)

private theorem laurentIntToRat_T (n : ℤ) :
    laurentIntToRat (LaurentPolynomial.T n) = LaurentPolynomial.T n := by
  change AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) (LaurentPolynomial.T n) =
    LaurentPolynomial.T n
  rw [LaurentPolynomial.T, AddMonoidAlgebra.mapRingHom_single, map_one]
  rfl

private theorem laurentIntToRat_C (a : ℤ) :
    laurentIntToRat (LaurentPolynomial.C a) = LaurentPolynomial.C (a : ℚ) := by
  rw [show LaurentPolynomial.C a = AddMonoidAlgebra.single 0 a from rfl, laurentIntToRat,
    AddMonoidAlgebra.mapRingHom_single, eq_intCast]
  rfl

/-- The symmetrized `t`-quantized Cartan matrix `B_t = C_t D⁻¹` over `LaurentPolynomial ℚ`, with
`(i, j)` entry equal to `cast (tCartanMatrix A i j) * C ((A.symmetrizer j : ℚ)⁻¹)`. -/
noncomputable def tSymmCartanMatrix [DecidableEq I] (A : TauCeti.SymmetrizableDatum I) :
    Matrix I I (LaurentPolynomial ℚ) :=
  Matrix.of fun i j ↦
    laurentIntToRat (tCartanMatrix A i j) * LaurentPolynomial.C ((A.symmetrizer j : ℚ)⁻¹)

/-- Unapplied definitional unfolding of `tSymmCartanMatrix`. -/
theorem tSymmCartanMatrix_def [DecidableEq I] (A : TauCeti.SymmetrizableDatum I) :
    tSymmCartanMatrix A = Matrix.of fun i j ↦
      AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) (tCartanMatrix A i j) *
        LaurentPolynomial.C ((A.symmetrizer j : ℚ)⁻¹) := by
  with_unfolding_all rfl

/-- Entrywise formula for `tSymmCartanMatrix`. -/
@[simp, grind =] theorem tSymmCartanMatrix_apply [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (i j : I) :
    tSymmCartanMatrix A i j =
      AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) (tCartanMatrix A i j) *
        LaurentPolynomial.C ((A.symmetrizer j : ℚ)⁻¹) := by
  with_unfolding_all rfl

/-- Diagonal entries of `tSymmCartanMatrix A` equal `(T 1 + T (-1)) * C (d_i⁻¹)`. -/
theorem tSymmCartanMatrix_diag [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (i : I) :
    tSymmCartanMatrix A i i =
      (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) *
        LaurentPolynomial.C ((A.symmetrizer i : ℚ)⁻¹) := by
  rw [tSymmCartanMatrix_apply, tCartanMatrix_diag]
  change laurentIntToRat (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) * _ = _
  rw [map_add, laurentIntToRat_T, laurentIntToRat_T]

/-- Off-diagonal entries of `tSymmCartanMatrix A` equal `C (a_{ij} / d_j)`. -/
theorem tSymmCartanMatrix_of_ne [DecidableEq I] (A : TauCeti.SymmetrizableDatum I)
    {i j : I} (hij : i ≠ j) :
    tSymmCartanMatrix A i j =
      LaurentPolynomial.C ((A.cartan i j : ℚ) * (A.symmetrizer j : ℚ)⁻¹) := by
  rw [tSymmCartanMatrix_apply, tCartanMatrix_of_ne A hij]
  change laurentIntToRat (LaurentPolynomial.C (A.cartan i j)) * _ = _
  rw [laurentIntToRat_C, ← map_mul]

/-- The symmetrized `t`-quantized Cartan matrix `tSymmCartanMatrix A` is symmetric. -/
theorem isSymm_tSymmCartanMatrix [DecidableEq I] (A : TauCeti.SymmetrizableDatum I) :
    (tSymmCartanMatrix A).IsSymm := by
  apply Matrix.ext
  intro i j
  rw [Matrix.transpose_apply]
  by_cases hij : i = j
  · subst hij; rfl
  · have hji : j ≠ i := Ne.symm hij
    rw [tSymmCartanMatrix_of_ne A hji, tSymmCartanMatrix_of_ne A hij]
    congr 1
    have hdi : (A.symmetrizer i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (A.symmetrizer_ne_zero i)
    have hdj : (A.symmetrizer j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (A.symmetrizer_ne_zero j)
    have hsym : (A.symmetrizer i : ℚ) * (A.cartan i j : ℚ) =
        (A.symmetrizer j : ℚ) * (A.cartan j i : ℚ) := by
      exact_mod_cast A.symmetrizes i j
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff hdi hdj]
    linear_combination hsym.symm

end TQuantizedCartan

/-! ### 2. Inverse Laurent Series Recurrence and Truncated Identities -/

section InverseSeries

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The integer coefficient matrices `M_n` of the formal inverse of `tCartanMatrix A`, defined by
`M_0 = 0`, `M_1 = 1`, and `M_{n+2} = -(offDiagCartan A * M_{n+1}) - M_n`. -/
def cInvMatrix (A : TauCeti.SymmetrizableDatum I) : ℕ → Matrix I I ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => -(offDiagCartan A * cInvMatrix A (n + 1)) - cInvMatrix A n

/-- Base case `cInvMatrix A 0 = 0`. -/
@[simp, grind =] theorem cInvMatrix_zero (A : TauCeti.SymmetrizableDatum I) :
    cInvMatrix A 0 = 0 := by with_unfolding_all rfl

/-- Base case `cInvMatrix A 1 = 1`. -/
@[simp, grind =] theorem cInvMatrix_one (A : TauCeti.SymmetrizableDatum I) :
    cInvMatrix A 1 = 1 := by with_unfolding_all rfl

/-- Three-term recurrence for `cInvMatrix A`. -/
@[simp, grind =] theorem cInvMatrix_succ_succ (A : TauCeti.SymmetrizableDatum I) (n : ℕ) :
    cInvMatrix A (n + 2) = -(offDiagCartan A * cInvMatrix A (n + 1)) - cInvMatrix A n := by
  with_unfolding_all rfl

/-- `cInvMatrix A 2 = -offDiagCartan A`. -/
theorem cInvMatrix_two (A : TauCeti.SymmetrizableDatum I) :
    cInvMatrix A 2 = -offDiagCartan A := by
  rw [cInvMatrix_succ_succ, cInvMatrix_one, cInvMatrix_zero, mul_one, sub_zero]

/-- `offDiagCartan A` commutes with every `cInvMatrix A n`. -/
theorem offDiagCartan_commute_cInvMatrix (A : TauCeti.SymmetrizableDatum I) (n : ℕ) :
    offDiagCartan A * cInvMatrix A n = cInvMatrix A n * offDiagCartan A := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [cInvMatrix_succ_succ, mul_sub, mul_neg, sub_mul, neg_mul, ih0, ih1, ← Matrix.mul_assoc,
      ih1, Matrix.mul_assoc]

/-- For every `n : ℕ`, `diag(d) * cInvMatrix A n` is symmetric over `ℤ`. -/
theorem isSymm_diag_mul_cInvMatrix (A : TauCeti.SymmetrizableDatum I) (n : ℕ) :
    (Matrix.diagonal (fun i ↦ (A.symmetrizer i : ℤ)) * cInvMatrix A n).IsSymm := by
  set D := (Matrix.diagonal (fun i ↦ (A.symmetrizer i : ℤ)) : Matrix I I ℤ)
  have hD_sym : Matrix.transpose D = D := Matrix.diagonal_transpose _
  have hDO_sym : Matrix.transpose (D * offDiagCartan A) = D * offDiagCartan A :=
    isSymm_diag_mul_offDiagCartan A
  induction n using Nat.twoStepInduction with
  | zero => simp [Matrix.IsSymm]
  | one => simp [Matrix.IsSymm, D]
  | more n ih0 ih1 =>
    change Matrix.transpose (D * cInvMatrix A (n + 2)) = D * cInvMatrix A (n + 2)
    have ih1' : Matrix.transpose (D * cInvMatrix A (n + 1)) = D * cInvMatrix A (n + 1) := ih1
    have ih0' : Matrix.transpose (D * cInvMatrix A n) = D * cInvMatrix A n := ih0
    have hM1D : Matrix.transpose (cInvMatrix A (n + 1)) * D = D * cInvMatrix A (n + 1) := by
      calc Matrix.transpose (cInvMatrix A (n + 1)) * D
          = Matrix.transpose (cInvMatrix A (n + 1)) * Matrix.transpose D := by rw [hD_sym]
        _ = Matrix.transpose (D * cInvMatrix A (n + 1)) :=
          (Matrix.transpose_mul D (cInvMatrix A (n + 1))).symm
        _ = D * cInvMatrix A (n + 1) := ih1'
    have hmid : Matrix.transpose (D * (offDiagCartan A * cInvMatrix A (n + 1))) =
        D * (offDiagCartan A * cInvMatrix A (n + 1)) := by
      calc Matrix.transpose (D * (offDiagCartan A * cInvMatrix A (n + 1)))
          = Matrix.transpose ((D * offDiagCartan A) * cInvMatrix A (n + 1)) := by
            rw [Matrix.mul_assoc]
        _ = Matrix.transpose (cInvMatrix A (n + 1)) * Matrix.transpose (D * offDiagCartan A) :=
          Matrix.transpose_mul _ _
        _ = Matrix.transpose (cInvMatrix A (n + 1)) * (D * offDiagCartan A) := by rw [hDO_sym]
        _ = (Matrix.transpose (cInvMatrix A (n + 1)) * D) * offDiagCartan A :=
          (Matrix.mul_assoc _ _ _).symm
        _ = (D * cInvMatrix A (n + 1)) * offDiagCartan A := by rw [hM1D]
        _ = D * (cInvMatrix A (n + 1) * offDiagCartan A) := Matrix.mul_assoc _ _ _
        _ = D * (offDiagCartan A * cInvMatrix A (n + 1)) := by
          rw [offDiagCartan_commute_cInvMatrix A (n + 1)]
    rw [cInvMatrix_succ_succ, mul_sub, mul_neg, Matrix.transpose_sub, Matrix.transpose_neg,
      hmid, ih0']

/-- Integer Laurent coefficients `tusfb A i j u = d_i * (cInvMatrix A u.toNat i j)` for `u > 0`,
and `0` for `u ≤ 0`. -/
def tusfb (A : TauCeti.SymmetrizableDatum I) (i j : I) (u : ℤ) : ℤ :=
  if 0 < u then (A.symmetrizer i : ℤ) * cInvMatrix A u.toNat i j else 0

/-- Unapplied definitional unfolding of `tusfb`. -/
theorem tusfb_def (A : TauCeti.SymmetrizableDatum I) :
    tusfb A = fun i j u ↦
      if 0 < u then (A.symmetrizer i : ℤ) * cInvMatrix A u.toNat i j else 0 := by
  with_unfolding_all rfl

/-- `tusfb A i j u` vanishes whenever `u ≤ 0`. -/
@[simp] theorem tusfb_zero_of_le_zero (A : TauCeti.SymmetrizableDatum I)
    (i j : I) {u : ℤ} (hu : u ≤ 0) : tusfb A i j u = 0 := by
  rw [tusfb_def]; simp [not_lt.mpr hu]

/-- Evaluation of `tusfb A i j u` when `0 < u`. -/
theorem tusfb_pos (A : TauCeti.SymmetrizableDatum I) (i j : I) {u : ℤ} (hu : 0 < u) :
    tusfb A i j u = (A.symmetrizer i : ℤ) * cInvMatrix A u.toNat i j := by
  rw [tusfb_def]; simp [hu]

/-- At `u = 1`, `tusfb A i j 1` equals `d_i` if `i = j` and `0` otherwise. -/
@[simp] theorem tusfb_one (A : TauCeti.SymmetrizableDatum I) (i j : I) :
    tusfb A i j 1 = if i = j then (A.symmetrizer i : ℤ) else 0 := by
  rw [tusfb_pos A i j Int.zero_lt_one]
  simp [Matrix.one_apply]

/-- Symmetry of `tusfb` in the vertex indices: `tusfb A i j u = tusfb A j i u`. -/
theorem tusfb_symm (A : TauCeti.SymmetrizableDatum I) (i j : I) (u : ℤ) :
    tusfb A i j u = tusfb A j i u := by
  by_cases hu : 0 < u
  · rw [tusfb_pos A i j hu, tusfb_pos A j i hu]
    have hsym := congrFun (congrFun (isSymm_diag_mul_cInvMatrix A u.toNat).eq i) j
    simp only [Matrix.transpose_apply, Matrix.diagonal_mul] at hsym
    exact hsym.symm
  · have hle : u ≤ 0 := not_lt.mp hu
    rw [tusfb_zero_of_le_zero A i j hle, tusfb_zero_of_le_zero A j i hle]

/-- Degree-`N` truncated inverse series `∑_{n=1}^{N} cInvMatrix A n * T^n` for
`tCartanMatrix A`. -/
noncomputable def cInvTrunc (A : TauCeti.SymmetrizableDatum I) (N : ℕ) :
    Matrix I I (LaurentPolynomial ℤ) :=
  Matrix.of fun i j ↦
    ∑ n ∈ Finset.Icc 1 N, LaurentPolynomial.C (cInvMatrix A n i j) * LaurentPolynomial.T n

/-- Unapplied definitional unfolding of `cInvTrunc`. -/
theorem cInvTrunc_def (A : TauCeti.SymmetrizableDatum I) (N : ℕ) :
    cInvTrunc A N = Matrix.of fun i j ↦
      ∑ n ∈ Finset.Icc 1 N, LaurentPolynomial.C (cInvMatrix A n i j) * LaurentPolynomial.T n := by
  with_unfolding_all rfl

/-- Entrywise formula for `cInvTrunc A N`. -/
@[simp, grind =] theorem cInvTrunc_apply (A : TauCeti.SymmetrizableDatum I)
    (N : ℕ) (i j : I) :
    cInvTrunc A N i j =
      ∑ n ∈ Finset.Icc 1 N, LaurentPolynomial.C (cInvMatrix A n i j) * LaurentPolynomial.T n := by
  with_unfolding_all rfl

/-- At `N = 0`, `cInvTrunc A 0 = 0`. -/
@[simp] theorem cInvTrunc_zero (A : TauCeti.SymmetrizableDatum I) : cInvTrunc A 0 = 0 := by
  ext i j; simp

private theorem coeff_C_mul_T_eq (a : ℤ) (n k : ℤ) :
    (LaurentPolynomial.C a * LaurentPolynomial.T n).coeff k = if n = k then a else 0 := by
  rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single]
  split_ifs <;> simp_all

private theorem coeff_laurentAdd {R : Type*} [CommRing R]
    (p q : LaurentPolynomial R) (k : ℤ) :
    (p + q).coeff k = p.coeff k + q.coeff k := by
  rw [AddMonoidAlgebra.coeff_add]; rfl

private theorem coeff_laurentCMul {R : Type*} [CommRing R]
    (a : R) (p : LaurentPolynomial R) (k : ℤ) :
    (LaurentPolynomial.C a * p).coeff k = a * p.coeff k := by
  rw [← smul_eq_C_mul]
  exact DFunLike.congr_fun (AddMonoidAlgebra.coeff_smul a p) k

private theorem coeff_laurentSum {R ι : Type*} [CommRing R] (s : Finset ι)
    (f : ι → LaurentPolynomial R) (k : ℤ) :
    (∑ x ∈ s, f x).coeff k = ∑ x ∈ s, (f x).coeff k := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, coeff_laurentAdd, ih]

private theorem coeff_cInvTrunc_apply (A : TauCeti.SymmetrizableDatum I) (N : ℕ) (i j : I)
    (k : ℤ) :
    (cInvTrunc A N i j).coeff k =
      if 1 ≤ k ∧ k ≤ N then cInvMatrix A k.toNat i j else 0 := by
  rw [cInvTrunc_apply, coeff_laurentSum]
  simp_rw [coeff_C_mul_T_eq]
  by_cases hk : 1 ≤ k ∧ k ≤ N
  · rw [ite_eq_left hk]
    have hmem : k.toNat ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [Finset.sum_eq_single k.toNat]
    · rw [ite_eq_left (by omega)]
    · intro b _ hne
      rw [ite_eq_right (by omega)]
    · intro hnot; exact absurd hmem hnot
  · rw [ite_eq_right hk]
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    rw [Finset.mem_Icc] at hn
    rw [ite_eq_right (by omega)]

/-- Truncated inverse identity: for every `k ≤ (N : ℤ) - 1`, the `k`-th Laurent coefficient of
`(tCartanMatrix A * cInvTrunc A N) i j` is `δ_{ij}` at `k = 0` and `0` otherwise. -/
theorem coeff_tCartanMatrix_mul_cInvTrunc (A : TauCeti.SymmetrizableDatum I)
    (N : ℕ) (i j : I) {k : ℤ} (hk : k ≤ (N : ℤ) - 1) :
    ((tCartanMatrix A * cInvTrunc A N) i j).coeff k =
      if k = 0 then (if i = j then 1 else 0) else 0 := by
  rw [Matrix.mul_apply, coeff_laurentSum]
  have hsplit : ∀ l : I, (tCartanMatrix A i l * cInvTrunc A N l j).coeff k =
      (if i = l then (cInvTrunc A N l j).coeff (k - 1) + (cInvTrunc A N l j).coeff (k + 1)
        else offDiagCartan A i l * (cInvTrunc A N l j).coeff k) := by
    intro l
    by_cases hil : i = l
    · subst hil
      rw [tCartanMatrix_diag, add_mul, coeff_laurentAdd, ite_eq_left rfl]
      have h1 : (LaurentPolynomial.T 1 * cInvTrunc A N i j).coeff k =
          (cInvTrunc A N i j).coeff (k - 1) := by
        induction cInvTrunc A N i j using LaurentPolynomial.induction_on' with
        | add p q hp hq =>
          rw [mul_add, coeff_laurentAdd, coeff_laurentAdd, hp, hq]
        | C_mul_T n a =>
          rw [LaurentPolynomial.T_mul, mul_assoc, ← LaurentPolynomial.T_add, coeff_C_mul_T_eq,
            coeff_C_mul_T_eq]
          split_ifs <;> first | rfl | omega
      have h2 : (LaurentPolynomial.T (-1) * cInvTrunc A N i j).coeff k =
          (cInvTrunc A N i j).coeff (k + 1) := by
        induction cInvTrunc A N i j using LaurentPolynomial.induction_on' with
        | add p q hp hq =>
          rw [mul_add, coeff_laurentAdd, coeff_laurentAdd, hp, hq]
        | C_mul_T n a =>
          rw [LaurentPolynomial.T_mul, mul_assoc, ← LaurentPolynomial.T_add, coeff_C_mul_T_eq,
            coeff_C_mul_T_eq]
          split_ifs <;> first | rfl | omega
      rw [h1, h2]
    · rw [ite_eq_right hil, tCartanMatrix_of_ne A hil, offDiagCartan_of_ne A hil, coeff_laurentCMul]
  simp_rw [hsplit]
  have hrhs : (∑ l : I, if i = l
      then (cInvTrunc A N l j).coeff (k - 1) + (cInvTrunc A N l j).coeff (k + 1)
      else offDiagCartan A i l * (cInvTrunc A N l j).coeff k) =
      ((cInvTrunc A N i j).coeff (k - 1) + (cInvTrunc A N i j).coeff (k + 1)) +
        ∑ l : I, offDiagCartan A i l * (cInvTrunc A N l j).coeff k := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase Finset.univ (fun l ↦ offDiagCartan A i l * _) (Finset.mem_univ i)]
    simp only [offDiagCartan_diag, zero_mul, zero_add, ite_true]
    congr 1
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hne : i ≠ l := (Finset.ne_of_mem_erase hl).symm
    rw [ite_eq_right hne]
  rw [hrhs]
  by_cases hk0 : k = 0
  · subst hk0
    have hN : 1 ≤ N := by omega
    simp only [coeff_cInvTrunc_apply, zero_sub, zero_add, ite_true]
    rw [ite_eq_right (by omega : ¬(1 ≤ (-1 : ℤ) ∧ (-1 : ℤ) ≤ N)),
      ite_eq_left (by omega : (1 : ℤ) ≤ 1 ∧ (1 : ℤ) ≤ N),
      Int.toNat_one, cInvMatrix_one, Matrix.one_apply, zero_add]
    have hsum0 : (∑ x : I, offDiagCartan A i x *
        (if 1 ≤ (0 : ℤ) ∧ (0 : ℤ) ≤ N then cInvMatrix A (0 : ℤ).toNat x j else 0)) = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      rw [ite_eq_right (by omega : ¬(1 ≤ (0 : ℤ) ∧ (0 : ℤ) ≤ N)), mul_zero]
    rw [hsum0, add_zero]
  · by_cases hkneg : k < 0
    · simp only [ite_eq_right hk0, coeff_cInvTrunc_apply]
      rw [ite_eq_right (by omega : ¬(1 ≤ k - 1 ∧ k - 1 ≤ N)),
        ite_eq_right (by omega : ¬(1 ≤ k + 1 ∧ k + 1 ≤ N))]
      simp only [ite_eq_right (by omega : ¬(1 ≤ k ∧ k ≤ N)), mul_zero,
        Finset.sum_const_zero, add_zero]
    · have hkpos : 1 ≤ k := by omega
      simp only [ite_eq_right hk0, coeff_cInvTrunc_apply]
      have hkp1 : 1 ≤ k + 1 ∧ k + 1 ≤ N := by omega
      have hk0' : 1 ≤ k ∧ k ≤ N := by omega
      rw [ite_eq_left hkp1]
      simp_rw [ite_eq_left hk0']
      have hk1 : (k + 1).toNat = k.toNat + 1 := by omega
      rw [hk1]
      by_cases hk1_eq : k = 1
      · subst hk1_eq
        rw [ite_eq_right (by omega : ¬(1 ≤ (1 - 1 : ℤ) ∧ (1 - 1 : ℤ) ≤ N)), zero_add]
        simp only [Int.toNat_one]
        have hrec := congrFun (congrFun (cInvMatrix_succ_succ A 0) i) j
        simp only [cInvMatrix_zero, sub_zero, Matrix.neg_apply, Matrix.mul_apply] at hrec
        linarith
      · have hkm1 : 1 ≤ k - 1 ∧ k - 1 ≤ N := by omega
        rw [ite_eq_left hkm1]
        have hkm1_nat : (k - 1).toNat + 1 = k.toNat := by omega
        have hkm1_nat2 : (k - 1).toNat + 2 = k.toNat + 1 := by omega
        have hrec := congrFun (congrFun (cInvMatrix_succ_succ A (k - 1).toNat) i) j
        rw [hkm1_nat, hkm1_nat2] at hrec
        simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply] at hrec
        linarith

/-- Degree-`N` truncated inverse series `bInvTrunc A N` over `LaurentPolynomial ℚ`, matching
`tSymmCartanMatrix A`. -/
noncomputable def bInvTrunc (A : TauCeti.SymmetrizableDatum I) (N : ℕ) :
    Matrix I I (LaurentPolynomial ℚ) :=
  Matrix.of fun i j ↦
    ∑ n ∈ Finset.Icc 1 N,
      LaurentPolynomial.C ((tusfb A i j n : ℤ) : ℚ) * LaurentPolynomial.T n

/-- Unapplied definitional unfolding of `bInvTrunc`. -/
theorem bInvTrunc_def (A : TauCeti.SymmetrizableDatum I) (N : ℕ) :
    bInvTrunc A N = Matrix.of fun i j ↦
      ∑ n ∈ Finset.Icc 1 N,
        LaurentPolynomial.C ((tusfb A i j n : ℤ) : ℚ) * LaurentPolynomial.T n := by
  with_unfolding_all rfl

/-- Entrywise formula for `bInvTrunc A N`. -/
@[simp, grind =] theorem bInvTrunc_apply (A : TauCeti.SymmetrizableDatum I) (N : ℕ) (i j : I) :
    bInvTrunc A N i j =
      ∑ n ∈ Finset.Icc 1 N,
        LaurentPolynomial.C ((tusfb A i j n : ℤ) : ℚ) * LaurentPolynomial.T n := by
  with_unfolding_all rfl

/-- `bInvTrunc A N` is symmetric. -/
theorem isSymm_bInvTrunc (A : TauCeti.SymmetrizableDatum I) (N : ℕ) :
    (bInvTrunc A N).IsSymm := by
  apply Matrix.ext
  intro i j
  rw [Matrix.transpose_apply, bInvTrunc_apply, bInvTrunc_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [tusfb_symm A j i n]

private theorem bInvTrunc_eq_diag_mul_cInvTrunc (A : TauCeti.SymmetrizableDatum I)
    (N : ℕ) (i j : I) :
    bInvTrunc A N i j =
      LaurentPolynomial.C (A.symmetrizer i : ℚ) * laurentIntToRat (cInvTrunc A N i j) := by
  rw [bInvTrunc_apply, cInvTrunc_apply, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn_pos : (0 : ℤ) < (n : ℤ) := by
    have := (Finset.mem_Icc.mp hn).1
    omega
  have hmul_eq : laurentIntToRat (LaurentPolynomial.C (cInvMatrix A n i j)) *
      laurentIntToRat (LaurentPolynomial.T (n : ℤ)) =
      laurentIntToRat (LaurentPolynomial.C (cInvMatrix A n i j) * LaurentPolynomial.T (n : ℤ)) :=
    (map_mul _ _ _).symm
  rw [tusfb_pos A i j hn_pos, Int.toNat_natCast, Int.cast_mul, Int.cast_natCast, map_mul,
    ← laurentIntToRat_C (cInvMatrix A n i j), ← laurentIntToRat_T (n : ℤ), mul_assoc, hmul_eq]

/-- Truncated inverse identity over `LaurentPolynomial ℚ`: for every `k ≤ (N : ℤ) - 1`, the
`k`-th coefficient of `(tSymmCartanMatrix A * bInvTrunc A N) i j` is `δ_{ij}` at `k = 0` and
`0` otherwise. -/
theorem coeff_tSymmCartanMatrix_mul_bInvTrunc (A : TauCeti.SymmetrizableDatum I)
    (N : ℕ) (i j : I) {k : ℤ} (hk : k ≤ (N : ℤ) - 1) :
    ((tSymmCartanMatrix A * bInvTrunc A N) i j).coeff k =
      if k = 0 then (if i = j then (1 : ℚ) else 0) else 0 := by
  have hprod : (tSymmCartanMatrix A * bInvTrunc A N) i j =
      laurentIntToRat ((tCartanMatrix A * cInvTrunc A N) i j) := by
    rw [Matrix.mul_apply, Matrix.mul_apply, map_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [tSymmCartanMatrix_apply, bInvTrunc_eq_diag_mul_cInvTrunc, map_mul]
    have hdl : (A.symmetrizer l : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (A.symmetrizer_ne_zero l)
    calc (laurentIntToRat (tCartanMatrix A i l) *
          LaurentPolynomial.C ((A.symmetrizer l : ℚ)⁻¹)) *
          (LaurentPolynomial.C (A.symmetrizer l : ℚ) * laurentIntToRat (cInvTrunc A N l j))
        = laurentIntToRat (tCartanMatrix A i l) *
            (LaurentPolynomial.C ((A.symmetrizer l : ℚ)⁻¹) *
              LaurentPolynomial.C (A.symmetrizer l : ℚ)) *
            laurentIntToRat (cInvTrunc A N l j) := by ring
      _ = laurentIntToRat (tCartanMatrix A i l) * laurentIntToRat (cInvTrunc A N l j) := by
            rw [← map_mul, inv_mul_cancel₀ hdl, map_one, mul_one]
  rw [hprod]
  have hcoeff : ∀ p : LaurentPolynomial ℤ, (laurentIntToRat p).coeff k = (p.coeff k : ℚ) := by
    intro p
    induction p using LaurentPolynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add, coeff_laurentAdd, coeff_laurentAdd, hp, hq, Int.cast_add]
    | C_mul_T n a =>
      rw [map_mul, laurentIntToRat_C, laurentIntToRat_T, coeff_laurentCMul, coeff_laurentCMul,
        LaurentPolynomial.T_apply, LaurentPolynomial.T_apply]
      split_ifs <;> simp
  rw [hcoeff, coeff_tCartanMatrix_mul_cInvTrunc A N i j hk]
  split_ifs <;> simp

end InverseSeries

/-! ### 3. Diagram-Distance and Parity Vanishing on `TauCeti.diagramGraph A.cartan` -/

section GraphVanishing

variable {I : Type*}

/-- Adjacency in `TauCeti.diagramGraph A.cartan` simplifies via `A.zero_comm` to
`i ≠ j ∧ A.cartan i j ≠ 0`. -/
theorem diagramGraph_adj_iff (A : TauCeti.SymmetrizableDatum I) {i j : I} :
    (TauCeti.diagramGraph A.cartan).Adj i j ↔ i ≠ j ∧ A.cartan i j ≠ 0 := by
  rw [TauCeti.diagramGraph_adj, and_congr_right_iff]
  intro _
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, mt (A.zero_comm i j).mpr h⟩⟩

/-- An entry of `offDiagCartan A` is nonzero if and only if the indices are adjacent in
`TauCeti.diagramGraph A.cartan`. -/
theorem offDiagCartan_ne_zero_iff_adj [DecidableEq I] (A : TauCeti.SymmetrizableDatum I)
    {i j : I} :
    offDiagCartan A i j ≠ 0 ↔ (TauCeti.diagramGraph A.cartan).Adj i j := by
  rw [diagramGraph_adj_iff]
  by_cases hij : i = j
  · simp [hij]
  · simp [hij]

/-- Strong-induction walk witness: if `cInvMatrix A n i j ≠ 0`, then there is a walk from `i` to
`j` in `TauCeti.diagramGraph A.cartan` of length `L` with `L + 1 ≤ n` and `n - (L + 1)` even. -/
theorem exists_walk_of_cInvMatrix_ne_zero [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) :
    ∀ (n : ℕ) (i j : I), cInvMatrix A n i j ≠ 0 →
      ∃ w : (TauCeti.diagramGraph A.cartan).Walk i j,
        w.length + 1 ≤ n ∧ (n - (w.length + 1)) % 2 = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro i j hne
    rcases n with _ | _ | m
    · rw [cInvMatrix_zero, Matrix.zero_apply] at hne; exact absurd rfl hne
    · rw [cInvMatrix_one, Matrix.one_apply] at hne
      have hij : i = j := by by_contra h; exact hne (ite_eq_right h)
      subst hij
      exact ⟨SimpleGraph.Walk.nil, le_rfl, Nat.zero_mod 2⟩
    · rw [cInvMatrix_succ_succ, Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply] at hne
      by_cases hm : cInvMatrix A m i j ≠ 0
      · obtain ⟨w, hw_le, hw_par⟩ := ih m (by omega) i j hm
        refine ⟨w, by omega, ?_⟩
        have heq : m + 2 - (w.length + 1) = (m - (w.length + 1)) + 2 := by omega
        rw [heq, Nat.add_mod_right]
        exact hw_par
      · push Not at hm
        rw [hm, sub_zero, neg_ne_zero] at hne
        obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
        have hadj : (TauCeti.diagramGraph A.cartan).Adj i k :=
          (offDiagCartan_ne_zero_iff_adj A).mp (left_ne_zero_of_mul hk)
        obtain ⟨w', hw'_le, hw'_par⟩ := ih (m + 1) (by omega) k j (right_ne_zero_of_mul hk)
        refine ⟨SimpleGraph.Walk.cons hadj w', ?_, ?_⟩
        · simp only [SimpleGraph.Walk.length_cons]; omega
        · simp only [SimpleGraph.Walk.length_cons]
          have heq : m + 2 - (w'.length + 1 + 1) = m + 1 - (w'.length + 1) := by omega
          rw [heq]
          exact hw'_par

/-- Distance vanishing: `tusfb A i j u = 0` whenever `u ≤ dist i j`. -/
theorem tusfb_eq_zero_of_le_dist [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (i j : I) {u : ℤ}
    (hu : u ≤ ((TauCeti.diagramGraph A.cartan).dist i j : ℤ)) :
    tusfb A i j u = 0 := by
  by_cases hpos : 0 < u
  · by_contra hne
    rw [tusfb_pos A i j hpos] at hne
    obtain ⟨w, hw_le, _⟩ := exists_walk_of_cInvMatrix_ne_zero A u.toNat i j
      (right_ne_zero_of_mul hne)
    have hd : (TauCeti.diagramGraph A.cartan).dist i j ≤ w.length := SimpleGraph.dist_le w
    omega
  · exact tusfb_zero_of_le_zero A i j (not_lt.mp hpos)

/-- Reachability vanishing: `tusfb A i j u = 0` when `i` and `j` lie in different connected
components of `TauCeti.diagramGraph A.cartan`. -/
theorem tusfb_eq_zero_of_not_reachable [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (i j : I) (u : ℤ)
    (hreach : ¬(TauCeti.diagramGraph A.cartan).Reachable i j) :
    tusfb A i j u = 0 := by
  by_cases hpos : 0 < u
  · by_contra hne
    rw [tusfb_pos A i j hpos] at hne
    obtain ⟨w, _, _⟩ := exists_walk_of_cInvMatrix_ne_zero A u.toNat i j
      (right_ne_zero_of_mul hne)
    exact hreach w.reachable
  · exact tusfb_zero_of_le_zero A i j (not_lt.mp hpos)

/-- Along any walk in a graph with a 2-coloring `ε : I → ZMod 2`, the endpoint color shifts by
the walk length modulo `2`. -/
theorem walk_parity_zmod {G : SimpleGraph I} {ε : I → ZMod 2}
    (hε : ∀ a b, G.Adj a b → ε a ≠ ε b) :
    ∀ {a b : I} (w : G.Walk a b), ε b = ε a + (w.length : ZMod 2)
  | a, _, .nil => by simp
  | a, b, .cons hadj w => by
    rename_i c
    have hstep : ε c = ε a + 1 := by
      have hne : ε a ≠ ε c := hε a c hadj
      have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
      rcases h01 (ε a) with ha | ha <;> rcases h01 (ε c) with hc | hc <;>
        rw [ha, hc] at hne ⊢ <;> first | exact absurd rfl hne | decide
    rw [walk_parity_zmod hε w, hstep, SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    ring

/-- Parity vanishing: for a bipartite coloring `ε : I → ZMod 2` of `TauCeti.diagramGraph A.cartan`,
`tusfb A i j u = 0` whenever `u - dist i j` is even. -/
theorem tusfb_eq_zero_of_same_parity [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2)
    (hε : ∀ a b, (TauCeti.diagramGraph A.cartan).Adj a b → ε a ≠ ε b)
    (i j : I) (u : ℤ)
    (hpar : (u - ((TauCeti.diagramGraph A.cartan).dist i j : ℤ)) % 2 = 0) :
    tusfb A i j u = 0 := by
  by_cases hpos : 0 < u
  · by_contra hne
    rw [tusfb_pos A i j hpos] at hne
    obtain ⟨w, hw_le, hw_par⟩ := exists_walk_of_cInvMatrix_ne_zero A u.toNat i j
      (right_ne_zero_of_mul hne)
    obtain ⟨w₀, hw₀⟩ := w.reachable.exists_walk_length_eq_dist
    have h1 := walk_parity_zmod hε w
    have h2 := walk_parity_zmod hε w₀
    have hlen : (w.length : ZMod 2) = ((TauCeti.diagramGraph A.cartan).dist i j : ZMod 2) := by
      have heq : ε i + (w.length : ZMod 2) = ε i + (w₀.length : ZMod 2) := h1.symm.trans h2
      have hlen' : (w.length : ZMod 2) = (w₀.length : ZMod 2) := add_left_cancel heq
      simpa [hw₀] using hlen'
    have hu_zmod : ((u - ((TauCeti.diagramGraph A.cartan).dist i j : ℤ) : ℤ) : ZMod 2) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (Int.dvd_of_emod_eq_zero hpar)
    have hdiff : ((u.toNat - (w.length + 1) : ℕ) : ZMod 2) = 0 := by
      have hdvd : (2 : ℕ) ∣ u.toNat - (w.length + 1) := Nat.dvd_of_mod_eq_zero hw_par
      exact (ZMod.natCast_eq_zero_iff _ 2).mpr hdvd
    rw [Nat.cast_sub hw_le, Nat.cast_add, Nat.cast_one, sub_eq_zero] at hdiff
    have hu_cast : (u : ZMod 2) = (u.toNat : ZMod 2) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hpos.le]
    rw [Int.cast_sub, Int.cast_natCast, hu_cast, hdiff, ← hlen, add_comm, add_sub_cancel_right]
      at hu_zmod
    exact one_ne_zero hu_zmod
  · exact tusfb_zero_of_le_zero A i j (not_lt.mp hpos)

end GraphVanishing

/-! ### 4. Concrete Witnesses on Types `A_1` and `B_2` -/

section Witnesses

/-- Symmetrizable Cartan datum of type `A_1` on `Fin 1`. -/
def a1Datum : TauCeti.SymmetrizableDatum (Fin 1) where
  cartan := Matrix.of fun _ _ ↦ 2
  diag _ := rfl
  offDiag_nonpos i j hij := absurd (Fin.ext (by omega)) hij
  zero_comm _ _ := Iff.rfl
  symmetrizer _ := 1
  symmetrizer_pos _ := Nat.zero_lt_one
  symmetrizes _ _ := rfl

@[simp] theorem a1Datum_cartan (i j : Fin 1) : a1Datum.cartan i j = 2 := by
  with_unfolding_all rfl

@[simp] theorem a1Datum_symmetrizer (i : Fin 1) : a1Datum.symmetrizer i = 1 := by
  with_unfolding_all rfl

/-- Explicit `tusfb` values on `A_1` at `u = 0, 1, 2, 3`. -/
theorem tusfb_a1_zero : tusfb a1Datum 0 0 0 = 0 := by simp

theorem tusfb_a1_one : tusfb a1Datum 0 0 1 = 1 := by simp

theorem tusfb_a1_two : tusfb a1Datum 0 0 2 = 0 := by
  rw [tusfb_pos a1Datum 0 0 (by omega)]
  have h2 : (2 : ℤ).toNat = 2 := rfl
  rw [h2, cInvMatrix_two]
  simp

theorem tusfb_a1_three : tusfb a1Datum 0 0 3 = -1 := by
  rw [tusfb_pos a1Datum 0 0 (by omega)]
  have h3 : (3 : ℤ).toNat = 3 := rfl
  rw [h3, cInvMatrix_succ_succ, cInvMatrix_two, cInvMatrix_one]
  simp [Matrix.mul_apply]

private theorem not_isUnit_T_add_T_inv {R : Type*} [CommRing R] [Nontrivial R] :
    ¬IsUnit ((LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) : LaurentPolynomial R) := by
  rintro ⟨u, hu⟩
  have hmul : (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : LaurentPolynomial R) *
      ((u⁻¹ : (LaurentPolynomial R)ˣ) : LaurentPolynomial R) = 1 := by
    simp [hu]
  set p : LaurentPolynomial R := ((u⁻¹ : (LaurentPolynomial R)ˣ) : LaurentPolynomial R)
  have hp_ne : p ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hmul
    exact zero_ne_one hmul
  have hsupp : p.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr (by
    intro h0; exact hp_ne (by ext k; simp [h0]))
  set m := p.coeff.support.max' hsupp
  set n := p.coeff.support.min' hsupp
  have hm_coeff : ((LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) * p).coeff (m + 1) =
      p.coeff m := by
    rw [add_mul, coeff_laurentAdd]
    have h1 : (LaurentPolynomial.T 1 * p).coeff (m + 1) = p.coeff m := by
      induction p using LaurentPolynomial.induction_on' with
      | add a b ha hb =>
        rw [mul_add, coeff_laurentAdd, coeff_laurentAdd, ha, hb]
      | C_mul_T k r =>
        rw [LaurentPolynomial.T_mul, mul_assoc, ← LaurentPolynomial.T_add,
          coeff_laurentCMul, coeff_laurentCMul,
          LaurentPolynomial.T_apply, LaurentPolynomial.T_apply]
        split_ifs <;> first | rfl | omega
    have h2 : (LaurentPolynomial.T (-1) * p).coeff (m + 1) = p.coeff (m + 2) := by
      induction p using LaurentPolynomial.induction_on' with
      | add a b ha hb =>
        rw [mul_add, coeff_laurentAdd, coeff_laurentAdd, ha, hb]
      | C_mul_T k r =>
        rw [LaurentPolynomial.T_mul, mul_assoc, ← LaurentPolynomial.T_add,
          coeff_laurentCMul, coeff_laurentCMul,
          LaurentPolynomial.T_apply, LaurentPolynomial.T_apply]
        split_ifs <;> first | rfl | omega
    have hm2_zero : p.coeff (m + 2) = 0 := by
      rw [← Finsupp.notMem_support_iff]
      intro hmem
      have := Finset.le_max' _ _ hmem
      omega
    rw [h1, h2, hm2_zero, add_zero]
  have hm_ne : ((LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) * p).coeff (m + 1) ≠ 0 := by
    rw [hm_coeff]
    exact Finsupp.mem_support_iff.mp (Finset.max'_mem _ hsupp)
  have hm_eq : m + 1 = 0 := by
    by_contra hne
    apply hm_ne
    rw [hmul]
    rw [← LaurentPolynomial.T_zero, LaurentPolynomial.T_apply, ite_eq_right (Ne.symm hne)]
  have hn_coeff : ((LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) * p).coeff (n - 1) =
      p.coeff n := by
    rw [add_mul, coeff_laurentAdd]
    have h1 : (LaurentPolynomial.T 1 * p).coeff (n - 1) = p.coeff (n - 2) := by
      induction p using LaurentPolynomial.induction_on' with
      | add a b ha hb =>
        rw [mul_add, coeff_laurentAdd, coeff_laurentAdd, ha, hb]
      | C_mul_T k r =>
        rw [LaurentPolynomial.T_mul, mul_assoc, ← LaurentPolynomial.T_add,
          coeff_laurentCMul, coeff_laurentCMul,
          LaurentPolynomial.T_apply, LaurentPolynomial.T_apply]
        split_ifs <;> first | rfl | omega
    have h2 : (LaurentPolynomial.T (-1) * p).coeff (n - 1) = p.coeff n := by
      induction p using LaurentPolynomial.induction_on' with
      | add a b ha hb =>
        rw [mul_add, coeff_laurentAdd, coeff_laurentAdd, ha, hb]
      | C_mul_T k r =>
        rw [LaurentPolynomial.T_mul, mul_assoc, ← LaurentPolynomial.T_add,
          coeff_laurentCMul, coeff_laurentCMul,
          LaurentPolynomial.T_apply, LaurentPolynomial.T_apply]
        split_ifs <;> first | rfl | omega
    have hn2_zero : p.coeff (n - 2) = 0 := by
      rw [← Finsupp.notMem_support_iff]
      intro hmem
      have := Finset.min'_le _ _ hmem
      omega
    rw [h1, h2, hn2_zero, zero_add]
  have hn_ne : ((LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) * p).coeff (n - 1) ≠ 0 := by
    rw [hn_coeff]
    exact Finsupp.mem_support_iff.mp (Finset.min'_mem _ hsupp)
  have hn_eq : n - 1 = 0 := by
    by_contra hne
    apply hn_ne
    rw [hmul]
    rw [← LaurentPolynomial.T_zero, LaurentPolynomial.T_apply, ite_eq_right (Ne.symm hne)]
  have hn_le_m : n ≤ m := Finset.min'_le _ m (Finset.max'_mem _ hsupp)
  omega

/-- Concrete `A_1` witness: `tCartanMatrix a1Datum` is NOT invertible in
`Matrix (Fin 1) (Fin 1) (LaurentPolynomial ℤ)`. -/
theorem not_isUnit_tCartanMatrix_a1 : ¬IsUnit (tCartanMatrix a1Datum) := by
  rintro ⟨U, hU⟩
  have hmul : tCartanMatrix a1Datum *
      ((U⁻¹ : (Matrix (Fin 1) (Fin 1) (LaurentPolynomial ℤ))ˣ) :
        Matrix (Fin 1) (Fin 1) (LaurentPolynomial ℤ)) = 1 := by
    simpa [hU] using Units.mul_inv U
  have hent := congrFun (congrFun hmul 0) 0
  rw [Matrix.mul_apply, Matrix.one_apply_eq, Fin.sum_univ_one, tCartanMatrix_diag] at hent
  exact not_isUnit_T_add_T_inv (isUnit_iff_exists_inv.mpr ⟨_, hent⟩)

/-- Concrete `A_1` witness: `tSymmCartanMatrix a1Datum` is NOT invertible in
`Matrix (Fin 1) (Fin 1) (LaurentPolynomial ℚ)`. -/
theorem not_isUnit_tSymmCartanMatrix_a1 : ¬IsUnit (tSymmCartanMatrix a1Datum) := by
  rintro ⟨U, hU⟩
  have hmul : tSymmCartanMatrix a1Datum *
      ((U⁻¹ : (Matrix (Fin 1) (Fin 1) (LaurentPolynomial ℚ))ˣ) :
        Matrix (Fin 1) (Fin 1) (LaurentPolynomial ℚ)) = 1 := by
    simpa [hU] using Units.mul_inv U
  have hent := congrFun (congrFun hmul 0) 0
  rw [Matrix.mul_apply, Matrix.one_apply_eq, Fin.sum_univ_one, tSymmCartanMatrix_diag] at hent
  rw [a1Datum_symmetrizer, Nat.cast_one, inv_one, map_one, mul_one] at hent
  exact not_isUnit_T_add_T_inv (isUnit_iff_exists_inv.mpr ⟨_, hent⟩)

/-- Non-simply-laced symmetrizable Cartan datum of type `B_2` on `Fin 2`, with Cartan matrix
`[[2, -1], [-2, 2]]` and symmetrizer `![2, 1]`. -/
def b2Datum : TauCeti.SymmetrizableDatum (Fin 2) where
  cartan := !![2, -1; -2, 2]
  diag i := by fin_cases i <;> rfl
  offDiag_nonpos i j hij := by fin_cases i <;> fin_cases j <;> simp_all
  zero_comm i j := by fin_cases i <;> fin_cases j <;> simp
  symmetrizer := ![2, 1]
  symmetrizer_pos i := by fin_cases i <;> decide
  symmetrizes i j := by fin_cases i <;> fin_cases j <;> rfl

@[simp] theorem b2Datum_cartan (i j : Fin 2) :
    b2Datum.cartan i j = (!![2, -1; -2, 2] : Matrix (Fin 2) (Fin 2) ℤ) i j := by
  with_unfolding_all rfl

@[simp] theorem b2Datum_symmetrizer (i : Fin 2) :
    b2Datum.symmetrizer i = (![2, 1] : Fin 2 → ℕ) i := by
  with_unfolding_all rfl

/-- Explicit symmetry witness for `tSymmCartanMatrix b2Datum`. -/
theorem tSymmCartanMatrix_b2_symm : (tSymmCartanMatrix b2Datum).IsSymm :=
  isSymm_tSymmCartanMatrix b2Datum

end Witnesses

end QuantizedCartan
