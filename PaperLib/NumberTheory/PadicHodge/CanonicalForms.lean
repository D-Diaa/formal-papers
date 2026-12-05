/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.PadicHodge.MatrixFrobNorm
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Canonical Frobenius Forms and Classification for Rank-Two Product-Ring Modules
Suffix norm concentration (`scalar_phiNorm_normalization`), $2 \times 2$ lower-triangularization
and Jordan normal form (`exists_conj_lowerTriMat2`, `exists_conj_jordan2`), intermediate Frobenius
shapes (`exists_shape_of_phi`), standard Frobenius canonical forms (`exists_standard_frob_form`,
`exists_standard_frob_form_basisIdemp`), and the F-semisimple / F-scalar / non-F-semisimple
classification with errata counterexamples and sharpness witnesses.

## Main declarations
* Scalar normalization: `firstCoordScalarVec`, `suffixNormMat`, `firstCoordMat`,
  `mul_mapMatrixFrobShift_suffixNormMat`, `suffixNormMatUnit`, `matrixPhiNorm_firstCoordMat`,
  `scalar_phiNorm_normalization`.
* Shapes: `exists_conj_lowerTriMat2`, `exists_conj_jordan2`, `coordSwapMat`, `shape_of_phi`,
  `IsIntermediateFrobShape`, `exists_shape_of_phi`, `exists_shape_of_phi_isAlgClosed`.
* Canonical forms: `traceNormVec`, `unipotent_trace_normalization_eq`, `IsStandardFrobWith`,
  `exists_standard_frob_form_basisIdemp`, `exists_standard_frob_form`,
  `exists_standard_frob_form_isAlgClosed`.
* Classification: `IsFSemisimple`, `IsFScalar`, `IsNonFSemisimple`, `IsStandardFrobMatrix`,
  `classification_trichotomy`, invariance, biconditionals, errata counterexamples, witnesses.
-/

@[expose] public section

namespace PadicHodge

local macro "MatN" : term => `(Matrix (Fin $(Lean.mkIdent `n)) (Fin $(Lean.mkIdent `n))
  (Fin $(Lean.mkIdent `f) → $(Lean.mkIdent `E)))
local macro "MatE" : term => `(Matrix (Fin $(Lean.mkIdent `n)) (Fin $(Lean.mkIdent `n))
  $(Lean.mkIdent `E))
local macro "Mat2" : term => `(Matrix (Fin 2) (Fin 2)
  (Fin $(Lean.mkIdent `f) → $(Lean.mkIdent `E)))
local macro "Mat2E" : term => `(Matrix (Fin 2) (Fin 2) $(Lean.mkIdent `E))
local macro "Mat2R" : term => `(Matrix (Fin 2) (Fin 2) $(Lean.mkIdent `R))
local macro "m2ext" : tactic => `(tactic| (ext i j; fin_cases i <;> fin_cases j <;> simp))

/-! ### 1. Suffix norm concentration and scalar norm normalization -/
section SuffixNormAndScalarNorm
variable {n f : ℕ} {E : Type*}
/-- Vector `(α, 1, ..., 1) : Fin f → E` equal to `α` at coordinate `0` and `1` elsewhere. -/
def firstCoordScalarVec [One E] (f : ℕ) (α : E) : Fin f → E := fun i ↦ if i.1 = 0 then α else 1

theorem firstCoordScalarVec_def [One E] (α : E) :
    firstCoordScalarVec f α = fun i ↦ if i.1 = 0 then α else 1 := rfl

@[simp, grind =] theorem firstCoordScalarVec_apply [One E] (α : E) (i : Fin f) :
    firstCoordScalarVec f α i = if i.1 = 0 then α else 1 := rfl

/-- For `0 < f`, the scalar Frobenius norm of `firstCoordScalarVec f α` is `α`. -/
@[simp, grind =] theorem phiNorm_firstCoordScalarVec [CommMonoid E] (hf : 0 < f) (α : E) :
    phiNorm (firstCoordScalarVec f α) = α := by
  rw [phiNorm_def, ← Finset.insert_erase (Finset.mem_univ (⟨0, hf⟩ : Fin f)),
    Finset.prod_insert (Finset.notMem_erase _ _), Finset.prod_eq_one fun j hj ↦ by
      simp [show j.1 ≠ 0 from fun h0 ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h0)], mul_one]; simp
section
variable [Semiring E]
/-- Suffix product matrix: `1` at `i = 0`, `matrixPhiNormAux (f - i.1) P` at `i > 0`. -/
def suffixNormMat (P : MatN) : MatN := fun r c i ↦
  if i.1 = 0 then (1 : MatE) r c else evalCoordMatrix (matrixPhiNormAux (f - i.1) P) i r c

/-- Matrix concentrating `N` at coordinate `0` and `1` at all `i > 0`. -/
def firstCoordMat (N : MatN) : MatN := fun r c i ↦
  if i.1 = 0 then evalCoordMatrix N i r c else (1 : MatE) r c

theorem evalCoordMatrix_suffixNormMat (P : MatN) (i : Fin f) : evalCoordMatrix (suffixNormMat P) i =
    if i.1 = 0 then 1 else evalCoordMatrix (matrixPhiNormAux (f - i.1) P) i := by
  ext r c; by_cases hi : i.1 = 0 <;> simp [suffixNormMat, hi]

theorem evalCoordMatrix_firstCoordMat (N : MatN) (i : Fin f) : evalCoordMatrix (firstCoordMat N) i =
    if i.1 = 0 then evalCoordMatrix N i else 1 := by
  ext r c; by_cases hi : i.1 = 0 <;> simp [firstCoordMat, hi]

/-- Intertwining identity `P * φ(suffixNormMat P) = suffixNormMat P * firstCoordMat (Nm_φ P)`. -/
theorem mul_mapMatrixFrobShift_suffixNormMat (P : MatN) :
    P * mapMatrixFrobShift (suffixNormMat P) = suffixNormMat P * firstCoordMat (matrixPhiNorm P) :=
  matrix_ext_evalCoordMatrix fun i ↦ by
    rw [evalCoordMatrix_mul, evalCoordMatrix_mapMatrixFrobShift, evalCoordMatrix_suffixNormMat,
      evalCoordMatrix_mul, evalCoordMatrix_suffixNormMat, evalCoordMatrix_firstCoordMat]
    by_cases hlt : i.1 + 1 < f
    · have hnext : (cyclicNext i).1 = i.1 + 1 := Nat.mod_eq_of_lt hlt
      rw [ite_eq_right (by omega : (cyclicNext i).1 ≠ 0), show evalCoordMatrix P i *
          evalCoordMatrix (matrixPhiNormAux (f - (cyclicNext i).1) P) (cyclicNext i) =
          evalCoordMatrix (matrixPhiNormAux (f - i.1) P) i by
        rw [← show f - (cyclicNext i).1 + 1 = f - i.1 by omega, matrixPhiNormAux_succ,
          evalCoordMatrix_mul, evalCoordMatrix_mapMatrixFrobShift]]
      by_cases hi0 : i.1 = 0 <;> simp [hi0, matrixPhiNorm_def]
    · have h0 : (cyclicNext i).1 = 0 := by
        rw [cyclicNext_val, show i.1 + 1 = f by have := i.2; omega, Nat.mod_self]
      rw [ite_eq_left h0,
        Matrix.mul_one]
      by_cases hi0 : i.1 = 0
      · simp [hi0, matrixPhiNorm_def, show f = 1 by have := i.2; omega]
      · simp [hi0, show f - i.1 = 1 by have := i.2; omega]

theorem isUnit_suffixNormMat (P : MatNˣ) : IsUnit (suffixNormMat P.1) :=
  (isUnit_matrix_iff_forall_evalCoordMatrix _).mpr fun i ↦ by
    rw [evalCoordMatrix_suffixNormMat]; split_ifs
    · exact isUnit_one
    · exact (isUnit_matrix_iff_forall_evalCoordMatrix _).mp (isUnit_matrixPhiNormAux P.isUnit _) i

/-- `suffixNormMat P.1` bundled as a matrix unit. -/
noncomputable def suffixNormMatUnit (P : MatNˣ) : MatNˣ := (isUnit_suffixNormMat P).unit

@[simp, grind =] theorem suffixNormMatUnit_val (P : MatNˣ) :
    (suffixNormMatUnit P).1 = suffixNormMat P.1 := (isUnit_suffixNormMat P).unit_spec

/-- Semilinear conjugation by `(suffixNormMatUnit P)⁻¹` concentrates `matrixPhiNorm P` at `0`. -/
theorem semilinearConj_inv_suffixNormMat (P : MatNˣ) :
    semilinearConj (suffixNormMatUnit P)⁻¹ P.1 = firstCoordMat (matrixPhiNorm P.1) :=
  semilinearConj_inv_of_mul_mapMatrixFrobShift <| by
    rw [suffixNormMatUnit_val]; exact mul_mapMatrixFrobShift_suffixNormMat P.1

private lemma matrixPhiNormAux_firstCoordMat (hf : 0 < f) (N : MatN) (k : ℕ) (hk : k ≤ f)
    (i : Fin f) : evalCoordMatrix (matrixPhiNormAux k (firstCoordMat N)) i =
      if 0 < k ∧ (i.1 = 0 ∨ f < i.1 + k) then evalCoordMatrix N ⟨0, hf⟩ else 1 := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [matrixPhiNormAux_succ, evalCoordMatrix_mul, evalCoordMatrix_mapMatrixFrobShift,
      evalCoordMatrix_firstCoordMat, ih (Nat.le_of_succ_le hk)]
    by_cases hi0 : i.1 = 0
    · obtain rfl : i = ⟨0, hf⟩ := Fin.ext hi0
      by_cases hf1 : 1 < f
      · rw [show (cyclicNext (⟨0, hf⟩ : Fin f)).1 = 1 from Nat.mod_eq_of_lt hf1, ite_eq_left rfl,
          ite_eq_right (by omega : ¬(0 < k ∧ (1 = 0 ∨ f < 1 + k))), Matrix.mul_one,
          ite_eq_left (by simp)]
      · obtain rfl : k = 0 := by omega
        simp
    · rw [ite_eq_right hi0, Matrix.one_mul]
      by_cases hlt : i.1 + 1 < f
      · rw [show (cyclicNext i).1 = i.1 + 1 from Nat.mod_eq_of_lt hlt]
        exact if_congr (by omega) rfl rfl
      · rw [show (cyclicNext i).1 = 0 by
          rw [cyclicNext_val, show i.1 + 1 = f by have := i.2; omega, Nat.mod_self]]
        exact if_congr (by have := i.2; omega) rfl rfl

/-- `matrixPhiNorm (firstCoordMat N)` is the constant matrix `constMat f (evalCoordMatrix N 0)`. -/
theorem matrixPhiNorm_firstCoordMat (hf : 0 < f) (N : MatN) :
    matrixPhiNorm (firstCoordMat N) = constMat f (evalCoordMatrix N ⟨0, hf⟩) :=
  matrix_ext_evalCoordMatrix fun i ↦ by
    rw [matrixPhiNorm_def, matrixPhiNormAux_firstCoordMat hf N f le_rfl i,
      evalCoordMatrix_constMat, ite_eq_left (by omega : 0 < f ∧ (i.1 = 0 ∨ f < i.1 + f))]

/-- Conjugating `P` by `(suffixNormMatUnit P)⁻¹` makes `matrixPhiNorm` constant across `Fin f`. -/
theorem matrixPhiNorm_semilinearConj_inv_suffixNormMat (hf : 0 < f) (P : MatNˣ) :
    matrixPhiNorm (semilinearConj (suffixNormMatUnit P)⁻¹ P.1) =
      constMat f (evalCoordMatrix (matrixPhiNorm P.1) ⟨0, hf⟩) := by
  rw [semilinearConj_inv_suffixNormMat, matrixPhiNorm_firstCoordMat hf]

theorem firstCoordMat_diagMat2_constVec (α δ : E) :
    firstCoordMat (diagMat2 (constVec f α) (constVec f δ)) =
      diagMat2 (firstCoordScalarVec f α) (firstCoordScalarVec f δ) :=
  matrix_ext_evalCoordMatrix fun i ↦ by
    rw [evalCoordMatrix_firstCoordMat, evalCoordMatrix_diagMat2, evalCoordMatrix_diagMat2]
    by_cases hi : i.1 = 0 <;> ext r c <;> fin_cases r <;> fin_cases c <;> simp [hi]

theorem firstCoordMat_lowerTriMat2_constVec_one (hf : 0 < f) (α : E) :
    firstCoordMat (lowerTriMat2 (constVec f α) (constVec f 1) (constVec f α)) =
      lowerTriMat2 (firstCoordScalarVec f α) (basisIdemp ⟨0, hf⟩) (firstCoordScalarVec f α) :=
  matrix_ext_evalCoordMatrix fun i ↦ by
    rw [evalCoordMatrix_firstCoordMat, evalCoordMatrix_lowerTriMat2, evalCoordMatrix_lowerTriMat2]
    by_cases hi : i.1 = 0
    · obtain rfl : i = ⟨0, hf⟩ := Fin.ext hi; m2ext
    · have hine : i ≠ ⟨0, hf⟩ := fun h ↦ hi (congr_arg Fin.val h)
      ext r c; fin_cases r <;> fin_cases c <;> simp [hi, hine]

/-- Every invertible $2 \times 2$ Frobenius matrix whose Frobenius norm is scalar $\alpha I_2$ is
semilinearly conjugate to $\mathrm{diag}((\alpha, 1, \dots, 1), (\alpha, 1, \dots, 1))$. -/
theorem scalar_phiNorm_normalization {P : Mat2ˣ} {α : E}
    (hnorm : matrixPhiNorm P.1 = diagMat2 (constVec f α) (constVec f α)) : ∃ Q : Mat2ˣ,
      semilinearConj Q P.1 = diagMat2 (firstCoordScalarVec f α) (firstCoordScalarVec f α) :=
  ⟨(suffixNormMatUnit P)⁻¹, by
    rw [semilinearConj_inv_suffixNormMat, hnorm, firstCoordMat_diagMat2_constVec]⟩
end
end SuffixNormAndScalarNorm
/-! ### 2. $2 \times 2$ lower-triangularization, Jordan form, and intermediate Frobenius shapes -/
section TriangularizationAndShape
variable {f : ℕ} {E : Type*}
private lemma conj_diagMat2_scalar {R : Type*} [CommSemiring R] (Q : Mat2Rˣ) (α : R) :
    Q.1 * diagMat2 α α * Q⁻¹.1 = diagMat2 α α := by
  have hc : Q.1 * diagMat2 α α = diagMat2 α α * Q.1 := by
    ext r c; fin_cases r <;> fin_cases c <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  rw [hc, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

private lemma eq_scalar_of_conj_eq_scalar {R : Type*} [CommSemiring R] {Q : Mat2Rˣ} {A : Mat2R}
    {α : R} (h : Q.1 * A * Q⁻¹.1 = diagMat2 α α) : A = diagMat2 α α := by
  calc A = (Q⁻¹.1 * Q.1) * A * (Q⁻¹.1 * Q.1) := by
          rw [Units.inv_mul, Matrix.one_mul, Matrix.mul_one]
    _ = Q⁻¹.1 * (Q.1 * A * Q⁻¹.1) * Q⁻¹⁻¹.1 := by simp only [inv_inv, Matrix.mul_assoc]
    _ = diagMat2 α α := by rw [h]; exact conj_diagMat2_scalar Q⁻¹ α

/-- Any $2 \times 2$ matrix over a field with a characteristic root is lower-triangularizable. -/
theorem exists_conj_lowerTriMat2 [Field E] (A : Mat2E) {μ : E}
    (hμ : μ ^ 2 - (A 0 0 + A 1 1) * μ + A.det = 0) :
    ∃ R : Mat2Eˣ, ∃ a c d : E, R.1 * A * R⁻¹.1 = lowerTriMat2 a c d := by
  by_cases hb : A 0 1 = 0
  · exact ⟨1, A 0 0, A 1 0, A 1 1, by ext i j; fin_cases i <;> fin_cases j <;> simp [hb]⟩
  · set a := A 0 0; set b := A 0 1; set c := A 1 0; set d := A 1 1
    have hbc : b * c = a * d - (a + d) * μ + μ ^ 2 := by
      rw [Matrix.det_fin_two A] at hμ; linear_combination -hμ
    let Rmat : Mat2E := Matrix.of fun i j ↦ match i, j with
      | 0, 0 => a - μ | 0, 1 => b | 1, 0 => 1 | 1, 1 => 0
    let Rinv : Mat2E := Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => b⁻¹ | 1, 1 => -(b⁻¹ * (a - μ))
    let R : Mat2Eˣ := ⟨Rmat, Rinv,
      by ext i j; fin_cases i <;> fin_cases j <;> simp [Rmat, Rinv, Matrix.mul_apply,
        Fin.sum_univ_two, mul_neg, ← mul_assoc, mul_inv_cancel₀ hb],
      by ext i j; fin_cases i <;> fin_cases j <;> simp [Rmat, Rinv, Matrix.mul_apply,
        Fin.sum_univ_two, inv_mul_cancel₀ hb]⟩
    refine ⟨R, a + d - μ, 1, μ, ?_⟩
    have hinter : R.1 * A = lowerTriMat2 (a + d - μ) 1 μ * R.1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [R, Rmat, Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply,
          Fin.sum_univ_two, Matrix.of_apply, lowerTriMat2_apply_00, lowerTriMat2_apply_01,
          lowerTriMat2_apply_10, lowerTriMat2_apply_11]
      · change (a - μ) * a + b * c = (a + d - μ) * (a - μ) + 0 * 1; linear_combination hbc
      · change (a - μ) * b + b * d = (a + d - μ) * b + 0 * 0; ring
      · change 1 * a + 0 * c = 1 * (a - μ) + μ * 1; ring
      · change 1 * b + 0 * d = 1 * b + μ * 0; ring
    rw [← Matrix.mul_one (lowerTriMat2 (a + d - μ) 1 μ), ← Units.mul_inv R, ← Matrix.mul_assoc,
      ← hinter]

/-- Jordan normal form for any $2 \times 2$ matrix over a field `E` with a characteristic root. -/
theorem exists_conj_jordan2 [Field E] (A : Mat2E) {μ : E}
    (hμ : μ ^ 2 - (A 0 0 + A 1 1) * μ + A.det = 0) :
    ∃ R : Mat2Eˣ, (∃ α δ : E, α ≠ δ ∧ R.1 * A * R⁻¹.1 = diagMat2 α δ) ∨
      (∃ α : E, R.1 * A * R⁻¹.1 = diagMat2 α α) ∨
      (∃ α : E, R.1 * A * R⁻¹.1 = lowerTriMat2 α 1 α) := by
  rcases exists_conj_lowerTriMat2 A hμ with ⟨R₁, a, c, d, hR₁⟩
  by_cases had : a = d
  · subst had; by_cases hc : c = 0
    · exact ⟨R₁, Or.inr (Or.inl ⟨a, by rw [hR₁, hc, diagMat2_eq_lowerTriMat2]⟩)⟩
    · let S := diagMat2Unit (1 : Eˣ) (Units.mk0 c⁻¹ (inv_ne_zero hc))
      refine ⟨S * R₁, Or.inr (Or.inr ⟨a, ?_⟩)⟩
      have hconj : S.1 * lowerTriMat2 a c a * S⁻¹.1 = lowerTriMat2 a 1 a := by
        rw [diagMat2Unit_val, diagMat2Unit_inv_val, diagMat2_eq_lowerTriMat2,
          diagMat2_eq_lowerTriMat2, lowerTriMat2_mul, lowerTriMat2_mul]
        congr 1; · simp
        · simp [hc]
        · rw [mul_comm _ a, mul_assoc, Units.mul_inv, mul_one]
      calc (S * R₁).1 * A * (S * R₁)⁻¹.1 = S.1 * (R₁.1 * A * R₁⁻¹.1) * S⁻¹.1 := by
            simp [Matrix.mul_assoc]
        _ = lowerTriMat2 a 1 a := by rw [hR₁, hconj]
  · let U := unipLowerTriMat2Unit (c / (d - a))
    have hda : d - a ≠ 0 := sub_ne_zero.mpr (Ne.symm had)
    refine ⟨U * R₁, Or.inl ⟨a, d, had, ?_⟩⟩
    have hinter : U.1 * lowerTriMat2 a c d = diagMat2 a d * U.1 := by
      rw [unipLowerTriMat2Unit_val, diagMat2_eq_lowerTriMat2, lowerTriMat2_mul, lowerTriMat2_mul]
      congr 1; · simp
      · field_simp [hda]; ring
      · simp
    calc (U * R₁).1 * A * (U * R₁)⁻¹.1 = U.1 * (R₁.1 * A * R₁⁻¹.1) * U⁻¹.1 := by
          simp [Matrix.mul_assoc]
      _ = diagMat2 a d := by rw [hR₁, hinter, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

/-- Over an algebraically closed field `E`, every $2 \times 2$ matrix has a characteristic root. -/
theorem exists_charRoot2_of_isAlgClosed [Field E] [IsAlgClosed E] (A : Mat2E) :
    ∃ μ : E, μ ^ 2 - (A 0 0 + A 1 1) * μ + A.det = 0 := by
  let p : Polynomial E :=
    Polynomial.X ^ 2 - Polynomial.C (A 0 0 + A 1 1) * Polynomial.X + Polynomial.C A.det
  have hdeg : p.degree ≠ 0 := by
    have hc : (-Polynomial.C (A 0 0 + A 1 1)).degree ≤ 0 := by
      rw [Polynomial.degree_neg]; exact Polynomial.degree_C_le
    have h2 : (-Polynomial.C (A 0 0 + A 1 1) * Polynomial.X + Polynomial.C A.det).degree <
        (Polynomial.X ^ 2 : Polynomial E).degree := by
      rw [Polynomial.degree_X_pow]
      exact lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt
        (lt_of_le_of_lt (Polynomial.degree_mul_le _ _)
          (lt_of_le_of_lt (add_le_add hc Polynomial.degree_X.le) (by decide)))
        (lt_of_le_of_lt Polynomial.degree_C_le (by decide)))
    rw [show p = Polynomial.X ^ 2 + (-Polynomial.C (A 0 0 + A 1 1) * Polynomial.X +
      Polynomial.C A.det) by ring, Polynomial.degree_add_eq_left_of_degree_lt h2,
      Polynomial.degree_X_pow]; decide
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_root p hdeg
  exact ⟨μ, by simpa [p, Polynomial.IsRoot] using hμ⟩

/-- Over an algebraically closed field `E`, every $2 \times 2$ matrix has a Jordan normal form. -/
theorem exists_conj_jordan2_isAlgClosed [Field E] [IsAlgClosed E] (A : Mat2E) :
    ∃ R : Mat2Eˣ, (∃ α δ : E, α ≠ δ ∧ R.1 * A * R⁻¹.1 = diagMat2 α δ) ∨
      (∃ α : E, R.1 * A * R⁻¹.1 = diagMat2 α α) ∨ (∃ α : E, R.1 * A * R⁻¹.1 = lowerTriMat2 α 1 α) :=
  let ⟨_, hμ⟩ := exists_charRoot2_of_isAlgClosed A; exists_conj_jordan2 A hμ

/-- Coordinatewise swap matrix acting as `1` where `αVec i = α` and `antiDiagMat2 1 1` else. -/
def coordSwapMat [Zero E] [One E] [DecidableEq E] (α : E) (αVec : Fin f → E) : Mat2 :=
  fun r c i ↦ if αVec i = α then (1 : Mat2E) r c else antiDiagMat2 (1 : E) 1 r c

/-- `coordSwapMat` bundled as a self-inverse matrix unit. -/
def coordSwapMatUnit [Semiring E] [DecidableEq E] (α : E) (αVec : Fin f → E) : Mat2ˣ :=
  have hsq : coordSwapMat α αVec * coordSwapMat α αVec = 1 :=
    matrix_ext_evalCoordMatrix fun i ↦ by
      rw [evalCoordMatrix_mul, evalCoordMatrix_one]
      by_cases h : αVec i = α <;> ext r c <;> fin_cases r <;> fin_cases c <;>
        simp [coordSwapMat, Matrix.mul_apply, Fin.sum_univ_two, h]
  ⟨coordSwapMat α αVec, coordSwapMat α αVec, hsq, hsq⟩

@[simp, grind =] theorem coordSwapMatUnit_val [Semiring E] [DecidableEq E]
    (α : E) (αVec : Fin f → E) : (coordSwapMatUnit α αVec).1 = coordSwapMat α αVec := rfl

@[simp, grind =] theorem coordSwapMatUnit_inv [Semiring E] [DecidableEq E]
    (α : E) (αVec : Fin f → E) : (coordSwapMatUnit α αVec)⁻¹ = coordSwapMatUnit α αVec := rfl

/-- Conjugating `diagMat2 αVec δVec` by `coordSwapMatUnit α αVec` aligns permuted pairs `(α, δ)`. -/
theorem coordSwapMat_conj_diag [Semiring E] [DecidableEq E] {α δ : E} {αVec δVec : Fin f → E}
    (h_pair : ∀ i, (αVec i = α ∧ δVec i = δ) ∨ (αVec i = δ ∧ δVec i = α)) :
    (coordSwapMatUnit α αVec).1 * diagMat2 αVec δVec * (coordSwapMatUnit α αVec)⁻¹.1 =
      diagMat2 (constVec f α) (constVec f δ) :=
  matrix_ext_evalCoordMatrix fun i ↦ by
    rcases h_pair i with ⟨ha, hd⟩ | ⟨ha, hd⟩
    · ext r c; fin_cases r <;> fin_cases c <;>
        simp [coordSwapMat, Matrix.mul_apply, Fin.sum_univ_two, ha, hd]
    · by_cases hα : αVec i = α
      · have hδ : δVec i = δ := by rw [hd, ← hα, ha]
        ext r c; fin_cases r <;> fin_cases c <;>
          simp [coordSwapMat, Matrix.mul_apply, Fin.sum_univ_two, hα, hδ]
      · have hδα : δ ≠ α := by rwa [ha] at hα
        ext r c; fin_cases r <;> fin_cases c <;>
          simp [coordSwapMat, Matrix.mul_apply, Fin.sum_univ_two, ha, hd, hδα]

/-- If `P` commutes with `diagMat2 (constVec f α) (constVec f δ)` (`α ≠ δ`), `P` is diagonal. -/
theorem comm_diagMat2_distinct_eq_diagMat2 [CommRing E] [IsDomain E] {α δ : E} (hne : α ≠ δ)
    (P : Mat2) (hcomm : P * diagMat2 (constVec f α) (constVec f δ) =
      diagMat2 (constVec f α) (constVec f δ) * P) : P = diagMat2 (P 0 0) (P 1 1) := by
  have h01 : P 0 1 = 0 := funext fun i ↦ by
    have h := congr_fun (congr_fun (congr_fun hcomm 0) 1) i
    simp only [Matrix.mul_apply, Fin.sum_univ_two, diagMat2_apply_00, diagMat2_apply_01,
      diagMat2_apply_11, Pi.add_apply, Pi.mul_apply, Pi.zero_apply, constVec_apply,
      mul_zero, zero_mul, add_zero, zero_add] at h
    exact (mul_eq_zero.mp (by linear_combination h : (δ - α) * P 0 1 i = 0)).resolve_left
      (sub_ne_zero.mpr hne.symm)
  have h10 : P 1 0 = 0 := funext fun i ↦ by
    have h := congr_fun (congr_fun (congr_fun hcomm 1) 0) i
    simp only [Matrix.mul_apply, Fin.sum_univ_two, diagMat2_apply_00, diagMat2_apply_10,
      diagMat2_apply_11, Pi.add_apply, Pi.mul_apply, Pi.zero_apply, constVec_apply,
      mul_zero, zero_mul, add_zero, zero_add] at h
    exact (mul_eq_zero.mp (by linear_combination h : (α - δ) * P 1 0 i = 0)).resolve_left
      (sub_ne_zero.mpr hne)
  ext r c; fin_cases r <;> fin_cases c <;> simp [h01, h10]

/-- Commuting with `lowerTriMat2 (constVec f α) (constVec f 1) _` forces lower-triangular. -/
theorem comm_lowerTriMat2_one_eq_lowerTriMat2 [CommRing E] (α : E) (P : Mat2)
    (hcomm : P * lowerTriMat2 (constVec f α) (constVec f 1) (constVec f α) =
      lowerTriMat2 (constVec f α) (constVec f 1) (constVec f α) * P) :
    P = lowerTriMat2 (P 0 0) (P 1 0) (P 0 0) := by
  have h01 : P 0 1 = 0 := funext fun i ↦ by
    have h := congr_fun (congr_fun (congr_fun hcomm 0) 0) i
    simp only [Matrix.mul_apply, Fin.sum_univ_two, lowerTriMat2_apply_00, lowerTriMat2_apply_01,
      lowerTriMat2_apply_10, Pi.add_apply, Pi.mul_apply, Pi.zero_apply, constVec_apply,
      mul_one, zero_mul, add_zero] at h
    simp only [Pi.zero_apply]; linear_combination h
  have hdiag : P 1 1 = P 0 0 := funext fun i ↦ by
    have h := congr_fun (congr_fun (congr_fun hcomm 1) 0) i
    simp only [Matrix.mul_apply, Fin.sum_univ_two, lowerTriMat2_apply_00, lowerTriMat2_apply_10,
      lowerTriMat2_apply_11, Pi.add_apply, Pi.mul_apply, constVec_apply, mul_one, one_mul] at h
    linear_combination h
  ext r c; fin_cases r <;> fin_cases c <;> simp [h01, hdiag]

/-- Intermediate Frobenius shapes from constant Jordan `matrixPhiNorm`. -/
theorem shape_of_phi [CommRing E] [IsDomain E] (hf : 0 < f) (P : Mat2ˣ) (α δ : E) :
    (α ≠ δ → matrixPhiNorm P.1 = diagMat2 (constVec f α) (constVec f δ) →
      P.1 = diagMat2 (P.1 0 0) (P.1 1 1) ∧ phiNorm (P.1 0 0) ≠ phiNorm (P.1 1 1)) ∧
    (matrixPhiNorm P.1 = lowerTriMat2 (constVec f α) (constVec f 1) (constVec f α) →
      P.1 = lowerTriMat2 (P.1 0 0) (P.1 1 0) (P.1 0 0) ∧ matrixPhiNorm P.1 1 0 = constVec f 1) ∧
    (matrixPhiNorm P.1 = diagMat2 (constVec f α) (constVec f α) → ∃ Q : Mat2ˣ,
      semilinearConj Q P.1 = diagMat2 (firstCoordScalarVec f α) (firstCoordScalarVec f α)) := by
  refine ⟨fun hne hnorm ↦ ?_, fun hnorm ↦ ?_, fun hnorm ↦ scalar_phiNorm_normalization hnorm⟩
  · have hc := mul_mapMatrixFrobShift_matrixPhiNorm P.1
    rw [hnorm, mapMatrixFrobShift_diagMat2, frobShift_constVec, frobShift_constVec] at hc
    have hd := comm_diagMat2_distinct_eq_diagMat2 hne P.1 hc
    refine ⟨hd, fun heq ↦ ?_⟩
    have hn' : matrixPhiNorm P.1 =
        diagMat2 (constVec f (phiNorm (P.1 0 0))) (constVec f (phiNorm (P.1 1 1))) := by
      conv_lhs => rw [hd]; exact matrixPhiNorm_diagMat2 (P.1 0 0) (P.1 1 1)
    rw [hnorm] at hn'; rcases diagMat2_injective hn' with ⟨h0, h1⟩
    exact hne (constVec_injective hf (h0.trans (congrArg (constVec f) heq) |>.trans h1.symm))
  · have hc := mul_mapMatrixFrobShift_matrixPhiNorm P.1
    rw [hnorm, mapMatrixFrobShift_lowerTriMat2, frobShift_constVec, frobShift_constVec] at hc
    exact ⟨comm_lowerTriMat2_one_eq_lowerTriMat2 α P.1 hc, by rw [hnorm]; rfl⟩

/-- Intermediate Frobenius shape predicate for `P` after basis change `Q`. -/
def IsIntermediateFrobShape [Field E] (P : Mat2) (Q : Mat2ˣ) : Prop :=
  (∃ α δ : E, α ≠ δ ∧ α ≠ 0 ∧ δ ≠ 0 ∧
    matrixPhiNorm (semilinearConj Q P) = diagMat2 (constVec f α) (constVec f δ) ∧
    semilinearConj Q P = diagMat2 (semilinearConj Q P 0 0) (semilinearConj Q P 1 1) ∧
    phiNorm (semilinearConj Q P 0 0) ≠ phiNorm (semilinearConj Q P 1 1)) ∨
  (∃ α : E, α ≠ 0 ∧ matrixPhiNorm P = diagMat2 (constVec f α) (constVec f α) ∧
    matrixPhiNorm (semilinearConj Q P) = diagMat2 (constVec f α) (constVec f α) ∧
    semilinearConj Q P = diagMat2 (firstCoordScalarVec f α) (firstCoordScalarVec f α)) ∨
  (∃ α : E, α ≠ 0 ∧ matrixPhiNorm (semilinearConj Q P) =
      lowerTriMat2 (constVec f α) (constVec f 1) (constVec f α) ∧ semilinearConj Q P =
      lowerTriMat2 (semilinearConj Q P 0 0) (semilinearConj Q P 1 0) (semilinearConj Q P 0 0))

theorem isIntermediateFrobShape_iff [Field E] (P : Mat2) (Q : Mat2ˣ) :
    IsIntermediateFrobShape P Q ↔ (∃ α δ : E, α ≠ δ ∧ α ≠ 0 ∧ δ ≠ 0 ∧
      matrixPhiNorm (semilinearConj Q P) = diagMat2 (constVec f α) (constVec f δ) ∧
      semilinearConj Q P = diagMat2 (semilinearConj Q P 0 0) (semilinearConj Q P 1 1) ∧
      phiNorm (semilinearConj Q P 0 0) ≠ phiNorm (semilinearConj Q P 1 1)) ∨
    (∃ α : E, α ≠ 0 ∧ matrixPhiNorm P = diagMat2 (constVec f α) (constVec f α) ∧
      matrixPhiNorm (semilinearConj Q P) = diagMat2 (constVec f α) (constVec f α) ∧
      semilinearConj Q P = diagMat2 (firstCoordScalarVec f α) (firstCoordScalarVec f α)) ∨
    (∃ α : E, α ≠ 0 ∧ matrixPhiNorm (semilinearConj Q P) =
      lowerTriMat2 (constVec f α) (constVec f 1) (constVec f α) ∧ semilinearConj Q P =
      lowerTriMat2 (semilinearConj Q P 0 0) (semilinearConj Q P 1 0) (semilinearConj Q P 0 0)) :=
  Iff.rfl

private lemma matrixPhiNorm_constMat_suffix [Semiring E] (hf : 0 < f) (P : Mat2ˣ) (R : Mat2Eˣ) :
    matrixPhiNorm (semilinearConj (Units.map (constMatRingHom 2 f E).toMonoidHom R *
        (suffixNormMatUnit P)⁻¹) P.1) =
      constMat f (R.1 * evalCoordMatrix (matrixPhiNorm P.1) ⟨0, hf⟩ * R⁻¹.1) := by
  rw [semilinearConj_mul, matrixPhiNorm_semilinearConj,
    matrixPhiNorm_semilinearConj_inv_suffixNormMat hf]
  change constMat f R.1 * constMat f (evalCoordMatrix (matrixPhiNorm P.1) ⟨0, hf⟩) *
    constMat f R⁻¹.1 = _; rw [← constMat_mul, ← constMat_mul]

/-- Intermediate Frobenius shapes from any characteristic root of `matrixPhiNorm P.1` at `0`. -/
theorem exists_shape_of_phi [Field E] (hf : 0 < f) (P : Mat2ˣ) {μ : E}
    (hμ : let A := evalCoordMatrix (matrixPhiNorm P.1) ⟨0, hf⟩
      μ ^ 2 - (A 0 0 + A 1 1) * μ + A.det = 0) :
    ∃ Q : Mat2ˣ, IsIntermediateFrobShape P.1 Q := by
  set A₀ := evalCoordMatrix (matrixPhiNorm P.1) ⟨0, hf⟩
  have hA₀ : IsUnit A₀ :=
    (isUnit_matrix_iff_forall_evalCoordMatrix _).mp (isUnit_matrixPhiNorm P.isUnit) ⟨0, hf⟩
  rcases exists_conj_jordan2 A₀ hμ with ⟨R, ⟨α, δ, hne, hR⟩ | ⟨α, hR⟩ | ⟨α, hR⟩⟩
  · let Q : Mat2ˣ := Units.map (constMatRingHom 2 f E).toMonoidHom R * (suffixNormMatUnit P)⁻¹
    have hnormQ : matrixPhiNorm (semilinearConj Q P.1) =
        diagMat2 (constVec f α) (constVec f δ) := by
      rw [matrixPhiNorm_constMat_suffix hf, hR, constMat_diagMat2]
    rcases (isUnit_diagMat2_iff α δ).mp (hR ▸ (R.isUnit.mul hA₀).mul R⁻¹.isUnit) with ⟨hα, hδ⟩
    have hs := (shape_of_phi hf (semilinearConjUnit Q P) α δ).1 hne hnormQ
    exact ⟨Q, Or.inl ⟨α, δ, hne, hα.ne_zero, hδ.ne_zero, hnormQ, hs.1, hs.2⟩⟩
  · have hA₀_s : A₀ = diagMat2 α α := eq_scalar_of_conj_eq_scalar hR
    have hα : α ≠ 0 := ((isUnit_diagMat2_iff α α).mp (hA₀_s ▸ hA₀)).1.ne_zero
    have h1 : matrixPhiNorm (semilinearConj (suffixNormMatUnit P)⁻¹ P.1) =
        diagMat2 (constVec f α) (constVec f α) := by
      rw [matrixPhiNorm_semilinearConj_inv_suffixNormMat hf]
      change constMat f A₀ = _; rw [hA₀_s, constMat_diagMat2]
    have hPn : matrixPhiNorm P.1 = diagMat2 (constVec f α) (constVec f α) :=
      eq_scalar_of_conj_eq_scalar (Q := (suffixNormMatUnit P)⁻¹) <|
        (matrixPhiNorm_semilinearConj (suffixNormMatUnit P)⁻¹ P.1).symm.trans h1
    exact ⟨(suffixNormMatUnit P)⁻¹, Or.inr (Or.inl ⟨α, hα, hPn, h1, by
      rw [semilinearConj_inv_suffixNormMat, hPn, firstCoordMat_diagMat2_constVec]⟩)⟩
  · let Q : Mat2ˣ := Units.map (constMatRingHom 2 f E).toMonoidHom R * (suffixNormMatUnit P)⁻¹
    have hnormQ : matrixPhiNorm (semilinearConj Q P.1) =
        lowerTriMat2 (constVec f α) (constVec f 1) (constVec f α) := by
      rw [matrixPhiNorm_constMat_suffix hf, hR, constMat_lowerTriMat2]
    have hα : α ≠ 0 :=
      ((isUnit_lowerTriMat2_iff α 1 α).mp (hR ▸ (R.isUnit.mul hA₀).mul R⁻¹.isUnit)).1.ne_zero
    exact ⟨Q, Or.inr (Or.inr ⟨α, hα, hnormQ,
      ((shape_of_phi hf (semilinearConjUnit Q P) α α).2.1 hnormQ).1⟩)⟩

/-- Over an algebraically closed field `E`, every invertible `P` has an intermediate shape. -/
theorem exists_shape_of_phi_isAlgClosed [Field E] [IsAlgClosed E] (hf : 0 < f) (P : Mat2ˣ) :
    ∃ Q : Mat2ˣ, IsIntermediateFrobShape P.1 Q :=
  let ⟨_, hμ⟩ := exists_charRoot2_of_isAlgClosed (evalCoordMatrix (matrixPhiNorm P.1) ⟨0, hf⟩)
  exists_shape_of_phi hf P hμ
end TriangularizationAndShape

/-! ### 3. Standard Frobenius canonical forms -/
section StandardCanonicalForms
variable {f : ℕ} {E : Type*}
/-- Lower-left vector `z_i = i * phiTrace γ - f * ∑_{j < i} γ j` for trace normalization. -/
def traceNormVec [CommRing E] (γ : Fin f → E) (i : Fin f) : E :=
  (i.1 : E) * phiTrace γ - (f : E) * ∑ j ∈ Finset.Iio i, γ j

theorem traceNormVec_def [CommRing E] (γ : Fin f → E) (i : Fin f) :
    traceNormVec γ i = (i.1 : E) * phiTrace γ - (f : E) * ∑ j ∈ Finset.Iio i, γ j := rfl

/-- `(f : E) * γ + frobShift (traceNormVec γ) = traceNormVec γ + constVec f (phiTrace γ)`. -/
theorem constVec_mul_add_frobShift_traceNormVec [CommRing E] (γ : Fin f → E) :
    constVec f (f : E) * γ + frobShift (traceNormVec γ) =
      traceNormVec γ + constVec f (phiTrace γ) := by
  ext i; simp only [Pi.add_apply, Pi.mul_apply, constVec_apply, frobShift_apply, traceNormVec_def]
  by_cases hlt : i.1 + 1 < f
  · have hIio : Finset.Iio (⟨i.1 + 1, hlt⟩ : Fin f) = insert i (Finset.Iio i) := by
      ext j; simp only [Finset.mem_Iio, Finset.mem_insert, Fin.lt_def, Fin.ext_iff]; omega
    rw [show cyclicNext i = ⟨i.1 + 1, hlt⟩ from Fin.ext (Nat.mod_eq_of_lt hlt), hIio,
      Finset.sum_insert (by simp)]; push_cast; ring
  · have hf : 0 < f := i.pos; have heq : i.1 + 1 = f := by have := i.2; omega
    have huniv : (Finset.univ : Finset (Fin f)) = insert i (Finset.Iio i) := by
      ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_Iio, Fin.lt_def,
        Fin.ext_iff, true_iff]; have := j.2; omega
    have hcast : (i.1 : E) + 1 = (f : E) := by rw [← Nat.cast_one, ← Nat.cast_add, heq]
    have hsum : phiTrace γ = γ i + ∑ j ∈ Finset.Iio i, γ j := by
      rw [phiTrace_def, huniv, Finset.sum_insert (by simp)]
    rw [show cyclicNext i = ⟨0, hf⟩ from Fin.ext (by rw [cyclicNext_val, heq, Nat.mod_self]),
      show Finset.Iio (⟨0, hf⟩ : Fin f) = ∅ by ext j; simp [Fin.lt_def], Finset.sum_empty]
    simp only [Nat.cast_zero, zero_mul, mul_zero, sub_zero, add_zero]
    linear_combination -(phiTrace γ) * hcast - (f : E) * hsum

/-- Corrected trace-normalization intertwining identity (fixing `α₁` factor & leading `0`). -/
theorem unipotent_trace_normalization_eq [CommRing E] (α₁ : E) (γ : Fin f → E) :
    lowerTriMat2 (constVec f α₁) γ (constVec f α₁) * mapMatrixFrobShift
      (lowerTriMat2 (constVec f (α₁ * (f : E))) (traceNormVec γ) (constVec f (α₁ * phiTrace γ))) =
    lowerTriMat2 (constVec f (α₁ * (f : E))) (traceNormVec γ) (constVec f (α₁ * phiTrace γ)) *
      lowerTriMat2 (constVec f α₁) (constVec f 1) (constVec f α₁) := by
  have hd := constVec_mul_add_frobShift_traceNormVec γ
  rw [mapMatrixFrobShift_lowerTriMat2, frobShift_constVec, frobShift_constVec,
    lowerTriMat2_mul, lowerTriMat2_mul]
  congr 1; · ext i; simp [mul_comm]
  · ext i; have hi := congr_fun hd i
    simp only [Pi.add_apply, Pi.mul_apply, constVec_apply] at hi ⊢; linear_combination α₁ * hi
  · ext i; simp [mul_comm]

/-- Standard Frobenius form parameterized by the non-F-semisimple lower-left entry `u₀`. -/
def IsStandardFrobWith [Semiring E] (u₀ : Fin f → E) (P : Mat2) : Prop :=
  (∃ α δ : E, α ≠ 0 ∧ δ ≠ 0 ∧ α ^ f ≠ δ ^ f ∧ P = diagMat2 (constVec f α) (constVec f δ)) ∨
  (∃ α : E, α ≠ 0 ∧ P = diagMat2 (constVec f α) (constVec f α)) ∨
  (∃ α : E, α ≠ 0 ∧ P = lowerTriMat2 (constVec f α) u₀ (constVec f α))

theorem isStandardFrobWith_iff [Semiring E] (u₀ : Fin f → E) (P : Mat2) : IsStandardFrobWith u₀ P ↔
    (∃ α δ : E, α ≠ 0 ∧ δ ≠ 0 ∧ α ^ f ≠ δ ^ f ∧ P = diagMat2 (constVec f α) (constVec f δ)) ∨
    (∃ α : E, α ≠ 0 ∧ P = diagMat2 (constVec f α) (constVec f α)) ∨
    (∃ α : E, α ≠ 0 ∧ P = lowerTriMat2 (constVec f α) u₀ (constVec f α)) := Iff.rfl
section
variable [Field E]
private def mkVecUnit (v : Fin f → E) (hv : ∀ i, v i ≠ 0) : (Fin f → E)ˣ :=
  ⟨v, fun i ↦ (v i)⁻¹, funext fun i ↦ mul_inv_cancel₀ (hv i), funext fun i ↦ inv_mul_cancel₀ (hv i)⟩

private lemma ne_zero_of_pow_eq (hf : 0 < f) {r u : E} (hu : u ≠ 0) (hr : r ^ f = u) : r ≠ 0 :=
  fun h ↦ hu (by rw [← hr, h, zero_pow hf.ne'])

private lemma normSolVec_data (hf : 0 < f) {a : Fin f → E} {α₁ : E} (hα₁ : α₁ ≠ 0)
    (ha : phiNorm a = α₁ ^ f) :
    (∀ i, normSolVec (constVec f α₁) a 1 i ≠ 0) ∧
      constVec f α₁ * normSolVec (constVec f α₁) a 1 =
        a * frobShift (normSolVec (constVec f α₁) a 1) := by
  have ha_ne : ∀ i, a i ≠ 0 := phiNorm_ne_zero_iff.mp (ha ▸ pow_ne_zero f hα₁)
  exact ⟨fun i ↦ by
      rw [normSolVec_apply, one_mul]; exact partialRatioProd_ne_zero (fun _ ↦ hα₁) ha_ne i,
    (mul_normSolVec_eq_mul_frobShift_iff hf ha_ne one_ne_zero).mpr (by rw [phiNorm_constVec, ha])⟩

/-- Normalize `diagMat2 a d` to `diagMat2 (constVec f α₁) (constVec f δ₁)`. -/
theorem exists_semilinearConj_diagMat2_constVec (hf : 0 < f) {a d : Fin f → E} {α₁ δ₁ : E}
    (hα₁ : α₁ ≠ 0) (hδ₁ : δ₁ ≠ 0) (ha : phiNorm a = α₁ ^ f) (hd : phiNorm d = δ₁ ^ f) :
    ∃ Q : Mat2ˣ, semilinearConj Q (diagMat2 a d) = diagMat2 (constVec f α₁) (constVec f δ₁) := by
  let x := normSolVec (constVec f α₁) a 1; let y := normSolVec (constVec f δ₁) d 1
  obtain ⟨hx_ne, hx_eq⟩ := normSolVec_data hf hα₁ ha
  obtain ⟨hy_ne, hy_eq⟩ := normSolVec_data hf hδ₁ hd
  refine ⟨(diagMat2Unit (mkVecUnit x hx_ne) (mkVecUnit y hy_ne))⁻¹,
    semilinearConj_inv_of_mul_mapMatrixFrobShift ?_⟩
  rw [diagMat2Unit_val, mapMatrixFrobShift_diagMat2, diagMat2_mul, diagMat2_mul]
  change diagMat2 (a * frobShift x) (d * frobShift y) =
    diagMat2 (x * constVec f α₁) (y * constVec f δ₁)
  rw [← hx_eq, ← hy_eq, mul_comm (constVec f α₁), mul_comm (constVec f δ₁)]

/-- Normalize `lowerTriMat2 (firstCoordScalarVec f (α₁ ^ f)) (basisIdemp 0) _` in all chars. -/
theorem exists_semilinearConj_lowerTriMat2_basisIdemp (hf : 0 < f) {α₁ : E} (hα₁ : α₁ ≠ 0) :
    ∃ Q : Mat2ˣ,
      semilinearConj Q (lowerTriMat2 (firstCoordScalarVec f (α₁ ^ f)) (basisIdemp ⟨0, hf⟩)
        (firstCoordScalarVec f (α₁ ^ f))) =
      lowerTriMat2 (constVec f α₁) (basisIdemp ⟨0, hf⟩) (constVec f α₁) := by
  let a := firstCoordScalarVec f (α₁ ^ f); let x := normSolVec (constVec f α₁) a 1
  obtain ⟨hx_ne, hx_eq⟩ := normSolVec_data hf hα₁ (phiNorm_firstCoordScalarVec hf (α₁ ^ f))
  let c₀ : E := frobShift x ⟨0, hf⟩
  have hu₀ : ∀ i, (constVec f c₀⁻¹ * x) i ≠ 0 :=
    fun i ↦ mul_ne_zero (inv_ne_zero (hx_ne (cyclicNext ⟨0, hf⟩))) (hx_ne i)
  refine ⟨(diagMat2Unit (mkVecUnit (constVec f c₀⁻¹ * x) hu₀) (mkVecUnit x hx_ne))⁻¹,
    semilinearConj_inv_of_mul_mapMatrixFrobShift ?_⟩
  rw [diagMat2Unit_val, diagMat2_eq_lowerTriMat2, mapMatrixFrobShift_lowerTriMat2,
    lowerTriMat2_mul, lowerTriMat2_mul]
  congr 1
  · change a * frobShift (constVec f c₀⁻¹ * x) = (constVec f c₀⁻¹ * x) * constVec f α₁
    rw [frobShift_mul, frobShift_constVec, ← mul_assoc, mul_comm a, mul_assoc, ← hx_eq]; ring
  · ext i; simp only [frobShift_zero, mul_zero, add_zero, zero_mul, zero_add, Pi.mul_apply]
    change basisIdemp (⟨0, hf⟩ : Fin f) i * frobShift (constVec f c₀⁻¹ * x) i =
      x i * basisIdemp (⟨0, hf⟩ : Fin f) i
    rw [frobShift_mul, frobShift_constVec, Pi.mul_apply, constVec_apply]
    by_cases hi : i = ⟨0, hf⟩
    · subst hi; have hx0 : x ⟨0, hf⟩ = 1 := normSolVec_zero_idx hf (constVec f α₁) a 1
      have hc : x (cyclicNext ⟨0, hf⟩) ≠ 0 := hx_ne (cyclicNext ⟨0, hf⟩)
      rw [hx0]; simp [basisIdemp_apply, c₀, hc]
    · simp [basisIdemp_apply, hi]
  · change a * frobShift x = x * constVec f α₁; rw [← hx_eq, mul_comm]

/-- When `(f : E) ≠ 0`, normalize `lowerTriMat2 (constVec f α₁) γ (constVec f α₁)`. -/
theorem exists_semilinearConj_lowerTriMat2_constVec_one (hfE : (f : E) ≠ 0) {α₁ : E}
    (hα₁ : α₁ ≠ 0) {γ : Fin f → E} (hγ : phiTrace γ ≠ 0) :
    ∃ Q : Mat2ˣ, semilinearConj Q (lowerTriMat2 (constVec f α₁) γ (constVec f α₁)) =
      lowerTriMat2 (constVec f α₁) (constVec f 1) (constVec f α₁) :=
  let M : Mat2ˣ := lowerTriMat2Unit
    (mkVecUnit (constVec f (α₁ * (f : E))) fun _ ↦ mul_ne_zero hα₁ hfE)
    (mkVecUnit (constVec f (α₁ * phiTrace γ)) fun _ ↦ mul_ne_zero hα₁ hγ) (traceNormVec γ)
  ⟨M⁻¹, semilinearConj_inv_of_mul_mapMatrixFrobShift (M := M)
    (unipotent_trace_normalization_eq α₁ γ)⟩

/-- From constant diagonal `matrixPhiNorm`, reduce `P` to `diagMat2 (constVec f α₁) _`. -/
theorem exists_semilinearConj_of_matrixPhiNorm_diag (hf : 0 < f) (P : Mat2ˣ) {α₁ δ₁ : E}
    (hα₁ : α₁ ≠ 0) (hδ₁ : δ₁ ≠ 0)
    (hnorm : matrixPhiNorm P.1 = diagMat2 (constVec f (α₁ ^ f)) (constVec f (δ₁ ^ f))) :
    ∃ Q : Mat2ˣ, semilinearConj Q P.1 = diagMat2 (constVec f α₁) (constVec f δ₁) :=
  let ⟨M, hM⟩ := exists_semilinearConj_diagMat2_constVec hf hα₁ hδ₁
    (phiNorm_firstCoordScalarVec hf (α₁ ^ f)) (phiNorm_firstCoordScalarVec hf (δ₁ ^ f))
  ⟨M * (suffixNormMatUnit P)⁻¹, by
    rw [semilinearConj_mul, semilinearConj_inv_suffixNormMat, hnorm,
      firstCoordMat_diagMat2_constVec, hM]⟩

/-- From constant Jordan `matrixPhiNorm`, reduce `P` to `basisIdemp ⟨0, hf⟩` form. -/
theorem exists_semilinearConj_of_matrixPhiNorm_jordan_basisIdemp (hf : 0 < f) (P : Mat2ˣ) {α₁ : E}
    (hα₁ : α₁ ≠ 0) (hnorm : matrixPhiNorm P.1 =
      lowerTriMat2 (constVec f (α₁ ^ f)) (constVec f 1) (constVec f (α₁ ^ f))) :
    ∃ Q : Mat2ˣ, semilinearConj Q P.1 =
      lowerTriMat2 (constVec f α₁) (basisIdemp ⟨0, hf⟩) (constVec f α₁) :=
  let ⟨M, hM⟩ := exists_semilinearConj_lowerTriMat2_basisIdemp hf hα₁
  ⟨M * (suffixNormMatUnit P)⁻¹, by
    rw [semilinearConj_mul, semilinearConj_inv_suffixNormMat, hnorm,
      firstCoordMat_lowerTriMat2_constVec_one hf, hM]⟩

/-- Standard Frobenius canonical forms in arbitrary characteristic. -/
theorem exists_standard_frob_form_basisIdemp (hf : 0 < f) (P : Mat2ˣ) {μ : E}
    (hμ : let A := evalCoordMatrix (matrixPhiNorm P.1) ⟨0, hf⟩
      μ ^ 2 - (A 0 0 + A 1 1) * μ + A.det = 0)
    (h_roots : ∀ u : E, u ≠ 0 → ∃ r : E, r ^ f = u) :
    ∃ Q : Mat2ˣ, IsStandardFrobWith (basisIdemp ⟨0, hf⟩) (semilinearConj Q P.1) := by
  rcases exists_shape_of_phi hf P hμ with
    ⟨Q₀, ⟨α, δ, hne, hα, hδ, hnorm, _, _⟩ | ⟨α, hα, hPn, _, _⟩ | ⟨α, hα, hnorm, _⟩⟩
  · obtain ⟨α₁, rfl⟩ := h_roots α hα; obtain ⟨δ₁, rfl⟩ := h_roots δ hδ
    have hα₁ := ne_zero_of_pow_eq hf hα rfl; have hδ₁ := ne_zero_of_pow_eq hf hδ rfl
    obtain ⟨Q₁, hQ₁⟩ := exists_semilinearConj_of_matrixPhiNorm_diag hf (semilinearConjUnit Q₀ P)
      hα₁ hδ₁ hnorm
    exact ⟨Q₁ * Q₀, Or.inl ⟨α₁, δ₁, hα₁, hδ₁, hne, by rw [semilinearConj_mul]; exact hQ₁⟩⟩
  · obtain ⟨α₁, rfl⟩ := h_roots α hα; have hα₁ := ne_zero_of_pow_eq hf hα rfl
    obtain ⟨Q₁, hQ₁⟩ := exists_semilinearConj_of_matrixPhiNorm_diag hf P hα₁ hα₁ hPn
    exact ⟨Q₁, Or.inr (Or.inl ⟨α₁, hα₁, hQ₁⟩)⟩
  · obtain ⟨α₁, rfl⟩ := h_roots α hα; have hα₁ := ne_zero_of_pow_eq hf hα rfl
    obtain ⟨Q₁, hQ₁⟩ := exists_semilinearConj_of_matrixPhiNorm_jordan_basisIdemp hf
      (semilinearConjUnit Q₀ P) hα₁ hnorm
    exact ⟨Q₁ * Q₀, Or.inr (Or.inr ⟨α₁, hα₁, by rw [semilinearConj_mul]; exact hQ₁⟩)⟩

/-- Standard Frobenius canonical forms when `(f : E) ≠ 0`. -/
theorem exists_standard_frob_form (hf : 0 < f) (hfE : (f : E) ≠ 0) (P : Mat2ˣ) {μ : E}
    (hμ : let A := evalCoordMatrix (matrixPhiNorm P.1) ⟨0, hf⟩
      μ ^ 2 - (A 0 0 + A 1 1) * μ + A.det = 0)
    (h_roots : ∀ u : E, u ≠ 0 → ∃ r : E, r ^ f = u) :
    ∃ Q : Mat2ˣ, IsStandardFrobWith (constVec f 1) (semilinearConj Q P.1) := by
  rcases exists_standard_frob_form_basisIdemp hf P hμ h_roots with
    ⟨Q, ⟨α, δ, h1⟩ | ⟨α, h2⟩ | ⟨α, hα, h3⟩⟩
  · exact ⟨Q, Or.inl ⟨α, δ, h1⟩⟩
  · exact ⟨Q, Or.inr (Or.inl ⟨α, h2⟩)⟩
  · obtain ⟨Q₂, hQ₂⟩ := exists_semilinearConj_lowerTriMat2_constVec_one hfE hα
      (γ := basisIdemp ⟨0, hf⟩) (by rw [phiTrace_basisIdemp]; exact one_ne_zero)
    exact ⟨Q₂ * Q, Or.inr (Or.inr ⟨α, hα, by rw [semilinearConj_mul, h3, hQ₂]⟩)⟩

/-- Algebraically closed standard Frobenius form (arbitrary characteristic). -/
theorem exists_standard_frob_form_isAlgClosed [IsAlgClosed E] (hf : 0 < f) (P : Mat2ˣ) :
    ∃ Q : Mat2ˣ, IsStandardFrobWith (basisIdemp ⟨0, hf⟩) (semilinearConj Q P.1) :=
  let ⟨_, hμ⟩ := exists_charRoot2_of_isAlgClosed (evalCoordMatrix (matrixPhiNorm P.1) ⟨0, hf⟩)
  exists_standard_frob_form_basisIdemp hf P hμ fun u _ ↦ IsAlgClosed.exists_pow_nat_eq u hf

/-- Algebraically closed constant-entry standard Frobenius form when `(f : E) ≠ 0`. -/
theorem exists_standard_frob_form_isAlgClosed_of_natCast_ne_zero [IsAlgClosed E] (hf : 0 < f)
    (hfE : (f : E) ≠ 0) (P : Mat2ˣ) :
    ∃ Q : Mat2ˣ, IsStandardFrobWith (constVec f 1) (semilinearConj Q P.1) :=
  let ⟨_, hμ⟩ := exists_charRoot2_of_isAlgClosed (evalCoordMatrix (matrixPhiNorm P.1) ⟨0, hf⟩)
  exists_standard_frob_form hf hfE P hμ fun u _ ↦ IsAlgClosed.exists_pow_nat_eq u hf
end
end StandardCanonicalForms

/-! ### 4. F-semisimple, F-scalar, and non-F-semisimple classification -/
section Classification
variable {f : ℕ} {E : Type*}
section
variable [Semiring E]
/-- `P` is **F-semisimple** if `matrixPhiNorm P` is conjugate to a constant invertible diagonal. -/
def IsFSemisimple (P : Mat2) : Prop := ∃ Q : Mat2ˣ, ∃ α δ : Eˣ,
  Q.1 * matrixPhiNorm P * Q⁻¹.1 = diagMat2 (constVec f α.1) (constVec f δ.1)

/-- `P` is **F-scalar** if `matrixPhiNorm P` is a constant invertible scalar matrix. -/
def IsFScalar (P : Mat2) : Prop :=
  ∃ α : Eˣ, matrixPhiNorm P = diagMat2 (constVec f α.1) (constVec f α.1)

/-- `P` is **non-F-semisimple** if it is invertible and not F-semisimple. -/
def IsNonFSemisimple (P : Mat2) : Prop := IsUnit P ∧ ¬ IsFSemisimple P

theorem isFSemisimple_iff (P : Mat2) : IsFSemisimple P ↔ ∃ Q : Mat2ˣ, ∃ α δ : Eˣ,
    Q.1 * matrixPhiNorm P * Q⁻¹.1 = diagMat2 (constVec f α.1) (constVec f δ.1) := Iff.rfl

theorem isFScalar_iff (P : Mat2) : IsFScalar P ↔
    ∃ α : Eˣ, matrixPhiNorm P = diagMat2 (constVec f α.1) (constVec f α.1) := Iff.rfl

theorem isNonFSemisimple_iff (P : Mat2) :
    IsNonFSemisimple P ↔ IsUnit P ∧ ¬ IsFSemisimple P := Iff.rfl

/-- Standard Frobenius matrix in the F-semisimple non-F-scalar case. -/
def IsStandardFrobCase1 (P : Mat2) (α δ : Eˣ) : Prop :=
  α.1 ^ f ≠ δ.1 ^ f ∧ P = diagMat2 (constVec f α.1) (constVec f δ.1)

/-- Standard Frobenius matrix in the F-scalar case. -/
def IsStandardFrobCase2 (P : Mat2) (α : Eˣ) : Prop :=
  P = diagMat2 (constVec f α.1) (constVec f α.1)

/-- Standard Frobenius matrix in the non-F-semisimple case (`constVec f 1` or `basisIdemp 0`). -/
def IsStandardFrobCase3 (P : Mat2) (α : Eˣ) (u₀ : Fin f → E) : Prop :=
  (u₀ = constVec f 1 ∨ ∃ hf : 0 < f, u₀ = basisIdemp ⟨0, hf⟩) ∧
    P = lowerTriMat2 (constVec f α.1) u₀ (constVec f α.1)

/-- `P` is a **standard Frobenius matrix** if it belongs to one of the three standard shapes. -/
def IsStandardFrobMatrix (P : Mat2) : Prop :=
  (∃ α δ : Eˣ, IsStandardFrobCase1 P α δ) ∨ (∃ α : Eˣ, IsStandardFrobCase2 P α) ∨
    (∃ (α : Eˣ) (u₀ : Fin f → E), IsStandardFrobCase3 P α u₀)

theorem IsFScalar.isFSemisimple {P : Mat2} (h : IsFScalar P) : IsFSemisimple P :=
  let ⟨α, hα⟩ := h; ⟨1, α, α, by simp [hα]⟩

theorem IsNonFSemisimple.not_isFSemisimple {P : Mat2} (h : IsNonFSemisimple P) :
    ¬ IsFSemisimple P := h.2

theorem IsNonFSemisimple.not_isFScalar {P : Mat2} (h : IsNonFSemisimple P) : ¬ IsFScalar P :=
  fun hs ↦ h.2 hs.isFSemisimple

/-- Exhaustive three-way partition of invertible matrices. -/
theorem classification_trichotomy {P : Mat2} (hP : IsUnit P) :
    IsFScalar P ∨ (IsFSemisimple P ∧ ¬ IsFScalar P) ∨ IsNonFSemisimple P :=
  (em (IsFSemisimple P)).elim
    (fun hss ↦ (em (IsFScalar P)).elim Or.inl fun hsc ↦ Or.inr (Or.inl ⟨hss, hsc⟩))
    fun hnss ↦ Or.inr (Or.inr ⟨hP, hnss⟩)

/-- Basis-change invariance of `IsFSemisimple`. -/
@[simp, grind =] theorem isFSemisimple_semilinearConj_iff (Q : Mat2ˣ) (P : Mat2) :
    IsFSemisimple (semilinearConj Q P) ↔ IsFSemisimple P :=
  ⟨fun ⟨Q₁, α, δ, h⟩ ↦ ⟨Q₁ * Q, α, δ, by
     rw [matrixPhiNorm_semilinearConj] at h; simpa [Matrix.mul_assoc] using h⟩,
   fun ⟨Q₁, α, δ, h⟩ ↦ ⟨Q₁ * Q⁻¹, α, δ, by
     rw [matrixPhiNorm_semilinearConj]
     calc (Q₁ * Q⁻¹).1 * (Q.1 * matrixPhiNorm P * Q⁻¹.1) * (Q₁ * Q⁻¹)⁻¹.1
         = Q₁.1 * (Q⁻¹.1 * Q.1) * matrixPhiNorm P * (Q⁻¹.1 * Q.1) * Q₁⁻¹.1 := by
           simp [Matrix.mul_assoc]
       _ = diagMat2 (constVec f α.1) (constVec f δ.1) := by
           rw [Units.inv_mul, Matrix.mul_one, Matrix.mul_one, h]⟩⟩

/-- Basis-change invariance of `IsNonFSemisimple`. -/
@[simp, grind =] theorem isNonFSemisimple_semilinearConj_iff (Q : Mat2ˣ) (P : Mat2) :
    IsNonFSemisimple (semilinearConj Q P) ↔ IsNonFSemisimple P := by
  rw [isNonFSemisimple_iff, isNonFSemisimple_iff, isUnit_semilinearConj_iff,
    isFSemisimple_semilinearConj_iff]
end
section
variable [CommSemiring E]
/-- Basis-change invariance of `IsFScalar`. -/
@[simp, grind =] theorem isFScalar_semilinearConj_iff (Q : Mat2ˣ) (P : Mat2) :
    IsFScalar (semilinearConj Q P) ↔ IsFScalar P :=
  ⟨fun ⟨α, h⟩ ↦ ⟨α, eq_scalar_of_conj_eq_scalar (matrixPhiNorm_semilinearConj Q P ▸ h)⟩,
   fun ⟨α, h⟩ ↦ ⟨α, by rw [matrixPhiNorm_semilinearConj, h, conj_diagMat2_scalar]⟩⟩

theorem isFSemisimple_diagMat2_constVec (α δ : Eˣ) :
    IsFSemisimple (diagMat2 (constVec f α.1) (constVec f δ.1)) :=
  ⟨1, α ^ f, δ ^ f, by simp [phiNorm_constVec]⟩

theorem isFScalar_diagMat2_constVec (α : Eˣ) :
    IsFScalar (diagMat2 (constVec f α.1) (constVec f α.1)) := ⟨α ^ f, by simp [phiNorm_constVec]⟩
end
section
variable [Field E]
/-- Over a field (`0 < f`), `lowerTriMat2 (constVec f α) γ (constVec f α)` is non-F-semisimple
whenever `α ≠ 0` and `phiTrace γ ≠ 0`. -/
theorem isNonFSemisimple_lowerTriMat2_const (hf : 0 < f) {α : E} (hα : α ≠ 0) {γ : Fin f → E}
    (hγ : phiTrace γ ≠ 0) : IsNonFSemisimple (lowerTriMat2 (constVec f α) γ (constVec f α)) := by
  refine ⟨(isUnit_matrix_iff_forall_det_ne_zero _).mpr fun i ↦ by
      simp [evalCoordMatrix_lowerTriMat2, det_lowerTriMat2, hα], ?_⟩
  rintro ⟨Q, β, δ, hQ⟩
  let N := matrixPhiNorm (lowerTriMat2 (constVec f α) γ (constVec f α))
  let S := diagMat2 (constVec f (α ^ f)) (constVec f (α ^ f))
  have hN := matrixPhiNorm_lowerTriMat2_const hf α γ
  have hNS_sq : (N - S) * (N - S) = 0 := by
    rw [show N - S = lowerTriMat2 0 (constVec f (α ^ (f - 1) * phiTrace γ)) 0 by
      dsimp only [N, S]; rw [hN, diagMat2_eq_lowerTriMat2, lowerTriMat2_sub, sub_self, sub_zero],
      lowerTriMat2_mul]; simp
  have hDS_sq : (diagMat2 (constVec f β.1) (constVec f δ.1) - S) *
      (diagMat2 (constVec f β.1) (constVec f δ.1) - S) = 0 := by
    rw [show diagMat2 (constVec f β.1) (constVec f δ.1) - S = Q.1 * (N - S) * Q⁻¹.1 by
      rw [Matrix.mul_sub, Matrix.sub_mul, conj_diagMat2_scalar Q (constVec f (α ^ f)), hQ]]
    calc Q.1 * (N - S) * Q⁻¹.1 * (Q.1 * (N - S) * Q⁻¹.1)
        = Q.1 * ((N - S) * ((Q⁻¹.1 * Q.1) * (N - S))) * Q⁻¹.1 := by simp [Matrix.mul_assoc]
      _ = 0 := by rw [Units.inv_mul, Matrix.one_mul, hNS_sq, Matrix.mul_zero, Matrix.zero_mul]
  rw [show diagMat2 (constVec f β.1) (constVec f δ.1) - S =
      diagMat2 (constVec f (β.1 - α ^ f)) (constVec f (δ.1 - α ^ f)) by
    dsimp [S]; rw [diagMat2_sub]; ext r c i; fin_cases r <;> fin_cases c <;> simp, diagMat2_mul]
    at hDS_sq
  have hβ : β.1 = α ^ f := sub_eq_zero.mp <| mul_self_eq_zero.mp <| by
    simpa using congr_fun (congr_fun (congr_fun hDS_sq 0) 0) ⟨0, hf⟩
  have hδ : δ.1 = α ^ f := sub_eq_zero.mp <| mul_self_eq_zero.mp <| by
    simpa using congr_fun (congr_fun (congr_fun hDS_sq 1) 1) ⟨0, hf⟩
  have hNS : N = S := eq_scalar_of_conj_eq_scalar (by simpa [hβ, hδ] using hQ)
  have h10 := congr_fun (congr_fun (congr_fun (hN.symm.trans hNS) 1) 0) ⟨0, hf⟩
  exact mul_ne_zero (pow_ne_zero (f - 1) hα) hγ (by simpa [S] using h10)

/-- `IsFScalar P` iff `P` is semilinearly conjugate to an F-scalar standard form. -/
theorem isFScalar_iff_exists_standard_case2 (hf : 0 < f) (P : Mat2ˣ)
    (h_roots : ∀ u : E, u ≠ 0 → ∃ r : E, r ^ f = u) :
    IsFScalar P.1 ↔ ∃ (Q : Mat2ˣ) (α : Eˣ), IsStandardFrobCase2 (semilinearConj Q P.1) α :=
  ⟨fun ⟨α, hnorm⟩ ↦ by
    obtain ⟨α₁, hpow⟩ := h_roots α.1 α.ne_zero
    have hα₁ := ne_zero_of_pow_eq hf α.ne_zero hpow
    obtain ⟨Q, hQ⟩ := exists_semilinearConj_of_matrixPhiNorm_diag hf P hα₁ hα₁ (hpow ▸ hnorm)
    exact ⟨Q, Units.mk0 α₁ hα₁, hQ⟩,
   fun ⟨Q, α, hQ⟩ ↦ (isFScalar_semilinearConj_iff Q P.1).mp (hQ ▸ isFScalar_diagMat2_constVec α)⟩

/-- `IsFSemisimple P` iff `P` is semilinearly conjugate to a diagonal standard form. -/
theorem isFSemisimple_iff_exists_standard_diag (hf : 0 < f) (P : Mat2ˣ)
    (h_roots : ∀ u : E, u ≠ 0 → ∃ r : E, r ^ f = u) :
    IsFSemisimple P.1 ↔ ∃ Q : Mat2ˣ,
      (∃ α δ : Eˣ, IsStandardFrobCase1 (semilinearConj Q P.1) α δ) ∨
      (∃ α : Eˣ, IsStandardFrobCase2 (semilinearConj Q P.1) α) := by
  refine ⟨fun ⟨Q₀, α, δ, hQ₀⟩ ↦ ?_, fun ⟨Q, h⟩ ↦ ?_⟩
  · have hn₀ : matrixPhiNorm (semilinearConjUnit Q₀ P).1 =
        diagMat2 (constVec f α.1) (constVec f δ.1) := by
      rw [semilinearConjUnit_val, matrixPhiNorm_semilinearConj, hQ₀]
    obtain ⟨α₁, hαp⟩ := h_roots α.1 α.ne_zero; obtain ⟨δ₁, hδp⟩ := h_roots δ.1 δ.ne_zero
    have hα₁ := ne_zero_of_pow_eq hf α.ne_zero hαp; have hδ₁ := ne_zero_of_pow_eq hf δ.ne_zero hδp
    by_cases hpow : α₁ ^ f = δ₁ ^ f
    · obtain ⟨Q₂, hQ₂⟩ := exists_semilinearConj_of_matrixPhiNorm_diag hf (semilinearConjUnit Q₀ P)
        hα₁ hα₁ (by rw [hn₀, ← hαp, ← hδp, ← hpow])
      exact ⟨Q₂ * Q₀, Or.inr ⟨Units.mk0 α₁ hα₁, by rw [semilinearConj_mul]; exact hQ₂⟩⟩
    · obtain ⟨Q₁, hQ₁⟩ := exists_semilinearConj_of_matrixPhiNorm_diag hf (semilinearConjUnit Q₀ P)
        hα₁ hδ₁ (by rw [hn₀, hαp, hδp])
      exact ⟨Q₁ * Q₀, Or.inl ⟨Units.mk0 α₁ hα₁, Units.mk0 δ₁ hδ₁, hpow,
        by rw [semilinearConj_mul]; exact hQ₁⟩⟩
  · rcases h with ⟨α, δ, _, h⟩ | ⟨α, h⟩
    · exact (isFSemisimple_semilinearConj_iff Q P.1).mp (h ▸ isFSemisimple_diagMat2_constVec α δ)
    · exact (isFSemisimple_semilinearConj_iff Q P.1).mp (h ▸ isFSemisimple_diagMat2_constVec α α)

/-- `IsFSemisimple P ∧ ¬ IsFScalar P` iff `P` is semilinearly conjugate to a diagonal standard form
with distinct Frobenius norms (`IsStandardFrobCase1`). -/
theorem isFSemisimple_not_isFScalar_iff_exists_standard_case1 (hf : 0 < f) (P : Mat2ˣ)
    (h_roots : ∀ u : E, u ≠ 0 → ∃ r : E, r ^ f = u) :
    (IsFSemisimple P.1 ∧ ¬ IsFScalar P.1) ↔
      ∃ (Q : Mat2ˣ) (α δ : Eˣ), IsStandardFrobCase1 (semilinearConj Q P.1) α δ := by
  refine ⟨fun ⟨hss, hnsc⟩ ↦ ?_, fun ⟨Q, α, δ, hne, h⟩ ↦ ?_⟩
  · rcases (isFSemisimple_iff_exists_standard_diag hf P h_roots).mp hss with
      ⟨Q, ⟨α, δ, h1⟩ | ⟨α, h2⟩⟩
    · exact ⟨Q, α, δ, h1⟩
    · exact absurd ((isFScalar_iff_exists_standard_case2 hf P h_roots).mpr ⟨Q, α, h2⟩) hnsc
  · refine ⟨(isFSemisimple_semilinearConj_iff Q P.1).mp (h ▸ isFSemisimple_diagMat2_constVec α δ),
      fun hsc ↦ ?_⟩
    rcases (isFScalar_semilinearConj_iff Q P.1).mpr hsc with ⟨β, hβ⟩
    rw [h, matrixPhiNorm_diagMat2, phiNorm_constVec, phiNorm_constVec] at hβ
    rcases diagMat2_injective hβ with ⟨h0, h1⟩
    exact hne (constVec_injective hf (h0.trans h1.symm))

/-- `IsNonFSemisimple P` iff `P` is semilinearly conjugate to `basisIdemp 0` form. -/
theorem isNonFSemisimple_iff_exists_standard_lowerTri_basisIdemp (hf : 0 < f) (P : Mat2ˣ) {μ : E}
    (hμ : let A := evalCoordMatrix (matrixPhiNorm P.1) ⟨0, hf⟩
      μ ^ 2 - (A 0 0 + A 1 1) * μ + A.det = 0)
    (h_roots : ∀ u : E, u ≠ 0 → ∃ r : E, r ^ f = u) :
    IsNonFSemisimple P.1 ↔ ∃ (Q : Mat2ˣ) (α : Eˣ), semilinearConj Q P.1 =
      lowerTriMat2 (constVec f α.1) (basisIdemp ⟨0, hf⟩) (constVec f α.1) := by
  refine ⟨fun hnss ↦ ?_, fun ⟨Q, α, h⟩ ↦ (isNonFSemisimple_semilinearConj_iff Q P.1).mp <|
      h ▸ isNonFSemisimple_lowerTriMat2_const hf α.ne_zero
        (by rw [phiTrace_basisIdemp]; exact one_ne_zero)⟩
  rcases exists_standard_frob_form_basisIdemp hf P hμ h_roots with
    ⟨Q, ⟨α, δ, hα, hδ, _, h⟩ | ⟨α, hα, h⟩ | ⟨α, hα, h⟩⟩
  · exact absurd ((isFSemisimple_semilinearConj_iff Q P.1).mp <|
      h ▸ isFSemisimple_diagMat2_constVec (Units.mk0 α hα) (Units.mk0 δ hδ)) hnss.2
  · exact absurd ((isFSemisimple_semilinearConj_iff Q P.1).mp <|
      h ▸ isFSemisimple_diagMat2_constVec (Units.mk0 α hα) (Units.mk0 α hα)) hnss.2
  · exact ⟨Q, Units.mk0 α hα, h⟩
end
end Classification

/-! ### 5. Non-vacuity and sharpness witnesses -/
section Witnesses
/-- Positive witness for `IsFScalar` on `Fin 2 → ℚ`. -/
theorem witness_isFScalar_rat :
    let P : Matrix (Fin 2) (Fin 2) (Fin 2 → ℚ) := diagMat2 (constVec 2 2) (constVec 2 2)
    IsFScalar P ∧ IsFSemisimple P ∧ ¬ IsNonFSemisimple P := by
  intro P; have h := isFScalar_diagMat2_constVec (f := 2) (Units.mk0 (2 : ℚ) (by norm_num))
  exact ⟨h, h.isFSemisimple, fun hn ↦ hn.not_isFScalar h⟩

/-- Positive witness for `IsFSemisimple ∧ ¬ IsFScalar` on `Fin 2 → ℚ`. -/
theorem witness_isFSemisimple_nonScalar_rat :
    let P : Matrix (Fin 2) (Fin 2) (Fin 2 → ℚ) := diagMat2 (constVec 2 2) (constVec 2 3)
    IsFSemisimple P ∧ ¬ IsFScalar P ∧ ¬ IsNonFSemisimple P := by
  intro P
  have hss := isFSemisimple_diagMat2_constVec (f := 2) (Units.mk0 (2 : ℚ) (by norm_num))
    (Units.mk0 (3 : ℚ) (by norm_num))
  refine ⟨hss, fun ⟨β, hβ⟩ ↦ ?_, fun h ↦ h.2 hss⟩
  rw [show matrixPhiNorm P = diagMat2 (constVec 2 (4 : ℚ)) (constVec 2 9) by
    simp [P, phiNorm_constVec]; norm_num] at hβ
  rcases diagMat2_injective hβ with ⟨h0, h1⟩
  have h49 : (4 : ℚ) = 9 := constVec_injective (by decide : 0 < 2) (h0.trans h1.symm)
  norm_num at h49

/-- Positive witness for `IsNonFSemisimple` on `Fin 2 → ℚ`. -/
theorem witness_isNonFSemisimple_rat :
    let P : Matrix (Fin 2) (Fin 2) (Fin 2 → ℚ) :=
      lowerTriMat2 (constVec 2 1) (constVec 2 1) (constVec 2 1)
    IsNonFSemisimple P ∧ ¬ IsFSemisimple P ∧ ¬ IsFScalar P := by
  intro P; have h : IsNonFSemisimple P := isNonFSemisimple_lowerTriMat2_const (by decide : 0 < 2)
    (one_ne_zero (α := ℚ)) (by rw [phiTrace_constVec_eq_natCast_mul]; norm_num)
  exact ⟨h, h.not_isFSemisimple, h.not_isFScalar⟩

/-- Sharpness witness for `(f : E) ≠ 0`: over `Fin 2 → ZMod 2`, `constVec 2 1` is `IsFScalar`. -/
theorem witness_char_two_constVec_one_isFScalar :
    let P : Matrix (Fin 2) (Fin 2) (Fin 2 → ZMod 2) :=
      lowerTriMat2 (constVec 2 1) (constVec 2 1) (constVec 2 1)
    IsFScalar P ∧ ¬ IsNonFSemisimple P := by
  intro P; have h : IsFScalar P := ⟨1, by
    rw [matrixPhiNorm_lowerTriMat2_const_one (by decide : 0 < 2) (1 : ZMod 2)]
    simp [show (2 : ZMod 2) = 0 by decide, diagMat2_eq_lowerTriMat2]⟩
  exact ⟨h, fun hn ↦ hn.not_isFScalar h⟩

/-- Over `Fin 2 → ZMod 2`, `basisIdemp 0` remains `IsNonFSemisimple`. -/
theorem witness_char_two_basisIdemp_isNonFSemisimple :
    let P : Matrix (Fin 2) (Fin 2) (Fin 2 → ZMod 2) :=
      lowerTriMat2 (constVec 2 1) (basisIdemp 0) (constVec 2 1)
    IsNonFSemisimple P := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact isNonFSemisimple_lowerTriMat2_const (by decide : 0 < 2) (one_ne_zero (α := ZMod 2))
    (by rw [phiTrace_basisIdemp]; exact one_ne_zero)
end Witnesses
end PadicHodge
