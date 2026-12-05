module

public import PaperLib.Algebra.ContinuedFractions.ReducedMatrix
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.List.Rotate
public import Mathlib.Data.Set.Card

import PaperLib.Algebra.ContinuedFractions.Approximation
import Mathlib.Algebra.ContinuedFractions.Computation.ApproximationCorollaries
import Mathlib.Algebra.ContinuedFractions.Computation.TerminatesIffRat
import Mathlib.Algebra.ContinuedFractions.Determinant
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# `GL(2, ℤ)` / `PGL(2, ℤ)` Conjugacy, Gauss Reduction, and Sequence Periodicity

Develops `GL(2, ℤ)` and `PGL(2, ℤ)` conjugacy invariants, real irrational spectral predicates,
Gauss reduction existence and cyclic-rotation uniqueness for reduced `GL(2, ℤ)` matrices, and
combinatorial sequence-difference and minimal-period-length theory for periodic continued
fractions.

## Main declarations

- **Conjugacy and spectral invariants**: `GenContFract.IsGL2ZConjugate`,
  `GenContFract.IsPGL2ZConjugate`, `GenContFract.charDisc`,
  `GenContFract.HasRealIrrationalSpectrum`, `GenContFract.HasPosIrrationalEigenvalues`,
  `GenContFract.symplecticJ`, `GenContFract.isPGL2ZConjugate_inv_transpose`,
  `GenContFract.HasRealIrrationalSpectrum.hasPosIrrationalEigenvalues_sq`,
  `GenContFract.HasPosIrrationalEigenvalues.two_lt_trace`,
  `GenContFract.IsReducedMatrix.hasRealIrrationalSpectrum`.
- **Gauss reduction and rotation uniqueness**: `GenContFract.isReducedMatrix_of_eigen_slopes`,
  `GenContFract.exists_eigen_slopes_of_isReducedMatrix`,
  `GenContFract.exists_isReducedMatrix_isGL2ZConjugate_of_trace_pos`,
  `GenContFract.exists_isReducedMatrix_isPGL2ZConjugate`,
  `GenContFract.exists_rotate_of_append_eq`,
  `GenContFract.isGL2ZConjugate_cfMatrixProd_iff_rotate`,
  `GenContFract.isPGL2ZConjugate_cfMatrixProd_iff_rotate`,
  `GenContFract.finite_isReducedMatrix_isPGL2ZConjugate`.
- **Sequence difference and periodicity combinatorics**: `GenContFract.HasSeqDiff`,
  `GenContFract.commonPrefixLen`, `GenContFract.seqDiff`,
  `GenContFract.seqDiff_append_middle_eq_rotate`,
  `GenContFract.hasSeqDiff_seqDiff_of_append_middle`, `GenContFract.periodicExtend`,
  `GenContFract.minimalPeriodLength`, `GenContFract.minimalPeriodLength_pos`,
  `GenContFract.rotate_minimalPeriodLength`, `GenContFract.minimalPeriodLength_dvd_of_rotate_eq`,
  `GenContFract.minimalPeriodLength_dvd_length`, `GenContFract.rotate_eq_rotate_iff_modEq`,
  `GenContFract.card_image_rotate_range_eq_minimalPeriodLength`,
  `GenContFract.ncard_range_rotate_eq_minimalPeriodLength`.
- **Witnesses**: `GenContFract.seqDiff_rotate_witness`,
  `GenContFract.conjugate_and_nonconjugate_reduced_witness`.
-/

@[expose] public section

open scoped Matrix

namespace GenContFract

/-! ### 1. `GL(2, ℤ)` / `PGL(2, ℤ)` Conjugacy and Real Irrational Spectrum -/

section ConjugacyAndSpectrum

/-- Two `2 × 2` integer matrices are `GL(2, ℤ)`-conjugate if `C * M = N * C` for `C : GL (Fin 2) ℤ`.
-/
def IsGL2ZConjugate (M N : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  ∃ C : GL (Fin 2) ℤ, (C : Matrix (Fin 2) (Fin 2) ℤ) * M = N * (C : Matrix (Fin 2) (Fin 2) ℤ)

theorem isGL2ZConjugate_def (M N : Matrix (Fin 2) (Fin 2) ℤ) :
    IsGL2ZConjugate M N ↔
      ∃ C : GL (Fin 2) ℤ, (C : Matrix (Fin 2) (Fin 2) ℤ) * M = N * (C : Matrix (Fin 2) (Fin 2) ℤ) :=
  Iff.rfl

/-- `M` and `N` are `PGL(2, ℤ)`-conjugate if `M` is `GL(2, ℤ)`-conjugate to `N` or `-N`. -/
def IsPGL2ZConjugate (M N : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  IsGL2ZConjugate M N ∨ IsGL2ZConjugate M (-N)

theorem isPGL2ZConjugate_def (M N : Matrix (Fin 2) (Fin 2) ℤ) :
    IsPGL2ZConjugate M N ↔ IsGL2ZConjugate M N ∨ IsGL2ZConjugate M (-N) := Iff.rfl

/-- Characteristic polynomial discriminant `tr(M)^2 - 4 det(M)`. -/
def charDisc (M : Matrix (Fin 2) (Fin 2) ℤ) : ℤ := M.trace ^ 2 - 4 * M.det

theorem charDisc_def (M : Matrix (Fin 2) (Fin 2) ℤ) : charDisc M = M.trace ^ 2 - 4 * M.det := by rfl

/-- Predicate that a unimodular `2 × 2` integer matrix has distinct real irrational eigenvalues. -/
def HasRealIrrationalSpectrum (M : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  IsUnit M.det ∧ 0 < charDisc M ∧ ¬ IsSquare (charDisc M)

theorem hasRealIrrationalSpectrum_def (M : Matrix (Fin 2) (Fin 2) ℤ) :
    HasRealIrrationalSpectrum M ↔ IsUnit M.det ∧ 0 < charDisc M ∧ ¬ IsSquare (charDisc M) :=
  Iff.rfl

/-- Predicate that `M ∈ SL(2, ℤ)` has distinct positive real irrational eigenvalues. -/
def HasPosIrrationalEigenvalues (M : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  HasRealIrrationalSpectrum M ∧ 0 < M.trace ∧ M.det = 1

theorem hasPosIrrationalEigenvalues_def (M : Matrix (Fin 2) (Fin 2) ℤ) :
    HasPosIrrationalEigenvalues M ↔ HasRealIrrationalSpectrum M ∧ 0 < M.trace ∧ M.det = 1 :=
  Iff.rfl

private lemma eq_conj_of_gl2z {M N : Matrix (Fin 2) (Fin 2) ℤ} {C : GL (Fin 2) ℤ}
    (hC : (C : Matrix (Fin 2) (Fin 2) ℤ) * M = N * (C : Matrix (Fin 2) (Fin 2) ℤ)) :
    N = (C : Matrix (Fin 2) (Fin 2) ℤ) * M * C.inv := by
  rw [← Matrix.mul_one N, ← C.val_inv, ← Matrix.mul_assoc, ← hC]

theorem IsGL2ZConjugate.refl (M : Matrix (Fin 2) (Fin 2) ℤ) : IsGL2ZConjugate M M := ⟨1, by simp⟩

theorem IsGL2ZConjugate.symm {M N : Matrix (Fin 2) (Fin 2) ℤ} (h : IsGL2ZConjugate M N) :
    IsGL2ZConjugate N M := by
  obtain ⟨C, hC⟩ := h; refine ⟨C⁻¹, ?_⟩; change C.inv * N = M * C.inv
  rw [eq_conj_of_gl2z hC, ← Matrix.mul_assoc, ← Matrix.mul_assoc, C.inv_val, Matrix.one_mul]

theorem IsGL2ZConjugate.trans {M N P : Matrix (Fin 2) (Fin 2) ℤ}
    (h₁ : IsGL2ZConjugate M N) (h₂ : IsGL2ZConjugate N P) : IsGL2ZConjugate M P := by
  obtain ⟨C₁, hC₁⟩ := h₁; obtain ⟨C₂, hC₂⟩ := h₂; refine ⟨C₂ * C₁, ?_⟩
  simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_assoc, hC₁]
  rw [← Matrix.mul_assoc, hC₂, Matrix.mul_assoc]

theorem IsGL2ZConjugate.neg {M N : Matrix (Fin 2) (Fin 2) ℤ} (h : IsGL2ZConjugate M N) :
    IsGL2ZConjugate (-M) (-N) := by obtain ⟨C, hC⟩ := h; exact ⟨C, by simp [hC]⟩

theorem IsGL2ZConjugate.det_eq {M N : Matrix (Fin 2) (Fin 2) ℤ} (h : IsGL2ZConjugate M N) :
    M.det = N.det := by
  obtain ⟨C, hC⟩ := h
  have h1 : (C : Matrix (Fin 2) (Fin 2) ℤ).det * C.inv.det = 1 := by
    rw [← Matrix.det_mul, C.val_inv, Matrix.det_one]
  rw [eq_conj_of_gl2z hC, Matrix.det_mul, Matrix.det_mul]; linear_combination -M.det * h1

theorem IsGL2ZConjugate.trace_eq {M N : Matrix (Fin 2) (Fin 2) ℤ} (h : IsGL2ZConjugate M N) :
    M.trace = N.trace := by
  obtain ⟨C, hC⟩ := h; rw [eq_conj_of_gl2z hC, Matrix.trace_mul_cycle, C.inv_val, Matrix.one_mul]

theorem IsGL2ZConjugate.charDisc_eq {M N : Matrix (Fin 2) (Fin 2) ℤ} (h : IsGL2ZConjugate M N) :
    charDisc M = charDisc N := by rw [charDisc_def, charDisc_def, h.trace_eq, h.det_eq]

/-- Transposition preserves `GL(2, ℤ)`-conjugacy. -/
theorem IsGL2ZConjugate.transpose {M N : Matrix (Fin 2) (Fin 2) ℤ} (h : IsGL2ZConjugate M N) :
    IsGL2ZConjugate Mᵀ Nᵀ := by
  obtain ⟨C, hC⟩ := h
  refine ⟨⟨C.invᵀ, (C : Matrix (Fin 2) (Fin 2) ℤ)ᵀ,
    by rw [← Matrix.transpose_mul, C.val_inv, Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, C.inv_val, Matrix.transpose_one]⟩, ?_⟩
  change C.invᵀ * Mᵀ = Nᵀ * C.invᵀ; rw [← Matrix.transpose_mul, ← Matrix.transpose_mul]
  refine congrArg Matrix.transpose ?_
  calc
    M * C.inv = (C.inv * (C : Matrix (Fin 2) (Fin 2) ℤ)) * M * C.inv := by
      rw [C.inv_val, Matrix.one_mul]
    _ = C.inv * (N * (C : Matrix (Fin 2) (Fin 2) ℤ)) * C.inv := by simp only [Matrix.mul_assoc, hC]
    _ = C.inv * N := by simp only [Matrix.mul_assoc, C.val_inv, Matrix.mul_one]

theorem IsPGL2ZConjugate.of_isGL2ZConjugate {M N : Matrix (Fin 2) (Fin 2) ℤ}
    (h : IsGL2ZConjugate M N) : IsPGL2ZConjugate M N := Or.inl h

theorem IsPGL2ZConjugate.refl (M : Matrix (Fin 2) (Fin 2) ℤ) : IsPGL2ZConjugate M M :=
  Or.inl (IsGL2ZConjugate.refl M)

theorem IsPGL2ZConjugate.symm {M N : Matrix (Fin 2) (Fin 2) ℤ} (h : IsPGL2ZConjugate M N) :
    IsPGL2ZConjugate N M :=
  h.elim (fun h1 ↦ Or.inl h1.symm) (fun h2 ↦ Or.inr (by simpa using h2.symm.neg))

theorem IsPGL2ZConjugate.trans {M N P : Matrix (Fin 2) (Fin 2) ℤ}
    (h₁ : IsPGL2ZConjugate M N) (h₂ : IsPGL2ZConjugate N P) : IsPGL2ZConjugate M P := by
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · exact Or.inl (h₁.trans h₂)
  · exact Or.inr (h₁.trans h₂)
  · exact Or.inr (h₁.trans h₂.neg)
  · exact Or.inl (h₁.trans (by simpa using h₂.neg))

theorem IsPGL2ZConjugate.det_eq {M N : Matrix (Fin 2) (Fin 2) ℤ} (h : IsPGL2ZConjugate M N) :
    M.det = N.det :=
  h.elim IsGL2ZConjugate.det_eq (fun h' ↦ by rw [h'.det_eq, Matrix.det_neg, Fintype.card_fin]; ring)

theorem IsPGL2ZConjugate.trace_eq_or_neg {M N : Matrix (Fin 2) (Fin 2) ℤ}
    (h : IsPGL2ZConjugate M N) : M.trace = N.trace ∨ M.trace = -N.trace :=
  h.elim (fun h' ↦ Or.inl h'.trace_eq) (fun h' ↦ Or.inr (by rw [h'.trace_eq, Matrix.trace_neg]))

theorem IsPGL2ZConjugate.charDisc_eq {M N : Matrix (Fin 2) (Fin 2) ℤ} (h : IsPGL2ZConjugate M N) :
    charDisc M = charDisc N := by
  rw [charDisc_def, charDisc_def, h.det_eq]; rcases h.trace_eq_or_neg with ht | ht <;> rw [ht]; ring

theorem IsPGL2ZConjugate.transpose {M N : Matrix (Fin 2) (Fin 2) ℤ} (h : IsPGL2ZConjugate M N) :
    IsPGL2ZConjugate Mᵀ Nᵀ :=
  h.elim (fun h1 ↦ Or.inl h1.transpose)
    (fun h2 ↦ Or.inr (by simpa [Matrix.transpose_neg] using h2.transpose))

/-- The standard `2 × 2` symplectic matrix `[[0, 1], [-1, 0]]` in `GL (Fin 2) R`. -/
def symplecticJ {R : Type*} [Ring R] : GL (Fin 2) R where
  val := Matrix.of fun i j ↦ match i, j with | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => -1 | 1, 1 => 0
  inv := Matrix.of fun i j ↦ match i, j with | 0, 0 => 0 | 0, 1 => -1 | 1, 0 => 1 | 1, 1 => 0
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem symplecticJ_def {R : Type*} [Ring R] :
    (symplecticJ : GL (Fin 2) R).val =
      Matrix.of fun i j ↦ match i, j with | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => -1 | 1, 1 => 0 := rfl

@[simp, grind =] theorem symplecticJ_zero_zero {R : Type*} [Ring R] :
    ((symplecticJ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 0 0 = 0 := rfl

@[simp, grind =] theorem symplecticJ_zero_one {R : Type*} [Ring R] :
    ((symplecticJ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 0 1 = 1 := rfl

@[simp, grind =] theorem symplecticJ_one_zero {R : Type*} [Ring R] :
    ((symplecticJ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 0 = -1 := rfl

@[simp, grind =] theorem symplecticJ_one_one {R : Type*} [Ring R] :
    ((symplecticJ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 1 = 0 := rfl

/-- For every `M : GL (Fin 2) ℤ`, `M⁻¹` is `PGL(2, ℤ)`-conjugate to `Mᵀ` via `symplecticJ`. -/
theorem isPGL2ZConjugate_inv_transpose (M : GL (Fin 2) ℤ) :
    IsPGL2ZConjugate ((M⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ)
      (M : Matrix (Fin 2) (Fin 2) ℤ)ᵀ := by
  let J : GL (Fin 2) ℤ := symplecticJ
  have hid : (J : Matrix (Fin 2) (Fin 2) ℤ) * (M : Matrix (Fin 2) (Fin 2) ℤ)ᵀ * J.inv *
      (M : Matrix (Fin 2) (Fin 2) ℤ) = (M : Matrix (Fin 2) (Fin 2) ℤ).det • 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [J, symplecticJ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two] <;> ring
  have hmul : (J : Matrix (Fin 2) (Fin 2) ℤ) * (M : Matrix (Fin 2) (Fin 2) ℤ)ᵀ * J.inv =
      (M : Matrix (Fin 2) (Fin 2) ℤ).det • ((M⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) := by
    have h1 := congrArg (· * ((M⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ)) hid
    have h2 : (M : Matrix (Fin 2) (Fin 2) ℤ) * ((M⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
        1 := M.val_inv
    simpa [Matrix.mul_assoc, h2] using h1
  rcases Int.isUnit_iff.mp ((Matrix.isUnit_iff_isUnit_det _).mp M.isUnit) with hd1 | hdm1
  · refine Or.inl ⟨J⁻¹, ?_⟩
    change J.inv * ((M⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
      (M : Matrix (Fin 2) (Fin 2) ℤ)ᵀ * J.inv
    have h3 : ((M⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
        (J : Matrix (Fin 2) (Fin 2) ℤ) * (M : Matrix (Fin 2) (Fin 2) ℤ)ᵀ * J.inv := by
      simpa [hd1] using hmul.symm
    rw [h3, ← Matrix.mul_assoc, ← Matrix.mul_assoc, J.inv_val, Matrix.one_mul]
  · refine Or.inr ⟨J⁻¹, ?_⟩
    change J.inv * ((M⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
      -(M : Matrix (Fin 2) (Fin 2) ℤ)ᵀ * J.inv
    have hm : -((M⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
        (J : Matrix (Fin 2) (Fin 2) ℤ) * (M : Matrix (Fin 2) (Fin 2) ℤ)ᵀ * J.inv := by
      simpa [hdm1] using hmul.symm
    have h3 : ((M⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
        -((J : Matrix (Fin 2) (Fin 2) ℤ) * (M : Matrix (Fin 2) (Fin 2) ℤ)ᵀ * J.inv) := by
      rw [← hm, neg_neg]
    rw [h3, mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, J.inv_val, Matrix.one_mul, neg_mul]

theorem HasRealIrrationalSpectrum.neg {M : Matrix (Fin 2) (Fin 2) ℤ}
    (h : HasRealIrrationalSpectrum M) : HasRealIrrationalSpectrum (-M) := by
  have hdet : (-M).det = M.det := by rw [Matrix.det_neg, Fintype.card_fin]; ring
  rw [hasRealIrrationalSpectrum_def, hdet, show charDisc (-M) = charDisc M by
    rw [charDisc_def, charDisc_def, Matrix.trace_neg, hdet]; ring]
  exact h

/-- Every unimodular `2 × 2` integer matrix with real irrational spectrum has nonzero trace. -/
theorem HasRealIrrationalSpectrum.trace_ne_zero {M : Matrix (Fin 2) (Fin 2) ℤ}
    (h : HasRealIrrationalSpectrum M) : M.trace ≠ 0 := by
  intro ht; obtain ⟨hdet, hpos, hnsq⟩ := h; rw [charDisc_def, ht] at hpos hnsq
  rcases Int.isUnit_iff.mp hdet with hd | hd
  · omega
  · rw [hd] at hnsq; exact hnsq ⟨2, by norm_num⟩

/-- Every `M ∈ SL(2, ℤ)` with positive real irrational eigenvalues satisfies `2 < M.trace`. -/
theorem HasPosIrrationalEigenvalues.two_lt_trace {M : Matrix (Fin 2) (Fin 2) ℤ}
    (h : HasPosIrrationalEigenvalues M) : 2 < M.trace := by
  obtain ⟨⟨_, hdisc, _⟩, htr, hdet⟩ := h; rw [charDisc_def, hdet] at hdisc; nlinarith

/-- For any unimodular `M` with real irrational spectrum, `M ^ 2` has positive real irrational
eigenvalues (`HasPosIrrationalEigenvalues (M ^ 2)`). -/
theorem HasRealIrrationalSpectrum.hasPosIrrationalEigenvalues_sq {M : Matrix (Fin 2) (Fin 2) ℤ}
    (h : HasRealIrrationalSpectrum M) : HasPosIrrationalEigenvalues (M ^ 2) := by
  have htr_ne : M.trace ≠ 0 := h.trace_ne_zero
  obtain ⟨hdet, hdisc, hnsq⟩ := h
  have hdet_sq : (M ^ 2).det = 1 := by
    rw [Matrix.det_pow]; rcases Int.isUnit_iff.mp hdet with hd | hd <;> simp [hd]
  have htr_sq : (M ^ 2).trace = M.trace ^ 2 - 2 * M.det := by
    rw [sq, Matrix.trace_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
    simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
  have hdisc_sq : charDisc (M ^ 2) = M.trace ^ 2 * charDisc M := by
    rw [charDisc_def, charDisc_def, htr_sq, hdet_sq]
    rcases Int.isUnit_iff.mp hdet with hd | hd <;> rw [hd] <;> ring
  have htr_pos : 0 < (M ^ 2).trace := by
    rw [htr_sq]; have : 1 ≤ |M.trace| := Int.one_le_abs htr_ne
    have htr2 : 1 ≤ M.trace ^ 2 := by nlinarith [sq_abs M.trace]
    rcases Int.isUnit_iff.mp hdet with hd | hd
    · rw [charDisc_def, hd] at hdisc; nlinarith
    · rw [hd]; omega
  have hsq_pos : 0 < M.trace ^ 2 := by positivity
  refine ⟨⟨by rw [hdet_sq]; exact isUnit_one, by rw [hdisc_sq]; positivity, ?_⟩, htr_pos, hdet_sq⟩
  rw [hdisc_sq]; rintro ⟨r, hr⟩
  have hnat_dvd : M.trace.natAbs ^ 2 ∣ r.natAbs ^ 2 := by
    rw [← Int.natAbs_pow, ← Int.natAbs_pow]
    exact Int.natAbs_dvd_natAbs.mpr ⟨charDisc M, by rw [sq r, ← hr, mul_comm]⟩
  obtain ⟨k, hk⟩ := Int.natAbs_dvd_natAbs.mp ((Nat.pow_dvd_pow_iff two_ne_zero).mp hnat_dvd)
  exact hnsq ⟨k, mul_left_cancel₀ hsq_pos.ne' (by rw [hr, hk]; ring)⟩

/-- Every reduced `GL(2, ℤ)` matrix has real irrational spectrum. -/
theorem IsReducedMatrix.hasRealIrrationalSpectrum {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hM : IsReducedMatrix M) : HasRealIrrationalSpectrum M := by
  obtain ⟨hdet, h00, h00_01, h00_10, h01_11, h10_11, h01, h10⟩ :=
    (isReducedMatrix_iff_entries M).mp hM
  have htr := hM.trace_pos; have htrE := Matrix.trace_fin_two M; have hdetE := Matrix.det_fin_two M
  refine ⟨hdet, ?_, ?_⟩
  · rw [charDisc_def]; rcases Int.isUnit_iff.mp hdet with hd | hd
    · have : 1 ≤ M 0 0 := by nlinarith
      have : 2 ≤ M 1 1 := by nlinarith
      nlinarith
    · nlinarith
  · rintro ⟨r, hr⟩; rw [charDisc_def] at hr
    set a := |r|; have ha : 0 ≤ a := abs_nonneg r
    have ha_sq : a * a = M.trace ^ 2 - 4 * M.det := by rw [← sq, sq_abs, sq]; exact hr.symm
    rcases Int.isUnit_iff.mp hdet with hd | hd
    · have : 1 ≤ M 0 0 := by nlinarith
      have : 2 ≤ M 1 1 := by nlinarith
      have : M.trace - 1 < a := by nlinarith
      have : a < M.trace := by nlinarith
      omega
    · have : M.trace < a := by nlinarith
      have : a < M.trace + 2 := by nlinarith
      have : a = M.trace + 1 := by omega
      have : 2 * M.trace = 3 := by nlinarith
      omega

end ConjugacyAndSpectrum

/-! ### 2. Gauss Reduction Existence and Cyclic-Rotation Uniqueness -/

section GaussReduction

/-- **Slope-to-reduced criterion**: if `M ∈ GL(2, ℤ)` has `tr(M) > 0`, `M 0 1 > 0`, and real
eigenvector slopes `α > 1` and `-1 < β < 0`, then `M` is reduced. -/
theorem isReducedMatrix_of_eigen_slopes {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hdet : IsUnit M.det) (htr : 0 < M.trace) (h01 : 0 < M 0 1)
    {α β : ℝ} (hα : 1 < α) (hβ1 : -1 < β) (hβ0 : β < 0)
    (hfα : (M 0 1 : ℝ) * α ^ 2 + (M 0 0 - M 1 1 : ℝ) * α - (M 1 0 : ℝ) = 0)
    (hfβ : (M 0 1 : ℝ) * β ^ 2 + (M 0 0 - M 1 1 : ℝ) * β - (M 1 0 : ℝ) = 0) :
    IsReducedMatrix M := by
  set a := M 0 0; set b := M 0 1; set c := M 1 0; set d := M 1 1
  have hbR : (0 : ℝ) < b := Int.cast_pos.mpr h01
  have hsum : (b : ℝ) * (α + β) = (d : ℝ) - a := by
    have hdiff : ((b : ℝ) * (α + β) + (a - d : ℝ)) * (α - β) = 0 := by linarith
    linarith [(mul_eq_zero.mp hdiff).resolve_right (by linarith)]
  have hprod : (b : ℝ) * (α * β) = -(c : ℝ) := by linear_combination α * hsum - hfα
  have hfact : ∀ x : ℝ, (b : ℝ) * x ^ 2 + (a - d : ℝ) * x - c = (b : ℝ) * (x - α) * (x - β) :=
    fun x ↦ by linear_combination x * hsum - hprod
  have hc_pos : 0 < c := by
    have h0 := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hbR (by linarith : 0 - α < 0))
      (by linarith : 0 < 0 - β)
    exact_mod_cast (show (0 : ℝ) < c by linarith [hfact 0, h0])
  have h1 : a + b < c + d := by
    have hf1 := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hbR (by linarith : 1 - α < 0))
      (by linarith : 0 < 1 - β)
    exact_mod_cast (show (a + b : ℝ) < c + d by linarith [hfact 1, hf1])
  have hm1 : a + c < b + d := by
    have hfm1 := mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hbR (by linarith : -1 - α < 0))
      (by linarith : -1 - β < 0)
    exact_mod_cast (show (a + c : ℝ) < b + d by linarith [hfact (-1), hfm1])
  have hdet_eq : a * d - b * c = 1 ∨ a * d - b * c = -1 := by
    rw [← Matrix.det_fin_two]; exact Int.isUnit_iff.mp hdet
  have htr' : 0 < a + d := by rwa [Matrix.trace_fin_two] at htr
  refine (isReducedMatrix_iff_entries M).mpr ⟨hdet, ?_, ?_, ?_, ?_, ?_, by omega, by omega⟩
  all_goals (by_contra h; rcases hdet_eq with hd | hd <;> nlinarith)

private lemma map_intCast_mul (A B : Matrix (Fin 2) (Fin 2) ℤ) :
    (A * B).map (Int.cast : ℤ → ℝ) = A.map Int.cast * B.map Int.cast := by
  ext i j; simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma quad_of_mulVec_slope (M : Matrix (Fin 2) (Fin 2) ℤ) {x ev : ℝ}
    (h : (M.map (Int.cast : ℤ → ℝ)) *ᵥ ![1, x] = ev • ![1, x]) :
    (M 0 1 : ℝ) * x ^ 2 + (M 0 0 - M 1 1 : ℝ) * x - (M 1 0 : ℝ) = 0 := by
  have r0 := congrFun h 0; have r1 := congrFun h 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply, Pi.smul_apply,
    smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one] at r0 r1
  linear_combination x * r0 - r1

private lemma exists_eigen_of_spectrum_pos {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hspec : HasRealIrrationalSpectrum M) (h01 : 0 < M 0 1) :
    ∃ ev₁ ev₂ α β : ℝ, ev₂ < ev₁ ∧ ev₁ + ev₂ = (M.trace : ℝ) ∧ ev₁ * ev₂ = (M.det : ℝ) ∧
      β < α ∧ (M.map (Int.cast : ℤ → ℝ)) *ᵥ ![1, α] = ev₁ • ![1, α] ∧
      (M.map (Int.cast : ℤ → ℝ)) *ᵥ ![1, β] = ev₂ • ![1, β] ∧ (∀ q : ℚ, α ≠ (q : ℝ)) := by
  obtain ⟨_, hDpos, hnsq⟩ := hspec
  set D : ℤ := charDisc M; have hDR : (0 : ℝ) < D := Int.cast_pos.mpr hDpos
  set s : ℝ := Real.sqrt (D : ℝ); have hs_pos : 0 < s := Real.sqrt_pos.mpr hDR
  have hs_sq : s ^ 2 = (M.trace : ℝ) ^ 2 - 4 * M.det := by
    rw [Real.sq_sqrt hDR.le, show (D : ℝ) = (M.trace : ℝ) ^ 2 - 4 * M.det by
      rw [show D = M.trace ^ 2 - 4 * M.det from rfl]; push_cast; rfl]
  set ev₁ : ℝ := ((M.trace : ℝ) + s) / 2 with hev₁_def
  set ev₂ : ℝ := ((M.trace : ℝ) - s) / 2 with hev₂_def
  have hbR : (0 : ℝ) < M 0 1 := Int.cast_pos.mpr h01
  set α : ℝ := (ev₁ - M 0 0) / M 0 1; set β : ℝ := (ev₂ - M 0 0) / M 0 1
  have heig : ∀ l : ℝ, l ^ 2 - (M.trace : ℝ) * l + M.det = 0 →
      (M.map (Int.cast : ℤ → ℝ)) *ᵥ ![1, (l - M 0 0) / M 0 1] =
        l • ![1, (l - M 0 0) / M 0 1] := fun l hl ↦ by
    ext i; fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; field_simp [hbR.ne']; ring
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; field_simp [hbR.ne']
      rw [Matrix.trace_fin_two, Matrix.det_fin_two] at hl; push_cast at hl; linear_combination -hl
  have hirr : ∀ q : ℚ, α ≠ (q : ℝ) := fun q hαq ↦ by
    set r : ℚ := 2 * ((M 0 1 : ℚ) * q + M 0 0) - M.trace
    have hsr : s = (r : ℝ) := by
      have h1 : (M 0 1 : ℝ) * α = ev₁ - M 0 0 := mul_div_cancel₀ _ hbR.ne'
      rw [hαq, hev₁_def] at h1
      simpa [r] using (show s = 2 * ((M 0 1 : ℝ) * q + M 0 0) - M.trace by linarith)
    have hr_sq : r ^ 2 = (D : ℚ) := by
      exact_mod_cast (show ((r ^ 2 : ℚ) : ℝ) = ((D : ℚ) : ℝ) by
        push_cast; rw [← hsr, Real.sq_sqrt hDR.le])
    have hden1 : r.den = 1 := by
      have h1 : ((r.num : ℚ) / r.den) ^ 2 = D := by rwa [Rat.num_div_den]
      rw [div_pow] at h1
      have hZ : r.num ^ 2 = D * (r.den : ℤ) ^ 2 := by
        exact_mod_cast (div_eq_iff (pow_ne_zero 2 (Nat.cast_ne_zero.mpr r.den_nz))).mp h1
      have hdvd : r.den ∣ r.num.natAbs ^ 2 := by
        rw [← Int.natCast_dvd_natCast, Nat.cast_pow, Int.natAbs_sq]; exact ⟨D * r.den, by linarith⟩
      exact Nat.eq_one_of_dvd_one ((r.reduced.symm.pow_right 2).dvd_of_dvd_mul_left
        (by simpa using dvd_mul_of_dvd_right hdvd 1))
    exact hnsq ⟨r.num, by
      have hr_int : (r.num : ℚ) = r := by rw [← Rat.num_div_den r, hden1]; simp
      exact_mod_cast (show ((D : ℤ) : ℚ) = ((r.num * r.num : ℤ) : ℚ) by
        push_cast; rw [hr_int, ← sq, hr_sq])⟩
  exact ⟨ev₁, ev₂, α, β, by linarith [hev₁_def, hev₂_def], by linarith [hev₁_def, hev₂_def],
    by rw [hev₁_def, hev₂_def]; linear_combination -hs_sq / 4,
    div_lt_div_of_pos_right (by linarith [hev₁_def, hev₂_def]) hbR,
    heig ev₁ (by rw [hev₁_def]; linear_combination hs_sq / 4),
    heig ev₂ (by rw [hev₂_def]; linear_combination hs_sq / 4), hirr⟩

/-- Every reduced matrix has real eigenvalues `ev₁ > 1 > |ev₂|` and eigenvector slopes `α > 1`
and `-1 < β < 0`. -/
theorem exists_eigen_slopes_of_isReducedMatrix {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hM : IsReducedMatrix M) :
    ∃ ev₁ ev₂ α β : ℝ,
      1 < ev₁ ∧ |ev₂| < 1 ∧ ev₁ + ev₂ = (M.trace : ℝ) ∧ ev₁ * ev₂ = (M.det : ℝ) ∧
      1 < α ∧ -1 < β ∧ β < 0 ∧
      (M.map (Int.cast : ℤ → ℝ)) *ᵥ ![1, α] = ev₁ • ![1, α] ∧
      (M.map (Int.cast : ℤ → ℝ)) *ᵥ ![1, β] = ev₂ • ![1, β] := by
  obtain ⟨hdet, h00, h00_01, h00_10, h01_11, h10_11, h01, h10⟩ :=
    (isReducedMatrix_iff_entries M).mp hM
  obtain ⟨ev₁, ev₂, α, β, hlt, hsum, hprod, hβα, heig1, heig2, _⟩ :=
    exists_eigen_of_spectrum_pos hM.hasRealIrrationalSpectrum (by omega)
  have htr : (1 : ℝ) ≤ M.trace := by exact_mod_cast hM.trace_pos
  have hev₁ : 1 < ev₁ := by
    rcases Int.isUnit_iff.mp hdet with hd | hd
    · rw [hd, Int.cast_one] at hprod
      have htr3 : (3 : ℝ) ≤ M.trace := by
        rw [Matrix.trace_fin_two]; rw [Matrix.det_fin_two] at hd
        have : 1 ≤ M 0 0 := by nlinarith
        have : 2 ≤ M 1 1 := by nlinarith
        exact_mod_cast (by omega : 3 ≤ M 0 0 + M 1 1)
      nlinarith
    · rw [hd, Int.cast_neg, Int.cast_one] at hprod; nlinarith
  have hev₂ : |ev₂| < 1 := by
    have hprod_abs : |ev₁| * |ev₂| = 1 := by
      rw [← abs_mul, hprod]; rcases Int.isUnit_iff.mp hdet with hd | hd <;> simp [hd]
    rw [abs_of_pos (by linarith)] at hprod_abs; nlinarith [abs_nonneg ev₂]
  set a : ℝ := (M 0 0 : ℝ); set b : ℝ := (M 0 1 : ℝ)
  set c : ℝ := (M 1 0 : ℝ); set d : ℝ := (M 1 1 : ℝ)
  have hbR : 0 < b := Int.cast_pos.mpr (by omega); have hcR : 0 < c := Int.cast_pos.mpr (by omega)
  have hfα := quad_of_mulVec_slope M heig1; have hfβ := quad_of_mulVec_slope M heig2
  have hfact : ∀ x : ℝ, b * x ^ 2 + (a - d) * x - c = b * (x - α) * (x - β) := by
    have h1 : (b * (α + β) + (a - d)) * (α - β) = 0 := by linarith
    have h2 : b * (α + β) = d - a := by linarith [(mul_eq_zero.mp h1).resolve_right (by linarith)]
    have h3 : b * (α * β) = -c := by linear_combination α * h2 - hfα
    intro x; linear_combination x * h2 - h3
  have hf0 : b * (0 - α) * (0 - β) < 0 := by rw [← hfact 0]; linarith
  have hf1 : b * (1 - α) * (1 - β) < 0 := by
    rw [← hfact 1]
    have hlt1 : M 0 0 + M 0 1 < M 1 0 + M 1 1 := by
      by_contra hge; have := Matrix.det_fin_two M
      rcases Int.isUnit_iff.mp hdet with hd | hd <;> nlinarith
    have : (M 0 0 : ℝ) + M 0 1 < M 1 0 + M 1 1 := by exact_mod_cast hlt1
    linarith
  have hfm1 : 0 < b * (-1 - α) * (-1 - β) := by
    rw [← hfact (-1)]
    have hlt2 : M 0 0 + M 1 0 < M 0 1 + M 1 1 := by
      by_contra hge; have := Matrix.det_fin_two M
      rcases Int.isUnit_iff.mp hdet with hd | hd <;> nlinarith
    have : (M 0 0 : ℝ) + M 1 0 < M 0 1 + M 1 1 := by exact_mod_cast hlt2
    linarith
  have h0 := neg_of_mul_neg_right (by rwa [mul_assoc] at hf0) hbR.le
  have h1 := neg_of_mul_neg_right (by rwa [mul_assoc] at hf1) hbR.le
  have hm1 := pos_of_mul_pos_right (by rwa [mul_assoc] at hfm1) hbR.le
  have hβ0 : β < 0 := by nlinarith
  have hα0 : 0 < α := by nlinarith
  exact ⟨ev₁, ev₂, α, β, hev₁, hev₂, hsum, hprod, by nlinarith, by nlinarith, hβ0, heig1, heig2⟩

private lemma of_contsAux_int (v : ℝ) :
    ∀ n : ℕ, ∃ a b : ℤ,
      ((GenContFract.of v).contsAux n).a = (a : ℝ) ∧ ((GenContFract.of v).contsAux n).b = (b : ℝ)
  | 0 => ⟨1, 0, by simp⟩
  | 1 => ⟨⌊v⌋, 1, by simp [GenContFract.of_h_eq_floor]⟩
  | n + 2 => by
    obtain ⟨a₀, b₀, ha₀, hb₀⟩ := of_contsAux_int v n
    obtain ⟨a₁, b₁, ha₁, hb₁⟩ := of_contsAux_int v (n + 1)
    cases hs : (GenContFract.of v).s.get? n with
    | none => exact ⟨a₁, b₁, by simpa [GenContFract.contsAux, hs] using ha₁,
        by simpa [GenContFract.contsAux, hs] using hb₁⟩
    | some gp =>
      obtain ⟨c, hc⟩ := GenContFract.exists_int_eq_of_partDen (GenContFract.partDen_eq_s_b hs)
      have ha1 := GenContFract.of_partNum_eq_one (GenContFract.partNum_eq_s_a hs)
      have hrec := GenContFract.contsAux_recurrence hs rfl rfl
      exact ⟨c * a₁ + a₀, c * b₁ + b₀, by rw [hrec]; simp [ha1, hc, ha₁, ha₀],
        by rw [hrec]; simp [ha1, hc, hb₁, hb₀]⟩

private lemma conj_eigen_slope (M₀ : Matrix (Fin 2) (Fin 2) ℤ) (C : GL (Fin 2) ℤ)
    {p₀ q₀ p₁ q₁ : ℤ}
    (hinv : C.inv = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => p₁ | 0, 1 => -q₁ | 1, 0 => -p₀ | 1, 1 => q₀)
    {x ev u : ℝ} (hu : u ≠ 0) (hu_eq : u = (p₁ : ℝ) - q₁ * x)
    (heq : (M₀.map (Int.cast : ℤ → ℝ)) *ᵥ ![1, x] = ev • ![1, x]) :
    ((C.inv * M₀ * (C : Matrix (Fin 2) (Fin 2) ℤ)).map (Int.cast : ℤ → ℝ)) *ᵥ
        ![1, ((q₀ : ℝ) * x - p₀) / u] = ev • ![1, ((q₀ : ℝ) * x - p₀) / u] := by
  have hv : C.inv.map (Int.cast : ℤ → ℝ) *ᵥ ![1, x] = u • ![1, ((q₀ : ℝ) * x - p₀) / u] := by
    rw [hinv]; ext i; fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hu_eq]; ring
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; field_simp [hu]; ring
  have hCC : (C : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℝ) *
      C.inv.map (Int.cast : ℤ → ℝ) = 1 := by
    rw [← map_intCast_mul, C.val_inv]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hmul : ((C.inv * M₀ * (C : Matrix (Fin 2) (Fin 2) ℤ)).map (Int.cast : ℤ → ℝ)) *ᵥ
      (C.inv.map (Int.cast : ℤ → ℝ) *ᵥ ![1, x]) =
      ev • (C.inv.map (Int.cast : ℤ → ℝ) *ᵥ ![1, x]) := by
    simp only [map_intCast_mul, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hCC, Matrix.mul_one, ← Matrix.mulVec_mulVec, heq, Matrix.mulVec_smul]
  rw [hv, Matrix.mulVec_smul, smul_comm] at hmul; exact smul_right_injective _ hu hmul

/-- **Gauss reduction existence (positive trace)**: every unimodular `M : Matrix (Fin 2) (Fin 2) ℤ`
with real irrational spectrum and positive trace is `GL(2, ℤ)`-conjugate to `cfMatrixProd l`. -/
theorem exists_isReducedMatrix_isGL2ZConjugate_of_trace_pos {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hspec : HasRealIrrationalSpectrum M) (htr : 0 < M.trace) :
    ∃ l, IsPosNonemptyList l ∧ IsGL2ZConjugate M (cfMatrixProd l) := by
  have h01_ne : M 0 1 ≠ 0 := fun h0 ↦ hspec.2.2 ⟨M 0 0 - M 1 1, by
    rw [charDisc_def, Matrix.trace_fin_two, Matrix.det_fin_two, h0]; ring⟩
  suffices hpos : ∀ M' : Matrix (Fin 2) (Fin 2) ℤ, HasRealIrrationalSpectrum M' → 0 < M'.trace →
      0 < M' 0 1 → ∃ l, IsPosNonemptyList l ∧ IsGL2ZConjugate M' (cfMatrixProd l) by
    rcases lt_or_gt_of_ne h01_ne with hneg | hgt
    · set Dval : Matrix (Fin 2) (Fin 2) ℤ :=
        Matrix.of fun i j ↦ match i, j with | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => -1
      have hDD : Dval * Dval = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Dval, Matrix.mul_apply, Fin.sum_univ_two]
      set M' := Dval * M * Dval
      have hconj : IsGL2ZConjugate M M' := ⟨⟨Dval, Dval, hDD, hDD⟩, by
        simp [M', Matrix.mul_assoc, hDD]⟩
      obtain ⟨l, hl, hM'l⟩ := hpos M'
        (by rw [hasRealIrrationalSpectrum_def, ← hconj.det_eq, ← hconj.charDisc_eq]; exact hspec)
        (by rw [← hconj.trace_eq]; exact htr)
        (by simp only [M', Dval, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply]; omega)
      exact ⟨l, hl, hconj.trans hM'l⟩
    · exact hpos M hspec htr hgt
  intro M₀ hspec₀ htr₀ h01₀
  obtain ⟨ev₁, ev₂, α, β, hev_lt, _, _, hβα, heig1, heig2, hirr⟩ :=
    exists_eigen_of_spectrum_pos hspec₀ h01₀
  have hnot_term : ∀ m : ℕ, ¬ (GenContFract.of α).TerminatedAt m := fun m hm ↦ by
    obtain ⟨q, hq⟩ := (GenContFract.terminates_iff_rat α).mp ⟨m, hm⟩; exact hirr q hq
  obtain ⟨N₀, hN₀⟩ := GenContFract.of_convergence_epsilon α (α - β) (sub_pos.mpr hβα)
  set n : ℕ := 2 * N₀
  obtain ⟨p₀, q₀, hp₀, hq₀⟩ := of_contsAux_int α (n + 1)
  obtain ⟨p₁, q₁, hp₁, hq₁⟩ := of_contsAux_int α (n + 2)
  have hnum0 : (GenContFract.of α).nums n = p₀ := by
    simpa [GenContFract.num_eq_conts_a, GenContFract.nth_cont_eq_succ_nth_contAux] using hp₀
  have hden0 : (GenContFract.of α).dens n = q₀ := by
    simpa [GenContFract.den_eq_conts_b, GenContFract.nth_cont_eq_succ_nth_contAux] using hq₀
  have hnum1 : (GenContFract.of α).nums (n + 1) = p₁ := by
    simpa [GenContFract.num_eq_conts_a, GenContFract.nth_cont_eq_succ_nth_contAux] using hp₁
  have hden1 : (GenContFract.of α).dens (n + 1) = q₁ := by
    simpa [GenContFract.den_eq_conts_b, GenContFract.nth_cont_eq_succ_nth_contAux] using hq₁
  have hdet_cf : q₀ * p₁ - q₁ * p₀ = 1 := by
    have hd := SimpContFract.determinant (s := SimpContFract.of α) (n := n) (hnot_term n)
    rw [show (-1 : ℝ) ^ (n + 1) = -1 by
      rw [show n = 2 * N₀ from rfl, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]] at hd
    have hZ : p₀ * q₁ - q₀ * p₁ = -1 := by
      exact_mod_cast (by simpa [SimpContFract.of, hnum0, hden0, hnum1, hden1] using hd :
        (p₀ : ℝ) * q₁ - q₀ * p₁ = -1)
    linarith
  set C : GL (Fin 2) ℤ :=
    { val := Matrix.of fun i j ↦ match i, j with | 0, 0 => q₀ | 0, 1 => q₁ | 1, 0 => p₀ | 1, 1 => p₁
      inv := Matrix.of fun i j ↦ match i, j with
        | 0, 0 => p₁ | 0, 1 => -q₁ | 1, 0 => -p₀ | 1, 1 => q₀
      val_inv := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two] <;> linarith
      inv_val := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two] <;> linarith }
  set N := C.inv * M₀ * (C : Matrix (Fin 2) (Fin 2) ℤ)
  have hconj : IsGL2ZConjugate M₀ N := ⟨C⁻¹, by
    change C.inv * M₀ = C.inv * M₀ * (C : Matrix (Fin 2) (Fin 2) ℤ) * C.inv
    rw [Matrix.mul_assoc, Matrix.mul_assoc, C.val_inv, Matrix.mul_one]⟩
  have hq0_pos : (0 : ℝ) < q₀ := by
    rw [← hden0]; exact PaperLib.ContFract.dens_pos (ContFract.of α) n
  have hq1_pos : (0 : ℝ) < q₁ := by
    rw [← hden1]; exact PaperLib.ContFract.dens_pos (ContFract.of α) (n + 1)
  have hq_le : (q₀ : ℝ) ≤ q₁ := by rw [← hden0, ← hden1]; exact GenContFract.of_den_mono
  have hconv0 : (GenContFract.of α).convs n = (p₀ : ℝ) / q₀ := by
    rw [GenContFract.conv_eq_num_div_den, hnum0, hden0]
  have hconv1 : (GenContFract.of α).convs (n + 1) = (p₁ : ℝ) / q₁ := by
    rw [GenContFract.conv_eq_num_div_den, hnum1, hden1]
  have hc0_lt_α : (p₀ : ℝ) / q₀ < α := by
    rw [← hconv0]; exact (PaperLib.GenContFract.of_convs_even_lt_iff α N₀).mpr (hnot_term n)
  have hα_lt_c1 : α < (p₁ : ℝ) / q₁ := by
    rw [← hconv1]; exact (PaperLib.GenContFract.lt_of_convs_odd_iff α N₀).mpr (hnot_term (n + 1))
  have hβ_lt_c0 : β < (p₀ : ℝ) / q₀ := by
    have hdist := hN₀ n (by omega)
    rw [hconv0, abs_of_pos (sub_pos.mpr hc0_lt_α)] at hdist; linarith
  have hnum_α : 0 < (q₀ : ℝ) * α - p₀ := by linarith [(div_lt_iff₀ hq0_pos).mp hc0_lt_α]
  have hden_α : 0 < (p₁ : ℝ) - q₁ * α := by linarith [(lt_div_iff₀ hq1_pos).mp hα_lt_c1]
  have hstep_lt : (p₁ : ℝ) - q₁ * α < q₀ * α - p₀ := by
    have habs :=
      PaperLib.GenContFract.abs_dens_mul_sub_nums_succ_lt (v := α) (n := n) (hnot_term n)
    rw [hden0, hnum0, hden1, hnum1, abs_of_neg (by linarith), abs_of_pos hnum_α] at habs; linarith
  set α' : ℝ := ((q₀ : ℝ) * α - p₀) / (p₁ - q₁ * α)
  have hden_β : 0 < (p₁ : ℝ) - q₁ * β := by
    linarith [(lt_div_iff₀ hq1_pos).mp (hβ_lt_c0.trans (hc0_lt_α.trans hα_lt_c1))]
  have hβ_step_lt : (p₀ : ℝ) - q₀ * β < p₁ - q₁ * β := by
    rw [show (p₀ : ℝ) - q₀ * β = q₀ * ((p₀ : ℝ) / q₀ - β) by field_simp [hq0_pos.ne'],
      show (p₁ : ℝ) - q₁ * β = q₁ * ((p₁ : ℝ) / q₁ - β) by field_simp [hq1_pos.ne']]; nlinarith
  set β' : ℝ := -((p₀ : ℝ) - q₀ * β) / (p₁ - q₁ * β)
  have hβ'_neg : β' < 0 :=
    div_neg_of_neg_of_pos (by linarith [(lt_div_iff₀ hq0_pos).mp hβ_lt_c0]) hden_β
  have hβ'_gt : -1 < β' := by
    change -1 < -((p₀ : ℝ) - q₀ * β) / (p₁ - q₁ * β)
    rw [neg_div, lt_neg, neg_neg]; exact (div_lt_one hden_β).mpr hβ_step_lt
  have hNeig1 := conj_eigen_slope M₀ C rfl hden_α.ne' rfl heig1
  have hNeig2 : (N.map (Int.cast : ℤ → ℝ)) *ᵥ ![1, β'] = ev₂ • ![1, β'] := by
    have := conj_eigen_slope M₀ C rfl hden_β.ne' rfl heig2
    rwa [show ((q₀ : ℝ) * β - p₀) / (p₁ - q₁ * β) = β' by dsimp [β']; ring] at this
  have hN01_pos : 0 < N 0 1 := by
    have r1 := congrFun hNeig1 0; have r2 := congrFun hNeig2 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one] at r1 r2
    exact_mod_cast (show (0 : ℝ) < N 0 1 by nlinarith [(one_lt_div hden_α).mpr hstep_lt])
  obtain ⟨l, hl, hNl⟩ := (isReducedMatrix_def N).mp
    (isReducedMatrix_of_eigen_slopes (by rw [← hconj.det_eq]; exact hspec₀.1)
      (by rw [← hconj.trace_eq]; exact htr₀) hN01_pos ((one_lt_div hden_α).mpr hstep_lt)
      hβ'_gt hβ'_neg (quad_of_mulVec_slope N hNeig1) (quad_of_mulVec_slope N hNeig2))
  exact ⟨l, hl, hNl ▸ hconj⟩

/-- **Gauss reduction existence**: every unimodular `M : Matrix (Fin 2) (Fin 2) ℤ` with real
irrational spectrum is `PGL(2, ℤ)`-conjugate to `cfMatrixProd l`. -/
theorem exists_isReducedMatrix_isPGL2ZConjugate {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hspec : HasRealIrrationalSpectrum M) :
    ∃ l, IsPosNonemptyList l ∧ IsPGL2ZConjugate M (cfMatrixProd l) := by
  rcases lt_or_gt_of_ne hspec.trace_ne_zero with hneg | hpos
  · obtain ⟨l, hl, hconj⟩ :=
      exists_isReducedMatrix_isGL2ZConjugate_of_trace_pos hspec.neg
        (by rw [Matrix.trace_neg]; omega)
    exact ⟨l, hl, Or.inr (by simpa using hconj.neg)⟩
  · obtain ⟨l, hl, hconj⟩ := exists_isReducedMatrix_isGL2ZConjugate_of_trace_pos hspec hpos
    exact ⟨l, hl, Or.inl hconj⟩

/-- Combinatorial word-conjugacy lemma: `w ++ a = b ++ w` implies `b` is a cyclic rotation of `a`.
-/
theorem exists_rotate_of_append_eq {α : Type*} {w a b : List α} (h : w ++ a = b ++ w) :
    ∃ k, b = a.rotate k := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    have hlen : a.length = b.length := by
      have := congrArg List.length h; simp only [List.length_append] at this; omega
    by_cases hle : w.length ≤ a.length
    · have hb_take : b.take w.length = w := by
        simpa [List.take_left, List.take_append_of_le_length (by omega : w.length ≤ b.length)] using
          (congrArg (List.take w.length) h).symm
      set u := b.drop w.length
      have hb_eq : b = w ++ u := by rw [← hb_take, List.take_append_drop]
      have ha_eq : a = u ++ w := List.append_cancel_left (by rwa [hb_eq, List.append_assoc] at h)
      exact ⟨u.length, by rw [hb_eq, ha_eq, List.rotate_append_length_eq]⟩
    · by_cases ha_nil : a = []
      · subst ha_nil; exact ⟨0, by simp [List.eq_nil_of_length_eq_zero hlen.symm]⟩
      · have hw_take : w.take b.length = b := by
          simpa [List.take_left, List.take_append_of_le_length (by omega : b.length ≤ w.length)]
            using congrArg (List.take b.length) h
        set w' := w.drop b.length
        have h' : w' ++ a = b ++ w' := List.append_cancel_left
          (by rw [← List.append_assoc, ← hw_take, List.take_append_drop, hw_take]; exact h)
        exact ih w'.length (by have := List.length_pos_iff.mpr ha_nil; simp [w', ← hn]; omega)
          h' rfl

private lemma isGL2ZConjugate_cfMatrixProd_rotate_one (a : List ℤ) :
    IsGL2ZConjugate (cfMatrixProd a) (cfMatrixProd (a.rotate 1)) := by
  cases a with
  | nil => exact IsGL2ZConjugate.refl _
  | cons x r =>
    rw [show (x :: r).rotate 1 = r ++ [x] by simp [List.rotate_cons_succ]]
    refine ⟨(cfStepMatrixGL x)⁻¹, ?_⟩
    change (cfStepMatrixGL x).inv * cfMatrixProd (x :: r) =
      cfMatrixProd (r ++ [x]) * (cfStepMatrixGL x).inv
    have hinv : (cfStepMatrixGL x).inv * cfStepMatrix x = 1 := by
      rw [← coe_cfStepMatrixGL]; exact (cfStepMatrixGL x).inv_val
    have hval : cfStepMatrix x * (cfStepMatrixGL x).inv = 1 := by
      rw [← coe_cfStepMatrixGL]; exact (cfStepMatrixGL x).val_inv
    rw [cfMatrixProd_cons, cfMatrixProd_append, cfMatrixProd_singleton, ← Matrix.mul_assoc,
      hinv, Matrix.one_mul, Matrix.mul_assoc, hval, Matrix.mul_one]

private lemma conj_eigenvector_scale {Ma Mb : Matrix (Fin 2) (Fin 2) ℤ} {C : GL (Fin 2) ℤ}
    (hC : (C : Matrix (Fin 2) (Fin 2) ℤ) * Ma = Mb * (C : Matrix (Fin 2) (Fin 2) ℤ))
    (hMb01 : (0 : ℝ) < (Mb 0 1 : ℝ)) {ev xa xb : ℝ}
    (ha : Ma.map (Int.cast : ℤ → ℝ) *ᵥ ![1, xa] = ev • ![1, xa])
    (hb : Mb.map (Int.cast : ℤ → ℝ) *ᵥ ![1, xb] = ev • ![1, xb]) :
    ∃ s : ℝ, s ≠ 0 ∧ (C : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℝ) *ᵥ ![1, xa] =
      s • ![1, xb] := by
  have hCR : (C : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℝ) * Ma.map Int.cast =
      Mb.map Int.cast * (C : Matrix (Fin 2) (Fin 2) ℤ).map Int.cast := by
    rw [← map_intCast_mul, ← map_intCast_mul, hC]
  set u := (C : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℝ) *ᵥ ![1, xa] with hu_def
  have hu_eig : Mb.map (Int.cast : ℤ → ℝ) *ᵥ u = ev • u := by
    rw [hu_def, Matrix.mulVec_mulVec, ← hCR, ← Matrix.mulVec_mulVec, ha, Matrix.mulVec_smul]
  have h0b := congrFun hb 0; have h0u := congrFun hu_eig 0
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply, Pi.smul_apply,
    smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one] at h0b h0u
  have hu1 : u 1 = u 0 * xb := by
    have hmul : (Mb 0 1 : ℝ) * (u 1 - u 0 * xb) = 0 := by linear_combination h0u - u 0 * h0b
    linarith [(mul_eq_zero.mp hmul).resolve_left hMb01.ne']
  have hu0_ne : u 0 ≠ 0 := fun h0 ↦ by
    have hu_zero : u = 0 := by ext i; fin_cases i <;> simp [h0, hu1]
    have hCC : C.inv.map (Int.cast : ℤ → ℝ) * (C : Matrix (Fin 2) (Fin 2) ℤ).map Int.cast = 1 := by
      rw [← map_intCast_mul, C.inv_val]; ext i j; fin_cases i <;> fin_cases j <;> simp
    have h1 : (![1, xa] : Fin 2 → ℝ) = 0 := by
      calc
        (![1, xa] : Fin 2 → ℝ) = 1 *ᵥ ![1, xa] := (Matrix.one_mulVec _).symm
        _ = (C.inv.map (Int.cast : ℤ → ℝ) * (C : Matrix (Fin 2) (Fin 2) ℤ).map Int.cast) *ᵥ
            ![1, xa] := by rw [hCC]
        _ = C.inv.map (Int.cast : ℤ → ℝ) *ᵥ u := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hu_zero, Matrix.mulVec_zero]
    have := congrFun h1 0; norm_num at this
  exact ⟨u 0, hu0_ne, by ext i; fin_cases i <;> simp [hu1]⟩

private lemma exists_pow_mul_isReduced {Mb : Matrix (Fin 2) (Fin 2) ℤ} {C' : GL (Fin 2) ℤ}
    (hMb_det : IsUnit Mb.det) {ev₁ ev₂ αa βa αb βb μ ν : ℝ}
    (hev₁ : 1 < ev₁) (hev₂ : |ev₂| < 1) (hαa : 1 < αa) (hβa1 : -1 < βa) (hβa0 : βa < 0)
    (hαb : 1 < αb) (hμ : 0 < μ)
    (heig_b1 : Mb.map (Int.cast : ℤ → ℝ) *ᵥ ![1, αb] = ev₁ • ![1, αb])
    (heig_b2 : Mb.map (Int.cast : ℤ → ℝ) *ᵥ ![1, βb] = ev₂ • ![1, βb])
    (hCva : (C' : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℝ) *ᵥ ![1, αa] = μ • ![1, αb])
    (hCwa : (C' : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℝ) *ᵥ ![1, βa] = ν • ![1, βb]) :
    ∃ t : ℕ, IsReducedMatrix (Mb ^ t * (C' : Matrix (Fin 2) (Fin 2) ℤ)) := by
  have hpow : ∀ (t : ℕ) (v : Fin 2 → ℝ) (l : ℝ), Mb.map (Int.cast : ℤ → ℝ) *ᵥ v = l • v →
      (Mb ^ t).map (Int.cast : ℤ → ℝ) *ᵥ v = l ^ t • v := fun t v l hv ↦ by
    induction t with
    | zero => simp [Matrix.one_mulVec]
    | succ t ih =>
      rw [pow_succ', map_intCast_mul, ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hv,
        smul_smul, pow_succ', mul_comm]
  set Δa := αa - βa; have hΔa : 0 < Δa := by linarith
  set c₀ := (-βa) / Δa; set c₁ := 1 / Δa; set d₀ := αa / Δa; set d₁ := (-1) / Δa
  have hc₀ : 0 < c₀ := div_pos (by linarith) hΔa
  have hc₀_lt : c₀ < c₁ := div_lt_div_of_pos_right (by linarith) hΔa
  set ρ := |ev₂| / ev₁
  have hρ_nn : 0 ≤ ρ := div_nonneg (abs_nonneg _) (by linarith)
  have hρ_lt1 : ρ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  set Merr := (|d₀| + |d₁|) * (1 + |βb|) * |ν| + 1
  set gap := min (c₀ * μ) (min ((c₁ - c₀) * μ) (c₀ * (αb - 1) * μ))
  have hgap : 0 < gap := lt_min (mul_pos hc₀ hμ)
    (lt_min (mul_pos (by linarith) hμ) (mul_pos (mul_pos hc₀ (by linarith)) hμ))
  obtain ⟨t, ht⟩ := (Metric.tendsto_atTop.mp (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nn hρ_lt1))
    (gap / (2 * Merr)) (by positivity)
  have hρt : ρ ^ t < gap / (2 * Merr) := by
    have h := ht t le_rfl; rwa [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hρ_nn t)] at h
  set Ct := Mb ^ t * (C' : Matrix (Fin 2) (Fin 2) ℤ)
  have hCt_eig : ∀ {u v : Fin 2 → ℝ} {s l : ℝ}, (C' : Matrix (Fin 2) (Fin 2) ℤ).map Int.cast *ᵥ u =
      s • v → Mb.map Int.cast *ᵥ v = l • v → Ct.map Int.cast *ᵥ u = (s * l ^ t) • v :=
    fun hC hM ↦ by rw [show Ct = Mb ^ t * (C' : Matrix (Fin 2) (Fin 2) ℤ) from rfl, map_intCast_mul,
      ← Matrix.mulVec_mulVec, hC, Matrix.mulVec_smul, hpow t _ _ hM, smul_smul, mul_comm]
  have hcol : ∀ (j : Fin 2) (c d : ℝ), (fun i ↦ if i = j then (1 : ℝ) else 0) =
      c • ![1, αa] + d • ![1, βa] → (Ct 0 j : ℝ) = c * μ * ev₁ ^ t + d * ν * ev₂ ^ t ∧
      (Ct 1 j : ℝ) = c * αb * μ * ev₁ ^ t + d * βb * ν * ev₂ ^ t := fun j c d hvec ↦ by
    have h := congrArg (Ct.map (Int.cast : ℤ → ℝ) *ᵥ ·) hvec
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hCt_eig hCva heig_b1,
      hCt_eig hCwa heig_b2] at h
    refine ⟨?_, ?_⟩
    · have h0 := congrFun h 0
      fin_cases j <;> (simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
        Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceEq, ite_true, ite_false, mul_one,
        mul_zero, add_zero, zero_add, Pi.add_apply, Pi.smul_apply, Matrix.cons_val_zero,
        smul_eq_mul] at h0 ⊢; ring_nf at h0 ⊢; exact h0)
    · have h1 := congrFun h 1
      fin_cases j <;> (simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
        Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceEq, ite_true, ite_false, mul_one,
        mul_zero, add_zero, zero_add, Pi.add_apply, Pi.smul_apply, Matrix.cons_val_one,
        Matrix.cons_val_zero, smul_eq_mul] at h1 ⊢; ring_nf at h1 ⊢; exact h1)
  obtain ⟨h00, h10⟩ := hcol 0 c₀ d₀
    (by ext i; fin_cases i <;> simp [c₀, d₀] <;> field_simp [hΔa.ne'] <;> ring)
  obtain ⟨h01, h11⟩ := hcol 1 c₁ d₁
    (by ext i; fin_cases i <;> simp [c₁, d₁] <;> field_simp [hΔa.ne'] <;> ring)
  have hev₁t : 0 < ev₁ ^ t := pow_pos (by linarith) t
  have herr_bd : ∀ k m : ℝ, |k| ≤ |d₀| + |d₁| → |m| ≤ 1 + |βb| →
      |k * m * ν * ev₂ ^ t| < gap * ev₁ ^ t / 2 := fun k m hk hm ↦ by
    have h1 : |k * m * ν * ev₂ ^ t| ≤ Merr * (ρ ^ t * ev₁ ^ t) := by
      rw [abs_mul, abs_mul, abs_mul, show |ev₂ ^ t| = ρ ^ t * ev₁ ^ t by
        rw [abs_pow, div_pow, div_mul_cancel₀ _ hev₁t.ne']]
      have hkm : |k| * |m| * |ν| ≤ Merr := by
        have := mul_le_mul hk hm (abs_nonneg _) (by positivity); nlinarith [abs_nonneg ν]
      exact mul_le_mul_of_nonneg_right hkm (by positivity)
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * Merr)).mp hρt; nlinarith
  have he00 := herr_bd d₀ 1 (by linarith [abs_nonneg d₁]) (by simp)
  have he01 := herr_bd d₁ 1 (by linarith [abs_nonneg d₀]) (by simp)
  have he10 := herr_bd d₀ βb (by linarith [abs_nonneg d₁]) (by linarith)
  have he11 := herr_bd d₁ βb (by linarith [abs_nonneg d₀]) (by linarith)
  simp only [mul_one] at he00 he01
  have hgap1 : gap ≤ c₀ * μ := min_le_left _ _
  have hgap2 : gap ≤ (c₁ - c₀) * μ := (min_le_right _ _).trans (min_le_left _ _)
  have hgap3 : gap ≤ c₀ * (αb - 1) * μ := (min_le_right _ _).trans (min_le_right _ _)
  have hg1 := mul_le_mul_of_nonneg_right hgap1 hev₁t.le
  have hg2 : gap * ev₁ ^ t ≤ c₁ * μ * ev₁ ^ t - c₀ * μ * ev₁ ^ t := by
    have := mul_le_mul_of_nonneg_right hgap2 hev₁t.le
    linarith [show (c₁ - c₀) * μ * ev₁ ^ t = c₁ * μ * ev₁ ^ t - c₀ * μ * ev₁ ^ t by ring]
  have hg3 : gap * ev₁ ^ t ≤ c₀ * αb * μ * ev₁ ^ t - c₀ * μ * ev₁ ^ t := by
    have := mul_le_mul_of_nonneg_right hgap3 hev₁t.le
    linarith [show c₀ * (αb - 1) * μ * ev₁ ^ t = c₀ * αb * μ * ev₁ ^ t - c₀ * μ * ev₁ ^ t by ring]
  have hg4 : gap * ev₁ ^ t ≤ c₁ * αb * μ * ev₁ ^ t - c₁ * μ * ev₁ ^ t := by
    have := mul_le_mul_of_nonneg_right (hgap3.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc₀_lt.le (by linarith)) hμ.le)) hev₁t.le
    linarith [show c₁ * (αb - 1) * μ * ev₁ ^ t = c₁ * αb * μ * ev₁ ^ t - c₁ * μ * ev₁ ^ t by ring]
  have hg5 : gap * ev₁ ^ t ≤ c₁ * αb * μ * ev₁ ^ t - c₀ * αb * μ * ev₁ ^ t := by
    have := mul_le_mul_of_nonneg_right (hgap2.trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by linarith) hαb.le) hμ.le)) hev₁t.le
    linarith [show (c₁ - c₀) * αb * μ * ev₁ ^ t =
      c₁ * αb * μ * ev₁ ^ t - c₀ * αb * μ * ev₁ ^ t by ring]
  have hg_pos : 0 < gap * ev₁ ^ t := mul_pos hgap hev₁t
  have hR00 : (0 : ℝ) < Ct 0 0 := by rw [h00]; linarith [neg_abs_le (d₀ * ν * ev₂ ^ t)]
  have hR00_01 : (Ct 0 0 : ℝ) < Ct 0 1 := by
    rw [h00, h01]; linarith [le_abs_self (d₀ * ν * ev₂ ^ t), neg_abs_le (d₁ * ν * ev₂ ^ t)]
  have hR00_10 : (Ct 0 0 : ℝ) < Ct 1 0 := by
    rw [h00, h10]; linarith [le_abs_self (d₀ * ν * ev₂ ^ t), neg_abs_le (d₀ * βb * ν * ev₂ ^ t)]
  have hR01_11 : (Ct 0 1 : ℝ) < Ct 1 1 := by
    rw [h01, h11]; linarith [le_abs_self (d₁ * ν * ev₂ ^ t), neg_abs_le (d₁ * βb * ν * ev₂ ^ t)]
  have hR10_11 : (Ct 1 0 : ℝ) < Ct 1 1 := by
    rw [h10, h11]
    linarith [le_abs_self (d₀ * βb * ν * ev₂ ^ t), neg_abs_le (d₁ * βb * ν * ev₂ ^ t)]
  refine ⟨t, (isReducedMatrix_iff_entries Ct).mpr ⟨?_, by exact_mod_cast hR00.le,
    by exact_mod_cast hR00_01.le, by exact_mod_cast hR00_10.le, by exact_mod_cast hR01_11.le,
    by exact_mod_cast hR10_11.le,
    Int.add_one_le_of_lt (by exact_mod_cast (hR00.trans hR00_01)),
    Int.add_one_le_of_lt (by exact_mod_cast (hR00.trans hR00_10))⟩⟩
  rw [show Ct = Mb ^ t * (C' : Matrix (Fin 2) (Fin 2) ℤ) from rfl, Matrix.det_mul, Matrix.det_pow]
  exact (hMb_det.pow t).mul ((Matrix.isUnit_iff_isUnit_det _).mp C'.isUnit)

/-- **Conjugacy uniqueness for reduced matrices in `GL(2, ℤ)`**: two positive words produce
`GL(2, ℤ)`-conjugate transfer matrices iff one is a cyclic rotation of the other. -/
theorem isGL2ZConjugate_cfMatrixProd_iff_rotate {a b : List ℤ}
    (ha : IsPosNonemptyList a) (hb : IsPosNonemptyList b) :
    IsGL2ZConjugate (cfMatrixProd a) (cfMatrixProd b) ↔ ∃ k, b = a.rotate k := by
  constructor
  · intro hconj
    set Ma := cfMatrixProd a; set Mb := cfMatrixProd b
    have htr_eq : (Ma.trace : ℝ) = Mb.trace := by exact_mod_cast hconj.trace_eq
    have hdet_eq : (Ma.det : ℝ) = Mb.det := by exact_mod_cast hconj.det_eq
    obtain ⟨C, hC⟩ := hconj
    have hMa : IsReducedMatrix Ma := (isReducedMatrix_def Ma).mpr ⟨a, ha, rfl⟩
    have hMb : IsReducedMatrix Mb := (isReducedMatrix_def Mb).mpr ⟨b, hb, rfl⟩
    obtain ⟨ev₁, ev₂, αa, βa, hev₁, hev₂, hsum_a, hprod_a, hαa, hβa1, hβa0, heig_a1, heig_a2⟩ :=
      exists_eigen_slopes_of_isReducedMatrix hMa
    obtain ⟨ev₁', ev₂', αb, βb, hev₁', _, hsum_b, hprod_b, hαb, _, _, heig_b1, heig_b2⟩ :=
      exists_eigen_slopes_of_isReducedMatrix hMb
    have hev_eq : ev₁' = ev₁ ∧ ev₂' = ev₂ := by
      rcases mul_eq_zero.mp (show (ev₁' - ev₁) * (ev₁' - ev₂) = 0 by nlinarith) with h | h
      · exact ⟨by linarith, by linarith⟩
      · exfalso; linarith [le_abs_self ev₂]
    rcases hev_eq with ⟨rfl, rfl⟩
    have hMb01 : (0 : ℝ) < Mb 0 1 := by
      exact_mod_cast ((isReducedMatrix_iff_entries Mb).mp hMb).2.2.2.2.2.2.1
    obtain ⟨μ₀, hμ₀_ne, hCva₀⟩ := conj_eigenvector_scale hC hMb01 heig_a1 heig_b1
    obtain ⟨C', hC', μ, hμ, hC'va⟩ : ∃ (C' : GL (Fin 2) ℤ),
        (C' : Matrix (Fin 2) (Fin 2) ℤ) * Ma = Mb * (C' : Matrix (Fin 2) (Fin 2) ℤ) ∧
        ∃ μ : ℝ, 0 < μ ∧ (C' : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℝ) *ᵥ ![1, αa] =
          μ • ![1, αb] := by
      rcases lt_or_gt_of_ne hμ₀_ne with hneg | hpos
      · refine ⟨-C, by simp [hC], -μ₀, by linarith, ?_⟩
        rw [show ((-C : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℝ) =
          -((C : Matrix (Fin 2) (Fin 2) ℤ).map Int.cast) by ext i j; simp,
          Matrix.neg_mulVec, hCva₀, neg_smul]
      · exact ⟨C, hC, μ₀, hpos, hCva₀⟩
    obtain ⟨ν, _, hC'wa⟩ := conj_eigenvector_scale hC' hMb01 heig_a2 heig_b2
    obtain ⟨t, hCt_red⟩ := exists_pow_mul_isReduced (isUnit_det_cfMatrixProd b)
      hev₁ hev₂ hαa hβa1 hβa0 hαb hμ heig_b1 heig_b2 hC'va hC'wa
    obtain ⟨w, hw, hCtw⟩ := (isReducedMatrix_def _).mp hCt_red
    have hcomm : (Mb ^ t * (C' : Matrix (Fin 2) (Fin 2) ℤ)) * Ma =
        Mb * (Mb ^ t * (C' : Matrix (Fin 2) (Fin 2) ℤ)) := by
      simp only [Matrix.mul_assoc, hC']
      rw [← Matrix.mul_assoc, ← pow_succ, pow_succ', Matrix.mul_assoc]
    exact exists_rotate_of_append_eq (cfMatrixProd_injective_of_pos (hw.append ha) (hb.append hw)
      (by rw [cfMatrixProd_append, cfMatrixProd_append, ← hCtw]; exact hcomm))
  · rintro ⟨k, rfl⟩; clear hb
    induction k with
    | zero => simpa using IsGL2ZConjugate.refl (cfMatrixProd a)
    | succ k ih =>
      rw [← List.rotate_rotate]; exact ih.trans (isGL2ZConjugate_cfMatrixProd_rotate_one _)

/-- **Conjugacy uniqueness for reduced matrices in `PGL(2, ℤ)`**. -/
theorem isPGL2ZConjugate_cfMatrixProd_iff_rotate {a b : List ℤ}
    (ha : IsPosNonemptyList a) (hb : IsPosNonemptyList b) :
    IsPGL2ZConjugate (cfMatrixProd a) (cfMatrixProd b) ↔ ∃ k, b = a.rotate k := by
  refine ⟨?_, fun h ↦ Or.inl ((isGL2ZConjugate_cfMatrixProd_iff_rotate ha hb).mpr h)⟩
  rintro (h | h)
  · exact (isGL2ZConjugate_cfMatrixProd_iff_rotate ha hb).mp h
  · exfalso
    have hta := IsReducedMatrix.trace_pos ((isReducedMatrix_def _).mpr ⟨a, ha, rfl⟩)
    have htb := IsReducedMatrix.trace_pos ((isReducedMatrix_def _).mpr ⟨b, hb, rfl⟩)
    have heq := h.trace_eq; rw [Matrix.trace_neg] at heq; omega

/-- **Finiteness of reduced matrices per `PGL(2, ℤ)`-conjugacy class**: for any `2 × 2` integer
matrix `M`, the set `{N | IsReducedMatrix N ∧ IsPGL2ZConjugate M N}` is finite. -/
theorem finite_isReducedMatrix_isPGL2ZConjugate (M : Matrix (Fin 2) (Fin 2) ℤ) :
    {N : Matrix (Fin 2) (Fin 2) ℤ | IsReducedMatrix N ∧ IsPGL2ZConjugate M N}.Finite := by
  let B : ℕ := M.trace.natAbs + 1
  let emb : (Fin 2 → Fin 2 → Fin B) → Matrix (Fin 2) (Fin 2) ℤ := fun f i j ↦ ((f i j : ℕ) : ℤ)
  refine (Set.finite_range emb).subset ?_
  rintro N ⟨hred, hconj⟩
  obtain ⟨_, h00, h00_01, h00_10, h01_11, h10_11, h01, h10⟩ :=
    (isReducedMatrix_iff_entries N).mp hred
  have htr_pos := hred.trace_pos
  have htr_le : N.trace ≤ (M.trace.natAbs : ℤ) := by
    rcases hconj.trace_eq_or_neg with ht | ht <;> omega
  have hentry : ∀ i j : Fin 2, 0 ≤ N i j ∧ (N i j).toNat < B := by
    have htrE := Matrix.trace_fin_two N
    exact Fin.forall_fin_two.mpr
      ⟨Fin.forall_fin_two.mpr ⟨⟨by omega, by dsimp [B]; omega⟩, ⟨by omega, by dsimp [B]; omega⟩⟩,
        Fin.forall_fin_two.mpr ⟨⟨by omega, by dsimp [B]; omega⟩, ⟨by omega, by dsimp [B]; omega⟩⟩⟩
  exact ⟨fun i j ↦ ⟨(N i j).toNat, (hentry i j).2⟩, by
    ext i j; exact Int.toNat_of_nonneg (hentry i j).1⟩

end GaussReduction

/-! ### 3. Sequence Difference and Periodicity Combinatorics -/

section SequenceDiffAndPeriodicity

/-- `HasSeqDiff u v d` holds when `u = p ++ d ++ s` and `v = p ++ s` for some `p, s`. -/
def HasSeqDiff {α : Type*} (u v d : List α) : Prop := ∃ p s, u = p ++ d ++ s ∧ v = p ++ s

theorem hasSeqDiff_def {α : Type*} (u v d : List α) :
    HasSeqDiff u v d ↔ ∃ p s, u = p ++ d ++ s ∧ v = p ++ s := Iff.rfl

@[simp] theorem hasSeqDiff_self_nil {α : Type*} (u : List α) : HasSeqDiff u u [] :=
  ⟨u, [], by simp, by simp⟩

theorem hasSeqDiff_append_middle {α : Type*} (p d s : List α) :
    HasSeqDiff (p ++ d ++ s) (p ++ s) d := ⟨p, s, rfl, rfl⟩

theorem HasSeqDiff.length_eq {α : Type*} {u v d : List α} (h : HasSeqDiff u v d) :
    u.length = v.length + d.length := by obtain ⟨_, _, rfl, rfl⟩ := h; simp; omega

theorem HasSeqDiff.cons {α : Type*} (a : α) {u v d : List α} (h : HasSeqDiff u v d) :
    HasSeqDiff (a :: u) (a :: v) d := by
  obtain ⟨p, s, rfl, rfl⟩ := h; exact ⟨a :: p, s, by simp, by simp⟩

theorem HasSeqDiff.append_left {α : Type*} (p : List α) {u v d : List α} (h : HasSeqDiff u v d) :
    HasSeqDiff (p ++ u) (p ++ v) d := by
  obtain ⟨p', s, rfl, rfl⟩ := h
  exact ⟨p ++ p', s, by simp [List.append_assoc], by simp [List.append_assoc]⟩

theorem HasSeqDiff.append_right {α : Type*} (s : List α) {u v d : List α} (h : HasSeqDiff u v d) :
    HasSeqDiff (u ++ s) (v ++ s) d := by
  obtain ⟨p, s', rfl, rfl⟩ := h
  exact ⟨p, s' ++ s, by simp [List.append_assoc], by simp [List.append_assoc]⟩

/-- Length of the longest common prefix of two lists. -/
def commonPrefixLen {α : Type*} [DecidableEq α] : List α → List α → ℕ
  | a :: u, b :: v => if a = b then commonPrefixLen u v + 1 else 0
  | _, _ => 0

theorem commonPrefixLen_def {α : Type*} [DecidableEq α] (u v : List α) :
    commonPrefixLen u v = match u, v with
      | a :: u', b :: v' => if a = b then commonPrefixLen u' v' + 1 else 0
      | _, _ => 0 := by cases u <;> cases v <;> rfl

@[simp] theorem commonPrefixLen_nil_left {α : Type*} [DecidableEq α] (v : List α) :
    commonPrefixLen [] v = 0 := by cases v <;> rfl

@[simp] theorem commonPrefixLen_nil_right {α : Type*} [DecidableEq α] (u : List α) :
    commonPrefixLen u [] = 0 := by cases u <;> rfl

@[simp] theorem commonPrefixLen_cons_self {α : Type*} [DecidableEq α] (a : α) (u v : List α) :
    commonPrefixLen (a :: u) (a :: v) = commonPrefixLen u v + 1 := by simp [commonPrefixLen]

@[simp] theorem commonPrefixLen_append_left {α : Type*} [DecidableEq α] (p u v : List α) :
    commonPrefixLen (p ++ u) (p ++ v) = p.length + commonPrefixLen u v := by
  induction p with | nil => simp | cons _ _ ih => simp [ih]; omega

/-- Extracts the middle difference of `u` relative to `v` by stripping longest common prefix/suffix.
-/
def seqDiff {α : Type*} [DecidableEq α] (u v : List α) : List α :=
  let k := commonPrefixLen u v; let u' := u.drop k; let v' := v.drop k
  (u'.reverse.drop (commonPrefixLen u'.reverse v'.reverse)).reverse

theorem seqDiff_def {α : Type*} [DecidableEq α] (u v : List α) :
    seqDiff u v = (let k := commonPrefixLen u v; let u' := u.drop k; let v' := v.drop k
      (u'.reverse.drop (commonPrefixLen u'.reverse v'.reverse)).reverse) := by rfl

@[simp] theorem seqDiff_cons_self {α : Type*} [DecidableEq α] (a : α) (u v : List α) :
    seqDiff (a :: u) (a :: v) = seqDiff u v := by simp [seqDiff]

@[simp] theorem seqDiff_append_left {α : Type*} [DecidableEq α] (p u v : List α) :
    seqDiff (p ++ u) (p ++ v) = seqDiff u v := by
  induction p with | nil => simp | cons _ _ ih => simpa [List.cons_append] using ih

private lemma seqDiff_append_middle_aux {α : Type*} [DecidableEq α] :
    ∀ (s d : List α), d ≠ [] →
      ∃ k, seqDiff (d ++ s) s = d.rotate k ∧ HasSeqDiff (d ++ s) s (d.rotate k)
  | [], d, _ => ⟨0, by simp [seqDiff], ⟨[], [], by simp, by simp⟩⟩
  | a :: s', d, hd => by
    match d with
    | [] => exact absurd rfl hd
    | x :: d' =>
      by_cases hxa : x = a
      · subst hxa
        have hrot : (x :: d').rotate 1 = d' ++ [x] := by simp [List.rotate_cons_succ]
        have hstep : (x :: d') ++ (x :: s') = x :: ((x :: d').rotate 1 ++ s') := by
          rw [hrot]; simp [List.append_assoc]
        obtain ⟨k', hsd, hhsd⟩ :=
          seqDiff_append_middle_aux s' ((x :: d').rotate 1) (by rw [hrot]; simp)
        exact ⟨1 + k', by rw [hstep, seqDiff_cons_self, hsd, List.rotate_rotate],
          by rw [hstep, ← List.rotate_rotate]; exact hhsd.cons x⟩
      · refine ⟨0, ?_, ⟨[], a :: s', by simp, by simp⟩⟩
        rw [seqDiff_def]; dsimp only
        rw [show commonPrefixLen ((x :: d') ++ (a :: s')) (a :: s') = 0 by
          simp [commonPrefixLen, hxa], List.drop_zero, List.drop_zero, List.reverse_append,
          show commonPrefixLen ((a :: s').reverse ++ (x :: d').reverse) (a :: s').reverse =
            (a :: s').reverse.length by simp,
          List.drop_left, List.reverse_reverse, List.rotate_zero]

/-- **Unconditional middle-difference rotation lemma**: for any `p, d, s` with `d ≠ []`,
`seqDiff (p ++ d ++ s) (p ++ s)` is a cyclic rotation of `d`. -/
theorem seqDiff_append_middle_eq_rotate {α : Type*} [DecidableEq α] (p d s : List α)
    (hd : d ≠ []) : ∃ k, seqDiff (p ++ d ++ s) (p ++ s) = d.rotate k := by
  rw [List.append_assoc, seqDiff_append_left]
  obtain ⟨k, hsd, _⟩ := seqDiff_append_middle_aux s d hd; exact ⟨k, hsd⟩

/-- For any `p, d, s` with `d ≠ []`, `seqDiff (p ++ d ++ s) (p ++ s)` is a valid `HasSeqDiff`
witness for `(p ++ d ++ s, p ++ s)`. -/
theorem hasSeqDiff_seqDiff_of_append_middle {α : Type*} [DecidableEq α] (p d s : List α)
    (hd : d ≠ []) : HasSeqDiff (p ++ d ++ s) (p ++ s) (seqDiff (p ++ d ++ s) (p ++ s)) := by
  rw [List.append_assoc, seqDiff_append_left]
  obtain ⟨_, hsd, hhsd⟩ := seqDiff_append_middle_aux s d hd; rw [hsd]; exact hhsd.append_left p

/-- Bi-infinite periodic extension of a nonempty list `l` to all integers `n : ℤ`. -/
def periodicExtend {α : Type*} (l : List α) (h : l ≠ []) (n : ℤ) : α :=
  l[(n % (l.length : ℤ)).toNat]'(by
    have hpos : (0 : ℤ) < l.length := Int.natCast_pos.mpr (List.length_pos_iff.mpr h)
    have := Int.emod_nonneg n hpos.ne'; have := Int.emod_lt_of_pos n hpos; omega)

theorem periodicExtend_def {α : Type*} (l : List α) (h : l ≠ []) (n : ℤ) :
    periodicExtend l h n = l[(n % (l.length : ℤ)).toNat]'(by
      have hpos : (0 : ℤ) < l.length := Int.natCast_pos.mpr (List.length_pos_iff.mpr h)
      have := Int.emod_nonneg n hpos.ne'; have := Int.emod_lt_of_pos n hpos; omega) := by rfl

@[simp] theorem periodicExtend_add_length {α : Type*} (l : List α) (h : l ≠ []) (n : ℤ) :
    periodicExtend l h (n + l.length) = periodicExtend l h n := by
  simp only [periodicExtend_def, Int.add_emod_right]

theorem periodicExtend_ofNat {α : Type*} (l : List α) (h : l ≠ []) (i : ℕ) (hi : i < l.length) :
    periodicExtend l h i = l[i] := by
  simp only [periodicExtend_def]; congr 1
  rw [← Int.natCast_emod, Nat.mod_eq_of_lt hi, Int.toNat_natCast]

theorem periodicExtend_rotate {α : Type*} (l : List α) (h : l ≠ []) (k : ℕ) (n : ℤ) :
    periodicExtend (l.rotate k) (by simpa using h) n = periodicExtend l h (n + k) := by
  simp only [periodicExtend_def]; rw [List.getElem_rotate]; congr 1
  have hpos : (0 : ℤ) < l.length := Int.natCast_pos.mpr (List.length_pos_iff.mpr h)
  have hnn := Int.emod_nonneg n hpos.ne'; have hnn' := Int.emod_nonneg (n + k) hpos.ne'
  have hmod : ((((n % (l.length : ℤ)).toNat + k) % l.length : ℕ) : ℤ) =
      (((n + k) % (l.length : ℤ)).toNat : ℤ) := by
    rw [Int.natCast_emod, Nat.cast_add, Int.toNat_of_nonneg hnn, Int.emod_add_emod,
      Int.toNat_of_nonneg hnn']
  simp only [List.length_rotate]; exact_mod_cast hmod

/-- Minimal positive rotation period of a list `l` (returning `0` when `l = []`). -/
def minimalPeriodLength {α : Type*} [DecidableEq α] (l : List α) : ℕ :=
  ((List.range' 1 l.length).find? fun k ↦ decide (l.rotate k = l)).getD 0

theorem minimalPeriodLength_def {α : Type*} [DecidableEq α] (l : List α) :
    minimalPeriodLength l =
      ((List.range' 1 l.length).find? fun k ↦ decide (l.rotate k = l)).getD 0 := by rfl

@[simp] theorem minimalPeriodLength_nil {α : Type*} [DecidableEq α] :
    minimalPeriodLength ([] : List α) = 0 := by rfl

private lemma minimalPeriodLength_spec {α : Type*} [DecidableEq α] {l : List α} (hl : l ≠ []) :
    0 < minimalPeriodLength l ∧ minimalPeriodLength l ≤ l.length ∧
      l.rotate (minimalPeriodLength l) = l ∧
      ∀ k, 0 < k → l.rotate k = l → minimalPeriodLength l ≤ k := by
  have hlen_pos : 0 < l.length := List.length_pos_iff.mpr hl
  obtain ⟨p, hp⟩ : ∃ p, (List.range' 1 l.length).find? (fun k ↦ decide (l.rotate k = l)) =
      some p := by
    rw [← Option.ne_none_iff_exists', ne_eq, List.find?_eq_none]; push Not
    exact ⟨l.length, List.mem_range'.mpr ⟨l.length - 1, by omega, by omega⟩,
      by simp [List.rotate_length]⟩
  rw [show minimalPeriodLength l = p by rw [minimalPeriodLength_def, hp]; rfl]
  obtain ⟨m, hm, hpm⟩ := List.mem_range'.mp (List.mem_of_find?_eq_some hp)
  have hpsat := List.find?_some (p := fun k ↦ decide (l.rotate k = l)) hp
  refine ⟨by omega, by omega, of_decide_eq_true hpsat, fun k hk hrot ↦ ?_⟩
  by_contra hlt
  obtain ⟨_, i, _, hpi, hmin⟩ := List.find?_eq_some_iff_getElem.mp hp
  have hpi' : p = 1 + i := by simpa [List.getElem_range'] using hpi.symm
  have hfalse := hmin (k - 1) (by omega)
  simp only [List.getElem_range', one_mul] at hfalse
  rw [show 1 + (k - 1) = k by omega, hrot] at hfalse; simp at hfalse

/-- The minimal period length of a nonempty list is strictly positive. -/
theorem minimalPeriodLength_pos {α : Type*} [DecidableEq α] {l : List α} (hl : l ≠ []) :
    0 < minimalPeriodLength l := (minimalPeriodLength_spec hl).1

/-- Rotating any list by its `minimalPeriodLength` leaves it unchanged. -/
theorem rotate_minimalPeriodLength {α : Type*} [DecidableEq α] (l : List α) :
    l.rotate (minimalPeriodLength l) = l := by
  by_cases hl : l = []
  · subst hl; simp
  · exact (minimalPeriodLength_spec hl).2.2.1

private lemma rotate_mul_period {α : Type*} {l : List α} {p : ℕ}
    (hrot : l.rotate p = l) (m : ℕ) : l.rotate (p * m) = l := by
  induction m with | zero => simp | succ m ih => rw [Nat.mul_succ, ← List.rotate_rotate, ih, hrot]

/-- Every rotation period `k` of a nonempty list `l` is divisible by `minimalPeriodLength l`. -/
theorem minimalPeriodLength_dvd_of_rotate_eq {α : Type*} [DecidableEq α] {l : List α}
    (hl : l ≠ []) {k : ℕ} (h : l.rotate k = l) : minimalPeriodLength l ∣ k := by
  obtain ⟨hp_pos, _, hrot_p, hmin⟩ := minimalPeriodLength_spec hl
  set p := minimalPeriodLength l
  have hrem : l.rotate (k % p) = l := by
    rwa [← Nat.div_add_mod k p, ← List.rotate_rotate, rotate_mul_period hrot_p] at h
  by_cases h0 : k % p = 0
  · exact Nat.dvd_of_mod_eq_zero h0
  · have := hmin (k % p) (Nat.pos_of_ne_zero h0) hrem; have := Nat.mod_lt k hp_pos; omega

/-- The minimal period length divides `l.length`. -/
theorem minimalPeriodLength_dvd_length {α : Type*} [DecidableEq α] (l : List α) :
    minimalPeriodLength l ∣ l.length := by
  by_cases hl : l = []
  · subst hl; simp
  · exact minimalPeriodLength_dvd_of_rotate_eq hl (List.rotate_length l)

/-- Two cyclic rotations `l.rotate i` and `l.rotate j` of a nonempty list `l` coincide iff
`i ≡ j [MOD minimalPeriodLength l]`. -/
theorem rotate_eq_rotate_iff_modEq {α : Type*} [DecidableEq α] {l : List α} (hl : l ≠ [])
    (i j : ℕ) : l.rotate i = l.rotate j ↔ i ≡ j [MOD minimalPeriodLength l] := by
  obtain ⟨hp_pos, _, hrot_p, _⟩ := minimalPeriodLength_spec hl
  set p := minimalPeriodLength l
  have hrot_mod : ∀ n : ℕ, l.rotate n = l.rotate (n % p) := fun n ↦ by
    conv_lhs => rw [← Nat.div_add_mod n p, ← List.rotate_rotate, rotate_mul_period hrot_p]
  refine ⟨fun h ↦ ?_, fun hmod ↦ by rw [hrot_mod i, hrot_mod j, hmod]⟩
  rw [Nat.ModEq]
  wlog hle : i % p ≤ j % p generalizing i j
  · exact (this j i h.symm (by omega)).symm
  have hdiff : l.rotate (j % p - i % p) = l := by
    have h1 : l.rotate (i % p) = l.rotate (i % p + (j % p - i % p)) := by
      rw [Nat.add_sub_of_le hle, ← hrot_mod, ← hrot_mod]; exact h
    rw [← List.rotate_rotate] at h1
    exact List.rotate_injective (i % p) (by
      dsimp only; rw [List.rotate_rotate, add_comm, ← List.rotate_rotate]; exact h1.symm)
  have := Nat.eq_zero_of_dvd_of_lt (minimalPeriodLength_dvd_of_rotate_eq hl hdiff)
    (by have := Nat.mod_lt j hp_pos; omega)
  omega

/-- The number of distinct cyclic rotations of `l` equals `minimalPeriodLength l`. -/
theorem card_image_rotate_range_eq_minimalPeriodLength {α : Type*} [DecidableEq α] (l : List α) :
    ((Finset.range l.length).image l.rotate).card = minimalPeriodLength l := by
  by_cases hl : l = []
  · subst hl; simp
  · obtain ⟨hp_pos, hp_le, _, _⟩ := minimalPeriodLength_spec hl
    set p := minimalPeriodLength l
    have himg : (Finset.range l.length).image l.rotate = (Finset.range p).image l.rotate := by
      ext x; simp only [Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨i, _, hx⟩ ↦ ⟨i % p, Nat.mod_lt i hp_pos,
        ((rotate_eq_rotate_iff_modEq hl (i % p) i).mpr (Nat.mod_modEq i p)).trans hx⟩,
        fun ⟨i, hi, hx⟩ ↦ ⟨i, hi.trans_le hp_le, hx⟩⟩
    rw [himg, Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hrot; simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    have hmod := (rotate_eq_rotate_iff_modEq hl i j).mp hrot
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hmod

/-- The cardinality of `Set.range l.rotate` for nonempty `l` equals `minimalPeriodLength l`. -/
theorem ncard_range_rotate_eq_minimalPeriodLength {α : Type*} [DecidableEq α] {l : List α}
    (hl : l ≠ []) : (Set.range l.rotate).ncard = minimalPeriodLength l := by
  have hset : Set.range l.rotate = ↑((Finset.range l.length).image l.rotate) := by
    ext x; simp only [Set.mem_range, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
    exact ⟨fun ⟨n, hx⟩ ↦ ⟨n % l.length, Nat.mod_lt n (List.length_pos_iff.mpr hl),
      (List.rotate_mod l n).trans hx⟩, fun ⟨n, _, hx⟩ ↦ ⟨n, hx⟩⟩
  rw [hset, Set.ncard_coe_finset, card_image_rotate_range_eq_minimalPeriodLength]

end SequenceDiffAndPeriodicity

/-! ### 4. Domain-Authentic Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete nontrivial rotation witness for `seqDiff`:
`seqDiff [9, 1, 2, 1, 3] [9, 1, 3] = [2, 1] = [1, 2].rotate 1`. -/
theorem seqDiff_rotate_witness :
    seqDiff ([9, 1, 2, 1, 3] : List ℤ) [9, 1, 3] = ([1, 2] : List ℤ).rotate 1 ∧
      HasSeqDiff ([9, 1, 2, 1, 3] : List ℤ) [9, 1, 3] [2, 1] :=
  ⟨by decide, ⟨[9, 1], [3], by decide, by decide⟩⟩

/-- Concrete conjugate and non-conjugate reduced matrix witnesses in `GL(2, ℤ)` and `PGL(2, ℤ)`. -/
theorem conjugate_and_nonconjugate_reduced_witness :
    IsGL2ZConjugate (cfMatrixProd ([1, 2] : List ℤ)) (cfMatrixProd ([2, 1] : List ℤ)) ∧
      ¬ IsPGL2ZConjugate (cfMatrixProd ([1, 2] : List ℤ)) (cfMatrixProd ([1, 3] : List ℤ)) := by
  refine ⟨(isGL2ZConjugate_cfMatrixProd_iff_rotate (by simp [isPosNonemptyList_def])
      (by simp [isPosNonemptyList_def])).mpr ⟨1, by decide⟩, fun h ↦ ?_⟩
  have htr := h.trace_eq_or_neg
  have ht1 : (cfMatrixProd ([1, 2] : List ℤ)).trace = 4 := by
    simp [Matrix.trace_fin_two, cfMatrixProd_cons, Matrix.mul_apply, Fin.sum_univ_two]
  have ht2 : (cfMatrixProd ([1, 3] : List ℤ)).trace = 5 := by
    simp [Matrix.trace_fin_two, cfMatrixProd_cons, Matrix.mul_apply, Fin.sum_univ_two]
  omega

end Witnesses

end GenContFract
