module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rankin-Selberg Dirichlet-Series Positivity and Unramified Satake Trace Inequalities

Graduate-textbook formalization of Jacquet-Shalika (1981, Section 3 and Theorem 4.4) and
Ramakrishnan (1994, Appendix Lemma 2) on unramified Satake eigenvalue tuples, conjugated
semisimple matrices in the complex general linear group, Hermitian Gram positivity of
Rankin-Selberg convolution traces, convergent logarithmic Rankin-Selberg Dirichlet series,
non-diagonal ground packets, and sharpness counterexamples:

1. **Unramified Satake tuples and conjugated general linear matrices**: contragredient conjugation
   `dspContragredient`, power-sum trace `dspSatakeTrace`, conjugated packet `DspSatakePacket` with
   matrix realization `dspPacketMatrix`, conjugation invariance of matrix power traces and
   determinants, Rankin-Selberg convolution trace `dspRankinTrace`, self-contragredient reality
   and squared-norm identity, unitary bounds, and generalized Ramanujan-Petersson trace bounds.
2. **Ramakrishnan Lemma 2 and Jacquet-Shalika Hermitian Gram positivity**: exact squared-norm
   identity across arbitrary ranks, Ramakrishnan factor-two inequality, polynomial and square-root
   Cauchy-Schwarz bounds with exact Lagrange imaginary-part remainder, `r`-tuple Hermitian Gram
   positivity `dspGramCombination`, and the sharp `4 * n ^ 2` unitary difference bound.
3. **Convergent logarithmic Rankin-Selberg Dirichlet and local Euler series**: pure-data place
   towers `DspDirichletPlaceTower` and global series `DspLogRankinSeries`, guarded reciprocals via
   units, summability closure under tempered bounds, exact infinite-series linearity, local
   prime-power Euler series summability and positivity, and global real-axis pole dominance.
4. **Closed non-diagonal ground producers and sharpness counterexamples**: explicit non-diagonal
   unipotent and hyperbolic conjugators in rank two and rank three, three pairwise-distinct ground
   instances per structure with closed rational sums, and four sharpness counterexamples.
-/

@[expose] public section
noncomputable section

open scoped BigOperators Matrix

namespace NumberTheory.LFunctions.DirichletSquarePos

private theorem fin2_forall {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ j : Fin 2, P j := by
  intro j
  fin_cases j
  · exact h0
  · exact h1
private theorem fin3_forall {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ j : Fin 3, P j := by
  intro j
  fin_cases j
  · exact h0
  · exact h1
  · exact h2

/-! ### 1. Unramified Satake Eigenvalue Tuples, Conjugated Matrices, and Power-Sum Traces -/
/-- Contragredient Satake eigenvalue tuple obtained by entrywise complex conjugation. -/
def dspContragredient {n : ℕ} (α : Fin n → ℂ) : Fin n → ℂ := fun j ↦ star (α j)
/-- Coordinate evaluation of `dspContragredient`. -/
@[scoped simp] theorem dspContragredient_apply {n : ℕ} (α : Fin n → ℂ) (j : Fin n) :
    dspContragredient α j = star (α j) := rfl
/-- Applying `dspContragredient` twice restores the original Satake tuple. -/
@[scoped simp] theorem dspContragredient_involutive {n : ℕ} (α : Fin n → ℂ) :
    dspContragredient (dspContragredient α) = α := by
  ext j
  simp [dspContragredient]
/-- Concrete rank-two evaluation producing `dspContragredient` on the right-hand side. -/
theorem producer_dspContragredient :
    ![(1 : ℂ), -Complex.I] = dspContragredient ![(1 : ℂ), Complex.I] :=
  funext (fin2_forall (by simp [dspContragredient]) (by simp [dspContragredient]))
/-- The `k`-th power-sum Satake trace `∑ j, (α j) ^ k` of an unramified Satake tuple `α`. -/
def dspSatakeTrace {n : ℕ} (α : Fin n → ℂ) (k : ℕ) : ℂ := ∑ j : Fin n, (α j) ^ k
/-- At exponent zero, `dspSatakeTrace α 0` equals the complexified rank `n`. -/
@[scoped simp]
theorem dspSatakeTrace_zero {n : ℕ} (α : Fin n → ℂ) : dspSatakeTrace α 0 = (n : ℂ) := by
  simp [dspSatakeTrace]
/-- At exponent one, `dspSatakeTrace α 1` is the sum of the Satake eigenvalues. -/
@[scoped simp]
theorem dspSatakeTrace_one {n : ℕ} (α : Fin n → ℂ) : dspSatakeTrace α 1 = ∑ j : Fin n, α j := by
  simp [dspSatakeTrace]
/-- Concrete rank-two evaluation producing `dspSatakeTrace` on the right-hand side. -/
theorem producer_dspSatakeTrace : (2 : ℂ) = dspSatakeTrace ![(1 : ℂ), -1] 2 := by
  norm_num [dspSatakeTrace, Fin.sum_univ_two]
/-- Contragredient conjugation conjugates the `k`-th power-sum Satake trace. -/
theorem dspSatakeTrace_contragredient {n : ℕ} (α : Fin n → ℂ) (k : ℕ) :
    dspSatakeTrace (dspContragredient α) k = star (dspSatakeTrace α k) := by
  simp only [dspSatakeTrace, dspContragredient, star_sum, star_pow]
/-- Pure-data unramified Satake packet pairing an eigenvalue tuple in `ℂ^n` with an invertible
conjugating matrix in `Matrix.GeneralLinearGroup (Fin n) ℂ`. -/
structure DspSatakePacket (n : ℕ) where
  /-- Semisimple Satake eigenvalues ordered along `Fin n`. -/
  eigenvalues : Fin n → ℂ
  /-- Invertible conjugating matrix in `GL_n(ℂ)`. -/
  conjugator : Matrix.GeneralLinearGroup (Fin n) ℂ
/-- Conjugated semisimple Satake matrix `g * diag(α) * g⁻¹` associated to a `DspSatakePacket`. -/
def dspPacketMatrix {n : ℕ} (P : DspSatakePacket n) : Matrix (Fin n) (Fin n) ℂ :=
  (P.conjugator : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal P.eigenvalues *
    ((P.conjugator⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)
/-- Contragredient packet preserving the conjugator while conjugating every eigenvalue. -/
def dspPacketContragredient {n : ℕ} (P : DspSatakePacket n) : DspSatakePacket n where
  eigenvalues := dspContragredient P.eigenvalues
  conjugator := P.conjugator
/-- Double contragredient involution on `DspSatakePacket`. -/
@[scoped simp] theorem dspPacketContragredient_involutive {n : ℕ} (P : DspSatakePacket n) :
    dspPacketContragredient (dspPacketContragredient P) = P := by
  cases P
  simp [dspPacketContragredient]
private theorem diagonal_pow_eq {n : ℕ} (α : Fin n → ℂ) (k : ℕ) :
    (Matrix.diagonal α) ^ k = Matrix.diagonal (fun j ↦ (α j) ^ k) := by
  induction k with
  | zero =>
    ext i j
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  | succ m ih =>
    rw [pow_succ, ih, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [pow_succ]
    · simp [hij]
/-- Taking the `k`-th matrix power of `dspPacketMatrix P` conjugates `diag(α^k)` by the same
element of `GL_n(ℂ)`. -/
theorem dspPacketMatrix_pow {n : ℕ} (P : DspSatakePacket n) (k : ℕ) :
    (dspPacketMatrix P) ^ k =
      (P.conjugator : Matrix (Fin n) (Fin n) ℂ) *
        Matrix.diagonal (fun j ↦ (P.eigenvalues j) ^ k) *
        ((P.conjugator⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) := by
  let g : Matrix (Fin n) (Fin n) ℂ := P.conjugator
  let gi : Matrix (Fin n) (Fin n) ℂ :=
    ((P.conjugator⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)
  have hgi : gi * g = 1 := P.conjugator.inv_val
  have hig : g * gi = 1 := P.conjugator.val_inv
  change (dspPacketMatrix P) ^ k = g * Matrix.diagonal (fun j ↦ (P.eigenvalues j) ^ k) * gi
  induction k with
  | zero => simp [hig]
  | succ m ih =>
    rw [pow_succ, ih]
    change (g * Matrix.diagonal (fun j ↦ (P.eigenvalues j) ^ m) * gi) *
        (g * Matrix.diagonal P.eigenvalues * gi) =
      g * Matrix.diagonal (fun j ↦ (P.eigenvalues j) ^ (m + 1)) * gi
    calc
      (g * Matrix.diagonal (fun j ↦ (P.eigenvalues j) ^ m) * gi) *
          (g * Matrix.diagonal P.eigenvalues * gi)
        = g * Matrix.diagonal (fun j ↦ (P.eigenvalues j) ^ m) * (gi * g) *
            Matrix.diagonal P.eigenvalues * gi := by simp only [Matrix.mul_assoc]
      _ = g * (Matrix.diagonal (fun j ↦ (P.eigenvalues j) ^ m) *
            Matrix.diagonal P.eigenvalues) * gi := by
          rw [hgi, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = g * Matrix.diagonal (fun j ↦ (P.eigenvalues j) ^ (m + 1)) * gi := by
          rw [← diagonal_pow_eq, ← pow_succ, diagonal_pow_eq]
/-- Conjugation invariance: the matrix trace of `(dspPacketMatrix P) ^ k` equals the power-sum
Satake trace `dspSatakeTrace P.eigenvalues k` regardless of the `GL_n(ℂ)` conjugator. -/
theorem trace_dspPacketMatrix_pow {n : ℕ} (P : DspSatakePacket n) (k : ℕ) :
    Matrix.trace ((dspPacketMatrix P) ^ k) = dspSatakeTrace P.eigenvalues k := by
  have hgi :
      ((P.conjugator⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
        (P.conjugator : Matrix (Fin n) (Fin n) ℂ) = 1 := P.conjugator.inv_val
  rw [dspPacketMatrix_pow, Matrix.trace_mul_comm]
  rw [← Matrix.mul_assoc, hgi, Matrix.one_mul, Matrix.trace_diagonal]
  rfl
/-- Determinant invariance: `det (dspPacketMatrix P)` equals the product of the eigenvalues. -/
theorem det_dspPacketMatrix {n : ℕ} (P : DspSatakePacket n) :
    Matrix.det (dspPacketMatrix P) = ∏ j : Fin n, P.eigenvalues j := by
  let g : Matrix (Fin n) (Fin n) ℂ := P.conjugator
  let gi : Matrix (Fin n) (Fin n) ℂ :=
    ((P.conjugator⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)
  have hig : g * gi = 1 := P.conjugator.val_inv
  have hdet : Matrix.det g * Matrix.det gi = 1 := by
    rw [← Matrix.det_mul, hig, Matrix.det_one]
  change Matrix.det (g * Matrix.diagonal P.eigenvalues * gi) = ∏ j : Fin n, P.eigenvalues j
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
  calc
    Matrix.det g * (∏ i : Fin n, P.eigenvalues i) * Matrix.det gi
      = (Matrix.det g * Matrix.det gi) * ∏ i : Fin n, P.eigenvalues i := by ring
    _ = ∏ i : Fin n, P.eigenvalues i := by rw [hdet, one_mul]
/-- Local Rankin-Selberg convolution trace `∑ i, ∑ j, α_i^k * conj(β_j)^k` across arbitrary
ranks `n` and `m`. -/
def dspRankinTrace {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) (k : ℕ) : ℂ :=
  ∑ i : Fin n, ∑ j : Fin m, (α i) ^ k * (star (β j)) ^ k
/-- Concrete rank-two evaluation producing `dspRankinTrace` on the right-hand side. -/
theorem producer_dspRankinTrace : (4 : ℂ) = dspRankinTrace ![(1 : ℂ), -1] ![(1 : ℂ), -1] 2 := by
  norm_num [dspRankinTrace, Fin.sum_univ_two]
/-- Un-conjugated tensor power-sum trace `∑ i, ∑ j, α_i^k * β_j^k` (contrasted with
`dspRankinTrace` when contragredient conjugation is omitted). -/
def dspUnconjTensorTrace {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) (k : ℕ) : ℂ :=
  ∑ i : Fin n, ∑ j : Fin m, (α i) ^ k * (β j) ^ k
/-- Concrete evaluation producing `dspUnconjTensorTrace` on the right-hand side. -/
theorem producer_dspUnconjTensorTrace :
    (-4 : ℂ) = dspUnconjTensorTrace ![Complex.I, Complex.I] ![Complex.I, Complex.I] 1 := by
  simp [dspUnconjTensorTrace, Fin.sum_univ_two]
  ring_nf
/-- Factorization of the un-conjugated tensor trace as `a_α(k) * a_β(k)`. -/
theorem dspUnconjTensorTrace_eq_mul {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) (k : ℕ) :
    dspUnconjTensorTrace α β k = dspSatakeTrace α k * dspSatakeTrace β k := by
  rw [dspUnconjTensorTrace, dspSatakeTrace, dspSatakeTrace, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun i _ ↦ (Finset.mul_sum _ _ _).symm)
/-- Factorization of the Rankin-Selberg convolution trace as `a_α(k) * conj(a_β(k))`. -/
theorem dspRankinTrace_eq_mul_conj {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) (k : ℕ) :
    dspRankinTrace α β k = dspSatakeTrace α k * star (dspSatakeTrace β k) := by
  rw [dspRankinTrace, dspSatakeTrace, dspSatakeTrace, star_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ ↦ by rw [star_pow])
/-- Relationship between `dspRankinTrace` and `dspUnconjTensorTrace` on `dspContragredient`. -/
theorem dspRankinTrace_eq_unconj_contragredient {n m : ℕ}
    (α : Fin n → ℂ) (β : Fin m → ℂ) (k : ℕ) :
    dspRankinTrace α β k = dspUnconjTensorTrace α (dspContragredient β) k := rfl
/-- Hermitian conjugate symmetry of `dspRankinTrace` under swapping `α` and `β`. -/
theorem dspRankinTrace_swap {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) (k : ℕ) :
    dspRankinTrace β α k = star (dspRankinTrace α β k) := by
  rw [dspRankinTrace_eq_mul_conj, dspRankinTrace_eq_mul_conj, star_mul, star_star]
/-- Self-contragredient reality: the imaginary part of `dspRankinTrace α α k` vanishes. -/
theorem dspRankinTrace_self_im {n : ℕ} (α : Fin n → ℂ) (k : ℕ) :
    (dspRankinTrace α α k).im = 0 := by
  rw [dspRankinTrace_eq_mul_conj]
  simp [Complex.mul_im]
  ring
/-- Self-contragredient square identity: the real part of `dspRankinTrace α α k` equals
`‖dspSatakeTrace α k‖ ^ 2`. -/
theorem dspRankinTrace_self_re {n : ℕ} (α : Fin n → ℂ) (k : ℕ) :
    (dspRankinTrace α α k).re = ‖dspSatakeTrace α k‖ ^ 2 := by
  rw [dspRankinTrace_eq_mul_conj, Complex.sq_norm, Complex.normSq_apply]
  simp [Complex.mul_re]
/-- Self-contragredient nonnegativity: `0 ≤ (dspRankinTrace α α k).re` for every `α` and `k`. -/
theorem dspRankinTrace_self_re_nonneg {n : ℕ} (α : Fin n → ℂ) (k : ℕ) :
    0 ≤ (dspRankinTrace α α k).re := by
  rw [dspRankinTrace_self_re]
  positivity
/-- Predicate asserting that every eigenvalue in `α` lies on the complex unit circle. -/
def dspIsUnitaryTuple {n : ℕ} (α : Fin n → ℂ) : Prop := ∀ j : Fin n, ‖α j‖ = 1
/-- Predicate asserting that every eigenvalue in `α` has complex norm bounded by `B`. -/
def dspIsTemperedTuple {n : ℕ} (α : Fin n → ℂ) (B : ℝ) : Prop := ∀ j : Fin n, ‖α j‖ ≤ B
/-- Concrete ground proof producing `dspIsTemperedTuple` at bound `2`. -/
theorem dspIsTemperedTuple_hyperbolic_two : dspIsTemperedTuple ![(2 : ℂ), 1 / 2] 2 :=
  fin2_forall (by norm_num) (by norm_num)
/-- Contragredient conjugation preserves unitarity of Satake eigenvalue tuples. -/
theorem dspIsUnitaryTuple_contragredient {n : ℕ} {α : Fin n → ℂ} (hα : dspIsUnitaryTuple α) :
    dspIsUnitaryTuple (dspContragredient α) := by
  intro j
  rw [dspContragredient_apply, norm_star]
  exact hα j
/-- Every unitary Satake tuple is tempered with norm bound `1`. -/
theorem dspIsUnitaryTuple_imp_tempered {n : ℕ} {α : Fin n → ℂ} (hα : dspIsUnitaryTuple α) :
    dspIsTemperedTuple α 1 := fun j ↦ le_of_eq (hα j)
/-- Tempered power-sum trace bound: if `‖α j‖ ≤ B` for all `j`, then
`‖dspSatakeTrace α k‖ ≤ n * B ^ k`. -/
theorem norm_dspSatakeTrace_le_of_tempered {n : ℕ} {α : Fin n → ℂ} {B : ℝ}
    (hα : dspIsTemperedTuple α B) (k : ℕ) :
    ‖dspSatakeTrace α k‖ ≤ (n : ℝ) * B ^ k := by
  calc
    ‖dspSatakeTrace α k‖ = ‖∑ j : Fin n, (α j) ^ k‖ := rfl
    _ ≤ ∑ j : Fin n, ‖(α j) ^ k‖ := norm_sum_le _ _
    _ = ∑ j : Fin n, ‖α j‖ ^ k := by simp only [norm_pow]
    _ ≤ ∑ _ : Fin n, B ^ k :=
      Finset.sum_le_sum (fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hα j) k)
    _ = (n : ℝ) * B ^ k := by simp
/-- Unitary trace bound: if `‖α j‖ = 1` for all `j`, then `‖dspSatakeTrace α k‖ ≤ n`. -/
theorem norm_dspSatakeTrace_le_rank_of_unitary {n : ℕ} {α : Fin n → ℂ}
    (hα : dspIsUnitaryTuple α) (k : ℕ) : ‖dspSatakeTrace α k‖ ≤ (n : ℝ) := by
  simpa using norm_dspSatakeTrace_le_of_tempered (dspIsUnitaryTuple_imp_tempered hα) k
/-- Generalized Ramanujan-Petersson trace bound: if `0 ≤ q` and `‖α j‖ ≤ q ^ θ` for all `j`, then
`‖dspSatakeTrace α 1‖ ≤ n * q ^ θ` with nonnegative right-hand side `0 ≤ n * q ^ θ`. -/
theorem norm_dspSatakeTrace_one_le_rpow {n : ℕ} {α : Fin n → ℂ} {q θ : ℝ}
    (hq : 0 ≤ q) (hα : ∀ j : Fin n, ‖α j‖ ≤ q ^ θ) :
    ‖dspSatakeTrace α 1‖ ≤ (n : ℝ) * q ^ θ ∧ 0 ≤ (n : ℝ) * q ^ θ := by
  have hB : 0 ≤ q ^ θ := Real.rpow_nonneg hq θ
  have hbound := norm_dspSatakeTrace_le_of_tempered (B := q ^ θ) hα 1
  exact ⟨by simpa using hbound, mul_nonneg (Nat.cast_nonneg n) hB⟩
/-- Tempered Rankin-Selberg trace bound across arbitrary ranks `n` and `m`. -/
theorem norm_dspRankinTrace_le_of_tempered {n m : ℕ} {α : Fin n → ℂ} {β : Fin m → ℂ}
    {B₁ B₂ : ℝ} (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hα : dspIsTemperedTuple α B₁) (hβ : dspIsTemperedTuple β B₂) (k : ℕ) :
    ‖dspRankinTrace α β k‖ ≤ (n : ℝ) * (m : ℝ) * B₁ ^ k * B₂ ^ k := by
  rw [dspRankinTrace_eq_mul_conj, norm_mul, norm_star]
  have h1 := norm_dspSatakeTrace_le_of_tempered hα k
  have h2 := norm_dspSatakeTrace_le_of_tempered hβ k
  have h1_nn : 0 ≤ (n : ℝ) * B₁ ^ k := mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hB₁ k)
  have h2_nn : 0 ≤ (m : ℝ) * B₂ ^ k := mul_nonneg (Nat.cast_nonneg m) (pow_nonneg hB₂ k)
  have hprod := mul_le_mul h1 h2 (norm_nonneg _) h1_nn
  linarith [mul_nonneg h1_nn h2_nn]
/-- Unitary Rankin-Selberg trace bound: for unitary `α` and `β`,
`‖dspRankinTrace α β k‖ ≤ n * m`. -/
theorem norm_dspRankinTrace_le_mul_ranks_of_unitary {n m : ℕ}
    {α : Fin n → ℂ} {β : Fin m → ℂ}
    (hα : dspIsUnitaryTuple α) (hβ : dspIsUnitaryTuple β) (k : ℕ) :
    ‖dspRankinTrace α β k‖ ≤ (n : ℝ) * (m : ℝ) := by
  simpa using norm_dspRankinTrace_le_of_tempered zero_le_one zero_le_one
    (dspIsUnitaryTuple_imp_tempered hα) (dspIsUnitaryTuple_imp_tempered hβ) k

/-! ### 2. Ramakrishnan Lemma 2, Cauchy-Schwarz, and Jacquet-Shalika Hermitian Gram Positivity -/
/-- Exact Rankin-Selberg difference-square identity (across equal or unequal ranks `n` and `m`):
`‖a_α(k) - a_β(k)‖^2 = Re a_{α × α̃}(k) + Re a_{β × β̃}(k) - 2 Re a_{α × β̃}(k)`. -/
theorem norm_sub_dspSatakeTrace_sq {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) (k : ℕ) :
    ‖dspSatakeTrace α k - dspSatakeTrace β k‖ ^ 2 =
      (dspRankinTrace α α k).re + (dspRankinTrace β β k).re -
        2 * (dspRankinTrace α β k).re := by
  rw [dspRankinTrace_self_re, dspRankinTrace_self_re, dspRankinTrace_eq_mul_conj]
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
  rw [Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
  simp [Complex.sub_re, Complex.sub_im, Complex.mul_re]
  ring
private theorem norm_add_dspSatakeTrace_sq {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) (k : ℕ) :
    ‖dspSatakeTrace α k + dspSatakeTrace β k‖ ^ 2 =
      (dspRankinTrace α α k).re + (dspRankinTrace β β k).re +
        2 * (dspRankinTrace α β k).re := by
  rw [dspRankinTrace_self_re, dspRankinTrace_self_re, dspRankinTrace_eq_mul_conj]
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
  rw [Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
  simp [Complex.add_re, Complex.add_im, Complex.mul_re]
  ring
/-- Nonnegativity of the Rankin-Selberg quadratic combination
`Re a_{α × α̃}(k) + Re a_{β × β̃}(k) - 2 Re a_{α × β̃}(k)`. -/
theorem dspRankinTrace_diff_nonneg {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) (k : ℕ) :
    0 ≤ (dspRankinTrace α α k).re + (dspRankinTrace β β k).re -
      2 * (dspRankinTrace α β k).re := by
  rw [← norm_sub_dspSatakeTrace_sq]
  positivity
/-- Arithmetic-geometric dominance of real Rankin-Selberg convolution traces:
`2 * Re a_{α × β̃}(k) ≤ Re a_{α × α̃}(k) + Re a_{β × β̃}(k)`. -/
theorem two_mul_re_dspRankinTrace_le {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) (k : ℕ) :
    2 * (dspRankinTrace α β k).re ≤
      (dspRankinTrace α α k).re + (dspRankinTrace β β k).re := by
  linarith [dspRankinTrace_diff_nonneg α β k]
/-- Two-sided absolute real-part dominance:
`2 * |Re a_{α × β̃}(k)| ≤ Re a_{α × α̃}(k) + Re a_{β × β̃}(k)`. -/
theorem two_mul_abs_re_dspRankinTrace_le {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) (k : ℕ) :
    2 * |(dspRankinTrace α β k).re| ≤
      (dspRankinTrace α α k).re + (dspRankinTrace β β k).re := by
  have hsum_sq : 0 ≤ ‖dspSatakeTrace α k + dspSatakeTrace β k‖ ^ 2 := by positivity
  have hplus := norm_add_dspSatakeTrace_sq α β k
  have hle1 := two_mul_re_dspRankinTrace_le α β k
  rcases le_total 0 (dspRankinTrace α β k).re with hnn | hnp
  · rw [abs_of_nonneg hnn]
    exact hle1
  · rw [abs_of_nonpos hnp]
    linarith
/-- Ramakrishnan's Lemma 2 inequality:
`‖a_α(k) - a_β(k)‖^2 ≤ 2 * (Re a_{α × α̃}(k) + Re a_{β × β̃}(k) - 2 Re a_{α × β̃}(k))`. -/
theorem ramakrishnan_lemma_two_bound {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) (k : ℕ) :
    ‖dspSatakeTrace α k - dspSatakeTrace β k‖ ^ 2 ≤
      2 * ((dspRankinTrace α α k).re + (dspRankinTrace β β k).re -
        2 * (dspRankinTrace α β k).re) := by
  linarith [norm_sub_dspSatakeTrace_sq α β k, dspRankinTrace_diff_nonneg α β k]
/-- Parallelogram upper bound on Satake trace differences:
`‖a_α(k) - a_β(k)‖^2 ≤ 2 * (Re a_{α × α̃}(k) + Re a_{β × β̃}(k))`. -/
theorem norm_sub_dspSatakeTrace_sq_le_two_mul_sum {n m : ℕ}
    (α : Fin n → ℂ) (β : Fin m → ℂ) (k : ℕ) :
    ‖dspSatakeTrace α k - dspSatakeTrace β k‖ ^ 2 ≤
      2 * ((dspRankinTrace α α k).re + (dspRankinTrace β β k).re) := by
  have hsum_sq : 0 ≤ ‖dspSatakeTrace α k + dspSatakeTrace β k‖ ^ 2 := by positivity
  linarith [norm_sub_dspSatakeTrace_sq α β k, norm_add_dspSatakeTrace_sq α β k]
/-- Multiplicative norm-square identity for Rankin-Selberg convolution traces:
`‖a_{α × β̃}(k)‖^2 = Re a_{α × α̃}(k) * Re a_{β × β̃}(k)`. -/
theorem norm_dspRankinTrace_sq_eq {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) (k : ℕ) :
    ‖dspRankinTrace α β k‖ ^ 2 =
      (dspRankinTrace α α k).re * (dspRankinTrace β β k).re := by
  rw [dspRankinTrace_self_re, dspRankinTrace_self_re]
  rw [dspRankinTrace_eq_mul_conj, norm_mul, norm_star, mul_pow]
/-- Exact Lagrange remainder identity for the real part of the Rankin-Selberg trace:
`Re a_{α × α̃}(k) * Re a_{β × β̃}(k) - (Re a_{α × β̃}(k))^2 = (Im a_{α × β̃}(k))^2`. -/
theorem dspRankinTrace_lagrange_identity {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) (k : ℕ) :
    (dspRankinTrace α α k).re * (dspRankinTrace β β k).re -
        ((dspRankinTrace α β k).re) ^ 2 = ((dspRankinTrace α β k).im) ^ 2 := by
  rw [← norm_dspRankinTrace_sq_eq, Complex.sq_norm, Complex.normSq_apply]
  ring
/-- Polynomial Cauchy-Schwarz inequality for Rankin-Selberg Satake traces:
`(Re a_{α × β̃}(k))^2 ≤ Re a_{α × α̃}(k) * Re a_{β × β̃}(k)`. -/
theorem re_dspRankinTrace_sq_le {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) (k : ℕ) :
    ((dspRankinTrace α β k).re) ^ 2 ≤
      (dspRankinTrace α α k).re * (dspRankinTrace β β k).re := by
  linarith [dspRankinTrace_lagrange_identity α β k, sq_nonneg (dspRankinTrace α β k).im]
/-- Square-root Cauchy-Schwarz chain for Rankin-Selberg Satake traces:
`|Re a_{α × β̃}(k)| ≤ ‖a_{α × β̃}(k)‖` and
`‖a_{α × β̃}(k)‖ ≤ √(Re a_{α × α̃}(k) * Re a_{β × β̃}(k))`. -/
theorem abs_re_dspRankinTrace_le_sqrt {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) (k : ℕ) :
    |(dspRankinTrace α β k).re| ≤ ‖dspRankinTrace α β k‖ ∧
      ‖dspRankinTrace α β k‖ ≤
        Real.sqrt ((dspRankinTrace α α k).re * (dspRankinTrace β β k).re) := by
  refine ⟨Complex.abs_re_le_norm (dspRankinTrace α β k), ?_⟩
  rw [← norm_dspRankinTrace_sq_eq, Real.sqrt_sq (norm_nonneg _)]
/-- Hermitian `r`-tuple Gram form `∑ u, ∑ w, c_u * conj(c_w) * a_{fam_u × fam_w̃}(k)` appearing
in Jacquet-Shalika's zero-free and multiplicity-one positivity method. -/
def dspGramCombination {r n : ℕ} (c : Fin r → ℂ) (fam : Fin r → Fin n → ℂ) (k : ℕ) : ℂ :=
  ∑ u : Fin r, ∑ w : Fin r, c u * star (c w) * dspRankinTrace (fam u) (fam w) k
/-- Concrete rank-two `2`-tuple evaluation producing `dspGramCombination` on the right-hand
side. -/
theorem producer_dspGramCombination :
    (16 : ℂ) =
      dspGramCombination ![(1 : ℂ), -1] ![ ![(1 : ℂ), -1], ![Complex.I, -Complex.I] ] 2 := by
  simp [dspGramCombination, dspRankinTrace, Fin.sum_univ_two]
  ring_nf
private theorem mul_star_self_eq_ofReal_norm_sq (z : ℂ) :
    z * star z = (((‖z‖ ^ 2 : ℝ)) : ℂ) := by
  apply Complex.ext
  · rw [Complex.ofReal_re, Complex.sq_norm, Complex.normSq_apply]
    simp [Complex.mul_re]
  · rw [Complex.ofReal_im]
    simp [Complex.mul_im]
    ring
/-- Exact Hermitian Gram square identity: `dspGramCombination c fam k` equals the coerced squared
complex norm `‖∑ u, c u * dspSatakeTrace (fam u) k‖ ^ 2`. -/
theorem dspGramCombination_eq_norm_sq {r n : ℕ}
    (c : Fin r → ℂ) (fam : Fin r → Fin n → ℂ) (k : ℕ) :
    dspGramCombination c fam k =
      (((‖∑ u : Fin r, c u * dspSatakeTrace (fam u) k‖ ^ 2 : ℝ)) : ℂ) := by
  let S : ℂ := ∑ u : Fin r, c u * dspSatakeTrace (fam u) k
  have hprod : dspGramCombination c fam k = S * star S := by
    rw [dspGramCombination]
    change (∑ u : Fin r, ∑ w : Fin r, c u * star (c w) * dspRankinTrace (fam u) (fam w) k) =
      (∑ u : Fin r, c u * dspSatakeTrace (fam u) k) *
        star (∑ u : Fin r, c u * dspSatakeTrace (fam u) k)
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun u _ ↦ ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun w _ ↦ ?_)
    rw [dspRankinTrace_eq_mul_conj, star_mul]
    ring
  rw [hprod]
  exact mul_star_self_eq_ofReal_norm_sq S
/-- The `r`-tuple Hermitian Gram combination has vanishing imaginary part and nonnegative real
part equal to `‖∑ u, c u * dspSatakeTrace (fam u) k‖ ^ 2`. -/
theorem dspGramCombination_re_nonneg {r n : ℕ}
    (c : Fin r → ℂ) (fam : Fin r → Fin n → ℂ) (k : ℕ) :
    (dspGramCombination c fam k).im = 0 ∧
      (dspGramCombination c fam k).re =
        ‖∑ u : Fin r, c u * dspSatakeTrace (fam u) k‖ ^ 2 ∧
      0 ≤ (dspGramCombination c fam k).re := by
  rw [dspGramCombination_eq_norm_sq]
  refine ⟨Complex.ofReal_im _, Complex.ofReal_re _, ?_⟩
  rw [Complex.ofReal_re]
  exact sq_nonneg _
/-- General unitary difference-square upper bound across arbitrary ranks `n` and `m`:
`‖a_α(k) - a_β(k)‖^2 ≤ (n + m)^2`. -/
theorem norm_sub_dspSatakeTrace_sq_le_add_ranks_sq {n m : ℕ}
    {α : Fin n → ℂ} {β : Fin m → ℂ}
    (hα : dspIsUnitaryTuple α) (hβ : dspIsUnitaryTuple β) (k : ℕ) :
    ‖dspSatakeTrace α k - dspSatakeTrace β k‖ ^ 2 ≤ ((n : ℝ) + (m : ℝ)) ^ 2 := by
  have htri := norm_sub_le (dspSatakeTrace α k) (dspSatakeTrace β k)
  have h1 := norm_dspSatakeTrace_le_rank_of_unitary hα k
  have h2 := norm_dspSatakeTrace_le_rank_of_unitary hβ k
  exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
/-- Equal-rank antipodal unitary upper bound: for unitary `α, β : Fin n → ℂ`,
`‖a_α(k) - a_β(k)‖^2 ≤ 4 * n^2`. -/
theorem norm_sub_dspSatakeTrace_sq_le_four_mul_sq {n : ℕ}
    {α β : Fin n → ℂ}
    (hα : dspIsUnitaryTuple α) (hβ : dspIsUnitaryTuple β) (k : ℕ) :
    ‖dspSatakeTrace α k - dspSatakeTrace β k‖ ^ 2 ≤ 4 * (n : ℝ) ^ 2 := by
  have h := norm_sub_dspSatakeTrace_sq_le_add_ranks_sq hα hβ k
  linarith [show ((n : ℝ) + (n : ℝ)) ^ 2 = 4 * (n : ℝ) ^ 2 by ring]

/-! ### 3. Convergent Logarithmic Rankin-Selberg Dirichlet and Local Euler Series -/
/-- Guarded reciprocal `1 / (m + 1)` constructed via group inversion in `ℝˣ` on `Units.mk0` of
the nonzero positive integer `m + 1`. -/
def dspSuccRecip (m : ℕ) : ℝ :=
  (((Units.mk0 ((m + 1 : ℕ) : ℝ) (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)))⁻¹ : ℝˣ) : ℝ)
/-- Concrete evaluation producing `dspSuccRecip` on the right-hand side. -/
theorem producer_dspSuccRecip : (1 / 2 : ℝ) = dspSuccRecip 1 := by
  simp [dspSuccRecip, Units.val_inv_eq_inv_val]
/-- Strict positivity and unit upper bound `0 < dspSuccRecip m ∧ dspSuccRecip m ≤ 1`. -/
theorem dspSuccRecip_pos_and_le_one (m : ℕ) : 0 < dspSuccRecip m ∧ dspSuccRecip m ≤ 1 := by
  have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
  rw [dspSuccRecip, Units.val_inv_eq_inv_val, Units.val_mk0]
  exact ⟨inv_pos.mpr (by linarith), inv_le_one_of_one_le₀ hm1⟩
/-- Local prime-power logarithmic Euler summand `(1 / (idx + 1)) * q^(-(idx + 1) * σ) *
Re a_{α × β̃}(idx + 1)` at prime-power exponent `k = idx + 1`. -/
def dspLocalEulerTerm {n m : ℕ} (q : ℕ) (σ : ℝ)
    (α : Fin n → ℂ) (β : Fin m → ℂ) (idx : ℕ) : ℝ :=
  dspSuccRecip idx * ((q : ℝ) ^ (-(((idx + 1 : ℕ) : ℝ) * σ))) *
    (dspRankinTrace α β (idx + 1)).re
/-- Concrete evaluation producing `dspLocalEulerTerm` on the right-hand side. -/
theorem producer_dspLocalEulerTerm :
    (1 : ℝ) = dspLocalEulerTerm 2 2 ![(1 : ℂ), 1] ![(1 : ℂ), 1] 0 := by
  rw [dspLocalEulerTerm]
  have hpow : ((2 : ℕ) : ℝ) ^ (-(((0 + 1 : ℕ) : ℝ) * (2 : ℝ))) = (1 / 4 : ℝ) := by
    have heq : -(((0 + 1 : ℕ) : ℝ) * (2 : ℝ)) = (-2 : ℤ) := by norm_num
    rw [heq, Real.rpow_intCast]
    norm_num
  rw [hpow, dspSuccRecip, Units.val_inv_eq_inv_val, Units.val_mk0]
  norm_num [dspRankinTrace, Fin.sum_univ_two]
/-- Local prime-power logarithmic Euler series `∑' idx, dspLocalEulerTerm q σ α β idx`. -/
def dspLocalEulerSeries {n m : ℕ} (q : ℕ) (σ : ℝ) (α : Fin n → ℂ) (β : Fin m → ℂ) : ℝ :=
  ∑' idx : ℕ, dspLocalEulerTerm q σ α β idx
private theorem rpow_neg_succ_mul_eq_pow {q : ℕ} (hq : 2 ≤ q) (σ : ℝ) (idx : ℕ) :
    (q : ℝ) ^ (-(((idx + 1 : ℕ) : ℝ) * σ)) = ((q : ℝ) ^ (-σ)) ^ (idx + 1) := by
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := by linarith
  have hexp : -(((idx + 1 : ℕ) : ℝ) * σ) = (-σ) * ((idx + 1 : ℕ) : ℝ) := by ring
  rw [hexp, Real.rpow_mul hq0 (-σ) ((idx + 1 : ℕ) : ℝ), Real.rpow_natCast]
/-- Summability of the local prime-power logarithmic Euler series whenever `2 ≤ q`, `0 ≤ B₁`,
`0 ≤ B₂`, `dspIsTemperedTuple α B₁`, `dspIsTemperedTuple β B₂`, and `B₁ * B₂ < q ^ σ`. -/
theorem summable_dspLocalEulerTerm_of_tempered {n m : ℕ} {q : ℕ} {σ B₁ B₂ : ℝ}
    {α : Fin n → ℂ} {β : Fin m → ℂ}
    (hq : 2 ≤ q) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hα : dspIsTemperedTuple α B₁) (hβ : dspIsTemperedTuple β B₂)
    (hsub : B₁ * B₂ < (q : ℝ) ^ σ) :
    Summable (dspLocalEulerTerm q σ α β) := by
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hqσ_pos : 0 < (q : ℝ) ^ σ := Real.rpow_pos_of_pos hq_pos σ
  let r : ℝ := (B₁ * B₂) * (q : ℝ) ^ (-σ)
  have hr_nn : 0 ≤ r := mul_nonneg (mul_nonneg hB₁ hB₂) (Real.rpow_nonneg hq_pos.le (-σ))
  have hr_lt : r < 1 := by
    dsimp [r]
    rw [Real.rpow_neg hq_pos.le σ]
    exact (mul_inv_lt_iff₀ hqσ_pos).mpr (by linarith)
  have hgeom : Summable (fun idx : ℕ ↦ ((n : ℝ) * (m : ℝ)) * r ^ (idx + 1)) := by
    have hg1 := (summable_geometric_of_lt_one hr_nn hr_lt).mul_left r
    exact (hg1.congr (fun idx ↦ (pow_succ' r idx).symm)).mul_left ((n : ℝ) * (m : ℝ))
  refine Summable.of_norm_bounded hgeom (fun idx ↦ ?_)
  rw [Real.norm_eq_abs, dspLocalEulerTerm, rpow_neg_succ_mul_eq_pow hq σ idx]
  have hrec := dspSuccRecip_pos_and_le_one idx
  have hpow_nn : 0 ≤ ((q : ℝ) ^ (-σ)) ^ (idx + 1) :=
    pow_nonneg (Real.rpow_nonneg hq_pos.le (-σ)) (idx + 1)
  have htr : |(dspRankinTrace α β (idx + 1)).re| ≤
      (n : ℝ) * (m : ℝ) * B₁ ^ (idx + 1) * B₂ ^ (idx + 1) :=
    (Complex.abs_re_le_norm _).trans (norm_dspRankinTrace_le_of_tempered hB₁ hB₂ hα hβ (idx + 1))
  rw [abs_mul, abs_mul, abs_of_pos hrec.1, abs_of_nonneg hpow_nn]
  have hprod_le := mul_le_mul (mul_le_mul_of_nonneg_right hrec.2 hpow_nn) htr
    (abs_nonneg _) (by positivity)
  have hrewrite :
      1 * ((q : ℝ) ^ (-σ)) ^ (idx + 1) *
          ((n : ℝ) * (m : ℝ) * B₁ ^ (idx + 1) * B₂ ^ (idx + 1)) =
        ((n : ℝ) * (m : ℝ)) * r ^ (idx + 1) := by
    dsimp [r]
    rw [mul_pow, mul_pow]
    ring
  linarith
/-- Unitary summability of `dspLocalEulerTerm` for `2 ≤ q` and `1 ≤ σ`. -/
theorem summable_dspLocalEulerTerm_of_unitary {n m : ℕ} {q : ℕ} {σ : ℝ}
    {α : Fin n → ℂ} {β : Fin m → ℂ}
    (hq : 2 ≤ q) (hσ : 1 ≤ σ) (hα : dspIsUnitaryTuple α) (hβ : dspIsUnitaryTuple β) :
    Summable (dspLocalEulerTerm q σ α β) := by
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hsub : (1 : ℝ) * 1 < (q : ℝ) ^ σ := by
    rw [mul_one]
    exact Real.one_lt_rpow (by linarith) (by linarith)
  exact summable_dspLocalEulerTerm_of_tempered hq zero_le_one zero_le_one
    (dspIsUnitaryTuple_imp_tempered hα) (dspIsUnitaryTuple_imp_tempered hβ) hsub
/-- Nonnegativity and first-term lower bound for the self-contragredient local prime-power
logarithmic Euler series when `2 ≤ q`, `0 ≤ B`, `dspIsTemperedTuple α B`, and `B ^ 2 < q ^ σ`. -/
theorem dspLocalEulerSeries_self_nonneg_and_ge_first {n : ℕ} {q : ℕ} {σ B : ℝ}
    {α : Fin n → ℂ} (hq : 2 ≤ q) (hB : 0 ≤ B) (hα : dspIsTemperedTuple α B)
    (hsub : B * B < (q : ℝ) ^ σ) :
    0 ≤ dspLocalEulerSeries q σ α α ∧
      dspLocalEulerTerm q σ α α 0 ≤ dspLocalEulerSeries q σ α α := by
  have hsum := summable_dspLocalEulerTerm_of_tempered hq hB hB hα hα hsub
  have hterm_nn : ∀ idx : ℕ, 0 ≤ dspLocalEulerTerm q σ α α idx := by
    intro idx
    dsimp [dspLocalEulerTerm]
    have hrec := (dspSuccRecip_pos_and_le_one idx).1
    have hrpow : 0 ≤ (q : ℝ) ^ (-(((idx + 1 : ℕ) : ℝ) * σ)) := Real.rpow_nonneg (by positivity) _
    have htr := dspRankinTrace_self_re_nonneg α (idx + 1)
    positivity
  exact ⟨tsum_nonneg hterm_nn, hsum.le_tsum 0 (fun idx _ ↦ hterm_nn idx)⟩
/-- Unitary nonnegativity of the prime-power logarithmic Euler series on `q ≥ 2`, `σ ≥ 1`. -/
theorem dspLocalEulerSeries_self_nonneg_of_unitary {n : ℕ} {q : ℕ} {σ : ℝ}
    {α : Fin n → ℂ} (hq : 2 ≤ q) (hσ : 1 ≤ σ) (hα : dspIsUnitaryTuple α) :
    0 ≤ dspLocalEulerSeries q σ α α := by
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hsub : (1 : ℝ) * 1 < (q : ℝ) ^ σ := by
    rw [mul_one]
    exact Real.one_lt_rpow (by linarith) (by linarith)
  exact (dspLocalEulerSeries_self_nonneg_and_ge_first hq zero_le_one
    (dspIsUnitaryTuple_imp_tempered hα) hsub).1
/-- Concrete ground positivity theorem producing `dspLocalEulerSeries` without hypotheses. -/
theorem pos_dspLocalEulerSeries_two_split :
    0 < dspLocalEulerSeries 2 2 ![(1 : ℂ), 1] ![(1 : ℂ), 1] := by
  have hu : dspIsUnitaryTuple ![(1 : ℂ), 1] := fin2_forall (by norm_num) (by norm_num)
  have hsub : (1 : ℝ) * 1 < ((2 : ℕ) : ℝ) ^ (2 : ℝ) := by norm_num
  have hge := (dspLocalEulerSeries_self_nonneg_and_ge_first (q := 2) (σ := 2)
    (le_refl 2) zero_le_one (dspIsUnitaryTuple_imp_tempered hu) hsub).2
  linarith [producer_dspLocalEulerTerm]
/-- Local prime-power Euler dominance `2 * E_v(α × β̃) ≤ E_v(α × α̃) + E_v(β × β̃)` for unitary
Satake tuples on `q ≥ 2`, `σ ≥ 1`. -/
theorem two_mul_dspLocalEulerSeries_le_of_unitary {n m : ℕ} {q : ℕ} {σ : ℝ}
    {α : Fin n → ℂ} {β : Fin m → ℂ}
    (hq : 2 ≤ q) (hσ : 1 ≤ σ) (hα : dspIsUnitaryTuple α) (hβ : dspIsUnitaryTuple β) :
    2 * dspLocalEulerSeries q σ α β ≤
      dspLocalEulerSeries q σ α α + dspLocalEulerSeries q σ β β := by
  have hsumα := summable_dspLocalEulerTerm_of_unitary hq hσ hα hα
  have hsumβ := summable_dspLocalEulerTerm_of_unitary hq hσ hβ hβ
  have hsumαβ := summable_dspLocalEulerTerm_of_unitary hq hσ hα hβ
  have hdiff_nn :
      0 ≤ ∑' idx : ℕ,
        (dspLocalEulerTerm q σ α α idx + dspLocalEulerTerm q σ β β idx -
          2 * dspLocalEulerTerm q σ α β idx) := by
    refine tsum_nonneg (fun idx ↦ ?_)
    dsimp [dspLocalEulerTerm]
    have hrec := (dspSuccRecip_pos_and_le_one idx).1
    have hrpow : 0 ≤ (q : ℝ) ^ (-(((idx + 1 : ℕ) : ℝ) * σ)) := Real.rpow_nonneg (by positivity) _
    have htr := dspRankinTrace_diff_nonneg α β (idx + 1)
    have hfactor :
        dspSuccRecip idx * (q : ℝ) ^ (-(((idx + 1 : ℕ) : ℝ) * σ)) *
            (dspRankinTrace α α (idx + 1)).re +
          dspSuccRecip idx * (q : ℝ) ^ (-(((idx + 1 : ℕ) : ℝ) * σ)) *
            (dspRankinTrace β β (idx + 1)).re -
          2 * (dspSuccRecip idx * (q : ℝ) ^ (-(((idx + 1 : ℕ) : ℝ) * σ)) *
            (dspRankinTrace α β (idx + 1)).re) =
        (dspSuccRecip idx * (q : ℝ) ^ (-(((idx + 1 : ℕ) : ℝ) * σ))) *
          ((dspRankinTrace α α (idx + 1)).re + (dspRankinTrace β β (idx + 1)).re -
            2 * (dspRankinTrace α β (idx + 1)).re) := by ring
    rw [hfactor]
    exact mul_nonneg (mul_nonneg hrec.le hrpow) htr
  have hlin :
      (∑' idx : ℕ,
        (dspLocalEulerTerm q σ α α idx + dspLocalEulerTerm q σ β β idx -
          2 * dspLocalEulerTerm q σ α β idx)) =
      dspLocalEulerSeries q σ α α + dspLocalEulerSeries q σ β β -
        2 * dspLocalEulerSeries q σ α β := by
    rw [(hsumα.add hsumβ).tsum_sub (hsumαβ.mul_left 2), hsumα.tsum_add hsumβ, tsum_mul_left]
    rfl
  linarith
/-- Pure-data Dirichlet place tower storing positive place weights `placeWeight`, local residue
cardinalities `localBase`, and real evaluation abscissa `abscissa`. -/
structure DspDirichletPlaceTower where
  /-- Nonnegative Dirichlet weight `w_v` assigned to place index `v`. -/
  placeWeight : ℕ → ℝ
  /-- Local residue-field cardinality `q_v` at place index `v`. -/
  localBase : ℕ → ℕ
  /-- Real evaluation abscissa `σ` in the half-plane of absolute convergence. -/
  abscissa : ℝ
/-- Pure-data global logarithmic Rankin-Selberg Dirichlet series pairing two families of
unramified Satake packets along a `DspDirichletPlaceTower` at prime-power order `exponent`. -/
structure DspLogRankinSeries (n m : ℕ) where
  /-- Underlying Dirichlet place-weight tower. -/
  tower : DspDirichletPlaceTower
  /-- Left family of rank-`n` unramified Satake packets indexed by places `v : ℕ`. -/
  leftFamily : ℕ → DspSatakePacket n
  /-- Right family of rank-`m` unramified Satake packets indexed by places `v : ℕ`. -/
  rightFamily : ℕ → DspSatakePacket m
  /-- Prime-power trace exponent `k`. -/
  exponent : ℕ
/-- Left self-Rankin-Selberg series `Π × Π̃` extracted from a `DspLogRankinSeries`. -/
def dspLeftSelfSeries {n m : ℕ} (S : DspLogRankinSeries n m) : DspLogRankinSeries n n where
  tower := S.tower
  leftFamily := S.leftFamily
  rightFamily := S.leftFamily
  exponent := S.exponent
/-- Right self-Rankin-Selberg series `Π' × Π'̃` extracted from a `DspLogRankinSeries`. -/
def dspRightSelfSeries {n m : ℕ} (S : DspLogRankinSeries n m) : DspLogRankinSeries m m where
  tower := S.tower
  leftFamily := S.rightFamily
  rightFamily := S.rightFamily
  exponent := S.exponent
/-- Place-wise complex Rankin-Selberg Dirichlet summand `w_v * a_{Π_v × Π'_ṽ}(k)`. -/
def dspSeriesComplexTerm {n m : ℕ} (S : DspLogRankinSeries n m) (v : ℕ) : ℂ :=
  (S.tower.placeWeight v : ℂ) *
    dspRankinTrace (S.leftFamily v).eigenvalues (S.rightFamily v).eigenvalues S.exponent
/-- Place-wise real Rankin-Selberg Dirichlet summand `w_v * Re a_{Π_v × Π'_ṽ}(k)`. -/
def dspSeriesRealTerm {n m : ℕ} (S : DspLogRankinSeries n m) (v : ℕ) : ℝ :=
  S.tower.placeWeight v *
    (dspRankinTrace (S.leftFamily v).eigenvalues (S.rightFamily v).eigenvalues S.exponent).re
/-- Place-wise weighted Satake trace difference-square summand
`w_v * ‖a_{Π_v}(k) - a_{Π'_v}(k)‖^2`. -/
def dspSeriesDiffSqTerm {n m : ℕ} (S : DspLogRankinSeries n m) (v : ℕ) : ℝ :=
  S.tower.placeWeight v *
    ‖dspSatakeTrace (S.leftFamily v).eigenvalues S.exponent -
      dspSatakeTrace (S.rightFamily v).eigenvalues S.exponent‖ ^ 2
/-- Global complex logarithmic Rankin-Selberg Dirichlet value `∑' v, dspSeriesComplexTerm S v`. -/
def dspLogRankinValue {n m : ℕ} (S : DspLogRankinSeries n m) : ℂ :=
  ∑' v : ℕ, dspSeriesComplexTerm S v
/-- Global real-part logarithmic Rankin-Selberg Dirichlet value `∑' v, dspSeriesRealTerm S v`. -/
def dspLogRankinRealValue {n m : ℕ} (S : DspLogRankinSeries n m) : ℝ :=
  ∑' v : ℕ, dspSeriesRealTerm S v
/-- Compatibility of `dspSeriesRealTerm` with the real part of `dspSeriesComplexTerm`. -/
@[scoped simp] theorem re_dspSeriesComplexTerm {n m : ℕ} (S : DspLogRankinSeries n m) (v : ℕ) :
    (dspSeriesComplexTerm S v).re = dspSeriesRealTerm S v := by
  simp [dspSeriesComplexTerm, dspSeriesRealTerm, Complex.mul_re]
/-- Pointwise decomposition of `dspSeriesDiffSqTerm` into left self, right self, and cross
real Rankin-Selberg summands. -/
theorem dspSeriesDiffSqTerm_eq {n m : ℕ} (S : DspLogRankinSeries n m) (v : ℕ) :
    dspSeriesDiffSqTerm S v =
      dspSeriesRealTerm (dspLeftSelfSeries S) v +
        dspSeriesRealTerm (dspRightSelfSeries S) v - 2 * dspSeriesRealTerm S v := by
  dsimp [dspSeriesDiffSqTerm, dspSeriesRealTerm, dspLeftSelfSeries, dspRightSelfSeries]
  rw [norm_sub_dspSatakeTrace_sq]
  ring
/-- Local prime-power Euler positivity along every place `v` of a `DspLogRankinSeries` whose
tower satisfies `2 ≤ localBase v` and `1 ≤ abscissa`. -/
theorem dspTower_localEulerSeries_nonneg {n m : ℕ} (S : DspLogRankinSeries n m)
    (hbase : ∀ v : ℕ, 2 ≤ S.tower.localBase v) (habs : 1 ≤ S.tower.abscissa)
    (hL : ∀ v : ℕ, dspIsUnitaryTuple (S.leftFamily v).eigenvalues) (v : ℕ) :
    0 ≤ dspLocalEulerSeries (S.tower.localBase v) S.tower.abscissa
      (S.leftFamily v).eigenvalues (S.leftFamily v).eigenvalues :=
  dspLocalEulerSeries_self_nonneg_of_unitary (hbase v) habs (hL v)
/-- Summability closure of `dspSeriesComplexTerm S` for summable nonnegative place weights and
uniformly tempered left and right Satake packet families. -/
theorem summable_dspSeriesComplexTerm {n m : ℕ} (S : DspLogRankinSeries n m)
    {B₁ B₂ : ℝ} (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hw_nn : ∀ v : ℕ, 0 ≤ S.tower.placeWeight v) (hw_sum : Summable S.tower.placeWeight)
    (hL : ∀ v : ℕ, dspIsTemperedTuple (S.leftFamily v).eigenvalues B₁)
    (hR : ∀ v : ℕ, dspIsTemperedTuple (S.rightFamily v).eigenvalues B₂) :
    Summable (dspSeriesComplexTerm S) := by
  let C : ℝ := (n : ℝ) * (m : ℝ) * B₁ ^ S.exponent * B₂ ^ S.exponent
  refine Summable.of_norm_bounded (hw_sum.mul_left C) (fun v ↦ ?_)
  rw [dspSeriesComplexTerm, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_nn v)]
  have htr := norm_dspRankinTrace_le_of_tempered hB₁ hB₂ (hL v) (hR v) S.exponent
  have hmul := mul_le_mul_of_nonneg_left htr (hw_nn v)
  linarith
/-- Summability closure of `dspSeriesRealTerm S` for summable nonnegative place weights and
uniformly tempered Satake packet families. -/
theorem summable_dspSeriesRealTerm {n m : ℕ} (S : DspLogRankinSeries n m)
    {B₁ B₂ : ℝ} (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hw_nn : ∀ v : ℕ, 0 ≤ S.tower.placeWeight v) (hw_sum : Summable S.tower.placeWeight)
    (hL : ∀ v : ℕ, dspIsTemperedTuple (S.leftFamily v).eigenvalues B₁)
    (hR : ∀ v : ℕ, dspIsTemperedTuple (S.rightFamily v).eigenvalues B₂) :
    Summable (dspSeriesRealTerm S) := by
  have hc := summable_dspSeriesComplexTerm S hB₁ hB₂ hw_nn hw_sum hL hR
  exact (Complex.reCLM.summable hc).congr (fun v ↦ re_dspSeriesComplexTerm S v)
/-- Summability closure of `dspSeriesDiffSqTerm S` for summable nonnegative place weights and
uniformly tempered Satake packet families. -/
theorem summable_dspSeriesDiffSqTerm {n m : ℕ} (S : DspLogRankinSeries n m)
    {B₁ B₂ : ℝ} (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hw_nn : ∀ v : ℕ, 0 ≤ S.tower.placeWeight v) (hw_sum : Summable S.tower.placeWeight)
    (hL : ∀ v : ℕ, dspIsTemperedTuple (S.leftFamily v).eigenvalues B₁)
    (hR : ∀ v : ℕ, dspIsTemperedTuple (S.rightFamily v).eigenvalues B₂) :
    Summable (dspSeriesDiffSqTerm S) := by
  have hLL := summable_dspSeriesRealTerm (dspLeftSelfSeries S) hB₁ hB₁ hw_nn hw_sum hL hL
  have hRR := summable_dspSeriesRealTerm (dspRightSelfSeries S) hB₂ hB₂ hw_nn hw_sum hR hR
  have hLR := summable_dspSeriesRealTerm S hB₁ hB₂ hw_nn hw_sum hL hR
  exact ((hLL.add hRR).sub (hLR.mul_left 2)).congr (fun v ↦ (dspSeriesDiffSqTerm_eq S v).symm)
/-- Agreement of `(dspLogRankinValue S).re` with `dspLogRankinRealValue S` under genuine
summability of the underlying Dirichlet series. -/
theorem re_dspLogRankinValue_eq {n m : ℕ} (S : DspLogRankinSeries n m)
    {B₁ B₂ : ℝ} (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hw_nn : ∀ v : ℕ, 0 ≤ S.tower.placeWeight v) (hw_sum : Summable S.tower.placeWeight)
    (hL : ∀ v : ℕ, dspIsTemperedTuple (S.leftFamily v).eigenvalues B₁)
    (hR : ∀ v : ℕ, dspIsTemperedTuple (S.rightFamily v).eigenvalues B₂) :
    (dspLogRankinValue S).re = dspLogRankinRealValue S := by
  have hc := summable_dspSeriesComplexTerm S hB₁ hB₂ hw_nn hw_sum hL hR
  rw [dspLogRankinValue, Complex.re_tsum hc, dspLogRankinRealValue]
  exact tsum_congr (fun v ↦ re_dspSeriesComplexTerm S v)
/-- Global Rankin-Selberg Dirichlet-square positivity and exact `tsum` linearity:
`∑' v, w_v ‖a_Π(v) - a_{Π'}(v)‖^2 = L^{log}(Π × Π̃) + L^{log}(Π' × Π'̃) - 2 Re L^{log}(Π × Π'̃)`
and this infinite sum is nonnegative. -/
theorem tsum_dspSeriesDiffSqTerm_eq_and_nonneg {n m : ℕ} (S : DspLogRankinSeries n m)
    {B₁ B₂ : ℝ} (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hw_nn : ∀ v : ℕ, 0 ≤ S.tower.placeWeight v) (hw_sum : Summable S.tower.placeWeight)
    (hL : ∀ v : ℕ, dspIsTemperedTuple (S.leftFamily v).eigenvalues B₁)
    (hR : ∀ v : ℕ, dspIsTemperedTuple (S.rightFamily v).eigenvalues B₂) :
    (∑' v : ℕ, dspSeriesDiffSqTerm S v) =
        dspLogRankinRealValue (dspLeftSelfSeries S) +
          dspLogRankinRealValue (dspRightSelfSeries S) - 2 * (dspLogRankinValue S).re ∧
      0 ≤ ∑' v : ℕ, dspSeriesDiffSqTerm S v := by
  have hdiff := summable_dspSeriesDiffSqTerm S hB₁ hB₂ hw_nn hw_sum hL hR
  have hLL := summable_dspSeriesRealTerm (dspLeftSelfSeries S) hB₁ hB₁ hw_nn hw_sum hL hL
  have hRR := summable_dspSeriesRealTerm (dspRightSelfSeries S) hB₂ hB₂ hw_nn hw_sum hR hR
  have hLR := summable_dspSeriesRealTerm S hB₁ hB₂ hw_nn hw_sum hL hR
  have hre := re_dspLogRankinValue_eq S hB₁ hB₂ hw_nn hw_sum hL hR
  constructor
  · have hcongr :
        (∑' v : ℕ, dspSeriesDiffSqTerm S v) =
          ∑' v : ℕ, (dspSeriesRealTerm (dspLeftSelfSeries S) v +
            dspSeriesRealTerm (dspRightSelfSeries S) v - 2 * dspSeriesRealTerm S v) :=
      tsum_congr (fun v ↦ dspSeriesDiffSqTerm_eq S v)
    rw [hcongr, (hLL.add hRR).tsum_sub (hLR.mul_left 2), hLL.tsum_add hRR, tsum_mul_left, hre]
    rfl
  · have hhs := hdiff.hasSum
    exact hhs.tsum_eq ▸ tsum_nonneg (fun v ↦ mul_nonneg (hw_nn v) (sq_nonneg _))
/-- Jacquet-Shalika real-axis pole-dominance inequality on `σ > 1`:
`2 * Re L^{log}(Π × Π'̃) ≤ L^{log}(Π × Π̃) + L^{log}(Π' × Π'̃)`. -/
theorem jacquet_shalika_log_rankin_dominance {n m : ℕ} (S : DspLogRankinSeries n m)
    {B₁ B₂ : ℝ} (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hw_nn : ∀ v : ℕ, 0 ≤ S.tower.placeWeight v) (hw_sum : Summable S.tower.placeWeight)
    (hL : ∀ v : ℕ, dspIsTemperedTuple (S.leftFamily v).eigenvalues B₁)
    (hR : ∀ v : ℕ, dspIsTemperedTuple (S.rightFamily v).eigenvalues B₂) :
    2 * (dspLogRankinValue S).re ≤
      dspLogRankinRealValue (dspLeftSelfSeries S) +
        dspLogRankinRealValue (dspRightSelfSeries S) := by
  have h := tsum_dspSeriesDiffSqTerm_eq_and_nonneg S hB₁ hB₂ hw_nn hw_sum hL hR
  linarith [h.1, h.2]
/-- Specialization of Jacquet-Shalika pole dominance to unitary Satake packet families. -/
theorem jacquet_shalika_log_rankin_dominance_unitary {n m : ℕ} (S : DspLogRankinSeries n m)
    (hw_nn : ∀ v : ℕ, 0 ≤ S.tower.placeWeight v) (hw_sum : Summable S.tower.placeWeight)
    (hL : ∀ v : ℕ, dspIsUnitaryTuple (S.leftFamily v).eigenvalues)
    (hR : ∀ v : ℕ, dspIsUnitaryTuple (S.rightFamily v).eigenvalues) :
    2 * (dspLogRankinValue S).re ≤
      dspLogRankinRealValue (dspLeftSelfSeries S) +
        dspLogRankinRealValue (dspRightSelfSeries S) :=
  jacquet_shalika_log_rankin_dominance S zero_le_one zero_le_one hw_nn hw_sum
    (fun v ↦ dspIsUnitaryTuple_imp_tempered (hL v))
    (fun v ↦ dspIsUnitaryTuple_imp_tempered (hR v))

/-! ### 4. Closed Non-Diagonal Ground Producers (`GL_2`, `GL_3`, Place Towers, & Series) -/
/-- Upper-triangular unipotent shear matrix `[[1, t], [0, 1]]` in `GL_2(ℂ)`. -/
def dspShearGL2 (t : ℂ) : Matrix.GeneralLinearGroup (Fin 2) ℂ where
  val := Matrix.of ![![(1 : ℂ), t], ![0, 1]]
  inv := Matrix.of ![![(1 : ℂ), -t], ![0, 1]]
  val_inv := by
    ext i j
    fin_cases i
    · fin_cases j
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · fin_cases j
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i
    · fin_cases j
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · fin_cases j
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
/-- Unit determinant producer theorem for `dspShearGL2`. -/
theorem producer_dspShearGL2 :
    (1 : ℂ) = Matrix.det (dspShearGL2 1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  norm_num [dspShearGL2, Matrix.det_fin_two]
/-- Full-entry hyperbolic `SL_2(ℤ)` matrix `[[2, 1], [1, 1]]` embedded in `GL_2(ℂ)`. -/
def dspHyperbolicGL2 : Matrix.GeneralLinearGroup (Fin 2) ℂ where
  val := Matrix.of ![![(2 : ℂ), 1], ![1, 1]]
  inv := Matrix.of ![![(1 : ℂ), -1], ![-1, 2]]
  val_inv := by
    ext i j
    fin_cases i
    · fin_cases j
      · norm_num [Matrix.mul_apply, Fin.sum_univ_two]
      · norm_num [Matrix.mul_apply, Fin.sum_univ_two]
    · fin_cases j
      · norm_num [Matrix.mul_apply, Fin.sum_univ_two]
      · norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i
    · fin_cases j
      · norm_num [Matrix.mul_apply, Fin.sum_univ_two]
      · norm_num [Matrix.mul_apply, Fin.sum_univ_two]
    · fin_cases j
      · norm_num [Matrix.mul_apply, Fin.sum_univ_two]
      · norm_num [Matrix.mul_apply, Fin.sum_univ_two]
/-- Unit determinant producer theorem for `dspHyperbolicGL2`. -/
theorem producer_dspHyperbolicGL2 :
    (1 : ℂ) = Matrix.det (dspHyperbolicGL2 : Matrix (Fin 2) (Fin 2) ℂ) := by
  norm_num [dspHyperbolicGL2, Matrix.det_fin_two]
/-- Non-diagonal unipotent `SL_3(ℤ)` matrix `[[1, 1, 0], [0, 1, 1], [0, 0, 1]]` in `GL_3(ℂ)`. -/
def dspJordanGL3 : Matrix.GeneralLinearGroup (Fin 3) ℂ where
  val := Matrix.of ![![(1 : ℂ), 1, 0], ![0, 1, 1], ![0, 0, 1]]
  inv := Matrix.of ![![(1 : ℂ), -1, 1], ![0, 1, -1], ![0, 0, 1]]
  val_inv := by
    ext i j
    fin_cases i
    · fin_cases j
      · norm_num [Matrix.mul_apply, Fin.sum_univ_three]
      · norm_num [Matrix.mul_apply, Fin.sum_univ_three]
      · norm_num [Matrix.mul_apply, Fin.sum_univ_three]
    · fin_cases j
      · norm_num [Matrix.mul_apply, Fin.sum_univ_three]
      · norm_num [Matrix.mul_apply, Fin.sum_univ_three]
      · norm_num [Matrix.mul_apply, Fin.sum_univ_three]
    · fin_cases j
      · norm_num [Matrix.mul_apply, Fin.sum_univ_three]
      · norm_num [Matrix.mul_apply, Fin.sum_univ_three]
      · norm_num [Matrix.mul_apply, Fin.sum_univ_three]
  inv_val := by
    ext i j
    fin_cases i
    · fin_cases j
      · norm_num [Matrix.mul_apply, Fin.sum_univ_three]
      · norm_num [Matrix.mul_apply, Fin.sum_univ_three]
      · norm_num [Matrix.mul_apply, Fin.sum_univ_three]
    · fin_cases j
      · norm_num [Matrix.mul_apply, Fin.sum_univ_three]
      · norm_num [Matrix.mul_apply, Fin.sum_univ_three]
      · norm_num [Matrix.mul_apply, Fin.sum_univ_three]
    · fin_cases j
      · norm_num [Matrix.mul_apply, Fin.sum_univ_three]
      · norm_num [Matrix.mul_apply, Fin.sum_univ_three]
      · norm_num [Matrix.mul_apply, Fin.sum_univ_three]
/-- Unit determinant producer theorem for `dspJordanGL3`. -/
theorem producer_dspJordanGL3 :
    (1 : ℂ) = Matrix.det (dspJordanGL3 : Matrix (Fin 3) (Fin 3) ℂ) := by
  norm_num [dspJordanGL3, Matrix.det_fin_three]
/-- First closed non-diagonal `GL_2(ℂ)` unitary Satake packet: eigenvalues `(1, -1)` conjugated by
`dspShearGL2 1`, realizing `[[1, -2], [0, -1]]`. -/
def dspPacketRealTraceless : DspSatakePacket 2 where
  eigenvalues := ![(1 : ℂ), -1]
  conjugator := dspShearGL2 1
/-- Second closed non-diagonal `GL_2(ℂ)` unitary Satake packet: eigenvalues `(I, -I)` conjugated by
`dspHyperbolicGL2`. -/
def dspPacketImagTraceless : DspSatakePacket 2 where
  eigenvalues := ![Complex.I, -Complex.I]
  conjugator := dspHyperbolicGL2
/-- Third closed non-diagonal `GL_2(ℂ)` unitary Satake packet: eigenvalues `(1, I)` conjugated by
`dspShearGL2 2`. -/
def dspPacketQuarterTurn : DspSatakePacket 2 where
  eigenvalues := ![(1 : ℂ), Complex.I]
  conjugator := dspShearGL2 2
/-- Closed non-diagonal `GL_3(ℂ)` unitary Satake packet: eigenvalues `(1, I, -1)` conjugated by
`dspJordanGL3`. -/
def dspPacketRankThree : DspSatakePacket 3 where
  eigenvalues := ![(1 : ℂ), Complex.I, -1]
  conjugator := dspJordanGL3
/-- Explicit non-diagonal matrix evaluation producing `dspPacketMatrix` and
`dspPacketRealTraceless`. -/
theorem producer_dspPacketMatrix_realTraceless :
    Matrix.of ![![(1 : ℂ), -2], ![0, -1]] = dspPacketMatrix dspPacketRealTraceless := by
  have hinv :
      ((dspPacketRealTraceless.conjugator⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ) = Matrix.of ![![(1 : ℂ), -1], ![0, 1]] := rfl
  refine Matrix.ext (fin2_forall (fin2_forall ?_ ?_) (fin2_forall ?_ ?_))
  · unfold dspPacketMatrix
    rw [Matrix.mul_apply, hinv]
    norm_num [Matrix.mul_diagonal, dspPacketRealTraceless, dspShearGL2, Fin.sum_univ_two]
  · unfold dspPacketMatrix
    rw [Matrix.mul_apply, hinv]
    norm_num [Matrix.mul_diagonal, dspPacketRealTraceless, dspShearGL2, Fin.sum_univ_two]
  · unfold dspPacketMatrix
    rw [Matrix.mul_apply, hinv]
    norm_num [Matrix.mul_diagonal, dspPacketRealTraceless, dspShearGL2, Fin.sum_univ_two]
  · unfold dspPacketMatrix
    rw [Matrix.mul_apply, hinv]
    norm_num [Matrix.mul_diagonal, dspPacketRealTraceless, dspShearGL2, Fin.sum_univ_two]
/-- Off-diagonal entry evaluation producing `dspPacketImagTraceless` via `dspHyperbolicGL2`. -/
theorem producer_dspPacketImagTraceless_offDiag :
    (-4 * Complex.I : ℂ) = dspPacketMatrix dspPacketImagTraceless 0 1 := by
  have hinv :
      ((dspPacketImagTraceless.conjugator⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ) = Matrix.of ![![(1 : ℂ), -1], ![-1, 2]] := rfl
  unfold dspPacketMatrix
  rw [Matrix.mul_apply, hinv]
  simp [Matrix.mul_diagonal, dspPacketImagTraceless, dspHyperbolicGL2, Fin.sum_univ_two]
  ring
/-- Concrete evaluation producing `dspPacketContragredient` and `dspPacketQuarterTurn`. -/
theorem producer_dspPacketContragredient_quarterTurn :
    ({ eigenvalues := ![(1 : ℂ), -Complex.I], conjugator := dspShearGL2 2 } :
        DspSatakePacket 2) = dspPacketContragredient dspPacketQuarterTurn := by
  simp only [dspPacketContragredient, dspPacketQuarterTurn]
  congr 1
  exact funext (fin2_forall (by simp [dspContragredient]) (by simp [dspContragredient]))
/-- Concrete trace evaluation producing `dspPacketQuarterTurn`. -/
theorem producer_dspPacketQuarterTurn_trace :
    (1 + Complex.I : ℂ) = dspSatakeTrace dspPacketQuarterTurn.eigenvalues 1 := by
  simp [dspPacketQuarterTurn, dspSatakeTrace, Fin.sum_univ_two]
/-- Concrete off-diagonal matrix entry and determinant evaluation producing
`dspPacketRankThree`. -/
theorem producer_dspPacketRankThree_det_and_offDiag :
    (-Complex.I : ℂ) = Matrix.det (dspPacketMatrix dspPacketRankThree) ∧
      (Complex.I - 1 : ℂ) = dspPacketMatrix dspPacketRankThree 0 1 := by
  constructor
  · rw [det_dspPacketMatrix]
    simp [dspPacketRankThree, Fin.prod_univ_three]
  · have hinv :
        ((dspPacketRankThree.conjugator⁻¹ : Matrix.GeneralLinearGroup (Fin 3) ℂ) :
          Matrix (Fin 3) (Fin 3) ℂ) =
        Matrix.of ![![(1 : ℂ), -1, 1], ![0, 1, -1], ![0, 0, 1]] := rfl
    unfold dspPacketMatrix
    rw [Matrix.mul_apply, hinv]
    simp [Matrix.mul_diagonal, dspPacketRankThree, dspJordanGL3, Fin.sum_univ_three]
    ring
/-- Unitarity of all four ground Satake packets (`dspIsUnitaryTuple` producer). -/
theorem dspIsUnitaryTuple_ground_packets :
    dspIsUnitaryTuple dspPacketRealTraceless.eigenvalues ∧
      dspIsUnitaryTuple dspPacketImagTraceless.eigenvalues ∧
      dspIsUnitaryTuple dspPacketQuarterTurn.eigenvalues ∧
      dspIsUnitaryTuple dspPacketRankThree.eigenvalues :=
  ⟨fin2_forall (by norm_num [dspPacketRealTraceless]) (by norm_num [dspPacketRealTraceless]),
    fin2_forall (by simp [dspPacketImagTraceless]) (by simp [dspPacketImagTraceless]),
    fin2_forall (by norm_num [dspPacketQuarterTurn]) (by simp [dspPacketQuarterTurn]),
    fin3_forall (by norm_num [dspPacketRankThree]) (by simp [dspPacketRankThree])
      (by norm_num [dspPacketRankThree])⟩
/-- Pairwise distinctness of the three closed `DspSatakePacket 2` ground packets. -/
theorem dspSatakePacket_two_pairwise_distinct :
    dspPacketRealTraceless ≠ dspPacketImagTraceless ∧
      dspPacketRealTraceless ≠ dspPacketQuarterTurn ∧
      dspPacketImagTraceless ≠ dspPacketQuarterTurn := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have him := congrArg Complex.im (congrFun (congrArg DspSatakePacket.eigenvalues h) 0)
    norm_num [dspPacketRealTraceless, dspPacketImagTraceless] at him
  · intro h
    have him := congrArg Complex.im (congrFun (congrArg DspSatakePacket.eigenvalues h) 1)
    norm_num [dspPacketRealTraceless, dspPacketQuarterTurn] at him
  · intro h
    have hre := congrArg Complex.re (congrFun (congrArg DspSatakePacket.eigenvalues h) 0)
    norm_num [dspPacketImagTraceless, dspPacketQuarterTurn] at hre
/-- Existential non-diagonal producer for `DspSatakePacket 2`. -/
theorem exists_dspSatakePacket_nondiagonal :
    ∃ P : DspSatakePacket 2,
      dspIsUnitaryTuple P.eigenvalues ∧
        dspPacketMatrix P 0 1 = -2 ∧
        Matrix.trace ((dspPacketMatrix P) ^ 2) = 2 := by
  refine ⟨dspPacketRealTraceless, dspIsUnitaryTuple_ground_packets.1, ?_, ?_⟩
  · rw [← producer_dspPacketMatrix_realTraceless]
    rfl
  · rw [trace_dspPacketMatrix_pow]
    exact producer_dspSatakeTrace.symm
/-- First geometric `DspDirichletPlaceTower` with dyadic weights `(1 / 2) ^ (v + 1)` summing to
`1`. -/
def dspTowerDyadic : DspDirichletPlaceTower where
  placeWeight := fun v ↦ (1 / 2 : ℝ) ^ (v + 1)
  localBase := fun v ↦ v + 2
  abscissa := 2
/-- Second geometric `DspDirichletPlaceTower` with quartic weights `(1 / 4) ^ (v + 1)` summing to
`1 / 3`. -/
def dspTowerQuartic : DspDirichletPlaceTower where
  placeWeight := fun v ↦ (1 / 4 : ℝ) ^ (v + 1)
  localBase := fun v ↦ 2 * v + 2
  abscissa := 3
/-- Third geometric `DspDirichletPlaceTower` with ternary weights `(1 / 3) ^ (v + 1)` summing to
`1 / 2`. -/
def dspTowerTernary : DspDirichletPlaceTower where
  placeWeight := fun v ↦ (1 / 3 : ℝ) ^ (v + 1)
  localBase := fun v ↦ 3 * v + 3
  abscissa := 3 / 2
private theorem hasSum_geom_shift {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun v : ℕ ↦ r ^ (v + 1)) (r * (1 - r)⁻¹) :=
  ((hasSum_geometric_of_lt_one hr0 hr1).mul_left r).congr_fun (fun v ↦ pow_succ' r v)
/-- Exact `HasSum` and `Summable` theorem producing `dspTowerDyadic` with closed sum `1`. -/
theorem hasSum_dspTowerDyadic :
    HasSum dspTowerDyadic.placeWeight 1 ∧ Summable dspTowerDyadic.placeWeight := by
  have h1 := hasSum_geom_shift (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have hval : (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))⁻¹ = 1 := by norm_num
  rw [hval] at h1
  exact ⟨h1, h1.summable⟩
/-- Exact `HasSum` and `Summable` theorem producing `dspTowerQuartic` with closed sum `1 / 3`. -/
theorem hasSum_dspTowerQuartic :
    HasSum dspTowerQuartic.placeWeight (1 / 3) ∧ Summable dspTowerQuartic.placeWeight := by
  have h1 := hasSum_geom_shift (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
  have hval : (1 / 4 : ℝ) * (1 - (1 / 4 : ℝ))⁻¹ = 1 / 3 := by norm_num
  rw [hval] at h1
  exact ⟨h1, h1.summable⟩
/-- Exact `HasSum` and `Summable` theorem producing `dspTowerTernary` with closed sum `1 / 2`. -/
theorem hasSum_dspTowerTernary :
    HasSum dspTowerTernary.placeWeight (1 / 2) ∧ Summable dspTowerTernary.placeWeight := by
  have h1 := hasSum_geom_shift (r := (1 / 3 : ℝ)) (by norm_num) (by norm_num)
  have hval : (1 / 3 : ℝ) * (1 - (1 / 3 : ℝ))⁻¹ = 1 / 2 := by norm_num
  rw [hval] at h1
  exact ⟨h1, h1.summable⟩
/-- Pairwise distinctness of the three geometric `DspDirichletPlaceTower` ground towers. -/
theorem dspDirichletPlaceTower_pairwise_distinct :
    dspTowerDyadic ≠ dspTowerQuartic ∧
      dspTowerDyadic ≠ dspTowerTernary ∧
      dspTowerQuartic ≠ dspTowerTernary := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h0 := congrFun (congrArg DspDirichletPlaceTower.placeWeight h) 0
    norm_num [dspTowerDyadic, dspTowerQuartic] at h0
  · intro h
    have h0 := congrFun (congrArg DspDirichletPlaceTower.placeWeight h) 0
    norm_num [dspTowerDyadic, dspTowerTernary] at h0
  · intro h
    have h0 := congrFun (congrArg DspDirichletPlaceTower.placeWeight h) 0
    norm_num [dspTowerQuartic, dspTowerTernary] at h0
/-- Existential producer for `DspDirichletPlaceTower`. -/
theorem exists_dspDirichletPlaceTower_summable :
    ∃ T : DspDirichletPlaceTower,
      HasSum T.placeWeight 1 ∧ T.localBase 0 = 2 ∧ T.abscissa = 2 :=
  ⟨dspTowerDyadic, hasSum_dspTowerDyadic.1, rfl, rfl⟩
/-- Non-constant place-indexed family of unitary non-diagonal `GL_2(ℂ)` packets with alternating
real eigenvalues `((-1)^v, (-1)^(v+1))`. -/
def dspAlternatingRealFamily (v : ℕ) : DspSatakePacket 2 where
  eigenvalues := ![(-1 : ℂ) ^ v, (-1 : ℂ) ^ (v + 1)]
  conjugator := dspShearGL2 ((v + 1 : ℕ) : ℂ)
/-- Non-constant place-indexed family of unitary non-diagonal `GL_2(ℂ)` packets with alternating
imaginary eigenvalues `(I * (-1)^v, -I * (-1)^v)`. -/
def dspAlternatingImagFamily (v : ℕ) : DspSatakePacket 2 where
  eigenvalues := ![Complex.I * (-1 : ℂ) ^ v, -Complex.I * (-1 : ℂ) ^ v]
  conjugator := dspShearGL2 ((v + 2 : ℕ) : ℂ)
/-- Non-constant place-indexed family of unitary non-diagonal `GL_2(ℂ)` packets with signed
quarter-turn eigenvalues `((-1)^v, I * (-1)^v)`. -/
def dspSignedSplitFamily (v : ℕ) : DspSatakePacket 2 where
  eigenvalues := ![(-1 : ℂ) ^ v, Complex.I * (-1 : ℂ) ^ v]
  conjugator := dspShearGL2 ((2 * v + 1 : ℕ) : ℂ)
private theorem neg_one_pow_two_mul_eq_one (v : ℕ) : ((-1 : ℂ) ^ v) ^ 2 = 1 := by
  rw [← pow_mul, mul_comm]
  simp [pow_mul]
private theorem neg_one_pow_four_eq_one (v : ℕ) : ((-1 : ℂ) ^ v) ^ 4 = 1 := by
  calc
    ((-1 : ℂ) ^ v) ^ 4 = (((-1 : ℂ) ^ v) ^ 2) ^ 2 := by ring
    _ = 1 := by rw [neg_one_pow_two_mul_eq_one v, one_pow]
/-- Concrete trace evaluation producing `dspAlternatingRealFamily` and proving universal
second-power trace `2`. -/
theorem producer_dspAlternatingRealFamily :
    (2 : ℂ) = dspSatakeTrace (dspAlternatingRealFamily 1).eigenvalues 2 ∧
      ∀ v : ℕ, dspSatakeTrace (dspAlternatingRealFamily v).eigenvalues 2 = 2 := by
  have hall : ∀ v : ℕ, dspSatakeTrace (dspAlternatingRealFamily v).eigenvalues 2 = 2 := by
    intro v
    simp only [dspAlternatingRealFamily, dspSatakeTrace, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, neg_one_pow_two_mul_eq_one]
    norm_num
  exact ⟨(hall 1).symm, hall⟩
/-- Concrete trace evaluation producing `dspAlternatingImagFamily` and proving universal
second-power trace `-2`. -/
theorem producer_dspAlternatingImagFamily :
    (-2 : ℂ) = dspSatakeTrace (dspAlternatingImagFamily 1).eigenvalues 2 ∧
      ∀ v : ℕ, dspSatakeTrace (dspAlternatingImagFamily v).eigenvalues 2 = -2 := by
  have hall : ∀ v : ℕ, dspSatakeTrace (dspAlternatingImagFamily v).eigenvalues 2 = -2 := by
    intro v
    simp only [dspAlternatingImagFamily, dspSatakeTrace, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_pow, neg_one_pow_two_mul_eq_one, Complex.I_sq]
    norm_num
  exact ⟨(hall 1).symm, hall⟩
/-- Concrete trace evaluation producing `dspSignedSplitFamily` and proving universal first-power
self-trace `2` and fourth-power trace `2`. -/
theorem producer_dspSignedSplitFamily :
    (2 : ℂ) = dspSatakeTrace (dspSignedSplitFamily 1).eigenvalues 4 ∧
      (∀ v : ℕ, (dspRankinTrace (dspSignedSplitFamily v).eigenvalues
        (dspSignedSplitFamily v).eigenvalues 1).re = 2) ∧
      ∀ v : ℕ, dspSatakeTrace (dspSignedSplitFamily v).eigenvalues 4 = 2 := by
  have hi4 : Complex.I ^ 4 = 1 := by
    calc
      Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = 1 := by simp [Complex.I_sq]
  have h4 : ∀ v : ℕ, dspSatakeTrace (dspSignedSplitFamily v).eigenvalues 4 = 2 := by
    intro v
    simp only [dspSignedSplitFamily, dspSatakeTrace, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_pow, neg_one_pow_four_eq_one, hi4, mul_one]
    norm_num
  have h1 : ∀ v : ℕ, (dspRankinTrace (dspSignedSplitFamily v).eigenvalues
      (dspSignedSplitFamily v).eigenvalues 1).re = 2 := by
    intro v
    rw [dspRankinTrace_self_re]
    have htr : dspSatakeTrace (dspSignedSplitFamily v).eigenvalues 1 =
        ((-1 : ℂ) ^ v) * (1 + Complex.I) := by
      simp [dspSignedSplitFamily, dspSatakeTrace, Fin.sum_univ_two]
      ring
    rw [htr, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    rw [Complex.sq_norm, Complex.normSq_apply]
    norm_num
  exact ⟨(h4 1).symm, h1, h4⟩
/-- Unitarity at every place `v : ℕ` for all three place-indexed Satake packet families. -/
theorem dspIsUnitaryTuple_place_families (v : ℕ) :
    dspIsUnitaryTuple (dspAlternatingRealFamily v).eigenvalues ∧
      dspIsUnitaryTuple (dspAlternatingImagFamily v).eigenvalues ∧
      dspIsUnitaryTuple (dspSignedSplitFamily v).eigenvalues :=
  ⟨fin2_forall (by simp [dspAlternatingRealFamily]) (by simp [dspAlternatingRealFamily]),
    fin2_forall (by simp [dspAlternatingImagFamily]) (by simp [dspAlternatingImagFamily]),
    fin2_forall (by simp [dspSignedSplitFamily]) (by simp [dspSignedSplitFamily])⟩
/-- First ground `DspLogRankinSeries 2 2`: dyadic tower pairing `dspAlternatingRealFamily` and
`dspAlternatingImagFamily` at second-power exponent `2`. -/
def dspSeriesDyadicSquare : DspLogRankinSeries 2 2 where
  tower := dspTowerDyadic
  leftFamily := dspAlternatingRealFamily
  rightFamily := dspAlternatingImagFamily
  exponent := 2
/-- Second ground `DspLogRankinSeries 2 2`: quartic tower pairing `dspSignedSplitFamily` with
itself at first-power exponent `1`. -/
def dspSeriesQuarticSplit : DspLogRankinSeries 2 2 where
  tower := dspTowerQuartic
  leftFamily := dspSignedSplitFamily
  rightFamily := dspSignedSplitFamily
  exponent := 1
/-- Third ground `DspLogRankinSeries 2 2`: ternary tower pairing `dspAlternatingRealFamily` and
`dspSignedSplitFamily` at fourth-power exponent `4`. -/
def dspSeriesTernaryFourth : DspLogRankinSeries 2 2 where
  tower := dspTowerTernary
  leftFamily := dspAlternatingRealFamily
  rightFamily := dspSignedSplitFamily
  exponent := 4
/-- Concrete place-zero producer evaluations for `dspSeriesComplexTerm`, `dspSeriesRealTerm`, and
`dspSeriesDiffSqTerm`. -/
theorem producer_dspSeriesTerms_at_zero :
    (-2 : ℂ) = dspSeriesComplexTerm dspSeriesDyadicSquare 0 ∧
      (-2 : ℝ) = dspSeriesRealTerm dspSeriesDyadicSquare 0 ∧
      (8 : ℝ) = dspSeriesDiffSqTerm dspSeriesDyadicSquare 0 := by
  have hL := producer_dspAlternatingRealFamily.2 0
  have hR := producer_dspAlternatingImagFamily.2 0
  have htr : dspRankinTrace (dspAlternatingRealFamily 0).eigenvalues
      (dspAlternatingImagFamily 0).eigenvalues 2 = -4 := by
    rw [dspRankinTrace_eq_mul_conj, hL, hR]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · dsimp [dspSeriesComplexTerm, dspSeriesDyadicSquare, dspTowerDyadic]
    rw [htr]
    norm_num
  · dsimp [dspSeriesRealTerm, dspSeriesDyadicSquare, dspTowerDyadic]
    rw [htr]
    norm_num
  · dsimp [dspSeriesDiffSqTerm, dspSeriesDyadicSquare, dspTowerDyadic]
    rw [hL, hR]
    norm_num
/-- Concrete producer equations for `dspLeftSelfSeries` and `dspRightSelfSeries`. -/
theorem producer_dspSelfSeries_quartic :
    (2 : ℝ) = dspSeriesRealTerm (dspLeftSelfSeries dspSeriesDyadicSquare) 0 ∧
      (2 : ℝ) = dspSeriesRealTerm (dspRightSelfSeries dspSeriesDyadicSquare) 0 := by
  have hL := producer_dspAlternatingRealFamily.2 0
  have hR := producer_dspAlternatingImagFamily.2 0
  constructor
  · dsimp [dspSeriesRealTerm, dspLeftSelfSeries, dspSeriesDyadicSquare, dspTowerDyadic]
    rw [dspRankinTrace_self_re, hL]
    norm_num
  · dsimp [dspSeriesRealTerm, dspRightSelfSeries, dspSeriesDyadicSquare, dspTowerDyadic]
    rw [dspRankinTrace_self_re, hR]
    norm_num
/-- Closed complex and real `tsum` evaluations for `dspSeriesDyadicSquare` (producing
`dspLogRankinValue`, `dspLogRankinRealValue`, and `dspSeriesDyadicSquare`). -/
theorem closed_eval_dspSeriesDyadicSquare :
    Summable (dspSeriesDiffSqTerm dspSeriesDyadicSquare) ∧
      (-4 : ℂ) = dspLogRankinValue dspSeriesDyadicSquare ∧
      (-4 : ℝ) = dspLogRankinRealValue dspSeriesDyadicSquare ∧
      (16 : ℝ) = ∑' v : ℕ, dspSeriesDiffSqTerm dspSeriesDyadicSquare v := by
  have htr : ∀ v : ℕ, dspRankinTrace (dspAlternatingRealFamily v).eigenvalues
      (dspAlternatingImagFamily v).eigenvalues 2 = -4 := by
    intro v
    rw [dspRankinTrace_eq_mul_conj, producer_dspAlternatingRealFamily.2 v,
      producer_dspAlternatingImagFamily.2 v]
    norm_num
  have hmul_r := hasSum_dspTowerDyadic.1.mul_right (-4 : ℝ)
  rw [one_mul] at hmul_r
  have hreal_hs : HasSum (dspSeriesRealTerm dspSeriesDyadicSquare) (-4) := by
    refine hmul_r.congr_fun (fun v ↦ ?_)
    dsimp [dspSeriesRealTerm, dspSeriesDyadicSquare]
    rw [htr v]
    norm_num
  have hmul_d := hasSum_dspTowerDyadic.1.mul_right (16 : ℝ)
  rw [one_mul] at hmul_d
  have hdiff_hs : HasSum (dspSeriesDiffSqTerm dspSeriesDyadicSquare) 16 := by
    refine hmul_d.congr_fun (fun v ↦ ?_)
    dsimp [dspSeriesDiffSqTerm, dspSeriesDyadicSquare]
    rw [producer_dspAlternatingRealFamily.2 v, producer_dspAlternatingImagFamily.2 v]
    norm_num
  have hofReal : HasSum (fun v : ℕ ↦ (dspTowerDyadic.placeWeight v : ℂ)) (1 : ℂ) := by
    simpa using Complex.ofRealCLM.hasSum hasSum_dspTowerDyadic.1
  have hmul_c := hofReal.mul_right (-4 : ℂ)
  rw [one_mul] at hmul_c
  have hcomplex_hs : HasSum (dspSeriesComplexTerm dspSeriesDyadicSquare) (-4 : ℂ) := by
    refine hmul_c.congr_fun (fun v ↦ ?_)
    dsimp [dspSeriesComplexTerm, dspSeriesDyadicSquare]
    rw [htr v]
  exact ⟨hdiff_hs.summable, hcomplex_hs.tsum_eq.symm, hreal_hs.tsum_eq.symm,
    hdiff_hs.tsum_eq.symm⟩
/-- Closed rational evaluation `2 / 3` producing `dspSeriesQuarticSplit`. -/
theorem closed_eval_dspSeriesQuarticSplit :
    (2 / 3 : ℝ) = dspLogRankinRealValue dspSeriesQuarticSplit := by
  have hmul := hasSum_dspTowerQuartic.1.mul_right (2 : ℝ)
  have hval : (1 / 3 : ℝ) * 2 = 2 / 3 := by norm_num
  rw [hval] at hmul
  have hhs : HasSum (dspSeriesRealTerm dspSeriesQuarticSplit) (2 / 3) := by
    refine hmul.congr_fun (fun v ↦ ?_)
    dsimp [dspSeriesRealTerm, dspSeriesQuarticSplit]
    rw [producer_dspSignedSplitFamily.2.1 v]
  exact hhs.tsum_eq.symm
/-- Closed evaluation `2` producing `dspSeriesTernaryFourth`. -/
theorem closed_eval_dspSeriesTernaryFourth :
    (2 : ℝ) = dspLogRankinRealValue dspSeriesTernaryFourth := by
  have htr : ∀ v : ℕ, (dspRankinTrace (dspAlternatingRealFamily v).eigenvalues
      (dspSignedSplitFamily v).eigenvalues 4).re = 4 := by
    intro v
    have h4L : dspSatakeTrace (dspAlternatingRealFamily v).eigenvalues 4 = 2 := by
      simp only [dspAlternatingRealFamily, dspSatakeTrace, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, neg_one_pow_four_eq_one]
      norm_num
    rw [dspRankinTrace_eq_mul_conj, h4L, producer_dspSignedSplitFamily.2.2 v]
    norm_num
  have hmul := hasSum_dspTowerTernary.1.mul_right (4 : ℝ)
  have hval : (1 / 2 : ℝ) * 4 = 2 := by norm_num
  rw [hval] at hmul
  have hhs : HasSum (dspSeriesRealTerm dspSeriesTernaryFourth) 2 := by
    refine hmul.congr_fun (fun v ↦ ?_)
    dsimp [dspSeriesRealTerm, dspSeriesTernaryFourth]
    rw [htr v]
  exact hhs.tsum_eq.symm
/-- Pairwise distinctness of the three `DspLogRankinSeries 2 2` ground series. -/
theorem dspLogRankinSeries_pairwise_distinct :
    dspSeriesDyadicSquare ≠ dspSeriesQuarticSplit ∧
      dspSeriesDyadicSquare ≠ dspSeriesTernaryFourth ∧
      dspSeriesQuarticSplit ≠ dspSeriesTernaryFourth := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hexp := congrArg DspLogRankinSeries.exponent h
    norm_num [dspSeriesDyadicSquare, dspSeriesQuarticSplit] at hexp
  · intro h
    have hexp := congrArg DspLogRankinSeries.exponent h
    norm_num [dspSeriesDyadicSquare, dspSeriesTernaryFourth] at hexp
  · intro h
    have hexp := congrArg DspLogRankinSeries.exponent h
    norm_num [dspSeriesQuarticSplit, dspSeriesTernaryFourth] at hexp
/-- Existential producer for `DspLogRankinSeries 2 2` with strictly positive closed sum. -/
theorem exists_dspLogRankinSeries_positive :
    ∃ S : DspLogRankinSeries 2 2,
      Summable S.tower.placeWeight ∧ dspLogRankinRealValue S = 2 ∧ S.exponent = 4 :=
  ⟨dspSeriesTernaryFourth, hasSum_dspTowerTernary.2,
    closed_eval_dspSeriesTernaryFourth.symm, rfl⟩

/-! ### 5. Four Sharpness Counterexamples -/
/-- **Counterexample 1 (Failure of positivity without contragredient conjugation)**: at the
unitary Satake tuple `α = (I, I)` on `GL_2(ℂ)`, omitting contragredient conjugation yields a
strictly negative tensor trace `(2 I)^2 = -4 < 0`, whereas the contragredient Rankin-Selberg
trace is `|2 I|^2 = +4 > 0`. -/
theorem counterexample_dsp_unconjugated_negativity :
    dspIsUnitaryTuple ![Complex.I, Complex.I] ∧
      (dspUnconjTensorTrace ![Complex.I, Complex.I] ![Complex.I, Complex.I] 1).re = -4 ∧
      (dspUnconjTensorTrace ![Complex.I, Complex.I] ![Complex.I, Complex.I] 1).re < 0 ∧
      (dspRankinTrace ![Complex.I, Complex.I] ![Complex.I, Complex.I] 1).re = 4 := by
  have hunconj := producer_dspUnconjTensorTrace.symm
  refine ⟨fin2_forall (by simp) (by simp), ?_, ?_, ?_⟩
  · rw [hunconj]
    norm_num
  · rw [hunconj]
    norm_num
  · rw [dspRankinTrace_self_re]
    simp [dspSatakeTrace, Fin.sum_univ_two, Complex.sq_norm, Complex.normSq_apply]
    norm_num
/-- **Counterexample 2 (Attainment of the `4 n^2` antipodal unitary bound)**: on `GL_2(ℂ)` at
`α = (1, 1)` and `β = (-1, -1)`, both tuples are unitary and
`‖a_α(1) - a_β(1)‖^2 = 16 = 4 * 2^2`, proving that the `4 n^2` constant in
`norm_sub_dspSatakeTrace_sq_le_four_mul_sq` cannot be lowered. -/
theorem counterexample_dsp_antipodal_four_nsq_sharp :
    dspIsUnitaryTuple ![(1 : ℂ), 1] ∧
      dspIsUnitaryTuple ![(-1 : ℂ), -1] ∧
      ‖dspSatakeTrace ![(1 : ℂ), 1] 1 - dspSatakeTrace ![(-1 : ℂ), -1] 1‖ ^ 2 = 16 ∧
      ‖dspSatakeTrace ![(1 : ℂ), 1] 1 - dspSatakeTrace ![(-1 : ℂ), -1] 1‖ ^ 2 =
        4 * (2 : ℝ) ^ 2 := by
  have hdiff :
      ‖dspSatakeTrace ![(1 : ℂ), 1] 1 - dspSatakeTrace ![(-1 : ℂ), -1] 1‖ ^ 2 = 16 := by
    norm_num [dspSatakeTrace, Fin.sum_univ_two, Complex.sq_norm, Complex.normSq_apply]
  refine ⟨fin2_forall (by norm_num) (by norm_num),
    fin2_forall (by norm_num) (by norm_num), hdiff, ?_⟩
  rw [hdiff]
  norm_num
/-- **Counterexample 3 (Failure of the unitary trace bound off the unit circle)**: the
hyperbolic `SL_2(ℂ)` Satake tuple `α = (2, 1 / 2)` has determinant `1`, yet
`‖a_α(1)‖^2 = 25 / 4 > 4 = 2^2`, violating the unitary trace bound `‖a_α(1)‖ ≤ n`. -/
theorem counterexample_dsp_nonunitary_hyperbolic_sl2 :
    (∏ j : Fin 2, (![(2 : ℂ), 1 / 2] j)) = 1 ∧
      ‖dspSatakeTrace ![(2 : ℂ), 1 / 2] 1‖ ^ 2 = 25 / 4 ∧
      (2 : ℝ) ^ 2 < ‖dspSatakeTrace ![(2 : ℂ), 1 / 2] 1‖ ^ 2 ∧
      (2 : ℝ) < ‖dspSatakeTrace ![(2 : ℂ), 1 / 2] 1‖ := by
  have hnorm_sq : ‖dspSatakeTrace ![(2 : ℂ), 1 / 2] 1‖ ^ 2 = 25 / 4 := by
    simp [dspSatakeTrace, Fin.sum_univ_two, Complex.sq_norm, Complex.normSq_apply]
    norm_num
  refine ⟨?_, hnorm_sq, ?_, ?_⟩
  · norm_num [Fin.prod_univ_two]
  · linarith
  · nlinarith [norm_nonneg (dspSatakeTrace ![(2 : ℂ), 1 / 2] 1)]
/-- **Counterexample 4 (First-power trace collision of distinct unitary packets)**: the traceless
unitary `GL_2(ℂ)` packets `α = (1, -1)` and `β = (I, -I)` have identical vanishing first-power
traces `a_α(1) = 0 = a_β(1)`, yet their second-power Satake traces separate them
(`a_α(2) = 2 ≠ -2 = a_β(2)`). -/
theorem counterexample_dsp_traceless_first_power_collision :
    dspSatakeTrace dspPacketRealTraceless.eigenvalues 1 = 0 ∧
      dspSatakeTrace dspPacketImagTraceless.eigenvalues 1 = 0 ∧
      dspSatakeTrace dspPacketRealTraceless.eigenvalues 2 = 2 ∧
      dspSatakeTrace dspPacketRealTraceless.eigenvalues 2 ≠
        dspSatakeTrace dspPacketImagTraceless.eigenvalues 2 := by
  have h1 : dspSatakeTrace dspPacketRealTraceless.eigenvalues 1 = 0 := by
    norm_num [dspPacketRealTraceless, dspSatakeTrace, Fin.sum_univ_two]
  have h2 : dspSatakeTrace dspPacketImagTraceless.eigenvalues 1 = 0 := by
    simp [dspPacketImagTraceless, dspSatakeTrace, Fin.sum_univ_two]
  have h3 : dspSatakeTrace dspPacketRealTraceless.eigenvalues 2 = 2 := by
    norm_num [dspPacketRealTraceless, dspSatakeTrace, Fin.sum_univ_two]
  have h4 : dspSatakeTrace dspPacketImagTraceless.eigenvalues 2 = -2 := by
    simp [dspPacketImagTraceless, dspSatakeTrace, Fin.sum_univ_two, Complex.I_sq]
    norm_num
  refine ⟨h1, h2, h3, ?_⟩
  rw [h3, h4]
  norm_num

end NumberTheory.LFunctions.DirichletSquarePos

end
