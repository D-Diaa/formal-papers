module

public import PaperLib.Probability.JacobiContinuedFraction.ContinuedFraction
public import PaperLib.NumericalAnalysis.Approximation.GaussianQuadrature.Defs

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Measure.ResolventTransform.WeakConvergence

/-!
# Jacobi Matrix Spectral Measures, Gauss Quadrature, and Markov's Theorem

Under standard Lean axioms, this module connects `Polynomial.jacobiMatrix` to finite Jacobi
continued fractions (`ProbabilityTheory.jacobiFinite`), Gaussian quadrature moment matching,
and **Markov's Theorem** for moment-determinate probability measures on `ℝ`:
* `jacobiBeta`, `jacobiMatrixShift`, symmetry, Hermitianness, and `jacobiMatrixShift_succ_succ`.
* `jacobiSpectralMeasure`, probability measure instance, moments, and `(0,0)` resolvent entry.
* `resolvent_jacobiMatrixShift_eq_jacobiFinite` and
  `cauchyTransform_jacobiSpectralMeasure_eq_jacobiFinite`.
* `orthonormMomentVec_mulVec_eq` and `integral_pow_jacobiSpectralMeasure_eq` up to `2 * n - 1`.
* `tendsto_jacobiFinite_cauchyTransform_of_isMomentDeterminate` and `dirac`/`symBernoulli`
  witnesses.
-/
public section
noncomputable section
open MeasureTheory Complex Filter Polynomial PaperLib.ProbabilityTheory
open scoped Topology Matrix

namespace ProbabilityTheory

/-- Off-diagonal Jacobi matrix coefficients `β_0 = 0`, `β_{m+1} = √(ω_m)`. -/
def jacobiBeta (ω : ℕ → ℝ) : ℕ → ℝ | 0 => 0 | m + 1 => Real.sqrt (ω m)

/-- Definitional unfolding of `ProbabilityTheory.jacobiBeta`. -/
theorem jacobiBeta_def (ω : ℕ → ℝ) (m : ℕ) :
    jacobiBeta ω m = match m with | 0 => 0 | k + 1 => Real.sqrt (ω k) := by
  cases m <;> simp [jacobiBeta]

/-- Base case `jacobiBeta ω 0 = 0`. -/
@[simp, grind =] theorem jacobiBeta_zero (ω : ℕ → ℝ) : jacobiBeta ω 0 = 0 := by rw [jacobiBeta]

/-- Step case `jacobiBeta ω (m + 1) = √(ω m)`. -/
@[simp, grind =] theorem jacobiBeta_succ (ω : ℕ → ℝ) (m : ℕ) :
    jacobiBeta ω (m + 1) = Real.sqrt (ω m) := by rw [jacobiBeta]

/-- Every entry of `jacobiBeta ω` is nonnegative. -/
theorem jacobiBeta_nonneg (ω : ℕ → ℝ) (m : ℕ) : 0 ≤ jacobiBeta ω m := by
  cases m <;> simp [jacobiBeta_zero, jacobiBeta_succ, Real.sqrt_nonneg]

/-- The `n × n` shifted symmetric tridiagonal Jacobi matrix starting at level `k`. -/
def jacobiMatrixShift (α ω : ℕ → ℝ) (k n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Polynomial.jacobiMatrix (fun j ↦ α (k + j)) (jacobiBeta (fun r ↦ ω (k + r))) n

/-- Definitional unfolding of `ProbabilityTheory.jacobiMatrixShift`. -/
theorem jacobiMatrixShift_def (α ω : ℕ → ℝ) (k n : ℕ) : jacobiMatrixShift α ω k n =
    Polynomial.jacobiMatrix (fun j ↦ α (k + j)) (jacobiBeta (fun r ↦ ω (k + r))) n := by
  rw [jacobiMatrixShift]

/-- Every shifted Jacobi matrix `jacobiMatrixShift α ω k n` is symmetric. -/
theorem jacobiMatrixShift_isSymm (α ω : ℕ → ℝ) (k n : ℕ) : (jacobiMatrixShift α ω k n).IsSymm :=
  jacobiMatrixShift_def α ω k n ▸ Polynomial.jacobiMatrix_isSymm _ _ n

/-- Every shifted Jacobi matrix `jacobiMatrixShift α ω k n` is Hermitian over `ℝ`. -/
theorem jacobiMatrixShift_isHermitian (α ω : ℕ → ℝ) (k n : ℕ) :
    (jacobiMatrixShift α ω k n).IsHermitian :=
  jacobiMatrixShift_def α ω k n ▸ Polynomial.jacobiMatrix_isHermitian _ _ n

/-- Top-left entry `(0, 0)` of `jacobiMatrixShift α ω k (n + 1)` equals `α k`. -/
@[simp, grind =] theorem jacobiMatrixShift_succ_zero_zero (α ω : ℕ → ℝ) (k n : ℕ) :
    jacobiMatrixShift α ω k (n + 1) 0 0 = α k := by
  rw [jacobiMatrixShift_def, Polynomial.jacobiMatrix_apply_diag]; simp

/-- Top-row off-diagonal entries `(0, j.succ)` of `jacobiMatrixShift α ω k (n + 1)`. -/
theorem jacobiMatrixShift_succ_zero_succ (α ω : ℕ → ℝ) (k n : ℕ) (j : Fin n) :
    jacobiMatrixShift α ω k (n + 1) 0 j.succ =
      if (j : ℕ) = 0 then Real.sqrt (ω k) else 0 := by
  rw [jacobiMatrixShift_def]; split_ifs with hj
  · rw [Polynomial.jacobiMatrix_apply_succ_right _ _ (by simp [hj] :
      ((0 : Fin (n + 1)) : ℕ) + 1 = (j.succ : ℕ))]; simp [hj]
  · exact Polynomial.jacobiMatrix_apply_eq_zero _ _ (by simp) (by simp [hj]) (by simp)

/-- First-column off-diagonal entries `(i.succ, 0)` of `jacobiMatrixShift α ω k (n + 1)`. -/
theorem jacobiMatrixShift_succ_succ_zero (α ω : ℕ → ℝ) (k n : ℕ) (i : Fin n) :
    jacobiMatrixShift α ω k (n + 1) i.succ 0 =
      if (i : ℕ) = 0 then Real.sqrt (ω k) else 0 := by
  rw [(jacobiMatrixShift_isSymm α ω k (n + 1)).apply 0 i.succ]
  exact jacobiMatrixShift_succ_zero_succ α ω k n i

/-- **Block-shift relation**: deleting row `0` and column `0` of `jacobiMatrixShift α ω k (n + 1)`
recovers `jacobiMatrixShift α ω (k + 1) n`. -/
theorem jacobiMatrixShift_succ_succ (α ω : ℕ → ℝ) (k n : ℕ) (i j : Fin n) :
    jacobiMatrixShift α ω k (n + 1) i.succ j.succ = jacobiMatrixShift α ω (k + 1) n i j := by
  rw [jacobiMatrixShift_def, jacobiMatrixShift_def]
  by_cases hij : (i : ℕ) = (j : ℕ)
  · obtain rfl : i = j := Fin.ext hij
    rw [Polynomial.jacobiMatrix_apply_diag, Polynomial.jacobiMatrix_apply_diag]
    simp only [Fin.val_succ]; rw [show k + ((i : ℕ) + 1) = k + 1 + (i : ℕ) by omega]
  · by_cases h1 : (i : ℕ) + 1 = (j : ℕ)
    · rw [Polynomial.jacobiMatrix_apply_succ_right _ _ (by simp [h1] :
          (i.succ : ℕ) + 1 = (j.succ : ℕ)), Polynomial.jacobiMatrix_apply_succ_right _ _ h1]
      obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (j : ℕ) ≠ 0)
      simp only [Fin.val_succ, jacobiBeta_succ, hr]; rw [show k + (r + 1) = k + 1 + r by omega]
    · by_cases h2 : (j : ℕ) + 1 = (i : ℕ)
      · rw [Polynomial.jacobiMatrix_apply_succ_left _ _ (by simp [h2] :
            (j.succ : ℕ) + 1 = (i.succ : ℕ)), Polynomial.jacobiMatrix_apply_succ_left _ _ h2]
        obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (i : ℕ) ≠ 0)
        simp only [Fin.val_succ, jacobiBeta_succ, hr]; rw [show k + (r + 1) = k + 1 + r by omega]
      · rw [Polynomial.jacobiMatrix_apply_eq_zero _ _ (by simp [hij]) (by simp [h1])
            (by simp [h2]), Polynomial.jacobiMatrix_apply_eq_zero _ _ hij h1 h2]

private lemma jacobiMatrixShift_mulVec_row (α ω : ℕ → ℝ) (k₀ : ℕ) {n : ℕ}
    (u : Fin n → ℝ) (i : Fin n) :
    (jacobiMatrixShift α ω k₀ n *ᵥ u) i =
      (if hi0 : 1 ≤ (i : ℕ) then
          Real.sqrt (ω (k₀ + ((i : ℕ) - 1))) * u ⟨(i : ℕ) - 1, by omega⟩ else 0) +
        α (k₀ + i) * u i +
        (if hi1 : (i : ℕ) + 1 < n then
          Real.sqrt (ω (k₀ + i)) * u ⟨(i : ℕ) + 1, hi1⟩ else 0) := by
  rw [Matrix.mulVec, dotProduct, jacobiMatrixShift_def]
  have hsplit (l : Fin n) :
      Polynomial.jacobiMatrix (fun j ↦ α (k₀ + j))
          (jacobiBeta (fun r ↦ ω (k₀ + r))) n i l * u l =
        (if (l : ℕ) + 1 = (i : ℕ) then Real.sqrt (ω (k₀ + (l : ℕ))) * u l else 0) +
          (if l = i then α (k₀ + i) * u l else 0) +
          (if (i : ℕ) + 1 = (l : ℕ) then Real.sqrt (ω (k₀ + (i : ℕ))) * u l else 0) := by
    by_cases hl0 : (l : ℕ) = (i : ℕ)
    · obtain rfl : l = i := Fin.ext hl0; simp [Polynomial.jacobiMatrix_apply_diag]
    · have hli : l ≠ i := fun h ↦ hl0 (congrArg Fin.val h)
      by_cases hl1 : (i : ℕ) + 1 = (l : ℕ)
      · rw [Polynomial.jacobiMatrix_apply_succ_right _ _ hl1,
          ite_eq_right_iff.mpr (fun _ ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ absurd h hli),
          ite_eq_left_iff.mpr (fun h ↦ absurd hl1 h), ← hl1, jacobiBeta_succ]; ring
      · by_cases hl2 : (l : ℕ) + 1 = (i : ℕ)
        · rw [Polynomial.jacobiMatrix_apply_succ_left _ _ hl2,
            ite_eq_left_iff.mpr (fun h ↦ absurd hl2 h),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hli),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hl1), ← hl2, jacobiBeta_succ]; ring
        · rw [Polynomial.jacobiMatrix_apply_eq_zero _ _ (Ne.symm hl0) hl1 hl2,
            ite_eq_right_iff.mpr (fun h ↦ absurd h hl2),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hli),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hl1)]; ring
  simp_rw [hsplit, Finset.sum_add_distrib]; congr 2
  · by_cases hi0 : 1 ≤ (i : ℕ)
    · rw [dite_eq_left hi0, Finset.sum_eq_single ⟨(i : ℕ) - 1, by omega⟩
        (fun _ _ hne ↦ ite_eq_right_iff.mpr fun _ ↦ absurd (Fin.ext (by dsimp; omega)) hne)
        (by simp)]; simp [Nat.sub_add_cancel hi0]
    · rw [dite_eq_right hi0, Finset.sum_eq_zero]
      exact fun _ _ ↦ ite_eq_right_iff.mpr fun _ ↦ by omega
  · simp
  · by_cases hi1 : (i : ℕ) + 1 < n
    · rw [dite_eq_left hi1, Finset.sum_eq_single ⟨(i : ℕ) + 1, hi1⟩
        (fun _ _ hne ↦ ite_eq_right_iff.mpr fun hl ↦ absurd (Fin.ext hl.symm) hne) (by simp)]
      simp
    · rw [dite_eq_right hi1, Finset.sum_eq_zero]
      exact fun l _ ↦ ite_eq_right_iff.mpr fun _ ↦ by have := l.2; omega

/-- The discrete spectral measure `∑ j, (U_{0,j})² δ_{λ_j}` of `jacobiMatrixShift α ω k n`
(`1 ≤ n`), where `λ_j` are the eigenvalues and `U_{0,j}` are the first entries of an
orthonormal eigenbasis. -/
def jacobiSpectralMeasure (α ω : ℕ → ℝ) (k : ℕ) {n : ℕ} (hn : 1 ≤ n) : Measure ℝ :=
  let hT := jacobiMatrixShift_isHermitian α ω k n
  ∑ j : Fin n,
    ENNReal.ofReal ((hT.eigenvectorUnitary ⟨0, hn⟩ j) ^ 2) • Measure.dirac (hT.eigenvalues j)

private lemma jacobiSpectralMeasure_eq_sum (α ω : ℕ → ℝ) (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    jacobiSpectralMeasure α ω k hn = ∑ j : Fin n,
      ENNReal.ofReal
          (((jacobiMatrixShift_isHermitian α ω k n).eigenvectorUnitary ⟨0, hn⟩ j) ^ 2) •
        Measure.dirac ((jacobiMatrixShift_isHermitian α ω k n).eigenvalues j) := by
  rw [jacobiSpectralMeasure]

/-- Every Jacobi spectral measure `jacobiSpectralMeasure α ω k hn` is a Borel probability
measure on `ℝ`. -/
instance isProbabilityMeasure_jacobiSpectralMeasure (α ω : ℕ → ℝ) (k : ℕ) {n : ℕ}
    (hn : 1 ≤ n) : IsProbabilityMeasure (jacobiSpectralMeasure α ω k hn) := by
  constructor; set U := (jacobiMatrixShift_isHermitian α ω k n).eigenvectorUnitary
  have hsum_sq : ∑ j : Fin n, (U ⟨0, hn⟩ j) ^ 2 = 1 := by
    simpa [Matrix.mul_apply, Matrix.one_apply, sq] using congrArg
      (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M ⟨0, hn⟩ ⟨0, hn⟩) (Unitary.coe_mul_star_self U)
  rw [jacobiSpectralMeasure_eq_sum]
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _), hsum_sq, ENNReal.ofReal_one]

private lemma integrable_jacobiSpectralMeasure {E : Type*} [NormedAddCommGroup E]
    (α ω : ℕ → ℝ) (k : ℕ) {n : ℕ} (hn : 1 ≤ n) (f : ℝ → E) :
    Integrable f (jacobiSpectralMeasure α ω k hn) := by
  rw [jacobiSpectralMeasure_eq_sum]; exact integrable_finsetSum_measure.mpr fun _ _ ↦
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

private lemma integral_jacobiSpectralMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (α ω : ℕ → ℝ) (k : ℕ) {n : ℕ} (hn : 1 ≤ n) (f : ℝ → E) :
    ∫ x : ℝ, f x ∂(jacobiSpectralMeasure α ω k hn) = ∑ j : Fin n,
      (((jacobiMatrixShift_isHermitian α ω k n).eigenvectorUnitary ⟨0, hn⟩ j) ^ 2) •
        f ((jacobiMatrixShift_isHermitian α ω k n).eigenvalues j) := by
  rw [jacobiSpectralMeasure_eq_sum, integral_finsetSum_measure fun _ _ ↦
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (sq_nonneg _)]

/-- Every monomial `x ↦ x ^ m` is integrable against `jacobiSpectralMeasure α ω k hn`. -/
theorem integrable_pow_jacobiSpectralMeasure (α ω : ℕ → ℝ) (k : ℕ) {n : ℕ} (hn : 1 ≤ n)
    (m : ℕ) : Integrable (fun x : ℝ ↦ x ^ m) (jacobiSpectralMeasure α ω k hn) :=
  integrable_jacobiSpectralMeasure α ω k hn _

/-- **Spectral moment identity**: for every `m : ℕ`, the `m`-th moment of
`jacobiSpectralMeasure α ω k hn` equals `(jacobiMatrixShift α ω k n ^ m) ⟨0, hn⟩ ⟨0, hn⟩`. -/
theorem integral_pow_jacobiSpectralMeasure (α ω : ℕ → ℝ) (k : ℕ) {n : ℕ} (hn : 1 ≤ n)
    (m : ℕ) : ∫ x : ℝ, x ^ m ∂(jacobiSpectralMeasure α ω k hn) =
      (jacobiMatrixShift α ω k n ^ m) ⟨0, hn⟩ ⟨0, hn⟩ := by
  set hT := jacobiMatrixShift_isHermitian α ω k n
  let U : Matrix (Fin n) (Fin n) ℝ := hT.eigenvectorUnitary
  have hspec : jacobiMatrixShift α ω k n = U * Matrix.diagonal hT.eigenvalues * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply] using hT.spectral_theorem
  have hpow : jacobiMatrixShift α ω k n ^ m =
      U * Matrix.diagonal (fun j : Fin n ↦ hT.eigenvalues j ^ m) * star U := by
    induction m with
    | zero => simp [U]
    | succ m ih =>
        rw [pow_succ, ih, congrArg (fun M ↦
          (U * Matrix.diagonal (fun j ↦ hT.eigenvalues j ^ m) * star U) * M) hspec]
        have hdiag : Matrix.diagonal (fun j ↦ hT.eigenvalues j ^ m) *
            Matrix.diagonal hT.eigenvalues =
            Matrix.diagonal (fun j ↦ hT.eigenvalues j ^ (m + 1)) := by
          rw [Matrix.diagonal_mul_diagonal]; rfl
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (star U) U, Unitary.coe_star_mul_self hT.eigenvectorUnitary,
          Matrix.one_mul, ← Matrix.mul_assoc _ (Matrix.diagonal hT.eigenvalues), hdiag]
  rw [integral_jacobiSpectralMeasure, hpow, Matrix.mul_apply]
  simp_rw [smul_eq_mul, Matrix.mul_diagonal, Matrix.star_apply, star_trivial]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma jacobiMatrixShift_complex_resolvent_mul (α ω : ℕ → ℝ) (k n : ℕ) {z : ℂ}
    (hz : z.im ≠ 0) :
    let hT := jacobiMatrixShift_isHermitian α ω k n
    let U := (hT.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal
    let Us := (star (hT.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)).map Complex.ofReal
    let R := U * Matrix.diagonal (fun j : Fin n ↦ (z - (hT.eigenvalues j : ℂ))⁻¹) * Us
    let A := z • (1 : Matrix (Fin n) (Fin n) ℂ) - (jacobiMatrixShift α ω k n).map Complex.ofReal
    A * R = 1 ∧ R * A = 1 := by
  intro hT U Us R A
  have hspec : jacobiMatrixShift α ω k n =
      (hT.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal hT.eigenvalues *
        star (hT.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) := by
    simpa [Unitary.conjStarAlgAut_apply] using hT.spectral_theorem
  have hmap_mul (X Y : Matrix (Fin n) (Fin n) ℝ) :
      (X * Y).map Complex.ofReal = X.map Complex.ofReal * Y.map Complex.ofReal := by
    ext i j; simp [Matrix.mul_apply]
  have hUUs : U * Us = 1 := by
    ext i j; simpa [U, Us, Matrix.mul_apply, Matrix.one_apply, apply_ite Complex.ofReal] using
      congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ (M i j : ℂ))
        (Unitary.coe_mul_star_self hT.eigenvectorUnitary)
  have hUsU : Us * U = 1 := by
    ext i j; simpa [U, Us, Matrix.mul_apply, Matrix.one_apply, apply_ite Complex.ofReal] using
      congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ (M i j : ℂ))
        (Unitary.coe_star_mul_self hT.eigenvectorUnitary)
  have hT_c : (jacobiMatrixShift α ω k n).map Complex.ofReal =
      U * Matrix.diagonal (fun j ↦ (hT.eigenvalues j : ℂ)) * Us := by
    rw [congrArg (Matrix.map · Complex.ofReal) hspec, hmap_mul, hmap_mul]
    congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
  have hz_diag : z • (1 : Matrix (Fin n) (Fin n) ℂ) =
      U * Matrix.diagonal (fun _ : Fin n ↦ z) * Us := by
    rw [show Matrix.diagonal (fun _ : Fin n ↦ z) = z • (1 : Matrix (Fin n) (Fin n) ℂ) by
        ext i j; by_cases hij : i = j <;> simp [hij],
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUUs]
  have hA_diag : A = U * Matrix.diagonal (fun j ↦ z - (hT.eigenvalues j : ℂ)) * Us := by
    dsimp only [A]; rw [hz_diag, hT_c, ← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.diagonal_sub]
  have hne (j : Fin n) : z - (hT.eigenvalues j : ℂ) ≠ 0 := fun h0 ↦
    hz (by simpa using congrArg Complex.im h0)
  have hAR : A * R = 1 := by
    have hd1 : Matrix.diagonal (fun j ↦ (z - (hT.eigenvalues j : ℂ)) *
        (z - (hT.eigenvalues j : ℂ))⁻¹) = 1 := by
      rw [show (fun j ↦ (z - (hT.eigenvalues j : ℂ)) * (z - (hT.eigenvalues j : ℂ))⁻¹) =
          fun _ ↦ (1 : ℂ) from funext fun j ↦ mul_inv_cancel₀ (hne j), Matrix.diagonal_one]
    rw [hA_diag]; simp only [R, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Us U, hUsU, Matrix.one_mul, ← Matrix.mul_assoc (Matrix.diagonal _),
      Matrix.diagonal_mul_diagonal, hd1, Matrix.one_mul, hUUs]
  exact ⟨hAR, _root_.mul_eq_one_comm.mp hAR⟩

/-- **Spectral resolvent identity**: for `z ∈ ℂ \ ℝ`, `cauchyTransform` of
`jacobiSpectralMeasure α ω k hn` at `z` equals the `(0, 0)` entry of the resolvent
`(z • 1 - (jacobiMatrixShift α ω k n).map Complex.ofReal)⁻¹`. -/
theorem cauchyTransform_jacobiSpectralMeasure (α ω : ℕ → ℝ) (k : ℕ) {n : ℕ} (hn : 1 ≤ n)
    {z : ℂ} (hz : z.im ≠ 0) :
    cauchyTransform (jacobiSpectralMeasure α ω k hn) z =
      ((z • 1 - (jacobiMatrixShift α ω k n).map Complex.ofReal)⁻¹) ⟨0, hn⟩ ⟨0, hn⟩ := by
  obtain ⟨hAR, _⟩ := jacobiMatrixShift_complex_resolvent_mul α ω k n hz
  rw [Matrix.inv_eq_right_inv hAR, cauchyTransform_eq_integral, integral_jacobiSpectralMeasure,
    Matrix.mul_apply]
  simp_rw [Complex.real_smul, Complex.ofReal_pow, Matrix.mul_diagonal, Matrix.map_apply,
    Matrix.star_apply, star_trivial]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma exists_mulVec_sub_jacobiMatrixShift_eq_single (α ω : ℕ → ℝ)
    (hω : ∀ m : ℕ, 0 ≤ ω m) {z : ℂ} (hz : z.im ≠ 0) :
    ∀ (m k : ℕ), ∃ w : Fin (m + 1) → ℂ,
      (z • 1 - (jacobiMatrixShift α ω k (m + 1)).map Complex.ofReal) *ᵥ w =
        Pi.single (0 : Fin (m + 1)) (1 : ℂ) ∧ w 0 = jacobiFinite α ω k (m + 1) z
  | 0, k => by
      have hd_ne : z - (α k : ℂ) ≠ 0 := fun h0 ↦ hz (by simpa using congrArg Complex.im h0)
      refine ⟨fun _ ↦ jacobiFinite α ω k 1 z, ?_, rfl⟩
      ext i; obtain rfl : i = 0 := Fin.eq_zero i
      simp [Matrix.mulVec, dotProduct, jacobiFinite_succ, mul_inv_cancel₀ hd_ne]
  | m + 1, k => by
      obtain ⟨u, hu_eq, hu0⟩ := exists_mulVec_sub_jacobiMatrixShift_eq_single α ω hω hz m (k + 1)
      let c : ℂ := jacobiFinite α ω k (m + 2) z
      let s : ℂ := ((Real.sqrt (ω k) : ℝ) : ℂ) * c
      let w : Fin (m + 2) → ℂ := Fin.cons c (s • u)
      have hs_sq : ((Real.sqrt (ω k) : ℝ) : ℂ) * ((Real.sqrt (ω k) : ℝ) : ℂ) = (ω k : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hω k)]
      have hd_ne : z - (α k : ℂ) - (ω k : ℂ) * jacobiFinite α ω (k + 1) (m + 1) z ≠ 0 :=
        fun h0 ↦ by
          have hne := jacobiFinite_succ_ne_zero_of_im_ne_zero (α := α) hω k (m + 1) hz
          rw [jacobiFinite_succ, h0, inv_zero] at hne; exact hne rfl
      refine ⟨w, ?_, rfl⟩; ext i; refine Fin.cases ?_ ?_ i
      · simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul, Pi.single_eq_same]
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
        have hsum_tail : ∑ j : Fin (m + 1),
            ((jacobiMatrixShift α ω k (m + 2)).map Complex.ofReal) 0 j.succ * w j.succ =
            (ω k : ℂ) * jacobiFinite α ω (k + 1) (m + 1) z * c := by
          rw [Finset.sum_eq_single (0 : Fin (m + 1)) (fun j _ hj_ne ↦ by
              have hj0 := jacobiMatrixShift_succ_zero_succ α ω k (m + 1) j
              simp only [show (j : ℕ) ≠ 0 from fun h ↦ hj_ne (Fin.ext h), ↓reduceIte] at hj0
              simp [Matrix.map_apply, hj0])
            (fun h0 ↦ absurd (Finset.mem_univ (0 : Fin (m + 1))) h0)]
          have hj0 := jacobiMatrixShift_succ_zero_succ α ω k (m + 1) 0
          simp only [Fin.val_zero, ↓reduceIte] at hj0
          have hws : w (0 : Fin (m + 1)).succ = s * u 0 := rfl
          simp only [Matrix.map_apply, hj0, hws, s, hu0]
          linear_combination (jacobiFinite α ω (k + 1) (m + 1) z * c) * hs_sq
        simp only [Matrix.map_apply, jacobiMatrixShift_succ_zero_zero] at hsum_tail ⊢
        rw [show w 0 = c from rfl, hsum_tail,
          show c = (z - (α k : ℂ) - (ω k : ℂ) * jacobiFinite α ω (k + 1) (m + 1) z)⁻¹ from
            jacobiFinite_succ α ω k (m + 1) z]
        linear_combination mul_inv_cancel₀ hd_ne
      · intro r
        rw [show (Pi.single (0 : Fin (m + 2)) (1 : ℂ) : Fin (m + 2) → ℂ) r.succ = 0 by
            simp [Fin.succ_ne_zero], Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
        have hws (l : Fin (m + 1)) : w l.succ = s * u l := rfl
        have hfirst : ((jacobiMatrixShift α ω k (m + 2)).map Complex.ofReal) r.succ 0 * w 0 =
            s * ((Pi.single (0 : Fin (m + 1)) (1 : ℂ) : Fin (m + 1) → ℂ) r) := by
          rw [Matrix.map_apply, jacobiMatrixShift_succ_succ_zero]
          by_cases hr : (r : ℕ) = 0
          · obtain rfl : r = 0 := Fin.ext hr; simp [w, s]
          · simp [hr, show r ≠ 0 from fun h ↦ hr (congrArg Fin.val h)]
        have hrest : ∑ l : Fin (m + 1),
            ((jacobiMatrixShift α ω k (m + 2)).map Complex.ofReal) r.succ l.succ * w l.succ =
            s * ∑ l : Fin (m + 1),
              ((jacobiMatrixShift α ω (k + 1) (m + 1)).map Complex.ofReal) r l * u l := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by
            rw [Matrix.map_apply, Matrix.map_apply, jacobiMatrixShift_succ_succ, hws l]; ring
        have hrow := congrFun hu_eq r
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hrow
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] at hrow
        rw [hws r, hfirst, hrest]; linear_combination s * hrow

/-- **Resolvent–continued fraction identity**: for `∀ m, 0 ≤ ω m`, `1 ≤ n`, and `z ∈ ℂ \ ℝ`,
`((z • 1 - (jacobiMatrixShift α ω k n).map Complex.ofReal)⁻¹) ⟨0, hn⟩ ⟨0, hn⟩ =
jacobiFinite α ω k n z`. -/
theorem resolvent_jacobiMatrixShift_eq_jacobiFinite {α ω : ℕ → ℝ} (hω : ∀ m : ℕ, 0 ≤ ω m)
    (k : ℕ) {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : z.im ≠ 0) :
    ((z • 1 - (jacobiMatrixShift α ω k n).map Complex.ofReal)⁻¹) ⟨0, hn⟩ ⟨0, hn⟩ =
      jacobiFinite α ω k n z := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨w, hw_eq, hw0⟩ := exists_mulVec_sub_jacobiMatrixShift_eq_single α ω hω hz m k
  obtain ⟨hAR, hRA⟩ := jacobiMatrixShift_complex_resolvent_mul α ω k (m + 1) hz
  set A := z • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) -
    (jacobiMatrixShift α ω k (m + 1)).map Complex.ofReal
  have hw_sol : w = A⁻¹ *ᵥ Pi.single (0 : Fin (m + 1)) (1 : ℂ) := by
    rw [Matrix.inv_eq_right_inv hAR]
    calc w = (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) *ᵥ w := (Matrix.one_mulVec w).symm
      _ = (_ * A) *ᵥ w := by rw [hRA]
      _ = _ *ᵥ (A *ᵥ w) := (Matrix.mulVec_mulVec w _ A).symm
      _ = _ *ᵥ Pi.single (0 : Fin (m + 1)) (1 : ℂ) := by rw [hw_eq]
  have hcol := congrFun hw_sol 0; rw [Matrix.mulVec_single_one, Matrix.col_apply] at hcol
  exact (show A⁻¹ ⟨0, hn⟩ ⟨0, hn⟩ = w 0 from hcol.symm).trans hw0

/-- **Spectral Cauchy transform–continued fraction identity**: for `∀ m, 0 ≤ ω m`, `1 ≤ n`, and
`z ∈ ℂ \ ℝ`, `cauchyTransform (jacobiSpectralMeasure α ω k hn) z = jacobiFinite α ω k n z`. -/
theorem cauchyTransform_jacobiSpectralMeasure_eq_jacobiFinite {α ω : ℕ → ℝ}
    (hω : ∀ m : ℕ, 0 ≤ ω m) (k : ℕ) {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : z.im ≠ 0) :
    cauchyTransform (jacobiSpectralMeasure α ω k hn) z = jacobiFinite α ω k n z :=
  (cauchyTransform_jacobiSpectralMeasure α ω k hn hz).trans
    (resolvent_jacobiMatrixShift_eq_jacobiFinite hω k hn hz)

private lemma orthogSqNorm_pos_of_le_pos {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ) {k n : ℕ} (hkn : k ≤ n)
    (hn : 0 < orthogSqNorm μ n) : 0 < orthogSqNorm μ k := by
  by_contra hle; exact hn.ne' (orthogSqNorm_eq_zero_of_le hmom hkn
    (le_antisymm (not_lt.mp hle) (orthogSqNorm_nonneg μ k)))

private lemma integrable_pow_mul_eval {μ : Measure ℝ}
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ) (m : ℕ) (P : ℝ[X]) :
    Integrable (fun x : ℝ ↦ x ^ m * P.eval x) μ := by
  have hfn : (fun x : ℝ ↦ x ^ m * P.eval x) =
      fun x : ℝ ↦ ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * x ^ (m + i) := by
    ext x; rw [P.eval_eq_sum_range, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [pow_add]; ring
  rw [hfn]; exact integrable_finsetSum _ fun i _ ↦ (hmom (m + i)).const_mul _

private lemma integrable_eval_mul_poly {μ : Measure ℝ}
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ) (P Q : ℝ[X]) :
    Integrable (fun x : ℝ ↦ P.eval x * Q.eval x) μ :=
  (integrable_pow_mul_eval hmom 0 (P * Q)).congr (Eventually.of_forall fun x ↦ by simp)

/-- Base moment vector of `measureOrthonormPoly μ`: `∫ p_k(x) dμ = δ_{k,0}`. -/
theorem orthonormMomentVec_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ) {n : ℕ} (hn : 1 ≤ n) :
    (fun k : Fin n ↦ ∫ x : ℝ, (measureOrthonormPoly μ k).eval x ∂μ) =
      Pi.single (⟨0, hn⟩ : Fin n) (1 : ℝ) := by
  ext k; by_cases hk : (k : ℕ) = 0
  · obtain rfl : k = ⟨0, hn⟩ := Fin.ext hk; simp [measureOrthonormPoly_zero]
  · rw [Pi.single_eq_of_ne (fun h ↦ hk (congrArg Fin.val h)), measureOrthonormPoly_def]
    have hfn : (fun x : ℝ ↦ (C (Real.sqrt (orthogSqNorm μ k))⁻¹ *
          measureOrthogPoly μ k).eval x) =
        fun x : ℝ ↦ (Real.sqrt (orthogSqNorm μ k))⁻¹ *
          ((1 : ℝ[X]).eval x * (measureOrthogPoly μ k).eval x) := by ext x; simp
    rw [hfn, integral_const_mul, integral_eval_mul_measureOrthogPoly_of_natDegree_lt hmom
      (Nat.pos_of_ne_zero hk) (by simp only [natDegree_one]; exact Nat.pos_of_ne_zero hk), mul_zero]

/-- **Three-term recurrence on orthonormal moment vectors**: for `m < n`,
`v (m + 1) = jacobiMatrixShift (jacobiAlpha μ) (jacobiOmega μ) 0 n *ᵥ v m` where
`v m k = ∫ x, x ^ m * (measureOrthonormPoly μ k).eval x ∂μ`. -/
theorem orthonormMomentVec_mulVec_eq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ) {n : ℕ} (hn : 1 ≤ n)
    (hpos : 0 < orthogSqNorm μ n) {m : ℕ} (hm : m < n) :
    (fun k : Fin n ↦ ∫ x : ℝ, x ^ (m + 1) * (measureOrthonormPoly μ k).eval x ∂μ) =
      jacobiMatrixShift (jacobiAlpha μ) (jacobiOmega μ) 0 n *ᵥ
        (fun k : Fin n ↦ ∫ x : ℝ, x ^ m * (measureOrthonormPoly μ k).eval x ∂μ) := by
  ext i; rw [jacobiMatrixShift_mulVec_row]; simp only [zero_add]
  have hint (j : ℕ) := integrable_pow_mul_eval hmom m (measureOrthonormPoly μ j)
  have hbdry (k : ℕ) (hk : 0 < k) (hmk : m < k) :
      ∫ x : ℝ, x ^ m * (measureOrthonormPoly μ k).eval x ∂μ = 0 := by
    rw [measureOrthonormPoly_def]
    have hfn : (fun x : ℝ ↦ x ^ m * (C (Real.sqrt (orthogSqNorm μ k))⁻¹ *
          measureOrthogPoly μ k).eval x) =
        fun x : ℝ ↦ (Real.sqrt (orthogSqNorm μ k))⁻¹ *
          ((X ^ m : ℝ[X]).eval x * (measureOrthogPoly μ k).eval x) := by
      ext x; simp [eval_mul, eval_C, eval_pow, eval_X]; ring
    rw [hfn, integral_const_mul,
      integral_eval_mul_measureOrthogPoly_of_natDegree_lt hmom hk (by simp [hmk]), mul_zero]
  by_cases hi0 : 1 ≤ (i : ℕ)
  · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' hi0
    have hrec := X_mul_measureOrthonormPoly_succ hmom r
      (orthogSqNorm_pos_of_le_pos hmom (by omega) hpos)
    have hsplit : (fun x : ℝ ↦ x ^ (m + 1) * (measureOrthonormPoly μ i).eval x) =
        fun x : ℝ ↦
          (Real.sqrt (jacobiOmega μ r) * (x ^ m * (measureOrthonormPoly μ r).eval x) +
            jacobiAlpha μ (r + 1) * (x ^ m * (measureOrthonormPoly μ (r + 1)).eval x)) +
          Real.sqrt (jacobiOmega μ (r + 1)) *
            (x ^ m * (measureOrthonormPoly μ (r + 2)).eval x) := by
      ext x; have hx := congrArg (Polynomial.eval x) hrec
      simp only [eval_mul, eval_X, eval_add, eval_C] at hx
      rw [hr, show x ^ (m + 1) * (measureOrthonormPoly μ (r + 1)).eval x =
        x ^ m * (x * (measureOrthonormPoly μ (r + 1)).eval x) by rw [pow_succ]; ring, hx]; ring
    have hint12 : Integrable (fun x : ℝ ↦
        Real.sqrt (jacobiOmega μ r) * (x ^ m * (measureOrthonormPoly μ r).eval x) +
          jacobiAlpha μ (r + 1) * (x ^ m * (measureOrthonormPoly μ (r + 1)).eval x)) μ :=
      ((hint r).const_mul _).add ((hint (r + 1)).const_mul _)
    rw [hsplit, integral_add hint12 ((hint (r + 2)).const_mul _),
      integral_add ((hint r).const_mul _) ((hint (r + 1)).const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, dite_eq_left hi0]
    simp only [hr, add_tsub_cancel_right]
    by_cases hi1 : (i : ℕ) + 1 < n
    · rw [dite_eq_left (by omega : r + 1 + 1 < n)]
    · rw [dite_eq_right (by omega : ¬ r + 1 + 1 < n), hbdry (r + 2) (by omega) (by omega),
        mul_zero, add_zero]
  · have hi_z : (i : ℕ) = 0 := by omega
    rw [dite_eq_right hi0, zero_add, hi_z]
    have hrec := X_mul_measureOrthonormPoly_zero (orthogSqNorm_pos_of_le_pos hmom hn hpos)
    have hsplit : (fun x : ℝ ↦ x ^ (m + 1) * (measureOrthonormPoly μ 0).eval x) =
        fun x : ℝ ↦ jacobiAlpha μ 0 * (x ^ m * (measureOrthonormPoly μ 0).eval x) +
          Real.sqrt (jacobiOmega μ 0) * (x ^ m * (measureOrthonormPoly μ 1).eval x) := by
      ext x; have hx := congrArg (Polynomial.eval x) hrec
      simp only [eval_mul, eval_X, eval_add, eval_C] at hx
      rw [show x ^ (m + 1) * (measureOrthonormPoly μ 0).eval x =
        x ^ m * (x * (measureOrthonormPoly μ 0).eval x) by rw [pow_succ]; ring, hx]; ring
    rw [hsplit, integral_add ((hint 0).const_mul _) ((hint 1).const_mul _),
      integral_const_mul, integral_const_mul]
    by_cases hi1 : 0 + 1 < n
    · rw [dite_eq_left hi1]
    · rw [dite_eq_right hi1, hbdry 1 zero_lt_one (by omega), mul_zero, add_zero]

private lemma pow_jacobiMatrixShift_mulVec_single {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ) {n : ℕ} (hn : 1 ≤ n)
    (hpos : 0 < orthogSqNorm μ n) {m : ℕ} (hm : m ≤ n) :
    (jacobiMatrixShift (jacobiAlpha μ) (jacobiOmega μ) 0 n ^ m) *ᵥ
        Pi.single (⟨0, hn⟩ : Fin n) (1 : ℝ) =
      fun k : Fin n ↦ ∫ x : ℝ, x ^ m * (measureOrthonormPoly μ k).eval x ∂μ := by
  induction m with
  | zero =>
      simp only [pow_zero, Matrix.one_mulVec, one_mul]
      exact (orthonormMomentVec_zero hmom hn).symm
  | succ m ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih (Nat.le_of_succ_le hm)]
      exact (orthonormMomentVec_mulVec_eq hmom hn hpos hm).symm

private lemma eq_sum_orthonormPoly_of_natDegree_lt {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ) {n : ℕ} (hn : 1 ≤ n)
    (hpos : 0 < orthogSqNorm μ n) {q : ℝ[X]} (hq : q.natDegree < n) :
    q = ∑ k : Fin n, (∫ x : ℝ, q.eval x * (measureOrthonormPoly μ k).eval x ∂μ) •
      measureOrthonormPoly μ k := by
  let c : Fin n → ℝ := fun k ↦ ∫ x : ℝ, q.eval x * (measureOrthonormPoly μ k).eval x ∂μ
  let r : ℝ[X] := q - ∑ k : Fin n, c k • measureOrthonormPoly μ k
  have hk_pos (k : Fin n) : 0 < orthogSqNorm μ k := orthogSqNorm_pos_of_le_pos hmom k.2.le hpos
  have hp_deg (k : Fin n) : (measureOrthonormPoly μ k).natDegree = k := by
    rw [measureOrthonormPoly_def,
      natDegree_C_mul (inv_ne_zero (Real.sqrt_pos.mpr (hk_pos k)).ne'),
      natDegree_measureOrthogPoly]
  have hsum_deg : (∑ k : Fin n, c k • measureOrthonormPoly μ k).natDegree ≤ n - 1 :=
    Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ fun k _ ↦
      (natDegree_smul_le _ _).trans (by rw [hp_deg k]; have := k.2; omega)
  have hr_deg : r.natDegree < n := (natDegree_sub_le _ _).trans_lt (max_lt hq (by omega))
  have hr_orth (j : Fin n) : ∫ x : ℝ, r.eval x * (measureOrthonormPoly μ j).eval x ∂μ = 0 := by
    have hsplit : (fun x : ℝ ↦ r.eval x * (measureOrthonormPoly μ j).eval x) =
        fun x : ℝ ↦ q.eval x * (measureOrthonormPoly μ j).eval x -
          ∑ k : Fin n, c k * ((measureOrthonormPoly μ k).eval x *
            (measureOrthonormPoly μ j).eval x) := by
      ext x; simp only [r, eval_sub, Polynomial.eval_finsetSum, eval_smul, smul_eq_mul]
      rw [sub_mul, Finset.sum_mul]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsplit, integral_sub (integrable_eval_mul_poly hmom _ _)
        (integrable_finsetSum _ fun _ _ ↦ (integrable_eval_mul_poly hmom _ _).const_mul _),
      integral_finsetSum _ fun _ _ ↦ (integrable_eval_mul_poly hmom _ _).const_mul _]
    simp_rw [integral_const_mul]
    rw [Finset.sum_eq_single j (fun k _ hkj ↦ by
        rw [integral_measureOrthonormPoly_mul_of_ne hmom (fun h ↦ hkj (Fin.ext h)), mul_zero])
      (fun h ↦ absurd (Finset.mem_univ j) h),
      show ∫ x : ℝ, (measureOrthonormPoly μ j).eval x * (measureOrthonormPoly μ j).eval x ∂μ = 1
        by simpa only [sq] using integral_measureOrthonormPoly_sq hmom (hk_pos j),
      mul_one, sub_self]
  suffices hr0 : r = 0 by exact sub_eq_zero.mp hr0
  by_contra hr_ne; set d := r.natDegree
  have hd_pos_norm : 0 < orthogSqNorm μ d := orthogSqNorm_pos_of_le_pos hmom hr_deg.le hpos
  have hP_eq : ∫ x : ℝ, r.eval x * (measureOrthogPoly μ d).eval x ∂μ = 0 := by
    have hs : Real.sqrt (orthogSqNorm μ d) ≠ 0 := (Real.sqrt_pos.mpr hd_pos_norm).ne'
    have hfn : (fun x : ℝ ↦ r.eval x * (measureOrthogPoly μ d).eval x) =
        fun x : ℝ ↦ Real.sqrt (orthogSqNorm μ d) *
          (r.eval x * (measureOrthonormPoly μ (⟨d, hr_deg⟩ : Fin n)).eval x) := by
      ext x; rw [measureOrthonormPoly_def, eval_mul, eval_C]; field_simp [hs]
    rw [hfn, integral_const_mul, hr_orth ⟨d, hr_deg⟩, mul_zero]
  let r' : ℝ[X] := r - C r.leadingCoeff * measureOrthogPoly μ d
  have hr'_int : ∫ x : ℝ, r'.eval x * (measureOrthogPoly μ d).eval x ∂μ = 0 := by
    by_cases hd0 : d = 0
    · have hr'0 : r' = 0 := by
        dsimp only [r']; rw [hd0, measureOrthogPoly_zero, mul_one, leadingCoeff,
          show r.natDegree = 0 from hd0, ← Polynomial.eq_C_of_natDegree_eq_zero hd0, sub_self]
      simp [hr'0]
    · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
      have hr'_deg : r'.natDegree < d := by
        by_cases h0 : r' = 0
        · simp [h0, hd_pos]
        refine lt_of_le_of_ne ((natDegree_sub_le _ _).trans (max_le le_rfl
          ((natDegree_C_mul_le _ _).trans (natDegree_measureOrthogPoly μ d).le))) fun heq ↦ ?_
        have h1 : (measureOrthogPoly μ d).coeff d = 1 := by
          conv_lhs => arg 2; rw [← natDegree_measureOrthogPoly μ d]
          exact (monic_measureOrthogPoly μ d).leadingCoeff
        exact leadingCoeff_ne_zero.mpr h0 (by
          rw [leadingCoeff, heq]; dsimp only [r']
          rw [coeff_sub, coeff_C_mul, h1, mul_one, ← leadingCoeff, sub_self])
      exact integral_eval_mul_measureOrthogPoly_of_natDegree_lt hmom hd_pos hr'_deg
  have hdecomp : ∫ x : ℝ, r.eval x * (measureOrthogPoly μ d).eval x ∂μ =
      r.leadingCoeff * orthogSqNorm μ d := by
    have hfn : (fun x : ℝ ↦ r.eval x * (measureOrthogPoly μ d).eval x) =
        fun x : ℝ ↦ r'.eval x * (measureOrthogPoly μ d).eval x +
          r.leadingCoeff * ((measureOrthogPoly μ d).eval x) ^ 2 := by
      ext x; dsimp only [r']; simp only [eval_sub, eval_mul, eval_C]; ring
    rw [hfn, integral_add (integrable_eval_mul_poly hmom _ _)
        (by simpa only [sq] using (integrable_eval_mul_poly hmom _ _).const_mul r.leadingCoeff),
      hr'_int, zero_add, integral_const_mul, ← orthogSqNorm_def]
  rw [hP_eq] at hdecomp
  have hlc0 := (mul_eq_zero.mp hdecomp.symm).resolve_right hd_pos_norm.ne'
  exact hr_ne (leadingCoeff_eq_zero.mp hlc0)

/-- **Gauss quadrature matrix-moment matching**: for `1 ≤ n` and `0 < orthogSqNorm μ n`, the
`(0, 0)` entry of `jacobiMatrixShift (jacobiAlpha μ) (jacobiOmega μ) 0 n ^ m` equals
`∫ x, x ^ m ∂μ` for every `m ≤ 2 * n - 1`. -/
theorem pow_jacobiMatrixShift_apply_zero_eq_integral_pow {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ)
    {n : ℕ} (hn : 1 ≤ n) (hpos : 0 < orthogSqNorm μ n) {m : ℕ} (hm : m ≤ 2 * n - 1) :
    (jacobiMatrixShift (jacobiAlpha μ) (jacobiOmega μ) 0 n ^ m) ⟨0, hn⟩ ⟨0, hn⟩ =
      ∫ x : ℝ, x ^ m ∂μ := by
  obtain ⟨a, b, ha, hb, rfl⟩ : ∃ a b : ℕ, a ≤ n ∧ b < n ∧ a + b = m :=
    if hmn : m < n then ⟨m, 0, hmn.le, hn, add_zero m⟩ else ⟨n, m - n, le_rfl, by omega, by omega⟩
  let T := jacobiMatrixShift (jacobiAlpha μ) (jacobiOmega μ) 0 n
  let e₀ : Fin n → ℝ := Pi.single (⟨0, hn⟩ : Fin n) (1 : ℝ)
  let v : ℕ → Fin n → ℝ := fun r k ↦ ∫ x : ℝ, x ^ r * (measureOrthonormPoly μ k).eval x ∂μ
  have hTa_symm : (T ^ a)ᵀ = T ^ a := by
    rw [Matrix.transpose_pow, (jacobiMatrixShift_isSymm (jacobiAlpha μ) (jacobiOmega μ) 0 n).eq]
  have hdot : (T ^ (a + b)) ⟨0, hn⟩ ⟨0, hn⟩ = dotProduct (v a) (v b) := by
    have h0 : (T ^ (a + b)) ⟨0, hn⟩ ⟨0, hn⟩ = dotProduct e₀ ((T ^ (a + b)) *ᵥ e₀) := by
      simp [e₀, dotProduct, Pi.single_apply, Matrix.mulVec]
    rw [h0, pow_add, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      hTa_symm, pow_jacobiMatrixShift_mulVec_single hmom hn hpos ha,
      pow_jacobiMatrixShift_mulVec_single hmom hn hpos hb.le]
  have hXb := eq_sum_orthonormPoly_of_natDegree_lt hmom hn hpos (q := X ^ b) (by simp [hb])
  have hint_exp : ∫ x : ℝ, x ^ (a + b) ∂μ = dotProduct (v a) (v b) := by
    have hfn : (fun x : ℝ ↦ x ^ (a + b)) =
        fun x : ℝ ↦ ∑ k : Fin n, v b k * (x ^ a * (measureOrthonormPoly μ k).eval x) := by
      ext x; have hx := congrArg (Polynomial.eval x) hXb
      simp only [eval_pow, eval_X, Polynomial.eval_finsetSum, eval_smul, smul_eq_mul] at hx
      rw [pow_add, hx, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hfn, integral_finsetSum _ fun _ _ ↦ (integrable_pow_mul_eval hmom a _).const_mul _]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [v]; rw [integral_const_mul, mul_comm]
  exact hdot.trans hint_exp.symm

/-- **Gauss quadrature moment matching**: for `1 ≤ n` and `0 < orthogSqNorm μ n`,
`jacobiSpectralMeasure (jacobiAlpha μ) (jacobiOmega μ) 0 hn` agrees with `μ` on every monomial
`x ^ m` for `m ≤ 2 * n - 1`. -/
theorem integral_pow_jacobiSpectralMeasure_eq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ) {n : ℕ} (hn : 1 ≤ n)
    (hpos : 0 < orthogSqNorm μ n) {m : ℕ} (hm : m ≤ 2 * n - 1) :
    ∫ x : ℝ, x ^ m ∂(jacobiSpectralMeasure (jacobiAlpha μ) (jacobiOmega μ) 0 hn) =
      ∫ x : ℝ, x ^ m ∂μ :=
  (integral_pow_jacobiSpectralMeasure (jacobiAlpha μ) (jacobiOmega μ) 0 hn m).trans
    (pow_jacobiMatrixShift_apply_zero_eq_integral_pow hmom hn hpos hm)

/-- **Markov's Theorem**: for any moment-determinate Borel probability measure `μ` on `ℝ` and any
`ξ ∈ ℂ \ ℝ`, `jacobiFinite (jacobiAlpha μ) (jacobiOmega μ) 0 n ξ` converges to
`cauchyTransform μ ξ` as `n → ∞`. -/
theorem tendsto_jacobiFinite_cauchyTransform_of_isMomentDeterminate {μ : Measure ℝ}
    [hμ : IsProbabilityMeasure μ] (hdet : IsMomentDeterminate ⟨μ, hμ⟩)
    {ξ : ℂ} (hξ : ξ.im ≠ 0) :
    Tendsto (fun n : ℕ ↦ jacobiFinite (jacobiAlpha μ) (jacobiOmega μ) 0 n ξ)
      atTop (𝓝 (cauchyTransform μ ξ)) := by
  rcases Set.finite_or_infinite μ.support with hfin | hinf
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop μ.support.ncard] with n hn
    exact (jacobiFinite_zero_eq_cauchyTransform_of_finite_support hfin hn hξ).symm
  · have hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ := hdet.integrable_pow
    let νs : ℕ → ProbabilityMeasure ℝ := fun n ↦
      ⟨jacobiSpectralMeasure (jacobiAlpha μ) (jacobiOmega μ) 0 (Nat.succ_pos n), inferInstance⟩
    have hν_int (k : ℕ) : ∀ᶠ n in atTop, Integrable (fun x : ℝ ↦ x ^ k) (νs n : Measure ℝ) :=
      Eventually.of_forall fun n ↦
        integrable_pow_jacobiSpectralMeasure (jacobiAlpha μ) (jacobiOmega μ) 0 (Nat.succ_pos n) k
    have hν_mom (k : ℕ) :
        Tendsto (fun n ↦ ∫ x : ℝ, x ^ k ∂(νs n : Measure ℝ)) atTop (𝓝 (∫ x : ℝ, x ^ k ∂μ)) := by
      refine tendsto_const_nhds.congr' ?_; filter_upwards [eventually_ge_atTop k] with n hn
      exact (integral_pow_jacobiSpectralMeasure_eq hmom (Nat.succ_pos n)
        (orthogSqNorm_pos_of_infinite_support hmom hinf (n + 1))
        (by omega : k ≤ 2 * (n + 1) - 1)).symm
    have hweak := tendsto_of_tendsto_integral_pow_of_isMomentDeterminate hdet hν_int hν_mom
    have hG : Tendsto (fun n ↦ cauchyTransform (νs n : Measure ℝ) ξ) atTop
        (𝓝 (cauchyTransform μ ξ)) := by
      simpa only [cauchyTransform_def, ProbabilityMeasure.coe_mk] using
        (MeasureTheory.ProbabilityMeasure.tendsto_resolventTransform_of_tendsto hweak hξ).neg
    have hG_eq : (fun n : ℕ ↦ cauchyTransform (νs n : Measure ℝ) ξ) =
        fun n : ℕ ↦ jacobiFinite (jacobiAlpha μ) (jacobiOmega μ) 0 (n + 1) ξ := funext fun n ↦
      cauchyTransform_jacobiSpectralMeasure_eq_jacobiFinite (jacobiOmega_nonneg μ) 0
        (Nat.succ_pos n) hξ
    exact (tendsto_add_atTop_iff_nat 1).mp (hG_eq ▸ hG)

/-- Witness: the `1`-point Jacobi spectral measure of `Measure.dirac a` is `Measure.dirac a`. -/
theorem jacobiSpectralMeasure_dirac_one (a : ℝ) :
    jacobiSpectralMeasure (jacobiAlpha (Measure.dirac a)) (jacobiOmega (Measure.dirac a)) 0
        (le_rfl : 1 ≤ 1) = Measure.dirac a := by
  refine Measure.ext_of_cauchyTransform fun z hz ↦ ?_
  rw [cauchyTransform_jacobiSpectralMeasure_eq_jacobiFinite
      (jacobiOmega_nonneg _) 0 le_rfl hz.ne', jacobiFinite_dirac_one, cauchyTransform_dirac]

/-- Witness: the `2`-point Jacobi spectral measure of `symBernoulli` recovers `symBernoulli`. -/
theorem jacobiSpectralMeasure_symBernoulli_two :
    jacobiSpectralMeasure (jacobiAlpha symBernoulli) (jacobiOmega symBernoulli) 0
        (Nat.le_succ 1) = symBernoulli := by
  refine Measure.ext_of_cauchyTransform fun z hz ↦ ?_
  have hfin : symBernoulli.support.Finite := by
    rw [support_symBernoulli]; exact (Set.finite_singleton (1 : ℝ)).insert (-1)
  have hcard : symBernoulli.support.ncard ≤ 2 := by
    rw [support_symBernoulli, Set.ncard_pair (by norm_num)]
  rw [cauchyTransform_jacobiSpectralMeasure_eq_jacobiFinite (jacobiOmega_nonneg _) 0
      (Nat.le_succ 1) hz.ne',
    jacobiFinite_zero_eq_cauchyTransform_of_finite_support hfin hcard hz.ne']

/-- Witness: explicit Cauchy transform of the `2`-point Jacobi spectral measure of
`symBernoulli`. -/
theorem cauchyTransform_jacobiSpectralMeasure_symBernoulli_two {z : ℂ} (hz : z.im ≠ 0) :
    cauchyTransform (jacobiSpectralMeasure (jacobiAlpha symBernoulli)
        (jacobiOmega symBernoulli) 0 (Nat.le_succ 1)) z = z / (z ^ 2 - 1) := by
  rw [cauchyTransform_jacobiSpectralMeasure_eq_jacobiFinite (jacobiOmega_nonneg _) 0
      (Nat.le_succ 1) hz, jacobiFinite_symBernoulli_two hz]

/-- Witness: Markov's theorem applied to `Measure.dirac 0`. -/
theorem tendsto_jacobiFinite_cauchyTransform_dirac_zero {ξ : ℂ} (hξ : ξ.im ≠ 0) :
    Tendsto (fun n : ℕ ↦ jacobiFinite (jacobiAlpha (Measure.dirac (0 : ℝ)))
        (jacobiOmega (Measure.dirac (0 : ℝ))) 0 n ξ)
      atTop (𝓝 (cauchyTransform (Measure.dirac (0 : ℝ)) ξ)) :=
  tendsto_jacobiFinite_cauchyTransform_of_isMomentDeterminate isMomentDeterminate_dirac_zero hξ

end ProbabilityTheory

end
