module

public import PaperLib.Analysis.Matrix.HolomorphicMatrix.Basic
public import PaperLib.Analysis.Matrix.EntireCalculus
public import PaperLib.Analysis.Matrix.SchurExponential
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.LinearAlgebra.Matrix.SuperdiagonalShift

/-!
# Matrix Gamma, Reciprocal Gamma, and Pochhammer Functions

This module develops the matrix Pochhammer symbol `Matrix.pochhammer`, the entire reciprocal
gamma matrix function `Matrix.invGamma`, and the matrix gamma function `Matrix.gamma` for finite
square complex matrices `A : Matrix ι ι ℂ`. For the improper integral representation and the
Jódar–Cortés limit formula, see `PaperLib.Analysis.Matrix.MatrixGammaLimit`; for the matrix
beta function, see `PaperLib.Analysis.Matrix.MatrixBeta`.

## Main declarations

* `Matrix.entireEval_eq_analyticCalc`: agreement of power-series functional calculus
  `Matrix.entireEval` and Riesz–Dunford calculus `PaperLib.Matrix.analyticCalc` for every
  entire scalar function.
* `Matrix.pochhammer`, `Matrix.pochhammer_eq_prod`, `Matrix.pochhammer_isUnit_det`: matrix
  ascending Pochhammer symbol $(A)_n = A(A + I)\cdots(A + (n-1)I)$.
* `Matrix.invGamma`, `Matrix.invGamma_eq_mul_invGamma_add_one`,
  `Matrix.invGamma_eq_pochhammer_mul`: entire reciprocal gamma matrix function $\Gamma^{-1}(A)$
  satisfying $\Gamma^{-1}(A) = (A)_n \Gamma^{-1}(A + nI)$ unconditionally.
* `Matrix.gamma`, `Matrix.gamma_mul_invGamma`, `Matrix.pochhammer_eq_invGamma_mul_gamma`,
  `Matrix.integrableOn_gamma_integrand`: matrix gamma function $\Gamma(A)$, algebraic identities,
  and integrability of the improper gamma integrand $t \mapsto e^{-t} t^{A - I}$ on $(0, \infty)$.
* `Matrix.matrixGammaJordanWitness`: non-normal positive-stable `Fin 2` Jordan block witness.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Interval Matrix Matrix.Norms.L2Operator Polynomial

namespace Matrix

open PaperLib.Matrix

/-! ### 1. Bridge Between Power-Series and Riesz–Dunford Calculi -/

section EntireBridge

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma spectrum_subset_ball (A : Matrix ι ι ℂ) :
    ∃ R : ℝ, 0 < R ∧ spectrum ℂ A ⊆ Metric.ball (0 : ℂ) R := by
  let S : Finset ℂ := (Matrix.finite_spectrum A).toFinset
  let r : NNReal := S.sup (fun z : ℂ ↦ ‖z‖₊)
  refine ⟨1 + (r : ℝ), by positivity, fun z hz ↦ ?_⟩
  rw [Metric.mem_ball, dist_zero_right]
  have hzS : z ∈ S := (Matrix.finite_spectrum A).mem_toFinset.mpr hz
  have hle : ‖z‖ ≤ (r : ℝ) := NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun w : ℂ ↦ ‖w‖₊) hzS)
  linarith

/-- For every entire function `f : ℂ → ℂ` and square complex matrix `A : Matrix ι ι ℂ`, the
power-series functional calculus `Matrix.entireEval f A` agrees with the Riesz–Dunford functional
calculus `PaperLib.Matrix.analyticCalc f A`. -/
theorem entireEval_eq_analyticCalc {f : ℂ → ℂ} (hf : Differentiable ℂ f) (A : Matrix ι ι ℂ) :
    entireEval f A = analyticCalc f A := by
  obtain ⟨R, _, hMR⟩ := spectrum_subset_ball A
  exact (hasSum_entireEval hf A).unique
    (analyticCalc_hasSum_pow hMR fun z _ ↦ hf.hasSum_entireCoeff z)

end EntireBridge

/-! ### 2. Matrix Pochhammer Symbol -/

section Pochhammer

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix ascending Pochhammer symbol
$(A)_n = \prod_{k=0}^{n-1} (A + k I)$, defined via `Polynomial.aeval A (ascPochhammer ℂ n)`. -/
def pochhammer (A : Matrix ι ι ℂ) (n : ℕ) : Matrix ι ι ℂ :=
  Polynomial.aeval A (ascPochhammer ℂ n)

/-- Definitional unfolding of `Matrix.pochhammer`. -/
theorem pochhammer_def (A : Matrix ι ι ℂ) (n : ℕ) :
    pochhammer A n = Polynomial.aeval A (ascPochhammer ℂ n) := by
  rw [pochhammer]

/-- At `n = 0`, `Matrix.pochhammer A 0 = 1`. -/
@[simp]
theorem pochhammer_zero (A : Matrix ι ι ℂ) : pochhammer A 0 = 1 := by
  rw [pochhammer_def, ascPochhammer_zero, map_one]

/-- At `n = 1`, `Matrix.pochhammer A 1 = A`. -/
@[simp]
theorem pochhammer_one (A : Matrix ι ι ℂ) : pochhammer A 1 = A := by
  rw [pochhammer_def, ascPochhammer_one, Polynomial.aeval_X]

/-- Right recurrence: `(A)_{n + 1} = (A)_n * (A + n • 1)`. -/
theorem pochhammer_succ_right (A : Matrix ι ι ℂ) (n : ℕ) :
    pochhammer A (n + 1) = pochhammer A n * (A + (n : ℂ) • (1 : Matrix ι ι ℂ)) := by
  rw [pochhammer_def, ascPochhammer_succ_right, map_mul, map_add, Polynomial.aeval_X, map_natCast,
    ← map_natCast (algebraMap ℂ (Matrix ι ι ℂ)), Algebra.algebraMap_eq_smul_one, ← pochhammer_def]

/-- Left recurrence: `(A)_{n + 1} = A * (A + 1)_n`. -/
theorem pochhammer_succ_left (A : Matrix ι ι ℂ) (n : ℕ) :
    pochhammer A (n + 1) = A * pochhammer (A + 1) n := by
  rw [pochhammer_def, ascPochhammer_succ_left, map_mul, Polynomial.aeval_X, Polynomial.aeval_comp,
    map_add, Polynomial.aeval_X, map_one, ← pochhammer_def]

/-- Additive shift formula: `(A)_{m + n} = (A)_m * (A + m • 1)_n`. -/
theorem pochhammer_add (A : Matrix ι ι ℂ) (m n : ℕ) :
    pochhammer A (m + n) = pochhammer A m * pochhammer (A + (m : ℂ) • 1) n := by
  rw [pochhammer_def, ← ascPochhammer_mul, map_mul, ← pochhammer_def, Polynomial.aeval_comp,
    map_add, Polynomial.aeval_X, map_natCast, ← map_natCast (algebraMap ℂ (Matrix ι ι ℂ)),
    Algebra.algebraMap_eq_smul_one, ← pochhammer_def]

/-- Ordered list-product representation
$(A)_n = A (A + I) \cdots (A + (n - 1) I)$. -/
theorem pochhammer_eq_prod (A : Matrix ι ι ℂ) (n : ℕ) :
    pochhammer A n = ((List.range n).map fun k : ℕ ↦ A + (k : ℂ) • (1 : Matrix ι ι ℂ)).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pochhammer_succ_right, List.range_succ, List.map_append, List.prod_append, ih]
    simp

/-- If `A` and `B` commute, then `pochhammer A n` commutes with `B`. -/
theorem pochhammer_comm {A B : Matrix ι ι ℂ} (hAB : Commute A B) (n : ℕ) :
    Commute (pochhammer A n) B := by
  induction n with
  | zero => simp [Commute.one_left]
  | succ n ih =>
    rw [pochhammer_succ_right]
    exact ih.mul_left (hAB.add_left ((Commute.one_left B).smul_left _))

/-- Similarity equivariance for `Matrix.pochhammer`. -/
theorem pochhammer_conj {P A : Matrix ι ι ℂ} (hP : IsUnit P.det) (n : ℕ) :
    pochhammer (P * A * P⁻¹) n = P * pochhammer A n * P⁻¹ := by
  induction n with
  | zero => simp [Matrix.mul_nonsing_inv P hP]
  | succ n ih =>
    rw [pochhammer_succ_right, pochhammer_succ_right, ih]
    have hconj : P * A * P⁻¹ + (n : ℂ) • (1 : Matrix ι ι ℂ) =
        P * (A + (n : ℂ) • 1) * P⁻¹ := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        Matrix.mul_nonsing_inv P hP]
    rw [hconj]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc P⁻¹ P, Matrix.nonsing_inv_mul P hP, Matrix.one_mul]

/-- Entrywise evaluation of `Matrix.pochhammer` on a diagonal matrix. -/
@[simp]
theorem pochhammer_diagonal (d : ι → ℂ) (n : ℕ) :
    pochhammer (diagonal d) n = diagonal (fun i ↦ (ascPochhammer ℂ n).eval (d i)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hdiag : diagonal d + (n : ℂ) • (1 : Matrix ι ι ℂ) = diagonal (fun i ↦ d i + n) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [pochhammer_succ_right, ih, hdiag, Matrix.diagonal_mul_diagonal]
    congr 1; ext i
    simp [ascPochhammer_succ_eval]

/-- Evaluation of `Matrix.pochhammer` on a scalar matrix `c • 1`. -/
@[simp]
theorem pochhammer_scalar (c : ℂ) (n : ℕ) :
    pochhammer (c • (1 : Matrix ι ι ℂ)) n = (ascPochhammer ℂ n).eval c • (1 : Matrix ι ι ℂ) := by
  rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, pochhammer_diagonal]
  ext i j
  by_cases hij : i = j <;> simp [hij]

/-- If `A + k • 1` has unit determinant for all `k < n`, then `(pochhammer A n).det` is a unit. -/
theorem pochhammer_isUnit_det {A : Matrix ι ι ℂ} (n : ℕ)
    (hA : ∀ k : ℕ, k < n → IsUnit (A + (k : ℂ) • (1 : Matrix ι ι ℂ)).det) :
    IsUnit (pochhammer A n).det := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pochhammer_succ_right, Matrix.det_mul]
    exact (ih fun k hk ↦ hA k (Nat.lt_succ_of_lt hk)).mul (hA n (Nat.lt_succ_self n))

/-- Every positive-stable matrix `A` has invertible Pochhammer symbol `(A)_n` for all `n : ℕ`. -/
theorem IsPositiveStable.pochhammer_isUnit_det {A : Matrix ι ι ℂ} (hA : A.IsPositiveStable)
    (n : ℕ) : IsUnit (pochhammer A n).det :=
  Matrix.pochhammer_isUnit_det n fun k _ ↦ (hA.add_natCast k).isUnit_det

/-- `Matrix.pochhammer A n` agrees with `PaperLib.Matrix.analyticCalc` of
`(ascPochhammer ℂ n).eval`. -/
theorem pochhammer_eq_analyticCalc (A : Matrix ι ι ℂ) (n : ℕ) :
    pochhammer A n = analyticCalc (fun z : ℂ ↦ (ascPochhammer ℂ n).eval z) A :=
  (analyticCalc_polynomial (ascPochhammer ℂ n) A).symm

end Pochhammer

/-! ### 3. Entire Reciprocal Gamma Matrix Function -/

section InvGamma

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma entireEval_at_zero (f : ℂ → ℂ) :
    entireEval f (0 : Matrix ι ι ℂ) = f 0 • (1 : Matrix ι ι ℂ) := by
  rw [entireEval_def, tsum_eq_single 0]
  · simp [Complex.entireCoeff_zero_right]
  · intro m hm
    simp [zero_pow hm]

private lemma analyticAt_one_div_gamma (z : ℂ) :
    AnalyticAt ℂ (fun w : ℂ ↦ (Complex.Gamma w)⁻¹) z :=
  Complex.differentiable_one_div_Gamma.differentiableOn.analyticAt
    (isOpen_univ.mem_nhds (mem_univ z))

/-- The entire reciprocal gamma matrix function $\Gamma^{-1}(A)$, defined by substituting `A` into
the Maclaurin series of the entire function $z \mapsto \Gamma(z)^{-1}$. -/
def invGamma (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  entireEval (fun z : ℂ ↦ (Complex.Gamma z)⁻¹) A

/-- Definitional unfolding of `Matrix.invGamma`. -/
theorem invGamma_def (A : Matrix ι ι ℂ) :
    invGamma A = entireEval (fun z : ℂ ↦ (Complex.Gamma z)⁻¹) A := by
  rw [invGamma]

/-- `Matrix.invGamma` agrees with Riesz–Dunford functional calculus
`PaperLib.Matrix.analyticCalc`. -/
theorem invGamma_eq_analyticCalc (A : Matrix ι ι ℂ) :
    invGamma A = analyticCalc (fun z : ℂ ↦ (Complex.Gamma z)⁻¹) A := by
  rw [invGamma_def]
  exact entireEval_eq_analyticCalc Complex.differentiable_one_div_Gamma A

/-- `invGamma 0 = 0` since `Complex.Gamma 0 = 0`. -/
@[simp]
theorem invGamma_zero : invGamma (0 : Matrix ι ι ℂ) = 0 := by
  rw [invGamma_def, entireEval_at_zero]
  simp [Complex.Gamma_zero]

/-- `invGamma 1 = 1`. -/
@[simp]
theorem invGamma_one : invGamma (1 : Matrix ι ι ℂ) = 1 := by
  rw [invGamma_def, ← Matrix.diagonal_one,
    entireEval_diagonal Complex.differentiable_one_div_Gamma]
  simp [Complex.Gamma_one]

/-- Scalar evaluation `invGamma (c • 1) = (Complex.Gamma c)⁻¹ • 1`. -/
@[simp]
theorem invGamma_scalar (c : ℂ) :
    invGamma (c • (1 : Matrix ι ι ℂ)) = (Complex.Gamma c)⁻¹ • (1 : Matrix ι ι ℂ) := by
  rw [invGamma_def, ← Matrix.diagonal_one, ← Matrix.diagonal_smul,
    entireEval_diagonal Complex.differentiable_one_div_Gamma]
  ext i j
  by_cases hij : i = j <;> simp [hij]

/-- Diagonal evaluation of `Matrix.invGamma`. -/
@[simp]
theorem invGamma_diagonal (d : ι → ℂ) :
    invGamma (diagonal d) = diagonal (fun i ↦ (Complex.Gamma (d i))⁻¹) := by
  rw [invGamma_def, entireEval_diagonal Complex.differentiable_one_div_Gamma]

/-- Similarity equivariance for `Matrix.invGamma`. -/
theorem invGamma_conj {P A : Matrix ι ι ℂ} (hP : IsUnit P.det) :
    invGamma (P * A * P⁻¹) = P * invGamma A * P⁻¹ := by
  rw [invGamma_eq_analyticCalc, invGamma_eq_analyticCalc]
  exact analyticCalc_conj hP fun μ _ ↦ analyticAt_one_div_gamma μ

/-- If `A` and `B` commute, then `invGamma A` commutes with `B`. -/
theorem invGamma_comm {A B : Matrix ι ι ℂ} (hAB : Commute A B) : Commute (invGamma A) B := by
  rw [invGamma_eq_analyticCalc]
  have hU : IsOpen (Set.univ : Set ℂ) := isOpen_univ
  rw [analyticCalc_eq_holoCalc hU (subset_univ _)
    Complex.differentiable_one_div_Gamma.differentiableOn]
  exact (holoCalc_comm hU (subset_univ _) Complex.differentiable_one_div_Gamma.differentiableOn
    hAB.eq.symm).symm

/-- Transposition commutes with `Matrix.invGamma`. -/
theorem invGamma_transpose (A : Matrix ι ι ℂ) : invGamma Aᵀ = (invGamma A)ᵀ := by
  rw [invGamma_def, invGamma_def, entireEval_transpose Complex.differentiable_one_div_Gamma]

/-- Spectral mapping theorem for `Matrix.invGamma`. -/
theorem spectrum_invGamma (A : Matrix ι ι ℂ) :
    spectrum ℂ (invGamma A) = (fun z : ℂ ↦ (Complex.Gamma z)⁻¹) '' spectrum ℂ A := by
  rw [invGamma_eq_analyticCalc]
  exact spectrum_analyticCalc fun μ _ ↦ analyticAt_one_div_gamma μ

/-- Step-1 functional equation $\Gamma^{-1}(A) = A \, \Gamma^{-1}(A + I)$, valid unconditionally
for every square complex matrix `A`. -/
theorem invGamma_eq_mul_invGamma_add_one (A : Matrix ι ι ℂ) :
    invGamma A = A * invGamma (A + 1) := by
  have hfun : (fun z : ℂ ↦ (Complex.Gamma z)⁻¹) =
      fun z : ℂ ↦ id z * (Complex.Gamma (z + 1))⁻¹ :=
    funext Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one
  have hcomp : analyticCalc (fun z : ℂ ↦ (Complex.Gamma (z + 1))⁻¹) A = invGamma (A + 1) := by
    have hψ : ∀ μ ∈ spectrum ℂ A, AnalyticAt ℂ (fun z : ℂ ↦ z + 1) μ :=
      fun μ _ ↦ analyticAt_id.add analyticAt_const
    have hφ : ∀ μ ∈ spectrum ℂ A, AnalyticAt ℂ (fun w : ℂ ↦ (Complex.Gamma w)⁻¹) (μ + 1) :=
      fun μ _ ↦ analyticAt_one_div_gamma (μ + 1)
    have h1 := analyticCalc_comp hψ hφ
    change analyticCalc (fun z : ℂ ↦ (Complex.Gamma (z + 1))⁻¹) A =
      analyticCalc (fun w : ℂ ↦ (Complex.Gamma w)⁻¹) (analyticCalc (fun z : ℂ ↦ z + 1) A) at h1
    have hshift : analyticCalc (fun z : ℂ ↦ z + 1) A = A + 1 := by
      change analyticCalc (fun z : ℂ ↦ id z + 1) A = A + 1
      rw [analyticCalc_add (fun μ _ ↦ analyticAt_id) (fun μ _ ↦ analyticAt_const),
        analyticCalc_id, analyticCalc_one]
    rw [h1, hshift, ← invGamma_eq_analyticCalc]
  have hdiff_shift : Differentiable ℂ (fun z : ℂ ↦ (Complex.Gamma (z + 1))⁻¹) :=
    Complex.differentiable_one_div_Gamma.comp (differentiable_id.add_const 1)
  rw [invGamma_eq_analyticCalc, hfun]
  change analyticCalc (fun z : ℂ ↦ id z * (Complex.Gamma (z + 1))⁻¹) A = A * invGamma (A + 1)
  rw [analyticCalc_mul (fun μ _ ↦ analyticAt_id)
      (fun μ _ ↦ hdiff_shift.differentiableOn.analyticAt (isOpen_univ.mem_nhds (mem_univ μ))),
    analyticCalc_id, hcomp]

/-- Commuted step-1 functional equation $\Gamma^{-1}(A) = \Gamma^{-1}(A + I) \, A$. -/
theorem invGamma_eq_invGamma_add_one_mul (A : Matrix ι ι ℂ) :
    invGamma A = invGamma (A + 1) * A := by
  rw [invGamma_eq_mul_invGamma_add_one]
  exact (invGamma_comm ((Commute.refl A).add_left (Commute.one_left A))).symm

/-- Reciprocal gamma functional equation (Eq. (2.1)):
$\Gamma^{-1}(A) = (A)_n \, \Gamma^{-1}(A + n I)$ for all `A : Matrix ι ι ℂ` and `n : ℕ`. -/
theorem invGamma_eq_pochhammer_mul (A : Matrix ι ι ℂ) (n : ℕ) :
    invGamma A = pochhammer A n * invGamma (A + (n : ℂ) • 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ih, pochhammer_succ_right, Matrix.mul_assoc]
    congr 1
    have hshift : A + ((n + 1 : ℕ) : ℂ) • (1 : Matrix ι ι ℂ) =
        (A + (n : ℂ) • 1) + 1 := by
      rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul, add_assoc]
    rw [hshift]
    exact invGamma_eq_mul_invGamma_add_one (A + (n : ℂ) • 1)

/-- Commuted form of Eq. (2.1): $\Gamma^{-1}(A) = \Gamma^{-1}(A + n I) \, (A)_n$. -/
theorem invGamma_eq_mul_pochhammer (A : Matrix ι ι ℂ) (n : ℕ) :
    invGamma A = invGamma (A + (n : ℂ) • 1) * pochhammer A n := by
  rw [invGamma_eq_pochhammer_mul A n]
  have hcomm1 : Commute (A + (n : ℂ) • (1 : Matrix ι ι ℂ)) A :=
    (Commute.refl A).add_left ((Commute.one_left A).smul_left _)
  exact (pochhammer_comm (invGamma_comm hcomm1).symm n).eq

end InvGamma

/-! ### 4. Matrix Gamma Function and Algebraic Identities -/

section Gamma

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma isOpen_compl_neg_nat :
    IsOpen {z : ℂ | ∀ m : ℕ, z ≠ -(m : ℂ)} := by
  rw [Metric.isOpen_iff]
  intro z hz
  let N : ℕ := Nat.ceil (‖z‖ + 1)
  have hge : ∀ m : ℕ, N ≤ m → (1 : ℝ) ≤ dist z (-(m : ℂ)) := fun m hm ↦ by
    have hN : ‖z‖ + 1 ≤ (N : ℝ) := Nat.le_ceil _
    have hm' : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
    calc (1 : ℝ) ≤ (m : ℝ) - ‖z‖ := by linarith
      _ = ‖(-(m : ℂ))‖ - ‖z‖ := by simp
      _ ≤ ‖(-(m : ℂ)) - z‖ := norm_sub_norm_le _ _
      _ = dist z (-(m : ℂ)) := by rw [dist_comm, Complex.dist_eq]
  rcases eq_or_ne N 0 with hN0 | hN0
  · refine ⟨1, zero_lt_one, fun w hw m heq ↦ ?_⟩
    have h1 : (1 : ℝ) ≤ dist z (-(m : ℂ)) := hge m (by omega)
    rw [← heq] at h1
    linarith [Metric.mem_ball.mp hw, dist_comm z w]
  · let s : Finset ℝ := (Finset.range N).image (fun m : ℕ ↦ dist z (-(m : ℂ)))
    have hs_ne : s.Nonempty := ⟨dist z 0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr
      (Nat.pos_of_ne_zero hN0), by simp⟩⟩
    have hmin_mem : s.min' hs_ne ∈ s := Finset.min'_mem s hs_ne
    obtain ⟨m₀, _, hm₀⟩ := Finset.mem_image.mp hmin_mem
    have hs_pos : 0 < s.min' hs_ne := hm₀ ▸ dist_pos.mpr (hz m₀)
    let r : ℝ := min 1 (s.min' hs_ne)
    refine ⟨r, lt_min zero_lt_one hs_pos, fun w hw m heq ↦ ?_⟩
    by_cases hmN : m < N
    · have hmem : dist z (-(m : ℂ)) ∈ s := Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr hmN, rfl⟩
      have hmin : r ≤ dist z (-(m : ℂ)) := (min_le_right _ _).trans (s.min'_le _ hmem)
      rw [← heq] at hmin
      linarith [Metric.mem_ball.mp hw, dist_comm z w]
    · have h1 : (1 : ℝ) ≤ dist z (-(m : ℂ)) := hge m (Nat.le_of_not_lt hmN)
      have hmin : r ≤ 1 := min_le_left _ _
      rw [← heq] at h1
      linarith [Metric.mem_ball.mp hw, dist_comm z w]

private lemma analyticAt_gamma_of_ne_neg_nat {z : ℂ} (hz : ∀ m : ℕ, z ≠ -(m : ℂ)) :
    AnalyticAt ℂ Complex.Gamma z := by
  have hdiff : DifferentiableOn ℂ Complex.Gamma {w : ℂ | ∀ m : ℕ, w ≠ -(m : ℂ)} :=
    fun w hw ↦ (Complex.differentiableAt_Gamma w hw).differentiableWithinAt
  exact hdiff.analyticAt (isOpen_compl_neg_nat.mem_nhds hz)

private lemma spectrum_add_natCast_ne_neg_nat {A : Matrix ι ι ℂ}
    (hA : ∀ z ∈ spectrum ℂ A, ∀ m : ℕ, z ≠ -(m : ℂ)) (n : ℕ) :
    ∀ w ∈ spectrum ℂ (A + (n : ℂ) • (1 : Matrix ι ι ℂ)), ∀ m : ℕ, w ≠ -(m : ℂ) := by
  intro w hw m heq
  have hmem : w - (n : ℂ) ∈ spectrum ℂ A := by
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det] at hw ⊢
    have hsub : (w - (n : ℂ)) • (1 : Matrix ι ι ℂ) - A =
        w • (1 : Matrix ι ι ℂ) - (A + (n : ℂ) • 1) := by
      rw [sub_smul]; abel
    rwa [hsub]
  refine hA (w - (n : ℂ)) hmem (m + n) ?_
  rw [heq]
  push_cast
  ring

/-- The matrix gamma function $\Gamma(A)$, defined via the Riesz–Dunford analytic functional
calculus `PaperLib.Matrix.analyticCalc Complex.Gamma A`. Well-defined whenever the spectrum of
`A` avoids the nonpositive integers `0, -1, -2, ...` (in particular for positive-stable `A`). -/
def gamma (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  analyticCalc Complex.Gamma A

/-- Definitional unfolding of `Matrix.gamma`. -/
theorem gamma_def (A : Matrix ι ι ℂ) :
    gamma A = analyticCalc Complex.Gamma A := by
  rw [gamma]

/-- Positive-stable matrices have no nonpositive integer eigenvalues. -/
theorem IsPositiveStable.spectrum_ne_neg_natCast {A : Matrix ι ι ℂ} (hA : A.IsPositiveStable) :
    ∀ z ∈ spectrum ℂ A, ∀ m : ℕ, z ≠ -(m : ℂ) := fun z hz m heq ↦ by
  have hpos := isPositiveStable_iff.mp hA z hz
  rw [heq, Complex.neg_re, Complex.natCast_re] at hpos
  linarith [Nat.cast_nonneg (α := ℝ) m]

/-- `gamma 1 = 1`. -/
@[simp]
theorem gamma_one : gamma (1 : Matrix ι ι ℂ) = 1 := by
  rw [gamma_def, ← Matrix.diagonal_one]
  have hd : ∀ i : ι, AnalyticAt ℂ Complex.Gamma ((fun _ : ι ↦ (1 : ℂ)) i) := fun _ ↦
    analyticAt_gamma_of_ne_neg_nat fun m heq ↦ by
      have := congrArg Complex.re heq
      simp at this
      linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [analyticCalc_diagonal hd]
  ext i j; by_cases hij : i = j <;> simp [hij, Complex.Gamma_one]

/-- Scalar evaluation `gamma (c • 1) = Complex.Gamma c • 1` when `c ∉ -ℕ`. -/
theorem gamma_scalar {c : ℂ} (hc : ∀ m : ℕ, c ≠ -(m : ℂ)) :
    gamma (c • (1 : Matrix ι ι ℂ)) = Complex.Gamma c • (1 : Matrix ι ι ℂ) := by
  have hsc : c • (1 : Matrix ι ι ℂ) = diagonal (fun _ ↦ c) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [gamma_def, hsc, analyticCalc_diagonal fun _ ↦ analyticAt_gamma_of_ne_neg_nat hc]
  ext i j; by_cases hij : i = j <;> simp [hij]

/-- Diagonal evaluation of `Matrix.gamma`. -/
theorem gamma_diagonal {d : ι → ℂ} (hd : ∀ i (m : ℕ), d i ≠ -(m : ℂ)) :
    gamma (diagonal d) = diagonal (fun i ↦ Complex.Gamma (d i)) := by
  rw [gamma_def, analyticCalc_diagonal fun i ↦ analyticAt_gamma_of_ne_neg_nat (hd i)]

/-- Similarity equivariance for `Matrix.gamma`. -/
theorem gamma_conj {P A : Matrix ι ι ℂ} (hP : IsUnit P.det)
    (hA : ∀ z ∈ spectrum ℂ A, ∀ m : ℕ, z ≠ -(m : ℂ)) :
    gamma (P * A * P⁻¹) = P * gamma A * P⁻¹ := by
  rw [gamma_def, gamma_def]
  exact analyticCalc_conj hP fun μ hμ ↦ analyticAt_gamma_of_ne_neg_nat (hA μ hμ)

/-- If `A` and `B` commute and `σ(A)` avoids `-ℕ`, then `gamma A` commutes with `B`. -/
theorem gamma_comm {A B : Matrix ι ι ℂ} (hA : ∀ z ∈ spectrum ℂ A, ∀ m : ℕ, z ≠ -(m : ℂ))
    (hAB : Commute A B) : Commute (gamma A) B := by
  rw [gamma_def, analyticCalc_eq_holoCalc isOpen_compl_neg_nat hA
    fun w hw ↦ (Complex.differentiableAt_Gamma w hw).differentiableWithinAt]
  exact (holoCalc_comm isOpen_compl_neg_nat hA
    (fun w hw ↦ (Complex.differentiableAt_Gamma w hw).differentiableWithinAt) hAB.eq.symm).symm

/-- `gamma A * invGamma A = 1` whenever `σ(A)` avoids `-ℕ`. -/
theorem gamma_mul_invGamma {A : Matrix ι ι ℂ}
    (hA : ∀ z ∈ spectrum ℂ A, ∀ m : ℕ, z ≠ -(m : ℂ)) :
    gamma A * invGamma A = 1 := by
  rw [gamma_def, invGamma_eq_analyticCalc, ← analyticCalc_mul
    (fun μ hμ ↦ analyticAt_gamma_of_ne_neg_nat (hA μ hμ))
    (fun μ _ ↦ analyticAt_one_div_gamma μ)]
  have hU : IsOpen {z : ℂ | ∀ m : ℕ, z ≠ -(m : ℂ)} := isOpen_compl_neg_nat
  have hdiff : DifferentiableOn ℂ (fun z ↦ Complex.Gamma z * (Complex.Gamma z)⁻¹)
      {z : ℂ | ∀ m : ℕ, z ≠ -(m : ℂ)} :=
    fun w hw ↦ ((Complex.differentiableAt_Gamma w hw).mul
      (Complex.differentiable_one_div_Gamma w)).differentiableWithinAt
  have heq : Set.EqOn (fun z ↦ Complex.Gamma z * (Complex.Gamma z)⁻¹) (fun _ ↦ 1)
      {z : ℂ | ∀ m : ℕ, z ≠ -(m : ℂ)} :=
    fun w hw ↦ mul_inv_cancel₀ (Complex.Gamma_ne_zero hw)
  rw [analyticCalc_eq_holoCalc hU hA hdiff, holoCalc_congr hU hA heq, holoCalc_one hU hA]

/-- `invGamma A * gamma A = 1` whenever `σ(A)` avoids `-ℕ`. -/
theorem invGamma_mul_gamma {A : Matrix ι ι ℂ}
    (hA : ∀ z ∈ spectrum ℂ A, ∀ m : ℕ, z ≠ -(m : ℂ)) :
    invGamma A * gamma A = 1 := by
  rw [(invGamma_comm (gamma_comm hA (Commute.refl A)).symm).eq, gamma_mul_invGamma hA]

/-- `gamma A` has unit determinant whenever `σ(A)` avoids `-ℕ`. -/
theorem gamma_isUnit_det {A : Matrix ι ι ℂ}
    (hA : ∀ z ∈ spectrum ℂ A, ∀ m : ℕ, z ≠ -(m : ℂ)) : IsUnit (gamma A).det := by
  have hdet := congrArg Matrix.det (gamma_mul_invGamma hA)
  rw [Matrix.det_mul, Matrix.det_one] at hdet
  exact IsUnit.of_mul_eq_one _ hdet

/-- `invGamma A` has unit determinant whenever `σ(A)` avoids `-ℕ`. -/
theorem invGamma_isUnit_det {A : Matrix ι ι ℂ}
    (hA : ∀ z ∈ spectrum ℂ A, ∀ m : ℕ, z ≠ -(m : ℂ)) : IsUnit (invGamma A).det := by
  have hdet := congrArg Matrix.det (invGamma_mul_gamma hA)
  rw [Matrix.det_mul, Matrix.det_one] at hdet
  exact IsUnit.of_mul_eq_one _ hdet

/-- `(gamma A)⁻¹ = invGamma A` whenever `σ(A)` avoids `-ℕ`. -/
theorem gamma_inv {A : Matrix ι ι ℂ}
    (hA : ∀ z ∈ spectrum ℂ A, ∀ m : ℕ, z ≠ -(m : ℂ)) : (gamma A)⁻¹ = invGamma A :=
  Matrix.inv_eq_right_inv (gamma_mul_invGamma hA)

/-- `(invGamma A)⁻¹ = gamma A` whenever `σ(A)` avoids `-ℕ`. -/
theorem invGamma_inv {A : Matrix ι ι ℂ}
    (hA : ∀ z ∈ spectrum ℂ A, ∀ m : ℕ, z ≠ -(m : ℂ)) : (invGamma A)⁻¹ = gamma A :=
  Matrix.inv_eq_right_inv (invGamma_mul_gamma hA)

/-- Step-1 functional equation $\Gamma(A + I) = A \, \Gamma(A)$ whenever `σ(A)` avoids `-ℕ`. -/
theorem gamma_add_one {A : Matrix ι ι ℂ}
    (hA : ∀ z ∈ spectrum ℂ A, ∀ m : ℕ, z ≠ -(m : ℂ)) :
    gamma (A + 1) = A * gamma A := by
  have hA1 := spectrum_add_natCast_ne_neg_nat hA 1
  simp only [Nat.cast_one, one_smul] at hA1
  calc gamma (A + 1)
      = (invGamma A * gamma A) * gamma (A + 1) := by rw [invGamma_mul_gamma hA, Matrix.one_mul]
    _ = ((invGamma (A + 1) * A) * gamma A) * gamma (A + 1) := by
        rw [invGamma_eq_invGamma_add_one_mul]
    _ = invGamma (A + 1) * (A * (gamma A * gamma (A + 1))) := by
        simp only [Matrix.mul_assoc]
    _ = invGamma (A + 1) * (gamma (A + 1) * (A * gamma A)) := by
        have hc1 : Commute A (gamma (A + 1)) :=
          (gamma_comm hA1 ((Commute.refl A).add_left (Commute.one_left A))).symm
        have hc2 : Commute (gamma A) (gamma (A + 1)) :=
          gamma_comm hA (gamma_comm hA1 ((Commute.refl A).add_left (Commute.one_left A))).symm
        rw [hc2.eq, ← Matrix.mul_assoc A (gamma (A + 1)), hc1.eq, Matrix.mul_assoc]
    _ = A * gamma A := by
        rw [← Matrix.mul_assoc, invGamma_mul_gamma hA1, Matrix.one_mul]

/-- Matrix Pochhammer identity (Eq. (2.2)–(2.3)):
$(A)_n = \Gamma^{-1}(A) \, \Gamma(A + n I)$ whenever `σ(A)` avoids `-ℕ`. -/
theorem pochhammer_eq_invGamma_mul_gamma {A : Matrix ι ι ℂ}
    (hA : ∀ z ∈ spectrum ℂ A, ∀ m : ℕ, z ≠ -(m : ℂ)) (n : ℕ) :
    pochhammer A n = invGamma A * gamma (A + (n : ℂ) • 1) := by
  have hAn := spectrum_add_natCast_ne_neg_nat hA n
  calc pochhammer A n
      = pochhammer A n * (invGamma (A + (n : ℂ) • 1) * gamma (A + (n : ℂ) • 1)) := by
        rw [invGamma_mul_gamma hAn, Matrix.mul_one]
    _ = (pochhammer A n * invGamma (A + (n : ℂ) • 1)) * gamma (A + (n : ℂ) • 1) := by
        rw [Matrix.mul_assoc]
    _ = invGamma A * gamma (A + (n : ℂ) • 1) := by
        rw [← invGamma_eq_pochhammer_mul]

/-- Equivalent form of Eq. (2.2): $\Gamma(A + n I) = (A)_n \, \Gamma(A)$ whenever `σ(A)` avoids
`-ℕ`. -/
theorem gamma_add_natCast {A : Matrix ι ι ℂ}
    (hA : ∀ z ∈ spectrum ℂ A, ∀ m : ℕ, z ≠ -(m : ℂ)) (n : ℕ) :
    gamma (A + (n : ℂ) • 1) = pochhammer A n * gamma A := by
  calc gamma (A + (n : ℂ) • 1)
      = (gamma A * invGamma A) * gamma (A + (n : ℂ) • 1) := by
        rw [gamma_mul_invGamma hA, Matrix.one_mul]
    _ = gamma A * pochhammer A n := by
        rw [Matrix.mul_assoc, ← pochhammer_eq_invGamma_mul_gamma hA n]
    _ = pochhammer A n * gamma A :=
        (pochhammer_comm (gamma_comm hA (Commute.refl A)).symm n).eq.symm

end Gamma

/-! ### 5. Integrability of the Matrix Gamma Integrand -/

section GammaIntegrability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma spectrum_sub_one (A : Matrix ι ι ℂ) :
    spectrum ℂ (A - 1) = (fun z : ℂ ↦ z - 1) '' spectrum ℂ A := by
  ext z
  simp only [Set.mem_image, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one,
    Matrix.isUnit_iff_isUnit_det]
  constructor
  · intro hz
    refine ⟨z + 1, ?_, add_sub_cancel_right z 1⟩
    have hsub : (z + 1) • (1 : Matrix ι ι ℂ) - A = z • (1 : Matrix ι ι ℂ) - (A - 1) := by
      rw [add_smul, one_smul]; abel
    rwa [hsub]
  · rintro ⟨w, hw, rfl⟩
    have hsub : (w - 1) • (1 : Matrix ι ι ℂ) - (A - 1) = w • (1 : Matrix ι ι ℂ) - A := by
      rw [sub_smul, one_smul]; abel
    rwa [hsub]

private lemma spectralLowerRe_sub_one [Nonempty ι] (A : Matrix ι ι ℂ) :
    (A - 1).spectralLowerRe = A.spectralLowerRe - 1 := by
  rw [spectralLowerRe_def, spectralLowerRe_def, spectrum_sub_one]
  have himg : Complex.re '' ((fun z : ℂ ↦ z - 1) '' spectrum ℂ A) =
      (fun x : ℝ ↦ x - 1) '' (Complex.re '' spectrum ℂ A) := by
    ext x
    simp only [Set.mem_image]
    constructor
    · rintro ⟨w, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z.re, ⟨z, hz, rfl⟩, by simp⟩
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z - 1, ⟨z, hz, rfl⟩, by simp⟩
  rw [himg]
  have hne : (Complex.re '' spectrum ℂ A).Nonempty := (nonempty_spectrum A).image Complex.re
  have hfin : (Complex.re '' spectrum ℂ A).Finite := (finite_spectrum A).image Complex.re
  have hbdd : BddBelow (Complex.re '' spectrum ℂ A) := hfin.bddBelow
  have hmem : sInf (Complex.re '' spectrum ℂ A) ∈ Complex.re '' spectrum ℂ A :=
    hfin.isClosed.csInf_mem hne hbdd
  refine le_antisymm (csInf_le ⟨sInf (Complex.re '' spectrum ℂ A) - 1, ?_⟩ ⟨_, hmem, rfl⟩)
    (le_csInf (hne.image _) ?_)
  · rintro _ ⟨x, hx, rfl⟩; linarith [csInf_le hbdd hx]
  · rintro _ ⟨x, hx, rfl⟩; linarith [csInf_le hbdd hx]

private lemma spectralUpperRe_sub_one [Nonempty ι] (A : Matrix ι ι ℂ) :
    (A - 1).spectralUpperRe = A.spectralUpperRe - 1 := by
  rw [spectralUpperRe_def, spectralUpperRe_def, spectrum_sub_one]
  have himg : Complex.re '' ((fun z : ℂ ↦ z - 1) '' spectrum ℂ A) =
      (fun x : ℝ ↦ x - 1) '' (Complex.re '' spectrum ℂ A) := by
    ext x; simp only [Set.mem_image]; constructor
    · rintro ⟨w, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z.re, ⟨z, hz, rfl⟩, by simp⟩
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z - 1, ⟨z, hz, rfl⟩, by simp⟩
  rw [himg]
  have hne : (Complex.re '' spectrum ℂ A).Nonempty := (nonempty_spectrum A).image Complex.re
  have hfin : (Complex.re '' spectrum ℂ A).Finite := (finite_spectrum A).image Complex.re
  have hbdd : BddAbove (Complex.re '' spectrum ℂ A) := hfin.bddAbove
  have hmem : sSup (Complex.re '' spectrum ℂ A) ∈ Complex.re '' spectrum ℂ A :=
    hfin.isClosed.csSup_mem hne hbdd
  refine le_antisymm (csSup_le (hne.image _) ?_)
    (le_csSup ⟨sSup (Complex.re '' spectrum ℂ A) - 1, ?_⟩ ⟨_, hmem, rfl⟩)
  · rintro _ ⟨x, hx, rfl⟩; linarith [le_csSup hbdd hx]
  · rintro _ ⟨x, hx, rfl⟩; linarith [le_csSup hbdd hx]

private lemma rpow_mul_neg_log_pow_le {δ : ℝ} (hδ : 0 < δ) (k : ℕ) {t : ℝ} (ht0 : 0 < t)
    (ht1 : t ≤ 1) :
    t ^ δ * (-Real.log t) ^ k ≤ (k.factorial : ℝ) / δ ^ k := by
  let u : ℝ := -Real.log t
  have hu : 0 ≤ u := neg_nonneg.mpr (Real.log_nonpos ht0.le ht1)
  have hsum : (δ * u) ^ k / (k.factorial : ℝ) ≤ Real.exp (δ * u) :=
    (Finset.single_le_sum (f := fun j : ℕ ↦ (δ * u) ^ j / (j.factorial : ℝ))
      (fun j _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans
      (Real.sum_le_exp_of_nonneg (mul_nonneg hδ.le hu) (k + 1))
  have ht_eq : t ^ δ = (Real.exp (δ * u))⁻¹ := by
    rw [Real.rpow_def_of_pos ht0, ← Real.exp_neg]
    congr 1; simp [u, mul_comm]
  rw [ht_eq, inv_mul_eq_div, div_le_div_iff₀ (Real.exp_pos _) (pow_pos hδ k)]
  calc u ^ k * δ ^ k = (δ * u) ^ k := by rw [mul_pow]; ring
    _ = ((δ * u) ^ k / (k.factorial : ℝ)) * (k.factorial : ℝ) := by
        field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]
    _ ≤ Real.exp (δ * u) * (k.factorial : ℝ) := by gcongr
    _ = (k.factorial : ℝ) * Real.exp (δ * u) := mul_comm _ _

/-- For every positive-stable matrix `A : Matrix ι ι ℂ`, the matrix gamma integrand
$t \mapsto e^{-t} t^{A - I}$ is Bochner integrable on $(0, \infty)$. -/
theorem integrableOn_gamma_integrand {A : Matrix ι ι ℂ} (hA : A.IsPositiveStable) :
    IntegrableOn (ε := Matrix ι ι ℂ) (fun t : ℝ ↦ Real.exp (-t) • cpow t (A - 1))
      (Set.Ioi (0 : ℝ)) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hsub : Subsingleton (Matrix ι ι ℂ) := inferInstance
    simpa only [Subsingleton.elim (Real.exp _ • cpow _ (A - 1)) (0 : Matrix ι ι ℂ)] using
      (integrableOn_zero : IntegrableOn (fun _ : ℝ ↦ (0 : Matrix ι ι ℂ)) (Set.Ioi 0))
  · have hcont : ContinuousOn (fun t : ℝ ↦ Real.exp (-t) • cpow t (A - 1)) (Set.Ioi 0) :=
      ((Real.continuous_exp.comp continuous_neg).continuousOn).smul (continuousOn_cpow (A - 1))
    have haes : AEStronglyMeasurable (fun t : ℝ ↦ Real.exp (-t) • cpow t (A - 1))
        (volume.restrict (Set.Ioi 0)) :=
      hcont.aestronglyMeasurable measurableSet_Ioi
    have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 :=
      (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    rw [hsplit, integrableOn_union]
    have hβ : 0 < A.spectralLowerRe := (isPositiveStable_iff_spectralLowerRe_pos A).mp hA
    have hlow : (A - 1).spectralLowerRe = A.spectralLowerRe - 1 := spectralLowerRe_sub_one A
    have hlow_half : 0 < A.spectralLowerRe / 2 := half_pos hβ
    let r : ℕ := Fintype.card ι
    let c₀ : ℝ := ‖A - 1‖ * Real.sqrt r
    let C₁ : ℝ := ∑ k ∈ Finset.range r, c₀ ^ k / (A.spectralLowerRe / 2) ^ k
    have hC₁_int : IntegrableOn (fun t : ℝ ↦ C₁ * t ^ (A.spectralLowerRe / 2 - 1))
        (Set.Ioc 0 1) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul C₁
    have hbound₁ : ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)),
        ‖Real.exp (-t) • cpow t (A - 1)‖ ≤ C₁ * t ^ (A.spectralLowerRe / 2 - 1) := by
      refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ?_
      have ht0 : 0 < t := ht.1
      have ht1 : t ≤ 1 := ht.2
      have hexp1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht0.le)
      have hcp := l2_opNorm_cpow_le_of_le_one (A - 1) ht0 ht1
      rw [hlow] at hcp
      have hterm : ∀ k ∈ Finset.range r,
          t ^ (A.spectralLowerRe - 1) * ((c₀ * (-Real.log t)) ^ k / (k.factorial : ℝ)) ≤
            (c₀ ^ k / (A.spectralLowerRe / 2) ^ k) * t ^ (A.spectralLowerRe / 2 - 1) :=
        fun k _ ↦ by
          have hlog_pow := rpow_mul_neg_log_pow_le hlow_half k ht0 ht1
          have hsplit_pow : t ^ (A.spectralLowerRe - 1) =
              t ^ (A.spectralLowerRe / 2 - 1) * t ^ (A.spectralLowerRe / 2) := by
            rw [← Real.rpow_add ht0]; ring_nf
          rw [mul_pow, hsplit_pow]
          calc t ^ (A.spectralLowerRe / 2 - 1) * t ^ (A.spectralLowerRe / 2) *
                (c₀ ^ k * (-Real.log t) ^ k / (k.factorial : ℝ))
              = t ^ (A.spectralLowerRe / 2 - 1) * c₀ ^ k / (k.factorial : ℝ) *
                  (t ^ (A.spectralLowerRe / 2) * (-Real.log t) ^ k) := by ring
            _ ≤ t ^ (A.spectralLowerRe / 2 - 1) * c₀ ^ k / (k.factorial : ℝ) *
                  ((k.factorial : ℝ) / (A.spectralLowerRe / 2) ^ k) := by
                gcongr
            _ = (c₀ ^ k / (A.spectralLowerRe / 2) ^ k) * t ^ (A.spectralLowerRe / 2 - 1) := by
                field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]
      calc ‖Real.exp (-t) • cpow t (A - 1)‖
          = Real.exp (-t) * ‖cpow t (A - 1)‖ := by
            rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        _ ≤ 1 * (t ^ (A.spectralLowerRe - 1) *
              ∑ k ∈ Finset.range r, (c₀ * (-Real.log t)) ^ k / (k.factorial : ℝ)) := by
            gcongr
        _ = ∑ k ∈ Finset.range r,
              t ^ (A.spectralLowerRe - 1) * ((c₀ * (-Real.log t)) ^ k / (k.factorial : ℝ)) := by
            rw [one_mul, Finset.mul_sum]
        _ ≤ ∑ k ∈ Finset.range r,
              (c₀ ^ k / (A.spectralLowerRe / 2) ^ k) * t ^ (A.spectralLowerRe / 2 - 1) :=
            Finset.sum_le_sum hterm
        _ = C₁ * t ^ (A.spectralLowerRe / 2 - 1) := (Finset.sum_mul _ _ _).symm
    have hint₁ : IntegrableOn (ε := Matrix ι ι ℂ) (fun t : ℝ ↦ Real.exp (-t) • cpow t (A - 1))
        (Set.Ioc 0 1) :=
      hC₁_int.mono' (haes.mono_measure (Measure.restrict_mono Set.Ioc_subset_Ioi_self le_rfl))
        hbound₁
    let M : ℝ := max 1 (A.spectralUpperRe + r)
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    let C₂ : ℝ := ∑ k ∈ Finset.range r, c₀ ^ k / (k.factorial : ℝ)
    have hM_int : IntegrableOn (fun t : ℝ ↦ C₂ * (Real.exp (-t) * t ^ (M - 1))) (Set.Ioi 1) :=
      ((Real.GammaIntegral_convergent hM_pos).mono_set
        (Set.Ioi_subset_Ioi zero_le_one)).const_mul C₂
    have hupp : (A - 1).spectralUpperRe = A.spectralUpperRe - 1 := spectralUpperRe_sub_one A
    have hbound₂ : ∀ᵐ t ∂(volume.restrict (Set.Ioi (1 : ℝ))),
        ‖Real.exp (-t) • cpow t (A - 1)‖ ≤ C₂ * (Real.exp (-t) * t ^ (M - 1)) := by
      refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_
      have ht1 : 1 ≤ t := (Set.mem_Ioi.mp ht).le
      have ht0 : 0 < t := zero_lt_one.trans_le ht1
      have hcp := l2_opNorm_cpow_le_of_one_le (A - 1) ht1
      rw [hupp] at hcp
      have hlog_le : Real.log t ≤ t := (Real.log_le_sub_one_of_pos ht0).trans (by linarith)
      have hlog0 : 0 ≤ Real.log t := Real.log_nonneg ht1
      have hterm : ∀ k ∈ Finset.range r,
          t ^ (A.spectralUpperRe - 1) * ((c₀ * Real.log t) ^ k / (k.factorial : ℝ)) ≤
            (c₀ ^ k / (k.factorial : ℝ)) * t ^ (M - 1) := fun k hk ↦ by
        have hk_lt : (k : ℝ) < r := Nat.cast_lt.mpr (Finset.mem_range.mp hk)
        have hexp_le : A.spectralUpperRe - 1 + k ≤ M - 1 := by
          linarith [le_max_right (1 : ℝ) (A.spectralUpperRe + r)]
        calc t ^ (A.spectralUpperRe - 1) * ((c₀ * Real.log t) ^ k / (k.factorial : ℝ))
            ≤ t ^ (A.spectralUpperRe - 1) * ((c₀ * t) ^ k / (k.factorial : ℝ)) := by
              gcongr
          _ = (c₀ ^ k / (k.factorial : ℝ)) * (t ^ (A.spectralUpperRe - 1) * t ^ (k : ℝ)) := by
              rw [mul_pow, Real.rpow_natCast]; ring
          _ = (c₀ ^ k / (k.factorial : ℝ)) * t ^ (A.spectralUpperRe - 1 + k) := by
              rw [← Real.rpow_add ht0]
          _ ≤ (c₀ ^ k / (k.factorial : ℝ)) * t ^ (M - 1) := by gcongr
      calc ‖Real.exp (-t) • cpow t (A - 1)‖
          = Real.exp (-t) * ‖cpow t (A - 1)‖ := by
            rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        _ ≤ Real.exp (-t) * (t ^ (A.spectralUpperRe - 1) *
              ∑ k ∈ Finset.range r, (c₀ * Real.log t) ^ k / (k.factorial : ℝ)) := by gcongr
        _ = Real.exp (-t) * ∑ k ∈ Finset.range r,
              t ^ (A.spectralUpperRe - 1) * ((c₀ * Real.log t) ^ k / (k.factorial : ℝ)) := by
            rw [Finset.mul_sum]
        _ ≤ Real.exp (-t) * ∑ k ∈ Finset.range r,
              (c₀ ^ k / (k.factorial : ℝ)) * t ^ (M - 1) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (Real.exp_pos _).le
        _ = C₂ * (Real.exp (-t) * t ^ (M - 1)) := by
            rw [← Finset.sum_mul]; ring
    have hint₂ : IntegrableOn (ε := Matrix ι ι ℂ) (fun t : ℝ ↦ Real.exp (-t) • cpow t (A - 1))
        (Set.Ioi 1) :=
      hM_int.mono'
        (haes.mono_measure (Measure.restrict_mono (Set.Ioi_subset_Ioi zero_le_one) le_rfl))
        hbound₂
    exact ⟨hint₁, hint₂⟩

end GammaIntegrability

/-! ### 6. Concrete Non-Diagonalizable Positive-Stable Jordan Witness -/

section Witness

/-- Concrete `2 × 2` Jordan block `I + E₁₂` at eigenvalue `1`, positive stable and
non-diagonalizable. -/
def matrixGammaJordanWitness : Matrix (Fin 2) (Fin 2) ℂ :=
  algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) 1 + TauCeti.superdiagonalShift 2

/-- Definitional unfolding of `Matrix.matrixGammaJordanWitness`. -/
theorem matrixGammaJordanWitness_def :
    matrixGammaJordanWitness =
      algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) 1 + TauCeti.superdiagonalShift 2 := by
  rw [matrixGammaJordanWitness]

/-- Entrywise evaluation of `Matrix.matrixGammaJordanWitness`. -/
@[simp]
theorem matrixGammaJordanWitness_apply (i j : Fin 2) :
    matrixGammaJordanWitness i j = if (i : ℕ) ≤ (j : ℕ) then (1 : ℂ) else 0 := by
  rw [matrixGammaJordanWitness_def, Matrix.add_apply, Algebra.algebraMap_eq_smul_one]
  fin_cases i <;> fin_cases j <;> simp [TauCeti.superdiagonalShift_apply]

/-- `Matrix.matrixGammaJordanWitness` is positive stable and non-normal, has invertible gamma and
Pochhammer symbols, and satisfies `gamma J * invGamma J = 1` with upper-right entry
`(invGamma J) 0 1 = deriv (fun z ↦ (Complex.Gamma z)⁻¹) 1`. -/
theorem matrixGammaJordanWitness_props :
    matrixGammaJordanWitness.IsPositiveStable ∧
      ¬ IsStarNormal matrixGammaJordanWitness ∧
      IsUnit (gamma matrixGammaJordanWitness).det ∧
      gamma matrixGammaJordanWitness * invGamma matrixGammaJordanWitness = 1 ∧
      invGamma matrixGammaJordanWitness 0 1 = deriv (fun z : ℂ ↦ (Complex.Gamma z)⁻¹) 1 := by
  let J := matrixGammaJordanWitness
  have hspec : spectrum ℂ J = {(1 : ℂ)} := by
    ext z
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det]
    have hdet : (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - J).det = (z - 1) * (z - 1) := by
      rw [Matrix.det_fin_two]
      simp [J]
    rw [hdet, isUnit_iff_ne_zero, not_not, mul_eq_zero, or_self, sub_eq_zero,
      Set.mem_singleton_iff]
  have hpos : J.IsPositiveStable := by
    rw [isPositiveStable_iff]
    intro z hz
    rw [hspec, Set.mem_singleton_iff] at hz
    rw [hz]; norm_num
  have hnot_norm : ¬ IsStarNormal J := by
    intro h
    have heq := congrFun (congrFun (star_comm_self' J) 0) 0
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two] at heq
    simp [J, star_apply] at heq
  have hne : ∀ z ∈ spectrum ℂ J, ∀ m : ℕ, z ≠ -(m : ℂ) := hpos.spectrum_ne_neg_natCast
  have h01 : invGamma J 0 1 = deriv (fun z : ℂ ↦ (Complex.Gamma z)⁻¹) 1 := by
    dsimp only [J]
    rw [invGamma_def, matrixGammaJordanWitness_def]
    exact entireEval_add_superdiagonalShift_apply_superdiag
      Complex.differentiable_one_div_Gamma 1 (i := 0) (j := 1) rfl
  exact ⟨hpos, hnot_norm, gamma_isUnit_det hne, gamma_mul_invGamma hne, h01⟩

end Witness

end Matrix
