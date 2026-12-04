module

public import PaperLib.Analysis.OrthogonalPolynomials.FormalMoment
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Support

import PaperLib.LinearAlgebra.Determinant.UpperHessenberg
import TauCeti.MeasureTheory.Measure.Support
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Algebra.Polynomial

/-!
# Positive-Definite Moment Functionals, Heine–Hankel Polynomials, and Favard's Theorem

This module develops the algebraic and measure-theoretic theory of positive-definite moment
functionals on $\mathbb{R}[X]$, monic orthogonal polynomials via the Heine–Hankel determinant
formula, their three-term recurrence and symmetric tridiagonal Jacobi matrices, and the algebraic
Favard theorem.

## Main declarations

* `Analysis.FavardChristoffelGauss.PositiveMomentFunctional`: strictly positive real linear
  functionals $L \colon \mathbb{R}[X] \to \mathbb{R}$ satisfying $L(p^2) > 0$ for all $p \neq 0$,
  together with moment sequences, positive-definite Hankel matrices `hankelMatrix`, strictly
  positive Hankel determinants `hankelDet`, and construction from finite measures with infinite
  support (`PositiveMomentFunctional.ofMeasure`).
* `Analysis.FavardChristoffelGauss.heineHankelPolyMatrix`,
  `Analysis.FavardChristoffelGauss.monicOrthogPoly`: the Heine–Hankel determinant construction of
  monic orthogonal polynomials, orthogonality, Hankel determinant norm-square ratio
  `hankelMomentDet_pos_ratio_normSq`, uniqueness (`monicOrthogPoly_unique`), and Gram–Schmidt
  projection identity (`monicOrthogPoly_eq_X_pow_sub_proj`).
* `Analysis.FavardChristoffelGauss.recurrenceAlpha`,
  `Analysis.FavardChristoffelGauss.recurrenceBeta`,
  `Analysis.FavardChristoffelGauss.monicOrthogPoly_threeTermRecurrence`,
  `Analysis.FavardChristoffelGauss.tridiagonalJacobiMatrix`,
  `Analysis.FavardChristoffelGauss.tridiagonalJacobiMatrix_charpoly_eq`: three-term recurrence
  coefficients, Hankel determinant ratio formula for $\beta_{n+1}$, equivalence with
  `PaperLib.Polynomial.monicThreeTerm`, and the symmetric tridiagonal Jacobi matrix whose
  characteristic
  polynomial equals the $n$-th monic orthogonal polynomial.
* `Analysis.FavardChristoffelGauss.PositiveMomentFunctional.ofFavard`,
  `Analysis.FavardChristoffelGauss.favard_exists_positiveFunctional_of_posBeta`,
  `Analysis.FavardChristoffelGauss.favard_unique_positiveFunctional`: algebraic Favard theorem and
  uniqueness of the moment functional from recurrence coefficients and total mass.
* `Analysis.FavardChristoffelGauss.positiveMomentFunctional_lebesgueIoo_witness`,
  `Analysis.FavardChristoffelGauss.not_positiveMomentFunctional_diracZero`: concrete Legendre
  non-vacuity witness on $(-1, 1)$ and negative sharpness witness for $\delta_0$.

All results are proved under standard Lean axioms.
-/

open scoped Polynomial BigOperators Topology
open Polynomial Matrix MeasureTheory

public section

open PaperLib.Polynomial

namespace Analysis.FavardChristoffelGauss

/-! ### Positive-definite moment functionals and Hankel matrices -/

/-- A positive-definite real moment functional on $\mathbb{R}[X]$: a real linear map
$L \colon \mathbb{R}[X] \to \mathbb{R}$ satisfying $L(p^2) > 0$ for every nonzero $p$. -/
structure PositiveMomentFunctional : Type where
  /-- The underlying $\mathbb{R}$-linear map $\mathbb{R}[X] \to \mathbb{R}$. -/
  toLinearMap : ℝ[X] →ₗ[ℝ] ℝ
  /-- Strict positivity on squares of nonzero polynomials. -/
  sq_pos : ∀ p : ℝ[X], p ≠ 0 → 0 < toLinearMap (p ^ 2)

namespace PositiveMomentFunctional

instance : DFunLike PositiveMomentFunctional ℝ[X] (fun _ ↦ ℝ) where
  coe L := L.toLinearMap
  coe_injective L₁ L₂ h := by
    cases L₁
    cases L₂
    congr 1
    exact DFunLike.coe_injective h

instance : LinearMapClass PositiveMomentFunctional ℝ ℝ[X] ℝ where
  map_add L := L.toLinearMap.map_add
  map_smulₛₗ L := L.toLinearMap.map_smul

/-- Evaluation of the underlying linear map equals function application. -/
@[simp, grind =]
theorem toLinearMap_apply (L : PositiveMomentFunctional) (p : ℝ[X]) :
    L.toLinearMap p = L p := by rfl

/-- Additivity of a positive moment functional. -/
theorem apply_add (L : PositiveMomentFunctional) (p q : ℝ[X]) :
    L (p + q) = L p + L q := map_add L p q

/-- Scalar homogeneity of a positive moment functional. -/
theorem apply_smul (L : PositiveMomentFunctional) (c : ℝ) (p : ℝ[X]) :
    L (c • p) = c * L p := map_smul L c p

/-- Evaluation of a positive moment functional on a constant polynomial. -/
@[simp, grind =]
theorem apply_C (L : PositiveMomentFunctional) (c : ℝ) : L (C c) = c * L 1 := by
  have hC : (C c : ℝ[X]) = c • (1 : ℝ[X]) := by simp [Algebra.smul_def]
  rw [hC, map_smul, smul_eq_mul]

/-- A positive moment functional is strictly positive on $1$. -/
theorem apply_one_pos (L : PositiveMomentFunctional) : 0 < L 1 := by
  simpa using L.sq_pos 1 one_ne_zero

/-- Strict positivity on squares of nonzero polynomials. -/
theorem apply_sq_pos (L : PositiveMomentFunctional) {p : ℝ[X]} (hp : p ≠ 0) :
    0 < L (p ^ 2) := L.sq_pos p hp

/-- Nonnegativity on squares of all polynomials. -/
theorem apply_sq_nonneg (L : PositiveMomentFunctional) (p : ℝ[X]) : 0 ≤ L (p ^ 2) := by
  by_cases hp : p = 0
  · simp [hp]
  · exact le_of_lt (L.apply_sq_pos hp)

/-- Extensionality for positive moment functionals: agreement on all monomials $X^n$. -/
@[ext]
theorem ext {L₁ L₂ : PositiveMomentFunctional}
    (h : ∀ n : ℕ, L₁ (X ^ n) = L₂ (X ^ n)) : L₁ = L₂ := by
  cases L₁ with
  | mk f₁ hf₁ =>
    cases L₂ with
    | mk f₂ hf₂ =>
      congr 1
      exact PaperLib.Polynomial.linearMap_ext_X_pow.mpr h

/-- The $n$-th moment $s_n = L(X^n)$ of a positive moment functional. -/
noncomputable def moment (L : PositiveMomentFunctional) (n : ℕ) : ℝ := L (X ^ n)

/-- Definitional formula for the moment sequence of a positive moment functional. -/
theorem moment_def (L : PositiveMomentFunctional) :
    L.moment = fun n ↦ L (X ^ n) := by rfl

/-- Evaluation of the $n$-th moment. -/
@[simp, grind =]
theorem moment_apply (L : PositiveMomentFunctional) (n : ℕ) :
    L.moment n = L (X ^ n) := by rfl

/-- The $n \times n$ Hankel moment matrix $(L(X^{i+j}))_{0 \le i, j < n}$. -/
noncomputable def hankelMatrix (L : PositiveMomentFunctional) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j : Fin n ↦ L.moment (i.1 + j.1)

/-- Definitional formula for the Hankel moment matrix. -/
theorem hankelMatrix_def (L : PositiveMomentFunctional) (n : ℕ) :
    L.hankelMatrix n = Matrix.of fun i j : Fin n ↦ L.moment (i.1 + j.1) := by rfl

/-- Entry formula for the Hankel moment matrix. -/
@[simp, grind =]
theorem hankelMatrix_apply (L : PositiveMomentFunctional) (n : ℕ) (i j : Fin n) :
    L.hankelMatrix n i j = L.moment (i.1 + j.1) := by rfl

/-- The Hankel moment matrix is symmetric. -/
theorem hankelMatrix_isSymm (L : PositiveMomentFunctional) (n : ℕ) :
    (L.hankelMatrix n).IsSymm := by
  ext i j
  simp [add_comm]

/-- The Hankel moment matrix is Hermitian (as a real symmetric matrix). -/
theorem hankelMatrix_isHermitian (L : PositiveMomentFunctional) (n : ℕ) :
    (L.hankelMatrix n).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (L.hankelMatrix_isSymm n).eq

private theorem quadraticForm_hankelMatrix (L : PositiveMomentFunctional) {n : ℕ}
    (v : Fin n → ℝ) :
    star v ⬝ᵥ (L.hankelMatrix n *ᵥ v) =
      L ((∑ i : Fin n, C (v i) * X ^ i.1) ^ 2) := by
  have hsq :
      (∑ i : Fin n, C (v i) * X ^ i.1) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, (v i * v j) • (X ^ (i.1 + j.1) : ℝ[X]) := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Algebra.smul_def, Polynomial.algebraMap_eq, pow_add, map_mul]
    ring
  rw [hsq, map_sum]
  simp only [map_sum, map_smul, smul_eq_mul, dotProduct, mulVec, star_trivial,
    hankelMatrix_apply, moment_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private theorem sum_C_mul_X_pow_ne_zero {n : ℕ} {v : Fin n → ℝ} (hv : v ≠ 0) :
    (∑ i : Fin n, C (v i) * X ^ i.1) ≠ 0 := by
  intro hzero
  apply hv
  funext k
  have hk := congrArg (Polynomial.lcoeff ℝ k.1) hzero
  rw [map_sum, map_zero] at hk
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow] at hk
  rw [Finset.sum_eq_single k] at hk
  · simpa using hk
  · intro b _ hbk
    have hne : k.1 ≠ b.1 := fun h ↦ hbk (Fin.ext h.symm)
    simp [hne]
  · intro hk'
    exact absurd (Finset.mem_univ k) hk'

/-- Every finite Hankel moment matrix of a positive moment functional is positive definite. -/
theorem hankelMatrix_posDef (L : PositiveMomentFunctional) (n : ℕ) :
    (L.hankelMatrix n).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨L.hankelMatrix_isHermitian n, fun v hv ↦ ?_⟩
  rw [quadraticForm_hankelMatrix]
  exact L.apply_sq_pos (sum_C_mul_X_pow_ne_zero hv)

/-- The $n$-th Hankel determinant $\Delta_n = \det(L(X^{i+j}))_{0 \le i, j < n}$. -/
noncomputable def hankelDet (L : PositiveMomentFunctional) (n : ℕ) : ℝ :=
  (L.hankelMatrix n).det

/-- Definitional formula for the $n$-th Hankel determinant. -/
theorem hankelDet_def (L : PositiveMomentFunctional) (n : ℕ) :
    L.hankelDet n = (L.hankelMatrix n).det := by rfl

/-- The $0$-th Hankel determinant is $1$. -/
@[simp, grind =]
theorem hankelDet_zero (L : PositiveMomentFunctional) : L.hankelDet 0 = 1 := by
  simp [hankelDet]

/-- The $1$-st Hankel determinant is $L(1)$. -/
@[simp, grind =]
theorem hankelDet_one (L : PositiveMomentFunctional) : L.hankelDet 1 = L 1 := by
  simp [hankelDet]

/-- Every Hankel determinant of a positive moment functional is strictly positive. -/
theorem hankelDet_pos (L : PositiveMomentFunctional) (n : ℕ) : 0 < L.hankelDet n :=
  (L.hankelMatrix_posDef n).det_pos

private theorem integrable_eval_of_moments (μ : Measure ℝ)
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ) (p : ℝ[X]) :
    Integrable (fun x : ℝ ↦ p.eval x) μ := by
  have heq : (fun x : ℝ ↦ p.eval x) = fun x : ℝ ↦
      ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * x ^ i := by
    funext x
    exact Polynomial.eval_eq_sum_range x
  rw [heq]
  induction Finset.range (p.natDegree + 1) using Finset.induction_on with
  | empty =>
    simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact ((hmom a).const_mul (p.coeff a)).add ih

private theorem integral_eval_sq_pos (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ)
    (hinf : (Measure.support μ).Infinite) {p : ℝ[X]} (hp : p ≠ 0) :
    0 < ∫ x : ℝ, (p ^ 2).eval x ∂μ := by
  have hne : (Measure.support μ \ (p.roots.toFinset : Set ℝ)).Nonempty :=
    (hinf.sdiff (Finset.finite_toSet _)).nonempty
  obtain ⟨x₀, hx₀_supp, hx₀_not_root⟩ := hne
  have hx₀_ne : p.eval x₀ ≠ 0 := by
    intro h0
    apply hx₀_not_root
    simp only [Finset.mem_coe, Multiset.mem_toFinset]
    exact (Polynomial.mem_roots hp).mpr h0
  have hc_pos : 0 < p.eval x₀ ^ 2 / 2 := by positivity
  set c : ℝ := p.eval x₀ ^ 2 / 2
  set U : Set ℝ := {x : ℝ | c < p.eval x ^ 2}
  have hU_open : IsOpen U :=
    isOpen_lt continuous_const ((Polynomial.continuous p).pow 2)
  have hx₀_mem : x₀ ∈ U := by
    change p.eval x₀ ^ 2 / 2 < p.eval x₀ ^ 2
    have hsq : 0 < p.eval x₀ ^ 2 := sq_pos_of_ne_zero hx₀_ne
    linarith
  have hμU_pos : 0 < μ U := by
    rw [Measure.mem_support_iff] at hx₀_supp
    have hnhds : U ∈ 𝓝 x₀ := hU_open.mem_nhds hx₀_mem
    have hfreq := hx₀_supp
    rw [Filter.frequently_smallSets] at hfreq
    obtain ⟨V, hVU, hVpos⟩ := hfreq U hnhds
    exact lt_of_lt_of_le hVpos (measure_mono hVU)
  have hμU_real_pos : 0 < μ.real U :=
    ENNReal.toReal_pos (ne_of_gt hμU_pos) (measure_ne_top μ U)
  have hint : Integrable (fun x : ℝ ↦ (p ^ 2).eval x) μ :=
    integrable_eval_of_moments μ hmom (p ^ 2)
  have hnonneg : 0 ≤ fun x : ℝ ↦ (p ^ 2).eval x := fun x ↦ by
    simp [Polynomial.eval_pow, sq_nonneg]
  have hstep1 : ∫ x in U, (p ^ 2).eval x ∂μ ≤ ∫ x : ℝ, (p ^ 2).eval x ∂μ :=
    setIntegral_le_integral hint (Filter.Eventually.of_forall hnonneg)
  have hstep2 : c * μ.real U ≤ ∫ x in U, (p ^ 2).eval x ∂μ := by
    have hconst : ∫ _ in U, c ∂μ = c * μ.real U := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [← hconst]
    refine setIntegral_mono_on (integrableOn_const (measure_ne_top μ U))
      hint.integrableOn hU_open.measurableSet fun x hx ↦ ?_
    simpa [Polynomial.eval_pow] using le_of_lt hx
  have hprod_pos : 0 < c * μ.real U := mul_pos hc_pos hμU_real_pos
  linarith

/-- Construct a positive moment functional by integration against a finite Borel measure on
$\mathbb{R}$ with finite moments of all orders and infinite topological support. -/
noncomputable def ofMeasure (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ)
    (hinf : (Measure.support μ).Infinite) : PositiveMomentFunctional where
  toLinearMap :=
    { toFun := fun p ↦ ∫ x : ℝ, p.eval x ∂μ
      map_add' := fun p q ↦ by
        simp only [Polynomial.eval_add]
        exact integral_add (integrable_eval_of_moments μ hmom p)
          (integrable_eval_of_moments μ hmom q)
      map_smul' := fun c p ↦ by
        simp only [Polynomial.eval_smul, smul_eq_mul, RingHom.id_apply]
        exact integral_const_mul c (fun x : ℝ ↦ p.eval x) }
  sq_pos := fun _ hp ↦ integral_eval_sq_pos μ hmom hinf hp

/-- Evaluation of the moment functional induced by a measure. -/
@[simp, grind =]
theorem ofMeasure_apply (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ)
    (hinf : (Measure.support μ).Infinite) (p : ℝ[X]) :
    ofMeasure μ hmom hinf p = ∫ x : ℝ, p.eval x ∂μ := by rfl

end PositiveMomentFunctional

/-! ### Heine–Hankel determinant formula and monic orthogonal polynomials -/

private theorem degree_C_mul_le' (c : ℝ) (p : ℝ[X]) : (C c * p).degree ≤ p.degree := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [Polynomial.degree_C_mul hc]

private theorem degree_sub_lt_of_monic_natDegree_eq {n : ℕ} {p q : ℝ[X]}
    (hp : p.Monic) (hq : q.Monic) (hdp : p.natDegree = n) (hdq : q.natDegree = n) :
    (p - q).degree < (n : WithBot ℕ) := by
  by_cases h0 : p - q = 0
  · simp [h0]
  · have hle : (p - q).natDegree ≤ n :=
      (Polynomial.natDegree_sub_le p q).trans (by rw [hdp, hdq, max_self])
    have hlt : (p - q).natDegree < n := by
      refine lt_of_le_of_ne hle fun heq ↦ ?_
      have hcoeff : (p - q).coeff n = 0 := by
        rw [Polynomial.coeff_sub]
        have h1 : p.coeff n = 1 := by simpa [hdp] using hp.coeff_natDegree
        have h2 : q.coeff n = 1 := by simpa [hdq] using hq.coeff_natDegree
        rw [h1, h2, sub_self]
      have hne : (p - q).coeff (p - q).natDegree ≠ 0 :=
        Polynomial.leadingCoeff_ne_zero.mpr h0
      rw [heq] at hne
      exact hne hcoeff
    rw [Polynomial.degree_eq_natDegree h0]
    exact WithBot.coe_lt_coe.mpr hlt

/-- The $(n + 1) \times (n + 1)$ Heine–Hankel polynomial matrix whose first $n$ rows are constant
Hankel moment rows and whose last row is $(1, X, \dots, X^n)$. -/
noncomputable def heineHankelPolyMatrix (L : PositiveMomentFunctional) (n : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ[X] :=
  Matrix.of fun i j : Fin (n + 1) ↦
    if (i : ℕ) < n then C (L.moment (i.1 + j.1)) else X ^ j.1

/-- Definitional formula for the Heine–Hankel polynomial matrix. -/
theorem heineHankelPolyMatrix_def (L : PositiveMomentFunctional) (n : ℕ) :
    heineHankelPolyMatrix L n = Matrix.of fun i j : Fin (n + 1) ↦
      if (i : ℕ) < n then C (L.moment (i.1 + j.1)) else X ^ j.1 := by rfl

/-- Entries in the first $n$ rows of the Heine–Hankel polynomial matrix are constant moments. -/
@[simp, grind =]
theorem heineHankelPolyMatrix_apply_castSucc (L : PositiveMomentFunctional) (n : ℕ)
    (i : Fin n) (j : Fin (n + 1)) :
    heineHankelPolyMatrix L n i.castSucc j = C (L.moment (i.1 + j.1)) := by
  simp [heineHankelPolyMatrix, i.isLt]

/-- Entries in the last row of the Heine–Hankel polynomial matrix are the monomials $X^j$. -/
@[simp, grind =]
theorem heineHankelPolyMatrix_apply_last (L : PositiveMomentFunctional) (n : ℕ)
    (j : Fin (n + 1)) :
    heineHankelPolyMatrix L n (Fin.last n) j = X ^ j.1 := by
  simp [heineHankelPolyMatrix]

private noncomputable def heineMinorMatrix (L : PositiveMomentFunctional) (n : ℕ)
    (j : Fin (n + 1)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i k : Fin n ↦ L.moment (i.1 + (j.succAbove k).1)

private theorem heineHankelPolyMatrix_submatrix_last (L : PositiveMomentFunctional) (n : ℕ)
    (j : Fin (n + 1)) :
    (heineHankelPolyMatrix L n).submatrix (Fin.last n).succAbove j.succAbove =
      (heineMinorMatrix L n j).map C := by
  ext i k
  simp [Matrix.submatrix, Fin.succAbove_last, heineMinorMatrix]

private theorem heineMinorMatrix_last (L : PositiveMomentFunctional) (n : ℕ) :
    heineMinorMatrix L n (Fin.last n) = L.hankelMatrix n := by
  ext i k
  simp [heineMinorMatrix, Fin.succAbove_last]

private theorem det_heineHankelPolyMatrix_eq_sum (L : PositiveMomentFunctional) (n : ℕ) :
    (heineHankelPolyMatrix L n).det =
      ∑ j : Fin (n + 1),
        C ((-1 : ℝ) ^ (n + j.1) * (heineMinorMatrix L n j).det) * X ^ j.1 := by
  rw [Matrix.det_succ_row (heineHankelPolyMatrix L n) (Fin.last n)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hmap : ((heineMinorMatrix L n j).map C).det = C (heineMinorMatrix L n j).det := by
    simpa using (RingHom.map_det C (heineMinorMatrix L n j)).symm
  rw [heineHankelPolyMatrix_apply_last, heineHankelPolyMatrix_submatrix_last, hmap]
  simp only [Fin.val_last, map_mul, map_pow, map_neg, map_one]
  ring

private theorem det_heineHankelPolyMatrix_eq_lead_add (L : PositiveMomentFunctional) (n : ℕ) :
    (heineHankelPolyMatrix L n).det =
      C (L.hankelDet n) * X ^ n +
        ∑ j : Fin n,
          C ((-1 : ℝ) ^ (n + j.1) * (heineMinorMatrix L n j.castSucc).det) * X ^ j.1 := by
  rw [det_heineHankelPolyMatrix_eq_sum, Fin.sum_univ_castSucc]
  simp only [Fin.val_last, Fin.val_castSucc, heineMinorMatrix_last]
  have hsign : (-1 : ℝ) ^ (n + n) = 1 := by
    rw [← two_mul, pow_mul]
    norm_num
  rw [hsign, one_mul]
  change _ + C (L.hankelDet n) * X ^ n = _
  ring

private theorem degree_sum_lower_lt (L : PositiveMomentFunctional) (n : ℕ) :
    (∑ j : Fin n,
      C ((-1 : ℝ) ^ (n + j.1) * (heineMinorMatrix L n j.castSucc).det) * X ^ j.1).degree <
      (n : WithBot ℕ) := by
  refine (Polynomial.degree_sum_le _ _).trans_lt ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun j _ ↦ ?_
  refine (Polynomial.degree_C_mul_X_pow_le j.1 _).trans_lt ?_
  exact WithBot.coe_lt_coe.mpr j.isLt

private noncomputable def hankelAugMatrix (L : PositiveMomentFunctional) (n k : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j : Fin (n + 1) ↦
    if (i : ℕ) < n then L.moment (i.1 + j.1) else L.moment (k + j.1)

private theorem apply_det_heineHankelPolyMatrix_mul_X_pow (L : PositiveMomentFunctional)
    (n k : ℕ) :
    L ((heineHankelPolyMatrix L n).det * X ^ k) = (hankelAugMatrix L n k).det := by
  rw [det_heineHankelPolyMatrix_eq_sum, Finset.sum_mul, map_sum]
  rw [Matrix.det_succ_row (hankelAugMatrix L n k) (Fin.last n)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsub :
      (hankelAugMatrix L n k).submatrix (Fin.last n).succAbove j.succAbove =
        heineMinorMatrix L n j := by
    ext i m
    simp [Matrix.submatrix, Fin.succAbove_last, hankelAugMatrix, heineMinorMatrix]
  rw [hsub]
  have hlast : hankelAugMatrix L n k (Fin.last n) j = L.moment (k + j.1) := by
    simp [hankelAugMatrix]
  rw [hlast]
  have hterm :
      C ((-1 : ℝ) ^ (n + j.1) * (heineMinorMatrix L n j).det) * X ^ j.1 * X ^ k =
        ((-1 : ℝ) ^ (n + j.1) * (heineMinorMatrix L n j).det) • (X ^ (k + j.1) : ℝ[X]) := by
    rw [Algebra.smul_def, Polynomial.algebraMap_eq, mul_assoc, ← pow_add, add_comm j.1 k]
  rw [hterm, map_smul, smul_eq_mul]
  simp only [Fin.val_last, PositiveMomentFunctional.moment_apply]
  ring

/-- The $n$-th monic orthogonal polynomial associated to a positive moment functional $L$,
defined via the Heine–Hankel determinant formula
$P_n(X) = \Delta_n^{-1} \det H_n(X)$. -/
noncomputable def monicOrthogPoly (L : PositiveMomentFunctional) (n : ℕ) : ℝ[X] :=
  C (L.hankelDet n)⁻¹ * (heineHankelPolyMatrix L n).det

/-- Definitional formula for the $n$-th monic orthogonal polynomial. -/
theorem monicOrthogPoly_def (L : PositiveMomentFunctional) (n : ℕ) :
    monicOrthogPoly L n = C (L.hankelDet n)⁻¹ * (heineHankelPolyMatrix L n).det := by rfl

private theorem monicOrthogPoly_eq_X_pow_add (L : PositiveMomentFunctional) (n : ℕ) :
    monicOrthogPoly L n =
      X ^ n + C (L.hankelDet n)⁻¹ *
        ∑ j : Fin n,
          C ((-1 : ℝ) ^ (n + j.1) * (heineMinorMatrix L n j.castSucc).det) * X ^ j.1 := by
  rw [monicOrthogPoly_def, det_heineHankelPolyMatrix_eq_lead_add, mul_add, ← mul_assoc,
    ← map_mul, inv_mul_cancel₀ (ne_of_gt (L.hankelDet_pos n)), map_one, one_mul]

/-- The $0$-th monic orthogonal polynomial is $1$. -/
@[simp, grind =]
theorem monicOrthogPoly_zero (L : PositiveMomentFunctional) :
    monicOrthogPoly L 0 = 1 := by
  simp [monicOrthogPoly_eq_X_pow_add]

/-- Every polynomial `monicOrthogPoly L n` is monic. -/
theorem monicOrthogPoly_monic (L : PositiveMomentFunctional) (n : ℕ) :
    (monicOrthogPoly L n).Monic := by
  rw [monicOrthogPoly_eq_X_pow_add]
  have hdeg :
      (C (L.hankelDet n)⁻¹ *
        ∑ j : Fin n,
          C ((-1 : ℝ) ^ (n + j.1) * (heineMinorMatrix L n j.castSucc).det) * X ^ j.1).degree <
        (X ^ n : ℝ[X]).degree := by
    rw [Polynomial.degree_X_pow]
    exact (degree_C_mul_le' _ _).trans_lt (degree_sum_lower_lt L n)
  exact (Polynomial.monic_X_pow n).add_of_left hdeg

/-- The natural degree of `monicOrthogPoly L n` is $n$. -/
theorem natDegree_monicOrthogPoly (L : PositiveMomentFunctional) (n : ℕ) :
    (monicOrthogPoly L n).natDegree = n := by
  rw [monicOrthogPoly_eq_X_pow_add]
  have hdeg :
      (C (L.hankelDet n)⁻¹ *
        ∑ j : Fin n,
          C ((-1 : ℝ) ^ (n + j.1) * (heineMinorMatrix L n j.castSucc).det) * X ^ j.1).degree <
        (X ^ n : ℝ[X]).degree := by
    rw [Polynomial.degree_X_pow]
    exact (degree_C_mul_le' _ _).trans_lt (degree_sum_lower_lt L n)
  rw [Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_add_eq_left_of_degree_lt hdeg),
    Polynomial.natDegree_X_pow]

/-- Every polynomial `monicOrthogPoly L n` is nonzero. -/
theorem monicOrthogPoly_ne_zero (L : PositiveMomentFunctional) (n : ℕ) :
    monicOrthogPoly L n ≠ 0 :=
  (monicOrthogPoly_monic L n).ne_zero

/-- Orthogonality of `monicOrthogPoly L n` against all monomials $X^k$ with $k < n$. -/
theorem apply_monicOrthogPoly_mul_X_pow_eq_zero (L : PositiveMomentFunctional) {n k : ℕ}
    (hk : k < n) : L (monicOrthogPoly L n * X ^ k) = 0 := by
  rw [monicOrthogPoly_def, mul_assoc, ← Polynomial.smul_eq_C_mul, map_smul, smul_eq_mul,
    apply_det_heineHankelPolyMatrix_mul_X_pow]
  have hdet : (hankelAugMatrix L n k).det = 0 := by
    refine Matrix.det_zero_of_row_eq (i := (⟨k, hk⟩ : Fin n).castSucc) (j := Fin.last n) ?_ ?_
    · intro h
      have := congrArg Fin.val h
      simp at this
      omega
    · ext j
      simp [hankelAugMatrix, hk]
  rw [hdet, mul_zero]

/-- Orthogonality of `monicOrthogPoly L n` against every polynomial of degree $< n$. -/
theorem apply_monicOrthogPoly_mul_eq_zero_of_degree_lt (L : PositiveMomentFunctional) {n : ℕ}
    {q : ℝ[X]} (hq : q.degree < n) : L (monicOrthogPoly L n * q) = 0 := by
  have horth : ∀ j < n, L.toLinearMap (X ^ j * monicOrthogPoly L n) = 0 := by
    intro j hj
    rw [mul_comm, PositiveMomentFunctional.toLinearMap_apply]
    exact apply_monicOrthogPoly_mul_X_pow_eq_zero L hj
  simpa [PositiveMomentFunctional.toLinearMap_apply] using
    PaperLib.Polynomial.apply_mul_eq_zero_of_forall_lt_X_pow horth hq

/-- Orthogonality and squared norm formula for `monicOrthogPoly L`:
$L(P_m P_n) = \delta_{m, n} \Delta_{n+1} / \Delta_n$. -/
theorem apply_monicOrthogPoly_mul (L : PositiveMomentFunctional) (m n : ℕ) :
    L (monicOrthogPoly L m * monicOrthogPoly L n) =
      if m = n then L.hankelDet (n + 1) / L.hankelDet n else 0 := by
  by_cases hmn : m = n
  · subst hmn
    simp only [↓reduceIte]
    have hdiff_deg : (monicOrthogPoly L m - X ^ m).degree < (m : WithBot ℕ) :=
      degree_sub_lt_of_monic_natDegree_eq (monicOrthogPoly_monic L m) (Polynomial.monic_X_pow m)
        (natDegree_monicOrthogPoly L m) (Polynomial.natDegree_X_pow m)
    have hzero : L (monicOrthogPoly L m * (monicOrthogPoly L m - X ^ m)) = 0 :=
      apply_monicOrthogPoly_mul_eq_zero_of_degree_lt L hdiff_deg
    have hmul :
        L (monicOrthogPoly L m * monicOrthogPoly L m) = L (monicOrthogPoly L m * X ^ m) := by
      rw [mul_sub, map_sub] at hzero
      linarith
    rw [hmul, monicOrthogPoly_def, mul_assoc, ← Polynomial.smul_eq_C_mul, map_smul, smul_eq_mul,
      apply_det_heineHankelPolyMatrix_mul_X_pow]
    have haug : hankelAugMatrix L m m = L.hankelMatrix (m + 1) := by
      ext i j
      by_cases hi : (i : ℕ) < m
      · simp [hankelAugMatrix, hi]
      · have him : (i : ℕ) = m := by omega
        simp [hankelAugMatrix, him]
    rw [haug, ← PositiveMomentFunctional.hankelDet_def, inv_mul_eq_div]
  · simp only [hmn, ↓reduceIte]
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · rw [mul_comm]
      refine apply_monicOrthogPoly_mul_eq_zero_of_degree_lt L ?_
      rw [Polynomial.degree_eq_natDegree (monicOrthogPoly_ne_zero L m),
        natDegree_monicOrthogPoly]
      exact WithBot.coe_lt_coe.mpr hlt
    · refine apply_monicOrthogPoly_mul_eq_zero_of_degree_lt L ?_
      rw [Polynomial.degree_eq_natDegree (monicOrthogPoly_ne_zero L n),
        natDegree_monicOrthogPoly]
      exact WithBot.coe_lt_coe.mpr hgt

/-- The squared norm $L(P_n^2)$ equals the Hankel determinant ratio $\Delta_{n+1} / \Delta_n$ and
is strictly positive. -/
theorem hankelMomentDet_pos_ratio_normSq (L : PositiveMomentFunctional) (n : ℕ) :
    L (monicOrthogPoly L n ^ 2) = L.hankelDet (n + 1) / L.hankelDet n ∧
      0 < L (monicOrthogPoly L n ^ 2) := by
  refine ⟨?_, L.apply_sq_pos (monicOrthogPoly_ne_zero L n)⟩
  rw [sq, apply_monicOrthogPoly_mul]
  simp

/-- Uniqueness of the $n$-th monic orthogonal polynomial: any monic polynomial of degree $n$
orthogonal to $1, X, \dots, X^{n-1}$ equals `monicOrthogPoly L n`. -/
theorem monicOrthogPoly_unique (L : PositiveMomentFunctional) {n : ℕ} {P : ℝ[X]}
    (hmon : P.Monic) (hdeg : P.natDegree = n)
    (horth : ∀ k < n, L (P * X ^ k) = 0) : P = monicOrthogPoly L n := by
  set Q : ℝ[X] := P - monicOrthogPoly L n
  have hQ_deg : Q.degree < (n : WithBot ℕ) :=
    degree_sub_lt_of_monic_natDegree_eq hmon (monicOrthogPoly_monic L n) hdeg
      (natDegree_monicOrthogPoly L n)
  have hQ_orth : ∀ k < n, L.toLinearMap (X ^ k * Q) = 0 := by
    intro k hk
    rw [PositiveMomentFunctional.toLinearMap_apply, mul_comm, sub_mul, map_sub,
      horth k hk, apply_monicOrthogPoly_mul_X_pow_eq_zero L hk, sub_zero]
  have hQ_sq : L (Q ^ 2) = 0 := by
    rw [sq]
    simpa [PositiveMomentFunctional.toLinearMap_apply] using
      PaperLib.Polynomial.apply_mul_eq_zero_of_forall_lt_X_pow hQ_orth hQ_deg
  by_contra hne
  have hQ0 : Q ≠ 0 := sub_ne_zero.mpr hne
  linarith [L.apply_sq_pos hQ0]

private theorem apply_mul_eq_zero_of_orthog_monic (L : PositiveMomentFunctional) {n : ℕ}
    {R : ℝ[X]} (horth : ∀ k < n, L (R * monicOrthogPoly L k) = 0) {q : ℝ[X]}
    (hq : q.degree < (n : WithBot ℕ)) : L (R * q) = 0 := by
  suffices ∀ d : ℕ, d < n → ∀ q : ℝ[X], q.natDegree ≤ d → L (R * q) = 0 by
    by_cases hq0 : q = 0
    · simp [hq0]
    · have hlt : q.natDegree < n := by
        rw [Polynomial.degree_eq_natDegree hq0] at hq
        exact WithBot.coe_lt_coe.mp hq
      exact this q.natDegree hlt q le_rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hdn q hqd
    by_cases hq0 : q = 0
    · simp [hq0]
    · set m : ℕ := q.natDegree
      have hmn : m < n := lt_of_le_of_lt hqd hdn
      set q' : ℝ[X] := q - C q.leadingCoeff * monicOrthogPoly L m
      have hq'_zero : L (R * q') = 0 := by
        by_cases hq'0 : q' = 0
        · simp [hq'0]
        · have hlt : q'.natDegree < m := by
            have hle : q'.natDegree ≤ m := by
              refine (Polynomial.natDegree_sub_le _ _).trans (max_le le_rfl ?_)
              exact (Polynomial.natDegree_C_mul_le _ _).trans (natDegree_monicOrthogPoly L m).le
            refine lt_of_le_of_ne hle fun heq ↦ ?_
            have hcoeff : q'.coeff m = 0 := by
              rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
              have h1 : (monicOrthogPoly L m).coeff m = 1 := by
                simpa [natDegree_monicOrthogPoly] using
                  (monicOrthogPoly_monic L m).coeff_natDegree
              rw [h1, mul_one]
              exact sub_self _
            have hne : q'.coeff q'.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq'0
            rw [heq] at hne
            exact hne hcoeff
          exact ih q'.natDegree (lt_of_lt_of_le hlt hqd) (lt_trans hlt hmn) q' le_rfl
      have hsplit : R * q = R * q' + q.leadingCoeff • (R * monicOrthogPoly L m) := by
        dsimp [q']
        simp only [Polynomial.smul_eq_C_mul]
        ring
      rw [hsplit, map_add, map_smul, smul_eq_mul, hq'_zero, horth m hmn, mul_zero, add_zero]

/-- Gram–Schmidt orthogonalization formula for the monic orthogonal polynomials:
$P_n = X^n - \sum_{k=0}^{n-1} \frac{L(X^n P_k)}{L(P_k^2)} P_k$. -/
theorem monicOrthogPoly_eq_X_pow_sub_proj (L : PositiveMomentFunctional) (n : ℕ) :
    monicOrthogPoly L n =
      X ^ n - ∑ k ∈ Finset.range n,
        C (L (X ^ n * monicOrthogPoly L k) / L (monicOrthogPoly L k ^ 2)) *
          monicOrthogPoly L k := by
  set S : ℝ[X] := ∑ k ∈ Finset.range n,
    C (L (X ^ n * monicOrthogPoly L k) / L (monicOrthogPoly L k ^ 2)) *
      monicOrthogPoly L k
  have hS_deg : S.degree < (n : WithBot ℕ) := by
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun k hk ↦ ?_
    refine (degree_C_mul_le' _ _).trans_lt ?_
    rw [Polynomial.degree_eq_natDegree (monicOrthogPoly_ne_zero L k),
      natDegree_monicOrthogPoly]
    exact WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hk)
  have hS_deg' : S.degree < (X ^ n : ℝ[X]).degree := by
    rwa [Polynomial.degree_X_pow]
  have hmon : (X ^ n - S).Monic := (Polynomial.monic_X_pow n).sub_of_left hS_deg'
  have hdeg : (X ^ n - S).natDegree = n := by
    have hneg : (-S).degree < (X ^ n : ℝ[X]).degree := by
      rwa [Polynomial.degree_neg]
    rw [sub_eq_add_neg,
      Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_add_eq_left_of_degree_lt hneg),
      Polynomial.natDegree_X_pow]
  have horth_P : ∀ j < n, L ((X ^ n - S) * monicOrthogPoly L j) = 0 := by
    intro j hj
    rw [sub_mul, map_sub]
    have hsum :
        L (S * monicOrthogPoly L j) = L (X ^ n * monicOrthogPoly L j) := by
      rw [Finset.sum_mul, map_sum, Finset.sum_eq_single j]
      · rw [mul_assoc, ← Polynomial.smul_eq_C_mul, map_smul, smul_eq_mul, ← sq,
          div_mul_cancel₀ _ (ne_of_gt (L.apply_sq_pos (monicOrthogPoly_ne_zero L j)))]
      · intro k _ hkj
        rw [mul_assoc, ← Polynomial.smul_eq_C_mul, map_smul, smul_eq_mul,
          apply_monicOrthogPoly_mul]
        simp [hkj]
      · intro hj'
        exact absurd (Finset.mem_range.mpr hj) hj'
    rw [hsum, sub_self]
  refine (monicOrthogPoly_unique L hmon hdeg fun k hk ↦ ?_).symm
  refine apply_mul_eq_zero_of_orthog_monic L horth_P ?_
  rw [Polynomial.degree_X_pow]
  exact WithBot.coe_lt_coe.mpr hk

/-! ### Three-term recurrence and symmetric tridiagonal Jacobi matrices -/

/-- The diagonal three-term recurrence coefficient
$\alpha_n = L(X P_n^2) / L(P_n^2)$. -/
noncomputable def recurrenceAlpha (L : PositiveMomentFunctional) (n : ℕ) : ℝ :=
  L (X * monicOrthogPoly L n ^ 2) / L (monicOrthogPoly L n ^ 2)

/-- Definitional formula for `recurrenceAlpha`. -/
theorem recurrenceAlpha_def (L : PositiveMomentFunctional) (n : ℕ) :
    recurrenceAlpha L n = L (X * monicOrthogPoly L n ^ 2) / L (monicOrthogPoly L n ^ 2) := by rfl

/-- The off-diagonal three-term recurrence coefficient
$\beta_0 = 0$ and $\beta_n = L(P_n^2) / L(P_{n-1}^2)$ for $n \ge 1$. -/
noncomputable def recurrenceBeta (L : PositiveMomentFunctional) (n : ℕ) : ℝ :=
  if n = 0 then 0 else L (monicOrthogPoly L n ^ 2) / L (monicOrthogPoly L (n - 1) ^ 2)

/-- Definitional formula for `recurrenceBeta`. -/
theorem recurrenceBeta_def (L : PositiveMomentFunctional) (n : ℕ) :
    recurrenceBeta L n =
      if n = 0 then 0
      else L (monicOrthogPoly L n ^ 2) / L (monicOrthogPoly L (n - 1) ^ 2) := by rfl

/-- The $0$-th off-diagonal recurrence coefficient is $0$ by convention. -/
@[simp, grind =]
theorem recurrenceBeta_zero (L : PositiveMomentFunctional) : recurrenceBeta L 0 = 0 := by
  simp [recurrenceBeta]

/-- Recurrence coefficient $\beta_{n+1} = L(P_{n+1}^2) / L(P_n^2)$. -/
theorem recurrenceBeta_succ (L : PositiveMomentFunctional) (n : ℕ) :
    recurrenceBeta L (n + 1) =
      L (monicOrthogPoly L (n + 1) ^ 2) / L (monicOrthogPoly L n ^ 2) := by
  simp [recurrenceBeta]

/-- For $n \ge 1$, the off-diagonal recurrence coefficient $\beta_n$ is strictly positive. -/
theorem recurrenceBeta_pos (L : PositiveMomentFunctional) {n : ℕ} (hn : 1 ≤ n) :
    0 < recurrenceBeta L n := by
  have hn0 : n ≠ 0 := by omega
  rw [recurrenceBeta_def]
  simp only [hn0, ↓reduceIte]
  exact div_pos (L.apply_sq_pos (monicOrthogPoly_ne_zero L n))
    (L.apply_sq_pos (monicOrthogPoly_ne_zero L (n - 1)))

/-- Hankel determinant ratio formula:
$\beta_{n+1} = \Delta_{n+2} \Delta_n / \Delta_{n+1}^2$. -/
theorem recurrenceBeta_eq_hankelDet_ratio (L : PositiveMomentFunctional) (n : ℕ) :
    recurrenceBeta L (n + 1) =
      L.hankelDet (n + 2) * L.hankelDet n / L.hankelDet (n + 1) ^ 2 := by
  rw [recurrenceBeta_succ, (hankelMomentDet_pos_ratio_normSq L (n + 1)).1,
    (hankelMomentDet_pos_ratio_normSq L n).1]
  have h1 : L.hankelDet n ≠ 0 := ne_of_gt (L.hankelDet_pos n)
  have h2 : L.hankelDet (n + 1) ≠ 0 := ne_of_gt (L.hankelDet_pos (n + 1))
  field_simp [h1, h2]

private theorem apply_X_mul_monicOrthogPoly_succ (L : PositiveMomentFunctional) (m : ℕ) :
    L (X * monicOrthogPoly L (m + 1) * monicOrthogPoly L m) =
      L (monicOrthogPoly L (m + 1) ^ 2) := by
  have hmon1 : (X * monicOrthogPoly L m).Monic :=
    Polynomial.monic_X.mul (monicOrthogPoly_monic L m)
  have hdeg1 : (X * monicOrthogPoly L m).natDegree = m + 1 := by
    rw [Polynomial.natDegree_X_mul (monicOrthogPoly_ne_zero L m), natDegree_monicOrthogPoly]
  set D : ℝ[X] := X * monicOrthogPoly L m - monicOrthogPoly L (m + 1)
  have hD_deg : D.degree < ((m + 1 : ℕ) : WithBot ℕ) :=
    degree_sub_lt_of_monic_natDegree_eq hmon1 (monicOrthogPoly_monic L (m + 1)) hdeg1
      (natDegree_monicOrthogPoly L (m + 1))
  have hzero : L (monicOrthogPoly L (m + 1) * D) = 0 :=
    apply_monicOrthogPoly_mul_eq_zero_of_degree_lt L hD_deg
  have hident :
      X * monicOrthogPoly L (m + 1) * monicOrthogPoly L m - monicOrthogPoly L (m + 1) ^ 2 =
        monicOrthogPoly L (m + 1) * D := by
    dsimp [D]
    ring
  rw [← hident, map_sub] at hzero
  linarith

/-- The monic three-term recurrence:
$P_{n+1} = (X - \alpha_n) P_n - \beta_n P_{n-1}$ (with $\beta_0 = 0$). -/
theorem monicOrthogPoly_threeTermRecurrence (L : PositiveMomentFunctional) (n : ℕ) :
    monicOrthogPoly L (n + 1) =
      (X - C (recurrenceAlpha L n)) * monicOrthogPoly L n -
        C (recurrenceBeta L n) * monicOrthogPoly L (n - 1) := by
  set R : ℝ[X] := (X - C (recurrenceAlpha L n)) * monicOrthogPoly L n -
    C (recurrenceBeta L n) * monicOrthogPoly L (n - 1)
  have hlead_mon : (X * monicOrthogPoly L n).Monic :=
    Polynomial.monic_X.mul (monicOrthogPoly_monic L n)
  have hlead_deg : (X * monicOrthogPoly L n).degree = ((n + 1 : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hlead_mon.ne_zero,
      Polynomial.natDegree_X_mul (monicOrthogPoly_ne_zero L n), natDegree_monicOrthogPoly]
  have hrem_deg : (C (recurrenceAlpha L n) * monicOrthogPoly L n +
      C (recurrenceBeta L n) * monicOrthogPoly L (n -
        1)).degree < (X * monicOrthogPoly L n).degree := by
    rw [hlead_deg]
    refine (Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · refine (degree_C_mul_le' _ _).trans_lt ?_
      rw [Polynomial.degree_eq_natDegree (monicOrthogPoly_ne_zero L n), natDegree_monicOrthogPoly]
      exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self n)
    · refine (degree_C_mul_le' _ _).trans_lt ?_
      rw [Polynomial.degree_eq_natDegree (monicOrthogPoly_ne_zero L (n -
        1)), natDegree_monicOrthogPoly]
      exact WithBot.coe_lt_coe.mpr (by omega : n - 1 < n + 1)
  have hR_eq : R = X * monicOrthogPoly L n - (C (recurrenceAlpha L n) * monicOrthogPoly L n +
      C (recurrenceBeta L n) * monicOrthogPoly L (n - 1)) := by dsimp [R]; ring
  have hR_mon : R.Monic := hR_eq ▸ hlead_mon.sub_of_left hrem_deg
  have hR_deg : R.natDegree = n + 1 := by
    rw [hR_eq, sub_eq_add_neg, Polynomial.natDegree_eq_of_degree_eq
      (Polynomial.degree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_neg])),
      Polynomial.natDegree_X_mul (monicOrthogPoly_ne_zero L n), natDegree_monicOrthogPoly]
  have horth_P : ∀ k < n + 1, L (R * monicOrthogPoly L k) = 0 := by
    intro k hk
    have hexp : R * monicOrthogPoly L k = X * monicOrthogPoly L n * monicOrthogPoly L k -
        recurrenceAlpha L n • (monicOrthogPoly L n * monicOrthogPoly L k) -
        recurrenceBeta L n • (monicOrthogPoly L (n - 1) * monicOrthogPoly L k) := by
      dsimp [R]; simp only [Polynomial.smul_eq_C_mul]; ring
    rw [hexp, map_sub, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    by_cases hkn : k = n
    · subst hkn
      have ht1 : X * monicOrthogPoly L k * monicOrthogPoly L k = X * monicOrthogPoly L k ^ 2 := by
        ring
      have ht2 : monicOrthogPoly L k * monicOrthogPoly L k = monicOrthogPoly L k ^ 2 := by ring
      rw [ht1, ht2, recurrenceAlpha_def,
        div_mul_cancel₀ _ (ne_of_gt (L.apply_sq_pos (monicOrthogPoly_ne_zero L k))), sub_self]
      by_cases hk0 : k = 0
      · simp [hk0]
      · have hne : k - 1 ≠ k := by omega
        rw [apply_monicOrthogPoly_mul]; simp [hne]
    · cases n with
      | zero => omega
      | succ m =>
        simp only [Nat.add_sub_cancel]
        by_cases hkm : k = m
        · subst hkm
          rw [apply_X_mul_monicOrthogPoly_succ, apply_monicOrthogPoly_mul]
          simp only [Nat.succ_ne_self, ↓reduceIte, mul_zero, sub_zero]
          rw [← sq, recurrenceBeta_succ,
            div_mul_cancel₀ _ (ne_of_gt (L.apply_sq_pos (monicOrthogPoly_ne_zero L k))), sub_self]
        · have h1 : L (X * monicOrthogPoly L (m + 1) * monicOrthogPoly L k) = 0 := by
            rw [show X * monicOrthogPoly L (m + 1) * monicOrthogPoly L k =
              monicOrthogPoly L (m + 1) * (X * monicOrthogPoly L k) by ring]
            refine apply_monicOrthogPoly_mul_eq_zero_of_degree_lt L ?_
            rw [Polynomial.degree_eq_natDegree (mul_ne_zero Polynomial.X_ne_zero
              (monicOrthogPoly_ne_zero L k)),
              Polynomial.natDegree_X_mul (monicOrthogPoly_ne_zero L k), natDegree_monicOrthogPoly]
            exact WithBot.coe_lt_coe.mpr (by omega : k + 1 < m + 1)
          have h2 : L (monicOrthogPoly L (m + 1) * monicOrthogPoly L k) = 0 := by
            rw [apply_monicOrthogPoly_mul]; have hne : m + 1 ≠ k := by omega
            simp [hne]
          have h3 : L (monicOrthogPoly L m * monicOrthogPoly L k) = 0 := by
            rw [apply_monicOrthogPoly_mul]; have hne : m ≠ k := by omega
            simp [hne]
          rw [h1, h2, h3]; ring
  refine (monicOrthogPoly_unique L hR_mon hR_deg fun k hk ↦ ?_).symm
  refine apply_mul_eq_zero_of_orthog_monic L horth_P ?_
  rw [Polynomial.degree_X_pow]; exact WithBot.coe_lt_coe.mpr hk

/-- Two-step form of the monic three-term recurrence for $n \ge 0$:
$P_{n+2} = (X - \alpha_{n+1}) P_{n+1} - \beta_{n+1} P_n$. -/
theorem monicOrthogPoly_add_two (L : PositiveMomentFunctional) (n : ℕ) :
    monicOrthogPoly L (n + 2) =
      (X - C (recurrenceAlpha L (n + 1))) * monicOrthogPoly L (n + 1) -
        C (recurrenceBeta L (n + 1)) * monicOrthogPoly L n := by
  simpa using monicOrthogPoly_threeTermRecurrence L (n + 1)

/-- The Heine–Hankel monic orthogonal polynomials coincide with the canonical three-term
recurrence family `PaperLib.Polynomial.monicThreeTerm`. -/
theorem monicOrthogPoly_eq_monicThreeTerm (L : PositiveMomentFunctional) (n : ℕ) :
    monicOrthogPoly L n = monicThreeTerm (recurrenceAlpha L) (recurrenceBeta L) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [PaperLib.Polynomial.monicThreeTerm_zero]
    | 1 =>
      rw [monicOrthogPoly_threeTermRecurrence L 0, monicOrthogPoly_zero, recurrenceBeta_zero,
        map_zero, zero_mul, sub_zero, mul_one, PaperLib.Polynomial.monicThreeTerm_one]
    | m + 2 =>
      rw [monicOrthogPoly_add_two, PaperLib.Polynomial.monicThreeTerm_add_two,
        ih (m + 1) (by omega), ih m (by omega)]

/-- The $n \times n$ symmetric tridiagonal Jacobi matrix associated to recurrence coefficients
$(\alpha, \beta)$ with diagonal entries $\alpha_i$ and super- and sub-diagonal entries
$\sqrt{\beta_{k+1}}$. -/
noncomputable def tridiagonalJacobiMatrix (α β : ℕ → ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j : Fin n ↦
    if (i : ℕ) = j then α i
    else if (i : ℕ) + 1 = j then Real.sqrt (β (i.1 + 1))
    else if (i : ℕ) = (j : ℕ) + 1 then Real.sqrt (β (j.1 + 1))
    else 0

/-- Definitional formula for the symmetric tridiagonal Jacobi matrix. -/
theorem tridiagonalJacobiMatrix_def (α β : ℕ → ℝ) (n : ℕ) :
    tridiagonalJacobiMatrix α β n =
      Matrix.of fun i j : Fin n ↦
        if (i : ℕ) = j then α i
        else if (i : ℕ) + 1 = j then Real.sqrt (β (i.1 + 1))
        else if (i : ℕ) = (j : ℕ) + 1 then Real.sqrt (β (j.1 + 1))
        else 0 := by rfl

/-- Entry formula for the symmetric tridiagonal Jacobi matrix. -/
@[simp, grind =]
theorem tridiagonalJacobiMatrix_apply (α β : ℕ → ℝ) (n : ℕ) (i j : Fin n) :
    tridiagonalJacobiMatrix α β n i j =
      if (i : ℕ) = j then α i
      else if (i : ℕ) + 1 = j then Real.sqrt (β (i.1 + 1))
      else if (i : ℕ) = (j : ℕ) + 1 then Real.sqrt (β (j.1 + 1))
      else 0 := by rfl

private theorem tridiagonalJacobiMatrix_eq_tridiagonalMatrix (α β : ℕ → ℝ) (n : ℕ) :
    tridiagonalJacobiMatrix α β n =
      Matrix.tridiagonalMatrix (fun k ↦ Real.sqrt (β (k + 1))) α
        (fun k ↦ Real.sqrt (β (k + 1))) n := by
  ext i j
  simp [tridiagonalJacobiMatrix_apply, Matrix.tridiagonalMatrix_apply]

/-- The tridiagonal Jacobi matrix is symmetric. -/
theorem tridiagonalJacobiMatrix_isSymm (α β : ℕ → ℝ) (n : ℕ) :
    (tridiagonalJacobiMatrix α β n).IsSymm := by
  rw [tridiagonalJacobiMatrix_eq_tridiagonalMatrix]
  exact Matrix.tridiagonalMatrix_transpose _ _ _ _

/-- The tridiagonal Jacobi matrix is Hermitian. -/
theorem tridiagonalJacobiMatrix_isHermitian (α β : ℕ → ℝ) (n : ℕ) :
    (tridiagonalJacobiMatrix α β n).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (tridiagonalJacobiMatrix_isSymm α β n).eq

private theorem charmatrix_tridiagonalMatrix (a b c : ℕ → ℝ) (n : ℕ) :
    (Matrix.tridiagonalMatrix a b c n).charmatrix =
      Matrix.tridiagonalMatrix (fun k ↦ -C (a k)) (fun i ↦ X - C (b i)) (fun k ↦ -C (c k)) n := by
  ext i j
  simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply, Matrix.tridiagonalMatrix_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
    simp only [hij, ↓reduceIte, hne]; split_ifs <;> simp

private theorem charpoly_tridiagonalMatrix_zero (a b c : ℕ → ℝ) :
    (Matrix.tridiagonalMatrix a b c 0).charpoly = 1 := by
  rw [Matrix.charpoly, charmatrix_tridiagonalMatrix, Matrix.det_tridiagonalMatrix_zero]

private theorem charpoly_tridiagonalMatrix_one (a b c : ℕ → ℝ) :
    (Matrix.tridiagonalMatrix a b c 1).charpoly = X - C (b 0) := by
  rw [Matrix.charpoly, charmatrix_tridiagonalMatrix, Matrix.det_tridiagonalMatrix_one]

private theorem charpoly_tridiagonalMatrix_add_two (a b c : ℕ → ℝ) (n : ℕ) :
    (Matrix.tridiagonalMatrix a b c (n + 2)).charpoly =
      (X - C (b (n + 1))) * (Matrix.tridiagonalMatrix a b c (n + 1)).charpoly -
        C (a n * c n) * (Matrix.tridiagonalMatrix a b c n).charpoly := by
  simp only [Matrix.charpoly, charmatrix_tridiagonalMatrix, Matrix.det_tridiagonalMatrix_add_two,
    neg_mul_neg, map_mul]

/-- The characteristic polynomial of the $n \times n$ symmetric tridiagonal Jacobi matrix equals
the $n$-th monic three-term recurrence polynomial whenever $\beta_{k+1} \ge 0$ for all $k$. -/
theorem tridiagonalJacobiMatrix_charpoly_eq (α β : ℕ → ℝ)
    (hβ : ∀ k, 0 ≤ β (k + 1)) (n : ℕ) :
    (tridiagonalJacobiMatrix α β n).charpoly = PaperLib.Polynomial.monicThreeTerm α β n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 =>
      rw [tridiagonalJacobiMatrix_eq_tridiagonalMatrix,
        charpoly_tridiagonalMatrix_zero, PaperLib.Polynomial.monicThreeTerm_zero]
    | 1 =>
      rw [tridiagonalJacobiMatrix_eq_tridiagonalMatrix,
        charpoly_tridiagonalMatrix_one, PaperLib.Polynomial.monicThreeTerm_one]
    | k + 2 =>
      rw [tridiagonalJacobiMatrix_eq_tridiagonalMatrix,
        charpoly_tridiagonalMatrix_add_two, Real.mul_self_sqrt (hβ k),
        ← tridiagonalJacobiMatrix_eq_tridiagonalMatrix,
        ← tridiagonalJacobiMatrix_eq_tridiagonalMatrix,
        ih (k + 1) (by omega), ih k (by omega), PaperLib.Polynomial.monicThreeTerm_add_two]

/-- Corollary: the characteristic polynomial of the Jacobi matrix built from a positive moment
functional's recurrence coefficients equals its $n$-th monic orthogonal polynomial. -/
theorem tridiagonalJacobiMatrix_charpoly_monicOrthogPoly (L : PositiveMomentFunctional) (n : ℕ) :
    (tridiagonalJacobiMatrix (recurrenceAlpha L) (recurrenceBeta L) n).charpoly =
      monicOrthogPoly L n := by
  rw [tridiagonalJacobiMatrix_charpoly_eq _ _
    (fun k ↦ le_of_lt (recurrenceBeta_pos L (Nat.succ_pos k))),
    ← monicOrthogPoly_eq_monicThreeTerm]

/-! ### Algebraic Favard theorem -/

private noncomputable def favardMoment (α β : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => -∑ k : Fin (n + 1),
      (PaperLib.Polynomial.monicThreeTerm α β (n + 1)).coeff k.1 * favardMoment α β k.1

private noncomputable def favardLinearMap (α β : ℕ → ℝ) : ℝ[X] →ₗ[ℝ] ℝ :=
  PaperLib.Polynomial.momentFunctional (favardMoment α β)

private theorem favardLinearMap_eq_sum_range (α β : ℕ → ℝ) {p : ℝ[X]} {N : ℕ}
    (hN : p.natDegree < N) :
    favardLinearMap α β p = ∑ k ∈ Finset.range N, p.coeff k * favardMoment α β k := by
  rw [favardLinearMap, PaperLib.Polynomial.momentFunctional_apply]
  refine Finset.sum_subset (fun k hk ↦ Finset.mem_range.mpr
    (lt_of_le_of_lt (Polynomial.le_natDegree_of_mem_supp k hk) hN)) fun k _ hk ↦ ?_
  simp [Polynomial.notMem_support_iff.mp hk]

private theorem favardLinearMap_monicThreeTerm_zero (α β : ℕ → ℝ) :
    favardLinearMap α β (PaperLib.Polynomial.monicThreeTerm α β 0) = 1 := by
  simp [favardLinearMap, PaperLib.Polynomial.monicThreeTerm_zero, favardMoment]

private theorem favardLinearMap_monicThreeTerm_succ (α β : ℕ → ℝ) (n : ℕ) :
    favardLinearMap α β (PaperLib.Polynomial.monicThreeTerm α β (n + 1)) = 0 := by
  have hdeg := PaperLib.Polynomial.natDegree_monicThreeTerm α β (n + 1)
  rw [favardLinearMap_eq_sum_range α β (N := n + 2) (by omega), Finset.sum_range_succ]
  have hlead : (PaperLib.Polynomial.monicThreeTerm α β (n + 1)).coeff (n + 1) = 1 := by
    simpa [hdeg] using (PaperLib.Polynomial.monic_monicThreeTerm α β (n + 1)).coeff_natDegree
  rw [hlead, one_mul, favardMoment, ← Fin.sum_univ_eq_sum_range, add_neg_cancel]

private theorem X_mul_monicThreeTerm_eq (α β : ℕ → ℝ) (n : ℕ) :
    X * PaperLib.Polynomial.monicThreeTerm α β n =
      monicThreeTerm α β (n + 1) + C (α n) * monicThreeTerm α β n +
        if n = 0 then 0 else C (β n) * PaperLib.Polynomial.monicThreeTerm α β (n - 1) := by
  cases n with
  | zero => simp [PaperLib.Polynomial.monicThreeTerm_zero, PaperLib.Polynomial.monicThreeTerm_one]
  | succ m =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    rw [PaperLib.Polynomial.monicThreeTerm_add_two]; ring

private theorem favardLinearMap_monicThreeTerm_mul_le (α β : ℕ → ℝ) :
    ∀ k : ℕ, ∀ n : ℕ, k ≤ n →
      favardLinearMap α β (monicThreeTerm α β k * monicThreeTerm α β n) =
        if k = n then ∏ i ∈ Finset.range n, β (i + 1) else 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro n hkn
    cases k with
    | zero =>
      rw [PaperLib.Polynomial.monicThreeTerm_zero, one_mul]
      cases n with
      | zero => simpa [monicThreeTerm_zero] using favardLinearMap_monicThreeTerm_zero α β
      | succ m => simp [favardLinearMap_monicThreeTerm_succ]
    | succ j =>
      have hn0 : n ≠ 0 := by omega
      have hPj :
          PaperLib.Polynomial.monicThreeTerm α β (j + 1) =
            X * monicThreeTerm α β j - C (α j) * monicThreeTerm α β j -
              if j = 0 then 0 else C (β j) * PaperLib.Polynomial.monicThreeTerm α β (j - 1) := by
        have h := X_mul_monicThreeTerm_eq α β j; linear_combination -h
      have hXn :
          X * PaperLib.Polynomial.monicThreeTerm α β n =
            monicThreeTerm α β (n + 1) + C (α n) * monicThreeTerm α β n +
              C (β n) * PaperLib.Polynomial.monicThreeTerm α β (n - 1) := by
        simpa [hn0] using X_mul_monicThreeTerm_eq α β n
      have hprod :
          monicThreeTerm α β (j + 1) * monicThreeTerm α β n =
            monicThreeTerm α β j * monicThreeTerm α β (n + 1) +
              (α n - α j) • (monicThreeTerm α β j * monicThreeTerm α β n) +
              β n • (monicThreeTerm α β j * monicThreeTerm α β (n - 1)) -
              if j = 0 then 0 else β j •
                (monicThreeTerm α β (j - 1) * monicThreeTerm α β n) := by
        rw [hPj]
        have hmul_X :
            X * monicThreeTerm α β j * monicThreeTerm α β n =
              monicThreeTerm α β j * (X * monicThreeTerm α β n) := by ring
        split_ifs
        · simp only [sub_zero, Polynomial.smul_eq_C_mul]
          rw [sub_mul, hmul_X, hXn]; simp only [map_sub]; ring
        · simp only [Polynomial.smul_eq_C_mul]
          rw [sub_mul, sub_mul, hmul_X, hXn]; simp only [map_sub]; ring
      rw [hprod, map_sub, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have h1 : favardLinearMap α β (PaperLib.Polynomial.monicThreeTerm α β j *
          PaperLib.Polynomial.monicThreeTerm α β (n + 1)) = 0 := by
        rw [ih j (by omega) (n + 1) (by omega)]
        have hne : j ≠ n + 1 := by omega
        simp [hne]
      have h2 : favardLinearMap α β (PaperLib.Polynomial.monicThreeTerm α β j *
          PaperLib.Polynomial.monicThreeTerm α β n) = 0 := by
        rw [ih j (by omega) n (by omega)]
        have hne : j ≠ n := by omega
        simp [hne]
      have h3 := ih j (by omega) (n - 1) (by omega)
      have h4 : favardLinearMap α β (if j = 0 then 0 else β j •
          (monicThreeTerm α β (j - 1) * monicThreeTerm α β n)) = 0 := by
        split_ifs
        · simp
        · rw [map_smul, smul_eq_mul, ih (j - 1) (by omega) n (by omega)]
          have hne : j - 1 ≠ n := by omega
          simp [hne]
      rw [h1, h2, h3, h4, mul_zero, add_zero, zero_add, sub_zero]
      by_cases hjn : j + 1 = n
      · subst hjn; simp only [Nat.add_sub_cancel, ↓reduceIte, Finset.prod_range_succ, mul_comm]
      · have hne : j ≠ n - 1 := by omega
        simp [hjn, hne]

private theorem favardLinearMap_monicThreeTerm_mul (α β : ℕ → ℝ) (m n : ℕ) :
    favardLinearMap α β (monicThreeTerm α β m * monicThreeTerm α β n) =
      if m = n then ∏ i ∈ Finset.range n, β (i + 1) else 0 := by
  rcases le_total m n with hmn | hnm
  · exact favardLinearMap_monicThreeTerm_mul_le α β m n hmn
  · rw [mul_comm, favardLinearMap_monicThreeTerm_mul_le α β n m hnm]
    by_cases h : m = n
    · subst h; simp
    · simp [h, Ne.symm h]

private theorem exists_eq_sum_monicThreeTerm (α β : ℕ → ℝ) (p : ℝ[X]) :
    ∃ c : ℕ → ℝ,
      p = ∑ k ∈ Finset.range (p.natDegree + 1), C (c k) * PaperLib.Polynomial.monicThreeTerm α β k ∧
        (p ≠ 0 → c p.natDegree = p.leadingCoeff) := by
  suffices ∀ d : ℕ, ∀ p : ℝ[X], p.natDegree ≤ d →
      ∃ c : ℕ → ℝ,
        p = ∑ k ∈ Finset.range (d + 1), C (c k) * PaperLib.Polynomial.monicThreeTerm α β k ∧
          (p ≠ 0 → p.natDegree = d → c d = p.leadingCoeff) by
    obtain ⟨c, hc, hlead⟩ := this p.natDegree p le_rfl
    exact ⟨c, hc, fun hp ↦ hlead hp rfl⟩
  intro d
  induction d with
  | zero =>
    intro p hp
    refine ⟨fun _ ↦ p.coeff 0, ?_, fun _ _ ↦ by rw [Polynomial.leadingCoeff,
      Nat.eq_zero_of_le_zero hp]⟩
    simpa [PaperLib.Polynomial.monicThreeTerm_zero] using
      Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hp)
  | succ d ih =>
    intro p hp
    set a : ℝ := p.coeff (d + 1)
    set q : ℝ[X] := p - C a * PaperLib.Polynomial.monicThreeTerm α β (d + 1)
    have hq_deg : q.natDegree ≤ d := by
      have hle : q.natDegree ≤ d + 1 := (Polynomial.natDegree_sub_le _ _).trans (max_le hp
        ((Polynomial.natDegree_C_mul_le _ _).trans
          (PaperLib.Polynomial.natDegree_monicThreeTerm α β (d + 1)).le))
      by_cases hq0 : q = 0
      · simp [hq0]
      · refine Nat.lt_succ_iff.mp (lt_of_le_of_ne hle fun heq ↦ ?_)
        have h1 : (PaperLib.Polynomial.monicThreeTerm α β (d + 1)).coeff (d + 1) = 1 := by
          simpa [PaperLib.Polynomial.natDegree_monicThreeTerm] using
            (PaperLib.Polynomial.monic_monicThreeTerm α β (d + 1)).coeff_natDegree
        have hne : q.coeff q.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq0
        rw [heq] at hne
        exact hne (by simp [q, a, h1])
    obtain ⟨c, hq_eq, _⟩ := ih q hq_deg
    refine ⟨fun k ↦ if k =
      d + 1 then a else c k, ?_, fun _ hdeg ↦ by simp [a, Polynomial.leadingCoeff, hdeg]⟩
    rw [Finset.sum_range_succ]; simp only [↓reduceIte]
    have hsum :
        ∑ k ∈ Finset.range (d + 1),
            C (if k = d + 1 then a else c k) * PaperLib.Polynomial.monicThreeTerm α β k =
          ∑ k ∈ Finset.range (d + 1), C (c k) * PaperLib.Polynomial.monicThreeTerm α β k :=
      Finset.sum_congr rfl fun k hk ↦ by simp [ne_of_lt (Finset.mem_range.mp hk)]
    rw [hsum, ← hq_eq]; dsimp [q]; ring

private theorem favardLinearMap_sq_pos {α β : ℕ → ℝ} (hβ : ∀ k, 0 < β (k + 1)) {p : ℝ[X]}
    (hp : p ≠ 0) : 0 < favardLinearMap α β (p ^ 2) := by
  obtain ⟨c, hp_eq, hlead⟩ := exists_eq_sum_monicThreeTerm α β p
  let d : ℕ := p.natDegree
  have hp_eq' : p = ∑ k ∈ Finset.range (d + 1), C (c k) * monicThreeTerm α β k := hp_eq
  have hsq :
      favardLinearMap α β (p ^ 2) =
        ∑ k ∈ Finset.range (d + 1), (c k) ^ 2 * ∏ i ∈ Finset.range k, β (i + 1) := by
    rw [sq, hp_eq', Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mul_sum, map_sum, Finset.sum_eq_single k]
    · have hterm :
          C (c k) * PaperLib.Polynomial.monicThreeTerm α β k *
              (C (c k) * PaperLib.Polynomial.monicThreeTerm α β k) =
            (c k ^ 2) • (monicThreeTerm α β k * monicThreeTerm α β k) := by
        simp only [Polynomial.smul_eq_C_mul, sq, map_mul]; ring
      rw [hterm, map_smul, smul_eq_mul, favardLinearMap_monicThreeTerm_mul]; simp
    · intro j _ hjk
      have hterm :
          C (c k) * PaperLib.Polynomial.monicThreeTerm α β k *
              (C (c j) * PaperLib.Polynomial.monicThreeTerm α β j) =
            (c k * c j) • (monicThreeTerm α β k * monicThreeTerm α β j) := by
        simp only [Polynomial.smul_eq_C_mul, map_mul]; ring
      rw [hterm, map_smul, smul_eq_mul, favardLinearMap_monicThreeTerm_mul]; simp [Ne.symm hjk]
    · intro hk'; exact absurd hk hk'
  rw [hsq]
  have hterm_nonneg : ∀ k ∈ Finset.range (d + 1),
      0 ≤ (c k) ^ 2 * ∏ i ∈ Finset.range k, β (i + 1) :=
    fun k _ ↦ mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun i _ ↦ le_of_lt (hβ i))
  have hlead_pos : 0 < (c d) ^ 2 * ∏ i ∈ Finset.range d, β (i + 1) :=
    mul_pos (sq_pos_of_ne_zero (by rw [hlead hp]; exact Polynomial.leadingCoeff_ne_zero.mpr hp))
      (Finset.prod_pos fun i _ ↦ hβ i)
  exact lt_of_lt_of_le hlead_pos
    (Finset.single_le_sum hterm_nonneg (Finset.mem_range.mpr (Nat.lt_succ_self d)))

namespace PositiveMomentFunctional

/-- The canonical normalized positive moment functional constructed from three-term recurrence
coefficients $(\alpha, \beta)$ with $\beta_{k+1} > 0$ for all $k$. -/
noncomputable def ofFavard (α β : ℕ → ℝ) (hβ : ∀ k, 0 < β (k + 1)) :
    PositiveMomentFunctional where
  toLinearMap := favardLinearMap α β
  sq_pos := fun _ hp ↦ favardLinearMap_sq_pos hβ hp

/-- Normalization of `PositiveMomentFunctional.ofFavard`: $L(1) = 1$. -/
@[simp, grind =]
theorem ofFavard_one (α β : ℕ → ℝ) (hβ : ∀ k, 0 < β (k + 1)) :
    ofFavard α β hβ 1 = 1 := by
  change favardLinearMap α β 1 = 1
  simpa [PaperLib.Polynomial.monicThreeTerm_zero] using favardLinearMap_monicThreeTerm_zero α β

/-- Orthogonality and squared norms of `PaperLib.Polynomial.monicThreeTerm` under
`PositiveMomentFunctional.ofFavard`. -/
theorem ofFavard_monicThreeTerm_mul (α β : ℕ → ℝ) (hβ : ∀ k, 0 < β (k + 1)) (m n : ℕ) :
    ofFavard α β hβ (monicThreeTerm α β m * monicThreeTerm α β n) =
      if m = n then ∏ i ∈ Finset.range n, β (i + 1) else 0 :=
  favardLinearMap_monicThreeTerm_mul α β m n

end PositiveMomentFunctional

private theorem monicOrthogPoly_ofFavard (α β : ℕ → ℝ) (hβ : ∀ k, 0 < β (k + 1)) (n : ℕ) :
    monicOrthogPoly (PositiveMomentFunctional.ofFavard α β hβ) n =
      PaperLib.Polynomial.monicThreeTerm α β n := by
  refine (monicOrthogPoly_unique (PositiveMomentFunctional.ofFavard α β hβ)
    (PaperLib.Polynomial.monic_monicThreeTerm α β n)
    (PaperLib.Polynomial.natDegree_monicThreeTerm α β n) fun k hk ↦ ?_).symm
  obtain ⟨c, hc, _⟩ := exists_eq_sum_monicThreeTerm α β (X ^ k : ℝ[X])
  rw [hc, Finset.mul_sum, map_sum]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hj' : j < (X ^ k : ℝ[X]).natDegree + 1 := Finset.mem_range.mp hj
  rw [Polynomial.natDegree_X_pow] at hj'
  have hterm :
      monicThreeTerm α β n * (C (c j) * monicThreeTerm α β j) =
        c j • (monicThreeTerm α β n * monicThreeTerm α β j) := by
    simp only [Polynomial.smul_eq_C_mul]; ring
  rw [hterm, map_smul, smul_eq_mul, PositiveMomentFunctional.ofFavard_monicThreeTerm_mul]
  have hne : n ≠ j := by omega
  simp [hne]

/-- Algebraic Favard theorem: given arbitrary real $(\alpha_n)$ and strictly positive
$(\beta_{n+1})$, there exists a normalized positive-definite moment functional $L$ with $L(1) = 1$
whose recurrence coefficients recover $\alpha$ and $\beta_{k+1}$, whose Heine–Hankel monic
orthogonal polynomials equal `PaperLib.Polynomial.monicThreeTerm α β`, and which satisfies
$L(P_m P_n) = \delta_{m, n} \prod_{k=0}^{n-1} \beta_{k+1}$. -/
theorem favard_exists_positiveFunctional_of_posBeta (α β : ℕ → ℝ)
    (hβ : ∀ k, 0 < β (k + 1)) :
    ∃ L : PositiveMomentFunctional,
      L 1 = 1 ∧
      recurrenceAlpha L = α ∧
      (∀ k, recurrenceBeta L (k + 1) = β (k + 1)) ∧
      (∀ n, monicOrthogPoly L n = PaperLib.Polynomial.monicThreeTerm α β n) ∧
      ∀ m n : ℕ,
        L (monicOrthogPoly L m * monicOrthogPoly L n) =
          if m = n then ∏ k ∈ Finset.range n, β (k + 1) else 0 := by
  let L : PositiveMomentFunctional := PositiveMomentFunctional.ofFavard α β hβ
  have hP := monicOrthogPoly_ofFavard α β hβ
  have hprod_pos : ∀ n, 0 < ∏ k ∈ Finset.range n, β (k + 1) :=
    fun n ↦ Finset.prod_pos fun k _ ↦ hβ k
  have hnorm : ∀ n, L (monicOrthogPoly L n ^ 2) = ∏ k ∈ Finset.range n, β (k + 1) := fun n ↦ by
    rw [sq, hP n, PositiveMomentFunctional.ofFavard_monicThreeTerm_mul]; simp
  have hbeta : ∀ k, recurrenceBeta L (k + 1) = β (k + 1) := fun k ↦ by
    rw [recurrenceBeta_succ, hnorm (k + 1), hnorm k, Finset.prod_range_succ,
      mul_div_cancel_left₀ _ (ne_of_gt (hprod_pos k))]
  have halpha : recurrenceAlpha L = α := by
    funext n
    rw [recurrenceAlpha_def, hnorm n]
    have hmul :
        X * monicOrthogPoly L n ^ 2 =
          (monicThreeTerm α β (n + 1) + C (α n) * monicThreeTerm α β n +
            if n = 0 then 0 else C (β n) * PaperLib.Polynomial.monicThreeTerm α β (n - 1)) *
            PaperLib.Polynomial.monicThreeTerm α β n := by
      rw [sq, hP n, ← mul_assoc, X_mul_monicThreeTerm_eq]
    rw [hmul, add_mul, add_mul, map_add, map_add]
    have h1 : L (monicThreeTerm α β (n + 1) * monicThreeTerm α β n) = 0 := by
      rw [PositiveMomentFunctional.ofFavard_monicThreeTerm_mul]; simp
    have h2 : L (C (α n) * monicThreeTerm α β n * monicThreeTerm α β n) =
        α n * ∏ k ∈ Finset.range n, β (k + 1) := by
      rw [mul_assoc, ← Polynomial.smul_eq_C_mul, map_smul, smul_eq_mul,
        PositiveMomentFunctional.ofFavard_monicThreeTerm_mul]; simp
    have h3 : L ((if n = 0 then 0 else C (β n) * PaperLib.Polynomial.monicThreeTerm α β (n - 1)) *
        PaperLib.Polynomial.monicThreeTerm α β n) = 0 := by
      split_ifs
      · simp
      · have hne : n - 1 ≠ n := by omega
        rw [mul_assoc, ← Polynomial.smul_eq_C_mul, map_smul, smul_eq_mul,
          PositiveMomentFunctional.ofFavard_monicThreeTerm_mul]; simp [hne]
    rw [h1, h2, h3, zero_add, add_zero, mul_div_cancel_right₀ _ (ne_of_gt (hprod_pos n))]
  refine ⟨L, PositiveMomentFunctional.ofFavard_one α β hβ, halpha, hbeta, hP, fun m n ↦ ?_⟩
  rw [hP m, hP n]; exact PositiveMomentFunctional.ofFavard_monicThreeTerm_mul α β hβ m n

/-- Uniqueness of a positive moment functional from its recurrence coefficients $(\alpha_n)$,
$(\beta_{k+1})$, and total mass $L(1)$. -/
theorem favard_unique_positiveFunctional {L₁ L₂ : PositiveMomentFunctional}
    (hα : recurrenceAlpha L₁ = recurrenceAlpha L₂)
    (hβ : ∀ k, recurrenceBeta L₁ (k + 1) = recurrenceBeta L₂ (k + 1))
    (h0 : L₁ 1 = L₂ 1) : L₁ = L₂ := by
  have hβ_eq : recurrenceBeta L₁ = recurrenceBeta L₂ := by
    funext n; cases n with | zero => simp | succ k => exact hβ k
  have hP_eq : ∀ n, monicOrthogPoly L₁ n = monicOrthogPoly L₂ n := fun n ↦ by
    rw [monicOrthogPoly_eq_monicThreeTerm L₁ n, monicOrthogPoly_eq_monicThreeTerm L₂ n, hα, hβ_eq]
  have hL_on_P : ∀ n, L₁ (monicOrthogPoly L₁ n) = L₂ (monicOrthogPoly L₁ n) := by
    intro n; cases n with
    | zero => simpa using h0
    | succ k =>
      have h1 : L₁ (monicOrthogPoly L₁ (k + 1)) = 0 := by
        simpa using apply_monicOrthogPoly_mul_X_pow_eq_zero L₁ (k := 0) (Nat.succ_pos k)
      have h2 : L₂ (monicOrthogPoly L₁ (k + 1)) = 0 := by
        rw [hP_eq (k + 1)]
        simpa using apply_monicOrthogPoly_mul_X_pow_eq_zero L₂ (k := 0) (Nat.succ_pos k)
      rw [h1, h2]
  ext n
  obtain ⟨c, hc, _⟩ :=
    exists_eq_sum_monicThreeTerm (recurrenceAlpha L₁) (recurrenceBeta L₁) (X ^ n : ℝ[X])
  rw [hc, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← monicOrthogPoly_eq_monicThreeTerm L₁ k, ← Polynomial.smul_eq_C_mul,
    map_smul, map_smul, hL_on_P k]

/-! ### Non-vacuity and sharpness witnesses -/

private theorem integrable_pow_Ioo_neg_one_one (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k) (volume.restrict (Set.Ioo (-1 : ℝ) 1)) :=
  ((continuous_pow k).continuousOn.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self

private theorem infinite_support_restrict_Ioo :
    (Measure.support (volume.restrict (Set.Ioo (-1 : ℝ) 1))).Infinite := by
  rw [Measure.support_restrict_of_isOpen volume isOpen_Ioo]
  exact (Set.Ioo_infinite (by norm_num : (-1 : ℝ) < 1)).mono subset_closure

private theorem integral_Ioo_pow_neg_one_one (k : ℕ) :
    ∫ x in Set.Ioo (-1 : ℝ) 1, x ^ k =
      ((1 : ℝ) ^ (k + 1) - (-1 : ℝ) ^ (k + 1)) / (k + 1 : ℝ) := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  exact integral_pow k

/-- Concrete non-vacuity witness: Lebesgue measure restricted to $(-1, 1)$ defines a
`PositiveMomentFunctional` whose first three monic orthogonal (Legendre) polynomials are
$1$, $X$, and $X^2 - \frac{1}{3}$. -/
theorem positiveMomentFunctional_lebesgueIoo_witness :
    ∃ L : PositiveMomentFunctional,
      (∀ p : ℝ[X], L p = ∫ x in Set.Ioo (-1 : ℝ) 1, p.eval x) ∧
      monicOrthogPoly L 0 = 1 ∧
      monicOrthogPoly L 1 = X ∧
      monicOrthogPoly L 2 = X ^ 2 - C (1 / 3 : ℝ) := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (-1 : ℝ) 1)) := ⟨by simp [Real.volume_Ioo]⟩
  let L := PositiveMomentFunctional.ofMeasure (volume.restrict (Set.Ioo (-1 : ℝ) 1))
    integrable_pow_Ioo_neg_one_one infinite_support_restrict_Ioo
  have hL_eval : ∀ p : ℝ[X], L p = ∫ x in Set.Ioo (-1 : ℝ) 1, p.eval x := fun _ ↦ rfl
  have hm0 : L (X ^ 0) = 2 := by rw [hL_eval, pow_zero]; simp; norm_num
  have hm1 : L (X ^ 1) = 0 := by
    rw [hL_eval]; have h1 := integral_Ioo_pow_neg_one_one 1; norm_num at h1; simpa using h1
  have hm2 : L (X ^ 2) = 2 / 3 := by
    rw [hL_eval]; have h2 := integral_Ioo_pow_neg_one_one 2; norm_num at h2; simpa using h2
  have hm3 : L (X ^ 3) = 0 := by
    rw [hL_eval]; have h3 := integral_Ioo_pow_neg_one_one 3; norm_num at h3; simpa using h3
  have hP1 : monicOrthogPoly L 1 = X := by
    refine (monicOrthogPoly_unique L Polynomial.monic_X Polynomial.natDegree_X fun k hk ↦ ?_).symm
    obtain rfl : k = 0 := by omega
    simpa using hm1
  have hP2 : monicOrthogPoly L 2 = X ^ 2 - C (1 / 3 : ℝ) := by
    have hdegC : (C (1 / 3 : ℝ) : ℝ[X]).degree < (X ^ 2 : ℝ[X]).degree := by
      rw [Polynomial.degree_X_pow]; exact (Polynomial.degree_C_le).trans_lt (by norm_num)
    have hmon2 : (X ^ 2 - C (1 / 3 : ℝ)).Monic := (Polynomial.monic_X_pow 2).sub_of_left hdegC
    have hdeg2 : (X ^ 2 - C (1 / 3 : ℝ)).natDegree = 2 := by
      rw [sub_eq_add_neg, Polynomial.natDegree_eq_of_degree_eq
        (Polynomial.degree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_neg])),
        Polynomial.natDegree_X_pow]
    refine (monicOrthogPoly_unique L hmon2 hdeg2 fun k hk ↦ ?_).symm
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · rw [pow_zero, mul_one, map_sub, PositiveMomentFunctional.apply_C]
      have hL1 : L 1 = 2 := by simpa using hm0
      rw [hm2, hL1]; norm_num
    · rw [pow_one, sub_mul, map_sub, ← pow_succ, ← Polynomial.smul_eq_C_mul, map_smul, smul_eq_mul]
      have hLX : L X = 0 := by simpa using hm1
      rw [hm3, hLX]; norm_num
  exact ⟨L, hL_eval, monicOrthogPoly_zero L, hP1, hP2⟩

/-- Negative sharpness witness: the Dirac measure $\delta_0$ fails strict positivity on $X^2$ and
therefore does not induce a `PositiveMomentFunctional`. -/
theorem not_positiveMomentFunctional_diracZero :
    ¬ ∃ L : PositiveMomentFunctional,
      ∀ p : ℝ[X], L p = ∫ x : ℝ, p.eval x ∂(Measure.dirac (0 : ℝ)) := by
  rintro ⟨L, hL⟩
  have hpos := L.apply_sq_pos Polynomial.X_ne_zero
  rw [hL (X ^ 2), MeasureTheory.integral_dirac] at hpos
  simp at hpos

end Analysis.FavardChristoffelGauss

end
