module

public import PaperLib.Analysis.Matrix.UnitarySVD
public import PaperLib.Probability.Moments.Hamburger
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Support
public import TauCeti.LinearAlgebra.Matrix.Cholesky.Basic
public import TauCeti.MeasureTheory.Function.PolynomialMemLp

import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Hankel Moment Matrices, Upper Cholesky Factorization, and Mysovskikh's Orthogonal Polynomials

This module develops finite-order moment orthogonalization for Borel measures $\mu$ on $\mathbb{R}$
possessing finite raw moments up to order $2p$:

1. **Upper-triangular Cholesky inverse API**: exact characterization
   `Matrix.PosDef.eq_choleskyUpper_iff`, transpose identification with `TauCeti.cholesky`,
   determinant positivity, upper triangularity of `hS.choleskyUpper⁻¹`, and closed-form inverse
   diagonal and first-superdiagonal entries.
2. **Truncated moment integrability and Hankel moment matrices**:
   `MeasureTheory.HasFiniteMomentsUpTo`, `MeasureTheory.rawMoment`, polynomial moment expansions,
   `MeasureTheory.hankelMomentMatrix` built on `MeasureTheory.hankelMatrix`, bilinear and quadratic
   integral identities, topological-support positive-definiteness criteria
   (`posDef_hankelMomentMatrix_of_card_subset_support`,
   `posDef_hankelMomentMatrix_of_infinite_support`), and empirical and unnormalized discrete sample
   measures (`empiricalSampleMeasure`, `unnormalizedSampleMeasure`).
3. **Mysovskikh's orthonormal polynomial basis and uniqueness**: Cholesky-inverse polynomials
   `MeasureTheory.mysovskikhPoly`, exact degree and positive leading coefficient formulas, monomial
   reconstruction, linear independence, graded span $\mathbb{R}[X]_{\le p}$,
   $L^2(\mu)$-orthonormality, and canonical uniqueness among positive-leading-coefficient
   degree-graded orthonormal families.
4. **Three-term recurrence and Rutishauser Cholesky quotient formulas**: recurrence parameters
   `MeasureTheory.mysovskikhBeta` and `MeasureTheory.mysovskikhAlpha`, the truncated three-term
   recurrence at $k = 0$ and $1 \le k \le p - 1$, explicit Cholesky entry formulas for $\alpha_k$,
   and positive/negative witnesses on $\frac{1}{2}(\delta_{-1} + \delta_1)$ and $\delta_0$.

## Main declarations

- `Matrix.PosDef.eq_choleskyUpper_iff`, `Matrix.PosDef.choleskyUpper_eq_transpose_cholesky`,
  `Matrix.PosDef.det_choleskyUpper_eq_prod_diag`, `Matrix.PosDef.det_choleskyUpper_pos`,
  `Matrix.PosDef.inv_eq_choleskyUpper_inv_mul_transpose`,
  `Matrix.PosDef.isUpperTriangular_choleskyUpper_inv`,
  `Matrix.PosDef.choleskyUpper_inv_diag_apply`, `Matrix.PosDef.choleskyUpper_inv_diag_pos`,
  `Matrix.PosDef.choleskyUpper_inv_castSucc_succ`.
- `MeasureTheory.HasFiniteMomentsUpTo`, `MeasureTheory.rawMoment`,
  `MeasureTheory.integral_eval_poly_eq_sum_rawMoment`, `MeasureTheory.hankelMomentMatrix`,
  `MeasureTheory.dotProduct_hankelMomentMatrix_mulVec`,
  `MeasureTheory.posSemidef_hankelMomentMatrix`, `MeasureTheory.posDef_hankelMomentMatrix_iff`,
  `MeasureTheory.posDef_hankelMomentMatrix_of_card_subset_support`,
  `MeasureTheory.posDef_hankelMomentMatrix_of_infinite_support`.
- `MeasureTheory.unnormalizedSampleMeasure`, `MeasureTheory.empiricalSampleProbMeasure`,
  `MeasureTheory.empiricalSampleMeasure`,
  `MeasureTheory.posDef_hankelMomentMatrix_unnormalizedSampleMeasure`,
  `MeasureTheory.posDef_hankelMomentMatrix_empiricalSampleMeasure`.
- `MeasureTheory.mysovskikhPoly`, `MeasureTheory.natDegree_mysovskikhPoly`,
  `MeasureTheory.leadingCoeff_mysovskikhPoly`, `MeasureTheory.mysovskikhPoly_zero`,
  `MeasureTheory.X_pow_eq_sum_choleskyUpper_mul_mysovskikhPoly`,
  `MeasureTheory.linearIndependent_mysovskikhPoly`, `MeasureTheory.exists_eq_sum_mysovskikhPoly`,
  `MeasureTheory.span_range_mysovskikhPoly`, `MeasureTheory.integral_mysovskikhPoly_mul`,
  `MeasureTheory.eq_mysovskikhPoly_of_orthonormal`.
- `MeasureTheory.mysovskikhBeta`, `MeasureTheory.mysovskikhAlpha`,
  `MeasureTheory.mysovskikhBeta_eq_integral`, `MeasureTheory.X_mul_mysovskikhPoly_zero`,
  `MeasureTheory.mysovskikhAlpha_zero_eq_choleskyUpper`,
  `MeasureTheory.X_mul_mysovskikhPoly_of_one_le`,
  `MeasureTheory.mysovskikhAlpha_eq_choleskyUpper_of_one_le`.
- `MeasureTheory.twoPointSymmMeasure`,
  `MeasureTheory.posDef_hankelMomentMatrix_twoPointSymmMeasure_one`,
  `MeasureTheory.mysovskikhPoly_twoPointSymmMeasure_zero`,
  `MeasureTheory.mysovskikhPoly_twoPointSymmMeasure_one`,
  `MeasureTheory.not_posDef_hankelMomentMatrix_dirac_zero_one`.
-/

@[expose] public section

open scoped ENNReal Matrix Polynomial

/-! ### Part A: Upper-triangular Cholesky uniqueness and inverse structure -/

namespace Matrix

namespace PosDef

section RealFiniteOrder

variable {n : Type*} [LinearOrder n] [Fintype n] {S : Matrix n n ℝ}

/-- Exact uniqueness characterization of the canonical upper-triangular Cholesky factor
`hS.choleskyUpper` of a real positive-definite matrix `S`: a matrix `R` equals `hS.choleskyUpper`
if and only if `R` is upper triangular, has strictly positive diagonal entries, and satisfies
`Rᵀ * R = S`. -/
theorem eq_choleskyUpper_iff (hS : S.PosDef) {R : Matrix n n ℝ} :
    R = hS.choleskyUpper ↔ R.IsUpperTriangular ∧ (∀ i, 0 < R i i) ∧ Rᵀ * R = S := by
  refine ⟨?_, ?_⟩
  · rintro rfl
    exact ⟨hS.isUpperTriangular_choleskyUpper, hS.choleskyUpper_diag_pos,
      hS.transpose_choleskyUpper_mul_self⟩
  · rintro ⟨hR, hpos, hgram⟩
    exact hS.eq_choleskyUpper_of_isUpperTriangular hR hpos
      (by simpa only [conjTranspose_eq_transpose_of_trivial] using hgram)

/-- The determinant of `hS.choleskyUpper` equals the product of its diagonal entries. -/
theorem det_choleskyUpper_eq_prod_diag (hS : S.PosDef) :
    hS.choleskyUpper.det = ∏ i, hS.choleskyUpper i i :=
  det_of_isUpperTriangular hS.isUpperTriangular_choleskyUpper

/-- Every real positive-definite matrix `S` has upper Cholesky factor of strictly positive
determinant. -/
theorem det_choleskyUpper_pos (hS : S.PosDef) : 0 < hS.choleskyUpper.det := by
  rw [hS.det_choleskyUpper_eq_prod_diag]
  exact Finset.prod_pos fun i _ ↦ hS.choleskyUpper_diag_pos i

/-- Real precision factorization `S⁻¹ = hS.choleskyUpper⁻¹ * (hS.choleskyUpper⁻¹)ᵀ`. -/
theorem inv_eq_choleskyUpper_inv_mul_transpose (hS : S.PosDef) :
    S⁻¹ = (hS.choleskyUpper)⁻¹ * ((hS.choleskyUpper)⁻¹)ᵀ := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    hS.inv_eq_choleskyUpper_inv_mul_conjTranspose

/-- The inverse `(hS.choleskyUpper)⁻¹` of the upper-triangular Cholesky factor is upper
triangular. -/
theorem isUpperTriangular_choleskyUpper_inv (hS : S.PosDef) :
    (hS.choleskyUpper)⁻¹.IsUpperTriangular := by
  let _ := hS.isUnit_choleskyUpper.invertible
  exact blockTriangular_inv_of_blockTriangular hS.isUpperTriangular_choleskyUpper

/-- Each diagonal entry of `(hS.choleskyUpper)⁻¹` is the reciprocal `(hS.choleskyUpper i i)⁻¹` of
the corresponding Cholesky diagonal entry. -/
@[simp, grind =]
theorem choleskyUpper_inv_diag_apply (hS : S.PosDef) (i : n) :
    (hS.choleskyUpper)⁻¹ i i = (hS.choleskyUpper i i)⁻¹ := by
  let _ := hS.isUnit_choleskyUpper.invertible
  exact eq_inv_of_mul_eq_one_left
    (inv_apply_diag_mul_of_isUpperTriangular hS.isUpperTriangular_choleskyUpper i)

/-- Every diagonal entry of `(hS.choleskyUpper)⁻¹` is strictly positive. -/
theorem choleskyUpper_inv_diag_pos (hS : S.PosDef) (i : n) :
    0 < (hS.choleskyUpper)⁻¹ i i := by
  rw [hS.choleskyUpper_inv_diag_apply]
  exact inv_pos.mpr (hS.choleskyUpper_diag_pos i)

end RealFiniteOrder

section FinBridge

/-- On `Fin n`, `hS.choleskyUpper` coincides with the transpose of the lower-triangular Cholesky
factor `TauCeti.cholesky`. -/
theorem choleskyUpper_eq_transpose_cholesky {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) :
    hS.choleskyUpper =
      ((TauCeti.cholesky ⟨⟨S, Matrix.isHermitian_iff_isSelfAdjoint.mp hS.1⟩, hS⟩).1)ᵀ := by
  let A : TauCeti.PosDefMatrix n := ⟨⟨S, Matrix.isHermitian_iff_isSelfAdjoint.mp hS.1⟩, hS⟩
  symm
  rw [hS.eq_choleskyUpper_iff]
  refine ⟨(TauCeti.cholesky A).2.1.transpose, fun i ↦ (TauCeti.cholesky A).2.2 i, ?_⟩
  rw [transpose_transpose]
  exact TauCeti.cholesky_mul_transpose A

/-- Closed-form expression for the first superdiagonal entries `(k, k + 1)` of
`(hS.choleskyUpper)⁻¹` on `Fin (p + 1)`. -/
theorem choleskyUpper_inv_castSucc_succ {p : ℕ} {S : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ}
    (hS : S.PosDef) (k : Fin p) :
    (hS.choleskyUpper)⁻¹ k.castSucc k.succ =
      -hS.choleskyUpper k.castSucc k.succ /
        (hS.choleskyUpper k.castSucc k.castSucc * hS.choleskyUpper k.succ k.succ) := by
  have hR_tri : hS.choleskyUpper.IsUpperTriangular := hS.isUpperTriangular_choleskyUpper
  have hRinv_tri : (hS.choleskyUpper)⁻¹.IsUpperTriangular := hS.isUpperTriangular_choleskyUpper_inv
  have hRdet : IsUnit hS.choleskyUpper.det :=
    (isUnit_iff_isUnit_det hS.choleskyUpper).mp hS.isUnit_choleskyUpper
  have hlt_ks : k.castSucc < k.succ := Fin.castSucc_lt_succ
  have hmul : ((hS.choleskyUpper)⁻¹ * hS.choleskyUpper) k.castSucc k.succ = 0 := by
    rw [nonsing_inv_mul hS.choleskyUpper hRdet, one_apply_ne hlt_ks.ne]
  rw [Matrix.mul_apply] at hmul
  have hpair : ({k.castSucc, k.succ} : Finset (Fin (p + 1))) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hpair] at hmul
  · rw [Finset.sum_pair hlt_ks.ne, hS.choleskyUpper_inv_diag_apply k.castSucc] at hmul
    set r00 : ℝ := hS.choleskyUpper k.castSucc k.castSucc
    set r01 : ℝ := hS.choleskyUpper k.castSucc k.succ
    set r11 : ℝ := hS.choleskyUpper k.succ k.succ
    set u01 : ℝ := (hS.choleskyUpper)⁻¹ k.castSucc k.succ
    have hk0 : r00 ≠ 0 := (hS.choleskyUpper_diag_pos k.castSucc).ne'
    have hk1 : r11 ≠ 0 := (hS.choleskyUpper_diag_pos k.succ).ne'
    change r00⁻¹ * r01 + u01 * r11 = 0 at hmul
    apply eq_div_of_mul_eq (mul_ne_zero hk0 hk1)
    have hexp :
        (r00⁻¹ * r01 + u01 * r11) * (r00 * r11) = (r01 + u01 * (r00 * r11)) * r11 := by
      field_simp [hk0]
    have hprod : (r00⁻¹ * r01 + u01 * r11) * (r00 * r11) = 0 := by rw [hmul, zero_mul]
    rw [hexp] at hprod
    have hzero := (mul_eq_zero.mp hprod).resolve_right hk1
    linarith
  · intro m _ hm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    rcases lt_or_gt_of_ne hm.1 with hlt | hgt
    · exact mul_eq_zero_of_left (hRinv_tri hlt) _
    · have hgt' : k.succ < m := by
        simp only [Fin.lt_def, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at hgt hm ⊢
        omega
      exact mul_eq_zero_of_right _ (hR_tri hgt')

end FinBridge

end PosDef

end Matrix

/-! ### Part B: Truncated moments, Hankel moment matrices, and positive-definiteness criteria -/

namespace MeasureTheory

open Polynomial

/-- A Borel measure `μ` on `ℝ` has *finite moments up to order `N`* if every monomial
`x ↦ x ^ k` with `k ≤ N` is `μ`-integrable. -/
def HasFiniteMomentsUpTo (μ : Measure ℝ) (N : ℕ) : Prop :=
  ∀ k ≤ N, Integrable (fun x : ℝ ↦ x ^ k) μ

/-- Definitional unfolding of `MeasureTheory.HasFiniteMomentsUpTo`. -/
theorem hasFiniteMomentsUpTo_def (μ : Measure ℝ) (N : ℕ) :
    HasFiniteMomentsUpTo μ N = ∀ k ≤ N, Integrable (fun x : ℝ ↦ x ^ k) μ := rfl

/-- Characterization of `MeasureTheory.HasFiniteMomentsUpTo` by monomial integrability for all
`k ≤ N`. -/
@[simp, grind =]
theorem hasFiniteMomentsUpTo_iff {μ : Measure ℝ} {N : ℕ} :
    HasFiniteMomentsUpTo μ N ↔ ∀ k ≤ N, Integrable (fun x : ℝ ↦ x ^ k) μ := Iff.rfl

section TruncatedMoments

variable {μ : Measure ℝ}

/-- Monomial integrability up to `N` yields `Integrable (fun x ↦ x ^ k) μ` for `k ≤ N`. -/
theorem HasFiniteMomentsUpTo.integrable_pow {N : ℕ} (hmom : HasFiniteMomentsUpTo μ N) {k : ℕ}
    (hk : k ≤ N) : Integrable (fun x : ℝ ↦ x ^ k) μ :=
  hmom k hk

/-- Any measure with finite moments up to order `N` is a finite measure (`k = 0`). -/
theorem HasFiniteMomentsUpTo.isFiniteMeasure {N : ℕ} (hmom : HasFiniteMomentsUpTo μ N) :
    IsFiniteMeasure μ := by
  have h0 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) μ := by
    simpa only [pow_zero] using hmom.integrable_pow (Nat.zero_le N)
  exact (integrable_const_iff.mp h0).resolve_left one_ne_zero

/-- Monotonicity of `HasFiniteMomentsUpTo` in the truncation order `M ≤ N`. -/
theorem HasFiniteMomentsUpTo.mono {N : ℕ} (hmom : HasFiniteMomentsUpTo μ N) {M : ℕ}
    (hMN : M ≤ N) : HasFiniteMomentsUpTo μ M :=
  fun k hk ↦ hmom k (hk.trans hMN)

/-- A finite Borel measure on `ℝ` for which `x ↦ x ^ (2 * p)` is integrable has finite moments up
to order `2 * p`. -/
theorem hasFiniteMomentsUpTo_two_mul_of_integrable [IsFiniteMeasure μ] {p : ℕ}
    (hp : Integrable (fun x : ℝ ↦ x ^ (2 * p)) μ) :
    HasFiniteMomentsUpTo μ (2 * p) := by
  intro k hk
  refine ((integrable_const (1 : ℝ)).add hp).mono' (continuous_id.pow k).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_pow, Pi.add_apply]
  have heven : 0 ≤ x ^ (2 * p) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg x) p
  have habs : |x| ^ (2 * p) = x ^ (2 * p) := by rw [← abs_pow, abs_of_nonneg heven]
  rcases le_or_gt |x| 1 with hx1 | hx1
  · linarith [pow_le_one₀ (n := k) (abs_nonneg x) hx1]
  · linarith [pow_le_pow_right₀ hx1.le hk, habs]

/-- Under `HasFiniteMomentsUpTo μ N`, every polynomial `q : ℝ[X]` of `natDegree ≤ N` is
`μ`-integrable. -/
theorem HasFiniteMomentsUpTo.integrable_eval_poly {N : ℕ} (hmom : HasFiniteMomentsUpTo μ N)
    {q : ℝ[X]} (hq : q.natDegree ≤ N) :
    Integrable (fun x : ℝ ↦ q.eval x) μ :=
  TauCeti.integrable_eval_of_forall_le_natDegree fun k hk ↦ hmom k (hk.trans hq)

/-- Under `HasFiniteMomentsUpTo μ N`, the product of two polynomials whose `natDegree`s sum to at
most `N` is `μ`-integrable. -/
theorem HasFiniteMomentsUpTo.integrable_eval_mul_eval {N : ℕ} (hmom : HasFiniteMomentsUpTo μ N)
    {q₁ q₂ : ℝ[X]} (h : q₁.natDegree + q₂.natDegree ≤ N) :
    Integrable (fun x : ℝ ↦ q₁.eval x * q₂.eval x) μ := by
  simpa only [eval_mul] using hmom.integrable_eval_poly (q₁.natDegree_mul_le.trans h)

/-- Under `HasFiniteMomentsUpTo μ (2 * p)`, `x ↦ q.eval x ^ 2` is `μ`-integrable for every
polynomial `q : ℝ[X]` of `natDegree ≤ p`. -/
theorem HasFiniteMomentsUpTo.integrable_eval_sq {p : ℕ} (hmom : HasFiniteMomentsUpTo μ (2 * p))
    {q : ℝ[X]} (hq : q.natDegree ≤ p) :
    Integrable (fun x : ℝ ↦ q.eval x ^ 2) μ := by
  simpa only [sq] using hmom.integrable_eval_mul_eval (by omega : q.natDegree + q.natDegree ≤ 2 * p)

/-- Under `HasFiniteMomentsUpTo μ (2 * p)`, every polynomial `q : ℝ[X]` of `natDegree ≤ p` defines
an element of `L²(μ)` (`MemLp · 2 μ`). -/
theorem HasFiniteMomentsUpTo.memLp_two_eval_poly {p : ℕ} (hmom : HasFiniteMomentsUpTo μ (2 * p))
    {q : ℝ[X]} (hq : q.natDegree ≤ p) :
    MemLp (fun x : ℝ ↦ q.eval x) 2 μ :=
  (memLp_two_iff_integrable_sq q.continuous.aestronglyMeasurable).mpr (hmom.integrable_eval_sq hq)

end TruncatedMoments

/-- The `k`-th raw moment `∫ x, x ^ k ∂μ` of a Borel measure `μ` on `ℝ`. -/
noncomputable def rawMoment (μ : Measure ℝ) (k : ℕ) : ℝ :=
  ∫ x, x ^ k ∂μ

/-- Definitional unfolding of `MeasureTheory.rawMoment`. -/
theorem rawMoment_def (μ : Measure ℝ) (k : ℕ) :
    rawMoment μ k = ∫ x, x ^ k ∂μ := rfl

/-- The zeroth raw moment of `μ` equals its real total mass `μ.real Set.univ`. -/
theorem rawMoment_zero (μ : Measure ℝ) : rawMoment μ 0 = μ.real Set.univ := by
  simp [rawMoment_def]

/-- For a probability measure `μ` on `ℝ`, `rawMoment μ 0 = 1`. -/
@[simp, grind =]
theorem rawMoment_zero_of_isProbabilityMeasure (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    rawMoment μ 0 = 1 := by
  simp [rawMoment_zero]

/-- Even-order raw moments `rawMoment μ (2 * m)` are always nonnegative. -/
theorem rawMoment_even_nonneg (μ : Measure ℝ) (m : ℕ) : 0 ≤ rawMoment μ (2 * m) :=
  integral_nonneg fun x ↦ by rw [pow_mul]; exact pow_nonneg (sq_nonneg x) m

/-- Polynomial integral expansion in terms of `rawMoment`: if `μ` has finite moments up to `N` and
`q.natDegree ≤ N`, then `∫ x, q.eval x ∂μ = ∑ k ∈ Finset.range (N + 1), q.coeff k * rawMoment μ k`.
-/
theorem integral_eval_poly_eq_sum_rawMoment {μ : Measure ℝ} {N : ℕ}
    (hmom : HasFiniteMomentsUpTo μ N) {q : ℝ[X]} (hq : q.natDegree ≤ N) :
    ∫ x, q.eval x ∂μ = ∑ k ∈ Finset.range (N + 1), q.coeff k * rawMoment μ k := by
  have heq : (fun x : ℝ ↦ q.eval x) =
      fun x : ℝ ↦ ∑ k ∈ Finset.range (N + 1), q.coeff k * x ^ k := by
    ext x
    exact eval_eq_sum_range' (Nat.lt_succ_of_le hq) x
  rw [heq, integral_finsetSum _ fun k hk ↦
    (hmom k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).const_mul (q.coeff k)]
  exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul (q.coeff k) _

/-- The `(p + 1) × (p + 1)` Hankel moment matrix `M_p(μ) = (rawMoment μ (j + k))_{0 ≤ j, k ≤ p}`,
defined via `MeasureTheory.hankelMatrix`. -/
noncomputable def hankelMomentMatrix (μ : Measure ℝ) (p : ℕ) :
    Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
  hankelMatrix (rawMoment μ) (p + 1)

/-- Definitional unfolding of `MeasureTheory.hankelMomentMatrix`. -/
theorem hankelMomentMatrix_def (μ : Measure ℝ) (p : ℕ) :
    hankelMomentMatrix μ p = hankelMatrix (rawMoment μ) (p + 1) := rfl

/-- Entrywise evaluation of `hankelMomentMatrix μ p` at `(j, k)`. -/
@[simp, grind =]
theorem hankelMomentMatrix_apply (μ : Measure ℝ) {p : ℕ} (j k : Fin (p + 1)) :
    hankelMomentMatrix μ p j k = rawMoment μ ((j : ℕ) + (k : ℕ)) := rfl

/-- The Hankel moment matrix `hankelMomentMatrix μ p` is symmetric. -/
theorem isSymm_hankelMomentMatrix (μ : Measure ℝ) (p : ℕ) :
    (hankelMomentMatrix μ p).IsSymm :=
  isSymm_hankelMatrix (rawMoment μ) (p + 1)

/-- Over `ℝ`, the Hankel moment matrix `hankelMomentMatrix μ p` is Hermitian. -/
theorem isHermitian_hankelMomentMatrix (μ : Measure ℝ) (p : ℕ) :
    (hankelMomentMatrix μ p).IsHermitian :=
  isHermitian_hankelMatrix (rawMoment μ) (p + 1)

section HankelFormsAndPosDef

variable {μ : Measure ℝ} {p : ℕ}

/-- Bilinear integral identity for `hankelMomentMatrix μ p` under finite moments up to `2 * p`. -/
theorem dotProduct_hankelMomentMatrix_mulVec_right (hmom : HasFiniteMomentsUpTo μ (2 * p))
    (u v : Fin (p + 1) → ℝ) :
    u ⬝ᵥ (hankelMomentMatrix μ p *ᵥ v) =
      ∫ x, (∑ j : Fin (p + 1), u j * x ^ (j : ℕ)) * (∑ k : Fin (p + 1), v k * x ^ (k : ℕ)) ∂μ := by
  have hexp : ∀ x : ℝ,
      (∑ j : Fin (p + 1), u j * x ^ (j : ℕ)) * (∑ k : Fin (p + 1), v k * x ^ (k : ℕ)) =
        ∑ j : Fin (p + 1), ∑ k : Fin (p + 1), (u j * v k) * x ^ ((j : ℕ) + (k : ℕ)) := fun x ↦ by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_add]; ring
  simp_rw [hexp]
  have hint : ∀ (j k : Fin (p + 1)),
      Integrable (fun x : ℝ ↦ (u j * v k) * x ^ ((j : ℕ) + (k : ℕ))) μ := fun j k ↦
    (hmom ((j : ℕ) + (k : ℕ)) (by omega)).const_mul (u j * v k)
  rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hint j k]
  simp only [dotProduct, Matrix.mulVec, hankelMomentMatrix_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_finsetSum _ fun k _ ↦ hint j k]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [integral_const_mul, ← rawMoment_def]; ring

/-- Quadratic integral identity for `hankelMomentMatrix μ p` under finite moments up to `2 * p`:
`v ⬝ᵥ (hankelMomentMatrix μ p *ᵥ v) = ∫ x, (∑ k, v k * x ^ k) ^ 2 ∂μ`. -/
theorem dotProduct_hankelMomentMatrix_mulVec (hmom : HasFiniteMomentsUpTo μ (2 * p))
    (v : Fin (p + 1) → ℝ) :
    v ⬝ᵥ (hankelMomentMatrix μ p *ᵥ v) =
      ∫ x, (∑ k : Fin (p + 1), v k * x ^ (k : ℕ)) ^ 2 ∂μ := by
  simpa only [sq] using dotProduct_hankelMomentMatrix_mulVec_right hmom v v

/-- Under `HasFiniteMomentsUpTo μ (2 * p)`, `hankelMomentMatrix μ p` is positive semidefinite. -/
theorem posSemidef_hankelMomentMatrix (hmom : HasFiniteMomentsUpTo μ (2 * p)) :
    (hankelMomentMatrix μ p).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨isHermitian_hankelMomentMatrix μ p, fun v ↦ ?_⟩
  rw [star_trivial, dotProduct_hankelMomentMatrix_mulVec hmom v]
  exact integral_nonneg fun x ↦ sq_nonneg _

private lemma coeff_sum_fin_C_mul_X_pow {N : ℕ} (v : Fin N → ℝ) (m : ℕ) :
    (∑ k : Fin N, C (v k) * X ^ (k : ℕ)).coeff m = if hm : m < N then v ⟨m, hm⟩ else 0 := by
  rw [finsetSum_coeff]
  simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hm : m < N
  · rw [dite_eq_left hm, Finset.sum_eq_single (⟨m, hm⟩ : Fin N)]
    · simp
    · exact fun k _ hk ↦ ite_eq_right fun h ↦ hk (Fin.ext (by simpa using h.symm))
    · simp
  · rw [dite_eq_right hm]
    exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right (by omega)

/-- Under `HasFiniteMomentsUpTo μ (2 * p)`, `hankelMomentMatrix μ p` is strictly positive definite
if and only if `0 < ∫ x, q.eval x ^ 2 ∂μ` for every nonzero polynomial `q : ℝ[X]` of degree at
most `p`. -/
theorem posDef_hankelMomentMatrix_iff (hmom : HasFiniteMomentsUpTo μ (2 * p)) :
    (hankelMomentMatrix μ p).PosDef ↔
      ∀ q : ℝ[X], q.natDegree ≤ p → q ≠ 0 → 0 < ∫ x, q.eval x ^ 2 ∂μ := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, hpos⟩ q hq_deg hq_ne ↦ ?_, fun hpoly ↦ ⟨isHermitian_hankelMomentMatrix μ p, ?_⟩⟩
  · let v : Fin (p + 1) → ℝ := fun k ↦ q.coeff (k : ℕ)
    have hq_eq : ∀ x : ℝ, q.eval x = ∑ k : Fin (p + 1), v k * x ^ (k : ℕ) := fun x ↦ by
      rw [Fin.sum_univ_eq_sum_range (fun m ↦ q.coeff m * x ^ m) (p + 1)]
      exact eval_eq_sum_range' (Nat.lt_succ_of_le hq_deg) x
    have hv_ne : v ≠ 0 := fun hv0 ↦ hq_ne <| by
      ext m
      by_cases hm : m < p + 1
      · exact congrFun hv0 ⟨m, hm⟩
      · exact coeff_eq_zero_of_natDegree_lt (by omega)
    have hv := hpos hv_ne
    rw [star_trivial, dotProduct_hankelMomentMatrix_mulVec hmom v] at hv
    simpa only [hq_eq] using hv
  · intro v hv_ne
    let q : ℝ[X] := ∑ k : Fin (p + 1), C (v k) * X ^ (k : ℕ)
    have hq_deg : q.natDegree ≤ p := natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ by
      rw [coeff_sum_fin_C_mul_X_pow]
      exact dite_eq_right (by omega)
    have hq_ne : q ≠ 0 := fun hq0 ↦ hv_ne <| funext fun k ↦ by
      have hk := congrArg (fun P : ℝ[X] ↦ P.coeff (k : ℕ)) hq0
      rw [coeff_zero, coeff_sum_fin_C_mul_X_pow, dite_eq_left k.isLt] at hk
      exact hk
    have hq_eval : ∀ x : ℝ, q.eval x = ∑ k : Fin (p + 1), v k * x ^ (k : ℕ) := fun x ↦ by
      simp [q, eval_finsetSum]
    rw [star_trivial, dotProduct_hankelMomentMatrix_mulVec hmom v]
    simpa only [hq_eval] using hpoly q hq_deg hq_ne

/-- **Finite-subset topological support criterion**: if `μ` has finite moments up to `2 * p` and
`μ.support` contains a finite set `S` of cardinality `p + 1 ≤ S.card`, then
`hankelMomentMatrix μ p` is strictly positive definite. -/
theorem posDef_hankelMomentMatrix_of_card_subset_support
    (hmom : HasFiniteMomentsUpTo μ (2 * p)) {S : Finset ℝ}
    (hS : (S : Set ℝ) ⊆ μ.support) (hcard : p + 1 ≤ S.card) :
    (hankelMomentMatrix μ p).PosDef := by
  rw [posDef_hankelMomentMatrix_iff hmom]
  intro q hq_deg hq_ne
  rw [integral_pos_iff_support_of_nonneg (fun x ↦ sq_nonneg (q.eval x))
    (hmom.integrable_eval_sq hq_deg)]
  have hex : ∃ x₀ ∈ S, q.eval x₀ ≠ 0 := by
    by_contra h_all
    push Not at h_all
    exact hq_ne (eq_zero_of_natDegree_lt_card_of_eval_eq_zero' q S h_all (by omega))
  rcases hex with ⟨x₀, hx₀S, hqx₀⟩
  have hsupp_eq : Function.support (fun x : ℝ ↦ q.eval x ^ 2) = {x : ℝ | q.eval x ≠ 0} := by
    ext x
    simp [Function.mem_support]
  rw [hsupp_eq]
  have hx₀_supp : x₀ ∈ μ.support := hS hx₀S
  rw [Measure.support_eq_forall_isOpen] at hx₀_supp
  exact hx₀_supp {x : ℝ | q.eval x ≠ 0} hqx₀ (isOpen_ne_fun q.continuous continuous_const)

/-- **Infinite-support criterion**: if `μ` has finite moments up to `2 * p` and `μ.support` is
infinite, then `hankelMomentMatrix μ p` is strictly positive definite. -/
theorem posDef_hankelMomentMatrix_of_infinite_support
    (hmom : HasFiniteMomentsUpTo μ (2 * p)) (hsupp : (μ.support).Infinite) :
    (hankelMomentMatrix μ p).PosDef := by
  obtain ⟨S, hS_sub, hS_card⟩ := hsupp.exists_subset_card_eq (p + 1)
  exact posDef_hankelMomentMatrix_of_card_subset_support hmom hS_sub hS_card.ge

end HankelFormsAndPosDef

/-! ### Empirical and unnormalized discrete sample measures -/

section SampleMeasures

/-- The unnormalized discrete sample measure `∑ l : Fin n_s, Measure.dirac (xs l)` associated with
samples `xs : Fin n_s → ℝ`. -/
noncomputable def unnormalizedSampleMeasure {n_s : ℕ} (xs : Fin n_s → ℝ) : Measure ℝ :=
  ∑ l : Fin n_s, Measure.dirac (xs l)

/-- Definitional unfolding of `MeasureTheory.unnormalizedSampleMeasure`. -/
theorem unnormalizedSampleMeasure_def {n_s : ℕ} (xs : Fin n_s → ℝ) :
    unnormalizedSampleMeasure xs = ∑ l : Fin n_s, Measure.dirac (xs l) := rfl

/-- `unnormalizedSampleMeasure xs` is a finite Borel measure on `ℝ`. -/
instance isFiniteMeasure_unnormalizedSampleMeasure {n_s : ℕ} (xs : Fin n_s → ℝ) :
    IsFiniteMeasure (unnormalizedSampleMeasure xs) := by
  rw [unnormalizedSampleMeasure_def]
  infer_instance

/-- Every `unnormalizedSampleMeasure xs` has finite moments up to every order `N`. -/
theorem hasFiniteMomentsUpTo_unnormalizedSampleMeasure {n_s : ℕ} (xs : Fin n_s → ℝ) (N : ℕ) :
    HasFiniteMomentsUpTo (unnormalizedSampleMeasure xs) N := fun k _ ↦ by
  rw [unnormalizedSampleMeasure_def, integrable_finsetSum_measure]
  intro l _
  exact integrable_dirac (by simp)

/-- Raw moments of `unnormalizedSampleMeasure xs` equal the sample power sums
`∑ l : Fin n_s, (xs l) ^ k`. -/
@[simp, grind =]
theorem rawMoment_unnormalizedSampleMeasure {n_s : ℕ} (xs : Fin n_s → ℝ) (k : ℕ) :
    rawMoment (unnormalizedSampleMeasure xs) k = ∑ l : Fin n_s, (xs l) ^ k := by
  rw [rawMoment_def, unnormalizedSampleMeasure_def,
    integral_finsetSum_measure (fun l _ ↦ integrable_dirac (by simp))]
  exact Finset.sum_congr rfl fun l _ ↦
    integral_dirac' (fun x : ℝ ↦ x ^ k) (xs l) (continuous_id.pow k).stronglyMeasurable

private lemma image_subset_support_unnormalizedSampleMeasure {n_s : ℕ} (xs : Fin n_s → ℝ) :
    ((Finset.univ.image xs : Finset ℝ) : Set ℝ) ⊆ (unnormalizedSampleMeasure xs).support := by
  intro y hy
  rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨l, _, rfl⟩
  rw [Measure.support_eq_forall_isOpen]
  intro U hlU hU
  rw [unnormalizedSampleMeasure_def, FunLike.coe_sum, Finset.sum_apply]
  have hpos : (0 : ℝ≥0∞) < Measure.dirac (xs l) U := by
    rw [Measure.dirac_apply' (xs l) hU.measurableSet, Set.indicator_of_mem hlU]
    exact zero_lt_one
  exact hpos.trans_le (Finset.single_le_sum
    (f := fun c : Fin n_s ↦ Measure.dirac (xs c) U) (fun _ _ ↦ zero_le) (Finset.mem_univ l))

/-- If `xs : Fin n_s → ℝ` attains at least `p + 1` distinct values, then
`hankelMomentMatrix (unnormalizedSampleMeasure xs) p` is strictly positive definite. -/
theorem posDef_hankelMomentMatrix_unnormalizedSampleMeasure {n_s p : ℕ} {xs : Fin n_s → ℝ}
    (hcard : p + 1 ≤ (Finset.univ.image xs).card) :
    (hankelMomentMatrix (unnormalizedSampleMeasure xs) p).PosDef :=
  posDef_hankelMomentMatrix_of_card_subset_support
    (hasFiniteMomentsUpTo_unnormalizedSampleMeasure xs (2 * p))
    (image_subset_support_unnormalizedSampleMeasure xs) hcard

/-- Bundled empirical sample `ProbabilityMeasure ℝ` on a nonempty sample `xs : Fin n_s → ℝ`
(`0 < n_s`). -/
noncomputable def empiricalSampleProbMeasure {n_s : ℕ} (hn : 0 < n_s) (xs : Fin n_s → ℝ) :
    ProbabilityMeasure ℝ :=
  ⟨((n_s : ℝ≥0∞)⁻¹) • ∑ l : Fin n_s, Measure.dirac (xs l), ⟨by
    simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hn.ne') (ENNReal.natCast_ne_top n_s)⟩⟩

/-- The empirical sample probability measure `((n_s : ℝ≥0∞)⁻¹) • ∑ l : Fin n_s, δ_{xs l}` on `ℝ`
for `0 < n_s`. -/
noncomputable def empiricalSampleMeasure {n_s : ℕ} (hn : 0 < n_s) (xs : Fin n_s → ℝ) :
    Measure ℝ :=
  (empiricalSampleProbMeasure hn xs : Measure ℝ)

/-- Definitional unfolding of `MeasureTheory.empiricalSampleMeasure`. -/
theorem empiricalSampleMeasure_def {n_s : ℕ} (hn : 0 < n_s) (xs : Fin n_s → ℝ) :
    empiricalSampleMeasure hn xs = ((n_s : ℝ≥0∞)⁻¹) • ∑ l : Fin n_s, Measure.dirac (xs l) := by
  simp [empiricalSampleMeasure, empiricalSampleProbMeasure]

/-- `empiricalSampleMeasure hn xs` is a Borel probability measure on `ℝ`. -/
instance isProbabilityMeasure_empiricalSampleMeasure {n_s : ℕ} (hn : 0 < n_s) (xs : Fin n_s → ℝ) :
    IsProbabilityMeasure (empiricalSampleMeasure hn xs) :=
  (empiricalSampleProbMeasure hn xs).prop

/-- Every `empiricalSampleMeasure hn xs` has finite moments up to every order `N`. -/
theorem hasFiniteMomentsUpTo_empiricalSampleMeasure {n_s : ℕ} (hn : 0 < n_s) (xs : Fin n_s → ℝ)
    (N : ℕ) :
    HasFiniteMomentsUpTo (empiricalSampleMeasure hn xs) N := fun k hk ↦ by
  rw [empiricalSampleMeasure_def, ← unnormalizedSampleMeasure_def]
  exact (hasFiniteMomentsUpTo_unnormalizedSampleMeasure xs N k hk).smul_measure
    (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hn.ne'))

/-- Raw moments of `empiricalSampleMeasure hn xs` equal the empirical sample averages
`(n_s : ℝ)⁻¹ * ∑ l : Fin n_s, (xs l) ^ k`. -/
@[simp, grind =]
theorem rawMoment_empiricalSampleMeasure {n_s : ℕ} (hn : 0 < n_s) (xs : Fin n_s → ℝ) (k : ℕ) :
    rawMoment (empiricalSampleMeasure hn xs) k = (n_s : ℝ)⁻¹ * ∑ l : Fin n_s, (xs l) ^ k := by
  rw [rawMoment_def, empiricalSampleMeasure_def, ← unnormalizedSampleMeasure_def,
    integral_smul_measure, ← rawMoment_def, rawMoment_unnormalizedSampleMeasure,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]

/-- If `xs : Fin n_s → ℝ` (`0 < n_s`) attains at least `p + 1` distinct values, then
`hankelMomentMatrix (empiricalSampleMeasure hn xs) p` is strictly positive definite. -/
theorem posDef_hankelMomentMatrix_empiricalSampleMeasure {n_s p : ℕ} (hn : 0 < n_s)
    {xs : Fin n_s → ℝ} (hcard : p + 1 ≤ (Finset.univ.image xs).card) :
    (hankelMomentMatrix (empiricalSampleMeasure hn xs) p).PosDef := by
  refine posDef_hankelMomentMatrix_of_card_subset_support
    (hasFiniteMomentsUpTo_empiricalSampleMeasure hn xs (2 * p)) ?_ hcard
  intro y hy
  rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨l, _, rfl⟩
  rw [Measure.support_eq_forall_isOpen]
  intro U hlU hU
  rw [empiricalSampleMeasure_def, ← unnormalizedSampleMeasure_def, smul_apply, smul_eq_mul]
  have h1 : (0 : ℝ≥0∞) < ((n_s : ℝ≥0∞)⁻¹) :=
    ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top n_s)
  have h2 : (0 : ℝ≥0∞) < unnormalizedSampleMeasure xs U := by
    have hmem : xs l ∈ (unnormalizedSampleMeasure xs).support :=
      image_subset_support_unnormalizedSampleMeasure xs
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem xs (Finset.mem_univ l)))
    rw [Measure.support_eq_forall_isOpen] at hmem
    exact hmem U hlU hU
  exact ENNReal.mul_pos h1.ne' h2.ne'

end SampleMeasures

/-! ### Part C: Mysovskikh's orthogonal polynomial basis, uniqueness, and three-term recurrence -/

section MysovskikhBasis

variable {μ : Measure ℝ} {p : ℕ}

/-- The `j`-th Mysovskikh polynomial associated with a positive-definite Hankel moment matrix
`hM : (hankelMomentMatrix μ p).PosDef`, defined from the `j`-th column of `(hM.choleskyUpper)⁻¹`:
`ψ_j(X) = ∑ k : Fin (p + 1), C ((hM.choleskyUpper)⁻¹ k j) * X ^ k`. -/
noncomputable def mysovskikhPoly (hM : (hankelMomentMatrix μ p).PosDef) (j : Fin (p + 1)) :
    ℝ[X] :=
  ∑ k : Fin (p + 1), C ((hM.choleskyUpper)⁻¹ k j) * X ^ (k : ℕ)

/-- Definitional unfolding of `MeasureTheory.mysovskikhPoly`. -/
theorem mysovskikhPoly_def (hM : (hankelMomentMatrix μ p).PosDef) (j : Fin (p + 1)) :
    mysovskikhPoly hM j =
      ∑ k : Fin (p + 1), C ((hM.choleskyUpper)⁻¹ k j) * X ^ (k : ℕ) := rfl

/-- Pointwise evaluation of `mysovskikhPoly hM j` at `x : ℝ`. -/
theorem eval_mysovskikhPoly (hM : (hankelMomentMatrix μ p).PosDef) (j : Fin (p + 1)) (x : ℝ) :
    (mysovskikhPoly hM j).eval x =
      ∑ k : Fin (p + 1), (hM.choleskyUpper)⁻¹ k j * x ^ (k : ℕ) := by
  simp [mysovskikhPoly_def, eval_finsetSum]

/-- The `k`-th monomial coefficient of `mysovskikhPoly hM j`. -/
theorem coeff_mysovskikhPoly (hM : (hankelMomentMatrix μ p).PosDef) (j : Fin (p + 1)) (k : ℕ) :
    (mysovskikhPoly hM j).coeff k =
      if hk : k < p + 1 then (hM.choleskyUpper)⁻¹ ⟨k, hk⟩ j else 0 := by
  rw [mysovskikhPoly_def]
  exact coeff_sum_fin_C_mul_X_pow (fun m ↦ (hM.choleskyUpper)⁻¹ m j) k

/-- Coefficient of `X ^ (k : ℕ)` in `mysovskikhPoly hM j` for `k : Fin (p + 1)`. -/
@[simp, grind =]
theorem coeff_mysovskikhPoly_fin (hM : (hankelMomentMatrix μ p).PosDef) (j k : Fin (p + 1)) :
    (mysovskikhPoly hM j).coeff (k : ℕ) = (hM.choleskyUpper)⁻¹ k j := by
  rw [coeff_mysovskikhPoly, dite_eq_left k.isLt]

/-- All coefficients of `mysovskikhPoly hM j` strictly above degree `j` vanish. -/
theorem coeff_mysovskikhPoly_of_gt (hM : (hankelMomentMatrix μ p).PosDef) (j : Fin (p + 1))
    {k : ℕ} (hk : (j : ℕ) < k) :
    (mysovskikhPoly hM j).coeff k = 0 := by
  rw [coeff_mysovskikhPoly]
  split_ifs with hkp
  · exact hM.isUpperTriangular_choleskyUpper_inv (Fin.lt_def.mpr hk)
  · rfl

/-- Diagonal coefficient `(mysovskikhPoly hM j).coeff j = (hM.choleskyUpper j j)⁻¹`. -/
@[grind =]
theorem coeff_mysovskikhPoly_self (hM : (hankelMomentMatrix μ p).PosDef) (j : Fin (p + 1)) :
    (mysovskikhPoly hM j).coeff (j : ℕ) = (hM.choleskyUpper j j)⁻¹ := by
  rw [coeff_mysovskikhPoly_fin, hM.choleskyUpper_inv_diag_apply]

/-- The `j`-th Mysovskikh polynomial `mysovskikhPoly hM j` has exact degree `j`. -/
@[simp, grind =]
theorem natDegree_mysovskikhPoly (hM : (hankelMomentMatrix μ p).PosDef) (j : Fin (p + 1)) :
    (mysovskikhPoly hM j).natDegree = (j : ℕ) := by
  refine natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · exact natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ coeff_mysovskikhPoly_of_gt hM j hk
  · rw [coeff_mysovskikhPoly_self]
    exact inv_ne_zero (hM.choleskyUpper_diag_pos j).ne'

/-- Leading coefficient formula `(mysovskikhPoly hM j).leadingCoeff = (hM.choleskyUpper j j)⁻¹`. -/
theorem leadingCoeff_mysovskikhPoly (hM : (hankelMomentMatrix μ p).PosDef) (j : Fin (p + 1)) :
    (mysovskikhPoly hM j).leadingCoeff = (hM.choleskyUpper j j)⁻¹ := by
  rw [leadingCoeff, natDegree_mysovskikhPoly, coeff_mysovskikhPoly_self]

/-- Every Mysovskikh polynomial `mysovskikhPoly hM j` has strictly positive leading coefficient. -/
theorem leadingCoeff_mysovskikhPoly_pos (hM : (hankelMomentMatrix μ p).PosDef) (j : Fin (p + 1)) :
    0 < (mysovskikhPoly hM j).leadingCoeff := by
  rw [leadingCoeff_mysovskikhPoly]
  exact inv_pos.mpr (hM.choleskyUpper_diag_pos j)

/-- Every Mysovskikh polynomial `mysovskikhPoly hM j` is nonzero. -/
theorem mysovskikhPoly_ne_zero (hM : (hankelMomentMatrix μ p).PosDef) (j : Fin (p + 1)) :
    mysovskikhPoly hM j ≠ 0 :=
  leadingCoeff_ne_zero.mp (leadingCoeff_mysovskikhPoly_pos hM j).ne'

/-- Under `hM : (hankelMomentMatrix μ p).PosDef`, the zeroth moment satisfies
`rawMoment μ 0 = (hM.choleskyUpper 0 0) ^ 2`. -/
theorem rawMoment_zero_eq_choleskyUpper_sq (hM : (hankelMomentMatrix μ p).PosDef) :
    rawMoment μ 0 = (hM.choleskyUpper 0 0) ^ 2 := by
  have h00 := congrFun (congrFun hM.transpose_choleskyUpper_mul_self 0) 0
  rw [hankelMomentMatrix_apply, Fin.val_zero, add_zero, Matrix.mul_apply] at h00
  rw [Finset.sum_eq_single (0 : Fin (p + 1))] at h00
  · simpa only [Matrix.transpose_apply, sq] using h00.symm
  · intro k _ hk0
    have h0k : (0 : Fin (p + 1)) < k := Fin.pos_iff_ne_zero.mpr hk0
    rw [hM.isUpperTriangular_choleskyUpper h0k, mul_zero]
  · simp

/-- Explicit formula for the degree-zero Mysovskikh polynomial:
`mysovskikhPoly hM 0 = C ((Real.sqrt (rawMoment μ 0))⁻¹)`. -/
theorem mysovskikhPoly_zero (hM : (hankelMomentMatrix μ p).PosDef) :
    mysovskikhPoly hM 0 = C ((Real.sqrt (rawMoment μ 0))⁻¹) := by
  have hdeg : (mysovskikhPoly hM 0).natDegree = 0 := natDegree_mysovskikhPoly hM 0
  rw [eq_C_of_natDegree_eq_zero hdeg]
  congr 1
  have hc0 : (mysovskikhPoly hM 0).coeff 0 = (hM.choleskyUpper 0 0)⁻¹ :=
    coeff_mysovskikhPoly_self hM 0
  rw [hc0, rawMoment_zero_eq_choleskyUpper_sq hM,
    Real.sqrt_sq (hM.choleskyUpper_diag_pos 0).le]

/-- When `μ` is a probability measure, `mysovskikhPoly hM 0 = 1`. -/
@[simp, grind =]
theorem mysovskikhPoly_zero_of_isProbabilityMeasure [IsProbabilityMeasure μ]
    (hM : (hankelMomentMatrix μ p).PosDef) :
    mysovskikhPoly hM 0 = 1 := by
  rw [mysovskikhPoly_zero hM, rawMoment_zero_of_isProbabilityMeasure, Real.sqrt_one,
    inv_one, map_one]

/-- Monomial reconstruction identity: every monomial `X ^ m` (`m : Fin (p + 1)`) expands in the
Mysovskikh basis with coefficients given by the `m`-th column of `hM.choleskyUpper`. -/
theorem X_pow_eq_sum_choleskyUpper_mul_mysovskikhPoly (hM : (hankelMomentMatrix μ p).PosDef)
    (m : Fin (p + 1)) :
    (X : ℝ[X]) ^ (m : ℕ) =
      ∑ j : Fin (p + 1), C (hM.choleskyUpper j m) * mysovskikhPoly hM j := by
  have hRdet : IsUnit hM.choleskyUpper.det :=
    (Matrix.isUnit_iff_isUnit_det hM.choleskyUpper).mp hM.isUnit_choleskyUpper
  have hinv_mul : (hM.choleskyUpper)⁻¹ * hM.choleskyUpper = 1 :=
    Matrix.nonsing_inv_mul hM.choleskyUpper hRdet
  ext k
  rw [coeff_X_pow, finsetSum_coeff]
  simp_rw [coeff_C_mul]
  by_cases hk : k < p + 1
  · let kf : Fin (p + 1) := ⟨k, hk⟩
    have hcoeff : ∀ j : Fin (p + 1),
        (mysovskikhPoly hM j).coeff k = (hM.choleskyUpper)⁻¹ kf j :=
      fun j ↦ coeff_mysovskikhPoly_fin hM j kf
    simp_rw [hcoeff]
    have hsum : (∑ j : Fin (p + 1), hM.choleskyUpper j m * (hM.choleskyUpper)⁻¹ kf j) =
        ((hM.choleskyUpper)⁻¹ * hM.choleskyUpper) kf m := by
      rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [hsum, hinv_mul, Matrix.one_apply]
    by_cases hkm : k = (m : ℕ)
    · have hkfm : kf = m := Fin.ext hkm
      simp [hkm, hkfm]
    · have hkfm : kf ≠ m := fun h ↦ hkm (congrArg Fin.val h)
      simp [hkm, hkfm]
  · have hkm : ¬ (k = (m : ℕ)) := by omega
    rw [ite_eq_right hkm]
    symm
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [coeff_mysovskikhPoly_of_gt hM j (by omega), mul_zero]

/-- The family `mysovskikhPoly hM : Fin (p + 1) → ℝ[X]` is linearly independent over `ℝ`. -/
theorem linearIndependent_mysovskikhPoly (hM : (hankelMomentMatrix μ p).PosDef) :
    LinearIndependent ℝ (mysovskikhPoly hM) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hRdet : IsUnit hM.choleskyUpper.det :=
    (Matrix.isUnit_iff_isUnit_det hM.choleskyUpper).mp hM.isUnit_choleskyUpper
  have hRinv_c : (hM.choleskyUpper)⁻¹ *ᵥ c = 0 := funext fun k ↦ by
    have hk := congrArg (fun P : ℝ[X] ↦ P.coeff (k : ℕ)) hc
    rw [finsetSum_coeff, coeff_zero] at hk
    simp only [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, coeff_mysovskikhPoly_fin] at hk
    simpa only [Matrix.mulVec, dotProduct, Pi.zero_apply, mul_comm] using hk
  have hc_eq : c = (hM.choleskyUpper * (hM.choleskyUpper)⁻¹) *ᵥ c := by
    rw [Matrix.mul_nonsing_inv hM.choleskyUpper hRdet, Matrix.one_mulVec]
  intro j
  have h0 : c = 0 := by rw [hc_eq, ← Matrix.mulVec_mulVec, hRinv_c, Matrix.mulVec_zero]
  exact congrFun h0 j

/-- Graded expansion in the Mysovskikh basis: for every `d ≤ p` and every polynomial `q : ℝ[X]`
with `q.natDegree ≤ d`, there exist coefficients `c : Fin (p + 1) → ℝ` vanishing for `j > d` such
that `q = ∑ j : Fin (p + 1), C (c j) * mysovskikhPoly hM j`. -/
theorem exists_eq_sum_mysovskikhPoly (hM : (hankelMomentMatrix μ p).PosDef) {d : ℕ} (hd : d ≤ p)
    {q : ℝ[X]} (hq : q.natDegree ≤ d) :
    ∃ c : Fin (p + 1) → ℝ,
      (∀ j : Fin (p + 1), d < (j : ℕ) → c j = 0) ∧
        q = ∑ j : Fin (p + 1), C (c j) * mysovskikhPoly hM j := by
  let c : Fin (p + 1) → ℝ := fun j ↦ ∑ m : Fin (p + 1), hM.choleskyUpper j m * q.coeff (m : ℕ)
  refine ⟨c, fun j hj ↦ ?_, ?_⟩
  · refine Finset.sum_eq_zero fun m _ ↦ ?_
    rcases lt_or_ge (m : ℕ) (j : ℕ) with hlt | hge
    · rw [hM.isUpperTriangular_choleskyUpper (Fin.lt_def.mpr hlt), zero_mul]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
  · have hq_mono : q = ∑ m : Fin (p + 1), C (q.coeff (m : ℕ)) * X ^ (m : ℕ) := by
      ext k
      rw [coeff_sum_fin_C_mul_X_pow]
      split_ifs with hk
      · rfl
      · exact coeff_eq_zero_of_natDegree_lt (by omega)
    calc q
        = ∑ m : Fin (p + 1), C (q.coeff (m : ℕ)) *
            (∑ j : Fin (p + 1), C (hM.choleskyUpper j m) * mysovskikhPoly hM j) := by
          conv_lhs => rw [hq_mono]
          exact Finset.sum_congr rfl fun m _ ↦ by
            rw [← X_pow_eq_sum_choleskyUpper_mul_mysovskikhPoly hM m]
      _ = ∑ m : Fin (p + 1), ∑ j : Fin (p + 1),
            C (hM.choleskyUpper j m * q.coeff (m : ℕ)) * mysovskikhPoly hM j :=
          Finset.sum_congr rfl fun m _ ↦ by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [C.map_mul]; ring
      _ = ∑ j : Fin (p + 1), C (c j) * mysovskikhPoly hM j := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ by
            dsimp only [c]
            rw [map_sum, Finset.sum_mul]

/-- The `ℝ`-span of `{mysovskikhPoly hM 0, …, mysovskikhPoly hM p}` equals
`Polynomial.degreeLE ℝ p`. -/
theorem span_range_mysovskikhPoly (hM : (hankelMomentMatrix μ p).PosDef) :
    Submodule.span ℝ (Set.range (mysovskikhPoly hM)) = degreeLE ℝ p := by
  refine le_antisymm ?_ fun q hq ↦ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, mem_degreeLE]
    exact degree_le_of_natDegree_le
      (by rw [natDegree_mysovskikhPoly]; exact Nat.le_of_lt_succ j.isLt)
  · have hq_deg : q.natDegree ≤ p := natDegree_le_of_degree_le (mem_degreeLE.mp hq)
    obtain ⟨c, _, rfl⟩ := exists_eq_sum_mysovskikhPoly hM le_rfl hq_deg
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    rw [← smul_eq_C_mul]
    exact Submodule.smul_mem _ (c j) (Submodule.subset_span ⟨j, rfl⟩)

/-- **Mysovskikh's orthonormality theorem**: under `HasFiniteMomentsUpTo μ (2 * p)` and
`hM : (hankelMomentMatrix μ p).PosDef`, the Mysovskikh polynomials form an orthonormal system in
`L²(μ)`: `∫ x, (mysovskikhPoly hM i).eval x * (mysovskikhPoly hM j).eval x ∂μ = δ_{i, j}`. -/
theorem integral_mysovskikhPoly_mul (hM : (hankelMomentMatrix μ p).PosDef)
    (hmom : HasFiniteMomentsUpTo μ (2 * p)) (i j : Fin (p + 1)) :
    ∫ x, (mysovskikhPoly hM i).eval x * (mysovskikhPoly hM j).eval x ∂μ =
      if i = j then 1 else 0 := by
  let R := hM.choleskyUpper
  have hRdet : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hM.isUnit_choleskyUpper
  simp_rw [eval_mysovskikhPoly]
  rw [← dotProduct_hankelMomentMatrix_mulVec_right hmom
    (fun a ↦ R⁻¹ a i) (fun b ↦ R⁻¹ b j)]
  have hentry :
      ((fun a ↦ R⁻¹ a i) ⬝ᵥ (hankelMomentMatrix μ p *ᵥ fun b ↦ R⁻¹ b j)) =
        ((R⁻¹)ᵀ * hankelMomentMatrix μ p * R⁻¹) i j := by
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
      Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
  have horth : (R⁻¹)ᵀ * hankelMomentMatrix μ p * R⁻¹ = 1 := by
    calc (R⁻¹)ᵀ * hankelMomentMatrix μ p * R⁻¹
        = (R⁻¹)ᵀ * (Rᵀ * R) * R⁻¹ := by rw [hM.transpose_choleskyUpper_mul_self]
      _ = ((R⁻¹)ᵀ * Rᵀ) * (R * R⁻¹) := by simp only [Matrix.mul_assoc]
      _ = (R * R⁻¹)ᵀ * (R * R⁻¹) := by rw [← Matrix.transpose_mul]
      _ = 1 := by rw [Matrix.mul_nonsing_inv R hRdet, Matrix.transpose_one, Matrix.one_mul]
  rw [hentry, horth, Matrix.one_apply]

/-- Unit `L²(μ)` norm squared `∫ x, (mysovskikhPoly hM j).eval x ^ 2 ∂μ = 1`. -/
theorem integral_mysovskikhPoly_sq (hM : (hankelMomentMatrix μ p).PosDef)
    (hmom : HasFiniteMomentsUpTo μ (2 * p)) (j : Fin (p + 1)) :
    ∫ x, (mysovskikhPoly hM j).eval x ^ 2 ∂μ = 1 := by
  simpa only [sq, ↓reduceIte] using integral_mysovskikhPoly_mul hM hmom j j

/-- For a probability measure `μ` with finite moments up to `2 * p`, every Mysovskikh polynomial
of index `j ≠ 0` has mean zero: `∫ x, (mysovskikhPoly hM j).eval x ∂μ = 0`. -/
theorem integral_mysovskikhPoly_of_ne_zero [IsProbabilityMeasure μ]
    (hM : (hankelMomentMatrix μ p).PosDef) (hmom : HasFiniteMomentsUpTo μ (2 * p))
    {j : Fin (p + 1)} (hj : j ≠ 0) :
    ∫ x, (mysovskikhPoly hM j).eval x ∂μ = 0 := by
  have horth := integral_mysovskikhPoly_mul hM hmom 0 j
  simpa [mysovskikhPoly_zero_of_isProbabilityMeasure hM, hj.symm] using horth

private lemma integral_sum_mysovskikhPoly_mul (hM : (hankelMomentMatrix μ p).PosDef)
    (hmom : HasFiniteMomentsUpTo μ (2 * p)) (c : Fin (p + 1) → ℝ) (k : Fin (p + 1)) :
    ∫ x, (∑ j : Fin (p + 1), C (c j) * mysovskikhPoly hM j).eval x *
      (mysovskikhPoly hM k).eval x ∂μ = c k := by
  simp_rw [eval_finsetSum, Finset.sum_mul, eval_mul, eval_C, mul_assoc]
  rw [integral_finsetSum _ fun j _ ↦ ?_]
  · simp_rw [integral_const_mul, integral_mysovskikhPoly_mul hM hmom]
    rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk]) (by simp)]
    simp
  · refine (hmom.integrable_eval_mul_eval ?_).const_mul (c j)
    rw [natDegree_mysovskikhPoly, natDegree_mysovskikhPoly]
    omega

/-- **Canonical uniqueness of the Mysovskikh basis**: under `HasFiniteMomentsUpTo μ (2 * p)` and
`hM : (hankelMomentMatrix μ p).PosDef`, any family `φ : Fin (p + 1) → ℝ[X]` of positive-leading-
coefficient polynomials with `(φ j).natDegree = j` that is orthonormal in `L²(μ)` coincides with
`mysovskikhPoly hM`. -/
theorem eq_mysovskikhPoly_of_orthonormal (hM : (hankelMomentMatrix μ p).PosDef)
    (hmom : HasFiniteMomentsUpTo μ (2 * p)) {φ : Fin (p + 1) → ℝ[X]}
    (hdeg : ∀ j : Fin (p + 1), (φ j).natDegree = (j : ℕ))
    (hlead : ∀ j : Fin (p + 1), 0 < (φ j).leadingCoeff)
    (horth : ∀ i j : Fin (p + 1), ∫ x, (φ i).eval x * (φ j).eval x ∂μ = if i = j then 1 else 0) :
    φ = mysovskikhPoly hM := by
  suffices hall : ∀ (m : ℕ) (hm : m < p + 1), φ ⟨m, hm⟩ = mysovskikhPoly hM ⟨m, hm⟩ from
    funext fun j ↦ hall j.1 j.2
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    let jf : Fin (p + 1) := ⟨m, hm⟩
    obtain ⟨c, hc_gt, hφ_eq⟩ := exists_eq_sum_mysovskikhPoly hM
      (d := m) (by omega) (q := φ jf) (by rw [hdeg jf])
    have hc_lt : ∀ l : Fin (p + 1), (l : ℕ) < m → c l = 0 := fun l hlm ↦ by
      have hl_eq : φ l = mysovskikhPoly hM l := ih l.1 hlm l.2
      have h0 : ∫ x, (φ jf).eval x * (mysovskikhPoly hM l).eval x ∂μ = 0 := by
        rw [← hl_eq, horth jf l,
          ite_eq_right (by intro h; exact hlm.ne (congrArg Fin.val h.symm))]
      have hck := integral_sum_mysovskikhPoly_mul hM hmom c l
      rw [← hφ_eq] at hck
      exact hck.symm.trans h0
    have hφ_single : φ jf = C (c jf) * mysovskikhPoly hM jf := by
      rw [hφ_eq]
      refine Finset.sum_eq_single jf (fun l _ hlj ↦ ?_) (by simp)
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hlj) with hlt | hgt
      · rw [hc_lt l hlt, map_zero, zero_mul]
      · rw [hc_gt l hgt, map_zero, zero_mul]
    have hcj_pos : 0 < c jf := by
      have hl := hlead jf
      rw [hφ_single, leadingCoeff_mul, leadingCoeff_C] at hl
      exact pos_of_mul_pos_left hl (leadingCoeff_mysovskikhPoly_pos hM jf).le
    have hcj_sq : c jf ^ 2 = 1 := by
      have h1 := horth jf jf
      simp only [↓reduceIte, hφ_single, eval_mul, eval_C] at h1
      have hrew : (fun x : ℝ ↦ c jf * (mysovskikhPoly hM jf).eval x *
          (c jf * (mysovskikhPoly hM jf).eval x)) =
            fun x : ℝ ↦ c jf ^ 2 * (mysovskikhPoly hM jf).eval x ^ 2 := by ext x; ring
      rw [hrew, integral_const_mul, integral_mysovskikhPoly_sq hM hmom jf, mul_one] at h1
      exact h1
    have hcj_one : c jf = 1 := by nlinarith
    rw [hφ_single, hcj_one, map_one, one_mul]

end MysovskikhBasis

/-! ### Three-term recurrence and Rutishauser Cholesky quotient formulas -/

section ThreeTermRecurrence

variable {μ : Measure ℝ} {p : ℕ}

/-- Off-diagonal recurrence coefficient `β_k = R_{k+1, k+1} / R_{k, k}` (`k : Fin p`) of the
Mysovskikh orthonormal polynomial system. -/
noncomputable def mysovskikhBeta (hM : (hankelMomentMatrix μ p).PosDef) (k : Fin p) : ℝ :=
  hM.choleskyUpper k.succ k.succ / hM.choleskyUpper k.castSucc k.castSucc

/-- Definitional unfolding of `MeasureTheory.mysovskikhBeta`. -/
theorem mysovskikhBeta_def (hM : (hankelMomentMatrix μ p).PosDef) (k : Fin p) :
    mysovskikhBeta hM k =
      hM.choleskyUpper k.succ k.succ / hM.choleskyUpper k.castSucc k.castSucc := rfl

/-- Every off-diagonal recurrence coefficient `mysovskikhBeta hM k` is strictly positive. -/
theorem mysovskikhBeta_pos (hM : (hankelMomentMatrix μ p).PosDef) (k : Fin p) :
    0 < mysovskikhBeta hM k :=
  div_pos (hM.choleskyUpper_diag_pos k.succ) (hM.choleskyUpper_diag_pos k.castSucc)

/-- Diagonal recurrence coefficient `α_k = ∫ x, x * (mysovskikhPoly hM k).eval x ^ 2 ∂μ`
(`k : Fin (p + 1)`) of the Mysovskikh orthonormal polynomial system. -/
noncomputable def mysovskikhAlpha (hM : (hankelMomentMatrix μ p).PosDef) (k : Fin (p + 1)) : ℝ :=
  ∫ x, x * (mysovskikhPoly hM k).eval x ^ 2 ∂μ

/-- Definitional unfolding of `MeasureTheory.mysovskikhAlpha`. -/
theorem mysovskikhAlpha_def (hM : (hankelMomentMatrix μ p).PosDef) (k : Fin (p + 1)) :
    mysovskikhAlpha hM k = ∫ x, x * (mysovskikhPoly hM k).eval x ^ 2 ∂μ := rfl

private lemma X_mul_mysovskikhPoly_expansion (hM : (hankelMomentMatrix μ p).PosDef)
    (hmom : HasFiniteMomentsUpTo μ (2 * p)) (k : Fin p) :
    X * mysovskikhPoly hM k.castSucc =
      ∑ j : Fin (p + 1),
        C (∫ x, x * (mysovskikhPoly hM k.castSucc).eval x * (mysovskikhPoly hM j).eval x ∂μ) *
          mysovskikhPoly hM j ∧
      (∀ j : Fin (p + 1), (k : ℕ) + 1 < (j : ℕ) →
        ∫ x, x * (mysovskikhPoly hM k.castSucc).eval x * (mysovskikhPoly hM j).eval x ∂μ = 0) := by
  have hdeg_X : (X * mysovskikhPoly hM k.castSucc).natDegree ≤ (k : ℕ) + 1 := by
    rw [natDegree_mul X_ne_zero (mysovskikhPoly_ne_zero hM k.castSucc), natDegree_X,
      natDegree_mysovskikhPoly, Fin.val_castSucc, add_comm]
  obtain ⟨c, hc_gt, hexp⟩ := exists_eq_sum_mysovskikhPoly hM (d := (k : ℕ) + 1) (by omega) hdeg_X
  have hc_int : ∀ j : Fin (p + 1),
      c j = ∫ x, x * (mysovskikhPoly hM k.castSucc).eval x * (mysovskikhPoly hM j).eval x ∂μ := by
    intro j
    have hck := (integral_sum_mysovskikhPoly_mul hM hmom c j).symm
    rw [← hexp] at hck
    simpa only [eval_mul, eval_X] using hck
  refine ⟨?_, fun j hj ↦ by rw [← hc_int j]; exact hc_gt j hj⟩
  rw [hexp]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hc_int j]

/-- Under `HasFiniteMomentsUpTo μ (2 * p)`, `mysovskikhBeta hM k` equals the `L²(μ)` coupling
integral `∫ x, x * (mysovskikhPoly hM k.castSucc).eval x * (mysovskikhPoly hM k.succ).eval x ∂μ`. -/
theorem mysovskikhBeta_eq_integral (hM : (hankelMomentMatrix μ p).PosDef)
    (hmom : HasFiniteMomentsUpTo μ (2 * p)) (k : Fin p) :
    mysovskikhBeta hM k =
      ∫ x, x * (mysovskikhPoly hM k.castSucc).eval x * (mysovskikhPoly hM k.succ).eval x ∂μ := by
  obtain ⟨hexp, hvanish⟩ := X_mul_mysovskikhPoly_expansion hM hmom k
  have hcoeff := congrArg (fun P : ℝ[X] ↦ P.coeff ((k : ℕ) + 1)) hexp
  have hlhs : (X * mysovskikhPoly hM k.castSucc).coeff ((k : ℕ) + 1) =
      (hM.choleskyUpper k.castSucc k.castSucc)⁻¹ := by
    rw [coeff_X_mul, ← Fin.val_castSucc k, coeff_mysovskikhPoly_self]
  rw [hlhs, finsetSum_coeff] at hcoeff
  rw [Finset.sum_eq_single k.succ] at hcoeff
  · rw [coeff_C_mul, ← Fin.val_succ k, coeff_mysovskikhPoly_self] at hcoeff
    set b : ℝ := ∫ x, x * (mysovskikhPoly hM k.castSucc).eval x *
      (mysovskikhPoly hM k.succ).eval x ∂μ
    set r0 : ℝ := hM.choleskyUpper k.castSucc k.castSucc
    set r1 : ℝ := hM.choleskyUpper k.succ k.succ
    have hk1 : r1 ≠ 0 := (hM.choleskyUpper_diag_pos k.succ).ne'
    change r0⁻¹ = b * r1⁻¹ at hcoeff
    rw [mysovskikhBeta_def]
    change r1 / r0 = b
    have hmul : r0⁻¹ * r1 = b * r1⁻¹ * r1 := congrArg (· * r1) hcoeff
    rw [mul_assoc, inv_mul_cancel₀ hk1, mul_one, inv_mul_eq_div] at hmul
    exact hmul
  · intro j _ hjs
    rw [coeff_C_mul]
    have hne : (j : ℕ) ≠ (k : ℕ) + 1 := fun h ↦ hjs (Fin.ext (by simpa [Fin.val_succ] using h))
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [coeff_mysovskikhPoly_of_gt hM j hlt, mul_zero]
    · rw [hvanish j hgt, zero_mul]
  · simp

/-- **Base step (`k = 0`) of the Mysovskikh three-term recurrence**: when `0 < p` and `μ` has
finite moments up to `2 * p`,
`X * mysovskikhPoly hM 0 = C (mysovskikhAlpha hM 0) * mysovskikhPoly hM 0 +
  C (mysovskikhBeta hM ⟨0, hp⟩) * mysovskikhPoly hM ⟨1, _⟩`. -/
theorem X_mul_mysovskikhPoly_zero (hM : (hankelMomentMatrix μ p).PosDef)
    (hmom : HasFiniteMomentsUpTo μ (2 * p)) (hp : 0 < p) :
    X * mysovskikhPoly hM 0 =
      C (mysovskikhAlpha hM 0) * mysovskikhPoly hM 0 +
        C (mysovskikhBeta hM ⟨0, hp⟩) * mysovskikhPoly hM ⟨1, Nat.succ_lt_succ hp⟩ := by
  let k0 : Fin p := ⟨0, hp⟩
  obtain ⟨hexp, hvanish⟩ := X_mul_mysovskikhPoly_expansion hM hmom k0
  have hk0_cast : k0.castSucc = (0 : Fin (p + 1)) := rfl
  have hk0_succ : k0.succ = ⟨1, Nat.succ_lt_succ hp⟩ := rfl
  rw [hk0_cast] at hexp hvanish
  rw [hexp]
  have hpair : ({(0 : Fin (p + 1)), k0.succ} : Finset (Fin (p + 1))) ⊆ Finset.univ :=
    Finset.subset_univ _
  rw [← Finset.sum_subset hpair]
  · rw [Finset.sum_pair (by simp [k0])]
    have ha0 : ∫ x, x * (mysovskikhPoly hM 0).eval x * (mysovskikhPoly hM 0).eval x ∂μ =
        mysovskikhAlpha hM 0 := by
      rw [mysovskikhAlpha_def]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
    have hb0 : ∫ x, x * (mysovskikhPoly hM 0).eval x * (mysovskikhPoly hM k0.succ).eval x ∂μ =
        mysovskikhBeta hM k0 := by
      have hb := (mysovskikhBeta_eq_integral hM hmom k0).symm
      rwa [hk0_cast] at hb
    rw [ha0, hb0, hk0_succ]
  · intro j _ hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    have hj_gt : (k0 : ℕ) + 1 < (j : ℕ) := by
      have h0 : (j : ℕ) ≠ 0 := fun h ↦ hj.1 (Fin.ext h)
      have h1 : (j : ℕ) ≠ 1 := fun h ↦ hj.2 (Fin.ext h)
      change 0 + 1 < (j : ℕ)
      omega
    rw [hvanish j hj_gt, map_zero, zero_mul]

/-- **Rutishauser Cholesky formula for `α_0`**: when `0 < p` and `μ` has finite moments up to
`2 * p`, `mysovskikhAlpha hM 0 = hM.choleskyUpper 0 1 / hM.choleskyUpper 0 0`. -/
theorem mysovskikhAlpha_zero_eq_choleskyUpper (hM : (hankelMomentMatrix μ p).PosDef)
    (hmom : HasFiniteMomentsUpTo μ (2 * p)) (hp : 0 < p) :
    mysovskikhAlpha hM 0 = hM.choleskyUpper 0 ⟨1, Nat.succ_lt_succ hp⟩ / hM.choleskyUpper 0 0 := by
  let k0 : Fin p := ⟨0, hp⟩
  have hrec := congrArg (fun P : ℝ[X] ↦ P.coeff 0) (X_mul_mysovskikhPoly_zero hM hmom hp)
  simp only [coeff_X_mul_zero, coeff_add, coeff_C_mul] at hrec
  have hc0 : (mysovskikhPoly hM 0).coeff 0 = (hM.choleskyUpper 0 0)⁻¹ :=
    coeff_mysovskikhPoly_self hM 0
  have hc1 : (mysovskikhPoly hM ⟨1, Nat.succ_lt_succ hp⟩).coeff 0 =
      (hM.choleskyUpper)⁻¹ k0.castSucc k0.succ :=
    coeff_mysovskikhPoly_fin hM k0.succ k0.castSucc
  rw [hc0, hc1, hM.choleskyUpper_inv_castSucc_succ k0, mysovskikhBeta_def] at hrec
  have hk0_cast : k0.castSucc = (0 : Fin (p + 1)) := rfl
  have hk0_succ : k0.succ = ⟨1, Nat.succ_lt_succ hp⟩ := rfl
  rw [hk0_cast, hk0_succ] at hrec
  set r00 : ℝ := hM.choleskyUpper 0 0
  set r01 : ℝ := hM.choleskyUpper 0 ⟨1, Nat.succ_lt_succ hp⟩
  set r11 : ℝ := hM.choleskyUpper ⟨1, Nat.succ_lt_succ hp⟩ ⟨1, Nat.succ_lt_succ hp⟩
  have hr0 : r00 ≠ 0 := (hM.choleskyUpper_diag_pos 0).ne'
  have hr1 : r11 ≠ 0 := (hM.choleskyUpper_diag_pos ⟨1, Nat.succ_lt_succ hp⟩).ne'
  apply eq_div_of_mul_eq hr0
  have hsimp :
      (mysovskikhAlpha hM 0 * r00⁻¹ + r11 / r00 * (-r01 / (r00 * r11))) * r00 ^ 2 =
      mysovskikhAlpha hM 0 * r00 - r01 := by
    field_simp [hr0, hr1]; ring
  have hmul : (mysovskikhAlpha hM 0 * r00⁻¹ + r11 / r00 * (-r01 / (r00 * r11))) * r00 ^ 2 = 0 := by
    rw [← hrec, zero_mul]
  linarith

/-- **General step (`1 ≤ k`, `k + 1 ≤ p`) of the Mysovskikh three-term recurrence**: under
`HasFiniteMomentsUpTo μ (2 * p)`,
`X * ψ_k = C β_{k-1} * ψ_{k-1} + C α_k * ψ_k + C β_k * ψ_{k+1}`. -/
theorem X_mul_mysovskikhPoly_of_one_le (hM : (hankelMomentMatrix μ p).PosDef)
    (hmom : HasFiniteMomentsUpTo μ (2 * p)) {k : ℕ} (hk₁ : 1 ≤ k) (hkp : k + 1 ≤ p) :
    X * mysovskikhPoly hM ⟨k, by omega⟩ =
      C (mysovskikhBeta hM ⟨k - 1, by omega⟩) * mysovskikhPoly hM ⟨k - 1, by omega⟩ +
        C (mysovskikhAlpha hM ⟨k, by omega⟩) * mysovskikhPoly hM ⟨k, by omega⟩ +
        C (mysovskikhBeta hM ⟨k, by omega⟩) * mysovskikhPoly hM ⟨k + 1, by omega⟩ := by
  let kf : Fin p := ⟨k, by omega⟩
  let kprev : Fin p := ⟨k - 1, by omega⟩
  let i0 : Fin (p + 1) := ⟨k - 1, by omega⟩
  let i1 : Fin (p + 1) := ⟨k, by omega⟩
  let i2 : Fin (p + 1) := ⟨k + 1, by omega⟩
  have hkf_cast : kf.castSucc = i1 := rfl
  have hkf_succ : kf.succ = i2 := rfl
  have hkprev_cast : kprev.castSucc = i0 := rfl
  have hkprev_succ : kprev.succ = i1 := Fin.ext (by simp [kprev, i1]; omega)
  obtain ⟨hexp, hvanish⟩ := X_mul_mysovskikhPoly_expansion hM hmom kf
  rw [hkf_cast] at hexp hvanish
  change X * mysovskikhPoly hM i1 =
    C (mysovskikhBeta hM kprev) * mysovskikhPoly hM i0 +
      C (mysovskikhAlpha hM i1) * mysovskikhPoly hM i1 +
      C (mysovskikhBeta hM kf) * mysovskikhPoly hM i2
  rw [hexp]
  have h01 : i0 ≠ i1 := fun h ↦ by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
  have h02 : i0 ≠ i2 := fun h ↦ by have := congrArg Fin.val h; dsimp [i0, i2] at this; omega
  have h12 : i1 ≠ i2 := fun h ↦ by have := congrArg Fin.val h; dsimp [i1, i2] at this; omega
  have htriple : ({i0, i1, i2} : Finset (Fin (p + 1))) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset htriple]
  · rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_pair h12, ← add_assoc]
    have hc0 : ∫ x, x * (mysovskikhPoly hM i1).eval x * (mysovskikhPoly hM i0).eval x ∂μ =
        mysovskikhBeta hM kprev := by
      rw [mysovskikhBeta_eq_integral hM hmom kprev, hkprev_cast, hkprev_succ]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
    have hc1 : ∫ x, x * (mysovskikhPoly hM i1).eval x * (mysovskikhPoly hM i1).eval x ∂μ =
        mysovskikhAlpha hM i1 := by
      rw [mysovskikhAlpha_def]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
    have hc2 : ∫ x, x * (mysovskikhPoly hM i1).eval x * (mysovskikhPoly hM i2).eval x ∂μ =
        mysovskikhBeta hM kf := by
      have hb := (mysovskikhBeta_eq_integral hM hmom kf).symm
      rwa [hkf_cast, hkf_succ] at hb
    rw [hc0, hc1, hc2]
  · intro j _ hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    have hji0 : (j : ℕ) ≠ k - 1 := fun h ↦ hj.1 (Fin.ext h)
    have hji1 : (j : ℕ) ≠ k := fun h ↦ hj.2.1 (Fin.ext h)
    have hji2 : (j : ℕ) ≠ k + 1 := fun h ↦ hj.2.2 (Fin.ext h)
    rcases lt_or_gt_of_ne hji0 with hlt | hgt
    · let jf : Fin p := ⟨j.1, by omega⟩
      obtain ⟨hexp_j, hvanish_j⟩ := X_mul_mysovskikhPoly_expansion hM hmom jf
      have hjf_cast : jf.castSucc = j := Fin.ext rfl
      have hij_eq :
          ∫ x, x * (mysovskikhPoly hM i1).eval x * (mysovskikhPoly hM j).eval x ∂μ =
            ∫ x, (X * mysovskikhPoly hM jf.castSucc).eval x * (mysovskikhPoly hM i1).eval x ∂μ := by
        rw [hjf_cast]
        exact integral_congr_ae (ae_of_all _ fun x ↦ by simp only [eval_mul, eval_X]; ring)
      have hzero :
          ∫ x, x * (mysovskikhPoly hM i1).eval x * (mysovskikhPoly hM j).eval x ∂μ = 0 := by
        rw [hij_eq, hexp_j, integral_sum_mysovskikhPoly_mul hM hmom]
        exact hvanish_j i1 (by change j.1 + 1 < k; omega)
      rw [hzero, map_zero, zero_mul]
    · have hj_gt2 : (kf : ℕ) + 1 < (j : ℕ) := by
        change k + 1 < (j : ℕ)
        omega
      rw [hvanish j hj_gt2, map_zero, zero_mul]

/-- **Rutishauser Cholesky formula for `α_k` (`1 ≤ k`, `k + 1 ≤ p`)**: under
`HasFiniteMomentsUpTo μ (2 * p)`,
`mysovskikhAlpha hM k = R_{k, k+1} / R_{k, k} - R_{k-1, k} / R_{k-1, k-1}`. -/
theorem mysovskikhAlpha_eq_choleskyUpper_of_one_le (hM : (hankelMomentMatrix μ p).PosDef)
    (hmom : HasFiniteMomentsUpTo μ (2 * p)) {k : ℕ} (hk₁ : 1 ≤ k) (hkp : k + 1 ≤ p) :
    mysovskikhAlpha hM ⟨k, by omega⟩ =
      hM.choleskyUpper ⟨k, by omega⟩ ⟨k + 1, by omega⟩ /
          hM.choleskyUpper ⟨k, by omega⟩ ⟨k, by omega⟩ -
        hM.choleskyUpper ⟨k - 1, by omega⟩ ⟨k, by omega⟩ /
          hM.choleskyUpper ⟨k - 1, by omega⟩ ⟨k - 1, by omega⟩ := by
  let kf : Fin p := ⟨k, by omega⟩
  let kprev : Fin p := ⟨k - 1, by omega⟩
  let i0 : Fin (p + 1) := ⟨k - 1, by omega⟩
  let i1 : Fin (p + 1) := ⟨k, by omega⟩
  let i2 : Fin (p + 1) := ⟨k + 1, by omega⟩
  have hkf_cast : kf.castSucc = i1 := rfl
  have hkf_succ : kf.succ = i2 := rfl
  have hkprev_cast : kprev.castSucc = i0 := rfl
  have hkprev_succ : kprev.succ = i1 := Fin.ext (by simp [kprev, i1]; omega)
  have hpoly :
      X * mysovskikhPoly hM i1 =
        C (mysovskikhBeta hM kprev) * mysovskikhPoly hM i0 +
          C (mysovskikhAlpha hM i1) * mysovskikhPoly hM i1 +
          C (mysovskikhBeta hM kf) * mysovskikhPoly hM i2 :=
    X_mul_mysovskikhPoly_of_one_le hM hmom hk₁ hkp
  have hrec := congrArg (fun P : ℝ[X] ↦ P.coeff k) hpoly
  have hX_coeff : (X * mysovskikhPoly hM i1).coeff k = (mysovskikhPoly hM i1).coeff (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega]
    exact coeff_X_mul (mysovskikhPoly hM i1) (k - 1)
  rw [hX_coeff] at hrec
  simp only [coeff_add, coeff_C_mul] at hrec
  have hprev_zero : (mysovskikhPoly hM i0).coeff k = 0 :=
    coeff_mysovskikhPoly_of_gt hM i0 (by change k - 1 < k; omega)
  have hsub_k : (mysovskikhPoly hM i1).coeff (k - 1) =
      (hM.choleskyUpper)⁻¹ kprev.castSucc kprev.succ := by
    rw [hkprev_succ]
    exact coeff_mysovskikhPoly_fin hM i1 kprev.castSucc
  have hdiag_k : (mysovskikhPoly hM i1).coeff k = (hM.choleskyUpper i1 i1)⁻¹ :=
    coeff_mysovskikhPoly_self hM i1
  have hsub_k1 : (mysovskikhPoly hM i2).coeff k = (hM.choleskyUpper)⁻¹ kf.castSucc kf.succ :=
    coeff_mysovskikhPoly_fin hM kf.succ kf.castSucc
  rw [hprev_zero, mul_zero, zero_add, hsub_k, hdiag_k, hsub_k1,
    hM.choleskyUpper_inv_castSucc_succ kprev, hM.choleskyUpper_inv_castSucc_succ kf,
    mysovskikhBeta_def, hkprev_cast, hkprev_succ, hkf_cast, hkf_succ] at hrec
  set r00 : ℝ := hM.choleskyUpper i0 i0
  set r01 : ℝ := hM.choleskyUpper i0 i1
  set r11 : ℝ := hM.choleskyUpper i1 i1
  set r12 : ℝ := hM.choleskyUpper i1 i2
  set r22 : ℝ := hM.choleskyUpper i2 i2
  have hr00 : r00 ≠ 0 := (hM.choleskyUpper_diag_pos i0).ne'
  have hr11 : r11 ≠ 0 := (hM.choleskyUpper_diag_pos i1).ne'
  have hr22 : r22 ≠ 0 := (hM.choleskyUpper_diag_pos i2).ne'
  have hlhs : -r01 / (r00 * r11) * r11 = -(r01 / r00) := by
    field_simp [hr00, hr11]
  have hrhs :
      (mysovskikhAlpha hM i1 * r11⁻¹ + r22 / r11 * (-r12 / (r11 * r22))) * r11 =
      mysovskikhAlpha hM i1 - r12 / r11 := by
    field_simp [hr11, hr22]; ring
  have hmul : -r01 / (r00 * r11) * r11 =
      (mysovskikhAlpha hM i1 * r11⁻¹ + r22 / r11 * (-r12 / (r11 * r22))) * r11 :=
    congrArg (· * r11) hrec
  change mysovskikhAlpha hM i1 = r12 / r11 - r01 / r00
  linarith

end ThreeTermRecurrence

/-! ### Positive and negative benchmark witnesses -/

section Witnesses

open Polynomial

/-- The symmetric two-point probability measure `(1 / 2) • (δ_{-1} + δ_1)` on `ℝ`. -/
noncomputable def twoPointSymmMeasure : Measure ℝ :=
  ((2 : ℝ≥0∞)⁻¹) • (Measure.dirac (-1 : ℝ) + Measure.dirac (1 : ℝ))

/-- Definitional unfolding of `MeasureTheory.twoPointSymmMeasure`. -/
theorem twoPointSymmMeasure_def :
    twoPointSymmMeasure = ((2 : ℝ≥0∞)⁻¹) • (Measure.dirac (-1 : ℝ) + Measure.dirac (1 : ℝ)) := rfl

/-- `twoPointSymmMeasure` coincides with `empiricalSampleMeasure` on `![-1, 1]`. -/
theorem twoPointSymmMeasure_eq_empiricalSampleMeasure :
    twoPointSymmMeasure = empiricalSampleMeasure Nat.zero_lt_two ![-1, 1] := by
  rw [twoPointSymmMeasure_def, empiricalSampleMeasure_def, Fin.sum_univ_two]
  rfl

/-- `twoPointSymmMeasure` is a Borel probability measure on `ℝ`. -/
instance isProbabilityMeasure_twoPointSymmMeasure :
    IsProbabilityMeasure twoPointSymmMeasure := by
  rw [twoPointSymmMeasure_eq_empiricalSampleMeasure]
  infer_instance

/-- At truncation order `p = 1`, `hankelMomentMatrix twoPointSymmMeasure 1` is the `2 × 2`
identity matrix. -/
theorem hankelMomentMatrix_twoPointSymmMeasure_one :
    hankelMomentMatrix twoPointSymmMeasure 1 = 1 := by
  ext i j
  rw [hankelMomentMatrix_apply, twoPointSymmMeasure_eq_empiricalSampleMeasure,
    rawMoment_empiricalSampleMeasure, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- Positive benchmark witness: `hankelMomentMatrix twoPointSymmMeasure 1` is strictly positive
definite. -/
theorem posDef_hankelMomentMatrix_twoPointSymmMeasure_one :
    (hankelMomentMatrix twoPointSymmMeasure 1).PosDef := by
  rw [twoPointSymmMeasure_eq_empiricalSampleMeasure]
  refine posDef_hankelMomentMatrix_empiricalSampleMeasure Nat.zero_lt_two ?_
  have himg : (Finset.univ.image (![-1, 1] : Fin 2 → ℝ)) = {-1, 1} := by
    ext x
    simp [Fin.exists_fin_two, eq_comm]
  rw [himg, Finset.card_pair (by norm_num)]

private lemma choleskyUpper_twoPointSymmMeasure_one :
    posDef_hankelMomentMatrix_twoPointSymmMeasure_one.choleskyUpper = 1 := by
  symm
  rw [posDef_hankelMomentMatrix_twoPointSymmMeasure_one.eq_choleskyUpper_iff]
  refine ⟨Matrix.blockTriangular_one, fun i ↦ by simp, ?_⟩
  rw [Matrix.transpose_one, Matrix.one_mul, hankelMomentMatrix_twoPointSymmMeasure_one]

/-- On `twoPointSymmMeasure` at `p = 1`, the zeroth Mysovskikh polynomial is `1`. -/
theorem mysovskikhPoly_twoPointSymmMeasure_zero :
    mysovskikhPoly posDef_hankelMomentMatrix_twoPointSymmMeasure_one 0 = 1 :=
  mysovskikhPoly_zero_of_isProbabilityMeasure posDef_hankelMomentMatrix_twoPointSymmMeasure_one

/-- On `twoPointSymmMeasure` at `p = 1`, the first Mysovskikh polynomial is `X`. -/
@[simp]
theorem mysovskikhPoly_twoPointSymmMeasure_one :
    mysovskikhPoly posDef_hankelMomentMatrix_twoPointSymmMeasure_one 1 = X := by
  rw [mysovskikhPoly_def, choleskyUpper_twoPointSymmMeasure_one, inv_one, Fin.sum_univ_two]
  simp

/-- On `twoPointSymmMeasure` at `p = 1`, `mysovskikhAlpha = 0` at index `0`. -/
theorem mysovskikhAlpha_twoPointSymmMeasure_zero :
    mysovskikhAlpha posDef_hankelMomentMatrix_twoPointSymmMeasure_one 0 = 0 := by
  have hmom : HasFiniteMomentsUpTo twoPointSymmMeasure 2 := by
    rw [twoPointSymmMeasure_eq_empiricalSampleMeasure]
    exact hasFiniteMomentsUpTo_empiricalSampleMeasure Nat.zero_lt_two ![-1, 1] 2
  rw [mysovskikhAlpha_zero_eq_choleskyUpper posDef_hankelMomentMatrix_twoPointSymmMeasure_one
    hmom Nat.zero_lt_one, choleskyUpper_twoPointSymmMeasure_one]
  simp

/-- On `twoPointSymmMeasure` at `p = 1`, `mysovskikhBeta = 1` at index `0`. -/
theorem mysovskikhBeta_twoPointSymmMeasure_zero :
    mysovskikhBeta posDef_hankelMomentMatrix_twoPointSymmMeasure_one 0 = 1 := by
  rw [mysovskikhBeta_def, choleskyUpper_twoPointSymmMeasure_one]
  simp

/-- Negative benchmark witness: for any `a : ℝ`, the single-atom Dirac measure `Measure.dirac a`
has singular order-`1` Hankel moment matrix (`¬ (hankelMomentMatrix (Measure.dirac a) 1).PosDef`),
demonstrating sharpness of the support cardinality bound `p + 1 ≤ card(support)`. -/
theorem not_posDef_hankelMomentMatrix_dirac_one (a : ℝ) :
    ¬ (hankelMomentMatrix (Measure.dirac a) 1).PosDef := by
  have hmom : HasFiniteMomentsUpTo (Measure.dirac a) (2 * 1) :=
    fun _ _ ↦ integrable_dirac (by simp)
  rw [posDef_hankelMomentMatrix_iff hmom]
  intro hall
  have hdeg : (X - C a).natDegree ≤ 1 := by rw [natDegree_X_sub_C]
  have hpos := hall (X - C a) hdeg (X_sub_C_ne_zero a)
  let f : ℝ → ℝ := fun x ↦ (X - C a).eval x ^ 2
  have hint0 : ∫ x, f x ∂(Measure.dirac a) = 0 := by
    rw [integral_dirac' f a ((X - C a).continuous.pow 2).stronglyMeasurable]
    simp [f]
  exact hpos.ne' hint0

/-- Negative benchmark witness at `a = 0`: `¬ (hankelMomentMatrix (Measure.dirac 0) 1).PosDef`. -/
theorem not_posDef_hankelMomentMatrix_dirac_zero_one :
    ¬ (hankelMomentMatrix (Measure.dirac (0 : ℝ)) 1).PosDef :=
  not_posDef_hankelMomentMatrix_dirac_one 0

end Witnesses

end MeasureTheory
