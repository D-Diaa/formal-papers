module

public import PaperLib.Analysis.OrthogonalPolynomials.SemiClassical.ParamDeriv
public import PaperLib.Analysis.OrthogonalPolynomials.FormalMoment
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

import PaperLib.Analysis.OrthogonalPolynomials.MarkovMonotonicity
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Polynomial

/-!
# Hankel Determinants, Derivative Wronskians, Toda Lattice Equations, and Heine's Formula

This module develops the Hankel-determinant, derivative-Wronskian, exponential-tilt Toda lattice,
and Heine multiple-integral theory for monic orthogonal polynomial systems on an arbitrary subset
$s \subseteq \mathbb{R}$ under standard Lean axioms:

1. **Weighted moment functionals and Hankel determinant factorizations**: the real linear moment
   functional `Polynomial.weightedPolyFunctional`, strict positive-definiteness and Hankel-matrix
   construction of monic orthogonal polynomials
   (`Polynomial.exists_unique_monic_orthogonal_of_sq_pos`), and the Gram--Hankel bridge for
   `Polynomial.IsMonicOrthogonalOn` expressing $\Delta_n = \prod_{j < n} h_j$,
   $h_n = \Delta_{n+1}/\Delta_n$, and $\beta_n = \Delta_{n-1}\Delta_{n+1}/\Delta_n^2$.
2. **Derivative Wronskians**: the Wronskian matrix `Polynomial.derivWronskianMatrix` and
   determinant `Polynomial.derivWronskian`, together with the identification of Hankel matrices of
   iterated moment derivatives with derivative Wronskians
   (`Polynomial.hankelMatrix_eq_derivWronskianMatrix`,
   `Polynomial.det_hankelMatrix_eq_derivWronskian`).
3. **Exponentially tilted weight families and Toda equations**: the moment-tilt predicate
   `Polynomial.HasExpTiltMomentsOn` on an open interval $(a, b)$, smooth termwise differentiation
   of all moments, parameter-differentiation compatibility
   (`Polynomial.HasExpTiltMomentsOn.hasWeightParamDeriv`), the Toda lattice ODEs for
   $(h_n, \alpha_n, \beta_n)$ and $\log \Delta_n$
   (`Polynomial.HasExpTiltMomentsOn.toda_equation_expTilt`), and $C^\infty$ regularity on
   $(a, b)$.
4. **Heine's multiple integral formula**: representation of the $n \times n$ Hankel determinant as
   an $n$-fold Vandermonde-squared integral (`Polynomial.hankelMatrix_det_eq_heine_integral`).
5. **Non-vacuity witnesses**: positive and negative witnesses on $(0, 1)$, including the explicit
   $n = 2$ Hankel/Heine evaluation $\Delta_2 = 1/12$.

## Main declarations

* `Polynomial.weightedPolyFunctional`, `Polynomial.weightedPolyFunctional_sq_pos`,
  `Polynomial.exists_unique_monic_orthogonal_of_sq_pos`.
* `Polynomial.IsMonicOrthogonalOn.isOrthogonalFamily`,
  `Polynomial.IsMonicOrthogonalOn.det_hankelMatrix_eq_prod_normSq`,
  `Polynomial.IsMonicOrthogonalOn.det_hankelMatrix_pos`,
  `Polynomial.IsMonicOrthogonalOn.normSq_eq_det_hankelMatrix_div`,
  `Polynomial.IsMonicOrthogonalOn.monicRecBeta_eq_det_hankelMatrix`.
* `Polynomial.derivWronskianMatrix`, `Polynomial.derivWronskian`,
  `Polynomial.hankelMatrix_eq_derivWronskianMatrix`,
  `Polynomial.det_hankelMatrix_eq_derivWronskian`.
* `Polynomial.HasExpTiltMomentsOn`, `Polynomial.HasExpTiltMomentsOn.integrableOn_moment`,
  `Polynomial.HasExpTiltMomentsOn.pos_sq`, `Polynomial.HasExpTiltMomentsOn.hasDerivAt_moment`,
  `Polynomial.HasExpTiltMomentsOn.iteratedDeriv_moment`,
  `Polynomial.HasExpTiltMomentsOn.iteratedDeriv_moment_zero`,
  `Polynomial.HasExpTiltMomentsOn.contDiffOn_moment`,
  `Polynomial.HasExpTiltMomentsOn.hasWeightParamDeriv`,
  `Polynomial.HasExpTiltMomentsOn.isMonicOrthogonalOn_gramSchmidt`,
  `Polynomial.HasExpTiltMomentsOn.hasDerivAt_log_normSq_expTilt`,
  `Polynomial.HasExpTiltMomentsOn.hasDerivAt_normSq_expTilt`,
  `Polynomial.HasExpTiltMomentsOn.hasDerivAt_monicRecAlpha_expTilt`,
  `Polynomial.HasExpTiltMomentsOn.hasDerivAt_monicRecBeta_expTilt`,
  `Polynomial.HasExpTiltMomentsOn.hasDerivAt_log_det_hankelMatrix_expTilt`,
  `Polynomial.HasExpTiltMomentsOn.monicRecAlpha_eq_deriv_log_det_hankelMatrix_expTilt`,
  `Polynomial.HasExpTiltMomentsOn.hasDerivAt_deriv_log_det_hankelMatrix_expTilt`,
  `Polynomial.HasExpTiltMomentsOn.deriv_deriv_log_det_hankelMatrix_expTilt`,
  `Polynomial.HasExpTiltMomentsOn.toda_equation_expTilt`,
  `Polynomial.HasExpTiltMomentsOn.contDiffOn_det_hankelMatrix_expTilt`,
  `Polynomial.HasExpTiltMomentsOn.contDiffOn_normSq_expTilt`,
  `Polynomial.HasExpTiltMomentsOn.contDiffOn_monicRecAlpha_expTilt`,
  `Polynomial.HasExpTiltMomentsOn.contDiffOn_monicRecBeta_expTilt`.
* `Polynomial.hankelMatrix_det_eq_heine_integral`.
* `Polynomial.hasExpTiltMomentsOn_Ioo_zero_one_const_one`,
  `Polynomial.not_hasExpTiltMomentsOn_zero_weight`,
  `Polynomial.hankelMatrix_det_two_Ioo_zero_one_const_one`,
  `Polynomial.heine_integral_two_Ioo_zero_one_const_one`.
-/

public section

open PaperLib.Polynomial

noncomputable section

open Finset MeasureTheory
open scoped Polynomial Matrix ContDiff Topology

namespace Polynomial

/-! ### 1. Weighted Moment Functionals and Hankel Determinants -/

section WeightedFunctional

/-- The real linear moment functional on `ℝ[X]` associated with an integrable-moment weight `w`
on a set `s : Set ℝ`, given by `p ↦ ∫ x in s, p.eval x * w x`. -/
def weightedPolyFunctional (s : Set ℝ) (w : ℝ → ℝ)
    (_hInt : ∀ k : ℕ, MeasureTheory.IntegrableOn (fun x ↦ x ^ k * w x) s) :
    ℝ[X] →ₗ[ℝ] ℝ :=
  momentFunctional fun k ↦ ∫ x in s, x ^ k * w x

/-- Definitional expansion of `weightedPolyFunctional` as a `momentFunctional`. -/
theorem weightedPolyFunctional_def (s : Set ℝ) (w : ℝ → ℝ)
    (hInt : ∀ k : ℕ, MeasureTheory.IntegrableOn (fun x ↦ x ^ k * w x) s) :
    weightedPolyFunctional s w hInt = momentFunctional fun k ↦ ∫ x in s, x ^ k * w x := by
  rfl

/-- Evaluation of `weightedPolyFunctional s w hInt` at any polynomial `p : ℝ[X]` equals the
weighted integral `∫ x in s, p.eval x * w x`. -/
@[simp, grind =]
theorem weightedPolyFunctional_apply (s : Set ℝ) (w : ℝ → ℝ)
    (hInt : ∀ k : ℕ, MeasureTheory.IntegrableOn (fun x ↦ x ^ k * w x) s) (p : ℝ[X]) :
    weightedPolyFunctional s w hInt p = ∫ x in s, p.eval x * w x := by
  rw [weightedPolyFunctional_def, momentFunctional_apply]
  have hterm : (∑ k ∈ p.support, p.coeff k * ∫ x in s, x ^ k * w x) =
      ∑ k ∈ p.support, ∫ x in s, p.coeff k * (x ^ k * w x) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [MeasureTheory.integral_const_mul]
  rw [hterm, ← MeasureTheory.integral_finsetSum _ (fun k _ ↦ (hInt k).const_mul (p.coeff k))]
  congr 1
  ext x
  rw [p.eval_eq_sum, Polynomial.sum_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Evaluation of `weightedPolyFunctional s w hInt` at a monomial `X ^ k`. -/
@[grind =]
theorem weightedPolyFunctional_X_pow (s : Set ℝ) (w : ℝ → ℝ)
    (hInt : ∀ k : ℕ, MeasureTheory.IntegrableOn (fun x ↦ x ^ k * w x) s) (k : ℕ) :
    weightedPolyFunctional s w hInt (X ^ k) = ∫ x in s, x ^ k * w x := by
  rw [weightedPolyFunctional_def, momentFunctional_X_pow]

/-- Evaluation of `weightedPolyFunctional s w hInt` at a constant polynomial `C c`. -/
@[grind =]
theorem weightedPolyFunctional_C (s : Set ℝ) (w : ℝ → ℝ)
    (hInt : ∀ k : ℕ, MeasureTheory.IntegrableOn (fun x ↦ x ^ k * w x) s) (c : ℝ) :
    weightedPolyFunctional s w hInt (C c) = c * ∫ x in s, w x := by
  rw [weightedPolyFunctional_def, momentFunctional_C]
  simp

/-- Strict positive-definiteness of `weightedPolyFunctional` on polynomial squares whenever every
nonzero polynomial has strictly positive weighted `L²` integral on `s`. -/
theorem weightedPolyFunctional_sq_pos {s : Set ℝ} {w : ℝ → ℝ}
    (hInt : ∀ k : ℕ, MeasureTheory.IntegrableOn (fun x ↦ x ^ k * w x) s)
    (hPos : ∀ Q : ℝ[X], Q ≠ 0 → 0 < ∫ x in s, (Q.eval x) ^ 2 * w x)
    (Q : ℝ[X]) (hQ : Q ≠ 0) :
    0 < weightedPolyFunctional s w hInt (Q ^ 2) := by
  rw [weightedPolyFunctional_apply]
  simpa only [eval_pow] using hPos Q hQ

/-- Every leading principal Hankel matrix of a strictly positive-definite real linear functional
`I : ℝ[X] →ₗ[ℝ] ℝ` has strictly positive determinant. -/
theorem det_hankelMatrix_pos_of_sq_pos {I : ℝ[X] →ₗ[ℝ] ℝ}
    (hpos : ∀ p : ℝ[X], p ≠ 0 → 0 < I (p ^ 2)) (n : ℕ) :
    0 < (hankelMatrix I n).det :=
  hankelMatrix_det_pos hpos n

/-- Explicit Hankel-matrix construction and uniqueness of the degree-`n` monic orthogonal
polynomial for any strictly positive-definite real linear functional `I : ℝ[X] →ₗ[ℝ] ℝ`. -/
theorem exists_unique_monic_orthogonal_of_sq_pos {I : ℝ[X] →ₗ[ℝ] ℝ}
    (hpos : ∀ p : ℝ[X], p ≠ 0 → 0 < I (p ^ 2)) (n : ℕ) :
    let H := hankelMatrix I n
    let v : Fin n → ℝ := fun i ↦ -I (X ^ ((i : ℕ) + n))
    let P : ℝ[X] := X ^ n + ∑ j : Fin n, C ((H⁻¹ *ᵥ v) j) * X ^ (j : ℕ)
    P.Monic ∧ P.natDegree = n ∧ (∀ Q : ℝ[X], Q.degree < n → I (P * Q) = 0) ∧
      ∀ P' : ℝ[X], P'.Monic → P'.natDegree = n →
        (∀ Q : ℝ[X], Q.degree < n → I (P' * Q) = 0) → P' = P := by
  intro H v P
  have hunit : IsUnit H.det := isUnit_iff_ne_zero.mpr (det_hankelMatrix_pos_of_sq_pos hpos n).ne'
  have hHc : H *ᵥ (H⁻¹ *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv H hunit, Matrix.one_mulVec]
  have hsum_deg : (∑ j : Fin n, C ((H⁻¹ *ᵥ v) j) * X ^ (j : ℕ)).degree < (n : WithBot ℕ) :=
    (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun j _ ↦
      (degree_mul_le _ _).trans_lt ((add_le_add degree_C_le (degree_X_pow_le _)).trans_lt
        (by rw [zero_add]; exact WithBot.coe_lt_coe.mpr j.isLt)))
  have hPmonic : P.Monic := monic_X_pow_add hsum_deg
  have hPdeg : P.natDegree = n := natDegree_eq_of_degree_eq_some <| by
    dsimp only [P]
    rw [degree_add_eq_left_of_degree_lt (by simpa [degree_X_pow] using hsum_deg), degree_X_pow]
  have horth_pow : ∀ i : Fin n, I (X ^ (i : ℕ) * P) = 0 := fun i ↦ by
    rw [show X ^ (i : ℕ) * P =
          X ^ ((i : ℕ) + n) + ∑ j : Fin n, (H⁻¹ *ᵥ v) j • X ^ ((i : ℕ) + (j : ℕ)) by
        dsimp only [P]
        rw [mul_add, Finset.mul_sum, pow_add]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [smul_eq_C_mul, pow_add]
        ring, map_add, map_sum]
    simp_rw [map_smul, smul_eq_mul]
    have hi := congrFun hHc i
    change ∑ j : Fin n, H i j * (H⁻¹ *ᵥ v) j = v i at hi
    simp only [H, hankelMatrix_apply, v] at hi
    linarith [show ∑ j : Fin n, (H⁻¹ *ᵥ v) j * I (X ^ ((i : ℕ) + (j : ℕ))) =
        -I (X ^ ((i : ℕ) + n)) by simpa [mul_comm] using hi]
  have horth : ∀ Q : ℝ[X], Q.degree < n → I (P * Q) = 0 := fun Q hQ ↦
    apply_mul_eq_zero_of_forall_lt_X_pow (fun j hj ↦ horth_pow ⟨j, hj⟩) hQ
  refine ⟨hPmonic, hPdeg, horth, fun P' hP'm hP'd hP'o ↦ ?_⟩
  by_contra hne
  have hsub_ne : P' - P ≠ 0 := sub_ne_zero.mpr hne
  have hsub_deg : (P' - P).degree < n := by
    rw [degree_eq_natDegree hsub_ne]
    have hle : (P' - P).natDegree ≤ n := (natDegree_sub_le _ _).trans (max_le hP'd.le hPdeg.le)
    have hne_deg : (P' - P).natDegree ≠ n := fun heq ↦ leadingCoeff_ne_zero.mpr hsub_ne
      (by
        rw [leadingCoeff, heq, coeff_sub,
          show P'.coeff n = 1 by simpa [hP'd] using hP'm.coeff_natDegree,
          show P.coeff n = 1 by simpa [hPdeg] using hPmonic.coeff_natDegree, sub_self])
    exact_mod_cast lt_of_le_of_ne hle hne_deg
  exact (hpos (P' - P) hsub_ne).ne' (by
    rw [sq, sub_mul, map_sub, hP'o (P' - P) hsub_deg, horth (P' - P) hsub_deg, sub_self])

end WeightedFunctional

namespace IsMonicOrthogonalOn

section HankelBridge

variable {s : Set ℝ} {w : ℝ → ℝ} {P : ℕ → ℝ[X]} {h : ℕ → ℝ}
  (hO : IsMonicOrthogonalOn s w P h)

include hO

/-- A monic orthogonal polynomial system `(P, h)` on `s` with respect to `w` forms a formal
orthogonal polynomial family for `weightedPolyFunctional s w hO.integrableOn_pow_mul_weight`. -/
theorem isOrthogonalFamily :
    IsOrthogonalFamily (weightedPolyFunctional s w hO.integrableOn_pow_mul_weight) P := by
  refine ⟨fun i ↦ ⟨hO.natDegree i, (hO.monic i).ne_zero⟩, fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · rw [weightedPolyFunctional_apply]
    simpa only [eval_mul] using hO.integral_mul_eq_zero hij
  · rw [weightedPolyFunctional_apply]
    simpa only [eval_pow, hO.integral_sq_eq i] using hO.normSq_ne_zero i

/-- **Gram--Hankel Determinant Factorization**: the `n × n` Hankel determinant of a monic
orthogonal polynomial system equals the product `∏ i : Fin n, h i` of its squared norms. -/
theorem det_hankelMatrix_eq_prod_normSq (n : ℕ) :
    (hankelMatrix (weightedPolyFunctional s w hO.integrableOn_pow_mul_weight) n).det =
      ∏ i : Fin n, h i := by
  have hfam := hO.isOrthogonalFamily.prod_leadingCoeff_sq_mul_det_hankelMatrix n
  have hlead : (∏ i : Fin n, (P i).leadingCoeff) ^ 2 = 1 := by
    have hprod : (∏ i : Fin n, (P (i : ℕ)).leadingCoeff) = 1 :=
      Finset.prod_eq_one fun i _ ↦ (hO.monic i).leadingCoeff
    rw [hprod, one_pow]
  rw [hlead, one_mul] at hfam
  rw [hfam]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [weightedPolyFunctional_apply]
  simpa only [eval_pow] using hO.integral_sq_eq i

/-- Every leading principal Hankel determinant of a monic orthogonal polynomial system is strictly
positive. -/
theorem det_hankelMatrix_pos (n : ℕ) :
    0 < (hankelMatrix (weightedPolyFunctional s w hO.integrableOn_pow_mul_weight) n).det := by
  rw [hO.det_hankelMatrix_eq_prod_normSq n]
  exact Finset.prod_pos fun i _ ↦ hO.normSq_pos i

/-- Squared norm ratio formula `h_n = Δ_{n+1} / Δ_n` in terms of Hankel determinants. -/
theorem normSq_eq_det_hankelMatrix_div (n : ℕ) :
    h n =
      (hankelMatrix (weightedPolyFunctional s w hO.integrableOn_pow_mul_weight) (n + 1)).det /
        (hankelMatrix (weightedPolyFunctional s w hO.integrableOn_pow_mul_weight) n).det := by
  rw [hO.det_hankelMatrix_eq_prod_normSq (n + 1), Fin.prod_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]
  rw [← hO.det_hankelMatrix_eq_prod_normSq n,
    mul_div_cancel_left₀ _ (hO.det_hankelMatrix_pos n).ne']

/-- Off-diagonal recurrence ratio `β_n = Δ_{n-1} Δ_{n+1} / Δ_n^2` for `1 ≤ n`. -/
theorem monicRecBeta_eq_det_hankelMatrix {n : ℕ} (hn : 1 ≤ n) :
    monicRecBeta h n =
      (hankelMatrix (weightedPolyFunctional s w hO.integrableOn_pow_mul_weight) (n - 1)).det *
        (hankelMatrix (weightedPolyFunctional s w hO.integrableOn_pow_mul_weight) (n + 1)).det /
        (hankelMatrix
          (weightedPolyFunctional s w hO.integrableOn_pow_mul_weight) n).det ^ 2 := by
  have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
  rw [monicRecBeta_def, ite_eq_right hn0, hO.normSq_eq_det_hankelMatrix_div n,
    hO.normSq_eq_det_hankelMatrix_div (n - 1), Nat.sub_add_cancel hn]
  have hdn :
      (hankelMatrix (weightedPolyFunctional s w hO.integrableOn_pow_mul_weight) n).det ≠ 0 :=
    (hO.det_hankelMatrix_pos n).ne'
  have hdm :
      (hankelMatrix
        (weightedPolyFunctional s w hO.integrableOn_pow_mul_weight) (n - 1)).det ≠ 0 :=
    (hO.det_hankelMatrix_pos (n - 1)).ne'
  field_simp [hdn, hdm]

end HankelBridge

end IsMonicOrthogonalOn

/-! ### 2. Derivative Wronskians and Hankel--Wronskian Identification -/

section DerivWronskian

/-- The `n × n` derivative Wronskian matrix `(iteratedDeriv i (f j) t)_{0 ≤ i, j < n}` of a family
of functions `f : Fin n → ℝ → ℝ` at `t : ℝ`. -/
def derivWronskianMatrix {n : ℕ} (f : Fin n → ℝ → ℝ) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun (i j : Fin n) ↦ iteratedDeriv (i : ℕ) (f j) t

/-- Definitional expansion of `derivWronskianMatrix`. -/
theorem derivWronskianMatrix_def {n : ℕ} (f : Fin n → ℝ → ℝ) (t : ℝ) :
    derivWronskianMatrix f t = Matrix.of fun (i j : Fin n) ↦ iteratedDeriv (i : ℕ) (f j) t := by
  rfl

/-- Entrywise evaluation of `derivWronskianMatrix`. -/
@[simp, grind =]
theorem derivWronskianMatrix_apply {n : ℕ} (f : Fin n → ℝ → ℝ) (t : ℝ) (i j : Fin n) :
    derivWronskianMatrix f t i j = iteratedDeriv (i : ℕ) (f j) t := by
  rfl

/-- The derivative Wronskian determinant `(derivWronskianMatrix f t).det` of `f : Fin n → ℝ → ℝ`
at `t : ℝ`. -/
def derivWronskian {n : ℕ} (f : Fin n → ℝ → ℝ) (t : ℝ) : ℝ :=
  (derivWronskianMatrix f t).det

/-- Definitional expansion of `derivWronskian`. -/
theorem derivWronskian_def {n : ℕ} (f : Fin n → ℝ → ℝ) (t : ℝ) :
    derivWronskian f t = (derivWronskianMatrix f t).det := by
  rfl

/-- **Hankel--Wronskian Matrix Identification**: if every monomial moment `I (X ^ k)` equals
`iteratedDeriv k μ₀ t`, then `hankelMatrix I n` coincides with the derivative Wronskian matrix of
`j ↦ iteratedDeriv j μ₀` at `t`. -/
theorem hankelMatrix_eq_derivWronskianMatrix {I : ℝ[X] →ₗ[ℝ] ℝ} {μ₀ : ℝ → ℝ} {t : ℝ}
    (hμ : ∀ k : ℕ, I (X ^ k) = iteratedDeriv k μ₀ t) (n : ℕ) :
    hankelMatrix I n = derivWronskianMatrix (fun j τ ↦ iteratedDeriv (j : ℕ) μ₀ τ) t := by
  ext i j
  rw [hankelMatrix_apply, hμ, derivWronskianMatrix_apply]
  simp_rw [iteratedDeriv_eq_iterate]
  exact congrFun (Function.iterate_add_apply deriv (i : ℕ) (j : ℕ) μ₀) t

/-- **Hankel--Wronskian Determinant Identity**: under `∀ k, I (X ^ k) = iteratedDeriv k μ₀ t`, the
`n × n` Hankel determinant equals the derivative Wronskian of `j ↦ iteratedDeriv j μ₀` at `t`. -/
theorem det_hankelMatrix_eq_derivWronskian {I : ℝ[X] →ₗ[ℝ] ℝ} {μ₀ : ℝ → ℝ} {t : ℝ}
    (hμ : ∀ k : ℕ, I (X ^ k) = iteratedDeriv k μ₀ t) (n : ℕ) :
    (hankelMatrix I n).det =
      derivWronskian (fun (j : Fin n) τ ↦ iteratedDeriv (j : ℕ) μ₀ τ) t := by
  rw [derivWronskian_def, hankelMatrix_eq_derivWronskianMatrix hμ n]

end DerivWronskian

/-! ### 3. Exponentially Tilted Weight Families and Toda Lattice Equations -/

section ExpTilt

/-- A weight function `w₀ : ℝ → ℝ` on `s : Set ℝ` satisfies `HasExpTiltMomentsOn s w₀ a b` if
`a < b`, `w₀ ≥ 0` on `s`, all monomial moments `x ^ k * w₀ x * exp (t * x)` are integrable on
`s` at both endpoints `t = a` and `t = b`, and all weighted nonzero polynomial squares have
strictly positive integral at `t = a`. -/
def HasExpTiltMomentsOn (s : Set ℝ) (w₀ : ℝ → ℝ) (a b : ℝ) : Prop :=
  a < b ∧ (∀ x ∈ s, 0 ≤ w₀ x) ∧
    (∀ k : ℕ, MeasureTheory.IntegrableOn (fun x ↦ x ^ k * w₀ x * Real.exp (a * x)) s) ∧
    (∀ k : ℕ, MeasureTheory.IntegrableOn (fun x ↦ x ^ k * w₀ x * Real.exp (b * x)) s) ∧
    (∀ Q : ℝ[X], Q ≠ 0 → 0 < ∫ x in s, (Q.eval x) ^ 2 * w₀ x * Real.exp (a * x))

/-- Definitional expansion of `HasExpTiltMomentsOn`. -/
theorem hasExpTiltMomentsOn_def (s : Set ℝ) (w₀ : ℝ → ℝ) (a b : ℝ) :
    HasExpTiltMomentsOn s w₀ a b =
      (a < b ∧ (∀ x ∈ s, 0 ≤ w₀ x) ∧
        (∀ k : ℕ, MeasureTheory.IntegrableOn (fun x ↦ x ^ k * w₀ x * Real.exp (a * x)) s) ∧
        (∀ k : ℕ, MeasureTheory.IntegrableOn (fun x ↦ x ^ k * w₀ x * Real.exp (b * x)) s) ∧
        (∀ Q : ℝ[X], Q ≠ 0 → 0 < ∫ x in s, (Q.eval x) ^ 2 * w₀ x * Real.exp (a * x))) := by
  rfl

/-- Characterization of `HasExpTiltMomentsOn`. -/
@[simp, grind =]
theorem hasExpTiltMomentsOn_iff {s : Set ℝ} {w₀ : ℝ → ℝ} {a b : ℝ} :
    HasExpTiltMomentsOn s w₀ a b ↔
      a < b ∧ (∀ x ∈ s, 0 ≤ w₀ x) ∧
        (∀ k : ℕ, MeasureTheory.IntegrableOn (fun x ↦ x ^ k * w₀ x * Real.exp (a * x)) s) ∧
        (∀ k : ℕ, MeasureTheory.IntegrableOn (fun x ↦ x ^ k * w₀ x * Real.exp (b * x)) s) ∧
        (∀ Q : ℝ[X], Q ≠ 0 → 0 < ∫ x in s, (Q.eval x) ^ 2 * w₀ x * Real.exp (a * x)) := by
  rfl

namespace HasExpTiltMomentsOn

section Moments

private lemma exp_le_exp_add_exp {a b τ x : ℝ} (hτ : τ ∈ Set.Icc a b) :
    Real.exp (τ * x) ≤ Real.exp (a * x) + Real.exp (b * x) := by
  rcases le_total x 0 with hx | hx
  · have hmul : τ * x ≤ a * x := mul_le_mul_of_nonpos_right hτ.1 hx
    linarith [Real.exp_le_exp.mpr hmul, Real.exp_pos (b * x)]
  · have hmul : τ * x ≤ b * x := mul_le_mul_of_nonneg_right hτ.2 hx
    linarith [Real.exp_le_exp.mpr hmul, Real.exp_pos (a * x)]

private lemma norm_expTilt_le (w₀ : ℝ → ℝ) {a b τ x : ℝ} (hτ : τ ∈ Set.Icc a b) (k : ℕ) :
    ‖x ^ k * w₀ x * Real.exp (τ * x)‖ ≤
      ‖x ^ k * w₀ x * Real.exp (a * x)‖ + ‖x ^ k * w₀ x * Real.exp (b * x)‖ := by
  simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp_add_exp hτ)
    (mul_nonneg (abs_nonneg _) (abs_nonneg _))

variable {s : Set ℝ} {w₀ : ℝ → ℝ} {a b : ℝ} (hE : HasExpTiltMomentsOn s w₀ a b)

include hE

/-- For every `t ∈ (a, b)` and `k : ℕ`, the tilted monomial moment `x ^ k * w₀ x * exp (t * x)`
is integrable on `s`. -/
theorem integrableOn_moment {t : ℝ} (ht : t ∈ Set.Ioo a b) (k : ℕ) :
    MeasureTheory.IntegrableOn (fun x ↦ x ^ k * w₀ x * Real.exp (t * x)) s := by
  have ha := hE.2.2.1 k
  have hb := hE.2.2.2.1 k
  refine (ha.norm.add hb.norm).mono' ?_ (Filter.Eventually.of_forall fun x ↦ ?_)
  · have hfun : (fun x ↦ x ^ k * w₀ x * Real.exp (t * x)) =
        fun x ↦ (x ^ k * w₀ x * Real.exp (a * x)) * Real.exp ((t - a) * x) := by
      ext x
      rw [mul_assoc (x ^ k * w₀ x), ← Real.exp_add]
      ring_nf
    rw [hfun]
    exact ha.aestronglyMeasurable.mul (by fun_prop)
  · exact norm_expTilt_le w₀ (Set.Ioo_subset_Icc_self ht) k

private lemma ae_nonneg_weight :
    ∀ᵐ x ∂(volume.restrict s), 0 ≤ w₀ x := by
  have ha : MeasureTheory.IntegrableOn (fun x ↦ w₀ x * Real.exp (a * x)) s := by
    simpa using hE.2.2.1 0
  set f : ℝ → ℝ := fun x ↦ w₀ x * Real.exp (a * x)
  set g : ℝ → ℝ := ha.aestronglyMeasurable.mk f
  have hfg : f =ᵐ[volume.restrict s] g := ha.aestronglyMeasurable.ae_eq_mk
  have hfg_imp : ∀ᵐ x ∂volume, x ∈ s → f x = g x := ae_imp_of_ae_restrict hfg
  let N : Set ℝ := {x : ℝ | g x < 0}
  have hN_meas : MeasurableSet N :=
    measurableSet_lt ha.aestronglyMeasurable.stronglyMeasurable_mk.measurable measurable_const
  have hN_null : volume.restrict s N = 0 := by
    rw [Measure.restrict_apply hN_meas]
    refine measure_mono_null (fun x ⟨hxN, hxs⟩ ↦ ?_) (ae_iff.mp hfg_imp)
    intro himp
    have heq : f x = g x := himp hxs
    have hf0 : 0 ≤ f x := mul_nonneg (hE.2.1 x hxs) (Real.exp_pos _).le
    have hg0 : g x < 0 := hxN
    linarith
  have hg_nonneg : ∀ᵐ x ∂(volume.restrict s), 0 ≤ g x := by
    rw [ae_iff]
    convert hN_null using 2
    ext x
    simp [N]
  filter_upwards [hfg, hg_nonneg] with x hfx hgx
  have hf0 : 0 ≤ f x := hfx ▸ hgx
  exact nonneg_of_mul_nonneg_left hf0 (Real.exp_pos (a * x))

private lemma integrableOn_eval_sq_expTilt {t : ℝ} (ht : t ∈ Set.Ioo a b) (Q : ℝ[X]) :
    MeasureTheory.IntegrableOn (fun x ↦ (Q.eval x) ^ 2 * w₀ x * Real.exp (t * x)) s := by
  have hfun : (fun x ↦ (Q.eval x) ^ 2 * w₀ x * Real.exp (t * x)) =
      fun x ↦ ∑ k ∈ Finset.range ((Q ^ 2).natDegree + 1),
        (Q ^ 2).coeff k * (x ^ k * w₀ x * Real.exp (t * x)) := by
    ext x
    rw [← eval_pow, (Q ^ 2).eval_eq_sum_range, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hfun]
  exact MeasureTheory.integrable_finsetSum _ fun k _ ↦
    (hE.integrableOn_moment ht k).const_mul ((Q ^ 2).coeff k)

/-- For every `t ∈ (a, b)` and every nonzero polynomial `Q : ℝ[X]`, the tilted weighted `L²`
integral `∫ x in s, (Q.eval x) ^ 2 * w₀ x * exp (t * x)` is strictly positive. -/
theorem pos_sq {t : ℝ} (ht : t ∈ Set.Ioo a b) (Q : ℝ[X]) (hQ : Q ≠ 0) :
    0 < ∫ x in s, (Q.eval x) ^ 2 * w₀ x * Real.exp (t * x) := by
  have hw0 := hE.ae_nonneg_weight
  have hint := hE.integrableOn_eval_sq_expTilt ht Q
  have hnonneg : ∀ᵐ x ∂(volume.restrict s), 0 ≤ (Q.eval x) ^ 2 * w₀ x * Real.exp (t * x) := by
    filter_upwards [hw0] with x hx
    exact mul_nonneg (mul_nonneg (sq_nonneg _) hx) (Real.exp_pos _).le
  have hge : 0 ≤ ∫ x in s, (Q.eval x) ^ 2 * w₀ x * Real.exp (t * x) :=
    MeasureTheory.integral_nonneg_of_ae hnonneg
  rcases eq_or_lt_of_le hge with heq | hlt
  · have hzero : (fun x ↦ (Q.eval x) ^ 2 * w₀ x * Real.exp (t * x)) =ᵐ[volume.restrict s] 0 :=
      (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae hnonneg hint).mp heq.symm
    have hzero_a :
        (fun x ↦ (Q.eval x) ^ 2 * w₀ x * Real.exp (a * x)) =ᵐ[volume.restrict s] 0 := by
      filter_upwards [hzero] with x hx
      have hmul : (Q.eval x) ^ 2 * w₀ x * Real.exp (a * x) =
          ((Q.eval x) ^ 2 * w₀ x * Real.exp (t * x)) * Real.exp ((a - t) * x) := by
        rw [mul_assoc, mul_assoc, ← Real.exp_add]
        ring_nf
      rw [hmul, hx, Pi.zero_apply, zero_mul]
    have ha0 : ∫ x in s, (Q.eval x) ^ 2 * w₀ x * Real.exp (a * x) = 0 := by
      rw [MeasureTheory.integral_congr_ae hzero_a]
      simp only [Pi.zero_apply, MeasureTheory.integral_zero]
    linarith [hE.2.2.2.2 Q hQ]
  · exact hlt

/-- Termwise differentiation of every tilted monomial moment on `(a, b)`:
`d/dt ∫_s x^k w₀(x) exp(t x) dx = ∫_s x^{k+1} w₀(x) exp(t x) dx`. -/
theorem hasDerivAt_moment {t : ℝ} (ht : t ∈ Set.Ioo a b) (k : ℕ) :
    HasDerivAt (fun τ ↦ ∫ x in s, x ^ k * w₀ x * Real.exp (τ * x))
      (∫ x in s, x ^ (k + 1) * w₀ x * Real.exp (t * x)) t := by
  let F : ℝ → ℝ → ℝ := fun τ x ↦ x ^ k * w₀ x * Real.exp (τ * x)
  let F' : ℝ → ℝ → ℝ := fun τ x ↦ x ^ (k + 1) * w₀ x * Real.exp (τ * x)
  let bound : ℝ → ℝ := fun x ↦
    ‖x ^ (k + 1) * w₀ x * Real.exp (a * x)‖ + ‖x ^ (k + 1) * w₀ x * Real.exp (b * x)‖
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict s)
    (F := F) (F' := F') (bound := bound) (s := Set.Ioo a b) (x₀ := t)
    (Ioo_mem_nhds ht.1 ht.2)
    (Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun τ hτ ↦
      (hE.integrableOn_moment hτ k).aestronglyMeasurable)
    (hE.integrableOn_moment ht k)
    (hE.integrableOn_moment ht (k + 1)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x τ hτ ↦
      norm_expTilt_le w₀ (Set.Ioo_subset_Icc_self hτ) (k + 1))
    ((hE.2.2.1 (k + 1)).norm.add (hE.2.2.2.1 (k + 1)).norm)
    (Filter.Eventually.of_forall fun x τ _ ↦ by
      have hexp : HasDerivAt (fun u ↦ Real.exp (u * x)) (Real.exp (τ * x) * x) τ := by
        simpa [Function.comp_def] using (Real.hasDerivAt_exp (τ * x)).comp τ
          ((hasDerivAt_id τ).mul_const x)
      have hmul := hexp.const_mul (x ^ k * w₀ x)
      have hval : x ^ k * w₀ x * (Real.exp (τ * x) * x) = F' τ x := by
        dsimp only [F']
        rw [pow_succ]
        ring
      rwa [hval] at hmul)
  exact hres.2

/-- Iterated differentiation of any `k`-th tilted moment on `(a, b)`. -/
theorem iteratedDeriv_moment (k m : ℕ) {t : ℝ} (ht : t ∈ Set.Ioo a b) :
    iteratedDeriv m (fun τ ↦ ∫ x in s, x ^ k * w₀ x * Real.exp (τ * x)) t =
      ∫ x in s, x ^ (k + m) * w₀ x * Real.exp (t * x) := by
  induction m generalizing t with
  | zero => simp
  | succ m ih =>
    have hfun : iteratedDeriv m (fun τ ↦ ∫ x in s, x ^ k * w₀ x * Real.exp (τ * x)) =ᶠ[𝓝 t]
        fun τ ↦ ∫ x in s, x ^ (k + m) * w₀ x * Real.exp (τ * x) :=
      Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun τ hτ ↦ ih hτ
    have hd := (hE.hasDerivAt_moment ht (k + m)).congr_of_eventuallyEq hfun
    rw [congrFun (iteratedDeriv_succ (n := m)
        (f := fun τ ↦ ∫ x in s, x ^ k * w₀ x * Real.exp (τ * x))) t, hd.deriv, add_assoc]

/-- The `k`-th derivative at `t ∈ (a, b)` of the `0`-th tilted moment equals the `k`-th tilted
moment at `t`. -/
theorem iteratedDeriv_moment_zero (k : ℕ) {t : ℝ} (ht : t ∈ Set.Ioo a b) :
    iteratedDeriv k (fun τ ↦ ∫ x in s, w₀ x * Real.exp (τ * x)) t =
      ∫ x in s, x ^ k * w₀ x * Real.exp (t * x) := by
  simpa using hE.iteratedDeriv_moment 0 k ht

/-- Every tilted monomial moment `t ↦ ∫ x in s, x ^ k * w₀ x * Real.exp (t * x)` is `C^∞` on
`Set.Ioo a b`. -/
theorem contDiffOn_moment (k : ℕ) :
    ContDiffOn ℝ ∞ (fun τ ↦ ∫ x in s, x ^ k * w₀ x * Real.exp (τ * x)) (Set.Ioo a b) := by
  refine contDiffOn_of_differentiableOn_deriv (n := ⊤) fun m _ ↦ ?_
  have heq : Set.EqOn
      (iteratedDerivWithin m (fun τ ↦ ∫ x in s, x ^ k * w₀ x * Real.exp (τ * x)) (Set.Ioo a b))
      (fun τ ↦ ∫ x in s, x ^ (k + m) * w₀ x * Real.exp (τ * x)) (Set.Ioo a b) := fun τ hτ ↦ by
    rw [iteratedDerivWithin_of_isOpen isOpen_Ioo hτ, hE.iteratedDeriv_moment k m hτ]
  refine DifferentiableOn.congr (fun τ hτ ↦ ?_) heq
  exact (hE.hasDerivAt_moment hτ (k + m)).differentiableAt.differentiableWithinAt

/-- Parameter-differentiation compatibility for the exponentially tilted weight family
`w(τ, x) = w₀(x) * exp(τ x)` at every `t ∈ (a, b)`. -/
theorem hasWeightParamDeriv {t : ℝ} (ht : t ∈ Set.Ioo a b) :
    HasWeightParamDeriv s (fun τ x ↦ w₀ x * Real.exp (τ * x))
      (fun x ↦ x * w₀ x * Real.exp (t * x)) t := by
  refine
    { integrable_moments := Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun τ hτ k ↦ ?_
      pos_sq := Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun τ hτ Q hQ ↦ ?_
      integrable_deriv_moments := fun k ↦ ?_
      hasDerivAt_moment := fun k ↦ ?_ }
  · simpa only [mul_assoc] using hE.integrableOn_moment hτ k
  · simpa only [mul_assoc] using hE.pos_sq hτ Q hQ
  · have hfun : (fun x ↦ x ^ k * (x * w₀ x * Real.exp (t * x))) =
        fun x ↦ x ^ (k + 1) * w₀ x * Real.exp (t * x) := by
      ext x
      rw [pow_succ']
      ring
    rw [hfun]
    exact hE.integrableOn_moment ht (k + 1)
  · have hfun1 : (fun τ ↦ ∫ x in s, x ^ k * (w₀ x * Real.exp (τ * x))) =
        fun τ ↦ ∫ x in s, x ^ k * w₀ x * Real.exp (τ * x) := by
      ext τ
      congr 1
      ext x
      ring
    have hfun2 : (∫ x in s, x ^ k * (x * w₀ x * Real.exp (t * x))) =
        ∫ x in s, x ^ (k + 1) * w₀ x * Real.exp (t * x) := by
      congr 1
      ext x
      rw [pow_succ']
      ring
    rw [hfun1, hfun2]
    exact hE.hasDerivAt_moment ht k

/-- For every `τ ∈ (a, b)`, the Gram--Schmidt polynomials and squared norms form a monic
orthogonal polynomial system for the tilted weight `w₀(x) * exp(τ x)` on `s`. -/
theorem isMonicOrthogonalOn_gramSchmidt {τ : ℝ} (hτ : τ ∈ Set.Ioo a b) :
    IsMonicOrthogonalOn s (fun x ↦ w₀ x * Real.exp (τ * x))
      (gramSchmidtMonicPoly s (fun x ↦ w₀ x * Real.exp (τ * x)))
      (gramSchmidtNormSq s (fun x ↦ w₀ x * Real.exp (τ * x))) :=
  Polynomial.isMonicOrthogonalOn_gramSchmidt s (fun x ↦ w₀ x * Real.exp (τ * x))
    (fun k ↦ by simpa only [mul_assoc] using hE.integrableOn_moment hτ k)
    (fun Q hQ ↦ by simpa only [mul_assoc] using hE.pos_sq hτ Q hQ)

end Moments

section Toda

variable {s : Set ℝ} {w₀ : ℝ → ℝ} {a b : ℝ} (hE : HasExpTiltMomentsOn s w₀ a b)

include hE

private lemma hankelMatrix_expTilt_eq {τ : ℝ} (hτ : τ ∈ Set.Ioo a b) (n : ℕ) :
    hankelMatrix (momentFunctional fun k ↦ ∫ x in s, x ^ k * w₀ x * Real.exp (τ * x)) n =
      hankelMatrix (weightedPolyFunctional s (fun x ↦ w₀ x * Real.exp (τ * x))
        (fun k ↦ by simpa only [mul_assoc] using hE.integrableOn_moment hτ k)) n := by
  ext i j
  simp only [hankelMatrix_apply, momentFunctional_X_pow, weightedPolyFunctional_X_pow, mul_assoc]

/-- Smoothness (`C^∞`) on `(a, b)` of the `n × n` Hankel determinant of an exponentially tilted
weight family. -/
theorem contDiffOn_det_hankelMatrix_expTilt (n : ℕ) :
    ContDiffOn ℝ ∞ (fun τ ↦ (hankelMatrix (momentFunctional fun k ↦
      ∫ x in s, x ^ k * w₀ x * Real.exp (τ * x)) n).det) (Set.Ioo a b) := by
  have hdet : (fun τ ↦ (hankelMatrix (momentFunctional fun k ↦
        ∫ x in s, x ^ k * w₀ x * Real.exp (τ * x)) n).det) =
      fun τ ↦ ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∏ i : Fin n, ∫ x in s, x ^ ((σ i : ℕ) + (i : ℕ)) * w₀ x * Real.exp (τ * x) := by
    ext τ
    rw [Matrix.det_apply']
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    congr 1
    exact Finset.prod_congr rfl fun i _ ↦ by simp [hankelMatrix_apply]
  rw [hdet]
  refine ContDiffOn.sum fun σ _ ↦ ?_
  exact contDiffOn_const.mul
    (contDiffOn_prod fun i _ ↦ hE.contDiffOn_moment ((σ i : ℕ) + (i : ℕ)))

section ArbitraryFamily

variable {P : ℝ → ℕ → ℝ[X]} {h : ℝ → ℕ → ℝ}
  (hO : ∀ τ ∈ Set.Ioo a b, IsMonicOrthogonalOn s (fun x ↦ w₀ x * Real.exp (τ * x)) (P τ) (h τ))

include hO

omit hE in
private lemma integral_sq_expTilt_deriv_eq {t : ℝ} (ht : t ∈ Set.Ioo a b) (n : ℕ) :
    ∫ x in s, ((P t n).eval x) ^ 2 * (x * w₀ x * Real.exp (t * x)) =
      monicRecAlpha s (fun x ↦ w₀ x * Real.exp (t * x)) (P t) (h t) n * h t n := by
  rw [monicRecAlpha_def, div_mul_cancel₀ _ ((hO t ht).normSq_ne_zero n)]
  congr 1
  ext x
  ring

omit hE in
private lemma integral_succ_mul_expTilt_deriv_eq {t : ℝ} (ht : t ∈ Set.Ioo a b) (n : ℕ) :
    ∫ x in s, (P t (n + 1)).eval x * (P t n).eval x * (x * w₀ x * Real.exp (t * x)) =
      h t (n + 1) := by
  have heq : (fun x ↦ (P t (n + 1)).eval x * (P t n).eval x * (x * w₀ x * Real.exp (t * x))) =
      fun x ↦ x * (P t (n + 1)).eval x * (P t n).eval x * (w₀ x * Real.exp (t * x)) := by
    ext x
    ring
  rw [heq]
  exact (hO t ht).integral_x_mul_poly_succ_mul n

/-- Toda logarithmic squared-norm derivative identity `(ln h_n)'(t) = α_n(t)`. -/
theorem hasDerivAt_log_normSq_expTilt {t : ℝ} (ht : t ∈ Set.Ioo a b) (n : ℕ) :
    HasDerivAt (fun τ ↦ Real.log (h τ n))
      (monicRecAlpha s (fun x ↦ w₀ x * Real.exp (t * x)) (P t) (h t) n) t := by
  have hO_ev : ∀ᶠ τ in 𝓝 t, IsMonicOrthogonalOn s (fun x ↦ w₀ x * Real.exp (τ * x)) (P τ) (h τ) :=
    Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) hO
  have hd := (hE.hasWeightParamDeriv ht).hasDerivAt_log_normSq hO_ev n
  rwa [integral_sq_expTilt_deriv_eq hO ht n, mul_div_cancel_right₀ _ ((hO t ht).normSq_ne_zero n)]
    at hd

/-- Toda squared-norm derivative identity `h_n'(t) = α_n(t) * h_n(t)`. -/
theorem hasDerivAt_normSq_expTilt {t : ℝ} (ht : t ∈ Set.Ioo a b) (n : ℕ) :
    HasDerivAt (fun τ ↦ h τ n)
      (monicRecAlpha s (fun x ↦ w₀ x * Real.exp (t * x)) (P t) (h t) n * h t n) t := by
  have hO_ev : ∀ᶠ τ in 𝓝 t, IsMonicOrthogonalOn s (fun x ↦ w₀ x * Real.exp (τ * x)) (P τ) (h τ) :=
    Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) hO
  have hd := (hE.hasWeightParamDeriv ht).hasDerivAt_normSq hO_ev n
  rwa [integral_sq_expTilt_deriv_eq hO ht n] at hd

/-- First Toda lattice equation: `α_n'(t) = β_{n+1}(t) - β_n(t)` for all `n : ℕ`. -/
theorem hasDerivAt_monicRecAlpha_expTilt {t : ℝ} (ht : t ∈ Set.Ioo a b) (n : ℕ) :
    HasDerivAt (fun τ ↦ monicRecAlpha s (fun x ↦ w₀ x * Real.exp (τ * x)) (P τ) (h τ) n)
      (monicRecBeta (h t) (n + 1) - monicRecBeta (h t) n) t := by
  have hO_ev : ∀ᶠ τ in 𝓝 t, IsMonicOrthogonalOn s (fun x ↦ w₀ x * Real.exp (τ * x)) (P τ) (h τ) :=
    Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) hO
  cases n with
  | zero =>
    have hd := (hE.hasWeightParamDeriv ht).hasDerivAt_monicRecAlpha_zero hO_ev
    rwa [integral_succ_mul_expTilt_deriv_eq hO ht 0, ← monicRecBeta_succ (h t) 0,
      ← sub_zero (monicRecBeta (h t) 1), ← monicRecBeta_zero (h t)] at hd
  | succ m =>
    have hd := (hE.hasWeightParamDeriv ht).hasDerivAt_monicRecAlpha_of_one_le hO_ev
      (Nat.succ_pos m)
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at hd
    rw [integral_succ_mul_expTilt_deriv_eq hO ht (m + 1),
      integral_succ_mul_expTilt_deriv_eq hO ht m, ← monicRecBeta_succ (h t) (m + 1),
      ← monicRecBeta_succ (h t) m] at hd
    exact hd

/-- Second Toda lattice equation: `β_n'(t) = β_n(t) * (α_n(t) - α_{n-1}(t))` for `1 ≤ n`. -/
theorem hasDerivAt_monicRecBeta_expTilt {t : ℝ} (ht : t ∈ Set.Ioo a b) {n : ℕ} (hn : 1 ≤ n) :
    HasDerivAt (fun τ ↦ monicRecBeta (h τ) n)
      (monicRecBeta (h t) n *
        (monicRecAlpha s (fun x ↦ w₀ x * Real.exp (t * x)) (P t) (h t) n -
          monicRecAlpha s (fun x ↦ w₀ x * Real.exp (t * x)) (P t) (h t) (n - 1))) t := by
  have hO_ev : ∀ᶠ τ in 𝓝 t, IsMonicOrthogonalOn s (fun x ↦ w₀ x * Real.exp (τ * x)) (P τ) (h τ) :=
    Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) hO
  have hd := (hE.hasWeightParamDeriv ht).hasDerivAt_monicRecBeta hO_ev hn
  rwa [integral_sq_expTilt_deriv_eq hO ht n, integral_sq_expTilt_deriv_eq hO ht (n - 1),
    mul_div_cancel_right₀ _ ((hO t ht).normSq_ne_zero n),
    mul_div_cancel_right₀ _ ((hO t ht).normSq_ne_zero (n - 1))] at hd

/-- Logarithmic derivative of the `n × n` tilted Hankel determinant:
`(ln Δ_n)'(t) = ∑ j ∈ Finset.range n, α_j(t)`. -/
theorem hasDerivAt_log_det_hankelMatrix_expTilt {t : ℝ} (ht : t ∈ Set.Ioo a b) (n : ℕ) :
    HasDerivAt (fun τ ↦ Real.log (hankelMatrix (momentFunctional fun k ↦
      ∫ x in s, x ^ k * w₀ x * Real.exp (τ * x)) n).det)
      (∑ j ∈ Finset.range n,
        monicRecAlpha s (fun x ↦ w₀ x * Real.exp (t * x)) (P t) (h t) j) t := by
  have hsum : HasDerivAt (fun τ ↦ ∑ j : Fin n, Real.log (h τ j))
      (∑ j : Fin n, monicRecAlpha s (fun x ↦ w₀ x * Real.exp (t * x)) (P t) (h t) j) t :=
    HasDerivAt.fun_sum fun j _ ↦ hE.hasDerivAt_log_normSq_expTilt hO ht j
  rw [Fin.sum_univ_eq_sum_range] at hsum
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with τ hτ
  rw [hE.hankelMatrix_expTilt_eq hτ n, (hO τ hτ).det_hankelMatrix_eq_prod_normSq n,
    Real.log_prod (s := Finset.univ) (f := fun j : Fin n ↦ h τ (j : ℕ))
      fun j _ ↦ (hO τ hτ).normSq_ne_zero j]

/-- Logarithmic-ratio formula `α_n(t) = d/dt log(Δ_{n+1}(t) / Δ_n(t))`. -/
theorem monicRecAlpha_eq_deriv_log_det_hankelMatrix_expTilt {t : ℝ} (ht : t ∈ Set.Ioo a b)
    (n : ℕ) :
    monicRecAlpha s (fun x ↦ w₀ x * Real.exp (t * x)) (P t) (h t) n =
      deriv (fun τ ↦ Real.log (
        (hankelMatrix (momentFunctional fun k ↦
          ∫ x in s, x ^ k * w₀ x * Real.exp (τ * x)) (n + 1)).det /
        (hankelMatrix (momentFunctional fun k ↦
          ∫ x in s, x ^ k * w₀ x * Real.exp (τ * x)) n).det)) t := by
  have heq : (fun τ ↦ Real.log (
        (hankelMatrix (momentFunctional fun k ↦
          ∫ x in s, x ^ k * w₀ x * Real.exp (τ * x)) (n + 1)).det /
        (hankelMatrix (momentFunctional fun k ↦
          ∫ x in s, x ^ k * w₀ x * Real.exp (τ * x)) n).det)) =ᶠ[𝓝 t]
      fun τ ↦ Real.log (h τ n) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with τ hτ
    rw [hE.hankelMatrix_expTilt_eq hτ (n + 1), hE.hankelMatrix_expTilt_eq hτ n,
      ← (hO τ hτ).normSq_eq_det_hankelMatrix_div n]
  exact ((hE.hasDerivAt_log_normSq_expTilt hO ht n).congr_of_eventuallyEq heq).deriv.symm

/-- Second-derivative Hankel--Toda identity `(ln Δ_n)''(t) = β_n(t)` for `1 ≤ n`. -/
theorem hasDerivAt_deriv_log_det_hankelMatrix_expTilt {t : ℝ} (ht : t ∈ Set.Ioo a b)
    {n : ℕ} (hn : 1 ≤ n) :
    HasDerivAt (deriv (fun τ ↦ Real.log (hankelMatrix (momentFunctional fun k ↦
      ∫ x in s, x ^ k * w₀ x * Real.exp (τ * x)) n).det))
      (monicRecBeta (h t) n) t := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  have heq : deriv (fun τ ↦ Real.log (hankelMatrix (momentFunctional fun k ↦
        ∫ x in s, x ^ k * w₀ x * Real.exp (τ * x)) (m + 1)).det) =ᶠ[𝓝 t]
      fun τ ↦ ∑ j ∈ Finset.range (m + 1),
        monicRecAlpha s (fun x ↦ w₀ x * Real.exp (τ * x)) (P τ) (h τ) j := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with τ hτ
    exact (hE.hasDerivAt_log_det_hankelMatrix_expTilt hO hτ (m + 1)).deriv
  have hsum : HasDerivAt
      (fun τ ↦ ∑ j ∈ Finset.range (m + 1),
        monicRecAlpha s (fun x ↦ w₀ x * Real.exp (τ * x)) (P τ) (h τ) j)
      (∑ j ∈ Finset.range (m + 1), (monicRecBeta (h t) (j + 1) - monicRecBeta (h t) j)) t :=
    HasDerivAt.fun_sum fun j _ ↦ hE.hasDerivAt_monicRecAlpha_expTilt hO ht j
  rw [Finset.sum_range_sub (fun j ↦ monicRecBeta (h t) j) (m + 1), monicRecBeta_zero, sub_zero]
    at hsum
  exact hsum.congr_of_eventuallyEq heq

/-- Pointwise Toda recurrence identity `(ln Δ_n)''(t) = β_n(t)` for `1 ≤ n`. -/
theorem deriv_deriv_log_det_hankelMatrix_expTilt {t : ℝ} (ht : t ∈ Set.Ioo a b)
    {n : ℕ} (hn : 1 ≤ n) :
    deriv (deriv (fun τ ↦ Real.log (hankelMatrix (momentFunctional fun k ↦
      ∫ x in s, x ^ k * w₀ x * Real.exp (τ * x)) n).det)) t =
      monicRecBeta (h t) n :=
  (hE.hasDerivAt_deriv_log_det_hankelMatrix_expTilt hO ht hn).deriv

/-- Smoothness (`C^∞`) on `(a, b)` of the squared norms `τ ↦ h τ n`. -/
theorem contDiffOn_normSq_expTilt (n : ℕ) :
    ContDiffOn ℝ ∞ (fun τ ↦ h τ n) (Set.Ioo a b) := by
  have heq : Set.EqOn (fun τ ↦ h τ n) (fun τ ↦
      (hankelMatrix (momentFunctional fun k ↦
        ∫ x in s, x ^ k * w₀ x * Real.exp (τ * x)) (n + 1)).det /
      (hankelMatrix (momentFunctional fun k ↦
        ∫ x in s, x ^ k * w₀ x * Real.exp (τ * x)) n).det) (Set.Ioo a b) := fun τ hτ ↦ by
    dsimp only
    rw [hE.hankelMatrix_expTilt_eq hτ (n + 1), hE.hankelMatrix_expTilt_eq hτ n,
      (hO τ hτ).normSq_eq_det_hankelMatrix_div n]
  refine ContDiffOn.congr ?_ heq
  refine (hE.contDiffOn_det_hankelMatrix_expTilt (n + 1)).div
    (hE.contDiffOn_det_hankelMatrix_expTilt n) fun τ hτ ↦ ?_
  rw [hE.hankelMatrix_expTilt_eq hτ n]
  exact ((hO τ hτ).det_hankelMatrix_pos n).ne'

/-- Smoothness (`C^∞`) on `(a, b)` of the off-diagonal recurrence coefficients
`τ ↦ monicRecBeta (h τ) n`. -/
theorem contDiffOn_monicRecBeta_expTilt (n : ℕ) :
    ContDiffOn ℝ ∞ (fun τ ↦ monicRecBeta (h τ) n) (Set.Ioo a b) := by
  cases n with
  | zero =>
    simp_rw [monicRecBeta_zero]
    exact contDiffOn_const
  | succ m =>
    simp_rw [monicRecBeta_succ]
    exact (hE.contDiffOn_normSq_expTilt hO (m + 1)).div
      (hE.contDiffOn_normSq_expTilt hO m) fun τ hτ ↦ (hO τ hτ).normSq_ne_zero m

/-- Smoothness (`C^∞`) on `(a, b)` of the diagonal recurrence coefficients
`τ ↦ monicRecAlpha s (w₀ · * exp (τ ·)) (P τ) (h τ) n`. -/
theorem contDiffOn_monicRecAlpha_expTilt (n : ℕ) :
    ContDiffOn ℝ ∞ (fun τ ↦ monicRecAlpha s (fun x ↦ w₀ x * Real.exp (τ * x)) (P τ) (h τ) n)
      (Set.Ioo a b) := by
  have hderiv_h : ContDiffOn ℝ ∞ (deriv (fun τ ↦ h τ n)) (Set.Ioo a b) :=
    (hE.contDiffOn_normSq_expTilt hO n).deriv_of_isOpen isOpen_Ioo (by simp)
  have heq : Set.EqOn
      (fun τ ↦ monicRecAlpha s (fun x ↦ w₀ x * Real.exp (τ * x)) (P τ) (h τ) n)
      (fun τ ↦ deriv (fun u ↦ h u n) τ / h τ n) (Set.Ioo a b) := fun τ hτ ↦ by
    dsimp only
    rw [(hE.hasDerivAt_normSq_expTilt hO hτ n).deriv,
      mul_div_cancel_right₀ _ ((hO τ hτ).normSq_ne_zero n)]
  exact (hderiv_h.div (hE.contDiffOn_normSq_expTilt hO n)
    fun τ hτ ↦ (hO τ hτ).normSq_ne_zero n).congr heq

end ArbitraryFamily

/-- **Toda Determinant Equation**: for every `1 ≤ n` and `t ∈ (a, b)`, the `n × n` tilted Hankel
determinant satisfies `(ln Δ_n)''(t) = Δ_{n-1}(t) Δ_{n+1}(t) / Δ_n(t)^2`. -/
theorem toda_equation_expTilt {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : t ∈ Set.Ioo a b) :
    deriv (deriv (fun τ ↦ Real.log (hankelMatrix (momentFunctional fun k ↦
      ∫ x in s, x ^ k * w₀ x * Real.exp (τ * x)) n).det)) t =
      (hankelMatrix (momentFunctional fun k ↦
        ∫ x in s, x ^ k * w₀ x * Real.exp (t * x)) (n - 1)).det *
      (hankelMatrix (momentFunctional fun k ↦
        ∫ x in s, x ^ k * w₀ x * Real.exp (t * x)) (n + 1)).det /
      ((hankelMatrix (momentFunctional fun k ↦
        ∫ x in s, x ^ k * w₀ x * Real.exp (t * x)) n).det) ^ 2 := by
  have hO := fun τ (hτ : τ ∈ Set.Ioo a b) ↦ hE.isMonicOrthogonalOn_gramSchmidt hτ
  rw [hE.deriv_deriv_log_det_hankelMatrix_expTilt hO ht hn,
    (hO t ht).monicRecBeta_eq_det_hankelMatrix hn,
    hE.hankelMatrix_expTilt_eq ht (n - 1), hE.hankelMatrix_expTilt_eq ht (n + 1),
    hE.hankelMatrix_expTilt_eq ht n]

section GramSchmidtConvenience

/-- Toda logarithmic squared-norm derivative identity for `gramSchmidtNormSq`. -/
theorem hasDerivAt_log_gramSchmidtNormSq_expTilt {t : ℝ} (ht : t ∈ Set.Ioo a b) (n : ℕ) :
    HasDerivAt (fun τ ↦ Real.log (gramSchmidtNormSq s (fun x ↦ w₀ x * Real.exp (τ * x)) n))
      (monicRecAlpha s (fun x ↦ w₀ x * Real.exp (t * x))
        (gramSchmidtMonicPoly s (fun x ↦ w₀ x * Real.exp (t * x)))
        (gramSchmidtNormSq s (fun x ↦ w₀ x * Real.exp (t * x))) n) t :=
  hE.hasDerivAt_log_normSq_expTilt (fun _ hτ ↦ hE.isMonicOrthogonalOn_gramSchmidt hτ) ht n

/-- Toda squared-norm derivative identity for `gramSchmidtNormSq`. -/
theorem hasDerivAt_gramSchmidtNormSq_expTilt {t : ℝ} (ht : t ∈ Set.Ioo a b) (n : ℕ) :
    HasDerivAt (fun τ ↦ gramSchmidtNormSq s (fun x ↦ w₀ x * Real.exp (τ * x)) n)
      (monicRecAlpha s (fun x ↦ w₀ x * Real.exp (t * x))
        (gramSchmidtMonicPoly s (fun x ↦ w₀ x * Real.exp (t * x)))
        (gramSchmidtNormSq s (fun x ↦ w₀ x * Real.exp (t * x))) n *
        gramSchmidtNormSq s (fun x ↦ w₀ x * Real.exp (t * x)) n) t :=
  hE.hasDerivAt_normSq_expTilt (fun _ hτ ↦ hE.isMonicOrthogonalOn_gramSchmidt hτ) ht n

/-- First Toda lattice equation for the Gram--Schmidt diagonal recurrence coefficient `α_n`. -/
theorem hasDerivAt_gramSchmidt_monicRecAlpha_expTilt {t : ℝ} (ht : t ∈ Set.Ioo a b) (n : ℕ) :
    HasDerivAt
      (fun τ ↦ monicRecAlpha s (fun x ↦ w₀ x * Real.exp (τ * x))
        (gramSchmidtMonicPoly s (fun x ↦ w₀ x * Real.exp (τ * x)))
        (gramSchmidtNormSq s (fun x ↦ w₀ x * Real.exp (τ * x))) n)
      (monicRecBeta (gramSchmidtNormSq s (fun x ↦ w₀ x * Real.exp (t * x))) (n + 1) -
        monicRecBeta (gramSchmidtNormSq s (fun x ↦ w₀ x * Real.exp (t * x))) n) t :=
  hE.hasDerivAt_monicRecAlpha_expTilt (fun _ hτ ↦ hE.isMonicOrthogonalOn_gramSchmidt hτ) ht n

/-- Second Toda lattice equation for the Gram--Schmidt off-diagonal recurrence coefficient
`β_n`. -/
theorem hasDerivAt_gramSchmidt_monicRecBeta_expTilt {t : ℝ} (ht : t ∈ Set.Ioo a b)
    {n : ℕ} (hn : 1 ≤ n) :
    HasDerivAt
      (fun τ ↦ monicRecBeta (gramSchmidtNormSq s (fun x ↦ w₀ x * Real.exp (τ * x))) n)
      (monicRecBeta (gramSchmidtNormSq s (fun x ↦ w₀ x * Real.exp (t * x))) n *
        (monicRecAlpha s (fun x ↦ w₀ x * Real.exp (t * x))
          (gramSchmidtMonicPoly s (fun x ↦ w₀ x * Real.exp (t * x)))
          (gramSchmidtNormSq s (fun x ↦ w₀ x * Real.exp (t * x))) n -
        monicRecAlpha s (fun x ↦ w₀ x * Real.exp (t * x))
          (gramSchmidtMonicPoly s (fun x ↦ w₀ x * Real.exp (t * x)))
          (gramSchmidtNormSq s (fun x ↦ w₀ x * Real.exp (t * x))) (n - 1))) t :=
  hE.hasDerivAt_monicRecBeta_expTilt (fun _ hτ ↦ hE.isMonicOrthogonalOn_gramSchmidt hτ) ht hn

/-- Smoothness (`C^∞`) on `(a, b)` of `τ ↦ gramSchmidtNormSq s (w₀ · * exp (τ ·)) n`. -/
theorem contDiffOn_gramSchmidtNormSq_expTilt (n : ℕ) :
    ContDiffOn ℝ ∞ (fun τ ↦ gramSchmidtNormSq s (fun x ↦ w₀ x * Real.exp (τ * x)) n)
      (Set.Ioo a b) :=
  hE.contDiffOn_normSq_expTilt (fun _ hτ ↦ hE.isMonicOrthogonalOn_gramSchmidt hτ) n

/-- Smoothness (`C^∞`) on `(a, b)` of the Gram--Schmidt diagonal recurrence coefficient `α_n`. -/
theorem contDiffOn_gramSchmidt_monicRecAlpha_expTilt (n : ℕ) :
    ContDiffOn ℝ ∞
      (fun τ ↦ monicRecAlpha s (fun x ↦ w₀ x * Real.exp (τ * x))
        (gramSchmidtMonicPoly s (fun x ↦ w₀ x * Real.exp (τ * x)))
        (gramSchmidtNormSq s (fun x ↦ w₀ x * Real.exp (τ * x))) n)
      (Set.Ioo a b) :=
  hE.contDiffOn_monicRecAlpha_expTilt (fun _ hτ ↦ hE.isMonicOrthogonalOn_gramSchmidt hτ) n

/-- Smoothness (`C^∞`) on `(a, b)` of the Gram--Schmidt off-diagonal recurrence coefficient
`β_n`. -/
theorem contDiffOn_gramSchmidt_monicRecBeta_expTilt (n : ℕ) :
    ContDiffOn ℝ ∞
      (fun τ ↦ monicRecBeta (gramSchmidtNormSq s (fun x ↦ w₀ x * Real.exp (τ * x))) n)
      (Set.Ioo a b) :=
  hE.contDiffOn_monicRecBeta_expTilt (fun _ hτ ↦ hE.isMonicOrthogonalOn_gramSchmidt hτ) n

end GramSchmidtConvenience

end Toda

end HasExpTiltMomentsOn

end ExpTilt

/-! ### 4. Heine's Multiple Integral Formula -/

section HeineIntegral

/-- **Heine's Multiple Integral Formula**: for any set `s : Set ℝ`, weight `w : ℝ → ℝ` with all
monomial moments integrable on `s`, and `n : ℕ`, the `n × n` Hankel determinant equals the
`n`-fold Vandermonde-squared integral
`(n!)⁻¹ * ∫ x in s^n, (∏_{i < j} (x j - x i)^2) * ∏ i, w (x i)`. -/
theorem hankelMatrix_det_eq_heine_integral (s : Set ℝ) (w : ℝ → ℝ)
    (hInt : ∀ k : ℕ, MeasureTheory.IntegrableOn (fun x ↦ x ^ k * w x) s) (n : ℕ) :
    (hankelMatrix (weightedPolyFunctional s w hInt) n).det =
      (Nat.factorial n : ℝ)⁻¹ * ∫ x : Fin n → ℝ in Set.univ.pi (fun _ ↦ s),
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x j - x i) ^ 2) * ∏ i : Fin n, w (x i) := by
  classical
  let ν : Measure ℝ := volume.restrict s
  let νPi : Measure (Fin n → ℝ) := Measure.pi (fun _ ↦ ν)
  have hνPi : (volume : Measure (Fin n → ℝ)).restrict (Set.univ.pi (fun _ ↦ s)) = νPi := by
    rw [volume_pi, Measure.restrict_pi_pi]
  rw [hνPi]
  let F : (Fin n → ℝ) → ℝ := fun x ↦
    (Matrix.vandermonde x).det * (∏ i : Fin n, x i ^ (i : ℕ)) * ∏ i : Fin n, w (x i)
  have hterm_int : ∀ σ : Equiv.Perm (Fin n),
      Integrable (fun x : Fin n → ℝ ↦
        ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∏ i : Fin n, (x i ^ ((σ i : ℕ) + (i : ℕ)) * w (x i))) νPi := fun σ ↦
    (Integrable.fin_nat_prod (μ := fun _ ↦ ν)
      (f := fun i y ↦ y ^ ((σ i : ℕ) + (i : ℕ)) * w y)
      fun i ↦ hInt ((σ i : ℕ) + (i : ℕ))).const_mul _
  have hF_eq : F = fun x : Fin n → ℝ ↦
      ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∏ i : Fin n, (x i ^ ((σ i : ℕ) + (i : ℕ)) * w (x i)) := by
    ext x
    dsimp only [F]
    rw [← Matrix.det_transpose (Matrix.vandermonde x), Matrix.det_apply', Finset.sum_mul,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [Matrix.transpose_apply, Matrix.vandermonde_apply, mul_assoc]
    congr 1
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [pow_add]
    ring
  have hF_int : Integrable F νPi := by
    rw [hF_eq]
    exact MeasureTheory.integrable_finsetSum _ fun σ _ ↦ hterm_int σ
  have hdet_eq : (hankelMatrix (weightedPolyFunctional s w hInt) n).det = ∫ x, F x ∂νPi := by
    rw [hF_eq, MeasureTheory.integral_finsetSum _ fun σ _ ↦ hterm_int σ, Matrix.det_apply']
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [MeasureTheory.integral_const_mul,
      MeasureTheory.integral_fin_nat_prod_eq_prod (μ := fun _ ↦ ν)
        (f := fun i y ↦ y ^ ((σ i : ℕ) + (i : ℕ)) * w y)]
    congr 1
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [hankelMatrix_apply, weightedPolyFunctional_X_pow]
  have hperm_int : ∀ τ : Equiv.Perm (Fin n),
      Integrable (fun x : Fin n → ℝ ↦
        (Matrix.vandermonde x).det *
          (((Equiv.Perm.sign τ : ℤ) : ℝ) * ∏ i : Fin n, x (τ i) ^ (i : ℕ)) *
          ∏ i : Fin n, w (x i)) νPi := fun τ ↦ by
    let e := (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) τ).symm
    have he_mp : MeasurePreserving e νPi νPi :=
      (measurePreserving_piCongrLeft (fun _ : Fin n ↦ ν) τ).symm
    have hcomp := he_mp.integrable_comp_of_integrable hF_int
    refine hcomp.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    have hex : e x = fun i ↦ x (τ i) := by
      ext i
      exact Equiv.piCongrLeft_symm_apply _ τ x i
    change F (e x) = _
    rw [hex]
    dsimp only [F]
    have hvand : (Matrix.vandermonde (fun i ↦ x (τ i))).det =
        ((Equiv.Perm.sign τ : ℤ) : ℝ) * (Matrix.vandermonde x).det := by
      change ((Matrix.vandermonde x).submatrix τ id).det = _
      simpa [Units.smul_def] using Matrix.det_permute τ (Matrix.vandermonde x)
    have hprod_w : ∏ i : Fin n, w (x (τ i)) = ∏ i : Fin n, w (x i) :=
      Equiv.prod_comp τ (fun i ↦ w (x i))
    rw [hvand, hprod_w]
    ring
  have hperm_eq : ∀ τ : Equiv.Perm (Fin n),
      ∫ x, F x ∂νPi =
        ∫ x : Fin n → ℝ,
          (Matrix.vandermonde x).det *
            (((Equiv.Perm.sign τ : ℤ) : ℝ) * ∏ i : Fin n, x (τ i) ^ (i : ℕ)) *
            ∏ i : Fin n, w (x i) ∂νPi := fun τ ↦ by
    let e := (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) τ).symm
    have he_mp : MeasurePreserving e νPi νPi :=
      (measurePreserving_piCongrLeft (fun _ : Fin n ↦ ν) τ).symm
    rw [← he_mp.integral_comp']
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    have hex : e x = fun i ↦ x (τ i) := by
      ext i
      exact Equiv.piCongrLeft_symm_apply _ τ x i
    dsimp only
    rw [hex]
    dsimp only [F]
    have hvand : (Matrix.vandermonde (fun i ↦ x (τ i))).det =
        ((Equiv.Perm.sign τ : ℤ) : ℝ) * (Matrix.vandermonde x).det := by
      change ((Matrix.vandermonde x).submatrix τ id).det = _
      simpa [Units.smul_def] using Matrix.det_permute τ (Matrix.vandermonde x)
    have hprod_w : ∏ i : Fin n, w (x (τ i)) = ∏ i : Fin n, w (x i) :=
      Equiv.prod_comp τ (fun i ↦ w (x i))
    rw [hvand, hprod_w]
    ring
  have hsum_eq :
      (Nat.factorial n : ℝ) * (hankelMatrix (weightedPolyFunctional s w hInt) n).det =
        ∫ x : Fin n → ℝ,
          (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x j - x i) ^ 2) *
            ∏ i : Fin n, w (x i) ∂νPi := by
    calc
      (Nat.factorial n : ℝ) * (hankelMatrix (weightedPolyFunctional s w hInt) n).det
          = ∑ _τ : Equiv.Perm (Fin n), ∫ x, F x ∂νPi := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
              nsmul_eq_mul, hdet_eq]
      _ = ∑ τ : Equiv.Perm (Fin n),
            ∫ x : Fin n → ℝ,
              (Matrix.vandermonde x).det *
                (((Equiv.Perm.sign τ : ℤ) : ℝ) * ∏ i : Fin n, x (τ i) ^ (i : ℕ)) *
                ∏ i : Fin n, w (x i) ∂νPi := Finset.sum_congr rfl fun τ _ ↦ hperm_eq τ
      _ = ∫ x : Fin n → ℝ,
            ∑ τ : Equiv.Perm (Fin n),
              (Matrix.vandermonde x).det *
                (((Equiv.Perm.sign τ : ℤ) : ℝ) * ∏ i : Fin n, x (τ i) ^ (i : ℕ)) *
                ∏ i : Fin n, w (x i) ∂νPi :=
            (MeasureTheory.integral_finsetSum _ fun τ _ ↦ hperm_int τ).symm
      _ = ∫ x : Fin n → ℝ,
            (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x j - x i) ^ 2) *
              ∏ i : Fin n, w (x i) ∂νPi := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
            have hsum_x :
                (∑ τ : Equiv.Perm (Fin n),
                  (Matrix.vandermonde x).det *
                    (((Equiv.Perm.sign τ : ℤ) : ℝ) * ∏ i : Fin n, x (τ i) ^ (i : ℕ)) *
                    ∏ i : Fin n, w (x i)) =
                  ((Matrix.vandermonde x).det) ^ 2 * ∏ i : Fin n, w (x i) := by
              rw [← Finset.sum_mul, ← Finset.mul_sum, sq]
              congr 2
              exact (Matrix.det_apply' (Matrix.vandermonde x)).symm
            dsimp only
            rw [hsum_x, Matrix.det_vandermonde]
            simp only [Finset.prod_pow]
  have hfact_ne : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [eq_inv_mul_iff_mul_eq₀ hfact_ne, hsum_eq]

end HeineIntegral

/-! ### 5. Non-Vacuity Witnesses -/

section Witnesses

/-- Positive non-vacuity witness for `HasExpTiltMomentsOn`: the uniform weight `w₀ ≡ 1` on
`Set.Ioo (0 : ℝ) 1` satisfies `HasExpTiltMomentsOn (Set.Ioo 0 1) (fun _ ↦ 1) (-1) 1`. -/
theorem hasExpTiltMomentsOn_Ioo_zero_one_const_one :
    HasExpTiltMomentsOn (Set.Ioo (0 : ℝ) 1) (fun _ ↦ 1) (-1) 1 := by
  have hint : ∀ (c : ℝ) (k : ℕ),
      MeasureTheory.IntegrableOn (fun x : ℝ ↦ x ^ k * (1 : ℝ) * Real.exp (c * x))
        (Set.Ioo (0 : ℝ) 1) := fun c k ↦ by
    have hcont : Continuous (fun x : ℝ ↦ x ^ k * (1 : ℝ) * Real.exp (c * x)) :=
      ((continuous_pow k).mul continuous_const).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    exact hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  refine ⟨by norm_num, fun _ _ ↦ zero_le_one, hint (-1), hint 1, fun Q hQ ↦ ?_⟩
  have hinf : (Set.Ioo (0 : ℝ) 1).Infinite := Set.Ioo_infinite zero_lt_one
  have hdiff : ((Set.Ioo (0 : ℝ) 1) \ (Q.roots.toFinset : Set ℝ)).Nonempty :=
    (hinf.sdiff Q.roots.toFinset.finite_toSet).nonempty
  obtain ⟨x₀, hx₀_mem, hx₀_not_root⟩ := hdiff
  have hx₀_ne : Q.eval x₀ ≠ 0 := fun heval ↦ hx₀_not_root (by
    simp [Multiset.mem_toFinset, mem_roots hQ, heval])
  have hpos_x₀ : 0 < (Q.eval x₀) ^ 2 * (1 : ℝ) * Real.exp ((-1 : ℝ) * x₀) := by
    rw [mul_one]
    exact mul_pos (sq_pos_of_ne_zero hx₀_ne) (Real.exp_pos _)
  have hcont : Continuous (fun x : ℝ ↦ (Q.eval x) ^ 2 * (1 : ℝ) * Real.exp ((-1 : ℝ) * x)) :=
    ((Q.continuous.pow 2).mul continuous_const).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hint_pos :
      0 < ∫ x in (0 : ℝ)..1, (Q.eval x) ^ 2 * (1 : ℝ) * Real.exp ((-1 : ℝ) * x) :=
    intervalIntegral.integral_pos zero_lt_one hcont.continuousOn
      (fun x _ ↦ by positivity) ⟨x₀, Set.Ioo_subset_Icc_self hx₀_mem, hpos_x₀⟩
  rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    at hint_pos
  exact hint_pos

/-- Negative non-vacuity witness for `HasExpTiltMomentsOn`: the identically zero weight on
`Set.Ioo (0 : ℝ) 1` does not satisfy `HasExpTiltMomentsOn (Set.Ioo 0 1) (fun _ ↦ 0) (-1) 1`. -/
theorem not_hasExpTiltMomentsOn_zero_weight :
    ¬ HasExpTiltMomentsOn (Set.Ioo (0 : ℝ) 1) (fun _ ↦ 0) (-1) 1 := by
  intro hE
  have hpos := hE.2.2.2.2 (1 : ℝ[X]) one_ne_zero
  simp at hpos

private lemma integrableOn_pow_Ioo_zero_one (k : ℕ) :
    MeasureTheory.IntegrableOn (fun x : ℝ ↦ x ^ k * (1 : ℝ)) (Set.Ioo (0 : ℝ) 1) := by
  have hcont : Continuous (fun x : ℝ ↦ x ^ k * (1 : ℝ)) := (continuous_pow k).mul continuous_const
  exact hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self

private lemma integral_pow_Ioo_zero_one (k : ℕ) :
    ∫ x in Set.Ioo (0 : ℝ) 1, x ^ k * (1 : ℝ) = ((k : ℝ) + 1)⁻¹ := by
  simp_rw [mul_one, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, integral_pow, zero_pow (Nat.succ_ne_zero k),
    one_pow, sub_zero, one_div]

/-- Concrete `n = 2` Hankel determinant witness for the uniform weight on `(0, 1)`:
`det H_2 = 1 * (1/3) - (1/2)^2 = 1/12`. -/
theorem hankelMatrix_det_two_Ioo_zero_one_const_one
    (hInt : ∀ k : ℕ, MeasureTheory.IntegrableOn (fun x : ℝ ↦ x ^ k * (1 : ℝ))
      (Set.Ioo (0 : ℝ) 1)) :
    (hankelMatrix (weightedPolyFunctional (Set.Ioo (0 : ℝ) 1) (fun _ ↦ 1) hInt) 2).det =
      1 / 12 := by
  rw [Matrix.det_fin_two]
  simp only [hankelMatrix_apply, weightedPolyFunctional_X_pow, Fin.val_zero, Fin.val_one,
    add_zero]
  rw [integral_pow_Ioo_zero_one 0, integral_pow_Ioo_zero_one 1, integral_pow_Ioo_zero_one 2]
  norm_num

/-- Concrete `n = 2` Heine integral witness for the uniform weight on `(0, 1)`:
`(2!)⁻¹ ∫_{(0,1)^2} (x_1 - x_0)^2 dx = 1/12`. -/
theorem heine_integral_two_Ioo_zero_one_const_one :
    ((Nat.factorial 2 : ℝ)⁻¹ * ∫ x : Fin 2 → ℝ in Set.univ.pi (fun _ ↦ Set.Ioo (0 : ℝ) 1),
      (∏ i : Fin 2, ∏ j ∈ Finset.Ioi i, (x j - x i) ^ 2) * ∏ _ : Fin 2, (1 : ℝ)) = 1 / 12 := by
  rw [← hankelMatrix_det_eq_heine_integral (Set.Ioo (0 : ℝ) 1) (fun _ ↦ 1)
    integrableOn_pow_Ioo_zero_one 2]
  exact hankelMatrix_det_two_Ioo_zero_one_const_one integrableOn_pow_Ioo_zero_one

end Witnesses

end Polynomial

end
