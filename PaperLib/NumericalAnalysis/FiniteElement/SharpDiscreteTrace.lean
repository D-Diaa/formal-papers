module

public import PaperLib.NumericalAnalysis.FiniteElement.EnhancedVelocity.RectMesh
public import PaperLib.NumericalAnalysis.FiniteElement.HyperrectangleSobolev.Approximation
public import PaperLib.NumericalAnalysis.FiniteElement.SimplicialTrace
public import PaperLib.NumericalAnalysis.FiniteElement.TriangularMesh.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Basic.Real.Basic

import PaperLib.Analysis.OrthogonalPolynomials.Jacobi
import PaperLib.Analysis.OrthogonalPolynomials.ShiftedJacobi
import PaperLib.NumericalAnalysis.FiniteElement.BarycentricCalculus.Basic
import PaperLib.NumericalAnalysis.FiniteElement.BarycentricCalculus.Stokes
import PaperLib.NumericalAnalysis.Quadrature.DuffyTransform
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Sharp Discrete Polynomial Trace Inequalities on Simplices and Planar Rectangles

Sharp constants and attainment witnesses for discrete $L^2$ polynomial trace inequalities built on
the canonical `PaperLib` carriers `Polynomial.shiftedJacobiPoly`,
`PaperLib.FiniteElement.closedBox`, `PaperLib.FiniteElement.RectCell 1`,
`FiniteElement.coordPolySubmodule`, and `Affine.Triangle`:

1. **Sharp 1D endpoint trace bounds** via `Polynomial.shiftedJacobiPoly`: sharp Legendre
   ($\beta = 0$, constant $(k + 1)^2$) and Jacobi-$(0, 1)$ ($\beta = 1$, constant $(k + 1)(k + 2)$)
   endpoint trace inequalities with exact polynomial attainment (Szegő, *Orthogonal Polynomials*,
   4th ed., 1975).
2. **Planar triangle geometry bridges and Warburton–Hesthaven sharp trace inequality**:
   identifications connecting `closedSimplex`, `closedInterior`, `triangleArea`, `simplexAltitude`,
   `oppositeEdgeLength`, and `μHE[1]`, the $C^1$ edge parameterization bridge, and the sharp
   polynomial trace inequality with constant $(k + 1)(k + 2)|e_i| / (2|T|)$ and exact attainment
   (Warburton & Hesthaven, *Comput. Methods Appl. Mech. Engrg.* 192, 2003, 2765–2773, Theorem 3).
3. **Anisotropic tensor-product polynomial trace inequalities on planar rectangles**:
   2D box volume and `coordPolySubmodule` characterizations, partial-derivative degree reduction,
   sharp edge trace bounds on `closedBox`, and exact $\mathcal{Q}_k$ attainment.

## Main declarations

* `PaperLib.FiniteElement.eval_zero_sq_le_legendre_trace`,
  `PaperLib.FiniteElement.exists_poly_eval_zero_sq_eq_legendre_trace`,
  `PaperLib.FiniteElement.eval_zero_sq_le_jacobi_trace`,
  `PaperLib.FiniteElement.exists_poly_eval_zero_sq_eq_jacobi_trace`.
* `PaperLib.FiniteElement.setIntegral_simplexFace_eq_oppositeEdgeLength_mul_intervalIntegral`,
  `PaperLib.FiniteElement.setIntegral_simplexFace_sq_le_warburton_hesthaven`,
  `PaperLib.FiniteElement.exists_polyFunSubmodule_setIntegral_simplexFace_sq_eq`,
  `PaperLib.FiniteElement.not_exists_lt_warburton_hesthaven_const`.
* `PaperLib.FiniteElement.volume_real_closedBox_finTwo`,
  `PaperLib.FiniteElement.RectCell.measureReal_closedSet_finTwo`,
  `PaperLib.FiniteElement.mem_coordPolySubmodule_finTwo_iff`,
  `PaperLib.FiniteElement.partialDeriv_zero_mem_coordPolySubmodule`,
  `PaperLib.FiniteElement.integral_bottom_sq_le_coordPolySubmodule`,
  `PaperLib.FiniteElement.exists_coordPolySubmodule_bottom_trace_eq`.
-/

public section

namespace PaperLib.FiniteElement

open _root_.FiniteElement
open Finset MeasureTheory Set WithLp
open scoped ContDiff ENNReal InnerProductSpace Polynomial Topology

/-! ### 1. Sharp 1D Endpoint Trace Inequalities via `Polynomial.shiftedJacobiPoly` -/

section ShiftedJacobi

private noncomputable def unitShiftedJacobi (β n : ℕ) : Polynomial ℝ :=
  Polynomial.C ((-1 : ℝ) ^ n) * Polynomial.shiftedJacobiPoly ℝ 1 ((β : ℝ) + 1) n

private lemma eval_zero_unitShiftedJacobi (β n : ℕ) : (unitShiftedJacobi β n).eval 0 = 1 := by
  rw [unitShiftedJacobi, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.shiftedJacobiPoly_def, Polynomial.eval_comp]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_one, mul_zero, zero_sub, Polynomial.eval_neg_one_jacobiPoly, sub_self,
    zero_add, Ring.choose_natCast, Nat.choose_self, Nat.cast_one, mul_one]
  rw [← mul_pow]; norm_num

private lemma natDegree_unitShiftedJacobi (β n : ℕ) : (unitShiftedJacobi β n).natDegree = n := by
  rw [unitShiftedJacobi, Polynomial.natDegree_C_mul (pow_ne_zero n (by norm_num)),
    Polynomial.natDegree_shiftedJacobiPoly_of_pos zero_lt_one (by positivity) n]

private lemma intervalIntegral_one_sub_pow_eq_betaWeight (β : ℕ) (f : ℝ → ℝ) :
    ∫ t in (0 : ℝ)..1, (1 - t) ^ β * f t =
      ∫ t in Set.Icc (0 : ℝ) 1, t ^ ((1 : ℝ) - 1) * (1 - t) ^ (((β : ℝ) + 1) - 1) * f t := by
  rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_congr_set Ioo_ae_eq_Ioc.symm,
    setIntegral_congr_set Ioo_ae_eq_Icc.symm]
  refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
  rw [sub_self, Real.rpow_zero, one_mul, add_sub_cancel_right, Real.rpow_natCast]

private lemma integral_unitShiftedJacobi_mul_of_ne {β m n : ℕ} (hmn : m ≠ n) :
    ∫ t in (0 : ℝ)..1,
      (1 - t) ^ β * ((unitShiftedJacobi β m).eval t * (unitShiftedJacobi β n).eval t) = 0 := by
  rw [intervalIntegral_one_sub_pow_eq_betaWeight]
  have heq : (fun t : ℝ ↦ t ^ ((1 : ℝ) - 1) * (1 - t) ^ (((β : ℝ) + 1) - 1) *
      ((unitShiftedJacobi β m).eval t * (unitShiftedJacobi β n).eval t)) =
      fun t : ℝ ↦ ((-1 : ℝ) ^ m * (-1 : ℝ) ^ n) * (t ^ ((1 : ℝ) - 1) *
        (1 - t) ^ (((β : ℝ) + 1) - 1) * (Polynomial.shiftedJacobiPoly ℝ 1 ((β : ℝ) + 1) m).eval t *
        (Polynomial.shiftedJacobiPoly ℝ 1 ((β : ℝ) + 1) n).eval t) := by
    ext t; simp only [unitShiftedJacobi, Polynomial.eval_mul, Polynomial.eval_C]; ring
  rw [heq, integral_const_mul,
    Polynomial.integral_Icc_shiftedJacobiPoly_mul_eq_zero zero_lt_one (by positivity) hmn,
    mul_zero]

private lemma shiftedJacobiNormSq_one_succ (β n : ℕ) :
    Polynomial.shiftedJacobiNormSq 1 ((β : ℝ) + 1) n = 1 / (2 * (n : ℝ) + (β : ℝ) + 1) := by
  rw [Polynomial.shiftedJacobiNormSq_def]
  have h1 : (1 : ℝ) + ((β : ℝ) + 1) + 2 * (n : ℝ) - 2 = ((2 * n + β : ℕ) : ℝ) := by
    push_cast; ring
  have h3 : (n : ℝ) + ((β : ℝ) + 1) = ((n + β : ℕ) : ℝ) + 1 := by push_cast; ring
  have h4 : (1 : ℝ) + ((β : ℝ) + 1) + 2 * (n : ℝ) = ((2 * n + β + 1 : ℕ) : ℝ) + 1 := by
    push_cast; ring
  rw [h1, h3, h4, Ring.choose_natCast, Real.Gamma_nat_eq_factorial,
    Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial]
  have hchoose : ((2 * n + β).choose n : ℝ) * (n.factorial : ℝ) * ((n + β).factorial : ℝ) =
      ((2 * n + β).factorial : ℝ) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ 2 * n + β)
    rw [show 2 * n + β - n = n + β by omega] at hnat
    exact_mod_cast hnat
  have hfac : ((2 * n + β + 1).factorial : ℝ) =
      (2 * (n : ℝ) + (β : ℝ) + 1) * ((2 * n + β).factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have h2f : ((2 * n + β).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hden : (2 * (n : ℝ) + (β : ℝ) + 1) ≠ 0 := by positivity
  calc ((2 * n + β).choose n : ℝ) * ((n.factorial : ℝ) * ((n + β).factorial : ℝ) /
        ((2 * n + β + 1).factorial : ℝ))
      = (((2 * n + β).choose n : ℝ) * (n.factorial : ℝ) * ((n + β).factorial : ℝ)) /
          ((2 * n + β + 1).factorial : ℝ) := by ring
    _ = ((2 * n + β).factorial : ℝ) /
          ((2 * (n : ℝ) + (β : ℝ) + 1) * ((2 * n + β).factorial : ℝ)) := by rw [hchoose, hfac]
    _ = 1 / (2 * (n : ℝ) + (β : ℝ) + 1) := by field_simp [h2f, hden]

private lemma integral_unitShiftedJacobi_sq (β n : ℕ) :
    ∫ t in (0 : ℝ)..1, (1 - t) ^ β * ((unitShiftedJacobi β n).eval t) ^ 2 =
      1 / (2 * (n : ℝ) + (β : ℝ) + 1) := by
  rw [intervalIntegral_one_sub_pow_eq_betaWeight]
  have hsq : ∀ t : ℝ, ((unitShiftedJacobi β n).eval t) ^ 2 =
      ((Polynomial.shiftedJacobiPoly ℝ 1 ((β : ℝ) + 1) n).eval t) ^ 2 := fun t ↦ by
    simp only [unitShiftedJacobi, Polynomial.eval_mul, Polynomial.eval_C, mul_pow]
    have h1 : ((-1 : ℝ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h1, one_mul]
  simp_rw [hsq]
  rw [Polynomial.integral_Icc_shiftedJacobiPoly_sq zero_lt_one (by positivity) n,
    shiftedJacobiNormSq_one_succ]

private lemma exists_eq_sum_unitShiftedJacobi (β k : ℕ) :
    ∀ {P : Polynomial ℝ}, P.natDegree ≤ k →
      ∃ c : ℕ → ℝ, P = ∑ n ∈ Finset.range (k + 1), c n • unitShiftedJacobi β n := by
  induction k with
  | zero =>
    intro P hP; refine ⟨fun _ ↦ P.coeff 0, ?_⟩
    conv_lhs => rw [Polynomial.eq_C_of_natDegree_le_zero hP]
    simp [unitShiftedJacobi, Algebra.smul_def, Polynomial.algebraMap_eq]
  | succ k ih =>
    intro P hP
    let Q := unitShiftedJacobi β (k + 1)
    have hQ_deg : Q.natDegree = k + 1 := natDegree_unitShiftedJacobi β (k + 1)
    have hQ_ne : Q.coeff (k + 1) ≠ 0 := by
      rw [← hQ_deg]; exact Polynomial.leadingCoeff_ne_zero.mpr (by intro h0; simp [h0] at hQ_deg)
    let a : ℝ := P.coeff (k + 1) / Q.coeff (k + 1)
    let P' : Polynomial ℝ := P - a • Q
    have hP'_deg_le : P'.natDegree ≤ k + 1 :=
      (Polynomial.natDegree_sub_le _ _).trans
        (max_le hP ((Polynomial.natDegree_smul_le a Q).trans hQ_deg.le))
    have hP'_coeff : P'.coeff (k + 1) = 0 := by simp [P', a, div_mul_cancel₀ _ hQ_ne]
    have hP'_le : P'.natDegree ≤ k := by
      by_contra hlt; have heq : P'.natDegree = k + 1 := by omega
      exact Polynomial.leadingCoeff_ne_zero.mpr (by intro h0; simp [h0] at heq) (heq ▸ hP'_coeff)
    obtain ⟨c₀, hc₀⟩ := ih hP'_le
    refine ⟨fun n ↦ if n = k + 1 then a else c₀ n, ?_⟩
    rw [Finset.sum_range_succ]; dsimp only; simp only [↓reduceIte]
    have hsum : ∑ x ∈ Finset.range (k + 1),
        (if x = k + 1 then a else c₀ x) • unitShiftedJacobi β x =
        ∑ x ∈ Finset.range (k + 1), c₀ x • unitShiftedJacobi β x :=
      Finset.sum_congr rfl fun x hx ↦ by
        simp [show x ≠ k + 1 by have := Finset.mem_range.mp hx; omega]
    rw [hsum, ← hc₀]; dsimp only [P', Q]; abel

private lemma integral_sum_unitShiftedJacobi_sq (β k : ℕ) (c : ℕ → ℝ) :
    ∫ t in (0 : ℝ)..1,
        (1 - t) ^ β *
          ((∑ n ∈ Finset.range (k + 1), c n • unitShiftedJacobi β n).eval t) ^ 2 =
      ∑ n ∈ Finset.range (k + 1), (c n) ^ 2 / (2 * (n : ℝ) + (β : ℝ) + 1) := by
  have hexp : (fun t : ℝ ↦ (1 - t) ^ β *
        ((∑ n ∈ Finset.range (k + 1), c n • unitShiftedJacobi β n).eval t) ^ 2) =
      fun t : ℝ ↦ ∑ m ∈ Finset.range (k + 1), ∑ n ∈ Finset.range (k + 1),
        (c m * c n) *
          ((1 - t) ^ β * ((unitShiftedJacobi β m).eval t * (unitShiftedJacobi β n).eval t)) := by
    ext t
    rw [Polynomial.eval_finsetSum, sq, Finset.sum_mul_sum, Finset.mul_sum]
    simp_rw [Finset.mul_sum, Polynomial.eval_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hexp, intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [intervalIntegral.integral_finsetSum]
    · rw [Finset.sum_eq_single m]
      · rw [intervalIntegral.integral_const_mul]
        simp_rw [← sq ((unitShiftedJacobi β m).eval _)]
        rw [integral_unitShiftedJacobi_sq, ← sq (c m), mul_one_div]
      · intro n _ hnm
        rw [intervalIntegral.integral_const_mul,
          integral_unitShiftedJacobi_mul_of_ne hnm.symm, mul_zero]
      · intro hnot; exact (hnot hm).elim
    · intro n _; exact (by fun_prop : Continuous fun t : ℝ ↦ (c m * c n) *
        ((1 - t) ^ β * ((unitShiftedJacobi β m).eval t *
          (unitShiftedJacobi β n).eval t))).intervalIntegrable 0 1
  · intro m _; exact (by fun_prop : Continuous fun t : ℝ ↦ ∑ n ∈ Finset.range (k + 1),
      (c m * c n) * ((1 - t) ^ β * ((unitShiftedJacobi β m).eval t *
        (unitShiftedJacobi β n).eval t))).intervalIntegrable 0 1

private lemma eval_zero_sq_le_weighted_trace (β k : ℕ) {P : Polynomial ℝ} (hP : P.natDegree ≤ k) :
    (P.eval 0) ^ 2 ≤
      (∑ n ∈ Finset.range (k + 1), (2 * (n : ℝ) + (β : ℝ) + 1)) *
        ∫ t in (0 : ℝ)..1, (1 - t) ^ β * (P.eval t) ^ 2 := by
  obtain ⟨c, rfl⟩ := exists_eq_sum_unitShiftedJacobi β k hP
  rw [integral_sum_unitShiftedJacobi_sq, Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_smul, eval_zero_unitShiftedJacobi, smul_eq_mul, mul_one]
  let u : ℕ → ℝ := fun n ↦ c n / Real.sqrt (2 * (n : ℝ) + (β : ℝ) + 1)
  let v : ℕ → ℝ := fun n ↦ Real.sqrt (2 * (n : ℝ) + (β : ℝ) + 1)
  have huv : ∀ n ∈ Finset.range (k + 1), c n = u n * v n := fun n _ ↦
    (div_mul_cancel₀ (c n) (Real.sqrt_ne_zero'.mpr (by positivity))).symm
  rw [Finset.sum_congr rfl huv]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (k + 1)) u v
  have hu2 : ∑ n ∈ Finset.range (k + 1), u n ^ 2 =
      ∑ n ∈ Finset.range (k + 1), c n ^ 2 / (2 * (n : ℝ) + (β : ℝ) + 1) :=
    Finset.sum_congr rfl fun n _ ↦ by dsimp only [u]; rw [div_pow, Real.sq_sqrt (by positivity)]
  have hv2 : ∑ n ∈ Finset.range (k + 1), v n ^ 2 =
      ∑ n ∈ Finset.range (k + 1), (2 * (n : ℝ) + (β : ℝ) + 1) :=
    Finset.sum_congr rfl fun n _ ↦ Real.sq_sqrt (by positivity)
  rw [hu2, hv2, mul_comm] at hcs; exact hcs

private lemma sum_two_mul_add_one_range (k : ℕ) :
    ∑ n ∈ Finset.range (k + 1), (2 * (n : ℝ) + 1) = ((k : ℝ) + 1) ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_add_one_range (k : ℕ) :
    ∑ n ∈ Finset.range (k + 1), ((n : ℝ) + 1) = ((k : ℝ) + 1) * ((k : ℝ) + 2) / 2 := by
  induction k with
  | zero => norm_num
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- **Sharp 1D Legendre polynomial endpoint trace inequality** on `[0, 1]`: for every polynomial
`P` of degree at most `k`, $P(0)^2 \le (k + 1)^2 \int_0^1 P(t)^2\,dt$. -/
theorem eval_zero_sq_le_legendre_trace {k : ℕ} {P : Polynomial ℝ} (hP : P.natDegree ≤ k) :
    (P.eval 0) ^ 2 ≤ ((k : ℝ) + 1) ^ 2 * ∫ t in (0 : ℝ)..1, (P.eval t) ^ 2 := by
  simpa [sum_two_mul_add_one_range] using eval_zero_sq_le_weighted_trace 0 k hP

/-- **Exact attainment of the 1D Legendre endpoint trace inequality** at every degree `k : ℕ`. -/
theorem exists_poly_eval_zero_sq_eq_legendre_trace (k : ℕ) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ k ∧
      0 < (∫ t in (0 : ℝ)..1, (P.eval t) ^ 2) ∧
      (P.eval 0) ^ 2 = ((k : ℝ) + 1) ^ 2 * ∫ t in (0 : ℝ)..1, (P.eval t) ^ 2 := by
  let P : Polynomial ℝ := ∑ n ∈ Finset.range (k + 1), (2 * (n : ℝ) + 1) • unitShiftedJacobi 0 n
  have hdeg : P.natDegree ≤ k :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun n hn ↦
      (Polynomial.natDegree_smul_le _ _).trans
        ((natDegree_unitShiftedJacobi 0 n).le.trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)))
  have hint : ∫ t in (0 : ℝ)..1, (P.eval t) ^ 2 = ((k : ℝ) + 1) ^ 2 := by
    have h0 := integral_sum_unitShiftedJacobi_sq 0 k (fun n ↦ 2 * (n : ℝ) + 1)
    simp only [pow_zero, one_mul, Nat.cast_zero, add_zero] at h0
    have hterm : ∀ n ∈ Finset.range (k + 1),
        (2 * (n : ℝ) + 1) ^ 2 / (2 * (n : ℝ) + 1) = 2 * (n : ℝ) + 1 := fun n _ ↦ by
      rw [sq, mul_div_cancel_right₀ _ (by positivity)]
    rw [h0, Finset.sum_congr rfl hterm, sum_two_mul_add_one_range]
  refine ⟨P, hdeg, by rw [hint]; positivity, ?_⟩
  have heval : P.eval 0 = ((k : ℝ) + 1) ^ 2 := by
    simp [P, Polynomial.eval_finsetSum, eval_zero_unitShiftedJacobi, sum_two_mul_add_one_range]
  rw [heval, hint, sq]

/-- **Sharp 1D Jacobi-$(0, 1)$ weighted endpoint trace inequality** on `[0, 1]`: for every
polynomial `P` of degree at most `k`, $P(0)^2 \le (k + 1)(k + 2) \int_0^1 (1 - t) P(t)^2\,dt$. -/
theorem eval_zero_sq_le_jacobi_trace {k : ℕ} {P : Polynomial ℝ} (hP : P.natDegree ≤ k) :
    (P.eval 0) ^ 2 ≤
      ((k : ℝ) + 1) * ((k : ℝ) + 2) * ∫ t in (0 : ℝ)..1, (1 - t) * (P.eval t) ^ 2 := by
  have h := eval_zero_sq_le_weighted_trace 1 k hP
  have hsum : ∑ n ∈ Finset.range (k + 1), (2 * (n : ℝ) + (1 : ℕ) + 1) =
      ((k : ℝ) + 1) * ((k : ℝ) + 2) := by
    trans ∑ n ∈ Finset.range (k + 1), 2 * ((n : ℝ) + 1)
    · exact Finset.sum_congr rfl fun n _ ↦ by push_cast; ring
    · rw [← Finset.mul_sum, sum_add_one_range]; ring
  rw [hsum] at h; simpa only [pow_one] using h

/-- **Exact attainment of the 1D Jacobi-$(0, 1)$ endpoint trace inequality** at every degree
`k : ℕ`. -/
theorem exists_poly_eval_zero_sq_eq_jacobi_trace (k : ℕ) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ k ∧
      0 < (∫ t in (0 : ℝ)..1, (1 - t) * (P.eval t) ^ 2) ∧
      (P.eval 0) ^ 2 =
        ((k : ℝ) + 1) * ((k : ℝ) + 2) * ∫ t in (0 : ℝ)..1, (1 - t) * (P.eval t) ^ 2 := by
  let P : Polynomial ℝ := ∑ n ∈ Finset.range (k + 1), ((n : ℝ) + 1) • unitShiftedJacobi 1 n
  have hdeg : P.natDegree ≤ k :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun n hn ↦
      (Polynomial.natDegree_smul_le _ _).trans
        ((natDegree_unitShiftedJacobi 1 n).le.trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)))
  have hint : ∫ t in (0 : ℝ)..1, (1 - t) * (P.eval t) ^ 2 =
      ((k : ℝ) + 1) * ((k : ℝ) + 2) / 4 := by
    have h1 := integral_sum_unitShiftedJacobi_sq 1 k (fun n ↦ (n : ℝ) + 1)
    simp only [pow_one, Nat.cast_one] at h1
    have hterm : ∀ n ∈ Finset.range (k + 1),
        ((n : ℝ) + 1) ^ 2 / (2 * (n : ℝ) + 1 + 1) = ((1 : ℝ) / 2) * ((n : ℝ) + 1) := fun n _ ↦ by
      have hpos : ((n : ℝ) + 1) ≠ 0 := by positivity
      rw [show 2 * (n : ℝ) + 1 + 1 = 2 * ((n : ℝ) + 1) by ring]; field_simp [hpos]
    rw [h1, Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_add_one_range]; ring
  refine ⟨P, hdeg, by rw [hint]; positivity, ?_⟩
  have heval : P.eval 0 = ((k : ℝ) + 1) * ((k : ℝ) + 2) / 2 := by
    simp [P, Polynomial.eval_finsetSum, eval_zero_unitShiftedJacobi, sum_add_one_range]
  rw [heval, hint]; ring

end ShiftedJacobi

/-! ### 2. Planar Triangle Geometry Bridges & Warburton–Hesthaven Sharp Polynomial Trace -/

private lemma continuous_toLp_pair {X : Type*} [TopologicalSpace X] {f₀ f₁ : X → ℝ}
    (h₀ : Continuous f₀) (h₁ : Continuous f₁) :
    Continuous (fun x ↦ toLp 2 ![f₀ x, f₁ x]) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp <| continuous_pi fun c ↦ by
    fin_cases c <;> [simpa using h₀; simpa using h₁]

private lemma intervalIntegrable_integral_of_continuous {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {F : ℝ → ℝ → ℝ} (hF : Continuous (Function.uncurry F)) :
    IntervalIntegrable (fun s ↦ ∫ t in c..d, F s t) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  simp_rw [intervalIntegral.integral_of_le hcd]
  have hint : Integrable (Function.uncurry F)
      ((volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioc c d))) := by
    rw [Measure.prod_restrict]
    exact (hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  exact hint.integral_prod_left

private lemma intervalIntegral_swap_of_continuous {a b c d : ℝ} {F : ℝ → ℝ → ℝ}
    (hF : Continuous (Function.uncurry F)) :
    ∫ s in a..b, ∫ t in c..d, F s t = ∫ t in c..d, ∫ s in a..b, F s t :=
  intervalIntegral_intervalIntegral_swap
    ((hF.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc))

section PlanarTriangleTrace

/-- On any planar affine triangle `T`, `T.closedSimplex` coincides with `T.closedInterior`. -/
theorem closedSimplex_eq_closedInterior (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    T.closedSimplex = T.closedInterior := by
  ext x; rw [mem_closedSimplex_planarTriangle_iff_barycentricCoord_nonneg,
    mem_closedInterior_iff_barycentricCoord_nonneg]

private lemma triArea_eq_triangleArea (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    triArea T = triangleArea T := by
  rw [triArea_eq_abs_triSignedArea, triSignedArea_def, triangleArea_def, abs_div, abs_two]

private lemma edgeParam_eq_lineMap (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3)
    (t : ℝ) : edgeParam T i t = AffineMap.lineMap (T.points (i + 1)) (T.points (i + 2)) t := by
  rw [edgeParam_def, AffineMap.lineMap_apply_module]
  have hs : edgeStart T i = T.points (i + 1) := by fin_cases i <;> rfl
  have he : edgeEnd T i = T.points (i + 2) := by fin_cases i <;> rfl
  rw [hs, he, add_comm]

/-- The real Lebesgue area `volume.real T.closedInterior` of a planar triangle equals
`triangleArea T`. -/
theorem volume_real_closedInterior_planarTriangle
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    volume.real T.closedInterior = triangleArea T := by
  rw [← closedSimplex_eq_closedInterior, ← triArea_def, triArea_eq_triangleArea]

/-- On any planar triangle `T`, the `i`-th altitude equals
`2 * triangleArea T / oppositeEdgeLength T i`. -/
theorem simplexAltitude_planarTriangle
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    simplexAltitude T i = 2 * triangleArea T / oppositeEdgeLength T i := by
  have hnorm := norm_oppositeOutwardNormalVec T i
  rw [oppositeOutwardNormalVec_def, norm_smul, Real.norm_eq_abs, abs_neg, abs_abs,
    ← two_mul_triangleArea] at hnorm
  have hgrad : ‖affineGrad (barycentricCoord T i)‖ ≠ 0 :=
    (norm_pos_iff.mpr (affineGrad_barycentricCoord_ne_zero T i)).ne'
  have hlen : oppositeEdgeLength T i ≠ 0 := (oppositeEdgeLength_pos T i).ne'
  have harea : triangleArea T ≠ 0 := (triangleArea_pos T).ne'
  rw [simplexAltitude_def, ← hnorm]; field_simp [hgrad, hlen, harea]

/-- **Planar triangle edge parameterization bridge**: for every $C^1$ scalar field `g` on `ℝ²`,
integrating `g` with respect to `1`-dimensional Hausdorff measure over `simplexFace T i` equals
`oppositeEdgeLength T i` times the unit-interval integral along `AffineMap.lineMap`. -/
theorem setIntegral_simplexFace_eq_oppositeEdgeLength_mul_intervalIntegral
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3)
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg : ContDiff ℝ 1 g) :
    ∫ x in simplexFace T i, g x ∂μHE[2 - 1] =
      oppositeEdgeLength T i *
        ∫ t in (0 : ℝ)..1, g (AffineMap.lineMap (T.points (i + 1)) (T.points (i + 2)) t) := by
  let Φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ g x • (x - T.points i)
  have hΦ : ContDiff ℝ 1 Φ := hg.smul (contDiff_id.sub contDiff_const)
  have hwayA := setIntegral_simplex_closedInterior_trace_fderiv T hΦ
  have hfaceA : ∀ j : Fin 3,
      ∫ x in simplexFace T j, ⟪Φ x, simplexOutwardNormal T j⟫_ℝ ∂μHE[2 - 1] =
        if i = j then simplexAltitude T i * ∫ x in simplexFace T i, g x ∂μHE[2 - 1] else 0 := by
    intro j
    rw [setIntegral_congr_fun (measurableSet_simplexFace T j) fun x hx ↦ show
        ⟪Φ x, simplexOutwardNormal T j⟫_ℝ = if i = j then simplexAltitude T i * g x else 0 by
      dsimp only [Φ]
      rw [real_inner_smul_left, inner_sub_vertex_simplexOutwardNormal_of_mem_simplexFace T i j hx]
      split_ifs <;> ring]
    split_ifs with hij
    · subst hij; exact integral_const_mul (simplexAltitude T i) _
    · simp
  simp_rw [hfaceA] at hwayA; simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hwayA
  have hwayB := integral_pointwiseDiv_closedSimplex T isOpen_univ (subset_univ _) hΦ.contDiffOn
  have hfaceB : ∀ j : Fin 3,
      edgeLength T j * ∫ t in (0 : ℝ)..1, ⟪Φ (edgeParam T j t), edgeOutwardNormal T j⟫_ℝ =
        if i = j then (2 * triangleArea T) * ∫ t in (0 : ℝ)..1, g (edgeParam T i t) else 0 := by
    intro j; rw [← intervalIntegral.integral_const_mul]
    have hpt : ∀ t : ℝ,
        edgeLength T j * ⟪Φ (edgeParam T j t), edgeOutwardNormal T j⟫_ℝ =
          if i = j then (2 * triangleArea T) * g (edgeParam T j t) else 0 := fun t ↦ by
      dsimp only [Φ]; rw [real_inner_smul_left]
      have hn := congrArg (⟪·, edgeParam T j t - T.points i⟫_ℝ)
        (two_mul_triArea_smul_affineGrad_barycentricCoord T j)
      rw [real_inner_smul_left, neg_smul, inner_neg_left, real_inner_smul_left,
        inner_affineGrad_sub, barycentricCoord_edgeParam_self, barycentricCoord_apply_vertex,
        triArea_eq_triangleArea,
        real_inner_comm (edgeParam T j t - T.points i) (edgeOutwardNormal T j)] at hn
      simp only [eq_comm (a := j) (b := i)] at hn
      have hdot : edgeLength T j * ⟪edgeParam T j t - T.points i, edgeOutwardNormal T j⟫_ℝ =
          (2 * triangleArea T) * (if i = j then (1 : ℝ) else 0) := by linarith
      calc edgeLength T j * (g (edgeParam T j t) *
              ⟪edgeParam T j t - T.points i, edgeOutwardNormal T j⟫_ℝ)
          = g (edgeParam T j t) *
              (edgeLength T j * ⟪edgeParam T j t - T.points i, edgeOutwardNormal T j⟫_ℝ) := by ring
        _ = if i = j then (2 * triangleArea T) * g (edgeParam T j t) else 0 := by
            rw [hdot]; split_ifs <;> ring
    simp_rw [hpt]; split_ifs with hij
    · subst hij; exact intervalIntegral.integral_const_mul _ _
    · simp
  simp_rw [hfaceB] at hwayB; simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hwayB
  have heq_bulk : ∫ x in T.closedInterior,
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
          (fderiv ℝ Φ x : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
      ∫ x in T.closedSimplex, TauCeti.PDE.pointwiseDiv Φ x := by
    rw [closedSimplex_eq_closedInterior]; rfl
  rw [heq_bulk, hwayB, simplexAltitude_planarTriangle] at hwayA
  simp_rw [edgeParam_eq_lineMap] at hwayA
  have harea : triangleArea T ≠ 0 := (triangleArea_pos T).ne'
  have hlen : oppositeEdgeLength T i ≠ 0 := (oppositeEdgeLength_pos T i).ne'
  have hmul := congrArg (fun z ↦ oppositeEdgeLength T i / (2 * triangleArea T) * z) hwayA
  field_simp [harea, hlen] at hmul; linarith

/-- The real `1`-dimensional Hausdorff measure of `simplexFace T i` equals `oppositeEdgeLength T i`.
-/
theorem euclideanHausdorffMeasure_real_simplexFace_planarTriangle
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    (μHE[1]).real (simplexFace T i) = oppositeEdgeLength T i := by
  simpa [smul_eq_mul] using setIntegral_simplexFace_eq_oppositeEdgeLength_mul_intervalIntegral T i
    (contDiff_const (c := (1 : ℝ)))

private noncomputable def cycleTriangle (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i : Fin 3) : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  T.reindex (Equiv.addLeft (i + 1)).symm

private lemma cycleTriangle_points (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i j : Fin 3) : (cycleTriangle T i).points j = T.points (i + 1 + j) := by
  simp [cycleTriangle, Affine.Simplex.reindex_points]

private lemma closedInterior_cycleTriangle (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i : Fin 3) : (cycleTriangle T i).closedInterior = T.closedInterior := by
  let σ : Fin 3 ≃ Fin 3 := Equiv.addLeft (i + 1)
  rw [← closedSimplex_eq_closedInterior, ← closedSimplex_eq_closedInterior]
  ext x; simp only [Affine.Simplex.mem_closedSimplex_iff, cycleTriangle_points]
  refine ⟨fun ⟨w, hw0, hw1, hx⟩ ↦ ⟨w ∘ σ.symm, fun j ↦ hw0 _,
      (Equiv.sum_comp σ.symm w).trans hw1, ?_⟩,
    fun ⟨w, hw0, hw1, hx⟩ ↦ ⟨w ∘ σ, fun j ↦ hw0 _, (Equiv.sum_comp σ w).trans hw1,
      by rw [← hx]; exact Equiv.sum_comp σ (fun j ↦ w j • T.points j)⟩⟩
  rw [← hx, ← Equiv.sum_comp σ.symm (fun j ↦ w j • T.points (i + 1 + j))]
  exact Finset.sum_congr rfl fun j _ ↦ by
    have hσj : i + 1 + σ.symm j = j := σ.apply_symm_apply j
    simp [hσj]

private lemma setIntegral_closedInterior_duffy
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3)
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg : Continuous g) :
    ∫ x in T.closedInterior, g x =
      (2 * triangleArea T) *
        ∫ t in (0 : ℝ)..1, ∫ η in (0 : ℝ)..1,
          (1 - η) * g ((cycleTriangle T i).coordMap (toLp 2 ![(1 - η) * t, η])) := by
  let T' := cycleTriangle T i
  have harea : triangleArea T' = triangleArea T := by
    rw [← volume_real_closedInterior_planarTriangle, ← volume_real_closedInterior_planarTriangle,
      closedInterior_cycleTriangle]
  rw [← closedInterior_cycleTriangle T i, ← closedSimplex_eq_closedInterior,
    ← T'.image_coordMap_fullSimplex,
    integral_image_eq_integral_abs_det_fderiv_smul volume (TauCeti.measurableSet_fullSimplex 2)
      (fun u _ ↦ (T'.hasFDerivAt_coordMap u).hasFDerivWithinAt) T'.coordMap_injective.injOn g]
  simp_rw [smul_eq_mul]; rw [integral_const_mul]
  have hcont_cm : Continuous T'.coordMap := by
    rw [show (T'.coordMap : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =
        fun u ↦ T'.points 0 + T'.coordLinear.toContinuousLinearMap u from rfl]
    exact continuous_const.add T'.coordLinear.toContinuousLinearMap.continuous
  let F : EuclideanSpace ℝ (Fin (1 + 1)) → ℝ := g ∘ T'.coordMap
  have hF : Continuous F := hg.comp hcont_cm
  change |LinearMap.det T'.coordLinear| * (∫ u in TauCeti.fullSimplex (1 + 1), F u) = _
  rw [← two_mul_triSignedArea, abs_mul, abs_two, ← triArea_eq_abs_triSignedArea,
    triArea_eq_triangleArea, harea]
  congr 1
  rw [TauCeti.setIntegral_fullSimplex_eq_iterated
    (hF.continuousOn.integrableOn_compact (TauCeti.isCompact_fullSimplex 2)) 0]
  have hslice : ∀ y ∈ TauCeti.coordinateSimplex (Fin 1),
      ∫ s in Set.Icc 0 (1 - ∑ k : Fin 1, y k), F (toLp 2 (Fin.insertNth 0 s y)) =
        (1 - y 0) * ∫ t in (0 : ℝ)..1, F (toLp 2 ![(1 - y 0) * t, y 0]) := fun y hy ↦ by
    have hS : 0 ≤ 1 - y 0 := by
      have h1 := ((TauCeti.mem_coordinateSimplex (Fin 1) y).mp hy).2
      rw [Fin.sum_univ_one] at h1; linarith
    have hins : ∀ s : ℝ, toLp 2 (Fin.insertNth (0 : Fin 2) s y) = toLp 2 ![s, y 0] := fun s ↦ by
      ext c; fin_cases c <;> rfl
    simp_rw [Fin.sum_univ_one, hins]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hS,
      Quadrature.integral_affine_pullback_eq 0 (1 - y 0)]; simp [mul_comm]
  rw [setIntegral_congr_fun (TauCeti.isClosed_coordinateSimplex _).measurableSet hslice,
    TauCeti.setIntegral_coordinateSimplex_eq_fullSimplex]
  let e : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have he : MeasurePreserving e volume volume :=
    (volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_ofLp (Fin 1))
  have hpre : e ⁻¹' Set.Icc (0 : ℝ) 1 = TauCeti.fullSimplex 1 := by
    ext y; simp [e, TauCeti.mem_fullSimplex_iff]
  let H : ℝ → ℝ := fun η ↦ (1 - η) * ∫ t in (0 : ℝ)..1, F (toLp 2 ![(1 - η) * t, η])
  have h1d : ∫ y in TauCeti.fullSimplex 1, H (e y) = ∫ η in (0 : ℝ)..1, H η := by
    rw [← hpre, he.setIntegral_preimage_emb e.measurableEmbedding H (Set.Icc (0 : ℝ) 1),
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  change ∫ y in TauCeti.fullSimplex 1, H (e y) = _
  rw [h1d]; simp_rw [H, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral_swap_of_continuous <| (continuous_const.sub continuous_fst).mul <|
    hF.comp (continuous_toLp_pair ((continuous_const.sub continuous_fst).mul continuous_snd)
      continuous_fst)

private lemma exists_poly_eval_affine_line {k : ℕ} {q : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hq : q ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) k)
    (p₀ v : EuclideanSpace ℝ (Fin 2)) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ k ∧ ∀ η : ℝ, P.eval η = q (p₀ + η • v) := by
  let e := (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 2)).toLinearEquiv
  obtain ⟨r, hr, hqr⟩ := (Module.mem_polyFunSubmodule_iff_of_linearEquiv e).mp hq
  rw [MvPolynomial.mem_restrictTotalDegree] at hr
  let φ : Fin 2 → Polynomial ℝ := fun m ↦ Polynomial.C (p₀ m) + Polynomial.C (v m) * Polynomial.X
  have hφ_deg : ∀ m : Fin 2, (φ m).natDegree ≤ 1 := fun m ↦
    (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
      ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))
  refine ⟨MvPolynomial.aeval φ r, ?_, fun η ↦ ?_⟩
  · rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd ↦ ?_
    refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
    exact (Finset.sum_le_sum fun m _ ↦ Polynomial.natDegree_pow_le.trans
      ((Nat.mul_le_mul_left _ (hφ_deg m)).trans (by simp))).trans
      ((MvPolynomial.le_totalDegree hd).trans hr)
  · rw [hqr (p₀ + η • v)]
    have heq : (e (p₀ + η • v) : Fin 2 → ℝ) = fun m ↦ (φ m).eval η := by
      ext m; change p₀ m + η * v m = (φ m).eval η; simp [φ]; ring
    rw [heq, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, MvPolynomial.eval_eq,
      Polynomial.eval_finsetSum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [Polynomial.eval_mul, Polynomial.eval_prod]

private lemma cycleTriangle_coordMap_duffy_eq_affine
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) (t η : ℝ) :
    (cycleTriangle T i).coordMap (toLp 2 ![(1 - η) * t, η]) =
      AffineMap.lineMap (T.points (i + 1)) (T.points (i + 2)) t +
        η • (T.points i - AffineMap.lineMap (T.points (i + 1)) (T.points (i + 2)) t) := by
  have hp0 : (cycleTriangle T i).points 0 = T.points (i + 1) := by
    rw [cycleTriangle_points, add_zero]
  have hp1 : (cycleTriangle T i).points 1 = T.points (i + 2) := by
    rw [cycleTriangle_points, add_assoc]; rfl
  have hp2 : (cycleTriangle T i).points 2 = T.points i := by
    rw [cycleTriangle_points, add_assoc, show (1 : Fin 3) + 2 = 0 from rfl, add_zero]
  rw [Affine.Simplex.coordMap_apply, Fin.sum_univ_two]
  have hu0 : (toLp 2 ![(1 - η) * t, η] : EuclideanSpace ℝ (Fin 2)) 0 = (1 - η) * t := rfl
  have hu1 : (toLp 2 ![(1 - η) * t, η] : EuclideanSpace ℝ (Fin 2)) 1 = η := rfl
  rw [hu0, hu1, show (0 : Fin 2).succ = 1 from rfl, show (1 : Fin 2).succ = 2 from rfl,
    hp0, hp1, hp2, AffineMap.lineMap_apply_module]
  ext c; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- **Warburton–Hesthaven sharp polynomial trace inequality** on any planar triangle `T` and edge
`i : Fin 3`: for every polynomial $q \in \mathcal{P}_k(\mathbb{R}^2)$,
$\int_{F_i} q^2\,d\mathcal{H}^1 \le \frac{(k + 2)(k + 1)|e_i|}{2|T|} \int_T q^2\,dx$. -/
theorem setIntegral_simplexFace_sq_le_warburton_hesthaven {k : ℕ}
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3)
    {q : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hq : q ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) k) :
    ∫ x in simplexFace T i, (q x) ^ 2 ∂μHE[2 - 1] ≤
      (((k : ℝ) + 2) * ((k : ℝ) + 1) * oppositeEdgeLength T i / (2 * triangleArea T)) *
        ∫ x in T.closedInterior, (q x) ^ 2 := by
  have hq_c1 : ContDiff ℝ 1 q := (analyticOnNhd_of_mem_polyFunSubmodule hq).contDiff.of_le le_top
  have hq2_c1 : ContDiff ℝ 1 (fun x ↦ (q x) ^ 2) := by simpa [sq] using hq_c1.mul hq_c1
  rw [setIntegral_simplexFace_eq_oppositeEdgeLength_mul_intervalIntegral T i hq2_c1,
    setIntegral_closedInterior_duffy T i hq2_c1.continuous]
  let T' := cycleTriangle T i
  have hslice : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (q (AffineMap.lineMap (T.points (i + 1)) (T.points (i + 2)) t)) ^ 2 ≤
        ((k : ℝ) + 1) * ((k : ℝ) + 2) *
          ∫ η in (0 : ℝ)..1, (1 - η) * (q (T'.coordMap (toLp 2 ![(1 - η) * t, η]))) ^ 2 := by
    intro t _
    let p₀ := AffineMap.lineMap (T.points (i + 1)) (T.points (i + 2)) t
    obtain ⟨P, hP_deg, hP_eval⟩ := exists_poly_eval_affine_line hq p₀ (T.points i - p₀)
    have h0 : P.eval 0 = q p₀ := by simpa using hP_eval 0
    have hη : ∀ η : ℝ, P.eval η = q (T'.coordMap (toLp 2 ![(1 - η) * t, η])) := fun η ↦ by
      rw [hP_eval η, cycleTriangle_coordMap_duffy_eq_affine]
    simpa only [h0, hη] using eval_zero_sq_le_jacobi_trace hP_deg
  have hint_lhs : IntervalIntegrable
      (fun t : ℝ ↦ (q (AffineMap.lineMap (T.points (i + 1)) (T.points (i + 2)) t)) ^ 2)
      volume 0 1 := by
    have hline : Continuous (fun t : ℝ ↦
        AffineMap.lineMap (T.points (i + 1)) (T.points (i + 2)) t) := by
      simp_rw [← edgeParam_eq_lineMap]; exact continuous_edgeParam T i
    exact (hq2_c1.continuous.comp hline).intervalIntegrable 0 1
  have hcont_cm : Continuous T'.coordMap := by
    rw [show (T'.coordMap : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =
        fun u ↦ T'.points 0 + T'.coordLinear.toContinuousLinearMap u from rfl]
    exact continuous_const.add T'.coordLinear.toContinuousLinearMap.continuous
  have hcont2 : Continuous (Function.uncurry fun t η : ℝ ↦
      (1 - η) * (q (T'.coordMap (toLp 2 ![(1 - η) * t, η]))) ^ 2) :=
    (continuous_const.sub continuous_snd).mul <|
      (hq2_c1.continuous.comp hcont_cm).comp <|
        continuous_toLp_pair ((continuous_const.sub continuous_snd).mul continuous_fst)
          continuous_snd
  have hint_rhs : IntervalIntegrable
      (fun t : ℝ ↦ ((k : ℝ) + 1) * ((k : ℝ) + 2) *
        ∫ η in (0 : ℝ)..1, (1 - η) * (q (T'.coordMap (toLp 2 ![(1 - η) * t, η]))) ^ 2)
      volume 0 1 :=
    (intervalIntegrable_integral_of_continuous zero_le_one zero_le_one hcont2).const_mul _
  have hint_le := intervalIntegral.integral_mono_on zero_le_one hint_lhs hint_rhs hslice
  rw [intervalIntegral.integral_const_mul] at hint_le
  have harea : triangleArea T ≠ 0 := (triangleArea_pos T).ne'
  refine (mul_le_mul_of_nonneg_left hint_le (oppositeEdgeLength_pos T i).le).trans_eq ?_
  dsimp only [T']; field_simp [harea]

/-- **Exact sharpness of the Warburton–Hesthaven trace constant** on every planar triangle `T`,
edge `i : Fin 3`, and polynomial degree `k : ℕ`. -/
theorem exists_polyFunSubmodule_setIntegral_simplexFace_sq_eq
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) (k : ℕ) :
    ∃ q ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) k,
      0 < (∫ x in T.closedInterior, (q x) ^ 2) ∧
      ∫ x in simplexFace T i, (q x) ^ 2 ∂μHE[2 - 1] =
        (((k : ℝ) + 2) * ((k : ℝ) + 1) * oppositeEdgeLength T i / (2 * triangleArea T)) *
          ∫ x in T.closedInterior, (q x) ^ 2 := by
  obtain ⟨P, hP_deg, hP_pos, hP_eq⟩ := exists_poly_eval_zero_sq_eq_jacobi_trace k
  let q : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ P.eval (barycentricCoord T i x)
  have hq_mem : q ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) k := by
    have hsum_P := Polynomial.as_sum_range' P (k + 1) (Nat.lt_succ_of_le hP_deg)
    have hq_eq : q = ∑ n ∈ Finset.range (k + 1),
        P.coeff n • barycentricMonomial T (Pi.single i n) := by
      ext x; dsimp only [q]; conv_lhs => rw [hsum_P]
      rw [Polynomial.eval_finsetSum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp only [Polynomial.eval_monomial, Pi.smul_apply, smul_eq_mul, barycentricMonomial_def]
      congr 1; rw [Finset.prod_eq_single i]
      · simp
      · intro j _ hji; simp [Pi.single_eq_of_ne hji]
      · simp
    rw [hq_eq]
    refine Submodule.sum_mem _ fun n hn ↦ Submodule.smul_mem _ _
      (barycentricMonomial_mem_polyFunSubmodule T ?_)
    rw [Finset.sum_eq_single i (fun j _ hji ↦ Pi.single_eq_of_ne hji _) (by simp),
      Pi.single_eq_same]
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  have hq_c1 : ContDiff ℝ 1 (fun x ↦ (q x) ^ 2) := by
    have hc : ContDiff ℝ 1 q := (analyticOnNhd_of_mem_polyFunSubmodule hq_mem).contDiff.of_le le_top
    simpa [sq] using hc.mul hc
  have hface : ∫ x in simplexFace T i, (q x) ^ 2 ∂μHE[2 - 1] =
      oppositeEdgeLength T i * (P.eval 0) ^ 2 := by
    rw [setIntegral_simplexFace_eq_oppositeEdgeLength_mul_intervalIntegral T i hq_c1]
    have hline : ∀ t : ℝ,
        (q (AffineMap.lineMap (T.points (i + 1)) (T.points (i + 2)) t)) ^ 2 = (P.eval 0) ^ 2 :=
      fun t ↦ by dsimp only [q]; rw [← edgeParam_eq_lineMap, barycentricCoord_edgeParam_self]
    simp_rw [hline]; simp
  have hbary_duffy : ∀ t η : ℝ,
      barycentricCoord T i ((cycleTriangle T i).coordMap (toLp 2 ![(1 - η) * t, η])) = η := by
    intro t η
    rw [cycleTriangle_coordMap_duffy_eq_affine, ← edgeParam_eq_lineMap]
    have hv := (barycentricCoord T i).map_vadd (edgeParam T i t)
      (η • (T.points i - edgeParam T i t))
    have hd := (barycentricCoord T i).map_vadd (edgeParam T i t) (T.points i - edgeParam T i t)
    simp only [vadd_eq_add, sub_add_cancel] at hv hd
    have hlin : (barycentricCoord T i).linear (T.points i - edgeParam T i t) = 1 := by
      have hi : barycentricCoord T i (T.points i) = 1 := by simp [barycentricCoord_apply_vertex]
      linarith [barycentricCoord_edgeParam_self T i t]
    rw [add_comm (edgeParam T i t) _, hv, barycentricCoord_edgeParam_self, map_smul, hlin,
      smul_eq_mul, mul_one, add_zero]
  have hbulk : ∫ x in T.closedInterior, (q x) ^ 2 =
      2 * triangleArea T * ∫ η in (0 : ℝ)..1, (1 - η) * (P.eval η) ^ 2 := by
    rw [setIntegral_closedInterior_duffy T i hq_c1.continuous]; simp_rw [q, hbary_duffy]; simp
  refine ⟨q, hq_mem, by rw [hbulk]; exact mul_pos (mul_pos two_pos (triangleArea_pos T)) hP_pos, ?_⟩
  have harea : triangleArea T ≠ 0 := (triangleArea_pos T).ne'
  rw [hface, hbulk, hP_eq]; field_simp [harea]

/-- **Optimality of the Warburton–Hesthaven constant**: no constant strictly smaller than
`((k + 2) * (k + 1) * oppositeEdgeLength T i) / (2 * triangleArea T)` holds uniformly over
`Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) k`. -/
theorem not_exists_lt_warburton_hesthaven_const
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) (k : ℕ) {C : ℝ}
    (hC : C < ((k : ℝ) + 2) * ((k : ℝ) + 1) * oppositeEdgeLength T i / (2 * triangleArea T)) :
    ¬ ∀ q ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) k,
      ∫ x in simplexFace T i, (q x) ^ 2 ∂μHE[2 - 1] ≤
        C * ∫ x in T.closedInterior, (q x) ^ 2 := by
  intro hall
  obtain ⟨q, hq_mem, hq_pos, hq_eq⟩ := exists_polyFunSubmodule_setIntegral_simplexFace_sq_eq T i k
  linarith [hall q hq_mem, hq_eq, mul_lt_mul_of_pos_right hC hq_pos]

end PlanarTriangleTrace

/-! ### 3. Sharp Polynomial Trace Inequalities on Planar Rectangles -/

section PlanarRectangleTrace

private lemma setIntegral_closedBox_finTwo_eq_iterated {a b : Fin 2 → ℝ}
    (ha₀ : a 0 ≤ b 0) (ha₁ : a 1 ≤ b 1)
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg : Continuous g) :
    ∫ x in closedBox a b, g x =
      ∫ s in a 0..b 0, ∫ t in a 1..b 1, g (toLp 2 ![s, t]) := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have he : MeasurePreserving e volume (volume.prod volume) :=
    (volume_preserving_finTwoArrow (α := ℝ)).comp (PiLp.volume_preserving_ofLp (Fin 2))
  have hpre : e ⁻¹' (Set.Icc (a 0) (b 0) ×ˢ Set.Icc (a 1) (b 1)) = closedBox a b := by
    ext x; simp [e, Fin.forall_fin_two, mem_closedBox_iff]; tauto
  let G : ℝ × ℝ → ℝ := fun p ↦ g (toLp 2 ![p.1, p.2])
  have hge : ∀ x : EuclideanSpace ℝ (Fin 2), g x = G (e x) := fun x ↦ by
    congr 1; ext c; fin_cases c <;> rfl
  have hG_cont : Continuous G := hg.comp (continuous_toLp_pair continuous_fst continuous_snd)
  have hfun : g = G ∘ e := funext hge
  conv_lhs => rw [hfun]; dsimp only [Function.comp_apply]
  rw [← hpre, he.setIntegral_preimage_emb e.measurableEmbedding G _,
    setIntegral_prod G (hG_cont.continuousOn.integrableOn_compact (isCompact_Icc.prod
      isCompact_Icc))]
  simp_rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha₁]
  rw [← intervalIntegral.integral_of_le ha₀]

/-- Real Lebesgue area of the 2D box `closedBox a b` when `a 0 ≤ b 0` and `a 1 ≤ b 1`. -/
theorem volume_real_closedBox_finTwo {a b : Fin 2 → ℝ} (ha₀ : a 0 ≤ b 0) (ha₁ : a 1 ≤ b 1) :
    volume.real (closedBox a b) = (b 0 - a 0) * (b 1 - a 1) := by
  have h := setIntegral_closedBox_finTwo_eq_iterated ha₀ ha₁ (continuous_const (y := (1 : ℝ)))
  simp only [setIntegral_const, intervalIntegral.integral_const, smul_eq_mul, mul_one] at h
  exact h

/-- Real Lebesgue measure of the closed 2D cell `(R : RectCell 1).closedSet` equals `R.measure`.
-/
theorem RectCell.measureReal_closedSet_finTwo (R : RectCell 1) :
    volume.real R.closedSet = R.measure := by
  rw [RectCell.closedSet_def, volume_real_closedBox_finTwo (R.lt 0).le (R.lt 1).le,
    RectCell.measure_def, Fin.prod_univ_two, RectCell.side_def, RectCell.side_def]

/-- Explicit bivariate coefficient expansion characterizing `coordPolySubmodule p` in 2D. -/
theorem mem_coordPolySubmodule_finTwo_iff {p : Fin 2 → ℕ}
    {q : EuclideanSpace ℝ (Fin 2) → ℝ} :
    q ∈ coordPolySubmodule p ↔
      ∃ C : ℕ → ℕ → ℝ, ∀ x : EuclideanSpace ℝ (Fin 2),
        q x = ∑ m ∈ Finset.range (p 0 + 1), ∑ n ∈ Finset.range (p 1 + 1),
          C m n * (x 0) ^ m * (x 1) ^ n := by
  constructor
  · intro hq
    rw [coordPolySubmodule_def] at hq
    refine Submodule.span_induction ?_ ⟨fun _ _ ↦ 0, fun _ ↦ by simp⟩ ?_ ?_ hq
    · rintro _ ⟨α, hα, rfl⟩
      refine ⟨fun m n ↦ if m = α 0 ∧ n = α 1 then 1 else 0, fun x ↦ ?_⟩
      rw [Finset.sum_eq_single (α 0), Finset.sum_eq_single (α 1)]
      · simp [monomialFun_def, Fin.prod_univ_two]
      · intro n _ hn; simp [hn]
      · exact fun hnot ↦ (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le (hα 1)))).elim
      · intro m _ hm
        refine Finset.sum_eq_zero fun n _ ↦ ?_
        simp [hm]
      · exact fun hnot ↦ (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le (hα 0)))).elim
    · rintro _ _ _ _ ⟨C₁, h₁⟩ ⟨C₂, h₂⟩
      exact ⟨fun m n ↦ C₁ m n + C₂ m n, fun x ↦ by
        simp only [Pi.add_apply, h₁ x, h₂ x, ← Finset.sum_add_distrib, add_mul]⟩
    · rintro c _ _ ⟨C, h⟩
      exact ⟨fun m n ↦ c * C m n, fun x ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, h x, Finset.mul_sum, mul_assoc]⟩
  · rintro ⟨C, hC⟩
    have hq_eq : q = ∑ m ∈ Finset.range (p 0 + 1), ∑ n ∈ Finset.range (p 1 + 1),
        C m n • monomialFun ![m, n] := by
      ext x; rw [hC x]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, monomialFun_def,
        Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_assoc]
    rw [hq_eq]
    refine Submodule.sum_mem _ fun m hm ↦ Submodule.sum_mem _ fun n hn ↦
      Submodule.smul_mem _ _ (monomialFun_mem_coordPolySubmodule fun i ↦ ?_)
    fin_cases i
    · exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    · exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)

/-- Inclusion of 2D tensor-product polynomials `coordPolySubmodule p` into total-degree polynomials
`Module.polyFunSubmodule _ (p 0 + p 1)`. -/
theorem coordPolySubmodule_finTwo_le_polyFunSubmodule (p : Fin 2 → ℕ) :
    coordPolySubmodule p ≤
      Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) (p 0 + p 1) := by
  intro q hq
  obtain ⟨C, hC⟩ := mem_coordPolySubmodule_finTwo_iff.mp hq
  rw [Module.mem_polyFunSubmodule_euclidean_iff]
  let idx : ℕ → ℕ → (Fin 2 →₀ ℕ) := fun m n ↦ Finsupp.equivFunOnFinite.symm ![m, n]
  let P : MvPolynomial (Fin 2) ℝ := ∑ m ∈ Finset.range (p 0 + 1),
    ∑ n ∈ Finset.range (p 1 + 1), MvPolynomial.monomial (idx m n) (C m n)
  refine ⟨P, Submodule.sum_mem _ fun m hm ↦ Submodule.sum_mem _ fun n hn ↦ ?_, fun x ↦ ?_⟩
  · rw [MvPolynomial.mem_restrictTotalDegree]
    refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
    have hsum : (idx m n).sum (fun _ ↦ id) = m + n := by
      rw [Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ rfl),
        Fin.sum_univ_two]; rfl
    rw [hsum]
    exact add_le_add (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
  · rw [hC x]; simp only [P, map_sum, MvPolynomial.eval_monomial]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
      Fin.prod_univ_two]
    change C m n * (x 0) ^ m * (x 1) ^ n = C m n * ((x.ofLp 0) ^ m * (x.ofLp 1) ^ n); ring

private lemma hasFDerivAt_tensorSum (k₀ k₁ : ℕ) (C : ℕ → ℕ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦
      ∑ m ∈ Finset.range (k₀ + 1), ∑ n ∈ Finset.range (k₁ + 1), C m n * (y 0) ^ m * (y 1) ^ n)
      (∑ m ∈ Finset.range (k₀ + 1), ∑ n ∈ Finset.range (k₁ + 1),
        ((C m n * ((m : ℝ) * (x 0) ^ (m - 1)) * (x 1) ^ n) •
          (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
         (C m n * (x 0) ^ m * ((n : ℝ) * (x 1) ^ (n - 1))) •
          (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))) x := by
  have hd_coord : ∀ (j : Fin 2) (r : ℕ), HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y j) ^ r)
      (((r : ℝ) * (x j) ^ (r - 1)) •
        (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) x := by
    intro j r; cases r with
    | zero => simpa using hasFDerivAt_const (1 : ℝ) x
    | succ r =>
      refine (((hasFDerivAt_id (x j)).pow (r + 1)).comp x
        (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt).congr_fderiv ?_
      ext v; simp [Nat.cast_add, mul_assoc]
  refine HasFDerivAt.fun_sum (𝕜 := ℝ) fun m _ ↦ HasFDerivAt.fun_sum (𝕜 := ℝ) fun n _ ↦ ?_
  refine (((hd_coord 0 m).const_mul (C m n)).mul (hd_coord 1 n)).congr_fderiv ?_
  ext v; simp; ring

/-- Partial differentiation along coordinate `0` maps `coordPolySubmodule p` into
`coordPolySubmodule ![p 0 - 1, p 1]`. -/
theorem partialDeriv_zero_mem_coordPolySubmodule {p : Fin 2 → ℕ}
    {q : EuclideanSpace ℝ (Fin 2) → ℝ} (hq : q ∈ coordPolySubmodule p) :
    (fun x ↦ fderiv ℝ q x (EuclideanSpace.single 0 1)) ∈
      coordPolySubmodule ![p 0 - 1, p 1] := by
  obtain ⟨C, hC⟩ := mem_coordPolySubmodule_finTwo_iff.mp hq
  have hfd : ∀ x, fderiv ℝ q x (EuclideanSpace.single 0 1) =
      ∑ m ∈ Finset.range (p 0 + 1), ∑ n ∈ Finset.range (p 1 + 1),
        C m n * ((m : ℝ) * (x 0) ^ (m - 1)) * (x 1) ^ n := fun x ↦ by
    rw [funext hC, (hasFDerivAt_tensorSum (p 0) (p 1) C x).fderiv]; simp [sum_apply]
  rw [mem_coordPolySubmodule_finTwo_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  cases hp0 : p 0 with
  | zero =>
    exact ⟨fun _ _ ↦ 0, fun x ↦ by dsimp only; rw [hfd x, hp0, Finset.sum_range_one]; simp⟩
  | succ r =>
    refine ⟨fun m n ↦ ((m + 1 : ℕ) : ℝ) * C (m + 1) n, fun x ↦ ?_⟩
    dsimp only; rw [hfd x, hp0, Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, mul_zero, Finset.sum_const_zero, add_zero,
      Nat.add_sub_cancel]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Partial differentiation along coordinate `1` maps `coordPolySubmodule p` into
`coordPolySubmodule ![p 0, p 1 - 1]`. -/
theorem partialDeriv_one_mem_coordPolySubmodule {p : Fin 2 → ℕ}
    {q : EuclideanSpace ℝ (Fin 2) → ℝ} (hq : q ∈ coordPolySubmodule p) :
    (fun x ↦ fderiv ℝ q x (EuclideanSpace.single 1 1)) ∈
      coordPolySubmodule ![p 0, p 1 - 1] := by
  obtain ⟨C, hC⟩ := mem_coordPolySubmodule_finTwo_iff.mp hq
  have hfd : ∀ x, fderiv ℝ q x (EuclideanSpace.single 1 1) =
      ∑ m ∈ Finset.range (p 0 + 1), ∑ n ∈ Finset.range (p 1 + 1),
        C m n * (x 0) ^ m * ((n : ℝ) * (x 1) ^ (n - 1)) := fun x ↦ by
    rw [funext hC, (hasFDerivAt_tensorSum (p 0) (p 1) C x).fderiv]; simp [sum_apply]
  rw [mem_coordPolySubmodule_finTwo_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  cases hp1 : p 1 with
  | zero => exact ⟨fun _ _ ↦ 0, fun x ↦ by dsimp only; rw [hfd x, hp1]; simp⟩
  | succ r =>
    refine ⟨fun m n ↦ ((n + 1 : ℕ) : ℝ) * C m (n + 1), fun x ↦ ?_⟩
    dsimp only; rw [hfd x, hp1]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.add_sub_cancel]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma eval_left_sq_le_interval_legendre {d : ℕ} {α β : ℝ} (hαβ : α < β)
    {P : Polynomial ℝ} (hP : P.natDegree ≤ d) :
    (P.eval α) ^ 2 ≤ (((d : ℝ) + 1) ^ 2 / (β - α)) * ∫ u in α..β, (P.eval u) ^ 2 := by
  let L : Polynomial ℝ := Polynomial.C α + Polynomial.C (β - α) * Polynomial.X
  let Q : Polynomial ℝ := P.comp L
  have hL_deg : L.natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans
      (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))
  have hQ_deg : Q.natDegree ≤ d :=
    Polynomial.natDegree_comp_le.trans ((Nat.mul_le_mul_left _ hL_deg).trans (by simp [hP]))
  have htr := eval_zero_sq_le_legendre_trace hQ_deg
  have hQ0 : Q.eval 0 = P.eval α := by simp [Q, L]
  have hQτ : ∀ τ : ℝ, Q.eval τ = P.eval (α + τ * (β - α)) := fun τ ↦ by
    dsimp only [Q, L]
    rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_C, Polynomial.eval_X, mul_comm]
  rw [hQ0] at htr; simp_rw [hQτ] at htr
  have hlen : (β - α) ≠ 0 := (sub_pos.mpr hαβ).ne'
  rw [Quadrature.integral_affine_pullback_eq α β (fun u ↦ (P.eval u) ^ 2)]
  set I := ∫ τ in (0 : ℝ)..1, (P.eval (α + τ * (β - α))) ^ 2
  exact htr.trans_eq (by field_simp [hlen])

private lemma eval_right_sq_le_interval_legendre {d : ℕ} {α β : ℝ} (hαβ : α < β)
    {P : Polynomial ℝ} (hP : P.natDegree ≤ d) :
    (P.eval β) ^ 2 ≤ (((d : ℝ) + 1) ^ 2 / (β - α)) * ∫ u in α..β, (P.eval u) ^ 2 := by
  let L : Polynomial ℝ := Polynomial.C β - Polynomial.X
  let Q : Polynomial ℝ := P.comp L
  have hL_deg : L.natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le)
  have hQ_deg : Q.natDegree ≤ d :=
    Polynomial.natDegree_comp_le.trans ((Nat.mul_le_mul_left _ hL_deg).trans (by simp [hP]))
  have h0 := eval_left_sq_le_interval_legendre (α := 0) (β := β - α) (sub_pos.mpr hαβ) hQ_deg
  have hQ0 : Q.eval 0 = P.eval β := by simp [Q, L]
  have hQu : ∀ u : ℝ, Q.eval u = P.eval (β - u) := fun u ↦ by simp [Q, L]
  rw [hQ0, sub_zero] at h0; simp_rw [hQu] at h0
  have hrefl : ∫ u in (0 : ℝ)..(β - α), (P.eval (β - u)) ^ 2 = ∫ u in α..β, (P.eval u) ^ 2 := by
    simpa [sub_sub_cancel] using
      intervalIntegral.integral_comp_sub_left (fun t ↦ (P.eval t) ^ 2) β (a := 0) (b := β - α)
  rwa [hrefl] at h0

private lemma exists_poly_slice_snd {p : Fin 2 → ℕ} {q : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hq : q ∈ coordPolySubmodule p) (s : ℝ) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ p 1 ∧ ∀ t : ℝ, P.eval t = q (toLp 2 ![s, t]) := by
  obtain ⟨C, hC⟩ := mem_coordPolySubmodule_finTwo_iff.mp hq
  let P : Polynomial ℝ := ∑ n ∈ Finset.range (p 1 + 1),
    (∑ m ∈ Finset.range (p 0 + 1), C m n * s ^ m) • Polynomial.X ^ n
  refine ⟨P, Polynomial.natDegree_sum_le_of_forall_le _ _ fun n hn ↦
    (Polynomial.natDegree_smul_le _ _).trans
      ((Polynomial.natDegree_X_pow_le n).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))),
    fun t ↦ ?_⟩
  rw [hC (toLp 2 ![s, t]), Finset.sum_comm]
  simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_smul, Polynomial.eval_pow,
    Polynomial.eval_X, smul_eq_mul, Finset.sum_mul]; rfl

private lemma exists_poly_slice_fst {p : Fin 2 → ℕ} {q : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hq : q ∈ coordPolySubmodule p) (t : ℝ) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ p 0 ∧ ∀ s : ℝ, P.eval s = q (toLp 2 ![s, t]) := by
  obtain ⟨C, hC⟩ := mem_coordPolySubmodule_finTwo_iff.mp hq
  let P : Polynomial ℝ := ∑ m ∈ Finset.range (p 0 + 1),
    (∑ n ∈ Finset.range (p 1 + 1), C m n * t ^ n) • Polynomial.X ^ m
  refine ⟨P, Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm ↦
    (Polynomial.natDegree_smul_le _ _).trans
      ((Polynomial.natDegree_X_pow_le m).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))),
    fun s ↦ ?_⟩
  rw [hC (toLp 2 ![s, t])]
  simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_smul, Polynomial.eval_pow,
    Polynomial.eval_X, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ by
    change C m n * t ^ n * s ^ m = C m n * s ^ m * t ^ n; ring

private lemma integral_horiz_edge_le_closedBox {p : Fin 2 → ℕ} {a b : Fin 2 → ℝ}
    (ha₀ : a 0 < b 0) (ha₁ : a 1 < b 1) {q : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hq : q ∈ coordPolySubmodule p) (y₀ : ℝ)
    (h1d : ∀ s ∈ Set.Icc (a 0) (b 0),
      (q (toLp 2 ![s, y₀])) ^ 2 ≤
        (((p 1 : ℝ) + 1) ^ 2 / (b 1 - a 1)) * ∫ t in a 1..b 1, (q (toLp 2 ![s, t])) ^ 2) :
    ∫ s in a 0..b 0, (q (toLp 2 ![s, y₀])) ^ 2 ≤
      (((p 1 : ℝ) + 1) ^ 2 * (b 0 - a 0) / ((b 0 - a 0) * (b 1 - a 1))) *
        ∫ x in closedBox a b, (q x) ^ 2 := by
  have hq2 : Continuous (fun x ↦ (q x) ^ 2) :=
    (contDiff_of_mem_coordPolySubmodule hq).continuous.pow 2
  rw [setIntegral_closedBox_finTwo_eq_iterated ha₀.le ha₁.le hq2]
  have hcont2 : Continuous (Function.uncurry fun s t : ℝ ↦ (q (toLp 2 ![s, t])) ^ 2) :=
    hq2.comp (continuous_toLp_pair continuous_fst continuous_snd)
  have hint_le := intervalIntegral.integral_mono_on ha₀.le
    ((hcont2.comp (continuous_id.prodMk continuous_const)).intervalIntegrable (a 0) (b 0))
    ((intervalIntegrable_integral_of_continuous ha₀.le ha₁.le hcont2).const_mul _) h1d
  rw [intervalIntegral.integral_const_mul] at hint_le
  have hd0 : b 0 - a 0 ≠ 0 := (sub_pos.mpr ha₀).ne'
  have hd1 : b 1 - a 1 ≠ 0 := (sub_pos.mpr ha₁).ne'
  exact hint_le.trans_eq (by field_simp [hd0, hd1])

private lemma integral_vert_edge_le_closedBox {p : Fin 2 → ℕ} {a b : Fin 2 → ℝ}
    (ha₀ : a 0 < b 0) (ha₁ : a 1 < b 1) {q : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hq : q ∈ coordPolySubmodule p) (x₀ : ℝ)
    (h1d : ∀ t ∈ Set.Icc (a 1) (b 1),
      (q (toLp 2 ![x₀, t])) ^ 2 ≤
        (((p 0 : ℝ) + 1) ^ 2 / (b 0 - a 0)) * ∫ s in a 0..b 0, (q (toLp 2 ![s, t])) ^ 2) :
    ∫ s in a 1..b 1, (q (toLp 2 ![x₀, s])) ^ 2 ≤
      (((p 0 : ℝ) + 1) ^ 2 * (b 1 - a 1) / ((b 0 - a 0) * (b 1 - a 1))) *
        ∫ x in closedBox a b, (q x) ^ 2 := by
  have hq2 : Continuous (fun x ↦ (q x) ^ 2) :=
    (contDiff_of_mem_coordPolySubmodule hq).continuous.pow 2
  have hcont2 : Continuous (Function.uncurry fun s t : ℝ ↦ (q (toLp 2 ![s, t])) ^ 2) :=
    hq2.comp (continuous_toLp_pair continuous_fst continuous_snd)
  rw [setIntegral_closedBox_finTwo_eq_iterated ha₀.le ha₁.le hq2,
    intervalIntegral_swap_of_continuous hcont2]
  have hcont2_swap : Continuous (Function.uncurry fun t s : ℝ ↦ (q (toLp 2 ![s, t])) ^ 2) :=
    hcont2.comp (continuous_snd.prodMk continuous_fst)
  have hint_le := intervalIntegral.integral_mono_on ha₁.le
    ((hcont2.comp (continuous_const.prodMk continuous_id)).intervalIntegrable (a 1) (b 1))
    ((intervalIntegrable_integral_of_continuous ha₁.le ha₀.le hcont2_swap).const_mul _) h1d
  rw [intervalIntegral.integral_const_mul] at hint_le
  have hd0 : b 0 - a 0 ≠ 0 := (sub_pos.mpr ha₀).ne'
  have hd1 : b 1 - a 1 ≠ 0 := (sub_pos.mpr ha₁).ne'
  exact hint_le.trans_eq (by field_simp [hd0, hd1])

/-- **Anisotropic sharp bottom-edge polynomial trace inequality** on `closedBox a b`:
for `q ∈ coordPolySubmodule p`, the trace along `y = a 1` is governed solely by the normal
polynomial degree `p 1`. -/
theorem integral_bottom_sq_le_coordPolySubmodule {p : Fin 2 → ℕ} {a b : Fin 2 → ℝ}
    (ha₀ : a 0 < b 0) (ha₁ : a 1 < b 1) {q : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hq : q ∈ coordPolySubmodule p) :
    ∫ s in a 0..b 0, (q (toLp 2 ![s, a 1])) ^ 2 ≤
      (((p 1 : ℝ) + 1) ^ 2 * (b 0 - a 0) / ((b 0 - a 0) * (b 1 - a 1))) *
        ∫ x in closedBox a b, (q x) ^ 2 :=
  integral_horiz_edge_le_closedBox ha₀ ha₁ hq (a 1) fun s _ ↦ by
    obtain ⟨P, hP_deg, hP_eval⟩ := exists_poly_slice_snd hq s
    simpa only [hP_eval] using eval_left_sq_le_interval_legendre ha₁ hP_deg

/-- **Anisotropic sharp top-edge polynomial trace inequality** on `closedBox a b`:
for `q ∈ coordPolySubmodule p`, the trace along `y = b 1` is governed by `p 1`. -/
theorem integral_top_sq_le_coordPolySubmodule {p : Fin 2 → ℕ} {a b : Fin 2 → ℝ}
    (ha₀ : a 0 < b 0) (ha₁ : a 1 < b 1) {q : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hq : q ∈ coordPolySubmodule p) :
    ∫ s in a 0..b 0, (q (toLp 2 ![s, b 1])) ^ 2 ≤
      (((p 1 : ℝ) + 1) ^ 2 * (b 0 - a 0) / ((b 0 - a 0) * (b 1 - a 1))) *
        ∫ x in closedBox a b, (q x) ^ 2 :=
  integral_horiz_edge_le_closedBox ha₀ ha₁ hq (b 1) fun s _ ↦ by
    obtain ⟨P, hP_deg, hP_eval⟩ := exists_poly_slice_snd hq s
    simpa only [hP_eval] using eval_right_sq_le_interval_legendre ha₁ hP_deg

/-- **Anisotropic sharp left-edge polynomial trace inequality** on `closedBox a b`:
for `q ∈ coordPolySubmodule p`, the trace along `x = a 0` is governed solely by the normal
polynomial degree `p 0`. -/
theorem integral_left_sq_le_coordPolySubmodule {p : Fin 2 → ℕ} {a b : Fin 2 → ℝ}
    (ha₀ : a 0 < b 0) (ha₁ : a 1 < b 1) {q : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hq : q ∈ coordPolySubmodule p) :
    ∫ s in a 1..b 1, (q (toLp 2 ![a 0, s])) ^ 2 ≤
      (((p 0 : ℝ) + 1) ^ 2 * (b 1 - a 1) / ((b 0 - a 0) * (b 1 - a 1))) *
        ∫ x in closedBox a b, (q x) ^ 2 :=
  integral_vert_edge_le_closedBox ha₀ ha₁ hq (a 0) fun t _ ↦ by
    obtain ⟨P, hP_deg, hP_eval⟩ := exists_poly_slice_fst hq t
    simpa only [hP_eval] using eval_left_sq_le_interval_legendre ha₀ hP_deg

/-- **Anisotropic sharp right-edge polynomial trace inequality** on `closedBox a b`:
for `q ∈ coordPolySubmodule p`, the trace along `x = b 0` is governed by `p 0`. -/
theorem integral_right_sq_le_coordPolySubmodule {p : Fin 2 → ℕ} {a b : Fin 2 → ℝ}
    (ha₀ : a 0 < b 0) (ha₁ : a 1 < b 1) {q : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hq : q ∈ coordPolySubmodule p) :
    ∫ s in a 1..b 1, (q (toLp 2 ![b 0, s])) ^ 2 ≤
      (((p 0 : ℝ) + 1) ^ 2 * (b 1 - a 1) / ((b 0 - a 0) * (b 1 - a 1))) *
        ∫ x in closedBox a b, (q x) ^ 2 :=
  integral_vert_edge_le_closedBox ha₀ ha₁ hq (b 0) fun t _ ↦ by
    obtain ⟨P, hP_deg, hP_eval⟩ := exists_poly_slice_fst hq t
    simpa only [hP_eval] using eval_right_sq_le_interval_legendre ha₀ hP_deg

/-- **Exact sharpness attainment of the rectangular polynomial trace constant** on every
nondegenerate 2D box `closedBox a b` and degree `k : ℕ`. -/
theorem exists_coordPolySubmodule_bottom_trace_eq {a b : Fin 2 → ℝ}
    (ha₀ : a 0 < b 0) (ha₁ : a 1 < b 1) (k : ℕ) :
    ∃ q ∈ coordPolySubmodule (fun _ : Fin 2 ↦ k),
      0 < (∫ x in closedBox a b, (q x) ^ 2) ∧
      ∫ s in a 0..b 0, (q (toLp 2 ![s, a 1])) ^ 2 =
        (((k : ℝ) + 1) ^ 2 * (b 0 - a 0) / ((b 0 - a 0) * (b 1 - a 1))) *
          ∫ x in closedBox a b, (q x) ^ 2 := by
  obtain ⟨P, hP_deg, hP_pos, hP_eq⟩ := exists_poly_eval_zero_sq_eq_legendre_trace k
  let L : Polynomial ℝ :=
    Polynomial.C (-(a 1 / (b 1 - a 1))) + Polynomial.C ((b 1 - a 1)⁻¹) * Polynomial.X
  let Q : Polynomial ℝ := P.comp L
  have hL_deg : L.natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans
      (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))
  have hQ_deg : Q.natDegree ≤ k :=
    Polynomial.natDegree_comp_le.trans ((Nat.mul_le_mul_left _ hL_deg).trans (by simp [hP_deg]))
  let q : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ Q.eval (x 1)
  have hq_mem : q ∈ coordPolySubmodule (fun _ : Fin 2 ↦ k) := by
    rw [mem_coordPolySubmodule_finTwo_iff]
    refine ⟨fun m n ↦ if m = 0 then Q.coeff n else 0, fun x ↦ ?_⟩
    rw [Finset.sum_eq_single 0]
    · simp only [↓reduceIte, pow_zero, mul_one]
      have hsum_Q := Polynomial.as_sum_range' Q (k + 1) (Nat.lt_succ_of_le hQ_deg)
      dsimp only [q]; conv_lhs => rw [hsum_Q]
      simp [Polynomial.eval_finsetSum]
    · intro m _ hm0; simp [hm0]
    · simp
  have hd1 : 0 < b 1 - a 1 := sub_pos.mpr ha₁
  have hQt : ∀ τ : ℝ, Q.eval (a 1 + τ * (b 1 - a 1)) = P.eval τ := fun τ ↦ by
    dsimp only [Q, L]
    rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_C, Polynomial.eval_X]
    congr 1; field_simp [hd1.ne']; ring
  have hbot : ∫ s in a 0..b 0, (q (toLp 2 ![s, a 1])) ^ 2 = (b 0 - a 0) * (P.eval 0) ^ 2 := by
    have hconst : ∀ s : ℝ, (q (toLp 2 ![s, a 1])) ^ 2 = (P.eval 0) ^ 2 := fun s ↦ by
      change (Q.eval (a 1)) ^ 2 = (P.eval 0) ^ 2; rw [← hQt 0]; simp
    simp_rw [hconst]; simp
  have hq2 : Continuous (fun x ↦ (q x) ^ 2) :=
    (contDiff_of_mem_coordPolySubmodule hq_mem).continuous.pow 2
  have hbulk : ∫ x in closedBox a b, (q x) ^ 2 =
      ((b 0 - a 0) * (b 1 - a 1)) * ∫ τ in (0 : ℝ)..1, (P.eval τ) ^ 2 := by
    rw [setIntegral_closedBox_finTwo_eq_iterated ha₀.le ha₁.le hq2]
    have hinner : ∀ s : ℝ, ∫ t in a 1..b 1, (q (toLp 2 ![s, t])) ^ 2 =
        (b 1 - a 1) * ∫ τ in (0 : ℝ)..1, (P.eval τ) ^ 2 := fun s ↦ by
      change ∫ t in a 1..b 1, (Q.eval t) ^ 2 = _
      rw [Quadrature.integral_affine_pullback_eq (a 1) (b 1) (fun t ↦ (Q.eval t) ^ 2)]
      simp_rw [hQt]
    simp_rw [hinner]; simp; ring
  have harea_pos : 0 < (b 0 - a 0) * (b 1 - a 1) := by nlinarith [sub_pos.mpr ha₀]
  refine ⟨q, hq_mem, by rw [hbulk]; exact mul_pos harea_pos hP_pos, ?_⟩
  rw [hbot, hbulk, hP_eq]; field_simp [harea_pos.ne']

end PlanarRectangleTrace

end PaperLib.FiniteElement

end
