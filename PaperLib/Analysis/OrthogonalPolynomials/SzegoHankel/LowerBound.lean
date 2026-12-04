module

public import PaperLib.Analysis.OrthogonalPolynomials.SzegoHankel.Weight

import PaperLib.Analysis.Polynomial.Norm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Integral

/-!
# Szegő's Geometric Lower Bound and Hankel Moment Conditioning

This module establishes Szegő's quantitative geometric lower bound for real and complex Hankel
moment forms of weights satisfying `MeasureTheory.IsSzegoWeightOn` on a nondegenerate compact
subinterval `[α, β] ⊆ [a, b]`, together with strict positive definiteness, linear-system
invertibility, explicit Chebyshev logarithmic integrals, and sharpness/localization witnesses:

1. **Joukowsky unit-circle lifting and Mahler-measure lower bounds**:
   lifting a real polynomial `P₁` of degree at most `n` on `[-1, 1]` to the complex polynomial
   `z ↦ z ^ n * P₁((z + z⁻¹) / 2)` on the unit circle, bounding `P.l2Norm` via Mignotte's
   coefficient bound on the ellipse image of `‖w‖ = 3 / 4`, and applying Jensen's inequality for
   `Real.exp` to relate the Mahler measure to the weighted $L^2(h)$ norm.
2. **Geometric lower bounds, positive definiteness, and inverse conditioning**
   (`MeasureTheory.exists_szego_hankel_lower_bound_real`,
   `MeasureTheory.exists_szego_hankel_lower_bound`,
   `MeasureTheory.exists_pow_le_integral_norm_sq_of_isSzegoWeightOn`,
   `MeasureTheory.posDef_momentHankelMatrixReal`, `MeasureTheory.posDef_momentHankelMatrix`,
   `MeasureTheory.isUnit_det_momentHankelMatrix`,
   `MeasureTheory.exists_unique_momentHankelMatrix_mulVec_eq`,
   `MeasureTheory.sum_norm_sq_le_of_momentHankelMatrix_mulVec_eq`,
   `MeasureTheory.exists_szego_hankel_inv_norm_sq_bound`,
   `MeasureTheory.exists_pow_inv_le_of_momentHankelMatrix_mulVec_eq`).
3. **Chebyshev logarithmic integrals and positive/negative witnesses**
   (`MeasureTheory.isSzegoWeightOn_const`, `MeasureTheory.integral_Ioo_log_div_sqrt`,
   `MeasureTheory.integral_Ioo_log_div_sqrt_neg_one_one`,
   `MeasureTheory.integral_Ioo_log_half_div_sqrt_neg_one_one`,
   `MeasureTheory.not_isSzegoWeightOn_zero`,
   `MeasureTheory.not_posDef_momentHankelMatrixReal_zero`,
   `MeasureTheory.not_isSzegoWeightOn_neg_one_one_indicator_Icc_zero_one`,
   `MeasureTheory.isSzegoWeightOn_zero_one_indicator_Icc_zero_one`,
   `MeasureTheory.posDef_momentHankelMatrix_neg_one_one_indicator_Icc_zero_one`).
-/

@[expose] public section

noncomputable section

open scoped Polynomial Real ENNReal ComplexOrder Matrix

namespace MeasureTheory

/-! ### 1. Joukowsky Unit-Circle Lifting and Mahler-Measure Estimates -/

private def joukowskyLift (n : ℕ) (P₁ : ℝ[X]) : ℂ[X] :=
  ∑ m ∈ Finset.range (n + 1),
    Polynomial.C ((P₁.coeff m : ℂ) * (2 : ℂ)⁻¹ ^ m) *
      Polynomial.X ^ (n - m) * (Polynomial.X ^ 2 + 1) ^ m

private lemma eval_joukowskyLift {n : ℕ} {P₁ : ℝ[X]} (hdeg : P₁.natDegree ≤ n) {z : ℂ}
    (hz : z ≠ 0) :
    (joukowskyLift n P₁).eval z =
      z ^ n * (P₁.map Complex.ofRealHom).eval ((z + z⁻¹) / 2) := by
  rw [joukowskyLift, Polynomial.eval_finsetSum,
    Polynomial.eval_eq_sum_range' (lt_of_le_of_lt
      (P₁.natDegree_map_le.trans hdeg) (Nat.lt_succ_self n)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.coeff_map, Complex.ofRealHom_eq_coe]
  have hz2 : z ^ 2 + 1 = z * (z + z⁻¹) := by
    rw [mul_add, mul_inv_cancel₀ hz, sq]
  have hzn : z ^ n = z ^ (n - m) * z ^ m := by
    rw [← pow_add, Nat.sub_add_cancel hmn]
  rw [hz2, mul_pow, hzn, div_eq_mul_inv, mul_pow]
  ring

private lemma natDegree_joukowskyLift_le (n : ℕ) (P₁ : ℝ[X]) :
    (joukowskyLift n P₁).natDegree ≤ 2 * n := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm ↦ ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have h1 : (Polynomial.C ((P₁.coeff m : ℂ) * (2 : ℂ)⁻¹ ^ m) *
      Polynomial.X ^ (n - m)).natDegree ≤ n - m :=
    Polynomial.natDegree_C_mul_X_pow_le _ _
  have hd : (Polynomial.X ^ 2 + 1 : ℂ[X]).natDegree ≤ 2 :=
    (Polynomial.natDegree_add_le _ _).trans (by simp)
  have h2 : ((Polynomial.X ^ 2 + 1 : ℂ[X]) ^ m).natDegree ≤ m * 2 :=
    Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left m hd)
  exact Polynomial.natDegree_mul_le.trans (by omega)

private lemma eval_map_ofReal (P₁ : ℝ[X]) (x : ℝ) :
    (P₁.map Complex.ofRealHom).eval (x : ℂ) = ((Polynomial.eval x P₁ : ℝ) : ℂ) := by
  induction P₁ using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a => simp

private lemma joukowskyLift_ne_zero {n : ℕ} {P₁ : ℝ[X]} (hdeg : P₁.natDegree ≤ n) (hP₁ : P₁ ≠ 0) :
    joukowskyLift n P₁ ≠ 0 := by
  intro hQ
  apply hP₁
  refine P₁.eq_zero_of_infinite_isRoot ?_
  refine (Set.Icc_infinite (by norm_num : (-1 : ℝ) < 1)).mono fun y hy ↦ ?_
  set θ := Real.arccos y
  have hz : Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have hev := eval_joukowskyLift hdeg hz
  rw [hQ, Polynomial.eval_zero] at hev
  have hcos : (Complex.exp ((θ : ℂ) * Complex.I) + (Complex.exp ((θ : ℂ) * Complex.I))⁻¹) / 2 =
      (y : ℂ) := by
    rw [← Complex.exp_neg, ← neg_mul, ← Complex.cos, ← Complex.ofReal_cos,
      Real.cos_arccos hy.1 hy.2]
  rw [hcos, eval_map_ofReal, eq_comm, mul_eq_zero, pow_eq_zero_iff', Complex.ofReal_eq_zero] at hev
  rcases hev with ⟨h0, -⟩ | hy0
  · exact absurd h0 hz
  · exact hy0

private lemma norm_eval_sinMulJoukowskyLift (n : ℕ) {P₁ : ℝ[X]} (hdeg : P₁.natDegree ≤ n)
    (θ : ℝ) :
    ‖((Polynomial.X ^ 2 - 1 : ℂ[X]) * joukowskyLift n P₁).eval (circleMap 0 1 θ)‖ =
      2 * |Real.sin θ| * |P₁.eval (Real.cos θ)| := by
  set z : ℂ := circleMap 0 1 θ
  have hz_eq : z = Complex.exp ((θ : ℂ) * Complex.I) := by simp [z, circleMap]
  have hz_norm : ‖z‖ = 1 := by simp [z]
  have hz_ne : z ≠ 0 := by simp [hz_eq, Complex.exp_ne_zero]
  have hcos : (z + z⁻¹) / 2 = (Real.cos θ : ℂ) := by
    rw [hz_eq, ← Complex.exp_neg, ← neg_mul, ← Complex.cos, ← Complex.ofReal_cos]
  have hsin : z ^ 2 - 1 = z * (2 * Complex.I * (Real.sin θ : ℂ)) := by
    have hdiff : z - z⁻¹ = 2 * Complex.I * (Real.sin θ : ℂ) := by
      rw [hz_eq, ← Complex.exp_neg, ← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I,
        Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
    calc
      z ^ 2 - 1 = z * (z - z⁻¹) := by rw [mul_sub, mul_inv_cancel₀ hz_ne, sq]
      _ = z * (2 * Complex.I * (Real.sin θ : ℂ)) := by rw [hdiff]
  rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one, eval_joukowskyLift hdeg hz_ne, hcos, eval_map_ofReal, norm_mul, hsin,
    norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, hz_norm]
  simp [-Complex.ofReal_sin, Complex.norm_real, Real.norm_eq_abs, mul_assoc]

private lemma norm_eval_le_pow_mul_mahlerMeasure_joukowskyLift {n : ℕ} {P₁ : ℝ[X]}
    (hdeg : P₁.natDegree ≤ n) {w : ℂ} (hw : ‖w‖ = 3 / 4) :
    ‖(P₁.map Complex.ofRealHom).eval w‖ ≤ 18 ^ n * (joukowskyLift n P₁).mahlerMeasure := by
  obtain ⟨u, hu⟩ := IsAlgClosed.isSquare (w ^ 2 - 1)
  have hu2 : u ^ 2 = w ^ 2 - 1 := by rw [sq, ← hu]
  set z : ℂ := w + u
  have hzz' : z * (w - u) = 1 := by
    dsimp [z]
    calc
      (w + u) * (w - u) = w ^ 2 - u ^ 2 := by ring
      _ = 1 := by rw [hu2]; ring
  have hz_ne : z ≠ 0 := left_ne_zero_of_mul_eq_one hzz'
  have hz_inv : z⁻¹ = w - u := inv_eq_of_mul_eq_one_right hzz'
  have hzw : (z + z⁻¹) / 2 = w := by rw [hz_inv]; dsimp [z]; ring
  have hu_norm : ‖u‖ ≤ 5 / 4 := by
    have hsq : ‖u‖ ^ 2 ≤ (5 / 4 : ℝ) ^ 2 := by
      calc
        ‖u‖ ^ 2 = ‖u ^ 2‖ := (norm_pow u 2).symm
        _ = ‖w ^ 2 - 1‖ := by rw [hu2]
        _ ≤ ‖w ^ 2‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = (5 / 4 : ℝ) ^ 2 := by rw [norm_pow, hw, norm_one]; norm_num
    nlinarith [norm_nonneg u]
  have hz_le : ‖z‖ ≤ 2 :=
    (norm_add_le w u).trans (by linarith [hw])
  have hzi_le : ‖z⁻¹‖ ≤ 2 := by
    rw [hz_inv]
    exact (norm_sub_le w u).trans (by linarith [hw])
  set Q := joukowskyLift n P₁
  have hQm : 0 ≤ Q.mahlerMeasure := Q.mahlerMeasure_nonneg
  have hQ_eval : ‖Q.eval z‖ ≤ 3 ^ (2 * n) * Q.mahlerMeasure := by
    rw [Polynomial.eval_eq_sum_range]
    calc
      ‖∑ k ∈ Finset.range (Q.natDegree + 1), Q.coeff k * z ^ k‖
          ≤ ∑ k ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff k‖ * ‖z‖ ^ k :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ by rw [norm_mul, norm_pow])
      _ ≤ ∑ k ∈ Finset.range (Q.natDegree + 1),
            ((Q.natDegree.choose k : ℝ) * Q.mahlerMeasure) * 2 ^ k := by
        refine Finset.sum_le_sum fun k _ ↦ mul_le_mul (Q.norm_coeff_le_choose_mul_mahlerMeasure k)
          (pow_le_pow_left₀ (norm_nonneg z) hz_le k) (by positivity)
          (mul_nonneg (Nat.cast_nonneg _) hQm)
      _ = (∑ k ∈ Finset.range (Q.natDegree + 1),
            (2 : ℝ) ^ k * 1 ^ (Q.natDegree - k) * Q.natDegree.choose k) * Q.mahlerMeasure := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm, mul_left_comm]
      _ = (3 : ℝ) ^ Q.natDegree * Q.mahlerMeasure := by
        rw [← add_pow (2 : ℝ) 1 Q.natDegree]
        norm_num
      _ ≤ 3 ^ (2 * n) * Q.mahlerMeasure :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num) (natDegree_joukowskyLift_le n P₁)) hQm
  have heq := eval_joukowskyLift hdeg hz_ne
  rw [hzw] at heq
  have hP1w : (P₁.map Complex.ofRealHom).eval w = z⁻¹ ^ n * Q.eval z := by
    rw [heq, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hz_ne, one_pow, one_mul]
  calc
    ‖(P₁.map Complex.ofRealHom).eval w‖ = ‖z⁻¹‖ ^ n * ‖Q.eval z‖ := by
      rw [hP1w, norm_mul, norm_pow]
    _ ≤ 2 ^ n * (3 ^ (2 * n) * Q.mahlerMeasure) :=
      mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hzi_le n) hQ_eval
        (norm_nonneg _) (by positivity)
    _ = 18 ^ n * Q.mahlerMeasure := by rw [pow_mul]; norm_num; rw [← mul_assoc, ← mul_pow]; norm_num

private lemma coeff_bound_of_mahlerMeasure_joukowskyLift {n : ℕ} {P₁ : ℝ[X]}
    (hdeg : P₁.natDegree ≤ n) :
    P₁.l1Norm ≤ 48 ^ n * (joukowskyLift n P₁).mahlerMeasure := by
  set Q := joukowskyLift n P₁
  have hQm : 0 ≤ Q.mahlerMeasure := Q.mahlerMeasure_nonneg
  set P₂ : ℂ[X] := (P₁.map Complex.ofRealHom).comp (Polynomial.C (3 / 4 : ℂ) * Polynomial.X)
  have hP₂_sup : P₂.circleSupNorm ≤ 18 ^ n * Q.mahlerMeasure := by
    refine Polynomial.circleSupNorm_le_iff.mpr fun ζ hζ ↦ ?_
    have hw : ‖(3 / 4 : ℂ) * ζ‖ = 3 / 4 := by rw [norm_mul, hζ, mul_one]; norm_num
    simpa [P₂, Polynomial.eval_comp] using norm_eval_le_pow_mul_mahlerMeasure_joukowskyLift hdeg hw
  have hcoeff : ∀ m ≤ n, ‖P₁.coeff m‖ ≤ 24 ^ n * Q.mahlerMeasure := fun m hm ↦ by
    have hcm : P₂.coeff m = (P₁.coeff m : ℂ) * (3 / 4 : ℂ) ^ m := by
      simp only [P₂, Polynomial.comp_eq_sum_left, Polynomial.sum_def, Polynomial.finsetSum_coeff]
      simp_rw [mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul,
        Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial_apply]
      rw [Finset.sum_ite_eq']
      split_ifs with hmem
      · simp
      · rw [Polynomial.mem_support_iff, not_not, Polynomial.coeff_map,
          Complex.ofRealHom_eq_coe, Complex.ofReal_eq_zero] at hmem; simp [hmem]
    have hnm : ‖P₂.coeff m‖ ≤ 18 ^ n * Q.mahlerMeasure :=
      (P₂.norm_coeff_le_circleSupNorm m).trans hP₂_sup
    rw [hcm, norm_mul, norm_pow, Complex.norm_real, show ‖(3 / 4 : ℂ)‖ = 3 / 4 by norm_num] at hnm
    have h43 : ‖P₁.coeff m‖ ≤ (4 / 3 : ℝ) ^ m * (18 ^ n * Q.mahlerMeasure) := by
      calc
        ‖P₁.coeff m‖ = (4 / 3 : ℝ) ^ m * (‖P₁.coeff m‖ * (3 / 4 : ℝ) ^ m) := by
          rw [mul_comm ‖_‖, ← mul_assoc, ← mul_pow]; norm_num
        _ ≤ (4 / 3 : ℝ) ^ m * (18 ^ n * Q.mahlerMeasure) :=
          mul_le_mul_of_nonneg_left hnm (by positivity)
    calc
      ‖P₁.coeff m‖ ≤ (4 / 3 : ℝ) ^ n * (18 ^ n * Q.mahlerMeasure) :=
        h43.trans <| mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num) hm) (mul_nonneg (by positivity) hQm)
      _ = 24 ^ n * Q.mahlerMeasure := by rw [← mul_assoc, ← mul_pow]; norm_num
  have hsupp : P₁.support ⊆ Finset.range (n + 1) := fun m hm ↦
    Finset.mem_range.mpr
      (Nat.lt_succ_iff.mpr ((Polynomial.le_natDegree_of_mem_supp m hm).trans hdeg))
  rw [P₁.l1Norm_eq_sum_of_support_subset hsupp]
  have hn2 : ((n + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast Nat.succ_le_of_lt Nat.lt_two_pow_self
  calc
    ∑ m ∈ Finset.range (n + 1), ‖P₁.coeff m‖
        ≤ ∑ _m ∈ Finset.range (n + 1), 24 ^ n * Q.mahlerMeasure :=
      Finset.sum_le_sum fun m hm ↦ hcoeff m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
    _ = ((n + 1 : ℕ) : ℝ) * (24 ^ n * Q.mahlerMeasure) := by simp
    _ ≤ (2 : ℝ) ^ n * (24 ^ n * Q.mahlerMeasure) :=
      mul_le_mul_of_nonneg_right hn2 (mul_nonneg (by positivity) hQm)
    _ = 48 ^ n * Q.mahlerMeasure := by rw [← mul_assoc, ← mul_pow]; norm_num

private lemma X_sq_sub_one_ne_zero : (Polynomial.X ^ 2 - 1 : ℂ[X]) ≠ 0 := by
  rw [← Polynomial.C_1]
  exact Polynomial.X_pow_sub_C_ne_zero (by norm_num) (1 : ℂ)

private lemma log_mahlerMeasure_sinMulJoukowskyLift {n : ℕ} {P₁ : ℝ[X]}
    (hdeg : P₁.natDegree ≤ n) (hP₁ : P₁ ≠ 0) :
    Real.log (joukowskyLift n P₁).mahlerMeasure =
      Real.pi⁻¹ * ∫ θ in Set.Ioo 0 Real.pi,
        Real.log ‖((Polynomial.X ^ 2 - 1 : ℂ[X]) * joukowskyLift n P₁).eval (circleMap 0 1 θ)‖ := by
  set Q := joukowskyLift n P₁
  set S : ℂ[X] := (Polynomial.X ^ 2 - 1) * Q
  have hQ_ne : Q ≠ 0 := joukowskyLift_ne_zero hdeg hP₁
  have hS_ne : S ≠ 0 := mul_ne_zero X_sq_sub_one_ne_zero hQ_ne
  have hX2_mm : (Polynomial.X ^ 2 - 1 : ℂ[X]).mahlerMeasure = 1 := by
    have hfac : (Polynomial.X ^ 2 - 1 : ℂ[X]) =
        (Polynomial.X - Polynomial.C 1) * (Polynomial.X + Polynomial.C 1) := by
      rw [Polynomial.C_1]
      ring
    rw [hfac, Polynomial.mahlerMeasure_mul, Polynomial.mahlerMeasure_X_sub_C,
      Polynomial.mahlerMeasure_X_add_C]
    simp
  have hSQ_mm : S.mahlerMeasure = Q.mahlerMeasure := by
    rw [Polynomial.mahlerMeasure_mul, hX2_mm, one_mul]
  set φ : ℝ → ℝ := fun θ ↦ Real.log ‖S.eval (circleMap 0 1 θ)‖
  have hφ_symm : ∀ θ : ℝ, φ (2 * Real.pi - θ) = φ θ := fun θ ↦ by
    dsimp [φ, S, Q]
    rw [norm_eval_sinMulJoukowskyLift n hdeg, norm_eval_sinMulJoukowskyLift n hdeg,
      Real.sin_two_pi_sub, abs_neg, Real.cos_two_pi_sub]
  have hφ_int : IntervalIntegrable φ volume 0 (2 * Real.pi) := S.intervalIntegrable_mahlerMeasure
  have hφ_0π : IntervalIntegrable φ volume 0 Real.pi := by
    refine hφ_int.mono_set ?_
    rw [Set.uIcc_of_le Real.pi_pos.le, Set.uIcc_of_le (by positivity)]
    exact Set.Icc_subset_Icc_right (by linarith [Real.pi_pos])
  have hφ_π2π : IntervalIntegrable φ volume Real.pi (2 * Real.pi) := by
    refine hφ_int.mono_set ?_
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos]), Set.uIcc_of_le (by positivity)]
    exact Set.Icc_subset_Icc_left Real.pi_pos.le
  have hsplit : ∫ θ in (0)..(2 * Real.pi), φ θ = 2 * ∫ θ in (0)..Real.pi, φ θ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hφ_0π hφ_π2π]
    have hcomp := intervalIntegral.integral_comp_sub_left φ (2 * Real.pi) (a := 0) (b := Real.pi)
    simp only [sub_zero, show 2 * Real.pi - Real.pi = Real.pi by ring, hφ_symm] at hcomp
    linarith
  rw [← hSQ_mm, S.mahlerMeasure_def_of_ne_zero hS_ne, Real.log_exp]
  change (2 * Real.pi)⁻¹ * ∫ θ in (0)..(2 * Real.pi), φ θ =
    Real.pi⁻¹ * ∫ θ in Set.Ioo 0 Real.pi, φ θ
  rw [hsplit, intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo]
  field_simp [Real.pi_pos.ne']

private lemma mahlerMeasure_sq_mul_exp_le_integral_sinMulJoukowskyLift {α β : ℝ} {h : ℝ → ℝ}
    (hsz : IsSzegoWeightOn α β h) {n : ℕ} {P₁ : ℝ[X]}
    (hP₁_deg : P₁.natDegree ≤ n) (hP₁_ne : P₁ ≠ 0) :
    IntegrableOn
        (fun θ ↦ ‖((Polynomial.X ^ 2 - 1 : ℂ[X]) * joukowskyLift n P₁).eval (circleMap 0 1 θ)‖ ^ 2 *
          h (kOfTheta α β θ))
        (Set.Ioo 0 Real.pi) volume ∧
      (joukowskyLift n P₁).mahlerMeasure ^ 2 *
          Real.exp (Real.pi⁻¹ *
            ∫ k in Set.Ioo α β, Real.log (h k) / Real.sqrt ((β - k) * (k - α))) ≤
        Real.pi⁻¹ * ∫ θ in Set.Ioo 0 Real.pi,
          ‖((Polynomial.X ^ 2 - 1 : ℂ[X]) * joukowskyLift n P₁).eval (circleMap 0 1 θ)‖ ^ 2 *
            h (kOfTheta α β θ) := by
  have hαβ : α < β := hsz.lt
  have hδ : 0 < (β - α) / 2 := by linarith
  have hQ_ne : joukowskyLift n P₁ ≠ 0 := joukowskyLift_ne_zero hP₁_deg hP₁_ne
  set S : ℂ[X] := (Polynomial.X ^ 2 - 1) * joukowskyLift n P₁
  have hS_ne : S ≠ 0 := mul_ne_zero X_sq_sub_one_ne_zero hQ_ne
  let φS : ℝ → ℝ := fun θ ↦ Real.log ‖S.eval (circleMap 0 1 θ)‖
  let φh : ℝ → ℝ := fun θ ↦ Real.log (h (kOfTheta α β θ))
  let ψ : ℝ → ℝ := fun θ ↦ 2 * φS θ + φh θ
  have hφS_int : IntegrableOn φS (Set.Ioo 0 Real.pi) volume := by
    have hi : IntervalIntegrable φS volume 0 Real.pi := by
      refine S.intervalIntegrable_mahlerMeasure.mono_set ?_
      rw [Set.uIcc_of_le Real.pi_pos.le, Set.uIcc_of_le (by positivity)]
      exact Set.Icc_subset_Icc_right (by linarith [Real.pi_pos])
    rw [intervalIntegrable_iff, Set.uIoc_of_le Real.pi_pos.le] at hi
    exact hi.mono_set Set.Ioo_subset_Ioc_self
  have hφh_int : IntegrableOn φh (Set.Ioo 0 Real.pi) volume :=
    (integrableOn_div_sqrt_iff_comp_kOfTheta hαβ (fun k ↦ Real.log (h k))).mp
      hsz.integrableOn_log_div_sqrt
  have hψ_int : IntegrableOn ψ (Set.Ioo 0 Real.pi) volume := (hφS_int.const_mul 2).add hφh_int
  have hS_pos_ae : ∀ᵐ θ ∂volume.restrict (Set.Ioo 0 Real.pi), 0 < ‖S.eval (circleMap 0 1 θ)‖ := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    refine Set.Finite.measure_zero ?_ _
    simp only [norm_pos_iff, ne_eq, Set.compl_def, Set.mem_ofPred_eq, Classical.not_imp,
      Decidable.not_not]
    refine Set.Finite.of_finite_image (f := circleMap 0 1) (S.roots.finite_toSet.subset ?_) ?_
    · rintro z ⟨θ, ⟨_, hev⟩, rfl⟩
      exact (Polynomial.mem_roots hS_ne).mpr hev
    · have habs : |(0 : ℝ) - 2 * Real.pi| ≤ 2 * Real.pi := by
        rw [zero_sub, abs_neg, abs_of_pos (by positivity)]
      refine (injOn_circleMap_of_abs_sub_le one_ne_zero habs).mono fun θ hθ ↦ ?_
      rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      exact ⟨hθ.1.1, hθ.1.2.le.trans (by linarith [Real.pi_pos])⟩
  have hh_pos_ae : ∀ᵐ θ ∂volume.restrict (Set.Ioo 0 Real.pi), 0 < h (kOfTheta α β θ) :=
    ae_comp_kOfTheta_of_ae_Ioo hαβ hsz.ae_pos
  have hexp_ae : (fun θ ↦ Real.exp (ψ θ)) =ᵐ[volume.restrict (Set.Ioo 0 Real.pi)]
      fun θ ↦ ‖S.eval (circleMap 0 1 θ)‖ ^ 2 * h (kOfTheta α β θ) := by
    filter_upwards [hS_pos_ae, hh_pos_ae] with θ hS0 hh0
    simp only [ψ, φS, φh, Real.exp_add, Real.exp_log hh0]
    congr 1
    rw [show (2 : ℝ) * Real.log ‖S.eval (circleMap 0 1 θ)‖ =
      ((2 : ℕ) : ℝ) * Real.log ‖S.eval (circleMap 0 1 θ)‖ by norm_num,
      ← Real.log_pow, Real.exp_log (pow_pos hS0 2)]
  have hh_θ_int : IntegrableOn (fun θ ↦ (β - α) / 2 * Real.sin θ * h (kOfTheta α β θ))
      (Set.Ioo 0 Real.pi) volume := by
    have := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      (fun _ _ ↦ hasDerivWithinAt_kOfTheta α β) (injOn_kOfTheta hαβ) h).mp
      (image_kOfTheta_Ioo hαβ ▸ hsz.integrableOn.mono_set Set.Ioo_subset_Icc_self)
    refine this.congr_fun (fun θ hθ ↦ ?_) measurableSet_Ioo
    have hpos : 0 < (β - α) / 2 * Real.sin θ := mul_pos hδ (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)
    dsimp only; rw [abs_neg, abs_of_pos hpos, smul_eq_mul]
  have hRHS_int : IntegrableOn (fun θ ↦ ‖S.eval (circleMap 0 1 θ)‖ ^ 2 * h (kOfTheta α β θ))
      (Set.Ioo 0 Real.pi) volume := by
    let g_cont : ℝ → ℝ := fun θ ↦ 4 / ((β - α) / 2) * Real.sin θ * P₁.eval (Real.cos θ) ^ 2
    have hg_cont : Continuous g_cont :=
      (continuous_const.mul Real.continuous_sin).mul
        ((P₁.continuous.comp Real.continuous_cos).pow 2)
    rcases isCompact_Icc.bddAbove_image (K := Set.Icc 0 Real.pi) hg_cont.norm.continuousOn with
      ⟨B, hB⟩
    have hprod : IntegrableOn
        (fun θ ↦ g_cont θ * ((β - α) / 2 * Real.sin θ * h (kOfTheta α β θ)))
        (Set.Ioo 0 Real.pi) volume := by
      refine hh_θ_int.bdd_mul hg_cont.aestronglyMeasurable (c := max B 0) ?_
      rw [ae_restrict_iff' measurableSet_Ioo]
      exact Filter.Eventually.of_forall fun θ hθ ↦
        (hB ⟨θ, ⟨hθ.1.le, hθ.2.le⟩, rfl⟩).trans (le_max_left B 0)
    refine hprod.congr_fun (fun θ _ ↦ ?_) measurableSet_Ioo
    dsimp [g_cont, S]
    rw [norm_eval_sinMulJoukowskyLift n hP₁_deg, mul_pow, mul_pow, sq_abs, sq_abs]
    field_simp [hδ.ne']; ring
  have hjensen := convexOn_exp.map_set_average_le Real.continuous_exp.continuousOn isClosed_univ
    (by simp [Real.pi_pos]) (by simp) (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _) hψ_int
    (hRHS_int.congr_fun_ae hexp_ae.symm)
  have havg_eq : ∀ f : ℝ → ℝ, ⨍ θ in Set.Ioo 0 Real.pi, f θ ∂volume =
      Real.pi⁻¹ * ∫ θ in Set.Ioo 0 Real.pi, f θ := fun f ↦ by
    rw [setAverage_eq, Measure.real_def, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal Real.pi_pos.le, smul_eq_mul]
  rw [havg_eq, havg_eq, integral_congr_ae hexp_ae,
    integral_add (hφS_int.const_mul 2) hφh_int, integral_const_mul] at hjensen
  have hφS_val : Real.pi⁻¹ * ((2 * ∫ θ in Set.Ioo 0 Real.pi, φS θ) +
      ∫ θ in Set.Ioo 0 Real.pi, φh θ) =
      2 * Real.log (joukowskyLift n P₁).mahlerMeasure +
        Real.pi⁻¹ * ∫ k in Set.Ioo α β, Real.log (h k) / Real.sqrt ((β - k) * (k - α)) := by
    have h1 := log_mahlerMeasure_sinMulJoukowskyLift hP₁_deg hP₁_ne
    have h2 : ∫ k in Set.Ioo α β, Real.log (h k) / Real.sqrt ((β - k) * (k - α)) =
        ∫ θ in Set.Ioo 0 Real.pi, φh θ :=
      integral_Ioo_div_sqrt_eq_integral_kOfTheta hαβ (fun k ↦ Real.log (h k))
    rw [h2]
    change Real.log (joukowskyLift n P₁).mahlerMeasure =
      Real.pi⁻¹ * ∫ θ in Set.Ioo 0 Real.pi, φS θ at h1
    rw [h1]; ring
  rw [hφS_val, Real.exp_add,
    show (2 : ℝ) * Real.log (joukowskyLift n P₁).mahlerMeasure =
      ((2 : ℕ) : ℝ) * Real.log (joukowskyLift n P₁).mahlerMeasure by norm_num,
    ← Real.log_pow,
    Real.exp_log (pow_pos ((joukowskyLift n P₁).mahlerMeasure_pos_of_ne_zero hQ_ne) 2)] at hjensen
  exact ⟨hRHS_int, hjensen⟩

private lemma mahlerMeasure_sq_joukowskyLift_le_setIntegral {a b α β : ℝ} {h : ℝ → ℝ}
    (haα : a ≤ α) (hβb : β ≤ b)
    (hh_int : IntegrableOn h (Set.Icc a b) volume)
    (hh_nn : ∀ᵐ k ∂volume.restrict (Set.Icc a b), 0 ≤ h k)
    (hsz : IsSzegoWeightOn α β h) {n : ℕ} {P P₁ : ℝ[X]}
    (hP₁_eq : P₁ = P.comp (Polynomial.C ((α + β) / 2) + Polynomial.C ((β - α) / 2) * Polynomial.X))
    (hP₁_deg : P₁.natDegree ≤ n) (hP₁_ne : P₁ ≠ 0) :
    ((Real.pi * ((β - α) / 2) / 4) *
        Real.exp (Real.pi⁻¹ *
          ∫ k in Set.Ioo α β, Real.log (h k) / Real.sqrt ((β - k) * (k - α)))) *
      (joukowskyLift n P₁).mahlerMeasure ^ 2 ≤
      ∫ k in Set.Icc a b, P.eval k ^ 2 * h k := by
  have hαβ : α < β := hsz.lt
  have hδ : 0 < (β - α) / 2 := by linarith
  set S : ℂ[X] := (Polynomial.X ^ 2 - 1) * joukowskyLift n P₁
  obtain ⟨hRHS_int, hjensen⟩ :=
    mahlerMeasure_sq_mul_exp_le_integral_sinMulJoukowskyLift hsz hP₁_deg hP₁_ne
  have hh_pos_ae : ∀ᵐ θ ∂volume.restrict (Set.Ioo 0 Real.pi), 0 < h (kOfTheta α β θ) :=
    ae_comp_kOfTheta_of_ae_Ioo hαβ hsz.ae_pos
  have hP2_int : IntegrableOn (fun k ↦ P.eval k ^ 2 * h k) (Set.Icc a b) volume :=
    integrableOn_continuous_mul_Icc (P.continuous.pow 2) hh_int
  have hP2_θ_int : IntegrableOn (fun θ ↦ 4 * Real.sin θ * P.eval (kOfTheta α β θ) ^ 2 *
      h (kOfTheta α β θ)) (Set.Ioo 0 Real.pi) volume := by
    have hsub : Set.Ioo α β ⊆ Set.Icc a b :=
      Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc haα hβb)
    have hk_int := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      (fun _ _ ↦ hasDerivWithinAt_kOfTheta α β) (injOn_kOfTheta hαβ)
      (fun k ↦ P.eval k ^ 2 * h k)).mp (image_kOfTheta_Ioo hαβ ▸ hP2_int.mono_set hsub)
    refine IntegrableOn.congr_fun (hk_int.const_mul (4 / ((β - α) / 2))) (fun θ hθ ↦ ?_)
      measurableSet_Ioo
    have hpos : 0 < (β - α) / 2 * Real.sin θ := mul_pos hδ (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)
    rw [abs_neg, abs_of_pos hpos, smul_eq_mul]; field_simp [hδ.ne']
  have hsin_mono : ∫ θ in Set.Ioo 0 Real.pi, ‖S.eval (circleMap 0 1 θ)‖ ^ 2 * h (kOfTheta α β θ) ≤
      ∫ θ in Set.Ioo 0 Real.pi, 4 * Real.sin θ * P.eval (kOfTheta α β θ) ^ 2 *
        h (kOfTheta α β θ) := by
    refine integral_mono_ae hRHS_int hP2_θ_int ?_
    filter_upwards [hh_pos_ae, ae_restrict_mem measurableSet_Ioo] with θ hh0 hθ
    have hsin0 : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    have hsin1 : Real.sin θ ≤ 1 := Real.sin_le_one θ
    have hev : P₁.eval (Real.cos θ) = P.eval (kOfTheta α β θ) := by
      rw [hP₁_eq, Polynomial.eval_comp]
      simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]
      rfl
    rw [norm_eval_sinMulJoukowskyLift n hP₁_deg, hev, mul_pow, mul_pow, sq_abs, sq_abs]
    have hsin_sq : Real.sin θ ^ 2 ≤ Real.sin θ := by nlinarith
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)) hh0.le
  have hθ_to_Icc : ∫ θ in Set.Ioo 0 Real.pi,
        4 * Real.sin θ * P.eval (kOfTheta α β θ) ^ 2 * h (kOfTheta α β θ) ≤
      (4 / ((β - α) / 2)) * ∫ k in Set.Icc a b, P.eval k ^ 2 * h k := by
    have heq : ∫ θ in Set.Ioo 0 Real.pi,
          4 * Real.sin θ * P.eval (kOfTheta α β θ) ^ 2 * h (kOfTheta α β θ) =
        (4 / ((β - α) / 2)) * ∫ k in Set.Ioo α β, P.eval k ^ 2 * h k := by
      rw [integral_Ioo_eq_integral_kOfTheta hαβ (fun k ↦ P.eval k ^ 2 * h k), ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
      field_simp [hδ.ne']
    rw [heq]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine setIntegral_mono_set hP2_int ?_
      (Filter.Eventually.of_forall <| Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc haα hβb))
    filter_upwards [hh_nn] with k hk using mul_nonneg (sq_nonneg _) hk
  set Isz := ∫ k in Set.Ioo α β, Real.log (h k) / Real.sqrt ((β - k) * (k - α))
  set M := (joukowskyLift n P₁).mahlerMeasure
  set J := ∫ k in Set.Icc a b, P.eval k ^ 2 * h k
  have hstep : M ^ 2 * Real.exp (Real.pi⁻¹ * Isz) ≤ 4 / (Real.pi * ((β - α) / 2)) * J := calc
    M ^ 2 * Real.exp (Real.pi⁻¹ * Isz)
        ≤ Real.pi⁻¹ * ∫ θ in Set.Ioo 0 Real.pi,
            ‖S.eval (circleMap 0 1 θ)‖ ^ 2 * h (kOfTheta α β θ) := hjensen
    _ ≤ Real.pi⁻¹ * ((4 / ((β - α) / 2)) * J) :=
      mul_le_mul_of_nonneg_left (hsin_mono.trans hθ_to_Icc) (by positivity)
    _ = 4 / (Real.pi * ((β - α) / 2)) * J := by field_simp [Real.pi_pos.ne', hδ.ne']
  calc (Real.pi * ((β - α) / 2) / 4 * Real.exp (Real.pi⁻¹ * Isz)) * M ^ 2
      = (Real.pi * ((β - α) / 2) / 4) * (M ^ 2 * Real.exp (Real.pi⁻¹ * Isz)) := by ring
    _ ≤ (Real.pi * ((β - α) / 2) / 4) * (4 / (Real.pi * ((β - α) / 2)) * J) :=
        mul_le_mul_of_nonneg_left hstep (by positivity)
    _ = J := by field_simp [Real.pi_pos.ne', hδ.ne']

private lemma affine_comp_inv_eq_X {μ δ : ℝ} (hδ : δ ≠ 0) :
    (Polynomial.C μ + Polynomial.C δ * Polynomial.X).comp
      (Polynomial.C δ⁻¹ * Polynomial.X + Polynomial.C (-μ / δ)) = Polynomial.X := by
  rw [Polynomial.add_comp, Polynomial.C_comp, Polynomial.mul_comp, Polynomial.C_comp,
    Polynomial.X_comp, mul_add, ← mul_assoc, ← Polynomial.C_mul, ← Polynomial.C_mul,
    mul_inv_cancel₀ hδ, mul_div_cancel₀ (-μ) hδ, Polynomial.C_1, one_mul, map_neg]; ring

private lemma l2Norm_le_pow_mul_mahlerMeasure_joukowskyLift {μ δ : ℝ} (hδ : 0 < δ) {n : ℕ}
    {P : ℝ[X]} (hP_deg : P.natDegree ≤ n) :
    P.l2Norm ≤ (48 * (1 + δ⁻¹ + |μ| / δ)) ^ n *
      (joukowskyLift n
        (P.comp (Polynomial.C μ + Polynomial.C δ * Polynomial.X))).mahlerMeasure := by
  let P₁ : ℝ[X] := P.comp (Polynomial.C μ + Polynomial.C δ * Polynomial.X)
  have hP_rec : P = P₁.comp (Polynomial.C δ⁻¹ * Polynomial.X + Polynomial.C (-μ / δ)) := by
    dsimp [P₁]; rw [Polynomial.comp_assoc, affine_comp_inv_eq_X hδ.ne', Polynomial.comp_X]
  have hP₁_deg : P₁.natDegree ≤ n := by
    refine Polynomial.natDegree_comp_le.trans ?_
    have hlin_deg : (Polynomial.C μ + Polynomial.C δ * Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans
        (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))
    nlinarith
  let L : ℝ[X] := Polynomial.C δ⁻¹ * Polynomial.X + Polynomial.C (-μ / δ)
  have hL : max 1 L.l1Norm ≤ 1 + δ⁻¹ + |μ| / δ := by
    refine max_le (by linarith [inv_pos.mpr hδ, div_nonneg (abs_nonneg μ) hδ.le]) ?_
    refine (Polynomial.l1Norm_C_mul_X_add_C_le _ _).trans ?_
    simp only [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hδ), abs_div, abs_neg, abs_of_pos hδ]
    linarith
  have hQm : 0 ≤ (joukowskyLift n P₁).mahlerMeasure := (joukowskyLift n P₁).mahlerMeasure_nonneg
  calc
    P.l2Norm ≤ P.l1Norm := P.l2Norm_le_l1Norm
    _ = (P₁.comp L).l1Norm := by rw [← hP_rec]
    _ ≤ P₁.l1Norm * max 1 L.l1Norm ^ P₁.natDegree := P₁.l1Norm_comp_le L
    _ ≤ (48 ^ n * (joukowskyLift n P₁).mahlerMeasure) * (1 + δ⁻¹ + |μ| / δ) ^ n := by
      refine mul_le_mul (coeff_bound_of_mahlerMeasure_joukowskyLift hP₁_deg) ?_
        (by positivity) (mul_nonneg (by positivity) hQm)
      exact (pow_le_pow_left₀ (by positivity) hL P₁.natDegree).trans
        (pow_le_pow_right₀ (by linarith [inv_pos.mpr hδ, div_nonneg (abs_nonneg μ) hδ.le])
          hP₁_deg)
    _ = (48 * (1 + δ⁻¹ + |μ| / δ)) ^ n * (joukowskyLift n P₁).mahlerMeasure := by
      rw [mul_pow]
      ring

/-! ### 2. Szegő's Geometric Lower Bound and Hankel Inverse Conditioning -/

/-- **Szegő's geometric lower bound for real polynomials**: if `a ≤ α < β ≤ b`, `h ∈ L¹([a, b])` is
almost everywhere nonnegative on `[a, b]`, and `h` satisfies `MeasureTheory.IsSzegoWeightOn` on
`[α, β]`, there exist constants `c₀ > 0` and `κ > 0` such that for all `n : ℕ` and
`ξ : Fin (n + 1) → ℝ`,
`c₀ * κ ^ n * ∑ j, ξ j ^ 2 ≤ ∫ k in Set.Icc a b, (∑ j, ξ j * k ^ j.1) ^ 2 * h k`. -/
theorem exists_szego_hankel_lower_bound_real {a b α β : ℝ} {h : ℝ → ℝ}
    (haα : a ≤ α) (hβb : β ≤ b)
    (hh_int : IntegrableOn h (Set.Icc a b) volume)
    (hh_nn : ∀ᵐ k ∂volume.restrict (Set.Icc a b), 0 ≤ h k)
    (hsz : IsSzegoWeightOn α β h) :
    ∃ c₀ > 0, ∃ κ > 0, ∀ (n : ℕ) (ξ : Fin (n + 1) → ℝ),
      c₀ * κ ^ n * (∑ j : Fin (n + 1), ξ j ^ 2) ≤
        ∫ k in Set.Icc a b, (∑ j : Fin (n + 1), ξ j * k ^ j.1) ^ 2 * h k := by
  have hαβ : α < β := hsz.lt
  have hδ : 0 < (β - α) / 2 := by linarith
  let c₀ : ℝ := Real.pi * ((β - α) / 2) / 4 *
    Real.exp (Real.pi⁻¹ * ∫ k in Set.Ioo α β, Real.log (h k) / Real.sqrt ((β - k) * (k - α)))
  let C₁ : ℝ := 48 * (1 + ((β - α) / 2)⁻¹ + |(α + β) / 2| / ((β - α) / 2))
  let κ : ℝ := (C₁ ^ 2)⁻¹
  have hc₀ : 0 < c₀ := by positivity
  have hC₁ : 0 < C₁ := by positivity
  have hκ : 0 < κ := by positivity
  refine ⟨c₀, hc₀, κ, hκ, fun n ξ ↦ ?_⟩
  by_cases hξ : ξ = 0
  · subst hξ
    simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, mul_zero]
    refine setIntegral_nonneg_of_ae_restrict ?_
    filter_upwards [hh_nn] with k hk using mul_nonneg (sq_nonneg _) hk
  let P : ℝ[X] := ∑ j : Fin (n + 1), Polynomial.monomial j.1 (ξ j)
  have hP_coeff : ∀ j : Fin (n + 1), P.coeff j.1 = ξ j := fun j ↦ by
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply]
    rw [Fintype.sum_eq_single j]
    · simp
    · intro b hb
      exact ite_eq_right (Fin.val_ne_of_ne hb)
  have hP_ne : P ≠ 0 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hξ
    intro h0
    have := hP_coeff j
    rw [h0, Polynomial.coeff_zero] at this
    exact hj this.symm
  have hP_eval : ∀ k : ℝ, P.eval k = ∑ j : Fin (n + 1), ξ j * k ^ j.1 := fun k ↦ by
    simp [P, Polynomial.eval_finsetSum]
  have hP_l2 : P.l2Norm ^ 2 = ∑ j : Fin (n + 1), ξ j ^ 2 := by
    have hsupp : P.support ⊆ Finset.range (n + 1) := fun m hm ↦ by
      rw [Polynomial.mem_support_iff] at hm
      by_contra hmn
      apply hm
      rw [Finset.mem_range, not_lt] at hmn
      simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply]
      exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right (by omega)
    rw [P.sq_l2Norm_eq_sum_of_support_subset hsupp, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hP_coeff j, Real.norm_eq_abs, sq_abs]
  have hP_deg : P.natDegree ≤ n := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦ ?_
    exact (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp j.2)
  let P₁ : ℝ[X] :=
    P.comp (Polynomial.C ((α + β) / 2) + Polynomial.C ((β - α) / 2) * Polynomial.X)
  have hP₁_ne : P₁ ≠ 0 := by
    intro h0
    apply hP_ne
    have hrec : P = P₁.comp
        (Polynomial.C ((β - α) / 2)⁻¹ * Polynomial.X +
          Polynomial.C (-((α + β) / 2) / ((β - α) / 2))) := by
      dsimp [P₁]
      rw [Polynomial.comp_assoc, affine_comp_inv_eq_X hδ.ne', Polynomial.comp_X]
    simp [hrec, h0]
  have hP₁_deg : P₁.natDegree ≤ n := by
    refine Polynomial.natDegree_comp_le.trans ?_
    have hlin_deg :
        (Polynomial.C ((α + β) / 2) + Polynomial.C ((β - α) / 2) * Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans
        (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))
    nlinarith
  have hP_l1 : P.l2Norm ≤ C₁ ^ n * (joukowskyLift n P₁).mahlerMeasure :=
    l2Norm_le_pow_mul_mahlerMeasure_joukowskyLift hδ hP_deg
  have hQ_bound : c₀ * (joukowskyLift n P₁).mahlerMeasure ^ 2 ≤
      ∫ k in Set.Icc a b, P.eval k ^ 2 * h k :=
    mahlerMeasure_sq_joukowskyLift_le_setIntegral haα hβb hh_int hh_nn hsz rfl hP₁_deg hP₁_ne
  have hκ_l2 : κ ^ n * (∑ j : Fin (n + 1), ξ j ^ 2) ≤ (joukowskyLift n P₁).mahlerMeasure ^ 2 := by
    rw [← hP_l2]
    set M := (joukowskyLift n P₁).mahlerMeasure
    have hsq : P.l2Norm ^ 2 ≤ (C₁ ^ 2) ^ n * M ^ 2 := by
      calc
        P.l2Norm ^ 2 ≤ (C₁ ^ n * M) ^ 2 := pow_le_pow_left₀ P.l2Norm_nonneg hP_l1 2
        _ = (C₁ ^ 2) ^ n * M ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul]
    calc
      κ ^ n * P.l2Norm ^ 2 ≤ κ ^ n * ((C₁ ^ 2) ^ n * M ^ 2) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = M ^ 2 := by
        dsimp [κ]
        rw [inv_pow, inv_mul_cancel_left₀ (by positivity)]
  calc
    c₀ * κ ^ n * (∑ j : Fin (n + 1), ξ j ^ 2)
        = c₀ * (κ ^ n * ∑ j : Fin (n + 1), ξ j ^ 2) := by ring
    _ ≤ c₀ * (joukowskyLift n P₁).mahlerMeasure ^ 2 := mul_le_mul_of_nonneg_left hκ_l2 hc₀.le
    _ ≤ ∫ k in Set.Icc a b, P.eval k ^ 2 * h k := hQ_bound
    _ = ∫ k in Set.Icc a b, (∑ j : Fin (n + 1), ξ j * k ^ j.1) ^ 2 * h k := by
      simp_rw [hP_eval]

/-- **Szegő's geometric lower bound for complex Hankel moment forms**: if `a ≤ α < β ≤ b`,
`h ∈ L¹([a, b])` is almost everywhere nonnegative on `[a, b]`, and `h` satisfies
`MeasureTheory.IsSzegoWeightOn` on `[α, β]`, there exist constants `c₀ > 0` and `κ > 0` such that
for all `n : ℕ` and `ξ : Fin (n + 1) → ℂ`,
`c₀ * κ ^ n * ∑ j, ‖ξ j‖ ^ 2 ≤ ∫ k in Set.Icc a b, ‖∑ j, ξ j * (k : ℂ) ^ j.1‖ ^ 2 * h k`. -/
theorem exists_szego_hankel_lower_bound {a b α β : ℝ} {h : ℝ → ℝ}
    (haα : a ≤ α) (hβb : β ≤ b)
    (hh_int : IntegrableOn h (Set.Icc a b) volume)
    (hh_nn : ∀ᵐ k ∂volume.restrict (Set.Icc a b), 0 ≤ h k)
    (hsz : IsSzegoWeightOn α β h) :
    ∃ c₀ > 0, ∃ κ > 0, ∀ (n : ℕ) (ξ : Fin (n + 1) → ℂ),
      c₀ * κ ^ n * (∑ j : Fin (n + 1), ‖ξ j‖ ^ 2) ≤
        ∫ k in Set.Icc a b, ‖∑ j : Fin (n + 1), ξ j * (k : ℂ) ^ j.1‖ ^ 2 * h k := by
  obtain ⟨c₀, hc₀, κ, hκ, hreal⟩ :=
    exists_szego_hankel_lower_bound_real haα hβb hh_int hh_nn hsz
  refine ⟨c₀, hc₀, κ, hκ, fun n ξ ↦ ?_⟩
  let ξr : Fin (n + 1) → ℝ := fun j ↦ (ξ j).re
  let ξi : Fin (n + 1) → ℝ := fun j ↦ (ξ j).im
  have hnorm_sum : ∑ j : Fin (n + 1), ‖ξ j‖ ^ 2 =
      (∑ j : Fin (n + 1), ξr j ^ 2) + ∑ j : Fin (n + 1), ξi j ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
    dsimp [ξr, ξi]
    ring
  have hpoly_norm : ∀ k : ℝ, ‖∑ j : Fin (n + 1), ξ j * (k : ℂ) ^ j.1‖ ^ 2 =
      (∑ j : Fin (n + 1), ξr j * k ^ j.1) ^ 2 + (∑ j : Fin (n + 1), ξi j * k ^ j.1) ^ 2 :=
    fun k ↦ by
      have hre : (∑ j : Fin (n + 1), ξ j * (k : ℂ) ^ j.1).re =
          ∑ j : Fin (n + 1), ξr j * k ^ j.1 := by
        simp [ξr, Complex.re_sum, ← Complex.ofReal_pow]
      have him : (∑ j : Fin (n + 1), ξ j * (k : ℂ) ^ j.1).im =
          ∑ j : Fin (n + 1), ξi j * k ^ j.1 := by
        simp [ξi, Complex.im_sum, ← Complex.ofReal_pow]
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
      ring
  have hcont_sum : ∀ η : Fin (n + 1) → ℝ,
      Continuous (fun k : ℝ ↦ (∑ j : Fin (n + 1), η j * k ^ j.1) ^ 2) := fun η ↦ by
    have heq : (fun k : ℝ ↦ ∑ j : Fin (n + 1), η j * k ^ j.1) =
        fun k : ℝ ↦ (∑ j : Fin (n + 1), Polynomial.monomial j.1 (η j)).eval k := by
      ext k
      simp [Polynomial.eval_finsetSum]
    rw [show (fun k : ℝ ↦ (∑ j : Fin (n + 1), η j * k ^ j.1) ^ 2) =
      fun k : ℝ ↦ ((∑ j : Fin (n + 1), Polynomial.monomial j.1 (η j)).eval k) ^ 2 by
        ext k; rw [← congrFun heq k]]
    exact (∑ j : Fin (n + 1), Polynomial.monomial j.1 (η j)).continuous.pow 2
  have hint_r : IntegrableOn (fun k ↦ (∑ j : Fin (n + 1), ξr j * k ^ j.1) ^ 2 * h k)
      (Set.Icc a b) volume :=
    integrableOn_continuous_mul_Icc (hcont_sum ξr) hh_int
  have hint_i : IntegrableOn (fun k ↦ (∑ j : Fin (n + 1), ξi j * k ^ j.1) ^ 2 * h k)
      (Set.Icc a b) volume :=
    integrableOn_continuous_mul_Icc (hcont_sum ξi) hh_int
  calc
    c₀ * κ ^ n * (∑ j : Fin (n + 1), ‖ξ j‖ ^ 2)
        = c₀ * κ ^ n * (∑ j : Fin (n + 1), ξr j ^ 2) +
            c₀ * κ ^ n * (∑ j : Fin (n + 1), ξi j ^ 2) := by
          rw [hnorm_sum, mul_add]
    _ ≤ (∫ k in Set.Icc a b, (∑ j : Fin (n + 1), ξr j * k ^ j.1) ^ 2 * h k) +
          (∫ k in Set.Icc a b, (∑ j : Fin (n + 1), ξi j * k ^ j.1) ^ 2 * h k) :=
        add_le_add (hreal n ξr) (hreal n ξi)
    _ = ∫ k in Set.Icc a b, ‖∑ j : Fin (n + 1), ξ j * (k : ℂ) ^ j.1‖ ^ 2 * h k := by
        rw [← integral_add hint_r hint_i]
        refine setIntegral_congr_fun measurableSet_Icc fun k _ ↦ ?_
        rw [hpoly_norm k, add_mul]

/-- Pure-power corollary of Szegő's Hankel lower bound for degrees `1 ≤ n`: absorbing `c₀` into `κ`
yields a single base `κ > 0` with `κ ^ n * ∑ j, ‖ξ j‖ ^ 2` lower-bounding the weighted $L^2$ norm
squared for every `n ≥ 1`. -/
theorem exists_pow_le_integral_norm_sq_of_isSzegoWeightOn {a b α β : ℝ} {h : ℝ → ℝ}
    (haα : a ≤ α) (hβb : β ≤ b)
    (hh_int : IntegrableOn h (Set.Icc a b) volume)
    (hh_nn : ∀ᵐ k ∂volume.restrict (Set.Icc a b), 0 ≤ h k)
    (hsz : IsSzegoWeightOn α β h) :
    ∃ κ > 0, ∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ ξ : Fin (n + 1) → ℂ,
      κ ^ n * (∑ j : Fin (n + 1), ‖ξ j‖ ^ 2) ≤
        ∫ k in Set.Icc a b, ‖∑ j : Fin (n + 1), ξ j * (k : ℂ) ^ j.1‖ ^ 2 * h k := by
  obtain ⟨c₀, hc₀, κ₀, hκ₀, hbound⟩ :=
    exists_szego_hankel_lower_bound haα hβb hh_int hh_nn hsz
  refine ⟨min 1 c₀ * κ₀, mul_pos (lt_min zero_lt_one hc₀) hκ₀, fun n hn ξ ↦ ?_⟩
  have hmin : (min 1 c₀) ^ n ≤ c₀ := by
    calc
      (min 1 c₀) ^ n ≤ (min 1 c₀) ^ 1 :=
        pow_le_pow_of_le_one (le_min zero_le_one hc₀.le) (min_le_left 1 c₀) hn
      _ ≤ c₀ := by simp
  refine (mul_le_mul_of_nonneg_right ?_
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans (hbound n ξ)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right hmin (by positivity)

/-- Every real Hankel moment matrix `MeasureTheory.momentHankelMatrixReal` of a weight satisfying
`MeasureTheory.IsSzegoWeightOn` on a subinterval `[α, β] ⊆ [a, b]` is strictly positive definite. -/
theorem posDef_momentHankelMatrixReal {a b α β : ℝ} {h : ℝ → ℝ}
    (haα : a ≤ α) (hβb : β ≤ b)
    (hh_int : IntegrableOn h (Set.Icc a b) volume)
    (hh_nn : ∀ᵐ k ∂volume.restrict (Set.Icc a b), 0 ≤ h k)
    (hsz : IsSzegoWeightOn α β h) (n : ℕ) :
    (momentHankelMatrixReal a b h n).PosDef := by
  obtain ⟨c₀, hc₀, κ, hκ, hreal⟩ :=
    exists_szego_hankel_lower_bound_real haα hβb hh_int hh_nn hsz
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (isHermitian_momentHankelMatrixReal a b h n) fun ξ hξ ↦ ?_
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hξ
  have hsum_pos : 0 < ∑ j : Fin (n + 1), ξ j ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_ne_zero hj₀)
      (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j₀))
  rw [star_trivial, dotProduct_momentHankelMatrixReal_mulVec hh_int]
  exact lt_of_lt_of_le (by positivity) (hreal n ξ)

/-- Every complex Hankel moment matrix `MeasureTheory.momentHankelMatrix` of a weight satisfying
`MeasureTheory.IsSzegoWeightOn` on a subinterval `[α, β] ⊆ [a, b]` is strictly positive definite. -/
theorem posDef_momentHankelMatrix {a b α β : ℝ} {h : ℝ → ℝ}
    (haα : a ≤ α) (hβb : β ≤ b)
    (hh_int : IntegrableOn h (Set.Icc a b) volume)
    (hh_nn : ∀ᵐ k ∂volume.restrict (Set.Icc a b), 0 ≤ h k)
    (hsz : IsSzegoWeightOn α β h) (n : ℕ) :
    (momentHankelMatrix a b h n).PosDef := by
  obtain ⟨c₀, hc₀, κ, hκ, hbound⟩ :=
    exists_szego_hankel_lower_bound haα hβb hh_int hh_nn hsz
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (isHermitian_momentHankelMatrix a b h n) fun ξ hξ ↦ ?_
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hξ
  have hsum_pos : 0 < ∑ j : Fin (n + 1), ‖ξ j‖ ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hj₀))
      (Finset.single_le_sum (f := fun j : Fin (n + 1) ↦ ‖ξ j‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j₀))
  rw [star_dotProduct_momentHankelMatrix_mulVec hh_int]
  exact RCLike.ofReal_pos.mpr (lt_of_lt_of_le (by positivity) (hbound n ξ))

/-- Nonsingularity (`IsUnit det`) of the complex Hankel moment matrix
`MeasureTheory.momentHankelMatrix` under a subinterval Szegő weight condition. -/
theorem isUnit_det_momentHankelMatrix {a b α β : ℝ} {h : ℝ → ℝ}
    (haα : a ≤ α) (hβb : β ≤ b)
    (hh_int : IntegrableOn h (Set.Icc a b) volume)
    (hh_nn : ∀ᵐ k ∂volume.restrict (Set.Icc a b), 0 ≤ h k)
    (hsz : IsSzegoWeightOn α β h) (n : ℕ) :
    IsUnit (momentHankelMatrix a b h n).det :=
  Matrix.isUnit_iff_isUnit_det _ |>.mp (posDef_momentHankelMatrix haα hβb hh_int hh_nn hsz n).isUnit

/-- Unique solvability of the complex Hankel linear system
`MeasureTheory.momentHankelMatrix a b h n *ᵥ d = v` under a subinterval Szegő weight condition. -/
theorem exists_unique_momentHankelMatrix_mulVec_eq {a b α β : ℝ} {h : ℝ → ℝ}
    (haα : a ≤ α) (hβb : β ≤ b)
    (hh_int : IntegrableOn h (Set.Icc a b) volume)
    (hh_nn : ∀ᵐ k ∂volume.restrict (Set.Icc a b), 0 ≤ h k)
    (hsz : IsSzegoWeightOn α β h) (n : ℕ) (v : Fin (n + 1) → ℂ) :
    ∃! d : Fin (n + 1) → ℂ, momentHankelMatrix a b h n *ᵥ d = v := by
  have hpd := posDef_momentHankelMatrix haα hβb hh_int hh_nn hsz n
  have hdet := isUnit_det_momentHankelMatrix haα hβb hh_int hh_nn hsz n
  refine ⟨(momentHankelMatrix a b h n)⁻¹ *ᵥ v, ?_, fun d' hd' ↦ ?_⟩
  · dsimp only
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  · apply hpd.mulVec_injective
    dsimp only at hd'
    rw [hd', Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- Cauchy–Schwarz $\ell^2$ inverse stability for any solution of
`MeasureTheory.momentHankelMatrix a b h n *ᵥ d = v` from a coercivity constant `μ > 0` on the
Hankel quadratic form. -/
theorem sum_norm_sq_le_of_momentHankelMatrix_mulVec_eq {a b μ : ℝ} {h : ℝ → ℝ}
    (hh_int : IntegrableOn h (Set.Icc a b) volume) {n : ℕ} (hμ : 0 < μ)
    (hcoerc : ∀ ξ : Fin (n + 1) → ℂ,
      μ * (∑ j : Fin (n + 1), ‖ξ j‖ ^ 2) ≤
        ∫ k in Set.Icc a b, ‖∑ j : Fin (n + 1), ξ j * (k : ℂ) ^ j.1‖ ^ 2 * h k)
    {d v : Fin (n + 1) → ℂ} (hdv : momentHankelMatrix a b h n *ᵥ d = v) :
    ∑ j : Fin (n + 1), ‖d j‖ ^ 2 ≤ μ⁻¹ ^ 2 * ∑ j : Fin (n + 1), ‖v j‖ ^ 2 := by
  set D := ∑ j : Fin (n + 1), ‖d j‖ ^ 2
  set V := ∑ j : Fin (n + 1), ‖v j‖ ^ 2
  have hD_nn : 0 ≤ D := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rcases hD_nn.eq_or_lt with hD0 | hD_pos
  · rw [← hD0]
    positivity
  have h1 : μ * D ≤ ∑ j : Fin (n + 1), ‖d j‖ * ‖v j‖ := by
    calc
      μ * D ≤ ∫ k in Set.Icc a b, ‖∑ j : Fin (n + 1), d j * (k : ℂ) ^ j.1‖ ^ 2 * h k := hcoerc d
      _ ≤ |∫ k in Set.Icc a b, ‖∑ j : Fin (n + 1), d j * (k : ℂ) ^ j.1‖ ^ 2 * h k| := le_abs_self _
      _ = ‖((∫ k in Set.Icc a b, ‖∑ j : Fin (n + 1), d j * (k : ℂ) ^ j.1‖ ^ 2 * h k : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_eq_abs]
      _ = ‖dotProduct (star d) v‖ := by
          rw [← hdv, star_dotProduct_momentHankelMatrix_mulVec hh_int]
      _ ≤ ∑ j : Fin (n + 1), ‖d j‖ * ‖v j‖ := by
          rw [dotProduct]
          exact (norm_sum_le _ _).trans_eq <| Finset.sum_congr rfl fun j _ ↦ by
            rw [Pi.star_apply, norm_mul, norm_star]
  have hcs : (∑ j : Fin (n + 1), ‖d j‖ * ‖v j‖) ^ 2 ≤ D * V :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖d j‖) (fun j ↦ ‖v j‖)
  have hsq : μ ^ 2 * D * D ≤ V * D := by
    have := (pow_le_pow_left₀ (by positivity) h1 2).trans hcs
    linarith
  have hμ2D : μ ^ 2 * D ≤ V := le_of_mul_le_mul_right hsq hD_pos
  calc
    D = μ⁻¹ ^ 2 * (μ ^ 2 * D) := by field_simp [hμ.ne']
    _ ≤ μ⁻¹ ^ 2 * V := mul_le_mul_of_nonneg_left hμ2D (by positivity)

/-- **Szegő geometric inverse bound for Hankel linear systems**: under
`MeasureTheory.IsSzegoWeightOn α β h` on `[α, β] ⊆ [a, b]`, there exist `c₀ > 0` and `κ > 0`
such that every solution of `MeasureTheory.momentHankelMatrix a b h n *ᵥ d = v` satisfies
`∑ j, ‖d j‖ ^ 2 ≤ (c₀ * κ ^ n)⁻¹ ^ 2 * ∑ j, ‖v j‖ ^ 2`. -/
theorem exists_szego_hankel_inv_norm_sq_bound {a b α β : ℝ} {h : ℝ → ℝ}
    (haα : a ≤ α) (hβb : β ≤ b)
    (hh_int : IntegrableOn h (Set.Icc a b) volume)
    (hh_nn : ∀ᵐ k ∂volume.restrict (Set.Icc a b), 0 ≤ h k)
    (hsz : IsSzegoWeightOn α β h) :
    ∃ c₀ > 0, ∃ κ > 0, ∀ (n : ℕ) (d v : Fin (n + 1) → ℂ),
      momentHankelMatrix a b h n *ᵥ d = v →
        ∑ j : Fin (n + 1), ‖d j‖ ^ 2 ≤ (c₀ * κ ^ n)⁻¹ ^ 2 * ∑ j : Fin (n + 1), ‖v j‖ ^ 2 := by
  obtain ⟨c₀, hc₀, κ, hκ, hbound⟩ :=
    exists_szego_hankel_lower_bound haα hβb hh_int hh_nn hsz
  exact ⟨c₀, hc₀, κ, hκ, fun n d v hdv ↦
    sum_norm_sq_le_of_momentHankelMatrix_mulVec_eq hh_int (by positivity) (hbound n) hdv⟩

/-- Pure-power inverse bound for complex Hankel linear systems in degrees `1 ≤ n`. -/
theorem exists_pow_inv_le_of_momentHankelMatrix_mulVec_eq {a b α β : ℝ} {h : ℝ → ℝ}
    (haα : a ≤ α) (hβb : β ≤ b)
    (hh_int : IntegrableOn h (Set.Icc a b) volume)
    (hh_nn : ∀ᵐ k ∂volume.restrict (Set.Icc a b), 0 ≤ h k)
    (hsz : IsSzegoWeightOn α β h) :
    ∃ κ₁ > 0, ∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ (d v : Fin (n + 1) → ℂ),
      momentHankelMatrix a b h n *ᵥ d = v →
        ∑ j : Fin (n + 1), ‖d j‖ ^ 2 ≤ (κ₁ ^ n)⁻¹ ^ 2 * ∑ j : Fin (n + 1), ‖v j‖ ^ 2 := by
  obtain ⟨κ₁, hκ₁, hbound⟩ :=
    exists_pow_le_integral_norm_sq_of_isSzegoWeightOn haα hβb hh_int hh_nn hsz
  exact ⟨κ₁, hκ₁, fun n hn d v hdv ↦
    sum_norm_sq_le_of_momentHankelMatrix_mulVec_eq hh_int (by positivity) (hbound hn) hdv⟩

/-! ### 3. Concrete Chebyshev Integrals, Zero-Weight Counterexample, and Subinterval Witnesses -/

/-- Every strictly positive constant weight `c > 0` satisfies `MeasureTheory.IsSzegoWeightOn` on
`[α, β]` (`α < β`). -/
theorem isSzegoWeightOn_const {α β c : ℝ} (hαβ : α < β) (hc : 0 < c) :
    IsSzegoWeightOn α β (fun _ ↦ c) := by
  refine ⟨hαβ, integrableOn_const (hs := measure_Icc_lt_top.ne),
    Filter.Eventually.of_forall fun _ ↦ hc.le,
    Filter.Eventually.of_forall fun _ ↦ hc, ?_⟩
  exact (integrableOn_div_sqrt_iff_comp_kOfTheta hαβ (fun _ ↦ Real.log c)).mpr
    (integrableOn_const (hs := measure_Ioo_lt_top.ne))

/-- Exact Chebyshev logarithmic integral on `(α, β)` (`α < β`):
`∫ k in Set.Ioo α β, Real.log c / √((β - k) * (k - α)) = π * Real.log c`. -/
theorem integral_Ioo_log_div_sqrt {α β : ℝ} (hαβ : α < β) (c : ℝ) :
    ∫ k in Set.Ioo α β, Real.log c / Real.sqrt ((β - k) * (k - α)) = Real.pi * Real.log c := by
  rw [integral_Ioo_div_sqrt_eq_integral_kOfTheta hαβ (fun _ ↦ Real.log c), setIntegral_const,
    Measure.real_def, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal Real.pi_pos.le,
    smul_eq_mul]

/-- Exact Chebyshev logarithmic integral on `(-1, 1)`:
`∫ k in Set.Ioo (-1) 1, Real.log c / √((1 - k) * (k + 1)) = π * Real.log c`. -/
theorem integral_Ioo_log_div_sqrt_neg_one_one (c : ℝ) :
    ∫ k in Set.Ioo (-1 : ℝ) 1, Real.log c / Real.sqrt ((1 - k) * (k + 1)) =
      Real.pi * Real.log c := by
  have heq : (fun k : ℝ ↦ Real.log c / Real.sqrt ((1 - k) * (k + 1))) =
      fun k : ℝ ↦ Real.log c / Real.sqrt ((1 - k) * (k - (-1))) := by
    ext k
    ring_nf
  rw [heq, integral_Ioo_log_div_sqrt (by norm_num : (-1 : ℝ) < 1) c]

/-- Evaluation at `c = 1 / 2` on `(-1, 1)`:
`∫ k in Set.Ioo (-1) 1, Real.log (1 / 2) / √((1 - k) * (k + 1)) = -π * Real.log 2`. -/
theorem integral_Ioo_log_half_div_sqrt_neg_one_one :
    ∫ k in Set.Ioo (-1 : ℝ) 1, Real.log (1 / 2) / Real.sqrt ((1 - k) * (k + 1)) =
      -Real.pi * Real.log 2 := by
  rw [integral_Ioo_log_div_sqrt_neg_one_one, one_div, Real.log_inv]
  ring

/-- Negative witness guarding `Real.log 0 = 0`: the identically zero weight fails
`MeasureTheory.IsSzegoWeightOn (-1) 1`. -/
theorem not_isSzegoWeightOn_zero : ¬ IsSzegoWeightOn (-1) 1 (fun _ ↦ 0) := by
  intro hsz
  have hne : NeZero (volume.restrict (Set.Ioo (-1 : ℝ) 1)) :=
    ⟨by simp [Measure.restrict_eq_zero]⟩
  obtain ⟨_, hk⟩ := hsz.ae_pos.exists
  exact lt_irrefl 0 hk

/-- Singular witness: the real Hankel moment matrix `MeasureTheory.momentHankelMatrixReal` of the
zero weight on `[-1, 1]` is never positive definite. -/
theorem not_posDef_momentHankelMatrixReal_zero (n : ℕ) :
    ¬ (momentHankelMatrixReal (-1) 1 (fun _ ↦ 0) n).PosDef := by
  intro hpd
  have hdiag := hpd.diag_pos (i := (0 : Fin (n + 1)))
  simp [momentHankelMatrixReal_apply] at hdiag

/-- Subinterval negative witness: `Set.indicator (Set.Icc 0 1) 1` fails
`MeasureTheory.IsSzegoWeightOn (-1) 1` because it vanishes identically on `(-1, 0)`. -/
theorem not_isSzegoWeightOn_neg_one_one_indicator_Icc_zero_one :
    ¬ IsSzegoWeightOn (-1) 1 (Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ (1 : ℝ))) := by
  intro hsz
  have hae_sub : ∀ᵐ k ∂volume.restrict (Set.Ioo (-1 : ℝ) 0),
      0 < Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ (1 : ℝ)) k :=
    ae_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo_right zero_le_one) le_rfl) hsz.ae_pos
  have hae_mem : ∀ᵐ k ∂volume.restrict (Set.Ioo (-1 : ℝ) 0), k ∈ Set.Ioo (-1 : ℝ) 0 :=
    ae_restrict_mem measurableSet_Ioo
  have hne : NeZero (volume.restrict (Set.Ioo (-1 : ℝ) 0)) :=
    ⟨by simp [Measure.restrict_eq_zero]⟩
  obtain ⟨k, hk_pos, hk_mem⟩ := (hae_sub.and hae_mem).exists
  have hk_not : k ∉ Set.Icc (0 : ℝ) 1 := fun hk0 ↦ hk_mem.2.not_ge hk0.1
  rw [Set.indicator_of_notMem hk_not] at hk_pos
  exact lt_irrefl 0 hk_pos

/-- Subinterval positive witness: `Set.indicator (Set.Icc 0 1) 1` satisfies
`MeasureTheory.IsSzegoWeightOn 0 1`. -/
theorem isSzegoWeightOn_zero_one_indicator_Icc_zero_one :
    IsSzegoWeightOn 0 1 (Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ (1 : ℝ))) := by
  refine (isSzegoWeightOn_const zero_lt_one zero_lt_one).congr_ae ?_
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc]
  exact Filter.Eventually.of_forall fun k hk ↦ (Set.indicator_of_mem hk (fun _ : ℝ ↦ (1 : ℝ))).symm

/-- Subinterval localization witness: although `Set.indicator (Set.Icc 0 1) 1` fails
`MeasureTheory.IsSzegoWeightOn (-1) 1`, its subinterval Szegő property on `[0, 1] ⊆ [-1, 1]`
guarantees strict positive definiteness of every complex Hankel moment matrix
`MeasureTheory.momentHankelMatrix` on `[-1, 1]`. -/
theorem posDef_momentHankelMatrix_neg_one_one_indicator_Icc_zero_one (n : ℕ) :
    (momentHankelMatrix (-1) 1 (Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ (1 : ℝ))) n).PosDef := by
  refine posDef_momentHankelMatrix (α := 0) (β := 1) (by norm_num) le_rfl ?_ ?_
    isSzegoWeightOn_zero_one_indicator_Icc_zero_one n
  · exact (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).indicator
      measurableSet_Icc
  · exact Filter.Eventually.of_forall fun k ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) k

end MeasureTheory

end
