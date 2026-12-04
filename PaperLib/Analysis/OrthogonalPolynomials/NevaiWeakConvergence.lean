module

public import PaperLib.Analysis.OrthogonalPolynomials.SemiClassical.MonicOrthogonal
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Measure

import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Nevai's Class $M(1, 0)$ Weak Arcsine Convergence Theorem

This module formalizes Nevai's weak-star convergence theorem for orthonormal polynomial
sequences on $[-1, 1]$ belonging to the Nevai class $M(1, 0)$, i.e., whose Jacobi recurrence
coefficients satisfy $a_n \to 1/2$ and $b_n \to 0$ as $n \to \infty$.

## Main declarations

* `Polynomial.tendsto_integral_orthonormal_sq_mul_weight_arcsine`: for any probability weight
  $w$ on $[-1, 1]$ with finite moments and strictly positive quadratic forms whose Gram--Schmidt
  orthonormal polynomials $\{p_n\}_{n \ge 0}$ satisfy $a_n \to 1/2$ and $b_n \to 0$, the
  probability measures $p_n(t)^2 w(t)\,dt$ on $[-1, 1]$ converge weakly to the normalized
  Chebyshev (arcsine) measure $\pi^{-1} (1 - t^2)^{-1/2}\,dt$.
* `Polynomial.tendsto_integral_orthonormal_sq_mul_weight_arcsine_Ioc`: equivalent formulation
  expressing the limiting arcsine integral over $(-1, 1]$ with respect to Lebesgue measure.
* `Polynomial.tendsto_integral_orthonormal_sq_mul_chebyshevWeight_arcsine`: positive witness
  verifying all hypotheses and weak arcsine convergence for the normalized Chebyshev weight
  $w(t) = (\pi \sqrt{1 - t^2})^{-1}$.
* `Polynomial.not_tendsto_integral_orthonormal_sq_mul_indicator_Ioo_arcsine`,
  `Polynomial.tendsto_integral_orthonormal_sq_mul_weight_sq_zero_of_tendsto_zero`: sharpness
  witnesses demonstrating that moment and positivity assumptions alone do not imply weak
  arcsine convergence without $a_n \to 1/2$ and $b_n \to 0$.
-/

public section

open Filter Finset MeasureTheory
open scoped Polynomial Topology

namespace Polynomial

/-! ### Orthonormal polynomial recurrence and moments -/

private noncomputable def orthoPoly (P : ℕ → ℝ[X]) (h : ℕ → ℝ) (n : ℕ) : ℝ[X] :=
  C ((Real.sqrt (h n))⁻¹) * P n

private lemma orthoPoly_eval (P : ℕ → ℝ[X]) (h : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    (orthoPoly P h n).eval t = (Real.sqrt (h n))⁻¹ * (P n).eval t := by
  simp [orthoPoly]

private lemma integral_orthoPoly_mul_eq_ite {s : Set ℝ} {w : ℝ → ℝ} {P : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : IsMonicOrthogonalOn s w P h) (m n : ℕ) :
    ∫ t in s, (orthoPoly P h m).eval t * (orthoPoly P h n).eval t * w t =
      if m = n then 1 else 0 := by
  have hfun :
      (fun t ↦ (orthoPoly P h m).eval t * (orthoPoly P h n).eval t * w t) =
        fun t ↦ ((Real.sqrt (h m))⁻¹ * (Real.sqrt (h n))⁻¹) *
          ((P m).eval t * (P n).eval t * w t) := by
    ext t; simp only [orthoPoly_eval]; ring
  rw [hfun, MeasureTheory.integral_const_mul, hO.ortho m n]
  by_cases hmn : m = n
  · subst hmn
    simp only [↓reduceIte]
    have hpos : 0 < h m := hO.normSq_pos m
    have hsq : Real.sqrt (h m) * Real.sqrt (h m) = h m := Real.mul_self_sqrt hpos.le
    calc
      (Real.sqrt (h m))⁻¹ * (Real.sqrt (h m))⁻¹ * h m
          = (Real.sqrt (h m) * Real.sqrt (h m))⁻¹ * h m := by rw [mul_inv]
      _ = (h m)⁻¹ * h m := by rw [hsq]
      _ = 1 := inv_mul_cancel₀ hpos.ne'
  · simp [hmn]

private lemma integral_orthoPoly_sq {s : Set ℝ} {w : ℝ → ℝ} {P : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : IsMonicOrthogonalOn s w P h) (n : ℕ) :
    ∫ t in s, ((orthoPoly P h n).eval t) ^ 2 * w t = 1 := by
  simp_rw [sq]
  simpa using integral_orthoPoly_mul_eq_ite hO n n

private lemma three_term_recurrence_orthoPoly {s : Set ℝ} {w : ℝ → ℝ} {P : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : IsMonicOrthogonalOn s w P h) (n : ℕ) :
    X * orthoPoly P h n =
      C (Real.sqrt (monicRecBeta h (n + 1))) * orthoPoly P h (n + 1) +
        C (monicRecAlpha s w P h n) * orthoPoly P h n +
        C (Real.sqrt (monicRecBeta h n)) * orthoPoly P h (n - 1) := by
  have hrec := congrArg (fun Q : ℝ[X] ↦ C ((Real.sqrt (h n))⁻¹) * Q) (hO.three_term_recurrence n)
  have hL : C ((Real.sqrt (h n))⁻¹) * (X * P n) = X * orthoPoly P h n := by
    simp only [orthoPoly]; ring
  have h1 :
      C ((Real.sqrt (h n))⁻¹) * P (n + 1) =
        C (Real.sqrt (monicRecBeta h (n + 1))) * orthoPoly P h (n + 1) := by
    simp only [orthoPoly, ← mul_assoc, ← C_mul]
    congr 2
    rw [monicRecBeta_succ, Real.sqrt_div (hO.normSq_pos (n + 1)).le]
    have hs1 : Real.sqrt (h (n + 1)) ≠ 0 := (Real.sqrt_pos.mpr (hO.normSq_pos (n + 1))).ne'
    field_simp [hs1]
  have h2 :
      C ((Real.sqrt (h n))⁻¹) * (C (monicRecAlpha s w P h n) * P n) =
        C (monicRecAlpha s w P h n) * orthoPoly P h n := by
    simp only [orthoPoly]; ring
  have h3 :
      C ((Real.sqrt (h n))⁻¹) * (C (monicRecBeta h n) * P (n - 1)) =
        C (Real.sqrt (monicRecBeta h n)) * orthoPoly P h (n - 1) := by
    cases n with
    | zero => simp [monicRecBeta_zero]
    | succ m =>
      simp only [Nat.add_sub_cancel, orthoPoly, ← mul_assoc, ← C_mul]
      congr 2
      have hsq1 : Real.sqrt (h (m + 1)) * Real.sqrt (h (m + 1)) = h (m + 1) :=
        Real.mul_self_sqrt (hO.normSq_pos (m + 1)).le
      have hsq0 : Real.sqrt (h m) * Real.sqrt (h m) = h m :=
        Real.mul_self_sqrt (hO.normSq_pos m).le
      have hsqm : Real.sqrt (h m) ≠ 0 := (Real.sqrt_pos.mpr (hO.normSq_pos m)).ne'
      have hsqm1 : Real.sqrt (h (m + 1)) ≠ 0 := (Real.sqrt_pos.mpr (hO.normSq_pos (m + 1))).ne'
      rw [monicRecBeta_succ, Real.sqrt_div (hO.normSq_pos (m + 1)).le]
      conv_lhs => arg 2; rw [← hsq1, ← hsq0]
      field_simp [hsqm, hsqm1]
  rw [hL, mul_add, mul_add, h1, h2, h3] at hrec
  exact hrec

private lemma integrableOn_pow_mul_orthoPoly_mul_orthoPoly {s : Set ℝ} {w : ℝ → ℝ}
    {P : ℕ → ℝ[X]} {h : ℕ → ℝ} (hO : IsMonicOrthogonalOn s w P h) (k m n : ℕ) :
    MeasureTheory.IntegrableOn
      (fun t ↦ t ^ k * (orthoPoly P h m).eval t * (orthoPoly P h n).eval t * w t) s := by
  have hfun :
      (fun t ↦ t ^ k * (orthoPoly P h m).eval t * (orthoPoly P h n).eval t * w t) =
        fun t ↦ (X ^ k * orthoPoly P h m).eval t * (orthoPoly P h n).eval t * w t := by
    ext t; simp only [eval_mul, eval_pow, eval_X]
  rw [hfun]
  exact hO.integrableOn_eval_mul_eval_mul_weight (X ^ k * orthoPoly P h m) (orthoPoly P h n)

private lemma integral_pow_succ_orthoPoly {s : Set ℝ} {w : ℝ → ℝ} {P : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : IsMonicOrthogonalOn s w P h) (k m n : ℕ) :
    ∫ t in s, t ^ (k + 1) * (orthoPoly P h m).eval t * (orthoPoly P h n).eval t * w t =
      Real.sqrt (monicRecBeta h (m + 1)) *
          (∫ t in s, t ^ k * (orthoPoly P h (m + 1)).eval t * (orthoPoly P h n).eval t * w t) +
        monicRecAlpha s w P h m *
          (∫ t in s, t ^ k * (orthoPoly P h m).eval t * (orthoPoly P h n).eval t * w t) +
        Real.sqrt (monicRecBeta h m) *
          (∫ t in s, t ^ k * (orthoPoly P h (m - 1)).eval t * (orthoPoly P h n).eval t * w t) := by
  have hrec := three_term_recurrence_orthoPoly hO m
  have hint1 := (integrableOn_pow_mul_orthoPoly_mul_orthoPoly hO k (m + 1) n).const_mul
    (Real.sqrt (monicRecBeta h (m + 1)))
  have hint2 := (integrableOn_pow_mul_orthoPoly_mul_orthoPoly hO k m n).const_mul
    (monicRecAlpha s w P h m)
  have hint3 := (integrableOn_pow_mul_orthoPoly_mul_orthoPoly hO k (m - 1) n).const_mul
    (Real.sqrt (monicRecBeta h m))
  calc
    ∫ t in s, t ^ (k + 1) * (orthoPoly P h m).eval t * (orthoPoly P h n).eval t * w t
        = ∫ t in s,
            (Real.sqrt (monicRecBeta h (m + 1)) *
                (t ^ k * (orthoPoly P h (m + 1)).eval t * (orthoPoly P h n).eval t * w t) +
              ((fun x ↦ monicRecAlpha s w P h m *
                (x ^ k * (orthoPoly P h m).eval x * (orthoPoly P h n).eval x * w x)) +
              (fun x ↦ Real.sqrt (monicRecBeta h m) *
                (x ^ k * (orthoPoly P h (m - 1)).eval x * (orthoPoly P h n).eval x * w x))) t) := by
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
          have hev := congrArg (Polynomial.eval t) hrec
          simp only [eval_mul, eval_X, eval_add, eval_C] at hev
          calc
            t ^ (k + 1) * (orthoPoly P h m).eval t * (orthoPoly P h n).eval t * w t
                = t ^ k * (t * (orthoPoly P h m).eval t) *
                    (orthoPoly P h n).eval t * w t := by ring
            _ = t ^ k * (Real.sqrt (monicRecBeta h (m + 1)) * (orthoPoly P h (m + 1)).eval t +
                  monicRecAlpha s w P h m * (orthoPoly P h m).eval t +
                  Real.sqrt (monicRecBeta h m) * (orthoPoly P h (m - 1)).eval t) *
                  (orthoPoly P h n).eval t * w t := by rw [hev]
            _ = Real.sqrt (monicRecBeta h (m + 1)) *
                  (t ^ k * (orthoPoly P h (m + 1)).eval t * (orthoPoly P h n).eval t * w t) +
                ((fun x ↦ monicRecAlpha s w P h m *
                  (x ^ k * (orthoPoly P h m).eval x * (orthoPoly P h n).eval x * w x)) +
                (fun x ↦ Real.sqrt (monicRecBeta h m) *
                  (x ^ k * (orthoPoly P h (m - 1)).eval x *
                    (orthoPoly P h n).eval x * w x))) t := by
                  dsimp only [Pi.add_apply]; ring
    _ = _ := by
          rw [MeasureTheory.integral_add hint1 (hint2.add hint3)]
          dsimp only [Pi.add_apply]
          rw [MeasureTheory.integral_add hint2 hint3, MeasureTheory.integral_const_mul,
            MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
          ring

/-! ### Normalized Chebyshev `T` recurrence and moments -/

private lemma normalizedChebyshevT_recurrence {m : ℕ} (hm : 2 ≤ m) (t : ℝ) :
    t * TauCeti.normalizedChebyshevT m t =
      (1 / 2) * TauCeti.normalizedChebyshevT (m + 1) t +
        (1 / 2) * TauCeti.normalizedChebyshevT (m - 1) t := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 2 := ⟨m - 2, by omega⟩
  have hT := congrArg (Polynomial.eval t) (Polynomial.Chebyshev.T_add_two (R := ℝ) (r + 1))
  simp only [eval_sub, eval_mul, eval_ofNat, eval_X] at hT
  have hc2 : ((r + 1 : ℤ) + 2) = ((r + 2 + 1 : ℕ) : ℤ) := by push_cast; ring
  have hc1 : ((r + 1 : ℤ) + 1) = ((r + 2 : ℕ) : ℤ) := by push_cast; ring
  have hc0 : (r + 1 : ℤ) = ((r + 2 - 1 : ℕ) : ℤ) := by omega
  rw [hc2, hc1, hc0] at hT
  have hrec :
      t * (Polynomial.Chebyshev.T ℝ ((r + 2 : ℕ) : ℤ)).eval t =
        (1 / 2) * (Polynomial.Chebyshev.T ℝ ((r + 2 + 1 : ℕ) : ℤ)).eval t +
          (1 / 2) * (Polynomial.Chebyshev.T ℝ ((r + 2 - 1 : ℕ) : ℤ)).eval t := by linarith
  have hn1 : TauCeti.chebyshevTNormSq (r + 2) = Real.pi / 2 :=
    TauCeti.chebyshevTNormSq_of_ne_zero (by omega)
  have hn2 : TauCeti.chebyshevTNormSq (r + 2 + 1) = Real.pi / 2 :=
    TauCeti.chebyshevTNormSq_of_ne_zero (by omega)
  have hn0 : TauCeti.chebyshevTNormSq (r + 2 - 1) = Real.pi / 2 :=
    TauCeti.chebyshevTNormSq_of_ne_zero (by omega)
  simp only [TauCeti.normalizedChebyshevT_def, hn0, hn1, hn2]
  calc
    t * ((Polynomial.Chebyshev.T ℝ ((r + 2 : ℕ) : ℤ)).eval t / Real.sqrt (Real.pi / 2))
        = (t * (Polynomial.Chebyshev.T ℝ ((r + 2 : ℕ) : ℤ)).eval t) /
            Real.sqrt (Real.pi / 2) := by ring
    _ = ((1 / 2) * (Polynomial.Chebyshev.T ℝ ((r + 2 + 1 : ℕ) : ℤ)).eval t +
          (1 / 2) * (Polynomial.Chebyshev.T ℝ ((r + 2 - 1 : ℕ) : ℤ)).eval t) /
            Real.sqrt (Real.pi / 2) := by rw [hrec]
    _ = _ := by ring

private lemma integrable_pow_mul_normalizedChebyshevT_mul (k m n : ℕ) :
    MeasureTheory.Integrable
      (fun t ↦ t ^ k * TauCeti.normalizedChebyshevT m t * TauCeti.normalizedChebyshevT n t)
      Polynomial.Chebyshev.measureT :=
  Polynomial.Chebyshev.integrable_measureT
    (((continuous_pow k).mul (TauCeti.continuous_normalizedChebyshevT m)).mul
      (TauCeti.continuous_normalizedChebyshevT n)).continuousOn

private noncomputable def chebShiftMoment (k : ℕ) (j : ℤ) : ℝ :=
  ∫ t,
    t ^ k * TauCeti.normalizedChebyshevT (k + 1 + j.natAbs) t *
      TauCeti.normalizedChebyshevT ((k + 1 + j.natAbs : ℤ) + j).toNat t
    ∂Polynomial.Chebyshev.measureT

private lemma chebShiftMoment_zero (j : ℤ) :
    chebShiftMoment 0 j = if j = 0 then 1 else 0 := by
  unfold chebShiftMoment
  simp only [pow_zero, one_mul, Nat.cast_zero, zero_add]
  rw [TauCeti.integral_normalizedChebyshevT_mul_normalizedChebyshevT_measureT_eq_ite]
  by_cases hj : j = 0
  · simp [hj]
  · simp only [hj, ↓reduceIte, ite_eq_right_iff, one_ne_zero, imp_false]
    omega

private lemma chebShiftMoment_step_of_eq (k : ℕ)
    (ih : ∀ (j : ℤ) {m : ℕ}, k + 1 ≤ m → (k + 1 : ℤ) ≤ (m : ℤ) + j →
      ∫ t,
        t ^ k * TauCeti.normalizedChebyshevT m t *
          TauCeti.normalizedChebyshevT ((m : ℤ) + j).toNat t
        ∂Polynomial.Chebyshev.measureT = chebShiftMoment k j)
    (j : ℤ) (r : ℕ) (hr : k + 2 ≤ r) (hrj : (k + 2 : ℤ) ≤ (r : ℤ) + j) :
    ∫ t,
      t ^ (k + 1) * TauCeti.normalizedChebyshevT r t *
        TauCeti.normalizedChebyshevT ((r : ℤ) + j).toNat t
      ∂Polynomial.Chebyshev.measureT =
    (1 / 2) * chebShiftMoment k (j - 1) + (1 / 2) * chebShiftMoment k (j + 1) := by
  have hint1 := (integrable_pow_mul_normalizedChebyshevT_mul k (r + 1)
    ((r : ℤ) + j).toNat).const_mul (1 / 2 : ℝ)
  have hint2 := (integrable_pow_mul_normalizedChebyshevT_mul k (r - 1)
    ((r : ℤ) + j).toNat).const_mul (1 / 2 : ℝ)
  calc
    ∫ t,
        t ^ (k + 1) * TauCeti.normalizedChebyshevT r t *
          TauCeti.normalizedChebyshevT ((r : ℤ) + j).toNat t
        ∂Polynomial.Chebyshev.measureT
        = ∫ t,
            ((1 / 2) *
                (t ^ k * TauCeti.normalizedChebyshevT (r + 1) t *
                  TauCeti.normalizedChebyshevT ((r : ℤ) + j).toNat t) +
              (1 / 2) *
                (t ^ k * TauCeti.normalizedChebyshevT (r - 1) t *
                  TauCeti.normalizedChebyshevT ((r : ℤ) + j).toNat t))
            ∂Polynomial.Chebyshev.measureT := by
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
          have hrec := normalizedChebyshevT_recurrence (by omega : 2 ≤ r) t
          calc
            t ^ (k + 1) * TauCeti.normalizedChebyshevT r t *
                TauCeti.normalizedChebyshevT ((r : ℤ) + j).toNat t
                = t ^ k * (t * TauCeti.normalizedChebyshevT r t) *
                    TauCeti.normalizedChebyshevT ((r : ℤ) + j).toNat t := by ring
            _ = t ^ k *
                  ((1 / 2) * TauCeti.normalizedChebyshevT (r + 1) t +
                    (1 / 2) * TauCeti.normalizedChebyshevT (r - 1) t) *
                  TauCeti.normalizedChebyshevT ((r : ℤ) + j).toNat t := by rw [hrec]
            _ = _ := by ring
    _ = (1 / 2) * chebShiftMoment k (j - 1) + (1 / 2) * chebShiftMoment k (j + 1) := by
          rw [MeasureTheory.integral_add hint1 hint2, MeasureTheory.integral_const_mul,
            MeasureTheory.integral_const_mul]
          have hidx1 : ((r : ℤ) + j).toNat = ((r : ℤ) + 1 + (j - 1)).toNat := by congr 1; ring
          have hidx2 : ((r : ℤ) + j).toNat = (((r - 1 : ℕ) : ℤ) + (j + 1)).toNat := by
            congr 1; omega
          have h1 := ih (j - 1) (m := r + 1) (by omega) (by push_cast; omega)
          push_cast at h1
          nth_rw 1 [hidx1]
          rw [h1, hidx2, ih (j + 1) (by omega) (by omega)]

private lemma integral_pow_normalizedChebyshevT_eq_chebShiftMoment :
    ∀ (k : ℕ) (j : ℤ) {m : ℕ}, k + 1 ≤ m → (k + 1 : ℤ) ≤ (m : ℤ) + j →
      ∫ t,
        t ^ k * TauCeti.normalizedChebyshevT m t *
          TauCeti.normalizedChebyshevT ((m : ℤ) + j).toNat t
        ∂Polynomial.Chebyshev.measureT = chebShiftMoment k j
  | 0, j, m, hm, hmj => by
    rw [chebShiftMoment_zero]
    simp only [pow_zero, one_mul,
      TauCeti.integral_normalizedChebyshevT_mul_normalizedChebyshevT_measureT_eq_ite]
    by_cases hj : j = 0
    · simp [hj]
    · have hne : m ≠ ((m : ℤ) + j).toNat := by omega
      simp [hj, hne]
  | k + 1, j, m, hm, hmj => by
    have ih := integral_pow_normalizedChebyshevT_eq_chebShiftMoment k
    have habs := neg_abs_le j
    rw [chebShiftMoment_step_of_eq k ih j m hm hmj]
    unfold chebShiftMoment
    exact (chebShiftMoment_step_of_eq k ih j (k + 1 + 1 + j.natAbs) (by omega)
      (by push_cast; omega)).symm

private lemma chebShiftMoment_succ (k : ℕ) (j : ℤ) :
    chebShiftMoment (k + 1) j =
      (1 / 2) * chebShiftMoment k (j - 1) + (1 / 2) * chebShiftMoment k (j + 1) := by
  have habs := neg_abs_le j
  let m : ℕ := k + 2 + j.natAbs
  have hm : k + 2 ≤ m := by omega
  have hmj : (k + 2 : ℤ) ≤ (m : ℤ) + j := by push_cast [m]; omega
  rw [← integral_pow_normalizedChebyshevT_eq_chebShiftMoment (k + 1) j hm hmj]
  exact chebShiftMoment_step_of_eq k
    (fun j' {m'} hm' hmj' ↦ integral_pow_normalizedChebyshevT_eq_chebShiftMoment k j' hm' hmj')
    j m hm hmj

private lemma pow_mem_span_chebyshevT (k : ℕ) :
    (X ^ k : ℝ[X]) ∈
      Submodule.span ℝ ((fun j : ℕ ↦ Polynomial.Chebyshev.T ℝ j) '' Set.Iic k) := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact Submodule.subset_span ⟨0, Set.mem_Iic.mpr le_rfl, by simp⟩
  | succ k ih =>
    rw [pow_succ']
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ih
    · rintro _ ⟨j, hj, rfl⟩
      dsimp only
      have hsub :
          Submodule.span ℝ ((fun i : ℕ ↦ Polynomial.Chebyshev.T ℝ i) '' Set.Iic k) ≤
            Submodule.span ℝ ((fun i : ℕ ↦ Polynomial.Chebyshev.T ℝ i) '' Set.Iic (k + 1)) :=
        Submodule.span_mono (Set.image_mono (Set.Iic_subset_Iic.mpr (Nat.le_succ k)))
      cases j with
      | zero =>
        have hX0 :
            X * Polynomial.Chebyshev.T ℝ (0 : ℕ) = Polynomial.Chebyshev.T ℝ (1 : ℕ) := by simp
        rw [hX0]
        exact Submodule.subset_span ⟨1, Set.mem_Iic.mpr (Nat.succ_le_succ (Nat.zero_le k)), rfl⟩
      | succ r =>
        have hT := Polynomial.Chebyshev.T_add_two (R := ℝ) (r : ℤ)
        have h2 : (2 : ℝ[X]) * X * Polynomial.Chebyshev.T ℝ ((r : ℤ) + 1) =
            (2 : ℝ) • (X * Polynomial.Chebyshev.T ℝ ((r : ℤ) + 1)) := by
          rw [Algebra.smul_def, mul_assoc]; congr 1
        rw [h2] at hT
        have hXr :
            X * Polynomial.Chebyshev.T ℝ ((r : ℤ) + 1) =
              (1 / 2 : ℝ) • Polynomial.Chebyshev.T ℝ ((r : ℤ) + 2) +
                (1 / 2 : ℝ) • Polynomial.Chebyshev.T ℝ (r : ℤ) := by
          calc
            X * Polynomial.Chebyshev.T ℝ ((r : ℤ) + 1)
                = (1 / 2 : ℝ) • ((2 : ℝ) • (X * Polynomial.Chebyshev.T ℝ ((r : ℤ) + 1))) := by
                  rw [smul_smul]; norm_num
            _ = (1 / 2 : ℝ) •
                  (Polynomial.Chebyshev.T ℝ ((r : ℤ) + 2) + Polynomial.Chebyshev.T ℝ (r : ℤ)) := by
                  congr 1; exact eq_add_of_sub_eq hT.symm
            _ = _ := smul_add _ _ _
        push_cast; rw [hXr]
        refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
        · exact Submodule.subset_span
            ⟨r + 2, Set.mem_Iic.mpr (Nat.succ_le_succ (Set.mem_Iic.mp hj)), rfl⟩
        · exact hsub (Submodule.subset_span
            ⟨r, Set.mem_Iic.mpr (Nat.le_of_succ_le (Set.mem_Iic.mp hj)), rfl⟩)
    · simp
    · intro u v _ _ hu hv
      rw [mul_add]; exact Submodule.add_mem _ hu hv
    · intro c u _ hu
      rw [Algebra.mul_smul_comm]; exact Submodule.smul_mem _ c hu

private lemma integral_pow_mul_eval_T_eq_zero {k m : ℕ} (hkm : k < m) :
    ∫ t, t ^ k * (Polynomial.Chebyshev.T ℝ m).eval t ∂Polynomial.Chebyshev.measureT = 0 := by
  have h0 :
      (fun t : ℝ ↦ t ^ k * (Polynomial.Chebyshev.T ℝ m).eval t) =
        fun t ↦ (X ^ k).eval t * (Polynomial.Chebyshev.T ℝ m).eval t := by
    ext t; simp
  rw [h0]
  refine Submodule.span_induction (hx := pow_mem_span_chebyshevT k)
    (p := fun (p : ℝ[X]) _ ↦
      ∫ t, p.eval t * (Polynomial.Chebyshev.T ℝ m).eval t ∂Polynomial.Chebyshev.measureT = 0)
    ?_ ?_ ?_ ?_
  · rintro _ ⟨j, hj, rfl⟩
    have hjle : j ≤ k := Set.mem_Iic.mp hj
    rw [TauCeti.integral_eval_T_real_mul_eval_T_real_measureT_eq_ite]
    simp [show j ≠ m by omega]
  · simp
  · intro u v _ _ hu hv
    have hintu := Polynomial.Chebyshev.integrable_measureT
      (u.continuous.mul (Polynomial.Chebyshev.T ℝ m).continuous).continuousOn
    have hintv := Polynomial.Chebyshev.integrable_measureT
      (v.continuous.mul (Polynomial.Chebyshev.T ℝ m).continuous).continuousOn
    calc
      ∫ t, (u + v).eval t * (Polynomial.Chebyshev.T ℝ m).eval t ∂Polynomial.Chebyshev.measureT
          = ∫ t, (u.eval t * (Polynomial.Chebyshev.T ℝ m).eval t +
              v.eval t * (Polynomial.Chebyshev.T ℝ m).eval t) ∂Polynomial.Chebyshev.measureT := by
            refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
            simp only [eval_add]; ring
      _ = 0 := by
            have had := MeasureTheory.integral_add hintu hintv
            simp only [Pi.mul_apply] at had
            rw [had, hu, hv, add_zero]
  · intro c u _ hu
    calc
      ∫ t, (c • u).eval t * (Polynomial.Chebyshev.T ℝ m).eval t ∂Polynomial.Chebyshev.measureT
          = ∫ t, c * (u.eval t * (Polynomial.Chebyshev.T ℝ m).eval t)
              ∂Polynomial.Chebyshev.measureT := by
            refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
            simp only [eval_smul, smul_eq_mul]; ring
      _ = 0 := by rw [MeasureTheory.integral_const_mul, hu, mul_zero]

private lemma chebShiftMoment_zero_offset (k : ℕ) :
    chebShiftMoment k 0 = (Real.pi)⁻¹ * ∫ t, t ^ k ∂Polynomial.Chebyshev.measureT := by
  have htoNat : ((k : ℤ) + 1).toNat = k + 1 := by omega
  unfold chebShiftMoment
  simp only [Int.natAbs_zero, add_zero, CharP.cast_eq_zero, htoNat]
  have hn : TauCeti.chebyshevTNormSq (k + 1) = Real.pi / 2 :=
    TauCeti.chebyshevTNormSq_of_ne_zero (Nat.succ_ne_zero k)
  have hTsq :
      2 * (Polynomial.Chebyshev.T ℝ (k + 1)) ^ 2 =
        Polynomial.Chebyshev.T ℝ (2 * (k + 1)) + 1 := by
    have hmul := Polynomial.Chebyshev.T_mul_T (R := ℝ) (k + 1) (k + 1)
    have hsub : ((k + 1 : ℤ) - (k + 1 : ℤ)) = 0 := sub_self _
    have hadd : ((k + 1 : ℤ) + (k + 1 : ℤ)) = (2 * (k + 1) : ℕ) := by push_cast; ring
    rw [hsub, hadd, Polynomial.Chebyshev.T_zero] at hmul
    calc
      2 * (Polynomial.Chebyshev.T ℝ (k + 1)) ^ 2
          = 2 * Polynomial.Chebyshev.T ℝ (k + 1) * Polynomial.Chebyshev.T ℝ (k + 1) := by ring
      _ = Polynomial.Chebyshev.T ℝ (2 * (k + 1)) + 1 := hmul
  have hint1 :
      MeasureTheory.Integrable
        (fun t ↦ (Real.pi)⁻¹ * (t ^ k * (Polynomial.Chebyshev.T ℝ (2 * (k + 1))).eval t))
        Polynomial.Chebyshev.measureT :=
    (Polynomial.Chebyshev.integrable_measureT
      ((continuous_pow k).mul
        (Polynomial.Chebyshev.T ℝ (2 * (k + 1))).continuous).continuousOn).const_mul _
  have hint2 :
      MeasureTheory.Integrable (fun t ↦ (Real.pi)⁻¹ * t ^ k) Polynomial.Chebyshev.measureT :=
    (Polynomial.Chebyshev.integrable_measureT (continuous_pow k).continuousOn).const_mul _
  calc
    ∫ t,
        t ^ k * TauCeti.normalizedChebyshevT (k + 1) t *
          TauCeti.normalizedChebyshevT (k + 1) t ∂Polynomial.Chebyshev.measureT
        = ∫ t,
            ((Real.pi)⁻¹ * (t ^ k * (Polynomial.Chebyshev.T ℝ (2 * (k + 1))).eval t) +
              (Real.pi)⁻¹ * t ^ k) ∂Polynomial.Chebyshev.measureT := by
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
          simp only [TauCeti.normalizedChebyshevT_def, hn]
          have hsq : Real.sqrt (Real.pi / 2) * Real.sqrt (Real.pi / 2) = Real.pi / 2 :=
            Real.mul_self_sqrt (by positivity)
          have hev := congrArg (Polynomial.eval t) hTsq
          simp only [eval_mul, eval_ofNat, eval_pow, eval_add, eval_one] at hev
          have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
          calc
            t ^ k * ((Polynomial.Chebyshev.T ℝ (k + 1)).eval t / Real.sqrt (Real.pi / 2)) *
                ((Polynomial.Chebyshev.T ℝ (k + 1)).eval t / Real.sqrt (Real.pi / 2))
                = t ^ k * (((Polynomial.Chebyshev.T ℝ (k + 1)).eval t) ^ 2 /
                    (Real.sqrt (Real.pi / 2) * Real.sqrt (Real.pi / 2))) := by ring
            _ = t ^ k * (((Polynomial.Chebyshev.T ℝ (k + 1)).eval t) ^ 2 / (Real.pi / 2)) := by
                  rw [hsq]
            _ = (Real.pi)⁻¹ * (t ^ k * (2 * ((Polynomial.Chebyshev.T ℝ (k + 1)).eval t) ^ 2)) := by
                  field_simp [hpi]
            _ = (Real.pi)⁻¹ * (t ^ k * ((Polynomial.Chebyshev.T ℝ (2 * (k + 1))).eval t + 1)) := by
                  rw [hev]
            _ = _ := by ring
    _ = (Real.pi)⁻¹ * ∫ t, t ^ k ∂Polynomial.Chebyshev.measureT := by
          have hc : 2 * ((k : ℤ) + 1) = ((2 * (k + 1) : ℕ) : ℤ) := by push_cast; ring
          rw [MeasureTheory.integral_add hint1 hint2, MeasureTheory.integral_const_mul,
            MeasureTheory.integral_const_mul, hc, integral_pow_mul_eval_T_eq_zero (by omega),
            mul_zero, zero_add]

/-! ### Convergence on monomials and polynomials -/

private lemma tendsto_integral_pow_orthoPoly_shift {s : Set ℝ} {w : ℝ → ℝ}
    {P : ℕ → ℝ[X]} {h : ℕ → ℝ} (hO : IsMonicOrthogonalOn s w P h)
    (ha : Filter.Tendsto (fun n ↦ Real.sqrt (monicRecBeta h n)) Filter.atTop (nhds (1 / 2)))
    (hb : Filter.Tendsto (monicRecAlpha s w P h) Filter.atTop (nhds 0)) :
    ∀ (k : ℕ) (j : ℤ),
      Filter.Tendsto
        (fun n : ℕ ↦
          ∫ t in s,
            t ^ k * (orthoPoly P h n).eval t *
              (orthoPoly P h ((n : ℤ) + j).toNat).eval t * w t)
        Filter.atTop (nhds (chebShiftMoment k j))
  | 0, j => by
    rw [chebShiftMoment_zero]
    refine tendsto_atTop_of_eventually_const (i₀ := j.natAbs) fun n hn ↦ ?_
    simp only [pow_zero, one_mul, integral_orthoPoly_mul_eq_ite hO]
    by_cases hj : j = 0
    · simp [hj]
    · have hne : n ≠ ((n : ℤ) + j).toNat := by omega
      simp [hj, hne]
  | k + 1, j => by
    rw [chebShiftMoment_succ]
    have ha1 := ha.comp (Filter.tendsto_add_atTop_nat 1)
    have hI1 :=
      (tendsto_integral_pow_orthoPoly_shift hO ha hb k (j - 1)).comp
        (Filter.tendsto_add_atTop_nat 1)
    have hI0 := tendsto_integral_pow_orthoPoly_shift hO ha hb k j
    have hIm1 :=
      (tendsto_integral_pow_orthoPoly_shift hO ha hb k (j + 1)).comp
        (Filter.tendsto_sub_atTop_nat 1)
    have hlim := ((ha1.mul hI1).add (hb.mul hI0)).add (ha.mul hIm1)
    have hval :
        ((1 / 2) * chebShiftMoment k (j - 1) + 0 * chebShiftMoment k j) +
          (1 / 2) * chebShiftMoment k (j + 1) =
        (1 / 2) * chebShiftMoment k (j - 1) + (1 / 2) * chebShiftMoment k (j + 1) := by ring
    rw [hval] at hlim
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (j.natAbs + 1)] with n hn
    simp only [Function.comp_apply]
    rw [integral_pow_succ_orthoPoly hO k n ((n : ℤ) + j).toNat]
    have hidx1 : ((n : ℤ) + j).toNat = (((n + 1 : ℕ) : ℤ) + (j - 1)).toNat := by
      congr 1; push_cast; ring
    have hidx2 : ((n : ℤ) + j).toNat = (((n - 1 : ℕ) : ℤ) + (j + 1)).toNat := by
      congr 1; omega
    rw [← hidx1, ← hidx2]

private lemma tendsto_integral_pow_orthoPoly_sq {s : Set ℝ} {w : ℝ → ℝ}
    {P : ℕ → ℝ[X]} {h : ℕ → ℝ} (hO : IsMonicOrthogonalOn s w P h)
    (ha : Filter.Tendsto (fun n ↦ Real.sqrt (monicRecBeta h n)) Filter.atTop (nhds (1 / 2)))
    (hb : Filter.Tendsto (monicRecAlpha s w P h) Filter.atTop (nhds 0)) (k : ℕ) :
    Filter.Tendsto
      (fun n : ℕ ↦ ∫ t in s, t ^ k * ((orthoPoly P h n).eval t) ^ 2 * w t)
      Filter.atTop
      (nhds ((Real.pi)⁻¹ * ∫ t, t ^ k ∂Polynomial.Chebyshev.measureT)) := by
  have h0 := tendsto_integral_pow_orthoPoly_shift hO ha hb k 0
  rw [chebShiftMoment_zero_offset] at h0
  refine h0.congr fun n ↦ ?_
  simp only [add_zero, Int.toNat_natCast, sq, mul_assoc]

private lemma tendsto_integral_poly_orthoPoly_sq {s : Set ℝ} {w : ℝ → ℝ}
    {P : ℕ → ℝ[X]} {h : ℕ → ℝ} (hO : IsMonicOrthogonalOn s w P h)
    (ha : Filter.Tendsto (fun n ↦ Real.sqrt (monicRecBeta h n)) Filter.atTop (nhds (1 / 2)))
    (hb : Filter.Tendsto (monicRecAlpha s w P h) Filter.atTop (nhds 0)) (Q : ℝ[X]) :
    Filter.Tendsto
      (fun n : ℕ ↦ ∫ t in s, Q.eval t * ((orthoPoly P h n).eval t) ^ 2 * w t)
      Filter.atTop
      (nhds ((Real.pi)⁻¹ * ∫ t, Q.eval t ∂Polynomial.Chebyshev.measureT)) := by
  have hsum_gen : ∀ S : Finset ℕ,
      Filter.Tendsto
        (fun n : ℕ ↦
          ∑ k ∈ S, Q.coeff k * ∫ t in s, t ^ k * ((orthoPoly P h n).eval t) ^ 2 * w t)
        Filter.atTop
        (nhds (∑ k ∈ S,
          Q.coeff k * ((Real.pi)⁻¹ * ∫ t, t ^ k ∂Polynomial.Chebyshev.measureT))) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S haS ih =>
      simp only [Finset.sum_insert haS]
      exact ((tendsto_integral_pow_orthoPoly_sq hO ha hb a).const_mul (Q.coeff a)).add ih
  have hsum := hsum_gen (Finset.range (Q.natDegree + 1))
  have hR :
      ∑ k ∈ Finset.range (Q.natDegree + 1),
        Q.coeff k * ((Real.pi)⁻¹ * ∫ t, t ^ k ∂Polynomial.Chebyshev.measureT) =
      (Real.pi)⁻¹ * ∫ t, Q.eval t ∂Polynomial.Chebyshev.measureT := by
    have hfun :
        (fun t ↦ Q.eval t) =
          fun t ↦ ∑ k ∈ Finset.range (Q.natDegree + 1), Q.coeff k * t ^ k := by
      ext t; exact Q.eval_eq_sum_range t
    rw [hfun, MeasureTheory.integral_finsetSum, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [MeasureTheory.integral_const_mul]; ring
    · intro k _
      exact (Polynomial.Chebyshev.integrable_measureT
        (continuous_pow k).continuousOn).const_mul _
  rw [hR] at hsum
  refine hsum.congr fun n ↦ ?_
  have hfun :
      (fun t ↦ Q.eval t * ((orthoPoly P h n).eval t) ^ 2 * w t) =
        fun t ↦
          ∑ k ∈ Finset.range (Q.natDegree + 1),
            Q.coeff k * (t ^ k * ((orthoPoly P h n).eval t) ^ 2 * w t) := by
    ext t
    rw [Q.eval_eq_sum_range t, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hfun, MeasureTheory.integral_finsetSum]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [MeasureTheory.integral_const_mul]
  · intro k _
    have hint := integrableOn_pow_mul_orthoPoly_mul_orthoPoly hO k n n
    convert hint.const_mul (Q.coeff k) using 2
    simp only [sq]; ring

/-! ### Stone--Weierstrass approximation and weight nonnegativity -/

private noncomputable def polySubalgebraOnIcc : Subalgebra ℝ C(Set.Icc (-1 : ℝ) 1, ℝ) where
  carrier :=
    Set.range fun Q : ℝ[X] ↦
      (⟨fun x : Set.Icc (-1 : ℝ) 1 ↦ Q.eval x, Q.continuous.comp continuous_subtype_val⟩ :
        C(Set.Icc (-1 : ℝ) 1, ℝ))
  mul_mem' := by rintro _ _ ⟨Q₁, rfl⟩ ⟨Q₂, rfl⟩; exact ⟨Q₁ * Q₂, by ext x; simp⟩
  one_mem' := ⟨1, by ext x; simp⟩
  add_mem' := by rintro _ _ ⟨Q₁, rfl⟩ ⟨Q₂, rfl⟩; exact ⟨Q₁ + Q₂, by ext x; simp⟩
  zero_mem' := ⟨0, by ext x; simp⟩
  algebraMap_mem' r := ⟨C r, by ext x; simp⟩

private lemma polySubalgebraOnIcc_separatesPoints :
    polySubalgebraOnIcc.SeparatesPoints := by
  intro x y hxy
  refine ⟨fun z ↦ (z : ℝ),
    ⟨⟨fun z ↦ (z : ℝ), continuous_subtype_val⟩, ⟨X, by ext z; simp⟩, rfl⟩, ?_⟩
  exact Subtype.coe_ne_coe.mpr hxy

private lemma exists_poly_approx_on_Icc {f : ℝ → ℝ} (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : ℝ[X], ∀ t ∈ Set.Icc (-1 : ℝ) 1, |Q.eval t - f t| < ε := by
  let fIcc : C(Set.Icc (-1 : ℝ) 1, ℝ) := ⟨fun x ↦ f x, hf.comp continuous_subtype_val⟩
  obtain ⟨⟨g, Q, hgQ⟩, hdist⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
      polySubalgebraOnIcc polySubalgebraOnIcc_separatesPoints fIcc ε hε
  refine ⟨Q, fun t ht ↦ ?_⟩
  have hpt : ‖g ⟨t, ht⟩ - fIcc ⟨t, ht⟩‖ ≤ ‖g - fIcc‖ :=
    ContinuousMap.norm_coe_le_norm (g - fIcc) ⟨t, ht⟩
  have heq : g ⟨t, ht⟩ = Q.eval t := by
    have hcongr := congrArg (fun φ : C(Set.Icc (-1 : ℝ) 1, ℝ) ↦ φ ⟨t, ht⟩) hgQ
    simpa using hcongr.symm
  rw [← heq]
  simpa [Real.norm_eq_abs, fIcc] using lt_of_le_of_lt hpt hdist

private lemma integrableOn_continuous_mul_weight {w : ℝ → ℝ}
    (hInt0 : MeasureTheory.IntegrableOn w (Set.Icc (-1 : ℝ) 1))
    {g : ℝ → ℝ} (hg : Continuous g) :
    MeasureTheory.IntegrableOn (fun t ↦ g t * w t) (Set.Icc (-1 : ℝ) 1) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuousOn
  exact hInt0.bdd_mul hg.aestronglyMeasurable.restrict
    (ae_restrict_of_forall_mem measurableSet_Icc hM)

private lemma integral_nonneg_continuous_mul_weight_nonneg {w : ℝ → ℝ}
    (hInt0 : MeasureTheory.IntegrableOn w (Set.Icc (-1 : ℝ) 1))
    (hPos : ∀ Q : ℝ[X], Q ≠ 0 → 0 < ∫ t in Set.Icc (-1 : ℝ) 1, (Q.eval t) ^ 2 * w t)
    {g : ℝ → ℝ} (hg : Continuous g) (hg0 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ g t) :
    0 ≤ ∫ t in Set.Icc (-1 : ℝ) 1, g t * w t := by
  by_contra hlt
  push Not at hlt
  set η : ℝ := -(∫ t in Set.Icc (-1 : ℝ) 1, g t * w t)
  have hη : 0 < η := neg_pos.mpr hlt
  let r : ℝ → ℝ := fun t ↦ Real.sqrt (g t)
  have hr : Continuous r := hg.sqrt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hr.continuousOn
  set B : ℝ := max M 0 + 1
  have hB : 0 < B := by positivity
  have habs_int :
      MeasureTheory.IntegrableOn (fun t ↦ |w t|) (Set.Icc (-1 : ℝ) 1) := hInt0.norm
  set W : ℝ := ∫ t in Set.Icc (-1 : ℝ) 1, |w t|
  have hW : 0 ≤ W :=
    MeasureTheory.setIntegral_nonneg measurableSet_Icc fun t _ ↦ abs_nonneg (w t)
  set δ : ℝ := min 1 (η / (2 * (2 * B + 1) * (W + 1)))
  have hδ : 0 < δ := by positivity
  obtain ⟨Q, hQ⟩ := exists_poly_approx_on_Icc hr hδ
  have hQ_nonneg : 0 ≤ ∫ t in Set.Icc (-1 : ℝ) 1, (Q.eval t) ^ 2 * w t := by
    by_cases hQ0 : Q = 0
    · simp [hQ0]
    · exact (hPos Q hQ0).le
  have hdiff_le :
      ∀ t ∈ Set.Icc (-1 : ℝ) 1, |(Q.eval t) ^ 2 * w t - g t * w t| ≤
        (δ * (2 * B + 1)) * |w t| := by
    intro t ht
    have hrt : |r t| ≤ B := by
      have h1 : |r t| ≤ M := by simpa [Real.norm_eq_abs] using hM t ht
      linarith [le_max_left M 0]
    have hQt : |Q.eval t| ≤ B + 1 := by
      have h1 : |Q.eval t - r t| < δ := hQ t ht
      have h2 : δ ≤ 1 := min_le_left _ _
      have h3 : |Q.eval t| ≤ |Q.eval t - r t| + |r t| := by
        simpa [sub_add_cancel] using abs_add_le (Q.eval t - r t) (r t)
      linarith
    have hsub : |(Q.eval t) ^ 2 - g t| ≤ δ * (2 * B + 1) := by
      rw [← Real.sq_sqrt (hg0 t ht)]
      have hfac : (Q.eval t) ^ 2 - (r t) ^ 2 = (Q.eval t - r t) * (Q.eval t + r t) := by ring
      rw [hfac, abs_mul]
      have hsum : |Q.eval t + r t| ≤ 2 * B + 1 := by
        have htri : |Q.eval t + r t| ≤ |Q.eval t| + |r t| := abs_add_le _ _
        linarith
      exact mul_le_mul (hQ t ht).le hsum (abs_nonneg _) hδ.le
    calc
      |(Q.eval t) ^ 2 * w t - g t * w t|
          = |(Q.eval t) ^ 2 - g t| * |w t| := by rw [← sub_mul, abs_mul]
      _ ≤ (δ * (2 * B + 1)) * |w t| :=
            mul_le_mul_of_nonneg_right hsub (abs_nonneg (w t))
  have hg_int : MeasureTheory.IntegrableOn (fun t ↦ g t * w t) (Set.Icc (-1 : ℝ) 1) :=
    integrableOn_continuous_mul_weight hInt0 hg
  have hQ2_int : MeasureTheory.IntegrableOn (fun t ↦ (Q.eval t) ^ 2 * w t) (Set.Icc (-1 : ℝ) 1) :=
    integrableOn_continuous_mul_weight hInt0 (Q.continuous.pow 2)
  have hint_diff :
      |∫ t in Set.Icc (-1 : ℝ) 1, ((Q.eval t) ^ 2 * w t - g t * w t)| ≤ (δ * (2 * B + 1)) * W :=
    calc
      |∫ t in Set.Icc (-1 : ℝ) 1, ((Q.eval t) ^ 2 * w t - g t * w t)|
          ≤ ∫ t in Set.Icc (-1 : ℝ) 1, |(Q.eval t) ^ 2 * w t - g t * w t| :=
            MeasureTheory.abs_integral_le_integral_abs
      _ ≤ ∫ t in Set.Icc (-1 : ℝ) 1, (δ * (2 * B + 1)) * |w t| := by
            refine MeasureTheory.setIntegral_mono_on (hQ2_int.sub hg_int).abs
              (habs_int.const_mul _) measurableSet_Icc hdiff_le
      _ = (δ * (2 * B + 1)) * W := MeasureTheory.integral_const_mul _ _
  rw [MeasureTheory.integral_sub hQ2_int hg_int] at hint_diff
  have hδ_bound : (δ * (2 * B + 1)) * W ≤ η / 2 := by
    have h1 : δ ≤ η / (2 * (2 * B + 1) * (W + 1)) := min_le_right _ _
    have hpos_den : 0 < 2 * (2 * B + 1) * (W + 1) := by positivity
    have h2 : δ * (2 * B + 1) * (W + 1) ≤ η / 2 :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity))
        (by positivity)).trans_eq (by field_simp [hpos_den.ne'])
    have hnn : 0 ≤ δ * (2 * B + 1) := by positivity
    nlinarith
  have habs_val :
      |(∫ t in Set.Icc (-1 : ℝ) 1, (Q.eval t) ^ 2 * w t) -
        (∫ t in Set.Icc (-1 : ℝ) 1, g t * w t)| =
      (∫ t in Set.Icc (-1 : ℝ) 1, (Q.eval t) ^ 2 * w t) + η := by
    rw [show (∫ t in Set.Icc (-1 : ℝ) 1, (Q.eval t) ^ 2 * w t) -
        (∫ t in Set.Icc (-1 : ℝ) 1, g t * w t) =
      (∫ t in Set.Icc (-1 : ℝ) 1, (Q.eval t) ^ 2 * w t) + η by simp [η]; ring]
    exact abs_of_nonneg (by linarith)
  rw [habs_val] at hint_diff
  linarith

private lemma abs_indicator_sub_clamp_le (E : Set ℝ) (y t : ℝ) :
    |E.indicator (fun _ ↦ (1 : ℝ)) t - min (max y 0) 1| ≤
      |E.indicator (fun _ ↦ (1 : ℝ)) t - y| := by
  by_cases ht : t ∈ E
  · simp only [Set.indicator_of_mem ht]
    rcases le_total y 0 with hy0 | hy0
    · rw [max_eq_right hy0, min_eq_left zero_le_one, sub_zero,
        abs_of_nonneg zero_le_one, abs_of_nonneg (by linarith)]
      linarith
    · rw [max_eq_left hy0]
      rcases le_total y 1 with hy1 | hy1
      · rw [min_eq_left hy1]
      · rw [min_eq_right hy1, sub_self, abs_zero]; exact abs_nonneg _
  · simp only [Set.indicator_of_notMem ht, zero_sub, abs_neg]
    rcases le_total y 0 with hy0 | hy0
    · rw [max_eq_right hy0, min_eq_left zero_le_one, abs_zero]; exact abs_nonneg _
    · rw [max_eq_left hy0]
      rcases le_total y 1 with hy1 | hy1
      · rw [min_eq_left hy1]
      · rw [min_eq_right hy1, abs_of_nonneg zero_le_one, abs_of_nonneg (by linarith)]
        linarith

private lemma ae_nonneg_weight_of_pos_poly_sq {w : ℝ → ℝ}
    (hInt0 : MeasureTheory.IntegrableOn w (Set.Icc (-1 : ℝ) 1))
    (hPos : ∀ Q : ℝ[X], Q ≠ 0 → 0 < ∫ t in Set.Icc (-1 : ℝ) 1, (Q.eval t) ^ 2 * w t) :
    0 ≤ᵐ[volume.restrict (Set.Icc (-1 : ℝ) 1)] w := by
  let μ : Measure ℝ := volume.restrict (Set.Icc (-1 : ℝ) 1)
  have hμ_fin : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  refine MeasureTheory.ae_nonneg_of_forall_setIntegral_nonneg hInt0 fun E hE _ ↦ ?_
  let indE : ℝ → ℝ := E.indicator (fun _ ↦ (1 : ℝ))
  have hindE : MeasureTheory.Integrable indE μ := (integrable_const (1 : ℝ)).indicator hE
  have hseq :
      ∃ g : ℕ → ℝ → ℝ,
        (∀ n, Continuous (g n)) ∧
        (∀ n t, 0 ≤ g n t ∧ g n t ≤ 1) ∧
        ∀ n, ∫ t, |indE t - g n t| ∂μ ≤ 1 / ((n : ℝ) + 1) := by
    choose g₀ _ hg₀_int hg₀_cont hg₀_mem using fun n : ℕ ↦
      hindE.exists_hasCompactSupport_integral_sub_le (ε := 1 / ((n : ℝ) + 1)) (by positivity)
    refine ⟨fun n t ↦ min (max (g₀ n t) 0) 1,
      fun n ↦ ((hg₀_cont n).max continuous_const).min continuous_const,
      fun n t ↦ ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩,
      fun n ↦ ?_⟩
    refine le_trans ?_ (hg₀_int n)
    refine MeasureTheory.integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
      (by simpa [Real.norm_eq_abs] using (hindE.sub (hg₀_mem n)).norm)
      (Filter.Eventually.of_forall fun t ↦ abs_indicator_sub_clamp_le E (g₀ n t) t)
  obtain ⟨g, hg_cont, hg_bnd, hg_l1⟩ := hseq
  have h_eLp :
      Filter.Tendsto (fun n ↦ MeasureTheory.eLpNorm (g n - indE) 1 μ)
        Filter.atTop (nhds 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε.toReal)
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    have hg_int : MeasureTheory.Integrable (g n) μ := by
      refine MeasureTheory.Integrable.of_bound (hg_cont n).aestronglyMeasurable 1 ?_
      refine Filter.Eventually.of_forall fun t ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (hg_bnd n t).1]
      exact (hg_bnd n t).2
    rw [MeasureTheory.eLpNorm_one_eq_lintegral_eNorm (hg_int.sub hindE).aestronglyMeasurable,
      ← MeasureTheory.ofReal_integral_norm_eq_lintegral_eNorm (hg_int.sub hindE)]
    have hnorm_eq : ∫ t, ‖(g n - indE) t‖ ∂μ = ∫ t, |indE t - g n t| ∂μ := by
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
      simp [Real.norm_eq_abs, abs_sub_comm]
    rw [hnorm_eq]
    by_cases hε_top : ε = ⊤
    · subst hε_top; exact le_top
    · rw [← ENNReal.ofReal_toReal hε_top, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg]
      have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h1 : 1 / ((n : ℝ) + 1) ≤ ε.toReal := by
        rw [div_le_iff₀ hn_pos]
        have hN_le : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
        have h2 : 1 < (N : ℝ) * ε.toReal := (div_lt_iff₀ hε_pos).mp hN
        nlinarith
      exact (hg_l1 n).trans h1
  have h_in_meas : MeasureTheory.TendstoInMeasure μ g Filter.atTop indE :=
    MeasureTheory.tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero h_eLp
  obtain ⟨φ, _, h_ae⟩ := h_in_meas.exists_seq_tendsto_ae
  have hdct :
      Filter.Tendsto (fun k ↦ ∫ t in Set.Icc (-1 : ℝ) 1, g (φ k) t * w t)
        Filter.atTop (nhds (∫ t in Set.Icc (-1 : ℝ) 1, indE t * w t)) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun t ↦ |w t|)
      (fun k ↦ (hg_cont (φ k)).aestronglyMeasurable.mul hInt0.aestronglyMeasurable)
      hInt0.norm
      (fun k ↦ Filter.Eventually.of_forall fun t ↦ ?_)
      (h_ae.mono fun t ht ↦ ht.mul_const (w t))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_bnd (φ k) t).1]
    simpa using mul_le_mul_of_nonneg_right (hg_bnd (φ k) t).2 (abs_nonneg (w t))
  have hnonneg_k : ∀ k, 0 ≤ ∫ t in Set.Icc (-1 : ℝ) 1, g (φ k) t * w t := fun k ↦
    integral_nonneg_continuous_mul_weight_nonneg hInt0 hPos (hg_cont (φ k))
      fun t _ ↦ (hg_bnd (φ k) t).1
  have hlim_nonneg : 0 ≤ ∫ t in Set.Icc (-1 : ℝ) 1, indE t * w t :=
    ge_of_tendsto' hdct hnonneg_k
  have hind_eq : ∫ t in Set.Icc (-1 : ℝ) 1, indE t * w t = ∫ t in E, w t ∂μ := by
    have hfun : (fun t ↦ indE t * w t) = E.indicator w := by
      ext t; by_cases ht : t ∈ E <;> simp [indE, ht]
    rw [hfun, MeasureTheory.integral_indicator hE]
  rwa [hind_eq] at hlim_nonneg

/-! ### Main weak arcsine convergence theorems -/

/-- **Nevai's Class $M(1, 0)$ Weak Arcsine Convergence Theorem**: for any probability weight `w`
on `[-1, 1]` with finite moments and strictly positive quadratic forms whose Gram--Schmidt
orthonormal polynomials `p_n` have Jacobi recurrence coefficients `a_n → 1/2` and `b_n → 0`, the
probability measures `p_n(t)^2 w(t) dt` on `[-1, 1]` converge weakly to the normalized Chebyshev
(arcsine) measure `π⁻¹ (1 - t^2)^{-1/2} dt`. -/
theorem tendsto_integral_orthonormal_sq_mul_weight_arcsine
    {w : ℝ → ℝ}
    (hInt : ∀ k : ℕ, MeasureTheory.IntegrableOn (fun t ↦ t ^ k * w t) (Set.Icc (-1) 1))
    (hPos : ∀ Q : ℝ[X], Q ≠ 0 → 0 < ∫ t in Set.Icc (-1) 1, (Q.eval t) ^ 2 * w t)
    (hMass : ∫ t in Set.Icc (-1) 1, w t = 1)
    (ha : Filter.Tendsto
      (fun n ↦ Real.sqrt (monicRecBeta (gramSchmidtNormSq (Set.Icc (-1) 1) w) n))
      Filter.atTop (nhds (1 / 2)))
    (hb : Filter.Tendsto
      (monicRecAlpha (Set.Icc (-1) 1) w
        (gramSchmidtMonicPoly (Set.Icc (-1) 1) w)
        (gramSchmidtNormSq (Set.Icc (-1) 1) w))
      Filter.atTop (nhds 0))
    {f : ℝ → ℝ} (hf : Continuous f) :
    Filter.Tendsto
      (fun n : ℕ ↦
        ∫ t in Set.Icc (-1) 1,
          f t *
            ((C ((Real.sqrt (gramSchmidtNormSq (Set.Icc (-1) 1) w n))⁻¹) *
              gramSchmidtMonicPoly (Set.Icc (-1) 1) w n).eval t) ^ 2 * w t)
      Filter.atTop
      (nhds ((Real.pi)⁻¹ * ∫ t, f t ∂Polynomial.Chebyshev.measureT)) := by
  let s : Set ℝ := Set.Icc (-1 : ℝ) 1
  let P := gramSchmidtMonicPoly s w
  let h := gramSchmidtNormSq s w
  have hO : IsMonicOrthogonalOn s w P h := isMonicOrthogonalOn_gramSchmidt s w hInt hPos
  have hInt0 : MeasureTheory.IntegrableOn w s := by simpa using hInt 0
  have _hh0 : h 0 = 1 := by
    rw [← hO.integral_sq_eq 0, hO.poly_zero_eq_one]; simpa [s] using hMass
  have hw_nn : 0 ≤ᵐ[volume.restrict s] w := ae_nonneg_weight_of_pos_poly_sq hInt0 hPos
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨Q, hQ⟩ := exists_poly_approx_on_Icc hf (by linarith : 0 < ε / 3)
  have hpoly_lim := tendsto_integral_poly_orthoPoly_sq hO ha hb Q
  rw [Metric.tendsto_atTop] at hpoly_lim
  obtain ⟨N, hN⟩ := hpoly_lim (ε / 3) (by linarith)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hsq_int : MeasureTheory.IntegrableOn (fun t ↦ ((orthoPoly P h n).eval t) ^ 2 * w t) s := by
    convert hO.integrableOn_eval_mul_eval_mul_weight (orthoPoly P h n) (orthoPoly P h n) using 2
    simp only [sq]
  have hfn_int :
      MeasureTheory.IntegrableOn (fun t ↦ f t * ((orthoPoly P h n).eval t) ^ 2 * w t) s := by
    have hfun : (fun t ↦ f t * ((orthoPoly P h n).eval t) ^ 2 * w t) =
        fun t ↦ f t * (((orthoPoly P h n).eval t) ^ 2 * w t) := by ext t; ring
    rw [hfun]
    obtain ⟨Mf, hMf⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
    exact hsq_int.bdd_mul hf.aestronglyMeasurable.restrict
      (ae_restrict_of_forall_mem measurableSet_Icc hMf)
  have hQn_int :
      MeasureTheory.IntegrableOn (fun t ↦ Q.eval t * ((orthoPoly P h n).eval t) ^ 2 * w t) s := by
    convert hO.integrableOn_eval_mul_eval_mul_weight (Q * orthoPoly P h n) (orthoPoly P h n) using 2
    simp only [eval_mul, sq]; ring
  have hleft_bound :
      dist (∫ t in s, f t * ((orthoPoly P h n).eval t) ^ 2 * w t)
        (∫ t in s, Q.eval t * ((orthoPoly P h n).eval t) ^ 2 * w t) ≤ ε / 3 := by
    rw [Real.dist_eq, ← MeasureTheory.integral_sub hfn_int hQn_int]
    have hsub_eq :
        (fun t ↦
          f t * ((orthoPoly P h n).eval t) ^ 2 * w t -
            Q.eval t * ((orthoPoly P h n).eval t) ^ 2 * w t) =
        fun t ↦ (f t - Q.eval t) * (((orthoPoly P h n).eval t) ^ 2 * w t) := by ext t; ring
    rw [hsub_eq]
    have hae_le :
        (fun t ↦ |(f t - Q.eval t) * (((orthoPoly P h n).eval t) ^ 2 * w t)|) ≤ᵐ[volume.restrict s]
          fun t ↦ (ε / 3) * (((orthoPoly P h n).eval t) ^ 2 * w t) := by
      filter_upwards [hw_nn, ae_restrict_mem measurableSet_Icc] with t hwt ht
      have hprod_nn : 0 ≤ ((orthoPoly P h n).eval t) ^ 2 * w t := mul_nonneg (sq_nonneg _) hwt
      rw [abs_mul, abs_of_nonneg hprod_nn]
      exact mul_le_mul_of_nonneg_right (by rw [abs_sub_comm]; exact (hQ t ht).le) hprod_nn
    have habs_int :
        MeasureTheory.Integrable
          (fun t ↦ |(f t - Q.eval t) * (((orthoPoly P h n).eval t) ^ 2 * w t)|)
          (volume.restrict s) := by
      have heq_fn :
          (fun t ↦ |(f t - Q.eval t) * (((orthoPoly P h n).eval t) ^ 2 * w t)|) =
            fun t ↦ |f t * ((orthoPoly P h n).eval t) ^ 2 * w t -
              Q.eval t * ((orthoPoly P h n).eval t) ^ 2 * w t| := by ext t; congr 1; ring
      rw [heq_fn]; exact (hfn_int.sub hQn_int).abs
    calc
      |∫ t in s, (f t - Q.eval t) * (((orthoPoly P h n).eval t) ^ 2 * w t)|
          ≤ ∫ t in s, |(f t - Q.eval t) * (((orthoPoly P h n).eval t) ^ 2 * w t)| :=
            MeasureTheory.abs_integral_le_integral_abs
      _ ≤ ∫ t in s, (ε / 3) * (((orthoPoly P h n).eval t) ^ 2 * w t) :=
            MeasureTheory.integral_mono_ae habs_int (hsq_int.const_mul _) hae_le
      _ = (ε / 3) * ∫ t in s, ((orthoPoly P h n).eval t) ^ 2 * w t :=
            MeasureTheory.integral_const_mul _ _
      _ = (ε / 3) * 1 := by rw [integral_orthoPoly_sq hO n]
      _ = ε / 3 := mul_one _
  have hright_bound :
      dist ((Real.pi)⁻¹ * ∫ t, Q.eval t ∂Polynomial.Chebyshev.measureT)
        ((Real.pi)⁻¹ * ∫ t, f t ∂Polynomial.Chebyshev.measureT) ≤ ε / 3 := by
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr Real.pi_pos.le),
      ← MeasureTheory.integral_sub
        (Polynomial.Chebyshev.integrable_measureT Q.continuous.continuousOn)
        (Polynomial.Chebyshev.integrable_measureT hf.continuousOn)]
    have hae_Q : (fun t ↦ |Q.eval t - f t|) ≤ᵐ[Polynomial.Chebyshev.measureT] fun _ ↦ ε / 3 := by
      filter_upwards [TauCeti.ae_mem_Icc_measureT] with t ht; exact (hQ t ht).le
    have habs_Qf :
        MeasureTheory.Integrable (fun t ↦ |Q.eval t - f t|) Polynomial.Chebyshev.measureT := by
      simpa using ((Polynomial.Chebyshev.integrable_measureT Q.continuous.continuousOn).sub
        (Polynomial.Chebyshev.integrable_measureT hf.continuousOn)).abs
    have hconst_val : ∫ _ : ℝ, (ε / 3) ∂Polynomial.Chebyshev.measureT = (ε / 3) * Real.pi := by
      rw [MeasureTheory.integral_const, Measure.real, TauCeti.chebyshevMeasureT_univ,
        ENNReal.toReal_ofReal Real.pi_pos.le, smul_eq_mul, mul_comm]
    calc
      (Real.pi)⁻¹ * |∫ t, (Q.eval t - f t) ∂Polynomial.Chebyshev.measureT|
          ≤ (Real.pi)⁻¹ * ∫ t, |Q.eval t - f t| ∂Polynomial.Chebyshev.measureT :=
            mul_le_mul_of_nonneg_left MeasureTheory.abs_integral_le_integral_abs
              (inv_nonneg.mpr Real.pi_pos.le)
      _ ≤ (Real.pi)⁻¹ * ∫ _ : ℝ, (ε / 3) ∂Polynomial.Chebyshev.measureT :=
            mul_le_mul_of_nonneg_left
              (MeasureTheory.integral_mono_ae habs_Qf (integrable_const (ε / 3)) hae_Q)
              (inv_nonneg.mpr Real.pi_pos.le)
      _ = (Real.pi)⁻¹ * ((ε / 3) * Real.pi) := by rw [hconst_val]
      _ = ε / 3 := by field_simp [Real.pi_ne_zero]
  have hmid := hN n hn
  have htri1 := dist_triangle (∫ t in s, f t * ((orthoPoly P h n).eval t) ^ 2 * w t)
    (∫ t in s, Q.eval t * ((orthoPoly P h n).eval t) ^ 2 * w t)
    ((Real.pi)⁻¹ * ∫ t, f t ∂Polynomial.Chebyshev.measureT)
  have htri2 := dist_triangle (∫ t in s, Q.eval t * ((orthoPoly P h n).eval t) ^ 2 * w t)
    ((Real.pi)⁻¹ * ∫ t, Q.eval t ∂Polynomial.Chebyshev.measureT)
    ((Real.pi)⁻¹ * ∫ t, f t ∂Polynomial.Chebyshev.measureT)
  change dist (∫ t in s, f t * ((orthoPoly P h n).eval t) ^ 2 * w t)
    ((Real.pi)⁻¹ * ∫ t, f t ∂Polynomial.Chebyshev.measureT) < ε
  linarith

/-- Convenience form of `Polynomial.tendsto_integral_orthonormal_sq_mul_weight_arcsine` expressing
the limiting arcsine integral as a Lebesgue set integral over `(-1, 1]` against
`(π √(1 - t^2))⁻¹`. -/
theorem tendsto_integral_orthonormal_sq_mul_weight_arcsine_Ioc
    {w : ℝ → ℝ}
    (hInt : ∀ k : ℕ, MeasureTheory.IntegrableOn (fun t ↦ t ^ k * w t) (Set.Icc (-1) 1))
    (hPos : ∀ Q : ℝ[X], Q ≠ 0 → 0 < ∫ t in Set.Icc (-1) 1, (Q.eval t) ^ 2 * w t)
    (hMass : ∫ t in Set.Icc (-1) 1, w t = 1)
    (ha : Filter.Tendsto
      (fun n ↦ Real.sqrt (monicRecBeta (gramSchmidtNormSq (Set.Icc (-1) 1) w) n))
      Filter.atTop (nhds (1 / 2)))
    (hb : Filter.Tendsto
      (monicRecAlpha (Set.Icc (-1) 1) w
        (gramSchmidtMonicPoly (Set.Icc (-1) 1) w)
        (gramSchmidtNormSq (Set.Icc (-1) 1) w))
      Filter.atTop (nhds 0))
    {f : ℝ → ℝ} (hf : Continuous f) :
    Filter.Tendsto
      (fun n : ℕ ↦
        ∫ t in Set.Icc (-1) 1,
          f t *
            ((C ((Real.sqrt (gramSchmidtNormSq (Set.Icc (-1) 1) w n))⁻¹) *
              gramSchmidtMonicPoly (Set.Icc (-1) 1) w n).eval t) ^ 2 * w t)
      Filter.atTop
      (nhds (∫ t in Set.Ioc (-1 : ℝ) 1, f t * (Real.pi * Real.sqrt (1 - t ^ 2))⁻¹)) := by
  have hmain := tendsto_integral_orthonormal_sq_mul_weight_arcsine hInt hPos hMass ha hb hf
  have hlim :
      (Real.pi)⁻¹ * ∫ t, f t ∂Polynomial.Chebyshev.measureT =
        ∫ t in Set.Ioc (-1 : ℝ) 1, f t * (Real.pi * Real.sqrt (1 - t ^ 2))⁻¹ := by
    rw [Polynomial.Chebyshev.integral_measureT f,
      intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only; rw [mul_inv, Real.sqrt_inv]; ring
  rwa [hlim] at hmain

/-! ### Non-vacuity and sharpness witnesses -/

private lemma integral_Icc_mul_chebyshevWeight_eq {g : ℝ → ℝ} :
    ∫ t in Set.Icc (-1 : ℝ) 1, g t * (Real.pi * Real.sqrt (1 - t ^ 2))⁻¹ =
      (Real.pi)⁻¹ * ∫ t, g t ∂Polynomial.Chebyshev.measureT := by
  rw [← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioc_ae_eq_Icc,
    Polynomial.Chebyshev.integral_measureT g,
    intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only; rw [mul_inv, Real.sqrt_inv]; ring

private lemma integrableOn_mul_sqrt_one_sub_sq_inv_Ioc {g : ℝ → ℝ} (hg : Continuous g) :
    MeasureTheory.IntegrableOn (fun t ↦ g t * Real.sqrt (1 - t ^ 2)⁻¹) (Set.Ioc (-1 : ℝ) 1) := by
  have hint :=
    Polynomial.Chebyshev.intervalIntegrable_sqrt_one_sub_sq_inv.continuousOn_mul hg.continuousOn
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hint
  exact hint.congr_fun (fun t _ ↦ by ring) measurableSet_Ioc

private noncomputable def chebyshevMonicPoly (n : ℕ) : ℝ[X] :=
  if n = 0 then 1 else C ((2 : ℝ) ^ (n - 1))⁻¹ * Polynomial.Chebyshev.T ℝ n

private noncomputable def chebyshevMonicNormSq (n : ℕ) : ℝ :=
  if n = 0 then 1 else ((2 : ℝ) ^ (2 * n - 1))⁻¹

private lemma isMonicOrthogonalOn_Icc_chebyshevWeight :
    IsMonicOrthogonalOn (Set.Icc (-1 : ℝ) 1) (fun t ↦ (Real.pi * Real.sqrt (1 - t ^ 2))⁻¹)
      chebyshevMonicPoly chebyshevMonicNormSq where
  monic n := by
    by_cases hn : n = 0
    · simp [chebyshevMonicPoly, hn]
    · simp only [chebyshevMonicPoly, hn, ↓reduceIte, Polynomial.Monic]
      rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        Polynomial.Chebyshev.leadingCoeff_T]
      simp only [Int.natAbs_natCast]
      exact inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero)
  natDegree n := by
    by_cases hn : n = 0
    · simp [chebyshevMonicPoly, hn]
    · simp only [chebyshevMonicPoly, hn, ↓reduceIte]
      rw [Polynomial.natDegree_C_mul (inv_ne_zero (pow_ne_zero _ two_ne_zero)),
        Polynomial.Chebyshev.natDegree_T]
      simp
  integrable m n := by
    rw [← MeasureTheory.integrableOn_congr_set_ae MeasureTheory.Ioc_ae_eq_Icc]
    refine MeasureTheory.IntegrableOn.congr_fun
      ((integrableOn_mul_sqrt_one_sub_sq_inv_Ioc
        ((chebyshevMonicPoly m).continuous.mul (chebyshevMonicPoly n).continuous)).const_mul
        (Real.pi)⁻¹)
      (fun t _ ↦ ?_) measurableSet_Ioc
    dsimp only [Pi.mul_apply]; rw [mul_inv, Real.sqrt_inv]; ring
  integrable_mul_x m n := by
    rw [← MeasureTheory.integrableOn_congr_set_ae MeasureTheory.Ioc_ae_eq_Icc]
    refine MeasureTheory.IntegrableOn.congr_fun
      ((integrableOn_mul_sqrt_one_sub_sq_inv_Ioc
        ((continuous_id.mul (chebyshevMonicPoly m).continuous).mul
          (chebyshevMonicPoly n).continuous)).const_mul (Real.pi)⁻¹)
      (fun t _ ↦ ?_) measurableSet_Ioc
    dsimp only [Pi.mul_apply, id_eq]; rw [mul_inv, Real.sqrt_inv]; ring
  normSq_pos n := by
    by_cases hn : n = 0 <;> simp [chebyshevMonicNormSq, hn]
  ortho m n := by
    rw [integral_Icc_mul_chebyshevWeight_eq]
    by_cases hm0 : m = 0 <;> by_cases hn0 : n = 0
    · subst hm0 hn0
      simp only [chebyshevMonicPoly, chebyshevMonicNormSq, ↓reduceIte, eval_one, mul_one]
      have h1 : (fun _ : ℝ ↦ (1 : ℝ)) = fun t ↦ (Polynomial.Chebyshev.T ℝ 0).eval t := by
        ext t; simp
      rw [h1, Polynomial.Chebyshev.integral_eval_T_real_measureT_zero,
        inv_mul_cancel₀ Real.pi_ne_zero]
    · subst hm0
      have hne : (0 : ℕ) ≠ n := Ne.symm hn0
      simp only [chebyshevMonicPoly, ↓reduceIte, hn0, eval_one, one_mul, eval_mul, eval_C, hne]
      rw [MeasureTheory.integral_const_mul,
        Polynomial.Chebyshev.integral_eval_T_real_measureT_of_ne_zero (Int.ofNat_ne_zero.mpr hn0)]
      simp
    · subst hn0
      simp only [chebyshevMonicPoly, hm0, ↓reduceIte, eval_mul, eval_C, eval_one, mul_one]
      rw [MeasureTheory.integral_const_mul,
        Polynomial.Chebyshev.integral_eval_T_real_measureT_of_ne_zero (Int.ofNat_ne_zero.mpr hm0)]
      simp
    · simp only [chebyshevMonicPoly, chebyshevMonicNormSq, hm0, hn0, ↓reduceIte, eval_mul, eval_C]
      have hfun :
          (fun t ↦
            ((2 : ℝ) ^ (m - 1))⁻¹ * (Polynomial.Chebyshev.T ℝ m).eval t *
              (((2 : ℝ) ^ (n - 1))⁻¹ * (Polynomial.Chebyshev.T ℝ n).eval t)) =
          fun t ↦
            (((2 : ℝ) ^ (m - 1))⁻¹ * ((2 : ℝ) ^ (n - 1))⁻¹) *
              ((Polynomial.Chebyshev.T ℝ m).eval t * (Polynomial.Chebyshev.T ℝ n).eval t) := by
        ext t; ring
      rw [hfun, MeasureTheory.integral_const_mul,
        TauCeti.integral_eval_T_real_mul_eval_T_real_measureT_eq_ite]
      by_cases hmn : m = n
      · subst hmn
        simp only [↓reduceIte, TauCeti.chebyshevTNormSq_of_ne_zero hm0]
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        have hexp : 2 * m - 1 = (m - 1) + (m - 1) + 1 := by omega
        rw [hexp, pow_add, pow_add, pow_one]
        field_simp [hpi]
      · simp [hmn]

private lemma integral_x_mul_eval_T_sq_measureT (n : ℕ) :
    ∫ t, t * ((Polynomial.Chebyshev.T ℝ n).eval t) ^ 2 ∂Polynomial.Chebyshev.measureT = 0 := by
  by_cases hn : n = 0
  · subst hn
    have h1 : (fun t : ℝ ↦ t * ((Polynomial.Chebyshev.T ℝ (0 : ℕ)).eval t) ^ 2) =
        fun t ↦ (Polynomial.Chebyshev.T ℝ (1 : ℤ)).eval t := by
      ext t; simp
    rw [h1, Polynomial.Chebyshev.integral_eval_T_real_measureT_of_ne_zero (by decide)]
  · have hmul := Polynomial.Chebyshev.T_mul_T (R := ℝ) n n
    have hsub : ((n : ℤ) - (n : ℤ)) = 0 := sub_self _
    have hadd : ((n : ℤ) + (n : ℤ)) = 2 * (n : ℤ) := by ring
    rw [hsub, hadd, Polynomial.Chebyshev.T_zero] at hmul
    have h2n := Polynomial.Chebyshev.T_add_one (R := ℝ) (2 * (n : ℤ))
    have h2n_sub : 2 * (n : ℤ) - 1 = ((2 * n - 1 : ℕ) : ℤ) := by omega
    have h2n_add : 2 * (n : ℤ) + 1 = ((2 * n + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [h2n_sub, h2n_add] at h2n
    have hfun :
        (fun t : ℝ ↦ t * ((Polynomial.Chebyshev.T ℝ n).eval t) ^ 2) =
          fun t ↦
            (1 / 4 : ℝ) * (Polynomial.Chebyshev.T ℝ ((2 * n + 1 : ℕ) : ℤ)).eval t +
              ((1 / 4 : ℝ) * (Polynomial.Chebyshev.T ℝ ((2 * n - 1 : ℕ) : ℤ)).eval t +
                (1 / 2 : ℝ) * (Polynomial.Chebyshev.T ℝ 1).eval t) := by
      ext t
      have hm := congrArg (Polynomial.eval t) hmul
      have h2 := congrArg (Polynomial.eval t) h2n
      simp only [eval_mul, eval_ofNat, eval_add, eval_one, eval_sub, eval_X] at hm h2
      have hT1 : (Polynomial.Chebyshev.T ℝ 1).eval t = t := by simp
      calc
        t * ((Polynomial.Chebyshev.T ℝ n).eval t) ^ 2
            = (1 / 2 : ℝ) * t * (2 * (Polynomial.Chebyshev.T ℝ n).eval t *
                (Polynomial.Chebyshev.T ℝ n).eval t) := by ring
        _ = (1 / 2 : ℝ) * t * ((Polynomial.Chebyshev.T ℝ (2 * (n : ℤ))).eval t + 1) := by rw [hm]
        _ = (1 / 4 : ℝ) * (2 * t * (Polynomial.Chebyshev.T ℝ (2 * (n : ℤ))).eval t) +
              (1 / 2 : ℝ) * (Polynomial.Chebyshev.T ℝ 1).eval t := by rw [hT1]; ring
        _ = (1 / 4 : ℝ) *
              ((Polynomial.Chebyshev.T ℝ ((2 * n + 1 : ℕ) : ℤ)).eval t +
                (Polynomial.Chebyshev.T ℝ ((2 * n - 1 : ℕ) : ℤ)).eval t) +
              (1 / 2 : ℝ) * (Polynomial.Chebyshev.T ℝ 1).eval t := by linarith [h2]
        _ = _ := by ring
    rw [hfun, MeasureTheory.integral_add, MeasureTheory.integral_add,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul,
      Polynomial.Chebyshev.integral_eval_T_real_measureT_of_ne_zero (by omega),
      Polynomial.Chebyshev.integral_eval_T_real_measureT_of_ne_zero (by omega),
      Polynomial.Chebyshev.integral_eval_T_real_measureT_of_ne_zero (by decide)]
    · ring
    · exact (Polynomial.Chebyshev.integrable_measureT
        (Polynomial.Chebyshev.T ℝ _).continuous.continuousOn).const_mul _
    · exact (Polynomial.Chebyshev.integrable_measureT
        (Polynomial.Chebyshev.T ℝ 1).continuous.continuousOn).const_mul _
    · exact (Polynomial.Chebyshev.integrable_measureT
        (Polynomial.Chebyshev.T ℝ _).continuous.continuousOn).const_mul _
    · exact ((Polynomial.Chebyshev.integrable_measureT
          (Polynomial.Chebyshev.T ℝ _).continuous.continuousOn).const_mul _).add
        ((Polynomial.Chebyshev.integrable_measureT
          (Polynomial.Chebyshev.T ℝ 1).continuous.continuousOn).const_mul _)

/-- **Positive Witness (Normalized Chebyshev Weight)**: the normalized Chebyshev weight
`w(t) = (π √(1 - t^2))⁻¹` satisfies all moment, positivity, normalization, and Nevai class
`M(1, 0)` recurrence asymptotics (`a_n → 1/2`, `b_n → 0`) on `[-1, 1]`, and hence satisfies
weak arcsine convergence for every continuous `f : ℝ → ℝ`. -/
theorem tendsto_integral_orthonormal_sq_mul_chebyshevWeight_arcsine
    {f : ℝ → ℝ} (hf : Continuous f) :
    let w : ℝ → ℝ := fun t ↦ (Real.pi * Real.sqrt (1 - t ^ 2))⁻¹
    Filter.Tendsto
      (fun n : ℕ ↦
        ∫ t in Set.Icc (-1) 1,
          f t *
            ((C ((Real.sqrt (gramSchmidtNormSq (Set.Icc (-1) 1) w n))⁻¹) *
              gramSchmidtMonicPoly (Set.Icc (-1) 1) w n).eval t) ^ 2 * w t)
      Filter.atTop
      (nhds ((Real.pi)⁻¹ * ∫ t, f t ∂Polynomial.Chebyshev.measureT)) := by
  intro w
  have hO_cheb := isMonicOrthogonalOn_Icc_chebyshevWeight
  have hInt : ∀ k : ℕ, MeasureTheory.IntegrableOn (fun t ↦ t ^ k * w t) (Set.Icc (-1) 1) :=
    fun k ↦ by simpa [w] using hO_cheb.integrableOn_pow_mul_weight k
  have hPos : ∀ Q : ℝ[X], Q ≠ 0 → 0 < ∫ t in Set.Icc (-1) 1, (Q.eval t) ^ 2 * w t := by
    intro Q hQ
    rw [integral_Icc_mul_chebyshevWeight_eq, Polynomial.Chebyshev.integral_measureT,
      intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    refine mul_pos (inv_pos.mpr Real.pi_pos) ?_
    have hnn :
        0 ≤ᵐ[volume.restrict (Set.Ioc (-1 : ℝ) 1)]
          fun t ↦ (Q.eval t) ^ 2 * Real.sqrt (1 - t ^ 2)⁻¹ :=
      Filter.Eventually.of_forall fun _ ↦ mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae hnn
      (integrableOn_mul_sqrt_one_sub_sq_inv_Ioc (Q.continuous.pow 2))]
    have hsub :
        Set.Ioo (-1 : ℝ) 1 \ {t | Q.eval t = 0} ⊆
          Function.support (fun t ↦ (Q.eval t) ^ 2 * Real.sqrt (1 - t ^ 2)⁻¹) ∩
            Set.Ioc (-1 : ℝ) 1 := by
      rintro t ⟨ht_oo, ht_Q⟩
      refine ⟨?_, ⟨ht_oo.1, ht_oo.2.le⟩⟩
      simp only [Function.mem_support, ne_eq, mul_eq_zero, sq_eq_zero_iff, not_or]
      exact ⟨ht_Q, (Real.sqrt_pos.mpr (inv_pos.mpr (by nlinarith [ht_oo.1, ht_oo.2]))).ne'⟩
    refine lt_of_lt_of_le ?_ (MeasureTheory.measure_mono hsub)
    have hfin : volume ({t : ℝ | Q.eval t = 0}) = 0 :=
      Set.Finite.measure_zero
        (Q.roots.toFinset.finite_toSet.subset fun t ht ↦ by
          have ht0 : Q.eval t = 0 := Set.mem_ofPred_eq.mp ht
          simpa only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hQ,
            Polynomial.IsRoot.def] using ht0) volume
    rw [MeasureTheory.measure_sdiff_null hfin]
    simp
  have hMass : ∫ t in Set.Icc (-1) 1, w t = 1 := by
    have h1 : (fun t : ℝ ↦ w t) =
        fun t ↦ (Polynomial.Chebyshev.T ℝ 0).eval t * (Real.pi * Real.sqrt (1 - t ^ 2))⁻¹ := by
      ext t; simp [w]
    rw [h1, integral_Icc_mul_chebyshevWeight_eq,
      Polynomial.Chebyshev.integral_eval_T_real_measureT_zero, inv_mul_cancel₀ Real.pi_ne_zero]
  have heq_gs :=
    hO_cheb.eq_of_isMonicOrthogonalOn (isMonicOrthogonalOn_gramSchmidt (Set.Icc (-1) 1) w hInt hPos)
  have ha :
      Filter.Tendsto
        (fun n ↦ Real.sqrt (monicRecBeta (gramSchmidtNormSq (Set.Icc (-1) 1) w) n))
        Filter.atTop (nhds (1 / 2)) := by
    rw [← heq_gs.2]
    refine tendsto_atTop_of_eventually_const (i₀ := 2) fun n hn ↦ ?_
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [monicRecBeta_succ]
    have hm1 : m + 1 ≠ 0 := Nat.succ_ne_zero m
    have hm2 : m + 2 ≠ 0 := Nat.succ_ne_zero (m + 1)
    simp only [chebyshevMonicNormSq, hm1, hm2, ↓reduceIte]
    have hexp : 2 * (m + 2) - 1 = (2 * (m + 1) - 1) + 2 := by omega
    rw [hexp, pow_add, mul_inv]
    have hpow : (2 : ℝ) ^ (2 * (m + 1) - 1) ≠ 0 := pow_ne_zero _ two_ne_zero
    have hdiv :
        (((2 : ℝ) ^ (2 * (m + 1) - 1))⁻¹ * ((2 : ℝ) ^ 2)⁻¹) / ((2 : ℝ) ^ (2 * (m + 1) - 1))⁻¹ =
          1 / 4 := by
      field_simp [hpow]; norm_num
    rw [hdiv, Real.sqrt_div (by norm_num), Real.sqrt_one,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hb :
      Filter.Tendsto
        (monicRecAlpha (Set.Icc (-1) 1) w
          (gramSchmidtMonicPoly (Set.Icc (-1) 1) w)
          (gramSchmidtNormSq (Set.Icc (-1) 1) w))
        Filter.atTop (nhds 0) := by
    rw [← heq_gs.1, ← heq_gs.2]
    refine tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ ↦ ?_
    rw [monicRecAlpha_def]
    have hnum : ∫ t in Set.Icc (-1) 1, t * ((chebyshevMonicPoly n).eval t) ^ 2 * w t = 0 := by
      rw [integral_Icc_mul_chebyshevWeight_eq]
      by_cases hn : n = 0
      · subst hn
        simp only [chebyshevMonicPoly, ↓reduceIte, eval_one, one_pow, mul_one]
        have h1 : (fun t : ℝ ↦ t) = fun t ↦ (Polynomial.Chebyshev.T ℝ 1).eval t := by
          ext t; simp
        rw [h1, Polynomial.Chebyshev.integral_eval_T_real_measureT_of_ne_zero (by decide), mul_zero]
      · simp only [chebyshevMonicPoly, hn, ↓reduceIte, eval_mul, eval_C]
        have hfun :
            (fun t : ℝ ↦ t * (((2 : ℝ) ^ (n - 1))⁻¹ * (Polynomial.Chebyshev.T ℝ n).eval t) ^ 2) =
              fun t ↦
                (((2 : ℝ) ^ (n - 1))⁻¹) ^ 2 * (t * ((Polynomial.Chebyshev.T ℝ n).eval t) ^ 2) := by
          ext t; ring
        rw [hfun, MeasureTheory.integral_const_mul, integral_x_mul_eval_T_sq_measureT n,
          mul_zero, mul_zero]
    rw [hnum, zero_div]
  exact tendsto_integral_orthonormal_sq_mul_weight_arcsine hInt hPos hMass ha hb hf

/-- **Sharpness Witness (Failure Without Recurrence Asymptotics)**: the uniform weight
`w = Set.indicator (Set.Ioo 0 1) 1` on `[-1, 1]` has finite moments of all orders, strictly
positive quadratic forms on nonzero polynomials, and total mass `1`, yet its orthonormal
polynomials do not converge weakly to the arcsine measure (witnessed by `f(t) = max 0 (-t)`). -/
theorem not_tendsto_integral_orthonormal_sq_mul_indicator_Ioo_arcsine :
    let w : ℝ → ℝ := Set.indicator (Set.Ioo (0 : ℝ) 1) 1
    (∀ k : ℕ, MeasureTheory.IntegrableOn (fun t ↦ t ^ k * w t) (Set.Icc (-1) 1)) ∧
    (∀ Q : ℝ[X], Q ≠ 0 → 0 < ∫ t in Set.Icc (-1) 1, (Q.eval t) ^ 2 * w t) ∧
    (∫ t in Set.Icc (-1) 1, w t = 1) ∧
    ¬ ∀ f : ℝ → ℝ, Continuous f →
      Filter.Tendsto
        (fun n : ℕ ↦
          ∫ t in Set.Icc (-1) 1,
            f t *
              ((C ((Real.sqrt (gramSchmidtNormSq (Set.Icc (-1) 1) w n))⁻¹) *
                gramSchmidtMonicPoly (Set.Icc (-1) 1) w n).eval t) ^ 2 * w t)
        Filter.atTop
        (nhds ((Real.pi)⁻¹ * ∫ t, f t ∂Polynomial.Chebyshev.measureT)) := by
  intro w
  have hsub_Icc : Set.Ioo (0 : ℝ) 1 ⊆ Set.Icc (-1 : ℝ) 1 := fun t ht ↦ ⟨by linarith [ht.1], ht.2.le⟩
  have hset_eq (g : ℝ → ℝ) :
      ∫ t in Set.Icc (-1 : ℝ) 1, g t * w t = ∫ t in Set.Ioo (0 : ℝ) 1, g t := by
    have hfun : (fun t ↦ g t * w t) = (Set.Ioo (0 : ℝ) 1).indicator g := by
      ext t; by_cases ht : t ∈ Set.Ioo (0 : ℝ) 1 <;> simp [w, ht]
    rw [hfun, MeasureTheory.setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_right.mpr hsub_Icc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    have hfun : (fun t ↦ t ^ k * w t) = (Set.Ioo (0 : ℝ) 1).indicator (fun t ↦ t ^ k) := by
      ext t; by_cases ht : t ∈ Set.Ioo (0 : ℝ) 1 <;> simp [w, ht]
    exact hfun ▸ ((continuous_pow k).continuousOn.integrableOn_Icc).indicator measurableSet_Ioo
  · intro Q hQ
    rw [hset_eq]
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] fun t ↦ (Q.eval t) ^ 2 :=
      Filter.Eventually.of_forall fun _ ↦ sq_nonneg _
    have hint : MeasureTheory.IntegrableOn (fun t ↦ (Q.eval t) ^ 2) (Set.Ioo (0 : ℝ) 1) :=
      ((Q.continuous.pow 2).continuousOn.integrableOn_Icc).mono_set hsub_Icc
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae hnn hint]
    have hsub :
        Set.Ioo (0 : ℝ) 1 \ {t | Q.eval t = 0} ⊆
          Function.support (fun t ↦ (Q.eval t) ^ 2) ∩ Set.Ioo (0 : ℝ) 1 := by
      rintro t ⟨ht_oo, ht_Q⟩
      refine ⟨?_, ht_oo⟩
      simp only [Function.mem_support, ne_eq, sq_eq_zero_iff]
      exact ht_Q
    refine lt_of_lt_of_le ?_ (MeasureTheory.measure_mono hsub)
    have hfin : volume ({t : ℝ | Q.eval t = 0}) = 0 :=
      Set.Finite.measure_zero
        (Q.roots.toFinset.finite_toSet.subset fun t ht ↦ by
          have ht0 : Q.eval t = 0 := Set.mem_ofPred_eq.mp ht
          simpa only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hQ,
            Polynomial.IsRoot.def] using ht0) volume
    rw [MeasureTheory.measure_sdiff_null hfin]
    simp
  · have h1 : (fun t : ℝ ↦ w t) = fun t ↦ (1 : ℝ) * w t := by ext t; ring
    rw [h1, hset_eq]; simp
  · intro hall
    let f : ℝ → ℝ := fun t ↦ max 0 (-t)
    have hf : Continuous f := continuous_const.max continuous_neg
    have hlim := hall f hf
    have hzero :
        (fun n : ℕ ↦
          ∫ t in Set.Icc (-1) 1,
            f t *
              ((C ((Real.sqrt (gramSchmidtNormSq (Set.Icc (-1) 1) w n))⁻¹) *
                gramSchmidtMonicPoly (Set.Icc (-1) 1) w n).eval t) ^ 2 * w t) =
        fun _ ↦ 0 := by
      ext n
      have hfun :
          (fun t : ℝ ↦
            f t *
              ((C ((Real.sqrt (gramSchmidtNormSq (Set.Icc (-1) 1) w n))⁻¹) *
                gramSchmidtMonicPoly (Set.Icc (-1) 1) w n).eval t) ^ 2 * w t) =
          fun _ ↦ 0 := by
        ext t
        by_cases ht : t ∈ Set.Ioo (0 : ℝ) 1
        · simp [f, max_eq_left (by linarith [ht.1] : -t ≤ 0)]
        · simp [w, ht]
      rw [hfun, MeasureTheory.integral_zero]
    rw [hzero] at hlim
    have heq0 : (Real.pi)⁻¹ * ∫ t, f t ∂Polynomial.Chebyshev.measureT = 0 :=
      tendsto_nhds_unique hlim tendsto_const_nhds
    have hpos_lim : 0 < (Real.pi)⁻¹ * ∫ t, f t ∂Polynomial.Chebyshev.measureT := by
      rw [Polynomial.Chebyshev.integral_measureT,
        intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      refine mul_pos (inv_pos.mpr Real.pi_pos) ?_
      have hnn :
          0 ≤ᵐ[volume.restrict (Set.Ioc (-1 : ℝ) 1)] fun t ↦ f t * Real.sqrt (1 - t ^ 2)⁻¹ :=
        Filter.Eventually.of_forall fun _ ↦ mul_nonneg (le_max_left _ _) (Real.sqrt_nonneg _)
      rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae hnn
        (integrableOn_mul_sqrt_one_sub_sq_inv_Ioc hf)]
      have hsub :
          Set.Ioo (-1 : ℝ) 0 ⊆
            Function.support (fun t ↦ f t * Real.sqrt (1 - t ^ 2)⁻¹) ∩ Set.Ioc (-1 : ℝ) 1 := by
        intro t ht
        refine ⟨?_, ⟨ht.1, by linarith [ht.2]⟩⟩
        simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or]
        refine ⟨?_, (Real.sqrt_pos.mpr (inv_pos.mpr (by nlinarith [ht.1, ht.2]))).ne'⟩
        dsimp only [f]
        rw [max_eq_right (by linarith [ht.2])]
        linarith [ht.2]
      exact lt_of_lt_of_le (by simp) (MeasureTheory.measure_mono hsub)
    linarith

/-- **Sharpness Witness (Degenerate Recurrence Limit `a_n → 0, b_n → 0`)**: if the recurrence
coefficients of an orthonormal polynomial sequence on `[-1, 1]` satisfy `a_n → 0` and `b_n → 0`
instead of `a_n → 1/2`, then the second-moment integrals
`∫ t in [-1, 1], t^2 p_n(t)^2 w(t) dt` converge to `0` rather than the arcsine second moment
`1/2`. -/
theorem tendsto_integral_orthonormal_sq_mul_weight_sq_zero_of_tendsto_zero
    {w : ℝ → ℝ}
    (hInt : ∀ k : ℕ, MeasureTheory.IntegrableOn (fun t ↦ t ^ k * w t) (Set.Icc (-1) 1))
    (hPos : ∀ Q : ℝ[X], Q ≠ 0 → 0 < ∫ t in Set.Icc (-1) 1, (Q.eval t) ^ 2 * w t)
    (ha0 : Filter.Tendsto
      (fun n ↦ Real.sqrt (monicRecBeta (gramSchmidtNormSq (Set.Icc (-1) 1) w) n))
      Filter.atTop (nhds 0))
    (hb0 : Filter.Tendsto
      (monicRecAlpha (Set.Icc (-1) 1) w
        (gramSchmidtMonicPoly (Set.Icc (-1) 1) w)
        (gramSchmidtNormSq (Set.Icc (-1) 1) w))
      Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun n : ℕ ↦
        ∫ t in Set.Icc (-1) 1,
          t ^ 2 *
            ((C ((Real.sqrt (gramSchmidtNormSq (Set.Icc (-1) 1) w n))⁻¹) *
              gramSchmidtMonicPoly (Set.Icc (-1) 1) w n).eval t) ^ 2 * w t)
      Filter.atTop (nhds 0) ∧
    (Real.pi)⁻¹ * ∫ t, t ^ 2 ∂Polynomial.Chebyshev.measureT = 1 / 2 := by
  let s : Set ℝ := Set.Icc (-1 : ℝ) 1
  let P := gramSchmidtMonicPoly s w
  let h := gramSchmidtNormSq s w
  have hO : IsMonicOrthogonalOn s w P h := isMonicOrthogonalOn_gramSchmidt s w hInt hPos
  refine ⟨?_, ?_⟩
  · have hdeg1 (m n : ℕ) :
        ∫ t in s, t * (orthoPoly P h m).eval t * (orthoPoly P h n).eval t * w t =
          Real.sqrt (monicRecBeta h (m + 1)) * (if m + 1 = n then 1 else 0) +
            monicRecAlpha s w P h m * (if m = n then 1 else 0) +
            Real.sqrt (monicRecBeta h m) * (if m - 1 = n then 1 else 0) := by
      have h1 := integral_pow_succ_orthoPoly hO 0 m n
      simp only [zero_add, pow_one, pow_zero, one_mul] at h1
      rw [h1, integral_orthoPoly_mul_eq_ite hO (m + 1) n,
        integral_orthoPoly_mul_eq_ite hO m n,
        integral_orthoPoly_mul_eq_ite hO (m - 1) n]
    have hformula (n : ℕ) :
        ∫ t in s, t ^ 2 * ((orthoPoly P h n).eval t) ^ 2 * w t =
          (Real.sqrt (monicRecBeta h (n + 1))) ^ 2 +
            (monicRecAlpha s w P h n) ^ 2 +
            (Real.sqrt (monicRecBeta h n)) ^ 2 := by
      have h2 := integral_pow_succ_orthoPoly hO 1 n n
      simp only [pow_one] at h2
      have hsq :
          ∫ t in s, t ^ 2 * ((orthoPoly P h n).eval t) ^ 2 * w t =
            ∫ t in s,
              t ^ (1 + 1) * (orthoPoly P h n).eval t * (orthoPoly P h n).eval t * w t := by
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
        simp only [sq]; ring
      rw [hsq, h2, hdeg1 (n + 1) n, hdeg1 n n, hdeg1 (n - 1) n]
      have h_ne1 : ¬ (n + 1 + 1 = n) := by omega
      have h_ne2 : ¬ (n + 1 = n) := by omega
      have h_eq1 : (n + 1 - 1 = n) := Nat.add_sub_cancel n 1
      simp only [h_ne1, h_ne2, h_eq1, ↓reduceIte]
      cases n with
      | zero =>
        simp only [monicRecBeta_zero, Real.sqrt_zero, zero_mul, mul_zero, add_zero]
        ring
      | succ m =>
        simp only [Nat.add_sub_cancel]
        split_ifs <;> first | omega | ring
    have ha1 := ha0.comp (Filter.tendsto_add_atTop_nat 1)
    have hlim := ((ha1.pow 2).add (hb0.pow 2)).add (ha0.pow 2)
    have h0 : ((0 : ℝ) ^ 2 + (0 : ℝ) ^ 2) + (0 : ℝ) ^ 2 = 0 := by norm_num
    rw [h0] at hlim
    exact hlim.congr fun n ↦ by simp only [Function.comp_apply]; exact (hformula n).symm
  · have hT2 : (fun t : ℝ ↦ t ^ 2) =
        fun t ↦
          (1 / 2 : ℝ) * (Polynomial.Chebyshev.T ℝ 2).eval t +
            (1 / 2 : ℝ) * (Polynomial.Chebyshev.T ℝ 0).eval t := by
      ext t; simp [Polynomial.Chebyshev.T_two]; ring
    rw [hT2, MeasureTheory.integral_add, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul,
      Polynomial.Chebyshev.integral_eval_T_real_measureT_of_ne_zero (by decide),
      Polynomial.Chebyshev.integral_eval_T_real_measureT_zero, mul_zero, zero_add]
    · field_simp [Real.pi_ne_zero]
    · exact (Polynomial.Chebyshev.integrable_measureT
        (Polynomial.Chebyshev.T ℝ 2).continuous.continuousOn).const_mul _
    · exact (Polynomial.Chebyshev.integrable_measureT
        (Polynomial.Chebyshev.T ℝ 0).continuous.continuousOn).const_mul _

end Polynomial
