module

public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import TauCeti.Probability.Distributions.Beta.Cdf
public import TauCeti.Probability.Distributions.Binomial.Tail

import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Bernstein–Beta Mixture Densities, Survival Functions, and Degree Elevation

This module develops the Bernstein–Beta basis densities and survival functions on $[0, 1]$, their
rescaled probability mixtures on $[0, \tau]$ parameterized by `ProbabilityTheory.IsProbDist`
(from `PaperLib.Probability.ProbabilityMassFunction.Basic`), and Guan's (2017) Lemma 2.2
degree-elevation operator preserving simplex membership, strict coordinate positivity, density,
and survival.

## Main declarations

- `ProbabilityTheory.uniformProbDist`, `ProbabilityTheory.isProbDist_uniformProbDist`,
  `ProbabilityTheory.uniformProbDist_eq_barycenter`: uniform probability weights on `Fin (n + 1)`.
- `ProbabilityTheory.bernsteinBetaPDFReal`, `ProbabilityTheory.bernsteinBetaPDFReal_eq_betaPDFReal`,
  `ProbabilityTheory.betaMeasure_eq_withDensity_bernsteinBetaPDFReal`,
  `ProbabilityTheory.sum_univ_bernsteinBetaPDFReal`,
  `ProbabilityTheory.integral_bernsteinBetaPDFReal_eq_one`,
  `ProbabilityTheory.abs_deriv_bernsteinBetaPDFReal_le`,
  `ProbabilityTheory.abs_iteratedDeriv_two_bernsteinBetaPDFReal_le`.
- `ProbabilityTheory.bernsteinBetaSurvival`,
  `ProbabilityTheory.bernsteinBetaSurvival_eq_sum_bernsteinPolynomial`,
  `ProbabilityTheory.bernsteinBetaSurvival_eq_binomial_real_Iic`,
  `ProbabilityTheory.bernsteinBetaSurvival_eq_one_sub_regularizedIncompleteBeta`,
  `ProbabilityTheory.bernsteinBetaSurvival_eq_one_sub_cdf_betaMeasure`,
  `ProbabilityTheory.strictAntiOn_bernsteinBetaSurvival`,
  `ProbabilityTheory.sum_univ_bernsteinBetaSurvival`.
- `ProbabilityTheory.bernsteinMixturePDFReal`, `ProbabilityTheory.bernsteinMixtureSurvival`,
  `ProbabilityTheory.bernsteinMixturePDFReal_le`, `ProbabilityTheory.bernsteinMixturePDFReal_pos`,
  `ProbabilityTheory.abs_bernsteinMixtureSurvival_sub_le`,
  `ProbabilityTheory.abs_deriv_bernsteinMixturePDFReal_le`,
  `ProbabilityTheory.abs_iteratedDeriv_two_bernsteinMixturePDFReal_le`,
  `ProbabilityTheory.integral_bernsteinMixturePDFReal_eq_one`.
- `ProbabilityTheory.bernsteinElevateWeights`, `ProbabilityTheory.bernsteinElevateWeightsSteps`,
  `ProbabilityTheory.bernsteinElevateWeightsTo`,
  `ProbabilityTheory.exists_isProbDist_bernsteinMixture_eq_of_le`,
  `ProbabilityTheory.exists_isProbDist_pos_bernsteinMixture_eq_of_le`.
-/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal Polynomial unitInterval

namespace ProbabilityTheory

/-! ### Private Bernstein polynomial and weighted-average helpers -/

private lemma bernsteinPolynomial_mem_Icc (n k : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (bernsteinPolynomial ℝ n k).eval t ∈ Icc (0 : ℝ) 1 := by
  have h0 : ∀ i, 0 ≤ (bernsteinPolynomial ℝ n i).eval t := fun i ↦ by
    simp only [bernsteinPolynomial, Polynomial.eval_mul, Polynomial.eval_natCast,
      Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
    have ht0 : 0 ≤ t := ht.1; have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2; positivity
  refine ⟨h0 k, ?_⟩
  by_cases hkn : k ≤ n
  · have hsum : ∑ i ∈ Finset.range (n + 1), (bernsteinPolynomial ℝ n i).eval t = 1 := by
      rw [← Polynomial.eval_finsetSum, bernsteinPolynomial.sum, Polynomial.eval_one]
    exact hsum ▸ Finset.single_le_sum (fun i _ ↦ h0 i)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn))
  · rw [bernsteinPolynomial.eq_zero_of_lt ℝ (Nat.lt_of_not_ge hkn), Polynomial.eval_zero]
    exact zero_le_one

private lemma abs_eval_derivative_bernsteinPolynomial_le (n k : ℕ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    |(Polynomial.derivative (bernsteinPolynomial ℝ n k)).eval t| ≤ (n : ℝ) := by
  rcases k with _ | k
  · have hm := bernsteinPolynomial_mem_Icc (n - 1) 0 ht
    rw [bernsteinPolynomial.derivative_zero, Polynomial.eval_mul, Polynomial.eval_neg,
      Polynomial.eval_natCast, abs_mul, abs_neg, Nat.abs_cast, abs_of_nonneg hm.1]
    simpa using mul_le_mul_of_nonneg_left hm.2 (Nat.cast_nonneg n)
  · have hm1 := bernsteinPolynomial_mem_Icc (n - 1) k ht
    have hm2 := bernsteinPolynomial_mem_Icc (n - 1) (k + 1) ht
    rw [bernsteinPolynomial.derivative_succ, Polynomial.eval_mul, Polynomial.eval_natCast,
      Polynomial.eval_sub, abs_mul, Nat.abs_cast]
    have hdiff : |(bernsteinPolynomial ℝ (n - 1) k).eval t -
        (bernsteinPolynomial ℝ (n - 1) (k + 1)).eval t| ≤ 1 :=
      abs_sub_le_iff.mpr ⟨by linarith [hm1.2, hm2.1], by linarith [hm1.1, hm2.2]⟩
    simpa using mul_le_mul_of_nonneg_left hdiff (Nat.cast_nonneg n)

private lemma iteratedDeriv_eval_polynomial (p : ℝ[X]) (k : ℕ) (t : ℝ) :
    iteratedDeriv k (fun x : ℝ ↦ p.eval x) t = (Polynomial.derivative^[k] p).eval t := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ', show deriv (fun x : ℝ ↦ p.eval x) = fun x ↦ p.derivative.eval x from
      funext fun x ↦ p.deriv, ih p.derivative, Function.iterate_succ_apply]

private lemma abs_sum_mul_div_le {ι : Type*} [Fintype ι] {p a : ι → ℝ} {B D : ℝ}
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1) (ha : ∀ j, |a j| ≤ B) (hD : 0 < D) :
    |(∑ j, p j * a j) / D| ≤ B / D := by
  rw [abs_div, abs_of_pos hD]
  refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans ?_) hD.le
  calc ∑ j, |p j * a j|
      = ∑ j, p j * |a j| := Finset.sum_congr rfl fun j _ ↦ by rw [abs_mul, abs_of_nonneg (hp0 j)]
    _ ≤ ∑ j, p j * B := Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (ha j) (hp0 j)
    _ = B := by rw [← Finset.sum_mul, hp1, one_mul]

/-! ### Uniform simplex probability distribution -/

section UniformProbDist

/-- The uniform probability distribution on `Fin (n + 1)` with weight `((n : ℝ) + 1)⁻¹`. -/
noncomputable def uniformProbDist (n : ℕ) : Fin (n + 1) → ℝ := fun _ ↦ ((n : ℝ) + 1)⁻¹

lemma uniformProbDist_def (n : ℕ) : uniformProbDist n = fun _ ↦ ((n : ℝ) + 1)⁻¹ := rfl

@[simp, grind =]
lemma uniformProbDist_apply (n : ℕ) (j : Fin (n + 1)) :
    uniformProbDist n j = ((n : ℝ) + 1)⁻¹ := rfl

/-- `ProbabilityTheory.uniformProbDist n` equals the weight vector of
`Convexity.StdSimplex.barycenter`. -/
lemma uniformProbDist_eq_barycenter (n : ℕ) :
    uniformProbDist n =
      (Convexity.StdSimplex.barycenter (K := ℝ) (M := Fin (n + 1))).weights := by
  ext j; simp [Convexity.StdSimplex.weights_barycenter_apply]

lemma uniformProbDist_pos (n : ℕ) (j : Fin (n + 1)) : 0 < uniformProbDist n j := by
  rw [uniformProbDist_apply]; positivity

/-- For every `n : ℕ`, `ProbabilityTheory.uniformProbDist n` satisfies `IsProbDist`. -/
lemma isProbDist_uniformProbDist (n : ℕ) : IsProbDist (uniformProbDist n) := by
  refine isProbDist_iff.mpr ⟨fun j ↦ (uniformProbDist_pos n j).le, ?_⟩
  simp only [uniformProbDist_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  exact mul_inv_cancel₀ (by positivity)

end UniformProbDist

/-! ### Bernstein–Beta basis densities and survival functions -/

section BernsteinBetaBasis

/-- The Bernstein–Beta basis density of degree `m` and index `j`, coinciding with
`ProbabilityTheory.betaPDFReal (j + 1) (m - j + 1) t` on `(0, 1)` for `j ≤ m`. -/
noncomputable def bernsteinBetaPDFReal (m j : ℕ) (t : ℝ) : ℝ :=
  ((m : ℝ) + 1) * (m.choose j : ℝ) * t ^ j * (1 - t) ^ (m - j)

lemma bernsteinBetaPDFReal_def (m j : ℕ) :
    bernsteinBetaPDFReal m j =
      fun t ↦ ((m : ℝ) + 1) * (m.choose j : ℝ) * t ^ j * (1 - t) ^ (m - j) := rfl

@[simp, grind =]
lemma bernsteinBetaPDFReal_apply (m j : ℕ) (t : ℝ) :
    bernsteinBetaPDFReal m j t =
      ((m : ℝ) + 1) * (m.choose j : ℝ) * t ^ j * (1 - t) ^ (m - j) := rfl

lemma bernsteinBetaPDFReal_eq_mul_eval_bernsteinPolynomial (m j : ℕ) (t : ℝ) :
    bernsteinBetaPDFReal m j t = ((m : ℝ) + 1) * (bernsteinPolynomial ℝ m j).eval t := by
  simp [bernsteinBetaPDFReal_apply, bernsteinPolynomial, mul_assoc]

lemma bernsteinBetaPDFReal_coe_unitInterval (m j : ℕ) (t : I) :
    bernsteinBetaPDFReal m j (t : ℝ) = ((m : ℝ) + 1) * bernstein m j t := by
  rw [bernsteinBetaPDFReal_apply, bernstein_apply]; ring

lemma bernsteinBetaPDFReal_of_lt {m j : ℕ} (hmj : m < j) (t : ℝ) :
    bernsteinBetaPDFReal m j t = 0 := by
  simp [bernsteinBetaPDFReal_apply, Nat.choose_eq_zero_of_lt hmj]

lemma bernsteinBetaPDFReal_zero (m j : ℕ) :
    bernsteinBetaPDFReal m j 0 = if j = 0 then (m : ℝ) + 1 else 0 := by
  rw [bernsteinBetaPDFReal_eq_mul_eval_bernsteinPolynomial, bernsteinPolynomial.eval_at_0]
  split_ifs <;> ring

lemma bernsteinBetaPDFReal_one (m j : ℕ) :
    bernsteinBetaPDFReal m j 1 = if j = m then (m : ℝ) + 1 else 0 := by
  rw [bernsteinBetaPDFReal_eq_mul_eval_bernsteinPolynomial, bernsteinPolynomial.eval_at_1]
  split_ifs <;> ring

lemma bernsteinBetaPDFReal_one_sub {m j : ℕ} (hjm : j ≤ m) (t : ℝ) :
    bernsteinBetaPDFReal m j (1 - t) = bernsteinBetaPDFReal m (m - j) t := by
  simp only [bernsteinBetaPDFReal_eq_mul_eval_bernsteinPolynomial]
  rw [← bernsteinPolynomial.flip ℝ m j hjm, Polynomial.eval_comp, Polynomial.eval_sub,
    Polynomial.eval_one, Polynomial.eval_X]

lemma sum_range_bernsteinBetaPDFReal (m : ℕ) (t : ℝ) :
    ∑ j ∈ Finset.range (m + 1), bernsteinBetaPDFReal m j t = (m : ℝ) + 1 := by
  simp_rw [bernsteinBetaPDFReal_eq_mul_eval_bernsteinPolynomial]
  rw [← Finset.mul_sum, ← Polynomial.eval_finsetSum, bernsteinPolynomial.sum,
    Polynomial.eval_one, mul_one]

lemma sum_univ_bernsteinBetaPDFReal (m : ℕ) (t : ℝ) :
    ∑ j : Fin (m + 1), bernsteinBetaPDFReal m j t = (m : ℝ) + 1 :=
  (Fin.sum_univ_eq_sum_range (fun j ↦ bernsteinBetaPDFReal m j t) (m + 1)).trans
    (sum_range_bernsteinBetaPDFReal m t)

lemma bernsteinBetaPDFReal_nonneg (m j : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ bernsteinBetaPDFReal m j t :=
  bernsteinBetaPDFReal_eq_mul_eval_bernsteinPolynomial m j t ▸
    mul_nonneg (by positivity) (bernsteinPolynomial_mem_Icc m j ht).1

lemma bernsteinBetaPDFReal_le (m j : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    bernsteinBetaPDFReal m j t ≤ (m : ℝ) + 1 :=
  bernsteinBetaPDFReal_eq_mul_eval_bernsteinPolynomial m j t ▸
    (mul_le_mul_of_nonneg_left (bernsteinPolynomial_mem_Icc m j ht).2 (by positivity)).trans_eq
      (mul_one _)

lemma bernsteinBetaPDFReal_pos {m j : ℕ} (hjm : j ≤ m) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    0 < bernsteinBetaPDFReal m j t := by
  rw [bernsteinBetaPDFReal_apply]
  have hch : (0 : ℝ) < (m.choose j : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hjm)
  have h1t : 0 < 1 - t := sub_pos.mpr ht.2; have ht0 : 0 < t := ht.1; positivity

/-- Bridge to `ProbabilityTheory.betaPDFReal` on `(0, 1)` for `j ≤ m`. -/
theorem bernsteinBetaPDFReal_eq_betaPDFReal {m j : ℕ} (hjm : j ≤ m) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    bernsteinBetaPDFReal m j t = betaPDFReal ((j : ℝ) + 1) ((m : ℝ) - (j : ℝ) + 1) t := by
  have hsub : (m : ℝ) - (j : ℝ) = ((m - j : ℕ) : ℝ) := (Nat.cast_sub hjm).symm
  have hfac : ((m.choose j : ℝ) * (j.factorial : ℝ) * ((m - j).factorial : ℝ)) =
      (m.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjm
  have hcoeff : 1 / beta ((j : ℝ) + 1) ((m : ℝ) - (j : ℝ) + 1) =
      ((m : ℝ) + 1) * (m.choose j : ℝ) := by
    rw [beta, hsub, show ((j : ℝ) + 1) + (((m - j : ℕ) : ℝ) + 1) = ((m + 1 : ℕ) : ℝ) + 1 by
        rw [← hsub]; push_cast; ring,
      Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial,
      one_div_div, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, ← hfac]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j),
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - j))]
  rw [betaPDFReal, ite_eq_left ⟨ht.1, ht.2⟩, hcoeff, bernsteinBetaPDFReal_apply,
    show ((j : ℝ) + 1) - 1 = (j : ℝ) by ring,
    show ((m : ℝ) - (j : ℝ) + 1) - 1 = ((m - j : ℕ) : ℝ) by rw [hsub]; ring,
    Real.rpow_natCast, Real.rpow_natCast]

/-- Measure bridge: for `j ≤ m`, `betaMeasure (j + 1) (m - j + 1)` equals the density measure of
`bernsteinBetaPDFReal m j` restricted to `(0, 1)`. -/
theorem betaMeasure_eq_withDensity_bernsteinBetaPDFReal {m j : ℕ} (hjm : j ≤ m) :
    betaMeasure ((j : ℝ) + 1) ((m : ℝ) - (j : ℝ) + 1) =
      (volume.restrict (Ioo (0 : ℝ) 1)).withDensity
        (fun t ↦ ENNReal.ofReal (bernsteinBetaPDFReal m j t)) := by
  rw [TauCeti.Probability.betaMeasure_eq_withDensity_restrict_Ioo]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [betaPDF, bernsteinBetaPDFReal_eq_betaPDFReal hjm ht]

lemma contDiff_bernsteinBetaPDFReal (m j : ℕ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (bernsteinBetaPDFReal m j) := by
  rw [show bernsteinBetaPDFReal m j = fun t ↦ ((m : ℝ) + 1) * (bernsteinPolynomial ℝ m j).eval t
    from funext (bernsteinBetaPDFReal_eq_mul_eval_bernsteinPolynomial m j)]
  exact contDiff_const.mul (by
    simpa only [Polynomial.coe_aeval_eq_eval] using
      (bernsteinPolynomial ℝ m j).contDiff_aeval (𝕜 := ℝ) n)

lemma hasDerivAt_bernsteinBetaPDFReal (m j : ℕ) (t : ℝ) :
    HasDerivAt (bernsteinBetaPDFReal m j)
      (((m : ℝ) + 1) * (Polynomial.derivative (bernsteinPolynomial ℝ m j)).eval t) t := by
  rw [show bernsteinBetaPDFReal m j = fun x ↦ ((m : ℝ) + 1) * (bernsteinPolynomial ℝ m j).eval x
    from funext (bernsteinBetaPDFReal_eq_mul_eval_bernsteinPolynomial m j)]
  exact ((bernsteinPolynomial ℝ m j).hasDerivAt t).const_mul ((m : ℝ) + 1)

lemma iteratedDeriv_bernsteinBetaPDFReal (m j k : ℕ) (t : ℝ) :
    iteratedDeriv k (bernsteinBetaPDFReal m j) t =
      ((m : ℝ) + 1) * (Polynomial.derivative^[k] (bernsteinPolynomial ℝ m j)).eval t := by
  rw [show bernsteinBetaPDFReal m j = fun x ↦ ((m : ℝ) + 1) * (bernsteinPolynomial ℝ m j).eval x
    from funext (bernsteinBetaPDFReal_eq_mul_eval_bernsteinPolynomial m j),
    iteratedDeriv_const_mul_field, iteratedDeriv_eval_polynomial]

/-- Sharp first-derivative bound `|f_{m, j}'(t)| ≤ m * (m + 1)` on `[0, 1]`. -/
theorem abs_deriv_bernsteinBetaPDFReal_le_mul (m j : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    |deriv (bernsteinBetaPDFReal m j) t| ≤ (m : ℝ) * ((m : ℝ) + 1) := by
  rw [(hasDerivAt_bernsteinBetaPDFReal m j t).deriv, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (m : ℝ) + 1), mul_comm ((m : ℝ) + 1)]
  exact mul_le_mul_of_nonneg_right (abs_eval_derivative_bernsteinPolynomial_le m j ht)
    (by positivity)

/-- Uniform first-derivative bound `|f_{m, j}'(t)| ≤ (m + 1) ^ 2` on `[0, 1]`. -/
theorem abs_deriv_bernsteinBetaPDFReal_le (m j : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    |deriv (bernsteinBetaPDFReal m j) t| ≤ ((m : ℝ) + 1) ^ 2 :=
  (abs_deriv_bernsteinBetaPDFReal_le_mul m j ht).trans (by nlinarith [Nat.cast_nonneg (α := ℝ) m])

/-- Second-derivative bound `|f_{m, j}''(t)| ≤ 2 * (m + 1) ^ 3` on `[0, 1]`. -/
theorem abs_iteratedDeriv_two_bernsteinBetaPDFReal_le (m j : ℕ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    |iteratedDeriv 2 (bernsteinBetaPDFReal m j) t| ≤ 2 * ((m : ℝ) + 1) ^ 3 := by
  rw [iteratedDeriv_bernsteinBetaPDFReal, Function.iterate_succ_apply', Function.iterate_one,
    abs_mul, abs_of_nonneg (by positivity : 0 ≤ (m : ℝ) + 1)]
  have h2 : |(Polynomial.derivative (Polynomial.derivative (bernsteinPolynomial ℝ m j))).eval t| ≤
      2 * ((m : ℝ) + 1) ^ 2 := by
    rcases m with _ | m
    · rcases j with _ | j
      · simp [bernsteinPolynomial]
      · simp [bernsteinPolynomial.eq_zero_of_lt ℝ (Nat.succ_pos j)]
    · rcases j with _ | j
      · rw [bernsteinPolynomial.derivative_zero, Polynomial.derivative_mul,
          Polynomial.derivative_neg, Polynomial.derivative_natCast, neg_zero, zero_mul, zero_add,
          Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_natCast, abs_mul, abs_neg,
          Nat.abs_cast, Nat.add_sub_cancel]
        have := abs_eval_derivative_bernsteinPolynomial_le m 0 ht
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m]
      · rw [bernsteinPolynomial.derivative_succ, Polynomial.derivative_mul,
          Polynomial.derivative_natCast, zero_mul, zero_add, Polynomial.derivative_sub,
          Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_sub, abs_mul, Nat.abs_cast,
          Nat.add_sub_cancel]
        have htri := (abs_sub _ _).trans (add_le_add
          (abs_eval_derivative_bernsteinPolynomial_le m j ht)
          (abs_eval_derivative_bernsteinPolynomial_le m (j + 1) ht))
        have := mul_le_mul_of_nonneg_left htri (Nat.cast_nonneg (m + 1))
        push_cast at this ⊢; nlinarith [Nat.cast_nonneg (α := ℝ) m]
  exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by ring)

/-- The Bernstein–Beta survival function `S_{m, j}(t) = 1 - ∫ u in 0..t, f_{m, j}(u)`. -/
noncomputable def bernsteinBetaSurvival (m j : ℕ) (t : ℝ) : ℝ :=
  1 - ∫ u in (0 : ℝ)..t, bernsteinBetaPDFReal m j u

lemma bernsteinBetaSurvival_def (m j : ℕ) :
    bernsteinBetaSurvival m j = fun t ↦ 1 - ∫ u in (0 : ℝ)..t, bernsteinBetaPDFReal m j u := rfl

@[simp, grind =]
lemma bernsteinBetaSurvival_apply (m j : ℕ) (t : ℝ) :
    bernsteinBetaSurvival m j t = 1 - ∫ u in (0 : ℝ)..t, bernsteinBetaPDFReal m j u := rfl

/-- Closed-form binomial-tail polynomial expansion of `bernsteinBetaSurvival` for all `m, j, t`. -/
theorem bernsteinBetaSurvival_eq_sum_bernsteinPolynomial (m j : ℕ) (t : ℝ) :
    bernsteinBetaSurvival m j t =
      ∑ k ∈ Finset.range (j + 1), (bernsteinPolynomial ℝ (m + 1) k).eval t := by
  let G : ℝ → ℝ := fun x ↦ ∑ k ∈ Finset.range (j + 1), (bernsteinPolynomial ℝ (m + 1) k).eval x
  have hG0 : G 0 = 1 := by
    simp only [G, bernsteinPolynomial.eval_at_0, Finset.sum_ite_eq', Finset.mem_range,
      Nat.succ_pos, ↓reduceIte]
  have hG_deriv : ∀ x ∈ uIcc (0 : ℝ) t, HasDerivAt G (-bernsteinBetaPDFReal m j x) x := fun x _ ↦ by
    refine (HasDerivAt.fun_sum fun k _ ↦ (bernsteinPolynomial ℝ (m + 1) k).hasDerivAt x).congr_deriv
      ?_
    rw [Finset.sum_range_succ', bernsteinPolynomial.derivative_zero]
    simp only [Nat.add_sub_cancel, bernsteinPolynomial.derivative_succ, Polynomial.eval_mul,
      Polynomial.eval_neg, Polynomial.eval_sub, Nat.cast_add, Nat.cast_one,
      Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_natCast]
    rw [← Finset.mul_sum, Finset.sum_range_sub' (fun k ↦ (bernsteinPolynomial ℝ m k).eval x) j,
      bernsteinBetaPDFReal_eq_mul_eval_bernsteinPolynomial]
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv
    ((contDiff_bernsteinBetaPDFReal m j 0).continuous.intervalIntegrable 0 t).neg
  rw [intervalIntegral.integral_neg, hG0] at hftc
  rw [bernsteinBetaSurvival_apply]; linarith

lemma bernsteinBetaSurvival_of_lt {m j : ℕ} (hmj : m < j) (t : ℝ) :
    bernsteinBetaSurvival m j t = 1 := by
  simp [bernsteinBetaSurvival_apply, Nat.choose_eq_zero_of_lt hmj]

lemma bernsteinBetaSurvival_zero (m j : ℕ) : bernsteinBetaSurvival m j 0 = 1 := by
  simp [bernsteinBetaSurvival_apply]

lemma bernsteinBetaSurvival_one {m j : ℕ} (hjm : j ≤ m) : bernsteinBetaSurvival m j 1 = 0 := by
  rw [bernsteinBetaSurvival_eq_sum_bernsteinPolynomial]
  exact Finset.sum_eq_zero fun k hk ↦ by
    have := Finset.mem_range.mp hk
    simp [bernsteinPolynomial.eval_at_1, show k ≠ m + 1 by omega]

/-- Unit-interval normalization: for `j ≤ m`, `∫ t in 0..1, bernsteinBetaPDFReal m j t = 1`. -/
theorem integral_bernsteinBetaPDFReal_eq_one {m j : ℕ} (hjm : j ≤ m) :
    ∫ t in (0 : ℝ)..1, bernsteinBetaPDFReal m j t = 1 := by
  have h1 := bernsteinBetaSurvival_one hjm; rw [bernsteinBetaSurvival_apply] at h1; linarith

/-- Upper-tail integral representation: for `j ≤ m`, `S_{m, j}(t) = ∫ u in t..1, f_{m, j}(u)`. -/
theorem bernsteinBetaSurvival_eq_integral_right {m j : ℕ} (hjm : j ≤ m) (t : ℝ) :
    bernsteinBetaSurvival m j t = ∫ u in t..1, bernsteinBetaPDFReal m j u := by
  have hc := (contDiff_bernsteinBetaPDFReal m j 0).continuous
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 t) (hc.intervalIntegrable (μ := volume) t 1)
  rw [integral_bernsteinBetaPDFReal_eq_one hjm] at hadd; rw [bernsteinBetaSurvival_apply]; linarith

/-- Binomial cumulative mass bridge: `bernsteinBetaSurvival m j p = Bin(m + 1, p).real {k ≤ j}`. -/
theorem bernsteinBetaSurvival_eq_binomial_real_Iic {m j : ℕ} (hjm : j ≤ m) (p : I) :
    bernsteinBetaSurvival m j (p : ℝ) = Bin(m + 1, p).real {k | k ≤ j} := by
  rw [bernsteinBetaSurvival_eq_sum_bernsteinPolynomial,
    ← integral_indicator_one (μ := Bin(m + 1, p)) (s := {k | k ≤ j}) .of_discrete,
    integral_binomial]
  have hsub : Finset.range (j + 1) ⊆ Finset.Iic (m + 1) := fun k hk ↦
    Finset.mem_Iic.mpr (by have := Finset.mem_range.mp hk; omega)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Set.indicator_of_mem (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    simp [bernsteinPolynomial, mul_assoc]
  · intro k _ hk'
    rw [Set.indicator_of_notMem (show ¬ k ≤ j by simp only [Finset.mem_range] at hk'; omega)]; simp

/-- Incomplete Beta bridge on `[0, 1]` for `j ≤ m`. -/
theorem bernsteinBetaSurvival_eq_one_sub_regularizedIncompleteBeta {m j : ℕ} (hjm : j ≤ m)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    bernsteinBetaSurvival m j t =
      1 - TauCeti.regularizedIncompleteBeta ((j : ℝ) + 1) ((m : ℝ) - (j : ℝ) + 1) t := by
  have hsub : (m : ℝ) - (j : ℝ) = ((m - j : ℕ) : ℝ) := (Nat.cast_sub hjm).symm
  rw [TauCeti.regularizedIncompleteBeta_symm (by positivity) (by rw [hsub]; positivity),
    sub_sub_cancel]
  have hbin := TauCeti.Probability.binomial_cumulative_eq_regularizedIncompleteBeta
    (Nat.le_succ_of_le hjm) ⟨t, ht⟩
  rw [← bernsteinBetaSurvival_eq_binomial_real_Iic hjm ⟨t, ht⟩] at hbin
  simpa only [show ((m + 1 : ℕ) : ℝ) - (j : ℝ) = (m : ℝ) - (j : ℝ) + 1 by push_cast; ring]
    using hbin

/-- Beta CDF bridge on `[0, 1]` for `j ≤ m`. -/
theorem bernsteinBetaSurvival_eq_one_sub_cdf_betaMeasure {m j : ℕ} (hjm : j ≤ m)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    bernsteinBetaSurvival m j t =
      1 - cdf (betaMeasure ((j : ℝ) + 1) ((m : ℝ) - (j : ℝ) + 1)) t := by
  have hsub : (m : ℝ) - (j : ℝ) = ((m - j : ℕ) : ℝ) := (Nat.cast_sub hjm).symm
  rw [TauCeti.Probability.cdf_betaMeasure_eq (by positivity) (by rw [hsub]; positivity),
    bernsteinBetaSurvival_eq_one_sub_regularizedIncompleteBeta hjm ht]

lemma contDiff_bernsteinBetaSurvival (m j : ℕ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (bernsteinBetaSurvival m j) := by
  rw [show bernsteinBetaSurvival m j =
      fun t ↦ ∑ k ∈ Finset.range (j + 1), (bernsteinPolynomial ℝ (m + 1) k).eval t from
    funext (bernsteinBetaSurvival_eq_sum_bernsteinPolynomial m j)]
  exact ContDiff.sum fun k _ ↦ by
    simpa only [Polynomial.coe_aeval_eq_eval] using
      (bernsteinPolynomial ℝ (m + 1) k).contDiff_aeval (𝕜 := ℝ) n

lemma hasDerivAt_bernsteinBetaSurvival (m j : ℕ) (t : ℝ) :
    HasDerivAt (bernsteinBetaSurvival m j) (-bernsteinBetaPDFReal m j t) t := by
  have hc := (contDiff_bernsteinBetaPDFReal m j 0).continuous
  simpa [bernsteinBetaSurvival_def] using (intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 t) hc.stronglyMeasurable.stronglyMeasurableAtFilter
    hc.continuousAt).const_sub 1

lemma deriv_bernsteinBetaSurvival (m j : ℕ) (t : ℝ) :
    deriv (bernsteinBetaSurvival m j) t = -bernsteinBetaPDFReal m j t :=
  (hasDerivAt_bernsteinBetaSurvival m j t).deriv

/-- `ProbabilityTheory.bernsteinBetaSurvival m j` is antitone on `[0, 1]`. -/
theorem antitoneOn_bernsteinBetaSurvival (m j : ℕ) :
    AntitoneOn (bernsteinBetaSurvival m j) (Icc (0 : ℝ) 1) :=
  antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
    (contDiff_bernsteinBetaSurvival m j 0).continuous.continuousOn
    (fun t _ ↦ (hasDerivAt_bernsteinBetaSurvival m j t).differentiableAt.differentiableWithinAt)
    fun t ht ↦ by
      rw [interior_Icc] at ht; rw [deriv_bernsteinBetaSurvival, neg_nonpos]
      exact bernsteinBetaPDFReal_nonneg m j ⟨ht.1.le, ht.2.le⟩

/-- For `j ≤ m`, `ProbabilityTheory.bernsteinBetaSurvival m j` is strictly antitone on `[0, 1]`. -/
theorem strictAntiOn_bernsteinBetaSurvival {m j : ℕ} (hjm : j ≤ m) :
    StrictAntiOn (bernsteinBetaSurvival m j) (Icc (0 : ℝ) 1) :=
  strictAntiOn_of_deriv_neg (convex_Icc 0 1)
    (contDiff_bernsteinBetaSurvival m j 0).continuous.continuousOn fun t ht ↦ by
      rw [interior_Icc] at ht; rw [deriv_bernsteinBetaSurvival, neg_lt_zero]
      exact bernsteinBetaPDFReal_pos hjm ht

lemma bernsteinBetaSurvival_nonneg (m j : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ bernsteinBetaSurvival m j t :=
  bernsteinBetaSurvival_eq_sum_bernsteinPolynomial m j t ▸
    Finset.sum_nonneg fun k _ ↦ (bernsteinPolynomial_mem_Icc (m + 1) k ht).1

lemma bernsteinBetaSurvival_le_one (m j : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    bernsteinBetaSurvival m j t ≤ 1 :=
  (antitoneOn_bernsteinBetaSurvival m j ⟨le_rfl, zero_le_one⟩ ht ht.1).trans_eq
    (bernsteinBetaSurvival_zero m j)

/-- Partition identity: summing `bernsteinBetaSurvival m j t` over `Finset.range (m + 1)` equals
`(m + 1) * (1 - t)`. -/
theorem sum_range_bernsteinBetaSurvival (m : ℕ) (t : ℝ) :
    ∑ j ∈ Finset.range (m + 1), bernsteinBetaSurvival m j t = ((m : ℝ) + 1) * (1 - t) := by
  have hd : ∀ x : ℝ, HasDerivAt
      (fun u ↦ (∑ j ∈ Finset.range (m + 1), bernsteinBetaSurvival m j u) -
        ((m : ℝ) + 1) * (1 - u)) 0 x := fun x ↦
    (((HasDerivAt.fun_sum fun j _ ↦ hasDerivAt_bernsteinBetaSurvival m j x).congr_deriv
        (by rw [Finset.sum_neg_distrib, sum_range_bernsteinBetaPDFReal])).sub
      (by simpa using ((hasDerivAt_id x).const_sub 1).const_mul ((m : ℝ) + 1))).congr_deriv
      (by ring)
  have hconst := is_const_of_deriv_eq_zero (fun u ↦ (hd u).differentiableAt)
    (fun u ↦ (hd u).deriv) t 0
  simp only [bernsteinBetaSurvival_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one, sub_zero, Nat.cast_add, Nat.cast_one] at hconst
  linarith

/-- Partition identity over `Fin (m + 1)` for `bernsteinBetaSurvival`. -/
theorem sum_univ_bernsteinBetaSurvival (m : ℕ) (t : ℝ) :
    ∑ j : Fin (m + 1), bernsteinBetaSurvival m j t = ((m : ℝ) + 1) * (1 - t) :=
  (Fin.sum_univ_eq_sum_range (fun j ↦ bernsteinBetaSurvival m j t) (m + 1)).trans
    (sum_range_bernsteinBetaSurvival m t)

end BernsteinBetaBasis

/-! ### Rescaled Bernstein–Beta mixture densities and survival functions -/

section BernsteinMixture

/-- The rescaled Bernstein–Beta mixture density on `[0, τ]` (totalized to `0` at `τ = 0`). -/
noncomputable def bernsteinMixturePDFReal (m : ℕ) (p : Fin (m + 1) → ℝ) (τ t : ℝ) : ℝ :=
  (∑ j : Fin (m + 1), p j * bernsteinBetaPDFReal m j (t / τ)) / τ

lemma bernsteinMixturePDFReal_def (m : ℕ) (p : Fin (m + 1) → ℝ) (τ : ℝ) :
    bernsteinMixturePDFReal m p τ =
      fun t ↦ (∑ j : Fin (m + 1), p j * bernsteinBetaPDFReal m j (t / τ)) / τ := rfl

@[simp, grind =]
lemma bernsteinMixturePDFReal_apply (m : ℕ) (p : Fin (m + 1) → ℝ) (τ t : ℝ) :
    bernsteinMixturePDFReal m p τ t =
      (∑ j : Fin (m + 1), p j * bernsteinBetaPDFReal m j (t / τ)) / τ := rfl

/-- The rescaled Bernstein–Beta mixture survival function on `[0, τ]`. -/
noncomputable def bernsteinMixtureSurvival (m : ℕ) (p : Fin (m + 1) → ℝ) (τ t : ℝ) : ℝ :=
  ∑ j : Fin (m + 1), p j * bernsteinBetaSurvival m j (t / τ)

lemma bernsteinMixtureSurvival_def (m : ℕ) (p : Fin (m + 1) → ℝ) (τ : ℝ) :
    bernsteinMixtureSurvival m p τ =
      fun t ↦ ∑ j : Fin (m + 1), p j * bernsteinBetaSurvival m j (t / τ) := rfl

@[simp, grind =]
lemma bernsteinMixtureSurvival_apply (m : ℕ) (p : Fin (m + 1) → ℝ) (τ t : ℝ) :
    bernsteinMixtureSurvival m p τ t =
      ∑ j : Fin (m + 1), p j * bernsteinBetaSurvival m j (t / τ) := rfl

/-- Under uniform weights `uniformProbDist m`, the mixture density equals `1 / τ`. -/
theorem bernsteinMixturePDFReal_uniformProbDist (m : ℕ) (τ t : ℝ) :
    bernsteinMixturePDFReal m (uniformProbDist m) τ t = 1 / τ := by
  simp only [bernsteinMixturePDFReal_apply, uniformProbDist_apply, ← Finset.mul_sum,
    sum_univ_bernsteinBetaPDFReal, inv_mul_cancel₀ (by positivity : ((m : ℝ) + 1) ≠ 0)]

/-- Under uniform weights `uniformProbDist m`, the mixture survival equals `1 - t / τ`. -/
theorem bernsteinMixtureSurvival_uniformProbDist (m : ℕ) (τ t : ℝ) :
    bernsteinMixtureSurvival m (uniformProbDist m) τ t = 1 - t / τ := by
  simp only [bernsteinMixtureSurvival_apply, uniformProbDist_apply, ← Finset.mul_sum,
    sum_univ_bernsteinBetaSurvival, ← mul_assoc,
    inv_mul_cancel₀ (by positivity : ((m : ℝ) + 1) ≠ 0), one_mul]

lemma contDiff_bernsteinMixturePDFReal (m : ℕ) (p : Fin (m + 1) → ℝ) (τ : ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (bernsteinMixturePDFReal m p τ) := by
  rw [bernsteinMixturePDFReal_def]
  refine (ContDiff.sum fun j _ ↦ contDiff_const.mul ?_).div_const τ
  exact (contDiff_bernsteinBetaPDFReal m j n).comp (contDiff_id.div_const τ)

lemma contDiff_bernsteinMixtureSurvival (m : ℕ) (p : Fin (m + 1) → ℝ) (τ : ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (bernsteinMixtureSurvival m p τ) := by
  rw [bernsteinMixtureSurvival_def]
  refine ContDiff.sum fun j _ ↦ contDiff_const.mul ?_
  exact (contDiff_bernsteinBetaSurvival m j n).comp (contDiff_id.div_const τ)

lemma hasDerivAt_bernsteinMixtureSurvival (m : ℕ) (p : Fin (m + 1) → ℝ) (τ t : ℝ) :
    HasDerivAt (bernsteinMixtureSurvival m p τ) (-bernsteinMixturePDFReal m p τ t) t := by
  rw [bernsteinMixtureSurvival_def]
  refine (HasDerivAt.fun_sum fun (j : Fin (m + 1)) _ ↦ (HasDerivAt.comp t
      (hasDerivAt_bernsteinBetaSurvival m j (t / τ)) ((hasDerivAt_id t).div_const τ)).const_mul
      (p j)).congr_deriv ?_
  rw [bernsteinMixturePDFReal_apply, Finset.sum_div, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

lemma deriv_bernsteinMixtureSurvival (m : ℕ) (p : Fin (m + 1) → ℝ) (τ t : ℝ) :
    deriv (bernsteinMixtureSurvival m p τ) t = -bernsteinMixturePDFReal m p τ t :=
  (hasDerivAt_bernsteinMixtureSurvival m p τ t).deriv

lemma iteratedDeriv_bernsteinMixturePDFReal (m : ℕ) (p : Fin (m + 1) → ℝ) (τ : ℝ)
    (k : ℕ) (t : ℝ) :
    iteratedDeriv k (bernsteinMixturePDFReal m p τ) t =
      (∑ j : Fin (m + 1), p j * iteratedDeriv k (bernsteinBetaPDFReal m j) (t / τ)) /
        τ ^ (k + 1) := by
  rw [show bernsteinMixturePDFReal m p τ =
      fun x ↦ (∑ j : Fin (m + 1), p j * bernsteinBetaPDFReal m j (τ⁻¹ * x)) / τ from
    funext fun x ↦ by simp [bernsteinMixturePDFReal_apply, div_eq_inv_mul],
    iteratedDeriv_div_const, iteratedDeriv_fun_sum]
  · simp_rw [iteratedDeriv_const_mul_field]
    have hcomp : ∀ j : Fin (m + 1),
        iteratedDeriv k (fun x : ℝ ↦ bernsteinBetaPDFReal m j (τ⁻¹ * x)) t =
          (τ⁻¹) ^ k * iteratedDeriv k (bernsteinBetaPDFReal m j) (t / τ) := fun j ↦ by
      simpa [div_eq_inv_mul] using
        congrFun (iteratedDeriv_comp_const_mul (contDiff_bernsteinBetaPDFReal m j k) τ⁻¹) t
    simp_rw [hcomp, ← mul_assoc, mul_comm (p _), mul_assoc, ← Finset.mul_sum]
    rw [inv_pow, inv_mul_eq_div, div_div, pow_succ]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  · exact fun j _ ↦ (contDiff_const.mul ((contDiff_bernsteinBetaPDFReal m j k).comp
      (contDiff_const.mul contDiff_id))).contDiffAt

lemma hasDerivAt_iteratedDeriv_bernsteinMixturePDFReal (m : ℕ) (p : Fin (m + 1) → ℝ) (τ : ℝ)
    (k : ℕ) (t : ℝ) :
    HasDerivAt (iteratedDeriv k (bernsteinMixturePDFReal m p τ))
      (iteratedDeriv (k + 1) (bernsteinMixturePDFReal m p τ) t) t := by
  rw [iteratedDeriv_succ]
  exact (((contDiff_bernsteinMixturePDFReal m p τ (k + 1 : ℕ)).differentiable_iteratedDeriv k
    (by exact_mod_cast Nat.lt_succ_self k)) t).hasDerivAt

lemma hasDerivAt_bernsteinMixturePDFReal (m : ℕ) (p : Fin (m + 1) → ℝ) (τ t : ℝ) :
    HasDerivAt (bernsteinMixturePDFReal m p τ)
      ((∑ j : Fin (m + 1), p j * deriv (bernsteinBetaPDFReal m j) (t / τ)) / τ ^ 2) t := by
  simpa [iteratedDeriv_zero, iteratedDeriv_one, iteratedDeriv_bernsteinMixturePDFReal m p τ 1 t]
    using hasDerivAt_iteratedDeriv_bernsteinMixturePDFReal m p τ 0 t

lemma hasDerivAt_iteratedDeriv_bernsteinMixtureSurvival (m : ℕ) (p : Fin (m + 1) → ℝ) (τ : ℝ)
    (k : ℕ) (t : ℝ) :
    HasDerivAt (iteratedDeriv k (bernsteinMixtureSurvival m p τ))
      (iteratedDeriv (k + 1) (bernsteinMixtureSurvival m p τ) t) t := by
  rw [iteratedDeriv_succ]
  exact (((contDiff_bernsteinMixtureSurvival m p τ (k + 1 : ℕ)).differentiable_iteratedDeriv k
    (by exact_mod_cast Nat.lt_succ_self k)) t).hasDerivAt

lemma bernsteinMixtureSurvival_zero (m : ℕ) {p : Fin (m + 1) → ℝ} (hsum : ∑ j, p j = 1)
    (τ : ℝ) : bernsteinMixtureSurvival m p τ 0 = 1 := by
  simp [bernsteinMixtureSurvival_apply, hsum]

lemma bernsteinMixtureSurvival_self (m : ℕ) (p : Fin (m + 1) → ℝ) {τ : ℝ} (hτ : τ ≠ 0) :
    bernsteinMixtureSurvival m p τ τ = 0 := by
  rw [bernsteinMixtureSurvival_apply, div_self hτ]
  exact Finset.sum_eq_zero fun j _ ↦ by
    rw [bernsteinBetaSurvival_one (Nat.lt_succ_iff.mp j.isLt), mul_zero]

/-- For weights summing to `1` and any `τ, t : ℝ`, `S_m(t) = 1 - ∫ u in 0..t, f_m(u)`. -/
theorem bernsteinMixtureSurvival_eq_one_sub_integral (m : ℕ) {p : Fin (m + 1) → ℝ}
    (hsum : ∑ j, p j = 1) (τ t : ℝ) :
    bernsteinMixtureSurvival m p τ t =
      1 - ∫ u in (0 : ℝ)..t, bernsteinMixturePDFReal m p τ u := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hasDerivAt_bernsteinMixtureSurvival m p τ x)
    ((contDiff_bernsteinMixturePDFReal m p τ 0).continuous.intervalIntegrable 0 t).neg
  rw [intervalIntegral.integral_neg, bernsteinMixtureSurvival_zero m hsum τ] at hftc; linarith

/-- Integral normalization on `[0, τ]`: when `τ ≠ 0` and `∑ j, p j = 1`, `∫ t in 0..τ, f_m = 1`. -/
theorem integral_bernsteinMixturePDFReal_eq_one (m : ℕ) {p : Fin (m + 1) → ℝ}
    (hsum : ∑ j, p j = 1) {τ : ℝ} (hτ : τ ≠ 0) :
    ∫ t in (0 : ℝ)..τ, bernsteinMixturePDFReal m p τ t = 1 := by
  have hS := bernsteinMixtureSurvival_eq_one_sub_integral m hsum τ τ
  rw [bernsteinMixtureSurvival_self m p hτ] at hS; linarith

/-- Upper-tail integral form on `[0, τ]`: `S_m(t) = ∫ u in t..τ, f_m(u)`. -/
theorem bernsteinMixtureSurvival_eq_integral_right (m : ℕ) {p : Fin (m + 1) → ℝ}
    (hsum : ∑ j, p j = 1) {τ : ℝ} (hτ : τ ≠ 0) (t : ℝ) :
    bernsteinMixtureSurvival m p τ t = ∫ u in t..τ, bernsteinMixturePDFReal m p τ u := by
  have hc := (contDiff_bernsteinMixturePDFReal m p τ 0).continuous
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 t) (hc.intervalIntegrable (μ := volume) t τ)
  rw [integral_bernsteinMixturePDFReal_eq_one m hsum hτ] at hadd
  rw [bernsteinMixtureSurvival_eq_one_sub_integral m hsum τ t]; linarith

/-- Nonnegativity of `bernsteinMixturePDFReal` on `[0, τ]` for `0 < τ` and nonnegative weights. -/
theorem bernsteinMixturePDFReal_nonneg (m : ℕ) {p : Fin (m + 1) → ℝ} (hp0 : ∀ j, 0 ≤ p j)
    {τ t : ℝ} (hτ : 0 < τ) (ht : t ∈ Icc 0 τ) :
    0 ≤ bernsteinMixturePDFReal m p τ t :=
  div_nonneg (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hp0 j)
    (bernsteinBetaPDFReal_nonneg m j ⟨div_nonneg ht.1 hτ.le, (div_le_one hτ).mpr ht.2⟩)) hτ.le

/-- Uniform upper bound `f_m(t) ≤ (m + 1) / τ` on `[0, τ]` for `0 < τ` and `IsProbDist p`. -/
theorem bernsteinMixturePDFReal_le (m : ℕ) {p : Fin (m + 1) → ℝ} (hp : IsProbDist p)
    {τ t : ℝ} (hτ : 0 < τ) (ht : t ∈ Icc 0 τ) :
    bernsteinMixturePDFReal m p τ t ≤ ((m : ℝ) + 1) / τ :=
  div_le_div_of_nonneg_right ((Finset.sum_le_sum fun (j : Fin (m + 1)) _ ↦
    mul_le_mul_of_nonneg_left
      (bernsteinBetaPDFReal_le m j ⟨div_nonneg ht.1 hτ.le, (div_le_one hτ).mpr ht.2⟩)
      (hp.nonneg j)).trans_eq (by rw [← Finset.sum_mul, hp.sum_eq_one, one_mul])) hτ.le

/-- Strict interior positivity `0 < f_m(t)` on `(0, τ)` for `0 < τ` and `IsProbDist p`. -/
theorem bernsteinMixturePDFReal_pos (m : ℕ) {p : Fin (m + 1) → ℝ} (hp : IsProbDist p)
    {τ t : ℝ} (hτ : 0 < τ) (ht : t ∈ Ioo 0 τ) :
    0 < bernsteinMixturePDFReal m p τ t := by
  have hdiv : t / τ ∈ Ioo (0 : ℝ) 1 := ⟨div_pos ht.1 hτ, (div_lt_one hτ).mpr ht.2⟩
  obtain ⟨j₀, hj₀⟩ := hp.exists_pos
  exact div_pos (Finset.sum_pos' (fun j _ ↦ mul_nonneg (hp.nonneg j)
      (bernsteinBetaPDFReal_nonneg m j ⟨hdiv.1.le, hdiv.2.le⟩))
    ⟨j₀, Finset.mem_univ j₀,
      mul_pos hj₀ (bernsteinBetaPDFReal_pos (Nat.lt_succ_iff.mp j₀.isLt) hdiv)⟩) hτ

/-- Nonnegativity of `bernsteinMixtureSurvival` on `[0, τ]` for `0 < τ` and nonnegative weights. -/
theorem bernsteinMixtureSurvival_nonneg (m : ℕ) {p : Fin (m + 1) → ℝ} (hp0 : ∀ j, 0 ≤ p j)
    {τ t : ℝ} (hτ : 0 < τ) (ht : t ∈ Icc 0 τ) :
    0 ≤ bernsteinMixtureSurvival m p τ t :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (hp0 j)
    (bernsteinBetaSurvival_nonneg m j ⟨div_nonneg ht.1 hτ.le, (div_le_one hτ).mpr ht.2⟩)

/-- Upper bound `S_m(t) ≤ 1` on `[0, τ]` for `0 < τ` and `IsProbDist p`. -/
theorem bernsteinMixtureSurvival_le_one (m : ℕ) {p : Fin (m + 1) → ℝ} (hp : IsProbDist p)
    {τ t : ℝ} (hτ : 0 < τ) (ht : t ∈ Icc 0 τ) :
    bernsteinMixtureSurvival m p τ t ≤ 1 :=
  (Finset.sum_le_sum fun (j : Fin (m + 1)) _ ↦ mul_le_mul_of_nonneg_left
    (bernsteinBetaSurvival_le_one m j ⟨div_nonneg ht.1 hτ.le, (div_le_one hτ).mpr ht.2⟩)
    (hp.nonneg j)).trans_eq (by simp [hp.sum_eq_one])

/-- `bernsteinMixtureSurvival m p τ` is antitone on `[0, τ]` for `0 < τ` and nonnegative `p`. -/
theorem antitoneOn_bernsteinMixtureSurvival (m : ℕ) {p : Fin (m + 1) → ℝ} (hp0 : ∀ j, 0 ≤ p j)
    {τ : ℝ} (hτ : 0 < τ) :
    AntitoneOn (bernsteinMixtureSurvival m p τ) (Icc 0 τ) :=
  antitoneOn_of_deriv_nonpos (convex_Icc 0 τ)
    (contDiff_bernsteinMixtureSurvival m p τ 0).continuous.continuousOn
    (fun t _ ↦
      (hasDerivAt_bernsteinMixtureSurvival m p τ t).differentiableAt.differentiableWithinAt)
    fun t ht ↦ by
      rw [interior_Icc] at ht; rw [deriv_bernsteinMixtureSurvival m p τ, neg_nonpos]
      exact bernsteinMixturePDFReal_nonneg m hp0 hτ ⟨ht.1.le, ht.2.le⟩

/-- `bernsteinMixtureSurvival m p τ` is strictly antitone on `[0, τ]` for `0 < τ` and
`IsProbDist p`. -/
theorem strictAntiOn_bernsteinMixtureSurvival (m : ℕ) {p : Fin (m + 1) → ℝ} (hp : IsProbDist p)
    {τ : ℝ} (hτ : 0 < τ) :
    StrictAntiOn (bernsteinMixtureSurvival m p τ) (Icc 0 τ) :=
  strictAntiOn_of_deriv_neg (convex_Icc 0 τ)
    (contDiff_bernsteinMixtureSurvival m p τ 0).continuous.continuousOn fun t ht ↦ by
      rw [interior_Icc] at ht; rw [deriv_bernsteinMixtureSurvival m p τ, neg_lt_zero]
      exact bernsteinMixturePDFReal_pos m hp hτ ht

/-- Lipschitz bound `|S_m(t₁) - S_m(t₂)| ≤ ((m + 1) / τ) * |t₁ - t₂|` on `[0, τ]`. -/
theorem abs_bernsteinMixtureSurvival_sub_le (m : ℕ) {p : Fin (m + 1) → ℝ} (hp : IsProbDist p)
    {τ t₁ t₂ : ℝ} (hτ : 0 < τ) (ht₁ : t₁ ∈ Icc 0 τ) (ht₂ : t₂ ∈ Icc 0 τ) :
    |bernsteinMixtureSurvival m p τ t₁ - bernsteinMixtureSurvival m p τ t₂| ≤
      (((m : ℝ) + 1) / τ) * |t₁ - t₂| := by
  simpa only [Real.norm_eq_abs, dist_eq_norm] using
    (convex_Icc (0 : ℝ) τ).norm_image_sub_le_of_norm_deriv_le
      (fun x _ ↦ (hasDerivAt_bernsteinMixtureSurvival m p τ x).differentiableAt)
      (fun x hx ↦ by
        rw [Real.norm_eq_abs, deriv_bernsteinMixtureSurvival m p τ, abs_neg,
          abs_of_nonneg (bernsteinMixturePDFReal_nonneg m hp.nonneg hτ hx)]
        exact bernsteinMixturePDFReal_le m hp hτ hx)
      ht₂ ht₁

/-- Sharp first-derivative bound `|f_m'(t)| ≤ m * (m + 1) / τ ^ 2` on `[0, τ]`. -/
theorem abs_deriv_bernsteinMixturePDFReal_le_mul (m : ℕ) {p : Fin (m + 1) → ℝ}
    (hp : IsProbDist p) {τ t : ℝ} (hτ : 0 < τ) (ht : t ∈ Icc 0 τ) :
    |deriv (bernsteinMixturePDFReal m p τ) t| ≤ (m : ℝ) * ((m : ℝ) + 1) / τ ^ 2 := by
  rw [(hasDerivAt_bernsteinMixturePDFReal m p τ t).deriv]
  exact abs_sum_mul_div_le hp.nonneg hp.sum_eq_one
    (fun j ↦ abs_deriv_bernsteinBetaPDFReal_le_mul m j
      ⟨div_nonneg ht.1 hτ.le, (div_le_one hτ).mpr ht.2⟩) (pow_pos hτ 2)

/-- Uniform first-derivative bound `|f_m'(t)| ≤ (m + 1) ^ 2 / τ ^ 2` on `[0, τ]`. -/
theorem abs_deriv_bernsteinMixturePDFReal_le (m : ℕ) {p : Fin (m + 1) → ℝ} (hp : IsProbDist p)
    {τ t : ℝ} (hτ : 0 < τ) (ht : t ∈ Icc 0 τ) :
    |deriv (bernsteinMixturePDFReal m p τ) t| ≤ ((m : ℝ) + 1) ^ 2 / τ ^ 2 :=
  (abs_deriv_bernsteinMixturePDFReal_le_mul m hp hτ ht).trans
    (div_le_div_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) m]) (sq_nonneg τ))

/-- Second-derivative bound `|f_m''(t)| ≤ 2 * (m + 1) ^ 3 / τ ^ 3` on `[0, τ]`. -/
theorem abs_iteratedDeriv_two_bernsteinMixturePDFReal_le (m : ℕ) {p : Fin (m + 1) → ℝ}
    (hp : IsProbDist p) {τ t : ℝ} (hτ : 0 < τ) (ht : t ∈ Icc 0 τ) :
    |iteratedDeriv 2 (bernsteinMixturePDFReal m p τ) t| ≤ 2 * ((m : ℝ) + 1) ^ 3 / τ ^ 3 := by
  rw [iteratedDeriv_bernsteinMixturePDFReal m p τ 2 t]
  exact abs_sum_mul_div_le hp.nonneg hp.sum_eq_one
    (fun j ↦ abs_iteratedDeriv_two_bernsteinBetaPDFReal_le m j
      ⟨div_nonneg ht.1 hτ.le, (div_le_one hτ).mpr ht.2⟩) (pow_pos hτ 3)

end BernsteinMixture

/-! ### Guan (2017) Lemma 2.2 degree elevation -/

section DegreeElevation

/-- Guan's single-step degree-elevation map from `Fin (m + 1) → ℝ` to `Fin (m + 2) → ℝ`:
coordinate `j` receives `(j / (m + 2)) * p (j - 1) + ((m + 1 - j) / (m + 2)) * p j`. -/
noncomputable def bernsteinElevateWeights (m : ℕ) (p : Fin (m + 1) → ℝ) : Fin (m + 2) → ℝ :=
  fun j ↦
    (if hj : 0 < (j : ℕ) then
      ((j : ℝ) / ((m : ℝ) + 2)) * p ⟨(j : ℕ) - 1, by have := j.isLt; omega⟩ else 0) +
    (if hj : (j : ℕ) ≤ m then
      (((m + 1 - (j : ℕ) : ℕ) : ℝ) / ((m : ℝ) + 2)) * p ⟨(j : ℕ), by omega⟩ else 0)

lemma bernsteinElevateWeights_def (m : ℕ) (p : Fin (m + 1) → ℝ) :
    bernsteinElevateWeights m p = fun j : Fin (m + 2) ↦
      (if hj : 0 < (j : ℕ) then
        ((j : ℝ) / ((m : ℝ) + 2)) * p ⟨(j : ℕ) - 1, by have := j.isLt; omega⟩ else 0) +
      (if hj : (j : ℕ) ≤ m then
        (((m + 1 - (j : ℕ) : ℕ) : ℝ) / ((m : ℝ) + 2)) * p ⟨(j : ℕ), by omega⟩ else 0) := rfl

@[simp, grind =]
lemma bernsteinElevateWeights_apply (m : ℕ) (p : Fin (m + 1) → ℝ) (j : Fin (m + 2)) :
    bernsteinElevateWeights m p j =
      (if hj : 0 < (j : ℕ) then
        ((j : ℝ) / ((m : ℝ) + 2)) * p ⟨(j : ℕ) - 1, by have := j.isLt; omega⟩ else 0) +
      (if hj : (j : ℕ) ≤ m then
        (((m + 1 - (j : ℕ) : ℕ) : ℝ) / ((m : ℝ) + 2)) * p ⟨(j : ℕ), by omega⟩ else 0) := rfl

lemma bernsteinElevateWeights_zero (m : ℕ) (p : Fin (m + 1) → ℝ) :
    bernsteinElevateWeights m p 0 = (((m : ℝ) + 1) / ((m : ℝ) + 2)) * p 0 := by
  simp [bernsteinElevateWeights_apply]

lemma bernsteinElevateWeights_last (m : ℕ) (p : Fin (m + 1) → ℝ) :
    bernsteinElevateWeights m p (Fin.last (m + 1)) =
      (((m : ℝ) + 1) / ((m : ℝ) + 2)) * p (Fin.last m) := by
  have hnot : ¬ (m + 1 ≤ m) := by omega
  simp only [bernsteinElevateWeights_apply, Fin.val_last, Nat.succ_pos, ↓reduceDIte, hnot,
    add_zero, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  congr 1

private lemma sum_bernsteinElevateWeights_mul (m : ℕ) (p : Fin (m + 1) → ℝ)
    (f : Fin (m + 2) → ℝ) :
    ∑ j : Fin (m + 2), bernsteinElevateWeights m p j * f j =
      ∑ k : Fin (m + 1), p k *
        ((((k : ℝ) + 1) / ((m : ℝ) + 2)) * f k.succ +
          ((((m + 1 - (k : ℕ) : ℕ) : ℝ)) / ((m : ℝ) + 2)) * f k.castSucc) := by
  simp_rw [bernsteinElevateWeights_apply, add_mul, Finset.sum_add_distrib]
  conv_lhs => arg 1; rw [Fin.sum_univ_succ]
  conv_lhs => arg 2; rw [Fin.sum_univ_castSucc]
  have hnot : ¬ (m + 1 ≤ m) := by omega
  simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_mul, zero_add, Fin.val_succ,
    Nat.succ_pos, Nat.add_sub_cancel, Fin.eta, Nat.cast_add, Nat.cast_one, Fin.val_last, hnot,
    add_zero, Fin.val_castSucc]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [dite_eq_left (Nat.lt_succ_iff.mp k.isLt)]; ring

private lemma bernsteinBetaPDFReal_elevate_step (m : ℕ) (k : Fin (m + 1)) (u : ℝ) :
    (((k : ℝ) + 1) / ((m : ℝ) + 2)) * bernsteinBetaPDFReal (m + 1) ((k : ℕ) + 1) u +
        ((((m + 1 - (k : ℕ) : ℕ) : ℝ)) / ((m : ℝ) + 2)) * bernsteinBetaPDFReal (m + 1) k u =
      bernsteinBetaPDFReal m k u := by
  have hk : (k : ℕ) ≤ m := Nat.lt_succ_iff.mp k.isLt
  have hm2 : ((m : ℝ) + 2) ≠ 0 := by positivity
  have hch1 : (((m + 1).choose (k + 1) : ℕ) : ℝ) * ((k : ℝ) + 1) =
      ((m : ℝ) + 1) * (m.choose k : ℝ) := by exact_mod_cast (Nat.add_one_mul_choose_eq m k).symm
  have hch2 : (((m + 1).choose k : ℕ) : ℝ) * ((m + 1 - (k : ℕ) : ℕ) : ℝ) =
      (m.choose k : ℝ) * ((m : ℝ) + 1) := by exact_mod_cast (Nat.choose_mul_succ_eq m k).symm
  have hpow1 : m + 1 - ((k : ℕ) + 1) = m - k := by omega
  have hpow2 : m + 1 - (k : ℕ) = (m - k) + 1 := by omega
  simp only [bernsteinBetaPDFReal_apply]
  rw [hpow1, pow_succ u (k : ℕ), show (1 - u) ^ (m + 1 - (k : ℕ)) = (1 - u) ^ (m - k) * (1 - u) by
      rw [hpow2, pow_succ],
    show ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 2 by push_cast; ring]
  field_simp [hm2]
  linear_combination (u ^ (k : ℕ) * u * (1 - u) ^ (m - k)) * hch1 +
    (u ^ (k : ℕ) * (1 - u) ^ (m - k) * (1 - u)) * hch2

/-- `ProbabilityTheory.bernsteinElevateWeights` preserves `ProbabilityTheory.IsProbDist`. -/
lemma isProbDist_bernsteinElevateWeights (m : ℕ) {p : Fin (m + 1) → ℝ} (hp : IsProbDist p) :
    IsProbDist (bernsteinElevateWeights m p) := by
  refine isProbDist_iff.mpr ⟨fun j ↦ ?_, ?_⟩
  · rw [bernsteinElevateWeights_apply]
    exact add_nonneg (by split_ifs; exacts [mul_nonneg (by positivity) (hp.nonneg _), le_rfl])
      (by split_ifs; exacts [mul_nonneg (by positivity) (hp.nonneg _), le_rfl])
  · have h := sum_bernsteinElevateWeights_mul m p (fun _ ↦ 1)
    simp only [mul_one] at h
    refine (h.trans ?_).trans hp.sum_eq_one
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : (k : ℕ) ≤ m + 1 := Nat.le_succ_of_le (Nat.lt_succ_iff.mp k.isLt)
    rw [Nat.cast_sub hk, Nat.cast_add, Nat.cast_one]
    have hm2 : ((m : ℝ) + 2) ≠ 0 := by positivity
    field_simp [hm2]; ring

/-- `ProbabilityTheory.bernsteinElevateWeights` preserves strict positivity of all coordinates. -/
lemma bernsteinElevateWeights_pos (m : ℕ) {p : Fin (m + 1) → ℝ} (hp : ∀ j, 0 < p j)
    (j : Fin (m + 2)) : 0 < bernsteinElevateWeights m p j := by
  rw [bernsteinElevateWeights_apply]
  rcases eq_or_ne (j : ℕ) 0 with hj0 | hj0
  · simp only [hj0, lt_self_iff_false, ↓reduceDIte, zero_add, Nat.zero_le, Nat.sub_zero]
    exact mul_pos (by positivity) (hp _)
  · rw [dite_eq_left (Nat.pos_of_ne_zero hj0)]
    exact add_pos_of_pos_of_nonneg (mul_pos (by positivity) (hp _))
      (by split_ifs; exacts [mul_nonneg (by positivity) (hp _).le, le_rfl])

/-- Guan's single-step degree elevation preserves `bernsteinMixturePDFReal` identically. -/
theorem bernsteinMixturePDFReal_bernsteinElevateWeights (m : ℕ) (p : Fin (m + 1) → ℝ)
    (τ t : ℝ) :
    bernsteinMixturePDFReal (m + 1) (bernsteinElevateWeights m p) τ t =
      bernsteinMixturePDFReal m p τ t := by
  rw [bernsteinMixturePDFReal_apply, bernsteinMixturePDFReal_apply]
  congr 1; rw [sum_bernsteinElevateWeights_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Fin.val_succ, Fin.val_castSucc]; congr 1
  exact bernsteinBetaPDFReal_elevate_step m k (t / τ)

/-- Guan's single-step degree elevation preserves `bernsteinMixtureSurvival` identically. -/
theorem bernsteinMixtureSurvival_bernsteinElevateWeights (m : ℕ) (p : Fin (m + 1) → ℝ)
    (τ t : ℝ) :
    bernsteinMixtureSurvival (m + 1) (bernsteinElevateWeights m p) τ t =
      bernsteinMixtureSurvival m p τ t := by
  rw [bernsteinMixtureSurvival_apply, bernsteinMixtureSurvival_apply,
    sum_bernsteinElevateWeights_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Fin.val_succ, Fin.val_castSucc, bernsteinBetaSurvival_apply]; congr 1
  have h1 : (((k : ℝ) + 1) / ((m : ℝ) + 2)) +
      (((m + 1 - (k : ℕ) : ℕ) : ℝ) / ((m : ℝ) + 2)) = 1 := by
    have hk : (k : ℕ) ≤ m + 1 := Nat.le_succ_of_le (Nat.lt_succ_iff.mp k.isLt)
    rw [Nat.cast_sub hk, Nat.cast_add, Nat.cast_one]
    have hm2 : ((m : ℝ) + 2) ≠ 0 := by positivity
    field_simp [hm2]; ring
  have hint : ∫ u in (0 : ℝ)..(t / τ),
      ((((k : ℝ) + 1) / ((m : ℝ) + 2)) * bernsteinBetaPDFReal (m + 1) ((k : ℕ) + 1) u +
        (((m + 1 - (k : ℕ) : ℕ) : ℝ) / ((m : ℝ) + 2)) * bernsteinBetaPDFReal (m + 1) k u) =
      ∫ u in (0 : ℝ)..(t / τ), bernsteinBetaPDFReal m k u :=
    intervalIntegral.integral_congr fun u _ ↦ bernsteinBetaPDFReal_elevate_step m k u
  rw [intervalIntegral.integral_add
      (((contDiff_bernsteinBetaPDFReal (m + 1) ((k : ℕ) + 1) 0).continuous.const_mul
        _).intervalIntegrable 0 (t / τ))
      (((contDiff_bernsteinBetaPDFReal (m + 1) k 0).continuous.const_mul _).intervalIntegrable
        0 (t / τ)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint
  linarith

/-- Iterated `k`-step Guan degree elevation from degree `m` to `m + k`. -/
noncomputable def bernsteinElevateWeightsSteps (m : ℕ) :
    (k : ℕ) → (Fin (m + 1) → ℝ) → Fin (m + k + 1) → ℝ
  | 0, p => p
  | k + 1, p => bernsteinElevateWeights (m + k) (bernsteinElevateWeightsSteps m k p)

@[simp, grind =]
lemma bernsteinElevateWeightsSteps_zero (m : ℕ) (p : Fin (m + 1) → ℝ) :
    bernsteinElevateWeightsSteps m 0 p = p := rfl

@[simp, grind =]
lemma bernsteinElevateWeightsSteps_succ (m k : ℕ) (p : Fin (m + 1) → ℝ) :
    bernsteinElevateWeightsSteps m (k + 1) p =
      bernsteinElevateWeights (m + k) (bernsteinElevateWeightsSteps m k p) := rfl

lemma isProbDist_bernsteinElevateWeightsSteps (m k : ℕ) {p : Fin (m + 1) → ℝ}
    (hp : IsProbDist p) : IsProbDist (bernsteinElevateWeightsSteps m k p) := by
  induction k with
  | zero => exact hp
  | succ k ih => exact isProbDist_bernsteinElevateWeights (m + k) ih

lemma bernsteinElevateWeightsSteps_pos (m k : ℕ) {p : Fin (m + 1) → ℝ} (hp : ∀ j, 0 < p j) :
    ∀ j, 0 < bernsteinElevateWeightsSteps m k p j := by
  induction k with | zero => exact hp | succ k ih => exact bernsteinElevateWeights_pos (m + k) ih

/-- `bernsteinElevateWeightsSteps` preserves `bernsteinMixturePDFReal` identically. -/
theorem bernsteinMixturePDFReal_bernsteinElevateWeightsSteps (m k : ℕ) (p : Fin (m + 1) → ℝ)
    (τ t : ℝ) :
    bernsteinMixturePDFReal (m + k) (bernsteinElevateWeightsSteps m k p) τ t =
      bernsteinMixturePDFReal m p τ t := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change bernsteinMixturePDFReal ((m + k) + 1)
        (bernsteinElevateWeights (m + k) (bernsteinElevateWeightsSteps m k p)) τ t = _
    rw [bernsteinMixturePDFReal_bernsteinElevateWeights, ih]

/-- `bernsteinElevateWeightsSteps` preserves `bernsteinMixtureSurvival` identically. -/
theorem bernsteinMixtureSurvival_bernsteinElevateWeightsSteps (m k : ℕ) (p : Fin (m + 1) → ℝ)
    (τ t : ℝ) :
    bernsteinMixtureSurvival (m + k) (bernsteinElevateWeightsSteps m k p) τ t =
      bernsteinMixtureSurvival m p τ t := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change bernsteinMixtureSurvival ((m + k) + 1)
        (bernsteinElevateWeights (m + k) (bernsteinElevateWeightsSteps m k p)) τ t = _
    rw [bernsteinMixtureSurvival_bernsteinElevateWeights, ih]

/-- Target-degree Guan elevation from degree `m` to any target degree `n ≥ m`. -/
noncomputable def bernsteinElevateWeightsTo (m n : ℕ) (hmn : m ≤ n) (p : Fin (m + 1) → ℝ) :
    Fin (n + 1) → ℝ :=
  fun j ↦ bernsteinElevateWeightsSteps m (n - m) p (j.cast (by omega))

lemma bernsteinElevateWeightsTo_def (m n : ℕ) (hmn : m ≤ n) (p : Fin (m + 1) → ℝ) :
    bernsteinElevateWeightsTo m n hmn p =
      fun j ↦ bernsteinElevateWeightsSteps m (n - m) p (j.cast (by omega)) := rfl

@[simp, grind =]
lemma bernsteinElevateWeightsTo_apply (m n : ℕ) (hmn : m ≤ n) (p : Fin (m + 1) → ℝ)
    (j : Fin (n + 1)) :
    bernsteinElevateWeightsTo m n hmn p j =
      bernsteinElevateWeightsSteps m (n - m) p (j.cast (by omega)) := rfl

lemma bernsteinElevateWeightsTo_self (m : ℕ) (p : Fin (m + 1) → ℝ) :
    bernsteinElevateWeightsTo m m le_rfl p = p := by
  ext j
  have hstep : ∀ (k : ℕ) (_ : k = 0) (x : Fin (m + k + 1)),
      (x : ℕ) = (j : ℕ) → bernsteinElevateWeightsSteps m k p x = p j := by
    rintro _ rfl x hx; exact congrArg p (Fin.ext hx)
  exact hstep (m - m) (Nat.sub_self m) _ rfl

lemma bernsteinElevateWeightsTo_succ {m n : ℕ} (hmn : m ≤ n) (p : Fin (m + 1) → ℝ) :
    bernsteinElevateWeightsTo m (n + 1) (Nat.le_succ_of_le hmn) p =
      bernsteinElevateWeights n (bernsteinElevateWeightsTo m n hmn p) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  ext j
  have hcast : ∀ {k₁ k₂ : ℕ} (_ : k₁ = k₂) (x₁ : Fin (m + k₁ + 1)) (x₂ : Fin (m + k₂ + 1)),
      (x₁ : ℕ) = (x₂ : ℕ) →
        bernsteinElevateWeightsSteps m k₁ p x₁ = bernsteinElevateWeightsSteps m k₂ p x₂ := by
    rintro k₁ _ rfl x₁ x₂ hx; exact congrArg _ (Fin.ext hx)
  rw [bernsteinElevateWeightsTo_apply, hcast (by omega : m + d + 1 - m = d + 1) _
      (j.cast (by omega)) rfl,
    bernsteinElevateWeightsSteps_succ, bernsteinElevateWeights_apply,
    bernsteinElevateWeights_apply]
  simp only [Fin.val_cast]
  congr 1 <;> (split_ifs; exacts [congrArg _ (hcast (by omega) _ _ rfl), rfl])

/-- `ProbabilityTheory.bernsteinElevateWeightsTo` preserves `ProbabilityTheory.IsProbDist`. -/
lemma isProbDist_bernsteinElevateWeightsTo {m n : ℕ} (hmn : m ≤ n) {p : Fin (m + 1) → ℝ}
    (hp : IsProbDist p) : IsProbDist (bernsteinElevateWeightsTo m n hmn p) :=
  (isProbDist_bernsteinElevateWeightsSteps m (n - m) hp).comp_equiv
    (finCongr (by omega : n + 1 = m + (n - m) + 1))

lemma bernsteinElevateWeightsTo_pos {m n : ℕ} (hmn : m ≤ n) {p : Fin (m + 1) → ℝ}
    (hp : ∀ j, 0 < p j) (j : Fin (n + 1)) : 0 < bernsteinElevateWeightsTo m n hmn p j :=
  bernsteinElevateWeightsSteps_pos m (n - m) hp _

/-- Target-degree Guan elevation preserves `bernsteinMixturePDFReal` identically. -/
theorem bernsteinMixturePDFReal_bernsteinElevateWeightsTo {m n : ℕ} (hmn : m ≤ n)
    (p : Fin (m + 1) → ℝ) (τ t : ℝ) :
    bernsteinMixturePDFReal n (bernsteinElevateWeightsTo m n hmn p) τ t =
      bernsteinMixturePDFReal m p τ t := by
  induction n, hmn using Nat.le_induction with
  | base => rw [bernsteinElevateWeightsTo_self]
  | succ k hmk ih =>
    rw [bernsteinElevateWeightsTo_succ hmk, bernsteinMixturePDFReal_bernsteinElevateWeights, ih]

/-- Target-degree Guan elevation preserves `bernsteinMixtureSurvival` identically. -/
theorem bernsteinMixtureSurvival_bernsteinElevateWeightsTo {m n : ℕ} (hmn : m ≤ n)
    (p : Fin (m + 1) → ℝ) (τ t : ℝ) :
    bernsteinMixtureSurvival n (bernsteinElevateWeightsTo m n hmn p) τ t =
      bernsteinMixtureSurvival m p τ t := by
  induction n, hmn using Nat.le_induction with
  | base => rw [bernsteinElevateWeightsTo_self]
  | succ k hmk ih =>
    rw [bernsteinElevateWeightsTo_succ hmk, bernsteinMixtureSurvival_bernsteinElevateWeights, ih]

/-- Guan (2017) Lemma 2.2 (general simplex form): every Bernstein–Beta mixture distribution of
degree `m` can be represented identically at any higher degree `n ≥ m` by a simplex weight vector
`q : Fin (n + 1) → ℝ` preserving both density and survival everywhere. -/
theorem exists_isProbDist_bernsteinMixture_eq_of_le {m n : ℕ} (hmn : m ≤ n)
    {p : Fin (m + 1) → ℝ} (hp : IsProbDist p) :
    ∃ q : Fin (n + 1) → ℝ, IsProbDist q ∧
      (∀ τ t, bernsteinMixturePDFReal n q τ t = bernsteinMixturePDFReal m p τ t) ∧
      (∀ τ t, bernsteinMixtureSurvival n q τ t = bernsteinMixtureSurvival m p τ t) :=
  ⟨bernsteinElevateWeightsTo m n hmn p, isProbDist_bernsteinElevateWeightsTo hmn hp,
    fun τ t ↦ bernsteinMixturePDFReal_bernsteinElevateWeightsTo hmn p τ t,
    fun τ t ↦ bernsteinMixtureSurvival_bernsteinElevateWeightsTo hmn p τ t⟩

/-- Guan (2017) Lemma 2.2 (strictly positive interior form): every strictly positive simplex weight
vector of degree `m` elevates to a strictly positive simplex weight vector of any higher degree
`n ≥ m` preserving both density and survival everywhere. -/
theorem exists_isProbDist_pos_bernsteinMixture_eq_of_le {m n : ℕ} (hmn : m ≤ n)
    {p : Fin (m + 1) → ℝ} (hp : IsProbDist p) (hpos : ∀ j, 0 < p j) :
    ∃ q : Fin (n + 1) → ℝ, IsProbDist q ∧ (∀ k, 0 < q k) ∧
      (∀ τ t, bernsteinMixturePDFReal n q τ t = bernsteinMixturePDFReal m p τ t) ∧
      (∀ τ t, bernsteinMixtureSurvival n q τ t = bernsteinMixtureSurvival m p τ t) :=
  ⟨bernsteinElevateWeightsTo m n hmn p, isProbDist_bernsteinElevateWeightsTo hmn hp,
    bernsteinElevateWeightsTo_pos hmn hpos,
    fun τ t ↦ bernsteinMixturePDFReal_bernsteinElevateWeightsTo hmn p τ t,
    fun τ t ↦ bernsteinMixtureSurvival_bernsteinElevateWeightsTo hmn p τ t⟩

end DegreeElevation

/-! ### Nontrivial non-vacuity and sharpness witnesses -/

section Witnesses

/-- `[Nontrivial]` positive witness: `uniformProbDist 1` on `Fin 2` is a strictly positive
probability distribution on a nontrivial finite carrier. -/
lemma exists_nontrivial_isProbDist_pos :
    ∃ (X : Type) (_ : Fintype X) (_ : Nontrivial X) (p : X → ℝ), IsProbDist p ∧ ∀ x, 0 < p x :=
  ⟨Fin 2, inferInstance, inferInstance, uniformProbDist 1,
    isProbDist_uniformProbDist 1, uniformProbDist_pos 1⟩

/-- `[Nontrivial]` boundary witness: `Pi.single (0 : Fin 2) 1` satisfies `IsProbDist` on a
nontrivial finite carrier while failing strict coordinate positivity. -/
lemma exists_nontrivial_isProbDist_not_forall_pos :
    ∃ (X : Type) (_ : Fintype X) (_ : Nontrivial X) (p : X → ℝ),
      IsProbDist p ∧ ¬ ∀ x, 0 < p x :=
  ⟨Fin 2, inferInstance, inferInstance, Pi.single 0 1,
    isProbDist_pi_single 0, fun h ↦ by simpa using h 1⟩

/-- Positive mixture-density witness on `[0, 2]` for `Fin 2`. -/
lemma bernsteinMixturePDFReal_fin_two_uniform_pos :
    0 < bernsteinMixturePDFReal 1 (uniformProbDist 1) 2 1 := by
  rw [bernsteinMixturePDFReal_uniformProbDist]; norm_num

/-- Sharpness witness for interior positivity of `bernsteinMixturePDFReal`: on `Fin 2` with
`Pi.single 1 1`, the mixture density vanishes at `t = 0`. -/
lemma bernsteinMixturePDFReal_fin_two_single_zero :
    IsProbDist (Pi.single (1 : Fin 2) 1) ∧
      bernsteinMixturePDFReal 1 (Pi.single (1 : Fin 2) 1) 2 0 = 0 :=
  ⟨isProbDist_pi_single 1, by simp [bernsteinMixturePDFReal_apply, Fin.sum_univ_two]⟩

/-- Sharpness witness for the `τ ≠ 0` guard in `bernsteinMixtureSurvival_self`: under totalized
division `0 / 0 = 0`, evaluating at `τ = 0` gives survival `1 ≠ 0`. -/
lemma bernsteinMixtureSurvival_zero_scale_ne_zero :
    bernsteinMixtureSurvival 1 (uniformProbDist 1) 0 0 ≠ 0 := by
  rw [bernsteinMixtureSurvival_zero 1 (isProbDist_uniformProbDist 1).sum_eq_one 0]
  exact one_ne_zero

/-- Sharpness witness for `j ≤ m` in `bernsteinBetaSurvival_one`: when `m < j`, evaluating at
`t = 1` gives `1 ≠ 0`. -/
lemma bernsteinBetaSurvival_one_of_lt : bernsteinBetaSurvival 1 2 1 ≠ 0 := by
  rw [bernsteinBetaSurvival_of_lt (by norm_num)]; exact one_ne_zero

end Witnesses

end ProbabilityTheory
