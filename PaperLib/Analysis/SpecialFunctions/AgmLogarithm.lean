module

public import Mathlib.Analysis.SpecialFunctions.ArithmeticGeometricMean
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable

import PaperLib.NumberTheory.ModularForms.JacobiTheta.LemniscaticMoment
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Sasaki--Kanada Arithmetic--Geometric Mean Logarithm Theory

This module develops the real-variable theory of Jacobi theta nullwerte in the nome
$q \in (0, 1)$, Gauss--Jacobi quadratic AGM duplication, the Sasaki--Kanada identity expressing
$\log(1 / q)$ via $\mathrm{AGM}(\theta_2(q^4)^2, \theta_3(q^4)^2)$, the quartic truncation
sandwich on $(0, 1 / 4]$, two-stage doubly exponential convergence of the real AGM iteration, and
multiplicative-error perturbation stability of inexact AGM iterations.

## Main declarations

* `Real.jacobiTheta3Real`, `Real.jacobiTheta4Real`, `Real.jacobiTheta2Real`: real Jacobi theta
  nullwerte $\theta_3(q)$, $\theta_4(q)$, and $\theta_2(q)$ on $(0, 1)$, with lattice series,
  parity splittings in $q^4$, positivity, and explicit quartic bounds on $(0, 1 / 4]$.
* `Real.jacobiTheta3Real_sq_add_jacobiTheta4Real_sq_div_two`,
  `Real.jacobiTheta3Real_mul_jacobiTheta4Real`,
  `Real.agm_jacobiTheta4Real_sq_jacobiTheta3Real_sq`: Gauss--Jacobi quadratic duplication and
  $\mathrm{AGM}(\theta_4(q)^2, \theta_3(q)^2) = 1$ for $q \in (0, 1)$.
* `Real.jacobiTheta3Real_exp_neg_pi_div`, `Real.jacobiTheta4Real_exp_neg_pi_div_four_mul`,
  `Real.jacobiTheta4Real_pos`, `Real.log_inv_eq_pi_div_four_agm_theta`: Jacobi imaginary
  transformations and the Sasaki--Kanada identity.
* `NNReal.agmSequences_mono`, `NNReal.agm_mono`, `Real.agm_four_mul_sq_le_agm_theta_sq`,
  `Real.abs_log_inv_sub_pi_div_four_agm_le`: AGM monotonicity and the quartic truncation bound
  $|\log(1 / r) - (\pi / 4) / \mathrm{AGM}(4 r^2, 1)| \le 10 r^4 \log(1 / r)$ for $0 < r \le 1/4$.
* `Real.agmReal`, `Real.agmStep`, `Real.agmIter`, `Real.agmRatio`, `Real.rpow_le_agmRatio`,
  `Real.one_sub_agmRatio_succ_eq`, `Real.one_sub_agmRatio_add_le`,
  `Real.agmIter_fst_sub_agmReal_div_le`, `Real.abs_agmReal_div_agmIter_fst_sub_one_le`,
  `Real.abs_agmIter_fst_sub_agmReal_div_le_of_half_le`: two-stage doubly exponential AGM
  convergence.
* `Real.inexactAgmStep`, `Real.inexactAgmIter`, `Real.inexactAgmIter_rel_error`,
  `Real.one_sub_mul_le_one_sub_pow_of_le_one`, `Real.one_add_pow_le_one_add_two_mul`,
  `Real.abs_inexactAgmIter_fst_sub_le`, `Real.abs_inv_inexactAgmIter_fst_sub_le`: multiplicative
  perturbation stability of inexact AGM iterations.

## References

* C. F. Gauss (1799), *Arithmetisch-geometrisches Mittel*.
* C. G. J. Jacobi (1829), *Fundamenta Nova Theoriae Functionum Ellipticarum*.
* J. M. Borwein and P. B. Borwein (1987), *Pi and the AGM*, Wiley, Chapters 1--2 and 7.
* R. P. Brent (2020), *The Borwein Brothers, Pi and the AGM*, Springer, Sections 2--3.
-/

public section

noncomputable section

open Complex Filter Set
open scoped Real NNReal Topology

/-! ### 1. Monotonicity of `NNReal.agm` -/

namespace NNReal

/-- Coordinatewise monotonicity of `NNReal.agmSequences` in both arguments. -/
theorem agmSequences_mono {a₁ a₂ b₁ b₂ : ℝ≥0} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (n : ℕ) :
    (agmSequences a₁ b₁ n).1 ≤ (agmSequences a₂ b₂ n).1 ∧
      (agmSequences a₁ b₁ n).2 ≤ (agmSequences a₂ b₂ n).2 := by
  induction n generalizing a₁ a₂ b₁ b₂ with
  | zero => simp only [agmSequences_zero]; exact ⟨by gcongr, by gcongr⟩
  | succ n ih => simp only [agmSequences_succ]; exact ih (by gcongr) (by gcongr)

/-- Monotonicity of `NNReal.agm` in both nonnegative real arguments. -/
theorem agm_mono {a₁ a₂ b₁ b₂ : ℝ≥0} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    agm a₁ b₁ ≤ agm a₂ b₂ :=
  ciInf_mono (OrderBot.bddBelow _) fun n ↦ (agmSequences_mono ha hb n).2

end NNReal

namespace Real

private lemma sqrt_four_eq_two : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-! ### 2. Real Jacobi Theta Nullwerte in the Nome `q` -/

/-- The real Jacobi theta nullwert $\theta_3(q) = 1 + 2 \sum_{n=0}^{\infty} q^{(n+1)^2}$. -/
def jacobiTheta3Real (q : ℝ) : ℝ := 1 + 2 * ∑' n : ℕ, q ^ ((n + 1) ^ 2)

/-- Definitional unfolding of `Real.jacobiTheta3Real`. -/
theorem jacobiTheta3Real_def (q : ℝ) :
    jacobiTheta3Real q = 1 + 2 * ∑' n : ℕ, q ^ ((n + 1) ^ 2) := by rfl

/-- Evaluation $\theta_3(0) = 1$. -/
@[simp] theorem jacobiTheta3Real_zero : jacobiTheta3Real 0 = 1 := by
  rw [jacobiTheta3Real_def]
  simp

/-- The alternating real Jacobi theta nullwert
$\theta_4(q) = 1 + 2 \sum_{n=0}^{\infty} (-1)^{n+1} q^{(n+1)^2}$. -/
def jacobiTheta4Real (q : ℝ) : ℝ := 1 + 2 * ∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * q ^ ((n + 1) ^ 2)

/-- Definitional unfolding of `Real.jacobiTheta4Real`. -/
theorem jacobiTheta4Real_def (q : ℝ) :
    jacobiTheta4Real q = 1 + 2 * ∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * q ^ ((n + 1) ^ 2) := by rfl

/-- Evaluation $\theta_4(0) = 1$. -/
@[simp] theorem jacobiTheta4Real_zero : jacobiTheta4Real 0 = 1 := by
  rw [jacobiTheta4Real_def]
  simp

/-- The half-integer real Jacobi theta nullwert
$\theta_2(q) = 2 q^{1/4} \sum_{n=0}^{\infty} q^{n(n+1)}$. -/
def jacobiTheta2Real (q : ℝ) : ℝ := 2 * q ^ ((1 : ℝ) / 4) * ∑' n : ℕ, q ^ (n * (n + 1))

/-- Definitional unfolding of `Real.jacobiTheta2Real`. -/
theorem jacobiTheta2Real_def (q : ℝ) :
    jacobiTheta2Real q = 2 * q ^ ((1 : ℝ) / 4) * ∑' n : ℕ, q ^ (n * (n + 1)) := by rfl

/-- Evaluation $\theta_2(0) = 0$. -/
@[simp] theorem jacobiTheta2Real_zero : jacobiTheta2Real 0 = 0 := by
  rw [jacobiTheta2Real_def, zero_rpow (by norm_num : ((1 : ℝ) / 4) ≠ 0), mul_zero, zero_mul]

/-! ### 3. Summability, Parity Splittings, Lattice Series, and Quartic Bounds -/

/-- For $0 \le q < 1$, the series $\sum_{n=0}^{\infty} q^{(n+1)^2}$ is summable. -/
theorem summable_pow_succ_sq {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable fun n : ℕ ↦ q ^ ((n + 1) ^ 2) :=
  .of_nonneg_of_le (fun _ ↦ pow_nonneg hq0 _)
    (fun n ↦ pow_le_pow_of_le_one hq0 hq1.le (Nat.le_self_pow two_ne_zero (n + 1)))
    ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hq0 hq1))

/-- For $0 \le q < 1$, $\sum_{n=0}^{\infty} (-1)^{n+1} q^{(n+1)^2}$ is summable. -/
theorem summable_alt_pow_succ_sq {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable fun n : ℕ ↦ (-1 : ℝ) ^ (n + 1) * q ^ ((n + 1) ^ 2) := by
  refine .of_norm ((summable_pow_succ_sq hq0 hq1).congr fun n ↦ ?_)
  rw [norm_mul, norm_pow, Real.norm_eq_abs, abs_neg, abs_one, one_pow, one_mul,
    Real.norm_of_nonneg (pow_nonneg hq0 _)]

/-- For $0 \le q < 1$, $\sum_{n=0}^{\infty} q^{n(n+1)}$ is summable. -/
theorem summable_pow_mul_succ {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable fun n : ℕ ↦ q ^ (n * (n + 1)) :=
  .of_nonneg_of_le (fun _ ↦ pow_nonneg hq0 _)
    (fun n ↦ pow_le_pow_of_le_one hq0 hq1.le (Nat.le_mul_of_pos_right n (Nat.succ_pos n)))
    (summable_geometric_of_lt_one hq0 hq1)

/-- Rational-exponent simplification $\theta_2(q^4) = 2 q \sum_{n=0}^{\infty} q^{4 n (n + 1)}$
for $q \ge 0$. -/
theorem jacobiTheta2Real_pow_four {q : ℝ} (hq : 0 ≤ q) :
    jacobiTheta2Real (q ^ 4) = 2 * q * ∑' n : ℕ, q ^ (4 * n * (n + 1)) := by
  rw [jacobiTheta2Real_def]
  have hrpow : (q ^ 4) ^ ((1 : ℝ) / 4) = q := by
    rw [← Real.rpow_natCast q 4, ← Real.rpow_mul hq]; norm_num
  rw [hrpow]
  congr 1; refine tsum_congr fun n ↦ ?_; rw [← pow_mul, mul_assoc]

private def natParityEquiv : ℕ ⊕ ℕ ≃ ℕ where
  toFun | .inl n => 2 * n | .inr n => 2 * n + 1
  invFun m := if m % 2 = 0 then .inl (m / 2) else .inr (m / 2)
  left_inv
    | .inl n => by
      have h : (2 * n) % 2 = 0 := by omega
      dsimp only
      simp only [h, ↓reduceIte, Sum.inl.injEq]
      omega
    | .inr n => by
      have h : (2 * n + 1) % 2 ≠ 0 := by omega
      dsimp only
      simp only [h, ↓reduceIte, Sum.inr.injEq]
      omega
  right_inv m := by by_cases h : m % 2 = 0 <;> simp only [h, ↓reduceIte] <;> omega

private lemma tsum_nat_even_add_odd {f : ℕ → ℝ} (hf : Summable f) :
    (∑' m : ℕ, f m) = (∑' n : ℕ, f (2 * n)) + ∑' n : ℕ, f (2 * n + 1) := by
  have hcomp : Summable (f ∘ natParityEquiv) := (Equiv.summable_iff natParityEquiv).mpr hf
  rw [← natParityEquiv.tsum_eq f]
  exact Summable.tsum_sum (hcomp.comp_injective Sum.inl_injective)
    (hcomp.comp_injective Sum.inr_injective)

/-- Parity decomposition $\theta_3(q) = \theta_3(q^4) + \theta_2(q^4)$ for $0 \le q < 1$. -/
theorem jacobiTheta3Real_eq_add_pow_four {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    jacobiTheta3Real q = jacobiTheta3Real (q ^ 4) + jacobiTheta2Real (q ^ 4) := by
  rw [jacobiTheta3Real_def q, tsum_nat_even_add_odd (summable_pow_succ_sq hq0 hq1),
    jacobiTheta3Real_def (q ^ 4), jacobiTheta2Real_pow_four hq0]
  have heven : (∑' n : ℕ, q ^ ((2 * n + 1) ^ 2)) = q * ∑' n : ℕ, q ^ (4 * n * (n + 1)) := by
    rw [← tsum_mul_left]; refine tsum_congr fun n ↦ ?_
    rw [show (2 * n + 1) ^ 2 = 1 + 4 * n * (n + 1) by ring, pow_add, pow_one]
  have hodd : (∑' n : ℕ, q ^ ((2 * n + 1 + 1) ^ 2)) = ∑' n : ℕ, (q ^ 4) ^ ((n + 1) ^ 2) :=
    tsum_congr fun n ↦ by rw [← pow_mul]; congr 1; ring
  rw [heven, hodd]; ring

/-- Alternating parity decomposition $\theta_4(q) = \theta_3(q^4) - \theta_2(q^4)$ for
$0 \le q < 1$. -/
theorem jacobiTheta4Real_eq_sub_pow_four {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    jacobiTheta4Real q = jacobiTheta3Real (q ^ 4) - jacobiTheta2Real (q ^ 4) := by
  rw [jacobiTheta4Real_def q, tsum_nat_even_add_odd (summable_alt_pow_succ_sq hq0 hq1),
    jacobiTheta3Real_def (q ^ 4), jacobiTheta2Real_pow_four hq0]
  have heven : (∑' n : ℕ, (-1 : ℝ) ^ (2 * n + 1) * q ^ ((2 * n + 1) ^ 2)) =
      -(q * ∑' n : ℕ, q ^ (4 * n * (n + 1))) := by
    rw [← tsum_mul_left, ← tsum_neg]; refine tsum_congr fun n ↦ ?_
    have hsign : (-1 : ℝ) ^ (2 * n + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
    rw [hsign, show (2 * n + 1) ^ 2 = 1 + 4 * n * (n + 1) by ring, pow_add, pow_one]; ring
  have hodd : (∑' n : ℕ, (-1 : ℝ) ^ (2 * n + 1 + 1) * q ^ ((2 * n + 1 + 1) ^ 2)) =
      ∑' n : ℕ, (q ^ 4) ^ ((n + 1) ^ 2) := by
    refine tsum_congr fun n ↦ ?_
    have hsign : (-1 : ℝ) ^ (2 * n + 1 + 1) = 1 := by
      rw [show 2 * n + 1 + 1 = 2 * (n + 1) by ring, pow_mul]; norm_num
    rw [hsign, one_mul, ← pow_mul]; congr 1; ring
  rw [heven, hodd]; ring

/-- Linear parity relation $\theta_4(q) = 2 \theta_3(q^4) - \theta_3(q)$ for $0 \le q < 1$. -/
theorem jacobiTheta4Real_eq_two_mul_pow_four_sub {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    jacobiTheta4Real q = 2 * jacobiTheta3Real (q ^ 4) - jacobiTheta3Real q := by
  linarith [jacobiTheta3Real_eq_add_pow_four hq0 hq1, jacobiTheta4Real_eq_sub_pow_four hq0 hq1]

private lemma exp_neg_pi_mul_nat_eq_pow {q : ℝ} (hq0 : 0 < q) (k : ℕ) :
    Real.exp (-Real.pi * (k : ℝ) * (-Real.log q / Real.pi)) = q ^ k := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [show -Real.pi * (k : ℝ) * (-Real.log q / Real.pi) = Real.log q * (k : ℝ) by field_simp,
    ← Real.rpow_def_of_pos hq0, Real.rpow_natCast]

private lemma int_cast_sq_eq_natAbs_sq (n : ℤ) : (n : ℝ) ^ 2 = ((n.natAbs ^ 2 : ℕ) : ℝ) := by
  push_cast
  rcases Int.natAbs_eq n with h | h
  · exact congrArg (fun z : ℤ ↦ (z : ℝ) ^ 2) h
  · exact (congrArg (fun z : ℤ ↦ (z : ℝ) ^ 2) h).trans
      (by rw [Int.cast_neg, Int.cast_natCast, neg_sq])

private lemma neg_one_zpow_eq_pow_natAbs (n : ℤ) : (-1 : ℝ) ^ n = (-1 : ℝ) ^ n.natAbs := by
  cases n with
  | ofNat _ => rfl
  | negSucc m =>
    change (-1 : ℝ) ^ (-(↑(m + 1) : ℤ)) = (-1 : ℝ) ^ (m + 1)
    rw [zpow_neg, zpow_natCast, ← inv_pow, inv_neg, inv_one]

private lemma jacobiTheta3Real_eq_jacobiTheta₃ {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    jacobiTheta3Real q = jacobiTheta₃ (-Real.log q / Real.pi) := by
  have hx : 0 < -Real.log q / Real.pi := div_pos (neg_pos.mpr (Real.log_neg hq0 hq1)) Real.pi_pos
  rw [jacobiTheta₃_eq_one_add_two_mul_riemannPsi hx, jacobiTheta3Real_def, riemannPsi_def]
  congr 2; refine tsum_congr fun n ↦ ?_
  rw [show ((n + 1 : ℕ) : ℝ) ^ 2 = (((n + 1) ^ 2 : ℕ) : ℝ) by push_cast; ring,
    exp_neg_pi_mul_nat_eq_pow hq0 ((n + 1) ^ 2)]

private lemma jacobiTheta4Real_eq_jacobiTheta₄ {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    jacobiTheta4Real q = jacobiTheta₄ (-Real.log q / Real.pi) := by
  have hx : 0 < -Real.log q / Real.pi := div_pos (neg_pos.mpr (Real.log_neg hq0 hq1)) Real.pi_pos
  have hq4_pos : 0 < q ^ 4 := pow_pos hq0 4
  have hq4_lt : q ^ 4 < 1 := pow_lt_one₀ hq0.le hq1 (by norm_num)
  have hlog4 : -Real.log (q ^ 4) / Real.pi = 4 * (-Real.log q / Real.pi) := by
    rw [Real.log_pow]; push_cast; ring
  rw [jacobiTheta4Real_eq_two_mul_pow_four_sub hq0.le hq1,
    jacobiTheta3Real_eq_jacobiTheta₃ hq4_pos hq4_lt, jacobiTheta3Real_eq_jacobiTheta₃ hq0 hq1,
    hlog4]
  linarith [jacobiTheta₃_add_jacobiTheta₄ hx]

/-- Integer lattice representation $\theta_3(q) = \sum_{n \in \mathbb{Z}} q^{|n|^2}$ for
$0 \le q < 1$. -/
theorem jacobiTheta3Real_eq_tsum_int {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    jacobiTheta3Real q = ∑' n : ℤ, q ^ (n.natAbs ^ 2) := by
  rcases hq0.eq_or_lt with rfl | hq0
  · rw [jacobiTheta3Real_zero, tsum_eq_single 0]
    · simp
    · intro n hn
      exact zero_pow (pow_ne_zero 2 (Int.natAbs_ne_zero.mpr hn))
  · rw [jacobiTheta3Real_eq_jacobiTheta₃ hq0 hq1, jacobiTheta₃_def]
    refine tsum_congr fun n ↦ ?_
    rw [int_cast_sq_eq_natAbs_sq, exp_neg_pi_mul_nat_eq_pow hq0 (n.natAbs ^ 2)]

/-- Integer lattice representation
$\theta_4(q) = \sum_{n \in \mathbb{Z}} (-1)^{|n|} q^{|n|^2}$ for $0 \le q < 1$. -/
theorem jacobiTheta4Real_eq_tsum_int {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    jacobiTheta4Real q = ∑' n : ℤ, (-1 : ℝ) ^ n.natAbs * q ^ (n.natAbs ^ 2) := by
  rcases hq0.eq_or_lt with rfl | hq0
  · rw [jacobiTheta4Real_zero, tsum_eq_single 0]
    · simp
    · intro n hn
      rw [zero_pow (pow_ne_zero 2 (Int.natAbs_ne_zero.mpr hn)), mul_zero]
  · rw [jacobiTheta4Real_eq_jacobiTheta₄ hq0 hq1, jacobiTheta₄_def]
    refine tsum_congr fun n ↦ ?_
    rw [neg_one_zpow_eq_pow_natAbs, int_cast_sq_eq_natAbs_sq,
      exp_neg_pi_mul_nat_eq_pow hq0 (n.natAbs ^ 2)]

/-- Complex theta bridge $\theta_3(q) = \mathrm{Re}\,\theta\bigl(i (-\log q / \pi)\bigr)$ for
$q \in (0, 1)$. -/
theorem jacobiTheta3Real_eq_re_jacobiTheta {q : ℝ} (hq : q ∈ Ioo 0 1) :
    jacobiTheta3Real q = (jacobiTheta (Complex.I * ((-Real.log q / Real.pi : ℝ) : ℂ))).re := by
  have hx : 0 < -Real.log q / Real.pi :=
    div_pos (neg_pos.mpr (Real.log_neg hq.1 hq.2)) Real.pi_pos
  rw [jacobiTheta3Real_eq_jacobiTheta₃ hq.1 hq.2, jacobiTheta₃_eq_re_jacobiTheta hx]

/-- First-term lower bound $1 + 2 q \le \theta_3(q)$ for $0 \le q < 1$. -/
theorem one_add_two_mul_le_jacobiTheta3Real {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    1 + 2 * q ≤ jacobiTheta3Real q := by
  rw [jacobiTheta3Real_def]
  have hle := (summable_pow_succ_sq hq0 hq1).le_tsum 0 fun k _ ↦ pow_nonneg hq0 _
  norm_num at hle; linarith

/-- Strict lower bound $1 < \theta_3(q)$ for $0 < q < 1$. -/
theorem one_lt_jacobiTheta3Real {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    1 < jacobiTheta3Real q := by linarith [one_add_two_mul_le_jacobiTheta3Real hq0.le hq1]

/-- Strict positivity $0 < \theta_3(q)$ for $0 \le q < 1$. -/
theorem jacobiTheta3Real_pos {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    0 < jacobiTheta3Real q := by linarith [one_add_two_mul_le_jacobiTheta3Real hq0 hq1]

/-- Strict positivity $0 < \theta_2(q)$ for $0 < q < 1$. -/
theorem jacobiTheta2Real_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    0 < jacobiTheta2Real q := by
  rw [jacobiTheta2Real_def]
  have h1 : (1 : ℝ) ≤ ∑' n : ℕ, q ^ (n * (n + 1)) := by
    simpa using (summable_pow_mul_succ hq0.le hq1).le_tsum 0 fun k _ ↦ pow_nonneg hq0.le _
  have hrpow : 0 < q ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hq0 _
  nlinarith

private lemma tsum_pow_succ_eq_div {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    (∑' n : ℕ, q ^ (n + 1)) = q / (1 - q) := by
  simp_rw [pow_succ', tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1, div_eq_mul_inv]

/-- Explicit upper bound $\theta_3(r^4)^2 \le 1 + 10 r^4$ for $0 \le r \le 1 / 4$. -/
theorem jacobiTheta3Real_pow_four_sq_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 4) :
    jacobiTheta3Real (r ^ 4) ^ 2 ≤ 1 + 10 * r ^ 4 := by
  set q : ℝ := r ^ 4
  have hq0 : 0 ≤ q := pow_nonneg hr0 4
  have hq_bound : q ≤ 1 / 256 := (pow_le_pow_left₀ hr0 hr1 4).trans (by norm_num)
  have hq1 : q < 1 := by linarith
  have htail : (∑' n : ℕ, q ^ ((n + 1) ^ 2)) ≤ q / (1 - q) := by
    rw [← tsum_pow_succ_eq_div hq0 hq1]
    exact (summable_pow_succ_sq hq0 hq1).tsum_le_tsum
      (fun n ↦ pow_le_pow_of_le_one hq0 hq1.le (Nat.le_self_pow two_ne_zero (n + 1)))
      ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hq0 hq1))
  have hdiv : q / (1 - q) ≤ (5 / 4) * q := by rw [div_le_iff₀ (by linarith)]; nlinarith
  have hle : jacobiTheta3Real q ≤ 1 + (5 / 2) * q := by rw [jacobiTheta3Real_def]; linarith
  have hsq := pow_le_pow_left₀ (jacobiTheta3Real_pos hq0 hq1).le hle 2
  nlinarith

/-- Explicit lower bound $4 r^2 \le \theta_2(r^4)^2$ for $0 \le r < 1$. -/
theorem four_mul_sq_le_jacobiTheta2Real_pow_four_sq {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    4 * r ^ 2 ≤ jacobiTheta2Real (r ^ 4) ^ 2 := by
  rw [jacobiTheta2Real_pow_four hr0]
  have hsum : Summable fun n : ℕ ↦ r ^ (4 * n * (n + 1)) :=
    (summable_pow_mul_succ (pow_nonneg hr0 4) (pow_lt_one₀ hr0 hr1 (by norm_num))).congr
      fun n ↦ by rw [← pow_mul, mul_assoc]
  have h1 : (1 : ℝ) ≤ ∑' n : ℕ, r ^ (4 * n * (n + 1)) := by
    simpa using hsum.le_tsum 0 fun k _ ↦ pow_nonneg hr0 _
  have hle := le_mul_of_one_le_right (by positivity : 0 ≤ 2 * r) h1
  calc 4 * r ^ 2 = (2 * r) ^ 2 := by ring
    _ ≤ (2 * r * ∑' n : ℕ, r ^ (4 * n * (n + 1))) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hle 2

/-- Explicit upper bound $\theta_2(r^4)^2 \le 4 r^2 (1 + 10 r^4)$ for $0 \le r \le 1 / 4$. -/
theorem jacobiTheta2Real_pow_four_sq_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 4) :
    jacobiTheta2Real (r ^ 4) ^ 2 ≤ 4 * r ^ 2 * (1 + 10 * r ^ 4) := by
  rw [jacobiTheta2Real_pow_four hr0]
  set q : ℝ := r ^ 4
  have hq0 : 0 ≤ q := pow_nonneg hr0 4
  have hq_bound : q ≤ 1 / 256 := (pow_le_pow_left₀ hr0 hr1 4).trans (by norm_num)
  have hq1 : q < 1 := by linarith
  have hsum : Summable fun n : ℕ ↦ r ^ (4 * n * (n + 1)) :=
    (summable_pow_mul_succ hq0 hq1).congr fun n ↦ by rw [← pow_mul, mul_assoc]
  have hsplit : (∑' n : ℕ, r ^ (4 * n * (n + 1))) =
      1 + ∑' m : ℕ, r ^ (4 * (m + 1) * (m + 1 + 1)) := by simpa using hsum.tsum_eq_zero_add
  have htail : (∑' m : ℕ, r ^ (4 * (m + 1) * (m + 1 + 1))) ≤ q / (1 - q) := by
    rw [← tsum_pow_succ_eq_div hq0 hq1]
    refine ((summable_nat_add_iff 1).mpr hsum).tsum_le_tsum (fun m ↦ ?_)
      ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hq0 hq1))
    calc r ^ (4 * (m + 1) * (m + 1 + 1)) ≤ r ^ (4 * (m + 1)) :=
          pow_le_pow_of_le_one hr0 (by linarith)
            (Nat.le_mul_of_pos_right (4 * (m + 1)) (Nat.succ_pos (m + 1)))
      _ = q ^ (m + 1) := by rw [pow_mul]
  have hdiv : q / (1 - q) ≤ (5 / 4) * q := by rw [div_le_iff₀ (by linarith)]; nlinarith
  have hS_sq : (∑' n : ℕ, r ^ (4 * n * (n + 1))) ^ 2 ≤ 1 + 10 * q := by
    have hsq := pow_le_pow_left₀ (tsum_nonneg fun _ ↦ pow_nonneg hr0 _)
      (by linarith : (∑' n : ℕ, r ^ (4 * n * (n + 1))) ≤ 1 + (5 / 4) * q) 2
    nlinarith
  calc (2 * r * ∑' n : ℕ, r ^ (4 * n * (n + 1))) ^ 2
      = 4 * r ^ 2 * (∑' n : ℕ, r ^ (4 * n * (n + 1))) ^ 2 := by ring
    _ ≤ 4 * r ^ 2 * (1 + 10 * q) := mul_le_mul_of_nonneg_left hS_sq (by positivity)

/-! ### 4. Gauss--Jacobi AGM Duplication and Theta Invariant -/

/-- Gauss--Jacobi arithmetic-mean duplication identity: for $0 < q < 1$,
$(\theta_3(q)^2 + \theta_4(q)^2) / 2 = \theta_3(q^2)^2$. -/
theorem jacobiTheta3Real_sq_add_jacobiTheta4Real_sq_div_two {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (jacobiTheta3Real q ^ 2 + jacobiTheta4Real q ^ 2) / 2 = jacobiTheta3Real (q ^ 2) ^ 2 := by
  have hx : 0 < -Real.log q / Real.pi := div_pos (neg_pos.mpr (Real.log_neg hq0 hq1)) Real.pi_pos
  have hlog : -Real.log (q ^ 2) / Real.pi = 2 * (-Real.log q / Real.pi) := by
    rw [Real.log_pow]; push_cast; ring
  rw [jacobiTheta3Real_eq_jacobiTheta₃ hq0 hq1, jacobiTheta4Real_eq_jacobiTheta₄ hq0 hq1,
    jacobiTheta3Real_eq_jacobiTheta₃ (sq_pos_of_pos hq0) (pow_lt_one₀ hq0.le hq1 two_ne_zero),
    hlog]
  exact jacobiTheta₃_sq_add_jacobiTheta₄_sq_div_two hx

/-- Gauss--Jacobi geometric-mean duplication identity: for $0 < q < 1$,
$\theta_3(q)\,\theta_4(q) = \theta_4(q^2)^2$. -/
theorem jacobiTheta3Real_mul_jacobiTheta4Real {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    jacobiTheta3Real q * jacobiTheta4Real q = jacobiTheta4Real (q ^ 2) ^ 2 := by
  have hx : 0 < -Real.log q / Real.pi := div_pos (neg_pos.mpr (Real.log_neg hq0 hq1)) Real.pi_pos
  have hlog : -Real.log (q ^ 2) / Real.pi = 2 * (-Real.log q / Real.pi) := by
    rw [Real.log_pow]; push_cast; ring
  rw [jacobiTheta3Real_eq_jacobiTheta₃ hq0 hq1, jacobiTheta4Real_eq_jacobiTheta₄ hq0 hq1,
    jacobiTheta4Real_eq_jacobiTheta₄ (sq_pos_of_pos hq0) (pow_lt_one₀ hq0.le hq1 two_ne_zero),
    hlog]
  exact jacobiTheta₃_mul_jacobiTheta₄ hx

/-- Gauss--Jacobi AGM invariant: for $0 < q < 1$,
$\mathrm{AGM}(\theta_4(q)^2, \theta_3(q)^2) = 1$. -/
theorem agm_jacobiTheta4Real_sq_jacobiTheta3Real_sq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    NNReal.agm (⟨jacobiTheta4Real q ^ 2, sq_nonneg _⟩ : ℝ≥0)
      (⟨jacobiTheta3Real q ^ 2, sq_nonneg _⟩ : ℝ≥0) = 1 := by
  have hx : 0 < -Real.log q / Real.pi := div_pos (neg_pos.mpr (Real.log_neg hq0 hq1)) Real.pi_pos
  have h3 : (⟨jacobiTheta3Real q ^ 2, sq_nonneg _⟩ : ℝ≥0) =
      (jacobiTheta₃ (-Real.log q / Real.pi) ^ 2).toNNReal := by
    ext; simp [jacobiTheta3Real_eq_jacobiTheta₃ hq0 hq1, sq_nonneg]
  have h4 : (⟨jacobiTheta4Real q ^ 2, sq_nonneg _⟩ : ℝ≥0) =
      (jacobiTheta₄ (-Real.log q / Real.pi) ^ 2).toNNReal := by
    ext; simp [jacobiTheta4Real_eq_jacobiTheta₄ hq0 hq1, sq_nonneg]
  rw [h4, h3, NNReal.agm_comm]
  exact agm_jacobiTheta₃_sq_jacobiTheta₄_sq hx

/-- Symmetric Gauss--Jacobi AGM invariant $\mathrm{AGM}(\theta_3(q)^2, \theta_4(q)^2) = 1$ for
$0 < q < 1$. -/
theorem agm_jacobiTheta3Real_sq_jacobiTheta4Real_sq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    NNReal.agm (⟨jacobiTheta3Real q ^ 2, sq_nonneg _⟩ : ℝ≥0)
      (⟨jacobiTheta4Real q ^ 2, sq_nonneg _⟩ : ℝ≥0) = 1 := by
  exact NNReal.agm_comm.trans (agm_jacobiTheta4Real_sq_jacobiTheta3Real_sq hq0 hq1)

/-! ### 5. Jacobi Imaginary Transformations and the Sasaki--Kanada Identity -/

/-- Jacobi imaginary transformation $\theta_3(e^{-\pi / t}) = \sqrt{t}\,\theta_3(e^{-\pi t})$ for
$t > 0$. -/
theorem jacobiTheta3Real_exp_neg_pi_div {t : ℝ} (ht : 0 < t) :
    jacobiTheta3Real (Real.exp (-Real.pi / t)) =
      Real.sqrt t * jacobiTheta3Real (Real.exp (-Real.pi * t)) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hq1_lt : Real.exp (-Real.pi / t) < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos Real.pi_pos) ht)
  have hq2_lt : Real.exp (-Real.pi * t) < 1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos Real.pi_pos) ht)
  rw [jacobiTheta3Real_eq_jacobiTheta₃ (Real.exp_pos _) hq1_lt,
    jacobiTheta3Real_eq_jacobiTheta₃ (Real.exp_pos _) hq2_lt, Real.log_exp, Real.log_exp,
    show -(-Real.pi / t) / Real.pi = 1 / t by field_simp,
    show -(-Real.pi * t) / Real.pi = t by field_simp]
  exact jacobiTheta₃_inv ht

/-- Jacobi imaginary transformation
$\theta_4(e^{-\pi / (4 t)}) = \sqrt{4 t}\,\theta_2(e^{-4 \pi t})$ for $t > 0$. -/
theorem jacobiTheta4Real_exp_neg_pi_div_four_mul {t : ℝ} (ht : 0 < t) :
    jacobiTheta4Real (Real.exp (-Real.pi / (4 * t))) =
      Real.sqrt (4 * t) * jacobiTheta2Real (Real.exp (-4 * Real.pi * t)) := by
  set q : ℝ := Real.exp (-Real.pi / (4 * t))
  set p : ℝ := Real.exp (-Real.pi * t)
  have h4t : 0 < 4 * t := by positivity
  have hq1 : q < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos Real.pi_pos) h4t)
  have hp1 : p < 1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos Real.pi_pos) ht)
  have hq4 : q ^ 4 = Real.exp (-Real.pi / t) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; field_simp [ht.ne']
  have hp4 : p ^ 4 = Real.exp (-4 * Real.pi * t) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hp4_alt : Real.exp (-Real.pi * (4 * t)) = p ^ 4 := by rw [hp4]; congr 1; ring
  have hsqrt4 : Real.sqrt (4 * t) = 2 * Real.sqrt t := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), sqrt_four_eq_two]
  rw [jacobiTheta4Real_eq_two_mul_pow_four_sub (Real.exp_pos _).le hq1, hq4,
    jacobiTheta3Real_exp_neg_pi_div ht, jacobiTheta3Real_exp_neg_pi_div h4t, hp4_alt, ← hp4,
    jacobiTheta3Real_eq_add_pow_four (Real.exp_pos _).le hp1, hsqrt4]
  ring

/-- Strict positivity $0 < \theta_4(q)$ for every $0 < q < 1$. -/
theorem jacobiTheta4Real_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    0 < jacobiTheta4Real q := by
  set t : ℝ := -Real.pi / (4 * Real.log q)
  have hlog : Real.log q < 0 := Real.log_neg hq0 hq1
  have ht : 0 < t := div_pos_of_neg_of_neg (neg_neg_of_pos Real.pi_pos) (by linarith)
  have hq_eq : q = Real.exp (-Real.pi / (4 * t)) := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hlog0 : Real.log q ≠ 0 := hlog.ne
    rw [show -Real.pi / (4 * t) = Real.log q by simp only [t]; field_simp, Real.exp_log hq0]
  rw [hq_eq, jacobiTheta4Real_exp_neg_pi_div_four_mul ht]
  exact mul_pos (Real.sqrt_pos.mpr (by positivity))
    (jacobiTheta2Real_pos (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])))

/-- **Sasaki--Kanada AGM--theta logarithm identity**: for every $q \in (0, 1)$,
$\log(1 / q) = (\pi / 4) / \mathrm{AGM}(\theta_2(q^4)^2, \theta_3(q^4)^2)$. -/
theorem log_inv_eq_pi_div_four_agm_theta {q : ℝ} (hq : q ∈ Ioo 0 1) :
    Real.log (1 / q) =
      (Real.pi / 4) /
        (NNReal.agm (⟨jacobiTheta2Real (q ^ 4) ^ 2, sq_nonneg _⟩ : ℝ≥0)
          (⟨jacobiTheta3Real (q ^ 4) ^ 2, sq_nonneg _⟩ : ℝ≥0) : ℝ) := by
  rcases hq with ⟨hq0, hq1⟩
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  set t : ℝ := -Real.log q / Real.pi
  have ht : 0 < t := div_pos (neg_pos.mpr (Real.log_neg hq0 hq1)) Real.pi_pos
  have h4t : 0 < 4 * t := by positivity
  set p : ℝ := Real.exp (-Real.pi / (4 * t))
  have hp1 : p < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos Real.pi_pos) h4t)
  have hexp_q4 : Real.exp (-4 * Real.pi * t) = q ^ 4 := by
    rw [show -4 * Real.pi * t = (4 : ℕ) * Real.log q by simp only [t]; push_cast; field_simp,
      Real.exp_nat_mul, Real.exp_log hq0]
  have hθ4 : jacobiTheta4Real p ^ 2 = 4 * t * jacobiTheta2Real (q ^ 4) ^ 2 := by
    have h := jacobiTheta4Real_exp_neg_pi_div_four_mul ht
    rw [hexp_q4] at h; rw [show p = Real.exp (-Real.pi / (4 * t)) from rfl, h, mul_pow,
      Real.sq_sqrt h4t.le]
  have hθ3 : jacobiTheta3Real p ^ 2 = 4 * t * jacobiTheta3Real (q ^ 4) ^ 2 := by
    have h := jacobiTheta3Real_exp_neg_pi_div h4t
    rw [show -Real.pi * (4 * t) = -4 * Real.pi * t by ring, hexp_q4] at h
    rw [show p = Real.exp (-Real.pi / (4 * t)) from rfl, h, mul_pow, Real.sq_sqrt h4t.le]
  let u₂ : ℝ≥0 := ⟨jacobiTheta2Real (q ^ 4) ^ 2, sq_nonneg _⟩
  let u₃ : ℝ≥0 := ⟨jacobiTheta3Real (q ^ 4) ^ 2, sq_nonneg _⟩
  let k : ℝ≥0 := ⟨4 * t, h4t.le⟩
  have hagm1 : NNReal.agm (k * u₂) (k * u₃) = 1 := by
    rw [show k * u₂ = (⟨jacobiTheta4Real p ^ 2, sq_nonneg _⟩ : ℝ≥0) from Subtype.ext hθ4.symm,
      show k * u₃ = (⟨jacobiTheta3Real p ^ 2, sq_nonneg _⟩ : ℝ≥0) from Subtype.ext hθ3.symm]
    exact agm_jacobiTheta4Real_sq_jacobiTheta3Real_sq (Real.exp_pos _) hp1
  have hprod : 4 * t * (NNReal.agm u₂ u₃ : ℝ) = 1 := by
    rw [NNReal.agm_mul_distrib] at hagm1
    have h := congrArg ((↑) : ℝ≥0 → ℝ) hagm1
    rw [NNReal.coe_mul, NNReal.coe_one] at h
    exact h
  have hagm_ne : (NNReal.agm u₂ u₃ : ℝ) ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hprod; norm_num at hprod
  have hlog_inv : Real.log (1 / q) = Real.pi * t := by
    rw [one_div, Real.log_inv]; simp only [t]; field_simp
  rw [hlog_inv, eq_div_iff hagm_ne]
  calc Real.pi * t * (NNReal.agm u₂ u₃ : ℝ)
      = (Real.pi / 4) * (4 * t * (NNReal.agm u₂ u₃ : ℝ)) := by ring
    _ = Real.pi / 4 := by rw [hprod, mul_one]

/-! ### 6. Quartic Truncation Sandwich for `\log (1 / r)` -/

/-- Sandwich of $\mathrm{AGM}(\theta_2(r^4)^2, \theta_3(r^4)^2)$ between $\mathrm{AGM}(4 r^2, 1)$
and $(1 + 10 r^4)\,\mathrm{AGM}(4 r^2, 1)$ for $0 < r \le 1 / 4$. -/
theorem agm_four_mul_sq_le_agm_theta_sq {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 4) :
    (NNReal.agm (⟨4 * r ^ 2, by positivity⟩ : ℝ≥0) 1 : ℝ) ≤
      (NNReal.agm (⟨jacobiTheta2Real (r ^ 4) ^ 2, sq_nonneg _⟩ : ℝ≥0)
        (⟨jacobiTheta3Real (r ^ 4) ^ 2, sq_nonneg _⟩ : ℝ≥0) : ℝ) ∧
    (NNReal.agm (⟨jacobiTheta2Real (r ^ 4) ^ 2, sq_nonneg _⟩ : ℝ≥0)
        (⟨jacobiTheta3Real (r ^ 4) ^ 2, sq_nonneg _⟩ : ℝ≥0) : ℝ) ≤
      (1 + 10 * r ^ 4) * (NNReal.agm (⟨4 * r ^ 2, by positivity⟩ : ℝ≥0) 1 : ℝ) := by
  have hr_lt1 : r < 1 := by linarith
  let a₀ : ℝ≥0 := ⟨4 * r ^ 2, by positivity⟩
  let u₂ : ℝ≥0 := ⟨jacobiTheta2Real (r ^ 4) ^ 2, sq_nonneg _⟩
  let u₃ : ℝ≥0 := ⟨jacobiTheta3Real (r ^ 4) ^ 2, sq_nonneg _⟩
  let c : ℝ≥0 := ⟨1 + 10 * r ^ 4, by positivity⟩
  have h2_lo : a₀ ≤ u₂ :=
    Subtype.mk_le_mk.mpr (four_mul_sq_le_jacobiTheta2Real_pow_four_sq hr0.le hr_lt1)
  have h3_lo : (1 : ℝ≥0) ≤ u₃ := by
    change (1 : ℝ) ≤ jacobiTheta3Real (r ^ 4) ^ 2
    have h1 :=
      (one_lt_jacobiTheta3Real (pow_pos hr0 4) (pow_lt_one₀ hr0.le hr_lt1 (by norm_num))).le
    nlinarith
  have h2_hi : u₂ ≤ c * a₀ := by
    change jacobiTheta2Real (r ^ 4) ^ 2 ≤ (1 + 10 * r ^ 4) * (4 * r ^ 2)
    linarith [jacobiTheta2Real_pow_four_sq_le hr0.le hr1]
  have h3_hi : u₃ ≤ c * 1 := by
    change jacobiTheta3Real (r ^ 4) ^ 2 ≤ (1 + 10 * r ^ 4) * 1
    linarith [jacobiTheta3Real_pow_four_sq_le hr0.le hr1]
  refine ⟨?_, ?_⟩
  · exact_mod_cast NNReal.agm_mono h2_lo h3_lo
  · have h :=
      NNReal.coe_le_coe.mpr ((NNReal.agm_mono h2_hi h3_hi).trans_eq NNReal.agm_mul_distrib)
    rw [NNReal.coe_mul] at h
    exact h

/-- One-sided quartic sandwich
$\log(1 / r) \le (\pi / 4) / \mathrm{AGM}(4 r^2, 1) \le (1 + 10 r^4) \log(1 / r)$ for
$0 < r \le 1 / 4$. -/
theorem log_inv_le_pi_div_four_agm_and_le {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 4) :
    Real.log (1 / r) ≤
      (Real.pi / 4) / (NNReal.agm (⟨4 * r ^ 2, by positivity⟩ : ℝ≥0) 1 : ℝ) ∧
    (Real.pi / 4) / (NNReal.agm (⟨4 * r ^ 2, by positivity⟩ : ℝ≥0) 1 : ℝ) ≤
      (1 + 10 * r ^ 4) * Real.log (1 / r) := by
  obtain ⟨hlo, hhi⟩ := agm_four_mul_sq_le_agm_theta_sq hr0 hr1
  let a₀ : ℝ≥0 := ⟨4 * r ^ 2, by positivity⟩
  set A : ℝ := (NNReal.agm a₀ 1 : ℝ)
  set M : ℝ := (NNReal.agm (⟨jacobiTheta2Real (r ^ 4) ^ 2, sq_nonneg _⟩ : ℝ≥0)
    (⟨jacobiTheta3Real (r ^ 4) ^ 2, sq_nonneg _⟩ : ℝ≥0) : ℝ)
  have ha₀ : 0 < a₀ := NNReal.coe_pos.mp (by change 0 < 4 * r ^ 2; positivity)
  have hA_pos : 0 < A := NNReal.coe_pos.mpr (NNReal.agm_pos ha₀ zero_lt_one)
  have hM_pos : 0 < M := lt_of_lt_of_le hA_pos hlo
  rw [log_inv_eq_pi_div_four_agm_theta ⟨hr0, by linarith⟩]
  refine ⟨div_le_div_of_nonneg_left (by positivity) hA_pos hlo, ?_⟩
  rw [div_le_iff₀ hA_pos]
  calc Real.pi / 4 = (Real.pi / 4 / M) * M := (div_mul_cancel₀ _ hM_pos.ne').symm
    _ ≤ (Real.pi / 4 / M) * ((1 + 10 * r ^ 4) * A) :=
      mul_le_mul_of_nonneg_left hhi (div_nonneg (by positivity) hM_pos.le)
    _ = (1 + 10 * r ^ 4) * (Real.pi / 4 / M) * A := by ring

/-- **Quartic Sasaki--Kanada truncation bound**: for $0 < r \le 1 / 4$,
$\bigl|\log(1 / r) - (\pi / 4) / \mathrm{AGM}(4 r^2, 1)\bigr| \le 10 r^4 \log(1 / r)$. -/
theorem abs_log_inv_sub_pi_div_four_agm_le {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 4) :
    |Real.log (1 / r) -
        (Real.pi / 4) / (NNReal.agm (⟨4 * r ^ 2, by positivity⟩ : ℝ≥0) 1 : ℝ)| ≤
      10 * r ^ 4 * Real.log (1 / r) := by
  obtain ⟨hlo, hhi⟩ := log_inv_le_pi_div_four_agm_and_le hr0 hr1
  rw [abs_le]; constructor <;> linarith

/-! ### 7. Real AGM Iteration, Two-Stage Convergence, and Inexact Perturbation Stability -/

/-- Real arithmetic--geometric mean $\mathrm{AGM}(a, b)$ on $\mathbb{R}$, extending `NNReal.agm`
via `Real.toNNReal`. -/
def agmReal (a b : ℝ) : ℝ := (NNReal.agm a.toNNReal b.toNNReal : ℝ)

/-- Definitional unfolding of `Real.agmReal`. -/
theorem agmReal_def (a b : ℝ) : agmReal a b = (NNReal.agm a.toNNReal b.toNNReal : ℝ) := by rfl

/-- Coercion bridge from `NNReal.agm` to `Real.agmReal`. -/
theorem coe_agm_eq_agmReal (a b : ℝ≥0) : (NNReal.agm a b : ℝ) = agmReal a b := by
  simp [agmReal_def]

/-- Agreement of `Real.agmReal` with `NNReal.agm` on nonnegative real inputs. -/
theorem agmReal_eq_coe_agm {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    agmReal a b = (NNReal.agm (⟨a, ha⟩ : ℝ≥0) (⟨b, hb⟩ : ℝ≥0) : ℝ) := by
  rw [agmReal_def]
  exact congrArg ((↑) : ℝ≥0 → ℝ)
    (congrArg₂ NNReal.agm (Real.toNNReal_of_nonneg ha) (Real.toNNReal_of_nonneg hb))

/-- Symmetry of `Real.agmReal`. -/
theorem agmReal_comm (a b : ℝ) : agmReal a b = agmReal b a := by
  rw [agmReal_def, agmReal_def, NNReal.agm_comm]

/-- Diagonal evaluation $\mathrm{AGM}(a, a) = a$ for $a \ge 0$. -/
@[simp] theorem agmReal_self {a : ℝ} (ha : 0 ≤ a) : agmReal a a = a := by
  rw [agmReal_def, NNReal.agm_self, Real.coe_toNNReal a ha]

/-- Strict positivity of `Real.agmReal` on positive real arguments. -/
theorem agmReal_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < agmReal a b := by
  rw [agmReal_eq_coe_agm ha.le hb.le]
  exact NNReal.coe_pos.mpr
    (NNReal.agm_pos (NNReal.coe_pos.mp ha) (NNReal.coe_pos.mp hb))

/-- Monotonicity of `Real.agmReal`. -/
theorem agmReal_mono {a₁ a₂ b₁ b₂ : ℝ} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    agmReal a₁ b₁ ≤ agmReal a₂ b₂ := by
  rw [agmReal_def, agmReal_def]
  exact_mod_cast NNReal.agm_mono (Real.toNNReal_mono ha) (Real.toNNReal_mono hb)

/-- Positive homogeneity of `Real.agmReal` for $k \ge 0$. -/
theorem agmReal_mul_distrib {k a b : ℝ} (hk : 0 ≤ k) :
    agmReal (k * a) (k * b) = k * agmReal a b := by
  rw [agmReal_def, agmReal_def, Real.toNNReal_mul hk, Real.toNNReal_mul hk,
    NNReal.agm_mul_distrib, NNReal.coe_mul, Real.coe_toNNReal k hk]

/-- Single step $(a, b) \mapsto ((a + b) / 2, \sqrt{a b})$ of the real AGM iteration. -/
def agmStep (p : ℝ × ℝ) : ℝ × ℝ := ((p.1 + p.2) / 2, Real.sqrt (p.1 * p.2))

/-- Definitional unfolding of `Real.agmStep`. -/
theorem agmStep_def (p : ℝ × ℝ) : agmStep p = ((p.1 + p.2) / 2, Real.sqrt (p.1 * p.2)) := by rfl

/-- First coordinate of `Real.agmStep`. -/
@[simp] theorem agmStep_fst (p : ℝ × ℝ) : (agmStep p).1 = (p.1 + p.2) / 2 := by rfl

/-- Second coordinate of `Real.agmStep`. -/
@[simp] theorem agmStep_snd (p : ℝ × ℝ) : (agmStep p).2 = Real.sqrt (p.1 * p.2) := by rfl

/-- $n$-fold iterate $(a_n, b_n)$ of `Real.agmStep` starting from $(a, b)$. -/
def agmIter (a b : ℝ) (n : ℕ) : ℝ × ℝ := agmStep^[n] (a, b)

/-- Definitional unfolding of `Real.agmIter`. -/
theorem agmIter_def (a b : ℝ) (n : ℕ) : agmIter a b n = agmStep^[n] (a, b) := by rfl

/-- Initial iterate `agmIter a b 0 = (a, b)`. -/
@[simp] theorem agmIter_zero (a b : ℝ) : agmIter a b 0 = (a, b) := by rfl

/-- Step recurrence `agmIter a b (n + 1) = agmStep (agmIter a b n)`. -/
@[simp] theorem agmIter_succ (a b : ℝ) (n : ℕ) :
    agmIter a b (n + 1) = agmStep (agmIter a b n) := Function.iterate_succ_apply' agmStep n (a, b)

/-- Ratio $\rho_n = b_n / a_n$ of the geometric to arithmetic AGM iterates. -/
def agmRatio (a b : ℝ) (n : ℕ) : ℝ := (agmIter a b n).2 / (agmIter a b n).1

/-- Definitional unfolding of `Real.agmRatio`. -/
theorem agmRatio_def (a b : ℝ) (n : ℕ) :
    agmRatio a b n = (agmIter a b n).2 / (agmIter a b n).1 := by rfl

/-- Initial ratio `agmRatio a b 0 = b / a`. -/
@[simp] theorem agmRatio_zero (a b : ℝ) : agmRatio a b 0 = b / a := by
  rw [agmRatio_def, agmIter_zero]

/-- Single step $(a, b) \mapsto ((a + b) / 2, S(a b))$ of an inexact AGM iteration. -/
def inexactAgmStep (S : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ := ((p.1 + p.2) / 2, S (p.1 * p.2))

/-- Definitional unfolding of `Real.inexactAgmStep`. -/
theorem inexactAgmStep_def (S : ℝ → ℝ) (p : ℝ × ℝ) :
    inexactAgmStep S p = ((p.1 + p.2) / 2, S (p.1 * p.2)) := by rfl

/-- First coordinate of `Real.inexactAgmStep`. -/
@[simp] theorem inexactAgmStep_fst (S : ℝ → ℝ) (p : ℝ × ℝ) :
    (inexactAgmStep S p).1 = (p.1 + p.2) / 2 := by rfl

/-- Second coordinate of `Real.inexactAgmStep`. -/
@[simp] theorem inexactAgmStep_snd (S : ℝ → ℝ) (p : ℝ × ℝ) :
    (inexactAgmStep S p).2 = S (p.1 * p.2) := by rfl

/-- Exact square-root specialization of `Real.inexactAgmStep`. -/
@[simp] theorem inexactAgmStep_sqrt : inexactAgmStep Real.sqrt = agmStep := by
  funext p; rw [inexactAgmStep_def, agmStep_def]

/-- $n$-fold iterate $(\tilde{a}_n, \tilde{b}_n)$ of `Real.inexactAgmStep S` starting from
$(a, b)$. -/
def inexactAgmIter (S : ℝ → ℝ) (a b : ℝ) (n : ℕ) : ℝ × ℝ := (inexactAgmStep S)^[n] (a, b)

/-- Definitional unfolding of `Real.inexactAgmIter`. -/
theorem inexactAgmIter_def (S : ℝ → ℝ) (a b : ℝ) (n : ℕ) :
    inexactAgmIter S a b n = (inexactAgmStep S)^[n] (a, b) := by rfl

/-- Initial iterate `inexactAgmIter S a b 0 = (a, b)`. -/
@[simp] theorem inexactAgmIter_zero (S : ℝ → ℝ) (a b : ℝ) : inexactAgmIter S a b 0 = (a, b) := by
  rfl

/-- Step recurrence for `Real.inexactAgmIter`. -/
@[simp] theorem inexactAgmIter_succ (S : ℝ → ℝ) (a b : ℝ) (n : ℕ) :
    inexactAgmIter S a b (n + 1) = inexactAgmStep S (inexactAgmIter S a b n) :=
  Function.iterate_succ_apply' (inexactAgmStep S) n (a, b)

/-- Exact square-root specialization of `Real.inexactAgmIter`. -/
@[simp] theorem inexactAgmIter_sqrt (a b : ℝ) (n : ℕ) :
    inexactAgmIter Real.sqrt a b n = agmIter a b n := by
  rw [inexactAgmIter_def, agmIter_def, inexactAgmStep_sqrt]

private lemma agmIter_succ_eq_agmSequences {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    agmIter a b (n + 1) =
      (((NNReal.agmSequences (⟨a, ha⟩ : ℝ≥0) (⟨b, hb⟩ : ℝ≥0) n).2 : ℝ),
        ((NNReal.agmSequences (⟨a, ha⟩ : ℝ≥0) (⟨b, hb⟩ : ℝ≥0) n).1 : ℝ)) := by
  let x : ℝ≥0 := ⟨a, ha⟩
  let y : ℝ≥0 := ⟨b, hb⟩
  change agmIter a b (n + 1) = (((NNReal.agmSequences x y n).2 : ℝ),
    ((NNReal.agmSequences x y n).1 : ℝ))
  induction n with
  | zero =>
    rw [agmIter_succ, agmIter_zero, agmStep_def, NNReal.agmSequences_zero]
    ext
    · rw [NNReal.coe_div, NNReal.coe_add, NNReal.coe_two]; rfl
    · rw [Real.coe_sqrt, NNReal.coe_mul]; rfl
  | succ n ih =>
    rw [agmIter_succ, ih, agmStep_def, NNReal.agmSequences_succ']
    ext
    · rw [NNReal.coe_div, NNReal.coe_add]; simp [add_comm]
    · rw [Real.coe_sqrt, NNReal.coe_mul, mul_comm]

/-- Nested enclosure $b \le b_n \le \mathrm{AGM}(a, b) \le a_n \le a$ for $0 \le b \le a$. -/
theorem agmIter_enclosure {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (n : ℕ) :
    b ≤ (agmIter a b n).2 ∧ (agmIter a b n).2 ≤ agmReal a b ∧
      agmReal a b ≤ (agmIter a b n).1 ∧ (agmIter a b n).1 ≤ a := by
  have ha : 0 ≤ a := hb.trans hba
  let x : ℝ≥0 := ⟨b, hb⟩
  let y : ℝ≥0 := ⟨a, ha⟩
  have hxy : x ≤ y := Subtype.mk_le_mk.mpr hba
  have hagm : agmReal a b = (NNReal.agm x y : ℝ) := by
    rw [agmReal_comm, agmReal_eq_coe_agm hb ha]
  cases n with
  | zero =>
    simp only [agmIter_zero, hagm]; refine ⟨le_rfl, ?_, ?_, le_rfl⟩
    · have h := NNReal.min_le_agm (x := x) (y := y); rw [min_eq_left hxy] at h; exact_mod_cast h
    · have h := NNReal.agm_le_max (x := x) (y := y); rw [max_eq_right hxy] at h; exact_mod_cast h
  | succ m =>
    rw [agmIter_succ_eq_agmSequences ha hb m]
    change b ≤ ((NNReal.agmSequences y x m).1 : ℝ) ∧
      ((NNReal.agmSequences y x m).1 : ℝ) ≤ agmReal a b ∧
      agmReal a b ≤ ((NNReal.agmSequences y x m).2 : ℝ) ∧
      ((NNReal.agmSequences y x m).2 : ℝ) ≤ a
    rw [NNReal.agmSequences_comm (x := y) (y := x), hagm]
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact_mod_cast (NNReal.le_gm_and_am_le hxy).1.trans
        (NNReal.agmSequences_fst_monotone (Nat.zero_le m))
    · exact_mod_cast NNReal.agmSequences_fst_le_agm m
    · exact_mod_cast NNReal.agm_le_agmSequences_snd m
    · exact_mod_cast (NNReal.agmSequences_snd_antitone (Nat.zero_le m)).trans
        (NNReal.le_gm_and_am_le hxy).2

/-- Convergence $a_n \to \mathrm{AGM}(a, b)$ of the arithmetic AGM iterates for $a, b \ge 0$. -/
theorem tendsto_agmIter_fst {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Tendsto (fun n ↦ (agmIter a b n).1) atTop (𝓝 (agmReal a b)) := by
  rw [← tendsto_add_atTop_iff_nat 1, agmReal_eq_coe_agm ha hb]
  simp_rw [agmIter_succ_eq_agmSequences ha hb]
  exact NNReal.tendsto_coe.mpr NNReal.tendsto_agmSequences_snd_agm

/-- Convergence $b_n \to \mathrm{AGM}(a, b)$ of the geometric AGM iterates for $a, b \ge 0$. -/
theorem tendsto_agmIter_snd {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Tendsto (fun n ↦ (agmIter a b n).2) atTop (𝓝 (agmReal a b)) := by
  rw [← tendsto_add_atTop_iff_nat 1, agmReal_eq_coe_agm ha hb]
  simp_rw [agmIter_succ_eq_agmSequences ha hb]
  exact NNReal.tendsto_coe.mpr NNReal.tendsto_agmSequences_fst_agm

/-- For $0 < b \le a$ and every $n \in \mathbb{N}$, $\rho_n = b_n / a_n \in (0, 1]$. -/
theorem agmRatio_mem_Ioc {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) (n : ℕ) :
    agmRatio a b n ∈ Ioc 0 1 := by
  obtain ⟨hb_le, h2_le, h_le1, _⟩ := agmIter_enclosure hb.le hba n
  have hbn_pos : 0 < (agmIter a b n).2 := lt_of_lt_of_le hb hb_le
  have hle : (agmIter a b n).2 ≤ (agmIter a b n).1 := h2_le.trans h_le1
  have han_pos : 0 < (agmIter a b n).1 := lt_of_lt_of_le hbn_pos hle
  rw [agmRatio_def]; exact ⟨div_pos hbn_pos han_pos, (div_le_one han_pos).mpr hle⟩

/-- Exact ratio recurrence $\rho_{n+1} = 2 \sqrt{\rho_n} / (1 + \rho_n)$ for $0 < b \le a$. -/
theorem agmRatio_succ_eq {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) (n : ℕ) :
    agmRatio a b (n + 1) = 2 * Real.sqrt (agmRatio a b n) / (1 + agmRatio a b n) := by
  obtain ⟨hb_le, h2_le, h_le1, _⟩ := agmIter_enclosure hb.le hba n
  have hbn_pos : 0 < (agmIter a b n).2 := lt_of_lt_of_le hb hb_le
  have han_pos : 0 < (agmIter a b n).1 := lt_of_lt_of_le hbn_pos (h2_le.trans h_le1)
  have hρ_pos : 0 < agmRatio a b n := (agmRatio_mem_Ioc hb hba n).1
  have hbn_eq : (agmIter a b n).2 = (agmIter a b n).1 * agmRatio a b n := by
    rw [agmRatio_def, mul_div_cancel₀ _ han_pos.ne']
  rw [agmRatio_def a b (n + 1), agmIter_succ, agmStep_fst, agmStep_snd, hbn_eq,
    show (agmIter a b n).1 * ((agmIter a b n).1 * agmRatio a b n) =
      (agmIter a b n).1 ^ 2 * agmRatio a b n by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq han_pos.le]
  have hden : 1 + agmRatio a b n ≠ 0 := by linarith
  field_simp [han_pos.ne']

/-- Stage-1 square-root catch-up inequality $\sqrt{\rho_n} \le \rho_{n+1}$ for $0 < b \le a$. -/
theorem sqrt_agmRatio_le_succ {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) (n : ℕ) :
    Real.sqrt (agmRatio a b n) ≤ agmRatio a b (n + 1) := by
  obtain ⟨_, hρ1⟩ := agmRatio_mem_Ioc hb hba n
  rw [agmRatio_succ_eq hb hba n, le_div_iff₀ (by linarith)]
  have hsqrt : 0 ≤ Real.sqrt (agmRatio a b n) := Real.sqrt_nonneg _
  nlinarith

/-- Monotonicity of the ratio sequence $n \mapsto \rho_n$ for $0 < b \le a$. -/
theorem agmRatio_mono {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) : Monotone (agmRatio a b) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  obtain ⟨hρ0, hρ1⟩ := agmRatio_mem_Ioc hb hba n
  have hle : agmRatio a b n ≤ Real.sqrt (agmRatio a b n) := by
    rw [Real.le_sqrt hρ0.le hρ0.le]; nlinarith
  exact hle.trans (sqrt_agmRatio_le_succ hb hba n)

/-- Stage-1 doubly exponential catch-up bound $(b / a)^{(1 / 2)^{k_0}} \le \rho_{k_0}$ for
$0 < b \le a$. -/
theorem rpow_le_agmRatio {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) (k₀ : ℕ) :
    (b / a) ^ ((1 / 2 : ℝ) ^ k₀) ≤ agmRatio a b k₀ := by
  have hba0 : 0 ≤ b / a := div_nonneg hb.le (hb.le.trans hba)
  induction k₀ with
  | zero => simp
  | succ k ih =>
    have hstep := sqrt_agmRatio_le_succ hb hba k
    rw [Real.sqrt_eq_rpow] at hstep
    have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hba0 _) ih (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← Real.rpow_mul hba0, ← pow_succ] at hrpow
    exact hrpow.trans hstep

/-- Exact Stage-2 quadratic identity
$1 - \rho_{n+1} = (1 - \sqrt{\rho_n})^2 / (1 + \rho_n)$ for $0 < b \le a$. -/
theorem one_sub_agmRatio_succ_eq {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) (n : ℕ) :
    1 - agmRatio a b (n + 1) =
      (1 - Real.sqrt (agmRatio a b n)) ^ 2 / (1 + agmRatio a b n) := by
  obtain ⟨hρ0, _⟩ := agmRatio_mem_Ioc hb hba n
  rw [agmRatio_succ_eq hb hba n]
  have hden : 1 + agmRatio a b n ≠ 0 := by linarith
  field_simp
  rw [sub_sq, one_pow, mul_one, Real.sq_sqrt hρ0.le]; ring

/-- Stage-2 single-step quadratic contraction $1 - \rho_{n+1} \le (1 - \rho_n)^2$ for
$0 < b \le a$. -/
theorem one_sub_agmRatio_succ_le {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) (n : ℕ) :
    1 - agmRatio a b (n + 1) ≤ (1 - agmRatio a b n) ^ 2 := by
  obtain ⟨hρ0, hρ1⟩ := agmRatio_mem_Ioc hb hba n
  rw [one_sub_agmRatio_succ_eq hb hba n, div_le_iff₀ (by linarith)]
  have hsqrt0 : 0 ≤ Real.sqrt (agmRatio a b n) := Real.sqrt_nonneg _
  have hsqrt1 : Real.sqrt (agmRatio a b n) ≤ 1 := Real.sqrt_le_one.mpr hρ1
  have hdiff : 1 - Real.sqrt (agmRatio a b n) ≤ 1 - agmRatio a b n := by
    nlinarith [Real.sq_sqrt hρ0.le]
  have hsq_le := pow_le_pow_left₀ (by linarith) hdiff 2
  nlinarith

/-- Stage-2 iterated quadratic contraction $1 - \rho_{k_0 + m} \le (1 - \rho_{k_0})^{2^m}$ for
$0 < b \le a$. -/
theorem one_sub_agmRatio_add_le {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) (k₀ m : ℕ) :
    1 - agmRatio a b (k₀ + m) ≤ (1 - agmRatio a b k₀) ^ (2 ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hρ1 : agmRatio a b (k₀ + m) ≤ 1 := (agmRatio_mem_Ioc hb hba (k₀ + m)).2
    calc 1 - agmRatio a b (k₀ + (m + 1)) = 1 - agmRatio a b (k₀ + m + 1) := by rw [Nat.add_assoc]
      _ ≤ (1 - agmRatio a b (k₀ + m)) ^ 2 := one_sub_agmRatio_succ_le hb hba (k₀ + m)
      _ ≤ ((1 - agmRatio a b k₀) ^ (2 ^ m)) ^ 2 := pow_le_pow_left₀ (by linarith) ih 2
      _ = (1 - agmRatio a b k₀) ^ (2 ^ (m + 1)) := by rw [← pow_mul, ← pow_succ]

/-- Relative error bound $0 \le (a_n - \mathrm{AGM}(a, b)) / \mathrm{AGM}(a, b) \le
(1 - \rho_n) / \rho_n$ for $0 < b \le a$. -/
theorem agmIter_fst_sub_agmReal_div_le {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) (n : ℕ) :
    0 ≤ ((agmIter a b n).1 - agmReal a b) / agmReal a b ∧
      ((agmIter a b n).1 - agmReal a b) / agmReal a b ≤
        (1 - agmRatio a b n) / agmRatio a b n := by
  obtain ⟨hb_le, h2_le, h_le1, _⟩ := agmIter_enclosure hb.le hba n
  have hagm_pos : 0 < agmReal a b := agmReal_pos (lt_of_lt_of_le hb hba) hb
  have hbn_pos : 0 < (agmIter a b n).2 := lt_of_lt_of_le hb hb_le
  have han_pos : 0 < (agmIter a b n).1 := lt_of_lt_of_le hagm_pos h_le1
  refine ⟨div_nonneg (sub_nonneg.mpr h_le1) hagm_pos.le, ?_⟩
  have h1 : ((agmIter a b n).1 - agmReal a b) / agmReal a b ≤
      ((agmIter a b n).1 - (agmIter a b n).2) / (agmIter a b n).2 := by
    rw [sub_div, div_self hagm_pos.ne', sub_div, div_self hbn_pos.ne']; gcongr
  refine h1.trans_eq ?_; rw [agmRatio_def]; field_simp [han_pos.ne', hbn_pos.ne']

/-- Reciprocal relative error bound $\bigl|\mathrm{AGM}(a, b) / a_n - 1\bigr| \le 1 - \rho_n$ for
$0 < b \le a$. -/
theorem abs_agmReal_div_agmIter_fst_sub_one_le {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) (n : ℕ) :
    |agmReal a b / (agmIter a b n).1 - 1| ≤ 1 - agmRatio a b n := by
  obtain ⟨hb_le, h2_le, h_le1, _⟩ := agmIter_enclosure hb.le hba n
  have han_pos : 0 < (agmIter a b n).1 := lt_of_lt_of_le (lt_of_lt_of_le hb hb_le)
    (h2_le.trans h_le1)
  have hρ_le : agmRatio a b n ≤ agmReal a b / (agmIter a b n).1 := by
    rw [agmRatio_def]; exact div_le_div_of_nonneg_right h2_le han_pos.le
  rw [abs_of_nonpos (sub_nonpos.mpr ((div_le_one han_pos).mpr h_le1))]; linarith

/-- Quadratic reciprocal relative error bound once $\rho_{k_0} \ge 1 / 2$. -/
theorem abs_agmReal_div_agmIter_fst_sub_one_le_of_half_le {a b : ℝ} {k₀ : ℕ}
    (hb : 0 < b) (hba : b ≤ a) (hk₀ : 1 / 2 ≤ agmRatio a b k₀) (m : ℕ) :
    |agmReal a b / (agmIter a b (k₀ + m)).1 - 1| ≤ (1 / 2 : ℝ) ^ (2 ^ m) := by
  have hρ1 : agmRatio a b k₀ ≤ 1 := (agmRatio_mem_Ioc hb hba k₀).2
  exact (abs_agmReal_div_agmIter_fst_sub_one_le hb hba (k₀ + m)).trans
    ((one_sub_agmRatio_add_le hb hba k₀ m).trans (pow_le_pow_left₀ (by linarith) (by linarith) _))

/-- Quadratic forward relative error bound once $\rho_{k_0} \ge 1 / 2$:
$|a_{k_0 + m} - \mathrm{AGM}(a, b)| / \mathrm{AGM}(a, b) \le 2 \cdot (1 / 2)^{2^m}$. -/
theorem abs_agmIter_fst_sub_agmReal_div_le_of_half_le {a b : ℝ} {k₀ : ℕ}
    (hb : 0 < b) (hba : b ≤ a) (hk₀ : 1 / 2 ≤ agmRatio a b k₀) (m : ℕ) :
    |(agmIter a b (k₀ + m)).1 - agmReal a b| / agmReal a b ≤ 2 * (1 / 2 : ℝ) ^ (2 ^ m) := by
  obtain ⟨_, hrel⟩ := agmIter_fst_sub_agmReal_div_le hb hba (k₀ + m)
  have h_le1 := (agmIter_enclosure hb.le hba (k₀ + m)).2.2.1
  have hρ_ge : 1 / 2 ≤ agmRatio a b (k₀ + m) :=
    hk₀.trans (agmRatio_mono hb hba (Nat.le_add_right k₀ m))
  have hρ_le1 : agmRatio a b (k₀ + m) ≤ 1 := (agmRatio_mem_Ioc hb hba (k₀ + m)).2
  have hρ0_le1 : agmRatio a b k₀ ≤ 1 := (agmRatio_mem_Ioc hb hba k₀).2
  rw [abs_of_nonneg (sub_nonneg.mpr h_le1)]
  have hdiv : (1 - agmRatio a b (k₀ + m)) / agmRatio a b (k₀ + m) ≤
      2 * (1 - agmRatio a b (k₀ + m)) := by rw [div_le_iff₀ (by linarith)]; nlinarith
  exact hrel.trans (hdiv.trans (mul_le_mul_of_nonneg_left
    ((one_sub_agmRatio_add_le hb hba k₀ m).trans
      (pow_le_pow_left₀ (by linarith) (by linarith) _)) (by norm_num)))

/-- **Multiplicative-error perturbation stability of inexact AGM**: if $0 < b \le a$,
$0 \le \delta < 1$, and $|S(z) - \sqrt{z}| \le \delta \sqrt{z}$ for every
$z \in [(1 - \delta)^{2 n} b^2, (1 + \delta)^{2 n} a^2]$, then for every $j \le n$ both
coordinates of $(\tilde{a}_j, \tilde{b}_j)$ stay within $[(1 - \delta)^j, (1 + \delta)^j]$ of
$(a_j, b_j)$. -/
theorem inexactAgmIter_rel_error (S : ℝ → ℝ) {a b δ : ℝ} {n : ℕ}
    (hb : 0 < b) (hba : b ≤ a) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hS : ∀ z ∈ Icc ((1 - δ) ^ (2 * n) * b ^ 2) ((1 + δ) ^ (2 * n) * a ^ 2),
      |S z - Real.sqrt z| ≤ δ * Real.sqrt z)
    {j : ℕ} (hj : j ≤ n) :
    (1 - δ) ^ j * (agmIter a b j).1 ≤ (inexactAgmIter S a b j).1 ∧
      (inexactAgmIter S a b j).1 ≤ (1 + δ) ^ j * (agmIter a b j).1 ∧
      (1 - δ) ^ j * (agmIter a b j).2 ≤ (inexactAgmIter S a b j).2 ∧
      (inexactAgmIter S a b j).2 ≤ (1 + δ) ^ j * (agmIter a b j).2 := by
  have h1sub_pos : 0 < 1 - δ := by linarith
  have h1sub_le : 1 - δ ≤ 1 := by linarith
  have h1add_ge : 1 ≤ 1 + δ := by linarith
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨ha_lo, ha_hi, hb_lo, hb_hi⟩ := ih (Nat.le_of_succ_le hj)
    obtain ⟨hb_encl, h2_le, h_le1, ha_encl⟩ := agmIter_enclosure hb.le hba j
    set aj : ℝ := (agmIter a b j).1
    set bj : ℝ := (agmIter a b j).2
    set aj' : ℝ := (inexactAgmIter S a b j).1
    set bj' : ℝ := (inexactAgmIter S a b j).2
    have hbj_pos : 0 < bj := lt_of_lt_of_le hb hb_encl
    have haj_pos : 0 < aj := lt_of_lt_of_le hbj_pos (h2_le.trans h_le1)
    have haj'_nn : 0 ≤ aj' := le_trans (by positivity) ha_lo
    have hbj'_nn : 0 ≤ bj' := le_trans (by positivity) hb_lo
    have h2jn : 2 * j ≤ 2 * n := by omega
    have hz_lo : ((1 - δ) ^ j) ^ 2 * (aj * bj) ≤ aj' * bj' := by
      calc ((1 - δ) ^ j) ^ 2 * (aj * bj) = ((1 - δ) ^ j * aj) * ((1 - δ) ^ j * bj) := by ring
        _ ≤ aj' * bj' := mul_le_mul ha_lo hb_lo (by positivity) haj'_nn
    have hz_hi : aj' * bj' ≤ ((1 + δ) ^ j) ^ 2 * (aj * bj) := by
      calc aj' * bj' ≤ ((1 + δ) ^ j * aj) * ((1 + δ) ^ j * bj) :=
            mul_le_mul ha_hi hb_hi hbj'_nn (by positivity)
        _ = ((1 + δ) ^ j) ^ 2 * (aj * bj) := by ring
    have hz_mem : aj' * bj' ∈ Icc ((1 - δ) ^ (2 * n) * b ^ 2) ((1 + δ) ^ (2 * n) * a ^ 2) := by
      refine ⟨?_, ?_⟩
      · have hprod : b ^ 2 ≤ aj * bj := by
          rw [sq]; exact mul_le_mul (hb_encl.trans (h2_le.trans h_le1)) hb_encl hb.le haj_pos.le
        calc (1 - δ) ^ (2 * n) * b ^ 2 ≤ (1 - δ) ^ (2 * j) * (aj * bj) :=
              mul_le_mul (pow_le_pow_of_le_one h1sub_pos.le h1sub_le h2jn) hprod (sq_nonneg b)
                (by positivity)
          _ = ((1 - δ) ^ j) ^ 2 * (aj * bj) := by rw [← pow_mul, Nat.mul_comm]
          _ ≤ aj' * bj' := hz_lo
      · have hprod : aj * bj ≤ a ^ 2 := by
          rw [sq]; exact mul_le_mul ha_encl ((h2_le.trans h_le1).trans ha_encl) hbj_pos.le
            (hb.le.trans hba)
        calc aj' * bj' ≤ ((1 + δ) ^ j) ^ 2 * (aj * bj) := hz_hi
          _ = (1 + δ) ^ (2 * j) * (aj * bj) := by rw [← pow_mul, Nat.mul_comm]
          _ ≤ (1 + δ) ^ (2 * n) * a ^ 2 :=
              mul_le_mul (pow_le_pow_right₀ h1add_ge h2jn) hprod (by positivity) (by positivity)
    have hS_bd := abs_le.mp (hS (aj' * bj') hz_mem)
    have hsqrt_lo : (1 - δ) ^ j * Real.sqrt (aj * bj) ≤ Real.sqrt (aj' * bj') := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ (1 - δ) ^ j), ← Real.sqrt_mul (sq_nonneg _)]
      exact Real.sqrt_le_sqrt hz_lo
    have hsqrt_hi : Real.sqrt (aj' * bj') ≤ (1 + δ) ^ j * Real.sqrt (aj * bj) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ (1 + δ) ^ j), ← Real.sqrt_mul (sq_nonneg _)]
      exact Real.sqrt_le_sqrt hz_hi
    rw [inexactAgmIter_succ, agmIter_succ]
    refine ⟨?_, ?_, ?_, ?_⟩
    · change (1 - δ) ^ (j + 1) * ((aj + bj) / 2) ≤ (aj' + bj') / 2
      have h1 : (1 - δ) ^ (j + 1) * ((aj + bj) / 2) ≤ (1 - δ) ^ j * ((aj + bj) / 2) := by
        rw [pow_succ', mul_assoc]; exact mul_le_of_le_one_left (by positivity) h1sub_le
      exact h1.trans (by linarith)
    · change (aj' + bj') / 2 ≤ (1 + δ) ^ (j + 1) * ((aj + bj) / 2)
      have h2 : (1 + δ) ^ j * ((aj + bj) / 2) ≤ (1 + δ) ^ (j + 1) * ((aj + bj) / 2) := by
        rw [pow_succ', mul_assoc]; exact le_mul_of_one_le_left (by positivity) h1add_ge
      exact (by linarith : (aj' + bj') / 2 ≤ (1 + δ) ^ j * ((aj + bj) / 2)).trans h2
    · change (1 - δ) ^ (j + 1) * Real.sqrt (aj * bj) ≤ S (aj' * bj')
      have hm := mul_le_mul_of_nonneg_left hsqrt_lo h1sub_pos.le
      rw [← mul_assoc, ← pow_succ'] at hm; linarith [hS_bd.1]
    · change S (aj' * bj') ≤ (1 + δ) ^ (j + 1) * Real.sqrt (aj * bj)
      have hm := mul_le_mul_of_nonneg_left hsqrt_hi (by positivity : 0 ≤ 1 + δ)
      rw [← mul_assoc, ← pow_succ'] at hm; linarith [hS_bd.2]

/-- Scalar Bernoulli lower bound $1 - n \delta \le (1 - \delta)^n$ for $\delta \le 1$. -/
theorem one_sub_mul_le_one_sub_pow_of_le_one {δ : ℝ} (hδ1 : δ ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * δ ≤ (1 - δ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have hmul := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 - δ)
    have hsq : 0 ≤ (n : ℝ) * δ ^ 2 := by positivity
    nlinarith

/-- Scalar linear upper bound $(1 + \delta)^n \le 1 + 2 n \delta$ whenever $0 \le \delta$ and
$n \delta \le 1 / 2$. -/
theorem one_add_pow_le_one_add_two_mul {δ : ℝ} {n : ℕ}
    (hδ0 : 0 ≤ δ) (hnδ : (n : ℝ) * δ ≤ 1 / 2) :
    (1 + δ) ^ n ≤ 1 + 2 * (n : ℝ) * δ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one] at hnδ ⊢
    have hstep := mul_le_mul_of_nonneg_right (ih (by linarith)) (by linarith : 0 ≤ 1 + δ)
    rw [← pow_succ] at hstep
    have hquad : 2 * (n : ℝ) * δ ^ 2 ≤ δ := by
      calc 2 * (n : ℝ) * δ ^ 2 = (2 * ((n : ℝ) * δ)) * δ := by ring
        _ ≤ 1 * δ := mul_le_mul_of_nonneg_right (by linarith) hδ0
        _ = δ := one_mul δ
    nlinarith

/-- Linearized forward error bound $|\tilde{a}_n - a_n| \le 2 n \delta a_n$ when
$n \delta \le 1 / 2$. -/
theorem abs_inexactAgmIter_fst_sub_le (S : ℝ → ℝ) {a b δ : ℝ} {n : ℕ}
    (hb : 0 < b) (hba : b ≤ a) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hnδ : (n : ℝ) * δ ≤ 1 / 2)
    (hS : ∀ z ∈ Icc ((1 - δ) ^ (2 * n) * b ^ 2) ((1 + δ) ^ (2 * n) * a ^ 2),
      |S z - Real.sqrt z| ≤ δ * Real.sqrt z) :
    |(inexactAgmIter S a b n).1 - (agmIter a b n).1| ≤
      2 * (n : ℝ) * δ * (agmIter a b n).1 := by
  obtain ⟨ha_lo, ha_hi, _, _⟩ := inexactAgmIter_rel_error S hb hba hδ0 hδ1 hS le_rfl
  obtain ⟨hb_encl, h2_le, h_le1, _⟩ := agmIter_enclosure hb.le hba n
  have han_nn : 0 ≤ (agmIter a b n).1 := hb.le.trans (hb_encl.trans (h2_le.trans h_le1))
  have hlo :=
    (mul_le_mul_of_nonneg_right (one_sub_mul_le_one_sub_pow_of_le_one hδ1.le n) han_nn).trans ha_lo
  have hhi := ha_hi.trans
    (mul_le_mul_of_nonneg_right (one_add_pow_le_one_add_two_mul hδ0 hnδ) han_nn)
  have hnδ_nn : 0 ≤ (n : ℝ) * δ * (agmIter a b n).1 := by positivity
  rw [abs_le]; constructor <;> linarith

/-- Linearized reciprocal error bound $|1 / \tilde{a}_n - 1 / a_n| \le 2 n \delta / a_n$ when
$n \delta \le 1 / 2$. -/
theorem abs_inv_inexactAgmIter_fst_sub_le (S : ℝ → ℝ) {a b δ : ℝ} {n : ℕ}
    (hb : 0 < b) (hba : b ≤ a) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hnδ : (n : ℝ) * δ ≤ 1 / 2)
    (hS : ∀ z ∈ Icc ((1 - δ) ^ (2 * n) * b ^ 2) ((1 + δ) ^ (2 * n) * a ^ 2),
      |S z - Real.sqrt z| ≤ δ * Real.sqrt z) :
    |1 / (inexactAgmIter S a b n).1 - 1 / (agmIter a b n).1| ≤
      2 * (n : ℝ) * δ / (agmIter a b n).1 := by
  obtain ⟨ha_lo, ha_hi, _, _⟩ := inexactAgmIter_rel_error S hb hba hδ0 hδ1 hS le_rfl
  obtain ⟨hb_encl, h2_le, h_le1, _⟩ := agmIter_enclosure hb.le hba n
  set an : ℝ := (agmIter a b n).1
  set an' : ℝ := (inexactAgmIter S a b n).1
  have han_pos : 0 < an := lt_of_lt_of_le hb (hb_encl.trans (h2_le.trans h_le1))
  have h1sub_ge : 1 / 2 ≤ 1 - (n : ℝ) * δ := by linarith
  have han'_lo :=
    (mul_le_mul_of_nonneg_right (one_sub_mul_le_one_sub_pow_of_le_one hδ1.le n)
      han_pos.le).trans ha_lo
  have han'_hi :=
    ha_hi.trans (mul_le_mul_of_nonneg_right (one_add_pow_le_one_add_two_mul hδ0 hnδ) han_pos.le)
  have han'_pos : 0 < an' := lt_of_lt_of_le (by positivity) han'_lo
  rw [abs_le]; constructor
  · have hinv_lo := one_div_le_one_div_of_le han'_pos han'_hi
    have hpos : 0 < 1 + 2 * (n : ℝ) * δ := by positivity
    have hdiff : -(2 * (n : ℝ) * δ / an) ≤ 1 / ((1 + 2 * (n : ℝ) * δ) * an) - 1 / an := by
      rw [le_sub_iff_add_le]; field_simp [han_pos.ne', hpos.ne']
      nlinarith [sq_nonneg ((n : ℝ) * δ)]
    linarith
  · have hinv_hi := one_div_le_one_div_of_le (by positivity) han'_lo
    have hpos : 0 < 1 - (n : ℝ) * δ := by linarith
    have hdiff : 1 / ((1 - (n : ℝ) * δ) * an) - 1 / an ≤ 2 * (n : ℝ) * δ / an := by
      field_simp [han_pos.ne', hpos.ne']; nlinarith
    linarith

/-! ### 8. Concrete Witnesses and Sanity Evaluations -/

/-- Concrete lower bound $3 / 2 \le \theta_3(1 / 4)$. -/
theorem three_halves_le_jacobiTheta3Real_quarter :
    (3 : ℝ) / 2 ≤ jacobiTheta3Real (1 / 4) := by
  linarith [one_add_two_mul_le_jacobiTheta3Real (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by norm_num : (1 / 4 : ℝ) < 1)]

/-- Concrete strict inequality $1 < \theta_3(1 / 4)$. -/
theorem one_lt_jacobiTheta3Real_quarter : 1 < jacobiTheta3Real (1 / 4) :=
  one_lt_jacobiTheta3Real (by norm_num) (by norm_num)

/-- Concrete first-step AGM evaluation $\mathrm{agmIter}(1, 1 / 4, 1) = (5 / 8, 1 / 2)$. -/
theorem agmIter_one_quarter_one : agmIter 1 (1 / 4) 1 = (5 / 8, 1 / 2) := by
  rw [agmIter_succ, agmIter_zero, agmStep_def]
  ext
  · norm_num
  · rw [one_mul, Real.sqrt_div (by norm_num), Real.sqrt_one, sqrt_four_eq_two]

/-- Concrete specialization of the quartic Sasaki--Kanada truncation bound at $r = 1 / 4$:
$\bigl|\log 4 - (\pi / 4) / \mathrm{AGM}(1 / 4, 1)\bigr| \le (5 / 128) \log 4$. -/
theorem abs_log_four_sub_pi_div_four_agm_le :
    |Real.log 4 - (Real.pi / 4) / (NNReal.agm (⟨1 / 4, by positivity⟩ : ℝ≥0) 1 : ℝ)| ≤
      (5 / 128) * Real.log 4 := by
  have h := abs_log_inv_sub_pi_div_four_agm_le (r := 1 / 4) (by norm_num) le_rfl
  have h2 : (⟨4 * (1 / 4 : ℝ) ^ 2, by positivity⟩ : ℝ≥0) = ⟨1 / 4, by positivity⟩ := by
    ext; norm_num
  rw [show (1 : ℝ) / (1 / 4 : ℝ) = 4 by norm_num, h2,
    show (10 : ℝ) * (1 / 4 : ℝ) ^ 4 = 5 / 128 by norm_num] at h
  exact h

end Real
