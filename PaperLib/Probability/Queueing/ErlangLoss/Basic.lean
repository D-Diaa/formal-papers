module

public import PaperLib.Probability.MarkovProcess.MatrixUniformization
public import Mathlib.Probability.Distributions.Exponential

import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Erlang Loss Formulas, Finite-State Loss Chains, and Laplace-Stieltjes Integration

This module formalizes the classical Erlang-B blocking and Erlang-C delay formulas, the
finite-state $M/M/m/m$ Erlang loss Markov generator on `Fin (m + 1)` with its stationary
product-form distribution and uniqueness, and the Laplace-Stieltjes transform with Fubini/FTC
integration by parts on $[0, \infty)$:
1. **Erlang-B and Erlang-C formulas**: `PaperLib.ProbabilityTheory.erlangB`,
   `PaperLib.ProbabilityTheory.erlangC`, bounds, `PaperLib.ProbabilityTheory.erlangB_succ`,
   `PaperLib.ProbabilityTheory.strictMonoOn_erlangB`, `PaperLib.ProbabilityTheory.erlangC_one`,
   and contrast with the un-cleared $(1 - R)$ denominator.
2. **Finite-state $M/M/m/m$ loss chain**: `PaperLib.ProbabilityTheory.erlangLossWeight`,
   `PaperLib.ProbabilityTheory.erlangLossNorm`, `PaperLib.ProbabilityTheory.erlangLossDist`,
   `PaperLib.ProbabilityTheory.erlangLossGen`, Markov-generator validity, detailed balance, left
   annihilation, jump invariance, and uniqueness
   (`PaperLib.ProbabilityTheory.eq_erlangLossDist_of_vecMul_eq_zero`).
3. **Laplace-Stieltjes & Fubini-FTC IBP**: `PaperLib.MeasureTheory.Measure.laplaceStieltjes`,
   domain bounds, exponential/Dirac/scaling identities, and
`PaperLib.MeasureTheory.Measure.integral_sub_eval_zero_eq_setIntegral_Ioi_deriv_mul_measureReal_Ioi`
   (Fubini–FTC integration by parts).
4. **Concrete witnesses**: $m = 2, R = 1$ blocking/invariance and $\lambda < 0$ sharpness.

## Main declarations

* `PaperLib.ProbabilityTheory.erlangB`, `PaperLib.ProbabilityTheory.erlangC`,
  `PaperLib.ProbabilityTheory.erlangB_succ`, `PaperLib.ProbabilityTheory.strictMonoOn_erlangB`,
  `PaperLib.ProbabilityTheory.erlangC_one`, `PaperLib.ProbabilityTheory.erlangLossWeight`,
  `PaperLib.ProbabilityTheory.erlangLossNorm`, `PaperLib.ProbabilityTheory.erlangLossDist`,
  `PaperLib.ProbabilityTheory.erlangLossGen`,
  `PaperLib.ProbabilityTheory.isMarkovGenerator_erlangLossGen`,
  `PaperLib.ProbabilityTheory.erlangLossDist_detailed_balance`,
  `PaperLib.ProbabilityTheory.vecMul_erlangLossGen_eq_zero`,
  `PaperLib.ProbabilityTheory.isJumpInvariant_erlangLossMeasure`,
  `PaperLib.ProbabilityTheory.eq_erlangLossDist_of_vecMul_eq_zero`.
* `PaperLib.MeasureTheory.Measure.laplaceStieltjes`,
  `PaperLib.MeasureTheory.Measure.laplaceStieltjes_pos`,
  `PaperLib.MeasureTheory.Measure.laplaceStieltjes_lt_one_of_pos`,
  `PaperLib.MeasureTheory.Measure.laplaceStieltjes_expMeasure`,
  `PaperLib.MeasureTheory.Measure.laplaceStieltjes_dirac`,
  `PaperLib.MeasureTheory.Measure.laplaceStieltjes_map_div`,
`PaperLib.MeasureTheory.Measure.integral_sub_eval_zero_eq_setIntegral_Ioi_deriv_mul_measureReal_Ioi`
  (integration by parts), `PaperLib.ProbabilityTheory.erlangB_two_one`,
  `PaperLib.ProbabilityTheory.isJumpInvariant_erlangLossMeasure_two`,
  `PaperLib.ProbabilityTheory.not_isMarkovGenerator_erlangLossGen_neg_lam`.

## References

* Søren Asmussen, *Applied Probability and Queues*, 2nd ed., Stochastic Modelling and Applied
  Probability **51**, Springer, New York, 2003, DOI `10.1007/b97236`.
* J. R. Norris, *Markov Chains*, Cambridge Series in Statistical and Probabilistic Mathematics,
  Cambridge University Press, 1997, DOI `10.1017/cbo9780511810633`.
* Frank P. Kelly, *Loss Networks*, Ann. Appl. Probab. **1** (1991), 319–378,
  DOI `10.1214/aoap/1177005872`.
* Lajos Takács, *On Erlang's Formula*, Ann. Math. Statist. **40** (1969), 71–78,
  DOI `10.1214/aoms/1177697805`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Erlang-B and Erlang-C formulas -/

section ErlangFormulas

private lemma one_le_sum_range_pow_div_factorial (m : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    1 ≤ ∑ k ∈ Finset.range (m + 1), R ^ k / (k.factorial : ℝ) := by
  have h0 : R ^ 0 / ((0 : ℕ).factorial : ℝ) = 1 := by simp
  rw [← h0]
  exact Finset.single_le_sum (f := fun k : ℕ ↦ R ^ k / (k.factorial : ℝ))
    (fun k _ ↦ div_nonneg (pow_nonneg hR k) (Nat.cast_nonneg _))
    (Finset.mem_range.mpr (Nat.zero_lt_succ m))

private lemma sum_range_pow_div_factorial_pos (m : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    0 < ∑ k ∈ Finset.range (m + 1), R ^ k / (k.factorial : ℝ) :=
  zero_lt_one.trans_le (one_le_sum_range_pow_div_factorial m hR)

/-- Erlang-B blocking probability $B(m, R) = \frac{R^m / m!}{\sum_{k=0}^m R^k / k!}$
for an $M/M/m/m$ loss system with $m$ servers and offered traffic $R$. -/
noncomputable def erlangB (m : ℕ) (R : ℝ) : ℝ :=
  (R ^ m / (m.factorial : ℝ)) / ∑ k ∈ Finset.range (m + 1), R ^ k / (k.factorial : ℝ)

/-- Definitional expansion of `PaperLib.ProbabilityTheory.erlangB`. -/
theorem erlangB_def (m : ℕ) (R : ℝ) : erlangB m R =
    (R ^ m / (m.factorial : ℝ)) / ∑ k ∈ Finset.range (m + 1), R ^ k / (k.factorial : ℝ) := by rfl

/-- Evaluation of `PaperLib.ProbabilityTheory.erlangB`. -/
@[grind =] theorem erlangB_apply (m : ℕ) (R : ℝ) : erlangB m R =
    (R ^ m / (m.factorial : ℝ)) / ∑ k ∈ Finset.range (m + 1), R ^ k / (k.factorial : ℝ) := by rfl

/-- With `0` servers, every arrival is blocked: `erlangB 0 R = 1`. -/
theorem erlangB_zero (R : ℝ) : erlangB 0 R = 1 := by simp [erlangB_apply]

/-- For a single server, `erlangB 1 R = R / (1 + R)`. -/
theorem erlangB_one (R : ℝ) : erlangB 1 R = R / (1 + R) := by
  simp [erlangB_apply, Finset.sum_range_succ]

/-- Under zero offered traffic and at least one server, blocking vanishes: `erlangB m 0 = 0`. -/
theorem erlangB_zero_right {m : ℕ} (hm : 1 ≤ m) : erlangB m 0 = 0 := by
  simp [erlangB_apply, Nat.ne_of_gt hm]

/-- Nonnegativity of `PaperLib.ProbabilityTheory.erlangB` for `0 ≤ R`. -/
theorem erlangB_nonneg (m : ℕ) {R : ℝ} (hR : 0 ≤ R) : 0 ≤ erlangB m R :=
  div_nonneg (div_nonneg (pow_nonneg hR m) (Nat.cast_nonneg _))
    (sum_range_pow_div_factorial_pos m hR).le

/-- Strict positivity of `PaperLib.ProbabilityTheory.erlangB` for `0 < R`. -/
theorem erlangB_pos (m : ℕ) {R : ℝ} (hR : 0 < R) : 0 < erlangB m R :=
  div_pos (div_pos (pow_pos hR m) (Nat.cast_pos.mpr m.factorial_pos))
    (sum_range_pow_div_factorial_pos m hR.le)

/-- For `1 ≤ m` and `0 ≤ R`, the Erlang-B blocking probability is strictly less than `1`. -/
theorem erlangB_lt_one {m : ℕ} (hm : 1 ≤ m) {R : ℝ} (hR : 0 ≤ R) : erlangB m R < 1 := by
  rw [erlangB_apply, div_lt_one (sum_range_pow_div_factorial_pos m hR), Finset.sum_range_succ]
  have hpref : 1 ≤ ∑ k ∈ Finset.range m, R ^ k / (k.factorial : ℝ) := by
    have h0 : R ^ 0 / ((0 : ℕ).factorial : ℝ) = 1 := by simp
    rw [← h0]; exact Finset.single_le_sum (f := fun k : ℕ ↦ R ^ k / (k.factorial : ℝ))
      (fun k _ ↦ div_nonneg (pow_nonneg hR k) (Nat.cast_nonneg _)) (Finset.mem_range.mpr hm)
  linarith

/-- Upper bound `erlangB m R ≤ 1` for all `m : ℕ` and `0 ≤ R`. -/
theorem erlangB_le_one (m : ℕ) {R : ℝ} (hR : 0 ≤ R) : erlangB m R ≤ 1 :=
  (Nat.eq_zero_or_pos m).elim (fun h ↦ h ▸ (erlangB_zero R).le) fun hm ↦ (erlangB_lt_one hm hR).le

/-- Classical Erlang-B recursion:
`erlangB (m + 1) R = R * erlangB m R / ((m + 1 : ℝ) + R * erlangB m R)` for `0 ≤ R`. -/
theorem erlangB_succ (m : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    erlangB (m + 1) R = R * erlangB m R / ((m + 1 : ℝ) + R * erlangB m R) := by
  set S : ℝ := ∑ k ∈ Finset.range (m + 1), R ^ k / (k.factorial : ℝ)
  have hS : 0 < S := sum_range_pow_div_factorial_pos m hR
  have hS1 : ∑ k ∈ Finset.range (m + 2), R ^ k / (k.factorial : ℝ) =
      S + R ^ (m + 1) / ((m + 1).factorial : ℝ) := by
    simpa [S] using Finset.sum_range_succ (fun k ↦ R ^ k / (k.factorial : ℝ)) (m + 1)
  have hden : (m + 1 : ℝ) + R * erlangB m R ≠ 0 := by linarith [mul_nonneg hR (erlangB_nonneg m hR)]
  have hS1p : S + R ^ (m + 1) / ((m + 1).factorial : ℝ) ≠ 0 := by
    linarith [div_nonneg (pow_nonneg hR (m + 1)) (Nat.cast_nonneg ((m + 1).factorial))]
  have hfac : ((m + 1).factorial : ℝ) = (m + 1 : ℝ) * (m.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
  rw [erlangB_apply, hS1, erlangB_apply]
  change (R ^ (m + 1) / ((m + 1).factorial : ℝ)) / (S + R ^ (m + 1) / ((m + 1).factorial : ℝ)) =
    R * ((R ^ m / (m.factorial : ℝ)) / S) / ((m + 1 : ℝ) + R * ((R ^ m / (m.factorial : ℝ)) / S))
  rw [hfac]
  field_simp [hS.ne', (by positivity : (m + 1 : ℝ) ≠ 0),
    (Nat.cast_pos.mpr m.factorial_pos).ne', hden, hS1p]; ring

/-- For `1 ≤ m`, `erlangB m` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_erlangB {m : ℕ} (hm : 1 ≤ m) : StrictMonoOn (erlangB m) (Set.Ici 0) := by
  induction m, hm using Nat.le_induction with
  | base =>
    intro R₁ hR₁ R₂ hR₂ hlt
    rw [erlangB_one, erlangB_one, div_lt_div_iff₀ (by linarith [Set.mem_Ici.mp hR₁])
      (by linarith [Set.mem_Ici.mp hR₂])]; nlinarith
  | succ k _ ih =>
    intro R₁ hR₁ R₂ hR₂ hlt
    have hR₁' : 0 ≤ R₁ := Set.mem_Ici.mp hR₁; have hR₂' : 0 ≤ R₂ := Set.mem_Ici.mp hR₂
    have hb₁ : 0 ≤ erlangB k R₁ := erlangB_nonneg k hR₁'
    have hblt : erlangB k R₁ < erlangB k R₂ := ih hR₁ hR₂ hlt
    have hb₂ : 0 < erlangB k R₂ := hb₁.trans_lt hblt
    have hmul : R₁ * erlangB k R₁ < R₂ * erlangB k R₂ := by
      nlinarith [mul_pos (sub_pos.mpr hlt) hb₂, mul_nonneg hR₁' (sub_nonneg.mpr hblt.le)]
    have hk1 : (0 : ℝ) < (k + 1 : ℝ) := by positivity
    rw [erlangB_succ k hR₁', erlangB_succ k hR₂',
      div_lt_div_iff₀ (by linarith [mul_nonneg hR₁' hb₁]) (by linarith [mul_nonneg hR₂' hb₂.le])]
    nlinarith [hk1]

/-- Monotonicity of `PaperLib.ProbabilityTheory.erlangB`: for `1 ≤ m` and `0 ≤ R₁ < R₂`,
`erlangB m R₁ < erlangB m R₂`. -/
theorem erlangB_lt_erlangB_of_lt {m : ℕ} (hm : 1 ≤ m) {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁)
    (hlt : R₁ < R₂) : erlangB m R₁ < erlangB m R₂ :=
  strictMonoOn_erlangB hm hR₁ (hR₁.trans hlt.le) hlt

/-- Erlang-C delay probability
$C(m, R) = \frac{(m R)^m}{m! (1 - R) \sum_{k=0}^{m-1} (m R)^k / k! + (m R)^m}$
for an $M/M/m$ queue with $m$ servers and per-server utilization $R$. Clearing $(1 - R)$ avoids the
removable division-by-zero singularity at $R = 1$. -/
noncomputable def erlangC (m : ℕ) (R : ℝ) : ℝ :=
  (m * R) ^ m /
    ((m.factorial : ℝ) * (1 - R) * ∑ k ∈ Finset.range m, (m * R) ^ k / (k.factorial : ℝ) +
      (m * R) ^ m)

/-- Definitional expansion of `PaperLib.ProbabilityTheory.erlangC`. -/
theorem erlangC_def (m : ℕ) (R : ℝ) : erlangC m R =
    (m * R) ^ m /
      ((m.factorial : ℝ) * (1 - R) * ∑ k ∈ Finset.range m, (m * R) ^ k / (k.factorial : ℝ) +
        (m * R) ^ m) := by rfl

/-- Evaluation of `PaperLib.ProbabilityTheory.erlangC`. -/
@[grind =] theorem erlangC_apply (m : ℕ) (R : ℝ) : erlangC m R =
    (m * R) ^ m /
      ((m.factorial : ℝ) * (1 - R) * ∑ k ∈ Finset.range m, (m * R) ^ k / (k.factorial : ℝ) +
        (m * R) ^ m) := by rfl

/-- Under zero load and at least one server, `erlangC m 0 = 0`. -/
theorem erlangC_zero_right {m : ℕ} (hm : 1 ≤ m) : erlangC m 0 = 0 := by
  simp [erlangC_apply, Nat.ne_of_gt hm]

/-- For a single server, Erlang-C simplifies to `erlangC 1 R = R`. -/
theorem erlangC_one_left (R : ℝ) : erlangC 1 R = R := by
  simp only [erlangC_apply, Nat.cast_one, one_mul, pow_one, Nat.factorial_one, Finset.range_one,
    Finset.sum_singleton, pow_zero, Nat.factorial_zero, div_one, mul_one]
  rw [show (1 - R) + R = 1 by ring, div_one]

/-- Algebraic factorization of the cleared Erlang-C denominator showing positivity for all
`0 ≤ R` when `1 ≤ m`. -/
theorem erlangC_denom_eq {m : ℕ} (hm : 1 ≤ m) (R : ℝ) :
    (m.factorial : ℝ) * (1 - R) * ∑ k ∈ Finset.range m, (m * R) ^ k / (k.factorial : ℝ) +
        (m * R) ^ m =
      (m.factorial : ℝ) *
        ∑ k ∈ Finset.range m, (1 - (k : ℝ) / m) * ((m * R) ^ k / (k.factorial : ℝ)) := by
  obtain ⟨m', hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  subst hm_eq; simp only [Nat.succ_eq_add_one]; set a : ℝ := ((m' + 1 : ℕ) : ℝ) * R
  have hterm (k : ℕ) : (((k + 1 : ℕ) : ℝ) / ((m' + 1 : ℕ) : ℝ)) *
      (a ^ (k + 1) / ((k + 1).factorial : ℝ)) = R * (a ^ k / (k.factorial : ℝ)) := by
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
    change (((k + 1 : ℕ) : ℝ) / ((m' + 1 : ℕ) : ℝ)) *
        (a ^ k * (((m' + 1 : ℕ) : ℝ) * R) / (((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ))) =
      R * (a ^ k / (k.factorial : ℝ))
    field_simp [(by positivity : ((m' + 1 : ℕ) : ℝ) ≠ 0), (by positivity : ((k + 1 : ℕ) : ℝ) ≠ 0),
      Nat.cast_ne_zero.mpr k.factorial_ne_zero]
  have hshift : ∑ k ∈ Finset.range (m' + 1),
      ((k : ℝ) / ((m' + 1 : ℕ) : ℝ)) * (a ^ k / (k.factorial : ℝ)) =
      R * (∑ k ∈ Finset.range (m' + 1), a ^ k / (k.factorial : ℝ)) -
        a ^ (m' + 1) / ((m' + 1).factorial : ℝ) := by
    rw [Finset.sum_range_succ']; simp only [Nat.cast_zero, zero_div, zero_mul, add_zero]
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k, ← Finset.mul_sum,
      Finset.sum_range_succ (fun k ↦ a ^ k / (k.factorial : ℝ)) m', mul_add]
    have hlast : R * (a ^ m' / (m'.factorial : ℝ)) = a ^ (m' + 1) / ((m' + 1).factorial : ℝ) := by
      have h := (hterm m').symm; push_cast at h ⊢
      rw [div_self (by positivity), one_mul] at h; exact h
    linarith
  have hsplit : ∑ k ∈ Finset.range (m' + 1),
      (1 - (k : ℝ) / ((m' + 1 : ℕ) : ℝ)) * (a ^ k / (k.factorial : ℝ)) =
      (∑ k ∈ Finset.range (m' + 1), a ^ k / (k.factorial : ℝ)) -
        ∑ k ∈ Finset.range (m' + 1),
          ((k : ℝ) / ((m' + 1 : ℕ) : ℝ)) * (a ^ k / (k.factorial : ℝ)) := by
    simp only [sub_mul, one_mul, Finset.sum_sub_distrib]
  rw [hsplit, hshift]
  have hclear : ((m' + 1).factorial : ℝ) * (a ^ (m' + 1) / ((m' + 1).factorial : ℝ)) =
      a ^ (m' + 1) := by field_simp [Nat.cast_ne_zero.mpr (m' + 1).factorial_ne_zero]
  linear_combination -hclear

/-- For `1 ≤ m` and `0 ≤ R`, the cleared Erlang-C denominator is strictly positive. -/
theorem erlangC_denom_pos {m : ℕ} (hm : 1 ≤ m) {R : ℝ} (hR : 0 ≤ R) :
    0 < (m.factorial : ℝ) * (1 - R) * ∑ k ∈ Finset.range m, (m * R) ^ k / (k.factorial : ℝ) +
      (m * R) ^ m := by
  rw [erlangC_denom_eq hm R]
  refine mul_pos (Nat.cast_pos.mpr m.factorial_pos) ?_
  have h0 : (1 - (0 : ℝ) / (m : ℝ)) * (((m : ℝ) * R) ^ 0 / ((0 : ℕ).factorial : ℝ)) = 1 := by simp
  have hle : (1 - (0 : ℝ) / (m : ℝ)) * (((m : ℝ) * R) ^ 0 / ((0 : ℕ).factorial : ℝ)) ≤
      ∑ k ∈ Finset.range m,
        (1 - (k : ℝ) / (m : ℝ)) * (((m : ℝ) * R) ^ k / (k.factorial : ℝ)) := by
    simpa using Finset.single_le_sum
      (f := fun k : ℕ ↦ (1 - (k : ℝ) / (m : ℝ)) * (((m : ℝ) * R) ^ k / (k.factorial : ℝ)))
      (fun k hk ↦ mul_nonneg (sub_nonneg.mpr ((div_le_one (Nat.cast_pos.mpr hm)).mpr
        (Nat.cast_lt.mpr (Finset.mem_range.mp hk)).le))
        (div_nonneg (pow_nonneg (mul_nonneg (Nat.cast_nonneg m) hR) k) (Nat.cast_nonneg _)))
      (Finset.mem_range.mpr hm)
  linarith

/-- Strict positivity of `PaperLib.ProbabilityTheory.erlangC` for `1 ≤ m` and `0 < R`. -/
theorem erlangC_pos {m : ℕ} (hm : 1 ≤ m) {R : ℝ} (hR0 : 0 < R) : 0 < erlangC m R := by
  rw [erlangC_apply]
  exact div_pos (pow_pos (mul_pos (Nat.cast_pos.mpr hm) hR0) m) (erlangC_denom_pos hm hR0.le)

/-- Strict upper bound `erlangC m R < 1` for `1 ≤ m` and `0 ≤ R < 1`. -/
theorem erlangC_lt_one {m : ℕ} (hm : 1 ≤ m) {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) :
    erlangC m R < 1 := by
  rw [erlangC_apply, div_lt_one (erlangC_denom_pos hm hR0)]
  have hsum : 1 ≤ ∑ k ∈ Finset.range m, ((m : ℝ) * R) ^ k / (k.factorial : ℝ) := by
    have h0 : ((m : ℝ) * R) ^ 0 / ((0 : ℕ).factorial : ℝ) = 1 := by simp
    rw [← h0]; exact Finset.single_le_sum
      (fun k _ ↦ div_nonneg (pow_nonneg (mul_nonneg (Nat.cast_nonneg m) hR0) k)
        (Nat.cast_nonneg _)) (Finset.mem_range.mpr hm)
  linarith [mul_pos (mul_pos (Nat.cast_pos.mpr m.factorial_pos) (sub_pos.mpr hR1))
    (zero_lt_one.trans_le hsum)]

/-- At full utilization `R = 1` with `1 ≤ m`, `erlangC m 1 = 1`. -/
theorem erlangC_one {m : ℕ} (hm : 1 ≤ m) : erlangC m 1 = 1 := by
  have hm_ne : ((m : ℝ) * 1) ^ m ≠ 0 := by positivity
  simp only [erlangC_apply, sub_self, mul_zero, zero_mul, zero_add]; exact div_self hm_ne

/-- Away from `R = 1`, `erlangC m R` agrees with the textbook un-cleared division expression. -/
theorem erlangC_eq_div_one_sub {m : ℕ} (hm : 1 ≤ m) {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R ≠ 1) :
    erlangC m R = ((m * R) ^ m / ((m.factorial : ℝ) * (1 - R))) /
      (∑ k ∈ Finset.range m, (m * R) ^ k / (k.factorial : ℝ) +
        (m * R) ^ m / ((m.factorial : ℝ) * (1 - R))) := by
  have hden1 : (m.factorial : ℝ) * (1 - R) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr m.factorial_ne_zero) (sub_ne_zero.mpr hR1.symm)
  have hden2 : (m.factorial : ℝ) * (1 - R) * ∑ k ∈ Finset.range m, (m * R) ^ k / (k.factorial : ℝ) +
      (m * R) ^ m ≠ 0 := (erlangC_denom_pos hm hR0).ne'
  rw [erlangC_apply]; field_simp [hden1, hden2]

/-- Explicit denominator-vanishing witness at `R = 1`: the naive un-cleared `(1 - R)` divisor
vanishes at `R = 1` so totalized real division returns `0`, whereas `erlangC m 1 = 1` for
`1 ≤ m`. -/
theorem erlangC_unscaled_at_one_eq_zero {m : ℕ} (hm : 1 ≤ m) :
    (m.factorial : ℝ) * (1 - (1 : ℝ)) = 0 ∧
      ((m * (1 : ℝ)) ^ m / ((m.factorial : ℝ) * (1 - 1))) /
          (∑ k ∈ Finset.range m, (m * (1 : ℝ)) ^ k / (k.factorial : ℝ) +
            (m * (1 : ℝ)) ^ m / ((m.factorial : ℝ) * (1 - 1))) = 0 ∧
        erlangC m 1 = 1 := by
  refine ⟨by ring, ?_, erlangC_one hm⟩; simp

/-- Classical relation expressing Erlang-C in terms of Erlang-B:
$C(m, R) = \frac{B(m, m R)}{1 - R + R \, B(m, m R)}$ for $0 \le R$. -/
theorem erlangC_eq_erlangB_div (m : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    erlangC m R = erlangB m (m * R) / (1 - R + R * erlangB m (m * R)) := by
  set a : ℝ := (m : ℝ) * R; have ha : 0 ≤ a := mul_nonneg (Nat.cast_nonneg m) hR
  set S₀ : ℝ := ∑ k ∈ Finset.range m, a ^ k / (k.factorial : ℝ)
  set t : ℝ := a ^ m / (m.factorial : ℝ)
  have hS : 0 < S₀ + t := by
    simpa [S₀, t, Finset.sum_range_succ] using sum_range_pow_div_factorial_pos m ha
  have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have ham : a ^ m = (m.factorial : ℝ) * t := by simp only [t]; field_simp [hmf]
  rw [erlangC_apply, erlangB_apply, Finset.sum_range_succ]
  change a ^ m / ((m.factorial : ℝ) * (1 - R) * S₀ + a ^ m) =
    (t / (S₀ + t)) / (1 - R + R * (t / (S₀ + t)))
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [a, S₀, t]
  · have hden1 : (m.factorial : ℝ) * (1 - R) * S₀ + a ^ m ≠ 0 := by
      simpa [a, S₀] using (erlangC_denom_pos hm hR).ne'
    have hden2 : 1 - R + R * (t / (S₀ + t)) ≠ 0 := fun h0 ↦ hden1 <| by
      have hc := congrArg (· * (m.factorial : ℝ) * (S₀ + t)) h0
      simp only [zero_mul] at hc
      rwa [show (1 - R + R * (t / (S₀ + t))) * (m.factorial : ℝ) * (S₀ + t) =
          (m.factorial : ℝ) * (1 - R) * S₀ + a ^ m by rw [ham]; field_simp [hS.ne', hmf]; ring]
        at hc
    rw [ham]; field_simp [hS.ne', hden1, hden2]; ring

end ErlangFormulas

/-! ### 2. Finite-state $M/M/m/m$ Erlang loss Markov chain on `Fin (m + 1)` -/

section ErlangLossChain

/-- Unnormalized stationary weight $R^k / k!$ at occupancy $k \in \mathrm{Fin}\,(m + 1)$. -/
noncomputable def erlangLossWeight {m : ℕ} (R : ℝ) (k : Fin (m + 1)) : ℝ :=
  R ^ k.1 / (k.1.factorial : ℝ)

/-- Definitional expansion of `PaperLib.ProbabilityTheory.erlangLossWeight`. -/
theorem erlangLossWeight_def {m : ℕ} (R : ℝ) (k : Fin (m + 1)) :
    erlangLossWeight R k = R ^ k.1 / (k.1.factorial : ℝ) := by rfl

/-- Evaluation of `PaperLib.ProbabilityTheory.erlangLossWeight`. -/
@[grind =] theorem erlangLossWeight_apply {m : ℕ} (R : ℝ) (k : Fin (m + 1)) :
    erlangLossWeight R k = R ^ k.1 / (k.1.factorial : ℝ) := by rfl

/-- Nonnegativity of `PaperLib.ProbabilityTheory.erlangLossWeight` for `0 ≤ R`. -/
theorem erlangLossWeight_nonneg {m : ℕ} {R : ℝ} (hR : 0 ≤ R) (k : Fin (m + 1)) :
    0 ≤ erlangLossWeight R k := div_nonneg (pow_nonneg hR k.1) (Nat.cast_nonneg _)

/-- Strict positivity of `PaperLib.ProbabilityTheory.erlangLossWeight` for `0 < R`. -/
theorem erlangLossWeight_pos {m : ℕ} {R : ℝ} (hR : 0 < R) (k : Fin (m + 1)) :
    0 < erlangLossWeight R k := div_pos (pow_pos hR k.1) (Nat.cast_pos.mpr k.1.factorial_pos)

/-- Normalization constant $\sum_{k=0}^m R^k / k!$ of the $M/M/m/m$ Erlang loss chain. -/
noncomputable def erlangLossNorm (m : ℕ) (R : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1), R ^ k / (k.factorial : ℝ)

/-- Definitional expansion of `PaperLib.ProbabilityTheory.erlangLossNorm`. -/
theorem erlangLossNorm_def (m : ℕ) (R : ℝ) :
    erlangLossNorm m R = ∑ k ∈ Finset.range (m + 1), R ^ k / (k.factorial : ℝ) := by rfl

/-- Evaluation of `PaperLib.ProbabilityTheory.erlangLossNorm`. -/
@[grind =] theorem erlangLossNorm_apply (m : ℕ) (R : ℝ) :
    erlangLossNorm m R = ∑ k ∈ Finset.range (m + 1), R ^ k / (k.factorial : ℝ) := by rfl

/-- Sum of `PaperLib.ProbabilityTheory.erlangLossWeight` over `Fin (m + 1)` equals
`erlangLossNorm`. -/
theorem erlangLossNorm_eq_sum_erlangLossWeight (m : ℕ) (R : ℝ) :
    erlangLossNorm m R = ∑ k : Fin (m + 1), erlangLossWeight R k := by
  simpa [erlangLossNorm_apply, erlangLossWeight_apply] using
    (Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ R ^ k / (k.factorial : ℝ)) (m + 1)).symm

/-- Lower bound `1 ≤ erlangLossNorm m R` for `0 ≤ R`. -/
theorem one_le_erlangLossNorm (m : ℕ) {R : ℝ} (hR : 0 ≤ R) : 1 ≤ erlangLossNorm m R :=
  one_le_sum_range_pow_div_factorial m hR

/-- Strict positivity `0 < erlangLossNorm m R` for `0 ≤ R`. -/
theorem erlangLossNorm_pos (m : ℕ) {R : ℝ} (hR : 0 ≤ R) : 0 < erlangLossNorm m R :=
  zero_lt_one.trans_le (one_le_erlangLossNorm m hR)

/-- Stationary Erlang-B product-form probability $\pi_m(k) = (R^k / k!) / \sum_{j=0}^m R^j / j!$
on `Fin (m + 1)`. -/
noncomputable def erlangLossDist (m : ℕ) (R : ℝ) (k : Fin (m + 1)) : ℝ :=
  erlangLossWeight R k / erlangLossNorm m R

/-- Definitional expansion of `PaperLib.ProbabilityTheory.erlangLossDist`. -/
theorem erlangLossDist_def (m : ℕ) (R : ℝ) (k : Fin (m + 1)) :
    erlangLossDist m R k = erlangLossWeight R k / erlangLossNorm m R := by rfl

/-- Evaluation of `PaperLib.ProbabilityTheory.erlangLossDist`. -/
@[grind =] theorem erlangLossDist_apply (m : ℕ) (R : ℝ) (k : Fin (m + 1)) :
    erlangLossDist m R k = erlangLossWeight R k / erlangLossNorm m R := by rfl

/-- The stationary probabilities `erlangLossDist m R` sum to `1` for `0 ≤ R`. -/
theorem sum_erlangLossDist (m : ℕ) {R : ℝ} (hR : 0 ≤ R) : ∑ k, erlangLossDist m R k = 1 := by
  simp_rw [erlangLossDist_apply, ← Finset.sum_div, ← erlangLossNorm_eq_sum_erlangLossWeight]
  exact div_self (erlangLossNorm_pos m hR).ne'

/-- Nonnegativity of `PaperLib.ProbabilityTheory.erlangLossDist` for `0 ≤ R`. -/
theorem erlangLossDist_nonneg (m : ℕ) {R : ℝ} (hR : 0 ≤ R) (k : Fin (m + 1)) :
    0 ≤ erlangLossDist m R k :=
  div_nonneg (erlangLossWeight_nonneg hR k) (erlangLossNorm_pos m hR).le

/-- Strict positivity of `PaperLib.ProbabilityTheory.erlangLossDist` for `0 < R`. -/
theorem erlangLossDist_pos (m : ℕ) {R : ℝ} (hR : 0 < R) (k : Fin (m + 1)) :
    0 < erlangLossDist m R k := div_pos (erlangLossWeight_pos hR k) (erlangLossNorm_pos m hR.le)

/-- The top-occupancy probability `erlangLossDist m R (Fin.last m)` equals `erlangB m R`. -/
theorem erlangLossDist_last_eq_erlangB (m : ℕ) (R : ℝ) :
    erlangLossDist m R (Fin.last m) = erlangB m R := by
  simp [erlangLossDist_apply, erlangLossWeight_apply, erlangLossNorm_apply, erlangB_apply]

/-- Infinitesimal generator matrix $Q$ of the finite-state $M/M/m/m$ Erlang loss system on
`Fin (m + 1)` with arrival rate $\lambda$ and per-server service rate $\mu$. -/
def erlangLossGen (m : ℕ) (lam μ : ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j ↦
    if i = j then -((if i.1 < m then lam else 0) + (i.1 : ℝ) * μ)
    else if j.1 = i.1 + 1 then lam else if i.1 = j.1 + 1 then (i.1 : ℝ) * μ else 0

/-- Definitional expansion of `PaperLib.ProbabilityTheory.erlangLossGen`. -/
theorem erlangLossGen_def (m : ℕ) (lam μ : ℝ) :
    erlangLossGen m lam μ = Matrix.of fun i j ↦
      if i = j then -((if i.1 < m then lam else 0) + (i.1 : ℝ) * μ)
      else if j.1 = i.1 + 1 then lam else if i.1 = j.1 + 1 then (i.1 : ℝ) * μ else 0 := by rfl

/-- Entrywise evaluation of `PaperLib.ProbabilityTheory.erlangLossGen`. -/
@[grind =] theorem erlangLossGen_apply (m : ℕ) (lam μ : ℝ) (i j : Fin (m + 1)) :
    erlangLossGen m lam μ i j =
      if i = j then -((if i.1 < m then lam else 0) + (i.1 : ℝ) * μ)
      else if j.1 = i.1 + 1 then lam else if i.1 = j.1 + 1 then (i.1 : ℝ) * μ else 0 := by rfl

private lemma erlangLossGen_eq_add (m : ℕ) (lam μ : ℝ) (i j : Fin (m + 1)) :
    erlangLossGen m lam μ i j =
      (if i = j then -((if i.1 < m then lam else 0) + (i.1 : ℝ) * μ) else 0) +
        (if j.1 = i.1 + 1 then lam else 0) + (if i.1 = j.1 + 1 then (i.1 : ℝ) * μ else 0) := by
  by_cases hij : i = j
  · subst hij; simp [erlangLossGen_apply]
  · by_cases hup : j.1 = i.1 + 1
    · simp only [erlangLossGen_apply, ite_eq_right hij, ite_eq_left hup,
        ite_eq_right (show i.1 ≠ j.1 + 1 by omega), zero_add, add_zero]
    · by_cases hdn : i.1 = j.1 + 1
      · simp only [erlangLossGen_apply, ite_eq_right hij, ite_eq_right hup, ite_eq_left hdn,
          zero_add]
      · simp [erlangLossGen_apply, hij, hup, hdn]

/-- Every row of `PaperLib.ProbabilityTheory.erlangLossGen` sums to `0`. -/
theorem sum_erlangLossGen_row (m : ℕ) (lam μ : ℝ) (i : Fin (m + 1)) :
    ∑ j : Fin (m + 1), erlangLossGen m lam μ i j = 0 := by
  simp_rw [erlangLossGen_eq_add, Finset.sum_add_distrib]
  have hdiag : ∑ j : Fin (m + 1),
      (if i = j then -((if i.1 < m then lam else 0) + (i.1 : ℝ) * μ) else 0) =
      -((if i.1 < m then lam else 0) + (i.1 : ℝ) * μ) := by simp
  have hbirth : ∑ j : Fin (m + 1), (if j.1 = i.1 + 1 then lam else 0) =
      if i.1 < m then lam else 0 := by
    by_cases hi : i.1 < m
    · rw [ite_eq_left hi, Finset.sum_eq_single ⟨i.1 + 1, Nat.succ_lt_succ hi⟩
        (fun j _ hne ↦ by simp [show j.1 ≠ i.1 + 1 from fun h ↦ hne (Fin.ext h)]) (by simp)]
      simp
    · rw [ite_eq_right hi]
      exact Finset.sum_eq_zero fun j _ ↦ by simp [show j.1 ≠ i.1 + 1 by omega]
  have hdeath : ∑ j : Fin (m + 1), (if i.1 = j.1 + 1 then (i.1 : ℝ) * μ else 0) =
      (i.1 : ℝ) * μ := by
    by_cases hi : 0 < i.1
    · let j₀ : Fin (m + 1) := ⟨i.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩
      rw [Finset.sum_eq_single j₀ (fun j _ h ↦ by
        simp [show i.1 ≠ j.1 + 1 from fun hval ↦ h (Fin.ext (by simp [j₀]; omega))]) (by simp)]
      simp [show i.1 = j₀.1 + 1 by simp [j₀]; omega]
    · have hi0 : i.1 = 0 := Nat.eq_zero_of_not_pos hi
      rw [hi0, Nat.cast_zero, zero_mul]; exact Finset.sum_eq_zero fun j _ ↦ by simp
  rw [hdiag, hbirth, hdeath]; ring

/-- For nonnegative arrival and service rates `0 ≤ lam` and `0 ≤ μ`, `erlangLossGen m lam μ` is
a finite-state Markov generator (`Matrix.IsMarkovGenerator`). -/
theorem isMarkovGenerator_erlangLossGen (m : ℕ) {lam μ : ℝ} (hlam : 0 ≤ lam) (hμ : 0 ≤ μ) :
    (erlangLossGen m lam μ).IsMarkovGenerator := by
  rw [Matrix.isMarkovGenerator_iff, Matrix.isMetzler_iff]
  refine ⟨fun i j hij ↦ ?_, sum_erlangLossGen_row m lam μ⟩
  rw [erlangLossGen_apply, ite_eq_right hij]
  split_ifs <;> [exact hlam; exact mul_nonneg (Nat.cast_nonneg _) hμ; exact le_rfl]

private lemma erlangLossWeight_step_balance (m : ℕ) (lam : ℝ) {μ : ℝ} (hμ : μ ≠ 0)
    {i j : Fin (m + 1)} (hup : j.1 = i.1 + 1) :
    erlangLossWeight (lam / μ) i * erlangLossGen m lam μ i j =
      erlangLossWeight (lam / μ) j * erlangLossGen m lam μ j i := by
  have hij : i ≠ j := fun h ↦ by omega
  have hif : (i.1.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr i.1.factorial_ne_zero
  have hj_fac : (j.1.factorial : ℝ) = ((i.1 + 1 : ℕ) : ℝ) * (i.1.factorial : ℝ) := by
    rw [hup, Nat.factorial_succ, Nat.cast_mul]
  have hi1 : ((i.1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  simp only [erlangLossWeight_apply, erlangLossGen_apply, ite_eq_right hij,
    ite_eq_right hij.symm, ite_eq_left hup, ite_eq_right (show i.1 ≠ j.1 + 1 by omega)]
  rw [hj_fac, hup, pow_succ]; field_simp [hμ, hi1, hif]

/-- Detailed balance for the stationary product-form distribution `erlangLossDist m (lam / μ)`
under `erlangLossGen m lam μ` (`μ ≠ 0`). -/
theorem erlangLossDist_detailed_balance (m : ℕ) (lam : ℝ) {μ : ℝ} (hμ : μ ≠ 0)
    (i j : Fin (m + 1)) :
    erlangLossDist m (lam / μ) i * erlangLossGen m lam μ i j =
      erlangLossDist m (lam / μ) j * erlangLossGen m lam μ j i := by
  have hwt : erlangLossWeight (lam / μ) i * erlangLossGen m lam μ i j =
      erlangLossWeight (lam / μ) j * erlangLossGen m lam μ j i := by
    by_cases hij : i = j
    · subst hij; rfl
    · by_cases hup : j.1 = i.1 + 1
      · exact erlangLossWeight_step_balance m lam hμ hup
      · by_cases hdn : i.1 = j.1 + 1
        · exact (erlangLossWeight_step_balance m lam hμ hdn).symm
        · simp only [erlangLossGen_apply, ite_eq_right hij, ite_eq_right (Ne.symm hij),
            ite_eq_right hup, ite_eq_right hdn, mul_zero]
  simp only [erlangLossDist_apply]; rw [div_mul_eq_mul_div, hwt, ← div_mul_eq_mul_div]

/-- The product-form distribution `erlangLossDist m (lam / μ)` is left-annihilated by
`erlangLossGen m lam μ` for `0 ≤ lam` and `0 < μ`. -/
theorem vecMul_erlangLossGen_eq_zero (m : ℕ) {lam μ : ℝ} (_hlam : 0 ≤ lam) (hμ : 0 < μ) :
    erlangLossDist m (lam / μ) ᵥ* erlangLossGen m lam μ = 0 := by
  ext j; simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
  calc ∑ i : Fin (m + 1), erlangLossDist m (lam / μ) i * erlangLossGen m lam μ i j
      = ∑ i : Fin (m + 1), erlangLossDist m (lam / μ) j * erlangLossGen m lam μ j i :=
          Finset.sum_congr rfl fun i _ ↦ erlangLossDist_detailed_balance m lam hμ.ne' i j
    _ = erlangLossDist m (lam / μ) j * ∑ i : Fin (m + 1), erlangLossGen m lam μ j i :=
          (Finset.mul_sum _ _ _).symm
    _ = 0 := by rw [sum_erlangLossGen_row, mul_zero]

/-- The Erlang-loss probability measure on `Fin (m + 1)` defined by `erlangLossDist m (lam / μ)`
is jump-invariant for `erlangLossGen m lam μ` (`0 ≤ lam`, `0 < μ`). -/
theorem isJumpInvariant_erlangLossMeasure (m : ℕ) {lam μ : ℝ} (hlam : 0 ≤ lam) (hμ : 0 < μ) :
    IsJumpInvariant
      (Measure.sum fun k : Fin (m + 1) ↦
        ENNReal.ofReal (erlangLossDist m (lam / μ) k) • Measure.dirac k)
      (erlangLossGen m lam μ) := by
  let ν : Measure (Fin (m + 1)) := Measure.sum fun k : Fin (m + 1) ↦
    ENNReal.ofReal (erlangLossDist m (lam / μ) k) • Measure.dirac k
  have hR : 0 ≤ lam / μ := div_nonneg hlam hμ.le
  have hprob : IsProbabilityMeasure ν := ⟨by
    rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ erlangLossDist_nonneg m hR k),
      sum_erlangLossDist m hR, ENNReal.ofReal_one]⟩
  have hreal (x : Fin (m + 1)) : ν.real {x} = erlangLossDist m (lam / μ) x := by
    rw [measureReal_def, Measure.sum_apply _ (measurableSet_singleton x), tsum_fintype,
      Finset.sum_eq_single x (fun k _ hkx ↦ by simp [Measure.dirac_apply', hkx]) (by simp)]
    simp only [Measure.dirac_apply_of_mem (Set.mem_singleton x), smul_apply, smul_eq_mul, mul_one,
      ENNReal.toReal_ofReal (erlangLossDist_nonneg m hR x)]
  refine isJumpInvariant_of_detailed_balance fun x y _ ↦ ?_
  rw [hreal x, hreal y]; exact erlangLossDist_detailed_balance m lam hμ.ne' x y

private lemma vecMul_erlangLossGen_apply (m : ℕ) (lam μ : ℝ) (π : Fin (m + 1) → ℝ)
    (j : Fin (m + 1)) :
    (π ᵥ* erlangLossGen m lam μ) j =
      (if 0 < j.1 then π ⟨j.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩ * lam else 0) -
        π j * ((if j.1 < m then lam else 0) + (j.1 : ℝ) * μ) +
        (if hj : j.1 < m then
          π ⟨j.1 + 1, Nat.succ_lt_succ hj⟩ * ((j.1 + 1 : ℕ) : ℝ) * μ else 0) := by
  rw [Matrix.vecMul, dotProduct]
  have hsplit : (∑ i : Fin (m + 1), π i * erlangLossGen m lam μ i j) =
      (∑ i : Fin (m + 1),
        π i * (if i = j then -((if i.1 < m then lam else 0) + (i.1 : ℝ) * μ) else 0)) +
        (∑ i : Fin (m + 1), π i * (if j.1 = i.1 + 1 then lam else 0)) +
        (∑ i : Fin (m + 1), π i * (if i.1 = j.1 + 1 then (i.1 : ℝ) * μ else 0)) := by
    simp_rw [erlangLossGen_eq_add, mul_add, Finset.sum_add_distrib]
  have ht1 : (∑ i : Fin (m + 1),
      π i * (if i = j then -((if i.1 < m then lam else 0) + (i.1 : ℝ) * μ) else 0)) =
      -(π j * ((if j.1 < m then lam else 0) + (j.1 : ℝ) * μ)) := by
    rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp only [ite_eq_right hij, mul_zero]) (by simp)]
    simp only [↓reduceIte]; ring
  have ht2 : (∑ i : Fin (m + 1), π i * (if j.1 = i.1 + 1 then lam else 0)) =
      if 0 < j.1 then π ⟨j.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩ * lam else 0 := by
    by_cases hj : 0 < j.1
    · rw [ite_eq_left hj]
      let i₀ : Fin (m + 1) := ⟨j.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩
      rw [Finset.sum_eq_single i₀ (fun i _ h ↦ by
        simp only [ite_eq_right (show j.1 ≠ i.1 + 1 from fun hval ↦
          h (Fin.ext (by simp [i₀]; omega))), mul_zero]) (by simp)]
      simp only [ite_eq_left (show j.1 = i₀.1 + 1 by simp [i₀]; omega)]; rfl
    · rw [ite_eq_right hj]; exact Finset.sum_eq_zero fun i _ ↦ by
        simp only [ite_eq_right (show j.1 ≠ i.1 + 1 by omega), mul_zero]
  have ht3 : (∑ i : Fin (m + 1), π i * (if i.1 = j.1 + 1 then (i.1 : ℝ) * μ else 0)) =
      if hj : j.1 < m then
        π ⟨j.1 + 1, Nat.succ_lt_succ hj⟩ * ((j.1 + 1 : ℕ) : ℝ) * μ else 0 := by
    by_cases hj : j.1 < m
    · rw [dite_eq_left hj]
      let i₀ : Fin (m + 1) := ⟨j.1 + 1, Nat.succ_lt_succ hj⟩
      rw [Finset.sum_eq_single i₀ (fun i _ hne ↦ by
        simp only [ite_eq_right (show i.1 ≠ j.1 + 1 from fun h ↦ hne (Fin.ext h)), mul_zero])
        (by simp)]
      have hi₀ : i₀.1 = j.1 + 1 := rfl; rw [ite_eq_left hi₀, hi₀, mul_assoc]
    · rw [dite_eq_right hj]; exact Finset.sum_eq_zero fun i _ ↦ by
        simp only [ite_eq_right (show i.1 ≠ j.1 + 1 by omega), mul_zero]
  rw [hsplit, ht1, ht2, ht3]; ring

/-- Uniqueness of the stationary distribution of `erlangLossGen m lam μ` for `0 < lam` and
`0 < μ`: any normalized left-annihilated vector `π` equals `erlangLossDist m (lam / μ)`. -/
theorem eq_erlangLossDist_of_vecMul_eq_zero {m : ℕ} {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 < μ)
    {π : Fin (m + 1) → ℝ} (hπQ : π ᵥ* erlangLossGen m lam μ = 0) (hsum : ∑ k, π k = 1) :
    π = erlangLossDist m (lam / μ) := by
  have hrec : ∀ k : ℕ, (hk : k < m + 1) →
      π ⟨k, hk⟩ = ((lam / μ) ^ k / (k.factorial : ℝ)) * π 0 := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk; rcases k with _ | k
      · change π 0 = ((lam / μ) ^ 0 / ((0 : ℕ).factorial : ℝ)) * π 0; simp
      · rcases k with _ | k
        · have h0 := congr_fun hπQ 0
          have hm0 : 0 < m := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 0) (Nat.le_of_lt_succ hk)
          rw [Pi.zero_apply, vecMul_erlangLossGen_apply] at h0
          have h0' : -(π 0 * lam) + π ⟨1, hk⟩ * μ = 0 := by simpa [hm0] using h0
          have h1 : π ⟨1, hk⟩ = (lam / μ) * π 0 := by field_simp [hμ.ne']; linarith
          simpa using h1
        · have hk1 : k + 1 < m + 1 := by omega
          have hk0 : k < m + 1 := by omega
          have hk1m : k + 1 < m := by omega
          have hj := congr_fun hπQ ⟨k + 1, hk1⟩
          rw [Pi.zero_apply, vecMul_erlangLossGen_apply] at hj
          simp only [ite_eq_left (Nat.succ_pos k), dite_eq_left hk1m,
            ite_eq_left hk1m, Nat.add_sub_cancel] at hj
          have ih0 := ih k (by omega) hk0; have ih1 := ih (k + 1) (by omega) hk1
          have hbal_prev : π ⟨k, hk0⟩ * lam = π ⟨k + 1, hk1⟩ * ((k + 1 : ℕ) : ℝ) * μ := by
            rw [ih0, ih1, pow_succ, Nat.factorial_succ, Nat.cast_mul]; simp only [div_pow]
            field_simp [hμ.ne', Nat.cast_ne_zero.mpr k.factorial_ne_zero,
              show ((k + 1 : ℕ) : ℝ) ≠ 0 by positivity]
          have hdiv : π ⟨k + 2, hk⟩ = (lam / (((k + 2 : ℕ) : ℝ) * μ)) * π ⟨k + 1, hk1⟩ := by
            have hj' : π ⟨k, hk0⟩ * lam - π ⟨k + 1, hk1⟩ * (lam + ((k + 1 : ℕ) : ℝ) * μ) +
                π ⟨k + 2, hk⟩ * ((k + 2 : ℕ) : ℝ) * μ = 0 := by convert hj using 2
            field_simp [show (((k + 2 : ℕ) : ℝ) * μ) ≠ 0 by positivity]; linarith [hbal_prev, hj']
          have hk2f : ((k + 2).factorial : ℝ) = ((k + 2 : ℕ) : ℝ) * ((k + 1).factorial : ℝ) := by
            rw [Nat.factorial_succ, Nat.cast_mul]
          rw [hdiv, ih1, pow_succ, hk2f]; simp only [div_pow]
          field_simp [hμ.ne', Nat.cast_ne_zero.mpr (k + 1).factorial_ne_zero,
            show ((k + 2 : ℕ) : ℝ) ≠ 0 by positivity]; ring
  have hwt : ∀ k : Fin (m + 1), π k = erlangLossWeight (lam / μ) k * π 0 := fun k ↦ by
    simpa [erlangLossWeight_apply] using hrec k.1 k.2
  have hnorm : erlangLossNorm m (lam / μ) * π 0 = 1 := by
    rw [erlangLossNorm_eq_sum_erlangLossWeight, Finset.sum_mul]; simpa only [← hwt] using hsum
  have hπ0 : π 0 = (erlangLossNorm m (lam / μ))⁻¹ := eq_inv_of_mul_eq_one_right (by linarith)
  ext k; simp only [hwt k, hπ0, erlangLossDist_apply, div_eq_mul_inv]

end ErlangLossChain

end PaperLib.ProbabilityTheory

/-! ### 3. Laplace-Stieltjes transform and FTC-Fubini integration by parts on `[0, ∞)` -/

namespace PaperLib.MeasureTheory.Measure

section LaplaceStieltjes

private lemma ae_nonneg_of_measure_Iio_eq_zero {μ : Measure ℝ} (hμ0 : μ (Set.Iio 0) = 0) :
    ∀ᵐ x ∂μ, 0 ≤ x := by
  rw [ae_iff, show {a : ℝ | ¬ 0 ≤ a} = Set.Iio 0 from by ext; simp, hμ0]

/-- Laplace-Stieltjes transform $\mathcal{L}_\mu(s) = \int_{\mathbb{R}} e^{-s x}\,\mu(\mathrm{d}x)$
of a real measure $\mu$ at parameter $s \in \mathbb{R}$. -/
noncomputable def laplaceStieltjes (μ : Measure ℝ) (s : ℝ) : ℝ := ∫ x, Real.exp (-s * x) ∂μ

/-- Definitional expansion of `PaperLib.MeasureTheory.Measure.laplaceStieltjes`. -/
theorem laplaceStieltjes_def (μ : Measure ℝ) (s : ℝ) :
    laplaceStieltjes μ s = ∫ x, Real.exp (-s * x) ∂μ := by rfl

/-- Evaluation of `PaperLib.MeasureTheory.Measure.laplaceStieltjes`. -/
@[grind =] theorem laplaceStieltjes_apply (μ : Measure ℝ) (s : ℝ) :
    laplaceStieltjes μ s = ∫ x, Real.exp (-s * x) ∂μ := by rfl

/-- Nonnegativity of `PaperLib.MeasureTheory.Measure.laplaceStieltjes` for every measure `μ`
and `s : ℝ`. -/
theorem laplaceStieltjes_nonneg (μ : Measure ℝ) (s : ℝ) : 0 ≤ laplaceStieltjes μ s :=
  integral_nonneg fun x ↦ (Real.exp_pos (-s * x)).le

/-- Integrability of $x \mapsto e^{-s x}$ for $s \ge 0$ under a finite measure concentrated on
$[0, \infty)$. -/
theorem integrable_exp_neg_mul_of_measure_Iio_eq_zero (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hμ0 : μ (Set.Iio 0) = 0) {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun x : ℝ ↦ Real.exp (-s * x)) μ := by
  refine Integrable.of_bound (by fun_prop) 1 ?_
  filter_upwards [ae_nonneg_of_measure_Iio_eq_zero hμ0] with x hx
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) hx

/-- Strict positivity of `laplaceStieltjes` for a probability measure concentrated on `[0, ∞)`
and `0 ≤ s`. -/
theorem laplaceStieltjes_pos (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ0 : μ (Set.Iio 0) = 0) {s : ℝ} (hs : 0 ≤ s) : 0 < laplaceStieltjes μ s := by
  rw [laplaceStieltjes_apply, integral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun x ↦ (Real.exp_pos (-s * x)).le)
    (integrable_exp_neg_mul_of_measure_Iio_eq_zero μ hμ0 hs)]
  have hsup : Function.support (fun x : ℝ ↦ Real.exp (-s * x)) = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ (Real.exp_pos (-s * x)).ne'
  rw [hsup, measure_univ]; exact zero_lt_one

/-- Upper bound `laplaceStieltjes μ s ≤ 1` for a probability measure concentrated on `[0, ∞)`
and `0 ≤ s`. -/
theorem laplaceStieltjes_le_one (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ0 : μ (Set.Iio 0) = 0) {s : ℝ} (hs : 0 ≤ s) : laplaceStieltjes μ s ≤ 1 := by
  have hint := integrable_exp_neg_mul_of_measure_Iio_eq_zero μ hμ0 hs
  have hae : ∀ᵐ x ∂μ, Real.exp (-s * x) ≤ (1 : ℝ) :=
    (ae_nonneg_of_measure_Iio_eq_zero hμ0).mono fun _ hx ↦
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) hx)
  calc laplaceStieltjes μ s = ∫ x, Real.exp (-s * x) ∂μ := rfl
    _ ≤ ∫ _ : ℝ, (1 : ℝ) ∂μ := integral_mono_ae hint (integrable_const 1) hae
    _ = 1 := by simp

/-- For a probability measure concentrated on `[0, ∞)` not equal to `δ₀` (`μ {0} < 1`),
`laplaceStieltjes μ s < 1` whenever `0 < s`. -/
theorem laplaceStieltjes_lt_one_of_pos (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ0 : μ (Set.Iio 0) = 0) {s : ℝ} (hs : 0 < s) (h0 : μ {0} < 1) :
    laplaceStieltjes μ s < 1 := by
  have hint := integrable_exp_neg_mul_of_measure_Iio_eq_zero μ hμ0 hs.le
  have hle : ∀ᵐ x ∂μ, 0 ≤ 1 - Real.exp (-s * x) :=
    (ae_nonneg_of_measure_Iio_eq_zero hμ0).mono fun _ hx ↦ sub_nonneg.mpr
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.le) hx))
  have hpos_Ioi : μ (Set.Ioi 0) ≠ 0 := fun hz ↦ by
    have hIic : μ (Set.Iic 0) = 1 := by
      simp [← Set.compl_Ioi, measure_compl measurableSet_Ioi (measure_ne_top μ _), hz]
    have hle1 : μ (Set.Iic 0) ≤ μ (Set.Iio 0) + μ {0} := by
      rw [← Set.Iio_union_right]; exact measure_union_le _ _
    rw [hIic, hμ0, zero_add] at hle1; exact not_lt_of_ge hle1 h0
  have hdiff : 0 < ∫ x, (1 - Real.exp (-s * x)) ∂μ := by
    rw [integral_pos_iff_support_of_nonneg_ae hle ((integrable_const 1).sub hint)]
    refine pos_iff_ne_zero.mpr fun hsupp ↦ hpos_Ioi ?_
    refine measure_mono_null (fun x (hx : 0 < x) ↦ ?_) hsupp
    simp only [Function.mem_support, ne_eq, sub_eq_zero]
    exact (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hs) hx)).ne'
  rw [integral_sub (integrable_const 1) hint, integral_const, probReal_univ, one_smul] at hdiff
  rw [laplaceStieltjes_apply]; linarith

/-- Laplace-Stieltjes transform of the exponential distribution `expMeasure r` (`0 < r`, `0 ≤ s`):
`laplaceStieltjes (expMeasure r) s = r / (r + s)`. -/
theorem laplaceStieltjes_expMeasure {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) :
    laplaceStieltjes (expMeasure r) s = r / (r + s) := by
  have hmgf := TauCeti.Probability.mgf_id_expMeasure hr (t := -s) (by linarith)
  rw [mgf] at hmgf
  simpa only [laplaceStieltjes_apply, id_eq, sub_neg_eq_add] using hmgf

/-- Laplace-Stieltjes transform of a Dirac measure:
`laplaceStieltjes (Measure.dirac a) s = Real.exp (-s * a)`. -/
theorem laplaceStieltjes_dirac (a s : ℝ) :
    laplaceStieltjes (Measure.dirac a) s = Real.exp (-s * a) := by
  rw [laplaceStieltjes_apply, integral_dirac' _ a (by fun_prop)]

/-- Scaling property under division by `c : ℝ`:
`laplaceStieltjes (μ.map (· / c)) s = laplaceStieltjes μ (s / c)`. -/
theorem laplaceStieltjes_map_div (μ : Measure ℝ) (c s : ℝ) :
    laplaceStieltjes (μ.map (· / c)) s = laplaceStieltjes μ (s / c) := by
  rw [laplaceStieltjes_apply,
    integral_map (by fun_prop : Measurable (fun x : ℝ ↦ x / c)).aemeasurable (by fun_prop),
    laplaceStieltjes_apply]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only; rw [show -s * (x / c) = -(s / c) * x by ring]

/-- Pushing forward a measure concentrated on `[0, ∞)` by `(· / c)` (`0 < c`) preserves
concentration on `[0, ∞)`. -/
theorem map_div_measure_Iio_eq_zero (μ : Measure ℝ) (hμ0 : μ (Set.Iio 0) = 0) {c : ℝ}
    (hc : 0 < c) : (μ.map (· / c)) (Set.Iio 0) = 0 := by
  rw [Measure.map_apply (by fun_prop : Measurable (fun x : ℝ ↦ x / c)) measurableSet_Iio]
  have hpre : (fun x : ℝ ↦ x / c) ⁻¹' Set.Iio (0 : ℝ) = Set.Iio 0 := by
    ext x; simp [div_lt_iff₀ hc]
  rw [hpre, hμ0]

private lemma integrable_Iio_indicator_Ioi {g : ℝ → ℝ} {y : ℝ}
    (hg : IntegrableOn g (Set.Ioc 0 y) volume) :
    Integrable ((Set.Iio y).indicator g) (volume.restrict (Set.Ioi 0)) := by
  rw [integrable_indicator_iff measurableSet_Iio]
  change IntegrableOn g (Set.Iio y) (volume.restrict (Set.Ioi 0))
  rw [IntegrableOn, Measure.restrict_restrict measurableSet_Iio, Set.Iio_inter_Ioi]
  exact hg.mono_set Set.Ioo_subset_Ioc_self

/-- **Fubini–FTC integration by parts on `[0, ∞)`**: for any probability measure `μ` supported on
`[0, ∞)` with finite mean (`Integrable id μ`) and any function `f` differentiable on `[0, ∞)` with
bounded derivative `f'` on `[0, ∞)`,
$$\int_{[0, \infty)} f(y)\,\mu(\mathrm{d}y) - f(0)
  = \int_0^\infty f'(x)\,\mu((x, \infty))\,\mathrm{d}x.$$ -/
theorem integral_sub_eval_zero_eq_setIntegral_Ioi_deriv_mul_measureReal_Ioi
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ0 : μ (Set.Iio 0) = 0)
    (hint_id : Integrable id μ) (f f' : ℝ → ℝ)
    (hbdd : ∃ C : ℝ, ∀ x : ℝ, 0 ≤ x → |f' x| ≤ C)
    (hderiv : ∀ x : ℝ, 0 ≤ x → HasDerivAt f (f' x) x) :
    (∫ y, f y ∂μ) - f 0 = ∫ x in Set.Ioi (0 : ℝ), f' x * μ.real (Set.Ioi x) := by
  obtain ⟨C, hC⟩ := hbdd
  let ν : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let H : ℝ × ℝ → ℝ := fun p ↦ if p.1 < p.2 then f' p.1 else 0
  have hae_nonneg : ∀ᵐ y ∂μ, 0 ≤ y := ae_nonneg_of_measure_Iio_eq_zero hμ0
  have hderiv_eq : Set.EqOn f' (deriv f) (Set.Ioi (0 : ℝ)) := fun x hx ↦
    (hderiv x hx.le).deriv.symm
  have hH_meas : AEStronglyMeasurable H (ν.prod μ) := by
    let H₀ : ℝ × ℝ → ℝ := fun p ↦ if p.1 < p.2 then deriv f p.1 else 0
    have hH₀_meas : Measurable H₀ := Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
      ((measurable_deriv f).comp measurable_fst) measurable_const
    have hprod_ae : ∀ᵐ p ∂(ν.prod μ), p.1 ∈ Set.Ioi (0 : ℝ) := by
      rw [ae_iff, show {p : ℝ × ℝ | p.1 ∉ Set.Ioi (0 : ℝ)} = (Set.Ioi (0 : ℝ))ᶜ ×ˢ Set.univ by
        ext p; simp, Measure.prod_prod, Measure.restrict_apply measurableSet_Ioi.compl,
        Set.compl_inter_self, measure_empty, zero_mul]
    exact hH₀_meas.aestronglyMeasurable.congr <| hprod_ae.mono fun p hp ↦ by
      by_cases hlt : p.1 < p.2 <;> simp [H₀, H, hlt, hderiv_eq hp]
  have hf'_int_Ioc : ∀ y : ℝ, 0 ≤ y → IntervalIntegrable f' volume 0 y := fun y hy ↦ by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hy]
    exact Integrable.of_bound ((measurable_deriv f).aestronglyMeasurable.congr
      ((ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ (hderiv_eq hx.1).symm)) C
      ((ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ by
        rw [Real.norm_eq_abs]; exact hC x hx.1.le)
  have hH_slice_eq : ∀ y : ℝ, (fun x ↦ H (x, y)) = (Set.Iio y).indicator f' := fun y ↦ by
    ext x; by_cases hxy : x < y <;> simp [H, hxy]
  have hH_int_of_nonneg : ∀ y : ℝ, 0 ≤ y → Integrable (fun x ↦ H (x, y)) ν := fun y hy ↦
    hH_slice_eq y ▸ integrable_Iio_indicator_Ioi
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hy).mp (hf'_int_Ioc y hy))
  have hH_slice_val : ∀ y : ℝ, 0 ≤ y → ∫ x, H (x, y) ∂ν = f y - f 0 := fun y hy ↦ by
    rw [hH_slice_eq y, setIntegral_indicator measurableSet_Iio, Set.Ioi_inter_Iio,
      setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hy]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx ↦ hderiv x (Set.uIcc_of_le hy ▸ hx).1) (hf'_int_Ioc y hy)
  have hH_norm_le : ∀ y : ℝ, 0 ≤ y → ∫ x, ‖H (x, y)‖ ∂ν ≤ C * y := fun y hy ↦ by
    have hbound_int := integrable_Iio_indicator_Ioi (g := fun _ : ℝ ↦ C) (y := y)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    have hae_le : ∀ᵐ x ∂ν, ‖H (x, y)‖ ≤ (Set.Iio y).indicator (fun _ : ℝ ↦ C) x :=
      (ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ by
        by_cases hxy : x < y <;> simp [H, hxy, Real.norm_eq_abs, hC x hx.le]
    calc ∫ x, ‖H (x, y)‖ ∂ν ≤ ∫ x, (Set.Iio y).indicator (fun _ : ℝ ↦ C) x ∂ν :=
          integral_mono_ae (hH_int_of_nonneg y hy).norm hbound_int hae_le
      _ = ∫ _ in Set.Ioc (0 : ℝ) y, C := by
          rw [setIntegral_indicator measurableSet_Iio, Set.Ioi_inter_Iio,
            setIntegral_congr_set Ioo_ae_eq_Ioc]
      _ = C * y := by simp [Real.volume_real_Ioc_of_le hy, mul_comm]
  have hH_int : Integrable H (ν.prod μ) := by
    rw [integrable_prod_iff' hH_meas]
    refine ⟨hae_nonneg.mono hH_int_of_nonneg, Integrable.mono' (hint_id.const_mul C)
      hH_meas.norm.prod_swap.integral_prod_right' ?_⟩
    filter_upwards [hae_nonneg] with y hy
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]; exact hH_norm_le y hy
  have hfub := (integral_prod_symm H hH_int).symm.trans (integral_prod H hH_int)
  have hlhs : ∫ y, (∫ x, H (x, y) ∂ν) ∂μ = (∫ y, f y ∂μ) - f 0 := by
    have hint_f : Integrable f μ :=
      ((hH_int.integral_prod_right.congr (hae_nonneg.mono hH_slice_val)).add
        (integrable_const (f 0))).congr (ae_of_all _ fun y ↦ by dsimp; ring)
    calc ∫ y, (∫ x, H (x, y) ∂ν) ∂μ = ∫ y, (f y - f 0) ∂μ :=
          integral_congr_ae (hae_nonneg.mono hH_slice_val)
      _ = (∫ y, f y ∂μ) - f 0 := by
          rw [integral_sub hint_f (integrable_const (f 0)), integral_const, probReal_univ, one_smul]
  have hrhs : ∫ x, (∫ y, H (x, y) ∂μ) ∂ν =
      ∫ x in Set.Ioi (0 : ℝ), f' x * μ.real (Set.Ioi x) := by
    refine integral_congr_ae (ae_of_all ν fun x ↦ ?_); dsimp only
    have hslice : (fun y ↦ H (x, y)) = (Set.Ioi x).indicator (fun _ ↦ f' x) := by
      ext y; by_cases hxy : x < y <;> simp [H, hxy]
    rw [hslice, integral_indicator_const _ measurableSet_Ioi, smul_eq_mul, mul_comm]
  exact (hlhs.symm.trans hfub).trans hrhs

/-- Specialization of Fubini–FTC integration by parts to `laplaceStieltjes`:
$1 - \mathcal{L}_\mu(s) = s \int_0^\infty e^{-s x}\,\mu((x, \infty))\,\mathrm{d}x$ for $s \ge 0$. -/
theorem one_sub_laplaceStieltjes_eq_mul_integral_Ioi (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ0 : μ (Set.Iio 0) = 0) (hint_id : Integrable id μ) {s : ℝ} (hs : 0 ≤ s) :
    1 - laplaceStieltjes μ s =
      s * ∫ x in Set.Ioi (0 : ℝ), Real.exp (-s * x) * μ.real (Set.Ioi x) := by
  have hibp := integral_sub_eval_zero_eq_setIntegral_Ioi_deriv_mul_measureReal_Ioi
    μ hμ0 hint_id (fun t ↦ Real.exp (-s * t)) (fun t ↦ -s * Real.exp (-s * t))
    ⟨s, fun x hx ↦ by
      rw [abs_mul, abs_neg, abs_of_nonneg hs, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right hs
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) hx))⟩
    fun x _ ↦ by simpa [mul_comm] using ((hasDerivAt_id x).const_mul (-s)).exp
  simp only [mul_zero, Real.exp_zero, ← laplaceStieltjes_apply] at hibp
  have hpull : ∫ x in Set.Ioi (0 : ℝ), (-s * Real.exp (-s * x)) * μ.real (Set.Ioi x) =
      (-s) * ∫ x in Set.Ioi (0 : ℝ), Real.exp (-s * x) * μ.real (Set.Ioi x) := by
    simp_rw [mul_assoc, integral_const_mul]
  rw [hpull] at hibp; linarith

/-- Specialization of Fubini–FTC integration by parts to the identity map (`f(x) = x`):
$\mathbb{E}[\mu] = \int_0^\infty \mu((x, \infty))\,\mathrm{d}x$. -/
theorem integral_id_eq_setIntegral_Ioi_measureReal_Ioi (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ0 : μ (Set.Iio 0) = 0) (hint_id : Integrable id μ) :
    ∫ y, y ∂μ = ∫ x in Set.Ioi (0 : ℝ), μ.real (Set.Ioi x) := by
  simpa using integral_sub_eval_zero_eq_setIntegral_Ioi_deriv_mul_measureReal_Ioi
    μ hμ0 hint_id id (fun _ ↦ 1) ⟨1, fun _ _ ↦ by norm_num⟩ (fun x _ ↦ hasDerivAt_id x)

end LaplaceStieltjes

end PaperLib.MeasureTheory.Measure

/-! ### 4. Concrete numerical and sharpness witnesses -/

namespace PaperLib.ProbabilityTheory

section ErlangWitnesses

/-- Concrete Erlang-B witness at `m = 2, R = 1`: `erlangB 2 1 = 1 / 5`. -/
theorem erlangB_two_one : erlangB 2 1 = 1 / 5 := by
  simp only [erlangB_apply, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; norm_num

/-- Concrete Erlang-C witness at `m = 2, R = 1 / 2`: `erlangC 2 (1 / 2) = 1 / 3`. -/
theorem erlangC_two_half : erlangC 2 (1 / 2) = 1 / 3 := by
  simp only [erlangC_apply, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; norm_num

/-- Concrete Erlang-C witness at `m = 2, R = 1`: `erlangC 2 1 = 1` despite `(1 - R)` vanishing
in the un-cleared formula. -/
theorem erlangC_two_one : erlangC 2 1 = 1 := erlangC_one (by decide)

/-- Non-vacuity and invariance witness for `m = 2, lam = 1, μ = 1` (`R = 1`):
`erlangLossGen 2 1 1` is a nonzero Markov generator on `Fin 3`, its stationary distribution
`erlangLossDist 2 1` sums to `1` with blocking `erlangLossDist 2 1 2 = 1 / 5`, left-annihilates
`erlangLossGen 2 1 1`, and yields a jump-invariant probability measure. -/
theorem isJumpInvariant_erlangLossMeasure_two :
    (erlangLossGen 2 1 1).IsMarkovGenerator ∧ erlangLossGen 2 1 1 ≠ 0 ∧
      erlangLossDist 2 1 (Fin.last 2) = 1 / 5 ∧
      erlangLossDist 2 1 ᵥ* erlangLossGen 2 1 1 = 0 ∧
      IsJumpInvariant
        (Measure.sum fun k : Fin 3 ↦
          ENNReal.ofReal (erlangLossDist 2 (1 / 1) k) • Measure.dirac k)
        (erlangLossGen 2 1 1) := by
  refine ⟨isMarkovGenerator_erlangLossGen 2 zero_le_one zero_le_one, ?_, ?_, ?_,
    isJumpInvariant_erlangLossMeasure 2 zero_le_one zero_lt_one⟩
  · intro h; have h01 := congr_fun (congr_fun h 0) 1; norm_num [erlangLossGen_apply] at h01
  · rw [erlangLossDist_last_eq_erlangB, erlangB_two_one]
  · simpa using vecMul_erlangLossGen_eq_zero 2 zero_le_one zero_lt_one

/-- Sharpness witness (negative arrival rate): for any `1 ≤ m` and `lam < 0`,
`erlangLossGen m lam μ` fails `Matrix.IsMarkovGenerator`. -/
theorem not_isMarkovGenerator_erlangLossGen_of_neg_arrival {m : ℕ} (hm : 1 ≤ m)
    {lam : ℝ} (hlam : lam < 0) (μ : ℝ) : ¬ (erlangLossGen m lam μ).IsMarkovGenerator := by
  intro hgen
  let j : Fin (m + 1) := ⟨1, Nat.succ_lt_succ hm⟩
  have hij : (0 : Fin (m + 1)) ≠ j := fun h ↦ by
    have := congr_arg Fin.val h; simp [j] at this
  have hoff := hgen.offDiag hij
  have hj1 : j.1 = (0 : Fin (m + 1)).1 + 1 := rfl
  simp only [erlangLossGen_apply, ite_eq_right hij, ite_eq_left hj1] at hoff; linarith

/-- Concrete negative witness: `erlangLossGen 2 (-1) 1` is not a Markov generator. -/
theorem not_isMarkovGenerator_erlangLossGen_neg_lam :
    ¬ (erlangLossGen 2 (-1) 1).IsMarkovGenerator :=
  not_isMarkovGenerator_erlangLossGen_of_neg_arrival (by decide) (by norm_num) 1

/-- Sharpness witness (negative service rate): for any `1 ≤ m` and `μ < 0`,
`erlangLossGen m lam μ` fails `Matrix.IsMarkovGenerator`. -/
theorem not_isMarkovGenerator_erlangLossGen_of_neg_service {m : ℕ} (hm : 1 ≤ m)
    (lam : ℝ) {μ : ℝ} (hμ : μ < 0) : ¬ (erlangLossGen m lam μ).IsMarkovGenerator := by
  intro hgen
  let i : Fin (m + 1) := ⟨1, Nat.succ_lt_succ hm⟩
  have hij : i ≠ 0 := fun h ↦ by
    have := congr_arg Fin.val h; simp [i] at this
  have hoff := hgen.offDiag hij
  have hup : (0 : Fin (m + 1)).1 ≠ i.1 + 1 := by simp [i]
  have hdn : i.1 = (0 : Fin (m + 1)).1 + 1 := rfl
  simp only [erlangLossGen_apply, ite_eq_right hij, ite_eq_right hup, ite_eq_left hdn,
    Nat.cast_one, one_mul, i] at hoff; linarith

end ErlangWitnesses

end PaperLib.ProbabilityTheory
