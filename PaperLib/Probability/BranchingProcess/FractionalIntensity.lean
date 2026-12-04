module

public import PaperLib.Probability.BranchingProcess.ContinuousTime
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import PaperLib.Analysis.SpecialFunctions.GaussHypergeomSum
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Heavy-Tailed Critical Branching Intensity Sequences

This module constructs explicit heavy-tailed critical transformation intensity families on `ℕ`
(`ProbabilityTheory.IsCriticalBranchingIntensity`, `\label{sec:bp-ct-fractional-intensity}`):

1. **Fractional-binomial intensity sequence**:
   `ProbabilityTheory.fractionalBinomialIntensity` gives the exact Taylor coefficients of
   $f_{\nu, a_0}(s) = a_0 (1 - s)^{1 + \nu}$ ($0 < \nu < 1$, $0 < a_0$) on $[0, 1]$, satisfying
   $a_0 > 0$, $a_j > 0$ for all $j \ge 2$, $a_0 < -a_1 = a_0(1 + \nu)$, $\sum_{j=0}^\infty a_j = 0$,
   and criticality $\sum_{j=0}^\infty j a_j = 0$.
2. **Two-term fractional intensity sequence**:
   `ProbabilityTheory.twoTermFractionalIntensity` gives the two-scale superposition
   $f(s) = c_1 (1 - s)^{1 + \nu} + c_2 (1 - s)^{1 + 2\nu}$ ($0 < \nu < 1/2$, $c_1, c_2 > 0$),
   yielding a critical branching intensity with nontrivial slow-variation remainder.

## Main declarations

- `ProbabilityTheory.fractionalBinomialIntensity`: Taylor coefficients of $a_0 (1 - s)^{1 + \nu}$
  for $0 < \nu < 1$ and $0 < a_0$.
- `ProbabilityTheory.isCriticalBranchingIntensity_fractionalBinomialIntensity`,
  `ProbabilityTheory.infinitesimalPGF_fractionalBinomialIntensity`: criticality and closed-form
  infinitesimal generating function for `fractionalBinomialIntensity`.
- `ProbabilityTheory.twoTermFractionalIntensity`,
  `ProbabilityTheory.isCriticalBranchingIntensity_twoTermFractionalIntensity`,
  `ProbabilityTheory.infinitesimalPGF_twoTermFractionalIntensity`: two-term fractional critical
  intensity sequence and closed-form infinitesimal generating function.
-/

public section

noncomputable section

open Filter Finset Set
open scoped Nat Topology

namespace ProbabilityTheory

/-! ### 1. Fractional-binomial critical intensity family -/

section FractionalBinomial

/-- Transformation intensity sequence corresponding to $f_{\nu, a_0}(s) = a_0 (1 - s)^{1 + \nu}$
for $\nu \in (0, 1)$ and $a_0 > 0$:
$a_0$ at $j = 0$, $-a_0(1 + \nu)$ at $j = 1$, and
$a_0 (1 + \nu)\nu \prod_{m=0}^{j-3} (m + 1 - \nu) / j!$ for $j \ge 2$. -/
@[expose]
def fractionalBinomialIntensity (ν a₀ : ℝ) : ℕ → ℝ
  | 0 => a₀
  | 1 => -a₀ * (1 + ν)
  | j => a₀ * (1 + ν) * ν *
      (∏ m ∈ Finset.range (j - 2), ((m + 1 : ℝ) - ν)) / (j.factorial : ℝ)

/-- Definitional unfolding of `ProbabilityTheory.fractionalBinomialIntensity`. -/
theorem fractionalBinomialIntensity_def (ν a₀ : ℝ) :
    fractionalBinomialIntensity ν a₀ = fun
      | 0 => a₀
      | 1 => -a₀ * (1 + ν)
      | j => a₀ * (1 + ν) * ν *
          (∏ m ∈ Finset.range (j - 2), ((m + 1 : ℝ) - ν)) / (j.factorial : ℝ) := rfl

/-- Value of `ProbabilityTheory.fractionalBinomialIntensity` at $j = 0$. -/
@[simp, grind =]
theorem fractionalBinomialIntensity_zero (ν a₀ : ℝ) :
    fractionalBinomialIntensity ν a₀ 0 = a₀ := rfl

/-- Value of `ProbabilityTheory.fractionalBinomialIntensity` at $j = 1$. -/
@[simp, grind =]
theorem fractionalBinomialIntensity_one (ν a₀ : ℝ) :
    fractionalBinomialIntensity ν a₀ 1 = -a₀ * (1 + ν) := rfl

/-- Value of `ProbabilityTheory.fractionalBinomialIntensity` at $j = m + 2$. -/
@[simp, grind =]
theorem fractionalBinomialIntensity_add_two (ν a₀ : ℝ) (m : ℕ) :
    fractionalBinomialIntensity ν a₀ (m + 2) =
      a₀ * (1 + ν) * ν * (∏ i ∈ Finset.range m, ((i + 1 : ℝ) - ν)) / ((m + 2).factorial : ℝ) :=
  rfl

private def negBinomCoeff (b : ℝ) (m : ℕ) : ℝ :=
  Real.Gamma (b + m) / (Real.Gamma b * (m.factorial : ℝ))

private lemma negBinomCoeff_zero {b : ℝ} (hb : 0 < b) : negBinomCoeff b 0 = 1 := by
  simp [negBinomCoeff, (Real.Gamma_pos_of_pos hb).ne']

private lemma negBinomCoeff_one {b : ℝ} (hb : 0 < b) : negBinomCoeff b 1 = b := by
  simp only [negBinomCoeff, Nat.cast_one, Nat.factorial_one, mul_one]
  rw [Real.Gamma_add_one hb.ne', mul_div_cancel_right₀ _ (Real.Gamma_pos_of_pos hb).ne']

private lemma negBinomCoeff_nonneg {b : ℝ} (hb : 0 < b) (m : ℕ) : 0 ≤ negBinomCoeff b m :=
  div_nonneg (Real.Gamma_pos_of_pos (by positivity)).le
    (mul_nonneg (Real.Gamma_pos_of_pos hb).le (Nat.cast_nonneg _))

private lemma negBinomCoeff_succ {b : ℝ} (hb : 0 < b) (m : ℕ) :
    negBinomCoeff b (m + 1) = negBinomCoeff b m * ((b + m) / (m + 1 : ℝ)) := by
  unfold negBinomCoeff
  have hbm : b + (m : ℝ) ≠ 0 := by positivity
  have hG : Real.Gamma b ≠ 0 := (Real.Gamma_pos_of_pos hb).ne'
  have hm : ((m.factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  rw [show b + ((m + 1 : ℕ) : ℝ) = (b + m) + 1 by push_cast; ring,
    Real.Gamma_add_one hbm, Nat.factorial_succ]
  push_cast; field_simp [hbm, hG, hm, hm1]

private lemma negBinomCoeff_one_sub_eq_prod {ν : ℝ} (hν1 : ν < 1) (m : ℕ) :
    negBinomCoeff (1 - ν) m =
      (∏ i ∈ Finset.range m, ((i + 1 : ℝ) - ν)) / (m.factorial : ℝ) := by
  unfold negBinomCoeff
  rw [← div_div, Real.Gamma_add_nat_div (sub_pos.mpr hν1) m]
  congr 1; exact Finset.prod_congr rfl fun i _ ↦ by ring

private lemma fractionalBinomialIntensity_add_two_eq_diff {ν a₀ : ℝ} (hν1 : ν < 1) (m : ℕ) :
    fractionalBinomialIntensity ν a₀ (m + 2) =
      a₀ * (negBinomCoeff (1 - ν) (m + 2) - 2 * negBinomCoeff (1 - ν) (m + 1) +
        negBinomCoeff (1 - ν) m) := by
  have hb : 0 < 1 - ν := sub_pos.mpr hν1
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
  have hf : ((m.factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  rw [negBinomCoeff_succ hb (m + 1), negBinomCoeff_succ hb m, Nat.cast_add_one m,
    show ((m : ℝ) + 1) + 1 = (m : ℝ) + 2 by ring]
  have halg : negBinomCoeff (1 - ν) m * ((1 - ν + (m : ℝ)) / ((m : ℝ) + 1)) *
      ((1 - ν + ((m : ℝ) + 1)) / ((m : ℝ) + 2)) -
      2 * (negBinomCoeff (1 - ν) m * ((1 - ν + (m : ℝ)) / ((m : ℝ) + 1))) +
      negBinomCoeff (1 - ν) m =
      (1 + ν) * ν / (((m : ℝ) + 1) * ((m : ℝ) + 2)) * negBinomCoeff (1 - ν) m := by
    field_simp [hm1, hm2]; ring
  rw [halg, negBinomCoeff_one_sub_eq_prod hν1 m, fractionalBinomialIntensity_add_two,
    Nat.factorial_succ, Nat.factorial_succ]
  push_cast; field_simp [hm1, hm2, hf]; ring

private lemma nat_mul_fractionalBinomialIntensity_add_two_eq {ν a₀ : ℝ} (hν1 : ν < 1) (m : ℕ) :
    ((m + 2 : ℕ) : ℝ) * fractionalBinomialIntensity ν a₀ (m + 2) =
      a₀ * (1 + ν) * (negBinomCoeff (1 - ν) m - negBinomCoeff (1 - ν) (m + 1)) := by
  have hb : 0 < 1 - ν := sub_pos.mpr hν1
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
  have hf : ((m.factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  rw [negBinomCoeff_succ hb m]
  have halg : negBinomCoeff (1 - ν) m -
      negBinomCoeff (1 - ν) m * ((1 - ν + (m : ℝ)) / ((m : ℝ) + 1)) =
      (ν / ((m : ℝ) + 1)) * negBinomCoeff (1 - ν) m := by field_simp [hm1]; ring
  rw [halg, negBinomCoeff_one_sub_eq_prod hν1 m, fractionalBinomialIntensity_add_two,
    Nat.factorial_succ, Nat.factorial_succ]
  push_cast; field_simp [hm1, hm2, hf]; ring

private lemma sum_range_fractionalBinomialIntensity {ν a₀ : ℝ} (hν1 : ν < 1) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 3), fractionalBinomialIntensity ν a₀ j =
      a₀ * (negBinomCoeff (1 - ν) (m + 2) - negBinomCoeff (1 - ν) (m + 1)) := by
  have hb : 0 < 1 - ν := sub_pos.mpr hν1
  induction m with
  | zero =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [fractionalBinomialIntensity_zero, fractionalBinomialIntensity_one,
      fractionalBinomialIntensity_add_two, Finset.range_zero, Finset.prod_empty, mul_one]
    rw [negBinomCoeff_succ hb 1, negBinomCoeff_one hb]
    push_cast; field_simp; ring
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, show m + 1 + 2 = (m + 1) + 2 from rfl,
      fractionalBinomialIntensity_add_two_eq_diff hν1 (m + 1)]
    ring

private lemma sum_range_nat_mul_fractionalBinomialIntensity {ν a₀ : ℝ} (hν1 : ν < 1) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 3), (j : ℝ) * fractionalBinomialIntensity ν a₀ j =
      -a₀ * (1 + ν) * negBinomCoeff (1 - ν) (m + 1) := by
  have hb : 0 < 1 - ν := sub_pos.mpr hν1
  induction m with
  | zero =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp [fractionalBinomialIntensity_one, fractionalBinomialIntensity_add_two,
      negBinomCoeff_one hb]
    ring
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, show m + 1 + 2 = (m + 1) + 2 from rfl,
      nat_mul_fractionalBinomialIntensity_add_two_eq hν1 (m + 1)]
    ring

private lemma summable_of_two_add_nonpos {f : ℕ → ℝ} (hf2 : ∀ m : ℕ, 0 ≤ f (m + 2))
    (hsum : ∀ m : ℕ, ∑ j ∈ Finset.range (m + 3), f j ≤ 0) : Summable f := by
  rw [← summable_nat_add_iff 2]
  refine summable_of_sum_range_le hf2 (c := max 0 (-(f 0 + f 1))) fun N ↦ ?_
  cases N with
  | zero => simp
  | succ m =>
    have hsplit : ∑ j ∈ Finset.range (m + 3), f j =
        f 0 + f 1 + ∑ k ∈ Finset.range (m + 1), f (k + 2) := by
      rw [show m + 3 = 2 + (m + 1) by omega, Finset.sum_range_add,
        Finset.sum_range_succ, Finset.sum_range_one]
      simp_rw [Nat.add_comm 2]
    have hle := hsum m
    linarith [le_max_right (0 : ℝ) (-(f 0 + f 1))]

/-- Strict positivity of `ProbabilityTheory.fractionalBinomialIntensity` at $j = 0$
for $a_0 > 0$. -/
theorem fractionalBinomialIntensity_zero_pos {ν a₀ : ℝ} (ha₀ : 0 < a₀) :
    0 < fractionalBinomialIntensity ν a₀ 0 := ha₀

/-- Strict positivity of `ProbabilityTheory.fractionalBinomialIntensity` for all $j \ge 2$ when
$0 < \nu < 1$ and $0 < a_0$. -/
theorem fractionalBinomialIntensity_pos_of_two_le {ν a₀ : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1)
    (ha₀ : 0 < a₀) {j : ℕ} (hj : 2 ≤ j) :
    0 < fractionalBinomialIntensity ν a₀ j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [add_comm, fractionalBinomialIntensity_add_two]
  have hprod : 0 < ∏ i ∈ Finset.range m, ((i + 1 : ℝ) - ν) :=
    Finset.prod_pos fun i _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) i]
  have hfact : (0 : ℝ) < ((m + 2).factorial : ℝ) := Nat.cast_pos.mpr (m + 2).factorial_pos
  positivity

/-- Nonnegativity of `ProbabilityTheory.fractionalBinomialIntensity` at all $j \ne 1$ when
$0 < \nu < 1$ and $0 < a_0$. -/
theorem fractionalBinomialIntensity_nonneg_of_ne_one {ν a₀ : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1)
    (ha₀ : 0 < a₀) (j : ℕ) (hj : j ≠ 1) :
    0 ≤ fractionalBinomialIntensity ν a₀ j := by
  rcases j with _ | _ | m
  · exact ha₀.le
  · exact absurd rfl hj
  · exact (fractionalBinomialIntensity_pos_of_two_le hν0 hν1 ha₀ (by omega)).le

/-- Strict inequality $a_0 < -a_1$ for `ProbabilityTheory.fractionalBinomialIntensity` when
$0 < \nu$ and $0 < a_0$. -/
theorem fractionalBinomialIntensity_zero_lt_neg_one {ν a₀ : ℝ} (hν0 : 0 < ν) (ha₀ : 0 < a₀) :
    fractionalBinomialIntensity ν a₀ 0 < -fractionalBinomialIntensity ν a₀ 1 := by
  simp only [fractionalBinomialIntensity_zero, fractionalBinomialIntensity_one]; nlinarith

/-- Summability of `ProbabilityTheory.fractionalBinomialIntensity` for $0 < \nu < 1$ and
$0 < a_0$. -/
theorem summable_fractionalBinomialIntensity {ν a₀ : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1)
    (ha₀ : 0 < a₀) : Summable (fractionalBinomialIntensity ν a₀) :=
  summable_of_two_add_nonpos
    (fun m ↦ (fractionalBinomialIntensity_pos_of_two_le hν0 hν1 ha₀ (by omega)).le)
    fun m ↦ by
      have hb : 0 < 1 - ν := sub_pos.mpr hν1
      rw [sum_range_fractionalBinomialIntensity hν1 m, negBinomCoeff_succ hb (m + 1)]
      have hc := negBinomCoeff_nonneg hb (m + 1)
      have hle : negBinomCoeff (1 - ν) (m + 1) *
          ((1 - ν + ((m + 1 : ℕ) : ℝ)) / (((m + 1 : ℕ) : ℝ) + 1)) ≤
          negBinomCoeff (1 - ν) (m + 1) :=
        mul_le_of_le_one_right hc ((div_le_one (by positivity)).mpr (by push_cast; linarith))
      nlinarith

private lemma hasSum_negBinomCoeff_one_sub_succ {ν s : ℝ} (hν1 : ν < 1) (hs0 : 0 ≤ s)
    (hs1 : s < 1) :
    HasSum (fun m : ℕ ↦ negBinomCoeff (1 - ν) (m + 1) * s ^ (m + 1))
      ((1 - s) ^ (-(1 - ν)) - 1) := by
  have hb : 0 < 1 - ν := sub_pos.mpr hν1
  unfold negBinomCoeff
  rw [hasSum_nat_add_iff
    (f := fun m : ℕ ↦ Real.Gamma (1 - ν + m) / (Real.Gamma (1 - ν) * (m.factorial : ℝ)) * s ^ m) 1]
  simpa only [Finset.sum_range_one, pow_zero, mul_one, Nat.cast_zero, add_zero,
    Nat.factorial_zero, Nat.cast_one, div_self (Real.Gamma_pos_of_pos hb).ne',
    sub_add_cancel] using Real.hasSum_negBinom hb hs0 hs1

private lemma hasSum_fractionalBinomialIntensity_mul_pow {ν a₀ s : ℝ} (hν1 : ν < 1)
    (hs0 : 0 ≤ s) (hs1 : s < 1) :
    HasSum (fun j : ℕ ↦ fractionalBinomialIntensity ν a₀ j * s ^ j)
      (a₀ * (1 - s) ^ (1 + ν)) := by
  have hb : 0 < 1 - ν := sub_pos.mpr hν1
  have h1s : 0 < 1 - s := sub_pos.mpr hs1
  have hbase : HasSum (fun m : ℕ ↦ negBinomCoeff (1 - ν) m * s ^ m) ((1 - s) ^ (-(1 - ν))) :=
    Real.hasSum_negBinom hb hs0 hs1
  have hshift1 := hasSum_negBinomCoeff_one_sub_succ hν1 hs0 hs1
  have hshift2 : HasSum (fun m : ℕ ↦ negBinomCoeff (1 - ν) (m + 2) * s ^ (m + 2))
      ((1 - s) ^ (-(1 - ν)) - (1 + (1 - ν) * s)) := by
    rw [hasSum_nat_add_iff (f := fun m : ℕ ↦ negBinomCoeff (1 - ν) m * s ^ m) 2]
    have h0 := negBinomCoeff_zero hb
    have h1 := negBinomCoeff_one hb
    convert hbase using 1
    rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, mul_one, pow_one, h0, h1]
    ring
  have htail : HasSum (fun m : ℕ ↦ fractionalBinomialIntensity ν a₀ (m + 2) * s ^ (m + 2))
      (a₀ * (1 - s) ^ (1 + ν) - (a₀ + (-a₀ * (1 + ν)) * s)) := by
    have hcomb := (hshift2.sub ((hshift1.mul_left (2 * s)).congr_fun fun m ↦
      show 2 * (negBinomCoeff (1 - ν) (m + 1) * s ^ (m + 2)) =
        (2 * s) * (negBinomCoeff (1 - ν) (m + 1) * s ^ (m + 1)) by
        rw [pow_succ']; ring)).add
      ((hbase.mul_left (s ^ 2)).congr_fun fun m ↦
        show negBinomCoeff (1 - ν) m * s ^ (m + 2) =
          s ^ 2 * (negBinomCoeff (1 - ν) m * s ^ m) by rw [pow_add]; ring)
    have hmul := (hcomb.mul_left a₀).congr_fun fun m ↦
      show fractionalBinomialIntensity ν a₀ (m + 2) * s ^ (m + 2) =
        a₀ * (negBinomCoeff (1 - ν) (m + 2) * s ^ (m + 2) -
          2 * (negBinomCoeff (1 - ν) (m + 1) * s ^ (m + 2)) +
          negBinomCoeff (1 - ν) m * s ^ (m + 2)) by
        rw [fractionalBinomialIntensity_add_two_eq_diff hν1 m]; ring
    convert hmul using 1
    have hrpow : (1 - s) ^ (1 + ν) = (1 - s) ^ (2 : ℝ) * (1 - s) ^ (-(1 - ν)) := by
      rw [← Real.rpow_add h1s]; congr 1; ring
    rw [hrpow, Real.rpow_two]; ring
  have hall :=
    (hasSum_nat_add_iff (f := fun j : ℕ ↦ fractionalBinomialIntensity ν a₀ j * s ^ j) 2).mp htail
  convert hall using 1
  simp [Finset.sum_range_succ]

private lemma abel_seq_mem_Ico (n : ℕ) :
    0 ≤ 1 - 1 / ((n : ℝ) + 2) ∧ 1 - 1 / ((n : ℝ) + 2) < 1 :=
  ⟨by rw [sub_nonneg, div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n],
   by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]⟩

private lemma tendsto_one_sub_abel_seq :
    Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
  have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    have h1 : (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) =
        (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) ∘ (fun n : ℕ ↦ n + 1) := by
      funext n; dsimp only [Function.comp_apply]; push_cast; ring
    rw [h1]
    exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
  simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h0

private lemma tendsto_abel_seq {f : ℕ → ℝ} (hf : Summable f) {L : ℝ}
    (hL : Tendsto (fun n : ℕ ↦ ∑' j : ℕ, f j * (1 - 1 / ((n : ℝ) + 2)) ^ j) atTop (𝓝 L)) :
    ∑' j : ℕ, f j = L := by
  have ht1 : Tendsto (fun n : ℕ ↦ ∑' j : ℕ, f j * (1 - 1 / ((n : ℝ) + 2)) ^ j) atTop
      (𝓝 (∑' j : ℕ, f j)) := by
    rw [show (∑' j : ℕ, f j) = ∑' j : ℕ, f j * (1 : ℝ) ^ j by simp]
    refine tendsto_tsum_of_dominated_convergence (bound := fun j ↦ ‖f j‖) hf.norm
      (fun j ↦ tendsto_const_nhds.mul (tendsto_one_sub_abel_seq.pow j))
      (Eventually.of_forall fun n j ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (abel_seq_mem_Ico n).1, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _)
      (pow_le_one₀ (abel_seq_mem_Ico n).1 (abel_seq_mem_Ico n).2.le)
  exact tendsto_nhds_unique ht1 hL

private lemma tendsto_one_sub_abel_rpow {p : ℝ} (hp : 0 < p) :
    Tendsto (fun n : ℕ ↦ (1 - (1 - 1 / ((n : ℝ) + 2))) ^ p) atTop (𝓝 0) := by
  have hsub : Tendsto (fun n : ℕ ↦ 1 - (1 - 1 / ((n : ℝ) + 2))) atTop (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_sub_abel_seq
  simpa only [Real.zero_rpow hp.ne'] using hsub.rpow_const (Or.inr hp.le)

/-- Zero-sum conservation $\sum_{j=0}^\infty a_j = 0$ for
`ProbabilityTheory.fractionalBinomialIntensity` when $0 < \nu < 1$ and $0 < a_0$. -/
theorem tsum_fractionalBinomialIntensity {ν a₀ : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1)
    (ha₀ : 0 < a₀) : ∑' j : ℕ, fractionalBinomialIntensity ν a₀ j = 0 := by
  refine tendsto_abel_seq (summable_fractionalBinomialIntensity hν0 hν1 ha₀) ?_
  have heq : (fun n : ℕ ↦ ∑' j : ℕ, fractionalBinomialIntensity ν a₀ j *
      (1 - 1 / ((n : ℝ) + 2)) ^ j) =
      fun n : ℕ ↦ a₀ * (1 - (1 - 1 / ((n : ℝ) + 2))) ^ (1 + ν) :=
    funext fun n ↦ (hasSum_fractionalBinomialIntensity_mul_pow hν1
      (abel_seq_mem_Ico n).1 (abel_seq_mem_Ico n).2).tsum_eq
  rw [heq]
  simpa only [mul_zero] using (tendsto_one_sub_abel_rpow (by positivity : 0 < 1 + ν)).const_mul a₀

/-- Closed-form identity $f(s) = a_0 (1 - s)^{1 + \nu}$ on $[0, 1]$ for
`ProbabilityTheory.fractionalBinomialIntensity` when $0 < \nu < 1$ and $0 < a_0$. -/
theorem infinitesimalPGF_fractionalBinomialIntensity {ν a₀ : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1)
    (ha₀ : 0 < a₀) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    infinitesimalPGF (fractionalBinomialIntensity ν a₀) s = a₀ * (1 - s) ^ (1 + ν) := by
  rw [infinitesimalPGF_def]
  rcases eq_or_lt_of_le hs.2 with rfl | hs1
  · simp [tsum_fractionalBinomialIntensity hν0 hν1 ha₀,
      Real.zero_rpow (by positivity : (1 + ν) ≠ 0)]
  · exact (hasSum_fractionalBinomialIntensity_mul_pow hν1 hs.1 hs1).tsum_eq

/-- Criticality (`IsCriticalBranchingIntensity`, i.e. $\sum_{j=0}^\infty j a_j = 0$) of
`ProbabilityTheory.fractionalBinomialIntensity` for $0 < \nu < 1$ and $0 < a_0$. -/
theorem isCriticalBranchingIntensity_fractionalBinomialIntensity {ν a₀ : ℝ} (hν0 : 0 < ν)
    (hν1 : ν < 1) (ha₀ : 0 < a₀) :
    IsCriticalBranchingIntensity (fractionalBinomialIntensity ν a₀) := by
  have hb : 0 < 1 - ν := sub_pos.mpr hν1
  have hsumm : Summable (fun j : ℕ ↦ (j : ℝ) * fractionalBinomialIntensity ν a₀ j) :=
    summable_of_two_add_nonpos
      (fun m ↦ mul_nonneg (Nat.cast_nonneg _)
        (fractionalBinomialIntensity_pos_of_two_le hν0 hν1 ha₀ (by omega)).le)
      fun m ↦ by
        rw [sum_range_nat_mul_fractionalBinomialIntensity hν1 m]
        exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (negBinomCoeff_nonneg hb (m + 1))
  refine ⟨hsumm, ?_⟩
  let g : ℕ → ℝ := fun j ↦ (j : ℝ) * fractionalBinomialIntensity ν a₀ j
  have hshift : ∑' j : ℕ, g j = ∑' k : ℕ, g (k + 1) := by
    rw [← hsumm.sum_add_tsum_nat_add 1, Finset.sum_range_one]; simp [g]
  rw [hshift]
  refine tendsto_abel_seq ((summable_nat_add_iff 1).mpr hsumm) ?_
  have heval : ∀ n : ℕ, ∑' k : ℕ, g (k + 1) * (1 - 1 / ((n : ℝ) + 2)) ^ k =
      -a₀ * (1 + ν) * (1 - (1 - 1 / ((n : ℝ) + 2))) ^ ν := by
    intro n
    set s : ℝ := 1 - 1 / ((n : ℝ) + 2)
    have h1s : 0 < 1 - s := sub_pos.mpr (abel_seq_mem_Ico n).2
    have hbase := Real.hasSum_negBinom hb (abel_seq_mem_Ico n).1 (abel_seq_mem_Ico n).2
    have hshift1 := hasSum_negBinomCoeff_one_sub_succ hν1
      (abel_seq_mem_Ico n).1 (abel_seq_mem_Ico n).2
    have htail : HasSum (fun m : ℕ ↦ g (m + 2) * s ^ (m + 1))
        (a₀ * (1 + ν) * (1 - (1 - s) ^ ν)) := by
      have hcomb := ((hbase.mul_left s).congr_fun fun m ↦
        show negBinomCoeff (1 - ν) m * s ^ (m + 1) =
          s * (negBinomCoeff (1 - ν) m * s ^ m) by rw [pow_succ']; ring).sub hshift1
      have hmul := (hcomb.mul_left (a₀ * (1 + ν))).congr_fun fun m ↦
        show g (m + 2) * s ^ (m + 1) =
          (a₀ * (1 + ν)) * (negBinomCoeff (1 - ν) m * s ^ (m + 1) -
            negBinomCoeff (1 - ν) (m + 1) * s ^ (m + 1)) by
          dsimp only [g]; rw [nat_mul_fractionalBinomialIntensity_add_two_eq hν1 m]; ring
      convert hmul using 1
      have h1 : (1 - s) ^ ν = (1 - s) ^ (1 : ℝ) * (1 - s) ^ (-(1 - ν)) := by
        rw [← Real.rpow_add h1s]; congr 1; ring
      rw [h1, Real.rpow_one]; ring
    have hall := (hasSum_nat_add_iff (f := fun k : ℕ ↦ g (k + 1) * s ^ k) 1).mp htail
    exact hall.tsum_eq.trans (by simp [g]; ring)
  rw [funext heval]
  simpa only [mul_zero] using (tendsto_one_sub_abel_rpow hν0).const_mul (-a₀ * (1 + ν))

end FractionalBinomial

/-! ### 2. Two-term fractional critical intensity family -/

section TwoTermFractional

/-- Two-term fractional critical intensity sequence corresponding to
$f(s) = c_1 (1 - s)^{1 + \nu} + c_2 (1 - s)^{1 + 2\nu}$ for $\nu \in (0, 1/2)$ and
$c_1, c_2 > 0$. -/
@[expose]
def twoTermFractionalIntensity (ν c₁ c₂ : ℝ) (j : ℕ) : ℝ :=
  fractionalBinomialIntensity ν c₁ j + fractionalBinomialIntensity (2 * ν) c₂ j

/-- Definitional unfolding of `ProbabilityTheory.twoTermFractionalIntensity`. -/
theorem twoTermFractionalIntensity_def (ν c₁ c₂ : ℝ) :
    twoTermFractionalIntensity ν c₁ c₂ = fun j ↦
      fractionalBinomialIntensity ν c₁ j + fractionalBinomialIntensity (2 * ν) c₂ j := rfl

/-- Pointwise evaluation of `ProbabilityTheory.twoTermFractionalIntensity`. -/
@[simp, grind =]
theorem twoTermFractionalIntensity_apply (ν c₁ c₂ : ℝ) (j : ℕ) :
    twoTermFractionalIntensity ν c₁ c₂ j =
      fractionalBinomialIntensity ν c₁ j + fractionalBinomialIntensity (2 * ν) c₂ j := rfl

/-- Strict positivity of `ProbabilityTheory.twoTermFractionalIntensity` at $j = 0$. -/
theorem twoTermFractionalIntensity_zero_pos {ν c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    0 < twoTermFractionalIntensity ν c₁ c₂ 0 := by
  simp only [twoTermFractionalIntensity_apply, fractionalBinomialIntensity_zero]; linarith

/-- Nonnegativity of `ProbabilityTheory.twoTermFractionalIntensity` at all $j \ne 1$. -/
theorem twoTermFractionalIntensity_nonneg_of_ne_one {ν c₁ c₂ : ℝ} (hν0 : 0 < ν)
    (hν2 : ν < 1 / 2) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (j : ℕ) (hj : j ≠ 1) :
    0 ≤ twoTermFractionalIntensity ν c₁ c₂ j :=
  add_nonneg (fractionalBinomialIntensity_nonneg_of_ne_one hν0 (by linarith) hc₁ j hj)
    (fractionalBinomialIntensity_nonneg_of_ne_one (by positivity : 0 < 2 * ν)
      (by linarith : 2 * ν < 1) hc₂ j hj)

/-- Strict inequality $a_0 < -a_1$ for `ProbabilityTheory.twoTermFractionalIntensity`. -/
theorem twoTermFractionalIntensity_zero_lt_neg_one {ν c₁ c₂ : ℝ} (hν0 : 0 < ν)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    twoTermFractionalIntensity ν c₁ c₂ 0 < -twoTermFractionalIntensity ν c₁ c₂ 1 := by
  simp only [twoTermFractionalIntensity_apply, fractionalBinomialIntensity_zero,
    fractionalBinomialIntensity_one]; nlinarith

/-- Summability of `ProbabilityTheory.twoTermFractionalIntensity`. -/
theorem summable_twoTermFractionalIntensity {ν c₁ c₂ : ℝ} (hν0 : 0 < ν) (hν2 : ν < 1 / 2)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) : Summable (twoTermFractionalIntensity ν c₁ c₂) :=
  (summable_fractionalBinomialIntensity hν0 (by linarith) hc₁).add
    (summable_fractionalBinomialIntensity (by positivity : 0 < 2 * ν)
      (by linarith : 2 * ν < 1) hc₂)

/-- Zero-sum conservation $\sum_{j=0}^\infty a_j = 0$ for
`ProbabilityTheory.twoTermFractionalIntensity`. -/
theorem tsum_twoTermFractionalIntensity {ν c₁ c₂ : ℝ} (hν0 : 0 < ν) (hν2 : ν < 1 / 2)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) : ∑' j : ℕ, twoTermFractionalIntensity ν c₁ c₂ j = 0 := by
  rw [twoTermFractionalIntensity_def,
    Summable.tsum_add (summable_fractionalBinomialIntensity hν0 (by linarith) hc₁)
      (summable_fractionalBinomialIntensity (by positivity : 0 < 2 * ν)
        (by linarith : 2 * ν < 1) hc₂),
    tsum_fractionalBinomialIntensity hν0 (by linarith) hc₁,
    tsum_fractionalBinomialIntensity (by positivity : 0 < 2 * ν)
      (by linarith : 2 * ν < 1) hc₂, add_zero]

/-- Criticality (`IsCriticalBranchingIntensity`) of
`ProbabilityTheory.twoTermFractionalIntensity`. -/
theorem isCriticalBranchingIntensity_twoTermFractionalIntensity {ν c₁ c₂ : ℝ} (hν0 : 0 < ν)
    (hν2 : ν < 1 / 2) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    IsCriticalBranchingIntensity (twoTermFractionalIntensity ν c₁ c₂) := by
  have hc1 := isCriticalBranchingIntensity_fractionalBinomialIntensity hν0 (by linarith) hc₁
  have hc2 := isCriticalBranchingIntensity_fractionalBinomialIntensity
    (by positivity : 0 < 2 * ν) (by linarith : 2 * ν < 1) hc₂
  have heq : (fun j : ℕ ↦ (j : ℝ) * twoTermFractionalIntensity ν c₁ c₂ j) =
      fun j : ℕ ↦ (j : ℝ) * fractionalBinomialIntensity ν c₁ j +
        (j : ℝ) * fractionalBinomialIntensity (2 * ν) c₂ j :=
    funext fun j ↦ by simp only [twoTermFractionalIntensity_apply, mul_add]
  exact ⟨by rw [heq]; exact hc1.summable_nat_mul.add hc2.summable_nat_mul,
    by rw [heq, Summable.tsum_add hc1.summable_nat_mul hc2.summable_nat_mul,
      hc1.tsum_nat_mul, hc2.tsum_nat_mul, add_zero]⟩

private lemma summable_fractionalBinomialIntensity_mul_pow {ν a₀ s : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1)
    (ha₀ : 0 < a₀) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    Summable (fun j : ℕ ↦ fractionalBinomialIntensity ν a₀ j * s ^ j) :=
  Summable.of_norm <| (summable_fractionalBinomialIntensity hν0 hν1 ha₀).norm.of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun j ↦ by
      rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _)
        (pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith [hs.1], hs.2⟩))

/-- Closed-form identity $f(s) = c_1 (1 - s)^{1 + \nu} + c_2 (1 - s)^{1 + 2\nu}$ on $[0, 1]$ for
`ProbabilityTheory.twoTermFractionalIntensity`. -/
theorem infinitesimalPGF_twoTermFractionalIntensity {ν c₁ c₂ : ℝ} (hν0 : 0 < ν) (hν2 : ν < 1 / 2)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    infinitesimalPGF (twoTermFractionalIntensity ν c₁ c₂) s =
      c₁ * (1 - s) ^ (1 + ν) + c₂ * (1 - s) ^ (1 + 2 * ν) := by
  have heq : (fun j : ℕ ↦ twoTermFractionalIntensity ν c₁ c₂ j * s ^ j) =
      fun j ↦ fractionalBinomialIntensity ν c₁ j * s ^ j +
        fractionalBinomialIntensity (2 * ν) c₂ j * s ^ j :=
    funext fun j ↦ by simp only [twoTermFractionalIntensity_apply, add_mul]
  rw [infinitesimalPGF_def, heq,
    Summable.tsum_add (summable_fractionalBinomialIntensity_mul_pow hν0 (by linarith) hc₁ hs)
      (summable_fractionalBinomialIntensity_mul_pow (by positivity : 0 < 2 * ν)
        (by linarith : 2 * ν < 1) hc₂ hs),
    ← infinitesimalPGF_def, ← infinitesimalPGF_def,
    infinitesimalPGF_fractionalBinomialIntensity hν0 (by linarith) hc₁ hs,
    infinitesimalPGF_fractionalBinomialIntensity (by positivity : 0 < 2 * ν)
      (by linarith : 2 * ν < 1) hc₂ hs]

end TwoTermFractional

end ProbabilityTheory
