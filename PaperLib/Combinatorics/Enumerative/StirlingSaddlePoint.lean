module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PaperLib.Probability.Distributions.MixedZTPoisson.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PaperLib.Analysis.SpecialFunctions.StirlingBinet
import PaperLib.Combinatorics.Enumerative.StirlingAsymptotics
import PaperLib.Combinatorics.Enumerative.StirlingGenerating

/-!
# Saddle-Point Parameter and Small-Difference Asymptotics for Stirling Numbers

Develops the Temme and Chelluri–Richmond–Temme saddle-point parameter
`Nat.stirlingSecondSaddlePoint`, the variance factor `Nat.stirlingSecondH0`, sharp two-sided
algebraic bounds on the saddle point and total zero-truncated Poisson variance, and the
small-difference asymptotic `Nat.exists_stirlingSecond_smallDiff_relErr_le` on
`n - n ^ (1 / 3) ≤ k ≤ n` under standard Lean axioms. Uniform saddle-point asymptotics across
`1 ≤ k < n` and sharpness results live in
`PaperLib.Combinatorics.Enumerative.StirlingSaddleUniform`.

## Main declarations

- `Nat.stirlingSecondSaddlePoint`, `Nat.stirlingSecondSaddlePoint_pos`,
  `Nat.stirlingSecondSaddlePoint_eq`, `Nat.stirlingSecondSaddlePoint_unique`: unique positive root
  `ω` of `k * ω * exp ω / (exp ω - 1) = n` for `1 ≤ k < n`.
- `Nat.stirlingSecondH0`, `Nat.stirlingSecondH0_pos`, `Nat.stirlingSecondSaddlePoint_bounds`,
  `Nat.stirlingSecondSaddleVar_bounds`: Temme variance factor and two-sided algebraic inequalities.
- `Nat.exists_stirlingSecond_smallDiff_relErr_le`: uniform `O(n ^ (-1 / 3))` relative error for the
  small-difference approximation on `n - n ^ (1 / 3) ≤ k ≤ n`.

## References

- N. M. Temme (1993), *Asymptotic estimates of Stirling numbers*, Stud. Appl. Math. 89(3), 233–243.
- R. Chelluri, L. B. Richmond, and N. M. Temme (2000), *Asymptotic estimates for generalized
  Stirling numbers*, Analysis 20(1), 1–14.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set Topology
open scoped BigOperators ENNReal NNReal

namespace Nat

/-! ### Saddle-point parameter and Temme variance factor -/

/-- Saddle-point parameter `ω` solving `k * ω * exp ω / (exp ω - 1) = n` for `1 ≤ k < n`, defined
via `ProbabilityTheory.ztpMeanInv (n / k)` and totalized to `0` when `k = 0` or `n ≤ k`. -/
noncomputable def stirlingSecondSaddlePoint (n k : ℕ) : ℝ :=
  if k = 0 ∨ n ≤ k then 0 else (ProbabilityTheory.ztpMeanInv ((n : ℝ) / (k : ℝ)) : ℝ)

/-- Definitional unfolding of `Nat.stirlingSecondSaddlePoint`. -/
theorem stirlingSecondSaddlePoint_def (n k : ℕ) :
    stirlingSecondSaddlePoint n k =
      if k = 0 ∨ n ≤ k then 0 else (ProbabilityTheory.ztpMeanInv ((n : ℝ) / (k : ℝ)) : ℝ) := by
  rfl

@[simp, grind =]
theorem stirlingSecondSaddlePoint_zero_right (n : ℕ) :
    stirlingSecondSaddlePoint n 0 = 0 := by
  simp [stirlingSecondSaddlePoint_def]

theorem stirlingSecondSaddlePoint_of_le {n k : ℕ} (h : n ≤ k) :
    stirlingSecondSaddlePoint n k = 0 := by
  simp [stirlingSecondSaddlePoint_def, h]

@[simp, grind =]
theorem stirlingSecondSaddlePoint_self (n : ℕ) :
    stirlingSecondSaddlePoint n n = 0 :=
  stirlingSecondSaddlePoint_of_le le_rfl

/-- On `1 ≤ k < n`, `stirlingSecondSaddlePoint n k` coincides with `ztpMeanInv (n / k)`. -/
theorem stirlingSecondSaddlePoint_of_lt {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    stirlingSecondSaddlePoint n k =
      (ProbabilityTheory.ztpMeanInv ((n : ℝ) / (k : ℝ)) : ℝ) := by
  rw [stirlingSecondSaddlePoint_def, ite_eq_right_iff]
  rintro (rfl | hle) <;> omega

private lemma one_lt_div_of_lt {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    1 < (n : ℝ) / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  rw [one_lt_div hk_pos]
  exact_mod_cast hkn

private lemma ztpMean_eq_mul_exp_div {ω : ℝ} (hω : 0 < ω) :
    ProbabilityTheory.ztpMean ω = ω * Real.exp ω / (Real.exp ω - 1) := by
  rw [ProbabilityTheory.ztpMean_of_pos hω, Real.exp_neg]
  have hexp : Real.exp ω ≠ 0 := (Real.exp_pos ω).ne'
  have hsub1 : Real.exp ω - 1 ≠ 0 := by linarith [Real.add_one_lt_exp hω.ne']
  have hsub2 : 1 - (Real.exp ω)⁻¹ ≠ 0 := by
    rw [← Real.exp_neg]
    have hlt : Real.exp (-ω) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hω)
    linarith
  field_simp

/-- Strict positivity `0 < stirlingSecondSaddlePoint n k` for `1 ≤ k < n`. -/
theorem stirlingSecondSaddlePoint_pos {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    0 < stirlingSecondSaddlePoint n k := by
  rw [stirlingSecondSaddlePoint_of_lt hk hkn, NNReal.coe_pos]
  have hlt := one_lt_div_of_lt hk hkn
  exact (ProbabilityTheory.ztpMeanInv_pos_iff hlt.le).mpr hlt

/-- Defining saddle-point equation `k * (ω * exp ω / (exp ω - 1)) = n` for `1 ≤ k < n`. -/
theorem stirlingSecondSaddlePoint_eq {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    (k : ℝ) *
        (stirlingSecondSaddlePoint n k * Real.exp (stirlingSecondSaddlePoint n k) /
          (Real.exp (stirlingSecondSaddlePoint n k) - 1)) =
      (n : ℝ) := by
  have hω : 0 < stirlingSecondSaddlePoint n k := stirlingSecondSaddlePoint_pos hk hkn
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← ztpMean_eq_mul_exp_div hω, stirlingSecondSaddlePoint_of_lt hk hkn,
    ProbabilityTheory.ztpMeanInv_spec (one_lt_div_of_lt hk hkn).le, mul_div_cancel₀ _ hk_ne]

/-- Uniqueness of the positive root of `k * (ω * exp ω / (exp ω - 1)) = n` for `1 ≤ k < n`. -/
theorem stirlingSecondSaddlePoint_unique {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) {ω : ℝ}
    (hω : 0 < ω) (heq : (k : ℝ) * (ω * Real.exp ω / (Real.exp ω - 1)) = (n : ℝ)) :
    ω = stirlingSecondSaddlePoint n k := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmean : ProbabilityTheory.ztpMean ((⟨ω, hω.le⟩ : ℝ≥0) : ℝ) = (n : ℝ) / (k : ℝ) := by
    change ProbabilityTheory.ztpMean ω = (n : ℝ) / (k : ℝ)
    rw [ztpMean_eq_mul_exp_div hω, eq_div_iff hk_ne, mul_comm, heq]
  rw [stirlingSecondSaddlePoint_of_lt hk hkn, ProbabilityTheory.ztpMeanInv_eq hmean]
  rfl

/-- Temme's variance factor `H₀(u) = (exp u / (2 * (exp u - 1))) * (1 - u / (exp u - 1))`,
extended continuously to `1 / 4` at `u = 0`. -/
noncomputable def stirlingSecondH0 (u : ℝ) : ℝ :=
  if u = 0 then 1 / 4 else Real.exp u / (2 * (Real.exp u - 1)) * (1 - u / (Real.exp u - 1))

/-- Definitional unfolding of `Nat.stirlingSecondH0`. -/
theorem stirlingSecondH0_def (u : ℝ) :
    stirlingSecondH0 u =
      if u = 0 then 1 / 4
      else Real.exp u / (2 * (Real.exp u - 1)) * (1 - u / (Real.exp u - 1)) := by
  rfl

@[simp, grind =]
theorem stirlingSecondH0_zero : stirlingSecondH0 0 = 1 / 4 := by
  simp [stirlingSecondH0_def]

/-- Nonzero evaluation formula for `Nat.stirlingSecondH0`. -/
theorem stirlingSecondH0_of_ne_zero {u : ℝ} (hu : u ≠ 0) :
    stirlingSecondH0 u =
      Real.exp u / (2 * (Real.exp u - 1)) * (1 - u / (Real.exp u - 1)) := by
  simp [stirlingSecondH0_def, hu]

/-- Strict positivity `0 < stirlingSecondH0 u` for `0 < u`. -/
theorem stirlingSecondH0_pos {u : ℝ} (hu : 0 < u) : 0 < stirlingSecondH0 u := by
  rw [stirlingSecondH0_of_ne_zero hu.ne']
  have hexp_gt : u < Real.exp u - 1 := by linarith [Real.add_one_lt_exp hu.ne']
  have hden : 0 < Real.exp u - 1 := lt_trans hu hexp_gt
  have hlt : u / (Real.exp u - 1) < 1 := (div_lt_one hden).mpr hexp_gt
  have h2den : 0 < 2 * (Real.exp u - 1) := by linarith
  exact mul_pos (_root_.div_pos (Real.exp_pos u) h2den) (sub_pos.mpr hlt)

/-! ### Sharp algebraic bounds on the saddle point and variance -/

private lemma exp_sub_one_sub_self_bounds {u : ℝ} (hu : 0 < u) :
    (u / 2 - u ^ 2 / 12) * (Real.exp u - 1) < Real.exp u - 1 - u ∧
      Real.exp u - 1 - u < (u / 2) * (Real.exp u - 1) := by
  have hden : 0 < Real.exp u - 1 := by linarith [Real.add_one_lt_exp hu.ne']
  have hpos : 0 < Real.binetKernel u := Real.binetKernel_pos hu
  have hlt : Real.binetKernel u < 1 / 12 := by
    have h0 := Real.neg_one_pow_mul_binetKernelRem_lt 0 hu
    simp only [pow_zero, one_mul, Real.binetKernelRem_zero, zero_add, mul_one, bernoulli_two,
      Rat.cast_inv, Rat.cast_ofNat, factorial_two, cast_ofNat] at h0
    norm_num at h0
    exact h0
  have hid : u ^ 2 * (Real.exp u - 1) * Real.binetKernel u =
      (u / 2) * (Real.exp u - 1) - (Real.exp u - 1 - u) := by
    rw [Real.binetKernel_def]
    have hu_ne : u ≠ 0 := hu.ne'
    have hden_ne : Real.exp u - 1 ≠ 0 := hden.ne'
    field_simp
    ring
  have h1 : 0 < u ^ 2 * (Real.exp u - 1) * Real.binetKernel u := by positivity
  have h2 : u ^ 2 * (Real.exp u - 1) * Real.binetKernel u <
      u ^ 2 * (Real.exp u - 1) * (1 / 12) := by
    have hfac : 0 < u ^ 2 * (Real.exp u - 1) := by positivity
    nlinarith
  constructor <;> linarith

/-- Sharp two-sided bounds on `ω = stirlingSecondSaddlePoint n k` for `1 ≤ k < n`:
`n / k - 1 ≤ ω ≤ n / k`, `n - k ≤ k * ω ≤ 2 * (n - k)`, and
`0 ≤ 2 * (n - k) - k * ω ≤ (1 / 6) * k * ω ^ 2`. -/
theorem stirlingSecondSaddlePoint_bounds {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    (n : ℝ) / (k : ℝ) - 1 ≤ stirlingSecondSaddlePoint n k ∧
      stirlingSecondSaddlePoint n k ≤ (n : ℝ) / (k : ℝ) ∧
      ((n - k : ℕ) : ℝ) ≤ (k : ℝ) * stirlingSecondSaddlePoint n k ∧
      (k : ℝ) * stirlingSecondSaddlePoint n k ≤ 2 * ((n - k : ℕ) : ℝ) ∧
      0 ≤ 2 * ((n - k : ℕ) : ℝ) - (k : ℝ) * stirlingSecondSaddlePoint n k ∧
      2 * ((n - k : ℕ) : ℝ) - (k : ℝ) * stirlingSecondSaddlePoint n k ≤
        1 / 6 * (k : ℝ) * (stirlingSecondSaddlePoint n k) ^ 2 := by
  set ω := stirlingSecondSaddlePoint n k with hω_def
  have hω : 0 < ω := stirlingSecondSaddlePoint_pos hk hkn
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hden : 0 < Real.exp ω - 1 := by linarith [Real.add_one_lt_exp hω.ne']
  have heq : (k : ℝ) * (ω * Real.exp ω / (Real.exp ω - 1)) = (n : ℝ) :=
    stirlingSecondSaddlePoint_eq hk hkn
  have hsub_cast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hkn.le
  have hdelta_eq : ((n - k : ℕ) : ℝ) =
      (k : ℝ) * (ω * Real.exp ω - (Real.exp ω - 1)) / (Real.exp ω - 1) := by
    rw [hsub_cast, ← heq]
    have hden_ne : Real.exp ω - 1 ≠ 0 := hden.ne'
    field_simp
  obtain ⟨hB_lo, hB_hi⟩ := exp_sub_one_sub_self_bounds hω
  have hdiff1 : (k : ℝ) * ω - ((n - k : ℕ) : ℝ) =
      (k : ℝ) * (Real.exp ω - 1 - ω) / (Real.exp ω - 1) := by
    rw [hdelta_eq]
    have hden_ne : Real.exp ω - 1 ≠ 0 := hden.ne'
    field_simp
    ring
  have hdiff2 : 2 * ((n - k : ℕ) : ℝ) - (k : ℝ) * ω =
      (k : ℝ) * (ω * (Real.exp ω + 1) - 2 * (Real.exp ω - 1)) / (Real.exp ω - 1) := by
    rw [hdelta_eq]
    have hden_ne : Real.exp ω - 1 ≠ 0 := hden.ne'
    field_simp
    ring
  have hnum1_pos : 0 < Real.exp ω - 1 - ω := by linarith [Real.add_one_lt_exp hω.ne']
  have hnum2_pos : 0 < ω * (Real.exp ω + 1) - 2 * (Real.exp ω - 1) := by linarith
  have hnum2_hi : ω * (Real.exp ω + 1) - 2 * (Real.exp ω - 1) <
      (1 / 6) * ω ^ 2 * (Real.exp ω - 1) := by linarith
  have hc3 : ((n - k : ℕ) : ℝ) ≤ (k : ℝ) * ω := by
    have hpos : 0 < (k : ℝ) * (Real.exp ω - 1 - ω) / (Real.exp ω - 1) := by positivity
    linarith
  have hc5 : 0 ≤ 2 * ((n - k : ℕ) : ℝ) - (k : ℝ) * ω := by
    rw [hdiff2]
    positivity
  have hc6 : 2 * ((n - k : ℕ) : ℝ) - (k : ℝ) * ω ≤ 1 / 6 * (k : ℝ) * ω ^ 2 := by
    rw [hdiff2, div_le_iff₀ hden]
    nlinarith
  have hc1 : (n : ℝ) / (k : ℝ) - 1 ≤ ω := by
    have hdiv : ((n : ℝ) - (k : ℝ)) / (k : ℝ) ≤ ω := by
      rw [div_le_iff₀ hk_pos, mul_comm, ← hsub_cast]
      exact hc3
    have hrew : (n : ℝ) / (k : ℝ) - 1 = ((n : ℝ) - (k : ℝ)) / (k : ℝ) := by
      field_simp [hk_pos.ne']
    linarith
  have hc2 : ω ≤ (n : ℝ) / (k : ℝ) := by
    have hmean : ProbabilityTheory.ztpMean ω = (n : ℝ) / (k : ℝ) := by
      rw [hω_def, stirlingSecondSaddlePoint_of_lt hk hkn]
      exact ProbabilityTheory.ztpMeanInv_spec (one_lt_div_of_lt hk hkn).le
    exact hmean ▸ ProbabilityTheory.self_le_ztpMean hω.le
  exact ⟨hc1, hc2, hc3, by linarith, hc5, hc6⟩

/-- Temme variance identity and two-sided comparison with `n - k` for `1 ≤ k < n`:
`2 * ω * k * H₀(ω) = n * (1 - ω / (exp ω - 1))` and
`n - k < n * (1 - ω / (exp ω - 1)) ≤ 2 * (n - k)`. -/
theorem stirlingSecondSaddleVar_bounds {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    2 * stirlingSecondSaddlePoint n k * (k : ℝ) *
        stirlingSecondH0 (stirlingSecondSaddlePoint n k) =
      (n : ℝ) *
        (1 - stirlingSecondSaddlePoint n k / (Real.exp (stirlingSecondSaddlePoint n k) - 1)) ∧
      ((n - k : ℕ) : ℝ) <
        (n : ℝ) *
          (1 - stirlingSecondSaddlePoint n k / (Real.exp (stirlingSecondSaddlePoint n k) - 1)) ∧
      (n : ℝ) *
          (1 - stirlingSecondSaddlePoint n k / (Real.exp (stirlingSecondSaddlePoint n k) - 1)) ≤
        2 * ((n - k : ℕ) : ℝ) := by
  set ω := stirlingSecondSaddlePoint n k
  have hω : 0 < ω := stirlingSecondSaddlePoint_pos hk hkn
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_trans hk hkn)
  have hden : 0 < Real.exp ω - 1 := by linarith [Real.add_one_lt_exp hω.ne']
  have heq : (k : ℝ) * (ω * Real.exp ω / (Real.exp ω - 1)) = (n : ℝ) :=
    stirlingSecondSaddlePoint_eq hk hkn
  have hsub_cast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hkn.le
  have hid : 2 * ω * (k : ℝ) * stirlingSecondH0 ω =
      (n : ℝ) * (1 - ω / (Real.exp ω - 1)) := by
    rw [stirlingSecondH0_of_ne_zero hω.ne', ← heq]
    have hden_ne : Real.exp ω - 1 ≠ 0 := hden.ne'
    field_simp
  have hlo : ((n - k : ℕ) : ℝ) < (n : ℝ) * (1 - ω / (Real.exp ω - 1)) := by
    set u := ω / 2
    have hu : 0 < u := half_pos hω
    have hsinh : ω < Real.exp u - Real.exp (-u) := by
      have h1 := Real.sum_le_exp_of_nonneg hu.le 4
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
        factorial_zero, cast_one, div_one, pow_one, factorial_one, factorial_two, cast_ofNat] at h1
      have hfac3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
      rw [hfac3] at h1
      have hprod : Real.exp u * Real.exp (-u) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have he2 : Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
        have hpos_e : 0 < Real.exp u := Real.exp_pos u
        have hpos_q : 0 < 1 - u + u ^ 2 / 2 := by
          have : 1 - u + u ^ 2 / 2 = (u - 1) ^ 2 / 2 + 1 / 2 := by ring
          rw [this]; positivity
        have hm : (1 + u + u ^ 2 / 2 + u ^ 3 / 6) * (1 - u + u ^ 2 / 2) =
            1 + u ^ 3 / 6 + u ^ 4 / 12 + u ^ 5 / 12 := by ring
        have hgt1 : 1 < (1 + u + u ^ 2 / 2 + u ^ 3 / 6) * (1 - u + u ^ 2 / 2) := by
          rw [hm]
          have hc : 0 < u ^ 3 / 6 + u ^ 4 / 12 + u ^ 5 / 12 := by positivity
          linarith
        have hle_prod : (1 + u + u ^ 2 / 2 + u ^ 3 / 6) * (1 - u + u ^ 2 / 2) ≤
            Real.exp u * (1 - u + u ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right h1 hpos_q.le
        nlinarith
      have hcube : 0 < u ^ 3 := pow_pos hu 3
      have hω_u : ω = 2 * u := by dsimp [u]; ring
      linarith
    have hsq : ω ^ 2 * Real.exp ω < (Real.exp ω - 1) ^ 2 := by
      have hlt_sq : ω ^ 2 < (Real.exp u - Real.exp (-u)) ^ 2 := by
        have hsum_pos : 0 < ω + (Real.exp u - Real.exp (-u)) := by linarith
        nlinarith
      have hrew : (Real.exp u - Real.exp (-u)) ^ 2 * Real.exp ω = (Real.exp ω - 1) ^ 2 := by
        have he_sq : Real.exp ω = Real.exp u ^ 2 := by
          rw [← Real.exp_nat_mul]; dsimp [u]; ring_nf
        have hm : Real.exp (-u) * Real.exp u = 1 := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        rw [he_sq, ← mul_pow, sub_mul, ← sq, ← he_sq, hm]
      nlinarith [Real.exp_pos ω]
    have hdiff : (n : ℝ) * (1 - ω / (Real.exp ω - 1)) - ((n - k : ℕ) : ℝ) =
        (k : ℝ) * ((Real.exp ω - 1) ^ 2 - ω ^ 2 * Real.exp ω) / (Real.exp ω - 1) ^ 2 := by
      rw [hsub_cast, ← heq]
      have hden_ne : Real.exp ω - 1 ≠ 0 := hden.ne'
      field_simp
      ring
    have hpos : 0 < (k : ℝ) * ((Real.exp ω - 1) ^ 2 - ω ^ 2 * Real.exp ω) /
        (Real.exp ω - 1) ^ 2 :=
      _root_.div_pos (mul_pos hk_pos (sub_pos.mpr hsq)) (sq_pos_of_pos hden)
    linarith
  have hhi : (n : ℝ) * (1 - ω / (Real.exp ω - 1)) ≤ 2 * ((n - k : ℕ) : ℝ) := by
    by_cases hω2 : 2 ≤ ω
    · have hn_gt : 2 * (k : ℝ) < (n : ℝ) := by
        rw [← heq]
        have hexp_gt : Real.exp ω - 1 < Real.exp ω := by linarith
        have h1 : 1 < Real.exp ω / (Real.exp ω - 1) := (one_lt_div hden).mpr hexp_gt
        have hmul : ω * (Real.exp ω / (Real.exp ω - 1)) = ω * Real.exp ω / (Real.exp ω - 1) :=
          (mul_div_assoc ω _ _).symm
        have h2lt : 2 < ω * Real.exp ω / (Real.exp ω - 1) := by rw [← hmul]; nlinarith
        nlinarith
      have hfac_lt : 1 - ω / (Real.exp ω - 1) < 1 :=
        sub_lt_self 1 (_root_.div_pos hω hden)
      rw [hsub_cast]
      nlinarith
    · push Not at hω2
      set b := Real.binetKernel ω
      have hb_pos : 0 < b := Real.binetKernel_pos hω
      have hinv : 1 / (Real.exp ω - 1) = 1 / ω - 1 / 2 + ω * b := by
        dsimp only [b]
        rw [Real.binetKernel_def]
        field_simp [hω.ne', hden.ne']
        ring
      have hn_eq : (n : ℝ) = (k : ℝ) * (1 + ω / 2 + ω ^ 2 * b) := by
        rw [← heq]
        have hrew : ω * Real.exp ω / (Real.exp ω - 1) = ω + ω * (1 / (Real.exp ω - 1)) := by
          field_simp [hden.ne']
          ring
        rw [hrew, hinv]
        field_simp [hω.ne']
        ring
      have h1_sub : 1 - ω / (Real.exp ω - 1) = ω / 2 - ω ^ 2 * b := by
        rw [div_eq_mul_one_div, hinv]
        field_simp [hω.ne']
        ring
      rw [hsub_cast, hn_eq, h1_sub]
      have halg : 2 * ((k : ℝ) * (1 + ω / 2 + ω ^ 2 * b) - (k : ℝ)) -
          (k : ℝ) * (1 + ω / 2 + ω ^ 2 * b) * (ω / 2 - ω ^ 2 * b) =
          (k : ℝ) * ω * ((2 - ω) / 4 + 3 * ω * b + ω ^ 3 * b ^ 2) := by ring
      have hpos : 0 ≤ (k : ℝ) * ω * ((2 - ω) / 4 + 3 * ω * b + ω ^ 3 * b ^ 2) := by positivity
      linarith
  exact ⟨hid, hlo, hhi⟩

/-! ### Small-difference asymptotic on `n - n ^ (1 / 3) ≤ k ≤ n` -/

private def coeffLe (f g : PowerSeries ℚ) : Prop :=
  ∀ m : ℕ, 0 ≤ PowerSeries.coeff m f ∧ PowerSeries.coeff m f ≤ PowerSeries.coeff m g

private lemma coeffLe_mul {f₁ g₁ f₂ g₂ : PowerSeries ℚ}
    (h1 : coeffLe f₁ g₁) (h2 : coeffLe f₂ g₂) : coeffLe (f₁ * f₂) (g₁ * g₂) := fun m ↦ by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine ⟨Finset.sum_nonneg fun p _ ↦ mul_nonneg (h1 p.1).1 (h2 p.2).1,
    Finset.sum_le_sum fun p _ ↦ mul_le_mul (h1 p.1).2 (h2 p.2).2 (h2 p.2).1
      ((h1 p.1).1.trans (h1 p.1).2)⟩

private lemma coeffLe_pow {f g : PowerSeries ℚ} (h : coeffLe f g) :
    ∀ r : ℕ, coeffLe (f ^ r) (g ^ r)
  | 0 => fun m ↦ by
    rw [pow_zero, pow_zero, PowerSeries.coeff_one]
    split_ifs <;> norm_num
  | r + 1 => by
    rw [pow_succ, pow_succ]
    exact coeffLe_mul (coeffLe_pow h r) h

private def expTailSeries : PowerSeries ℚ :=
  PowerSeries.mk fun m ↦ 1 / ((m + 2).factorial : ℚ)

private lemma exp_sub_one_eq_X_add_sq_mul_expTailSeries :
    PowerSeries.exp ℚ - 1 = PowerSeries.X + PowerSeries.X ^ 2 * expTailSeries := by
  ext m
  cases m with
  | zero => simp
  | succ m =>
    cases m with
    | zero =>
      simp [pow_two, mul_assoc, PowerSeries.coeff_succ_X_mul]
    | succ m =>
      simp [pow_two, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_X, expTailSeries]

private lemma coeffLe_expTailSeries :
    coeffLe expTailSeries ((1 / 2 : ℚ) • PowerSeries.exp ℚ) := fun m ↦ by
  simp only [expTailSeries, PowerSeries.coeff_mk, PowerSeries.coeff_smul, PowerSeries.coeff_exp,
    smul_eq_mul, Algebra.algebraMap_self, RingHom.id_apply]
  refine ⟨by positivity, ?_⟩
  have hle : 2 * m.factorial ≤ (m + 2).factorial := by
    have h2 : 2 ≤ (m + 2) * (m + 1) := by nlinarith
    rw [Nat.factorial_succ (m + 1), Nat.factorial_succ m, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ h2
  have hle_q : (2 : ℚ) * (m.factorial : ℚ) ≤ ((m + 2).factorial : ℚ) := by exact_mod_cast hle
  have hpos : (0 : ℚ) < 2 * (m.factorial : ℚ) := by positivity
  have hinv := one_div_le_one_div_of_le hpos hle_q
  simpa [one_div, mul_comm] using hinv

private lemma smul_exp_pow_coeff (c : ℚ) (r t : ℕ) :
    PowerSeries.coeff t ((c • PowerSeries.exp ℚ) ^ r) =
      c ^ r * (r : ℚ) ^ t / (t.factorial : ℚ) := by
  have hpow : (c • PowerSeries.exp ℚ) ^ r =
      (c ^ r) • PowerSeries.rescale (r : ℚ) (PowerSeries.exp ℚ) := by
    induction r with
    | zero =>
      ext m
      simp only [pow_zero, one_smul, PowerSeries.coeff_rescale, PowerSeries.coeff_one,
        PowerSeries.coeff_exp]
      cases m <;> simp
    | succ r ih =>
      rw [pow_succ, ih, pow_succ, smul_mul_smul_comm]
      congr 1
      refine PowerSeries.ext fun m ↦ ?_
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
      simp only [PowerSeries.coeff_rescale, PowerSeries.coeff_exp, Algebra.algebraMap_self,
        RingHom.id_apply]
      have hbinom : ((r : ℚ) + 1) ^ m / (m.factorial : ℚ) =
          ∑ p ∈ Finset.antidiagonal m,
            ((r : ℚ) ^ p.1 * (p.1.factorial : ℚ)⁻¹) * (p.2.factorial : ℚ)⁻¹ := by
        rw [add_pow, Finset.sum_div, ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun a b ↦ (r : ℚ) ^ a * 1 ^ b * (m.choose a : ℚ) / (m.factorial : ℚ))]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hp_eq : p.1 + p.2 = m := Finset.mem_antidiagonal.mp hp
        have hp_le : p.1 ≤ m := by omega
        have hch : (m.choose p.1 : ℚ) * (p.1.factorial : ℚ) * (p.2.factorial : ℚ) =
            (m.factorial : ℚ) := by
          have h := Nat.choose_mul_factorial_mul_factorial hp_le
          rw [show m - p.1 = p.2 by omega] at h
          exact_mod_cast h
        have hf1 : (p.1.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr p.1.factorial_ne_zero
        have hf2 : (p.2.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr p.2.factorial_ne_zero
        have hc : (m.choose p.1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hp_le).ne'
        rw [← hch, one_pow, mul_one]
        field_simp [hf1, hf2, hc]
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hbinom.symm
  rw [hpow, PowerSeries.coeff_smul, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, smul_eq_mul,
    Algebra.algebraMap_self, RingHom.id_apply, div_eq_mul_inv]
  ring

private lemma stirlingSecond_eq_sum_expTailSeries {n k : ℕ} (hk : k ≤ n) :
    (Nat.stirlingSecond n k : ℝ) =
      ((n.factorial : ℝ) / (k.factorial : ℝ)) *
        ∑ t ∈ Finset.range (n - k + 1),
          (k.choose (n - k - t) : ℝ) *
            ((PowerSeries.coeff t (expTailSeries ^ (n - k - t)) : ℚ) : ℝ) := by
  set d := n - k
  have hnk : k + d = n := Nat.add_sub_of_le hk
  have hid := congrArg (PowerSeries.coeff n)
    (PowerSeries.exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow (R := ℚ) k)
  rw [PowerSeries.coeff_smul, PowerSeries.coeff_stirlingSecondPow, smul_eq_mul,
    exp_sub_one_eq_X_add_sq_mul_expTailSeries, Algebra.algebraMap_self, RingHom.id_apply] at hid
  have hfactor : (PowerSeries.X + PowerSeries.X ^ 2 * expTailSeries) ^ k =
      PowerSeries.X ^ k * (1 + PowerSeries.X * expTailSeries) ^ k := by
    rw [← mul_pow]
    congr 1
    ring
  rw [hfactor, ← hnk, add_comm k d, PowerSeries.coeff_X_pow_mul, add_comm (1 : PowerSeries ℚ),
    add_pow, map_sum] at hid
  have htrunc : (∑ r ∈ Finset.range (k + 1),
        PowerSeries.coeff d ((PowerSeries.X * expTailSeries) ^ r * 1 ^ (k - r) *
          (k.choose r : PowerSeries ℚ))) =
      ∑ r ∈ Finset.range (d + 1),
        (k.choose r : ℚ) * PowerSeries.coeff (d - r) (expTailSeries ^ r) := by
    have hterm : ∀ r : ℕ,
        PowerSeries.coeff d ((PowerSeries.X * expTailSeries) ^ r * 1 ^ (k - r) *
          (k.choose r : PowerSeries ℚ)) =
          if r ≤ d then (k.choose r : ℚ) * PowerSeries.coeff (d - r) (expTailSeries ^ r)
          else 0 := fun r ↦ by
      rw [one_pow, mul_one, mul_pow, ← map_natCast (PowerSeries.C (R := ℚ)),
        mul_comm _ (PowerSeries.C _), PowerSeries.coeff_C_mul]
      by_cases hrd : r ≤ d
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hrd).elim]
        conv_lhs => rw [show d = (d - r) + r by omega]
        rw [PowerSeries.coeff_X_pow_mul]
      · rw [ite_eq_right_iff.mpr fun h ↦ (hrd h).elim]
        have hlt : d < r := by omega
        have hz : PowerSeries.coeff d (PowerSeries.X ^ r * expTailSeries ^ r) = 0 := by
          rw [PowerSeries.coeff_mul, Finset.sum_eq_zero]
          intro a ha
          have ha1 : a.1 ≤ d := by have := Finset.mem_antidiagonal.mp ha; omega
          rw [PowerSeries.coeff_X_pow, ite_eq_right_iff.mpr fun h ↦ by omega, zero_mul]
        rw [hz, mul_zero]
    simp_rw [hterm]
    by_cases hdk : d ≤ k
    · rw [← Finset.sum_filter]
      have hfil : (Finset.range (k + 1)).filter (fun r ↦ r ≤ d) = Finset.range (d + 1) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hfil]
    · have hfil : (Finset.range (k + 1)).filter (fun r ↦ r ≤ d) = Finset.range (k + 1) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [← Finset.sum_filter, hfil]
      have hsplit : Finset.range (d + 1) = Finset.range (k + 1) ∪ Finset.Ico (k + 1) (d + 1) := by
        ext r; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun r hr1 hr2 ↦ by
        simp only [Finset.mem_range, Finset.mem_Ico] at hr1 hr2; omega)]
      have hzero : ∑ r ∈ Finset.Ico (k + 1) (d + 1),
          (k.choose r : ℚ) * PowerSeries.coeff (d - r) (expTailSeries ^ r) = 0 :=
        Finset.sum_eq_zero fun r hr ↦ by
          have hgt : k < r := (Finset.mem_Ico.mp hr).1
          simp [Nat.choose_eq_zero_of_lt hgt]
      rw [hzero, add_zero]
  rw [htrunc, ← Finset.sum_range_reflect] at hid
  have hid_eq : ∑ t ∈ Finset.range (d + 1),
        (k.choose (d - t) : ℚ) * PowerSeries.coeff t (expTailSeries ^ (d - t)) =
      (k.factorial : ℚ) * ((n.stirlingSecond k : ℚ) / (n.factorial : ℚ)) := by
    rw [← hnk, add_comm k d, ← hid]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have ht_le : t ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    rw [Nat.add_sub_cancel, Nat.sub_sub_self ht_le]
  have hid_r := congrArg (Rat.cast (K := ℝ)) hid_eq
  push_cast at hid_r
  have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hn_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  field_simp [hk_ne, hn_ne] at hid_r ⊢
  linarith

private lemma prod_one_sub_ge_one_sub_sum {m : ℕ} (a : ℕ → ℝ)
    (ha0 : ∀ j < m, 0 ≤ a j) (ha1 : ∀ j < m, a j ≤ 1) :
    1 - ∑ j ∈ Finset.range m, a j ≤ ∏ j ∈ Finset.range m, (1 - a j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hprev := ih (fun j hj ↦ ha0 j (by omega)) (fun j hj ↦ ha1 j (by omega))
    have h1m : 0 ≤ 1 - a m := sub_nonneg.mpr (ha1 m (by omega))
    have hmul := mul_le_mul_of_nonneg_right hprev h1m
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range m, a j :=
      Finset.sum_nonneg fun j hj ↦ ha0 j (by have := Finset.mem_range.mp hj; omega)
    have ham_nn : 0 ≤ a m := ha0 m (by omega)
    nlinarith

private lemma sum_range_le_sq_div_two (m : ℕ) :
    (∑ j ∈ Finset.range m, (j : ℝ)) ≤ (m : ℝ) ^ 2 / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
    nlinarith

private lemma exp_two_le_eight : Real.exp 2 ≤ 8 := by
  have he1 : Real.exp 1 ≤ 3 := by
    have hb := Real.exp_bound' (by norm_num : (0 : ℝ) ≤ 1) (le_rfl : (1 : ℝ) ≤ 1)
      (by decide : 0 < 3)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, one_pow,
      factorial_zero, cast_one, div_one, factorial_one, factorial_two, cast_ofNat] at hb
    have hf3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [hf3] at hb
    linarith
  have he1_nn : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
  have h1 := Real.exp_bound' (by norm_num : (0 : ℝ) ≤ 1) (le_rfl : (1 : ℝ) ≤ 1)
    (by decide : 0 < 4)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, one_pow,
    factorial_zero, cast_one, div_one, factorial_one, factorial_two, cast_ofNat] at h1
  have hf3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
  have hf4 : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [hf3, hf4] at h1
  have he1' : Real.exp 1 ≤ 2.75 := by linarith
  calc Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ (2.75 : ℝ) ^ 2 := by nlinarith
    _ ≤ 8 := by norm_num

private lemma descFactorial_div_factorial_eq_choose_mul {n k m : ℕ} (hmk : m ≤ k)
    (hkd : n - k + m ≤ n) (hkn : k ≤ n) :
    ((n.factorial : ℝ) / (k.factorial : ℝ)) * (k.choose m : ℝ) =
      (n.descFactorial (n - k + m) : ℝ) / (m.factorial : ℝ) := by
  have hch := Nat.choose_mul_factorial_mul_factorial hmk
  have hsub : k - m = n - (n - k + m) := by omega
  rw [hsub] at hch
  have hdesc_mul : n.descFactorial (n - k + m) * (n - (n - k + m)).factorial = n.factorial := by
    rw [Nat.descFactorial_eq_div hkd]
    exact Nat.div_mul_cancel (Nat.factorial_dvd_factorial (Nat.sub_le n (n - k + m)))
  have hch_r : (k.choose m : ℝ) * (m.factorial : ℝ) * ((n - (n - k + m)).factorial : ℝ) =
      (k.factorial : ℝ) := by exact_mod_cast hch
  have hdesc_r : (n.descFactorial (n - k + m) : ℝ) * ((n - (n - k + m)).factorial : ℝ) =
      (n.factorial : ℝ) := by exact_mod_cast hdesc_mul
  have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  rw [div_mul_eq_mul_div, eq_div_iff hm_ne, div_mul_eq_mul_div, div_eq_iff hk_ne]
  calc (n.factorial : ℝ) * (k.choose m : ℝ) * (m.factorial : ℝ)
      = (n.descFactorial (n - k + m) : ℝ) * ((n - (n - k + m)).factorial : ℝ) *
          (k.choose m : ℝ) * (m.factorial : ℝ) := by rw [hdesc_r]
    _ = (n.descFactorial (n - k + m) : ℝ) *
          ((k.choose m : ℝ) * (m.factorial : ℝ) * ((n - (n - k + m)).factorial : ℝ)) := by ring
    _ = (n.descFactorial (n - k + m) : ℝ) * (k.factorial : ℝ) := by rw [hch_r]

/-- Uniform small-difference asymptotic for Stirling numbers of the second kind: on
`n - n ^ (1 / 3) ≤ k ≤ n` (`1 ≤ n`), `S(n, k)` equals
`(1 / 2 ^ (n - k)) * n ^ (2 * (n - k)) / (n - k)!` up to a relative error bounded by
`C * n ^ (-1 / 3)`. -/
theorem exists_stirlingSecond_smallDiff_relErr_le :
    ∃ C > (0 : ℝ), ∀ n k : ℕ, 1 ≤ n → k ≤ n →
      (n : ℝ) - (n : ℝ) ^ ((1 : ℝ) / 3) ≤ (k : ℝ) →
      |(Nat.stirlingSecond n k : ℝ) /
          ((1 / 2 ^ (n - k)) * ((n : ℝ) ^ (2 * (n - k)) / ((n - k).factorial : ℝ))) - 1| ≤
        C * (n : ℝ) ^ (-(1 : ℝ) / 3) := by
  refine ⟨18, by positivity, fun n k hn hkn hk_lo ↦ ?_⟩
  set d := n - k with hd_def
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hrpow_pos : 0 < (n : ℝ) ^ (-(1 : ℝ) / 3) := Real.rpow_pos_of_pos hn_pos _
  rcases Nat.eq_zero_or_pos d with hd0 | hd_pos
  · have hkn_eq : k = n := by omega
    subst hkn_eq
    rw [hd0, Nat.stirlingSecond_self]
    norm_num
    positivity
  have hd1_le : 1 ≤ d := hd_pos
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hk0 : k = 0 := by omega
    subst hk0
    norm_num
  · have hd_le_rpow : (d : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := by
      have hsub : (d : ℝ) = (n : ℝ) - (k : ℝ) := by rw [hd_def, Nat.cast_sub hkn]
      linarith
    have hd_cube : d ^ 3 ≤ n := by
      have h3 : ((d : ℝ) ^ 3) ≤ ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 :=
        pow_le_pow_left₀ (Nat.cast_nonneg d) hd_le_rpow 3
      have hr3 : ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = (n : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
        norm_num
      rw [hr3] at h3
      exact_mod_cast h3
    have h2d_le : 2 * d ≤ n := by
      rcases eq_or_lt_of_le hd1_le with hd1 | hd2
      · omega
      · have hsq : 2 ≤ d * d := by nlinarith
        have hmul : 2 * d ≤ d ^ 3 := by
          calc 2 * d ≤ (d * d) * d := Nat.mul_le_mul_right d hsq
            _ = d ^ 3 := by ring
        omega
    have hdk : d ≤ k := by omega
    set M : ℝ := (1 / 2 ^ d) * ((n : ℝ) ^ (2 * d) / (d.factorial : ℝ))
    have hM_pos : 0 < M := by
      dsimp only [M]
      positivity
    rw [stirlingSecond_eq_sum_expTailSeries hkn, ← hd_def]
    have hsplit : Finset.range (d + 1) = insert 0 (Finset.Icc 1 d) := by
      ext t; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp), mul_add, add_div]
    set T0 : ℝ := ((n.factorial : ℝ) / (k.factorial : ℝ)) *
      ((k.choose (d - 0) : ℝ) * ((PowerSeries.coeff 0 (expTailSeries ^ (d - 0)) : ℚ) : ℝ))
    set Trest : ℝ := ((n.factorial : ℝ) / (k.factorial : ℝ)) *
      ∑ t ∈ Finset.Icc 1 d,
        (k.choose (d - t) : ℝ) * ((PowerSeries.coeff t (expTailSeries ^ (d - t)) : ℚ) : ℝ)
    have hT0_eq : T0 / M = ∏ j ∈ Finset.range (2 * d), (1 - (j : ℝ) / (n : ℝ)) := by
      have hc0 : PowerSeries.coeff 0 (expTailSeries ^ d) = (1 / 2 : ℚ) ^ d := by
        rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow]
        have hc : PowerSeries.constantCoeff expTailSeries = 1 / 2 := by
          rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, expTailSeries, PowerSeries.coeff_mk]
          norm_num
        rw [hc]
      have hch_fac : ((n.factorial : ℝ) / (k.factorial : ℝ)) * (k.choose d : ℝ) =
          (n.descFactorial (2 * d) : ℝ) / (d.factorial : ℝ) := by
        have h := descFactorial_div_factorial_eq_choose_mul hdk (by omega) hkn
        rwa [show n - k + d = 2 * d by omega] at h
      have hprod_desc : (n.descFactorial (2 * d) : ℝ) =
          (n : ℝ) ^ (2 * d) * ∏ j ∈ Finset.range (2 * d), (1 - (j : ℝ) / (n : ℝ)) := by
        have hconst : (n : ℝ) ^ (2 * d) = ∏ _j ∈ Finset.range (2 * d), (n : ℝ) := by
          rw [Finset.prod_const, Finset.card_range]
        rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod, hconst, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hj_lt : j < 2 * d := Finset.mem_range.mp hj
        rw [Nat.cast_sub (by omega : j ≤ n)]
        field_simp [hn_pos.ne']
      dsimp only [T0, M]
      rw [Nat.sub_zero, hc0]
      push_cast
      rw [← mul_assoc, hch_fac, hprod_desc]
      have hd_ne : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr d.factorial_ne_zero
      have hn_pow_ne : (n : ℝ) ^ (2 * d) ≠ 0 := pow_ne_zero _ hn_pos.ne'
      have h2_ne : (2 : ℝ) ^ d ≠ 0 := pow_ne_zero _ two_ne_zero
      rw [one_div_pow]
      field_simp [hd_ne, hn_pow_ne, h2_ne]
    have hd_sq_div : (d : ℝ) ^ 2 / (n : ℝ) ≤ (n : ℝ) ^ (-(1 : ℝ) / 3) := by
      have hsq : (d : ℝ) ^ 2 ≤ ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg d) hd_le_rpow 2
      rw [div_le_iff₀ hn_pos]
      calc (d : ℝ) ^ 2 ≤ ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 := hsq
        _ = (n : ℝ) ^ ((2 : ℝ) / 3) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
        _ = (n : ℝ) ^ (-(1 : ℝ) / 3) * (n : ℝ) ^ (1 : ℝ) := by
          rw [← Real.rpow_add hn_pos]; norm_num
        _ = (n : ℝ) ^ (-(1 : ℝ) / 3) * (n : ℝ) := by rw [Real.rpow_one]
    have hT0_err : |T0 / M - 1| ≤ 2 * (n : ℝ) ^ (-(1 : ℝ) / 3) := by
      rw [hT0_eq]
      have hprod_le : ∏ j ∈ Finset.range (2 * d), (1 - (j : ℝ) / (n : ℝ)) ≤ 1 :=
        Finset.prod_le_one₀ (fun j hj ↦ by
          have hj_lt : j < 2 * d := Finset.mem_range.mp hj
          have hj_le : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : j ≤ n)
          exact sub_nonneg.mpr ((div_le_one hn_pos).mpr hj_le))
          (fun j _ ↦ sub_le_self 1 (div_nonneg (Nat.cast_nonneg j) hn_pos.le))
      have hprod_ge : 1 - 2 * ((d : ℝ) ^ 2 / (n : ℝ)) ≤
          ∏ j ∈ Finset.range (2 * d), (1 - (j : ℝ) / (n : ℝ)) := by
        have hw := prod_one_sub_ge_one_sub_sum (m := 2 * d) (fun j ↦ (j : ℝ) / (n : ℝ))
          (fun j _ ↦ div_nonneg (Nat.cast_nonneg j) hn_pos.le)
          (fun j hj ↦ by
            have hj_le : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : j ≤ n)
            exact (div_le_one hn_pos).mpr hj_le)
        have hsum_le : ∑ j ∈ Finset.range (2 * d), (j : ℝ) / (n : ℝ) ≤
            2 * ((d : ℝ) ^ 2 / (n : ℝ)) := by
          rw [← Finset.sum_div, ← mul_div_assoc]
          refine div_le_div_of_nonneg_right ?_ hn_pos.le
          have hs := sum_range_le_sq_div_two (2 * d)
          push_cast at hs
          linarith
        linarith
      rw [abs_sub_le_iff]
      exact ⟨by linarith, by linarith⟩
    have hTrest_nn : 0 ≤ Trest / M := by
      refine div_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ ↦ ?_)) hM_pos.le
      have hc := (coeffLe_pow coeffLe_expTailSeries (d - t) t).1
      exact mul_nonneg (Nat.cast_nonneg _) (by exact_mod_cast hc)
    have hTrest_le : Trest / M ≤ 16 * (n : ℝ) ^ (-(1 : ℝ) / 3) := by
      set x : ℝ := 2 * ((d : ℝ) ^ 2 / (n : ℝ))
      have hx_nn : 0 ≤ x := by positivity
      have hx_le : x ≤ 2 * (n : ℝ) ^ (-(1 : ℝ) / 3) := by
        dsimp only [x]; linarith
      have hx_le2 : x ≤ 2 := by
        have hr_le1 : (n : ℝ) ^ (-(1 : ℝ) / 3) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (by norm_num)
        linarith
      have hterm_le : ∀ t ∈ Finset.Icc 1 d,
          (((n.factorial : ℝ) / (k.factorial : ℝ)) *
            ((k.choose (d - t) : ℝ) *
              ((PowerSeries.coeff t (expTailSeries ^ (d - t)) : ℚ) : ℝ))) / M ≤
            x ^ t / (t.factorial : ℝ) := fun t ht ↦ by
        obtain ⟨ht1, htd⟩ := Finset.mem_Icc.mp ht
        set r := d - t
        have hc_hi : ((PowerSeries.coeff t (expTailSeries ^ r) : ℚ) : ℝ) ≤
            (1 / 2 : ℝ) ^ r * (r : ℝ) ^ t / (t.factorial : ℝ) := by
          have hq := (coeffLe_pow coeffLe_expTailSeries r t).2
          rw [smul_exp_pow_coeff] at hq
          have hq_r := Rat.cast_mono (K := ℝ) hq
          push_cast at hq_r
          exact hq_r
        have hrk : r ≤ k := by omega
        have hdr_le : d + r ≤ n := by omega
        have hch_le : ((n.factorial : ℝ) / (k.factorial : ℝ)) * (k.choose r : ℝ) ≤
            (n : ℝ) ^ (d + r) / (r.factorial : ℝ) := by
          have heq_desc := descFactorial_div_factorial_eq_choose_mul hrk
            (by omega : n - k + r ≤ n) hkn
          rw [← hd_def] at heq_desc
          rw [heq_desc]
          exact div_le_div_of_nonneg_right
            (by exact_mod_cast Nat.descFactorial_le_pow n (d + r)) (Nat.cast_nonneg _)
        have hdfac_le : (d.factorial : ℝ) / (r.factorial : ℝ) ≤ (d : ℝ) ^ t := by
          have hdesc_d : d.descFactorial t * r.factorial = d.factorial := by
            rw [Nat.descFactorial_eq_div htd]
            exact Nat.div_mul_cancel (Nat.factorial_dvd_factorial (Nat.sub_le d t))
          have hr_pos : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr r.factorial_pos
          rw [div_le_iff₀ hr_pos]
          calc (d.factorial : ℝ) = (d.descFactorial t : ℝ) * (r.factorial : ℝ) := by
                exact_mod_cast hdesc_d.symm
            _ ≤ (d : ℝ) ^ t * (r.factorial : ℝ) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.descFactorial_le_pow d t)
                  hr_pos.le
        have hr_pow_le : (r : ℝ) ^ t ≤ (d : ℝ) ^ t :=
          pow_le_pow_left₀ (Nat.cast_nonneg r) (by exact_mod_cast (by omega : r ≤ d)) t
        have hc_nn : 0 ≤ ((PowerSeries.coeff t (expTailSeries ^ r) : ℚ) : ℝ) := by
          exact_mod_cast (coeffLe_pow coeffLe_expTailSeries r t).1
        have hprod_le : (((n.factorial : ℝ) / (k.factorial : ℝ)) *
            ((k.choose r : ℝ) * ((PowerSeries.coeff t (expTailSeries ^ r) : ℚ) : ℝ))) / M ≤
            (((n : ℝ) ^ (d + r) / (r.factorial : ℝ)) *
              ((1 / 2 : ℝ) ^ r * (d : ℝ) ^ t / (t.factorial : ℝ))) / M := by
          refine div_le_div_of_nonneg_right ?_ hM_pos.le
          rw [← mul_assoc]
          refine mul_le_mul hch_le ?_ hc_nn (by positivity)
          exact hc_hi.trans (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hr_pow_le (by positivity)) (Nat.cast_nonneg _))
        refine hprod_le.trans ?_
        have hpow_n : (n : ℝ) ^ (2 * d) = (n : ℝ) ^ (d + r) * (n : ℝ) ^ t := by
          rw [← pow_add]; congr 1; omega
        have hpow_2 : (2 : ℝ) ^ d = (2 : ℝ) ^ r * (2 : ℝ) ^ t := by
          rw [← pow_add]; congr 1; omega
        dsimp only [M, x]
        rw [hpow_n, hpow_2, one_div_pow]
        have hr_ne : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
        have hd_ne : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr d.factorial_ne_zero
        have ht_pos : (0 : ℝ) < (t.factorial : ℝ) := Nat.cast_pos.mpr t.factorial_pos
        have hn_dr_ne : (n : ℝ) ^ (d + r) ≠ 0 := pow_ne_zero _ hn_pos.ne'
        have hn_t_pos : (0 : ℝ) < (n : ℝ) ^ t := pow_pos hn_pos t
        have h2r_ne : (2 : ℝ) ^ r ≠ 0 := pow_ne_zero _ two_ne_zero
        have h2t_ne : (2 : ℝ) ^ t ≠ 0 := pow_ne_zero _ two_ne_zero
        have halg : (((n : ℝ) ^ (d + r) / (r.factorial : ℝ)) *
            ((1 / (2 : ℝ) ^ r) * (d : ℝ) ^ t / (t.factorial : ℝ))) /
            (1 / ((2 : ℝ) ^ r * (2 : ℝ) ^ t) *
              ((n : ℝ) ^ (d + r) * (n : ℝ) ^ t / (d.factorial : ℝ))) =
            ((d.factorial : ℝ) / (r.factorial : ℝ)) *
              ((2 : ℝ) ^ t * (d : ℝ) ^ t / ((n : ℝ) ^ t * (t.factorial : ℝ))) := by
          field_simp [hr_ne, hd_ne, ht_pos.ne', hn_dr_ne, hn_t_pos.ne', h2r_ne, h2t_ne]
        rw [halg]
        have hgoal_rew : (2 * ((d : ℝ) ^ 2 / (n : ℝ))) ^ t / (t.factorial : ℝ) =
            (d : ℝ) ^ t *
              ((2 : ℝ) ^ t * (d : ℝ) ^ t / ((n : ℝ) ^ t * (t.factorial : ℝ))) := by
          rw [mul_pow, div_pow, ← pow_mul]
          field_simp [ht_pos.ne', hn_t_pos.ne']
          ring
        rw [hgoal_rew]
        exact mul_le_mul_of_nonneg_right hdfac_le (by positivity)
      have hsum_Icc : Trest / M ≤ ∑ t ∈ Finset.Icc 1 d, x ^ t / (t.factorial : ℝ) := by
        dsimp only [Trest]
        rw [Finset.mul_sum, Finset.sum_div]
        exact Finset.sum_le_sum hterm_le
      have hsum_exp : ∑ t ∈ Finset.Icc 1 d, x ^ t / (t.factorial : ℝ) ≤ Real.exp x - 1 := by
        have h1 := Real.sum_le_exp_of_nonneg hx_nn (d + 1)
        have hsp : Finset.range (d + 1) = insert 0 (Finset.Icc 1 d) := by
          ext t; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hsp, Finset.sum_insert (by simp)] at h1
        simp only [pow_zero, factorial_zero, cast_one, div_one] at h1
        linarith
      have hexp_sub : Real.exp x - 1 ≤ 8 * x := by
        have hmv : Real.exp x - 1 ≤ x * Real.exp x := by
          have h := Real.add_one_le_exp (-x)
          have hm : Real.exp x * Real.exp (-x) = 1 := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          nlinarith [Real.exp_pos x]
        have hexp2 : Real.exp x ≤ 8 := (Real.exp_le_exp.mpr hx_le2).trans exp_two_le_eight
        nlinarith
      linarith
    have htri : |T0 / M + Trest / M - 1| ≤ |T0 / M - 1| + |Trest / M| := by
      have : T0 / M + Trest / M - 1 = (T0 / M - 1) + Trest / M := by ring
      rw [this]
      exact abs_add_le _ _
    rw [abs_of_nonneg hTrest_nn] at htri
    linarith

end Nat
