/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Ratio
public import TauCeti.Probability.Distributions.VonMisesFisher.Moments

/-!
# Modified Bessel Ratio Bounds, Directional Moments, and Relative Entropy of von Mises–Fisher Laws

This module develops dimension-scaled bounds for the modified Bessel ratio `Real.besselIRatio`,
directional first and second moments of `TauCeti.Probability.vonMisesFisherMeasure` across all
nonnegative (respectively all real) concentrations, and closed-form formulas and sharp upper bounds
for the Kullback–Leibler divergence `InformationTheory.klDiv` between same-concentration von
Mises–Fisher laws on the unit sphere `Metric.sphere (0 : E) 1`. All results are proved
unconditionally under standard Lean axioms.

## Main results

* `Real.two_thirds_lt_sqrt_mul_besselIRatio`, `Real.sqrt_mul_besselIRatio_lt_one`:
  for every `d ≥ 1`, `2 / 3 < √d * besselIRatio (d / 2 - 1) √d < 1`.
* `ProbabilityTheory.integral_inner_vonMisesFisherMeasure`:
  for `2 ≤ finrank ℝ E` and `0 ≤ κ`, `∫ x, ⟪u, x⟫ ∂vonMisesFisherMeasure m κ` equals
  `besselIRatio (d / 2 - 1) κ * ⟪u, m⟫`.
* `ProbabilityTheory.integral_sq_inner_vonMisesFisherMeasure_le`:
  for every `κ : ℝ` and `u : E`, `∫ x, ⟪x, u⟫ ^ 2 ∂vonMisesFisherMeasure m κ ≤ ‖u‖ ^ 2`.
* `InformationTheory.klDiv_vonMisesFisherMeasure_ne_top`,
  `InformationTheory.toReal_klDiv_vonMisesFisherMeasure`,
  `InformationTheory.klDiv_vonMisesFisherMeasure`,
  `InformationTheory.toReal_klDiv_vonMisesFisherMeasure_le`,
  `InformationTheory.toReal_klDiv_vonMisesFisherMeasure_sqrt_dim_le`:
  finiteness, exact closed form `κ * A_{d/2-1}(κ) * ⟪m₁ - m₀, m₁⟫`, diameter bound
  `2 * κ * A_{d/2-1}(κ)`, and strict bound `< 2` at `κ = √d`.
* `InformationTheory.exists_nontrivial_klDiv_vonMisesFisherMeasure_witness`:
  planar opposite-pole witness on `EuclideanSpace ℝ (Fin 2)` at concentration `√2` satisfying
  `4 / 3 < klDiv.toReal < 2`.

## References

* D. E. Amos, *Computation of Modified Bessel Functions and Their Ratios*, Math. Comp. (1974),
  `doi:10.1090/s0025-5718-1974-0333287-7`.
* L. D. Brown, *Fundamentals of Statistical Exponential Families with Applications in Statistical
  Decision Theory*, IMS Lecture Notes—Monograph Series, Vol. 9, Institute of Mathematical
  Statistics, 1986, `doi:10.1214/lnms/1215466757`.
* K. V. Mardia and P. E. Jupp, *Directional Statistics*, Wiley, 1999,
  `doi:10.1002/9780470316979`.
* J. Segura, *Bounds for ratios of modified Bessel functions and associated Turán-type
  inequalities*, J. Math. Anal. Appl. (2010), `doi:10.1016/j.jmaa.2010.09.030`.

## Tags

von Mises–Fisher distribution, modified Bessel ratio, Kullback–Leibler divergence,
relative entropy, directional statistics
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Real Set Filter
open scoped ENNReal Nat InnerProductSpace

/-! ### 1. Dimension-scaled modified Bessel ratio bounds -/

namespace Real

private def besselSqrtNumTerm (d m : ℕ) : ℝ :=
  √(d : ℝ) * (√(d : ℝ) / 2) ^ (2 * (m : ℝ) + (d : ℝ) / 2) /
    ((m ! : ℝ) * Gamma ((m : ℝ) + (d : ℝ) / 2 + 1))

private def besselSqrtDenTerm (d m : ℕ) : ℝ :=
  (√(d : ℝ) / 2) ^ (2 * (m : ℝ) + ((d : ℝ) / 2 - 1)) /
    ((m ! : ℝ) * Gamma ((m : ℝ) + (d : ℝ) / 2))

private lemma hasSum_besselSqrtNumTerm {d : ℕ} :
    HasSum (besselSqrtNumTerm d) (√(d : ℝ) * besselI ((d : ℝ) / 2) √(d : ℝ)) := by
  have h := (hasSum_besselI ((d : ℝ) / 2) √(d : ℝ)).mul_left √(d : ℝ)
  refine h.congr_fun fun m ↦ ?_
  simp only [besselSqrtNumTerm]
  ring

private lemma hasSum_besselSqrtDenTerm {d : ℕ} :
    HasSum (besselSqrtDenTerm d) (besselI ((d : ℝ) / 2 - 1) √(d : ℝ)) := by
  refine (hasSum_besselI ((d : ℝ) / 2 - 1) √(d : ℝ)).congr_fun fun m ↦ ?_
  simp only [besselSqrtDenTerm, show (m : ℝ) + ((d : ℝ) / 2 - 1) + 1 = (m : ℝ) + (d : ℝ) / 2 by
    ring]

private lemma besselI_dim_half_sub_one_sqrt_pos {d : ℕ} (hd : 1 ≤ d) :
    0 < besselI ((d : ℝ) / 2 - 1) √(d : ℝ) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hν : -1 < (d : ℝ) / 2 - 1 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  exact besselI_pos hν (sqrt_pos.mpr hd_pos)

private lemma besselSqrtDenTerm_pos {d : ℕ} (hd : 1 ≤ d) (m : ℕ) :
    0 < besselSqrtDenTerm d m := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hmd_pos : 0 < (m : ℝ) + (d : ℝ) / 2 :=
    add_pos_of_nonneg_of_pos (Nat.cast_nonneg m) (half_pos hd_pos)
  exact div_pos (rpow_pos_of_pos (half_pos (sqrt_pos.mpr hd_pos)) _)
    (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos m)) (Gamma_pos_of_pos hmd_pos))

private lemma besselSqrtNumTerm_eq_mul_den {d : ℕ} (hd : 1 ≤ d) (m : ℕ) :
    besselSqrtNumTerm d m =
      ((d : ℝ) / 2) / ((m : ℝ) + (d : ℝ) / 2) * besselSqrtDenTerm d m := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hx : 0 < √(d : ℝ) / 2 := half_pos (sqrt_pos.mpr hd_pos)
  have hmd_pos : 0 < (m : ℝ) + (d : ℝ) / 2 :=
    add_pos_of_nonneg_of_pos (Nat.cast_nonneg m) (half_pos hd_pos)
  have hm_ne : (m ! : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos m)).ne'
  have hΓ_ne : Gamma ((m : ℝ) + (d : ℝ) / 2) ≠ 0 := (Gamma_pos_of_pos hmd_pos).ne'
  have hpow :
      (√(d : ℝ) / 2) ^ (2 * (m : ℝ) + (d : ℝ) / 2) =
        (√(d : ℝ) / 2) ^ (2 * (m : ℝ) + ((d : ℝ) / 2 - 1)) * (√(d : ℝ) / 2) := by
    calc
      (√(d : ℝ) / 2) ^ (2 * (m : ℝ) + (d : ℝ) / 2)
          = (√(d : ℝ) / 2) ^ ((2 * (m : ℝ) + ((d : ℝ) / 2 - 1)) + 1) := by
            congr 1; ring
      _ = (√(d : ℝ) / 2) ^ (2 * (m : ℝ) + ((d : ℝ) / 2 - 1)) * (√(d : ℝ) / 2) := by
            rw [rpow_add hx, rpow_one]
  have hsq : √(d : ℝ) ^ 2 = (d : ℝ) := sq_sqrt hd_pos.le
  unfold besselSqrtNumTerm besselSqrtDenTerm
  rw [hpow, Gamma_add_one hmd_pos.ne']
  field_simp [hm_ne, hΓ_ne, hmd_pos.ne']
  rw [hsq]

private lemma besselSqrtNumTerm_eq_two_mul_succ {d : ℕ} (hd : 1 ≤ d) (m : ℕ) :
    besselSqrtNumTerm d m = 2 * ((m : ℝ) + 1) * besselSqrtDenTerm d (m + 1) := by
  have hx : 0 < √(d : ℝ) / 2 := half_pos (sqrt_pos.mpr (Nat.cast_pos.mpr hd))
  have hm1_ne : ((m : ℝ) + 1) ≠ 0 := (add_pos_of_nonneg_of_pos (Nat.cast_nonneg m) zero_lt_one).ne'
  have hm_ne : (m ! : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos m)).ne'
  have hmd1_pos : 0 < (m : ℝ) + (d : ℝ) / 2 + 1 :=
    add_pos_of_nonneg_of_pos
      (add_nonneg (Nat.cast_nonneg m) (half_pos (Nat.cast_pos.mpr hd)).le) zero_lt_one
  have hΓ_ne : Gamma ((m : ℝ) + (d : ℝ) / 2 + 1) ≠ 0 := (Gamma_pos_of_pos hmd1_pos).ne'
  have hpow :
      (√(d : ℝ) / 2) ^ (2 * ((m + 1 : ℕ) : ℝ) + ((d : ℝ) / 2 - 1)) =
        (√(d : ℝ) / 2) ^ (2 * (m : ℝ) + (d : ℝ) / 2) * (√(d : ℝ) / 2) := by
    calc
      (√(d : ℝ) / 2) ^ (2 * ((m + 1 : ℕ) : ℝ) + ((d : ℝ) / 2 - 1))
          = (√(d : ℝ) / 2) ^ ((2 * (m : ℝ) + (d : ℝ) / 2) + 1) := by
            congr 1; push_cast; ring
      _ = (√(d : ℝ) / 2) ^ (2 * (m : ℝ) + (d : ℝ) / 2) * (√(d : ℝ) / 2) := by
            rw [rpow_add hx, rpow_one]
  have hfac : (((m + 1)! : ℕ) : ℝ) = ((m : ℝ) + 1) * (m ! : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have harg : ((m + 1 : ℕ) : ℝ) + (d : ℝ) / 2 = (m : ℝ) + (d : ℝ) / 2 + 1 := by
    push_cast
    ring
  unfold besselSqrtNumTerm besselSqrtDenTerm
  rw [hpow, hfac, harg]
  field_simp [hm1_ne, hm_ne, hΓ_ne]

/-- For every dimension `d ≥ 1`, `2 / 3 < √d * besselIRatio (d / 2 - 1) √d`. -/
theorem two_thirds_lt_sqrt_mul_besselIRatio {d : ℕ} (hd : 1 ≤ d) :
    (2 / 3 : ℝ) < √(d : ℝ) * besselIRatio ((d : ℝ) / 2 - 1) √(d : ℝ) := by
  have hx_pos : 0 < √(d : ℝ) := sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  have hI_pos : 0 < besselI ((d : ℝ) / 2 - 1) √(d : ℝ) := besselI_dim_half_sub_one_sqrt_pos hd
  rw [besselIRatio_eq_div _ hx_pos, show (d : ℝ) / 2 - 1 + 1 = (d : ℝ) / 2 by ring,
    ← mul_div_assoc, lt_div_iff₀ hI_pos]
  -- Step 1: split off the matching leading terms of both power series.
  have hW_tail : HasSum (fun m ↦ besselSqrtNumTerm d (m + 1))
      (√(d : ℝ) * besselI ((d : ℝ) / 2) √(d : ℝ) - besselSqrtNumTerm d 0) := by
    simpa [Finset.sum_range_one] using
      (hasSum_nat_add_iff' (f := besselSqrtNumTerm d) 1).mpr hasSum_besselSqrtNumTerm
  have hV_scaled : HasSum (fun m ↦ (2 / 3 : ℝ) * besselSqrtDenTerm d m)
      ((2 / 3 : ℝ) * besselI ((d : ℝ) / 2 - 1) √(d : ℝ)) :=
    hasSum_besselSqrtDenTerm.mul_left (2 / 3)
  have hV_tail : HasSum (fun m ↦ (2 / 3 : ℝ) * besselSqrtDenTerm d (m + 2))
      ((2 / 3 : ℝ) * besselI ((d : ℝ) / 2 - 1) √(d : ℝ) -
        ((2 / 3 : ℝ) * besselSqrtDenTerm d 0 + (2 / 3 : ℝ) * besselSqrtDenTerm d 1)) := by
    simpa [Finset.sum_range_succ, add_comm] using
      (hasSum_nat_add_iff' (f := fun m ↦ (2 / 3 : ℝ) * besselSqrtDenTerm d m) 2).mpr hV_scaled
  have hW0_eq_V0 : besselSqrtNumTerm d 0 = besselSqrtDenTerm d 0 := by
    rw [besselSqrtNumTerm_eq_mul_den hd 0, Nat.cast_zero, zero_add, div_self (by positivity),
      one_mul]
  have hV0_eq_two_V1 : besselSqrtDenTerm d 0 = 2 * besselSqrtDenTerm d 1 := by
    have h := besselSqrtNumTerm_eq_two_mul_succ hd 0
    rw [Nat.cast_zero, zero_add, mul_one, zero_add] at h
    exact hW0_eq_V0.symm.trans h
  have hhead : (2 / 3 : ℝ) * besselSqrtDenTerm d 0 + (2 / 3 : ℝ) * besselSqrtDenTerm d 1 =
      besselSqrtNumTerm d 0 := by
    linarith [hW0_eq_V0, hV0_eq_two_V1]
  -- Step 2: compare shifted tail terms strictly term-by-term.
  have hlt_term : ∀ m : ℕ,
      (2 / 3 : ℝ) * besselSqrtDenTerm d (m + 2) < besselSqrtNumTerm d (m + 1) := by
    intro m
    have hm_pos := besselSqrtDenTerm_pos hd (m + 2)
    have hstep := besselSqrtNumTerm_eq_two_mul_succ hd (m + 1)
    have hm_ge : (2 / 3 : ℝ) < 2 * (((m + 1 : ℕ) : ℝ) + 1) := by
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) m]
    rw [hstep]
    exact mul_lt_mul_of_pos_right hm_ge hm_pos
  have hsum_lt := hasSum_lt (fun m ↦ (hlt_term m).le) (hlt_term 0) hV_tail hW_tail
  linarith [hhead]

/-- For every dimension `d ≥ 1`, `√d * besselIRatio (d / 2 - 1) √d < 1`. -/
theorem sqrt_mul_besselIRatio_lt_one {d : ℕ} (hd : 1 ≤ d) :
    √(d : ℝ) * besselIRatio ((d : ℝ) / 2 - 1) √(d : ℝ) < 1 := by
  have hx_pos : 0 < √(d : ℝ) := sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  have hI_pos : 0 < besselI ((d : ℝ) / 2 - 1) √(d : ℝ) := besselI_dim_half_sub_one_sqrt_pos hd
  rw [besselIRatio_eq_div _ hx_pos, show (d : ℝ) / 2 - 1 + 1 = (d : ℝ) / 2 by ring,
    ← mul_div_assoc, div_lt_one hI_pos]
  have hle : ∀ m : ℕ, besselSqrtNumTerm d m ≤ besselSqrtDenTerm d m := by
    intro m
    have hm_pos := besselSqrtDenTerm_pos hd m
    rw [besselSqrtNumTerm_eq_mul_den hd m]
    have hratio : ((d : ℝ) / 2) / ((m : ℝ) + (d : ℝ) / 2) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])
        (add_pos_of_nonneg_of_pos (Nat.cast_nonneg m) (half_pos (Nat.cast_pos.mpr hd))).le
    exact (mul_le_mul_of_nonneg_right hratio hm_pos.le).trans_eq (one_mul _)
  have h1 : besselSqrtNumTerm d 1 < besselSqrtDenTerm d 1 := by
    have hm_pos := besselSqrtDenTerm_pos hd 1
    rw [besselSqrtNumTerm_eq_mul_den hd 1]
    have hratio : ((d : ℝ) / 2) / (((1 : ℕ) : ℝ) + (d : ℝ) / 2) < 1 :=
      (div_lt_one (add_pos_of_nonneg_of_pos (Nat.cast_nonneg 1)
        (half_pos (Nat.cast_pos.mpr hd)))).mpr (by push_cast; linarith)
    exact (mul_lt_mul_of_pos_right hratio hm_pos).trans_eq (one_mul _)
  exact hasSum_lt hle h1 hasSum_besselSqrtNumTerm hasSum_besselSqrtDenTerm

end Real

/-! ### 2. Directional moments of von Mises–Fisher laws -/

namespace ProbabilityTheory

section VonMisesFisherMoments

open TauCeti.Probability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- For `2 ≤ finrank ℝ E` and `0 ≤ κ`, the expectation of any linear functional `x ↦ ⟪u, x⟫`
under `vonMisesFisherMeasure m κ` equals `Real.besselIRatio (finrank ℝ E / 2 - 1) κ * ⟪u, m⟫`. -/
theorem integral_inner_vonMisesFisherMeasure (hd : 2 ≤ Module.finrank ℝ E)
    (m : Metric.sphere (0 : E) 1) {κ : ℝ} (hκ : 0 ≤ κ) (u : E) :
    ∫ x : Metric.sphere (0 : E) 1, ⟪u, (x : E)⟫_ℝ ∂vonMisesFisherMeasure m κ =
      Real.besselIRatio ((Module.finrank ℝ E : ℝ) / 2 - 1) κ * ⟪u, (m : E)⟫_ℝ := by
  have hint : Integrable ((↑) : sphere (0 : E) 1 → E) (vonMisesFisherMeasure m κ) := by
    rw [vonMisesFisherMeasure_of_nonneg m hκ]
    exact (memLp_coe_vonMisesFisherNaturalMeasure _ 1).integrable le_rfl
  rw [integral_inner hint]
  rcases hκ.eq_or_lt with rfl | hκ_pos
  · rw [integral_coe_vonMisesFisherMeasure_zero, inner_zero_right, Real.besselIRatio_zero,
      zero_mul]
  · rw [integral_coe_vonMisesFisherMeasure hd m hκ_pos, real_inner_smul_right,
      Real.besselIRatio_eq_div _ hκ_pos,
      show (Module.finrank ℝ E : ℝ) / 2 - 1 + 1 = (Module.finrank ℝ E : ℝ) / 2 by ring]

/-- For every direction `m`, every concentration `κ : ℝ`, and every `u : E`, the second moment
`∫ x, ⟪x, u⟫ ^ 2 ∂vonMisesFisherMeasure m κ` is bounded above by `‖u‖ ^ 2`. -/
theorem integral_sq_inner_vonMisesFisherMeasure_le (m : Metric.sphere (0 : E) 1) (κ : ℝ)
    (u : E) :
    ∫ x : Metric.sphere (0 : E) 1, ⟪(x : E), u⟫_ℝ ^ 2 ∂vonMisesFisherMeasure m κ ≤ ‖u‖ ^ 2 := by
  by_cases hκ : 0 ≤ κ
  · have hprob : IsProbabilityMeasure (vonMisesFisherMeasure m κ) :=
      isProbabilityMeasure_vonMisesFisherMeasure m hκ
    have hint : Integrable (fun x : sphere (0 : E) 1 ↦ ⟪(x : E), u⟫_ℝ ^ 2)
        (vonMisesFisherMeasure m κ) := by
      have h := integrable_inner_mul_inner_vonMisesFisherMeasure m κ u u
      refine h.congr (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [real_inner_comm, ← pow_two]
    have hle : ∀ x : sphere (0 : E) 1, ⟪(x : E), u⟫_ℝ ^ 2 ≤ ‖u‖ ^ 2 := by
      intro x
      have hx : ‖(x : E)‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
      have hcs : |⟪(x : E), u⟫_ℝ| ≤ ‖u‖ := by
        simpa [hx] using abs_real_inner_le_norm (x : E) u
      simpa only [sq_abs] using sq_le_sq.mpr (by simpa [abs_of_nonneg (norm_nonneg u)] using hcs)
    calc
      ∫ x : sphere (0 : E) 1, ⟪(x : E), u⟫_ℝ ^ 2 ∂vonMisesFisherMeasure m κ
          ≤ ∫ _ : sphere (0 : E) 1, ‖u‖ ^ 2 ∂vonMisesFisherMeasure m κ :=
        integral_mono hint (integrable_const _) hle
      _ = ‖u‖ ^ 2 := by simp
  · rw [vonMisesFisherMeasure_of_neg m (lt_of_not_ge hκ)]
    simp

end VonMisesFisherMoments

end ProbabilityTheory

/-! ### 3. Kullback–Leibler divergence of von Mises–Fisher laws -/

namespace InformationTheory

section VonMisesFisherKL

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

open TauCeti.Probability

private lemma vonMisesFisherMeasure_zero (m : Metric.sphere (0 : E) 1) :
    vonMisesFisherMeasure m 0 = uniformSphereMeasure E := by
  simp [vonMisesFisherMeasure_of_nonneg]

private lemma vonMisesFisherMeasure_eq_withDensity_diff (hd : 2 ≤ Module.finrank ℝ E)
    (m₁ m₀ : Metric.sphere (0 : E) 1) {κ : ℝ} (hκ : 0 < κ) :
    vonMisesFisherMeasure m₁ κ =
      (vonMisesFisherMeasure m₀ κ).withDensity fun x ↦
        ENNReal.ofReal (Real.exp (κ * ⟪(m₁ : E) - (m₀ : E), (x : E)⟫_ℝ)) := by
  have hd_real : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (Module.finrank ℝ E : ℝ) / 2 := by linarith
  have hν : -1 < (Module.finrank ℝ E : ℝ) / 2 - 1 := by linarith
  have hΓ : 0 < Gamma ((Module.finrank ℝ E : ℝ) / 2) := Gamma_pos_of_pos hd_pos
  have hI : 0 < besselI ((Module.finrank ℝ E : ℝ) / 2 - 1) κ := besselI_pos hν hκ
  rw [vonMisesFisherMeasure_eq_withDensity_besselI hd m₁ hκ,
    vonMisesFisherMeasure_eq_withDensity_besselI hd m₀ hκ,
    ← withDensity_mul _ (by fun_prop) (by fun_prop)]
  congr 1
  ext x
  have hden_nn : 0 ≤ Gamma ((Module.finrank ℝ E : ℝ) / 2) *
      (κ / 2) ^ (1 - (Module.finrank ℝ E : ℝ) / 2) *
      besselI ((Module.finrank ℝ E : ℝ) / 2 - 1) κ :=
    mul_nonneg (mul_nonneg hΓ.le (Real.rpow_nonneg (half_pos hκ).le _)) hI.le
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (div_nonneg (Real.exp_pos _).le hden_nn)]
  congr 1
  rw [div_mul_eq_mul_div, ← Real.exp_add, inner_sub_left, mul_sub]
  congr 2
  ring

private lemma llr_vonMisesFisherMeasure_ae (hd : 2 ≤ Module.finrank ℝ E)
    (m₁ m₀ : Metric.sphere (0 : E) 1) {κ : ℝ} (hκ : 0 < κ) :
    llr (vonMisesFisherMeasure m₁ κ) (vonMisesFisherMeasure m₀ κ)
      =ᵐ[vonMisesFisherMeasure m₁ κ]
        fun x ↦ κ * ⟪(m₁ : E) - (m₀ : E), (x : E)⟫_ℝ := by
  have : IsProbabilityMeasure (vonMisesFisherMeasure m₀ κ) :=
    isProbabilityMeasure_vonMisesFisherMeasure m₀ hκ.le
  have hdens := vonMisesFisherMeasure_eq_withDensity_diff hd m₁ m₀ hκ
  have hac : vonMisesFisherMeasure m₁ κ ≪ vonMisesFisherMeasure m₀ κ := by
    rw [hdens]
    exact withDensity_absolutelyContinuous _ _
  have hrn : (vonMisesFisherMeasure m₁ κ).rnDeriv (vonMisesFisherMeasure m₀ κ)
      =ᵐ[vonMisesFisherMeasure m₀ κ]
        fun x ↦ ENNReal.ofReal (Real.exp (κ * ⟪(m₁ : E) - (m₀ : E), (x : E)⟫_ℝ)) := by
    rw [hdens]
    exact Measure.rnDeriv_withDensity (vonMisesFisherMeasure m₀ κ) (by fun_prop)
  filter_upwards [hac.ae_le hrn] with x hx
  rw [llr, hx, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]

private lemma integrable_llr_vonMisesFisherMeasure (hd : 2 ≤ Module.finrank ℝ E)
    (m₁ m₀ : Metric.sphere (0 : E) 1) {κ : ℝ} (hκ : 0 < κ) :
    Integrable (llr (vonMisesFisherMeasure m₁ κ) (vonMisesFisherMeasure m₀ κ))
      (vonMisesFisherMeasure m₁ κ) := by
  rw [integrable_congr (llr_vonMisesFisherMeasure_ae hd m₁ m₀ hκ)]
  rw [vonMisesFisherMeasure_of_nonneg m₁ hκ.le]
  exact ((memLp_inner_vonMisesFisherNaturalMeasure _ ((m₁ : E) - (m₀ : E)) 1).integrable
    le_rfl).const_mul κ

/-- Relative entropy between two same-concentration von Mises–Fisher laws (`κ ≥ 0`, `d ≥ 2`) is
finite. -/
theorem klDiv_vonMisesFisherMeasure_ne_top (hd : 2 ≤ Module.finrank ℝ E)
    (m₁ m₀ : Metric.sphere (0 : E) 1) {κ : ℝ} (hκ : 0 ≤ κ) :
    klDiv (TauCeti.Probability.vonMisesFisherMeasure m₁ κ)
      (TauCeti.Probability.vonMisesFisherMeasure m₀ κ) ≠ ⊤ := by
  rcases hκ.eq_or_lt with rfl | hκ_pos
  · have : IsProbabilityMeasure (vonMisesFisherMeasure m₁ 0) :=
      isProbabilityMeasure_vonMisesFisherMeasure m₁ le_rfl
    have : IsProbabilityMeasure (vonMisesFisherMeasure m₀ 0) :=
      isProbabilityMeasure_vonMisesFisherMeasure m₀ le_rfl
    rw [vonMisesFisherMeasure_zero m₁, vonMisesFisherMeasure_zero m₀, klDiv_self]
    simp
  · have hdens := vonMisesFisherMeasure_eq_withDensity_diff hd m₁ m₀ hκ_pos
    have hac : vonMisesFisherMeasure m₁ κ ≪ vonMisesFisherMeasure m₀ κ := by
      rw [hdens]
      exact withDensity_absolutelyContinuous _ _
    exact klDiv_ne_top hac (integrable_llr_vonMisesFisherMeasure hd m₁ m₀ hκ_pos)

/-- Real-valued closed form for the Kullback–Leibler divergence between two same-concentration
von Mises–Fisher laws (`κ ≥ 0`, `d ≥ 2`). -/
theorem toReal_klDiv_vonMisesFisherMeasure (hd : 2 ≤ Module.finrank ℝ E)
    (m₁ m₀ : Metric.sphere (0 : E) 1) {κ : ℝ} (hκ : 0 ≤ κ) :
    (klDiv (TauCeti.Probability.vonMisesFisherMeasure m₁ κ)
      (TauCeti.Probability.vonMisesFisherMeasure m₀ κ)).toReal =
      κ * Real.besselIRatio ((Module.finrank ℝ E : ℝ) / 2 - 1) κ *
        ⟪(m₁ : E) - (m₀ : E), (m₁ : E)⟫_ℝ := by
  rcases hκ.eq_or_lt with rfl | hκ_pos
  · rw [vonMisesFisherMeasure_zero m₁, vonMisesFisherMeasure_zero m₀, klDiv_self]
    simp
  · have : IsProbabilityMeasure (vonMisesFisherMeasure m₁ κ) :=
      isProbabilityMeasure_vonMisesFisherMeasure m₁ hκ
    have : IsProbabilityMeasure (vonMisesFisherMeasure m₀ κ) :=
      isProbabilityMeasure_vonMisesFisherMeasure m₀ hκ
    have hdens := vonMisesFisherMeasure_eq_withDensity_diff hd m₁ m₀ hκ_pos
    have hac : vonMisesFisherMeasure m₁ κ ≪ vonMisesFisherMeasure m₀ κ := by
      rw [hdens]
      exact withDensity_absolutelyContinuous _ _
    rw [toReal_klDiv_of_measure_eq hac (by simp),
      integral_congr_ae (llr_vonMisesFisherMeasure_ae hd m₁ m₀ hκ_pos),
      integral_const_mul, integral_inner_vonMisesFisherMeasure hd m₁ hκ, mul_assoc]

/-- Extended-nonnegative closed form for the Kullback–Leibler divergence between two
same-concentration von Mises–Fisher laws (`κ ≥ 0`, `d ≥ 2`). -/
theorem klDiv_vonMisesFisherMeasure (hd : 2 ≤ Module.finrank ℝ E)
    (m₁ m₀ : Metric.sphere (0 : E) 1) {κ : ℝ} (hκ : 0 ≤ κ) :
    klDiv (TauCeti.Probability.vonMisesFisherMeasure m₁ κ)
      (TauCeti.Probability.vonMisesFisherMeasure m₀ κ) =
      ENNReal.ofReal (κ * Real.besselIRatio ((Module.finrank ℝ E : ℝ) / 2 - 1) κ *
        ⟪(m₁ : E) - (m₀ : E), (m₁ : E)⟫_ℝ) := by
  rw [← ENNReal.ofReal_toReal (klDiv_vonMisesFisherMeasure_ne_top hd m₁ m₀ hκ),
    toReal_klDiv_vonMisesFisherMeasure hd m₁ m₀ hκ]

/-- Uniform diameter bound for the Kullback–Leibler divergence between two same-concentration
von Mises–Fisher laws (`κ ≥ 0`, `d ≥ 2`): `klDiv.toReal ≤ 2 * κ * A_{d/2-1}(κ)`. -/
theorem toReal_klDiv_vonMisesFisherMeasure_le (hd : 2 ≤ Module.finrank ℝ E)
    (m₁ m₀ : Metric.sphere (0 : E) 1) {κ : ℝ} (hκ : 0 ≤ κ) :
    (klDiv (TauCeti.Probability.vonMisesFisherMeasure m₁ κ)
      (TauCeti.Probability.vonMisesFisherMeasure m₀ κ)).toReal ≤
      2 * κ * Real.besselIRatio ((Module.finrank ℝ E : ℝ) / 2 - 1) κ := by
  rw [toReal_klDiv_vonMisesFisherMeasure hd m₁ m₀ hκ]
  have hm₁ : ‖(m₁ : E)‖ = 1 := mem_sphere_zero_iff_norm.mp m₁.property
  have hm₀ : ‖(m₀ : E)‖ = 1 := mem_sphere_zero_iff_norm.mp m₀.property
  have hcs : -⟪(m₀ : E), (m₁ : E)⟫_ℝ ≤ 1 := by
    have := abs_real_inner_le_norm (m₀ : E) (m₁ : E)
    rw [hm₀, hm₁, mul_one] at this
    linarith [neg_le_abs ⟪(m₀ : E), (m₁ : E)⟫_ℝ]
  have hinner : ⟪(m₁ : E) - (m₀ : E), (m₁ : E)⟫_ℝ ≤ 2 := by
    rw [inner_sub_left, real_inner_self_eq_norm_sq, hm₁, one_pow]
    linarith
  have hν : -1 < (Module.finrank ℝ E : ℝ) / 2 - 1 := by
    have : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hd
    linarith
  have hnonneg : 0 ≤ κ * Real.besselIRatio ((Module.finrank ℝ E : ℝ) / 2 - 1) κ :=
    mul_nonneg hκ (Real.besselIRatio_nonneg hν hκ)
  calc
    κ * Real.besselIRatio ((Module.finrank ℝ E : ℝ) / 2 - 1) κ *
        ⟪(m₁ : E) - (m₀ : E), (m₁ : E)⟫_ℝ
        ≤ κ * Real.besselIRatio ((Module.finrank ℝ E : ℝ) / 2 - 1) κ * 2 :=
      mul_le_mul_of_nonneg_left hinner hnonneg
    _ = 2 * κ * Real.besselIRatio ((Module.finrank ℝ E : ℝ) / 2 - 1) κ := by ring

/-- At dimension-scaled concentration `κ = √d` (`d ≥ 2`), the Kullback–Leibler divergence between
any two von Mises–Fisher laws on the unit sphere is strictly bounded above by `2`. -/
theorem toReal_klDiv_vonMisesFisherMeasure_sqrt_dim_le (hd : 2 ≤ Module.finrank ℝ E)
    (m₁ m₀ : Metric.sphere (0 : E) 1) :
    (klDiv (TauCeti.Probability.vonMisesFisherMeasure m₁ √(Module.finrank ℝ E : ℝ))
      (TauCeti.Probability.vonMisesFisherMeasure m₀ √(Module.finrank ℝ E : ℝ))).toReal < 2 := by
  have hle := toReal_klDiv_vonMisesFisherMeasure_le hd m₁ m₀
    (Real.sqrt_nonneg (Module.finrank ℝ E : ℝ))
  have hlt := Real.sqrt_mul_besselIRatio_lt_one (d := Module.finrank ℝ E) (by omega)
  linarith

/-- Planar opposite-pole witness on `EuclideanSpace ℝ (Fin 2)` at concentration `κ = √2`:
`m₁ = e₁` and `m₀ = -e₁` yield a strictly positive, finite Kullback–Leibler divergence satisfying
`4 / 3 < klDiv.toReal < 2`. -/
theorem exists_nontrivial_klDiv_vonMisesFisherMeasure_witness :
    ∃ m₁ m₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      m₁ ≠ m₀ ∧
        0 < klDiv (TauCeti.Probability.vonMisesFisherMeasure m₁ √2)
          (TauCeti.Probability.vonMisesFisherMeasure m₀ √2) ∧
        klDiv (TauCeti.Probability.vonMisesFisherMeasure m₁ √2)
          (TauCeti.Probability.vonMisesFisherMeasure m₀ √2) ≠ ⊤ ∧
        (4 / 3 : ℝ) < (klDiv (TauCeti.Probability.vonMisesFisherMeasure m₁ √2)
          (TauCeti.Probability.vonMisesFisherMeasure m₀ √2)).toReal ∧
        (klDiv (TauCeti.Probability.vonMisesFisherMeasure m₁ √2)
          (TauCeti.Probability.vonMisesFisherMeasure m₀ √2)).toReal < 2 := by
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  let m₁ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨e₁, mem_sphere_zero_iff_norm.mpr he₁⟩
  let m₀ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    ⟨-e₁, mem_sphere_zero_iff_norm.mpr (by simp [he₁])⟩
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have hd : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by omega
  have hne : m₁ ≠ m₀ := by
    intro h
    have hval := congrArg Subtype.val h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hval
    simp [m₁, m₀, e₁] at h0
    norm_num at h0
  have hne_top :
      klDiv (vonMisesFisherMeasure m₁ √2) (vonMisesFisherMeasure m₀ √2) ≠ ⊤ :=
    klDiv_vonMisesFisherMeasure_ne_top hd m₁ m₀ (Real.sqrt_nonneg 2)
  have htoReal :
      (klDiv (vonMisesFisherMeasure m₁ √2) (vonMisesFisherMeasure m₀ √2)).toReal =
        2 * (√(2 : ℝ) * Real.besselIRatio ((2 : ℝ) / 2 - 1) √(2 : ℝ)) := by
    have h := toReal_klDiv_vonMisesFisherMeasure hd m₁ m₀ (Real.sqrt_nonneg 2)
    rw [hdim] at h
    have hinner : ⟪(m₁ : EuclideanSpace ℝ (Fin 2)) - (m₀ : EuclideanSpace ℝ (Fin 2)),
        (m₁ : EuclideanSpace ℝ (Fin 2))⟫_ℝ = 2 := by
      simp only [m₁, m₀, sub_neg_eq_add, inner_add_left, real_inner_self_eq_norm_sq, he₁]
      norm_num
    rw [h, hinner]
    ring
  have hlow : (4 / 3 : ℝ) <
      (klDiv (vonMisesFisherMeasure m₁ √2) (vonMisesFisherMeasure m₀ √2)).toReal := by
    rw [htoReal]
    linarith [Real.two_thirds_lt_sqrt_mul_besselIRatio (d := 2) (by norm_num)]
  have hhigh :
      (klDiv (vonMisesFisherMeasure m₁ √2) (vonMisesFisherMeasure m₀ √2)).toReal < 2 := by
    simpa [hdim] using toReal_klDiv_vonMisesFisherMeasure_sqrt_dim_le hd m₁ m₀
  have hpos : 0 < klDiv (vonMisesFisherMeasure m₁ √2) (vonMisesFisherMeasure m₀ √2) := by
    rw [pos_iff_ne_zero]
    intro hzero
    rw [hzero, ENNReal.toReal_zero] at hlow
    linarith
  exact ⟨m₁, m₀, hne, hpos, hne_top, hlow, hhigh⟩

end VonMisesFisherKL

end InformationTheory

end
