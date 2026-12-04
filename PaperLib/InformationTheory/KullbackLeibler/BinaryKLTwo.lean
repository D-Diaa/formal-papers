/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import PaperLib.Statistics.Sequential.InformationBound
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# Base-2 Binary Kullback–Leibler Divergence and Chernoff–Legendre Tilt Identities

This module develops the base-2 binary Kullback–Leibler divergence
`InformationTheory.binaryKLDivTwo` from `InformationTheory.binaryKLDiv`, bridges it to
`InformationTheory.binaryKL` on `unitInterval`, establishes its continuity, convexity,
differentiability, and interval monotonicity, and proves exact Chernoff–Legendre exponential-tilt
saddlepoint identities for both base-2 and natural logarithms, all unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `InformationTheory.binaryKLDivTwo`: base-2 binary Kullback–Leibler divergence
  `binaryKLDiv p q / Real.log 2`.
* `InformationTheory.binaryChernoffObjTwo`: base-2 Chernoff exponential-tilt objective
  `u * p + Real.logb 2 (1 - q + q * (2 : ℝ) ^ (-u))`.
* `InformationTheory.binaryChernoffObjNat`: natural-logarithm Chernoff exponential-tilt objective
  `u * p + Real.log (1 - q + q * Real.exp (-u))`.

## Main results

* `InformationTheory.binaryKLDivTwo_def`, `InformationTheory.binaryKLDivTwo_eq_logb`,
  `InformationTheory.binaryKLDivTwo_eq_ofReal_binaryKL`,
  `InformationTheory.binaryKLDivTwo_eq_toReal_binaryKL`,
  `InformationTheory.binaryKL_eq_ofReal_binaryKLDivTwo`: definitional expansion, base-2 logarithm
  formula, and bridges to `InformationTheory.binaryKL`.
* `InformationTheory.binaryKLDivTwo_self`, `InformationTheory.binaryKLDivTwo_zero_left`,
  `InformationTheory.binaryKLDivTwo_one_left`, `InformationTheory.binaryKLDivTwo_one_sub`:
  diagonal, boundary, and complement-symmetry rules.
* `InformationTheory.binaryKLDivTwo_nonneg`, `InformationTheory.binaryKLDivTwo_eq_zero_iff`,
  `InformationTheory.binaryKLDivTwo_pos_iff`, `InformationTheory.continuous_binaryKLDivTwo_left`,
  `InformationTheory.continuousOn_binaryKLDivTwo_left`,
  `InformationTheory.continuousOn_binaryKLDivTwo_right`,
  `InformationTheory.convexOn_binaryKLDivTwo_right`,
  `InformationTheory.strictConvexOn_binaryKLDivTwo_left`: positivity, continuity, and convexity.
* `InformationTheory.hasDerivAt_binaryKLDiv`, `InformationTheory.hasDerivAt_binaryKLDivTwo`,
  `InformationTheory.deriv_binaryKLDivTwo_eq`, `InformationTheory.deriv_binaryKLDivTwo_pos`,
  `InformationTheory.deriv_binaryKLDivTwo_neg`, `InformationTheory.strictMonoOn_binaryKLDivTwo_Icc`,
  `InformationTheory.strictAntiOn_binaryKLDivTwo_Icc`: interior derivatives and strict interval
  monotonicity on `[q, 1]` and `[0, q]`.
* `InformationTheory.binaryKLDiv_add_binaryChernoffObjNat`,
  `InformationTheory.binaryKLDivTwo_add_binaryChernoffObjTwo`,
  `InformationTheory.neg_binaryKLDiv_le_binaryChernoffObjNat`,
  `InformationTheory.neg_binaryKLDivTwo_le_binaryChernoffObjTwo`,
  `InformationTheory.neg_binaryKLDivTwo_le_binaryChernoffUpperTwo`,
  `InformationTheory.neg_binaryKLDiv_le_binaryChernoffUpperNat`,
  `InformationTheory.binaryChernoffObjNat_eq_neg_binaryKLDiv_iff`,
  `InformationTheory.binaryChernoffObjTwo_eq_neg_binaryKLDivTwo_iff`,
  `InformationTheory.isLeast_binaryChernoffObjNat`,
  `InformationTheory.isLeast_binaryChernoffObjTwo`,
  `InformationTheory.binaryChernoffObjTwo_tilt`,
  `InformationTheory.isLeast_binaryChernoffObjTwo_Ici`,
  `InformationTheory.binaryChernoffObjNat_tilt`,
  `InformationTheory.isLeast_binaryChernoffObjNat_Ici`,
  `InformationTheory.binaryChernoffUpperTwo_tilt`,
  `InformationTheory.isLeast_binaryChernoffUpperTwo_Ici`,
  `InformationTheory.isLeast_binaryChernoffUpperNat_Ici`: Chernoff–Legendre tilt identities and
  saddlepoint attainment.
* `InformationTheory.binaryKLDivTwo_half_half`, `InformationTheory.binaryKLDivTwo_zero_half`,
  `InformationTheory.binaryKLDivTwo_one_quarter`, `InformationTheory.binaryKLDivTwo_quarter_half`:
  concrete rational evaluations.

## References

* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley-Interscience,
  Hoboken, NJ, 2006, Ch. 2, doi:10.1002/047174882x, ISBN 978-0-471-24195-9.
* I. Csiszár and J. Körner, *Information Theory: Coding Theorems for Discrete Memoryless Systems*,
  2nd ed., Cambridge University Press, 2011, ISBN 978-0-521-19681-9.
* A. Dembo and O. Zeitouni, *Large Deviations Techniques and Applications*, Springer, 1998,
  doi:10.1007/978-1-4612-5320-4.
* H. Chernoff, *A Measure of Asymptotic Efficiency for Tests of a Hypothesis Based on the sum of
  Observations*, Ann. Math. Statist. **23** (1952), 493–507, doi:10.1214/aoms/1177729330.

## Tags

Kullback-Leibler divergence, binary KL, Chernoff bound, Legendre transform, exponential tilt
-/

public section

open Filter Real Set
open scoped Topology

namespace InformationTheory

/-! ### Definition and unfolding API -/

section Defs

/-- The base-2 binary Kullback–Leibler divergence
`D_2(p ‖ q) = p * log₂ (p / q) + (1 - p) * log₂ ((1 - p) / (1 - q))`,
defined as `binaryKLDiv p q / Real.log 2`. -/
noncomputable def binaryKLDivTwo (p q : ℝ) : ℝ :=
  binaryKLDiv p q / Real.log 2

/-- Definitional formula for `binaryKLDivTwo` in terms of `binaryKLDiv`. -/
theorem binaryKLDivTwo_def (p q : ℝ) :
    binaryKLDivTwo p q = binaryKLDiv p q / Real.log 2 := by rfl

/-- Explicit base-2 logarithmic formula for `binaryKLDivTwo`. -/
theorem binaryKLDivTwo_eq_logb (p q : ℝ) :
    binaryKLDivTwo p q =
      p * Real.logb 2 (p / q) + (1 - p) * Real.logb 2 ((1 - p) / (1 - q)) := by
  rw [binaryKLDivTwo_def, binaryKLDiv_def, add_div, mul_div_assoc, mul_div_assoc,
    Real.log_div_log, Real.log_div_log]

/-- Bridge between `binaryKLDivTwo` and the extended-nonnegative `unitInterval` divergence
`binaryKL` for parameters `p, q : unitInterval` with `q ∈ Set.Ioo (0 : ℝ) 1`. -/
theorem binaryKLDivTwo_eq_ofReal_binaryKL (p q : unitInterval) (hq : (q : ℝ) ∈ Set.Ioo (0 : ℝ) 1) :
    binaryKLDivTwo p q = (binaryKL p q).toReal / Real.log 2 := by
  rw [binaryKLDivTwo_def, binaryKL_of_pos_of_lt_one p hq.1 hq.2,
    ← binaryKLDiv_def (p : ℝ) (q : ℝ), ENNReal.toReal_ofReal (binaryKLDiv_nonneg p.2 hq)]

/-- Bridge between `binaryKLDivTwo` and `binaryKL` taking a real parameter `q ∈ Set.Ioo 0 1`. -/
theorem binaryKLDivTwo_eq_toReal_binaryKL (p : unitInterval) {q : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    binaryKLDivTwo p q = (binaryKL p ⟨q, hq.1.le, hq.2.le⟩).toReal / Real.log 2 :=
  binaryKLDivTwo_eq_ofReal_binaryKL p ⟨q, hq.1.le, hq.2.le⟩ hq

/-- Extended-nonnegative representation of `binaryKL` via `binaryKLDivTwo`. -/
theorem binaryKL_eq_ofReal_binaryKLDivTwo (p q : unitInterval)
    (hq : (q : ℝ) ∈ Set.Ioo (0 : ℝ) 1) :
    binaryKL p q = ENNReal.ofReal (binaryKLDivTwo p q * Real.log 2) := by
  rw [binaryKLDivTwo_def, div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne',
    binaryKL_of_pos_of_lt_one p hq.1 hq.2, binaryKLDiv_def]

/-- Diagonal vanishing `binaryKLDivTwo q q = 0` for all `q : ℝ`. -/
@[simp, grind =]
theorem binaryKLDivTwo_self (q : ℝ) : binaryKLDivTwo q q = 0 := by
  simp [binaryKLDivTwo_def]

/-- Boundary evaluation of `binaryKLDivTwo` at `p = 0`. -/
@[simp, grind =]
theorem binaryKLDivTwo_zero_left (q : ℝ) : binaryKLDivTwo 0 q = -Real.logb 2 (1 - q) := by
  simp [binaryKLDivTwo_def, neg_div, Real.log_div_log]

/-- Boundary evaluation of `binaryKLDivTwo` at `p = 1`. -/
@[simp, grind =]
theorem binaryKLDivTwo_one_left (q : ℝ) : binaryKLDivTwo 1 q = -Real.logb 2 q := by
  simp [binaryKLDivTwo_def, neg_div, Real.log_div_log]

/-- Complement symmetry `binaryKLDivTwo (1 - p) (1 - q) = binaryKLDivTwo p q`. -/
@[simp, grind =]
theorem binaryKLDivTwo_one_sub (p q : ℝ) :
    binaryKLDivTwo (1 - p) (1 - q) = binaryKLDivTwo p q := by
  simp [binaryKLDivTwo_def, binaryKLDiv_one_sub]

end Defs

/-! ### Positivity, continuity, and convexity -/

section PositivityConvexity

private lemma binaryKLDiv_eq_neg_binEntropy_sub (p : ℝ) {q : ℝ} (hq0 : q ≠ 0) (hq1 : q ≠ 1) :
    binaryKLDiv p q = -Real.binEntropy p - p * Real.log q - (1 - p) * Real.log (1 - q) := by
  have h1 : p * Real.log (p / q) = p * Real.log p - p * Real.log q := by
    by_cases hp : p = 0 <;> [simp [hp]; (rw [Real.log_div hp hq0]; ring)]
  have h2 : (1 - p) * Real.log ((1 - p) / (1 - q)) =
      (1 - p) * Real.log (1 - p) - (1 - p) * Real.log (1 - q) := by
    have hq1' : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq1)
    by_cases hp : 1 - p = 0 <;> [simp [hp]; (rw [Real.log_div hp hq1']; ring)]
  rw [binaryKLDiv_def, h1, h2, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    Real.negMulLog, Real.negMulLog]
  ring

/-- Nonnegativity of `binaryKLDivTwo p q` for `p ∈ Set.Icc 0 1` and `q ∈ Set.Ioo 0 1`. -/
theorem binaryKLDivTwo_nonneg {p q : ℝ} (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Ioo 0 1) :
    0 ≤ binaryKLDivTwo p q :=
  div_nonneg (binaryKLDiv_nonneg hp hq) (Real.log_pos one_lt_two).le

/-- On `p ∈ Set.Icc 0 1` and `q ∈ Set.Ioo 0 1`, `binaryKLDivTwo p q = 0` iff `p = q`. -/
theorem binaryKLDivTwo_eq_zero_iff {p q : ℝ} (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Ioo 0 1) :
    binaryKLDivTwo p q = 0 ↔ p = q := by
  rw [binaryKLDivTwo_def, div_eq_zero_iff, or_iff_left (Real.log_pos one_lt_two).ne',
    binaryKLDiv_eq_zero_iff hp hq]

/-- On `p ∈ Set.Icc 0 1` and `q ∈ Set.Ioo 0 1`, `0 < binaryKLDivTwo p q` iff `p ≠ q`. -/
theorem binaryKLDivTwo_pos_iff {p q : ℝ} (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Ioo 0 1) :
    0 < binaryKLDivTwo p q ↔ p ≠ q := by
  rw [binaryKLDivTwo_def, div_pos_iff_of_pos_right (Real.log_pos one_lt_two),
    binaryKLDiv_pos_iff hp hq]

/-- Global continuity of `p ↦ binaryKLDivTwo p q` whenever `q ∈ Set.Ioo 0 1`. -/
@[fun_prop]
theorem continuous_binaryKLDivTwo_left {q : ℝ} (hq : q ∈ Set.Ioo 0 1) :
    Continuous (fun p ↦ binaryKLDivTwo p q) := by
  have hcomp : Continuous (fun p ↦ binaryKLDiv p q) :=
    continuousOn_binaryKLDiv_prod.comp_continuous (continuous_id.prodMk continuous_const)
      fun p ↦ ⟨trivial, hq⟩
  simpa only [binaryKLDivTwo_def] using hcomp.div_const (Real.log 2)

/-- Continuity of `p ↦ binaryKLDivTwo p q` on `Set.Icc 0 1` for `q ∈ Set.Ioo 0 1`. -/
@[fun_prop]
theorem continuousOn_binaryKLDivTwo_left {q : ℝ} (hq : q ∈ Set.Ioo 0 1) :
    ContinuousOn (fun p ↦ binaryKLDivTwo p q) (Set.Icc 0 1) :=
  (continuous_binaryKLDivTwo_left hq).continuousOn

/-- Continuity of `q ↦ binaryKLDivTwo p q` on `Set.Ioo 0 1` for any `p : ℝ`. -/
@[fun_prop]
theorem continuousOn_binaryKLDivTwo_right (p : ℝ) :
    ContinuousOn (binaryKLDivTwo p) (Set.Ioo 0 1) :=
  ((continuousOn_binaryKLDiv_right p).div_const (Real.log 2)).congr
    fun q _ ↦ binaryKLDivTwo_def p q

/-- Convexity of `q ↦ binaryKLDivTwo p q` on `Set.Ioo 0 1` for `p ∈ Set.Icc 0 1`. -/
theorem convexOn_binaryKLDivTwo_right {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    ConvexOn ℝ (Set.Ioo 0 1) (binaryKLDivTwo p) :=
  ((convexOn_binaryKLDiv_right hp).smul (inv_nonneg.mpr (Real.log_pos one_lt_two).le)).congr
    fun q _ ↦ by simp only [smul_eq_mul, binaryKLDivTwo_def, div_eq_inv_mul]

/-- Strict convexity of `p ↦ binaryKLDivTwo p q` on `Set.Icc 0 1` for `q ∈ Set.Ioo 0 1`. -/
theorem strictConvexOn_binaryKLDivTwo_left {q : ℝ} (hq : q ∈ Set.Ioo 0 1) :
    StrictConvexOn ℝ (Set.Icc 0 1) (fun p ↦ binaryKLDivTwo p q) := by
  have haff : ConvexOn ℝ (Set.Icc 0 1)
      (fun p ↦ -Real.log (1 - q) + p * (Real.log (1 - q) - Real.log q)) :=
    ⟨convex_Icc 0 1, fun x _ y _ a b _ _ hab ↦ by
      simp only [smul_eq_mul]
      have hconst : (a + b) * (-Real.log (1 - q)) = -Real.log (1 - q) := by rw [hab, one_mul]
      linarith⟩
  have hkl : StrictConvexOn ℝ (Set.Icc 0 1) (fun p ↦ binaryKLDiv p q) :=
    (Real.strictConcave_binEntropy.neg.add_convexOn haff).congr fun p _ ↦ by
      simp only [Pi.add_apply, Pi.neg_apply]
      rw [binaryKLDiv_eq_neg_binEntropy_sub p hq.1.ne' hq.2.ne]; ring
  have hpos : (0 : ℝ) < (Real.log 2)⁻¹ := inv_pos.mpr (Real.log_pos one_lt_two)
  refine ⟨convex_Icc 0 1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  simp only [binaryKLDivTwo_def, div_eq_inv_mul, smul_eq_mul]
  calc (Real.log 2)⁻¹ * binaryKLDiv (a * x + b * y) q
      < (Real.log 2)⁻¹ * (a * binaryKLDiv x q + b * binaryKLDiv y q) :=
        mul_lt_mul_of_pos_left (hkl.2 hx hy hxy ha hb hab) hpos
    _ = a * ((Real.log 2)⁻¹ * binaryKLDiv x q) +
          b * ((Real.log 2)⁻¹ * binaryKLDiv y q) := by ring

end PositivityConvexity

/-! ### Interior derivative and interval monotonicity -/

section CalculusMonotonicity

private lemma log_odds_ratio_eq {p q : ℝ} (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) :
    Real.log (p * (1 - q) / (q * (1 - p))) =
      -(Real.log (1 - p) - Real.log p) - Real.log q + Real.log (1 - q) := by
  have hp1 : 0 < 1 - p := sub_pos.mpr hp.2
  have hq1 : 0 < 1 - q := sub_pos.mpr hq.2
  rw [Real.log_div (mul_pos hp.1 hq1).ne' (mul_pos hq.1 hp1).ne',
    Real.log_mul hp.1.ne' hq1.ne', Real.log_mul hq.1.ne' hp1.ne']
  ring

/-- Interior derivative of `x ↦ binaryKLDiv x q` (in nats) for `p, q ∈ Set.Ioo 0 1`. -/
theorem hasDerivAt_binaryKLDiv {p q : ℝ} (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) :
    HasDerivAt (fun x ↦ binaryKLDiv x q) (Real.log (p * (1 - q) / (q * (1 - p)))) p := by
  have hd := ((Real.hasDerivAt_binEntropy hp.1.ne' hp.2.ne).neg.sub
    ((hasDerivAt_id p).mul_const (Real.log q))).sub
    (((hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id p)).mul_const (Real.log (1 - q)))
  have hd' : HasDerivAt (fun x ↦ binaryKLDiv x q)
      (-(Real.log (1 - p) - Real.log p) - 1 * Real.log q - (0 - 1) * Real.log (1 - q)) p :=
    hd.congr_of_eventuallyEq (Eventually.of_forall fun x ↦
      binaryKLDiv_eq_neg_binEntropy_sub x hq.1.ne' hq.2.ne)
  exact hd'.congr_deriv (by rw [log_odds_ratio_eq hp hq]; ring)

/-- Interior derivative of `x ↦ binaryKLDivTwo x q` (in bits) for `p, q ∈ Set.Ioo 0 1`. -/
theorem hasDerivAt_binaryKLDivTwo {p q : ℝ} (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) :
    HasDerivAt (fun x ↦ binaryKLDivTwo x q) (Real.logb 2 (p * (1 - q) / (q * (1 - p)))) p := by
  have hd := (hasDerivAt_binaryKLDiv hp hq).div_const (Real.log 2)
  rw [Real.log_div_log] at hd
  exact hd.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ binaryKLDivTwo_def x q)

/-- Exact formula for `deriv (fun x ↦ binaryKLDivTwo x q) p` on `p, q ∈ Set.Ioo 0 1`. -/
theorem deriv_binaryKLDivTwo_eq {p q : ℝ} (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) :
    deriv (fun x ↦ binaryKLDivTwo x q) p = Real.logb 2 (p * (1 - q) / (q * (1 - p))) :=
  (hasDerivAt_binaryKLDivTwo hp hq).deriv

/-- Positive interior derivative of `binaryKLDivTwo · q` when `0 < q < p < 1`. -/
theorem deriv_binaryKLDivTwo_pos {p q : ℝ} (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1) :
    0 < deriv (fun x ↦ binaryKLDivTwo x q) p := by
  rw [deriv_binaryKLDivTwo_eq ⟨hq0.trans hqp, hp1⟩ ⟨hq0, hqp.trans hp1⟩]
  have hden : 0 < q * (1 - p) := mul_pos hq0 (sub_pos.mpr hp1)
  exact Real.logb_pos one_lt_two ((one_lt_div hden).mpr (by nlinarith))

/-- Negative interior derivative of `binaryKLDivTwo · q` when `0 < p < q < 1`. -/
theorem deriv_binaryKLDivTwo_neg {p q : ℝ} (hp0 : 0 < p) (hpq : p < q) (hq1 : q < 1) :
    deriv (fun x ↦ binaryKLDivTwo x q) p < 0 := by
  rw [deriv_binaryKLDivTwo_eq ⟨hp0, hpq.trans hq1⟩ ⟨hp0.trans hpq, hq1⟩]
  have hden : 0 < q * (1 - p) := mul_pos (hp0.trans hpq) (sub_pos.mpr (hpq.trans hq1))
  exact Real.logb_neg one_lt_two (div_pos (mul_pos hp0 (sub_pos.mpr hq1)) hden)
    ((div_lt_one hden).mpr (by nlinarith))

/-- For fixed `q ∈ Set.Ioo 0 1`, `p ↦ binaryKLDivTwo p q` is strictly increasing on `[q, 1]`. -/
theorem strictMonoOn_binaryKLDivTwo_Icc {q : ℝ} (hq : q ∈ Set.Ioo 0 1) :
    StrictMonoOn (fun p ↦ binaryKLDivTwo p q) (Set.Icc q 1) :=
  strictMonoOn_of_deriv_pos (convex_Icc q 1) (continuous_binaryKLDivTwo_left hq).continuousOn
    fun _ hp ↦ by rw [interior_Icc] at hp; exact deriv_binaryKLDivTwo_pos hq.1 hp.1 hp.2

/-- For fixed `q ∈ Set.Ioo 0 1`, `p ↦ binaryKLDivTwo p q` is strictly decreasing on `[0, q]`. -/
theorem strictAntiOn_binaryKLDivTwo_Icc {q : ℝ} (hq : q ∈ Set.Ioo 0 1) :
    StrictAntiOn (fun p ↦ binaryKLDivTwo p q) (Set.Icc 0 q) :=
  strictAntiOn_of_deriv_neg (convex_Icc 0 q) (continuous_binaryKLDivTwo_left hq).continuousOn
    fun _ hp ↦ by rw [interior_Icc] at hp; exact deriv_binaryKLDivTwo_neg hp.1 hp.2 hq.2

end CalculusMonotonicity

/-! ### Chernoff–Legendre tilt identities and saddlepoint attainment -/

section ChernoffTilt

/-- The base-2 Chernoff exponential-tilt objective
`u * p + log₂ (1 - q + q * 2^(-u))`, whose infimum over `u : ℝ` (and over `u ≥ 0` when `p < q`)
equals `-binaryKLDivTwo p q`. -/
noncomputable def binaryChernoffObjTwo (p q u : ℝ) : ℝ :=
  u * p + Real.logb 2 (1 - q + q * (2 : ℝ) ^ (-u))

/-- Definitional formula for `binaryChernoffObjTwo`. -/
theorem binaryChernoffObjTwo_def (p q u : ℝ) :
    binaryChernoffObjTwo p q u = u * p + Real.logb 2 (1 - q + q * (2 : ℝ) ^ (-u)) := by rfl

/-- Evaluation of `binaryChernoffObjTwo` at `u = 0`. -/
@[simp, grind =]
theorem binaryChernoffObjTwo_zero_right (p q : ℝ) :
    binaryChernoffObjTwo p q 0 = 0 := by
  simp [binaryChernoffObjTwo]

/-- Upper-tail mirror evaluation `binaryChernoffObjTwo p q (-u)`. -/
theorem binaryChernoffObjTwo_neg_right (p q u : ℝ) :
    binaryChernoffObjTwo p q (-u) = (-u) * p + Real.logb 2 (1 - q + q * (2 : ℝ) ^ u) := by
  simp [binaryChernoffObjTwo]

/-- The natural-logarithm Chernoff exponential-tilt objective
`u * p + log (1 - q + q * exp (-u))`, whose infimum over `u : ℝ` (and over `u ≥ 0` when `p < q`)
equals `-binaryKLDiv p q`. -/
noncomputable def binaryChernoffObjNat (p q u : ℝ) : ℝ :=
  u * p + Real.log (1 - q + q * Real.exp (-u))

/-- Definitional formula for `binaryChernoffObjNat`. -/
theorem binaryChernoffObjNat_def (p q u : ℝ) :
    binaryChernoffObjNat p q u = u * p + Real.log (1 - q + q * Real.exp (-u)) := by rfl

/-- Evaluation of `binaryChernoffObjNat` at `u = 0`. -/
@[simp, grind =]
theorem binaryChernoffObjNat_zero_right (p q : ℝ) :
    binaryChernoffObjNat p q 0 = 0 := by
  simp [binaryChernoffObjNat]

/-- Upper-tail mirror evaluation `binaryChernoffObjNat p q (-u)`. -/
theorem binaryChernoffObjNat_neg_right (p q u : ℝ) :
    binaryChernoffObjNat p q (-u) = (-u) * p + Real.log (1 - q + q * Real.exp u) := by
  simp [binaryChernoffObjNat]

private lemma two_rpow_neg_eq_exp (u : ℝ) :
    (2 : ℝ) ^ (-u) = Real.exp (-(u * Real.log 2)) := by
  rw [Real.rpow_def_of_pos zero_lt_two]; ring_nf

/-- Base-2 Chernoff tilt objective expressed via `binaryChernoffObjNat`. -/
theorem binaryChernoffObjTwo_eq_binaryChernoffObjNat (p q u : ℝ) :
    binaryChernoffObjTwo p q u = binaryChernoffObjNat p q (u * Real.log 2) / Real.log 2 := by
  rw [binaryChernoffObjTwo_def, binaryChernoffObjNat_def, add_div, ← Real.log_div_log,
    two_rpow_neg_eq_exp, mul_right_comm, mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne']

private lemma tilted_prob_exp_mem_Ioo {q : ℝ} (hq : q ∈ Set.Ioo 0 1) (u : ℝ) :
    q * Real.exp (-u) / (1 - q + q * Real.exp (-u)) ∈ Set.Ioo 0 1 := by
  have hqe : 0 < q * Real.exp (-u) := mul_pos hq.1 (Real.exp_pos (-u))
  have h1q : 0 < 1 - q := sub_pos.mpr hq.2
  have hS : 0 < 1 - q + q * Real.exp (-u) := add_pos h1q hqe
  exact ⟨div_pos hqe hS, (div_lt_one hS).mpr (lt_add_of_pos_left _ h1q)⟩

private lemma tilted_prob_two_mem_Ioo {q : ℝ} (hq : q ∈ Set.Ioo 0 1) (u : ℝ) :
    q * (2 : ℝ) ^ (-u) / (1 - q + q * (2 : ℝ) ^ (-u)) ∈ Set.Ioo 0 1 := by
  simpa only [two_rpow_neg_eq_exp] using tilted_prob_exp_mem_Ioo hq (u * Real.log 2)

/-- **Exact natural-log Chernoff tilt identity**: for any `p : ℝ`, `q ∈ Set.Ioo 0 1`, and `u : ℝ`,
adding `binaryKLDiv p q` and `binaryChernoffObjNat p q u` produces the binary KL divergence from
`p` to the tilted Bernoulli parameter `r(u) = q * exp (-u) / (1 - q + q * exp (-u))`. -/
theorem binaryKLDiv_add_binaryChernoffObjNat (p : ℝ) {q : ℝ} (hq : q ∈ Set.Ioo 0 1) (u : ℝ) :
    binaryKLDiv p q + binaryChernoffObjNat p q u =
      binaryKLDiv p (q * Real.exp (-u) / (1 - q + q * Real.exp (-u))) := by
  set S : ℝ := 1 - q + q * Real.exp (-u)
  set r : ℝ := q * Real.exp (-u) / S
  have hr : r ∈ Set.Ioo 0 1 := tilted_prob_exp_mem_Ioo hq u
  have hS : 0 < S := add_pos (sub_pos.mpr hq.2) (mul_pos hq.1 (Real.exp_pos (-u)))
  have hr1 : 1 - r = (1 - q) / S := by dsimp [r]; rw [one_sub_div hS.ne']; dsimp [S]; ring
  have hlogr : Real.log r = Real.log q - u - Real.log S := by
    dsimp [r]
    rw [Real.log_div (mul_pos hq.1 (Real.exp_pos (-u))).ne' hS.ne',
      Real.log_mul hq.1.ne' (Real.exp_pos (-u)).ne', Real.log_exp]
    ring
  have hlog1r : Real.log (1 - r) = Real.log (1 - q) - Real.log S := by
    rw [hr1, Real.log_div (sub_pos.mpr hq.2).ne' hS.ne']
  rw [binaryKLDiv_eq_neg_binEntropy_sub p hq.1.ne' hq.2.ne,
    binaryKLDiv_eq_neg_binEntropy_sub p hr.1.ne' hr.2.ne, binaryChernoffObjNat_def, hlogr, hlog1r]
  dsimp only [S]
  ring

/-- **Exact base-2 Chernoff tilt identity**: for any `p : ℝ`, `q ∈ Set.Ioo 0 1`, and `u : ℝ`,
adding `binaryKLDivTwo p q` and `binaryChernoffObjTwo p q u` equals the base-2 binary KL divergence
from `p` to the tilted Bernoulli parameter `r(u) = q * 2^(-u) / (1 - q + q * 2^(-u))`. -/
theorem binaryKLDivTwo_add_binaryChernoffObjTwo (p : ℝ) {q : ℝ} (hq : q ∈ Set.Ioo 0 1) (u : ℝ) :
    binaryKLDivTwo p q + binaryChernoffObjTwo p q u =
      binaryKLDivTwo p (q * (2 : ℝ) ^ (-u) / (1 - q + q * (2 : ℝ) ^ (-u))) := by
  rw [binaryKLDivTwo_def, binaryChernoffObjTwo_eq_binaryChernoffObjNat, ← add_div,
    binaryKLDiv_add_binaryChernoffObjNat p hq (u * Real.log 2), ← two_rpow_neg_eq_exp,
    binaryKLDivTwo_def]

/-- Global natural-log Chernoff lower bound `-binaryKLDiv p q ≤ binaryChernoffObjNat p q u`. -/
theorem neg_binaryKLDiv_le_binaryChernoffObjNat {p q : ℝ} (hp : p ∈ Set.Icc 0 1)
    (hq : q ∈ Set.Ioo 0 1) (u : ℝ) :
    -binaryKLDiv p q ≤ binaryChernoffObjNat p q u := by
  have hnonneg : 0 ≤ binaryKLDiv p q + binaryChernoffObjNat p q u :=
    (binaryKLDiv_add_binaryChernoffObjNat p hq u) ▸
      binaryKLDiv_nonneg hp (tilted_prob_exp_mem_Ioo hq u)
  linarith

/-- Global base-2 Chernoff lower bound `-binaryKLDivTwo p q ≤ binaryChernoffObjTwo p q u`. -/
theorem neg_binaryKLDivTwo_le_binaryChernoffObjTwo {p q : ℝ} (hp : p ∈ Set.Icc 0 1)
    (hq : q ∈ Set.Ioo 0 1) (u : ℝ) :
    -binaryKLDivTwo p q ≤ binaryChernoffObjTwo p q u := by
  have hnonneg : 0 ≤ binaryKLDivTwo p q + binaryChernoffObjTwo p q u :=
    (binaryKLDivTwo_add_binaryChernoffObjTwo p hq u) ▸
      binaryKLDivTwo_nonneg hp (tilted_prob_two_mem_Ioo hq u)
  linarith

/-- Global base-2 upper-tail Chernoff lower bound
`-binaryKLDivTwo p q ≤ (-u) * p + Real.logb 2 (1 - q + q * (2 : ℝ) ^ u)`. -/
theorem neg_binaryKLDivTwo_le_binaryChernoffUpperTwo {p q : ℝ} (hp : p ∈ Set.Icc 0 1)
    (hq : q ∈ Set.Ioo 0 1) (u : ℝ) :
    -binaryKLDivTwo p q ≤ (-u) * p + Real.logb 2 (1 - q + q * (2 : ℝ) ^ u) := by
  rw [← binaryChernoffObjTwo_neg_right]
  exact neg_binaryKLDivTwo_le_binaryChernoffObjTwo hp hq (-u)

/-- Global natural-log upper-tail Chernoff lower bound
`-binaryKLDiv p q ≤ (-u) * p + Real.log (1 - q + q * Real.exp u)`. -/
theorem neg_binaryKLDiv_le_binaryChernoffUpperNat {p q : ℝ} (hp : p ∈ Set.Icc 0 1)
    (hq : q ∈ Set.Ioo 0 1) (u : ℝ) :
    -binaryKLDiv p q ≤ (-u) * p + Real.log (1 - q + q * Real.exp u) := by
  rw [← binaryChernoffObjNat_neg_right]
  exact neg_binaryKLDiv_le_binaryChernoffObjNat hp hq (-u)

private lemma tilted_exp_eq_iff {p q u : ℝ} (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) :
    q * Real.exp (-u) / (1 - q + q * Real.exp (-u)) = p ↔
      u = -Real.log (p * (1 - q) / (q * (1 - p))) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp.2
  have h1q : 0 < 1 - q := sub_pos.mpr hq.2
  have hS : 0 < 1 - q + q * Real.exp (-u) := add_pos h1q (mul_pos hq.1 (Real.exp_pos (-u)))
  have hden : 0 < q * (1 - p) := mul_pos hq.1 h1p
  have hratio : 0 < p * (1 - q) / (q * (1 - p)) := div_pos (mul_pos hp.1 h1q) hden
  calc q * Real.exp (-u) / (1 - q + q * Real.exp (-u)) = p
      ↔ q * Real.exp (-u) = p * (1 - q + q * Real.exp (-u)) := div_eq_iff hS.ne'
    _ ↔ q * (1 - p) * Real.exp (-u) = p * (1 - q) := by constructor <;> intro h <;> linarith
    _ ↔ Real.exp (-u) = p * (1 - q) / (q * (1 - p)) := by
        rw [eq_div_iff hden.ne', mul_comm (Real.exp (-u))]
    _ ↔ -u = Real.log (p * (1 - q) / (q * (1 - p))) :=
        ⟨fun h ↦ by rw [← h, Real.log_exp], fun h ↦ by rw [h, Real.exp_log hratio]⟩
    _ ↔ u = -Real.log (p * (1 - q) / (q * (1 - p))) := neg_eq_iff_eq_neg

/-- Unique natural-log Chernoff saddlepoint characterization for `p, q ∈ Set.Ioo 0 1`. -/
theorem binaryChernoffObjNat_eq_neg_binaryKLDiv_iff {p q u : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (hq : q ∈ Set.Ioo 0 1) :
    binaryChernoffObjNat p q u = -binaryKLDiv p q ↔
      u = -Real.log (p * (1 - q) / (q * (1 - p))) := by
  have hadd : binaryChernoffObjNat p q u = -binaryKLDiv p q ↔
      binaryKLDiv p q + binaryChernoffObjNat p q u = 0 := by constructor <;> intro h <;> linarith
  rw [hadd, binaryKLDiv_add_binaryChernoffObjNat p hq u,
    binaryKLDiv_eq_zero_iff ⟨hp.1.le, hp.2.le⟩ (tilted_prob_exp_mem_Ioo hq u), eq_comm,
    tilted_exp_eq_iff hp hq]

/-- Unique base-2 Chernoff saddlepoint characterization for `p, q ∈ Set.Ioo 0 1`. -/
theorem binaryChernoffObjTwo_eq_neg_binaryKLDivTwo_iff {p q u : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (hq : q ∈ Set.Ioo 0 1) :
    binaryChernoffObjTwo p q u = -binaryKLDivTwo p q ↔
      u = -Real.logb 2 (p * (1 - q) / (q * (1 - p))) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  rw [binaryChernoffObjTwo_eq_binaryChernoffObjNat, binaryKLDivTwo_def, ← neg_div,
    div_left_inj₀ hlog2.ne', binaryChernoffObjNat_eq_neg_binaryKLDiv_iff hp hq,
    ← Real.log_div_log, ← neg_div, eq_div_iff hlog2.ne']

/-- Unconstrained natural-log Chernoff saddlepoint attainment for `p, q ∈ Set.Ioo 0 1`. -/
theorem isLeast_binaryChernoffObjNat {p q : ℝ} (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) :
    IsLeast (Set.range (binaryChernoffObjNat p q)) (-binaryKLDiv p q) :=
  ⟨⟨-Real.log (p * (1 - q) / (q * (1 - p))),
      (binaryChernoffObjNat_eq_neg_binaryKLDiv_iff hp hq).mpr rfl⟩,
    fun _ ⟨u, hu⟩ ↦ hu ▸ neg_binaryKLDiv_le_binaryChernoffObjNat ⟨hp.1.le, hp.2.le⟩ hq u⟩

/-- Unconstrained base-2 Chernoff saddlepoint attainment for `p, q ∈ Set.Ioo 0 1`. -/
theorem isLeast_binaryChernoffObjTwo {p q : ℝ} (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) :
    IsLeast (Set.range (binaryChernoffObjTwo p q)) (-binaryKLDivTwo p q) :=
  ⟨⟨-Real.logb 2 (p * (1 - q) / (q * (1 - p))),
      (binaryChernoffObjTwo_eq_neg_binaryKLDivTwo_iff hp hq).mpr rfl⟩,
    fun _ ⟨u, hu⟩ ↦ hu ▸ neg_binaryKLDivTwo_le_binaryChernoffObjTwo ⟨hp.1.le, hp.2.le⟩ hq u⟩

private lemma odds_ratio_lt_one {p q : ℝ} (hp0 : 0 < p) (hpq : p < q) (hq1 : q < 1) :
    0 < p * (1 - q) / (q * (1 - p)) ∧ p * (1 - q) / (q * (1 - p)) < 1 := by
  have h1p : 0 < 1 - p := sub_pos.mpr (hpq.trans hq1)
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hden : 0 < q * (1 - p) := mul_pos (hp0.trans hpq) h1p
  exact ⟨div_pos (mul_pos hp0 h1q) hden, (div_lt_one hden).mpr (by nlinarith)⟩

private lemma odds_ratio_gt_one {p q : ℝ} (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1) :
    1 < p * (1 - q) / (q * (1 - p)) := by
  have hden : 0 < q * (1 - p) := mul_pos hq0 (sub_pos.mpr hp1)
  rw [one_lt_div hden]; nlinarith

/-- Base-2 lower-tail Chernoff tilt positivity and exact attainment for `0 < p < q < 1`. -/
theorem binaryChernoffObjTwo_tilt {p q : ℝ} (hp0 : 0 < p) (hpq : p < q) (hq1 : q < 1) :
    0 < -Real.logb 2 (p * (1 - q) / (q * (1 - p))) ∧
      binaryChernoffObjTwo p q (-Real.logb 2 (p * (1 - q) / (q * (1 - p)))) =
        -binaryKLDivTwo p q := by
  obtain ⟨hpos, hlt1⟩ := odds_ratio_lt_one hp0 hpq hq1
  exact ⟨neg_pos.mpr (Real.logb_neg one_lt_two hpos hlt1),
    (binaryChernoffObjTwo_eq_neg_binaryKLDivTwo_iff
      ⟨hp0, hpq.trans hq1⟩ ⟨hp0.trans hpq, hq1⟩).mpr rfl⟩

/-- Nonnegative-domain base-2 Chernoff saddlepoint theorem for `0 < p < q < 1`. -/
theorem isLeast_binaryChernoffObjTwo_Ici {p q : ℝ} (hp0 : 0 < p) (hpq : p < q) (hq1 : q < 1) :
    IsLeast (Set.range fun u : Set.Ici (0 : ℝ) ↦ binaryChernoffObjTwo p q u)
      (-binaryKLDivTwo p q) := by
  obtain ⟨hu_pos, hu_eq⟩ := binaryChernoffObjTwo_tilt hp0 hpq hq1
  exact ⟨⟨⟨-Real.logb 2 (p * (1 - q) / (q * (1 - p))), hu_pos.le⟩, hu_eq⟩,
    fun _ ⟨⟨u, _⟩, hu⟩ ↦ hu ▸ neg_binaryKLDivTwo_le_binaryChernoffObjTwo
      ⟨hp0.le, (hpq.trans hq1).le⟩ ⟨hp0.trans hpq, hq1⟩ u⟩

/-- Natural-log lower-tail Chernoff tilt positivity and exact attainment for `0 < p < q < 1`. -/
theorem binaryChernoffObjNat_tilt {p q : ℝ} (hp0 : 0 < p) (hpq : p < q) (hq1 : q < 1) :
    0 < -Real.log (p * (1 - q) / (q * (1 - p))) ∧
      binaryChernoffObjNat p q (-Real.log (p * (1 - q) / (q * (1 - p)))) = -binaryKLDiv p q := by
  obtain ⟨hpos, hlt1⟩ := odds_ratio_lt_one hp0 hpq hq1
  exact ⟨neg_pos.mpr (Real.log_neg hpos hlt1),
    (binaryChernoffObjNat_eq_neg_binaryKLDiv_iff
      ⟨hp0, hpq.trans hq1⟩ ⟨hp0.trans hpq, hq1⟩).mpr rfl⟩

/-- Nonnegative-domain natural-log Chernoff saddlepoint theorem for `0 < p < q < 1`. -/
theorem isLeast_binaryChernoffObjNat_Ici {p q : ℝ} (hp0 : 0 < p) (hpq : p < q) (hq1 : q < 1) :
    IsLeast (Set.range fun u : Set.Ici (0 : ℝ) ↦ binaryChernoffObjNat p q u)
      (-binaryKLDiv p q) := by
  obtain ⟨hu_pos, hu_eq⟩ := binaryChernoffObjNat_tilt hp0 hpq hq1
  exact ⟨⟨⟨-Real.log (p * (1 - q) / (q * (1 - p))), hu_pos.le⟩, hu_eq⟩,
    fun _ ⟨⟨u, _⟩, hu⟩ ↦ hu ▸ neg_binaryKLDiv_le_binaryChernoffObjNat
      ⟨hp0.le, (hpq.trans hq1).le⟩ ⟨hp0.trans hpq, hq1⟩ u⟩

/-- Base-2 upper-tail Chernoff tilt positivity and exact attainment for `0 < q < p < 1`. -/
theorem binaryChernoffUpperTwo_tilt {p q : ℝ} (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1) :
    0 < Real.logb 2 (p * (1 - q) / (q * (1 - p))) ∧
      (-Real.logb 2 (p * (1 - q) / (q * (1 - p)))) * p +
          Real.logb 2 (1 - q + q * (2 : ℝ) ^ (Real.logb 2 (p * (1 - q) / (q * (1 - p))))) =
        -binaryKLDivTwo p q := by
  refine ⟨Real.logb_pos one_lt_two (odds_ratio_gt_one hq0 hqp hp1), ?_⟩
  rw [← binaryChernoffObjTwo_neg_right]
  exact (binaryChernoffObjTwo_eq_neg_binaryKLDivTwo_iff
    ⟨hq0.trans hqp, hp1⟩ ⟨hq0, hqp.trans hp1⟩).mpr rfl

/-- Nonnegative-domain base-2 upper-tail Chernoff saddlepoint theorem for `0 < q < p < 1`. -/
theorem isLeast_binaryChernoffUpperTwo_Ici {p q : ℝ} (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1) :
    IsLeast
      (Set.range fun u : Set.Ici (0 : ℝ) ↦
        (-(u : ℝ)) * p + Real.logb 2 (1 - q + q * (2 : ℝ) ^ (u : ℝ)))
      (-binaryKLDivTwo p q) := by
  obtain ⟨hu_pos, hu_eq⟩ := binaryChernoffUpperTwo_tilt hq0 hqp hp1
  exact ⟨⟨⟨Real.logb 2 (p * (1 - q) / (q * (1 - p))), hu_pos.le⟩, hu_eq⟩,
    fun _ ⟨⟨u, _⟩, hu⟩ ↦ hu ▸ neg_binaryKLDivTwo_le_binaryChernoffUpperTwo
      ⟨(hq0.trans hqp).le, hp1.le⟩ ⟨hq0, hqp.trans hp1⟩ u⟩

/-- Nonnegative-domain natural-log upper-tail Chernoff saddlepoint theorem for `0 < q < p < 1`. -/
theorem isLeast_binaryChernoffUpperNat_Ici {p q : ℝ} (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1) :
    IsLeast
      (Set.range fun u : Set.Ici (0 : ℝ) ↦
        (-(u : ℝ)) * p + Real.log (1 - q + q * Real.exp (u : ℝ)))
      (-binaryKLDiv p q) := by
  have hu_pos : 0 < Real.log (p * (1 - q) / (q * (1 - p))) :=
    Real.log_pos (odds_ratio_gt_one hq0 hqp hp1)
  have hu_eq :
      (-Real.log (p * (1 - q) / (q * (1 - p)))) * p +
          Real.log (1 - q + q * Real.exp (Real.log (p * (1 - q) / (q * (1 - p))))) =
        -binaryKLDiv p q := by
    rw [← binaryChernoffObjNat_neg_right]
    exact (binaryChernoffObjNat_eq_neg_binaryKLDiv_iff
      ⟨hq0.trans hqp, hp1⟩ ⟨hq0, hqp.trans hp1⟩).mpr rfl
  exact ⟨⟨⟨Real.log (p * (1 - q) / (q * (1 - p))), hu_pos.le⟩, hu_eq⟩,
    fun _ ⟨⟨u, _⟩, hu⟩ ↦ hu ▸ neg_binaryKLDiv_le_binaryChernoffUpperNat
      ⟨(hq0.trans hqp).le, hp1.le⟩ ⟨hq0, hqp.trans hp1⟩ u⟩

end ChernoffTilt

/-! ### Concrete numerical evaluations -/

section NumericalWitnesses

/-- Concrete diagonal evaluation `binaryKLDivTwo (1 / 2) (1 / 2) = 0`. -/
theorem binaryKLDivTwo_half_half : binaryKLDivTwo (1 / 2) (1 / 2) = 0 :=
  binaryKLDivTwo_self (1 / 2)

/-- Concrete boundary evaluation `binaryKLDivTwo 0 (1 / 2) = 1`. -/
theorem binaryKLDivTwo_zero_half : binaryKLDivTwo 0 (1 / 2) = 1 := by
  rw [binaryKLDivTwo_zero_left, show (1 - (1 / 2 : ℝ)) = (2 : ℝ)⁻¹ by norm_num,
    Real.logb_inv, neg_neg, Real.logb_self_eq_one one_lt_two]

/-- Concrete boundary evaluation `binaryKLDivTwo 1 (1 / 4) = 2`. -/
theorem binaryKLDivTwo_one_quarter : binaryKLDivTwo 1 (1 / 4) = 2 := by
  rw [binaryKLDivTwo_one_left, show (1 / 4 : ℝ) = ((2 : ℝ) ^ (2 : ℕ))⁻¹ by norm_num,
    Real.logb_inv, neg_neg, Real.logb_pow, Real.logb_self_eq_one one_lt_two]
  norm_num

/-- Concrete interior rational evaluation
`binaryKLDivTwo (1 / 4) (1 / 2) = (3 / 4) * Real.logb 2 3 - 1`. -/
theorem binaryKLDivTwo_quarter_half :
    binaryKLDivTwo (1 / 4) (1 / 2) = (3 / 4 : ℝ) * Real.logb 2 3 - 1 := by
  rw [binaryKLDivTwo_eq_logb]
  have h1 : (1 / 4 : ℝ) / (1 / 2) = (2 : ℝ)⁻¹ := by norm_num
  have h2 : (1 - (1 / 4 : ℝ)) / (1 - 1 / 2) = (3 : ℝ) / 2 := by norm_num
  have h3 : (1 - (1 / 4 : ℝ)) = 3 / 4 := by norm_num
  rw [h1, h2, h3, Real.logb_inv, Real.logb_self_eq_one one_lt_two,
    Real.logb_div (by norm_num) (by norm_num), Real.logb_self_eq_one one_lt_two]
  ring

end NumericalWitnesses

end InformationTheory
