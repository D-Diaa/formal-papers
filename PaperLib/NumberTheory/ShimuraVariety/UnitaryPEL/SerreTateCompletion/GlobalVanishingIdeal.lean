/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.SerreTateCompletion.MultiPlaceDivisibility
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Global Serre--Tate Vanishing Ideal Norms, Hinge Bounds, and Formal-Inversion Rounding

Building on `MultiPlaceDivisibility`, this module establishes quantitative logarithmic ideal-norm
lower bounds and uniform prime-summed Lubin--Tate formal-inversion rounding bounds, together with
closed `0`-binder numerical realizations and drop-one sharpness counterexamples, under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Logarithmic norm and hinge-minus-defect lower bound**:
   Defines the continuous Cartier jet hinge `cartierJetHinge w a p = max 0 (w - a / p^2)`, the
   prime-summed hinge `globalCartierHingeSum`, and the formal-inversion defect sum
   `globalFormalInversionDefectSum`, proving the exact logarithmic norm formula for
   `globalSerreTateIdeal` and the unconditional lower bound
   `logAbsNorm_globalSerreTateIdeal_ge_hinge_sub_defect`.
2. **Prime-summed formal-inversion rounding bound (`O(√a)`)**:
   Defines the exact height-$2$ Lubin--Tate formal-inversion rounding discrepancy
   `formalInversionRounding a p = (a - 1) / (p^2 - 1) - ⌊(a - 1) / (p^2 - 1)⌋` and proves
   `primeSummed_formalInversion_rounding_le_sqrt` (uniformly bounded by `(3 * log 4) * √a` via
   Chebyshev's bound `Chebyshev.theta_le_log4_mul_x` and finite Abel summation, independent of
   `|P|`), together with the unweighted `≤ 2 * √a` bound and combined smooth-defect norm estimate.
3. **Closed `0`-binder ground realizations and drop-one sharpness counterexamples**:
   Realizes the full two-prime (`pInert = {2, 3}`, `a = 4`, `x = 18`) Lubin--Tate formal-inversion
   chain over `ℚ` (with active valuation drop at `p = 2` and zero defect at `p = 3`), evaluates
   `P = {2, 3, 5}` at `a = 10`, and establishes six `0`-binder drop-one sharpness counterexamples
   for split-place integrality, dominance `eP ≤ vP` (exact pole `-1/2` at `a = 4`), pairwise
   primality, defect subtraction, fractional rounding, and Chebyshev primality.

## Main definitions

* `cartierJetHinge`, `globalCartierHingeSum`, `globalFormalInversionDefectSum`
* `formalInversionRounding`, `twoThreeRatProfile`

## Main results

* `logAbsNorm_globalSerreTateIdeal_eq`
* `logAbsNorm_globalSerreTateIdeal_ge_hinge_sub_defect`
* `primeSummed_formalInversion_rounding_le_sqrt`
* `primeSummed_formalInversion_rounding_unweighted_le_sqrt`
* `twoThreeRatProfile_vanishingIdeal`, `twoThreeRatProfile_nonConstantMatrix_vanishingIdeal`
* `twoThreeFiveRounding_at_ten`
* `dropSplitExpansion_threeFifths_no_integralLift`, `dropDominance_lubinTatePole_at_four`
* `dropPrimality_nonCoprime_twoFour_not_mem_prod`, `dropDefectSub_logAbsNorm_lt_hinge`
* `dropRounding_unroundedDefect_gt_sqrt`, `dropPrimality_compositeLogSum_gt_chebyshev`

## References

* N. M. Katz, *Serre--Tate local moduli*, in *Surfaces Algébriques*, Lecture Notes in Mathematics
  **868**, Springer, 1981, pp. 138--202 (MR0638599).
* J. Lubin and J. Tate, *Formal complex multiplication in local fields*, Ann. of Math. (2) **81**
  (1965), 380--387 (MR0172878).
* J.-P. Serre and J. Tate, *Good reduction of abelian varieties*, Ann. of Math. (2) **88**
  (1968), 492--517 (MR0236190).
* B. H. Gross and M. J. Hopkins, *Equivariant vector bundles on the Lubin--Tate moduli space*,
  Contemp. Math. **158** (1994), 23--88 (MR1263712).
-/

public section
noncomputable section

open Finset Ideal IsDedekindDomain NumberField PowerSeries Real
open scoped BigOperators

namespace PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.SerreTateCompletion

/-! ### 1. Logarithmic Ideal Norms and the Cartier Hinge-Minus-Defect Lower Bound -/

section HingeLowerBound

/-- Continuous height-$2$ Cartier jet hinge $\max(0, w - a / p^2)$ for jet threshold `w`,
derivative order `a`, and inert prime `p`. -/
@[expose] def cartierJetHinge (w a p : ℕ) : ℝ :=
  max (0 : ℝ) ((w : ℝ) - (a : ℝ) / ((p : ℝ) ^ 2))

/-- Prime-summed logarithmic Cartier hinge
$\sum_{p \in P_{\mathrm{inert}}} \mathrm{hinge}(w(p), a, p) \log p$. -/
@[expose] def globalCartierHingeSum {K E : Type*} [Field K] [Field E] [NumberField E]
    (prof : MultiPlaceJetProfile K E) : ℝ :=
  ∑ p ∈ prof.pInert, cartierJetHinge (prof.w p) prof.a p * Real.log (p : ℝ)

/-- Prime-summed logarithmic Lubin--Tate formal-inversion defect
$\sum_{p \in P_{\mathrm{inert}}} eP(p) \log p$. -/
@[expose] def globalFormalInversionDefectSum {K E : Type*} [Field K] [Field E] [NumberField E]
    (prof : MultiPlaceJetProfile K E) : ℝ :=
  ∑ p ∈ prof.pInert, (prof.eP p : ℝ) * Real.log (p : ℝ)

/-- `cartierJetHinge` is always nonnegative. -/
theorem cartierJetHinge_nonneg (w a p : ℕ) : 0 ≤ cartierJetHinge w a p :=
  le_max_left 0 _

/-- At zero jet threshold, `cartierJetHinge 0 a p = 0`. -/
@[simp] theorem cartierJetHinge_zero_left (a p : ℕ) : cartierJetHinge 0 a p = 0 := by
  unfold cartierJetHinge
  have hnn : 0 ≤ (a : ℝ) / ((p : ℝ) ^ 2) := by positivity
  simp [hnn]

/-- The continuous Cartier jet hinge is bounded above by the discrete Weierstrass Cartier jump
`cartierJumpLower w a p = w - ⌊a / p^2⌋` for every `1 ≤ p`. -/
theorem cartierJetHinge_le_cartierJumpLower {w a p : ℕ} (hp : 1 ≤ p) :
    cartierJetHinge w a p ≤ (cartierJumpLower w a p : ℝ) := by
  unfold cartierJetHinge
  rw [cartierJumpLower_eq]
  refine max_le (Nat.cast_nonneg _) ?_
  have hp2 : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
  have hdiv : ((a / p ^ 2 : ℕ) : ℝ) ≤ (a : ℝ) / ((p : ℝ) ^ 2) := by
    rw [le_div_iff₀ hp2]
    have hnat : a / p ^ 2 * p ^ 2 ≤ a := Nat.div_mul_le_self a (p ^ 2)
    exact_mod_cast hnat
  by_cases hle : a / p ^ 2 ≤ w
  · rw [Nat.cast_sub hle]
    linarith
  · have hlt : (w : ℝ) ≤ ((a / p ^ 2 : ℕ) : ℝ) := by
      have : w ≤ a / p ^ 2 := by omega
      exact_mod_cast this
    have hzero : w - a / p ^ 2 = 0 := Nat.sub_eq_zero_of_le (by omega)
    rw [hzero, Nat.cast_zero]
    linarith

/-- Exact logarithmic absolute norm of `globalSerreTateIdeal prof` when `prof.pInert` consists
of rational primes:
$\log N(J) = [E : \mathbb{Q}] \sum_{p \in P_{\mathrm{inert}}} (vP(p) - eP(p))_+ \log p$. -/
theorem logAbsNorm_globalSerreTateIdeal_eq {K E : Type*} [Field K] [Field E] [NumberField E]
    (prof : MultiPlaceJetProfile K E) (hP : ∀ p ∈ prof.pInert, p.Prime) :
    Real.log (Ideal.absNorm (globalSerreTateIdeal prof) : ℝ) =
      (Module.finrank ℚ E : ℝ) *
        ∑ p ∈ prof.pInert, (netCartierExp prof p : ℝ) * Real.log (p : ℝ) := by
  rw [absNorm_globalSerreTateIdeal, Nat.cast_prod]
  have hne : ∀ p ∈ prof.pInert,
      ((p ^ (Module.finrank ℚ E * netCartierExp prof p) : ℕ) : ℝ) ≠ 0 := fun p hp => by
    have hp0 : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (hP p hp).pos
    rw [Nat.cast_pow]
    exact (pow_pos hp0 _).ne'
  rw [Real.log_prod hne, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_mul]
  ring

/-- **Logarithmic Ideal-Norm Hinge-Minus-Defect Lower Bound**: whenever `prof.pInert` consists of
rational primes and the local Cartier jump exponents satisfy
`cartierJetHinge (prof.w p) prof.a p ≤ prof.vP p`, the logarithmic absolute norm of
`globalSerreTateIdeal prof` is bounded below by
`[E : ℚ] * (globalCartierHingeSum prof - globalFormalInversionDefectSum prof)`. -/
theorem logAbsNorm_globalSerreTateIdeal_ge_hinge_sub_defect {K E : Type*} [Field K] [Field E]
    [NumberField E] (prof : MultiPlaceJetProfile K E) (hP : ∀ p ∈ prof.pInert, p.Prime)
    (hHinge : ∀ p ∈ prof.pInert, cartierJetHinge (prof.w p) prof.a p ≤ (prof.vP p : ℝ)) :
    (Module.finrank ℚ E : ℝ) *
        (globalCartierHingeSum prof - globalFormalInversionDefectSum prof) ≤
      Real.log (Ideal.absNorm (globalSerreTateIdeal prof) : ℝ) := by
  rw [logAbsNorm_globalSerreTateIdeal_eq prof hP]
  unfold globalCartierHingeSum globalFormalInversionDefectSum
  rw [← Finset.sum_sub_distrib]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  refine Finset.sum_le_sum fun p hp => ?_
  rw [← sub_mul]
  have hlog_nn : 0 ≤ Real.log (p : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (hP p hp).one_lt.le)
  refine mul_le_mul_of_nonneg_right ?_ hlog_nn
  have hnet : (prof.vP p : ℝ) - (prof.eP p : ℝ) ≤ (netCartierExp prof p : ℝ) := by
    rw [netCartierExp_eq]
    by_cases hle : prof.eP p ≤ prof.vP p
    · rw [Nat.cast_sub hle]
    · have hzero : prof.vP p - prof.eP p = 0 := Nat.sub_eq_zero_of_le (by omega)
      rw [hzero, Nat.cast_zero]
      have hlt : (prof.vP p : ℝ) ≤ (prof.eP p : ℝ) := by
        exact_mod_cast (by omega : prof.vP p ≤ prof.eP p)
      linarith
  linarith [hHinge p hp]

/-- Corollary of `logAbsNorm_globalSerreTateIdeal_ge_hinge_sub_defect` under the discrete
Weierstrass Cartier-jump hypothesis `cartierJumpLower (prof.w p) prof.a p ≤ prof.vP p`. -/
theorem logAbsNorm_globalSerreTateIdeal_ge_hinge_sub_defect_of_cartierJumpLower {K E : Type*}
    [Field K] [Field E] [NumberField E] (prof : MultiPlaceJetProfile K E)
    (hP : ∀ p ∈ prof.pInert, p.Prime)
    (hJump : ∀ p ∈ prof.pInert, cartierJumpLower (prof.w p) prof.a p ≤ prof.vP p) :
    (Module.finrank ℚ E : ℝ) *
        (globalCartierHingeSum prof - globalFormalInversionDefectSum prof) ≤
      Real.log (Ideal.absNorm (globalSerreTateIdeal prof) : ℝ) :=
  logAbsNorm_globalSerreTateIdeal_ge_hinge_sub_defect prof hP fun p hp =>
    (cartierJetHinge_le_cartierJumpLower (hP p hp).one_lt.le).trans
      (by exact_mod_cast hJump p hp)

/-- Subset monotonicity of `logAbsNorm (globalSerreTateIdeal prof)` along any sub-collection
`P₀ ⊆ prof.pInert`. -/
theorem logAbsNorm_globalSerreTateIdeal_ge_subset {K E : Type*} [Field K] [Field E]
    [NumberField E] (prof : MultiPlaceJetProfile K E) (hP : ∀ p ∈ prof.pInert, p.Prime)
    {P₀ : Finset ℕ} (hsub : P₀ ⊆ prof.pInert) :
    (Module.finrank ℚ E : ℝ) *
        ∑ p ∈ P₀, (netCartierExp prof p : ℝ) * Real.log (p : ℝ) ≤
      Real.log (Ideal.absNorm (globalSerreTateIdeal prof) : ℝ) := by
  rw [logAbsNorm_globalSerreTateIdeal_eq prof hP]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => ?_
  have hlog_nn : 0 ≤ Real.log (p : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (hP p hp).one_lt.le)
  exact mul_nonneg (Nat.cast_nonneg _) hlog_nn

end HingeLowerBound

/-! ### 2. Prime-Summed Lubin--Tate Formal-Inversion Rounding Bounds (`O(√a)`) -/

section FormalInversionRounding

/-- The exact height-$2$ Lubin--Tate formal-inversion fractional rounding discrepancy at derivative
order `a` and prime `p`:
$\frac{(a - 1)}{p^2 - 1} - \left\lfloor \frac{a - 1}{p^2 - 1} \right\rfloor \in [0, 1)$. -/
@[expose] def formalInversionRounding (a p : ℕ) : ℝ :=
  ((a - 1 : ℕ) : ℝ) / ((p ^ 2 - 1 : ℕ) : ℝ) - (supersingularDefectExp a p : ℝ)

/-- `formalInversionRounding 0 p = 0`. -/
@[simp] theorem formalInversionRounding_zero (p : ℕ) :
    formalInversionRounding 0 p = 0 := by
  unfold formalInversionRounding
  rw [supersingularDefectExp_eq]
  simp

/-- `formalInversionRounding 1 p = 0`. -/
@[simp] theorem formalInversionRounding_one (p : ℕ) :
    formalInversionRounding 1 p = 0 := by
  unfold formalInversionRounding
  rw [supersingularDefectExp_eq]
  simp

/-- `formalInversionRounding a p` is nonnegative for every `2 ≤ p`. -/
theorem formalInversionRounding_nonneg {a p : ℕ} (hp : 2 ≤ p) :
    0 ≤ formalInversionRounding a p := by
  unfold formalInversionRounding
  rw [supersingularDefectExp_eq]
  have hp2 : 4 ≤ p ^ 2 := by nlinarith
  have hd : 0 < p ^ 2 - 1 := by omega
  have hdR : (0 : ℝ) < ((p ^ 2 - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hd
  rw [sub_nonneg, le_div_iff₀ hdR]
  have hnat : (a - 1) / (p ^ 2 - 1) * (p ^ 2 - 1) ≤ a - 1 := Nat.div_mul_le_self _ _
  exact_mod_cast hnat

/-- `formalInversionRounding a p` is strictly less than `1` for every `2 ≤ p`. -/
theorem formalInversionRounding_lt_one {a p : ℕ} (hp : 2 ≤ p) :
    formalInversionRounding a p < 1 := by
  unfold formalInversionRounding
  rw [supersingularDefectExp_eq]
  have hp2 : 4 ≤ p ^ 2 := by nlinarith
  have hd : 0 < p ^ 2 - 1 := by omega
  have hdR : (0 : ℝ) < ((p ^ 2 - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hd
  have hlt : a - 1 < ((a - 1) / (p ^ 2 - 1) + 1) * (p ^ 2 - 1) := by
    have hmod := Nat.div_add_mod (a - 1) (p ^ 2 - 1)
    have hrem := Nat.mod_lt (a - 1) hd
    nlinarith
  have hltR : ((a - 1 : ℕ) : ℝ) <
      (((a - 1) / (p ^ 2 - 1) : ℕ) : ℝ) * ((p ^ 2 - 1 : ℕ) : ℝ) + ((p ^ 2 - 1 : ℕ) : ℝ) := by
    have hcast : (((a - 1 : ℕ) : ℝ)) <
        ((((a - 1) / (p ^ 2 - 1) + 1) * (p ^ 2 - 1) : ℕ) : ℝ) := by exact_mod_cast hlt
    push_cast at hcast
    linarith
  rw [sub_lt_iff_lt_add, div_lt_iff₀ hdR]
  linarith

/-- For `a < p ^ 2`, `supersingularDefectExp a p = 0`, so `formalInversionRounding a p` equals
the raw ratio `(a - 1) / (p^2 - 1)`. -/
theorem formalInversionRounding_eq_div_of_lt_sq {a p : ℕ} (ha : a < p ^ 2) :
    formalInversionRounding a p = ((a - 1 : ℕ) : ℝ) / ((p ^ 2 - 1 : ℕ) : ℝ) := by
  unfold formalInversionRounding
  rw [supersingularDefectExp_eq_zero_of_lt_sq ha, Nat.cast_zero, sub_zero]

/-- Sharp tail comparison: whenever `2 ≤ p` and `a ≤ p ^ 2`,
`((a - 1 : ℕ) : ℝ) / ((p^2 - 1 : ℕ) : ℝ) ≤ (a : ℝ) / (p : ℝ) ^ 2`. -/
theorem div_sq_sub_one_le_div_sq {a p : ℕ} (hp : 2 ≤ p) (ha : a ≤ p ^ 2) :
    ((a - 1 : ℕ) : ℝ) / ((p ^ 2 - 1 : ℕ) : ℝ) ≤ (a : ℝ) / ((p : ℝ) ^ 2) := by
  have hp2 : 4 ≤ p ^ 2 := by nlinarith
  have hd : 0 < p ^ 2 - 1 := by omega
  have hdR : (0 : ℝ) < ((p ^ 2 - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hd
  have hp2R : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
  rw [div_le_div_iff₀ hdR hp2R]
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  · have hnat : (a - 1) * p ^ 2 ≤ a * (p ^ 2 - 1) := by
      zify [show 1 ≤ a by omega, show 1 ≤ p ^ 2 by nlinarith]
      nlinarith
    have hcast : (((a - 1) * p ^ 2 : ℕ) : ℝ) ≤ ((a * (p ^ 2 - 1) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hcast
    exact hcast

/-- One-step increment identity for `Chebyshev.theta`:
`Chebyshev.theta n - Chebyshev.theta (n - 1) = if n.Prime then Real.log n else 0` for `n ≥ 1`. -/
private lemma chebyshev_theta_sub_pred {n : ℕ} (hn : 1 ≤ n) :
    Chebyshev.theta (n : ℝ) - Chebyshev.theta ((n - 1 : ℕ) : ℝ) =
      if n.Prime then Real.log (n : ℝ) else 0 := by
  rw [Chebyshev.theta_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast, Nat.floor_natCast]
  have hins : Finset.Icc 0 n = insert n (Finset.Icc 0 (n - 1)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotmem : n ∉ Finset.Icc 0 (n - 1) := by simp; omega
  rw [hins, Finset.filter_insert]
  split_ifs with hp
  · rw [Finset.sum_insert (fun h => hnotmem (Finset.mem_filter.mp h).1)]
    ring
  · ring

/-- Finite Abel summation identity on `Finset.Icc (K + 1) M` for `K + 1 ≤ M`. -/
private lemma abel_sum_Icc (θ f : ℕ → ℝ) {K M : ℕ} (hKM : K + 1 ≤ M) :
    ∑ n ∈ Finset.Icc (K + 1) M, (θ n - θ (n - 1)) * f n =
      θ M * f M - θ K * f (K + 1) +
        ∑ n ∈ Finset.Icc (K + 1) (M - 1), θ n * (f n - f (n + 1)) := by
  induction M with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hKM with heq | hlt
    · obtain rfl : m = K := by omega
      simp only [Nat.add_sub_cancel, Finset.Icc_self, Finset.sum_singleton,
        Finset.Icc_eq_empty (by omega : ¬ m + 1 ≤ m), Finset.sum_empty, add_zero]
      ring
    · have hKm : K + 1 ≤ m := by omega
      have hrec := ih hKm
      have hIcc1 : Finset.Icc (K + 1) (m + 1) = insert (m + 1) (Finset.Icc (K + 1) m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hIcc2 : Finset.Icc (K + 1) m = insert m (Finset.Icc (K + 1) (m - 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hm_notin : m ∉ Finset.Icc (K + 1) (m - 1) := by simp; omega
      have hm1_notin : m + 1 ∉ Finset.Icc (K + 1) m := by simp
      rw [hIcc1, Finset.sum_insert hm1_notin, hrec]
      have hm1 : (m + 1) - 1 = m := by omega
      rw [hm1, hIcc2, Finset.sum_insert hm_notin]
      ring

/-- Telescoping bound `∑_{n = K + 1}^{M - 1} (1 / n - 1 / (n + 1)) = 1 / (K + 1) - 1 / M`. -/
private lemma sum_inv_sub_inv_succ {K M : ℕ} (hKM : K + 1 ≤ M) :
    ∑ n ∈ Finset.Icc (K + 1) (M - 1),
        ((1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) =
      (1 : ℝ) / ((K + 1 : ℕ) : ℝ) - (1 : ℝ) / (M : ℝ) := by
  induction M with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hKM with heq | hlt
    · obtain rfl : m = K := by omega
      simp
    · have hKm : K + 1 ≤ m := by omega
      have hIcc : Finset.Icc (K + 1) m = insert m (Finset.Icc (K + 1) (m - 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hm_notin : m ∉ Finset.Icc (K + 1) (m - 1) := by simp; omega
      have hm1 : (m + 1) - 1 = m := by omega
      rw [hm1, hIcc, Finset.sum_insert hm_notin, ih hKm]
      ring

/-- Chebyshev--Abel upper bound for prime reciprocal squares weighted by `log p`:
`∑_{p ∈ P, p > K} log p / p^2 ≤ (2 * log 4) / (K + 1)`. -/
private lemma sum_log_div_sq_gt_le {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (K : ℕ) :
    ∑ p ∈ P.filter (fun p => K < p), Real.log (p : ℝ) / ((p : ℝ) ^ 2) ≤
      (2 * Real.log 4) / ((K + 1 : ℕ) : ℝ) := by
  set Q := P.filter (fun p => K < p)
  by_cases hQ : Q.Nonempty
  · set M := Q.max' hQ
    have hKM : K + 1 ≤ M := by
      have hmem := Finset.max'_mem Q hQ
      have hgt : K < M := (Finset.mem_filter.mp hmem).2
      omega
    have hsub : Q ⊆ Finset.Icc (K + 1) M := fun p hp => by
      rw [Finset.mem_Icc]
      exact ⟨by have := (Finset.mem_filter.mp hp).2; omega, Finset.le_max' Q p hp⟩
    have hstep1 :
        ∑ p ∈ Q, Real.log (p : ℝ) / ((p : ℝ) ^ 2) ≤
          ∑ n ∈ Finset.Icc (K + 1) M,
            (Chebyshev.theta (n : ℝ) - Chebyshev.theta ((n - 1 : ℕ) : ℝ)) *
              ((1 : ℝ) / ((n : ℝ) ^ 2)) := by
      calc
        ∑ p ∈ Q, Real.log (p : ℝ) / ((p : ℝ) ^ 2)
          = ∑ p ∈ Q,
              (Chebyshev.theta (p : ℝ) - Chebyshev.theta ((p - 1 : ℕ) : ℝ)) *
                ((1 : ℝ) / ((p : ℝ) ^ 2)) := by
            refine Finset.sum_congr rfl fun p hp => ?_
            have hp_prime : p.Prime := hP p (Finset.mem_filter.mp hp).1
            rw [chebyshev_theta_sub_pred hp_prime.one_lt.le]
            simp only [hp_prime, ↓reduceIte]
            rw [div_eq_mul_one_div]
        _ ≤ ∑ n ∈ Finset.Icc (K + 1) M,
              (Chebyshev.theta (n : ℝ) - Chebyshev.theta ((n - 1 : ℕ) : ℝ)) *
                ((1 : ℝ) / ((n : ℝ) ^ 2)) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun n hn _ => ?_
            rw [Finset.mem_Icc] at hn
            rw [chebyshev_theta_sub_pred (by omega)]
            split_ifs with hnp
            · exact mul_nonneg (Real.log_nonneg (by exact_mod_cast hnp.one_lt.le)) (by positivity)
            · simp
    have habel := abel_sum_Icc (fun n => Chebyshev.theta (n : ℝ))
      (fun n => (1 : ℝ) / ((n : ℝ) ^ 2)) hKM
    have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have hK1_pos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have htermM : Chebyshev.theta (M : ℝ) * ((1 : ℝ) / ((M : ℝ) ^ 2)) ≤
        Real.log 4 / (M : ℝ) := by
      have hth := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg M)
      calc
        Chebyshev.theta (M : ℝ) * ((1 : ℝ) / ((M : ℝ) ^ 2))
          ≤ (Real.log 4 * (M : ℝ)) * ((1 : ℝ) / ((M : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_right hth (by positivity)
        _ = Real.log 4 / (M : ℝ) := by field_simp
    have htermK : 0 ≤ Chebyshev.theta (K : ℝ) * ((1 : ℝ) / (((K + 1 : ℕ) : ℝ) ^ 2)) :=
      mul_nonneg (Chebyshev.theta_nonneg _) (by positivity)
    have hbody :
        ∑ n ∈ Finset.Icc (K + 1) (M - 1),
          Chebyshev.theta (n : ℝ) *
            ((1 : ℝ) / ((n : ℝ) ^ 2) - (1 : ℝ) / (((n + 1 : ℕ) : ℝ) ^ 2)) ≤
        (2 * Real.log 4) * ((1 : ℝ) / ((K + 1 : ℕ) : ℝ) - (1 : ℝ) / (M : ℝ)) := by
      rw [← sum_inv_sub_inv_succ hKM, Finset.mul_sum]
      refine Finset.sum_le_sum fun n hn => ?_
      rw [Finset.mem_Icc] at hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hdiff_nn : 0 ≤ (1 : ℝ) / ((n : ℝ) ^ 2) - (1 : ℝ) / (((n + 1 : ℕ) : ℝ) ^ 2) := by
        rw [sub_nonneg]
        refine one_div_le_one_div_of_le (by positivity) ?_
        have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
        nlinarith
      have hth := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg n)
      have halg : (n : ℝ) * ((1 : ℝ) / ((n : ℝ) ^ 2) - (1 : ℝ) / (((n + 1 : ℕ) : ℝ) ^ 2)) ≤
          2 * ((1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
        have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; rfl
        rw [hcast]
        field_simp
        nlinarith
      calc
        Chebyshev.theta (n : ℝ) *
            ((1 : ℝ) / ((n : ℝ) ^ 2) - (1 : ℝ) / (((n + 1 : ℕ) : ℝ) ^ 2))
          ≤ (Real.log 4 * (n : ℝ)) *
              ((1 : ℝ) / ((n : ℝ) ^ 2) - (1 : ℝ) / (((n + 1 : ℕ) : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_right hth hdiff_nn
        _ = Real.log 4 *
              ((n : ℝ) * ((1 : ℝ) / ((n : ℝ) ^ 2) - (1 : ℝ) / (((n + 1 : ℕ) : ℝ) ^ 2))) := by
            ring
        _ ≤ Real.log 4 * (2 * ((1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n + 1 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left halg hlog4_nn
        _ = (2 * Real.log 4) * ((1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) := by ring
    have hlogM_nn : 0 ≤ Real.log 4 / (M : ℝ) := div_nonneg hlog4_nn hM_pos.le
    calc
      ∑ p ∈ Q, Real.log (p : ℝ) / ((p : ℝ) ^ 2)
        ≤ Chebyshev.theta (M : ℝ) * ((1 : ℝ) / ((M : ℝ) ^ 2)) -
            Chebyshev.theta (K : ℝ) * ((1 : ℝ) / (((K + 1 : ℕ) : ℝ) ^ 2)) +
            ∑ n ∈ Finset.Icc (K + 1) (M - 1),
              Chebyshev.theta (n : ℝ) *
                ((1 : ℝ) / ((n : ℝ) ^ 2) - (1 : ℝ) / (((n + 1 : ℕ) : ℝ) ^ 2)) := by
          linarith [hstep1, habel]
      _ ≤ Real.log 4 / (M : ℝ) - 0 +
            (2 * Real.log 4) * ((1 : ℝ) / ((K + 1 : ℕ) : ℝ) - (1 : ℝ) / (M : ℝ)) := by
          linarith [htermM, htermK, hbody]
      _ = (2 * Real.log 4) / ((K + 1 : ℕ) : ℝ) - Real.log 4 / (M : ℝ) := by ring
      _ ≤ (2 * Real.log 4) / ((K + 1 : ℕ) : ℝ) := by linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hQ, Finset.sum_empty]
    have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    positivity

/-- **Prime-Summed Lubin--Tate Formal-Inversion Rounding Bound (`O(√a)`)**: for any finite set
`P` of rational primes and any derivative order `a : ℕ`, the logarithmic prime-summed
height-$2$ formal-inversion rounding discrepancy is bounded uniformly (independently of `|P|`)
by `(3 * Real.log 4) * Real.sqrt (a : ℝ)`. -/
theorem primeSummed_formalInversion_rounding_le_sqrt (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (a : ℕ) :
    ∑ p ∈ P, formalInversionRounding a p * Real.log (p : ℝ) ≤
      (3 * Real.log 4) * Real.sqrt (a : ℝ) := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  · set K := Nat.sqrt a
    have hK_le_sqrt : (K : ℝ) ≤ Real.sqrt (a : ℝ) := by
      refine Real.le_sqrt_of_sq_le ?_
      have hsq : K * K ≤ a := Nat.sqrt_le a
      have hcast : ((K * K : ℕ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast hsq
      push_cast at hcast
      nlinarith
    have hsqrt_lt_K1 : Real.sqrt (a : ℝ) < ((K + 1 : ℕ) : ℝ) := by
      rw [Real.sqrt_lt' (Nat.cast_pos.mpr (by omega))]
      have hlt : a < (K + 1) * (K + 1) := Nat.lt_succ_sqrt a
      have hcast : (a : ℝ) < (((K + 1) * (K + 1) : ℕ) : ℝ) := by exact_mod_cast hlt
      push_cast at hcast ⊢
      nlinarith
    have hsplit :
        ∑ p ∈ P, formalInversionRounding a p * Real.log (p : ℝ) =
          ∑ p ∈ P.filter (fun p => p ≤ K), formalInversionRounding a p * Real.log (p : ℝ) +
          ∑ p ∈ P.filter (fun p => ¬ p ≤ K), formalInversionRounding a p * Real.log (p : ℝ) :=
      (Finset.sum_filter_add_sum_filter_not P (fun p => p ≤ K) _).symm
    have hsmall :
        ∑ p ∈ P.filter (fun p => p ≤ K), formalInversionRounding a p * Real.log (p : ℝ) ≤
          Real.log 4 * Real.sqrt (a : ℝ) := by
      have hsub : P.filter (fun p => p ≤ K) ⊆ (Finset.Icc 0 K).filter Nat.Prime := fun p hp => by
        rw [Finset.mem_filter] at hp ⊢
        exact ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le p, hp.2⟩, hP p hp.1⟩
      have h1 :
          ∑ p ∈ P.filter (fun p => p ≤ K), formalInversionRounding a p * Real.log (p : ℝ) ≤
            ∑ p ∈ P.filter (fun p => p ≤ K), Real.log (p : ℝ) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hp' := hP p (Finset.mem_filter.mp hp).1
        have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp'.one_lt.le)
        calc
          formalInversionRounding a p * Real.log (p : ℝ)
            ≤ 1 * Real.log (p : ℝ) :=
              mul_le_mul_of_nonneg_right (formalInversionRounding_lt_one hp'.two_le).le hlog_nn
          _ = Real.log (p : ℝ) := one_mul _
      have h2 :
          ∑ p ∈ P.filter (fun p => p ≤ K), Real.log (p : ℝ) ≤ Chebyshev.theta (K : ℝ) := by
        rw [Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast]
        refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => ?_
        exact Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt.le)
      have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      calc
        ∑ p ∈ P.filter (fun p => p ≤ K), formalInversionRounding a p * Real.log (p : ℝ)
          ≤ Chebyshev.theta (K : ℝ) := h1.trans h2
        _ ≤ Real.log 4 * (K : ℝ) := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg K)
        _ ≤ Real.log 4 * Real.sqrt (a : ℝ) := mul_le_mul_of_nonneg_left hK_le_sqrt hlog4_nn
    have hlarge :
        ∑ p ∈ P.filter (fun p => ¬ p ≤ K), formalInversionRounding a p * Real.log (p : ℝ) ≤
          (2 * Real.log 4) * Real.sqrt (a : ℝ) := by
      have hfilt : P.filter (fun p => ¬ p ≤ K) = P.filter (fun p => K < p) := by
        ext p; simp only [Finset.mem_filter, not_le]
      rw [hfilt]
      have hterm :
          ∑ p ∈ P.filter (fun p => K < p), formalInversionRounding a p * Real.log (p : ℝ) ≤
            (a : ℝ) * ∑ p ∈ P.filter (fun p => K < p), Real.log (p : ℝ) / ((p : ℝ) ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun p hp => ?_
        have hp' := hP p (Finset.mem_filter.mp hp).1
        have hgt : K < p := (Finset.mem_filter.mp hp).2
        have hsq_gt : a < p ^ 2 := by
          have h1 : a < (K + 1) * (K + 1) := Nat.lt_succ_sqrt a
          have h2 : K + 1 ≤ p := by omega
          nlinarith
        rw [formalInversionRounding_eq_div_of_lt_sq hsq_gt]
        have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp'.one_lt.le)
        calc
          ((a - 1 : ℕ) : ℝ) / ((p ^ 2 - 1 : ℕ) : ℝ) * Real.log (p : ℝ)
            ≤ ((a : ℝ) / ((p : ℝ) ^ 2)) * Real.log (p : ℝ) :=
              mul_le_mul_of_nonneg_right (div_sq_sub_one_le_div_sq hp'.two_le hsq_gt.le) hlog_nn
          _ = (a : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) ^ 2)) := by ring
      have htail := sum_log_div_sq_gt_le hP K
      have ha_nn : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
      have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      have ha_div : (a : ℝ) / ((K + 1 : ℕ) : ℝ) ≤ Real.sqrt (a : ℝ) := by
        have hK1_pos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        rw [div_le_iff₀ hK1_pos]
        have hsq : Real.sqrt (a : ℝ) * Real.sqrt (a : ℝ) = (a : ℝ) := Real.mul_self_sqrt ha_nn
        nlinarith [Real.sqrt_nonneg (a : ℝ)]
      calc
        ∑ p ∈ P.filter (fun p => K < p), formalInversionRounding a p * Real.log (p : ℝ)
          ≤ (a : ℝ) * ((2 * Real.log 4) / ((K + 1 : ℕ) : ℝ)) :=
            hterm.trans (mul_le_mul_of_nonneg_left htail ha_nn)
        _ = (2 * Real.log 4) * ((a : ℝ) / ((K + 1 : ℕ) : ℝ)) := by ring
        _ ≤ (2 * Real.log 4) * Real.sqrt (a : ℝ) :=
            mul_le_mul_of_nonneg_left ha_div (by positivity)
    linarith [hsplit, hsmall, hlarge]

/-- Unweighted prime-summed Lubin--Tate formal-inversion rounding bound:
`∑ p ∈ P, formalInversionRounding a p ≤ 2 * Real.sqrt (a : ℝ)`. -/
theorem primeSummed_formalInversion_rounding_unweighted_le_sqrt (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (a : ℕ) :
    ∑ p ∈ P, formalInversionRounding a p ≤ 2 * Real.sqrt (a : ℝ) := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  · set K := Nat.sqrt a
    have hK_pos : 1 ≤ K := Nat.sqrt_pos.mpr (Nat.pos_of_ne_zero ha0)
    have hsplit :
        ∑ p ∈ P, formalInversionRounding a p =
          ∑ p ∈ P.filter (fun p => p ≤ K), formalInversionRounding a p +
          ∑ p ∈ P.filter (fun p => K < p), formalInversionRounding a p := by
      have h := (Finset.sum_filter_add_sum_filter_not P (fun p => p ≤ K)
        (formalInversionRounding a)).symm
      have hfilt : P.filter (fun p => ¬ p ≤ K) = P.filter (fun p => K < p) := by
        ext p; simp only [Finset.mem_filter, not_le]
      rwa [hfilt] at h
    have hsmall : ∑ p ∈ P.filter (fun p => p ≤ K), formalInversionRounding a p ≤ (K - 1 : ℝ) := by
      have hsub : P.filter (fun p => p ≤ K) ⊆ Finset.Icc 2 K := fun p hp => by
        rw [Finset.mem_filter] at hp
        exact Finset.mem_Icc.mpr ⟨(hP p hp.1).two_le, hp.2⟩
      have hcard : (P.filter (fun p => p ≤ K)).card ≤ K - 1 := by
        calc
          (P.filter (fun p => p ≤ K)).card ≤ (Finset.Icc 2 K).card := Finset.card_le_card hsub
          _ = K + 1 - 2 := Nat.card_Icc 2 K
          _ = K - 1 := by omega
      calc
        ∑ p ∈ P.filter (fun p => p ≤ K), formalInversionRounding a p
          ≤ ∑ _p ∈ P.filter (fun p => p ≤ K), (1 : ℝ) :=
            Finset.sum_le_sum fun p hp =>
              (formalInversionRounding_lt_one (hP p (Finset.mem_filter.mp hp).1).two_le).le
        _ = ((P.filter (fun p => p ≤ K)).card : ℝ) := by simp
        _ ≤ ((K - 1 : ℕ) : ℝ) := by exact_mod_cast hcard
        _ = (K : ℝ) - 1 := by rw [Nat.cast_sub hK_pos, Nat.cast_one]
    have hlarge :
        ∑ p ∈ P.filter (fun p => K < p), formalInversionRounding a p ≤ (a : ℝ) / (K : ℝ) := by
      set Q := P.filter (fun p => K < p)
      by_cases hQ : Q.Nonempty
      · set M := Q.max' hQ
        have hKM : K + 1 ≤ M := by
          have := (Finset.mem_filter.mp (Finset.max'_mem Q hQ)).2; omega
        have hsub : Q ⊆ Finset.Icc (K + 1) M := fun p hp =>
          Finset.mem_Icc.mpr ⟨by have := (Finset.mem_filter.mp hp).2; omega, Finset.le_max' Q p hp⟩
        have htele :
            ∑ n ∈ Finset.Icc (K + 1) M, ((1 : ℝ) / ((n - 1 : ℕ) : ℝ) - (1 : ℝ) / (n : ℝ)) =
              (1 : ℝ) / (K : ℝ) - (1 : ℝ) / (M : ℝ) := by
          have hshift :
              ∑ n ∈ Finset.Icc (K + 1) M, ((1 : ℝ) / ((n - 1 : ℕ) : ℝ) - (1 : ℝ) / (n : ℝ)) =
                ∑ m ∈ Finset.Icc K (M - 1),
                  ((1 : ℝ) / (m : ℝ) - (1 : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
            refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
            · intro n hn; rw [Finset.mem_Icc] at hn ⊢; omega
            · intro n₁ hn₁ n₂ hn₂ heq; rw [Finset.mem_Icc] at hn₁ hn₂; omega
            · intro m hm; rw [Finset.mem_Icc] at hm
              exact ⟨m + 1, Finset.mem_Icc.mpr (by omega), by omega⟩
            · intro n hn; rw [Finset.mem_Icc] at hn
              have h1 : n - 1 + 1 = n := by omega
              rw [h1]
          rw [hshift]
          have hK0 : (K - 1) + 1 = K := by omega
          have hrec := sum_inv_sub_inv_succ (K := K - 1) (M := M) (by omega)
          rwa [hK0] at hrec
        have hsum_inv :
            ∑ p ∈ Q, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ (1 : ℝ) / (K : ℝ) := by
          have hle1 :
              ∑ p ∈ Q, (1 : ℝ) / ((p : ℝ) ^ 2) ≤
                ∑ n ∈ Finset.Icc (K + 1) M,
                  ((1 : ℝ) / ((n - 1 : ℕ) : ℝ) - (1 : ℝ) / (n : ℝ)) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n hn _ => ?_) |>.trans' ?_
            · rw [Finset.mem_Icc] at hn
              have h1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
              have h2 : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
              exact sub_nonneg.mpr (one_div_le_one_div_of_le h1 h2)
            · refine Finset.sum_le_sum fun n hn => ?_
              have hgt : K < n := (Finset.mem_filter.mp hn).2
              have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
                rw [Nat.cast_sub (by omega), Nat.cast_one]
              have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
              have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
                have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
                linarith
              rw [hcast]
              field_simp
              nlinarith
          have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
          linarith [hle1, htele, show (0 : ℝ) ≤ (1 : ℝ) / (M : ℝ) by positivity]
        calc
          ∑ p ∈ Q, formalInversionRounding a p
            ≤ ∑ p ∈ Q, (a : ℝ) * ((1 : ℝ) / ((p : ℝ) ^ 2)) := by
              refine Finset.sum_le_sum fun p hp => ?_
              have hp' := hP p (Finset.mem_filter.mp hp).1
              have hgt : K < p := (Finset.mem_filter.mp hp).2
              have hsq_gt : a < p ^ 2 := by
                have h1 : a < (K + 1) * (K + 1) := Nat.lt_succ_sqrt a
                have h2 : K + 1 ≤ p := by omega
                nlinarith
              rw [formalInversionRounding_eq_div_of_lt_sq hsq_gt]
              exact (div_sq_sub_one_le_div_sq hp'.two_le hsq_gt.le).trans_eq (by ring)
          _ = (a : ℝ) * ∑ p ∈ Q, (1 : ℝ) / ((p : ℝ) ^ 2) := (Finset.mul_sum _ _ _).symm
          _ ≤ (a : ℝ) * ((1 : ℝ) / (K : ℝ)) :=
              mul_le_mul_of_nonneg_left hsum_inv (Nat.cast_nonneg a)
          _ = (a : ℝ) / (K : ℝ) := by ring
      · rw [Finset.not_nonempty_iff_eq_empty.mp hQ, Finset.sum_empty]
        positivity
    have hcomb : (K : ℝ) - 1 + (a : ℝ) / (K : ℝ) ≤ 2 * Real.sqrt (a : ℝ) := by
      have hK_posR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
      have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_pos
      have hK_le_s : (K : ℝ) ≤ Real.sqrt (a : ℝ) := by
        refine Real.le_sqrt_of_sq_le ?_
        have hsq : K * K ≤ a := Nat.sqrt_le a
        have hcast : ((K * K : ℕ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast hsq
        push_cast at hcast
        nlinarith
      have hs_lt_K1 : Real.sqrt (a : ℝ) < (K : ℝ) + 1 := by
        have hlt : a < (K + 1) * (K + 1) := Nat.lt_succ_sqrt a
        rw [Real.sqrt_lt' (by positivity)]
        have hcast : (a : ℝ) < (((K + 1) * (K + 1) : ℕ) : ℝ) := by exact_mod_cast hlt
        push_cast at hcast
        nlinarith
      have hsq_a : Real.sqrt (a : ℝ) ^ 2 = (a : ℝ) := Real.sq_sqrt (Nat.cast_nonneg a)
      have hdiff_sq : (Real.sqrt (a : ℝ) - (K : ℝ)) ^ 2 ≤ (K : ℝ) := by
        have h1 : 0 ≤ Real.sqrt (a : ℝ) - (K : ℝ) := by linarith
        have h2 : Real.sqrt (a : ℝ) - (K : ℝ) ≤ 1 := by linarith
        nlinarith
      have hmul : ((K : ℝ) - 1) * (K : ℝ) + (a : ℝ) ≤ 2 * Real.sqrt (a : ℝ) * (K : ℝ) := by
        nlinarith [hdiff_sq, hsq_a]
      rw [← div_le_iff₀ hK_posR] at hmul
      have hrew : (((K : ℝ) - 1) * (K : ℝ) + (a : ℝ)) / (K : ℝ) =
          (K : ℝ) - 1 + (a : ℝ) / (K : ℝ) := by field_simp
      linarith
    linarith [hsplit, hsmall, hlarge, hcomb]

/-- Profile-level specialization of `primeSummed_formalInversion_rounding_le_sqrt`. -/
theorem primeSummed_formalInversion_rounding_profile_le_sqrt {K E : Type*} [Field K] [Field E]
    [NumberField E] (prof : MultiPlaceJetProfile K E) (hP : ∀ p ∈ prof.pInert, p.Prime) :
    ∑ p ∈ prof.pInert, formalInversionRounding prof.a p * Real.log (p : ℝ) ≤
      (3 * Real.log 4) * Real.sqrt (prof.a : ℝ) :=
  primeSummed_formalInversion_rounding_le_sqrt prof.pInert hP prof.a

/-- Combined smooth-defect comparison: when `prof.eP p = supersingularDefectExp prof.a p`, the
smooth linear formal-inversion sum exceeds `globalFormalInversionDefectSum prof` by at most
`(3 * Real.log 4) * Real.sqrt (prof.a : ℝ)`, and `logAbsNorm (globalSerreTateIdeal prof)`
dominates `[E : ℚ]` times `globalCartierHingeSum prof` minus the smooth defect sum plus the
nonnegative rounding gain. -/
theorem logAbsNorm_globalSerreTateIdeal_ge_hinge_sub_smooth_defect {K E : Type*} [Field K]
    [Field E] [NumberField E] (prof : MultiPlaceJetProfile K E)
    (hP : ∀ p ∈ prof.pInert, p.Prime)
    (hHinge : ∀ p ∈ prof.pInert, cartierJetHinge (prof.w p) prof.a p ≤ (prof.vP p : ℝ))
    (hE : ∀ p ∈ prof.pInert, prof.eP p = supersingularDefectExp prof.a p) :
    (Module.finrank ℚ E : ℝ) *
        (globalCartierHingeSum prof -
          ∑ p ∈ prof.pInert,
            (((prof.a - 1 : ℕ) : ℝ) / ((p ^ 2 - 1 : ℕ) : ℝ)) * Real.log (p : ℝ)) ≤
      Real.log (Ideal.absNorm (globalSerreTateIdeal prof) : ℝ) ∧
    (∑ p ∈ prof.pInert,
        (((prof.a - 1 : ℕ) : ℝ) / ((p ^ 2 - 1 : ℕ) : ℝ)) * Real.log (p : ℝ)) -
      globalFormalInversionDefectSum prof ≤
      (3 * Real.log 4) * Real.sqrt (prof.a : ℝ) := by
  have hdiff :
      (∑ p ∈ prof.pInert,
          (((prof.a - 1 : ℕ) : ℝ) / ((p ^ 2 - 1 : ℕ) : ℝ)) * Real.log (p : ℝ)) -
        globalFormalInversionDefectSum prof =
      ∑ p ∈ prof.pInert, formalInversionRounding prof.a p * Real.log (p : ℝ) := by
    unfold globalFormalInversionDefectSum formalInversionRounding
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [hE p hp]
    ring
  have hround_nn : 0 ≤ ∑ p ∈ prof.pInert, formalInversionRounding prof.a p * Real.log (p : ℝ) :=
    Finset.sum_nonneg fun p hp =>
      mul_nonneg (formalInversionRounding_nonneg (hP p hp).two_le)
        (Real.log_nonneg (by exact_mod_cast (hP p hp).one_lt.le))
  refine ⟨?_, hdiff.symm ▸ primeSummed_formalInversion_rounding_profile_le_sqrt prof hP⟩
  have hbase := logAbsNorm_globalSerreTateIdeal_ge_hinge_sub_defect prof hP hHinge
  have hsub : globalCartierHingeSum prof -
      ∑ p ∈ prof.pInert, (((prof.a - 1 : ℕ) : ℝ) / ((p ^ 2 - 1 : ℕ) : ℝ)) * Real.log (p : ℝ) ≤
      globalCartierHingeSum prof - globalFormalInversionDefectSum prof := by linarith
  exact (mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg _)).trans hbase

end FormalInversionRounding

/-! ### 3. Closed `0`-Binder Ground Realizations -/

section GroundRealizations

/-- Helper: every element of `𝓞 ℚ` is a rational integer `(z : ℚ)`. -/
private lemma ringOfIntegers_rat_eq_intCast (r : 𝓞 ℚ) :
    ∃ z : ℤ, (z : ℚ) = algebraMap (𝓞 ℚ) ℚ r := by
  have hint : IsIntegral ℤ (algebraMap (𝓞 ℚ) ℚ r) := r.2
  exact IsIntegrallyClosed.isIntegral_iff.mp hint

/-- Helper: `PowerSeries.coeff 4 (G ^ k) = if k = 4 then 1 else 0` whenever `G` has `coeff 0 = 0`,
`coeff 1 = 1`, `coeff 2 = 0`, `coeff 3 = 0`, and `coeff 4 = 0`. -/
private lemma coeff_four_pow_of_low_zero {R : Type*} [CommRing R] {G : PowerSeries R}
    (h0 : PowerSeries.coeff 0 G = 0) (h1 : PowerSeries.coeff 1 G = 1)
    (h2 : PowerSeries.coeff 2 G = 0) (h3 : PowerSeries.coeff 3 G = 0)
    (h4 : PowerSeries.coeff 4 G = 0) :
    PowerSeries.coeff 4 (G ^ 4) = 1 := by
  have hsq : ∀ m ≤ 3, PowerSeries.coeff m (G ^ 2) = if m = 2 then 1 else 0 := by
    intro m hm
    rw [pow_two, PowerSeries.coeff_mul]
    interval_cases m <;>
      simp [Finset.Nat.sum_antidiagonal_succ, h0, h1, h2, h3]
  have hsq4 : PowerSeries.coeff 4 (G ^ 2) = 0 := by
    rw [pow_two, PowerSeries.coeff_mul]
    simp [Finset.Nat.sum_antidiagonal_succ, h0, h1, h2, h3, h4]
  have hpow4 : G ^ 4 = G ^ 2 * G ^ 2 := by ring
  rw [hpow4, PowerSeries.coeff_mul]
  simp [Finset.Nat.sum_antidiagonal_succ, hsq 0 (by omega), hsq 1 (by omega),
    hsq 2 (by omega), hsq 3 (by omega), hsq4]

/-- Closed `0`-binder two-prime Lubin--Tate jet profile over `ℚ` at `pInert = {2, 3}` and
derivative order `a = 4`:
- at `p = 2`, `2^2 = 4 ≤ a` incurs active Lubin--Tate formal-inversion defect `E_2 = 1`
  (`(-36) * (-1/2) = 18`, losing an exact factor of `2`);
- at `p = 3`, `3^2 = 9 > a` has zero formal-inversion defect `E_3 = 0` (`18 * 1 = 18`). -/
@[expose] def twoThreeRatProfile : MultiPlaceJetProfile ℚ ℚ where
  pInert := {2, 3}
  a := 4
  w := fun p => if p = 2 then 3 else 2
  vP := fun _ => 2
  eP := fun p => if p = 2 then 1 else 0
  ltLog := fun p => lubinTateLog ℚ p 2
  localSeries := fun p =>
    if p = 2 then PowerSeries.C (-36 : ℚ) * PowerSeries.X
    else PowerSeries.C (18 : ℚ) * PowerSeries.X ^ 4

/-- **Closed `0`-Binder Two-Prime Ground Realization**: verifies all local Lubin--Tate Cartier
jump and split-place integrality hypotheses on `twoThreeRatProfile` for `x = 18 : ℚ`, exact
vanishing ideal norm `18`, logarithmic norm `log 2 + 2 * log 3`, and the hinge-minus-defect and
rounding bounds. -/
theorem twoThreeRatProfile_vanishingIdeal :
    HasLocalLubinTateCartierJump twoThreeRatProfile (RingHom.id ℚ) (18 : ℚ) ∧
    HasSplitPlaceIntegralExpansion twoThreeRatProfile (18 : ℚ) ∧
    Ideal.absNorm (globalSerreTateIdeal twoThreeRatProfile) = 18 ∧
    Real.log (Ideal.absNorm (globalSerreTateIdeal twoThreeRatProfile) : ℝ) =
      Real.log 2 + 2 * Real.log 3 ∧
    Real.log 2 + (14 / 9 : ℝ) * Real.log 3 ≤
      Real.log (Ideal.absNorm (globalSerreTateIdeal twoThreeRatProfile) : ℝ) := by
  have hP : ∀ p ∈ twoThreeRatProfile.pInert, p.Prime := by
    intro p hp
    simp only [twoThreeRatProfile, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> decide
  have hLT : HasLocalLubinTateCartierJump twoThreeRatProfile (RingHom.id ℚ) (18 : ℚ) := by
    intro p hp
    simp only [twoThreeRatProfile, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · refine ⟨by decide, fun v _ => ?_⟩
      have hlog : (twoThreeRatProfile.ltLog 2).map (RingHom.id ℚ) = lubinTateLog ℚ 2 2 := by
        simp [twoThreeRatProfile]
      refine ⟨by rw [hlog]; exact hasLubinTateLogBound_lubinTateLog v (by decide) (by omega),
        ?_, ?_⟩
      · intro k _
        simp only [twoThreeRatProfile, ↓reduceIte, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
        split_ifs
        · have hfac : (-36 : ℚ) = (-9 : ℚ) * ((2 : ℚ) ^ 2) := by norm_num
          have h9 : v.valuation ℚ (-9 : ℚ) ≤ 1 := by
            have hcast : (-9 : ℚ) = algebraMap (𝓞 ℚ) ℚ (-9 : 𝓞 ℚ) := by
              rw [map_neg, map_ofNat]
            rw [hcast, v.valuation_of_algebraMap]
            exact v.intValuation_le_one _
          rw [mul_one, hfac, map_mul, map_pow, zpow_natCast, Nat.cast_ofNat]
          exact (mul_le_mul_left h9 _).trans_eq (one_mul _)
        · simp
      · rw [hlog]
        simp only [twoThreeRatProfile, ↓reduceIte]
        rw [formalComposeCoeff_eq, Finset.sum_eq_single 1]
        · rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
          simp only [↓reduceIte, mul_one, pow_one]
          have h4 := coeff_pow_formalInverseSeries_lubinTateLog ℚ (p := 2) (h := 2)
            (by omega) (by omega)
          norm_num at h4
          rw [h4]
          norm_num
        · intro k _ hk1
          rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X, ite_eq_right (fun h => hk1 h),
            mul_zero, zero_mul]
        · intro h1; exact absurd (Finset.mem_range.mpr (by omega)) h1
    · refine ⟨by decide, fun v _ => ?_⟩
      have hlog : (twoThreeRatProfile.ltLog 3).map (RingHom.id ℚ) = lubinTateLog ℚ 3 2 := by
        simp [twoThreeRatProfile]
      refine ⟨by rw [hlog]; exact hasLubinTateLogBound_lubinTateLog v (by decide) (by omega),
        ?_, ?_⟩
      · intro k _
        simp only [twoThreeRatProfile, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte,
          PowerSeries.coeff_C_mul, PowerSeries.X_pow_eq, PowerSeries.coeff_monomial]
        split_ifs
        · have hfac : (18 : ℚ) = (2 : ℚ) * ((3 : ℚ) ^ 2) := by norm_num
          have h2 : v.valuation ℚ (2 : ℚ) ≤ 1 := by
            have hcast : (2 : ℚ) = algebraMap (𝓞 ℚ) ℚ (2 : 𝓞 ℚ) := (map_ofNat _ 2).symm
            rw [hcast, v.valuation_of_algebraMap]
            exact v.intValuation_le_one _
          rw [mul_one, hfac, map_mul, map_pow, zpow_natCast, Nat.cast_ofNat]
          exact (mul_le_mul_left h2 _).trans_eq (one_mul _)
        · simp
      · rw [hlog]
        simp only [twoThreeRatProfile, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]
        rw [formalComposeCoeff_eq, Finset.sum_eq_single 4]
        · rw [PowerSeries.coeff_C_mul, PowerSeries.X_pow_eq, PowerSeries.coeff_monomial]
          simp only [↓reduceIte, mul_one]
          have hG4 : PowerSeries.coeff 4
              ((formalInverseSeries (lubinTateLog ℚ 3 2)) ^ 4) = 1 :=
            coeff_four_pow_of_low_zero
              (coeff_zero_formalInverseSeries _)
              (coeff_one_formalInverseSeries _)
              (coeff_formalInverseSeries_lubinTateLog_eq_zero_of_lt ℚ (by omega) (by omega)
                (by omega) (by norm_num))
              (coeff_formalInverseSeries_lubinTateLog_eq_zero_of_lt ℚ (by omega) (by omega)
                (by omega) (by norm_num))
              (coeff_formalInverseSeries_lubinTateLog_eq_zero_of_lt ℚ (by omega) (by omega)
                (by omega) (by norm_num))
          rw [hG4, mul_one]
        · intro k _ hk4
          rw [PowerSeries.coeff_C_mul, PowerSeries.X_pow_eq, PowerSeries.coeff_monomial,
            ite_eq_right (fun h => hk4 h), mul_zero, zero_mul]
        · intro h4; exact absurd (Finset.mem_range.mpr (by omega)) h4
  have hSplit : HasSplitPlaceIntegralExpansion twoThreeRatProfile (18 : ℚ) := by
    have h18 : (18 : ℚ) = algebraMap (𝓞 ℚ) ℚ (18 : 𝓞 ℚ) := (map_ofNat _ 18).symm
    rw [h18]
    exact hasSplitPlaceIntegralExpansion_of_mem_ringOfIntegers twoThreeRatProfile (18 : 𝓞 ℚ)
  have hnorm : Ideal.absNorm (globalSerreTateIdeal twoThreeRatProfile) = 18 := by
    rw [absNorm_globalSerreTateIdeal, Module.finrank_self]
    simp [twoThreeRatProfile, netCartierExp_eq]
  have hlog_eq : Real.log (Ideal.absNorm (globalSerreTateIdeal twoThreeRatProfile) : ℝ) =
      Real.log 2 + 2 * Real.log 3 := by
    rw [logAbsNorm_globalSerreTateIdeal_eq twoThreeRatProfile hP, Module.finrank_self]
    simp [twoThreeRatProfile, netCartierExp_eq]
  have hhinge_le : Real.log 2 + (14 / 9 : ℝ) * Real.log 3 ≤
      Real.log (Ideal.absNorm (globalSerreTateIdeal twoThreeRatProfile) : ℝ) := by
    have hlow := logAbsNorm_globalSerreTateIdeal_ge_hinge_sub_defect_of_cartierJumpLower
      twoThreeRatProfile hP (by
        intro p hp
        simp only [twoThreeRatProfile, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl <;> decide)
    rw [Module.finrank_self, Nat.cast_one, one_mul] at hlow
    have heval : globalCartierHingeSum twoThreeRatProfile -
        globalFormalInversionDefectSum twoThreeRatProfile =
        Real.log 2 + (14 / 9 : ℝ) * Real.log 3 := by
      unfold globalCartierHingeSum globalFormalInversionDefectSum cartierJetHinge
      simp only [twoThreeRatProfile, Finset.sum_insert (show (2 : ℕ) ∉ ({3} : Finset ℕ) by decide),
        Finset.sum_singleton, ↓reduceIte, show (3 : ℕ) ≠ 2 by decide]
      norm_num
      ring
    linarith
  exact ⟨hLT, hSplit, hnorm, hlog_eq, hhinge_le⟩

/-- **Closed `0`-Binder Non-Constant `2 × 2` Matrix Realization**: verifies that
`multiPlace_inertPrime_matrix_vanishingIdeal_exists` applies to the genuinely non-constant
diagonal matrix `A = diag(18, 18) : Matrix (Fin 2) (Fin 2) ℚ` (`A 0 0 ≠ A 0 1`) via per-entry
local expansions over `twoThreeRatProfile`, lifting `A` into `globalSerreTateIdeal` of norm `18`. -/
theorem twoThreeRatProfile_nonConstantMatrix_vanishingIdeal :
    let A : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j => if i = j then (18 : ℚ) else 0
    A 0 0 ≠ A 0 1 ∧
    ∃ (J : Ideal (𝓞 ℚ)) (A_int : Matrix (Fin 2) (Fin 2) (𝓞 ℚ)),
      J = globalSerreTateIdeal twoThreeRatProfile ∧
      J ≠ ⊥ ∧
      (∀ i₂ i₁, algebraMap (𝓞 ℚ) ℚ (A_int i₂ i₁) = A i₂ i₁) ∧
      (∀ i₂ i₁, A_int i₂ i₁ ∈ J) ∧
      Ideal.absNorm J = 18 := by
  intro A
  refine ⟨by simp [A], ?_⟩
  let entrySeries : Fin 2 → Fin 2 → ℕ → PowerSeries ℚ :=
    fun i j => if i = j then twoThreeRatProfile.localSeries else fun _ => 0
  have hP : ∀ p ∈ twoThreeRatProfile.pInert, p.Prime := by
    intro p hp
    simp only [twoThreeRatProfile, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> decide
  have hDom : ∀ p ∈ twoThreeRatProfile.pInert,
      twoThreeRatProfile.eP p ≤ twoThreeRatProfile.vP p := by
    intro p hp
    simp only [twoThreeRatProfile, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> decide
  have hLT : ∀ i₂ i₁ : Fin 2,
      HasLocalLubinTateCartierJump
        { twoThreeRatProfile with localSeries := entrySeries i₂ i₁ }
        (RingHom.id ℚ) (A i₂ i₁) := by
    intro i₂ i₁
    by_cases hij : i₂ = i₁
    · simpa [A, entrySeries, hij] using twoThreeRatProfile_vanishingIdeal.1
    · intro p hp
      have hp' := hP p hp
      simp only [twoThreeRatProfile, Finset.mem_insert, Finset.mem_singleton] at hp
      refine ⟨by dsimp only; rcases hp with rfl | rfl <;> decide, fun v _ => ?_⟩
      have hlog : (twoThreeRatProfile.ltLog p).map (RingHom.id ℚ) = lubinTateLog ℚ p 2 := by
        simp [twoThreeRatProfile]
      refine ⟨by rw [hlog]; exact hasLubinTateLogBound_lubinTateLog v hp' (by omega),
        fun k _ => by dsimp only; simp [entrySeries, hij], ?_⟩
      dsimp only
      simp only [A, entrySeries, hij, ↓reduceIte, Matrix.of_apply]
      rw [formalComposeCoeff_eq]
      simp
  have hSplit : ∀ i₂ i₁ : Fin 2, HasSplitPlaceIntegralExpansion twoThreeRatProfile (A i₂ i₁) := by
    intro i₂ i₁
    by_cases hij : i₂ = i₁
    · simpa [A, hij] using twoThreeRatProfile_vanishingIdeal.2.1
    · have h0 : A i₂ i₁ = algebraMap (𝓞 ℚ) ℚ (0 : 𝓞 ℚ) := by simp [A, hij]
      rw [h0]
      exact hasSplitPlaceIntegralExpansion_of_mem_ringOfIntegers twoThreeRatProfile 0
  obtain ⟨J, A_int, hJ, hne, hmap, hmem⟩ :=
    multiPlace_inertPrime_matrix_vanishingIdeal_exists twoThreeRatProfile (RingHom.id ℚ) A
      entrySeries hP hDom hLT hSplit
  exact ⟨J, A_int, hJ, hne, hmap, hmem, hJ ▸ twoThreeRatProfile_vanishingIdeal.2.2.1⟩

/-- **Closed `0`-Binder Three-Prime Rounding Realization (`P = {2, 3, 5}`, `a = 10`)**:
evaluates the prime-summed Lubin--Tate formal-inversion rounding exactly to
`(1 / 8) * log 3 + (3 / 8) * log 5`, strictly positive and bounded by `(3 * log 4) * √10`. -/
theorem twoThreeFiveRounding_at_ten :
    (∑ p ∈ ({2, 3, 5} : Finset ℕ), formalInversionRounding 10 p * Real.log (p : ℝ)) =
      (1 / 8 : ℝ) * Real.log 3 + (3 / 8 : ℝ) * Real.log 5 ∧
    0 < ∑ p ∈ ({2, 3, 5} : Finset ℕ), formalInversionRounding 10 p * Real.log (p : ℝ) ∧
    (∑ p ∈ ({2, 3, 5} : Finset ℕ), formalInversionRounding 10 p * Real.log (p : ℝ)) ≤
      (3 * Real.log 4) * Real.sqrt (10 : ℝ) := by
  have heq :
      (∑ p ∈ ({2, 3, 5} : Finset ℕ), formalInversionRounding 10 p * Real.log (p : ℝ)) =
        (1 / 8 : ℝ) * Real.log 3 + (3 / 8 : ℝ) * Real.log 5 := by
    simp only [Finset.sum_insert (show (2 : ℕ) ∉ ({3, 5} : Finset ℕ) by decide),
      Finset.sum_insert (show (3 : ℕ) ∉ ({5} : Finset ℕ) by decide), Finset.sum_singleton]
    have h2 : formalInversionRounding 10 2 = 0 := by
      unfold formalInversionRounding; rw [supersingularDefectExp_eq]; norm_num
    have h3 : formalInversionRounding 10 3 = 1 / 8 := by
      unfold formalInversionRounding; rw [supersingularDefectExp_eq]; norm_num
    have h5 : formalInversionRounding 10 5 = 3 / 8 := by
      unfold formalInversionRounding; rw [supersingularDefectExp_eq]; norm_num
    rw [h2, h3, h5]
    norm_num
  have hpos : 0 < (1 / 8 : ℝ) * Real.log 3 + (3 / 8 : ℝ) * Real.log 5 := by
    have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have h5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
    linarith
  have hle := primeSummed_formalInversion_rounding_le_sqrt {2, 3, 5} (by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> decide) 10
  exact ⟨heq, heq.symm ▸ hpos, hle⟩

end GroundRealizations

/-! ### 4. Drop-One Sharpness Counterexamples -/

section SharpnessCounterexamples

/-- **Drop-One Sharpness 1 (Split-Place Integrality Required)**: dropping
`HasSplitPlaceIntegralExpansion` at `pInert = {3}`, `a = 1`, `x = 3 / 5 : ℚ` allows
`HasLocalLubinTateCartierJump` to hold while `3 / 5` has no lift to `𝓞 ℚ` (and therefore cannot
lie in any integral vanishing ideal). -/
theorem dropSplitExpansion_threeFifths_no_integralLift :
    let prof : MultiPlaceJetProfile ℚ ℚ :=
      { pInert := {3}
        a := 1
        w := fun _ => 1
        vP := fun _ => 1
        eP := fun _ => 0
        ltLog := fun p => lubinTateLog ℚ p 2
        localSeries := fun _ => PowerSeries.C (3 / 5 : ℚ) * PowerSeries.X }
    HasLocalLubinTateCartierJump prof (RingHom.id ℚ) (3 / 5 : ℚ) ∧
    ¬ ∃ r : 𝓞 ℚ, algebraMap (𝓞 ℚ) ℚ r = (3 / 5 : ℚ) := by
  intro prof
  refine ⟨?_, ?_⟩
  · intro p hp
    obtain rfl : p = 3 := Finset.mem_singleton.mp hp
    refine ⟨by decide, fun v hv => ?_⟩
    have hlog : (prof.ltLog 3).map (RingHom.id ℚ) = lubinTateLog ℚ 3 2 := by simp [prof]
    refine ⟨by rw [hlog]; exact hasLubinTateLogBound_lubinTateLog v (by decide) (by omega),
      ?_, ?_⟩
    · intro k _
      simp only [prof, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
      split_ifs
      · have h5not : (5 : 𝓞 ℚ) ∉ v.asIdeal := by
          intro h5
          have h1 : (1 : 𝓞 ℚ) ∈ v.asIdeal := by
            have hbez : (2 : 𝓞 ℚ) * (3 : 𝓞 ℚ) - (5 : 𝓞 ℚ) = 1 := by norm_num
            rw [← hbez]
            exact v.asIdeal.sub_mem (v.asIdeal.mul_mem_left 2 hv) h5
          exact v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
        have hv5 : v.valuation ℚ (5 : ℚ) = 1 := by
          have hcast : (5 : ℚ) = algebraMap (𝓞 ℚ) ℚ (5 : 𝓞 ℚ) := (map_ofNat _ 5).symm
          rw [hcast, v.valuation_of_algebraMap]
          exact v.intValuation_eq_one_iff.mpr h5not
        rw [mul_one, map_div₀, hv5, div_one, Nat.cast_one, zpow_one, Nat.cast_ofNat]
      · simp
    · rw [hlog]
      simp only [prof]
      rw [formalComposeCoeff_eq]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_X, pow_zero, pow_one,
        coeff_one_formalInverseSeries]
      norm_num
  · rintro ⟨r, hr⟩
    obtain ⟨z, hz⟩ := ringOfIntegers_rat_eq_intCast r
    have hq : (z : ℚ) = 3 / 5 := hz.trans hr
    have hmul : (5 : ℤ) * z = 3 := by
      have : ((5 * z : ℤ) : ℚ) = (3 : ℚ) := by push_cast; linarith
      exact_mod_cast this
    omega

/-- **Drop-One Sharpness 2 (Dominance `eP ≤ vP` Required; Exact Lubin--Tate Pole `-1 / 2`)**:
at `pInert = {2}`, `a = 4`, `vP 2 = 0`, `eP 2 = 1`, `localSeries 2 = X`, the formal inverse of
`lubinTateLog ℚ 2 2` produces the genuine non-integral pole `x = -1 / 2`: both
`HasLocalLubinTateCartierJump` and `HasSplitPlaceIntegralExpansion` hold, yet `-1 / 2` admits no
integral lift in `𝓞 ℚ`. -/
theorem dropDominance_lubinTatePole_at_four :
    let prof : MultiPlaceJetProfile ℚ ℚ :=
      { pInert := {2}
        a := 4
        w := fun _ => 0
        vP := fun _ => 0
        eP := fun _ => 1
        ltLog := fun p => lubinTateLog ℚ p 2
        localSeries := fun _ => PowerSeries.X }
    HasLocalLubinTateCartierJump prof (RingHom.id ℚ) (-(1 / 2 : ℚ)) ∧
    HasSplitPlaceIntegralExpansion prof (-(1 / 2 : ℚ)) ∧
    ¬ ∃ r : 𝓞 ℚ, algebraMap (𝓞 ℚ) ℚ r = -(1 / 2 : ℚ) := by
  intro prof
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    obtain rfl : p = 2 := Finset.mem_singleton.mp hp
    refine ⟨by decide, fun v _ => ?_⟩
    have hlog : (prof.ltLog 2).map (RingHom.id ℚ) = lubinTateLog ℚ 2 2 := by simp [prof]
    refine ⟨by rw [hlog]; exact hasLubinTateLogBound_lubinTateLog v (by decide) (by omega),
      ?_, ?_⟩
    · intro k _
      simp only [prof, PowerSeries.coeff_X, Nat.cast_zero, zpow_zero]
      split_ifs <;> simp
    · rw [hlog]
      simp only [prof]
      rw [formalComposeCoeff_eq, Finset.sum_eq_single 1]
      · rw [PowerSeries.coeff_X]
        simp only [↓reduceIte, one_mul, pow_one]
        have h4 := coeff_pow_formalInverseSeries_lubinTateLog ℚ (p := 2) (h := 2)
          (by omega) (by omega)
        norm_num at h4
        rw [h4]
      · intro k _ hk1
        rw [PowerSeries.coeff_X, ite_eq_right (fun h => hk1 h), zero_mul]
      · intro h1; exact absurd (Finset.mem_range.mpr (by omega)) h1
  · intro v hv
    have h2not : (2 : 𝓞 ℚ) ∉ v.asIdeal := hv 2 (Finset.mem_singleton_self 2)
    have hv2 : v.valuation ℚ (2 : ℚ) = 1 := by
      have hcast : (2 : ℚ) = algebraMap (𝓞 ℚ) ℚ (2 : 𝓞 ℚ) := (map_ofNat _ 2).symm
      rw [hcast, v.valuation_of_algebraMap]
      exact v.intValuation_eq_one_iff.mpr h2not
    rw [Valuation.map_neg, map_div₀, map_one, hv2, div_one]
  · rintro ⟨r, hr⟩
    obtain ⟨z, hz⟩ := ringOfIntegers_rat_eq_intCast r
    have hq : (z : ℚ) = -(1 / 2 : ℚ) := hz.trans hr
    have hmul : (2 : ℤ) * z = -1 := by
      have : ((2 * z : ℤ) : ℚ) = (-1 : ℚ) := by push_cast; linarith
      exact_mod_cast this
    omega

/-- **Drop-One Sharpness 3 (Primality / Pairwise Coprimality Required)**: on `P = {2, 4}` (not
all prime), `4 : 𝓞 ℚ` lies in both `(Ideal.span {2}) ^ 1` and `(Ideal.span {4}) ^ 1`, yet fails
to lie in their product `(Ideal.span {2}) ^ 1 * (Ideal.span {4}) ^ 1`. -/
theorem dropPrimality_nonCoprime_twoFour_not_mem_prod :
    (4 : 𝓞 ℚ) ∈ (Ideal.span {(2 : 𝓞 ℚ)}) ^ 1 ∧
    (4 : 𝓞 ℚ) ∈ (Ideal.span {(4 : 𝓞 ℚ)}) ^ 1 ∧
    (4 : 𝓞 ℚ) ∉ (Ideal.span {(2 : 𝓞 ℚ)}) ^ 1 * (Ideal.span {(4 : 𝓞 ℚ)}) ^ 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [pow_one, Ideal.mem_span_singleton]
    exact ⟨2, by norm_num⟩
  · rw [pow_one]
    exact Ideal.subset_span rfl
  · intro hmem
    rw [pow_one, pow_one, Ideal.span_singleton_mul_span_singleton, Ideal.mem_span_singleton] at hmem
    obtain ⟨q, hq⟩ := hmem
    obtain ⟨z, hz⟩ := ringOfIntegers_rat_eq_intCast q
    have hqQ : (4 : ℚ) = 8 * (z : ℚ) := by
      have hmap := congrArg (algebraMap (𝓞 ℚ) ℚ) hq
      simp only [map_mul, map_ofNat] at hmap
      rw [← hz] at hmap
      linarith
    have hmul : (8 : ℤ) * z = 4 := by
      have : ((8 * z : ℤ) : ℚ) = (4 : ℚ) := by push_cast; linarith
      exact_mod_cast this
    omega

/-- **Drop-One Sharpness 4 (Defect Subtraction Required in Hinge Bound)**: at `pInert = {2}`,
`a = 5`, `w 2 = 3`, `vP 2 = 2`, `eP 2 = 1`, the Cartier jump bound
`cartierJumpLower 3 5 2 = 2 ≤ vP 2` holds, yet the raw hinge `(7 / 4) * log 2` strictly exceeds
`logAbsNorm (globalSerreTateIdeal prof) = log 2`. -/
theorem dropDefectSub_logAbsNorm_lt_hinge :
    let prof : MultiPlaceJetProfile ℚ ℚ :=
      { pInert := {2}
        a := 5
        w := fun _ => 3
        vP := fun _ => 2
        eP := fun _ => 1
        ltLog := fun p => lubinTateLog ℚ p 2
        localSeries := fun _ => 0 }
    cartierJumpLower (prof.w 2) prof.a 2 ≤ prof.vP 2 ∧
    Real.log (Ideal.absNorm (globalSerreTateIdeal prof) : ℝ) <
      (Module.finrank ℚ ℚ : ℝ) * globalCartierHingeSum prof := by
  intro prof
  refine ⟨by decide, ?_⟩
  have hP : ∀ p ∈ prof.pInert, p.Prime := fun p hp => by
    obtain rfl : p = 2 := Finset.mem_singleton.mp hp
    decide
  rw [logAbsNorm_globalSerreTateIdeal_eq prof hP, Module.finrank_self, Nat.cast_one, one_mul,
    one_mul]
  unfold globalCartierHingeSum cartierJetHinge
  simp only [prof, netCartierExp_eq, Finset.sum_singleton]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  norm_num
  linarith

/-- **Drop-One Sharpness 5 (Fractional Rounding Required for `O(√a)` Bound)**: without subtracting
the integer floor `supersingularDefectExp`, the raw formal-inversion sum at `P = {2}`, `a = 1000`
equals `333 * log 2`, which strictly exceeds `(3 * log 4) * √1000`. -/
theorem dropRounding_unroundedDefect_gt_sqrt :
    (3 * Real.log 4) * Real.sqrt (1000 : ℝ) <
      ∑ p ∈ ({2} : Finset ℕ),
        (((1000 - 1 : ℕ) : ℝ) / ((p ^ 2 - 1 : ℕ) : ℝ)) * Real.log (p : ℝ) := by
  simp only [Finset.sum_singleton]
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    rw [h4, Real.log_pow]
    norm_num
  have hsqrt : Real.sqrt (1000 : ℝ) < 32 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [hlog4]
  norm_num
  nlinarith

/-- **Drop-One Sharpness 6 (Primality Required in Chebyshev Upper Bound)**: allowing composite
integers `n ∈ {2, ..., 10}` causes `∑ n ∈ Icc 2 10, log n = log(10!)` to strictly exceed
`log 4 * 10 = log(4^10)`. -/
theorem dropPrimality_compositeLogSum_gt_chebyshev :
    Real.log 4 * (10 : ℝ) < ∑ n ∈ Finset.Icc (2 : ℕ) 10, Real.log (n : ℝ) := by
  have hprod :
      ∑ n ∈ Finset.Icc (2 : ℕ) 10, Real.log (n : ℝ) =
        Real.log (∏ n ∈ Finset.Icc (2 : ℕ) 10, (n : ℝ)) :=
    (Real.log_prod fun n hn => by
      rw [Finset.mem_Icc] at hn
      exact Nat.cast_ne_zero.mpr (by omega)).symm
  have hval : (∏ n ∈ Finset.Icc (2 : ℕ) 10, (n : ℝ)) = 3628800 := by
    norm_num [Finset.prod_Icc_succ_top]
  have h4pow : Real.log 4 * (10 : ℝ) = Real.log ((4 : ℝ) ^ 10) := by
    rw [Real.log_pow]
    ring
  rw [hprod, hval, h4pow]
  exact Real.log_lt_log (by positivity) (by norm_num)

end SharpnessCounterexamples

end PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.SerreTateCompletion

end
end
