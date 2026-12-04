/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.BhkryGreenHeight.ArchimedeanGreenDecay
public import PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.SpecialDivisorGreen
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Archimedean Green-Current Pairings on CM Zero-Cycles and Incomplete Gamma Singularity Subtraction

Develops the archimedean height pairing theory for Kudla and Bruinier automorphic Green functions
evaluated at CM zero-cycles on signature `(d, 1)` unitary Shimura varieties via upper incomplete
Gamma expansions and exact logarithmic singularity subtraction, following Stephen S. Kudla
(*Central derivatives of Eisenstein series and height pairings*, *Ann. of Math.* **146**, 1997,
545–646), Jan Hendrik Bruinier (*Borcherds Products on `O(2, l)` and Chern Classes of Heegner
Divisors*, LNM **1780**, Springer, 2002), Jan Hendrik Bruinier and Tonghai Yang (*Faltings heights
of CM cycles and derivatives of L-functions*, *Invent. Math.* **177**, 2009, 631–681), and Jan
Hendrik Bruinier, Benjamin Howard, Stephen S. Kudla, Michael Rapoport, and Tonghai Yang
(*Astérisque* **421**, 2020), proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Upper Incomplete Gamma Expansions & Logarithmic Singularity Subtraction of `E₁(t)`**:
   Defines the upper incomplete Gamma function `upperIncompleteGamma s t = ∫_t^∞ u^(s - 1) e^{-u}`,
   proving `upperIncompleteGamma 0 t = expIntegralOne t`, `upperIncompleteGamma 1 t = exp (-t)`,
   the exact integer integration-by-parts recurrence
   `Γ(n + 1, t) = n · Γ(n, t) + t^n e^{-t}`, and the closed finite-sum expansion
   `Γ(n + 1, t) = n! · e^{-t} · ∑_{k=0}^n t^k / k!`. Defines the logarithmically regularized
   exponential integral `regExpIntegral t = E₁(t) + log t` and the Kudla–Euler constant
   `kudlaEulerConst = E₁(1) - ∫_0^1 (1 - e^{-u}) / u du` (equal to `-γ`), proving the exact
   interval-integral difference formula, strict monotonicity, linear remainder bound
   `0 ≤ (E₁(t) + log t) - kudlaEulerConst ≤ t` (`0 < t ≤ 1`), exact `t → 0⁺` singularity limit,
   and sharp rational bracket `-41 / 50 < kudlaEulerConst < -19 / 50`.
2. **Kudla–Bruinier Smooth Green Difference & Pole Cancellation**:
   Defines the radial Kudla–Bruinier difference `kudlaBruinierDiff d c u = E₁(c u) - G_d(u)`,
   proves exact quantitative cancellation of the `-log u` singularity
   `|kudlaBruinierDiff d c u - (kudlaEulerConst - log c + H_{d - 1})| ≤ (c + d) · u` for
   `0 < u ≤ 1 / c` and exact limit as `u → 0⁺`, and constructs the `U(d, 1)`-invariant
   singularity-subtracted single-vector Kudla Green function `regSpecialKudlaGreen`.
3. **Archimedean Height Pairings on CM Zero-Cycles & `y`-Scaling Heat Equations**:
   Defines the Arakelov-normalized archimedean height pairing
   `archGreenPairing C degWt pts Φ = (1 / 2) ∑_{x ∈ C} w_x Φ(pts x)`, its CM-average
   normalization `archGreenAvgPairing`, the Kudla (`kudlaArchPairing`), Bruinier harmonic
   (`bruinierArchPairing`), `y`-scaled Kudla (`kudlaArchPairingY`), and singularity-subtracted
   (`regKudlaArchPairing`) CM pairings. Proves linearity, disjoint-cycle additivity,
   `U(d, 1)`-invariance, positivity away from `Z(S)`, the Kudla–Bruinier pairing comparison
   identity, exact `y`-differentiability of `kudlaArchPairingY` yielding the negative Gaussian
   theta kernel `-(1 / (2 y)) ∑ w_x wt_i exp(-2π y q(v_i) R(v_i, x))`, strict antitonicity in
   `y > 0`, explicit exponential decay bounds, and `y → ∞` vanishing.

## Main definitions

* `upperIncompleteGamma`, `regExpIntegral`, `kudlaEulerConst`: upper incomplete Gamma function,
  logarithmically regularized exponential integral, and Kudla–Euler constant `-γ`.
* `kudlaBruinierDiff`, `divisorKudlaBruinierDiff`, `regSpecialKudlaGreen`: Kudla–Bruinier
  smooth Green difference and singularity-subtracted special-divisor Green function.
* `archGreenPairing`, `archGreenAvgPairing`, `kudlaArchPairing`, `bruinierArchPairing`,
  `kudlaArchPairingY`, `regKudlaArchPairing`: archimedean Green-current height pairings on CM
  zero-cycles.

## Main results

* `upperIncompleteGamma_zero_eq_expIntegralOne`, `upperIncompleteGamma_one`,
  `upperIncompleteGamma_nat_succ`, `upperIncompleteGamma_nat_succ_eq_sum`.
* `regExpIntegral_sub_eq_integral`, `regExpIntegral_strictMonoOn`, `hasDerivAt_regExpIntegral`,
  `regExpIntegral_eq_const_add_integral`, `regExpIntegral_sub_const_bounds`,
  `tendsto_regExpIntegral_zero`, `kudlaEulerConst_rat_bounds`.
* `abs_kudlaBruinierDiff_sub_limit_le`, `tendsto_kudlaBruinierDiff_zero`,
  `regSpecialKudlaGreen_mulVec_unitary`.
* `archGreenPairing_eq_deg_mul_avg`, `kudlaArchPairing_unitary`, `bruinierArchPairing_unitary`,
  `kudlaArchPairing_sub_bruinierArchPairing`, `hasDerivAt_kudlaArchPairingY`,
  `kudlaArchPairingY_strictAntiOn`, `kudlaArchPairingY_le_exp`,
  `tendsto_kudlaArchPairingY_zero`.

## References

* S. S. Kudla, *Central derivatives of Eisenstein series and height pairings*, Ann. of Math. (2)
  **146** (1997), no. 3, 545–646, doi:10.2307/2952456.
* J. H. Bruinier, *Borcherds Products on `O(2, l)` and Chern Classes of Heegner Divisors*,
  Lecture Notes in Mathematics **1780**, Springer, Berlin (2002), doi:10.1007/b83278.
* J. H. Bruinier and T. Yang, *Faltings heights of CM cycles and derivatives of L-functions*,
  Invent. Math. **177** (2009), no. 3, 631–681, doi:10.1007/s00222-009-0192-8.
* J. H. Bruinier, B. Howard, S. S. Kudla, M. Rapoport, and T. Yang, *Modularity of generating
  series of divisors on unitary Shimura varieties*, Astérisque **421** (2020), 7–125,
  doi:10.24033/ast.1126.
-/

public noncomputable section

open Complex Filter Finset Matrix MeasureTheory Set Topology
open PaperLib.NumberTheory.ShimuraVariety.BhkryGreenHeight
open PaperLib.SpecialDivisorGreen
open scoped BigOperators Matrix Real

namespace PaperLib.ArchimedeanGreenPairing

/-! ### Section 1: Upper Incomplete Gamma Expansions & Logarithmic Singularity Subtraction -/

section IncompleteGammaAndLogSub

/-- Upper incomplete Gamma function `Γ(s, t) = ∫_t^∞ u^(s - 1) exp(-u) du` for `t > 0`. -/
@[expose]
def upperIncompleteGamma (s t : ℝ) : ℝ :=
  ∫ u in Set.Ioi t, u ^ (s - 1) * Real.exp (-u)

theorem upperIncompleteGamma_eq_integral (s t : ℝ) :
    upperIncompleteGamma s t = ∫ u in Set.Ioi t, u ^ (s - 1) * Real.exp (-u) :=
  rfl

/-- At `s = 0`, `upperIncompleteGamma 0 t` coincides identically with `expIntegralOne t`
for every `t > 0`. -/
theorem upperIncompleteGamma_zero_eq_expIntegralOne {t : ℝ} (ht : 0 < t) :
    upperIncompleteGamma 0 t = expIntegralOne t := by
  rw [upperIncompleteGamma, expIntegralOne_eq_integral_Ioi ht]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  rw [zero_sub, Real.rpow_neg_one, inv_mul_eq_div]

/-- Exact evaluation `Γ(1, t) = exp (-t)` for every real `t`. -/
theorem upperIncompleteGamma_one (t : ℝ) :
    upperIncompleteGamma 1 t = Real.exp (-t) := by
  rw [upperIncompleteGamma]
  have heq :
      ∫ u in Set.Ioi t, u ^ ((1 : ℝ) - 1) * Real.exp (-u) =
        ∫ u in Set.Ioi t, Real.exp ((-1 : ℝ) * u) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    simp
  rw [heq, integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) t]
  ring_nf

private theorem integrableOn_pow_mul_exp_neg_Ioi (n : ℕ) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun u : ℝ ↦ u ^ n * Real.exp (-u)) (Set.Ioi t) := by
  have hdom : IntegrableOn (fun u : ℝ ↦ ((n.factorial : ℝ) * 2 ^ n) * Real.exp ((-1 / 2 : ℝ) * u))
      (Set.Ioi t) :=
    (integrableOn_exp_mul_Ioi (by norm_num : (-1 / 2 : ℝ) < 0) t).const_mul _
  have hcont : ContinuousOn (fun u : ℝ ↦ u ^ n * Real.exp (-u)) (Set.Ioi t) := by
    fun_prop
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu_pos : 0 < u := lt_trans ht hu
  have hsum : (u / 2) ^ n / (n.factorial : ℝ) ≤ Real.exp (u / 2) :=
    Real.pow_div_factorial_le_exp (u / 2) (by positivity) n
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  have hpow_le : u ^ n ≤ ((n.factorial : ℝ) * 2 ^ n) * Real.exp (u / 2) := by
    have h1 : (u / 2) ^ n ≤ Real.exp (u / 2) * (n.factorial : ℝ) :=
      (div_le_iff₀ hfac_pos).mp hsum
    rw [div_pow] at h1
    have h2 : u ^ n ≤ (Real.exp (u / 2) * (n.factorial : ℝ)) * (2 : ℝ) ^ n :=
      (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ n)).mp h1
    linarith
  rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
  calc
    u ^ n * Real.exp (-u)
        ≤ (((n.factorial : ℝ) * 2 ^ n) * Real.exp (u / 2)) * Real.exp (-u) :=
          mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le
    _ = ((n.factorial : ℝ) * 2 ^ n) * (Real.exp (u / 2) * Real.exp (-u)) := by ring
    _ = ((n.factorial : ℝ) * 2 ^ n) * Real.exp ((-1 / 2 : ℝ) * u) := by
          rw [← Real.exp_add]
          congr 2
          ring

/-- **Integer Integration-by-Parts Recurrence for `Γ(n + 1, t)`**: for every `n : ℕ` and `t > 0`,
`Γ(n + 2, t) = (n + 1) * Γ(n + 1, t) + t^(n + 1) * exp(-t)`. -/
theorem upperIncompleteGamma_nat_succ (n : ℕ) {t : ℝ} (ht : 0 < t) :
    upperIncompleteGamma ((n + 2 : ℕ) : ℝ) t =
      ((n + 1 : ℕ) : ℝ) * upperIncompleteGamma ((n + 1 : ℕ) : ℝ) t +
        t ^ (n + 1) * Real.exp (-t) := by
  have hint_n1 : IntegrableOn (fun u : ℝ ↦ u ^ (n + 1) * Real.exp (-u)) (Set.Ioi t) :=
    integrableOn_pow_mul_exp_neg_Ioi (n + 1) ht
  have hint_n : IntegrableOn (fun u : ℝ ↦ u ^ n * Real.exp (-u)) (Set.Ioi t) :=
    integrableOn_pow_mul_exp_neg_Ioi n ht
  have hderiv : ∀ u ∈ Set.Ici t,
      HasDerivAt (fun x : ℝ ↦ -(x ^ (n + 1) * Real.exp (-x)))
        (u ^ (n + 1) * Real.exp (-u) - ((n + 1 : ℕ) : ℝ) * (u ^ n * Real.exp (-u))) u := by
    intro u _
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ (n + 1)) (((n + 1 : ℕ) : ℝ) * u ^ n) u := by
      simpa using hasDerivAt_pow (n + 1) u
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-u)) u := by
      simpa using (hasDerivAt_id u).neg.exp
    convert (h1.mul h2).neg using 1
    ring
  have hlim : Tendsto (fun x : ℝ ↦ -(x ^ (n + 1) * Real.exp (-x))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ ↦ x ^ (n + 1) * Real.exp (-x)) atTop (𝓝 0) := by
      have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (n + 1)
      simpa using h1
    simpa using h0.neg
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (hint_n1.sub (hint_n.const_mul ((n + 1 : ℕ) : ℝ))) hlim
  rw [integral_sub hint_n1 (hint_n.const_mul ((n + 1 : ℕ) : ℝ)), integral_const_mul] at hftc
  have hgam2 : upperIncompleteGamma ((n + 2 : ℕ) : ℝ) t =
      ∫ u in Set.Ioi t, u ^ (n + 1) * Real.exp (-u) := by
    rw [upperIncompleteGamma]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    have hsub : ((n + 2 : ℕ) : ℝ) - 1 = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hsub, Real.rpow_natCast]
  have hgam1 : upperIncompleteGamma ((n + 1 : ℕ) : ℝ) t =
      ∫ u in Set.Ioi t, u ^ n * Real.exp (-u) := by
    rw [upperIncompleteGamma]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    have hsub : ((n + 1 : ℕ) : ℝ) - 1 = (n : ℝ) := by push_cast; ring
    rw [hsub, Real.rpow_natCast]
  rw [hgam2, hgam1]
  linarith

/-- **Closed Finite-Sum Expansion of `Γ(n + 1, t)`**: for every `n : ℕ` and `t > 0`,
`Γ(n + 1, t) = n! * exp(-t) * ∑_{k=0}^n t^k / k!`. -/
theorem upperIncompleteGamma_nat_succ_eq_sum (n : ℕ) {t : ℝ} (ht : 0 < t) :
    upperIncompleteGamma ((n + 1 : ℕ) : ℝ) t =
      (n.factorial : ℝ) * Real.exp (-t) *
        ∑ k ∈ Finset.range (n + 1), t ^ k / (k.factorial : ℝ) := by
  induction n with
  | zero =>
    simpa using upperIncompleteGamma_one t
  | succ m ih =>
    rw [upperIncompleteGamma_nat_succ m ht, ih, Finset.sum_range_succ (n := m + 1), mul_add]
    have hfac : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hne : ((m + 1).factorial : ℝ) ≠ 0 := by positivity
    have hterm : ((m + 1).factorial : ℝ) * Real.exp (-t) * (t ^ (m + 1) / ((m + 1).factorial : ℝ)) =
        t ^ (m + 1) * Real.exp (-t) := by
      field_simp [hne]
    rw [hterm, hfac]
    ring

/-- Logarithmically regularized exponential integral `regExpIntegral t = E₁(t) + log t` (`t > 0`),
cancelling the `-log t` logarithmic singularity of Kudla's Green kernel at `t = 0`. -/
@[expose]
def regExpIntegral (t : ℝ) : ℝ :=
  expIntegralOne t + Real.log t

theorem regExpIntegral_eq (t : ℝ) :
    regExpIntegral t = expIntegralOne t + Real.log t :=
  rfl

@[simp]
theorem regExpIntegral_one : regExpIntegral 1 = expIntegralOne 1 := by
  simp [regExpIntegral]

/-- Kudla–Euler singularity-subtraction constant
`kudlaEulerConst = E₁(1) - ∫_0^1 (1 - exp(-u)) / u du` (equal to `-γ`, minus the
Euler–Mascheroni constant). -/
@[expose]
def kudlaEulerConst : ℝ :=
  expIntegralOne 1 - ∫ u in Set.Ioc (0 : ℝ) 1, (1 - Real.exp (-u)) / u

private theorem one_sub_exp_neg_div_bounds {u : ℝ} (hu : 0 < u) :
    0 < (1 - Real.exp (-u)) / u ∧ (1 - Real.exp (-u)) / u < 1 := by
  have hexp_lt : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hlow : 1 - u < Real.exp (-u) := by
    have h := Real.add_one_lt_exp (neg_ne_zero.mpr hu.ne')
    linarith
  constructor
  · exact div_pos (by linarith) hu
  · rw [div_lt_one hu]
    linarith

private theorem integrableOn_one_sub_exp_neg_div_Ioc {a b : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (fun u : ℝ ↦ (1 - Real.exp (-u)) / u) (Set.Ioc a b) := by
  have hdom : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioc a b) := integrableOn_const (by simp)
  have hcont : ContinuousOn (fun u : ℝ ↦ (1 - Real.exp (-u)) / u) (Set.Ioi 0) := by
    refine ContinuousOn.div ?_ continuousOn_id fun u hu ↦ (Set.mem_Ioi.mp hu).ne'
    fun_prop
  have hmeas : AEStronglyMeasurable (fun u : ℝ ↦ (1 - Real.exp (-u)) / u)
      (volume.restrict (Set.Ioc a b)) := by
    refine (hcont.aestronglyMeasurable measurableSet_Ioi).mono_set ?_
    intro u hu
    exact lt_of_le_of_lt ha hu.1
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  have hu_pos : 0 < u := lt_of_le_of_lt ha hu.1
  have hb := one_sub_exp_neg_div_bounds hu_pos
  rw [Real.norm_eq_abs, abs_of_pos hb.1]
  exact hb.2.le

/-- **Exact Interval-Integral Formula for `regExpIntegral`**: for all `0 < s ≤ t`,
`regExpIntegral t - regExpIntegral s = ∫ u in Set.Ioc s t, (1 - exp(-u)) / u`. -/
theorem regExpIntegral_sub_eq_integral {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    regExpIntegral t - regExpIntegral s =
      ∫ u in Set.Ioc s t, (1 - Real.exp (-u)) / u := by
  have hlog : Real.log t - Real.log s = ∫ u in Set.Ioc s t, (1 : ℝ) / u := by
    rw [← intervalIntegral.integral_of_le hst]
    have hftc : ∫ u in s..t, u⁻¹ = Real.log t - Real.log s := by
      have h := integral_inv_of_pos hs (lt_of_lt_of_le hs hst)
      rw [Real.log_div (lt_of_lt_of_le hs hst).ne' hs.ne'] at h
      exact h
    simpa [one_div] using hftc.symm
  have he1 := expIntegralOne_sub_eq_integral_Ioc hs hst
  have hint1 : IntegrableOn (fun u : ℝ ↦ (1 : ℝ) / u) (Set.Ioc s t) := by
    have hcont : ContinuousOn (fun u : ℝ ↦ (1 : ℝ) / u) (Set.Icc s t) := by
      refine continuousOn_const.div continuousOn_id fun u hu ↦ (lt_of_lt_of_le hs hu.1).ne'
    exact (hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hint2 : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) / u) (Set.Ioc s t) := by
    have hcont : ContinuousOn (fun u : ℝ ↦ Real.exp (-u) / u) (Set.Icc s t) := by
      refine ContinuousOn.div ?_ continuousOn_id fun u hu ↦ (lt_of_lt_of_le hs hu.1).ne'
      fun_prop
    exact (hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hsub :
      regExpIntegral t - regExpIntegral s =
        (Real.log t - Real.log s) - (expIntegralOne s - expIntegralOne t) := by
    rw [regExpIntegral, regExpIntegral]
    ring
  rw [hsub, hlog, he1, ← integral_sub hint1 hint2]
  refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
  ring

/-- Exact derivative of `regExpIntegral` at every `t > 0`:
`HasDerivAt regExpIntegral ((1 - exp (-t)) / t) t`. -/
theorem hasDerivAt_regExpIntegral {t : ℝ} (ht : 0 < t) :
    HasDerivAt regExpIntegral ((1 - Real.exp (-t)) / t) t := by
  have h1 := hasDerivAt_expIntegralOne ht
  have h2 := Real.hasDerivAt_log ht.ne'
  have hfun : regExpIntegral = fun x : ℝ ↦ expIntegralOne x + Real.log x := rfl
  rw [hfun]
  convert h1.fun_add h2 using 1
  rw [← one_div, sub_div]
  ring

/-- Strict monotonicity of `regExpIntegral` on `(0, ∞)`. -/
theorem regExpIntegral_strictMonoOn : StrictMonoOn regExpIntegral (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
  · intro t ht
    exact (hasDerivAt_regExpIntegral ht).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ioi] at ht
    rw [(hasDerivAt_regExpIntegral ht).deriv]
    exact (one_sub_exp_neg_div_bounds ht).1

/-- **Exact Linear Lipschitz Bound for `regExpIntegral`**: for all `0 < s ≤ t`,
`0 ≤ regExpIntegral t - regExpIntegral s ≤ t - s`. -/
theorem regExpIntegral_sub_bounds {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    0 ≤ regExpIntegral t - regExpIntegral s ∧ regExpIntegral t - regExpIntegral s ≤ t - s := by
  rw [regExpIntegral_sub_eq_integral hs hst]
  have hint := integrableOn_one_sub_exp_neg_div_Ioc (a := s) (b := t) hs.le
  constructor
  · refine setIntegral_nonneg measurableSet_Ioc fun u hu ↦ ?_
    exact (one_sub_exp_neg_div_bounds (lt_trans hs hu.1)).1.le
  · have hvol : ∫ _u in Set.Ioc s t, (1 : ℝ) = t - s := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
        ENNReal.toReal_ofReal (by linarith), mul_one]
    rw [← hvol]
    refine setIntegral_mono_on hint (integrableOn_const (by simp)) measurableSet_Ioc fun u hu ↦ ?_
    exact (one_sub_exp_neg_div_bounds (lt_trans hs hu.1)).2.le

/-- **Exact Integral Representation of `regExpIntegral`**: for every `0 < t ≤ 1`,
`E₁(t) + log t = kudlaEulerConst + ∫ u in Set.Ioc 0 t, (1 - exp(-u)) / u`. -/
theorem regExpIntegral_eq_const_add_integral {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    regExpIntegral t =
      kudlaEulerConst + ∫ u in Set.Ioc (0 : ℝ) t, (1 - Real.exp (-u)) / u := by
  have hsplit := regExpIntegral_sub_eq_integral ht0 ht1
  have h1 : regExpIntegral 1 = expIntegralOne 1 := regExpIntegral_one
  have hint01 : IntegrableOn (fun u : ℝ ↦ (1 - Real.exp (-u)) / u) (Set.Ioc 0 1) :=
    integrableOn_one_sub_exp_neg_div_Ioc le_rfl
  have hunion : Set.Ioc (0 : ℝ) t ∪ Set.Ioc t 1 = Set.Ioc 0 1 := Set.Ioc_union_Ioc_eq_Ioc ht0.le ht1
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) t) (Set.Ioc t 1) :=
    Set.Ioc_disjoint_Ioc_of_le le_rfl
  have hadd :
      ∫ u in Set.Ioc (0 : ℝ) 1, (1 - Real.exp (-u)) / u =
        (∫ u in Set.Ioc (0 : ℝ) t, (1 - Real.exp (-u)) / u) +
          ∫ u in Set.Ioc t 1, (1 - Real.exp (-u)) / u := by
    rw [← hunion, setIntegral_union hdisj measurableSet_Ioc
      (hint01.mono_set (Set.Ioc_subset_Ioc_right ht1))
      (hint01.mono_set (Set.Ioc_subset_Ioc_left ht0.le))]
  rw [kudlaEulerConst]
  linarith

/-- **Quantitative Singularity-Subtraction Remainder Bound**: for every `0 < t ≤ 1`,
`0 ≤ (E₁(t) + log t) - kudlaEulerConst ≤ t`. -/
theorem regExpIntegral_sub_const_bounds {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    0 ≤ regExpIntegral t - kudlaEulerConst ∧ regExpIntegral t - kudlaEulerConst ≤ t := by
  have heq := regExpIntegral_eq_const_add_integral ht0 ht1
  have hdiff : regExpIntegral t - kudlaEulerConst =
      ∫ u in Set.Ioc (0 : ℝ) t, (1 - Real.exp (-u)) / u := by
    linarith
  rw [hdiff]
  have hint := integrableOn_one_sub_exp_neg_div_Ioc (a := 0) (b := t) le_rfl
  constructor
  · refine setIntegral_nonneg measurableSet_Ioc fun u hu ↦ ?_
    exact (one_sub_exp_neg_div_bounds hu.1).1.le
  · have hvol : ∫ _u in Set.Ioc (0 : ℝ) t, (1 : ℝ) = t := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal ht0.le, mul_one]
    calc
      ∫ u in Set.Ioc (0 : ℝ) t, (1 - Real.exp (-u)) / u
          ≤ ∫ _u in Set.Ioc (0 : ℝ) t, (1 : ℝ) :=
            setIntegral_mono_on hint (integrableOn_const (by simp)) measurableSet_Ioc fun u hu ↦
              (one_sub_exp_neg_div_bounds hu.1).2.le
      _ = t := hvol

/-- **Exact Logarithmic Singularity Limit of `E₁(t)`**:
`E₁(t) + log t → kudlaEulerConst` as `t → 0⁺`. -/
theorem tendsto_regExpIntegral_zero :
    Tendsto regExpIntegral (𝓝[>] 0) (𝓝 kudlaEulerConst) := by
  have hup : Tendsto (fun t : ℝ ↦ kudlaEulerConst + t) (𝓝[>] 0) (𝓝 kudlaEulerConst) := by
    have hc : Continuous (fun t : ℝ ↦ kudlaEulerConst + t) := by fun_prop
    have h0 := hc.tendsto 0
    rw [add_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
    linarith [(regExpIntegral_sub_const_bounds ht.1 ht.2.le).1]
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
    linarith [(regExpIntegral_sub_const_bounds ht.1 ht.2.le).2]

private theorem one_sub_half_mul_le_one_sub_exp_neg_div {u : ℝ} (hu : 0 < u) :
    1 - u / 2 ≤ (1 - Real.exp (-u)) / u := by
  have hmono : ∀ x : ℝ, 0 ≤ x → Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
    intro x hx
    let f : ℝ → ℝ := fun y ↦ 1 - y + y ^ 2 / 2 - Real.exp (-y)
    have hf0 : f 0 = 0 := by simp [f]
    have hderiv : ∀ y ∈ Set.Ici (0 : ℝ),
        HasDerivAt f (-1 + y + Real.exp (-y)) y := by
      intro y _
      have h1 : HasDerivAt (fun y : ℝ ↦ 1 - y + y ^ 2 / 2) (-1 + y) y := by
        have hp : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * y) y := by
          simpa using hasDerivAt_pow 2 y
        have hsub : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) y := by
          simpa using (hasDerivAt_const y (1 : ℝ)).fun_sub (hasDerivAt_id y)
        convert hsub.fun_add (hp.div_const 2) using 1
        ring
      have h2 : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (-Real.exp (-y)) y := by
        simpa using (hasDerivAt_id y).neg.exp
      convert h1.fun_sub h2 using 1
      ring
    have hfm : MonotoneOn f (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
      · intro y hy
        exact (hderiv y hy).continuousAt.continuousWithinAt
      · intro y hy
        exact (hderiv y (interior_subset hy)).differentiableAt.differentiableWithinAt
      · intro y hy
        rw [(hderiv y (interior_subset hy)).deriv]
        have h := Real.add_one_le_exp (-y)
        linarith
    have hge : f 0 ≤ f x := hfm (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hx hx
    dsimp only [f] at hge hf0
    linarith
  have hle := hmono u hu.le
  rw [le_div_iff₀ hu]
  nlinarith

/-- **Closed `0`-Binder Rational Bracket for `kudlaEulerConst` (`-γ ≈ -0.5772`)**:
`-41 / 50 < kudlaEulerConst < -19 / 50`. -/
theorem kudlaEulerConst_rat_bounds :
    (-41 / 50 : ℝ) < kudlaEulerConst ∧ kudlaEulerConst < -19 / 50 := by
  have he1 := expIntegralOne_one_rat_bounds
  have hint := integrableOn_one_sub_exp_neg_div_Ioc (a := 0) (b := 1) le_rfl
  have hup : ∫ u in Set.Ioc (0 : ℝ) 1, (1 - Real.exp (-u)) / u ≤ 1 := by
    have hvol : ∫ _u in Set.Ioc (0 : ℝ) 1, (1 : ℝ) = 1 := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal (by norm_num), mul_one]
    calc
      ∫ u in Set.Ioc (0 : ℝ) 1, (1 - Real.exp (-u)) / u
          ≤ ∫ _u in Set.Ioc (0 : ℝ) 1, (1 : ℝ) :=
            setIntegral_mono_on hint (integrableOn_const (by simp)) measurableSet_Ioc fun u hu ↦
              (one_sub_exp_neg_div_bounds hu.1).2.le
      _ = 1 := hvol
  have hlow : (3 / 4 : ℝ) ≤ ∫ u in Set.Ioc (0 : ℝ) 1, (1 - Real.exp (-u)) / u := by
    have hint_lin : IntegrableOn (fun u : ℝ ↦ 1 - u / 2) (Set.Ioc 0 1) := by
      have hc : ContinuousOn (fun u : ℝ ↦ 1 - u / 2) (Set.Icc 0 1) := by fun_prop
      exact (hc.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    have hval : ∫ u in Set.Ioc (0 : ℝ) 1, (1 - u / 2) = 3 / 4 := by
      rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun x : ℝ ↦ x - x ^ 2 / 4) (1 - u / 2) u := by
        intro u _
        have hp : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * u) u := by
          simpa using hasDerivAt_pow 2 u
        convert (hasDerivAt_id' u).fun_sub (hp.div_const 4) using 1
        ring
      have hint_iv : IntervalIntegrable (fun u : ℝ ↦ 1 - u / 2) volume 0 1 :=
        Continuous.intervalIntegrable (by fun_prop) 0 1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_iv]
      norm_num
    rw [← hval]
    refine setIntegral_mono_on hint_lin hint measurableSet_Ioc fun u hu ↦ ?_
    exact one_sub_half_mul_le_one_sub_exp_neg_div hu.1
  rw [kudlaEulerConst]
  constructor <;> linarith

end IncompleteGammaAndLogSub

/-! ### Section 2: Kudla–Bruinier Smooth Green Difference & Pole Cancellation -/

section KudlaBruinierDifference

/-- Radial difference `E₁(c * u) - G_d(u)` between the Kudla exponential-integral Green kernel
and the Bruinier harmonic Green kernel of signature `(d, 1)`. -/
@[expose]
def kudlaBruinierDiff (d : ℕ) (c u : ℝ) : ℝ :=
  expIntegralOne (c * u) - bruinierHarmonicGreen d u

theorem kudlaBruinierDiff_eq (d : ℕ) (c u : ℝ) :
    kudlaBruinierDiff d c u = expIntegralOne (c * u) - bruinierHarmonicGreen d u :=
  rfl

/-- Divisor-level smooth difference `divisorKudlaGreen - divisorHarmonicGreen` for a weighted
special divisor `Z(S)`. -/
@[expose]
def divisorKudlaBruinierDiff {ι : Type*} {d : ℕ} (S : Finset ι) (wt : ι → ℝ)
    (vec : ι → Fin (d + 1) → ℂ) (z : Fin (d + 1) → ℂ) : ℝ :=
  divisorKudlaGreen S wt vec z - divisorHarmonicGreen S wt vec z

theorem divisorKudlaBruinierDiff_eq {ι : Type*} {d : ℕ} (S : Finset ι) (wt : ι → ℝ)
    (vec : ι → Fin (d + 1) → ℂ) (z : Fin (d + 1) → ℂ) :
    divisorKudlaBruinierDiff S wt vec z =
      divisorKudlaGreen S wt vec z - divisorHarmonicGreen S wt vec z :=
  rfl

/-- Exact `U(d, 1)`-invariance of `divisorKudlaBruinierDiff`. -/
theorem divisorKudlaBruinierDiff_unitary {ι : Type*} {d : ℕ} (S : Finset ι) (wt : ι → ℝ)
    (vec : ι → Fin (d + 1) → ℂ) {g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ}
    (hg : IsUnitarySig d g) (z : Fin (d + 1) → ℂ) :
    divisorKudlaBruinierDiff S wt (fun i ↦ g *ᵥ vec i) (g *ᵥ z) =
      divisorKudlaBruinierDiff S wt vec z := by
  rw [divisorKudlaBruinierDiff, divisorKudlaBruinierDiff,
    divisorKudlaGreen_mulVec_of_isUnitarySig S wt vec hg,
    divisorHarmonicGreen_mulVec_of_isUnitarySig S wt vec hg]

/-- **Quantitative Logarithmic Pole Cancellation between Kudla and Bruinier Green Kernels**:
for every `d ≥ 1`, `c > 0`, and `0 < u ≤ c⁻¹`, the `-log u` poles cancel identically and
`|kudlaBruinierDiff d c u - (kudlaEulerConst - log c + H_{d - 1})| ≤ (c + d) * u`. -/
theorem abs_kudlaBruinierDiff_sub_limit_le {d : ℕ} (hd : 1 ≤ d) {c u : ℝ}
    (hc : 0 < c) (hu : 0 < u) (hcu : c * u ≤ 1) :
    |kudlaBruinierDiff d c u - (kudlaEulerConst - Real.log c + harmonicNumber (d - 1))| ≤
      (c + (d : ℝ)) * u := by
  have h1 := regExpIntegral_sub_const_bounds (mul_pos hc hu) hcu
  have h2 := abs_bruinierHarmonicGreen_add_log_add_harmonic_le hd hu
  have hlog : Real.log (c * u) = Real.log c + Real.log u := Real.log_mul hc.ne' hu.ne'
  have hdecomp :
      kudlaBruinierDiff d c u - (kudlaEulerConst - Real.log c + harmonicNumber (d - 1)) =
        (regExpIntegral (c * u) - kudlaEulerConst) -
          (bruinierHarmonicGreen d u + Real.log u + harmonicNumber (d - 1)) := by
    rw [kudlaBruinierDiff, regExpIntegral, hlog]
    ring
  rw [hdecomp]
  have habs1 : |regExpIntegral (c * u) - kudlaEulerConst| ≤ c * u := by
    rw [abs_of_nonneg h1.1]
    exact h1.2
  calc
    |(regExpIntegral (c * u) - kudlaEulerConst) -
        (bruinierHarmonicGreen d u + Real.log u + harmonicNumber (d - 1))|
        ≤ |regExpIntegral (c * u) - kudlaEulerConst| +
            |bruinierHarmonicGreen d u + Real.log u + harmonicNumber (d - 1)| :=
          abs_sub _ _
    _ ≤ c * u + (d : ℝ) * u := add_le_add habs1 h2
    _ = (c + (d : ℝ)) * u := by ring

/-- **Continuous Extension of Kudla–Bruinier Difference Across Special Divisors**:
as `u → 0⁺`, `kudlaBruinierDiff d c u → kudlaEulerConst - log c + H_{d - 1}`. -/
theorem tendsto_kudlaBruinierDiff_zero {d : ℕ} (hd : 1 ≤ d) {c : ℝ} (hc : 0 < c) :
    Tendsto (kudlaBruinierDiff d c) (𝓝[>] 0)
      (𝓝 (kudlaEulerConst - Real.log c + harmonicNumber (d - 1))) := by
  set L : ℝ := kudlaEulerConst - Real.log c + harmonicNumber (d - 1)
  have hlim_zero : Tendsto (fun u : ℝ ↦ (c + (d : ℝ)) * u) (𝓝[>] 0) (𝓝 0) := by
    have hc_cont : Continuous (fun u : ℝ ↦ (c + (d : ℝ)) * u) := by fun_prop
    have h0 : Tendsto (fun u : ℝ ↦ (c + (d : ℝ)) * u) (𝓝 0) (𝓝 ((c + (d : ℝ)) * 0)) :=
      hc_cont.tendsto 0
    rw [mul_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hdist : Tendsto (fun u : ℝ ↦ ‖kudlaBruinierDiff d c u - L‖) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim_zero
    filter_upwards [Ioo_mem_nhdsGT (inv_pos.mpr hc)] with u hu
    have hcu : c * u ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hu.2.le hc.le
      rwa [mul_inv_cancel₀ hc.ne'] at this
    rw [Real.norm_eq_abs]
    exact abs_kudlaBruinierDiff_sub_limit_le hd hc hu.1 hcu
  have hsub : Tendsto (fun u : ℝ ↦ kudlaBruinierDiff d c u - L) (𝓝[>] 0) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hdist
  simpa using hsub.add_const L

/-- Singularity-subtracted single-vector Kudla Green function
`Φ_K^{reg}(v, z) = specialKudlaGreen v z + log (specialCycleParam v z)`. -/
@[expose]
def regSpecialKudlaGreen {d : ℕ} (v z : Fin (d + 1) → ℂ) : ℝ :=
  specialKudlaGreen v z + Real.log (specialCycleParam v z)

theorem regSpecialKudlaGreen_eq {d : ℕ} (v z : Fin (d + 1) → ℂ) :
    regSpecialKudlaGreen v z = specialKudlaGreen v z + Real.log (specialCycleParam v z) :=
  rfl

/-- Exact `U(d, 1)`-invariance of the singularity-subtracted Kudla Green function. -/
theorem regSpecialKudlaGreen_mulVec_unitary {d : ℕ}
    {g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ} (hg : IsUnitarySig d g)
    (v z : Fin (d + 1) → ℂ) :
    regSpecialKudlaGreen (g *ᵥ v) (g *ᵥ z) = regSpecialKudlaGreen v z := by
  rw [regSpecialKudlaGreen, regSpecialKudlaGreen,
    specialKudlaGreen_mulVec_of_isUnitarySig hg,
    specialCycleParam_mulVec_of_isUnitarySig hg]

/-- Exact relation expressing `regSpecialKudlaGreen v z` in terms of `regExpIntegral`. -/
theorem regSpecialKudlaGreen_eq_regExpIntegral_sub_log {d : ℕ} {v z : Fin (d + 1) → ℂ}
    (hv : 0 < hermNormSq v) (hr : 0 < specialCycleParam v z) :
    regSpecialKudlaGreen v z =
      regExpIntegral (2 * Real.pi * hermNormSq v * specialCycleParam v z) -
        Real.log (2 * Real.pi * hermNormSq v) := by
  have hc : 0 < 2 * Real.pi * hermNormSq v := mul_pos (mul_pos two_pos Real.pi_pos) hv
  have hlog : Real.log (2 * Real.pi * hermNormSq v * specialCycleParam v z) =
      Real.log (2 * Real.pi * hermNormSq v) + Real.log (specialCycleParam v z) :=
    Real.log_mul hc.ne' hr.ne'
  have hsk : specialKudlaGreen v z =
      expIntegralOne (2 * Real.pi * hermNormSq v * specialCycleParam v z) := rfl
  rw [regSpecialKudlaGreen, regExpIntegral, hsk, hlog]
  ring

end KudlaBruinierDifference

/-! ### Section 3: Archimedean Height Pairings on CM Zero-Cycles & `y`-Scaling Heat Equations -/

section ArchimedeanHeightPairings

/-- Arakelov-normalized archimedean height pairing
`⟨Φ, C⟩_∞ = (1 / 2) * ∑_{x ∈ C} w_x * Φ(pts x)` of a Green function `Φ` against a weighted CM
zero-cycle `(C, degWt, pts)`. -/
@[expose]
def archGreenPairing {κ α : Type*} (C : Finset κ) (degWt : κ → ℝ) (pts : κ → α)
    (Φ : α → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ x ∈ C, degWt x * Φ (pts x)

theorem archGreenPairing_eq {κ α : Type*} (C : Finset κ) (degWt : κ → ℝ) (pts : κ → α)
    (Φ : α → ℝ) :
    archGreenPairing C degWt pts Φ = (1 / 2 : ℝ) * ∑ x ∈ C, degWt x * Φ (pts x) :=
  rfl

/-- Degree-normalized CM average archimedean height pairing `(1 / 2) * cmCycleAvg C degWt pts Φ`.
-/
@[expose]
def archGreenAvgPairing {κ α : Type*} (C : Finset κ) (degWt : κ → ℝ) (pts : κ → α)
    (Φ : α → ℝ) : ℝ :=
  (1 / 2 : ℝ) * cmCycleAvg C degWt pts Φ

@[simp]
theorem archGreenPairing_empty {κ α : Type*} (degWt : κ → ℝ) (pts : κ → α) (Φ : α → ℝ) :
    archGreenPairing (∅ : Finset κ) degWt pts Φ = 0 := by
  simp [archGreenPairing]

@[simp]
theorem archGreenPairing_zero {κ α : Type*} (C : Finset κ) (degWt : κ → ℝ) (pts : κ → α) :
    archGreenPairing C degWt pts (fun _ ↦ 0) = 0 := by
  simp [archGreenPairing]

theorem archGreenPairing_add {κ α : Type*} (C : Finset κ) (degWt : κ → ℝ) (pts : κ → α)
    (Φ₁ Φ₂ : α → ℝ) :
    archGreenPairing C degWt pts (fun z ↦ Φ₁ z + Φ₂ z) =
      archGreenPairing C degWt pts Φ₁ + archGreenPairing C degWt pts Φ₂ := by
  rw [archGreenPairing, archGreenPairing, archGreenPairing]
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib, mul_add]

theorem archGreenPairing_sub {κ α : Type*} (C : Finset κ) (degWt : κ → ℝ) (pts : κ → α)
    (Φ₁ Φ₂ : α → ℝ) :
    archGreenPairing C degWt pts (fun z ↦ Φ₁ z - Φ₂ z) =
      archGreenPairing C degWt pts Φ₁ - archGreenPairing C degWt pts Φ₂ := by
  rw [archGreenPairing, archGreenPairing, archGreenPairing]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, mul_sub]

theorem archGreenPairing_smul {κ α : Type*} (C : Finset κ) (degWt : κ → ℝ) (pts : κ → α)
    (c : ℝ) (Φ : α → ℝ) :
    archGreenPairing C degWt pts (fun z ↦ c * Φ z) = c * archGreenPairing C degWt pts Φ := by
  rw [archGreenPairing, archGreenPairing]
  have h : ∑ x ∈ C, degWt x * (c * Φ (pts x)) = c * ∑ x ∈ C, degWt x * Φ (pts x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ by ring
  rw [h]
  ring

theorem archGreenPairing_union_disjoint {κ α : Type*} [DecidableEq κ] {C₁ C₂ : Finset κ}
    (hdisj : Disjoint C₁ C₂) (degWt : κ → ℝ) (pts : κ → α) (Φ : α → ℝ) :
    archGreenPairing (C₁ ∪ C₂) degWt pts Φ =
      archGreenPairing C₁ degWt pts Φ + archGreenPairing C₂ degWt pts Φ := by
  rw [archGreenPairing, archGreenPairing, archGreenPairing, Finset.sum_union hdisj, mul_add]

/-- Exact relation between unnormalized and CM-average archimedean pairings:
`archGreenPairing = cmCycleDegree * archGreenAvgPairing`. -/
theorem archGreenPairing_eq_deg_mul_avg {κ α : Type*} (C : Finset κ) (degWt : κ → ℝ)
    (pts : κ → α) (Φ : α → ℝ) (hdeg : cmCycleDegree C degWt ≠ 0) :
    archGreenPairing C degWt pts Φ =
      cmCycleDegree C degWt * archGreenAvgPairing C degWt pts Φ := by
  rw [archGreenPairing, archGreenAvgPairing, cmCycleAvg_eq_div]
  field_simp [hdeg]

/-- Unnormalized archimedean Kudla height pairing of a special divisor `(S, wt, vec)` against a
CM zero-cycle `(C, degWt, pts)`. -/
@[expose]
def kudlaArchPairing {κ ι : Type*} {d : ℕ} (C : Finset κ) (degWt : κ → ℝ)
    (pts : κ → Fin (d + 1) → ℂ) (S : Finset ι) (wt : ι → ℝ)
    (vec : ι → Fin (d + 1) → ℂ) : ℝ :=
  archGreenPairing C degWt pts (divisorKudlaGreen S wt vec)

/-- Unnormalized archimedean Bruinier harmonic height pairing of a special divisor `(S, wt, vec)`
against a CM zero-cycle `(C, degWt, pts)`. -/
@[expose]
def bruinierArchPairing {κ ι : Type*} {d : ℕ} (C : Finset κ) (degWt : κ → ℝ)
    (pts : κ → Fin (d + 1) → ℂ) (S : Finset ι) (wt : ι → ℝ)
    (vec : ι → Fin (d + 1) → ℂ) : ℝ :=
  archGreenPairing C degWt pts (divisorHarmonicGreen S wt vec)

theorem kudlaArchPairing_eq {κ ι : Type*} {d : ℕ} (C : Finset κ) (degWt : κ → ℝ)
    (pts : κ → Fin (d + 1) → ℂ) (S : Finset ι) (wt : ι → ℝ)
    (vec : ι → Fin (d + 1) → ℂ) :
    kudlaArchPairing C degWt pts S wt vec =
      archGreenPairing C degWt pts (divisorKudlaGreen S wt vec) :=
  rfl

theorem bruinierArchPairing_eq {κ ι : Type*} {d : ℕ} (C : Finset κ) (degWt : κ → ℝ)
    (pts : κ → Fin (d + 1) → ℂ) (S : Finset ι) (wt : ι → ℝ)
    (vec : ι → Fin (d + 1) → ℂ) :
    bruinierArchPairing C degWt pts S wt vec =
      archGreenPairing C degWt pts (divisorHarmonicGreen S wt vec) :=
  rfl

/-- Exact `U(d, 1)`-invariance of `kudlaArchPairing`. -/
theorem kudlaArchPairing_unitary {κ ι : Type*} {d : ℕ} (C : Finset κ) (degWt : κ → ℝ)
    (pts : κ → Fin (d + 1) → ℂ) (S : Finset ι) (wt : ι → ℝ) (vec : ι → Fin (d + 1) → ℂ)
    {g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ} (hg : IsUnitarySig d g) :
    kudlaArchPairing C degWt (fun x ↦ g *ᵥ pts x) S wt (fun i ↦ g *ᵥ vec i) =
      kudlaArchPairing C degWt pts S wt vec := by
  rw [kudlaArchPairing, kudlaArchPairing, archGreenPairing, archGreenPairing]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [divisorKudlaGreen_mulVec_of_isUnitarySig S wt vec hg]

/-- Exact `U(d, 1)`-invariance of `bruinierArchPairing`. -/
theorem bruinierArchPairing_unitary {κ ι : Type*} {d : ℕ} (C : Finset κ) (degWt : κ → ℝ)
    (pts : κ → Fin (d + 1) → ℂ) (S : Finset ι) (wt : ι → ℝ) (vec : ι → Fin (d + 1) → ℂ)
    {g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ} (hg : IsUnitarySig d g) :
    bruinierArchPairing C degWt (fun x ↦ g *ᵥ pts x) S wt (fun i ↦ g *ᵥ vec i) =
      bruinierArchPairing C degWt pts S wt vec := by
  rw [bruinierArchPairing, bruinierArchPairing, archGreenPairing, archGreenPairing]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [divisorHarmonicGreen_mulVec_of_isUnitarySig S wt vec hg]

/-- **Kudla–Bruinier Archimedean Pairing Comparison Identity**:
`kudlaArchPairing - bruinierArchPairing = archGreenPairing (divisorKudlaBruinierDiff)`. -/
theorem kudlaArchPairing_sub_bruinierArchPairing {κ ι : Type*} {d : ℕ} (C : Finset κ)
    (degWt : κ → ℝ) (pts : κ → Fin (d + 1) → ℂ) (S : Finset ι) (wt : ι → ℝ)
    (vec : ι → Fin (d + 1) → ℂ) :
    kudlaArchPairing C degWt pts S wt vec - bruinierArchPairing C degWt pts S wt vec =
      archGreenPairing C degWt pts (divisorKudlaBruinierDiff S wt vec) := by
  rw [kudlaArchPairing, bruinierArchPairing, ← archGreenPairing_sub]
  rfl

/-- Strict positivity of `kudlaArchPairing` when `C` and `S` are nonempty with positive weights
and disjoint supports. -/
theorem kudlaArchPairing_pos {κ ι : Type*} {d : ℕ} {C : Finset κ} (hC : C.Nonempty)
    {degWt : κ → ℝ} (hw : ∀ x ∈ C, 0 < degWt x) {pts : κ → Fin (d + 1) → ℂ}
    (hz : ∀ x ∈ C, hermNormSq (pts x) < 0)
    {S : Finset ι} (hS : S.Nonempty) {wt : ι → ℝ} (hwt : ∀ i ∈ S, 0 < wt i)
    {vec : ι → Fin (d + 1) → ℂ} (hv : ∀ i ∈ S, 0 < hermNormSq (vec i))
    (hdisj : ∀ x ∈ C, ∀ i ∈ S, hermForm (pts x) (vec i) ≠ 0) :
    0 < kudlaArchPairing C degWt pts S wt vec := by
  rw [kudlaArchPairing, archGreenPairing]
  refine mul_pos (by norm_num) (Finset.sum_pos (fun x hx ↦ ?_) hC)
  refine mul_pos (hw x hx) ?_
  have hdiv_eq : divisorKudlaGreen S wt vec (pts x) =
      ∑ i ∈ S, wt i * specialKudlaGreen (vec i) (pts x) := rfl
  rw [hdiv_eq]
  exact Finset.sum_pos (fun i hi ↦
    mul_pos (hwt i hi) (specialKudlaGreen_pos (hv i hi) (hz x hx) (hdisj x hx i hi))) hS

/-- Singularity-subtracted archimedean Kudla pairing splitting `S` into a regular subset `S_reg`
disjoint from `C` and a singular subset `S_sing` regularized via `regSpecialKudlaGreen`. -/
@[expose]
def regKudlaArchPairing {κ ι : Type*} {d : ℕ} (C : Finset κ) (degWt : κ → ℝ)
    (pts : κ → Fin (d + 1) → ℂ) (S_reg S_sing : Finset ι) (wt : ι → ℝ)
    (vec : ι → Fin (d + 1) → ℂ) : ℝ :=
  kudlaArchPairing C degWt pts S_reg wt vec +
    archGreenPairing C degWt pts (fun z ↦ ∑ i ∈ S_sing, wt i * regSpecialKudlaGreen (vec i) z)

/-- Exact `U(d, 1)`-invariance of the singularity-subtracted archimedean Kudla pairing. -/
theorem regKudlaArchPairing_unitary {κ ι : Type*} {d : ℕ} (C : Finset κ) (degWt : κ → ℝ)
    (pts : κ → Fin (d + 1) → ℂ) (S_reg S_sing : Finset ι) (wt : ι → ℝ)
    (vec : ι → Fin (d + 1) → ℂ) {g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ}
    (hg : IsUnitarySig d g) :
    regKudlaArchPairing C degWt (fun x ↦ g *ᵥ pts x) S_reg S_sing wt (fun i ↦ g *ᵥ vec i) =
      regKudlaArchPairing C degWt pts S_reg S_sing wt vec := by
  rw [regKudlaArchPairing, regKudlaArchPairing,
    kudlaArchPairing_unitary C degWt pts S_reg wt vec hg]
  congr 1
  rw [archGreenPairing, archGreenPairing]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [regSpecialKudlaGreen_mulVec_unitary hg]

/-- `y`-scaled archimedean Kudla Green pairing (parameterized by `y = Im(τ) > 0`):
`⟨Z(S, y), C⟩_∞ = (1 / 2) ∑_{x ∈ C} w_x ∑_{i ∈ S} wt_i E₁(2π y q(v_i) R(v_i, pts x))`. -/
@[expose]
def kudlaArchPairingY {κ ι : Type*} {d : ℕ} (C : Finset κ) (degWt : κ → ℝ)
    (pts : κ → Fin (d + 1) → ℂ) (S : Finset ι) (wt : ι → ℝ)
    (vec : ι → Fin (d + 1) → ℂ) (y : ℝ) : ℝ :=
  archGreenPairing C degWt pts
    (fun z ↦ ∑ i ∈ S, wt i *
      expIntegralOne (2 * Real.pi * y * hermNormSq (vec i) * specialCycleParam (vec i) z))

theorem kudlaArchPairingY_eq {κ ι : Type*} {d : ℕ} (C : Finset κ) (degWt : κ → ℝ)
    (pts : κ → Fin (d + 1) → ℂ) (S : Finset ι) (wt : ι → ℝ)
    (vec : ι → Fin (d + 1) → ℂ) (y : ℝ) :
    kudlaArchPairingY C degWt pts S wt vec y =
      archGreenPairing C degWt pts
        (fun z ↦ ∑ i ∈ S, wt i *
          expIntegralOne (2 * Real.pi * y * hermNormSq (vec i) * specialCycleParam (vec i) z)) :=
  rfl

@[simp]
theorem kudlaArchPairingY_one {κ ι : Type*} {d : ℕ} (C : Finset κ) (degWt : κ → ℝ)
    (pts : κ → Fin (d + 1) → ℂ) (S : Finset ι) (wt : ι → ℝ)
    (vec : ι → Fin (d + 1) → ℂ) :
    kudlaArchPairingY C degWt pts S wt vec 1 = kudlaArchPairing C degWt pts S wt vec := by
  rw [kudlaArchPairingY, kudlaArchPairing, archGreenPairing, archGreenPairing]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  congr 1
  have hdiv : divisorKudlaGreen S wt vec (pts x) =
      ∑ i ∈ S, wt i * expIntegralOne (2 * Real.pi * hermNormSq (vec i) *
        specialCycleParam (vec i) (pts x)) := rfl
  rw [hdiv]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring_nf

/-- Exact `U(d, 1)`-invariance of `kudlaArchPairingY` for every `y : ℝ`. -/
theorem kudlaArchPairingY_unitary {κ ι : Type*} {d : ℕ} (C : Finset κ) (degWt : κ → ℝ)
    (pts : κ → Fin (d + 1) → ℂ) (S : Finset ι) (wt : ι → ℝ) (vec : ι → Fin (d + 1) → ℂ)
    {g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ} (hg : IsUnitarySig d g) (y : ℝ) :
    kudlaArchPairingY C degWt (fun x ↦ g *ᵥ pts x) S wt (fun i ↦ g *ᵥ vec i) y =
      kudlaArchPairingY C degWt pts S wt vec y := by
  rw [kudlaArchPairingY, kudlaArchPairingY, archGreenPairing, archGreenPairing]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hermNormSq_mulVec_of_isUnitarySig hg, specialCycleParam_mulVec_of_isUnitarySig hg]

/-- **Archimedean Kudla–Millson `y`-Derivative Heat/Theta Identity**:
differentiating `y ↦ kudlaArchPairingY C degWt pts S wt vec y` at `y > 0` produces the exact
negative Gaussian theta kernel
`-(1 / (2 y)) ∑_{x ∈ C} w_x ∑_{i ∈ S} wt_i exp(-2π y q(v_i) R(v_i, pts x))`. -/
theorem hasDerivAt_kudlaArchPairingY {κ ι : Type*} {d : ℕ} (C : Finset κ) (degWt : κ → ℝ)
    (pts : κ → Fin (d + 1) → ℂ) (S : Finset ι) (wt : ι → ℝ) (vec : ι → Fin (d + 1) → ℂ)
    {y : ℝ} (hy : 0 < y)
    (hpos : ∀ x ∈ C, ∀ i ∈ S,
      0 < 2 * Real.pi * hermNormSq (vec i) * specialCycleParam (vec i) (pts x)) :
    HasDerivAt (kudlaArchPairingY C degWt pts S wt vec)
      (-(1 / (2 * y)) * ∑ x ∈ C, degWt x * ∑ i ∈ S, wt i *
        Real.exp (-(2 * Real.pi * y * hermNormSq (vec i) *
          specialCycleParam (vec i) (pts x)))) y := by
  have hsum :
      HasDerivAt
        (fun t : ℝ ↦ ∑ x ∈ C, degWt x * ∑ i ∈ S, wt i *
          expIntegralOne (2 * Real.pi * t * hermNormSq (vec i) *
            specialCycleParam (vec i) (pts x)))
        (∑ x ∈ C, degWt x * ∑ i ∈ S, wt i *
          (-(Real.exp (-(2 * Real.pi * y * hermNormSq (vec i) *
            specialCycleParam (vec i) (pts x))) / y))) y := by
    refine HasDerivAt.fun_sum fun x hx ↦ ?_
    refine (HasDerivAt.fun_sum fun i hi ↦ ?_).const_mul (degWt x)
    set c : ℝ := 2 * Real.pi * hermNormSq (vec i) * specialCycleParam (vec i) (pts x)
    have hc : 0 < c := hpos x hx i hi
    have hcy : 0 < c * y := mul_pos hc hy
    have hlin : HasDerivAt (fun t : ℝ ↦ c * t) c y := by
      simpa using (hasDerivAt_id y).const_mul c
    have he1 := (hasDerivAt_expIntegralOne hcy).comp y hlin
    have hval : -(Real.exp (-(c * y)) / (c * y)) * c = -(Real.exp (-(c * y)) / y) := by
      field_simp [hc.ne', hy.ne']
    have hval' :
        -(Real.exp (-(c * y)) / y) =
          -(Real.exp (-(2 * Real.pi * y * hermNormSq (vec i) *
            specialCycleParam (vec i) (pts x))) / y) := by
      dsimp only [c]
      ring_nf
    rw [hval, hval'] at he1
    have he1' := he1.const_mul (wt i)
    have hfun_eq :
        (fun t : ℝ ↦ wt i * expIntegralOne (2 * Real.pi * t * hermNormSq (vec i) *
            specialCycleParam (vec i) (pts x))) =
          fun t : ℝ ↦ wt i * (expIntegralOne ∘ (fun s : ℝ ↦ c * s)) t := by
      ext t
      change wt i * expIntegralOne (2 * Real.pi * t * hermNormSq (vec i) *
        specialCycleParam (vec i) (pts x)) = wt i * expIntegralOne (c * t)
      congr 2
      dsimp only [c]
      ring
    rw [hfun_eq]
    exact he1'
  have hscaled := hsum.const_mul (1 / 2 : ℝ)
  have hfun : kudlaArchPairingY C degWt pts S wt vec =
      fun t : ℝ ↦ (1 / 2 : ℝ) * ∑ x ∈ C, degWt x * ∑ i ∈ S, wt i *
        expIntegralOne (2 * Real.pi * t * hermNormSq (vec i) *
          specialCycleParam (vec i) (pts x)) := rfl
  rw [hfun]
  convert hscaled using 1
  have hpull :
      ∑ x ∈ C, degWt x * ∑ i ∈ S, wt i *
        (-(Real.exp (-(2 * Real.pi * y * hermNormSq (vec i) *
          specialCycleParam (vec i) (pts x))) / y)) =
        -(1 / y) * ∑ x ∈ C, degWt x * ∑ i ∈ S, wt i *
          Real.exp (-(2 * Real.pi * y * hermNormSq (vec i) *
            specialCycleParam (vec i) (pts x))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hinner :
        ∑ i ∈ S, wt i * (-(Real.exp (-(2 * Real.pi * y * hermNormSq (vec i) *
            specialCycleParam (vec i) (pts x))) / y)) =
          -(1 / y) * ∑ i ∈ S, wt i * Real.exp (-(2 * Real.pi * y * hermNormSq (vec i) *
            specialCycleParam (vec i) (pts x))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hinner]
    ring
  rw [hpull]
  ring

/-- Strict antitonicity of `y ↦ kudlaArchPairingY C degWt pts S wt vec y` on `(0, ∞)` for
nonempty positively weighted CM cycles and disjoint special divisors. -/
theorem kudlaArchPairingY_strictAntiOn {κ ι : Type*} {d : ℕ} {C : Finset κ} (hC : C.Nonempty)
    {degWt : κ → ℝ} (hw : ∀ x ∈ C, 0 < degWt x) (pts : κ → Fin (d + 1) → ℂ)
    {S : Finset ι} (hS : S.Nonempty) {wt : ι → ℝ} (hwt : ∀ i ∈ S, 0 < wt i)
    (vec : ι → Fin (d + 1) → ℂ)
    (hpos : ∀ x ∈ C, ∀ i ∈ S,
      0 < 2 * Real.pi * hermNormSq (vec i) * specialCycleParam (vec i) (pts x)) :
    StrictAntiOn (kudlaArchPairingY C degWt pts S wt vec) (Set.Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) ?_ ?_
  · intro y hy
    exact (hasDerivAt_kudlaArchPairingY C degWt pts S wt vec hy hpos).continuousAt
      |>.continuousWithinAt
  · intro y hy
    rw [interior_Ioi] at hy
    have hy0 : 0 < y := hy
    rw [(hasDerivAt_kudlaArchPairingY C degWt pts S wt vec hy0 hpos).deriv]
    have hsum_pos : 0 < ∑ x ∈ C, degWt x * ∑ i ∈ S, wt i *
        Real.exp (-(2 * Real.pi * y * hermNormSq (vec i) *
          specialCycleParam (vec i) (pts x))) :=
      Finset.sum_pos (fun x hx ↦ mul_pos (hw x hx)
        (Finset.sum_pos (fun i hi ↦ mul_pos (hwt i hi) (Real.exp_pos _)) hS)) hC
    have hy_pos : (0 : ℝ) < 1 / (2 * y) := by positivity
    nlinarith

/-- Explicit uniform exponential upper bound on `kudlaArchPairingY` when every pair satisfies
`2π q(v_i) R(v_i, pts x) ≥ c₀ > 0`. -/
theorem kudlaArchPairingY_le_exp {κ ι : Type*} {d : ℕ} (C : Finset κ) {degWt : κ → ℝ}
    (hw : ∀ x ∈ C, 0 ≤ degWt x) (pts : κ → Fin (d + 1) → ℂ) (S : Finset ι) {wt : ι → ℝ}
    (hwt : ∀ i ∈ S, 0 ≤ wt i) (vec : ι → Fin (d + 1) → ℂ) {c₀ y : ℝ}
    (hc₀ : 0 < c₀) (hy : 0 < y)
    (hge : ∀ x ∈ C, ∀ i ∈ S,
      c₀ ≤ 2 * Real.pi * hermNormSq (vec i) * specialCycleParam (vec i) (pts x)) :
    kudlaArchPairingY C degWt pts S wt vec y ≤
      ((1 / 2 : ℝ) * cmCycleDegree C degWt * (∑ i ∈ S, wt i)) *
        (Real.exp (-(c₀ * y)) / (c₀ * y)) := by
  rw [kudlaArchPairingY, archGreenPairing]
  have hcy : 0 < c₀ * y := mul_pos hc₀ hy
  have hterm :
      ∑ x ∈ C, degWt x * ∑ i ∈ S, wt i *
        expIntegralOne (2 * Real.pi * y * hermNormSq (vec i) *
          specialCycleParam (vec i) (pts x)) ≤
      cmCycleDegree C degWt * ((∑ i ∈ S, wt i) * (Real.exp (-(c₀ * y)) / (c₀ * y))) := by
    rw [cmCycleDegree_eq_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun x hx ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (hw x hx)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (hwt i hi)
    have ht_ge : c₀ * y ≤ 2 * Real.pi * y * hermNormSq (vec i) *
        specialCycleParam (vec i) (pts x) := by
      have h1 := mul_le_mul_of_nonneg_right (hge x hx i hi) hy.le
      linarith
    have ht_pos : 0 < 2 * Real.pi * y * hermNormSq (vec i) *
        specialCycleParam (vec i) (pts x) := lt_of_lt_of_le hcy ht_ge
    have he1 : expIntegralOne (2 * Real.pi * y * hermNormSq (vec i) *
        specialCycleParam (vec i) (pts x)) ≤ expIntegralOne (c₀ * y) := by
      rcases eq_or_lt_of_le ht_ge with heq | hlt
      · rw [heq]
      · exact (expIntegralOne_strictAntiOn hcy ht_pos hlt).le
    exact le_trans he1 (expIntegralOne_le_exp_div hcy)
  linarith

/-- Non-negativity of `kudlaArchPairingY` for non-negative cycle and divisor weights. -/
theorem kudlaArchPairingY_nonneg {κ ι : Type*} {d : ℕ} (C : Finset κ) {degWt : κ → ℝ}
    (hw : ∀ x ∈ C, 0 ≤ degWt x) (pts : κ → Fin (d + 1) → ℂ) (S : Finset ι) {wt : ι → ℝ}
    (hwt : ∀ i ∈ S, 0 ≤ wt i) (vec : ι → Fin (d + 1) → ℂ) (y : ℝ) :
    0 ≤ kudlaArchPairingY C degWt pts S wt vec y := by
  rw [kudlaArchPairingY, archGreenPairing]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun x hx ↦ mul_nonneg (hw x hx) ?_)
  exact Finset.sum_nonneg fun i hi ↦ mul_nonneg (hwt i hi) (expIntegralOne_nonneg _)

/-- **Exponential Vanishing of `kudlaArchPairingY` as `y → ∞`**: for every non-negatively weighted
CM cycle and disjoint special divisor, `kudlaArchPairingY C degWt pts S wt vec y → 0` as `y → ∞`.
-/
theorem tendsto_kudlaArchPairingY_zero {κ ι : Type*} {d : ℕ} (C : Finset κ) {degWt : κ → ℝ}
    (hw : ∀ x ∈ C, 0 ≤ degWt x) (pts : κ → Fin (d + 1) → ℂ) (S : Finset ι) {wt : ι → ℝ}
    (hwt : ∀ i ∈ S, 0 ≤ wt i) (vec : ι → Fin (d + 1) → ℂ) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hge : ∀ x ∈ C, ∀ i ∈ S,
      c₀ ≤ 2 * Real.pi * hermNormSq (vec i) * specialCycleParam (vec i) (pts x)) :
    Tendsto (kudlaArchPairingY C degWt pts S wt vec) atTop (𝓝 0) := by
  set K : ℝ := (1 / 2 : ℝ) * cmCycleDegree C degWt * (∑ i ∈ S, wt i)
  have hbase : Tendsto (fun y : ℝ ↦ K * (Real.exp (-(c₀ * y)) / (c₀ * y))) atTop (𝓝 0) := by
    have hnum : Tendsto (fun y : ℝ ↦ Real.exp (-(c₀ * y))) atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      simpa [neg_mul] using tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc₀)
    have hden : Tendsto (fun y : ℝ ↦ c₀ * y) atTop atTop :=
      tendsto_id.const_mul_atTop hc₀
    have hquot : Tendsto (fun y : ℝ ↦ Real.exp (-(c₀ * y)) / (c₀ * y)) atTop (𝓝 0) := by
      simpa [div_zero] using hnum.div_atTop hden
    simpa [mul_zero] using hquot.const_mul K
  refine squeeze_zero' (Eventually.of_forall fun y ↦ kudlaArchPairingY_nonneg C hw pts S hwt vec y)
    ?_ hbase
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  exact kudlaArchPairingY_le_exp C hw pts S hwt vec hc₀ hy hge

end ArchimedeanHeightPairings

/-! ### Section 4: Non-Vacuity Witness -/

/-- Closed `0`-binder non-vacuity witness confirming incomplete Gamma expansions
`Γ(1, 1) = e^{-1}` and `Γ(2, 1) = 2 e^{-1}`, the rational bracket for `kudlaEulerConst`,
positive `U(2, 1)` archimedean Kudla pairing on the Picard ball `B_2`, and its strictly negative
`y`-derivative. -/
private theorem archimedeanGreenPairing_witness :
    upperIncompleteGamma 1 1 = Real.exp (-1) ∧
      upperIncompleteGamma 2 1 = 2 * Real.exp (-1) ∧
      (-41 / 50 : ℝ) < kudlaEulerConst ∧
      kudlaEulerConst < -19 / 50 ∧
      0 < kudlaArchPairing (Finset.univ : Finset (Fin 1)) (fun _ ↦ 1)
        (fun _ ↦ ballLift ![((1 / 2 : ℝ) : ℂ), 0])
        (Finset.univ : Finset (Fin 1)) (fun _ ↦ 1) (fun _ ↦ stdPosVec (0 : Fin 2)) ∧
      deriv (kudlaArchPairingY (Finset.univ : Finset (Fin 1)) (fun _ ↦ 1)
        (fun _ ↦ ballLift ![((1 / 2 : ℝ) : ℂ), 0])
        (Finset.univ : Finset (Fin 1)) (fun _ ↦ 1) (fun _ ↦ stdPosVec (0 : Fin 2))) 1 < 0 := by
  have hg1 : upperIncompleteGamma 1 1 = Real.exp (-1) :=
    upperIncompleteGamma_one 1
  have hg2 : upperIncompleteGamma 2 1 = 2 * Real.exp (-1) := by
    have h := upperIncompleteGamma_nat_succ_eq_sum 1 (by norm_num : (0 : ℝ) < 1)
    norm_num [Finset.sum_range_succ] at h
    linarith
  have hconst := kudlaEulerConst_rat_bounds
  have hv : 0 < hermNormSq (stdPosVec (0 : Fin 2)) := by
    rw [hermNormSq_stdPosVec]
    norm_num
  have hz : hermNormSq (ballLift ![((1 / 2 : ℝ) : ℂ), 0]) < 0 := by
    rw [hermNormSq_ballLift, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, norm_zero,
      Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  have hparam :
      specialCycleParam (stdPosVec (0 : Fin 2)) (ballLift ![((1 / 2 : ℝ) : ℂ), 0]) = 1 / 3 := by
    rw [specialCycleParam_stdPosVec_ballLift, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, norm_zero,
      Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  have hne : hermForm (ballLift ![((1 / 2 : ℝ) : ℂ), 0]) (stdPosVec (0 : Fin 2)) ≠ 0 := by
    intro h0
    have hr0 : specialCycleParam (stdPosVec (0 : Fin 2))
        (ballLift ![((1 / 2 : ℝ) : ℂ), 0]) = 0 :=
      (specialCycleParam_eq_zero_iff hv hz).mpr h0
    linarith
  have hpos_pair :
      0 < kudlaArchPairing (Finset.univ : Finset (Fin 1)) (fun _ ↦ 1)
        (fun _ ↦ ballLift ![((1 / 2 : ℝ) : ℂ), 0])
        (Finset.univ : Finset (Fin 1)) (fun _ ↦ 1) (fun _ ↦ stdPosVec (0 : Fin 2)) :=
    kudlaArchPairing_pos Finset.univ_nonempty (fun _ _ ↦ by norm_num) (fun _ _ ↦ hz)
      Finset.univ_nonempty (fun _ _ ↦ by norm_num) (fun _ _ ↦ hv) (fun _ _ _ _ ↦ hne)
  have hder :
      deriv (kudlaArchPairingY (Finset.univ : Finset (Fin 1)) (fun _ ↦ 1)
        (fun _ ↦ ballLift ![((1 / 2 : ℝ) : ℂ), 0])
        (Finset.univ : Finset (Fin 1)) (fun _ ↦ 1) (fun _ ↦ stdPosVec (0 : Fin 2))) 1 < 0 := by
    have hd := hasDerivAt_kudlaArchPairingY (Finset.univ : Finset (Fin 1)) (fun _ ↦ 1)
      (fun _ ↦ ballLift ![((1 / 2 : ℝ) : ℂ), 0])
      (Finset.univ : Finset (Fin 1)) (fun _ ↦ 1) (fun _ ↦ stdPosVec (0 : Fin 2))
      (by norm_num : (0 : ℝ) < 1)
      (fun _ _ _ _ ↦ by
        rw [hermNormSq_stdPosVec, hparam]
        positivity)
    rw [hd.deriv]
    simp only [Fin.sum_univ_one, one_mul]
    have hexp : 0 < Real.exp (-(2 * Real.pi * 1 * hermNormSq (stdPosVec (0 : Fin 2)) *
        specialCycleParam (stdPosVec (0 : Fin 2)) (ballLift ![((1 / 2 : ℝ) : ℂ), 0]))) :=
      Real.exp_pos _
    linarith
  exact ⟨hg1, hg2, hconst.1, hconst.2, hpos_pair, hder⟩

end PaperLib.ArchimedeanGreenPairing
