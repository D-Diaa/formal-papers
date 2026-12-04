module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Analysis.Convex.Function

import PaperLib.Analysis.Calculus.MonotoneFraction.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Higher-Order Means, Radial Ball Integrals, and Sharpness Witnesses

This module develops the standalone theory of higher-order weighted means anchored at a basepoint,
local Lebesgue integrability of convex and concave functions on arbitrary real intervals,
monotonicity, convexity, and anchored secant monotonicity of higher-order means, radial integrals
over open Euclidean balls in `EuclideanSpace ℝ (Fin n)`, and concrete intended-domain witnesses
and hypothesis-sharpness counterexamples.

## Main definitions

* `PaperLib.MeasureTheory.higherOrderMean`: higher-order mean of order `n` of `f : ℝ → ℝ` anchored
  at `c`, equal to `f c` at `x = c` and
  `((n : ℝ) / (x - c) ^ n) * ∫ t in c..x, f t * (x - t) ^ (n - 1)` for `x ≠ c`.

## Main results

* `PaperLib.MeasureTheory.higherOrderMean_const`,
  `PaperLib.MeasureTheory.higherOrderMean_id_sub`,
  `PaperLib.MeasureTheory.higherOrderMean_add`, `PaperLib.MeasureTheory.higherOrderMean_sub`,
  `PaperLib.MeasureTheory.higherOrderMean_const_mul`,
  `PaperLib.MeasureTheory.higherOrderMean_neg`:
  evaluation on constants and shifted identity, and linearity on locally integrable integrands.
* `PaperLib.MeasureTheory.higherOrderMean_eq_unitIntervalIntegral`: unit-interval representation
  `(n : ℝ) * ∫ u in (0 : ℝ)..1, f ((1 - u) * c + u * x) * (1 - u) ^ (n - 1)`.
* `PaperLib.ConvexOn.locallyIntegrableOn`, `PaperLib.ConcaveOn.locallyIntegrableOn`: local
  Lebesgue integrability of convex and concave functions on arbitrary real intervals.
* `PaperLib.MeasureTheory.monotoneOn_higherOrderMean_of_ae_monotoneOn`,
  `PaperLib.MeasureTheory.strictMonoOn_higherOrderMean_of_ae_strictMonoOn`,
  `PaperLib.MeasureTheory.antitoneOn_higherOrderMean_of_ae_antitoneOn`,
  `PaperLib.MeasureTheory.strictAntiOn_higherOrderMean_of_ae_strictAntiOn`,
  `PaperLib.MeasureTheory.monotoneOn_higherOrderMean`,
  `PaperLib.MeasureTheory.strictMonoOn_higherOrderMean`,
  `PaperLib.MeasureTheory.antitoneOn_higherOrderMean`,
  `PaperLib.MeasureTheory.strictAntiOn_higherOrderMean`:
  monotonicity of `higherOrderMean` on `I \ {c}` from almost-everywhere monotonicity and on all of
  `I` from everywhere monotonicity.
* `PaperLib.ConvexOn.higherOrderMean`, `PaperLib.StrictConvexOn.higherOrderMean`,
  `PaperLib.ConcaveOn.higherOrderMean`, `PaperLib.StrictConcaveOn.higherOrderMean`, and
  `PaperLib.ConvexOn.monotoneOn_higherOrderMean_secant`,
  `PaperLib.StrictConvexOn.strictMonoOn_higherOrderMean_secant`,
  `PaperLib.ConcaveOn.antitoneOn_higherOrderMean_secant`,
  `PaperLib.StrictConcaveOn.strictAntiOn_higherOrderMean_secant`: convexity, concavity, and
  anchored secant monotonicity of higher-order means.
* `PaperLib.EuclideanSpace.integrableOn_ball_sub_norm`,
  `PaperLib.EuclideanSpace.integral_ball_sub_norm`,
  `PaperLib.EuclideanSpace.integral_ball_sub_norm_eq_kernel`,
  `PaperLib.EuclideanSpace.integral_ball_sub_norm_ne_zero`,
  `PaperLib.EuclideanSpace.integral_ball_sub_norm_div_eq`,
  `PaperLib.EuclideanSpace.inv_volume_ball_mul_integral_sub_norm`: radial ball integrability,
  polar-shell reduction, ratio identity, and normalized ball-average identity.
* `PaperLib.MonotoneFraction.not_monotoneOn_taylorRemainder_ratio_without_deriv2_ne_zero`:
  hypothesis-sharpness counterexample showing necessity of nonvanishing `g''` for order `n = 2`.

## References

* J. Cheeger, M. Gromov, and M. Taylor, *Finite propagation speed, kernel estimates for functions
  of the Laplace operator, and the geometry of complete Riemannian manifolds*, J. Differential
  Geom. 17 (1982), no. 1, 15–53, doi:10.4310/jdg/1214436699.
* G. D. Anderson, M. K. Vamanamurthy, and M. Vuorinen, *Monotonicity Rules in Calculus*,
  Amer. Math. Monthly 113 (2006), no. 9, 805–816, doi:10.1080/00029890.2006.11920367.
* C. P. Niculescu and L.-E. Persson, *Convex Functions and Their Applications*, Springer, 2018,
  doi:10.1007/978-3-319-78337-6.
* J. Heinonen, *Lectures on Analysis on Metric Spaces*, Springer, 2001,
  doi:10.1007/978-1-4613-0131-8.
-/

public section

open Filter MeasureTheory Set Topology

/-! ### 1. Higher-order means: definition, linearity, and unit-interval representation -/

namespace PaperLib.MeasureTheory

section HigherOrderMeanBasic

/-- The higher-order mean of order `n` of `f : ℝ → ℝ` anchored at `c : ℝ`, equal to `f c` at
`x = c` and `((n : ℝ) / (x - c) ^ n) * ∫ t in c..x, f t * (x - t) ^ (n - 1)` for `x ≠ c`. -/
@[expose]
noncomputable def higherOrderMean (n : ℕ) (f : ℝ → ℝ) (c x : ℝ) : ℝ :=
  if x = c then f c else ((n : ℝ) / (x - c) ^ n) * ∫ t in c..x, f t * (x - t) ^ (n - 1)

theorem higherOrderMean_def (n : ℕ) (f : ℝ → ℝ) (c x : ℝ) :
    higherOrderMean n f c x =
      if x = c then f c else ((n : ℝ) / (x - c) ^ n) * ∫ t in c..x, f t * (x - t) ^ (n - 1) :=
  rfl

@[simp, grind =]
theorem higherOrderMean_self (n : ℕ) (f : ℝ → ℝ) (c : ℝ) :
    higherOrderMean n f c c = f c := by
  simp [higherOrderMean]

theorem higherOrderMean_of_ne {n : ℕ} {f : ℝ → ℝ} {c x : ℝ} (hx : x ≠ c) :
    higherOrderMean n f c x =
      ((n : ℝ) / (x - c) ^ n) * ∫ t in c..x, f t * (x - t) ^ (n - 1) := by
  simp [higherOrderMean, hx]

@[simp, grind =]
theorem higherOrderMean_zero_fun (n : ℕ) (c x : ℝ) :
    higherOrderMean n (0 : ℝ → ℝ) c x = 0 := by
  by_cases hx : x = c <;> simp [higherOrderMean, hx]

private lemma intervalIntegral_sub_pow {m : ℕ} (c x : ℝ) :
    ∫ t in c..x, (x - t) ^ m = (x - c) ^ (m + 1) / ((m : ℝ) + 1) := by
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hd : ∀ t ∈ Set.uIcc c x,
      HasDerivAt (fun u : ℝ ↦ -((x - u) ^ (m + 1) / ((m : ℝ) + 1))) ((x - t) ^ m) t := by
    intro t _
    have hsub : HasDerivAt (fun u : ℝ ↦ x - u) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub x
    have hpow := (hsub.pow (m + 1)).div_const ((m : ℝ) + 1) |>.neg
    refine hpow.congr_deriv ?_
    push_cast
    field_simp [hm1]
  have hint : IntervalIntegrable (fun t : ℝ ↦ (x - t) ^ m) volume c x :=
    (by fun_prop : Continuous fun t : ℝ ↦ (x - t) ^ m).intervalIntegrable c x
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  simp [sub_self, zero_pow (Nat.succ_ne_zero m)]

/-- The higher-order mean of a constant function equals that constant for every `n ≥ 1`. -/
@[simp]
theorem higherOrderMean_const {n : ℕ} (hn : 1 ≤ n) (a c x : ℝ) :
    higherOrderMean n (fun _ ↦ a) c x = a := by
  by_cases hx : x = c
  · simp [hx]
  · rw [higherOrderMean_of_ne hx]
    have hsub : x - c ≠ 0 := sub_ne_zero.mpr hx
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpow_ne : (x - c) ^ n ≠ 0 := pow_ne_zero n hsub
    rw [intervalIntegral.integral_const_mul, intervalIntegral_sub_pow]
    have hn_eq : n - 1 + 1 = n := Nat.sub_add_cancel hn
    have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hn_eq
    rw [hn_eq, hcast]
    field_simp [hpow_ne, hn0]

@[simp, grind =]
theorem higherOrderMean_function_const {n : ℕ} (hn : 1 ≤ n) (a c x : ℝ) :
    higherOrderMean n (Function.const ℝ a) c x = a :=
  higherOrderMean_const hn a c x

/-- Scalar multiplication commutes with `higherOrderMean`. -/
@[simp, grind =]
theorem higherOrderMean_const_smul (n : ℕ) (r : ℝ) (f : ℝ → ℝ) (c x : ℝ) :
    higherOrderMean n (r • f) c x = r * higherOrderMean n f c x := by
  by_cases hx : x = c
  · simp [hx]
  · simp only [higherOrderMean_of_ne hx, Pi.smul_apply, smul_eq_mul, mul_assoc,
      intervalIntegral.integral_const_mul]
    ring

/-- Pointwise constant multiplication commutes with `higherOrderMean`. -/
@[simp]
theorem higherOrderMean_const_mul (n : ℕ) (r : ℝ) (f : ℝ → ℝ) (c x : ℝ) :
    higherOrderMean n (fun t ↦ r * f t) c x = r * higherOrderMean n f c x :=
  higherOrderMean_const_smul n r f c x

/-- Negation commutes with `higherOrderMean`. -/
@[simp, grind =]
theorem higherOrderMean_neg (n : ℕ) (f : ℝ → ℝ) (c x : ℝ) :
    higherOrderMean n (-f) c x = -higherOrderMean n f c x := by
  change higherOrderMean n (fun t ↦ -f t) c x = -higherOrderMean n f c x
  simpa using higherOrderMean_const_mul n (-1) f c x

@[simp]
theorem higherOrderMean_neg' (n : ℕ) (f : ℝ → ℝ) (c x : ℝ) :
    higherOrderMean n (fun t ↦ -f t) c x = -higherOrderMean n f c x :=
  higherOrderMean_neg n f c x

private lemma intervalIntegrable_mul_sub_pow {I : Set ℝ} (hI : Convex ℝ I) {f : ℝ → ℝ}
    (hf : LocallyIntegrableOn f I) {c x : ℝ} (hc : c ∈ I) (hx : x ∈ I) (m : ℕ) :
    IntervalIntegrable (fun t ↦ f t * (x - t) ^ m) volume c x := by
  have hf_uIcc : IntegrableOn f (Set.uIcc c x) :=
    hf.integrableOn_compact_subset (hI.ordConnected.uIcc_subset hc hx) isCompact_uIcc
  have hcont : ContinuousOn (fun t : ℝ ↦ (x - t) ^ m) (Set.uIcc c x) :=
    (by fun_prop : Continuous fun t : ℝ ↦ (x - t) ^ m).continuousOn
  exact (hf_uIcc.mul_continuousOn hcont isCompact_uIcc).intervalIntegrable

/-- Addition commutes with `higherOrderMean` for functions locally integrable on a convex set `I`
containing `c` and `x`. -/
theorem higherOrderMean_add (n : ℕ) {I : Set ℝ} (hI : Convex ℝ I) {f g : ℝ → ℝ}
    (hf : LocallyIntegrableOn f I) (hg : LocallyIntegrableOn g I) {c x : ℝ}
    (hc : c ∈ I) (hx : x ∈ I) :
    higherOrderMean n (f + g) c x = higherOrderMean n f c x + higherOrderMean n g c x := by
  by_cases hxc : x = c
  · simp [hxc]
  · simp only [higherOrderMean_of_ne hxc, Pi.add_apply, add_mul]
    rw [intervalIntegral.integral_add
      (intervalIntegrable_mul_sub_pow hI hf hc hx (n - 1))
      (intervalIntegrable_mul_sub_pow hI hg hc hx (n - 1)), mul_add]

/-- Subtraction commutes with `higherOrderMean` for functions locally integrable on a convex set
`I` containing `c` and `x`. -/
theorem higherOrderMean_sub (n : ℕ) {I : Set ℝ} (hI : Convex ℝ I) {f g : ℝ → ℝ}
    (hf : LocallyIntegrableOn f I) (hg : LocallyIntegrableOn g I) {c x : ℝ}
    (hc : c ∈ I) (hx : x ∈ I) :
    higherOrderMean n (f - g) c x = higherOrderMean n f c x - higherOrderMean n g c x := by
  rw [sub_eq_add_neg, higherOrderMean_add n hI hf hg.neg hc hx, higherOrderMean_neg,
    sub_eq_add_neg]

/-- Evaluation of `higherOrderMean` on the shifted linear function `t ↦ t - c` for `n ≥ 1`. -/
theorem higherOrderMean_id_sub {n : ℕ} (hn : 1 ≤ n) (c x : ℝ) :
    higherOrderMean n (fun t ↦ t - c) c x = (x - c) / ((n : ℝ) + 1) := by
  by_cases hx : x = c
  · simp [hx]
  · rw [higherOrderMean_of_ne hx]
    have hdecomp : ∀ t : ℝ,
        (t - c) * (x - t) ^ (n - 1) =
          (x - c) * (x - t) ^ (n - 1) - (x - t) ^ n := fun t ↦ by
      have hpow : (x - t) ^ n = (x - t) * (x - t) ^ (n - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hn]
        rw [pow_succ']
      rw [hpow]; ring
    simp_rw [hdecomp]
    have hint1 : IntervalIntegrable (fun t : ℝ ↦ (x - c) * (x - t) ^ (n - 1)) volume c x :=
      (by fun_prop : Continuous fun t : ℝ ↦ (x - c) * (x - t) ^ (n - 1)).intervalIntegrable c x
    have hint2 : IntervalIntegrable (fun t : ℝ ↦ (x - t) ^ n) volume c x :=
      (by fun_prop : Continuous fun t : ℝ ↦ (x - t) ^ n).intervalIntegrable c x
    rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul,
      intervalIntegral_sub_pow, intervalIntegral_sub_pow]
    have hn_eq : n - 1 + 1 = n := Nat.sub_add_cancel hn
    have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hn_eq
    rw [hn_eq, hcast]
    have hsub : x - c ≠ 0 := sub_ne_zero.mpr hx
    have hpow_ne : (x - c) ^ n ≠ 0 := pow_ne_zero n hsub
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hpow_ne, hn0, hn1]
    ring

/-- **Unit-interval representation of `higherOrderMean`**: for `n ≥ 1` and any `c, x ∈ ℝ`
(including `x = c`), `higherOrderMean n f c x` equals
`(n : ℝ) * ∫ u in (0 : ℝ)..1, f ((1 - u) * c + u * x) * (1 - u) ^ (n - 1)`. -/
theorem higherOrderMean_eq_unitIntervalIntegral {n : ℕ} (hn : 1 ≤ n) (f : ℝ → ℝ) (c x : ℝ) :
    higherOrderMean n f c x =
      (n : ℝ) * ∫ u in (0 : ℝ)..1, f ((1 - u) * c + u * x) * (1 - u) ^ (n - 1) := by
  by_cases hxc : x = c
  · subst hxc
    have hlin : ∀ u : ℝ, (1 - u) * x + u * x = x := fun u ↦ by ring
    simp_rw [higherOrderMean_self, hlin]
    rw [intervalIntegral.integral_const_mul, intervalIntegral_sub_pow]
    have hn_eq : n - 1 + 1 = n := Nat.sub_add_cancel hn
    have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hn_eq
    rw [hn_eq, hcast]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    norm_num
    field_simp [hn0]
  · rw [higherOrderMean_of_ne hxc]
    have hsub : x - c ≠ 0 := sub_ne_zero.mpr hxc
    have hpow_ne : (x - c) ^ n ≠ 0 := pow_ne_zero n hsub
    let G : ℝ → ℝ := fun t ↦ f t * (x - t) ^ (n - 1)
    have hcomp := intervalIntegral.integral_comp_add_mul (a := (0 : ℝ)) (b := 1) G hsub c
    simp only [mul_zero, add_zero, mul_one, smul_eq_mul] at hcomp
    have hrew : (∫ u in (0 : ℝ)..1, G (c + (x - c) * u)) =
        (x - c) ^ (n - 1) *
          ∫ u in (0 : ℝ)..1, f ((1 - u) * c + u * x) * (1 - u) ^ (n - 1) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      dsimp only [G]
      have harg : c + (x - c) * u = (1 - u) * c + u * x := by ring
      have hdiff : x - ((1 - u) * c + u * x) = (x - c) * (1 - u) := by ring
      rw [harg, hdiff, mul_pow]
      ring
    have hcx : c + (x - c) = x := by ring
    rw [hcx, hrew] at hcomp
    have hpow_succ : (x - c) ^ n = (x - c) * (x - c) ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn]
      rw [pow_succ']
    have hint_eq : (∫ t in c..x, G t) =
        (x - c) ^ n * ∫ u in (0 : ℝ)..1, f ((1 - u) * c + u * x) * (1 - u) ^ (n - 1) := by
      have hmul := congr_arg ((x - c) * ·) hcomp
      have hrhs_cancel : (x - c) * ((x - c)⁻¹ * ∫ t in c..x, G t) = ∫ t in c..x, G t := by
        rw [← mul_assoc, mul_inv_cancel₀ hsub, one_mul]
      change (x - c) * ((x - c) ^ (n - 1) *
          ∫ u in (0 : ℝ)..1, f ((1 - u) * c + u * x) * (1 - u) ^ (n - 1)) =
        (x - c) * ((x - c)⁻¹ * ∫ t in c..x, G t) at hmul
      rw [hrhs_cancel] at hmul
      rw [← hmul, hpow_succ, mul_assoc]
    dsimp only [G] at hint_eq
    rw [hint_eq]
    field_simp [hpow_ne]

private lemma intervalIntegrable_unitInterval_kernel {I : Set ℝ} (hI : Convex ℝ I) {f : ℝ → ℝ}
    (hf : LocallyIntegrableOn f I) {c x : ℝ} (hc : c ∈ I) (hx : x ∈ I) (m : ℕ) :
    IntervalIntegrable (fun u : ℝ ↦ f ((1 - u) * c + u * x) * (1 - u) ^ m) volume 0 1 := by
  by_cases hxc : x = c
  · subst hxc
    have hlin : (fun u : ℝ ↦ f ((1 - u) * x + u * x) * (1 - u) ^ m) =
        fun u : ℝ ↦ f x * (1 - u) ^ m := by
      ext u; congr 1; congr 1; ring
    rw [hlin]
    exact (by fun_prop : Continuous fun u : ℝ ↦ f x * (1 - u) ^ m).intervalIntegrable 0 1
  · have hsub : x - c ≠ 0 := sub_ne_zero.mpr hxc
    have hint : IntervalIntegrable (fun t ↦ f t * (x - t) ^ m) volume c x :=
      intervalIntegrable_mul_sub_pow hI hf hc hx m
    have h1 : IntervalIntegrable (fun v ↦ f (c + v) * (x - (c + v)) ^ m) volume 0 (x - c) := by
      simpa [sub_self] using hint.comp_add_left c
    have h2 : IntervalIntegrable
        (fun u ↦ f (c + (x - c) * u) * (x - (c + (x - c) * u)) ^ m) volume 0 1 := by
      simpa [zero_div, div_self hsub] using h1.comp_mul_left (c := x - c)
    have hpow_ne : (x - c) ^ m ≠ 0 := pow_ne_zero m hsub
    have h3 := h2.const_mul ((x - c) ^ m)⁻¹
    refine h3.congr fun u _ ↦ ?_
    have harg : c + (x - c) * u = (1 - u) * c + u * x := by ring
    have hdiff : x - ((1 - u) * c + u * x) = (x - c) * (1 - u) := by ring
    rw [harg, hdiff, mul_pow]
    field_simp [hpow_ne]

private lemma integrableOn_unitInterval_kernel {I : Set ℝ} (hI : Convex ℝ I) {f : ℝ → ℝ}
    (hf : LocallyIntegrableOn f I) {c x : ℝ} (hc : c ∈ I) (hx : x ∈ I) (m : ℕ) :
    IntegrableOn (fun u : ℝ ↦ f ((1 - u) * c + u * x) * (1 - u) ^ m) (Set.Icc 0 1) :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le (zero_le_one' ℝ)).mp
    (intervalIntegrable_unitInterval_kernel hI hf hc hx m)

private lemma setIntegral_Ioo_pos_real {a b : ℝ} (hab : a < b) {ψ : ℝ → ℝ}
    (hψ_int : IntegrableOn ψ (Set.Ioo a b))
    (hψ_pos : ∀ᵐ t ∂volume.restrict (Set.Ioo a b), 0 < ψ t) :
    0 < ∫ t in Set.Ioo a b, ψ t := by
  have hpre : ((↑) : ℝ → EReal) ⁻¹' Set.Ioo (a : EReal) (b : EReal) = Set.Ioo a b := by
    ext t; simp
  simpa [hpre] using setIntegral_preimage_Ioo_pos (g := fun z : EReal ↦ ψ z.toReal)
    (EReal.coe_lt_coe_iff.mpr hab) (by simpa [hpre] using hψ_int) (by simpa [hpre] using hψ_pos)

private lemma locallyIntegrableOn_of_integrableOn_Icc {I : Set ℝ} {f : ℝ → ℝ}
    (h_Icc : ∀ ⦃a b : ℝ⦄, a ∈ I → b ∈ I → a < b → IntegrableOn f (Set.Icc a b)) :
    LocallyIntegrableOn f I := by
  intro x hx
  have hsing : ∀ z : ℝ, IntegrableOn f {z} := fun z ↦ by
    have hv : volume ({z} : Set ℝ) < ⊤ := by simp
    exact integrableOn_singleton (x := z) (hx := hv)
  by_cases hL : ∃ a ∈ I, a < x
  · rcases hL with ⟨a, haI, hax⟩
    by_cases hR : ∃ b ∈ I, x < b
    · rcases hR with ⟨b, hbI, hxb⟩
      exact ⟨Set.Icc a b, mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hax hxb),
        h_Icc haI hbI (hax.trans hxb)⟩
    · push Not at hR
      refine ⟨Set.Icc a x, ?_, h_Icc haI hx hax⟩
      rw [mem_nhdsWithin]
      exact ⟨Set.Ioi a, isOpen_Ioi, hax, fun y ⟨hy_gt, hyI⟩ ↦ ⟨hy_gt.le, hR y hyI⟩⟩
  · push Not at hL
    by_cases hR : ∃ b ∈ I, x < b
    · rcases hR with ⟨b, hbI, hxb⟩
      refine ⟨Set.Icc x b, ?_, h_Icc hx hbI hxb⟩
      rw [mem_nhdsWithin]
      exact ⟨Set.Iio b, isOpen_Iio, hxb, fun y ⟨hy_lt, hyI⟩ ↦ ⟨hL y hyI, hy_lt.le⟩⟩
    · push Not at hR
      refine ⟨{x}, ?_, hsing x⟩
      rw [mem_nhdsWithin]
      exact ⟨Set.univ, isOpen_univ, trivial,
        fun y ⟨_, hyI⟩ ↦ Set.mem_singleton_iff.mpr (le_antisymm (hR y hyI) (hL y hyI))⟩

end HigherOrderMeanBasic

end PaperLib.MeasureTheory

/-! ### 2. Local integrability of convex and concave functions on real intervals -/

namespace PaperLib

section ConvexLocallyIntegrable

/-- Every convex function `f : ℝ → ℝ` on a real interval `I` is locally Lebesgue integrable on
`I`. -/
theorem ConvexOn.locallyIntegrableOn {I : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ I f) :
    LocallyIntegrableOn f I := by
  refine MeasureTheory.locallyIntegrableOn_of_integrableOn_Icc fun a b haI hbI _ ↦ ?_
  have hIcc_sub : Set.Icc a b ⊆ I := hf.1.ordConnected.out haI hbI
  have hIoo_int : Set.Ioo a b ⊆ interior I :=
    interior_maximal (Set.Ioo_subset_Icc_self.trans hIcc_sub) isOpen_Ioo
  have hcont_Ioo : ContinuousOn f (Set.Ioo a b) := hf.continuousOn_interior.mono hIoo_int
  have haesm_Ioo : AEStronglyMeasurable f (volume.restrict (Set.Ioo a b)) :=
    hcont_Ioo.aestronglyMeasurable measurableSet_Ioo
  have haesm_Icc : AEStronglyMeasurable f (volume.restrict (Set.Icc a b)) := by
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc] at haesm_Ioo
  set m := (a + b) / 2
  set M := max (f a) (f b)
  set C := max |M| |2 * f m - M|
  have hbdd : ∀ t ∈ Set.Icc a b, ‖f t‖ ≤ C := by
    intro t ht
    have hup : f t ≤ M := hf.le_max_of_mem_Icc haI hbI ht
    set t' := 2 * m - t
    have ht'_Icc : t' ∈ Set.Icc a b :=
      ⟨by dsimp [t', m]; linarith [ht.2], by dsimp [t', m]; linarith [ht.1]⟩
    have ht'I : t' ∈ I := hIcc_sub ht'_Icc
    have ht'_up : f t' ≤ M := hf.le_max_of_mem_Icc haI hbI ht'_Icc
    have hmid : (1 / 2 : ℝ) • t + (1 / 2 : ℝ) • t' = m := by
      simp only [smul_eq_mul, t']; ring
    have hconv_m := hf.2 (hIcc_sub ht) ht'I (by positivity : (0 : ℝ) ≤ 1 / 2)
      (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [hmid] at hconv_m
    simp only [smul_eq_mul] at hconv_m
    have _hlo : 2 * f m - M ≤ f t := by linarith
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨?_, ?_⟩
    · have h1 : -C ≤ -|2 * f m - M| := neg_le_neg (le_max_right |M| |2 * f m - M|)
      have h2 : -|2 * f m - M| ≤ 2 * f m - M := neg_abs_le (2 * f m - M)
      linarith
    · exact hup.trans ((le_abs_self M).trans (le_max_left |M| |2 * f m - M|))
  exact IntegrableOn.of_bound measure_Icc_lt_top haesm_Icc C
    (ae_restrict_of_forall_mem measurableSet_Icc hbdd)

/-- Every concave function `f : ℝ → ℝ` on a real interval `I` is locally Lebesgue integrable on
`I`. -/
theorem ConcaveOn.locallyIntegrableOn {I : Set ℝ} {f : ℝ → ℝ} (hf : ConcaveOn ℝ I f) :
    LocallyIntegrableOn f I :=
  locallyIntegrableOn_neg_iff.mp (ConvexOn.locallyIntegrableOn hf.neg)

end ConvexLocallyIntegrable

end PaperLib

/-! ### 3. Monotonicity, convexity, and secant monotonicity of higher-order means -/

namespace PaperLib.MeasureTheory

section HigherOrderMeanMonotonicity

private lemma volume_preimage_affine_eq_zero {N : Set ℝ} (hN : volume N = 0)
    {c x : ℝ} (hxc : x ≠ c) :
    volume ((fun u : ℝ ↦ (1 - u) * c + u * x) ⁻¹' N) = 0 := by
  have hsub : x - c ≠ 0 := sub_ne_zero.mpr hxc
  have hrew : (fun u : ℝ ↦ (1 - u) * c + u * x) = (c + ·) ∘ ((x - c) * ·) := by
    ext u; simp [Function.comp_apply]; ring
  rw [hrew, Set.preimage_comp, Real.volume_preimage_mul_left hsub, measure_preimage_add, hN,
    mul_zero]

/-- **Monotonicity of `higherOrderMean` from almost-everywhere monotonicity (`MonotoneOn`)**:
if `n ≥ 1`, `I ⊆ ℝ` is convex, `c ∈ I`, `f` is locally integrable on `I`, and `f` is monotone on
`I \ N` for a null set `N`, then `higherOrderMean n f c` is monotone on `I \ {c}`. -/
theorem monotoneOn_higherOrderMean_of_ae_monotoneOn {n : ℕ} (hn : 1 ≤ n) {I : Set ℝ}
    (hI : Convex ℝ I) {c : ℝ} (hc : c ∈ I) {f : ℝ → ℝ} (hf : LocallyIntegrableOn f I)
    (hmono : ∃ N : Set ℝ, volume N = 0 ∧ MonotoneOn f (I \ N)) :
    MonotoneOn (higherOrderMean n f c) (I \ {c}) := by
  rcases hmono with ⟨N, hN, hf_mono⟩
  intro x₁ ⟨hx₁I, hx₁c⟩ x₂ ⟨hx₂I, hx₂c⟩ hx_le
  rcases eq_or_lt_of_le hx_le with rfl | _hx_lt
  · exact le_rfl
  rw [higherOrderMean_eq_unitIntervalIntegral hn f c x₁,
    higherOrderMean_eq_unitIntervalIntegral hn f c x₂]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
  have hint₁ := integrableOn_unitInterval_kernel hI hf hc hx₁I (n - 1)
  have hint₂ := integrableOn_unitInterval_kernel hI hf hc hx₂I (n - 1)
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
  have hnull₁ : ∀ᵐ u ∂volume, u ∉ (fun u : ℝ ↦ (1 - u) * c + u * x₁) ⁻¹' N :=
    compl_mem_ae_iff.mpr (volume_preimage_affine_eq_zero hN hx₁c)
  have hnull₂ : ∀ᵐ u ∂volume, u ∉ (fun u : ℝ ↦ (1 - u) * c + u * x₂) ⁻¹' N :=
    compl_mem_ae_iff.mpr (volume_preimage_affine_eq_zero hN hx₂c)
  refine setIntegral_mono_ae_restrict hint₁ hint₂ ?_
  rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
  filter_upwards [hnull₁, hnull₂] with u hu₁ hu₂ hu_Icc
  have hp₁ : (1 - u) * c + u * x₁ ∈ I \ N :=
    ⟨hI hc hx₁I (sub_nonneg.mpr hu_Icc.2) hu_Icc.1 (by ring), hu₁⟩
  have hp₂ : (1 - u) * c + u * x₂ ∈ I \ N :=
    ⟨hI hc hx₂I (sub_nonneg.mpr hu_Icc.2) hu_Icc.1 (by ring), hu₂⟩
  have hle_pt : (1 - u) * c + u * x₁ ≤ (1 - u) * c + u * x₂ := by nlinarith [hu_Icc.1]
  exact mul_le_mul_of_nonneg_right (hf_mono hp₁ hp₂ hle_pt)
    (pow_nonneg (sub_nonneg.mpr hu_Icc.2) _)

/-- **Strict monotonicity of `higherOrderMean` from almost-everywhere strict monotonicity
(`StrictMonoOn`)**. -/
theorem strictMonoOn_higherOrderMean_of_ae_strictMonoOn {n : ℕ} (hn : 1 ≤ n) {I : Set ℝ}
    (hI : Convex ℝ I) {c : ℝ} (hc : c ∈ I) {f : ℝ → ℝ} (hf : LocallyIntegrableOn f I)
    (hmono : ∃ N : Set ℝ, volume N = 0 ∧ StrictMonoOn f (I \ N)) :
    StrictMonoOn (higherOrderMean n f c) (I \ {c}) := by
  rcases hmono with ⟨N, hN, hf_mono⟩
  intro x₁ ⟨hx₁I, hx₁c⟩ x₂ ⟨hx₂I, hx₂c⟩ hx_lt
  rw [higherOrderMean_eq_unitIntervalIntegral hn f c x₁,
    higherOrderMean_eq_unitIntervalIntegral hn f c x₂]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  refine mul_lt_mul_of_pos_left ?_ hn_pos
  have hint₁ : IntegrableOn
      (fun u : ℝ ↦ f ((1 - u) * c + u * x₁) * (1 - u) ^ (n - 1)) (Set.Ioo 0 1) :=
    (integrableOn_unitInterval_kernel hI hf hc hx₁I (n - 1)).mono_set Set.Ioo_subset_Icc_self
  have hint₂ : IntegrableOn
      (fun u : ℝ ↦ f ((1 - u) * c + u * x₂) * (1 - u) ^ (n - 1)) (Set.Ioo 0 1) :=
    (integrableOn_unitInterval_kernel hI hf hc hx₂I (n - 1)).mono_set Set.Ioo_subset_Icc_self
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, ← sub_pos,
    ← integral_sub hint₂ hint₁]
  have hnull₁ : ∀ᵐ u ∂volume, u ∉ (fun u : ℝ ↦ (1 - u) * c + u * x₁) ⁻¹' N :=
    compl_mem_ae_iff.mpr (volume_preimage_affine_eq_zero hN hx₁c)
  have hnull₂ : ∀ᵐ u ∂volume, u ∉ (fun u : ℝ ↦ (1 - u) * c + u * x₂) ⁻¹' N :=
    compl_mem_ae_iff.mpr (volume_preimage_affine_eq_zero hN hx₂c)
  refine setIntegral_Ioo_pos_real zero_lt_one (hint₂.sub hint₁) ?_
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hnull₁, hnull₂] with u hu₁ hu₂ hu_Ioo
  have hp₁ : (1 - u) * c + u * x₁ ∈ I \ N :=
    ⟨hI hc hx₁I (sub_nonneg.mpr hu_Ioo.2.le) hu_Ioo.1.le (by ring), hu₁⟩
  have hp₂ : (1 - u) * c + u * x₂ ∈ I \ N :=
    ⟨hI hc hx₂I (sub_nonneg.mpr hu_Ioo.2.le) hu_Ioo.1.le (by ring), hu₂⟩
  have hlt_pt : (1 - u) * c + u * x₁ < (1 - u) * c + u * x₂ := by nlinarith [hu_Ioo.1]
  have hw_pos : 0 < (1 - u) ^ (n - 1) := pow_pos (sub_pos.mpr hu_Ioo.2) _
  exact sub_pos.mpr (mul_lt_mul_of_pos_right (hf_mono hp₁ hp₂ hlt_pt) hw_pos)

/-- **Antitonicity of `higherOrderMean` from almost-everywhere antitonicity (`AntitoneOn`)**. -/
theorem antitoneOn_higherOrderMean_of_ae_antitoneOn {n : ℕ} (hn : 1 ≤ n) {I : Set ℝ}
    (hI : Convex ℝ I) {c : ℝ} (hc : c ∈ I) {f : ℝ → ℝ} (hf : LocallyIntegrableOn f I)
    (hanti : ∃ N : Set ℝ, volume N = 0 ∧ AntitoneOn f (I \ N)) :
    AntitoneOn (higherOrderMean n f c) (I \ {c}) := by
  rcases hanti with ⟨N, hN, hf_anti⟩
  have h := monotoneOn_higherOrderMean_of_ae_monotoneOn hn hI hc hf.neg ⟨N, hN, hf_anti.neg⟩
  intro x₁ hx₁ x₂ hx₂ hle
  simpa [higherOrderMean_neg] using h hx₁ hx₂ hle

/-- **Strict antitonicity of `higherOrderMean` from almost-everywhere strict antitonicity
(`StrictAntiOn`)**. -/
theorem strictAntiOn_higherOrderMean_of_ae_strictAntiOn {n : ℕ} (hn : 1 ≤ n) {I : Set ℝ}
    (hI : Convex ℝ I) {c : ℝ} (hc : c ∈ I) {f : ℝ → ℝ} (hf : LocallyIntegrableOn f I)
    (hanti : ∃ N : Set ℝ, volume N = 0 ∧ StrictAntiOn f (I \ N)) :
    StrictAntiOn (higherOrderMean n f c) (I \ {c}) := by
  rcases hanti with ⟨N, hN, hf_anti⟩
  have h := strictMonoOn_higherOrderMean_of_ae_strictMonoOn hn hI hc hf.neg ⟨N, hN, hf_anti.neg⟩
  intro x₁ hx₁ x₂ hx₂ hlt
  simpa [higherOrderMean_neg] using h hx₁ hx₂ hlt

private lemma locallyIntegrableOn_of_monotoneOn_interval {I : Set ℝ} (hI : Convex ℝ I)
    {f : ℝ → ℝ} (hf : MonotoneOn f I) :
    LocallyIntegrableOn f I :=
  locallyIntegrableOn_of_integrableOn_Icc fun _ _ haI hbI _ ↦
    (hf.mono (hI.ordConnected.out haI hbI)).integrableOn_isCompact isCompact_Icc

/-- **Everywhere monotonicity of `higherOrderMean` on `I` (`MonotoneOn`)**: if `f` is monotone on a
convex set `I ⊆ ℝ` and `c ∈ I`, then `higherOrderMean n f c` (with value `f c` at `c`) is monotone
on all of `I`. -/
theorem monotoneOn_higherOrderMean {n : ℕ} (hn : 1 ≤ n) {I : Set ℝ} (hI : Convex ℝ I)
    {c : ℝ} (hc : c ∈ I) {f : ℝ → ℝ} (hf : MonotoneOn f I) :
    MonotoneOn (higherOrderMean n f c) I := by
  have hf_int : LocallyIntegrableOn f I := locallyIntegrableOn_of_monotoneOn_interval hI hf
  intro x₁ hx₁I x₂ hx₂I hx_le
  rw [higherOrderMean_eq_unitIntervalIntegral hn f c x₁,
    higherOrderMean_eq_unitIntervalIntegral hn f c x₂]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
  have hint₁ := intervalIntegrable_unitInterval_kernel hI hf_int hc hx₁I (n - 1)
  have hint₂ := intervalIntegrable_unitInterval_kernel hI hf_int hc hx₂I (n - 1)
  refine intervalIntegral.integral_mono_on zero_le_one hint₁ hint₂ fun u hu ↦ ?_
  have hp₁ : (1 - u) * c + u * x₁ ∈ I := hI hc hx₁I (sub_nonneg.mpr hu.2) hu.1 (by ring)
  have hp₂ : (1 - u) * c + u * x₂ ∈ I := hI hc hx₂I (sub_nonneg.mpr hu.2) hu.1 (by ring)
  exact mul_le_mul_of_nonneg_right (hf hp₁ hp₂ (by nlinarith [hu.1]))
    (pow_nonneg (sub_nonneg.mpr hu.2) _)

/-- **Everywhere strict monotonicity of `higherOrderMean` on `I` (`StrictMonoOn`)**: if `f` is
strictly monotone on a convex set `I ⊆ ℝ` and `c ∈ I`, then `higherOrderMean n f c` is strictly
monotone on all of `I`. -/
theorem strictMonoOn_higherOrderMean {n : ℕ} (hn : 1 ≤ n) {I : Set ℝ} (hI : Convex ℝ I)
    {c : ℝ} (hc : c ∈ I) {f : ℝ → ℝ} (hf : StrictMonoOn f I) :
    StrictMonoOn (higherOrderMean n f c) I := by
  have hf_int : LocallyIntegrableOn f I :=
    locallyIntegrableOn_of_monotoneOn_interval hI hf.monotoneOn
  intro x₁ hx₁I x₂ hx₂I hx_lt
  rw [higherOrderMean_eq_unitIntervalIntegral hn f c x₁,
    higherOrderMean_eq_unitIntervalIntegral hn f c x₂]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  refine mul_lt_mul_of_pos_left ?_ hn_pos
  have hint₁ : IntegrableOn
      (fun u : ℝ ↦ f ((1 - u) * c + u * x₁) * (1 - u) ^ (n - 1)) (Set.Ioo 0 1) :=
    (integrableOn_unitInterval_kernel hI hf_int hc hx₁I (n - 1)).mono_set Set.Ioo_subset_Icc_self
  have hint₂ : IntegrableOn
      (fun u : ℝ ↦ f ((1 - u) * c + u * x₂) * (1 - u) ^ (n - 1)) (Set.Ioo 0 1) :=
    (integrableOn_unitInterval_kernel hI hf_int hc hx₂I (n - 1)).mono_set Set.Ioo_subset_Icc_self
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, ← sub_pos,
    ← integral_sub hint₂ hint₁]
  refine setIntegral_Ioo_pos_real zero_lt_one (hint₂.sub hint₁) ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ ?_
  have hp₁ : (1 - u) * c + u * x₁ ∈ I := hI hc hx₁I (sub_nonneg.mpr hu.2.le) hu.1.le (by ring)
  have hp₂ : (1 - u) * c + u * x₂ ∈ I := hI hc hx₂I (sub_nonneg.mpr hu.2.le) hu.1.le (by ring)
  have hlt_pt : (1 - u) * c + u * x₁ < (1 - u) * c + u * x₂ := by nlinarith [hu.1]
  exact sub_pos.mpr (mul_lt_mul_of_pos_right (hf hp₁ hp₂ hlt_pt)
    (pow_pos (sub_pos.mpr hu.2) _))

/-- **Everywhere antitonicity of `higherOrderMean` on `I` (`AntitoneOn`)**. -/
theorem antitoneOn_higherOrderMean {n : ℕ} (hn : 1 ≤ n) {I : Set ℝ} (hI : Convex ℝ I)
    {c : ℝ} (hc : c ∈ I) {f : ℝ → ℝ} (hf : AntitoneOn f I) :
    AntitoneOn (higherOrderMean n f c) I := by
  have h := monotoneOn_higherOrderMean hn hI hc hf.neg
  intro x₁ hx₁ x₂ hx₂ hle
  simpa [higherOrderMean_neg] using h hx₁ hx₂ hle

/-- **Everywhere strict antitonicity of `higherOrderMean` on `I` (`StrictAntiOn`)**. -/
theorem strictAntiOn_higherOrderMean {n : ℕ} (hn : 1 ≤ n) {I : Set ℝ} (hI : Convex ℝ I)
    {c : ℝ} (hc : c ∈ I) {f : ℝ → ℝ} (hf : StrictAntiOn f I) :
    StrictAntiOn (higherOrderMean n f c) I := by
  have h := strictMonoOn_higherOrderMean hn hI hc hf.neg
  intro x₁ hx₁ x₂ hx₂ hlt
  simpa [higherOrderMean_neg] using h hx₁ hx₂ hlt

end HigherOrderMeanMonotonicity

end PaperLib.MeasureTheory

namespace PaperLib

section HigherOrderMeanConvexity

/-- **Convexity of `higherOrderMean`**: if `f : ℝ → ℝ` is convex on `I ⊆ ℝ`, `c ∈ I`, and `n ≥ 1`,
then `higherOrderMean n f c` (extended by `f c` at `c`) is convex on all of `I`. -/
theorem ConvexOn.higherOrderMean {I : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ I f) {n : ℕ}
    (hn : 1 ≤ n) {c : ℝ} (hc : c ∈ I) :
    ConvexOn ℝ I (MeasureTheory.higherOrderMean n f c) := by
  have hf_int : LocallyIntegrableOn f I := ConvexOn.locallyIntegrableOn hf
  refine ⟨hf.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hxy : a • x + b • y ∈ I := hf.1 hx hy ha hb hab
  simp only [smul_eq_mul] at hxy ⊢
  rw [MeasureTheory.higherOrderMean_eq_unitIntervalIntegral hn f c (a * x + b * y),
    MeasureTheory.higherOrderMean_eq_unitIntervalIntegral hn f c x,
    MeasureTheory.higherOrderMean_eq_unitIntervalIntegral hn f c y]
  have hint_z :=
    MeasureTheory.intervalIntegrable_unitInterval_kernel hf.1 hf_int hc hxy (n - 1)
  have hint_x :=
    MeasureTheory.intervalIntegrable_unitInterval_kernel hf.1 hf_int hc hx (n - 1)
  have hint_y :=
    MeasureTheory.intervalIntegrable_unitInterval_kernel hf.1 hf_int hc hy (n - 1)
  have hrhs : a * ((n : ℝ) * ∫ u in (0 : ℝ)..1, f ((1 - u) * c + u * x) * (1 - u) ^ (n - 1)) +
      b * ((n : ℝ) * ∫ u in (0 : ℝ)..1, f ((1 - u) * c + u * y) * (1 - u) ^ (n - 1)) =
      (n : ℝ) * ∫ u in (0 : ℝ)..1,
        (a * (f ((1 - u) * c + u * x) * (1 - u) ^ (n - 1)) +
          b * (f ((1 - u) * c + u * y) * (1 - u) ^ (n - 1))) := by
    rw [intervalIntegral.integral_add (hint_x.const_mul a) (hint_y.const_mul b),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    ring
  rw [hrhs]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
  refine intervalIntegral.integral_mono_on zero_le_one hint_z
      ((hint_x.const_mul a).add (hint_y.const_mul b)) fun u hu ↦ ?_
  have hp : (1 - u) * c + u * x ∈ I := hf.1 hc hx (sub_nonneg.mpr hu.2) hu.1 (by ring)
  have hq : (1 - u) * c + u * y ∈ I := hf.1 hc hy (sub_nonneg.mpr hu.2) hu.1 (by ring)
  have hcomb : (1 - u) * c + u * (a * x + b * y) =
      a * ((1 - u) * c + u * x) + b * ((1 - u) * c + u * y) := by
    calc (1 - u) * c + u * (a * x + b * y)
      _ = (a + b) * ((1 - u) * c) + u * (a * x + b * y) := by rw [hab, one_mul]
      _ = a * ((1 - u) * c + u * x) + b * ((1 - u) * c + u * y) := by ring
  have hconv_u := hf.2 hp hq ha hb hab
  simp only [smul_eq_mul] at hconv_u
  rw [hcomb]
  have hw : 0 ≤ (1 - u) ^ (n - 1) := pow_nonneg (sub_nonneg.mpr hu.2) _
  have hm := mul_le_mul_of_nonneg_right hconv_u hw
  linarith

/-- **Strict convexity of `higherOrderMean`**: if `f : ℝ → ℝ` is strictly convex on `I ⊆ ℝ`,
`c ∈ I`, and `n ≥ 1`, then `higherOrderMean n f c` is strictly convex on all of `I`. -/
theorem StrictConvexOn.higherOrderMean {I : Set ℝ} {f : ℝ → ℝ} (hf : StrictConvexOn ℝ I f)
    {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : c ∈ I) :
    StrictConvexOn ℝ I (MeasureTheory.higherOrderMean n f c) := by
  have hf_int : LocallyIntegrableOn f I := ConvexOn.locallyIntegrableOn hf.convexOn
  refine ⟨hf.1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hcomb_mem : a • x + b • y ∈ I := hf.1 hx hy ha.le hb.le hab
  simp only [smul_eq_mul] at hcomb_mem ⊢
  rw [MeasureTheory.higherOrderMean_eq_unitIntervalIntegral hn f c (a * x + b * y),
    MeasureTheory.higherOrderMean_eq_unitIntervalIntegral hn f c x,
    MeasureTheory.higherOrderMean_eq_unitIntervalIntegral hn f c y]
  have hint_z : IntegrableOn
      (fun u : ℝ ↦ f ((1 - u) * c + u * (a * x + b * y)) * (1 - u) ^ (n - 1)) (Set.Ioo 0 1) :=
    (MeasureTheory.integrableOn_unitInterval_kernel hf.1 hf_int hc hcomb_mem (n - 1)).mono_set
      Set.Ioo_subset_Icc_self
  have hint_x : IntegrableOn
      (fun u : ℝ ↦ f ((1 - u) * c + u * x) * (1 - u) ^ (n - 1)) (Set.Ioo 0 1) :=
    (MeasureTheory.integrableOn_unitInterval_kernel hf.1 hf_int hc hx (n - 1)).mono_set
      Set.Ioo_subset_Icc_self
  have hint_y : IntegrableOn
      (fun u : ℝ ↦ f ((1 - u) * c + u * y) * (1 - u) ^ (n - 1)) (Set.Ioo 0 1) :=
    (MeasureTheory.integrableOn_unitInterval_kernel hf.1 hf_int hc hy (n - 1)).mono_set
      Set.Ioo_subset_Icc_self
  let rhsFun : ℝ → ℝ :=
    (fun u ↦ a * (f ((1 - u) * c + u * x) * (1 - u) ^ (n - 1))) +
      fun u ↦ b * (f ((1 - u) * c + u * y) * (1 - u) ^ (n - 1))
  have hint_rhs : IntegrableOn rhsFun (Set.Ioo 0 1) :=
    (hint_x.const_mul a).add (hint_y.const_mul b)
  have hrhs : a * ((n : ℝ) * ∫ u in (0 : ℝ)..1, f ((1 - u) * c + u * x) * (1 - u) ^ (n - 1)) +
      b * ((n : ℝ) * ∫ u in (0 : ℝ)..1, f ((1 - u) * c + u * y) * (1 - u) ^ (n - 1)) =
      (n : ℝ) * ∫ u in Set.Ioo (0 : ℝ) 1, rhsFun u := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    dsimp only [rhsFun, Pi.add_apply]
    rw [integral_add (hint_x.const_mul a) (hint_y.const_mul b),
      integral_const_mul, integral_const_mul]
    ring
  rw [hrhs, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  refine mul_lt_mul_of_pos_left ?_ hn_pos
  rw [← sub_pos, ← integral_sub hint_rhs hint_z]
  refine MeasureTheory.setIntegral_Ioo_pos_real zero_lt_one (hint_rhs.sub hint_z) ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ ?_
  dsimp only [Pi.sub_apply, rhsFun, Pi.add_apply]
  have hp : (1 - u) * c + u * x ∈ I := hf.1 hc hx (sub_nonneg.mpr hu.2.le) hu.1.le (by ring)
  have hq : (1 - u) * c + u * y ∈ I := hf.1 hc hy (sub_nonneg.mpr hu.2.le) hu.1.le (by ring)
  have hpq_ne : (1 - u) * c + u * x ≠ (1 - u) * c + u * y := by
    intro heq
    have hux : u * (x - y) = 0 := by linarith
    rcases mul_eq_zero.mp hux with hu0 | hxy0
    · linarith [hu.1]
    · exact hxy (sub_eq_zero.mp hxy0)
  have hcomb : (1 - u) * c + u * (a * x + b * y) =
      a * ((1 - u) * c + u * x) + b * ((1 - u) * c + u * y) := by
    calc (1 - u) * c + u * (a * x + b * y)
      _ = (a + b) * ((1 - u) * c) + u * (a * x + b * y) := by rw [hab, one_mul]
      _ = a * ((1 - u) * c + u * x) + b * ((1 - u) * c + u * y) := by ring
  have hstrict := hf.2 hp hq hpq_ne ha hb hab
  simp only [smul_eq_mul] at hstrict
  rw [hcomb]
  have hw : 0 < (1 - u) ^ (n - 1) := pow_pos (sub_pos.mpr hu.2) _
  have hm := mul_lt_mul_of_pos_right hstrict hw
  linarith

/-- **Concavity of `higherOrderMean`**: if `f : ℝ → ℝ` is concave on `I ⊆ ℝ`, `c ∈ I`, and
`n ≥ 1`, then `higherOrderMean n f c` is concave on all of `I`. -/
theorem ConcaveOn.higherOrderMean {I : Set ℝ} {f : ℝ → ℝ} (hf : ConcaveOn ℝ I f) {n : ℕ}
    (hn : 1 ≤ n) {c : ℝ} (hc : c ∈ I) :
    ConcaveOn ℝ I (MeasureTheory.higherOrderMean n f c) := by
  rw [← neg_convexOn_iff]
  exact (ConvexOn.higherOrderMean hf.neg hn hc).congr fun x _ ↦ by
    simp [MeasureTheory.higherOrderMean_neg]

/-- **Strict concavity of `higherOrderMean`**: if `f : ℝ → ℝ` is strictly concave on `I ⊆ ℝ`,
`c ∈ I`, and `n ≥ 1`, then `higherOrderMean n f c` is strictly concave on all of `I`. -/
theorem StrictConcaveOn.higherOrderMean {I : Set ℝ} {f : ℝ → ℝ} (hf : StrictConcaveOn ℝ I f)
    {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : c ∈ I) :
    StrictConcaveOn ℝ I (MeasureTheory.higherOrderMean n f c) := by
  rw [← neg_strictConvexOn_iff]
  exact (StrictConvexOn.higherOrderMean hf.neg hn hc).congr fun x _ ↦ by
    simp [MeasureTheory.higherOrderMean_neg]

/-- **Anchored secant monotonicity of `higherOrderMean` (`ConvexOn`)**: if `f` is convex on `I`,
`c ∈ I`, and `n ≥ 1`, then `x ↦ (higherOrderMean n f c x - f c) / (x - c)` is monotone on
`I \ {c}`. -/
theorem ConvexOn.monotoneOn_higherOrderMean_secant {I : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ I f)
    {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : c ∈ I) :
    MonotoneOn (fun x ↦ (MeasureTheory.higherOrderMean n f c x - f c) / (x - c)) (I \ {c}) := by
  have hM := ConvexOn.higherOrderMean hf hn hc
  intro x ⟨hxI, hxc⟩ y ⟨hyI, hyc⟩ hxy
  simpa [MeasureTheory.higherOrderMean_self] using hM.secant_mono hc hxI hyI hxc hyc hxy

/-- **Strict anchored secant monotonicity of `higherOrderMean` (`StrictConvexOn`)**. -/
theorem StrictConvexOn.strictMonoOn_higherOrderMean_secant {I : Set ℝ} {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ I f) {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : c ∈ I) :
    StrictMonoOn (fun x ↦ (MeasureTheory.higherOrderMean n f c x - f c) / (x - c)) (I \ {c}) := by
  have hM := StrictConvexOn.higherOrderMean hf hn hc
  intro x ⟨hxI, hxc⟩ y ⟨hyI, hyc⟩ hxy
  simpa [MeasureTheory.higherOrderMean_self] using hM.secant_strict_mono hc hxI hyI hxc hyc hxy

/-- **Anchored secant antitonicity of `higherOrderMean` (`ConcaveOn`)**. -/
theorem ConcaveOn.antitoneOn_higherOrderMean_secant {I : Set ℝ} {f : ℝ → ℝ}
    (hf : ConcaveOn ℝ I f) {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : c ∈ I) :
    AntitoneOn (fun x ↦ (MeasureTheory.higherOrderMean n f c x - f c) / (x - c)) (I \ {c}) := by
  have h := ConvexOn.monotoneOn_higherOrderMean_secant hf.neg hn hc
  intro x hx y hy hxy
  have hle := h hx hy hxy
  simp only [Pi.neg_apply, MeasureTheory.higherOrderMean_neg] at hle
  have h1 : (-MeasureTheory.higherOrderMean n f c x - -f c) / (x - c) =
      -((MeasureTheory.higherOrderMean n f c x - f c) / (x - c)) := by ring
  have h2 : (-MeasureTheory.higherOrderMean n f c y - -f c) / (y - c) =
      -((MeasureTheory.higherOrderMean n f c y - f c) / (y - c)) := by ring
  linarith

/-- **Strict anchored secant antitonicity of `higherOrderMean` (`StrictConcaveOn`)**. -/
theorem StrictConcaveOn.strictAntiOn_higherOrderMean_secant {I : Set ℝ} {f : ℝ → ℝ}
    (hf : StrictConcaveOn ℝ I f) {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : c ∈ I) :
    StrictAntiOn (fun x ↦ (MeasureTheory.higherOrderMean n f c x - f c) / (x - c)) (I \ {c}) := by
  have hM := StrictConcaveOn.higherOrderMean hf hn hc
  intro x ⟨hxI, hxc⟩ y ⟨hyI, hyc⟩ hxy
  simpa [MeasureTheory.higherOrderMean_self] using hM.secant_strict_mono hc hxI hyI hxc hyc hxy

end HigherOrderMeanConvexity

end PaperLib

/-! ### 4. Radial ball integrals in `EuclideanSpace ℝ (Fin n)` -/

namespace PaperLib.EuclideanSpace

section RadialBall

private lemma nontrivial_euclideanSpace_fin {n : ℕ} (hn : 1 ≤ n) :
    Nontrivial (EuclideanSpace ℝ (Fin n)) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  infer_instance

private lemma measureReal_unitBall_mul_dim {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) =
      2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hhalf_pos : (0 : ℝ) < (n : ℝ) / 2 := div_pos hn_pos zero_lt_two
  have hgamma_pos : 0 < Real.Gamma ((n : ℝ) / 2) := Real.Gamma_pos_of_pos hhalf_pos
  have hgamma_succ : Real.Gamma ((n : ℝ) / 2 + 1) = ((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2) :=
    Real.Gamma_add_one hhalf_pos.ne'
  have hsqrt_pow : √Real.pi ^ n = Real.pi ^ ((n : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_nonneg]
    ring_nf
  have hvol := _root_.EuclideanSpace.volume_ball (Fin n) 0 1
  simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul] at hvol
  have hnn : 0 ≤ √Real.pi ^ n / Real.Gamma ((n : ℝ) / 2 + 1) := by
    rw [hgamma_succ]
    positivity
  rw [Measure.real, hvol, ENNReal.toReal_ofReal hnn, hsqrt_pow, hgamma_succ]
  field_simp [hn_pos.ne', hgamma_pos.ne']

/-- If `n ≥ 1`, `f : ℝ → ℝ` is locally Lebesgue integrable on `[0, ∞)`, and `r > 0`, then the
radially shifted profile `x ↦ f (r - ‖x‖)` is integrable on the open Euclidean ball
`Metric.ball 0 r` in `EuclideanSpace ℝ (Fin n)`. -/
theorem integrableOn_ball_sub_norm {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℝ}
    (hf : LocallyIntegrableOn f (Set.Ici 0)) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ f (r - ‖x‖)) (Metric.ball 0 r) volume := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_fin hn
  rw [_root_.MeasureTheory.integrableOn_fun_norm_addHaar (E := EuclideanSpace ℝ (Fin n)) volume
    (f := fun t ↦ f (r - t)) (r := r)]
  simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul]
  have hf_Icc : IntegrableOn f (Set.Icc 0 r) :=
    hf.integrableOn_compact_subset Set.Icc_subset_Ici_self isCompact_Icc
  have hf_int : IntervalIntegrable f volume 0 r :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hr.le).mpr hf_Icc
  have hf_sub : IntervalIntegrable (fun t ↦ f (r - t)) volume 0 r := by
    simpa [sub_self, sub_zero] using (hf_int.comp_sub_left r).symm
  have hf_sub_Icc : IntegrableOn (fun t ↦ f (r - t)) (Set.Icc 0 r) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hr.le).mp hf_sub
  have hpow_cont : ContinuousOn (fun t : ℝ ↦ t ^ (n - 1)) (Set.Icc 0 r) :=
    (by fun_prop : Continuous fun t : ℝ ↦ t ^ (n - 1)).continuousOn
  exact (hf_sub_Icc.continuousOn_mul hpow_cont isCompact_Icc).mono_set Set.Ioo_subset_Icc_self

/-- **Polar-shell identity for radially shifted ball integrals**: for `n ≥ 1`, `f : ℝ → ℝ`, and
`r > 0`, the integral of `x ↦ f (r - ‖x‖)` over `Metric.ball 0 r` equals
`(2 * π ^ (n / 2) / Γ(n / 2)) * ∫ t in 0..r, f (r - t) * t ^ (n - 1)`. -/
theorem integral_ball_sub_norm {n : ℕ} (hn : 1 ≤ n) (f : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, f (r - ‖x‖)) =
      (2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2)) *
        ∫ t in (0 : ℝ)..r, f (r - t) * t ^ (n - 1) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_fin hn
  rw [← integral_indicator measurableSet_ball]
  have hind : (fun x : EuclideanSpace ℝ (Fin n) ↦
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r).indicator (fun y ↦ f (r - ‖y‖)) x) =
      fun x ↦ (Set.Iio r).indicator (fun t ↦ f (r - t)) ‖x‖ := by
    ext x
    by_cases hx : ‖x‖ < r <;> simp [Metric.mem_ball, dist_zero_right, hx]
  rw [hind, _root_.MeasureTheory.integral_fun_norm_addHaar (E := EuclideanSpace ℝ (Fin n)) volume]
  simp only [finrank_euclideanSpace, Fintype.card_fin, nsmul_eq_mul, smul_eq_mul, ← mul_assoc,
    measureReal_unitBall_mul_dim hn]
  congr 1
  have hsupp : (∫ y in Set.Ioi (0 : ℝ),
      y ^ (n - 1) * (Set.Iio r).indicator (fun t ↦ f (r - t)) y) =
      ∫ y in Set.Ioi (0 : ℝ),
        (Set.Ioo (0 : ℝ) r).indicator (fun t ↦ f (r - t) * t ^ (n - 1)) y := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    by_cases hyr : y < r
    · have hy_Iio : y ∈ Set.Iio r := hyr
      have hy_Ioo : y ∈ Set.Ioo (0 : ℝ) r := ⟨hy, hyr⟩
      simp only [Set.indicator_of_mem hy_Iio, Set.indicator_of_mem hy_Ioo]
      ring
    · have hy_not_Iio : y ∉ Set.Iio r := hyr
      have hy_not_Ioo : y ∉ Set.Ioo (0 : ℝ) r := fun h ↦ hyr h.2
      simp [Set.indicator_of_notMem hy_not_Iio, Set.indicator_of_notMem hy_not_Ioo]
  rw [hsupp, setIntegral_indicator measurableSet_Ioo,
    Set.inter_eq_right.mpr Set.Ioo_subset_Ioi_self, intervalIntegral.integral_of_le hr.le,
    integral_Ioc_eq_integral_Ioo]

/-- **Kernel change-of-variables form of radially shifted ball integrals**: for `n ≥ 1`,
`f : ℝ → ℝ`, and `r > 0`, the integral of `x ↦ f (r - ‖x‖)` over `Metric.ball 0 r` equals
`(2 * π ^ (n / 2) / Γ(n / 2)) * ∫ u in 0..r, f u * (r - u) ^ (n - 1)`. -/
theorem integral_ball_sub_norm_eq_kernel {n : ℕ} (hn : 1 ≤ n) (f : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, f (r - ‖x‖)) =
      (2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2)) *
        ∫ u in (0 : ℝ)..r, f u * (r - u) ^ (n - 1) := by
  rw [integral_ball_sub_norm hn f hr]
  congr 1
  have h := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := r)
    (fun u ↦ f u * (r - u) ^ (n - 1)) r
  simpa [sub_zero, sub_self, sub_sub_cancel] using h

private lemma setIntegral_Ioo_kernel_pos {n : ℕ} {g : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hg : LocallyIntegrableOn g (Set.Ici 0))
    (hg_pos : ∀ᵐ t ∂volume.restrict (Set.Ici 0), 0 < g t) :
    0 < ∫ u in (0 : ℝ)..r, g u * (r - u) ^ (n - 1) := by
  rw [intervalIntegral.integral_of_le hr.le, integral_Ioc_eq_integral_Ioo]
  have hg_Icc : IntegrableOn g (Set.Icc 0 r) :=
    hg.integrableOn_compact_subset Set.Icc_subset_Ici_self isCompact_Icc
  have hpow_cont : ContinuousOn (fun u : ℝ ↦ (r - u) ^ (n - 1)) (Set.Icc 0 r) :=
    (by fun_prop : Continuous fun u : ℝ ↦ (r - u) ^ (n - 1)).continuousOn
  have hint : IntegrableOn (fun u ↦ g u * (r - u) ^ (n - 1)) (Set.Ioo 0 r) :=
    (hg_Icc.mul_continuousOn hpow_cont isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
  have hg_Ioo : ∀ᵐ u ∂volume.restrict (Set.Ioo 0 r), 0 < g u :=
    ae_restrict_of_ae_restrict_of_subset (fun _ hu ↦ le_of_lt hu.1) hg_pos
  have hae_pos : ∀ᵐ u ∂volume.restrict (Set.Ioo 0 r), 0 < g u * (r - u) ^ (n - 1) := by
    rw [ae_restrict_iff' measurableSet_Ioo] at hg_Ioo ⊢
    filter_upwards [hg_Ioo] with u hu gu_mem
    exact mul_pos (hu gu_mem) (pow_pos (sub_pos.mpr gu_mem.2) _)
  exact MeasureTheory.setIntegral_Ioo_pos_real hr hint hae_pos

/-- If `n ≥ 1`, `g ∈ L¹_loc([0, ∞))` preserves a constant nonzero strict sign almost everywhere on
`[0, ∞)`, and `r > 0`, then `∫ x in ball 0 r, g (r - ‖x‖) ≠ 0`. -/
theorem integral_ball_sub_norm_ne_zero {n : ℕ} (hn : 1 ≤ n) {g : ℝ → ℝ}
    (hg : LocallyIntegrableOn g (Set.Ici 0))
    (hg_sign : (∀ᵐ t ∂volume.restrict (Set.Ici 0), 0 < g t) ∨
      (∀ᵐ t ∂volume.restrict (Set.Ici 0), g t < 0))
    {r : ℝ} (hr : 0 < r) :
    (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, g (r - ‖x‖)) ≠ 0 := by
  rw [integral_ball_sub_norm_eq_kernel hn g hr]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hpref_pos : 0 < 2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2) := by
    have _hgamma : 0 < Real.Gamma ((n : ℝ) / 2) :=
      Real.Gamma_pos_of_pos (div_pos hn_pos zero_lt_two)
    have _hpi : 0 < Real.pi ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
    positivity
  refine mul_ne_zero hpref_pos.ne' ?_
  rcases hg_sign with hpos | hneg
  · exact (setIntegral_Ioo_kernel_pos hr hg hpos).ne'
  · have hneg_pos : ∀ᵐ t ∂volume.restrict (Set.Ici 0), 0 < (-g) t :=
      hneg.mono fun _ ht ↦ neg_pos.mpr ht
    have h := (setIntegral_Ioo_kernel_pos (n := n) hr hg.neg hneg_pos).ne'
    simpa [Pi.neg_apply, neg_mul, intervalIntegral.integral_neg] using h

/-- **Ratio identity for radially shifted ball integrals**: for `n ≥ 1`, `f : ℝ → ℝ`,
`g ∈ L¹_loc([0, ∞))`, and `r > 0`, when `g` has almost-everywhere nonzero constant sign on
`[0, ∞)`, the radial ball denominator is nonzero and the ratio of radial ball integrals equals the
ratio of 1D higher-order kernel integrals. -/
theorem integral_ball_sub_norm_div_eq {n : ℕ} (hn : 1 ≤ n) (f : ℝ → ℝ) {g : ℝ → ℝ}
    (hg : LocallyIntegrableOn g (Set.Ici 0))
    (hg_sign : (∀ᵐ t ∂volume.restrict (Set.Ici 0), 0 < g t) ∨
      (∀ᵐ t ∂volume.restrict (Set.Ici 0), g t < 0))
    {r : ℝ} (hr : 0 < r) :
    (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, g (r - ‖x‖)) ≠ 0 ∧
      (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, f (r - ‖x‖)) /
          (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, g (r - ‖x‖)) =
        (∫ u in (0 : ℝ)..r, f u * (r - u) ^ (n - 1)) /
          (∫ u in (0 : ℝ)..r, g u * (r - u) ^ (n - 1)) := by
  refine ⟨integral_ball_sub_norm_ne_zero hn hg hg_sign hr, ?_⟩
  rw [integral_ball_sub_norm_eq_kernel hn f hr, integral_ball_sub_norm_eq_kernel hn g hr]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hpref_ne : 2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2) ≠ 0 := by
    have _hgamma : 0 < Real.Gamma ((n : ℝ) / 2) :=
      Real.Gamma_pos_of_pos (div_pos hn_pos zero_lt_two)
    have _hpi : 0 < Real.pi ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
    positivity
  exact mul_div_mul_left _ _ hpref_ne

/-- **Normalized radial ball-average identity**: for `n ≥ 1`, `f : ℝ → ℝ`, and `r > 0`, the
normalized average of `x ↦ f (r - ‖x‖)` over `Metric.ball 0 r ⊆ EuclideanSpace ℝ (Fin n)` equals
`higherOrderMean n f 0 r`. -/
theorem inv_volume_ball_mul_integral_sub_norm {n : ℕ} (hn : 1 ≤ n) (f : ℝ → ℝ)
    {r : ℝ} (hr : 0 < r) :
    (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r))⁻¹ *
        (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, f (r - ‖x‖)) =
      MeasureTheory.higherOrderMean n f 0 r := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hhalf_pos : (0 : ℝ) < (n : ℝ) / 2 := div_pos hn_pos zero_lt_two
  have hgamma_pos : 0 < Real.Gamma ((n : ℝ) / 2) := Real.Gamma_pos_of_pos hhalf_pos
  have hgamma_succ : Real.Gamma ((n : ℝ) / 2 + 1) = ((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2) :=
    Real.Gamma_add_one hhalf_pos.ne'
  have hsqrt_pow : √Real.pi ^ n = Real.pi ^ ((n : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_nonneg]
    ring_nf
  have hpi_pos : 0 < Real.pi ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  have hvol := _root_.EuclideanSpace.volume_ball (Fin n) 0 r
  simp only [Fintype.card_fin] at hvol
  have hnn_c : 0 ≤ √Real.pi ^ n / Real.Gamma ((n : ℝ) / 2 + 1) := by
    rw [hgamma_succ]; positivity
  have hvol_real : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) =
      r ^ n * (2 * Real.pi ^ ((n : ℝ) / 2) / ((n : ℝ) * Real.Gamma ((n : ℝ) / 2))) := by
    rw [Measure.real, hvol, ← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_mul (pow_nonneg hr.le n),
      ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hr.le n) hnn_c), hsqrt_pow, hgamma_succ]
    field_simp [hn_pos.ne', hgamma_pos.ne']
  rw [hvol_real, integral_ball_sub_norm_eq_kernel hn f hr,
    MeasureTheory.higherOrderMean_of_ne hr.ne', sub_zero]
  have hr_pow_ne : r ^ n ≠ 0 := pow_ne_zero n hr.ne'
  field_simp [hr_pow_ne, hn_pos.ne', hgamma_pos.ne', hpi_pos.ne']

end RadialBall

end PaperLib.EuclideanSpace

namespace PaperLib.MonotoneFraction

open PaperLib PaperLib.MeasureTheory PaperLib.EuclideanSpace

/-! ### 5. Non-vacuity and sharpness witnesses -/

section HigherOrderWitnesses

/-- **Step-integrand witness beyond L'Hôpital's rule**: on `I = [0, 2]` with basepoint `c = 0`,
`f = (Set.Icc 1 2).indicator 1` and `g = 1` satisfy Gromov's monotonicity theorem and give the
nondecreasing integral quotient `max 0 (1 - 1 / x)` on `(0, 2]`, while no function everywhere
differentiable on `[0, 2]` can have derivative equal to `f` (by Darboux's theorem). -/
private theorem gromov_monotoneOn_indicator_witness :
    let I : Set ℝ := Set.Icc 0 2
    let f : ℝ → ℝ := (Set.Icc 1 2).indicator 1
    let g : ℝ → ℝ := 1
    LocallyIntegrableOn f I ∧
      LocallyIntegrableOn g I ∧
      MonotoneOn (fun x ↦ (∫ t in (0 : ℝ)..x, f t) / (∫ t in (0 : ℝ)..x, g t)) (I \ {0}) ∧
      (∀ x ∈ I \ {0},
        (∫ t in (0 : ℝ)..x, f t) / (∫ t in (0 : ℝ)..x, g t) = max 0 (1 - 1 / x)) ∧
      ¬ ∃ F : ℝ → ℝ, ∀ x ∈ I, HasDerivWithinAt F (f x) I x := by
  dsimp only
  set I : Set ℝ := Set.Icc 0 2
  set f : ℝ → ℝ := (Set.Icc 1 2).indicator 1
  set g : ℝ → ℝ := 1
  have hf_int : LocallyIntegrableOn f I :=
    ((locallyIntegrable_const (1 : ℝ)).indicator measurableSet_Icc).locallyIntegrableOn I
  have hg_int : LocallyIntegrableOn g I := locallyIntegrableOn_const 1
  have hg_sign : (∀ᵐ t ∂volume.restrict I, 0 < g t) ∨ (∀ᵐ t ∂volume.restrict I, g t < 0) :=
    Or.inl (Eventually.of_forall fun _ ↦ zero_lt_one)
  have hfg_mono : MonotoneOn (fun t ↦ f t / g t) (I \ ∅) := by
    intro s _ t ht hst
    simp only [g, Pi.one_apply, div_one, f]
    by_cases hs1 : s ∈ Set.Icc (1 : ℝ) 2
    · have ht1 : t ∈ Set.Icc (1 : ℝ) 2 := ⟨hs1.1.trans hst, ht.1.2⟩
      simp [Set.indicator_of_mem hs1, Set.indicator_of_mem ht1]
    · by_cases ht1 : t ∈ Set.Icc (1 : ℝ) 2
      · simp [Set.indicator_of_notMem hs1, Set.indicator_of_mem ht1]
      · simp [Set.indicator_of_notMem hs1, Set.indicator_of_notMem ht1]
  have hmono_Q : MonotoneOn (fun x ↦ (∫ t in (0 : ℝ)..x, f t) / (∫ t in (0 : ℝ)..x, g t))
      (I \ {0}) :=
    gromov_monotoneOn (convex_Icc 0 2) ⟨le_rfl, by norm_num⟩ hf_int hg_int hg_sign
      ⟨∅, measure_empty, hfg_mono⟩
  have hval_Q : ∀ x ∈ I \ {0},
      (∫ t in (0 : ℝ)..x, f t) / (∫ t in (0 : ℝ)..x, g t) = max 0 (1 - 1 / x) := by
    intro x ⟨hxI, hx0⟩
    have hx_pos : 0 < x := lt_of_le_of_ne hxI.1 (Ne.symm hx0)
    have hg_eval : ∫ t in (0 : ℝ)..x, g t = x := by simp [g]
    rw [hg_eval]
    rcases le_or_gt x 1 with hx1 | hx1
    · have hf_zero : ∫ t in (0 : ℝ)..x, f t = 0 := by
        rw [intervalIntegral.integral_of_le hx_pos.le, integral_Ioc_eq_integral_Ioo]
        have hcongr : Set.EqOn f (fun _ ↦ (0 : ℝ)) (Set.Ioo 0 x) := fun t ht ↦ by
          have ht_not : t ∉ Set.Icc (1 : ℝ) 2 := fun h ↦ by linarith [ht.2, h.1]
          simp [f, Set.indicator_of_notMem ht_not]
        rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_zero]
      rw [hf_zero, zero_div, eq_comm, max_eq_left_iff]
      have hdiv : 1 ≤ 1 / x := one_le_one_div hx_pos hx1
      linarith
    · have hf_split : ∫ t in (0 : ℝ)..x, f t =
          (∫ t in (0 : ℝ)..1, f t) + ∫ t in (1 : ℝ)..x, f t := by
        have hi1 : IntervalIntegrable f volume 0 1 :=
          (hf_int.integrableOn_compact_subset
            (by rw [Set.uIcc_of_le zero_le_one]; exact Set.Icc_subset_Icc_right (by norm_num))
            isCompact_uIcc).intervalIntegrable
        have hi2 : IntervalIntegrable f volume 1 x :=
          (hf_int.integrableOn_compact_subset
            (by rw [Set.uIcc_of_le hx1.le]; exact Set.Icc_subset_Icc (by norm_num) hxI.2)
            isCompact_uIcc).intervalIntegrable
        exact (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
      have hf1 : ∫ t in (0 : ℝ)..1, f t = 0 := by
        rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
        have hcongr : Set.EqOn f (fun _ ↦ (0 : ℝ)) (Set.Ioo 0 1) := fun t ht ↦ by
          have ht_not : t ∉ Set.Icc (1 : ℝ) 2 := fun h ↦ by linarith [ht.2, h.1]
          simp [f, Set.indicator_of_notMem ht_not]
        rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_zero]
      have hf2 : ∫ t in (1 : ℝ)..x, f t = x - 1 := by
        rw [intervalIntegral.integral_of_le hx1.le]
        have hcongr : Set.EqOn f (fun _ ↦ (1 : ℝ)) (Set.Ioc 1 x) := fun t ht ↦ by
          have ht_mem : t ∈ Set.Icc (1 : ℝ) 2 := ⟨ht.1.le, ht.2.trans hxI.2⟩
          simp [f, Set.indicator_of_mem ht_mem]
        rw [setIntegral_congr_fun measurableSet_Ioc hcongr, setIntegral_const, Measure.real_def,
          Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hx1.le), smul_eq_mul, mul_one]
      rw [hf_split, hf1, hf2, zero_add]
      have hmax : max (0 : ℝ) (1 - 1 / x) = 1 - 1 / x := by
        rw [max_eq_right_iff]
        have hdiv : 1 / x ≤ 1 := div_le_one_of_le₀ hx1.le hx_pos.le
        linarith
      rw [hmax]
      field_simp [hx_pos.ne']
  refine ⟨hf_int, hg_int, hmono_Q, hval_Q, ?_⟩
  rintro ⟨F, hF⟩
  have hf0 : f 0 = 0 := by simp [f]
  have hf2 : f 2 = 1 := by simp [f]
  obtain ⟨ξ, _, hξ_eq⟩ := exists_hasDerivWithinAt_eq_of_gt_of_lt
    (by norm_num : (0 : ℝ) ≤ 2) hF (m := (1 / 2 : ℝ)) (by rw [hf0]; norm_num)
    (by rw [hf2]; norm_num)
  by_cases hξ : ξ ∈ Set.Icc (1 : ℝ) 2
  · simp [f, Set.indicator_of_mem hξ] at hξ_eq
  · simp [f, Set.indicator_of_notMem hξ] at hξ_eq

/-- **Exponential higher-order mean witness**: for every `n ≥ 1`, `higherOrderMean n Real.exp 0` is
strictly monotone and strictly convex on `ℝ`, takes value `1` at `0`, has strictly monotone secant
slope `x ↦ (higherOrderMean n Real.exp 0 x - 1) / x` on `ℝ \ {0}`, and equals the normalized radial
ball average of `y ↦ exp (r - ‖y‖)` on `EuclideanSpace ℝ (Fin n)` for every `r > 0`. -/
private theorem higherOrderMean_exp_witness {n : ℕ} (hn : 1 ≤ n) :
    MeasureTheory.higherOrderMean n Real.exp 0 0 = 1 ∧
      StrictMono (MeasureTheory.higherOrderMean n Real.exp 0) ∧
      StrictConvexOn ℝ Set.univ (MeasureTheory.higherOrderMean n Real.exp 0) ∧
      StrictMonoOn (fun x ↦ (MeasureTheory.higherOrderMean n Real.exp 0 x - 1) / x)
        (Set.univ \ {0}) ∧
      ∀ r > 0,
        (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r))⁻¹ *
            (∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, Real.exp (r - ‖y‖)) =
          MeasureTheory.higherOrderMean n Real.exp 0 r := by
  refine ⟨by simp, ?_, StrictConvexOn.higherOrderMean strictConvexOn_exp hn (Set.mem_univ 0), ?_,
      ?_⟩
  · rw [← strictMonoOn_univ]
    exact MeasureTheory.strictMonoOn_higherOrderMean hn convex_univ (Set.mem_univ 0)
      (Real.exp_strictMono.strictMonoOn Set.univ)
  · have hsec := StrictConvexOn.strictMonoOn_higherOrderMean_secant strictConvexOn_exp hn
      (Set.mem_univ 0)
    simpa [Real.exp_zero, sub_zero] using hsec
  · intro r hr
    exact EuclideanSpace.inv_volume_ball_mul_integral_sub_norm hn Real.exp hr

/-- **Failure of finite-interval restriction removal at `+∞` for `n = 2`**: on `[0, ⊤]`,
`g(t) = (1 + t.toReal)⁻¹ ^ 2` (`0` at `⊤`) satisfies `LocallyIntegrableOnEReal g [0, ⊤]` and
`AENonzeroSignOn g [0, ⊤]`, yet the second-order integral `x ↦ ∫ t in 0..x, (1 + t)⁻¹ ^ 2 * (x - t)`
equals `x - Real.log (1 + x)` for all `x ≥ 0` and diverges to `+∞` as `x → +∞`. -/
private theorem tendsto_atTop_secondOrderAntideriv_inv_one_add_sq_witness :
    let g : EReal → ℝ := fun z ↦ if z = ⊤ then 0 else (1 + z.toReal)⁻¹ ^ 2
    LocallyIntegrableOnEReal g (Set.Icc (0 : EReal) ⊤) ∧
      AENonzeroSignOn g (Set.Icc (0 : EReal) ⊤) ∧
      (∀ x : ℝ, 0 ≤ x →
        ∫ t in (0 : ℝ)..x, (1 + t)⁻¹ ^ 2 * (x - t) = x - Real.log (1 + x)) ∧
      Tendsto (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, (1 + t)⁻¹ ^ 2 * (x - t)) atTop atTop := by
  dsimp only
  set g : EReal → ℝ := fun z ↦ if z = ⊤ then 0 else (1 + z.toReal)⁻¹ ^ 2
  have hg_Ioi : IntegrableOn (fun t : ℝ ↦ (1 + t)⁻¹ ^ 2) (Set.Ioi (-1 / 2 : ℝ)) := by
    refine integrableOn_Ioi_deriv_of_nonneg' (g := fun t : ℝ ↦ -(1 + t)⁻¹) (l := 0) ?_ ?_ ?_
    · intro t ht
      have hpos : 0 < 1 + t := by simp only [Set.mem_Ici] at ht; linarith
      have hd1 : HasDerivAt (fun u : ℝ ↦ 1 + u) 1 t := by
        simpa using (hasDerivAt_id t).const_add 1
      have hd2 := (hd1.inv hpos.ne').neg
      refine hd2.congr_deriv ?_
      field_simp [hpos.ne']
    · intro _ _; positivity
    · have htend : Tendsto (fun t : ℝ ↦ 1 + t) atTop atTop :=
        tendsto_const_nhds.add_atTop tendsto_id
      simpa using (tendsto_inv_atTop_zero.comp htend).neg
  have hg_loc : LocallyIntegrableOnEReal g (Set.Icc (0 : EReal) ⊤) := by
    rw [locallyIntegrableOnEReal_iff]
    intro a b ha _ _
    have hsub : ((↑) : ℝ → EReal) ⁻¹' Set.Icc a b ⊆ Set.Ioi (-1 / 2 : ℝ) := fun t ht ↦ by
      have h0t : (0 : EReal) ≤ (t : EReal) := ha.1.trans ht.1
      have ht_nn : 0 ≤ t := EReal.coe_nonneg.mp h0t
      simp only [Set.mem_Ioi]; linarith
    refine (hg_Ioi.mono_set hsub).congr_fun (fun t _ ↦ ?_)
      (Set.ordConnected_Icc.preimage_mono EReal.coe_strictMono.monotone).measurableSet
    simp [g]
  have hg_sign : AENonzeroSignOn g (Set.Icc (0 : EReal) ⊤) := by
    rw [aeNonzeroSignOn_iff]
    refine Or.inl <| ae_restrict_of_forall_mem
      (Set.ordConnected_Icc.preimage_mono EReal.coe_strictMono.monotone).measurableSet
      fun t ht ↦ ?_
    have ht_nn : 0 ≤ t := EReal.coe_nonneg.mp ht.1
    have _hpos : 0 < 1 + t := by linarith
    simp only [g, EReal.coe_ne_top, ↓reduceIte, EReal.toReal_coe]
    positivity
  have heval : ∀ x : ℝ, 0 ≤ x →
      ∫ t in (0 : ℝ)..x, (1 + t)⁻¹ ^ 2 * (x - t) = x - Real.log (1 + x) := by
    intro x hx
    let P : ℝ → ℝ := fun t ↦ -(x + 1) * (1 + t)⁻¹ - Real.log (1 + t)
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) x,
        HasDerivAt P ((1 + t)⁻¹ ^ 2 * (x - t)) t := by
      rw [Set.uIcc_of_le hx]
      intro t ht
      have hpos : 0 < 1 + t := by linarith [ht.1]
      have hd_lin : HasDerivAt (fun u : ℝ ↦ 1 + u) 1 t := by
        simpa using (hasDerivAt_id t).const_add 1
      have hd_inv := (hd_lin.inv hpos.ne').const_mul (-(x + 1))
      have hd_log : HasDerivAt (fun u : ℝ ↦ Real.log (1 + u)) (1 / (1 + t)) t := by
        simpa using hd_lin.log hpos.ne'
      refine (hd_inv.sub hd_log).congr_deriv ?_
      field_simp [hpos.ne']
      ring
    have hcont : ContinuousOn (fun t : ℝ ↦ (1 + t)⁻¹ ^ 2 * (x - t)) (Set.uIcc 0 x) := by
      rw [Set.uIcc_of_le hx]
      intro t ht
      have hne : 1 + t ≠ 0 := by linarith [ht.1]
      exact (((continuousAt_const.add continuousAt_id).inv₀ hne).pow 2 |>.mul
        (continuousAt_const.sub continuousAt_id)).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]
    have h1x_ne : 1 + x ≠ 0 := by linarith
    simp only [P, add_zero, inv_one, Real.log_one, sub_zero, mul_one]
    have hsimp : -(x + 1) * (1 + x)⁻¹ = -1 := by field_simp [h1x_ne]; ring
    rw [hsimp]; ring
  refine ⟨hg_loc, hg_sign, heval, ?_⟩
  have hlower : Tendsto (fun x : ℝ ↦ x / 2 - 1) atTop atTop :=
    (tendsto_id.atTop_div_const zero_lt_two).atTop_add tendsto_const_nhds
  refine tendsto_atTop_mono' atTop ?_ hlower
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  rw [heval x hx]
  have hpos : 0 < (1 + x) / 2 := by linarith
  have hlog : Real.log ((1 + x) / 2) ≤ (1 + x) / 2 - 1 := Real.log_le_sub_one_of_pos hpos
  have hlog_div : Real.log ((1 + x) / 2) = Real.log (1 + x) - Real.log 2 :=
    Real.log_div (by linarith) two_ne_zero
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos zero_lt_two
    linarith
  linarith

/-- **Sharpness of nonvanishing `g''` for order `n = 2`**: on `I = [-3, 2]` with `c = -3`,
`f(x) = x ^ 4 / 12` and `g(x) = x ^ 3 / 6` have second derivatives `f''(x) = x ^ 2` and
`g''(x) = x` so that `f'' / g''` is strictly increasing on `I \ {0}` (`volume {0} = 0`), and the
first-order Taylor remainder `R₁_g(x) = g x - (g (-3) + g' (-3) * (x + 3))` never vanishes on
`I \ {-3}`, yet the remainder quotient `R₁_f / R₁_g` is neither `MonotoneOn` nor `AntitoneOn` on
`I \ {-3}`. -/
theorem not_monotoneOn_taylorRemainder_ratio_without_deriv2_ne_zero :
    let I : Set ℝ := Set.Icc (-3) 2
    let f : ℝ → ℝ := fun x ↦ x ^ 4 / 12
    let g : ℝ → ℝ := fun x ↦ x ^ 3 / 6
    let Rf : ℝ → ℝ := fun x ↦ f x - (f (-3) + (-9 : ℝ) * (x + 3))
    let Rg : ℝ → ℝ := fun x ↦ g x - (g (-3) + (9 / 2 : ℝ) * (x + 3))
    (∀ x : ℝ, HasDerivAt f (x ^ 3 / 3) x ∧ HasDerivAt (fun t : ℝ ↦ t ^ 3 / 3) (x ^ 2) x) ∧
      (∀ x : ℝ, HasDerivAt g (x ^ 2 / 2) x ∧ HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x) ∧
      volume ({0} : Set ℝ) = 0 ∧
      StrictMonoOn (fun x : ℝ ↦ x ^ 2 / x) (I \ {0}) ∧
      (∀ x ∈ I \ {-3}, Rg x ≠ 0) ∧
      ¬ MonotoneOn (fun x ↦ Rf x / Rg x) (I \ {-3}) ∧
      ¬ AntitoneOn (fun x ↦ Rf x / Rg x) (I \ {-3}) := by
  dsimp only
  set I : Set ℝ := Set.Icc (-3) 2
  set f : ℝ → ℝ := fun x ↦ x ^ 4 / 12
  set g : ℝ → ℝ := fun x ↦ x ^ 3 / 6
  set Rf : ℝ → ℝ := fun x ↦ f x - (f (-3) + (-9 : ℝ) * (x + 3))
  set Rg : ℝ → ℝ := fun x ↦ g x - (g (-3) + (9 / 2 : ℝ) * (x + 3))
  have hdf : ∀ x : ℝ, HasDerivAt f (x ^ 3 / 3) x ∧
      HasDerivAt (fun t : ℝ ↦ t ^ 3 / 3) (x ^ 2) x := fun x ↦ by
    refine ⟨?_, ?_⟩
    · refine ((hasDerivAt_pow 4 x).div_const 12).congr_deriv ?_; ring
    · refine ((hasDerivAt_pow 3 x).div_const 3).congr_deriv ?_; ring
  have hdg : ∀ x : ℝ, HasDerivAt g (x ^ 2 / 2) x ∧
      HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := fun x ↦ by
    refine ⟨?_, ?_⟩
    · refine ((hasDerivAt_pow 3 x).div_const 6).congr_deriv ?_; ring
    · refine ((hasDerivAt_pow 2 x).div_const 2).congr_deriv ?_; ring
  have hmono_d2 : StrictMonoOn (fun x : ℝ ↦ x ^ 2 / x) (I \ {0}) := by
    intro s hs t ht hst
    have hs0 : (s : ℝ) ≠ 0 := hs.2
    have ht0 : (t : ℝ) ≠ 0 := ht.2
    dsimp only
    rw [sq, mul_div_cancel_right₀ s hs0, sq, mul_div_cancel_right₀ t ht0]
    exact hst
  have hRg_fac : ∀ x : ℝ, Rg x = (x + 3) ^ 2 * (x - 6) / 6 := fun x ↦ by
    simp only [Rg, g]; ring
  have hRg_ne : ∀ x ∈ I \ {-3}, Rg x ≠ 0 := by
    intro x ⟨hxI, hxc⟩
    rw [hRg_fac x]
    have hx_ne : x ≠ -3 := hxc
    have hx3 : x + 3 ≠ 0 := fun h ↦ hx_ne (by linarith)
    have hx6 : x - 6 ≠ 0 := by linarith [hxI.2]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero 2 hx3) hx6) (by norm_num)
  have hm2 : (-2 : ℝ) ∈ I \ {-3} := ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
  have h0 : (0 : ℝ) ∈ I \ {-3} := ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
  have hp2 : (2 : ℝ) ∈ I \ {-3} := ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
  refine ⟨hdf, hdg, measure_singleton 0, hmono_d2, hRg_ne, fun hmono ↦ ?_, fun hanti ↦ ?_⟩
  · have hineq := hmono h0 hp2 (by norm_num)
    dsimp only [Rf, Rg, f, g] at hineq
    norm_num at hineq
  · have hineq := hanti hm2 h0 (by norm_num)
    dsimp only [Rf, Rg, f, g] at hineq
    norm_num at hineq

/-- **Anchored secant monotonicity at a single basepoint does not imply convexity**: the smooth
function `h(x) = x ^ 2 + x * Real.sin x` satisfies `h 0 = 0` and has strictly increasing anchored
secant slope `x ↦ (h x - h 0) / (x - 0) = x + Real.sin x` on `ℝ \ {0}`, yet `h` is not convex on
`ℝ` (witnessed by midpoint concavity on `[2 * π, 3 * π]` around `2 * π + π / 2`). -/
private theorem not_convexOn_of_strictMonoOn_anchored_secant_witness :
    let h : ℝ → ℝ := fun x ↦ x ^ 2 + x * Real.sin x
    h 0 = 0 ∧
      StrictMonoOn (fun x ↦ (h x - h 0) / (x - 0)) (Set.univ \ {0}) ∧
      ¬ ConvexOn ℝ Set.univ h := by
  dsimp only
  set h : ℝ → ℝ := fun x ↦ x ^ 2 + x * Real.sin x
  have h0 : h 0 = 0 := by simp [h]
  have hsec_strict : StrictMono (fun x : ℝ ↦ x + Real.sin x) := by
    intro a b hab
    dsimp only
    have hdiff : Real.sin a - Real.sin b =
        2 * (-Real.sin ((b - a) / 2)) * Real.cos ((a + b) / 2) := by
      rw [Real.sin_sub_sin a b, show (a - b) / 2 = -((b - a) / 2) by ring, Real.sin_neg]
    have hsin_lt : Real.sin ((b - a) / 2) < (b - a) / 2 := Real.sin_lt (by linarith)
    rcases le_or_gt 0 (Real.sin ((b - a) / 2)) with hnn | hneg
    · have hprod : Real.sin a - Real.sin b ≤ 2 * Real.sin ((b - a) / 2) := by
        have h1 : -1 ≤ Real.cos ((a + b) / 2) := Real.neg_one_le_cos _
        nlinarith
      linarith
    · have hba_gt : 2 < b - a := by
        by_contra hle
        push Not at hle
        have hpi : (b - a) / 2 ≤ Real.pi := by linarith [Real.pi_gt_three]
        have hsin_nn : 0 ≤ Real.sin ((b - a) / 2) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) hpi
        linarith
      linarith [Real.sin_le_one a, Real.neg_one_le_sin b]
  have hsec_on : StrictMonoOn (fun x ↦ (h x - h 0) / (x - 0)) (Set.univ \ {0}) := by
    refine (hsec_strict.strictMonoOn (Set.univ \ {0})).congr fun x hx ↦ ?_
    have hx0 : (x : ℝ) ≠ 0 := hx.2
    simp only [h, h0, sub_zero]
    field_simp [hx0]
  refine ⟨h0, hsec_on, fun hconv ↦ ?_⟩
  have hmid_ineq := hconv.2 (Set.mem_univ (2 * Real.pi)) (Set.mem_univ (3 * Real.pi))
    (by positivity : (0 : ℝ) ≤ 1 / 2) (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul, h] at hmid_ineq
  have harg : (1 / 2 : ℝ) * (2 * Real.pi) + (1 / 2 : ℝ) * (3 * Real.pi) =
      Real.pi / 2 + 2 * Real.pi := by ring
  have hsin_mid : Real.sin ((1 / 2 : ℝ) * (2 * Real.pi) + (1 / 2 : ℝ) * (3 * Real.pi)) = 1 := by
    rw [harg, Real.sin_add_two_pi, Real.sin_pi_div_two]
  have hsin_2pi : Real.sin (2 * Real.pi) = 0 := by simp
  have hsin_3pi : Real.sin (3 * Real.pi) = 0 := by
    rw [show (3 : ℝ) * Real.pi = Real.pi + 2 * Real.pi by ring, Real.sin_add_two_pi, Real.sin_pi]
  rw [hsin_mid, hsin_2pi, hsin_3pi] at hmid_ineq
  nlinarith [Real.pi_gt_three, Real.pi_lt_four]

end HigherOrderWitnesses

end PaperLib.MonotoneFraction
