module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Laplace-Type and Oscillatory Integral Asymptotics on `[0, π]`

Dispersion-symbol bounds, Laplace stationary-phase expansions on `[0, π]` for the discrete
Laplacian symbol `q(θ) = 2 * (1 - cos θ)`, small-angle moment expansions and smoothness of
Fourier sine series, and `O(t⁻¹)` integration-by-parts decay of cosine-phase oscillatory
integrals.

## Main declarations

* `PaperLib.Lattice.dispSymbol`, `PaperLib.Lattice.dispSymbol_def`,
  `PaperLib.Lattice.dispSymbol_zero`, `PaperLib.Lattice.dispSymbol_eq_four_mul_sq_sin`,
  `PaperLib.Lattice.dispSymbol_nonneg`, `PaperLib.Lattice.dispSymbol_le_sq`,
  `PaperLib.Lattice.four_div_pi_sq_mul_sq_le_dispSymbol`,
  `PaperLib.Lattice.sq_sub_dispSymbol_nonneg`, `PaperLib.Lattice.sq_sub_dispSymbol_le`:
  the 1D discrete Laplacian dispersion symbol `2 * (1 - cos θ)` and its quadratic and quartic
  comparison bounds.
* `PaperLib.Lattice.laplaceIntegral`, `PaperLib.Lattice.laplaceIntegral_def`,
  `PaperLib.Lattice.laplaceIntegral_zero`, `PaperLib.Lattice.laplaceIntegral_add`,
  `PaperLib.Lattice.laplaceIntegral_const_mul`:
  the Laplace-type integral `∫ θ in 0..π, exp (-d * t * dispSymbol θ) * H θ` and linearity API.
* `PaperLib.Lattice.isBigO_laplaceIntegral_sq`,
  `PaperLib.Lattice.isLittleO_laplaceIntegral_secondMoment`,
  `PaperLib.Lattice.isBigO_laplaceIntegral_thirdMoment`:
  `t^(-3/2)` leading asymptotics with `O(t^(-5/2))` and `o(t^(-2))` remainders on `[0, π]`.
* `PaperLib.Lattice.abs_sin_sub_le_two_mul_sq`, `PaperLib.Lattice.abs_sin_sub_le_cube_div_six`,
  `PaperLib.Lattice.isLittleO_tsum_sin_secondMoment`,
  `PaperLib.Lattice.isBigO_tsum_sin_thirdMoment`:
  sine Taylor remainder bounds and small-angle `o(θ^2)` / `O(θ^3)` expansions of sine series.
* `PaperLib.Lattice.contDiff_tsum_sin_of_moment`,
  `PaperLib.Lattice.contDiff_tsum_real_sin_of_moment`,
  `PaperLib.Lattice.contDiff_tsum_sin_of_thirdMoment`, `PaperLib.Lattice.tsum_sin_zero`,
  `PaperLib.Lattice.tsum_sin_pi`, `PaperLib.Lattice.isBigO_oscillatoryIntegral_cosine`:
  `C^n` / `C^3` regularity of moment-summable sine series and `O(t⁻¹)` decay of oscillatory
  cosine-phase integrals via integration by parts.

## References

* G. Teschl, *Jacobi Operators and Completely Integrable Nonlinear Lattices*, Mathematical
  Surveys and Monographs, American Mathematical Society (1999), DOI `10.1090/surv/072`.
* G. Doetsch, *Introduction to the Theory and Application of the Laplace Transformation*,
  Springer Berlin Heidelberg (1974), DOI `10.1007/978-3-642-65690-3`.
* W. Woess, *Random Walks on Infinite Graphs and Groups*, Cambridge University Press (2000),
  DOI `10.1017/cbo9780511470967`.
* C. D. Sogge, *Fourier Integrals in Classical Analysis*, Cambridge University Press (2017),
  DOI `10.1017/9781316341186`.
* F. Oberhettinger and L. Badii, *Tables of Laplace Transforms*, Springer Berlin Heidelberg
  (1973), DOI `10.1007/978-3-642-65645-3`.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Set
open scoped Topology

namespace PaperLib.Lattice

/-! ### Dispersion symbol and elementary bounds -/

/-- The one-dimensional discrete Laplacian dispersion symbol `dispSymbol θ = 2 * (1 - cos θ)`. -/
def dispSymbol (θ : ℝ) : ℝ :=
  2 * (1 - Real.cos θ)

/-- Unfolds `PaperLib.Lattice.dispSymbol`. -/
theorem dispSymbol_def (θ : ℝ) : dispSymbol θ = 2 * (1 - Real.cos θ) := by rfl

@[simp, grind =]
theorem dispSymbol_zero : dispSymbol 0 = 0 := by
  simp [dispSymbol_def]

/-- Half-angle identity `dispSymbol θ = 4 * sin (θ / 2) ^ 2`. -/
theorem dispSymbol_eq_four_mul_sq_sin (θ : ℝ) :
    dispSymbol θ = 4 * Real.sin (θ / 2) ^ 2 := by
  rw [dispSymbol_def, Real.sin_sq_eq_half_sub, mul_div_cancel₀ θ two_ne_zero]; ring

/-- Nonnegativity `0 ≤ dispSymbol θ` for every real `θ`. -/
theorem dispSymbol_nonneg (θ : ℝ) : 0 ≤ dispSymbol θ := by
  rw [dispSymbol_eq_four_mul_sq_sin]; positivity

/-- Quadratic upper bound `dispSymbol θ ≤ θ ^ 2` for every real `θ`. -/
theorem dispSymbol_le_sq (θ : ℝ) : dispSymbol θ ≤ θ ^ 2 := by
  rw [dispSymbol_def]; linarith [Real.one_sub_sq_div_two_le_cos (x := θ)]

/-- Jordan-type quadratic lower bound `4 / π ^ 2 * θ ^ 2 ≤ dispSymbol θ` on `[0, π]`. -/
theorem four_div_pi_sq_mul_sq_le_dispSymbol {θ : ℝ} (h0 : 0 ≤ θ) (hpi : θ ≤ Real.pi) :
    4 / Real.pi ^ 2 * θ ^ 2 ≤ dispSymbol θ := by
  have hcos := Real.cos_le_one_sub_mul_cos_sq (x := θ) (by rwa [abs_of_nonneg h0])
  rw [dispSymbol_def, show 4 / Real.pi ^ 2 * θ ^ 2 = 2 * (2 / Real.pi ^ 2 * θ ^ 2) by ring]
  linarith

/-- Nonnegativity of the quadratic remainder `0 ≤ θ ^ 2 - dispSymbol θ`. -/
theorem sq_sub_dispSymbol_nonneg (θ : ℝ) : 0 ≤ θ ^ 2 - dispSymbol θ :=
  sub_nonneg.mpr (dispSymbol_le_sq θ)

/-- Quartic remainder bound `θ ^ 2 - dispSymbol θ ≤ θ ^ 4 / 12` for every real `θ`. -/
theorem sq_sub_dispSymbol_le (θ : ℝ) : θ ^ 2 - dispSymbol θ ≤ θ ^ 4 / 12 := by
  wlog hθ : 0 ≤ θ generalizing θ
  · have h := this (-θ) (by linarith)
    rw [dispSymbol_def, Real.cos_neg] at h
    rw [dispSymbol_def]; linarith [show (-θ) ^ 2 = θ ^ 2 by ring, show (-θ) ^ 4 = θ ^ 4 by ring]
  let f : ℝ → ℝ := fun x ↦ x ^ 4 / 12 - x ^ 2 + 2 - 2 * Real.cos x
  have hderiv (x : ℝ) : HasDerivAt f (x ^ 3 / 3 - 2 * x + 2 * Real.sin x) x := by
    have h1 := ((hasDerivAt_pow 4 x).div_const 12).congr_deriv
      (by ring : (4 * x ^ 3) / 12 = x ^ 3 / 3)
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    have h3 := (Real.hasDerivAt_cos x).const_mul 2
    exact (((h1.sub h2).add (hasDerivAt_const x (2 : ℝ))).sub h3).congr_deriv (by ring)
  have hmono : MonotoneOn f (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
      (fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
    rw [interior_Ici] at hx; rw [(hderiv x).deriv]; linarith [Real.sin_ge_sub_cube hx.le]
  have h0 : f 0 ≤ f θ := hmono le_rfl hθ hθ
  simp only [f, zero_pow (by decide : 4 ≠ 0), zero_div, zero_pow (by decide : 2 ≠ 0),
    zero_add, Real.cos_zero, mul_one, sub_self] at h0
  rw [dispSymbol_def]; linarith

/-- Laplace-type integral with discrete-Laplacian dispersion phase on `[0, π]`:
`laplaceIntegral d t H = ∫ θ in 0..π, exp (-d * t * dispSymbol θ) * H θ`. -/
def laplaceIntegral (d t : ℝ) (H : ℝ → ℂ) : ℂ :=
  ∫ θ in (0 : ℝ)..Real.pi, Complex.exp (-((d * t * dispSymbol θ : ℝ) : ℂ)) * H θ

/-- Unfolds `PaperLib.Lattice.laplaceIntegral`. -/
theorem laplaceIntegral_def (d t : ℝ) (H : ℝ → ℂ) :
    laplaceIntegral d t H =
      ∫ θ in (0 : ℝ)..Real.pi, Complex.exp (-((d * t * dispSymbol θ : ℝ) : ℂ)) * H θ := by rfl

@[simp]
theorem laplaceIntegral_zero (d t : ℝ) : laplaceIntegral d t 0 = 0 := by
  simp [laplaceIntegral_def]

/-- Additivity of `PaperLib.Lattice.laplaceIntegral` for interval-integrable amplitudes on
`[0, π]`. -/
theorem laplaceIntegral_add (d t : ℝ) {H₁ H₂ : ℝ → ℂ}
    (h₁ : IntervalIntegrable H₁ volume 0 Real.pi)
    (h₂ : IntervalIntegrable H₂ volume 0 Real.pi) :
    laplaceIntegral d t (fun θ ↦ H₁ θ + H₂ θ) =
      laplaceIntegral d t H₁ + laplaceIntegral d t H₂ := by
  have hexp : Continuous fun θ : ℝ ↦ Complex.exp (-((d * t * dispSymbol θ : ℝ) : ℂ)) := by
    unfold dispSymbol; fun_prop
  rw [laplaceIntegral_def, laplaceIntegral_def, laplaceIntegral_def,
    ← intervalIntegral.integral_add (h₁.continuousOn_mul hexp.continuousOn)
      (h₂.continuousOn_mul hexp.continuousOn)]
  exact intervalIntegral.integral_congr fun θ _ ↦ by ring

/-- Scalar homogeneity of `PaperLib.Lattice.laplaceIntegral`. -/
theorem laplaceIntegral_const_mul (d t : ℝ) (c : ℂ) (H : ℝ → ℂ) :
    laplaceIntegral d t (fun θ ↦ c * H θ) = c * laplaceIntegral d t H := by
  rw [laplaceIntegral_def, laplaceIntegral_def, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun θ _ ↦ by ring

/-! ### Gaussian moment helpers and Laplace stationary-phase asymptotics -/

private lemma integrableOn_pow_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) (k : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ k * Real.exp (-b * x ^ 2)) (Ioi 0) :=
  (integrableOn_rpow_mul_exp_neg_mul_sq hb (s := (k : ℝ))
    (by linarith [k.cast_nonneg (α := ℝ)])).congr_fun
    (fun x _ ↦ by dsimp only; rw [Real.rpow_natCast]) measurableSet_Ioi

private lemma integral_Ioi_pow_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) (k : ℕ) :
    ∫ x in Ioi (0 : ℝ), x ^ k * Real.exp (-b * x ^ 2) =
      b ^ (-(((k : ℝ) + 1) / 2)) * ∫ u in Ioi (0 : ℝ), u ^ k * Real.exp (-u ^ 2) := by
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have hcomp := integral_comp_mul_left_Ioi (g := fun u : ℝ ↦ u ^ k * Real.exp (-u ^ 2)) 0 hsb
  rw [mul_zero, smul_eq_mul] at hcomp
  have hrewrite :
      ∫ x in Ioi (0 : ℝ), (Real.sqrt b * x) ^ k * Real.exp (-(Real.sqrt b * x) ^ 2) =
        Real.sqrt b ^ k * ∫ x in Ioi (0 : ℝ), x ^ k * Real.exp (-b * x ^ 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt hb.le]; ring_nf
  rw [hrewrite] at hcomp
  have h1 := congrArg (fun z ↦ (Real.sqrt b ^ k)⁻¹ * z) hcomp
  rw [inv_mul_cancel_left₀ (pow_ne_zero k hsb.ne'), ← mul_assoc, ← mul_inv, ← pow_succ] at h1
  rw [h1]; congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hb.le, ← Real.rpow_neg hb.le]
  congr 1; push_cast; ring

private lemma integral_Ioi_sq_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    ∫ x in Ioi (0 : ℝ), x ^ 2 * Real.exp (-b * x ^ 2) =
      Real.sqrt Real.pi / (4 * b ^ ((3 : ℝ) / 2)) := by
  have hderiv (x : ℝ) :
      HasDerivAt (fun y : ℝ ↦ -(2 * b)⁻¹ * y * Real.exp (-b * y ^ 2))
        (x ^ 2 * Real.exp (-b * x ^ 2) - (2 * b)⁻¹ * Real.exp (-b * x ^ 2)) x := by
    have h1 : HasDerivAt (fun y : ℝ ↦ -(2 * b)⁻¹ * y) (-(2 * b)⁻¹) x := by
      simpa using (hasDerivAt_id x).const_mul (-(2 * b)⁻¹)
    have h2 : HasDerivAt (fun y : ℝ ↦ Real.exp (-b * y ^ 2))
        (Real.exp (-b * x ^ 2) * (-b * (2 * x))) x := by
      simpa [pow_one] using ((hasDerivAt_pow 2 x).const_mul (-b)).exp
    exact (h1.mul h2).congr_deriv (by field_simp [hb.ne']; ring)
  have htend : Tendsto (fun y : ℝ ↦ -(2 * b)⁻¹ * y * Real.exp (-b * y ^ 2)) atTop (𝓝 0) := by
    have hexp : Tendsto (fun y : ℝ ↦ (b * y ^ 2) * Real.exp (-(b * y ^ 2))) atTop (𝓝 0) := by
      simpa [Function.comp_def, pow_one] using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        ((tendsto_pow_atTop two_ne_zero).const_mul_atTop hb)
    have h0 : Tendsto (fun y : ℝ ↦ y * Real.exp (-b * y ^ 2)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by simpa [zero_div] using hexp.div_const b)
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hmul :=
        mul_le_mul_of_nonneg_right (by nlinarith : y ≤ y ^ 2) (Real.exp_pos (-b * y ^ 2)).le
      have hrew : b * y ^ 2 * Real.exp (-(b * y ^ 2)) / b = y ^ 2 * Real.exp (-b * y ^ 2) := by
        rw [neg_mul]; field_simp [hb.ne']
      linarith
    simpa [mul_assoc] using h0.const_mul (-(2 * b)⁻¹)
  have hint_sub : IntegrableOn
      (fun x : ℝ ↦ x ^ 2 * Real.exp (-b * x ^ 2) - (2 * b)⁻¹ * Real.exp (-b * x ^ 2)) (Ioi 0) :=
    (integrableOn_pow_mul_exp_neg_mul_sq hb 2).sub
      ((integrable_exp_neg_mul_sq hb).integrableOn.const_mul (2 * b)⁻¹)
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ ↦ hderiv x) hint_sub htend
  simp only [mul_zero, zero_mul, sub_zero] at hftc
  rw [integral_sub (integrableOn_pow_mul_exp_neg_mul_sq hb 2)
    ((integrable_exp_neg_mul_sq hb).integrableOn.const_mul (2 * b)⁻¹),
    integral_const_mul, integral_gaussian_Ioi] at hftc
  have hval : ∫ x in Ioi (0 : ℝ), x ^ 2 * Real.exp (-b * x ^ 2) =
      (2 * b)⁻¹ * (Real.sqrt (Real.pi / b) / 2) := by linarith
  have hb32 : b ^ ((3 : ℝ) / 2) = b * b ^ ((1 : ℝ) / 2) := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hb, Real.rpow_one]
  rw [hval, Real.sqrt_div Real.pi_pos.le, Real.sqrt_eq_rpow b, hb32]
  field_simp [hb.ne', (Real.rpow_pos_of_pos hb _).ne']; ring

private lemma intervalIntegral_pow_mul_exp_le {a c : ℝ} (hc : 0 < c) (ha : 0 ≤ a) (k : ℕ) :
    ∫ θ in (0 : ℝ)..a, θ ^ k * Real.exp (-c * θ ^ 2) ≤
      c ^ (-(((k : ℝ) + 1) / 2)) * ∫ u in Ioi (0 : ℝ), u ^ k * Real.exp (-u ^ 2) := by
  rw [intervalIntegral.integral_of_le ha, ← integral_Ioi_pow_mul_exp_neg_mul_sq hc k]
  refine setIntegral_mono_set (integrableOn_pow_mul_exp_neg_mul_sq hc k)
    ((ae_restrict_iff' measurableSet_Ioi).mpr <|
      ae_of_all _ fun x hx ↦ mul_nonneg (pow_nonneg hx.le k) (Real.exp_pos _).le)
    (Eventually.of_forall Ioc_subset_Ioi_self)

private lemma exp_neg_dispSymbol_le {d t θ : ℝ} (hdt : 0 ≤ d * t) (h0 : 0 ≤ θ)
    (hpi : θ ≤ Real.pi) :
    Real.exp (-(d * t * dispSymbol θ)) ≤ Real.exp (-(4 * d / Real.pi ^ 2 * t) * θ ^ 2) := by
  refine Real.exp_le_exp.mpr ?_
  have hmul := mul_le_mul_of_nonneg_left (four_div_pi_sq_mul_sq_le_dispSymbol h0 hpi) hdt
  linarith [show d * t * (4 / Real.pi ^ 2 * θ ^ 2) = 4 * d / Real.pi ^ 2 * t * θ ^ 2 by ring]

/-- Leading `t ^ (-3/2)` Laplace asymptotic with `O(t ^ (-5/2))` remainder for the pure
quadratic amplitude `θ ^ 2` against `exp (-d * t * dispSymbol θ)` on `[0, π]`. -/
theorem isBigO_laplaceIntegral_sq {d : ℝ} (hd : 0 < d) :
    (fun t : ℝ ↦
      (∫ θ in (0 : ℝ)..Real.pi, Real.exp (-(d * t * dispSymbol θ)) * θ ^ 2) -
        (Real.sqrt Real.pi / (4 * d ^ ((3 : ℝ) / 2))) * t ^ (-(3 : ℝ) / 2)) =O[atTop]
      (fun t : ℝ ↦ t ^ (-(5 : ℝ) / 2)) := by
  set c : ℝ := 4 * d / Real.pi ^ 2
  have hc : 0 < c := by positivity
  set C₆ : ℝ := ∫ u in Ioi (0 : ℝ), u ^ 6 * Real.exp (-u ^ 2)
  set C₄ : ℝ := ∫ u in Ioi (0 : ℝ), u ^ 4 * Real.exp (-u ^ 2)
  set K : ℝ := (d / 12) * c ^ (-(7 : ℝ) / 2) * C₆ + Real.pi ^ (-2 : ℤ) * d ^ (-(5 : ℝ) / 2) * C₄
  refine IsBigO.of_bound K ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hdt : 0 < d * t := mul_pos hd ht
  have hdiff_eq :
      (∫ θ in (0 : ℝ)..Real.pi, Real.exp (-(d * t * dispSymbol θ)) * θ ^ 2) -
        (Real.sqrt Real.pi / (4 * d ^ ((3 : ℝ) / 2))) * t ^ (-(3 : ℝ) / 2) =
      (∫ θ in (0 : ℝ)..Real.pi,
          (Real.exp (-(d * t * dispSymbol θ)) - Real.exp (-(d * t) * θ ^ 2)) * θ ^ 2) -
        ∫ θ in Ioi Real.pi, θ ^ 2 * Real.exp (-(d * t) * θ ^ 2) := by
    have hmain : (Real.sqrt Real.pi / (4 * d ^ ((3 : ℝ) / 2))) * t ^ (-(3 : ℝ) / 2) =
        ∫ θ in Ioi (0 : ℝ), θ ^ 2 * Real.exp (-(d * t) * θ ^ 2) := by
      rw [integral_Ioi_sq_mul_exp_neg_mul_sq hdt, Real.mul_rpow hd.le ht.le,
        show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring, Real.rpow_neg ht.le]
      field_simp [(Real.rpow_pos_of_pos hd _).ne', (Real.rpow_pos_of_pos ht _).ne']
    have hint := integrableOn_pow_mul_exp_neg_mul_sq hdt 2
    have hsplit : ∫ θ in Ioi (0 : ℝ), θ ^ 2 * Real.exp (-(d * t) * θ ^ 2) =
        (∫ θ in (0 : ℝ)..Real.pi, Real.exp (-(d * t) * θ ^ 2) * θ ^ 2) +
          ∫ θ in Ioi Real.pi, θ ^ 2 * Real.exp (-(d * t) * θ ^ 2) := by
      rw [(Ioc_union_Ioi_eq_Ioi Real.pi_pos.le).symm,
        setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
          (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi Real.pi_pos.le)),
        intervalIntegral.integral_of_le Real.pi_pos.le]
      congr 1; exact setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ mul_comm _ _
    rw [hmain, hsplit, ← sub_sub, ← intervalIntegral.integral_sub
      ((by unfold dispSymbol; fun_prop : Continuous _).intervalIntegrable (μ := volume) 0 Real.pi)
      ((by fun_prop : Continuous _).intervalIntegrable (μ := volume) 0 Real.pi)]
    congr 1; exact intervalIntegral.integral_congr fun θ _ ↦ by ring
  have hpiece1 :
      |∫ θ in (0 : ℝ)..Real.pi,
          (Real.exp (-(d * t * dispSymbol θ)) - Real.exp (-(d * t) * θ ^ 2)) * θ ^ 2| ≤
        (d / 12) * c ^ (-(7 : ℝ) / 2) * C₆ * t ^ (-(5 : ℝ) / 2) := by
    have hnn : ∀ θ ∈ Icc (0 : ℝ) Real.pi,
        0 ≤ (Real.exp (-(d * t * dispSymbol θ)) - Real.exp (-(d * t) * θ ^ 2)) * θ ^ 2 :=
      fun θ _ ↦ mul_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr
        (by nlinarith [dispSymbol_le_sq θ]))) (sq_nonneg θ)
    have hle_pt : ∀ θ ∈ Icc (0 : ℝ) Real.pi,
        (Real.exp (-(d * t * dispSymbol θ)) - Real.exp (-(d * t) * θ ^ 2)) * θ ^ 2 ≤
          ((d * t) / 12) * (θ ^ 6 * Real.exp (-(c * t) * θ ^ 2)) := fun θ hθ ↦ by
      have hexp_diff : Real.exp (-(d * t * dispSymbol θ)) - Real.exp (-(d * t) * θ ^ 2) ≤
          Real.exp (-(d * t * dispSymbol θ)) * (d * t * (θ ^ 2 - dispSymbol θ)) := by
        rw [show Real.exp (-(d * t * dispSymbol θ)) - Real.exp (-(d * t) * θ ^ 2) =
          Real.exp (-(d * t * dispSymbol θ)) *
            (1 - Real.exp (-(d * t * (θ ^ 2 - dispSymbol θ)))) by
          rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring]
        exact mul_le_mul_of_nonneg_left
          (by linarith [Real.add_one_le_exp (-(d * t * (θ ^ 2 - dispSymbol θ)))])
          (Real.exp_pos _).le
      calc (Real.exp (-(d * t * dispSymbol θ)) - Real.exp (-(d * t) * θ ^ 2)) * θ ^ 2
          ≤ Real.exp (-(d * t * dispSymbol θ)) * (d * t * (θ ^ 2 - dispSymbol θ)) * θ ^ 2 :=
            mul_le_mul_of_nonneg_right hexp_diff (sq_nonneg θ)
        _ ≤ Real.exp (-(c * t) * θ ^ 2) * (d * t * (θ ^ 4 / 12)) * θ ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (exp_neg_dispSymbol_le hdt.le hθ.1 hθ.2)
                (mul_le_mul_of_nonneg_left (sq_sub_dispSymbol_le θ) hdt.le)
                (mul_nonneg hdt.le (sq_sub_dispSymbol_nonneg θ)) (Real.exp_pos _).le)
              (sq_nonneg θ)
        _ = ((d * t) / 12) * (θ ^ 6 * Real.exp (-(c * t) * θ ^ 2)) := by ring
    rw [abs_of_nonneg (intervalIntegral.integral_nonneg Real.pi_pos.le hnn)]
    have hmono := intervalIntegral.integral_mono_on Real.pi_pos.le
      ((by unfold dispSymbol; fun_prop : Continuous _).intervalIntegrable (μ := volume) 0 Real.pi)
      ((by fun_prop : Continuous _).intervalIntegrable (μ := volume) 0 Real.pi) hle_pt
    rw [intervalIntegral.integral_const_mul] at hmono
    have hgauss := intervalIntegral_pow_mul_exp_le (mul_pos hc ht) Real.pi_pos.le 6
    refine (hmono.trans (mul_le_mul_of_nonneg_left hgauss (by positivity))).trans_eq ?_
    rw [show -((((6 : ℕ) : ℝ) + 1) / 2) = -(7 : ℝ) / 2 by norm_num, Real.mul_rpow hc.le ht.le]
    have ht_pow : t * t ^ (-(7 : ℝ) / 2) = t ^ (-(5 : ℝ) / 2) := by
      conv_lhs => arg 1; rw [← Real.rpow_one t]
      rw [← Real.rpow_add ht]; norm_num
    linear_combination (d / 12) * c ^ (-(7 : ℝ) / 2) * C₆ * ht_pow
  have hpiece2 :
      |∫ θ in Ioi Real.pi, θ ^ 2 * Real.exp (-(d * t) * θ ^ 2)| ≤
        Real.pi ^ (-2 : ℤ) * d ^ (-(5 : ℝ) / 2) * C₄ * t ^ (-(5 : ℝ) / 2) := by
    rw [abs_of_nonneg (setIntegral_nonneg measurableSet_Ioi fun θ _ ↦ by positivity)]
    have hpt : ∀ θ ∈ Ioi Real.pi, θ ^ 2 * Real.exp (-(d * t) * θ ^ 2) ≤
        Real.pi ^ (-2 : ℤ) * (θ ^ 4 * Real.exp (-(d * t) * θ ^ 2)) := fun θ hθ ↦ by
      have h1 : 1 ≤ Real.pi ^ (-2 : ℤ) * θ ^ 2 := by
        rw [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, ← div_eq_inv_mul,
          one_le_div (pow_pos Real.pi_pos 2)]
        exact pow_le_pow_left₀ Real.pi_pos.le hθ.le 2
      have h2 : θ ^ 2 * Real.exp (-(d * t) * θ ^ 2) ≤
          (Real.pi ^ (-2 : ℤ) * θ ^ 2) * (θ ^ 2 * Real.exp (-(d * t) * θ ^ 2)) := by
        simpa using mul_le_mul_of_nonneg_right h1
          (by positivity : 0 ≤ θ ^ 2 * Real.exp (-(d * t) * θ ^ 2))
      exact h2.trans_eq (by ring)
    have h1 := setIntegral_mono_on
      ((integrableOn_pow_mul_exp_neg_mul_sq hdt 2).mono_set (Ioi_subset_Ioi Real.pi_pos.le))
      (((integrableOn_pow_mul_exp_neg_mul_sq hdt 4).mono_set
        (Ioi_subset_Ioi Real.pi_pos.le)).const_mul _) measurableSet_Ioi hpt
    rw [integral_const_mul] at h1
    have h2 : ∫ θ in Ioi Real.pi, θ ^ 4 * Real.exp (-(d * t) * θ ^ 2) ≤
        ∫ θ in Ioi (0 : ℝ), θ ^ 4 * Real.exp (-(d * t) * θ ^ 2) :=
      setIntegral_mono_set (integrableOn_pow_mul_exp_neg_mul_sq hdt 4)
        ((ae_restrict_iff' measurableSet_Ioi).mpr <|
          ae_of_all _ fun x hx ↦ mul_nonneg (pow_nonneg hx.le 4) (Real.exp_pos _).le)
        (Eventually.of_forall (Ioi_subset_Ioi Real.pi_pos.le))
    rw [integral_Ioi_pow_mul_exp_neg_mul_sq hdt 4,
      show -((((4 : ℕ) : ℝ) + 1) / 2) = -(5 : ℝ) / 2 by norm_num, Real.mul_rpow hd.le ht.le] at h2
    exact (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))).trans_eq (by ring)
  rw [hdiff_eq, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos ht _)]
  exact ((abs_sub _ _).trans (add_le_add hpiece1 hpiece2)).trans_eq (by dsimp [K]; ring)

private lemma norm_laplaceIntegral_le_of_poly_bound {d t : ℝ} (hd : 0 < d) (ht : 0 < t)
    {R : ℝ → ℂ} (hR : ContinuousOn R (Icc 0 Real.pi)) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hbound : ∀ θ ∈ Ioc (0 : ℝ) Real.pi, ‖R θ‖ ≤ a * θ ^ 3 + b * θ ^ 4) :
    ‖laplaceIntegral d t R‖ ≤
      a * ((4 * d / Real.pi ^ 2) * t) ^ (-(2 : ℝ)) *
          (∫ u in Ioi (0 : ℝ), u ^ 3 * Real.exp (-u ^ 2)) +
        b * ((4 * d / Real.pi ^ 2) * t) ^ (-(5 : ℝ) / 2) *
          (∫ u in Ioi (0 : ℝ), u ^ 4 * Real.exp (-u ^ 2)) := by
  set c : ℝ := 4 * d / Real.pi ^ 2
  have hct : 0 < c * t := by positivity
  rw [laplaceIntegral_def]
  have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
    (f := fun θ ↦ Complex.exp (-((d * t * dispSymbol θ : ℝ) : ℂ)) * R θ) Real.pi_pos.le
  have hint_lhs : IntervalIntegrable
      (fun θ : ℝ ↦ ‖Complex.exp (-((d * t * dispSymbol θ : ℝ) : ℂ)) * R θ‖) volume 0 Real.pi :=
    (((by unfold dispSymbol; fun_prop : Continuous _).continuousOn.mul hR).norm
      ).intervalIntegrable_of_Icc Real.pi_pos.le
  have hint3 : IntervalIntegrable
      (fun θ : ℝ ↦ a * (θ ^ 3 * Real.exp (-(c * t) * θ ^ 2))) volume 0 Real.pi :=
    (by fun_prop : Continuous _).intervalIntegrable 0 Real.pi
  have hint4 : IntervalIntegrable
      (fun θ : ℝ ↦ b * (θ ^ 4 * Real.exp (-(c * t) * θ ^ 2))) volume 0 Real.pi :=
    (by fun_prop : Continuous _).intervalIntegrable 0 Real.pi
  have h2 :
      ∫ θ in (0 : ℝ)..Real.pi, ‖Complex.exp (-((d * t * dispSymbol θ : ℝ) : ℂ)) * R θ‖ ≤
        ∫ θ in (0 : ℝ)..Real.pi,
          (a * (θ ^ 3 * Real.exp (-(c * t) * θ ^ 2)) +
            b * (θ ^ 4 * Real.exp (-(c * t) * θ ^ 2))) := by
    rw [intervalIntegral.integral_of_le Real.pi_pos.le,
      intervalIntegral.integral_of_le Real.pi_pos.le]
    refine setIntegral_mono_on hint_lhs.1 (hint3.add hint4).1 measurableSet_Ioc fun θ hθ ↦ ?_
    rw [norm_mul, Complex.norm_exp, show (-((d * t * dispSymbol θ : ℝ) : ℂ)).re =
      -(d * t * dispSymbol θ) by simp]
    calc Real.exp (-(d * t * dispSymbol θ)) * ‖R θ‖
        ≤ Real.exp (-(c * t) * θ ^ 2) * (a * θ ^ 3 + b * θ ^ 4) :=
          mul_le_mul (exp_neg_dispSymbol_le (mul_pos hd ht).le hθ.1.le hθ.2)
            (hbound θ hθ) (norm_nonneg _) (Real.exp_pos _).le
      _ = _ := by ring
  rw [intervalIntegral.integral_add hint3 hint4,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h2
  have hg3 := intervalIntegral_pow_mul_exp_le hct Real.pi_pos.le 3
  have hg4 := intervalIntegral_pow_mul_exp_le hct Real.pi_pos.le 4
  rw [show -((((3 : ℕ) : ℝ) + 1) / 2) = -(2 : ℝ) by norm_num] at hg3
  rw [show -((((4 : ℕ) : ℝ) + 1) / 2) = -(5 : ℝ) / 2 by norm_num] at hg4
  calc ‖∫ θ in (0 : ℝ)..Real.pi, Complex.exp (-((d * t * dispSymbol θ : ℝ) : ℂ)) * R θ‖
      ≤ _ := h1.trans h2
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hg3 ha) (mul_le_mul_of_nonneg_left hg4 hb)
    _ = _ := by ring

private lemma global_poly_bound_of_continuousOn {R : ℝ → ℂ} (hR : ContinuousOn R (Icc 0 Real.pi))
    {a b₀ δ' : ℝ} (ha : 0 ≤ a) (hb₀ : 0 ≤ b₀) (hδ' : 0 < δ')
    (hloc : ∀ θ ∈ Ioc (0 : ℝ) Real.pi, θ < δ' → ‖R θ‖ ≤ a * θ ^ 3 + b₀ * θ ^ 4) :
    ∃ b, 0 ≤ b ∧ ∀ θ ∈ Ioc (0 : ℝ) Real.pi, ‖R θ‖ ≤ a * θ ^ 3 + b * θ ^ 4 := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hR
  set M : ℝ := max M₀ 0
  set δ : ℝ := min (δ' / 2) Real.pi
  have hδ : 0 < δ := lt_min (half_pos hδ') Real.pi_pos
  have hM : 0 ≤ M := le_max_right _ _
  refine ⟨b₀ + M / δ ^ 4, add_nonneg hb₀ (div_nonneg hM (pow_nonneg hδ.le 4)), fun θ hθ ↦ ?_⟩
  by_cases hle : θ ≤ δ
  · have hlt : θ < δ' := hle.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ'))
    have h1 := hloc θ hθ hlt
    have hadd : 0 ≤ (M / δ ^ 4) * θ ^ 4 :=
      mul_nonneg (div_nonneg hM (pow_nonneg hδ.le 4)) (pow_nonneg hθ.1.le 4)
    linarith
  · have h1 : 1 ≤ θ ^ 4 / δ ^ 4 := by
      rw [one_le_div (pow_pos hδ 4)]
      exact pow_le_pow_left₀ hδ.le (not_le.mp hle).le 4
    have hM_le : ‖R θ‖ ≤ M := (hM₀ θ ⟨hθ.1.le, hθ.2⟩).trans (le_max_left _ _)
    have h2 : ‖R θ‖ ≤ (M / δ ^ 4) * θ ^ 4 := by
      calc ‖R θ‖ ≤ M := hM_le
        _ ≤ M * (θ ^ 4 / δ ^ 4) := by simpa using mul_le_mul_of_nonneg_left h1 hM
        _ = (M / δ ^ 4) * θ ^ 4 := by ring
    have h3 : 0 ≤ a * θ ^ 3 + b₀ * θ ^ 4 :=
      add_nonneg (mul_nonneg ha (pow_nonneg hθ.1.le 3)) (mul_nonneg hb₀ (pow_nonneg hθ.1.le 4))
    linarith

private lemma laplaceIntegral_sub_main_eq (d t : ℝ) {H : ℝ → ℂ}
    (hH_cont : ContinuousOn H (Icc 0 Real.pi)) (A : ℂ) :
    laplaceIntegral d t H -
        A * (((Real.sqrt Real.pi / (4 * d ^ ((3 : ℝ) / 2))) * t ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) =
      laplaceIntegral d t (fun θ ↦ H θ - A * ((θ ^ 2 : ℝ) : ℂ)) +
        A * (((∫ θ in (0 : ℝ)..Real.pi, Real.exp (-(d * t * dispSymbol θ)) * θ ^ 2) -
          (Real.sqrt Real.pi / (4 * d ^ ((3 : ℝ) / 2))) * t ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) := by
  have hH_int := hH_cont.intervalIntegrable_of_Icc (μ := volume) Real.pi_pos.le
  have hsq_int : IntervalIntegrable (fun θ : ℝ ↦ A * ((θ ^ 2 : ℝ) : ℂ)) volume 0 Real.pi :=
    (by fun_prop : Continuous _).intervalIntegrable 0 Real.pi
  have hadd : laplaceIntegral d t H =
      laplaceIntegral d t (fun θ ↦ H θ - A * ((θ ^ 2 : ℝ) : ℂ)) +
        A * laplaceIntegral d t (fun θ ↦ ((θ ^ 2 : ℝ) : ℂ)) := by
    rw [← laplaceIntegral_const_mul, ← laplaceIntegral_add d t (hH_int.sub hsq_int) hsq_int]
    exact congrArg (laplaceIntegral d t) (funext fun θ ↦ by ring)
  have hreal : laplaceIntegral d t (fun θ ↦ ((θ ^ 2 : ℝ) : ℂ)) =
      ((∫ θ in (0 : ℝ)..Real.pi, Real.exp (-(d * t * dispSymbol θ)) * θ ^ 2 : ℝ) : ℂ) := by
    rw [laplaceIntegral_def, ← intervalIntegral.integral_ofReal]
    exact intervalIntegral.integral_congr fun θ _ ↦ by simp [Complex.ofReal_exp]
  rw [hadd, hreal, Complex.ofReal_sub]; ring

private lemma isBigO_complex_laplaceIntegral_sq {d : ℝ} (hd : 0 < d) (A : ℂ) :
    (fun t : ℝ ↦ A * (((∫ θ in (0 : ℝ)..Real.pi, Real.exp (-(d * t * dispSymbol θ)) * θ ^ 2) -
      (Real.sqrt Real.pi / (4 * d ^ ((3 : ℝ) / 2))) * t ^ (-(3 : ℝ) / 2) : ℝ) : ℂ))
      =O[atTop] (fun t : ℝ ↦ t ^ (-(5 : ℝ) / 2)) := by
  have h1 : (fun t : ℝ ↦ (((∫ θ in (0 : ℝ)..Real.pi, Real.exp (-(d * t * dispSymbol θ)) * θ ^ 2) -
      (Real.sqrt Real.pi / (4 * d ^ ((3 : ℝ) / 2))) * t ^ (-(3 : ℝ) / 2) : ℝ) : ℂ))
      =O[atTop] (fun t : ℝ ↦ t ^ (-(5 : ℝ) / 2)) := by
    simpa only [isBigO_iff, Complex.norm_real] using isBigO_laplaceIntegral_sq hd
  exact (isBigO_const_mul_self A _ atTop).trans h1

/-- Second-moment Laplace asymptotic on `[0, π]`: if `H` is continuous on `[0, π]` and
`H θ - A * θ ^ 2 = o(θ ^ 3)` as `θ → 0⁺`, then
`laplaceIntegral d t H - A * (√π / (4 * d^(3/2))) * t^(-3/2) = o(t^(-2))` as `t → ∞`. -/
theorem isLittleO_laplaceIntegral_secondMoment {d : ℝ} (hd : 0 < d) {H : ℝ → ℂ}
    (hH_cont : ContinuousOn H (Icc 0 Real.pi)) (A : ℂ)
    (hH_asymp : (fun θ : ℝ ↦ H θ - A * ((θ ^ 2 : ℝ) : ℂ)) =o[𝓝[>] (0 : ℝ)]
      (fun θ : ℝ ↦ θ ^ 3)) :
    (fun t : ℝ ↦ laplaceIntegral d t H -
      A * (((Real.sqrt Real.pi / (4 * d ^ ((3 : ℝ) / 2))) * t ^ (-(3 : ℝ) / 2) : ℝ) : ℂ))
      =o[atTop] (fun t : ℝ ↦ t ^ (-(2 : ℝ))) := by
  let R : ℝ → ℂ := fun θ ↦ H θ - A * ((θ ^ 2 : ℝ) : ℂ)
  have hR_cont : ContinuousOn R (Icc 0 Real.pi) :=
    hH_cont.sub (by fun_prop : Continuous fun θ : ℝ ↦ A * ((θ ^ 2 : ℝ) : ℂ)).continuousOn
  have hpow : (fun t : ℝ ↦ t ^ (-(5 : ℝ) / 2)) =o[atTop] (fun t : ℝ ↦ t ^ (-(2 : ℝ))) := by
    rw [isLittleO_iff_tendsto' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht h0
      exact absurd h0 (Real.rpow_pos_of_pos ht _).ne')]
    have hhalf : Tendsto (fun t : ℝ ↦ t ^ (-(1 : ℝ) / 2)) atTop (𝓝 0) := by
      simpa [neg_div] using tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 2 by norm_num)
    refine hhalf.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [← Real.rpow_sub ht]; norm_num
  have hrem_part : (fun t : ℝ ↦ laplaceIntegral d t R) =o[atTop] (fun t : ℝ ↦ t ^ (-(2 : ℝ))) := by
    set c : ℝ := 4 * d / Real.pi ^ 2
    have hc : 0 < c := by positivity
    set C₃ : ℝ := ∫ u in Ioi (0 : ℝ), u ^ 3 * Real.exp (-u ^ 2)
    set C₄ : ℝ := ∫ u in Ioi (0 : ℝ), u ^ 4 * Real.exp (-u ^ 2)
    have hC₃ : 0 ≤ C₃ := setIntegral_nonneg measurableSet_Ioi fun u hu ↦
      mul_nonneg (pow_nonneg hu.le 3) (Real.exp_pos _).le
    rw [isLittleO_iff]
    intro ε hε
    set D : ℝ := c ^ (-(2 : ℝ)) * C₃ + 1
    have hD : 0 < D := by have := Real.rpow_pos_of_pos hc (-(2 : ℝ)); positivity
    set η : ℝ := (ε / 2) / D
    have hη : 0 < η := by positivity
    have hev := isLittleO_iff.mp hH_asymp hη
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ', hδ', hloc⟩ := hev
    obtain ⟨b, hb_nn, hbound⟩ := global_poly_bound_of_continuousOn hR_cont hη.le le_rfl hδ'
      fun θ hθ hlt ↦ by
        have h1 := hloc (by rwa [Real.dist_eq, sub_zero, abs_of_pos hθ.1]) hθ.1
        rw [Real.norm_eq_abs, abs_of_pos (pow_pos hθ.1 3)] at h1
        simpa [R] using h1
    set B : ℝ := b * c ^ (-(5 : ℝ) / 2) * C₄
    have hmul : Tendsto (fun t : ℝ ↦ B * t ^ (-(1 : ℝ) / 2)) atTop (𝓝 0) := by
      simpa [neg_div] using (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).const_mul B
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      hmul.eventually (gt_mem_nhds (half_pos hε))] with t ht hlt
    have hlap := norm_laplaceIntegral_le_of_poly_bound hd ht hR_cont hη.le hb_nn hbound
    rw [Real.mul_rpow hc.le ht.le, Real.mul_rpow hc.le ht.le] at hlap
    have hle_D : η * (c ^ (-(2 : ℝ)) * C₃) ≤ ε / 2 :=
      (mul_le_mul_of_nonneg_left (by dsimp [D]; linarith) hη.le).trans_eq
        (div_mul_cancel₀ (ε / 2) hD.ne')
    have hfirst : η * (c ^ (-(2 : ℝ)) * t ^ (-(2 : ℝ))) * C₃ ≤ (ε / 2) * t ^ (-(2 : ℝ)) :=
      (show η * (c ^ (-(2 : ℝ)) * t ^ (-(2 : ℝ))) * C₃ =
        (η * (c ^ (-(2 : ℝ)) * C₃)) * t ^ (-(2 : ℝ)) by ring).trans_le
        (mul_le_mul_of_nonneg_right hle_D (Real.rpow_pos_of_pos ht _).le)
    have hpow' : t ^ (-(5 : ℝ) / 2) = t ^ (-(1 : ℝ) / 2) * t ^ (-(2 : ℝ)) := by
      rw [← Real.rpow_add ht]; norm_num
    have hsecond : b * (c ^ (-(5 : ℝ) / 2) * t ^ (-(5 : ℝ) / 2)) * C₄ ≤
        (ε / 2) * t ^ (-(2 : ℝ)) := by
      rw [show b * (c ^ (-(5 : ℝ) / 2) * t ^ (-(5 : ℝ) / 2)) * C₄ =
        (B * t ^ (-(1 : ℝ) / 2)) * t ^ (-(2 : ℝ)) by dsimp [B]; rw [hpow']; ring]
      exact mul_le_mul_of_nonneg_right hlt.le (Real.rpow_pos_of_pos ht _).le
    rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos ht _)]
    linarith
  exact (hrem_part.add ((isBigO_complex_laplaceIntegral_sq hd A).trans_isLittleO hpow)).congr'
    (Eventually.of_forall fun t ↦ (laplaceIntegral_sub_main_eq d t hH_cont A).symm) EventuallyEq.rfl

/-- Third-moment Laplace asymptotic on `[0, π]`: if `H` is continuous on `[0, π]` and
`H θ - A * θ ^ 2 = O(θ ^ 4)` as `θ → 0⁺`, then
`laplaceIntegral d t H - A * (√π / (4 * d^(3/2))) * t^(-3/2) = O(t^(-5/2))` as `t → ∞`. -/
theorem isBigO_laplaceIntegral_thirdMoment {d : ℝ} (hd : 0 < d) {H : ℝ → ℂ}
    (hH_cont : ContinuousOn H (Icc 0 Real.pi)) (A : ℂ)
    (hH_asymp : (fun θ : ℝ ↦ H θ - A * ((θ ^ 2 : ℝ) : ℂ)) =O[𝓝[>] (0 : ℝ)]
      (fun θ : ℝ ↦ θ ^ 4)) :
    (fun t : ℝ ↦ laplaceIntegral d t H -
      A * (((Real.sqrt Real.pi / (4 * d ^ ((3 : ℝ) / 2))) * t ^ (-(3 : ℝ) / 2) : ℝ) : ℂ))
      =O[atTop] (fun t : ℝ ↦ t ^ (-(5 : ℝ) / 2)) := by
  let R : ℝ → ℂ := fun θ ↦ H θ - A * ((θ ^ 2 : ℝ) : ℂ)
  have hR_cont : ContinuousOn R (Icc 0 Real.pi) :=
    hH_cont.sub (by fun_prop : Continuous fun θ : ℝ ↦ A * ((θ ^ 2 : ℝ) : ℂ)).continuousOn
  have hrem_part : (fun t : ℝ ↦ laplaceIntegral d t R) =O[atTop]
      (fun t : ℝ ↦ t ^ (-(5 : ℝ) / 2)) := by
    set c : ℝ := 4 * d / Real.pi ^ 2
    have hc : 0 < c := by positivity
    set C₄ : ℝ := ∫ u in Ioi (0 : ℝ), u ^ 4 * Real.exp (-u ^ 2)
    obtain ⟨C₀, hC₀⟩ := hH_asymp.bound
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hC₀
    obtain ⟨δ', hδ', hloc⟩ := hC₀
    obtain ⟨b, hb_nn, hbound⟩ := global_poly_bound_of_continuousOn hR_cont le_rfl
      (le_max_right C₀ 0) hδ' fun θ hθ hlt ↦ by
        have h1 := hloc (by rwa [Real.dist_eq, sub_zero, abs_of_pos hθ.1]) hθ.1
        rw [Real.norm_eq_abs, abs_of_pos (pow_pos hθ.1 4)] at h1
        rw [zero_mul, zero_add]
        exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left C₀ 0) (pow_nonneg hθ.1.le 4))
    refine IsBigO.of_bound (b * c ^ (-(5 : ℝ) / 2) * C₄) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hlap := norm_laplaceIntegral_le_of_poly_bound hd ht hR_cont le_rfl hb_nn hbound
    rw [zero_mul, zero_mul, zero_add, Real.mul_rpow hc.le ht.le] at hlap
    rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos ht _)]
    exact hlap.trans_eq (by ring)
  exact (hrem_part.add (isBigO_complex_laplaceIntegral_sq hd A)).congr'
    (Eventually.of_forall fun t ↦ (laplaceIntegral_sub_main_eq d t hH_cont A).symm) EventuallyEq.rfl

/-! ### Sine series moment expansions at `θ → 0⁺` -/

/-- Global quadratic remainder bound `|sin r - r| ≤ 2 * r ^ 2` for every real `r`. -/
theorem abs_sin_sub_le_two_mul_sq (r : ℝ) : |Real.sin r - r| ≤ 2 * r ^ 2 := by
  by_cases hr : |r| ≤ 1
  · have h1 : |Real.sin r - r| ≤ |r| ^ 3 / 6 := by
      rw [abs_sub_comm]; exact Real.abs_sub_sin_le r
    have h2 : |r| ^ 3 ≤ |r| ^ 2 := by nlinarith [abs_nonneg r, sq_nonneg |r|]
    linarith [sq_abs r, sq_nonneg r]
  · have hgt : 1 < |r| := not_le.mp hr
    nlinarith [hgt, abs_sub (Real.sin r) r, Real.abs_sin_le_one r, sq_abs r]

/-- Global cubic remainder bound `|sin r - r| ≤ |r| ^ 3 / 6` for every real `r`. -/
theorem abs_sin_sub_le_cube_div_six (r : ℝ) : |Real.sin r - r| ≤ |r| ^ 3 / 6 := by
  rw [abs_sub_comm]; exact Real.abs_sub_sin_le r

private lemma summable_sin_series_of_moment {c : ℕ → ℂ} {k : ℕ}
    (hc : Summable (fun y : ℕ ↦ ((y + 1 : ℕ) : ℝ) ^ k * ‖c y‖)) (θ : ℝ) :
    Summable (fun y : ℕ ↦ c y * Complex.sin ((((y + 1 : ℕ) : ℝ) * θ : ℝ) : ℂ)) := by
  refine Summable.of_norm_bounded (g := fun y ↦ ((y + 1 : ℕ) : ℝ) ^ k * ‖c y‖) hc fun y ↦ ?_
  rw [norm_mul, ← Complex.ofReal_sin, Complex.norm_real, Real.norm_eq_abs]
  have h1 : (1 : ℝ) ≤ ((y + 1 : ℕ) : ℝ) ^ k := one_le_pow₀ (by exact_mod_cast Nat.succ_pos y)
  calc ‖c y‖ * |Real.sin (((y + 1 : ℕ) : ℝ) * θ)|
      ≤ ‖c y‖ * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (norm_nonneg _)
    _ ≤ ((y + 1 : ℕ) : ℝ) ^ k * ‖c y‖ := by
      rw [mul_one]; exact le_mul_of_one_le_left (norm_nonneg _) h1

private lemma summable_linear_series_of_moment {c : ℕ → ℂ} {k : ℕ} (hk : 1 ≤ k)
    (hc : Summable (fun y : ℕ ↦ ((y + 1 : ℕ) : ℝ) ^ k * ‖c y‖)) :
    Summable (fun y : ℕ ↦ ((y + 1 : ℕ) : ℂ) * c y) := by
  refine Summable.of_norm_bounded (g := fun y ↦ ((y + 1 : ℕ) : ℝ) ^ k * ‖c y‖) hc fun y ↦ ?_
  rw [norm_mul, Complex.norm_natCast]
  have h1 : ((y + 1 : ℕ) : ℝ) ≤ ((y + 1 : ℕ) : ℝ) ^ k := by
    simpa only [pow_one] using
      pow_le_pow_right₀ (by exact_mod_cast Nat.succ_pos y : (1 : ℝ) ≤ ((y + 1 : ℕ) : ℝ)) hk
  exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)

private lemma tsum_sin_sub_linear_eq {c : ℕ → ℂ} {k : ℕ} (hk : 1 ≤ k)
    (hc : Summable (fun y : ℕ ↦ ((y + 1 : ℕ) : ℝ) ^ k * ‖c y‖)) (θ : ℝ) :
    (∑' y : ℕ, c y * Complex.sin ((((y + 1 : ℕ) : ℝ) * θ : ℝ) : ℂ)) -
        (θ : ℂ) * ∑' y : ℕ, ((y + 1 : ℕ) : ℂ) * c y =
      ∑' y : ℕ, c y *
        ((Real.sin (((y + 1 : ℕ) : ℝ) * θ) - ((y + 1 : ℕ) : ℝ) * θ : ℝ) : ℂ) := by
  have h1 := summable_sin_series_of_moment hc θ
  have h2 := (summable_linear_series_of_moment hk hc).mul_left (θ : ℂ)
  rw [← tsum_mul_left, ← h1.tsum_sub h2]
  refine tsum_congr fun y ↦ ?_
  rw [← Complex.ofReal_sin, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_natCast]; ring

/-- Second-moment small-angle expansion of a Fourier sine series: if
`∑ (y + 1)^2 * ‖c y‖ < ∞`, then
`(∑' y, c y * sin ((y + 1) * θ)) - θ * ∑' y, (y + 1) * c y = o(θ^2)` as `θ → 0⁺`. -/
theorem isLittleO_tsum_sin_secondMoment {c : ℕ → ℂ}
    (hc : Summable (fun y : ℕ ↦ ((y + 1 : ℕ) : ℝ) ^ 2 * ‖c y‖)) :
    (fun θ : ℝ ↦ (∑' y : ℕ, c y * Complex.sin ((((y + 1 : ℕ) : ℝ) * θ : ℝ) : ℂ)) -
      (θ : ℂ) * ∑' y : ℕ, ((y + 1 : ℕ) : ℂ) * c y)
      =o[𝓝[>] (0 : ℝ)] (fun θ : ℝ ↦ θ ^ 2) := by
  rw [← isLittleO_norm_left, isLittleO_iff_tendsto' (by
    filter_upwards [self_mem_nhdsWithin] with θ hθ hsq
    exact absurd hsq (pow_pos hθ 2).ne')]
  have htsum : Tendsto
      (fun θ : ℝ ↦ ∑' y : ℕ, ((θ ^ 2 : ℝ) : ℂ)⁻¹ *
        (c y * ((Real.sin (((y + 1 : ℕ) : ℝ) * θ) - ((y + 1 : ℕ) : ℝ) * θ : ℝ) : ℂ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (∑' _ : ℕ, (0 : ℂ))) := by
    refine tendsto_tsum_of_dominated_convergence (hc.mul_left 2) (fun y ↦ ?_) ?_
    · have hlim : Tendsto (fun θ : ℝ ↦ ‖c y‖ * ((y + 1 : ℕ) : ℝ) ^ 3 / 6 * θ)
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa using (tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.tendsto (0 : ℝ))).const_mul
          (‖c y‖ * ((y + 1 : ℕ) : ℝ) ^ 3 / 6)
      refine squeeze_zero_norm' ?_ hlim
      filter_upwards [self_mem_nhdsWithin] with θ hθ
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (pow_pos hθ 2), norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hcube := abs_sin_sub_le_cube_div_six (((y + 1 : ℕ) : ℝ) * θ)
      rw [abs_of_pos (mul_pos (by exact_mod_cast Nat.succ_pos y) hθ), mul_pow] at hcube
      calc (θ ^ 2)⁻¹ * (‖c y‖ * |Real.sin (((y + 1 : ℕ) : ℝ) * θ) - ((y + 1 : ℕ) : ℝ) * θ|)
          ≤ (θ ^ 2)⁻¹ * (‖c y‖ * (((y + 1 : ℕ) : ℝ) ^ 3 * θ ^ 3 / 6)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcube (norm_nonneg _))
              (by positivity)
        _ = ‖c y‖ * ((y + 1 : ℕ) : ℝ) ^ 3 / 6 * θ := by field_simp [hθ.ne']
    · filter_upwards [self_mem_nhdsWithin] with θ hθ y
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (pow_pos hθ 2), norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hsq := abs_sin_sub_le_two_mul_sq (((y + 1 : ℕ) : ℝ) * θ)
      calc (θ ^ 2)⁻¹ * (‖c y‖ * |Real.sin (((y + 1 : ℕ) : ℝ) * θ) - ((y + 1 : ℕ) : ℝ) * θ|)
          ≤ (θ ^ 2)⁻¹ * (‖c y‖ * (2 * (((y + 1 : ℕ) : ℝ) * θ) ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (norm_nonneg _))
              (by positivity)
        _ = 2 * (((y + 1 : ℕ) : ℝ) ^ 2 * ‖c y‖) := by rw [mul_pow]; field_simp [hθ.ne']
  rw [tsum_zero] at htsum
  have hnorm : Tendsto
      (fun θ : ℝ ↦ ‖((θ ^ 2 : ℝ) : ℂ)⁻¹ *
        ∑' y : ℕ, c y * ((Real.sin (((y + 1 : ℕ) : ℝ) * θ) - ((y + 1 : ℕ) : ℝ) * θ : ℝ) : ℂ)‖)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [tsum_mul_left] using htsum.norm
  refine hnorm.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with θ hθ
  rw [tsum_sin_sub_linear_eq (by decide) hc θ, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (pow_pos hθ 2), inv_mul_eq_div]

/-- Third-moment small-angle expansion of a Fourier sine series: if
`∑ (y + 1)^3 * ‖c y‖ < ∞`, then
`(∑' y, c y * sin ((y + 1) * θ)) - θ * ∑' y, (y + 1) * c y = O(θ^3)` as `θ → 0⁺`. -/
theorem isBigO_tsum_sin_thirdMoment {c : ℕ → ℂ}
    (hc : Summable (fun y : ℕ ↦ ((y + 1 : ℕ) : ℝ) ^ 3 * ‖c y‖)) :
    (fun θ : ℝ ↦ (∑' y : ℕ, c y * Complex.sin ((((y + 1 : ℕ) : ℝ) * θ : ℝ) : ℂ)) -
      (θ : ℂ) * ∑' y : ℕ, ((y + 1 : ℕ) : ℂ) * c y)
      =O[𝓝[>] (0 : ℝ)] (fun θ : ℝ ↦ θ ^ 3) := by
  refine IsBigO.of_bound ((∑' y : ℕ, ((y + 1 : ℕ) : ℝ) ^ 3 * ‖c y‖) / 6) ?_
  filter_upwards [self_mem_nhdsWithin] with θ hθ
  rw [tsum_sin_sub_linear_eq (by decide) hc θ, Real.norm_eq_abs, abs_of_pos (pow_pos hθ 3)]
  have hdom := hc.mul_right (θ ^ 3 / 6)
  have hle (y : ℕ) :
      ‖c y * ((Real.sin (((y + 1 : ℕ) : ℝ) * θ) - ((y + 1 : ℕ) : ℝ) * θ : ℝ) : ℂ)‖ ≤
        ((y + 1 : ℕ) : ℝ) ^ 3 * ‖c y‖ * (θ ^ 3 / 6) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hcube := abs_sin_sub_le_cube_div_six (((y + 1 : ℕ) : ℝ) * θ)
    rw [abs_of_pos (mul_pos (by exact_mod_cast Nat.succ_pos y) hθ), mul_pow] at hcube
    calc ‖c y‖ * |Real.sin (((y + 1 : ℕ) : ℝ) * θ) - ((y + 1 : ℕ) : ℝ) * θ|
        ≤ ‖c y‖ * (((y + 1 : ℕ) : ℝ) ^ 3 * θ ^ 3 / 6) :=
          mul_le_mul_of_nonneg_left hcube (norm_nonneg _)
      _ = ((y + 1 : ℕ) : ℝ) ^ 3 * ‖c y‖ * (θ ^ 3 / 6) := by ring
  have hsub := hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle
  calc ‖∑' y : ℕ, c y * ((Real.sin (((y + 1 : ℕ) : ℝ) * θ) - ((y + 1 : ℕ) : ℝ) * θ : ℝ) : ℂ)‖
      ≤ ∑' y : ℕ,
          ‖c y * ((Real.sin (((y + 1 : ℕ) : ℝ) * θ) - ((y + 1 : ℕ) : ℝ) * θ : ℝ) : ℂ)‖ :=
        norm_tsum_le_tsum_norm hsub
    _ ≤ ∑' y : ℕ, ((y + 1 : ℕ) : ℝ) ^ 3 * ‖c y‖ * (θ ^ 3 / 6) := hsub.tsum_le_tsum hle hdom
    _ = (∑' y : ℕ, ((y + 1 : ℕ) : ℝ) ^ 3 * ‖c y‖) / 6 * θ ^ 3 := by rw [tsum_mul_right]; ring

/-! ### Smoothness of sine series and `O(t⁻¹)` oscillatory cosine integral decay -/

/-- `C^n` regularity of a real Fourier sine series whose coefficients have finite `n`-th moment. -/
theorem contDiff_tsum_real_sin_of_moment {n : ℕ} {c : ℕ → ℝ}
    (hc : Summable (fun y : ℕ ↦ ((y + 1 : ℕ) : ℝ) ^ n * |c y|)) :
    ContDiff ℝ n (fun θ : ℝ ↦ ∑' y : ℕ, c y * Real.sin (((y + 1 : ℕ) : ℝ) * θ)) := by
  refine contDiff_tsum (v := fun _ y ↦ ((y + 1 : ℕ) : ℝ) ^ n * |c y|)
    (fun y ↦ by fun_prop) (fun _ _ ↦ hc) fun k y θ hk ↦ ?_
  have hk' : k ≤ n := ENat.natCast_le_natCast.mp hk
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_const_mul_field]
  have hcomp := congrFun (iteratedDeriv_comp_const_mul (n := k)
    (Real.contDiff_sin.of_le le_top) (((y + 1 : ℕ) : ℝ))) θ
  change ‖c y * iteratedDeriv k (fun x : ℝ ↦ Real.sin (((y + 1 : ℕ) : ℝ) * x)) θ‖ ≤ _
  rw [hcomp, norm_mul, Real.norm_eq_abs, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (a := ((y + 1 : ℕ) : ℝ) ^ k) (pow_nonneg (Nat.cast_nonneg _) k)]
  have hpow : ((y + 1 : ℕ) : ℝ) ^ k ≤ ((y + 1 : ℕ) : ℝ) ^ n :=
    pow_le_pow_right₀ (by exact_mod_cast Nat.succ_pos y : (1 : ℝ) ≤ ((y + 1 : ℕ) : ℝ)) hk'
  calc |c y| * (((y + 1 : ℕ) : ℝ) ^ k * |iteratedDeriv k Real.sin (((y + 1 : ℕ) : ℝ) * θ)|)
      ≤ |c y| * (((y + 1 : ℕ) : ℝ) ^ k * 1) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Real.abs_iteratedDeriv_sin_le_one k _) (by positivity))
          (abs_nonneg _)
    _ = ((y + 1 : ℕ) : ℝ) ^ k * |c y| := by ring
    _ ≤ ((y + 1 : ℕ) : ℝ) ^ n * |c y| := mul_le_mul_of_nonneg_right hpow (abs_nonneg _)

/-- `C^n` regularity of a complex Fourier sine series whose coefficients have finite `n`-th
moment. -/
theorem contDiff_tsum_sin_of_moment {n : ℕ} {c : ℕ → ℂ}
    (hc : Summable (fun y : ℕ ↦ ((y + 1 : ℕ) : ℝ) ^ n * ‖c y‖)) :
    ContDiff ℝ n (fun θ : ℝ ↦ ∑' y : ℕ, c y * Complex.sin ((((y + 1 : ℕ) : ℝ) * θ : ℝ) : ℂ)) := by
  have hre : Summable (fun y : ℕ ↦ ((y + 1 : ℕ) : ℝ) ^ n * |(c y).re|) :=
    hc.of_nonneg_of_le (fun _ ↦ by positivity) fun y ↦
      mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm (c y)) (by positivity)
  have him : Summable (fun y : ℕ ↦ ((y + 1 : ℕ) : ℝ) ^ n * |(c y).im|) :=
    hc.of_nonneg_of_le (fun _ ↦ by positivity) fun y ↦
      mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm (c y)) (by positivity)
  have hsum_real (d : ℕ → ℝ) (hd : Summable (fun y : ℕ ↦ ((y + 1 : ℕ) : ℝ) ^ n * |d y|)) (θ : ℝ) :
      Summable (fun y : ℕ ↦ d y * Real.sin (((y + 1 : ℕ) : ℝ) * θ)) :=
    Summable.of_norm_bounded (g := fun y ↦ ((y + 1 : ℕ) : ℝ) ^ n * |d y|) hd fun y ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      refine (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)).trans ?_
      rw [mul_one]
      exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (by exact_mod_cast Nat.succ_pos y))
  have heq : (fun θ : ℝ ↦ ∑' y : ℕ, c y * Complex.sin ((((y + 1 : ℕ) : ℝ) * θ : ℝ) : ℂ)) =
      fun θ : ℝ ↦
        ((∑' y : ℕ, (c y).re * Real.sin (((y + 1 : ℕ) : ℝ) * θ) : ℝ) : ℂ) +
        ((∑' y : ℕ, (c y).im * Real.sin (((y + 1 : ℕ) : ℝ) * θ) : ℝ) : ℂ) * Complex.I := by
    ext θ
    have hs1 := Complex.summable_ofReal.mpr (hsum_real (fun y ↦ (c y).re) hre θ)
    have hs2 := (Complex.summable_ofReal.mpr (hsum_real (fun y ↦ (c y).im) him θ)).mul_right
      Complex.I
    rw [Complex.ofReal_tsum, Complex.ofReal_tsum, ← tsum_mul_right, ← hs1.tsum_add hs2]
    exact tsum_congr fun y ↦ by
      rw [← Complex.ofReal_sin, Complex.ofReal_mul, Complex.ofReal_mul,
        mul_right_comm _ _ Complex.I, ← add_mul, Complex.re_add_im]
  rw [heq]
  exact (Complex.ofRealCLM.contDiff.comp (contDiff_tsum_real_sin_of_moment hre)).add
    ((Complex.ofRealCLM.contDiff.comp (contDiff_tsum_real_sin_of_moment him)).mul contDiff_const)

/-- `C^3` regularity of a complex Fourier sine series with finite third moment. -/
theorem contDiff_tsum_sin_of_thirdMoment {c : ℕ → ℂ}
    (hc : Summable (fun y : ℕ ↦ ((y + 1 : ℕ) : ℝ) ^ 3 * ‖c y‖)) :
    ContDiff ℝ 3 (fun θ : ℝ ↦ ∑' y : ℕ, c y * Complex.sin ((((y + 1 : ℕ) : ℝ) * θ : ℝ) : ℂ)) :=
  contDiff_tsum_sin_of_moment hc

/-- Any complex Fourier sine series vanishes at `θ = 0`. -/
theorem tsum_sin_zero (c : ℕ → ℂ) :
    (∑' y : ℕ, c y * Complex.sin ((((y + 1 : ℕ) : ℝ) * (0 : ℝ) : ℝ) : ℂ)) = 0 := by
  simp

/-- Any complex Fourier sine series vanishes at `θ = π`. -/
theorem tsum_sin_pi (c : ℕ → ℂ) :
    (∑' y : ℕ, c y * Complex.sin ((((y + 1 : ℕ) : ℝ) * Real.pi : ℝ) : ℂ)) = 0 := by
  have h : (fun y : ℕ ↦ c y * Complex.sin ((((y + 1 : ℕ) : ℝ) * Real.pi : ℝ) : ℂ)) =
      fun _ ↦ 0 := funext fun y ↦ by
    rw [← Complex.ofReal_sin, Real.sin_nat_mul_pi, Complex.ofReal_zero, mul_zero]
  rw [h, tsum_zero]

private lemma sin_quotient_bounds_of_contDiff_two {h : ℝ → ℂ} (hh : ContDiff ℝ 2 h)
    (h0 : h 0 = 0) (hpi : h Real.pi = 0) (hd0 : deriv h 0 = 0) (hdpi : deriv h Real.pi = 0) :
    ∃ K, 0 ≤ K ∧
      (∀ θ ∈ Icc (0 : ℝ) Real.pi, ‖h θ‖ ≤ K * θ ^ 2 ∧ ‖h θ‖ ≤ K * (Real.pi - θ) ^ 2 ∧
        ‖deriv h θ‖ ≤ K * θ ∧ ‖deriv h θ‖ ≤ K * (Real.pi - θ)) := by
  have hh_diff : Differentiable ℝ h := hh.differentiable (by decide)
  have hh'_diff : Differentiable ℝ (deriv h) := hh.differentiable_deriv_two
  have hh''_cont : Continuous (deriv (deriv h)) :=
    (hh.deriv' (n := 1)).continuous_deriv_one
  obtain ⟨K₀, hK₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hh''_cont.continuousOn (s := Icc (0 : ℝ) Real.pi))
  refine ⟨max K₀ 0, le_max_right _ _, fun θ hθ ↦ ?_⟩
  set K : ℝ := max K₀ 0
  have hK_le : ∀ x ∈ Icc (0 : ℝ) Real.pi, ‖deriv (deriv h) x‖ ≤ K := fun x hx ↦
    (hK₀ x hx).trans (le_max_left _ _)
  have hd_zero : ∀ x ∈ Icc (0 : ℝ) Real.pi, ‖deriv h x‖ ≤ K * x := fun x hx ↦ by
    simpa [hd0, Real.norm_eq_abs, abs_of_nonneg hx.1] using
      (convex_Icc (0 : ℝ) Real.pi).norm_image_sub_le_of_norm_deriv_le
        (fun y _ ↦ hh'_diff.differentiableAt) hK_le (left_mem_Icc.mpr Real.pi_pos.le) hx
  have hd_pi : ∀ x ∈ Icc (0 : ℝ) Real.pi, ‖deriv h x‖ ≤ K * (Real.pi - x) := fun x hx ↦ by
    have h1 := (convex_Icc (0 : ℝ) Real.pi).norm_image_sub_le_of_norm_deriv_le
      (fun y _ ↦ hh'_diff.differentiableAt) hK_le (right_mem_Icc.mpr Real.pi_pos.le) hx
    rwa [hdpi, sub_zero, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hx.2)] at h1
  have hh_zero : ‖h θ‖ ≤ K * θ ^ 2 := by
    have h1 := (convex_Icc (0 : ℝ) θ).norm_image_sub_le_of_norm_deriv_le
      (fun y _ ↦ hh_diff.differentiableAt)
      (fun y (hy : y ∈ Icc (0 : ℝ) θ) ↦ (hd_zero y ⟨hy.1, hy.2.trans hθ.2⟩).trans
        (mul_le_mul_of_nonneg_left hy.2 (le_max_right _ _)))
      (left_mem_Icc.mpr hθ.1) (right_mem_Icc.mpr hθ.1)
    rw [h0, sub_zero, sub_zero, Real.norm_eq_abs, abs_of_nonneg hθ.1] at h1
    exact h1.trans_eq (by ring)
  have hh_pi : ‖h θ‖ ≤ K * (Real.pi - θ) ^ 2 := by
    have h1 := (convex_Icc θ Real.pi).norm_image_sub_le_of_norm_deriv_le
      (fun y _ ↦ hh_diff.differentiableAt)
      (fun y (hy : y ∈ Icc θ Real.pi) ↦ (hd_pi y ⟨hθ.1.trans hy.1, hy.2⟩).trans
        (mul_le_mul_of_nonneg_left (sub_le_sub_left hy.1 Real.pi) (le_max_right _ _)))
      (right_mem_Icc.mpr hθ.2) (left_mem_Icc.mpr hθ.2)
    rw [hpi, sub_zero, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hθ.2)] at h1
    exact h1.trans_eq (by ring)
  exact ⟨hh_zero, hh_pi, hd_zero θ hθ, hd_pi θ hθ⟩

private lemma sin_quotient_exists {h : ℝ → ℂ} (hh : ContDiff ℝ 2 h)
    (h0 : h 0 = 0) (hpi : h Real.pi = 0) (hd0 : deriv h 0 = 0) (hdpi : deriv h Real.pi = 0) :
    ∃ (F F' : ℝ → ℂ) (C : ℝ), 0 ≤ C ∧ F 0 = 0 ∧ F Real.pi = 0 ∧
      ContinuousOn F (Icc 0 Real.pi) ∧
      (∀ θ ∈ Ioo (0 : ℝ) Real.pi, F θ = h θ / (Real.sin θ : ℂ)) ∧
      (∀ θ ∈ Ioo (0 : ℝ) Real.pi, HasDerivAt F (F' θ) θ) ∧
      (∀ θ : ℝ, ‖F' θ‖ ≤ C) ∧ IntervalIntegrable F' volume 0 Real.pi := by
  have hh_diff : Differentiable ℝ h := hh.differentiable (by decide)
  have hh'_cont : Continuous (deriv h) := hh.continuous_deriv (by decide)
  obtain ⟨K, hK_nn, hbounds⟩ := sin_quotient_bounds_of_contDiff_two hh h0 hpi hd0 hdpi
  let F : ℝ → ℂ := fun θ ↦ if θ ∈ Ioo (0 : ℝ) Real.pi then h θ / (Real.sin θ : ℂ) else 0
  let F' : ℝ → ℂ := fun θ ↦
    if θ ∈ Ioo (0 : ℝ) Real.pi then
      (deriv h θ * (Real.sin θ : ℂ) - h θ * (Real.cos θ : ℂ)) / ((Real.sin θ : ℂ) ^ 2)
    else 0
  have hsin_pos : ∀ θ ∈ Ioo (0 : ℝ) Real.pi, 0 < Real.sin θ :=
    fun θ hθ ↦ Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hF_deriv : ∀ θ ∈ Ioo (0 : ℝ) Real.pi, HasDerivAt F (F' θ) θ := by
    intro θ hθ
    have hq := (hh_diff.differentiableAt.hasDerivAt).div ((Real.hasDerivAt_sin θ).ofReal_comp)
      (Complex.ofReal_ne_zero.mpr (hsin_pos θ hθ).ne')
    have hev : F =ᶠ[𝓝 θ] (fun x : ℝ ↦ h x / (Real.sin x : ℂ)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hθ] with x hx; simp only [F, hx, ↓reduceIte]
    simpa only [F', hθ, ↓reduceIte] using hq.congr_of_eventuallyEq hev
  let distEnd : ℝ → ℝ := fun θ ↦ min θ (Real.pi - θ)
  have hsin_bounds : ∀ θ ∈ Ioo (0 : ℝ) Real.pi,
      0 < distEnd θ ∧ 2 / Real.pi * distEnd θ ≤ Real.sin θ ∧ Real.sin θ ≤ distEnd θ := by
    intro θ hθ
    refine ⟨lt_min hθ.1 (sub_pos.mpr hθ.2), ?_,
      le_min (Real.sin_le hθ.1.le)
        (by rw [← Real.sin_pi_sub]; exact Real.sin_le (sub_nonneg.mpr hθ.2.le))⟩
    by_cases hhalf : θ ≤ Real.pi / 2
    · rw [show distEnd θ = θ from min_eq_left (by linarith)]; exact Real.mul_le_sin hθ.1.le hhalf
    · rw [show distEnd θ = Real.pi - θ from min_eq_right (by linarith), ← Real.sin_pi_sub]
      exact Real.mul_le_sin (sub_nonneg.mpr hθ.2.le) (by linarith)
  have hhd_bound : ∀ θ ∈ Icc (0 : ℝ) Real.pi,
      ‖h θ‖ ≤ K * distEnd θ ^ 2 ∧ ‖deriv h θ‖ ≤ K * distEnd θ := fun θ hθ ↦ by
    rcases le_total θ (Real.pi - θ) with hle | hle
    · rw [show distEnd θ = θ from min_eq_left hle]; exact ⟨(hbounds θ hθ).1, (hbounds θ hθ).2.2.1⟩
    · rw [show distEnd θ = Real.pi - θ from min_eq_right hle]
      exact ⟨(hbounds θ hθ).2.1, (hbounds θ hθ).2.2.2⟩
  have hF_norm_le : ∀ θ ∈ Icc (0 : ℝ) Real.pi, ‖F θ‖ ≤ (Real.pi / 2 * K) * distEnd θ := by
    intro θ hθ
    by_cases hIoo : θ ∈ Ioo (0 : ℝ) Real.pi
    · obtain ⟨hd_pos, hsin_ge, _⟩ := hsin_bounds θ hIoo
      simp only [F, hIoo, ↓reduceIte, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (hsin_pos θ hIoo)]
      calc ‖h θ‖ / Real.sin θ
          ≤ (K * distEnd θ ^ 2) / (2 / Real.pi * distEnd θ) :=
            div_le_div₀ (by positivity) (hhd_bound θ hθ).1 (by positivity) hsin_ge
        _ = (Real.pi / 2 * K) * distEnd θ := by field_simp [hd_pos.ne', Real.pi_pos.ne']
    · simp only [F, hIoo, ↓reduceIte, norm_zero]
      exact mul_nonneg (by positivity) (le_min hθ.1 (sub_nonneg.mpr hθ.2))
  have hF_cont : ContinuousOn F (Icc (0 : ℝ) Real.pi) := by
    intro θ hθ
    rcases hθ.1.eq_or_lt with rfl | hgt0
    · rw [ContinuousWithinAt, show F 0 = 0 by simp [F]]
      refine squeeze_zero_norm' (a := fun x ↦ (Real.pi / 2 * K) * x) ?_ (by
        simpa using (tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.tendsto (0 : ℝ))).const_mul
          (Real.pi / 2 * K))
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (hF_norm_le x hx).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))
    · rcases hθ.2.eq_or_lt with rfl | hltpi
      · rw [ContinuousWithinAt, show F Real.pi = 0 by simp [F]]
        refine squeeze_zero_norm' (a := fun x ↦ (Real.pi / 2 * K) * (Real.pi - x)) ?_ (by
          have hsub : Tendsto (fun x : ℝ ↦ Real.pi - x) (𝓝[Icc 0 Real.pi] Real.pi) (𝓝 0) := by
            simpa using tendsto_nhdsWithin_of_tendsto_nhds
              ((by fun_prop : Continuous fun x : ℝ ↦ Real.pi - x).tendsto Real.pi)
          simpa using hsub.const_mul (Real.pi / 2 * K))
        filter_upwards [self_mem_nhdsWithin] with x hx
        exact (hF_norm_le x hx).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
      · exact (hF_deriv θ ⟨hgt0, hltpi⟩).continuousAt.continuousWithinAt
  have hF'_bound : ∀ θ : ℝ, ‖F' θ‖ ≤ Real.pi ^ 2 / 2 * K := by
    intro θ
    by_cases hθ : θ ∈ Ioo (0 : ℝ) Real.pi
    · obtain ⟨hd_pos, hsin_ge, hsin_le⟩ := hsin_bounds θ hθ
      have hsin_p : 0 < Real.sin θ := hsin_pos θ hθ
      simp only [F', hθ, ↓reduceIte, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hsin_p]
      have htri : ‖deriv h θ * (Real.sin θ : ℂ) - h θ * (Real.cos θ : ℂ)‖ ≤
          ‖deriv h θ‖ * Real.sin θ + ‖h θ‖ := by
        have h1 := norm_sub_le (deriv h θ * (Real.sin θ : ℂ)) (h θ * (Real.cos θ : ℂ))
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_pos hsin_p] at h1
        linarith [mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (norm_nonneg (h θ))]
      have hhd := hhd_bound θ ⟨hθ.1.le, hθ.2.le⟩
      have hnum : ‖deriv h θ‖ * Real.sin θ + ‖h θ‖ ≤ 2 * K * distEnd θ ^ 2 := by
        linarith [hhd.1, mul_le_mul hhd.2 hsin_le hsin_p.le (by positivity)]
      calc ‖deriv h θ * (Real.sin θ : ℂ) - h θ * (Real.cos θ : ℂ)‖ / Real.sin θ ^ 2
          ≤ (2 * K * distEnd θ ^ 2) / (2 / Real.pi * distEnd θ) ^ 2 :=
            div_le_div₀ (by positivity) (htri.trans hnum) (by positivity)
              (pow_le_pow_left₀ (by positivity) hsin_ge 2)
        _ = Real.pi ^ 2 / 2 * K := by field_simp [hd_pos.ne', Real.pi_pos.ne']
    · simp only [F', hθ, ↓reduceIte, norm_zero]; positivity
  have hF'_int : IntervalIntegrable F' volume 0 Real.pi := by
    have hsin_c : Continuous fun θ : ℝ ↦ (Real.sin θ : ℂ) := by fun_prop
    have hcos_c : Continuous fun θ : ℝ ↦ (Real.cos θ : ℂ) := by fun_prop
    have hcont_Ioo : ContinuousOn F' (Ioo (0 : ℝ) Real.pi) :=
      (ContinuousOn.div
        ((hh'_cont.continuousOn.mul hsin_c.continuousOn).sub
          (hh_diff.continuous.continuousOn.mul hcos_c.continuousOn))
        (hsin_c.pow 2).continuousOn fun θ hθ ↦
          pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (hsin_pos θ hθ).ne')).congr
        fun θ hθ ↦ by simp only [F', hθ, ↓reduceIte, Pi.div_apply, Pi.sub_apply, Pi.mul_apply,
          Pi.pow_apply]
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le).mpr ?_
    refine (integrableOn_const (C := Real.pi ^ 2 / 2 * K) (hs := measure_Ioc_lt_top.ne)).mono'
      ?_ (ae_of_all _ hF'_bound)
    refine (((aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr
      (hcont_Ioo.aestronglyMeasurable measurableSet_Ioo)).mono_measure
        Measure.restrict_le_self).congr ?_
    have hne_pi : ∀ᵐ θ ∂volume, θ ≠ Real.pi := by rw [ae_iff]; simp
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne_pi] with θ hθ hne
    simp [Set.indicator_of_mem (show θ ∈ Ioo (0 : ℝ) Real.pi from ⟨hθ.1, lt_of_le_of_ne hθ.2 hne⟩)]
  exact ⟨F, F', Real.pi ^ 2 / 2 * K, by positivity, by simp [F], by simp [F], hF_cont,
    fun θ hθ ↦ by simp only [F, hθ, ↓reduceIte], hF_deriv, hF'_bound, hF'_int⟩

/-- `O(t⁻¹)` decay of cosine-phase oscillatory integrals on `[0, π]`: if `h : ℝ → ℂ` is `C^2`
on `ℝ` with `h(0) = h'(0) = h(π) = h'(π) = 0`, then for every `d ≠ 0`,
`∫ θ in 0..π, h θ * exp (i * 2 * d * t * cos θ) = O(t⁻¹)` as `t → ∞`. -/
theorem isBigO_oscillatoryIntegral_cosine {d : ℝ} (hd : d ≠ 0) {h : ℝ → ℂ}
    (hh : ContDiff ℝ 2 h) (h0 : h 0 = 0) (hpi : h Real.pi = 0)
    (hd0 : deriv h 0 = 0) (hdpi : deriv h Real.pi = 0) :
    (fun t : ℝ ↦ ∫ θ in (0 : ℝ)..Real.pi,
      h θ * Complex.exp (Complex.I * ((2 * d * t * Real.cos θ : ℝ) : ℂ)))
      =O[atTop] (fun t : ℝ ↦ t⁻¹) := by
  obtain ⟨F, F', C, _hC, hF0, hFpi, hF_cont, hF_eq, hF_deriv, hF'_bound, hF'_int⟩ :=
    sin_quotient_exists hh h0 hpi hd0 hdpi
  refine IsBigO.of_bound (Real.pi * C / (2 * |d|)) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  let v : ℝ → ℂ := fun θ ↦ Complex.exp (Complex.I * ((2 * d * t * Real.cos θ : ℝ) : ℂ))
  let v' : ℝ → ℂ := fun θ ↦ (-(2 * d * t : ℝ) : ℂ) * Complex.I * (Real.sin θ : ℂ) * v θ
  have hv_deriv (θ : ℝ) : HasDerivAt v (v' θ) θ := by
    have h2 : HasDerivAt (fun x : ℝ ↦ Complex.I * ((2 * d * t * Real.cos x : ℝ) : ℂ))
        (Complex.I * ((2 * d * t * (-Real.sin θ) : ℝ) : ℂ)) θ :=
      ((Real.hasDerivAt_cos θ).const_mul (2 * d * t)).ofReal_comp.const_mul Complex.I
    refine h2.cexp.congr_deriv ?_; dsimp only [v, v']; push_cast; ring
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (by rwa [uIcc_of_le Real.pi_pos.le])
    (continuous_iff_continuousAt.mpr fun θ ↦ (hv_deriv θ).continuousAt).continuousOn
    (by rw [min_eq_left Real.pi_pos.le, max_eq_right Real.pi_pos.le]; exact hF_deriv)
    (fun θ _ ↦ hv_deriv θ) hF'_int
    ((by unfold v' v; fun_prop : Continuous v').intervalIntegrable 0 Real.pi)
  rw [hF0, hFpi, zero_mul, zero_mul, sub_zero, zero_sub] at hibp
  have hlhs : ∫ θ in (0 : ℝ)..Real.pi, F θ * v' θ =
      ((-(2 * d * t : ℝ) : ℂ) * Complex.I) * ∫ θ in (0 : ℝ)..Real.pi, h θ * v θ := by
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le Real.pi_pos.le,
      intervalIntegral.integral_of_le Real.pi_pos.le]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    have hne_pi : ∀ᵐ θ ∂volume, θ ≠ Real.pi := by rw [ae_iff]; simp
    filter_upwards [hne_pi] with θ hne hθ
    have hmem : θ ∈ Ioo (0 : ℝ) Real.pi := ⟨hθ.1, lt_of_le_of_ne hθ.2 hne⟩
    have hsin_ne : (Real.sin θ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi hmem.1 hmem.2).ne'
    rw [hF_eq θ hmem]; dsimp only [v']; field_simp [hsin_ne]
  rw [hlhs] at hibp
  have hbound_int : ‖∫ θ in (0 : ℝ)..Real.pi, F' θ * v θ‖ ≤ Real.pi * C := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun θ ↦ F' θ * v θ)
      (a := (0 : ℝ)) (b := Real.pi) (C := C) fun θ _ ↦ by
        rw [norm_mul, show ‖v θ‖ = 1 by simp [v, Complex.norm_exp], mul_one]; exact hF'_bound θ
    rw [sub_zero, abs_of_pos Real.pi_pos] at h1
    exact h1.trans_eq (mul_comm C Real.pi)
  have hcoeff : ‖((-(2 * d * t : ℝ) : ℂ) * Complex.I)‖ = 2 * |d| * t := by
    rw [norm_mul, Complex.norm_I, mul_one, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos ht]
  have hle : 2 * |d| * t * ‖∫ θ in (0 : ℝ)..Real.pi, h θ * v θ‖ ≤ Real.pi * C := by
    rw [← hcoeff, ← norm_mul, hibp, norm_neg]; exact hbound_int
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
  exact ((le_div_iff₀' (by positivity : 0 < 2 * |d| * t)).mpr hle).trans_eq (by
    have hd_ne : |d| ≠ 0 := abs_ne_zero.mpr hd
    field_simp [hd_ne, ht.ne'])

end PaperLib.Lattice

end
