module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.Probability.Kernel.Defs
public import Mathlib.Probability.Moments.ComplexMGF
public import Mathlib.Probability.Moments.Tilted
public import TauCeti.Probability.Density

import PaperLib.Analysis.SpecialFunctions.VerticalStirling
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical
import TauCeti.MeasureTheory.Measure.Tilted
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Moments.Basic
import TauCeti.Probability.Moments.Determinacy

/-!
# The Generalized Hyperbolic Secant Distribution and Natural Exponential Family

This module develops Harkness and Harkness's (1968) generalized hyperbolic secant (GHS / symmetric
Meixner) distribution — Morris's (1982) sixth natural exponential family with quadratic variance
function — together with its Euler–Weierstrass infinite product representation, Fourier–Beta
inversion, complex and real moment-generating functions, natural exponential tilting, `arctan`
mean-slope parameterization, quadratic variance function `n * (1 + u ^ 2)`, and convolution
additivity, under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.ghsBasePDFReal`, `ProbabilityTheory.ghsBasePDF`,
  `ProbabilityTheory.ghsBaseMeasure`: base symmetric generalized hyperbolic secant density
  `2 ^ (n - 2) / (π * Γ(n)) * ‖Γ(n / 2 + s / 2 * I)‖ ^ 2` for `0 < n` and law on `ℝ`.
* `ProbabilityTheory.ghsBasePDFReal_one`, `ProbabilityTheory.ghsBasePDFReal_two_zero`,
  `ProbabilityTheory.norm_Gamma_half_add_mul_I_sq_eq_tprod`,
  `ProbabilityTheory.ghsBasePDFReal_eq_tprod`: classical `n = 1` hyperbolic secant density
  `1 / (2 * cosh (π * s / 2))`, value `1 / π` at `(2, 0)`, and modulus-squared Euler–Weierstrass
  infinite product representation.
* `ProbabilityTheory.isProbabilityMeasure_ghsBaseMeasure`,
  `ProbabilityTheory.integrableExpSet_id_ghsBaseMeasure`,
  `ProbabilityTheory.complexMGF_id_ghsBaseMeasure`,
  `ProbabilityTheory.charFun_ghsBaseMeasure`,
  `ProbabilityTheory.mgf_id_ghsBaseMeasure`, `ProbabilityTheory.cgf_id_ghsBaseMeasure`,
  `ProbabilityTheory.integral_id_ghsBaseMeasure`, `ProbabilityTheory.variance_id_ghsBaseMeasure`:
  normalization, exact exponential-integrability interval `(-π / 2, π / 2)`, strip holomorphic MGF
  `(cos ζ) ^ (-n)`, characteristic function `(cosh v) ^ (-n)`, real MGF/CGF, zero mean, and
  variance `n`.
* `ProbabilityTheory.ghsTiltedPDFReal`, `ProbabilityTheory.ghsTiltedPDF`,
  `ProbabilityTheory.ghsTiltedMeasure`, `ProbabilityTheory.ghsMeanMeasure`,
  `ProbabilityTheory.ghsLikelihoodKernel`,
  `ProbabilityTheory.ghsTiltedMeasure_conv_ghsTiltedMeasure`: exponentially tilted GHS family,
  `arctan`-linked mean parameterization, quadratic variance `n * (1 + u ^ 2)`, and convolution
  additivity `ghsTiltedMeasure n₁ θ ∗ ghsTiltedMeasure n₂ θ = ghsTiltedMeasure (n₁ + n₂) θ`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal FourierTransform NNReal Pointwise ProbabilityTheory Real
  Topology

namespace ProbabilityTheory

open TauCeti.Probability

/-! ### Section 1: Base symmetric generalized hyperbolic secant density and product formula -/

/-- Real-valued density of the base symmetric generalized hyperbolic secant distribution with shape
`n` on `ℝ`, vanishing when `n ≤ 0`. -/
def ghsBasePDFReal (n s : ℝ) : ℝ :=
  if 0 < n then
    (2 : ℝ) ^ (n - 2) / (Real.pi * Real.Gamma n) *
      ‖Complex.Gamma ((n : ℂ) / 2 + (s : ℂ) / 2 * Complex.I)‖ ^ 2
  else 0

/-- Definitional unfolding of `ghsBasePDFReal`. -/
theorem ghsBasePDFReal_def (n s : ℝ) :
    ghsBasePDFReal n s =
      if 0 < n then
        (2 : ℝ) ^ (n - 2) / (Real.pi * Real.Gamma n) *
          ‖Complex.Gamma ((n : ℂ) / 2 + (s : ℂ) / 2 * Complex.I)‖ ^ 2
      else 0 :=
  rfl

/-- `ℝ≥0∞`-valued density of the base generalized hyperbolic secant distribution. -/
def ghsBasePDF (n s : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (ghsBasePDFReal n s)

/-- Definitional unfolding of `ghsBasePDF`. -/
theorem ghsBasePDF_def (n s : ℝ) : ghsBasePDF n s = ENNReal.ofReal (ghsBasePDFReal n s) :=
  rfl

/-- Base symmetric generalized hyperbolic secant measure on `ℝ` with Lebesgue density
`ghsBasePDF n`. -/
def ghsBaseMeasure (n : ℝ) : Measure ℝ :=
  volume.withDensity (ghsBasePDF n)

/-- Definitional unfolding of `ghsBaseMeasure`. -/
theorem ghsBaseMeasure_def (n : ℝ) : ghsBaseMeasure n = volume.withDensity (ghsBasePDF n) :=
  rfl

/-- Closed formula for `ghsBasePDFReal n s` when `0 < n`. -/
@[simp, grind =]
theorem ghsBasePDFReal_of_pos {n : ℝ} (hn : 0 < n) (s : ℝ) :
    ghsBasePDFReal n s =
      (2 : ℝ) ^ (n - 2) / (Real.pi * Real.Gamma n) *
        ‖Complex.Gamma ((n : ℂ) / 2 + (s : ℂ) / 2 * Complex.I)‖ ^ 2 :=
  ite_eq_left hn

/-- Outside `0 < n`, `ghsBasePDFReal n s` vanishes. -/
@[simp, grind =]
theorem ghsBasePDFReal_of_nonpos {n : ℝ} (hn : n ≤ 0) (s : ℝ) : ghsBasePDFReal n s = 0 :=
  ite_eq_right (not_lt.mpr hn)

/-- Closed formula for `ghsBasePDF n s` when `0 < n`. -/
@[simp]
theorem ghsBasePDF_of_pos {n : ℝ} (hn : 0 < n) (s : ℝ) :
    ghsBasePDF n s =
      ENNReal.ofReal ((2 : ℝ) ^ (n - 2) / (Real.pi * Real.Gamma n) *
        ‖Complex.Gamma ((n : ℂ) / 2 + (s : ℂ) / 2 * Complex.I)‖ ^ 2) := by
  rw [ghsBasePDF, ghsBasePDFReal_of_pos hn]

/-- Outside `0 < n`, `ghsBasePDF n s` vanishes. -/
@[simp, grind =]
theorem ghsBasePDF_of_nonpos {n : ℝ} (hn : n ≤ 0) (s : ℝ) : ghsBasePDF n s = 0 := by
  rw [ghsBasePDF, ghsBasePDFReal_of_nonpos hn, ENNReal.ofReal_zero]

/-- Outside `0 < n`, `ghsBaseMeasure n` is the zero measure. -/
@[simp, grind =]
theorem ghsBaseMeasure_of_nonpos {n : ℝ} (hn : n ≤ 0) : ghsBaseMeasure n = 0 := by
  rw [ghsBaseMeasure_def, show ghsBasePDF n = 0 from funext (ghsBasePDF_of_nonpos hn),
    withDensity_zero]

/-- Strict positivity of `ghsBasePDFReal n s` on the entire real line for `0 < n`. -/
theorem ghsBasePDFReal_pos {n : ℝ} (hn : 0 < n) (s : ℝ) : 0 < ghsBasePDFReal n s := by
  rw [ghsBasePDFReal_of_pos hn]
  have hne : Complex.Gamma ((n : ℂ) / 2 + (s : ℂ) / 2 * Complex.I) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp [hn])
  have hΓ : 0 < Real.Gamma n := Real.Gamma_pos_of_pos hn
  have hnorm : 0 < ‖Complex.Gamma ((n : ℂ) / 2 + (s : ℂ) / 2 * Complex.I)‖ := norm_pos_iff.mpr hne
  positivity

/-- Nonnegativity of `ghsBasePDFReal n s` for all `n, s ∈ ℝ`. -/
theorem ghsBasePDFReal_nonneg (n s : ℝ) : 0 ≤ ghsBasePDFReal n s :=
  (lt_or_ge 0 n).elim (fun hn ↦ (ghsBasePDFReal_pos hn s).le) (fun hn ↦ by simp [hn])

@[simp]
theorem toReal_ghsBasePDF (n s : ℝ) : (ghsBasePDF n s).toReal = ghsBasePDFReal n s :=
  ENNReal.toReal_ofReal (ghsBasePDFReal_nonneg n s)

theorem ghsBasePDF_lt_top (n s : ℝ) : ghsBasePDF n s < ⊤ := ENNReal.ofReal_lt_top

/-- Evenness of `ghsBasePDFReal n` in the sample argument `s`. -/
@[simp, grind =]
theorem ghsBasePDFReal_neg (n s : ℝ) : ghsBasePDFReal n (-s) = ghsBasePDFReal n s := by
  rcases lt_or_ge 0 n with hn | hn
  · rw [ghsBasePDFReal_of_pos hn, ghsBasePDFReal_of_pos hn,
      show (n : ℂ) / 2 + ((-s : ℝ) : ℂ) / 2 * Complex.I =
        ((n / 2 : ℝ) : ℂ) + (-(s / 2) : ℝ) * Complex.I by push_cast; ring,
      show (n : ℂ) / 2 + (s : ℂ) / 2 * Complex.I =
        ((n / 2 : ℝ) : ℂ) + ((s / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_Gamma_add_neg_mul_I]
  · simp [hn]

/-- Evenness of `ghsBasePDF n` in the sample argument `s`. -/
@[simp, grind =]
theorem ghsBasePDF_neg (n s : ℝ) : ghsBasePDF n (-s) = ghsBasePDF n s := by
  rw [ghsBasePDF, ghsBasePDF, ghsBasePDFReal_neg]

private lemma gamma_half_ne_neg_nat {n s : ℝ} (hn : 0 < n) (m : ℕ) :
    (n : ℂ) / 2 + (s : ℂ) / 2 * Complex.I ≠ -(m : ℂ) := fun hm ↦ by
  have hre := congrArg Complex.re hm
  simp only [Complex.add_re, Complex.div_ofNat, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
    Complex.neg_re, Complex.natCast_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma continuous_gamma_half_line {n : ℝ} (hn : 0 < n) :
    Continuous fun s : ℝ ↦ Complex.Gamma ((n : ℂ) / 2 + (s : ℂ) / 2 * Complex.I) := by
  refine continuous_iff_continuousAt.mpr fun s ↦ ?_
  have harg : Continuous fun t : ℝ ↦ (n : ℂ) / 2 + (t : ℂ) / 2 * Complex.I := by fun_prop
  exact (Complex.differentiableAt_Gamma _ (gamma_half_ne_neg_nat hn)).continuousAt.comp
    (f := fun t : ℝ ↦ (n : ℂ) / 2 + (t : ℂ) / 2 * Complex.I) harg.continuousAt

/-- Continuity of `s ↦ ghsBasePDFReal n s` on `ℝ` for every `n ∈ ℝ`. -/
@[fun_prop]
theorem continuous_ghsBasePDFReal (n : ℝ) : Continuous (ghsBasePDFReal n) := by
  rcases lt_or_ge 0 n with hn | hn
  · rw [show ghsBasePDFReal n = fun s : ℝ ↦ (2 : ℝ) ^ (n - 2) / (Real.pi * Real.Gamma n) *
        ‖Complex.Gamma ((n : ℂ) / 2 + (s : ℂ) / 2 * Complex.I)‖ ^ 2 from
      funext (ghsBasePDFReal_of_pos hn)]
    exact continuous_const.mul (((continuous_gamma_half_line hn).norm).pow 2)
  · rw [show ghsBasePDFReal n = fun _ ↦ (0 : ℝ) from funext (ghsBasePDFReal_of_nonpos hn)]
    exact continuous_const

/-- Measurability of `s ↦ ghsBasePDFReal n s`. -/
@[fun_prop]
theorem measurable_ghsBasePDFReal (n : ℝ) : Measurable (ghsBasePDFReal n) :=
  (continuous_ghsBasePDFReal n).measurable

/-- Joint measurability of `(n, s) ↦ ghsBasePDFReal n s`. -/
@[fun_prop]
theorem measurable_uncurry_ghsBasePDFReal :
    Measurable fun p : ℝ × ℝ ↦ ghsBasePDFReal p.1 p.2 := by
  have hcont : ContinuousOn (fun p : ℝ × ℝ ↦
      (2 : ℝ) ^ (p.1 - 2) / (Real.pi * Real.Gamma p.1) *
        ‖Complex.Gamma ((p.1 : ℂ) / 2 + (p.2 : ℂ) / 2 * Complex.I)‖ ^ 2)
      {p : ℝ × ℝ | 0 < p.1} := by
    intro p (hp1 : 0 < p.1)
    have hG_real : ContinuousAt (fun q : ℝ × ℝ ↦ Real.Gamma q.1) p :=
      (Real.differentiableAt_Gamma fun m _ ↦ by
        linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt.comp continuous_fst.continuousAt
    have harg : Continuous fun q : ℝ × ℝ ↦ (q.1 : ℂ) / 2 + (q.2 : ℂ) / 2 * Complex.I := by fun_prop
    have hG_cplx : ContinuousAt (fun q : ℝ × ℝ ↦
        Complex.Gamma ((q.1 : ℂ) / 2 + (q.2 : ℂ) / 2 * Complex.I)) p :=
      (Complex.differentiableAt_Gamma _ (gamma_half_ne_neg_nat hp1)).continuousAt.comp
        (f := fun q : ℝ × ℝ ↦ (q.1 : ℂ) / 2 + (q.2 : ℂ) / 2 * Complex.I) harg.continuousAt
    have hpow : ContinuousAt (fun q : ℝ × ℝ ↦ (2 : ℝ) ^ (q.1 - 2)) p := by
      have hc : Continuous fun q : ℝ × ℝ ↦ Real.exp (Real.log 2 * (q.1 - 2)) := by fun_prop
      exact (hc.congr fun q ↦ (Real.rpow_def_of_pos two_pos _).symm).continuousAt
    exact ContinuousAt.continuousWithinAt <| (hpow.div (continuousAt_const.mul hG_real)
      (mul_ne_zero Real.pi_ne_zero (Real.Gamma_pos_of_pos hp1).ne')).mul ((hG_cplx.norm).pow 2)
  have heq : (fun p : ℝ × ℝ ↦ ghsBasePDFReal p.1 p.2) =
      {p : ℝ × ℝ | 0 < p.1}.piecewise (fun p ↦ (2 : ℝ) ^ (p.1 - 2) / (Real.pi * Real.Gamma p.1) *
        ‖Complex.Gamma ((p.1 : ℂ) / 2 + (p.2 : ℂ) / 2 * Complex.I)‖ ^ 2) (fun _ ↦ 0) := by
    ext ⟨n, s⟩; by_cases hn : 0 < n <;> simp [Set.piecewise, ghsBasePDFReal, hn]
  rw [heq]
  exact ContinuousOn.measurable_piecewise hcont continuousOn_const
    (isOpen_lt continuous_const continuous_fst).measurableSet

@[fun_prop]
theorem measurable_ghsBasePDF (n : ℝ) : Measurable (ghsBasePDF n) :=
  (measurable_ghsBasePDFReal n).ennreal_ofReal

@[fun_prop]
theorem measurable_uncurry_ghsBasePDF : Measurable fun p : ℝ × ℝ ↦ ghsBasePDF p.1 p.2 :=
  measurable_uncurry_ghsBasePDFReal.ennreal_ofReal

/-- Parameter measurability of `n ↦ ghsBaseMeasure n`. -/
@[fun_prop]
theorem measurable_ghsBaseMeasure : Measurable ghsBaseMeasure :=
  measurable_withDensity (μ := volume) measurable_uncurry_ghsBasePDF

/-- Reflection invariance of `ghsBaseMeasure n`. -/
theorem ghsBaseMeasure_map_neg (n : ℝ) :
    (ghsBaseMeasure n).map (fun s ↦ -s) = ghsBaseMeasure n := by
  refine Measure.ext fun t ht ↦ ?_
  rw [Measure.map_apply measurable_neg ht, ghsBaseMeasure_def,
    withDensity_apply _ (ht.preimage measurable_neg), withDensity_apply _ ht]
  simpa only [ghsBasePDF_neg] using
    (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
      (Homeomorph.neg ℝ).measurableEmbedding (ghsBasePDF n) t

instance isNegInvariant_ghsBaseMeasure (n : ℝ) : (ghsBaseMeasure n).IsNegInvariant :=
  ⟨ghsBaseMeasure_map_neg n⟩

/-- Classical hyperbolic secant special case: at `n = 1`,
`ghsBasePDFReal 1 s = 1 / (2 * cosh (π * s / 2))`. -/
theorem ghsBasePDFReal_one (s : ℝ) :
    ghsBasePDFReal 1 s = 1 / (2 * Real.cosh (Real.pi * s / 2)) := by
  rw [ghsBasePDFReal_of_pos one_pos, Real.Gamma_one, mul_one,
    show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]
  set z : ℂ := ((1 / 2 : ℝ) : ℂ) + ((s / 2 : ℝ) : ℂ) * Complex.I
  have hconj : 1 - z = conj z := by
    dsimp only [z]
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring
  have hsin : Complex.sin (↑Real.pi * z) = (Real.cosh (Real.pi * s / 2) : ℂ) := by
    rw [show (Real.pi : ℂ) * z = (Real.pi / 2 : ℂ) + ((Real.pi * s / 2 : ℝ) : ℂ) * Complex.I by
        dsimp only [z]; push_cast; ring,
      add_comm, Complex.sin_add_pi_div_two, Complex.cos_mul_I, Complex.ofReal_cosh]
  have href := congrArg norm (Complex.Gamma_mul_Gamma_one_sub z)
  rw [hconj, Complex.Gamma_conj, hsin, norm_mul, RCLike.norm_conj, ← sq, norm_div,
    Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
    Real.norm_of_nonneg (Real.cosh_pos _).le] at href
  rw [show ((1 : ℝ) : ℂ) / 2 + (s : ℂ) / 2 * Complex.I = z by dsimp only [z]; push_cast; ring, href]
  field_simp [Real.pi_ne_zero, (Real.cosh_pos (Real.pi * s / 2)).ne']

/-- Value of `ghsBasePDFReal n` at `s = 0` for `0 < n`. -/
theorem ghsBasePDFReal_zero_right {n : ℝ} (hn : 0 < n) :
    ghsBasePDFReal n 0 =
      (2 : ℝ) ^ (n - 2) * Real.Gamma (n / 2) ^ 2 / (Real.pi * Real.Gamma n) := by
  rw [ghsBasePDFReal_of_pos hn]
  have hG : ‖Complex.Gamma ((n : ℂ) / 2 + ((0 : ℝ) : ℂ) / 2 * Complex.I)‖ = Real.Gamma (n / 2) := by
    rw [Complex.ofReal_zero, zero_div, zero_mul, add_zero,
      show (n : ℂ) / 2 = ((n / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.Gamma_ofReal,
      Complex.norm_real, Real.norm_of_nonneg (Real.Gamma_pos_of_pos (half_pos hn)).le]
  rw [hG]; ring

/-- Duplication-formula evaluation of `ghsBasePDFReal n 0` for `0 < n`. -/
theorem ghsBasePDFReal_zero_right_eq_duplication {n : ℝ} (hn : 0 < n) :
    ghsBasePDFReal n 0 =
      Real.Gamma (n / 2) / (2 * √Real.pi * Real.Gamma ((n + 1) / 2)) := by
  rw [ghsBasePDFReal_zero_right hn]
  have hdup := Real.Gamma_mul_Gamma_add_half (n / 2)
  rw [show 2 * (n / 2) = n by ring, show n / 2 + 1 / 2 = (n + 1) / 2 by ring] at hdup
  have hsqpi : √Real.pi * √Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
  have hpow : (2 : ℝ) ^ (n - 2) * (2 : ℝ) ^ (1 - n) = 1 / 2 := by
    rw [← Real.rpow_add two_pos, show n - 2 + (1 - n) = -1 by ring, Real.rpow_neg_one]; norm_num
  rw [div_eq_div_iff (mul_ne_zero Real.pi_ne_zero (Real.Gamma_pos_of_pos hn).ne') (by
    have := Real.Gamma_pos_of_pos (by linarith : 0 < (n + 1) / 2); positivity)]
  calc (2 : ℝ) ^ (n - 2) * Real.Gamma (n / 2) ^ 2 * (2 * √Real.pi * Real.Gamma ((n + 1) / 2))
      = 2 * √Real.pi * (2 : ℝ) ^ (n - 2) * Real.Gamma (n / 2) *
          (Real.Gamma (n / 2) * Real.Gamma ((n + 1) / 2)) := by ring
    _ = 2 * √Real.pi * (2 : ℝ) ^ (n - 2) * Real.Gamma (n / 2) *
          (Real.Gamma n * (2 : ℝ) ^ (1 - n) * √Real.pi) := by rw [hdup]
    _ = (√Real.pi * √Real.pi) * ((2 : ℝ) ^ (n - 2) * (2 : ℝ) ^ (1 - n)) * 2 *
          Real.Gamma (n / 2) * Real.Gamma n := by ring
    _ = Real.Gamma (n / 2) * (Real.pi * Real.Gamma n) := by rw [hsqpi, hpow]; ring

/-- Benchmark evaluation at `(n, s) = (2, 0)`: `ghsBasePDFReal 2 0 = 1 / π`. -/
theorem ghsBasePDFReal_two_zero : ghsBasePDFReal 2 0 = 1 / Real.pi := by
  rw [ghsBasePDFReal_zero_right two_pos, show (2 : ℝ) - 2 = 0 by norm_num, Real.rpow_zero,
    show (2 : ℝ) / 2 = 1 by norm_num, Real.Gamma_one,
    show (2 : ℝ) = (1 : ℝ) + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one]
  ring

/-- Multipliability of the Weierstrass–Euler factors `(1 + s ^ 2 / (n + 2 * j) ^ 2)⁻¹`
for `0 < n`. -/
theorem multipliable_ghsProdTerm {n : ℝ} (hn : 0 < n) (s : ℝ) :
    Multipliable fun j : ℕ ↦ (1 + s ^ 2 / (n + 2 * (j : ℝ)) ^ 2)⁻¹ := by
  have hsum : Summable fun j : ℕ ↦ s ^ 2 / (n + 2 * (j : ℝ)) ^ 2 := by
    refine (summable_nat_add_iff 1).mp <| Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun j ↦ ?_) (((Real.summable_nat_pow_inv.mpr one_lt_two).comp_injective
        (add_left_injective 1)).mul_left (s ^ 2 / 4))
    have hj_pos : 0 < ((j + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos j)
    calc s ^ 2 / (n + 2 * ((j + 1 : ℕ) : ℝ)) ^ 2
        ≤ s ^ 2 / (2 * ((j + 1 : ℕ) : ℝ)) ^ 2 :=
          div_le_div_of_nonneg_left (sq_nonneg s) (by positivity)
            (pow_le_pow_left₀ (by positivity) (by linarith) 2)
      _ = s ^ 2 / 4 * (((j + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by field_simp; ring
  refine Real.multipliable_of_summable_log
    (fun j ↦ by
      have hden : 0 < n + 2 * (j : ℝ) := by positivity
      positivity)
    (((Real.summable_log_one_add_of_summable hsum).neg).congr fun j ↦ (Real.log_inv _).symm)

/-- Modulus-squared Euler–Weierstrass infinite product identity for `Γ(n / 2 + i s / 2)`
(`0 < n`). -/
theorem norm_Gamma_half_add_mul_I_sq_eq_tprod {n : ℝ} (hn : 0 < n) (s : ℝ) :
    ‖Complex.Gamma ((n : ℂ) / 2 + (s : ℂ) / 2 * Complex.I)‖ ^ 2 =
      Real.Gamma (n / 2) ^ 2 * ∏' j : ℕ, (1 + s ^ 2 / (n + 2 * (j : ℝ)) ^ 2)⁻¹ := by
  set a : ℝ := n / 2
  have ha : 0 < a := half_pos hn
  set z : ℂ := (a : ℂ) + (s : ℂ) / 2 * Complex.I
  rw [show ((n : ℂ) / 2 + (s : ℂ) / 2 * Complex.I) = z by simp [z, a]]
  have hGa_pos : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
  have hconv_seq : Tendsto (fun N : ℕ ↦ ‖Complex.GammaSeq z N‖ ^ 2 / Real.GammaSeq a N ^ 2)
      atTop (𝓝 (‖Complex.Gamma z‖ ^ 2 / Real.Gamma a ^ 2)) :=
    (((Complex.GammaSeq_tendsto_Gamma z).norm).pow 2).div
      ((Real.GammaSeq_tendsto_Gamma a).pow 2) (pow_ne_zero 2 hGa_pos.ne')
  have hstep : ∀ N : ℕ, N ≠ 0 → ‖Complex.GammaSeq z N‖ ^ 2 / Real.GammaSeq a N ^ 2 =
      ∏ j ∈ Finset.range (N + 1), (1 + s ^ 2 / (n + 2 * (j : ℝ)) ^ 2)⁻¹ := by
    intro N hN
    have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    have hcpow : ‖(N : ℂ) ^ z‖ = (N : ℝ) ^ a := by
      rw [show (N : ℂ) = ((N : ℝ) : ℂ) by norm_cast, Complex.norm_cpow_eq_rpow_re_of_pos hN_pos]
      simp [z]
    rw [Complex.GammaSeq, Real.GammaSeq, norm_div, norm_mul, hcpow, Complex.norm_natCast, norm_prod]
    have hnum_ne : ((N : ℝ) ^ a * (Nat.factorial N : ℝ)) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (mul_ne_zero (Real.rpow_pos_of_pos hN_pos a).ne'
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)))
    have hden_real_ne : (∏ j ∈ Finset.range (N + 1), (a + (j : ℝ))) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (Finset.prod_ne_zero_iff.mpr fun j _ ↦ (by positivity : 0 < a + j).ne')
    have hden_cplx_ne : (∏ j ∈ Finset.range (N + 1), ‖z + (j : ℂ)‖) ^ 2 ≠ 0 := by
      refine pow_ne_zero 2 (Finset.prod_ne_zero_iff.mpr fun j _ ↦ norm_ne_zero_iff.mpr fun h0 ↦ ?_)
      have hre := congrArg Complex.re h0
      simp only [z, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.div_ofNat,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
        Complex.natCast_re, Complex.zero_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) j]
    rw [div_pow, div_pow, show ((N : ℝ) ^ a * (Nat.factorial N : ℝ)) ^ 2 /
          (∏ j ∈ Finset.range (N + 1), ‖z + (j : ℂ)‖) ^ 2 /
        (((N : ℝ) ^ a * (Nat.factorial N : ℝ)) ^ 2 /
          (∏ j ∈ Finset.range (N + 1), (a + (j : ℝ))) ^ 2) =
        (∏ j ∈ Finset.range (N + 1), (a + (j : ℝ))) ^ 2 /
          (∏ j ∈ Finset.range (N + 1), ‖z + (j : ℂ)‖) ^ 2 by
          field_simp [hnum_ne, hden_real_ne, hden_cplx_ne],
      ← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hnsq : ‖z + (j : ℂ)‖ ^ 2 = (a + (j : ℝ)) ^ 2 + (s / 2) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        show (z + (j : ℂ)).re = a + (j : ℝ) by simp [z],
        show (z + (j : ℂ)).im = s / 2 by simp [z]]
      ring
    have hpos_nj : 0 < n + 2 * (j : ℝ) := by positivity
    have hpos_aj : 0 < a + (j : ℝ) := by positivity
    rw [hnsq]; field_simp [hpos_nj.ne', hpos_aj.ne']; dsimp only [a]; ring
  have hconv_prod_succ :=
    (multipliable_ghsProdTerm hn s).tendsto_prod_tprod_nat.comp (tendsto_add_atTop_nat 1)
  have hlim_eq : ‖Complex.Gamma z‖ ^ 2 / Real.Gamma a ^ 2 =
      ∏' j : ℕ, (1 + s ^ 2 / (n + 2 * (j : ℝ)) ^ 2)⁻¹ :=
    tendsto_nhds_unique hconv_seq (hconv_prod_succ.congr' <| by
      filter_upwards [eventually_ne_atTop 0] with N hN using (hstep N hN).symm)
  rw [div_eq_iff (pow_ne_zero 2 hGa_pos.ne')] at hlim_eq
  linarith

/-- Infinite product representation of the normalized density `ghsBasePDFReal n s` for `0 < n`. -/
theorem ghsBasePDFReal_eq_tprod {n : ℝ} (hn : 0 < n) (s : ℝ) :
    ghsBasePDFReal n s =
      ((2 : ℝ) ^ (n - 2) * Real.Gamma (n / 2) ^ 2 / (Real.pi * Real.Gamma n)) *
        ∏' j : ℕ, (1 + s ^ 2 / (n + 2 * (j : ℝ)) ^ 2)⁻¹ := by
  rw [ghsBasePDFReal_of_pos hn, norm_Gamma_half_add_mul_I_sq_eq_tprod hn s]; ring

/-- Duplication-simplified infinite product representation of `ghsBasePDFReal n s` for `0 < n`. -/
theorem ghsBasePDFReal_eq_duplication_tprod {n : ℝ} (hn : 0 < n) (s : ℝ) :
    ghsBasePDFReal n s =
      (Real.Gamma (n / 2) / (2 * √Real.pi * Real.Gamma ((n + 1) / 2))) *
        ∏' j : ℕ, (1 + s ^ 2 / (n + 2 * (j : ℝ)) ^ 2)⁻¹ := by
  rw [ghsBasePDFReal_eq_tprod hn s, ← ghsBasePDFReal_zero_right hn,
    ghsBasePDFReal_zero_right_eq_duplication hn]

/-! ### Section 2: Fourier–Beta inversion, normalization, MGF, CGF, mean, and variance -/

private def sechPower (n t : ℝ) : ℂ := (((2 * Real.cosh (t / 2)) ^ (-n) : ℝ) : ℂ)

private lemma continuous_sechPower (n : ℝ) : Continuous (sechPower n) :=
  Complex.continuous_ofReal.comp <| Continuous.rpow_const
    (continuous_const.mul (Real.continuous_cosh.comp (by fun_prop))) fun _ ↦ Or.inl (by positivity)

private lemma two_cosh_half_ge_exp_abs {t : ℝ} : Real.exp (|t| / 2) ≤ 2 * Real.cosh (t / 2) := by
  rw [Real.cosh_eq]
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]; linarith [Real.exp_pos (-(t / 2))]
  · rw [abs_of_nonpos ht, neg_div]; linarith [Real.exp_pos (t / 2)]

private lemma integrable_sechPower {n : ℝ} (hn : 0 < n) : Integrable (sechPower n) := by
  have hexp : Integrable fun t : ℝ ↦ Real.exp (-(n / 2) * |t|) := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
    exact ⟨(integrableOn_exp_mul_Iic (half_pos hn) 0).congr_fun
        (fun t (ht : t ≤ 0) ↦ by rw [abs_of_nonpos ht]; ring_nf) measurableSet_Iic,
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (half_pos hn)) 0).congr_fun
        (fun t (ht : 0 < t) ↦ by rw [abs_of_pos ht]) measurableSet_Ioi⟩
  refine hexp.mono' (continuous_sechPower n).aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
  dsimp only [sechPower]
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  exact (Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) two_cosh_half_ge_exp_abs
    (neg_nonpos.mpr hn.le)).trans_eq (by rw [← Real.exp_mul]; congr 1; ring)

private lemma logistic_hasDerivAt (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.exp x / (1 + Real.exp x))
      (Real.exp t / (1 + Real.exp t) ^ 2) t :=
  ((Real.hasDerivAt_exp t).div ((hasDerivAt_const t (1 : ℝ)).add (Real.hasDerivAt_exp t))
    (by dsimp only [Pi.add_apply]; positivity)).congr_deriv (by dsimp only [Pi.add_apply]; ring)

private lemma logistic_image_univ :
    (fun x : ℝ ↦ Real.exp x / (1 + Real.exp x)) '' univ = Ioo 0 1 := by
  ext u
  simp only [mem_image, mem_univ, true_and, mem_Ioo]
  refine ⟨fun ⟨t, ht⟩ ↦ ht ▸ ⟨by positivity,
      (div_lt_one (by positivity)).mpr (by linarith [Real.exp_pos t])⟩, fun ⟨hu0, hu1⟩ ↦ ?_⟩
  refine ⟨Real.log (u / (1 - u)), ?_⟩
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  rw [Real.exp_log (div_pos hu0 h1u)]; field_simp [h1u.ne']; ring

private lemma logistic_injOn : InjOn (fun x : ℝ ↦ Real.exp x / (1 + Real.exp x)) univ :=
  fun x _ y _ hxy ↦ Real.exp_injective <| by
    rw [div_eq_div_iff (by positivity) (by positivity)] at hxy; linarith

private lemma fourier_sechPower_eq {n : ℝ} (hn : 0 < n) (w : ℝ) :
    𝓕 (sechPower n) w =
      ((‖Complex.Gamma ((n : ℂ) / 2 + 2 * Real.pi * w * Complex.I)‖ ^ 2 /
        Real.Gamma n : ℝ) : ℂ) := by
  set a : ℝ := n / 2
  set ξ : ℝ := -2 * Real.pi * w
  set p : ℂ := (a : ℂ) + (ξ : ℂ) * Complex.I
  set q : ℂ := (a : ℂ) - (ξ : ℂ) * Complex.I
  have hp_re : 0 < p.re := by simp [p, a, hn]
  have hq_re : 0 < q.re := by simp [q, a, hn]
  have hpq : p + q = (n : ℂ) := by dsimp only [p, q, a]; push_cast; ring
  let g : ℝ → ℂ := fun u ↦ (u : ℂ) ^ (p - 1) * (1 - (u : ℂ)) ^ (q - 1)
  let σ : ℝ → ℝ := fun t ↦ Real.exp t / (1 + Real.exp t)
  have hcov := MeasureTheory.integral_image_eq_integral_abs_deriv_smul (s := univ) (f := σ)
    (f' := fun t ↦ Real.exp t / (1 + Real.exp t) ^ 2) MeasurableSet.univ
    (fun t _ ↦ (logistic_hasDerivAt t).hasDerivWithinAt) logistic_injOn g
  rw [logistic_image_univ, Measure.restrict_univ] at hcov
  have hbeta_eq : Complex.betaIntegral p q = ∫ u in Ioo (0 : ℝ) 1, g u := by
    rw [Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  have hint_eq : ∀ t : ℝ, |(Real.exp t / (1 + Real.exp t) ^ 2)| • g (σ t) =
      Real.fourierChar (-inner ℝ t w) • sechPower n t := by
    intro t
    have hσ_pos : 0 < σ t := by dsimp only [σ]; positivity
    have h1σ_eq : 1 - σ t = (1 + Real.exp t)⁻¹ := by
      dsimp only [σ]; field_simp [show (1 : ℝ) + Real.exp t ≠ 0 by positivity]; ring
    have h1σ_pos : 0 < 1 - σ t := by rw [h1σ_eq]; positivity
    have hjac : |(Real.exp t / (1 + Real.exp t) ^ 2)| = σ t * (1 - σ t) := by
      rw [abs_of_pos (by positivity), h1σ_eq]
      dsimp only [σ]; field_simp [show (1 : ℝ) + Real.exp t ≠ 0 by positivity]
    rw [hjac, Complex.real_smul]; dsimp only [g]
    rw [show (1 : ℂ) - (σ t : ℂ) = ((1 - σ t : ℝ) : ℂ) by push_cast; rfl]
    have hp1 : ((σ t : ℂ) ^ (p - 1)) * (σ t : ℂ) = (σ t : ℂ) ^ p := by
      nth_rw 2 [← Complex.cpow_one (σ t : ℂ)]
      rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hσ_pos.ne'), sub_add_cancel]
    have hq1 : (((1 - σ t : ℝ) : ℂ) ^ (q - 1)) * ((1 - σ t : ℝ) : ℂ) =
        ((1 - σ t : ℝ) : ℂ) ^ q := by
      nth_rw 2 [← Complex.cpow_one ((1 - σ t : ℝ) : ℂ)]
      rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr h1σ_pos.ne'), sub_add_cancel]
    have hprod1 : (((σ t * (1 - σ t) : ℝ) : ℂ)) *
        ((σ t : ℂ) ^ (p - 1) * ((1 - σ t : ℝ) : ℂ) ^ (q - 1)) =
        (σ t : ℂ) ^ p * ((1 - σ t : ℝ) : ℂ) ^ q := by
      rw [Complex.ofReal_mul]
      calc (σ t : ℂ) * ((1 - σ t : ℝ) : ℂ) *
            ((σ t : ℂ) ^ (p - 1) * ((1 - σ t : ℝ) : ℂ) ^ (q - 1))
          = ((σ t : ℂ) ^ (p - 1) * (σ t : ℂ)) *
              ((((1 - σ t : ℝ) : ℂ) ^ (q - 1)) * ((1 - σ t : ℝ) : ℂ)) := by ring
        _ = (σ t : ℂ) ^ p * ((1 - σ t : ℝ) : ℂ) ^ q := by rw [hp1, hq1]
    rw [hprod1]
    have hσ_exp : (σ t : ℂ) ^ p =
        Complex.exp (p * t) * (((1 + Real.exp t)⁻¹ : ℝ) : ℂ) ^ p := by
      have hexp_cpow : ((Real.exp t : ℝ) : ℂ) ^ p = Complex.exp (p * t) := by
        rw [Complex.ofReal_exp, Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),
          Complex.log_exp (by simp; linarith [Real.pi_pos]) (by simp; linarith [Real.pi_pos])]
        ring_nf
      rw [show σ t = Real.exp t * (1 + Real.exp t)⁻¹ by dsimp only [σ]; ring, Complex.ofReal_mul,
        Complex.mul_cpow_ofReal_nonneg (Real.exp_pos t).le (by positivity), hexp_cpow]
    rw [hσ_exp, h1σ_eq, mul_assoc,
      ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (by positivity)), hpq,
      show (((1 + Real.exp t)⁻¹ : ℝ) : ℂ) ^ (n : ℂ) =
        ((((1 + Real.exp t) ^ (-n) : ℝ)) : ℂ) by
        rw [← Complex.ofReal_cpow (by positivity), Real.inv_rpow (by positivity),
          Real.rpow_neg (by positivity)],
      show Complex.exp (p * t) =
        Complex.exp (((ξ * t : ℝ) : ℂ) * Complex.I) * ((Real.exp (n * t / 2) : ℝ) : ℂ) by
        rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; dsimp only [p, a]; push_cast; ring]
    have hcosh_id : Real.exp (n * t / 2) * (1 + Real.exp t) ^ (-n) =
        (2 * Real.cosh (t / 2)) ^ (-n) := by
      have h2c : 2 * Real.cosh (t / 2) = Real.exp (-(t / 2)) * (1 + Real.exp t) := by
        rw [Real.cosh_eq]
        have h1 : Real.exp (-(t / 2)) * Real.exp t = Real.exp (t / 2) := by
          rw [← Real.exp_add]; congr 1; ring
        linarith
      rw [h2c, Real.mul_rpow (Real.exp_pos _).le (by positivity), ← Real.exp_mul]; congr 2; ring
    rw [mul_assoc, ← Complex.ofReal_mul, hcosh_id, Circle.smul_def, Real.fourierChar_apply,
      smul_eq_mul]
    dsimp only [sechPower, ξ]; congr 2; simp only [RCLike.inner_apply, conj_trivial]
    push_cast; ring
  have hF : 𝓕 (sechPower n) w = Complex.betaIntegral p q := by
    rw [Real.fourier_eq', hbeta_eq, hcov]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    have ht := (hint_eq t).symm
    rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul] at ht
    simpa [RCLike.inner_apply, mul_comm, neg_mul] using ht
  rw [hF, Complex.betaIntegral_eq_Gamma_mul_div p q hp_re hq_re, hpq]
  have hq_conj : q = conj p := by dsimp only [p, q]; apply Complex.ext <;> simp
  have hGp_norm : ‖Complex.Gamma p‖ =
      ‖Complex.Gamma ((n : ℂ) / 2 + 2 * Real.pi * w * Complex.I)‖ := by
    dsimp only [p, ξ, a]
    rw [show ((n / 2 : ℝ) : ℂ) + ((-2 * Real.pi * w : ℝ) : ℂ) * Complex.I =
        ((n / 2 : ℝ) : ℂ) - ((2 * Real.pi * w : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_Gamma_sub_mul_I]
    congr 2; push_cast; ring
  rw [hq_conj, Complex.Gamma_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, hGp_norm,
    Complex.Gamma_ofReal]
  push_cast; rfl

private lemma integrable_fourier_sechPower {n : ℝ} (hn : 0 < n) :
    Integrable (𝓕 (sechPower n)) := by
  obtain ⟨C, hC⟩ := Complex.exists_norm_Gamma_le_mul_inv_one_add_sq_pow
    (fun m hm ↦ by linarith [Nat.cast_nonneg (α := ℝ) m] : ∀ m : ℕ, n / 2 ≠ -(m : ℝ)) 1
  refine ((integrable_inv_one_add_sq.comp_mul_left'
    (mul_ne_zero two_ne_zero Real.pi_ne_zero)).const_mul
    (C ^ 2 / Real.Gamma n)).mono' ?_ (ae_of_all _ fun w ↦ ?_)
  · refine Continuous.aestronglyMeasurable ?_
    rw [funext (fourier_sechPower_eq hn)]
    have hlin : Continuous fun w : ℝ ↦ 4 * Real.pi * w := by fun_prop
    have hc : Continuous fun w : ℝ ↦
        Complex.Gamma ((n : ℂ) / 2 + 2 * Real.pi * (w : ℂ) * Complex.I) :=
      ((continuous_gamma_half_line hn).comp hlin).congr fun w ↦ by
        dsimp only [Function.comp_apply]; congr 1; push_cast; ring
    exact Complex.continuous_ofReal.comp ((hc.norm.pow 2).div_const _)
  · rw [fourier_sechPower_eq hn, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (Real.Gamma_pos_of_pos hn).le),
      show ((n : ℂ) / 2 + 2 * ↑Real.pi * ↑w * Complex.I) =
        (↑(n / 2) + ↑(2 * Real.pi * w) * Complex.I) by push_cast; ring]
    have h1_sq : ‖Complex.Gamma (↑(n / 2) + ↑(2 * Real.pi * w) * Complex.I)‖ ^ 2 ≤
        C ^ 2 * ((1 + (2 * Real.pi * w) ^ 2)⁻¹) ^ 2 := by
      simpa [pow_one, mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hC (2 * Real.pi * w)) 2
    have hinv_le : ((1 + (2 * Real.pi * w) ^ 2)⁻¹) ^ 2 ≤ (1 + (2 * Real.pi * w) ^ 2)⁻¹ := by
      rw [sq]
      exact mul_le_of_le_one_left (by positivity)
        (inv_le_one_of_one_le₀ (by linarith [sq_nonneg (2 * Real.pi * w)]))
    exact (div_le_div_of_nonneg_right
      (h1_sq.trans (mul_le_mul_of_nonneg_left hinv_le (sq_nonneg C)))
      (Real.Gamma_pos_of_pos hn).le).trans_eq (by ring)

/-- Fourier integral of `ghsBasePDFReal n`: for `0 < n` and all `v ∈ ℝ`,
`∫ s, exp (i * v * s) * ghsBasePDFReal n s = (cosh v) ^ (-n)`. -/
theorem integral_cexp_mul_ghsBasePDFReal {n : ℝ} (hn : 0 < n) (v : ℝ) :
    ∫ s : ℝ, Complex.exp (Complex.I * v * s) * (ghsBasePDFReal n s : ℂ) =
      (((Real.cosh v) ^ (-n) : ℝ) : ℂ) := by
  have hinv := congrFun ((continuous_sechPower n).fourierInv_fourier_eq (integrable_sechPower hn)
    (integrable_fourier_sechPower hn)) (2 * v)
  rw [Real.fourierInv_eq'] at hinv
  have hinv' : ∫ w : ℝ,
      Complex.exp (2 * ↑Real.pi * ↑w * ↑(2 * v) * Complex.I) * 𝓕 (sechPower n) w =
      sechPower n (2 * v) :=
    (integral_congr_ae (ae_of_all _ fun w ↦ by
      simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul]; congr 2; push_cast; ring)).trans
      hinv
  have h4pi_pos : (0 : ℝ) < 4 * Real.pi := by positivity
  have hscale := Measure.integral_comp_mul_left
    (fun w : ℝ ↦ Complex.exp (2 * ↑Real.pi * ↑w * ↑(2 * v) * Complex.I) * 𝓕 (sechPower n) w)
    ((4 * Real.pi)⁻¹)
  rw [inv_inv, abs_of_pos h4pi_pos, Complex.real_smul] at hscale
  have hcongr : ∀ s : ℝ,
      Complex.exp (2 * ↑Real.pi * ↑((4 * Real.pi)⁻¹ * s) * ↑(2 * v) * Complex.I) *
          𝓕 (sechPower n) ((4 * Real.pi)⁻¹ * s) =
        (((2 : ℝ) ^ (-n) * (4 * Real.pi) : ℝ) : ℂ) *
          (Complex.exp (Complex.I * ↑v * ↑s) * (ghsBasePDFReal n s : ℂ)) := by
    intro s
    rw [fourier_sechPower_eq hn, ghsBasePDFReal_of_pos hn,
      show 2 * (Real.pi : ℂ) * ↑((4 * Real.pi)⁻¹ * s) * ↑(2 * v) * Complex.I =
        Complex.I * ↑v * ↑s by push_cast; field_simp [Real.pi_ne_zero]; ring,
      show (n : ℂ) / 2 + 2 * ↑Real.pi * ↑((4 * Real.pi)⁻¹ * s) * Complex.I =
        (n : ℂ) / 2 + (s : ℂ) / 2 * Complex.I by push_cast; field_simp [Real.pi_ne_zero]; ring]
    have hpow : (2 : ℝ) ^ (-n) * (2 : ℝ) ^ (n - 2) = 4⁻¹ := by
      rw [← Real.rpow_add two_pos, show -n + (n - 2) = -2 by ring,
        show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg two_pos.le, Real.rpow_natCast]
      norm_num
    have hreal_coef : (1 : ℝ) / Real.Gamma n =
        ((2 : ℝ) ^ (-n) * (4 * Real.pi)) * ((2 : ℝ) ^ (n - 2) / (Real.pi * Real.Gamma n)) := by
      have hGn : Real.Gamma n ≠ 0 := (Real.Gamma_pos_of_pos hn).ne'
      calc (1 : ℝ) / Real.Gamma n = ((2 : ℝ) ^ (-n) * (2 : ℝ) ^ (n - 2)) * 4 * (1 / Real.Gamma n) :=
            by rw [hpow]; ring
        _ = _ := by field_simp [Real.pi_ne_zero, hGn]
    rw [show (‖Complex.Gamma ((n : ℂ) / 2 + (s : ℂ) / 2 * Complex.I)‖ ^ 2 / Real.Gamma n : ℝ) =
        ((2 : ℝ) ^ (-n) * (4 * Real.pi)) * ((2 : ℝ) ^ (n - 2) / (Real.pi * Real.Gamma n) *
          ‖Complex.Gamma ((n : ℂ) / 2 + (s : ℂ) / 2 * Complex.I)‖ ^ 2) by
        calc _ = (1 / Real.Gamma n) *
              ‖Complex.Gamma ((n : ℂ) / 2 + (s : ℂ) / 2 * Complex.I)‖ ^ 2 := by ring
          _ = _ := by rw [hreal_coef]; ring]
    push_cast; ring
  rw [integral_congr_ae (ae_of_all _ hcongr), integral_const_mul, hinv',
    show sechPower n (2 * v) = (((2 : ℝ) ^ (-n) : ℝ) : ℂ) * (((Real.cosh v) ^ (-n) : ℝ) : ℂ) by
      dsimp only [sechPower]
      rw [show 2 * v / 2 = v by ring, Real.mul_rpow two_pos.le (Real.cosh_pos v).le,
        Complex.ofReal_mul]] at hscale
  refine mul_left_cancel₀
    (Complex.ofReal_ne_zero.mpr (mul_ne_zero (Real.rpow_pos_of_pos two_pos (-n)).ne' h4pi_pos.ne'))
    ?_
  rw [hscale]; push_cast; ring

/-- Total integral of `ghsBasePDFReal n`: for `0 < n`, `∫ s, ghsBasePDFReal n s = 1`. -/
theorem integral_ghsBasePDFReal {n : ℝ} (hn : 0 < n) : ∫ s : ℝ, ghsBasePDFReal n s = 1 := by
  have hc := integral_cexp_mul_ghsBasePDFReal hn 0
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul,
    Real.cosh_zero, Real.one_rpow, Complex.ofReal_one] at hc
  have hint : Integrable (fun s : ℝ ↦ (ghsBasePDFReal n s : ℂ)) :=
    Integrable.of_integral_ne_zero (by rw [hc]; exact one_ne_zero)
  calc ∫ s : ℝ, ghsBasePDFReal n s = (∫ s : ℝ, (ghsBasePDFReal n s : ℂ)).re := by
        rw [← RCLike.re_eq_complex_re, ← integral_re hint]; rfl
    _ = 1 := by rw [hc, Complex.one_re]

/-- `ghsBasePDFReal n` is Lebesgue integrable on `ℝ` for every `n ∈ ℝ`. -/
theorem integrable_ghsBasePDFReal (n : ℝ) : Integrable (ghsBasePDFReal n) := by
  rcases lt_or_ge 0 n with hn | hn
  · exact Integrable.of_integral_ne_zero (by rw [integral_ghsBasePDFReal hn]; exact one_ne_zero)
  · rw [show ghsBasePDFReal n = fun _ ↦ (0 : ℝ) from funext (ghsBasePDFReal_of_nonpos hn)]
    exact integrable_zero ℝ ℝ volume

/-- Total `ℝ≥0∞`-lintegral of `ghsBasePDF n` equals `1` for `0 < n`. -/
theorem lintegral_ghsBasePDF_eq_one {n : ℝ} (hn : 0 < n) : ∫⁻ s : ℝ, ghsBasePDF n s = 1 := by
  simp_rw [ghsBasePDF]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_ghsBasePDFReal n)
      (ae_of_all _ (ghsBasePDFReal_nonneg n)),
    integral_ghsBasePDFReal hn, ENNReal.ofReal_one]

/-- For `0 < n`, `ghsBaseMeasure n` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_ghsBaseMeasure {n : ℝ} (hn : 0 < n) :
    IsProbabilityMeasure (ghsBaseMeasure n) := by
  constructor
  rw [ghsBaseMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_ghsBasePDF_eq_one hn]

/-- Exact parameter characterization: `ghsBaseMeasure n` is a probability measure iff `0 < n`. -/
@[simp]
theorem isProbabilityMeasure_ghsBaseMeasure_iff {n : ℝ} :
    IsProbabilityMeasure (ghsBaseMeasure n) ↔ 0 < n := by
  refine ⟨fun h ↦ lt_of_not_ge fun hn ↦ ?_, isProbabilityMeasure_ghsBaseMeasure⟩
  rw [ghsBaseMeasure_of_nonpos hn] at h
  exact absurd h.measure_univ (by simp)

/-- `HasPDF` bridge for random variables with law `ghsBaseMeasure n`. -/
theorem hasPDF_of_hasLaw_ghsBaseMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {n : ℝ} (hX : HasLaw X (ghsBaseMeasure n) P) : HasPDF X P volume :=
  hasPDF_of_hasLaw_withDensity (measurable_ghsBasePDF n).aemeasurable hX

/-- Density identification for random variables with law `ghsBaseMeasure n`. -/
theorem pdf_eq_ghsBasePDF_of_hasLaw_ghsBaseMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {n : ℝ} (hX : HasLaw X (ghsBaseMeasure n) P) :
    pdf X P volume =ᵐ[volume] ghsBasePDF n :=
  pdf_eq_of_hasLaw_withDensity (measurable_ghsBasePDF n).aemeasurable hX

/-- Radon–Nikodym derivative of `ghsBaseMeasure n` with respect to Lebesgue measure. -/
theorem rnDeriv_ghsBaseMeasure (n : ℝ) :
    (ghsBaseMeasure n).rnDeriv volume =ᵐ[volume] ghsBasePDF n :=
  Measure.rnDeriv_withDensity volume (measurable_ghsBasePDF n)

/-- Integrability transfer under `ghsBaseMeasure n`. -/
theorem integrable_ghsBaseMeasure_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℝ} {f : ℝ → E} :
    Integrable f (ghsBaseMeasure n) ↔ Integrable fun s : ℝ ↦ ghsBasePDFReal n s • f s := by
  rw [ghsBaseMeasure_def, funext (ghsBasePDF_def n)]
  exact integrable_withDensity_ofReal_iff (measurable_ghsBasePDFReal n).aemeasurable
    (ae_of_all _ (ghsBasePDFReal_nonneg n))

/-- Integral transfer under `ghsBaseMeasure n`. -/
theorem integral_ghsBaseMeasure_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℝ) (f : ℝ → E) :
    ∫ s, f s ∂ghsBaseMeasure n = ∫ s, ghsBasePDFReal n s • f s := by
  rw [ghsBaseMeasure_def, funext (ghsBasePDF_def n)]
  exact integral_withDensity_ofReal (measurable_ghsBasePDFReal n).aemeasurable
    (ae_of_all _ (ghsBasePDFReal_nonneg n)) f

private lemma integrableOn_rpow_mul_exp_neg_Ici {p δ : ℝ} (hδ : 0 < δ) :
    IntegrableOn (fun s : ℝ ↦ s ^ p * Real.exp (-δ * s)) (Ici 2) := by
  have hlim : Tendsto (fun s : ℝ ↦ s ^ p * Real.exp (-(δ / 2) * s)) atTop (𝓝 0) := by
    simpa [neg_mul] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p (δ / 2) (half_pos hδ)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (Metric.ball_mem_nhds 0 one_pos))
  set M : ℝ := max 2 N
  have hIcc : IntegrableOn (fun s : ℝ ↦ s ^ p * Real.exp (-δ * s)) (Icc 2 M) :=
    ((ContinuousOn.rpow_const (continuousOn_id' _) fun s (hs : s ∈ Icc 2 M) ↦
      Or.inl (by linarith [hs.1])).mul (by fun_prop)).integrableOn_compact isCompact_Icc
  have hIoi : IntegrableOn (fun s : ℝ ↦ s ^ p * Real.exp (-δ * s)) (Ioi M) := by
    refine (exp_neg_integrableOn_Ioi M (half_pos hδ)).mono' ?_ ?_
    · exact ((ContinuousOn.rpow_const (continuousOn_id' _) fun s (hs : M < s) ↦
        Or.inl (by linarith [le_max_left 2 N])).mul (by fun_prop)).aestronglyMeasurable
        measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : M < s)
      have hs_pos : 0 < s := by linarith [le_max_left 2 N]
      have hb : ‖s ^ p * Real.exp (-(δ / 2) * s)‖ < 1 :=
        by simpa using hN s ((le_max_right 2 N).trans hs.le)
      rw [Real.norm_of_nonneg (by positivity)] at hb
      rw [Real.norm_of_nonneg (by positivity), show s ^ p * Real.exp (-δ * s) =
        (s ^ p * Real.exp (-(δ / 2) * s)) * Real.exp (-(δ / 2) * s) by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring]
      exact mul_le_of_le_one_left (Real.exp_pos _).le hb.le
  have hunion : Ici (2 : ℝ) = Icc 2 M ∪ Ioi M := by
    ext x; simp only [mem_Ici, mem_union, mem_Icc, mem_Ioi]
    exact ⟨fun hx ↦ le_or_gt x M |>.imp_left (fun h ↦ ⟨hx, h⟩),
      fun h ↦ h.elim And.left (fun hgt ↦ (le_max_left 2 N).trans hgt.le)⟩
  rw [hunion, integrableOn_union]
  exact ⟨hIcc, hIoi⟩

private lemma vertical_Gamma_sq_factor {n s : ℝ} (hs : 0 < s) :
    ((s / 2) ^ (n / 2 - 1 / 2)) ^ 2 = (2 : ℝ) ^ (1 - n) * s ^ (n - 1) ∧
      (Real.exp (-Real.pi * (s / 2) / 2)) ^ 2 = Real.exp (-Real.pi * s / 2) := by
  refine ⟨?_, by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring⟩
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
    show (n / 2 - 1 / 2) * (2 : ℕ) = n - 1 by push_cast; ring,
    div_eq_mul_inv, Real.mul_rpow hs.le (by positivity), Real.inv_rpow two_pos.le,
    ← Real.rpow_neg two_pos.le, show -(n - 1) = 1 - n by ring, mul_comm]

private lemma integrableOn_ghsBasePDFReal_mul_exp_Ici {n θ : ℝ} (hn : 0 < n)
    (hθ : θ < Real.pi / 2) :
    IntegrableOn (fun s : ℝ ↦ ghsBasePDFReal n s * Real.exp (θ * s)) (Ici 2) := by
  obtain ⟨_, c₂, _, hc₂, hst⟩ := Complex.exists_vertical_Gamma_bounds (n / 2)
  set δ : ℝ := Real.pi / 2 - θ
  set K : ℝ := (2 : ℝ) ^ (n - 2) / (Real.pi * Real.Gamma n) * c₂ ^ 2 * (2 : ℝ) ^ (1 - n)
  refine ((integrableOn_rpow_mul_exp_neg_Ici (p := n - 1) (sub_pos.mpr hθ)).const_mul K).mono'
    (((continuous_ghsBasePDFReal n).mul (by fun_prop)).aestronglyMeasurable.restrict) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with s (hs : 2 ≤ s)
  have hs_pos : 0 < s := by linarith
  have hG := (hst (s / 2) (by rw [abs_of_pos (half_pos hs_pos)]; linarith)).2
  rw [abs_of_pos (half_pos hs_pos)] at hG
  obtain ⟨hrp, hexp⟩ := vertical_Gamma_sq_factor (n := n) hs_pos
  have hG_sq : ‖Complex.Gamma ((n : ℂ) / 2 + (s : ℂ) / 2 * Complex.I)‖ ^ 2 ≤
      c₂ ^ 2 * (2 : ℝ) ^ (1 - n) * s ^ (n - 1) * Real.exp (-Real.pi * s / 2) := by
    rw [show ((n : ℂ) / 2 + (s : ℂ) / 2 * Complex.I) =
      (((n / 2 : ℝ) : ℂ) + ((s / 2 : ℝ) : ℂ) * Complex.I) by push_cast; ring]
    calc ‖Complex.Gamma (↑(n / 2) + ↑(s / 2) * Complex.I)‖ ^ 2
        ≤ (c₂ * (s / 2) ^ (n / 2 - 1 / 2) * Real.exp (-Real.pi * (s / 2) / 2)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hG 2
      _ = c₂ ^ 2 * ((s / 2) ^ (n / 2 - 1 / 2)) ^ 2 *
            (Real.exp (-Real.pi * (s / 2) / 2)) ^ 2 := by ring
      _ = _ := by rw [hrp, hexp]; ring
  rw [Real.norm_of_nonneg (mul_nonneg (ghsBasePDFReal_nonneg n s) (Real.exp_pos _).le),
    ghsBasePDFReal_of_pos hn]
  have hexp_eq : Real.exp (-Real.pi * s / 2) * Real.exp (θ * s) = Real.exp (-δ * s) := by
    rw [← Real.exp_add]; congr 1; dsimp only [δ]; ring
  have hpref : 0 ≤ (2 : ℝ) ^ (n - 2) / (Real.pi * Real.Gamma n) := by
    have := Real.Gamma_pos_of_pos hn; positivity
  calc (2 : ℝ) ^ (n - 2) / (Real.pi * Real.Gamma n) *
        ‖Complex.Gamma (↑n / 2 + ↑s / 2 * Complex.I)‖ ^ 2 * Real.exp (θ * s)
      ≤ (2 : ℝ) ^ (n - 2) / (Real.pi * Real.Gamma n) *
          (c₂ ^ 2 * (2 : ℝ) ^ (1 - n) * s ^ (n - 1) * Real.exp (-Real.pi * s / 2)) *
          Real.exp (θ * s) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG_sq hpref) (Real.exp_pos _).le
    _ = K * (s ^ (n - 1) * Real.exp (-δ * s)) := by
        calc _ = (K * s ^ (n - 1)) * (Real.exp (-Real.pi * s / 2) * Real.exp (θ * s)) := by
              dsimp only [K]; ring
          _ = _ := by rw [hexp_eq]; ring

private lemma integrable_exp_mul_id_ghsBaseMeasure {n θ : ℝ} (hn : 0 < n)
    (hθ : |θ| < Real.pi / 2) :
    Integrable (fun s : ℝ ↦ Real.exp (θ * s)) (ghsBaseMeasure n) := by
  rw [integrable_ghsBaseMeasure_iff]
  simp only [smul_eq_mul]
  have hmid : IntegrableOn (fun s : ℝ ↦ ghsBasePDFReal n s * Real.exp (θ * s)) (Icc (-2) 2) :=
    ((continuous_ghsBasePDFReal n).mul (by fun_prop)).continuousOn.integrableOn_compact
      isCompact_Icc
  have hright := integrableOn_ghsBasePDFReal_mul_exp_Ici hn (abs_lt.mp hθ).2
  have hleft : IntegrableOn (fun s : ℝ ↦ ghsBasePDFReal n s * Real.exp (θ * s)) (Iic (-2)) := by
    have hneg := (integrableOn_ghsBasePDFReal_mul_exp_Ici hn
      (by linarith [(abs_lt.mp hθ).1] : -θ < Real.pi / 2)).comp_neg
    rw [show -(Ici (2 : ℝ)) = Iic (-2) by simp] at hneg
    exact hneg.congr_fun (fun s _ ↦ by simp [ghsBasePDFReal_neg]) measurableSet_Iic
  have huniv : (univ : Set ℝ) = Iic (-2) ∪ Icc (-2) 2 ∪ Ici 2 := by
    ext x; simp only [mem_univ, mem_union, mem_Iic, mem_Icc, mem_Ici, true_iff]
    rcases le_or_gt x (-2) with h1 | h1
    · exact Or.inl (Or.inl h1)
    · rcases le_or_gt x 2 with h2 | h2
      · exact Or.inl (Or.inr ⟨h1.le, h2⟩)
      · exact Or.inr h2.le
  rw [← integrableOn_univ, huniv, integrableOn_union, integrableOn_union]
  exact ⟨⟨hleft, hmid⟩, hright⟩

private lemma not_integrable_exp_mul_id_ghsBaseMeasure {n θ : ℝ} (hn : 0 < n)
    (hθ : Real.pi / 2 ≤ |θ|) :
    ¬ Integrable (fun s : ℝ ↦ Real.exp (θ * s)) (ghsBaseMeasure n) := by
  intro hint
  rw [integrable_ghsBaseMeasure_iff] at hint
  simp only [smul_eq_mul] at hint
  obtain ⟨c₁, _, hc₁, _, hst⟩ := Complex.exists_vertical_Gamma_bounds (n / 2)
  set K₁ : ℝ := (2 : ℝ) ^ (n - 2) / (Real.pi * Real.Gamma n) * c₁ ^ 2 * (2 : ℝ) ^ (1 - n)
  have hK₁_pos : 0 < K₁ := by dsimp only [K₁]; have := Real.Gamma_pos_of_pos hn; positivity
  have htail_ge : ∀ θ' : ℝ, Real.pi / 2 ≤ θ' →
      IntegrableOn (fun s : ℝ ↦ ghsBasePDFReal n s * Real.exp (θ' * s)) (Ioi 2) → False := by
    intro θ' hθ' htail
    have hrpow : IntegrableOn (fun s : ℝ ↦ K₁ * s ^ (n - 1)) (Ioi 2) := by
      refine htail.mono' (((ContinuousOn.rpow_const (continuousOn_id' _) fun s (hs : 2 < s) ↦
        Or.inl (by linarith)).const_mul K₁).aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 2 < s)
      have hs_pos : 0 < s := by linarith
      have hG := (hst (s / 2) (by rw [abs_of_pos (half_pos hs_pos)]; linarith)).1
      rw [abs_of_pos (half_pos hs_pos)] at hG
      obtain ⟨hrp, hexp⟩ := vertical_Gamma_sq_factor (n := n) hs_pos
      have hG_sq : c₁ ^ 2 * (2 : ℝ) ^ (1 - n) * s ^ (n - 1) * Real.exp (-Real.pi * s / 2) ≤
          ‖Complex.Gamma ((n : ℂ) / 2 + (s : ℂ) / 2 * Complex.I)‖ ^ 2 := by
        rw [show ((n : ℂ) / 2 + (s : ℂ) / 2 * Complex.I) =
          (((n / 2 : ℝ) : ℂ) + ((s / 2 : ℝ) : ℂ) * Complex.I) by push_cast; ring]
        calc c₁ ^ 2 * (2 : ℝ) ^ (1 - n) * s ^ (n - 1) * Real.exp (-Real.pi * s / 2)
            = (c₁ * (s / 2) ^ (n / 2 - 1 / 2) * Real.exp (-Real.pi * (s / 2) / 2)) ^ 2 := by
              calc _ = c₁ ^ 2 * ((s / 2) ^ (n / 2 - 1 / 2)) ^ 2 *
                    (Real.exp (-Real.pi * (s / 2) / 2)) ^ 2 := by rw [hrp, hexp]; ring
                _ = _ := by ring
          _ ≤ ‖Complex.Gamma (↑(n / 2) + ↑(s / 2) * Complex.I)‖ ^ 2 :=
              pow_le_pow_left₀ (by positivity) hG 2
      have hexp_ge : 1 ≤ Real.exp (-Real.pi * s / 2) * Real.exp (θ' * s) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
      rw [Real.norm_of_nonneg (by positivity), ghsBasePDFReal_of_pos hn]
      have hpref : 0 ≤ (2 : ℝ) ^ (n - 2) / (Real.pi * Real.Gamma n) := by
        have := Real.Gamma_pos_of_pos hn; positivity
      calc K₁ * s ^ (n - 1)
          ≤ (K₁ * s ^ (n - 1)) * (Real.exp (-Real.pi * s / 2) * Real.exp (θ' * s)) :=
            le_mul_of_one_le_right (by positivity) hexp_ge
        _ = (2 : ℝ) ^ (n - 2) / (Real.pi * Real.Gamma n) *
              (c₁ ^ 2 * (2 : ℝ) ^ (1 - n) * s ^ (n - 1) * Real.exp (-Real.pi * s / 2)) *
              Real.exp (θ' * s) := by dsimp only [K₁]; ring
        _ ≤ (2 : ℝ) ^ (n - 2) / (Real.pi * Real.Gamma n) *
              ‖Complex.Gamma (↑n / 2 + ↑s / 2 * Complex.I)‖ ^ 2 * Real.exp (θ' * s) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG_sq hpref) (Real.exp_pos _).le
    have hrpow' : IntegrableOn (fun s : ℝ ↦ s ^ (n - 1)) (Ioi 2) :=
      Integrable.congr (hrpow.const_mul K₁⁻¹)
        (ae_of_all _ fun s ↦ by dsimp only; field_simp [hK₁_pos.ne'])
    rw [integrableOn_Ioi_rpow_iff two_pos] at hrpow'
    linarith
  rcases le_total 0 θ with hθ_nn | hθ_np
  · rw [abs_of_nonneg hθ_nn] at hθ
    exact htail_ge θ hθ hint.integrableOn
  · rw [abs_of_nonpos hθ_np] at hθ
    have hcongr : Integrable fun s : ℝ ↦ ghsBasePDFReal n s * Real.exp ((-θ) * s) :=
      hint.comp_neg.congr (ae_of_all _ fun s ↦ by simp [ghsBasePDFReal_neg])
    exact htail_ge (-θ) hθ hcongr.integrableOn

/-- Exact exponential-integrability domain of `ghsBaseMeasure n`: for `0 < n`,
`integrableExpSet id (ghsBaseMeasure n) = Ioo (-(π / 2)) (π / 2)`. -/
@[simp]
theorem integrableExpSet_id_ghsBaseMeasure {n : ℝ} (hn : 0 < n) :
    integrableExpSet id (ghsBaseMeasure n) = Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  ext θ
  simp only [integrableExpSet, Set.mem_ofPred_eq, id_eq, mem_Ioo, ← abs_lt]
  exact ⟨fun h ↦ lt_of_not_ge fun hge ↦ not_integrable_exp_mul_id_ghsBaseMeasure hn hge h,
    integrable_exp_mul_id_ghsBaseMeasure hn⟩

/-- In the open vertical strip `|Re ζ| < π / 2`, `cos ζ` has strictly positive real part and
hence belongs to `Complex.slitPlane`. -/
theorem cos_mem_slitPlane_of_abs_re_lt_pi_div_two {ζ : ℂ} (hζ : |ζ.re| < Real.pi / 2) :
    Complex.cos ζ ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  have hcos_eq : Complex.cos ζ =
      ((Real.cos ζ.re : ℂ) * (Real.cosh ζ.im : ℂ) -
        ((Real.sin ζ.re * Real.sinh ζ.im : ℝ) : ℂ) * Complex.I) := by
    conv_lhs => rw [← Complex.re_add_im ζ]
    rw [Complex.cos_add, Complex.cos_mul_I, Complex.sin_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
    push_cast; ring
  rw [hcos_eq]
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero, Complex.I_re, Complex.I_im, mul_one]
  exact mul_pos (Real.cos_pos_of_mem_Ioo (abs_lt.mp hζ)) (Real.cosh_pos ζ.im)

/-- Characteristic function of `ghsBaseMeasure n`: for `0 < n` and all `v ∈ ℝ`,
`charFun (ghsBaseMeasure n) v = (cosh v) ^ (-n)`. -/
@[simp]
theorem charFun_ghsBaseMeasure {n : ℝ} (hn : 0 < n) (v : ℝ) :
    charFun (ghsBaseMeasure n) v = (((Real.cosh v) ^ (-n) : ℝ) : ℂ) := by
  rw [charFun_apply_real, integral_ghsBaseMeasure_eq, ← integral_cexp_mul_ghsBasePDFReal hn v]
  refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
  dsimp only
  rw [Complex.real_smul, mul_comm]
  congr 2; ring

/-- Complex moment-generating function of `ghsBaseMeasure n` on the open strip `|Re ζ| < π / 2`:
for `0 < n`, `complexMGF id (ghsBaseMeasure n) ζ = (cos ζ) ^ (-n)`. -/
theorem complexMGF_id_ghsBaseMeasure {n : ℝ} (hn : 0 < n) {ζ : ℂ}
    (hζ : |ζ.re| < Real.pi / 2) :
    complexMGF id (ghsBaseMeasure n) ζ = (Complex.cos ζ) ^ (-(n : ℂ)) := by
  let U : Set ℂ := {z : ℂ | |z.re| < Real.pi / 2}
  have hU_eq : U = {z : ℂ | z.re ∈ interior (integrableExpSet id (ghsBaseMeasure n))} := by
    ext z
    simp only [U, Set.mem_ofPred_eq, integrableExpSet_id_ghsBaseMeasure hn,
      isOpen_Ioo.interior_eq, mem_Ioo, abs_lt]
  have hU_conv : Convex ℝ U := by
    have hpre : U = (Complex.reCLM : ℂ →ₗ[ℝ] ℝ) ⁻¹' Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
      ext z; simp [U, abs_lt]
    rw [hpre]
    exact (convex_Ioo _ _).linear_preimage _
  have h0U : (0 : ℂ) ∈ U := by simp [U, Real.pi_pos]
  have hana_lhs : AnalyticOnNhd ℂ (complexMGF id (ghsBaseMeasure n)) U := by
    rw [hU_eq]
    exact analyticOnNhd_complexMGF
  have hana_rhs : AnalyticOnNhd ℂ (fun z : ℂ ↦ (Complex.cos z) ^ (-(n : ℂ))) U := by
    have hcos_ana : AnalyticOnNhd ℂ Complex.cos U :=
      Complex.differentiable_cos.differentiableOn.analyticOnNhd
        (isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const)
    exact AnalyticOnNhd.cpow hcos_ana analyticOnNhd_const
      fun z hz ↦ cos_mem_slitPlane_of_abs_re_lt_pi_div_two hz
  have hfreq : ∃ᶠ z : ℂ in 𝓝[≠] (0 : ℂ),
      complexMGF id (ghsBaseMeasure n) z = (Complex.cos z) ^ (-(n : ℂ)) := by
    have him : Tendsto (fun v : ℝ ↦ (v : ℂ) * Complex.I) (𝓝[≠] 0) (𝓝[≠] (0 : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨tendsto_nhdsWithin_of_tendsto_nhds ?_, ?_⟩
      · have hc : Continuous fun v : ℝ ↦ (v : ℂ) * Complex.I := by fun_prop
        simpa using hc.tendsto (0 : ℝ)
      · filter_upwards [self_mem_nhdsWithin] with v hv
        exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hv) Complex.I_ne_zero
    refine him.frequently (Eventually.frequently ?_)
    filter_upwards [self_mem_nhdsWithin] with v _
    rw [complexMGF_id_mul_I, charFun_ghsBaseMeasure hn v, Complex.cos_mul_I,
      ← Complex.ofReal_cosh, ← Complex.ofReal_neg, Complex.ofReal_cpow (Real.cosh_pos v).le]
  exact hana_lhs.eqOn_of_preconnected_of_frequently_eq hana_rhs hU_conv.isPreconnected h0U
    hfreq hζ

/-- Real moment-generating function of `ghsBaseMeasure n`: for `0 < n` and `|θ| < π / 2`,
`mgf id (ghsBaseMeasure n) θ = (cos θ) ^ (-n)`. -/
@[simp]
theorem mgf_id_ghsBaseMeasure {n : ℝ} (hn : 0 < n) {θ : ℝ} (hθ : |θ| < Real.pi / 2) :
    mgf id (ghsBaseMeasure n) θ = (Real.cos θ) ^ (-n) := by
  have hc := complexMGF_id_ghsBaseMeasure hn (ζ := (θ : ℂ)) (by simpa using hθ)
  rw [complexMGF_ofReal] at hc
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo (abs_lt.mp hθ)
  have hrhs : (Complex.cos (θ : ℂ)) ^ (-(n : ℂ)) = (((Real.cos θ) ^ (-n) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_neg, Complex.ofReal_cpow hcos_pos.le]
  rw [hrhs] at hc
  exact Complex.ofReal_injective hc

/-- Cumulant-generating function of `ghsBaseMeasure n`: for `0 < n` and `|θ| < π / 2`,
`cgf id (ghsBaseMeasure n) θ = -n * log (cos θ)`. -/
@[simp]
theorem cgf_id_ghsBaseMeasure {n : ℝ} (hn : 0 < n) {θ : ℝ} (hθ : |θ| < Real.pi / 2) :
    cgf id (ghsBaseMeasure n) θ = -n * Real.log (Real.cos θ) := by
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo (abs_lt.mp hθ)
  rw [cgf, mgf_id_ghsBaseMeasure hn hθ, Real.log_rpow hcos_pos]

private lemma deriv_cgf_id_ghsBaseMeasure {n : ℝ} (hn : 0 < n) {θ : ℝ}
    (hθ : |θ| < Real.pi / 2) :
    deriv (cgf id (ghsBaseMeasure n)) θ = n * Real.tan θ := by
  have hev : cgf id (ghsBaseMeasure n) =ᶠ[𝓝 θ] fun t : ℝ ↦ -n * Real.log (Real.cos t) := by
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hθ] with t ht
      using cgf_id_ghsBaseMeasure hn ht
  rw [hev.deriv_eq]
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo (abs_lt.mp hθ)
  exact (((Real.hasDerivAt_cos θ).log hcos_pos.ne').const_mul (-n)).congr_deriv
    (by rw [Real.tan_eq_sin_div_cos]; ring) |>.deriv

private lemma iteratedDeriv_two_cgf_id_ghsBaseMeasure {n : ℝ} (hn : 0 < n) {θ : ℝ}
    (hθ : |θ| < Real.pi / 2) :
    iteratedDeriv 2 (cgf id (ghsBaseMeasure n)) θ = n / Real.cos θ ^ 2 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hev : deriv (cgf id (ghsBaseMeasure n)) =ᶠ[𝓝 θ] fun t : ℝ ↦ n * Real.tan t := by
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hθ] with t ht
      using deriv_cgf_id_ghsBaseMeasure hn ht
  rw [hev.deriv_eq]
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo (abs_lt.mp hθ)
  exact (((Real.hasDerivAt_tan hcos_pos.ne').const_mul n).congr_deriv (by ring)).deriv

/-- Every finite `Lp` moment of `ghsBaseMeasure n` exists for `0 < n`. -/
theorem memLp_id_ghsBaseMeasure {n : ℝ} (hn : 0 < n) (p : ℝ≥0) :
    MemLp id p (ghsBaseMeasure n) := by
  have _ : IsProbabilityMeasure (ghsBaseMeasure n) := isProbabilityMeasure_ghsBaseMeasure hn
  have h0 : (0 : ℝ) ∈ interior (integrableExpSet id (ghsBaseMeasure n)) := by
    rw [integrableExpSet_id_ghsBaseMeasure hn, isOpen_Ioo.interior_eq]
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hm := memLp_tilted_mul (X := (id : ℝ → ℝ)) (μ := ghsBaseMeasure n) h0 p
  have ht0 : (ghsBaseMeasure n).tilted (fun x : ℝ ↦ (0 : ℝ) * id x) = ghsBaseMeasure n := by
    simp [zero_mul]
  rwa [ht0] at hm

/-- The symmetric base GHS distribution has mean `0`. -/
@[simp]
theorem integral_id_ghsBaseMeasure (n : ℝ) : ∫ s : ℝ, s ∂ghsBaseMeasure n = 0 := by
  rcases lt_or_ge 0 n with hn | hn
  · have _ : IsProbabilityMeasure (ghsBaseMeasure n) := isProbabilityMeasure_ghsBaseMeasure hn
    have h0 : (0 : ℝ) ∈ interior (integrableExpSet id (ghsBaseMeasure n)) := by
      rw [integrableExpSet_id_ghsBaseMeasure hn, isOpen_Ioo.interior_eq]
      exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have htilt := integral_tilted_mul_self (X := (id : ℝ → ℝ)) (μ := ghsBaseMeasure n) h0
    have ht0 : (ghsBaseMeasure n).tilted (fun x : ℝ ↦ (0 : ℝ) * id x) = ghsBaseMeasure n := by
      simp [zero_mul]
    rw [ht0, deriv_cgf_id_ghsBaseMeasure hn (by simp [Real.pi_pos]), Real.tan_zero,
      mul_zero] at htilt
    exact htilt
  · simp [ghsBaseMeasure_of_nonpos hn]

/-- The symmetric base GHS distribution with shape `0 < n` has variance `n`. -/
@[simp]
theorem variance_id_ghsBaseMeasure {n : ℝ} (hn : 0 < n) :
    variance id (ghsBaseMeasure n) = n := by
  have _ : IsProbabilityMeasure (ghsBaseMeasure n) := isProbabilityMeasure_ghsBaseMeasure hn
  have h0 : (0 : ℝ) ∈ interior (integrableExpSet id (ghsBaseMeasure n)) := by
    rw [integrableExpSet_id_ghsBaseMeasure hn, isOpen_Ioo.interior_eq]
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have htilt := variance_tilted_mul (X := (id : ℝ → ℝ)) (μ := ghsBaseMeasure n) h0
  have ht0 : (ghsBaseMeasure n).tilted (fun x : ℝ ↦ (0 : ℝ) * id x) = ghsBaseMeasure n := by
    simp [zero_mul]
  rw [ht0, iteratedDeriv_two_cgf_id_ghsBaseMeasure hn (by simp [Real.pi_pos]),
    Real.cos_zero, one_pow, div_one] at htilt
  exact htilt

/-! ### Section 3: Exponentially tilted GHS natural exponential family and convolution closure -/

/-- Real-valued Lebesgue density of the exponentially tilted generalized hyperbolic secant law
`GHS(n, θ)`, equal to `ghsBasePDFReal n s * (cos θ) ^ n * exp (θ * s)` on `0 < n` and
`|θ| < π / 2`, and `0` outside. -/
def ghsTiltedPDFReal (n θ s : ℝ) : ℝ :=
  if 0 < n ∧ |θ| < Real.pi / 2 then
    ghsBasePDFReal n s * (Real.cos θ) ^ n * Real.exp (θ * s)
  else 0

theorem ghsTiltedPDFReal_def (n θ s : ℝ) :
    ghsTiltedPDFReal n θ s =
      if 0 < n ∧ |θ| < Real.pi / 2 then
        ghsBasePDFReal n s * (Real.cos θ) ^ n * Real.exp (θ * s)
      else 0 :=
  rfl

/-- `ℝ≥0∞`-valued Lebesgue density of `GHS(n, θ)`. -/
def ghsTiltedPDF (n θ s : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (ghsTiltedPDFReal n θ s)

theorem ghsTiltedPDF_def (n θ s : ℝ) :
    ghsTiltedPDF n θ s = ENNReal.ofReal (ghsTiltedPDFReal n θ s) :=
  rfl

/-- Exponentially tilted generalized hyperbolic secant measure `GHS(n, θ)` on `ℝ`. -/
def ghsTiltedMeasure (n θ : ℝ) : Measure ℝ :=
  if 0 < n ∧ |θ| < Real.pi / 2 then (ghsBaseMeasure n).tilted (θ * ·) else 0

theorem ghsTiltedMeasure_def (n θ : ℝ) :
    ghsTiltedMeasure n θ =
      if 0 < n ∧ |θ| < Real.pi / 2 then (ghsBaseMeasure n).tilted (θ * ·) else 0 :=
  rfl

@[simp, grind =]
theorem ghsTiltedPDFReal_of_valid {n θ : ℝ} (hn : 0 < n) (hθ : |θ| < Real.pi / 2) (s : ℝ) :
    ghsTiltedPDFReal n θ s = ghsBasePDFReal n s * (Real.cos θ) ^ n * Real.exp (θ * s) :=
  ite_eq_left ⟨hn, hθ⟩

@[simp]
theorem ghsTiltedMeasure_of_valid {n θ : ℝ} (hn : 0 < n) (hθ : |θ| < Real.pi / 2) :
    ghsTiltedMeasure n θ = (ghsBaseMeasure n).tilted (θ * ·) :=
  ite_eq_left ⟨hn, hθ⟩

@[simp]
theorem ghsTiltedMeasure_of_nonpos {n : ℝ} (hn : n ≤ 0) (θ : ℝ) :
    ghsTiltedMeasure n θ = 0 :=
  ite_eq_right fun h ↦ absurd h.1 (not_lt.mpr hn)

@[simp]
theorem ghsTiltedMeasure_of_pi_div_two_le_abs {θ : ℝ} (n : ℝ) (hθ : Real.pi / 2 ≤ |θ|) :
    ghsTiltedMeasure n θ = 0 :=
  ite_eq_right fun h ↦ absurd h.2 (not_lt.mpr hθ)

/-- Unconditional tilting identity: `ghsTiltedMeasure n θ = (ghsBaseMeasure n).tilted (θ * ·)`
for all `n, θ ∈ ℝ`. -/
theorem ghsTiltedMeasure_eq_tilted (n θ : ℝ) :
    ghsTiltedMeasure n θ = (ghsBaseMeasure n).tilted (θ * ·) := by
  by_cases hn : 0 < n
  · by_cases hθ : |θ| < Real.pi / 2
    · exact ghsTiltedMeasure_of_valid hn hθ
    · rw [ghsTiltedMeasure_of_pi_div_two_le_abs n (not_lt.mp hθ),
        tilted_of_not_integrable (not_integrable_exp_mul_id_ghsBaseMeasure hn (not_lt.mp hθ))]
  · rw [ghsTiltedMeasure_of_nonpos (not_lt.mp hn) θ,
      ghsBaseMeasure_of_nonpos (not_lt.mp hn), tilted_zero_measure]

theorem ghsTiltedPDFReal_nonneg (n θ s : ℝ) : 0 ≤ ghsTiltedPDFReal n θ s := by
  by_cases h : 0 < n ∧ |θ| < Real.pi / 2
  · rw [ghsTiltedPDFReal_of_valid h.1 h.2]
    have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo (abs_lt.mp h.2)
    exact mul_nonneg (mul_nonneg (ghsBasePDFReal_nonneg n s) (Real.rpow_pos_of_pos hcos n).le)
      (Real.exp_pos _).le
  · rw [ghsTiltedPDFReal, ite_eq_right h]

theorem ghsTiltedPDFReal_pos {n θ : ℝ} (hn : 0 < n) (hθ : |θ| < Real.pi / 2) (s : ℝ) :
    0 < ghsTiltedPDFReal n θ s := by
  rw [ghsTiltedPDFReal_of_valid hn hθ]
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo (abs_lt.mp hθ)
  exact mul_pos (mul_pos (ghsBasePDFReal_pos hn s) (Real.rpow_pos_of_pos hcos n)) (Real.exp_pos _)

@[fun_prop]
theorem measurable_ghsTiltedPDFReal (n θ : ℝ) : Measurable (ghsTiltedPDFReal n θ) := by
  by_cases h : 0 < n ∧ |θ| < Real.pi / 2
  · rw [funext (ghsTiltedPDFReal_of_valid h.1 h.2)]
    exact ((measurable_ghsBasePDFReal n).mul_const _).mul (by fun_prop)
  · rw [show ghsTiltedPDFReal n θ = 0 from funext fun s ↦ ite_eq_right h]
    exact measurable_const

@[fun_prop]
theorem measurable_ghsTiltedPDF (n θ : ℝ) : Measurable (ghsTiltedPDF n θ) :=
  (measurable_ghsTiltedPDFReal n θ).ennreal_ofReal

/-- `ghsTiltedMeasure n θ` has Lebesgue density `ghsTiltedPDF n θ` for all `n, θ ∈ ℝ`. -/
theorem ghsTiltedMeasure_eq_withDensity (n θ : ℝ) :
    ghsTiltedMeasure n θ = volume.withDensity (ghsTiltedPDF n θ) := by
  by_cases h : 0 < n ∧ |θ| < Real.pi / 2
  · obtain ⟨hn, hθ⟩ := h
    rw [ghsTiltedMeasure_of_valid hn hθ, ghsBaseMeasure_def,
      TauCeti.tilted_withDensity (measurable_ghsBasePDF n).aemeasurable (by fun_prop),
      ← ghsBaseMeasure_def]
    have hZ : ∫ y : ℝ, Real.exp (θ * y) ∂ghsBaseMeasure n = (Real.cos θ) ^ (-n) := by
      simpa [mgf] using mgf_id_ghsBaseMeasure hn hθ
    rw [hZ]
    congr 1 with s
    rw [ghsBasePDF_def, ghsTiltedPDF_def, ghsTiltedPDFReal_of_valid hn hθ,
      ← ENNReal.ofReal_mul (ghsBasePDFReal_nonneg n s)]
    congr 1
    have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo (abs_lt.mp hθ)
    rw [div_eq_mul_inv, ← Real.rpow_neg hcos.le, neg_neg]
    ring
  · have hzero : ghsTiltedPDF n θ = 0 := by ext s; simp [ghsTiltedPDF, ghsTiltedPDFReal, h]
    rw [ghsTiltedMeasure_def, ite_eq_right h, hzero, withDensity_zero]

/-- At `θ = 0`, `ghsTiltedMeasure n 0` equals `ghsBaseMeasure n`. -/
@[simp]
theorem ghsTiltedMeasure_zero (n : ℝ) : ghsTiltedMeasure n 0 = ghsBaseMeasure n := by
  rcases lt_or_ge 0 n with hn | hn
  · have _ : IsProbabilityMeasure (ghsBaseMeasure n) := isProbabilityMeasure_ghsBaseMeasure hn
    rw [ghsTiltedMeasure_eq_tilted]
    simp [zero_mul]
  · simp [hn]

/-- For `0 < n` and `|θ| < π / 2`, `ghsTiltedMeasure n θ` is a probability measure. -/
theorem isProbabilityMeasure_ghsTiltedMeasure {n θ : ℝ} (hn : 0 < n) (hθ : |θ| < Real.pi / 2) :
    IsProbabilityMeasure (ghsTiltedMeasure n θ) := by
  have _ : IsProbabilityMeasure (ghsBaseMeasure n) := isProbabilityMeasure_ghsBaseMeasure hn
  rw [ghsTiltedMeasure_of_valid hn hθ]
  exact isProbabilityMeasure_tilted (integrable_exp_mul_id_ghsBaseMeasure hn hθ)

/-- Exact parameter characterization: `ghsTiltedMeasure n θ` is a probability measure iff
`0 < n ∧ |θ| < π / 2`. -/
@[simp]
theorem isProbabilityMeasure_ghsTiltedMeasure_iff {n θ : ℝ} :
    IsProbabilityMeasure (ghsTiltedMeasure n θ) ↔ 0 < n ∧ |θ| < Real.pi / 2 := by
  refine ⟨fun h ↦ ?_, fun ⟨hn, hθ⟩ ↦ isProbabilityMeasure_ghsTiltedMeasure hn hθ⟩
  by_contra hc
  rw [ghsTiltedMeasure_def, ite_eq_right hc] at h
  exact absurd h.measure_univ (by simp)

/-- Moment-generating function of `ghsTiltedMeasure n θ`: for `0 < n`, `|θ| < π / 2`, and
`|θ + t| < π / 2`, `mgf id (ghsTiltedMeasure n θ) t = (cos (θ + t) / cos θ) ^ (-n)`. -/
theorem mgf_id_ghsTiltedMeasure {n θ t : ℝ} (hn : 0 < n) (hθ : |θ| < Real.pi / 2)
    (hθt : |θ + t| < Real.pi / 2) :
    mgf id (ghsTiltedMeasure n θ) t = (Real.cos (θ + t) / Real.cos θ) ^ (-n) := by
  rw [mgf, ghsTiltedMeasure_of_valid hn hθ]
  have ht := integral_tilted_mul_eq_mgf (μ := ghsBaseMeasure n) (X := id) (t := θ)
    (fun s : ℝ ↦ Real.exp (t * s))
  simp only [id_eq, smul_eq_mul] at ht ⊢
  rw [ht]
  have hcongr : (fun s : ℝ ↦ Real.exp (θ * s) / mgf id (ghsBaseMeasure n) θ * Real.exp (t * s)) =
      fun s : ℝ ↦ (mgf id (ghsBaseMeasure n) θ)⁻¹ * Real.exp ((θ + t) * s) := by
    ext s
    have hexp : Real.exp (θ * s) * Real.exp (t * s) = Real.exp ((θ + t) * s) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (θ * s) / mgf id (ghsBaseMeasure n) θ * Real.exp (t * s)
        = (mgf id (ghsBaseMeasure n) θ)⁻¹ * (Real.exp (θ * s) * Real.exp (t * s)) := by ring
      _ = (mgf id (ghsBaseMeasure n) θ)⁻¹ * Real.exp ((θ + t) * s) := by rw [hexp]
  rw [hcongr, integral_const_mul]
  change (mgf id (ghsBaseMeasure n) θ)⁻¹ * mgf id (ghsBaseMeasure n) (θ + t) = _
  rw [mgf_id_ghsBaseMeasure hn hθ, mgf_id_ghsBaseMeasure hn hθt]
  have hcθ : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo (abs_lt.mp hθ)
  have hcθt : 0 < Real.cos (θ + t) := Real.cos_pos_of_mem_Ioo (abs_lt.mp hθt)
  rw [Real.div_rpow hcθt.le hcθ.le, div_eq_mul_inv, ← Real.rpow_neg hcθ.le, neg_neg, mul_comm]

/-- Characteristic function of `ghsTiltedMeasure n θ`: for `0 < n`, `|θ| < π / 2`, and `v ∈ ℝ`,
`charFun (ghsTiltedMeasure n θ) v = (cos θ) ^ n * (cos (θ + v * I)) ^ (-n)`. -/
theorem charFun_ghsTiltedMeasure {n θ : ℝ} (hn : 0 < n) (hθ : |θ| < Real.pi / 2) (v : ℝ) :
    charFun (ghsTiltedMeasure n θ) v =
      (((Real.cos θ) ^ n : ℝ) : ℂ) *
        (Complex.cos ((θ : ℂ) + (v : ℂ) * Complex.I)) ^ (-(n : ℂ)) := by
  rw [charFun_apply_real, ghsTiltedMeasure_eq_withDensity, funext (ghsTiltedPDF_def n θ),
    integral_withDensity_ofReal (measurable_ghsTiltedPDFReal n θ).aemeasurable
      (ae_of_all _ (ghsTiltedPDFReal_nonneg n θ))]
  have hζ : |(((θ : ℂ) + (v : ℂ) * Complex.I)).re| < Real.pi / 2 := by simpa using hθ
  have hcmgf := complexMGF_id_ghsBaseMeasure hn hζ
  rw [complexMGF, integral_ghsBaseMeasure_eq] at hcmgf
  have hrew : (∫ s : ℝ, ghsTiltedPDFReal n θ s • Complex.exp (↑v * ↑s * Complex.I)) =
      (((Real.cos θ) ^ n : ℝ) : ℂ) *
        ∫ s : ℝ, ghsBasePDFReal n s • Complex.exp (((θ : ℂ) + (v : ℂ) * Complex.I) * s) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    dsimp only
    rw [ghsTiltedPDFReal_of_valid hn hθ, Complex.real_smul, Complex.real_smul,
      Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_exp]
    have hexp_eq : Complex.exp ↑(θ * s) * Complex.exp (↑v * ↑s * Complex.I) =
        Complex.exp (((θ : ℂ) + (v : ℂ) * Complex.I) * (s : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc (↑(ghsBasePDFReal n s) * ↑(Real.cos θ ^ n) * Complex.exp ↑(θ * s)) *
          Complex.exp (↑v * ↑s * Complex.I)
        = ↑(Real.cos θ ^ n) * (↑(ghsBasePDFReal n s) *
            (Complex.exp ↑(θ * s) * Complex.exp (↑v * ↑s * Complex.I))) := by ring
      _ = ↑(Real.cos θ ^ n) * (↑(ghsBasePDFReal n s) *
            Complex.exp (((θ : ℂ) + (v : ℂ) * Complex.I) * (s : ℂ))) := by rw [hexp_eq]
  rw [hrew]
  simpa [id_eq] using congrArg ((((Real.cos θ) ^ n : ℝ) : ℂ) * ·) hcmgf

/-- Mean of the tilted GHS law: for `0 < n` and `|θ| < π / 2`,
`∫ s, s ∂ghsTiltedMeasure n θ = n * tan θ`. -/
theorem integral_id_ghsTiltedMeasure {n θ : ℝ} (hn : 0 < n) (hθ : |θ| < Real.pi / 2) :
    ∫ s : ℝ, s ∂ghsTiltedMeasure n θ = n * Real.tan θ := by
  have hmem : θ ∈ interior (integrableExpSet id (ghsBaseMeasure n)) := by
    rw [integrableExpSet_id_ghsBaseMeasure hn, isOpen_Ioo.interior_eq]
    exact abs_lt.mp hθ
  rw [ghsTiltedMeasure_of_valid hn hθ]
  have ht := integral_tilted_mul_self (X := (id : ℝ → ℝ)) (μ := ghsBaseMeasure n) hmem
  simpa [id_eq, deriv_cgf_id_ghsBaseMeasure hn hθ] using ht

/-- Variance of the tilted GHS law: for `0 < n` and `|θ| < π / 2`,
`variance id (ghsTiltedMeasure n θ) = n / cos θ ^ 2`. -/
theorem variance_id_ghsTiltedMeasure {n θ : ℝ} (hn : 0 < n) (hθ : |θ| < Real.pi / 2) :
    variance id (ghsTiltedMeasure n θ) = n / Real.cos θ ^ 2 := by
  have hmem : θ ∈ interior (integrableExpSet id (ghsBaseMeasure n)) := by
    rw [integrableExpSet_id_ghsBaseMeasure hn, isOpen_Ioo.interior_eq]
    exact abs_lt.mp hθ
  rw [ghsTiltedMeasure_of_valid hn hθ]
  have ht := variance_tilted_mul (X := (id : ℝ → ℝ)) (μ := ghsBaseMeasure n) hmem
  simpa [iteratedDeriv_two_cgf_id_ghsBaseMeasure hn hθ] using ht

/-- Variance of `ghsTiltedMeasure n θ` in tangent-squared form `n * (1 + tan θ ^ 2)`. -/
theorem variance_id_ghsTiltedMeasure_eq_one_add_tan_sq {n θ : ℝ} (hn : 0 < n)
    (hθ : |θ| < Real.pi / 2) :
    variance id (ghsTiltedMeasure n θ) = n * (1 + Real.tan θ ^ 2) := by
  have hcos : Real.cos θ ≠ 0 := (Real.cos_pos_of_mem_Ioo (abs_lt.mp hθ)).ne'
  rw [variance_id_ghsTiltedMeasure hn hθ, ← Real.inv_one_add_tan_sq hcos]
  field_simp

/-- Mean-slope parameterized GHS law `GHS_mean(n, u) = GHS(n, arctan u)` for `u ∈ ℝ`. -/
def ghsMeanMeasure (n u : ℝ) : Measure ℝ :=
  ghsTiltedMeasure n (Real.arctan u)

theorem ghsMeanMeasure_def (n u : ℝ) : ghsMeanMeasure n u = ghsTiltedMeasure n (Real.arctan u) :=
  rfl

/-- Parameter measurability of `(n, θ) ↦ ghsTiltedMeasure n θ`. -/
@[fun_prop]
theorem measurable_uncurry_ghsTiltedMeasure :
    Measurable fun p : ℝ × ℝ ↦ ghsTiltedMeasure p.1 p.2 := by
  have hmeas_pdf : Measurable fun q : (ℝ × ℝ) × ℝ ↦ ghsTiltedPDF q.1.1 q.1.2 q.2 := by
    have hset : MeasurableSet {q : (ℝ × ℝ) × ℝ | 0 < q.1.1 ∧ |q.1.2| < Real.pi / 2} :=
      (isOpen_lt continuous_const (continuous_fst.comp continuous_fst)).measurableSet.inter
        (isOpen_lt (continuous_abs.comp (continuous_snd.comp continuous_fst))
          continuous_const).measurableSet
    have hbody : Measurable fun q : (ℝ × ℝ) × ℝ ↦
        ghsBasePDFReal q.1.1 q.2 * (Real.cos q.1.2) ^ q.1.1 * Real.exp (q.1.2 * q.2) := by
      have hbase : Measurable fun q : (ℝ × ℝ) × ℝ ↦ ghsBasePDFReal q.1.1 q.2 :=
        measurable_uncurry_ghsBasePDFReal.comp
          ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
      exact (hbase.mul ((Real.continuous_cos.measurable.comp
        (measurable_snd.comp measurable_fst)).pow (measurable_fst.comp measurable_fst))).mul
        (Real.continuous_exp.measurable.comp
          ((measurable_snd.comp measurable_fst).mul measurable_snd))
    have heq : (fun q : (ℝ × ℝ) × ℝ ↦ ghsTiltedPDFReal q.1.1 q.1.2 q.2) =
        {q : (ℝ × ℝ) × ℝ | 0 < q.1.1 ∧ |q.1.2| < Real.pi / 2}.piecewise
          (fun q ↦ ghsBasePDFReal q.1.1 q.2 * (Real.cos q.1.2) ^ q.1.1 *
            Real.exp (q.1.2 * q.2)) (fun _ ↦ 0) := by
      ext ⟨⟨n, θ⟩, s⟩
      by_cases h : 0 < n ∧ |θ| < Real.pi / 2 <;> simp [Set.piecewise, ghsTiltedPDFReal, h]
    unfold ghsTiltedPDF
    rw [show (fun q : (ℝ × ℝ) × ℝ ↦ ENNReal.ofReal (ghsTiltedPDFReal q.1.1 q.1.2 q.2)) =
      ENNReal.ofReal ∘ (fun q : (ℝ × ℝ) × ℝ ↦ ghsTiltedPDFReal q.1.1 q.1.2 q.2) from rfl, heq]
    exact (Measurable.piecewise hset hbody measurable_const).ennreal_ofReal
  have heq : (fun p : ℝ × ℝ ↦ ghsTiltedMeasure p.1 p.2) =
      fun p : ℝ × ℝ ↦ volume.withDensity (ghsTiltedPDF p.1 p.2) :=
    funext fun p ↦ ghsTiltedMeasure_eq_withDensity p.1 p.2
  rw [heq]
  exact measurable_withDensity (μ := volume) hmeas_pdf

/-- Mean-slope GHS likelihood kernel `u ↦ ghsMeanMeasure n u = ghsTiltedMeasure n (arctan u)`. -/
def ghsLikelihoodKernel (n : ℝ) : Kernel ℝ ℝ where
  toFun u := ghsMeanMeasure n u
  measurable' := by
    unfold ghsMeanMeasure
    exact measurable_uncurry_ghsTiltedMeasure.comp
      (measurable_const.prodMk Real.continuous_arctan.measurable)

theorem ghsLikelihoodKernel_def (n : ℝ) :
    ghsLikelihoodKernel n =
      ⟨fun u ↦ ghsMeanMeasure n u,
        measurable_uncurry_ghsTiltedMeasure.comp
          (measurable_const.prodMk Real.continuous_arctan.measurable)⟩ :=
  rfl

@[simp, grind =]
theorem ghsLikelihoodKernel_apply (n u : ℝ) :
    ghsLikelihoodKernel n u = ghsTiltedMeasure n (Real.arctan u) :=
  rfl

/-- For `0 < n`, `ghsLikelihoodKernel n` is a Markov kernel on `ℝ`. -/
theorem isMarkovKernel_ghsLikelihoodKernel {n : ℝ} (hn : 0 < n) :
    IsMarkovKernel (ghsLikelihoodKernel n) where
  isProbabilityMeasure u := by
    rw [ghsLikelihoodKernel_apply]
    exact isProbabilityMeasure_ghsTiltedMeasure hn (abs_lt.mpr (Real.arctan_mem_Ioo u))

/-- Explicit algebraic formula for the `arctan`-parameterized GHS density (`0 < n`). -/
theorem ghsTiltedPDFReal_arctan {n : ℝ} (hn : 0 < n) (u s : ℝ) :
    ghsTiltedPDFReal n (Real.arctan u) s =
      ghsBasePDFReal n s * (1 + u ^ 2) ^ (-n / 2) * Real.exp (s * Real.arctan u) := by
  have hu : |Real.arctan u| < Real.pi / 2 := abs_lt.mpr (Real.arctan_mem_Ioo u)
  rw [ghsTiltedPDFReal_of_valid hn hu, Real.cos_arctan, one_div,
    Real.sqrt_eq_rpow, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
    ← Real.rpow_mul (by positivity), mul_comm (Real.arctan u) s]
  congr 3; ring

/-- Mean of `ghsMeanMeasure n u`: for `0 < n` and all `u ∈ ℝ`,
`∫ s, s ∂ghsMeanMeasure n u = n * u`. -/
@[simp]
theorem integral_id_ghsMeanMeasure {n : ℝ} (hn : 0 < n) (u : ℝ) :
    ∫ s : ℝ, s ∂ghsMeanMeasure n u = n * u := by
  rw [ghsMeanMeasure_def, integral_id_ghsTiltedMeasure hn (abs_lt.mpr (Real.arctan_mem_Ioo u)),
    Real.tan_arctan]

/-- Morris quadratic variance function of `ghsMeanMeasure n u`: for `0 < n` and all `u ∈ ℝ`,
`variance id (ghsMeanMeasure n u) = n * (1 + u ^ 2)`. -/
@[simp]
theorem variance_id_ghsMeanMeasure {n : ℝ} (hn : 0 < n) (u : ℝ) :
    variance id (ghsMeanMeasure n u) = n * (1 + u ^ 2) := by
  rw [ghsMeanMeasure_def,
    variance_id_ghsTiltedMeasure_eq_one_add_tan_sq hn (abs_lt.mpr (Real.arctan_mem_Ioo u)),
    Real.tan_arctan]

/-- Convolution closure of the tilted GHS family in the shape parameter: for `0 < n₁`, `0 < n₂`,
and `|θ| < π / 2`, `ghsTiltedMeasure n₁ θ ∗ ghsTiltedMeasure n₂ θ = ghsTiltedMeasure (n₁ + n₂) θ`.
-/
theorem ghsTiltedMeasure_conv_ghsTiltedMeasure {n₁ n₂ θ : ℝ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hθ : |θ| < Real.pi / 2) :
    ghsTiltedMeasure n₁ θ ∗ ghsTiltedMeasure n₂ θ = ghsTiltedMeasure (n₁ + n₂) θ := by
  have hn12 : 0 < n₁ + n₂ := add_pos hn₁ hn₂
  let _ := isProbabilityMeasure_ghsTiltedMeasure hn₁ hθ
  let _ := isProbabilityMeasure_ghsTiltedMeasure hn₂ hθ
  let _ := isProbabilityMeasure_ghsTiltedMeasure hn12 hθ
  set r : ℝ := (Real.pi / 2 - |θ|) / 2
  have hr : 0 < r := half_pos (sub_pos.mpr hθ)
  have hmgf : mgf id (ghsTiltedMeasure (n₁ + n₂) θ) =ᶠ[𝓝 0]
      mgf id (ghsTiltedMeasure n₁ θ ∗ ghsTiltedMeasure n₂ θ) := by
    rw [TauCeti.mgf_id_conv]
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with t ht
    have ht_abs : |t| < r := by simpa [Real.dist_eq] using ht
    have hθt : |θ + t| < Real.pi / 2 := by
      calc |θ + t| ≤ |θ| + |t| := abs_add_le θ t
        _ < |θ| + r := by linarith
        _ < Real.pi / 2 := by dsimp only [r]; linarith
    simp only [Pi.mul_apply]
    have hq_pos : 0 < Real.cos (θ + t) / Real.cos θ :=
      div_pos (Real.cos_pos_of_mem_Ioo (abs_lt.mp hθt)) (Real.cos_pos_of_mem_Ioo (abs_lt.mp hθ))
    rw [mgf_id_ghsTiltedMeasure hn12 hθ hθt, mgf_id_ghsTiltedMeasure hn₁ hθ hθt,
      mgf_id_ghsTiltedMeasure hn₂ hθ hθt, ← Real.rpow_add hq_pos]
    congr 1; ring
  refine (TauCeti.Measure.ext_of_mgf ?_ hmgf).symm
  have hsub : Ioo (-r) r ⊆ integrableExpSet id (ghsTiltedMeasure (n₁ + n₂) θ) := by
    intro t ht
    have hθt : |θ + t| < Real.pi / 2 := by
      have ht_abs : |t| < r := abs_lt.mpr ht
      calc |θ + t| ≤ |θ| + |t| := abs_add_le θ t
        _ < |θ| + r := by linarith
        _ < Real.pi / 2 := by dsimp only [r]; linarith
    rw [integrableExpSet, Set.mem_ofPred_eq]
    by_contra hnot
    have h0 := mgf_undef hnot
    rw [mgf_id_ghsTiltedMeasure hn12 hθ hθt] at h0
    have hq_pos : 0 < Real.cos (θ + t) / Real.cos θ :=
      div_pos (Real.cos_pos_of_mem_Ioo (abs_lt.mp hθt)) (Real.cos_pos_of_mem_Ioo (abs_lt.mp hθ))
    exact (Real.rpow_pos_of_pos hq_pos _).ne' h0
  exact mem_interior.mpr ⟨Ioo (-r) r, hsub, isOpen_Ioo, ⟨by linarith, by linarith⟩⟩

/-- Convolution closure of the symmetric base GHS family: for `0 < n₁` and `0 < n₂`,
`ghsBaseMeasure n₁ ∗ ghsBaseMeasure n₂ = ghsBaseMeasure (n₁ + n₂)`. -/
@[simp]
theorem ghsBaseMeasure_conv_ghsBaseMeasure {n₁ n₂ : ℝ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) :
    ghsBaseMeasure n₁ ∗ ghsBaseMeasure n₂ = ghsBaseMeasure (n₁ + n₂) := by
  simpa [ghsTiltedMeasure_zero] using
    ghsTiltedMeasure_conv_ghsTiltedMeasure hn₁ hn₂ (θ := 0) (by simp [Real.pi_pos])

end ProbabilityTheory
