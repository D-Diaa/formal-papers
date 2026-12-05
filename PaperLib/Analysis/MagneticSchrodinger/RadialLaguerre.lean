/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre
public import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.HilbertBasis
public import PaperLib.MeasureTheory.Integral.PolarL2

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Map
import TauCeti.MeasureTheory.Function.Lp.CastMeasure
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
import TauCeti.MeasureTheory.Function.WeightL2Isometry
import TauCeti.MeasureTheory.Integral.RpowLaplace
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Generalized Laguerre Radial Hilbert Basis and Sturm–Liouville ODE

Develops the radial generalized Laguerre eigenfunction basis on `L²((0, ∞), r dr)` and its
exact radial Sturm–Liouville eigenvalue equation for arbitrary positive scale `a > 0` and
angular-momentum index `μ > -1`:

1. **Radial Laguerre Hilbert basis**: for any `a > 0` and `μ > -1`, the unnormalized radial
   functions
   `radialLaguerreRaw a μ n r = r ^ μ * exp (-a * r ^ 2 / 2) * L_n^{(μ)}(a * r ^ 2)`, their
   `L²(radialMeasure)`-normalized counterparts `radialLaguerreFun a μ n r` (matching standard
   physics sign convention without `(-1)^n`), rescaling identities to unit scale `a = 1`, the
   unitary equivalence `radialToGammaL2Equiv`, and the complete orthonormal Hilbert basis
   `radialLaguerreHilbertBasis ha μ hμ` of `Lp ℂ 2 radialMeasure`.
2. **Exact radial Sturm–Liouville ODE and energy integration-by-parts**: derivation of the radial
   eigenvalue equation with potential `μ² / r² + a² r²` and eigenvalue `2 a (2 n + μ + 1)`
   from `Polynomial.genLaguerre_ode`, integration by parts against `C¹` compactly supported test
   functions on `(0, ∞)`, and radial weighted energy integrability bounds.
3. **Concrete witnesses**: explicit evaluations at unit scale `a = 1` (including odd `n = 1`) and
   quarter scale `a = 1 / 4`.

## Main declarations

* `PaperLib.Analysis.MagneticSchrodinger.radialLaguerreRaw`,
  `PaperLib.Analysis.MagneticSchrodinger.radialLaguerreNormConst`,
  `PaperLib.Analysis.MagneticSchrodinger.radialLaguerreFun`,
  `PaperLib.Analysis.MagneticSchrodinger.radialLaguerreFun_eq_unit_rescaled`,
  `PaperLib.Analysis.MagneticSchrodinger.radialToGammaL2Equiv`,
  `PaperLib.Analysis.MagneticSchrodinger.radialLaguerreHilbertBasis`,
  `PaperLib.Analysis.MagneticSchrodinger.coeFn_radialLaguerreHilbertBasis`,
  `PaperLib.Analysis.MagneticSchrodinger.integral_radialLaguerreFun_mul_mul_r`.
* `PaperLib.Analysis.MagneticSchrodinger.radialLaguerreRaw_ode`,
  `PaperLib.Analysis.MagneticSchrodinger.radialLaguerreFun_ode`,
  `PaperLib.Analysis.MagneticSchrodinger.radialLaguerreFun_energy_ibp`,
  `PaperLib.Analysis.MagneticSchrodinger.integrableOn_deriv_radialLaguerreFun_sq_mul_r`,
  `PaperLib.Analysis.MagneticSchrodinger.integrableOn_sq_mul_radialLaguerreFun_sq_mul_r`,
  `PaperLib.Analysis.MagneticSchrodinger.integrableOn_radialLaguerreFun_sq_div_r`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Polynomial
open PaperLib.MeasureTheory.Integral
open scoped ENNReal NNReal Topology InnerProductSpace

namespace PaperLib.Analysis.MagneticSchrodinger

/-! ### Section 1: Radial Laguerre Functions and Hilbert Basis of `L²(radialMeasure)` -/

section RadialLaguerreBasis

/-- Unnormalized radial Laguerre eigenfunction on `(0, ∞)` with positive scale `a > 0` and
angular momentum parameter `μ > -1`:
`radialLaguerreRaw a μ n r = r ^ μ * exp (-a * r ^ 2 / 2) * L_n^{(μ)}(a * r ^ 2)`. -/
def radialLaguerreRaw (a μ : ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  r ^ μ * Real.exp (-a * r ^ 2 / 2) * (Polynomial.genLaguerre ℝ μ n).eval (a * r ^ 2)

/-- Definitional expansion of `radialLaguerreRaw`. -/
theorem radialLaguerreRaw_def (a μ : ℝ) (n : ℕ) (r : ℝ) :
    radialLaguerreRaw a μ n r =
      r ^ μ * Real.exp (-a * r ^ 2 / 2) * (Polynomial.genLaguerre ℝ μ n).eval (a * r ^ 2) :=
  (rfl)

/-- Positive normalization constant for `radialLaguerreFun a μ n` so that
`∫ r in Ioi 0, radialLaguerreFun a μ n r ^ 2 * r = 1`. -/
def radialLaguerreNormConst (a μ : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (Real.Gamma (μ + 1) * Ring.choose ((n : ℝ) + μ) n / (2 * a ^ (μ + 1)))

/-- Definitional expansion of `radialLaguerreNormConst`. -/
theorem radialLaguerreNormConst_def (a μ : ℝ) (n : ℕ) :
    radialLaguerreNormConst a μ n =
      Real.sqrt (Real.Gamma (μ + 1) * Ring.choose ((n : ℝ) + μ) n / (2 * a ^ (μ + 1))) :=
  (rfl)

theorem radialLaguerreNormConst_pos {a μ : ℝ} (ha : 0 < a) (hμ : -1 < μ) (n : ℕ) :
    0 < radialLaguerreNormConst a μ n := by
  rw [radialLaguerreNormConst_def]
  have h1 : 0 < 2 * a ^ (μ + 1) := mul_pos two_pos (Real.rpow_pos_of_pos ha _)
  have h2 : 0 < Real.Gamma (μ + 1) := Real.Gamma_pos_of_pos (by linarith)
  have h3 : 0 < Ring.choose ((n : ℝ) + μ) n := by
    have h := Polynomial.ring_choose_add_sub_one_pos (r := μ + 1) (by linarith) n
    rwa [show (n : ℝ) + (μ + 1) - 1 = (n : ℝ) + μ by ring] at h
  exact Real.sqrt_pos.mpr (div_pos (mul_pos h2 h3) h1)

/-- `L²(radialMeasure)`-normalized radial Laguerre eigenfunction:
`radialLaguerreFun a μ n r = (radialLaguerreNormConst a μ n)⁻¹ * radialLaguerreRaw a μ n r`. -/
def radialLaguerreFun (a μ : ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  (radialLaguerreNormConst a μ n)⁻¹ * radialLaguerreRaw a μ n r

/-- Definitional expansion of `radialLaguerreFun`. -/
theorem radialLaguerreFun_def (a μ : ℝ) (n : ℕ) (r : ℝ) :
    radialLaguerreFun a μ n r =
      (radialLaguerreNormConst a μ n)⁻¹ * radialLaguerreRaw a μ n r :=
  (rfl)

/-- Rescaling identity relating `radialLaguerreRaw a μ n` to the unit-scale (`a = 1`)
function for `0 < a` and `0 ≤ r`. -/
theorem radialLaguerreRaw_eq_unit_rescaled {a : ℝ} (ha : 0 < a) (μ : ℝ) (n : ℕ) {r : ℝ}
    (hr : 0 ≤ r) :
    radialLaguerreRaw a μ n r = a ^ (-μ / 2) * radialLaguerreRaw 1 μ n (Real.sqrt a * r) := by
  rw [radialLaguerreRaw_def, radialLaguerreRaw_def]
  have hsq : (Real.sqrt a * r) ^ 2 = a * r ^ 2 := by rw [mul_pow, Real.sq_sqrt ha.le]
  have hpow : a ^ (-μ / 2) * (Real.sqrt a * r) ^ μ = r ^ μ := by
    rw [Real.mul_rpow (Real.sqrt_nonneg a) hr, Real.sqrt_eq_rpow,
      ← Real.rpow_mul ha.le, ← mul_assoc, ← Real.rpow_add ha,
      show -μ / 2 + 1 / 2 * μ = 0 by ring, Real.rpow_zero, one_mul]
  rw [hsq, one_mul, show -(1 : ℝ) * (a * r ^ 2) / 2 = -a * r ^ 2 / 2 by ring, ← hpow]
  ring

/-- Rescaling identity for `radialLaguerreNormConst a μ n` relative to unit scale `a = 1`. -/
theorem radialLaguerreNormConst_eq_unit_rescaled {a : ℝ} (ha : 0 < a) {μ : ℝ} (hμ : -1 < μ)
    (n : ℕ) :
    radialLaguerreNormConst a μ n = a ^ (-(μ + 1) / 2) * radialLaguerreNormConst 1 μ n := by
  rw [radialLaguerreNormConst_def, radialLaguerreNormConst_def, Real.one_rpow, mul_one]
  have hΓ : 0 ≤ Real.Gamma (μ + 1) := (Real.Gamma_pos_of_pos (by linarith)).le
  have hch : 0 ≤ Ring.choose ((n : ℝ) + μ) n := by
    have h := Polynomial.ring_choose_add_sub_one_pos (r := μ + 1) (by linarith) n
    rw [show (n : ℝ) + (μ + 1) - 1 = (n : ℝ) + μ by ring] at h
    exact h.le
  have hsq : Real.sqrt (a ^ (-(μ + 1))) = a ^ (-(μ + 1) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ha.le (-(μ + 1)) (1 / 2 : ℝ)]
    congr 1; ring
  rw [← hsq, ← Real.sqrt_mul (Real.rpow_nonneg ha.le _)]
  congr 1
  rw [Real.rpow_neg ha.le]
  field_simp

/-- Rescaling identity relating `radialLaguerreFun a μ n` to the unit-scale (`a = 1`)
normalized eigenfunction for `0 < a` and `0 ≤ r`. -/
theorem radialLaguerreFun_eq_unit_rescaled {a : ℝ} (ha : 0 < a) {μ : ℝ} (hμ : -1 < μ) (n : ℕ)
    {r : ℝ} (hr : 0 ≤ r) :
    radialLaguerreFun a μ n r = Real.sqrt a * radialLaguerreFun 1 μ n (Real.sqrt a * r) := by
  rw [radialLaguerreFun_def, radialLaguerreFun_def, radialLaguerreRaw_eq_unit_rescaled ha μ n hr,
    radialLaguerreNormConst_eq_unit_rescaled ha hμ n, mul_inv]
  have hpow : (a ^ (-(μ + 1) / 2))⁻¹ * a ^ (-μ / 2) = Real.sqrt a := by
    rw [← Real.rpow_neg ha.le, ← Real.rpow_add ha,
      show -(-(μ + 1) / 2) + -μ / 2 = 1 / 2 by ring, Real.sqrt_eq_rpow]
  calc (a ^ (-(μ + 1) / 2))⁻¹ * (radialLaguerreNormConst 1 μ n)⁻¹ *
        (a ^ (-μ / 2) * radialLaguerreRaw 1 μ n (Real.sqrt a * r))
      = ((a ^ (-(μ + 1) / 2))⁻¹ * a ^ (-μ / 2)) *
          ((radialLaguerreNormConst 1 μ n)⁻¹ * radialLaguerreRaw 1 μ n (Real.sqrt a * r)) := by
        ring
    _ = Real.sqrt a *
          ((radialLaguerreNormConst 1 μ n)⁻¹ * radialLaguerreRaw 1 μ n (Real.sqrt a * r)) := by
        rw [hpow]

private def radialToX (a r : ℝ) : ℝ := a * r ^ 2

private def xToRadial (a x : ℝ) : ℝ := Real.sqrt (x / a)

private lemma measurable_radialToX (a : ℝ) : Measurable (radialToX a) := by
  unfold radialToX; fun_prop

private lemma measurable_xToRadial (a : ℝ) : Measurable (xToRadial a) := by
  unfold xToRadial; fun_prop

private lemma radialToX_xToRadial {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    radialToX a (xToRadial a x) = x := by
  unfold radialToX xToRadial
  rw [Real.sq_sqrt (div_nonneg hx ha.le)]
  field_simp [ha.ne']

private lemma xToRadial_radialToX {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) :
    xToRadial a (radialToX a r) = r := by
  unfold radialToX xToRadial
  rw [show a * r ^ 2 / a = r ^ 2 by field_simp [ha.ne'], Real.sqrt_sq hr]

private lemma hasDerivAt_radialToX (a r : ℝ) : HasDerivAt (radialToX a) (2 * a * r) r := by
  unfold radialToX
  exact ((hasDerivAt_pow 2 r).const_mul a).congr_deriv (by ring)

private lemma radialToX_injOn {a : ℝ} (ha : 0 < a) :
    Set.InjOn (radialToX a) (Set.Ioi (0 : ℝ)) := fun _ hr₁ _ hr₂ h ↦ by
  rw [← xToRadial_radialToX ha hr₁.out.le, h, xToRadial_radialToX ha hr₂.out.le]

private lemma image_radialToX_Ioi {a : ℝ} (ha : 0 < a) :
    radialToX a '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
  ext x
  constructor
  · rintro ⟨r, hr, rfl⟩
    have hrpos : 0 < r := hr
    change 0 < a * r ^ 2
    positivity
  · intro hx
    have hxpos : 0 < x := hx
    exact ⟨xToRadial a x, by change 0 < Real.sqrt (x / a); positivity,
      radialToX_xToRadial ha hxpos.le⟩

private lemma measurePreserving_radialToX_smul {a : ℝ} (ha : 0 < a) :
    MeasurePreserving (radialToX a) radialMeasure
      (ENNReal.ofReal (2 * a)⁻¹ • (volume.restrict (Set.Ioi (0 : ℝ)))) := by
  refine ⟨measurable_radialToX a, ?_⟩
  ext s hs
  rw [Measure.map_apply (measurable_radialToX a) hs, radialMeasure_def,
    withDensity_apply _ (measurable_radialToX a hs),
    smul_apply, smul_eq_mul, Measure.restrict_apply hs]
  have h1 : ∫⁻ r in radialToX a ⁻¹' s, ENNReal.ofReal r ∂(volume.restrict (Set.Ioi (0 : ℝ))) =
      ∫⁻ r in Set.Ioi (0 : ℝ),
        ENNReal.ofReal |2 * a * r| *
          (ENNReal.ofReal (2 * a)⁻¹ * s.indicator 1 (radialToX a r)) := by
    rw [← lintegral_indicator (measurable_radialToX a hs)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    rw [abs_of_pos (mul_pos (mul_pos two_pos ha) hr.out)]
    have h2r : ENNReal.ofReal r = ENNReal.ofReal (2 * a * r) * ENNReal.ofReal (2 * a)⁻¹ := by
      rw [← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg two_pos.le ha.le) hr.out.le)]
      congr 1; field_simp [ha.ne']
    by_cases hrs : radialToX a r ∈ s
    · rw [Set.indicator_of_mem (Set.mem_preimage.mpr hrs), Set.indicator_of_mem hrs,
        Pi.one_apply, mul_one, h2r]
    · rw [Set.indicator_of_notMem (show r ∉ radialToX a ⁻¹' s from hrs),
        Set.indicator_of_notMem hrs, mul_zero, mul_zero]
  rw [h1]
  have hchg := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
    (f := radialToX a) (f' := fun r ↦ 2 * a * r)
    (fun r _ ↦ (hasDerivAt_radialToX a r).hasDerivWithinAt) (radialToX_injOn ha)
    (fun x ↦ ENNReal.ofReal (2 * a)⁻¹ * s.indicator 1 x)
  rw [image_radialToX_Ioi ha] at hchg
  have hms : Measurable (s.indicator (1 : ℝ → ℝ≥0∞)) := measurable_const.indicator hs
  rw [← hchg, lintegral_const_mul _ hms, lintegral_indicator hs]
  simp [Measure.restrict_apply hs]

private def gammaRadialWeight (a μ x : ℝ) : ℝ :=
  (2 * a)⁻¹ * Real.Gamma (μ + 1) * x ^ (-μ) * Real.exp x

private lemma measurable_gammaRadialWeight (a μ : ℝ) : Measurable (gammaRadialWeight a μ) := by
  unfold gammaRadialWeight; fun_prop

private lemma ae_gammaRadialWeight_pos {a μ : ℝ} (ha : 0 < a) (hμ : -1 < μ) :
    ∀ᵐ x ∂gammaMeasure (μ + 1) 1, 0 < gammaRadialWeight a μ x := by
  filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure (μ + 1) 1] with x hx
  unfold gammaRadialWeight
  have hΓ : 0 < Real.Gamma (μ + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hrp : 0 < x ^ (-μ) := Real.rpow_pos_of_pos hx (-μ)
  have hexp : 0 < Real.exp x := Real.exp_pos x
  positivity

private lemma inv_two_mul_smul_restrict_Ioi_eq_withDensity_gamma {a : ℝ} (_ha : 0 < a) (μ : ℝ)
    (hμ : -1 < μ) :
    ENNReal.ofReal (2 * a)⁻¹ • (volume.restrict (Set.Ioi (0 : ℝ))) =
      (gammaMeasure (μ + 1) 1).withDensity
        (fun x ↦ ENNReal.ofReal (gammaRadialWeight a μ x)) := by
  rw [TauCeti.Probability.gammaMeasure_eq_withDensity_restrict_Ioi (μ + 1) 1,
    ← withDensity_mul₀ (TauCeti.Probability.measurable_gammaPDF (μ + 1) 1).aemeasurable
      ((measurable_gammaRadialWeight a μ).ennreal_ofReal).aemeasurable, ← withDensity_const]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  change ENNReal.ofReal (2 * a)⁻¹ =
    gammaPDF (μ + 1) 1 x * ENNReal.ofReal (gammaRadialWeight a μ x)
  have hpdf : gammaPDF (μ + 1) 1 x =
      ENNReal.ofReal ((Real.Gamma (μ + 1))⁻¹ * x ^ μ * Real.exp (-x)) := by
    rw [gammaPDF_eq]
    change ENNReal.ofReal (gammaPDFReal (μ + 1) 1 x) = _
    rw [TauCeti.Probability.gammaPDFReal_of_nonneg hx.out.le]
    simp only [Real.one_rpow, one_div, add_sub_cancel_right, one_mul]
  rw [hpdf, ← ENNReal.ofReal_mul (by
    have hΓ : 0 < Real.Gamma (μ + 1) := Real.Gamma_pos_of_pos (by linarith)
    have hrp : 0 < x ^ μ := Real.rpow_pos_of_pos hx.out μ
    have hexp : 0 < Real.exp (-x) := Real.exp_pos (-x)
    positivity)]
  have hΓ : Real.Gamma (μ + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hprod : (Real.Gamma (μ + 1))⁻¹ * x ^ μ * Real.exp (-x) * gammaRadialWeight a μ x =
      (2 * a)⁻¹ := by
    unfold gammaRadialWeight
    have hpow : x ^ μ * x ^ (-μ) = 1 := by
      rw [← Real.rpow_add hx.out, add_neg_cancel, Real.rpow_zero]
    have hexp : Real.exp (-x) * Real.exp x = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc (Real.Gamma (μ + 1))⁻¹ * x ^ μ * Real.exp (-x) *
          ((2 * a)⁻¹ * Real.Gamma (μ + 1) * x ^ (-μ) * Real.exp x)
        = (2 * a)⁻¹ * ((Real.Gamma (μ + 1))⁻¹ * Real.Gamma (μ + 1)) *
            (x ^ μ * x ^ (-μ)) * (Real.exp (-x) * Real.exp x) := by ring
      _ = (2 * a)⁻¹ := by rw [inv_mul_cancel₀ hΓ, hpow, hexp]; ring
  rw [hprod]

private lemma measurePreserving_xToRadial_smul {a : ℝ} (ha : 0 < a) :
    MeasurePreserving (xToRadial a)
      (ENNReal.ofReal (2 * a)⁻¹ • (volume.restrict (Set.Ioi (0 : ℝ))))
      radialMeasure := by
  refine ⟨measurable_xToRadial a, ?_⟩
  rw [← (measurePreserving_radialToX_smul ha).map_eq,
    Measure.map_map (measurable_xToRadial a) (measurable_radialToX a)]
  have hae : xToRadial a ∘ radialToX a =ᵐ[radialMeasure] id := by
    filter_upwards [ae_pos_radialMeasure] with r hr
    exact xToRadial_radialToX ha hr.le
  rw [Measure.map_congr hae, Measure.map_id]

private lemma radialToX_comp_xToRadial_ae {a : ℝ} (ha : 0 < a) :
    radialToX a ∘ xToRadial a =ᵐ[ENNReal.ofReal (2 * a)⁻¹ • (volume.restrict (Set.Ioi (0 : ℝ)))]
      id := by
  have hae : ∀ᵐ x ∂(ENNReal.ofReal (2 * a)⁻¹ • (volume.restrict (Set.Ioi (0 : ℝ)))), 0 < x := by
    have h0 : (volume.restrict (Set.Ioi (0 : ℝ))) {x : ℝ | ¬0 < x} = 0 :=
      ae_iff.mp (ae_restrict_mem measurableSet_Ioi)
    rw [ae_iff, smul_apply, smul_eq_mul, h0, mul_zero]
  filter_upwards [hae] with x hx
  exact radialToX_xToRadial ha hx.le

private def radialToScaledLebesgueEquiv {a : ℝ} (ha : 0 < a) :
    Lp ℂ 2 (ENNReal.ofReal (2 * a)⁻¹ • (volume.restrict (Set.Ioi (0 : ℝ)))) ≃ₗᵢ[ℂ]
      Lp ℂ 2 radialMeasure :=
  Lp.compMeasurePreservingₗᵢEquiv ℂ (measurePreserving_radialToX_smul ha)
    (measurePreserving_xToRadial_smul ha) (radialToX_comp_xToRadial_ae ha)

/-- **Unitary equivalence between `L²(radialMeasure)` and `L²(gammaMeasure (μ + 1) 1)`** for any
scale `a > 0` and index `μ > -1` via `x = a * r²`:
`(radialToGammaL2Equiv ha μ hμ f) x = √((2a)⁻¹ * Γ(μ + 1) * x ^ (-μ) * exp x) * f (√(x / a))`. -/
def radialToGammaL2Equiv {a : ℝ} (ha : 0 < a) (μ : ℝ) (hμ : -1 < μ) :
    Lp ℂ 2 radialMeasure ≃ₗᵢ[ℂ] Lp ℂ 2 (gammaMeasure (μ + 1) 1) :=
  (radialToScaledLebesgueEquiv ha).symm.trans
    ((TauCeti.castLpₗᵢ (𝕜 := ℂ) (inv_two_mul_smul_restrict_Ioi_eq_withDensity_gamma ha μ hμ)).trans
      (TauCeti.weightL2Isometry ℂ (gammaMeasure (μ + 1) 1) (gammaRadialWeight a μ)
        (ae_gammaRadialWeight_pos ha hμ) (measurable_gammaRadialWeight a μ).aemeasurable))

/-- Pointwise a.e. characterization of `radialToGammaL2Equiv`. -/
theorem coeFn_radialToGammaL2Equiv {a : ℝ} (ha : 0 < a) (μ : ℝ) (hμ : -1 < μ)
    (f : Lp ℂ 2 radialMeasure) :
    ⇑(radialToGammaL2Equiv ha μ hμ f) =ᵐ[gammaMeasure (μ + 1) 1]
      fun x ↦ (Real.sqrt ((2 * a)⁻¹ * Real.Gamma (μ + 1) * x ^ (-μ) * Real.exp x) : ℂ) *
        f (Real.sqrt (x / a)) := by
  have h1 := TauCeti.coeFn_weightL2Isometry ℂ (gammaMeasure (μ + 1) 1) (gammaRadialWeight a μ)
    (ae_gammaRadialWeight_pos ha hμ) (measurable_gammaRadialWeight a μ).aemeasurable
    (TauCeti.castLpₗᵢ (𝕜 := ℂ) (inv_two_mul_smul_restrict_Ioi_eq_withDensity_gamma ha μ hμ)
      ((radialToScaledLebesgueEquiv ha).symm f))
  have h2 := Lp.coeFn_compMeasurePreservingₗᵢEquiv_symm ℂ (measurePreserving_radialToX_smul ha)
    (measurePreserving_xToRadial_smul ha) (radialToX_comp_xToRadial_ae ha) f
  have h3 : ⇑(TauCeti.castLpₗᵢ (𝕜 := ℂ)
      (inv_two_mul_smul_restrict_Ioi_eq_withDensity_gamma ha μ hμ)
      ((radialToScaledLebesgueEquiv ha).symm f)) =ᵐ[gammaMeasure (μ + 1) 1] ⇑f ∘ xToRadial a := by
    have hac : (gammaMeasure (μ + 1) 1) ≪
        (gammaMeasure (μ + 1) 1).withDensity
          (fun x ↦ ENNReal.ofReal (gammaRadialWeight a μ x)) :=
      MeasureTheory.absolutelyContinuous_withDensity_ofReal
        (measurable_gammaRadialWeight a μ).aemeasurable (ae_gammaRadialWeight_pos ha hμ)
    rw [← inv_two_mul_smul_restrict_Ioi_eq_withDensity_gamma ha μ hμ] at hac
    filter_upwards [hac.ae_le h2] with x hx
    rw [TauCeti.coeFn_castLpₗᵢ]; exact hx
  filter_upwards [h1, h3] with x hx1 hx3
  rw [radialToGammaL2Equiv, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply, hx1,
    hx3]
  simp only [Complex.real_smul, Function.comp_apply, xToRadial, gammaRadialWeight]

/-- Pointwise a.e. characterization of `(radialToGammaL2Equiv ha μ hμ).symm`:
`((radialToGammaL2Equiv ha μ hμ).symm g) r =`
`(√(Γ(μ + 1) / (2 * a^(μ + 1))))⁻¹ * r^μ * exp(-a * r² / 2) * g (a * r²)`. -/
theorem coeFn_radialToGammaL2Equiv_symm {a : ℝ} (ha : 0 < a) (μ : ℝ) (hμ : -1 < μ)
    (g : Lp ℂ 2 (gammaMeasure (μ + 1) 1)) :
    ⇑((radialToGammaL2Equiv ha μ hμ).symm g) =ᵐ[radialMeasure]
      fun r ↦ (((Real.sqrt (Real.Gamma (μ + 1) / (2 * a ^ (μ + 1))))⁻¹ *
          r ^ μ * Real.exp (-a * r ^ 2 / 2) : ℝ) : ℂ) * g (a * r ^ 2) := by
  let wEquiv := TauCeti.weightL2Isometry (E := ℂ) ℂ (gammaMeasure (μ + 1) 1)
    (gammaRadialWeight a μ) (ae_gammaRadialWeight_pos ha hμ)
    (measurable_gammaRadialWeight a μ).aemeasurable
  let cEquiv := TauCeti.castLpₗᵢ (𝕜 := ℂ) (E := ℂ) (p := 2)
    (inv_two_mul_smul_restrict_Ioi_eq_withDensity_gamma ha μ hμ)
  have hw := TauCeti.coeFn_weightL2Isometry_symm ℂ (gammaMeasure (μ + 1) 1)
    (gammaRadialWeight a μ) (ae_gammaRadialWeight_pos ha hμ)
    (measurable_gammaRadialWeight a μ).aemeasurable g
  have hpull : ⇑(radialToScaledLebesgueEquiv ha (cEquiv.symm (wEquiv.symm g))) =ᵐ[radialMeasure]
      ⇑(cEquiv.symm (wEquiv.symm g)) ∘ radialToX a :=
    Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ (measurePreserving_radialToX_smul ha)
      (measurePreserving_xToRadial_smul ha) (radialToX_comp_xToRadial_ae ha)
      (cEquiv.symm (wEquiv.symm g))
  have hac_rad : (ENNReal.ofReal (2 * a)⁻¹ • (volume.restrict (Set.Ioi (0 : ℝ)))) ≪
      gammaMeasure (μ + 1) 1 := by
    rw [inv_two_mul_smul_restrict_Ioi_eq_withDensity_gamma ha μ hμ]
    exact withDensity_absolutelyContinuous _ _
  have hw_scaled : ⇑(cEquiv.symm (wEquiv.symm g)) =ᵐ[ENNReal.ofReal (2 * a)⁻¹ •
      (volume.restrict (Set.Ioi (0 : ℝ)))]
      fun x ↦ (Real.sqrt (gammaRadialWeight a μ x))⁻¹ • g x := by
    filter_upwards [hac_rad.ae_le hw] with x hx
    simp only [cEquiv, TauCeti.castLpₗᵢ_symm, TauCeti.coeFn_castLpₗᵢ]; exact hx
  have hqmp := (measurePreserving_radialToX_smul ha).quasiMeasurePreserving.ae_eq_comp hw_scaled
  have hsymm : (radialToGammaL2Equiv ha μ hμ).symm g =
      radialToScaledLebesgueEquiv ha (cEquiv.symm (wEquiv.symm g)) := by
    rw [radialToGammaL2Equiv, LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.symm_trans,
      LinearIsometryEquiv.symm_symm, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.trans_apply]
  filter_upwards [hpull, hqmp, ae_pos_radialMeasure] with r hr1 hr2 hrpos
  rw [hsymm, hr1]
  simp only [Function.comp_apply] at hr2 ⊢
  rw [hr2]
  simp only [Complex.real_smul, radialToX, gammaRadialWeight]
  congr 1
  norm_cast
  have hΓ : 0 < Real.Gamma (μ + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hsqrt_eq : Real.sqrt ((2 * a)⁻¹ * Real.Gamma (μ + 1) * (a * r ^ 2) ^ (-μ) *
      Real.exp (a * r ^ 2)) =
      Real.sqrt (Real.Gamma (μ + 1) / (2 * a ^ (μ + 1))) * (r ^ μ)⁻¹ *
        Real.exp (a * r ^ 2 / 2) := by
    have hpow_r : (a * r ^ 2) ^ (-μ) = a ^ (-μ) * ((r ^ μ) ^ 2)⁻¹ := by
      rw [Real.mul_rpow ha.le (sq_nonneg r), show r ^ 2 = r ^ (2 : ℝ) by norm_cast,
        ← Real.rpow_mul hrpos.le, show (2 : ℝ) * -μ = -(2 * μ) by ring,
        Real.rpow_neg hrpos.le, show (2 : ℝ) * μ = μ * 2 by ring,
        Real.rpow_mul hrpos.le, Real.rpow_two]
    have h2pow : (2 * a)⁻¹ * Real.Gamma (μ + 1) * (a ^ (-μ) * ((r ^ μ) ^ 2)⁻¹) =
        (Real.Gamma (μ + 1) / (2 * a ^ (μ + 1))) * ((r ^ μ) ^ 2)⁻¹ := by
      rw [Real.rpow_add ha, Real.rpow_one, Real.rpow_neg ha.le]
      field_simp [ha.ne']
    have hexp_sq : Real.exp (a * r ^ 2) = Real.exp (a * r ^ 2 / 2) ^ 2 := by
      have h : Real.exp (a * r ^ 2 / 2) ^ 2 = Real.exp (a * r ^ 2 / 2 + a * r ^ 2 / 2) := by
        rw [pow_two, Real.exp_add]
      rw [h]; congr 1; ring
    rw [hpow_r, h2pow, hexp_sq, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_inv, Real.sqrt_sq (Real.rpow_pos_of_pos hrpos μ).le,
      Real.sqrt_sq (Real.exp_pos _).le]
  rw [hsqrt_eq, mul_inv, mul_inv, inv_inv, ← Real.exp_neg, show -(a * r ^ 2 / 2) = -a * r ^ 2 / 2
    by ring]

private lemma orthonormal_negOnePowBasis {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (b : HilbertBasis ℕ ℂ H) :
    Orthonormal ℂ (fun n : ℕ ↦ ((-1 : ℂ) ^ n) • b n) := by
  rw [orthonormal_iff_ite]
  intro k n
  rw [inner_smul_left, inner_smul_right]
  by_cases h : k = n
  · subst h
    have hinner : ⟪b k, b k⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 k]; norm_num
    rw [ite_eq_left rfl, hinner, mul_one,
      show (starRingEnd ℂ) ((-1 : ℂ) ^ k) = (-1 : ℂ) ^ k by
        simp [map_pow],
      ← pow_add, show k + k = 2 * k by ring, pow_mul]
    norm_num
  · rw [ite_eq_right h, b.orthonormal.2 h, mul_zero, mul_zero]

private lemma orthogonal_negOnePowBasis_eq_bot {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (b : HilbertBasis ℕ ℂ H) :
    (Submodule.span ℂ (Set.range fun n : ℕ ↦ ((-1 : ℂ) ^ n) • b n))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  rw [Submodule.mem_orthogonal] at hx
  apply b.repr.injective
  ext n
  rw [b.repr_apply_apply, map_zero]
  have hbn : b n = ((-1 : ℂ) ^ n) • (((-1 : ℂ) ^ n) • b n) := by
    rw [smul_smul, ← pow_add, show n + n = 2 * n by ring, pow_mul, neg_one_sq, one_pow, one_smul]
  rw [hbn, inner_smul_left, hx _ (Submodule.subset_span ⟨n, rfl⟩), mul_zero]
  simp

private def negOnePowBasis {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (b : HilbertBasis ℕ ℂ H) : HilbertBasis ℕ ℂ H :=
  HilbertBasis.mkOfOrthogonalEqBot
    (orthonormal_negOnePowBasis b)
    (orthogonal_negOnePowBasis_eq_bot b)

private lemma coe_negOnePowBasis {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (b : HilbertBasis ℕ ℂ H) (n : ℕ) :
    negOnePowBasis b n = ((-1 : ℂ) ^ n) • b n :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot
    (orthonormal_negOnePowBasis b) (orthogonal_negOnePowBasis_eq_bot b)) n

/-- **Radial Laguerre Hilbert basis of `Lp ℂ 2 radialMeasure`** for any `a > 0` and `μ > -1`,
obtained by transporting `Polynomial.laguerreHilbertBasis ℂ (r := μ + 1) (rate := 1)` across
`(radialToGammaL2Equiv ha μ hμ).symm` and normalizing the sign to match `radialLaguerreFun`. -/
def radialLaguerreHilbertBasis {a : ℝ} (ha : 0 < a) (μ : ℝ) (hμ : -1 < μ) :
    HilbertBasis ℕ ℂ (Lp ℂ 2 radialMeasure) :=
  negOnePowBasis
    ((Polynomial.laguerreHilbertBasis ℂ (r := μ + 1) (rate := 1) (by linarith) one_pos).mapₗᵢ
      (radialToGammaL2Equiv ha μ hμ).symm)

/-- **Element-level characterization of `radialLaguerreHilbertBasis`**: the `n`-th basis vector is
represented a.e. under `radialMeasure` by `r ↦ (radialLaguerreFun a μ n r : ℂ)`. -/
theorem coeFn_radialLaguerreHilbertBasis {a : ℝ} (ha : 0 < a) (μ : ℝ) (hμ : -1 < μ) (n : ℕ) :
    ⇑(radialLaguerreHilbertBasis ha μ hμ n) =ᵐ[radialMeasure]
      fun r ↦ (radialLaguerreFun a μ n r : ℂ) := by
  have hcoe : radialLaguerreHilbertBasis ha μ hμ n =
      ((-1 : ℂ) ^ n) • ((radialToGammaL2Equiv ha μ hμ).symm
        (Polynomial.laguerreHilbertBasis ℂ (r := μ + 1) (rate := 1) (by linarith) one_pos n)) := by
    rw [radialLaguerreHilbertBasis, coe_negOnePowBasis, HilbertBasis.mapₗᵢ_apply]
  rw [hcoe]
  have hsmul := Lp.coeFn_smul ((-1 : ℂ) ^ n) ((radialToGammaL2Equiv ha μ hμ).symm
    (Polynomial.laguerreHilbertBasis ℂ (r := μ + 1) (rate := 1) (by linarith) one_pos n))
  have hsymm := coeFn_radialToGammaL2Equiv_symm ha μ hμ
    (Polynomial.laguerreHilbertBasis ℂ (r := μ + 1) (rate := 1) (by linarith) one_pos n)
  have hlag := Polynomial.coeFn_laguerreHilbertBasis ℂ (r := μ + 1) (rate := 1)
    (by linarith) one_pos n
  have hac_rad : (ENNReal.ofReal (2 * a)⁻¹ • (volume.restrict (Set.Ioi (0 : ℝ)))) ≪
      gammaMeasure (μ + 1) 1 := by
    rw [inv_two_mul_smul_restrict_Ioi_eq_withDensity_gamma ha μ hμ]
    exact withDensity_absolutelyContinuous _ _
  have hcomp := (measurePreserving_radialToX_smul ha).quasiMeasurePreserving.ae_eq_comp
    (hac_rad.ae_le hlag)
  filter_upwards [hsmul, hsymm, hcomp, ae_pos_radialMeasure] with r hrs hr1 hr2 _
  rw [hrs, Pi.smul_apply, smul_eq_mul, hr1]
  simp only [Function.comp_apply, radialToX] at hr2
  rw [hr2]
  simp only [Complex.coe_algebraMap, Polynomial.orthonormalLaguerrePoly_def,
    eval_mul, eval_C, eval_comp, eval_X, one_mul, add_sub_cancel_right]
  rw [radialLaguerreFun_def, radialLaguerreRaw_def, radialLaguerreNormConst_def]
  have hΓ : 0 < Real.Gamma (μ + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hch : 0 < Ring.choose ((n : ℝ) + μ) n := by
    have h := Polynomial.ring_choose_add_sub_one_pos (r := μ + 1) (by linarith) n
    rwa [show (n : ℝ) + (μ + 1) - 1 = (n : ℝ) + μ by ring] at h
  have hpow_neg1 : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
    rw [← pow_add, show n + n = 2 * n by ring, pow_mul, neg_one_sq, one_pow]
  have hsqrt :
      Real.sqrt (Real.Gamma (μ + 1) * Ring.choose ((n : ℝ) + μ) n / (2 * a ^ (μ + 1))) =
        Real.sqrt (Real.Gamma (μ + 1) / (2 * a ^ (μ + 1))) *
          Real.sqrt (Ring.choose ((n : ℝ) + μ) n) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1; ring
  have hreal : (-1 : ℝ) ^ n * (((Real.sqrt (Real.Gamma (μ + 1) / (2 * a ^ (μ + 1))))⁻¹ *
        r ^ μ * Real.exp (-a * r ^ 2 / 2)) *
      ((-1 : ℝ) ^ n / Real.sqrt (Ring.choose ((n : ℝ) + (μ + 1) - 1) n) *
        (Polynomial.genLaguerre ℝ μ n).eval (a * r ^ 2))) =
      (Real.sqrt (Real.Gamma (μ + 1) * Ring.choose ((n : ℝ) + μ) n / (2 * a ^ (μ + 1))))⁻¹ *
        (r ^ μ * Real.exp (-a * r ^ 2 / 2) * (Polynomial.genLaguerre ℝ μ n).eval (a * r ^ 2)) := by
    rw [hsqrt, show (n : ℝ) + (μ + 1) - 1 = (n : ℝ) + μ by ring]
    have hsqrt_ne1 : Real.sqrt (Real.Gamma (μ + 1) / (2 * a ^ (μ + 1))) ≠ 0 :=
      (Real.sqrt_pos.mpr (div_pos hΓ (mul_pos two_pos (Real.rpow_pos_of_pos ha _)))).ne'
    have hsqrt_ne2 : Real.sqrt (Ring.choose ((n : ℝ) + μ) n) ≠ 0 :=
      (Real.sqrt_pos.mpr hch).ne'
    have hmul : (-1 : ℝ) ^ n * (((Real.sqrt (Real.Gamma (μ + 1) / (2 * a ^ (μ + 1))))⁻¹ *
        r ^ μ * Real.exp (-a * r ^ 2 / 2)) *
      ((-1 : ℝ) ^ n / Real.sqrt (Ring.choose ((n : ℝ) + μ) n) *
        (Polynomial.genLaguerre ℝ μ n).eval (a * r ^ 2))) =
      ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) *
        (((Real.sqrt (Real.Gamma (μ + 1) / (2 * a ^ (μ + 1))))⁻¹ *
          (Real.sqrt (Ring.choose ((n : ℝ) + μ) n))⁻¹) *
          (r ^ μ * Real.exp (-a * r ^ 2 / 2) *
            (Polynomial.genLaguerre ℝ μ n).eval (a * r ^ 2))) := by ring
    rw [hmul, hpow_neg1, one_mul]
    field_simp [hsqrt_ne1, hsqrt_ne2]
  have hcast : (-1 : ℂ) ^ n = (((-1 : ℝ) ^ n : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  exact congrArg Complex.ofReal hreal

/-- Each `radialLaguerreFun a μ n` belongs to `Lp ℂ 2 radialMeasure` for `0 < a` and `-1 < μ`. -/
theorem memLp_radialLaguerreFun {a μ : ℝ} (ha : 0 < a) (hμ : -1 < μ) (n : ℕ) :
    MemLp (fun r ↦ (radialLaguerreFun a μ n r : ℂ)) 2 radialMeasure :=
  (Lp.memLp (radialLaguerreHilbertBasis ha μ hμ n)).ae_eq
    (coeFn_radialLaguerreHilbertBasis ha μ hμ n)

/-- **Exact `L²(radialMeasure)` orthonormality** of `radialLaguerreFun a μ` for `0 < a` and
`-1 < μ`:
`∫ r in Ioi 0, radialLaguerreFun a μ k r * radialLaguerreFun a μ n r * r =`
`if k = n then 1 else 0`. -/
theorem integral_radialLaguerreFun_mul_mul_r {a μ : ℝ} (ha : 0 < a) (hμ : -1 < μ) (k n : ℕ) :
    ∫ r in Set.Ioi (0 : ℝ), radialLaguerreFun a μ k r * radialLaguerreFun a μ n r * r =
      if k = n then 1 else 0 := by
  let b := radialLaguerreHilbertBasis ha μ hμ
  have hinner : ⟪b k, b n⟫_ℂ = if k = n then 1 else 0 := by
    by_cases hkn : k = n
    · subst hkn
      rw [ite_eq_left rfl, inner_self_eq_norm_sq_to_K, b.orthonormal.1 k]
      simp
    · rw [ite_eq_right hkn, b.orthonormal.2 hkn]
  rw [MeasureTheory.L2.inner_def] at hinner
  have hC : ∫ r, (radialLaguerreFun a μ k r * radialLaguerreFun a μ n r : ℂ) ∂radialMeasure =
      if k = n then 1 else 0 := by
    rw [← hinner]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_radialLaguerreHilbertBasis ha μ hμ k,
      coeFn_radialLaguerreHilbertBasis ha μ hμ n] with r hk hn
    rw [hk, hn, RCLike.inner_apply, Complex.conj_ofReal]; ring
  rw [radialMeasure_def, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hC
  have hC' : ((∫ r in Set.Ioi (0 : ℝ),
      radialLaguerreFun a μ k r * radialLaguerreFun a μ n r * r : ℝ) : ℂ) =
      if k = n then (1 : ℂ) else 0 := by
    rw [← integral_complex_ofReal, ← hC]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    rw [ENNReal.toReal_ofReal hr.out.le, Complex.real_smul]; push_cast; ring
  by_cases hkn : k = n
  · rw [ite_eq_left hkn] at hC' ⊢; exact_mod_cast hC'
  · rw [ite_eq_right hkn] at hC' ⊢; exact_mod_cast hC'

/-- **Exact `L²(radialMeasure)` unit-norm identity** for `radialLaguerreFun a μ n`:
`∫ r in Ioi 0, radialLaguerreFun a μ n r ^ 2 * r = 1`. -/
theorem integral_radialLaguerreFun_sq_mul_r {a μ : ℝ} (ha : 0 < a) (hμ : -1 < μ) (n : ℕ) :
    ∫ r in Set.Ioi (0 : ℝ), radialLaguerreFun a μ n r ^ 2 * r = 1 := by
  simpa [sq] using integral_radialLaguerreFun_mul_mul_r ha hμ n n

end RadialLaguerreBasis

/-! ### Section 2: Exact Radial Sturm–Liouville ODE and Energy Integration-by-Parts -/

section RadialODE

private lemma rpow_eq_mul_rpow_sub_one {r : ℝ} (hr : 0 < r) (μ : ℝ) :
    r ^ μ = r * r ^ (μ - 1) := by
  have h : r ^ ((μ - 1) + 1) = r ^ (μ - 1) * r ^ (1 : ℝ) := Real.rpow_add hr (μ - 1) 1
  rw [sub_add_cancel, Real.rpow_one, mul_comm] at h
  exact h

private lemma hasDerivAt_eval_quad (a : ℝ) (P : ℝ[X]) (r : ℝ) :
    HasDerivAt (fun t : ℝ ↦ P.eval (a * t ^ 2))
      (P.derivative.eval (a * r ^ 2) * (2 * a * r)) r := by
  have hq : HasDerivAt (fun t : ℝ ↦ a * t ^ 2) (2 * a * r) r :=
    ((hasDerivAt_pow 2 r).const_mul a).congr_deriv (by ring)
  exact (P.hasDerivAt (a * r ^ 2)).comp r hq

private lemma hasDerivAt_radialLaguerreRaw (a μ : ℝ) (n : ℕ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (radialLaguerreRaw a μ n)
      (r ^ (μ - 1) * Real.exp (-a * r ^ 2 / 2) *
        ((μ - a * r ^ 2) * (Polynomial.genLaguerre ℝ μ n).eval (a * r ^ 2) +
          (2 * a * r ^ 2) * (Polynomial.genLaguerre ℝ μ n).derivative.eval (a * r ^ 2))) r := by
  have hd_pow : HasDerivAt (fun t : ℝ ↦ t ^ μ) (μ * r ^ (μ - 1)) r :=
    Real.hasDerivAt_rpow_const (p := μ) (Or.inl hr.ne')
  have hd_exp : HasDerivAt (fun t : ℝ ↦ Real.exp (-a * t ^ 2 / 2))
      ((-a * r) * Real.exp (-a * r ^ 2 / 2)) r := by
    have h1 : HasDerivAt (fun t : ℝ ↦ -a * t ^ 2 / 2) (-a * r) r :=
      ((((hasDerivAt_pow 2 r).const_mul (-a)).div_const (2 : ℝ))).congr_deriv (by ring)
    simpa [mul_comm] using h1.exp
  have hprod := (hd_pow.mul hd_exp).mul (hasDerivAt_eval_quad a (Polynomial.genLaguerre ℝ μ n) r)
  refine hprod.congr_deriv ?_
  dsimp only [Pi.mul_apply]
  rw [rpow_eq_mul_rpow_sub_one hr μ]
  ring

private lemma hasDerivAt_mul_deriv_radialLaguerreRaw (a μ : ℝ) (n : ℕ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun t : ℝ ↦ t * deriv (radialLaguerreRaw a μ n) t)
      (r * ((μ ^ 2 / r ^ 2 + a ^ 2 * r ^ 2 - 2 * a * (2 * (n : ℝ) + μ + 1)) *
        radialLaguerreRaw a μ n r)) r := by
  let P := Polynomial.genLaguerre ℝ μ n
  let g : ℝ → ℝ := fun t ↦
    t ^ μ * Real.exp (-a * t ^ 2 / 2) *
      ((μ - a * t ^ 2) * P.eval (a * t ^ 2) + (2 * a * t ^ 2) * P.derivative.eval (a * t ^ 2))
  have heq : (fun t : ℝ ↦ t * deriv (radialLaguerreRaw a μ n) t) =ᶠ[𝓝 r] g := by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    rw [(hasDerivAt_radialLaguerreRaw a μ n ht).deriv]
    dsimp only [g, P]; rw [rpow_eq_mul_rpow_sub_one ht μ]; ring
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  have hd_pow : HasDerivAt (fun t : ℝ ↦ t ^ μ) (μ * r ^ (μ - 1)) r :=
    Real.hasDerivAt_rpow_const (p := μ) (Or.inl hr.ne')
  have hd_exp : HasDerivAt (fun t : ℝ ↦ Real.exp (-a * t ^ 2 / 2))
      ((-a * r) * Real.exp (-a * r ^ 2 / 2)) r := by
    have h1 : HasDerivAt (fun t : ℝ ↦ -a * t ^ 2 / 2) (-a * r) r :=
      ((((hasDerivAt_pow 2 r).const_mul (-a)).div_const (2 : ℝ))).congr_deriv (by ring)
    simpa [mul_comm] using h1.exp
  have hq : HasDerivAt (fun t : ℝ ↦ a * t ^ 2) (2 * a * r) r :=
    ((hasDerivAt_pow 2 r).const_mul a).congr_deriv (by ring)
  have hd_c1 : HasDerivAt (fun t : ℝ ↦ μ - a * t ^ 2) (-2 * a * r) r :=
    ((hasDerivAt_const r μ).sub hq).congr_deriv (by ring)
  have hd_c2 : HasDerivAt (fun t : ℝ ↦ 2 * a * t ^ 2) (4 * a * r) r :=
    ((hasDerivAt_pow 2 r).const_mul (2 * a)).congr_deriv (by ring)
  have hd_br := (hd_c1.mul (hasDerivAt_eval_quad a P r)).add
    (hd_c2.mul (hasDerivAt_eval_quad a P.derivative r))
  refine ((hd_pow.mul hd_exp).mul hd_br).congr_deriv ?_
  dsimp only [Pi.mul_apply, Pi.add_apply]
  have hode : (a * r ^ 2) * P.derivative.derivative.eval (a * r ^ 2) +
      (μ + 1 - a * r ^ 2) * P.derivative.eval (a * r ^ 2) + (n : ℝ) * P.eval (a * r ^ 2) = 0 := by
    simpa [P] using congrArg (eval (a * r ^ 2)) (Polynomial.genLaguerre_ode ℝ μ n)
  rw [radialLaguerreRaw_def, rpow_eq_mul_rpow_sub_one hr μ, div_eq_mul_inv (μ ^ 2) (r ^ 2)]
  have hinv : r ^ 2 * (r ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 hr.ne')
  linear_combination (4 * a * r ^ 2 * r ^ (μ - 1) * Real.exp (-a * r ^ 2 / 2)) * hode -
    (μ ^ 2 * r ^ (μ - 1) * Real.exp (-a * r ^ 2 / 2) * P.eval (a * r ^ 2)) * hinv

/-- **Exact radial Sturm–Liouville ODE** for `radialLaguerreRaw a μ n`: for `r > 0`,
`-(r⁻¹ * (r * u')') + (μ² / r² + a² r²) * u = 2 a (2 n + μ + 1) * u`. -/
theorem radialLaguerreRaw_ode (a μ : ℝ) (n : ℕ) {r : ℝ} (hr : 0 < r) :
    -(r⁻¹ * deriv (fun t ↦ t * deriv (radialLaguerreRaw a μ n) t) r) +
        (μ ^ 2 / r ^ 2 + a ^ 2 * r ^ 2) * radialLaguerreRaw a μ n r =
      (2 * a * (2 * (n : ℝ) + μ + 1)) * radialLaguerreRaw a μ n r := by
  rw [(hasDerivAt_mul_deriv_radialLaguerreRaw a μ n hr).deriv]
  field_simp [hr.ne']
  ring

/-- **Exact radial Sturm–Liouville ODE** for the normalized eigenfunction
`radialLaguerreFun a μ n`: for `r > 0`,
`-(r⁻¹ * (r * u')') + (μ² / r² + a² r²) * u = 2 a (2 n + μ + 1) * u`. -/
theorem radialLaguerreFun_ode (a μ : ℝ) (n : ℕ) {r : ℝ} (hr : 0 < r) :
    -(r⁻¹ * deriv (fun t ↦ t * deriv (radialLaguerreFun a μ n) t) r) +
        (μ ^ 2 / r ^ 2 + a ^ 2 * r ^ 2) * radialLaguerreFun a μ n r =
      (2 * a * (2 * (n : ℝ) + μ + 1)) * radialLaguerreFun a μ n r := by
  set c : ℝ := (radialLaguerreNormConst a μ n)⁻¹
  have hfun : radialLaguerreFun a μ n = fun t ↦ c * radialLaguerreRaw a μ n t :=
    funext fun t ↦ radialLaguerreFun_def a μ n t
  have hd2 : deriv (fun t ↦ t * deriv (radialLaguerreFun a μ n) t) r =
      c * deriv (fun t ↦ t * deriv (radialLaguerreRaw a μ n) t) r := by
    have hev : (fun t ↦ t * deriv (radialLaguerreFun a μ n) t) =ᶠ[𝓝 r]
        fun t ↦ c * (t * deriv (radialLaguerreRaw a μ n) t) := by
      filter_upwards [Ioi_mem_nhds hr] with t ht
      have hraw := hasDerivAt_radialLaguerreRaw a μ n ht
      rw [hfun, (hraw.const_mul c).deriv, hraw.deriv]; ring
    have hraw2 := hasDerivAt_mul_deriv_radialLaguerreRaw a μ n hr
    rw [hev.deriv_eq, (hraw2.const_mul c).deriv, hraw2.deriv]
  rw [hd2, radialLaguerreFun_def]
  linear_combination c * radialLaguerreRaw_ode a μ n hr

private lemma hasDerivAt_mul_deriv_radialLaguerreFun (a μ : ℝ) (n : ℕ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun t ↦ t * deriv (radialLaguerreFun a μ n) t)
      (deriv (fun t ↦ t * deriv (radialLaguerreFun a μ n) t) r) r := by
  set c : ℝ := (radialLaguerreNormConst a μ n)⁻¹
  have hev : (fun t ↦ t * deriv (radialLaguerreFun a μ n) t) =ᶠ[𝓝 r]
      fun t ↦ c * (t * deriv (radialLaguerreRaw a μ n) t) := by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    have hfun : radialLaguerreFun a μ n = fun s ↦ c * radialLaguerreRaw a μ n s :=
      funext fun s ↦ radialLaguerreFun_def a μ n s
    have hraw := hasDerivAt_radialLaguerreRaw a μ n ht
    rw [hfun, (hraw.const_mul c).deriv, hraw.deriv]; ring
  have hd := ((hasDerivAt_mul_deriv_radialLaguerreRaw a μ n hr).const_mul c).congr_of_eventuallyEq
    hev
  exact hd.deriv ▸ hd

private lemma continuousOn_deriv_radialLaguerreFun (a μ : ℝ) (n : ℕ) :
    ContinuousOn (deriv (radialLaguerreFun a μ n)) (Set.Ioi (0 : ℝ)) := by
  set c : ℝ := (radialLaguerreNormConst a μ n)⁻¹
  let P := Polynomial.genLaguerre ℝ μ n
  have hcont : ContinuousOn (fun r : ℝ ↦
      c * (r ^ (μ - 1) * Real.exp (-a * r ^ 2 / 2) *
        ((μ - a * r ^ 2) * P.eval (a * r ^ 2) +
          (2 * a * r ^ 2) * P.derivative.eval (a * r ^ 2))))
      (Set.Ioi (0 : ℝ)) := by
    have h1 : ContinuousOn (fun r : ℝ ↦ r ^ (μ - 1)) (Set.Ioi (0 : ℝ)) :=
      continuousOn_id.rpow_const fun r hr ↦ Or.inl hr.out.ne'
    have hq : Continuous (fun r : ℝ ↦ a * r ^ 2) := by fun_prop
    have h3 : Continuous (fun r : ℝ ↦ (μ - a * r ^ 2) * P.eval (a * r ^ 2) +
        (2 * a * r ^ 2) * P.derivative.eval (a * r ^ 2)) :=
      ((continuous_const.sub hq).mul (P.continuous.comp hq)).add
        ((by fun_prop : Continuous fun r : ℝ ↦ 2 * a * r ^ 2).mul
          (P.derivative.continuous.comp hq))
    exact continuousOn_const.mul
      ((h1.mul (by fun_prop : Continuous fun r : ℝ ↦ Real.exp (-a * r ^ 2 / 2)).continuousOn).mul
        h3.continuousOn)
  refine hcont.congr fun r hr ↦ ?_
  have hfun : radialLaguerreFun a μ n = fun s ↦ c * radialLaguerreRaw a μ n s :=
    funext fun s ↦ radialLaguerreFun_def a μ n s
  rw [hfun, ((hasDerivAt_radialLaguerreRaw a μ n hr).const_mul c).deriv]

/-- `radialLaguerreFun a μ n` is continuous on `(0, ∞)`. -/
@[fun_prop]
theorem continuousOn_radialLaguerreFun (a μ : ℝ) (n : ℕ) :
    ContinuousOn (radialLaguerreFun a μ n) (Set.Ioi (0 : ℝ)) :=
  continuousOn_const.mul
    (((continuousOn_id.rpow_const fun _ hr ↦ Or.inl hr.out.ne').mul
      (by fun_prop : Continuous fun r : ℝ ↦ Real.exp (-a * r ^ 2 / 2)).continuousOn).mul
      ((Polynomial.genLaguerre ℝ μ n).continuous.comp (by fun_prop)).continuousOn)

private lemma continuousOn_deriv_mul_deriv_radialLaguerreFun (a μ : ℝ) (n : ℕ) :
    ContinuousOn (deriv (fun t ↦ t * deriv (radialLaguerreFun a μ n) t)) (Set.Ioi (0 : ℝ)) := by
  have hcont : ContinuousOn
      (fun r : ℝ ↦ r * ((μ ^ 2 / r ^ 2 + a ^ 2 * r ^ 2 - 2 * a * (2 * (n : ℝ) + μ + 1)) *
        radialLaguerreFun a μ n r)) (Set.Ioi (0 : ℝ)) :=
    continuousOn_id.mul
      ((((continuousOn_const.div (by fun_prop) fun _ hr ↦ pow_ne_zero 2 hr.out.ne').add
        (by fun_prop)).sub continuousOn_const).mul (continuousOn_radialLaguerreFun a μ n))
  refine hcont.congr fun r hr ↦ ?_
  have hmul := congrArg (r * ·) (radialLaguerreFun_ode a μ n hr)
  have hinv : r * r⁻¹ = 1 := mul_inv_cancel₀ hr.out.ne'
  linear_combination -hmul - deriv (fun t ↦ t * deriv (radialLaguerreFun a μ n) t) r * hinv

/-- **Radial energy integration-by-parts** for `radialLaguerreFun a μ n` against any `C¹`
compactly supported test function `χ : ℝ → ℂ` with `tsupport χ ⊆ Set.Ioi 0`. -/
theorem radialLaguerreFun_energy_ibp (a μ : ℝ) (n : ℕ) {χ : ℝ → ℂ}
    (hχ_diff : ContDiff ℝ 1 χ) (hχ_cpt : HasCompactSupport χ)
    (hχ_supp : tsupport χ ⊆ Set.Ioi (0 : ℝ)) :
    ∫ r in Set.Ioi (0 : ℝ),
        (starRingEnd ℂ (deriv χ r) * ((deriv (radialLaguerreFun a μ n) r : ℝ) : ℂ) +
          ((μ ^ 2 / r ^ 2 + a ^ 2 * r ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (χ r) *
            (radialLaguerreFun a μ n r : ℂ)) * (r : ℂ) =
      ((2 * a * (2 * (n : ℝ) + μ + 1) : ℝ) : ℂ) *
        ∫ r in Set.Ioi (0 : ℝ),
          starRingEnd ℂ (χ r) * (radialLaguerreFun a μ n r : ℂ) * (r : ℂ) := by
  have hχ_c1 : Continuous χ := hχ_diff.continuous
  have hχ'_c : Continuous (deriv χ) := hχ_diff.continuous_deriv le_rfl
  obtain ⟨r₁, r₂, hr₁0, hr₁₂, hsub_Ioo⟩ :
      ∃ r₁ r₂ : ℝ, 0 < r₁ ∧ r₁ < r₂ ∧ tsupport χ ⊆ Set.Ioo r₁ r₂ := by
    rcases (tsupport χ).eq_empty_or_nonempty with hemp | hne
    · exact ⟨1, 2, zero_lt_one, one_lt_two, by simp [hemp]⟩
    · obtain ⟨x_min, hxmin_mem, hxmin⟩ := hχ_cpt.exists_isMinOn hne continuousOn_id
      obtain ⟨x_max, hxmax_mem, hxmax⟩ := hχ_cpt.exists_isMaxOn hne continuousOn_id
      have hx_min_pos : 0 < x_min := hχ_supp hxmin_mem
      have hle : x_min ≤ x_max := hxmin hxmax_mem
      refine ⟨x_min / 2, x_max + 1, half_pos hx_min_pos, by linarith, fun x hx ↦ ?_⟩
      have hmin : x_min ≤ x := hxmin hx
      have hmax : x ≤ x_max := hxmax hx
      exact ⟨by linarith, by linarith⟩
  have hIcc_Ioi : Set.Icc r₁ r₂ ⊆ Set.Ioi (0 : ℝ) := fun _ hr ↦ lt_of_lt_of_le hr₁0 hr.1
  have hχ_zero_outside : ∀ r, r ∉ Set.Ioo r₁ r₂ → χ r = 0 := fun _ hr ↦
    image_eq_zero_of_notMem_tsupport (fun h ↦ hr (hsub_Ioo h))
  have hχ'_zero_outside : ∀ r, r ∉ Set.Ioo r₁ r₂ → deriv χ r = 0 := fun _ hr ↦ by
    by_contra hne
    exact hr (hsub_Ioo (tsupport_deriv_subset (subset_tsupport _ (Function.mem_support.mpr hne))))
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun t ↦ starRingEnd ℂ (χ t))
    (u' := fun t ↦ starRingEnd ℂ (deriv χ t))
    (v := fun t ↦ ((t * deriv (radialLaguerreFun a μ n) t : ℝ) : ℂ))
    (v' := fun t ↦ ((deriv (fun s ↦ s * deriv (radialLaguerreFun a μ n) s) t : ℝ) : ℂ))
    (a := r₁) (b := r₂)
    (fun r _ ↦ Complex.conjCLE.hasFDerivAt.comp_hasDerivAt r
      ((hχ_diff.differentiable one_ne_zero r).hasDerivAt))
    (fun r hr ↦ by
      rw [Set.uIcc_of_le hr₁₂.le] at hr
      exact (hasDerivAt_mul_deriv_radialLaguerreFun a μ n (hIcc_Ioi hr)).ofReal_comp)
    ((Complex.continuous_conj.comp hχ'_c).intervalIntegrable r₁ r₂)
    (ContinuousOn.intervalIntegrable (by
      rw [Set.uIcc_of_le hr₁₂.le]
      exact Complex.continuous_ofReal.comp_continuousOn
        ((continuousOn_deriv_mul_deriv_radialLaguerreFun a μ n).mono hIcc_Ioi)))
  rw [hχ_zero_outside r₁ (fun h ↦ lt_irrefl r₁ h.1), hχ_zero_outside r₂ (fun h ↦ lt_irrefl r₂ h.2),
    map_zero, zero_mul, zero_mul, sub_self, zero_sub] at hibp
  have hibp' : ∫ r in r₁..r₂, starRingEnd ℂ (deriv χ r) *
        ((r * deriv (radialLaguerreFun a μ n) r : ℝ) : ℂ) =
      -(∫ r in r₁..r₂, starRingEnd ℂ (χ r) *
        ((deriv (fun s ↦ s * deriv (radialLaguerreFun a μ n) s) r : ℝ) : ℂ)) := by
    rw [hibp, neg_neg]
  have hset_eq : ∀ (F : ℝ → ℂ), (∀ r ∉ Set.Ioo r₁ r₂, F r = 0) →
      ∫ r in Set.Ioi (0 : ℝ), F r = ∫ r in r₁..r₂, F r := fun F hF ↦ by
    rw [intervalIntegral.integral_of_le hr₁₂.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (fun r (hr : r ∈ Set.Ioo r₁ r₂) ↦ lt_trans hr₁0 hr.1) (fun r hr ↦ hF r hr.2)
  rw [hset_eq _ (fun r hr ↦ by simp [hχ_zero_outside r hr, hχ'_zero_outside r hr]),
    hset_eq _ (fun r hr ↦ by simp [hχ_zero_outside r hr]), ← intervalIntegral.integral_const_mul]
  have hint1 : IntervalIntegrable
      (fun r ↦ starRingEnd ℂ (deriv χ r) * ((r * deriv (radialLaguerreFun a μ n) r : ℝ) : ℂ))
      volume r₁ r₂ :=
    ContinuousOn.intervalIntegrable (by
      rw [Set.uIcc_of_le hr₁₂.le]
      exact (Complex.continuous_conj.comp hχ'_c).continuousOn.mul
        (Complex.continuous_ofReal.comp_continuousOn
          (continuousOn_id.mul ((continuousOn_deriv_radialLaguerreFun a μ n).mono hIcc_Ioi))))
  have hint2 : IntervalIntegrable
      (fun r ↦ ((μ ^ 2 / r ^ 2 + a ^ 2 * r ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (χ r) *
        (radialLaguerreFun a μ n r : ℂ) * (r : ℂ)) volume r₁ r₂ :=
    ContinuousOn.intervalIntegrable (by
      rw [Set.uIcc_of_le hr₁₂.le]
      have hpot : ContinuousOn (fun r : ℝ ↦ μ ^ 2 / r ^ 2 + a ^ 2 * r ^ 2) (Set.Icc r₁ r₂) :=
        (continuousOn_const.div (by fun_prop) fun _ hr ↦ pow_ne_zero 2 (hIcc_Ioi hr).out.ne').add
          (by fun_prop)
      exact (((Complex.continuous_ofReal.comp_continuousOn hpot).mul
        (Complex.continuous_conj.comp hχ_c1).continuousOn).mul
        (Complex.continuous_ofReal.comp_continuousOn
          ((continuousOn_radialLaguerreFun a μ n).mono hIcc_Ioi))).mul
        Complex.continuous_ofReal.continuousOn)
  have hsplit : ∫ r in r₁..r₂,
        (starRingEnd ℂ (deriv χ r) * ((deriv (radialLaguerreFun a μ n) r : ℝ) : ℂ) +
          ((μ ^ 2 / r ^ 2 + a ^ 2 * r ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (χ r) *
            (radialLaguerreFun a μ n r : ℂ)) * (r : ℂ) =
      (∫ r in r₁..r₂, starRingEnd ℂ (deriv χ r) *
          ((r * deriv (radialLaguerreFun a μ n) r : ℝ) : ℂ)) +
        ∫ r in r₁..r₂, ((μ ^ 2 / r ^ 2 + a ^ 2 * r ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (χ r) *
          (radialLaguerreFun a μ n r : ℂ) * (r : ℂ) := by
    rw [← intervalIntegral.integral_add hint1 hint2]
    refine intervalIntegral.integral_congr fun _ _ ↦ by push_cast; ring
  have hint3 : IntervalIntegrable
      (fun r ↦ -(starRingEnd ℂ (χ r) *
        ((deriv (fun s ↦ s * deriv (radialLaguerreFun a μ n) s) r : ℝ) : ℂ))) volume r₁ r₂ :=
    ContinuousOn.intervalIntegrable (by
      rw [Set.uIcc_of_le hr₁₂.le]
      exact ((Complex.continuous_conj.comp hχ_c1).continuousOn.mul
        (Complex.continuous_ofReal.comp_continuousOn
          ((continuousOn_deriv_mul_deriv_radialLaguerreFun a μ n).mono hIcc_Ioi))).neg)
  rw [hsplit, hibp', ← intervalIntegral.integral_neg, ← intervalIntegral.integral_add hint3 hint2]
  refine intervalIntegral.integral_congr fun r hr ↦ ?_
  rw [Set.uIcc_of_le hr₁₂.le] at hr
  have hrpos : 0 < r := hIcc_Ioi hr
  have hodeR : -(deriv (fun s ↦ s * deriv (radialLaguerreFun a μ n) s) r) +
      (μ ^ 2 / r ^ 2 + a ^ 2 * r ^ 2) * radialLaguerreFun a μ n r * r =
      (2 * a * (2 * (n : ℝ) + μ + 1)) * radialLaguerreFun a μ n r * r := by
    have h1 := congrArg (· * r) (radialLaguerreFun_ode a μ n hrpos)
    have hinv : r⁻¹ * r = 1 := inv_mul_cancel₀ hrpos.ne'
    linear_combination h1 + deriv (fun s ↦ s * deriv (radialLaguerreFun a μ n) s) r * hinv
  have hodeC : -((deriv (fun s ↦ s * deriv (radialLaguerreFun a μ n) s) r : ℝ) : ℂ) +
      ((μ ^ 2 / r ^ 2 + a ^ 2 * r ^ 2 : ℝ) : ℂ) * (radialLaguerreFun a μ n r : ℂ) * (r : ℂ) =
      ((2 * a * (2 * (n : ℝ) + μ + 1) : ℝ) : ℂ) * (radialLaguerreFun a μ n r : ℂ) * (r : ℂ) := by
    have h := congrArg Complex.ofReal hodeR
    simpa only [Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_mul] using h
  linear_combination starRingEnd ℂ (χ r) * hodeC

private lemma exp_neg_mul_sq_sq {a : ℝ} (r : ℝ) :
    Real.exp (-a * r ^ 2) = Real.exp (-a * r ^ 2 / 2) ^ 2 := by
  have h : Real.exp (-a * r ^ 2 / 2) ^ 2 = Real.exp (-a * r ^ 2 / 2 + -a * r ^ 2 / 2) := by
    rw [pow_two, Real.exp_add]
  rw [h]; congr 1; ring

private lemma integrableOn_rpow_mul_exp_sq_Ioi {a α : ℝ} (ha : 0 < a) (hα : -1 < α) :
    IntegrableOn (fun r : ℝ ↦ r ^ α * Real.exp (-a * r ^ 2)) (Set.Ioi (0 : ℝ)) := by
  have hgam := TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi
    (a := (α + 1) / 2) (r := 1) (by linarith) one_pos
  have hcomp : IntegrableOn
      (fun r : ℝ ↦ |(2 * a * r)| •
        ((a * r ^ 2) ^ ((α + 1) / 2 - 1) * Real.exp (-(1 * (a * r ^ 2)))))
      (Set.Ioi (0 : ℝ)) := by
    have hchg := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      (f := radialToX a) (f' := fun r ↦ 2 * a * r)
      (fun r _ ↦ (hasDerivAt_radialToX a r).hasDerivWithinAt) (radialToX_injOn ha)
      (g := fun x ↦ x ^ ((α + 1) / 2 - 1) * Real.exp (-(1 * x)))).mp
    rw [image_radialToX_Ioi ha] at hchg
    exact hchg hgam
  refine IntegrableOn.congr_fun
    (hcomp.const_mul ((2 : ℝ)⁻¹ * a ^ (-(α + 1) / 2)))
    (fun r hr ↦ ?_) measurableSet_Ioi
  have hrpos : 0 < r := hr
  simp only [smul_eq_mul, abs_of_pos (mul_pos (mul_pos two_pos ha) hrpos), one_mul]
  have h1 : (a * r ^ 2) ^ ((α + 1) / 2 - 1) = a ^ ((α - 1) / 2) * r ^ (α - 1) := by
    rw [Real.mul_rpow ha.le (sq_nonneg r), show r ^ 2 = r ^ (2 : ℝ) by norm_cast,
      ← Real.rpow_mul hrpos.le,
      show (2 : ℝ) * ((α + 1) / 2 - 1) = α - 1 by ring,
      show (α + 1) / 2 - 1 = (α - 1) / 2 by ring]
  have h3 : a ^ (-(α + 1) / 2) * (a * a ^ ((α - 1) / 2)) = 1 := by
    conv_lhs =>
      arg 2; arg 1; rw [← Real.rpow_one a]
    rw [← Real.rpow_add ha, ← Real.rpow_add ha,
      show -(α + 1) / 2 + (1 + (α - 1) / 2) = 0 by ring, Real.rpow_zero]
  rw [h1, rpow_eq_mul_rpow_sub_one hrpos α]
  calc (2 : ℝ)⁻¹ * a ^ (-(α + 1) / 2) *
        (2 * a * r * (a ^ ((α - 1) / 2) * r ^ (α - 1) * Real.exp (-(a * r ^ 2))))
      = (a ^ (-(α + 1) / 2) * (a * a ^ ((α - 1) / 2))) *
          (r * r ^ (α - 1) * Real.exp (-a * r ^ 2)) := by
        rw [show -(a * r ^ 2) = -a * r ^ 2 by ring]; ring
    _ = r * r ^ (α - 1) * Real.exp (-a * r ^ 2) := by rw [h3, one_mul]

private lemma integrableOn_rpow_poly_exp_sq_Ioi {a α : ℝ} (ha : 0 < a) (hα : -1 < α)
    (P : ℝ[X]) :
    IntegrableOn (fun r : ℝ ↦ r ^ α * Real.exp (-a * r ^ 2) * P.eval (a * r ^ 2))
      (Set.Ioi (0 : ℝ)) := by
  have hsum : IntegrableOn
      (fun r : ℝ ↦ ∑ i ∈ Finset.range (P.natDegree + 1),
        (P.coeff i * a ^ i) * (r ^ (α + 2 * (i : ℝ)) * Real.exp (-a * r ^ 2)))
      (Set.Ioi (0 : ℝ)) :=
    integrable_finsetSum _ fun i _ ↦
      (integrableOn_rpow_mul_exp_sq_Ioi ha (by linarith [Nat.cast_nonneg (α := ℝ) i])).const_mul _
  refine IntegrableOn.congr_fun hsum (fun r hr ↦ ?_) measurableSet_Ioi
  have hrpos : 0 < r := hr
  rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_pow, ← pow_mul, Real.rpow_add hrpos,
    show (2 : ℝ) * (i : ℝ) = ((2 * i : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  ring

/-- Radial harmonic-potential energy integrability for `radialLaguerreFun a μ n`:
`r ↦ r ^ 2 * (radialLaguerreFun a μ n r) ^ 2 * r` is integrable on `(0, ∞)` for `0 < a` and
`-1 < μ`. -/
theorem integrableOn_sq_mul_radialLaguerreFun_sq_mul_r {a μ : ℝ} (ha : 0 < a) (hμ : -1 < μ)
    (n : ℕ) :
    IntegrableOn (fun r : ℝ ↦ r ^ 2 * radialLaguerreFun a μ n r ^ 2 * r) (Set.Ioi (0 : ℝ)) := by
  set c : ℝ := ((radialLaguerreNormConst a μ n)⁻¹) ^ 2
  let P := Polynomial.genLaguerre ℝ μ n
  refine IntegrableOn.congr_fun
    ((integrableOn_rpow_poly_exp_sq_Ioi ha (α := 2 * μ + 3) (by linarith) (P * P)).const_mul c)
    (fun r hr ↦ ?_) measurableSet_Ioi
  have hrpos : 0 < r := hr
  simp only [radialLaguerreFun_def, radialLaguerreRaw_def, c, P, eval_mul]
  have hrp : r ^ (2 * μ + 3) = (r ^ μ) ^ 2 * r ^ 3 := by
    rw [Real.rpow_add hrpos, show (2 : ℝ) * μ = μ * 2 by ring, Real.rpow_mul hrpos.le,
      Real.rpow_two, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hrp, exp_neg_mul_sq_sq]
  ring

/-- Radial centrifugal energy integrability for `radialLaguerreFun a μ n` when `0 < a` and
`0 < μ`: `r ↦ (radialLaguerreFun a μ n r) ^ 2 / r` is integrable on `(0, ∞)`. -/
theorem integrableOn_radialLaguerreFun_sq_div_r {a μ : ℝ} (ha : 0 < a) (hμ : 0 < μ) (n : ℕ) :
    IntegrableOn (fun r : ℝ ↦ radialLaguerreFun a μ n r ^ 2 / r) (Set.Ioi (0 : ℝ)) := by
  set c : ℝ := ((radialLaguerreNormConst a μ n)⁻¹) ^ 2
  let P := Polynomial.genLaguerre ℝ μ n
  refine IntegrableOn.congr_fun
    ((integrableOn_rpow_poly_exp_sq_Ioi ha (α := 2 * μ - 1) (by linarith) (P * P)).const_mul c)
    (fun r hr ↦ ?_) measurableSet_Ioi
  have hrpos : 0 < r := hr
  simp only [radialLaguerreFun_def, radialLaguerreRaw_def, c, P, eval_mul]
  have hrp : r ^ (2 * μ - 1) = (r ^ μ) ^ 2 / r := by
    rw [Real.rpow_sub hrpos, show (2 : ℝ) * μ = μ * 2 by ring, Real.rpow_mul hrpos.le,
      Real.rpow_two, Real.rpow_one]
  rw [hrp, exp_neg_mul_sq_sq]
  ring

/-- Radial kinetic energy integrability for `radialLaguerreFun a μ n` for `0 < a` and `0 ≤ μ`:
`r ↦ (deriv (radialLaguerreFun a μ n) r) ^ 2 * r` is integrable on `(0, ∞)`. -/
theorem integrableOn_deriv_radialLaguerreFun_sq_mul_r {a μ : ℝ} (ha : 0 < a) (hμ : 0 ≤ μ)
    (n : ℕ) :
    IntegrableOn (fun r : ℝ ↦ deriv (radialLaguerreFun a μ n) r ^ 2 * r) (Set.Ioi (0 : ℝ)) := by
  set c : ℝ := (radialLaguerreNormConst a μ n)⁻¹
  let P := Polynomial.genLaguerre ℝ μ n
  rcases hμ.eq_or_lt with rfl | hμpos
  · let R : ℝ[X] := -P + Polynomial.C 2 * P.derivative
    refine IntegrableOn.congr_fun
      ((integrableOn_rpow_poly_exp_sq_Ioi ha (α := 3) (by norm_num) (R * R)).const_mul
        ((c * a) ^ 2))
      (fun r hr ↦ ?_) measurableSet_Ioi
    have hrpos : 0 < r := hr
    have hfun : radialLaguerreFun a 0 n = fun t ↦ c * radialLaguerreRaw a 0 n t :=
      funext fun t ↦ radialLaguerreFun_def a 0 n t
    rw [hfun, ((hasDerivAt_radialLaguerreRaw a 0 n hrpos).const_mul c).deriv]
    simp only [R, P, eval_mul, eval_add, eval_neg, eval_C, zero_sub, Real.rpow_neg_one]
    have hr3 : r ^ (3 : ℝ) = r ^ 3 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hr3, exp_neg_mul_sq_sq]
    field_simp [hrpos.ne']
  · let Q : ℝ[X] := (Polynomial.C μ - Polynomial.X) * P +
      Polynomial.C 2 * Polynomial.X * P.derivative
    refine IntegrableOn.congr_fun
      ((integrableOn_rpow_poly_exp_sq_Ioi ha (α := 2 * μ - 1) (by linarith) (Q * Q)).const_mul
        (c ^ 2))
      (fun r hr ↦ ?_) measurableSet_Ioi
    have hrpos : 0 < r := hr
    have hfun : radialLaguerreFun a μ n = fun t ↦ c * radialLaguerreRaw a μ n t :=
      funext fun t ↦ radialLaguerreFun_def a μ n t
    rw [hfun, ((hasDerivAt_radialLaguerreRaw a μ n hrpos).const_mul c).deriv]
    simp only [Q, P, eval_mul, eval_add, eval_sub, eval_C, eval_X]
    have hrp : r ^ (2 * μ - 1) = (r ^ (μ - 1)) ^ 2 * r := by
      rw [show (2 : ℝ) * μ - 1 = (μ - 1) * 2 + 1 by ring, Real.rpow_add hrpos,
        Real.rpow_mul hrpos.le, Real.rpow_two, Real.rpow_one]
    rw [hrp, exp_neg_mul_sq_sq]
    ring

end RadialODE

/-! ### Section 3: Concrete Witnesses -/

section Witnesses

/-- Concrete unit-scale witness at `a = 1, μ = 0, n = 0`:
`radialLaguerreFun 1 0 0 r = √2 * exp (-r² / 2)`. -/
theorem radialLaguerreFun_unit_zero_zero (r : ℝ) :
    radialLaguerreFun 1 0 0 r = Real.sqrt 2 * Real.exp (-r ^ 2 / 2) := by
  rw [radialLaguerreFun_def, radialLaguerreRaw_def, radialLaguerreNormConst_def]
  simp [Real.sqrt_inv]

/-- Concrete unit-scale odd-order witness at `a = 1, μ = 0, n = 1` (confirming sign match with
`L₁^{(0)}(t) = 1 - t`):
`radialLaguerreFun 1 0 1 r = √2 * exp (-r² / 2) * (1 - r²)`. -/
theorem radialLaguerreFun_unit_zero_one (r : ℝ) :
    radialLaguerreFun 1 0 1 r = Real.sqrt 2 * Real.exp (-r ^ 2 / 2) * (1 - r ^ 2) := by
  rw [radialLaguerreFun_def, radialLaguerreRaw_def, radialLaguerreNormConst_def]
  simp only [zero_add, Real.Gamma_one, Nat.cast_one, Ring.choose_one_right, one_mul,
    Real.rpow_one, mul_one, Real.rpow_zero, Polynomial.genLaguerre_one, eval_sub, eval_C, eval_X]
  rw [add_zero, show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.sqrt_inv, inv_inv]
  ring_nf

/-- Concrete quarter-scale witness at `a = 1 / 4, μ = 0, n = 0`:
`radialLaguerreFun (1 / 4) 0 0 r = (√2)⁻¹ * exp (-r² / 8)`. -/
theorem radialLaguerreFun_quarter_zero_zero (r : ℝ) :
    radialLaguerreFun (1 / 4) 0 0 r = (Real.sqrt 2)⁻¹ * Real.exp (-r ^ 2 / 8) := by
  rw [radialLaguerreFun_def, radialLaguerreRaw_def, radialLaguerreNormConst_def]
  simp only [zero_add, Real.Gamma_one, Nat.cast_zero, Ring.choose_zero_right, mul_one,
    Real.rpow_one, Real.rpow_zero, one_mul, Polynomial.genLaguerre_zero, eval_one]
  norm_num
  ring_nf

/-- Concrete quarter-scale witness at `a = 1 / 4, μ = 1 / 2, n = 0`:
`radialLaguerreFun (1 / 4) (1 / 2) 0 r = (√(2 * √π))⁻¹ * (r ^ (1 / 2) * exp (-r² / 8))`. -/
theorem radialLaguerreFun_quarter_half_zero (r : ℝ) :
    radialLaguerreFun (1 / 4) (1 / 2) 0 r =
      (Real.sqrt (2 * Real.sqrt Real.pi))⁻¹ * (r ^ (1 / 2 : ℝ) * Real.exp (-r ^ 2 / 8)) := by
  rw [radialLaguerreFun_def, radialLaguerreRaw_def, radialLaguerreNormConst_def]
  have hΓ : Real.Gamma ((1 / 2 : ℝ) + 1) = (1 / 2 : ℝ) * Real.sqrt Real.pi := by
    rw [Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.Gamma_one_half_eq]
  have hpow : (2 : ℝ) * (1 / 4 : ℝ) ^ ((1 / 2 : ℝ) + 1) = 1 / 4 := by
    rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) by norm_num, ← Real.rpow_mul two_pos.le]
    norm_num
  simp only [Nat.cast_zero, zero_add, Ring.choose_zero_right, mul_one,
    Polynomial.genLaguerre_zero, eval_one]
  rw [hΓ, hpow, show ((1 / 2 : ℝ) * Real.sqrt Real.pi) / (1 / 4 : ℝ) = 2 * Real.sqrt Real.pi by
    ring, show (-(1 / 4 : ℝ) * r ^ 2 / 2 : ℝ) = -r ^ 2 / 8 by ring]

end Witnesses

end PaperLib.Analysis.MagneticSchrodinger
