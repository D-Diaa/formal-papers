module

public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Macroscopic Velocity Moments and Lions–Perthame Kinetic Interpolation

This module develops macroscopic velocity densities and weighted velocity moments for phase-space
distributions on product measure spaces, establishes static Hölder and Minkowski bounds in velocity,
introduces sublevel measure growth for nonnegative kinetic energy weights, proves the sharp
Lions–Perthame kinetic moment interpolation inequality and its induced spatial
`L^{(β + 1) / β}` integrability gain, and instantiates homogeneous kinetic weights `‖v‖ₑ ^ α` on
finite-dimensional real normed spaces equipped with additive Haar measure (yielding the classical
`L^{(d + 2) / d}` and three-dimensional `L^{5 / 3}` density estimates at `α = 2`).

## Main declarations

* `MeasureTheory.velocityDensity`: macroscopic velocity density `x ↦ ∫ v, f (x, v) ∂μV`.
* `MeasureTheory.velocityMoment`: weighted velocity moment `x ↦ ∫ v, ψ v • f (x, v) ∂μV`.
* `MeasureTheory.enorm_velocityMoment_le`: pointwise Hölder velocity bound without measurability
  assumptions.
* `MeasureTheory.eLpNorm_velocityMoment_le`: global `L^p(μX × μV) → L^p(μX)` velocity moment
  continuity against an `L^{p'}(μV)` velocity weight.
* `MeasureTheory.eLpNorm_velocityMoment_le_lintegral`,
  `MeasureTheory.eLpNorm_velocityMoment_le_lintegral_of_aemeasurable`: dual `L^1_v(L^p_x) → L^p_x`
  Minkowski velocity moment bounds.
* `MeasureTheory.HasSublevelGrowth`: sublevel measure growth
  `μV {v | w v ≤ ENNReal.ofReal R} ≤ ENNReal.ofReal C₀ * ENNReal.ofReal R ^ β` for `R > 0`.
* `MeasureTheory.lionsPerthameConst`: sharp Lions–Perthame interpolation constant
  `(1 + β) * β ^ (-(β / (β + 1)))`.
* `MeasureTheory.HasSublevelGrowth.lintegral_le_add_inv_mul`,
  `MeasureTheory.HasSublevelGrowth.lintegral_le_lionsPerthame`: velocity threshold decomposition
  and sharp optimized Lions–Perthame kinetic moment interpolation inequality.
* `MeasureTheory.HasSublevelGrowth.eLpNorm_velocityDensity_le`: macroscopic spatial
  `L^{(β + 1) / β}` integrability gain from phase-space `L^∞` and weighted kinetic `L^1` bounds.
* `MeasureTheory.hasSublevelGrowth_enorm_rpow`, `MeasureTheory.hasSublevelGrowth_enorm_sq`,
  `MeasureTheory.eLpNorm_velocityDensity_le_of_enorm_sq`,
  `MeasureTheory.eLpNorm_velocityDensity_five_thirds_le`: sublevel growth of homogeneous weights
  `‖v‖ₑ ^ α` on finite-dimensional normed spaces and classical `L^{(d + 2) / d}` and `L^{5 / 3}`
  macroscopic density estimates, paired with `MeasureTheory.not_hasSublevelGrowth_zero`.
-/

@[expose] public section

open Filter
open scoped ENNReal Topology

namespace MeasureTheory

/-! ### Macroscopic kinetic density and weighted velocity moments -/

section VelocityMoments

variable {X V 𝕜 F : Type*} [MeasurableSpace V] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The **macroscopic velocity density** of a phase-space profile `f : X × V → F` with respect to a
velocity measure `μV`, given at each spatial point `x : X` by the Bochner integral
`∫ v, f (x, v) ∂μV`. -/
noncomputable def velocityDensity (μV : Measure V) (f : X × V → F) (x : X) : F :=
  ∫ v, f (x, v) ∂μV

/-- The **weighted velocity moment** of a phase-space profile `f : X × V → F` against a velocity
weight `ψ : V → 𝕜` with respect to `μV`, given at `x : X` by `∫ v, ψ v • f (x, v) ∂μV`. -/
noncomputable def velocityMoment [SMul 𝕜 F] (μV : Measure V) (ψ : V → 𝕜) (f : X × V → F)
    (x : X) : F :=
  ∫ v, ψ v • f (x, v) ∂μV

/-- Pointwise evaluation formula for `velocityDensity`. -/
@[simp, grind =]
theorem velocityDensity_apply (μV : Measure V) (f : X × V → F) (x : X) :
    velocityDensity μV f x = ∫ v, f (x, v) ∂μV :=
  rfl

/-- Pointwise evaluation formula for `velocityMoment`. -/
@[simp, grind =]
theorem velocityMoment_apply [SMul 𝕜 F] (μV : Measure V) (ψ : V → 𝕜) (f : X × V → F) (x : X) :
    velocityMoment μV ψ f x = ∫ v, ψ v • f (x, v) ∂μV :=
  rfl

/-- The velocity moment with unit weight `1` coincides with the macroscopic velocity density. -/
@[simp, grind =]
theorem velocityMoment_one [Monoid 𝕜] [MulAction 𝕜 F] (μV : Measure V) (f : X × V → F) :
    velocityMoment μV (1 : V → 𝕜) f = velocityDensity μV f := by
  ext x
  simp

/-- The velocity moment with identically zero weight vanishes. -/
@[simp, grind =]
theorem velocityMoment_zero_weight [Zero 𝕜] [SMulWithZero 𝕜 F] (μV : Measure V) (f : X × V → F) :
    velocityMoment μV (0 : V → 𝕜) f = 0 := by
  ext x
  simp

/-- The velocity moment of the identically zero phase-space profile vanishes. -/
@[simp, grind =]
theorem velocityMoment_zero_profile [SMulZeroClass 𝕜 F] (μV : Measure V) (ψ : V → 𝕜) :
    velocityMoment μV ψ (0 : X × V → F) = 0 := by
  ext x
  simp

/-- Scaling the velocity weight by a scalar `c : 𝕜` scales the weighted velocity moment by `c`. -/
theorem velocityMoment_const_smul_weight [NormedDivisionRing 𝕜] [Module 𝕜 F] [NormSMulClass 𝕜 F]
    [SMulCommClass ℝ 𝕜 F] (μV : Measure V) (c : 𝕜) (ψ : V → 𝕜) (f : X × V → F) :
    velocityMoment μV (c • ψ) f = c • velocityMoment μV ψ f := by
  ext x
  simp only [velocityMoment_apply, Pi.smul_apply, smul_eq_mul, mul_smul]
  exact integral_smul c (fun v ↦ ψ v • f (x, v))

/-- Additivity of `velocityMoment` at a spatial point `x` for fiberwise Bochner-integrable weighted
phase-space profiles. -/
theorem velocityMoment_add [DistribSMul 𝕜 F] (μV : Measure V) (ψ : V → 𝕜) {f₁ f₂ : X × V → F}
    {x : X} (hf₁ : Integrable (fun v ↦ ψ v • f₁ (x, v)) μV)
    (hf₂ : Integrable (fun v ↦ ψ v • f₂ (x, v)) μV) :
    velocityMoment μV ψ (f₁ + f₂) x = velocityMoment μV ψ f₁ x + velocityMoment μV ψ f₂ x := by
  simp only [velocityMoment_apply, Pi.add_apply, smul_add]
  exact integral_add hf₁ hf₂

/-- The macroscopic velocity density of the identically zero phase-space profile vanishes. -/
@[simp, grind =]
theorem velocityDensity_zero (μV : Measure V) :
    velocityDensity μV (0 : X × V → F) = 0 := by
  ext x
  simp

/-- Additivity of `velocityDensity` at a spatial point `x` for fiberwise Bochner-integrable
phase-space profiles. -/
theorem velocityDensity_add (μV : Measure V) {f₁ f₂ : X × V → F} {x : X}
    (hf₁ : Integrable (fun v ↦ f₁ (x, v)) μV) (hf₂ : Integrable (fun v ↦ f₂ (x, v)) μV) :
    velocityDensity μV (f₁ + f₂) x = velocityDensity μV f₁ x + velocityDensity μV f₂ x := by
  simp only [velocityDensity_apply, Pi.add_apply]
  exact integral_add hf₁ hf₂

end VelocityMoments

/-! ### Static Hölder and Minkowski bounds for macroscopic velocity moments -/

section PointwiseHolder

variable {X V 𝕜 F : Type*} [MeasurableSpace V] [NormedField 𝕜]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F]

/-- **Pointwise Hölder velocity bound**: for Hölder conjugate exponents `r'` and `r` in `[1, ∞]`,
the extended norm of `velocityMoment μV ψ f x` is bounded by the `L^{r'}(μV)` seminorm of `ψ` times
the fiberwise `L^r(μV)` seminorm of `v ↦ f (x, v)`, with no measurability assumptions. -/
theorem enorm_velocityMoment_le (μV : Measure V) (ψ : V → 𝕜) (f : X × V → F) (x : X)
    (r' r : ℝ≥0∞) [r'.HolderConjugate r] :
    ‖velocityMoment μV ψ f x‖ₑ ≤ eLpNorm ψ r' μV * eLpNorm (fun v ↦ f (x, v)) r μV :=
  TauCeti.enorm_integral_smul_le

end PointwiseHolder

section GlobalStaticBounds

variable {X V 𝕜 F : Type*} [MeasurableSpace X] [MeasurableSpace V] [NormedField 𝕜]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F]

/-- **Global `L^p(μX × μV) → L^p(μX)` velocity moment continuity**: for a measure space `(X, μX)`
and an `s`-finite measure space `(V, μV)`, `1 ≤ p < ∞` with Hölder conjugate `p'`, an a.e. strongly
measurable weight `ψ : V → 𝕜`, and an a.e. strongly measurable profile `f : X × V → F`, the spatial
`L^p(μX)` seminorm of `velocityMoment μV ψ f` is bounded by
`eLpNorm ψ p' μV * eLpNorm f p (μX.prod μV)`. -/
theorem eLpNorm_velocityMoment_le {μX : Measure X} {μV : Measure V} [SFinite μV]
    {p p' : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ∞) [p.HolderConjugate p']
    {ψ : V → 𝕜} (hψ : AEStronglyMeasurable ψ μV)
    {f : X × V → F} (hf : AEStronglyMeasurable f (μX.prod μV)) :
    eLpNorm (velocityMoment μV ψ f) p μX ≤ eLpNorm ψ p' μV * eLpNorm f p (μX.prod μV) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hpr : 1 ≤ p.toReal := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono hptop hp1
  have hpr0 : 0 < p.toReal := zero_lt_one.trans_le hpr
  have hM : AEStronglyMeasurable (velocityMoment μV ψ f) μX :=
    (hψ.comp_snd.smul hf).integral_prod_right'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hM,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hf]
  have hae : ∀ᵐ x ∂μX,
      ‖velocityMoment μV ψ f x‖ₑ ^ p.toReal ≤
        eLpNorm ψ p' μV ^ p.toReal * ∫⁻ v, ‖f (x, v)‖ₑ ^ p.toReal ∂μV := by
    filter_upwards [hf.prodMk_left] with x hfx
    calc ‖velocityMoment μV ψ f x‖ₑ ^ p.toReal
        ≤ (eLpNorm ψ p' μV * eLpNorm (fun v ↦ f (x, v)) p μV) ^ p.toReal :=
          ENNReal.rpow_le_rpow (enorm_velocityMoment_le μV ψ f x p' p) hpr0.le
      _ = eLpNorm ψ p' μV ^ p.toReal * eLpNorm (fun v ↦ f (x, v)) p μV ^ p.toReal :=
          ENNReal.mul_rpow_of_nonneg _ _ hpr0.le
      _ = eLpNorm ψ p' μV ^ p.toReal * ∫⁻ v, ‖f (x, v)‖ₑ ^ p.toReal ∂μV := by
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hfx,
            ← ENNReal.rpow_mul, one_div_mul_cancel hpr0.ne', ENNReal.rpow_one]
  have hmeas_inner : AEMeasurable (fun x ↦ ∫⁻ v, ‖f (x, v)‖ₑ ^ p.toReal ∂μV) μX :=
    (hf.eNorm.pow_const p.toReal).lintegral_prod_right'
  calc (∫⁻ x, ‖velocityMoment μV ψ f x‖ₑ ^ p.toReal ∂μX) ^ (1 / p.toReal)
      ≤ (∫⁻ x, eLpNorm ψ p' μV ^ p.toReal * ∫⁻ v, ‖f (x, v)‖ₑ ^ p.toReal ∂μV ∂μX) ^
          (1 / p.toReal) :=
        ENNReal.rpow_le_rpow (lintegral_mono_ae hae) (one_div_nonneg.2 hpr0.le)
    _ = (eLpNorm ψ p' μV ^ p.toReal * ∫⁻ z, ‖f z‖ₑ ^ p.toReal ∂(μX.prod μV)) ^ (1 / p.toReal) := by
        rw [lintegral_const_mul'' _ hmeas_inner, lintegral_prod _ (hf.eNorm.pow_const p.toReal)]
    _ = eLpNorm ψ p' μV * (∫⁻ z, ‖f z‖ₑ ^ p.toReal ∂(μX.prod μV)) ^ (1 / p.toReal) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hpr0.le),
          ← ENNReal.rpow_mul, mul_one_div_cancel hpr0.ne', ENNReal.rpow_one]

/-- **Dual `L^1_v(L^p_x) → L^p_x` Minkowski velocity bound** under scalar-norm product
a.e.-measurability: on `s`-finite measure spaces `(X, μX)` and `(V, μV)` with `1 ≤ p < ∞`, if
`velocityMoment μV ψ f` is `μX`-a.e. strongly measurable and `(x, v) ↦ ‖ψ v‖ₑ * ‖f (x, v)‖ₑ` is
`(μX.prod μV)`-a.e. measurable, then `eLpNorm (velocityMoment μV ψ f) p μX` is at most
`∫⁻ v, ‖ψ v‖ₑ * eLpNorm (fun x ↦ f (x, v)) p μX ∂μV`. -/
theorem eLpNorm_velocityMoment_le_lintegral_of_aemeasurable {μX : Measure X} {μV : Measure V}
    [SFinite μX] [SFinite μV] {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ∞)
    {ψ : V → 𝕜} {f : X × V → F} (hM : AEStronglyMeasurable (velocityMoment μV ψ f) μX)
    (hψf : AEMeasurable (fun z : X × V ↦ ‖ψ z.2‖ₑ * ‖f z‖ₑ) (μX.prod μV)) :
    eLpNorm (velocityMoment μV ψ f) p μX ≤
      ∫⁻ v, ‖ψ v‖ₑ * eLpNorm (fun x ↦ f (x, v)) p μX ∂μV := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hpr : 1 ≤ p.toReal := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono hptop hp1
  have hpr0 : 0 < p.toReal := zero_lt_one.trans_le hpr
  have hG : AEMeasurable (Function.uncurry fun x v ↦ ‖ψ v‖ₑ * ‖f (x, v)‖ₑ) (μX.prod μV) := hψf
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hM]
  calc (∫⁻ x, ‖velocityMoment μV ψ f x‖ₑ ^ p.toReal ∂μX) ^ (1 / p.toReal)
      ≤ (∫⁻ x, (∫⁻ v, ‖ψ v‖ₑ * ‖f (x, v)‖ₑ ∂μV) ^ p.toReal ∂μX) ^ (1 / p.toReal) := by
        gcongr with x
        simpa only [velocityMoment_apply, eNorm_smul] using
          eNorm_integral_le_lintegral_eNorm (fun v ↦ ψ v • f (x, v))
    _ ≤ ∫⁻ v, (∫⁻ x, (‖ψ v‖ₑ * ‖f (x, v)‖ₑ) ^ p.toReal ∂μX) ^ (1 / p.toReal) ∂μV :=
        TauCeti.lintegral_Lp_lintegral_le hG hpr
    _ ≤ ∫⁻ v, ‖ψ v‖ₑ * eLpNorm (fun x ↦ f (x, v)) p μX ∂μV := by
        refine lintegral_mono fun v ↦ ?_
        by_cases hfv : AEStronglyMeasurable (fun x ↦ f (x, v)) μX
        · rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hfv]
          have h1 : ∀ x, (‖ψ v‖ₑ * ‖f (x, v)‖ₑ) ^ p.toReal =
              ‖ψ v‖ₑ ^ p.toReal * ‖f (x, v)‖ₑ ^ p.toReal :=
            fun _ ↦ ENNReal.mul_rpow_of_nonneg _ _ hpr0.le
          simp_rw [h1]
          rw [lintegral_const_mul'' _ (hfv.eNorm.pow_const _),
            ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hpr0.le),
            ← ENNReal.rpow_mul, mul_one_div_cancel hpr0.ne', ENNReal.rpow_one]
        · rw [eLpNorm_of_not_aestronglyMeasurable hfv]
          rcases eq_or_ne ‖ψ v‖ₑ 0 with hψ0 | hψ0
          · have h2 : ∀ x, (‖ψ v‖ₑ * ‖f (x, v)‖ₑ) ^ p.toReal = 0 := by
              intro x
              rw [hψ0, zero_mul, ENNReal.zero_rpow_of_pos hpr0]
            simp [h2, hpr0]
          · rw [ENNReal.mul_top hψ0]
            exact le_top

/-- **Dual `L^1_v(L^p_x) → L^p_x` Minkowski velocity bound**: on `s`-finite measure spaces
`(X, μX)` and `(V, μV)` with `1 ≤ p < ∞`, if `(x, v) ↦ ψ v • f (x, v)` is
`(μX.prod μV)`-a.e. strongly measurable, then `eLpNorm (velocityMoment μV ψ f) p μX` is at most
`∫⁻ v, ‖ψ v‖ₑ * eLpNorm (fun x ↦ f (x, v)) p μX ∂μV`. -/
theorem eLpNorm_velocityMoment_le_lintegral {μX : Measure X} {μV : Measure V}
    [SFinite μX] [SFinite μV] {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ∞)
    {ψ : V → 𝕜} {f : X × V → F}
    (hψf : AEStronglyMeasurable (fun z : X × V ↦ ψ z.2 • f z) (μX.prod μV)) :
    eLpNorm (velocityMoment μV ψ f) p μX ≤
      ∫⁻ v, ‖ψ v‖ₑ * eLpNorm (fun x ↦ f (x, v)) p μX ∂μV := by
  refine eLpNorm_velocityMoment_le_lintegral_of_aemeasurable hp1 hptop hψf.integral_prod_right' ?_
  simpa only [eNorm_smul] using hψf.eNorm

end GlobalStaticBounds

/-! ### Sublevel measure growth and Lions–Perthame kinetic interpolation -/

section SublevelGrowth

variable {V : Type*} [MeasurableSpace V]

/-- A nonnegative velocity weight `w : V → ℝ≥0∞` **has sublevel growth** of exponent `β > 0` and
constant `C₀ > 0` on `(V, μV)` if `w` is measurable and every positive sublevel set satisfies
`μV {v | w v ≤ ENNReal.ofReal R} ≤ ENNReal.ofReal C₀ * ENNReal.ofReal R ^ β`. -/
def HasSublevelGrowth (w : V → ℝ≥0∞) (β C₀ : ℝ) (μV : Measure V) : Prop :=
  0 < β ∧ 0 < C₀ ∧ Measurable w ∧
    ∀ R : ℝ, 0 < R → μV {v : V | w v ≤ ENNReal.ofReal R} ≤ ENNReal.ofReal C₀ * ENNReal.ofReal R ^ β

/-- Definitional equality for `HasSublevelGrowth`. -/
theorem hasSublevelGrowth_def (w : V → ℝ≥0∞) (β C₀ : ℝ) (μV : Measure V) :
    HasSublevelGrowth w β C₀ μV =
      (0 < β ∧ 0 < C₀ ∧ Measurable w ∧
        ∀ R : ℝ, 0 < R →
          μV {v : V | w v ≤ ENNReal.ofReal R} ≤ ENNReal.ofReal C₀ * ENNReal.ofReal R ^ β) :=
  rfl

/-- Characterization of `HasSublevelGrowth` as positivity of `β` and `C₀`, measurability of
`w`, and the sublevel measure bound for every `0 < R`. -/
@[grind =]
theorem hasSublevelGrowth_iff {w : V → ℝ≥0∞} {β C₀ : ℝ} {μV : Measure V} :
    HasSublevelGrowth w β C₀ μV ↔
      0 < β ∧ 0 < C₀ ∧ Measurable w ∧
        ∀ R : ℝ, 0 < R →
          μV {v : V | w v ≤ ENNReal.ofReal R} ≤ ENNReal.ofReal C₀ * ENNReal.ofReal R ^ β :=
  Iff.rfl

/-- Sublevel measure growth entails a strictly positive growth exponent `0 < β`. -/
theorem HasSublevelGrowth.beta_pos {w : V → ℝ≥0∞} {β C₀ : ℝ} {μV : Measure V}
    (hw : HasSublevelGrowth w β C₀ μV) : 0 < β :=
  hw.1

/-- Sublevel measure growth entails a strictly positive sublevel constant `0 < C₀`. -/
theorem HasSublevelGrowth.const_pos {w : V → ℝ≥0∞} {β C₀ : ℝ} {μV : Measure V}
    (hw : HasSublevelGrowth w β C₀ μV) : 0 < C₀ :=
  hw.2.1

/-- A velocity weight with sublevel growth is measurable. -/
theorem HasSublevelGrowth.measurable {w : V → ℝ≥0∞} {β C₀ : ℝ} {μV : Measure V}
    (hw : HasSublevelGrowth w β C₀ μV) : Measurable w :=
  hw.2.2.1

/-- Sublevel measure bound `μV {v | w v ≤ ENNReal.ofReal R} ≤ C₀ * R ^ β` for `0 < R`. -/
theorem HasSublevelGrowth.measure_le {w : V → ℝ≥0∞} {β C₀ : ℝ} {μV : Measure V}
    (hw : HasSublevelGrowth w β C₀ μV) {R : ℝ} (hR : 0 < R) :
    μV {v : V | w v ≤ ENNReal.ofReal R} ≤ ENNReal.ofReal C₀ * ENNReal.ofReal R ^ β :=
  hw.2.2.2 R hR

/-- Monotonicity of `HasSublevelGrowth` in the sublevel constant `C₀ ≤ C₁`. -/
theorem HasSublevelGrowth.mono_const {w : V → ℝ≥0∞} {β C₀ C₁ : ℝ} {μV : Measure V}
    (hw : HasSublevelGrowth w β C₀ μV) (hC : C₀ ≤ C₁) :
    HasSublevelGrowth w β C₁ μV :=
  ⟨hw.beta_pos, hw.const_pos.trans_le hC, hw.measurable, fun _ hR ↦
    (hw.measure_le hR).trans (by gcongr)⟩

/-- The sharp **Lions–Perthame interpolation constant** `(1 + β) * β ^ (-(β / (β + 1)))`. -/
noncomputable def lionsPerthameConst (β : ℝ) : ℝ :=
  (1 + β) * β ^ (-(β / (β + 1)))

/-- Definitional equality for `lionsPerthameConst`. -/
theorem lionsPerthameConst_def (β : ℝ) :
    lionsPerthameConst β = (1 + β) * β ^ (-(β / (β + 1))) :=
  rfl

/-- For `0 < β`, the sharp Lions–Perthame constant `lionsPerthameConst β` is strictly positive. -/
theorem lionsPerthameConst_pos {β : ℝ} (hβ : 0 < β) : 0 < lionsPerthameConst β :=
  mul_pos (by linarith) (Real.rpow_pos_of_pos hβ _)

/-- **Lions–Perthame velocity threshold decomposition**: if `w` has sublevel growth `(β, C₀)` on
`(V, μV)` and `g : V → ℝ≥0∞` is `μV`-a.e. measurable and `μV`-a.e. bounded by `M ≠ ∞`, then for
every threshold `0 < R`, splitting `V` at `{v | w v ≤ R}` bounds `∫⁻ v, g v ∂μV` by
`C₀ * M * R ^ β + R⁻¹ * ∫⁻ v, w v * g v ∂μV`. -/
theorem HasSublevelGrowth.lintegral_le_add_inv_mul {w : V → ℝ≥0∞} {β C₀ : ℝ} {μV : Measure V}
    (hw : HasSublevelGrowth w β C₀ μV) {g : V → ℝ≥0∞} (hg : AEMeasurable g μV)
    {M : ℝ≥0∞} (hM : M ≠ ∞) (hgM : ∀ᵐ v ∂μV, g v ≤ M) {R : ℝ} (hR : 0 < R) :
    ∫⁻ v, g v ∂μV ≤
      ENNReal.ofReal C₀ * M * ENNReal.ofReal R ^ β +
        (ENNReal.ofReal R)⁻¹ * ∫⁻ v, w v * g v ∂μV := by
  set A : Set V := {v : V | w v ≤ ENNReal.ofReal R}
  have hA : MeasurableSet A := hw.measurable measurableSet_Iic
  have hgM' : ∀ᵐ v ∂μV, g v ≤ ENNReal.ofReal M.toReal := by
    filter_upwards [hgM] with v hv
    rwa [ENNReal.ofReal_toReal hM]
  rw [← lintegral_add_compl g hA]
  have h1 : ∫⁻ v in A, g v ∂μV ≤ ENNReal.ofReal C₀ * M * ENNReal.ofReal R ^ β := by
    calc ∫⁻ v in A, g v ∂μV
        ≤ ∫⁻ _ in A, ENNReal.ofReal M.toReal ∂μV :=
          setLIntegral_mono_ae' hA (hgM'.mono fun _ hv _ ↦ hv)
      _ = M * μV A := by rw [setLIntegral_const, ENNReal.ofReal_toReal hM]
      _ ≤ M * (ENNReal.ofReal C₀ * ENNReal.ofReal R ^ β) := by gcongr; exact hw.measure_le hR
      _ = ENNReal.ofReal C₀ * M * ENNReal.ofReal R ^ β := by ac_rfl
  have hR0 : ENNReal.ofReal R ≠ 0 := (ENNReal.ofReal_pos.2 hR).ne'
  have hRtop : ENNReal.ofReal R ≠ ∞ := ENNReal.ofReal_ne_top
  have h2 : ∫⁻ v in Aᶜ, g v ∂μV ≤ (ENNReal.ofReal R)⁻¹ * ∫⁻ v, w v * g v ∂μV := by
    rw [← lintegral_const_mul'' (ENNReal.ofReal R)⁻¹
      (f := fun v ↦ w v * g v) (hw.measurable.aemeasurable.mul hg)]
    refine (setLIntegral_mono' hA.compl fun v hv ↦ ?_).trans (setLIntegral_le_lintegral _ _)
    have hwR : ENNReal.ofReal R ≤ w v := le_of_lt (not_le.1 hv)
    calc g v = ((ENNReal.ofReal R)⁻¹ * ENNReal.ofReal R) * g v := by
          rw [ENNReal.inv_mul_cancel hR0 hRtop, one_mul]
      _ ≤ ((ENNReal.ofReal R)⁻¹ * w v) * g v := by gcongr
      _ = (ENNReal.ofReal R)⁻¹ * (w v * g v) := mul_assoc _ _ _
  exact add_le_add h1 h2

private lemma lionsPerthame_opt_identity {β C m k : ℝ}
    (hβ : 0 < β) (hC : 0 < C) (hm : 0 < m) (hk : 0 < k) :
    let R := (k / (β * C * m)) ^ (1 / (β + 1))
    C * m * R ^ β + R⁻¹ * k =
      lionsPerthameConst β * C ^ (1 / (β + 1)) * m ^ (1 / (β + 1)) * k ^ (β / (β + 1)) := by
  intro R
  have hCm : 0 < C * m := mul_pos hC hm
  have hβCm : 0 < β * C * m := mul_pos (mul_pos hβ hC) hm
  have hquot : 0 < k / (β * C * m) := div_pos hk hβCm
  have hR_beta : R ^ β = (k / (β * C * m)) ^ (β / (β + 1)) := by
    rw [← Real.rpow_mul hquot.le, one_div_mul_eq_div]
  have hR_inv : R⁻¹ = (β * C * m / k) ^ (1 / (β + 1)) := by
    rw [← Real.inv_rpow hquot.le, inv_div]
  have ht1 : C * m * R ^ β =
      β ^ (-(β / (β + 1))) * (C * m) ^ (1 / (β + 1)) * k ^ (β / (β + 1)) := by
    rw [hR_beta, Real.div_rpow hk.le hβCm.le, mul_assoc β C m, Real.mul_rpow hβ.le hCm.le]
    have hcm_exp : C * m / (C * m) ^ (β / (β + 1)) = (C * m) ^ (1 / (β + 1)) := by
      nth_rw 1 [← Real.rpow_one (C * m)]
      rw [← Real.rpow_sub hCm]
      congr 1
      field_simp
      ring
    have hbeta_inv : (β ^ (β / (β + 1)))⁻¹ = β ^ (-(β / (β + 1))) :=
      (Real.rpow_neg hβ.le _).symm
    calc C * m * (k ^ (β / (β + 1)) / (β ^ (β / (β + 1)) * (C * m) ^ (β / (β + 1))))
        = (β ^ (β / (β + 1)))⁻¹ * (C * m / (C * m) ^ (β / (β + 1))) * k ^ (β / (β + 1)) := by
          ring
      _ = β ^ (-(β / (β + 1))) * (C * m) ^ (1 / (β + 1)) * k ^ (β / (β + 1)) := by
          rw [hbeta_inv, hcm_exp]
  have ht2 : R⁻¹ * k =
      β ^ (1 / (β + 1)) * (C * m) ^ (1 / (β + 1)) * k ^ (β / (β + 1)) := by
    rw [hR_inv, Real.div_rpow hβCm.le hk.le, mul_assoc β C m, Real.mul_rpow hβ.le hCm.le]
    have hk_exp : k / k ^ (1 / (β + 1)) = k ^ (β / (β + 1)) := by
      nth_rw 1 [← Real.rpow_one k]
      rw [← Real.rpow_sub hk]
      congr 1
      field_simp
      ring
    calc β ^ (1 / (β + 1)) * (C * m) ^ (1 / (β + 1)) / k ^ (1 / (β + 1)) * k
        = β ^ (1 / (β + 1)) * (C * m) ^ (1 / (β + 1)) * (k / k ^ (1 / (β + 1))) := by ring
      _ = β ^ (1 / (β + 1)) * (C * m) ^ (1 / (β + 1)) * k ^ (β / (β + 1)) := by rw [hk_exp]
  have hbeta_sum : β ^ (-(β / (β + 1))) + β ^ (1 / (β + 1)) = lionsPerthameConst β := by
    rw [lionsPerthameConst_def, add_mul, one_mul]
    congr 1
    calc β ^ (1 / (β + 1)) = β ^ (1 + -(β / (β + 1))) := by
          congr 1; field_simp; ring
      _ = β ^ (1 : ℝ) * β ^ (-(β / (β + 1))) := Real.rpow_add hβ 1 _
      _ = β * β ^ (-(β / (β + 1))) := by rw [Real.rpow_one]
  rw [ht1, ht2, ← add_mul, ← add_mul, hbeta_sum, Real.mul_rpow hC.le hm.le, mul_assoc, mul_assoc]
  ring

/-- **Sharp Lions–Perthame kinetic moment interpolation inequality**: if `w` has sublevel growth
`(β, C₀)` on `(V, μV)` and `g : V → ℝ≥0∞` is `μV`-a.e. measurable and `μV`-a.e. bounded by
`M ≠ ∞`, optimizing the threshold `R > 0` yields
`∫⁻ v, g v ∂μV ≤ Λ_β * C₀ ^ (1 / (β + 1)) * M ^ (1 / (β + 1)) * (∫⁻ w * g) ^ (β / (β + 1))`. -/
theorem HasSublevelGrowth.lintegral_le_lionsPerthame {w : V → ℝ≥0∞} {β C₀ : ℝ} {μV : Measure V}
    (hw : HasSublevelGrowth w β C₀ μV) {g : V → ℝ≥0∞} (hg : AEMeasurable g μV)
    {M : ℝ≥0∞} (hM : M ≠ ∞) (hgM : ∀ᵐ v ∂μV, g v ≤ M) :
    ∫⁻ v, g v ∂μV ≤
      ENNReal.ofReal (lionsPerthameConst β) * ENNReal.ofReal C₀ ^ (1 / (β + 1)) *
        M ^ (1 / (β + 1)) * (∫⁻ v, w v * g v ∂μV) ^ (β / (β + 1)) := by
  have hβ : 0 < β := hw.beta_pos
  have hC : 0 < C₀ := hw.const_pos
  have hβ1 : 0 < β + 1 := by linarith
  have he2 : 0 < β / (β + 1) := div_pos hβ hβ1
  have hΛ : 0 < lionsPerthameConst β := lionsPerthameConst_pos hβ
  rcases eq_or_ne M 0 with rfl | hM0
  · have hg0 : g =ᵐ[μV] 0 := hgM.mono fun _ hv ↦ nonpos_iff_eq_zero.1 hv
    simp [lintegral_congr_ae hg0]
  set K := ∫⁻ v, w v * g v ∂μV
  rcases eq_or_ne K 0 with hK0 | hK0
  · have hle : ∀ R : ℝ, 0 < R → ∫⁻ v, g v ∂μV ≤ ENNReal.ofReal C₀ * M * ENNReal.ofReal R ^ β := by
      intro R hR
      simpa [K, hK0] using hw.lintegral_le_add_inv_mul hg hM hgM hR
    have htend : Tendsto (fun n : ℕ ↦
        ENNReal.ofReal C₀ * M * ENNReal.ofReal ((1 : ℝ) / ((n : ℝ) + 1)) ^ β)
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h1 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((1 : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        simpa using ENNReal.tendsto_ofReal h0
      have h2 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((1 : ℝ) / ((n : ℝ) + 1)) ^ β)
          atTop (𝓝 (0 ^ β)) :=
        (ENNReal.continuous_rpow_const.tendsto 0).comp h1
      rw [ENNReal.zero_rpow_of_pos hβ] at h2
      have hCM : ENNReal.ofReal C₀ * M ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM
      simpa using ENNReal.Tendsto.const_mul h2 (Or.inr hCM)
    have hg_zero : ∫⁻ v, g v ∂μV ≤ 0 :=
      ge_of_tendsto htend (Eventually.of_forall fun n ↦ hle _ (by positivity))
    simp [nonpos_iff_eq_zero.1 hg_zero]
  rcases eq_or_ne K ∞ with hKtop | hKtop
  · have hpos1 : ENNReal.ofReal (lionsPerthameConst β) ≠ 0 := (ENNReal.ofReal_pos.2 hΛ).ne'
    have hpos2 : ENNReal.ofReal C₀ ^ (1 / (β + 1)) ≠ 0 :=
      (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hC) ENNReal.ofReal_ne_top).ne'
    have hpos3 : M ^ (1 / (β + 1)) ≠ 0 :=
      (ENNReal.rpow_pos (pos_iff_ne_zero.2 hM0) hM).ne'
    have hcoef : ENNReal.ofReal (lionsPerthameConst β) * ENNReal.ofReal C₀ ^ (1 / (β + 1)) *
        M ^ (1 / (β + 1)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hpos1 hpos2) hpos3
    rw [hKtop, ENNReal.top_rpow_of_pos he2, ENNReal.mul_top hcoef]
    exact le_top
  set m := M.toReal
  set k := K.toReal
  have hm_pos : 0 < m := ENNReal.toReal_pos hM0 hM
  have hk_pos : 0 < k := ENNReal.toReal_pos hK0 hKtop
  set R : ℝ := (k / (β * C₀ * m)) ^ (1 / (β + 1))
  have hR_pos : 0 < R := Real.rpow_pos_of_pos (div_pos hk_pos (by positivity)) _
  calc ∫⁻ v, g v ∂μV
      ≤ ENNReal.ofReal C₀ * M * ENNReal.ofReal R ^ β + (ENNReal.ofReal R)⁻¹ * K :=
        hw.lintegral_le_add_inv_mul hg hM hgM hR_pos
    _ = ENNReal.ofReal (C₀ * m * R ^ β + R⁻¹ * k) := by
        have hM_eq : M = ENNReal.ofReal m := (ENNReal.ofReal_toReal hM).symm
        have hK_eq : K = ENNReal.ofReal k := (ENNReal.ofReal_toReal hKtop).symm
        rw [hM_eq, hK_eq, ENNReal.ofReal_rpow_of_pos hR_pos,
          ← ENNReal.ofReal_inv_of_pos hR_pos,
          ← ENNReal.ofReal_mul hC.le, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (inv_nonneg.2 hR_pos.le),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ = ENNReal.ofReal (lionsPerthameConst β * C₀ ^ (1 / (β + 1)) *
          m ^ (1 / (β + 1)) * k ^ (β / (β + 1))) := by
        rw [lionsPerthame_opt_identity hβ hC hm_pos hk_pos]
    _ = ENNReal.ofReal (lionsPerthameConst β) * ENNReal.ofReal C₀ ^ (1 / (β + 1)) *
          M ^ (1 / (β + 1)) * K ^ (β / (β + 1)) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul hΛ.le,
          ← ENNReal.ofReal_rpow_of_pos hC,
          ← ENNReal.ofReal_rpow_of_pos hm_pos, ENNReal.ofReal_toReal hM,
          ← ENNReal.ofReal_rpow_of_pos hk_pos, ENNReal.ofReal_toReal hKtop]

end SublevelGrowth

/-! ### Macroscopic spatial `L^{(β + 1) / β}` integrability gain -/

section SpatialIntegrabilityGain

variable {X V F : Type*} [MeasurableSpace X] [MeasurableSpace V]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Macroscopic spatial `L^{(β + 1) / β}` integrability gain**: for a measure space `(X, μX)` and
an `s`-finite measure space `(V, μV)`, if `w` has sublevel growth `(β, C₀)` on `(V, μV)` and
`f : X × V → F` is `(μX.prod μV)`-a.e. strongly measurable with `eLpNorm f ∞ (μX.prod μV) ≠ ∞`,
then the macroscopic velocity density `velocityDensity μV f` belongs to `L^{(β + 1) / β}(μX)`
whenever the weighted kinetic moment is finite, with quantitative bound interpolated between `L^∞`
and the `w`-moment. -/
theorem HasSublevelGrowth.eLpNorm_velocityDensity_le {μX : Measure X} {μV : Measure V}
    [SFinite μV] {w : V → ℝ≥0∞} {β C₀ : ℝ}
    (hw : HasSublevelGrowth w β C₀ μV) {f : X × V → F}
    (hf : AEStronglyMeasurable f (μX.prod μV)) (hftop : eLpNorm f ∞ (μX.prod μV) ≠ ∞) :
    eLpNorm (velocityDensity μV f) (ENNReal.ofReal ((β + 1) / β)) μX ≤
      ENNReal.ofReal (lionsPerthameConst β) * ENNReal.ofReal C₀ ^ (1 / (β + 1)) *
        eLpNorm f ∞ (μX.prod μV) ^ (1 / (β + 1)) *
        (∫⁻ z, w z.2 * ‖f z‖ₑ ∂(μX.prod μV)) ^ (β / (β + 1)) := by
  have hβ : 0 < β := hw.beta_pos
  have hβ1 : 0 < β + 1 := by linarith
  set pReal : ℝ := (β + 1) / β
  have hpReal_pos : 0 < pReal := div_pos hβ1 hβ
  set p : ℝ≥0∞ := ENNReal.ofReal pReal
  have hp0 : p ≠ 0 := (ENNReal.ofReal_pos.2 hpReal_pos).ne'
  have hptop : p ≠ ∞ := ENNReal.ofReal_ne_top
  have hp_toReal : p.toReal = pReal := ENNReal.toReal_ofReal hpReal_pos.le
  have hρ : AEStronglyMeasurable (velocityDensity μV f) μX := hf.integral_prod_right'
  set M := eLpNorm f ∞ (μX.prod μV)
  have hf_ae : ∀ᵐ z ∂(μX.prod μV), ‖f z‖ₑ ≤ M := by
    filter_upwards [eNorm_ae_le_eLpNormEssSup f (μX.prod μV)] with z hz
    rwa [← eLpNorm_exponent_top hf] at hz
  set A_coef := ENNReal.ofReal (lionsPerthameConst β) * ENNReal.ofReal C₀ ^ (1 / (β + 1)) *
    M ^ (1 / (β + 1))
  have hexp_mul : β / (β + 1) * pReal = 1 := by
    dsimp only [pReal]
    field_simp
  have hae : ∀ᵐ x ∂μX,
      ‖velocityDensity μV f x‖ₑ ^ pReal ≤
        A_coef ^ pReal * ∫⁻ v, w v * ‖f (x, v)‖ₑ ∂μV := by
    filter_upwards [hf.prodMk_left, Measure.ae_ae_of_ae_prod hf_ae] with x hfx hMx
    have hstep1 : ‖velocityDensity μV f x‖ₑ ≤ ∫⁻ v, ‖f (x, v)‖ₑ ∂μV :=
      eNorm_integral_le_lintegral_eNorm _
    have hstep2 : ∫⁻ v, ‖f (x, v)‖ₑ ∂μV ≤
        A_coef * (∫⁻ v, w v * ‖f (x, v)‖ₑ ∂μV) ^ (β / (β + 1)) :=
      hw.lintegral_le_lionsPerthame hfx.eNorm hftop hMx
    calc ‖velocityDensity μV f x‖ₑ ^ pReal
        ≤ (A_coef * (∫⁻ v, w v * ‖f (x, v)‖ₑ ∂μV) ^ (β / (β + 1))) ^ pReal :=
          ENNReal.rpow_le_rpow (hstep1.trans hstep2) hpReal_pos.le
      _ = A_coef ^ pReal *
            ((∫⁻ v, w v * ‖f (x, v)‖ₑ ∂μV) ^ (β / (β + 1))) ^ pReal :=
          ENNReal.mul_rpow_of_nonneg _ _ hpReal_pos.le
      _ = A_coef ^ pReal * ∫⁻ v, w v * ‖f (x, v)‖ₑ ∂μV := by
          rw [← ENNReal.rpow_mul, hexp_mul, ENNReal.rpow_one]
  have hwf_meas : AEMeasurable (fun z : X × V ↦ w z.2 * ‖f z‖ₑ) (μX.prod μV) :=
    (hw.measurable.comp measurable_snd).aemeasurable.mul hf.eNorm
  have hinner_meas : AEMeasurable (fun x ↦ ∫⁻ v, w v * ‖f (x, v)‖ₑ ∂μV) μX :=
    hwf_meas.lintegral_prod_right'
  have hinv_pReal : 1 / pReal = β / (β + 1) := one_div_div (β + 1) β
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hρ, hp_toReal]
  calc (∫⁻ x, ‖velocityDensity μV f x‖ₑ ^ pReal ∂μX) ^ (1 / pReal)
      ≤ (∫⁻ x, A_coef ^ pReal * ∫⁻ v, w v * ‖f (x, v)‖ₑ ∂μV ∂μX) ^ (1 / pReal) :=
        ENNReal.rpow_le_rpow (lintegral_mono_ae hae) (one_div_nonneg.2 hpReal_pos.le)
    _ = (A_coef ^ pReal * ∫⁻ z, w z.2 * ‖f z‖ₑ ∂(μX.prod μV)) ^ (1 / pReal) := by
        rw [lintegral_const_mul'' _ hinner_meas, lintegral_prod _ hwf_meas]
    _ = A_coef * (∫⁻ z, w z.2 * ‖f z‖ₑ ∂(μX.prod μV)) ^ (β / (β + 1)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hpReal_pos.le),
          ← ENNReal.rpow_mul, mul_one_div_cancel hpReal_pos.ne', ENNReal.rpow_one, hinv_pReal]

end SpatialIntegrabilityGain

/-! ### Homogeneous kinetic energy weights on finite-dimensional normed spaces -/

section EuclideanKineticEnergy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

/-- On a nontrivial finite-dimensional Borel real normed space `E` of dimension
`d = Module.finrank ℝ E` equipped with an additive Haar measure `μE`, for every `0 < α` the
homogeneous kinetic weight `v ↦ ‖v‖ₑ ^ α` has sublevel growth of exponent `d / α` and constant
`μE.real (Metric.closedBall 0 1)`. -/
theorem hasSublevelGrowth_enorm_rpow (μE : Measure E) [μE.IsAddHaarMeasure]
    {α : ℝ} (hα : 0 < α) :
    HasSublevelGrowth (fun v : E ↦ ‖v‖ₑ ^ α) ((Module.finrank ℝ E : ℝ) / α)
      (μE.real (Metric.closedBall 0 1)) μE := by
  have hd_pos : 0 < Module.finrank ℝ E := Module.finrank_pos
  have hdr_pos : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.2 hd_pos
  have hβ_pos : 0 < (Module.finrank ℝ E : ℝ) / α := div_pos hdr_pos hα
  have hball_pos : 0 < μE (Metric.closedBall (0 : E) 1) :=
    Metric.measure_closedBall_pos μE 0 zero_lt_one
  have hball_lt_top : μE (Metric.closedBall (0 : E) 1) < ∞ :=
    (isCompact_closedBall (0 : E) 1).measure_lt_top
  have hC_pos : 0 < μE.real (Metric.closedBall (0 : E) 1) :=
    ENNReal.toReal_pos hball_pos.ne' hball_lt_top.ne
  refine ⟨hβ_pos, hC_pos, measurable_id.eNorm.pow_const α, fun R hR ↦ ?_⟩
  have hRα_pos : 0 < R ^ (1 / α) := Real.rpow_pos_of_pos hR _
  have hsub : {v : E | ‖v‖ₑ ^ α ≤ ENNReal.ofReal R} = Metric.closedBall 0 (R ^ (1 / α)) := by
    ext v
    simp only [Set.mem_ofPred, Metric.mem_closedBall, dist_zero_right]
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg v) hα.le,
      ENNReal.ofReal_le_ofReal_iff hR.le]
    exact ⟨fun hv ↦ by
        calc ‖v‖ = (‖v‖ ^ α) ^ (1 / α) := by
              rw [← Real.rpow_mul (norm_nonneg v), mul_one_div_cancel hα.ne', Real.rpow_one]
          _ ≤ R ^ (1 / α) := Real.rpow_le_rpow (by positivity) hv (by positivity),
      fun hv ↦ by
        calc ‖v‖ ^ α ≤ (R ^ (1 / α)) ^ α := Real.rpow_le_rpow (norm_nonneg v) hv hα.le
          _ = R := by rw [← Real.rpow_mul hR.le, one_div_mul_cancel hα.ne', Real.rpow_one]⟩
  rw [hsub, μE.addHaar_closedBall' 0 hRα_pos.le,
    ofReal_measureReal hball_lt_top.ne, mul_comm,
    ENNReal.ofReal_rpow_of_pos hR, ← Real.rpow_natCast,
    ← Real.rpow_mul hR.le, one_div_mul_eq_div]

/-- Specialization of `hasSublevelGrowth_enorm_rpow` to the classical quadratic kinetic energy
weight `v ↦ ‖v‖ₑ ^ (2 : ℝ)`, yielding sublevel growth exponent `d / 2`. -/
theorem hasSublevelGrowth_enorm_sq (μE : Measure E) [μE.IsAddHaarMeasure] :
    HasSublevelGrowth (fun v : E ↦ ‖v‖ₑ ^ (2 : ℝ)) ((Module.finrank ℝ E : ℝ) / 2)
      (μE.real (Metric.closedBall 0 1)) μE :=
  hasSublevelGrowth_enorm_rpow μE zero_lt_two

/-- **Classical `L^{(d + 2) / d}` macroscopic kinetic energy interpolation**: on a spatial measure
space `(X, μX)` and a nontrivial `d`-dimensional real normed velocity space `(E, μE)` with additive
Haar measure, bounding `f` in `L^∞(μX × μE)` and against the quadratic kinetic energy weight
`‖v‖ₑ ^ (2 : ℝ)` controls `velocityDensity μE f` in `L^{(d + 2) / d}(μX)`. -/
theorem eLpNorm_velocityDensity_le_of_enorm_sq {X F : Type*} [MeasurableSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μX : Measure X}
    (μE : Measure E) [μE.IsAddHaarMeasure] {f : X × E → F}
    (hf : AEStronglyMeasurable f (μX.prod μE)) (hftop : eLpNorm f ∞ (μX.prod μE) ≠ ∞) :
    let d : ℝ := Module.finrank ℝ E
    eLpNorm (velocityDensity μE f) (ENNReal.ofReal ((d + 2) / d)) μX ≤
      ENNReal.ofReal (lionsPerthameConst (d / 2)) *
        ENNReal.ofReal (μE.real (Metric.closedBall 0 1)) ^ (2 / (d + 2)) *
        eLpNorm f ∞ (μX.prod μE) ^ (2 / (d + 2)) *
        (∫⁻ z, ‖z.2‖ₑ ^ (2 : ℝ) * ‖f z‖ₑ ∂(μX.prod μE)) ^ (d / (d + 2)) := by
  intro d
  have hd_pos : 0 < d := Nat.cast_pos.2 Module.finrank_pos
  have hd2_pos : 0 < d + 2 := by linarith
  have hp_eq : (d / 2 + 1) / (d / 2) = (d + 2) / d := by field_simp
  have he1_eq : 1 / (d / 2 + 1) = 2 / (d + 2) := by field_simp
  have he2_eq : (d / 2) / (d / 2 + 1) = d / (d + 2) := by field_simp
  have hbound := (hasSublevelGrowth_enorm_sq μE).eLpNorm_velocityDensity_le hf hftop
  rwa [hp_eq, he1_eq, he2_eq] at hbound

/-- **Three-dimensional `L^{5 / 3}` macroscopic kinetic energy interpolation**: when
`Module.finrank ℝ E = 3`, `L^∞` and quadratic kinetic energy bounds control the macroscopic
velocity density in `L^{5 / 3}(μX)`. -/
theorem eLpNorm_velocityDensity_five_thirds_le {X F : Type*} [MeasurableSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μX : Measure X}
    (μE : Measure E) [μE.IsAddHaarMeasure] (hd : Module.finrank ℝ E = 3)
    {f : X × E → F} (hf : AEStronglyMeasurable f (μX.prod μE))
    (hftop : eLpNorm f ∞ (μX.prod μE) ≠ ∞) :
    eLpNorm (velocityDensity μE f) (ENNReal.ofReal (5 / 3)) μX ≤
      ENNReal.ofReal (lionsPerthameConst (3 / 2)) *
        ENNReal.ofReal (μE.real (Metric.closedBall 0 1)) ^ ((2 : ℝ) / 5) *
        eLpNorm f ∞ (μX.prod μE) ^ ((2 : ℝ) / 5) *
        (∫⁻ z, ‖z.2‖ₑ ^ (2 : ℝ) * ‖f z‖ₑ ∂(μX.prod μE)) ^ ((3 : ℝ) / 5) := by
  have h := eLpNorm_velocityDensity_le_of_enorm_sq μE hf hftop
  dsimp only at h
  rw [hd] at h
  norm_num at h ⊢
  exact h

/-- On a nontrivial finite-dimensional real normed space `E` with additive Haar measure `μE`, the
identically zero velocity weight fails to have sublevel growth for all parameters `β, C₀ : ℝ`
because `{v | 0 ≤ 1} = E` has infinite Haar measure. -/
theorem not_hasSublevelGrowth_zero (μE : Measure E) [μE.IsAddHaarMeasure] (β C₀ : ℝ) :
    ¬ HasSublevelGrowth (fun _ : E ↦ (0 : ℝ≥0∞)) β C₀ μE := by
  intro hw
  have hle := hw.measure_le zero_lt_one
  have hset : {v : E | (0 : ℝ≥0∞) ≤ ENNReal.ofReal 1} = Set.univ := by
    ext v
    simp
  rw [hset, measure_univ_of_isAddLeftInvariant] at hle
  have hfin : ENNReal.ofReal C₀ * ENNReal.ofReal 1 ^ β < ∞ := by
    simp [ENNReal.ofReal_lt_top]
  exact (hle.trans_lt hfin).false

/-- Positive non-vacuity witness for `HasSublevelGrowth` on any nontrivial finite-dimensional real
normed space with additive Haar measure. -/
theorem exists_hasSublevelGrowth (μE : Measure E) [μE.IsAddHaarMeasure] :
    ∃ (w : E → ℝ≥0∞) (β C₀ : ℝ), HasSublevelGrowth w β C₀ μE :=
  ⟨fun v ↦ ‖v‖ₑ ^ (2 : ℝ), (Module.finrank ℝ E : ℝ) / 2, μE.real (Metric.closedBall 0 1),
    hasSublevelGrowth_enorm_sq μE⟩

/-- Negative non-tautology witness for `HasSublevelGrowth` on any nontrivial finite-dimensional
real normed space with additive Haar measure. -/
theorem exists_not_hasSublevelGrowth (μE : Measure E) [μE.IsAddHaarMeasure] :
    ∃ w : E → ℝ≥0∞, ∀ β C₀ : ℝ, ¬ HasSublevelGrowth w β C₀ μE :=
  ⟨0, not_hasSublevelGrowth_zero μE⟩

end EuclideanKineticEnergy

end MeasureTheory
