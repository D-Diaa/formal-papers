module

public import PaperLib.Analysis.FunctionalSpaces.HomogeneousSobolev
public import PaperLib.Analysis.FractionalSobolev.Gagliardo
public import PaperLib.Analysis.PDE.SchrodingerSobolev.Algebra
public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
public import TauCeti.Analysis.PDE.Schrodinger.Basic

import Mathlib.Analysis.Fourier.LpSpace
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Fourier.PhaseGroup
import TauCeti.MeasureTheory.Function.Lp.Star
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Weighted `L²(|x|^{2r} dx)` Norms, Homogeneous Sobolev Bridges, and Complex Gagliardo Duality

This module develops universe-polymorphic weighted `L²` seminorms `WeightedSobolev.weightedL2Norm`
on normed spaces `E` valued in real normed spaces `F`, bridges them to
`MeasureTheory.Lp.MemHomSobolev` and `MeasureTheory.Lp.homSobolevNorm`, and establishes the
multi-dimensional complex Plancherel--Gagliardo equivalence on finite-dimensional real inner
product spaces:

1. **Weighted `L²(|x|^{2r} dx)` seminorm**: `WeightedSobolev.weightedL2Norm r f` as the
   `ℝ≥0∞`-valued `L²` seminorm of `x ↦ ‖x‖^r • f x`, with full algebraic API, `lintegral` squared
   identity, weight interpolation `weightedL2Norm r f ≤ ‖f‖ₑ + weightedL2Norm 1 f` (`0 ≤ r ≤ 1`),
   and finiteness on Schwartz functions (`r ≥ 0`).
2. **Bridges to `MeasureTheory.Lp.MemHomSobolev` / `homSobolevNorm` and Schrödinger propagator**:
   exact identification of `MeasureTheory.Lp.homSobolevNorm s f` with
   `ENNReal.ofReal ((2π)^s) * weightedL2Norm s (𝓕 f)`, Fourier-side double-transform duality
   `fourier_fourier_L2`, preservation of `MemHomSobolev s` and `homSobolevNorm s` under the free
   Schrödinger propagator `TauCeti.schrodingerPropagator F t`, and `H¹` bounds for `0 ≤ s ≤ 1` on
   any finite-dimensional real inner product space `E`.
3. **Complex multi-dimensional Plancherel--Gagliardo equivalence (`0 < s < 1`)**:
   `WeightedSobolev.gagliardoLIntegralℂ s v`, complex Plancherel difference identity
   `lintegral_enorm_sub_sq_eq_fourier_ℂ`, equivalence with `RealFracSobolev.gagliardoConst E s`
   and `MeasureTheory.Lp.homSobolevNorm`, and its Fourier-dual form `gagliardoLIntegralℂ_fourier`.
4. **Gaussian non-vacuity witness**: on any nontrivial finite-dimensional real inner product space
   `E`, the standard Gaussian `SchwartzMap.gaussian (V := E) (b := (1 : ℂ))` has positive `L²`
   norm, nonzero `weightedL2Norm r` for all `r : ℝ`, and finite `weightedL2Norm r` for `r ≥ 0`.

## Main declarations

* `WeightedSobolev.weightedL2Norm`, `WeightedSobolev.weightedL2Norm_def`,
  `WeightedSobolev.weightedL2Norm_real_apply`, `WeightedSobolev.weightedL2Norm_sq_eq_lintegral`,
  `WeightedSobolev.weightedL2Norm_le_add_weightedL2Norm_one`,
  `WeightedSobolev.weightedL2Norm_schwartz_lt_top`.
* `WeightedSobolev.homSobolevNorm_eLpNorm_eq`,
  `WeightedSobolev.memHomSobolev_iff_weightedL2Norm_ne_top`,
  `WeightedSobolev.ennreal_homSobolevNorm_eq_mul_weightedL2Norm`,
  `WeightedSobolev.memHomSobolev_fourier_iff`,
  `WeightedSobolev.weightedL2Norm_fourier_eq_ofReal_homSobolevNorm`,
  `WeightedSobolev.memHomSobolev_schrodingerPropagator_iff`,
  `WeightedSobolev.homSobolevNorm_schrodingerPropagator_eq`,
  `WeightedSobolev.memHomSobolev_r_of_mem_H1`, `WeightedSobolev.homSobolevNorm_r_le_sobolev_norm`.
* `WeightedSobolev.gagliardoLIntegralℂ`, `WeightedSobolev.gagliardoLIntegralℂ_def`,
  `WeightedSobolev.fourier_fourier_L2`, `WeightedSobolev.lintegral_enorm_sub_sq_eq_fourier_ℂ`,
  `WeightedSobolev.gagliardoLIntegralℂ_eq_mul_fourier`,
  `WeightedSobolev.gagliardoLIntegralℂ_eq_mul_homSobolevNorm`,
  `WeightedSobolev.gagliardoLIntegralℂ_fourier`.
* `WeightedSobolev.norm_toLp_gaussian_pos`, `WeightedSobolev.weightedL2Norm_gaussian_ne_zero`,
  `WeightedSobolev.weightedL2Norm_gaussian_lt_top`,
  `WeightedSobolev.exists_gaussian_weightedL2Norm_witness`.
-/

public section

noncomputable section

namespace WeightedSobolev

open Filter MeasureTheory Metric Set TemperedDistribution TopologicalSpace
open PaperLib.Analysis.PDE.SchrodingerSobolev
open scoped BesselPotentialSpace ENNReal FourierTransform InnerProductSpace NNReal Real
  SchwartzMap Topology

/-! ### Part 1: Universe-polymorphic weighted `L²(|x|^{2r} dx)` seminorm -/

section WeightedL2

private lemma aestronglyMeasurable_norm_rpow_smul {E F : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure E} (r : ℝ) (f : Lp F 2 μ) :
    AEStronglyMeasurable (fun x : E ↦ (‖x‖ ^ r : ℝ) • f x) μ :=
  (continuous_norm.measurable.pow_const r).aestronglyMeasurable.smul (Lp.aestronglyMeasurable f)

private lemma eLpNorm_two_sq_eq_lintegral {E F : Type*} [MeasurableSpace E]
    [NormedAddCommGroup F] {μ : Measure E} {g : E → F} (hg : AEStronglyMeasurable g μ) :
    eLpNorm g 2 μ ^ 2 = ∫⁻ x : E, ‖g x‖ₑ ^ 2 ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hg]
  simp only [ENNReal.toReal_ofNat, one_div, ENNReal.rpow_two]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

private lemma norm_rpow_sq_eq {E : Type*} [NormedAddCommGroup E] (r : ℝ) (x : E) :
    (‖x‖ ^ r) ^ 2 = ‖x‖ ^ (2 * r) := by
  rw [← Real.rpow_two (‖x‖ ^ r), ← Real.rpow_mul (norm_nonneg x), mul_comm r 2]

/-- The `ℝ≥0∞`-valued weighted `L²(|x|^{2r} dμ)` seminorm of `f : Lp F 2 μ`, defined as
`eLpNorm (fun x ↦ ‖x‖ ^ r • f x) 2 μ`. -/
def weightedL2Norm {E F : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure E}
    (r : ℝ) (f : Lp F 2 μ) : ℝ≥0∞ :=
  eLpNorm (fun x : E ↦ (‖x‖ ^ r : ℝ) • f x) 2 μ

/-- Definitional unfolding of `WeightedSobolev.weightedL2Norm`. -/
theorem weightedL2Norm_def {E F : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure E}
    (r : ℝ) (f : Lp F 2 μ) :
    weightedL2Norm r f = eLpNorm (fun x : E ↦ (‖x‖ ^ r : ℝ) • f x) 2 μ := by rfl

/-- Specialization of `weightedL2Norm` to `E = ℝ` and `F = ℂ`. -/
theorem weightedL2Norm_real_apply {μ : Measure ℝ} (r : ℝ) (f : Lp ℂ 2 μ) :
    weightedL2Norm r f = eLpNorm (fun x : ℝ ↦ ((|x| ^ r : ℝ) : ℂ) * f x) 2 μ := by
  simp only [weightedL2Norm_def, Real.norm_eq_abs, Complex.real_smul]

@[simp]
theorem weightedL2Norm_zero {E F : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure E} (r : ℝ) :
    weightedL2Norm r (0 : Lp F 2 μ) = 0 := by
  rw [weightedL2Norm_def]
  have hae : (fun x : E ↦ (‖x‖ ^ r : ℝ) • (0 : Lp F 2 μ) x) =ᵐ[μ] 0 := by
    filter_upwards [Lp.coeFn_zero F 2 μ] with x hx
    rw [hx, Pi.zero_apply, smul_zero]
  rw [eLpNorm_congr_ae hae, eLpNorm_zero]

@[simp]
theorem weightedL2Norm_neg {E F : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure E} (r : ℝ) (f : Lp F 2 μ) :
    weightedL2Norm r (-f) = weightedL2Norm r f := by
  rw [weightedL2Norm_def, weightedL2Norm_def]
  have hae : (fun x : E ↦ (‖x‖ ^ r : ℝ) • (-f) x) =ᵐ[μ]
      -(fun x : E ↦ (‖x‖ ^ r : ℝ) • f x) := by
    filter_upwards [Lp.coeFn_neg f] with x hx
    rw [hx, Pi.neg_apply, smul_neg, Pi.neg_apply]
  rw [eLpNorm_congr_ae hae, eLpNorm_neg]

@[simp]
theorem weightedL2Norm_smul {E F 𝕜 : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedDivisionRing 𝕜] [Module 𝕜 F]
    [NormSMulClass 𝕜 F] [SMulCommClass ℝ 𝕜 F] {μ : Measure E}
    (r : ℝ) (c : 𝕜) (f : Lp F 2 μ) :
    weightedL2Norm r (c • f) = ‖c‖ₑ * weightedL2Norm r f := by
  rw [weightedL2Norm_def, weightedL2Norm_def]
  have hae : (fun x : E ↦ (‖x‖ ^ r : ℝ) • (c • f) x) =ᵐ[μ]
      c • (fun x : E ↦ (‖x‖ ^ r : ℝ) • f x) := by
    filter_upwards [Lp.coeFn_smul c f] with x hx
    rw [hx, Pi.smul_apply, Pi.smul_apply, smul_comm]
  rw [eLpNorm_congr_ae hae, eLpNorm_const_smul]

/-- Triangle inequality for `weightedL2Norm`. -/
theorem weightedL2Norm_add_le {E F : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure E}
    (r : ℝ) (f g : Lp F 2 μ) :
    weightedL2Norm r (f + g) ≤ weightedL2Norm r f + weightedL2Norm r g := by
  rw [weightedL2Norm_def, weightedL2Norm_def, weightedL2Norm_def]
  have hae : (fun x : E ↦ (‖x‖ ^ r : ℝ) • (f + g) x) =ᵐ[μ]
      (fun x : E ↦ (‖x‖ ^ r : ℝ) • f x) + (fun x : E ↦ (‖x‖ ^ r : ℝ) • g x) := by
    filter_upwards [Lp.coeFn_add f g] with x hx
    rw [hx, Pi.add_apply, Pi.add_apply, smul_add]
  rw [eLpNorm_congr_ae hae]
  exact eLpNorm_add_le one_le_two

/-- Symmetry of `weightedL2Norm r (f - g)`. -/
theorem weightedL2Norm_sub_rev {E F : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure E}
    (r : ℝ) (f g : Lp F 2 μ) :
    weightedL2Norm r (f - g) = weightedL2Norm r (g - f) := by
  rw [← neg_sub g f, weightedL2Norm_neg]

/-- Triangle inequality for weighted differences. -/
theorem weightedL2Norm_sub_le {E F : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure E}
    (r : ℝ) (f g h : Lp F 2 μ) :
    weightedL2Norm r (f - h) ≤ weightedL2Norm r (f - g) + weightedL2Norm r (g - h) := by
  simpa [sub_add_sub_cancel] using weightedL2Norm_add_le r (f - g) (g - h)

/-- Congruence of `weightedL2Norm` under almost-everywhere equality. -/
theorem weightedL2Norm_congr_ae {E F : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure E}
    {r : ℝ} {f g : Lp F 2 μ} (h : (f : E → F) =ᵐ[μ] g) :
    weightedL2Norm r f = weightedL2Norm r g := by
  rw [Lp.ext h]

/-- Monotonicity of `weightedL2Norm` under pointwise a.e. enorm domination. -/
theorem weightedL2Norm_mono_enorm_ae {E F : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure E}
    {r : ℝ} {f g : Lp F 2 μ} (h : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ ‖g x‖ₑ) :
    weightedL2Norm r f ≤ weightedL2Norm r g := by
  rw [weightedL2Norm_def, weightedL2Norm_def]
  refine eLpNorm_mono_eNorm_ae (aestronglyMeasurable_norm_rpow_smul r f) ?_
  filter_upwards [h] with x hx
  simpa only [eNorm_smul] using mul_le_mul_right hx _

/-- Squared `weightedL2Norm` as a Lebesgue integral against `‖x‖^{2r}`. -/
theorem weightedL2Norm_sq_eq_lintegral {E F : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure E}
    (r : ℝ) (f : Lp F 2 μ) :
    weightedL2Norm r f ^ 2 = ∫⁻ x : E, ENNReal.ofReal (‖x‖ ^ (2 * r)) * ‖f x‖ₑ ^ 2 ∂μ := by
  rw [weightedL2Norm_def, eLpNorm_two_sq_eq_lintegral (aestronglyMeasurable_norm_rpow_smul r f)]
  refine lintegral_congr fun x ↦ ?_
  rw [eNorm_smul, mul_pow, Real.eNorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg x) r),
    ← ENNReal.ofReal_pow (Real.rpow_nonneg (norm_nonneg x) r), norm_rpow_sq_eq]

/-- At order `r = 0`, `weightedL2Norm 0 f = ‖f‖ₑ`. -/
@[simp]
theorem weightedL2Norm_zero_order {E F : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure E} (f : Lp F 2 μ) :
    weightedL2Norm 0 f = ‖f‖ₑ := by
  rw [weightedL2Norm_def, Lp.eNorm_def]
  exact eLpNorm_congr_ae (Eventually.of_forall fun x ↦ by simp)

/-- Interpolation of weights for `0 ≤ r ≤ 1`: `weightedL2Norm r f ≤ ‖f‖ₑ + weightedL2Norm 1 f`. -/
theorem weightedL2Norm_le_add_weightedL2Norm_one {E F : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure E} {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (f : Lp F 2 μ) :
    weightedL2Norm r f ≤ ‖f‖ₑ + weightedL2Norm 1 f := by
  have hpt (x : E) : ‖x‖ ^ r ≤ 1 + ‖x‖ := by
    rcases le_total ‖x‖ 1 with hx | hx
    · exact (Real.rpow_le_one (norm_nonneg x) hx hr₀).trans (by linarith [norm_nonneg x])
    · calc ‖x‖ ^ r ≤ ‖x‖ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx hr₁
        _ = ‖x‖ := Real.rpow_one _
        _ ≤ 1 + ‖x‖ := by linarith
  have hae : ∀ᵐ x ∂μ, ‖(‖x‖ ^ r : ℝ) • f x‖ₑ ≤
      ‖‖f x‖ + ‖(‖x‖ ^ (1 : ℝ) : ℝ) • f x‖‖ₑ := by
    filter_upwards with x
    rw [Real.eNorm_of_nonneg (by positivity), eNorm_smul,
      Real.eNorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg x) r),
      ← ofReal_norm, ← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg x) r),
      norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) 1), Real.rpow_one]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [hpt x, norm_nonneg (f x)])
  calc weightedL2Norm r f
      ≤ eLpNorm (fun x : E ↦ ‖f x‖ + ‖(‖x‖ ^ (1 : ℝ) : ℝ) • f x‖) 2 μ :=
        eLpNorm_mono_eNorm_ae (aestronglyMeasurable_norm_rpow_smul r f) hae
    _ ≤ eLpNorm (fun x : E ↦ ‖f x‖) 2 μ +
          eLpNorm (fun x : E ↦ ‖(‖x‖ ^ (1 : ℝ) : ℝ) • f x‖) 2 μ :=
        eLpNorm_add_le one_le_two
    _ = ‖f‖ₑ + weightedL2Norm 1 f := by
        rw [eLpNorm_norm (hf := Lp.aestronglyMeasurable f),
          eLpNorm_norm (hf := aestronglyMeasurable_norm_rpow_smul 1 f),
          ← Lp.eNorm_def, ← weightedL2Norm_def]

/-- Every Schwartz function has finite `weightedL2Norm r` for any `r ≥ 0`. -/
theorem weightedL2Norm_schwartz_lt_top {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {r : ℝ} (hr : 0 ≤ r) (φ : 𝓢(E, F)) :
    weightedL2Norm r (φ.toLp 2) < ∞ := by
  have hae : (fun x : E ↦ (‖x‖ ^ r : ℝ) • (φ.toLp 2 : E → F) x) =ᵐ[volume]
      fun x : E ↦ (‖x‖ ^ r : ℝ) • φ x := by
    filter_upwards [φ.coeFn_toLp 2] with x hx
    rw [hx]
  rw [weightedL2Norm_def, eLpNorm_congr_ae hae]
  let k : ℕ := ⌈r⌉₊
  have hk : r ≤ (k : ℝ) := Nat.le_ceil r
  have hint_dom : Integrable
      ((fun x : E ↦ ‖φ x‖ ^ 2) + fun x : E ↦ ‖x‖ ^ (2 * k) * ‖φ x‖ ^ 2) volume := by
    have h0 := φ.integrable_norm_pow_mul_norm_sq 0 (μ := (volume : Measure E))
    have hk' := φ.integrable_norm_pow_mul_norm_sq (2 * k) (μ := (volume : Measure E))
    exact (by simpa only [pow_zero, one_mul] using h0 :
      Integrable (fun x : E ↦ ‖φ x‖ ^ 2) volume).add hk'
  have haes : AEStronglyMeasurable (fun x : E ↦ (‖x‖ ^ r : ℝ) • φ x) volume :=
    (continuous_norm.measurable.pow_const r).aestronglyMeasurable.smul
      φ.continuous.aestronglyMeasurable
  have hint : Integrable (fun x : E ↦ ‖(‖x‖ ^ r : ℝ) • φ x‖ ^ 2) volume := by
    refine hint_dom.mono' (haes.norm.pow 2) (Eventually.of_forall fun x ↦ ?_)
    rw [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _), norm_smul,
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) r), mul_pow, norm_rpow_sq_eq]
    rcases le_total ‖x‖ 1 with h1 | h1
    · have hr1 : ‖x‖ ^ (2 * r) ≤ 1 := Real.rpow_le_one (norm_nonneg x) h1 (by linarith)
      nlinarith [sq_nonneg ‖φ x‖, pow_nonneg (norm_nonneg x) (2 * k)]
    · have hrk : ‖x‖ ^ (2 * r) ≤ ‖x‖ ^ (2 * k) := by
        rw [← Real.rpow_natCast ‖x‖ (2 * k)]
        refine Real.rpow_le_rpow_of_exponent_le h1 ?_
        push_cast
        linarith
      nlinarith [sq_nonneg ‖φ x‖]
  exact ((memLp_two_iff_integrable_sq_norm haes).2 hint).eLpNorm_lt_top

end WeightedL2

/-! ### Part 2: Homogeneous Sobolev bridges and Schrödinger propagator invariance -/

section HomSobolevBridges

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

private lemma eLpNorm_homSobolev_eq_mul_weightedL2Norm (s : ℝ)
    (f : Lp F 2 (volume : Measure E)) :
    eLpNorm (fun ξ : E ↦ (((2 * Real.pi * ‖ξ‖) ^ s : ℝ) : ℂ) •
        (𝓕 f : Lp F 2 (volume : Measure E)) ξ) 2 (volume : Measure E) =
      ENNReal.ofReal ((2 * Real.pi) ^ s) * weightedL2Norm s (𝓕 f) := by
  rw [weightedL2Norm_def]
  have hfun : (fun ξ : E ↦ (((2 * Real.pi * ‖ξ‖) ^ s : ℝ) : ℂ) •
        (𝓕 f : Lp F 2 (volume : Measure E)) ξ) =
      ((2 * Real.pi) ^ s : ℝ) •
        (fun ξ : E ↦ (‖ξ‖ ^ s : ℝ) • (𝓕 f : Lp F 2 (volume : Measure E)) ξ) := by
    ext ξ
    simp only [Pi.smul_apply, Complex.coe_smul]
    rw [Real.mul_rpow (by positivity) (norm_nonneg ξ), mul_smul]
  rw [hfun, eLpNorm_const_smul, Real.eNorm_eq_ofReal (by positivity)]

/-- Under `MeasureTheory.Lp.MemHomSobolev s f`, the weighted Fourier `L²` seminorm equals
`ENNReal.ofReal (MeasureTheory.Lp.homSobolevNorm s f)`. -/
theorem homSobolevNorm_eLpNorm_eq {s : ℝ} {f : Lp F 2 (volume : Measure E)}
    (hf : MeasureTheory.Lp.MemHomSobolev s f) :
    eLpNorm (fun ξ : E ↦ (((2 * Real.pi * ‖ξ‖) ^ s : ℝ) : ℂ) •
        (𝓕 f : Lp F 2 (volume : Measure E)) ξ) 2 (volume : Measure E) =
      ENNReal.ofReal (MeasureTheory.Lp.homSobolevNorm s f) := by
  rw [MeasureTheory.Lp.homSobolevNorm_def]
  have hne := ((MeasureTheory.Lp.memHomSobolev_def s f).1 hf).eLpNorm_ne_top
  exact (ENNReal.ofReal_toReal hne).symm

/-- Membership in `MeasureTheory.Lp.MemHomSobolev s f` is equivalent to finiteness of
`weightedL2Norm s (𝓕 f)`. -/
theorem memHomSobolev_iff_weightedL2Norm_ne_top (s : ℝ)
    (f : Lp F 2 (volume : Measure E)) :
    MeasureTheory.Lp.MemHomSobolev s f ↔ weightedL2Norm s (𝓕 f) ≠ ⊤ := by
  rw [MeasureTheory.Lp.memHomSobolev_def, MeasureTheory.memLp_iff,
    eLpNorm_homSobolev_eq_mul_weightedL2Norm, lt_top_iff_ne_top, ne_eq, ENNReal.mul_eq_top]
  have hpos : ENNReal.ofReal ((2 * Real.pi) ^ s) ≠ 0 := by
    simp [Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi) s]
  have hfin : ENNReal.ofReal ((2 * Real.pi) ^ s) ≠ ⊤ := ENNReal.ofReal_ne_top
  simp [hpos, hfin]

/-- For `f ∈ \dot{H}^s(E, F)`, `ENNReal.ofReal (homSobolevNorm s f)` equals `(2π)^s` times
`weightedL2Norm s (𝓕 f)`. -/
theorem ennreal_homSobolevNorm_eq_mul_weightedL2Norm {s : ℝ} {f : Lp F 2 (volume : Measure E)}
    (hf : MeasureTheory.Lp.MemHomSobolev s f) :
    ENNReal.ofReal (MeasureTheory.Lp.homSobolevNorm s f) =
      ENNReal.ofReal ((2 * Real.pi) ^ s) * weightedL2Norm s (𝓕 f) := by
  rw [← homSobolevNorm_eLpNorm_eq hf, eLpNorm_homSobolev_eq_mul_weightedL2Norm]

/-- For `f ∈ \dot{H}^s(E, F)`, `weightedL2Norm s (𝓕 f)` equals
`ENNReal.ofReal ((2π)^{-s} * homSobolevNorm s f)`. -/
theorem weightedL2Norm_fourier_eq_ofReal_homSobolevNorm {s : ℝ} {f : Lp F 2 (volume : Measure E)}
    (hf : MeasureTheory.Lp.MemHomSobolev s f) :
    weightedL2Norm s (𝓕 f) =
      ENNReal.ofReal ((2 * Real.pi) ^ (-s) * MeasureTheory.Lp.homSobolevNorm s f) := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [ENNReal.ofReal_mul (by positivity), ennreal_homSobolevNorm_eq_mul_weightedL2Norm hf,
    ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hpi, neg_add_cancel,
    Real.rpow_zero, ENNReal.ofReal_one, one_mul]

/-- Double Fourier transform on `L²(E; F)`: `𝓕 (𝓕 f) x = f (-x)` almost everywhere. -/
theorem fourier_fourier_L2 (f : Lp F 2 (volume : Measure E)) :
    (𝓕 (𝓕 f) : Lp F 2 (volume : Measure E)) =ᵐ[volume] fun x : E ↦ f (-x) := by
  have hneg := Measure.measurePreserving_neg (volume : Measure E)
  have heq : 𝓕 (𝓕 f) = Lp.compMeasurePreserving (fun x : E ↦ -x) hneg f := by
    have hdense : DenseRange (SchwartzMap.toLpCLM ℝ F 2 (volume : Measure E)) :=
      SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
    have hc1 : Continuous (fun g : Lp F 2 (volume : Measure E) ↦ 𝓕 (𝓕 g)) :=
      (Lp.fourierTransformₗᵢ E F).continuous.comp (Lp.fourierTransformₗᵢ E F).continuous
    have hc2 : Continuous (Lp.compMeasurePreserving (fun x : E ↦ -x) hneg :
        Lp F 2 (volume : Measure E) → Lp F 2 (volume : Measure E)) :=
      (Lp.isometry_compMeasurePreserving hneg).continuous
    refine congrFun (hdense.equalizer hc1 hc2 (funext fun φ ↦ ?_)) f
    change 𝓕 (𝓕 (φ.toLp 2)) = Lp.compMeasurePreserving (fun x : E ↦ -x) hneg (φ.toLp 2)
    rw [SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq]
    apply Lp.ext
    filter_upwards [(𝓕 (𝓕 φ)).coeFn_toLp 2, Lp.coeFn_compMeasurePreserving (φ.toLp 2) hneg,
      hneg.quasiMeasurePreserving.ae_eq_comp (φ.coeFn_toLp 2 volume)] with x h1 h2 h3
    have h3' : ((φ.toLp 2 : E → F)) (-x) = φ (-x) := h3
    rw [h1, h2, Function.comp_apply, h3']
    calc 𝓕 (𝓕 φ) x = 𝓕⁻ (𝓕 φ) (-x) := by
          rw [SchwartzMap.fourierInv_apply_eq_fourier_neg, neg_neg]
      _ = φ (-x) := by rw [FourierTransform.fourierInv_fourier_eq]
  rw [heq]
  exact Lp.coeFn_compMeasurePreserving f hneg

private lemma weightedL2Norm_fourier_fourier (r : ℝ) (f : Lp F 2 (volume : Measure E)) :
    weightedL2Norm r (𝓕 (𝓕 f)) = weightedL2Norm r f := by
  have hsq : weightedL2Norm r (𝓕 (𝓕 f)) ^ 2 = weightedL2Norm r f ^ 2 := by
    rw [weightedL2Norm_sq_eq_lintegral, weightedL2Norm_sq_eq_lintegral]
    have h1 : (∫⁻ x : E, ENNReal.ofReal (‖x‖ ^ (2 * r)) *
          ‖(𝓕 (𝓕 f) : Lp F 2 (volume : Measure E)) x‖ₑ ^ 2) =
        ∫⁻ x : E, ENNReal.ofReal (‖x‖ ^ (2 * r)) * ‖f (-x)‖ₑ ^ 2 :=
      lintegral_congr_ae ((fourier_fourier_L2 f).mono fun x hx ↦ by simp only [hx])
    have hneg : (∫⁻ x : E, ENNReal.ofReal (‖x‖ ^ (2 * r)) * ‖f (-x)‖ₑ ^ 2) =
        ∫⁻ x : E, ENNReal.ofReal (‖x‖ ^ (2 * r)) * ‖f x‖ₑ ^ 2 := by
      have hmp := (Measure.measurePreserving_neg (volume : Measure E)).lintegral_comp_emb
        (Homeomorph.neg E).measurableEmbedding
        (fun x : E ↦ ENNReal.ofReal (‖x‖ ^ (2 * r)) * ‖f x‖ₑ ^ 2)
      simpa [norm_neg] using hmp
    rw [h1, hneg]
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_two] at hsq
  exact (ENNReal.rpow_left_injective (by norm_num : (2 : ℝ) ≠ 0)) hsq

/-- `MeasureTheory.Lp.MemHomSobolev r (𝓕 f)` holds if and only if `weightedL2Norm r f ≠ ⊤`. -/
theorem memHomSobolev_fourier_iff (r : ℝ) (f : Lp F 2 (volume : Measure E)) :
    MeasureTheory.Lp.MemHomSobolev r (𝓕 f) ↔ weightedL2Norm r f ≠ ⊤ := by
  rw [memHomSobolev_iff_weightedL2Norm_ne_top, weightedL2Norm_fourier_fourier]

/-- For `f ∈ L²(E; F)` with `weightedL2Norm r f ≠ ⊤`, `ENNReal.ofReal (homSobolevNorm r (𝓕 f))`
equals `ENNReal.ofReal ((2π)^r) * weightedL2Norm r f`. -/
theorem ennreal_homSobolevNorm_fourier_eq {r : ℝ} {f : Lp F 2 (volume : Measure E)}
    (hf : weightedL2Norm r f ≠ ⊤) :
    ENNReal.ofReal (MeasureTheory.Lp.homSobolevNorm r (𝓕 f)) =
      ENNReal.ofReal ((2 * Real.pi) ^ r) * weightedL2Norm r f := by
  have hmem : MeasureTheory.Lp.MemHomSobolev r (𝓕 f) :=
    (memHomSobolev_fourier_iff r f).2 hf
  rw [ennreal_homSobolevNorm_eq_mul_weightedL2Norm hmem, weightedL2Norm_fourier_fourier]

private lemma eLpNorm_homSobolev_schrodingerPropagator_eq (s t : ℝ)
    (f : Lp F 2 (volume : Measure E)) :
    eLpNorm (fun ξ : E ↦ (((2 * Real.pi * ‖ξ‖) ^ s : ℝ) : ℂ) •
        (𝓕 (TauCeti.schrodingerPropagator F t f) : Lp F 2 (volume : Measure E)) ξ) 2 volume =
      eLpNorm (fun ξ : E ↦ (((2 * Real.pi * ‖ξ‖) ^ s : ℝ) : ℂ) •
        (𝓕 f : Lp F 2 (volume : Measure E)) ξ) 2 volume := by
  have hm : AEStronglyMeasurable (fun ξ : E ↦ (((2 * Real.pi * ‖ξ‖) ^ s : ℝ) : ℂ)) volume :=
    (Complex.continuous_ofReal.measurable.comp
      ((continuous_const.mul continuous_norm).measurable.pow_const s)).aestronglyMeasurable
  refine eLpNorm_congr_norm_ae
    (hm.smul (Lp.aestronglyMeasurable (𝓕 (TauCeti.schrodingerPropagator F t f))))
    (hm.smul (Lp.aestronglyMeasurable (𝓕 f))) ?_
  filter_upwards [TauCeti.coeFn_fourier_phasePropagator (E := E) TauCeti.laplacianSymbol t f]
    with ξ hξ
  rw [TauCeti.schrodingerPropagator_def, hξ, norm_smul, norm_smul, norm_smul,
    TauCeti.norm_phaseSymbol, one_mul]

/-- The free Schrödinger propagator `TauCeti.schrodingerPropagator F t` preserves
`MeasureTheory.Lp.MemHomSobolev s`. -/
theorem memHomSobolev_schrodingerPropagator_iff (s t : ℝ) (f : Lp F 2 (volume : Measure E)) :
    MeasureTheory.Lp.MemHomSobolev s (TauCeti.schrodingerPropagator F t f) ↔
      MeasureTheory.Lp.MemHomSobolev s f := by
  rw [MeasureTheory.Lp.memHomSobolev_def, MeasureTheory.Lp.memHomSobolev_def,
    MeasureTheory.memLp_iff, MeasureTheory.memLp_iff,
    eLpNorm_homSobolev_schrodingerPropagator_eq]

/-- The free Schrödinger propagator `TauCeti.schrodingerPropagator F t` preserves
`MeasureTheory.Lp.homSobolevNorm s`. -/
@[simp]
theorem homSobolevNorm_schrodingerPropagator_eq (s t : ℝ) (f : Lp F 2 (volume : Measure E)) :
    MeasureTheory.Lp.homSobolevNorm s (TauCeti.schrodingerPropagator F t f) =
      MeasureTheory.Lp.homSobolevNorm s f := by
  rw [MeasureTheory.Lp.homSobolevNorm_def, MeasureTheory.Lp.homSobolevNorm_def,
    eLpNorm_homSobolev_schrodingerPropagator_eq]

/-- Every element of `H^{1}(E, ℂ)` maps into `\dot{H}^s(E, ℂ)` for `0 ≤ s ≤ 1`. -/
theorem memHomSobolev_r_of_mem_H1 {s : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) (u : H^{1}(E, ℂ)) :
    MeasureTheory.Lp.MemHomSobolev s (sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1) u) := by
  rw [MeasureTheory.Lp.memHomSobolev_iff_memSobolev hs₀, toDistr_sobolevToLp2,
    ← BesselPotentialSpace.toDistr_inclusion (u := u) hs₁]
  exact (BesselPotentialSpace.inclusion hs₁ u).memSobolev_toDistr

/-- Quantitative bound on `homSobolevNorm s` (`0 ≤ s ≤ 1`) in terms of the `H^1(E, ℂ)` norm:
`‖u‖_{\dot{H}^s} ≤ (1 + 2π) ‖u‖_{H^1}`. -/
theorem homSobolevNorm_r_le_sobolev_norm {s : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1)
    (u : H^{1}(E, ℂ)) :
    MeasureTheory.Lp.homSobolevNorm s (sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1) u) ≤
      (1 + 2 * Real.pi) * ‖u‖ := by
  set u0 : Lp ℂ 2 (volume : Measure E) := sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1) u
  have hu1 : MeasureTheory.Lp.MemHomSobolev 1 u0 := memHomSobolev_r_of_mem_H1 zero_le_one le_rfl u
  have hs_le : MeasureTheory.Lp.homSobolevNorm s u0 ≤
      ‖u0‖ + MeasureTheory.Lp.homSobolevNorm 1 u0 := by
    have hpt (ξ : E) : (2 * Real.pi * ‖ξ‖) ^ s ≤ 1 + 2 * Real.pi * ‖ξ‖ := by
      rcases le_total (2 * Real.pi * ‖ξ‖) 1 with h | h
      · exact (Real.rpow_le_one (by positivity) h hs₀).trans
          (by nlinarith [Real.pi_pos, norm_nonneg ξ])
      · calc (2 * Real.pi * ‖ξ‖) ^ s ≤ (2 * Real.pi * ‖ξ‖) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le h hs₁
          _ = 2 * Real.pi * ‖ξ‖ := Real.rpow_one _
          _ ≤ 1 + 2 * Real.pi * ‖ξ‖ := by linarith
    have haes : AEStronglyMeasurable
        (fun ξ : E ↦ (((2 * Real.pi * ‖ξ‖) ^ s : ℝ) : ℂ) • (𝓕 u0 : Lp ℂ 2 volume) ξ) volume :=
      (Complex.continuous_ofReal.measurable.comp
        ((continuous_const.mul continuous_norm).measurable.pow_const s)).aestronglyMeasurable.smul
        (Lp.aestronglyMeasurable _)
    have haes1 : AEStronglyMeasurable
        (fun ξ : E ↦ (((2 * Real.pi * ‖ξ‖) ^ (1 : ℝ) : ℝ) : ℂ) •
          (𝓕 u0 : Lp ℂ 2 volume) ξ) volume :=
      (Complex.continuous_ofReal.measurable.comp
        ((continuous_const.mul continuous_norm).measurable.pow_const 1)).aestronglyMeasurable.smul
        (Lp.aestronglyMeasurable _)
    have hmono : eLpNorm (fun ξ : E ↦ (((2 * Real.pi * ‖ξ‖) ^ s : ℝ) : ℂ) •
          (𝓕 u0 : Lp ℂ 2 volume) ξ) 2 volume ≤
        eLpNorm (fun ξ : E ↦ ‖(𝓕 u0 : Lp ℂ 2 volume) ξ‖ +
          ‖(((2 * Real.pi * ‖ξ‖) ^ (1 : ℝ) : ℝ) : ℂ) •
            (𝓕 u0 : Lp ℂ 2 volume) ξ‖) 2 volume := by
      refine eLpNorm_mono_eNorm_ae haes (Eventually.of_forall fun ξ ↦ ?_)
      rw [Real.eNorm_of_nonneg (by positivity), eNorm_smul, ← ofReal_norm, ← ofReal_norm,
        Complex.norm_real, Real.norm_of_nonneg (by positivity),
        ← ENNReal.ofReal_mul (by positivity), norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), Real.rpow_one]
      refine ENNReal.ofReal_le_ofReal ?_
      nlinarith [hpt ξ, norm_nonneg ((𝓕 u0 : Lp ℂ 2 volume) ξ)]
    have heLp_le : eLpNorm (fun ξ : E ↦ (((2 * Real.pi * ‖ξ‖) ^ s : ℝ) : ℂ) •
          (𝓕 u0 : Lp ℂ 2 volume) ξ) 2 volume ≤
        eLpNorm (𝓕 u0 : Lp ℂ 2 volume) 2 volume +
          eLpNorm (fun ξ : E ↦ (((2 * Real.pi * ‖ξ‖) ^ (1 : ℝ) : ℝ) : ℂ) •
            (𝓕 u0 : Lp ℂ 2 volume) ξ) 2 volume := by
      refine hmono.trans ((eLpNorm_add_le one_le_two).trans_eq ?_)
      rw [eLpNorm_norm (hf := Lp.aestronglyMeasurable (𝓕 u0)), eLpNorm_norm (hf := haes1)]
    have htop1 : eLpNorm (𝓕 u0 : Lp ℂ 2 volume) 2 volume ≠ ⊤ := Lp.eLpNorm_ne_top (𝓕 u0)
    have htop2 : eLpNorm (fun ξ : E ↦ (((2 * Real.pi * ‖ξ‖) ^ (1 : ℝ) : ℝ) : ℂ) •
        (𝓕 u0 : Lp ℂ 2 volume) ξ) 2 volume ≠ ⊤ :=
      ((MeasureTheory.Lp.memHomSobolev_def 1 u0).1 hu1).eLpNorm_ne_top
    rw [MeasureTheory.Lp.homSobolevNorm_def, MeasureTheory.Lp.homSobolevNorm_def,
      ← Lp.norm_fourier_eq, Lp.norm_def, ← ENNReal.toReal_add htop1 htop2]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨htop1, htop2⟩) heLp_le
  have h1 : ‖u0‖ ≤ ‖u‖ := norm_sobolevToLp2_le zero_le_one u
  have htoB : MeasureTheory.Lp.toBesselPotentialSpace zero_le_one hu1 = u := by
    apply BesselPotentialSpace.ext
    rw [MeasureTheory.Lp.toDistr_toBesselPotentialSpace, toDistr_sobolevToLp2]
  have h2 : MeasureTheory.Lp.homSobolevNorm 1 u0 ≤ 2 * Real.pi * ‖u‖ := by
    have hle := MeasureTheory.Lp.homSobolevNorm_le_mul_norm_toBesselPotentialSpace zero_le_one hu1
    simpa [htoB, Real.rpow_one] using hle
  linarith

end HomSobolevBridges

/-! ### Part 3: Complex multi-dimensional Plancherel--Gagliardo equivalence (`0 < s < 1`) -/

section GagliardoComplex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma fourier_star_L2 (f : Lp ℂ 2 (volume : Measure E)) :
    𝓕 (star f) =
      star (Lp.compMeasurePreserving (fun ξ : E ↦ -ξ)
        (Measure.measurePreserving_neg (volume : Measure E)) (𝓕 f)) := by
  have hneg := Measure.measurePreserving_neg (volume : Measure E)
  refine DenseRange.induction_on
    (SchwartzMap.denseRange_toLpCLM (E := E) (F := ℂ) (p := 2) (μ := volume) ENNReal.ofNat_ne_top)
    f ?_ fun φ ↦ ?_
  · exact isClosed_eq ((Lp.fourierTransformₗᵢ E ℂ).continuous.comp continuous_star)
      (continuous_star.comp ((Lp.isometry_compMeasurePreserving hneg).continuous.comp
        (Lp.fourierTransformₗᵢ E ℂ).continuous))
  · have hstar_f : star (φ.toLp 2 : Lp ℂ 2 (volume : Measure E)) =
        (φ.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ)).toLp 2 := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_star (φ.toLp 2), φ.coeFn_toLp 2,
        (φ.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ)).coeFn_toLp 2] with x h1 h2 h3
      simp [h1, h2, h3, SchwartzMap.postcompCLM_apply]
    change 𝓕 (star (φ.toLp 2)) =
      star (Lp.compMeasurePreserving (fun ξ : E ↦ -ξ) hneg (𝓕 (φ.toLp 2)))
    rw [hstar_f, SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq]
    apply Lp.ext
    filter_upwards [(𝓕 (φ.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ))).coeFn_toLp 2,
      Lp.coeFn_star (Lp.compMeasurePreserving (fun ξ : E ↦ -ξ) hneg ((𝓕 φ).toLp 2)),
      Lp.coeFn_compMeasurePreserving ((𝓕 φ).toLp 2) hneg,
      hneg.quasiMeasurePreserving.ae_eq_comp ((𝓕 φ).coeFn_toLp 2)] with ξ h1 h2 h3 h4
    have h4' : ((𝓕 φ).toLp 2 : E → ℂ) (-ξ) = 𝓕 φ (-ξ) := h4
    rw [h1, h2, Pi.star_apply, h3, Function.comp_apply, h4']
    change 𝓕 (φ.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ) : E → ℂ) ξ =
      starRingEnd ℂ (𝓕 (φ : E → ℂ) (-ξ))
    rw [Real.fourier_eq, Real.fourier_eq, ← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [SchwartzMap.postcompCLM_apply, ContinuousLinearEquiv.coe_coe,
      Complex.conjCLE_apply, Circle.smul_def, smul_eq_mul, map_mul, ← Circle.coe_inv_eq_conj,
      ← AddChar.map_neg_eq_inv, inner_neg_right, neg_neg]

private lemma complex_enorm_sq_eq_add (z : ℂ) : ‖z‖ₑ ^ 2 = ‖z.re‖ₑ ^ 2 + ‖z.im‖ₑ ^ 2 := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ofReal_norm,
    ← ENNReal.ofReal_pow (norm_nonneg _), ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  congr 1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, Complex.sq_norm, Complex.normSq_apply]
  ring

private lemma lintegral_enorm_sub_sq_split (f : Lp ℂ 2 (volume : Measure E)) (h : E) :
    (∫⁻ x : E, ‖f (x + h) - f x‖ₑ ^ 2) =
      (∫⁻ x : E, ‖(Complex.reCLM.compLp f) (x + h) - (Complex.reCLM.compLp f) x‖ₑ ^ 2) +
        (∫⁻ x : E, ‖(Complex.imCLM.compLp f) (x + h) - (Complex.imCLM.compLp f) x‖ₑ ^ 2) := by
  set u := Complex.reCLM.compLp f
  set v := Complex.imCLM.compLp f
  have hpt : (fun x : E ↦ ‖f (x + h) - f x‖ₑ ^ 2) =ᵐ[volume]
      fun x : E ↦ ‖u (x + h) - u x‖ₑ ^ 2 + ‖v (x + h) - v x‖ₑ ^ 2 := by
    have hmp := (measurePreserving_add_right (volume : Measure E) h).quasiMeasurePreserving
    filter_upwards [Complex.reCLM.coeFn_compLp f, Complex.imCLM.coeFn_compLp f,
      hmp.ae_eq_comp (Complex.reCLM.coeFn_compLp f),
      hmp.ae_eq_comp (Complex.imCLM.coeFn_compLp f)] with x hru hrv hru2 hrv2
    have hru2' : (u : E → ℝ) (x + h) = (f (x + h)).re := by simpa [u] using hru2
    have hrv2' : (v : E → ℝ) (x + h) = (f (x + h)).im := by simpa [v] using hrv2
    rw [hru2', hrv2', hru, hrv]
    simpa using complex_enorm_sq_eq_add (f (x + h) - f x)
  rw [lintegral_congr_ae hpt]
  refine lintegral_add_left' ?_ _
  exact ((((Lp.stronglyMeasurable u).measurable.comp (measurable_id.add_const h)).sub
    (Lp.stronglyMeasurable u).measurable).eNorm.pow_const 2).aemeasurable

private lemma lintegral_even_mul_fourier_re_im (w : E → ℝ≥0∞) (hw_m : AEMeasurable w volume)
    (hw_even : ∀ ξ : E, w (-ξ) = w ξ) (f : Lp ℂ 2 (volume : Measure E)) :
    (∫⁻ ξ : E, w ξ *
        (‖(𝓕 (Complex.ofRealCLM.compLp (Complex.reCLM.compLp f)) : Lp ℂ 2 volume) ξ‖ₑ ^ 2 +
         ‖(𝓕 (Complex.ofRealCLM.compLp (Complex.imCLM.compLp f)) : Lp ℂ 2 volume) ξ‖ₑ ^ 2)) =
      ∫⁻ ξ : E, w ξ * ‖(𝓕 f : Lp ℂ 2 volume) ξ‖ₑ ^ 2 := by
  set uC : Lp ℂ 2 (volume : Measure E) := Complex.ofRealCLM.compLp (Complex.reCLM.compLp f)
  set vC : Lp ℂ 2 (volume : Measure E) := Complex.ofRealCLM.compLp (Complex.imCLM.compLp f)
  have hf_eq : f = uC + Complex.I • vC := Lp.ext (by
    filter_upwards [Lp.coeFn_add uC (Complex.I • vC), Lp.coeFn_smul Complex.I vC,
      Complex.ofRealCLM.coeFn_compLp (Complex.reCLM.compLp f),
      Complex.ofRealCLM.coeFn_compLp (Complex.imCLM.compLp f),
      Complex.reCLM.coeFn_compLp f, Complex.imCLM.coeFn_compLp f]
      with x hadd hsm hu hv hre him
    rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, hu, hv, Complex.ofRealCLM_apply,
      Complex.ofRealCLM_apply, hre, him, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul,
      mul_comm Complex.I]
    exact (Complex.re_add_im (f x)).symm)
  have hFu_real : star uC = uC := Lp.ext (by
    filter_upwards [Lp.coeFn_star uC, Complex.ofRealCLM.coeFn_compLp (Complex.reCLM.compLp f)]
      with x hs hu
    change ((star uC : Lp ℂ 2 volume) : E → ℂ) x = ((uC : Lp ℂ 2 volume) : E → ℂ) x
    rw [hs, Pi.star_apply, hu, Complex.ofRealCLM_apply, Complex.star_def, Complex.conj_ofReal])
  have hFv_real : star vC = vC := Lp.ext (by
    filter_upwards [Lp.coeFn_star vC, Complex.ofRealCLM.coeFn_compLp (Complex.imCLM.compLp f)]
      with x hs hv
    change ((star vC : Lp ℂ 2 volume) : E → ℂ) x = ((vC : Lp ℂ 2 volume) : E → ℂ) x
    rw [hs, Pi.star_apply, hv, Complex.ofRealCLM_apply, Complex.star_def, Complex.conj_ofReal])
  have hneg := Measure.measurePreserving_neg (volume : Measure E)
  have hFu_sym := fourier_star_L2 uC
  rw [hFu_real] at hFu_sym
  have hFv_sym := fourier_star_L2 vC
  rw [hFv_real] at hFv_sym
  have hFf : (𝓕 f : Lp ℂ 2 volume) = 𝓕 uC + Complex.I • 𝓕 vC := by
    change Lp.fourierTransformₗᵢ E ℂ f = _
    conv_lhs => rw [hf_eq]
    rw [map_add, map_smul]
    rfl
  have hpar : ∀ᵐ ξ : E ∂volume,
      2 * (‖(𝓕 uC : Lp ℂ 2 volume) ξ‖ₑ ^ 2 + ‖(𝓕 vC : Lp ℂ 2 volume) ξ‖ₑ ^ 2) =
        ‖(𝓕 f : Lp ℂ 2 volume) ξ‖ₑ ^ 2 + ‖(𝓕 f : Lp ℂ 2 volume) (-ξ)‖ₑ ^ 2 := by
    filter_upwards [hFf ▸ Lp.coeFn_add (𝓕 uC) (Complex.I • 𝓕 vC),
      hFf ▸ (hneg.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_add (𝓕 uC) (Complex.I • 𝓕 vC))),
      Lp.coeFn_smul Complex.I (𝓕 vC),
      hneg.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_smul Complex.I (𝓕 vC)),
      Lp.ext_iff.1 hFu_sym, Lp.coeFn_star (Lp.compMeasurePreserving (fun ξ ↦ -ξ) hneg (𝓕 uC)),
      Lp.coeFn_compMeasurePreserving (𝓕 uC) hneg,
      Lp.ext_iff.1 hFv_sym, Lp.coeFn_star (Lp.compMeasurePreserving (fun ξ ↦ -ξ) hneg (𝓕 vC)),
      Lp.coeFn_compMeasurePreserving (𝓕 vC) hneg]
      with ξ hF hFn hs hsn hsu1 hsu2 hsu3 hsv1 hsv2 hsv3
    dsimp only [Function.comp_apply] at hFn hsn hsu3 hsv3
    have hsn' : ((Complex.I • 𝓕 vC : Lp ℂ 2 volume) : E → ℂ) (-ξ) =
        Complex.I * ((𝓕 vC : Lp ℂ 2 volume) : E → ℂ) (-ξ) := by
      simpa [smul_eq_mul] using hsn
    have hFu_neg : ((𝓕 uC : Lp ℂ 2 volume) : E → ℂ) (-ξ) =
        star (((𝓕 uC : Lp ℂ 2 volume) : E → ℂ) ξ) := by
      have h1 : ((𝓕 uC : Lp ℂ 2 volume) : E → ℂ) ξ =
          star (((𝓕 uC : Lp ℂ 2 volume) : E → ℂ) (-ξ)) := by
        calc ((𝓕 uC : Lp ℂ 2 volume) : E → ℂ) ξ
            = ((star (Lp.compMeasurePreserving (fun ξ ↦ -ξ) hneg (𝓕 uC)) :
                Lp ℂ 2 volume) : E → ℂ) ξ := hsu1
          _ = star (((Lp.compMeasurePreserving (fun ξ ↦ -ξ) hneg (𝓕 uC) :
                Lp ℂ 2 volume) : E → ℂ) ξ) := hsu2
          _ = star (((𝓕 uC : Lp ℂ 2 volume) : E → ℂ) (-ξ)) := congrArg star hsu3
      calc ((𝓕 uC : Lp ℂ 2 volume) : E → ℂ) (-ξ)
          = star (star (((𝓕 uC : Lp ℂ 2 volume) : E → ℂ) (-ξ))) := (star_star _).symm
        _ = star (((𝓕 uC : Lp ℂ 2 volume) : E → ℂ) ξ) := congrArg star h1.symm
    have hFv_neg : ((𝓕 vC : Lp ℂ 2 volume) : E → ℂ) (-ξ) =
        star (((𝓕 vC : Lp ℂ 2 volume) : E → ℂ) ξ) := by
      have h1 : ((𝓕 vC : Lp ℂ 2 volume) : E → ℂ) ξ =
          star (((𝓕 vC : Lp ℂ 2 volume) : E → ℂ) (-ξ)) := by
        calc ((𝓕 vC : Lp ℂ 2 volume) : E → ℂ) ξ
            = ((star (Lp.compMeasurePreserving (fun ξ ↦ -ξ) hneg (𝓕 vC)) :
                Lp ℂ 2 volume) : E → ℂ) ξ := hsv1
          _ = star (((Lp.compMeasurePreserving (fun ξ ↦ -ξ) hneg (𝓕 vC) :
                Lp ℂ 2 volume) : E → ℂ) ξ) := hsv2
          _ = star (((𝓕 vC : Lp ℂ 2 volume) : E → ℂ) (-ξ)) := congrArg star hsv3
      calc ((𝓕 vC : Lp ℂ 2 volume) : E → ℂ) (-ξ)
          = star (star (((𝓕 vC : Lp ℂ 2 volume) : E → ℂ) (-ξ))) := (star_star _).symm
        _ = star (((𝓕 vC : Lp ℂ 2 volume) : E → ℂ) ξ) := congrArg star h1.symm
    rw [hF, Pi.add_apply, hs, Pi.smul_apply, smul_eq_mul, hFn, Pi.add_apply, hsn', hFu_neg,
      hFv_neg]
    simp_rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_ofNat,
      ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2)]
    congr 1
    set a : ℂ := (𝓕 uC : Lp ℂ 2 volume) ξ
    set b : ℂ := (𝓕 vC : Lp ℂ 2 volume) ξ
    have hconj : ‖star a + Complex.I * star b‖ ^ 2 = ‖a - Complex.I * b‖ ^ 2 := by
      rw [← Complex.norm_conj]
      congr 1
      simp [map_add, map_mul, Complex.conj_I, sub_eq_add_neg]
    rw [hconj, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_sub, Complex.add_im, Complex.sub_im, Complex.mul_im]
    ring
  have h2L : 2 * ∫⁻ ξ : E, w ξ * (‖(𝓕 uC : Lp ℂ 2 volume) ξ‖ₑ ^ 2 +
        ‖(𝓕 vC : Lp ℂ 2 volume) ξ‖ₑ ^ 2) =
      2 * ∫⁻ ξ : E, w ξ * ‖(𝓕 f : Lp ℂ 2 volume) ξ‖ₑ ^ 2 := by
    have hmeas_add : AEMeasurable (fun ξ : E ↦ w ξ * ‖(𝓕 f : Lp ℂ 2 volume) ξ‖ₑ ^ 2) volume :=
      hw_m.mul ((Lp.stronglyMeasurable (𝓕 f)).measurable.eNorm.pow_const 2).aemeasurable
    calc 2 * ∫⁻ ξ : E, w ξ * (‖(𝓕 uC : Lp ℂ 2 volume) ξ‖ₑ ^ 2 +
            ‖(𝓕 vC : Lp ℂ 2 volume) ξ‖ₑ ^ 2)
        = ∫⁻ ξ : E, w ξ * (2 * (‖(𝓕 uC : Lp ℂ 2 volume) ξ‖ₑ ^ 2 +
            ‖(𝓕 vC : Lp ℂ 2 volume) ξ‖ₑ ^ 2)) := by
          rw [← lintegral_const_mul' _ _ (by norm_num)]
          exact lintegral_congr fun ξ ↦ by ring
      _ = ∫⁻ ξ : E, (w ξ * ‖(𝓕 f : Lp ℂ 2 volume) ξ‖ₑ ^ 2 +
            w (-ξ) * ‖(𝓕 f : Lp ℂ 2 volume) (-ξ)‖ₑ ^ 2) := by
          refine lintegral_congr_ae (hpar.mono fun ξ hξ ↦ ?_)
          change w ξ * (2 * (‖(𝓕 uC : Lp ℂ 2 volume) ξ‖ₑ ^ 2 +
            ‖(𝓕 vC : Lp ℂ 2 volume) ξ‖ₑ ^ 2)) =
            w ξ * ‖(𝓕 f : Lp ℂ 2 volume) ξ‖ₑ ^ 2 + w (-ξ) * ‖(𝓕 f : Lp ℂ 2 volume) (-ξ)‖ₑ ^ 2
          rw [hξ, hw_even ξ, mul_add]
      _ = (∫⁻ ξ : E, w ξ * ‖(𝓕 f : Lp ℂ 2 volume) ξ‖ₑ ^ 2) +
            ∫⁻ ξ : E, w (-ξ) * ‖(𝓕 f : Lp ℂ 2 volume) (-ξ)‖ₑ ^ 2 :=
          lintegral_add_left' hmeas_add
            (fun ξ : E ↦ w (-ξ) * ‖(𝓕 f : Lp ℂ 2 volume) (-ξ)‖ₑ ^ 2)
      _ = 2 * ∫⁻ ξ : E, w ξ * ‖(𝓕 f : Lp ℂ 2 volume) ξ‖ₑ ^ 2 := by
          have hmp := hneg.lintegral_comp_emb (Homeomorph.neg E).measurableEmbedding
            (fun ξ : E ↦ w ξ * ‖(𝓕 f : Lp ℂ 2 volume) ξ‖ₑ ^ 2)
          exact congrArg ((∫⁻ ξ : E, w ξ * ‖(𝓕 f : Lp ℂ 2 volume) ξ‖ₑ ^ 2) + ·) hmp |>.trans
            (two_mul _).symm
  exact (ENNReal.mul_right_inj (by norm_num) (by norm_num)).1 h2L

/-- Complex multi-dimensional Gagliardo double `lintegral`:
`∫⁻ h, ‖h‖ₑ^{-(dim E + 2s)} ∫⁻ x, ‖v (x + h) - v x‖ₑ²`. -/
def gagliardoLIntegralℂ (s : ℝ) (v : Lp ℂ 2 (volume : Measure E)) : ℝ≥0∞ :=
  ∫⁻ h : E, ‖h‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) * ∫⁻ x : E, ‖v (x + h) - v x‖ₑ ^ 2

/-- Definitional unfolding of `WeightedSobolev.gagliardoLIntegralℂ`. -/
theorem gagliardoLIntegralℂ_def (s : ℝ) (v : Lp ℂ 2 (volume : Measure E)) :
    gagliardoLIntegralℂ s v =
      ∫⁻ h : E, ‖h‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) *
        ∫⁻ x : E, ‖v (x + h) - v x‖ₑ ^ 2 := by rfl

/-- Complex Plancherel difference-quotient identity:
`∫⁻ x, ‖f (x + h) - f x‖ₑ² = ∫⁻ ξ, 4 sin²(π ⟪h, ξ⟫) ‖(𝓕 f) ξ‖ₑ²`. -/
theorem lintegral_enorm_sub_sq_eq_fourier_ℂ (f : Lp ℂ 2 (volume : Measure E)) (h : E) :
    (∫⁻ x : E, ‖f (x + h) - f x‖ₑ ^ 2) =
      ∫⁻ ξ : E, ENNReal.ofReal (4 * Real.sin (Real.pi * ⟪h, ξ⟫_ℝ) ^ 2) *
        ‖(𝓕 f : Lp ℂ 2 (volume : Measure E)) ξ‖ₑ ^ 2 := by
  have hmeas : AEMeasurable (fun ξ : E ↦ ENNReal.ofReal (4 * Real.sin (Real.pi * ⟪h, ξ⟫_ℝ) ^ 2) *
      ‖(𝓕 (Complex.ofRealCLM.compLp (Complex.reCLM.compLp f)) : Lp ℂ 2 volume) ξ‖ₑ ^ 2) volume :=
    ((by fun_prop : Measurable _).mul
      ((Lp.stronglyMeasurable _).measurable.eNorm.pow_const 2)).aemeasurable
  rw [lintegral_enorm_sub_sq_split,
    TauCeti.RealFracSobolev.lintegral_enorm_sub_sq_eq_fourier (Complex.reCLM.compLp f) h,
    TauCeti.RealFracSobolev.lintegral_enorm_sub_sq_eq_fourier (Complex.imCLM.compLp f) h,
    ← lintegral_add_left' hmeas]
  simp_rw [← mul_add]
  exact lintegral_even_mul_fourier_re_im
    (fun ξ : E ↦ ENNReal.ofReal (4 * Real.sin (Real.pi * ⟪h, ξ⟫_ℝ) ^ 2))
    (by fun_prop : Measurable _).aemeasurable
    (fun ξ ↦ by rw [inner_neg_right, mul_neg, Real.sin_neg, neg_sq]) f

/-- **Complex Fourier--Gagliardo equivalence**: for `[Nontrivial E]`, `0 < s < 1`, and
`f ∈ L²(E; ℂ)`, `gagliardoLIntegralℂ s f` equals `gagliardoConst E s` times
`∫⁻ ξ, (2π ‖ξ‖)^{2s} ‖(𝓕 f) ξ‖ₑ²`. -/
theorem gagliardoLIntegralℂ_eq_mul_fourier [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (f : Lp ℂ 2 (volume : Measure E)) :
    gagliardoLIntegralℂ s f =
      TauCeti.RealFracSobolev.gagliardoConst E s *
        ∫⁻ ξ : E, ENNReal.ofReal ((2 * Real.pi * ‖ξ‖) ^ (2 * s)) *
          ‖(𝓕 f : Lp ℂ 2 (volume : Measure E)) ξ‖ₑ ^ 2 := by
  set u := Complex.reCLM.compLp f
  set v := Complex.imCLM.compLp f
  have hsum : gagliardoLIntegralℂ s f =
      TauCeti.RealFracSobolev.gagliardoLIntegral s u +
        TauCeti.RealFracSobolev.gagliardoLIntegral s v := by
    rw [gagliardoLIntegralℂ_def, TauCeti.RealFracSobolev.gagliardoLIntegral_def,
      TauCeti.RealFracSobolev.gagliardoLIntegral_def]
    simp_rw [lintegral_enorm_sub_sq_split f, mul_add]
    have hmeas_prod : Measurable (fun p : E × E ↦ ‖u (p.1 + p.2) - u p.1‖ₑ ^ 2) :=
      (((Lp.stronglyMeasurable u).measurable.comp (measurable_fst.add measurable_snd)).sub
        ((Lp.stronglyMeasurable u).measurable.comp measurable_fst)).eNorm.pow_const 2
    have hmeas_outer : AEMeasurable (fun h : E ↦ ‖h‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) *
        ∫⁻ x : E, ‖u (x + h) - u x‖ₑ ^ 2) volume :=
      ((measurable_eNorm.pow_const _).mul
        (Measurable.lintegral_prod_left' hmeas_prod)).aemeasurable
    exact lintegral_add_left' hmeas_outer _
  have hmeas_f : AEMeasurable (fun ξ : E ↦ ENNReal.ofReal ((2 * Real.pi * ‖ξ‖) ^ (2 * s)) *
      ‖(𝓕 (Complex.ofRealCLM.compLp u) : Lp ℂ 2 volume) ξ‖ₑ ^ 2) volume :=
    ((by fun_prop : Measurable _).mul
      ((Lp.stronglyMeasurable _).measurable.eNorm.pow_const 2)).aemeasurable
  rw [hsum, TauCeti.RealFracSobolev.gagliardoLIntegral_eq_mul_fourier hs₀ hs₁ u,
    TauCeti.RealFracSobolev.gagliardoLIntegral_eq_mul_fourier hs₀ hs₁ v, ← mul_add]
  congr 1
  rw [← lintegral_add_left' hmeas_f]
  simp_rw [← mul_add]
  exact lintegral_even_mul_fourier_re_im
    (fun ξ : E ↦ ENNReal.ofReal ((2 * Real.pi * ‖ξ‖) ^ (2 * s)))
    (by fun_prop : Measurable _).aemeasurable (fun ξ ↦ by rw [norm_neg]) f

/-- **Complex Fourier--Gagliardo equivalence in terms of `homSobolevNorm`**: when
`MeasureTheory.Lp.MemHomSobolev s f`, `gagliardoLIntegralℂ s f` equals
`gagliardoConst E s * ENNReal.ofReal (homSobolevNorm s f ^ 2)`. -/
theorem gagliardoLIntegralℂ_eq_mul_homSobolevNorm [Nontrivial E] {s : ℝ} (hs₀ : 0 < s)
    (hs₁ : s < 1) {f : Lp ℂ 2 (volume : Measure E)} (hf : MeasureTheory.Lp.MemHomSobolev s f) :
    gagliardoLIntegralℂ s f =
      TauCeti.RealFracSobolev.gagliardoConst E s *
        ENNReal.ofReal (MeasureTheory.Lp.homSobolevNorm s f ^ 2) := by
  rw [gagliardoLIntegralℂ_eq_mul_fourier hs₀ hs₁ f]
  congr 1
  have hsq : ENNReal.ofReal (MeasureTheory.Lp.homSobolevNorm s f ^ 2) =
      ENNReal.ofReal ((2 * Real.pi) ^ (2 * s)) * weightedL2Norm s (𝓕 f) ^ 2 := by
    rw [ENNReal.ofReal_pow (MeasureTheory.Lp.homSobolevNorm_nonneg s f),
      ennreal_homSobolevNorm_eq_mul_weightedL2Norm hf, mul_pow,
      ← ENNReal.ofReal_pow (by positivity), ← Real.rpow_two ((2 * Real.pi) ^ s),
      ← Real.rpow_mul (by positivity), mul_comm s 2]
  rw [hsq, weightedL2Norm_sq_eq_lintegral, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun ξ ↦ ?_
  rw [Real.mul_rpow (by positivity) (norm_nonneg ξ),
    ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) (2 * s)), mul_assoc]

/-- **Fourier-dual Plancherel--Gagliardo identity**: for `[Nontrivial E]`, `0 < r < 1`, and
`f ∈ L²(E; ℂ)`, `gagliardoLIntegralℂ r (𝓕 f)` equals
`gagliardoConst E r * ENNReal.ofReal ((2π)^{2r}) * weightedL2Norm r f ^ 2`. -/
theorem gagliardoLIntegralℂ_fourier [Nontrivial E] {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1)
    (f : Lp ℂ 2 (volume : Measure E)) :
    gagliardoLIntegralℂ r (𝓕 f) =
      TauCeti.RealFracSobolev.gagliardoConst E r * ENNReal.ofReal ((2 * Real.pi) ^ (2 * r)) *
        weightedL2Norm r f ^ 2 := by
  rw [gagliardoLIntegralℂ_eq_mul_fourier hr₀ hr₁ (𝓕 f), mul_assoc]
  congr 1
  have h1 : (∫⁻ ξ : E, ENNReal.ofReal ((2 * Real.pi * ‖ξ‖) ^ (2 * r)) *
        ‖(𝓕 (𝓕 f) : Lp ℂ 2 (volume : Measure E)) ξ‖ₑ ^ 2) =
      ∫⁻ ξ : E, ENNReal.ofReal ((2 * Real.pi * ‖ξ‖) ^ (2 * r)) * ‖f (-ξ)‖ₑ ^ 2 :=
    lintegral_congr_ae ((fourier_fourier_L2 f).mono fun ξ hξ ↦ by simp only [hξ])
  have hneg : (∫⁻ ξ : E, ENNReal.ofReal ((2 * Real.pi * ‖ξ‖) ^ (2 * r)) * ‖f (-ξ)‖ₑ ^ 2) =
      ∫⁻ x : E, ENNReal.ofReal ((2 * Real.pi * ‖x‖) ^ (2 * r)) * ‖f x‖ₑ ^ 2 := by
    have hmp := (Measure.measurePreserving_neg (volume : Measure E)).lintegral_comp_emb
      (Homeomorph.neg E).measurableEmbedding
      (fun x : E ↦ ENNReal.ofReal ((2 * Real.pi * ‖x‖) ^ (2 * r)) * ‖f x‖ₑ ^ 2)
    simpa [norm_neg] using hmp
  rw [h1, hneg, weightedL2Norm_sq_eq_lintegral, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun x ↦ ?_
  rw [Real.mul_rpow (by positivity) (norm_nonneg x),
    ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) (2 * r)), mul_assoc]

end GagliardoComplex

/-! ### Part 4: Gaussian non-vacuity witness -/

section GaussianWitness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The standard Gaussian `x ↦ exp(-‖x‖²)` has strictly positive `L²(E; ℂ)` norm. -/
theorem norm_toLp_gaussian_pos :
    0 < ‖(SchwartzMap.gaussian (V := E) (b := (1 : ℂ)) (by norm_num)).toLp 2‖ := by
  let g : 𝓢(E, ℂ) := SchwartzMap.gaussian (V := E) (b := (1 : ℂ)) (by norm_num)
  refine norm_pos_iff.2 fun h0 ↦ ?_
  have hae := (g.coeFn_toLp 2).symm.trans (h0 ▸ Lp.coeFn_zero ℂ 2 (volume : Measure E))
  have heq := congrFun ((g.continuous.ae_eq_iff_eq (volume : Measure E) continuous_zero).1 hae) 0
  have h1 : g 0 = 1 := by simp [g, SchwartzMap.gaussian_apply]
  rw [h1, Pi.zero_apply] at heq
  exact one_ne_zero heq

/-- On any nontrivial finite-dimensional inner product space `E`, the standard Gaussian has
nonzero `weightedL2Norm r` for every `r : ℝ`. -/
theorem weightedL2Norm_gaussian_ne_zero [Nontrivial E] (r : ℝ) :
    weightedL2Norm r
      ((SchwartzMap.gaussian (V := E) (b := (1 : ℂ)) (by norm_num)).toLp 2) ≠ 0 := by
  set g : 𝓢(E, ℂ) := SchwartzMap.gaussian (V := E) (b := (1 : ℂ)) (by norm_num)
  intro h0
  rw [weightedL2Norm_def] at h0
  have hae := (eLpNorm_eq_zero_iff (two_ne_zero : (2 : ℝ≥0∞) ≠ 0)).1 h0
  have hae' : ∀ᵐ x : E ∂volume, (‖x‖ ^ r : ℝ) • g x = 0 := by
    filter_upwards [hae, g.coeFn_toLp 2] with x hx1 hx2
    rw [hx2] at hx1
    exact hx1
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E)
  have hzero : volume (ball x₀ (‖x₀‖ / 2)) = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.1 hae')
    simp only [Set.mem_ofPred_eq]
    rw [mem_ball, dist_eq_norm] at hx
    have hx_pos : 0 < ‖x‖ := by
      have htri := norm_sub_norm_le x₀ x
      rw [norm_sub_rev] at htri
      linarith [norm_pos_iff.2 hx₀]
    rw [Complex.real_smul]
    refine mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos hx_pos r).ne') ?_
    rw [SchwartzMap.gaussian_apply]
    exact Complex.exp_ne_zero _
  exact (isOpen_ball.measure_pos volume ⟨x₀, mem_ball_self (by positivity)⟩).ne' hzero

/-- The standard Gaussian has finite `weightedL2Norm r` for every `r ≥ 0`. -/
theorem weightedL2Norm_gaussian_lt_top {r : ℝ} (hr : 0 ≤ r) :
    weightedL2Norm r
      ((SchwartzMap.gaussian (V := E) (b := (1 : ℂ)) (by norm_num)).toLp 2) < ∞ :=
  weightedL2Norm_schwartz_lt_top hr _

/-- **Non-vacuity witness** on any nontrivial finite-dimensional real inner product space `E`:
the standard Gaussian `g(x) = exp(-‖x‖²)` has strictly positive `L²` norm, nonzero
`weightedL2Norm r` for all `r : ℝ`, and finite `weightedL2Norm r` for all `r ≥ 0`. -/
theorem exists_gaussian_weightedL2Norm_witness [Nontrivial E] :
    ∃ g : 𝓢(E, ℂ),
      (∀ x : E, g x = Complex.exp (-(‖x‖ ^ 2 : ℝ))) ∧
      0 < ‖g.toLp 2‖ ∧
      (∀ r : ℝ, weightedL2Norm r (g.toLp 2) ≠ 0) ∧
      (∀ r : ℝ, 0 ≤ r → weightedL2Norm r (g.toLp 2) < ∞) := by
  refine ⟨SchwartzMap.gaussian (V := E) (b := (1 : ℂ)) (by norm_num), fun x ↦ ?_,
    norm_toLp_gaussian_pos, weightedL2Norm_gaussian_ne_zero, fun r hr ↦
    weightedL2Norm_gaussian_lt_top hr⟩
  simp [SchwartzMap.gaussian_apply]

end GaussianWitness

end WeightedSobolev
