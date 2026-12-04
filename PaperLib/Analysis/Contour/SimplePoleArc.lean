module

public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import TauCeti.Analysis.Contour.Residue.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Contour.Residue.SimplePole

/-!
# Simple-Pole Circular Arc Integrals and Indentation Limits

Circular arc integrals `Complex.arcIntegral` over arbitrary angular intervals `θ₁..θ₂` centered at
`z₀ : ℂ` with radius `ε : ℝ`, asymptotic shrinking-arc limits when `(z - z₀) • f z → L` along
`𝓝[≠] z₀`, specialization to simple-pole and removable-singularity residues via
`TauCeti.Contour.residue`, quarter-circle indentation limits, real-segment imaginary-part
vanishing, and combined real-segment plus quarter-circle imaginary-part limits.

## Main declarations

- `Complex.arcIntegral`: circular arc integral `∫ θ in θ₁..θ₂, deriv (circleMap z₀ ε) θ • f ...`,
  together with `arcIntegral_def`, `arcIntegral_apply`, `arcIntegral_zero`, `arcIntegral_self`,
  `arcIntegral_radius_zero`, `arcIntegral_symm`, `arcIntegral_eq_circleIntegral`,
  `arcIntegral_smul`, `arcIntegral_const_mul`, `arcIntegral_congr`, `arcIntegral_add`.
- `Complex.tendsto_arcIntegral_of_tendsto_sub_smul`: Banach-valued shrinking-arc limit
  `((θ₂ - θ₁ : ℂ) * Complex.I) • L` whenever `(z - z₀) • f z → L` on `𝓝[≠] z₀` and `f` is
  continuous on small circles `Metric.sphere z₀ ε`.
- `Complex.tendsto_arcIntegral_residue`, `Complex.tendsto_quarterCircle_residue`: meromorphic
  arc and quarter-circle limits at points with `((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f z₀`.
- `Complex.im_intervalIntegral_ofReal`, `Complex.im_intervalIntegral_eq_zero_of_im_eq_zero`,
  `Complex.tendsto_im_realSegment_add_quarterCircle_residue`: vanishing imaginary part of
  real-valued interval integrals and the combined real-segment plus quarter-circle limit.
- `Complex.arcIntegral_sub_inv`, `Complex.arcIntegral_sub_inv_quarterCircle`,
  `Complex.im_realSegment_add_quarterCircle_sub_inv`, `Complex.arcIntegral_const`,
  `Complex.arcIntegral_sub_sq_inv_quarterCircle`: concrete base and sharpness witnesses under
  standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped Real

namespace Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-! ### Circular Arc Integrals and Basic Properties -/

section ArcIntegralAPI

private lemma intervalIntegrable_deriv_circleMap_smul {f : ℂ → E} {z₀ : ℂ} {ε θ₁ θ₂ : ℝ}
    (hf : IntervalIntegrable (fun θ ↦ f (circleMap z₀ ε θ)) volume θ₁ θ₂) :
    IntervalIntegrable (fun θ ↦ deriv (circleMap z₀ ε) θ • f (circleMap z₀ ε θ))
      volume θ₁ θ₂ := by
  have hcont : Continuous fun θ : ℝ ↦ deriv (circleMap z₀ ε) θ := by
    rw [funext (deriv_circleMap z₀ ε)]
    fun_prop
  exact hf.continuousOn_smul hcont.continuousOn

/-- Circular arc integral of `f : ℂ → E` centered at `z₀` with radius `ε` over the angular
interval `θ₁..θ₂`, defined as `∫ θ in θ₁..θ₂, deriv (circleMap z₀ ε) θ • f (circleMap z₀ ε θ)`. -/
def arcIntegral (f : ℂ → E) (z₀ : ℂ) (ε θ₁ θ₂ : ℝ) : E :=
  ∫ θ in θ₁..θ₂, deriv (circleMap z₀ ε) θ • f (circleMap z₀ ε θ)

/-- Definitional formula for `arcIntegral`. -/
theorem arcIntegral_def (f : ℂ → E) (z₀ : ℂ) (ε θ₁ θ₂ : ℝ) :
    arcIntegral f z₀ ε θ₁ θ₂ =
      ∫ θ in θ₁..θ₂, deriv (circleMap z₀ ε) θ • f (circleMap z₀ ε θ) := by rfl

/-- Expanded integrand form of `arcIntegral` using
`deriv (circleMap z₀ ε) θ = circleMap 0 ε θ * Complex.I`. -/
@[grind =]
theorem arcIntegral_apply (f : ℂ → E) (z₀ : ℂ) (ε θ₁ θ₂ : ℝ) :
    arcIntegral f z₀ ε θ₁ θ₂ =
      ∫ θ in θ₁..θ₂, (circleMap 0 ε θ * Complex.I) • f (circleMap z₀ ε θ) := by
  simp only [arcIntegral_def, deriv_circleMap]

/-- Integrating the zero function over any circular arc yields `0`. -/
@[simp]
theorem arcIntegral_zero (z₀ : ℂ) (ε θ₁ θ₂ : ℝ) :
    arcIntegral (fun _ ↦ (0 : E)) z₀ ε θ₁ θ₂ = 0 := by
  simp [arcIntegral_def]

/-- Integrating over a degenerate angular interval `θ..θ` yields `0`. -/
@[simp]
theorem arcIntegral_self (f : ℂ → E) (z₀ : ℂ) (ε θ : ℝ) :
    arcIntegral f z₀ ε θ θ = 0 := by
  simp [arcIntegral_def]

/-- Integrating over a circle of radius `0` yields `0`. -/
@[simp]
theorem arcIntegral_radius_zero (f : ℂ → E) (z₀ : ℂ) (θ₁ θ₂ : ℝ) :
    arcIntegral f z₀ 0 θ₁ θ₂ = 0 := by
  simp [arcIntegral_apply, circleMap]

/-- Reversing the orientation of an angular arc negates `arcIntegral`. -/
theorem arcIntegral_symm (f : ℂ → E) (z₀ : ℂ) (ε θ₁ θ₂ : ℝ) :
    arcIntegral f z₀ ε θ₂ θ₁ = -arcIntegral f z₀ ε θ₁ θ₂ := by
  rw [arcIntegral_def, arcIntegral_def, intervalIntegral.integral_symm]

/-- Over the full period `0..(2 * π)`, `arcIntegral` coincides with Mathlib's `circleIntegral`. -/
theorem arcIntegral_eq_circleIntegral (f : ℂ → E) (z₀ : ℂ) (ε : ℝ) :
    arcIntegral f z₀ ε 0 (2 * Real.pi) = ∮ z in C(z₀, ε), f z := by rfl

/-- Scalar homogeneity of `arcIntegral`. -/
@[simp]
theorem arcIntegral_smul {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E] [SMulCommClass 𝕜 ℂ E]
    (a : 𝕜) (f : ℂ → E) (z₀ : ℂ) (ε θ₁ θ₂ : ℝ) :
    arcIntegral (fun z ↦ a • f z) z₀ ε θ₁ θ₂ = a • arcIntegral f z₀ ε θ₁ θ₂ := by
  simp only [arcIntegral_def, ← smul_comm a (_ : ℂ) (_ : E), intervalIntegral.integral_smul]

/-- Complex-scalar homogeneity of `arcIntegral` for scalar-valued integrands. -/
@[simp]
theorem arcIntegral_const_mul (a : ℂ) (f : ℂ → ℂ) (z₀ : ℂ) (ε θ₁ θ₂ : ℝ) :
    arcIntegral (fun z ↦ a * f z) z₀ ε θ₁ θ₂ = a * arcIntegral f z₀ ε θ₁ θ₂ :=
  arcIntegral_smul a f z₀ ε θ₁ θ₂

/-- Angular pointwise congruence for `arcIntegral` on `Set.uIcc θ₁ θ₂`. -/
theorem arcIntegral_congr {f g : ℂ → E} {z₀ : ℂ} {ε θ₁ θ₂ : ℝ}
    (h : ∀ θ ∈ Set.uIcc θ₁ θ₂, f (circleMap z₀ ε θ) = g (circleMap z₀ ε θ)) :
    arcIntegral f z₀ ε θ₁ θ₂ = arcIntegral g z₀ ε θ₁ θ₂ := by
  rw [arcIntegral_def, arcIntegral_def]
  exact intervalIntegral.integral_congr fun θ hθ ↦ by rw [h θ hθ]

/-- Sphere pointwise congruence for `arcIntegral` when `0 ≤ ε`. -/
theorem arcIntegral_congr_sphere {f g : ℂ → E} {z₀ : ℂ} {ε θ₁ θ₂ : ℝ} (hε : 0 ≤ ε)
    (h : Set.EqOn f g (Metric.sphere z₀ ε)) :
    arcIntegral f z₀ ε θ₁ θ₂ = arcIntegral g z₀ ε θ₁ θ₂ :=
  arcIntegral_congr fun θ _ ↦ h (circleMap_mem_sphere z₀ hε θ)

/-- Additivity of `arcIntegral` with respect to the integrand. -/
theorem arcIntegral_add {f g : ℂ → E} {z₀ : ℂ} {ε θ₁ θ₂ : ℝ}
    (hf : IntervalIntegrable (fun θ ↦ f (circleMap z₀ ε θ)) volume θ₁ θ₂)
    (hg : IntervalIntegrable (fun θ ↦ g (circleMap z₀ ε θ)) volume θ₁ θ₂) :
    arcIntegral (f + g) z₀ ε θ₁ θ₂ =
      arcIntegral f z₀ ε θ₁ θ₂ + arcIntegral g z₀ ε θ₁ θ₂ := by
  simp only [arcIntegral_def, Pi.add_apply, smul_add]
  exact intervalIntegral.integral_add
    (intervalIntegrable_deriv_circleMap_smul hf)
    (intervalIntegrable_deriv_circleMap_smul hg)

/-- Subtractivity of `arcIntegral` with respect to the integrand. -/
theorem arcIntegral_sub {f g : ℂ → E} {z₀ : ℂ} {ε θ₁ θ₂ : ℝ}
    (hf : IntervalIntegrable (fun θ ↦ f (circleMap z₀ ε θ)) volume θ₁ θ₂)
    (hg : IntervalIntegrable (fun θ ↦ g (circleMap z₀ ε θ)) volume θ₁ θ₂) :
    arcIntegral (f - g) z₀ ε θ₁ θ₂ =
      arcIntegral f z₀ ε θ₁ θ₂ - arcIntegral g z₀ ε θ₁ θ₂ := by
  simp only [arcIntegral_def, Pi.sub_apply, smul_sub]
  exact intervalIntegral.integral_sub
    (intervalIntegrable_deriv_circleMap_smul hf)
    (intervalIntegrable_deriv_circleMap_smul hg)

/-- Interval additivity of `arcIntegral` across adjacent angular intervals. -/
theorem arcIntegral_add_adjacent_intervals {f : ℂ → E} {z₀ : ℂ} {ε θ₁ θ₂ θ₃ : ℝ}
    (h₁₂ : IntervalIntegrable (fun θ ↦ f (circleMap z₀ ε θ)) volume θ₁ θ₂)
    (h₂₃ : IntervalIntegrable (fun θ ↦ f (circleMap z₀ ε θ)) volume θ₂ θ₃) :
    arcIntegral f z₀ ε θ₁ θ₂ + arcIntegral f z₀ ε θ₂ θ₃ = arcIntegral f z₀ ε θ₁ θ₃ := by
  rw [arcIntegral_def, arcIntegral_def, arcIntegral_def]
  exact intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_deriv_circleMap_smul h₁₂)
    (intervalIntegrable_deriv_circleMap_smul h₂₃)

/-- Factoring `Complex.I` out of `arcIntegral` via `deriv (circleMap z₀ ε) θ =
`I * (circleMap z₀ ε θ - z₀)`. -/
theorem arcIntegral_eq_I_smul_integral_sub_smul (f : ℂ → E) (z₀ : ℂ) (ε θ₁ θ₂ : ℝ) :
    arcIntegral f z₀ ε θ₁ θ₂ =
      Complex.I • ∫ θ in θ₁..θ₂, (circleMap z₀ ε θ - z₀) • f (circleMap z₀ ε θ) := by
  rw [arcIntegral_apply, ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [circleMap_sub_center, smul_smul, mul_comm]

end ArcIntegralAPI

/-! ### Shrinking-Arc and Simple-Pole Residue Limits -/

section ArcLimits

private lemma continuousOn_circleMap_sub_smul {f : ℂ → E} {z₀ : ℂ} {ε : ℝ} (hε : 0 ≤ ε)
    (hf : ContinuousOn f (Metric.sphere z₀ ε)) :
    Continuous fun θ : ℝ ↦ (circleMap z₀ ε θ - z₀) • f (circleMap z₀ ε θ) := by
  have hcomp : Continuous fun θ : ℝ ↦ f (circleMap z₀ ε θ) :=
    hf.comp_continuous (continuous_circleMap z₀ ε) (circleMap_mem_sphere z₀ hε)
  exact ((continuous_circleMap z₀ ε).sub continuous_const).smul hcomp

private lemma eventually_continuousOn_sphere_of_meromorphicAt {f : ℂ → E} {z₀ : ℂ}
    (hf : MeromorphicAt f z₀) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ContinuousOn f (Metric.sphere z₀ ε) := by
  obtain ⟨δ, hδ, hcont⟩ :=
    (Metric.nhdsWithin_basis_ball (x := z₀) (s := ({z₀}ᶜ : Set ℂ))).eventually_iff.mp
      hf.eventually_continuousAt
  refine Filter.eventually_of_mem (Ioo_mem_nhdsGT hδ) fun ε hε z hz ↦ ?_
  have hdist : dist z z₀ = ε := Metric.mem_sphere.mp hz
  have hz_ball : z ∈ Metric.ball z₀ δ := Metric.mem_ball.mpr (hdist.symm ▸ hε.2)
  have hz_ne : z ≠ z₀ := by
    intro heq
    rw [heq, dist_self] at hdist
    exact hε.1.ne hdist
  exact (hcont ⟨hz_ball, hz_ne⟩).continuousWithinAt

/-- **Shrinking-arc limit theorem.** If `(z - z₀) • f z → L` along `𝓝[≠] z₀` and `f` is
continuous on spheres `Metric.sphere z₀ ε` for sufficiently small `ε > 0`, then the circular arc
integral `arcIntegral f z₀ ε θ₁ θ₂` converges to `((θ₂ - θ₁ : ℂ) * Complex.I) • L` as
`ε → 0⁺`. -/
theorem tendsto_arcIntegral_of_tendsto_sub_smul [CompleteSpace E] {f : ℂ → E} {z₀ : ℂ} {L : E}
    {θ₁ θ₂ : ℝ} (hL : Tendsto (fun z ↦ (z - z₀) • f z) (𝓝[≠] z₀) (𝓝 L))
    (hcont : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ContinuousOn f (Metric.sphere z₀ ε)) :
    Tendsto (fun ε ↦ arcIntegral f z₀ ε θ₁ θ₂) (𝓝[>] (0 : ℝ))
      (𝓝 (((θ₂ - θ₁ : ℂ) * Complex.I) • L)) := by
  have hlim_eq : ((θ₂ - θ₁ : ℂ) * Complex.I) • L = Complex.I • ((θ₂ - θ₁) • L) := by
    have hsub : ((θ₂ - θ₁ : ℂ)) = ((θ₂ - θ₁ : ℝ) : ℂ) := by push_cast; rfl
    rw [hsub, mul_comm, ← smul_smul, Complex.coe_smul]
  have hint_to :
      Tendsto (fun ε ↦ ∫ θ in θ₁..θ₂, (circleMap z₀ ε θ - z₀) • f (circleMap z₀ ε θ))
        (𝓝[>] (0 : ℝ)) (𝓝 ((θ₂ - θ₁) • L)) := by
    rw [Metric.tendsto_nhds]
    intro r hr
    have hη : 0 < r / (|θ₂ - θ₁| + 1) := div_pos hr (by positivity)
    obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hL _ hη
    filter_upwards [hcont, Ioo_mem_nhdsGT hδ] with ε hfc hε
    have hε₀ : 0 < ε := hε.1
    have hεδ : ε < δ := hε.2
    have hInt :
        IntervalIntegrable
          (fun θ ↦ (circleMap z₀ ε θ - z₀) • f (circleMap z₀ ε θ)) volume θ₁ θ₂ :=
      (continuousOn_circleMap_sub_smul hε₀.le hfc).intervalIntegrable θ₁ θ₂
    rw [dist_eq_norm, ← intervalIntegral.integral_const L,
      ← intervalIntegral.integral_sub hInt intervalIntegrable_const]
    have hbound :
        ∀ θ ∈ Set.uIoc θ₁ θ₂,
          ‖(circleMap z₀ ε θ - z₀) • f (circleMap z₀ ε θ) - L‖ ≤ r / (|θ₂ - θ₁| + 1) := by
      intro θ _
      have hz_ne : circleMap z₀ ε θ ≠ z₀ := circleMap_ne_center hε₀.ne'
      have hz_dist : dist (circleMap z₀ ε θ) z₀ < δ := by
        rw [dist_eq_norm, circleMap_sub_center, norm_circleMap_zero, abs_of_pos hε₀]
        exact hεδ
      simpa only [dist_eq_norm] using (hball hz_ne hz_dist).le
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    refine hle.trans_lt ?_
    have hmul :
        (r / (|θ₂ - θ₁| + 1)) * |θ₂ - θ₁| < (r / (|θ₂ - θ₁| + 1)) * (|θ₂ - θ₁| + 1) :=
      mul_lt_mul_of_pos_left (lt_add_one _) hη
    rwa [div_mul_cancel₀ _ (by positivity)] at hmul
  have hscaled := (continuous_const_smul Complex.I).continuousAt.tendsto.comp hint_to
  rw [hlim_eq]
  exact hscaled.congr'
    (Eventually.of_forall fun ε ↦ (arcIntegral_eq_I_smul_integral_sub_smul f z₀ ε θ₁ θ₂).symm)

/-- **Simple-pole shrinking-arc limit.** If `f : ℂ → ℂ` is meromorphic at `z₀` with at most a
simple pole (`-1 ≤ meromorphicOrderAt f z₀`), then `arcIntegral f z₀ ε θ₁ θ₂` converges to
`((θ₂ - θ₁ : ℂ) * Complex.I) * TauCeti.Contour.residue f z₀` as `ε → 0⁺`. -/
theorem tendsto_arcIntegral_residue {f : ℂ → ℂ} {z₀ : ℂ} (θ₁ θ₂ : ℝ)
    (hf : MeromorphicAt f z₀)
    (hord : ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f z₀) :
    Tendsto (fun ε ↦ arcIntegral f z₀ ε θ₁ θ₂) (𝓝[>] (0 : ℝ))
      (𝓝 (((θ₂ - θ₁ : ℂ) * Complex.I) * TauCeti.Contour.residue f z₀)) := by
  have hL :
      Tendsto (fun z ↦ (z - z₀) • f z) (𝓝[≠] z₀) (𝓝 (TauCeti.Contour.residue f z₀)) := by
    simpa only [smul_eq_mul] using
      TauCeti.Contour.tendsto_sub_mul_nhds_residue hf (by exact_mod_cast hord)
  simpa only [smul_eq_mul] using
    tendsto_arcIntegral_of_tendsto_sub_smul hL (eventually_continuousOn_sphere_of_meromorphicAt hf)

/-- **Quarter-circle simple-pole limit.** Specialization of `tendsto_arcIntegral_residue` to the
first-quadrant quarter-circle `[0, π / 2]`. -/
theorem tendsto_quarterCircle_residue {f : ℂ → ℂ} {z₀ : ℂ}
    (hf : MeromorphicAt f z₀)
    (hord : ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f z₀) :
    Tendsto (fun ε ↦ arcIntegral f z₀ ε 0 (Real.pi / 2)) (𝓝[>] (0 : ℝ))
      (𝓝 (((Real.pi / 2 : ℂ) * Complex.I) * TauCeti.Contour.residue f z₀)) := by
  simpa only [ofReal_ofNat, ofReal_div, ofReal_zero, sub_zero] using
    tendsto_arcIntegral_residue 0 (Real.pi / 2) hf hord

end ArcLimits

/-! ### Real-Segment Imaginary-Part Vanishing and Indentation Limit -/

section RealSegment

/-- The imaginary part of the complex interval integral of a real-valued function vanishes. -/
theorem im_intervalIntegral_ofReal (g : ℝ → ℝ) (a b : ℝ) :
    (∫ t in a..b, (g t : ℂ)).im = 0 := by
  rw [intervalIntegral.integral_ofReal, Complex.ofReal_im]

/-- If `f : ℂ → ℂ` has vanishing imaginary part along the real segment `Set.uIcc a b`, then
`(∫ t in a..b, f (t : ℂ)).im = 0`. -/
theorem im_intervalIntegral_eq_zero_of_im_eq_zero {f : ℂ → ℂ} {a b : ℝ}
    (him : ∀ t ∈ Set.uIcc a b, (f (t : ℂ)).im = 0) :
    (∫ t in a..b, f (t : ℂ)).im = 0 := by
  have heq : Set.EqOn (fun t : ℝ ↦ f (t : ℂ)) (fun t : ℝ ↦ ((f (t : ℂ)).re : ℂ))
      (Set.uIcc a b) := fun t ht ↦ Complex.ext rfl (by simp [him t ht])
  rw [intervalIntegral.integral_congr heq, im_intervalIntegral_ofReal]

/-- **Real-segment plus quarter-circle indentation limit.** If `x₀ < r_in`, `f` is meromorphic at
`(x₀ : ℂ)` with at most a simple pole, and `f` is continuous and real-valued along `(x₀, r_in]`,
then the imaginary part of `(∫ t in r_in..(x₀ + ε), f (t : ℂ)) + arcIntegral f (x₀ : ℂ) ε 0 (π / 2)`
converges to `(π / 2) * (TauCeti.Contour.residue f (x₀ : ℂ)).re` as `ε → 0⁺`. -/
theorem tendsto_im_realSegment_add_quarterCircle_residue {f : ℂ → ℂ} {x₀ r_in : ℝ}
    (hx : x₀ < r_in) (hf : MeromorphicAt f (x₀ : ℂ))
    (hord : ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f (x₀ : ℂ))
    (hreal : ∀ t ∈ Set.Ioc x₀ r_in,
      ContinuousAt (fun s : ℝ ↦ f (s : ℂ)) t ∧ (f (t : ℂ)).im = 0) :
    Tendsto (fun ε ↦ ((∫ t in r_in..(x₀ + ε), f (t : ℂ)) +
      arcIntegral f (x₀ : ℂ) ε 0 (Real.pi / 2)).im)
      (𝓝[>] (0 : ℝ)) (𝓝 ((Real.pi / 2) * (TauCeti.Contour.residue f (x₀ : ℂ)).re)) := by
  have hlim_im :
      Tendsto (fun ε ↦ (arcIntegral f (x₀ : ℂ) ε 0 (Real.pi / 2)).im) (𝓝[>] (0 : ℝ))
        (𝓝 (((Real.pi / 2 : ℂ) * Complex.I) * TauCeti.Contour.residue f (x₀ : ℂ)).im) :=
    Complex.continuous_im.continuousAt.tendsto.comp (tendsto_quarterCircle_residue hf hord)
  have hre_eq :
      (((Real.pi / 2 : ℂ) * Complex.I) * TauCeti.Contour.residue f (x₀ : ℂ)).im =
        (Real.pi / 2) * (TauCeti.Contour.residue f (x₀ : ℂ)).re := by
    have hcast : (Real.pi / 2 : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, mul_assoc, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    simp
  rw [hre_eq] at hlim_im
  refine hlim_im.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hx)] with ε hε
  have hsub : Set.uIcc r_in (x₀ + ε) ⊆ Set.Ioc x₀ r_in := by
    intro t ht
    rw [Set.uIcc_of_ge (by linarith [hε.2])] at ht
    exact ⟨by linarith [hε.1, ht.1], ht.2⟩
  have hcont_seg : ContinuousOn (fun s : ℝ ↦ f (s : ℂ)) (Set.uIcc r_in (x₀ + ε)) :=
    fun t ht ↦ (hreal t (hsub ht)).1.continuousWithinAt
  have hint_seg :
      IntervalIntegrable (fun s : ℝ ↦ f (s : ℂ)) volume r_in (x₀ + ε) :=
    hcont_seg.intervalIntegrable
  have him_zero : (∫ t in r_in..(x₀ + ε), f (t : ℂ)).im = 0 := by
    have hcomm := Complex.imCLM.intervalIntegral_comp_comm hint_seg
    simp only [Complex.imCLM_apply] at hcomm
    rw [← hcomm]
    have heq : Set.EqOn (fun t : ℝ ↦ (f (t : ℂ)).im) (fun _ ↦ (0 : ℝ))
        (Set.uIcc r_in (x₀ + ε)) := fun t ht ↦ (hreal t (hsub ht)).2
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_zero]
  rw [Complex.add_im, him_zero, zero_add]

end RealSegment

/-! ### Base Cases and Sharpness Witnesses -/

section Witnesses

/-- Exact circular arc integral of the elementary simple pole `(z - z₀)⁻¹` for `ε ≠ 0`. -/
theorem arcIntegral_sub_inv (z₀ : ℂ) {ε : ℝ} (hε : ε ≠ 0) (θ₁ θ₂ : ℝ) :
    arcIntegral (fun z ↦ (z - z₀)⁻¹) z₀ ε θ₁ θ₂ = (θ₂ - θ₁ : ℂ) * Complex.I := by
  rw [arcIntegral_apply]
  have heq :
      Set.EqOn (fun θ ↦ (circleMap 0 ε θ * Complex.I) • (circleMap z₀ ε θ - z₀)⁻¹)
        (fun _ ↦ Complex.I) (Set.uIcc θ₁ θ₂) := by
    intro θ _
    dsimp only
    rw [smul_eq_mul, circleMap_sub_center, mul_assoc, mul_comm Complex.I, ← mul_assoc,
      mul_inv_cancel₀ (circleMap_ne_center hε), one_mul]
  rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const,
    Complex.real_smul]
  push_cast
  rfl

/-- Exact quarter-circle integral of `(z - z₀)⁻¹` for `ε ≠ 0`: `(π / 2) * I`. -/
theorem arcIntegral_sub_inv_quarterCircle (z₀ : ℂ) {ε : ℝ} (hε : ε ≠ 0) :
    arcIntegral (fun z ↦ (z - z₀)⁻¹) z₀ ε 0 (Real.pi / 2) =
      (Real.pi / 2 : ℂ) * Complex.I := by
  simpa only [ofReal_div, ofReal_ofNat, ofReal_zero, sub_zero] using
    arcIntegral_sub_inv z₀ hε 0 (Real.pi / 2)

/-- Combined real-segment plus quarter-circle imaginary part for `(z - x₀)⁻¹` equals `π / 2`
for every `ε ≠ 0`. -/
theorem im_realSegment_add_quarterCircle_sub_inv (x₀ r_in : ℝ) {ε : ℝ} (hε : ε ≠ 0) :
    ((∫ t in r_in..(x₀ + ε), ((t : ℂ) - (x₀ : ℂ))⁻¹) +
      arcIntegral (fun z ↦ (z - (x₀ : ℂ))⁻¹) (x₀ : ℂ) ε 0 (Real.pi / 2)).im =
      Real.pi / 2 := by
  have him_seg : (∫ t in r_in..(x₀ + ε), ((t : ℂ) - (x₀ : ℂ))⁻¹).im = 0 := by
    refine im_intervalIntegral_eq_zero_of_im_eq_zero (f := fun z ↦ (z - (x₀ : ℂ))⁻¹) fun t _ ↦ ?_
    have hcast : ((t : ℂ) - (x₀ : ℂ))⁻¹ = (((t - x₀)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.ofReal_im]
  rw [Complex.add_im, him_seg, zero_add, arcIntegral_sub_inv_quarterCircle (x₀ : ℂ) hε]
  have hcast : (Real.pi / 2 : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  simp

/-- Exact arc integral of a constant function `fun _ ↦ c` (order `≥ 0`), which vanishes as
`ε → 0⁺` in contrast to a simple pole. -/
theorem arcIntegral_const [CompleteSpace E] (c : E) (z₀ : ℂ) (ε θ₁ θ₂ : ℝ) :
    arcIntegral (fun _ ↦ c) z₀ ε θ₁ θ₂ =
      (circleMap z₀ ε θ₂ - circleMap z₀ ε θ₁) • c := by
  rw [arcIntegral_def]
  simp_rw [deriv_circleMap]
  rw [intervalIntegral.integral_smul_const]
  congr 1
  have hderiv :
      ∀ θ ∈ Set.uIcc θ₁ θ₂, HasDerivAt (circleMap z₀ ε) (circleMap 0 ε θ * Complex.I) θ :=
    fun θ _ ↦ hasDerivAt_circleMap z₀ ε θ
  have hint : IntervalIntegrable (fun θ ↦ circleMap 0 ε θ * Complex.I) volume θ₁ θ₂ :=
    ((continuous_circleMap 0 ε).mul continuous_const).intervalIntegrable θ₁ θ₂
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

/-- Double-pole sharpness witness: for `f z = ((z - z₀) ^ 2)⁻¹` (meromorphic order `-2 < -1`),
the quarter-circle integral at `ε ≠ 0` equals `(1 + Complex.I) / (ε : ℂ)`, whose imaginary part
`ε⁻¹` diverges as `ε → 0⁺`. -/
theorem arcIntegral_sub_sq_inv_quarterCircle (z₀ : ℂ) {ε : ℝ} (hε : ε ≠ 0) :
    arcIntegral (fun z ↦ ((z - z₀) ^ 2)⁻¹) z₀ ε 0 (Real.pi / 2) =
      (1 + Complex.I) / (ε : ℂ) := by
  rw [arcIntegral_apply]
  let G : ℝ → ℂ := fun θ ↦ -(ε : ℂ)⁻¹ * Complex.exp (-((θ : ℂ) * Complex.I))
  have hderiv :
      ∀ θ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
        HasDerivAt G
          ((circleMap 0 ε θ * Complex.I) • ((circleMap z₀ ε θ - z₀) ^ 2)⁻¹) θ := by
    intro θ _
    have hexp :
        HasDerivAt (fun s : ℝ ↦ Complex.exp (-((s : ℂ) * Complex.I)))
          (Complex.exp (-((θ : ℂ) * Complex.I)) * (-Complex.I)) θ := by
      have hlin : HasDerivAt (fun s : ℝ ↦ -((s : ℂ) * Complex.I)) (-Complex.I) θ := by
        simpa only [Pi.neg_def, id_eq, Complex.ofReal_one, one_mul] using
          (((hasDerivAt_id θ).ofReal_comp).mul_const Complex.I).neg
      exact hlin.cexp
    have hG := hexp.const_mul (-(ε : ℂ)⁻¹)
    convert hG using 1
    rw [smul_eq_mul, circleMap_sub_center, circleMap_zero]
    have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε
    have hexp_ne : Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    rw [Complex.exp_neg, mul_pow, mul_inv]
    field_simp [hεC, hexp_ne]
  have hint :
      IntervalIntegrable
        (fun θ ↦ (circleMap 0 ε θ * Complex.I) • ((circleMap z₀ ε θ - z₀) ^ 2)⁻¹)
        volume 0 (Real.pi / 2) := by
    have hcont :
        Continuous fun θ : ℝ ↦
          (circleMap 0 ε θ * Complex.I) • ((circleMap z₀ ε θ - z₀) ^ 2)⁻¹ := by
      have hne : ∀ θ : ℝ, (circleMap z₀ ε θ - z₀) ^ 2 ≠ 0 := fun θ ↦ by
        rw [circleMap_sub_center]
        exact pow_ne_zero 2 (circleMap_ne_center hε)
      exact ((continuous_circleMap 0 ε).mul continuous_const).smul
        (Continuous.inv₀ (((continuous_circleMap z₀ ε).sub continuous_const).pow 2) hne)
    exact hcont.intervalIntegrable 0 (Real.pi / 2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hexp_pi : Complex.exp (-(((Real.pi / 2 : ℝ) : ℂ) * Complex.I)) = -Complex.I := by
    rw [Complex.exp_neg]
    push_cast
    rw [Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  simp only [G, Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one, hexp_pi]
  have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε
  field_simp [hεC]
  ring

end Witnesses

end Complex

end
