module

public import PaperLib.Combinatorics.SimpleGraph.MeasurableUnitDistance.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate
import TauCeti.Probability.Distributions.Beta.Symmetric

/-!
# Three-Dimensional Spherical Cosine Integral and Dual Sinc Density Bounds

This module establishes:
1. The exact three-dimensional spherical cosine integral
   `PaperLib.MeasureTheory.integral_cos_two_pi_mul_inner_sphere_three`:
   `∫ u : S², cos(2π ⟨v, u⟩) dσ(u) = sinc(2π ‖v‖)`.
2. The single-triple dual linear-programming upper-density theorem
   `PaperLib.MeasureTheory.upperCubeDensity_le_of_dualSincCertificate_three`:
   every Lebesgue-measurable unit-distance-avoiding set in `ℝ³` satisfies
   `upperCubeDensity B ≤ c₀' + α` whenever `(c₀', w₁, α, t)` forms a valid single-triple
   nonnegative `sinc`-certificate.

## Main declarations

- `PaperLib.MeasureTheory.integral_cos_two_pi_mul_inner_sphere_three`
- `PaperLib.MeasureTheory.upperCubeDensity_le_of_dualSincCertificate_three`
-/

public section

open MeasureTheory
open scoped ENNReal Filter FourierTransform Function InnerProductSpace Topology

namespace PaperLib.MeasureTheory

/-! ### 1. Three-dimensional spherical cosine integral -/

section SphereIntegral

/-- Exact three-dimensional spherical cosine integral: integrating `u ↦ cos(2π ⟨v, u⟩)` against the
uniform probability measure on the unit two-sphere `S² ⊂ ℝ³` yields `Real.sinc (2π ‖v‖)`. -/
theorem integral_cos_two_pi_mul_inner_sphere_three (v : EuclideanSpace ℝ (Fin 3)) :
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      Real.cos (2 * Real.pi * ⟪v, (u : EuclideanSpace ℝ (Fin 3))⟫_ℝ)
      ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) =
    Real.sinc (2 * Real.pi * ‖v‖) := by
  let E := EuclideanSpace ℝ (Fin 3)
  let σ : Measure (Metric.sphere (0 : E) 1) := TauCeti.Probability.uniformSphereMeasure E
  by_cases hv : v = 0
  · subst hv
    simp [Real.sinc_zero]
  · have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    set a : ℝ := 2 * Real.pi * ‖v‖
    have ha_pos : 0 < a := mul_pos (mul_pos two_pos Real.pi_pos) hnorm_pos
    have hd : 2 ≤ Module.finrank ℝ E := by
      rw [finrank_euclideanSpace_fin]
      decide
    have hdim : ((Module.finrank ℝ E : ℝ) - 1) / 2 = 1 := by
      rw [finrank_euclideanSpace_fin]
      norm_num
    have hmap_sphere :
        (∫ u : Metric.sphere (0 : E) 1, Real.cos (2 * Real.pi * ⟪v, (u : E)⟫_ℝ) ∂σ) =
          ∫ y : ℝ, Real.cos (2 * Real.pi * y) ∂(σ.map fun u : Metric.sphere (0 : E) 1 ↦
            ⟪v, (u : E)⟫_ℝ) := by
      symm
      exact integral_map (by fun_prop) (by fun_prop)
    have hmap_beta :
        σ.map (fun u : Metric.sphere (0 : E) 1 ↦ ⟪v, (u : E)⟫_ℝ) =
          ((ProbabilityTheory.betaMeasure 1 1).map (fun x : ℝ ↦ -1 + 2 * x)).map
            (fun z : ℝ ↦ ‖v‖ * z) := by
      rw [TauCeti.Probability.map_inner_uniformSphereMeasure hd v, hdim,
        Measure.map_map (by fun_prop) (by fun_prop)]
      rfl
    have hdens :
        (ProbabilityTheory.betaMeasure 1 1).map (fun x : ℝ ↦ -1 + 2 * x) =
          volume.withDensity ((Set.Ioo (-1 : ℝ) 1).indicator fun _ : ℝ ↦
            ENNReal.ofReal (1 / 2)) := by
      rw [TauCeti.Probability.betaMeasure_map_centered_eq_withDensity]
      congr 1
      ext z
      by_cases hz : z ∈ Set.Ioo (-1 : ℝ) 1
      · simp [hz]
      · simp [hz]
    rw [hmap_sphere, hmap_beta, integral_map (by fun_prop) (by fun_prop), hdens]
    have hf_meas :
        Measurable ((Set.Ioo (-1 : ℝ) 1).indicator fun _ : ℝ ↦ ENNReal.ofReal (1 / 2)) :=
      measurable_const.indicator measurableSet_Ioo
    have hf_lt_top : ∀ᵐ z : ℝ ∂volume,
        ((Set.Ioo (-1 : ℝ) 1).indicator fun _ : ℝ ↦ ENNReal.ofReal (1 / 2)) z < ⊤ :=
      Filter.Eventually.of_forall fun z ↦ by
        by_cases hz : z ∈ Set.Ioo (-1 : ℝ) 1 <;> simp [hz]
    rw [integral_withDensity_eq_integral_toReal_smul hf_meas hf_lt_top]
    have hcongr :
        (fun z : ℝ ↦
          (((Set.Ioo (-1 : ℝ) 1).indicator fun _ : ℝ ↦ ENNReal.ofReal (1 / 2)) z).toReal •
            Real.cos (2 * Real.pi * (‖v‖ * z))) =
        (Set.Ioo (-1 : ℝ) 1).indicator (fun z : ℝ ↦ (1 / 2 : ℝ) * Real.cos (a * z)) := by
      ext z
      by_cases hz : z ∈ Set.Ioo (-1 : ℝ) 1
      · simp [hz, a, mul_assoc]
      · simp [hz]
    rw [hcongr, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left Real.cos ha_pos.ne', integral_cos, smul_eq_mul]
    have hsin_neg : Real.sin (a * (-1)) = -Real.sin a := by
      rw [mul_neg, mul_one, Real.sin_neg]
    rw [mul_one, hsin_neg, Real.sinc_of_ne_zero ha_pos.ne']
    field_simp [ha_pos.ne']
    ring

end SphereIntegral

/-! ### 2. Finite-cube balanced autocorrelation and Parseval identity -/

section ParsevalAutocorrelation

private noncomputable def cubeDensityAt (M : Set (EuclideanSpace ℝ (Fin 3))) (L : ℝ) : ℝ :=
  (volume (M ∩ centeredClosedCube 3 L)).toReal / (2 * L) ^ 3

private noncomputable def cubeBalancedFn (M : Set (EuclideanSpace ℝ (Fin 3))) (L : ℝ) :
    EuclideanSpace ℝ (Fin 3) → ℝ :=
  fun x ↦
    (M ∩ centeredClosedCube 3 L).indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ) x -
      cubeDensityAt M L * (centeredClosedCube 3 L).indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ) x

private theorem cubeDensityAt_nonneg (M : Set (EuclideanSpace ℝ (Fin 3))) (L : ℝ) (hL : 0 ≤ L) :
    0 ≤ cubeDensityAt M L :=
  div_nonneg ENNReal.toReal_nonneg (pow_nonneg (by positivity) 3)

private theorem cubeDensityAt_le_one (M : Set (EuclideanSpace ℝ (Fin 3))) (L : ℝ) (hL : 0 < L) :
    cubeDensityAt M L ≤ 1 := by
  have hpos : 0 < (2 * L) ^ 3 := pow_pos (by positivity) 3
  rw [cubeDensityAt, div_le_one hpos]
  have hvol : volume (M ∩ centeredClosedCube 3 L) ≤ ENNReal.ofReal ((2 * L) ^ 3) :=
    (measure_mono Set.inter_subset_right).trans (volume_centeredClosedCube hL.le).le
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol).trans_eq (ENNReal.toReal_ofReal hpos.le)

private theorem measurable_cubeBalancedFn {M : Set (EuclideanSpace ℝ (Fin 3))}
    (hM : MeasurableSet M) (L : ℝ) :
    Measurable (cubeBalancedFn M L) := by
  have hQ : MeasurableSet (centeredClosedCube 3 L) := measurableSet_centeredClosedCube 3 L
  have hB : MeasurableSet (M ∩ centeredClosedCube 3 L) := hM.inter hQ
  exact (measurable_const.indicator hB).sub
    (measurable_const.mul (measurable_const.indicator hQ))

private theorem cubeBalancedFn_eq_zero_of_notMem (M : Set (EuclideanSpace ℝ (Fin 3))) (L : ℝ)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∉ centeredClosedCube 3 L) :
    cubeBalancedFn M L x = 0 := by
  have hxB : x ∉ M ∩ centeredClosedCube 3 L := fun h ↦ hx h.2
  simp [cubeBalancedFn, hx, hxB]

private theorem abs_cubeBalancedFn_le_one (M : Set (EuclideanSpace ℝ (Fin 3))) {L : ℝ}
    (hL : 0 < L) (x : EuclideanSpace ℝ (Fin 3)) :
    |cubeBalancedFn M L x| ≤ 1 := by
  have h0 : 0 ≤ cubeDensityAt M L := cubeDensityAt_nonneg M L hL.le
  have h1 : cubeDensityAt M L ≤ 1 := cubeDensityAt_le_one M L hL
  dsimp only [cubeBalancedFn]
  by_cases hxQ : x ∈ centeredClosedCube 3 L
  · by_cases hxM : x ∈ M
    · have hxB : x ∈ M ∩ centeredClosedCube 3 L := ⟨hxM, hxQ⟩
      rw [Set.indicator_of_mem hxB, Set.indicator_of_mem hxQ, Pi.one_apply, mul_one, abs_le]
      constructor <;> linarith
    · have hxB : x ∉ M ∩ centeredClosedCube 3 L := fun h ↦ hxM h.1
      rw [Set.indicator_of_notMem hxB, Set.indicator_of_mem hxQ, Pi.one_apply, zero_sub,
        mul_one, abs_neg, abs_of_nonneg h0]
      exact h1
  · have hxB : x ∉ M ∩ centeredClosedCube 3 L := fun h ↦ hxQ h.2
    rw [Set.indicator_of_notMem hxB, Set.indicator_of_notMem hxQ]
    norm_num

private theorem cubeBalancedFn_norm_le_indicator (M : Set (EuclideanSpace ℝ (Fin 3))) {L : ℝ}
    (hL : 0 < L) (x : EuclideanSpace ℝ (Fin 3)) :
    ‖(cubeBalancedFn M L x : ℂ)‖ ≤
      (centeredClosedCube 3 L).indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ) x := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  by_cases hxQ : x ∈ centeredClosedCube 3 L
  · rw [Set.indicator_of_mem hxQ, Pi.one_apply]
    exact abs_cubeBalancedFn_le_one M hL x
  · rw [Set.indicator_of_notMem hxQ, cubeBalancedFn_eq_zero_of_notMem M L hxQ, abs_zero]

private theorem integrable_cubeBalancedFn_complex {M : Set (EuclideanSpace ℝ (Fin 3))}
    (hM : MeasurableSet M) {L : ℝ} (hL : 0 < L) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ (cubeBalancedFn M L x : ℂ)) volume := by
  have hQ_meas : MeasurableSet (centeredClosedCube 3 L) := measurableSet_centeredClosedCube 3 L
  have hQ_lt_top : volume (centeredClosedCube 3 L) < ⊤ := by
    rw [volume_centeredClosedCube hL.le]
    exact ENNReal.ofReal_lt_top
  have hQ_int :
      Integrable ((centeredClosedCube 3 L).indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ))
        volume :=
    (integrable_indicator_iff hQ_meas).mpr (integrableOn_const hQ_lt_top.ne)
  have hf_meas : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ (cubeBalancedFn M L x : ℂ)) volume :=
    (Complex.continuous_ofReal.measurable.comp
      (measurable_cubeBalancedFn hM L)).aestronglyMeasurable
  exact hQ_int.mono' hf_meas (Filter.Eventually.of_forall (cubeBalancedFn_norm_le_indicator M hL))

private theorem memLp_two_cubeBalancedFn_complex {M : Set (EuclideanSpace ℝ (Fin 3))}
    (hM : MeasurableSet M) {L : ℝ} (hL : 0 < L) :
    MemLp (fun x : EuclideanSpace ℝ (Fin 3) ↦ (cubeBalancedFn M L x : ℂ)) 2 volume := by
  have hf_int := integrable_cubeBalancedFn_complex hM hL
  refine (memLp_two_iff_integrable_sq_norm hf_int.aestronglyMeasurable).mpr ?_
  refine hf_int.norm.mono'
    (hf_int.aestronglyMeasurable.norm.pow 2)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  have hle : ‖(cubeBalancedFn M L x : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_cubeBalancedFn_le_one M hL x
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [norm_nonneg (cubeBalancedFn M L x : ℂ)]

private theorem integral_cubeBalancedFn_mul_add {M : Set (EuclideanSpace ℝ (Fin 3))}
    (hM : MeasurableSet M) {L : ℝ} (hL : 0 < L) (z : EuclideanSpace ℝ (Fin 3)) :
    ∫ x : EuclideanSpace ℝ (Fin 3), cubeBalancedFn M L x * cubeBalancedFn M L (x + z) =
      ∫ ξ : EuclideanSpace ℝ (Fin 3),
        Real.cos (2 * Real.pi * ⟪z, ξ⟫_ℝ) *
          ‖𝓕 (fun x : EuclideanSpace ℝ (Fin 3) ↦ (cubeBalancedFn M L x : ℂ)) ξ‖ ^ 2 := by
  let E := EuclideanSpace ℝ (Fin 3)
  let f : E → ℂ := fun x ↦ (cubeBalancedFn M L x : ℂ)
  let g : E → ℂ := fun x ↦ f (x + z)
  have hf : Integrable f volume := integrable_cubeBalancedFn_complex hM hL
  have hf₂ : MemLp f 2 volume := memLp_two_cubeBalancedFn_complex hM hL
  have hmp : MeasurePreserving (fun x : E ↦ x + z) volume volume :=
    measurePreserving_add_right volume z
  have hg : Integrable g volume := hmp.integrable_comp_of_integrable hf
  have hg₂ : MemLp g 2 volume := hf₂.comp_measurePreserving hmp
  have hinner_lp := congrArg Complex.re (Lp.inner_fourier_eq
    (hf₂.toLp f) (hg₂.toLp g))
  have hlhs_int : Integrable (fun ξ : E ↦ ⟪(𝓕 (hf₂.toLp f) : Lp ℂ 2 volume) ξ,
      (𝓕 (hg₂.toLp g) : Lp ℂ 2 volume) ξ⟫_ℂ) volume :=
    L2.integrable_inner _ _
  have hrhs_int : Integrable (fun x : E ↦ ⟪(hf₂.toLp f : Lp ℂ 2 volume) x,
      (hg₂.toLp g : Lp ℂ 2 volume) x⟫_ℂ) volume :=
    L2.integrable_inner _ _
  rw [L2.inner_def, L2.inner_def, ← Complex.reCLM_apply, ← Complex.reCLM_apply,
    ← Complex.reCLM.integral_comp_comm hlhs_int,
    ← Complex.reCLM.integral_comp_comm hrhs_int] at hinner_lp
  have hfourier_g : ∀ ξ : E, 𝓕 g ξ = Real.fourierChar (innerₗ E z ξ) • 𝓕 f ξ := by
    intro ξ
    change VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ E)
      (f ∘ fun v ↦ v + z) ξ = _
    rw [VectorFourier.fourierIntegral_comp_add_right]
    rfl
  have hlhs_ae :
      (fun ξ : E ↦ Complex.reCLM ⟪(𝓕 (hf₂.toLp f) : Lp ℂ 2 volume) ξ,
        (𝓕 (hg₂.toLp g) : Lp ℂ 2 volume) ξ⟫_ℂ) =ᵐ[volume]
      fun ξ : E ↦ Real.cos (2 * Real.pi * ⟪z, ξ⟫_ℝ) * ‖𝓕 f ξ‖ ^ 2 := by
    filter_upwards [hf.coeFn_fourier_toLp hf₂, hg.coeFn_fourier_toLp hg₂] with ξ hξf hξg
    rw [hξf, hξg, hfourier_g ξ]
    simp only [Complex.reCLM_apply, Circle.smul_def, smul_eq_mul,
      Real.fourierChar_apply, innerₗ_apply_apply]
    have hconj : starRingEnd ℂ (𝓕 f ξ) * 𝓕 f ξ = ((‖𝓕 f ξ‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj', Complex.ofReal_pow]
    calc
      ((Complex.exp (↑(2 * Real.pi * ⟪z, ξ⟫_ℝ) * Complex.I) * 𝓕 f ξ) *
          starRingEnd ℂ (𝓕 f ξ)).re
        = (Complex.exp (↑(2 * Real.pi * ⟪z, ξ⟫_ℝ) * Complex.I) *
            (starRingEnd ℂ (𝓕 f ξ) * 𝓕 f ξ)).re := by ring_nf
      _ = (Complex.exp (↑(2 * Real.pi * ⟪z, ξ⟫_ℝ) * Complex.I) *
            ((‖𝓕 f ξ‖ ^ 2 : ℝ) : ℂ)).re := by rw [hconj]
      _ = Real.cos (2 * Real.pi * ⟪z, ξ⟫_ℝ) * ‖𝓕 f ξ‖ ^ 2 := by
          rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
          simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im]
          ring
  have hrhs_ae :
      (fun x : E ↦ Complex.reCLM ⟪(hf₂.toLp f : Lp ℂ 2 volume) x,
        (hg₂.toLp g : Lp ℂ 2 volume) x⟫_ℂ) =ᵐ[volume]
      fun x : E ↦ cubeBalancedFn M L x * cubeBalancedFn M L (x + z) := by
    filter_upwards [hf₂.coeFn_toLp, hg₂.coeFn_toLp] with x hxf hxg
    rw [hxf, hxg]
    simp [Complex.reCLM_apply, f, g, mul_comm]
  rw [integral_congr_ae hlhs_ae, integral_congr_ae hrhs_ae] at hinner_lp
  exact hinner_lp.symm

private theorem integrable_fourier_sq_cubeBalancedFn {M : Set (EuclideanSpace ℝ (Fin 3))}
    (hM : MeasurableSet M) {L : ℝ} (hL : 0 < L) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin 3) ↦
      ‖𝓕 (fun x : EuclideanSpace ℝ (Fin 3) ↦ (cubeBalancedFn M L x : ℂ)) ξ‖ ^ 2) volume := by
  have hf := integrable_cubeBalancedFn_complex hM hL
  have hf₂ := memLp_two_cubeBalancedFn_complex hM hL
  have hmem := hf.memLp_fourier_two hf₂
  exact (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem

private theorem integral_sphere_cubeBalancedFn_mul_add {M : Set (EuclideanSpace ℝ (Fin 3))}
    (hM : MeasurableSet M) {L : ℝ} (hL : 0 < L) (s : ℝ) :
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (∫ x : EuclideanSpace ℝ (Fin 3),
        cubeBalancedFn M L x * cubeBalancedFn M L (x + s • (u : EuclideanSpace ℝ (Fin 3))))
      ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) =
    ∫ ξ : EuclideanSpace ℝ (Fin 3),
      Real.sinc (2 * Real.pi * s * ‖ξ‖) *
        ‖𝓕 (fun x : EuclideanSpace ℝ (Fin 3) ↦ (cubeBalancedFn M L x : ℂ)) ξ‖ ^ 2 := by
  let E := EuclideanSpace ℝ (Fin 3)
  let σ : Measure (Metric.sphere (0 : E) 1) := TauCeti.Probability.uniformSphereMeasure E
  let f : E → ℂ := fun x ↦ (cubeBalancedFn M L x : ℂ)
  let Φ : Metric.sphere (0 : E) 1 × E → ℝ := fun p ↦
    Real.cos (2 * Real.pi * ⟪s • (p.1 : E), p.2⟫_ℝ) * ‖𝓕 f p.2‖ ^ 2
  have hf : Integrable f volume := integrable_cubeBalancedFn_complex hM hL
  have hF_sq_int : Integrable (fun ξ : E ↦ ‖𝓕 f ξ‖ ^ 2) volume :=
    integrable_fourier_sq_cubeBalancedFn hM hL
  have hΦ_meas : AEStronglyMeasurable Φ (σ.prod volume) := by
    have hcont_cos : Continuous (fun p : Metric.sphere (0 : E) 1 × E ↦
        Real.cos (2 * Real.pi * ⟪s • (p.1 : E), p.2⟫_ℝ)) := by
      fun_prop
    have hcont_f : Continuous (fun p : Metric.sphere (0 : E) 1 × E ↦ ‖𝓕 f p.2‖ ^ 2) :=
      (hf.continuous_fourier.comp continuous_snd).norm.pow 2
    exact (hcont_cos.mul hcont_f).aestronglyMeasurable
  have hbound_int : Integrable (fun p : Metric.sphere (0 : E) 1 × E ↦ ‖𝓕 f p.2‖ ^ 2)
      (σ.prod volume) := by
    simpa [one_mul] using (integrable_const (1 : ℝ) (μ := σ)).mul_prod hF_sq_int
  have hΦ_int : Integrable Φ (σ.prod volume) := by
    refine hbound_int.mono' hΦ_meas (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖𝓕 f p.2‖)]
    exact mul_le_of_le_one_left (sq_nonneg _) (Real.abs_cos_le_one _)
  have hlhs :
      (∫ u : Metric.sphere (0 : E) 1,
        (∫ x : E, cubeBalancedFn M L x * cubeBalancedFn M L (x + s • (u : E))) ∂σ) =
      ∫ u : Metric.sphere (0 : E) 1, (∫ ξ : E, Φ (u, ξ) ∂volume) ∂σ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    exact integral_cubeBalancedFn_mul_add hM hL (s • (u : E))
  have hrhs :
      (∫ ξ : E, (∫ u : Metric.sphere (0 : E) 1, Φ (u, ξ) ∂σ) ∂volume) =
      ∫ ξ : E, Real.sinc (2 * Real.pi * s * ‖ξ‖) * ‖𝓕 f ξ‖ ^ 2 := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    have hpull :
        (∫ u : Metric.sphere (0 : E) 1, Φ (u, ξ) ∂σ) =
          (∫ u : Metric.sphere (0 : E) 1,
            Real.cos (2 * Real.pi * ⟪s • ξ, (u : E)⟫_ℝ) ∂σ) * ‖𝓕 f ξ‖ ^ 2 := by
      rw [← integral_mul_const]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
      dsimp only [Φ]
      rw [inner_smul_left, inner_smul_left, real_inner_comm (u : E) ξ]
    dsimp only
    rw [hpull, integral_cos_two_pi_mul_inner_sphere_three (s • ξ), norm_smul,
      Real.norm_eq_abs]
    congr 1
    rcases abs_choice s with hs | hs
    · rw [hs]
      congr 1
      ring
    · rw [hs, show 2 * Real.pi * (-s * ‖ξ‖) = -(2 * Real.pi * s * ‖ξ‖) by ring,
        Real.sinc_neg]
  rw [hlhs, ← integral_prod Φ hΦ_int, integral_prod_symm Φ hΦ_int, hrhs]

private theorem integral_cubeBalancedFn_sq {M : Set (EuclideanSpace ℝ (Fin 3))}
    (hM : MeasurableSet M) {L : ℝ} (hL : 0 < L) :
    ∫ x : EuclideanSpace ℝ (Fin 3), cubeBalancedFn M L x * cubeBalancedFn M L x =
      (2 * L) ^ 3 * (cubeDensityAt M L - cubeDensityAt M L ^ 2) := by
  let Q := centeredClosedCube 3 L
  let B := M ∩ Q
  let δ := cubeDensityAt M L
  have hQ_meas : MeasurableSet Q := measurableSet_centeredClosedCube 3 L
  have hB_meas : MeasurableSet B := hM.inter hQ_meas
  have hQ_lt_top : volume Q < ⊤ := by
    rw [show Q = centeredClosedCube 3 L from rfl, volume_centeredClosedCube hL.le]
    exact ENNReal.ofReal_lt_top
  have hB_lt_top : volume B < ⊤ := (measure_mono Set.inter_subset_right).trans_lt hQ_lt_top
  have hB_int : Integrable (B.indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ)) volume :=
    (integrable_indicator_iff hB_meas).mpr (integrableOn_const hB_lt_top.ne)
  have hQ_int : Integrable (Q.indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ)) volume :=
    (integrable_indicator_iff hQ_meas).mpr (integrableOn_const hQ_lt_top.ne)
  have hpt :
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ cubeBalancedFn M L x * cubeBalancedFn M L x) =
      fun x : EuclideanSpace ℝ (Fin 3) ↦
        (1 - 2 * δ) * B.indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ) x +
          δ ^ 2 * Q.indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ) x := by
    ext x
    by_cases hxQ : x ∈ Q
    · by_cases hxM : x ∈ M
      · have hxB : x ∈ B := ⟨hxM, hxQ⟩
        simp [cubeBalancedFn, B, Q, δ, hxB, hxQ]
        ring
      · have hxB : x ∉ B := fun h ↦ hxM h.1
        simp [cubeBalancedFn, B, Q, δ, hxB, hxQ]
        ring
    · have hxB : x ∉ B := fun h ↦ hxQ h.2
      simp [cubeBalancedFn, B, Q, δ, hxB, hxQ]
  rw [hpt, integral_add (hB_int.const_mul _) (hQ_int.const_mul _),
    integral_const_mul, integral_const_mul,
    integral_indicator_one hB_meas, integral_indicator_one hQ_meas]
  have hQ_real : volume.real Q = (2 * L) ^ 3 := by
    rw [Measure.real, show Q = centeredClosedCube 3 L from rfl,
      volume_centeredClosedCube hL.le, ENNReal.toReal_ofReal (by positivity)]
  have hB_real : volume.real B = δ * (2 * L) ^ 3 := by
    have hpos : (2 * L) ^ 3 ≠ 0 := (pow_pos (by positivity) 3).ne'
    dsimp only [δ, cubeDensityAt, B, Q, Measure.real]
    field_simp [hpos]
  rw [hB_real, hQ_real]
  ring

end ParsevalAutocorrelation

/-! ### 3. Boundary error, collinear 3-point inequality, and density bound -/

section DualDensityBound

private theorem centeredClosedCube_diff_preimage_add_subset {L : ℝ}
    (z : EuclideanSpace ℝ (Fin 3)) :
    centeredClosedCube 3 L \ ((fun x ↦ x + z) ⁻¹' centeredClosedCube 3 L) ⊆
      centeredClosedCube 3 L \ centeredClosedCube 3 (L - ‖z‖) := by
  intro x hx
  refine ⟨hx.1, fun hx_inner ↦ hx.2 (mem_centeredClosedCube_iff.mpr fun j ↦ ?_)⟩
  have hzj : |z j| ≤ ‖z‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z j
  have hxj := (mem_centeredClosedCube_iff.mp hx_inner) j
  rw [Set.mem_Icc] at hxj
  rw [abs_le] at hzj
  simp only [PiLp.add_apply, Set.mem_Icc]
  constructor <;> linarith

private theorem volume_centeredClosedCube_diff_le {L r : ℝ} (hL : 0 < L)
    (hr0 : 0 ≤ r) (hrL : r ≤ L) :
    (volume (centeredClosedCube 3 L \ centeredClosedCube 3 (L - r))).toReal ≤
      3 * (2 * L) ^ 3 * (r / L) := by
  have hsub : centeredClosedCube 3 (L - r) ⊆ centeredClosedCube 3 L := by
    intro x hx
    rw [mem_centeredClosedCube_iff] at hx ⊢
    intro j
    have hxj := hx j
    exact ⟨by linarith [hxj.1], by linarith [hxj.2]⟩
  have hmeas : MeasurableSet (centeredClosedCube 3 (L - r)) :=
    measurableSet_centeredClosedCube 3 (L - r)
  have hfin : volume (centeredClosedCube 3 (L - r)) ≠ ⊤ := by
    rw [volume_centeredClosedCube (by linarith)]
    exact ENNReal.ofReal_ne_top
  rw [measure_sdiff hsub hmeas.nullMeasurableSet hfin,
    volume_centeredClosedCube hL.le, volume_centeredClosedCube (by linarith),
    ENNReal.toReal_sub_of_le (ENNReal.ofReal_le_ofReal (by
      gcongr
      linarith)) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
  rw [mul_div_assoc', le_div_iff₀ hL]
  have : (2 * L) ^ 3 * L - (2 * (L - r)) ^ 3 * L =
      24 * L ^ 3 * r - 8 * L * r ^ 2 * (3 * L - r) := by ring
  have : 3 * (2 * L) ^ 3 * r = 24 * L ^ 3 * r := by ring
  have hrem : 0 ≤ 8 * L * r ^ 2 * (3 * L - r) := by
    have : 0 ≤ 3 * L - r := by linarith
    positivity
  nlinarith

private theorem volume_cube_diff_preimage_add_le {L : ℝ} (hL : 0 < L)
    (z : EuclideanSpace ℝ (Fin 3)) (hz : ‖z‖ ≤ L) :
    (volume (centeredClosedCube 3 L \
        ((fun x ↦ x + z) ⁻¹' centeredClosedCube 3 L))).toReal ≤
      3 * (2 * L) ^ 3 * (‖z‖ / L) :=
  (ENNReal.toReal_mono (ne_top_of_le_ne_top
    (by rw [volume_centeredClosedCube hL.le]; exact ENNReal.ofReal_ne_top)
    (measure_mono Set.sdiff_subset))
    (measure_mono (centeredClosedCube_diff_preimage_add_subset z))).trans
    (volume_centeredClosedCube_diff_le hL (norm_nonneg z) hz)

private noncomputable def indepAutocorrAt (M : Set (EuclideanSpace ℝ (Fin 3))) (L : ℝ)
    (z : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (∫ x : EuclideanSpace ℝ (Fin 3),
    (M ∩ centeredClosedCube 3 L).indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ) x *
      (M ∩ centeredClosedCube 3 L).indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ) (x + z)) /
    (2 * L) ^ 3

private noncomputable def balAutocorrAt (M : Set (EuclideanSpace ℝ (Fin 3))) (L : ℝ)
    (z : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (∫ x : EuclideanSpace ℝ (Fin 3),
    cubeBalancedFn M L x * cubeBalancedFn M L (x + z)) / (2 * L) ^ 3

private theorem integral_ind_mul_ind_add_sub_le {A C : Set (EuclideanSpace ℝ (Fin 3))}
    (hA_meas : MeasurableSet A) (hC_meas : MeasurableSet C) (hAC : A ⊆ C)
    (hC_fin : volume C < ⊤) (z : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ (volume A).toReal -
        ∫ x : EuclideanSpace ℝ (Fin 3),
          A.indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ) x *
            C.indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ) (x + z) ∧
      (volume A).toReal -
        ∫ x : EuclideanSpace ℝ (Fin 3),
          A.indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ) x *
            C.indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ) (x + z) ≤
        (volume (C \ ((fun x ↦ x + z) ⁻¹' C))).toReal := by
  let D := C \ ((fun x ↦ x + z) ⁻¹' C)
  have hD_meas : MeasurableSet D :=
    hC_meas.diff ((continuous_id.add continuous_const).measurable hC_meas)
  have hA_fin : volume A < ⊤ := (measure_mono hAC).trans_lt hC_fin
  have hD_fin : volume D < ⊤ := (measure_mono Set.sdiff_subset).trans_lt hC_fin
  have hA_int : Integrable (A.indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ)) volume :=
    (integrable_indicator_iff hA_meas).mpr (integrableOn_const hA_fin.ne)
  have hD_int : Integrable (D.indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ)) volume :=
    (integrable_indicator_iff hD_meas).mpr (integrableOn_const hD_fin.ne)
  have hAC_int : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦
      A.indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ) x *
        C.indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ) (x + z)) volume := by
    refine hA_int.mono'
      (((measurable_const.indicator hA_meas).mul
        ((measurable_const.indicator hC_meas).comp
          (continuous_id.add continuous_const).measurable)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hxA : x ∈ A <;> by_cases hxz : x + z ∈ C <;> simp [hxA, hxz]
  have hlo : ∀ x : EuclideanSpace ℝ (Fin 3),
      0 ≤ A.indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ) x -
        A.indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ) x *
          C.indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ) (x + z) := fun x ↦ by
    by_cases hxA : x ∈ A <;> by_cases hxz : x + z ∈ C <;> simp [hxA, hxz]
  have hhi : ∀ x : EuclideanSpace ℝ (Fin 3),
      A.indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ) x -
        A.indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ) x *
          C.indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ) (x + z) ≤
      D.indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ) x := fun x ↦ by
    by_cases hxA : x ∈ A
    · by_cases hxz : x + z ∈ C
      · simp only [Set.indicator_of_mem hxA, Pi.one_apply, Set.indicator_of_mem hxz,
          mul_one, sub_self]
        exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
      · have hxD : x ∈ D := ⟨hAC hxA, hxz⟩
        simp [hxA, hxz, hxD]
    · simp only [Set.indicator_of_notMem hxA, zero_mul, sub_zero]
      exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hA_eq : ∫ x : EuclideanSpace ℝ (Fin 3),
      A.indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ) x = (volume A).toReal := by
    rw [integral_indicator_one hA_meas, Measure.real]
  have hD_eq : ∫ x : EuclideanSpace ℝ (Fin 3),
      D.indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ) x = (volume D).toReal := by
    rw [integral_indicator_one hD_meas, Measure.real]
  rw [← hA_eq, ← integral_sub hA_int hAC_int]
  refine ⟨integral_nonneg hlo, ?_⟩
  rw [← hD_eq]
  exact integral_mono (hA_int.sub hAC_int) hD_int hhi

private theorem abs_balAutocorrAt_sub_le {M : Set (EuclideanSpace ℝ (Fin 3))}
    (hM : MeasurableSet M) {L : ℝ} (hL : 0 < L)
    (z : EuclideanSpace ℝ (Fin 3)) (hz : ‖z‖ ≤ L) :
    |balAutocorrAt M L z - (indepAutocorrAt M L z - cubeDensityAt M L ^ 2)| ≤
      6 * ‖z‖ / L := by
  let E := EuclideanSpace ℝ (Fin 3)
  let Q := centeredClosedCube 3 L
  let B := M ∩ Q
  let δ := cubeDensityAt M L
  have hQ_meas : MeasurableSet Q := measurableSet_centeredClosedCube 3 L
  have hB_meas : MeasurableSet B := hM.inter hQ_meas
  have hQ_lt_top : volume Q < ⊤ := by
    rw [show Q = centeredClosedCube 3 L from rfl, volume_centeredClosedCube hL.le]
    exact ENNReal.ofReal_lt_top
  have hB_lt_top : volume B < ⊤ := (measure_mono Set.inter_subset_right).trans_lt hQ_lt_top
  have hB_int : Integrable (B.indicator (1 : E → ℝ)) volume :=
    (integrable_indicator_iff hB_meas).mpr (integrableOn_const hB_lt_top.ne)
  have hQ_int : Integrable (Q.indicator (1 : E → ℝ)) volume :=
    (integrable_indicator_iff hQ_meas).mpr (integrableOn_const hQ_lt_top.ne)
  let fBB : E → ℝ := fun x ↦ B.indicator (1 : E → ℝ) x * B.indicator (1 : E → ℝ) (x + z)
  let fBQ : E → ℝ := fun x ↦ B.indicator (1 : E → ℝ) x * Q.indicator (1 : E → ℝ) (x + z)
  let fQB : E → ℝ := fun x ↦ Q.indicator (1 : E → ℝ) x * B.indicator (1 : E → ℝ) (x + z)
  let fQQ : E → ℝ := fun x ↦ Q.indicator (1 : E → ℝ) x * Q.indicator (1 : E → ℝ) (x + z)
  have hBB_int : Integrable fBB volume := by
    refine hB_int.mono'
      (((measurable_const.indicator hB_meas).mul
        ((measurable_const.indicator hB_meas).comp
          (continuous_id.add continuous_const).measurable)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases h1 : x ∈ B <;> by_cases h2 : x + z ∈ B <;> simp [fBB, h1, h2]
  have hBQ_int : Integrable fBQ volume := by
    refine hB_int.mono'
      (((measurable_const.indicator hB_meas).mul
        ((measurable_const.indicator hQ_meas).comp
          (continuous_id.add continuous_const).measurable)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases h1 : x ∈ B <;> by_cases h2 : x + z ∈ Q <;> simp [fBQ, h1, h2]
  have hQB_int : Integrable fQB volume := by
    have hB_shift : Integrable (fun x : E ↦ B.indicator (1 : E → ℝ) (x + z)) volume :=
      (measurePreserving_add_right volume z).integrable_comp_of_integrable hB_int
    refine hB_shift.mono'
      (((measurable_const.indicator hQ_meas).mul
        ((measurable_const.indicator hB_meas).comp
          (continuous_id.add continuous_const).measurable)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases h1 : x ∈ Q <;> by_cases h2 : x + z ∈ B <;> simp [fQB, h1, h2]
  have hQQ_int : Integrable fQQ volume := by
    refine hQ_int.mono'
      (((measurable_const.indicator hQ_meas).mul
        ((measurable_const.indicator hQ_meas).comp
          (continuous_id.add continuous_const).measurable)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases h1 : x ∈ Q <;> by_cases h2 : x + z ∈ Q <;> simp [fQQ, h1, h2]
  let g1 : E → ℝ := fun x ↦ fBB x - δ * fBQ x
  let g2 : E → ℝ := fun x ↦ δ * fQB x - δ ^ 2 * fQQ x
  have hg1_int : Integrable g1 volume := hBB_int.sub (hBQ_int.const_mul δ)
  have hg2_int : Integrable g2 volume := (hQB_int.const_mul δ).sub (hQQ_int.const_mul (δ ^ 2))
  have hexp :
      (fun x : E ↦ cubeBalancedFn M L x * cubeBalancedFn M L (x + z)) =
      fun x : E ↦ g1 x - g2 x := by
    ext x
    simp only [cubeBalancedFn, B, Q, δ, g1, g2, fBB, fBQ, fQB, fQQ]
    ring
  have hint_exp :
      (∫ x : E, cubeBalancedFn M L x * cubeBalancedFn M L (x + z)) =
        (∫ x : E, fBB x) - δ * (∫ x : E, fBQ x) -
          (δ * (∫ x : E, fQB x) - δ ^ 2 * (∫ x : E, fQQ x)) := by
    rw [hexp, integral_sub hg1_int hg2_int]
    dsimp only [g1, g2]
    rw [integral_sub hBB_int (hBQ_int.const_mul δ),
      integral_sub (hQB_int.const_mul δ) (hQQ_int.const_mul (δ ^ 2)),
      integral_const_mul, integral_const_mul, integral_const_mul]
  have hQB_symm :
      (∫ x : E, fQB x) =
      ∫ y : E, B.indicator (1 : E → ℝ) y * Q.indicator (1 : E → ℝ) (y + (-z)) := by
    rw [← integral_add_right_eq_self (fun y : E ↦
        B.indicator (1 : E → ℝ) y * Q.indicator (1 : E → ℝ) (y + (-z))) z]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [fQB, mul_comm, add_assoc]
  let e1 := (volume B).toReal - ∫ x : E, fBQ x
  let e2 := (volume B).toReal -
    ∫ y : E, B.indicator (1 : E → ℝ) y * Q.indicator (1 : E → ℝ) (y + (-z))
  let e3 := (volume Q).toReal - ∫ x : E, fQQ x
  have he1 := integral_ind_mul_ind_add_sub_le hB_meas hQ_meas Set.inter_subset_right hQ_lt_top z
  have he2 := integral_ind_mul_ind_add_sub_le hB_meas hQ_meas Set.inter_subset_right hQ_lt_top (-z)
  have he3 := integral_ind_mul_ind_add_sub_le hQ_meas hQ_meas Set.Subset.rfl hQ_lt_top z
  have hQ_vol : (volume Q).toReal = (2 * L) ^ 3 := by
    rw [show Q = centeredClosedCube 3 L from rfl, volume_centeredClosedCube hL.le,
      ENNReal.toReal_ofReal (by positivity)]
  have hB_vol : (volume B).toReal = δ * (2 * L) ^ 3 := by
    have hpos : (2 * L) ^ 3 ≠ 0 := (pow_pos (by positivity) 3).ne'
    dsimp only [δ, cubeDensityAt, B, Q]
    field_simp [hpos]
  have herr_bnd : ∀ w : E, ‖w‖ ≤ L →
      (volume (Q \ ((fun x ↦ x + w) ⁻¹' Q))).toReal ≤ 3 * (2 * L) ^ 3 * (‖w‖ / L) :=
    fun w hw ↦ volume_cube_diff_preimage_add_le hL w hw
  have hM1 : e1 ≤ 3 * (2 * L) ^ 3 * (‖z‖ / L) := he1.2.trans (herr_bnd z hz)
  have hM2 : e2 ≤ 3 * (2 * L) ^ 3 * (‖z‖ / L) := by
    have hneg : ‖-z‖ ≤ L := by simpa [norm_neg] using hz
    have h := he2.2.trans (herr_bnd (-z) hneg)
    rwa [norm_neg] at h
  have hM3 : e3 ≤ 3 * (2 * L) ^ 3 * (‖z‖ / L) := he3.2.trans (herr_bnd z hz)
  have hδ0 : 0 ≤ δ := cubeDensityAt_nonneg M L hL.le
  have hδ1 : δ ≤ 1 := cubeDensityAt_le_one M L hL
  have hcomb :
      (∫ x : E, cubeBalancedFn M L x * cubeBalancedFn M L (x + z)) -
        ((∫ x : E, fBB x) - δ ^ 2 * (2 * L) ^ 3) =
      δ * e1 + δ * e2 - δ ^ 2 * e3 := by
    rw [hint_exp, hQB_symm]
    dsimp only [e1, e2, e3]
    rw [hB_vol, hQ_vol]
    ring
  have hdiff_le :
      |δ * e1 + δ * e2 - δ ^ 2 * e3| ≤ 6 * (2 * L) ^ 3 * (‖z‖ / L) := by
    set V := 3 * (2 * L) ^ 3 * (‖z‖ / L)
    have hu1 : δ * e1 ≤ V := by nlinarith [he1.1]
    have hu2 : δ * e2 ≤ V := by nlinarith [he2.1]
    have hu3 : 0 ≤ δ ^ 2 * e3 := by positivity [he3.1]
    have hl3 : δ ^ 2 * e3 ≤ V := by
      have hδ2 : δ ^ 2 ≤ 1 := by nlinarith
      nlinarith [he3.1]
    rw [abs_le]
    constructor <;> nlinarith [he1.1, he2.1]
  have hLpos : 0 < (2 * L) ^ 3 := pow_pos (by positivity) 3
  have hdiv :
      balAutocorrAt M L z - (indepAutocorrAt M L z - δ ^ 2) =
        ((∫ x : E, cubeBalancedFn M L x * cubeBalancedFn M L (x + z)) -
          ((∫ x : E, fBB x) - δ ^ 2 * (2 * L) ^ 3)) / (2 * L) ^ 3 := by
    dsimp only [balAutocorrAt, indepAutocorrAt, fBB, B, Q, E]
    field_simp [hLpos.ne']
  rw [hdiv, hcomb, abs_div, abs_of_pos hLpos, div_le_iff₀ hLpos]
  calc
    |δ * e1 + δ * e2 - δ ^ 2 * e3| ≤ 6 * (2 * L) ^ 3 * (‖z‖ / L) := hdiff_le
    _ = 6 * ‖z‖ / L * (2 * L) ^ 3 := by ring

private theorem indepAutocorrAt_unit_eq_zero {M : Set (EuclideanSpace ℝ (Fin 3))}
    (hindep : (SimpleGraph.unitDistGraph (EuclideanSpace ℝ (Fin 3))).IsIndepSet M)
    (L : ℝ) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    indepAutocorrAt M L (u : EuclideanSpace ℝ (Fin 3)) = 0 := by
  have hzero : ∀ x : EuclideanSpace ℝ (Fin 3),
      (M ∩ centeredClosedCube 3 L).indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ) x *
        (M ∩ centeredClosedCube 3 L).indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ)
          (x + (u : EuclideanSpace ℝ (Fin 3))) = 0 := by
    intro x
    by_cases hx : x ∈ M ∩ centeredClosedCube 3 L
    · by_cases hxu : x + (u : EuclideanSpace ℝ (Fin 3)) ∈ M ∩ centeredClosedCube 3 L
      · have hdist : dist x (x + (u : EuclideanSpace ℝ (Fin 3))) = 1 := by
          rw [dist_eq_norm, sub_add_cancel_left, norm_neg]
          exact norm_eq_of_mem_sphere u
        have hne : x ≠ x + (u : EuclideanSpace ℝ (Fin 3)) := by
          intro heq
          rw [← heq, dist_self] at hdist
          exact zero_ne_one hdist
        exact False.elim (hindep hx.1 hxu.1 hne hdist)
      · simp [hxu]
    · simp [hx]
  simp [indepAutocorrAt, hzero]

private theorem three_point_collinear_ineq {a₁ a₂ a₃ : ℝ}
    (ha₁ : 0 ≤ a₁ ∧ a₁ ≤ 1) (ha₂ : 0 ≤ a₂ ∧ a₂ ≤ 1) (ha₃ : 0 ≤ a₃ ∧ a₃ ≤ 1) :
    a₁ * a₂ + a₁ * a₃ - a₂ * a₃ ≤ a₁ := by
  have h1 : 0 ≤ a₁ * (1 - a₂) * (1 - a₃) := by
    have : 0 ≤ 1 - a₂ := by linarith [ha₂.2]
    have : 0 ≤ 1 - a₃ := by linarith [ha₃.2]
    positivity [ha₁.1]
  have h2 : 0 ≤ (1 - a₁) * a₂ * a₃ := by
    have : 0 ≤ 1 - a₁ := by linarith [ha₁.2]
    positivity [ha₂.1, ha₃.1]
  nlinarith

private theorem integrable_indepAutocorrAt_sphere {M : Set (EuclideanSpace ℝ (Fin 3))}
    (hM : MeasurableSet M) {L : ℝ} (hL : 0 < L) (s : ℝ) :
    Integrable (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      indepAutocorrAt M L (s • (u : EuclideanSpace ℝ (Fin 3))))
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) := by
  let E := EuclideanSpace ℝ (Fin 3)
  let σ : Measure (Metric.sphere (0 : E) 1) := TauCeti.Probability.uniformSphereMeasure E
  let B := M ∩ centeredClosedCube 3 L
  have hB_meas : MeasurableSet B := hM.inter (measurableSet_centeredClosedCube 3 L)
  have hB_lt_top : volume B < ⊤ := (measure_mono Set.inter_subset_right).trans_lt <| by
    rw [volume_centeredClosedCube hL.le]
    exact ENNReal.ofReal_lt_top
  have hB_int : Integrable (B.indicator (1 : E → ℝ)) volume :=
    (integrable_indicator_iff hB_meas).mpr (integrableOn_const hB_lt_top.ne)
  let Φ : Metric.sphere (0 : E) 1 × E → ℝ := fun p ↦
    B.indicator (1 : E → ℝ) p.2 * B.indicator (1 : E → ℝ) (p.2 + s • (p.1 : E))
  have hΦ_meas : AEStronglyMeasurable Φ (σ.prod volume) := by
    have h1 : Measurable (fun p : Metric.sphere (0 : E) 1 × E ↦
        B.indicator (1 : E → ℝ) p.2) :=
      (measurable_const.indicator hB_meas).comp measurable_snd
    have hshift : Measurable (fun p : Metric.sphere (0 : E) 1 × E ↦ p.2 + s • (p.1 : E)) :=
      (by fun_prop : Continuous
        (fun p : Metric.sphere (0 : E) 1 × E ↦ p.2 + s • (p.1 : E))).measurable
    have h2 : Measurable (fun p : Metric.sphere (0 : E) 1 × E ↦
        B.indicator (1 : E → ℝ) (p.2 + s • (p.1 : E))) :=
      (measurable_const.indicator hB_meas).comp hshift
    exact (h1.mul h2).aestronglyMeasurable
  have hbound : Integrable (fun p : Metric.sphere (0 : E) 1 × E ↦
      B.indicator (1 : E → ℝ) p.2) (σ.prod volume) := by
    simpa [one_mul] using (integrable_const (1 : ℝ) (μ := σ)).mul_prod hB_int
  have hΦ_int : Integrable Φ (σ.prod volume) := by
    refine hbound.mono' hΦ_meas (Filter.Eventually.of_forall fun p ↦ ?_)
    by_cases h1 : p.2 ∈ B <;> by_cases h2 : p.2 + s • (p.1 : E) ∈ B <;> simp [Φ, h1, h2]
  exact (hΦ_int.integral_prod_left).div_const _

private theorem integrable_balAutocorrAt_sphere {M : Set (EuclideanSpace ℝ (Fin 3))}
    (hM : MeasurableSet M) {L : ℝ} (hL : 0 < L) (s : ℝ) :
    Integrable (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      balAutocorrAt M L (s • (u : EuclideanSpace ℝ (Fin 3))))
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) := by
  let E := EuclideanSpace ℝ (Fin 3)
  let σ : Measure (Metric.sphere (0 : E) 1) := TauCeti.Probability.uniformSphereMeasure E
  let Φ : Metric.sphere (0 : E) 1 × E → ℝ := fun p ↦
    cubeBalancedFn M L p.2 * cubeBalancedFn M L (p.2 + s • (p.1 : E))
  have hQ_meas : MeasurableSet (centeredClosedCube 3 L) := measurableSet_centeredClosedCube 3 L
  have hQ_lt_top : volume (centeredClosedCube 3 L) < ⊤ := by
    rw [volume_centeredClosedCube hL.le]
    exact ENNReal.ofReal_lt_top
  have hQ_int : Integrable ((centeredClosedCube 3 L).indicator (1 : E → ℝ)) volume :=
    (integrable_indicator_iff hQ_meas).mpr (integrableOn_const hQ_lt_top.ne)
  have hΦ_meas : AEStronglyMeasurable Φ (σ.prod volume) := by
    have h1 : Measurable (fun p : Metric.sphere (0 : E) 1 × E ↦ cubeBalancedFn M L p.2) :=
      (measurable_cubeBalancedFn hM L).comp measurable_snd
    have hshift : Measurable (fun p : Metric.sphere (0 : E) 1 × E ↦ p.2 + s • (p.1 : E)) :=
      (by fun_prop : Continuous
        (fun p : Metric.sphere (0 : E) 1 × E ↦ p.2 + s • (p.1 : E))).measurable
    have h2 : Measurable (fun p : Metric.sphere (0 : E) 1 × E ↦
        cubeBalancedFn M L (p.2 + s • (p.1 : E))) :=
      (measurable_cubeBalancedFn hM L).comp hshift
    exact (h1.mul h2).aestronglyMeasurable
  have hbound : Integrable (fun p : Metric.sphere (0 : E) 1 × E ↦
      (centeredClosedCube 3 L).indicator (1 : E → ℝ) p.2) (σ.prod volume) := by
    simpa [one_mul] using (integrable_const (1 : ℝ) (μ := σ)).mul_prod hQ_int
  have hΦ_int : Integrable Φ (σ.prod volume) := by
    refine hbound.mono' hΦ_meas (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |cubeBalancedFn M L p.2| ≤
        (centeredClosedCube 3 L).indicator (1 : E → ℝ) p.2 := by
      simpa [Complex.norm_real, Real.norm_eq_abs] using
        cubeBalancedFn_norm_le_indicator M hL p.2
    have h2 : |cubeBalancedFn M L (p.2 + s • (p.1 : E))| ≤ 1 :=
      abs_cubeBalancedFn_le_one M hL _
    have hind_nn : 0 ≤ (centeredClosedCube 3 L).indicator (1 : E → ℝ) p.2 :=
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
    calc
      |cubeBalancedFn M L p.2| * |cubeBalancedFn M L (p.2 + s • (p.1 : E))|
        ≤ (centeredClosedCube 3 L).indicator (1 : E → ℝ) p.2 * 1 :=
          mul_le_mul h1 h2 (abs_nonneg _) hind_nn
      _ = (centeredClosedCube 3 L).indicator (1 : E → ℝ) p.2 := mul_one _
  exact (hΦ_int.integral_prod_left).div_const _

private theorem two_mul_indepAutocorrAt_sub_le
    {M : Set (EuclideanSpace ℝ (Fin 3))} (hM : MeasurableSet M) {L : ℝ} (hL : 0 < L)
    (t : ℝ) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    2 * indepAutocorrAt M L (t • (u : EuclideanSpace ℝ (Fin 3))) -
      indepAutocorrAt M L ((2 * t) • (u : EuclideanSpace ℝ (Fin 3))) ≤
      cubeDensityAt M L := by
  let E := EuclideanSpace ℝ (Fin 3)
  let B := M ∩ centeredClosedCube 3 L
  let v : E := t • (u : E)
  have hB_meas : MeasurableSet B := hM.inter (measurableSet_centeredClosedCube 3 L)
  have hB_lt_top : volume B < ⊤ := (measure_mono Set.inter_subset_right).trans_lt <| by
    rw [volume_centeredClosedCube hL.le]
    exact ENNReal.ofReal_lt_top
  have hB_int : Integrable (B.indicator (1 : E → ℝ)) volume :=
    (integrable_indicator_iff hB_meas).mpr (integrableOn_const hB_lt_top.ne)
  let f1 : E → ℝ := fun x ↦ B.indicator (1 : E → ℝ) x * B.indicator (1 : E → ℝ) (x + v)
  let f2 : E → ℝ := fun x ↦ B.indicator (1 : E → ℝ) x * B.indicator (1 : E → ℝ) (x - v)
  let f3 : E → ℝ := fun x ↦ B.indicator (1 : E → ℝ) (x + v) * B.indicator (1 : E → ℝ) (x - v)
  have h1_int : Integrable f1 volume := by
    refine hB_int.mono'
      (((measurable_const.indicator hB_meas).mul
        ((measurable_const.indicator hB_meas).comp
          (continuous_id.add continuous_const).measurable)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases h1 : x ∈ B <;> by_cases h2 : x + v ∈ B <;> simp [f1, h1, h2]
  have h2_int : Integrable f2 volume := by
    refine hB_int.mono'
      (((measurable_const.indicator hB_meas).mul
        ((measurable_const.indicator hB_meas).comp
          (continuous_id.sub continuous_const).measurable)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases h1 : x ∈ B <;> by_cases h2 : x - v ∈ B <;> simp [f2, h1, h2]
  have h3_int : Integrable f3 volume := by
    have hB_shift : Integrable (fun x : E ↦ B.indicator (1 : E → ℝ) (x + v)) volume :=
      (measurePreserving_add_right volume v).integrable_comp_of_integrable hB_int
    refine hB_shift.mono'
      ((((measurable_const.indicator hB_meas).comp
          (continuous_id.add continuous_const).measurable).mul
        ((measurable_const.indicator hB_meas).comp
          (continuous_id.sub continuous_const).measurable)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases h1 : x + v ∈ B <;> by_cases h2 : x - v ∈ B <;> simp [f3, h1, h2]
  have hind_01 : ∀ y : E,
      0 ≤ B.indicator (1 : E → ℝ) y ∧ B.indicator (1 : E → ℝ) y ≤ 1 := fun y ↦ by
    by_cases hy : y ∈ B
    · simp only [Set.indicator_of_mem hy, Pi.one_apply]
      norm_num
    · simp only [Set.indicator_of_notMem hy]
      norm_num
  have hmono :
      ∫ x : E, ((f1 + f2) - f3) x ≤ ∫ x : E, B.indicator (1 : E → ℝ) x :=
    integral_mono ((h1_int.add h2_int).sub h3_int) hB_int fun x ↦
      three_point_collinear_ineq (hind_01 x) (hind_01 (x + v)) (hind_01 (x - v))
  have h2_eq : (∫ x : E, f2 x) = ∫ x : E, f1 x := by
    rw [← integral_add_right_eq_self f1 (-v)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [f1, f2]
    rw [← sub_eq_add_neg, sub_add_cancel, mul_comm]
  have h3_eq :
      (∫ x : E, f3 x) =
      ∫ y : E, B.indicator (1 : E → ℝ) y * B.indicator (1 : E → ℝ) (y + (2 * t) • (u : E)) := by
    rw [← integral_add_right_eq_self (fun y : E ↦
        B.indicator (1 : E → ℝ) y * B.indicator (1 : E → ℝ) (y + (2 * t) • (u : E))) (-v)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    have h2t : (x - v) + (2 * t) • (u : E) = x + v := by
      dsimp only [v]
      rw [two_mul, add_smul]
      abel
    dsimp only [f3]
    rw [← sub_eq_add_neg x v, h2t, mul_comm]
  change (∫ x : E, (f1 + f2) x - f3 x) ≤ ∫ x : E, B.indicator (1 : E → ℝ) x at hmono
  rw [integral_sub (h1_int.add h2_int) h3_int] at hmono
  simp only [Pi.add_apply] at hmono
  rw [integral_add h1_int h2_int, h2_eq, h3_eq, integral_indicator_one hB_meas, Measure.real]
    at hmono
  have hLpos : 0 < (2 * L) ^ 3 := pow_pos (by positivity) 3
  dsimp only [indepAutocorrAt, cubeDensityAt]
  change (2 : ℝ) * ((∫ x : E, f1 x) / (2 * L) ^ 3) -
      (∫ y : E, B.indicator (1 : E → ℝ) y * B.indicator (1 : E → ℝ) (y + (2 * t) • (u : E))) /
        (2 * L) ^ 3 ≤
    (volume B).toReal / (2 * L) ^ 3
  rw [show (2 : ℝ) * ((∫ x : E, f1 x) / (2 * L) ^ 3) -
      (∫ y : E, B.indicator (1 : E → ℝ) y * B.indicator (1 : E → ℝ) (y + (2 * t) • (u : E))) /
        (2 * L) ^ 3 =
      ((∫ x : E, f1 x) + (∫ x : E, f1 x) -
        ∫ y : E, B.indicator (1 : E → ℝ) y * B.indicator (1 : E → ℝ) (y + (2 * t) • (u : E))) /
        (2 * L) ^ 3 by ring]
  exact div_le_div_of_nonneg_right hmono hLpos.le

private theorem two_mul_integral_indepAutocorrAt_sub_le
    {M : Set (EuclideanSpace ℝ (Fin 3))} (hM : MeasurableSet M) {L : ℝ} (hL : 0 < L)
    (t : ℝ) :
    2 * (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        indepAutocorrAt M L (t • (u : EuclideanSpace ℝ (Fin 3)))
        ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))) -
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        indepAutocorrAt M L ((2 * t) • (u : EuclideanSpace ℝ (Fin 3)))
        ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) ≤
      cubeDensityAt M L := by
  let E := EuclideanSpace ℝ (Fin 3)
  let σ : Measure (Metric.sphere (0 : E) 1) := TauCeti.Probability.uniformSphereMeasure E
  have hint_t := integrable_indepAutocorrAt_sphere hM hL t
  have hint_2t := integrable_indepAutocorrAt_sphere hM hL (2 * t)
  calc
    2 * (∫ u : Metric.sphere (0 : E) 1, indepAutocorrAt M L (t • (u : E)) ∂σ) -
        ∫ u : Metric.sphere (0 : E) 1, indepAutocorrAt M L ((2 * t) • (u : E)) ∂σ
      = ∫ u : Metric.sphere (0 : E) 1,
          (2 * indepAutocorrAt M L (t • (u : E)) -
            indepAutocorrAt M L ((2 * t) • (u : E))) ∂σ := by
          rw [integral_sub (hint_t.const_mul 2) hint_2t, integral_const_mul]
    _ ≤ ∫ _u : Metric.sphere (0 : E) 1, cubeDensityAt M L ∂σ :=
          integral_mono ((hint_t.const_mul 2).sub hint_2t) (integrable_const _)
            (two_mul_indepAutocorrAt_sub_le hM hL t)
    _ = cubeDensityAt M L := by simp

private theorem cubeDensityAt_sq_le_of_dualSincCertificate
    {c0p w1 alpha t : ℝ} (halpha : 0 ≤ alpha) (ht : 0 < t)
    (hnorm : c0p + w1 + alpha = 1)
    (hpos : ∀ r : ℝ, 0 ≤ c0p + w1 * Real.sinc r +
      alpha * (2 * Real.sinc (t * r) - Real.sinc (2 * t * r)))
    {M : Set (EuclideanSpace ℝ (Fin 3))} (hM : MeasurableSet M)
    (hindep : (SimpleGraph.unitDistGraph (EuclideanSpace ℝ (Fin 3))).IsIndepSet M)
    {L : ℝ} (hL1 : 1 ≤ L) (hLt : 2 * t ≤ L) :
    cubeDensityAt M L ^ 2 ≤
      (c0p + alpha) * cubeDensityAt M L + (6 * |w1| + 24 * alpha * t) / L := by
  let E := EuclideanSpace ℝ (Fin 3)
  let σ : Measure (Metric.sphere (0 : E) 1) := TauCeti.Probability.uniformSphereMeasure E
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hLpos : 0 < (2 * L) ^ 3 := pow_pos (by positivity) 3
  let f : E → ℂ := fun x ↦ (cubeBalancedFn M L x : ℂ)
  have hf_int := integrable_cubeBalancedFn_complex hM hL
  have hF_sq_int : Integrable (fun ξ : E ↦ ‖𝓕 f ξ‖ ^ 2) volume :=
    integrable_fourier_sq_cubeBalancedFn hM hL
  have hF_norm_int : Integrable (fun ξ : E ↦ ‖𝓕 f ξ‖ ^ 2 / (2 * L) ^ 3) volume :=
    hF_sq_int.div_const _
  let H : ℝ → ℝ := fun r ↦
    c0p + w1 * Real.sinc r + alpha * (2 * Real.sinc (t * r) - Real.sinc (2 * t * r))
  have h_sinc_int : ∀ s : ℝ, Integrable (fun ξ : E ↦
      Real.sinc (2 * Real.pi * s * ‖ξ‖) * (‖𝓕 f ξ‖ ^ 2 / (2 * L) ^ 3)) volume := by
    intro s
    refine hF_norm_int.mono' ?_ (Filter.Eventually.of_forall fun ξ ↦ ?_)
    · have hmeas_s : Measurable (fun ξ : E ↦ Real.sinc (2 * Real.pi * s * ‖ξ‖)) :=
        Real.continuous_sinc.measurable.comp
          (measurable_const.mul measurable_norm)
      have hmeas_f : Measurable (fun ξ : E ↦ ‖𝓕 f ξ‖ ^ 2 / (2 * L) ^ 3) :=
        (hf_int.continuous_fourier.norm.pow 2 |>.div_const _).measurable
      exact (hmeas_s.mul hmeas_f).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg _) hLpos.le)]
      exact mul_le_of_le_one_left (div_nonneg (sq_nonneg _) hLpos.le)
        (Real.abs_sinc_le_one _)
  have hnonneg_int : 0 ≤ ∫ ξ : E, H (2 * Real.pi * ‖ξ‖) * (‖𝓕 f ξ‖ ^ 2 / (2 * L) ^ 3) :=
    integral_nonneg fun ξ ↦ mul_nonneg (hpos (2 * Real.pi * ‖ξ‖))
      (div_nonneg (sq_nonneg _) hLpos.le)
  have hterm0 : (∫ ξ : E, ‖𝓕 f ξ‖ ^ 2 / (2 * L) ^ 3) =
      cubeDensityAt M L - cubeDensityAt M L ^ 2 := by
    have hparseval0 := integral_cubeBalancedFn_mul_add hM hL (0 : E)
    simp only [add_zero, inner_zero_left, mul_zero, Real.cos_zero, one_mul] at hparseval0
    rw [integral_div, ← hparseval0, integral_cubeBalancedFn_sq hM hL]
    field_simp [hLpos.ne']
  have hterms : ∀ s : ℝ,
      (∫ ξ : E, Real.sinc (2 * Real.pi * s * ‖ξ‖) * (‖𝓕 f ξ‖ ^ 2 / (2 * L) ^ 3)) =
        ∫ u : Metric.sphere (0 : E) 1, balAutocorrAt M L (s • (u : E)) ∂σ := by
    intro s
    have hsph := integral_sphere_cubeBalancedFn_mul_add hM hL s
    have hlhs :
        (∫ u : Metric.sphere (0 : E) 1, balAutocorrAt M L (s • (u : E)) ∂σ) =
        (∫ u : Metric.sphere (0 : E) 1,
          (∫ x : E, cubeBalancedFn M L x * cubeBalancedFn M L (x + s • (u : E))) ∂σ) /
          (2 * L) ^ 3 := by
      change (∫ u : Metric.sphere (0 : E) 1,
          (∫ x : E, cubeBalancedFn M L x * cubeBalancedFn M L (x + s • (u : E))) /
            (2 * L) ^ 3 ∂σ) = _
      rw [integral_div]
    have hrhs :
        (∫ ξ : E, Real.sinc (2 * Real.pi * s * ‖ξ‖) * (‖𝓕 f ξ‖ ^ 2 / (2 * L) ^ 3)) =
        (∫ ξ : E, Real.sinc (2 * Real.pi * s * ‖ξ‖) * ‖𝓕 f ξ‖ ^ 2) / (2 * L) ^ 3 := by
      rw [← integral_div]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
      ring
    rw [hlhs, hrhs]
    congr 1
    exact hsph.symm
  have hdecomp :
      (∫ ξ : E, H (2 * Real.pi * ‖ξ‖) * (‖𝓕 f ξ‖ ^ 2 / (2 * L) ^ 3)) =
        c0p * (cubeDensityAt M L - cubeDensityAt M L ^ 2) +
        w1 * (∫ u : Metric.sphere (0 : E) 1, balAutocorrAt M L ((1 : ℝ) • (u : E)) ∂σ) +
        (2 * alpha * (∫ u : Metric.sphere (0 : E) 1, balAutocorrAt M L (t • (u : E)) ∂σ) -
          alpha * (∫ u : Metric.sphere (0 : E) 1,
            balAutocorrAt M L ((2 * t) • (u : E)) ∂σ)) := by
    let g0 : E → ℝ := fun ξ ↦ ‖𝓕 f ξ‖ ^ 2 / (2 * L) ^ 3
    let g1 : E → ℝ := fun ξ ↦ Real.sinc (2 * Real.pi * 1 * ‖ξ‖) * (‖𝓕 f ξ‖ ^ 2 / (2 * L) ^ 3)
    let gt : E → ℝ := fun ξ ↦ Real.sinc (2 * Real.pi * t * ‖ξ‖) * (‖𝓕 f ξ‖ ^ 2 / (2 * L) ^ 3)
    let g2t : E → ℝ := fun ξ ↦
      Real.sinc (2 * Real.pi * (2 * t) * ‖ξ‖) * (‖𝓕 f ξ‖ ^ 2 / (2 * L) ^ 3)
    let lhs1 : E → ℝ := fun ξ ↦ c0p * g0 ξ + w1 * g1 ξ
    let lhs2 : E → ℝ := fun ξ ↦ (2 * alpha) * gt ξ - alpha * g2t ξ
    have hlhs1 : Integrable lhs1 volume :=
      (hF_norm_int.const_mul c0p).add ((h_sinc_int 1).const_mul w1)
    have hlhs2 : Integrable lhs2 volume :=
      ((h_sinc_int t).const_mul (2 * alpha)).sub ((h_sinc_int (2 * t)).const_mul alpha)
    have heq : (fun ξ : E ↦ H (2 * Real.pi * ‖ξ‖) * (‖𝓕 f ξ‖ ^ 2 / (2 * L) ^ 3)) =
        fun ξ ↦ lhs1 ξ + lhs2 ξ := by
      ext ξ
      dsimp only [H, lhs1, lhs2, g0, g1, gt, g2t]
      have hm1 : 2 * Real.pi * 1 * ‖ξ‖ = 2 * Real.pi * ‖ξ‖ := by ring
      have hmt : t * (2 * Real.pi * ‖ξ‖) = 2 * Real.pi * t * ‖ξ‖ := by ring
      have hm2t : 2 * t * (2 * Real.pi * ‖ξ‖) = 2 * Real.pi * (2 * t) * ‖ξ‖ := by ring
      rw [hm1, hmt, hm2t]
      ring
    rw [heq, integral_add hlhs1 hlhs2]
    dsimp only [lhs1, lhs2]
    rw [integral_add (hF_norm_int.const_mul c0p) ((h_sinc_int 1).const_mul w1),
      integral_sub ((h_sinc_int t).const_mul (2 * alpha)) ((h_sinc_int (2 * t)).const_mul alpha),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
    change c0p * (∫ ξ : E, ‖𝓕 f ξ‖ ^ 2 / (2 * L) ^ 3) +
        w1 * (∫ ξ : E, Real.sinc (2 * Real.pi * 1 * ‖ξ‖) * (‖𝓕 f ξ‖ ^ 2 / (2 * L) ^ 3)) +
        (2 * alpha * (∫ ξ : E, Real.sinc (2 * Real.pi * t * ‖ξ‖) * (‖𝓕 f ξ‖ ^ 2 / (2 * L) ^ 3)) -
          alpha * (∫ ξ : E, Real.sinc (2 * Real.pi * (2 * t) * ‖ξ‖) *
            (‖𝓕 f ξ‖ ^ 2 / (2 * L) ^ 3))) = _
    rw [hterm0, hterms 1, hterms t, hterms (2 * t)]
  have herr_avg : ∀ {s : ℝ} (hs0 : 0 ≤ s) (hsL : s ≤ L),
      |∫ u : Metric.sphere (0 : E) 1,
          (balAutocorrAt M L (s • (u : E)) -
            (indepAutocorrAt M L (s • (u : E)) - cubeDensityAt M L ^ 2)) ∂σ| ≤
        6 * s / L := by
    intro s hs0 hsL
    have hbal := integrable_balAutocorrAt_sphere hM hL s
    have hind := integrable_indepAutocorrAt_sphere hM hL s
    have hdiff_int : Integrable (fun u : Metric.sphere (0 : E) 1 ↦
        balAutocorrAt M L (s • (u : E)) -
          (indepAutocorrAt M L (s • (u : E)) - cubeDensityAt M L ^ 2)) σ :=
      hbal.sub (hind.sub (integrable_const _))
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hpt : ∀ u : Metric.sphere (0 : E) 1,
        ‖balAutocorrAt M L (s • (u : E)) -
            (indepAutocorrAt M L (s • (u : E)) - cubeDensityAt M L ^ 2)‖ ≤
          6 * s / L := by
      intro u
      have hu : ‖(u : E)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
      have hnorm_su : ‖s • (u : E)‖ = s := by
        rw [norm_smul, hu, mul_one, Real.norm_of_nonneg hs0]
      rw [Real.norm_eq_abs]
      simpa [hnorm_su] using abs_balAutocorrAt_sub_le hM hL (s • (u : E)) (by rwa [hnorm_su])
    calc
      ∫ u : Metric.sphere (0 : E) 1,
          ‖balAutocorrAt M L (s • (u : E)) -
            (indepAutocorrAt M L (s • (u : E)) - cubeDensityAt M L ^ 2)‖ ∂σ
        ≤ ∫ _u : Metric.sphere (0 : E) 1, 6 * s / L ∂σ :=
          integral_mono hdiff_int.norm (integrable_const _) hpt
      _ = 6 * s / L := by simp
  have hbal_split : ∀ s : ℝ,
      (∫ u : Metric.sphere (0 : E) 1, balAutocorrAt M L (s • (u : E)) ∂σ) =
        (∫ u : Metric.sphere (0 : E) 1, indepAutocorrAt M L (s • (u : E)) ∂σ) -
          cubeDensityAt M L ^ 2 +
          ∫ u : Metric.sphere (0 : E) 1,
            (balAutocorrAt M L (s • (u : E)) -
              (indepAutocorrAt M L (s • (u : E)) - cubeDensityAt M L ^ 2)) ∂σ := by
    intro s
    have hbal := integrable_balAutocorrAt_sphere hM hL s
    have hind := integrable_indepAutocorrAt_sphere hM hL s
    let fsub : Metric.sphere (0 : E) 1 → ℝ := fun u ↦
      indepAutocorrAt M L (s • (u : E)) - cubeDensityAt M L ^ 2
    let fdiff : Metric.sphere (0 : E) 1 → ℝ := fun u ↦
      balAutocorrAt M L (s • (u : E)) - fsub u
    have hsub_int : Integrable fsub σ := hind.sub (integrable_const _)
    have hdiff_int : Integrable fdiff σ := hbal.sub hsub_int
    have hadd : (∫ u : Metric.sphere (0 : E) 1, fsub u ∂σ) +
        (∫ u : Metric.sphere (0 : E) 1, fdiff u ∂σ) =
        ∫ u : Metric.sphere (0 : E) 1, balAutocorrAt M L (s • (u : E)) ∂σ := by
      rw [← integral_add hsub_int hdiff_int]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
      dsimp only [fsub, fdiff]
      ring
    have hc : (∫ u : Metric.sphere (0 : E) 1, fsub u ∂σ) =
        (∫ u : Metric.sphere (0 : E) 1, indepAutocorrAt M L (s • (u : E)) ∂σ) -
          cubeDensityAt M L ^ 2 := by
      dsimp only [fsub]
      change Integrable (fun u : Metric.sphere (0 : E) 1 ↦
        indepAutocorrAt M L (s • (u : E))) σ at hind
      rw [integral_sub hind (integrable_const _)]
      simp
    dsimp only [fdiff, fsub] at hadd
    linarith
  have h1_zero :
      (∫ u : Metric.sphere (0 : E) 1, indepAutocorrAt M L ((1 : ℝ) • (u : E)) ∂σ) = 0 := by
    have hz : ∀ u : Metric.sphere (0 : E) 1, indepAutocorrAt M L ((1 : ℝ) • (u : E)) = 0 := by
      intro u
      rw [one_smul]
      exact indepAutocorrAt_unit_eq_zero hindep L u
    simp_rw [hz]
    simp
  have h3pt := two_mul_integral_indepAutocorrAt_sub_le hM hL t
  have he_1 : |∫ u : Metric.sphere (0 : E) 1,
      (balAutocorrAt M L ((1 : ℝ) • (u : E)) -
        (indepAutocorrAt M L ((1 : ℝ) • (u : E)) - cubeDensityAt M L ^ 2)) ∂σ| ≤
      6 * 1 / L := herr_avg zero_le_one hL1
  have he_t : |∫ u : Metric.sphere (0 : E) 1,
      (balAutocorrAt M L (t • (u : E)) -
        (indepAutocorrAt M L (t • (u : E)) - cubeDensityAt M L ^ 2)) ∂σ| ≤
      6 * t / L := herr_avg ht.le (by linarith)
  have he_2t : |∫ u : Metric.sphere (0 : E) 1,
      (balAutocorrAt M L ((2 * t) • (u : E)) -
        (indepAutocorrAt M L ((2 * t) • (u : E)) - cubeDensityAt M L ^ 2)) ∂σ| ≤
      6 * (2 * t) / L := herr_avg (by positivity) hLt
  let E1 : ℝ := ∫ u : Metric.sphere (0 : E) 1,
    (balAutocorrAt M L ((1 : ℝ) • (u : E)) -
      (indepAutocorrAt M L ((1 : ℝ) • (u : E)) - cubeDensityAt M L ^ 2)) ∂σ
  let Et : ℝ := ∫ u : Metric.sphere (0 : E) 1,
    (balAutocorrAt M L (t • (u : E)) -
      (indepAutocorrAt M L (t • (u : E)) - cubeDensityAt M L ^ 2)) ∂σ
  let E2t : ℝ := ∫ u : Metric.sphere (0 : E) 1,
    (balAutocorrAt M L ((2 * t) • (u : E)) -
      (indepAutocorrAt M L ((2 * t) • (u : E)) - cubeDensityAt M L ^ 2)) ∂σ
  let Ft : ℝ := ∫ u : Metric.sphere (0 : E) 1, indepAutocorrAt M L (t • (u : E)) ∂σ
  let F2t : ℝ := ∫ u : Metric.sphere (0 : E) 1, indepAutocorrAt M L ((2 * t) • (u : E)) ∂σ
  rw [hdecomp, hbal_split 1, hbal_split t, hbal_split (2 * t), h1_zero] at hnonneg_int
  change 0 ≤ c0p * (cubeDensityAt M L - cubeDensityAt M L ^ 2) +
    w1 * (0 - cubeDensityAt M L ^ 2 + E1) +
    (2 * alpha * (Ft - cubeDensityAt M L ^ 2 + Et) -
      alpha * (F2t - cubeDensityAt M L ^ 2 + E2t)) at hnonneg_int
  have h1_bnd : w1 * E1 ≤ 6 * |w1| / L := by
    have hle : w1 * E1 ≤ |w1| * |E1| := by
      calc
        w1 * E1 ≤ |w1 * E1| := le_abs_self _
        _ = |w1| * |E1| := abs_mul w1 E1
    have hmul := hle.trans (mul_le_mul_of_nonneg_left he_1 (abs_nonneg w1))
    linarith [show |w1| * (6 * 1 / L) = 6 * |w1| / L by ring]
  have ht_bnd : 2 * alpha * Et ≤ 12 * alpha * t / L := by
    have hmul := mul_le_mul_of_nonneg_left (abs_le.mp he_t).2 (by positivity : 0 ≤ 2 * alpha)
    linarith [show 2 * alpha * (6 * t / L) = 12 * alpha * t / L by ring]
  have h2t_bnd : -alpha * E2t ≤ 12 * alpha * t / L := by
    have hmul := mul_le_mul_of_nonneg_left (neg_le_of_abs_le he_2t) halpha
    linarith [show alpha * (6 * (2 * t) / L) = 12 * alpha * t / L by ring]
  have halpha_bnd : alpha * (2 * Ft - F2t) ≤ alpha * cubeDensityAt M L :=
    mul_le_mul_of_nonneg_left h3pt halpha
  have hnorm_eq : (c0p + w1 + alpha) * cubeDensityAt M L ^ 2 = cubeDensityAt M L ^ 2 := by
    rw [hnorm, one_mul]
  have hrearr :
      c0p * (cubeDensityAt M L - cubeDensityAt M L ^ 2) +
        w1 * (0 - cubeDensityAt M L ^ 2 + E1) +
        (2 * alpha * (Ft - cubeDensityAt M L ^ 2 + Et) -
          alpha * (F2t - cubeDensityAt M L ^ 2 + E2t)) =
      c0p * cubeDensityAt M L + alpha * (2 * Ft - F2t) + w1 * E1 +
        2 * alpha * Et + (-alpha * E2t) - (c0p + w1 + alpha) * cubeDensityAt M L ^ 2 := by
    ring
  have hexp_ca : (c0p + alpha) * cubeDensityAt M L =
      c0p * cubeDensityAt M L + alpha * cubeDensityAt M L := add_mul c0p alpha _
  have herr_split : (6 * |w1| + 24 * alpha * t) / L =
      6 * |w1| / L + 12 * alpha * t / L + 12 * alpha * t / L := by ring
  linarith [hrearr, hnonneg_int, h1_bnd, ht_bnd, h2t_bnd, halpha_bnd, hnorm_eq,
    hexp_ca, herr_split]

/-- **General single-triple dual `sinc` upper-density bound in `ℝ³`**: for any single-triple dual
certificate `(c₀', w₁, α, t)` with `c₀' ≥ 0`, `α ≥ 0`, `t > 0`, `c₀' + w₁ + α = 1`, and
`c₀' + w₁ sinc(r) + α(2 sinc(t r) - sinc(2 t r)) ≥ 0` for all `r : ℝ`, every Lebesgue-measurable
unit-distance-avoiding subset `B ⊆ ℝ³` satisfies `upperCubeDensity B ≤ c₀' + α`. -/
theorem upperCubeDensity_le_of_dualSincCertificate_three
    {c0p w1 alpha t : ℝ} (hc0p : 0 ≤ c0p) (halpha : 0 ≤ alpha) (ht : 0 < t)
    (hnorm : c0p + w1 + alpha = 1)
    (hpos : ∀ r : ℝ, 0 ≤ c0p + w1 * Real.sinc r +
      alpha * (2 * Real.sinc (t * r) - Real.sinc (2 * t * r)))
    {B : Set (EuclideanSpace ℝ (Fin 3))}
    (hmeas : NullMeasurableSet B volume)
    (hindep : (SimpleGraph.unitDistGraph (EuclideanSpace ℝ (Fin 3))).IsIndepSet B) :
    upperCubeDensity B ≤ c0p + alpha := by
  obtain ⟨M, hM_sub, hM_meas, hM_ae⟩ := hmeas.exists_measurable_subset_ae_eq
  have hM_indep : (SimpleGraph.unitDistGraph (EuclideanSpace ℝ (Fin 3))).IsIndepSet M :=
    hindep.mono hM_sub
  rw [upperCubeDensity_congr_ae hM_ae.symm, upperCubeDensity_def]
  let C : ℝ := c0p + alpha
  let K : ℝ := 6 * |w1| + 24 * alpha * t
  have : 0 ≤ C := add_nonneg hc0p halpha
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hlim_err : Filter.Tendsto (fun L : ℝ ↦ K / L) Filter.atTop (𝓝 (0 : ℝ)) := by
    simpa [div_eq_mul_inv, mul_zero] using
      (tendsto_const_nhds (x := K)).mul tendsto_inv_atTop_zero
  have hev_err : ∀ᶠ L : ℝ in Filter.atTop, K / L ≤ ε * (C + ε) :=
    (hlim_err.eventually (ge_mem_nhds (mul_pos hε (by linarith))))
  have hev_L1 : ∀ᶠ L : ℝ in Filter.atTop, 1 ≤ L := Filter.eventually_ge_atTop 1
  have hev_Lt : ∀ᶠ L : ℝ in Filter.atTop, 2 * t ≤ L := Filter.eventually_ge_atTop (2 * t)
  have hev_bound : ∀ᶠ L : ℝ in Filter.atTop, cubeDensityAt M L ≤ C + ε := by
    filter_upwards [hev_err, hev_L1, hev_Lt] with L hKL hL1 hLt
    have hsq := cubeDensityAt_sq_le_of_dualSincCertificate halpha ht hnorm hpos
      hM_meas hM_indep hL1 hLt
    have : 0 ≤ cubeDensityAt M L := cubeDensityAt_nonneg M L (by linarith)
    change cubeDensityAt M L ^ 2 ≤ C * cubeDensityAt M L + K / L at hsq
    by_contra hgt
    rw [not_le] at hgt
    have hδpos : 0 < cubeDensityAt M L := lt_of_le_of_lt (by linarith) hgt
    have hmul1 : (C + ε) * cubeDensityAt M L < cubeDensityAt M L ^ 2 := by
      rw [sq]
      exact mul_lt_mul_of_pos_right hgt hδpos
    have hmul2 : ε * (C + ε) < ε * cubeDensityAt M L :=
      mul_lt_mul_of_pos_left hgt hε
    linarith
  have hcob : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (cubeDensityAt M) :=
    Filter.IsCoboundedUnder.of_frequently_ge
      ((Filter.eventually_atTop.mpr ⟨0, fun _ hL ↦ cubeDensityAt_nonneg M _ hL⟩).frequently)
  exact Filter.limsup_le_of_le hcob hev_bound

/-- Non-vacuous base case for
`PaperLib.MeasureTheory.upperCubeDensity_le_of_dualSincCertificate_three`:
the empty set in `ℝ³` satisfies the dual upper-density bound for every valid certificate. -/
theorem upperCubeDensity_empty_le_of_dualSincCertificate_three
    {c0p w1 alpha t : ℝ} (hc0p : 0 ≤ c0p) (halpha : 0 ≤ alpha) (ht : 0 < t)
    (hnorm : c0p + w1 + alpha = 1)
    (hpos : ∀ r : ℝ, 0 ≤ c0p + w1 * Real.sinc r +
      alpha * (2 * Real.sinc (t * r) - Real.sinc (2 * t * r))) :
    upperCubeDensity (∅ : Set (EuclideanSpace ℝ (Fin 3))) ≤ c0p + alpha :=
  upperCubeDensity_le_of_dualSincCertificate_three hc0p halpha ht hnorm hpos
    MeasurableSet.empty.nullMeasurableSet (Set.pairwise_empty _)

/-- Hypothesis-sharpness witness in `ℝ³`: `Set.univ` is Lebesgue measurable, fails unit-distance
avoidance, and has `upperCubeDensity Set.univ = 1 > 1 / 6`. -/
theorem exists_not_isIndepSet_upperCubeDensity_gt_one_sixth :
    ∃ B : Set (EuclideanSpace ℝ (Fin 3)),
      NullMeasurableSet B volume ∧
      ¬(SimpleGraph.unitDistGraph (EuclideanSpace ℝ (Fin 3))).IsIndepSet B ∧
      1 / 6 < upperCubeDensity B := by
  refine ⟨Set.univ, MeasurableSet.univ.nullMeasurableSet, ?_, ?_⟩
  · intro hindep
    let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 : ℝ)
    have hdist : dist (0 : EuclideanSpace ℝ (Fin 3)) e₀ = 1 := by
      simp [e₀, dist_zero_left]
    have hne : (0 : EuclideanSpace ℝ (Fin 3)) ≠ e₀ := by
      intro heq
      rw [heq, dist_self] at hdist
      exact zero_ne_one hdist
    exact hindep (Set.mem_univ 0) (Set.mem_univ e₀) hne hdist
  · rw [upperCubeDensity_univ 3]
    norm_num

end DualDensityBound

end PaperLib.MeasureTheory
