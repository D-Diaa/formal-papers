module

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Ratio
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.SpecialFunctions.BesselI
public import TauCeti.Geometry.Euclidean.Volume.Sphere

import PaperLib.Geometry.Sphere.LinearIsometry
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate
import TauCeti.Probability.Distributions.VonMisesFisher.Normalizer

/-!
# Spherical Slice Integration, von Mises–Fisher Normalizers, and Spherical Lifts

This module establishes the foundational spherical integration, von Mises–Fisher normalization,
and higher-dimensional lifting identities on unit spheres `Metric.sphere (0 : E) 1` in
finite-dimensional real inner product spaces `E`:

1. **Spherical slice weight (`PaperLib.ProbabilityTheory.sphericalSliceDensity`)**: the unnormalized
   Beta-type slice weight `|S^{d-2}| * (1 - t ^ 2) ^ ((d - 3) / 2)`.
2. **Spherical slice integration
   (`PaperLib.ProbabilityTheory.integral_comp_inner_toSphere_volume`)**:
   orthogonal invariance of zonal integrals over `(volume : Measure E).toSphere` and reduction of
   `∫ y, g ⟪v, y⟫ ∂(volume : Measure E).toSphere` to a one-dimensional weighted interval integral
   over `[-1, 1]`, together with dimension-shifted and non-unit vector specializations.
3. **von Mises–Fisher normalizer and density (`PaperLib.ProbabilityTheory.vmfNormalizer`,
   `PaperLib.ProbabilityTheory.vmfDensity`)**: positivity, exact surface integral normalization via
   modified Bessel functions `Real.besselI`, and logarithmic derivative identity in terms of
   `Real.besselIRatio`.
4. **Higher-dimensional spherical lift (`PaperLib.ProbabilityTheory.sphereLift`,
   `PaperLib.ProbabilityTheory.liftNorthPole`)**: isometric embedding of
   `(x, μ) ∈ S^{d-1} × S^{d-1}` into the unit sphere of `WithLp 2 (E × ℝ)` preserving the inner
   product against the north pole.

## Main declarations

- `PaperLib.ProbabilityTheory.sphericalSliceDensity`,
  `PaperLib.ProbabilityTheory.sphericalSliceDensity_def`,
  `PaperLib.ProbabilityTheory.sphericalSliceDensity_apply`
- `PaperLib.ProbabilityTheory.integral_comp_inner_toSphere_volume_eq_of_unit`,
  `PaperLib.ProbabilityTheory.integral_comp_inner_toSphere_volume`,
  `PaperLib.ProbabilityTheory.integral_comp_inner_toSphere_volume_succ`,
  `PaperLib.ProbabilityTheory.integral_comp_inner_toSphere_volume_of_dim`,
  `PaperLib.ProbabilityTheory.integral_comp_inner_smul_toSphere_volume`
- `PaperLib.ProbabilityTheory.vmfNormalizer`, `PaperLib.ProbabilityTheory.vmfNormalizer_def`,
  `PaperLib.ProbabilityTheory.vmfNormalizer_apply`, `PaperLib.ProbabilityTheory.vmfNormalizer_pos`
- `PaperLib.ProbabilityTheory.vmfDensity`, `PaperLib.ProbabilityTheory.vmfDensity_def`,
  `PaperLib.ProbabilityTheory.vmfDensity_apply`, `PaperLib.ProbabilityTheory.vmfDensity_pos`
- `PaperLib.ProbabilityTheory.integral_exp_inner_toSphere_volume_eq_inv_vmfNormalizer`,
  `PaperLib.ProbabilityTheory.integral_vmfDensity_toSphere_volume`,
  `PaperLib.ProbabilityTheory.hasDerivAt_vmfNormalizer`,
  `PaperLib.ProbabilityTheory.neg_deriv_vmfNormalizer_div_self`
- `PaperLib.ProbabilityTheory.sphereLift`, `PaperLib.ProbabilityTheory.sphereLift_def`,
  `PaperLib.ProbabilityTheory.sphereLift_apply`, `PaperLib.ProbabilityTheory.liftNorthPole`,
  `PaperLib.ProbabilityTheory.liftNorthPole_def`, `PaperLib.ProbabilityTheory.liftNorthPole_apply`,
  `PaperLib.ProbabilityTheory.inner_sphereLift_liftNorthPole`,
  `PaperLib.ProbabilityTheory.finrank_withLp_prod_real`

## References

- Kanti V. Mardia and Peter E. Jupp, *Directional Statistics*, Wiley, 1999,
  DOI `10.1002/9780470316979`.
- Peter Hall, G. S. Watson, and Javier Cabrera, *Kernel Density Estimation with Spherical Data*,
  Biometrika, 1987, DOI `10.1093/biomet/74.4.751`.
-/

public section

noncomputable section

open MeasureTheory Metric Real Set
open scoped ENNReal RealInnerProductSpace

namespace PaperLib.ProbabilityTheory

/-! ### Section 1: Spherical slice density and zonal surface integration -/

/-- Unnormalized Beta-type spherical slice weight in ambient dimension `d` at height `t`:
`|S^{d - 2}| * (1 - t ^ 2) ^ ((d - 3) / 2)`. -/
@[expose]
def sphericalSliceDensity (d : ℕ) (t : ℝ) : ℝ :=
  TauCeti.roundSphereVolume (d - 2) * (1 - t ^ 2) ^ (((d : ℝ) - 3) / 2)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.sphericalSliceDensity`. -/
theorem sphericalSliceDensity_def (d : ℕ) (t : ℝ) :
    sphericalSliceDensity d t =
      TauCeti.roundSphereVolume (d - 2) * (1 - t ^ 2) ^ (((d : ℝ) - 3) / 2) :=
  rfl

/-- Evaluation of `PaperLib.ProbabilityTheory.sphericalSliceDensity`. -/
@[grind =]
theorem sphericalSliceDensity_apply (d : ℕ) (t : ℝ) :
    sphericalSliceDensity d t =
      TauCeti.roundSphereVolume (d - 2) * (1 - t ^ 2) ^ (((d : ℝ) - 3) / 2) :=
  rfl

section SliceIntegration

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Zonal integrals over the polar surface measure `(volume : Measure E).toSphere` are independent
of the choice of unit pole `v ∈ Metric.sphere (0 : E) 1`. -/
theorem integral_comp_inner_toSphere_volume_eq_of_unit
    (v₁ v₂ : Metric.sphere (0 : E) 1) (g : ℝ → ℝ) :
    ∫ y : Metric.sphere (0 : E) 1, g ⟪(v₁ : E), (y : E)⟫ ∂(volume : Measure E).toSphere =
      ∫ y : Metric.sphere (0 : E) 1, g ⟪(v₂ : E), (y : E)⟫ ∂(volume : Measure E).toSphere := by
  obtain ⟨e, he⟩ := LinearIsometryEquiv.exists_linearIsometryEquiv_sphere_apply_eq
    (𝕜 := ℝ) v₁.2 v₂.2
  have hf_mem : ∀ x ∈ Metric.sphere (0 : E) 1, e x ∈ Metric.sphere (0 : E) 1 := fun x hx ↦ by
    rwa [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, ← mem_sphere_zero_iff_norm]
  have hfInv_mem : ∀ x ∈ Metric.sphere (0 : E) 1, e.symm x ∈ Metric.sphere (0 : E) 1 :=
    fun x hx ↦ by
      rwa [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, ← mem_sphere_zero_iff_norm]
  let φ : Metric.sphere (0 : E) 1 ≃ᵐ Metric.sphere (0 : E) 1 :=
    { toFun := Subtype.map e hf_mem
      invFun := Subtype.map e.symm hfInv_mem
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x)
      right_inv := fun x ↦ Subtype.ext (e.apply_symm_apply x)
      measurable_toFun := e.continuous.measurable.subtype_map hf_mem
      measurable_invFun := e.symm.continuous.measurable.subtype_map hfInv_mem }
  have hmap : ((volume : Measure E).toSphere).map φ = (volume : Measure E).toSphere := by
    change ((volume : Measure E).toSphere).map (Subtype.map e hf_mem) = _
    rw [LinearIsometryEquiv.map_toSphere, e.measurePreserving.map_eq]
  have hint := integral_map_equiv (μ := (volume : Measure E).toSphere) φ
    (fun y : Metric.sphere (0 : E) 1 ↦ g ⟪(v₂ : E), (y : E)⟫)
  rw [hmap] at hint
  rw [hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  have hinner : ⟪(v₂ : E), (φ y : E)⟫ = ⟪(v₁ : E), (y : E)⟫ := by
    calc
      ⟪(v₂ : E), (φ y : E)⟫ = ⟪e (v₁ : E), e (y : E)⟫ := by simp [φ, he]
      _ = ⟪(v₁ : E), (y : E)⟫ := e.inner_map_map (v₁ : E) (y : E)
  dsimp only
  rw [hinner]

/-- Constant cancellation identity reducing the symmetric Beta normalization on `S^{d - 1}` to
`|S^{d - 2}|` via Legendre's Gamma duplication formula. -/
private lemma roundSphereVolume_div_beta_const {d : ℕ} (hd : 2 ≤ d) :
    TauCeti.roundSphereVolume (d - 1) *
        (1 / _root_.ProbabilityTheory.beta (((d : ℝ) - 1) / 2) (((d : ℝ) - 1) / 2)) *
        (2 : ℝ)⁻¹ * (4 : ℝ) ^ (1 - ((d : ℝ) - 1) / 2) =
      TauCeti.roundSphereVolume (d - 2) := by
  set a : ℝ := ((d : ℝ) - 1) / 2 with ha_def
  have hd_cast : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
  have ha_pos : 0 < a := by rw [ha_def]; linarith
  have hsub1 : (((d - 1 : ℕ) : ℝ) + 1) / 2 = a + 1 / 2 := by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one, ha_def]
    ring
  have hsub2 : (((d - 2 : ℕ) : ℝ) + 1) / 2 = a := by
    rw [Nat.cast_sub hd, Nat.cast_two, ha_def]
    ring
  have h2a : a + a = 2 * a := by ring
  have hpi : Real.pi ^ (a + 1 / 2) = Real.pi ^ a * √Real.pi := by
    rw [Real.rpow_add Real.pi_pos, ← Real.sqrt_eq_rpow]
  have hfour : (4 : ℝ) ^ (1 - a) = (2 : ℝ) ^ (2 - 2 * a) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul two_pos.le]
    ring_nf
  have htwo : (2 : ℝ)⁻¹ * (2 : ℝ) ^ (2 - 2 * a) = (2 : ℝ) ^ (1 - 2 * a) := by
    rw [show (2 : ℝ)⁻¹ = (2 : ℝ) ^ (-1 : ℝ) by norm_num [Real.rpow_neg],
      ← Real.rpow_add two_pos]
    ring_nf
  have hdup := Real.Gamma_mul_Gamma_add_half a
  have hGa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha_pos).ne'
  have hGa_half : Real.Gamma (a + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG2a : Real.Gamma (2 * a) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  rw [TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma (d - 1),
    TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma (d - 2),
    hsub1, hsub2, _root_.ProbabilityTheory.beta, h2a, hpi, hfour]
  calc
    2 * (Real.pi ^ a * √Real.pi) / Real.Gamma (a + 1 / 2) *
        (1 / (Real.Gamma a * Real.Gamma a / Real.Gamma (2 * a))) *
        (2 : ℝ)⁻¹ * (2 : ℝ) ^ (2 - 2 * a)
      = (2 * Real.pi ^ a / Real.Gamma a) *
          ((Real.Gamma (2 * a) * ((2 : ℝ)⁻¹ * (2 : ℝ) ^ (2 - 2 * a)) * √Real.pi) /
            (Real.Gamma a * Real.Gamma (a + 1 / 2))) := by
        field_simp [hGa, hGa_half, hG2a]
    _ = 2 * Real.pi ^ a / Real.Gamma a := by
        rw [htwo, ← hdup, div_self (mul_ne_zero hGa hGa_half), mul_one]

/-- **Spherical slice formula for zonal integrals**: for any finite-dimensional real inner product
space `E` of dimension `d ≥ 2`, any unit pole `v ∈ Metric.sphere (0 : E) 1`, and any function `g`
continuous on `[-1, 1]`,
`∫ y, g ⟪v, y⟫ ∂(volume : Measure E).toSphere` equals
`|S^{d - 2}| * ∫ t in (-1)..1, g t * (1 - t ^ 2) ^ ((d - 3) / 2)`. -/
theorem integral_comp_inner_toSphere_volume
    (hd : 2 ≤ Module.finrank ℝ E) (v : Metric.sphere (0 : E) 1)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc (-1) 1)) :
    ∫ y : Metric.sphere (0 : E) 1, g ⟪(v : E), (y : E)⟫ ∂(volume : Measure E).toSphere =
      TauCeti.roundSphereVolume (Module.finrank ℝ E - 2) *
        ∫ t in (-1 : ℝ)..1, g t * (1 - t ^ 2) ^ (((Module.finrank ℝ E : ℝ) - 3) / 2) := by
  classical
  set d : ℕ := Module.finrank ℝ E
  set a : ℝ := ((d : ℝ) - 1) / 2
  have hd_cast : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
  have ha_pos : 0 < a := by dsimp [a]; linarith
  let g₀ : ℝ → ℝ := Set.piecewise (Set.Icc (-1 : ℝ) 1) g (fun _ ↦ 0)
  have hg₀_meas : Measurable g₀ :=
    hg.measurable_piecewise continuousOn_const measurableSet_Icc
  have hg₀_eq_Icc : ∀ t ∈ Set.Icc (-1 : ℝ) 1, g₀ t = g t :=
    fun t ht ↦ Set.piecewise_eq_of_mem _ _ _ ht
  have hinner_mem : ∀ y : Metric.sphere (0 : E) 1, ⟪(v : E), (y : E)⟫ ∈ Set.Icc (-1 : ℝ) 1 :=
    fun y ↦ ⟨neg_one_le_real_inner_of_norm_eq_one (norm_eq_of_mem_sphere v)
      (norm_eq_of_mem_sphere y),
      real_inner_le_one_of_norm_eq_one (norm_eq_of_mem_sphere v) (norm_eq_of_mem_sphere y)⟩
  have htoSphere_univ : (volume : Measure E).toSphere Set.univ =
      ENNReal.ofReal (TauCeti.roundSphereVolume (d - 1)) := by
    rw [TauCeti.toSphere_volume_apply_univ,
      TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma (d - 1),
      Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one, sub_add_cancel]
  have htoSphere_smul : (volume : Measure E).toSphere =
      ENNReal.ofReal (TauCeti.roundSphereVolume (d - 1)) •
        TauCeti.Probability.uniformSphereMeasure E := by
    rw [TauCeti.Probability.uniformSphereMeasure_def, htoSphere_univ, smul_smul,
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (TauCeti.roundSphereVolume_pos _)).ne'
        ENNReal.ofReal_ne_top, one_smul]
  have hmap_inner : (TauCeti.Probability.uniformSphereMeasure E).map
      (fun y : Metric.sphere (0 : E) 1 ↦ ⟪(v : E), (y : E)⟫) =
      (_root_.ProbabilityTheory.betaMeasure a a).map (fun u : ℝ ↦ -1 + 2 * u) := by
    have h := TauCeti.Probability.map_inner_uniformSphereMeasure hd (v : E)
    simpa [norm_eq_of_mem_sphere v, d, a] using h
  have h_sphere_int :
      ∫ y : Metric.sphere (0 : E) 1, g ⟪(v : E), (y : E)⟫ ∂(volume : Measure E).toSphere =
        TauCeti.roundSphereVolume (d - 1) * (1 / _root_.ProbabilityTheory.beta a a) *
          ∫ u in (0 : ℝ)..1, (u ^ (a - 1) * (1 - u) ^ (a - 1)) * g₀ (-1 + 2 * u) := by
    have hcongr_y :
        (∫ y : Metric.sphere (0 : E) 1, g ⟪(v : E), (y : E)⟫ ∂(volume : Measure E).toSphere) =
          ∫ y : Metric.sphere (0 : E) 1, g₀ ⟪(v : E), (y : E)⟫
            ∂(volume : Measure E).toSphere :=
      integral_congr_ae (Filter.Eventually.of_forall fun y ↦
        (hg₀_eq_Icc _ (hinner_mem y)).symm)
    rw [hcongr_y, htoSphere_smul, integral_smul_measure,
      ENNReal.toReal_ofReal (TauCeti.roundSphereVolume_pos _).le, smul_eq_mul]
    rw [← integral_map (by fun_prop) hg₀_meas.aestronglyMeasurable, hmap_inner,
      integral_map (by fun_prop) hg₀_meas.aestronglyMeasurable,
      TauCeti.Probability.integral_betaMeasure_eq_one_div_beta_smul ha_pos ha_pos,
      smul_eq_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one, mul_assoc]
    simp only [smul_eq_mul]
  let h : ℝ → ℝ := fun t ↦ ((t + 1) / 2) ^ (a - 1) * ((1 - t) / 2) ^ (a - 1) * g₀ t
  have h_sub :
      (∫ u in (0 : ℝ)..1, (u ^ (a - 1) * (1 - u) ^ (a - 1)) * g₀ (-1 + 2 * u)) =
        (2 : ℝ)⁻¹ * ∫ t in (-1 : ℝ)..1, h t := by
    have h_eq :
        (fun u : ℝ ↦ (u ^ (a - 1) * (1 - u) ^ (a - 1)) * g₀ (-1 + 2 * u)) =
          fun u : ℝ ↦ h (2 * u + (-1)) := by
      ext u
      dsimp [h]
      ring_nf
    rw [h_eq, intervalIntegral.integral_comp_mul_add h two_ne_zero (-1)]
    norm_num
  have h_int_eq :
      (∫ t in (-1 : ℝ)..1, h t) =
        (4 : ℝ) ^ (1 - a) *
          ∫ t in (-1 : ℝ)..1, g t * (1 - t ^ 2) ^ (((d : ℝ) - 3) / 2) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have ht_Icc : t ∈ Set.Icc (-1 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    have htp : 0 ≤ (t + 1) / 2 := by linarith [ht.1]
    have htm : 0 ≤ (1 - t) / 2 := by linarith [ht.2]
    have ht2 : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have ha1 : a - 1 = ((d : ℝ) - 3) / 2 := by dsimp [a]; ring
    have ha2 : -(((d : ℝ) - 3) / 2) = 1 - a := by dsimp [a]; ring
    have hpow : ((t + 1) / 2) ^ (a - 1) * ((1 - t) / 2) ^ (a - 1) =
        (1 - t ^ 2) ^ (a - 1) / (4 : ℝ) ^ (a - 1) := by
      rw [← Real.mul_rpow htp htm,
        show (t + 1) / 2 * ((1 - t) / 2) = (1 - t ^ 2) / 4 by ring,
        Real.div_rpow ht2 (by norm_num : (0 : ℝ) ≤ 4)]
    dsimp [h]
    rw [hpow, hg₀_eq_Icc t ht_Icc, ha1, div_eq_mul_inv,
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), ha2]
    ring
  rw [h_sphere_int, h_sub, h_int_eq]
  calc
    TauCeti.roundSphereVolume (d - 1) * (1 / _root_.ProbabilityTheory.beta a a) *
        ((2 : ℝ)⁻¹ * ((4 : ℝ) ^ (1 - a) *
          ∫ t in (-1 : ℝ)..1, g t * (1 - t ^ 2) ^ (((d : ℝ) - 3) / 2)))
      = (TauCeti.roundSphereVolume (d - 1) * (1 / _root_.ProbabilityTheory.beta a a) *
          (2 : ℝ)⁻¹ * (4 : ℝ) ^ (1 - a)) *
          ∫ t in (-1 : ℝ)..1, g t * (1 - t ^ 2) ^ (((d : ℝ) - 3) / 2) := by ring
    _ = TauCeti.roundSphereVolume (d - 2) *
          ∫ t in (-1 : ℝ)..1, g t * (1 - t ^ 2) ^ (((d : ℝ) - 3) / 2) := by
        rw [roundSphereVolume_div_beta_const hd]

/-- **Spherical slice formula on `S^{q + 1}` (`dim E = q + 2`)**: for `Module.finrank ℝ E = q + 2`
and `g` continuous on `[-1, 1]`,
`∫ y, g ⟪v, y⟫ ∂(volume : Measure E).toSphere` equals
`|S^q| * ∫ t in (-1)..1, g t * (1 - t ^ 2) ^ ((q - 1) / 2)`. -/
theorem integral_comp_inner_toSphere_volume_succ
    {q : ℕ} (hq : Module.finrank ℝ E = q + 2) (v : Metric.sphere (0 : E) 1)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc (-1) 1)) :
    ∫ y : Metric.sphere (0 : E) 1, g ⟪(v : E), (y : E)⟫ ∂(volume : Measure E).toSphere =
      TauCeti.roundSphereVolume q *
        ∫ t in (-1 : ℝ)..1, g t * (1 - t ^ 2) ^ (((q : ℝ) - 1) / 2) := by
  have hd : 2 ≤ Module.finrank ℝ E := by omega
  have h := integral_comp_inner_toSphere_volume hd v hg
  have hsub : Module.finrank ℝ E - 2 = q := by omega
  have hexp : ((Module.finrank ℝ E : ℝ) - 3) / 2 = ((q : ℝ) - 1) / 2 := by
    rw [hq]
    push_cast
    ring
  rw [hsub, hexp] at h
  exact h

/-- **Spherical slice formula on `S^q` (`dim E = q + 1`, `q ≥ 1`)**: for `1 ≤ q`,
`Module.finrank ℝ E = q + 1`, and `g` continuous on `[-1, 1]`,
`∫ y, g ⟪v, y⟫ ∂(volume : Measure E).toSphere` equals
`|S^{q - 1}| * ∫ t in (-1)..1, g t * (1 - t ^ 2) ^ (q / 2 - 1)`. -/
theorem integral_comp_inner_toSphere_volume_of_dim
    {q : ℕ} (hq : 1 ≤ q) (hdim : Module.finrank ℝ E = q + 1) (v : Metric.sphere (0 : E) 1)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc (-1) 1)) :
    ∫ y : Metric.sphere (0 : E) 1, g ⟪(v : E), (y : E)⟫ ∂(volume : Measure E).toSphere =
      TauCeti.roundSphereVolume (q - 1) *
        ∫ t in (-1 : ℝ)..1, g t * (1 - t ^ 2) ^ ((q : ℝ) / 2 - 1) := by
  have hd : 2 ≤ Module.finrank ℝ E := by omega
  have h := integral_comp_inner_toSphere_volume hd v hg
  have hsub : Module.finrank ℝ E - 2 = q - 1 := by omega
  have hexp : ((Module.finrank ℝ E : ℝ) - 3) / 2 = (q : ℝ) / 2 - 1 := by
    rw [hdim]
    push_cast
    ring
  rw [hsub, hexp] at h
  exact h

/-- **Spherical slice formula for non-unit inner product observables**: for `1 ≤ q`,
`Module.finrank ℝ E = q + 1`, `w ≠ 0`, and `g` continuous on `[-‖w‖, ‖w‖]`,
`∫ y, g ⟪w, y⟫ ∂(volume : Measure E).toSphere` equals
`|S^{q - 1}| * ∫ t in (-1)..1, g (‖w‖ * t) * (1 - t ^ 2) ^ (q / 2 - 1)`. -/
theorem integral_comp_inner_smul_toSphere_volume
    {q : ℕ} (hq : 1 ≤ q) (hdim : Module.finrank ℝ E = q + 1) {w : E} (hw : w ≠ 0)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc (-‖w‖) ‖w‖)) :
    ∫ y : Metric.sphere (0 : E) 1, g ⟪w, (y : E)⟫ ∂(volume : Measure E).toSphere =
      TauCeti.roundSphereVolume (q - 1) *
        ∫ t in (-1 : ℝ)..1, g (‖w‖ * t) * (1 - t ^ 2) ^ ((q : ℝ) / 2 - 1) := by
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  let v : Metric.sphere (0 : E) 1 := ⟨‖w‖⁻¹ • w, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ hw_pos.ne']⟩
  have hv_smul : ‖w‖ • (v : E) = w := smul_inv_smul₀ hw_pos.ne' w
  have hg_comp : ContinuousOn (fun t : ℝ ↦ g (‖w‖ * t)) (Set.Icc (-1) 1) :=
    hg.comp (continuous_const.mul continuous_id).continuousOn
      fun t ht ↦ ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  have h := integral_comp_inner_toSphere_volume_of_dim hq hdim v hg_comp
  have hcongr :
      (∫ y : Metric.sphere (0 : E) 1, g ⟪w, (y : E)⟫ ∂(volume : Measure E).toSphere) =
        ∫ y : Metric.sphere (0 : E) 1, g (‖w‖ * ⟪(v : E), (y : E)⟫)
          ∂(volume : Measure E).toSphere := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    have hinner : ⟪w, (y : E)⟫ = ‖w‖ * ⟪(v : E), (y : E)⟫ := by
      calc
        ⟪w, (y : E)⟫ = ⟪‖w‖ • (v : E), (y : E)⟫ := by rw [hv_smul]
        _ = ‖w‖ * ⟪(v : E), (y : E)⟫ := real_inner_smul_left _ _ _
    dsimp only
    rw [hinner]
  rw [hcongr, h]

end SliceIntegration

/-! ### Section 2: von Mises–Fisher normalizer, density, and Bessel ratio derivative -/

/-- The normalizing constant
`C_q(κ) = κ ^ ((q - 1) / 2) / ((2 * π) ^ ((q + 1) / 2) * I_{(q - 1) / 2}(κ))`
of the von Mises–Fisher distribution on `S^q` with respect to the polar surface measure. -/
@[expose]
def vmfNormalizer (q : ℕ) (κ : ℝ) : ℝ :=
  κ ^ (((q : ℝ) - 1) / 2) /
    ((2 * Real.pi) ^ (((q : ℝ) + 1) / 2) * Real.besselI (((q : ℝ) - 1) / 2) κ)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.vmfNormalizer`. -/
theorem vmfNormalizer_def (q : ℕ) (κ : ℝ) :
    vmfNormalizer q κ =
      κ ^ (((q : ℝ) - 1) / 2) /
        ((2 * Real.pi) ^ (((q : ℝ) + 1) / 2) * Real.besselI (((q : ℝ) - 1) / 2) κ) :=
  rfl

/-- Evaluation of `PaperLib.ProbabilityTheory.vmfNormalizer`. -/
@[grind =]
theorem vmfNormalizer_apply (q : ℕ) (κ : ℝ) :
    vmfNormalizer q κ =
      κ ^ (((q : ℝ) - 1) / 2) /
        ((2 * Real.pi) ^ (((q : ℝ) + 1) / 2) * Real.besselI (((q : ℝ) - 1) / 2) κ) :=
  rfl

private lemma vmfNormalizer_pos_of_pos (q : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    0 < vmfNormalizer q κ := by
  rw [vmfNormalizer_apply]
  have hν : -1 < (((q : ℝ) - 1) / 2) := by
    linarith [Nat.cast_nonneg (α := ℝ) q]
  have hI : 0 < Real.besselI (((q : ℝ) - 1) / 2) κ := Real.besselI_pos hν hκ
  positivity

/-- For `1 ≤ q` and `0 < κ`, the von Mises–Fisher normalizing constant `vmfNormalizer q κ` is
strictly positive. -/
theorem vmfNormalizer_pos {q : ℕ} (hq : 1 ≤ q) {κ : ℝ} (hκ : 0 < κ) :
    0 < vmfNormalizer q κ := by
  rw [vmfNormalizer_apply]
  have hq_real : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq
  have hν : -1 < (((q : ℝ) - 1) / 2) := by linarith
  have hI : 0 < Real.besselI (((q : ℝ) - 1) / 2) κ := Real.besselI_pos hν hκ
  positivity

/-- The von Mises–Fisher probability density on `Metric.sphere (0 : E) 1` with mean direction `μ`
and concentration `κ` relative to the polar surface measure `(volume : Measure E).toSphere`. -/
@[expose]
def vmfDensity (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ x : Metric.sphere (0 : E) 1) (κ : ℝ) : ℝ :=
  vmfNormalizer (Module.finrank ℝ E - 1) κ * Real.exp (κ * ⟪(μ : E), (x : E)⟫)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.vmfDensity`. -/
theorem vmfDensity_def (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ x : Metric.sphere (0 : E) 1) (κ : ℝ) :
    vmfDensity E μ x κ =
      vmfNormalizer (Module.finrank ℝ E - 1) κ * Real.exp (κ * ⟪(μ : E), (x : E)⟫) :=
  rfl

/-- Evaluation of `PaperLib.ProbabilityTheory.vmfDensity`. -/
@[grind =]
theorem vmfDensity_apply (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ x : Metric.sphere (0 : E) 1) (κ : ℝ) :
    vmfDensity E μ x κ =
      vmfNormalizer (Module.finrank ℝ E - 1) κ * Real.exp (κ * ⟪(μ : E), (x : E)⟫) :=
  rfl

/-- For `0 < κ`, the von Mises–Fisher density `vmfDensity E μ x κ` is strictly positive. -/
theorem vmfDensity_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ x : Metric.sphere (0 : E) 1) {κ : ℝ} (hκ : 0 < κ) :
    0 < vmfDensity E μ x κ := by
  rw [vmfDensity_apply]
  exact mul_pos (vmfNormalizer_pos_of_pos _ hκ) (Real.exp_pos _)

section VMFIntegralsAndDerivatives

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- In dimension `d = q + 1` (`1 ≤ q`) and for `0 < κ`, the surface integral of
`y ↦ Real.exp (κ * ⟪μ, y⟫)` over `(volume : Measure E).toSphere` equals `(vmfNormalizer q κ)⁻¹`. -/
theorem integral_exp_inner_toSphere_volume_eq_inv_vmfNormalizer
    {q : ℕ} (hq : 1 ≤ q) (hdim : Module.finrank ℝ E = q + 1)
    (μ : Metric.sphere (0 : E) 1) {κ : ℝ} (hκ : 0 < κ) :
    ∫ y : Metric.sphere (0 : E) 1, Real.exp (κ * ⟪(μ : E), (y : E)⟫)
        ∂(volume : Measure E).toSphere =
      (vmfNormalizer q κ)⁻¹ := by
  have hd : 2 ≤ Module.finrank ℝ E := by omega
  have hη : κ • (μ : E) ≠ 0 :=
    smul_ne_zero hκ.ne' (ne_zero_of_mem_sphere one_ne_zero μ)
  have hnorm : ‖κ • (μ : E)‖ = κ := by
    rw [norm_smul, Real.norm_of_nonneg hκ.le, norm_eq_of_mem_sphere μ, mul_one]
  have hbessel := TauCeti.Probability.integral_exp_inner_toSphere_eq_besselI hd hη
  have hcongr :
      (∫ y : Metric.sphere (0 : E) 1, Real.exp (κ * ⟪(μ : E), (y : E)⟫)
          ∂(volume : Measure E).toSphere) =
        ∫ y : Metric.sphere (0 : E) 1, Real.exp ⟪κ • (μ : E), (y : E)⟫
          ∂(volume : Measure E).toSphere := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [real_inner_smul_left]
  have hexp1 : (Module.finrank ℝ E : ℝ) / 2 = ((q : ℝ) + 1) / 2 := by
    rw [hdim]; push_cast; ring
  have hexp2 : 1 - (Module.finrank ℝ E : ℝ) / 2 = -(((q : ℝ) - 1) / 2) := by
    rw [hdim]; push_cast; ring
  have hexp3 : (Module.finrank ℝ E : ℝ) / 2 - 1 = ((q : ℝ) - 1) / 2 := by
    rw [hdim]; push_cast; ring
  rw [hcongr, hbessel, hnorm, hexp2, hexp3, hexp1, Real.rpow_neg hκ.le, vmfNormalizer_apply]
  have hκ_pos : 0 < κ ^ (((q : ℝ) - 1) / 2) := Real.rpow_pos_of_pos hκ _
  have hpi_pos : 0 < (2 * Real.pi) ^ (((q : ℝ) + 1) / 2) := by positivity
  have hI_pos : 0 < Real.besselI (((q : ℝ) - 1) / 2) κ := by
    have hq_real : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr hq
    exact Real.besselI_pos (by linarith) hκ
  field_simp [hκ_pos.ne', hpi_pos.ne', hI_pos.ne']

/-- The von Mises–Fisher density `vmfDensity E μ · κ` integrates to `1` over
`(volume : Measure E).toSphere`. -/
theorem integral_vmfDensity_toSphere_volume
    {q : ℕ} (hq : 1 ≤ q) (hdim : Module.finrank ℝ E = q + 1)
    (μ : Metric.sphere (0 : E) 1) {κ : ℝ} (hκ : 0 < κ) :
    ∫ y : Metric.sphere (0 : E) 1, vmfDensity E μ y κ ∂(volume : Measure E).toSphere = 1 := by
  have hsub : Module.finrank ℝ E - 1 = q := by omega
  simp_rw [vmfDensity_apply, hsub]
  rw [integral_const_mul, integral_exp_inner_toSphere_volume_eq_inv_vmfNormalizer hq hdim μ hκ,
    mul_inv_cancel₀ (vmfNormalizer_pos hq hκ).ne']

end VMFIntegralsAndDerivatives

/-- For `1 ≤ q` and `0 < κ`, the von Mises–Fisher normalizing constant `vmfNormalizer q` has
derivative `-(vmfNormalizer q κ * Real.besselIRatio (((q : ℝ) - 1) / 2) κ)` at `κ`. -/
theorem hasDerivAt_vmfNormalizer {q : ℕ} (hq : 1 ≤ q) {κ : ℝ} (hκ : 0 < κ) :
    HasDerivAt (vmfNormalizer q)
      (-(vmfNormalizer q κ * Real.besselIRatio (((q : ℝ) - 1) / 2) κ)) κ := by
  set ν : ℝ := ((q : ℝ) - 1) / 2
  set c : ℝ := ((2 * Real.pi) ^ (((q : ℝ) + 1) / 2))⁻¹
  have hq_real : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq
  have hI_pos : 0 < Real.besselI ν κ := Real.besselI_pos (by dsimp [ν]; linarith) hκ
  have hpow : HasDerivAt (fun x : ℝ ↦ x ^ ν) (ν * κ ^ (ν - 1)) κ := by
    simpa using (hasDerivAt_id' κ).rpow_const (Or.inl hκ.ne')
  have hbes : HasDerivAt (Real.besselI ν)
      (Real.besselI (ν + 1) κ + ν / κ * Real.besselI ν κ) κ :=
    Real.hasDerivAt_besselI ν hκ.ne'
  have hdiv := (hpow.div hbes hI_pos.ne').const_mul c
  have hfun : (fun x : ℝ ↦ c * (x ^ ν / Real.besselI ν x)) = vmfNormalizer q := by
    ext x
    rw [vmfNormalizer_apply]
    dsimp [c, ν]
    ring
  simp only [Pi.div_apply] at hdiv
  rw [hfun] at hdiv
  refine hdiv.congr_deriv ?_
  rw [vmfNormalizer_apply, Real.besselIRatio_eq_div ν hκ, Real.rpow_sub_one hκ.ne']
  dsimp [c, ν]
  field_simp [hκ.ne', hI_pos.ne']
  ring

/-- Logarithmic derivative of the von Mises–Fisher normalizing constant: for `1 ≤ q` and `0 < κ`,
`-deriv (vmfNormalizer q) κ / vmfNormalizer q κ = Real.besselIRatio (((q : ℝ) - 1) / 2) κ`. -/
theorem neg_deriv_vmfNormalizer_div_self {q : ℕ} (hq : 1 ≤ q) {κ : ℝ} (hκ : 0 < κ) :
    -deriv (vmfNormalizer q) κ / vmfNormalizer q κ =
      Real.besselIRatio (((q : ℝ) - 1) / 2) κ := by
  rw [(hasDerivAt_vmfNormalizer hq hκ).deriv, neg_neg,
    mul_div_cancel_left₀ _ (vmfNormalizer_pos hq hκ).ne']

/-! ### Section 3: Higher-dimensional spherical lift -/

/-- The north pole `(0, 1)` on the unit sphere of `WithLp 2 (E × ℝ)`. -/
@[expose]
def liftNorthPole (E : Type*) [NormedAddCommGroup E] :
    Metric.sphere (0 : WithLp 2 (E × ℝ)) 1 :=
  ⟨WithLp.toLp 2 (0, 1), by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      WithLp.prod_norm_sq_eq_of_L2]
    simp⟩

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.liftNorthPole`. -/
theorem liftNorthPole_def (E : Type*) [NormedAddCommGroup E] :
    liftNorthPole E = ⟨WithLp.toLp 2 (0, 1), by
      rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
        WithLp.prod_norm_sq_eq_of_L2]
      simp⟩ :=
  rfl

/-- Ambient vector representation of `PaperLib.ProbabilityTheory.liftNorthPole`. -/
@[simp, grind =]
theorem liftNorthPole_apply (E : Type*) [NormedAddCommGroup E] :
    (liftNorthPole E : WithLp 2 (E × ℝ)) = WithLp.toLp 2 (0, 1) :=
  rfl

section SphericalLift

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Lifts a unit vector `x ∈ Metric.sphere (0 : E) 1` relative to a unit direction `μ` into the
unit sphere of `WithLp 2 (E × ℝ)` via `(√(1 - ⟪μ, x⟫²) • x, ⟪μ, x⟫)`. -/
@[expose]
def sphereLift (x μ : Metric.sphere (0 : E) 1) : Metric.sphere (0 : WithLp 2 (E × ℝ)) 1 :=
  ⟨WithLp.toLp 2 (Real.sqrt (1 - ⟪(μ : E), (x : E)⟫ ^ 2) • (x : E), ⟪(μ : E), (x : E)⟫), by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      WithLp.prod_norm_sq_eq_of_L2]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, norm_smul,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_eq_of_mem_sphere x, mul_one,
      Real.norm_eq_abs, sq_abs]
    have h1 : ⟪(μ : E), (x : E)⟫ ≤ 1 :=
      real_inner_le_one_of_norm_eq_one (norm_eq_of_mem_sphere μ) (norm_eq_of_mem_sphere x)
    have h2 : -1 ≤ ⟪(μ : E), (x : E)⟫ :=
      neg_one_le_real_inner_of_norm_eq_one (norm_eq_of_mem_sphere μ) (norm_eq_of_mem_sphere x)
    rw [Real.sq_sqrt (by nlinarith), sub_add_cancel, one_pow]⟩

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.sphereLift`. -/
theorem sphereLift_def (x μ : Metric.sphere (0 : E) 1) :
    sphereLift x μ =
      ⟨WithLp.toLp 2 (Real.sqrt (1 - ⟪(μ : E), (x : E)⟫ ^ 2) • (x : E), ⟪(μ : E), (x : E)⟫), by
        rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
          WithLp.prod_norm_sq_eq_of_L2]
        simp only [WithLp.toLp_fst, WithLp.toLp_snd, norm_smul,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_eq_of_mem_sphere x, mul_one,
          Real.norm_eq_abs, sq_abs]
        have h1 : ⟪(μ : E), (x : E)⟫ ≤ 1 :=
          real_inner_le_one_of_norm_eq_one (norm_eq_of_mem_sphere μ) (norm_eq_of_mem_sphere x)
        have h2 : -1 ≤ ⟪(μ : E), (x : E)⟫ :=
          neg_one_le_real_inner_of_norm_eq_one (norm_eq_of_mem_sphere μ) (norm_eq_of_mem_sphere x)
        rw [Real.sq_sqrt (by nlinarith), sub_add_cancel, one_pow]⟩ :=
  rfl

/-- Ambient vector representation of `PaperLib.ProbabilityTheory.sphereLift`. -/
@[simp, grind =]
theorem sphereLift_apply (x μ : Metric.sphere (0 : E) 1) :
    (sphereLift x μ : WithLp 2 (E × ℝ)) =
      WithLp.toLp 2 (Real.sqrt (1 - ⟪(μ : E), (x : E)⟫ ^ 2) • (x : E), ⟪(μ : E), (x : E)⟫) :=
  rfl

/-- The inner product of `sphereLift x μ` with `liftNorthPole E` in `WithLp 2 (E × ℝ)` equals
`⟪μ, x⟫`. -/
theorem inner_sphereLift_liftNorthPole (x μ : Metric.sphere (0 : E) 1) :
    ⟪(sphereLift x μ : WithLp 2 (E × ℝ)), (liftNorthPole E : WithLp 2 (E × ℝ))⟫ =
      ⟪(μ : E), (x : E)⟫ := by
  simp [WithLp.prod_inner_apply]

/-- Dimension of the `ℓ²`-product `WithLp 2 (E × ℝ)` over `ℝ`. -/
@[simp]
theorem finrank_withLp_prod_real [FiniteDimensional ℝ E] :
    Module.finrank ℝ (WithLp 2 (E × ℝ)) = Module.finrank ℝ E + 1 := by
  rw [(WithLp.linearEquiv 2 ℝ (E × ℝ)).finrank_eq, Module.finrank_prod, Module.finrank_self]

end SphericalLift

end PaperLib.ProbabilityTheory
