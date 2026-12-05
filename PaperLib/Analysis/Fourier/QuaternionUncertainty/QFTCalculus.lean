module

public import PaperLib.Analysis.Fourier.QuaternionFourier
public import Mathlib.Analysis.Fourier.AddCircleMulti

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.MeasureTheory.Function.AEEqOfIntegralContinuous
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Dilation, Modulation, Box Fourier Coefficients, Poisson Periodization, and QFT Uniqueness

Reusable Fourier-analytic infrastructure for `Quaternion.twoSidedQFT` on
`EuclideanSpace ℝ (Fin 2)` with values in `ℍ`:

1. **Dilation and modulation**: `Quaternion.dilateVec`, `Quaternion.dilateVecEquiv`,
   measure scaling, `Quaternion.twoSidedQFT_dilate`, `Quaternion.twoSidedQFT_modulate`.
2. **Box Fourier coefficients on `[-L, L]^2`**: `Quaternion.IsCoordPeriodicBox`,
   `Quaternion.boxSet`, `Quaternion.qftBoxCoeff` (`(4 * L ^ 2)⁻¹`), orthogonality on `Ioc (-L) L`,
   and extraction for finite, `tsum`, and dominated trigonometric series.
3. **Unit-cube tiling, Poisson periodization, and `L¹` uniqueness**: `Quaternion.intShift`,
   `Quaternion.unitCube`, `Quaternion.lintegral_tsum_shift_unitCube`,
   `Quaternion.integral_qft_tsum_shift_unitCube`, `boxSet (1 / 2)` equivalence, and `L¹`
   uniqueness via `splitPlusCLM` / `splitMinusCLM` and `UnitAddTorus`.
4. **Lattice hitting & witnesses**: `MeasureTheory.measure_eq_top_set_eq_zero_of_lintegral_lt_top`,
   `Quaternion.ae_finite_lattice_hits_of_measure_lt_top`,
   `Quaternion.measure_zero_lattice_hits_ne_zero_of_measure_lt_one`, and concrete witnesses.

## Main declarations

* `Quaternion.dilateVec`, `Quaternion.dilateVecEquiv`, `Quaternion.integrable_comp_dilateVec`,
  `Quaternion.twoSidedQFT_dilate`, `Quaternion.twoSidedQFT_modulate`,
  `Quaternion.integrable_modulate`, `Quaternion.IsCoordPeriodicBox`, `Quaternion.boxSet`,
  `Quaternion.qftBoxCoeff`, `Quaternion.qftBoxCoeff_finset_trigSeries`,
  `Quaternion.qftBoxCoeff_tsum_trigSeries`, `Quaternion.qftBoxCoeff_tsum_trigSeries_of_dominated`,
  `Quaternion.intShift`, `Quaternion.unitCube`, `Quaternion.lintegral_tsum_shift_unitCube`,
  `Quaternion.integrableOn_tsum_shift_unitCube`, `Quaternion.integral_qft_tsum_shift_unitCube`,
  `MeasureTheory.Integrable.ae_eq_zero_of_forall_mFourierCoeff_eq_zero`,
  `Quaternion.ae_eq_zero_unitCube_of_forall_qftCoeff_eq_zero`,
  `MeasureTheory.measure_eq_top_set_eq_zero_of_lintegral_lt_top`,
  `Quaternion.ae_finite_lattice_hits_of_measure_lt_top`,
  `Quaternion.measure_zero_lattice_hits_ne_zero_of_measure_lt_one`.
-/

public section

open MeasureTheory Filter Set Topology
open scoped Quaternion Real ENNReal BoundedContinuousFunction

namespace Quaternion

/-! ### Private helpers for 2D product measure and quaternionic integrands -/

private noncomputable def equivProd2D : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private lemma equivProd2D_apply (x : EuclideanSpace ℝ (Fin 2)) : equivProd2D x = (x 0, x 1) := by
  ext <;> rfl

private lemma volume_preserving_equivProd2D :
    MeasurePreserving equivProd2D (volume : Measure (EuclideanSpace ℝ (Fin 2))) volume :=
  (volume_preserving_finTwoArrow ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))

private lemma mul_coe_real (C : ℍ) (r : ℝ) : C * (r : ℍ) = r • C := by ext <;> simp [mul_comm]

private lemma coe_real_mul (r : ℝ) (C : ℍ) : (r : ℍ) * C = r • C := by ext <;> simp

private lemma continuous_exp_phase_quatI (a : ℝ) :
    Continuous fun t : ℝ ↦ NormedSpace.exp ((a * t) • quatI) := by
  simp_rw [exp_smul_quatI]; have hc : Continuous fun t : ℝ ↦ a * t := by fun_prop
  exact (Quaternion.continuous_coe.comp (Real.continuous_cos.comp hc)).add
    ((Real.continuous_sin.comp hc).smul (continuous_const (y := quatI)))

private lemma continuous_exp_phase_quatJ (a : ℝ) :
    Continuous fun t : ℝ ↦ NormedSpace.exp ((a * t) • quatJ) := by
  simp_rw [exp_smul_quatJ]; have hc : Continuous fun t : ℝ ↦ a * t := by fun_prop
  exact (Quaternion.continuous_coe.comp (Real.continuous_cos.comp hc)).add
    ((Real.continuous_sin.comp hc).smul (continuous_const (y := quatJ)))

private lemma continuous_exp_smul_quatI (a : ℝ) (i : Fin 2) :
    Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ NormedSpace.exp ((a * x i) • quatI) :=
  (continuous_exp_phase_quatI a).comp (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i)

private lemma continuous_exp_smul_quatJ (a : ℝ) (i : Fin 2) :
    Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ NormedSpace.exp ((a * x i) • quatJ) :=
  (continuous_exp_phase_quatJ a).comp (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i)

private lemma integrable_exp_mul_exp {μ : Measure (EuclideanSpace ℝ (Fin 2))} (a b : ℝ)
    {f : EuclideanSpace ℝ (Fin 2) → ℍ} (hf : Integrable f μ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      NormedSpace.exp ((a * x 0) • quatI) * f x * NormedSpace.exp ((b * x 1) • quatJ)) μ :=
  hf.norm.mono'
    ((((continuous_exp_smul_quatI a 0).aestronglyMeasurable).mul hf.aestronglyMeasurable).mul
      (continuous_exp_smul_quatJ b 1).aestronglyMeasurable)
    (Eventually.of_forall fun _ ↦ by simp [norm_mul])

/-! ### 1. Dilation and Modulation (`namespace Quaternion`) -/

/-- Anisotropic coordinate dilation `(x₀, x₁) ↦ (k₁ x₀, k₂ x₁)` on
`EuclideanSpace ℝ (Fin 2)`. -/
def dilateVec (k₁ k₂ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![k₁ * x 0, k₂ * x 1]

/-- Unfolding identity for `Quaternion.dilateVec`. -/
theorem dilateVec_def (k₁ k₂ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    dilateVec k₁ k₂ x = WithLp.toLp 2 ![k₁ * x 0, k₂ * x 1] := by rw [dilateVec]

/-- First coordinate evaluation of `Quaternion.dilateVec`. -/
@[simp] theorem dilateVec_apply_zero (k₁ k₂ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    dilateVec k₁ k₂ x 0 = k₁ * x 0 := by rw [dilateVec_def]; rfl

/-- Second coordinate evaluation of `Quaternion.dilateVec`. -/
@[simp] theorem dilateVec_apply_one (k₁ k₂ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    dilateVec k₁ k₂ x 1 = k₂ * x 1 := by rw [dilateVec_def]; rfl

/-- Identity dilation on `EuclideanSpace ℝ (Fin 2)`. -/
@[simp] theorem dilateVec_one_one (x : EuclideanSpace ℝ (Fin 2)) : dilateVec 1 1 x = x := by
  ext i; fin_cases i <;> simp

/-- Composition of anisotropic dilations multiplies scaling factors coordinatewise. -/
theorem dilateVec_comp (a₁ a₂ b₁ b₂ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    dilateVec a₁ a₂ (dilateVec b₁ b₂ x) = dilateVec (a₁ * b₁) (a₂ * b₂) x := by
  ext i; fin_cases i <;> simp [mul_assoc]

/-- Continuity of `Quaternion.dilateVec`. -/
@[fun_prop] theorem continuous_dilateVec (k₁ k₂ : ℝ) : Continuous (dilateVec k₁ k₂) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
    (continuous_pi fun i ↦ by fin_cases i <;> fun_prop)

/-- Measurability of `Quaternion.dilateVec`. -/
@[fun_prop] theorem measurable_dilateVec (k₁ k₂ : ℝ) : Measurable (dilateVec k₁ k₂) :=
  (continuous_dilateVec k₁ k₂).measurable

/-- Anisotropic dilation `dilateVec k₁ k₂` bundled as a continuous `ℝ`-linear equivalence when
`k₁ ≠ 0` and `k₂ ≠ 0`. -/
noncomputable def dilateVecEquiv {k₁ k₂ : ℝ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun := dilateVec k₁ k₂
  invFun := dilateVec k₁⁻¹ k₂⁻¹
  map_add' _ _ := by ext i; fin_cases i <;> simp [mul_add]
  map_smul' _ _ := by ext i; fin_cases i <;> simp [mul_left_comm]
  left_inv _ := by ext i; fin_cases i <;> simp [inv_mul_cancel_left₀ hk₁, inv_mul_cancel_left₀ hk₂]
  right_inv _ := by ext i; fin_cases i <;> simp [mul_inv_cancel_left₀ hk₁, mul_inv_cancel_left₀ hk₂]
  continuous_toFun := continuous_dilateVec k₁ k₂
  continuous_invFun := continuous_dilateVec k₁⁻¹ k₂⁻¹

/-- Forward evaluation of `Quaternion.dilateVecEquiv`. -/
@[simp] theorem dilateVecEquiv_apply {k₁ k₂ : ℝ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (x : EuclideanSpace ℝ (Fin 2)) : dilateVecEquiv hk₁ hk₂ x = dilateVec k₁ k₂ x := by
  rw [dilateVecEquiv]; rfl

/-- Inverse evaluation of `Quaternion.dilateVecEquiv`. -/
@[simp] theorem dilateVecEquiv_symm_apply {k₁ k₂ : ℝ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (x : EuclideanSpace ℝ (Fin 2)) : (dilateVecEquiv hk₁ hk₂).symm x = dilateVec k₁⁻¹ k₂⁻¹ x := by
  rw [dilateVecEquiv]; rfl

/-- Determinant of the linear map underlying `Quaternion.dilateVecEquiv`. -/
theorem det_dilateVecEquiv {k₁ k₂ : ℝ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    LinearMap.det ((dilateVecEquiv hk₁ hk₂ : EuclideanSpace ℝ (Fin 2) →L[ℝ]
      EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
      k₁ * k₂ := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hmat : LinearMap.toMatrix b b
      ((dilateVecEquiv hk₁ hk₂ : EuclideanSpace ℝ (Fin 2) →L[ℝ]
        EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
      !![k₁, 0; 0, k₂] := by
    ext i j; rw [LinearMap.toMatrix_apply]
    fin_cases i <;> fin_cases j <;>
      simp [b, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
  rw [← LinearMap.det_toMatrix b, hmat, Matrix.det_fin_two_of]; ring

/-- Pushforward of Lebesgue measure under `dilateVec k₁ k₂` scales `volume` by `|k₁ * k₂|⁻¹`. -/
theorem map_dilateVec_volume {k₁ k₂ : ℝ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    Measure.map (dilateVec k₁ k₂) (volume : Measure (EuclideanSpace ℝ (Fin 2))) =
      ENNReal.ofReal |k₁ * k₂|⁻¹ • volume := by
  have hdet : LinearMap.det ((dilateVecEquiv hk₁ hk₂ : EuclideanSpace ℝ (Fin 2) →L[ℝ]
      EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
    rw [det_dilateVecEquiv hk₁ hk₂]; exact mul_ne_zero hk₁ hk₂
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar
    (volume : Measure (EuclideanSpace ℝ (Fin 2))) hdet
  rw [det_dilateVecEquiv hk₁ hk₂, abs_inv] at hmap
  rwa [show (dilateVec k₁ k₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =
    ⇑(dilateVecEquiv hk₁ hk₂) from funext fun x ↦ (dilateVecEquiv_apply hk₁ hk₂ x).symm]

/-- Preimage measure scaling under `Quaternion.dilateVec`. -/
theorem volume_preimage_dilateVec {k₁ k₂ : ℝ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (s : Set (EuclideanSpace ℝ (Fin 2))) :
    volume (dilateVec k₁ k₂ ⁻¹' s) = ENNReal.ofReal |k₁ * k₂|⁻¹ * volume s := by
  let e := (dilateVecEquiv hk₁ hk₂).toHomeomorph.toMeasurableEquiv
  have he : ⇑e = dilateVec k₁ k₂ := funext (dilateVecEquiv_apply hk₁ hk₂)
  rw [← he, ← e.map_apply s, show Measure.map e (volume : Measure (EuclideanSpace ℝ (Fin 2))) =
    ENNReal.ofReal |k₁ * k₂|⁻¹ • volume by rw [he, map_dilateVec_volume hk₁ hk₂], smul_apply,
    smul_eq_mul]

/-- Image measure scaling under `Quaternion.dilateVec`. -/
theorem volume_image_dilateVec {k₁ k₂ : ℝ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (s : Set (EuclideanSpace ℝ (Fin 2))) :
    volume (dilateVec k₁ k₂ '' s) = ENNReal.ofReal |k₁ * k₂| * volume s := by
  have him : dilateVec k₁ k₂ '' s = dilateVec k₁⁻¹ k₂⁻¹ ⁻¹' s :=
    (dilateVecEquiv hk₁ hk₂).image_eq_preimage_symm s
  rw [him, volume_preimage_dilateVec (inv_ne_zero hk₁) (inv_ne_zero hk₂) s,
    ← mul_inv, abs_inv, inv_inv]

/-- Integrability equivalence under coordinate dilation `dilateVec k₁ k₂` (`k₁, k₂ ≠ 0`). -/
theorem integrable_comp_dilateVec_iff {E : Type*} [NormedAddCommGroup E]
    {k₁ k₂ : ℝ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) {f : EuclideanSpace ℝ (Fin 2) → E} :
    Integrable (fun x ↦ f (dilateVec k₁ k₂ x)) volume ↔ Integrable f volume := by
  let e := (dilateVecEquiv hk₁ hk₂).toHomeomorph.toMeasurableEquiv
  have hc0 : ENNReal.ofReal |k₁ * k₂|⁻¹ ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact inv_pos.mpr (abs_pos.mpr (mul_ne_zero hk₁ hk₂))
  change Integrable (f ∘ ⇑e) volume ↔ Integrable f volume
  rw [← e.measurableEmbedding.integrable_map_iff, show Measure.map e volume =
    ENNReal.ofReal |k₁ * k₂|⁻¹ • volume by
      rw [show ⇑e = dilateVec k₁ k₂ from funext (dilateVecEquiv_apply hk₁ hk₂),
        map_dilateVec_volume hk₁ hk₂], integrable_smul_measure hc0 ENNReal.ofReal_ne_top]

/-- Lebesgue integrability is preserved under nonzero coordinate dilation `dilateVec k₁ k₂`. -/
theorem integrable_comp_dilateVec {k₁ k₂ : ℝ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    {f : EuclideanSpace ℝ (Fin 2) → ℍ} (hf : Integrable f volume) :
    Integrable (fun x ↦ f (dilateVec k₁ k₂ x)) volume :=
  (integrable_comp_dilateVec_iff hk₁ hk₂).mpr hf

/-- Change-of-variables formula for Bochner integrals under `Quaternion.dilateVec`. -/
theorem integral_comp_dilateVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k₁ k₂ : ℝ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (f : EuclideanSpace ℝ (Fin 2) → E) :
    ∫ x : EuclideanSpace ℝ (Fin 2), f (dilateVec k₁ k₂ x) =
      |k₁ * k₂|⁻¹ • ∫ x : EuclideanSpace ℝ (Fin 2), f x := by
  let e := (dilateVecEquiv hk₁ hk₂).toHomeomorph.toMeasurableEquiv
  have hcov := integral_map_equiv (μ := (volume : Measure (EuclideanSpace ℝ (Fin 2)))) e f
  rw [show ⇑e = dilateVec k₁ k₂ from funext (dilateVecEquiv_apply hk₁ hk₂)] at hcov
  rw [← hcov, map_dilateVec_volume hk₁ hk₂, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (abs_nonneg _))]

/-- Dilation identity for the two-sided Quaternionic Fourier Transform (`0 < k₁, k₂`). -/
theorem twoSidedQFT_dilate {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (f : EuclideanSpace ℝ (Fin 2) → ℍ) (ω : EuclideanSpace ℝ (Fin 2)) :
    twoSidedQFT f (WithLp.toLp 2 ![ω 0 / k₁, ω 1 / k₂]) =
      (k₁ * k₂) • twoSidedQFT (fun x ↦ f (dilateVec k₁ k₂ x)) ω := by
  let ω' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![ω 0 / k₁, ω 1 / k₂]
  let g : EuclideanSpace ℝ (Fin 2) → ℍ := fun u ↦
    NormedSpace.exp (-(2 * Real.pi * u 0 * ω' 0) • quatI) * f u *
      NormedSpace.exp (-(2 * Real.pi * u 1 * ω' 1) • quatJ)
  have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦
        NormedSpace.exp (-(2 * Real.pi * x 0 * ω 0) • quatI) * f (dilateVec k₁ k₂ x) *
          NormedSpace.exp (-(2 * Real.pi * x 1 * ω 1) • quatJ)) =
      fun x ↦ g (dilateVec k₁ k₂ x) := funext fun x ↦ by
    dsimp only [g]
    rw [show -(2 * Real.pi * x 0 * ω 0) = -(2 * Real.pi * (dilateVec k₁ k₂ x) 0 * ω' 0) by
        rw [dilateVec_apply_zero]; change _ = -(2 * Real.pi * (k₁ * x 0) * (ω 0 / k₁))
        field_simp [hk₁.ne'],
      show -(2 * Real.pi * x 1 * ω 1) = -(2 * Real.pi * (dilateVec k₁ k₂ x) 1 * ω' 1) by
        rw [dilateVec_apply_one]; change _ = -(2 * Real.pi * (k₂ * x 1) * (ω 1 / k₂))
        field_simp [hk₂.ne']]
  change twoSidedQFT f ω' = _
  rw [twoSidedQFT_def, twoSidedQFT_def, hfun, integral_comp_dilateVec hk₁.ne' hk₂.ne' g,
    abs_of_pos (mul_pos hk₁ hk₂), smul_inv_smul₀ (mul_ne_zero hk₁.ne' hk₂.ne')]

/-- Two-sided modulation in space shifts frequency in `Quaternion.twoSidedQFT`. -/
theorem twoSidedQFT_modulate (a : EuclideanSpace ℝ (Fin 2)) (f : EuclideanSpace ℝ (Fin 2) → ℍ)
    (ω : EuclideanSpace ℝ (Fin 2)) :
    twoSidedQFT (fun t ↦ NormedSpace.exp (-(2 * Real.pi * a 0 * t 0) • quatI) * f t *
        NormedSpace.exp (-(2 * Real.pi * a 1 * t 1) • quatJ)) ω = twoSidedQFT f (ω + a) := by
  rw [twoSidedQFT_def, twoSidedQFT_def]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  have hI : NormedSpace.exp (-(2 * Real.pi * t 0 * ω 0) • quatI) *
      NormedSpace.exp (-(2 * Real.pi * a 0 * t 0) • quatI) =
      NormedSpace.exp (-(2 * Real.pi * t 0 * (ω + a) 0) • quatI) := by
    rw [← exp_smul_quatI_add, show -(2 * Real.pi * t 0 * ω 0) + -(2 * Real.pi * a 0 * t 0) =
      -(2 * Real.pi * t 0 * (ω + a) 0) by simp only [PiLp.add_apply]; ring]
  have hJ : NormedSpace.exp (-(2 * Real.pi * a 1 * t 1) • quatJ) *
      NormedSpace.exp (-(2 * Real.pi * t 1 * ω 1) • quatJ) =
      NormedSpace.exp (-(2 * Real.pi * t 1 * (ω + a) 1) • quatJ) := by
    rw [← exp_smul_quatJ_add, show -(2 * Real.pi * a 1 * t 1) + -(2 * Real.pi * t 1 * ω 1) =
      -(2 * Real.pi * t 1 * (ω + a) 1) by simp only [PiLp.add_apply]; ring]
  calc NormedSpace.exp (-(2 * Real.pi * t 0 * ω 0) • quatI) *
        (NormedSpace.exp (-(2 * Real.pi * a 0 * t 0) • quatI) * f t *
          NormedSpace.exp (-(2 * Real.pi * a 1 * t 1) • quatJ)) *
        NormedSpace.exp (-(2 * Real.pi * t 1 * ω 1) • quatJ)
      = (NormedSpace.exp (-(2 * Real.pi * t 0 * ω 0) • quatI) *
          NormedSpace.exp (-(2 * Real.pi * a 0 * t 0) • quatI)) * f t *
        (NormedSpace.exp (-(2 * Real.pi * a 1 * t 1) • quatJ) *
          NormedSpace.exp (-(2 * Real.pi * t 1 * ω 1) • quatJ)) := by simp only [mul_assoc]
    _ = NormedSpace.exp (-(2 * Real.pi * t 0 * (ω + a) 0) • quatI) * f t *
          NormedSpace.exp (-(2 * Real.pi * t 1 * (ω + a) 1) • quatJ) := by rw [hI, hJ]

/-- Two-sided phase modulation preserves Lebesgue integrability. -/
theorem integrable_modulate (a : EuclideanSpace ℝ (Fin 2)) {f : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hf : Integrable f volume) :
    Integrable (fun t ↦ NormedSpace.exp (-(2 * Real.pi * a 0 * t 0) • quatI) * f t *
      NormedSpace.exp (-(2 * Real.pi * a 1 * t 1) • quatJ)) volume :=
  Integrable.congr (integrable_exp_mul_exp (-(2 * Real.pi * a 0)) (-(2 * Real.pi * a 1)) hf)
    (Eventually.of_forall fun t ↦ by
      dsimp only
      rw [show -(2 * Real.pi * a 0) * t 0 = -(2 * Real.pi * a 0 * t 0) by ring,
        show -(2 * Real.pi * a 1) * t 1 = -(2 * Real.pi * a 1 * t 1) by ring])

/-! ### 2. Coordinate Periodicity and Fourier Coefficients on `[-L, L]^2` -/

/-- Separate-coordinate `2L`-periodicity on `EuclideanSpace ℝ (Fin 2)`. -/
def IsCoordPeriodicBox (L : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℍ) : Prop :=
  (∀ x, f (x + WithLp.toLp 2 ![2 * L, 0]) = f x) ∧
    (∀ x, f (x + WithLp.toLp 2 ![0, 2 * L]) = f x)

/-- Unfolding identity for `Quaternion.IsCoordPeriodicBox`. -/
theorem isCoordPeriodicBox_def (L : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℍ) :
    IsCoordPeriodicBox L f = ((∀ x, f (x + WithLp.toLp 2 ![2 * L, 0]) = f x) ∧
      (∀ x, f (x + WithLp.toLp 2 ![0, 2 * L]) = f x)) := by rw [IsCoordPeriodicBox]

/-- Characterization of `Quaternion.IsCoordPeriodicBox`. -/
theorem isCoordPeriodicBox_iff (L : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℍ) :
    IsCoordPeriodicBox L f ↔ (∀ x, f (x + WithLp.toLp 2 ![2 * L, 0]) = f x) ∧
      (∀ x, f (x + WithLp.toLp 2 ![0, 2 * L]) = f x) := by rw [isCoordPeriodicBox_def]

private lemma periodic_step_int {E : Type*} (f : EuclideanSpace ℝ (Fin 2) → E)
    (v : EuclideanSpace ℝ (Fin 2)) (hv : ∀ x, f (x + v) = f x) (m : ℤ)
    (x : EuclideanSpace ℝ (Fin 2)) : f (x + m • v) = f x := by
  induction m using Int.induction_on generalizing x with
  | zero => simp
  | succ n ih => rw [add_zsmul, one_zsmul, ← add_assoc, hv, ih]
  | pred n ih =>
    have hstep : (-↑n - 1 : ℤ) • v + v = (-↑n : ℤ) • v := by
      conv_lhs => rhs; rw [← one_zsmul v]
      rw [← add_zsmul, sub_add_cancel]
    calc f (x + (-↑n - 1 : ℤ) • v) = f (x + (-↑n - 1 : ℤ) • v + v) := (hv _).symm
      _ = f (x + (-↑n : ℤ) • v) := by rw [add_assoc, hstep]
      _ = f x := ih x

/-- Any `IsCoordPeriodicBox L` function is invariant under integer multiples of `(2L, 0)` and
`(0, 2L)`. -/
theorem isCoordPeriodicBox_add_int {L : ℝ} {f : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hf : IsCoordPeriodicBox L f) (x : EuclideanSpace ℝ (Fin 2)) (m n : ℤ) :
    f (x + WithLp.toLp 2 ![(m : ℝ) * (2 * L), (n : ℝ) * (2 * L)]) = f x := by
  rw [isCoordPeriodicBox_iff] at hf
  have hdec : x + WithLp.toLp 2 ![(m : ℝ) * (2 * L), (n : ℝ) * (2 * L)] =
      (x + m • WithLp.toLp 2 ![2 * L, 0]) + n • WithLp.toLp 2 ![0, 2 * L] := by
    ext i; fin_cases i <;> simp [zsmul_eq_mul]
  rw [hdec, periodic_step_int f _ hf.2, periodic_step_int f _ hf.1]

/-- Equivalence between `IsCoordPeriodicBox L f` and invariance under all integer box shifts. -/
theorem isCoordPeriodicBox_iff_add_int (L : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℍ) :
    IsCoordPeriodicBox L f ↔
      ∀ x (m n : ℤ), f (x + WithLp.toLp 2 ![(m : ℝ) * (2 * L), (n : ℝ) * (2 * L)]) = f x :=
  ⟨isCoordPeriodicBox_add_int, fun h ↦ (isCoordPeriodicBox_iff L f).mpr
    ⟨fun x ↦ by simpa using h x 1 0, fun x ↦ by simpa using h x 0 1⟩⟩

/-- Every quaternionic box mode `exp ((r π x₀ / L) • i) * C * exp ((s π x₁ / L) • j)` is
`IsCoordPeriodicBox L` for `L ≠ 0`. -/
theorem isCoordPeriodicBox_exp_mul_exp {L : ℝ} (hL : L ≠ 0) (r s : ℤ) (C : ℍ) :
    IsCoordPeriodicBox L fun x : EuclideanSpace ℝ (Fin 2) ↦
      NormedSpace.exp (((r : ℝ) * Real.pi * x 0 / L) • quatI) * C *
        NormedSpace.exp (((s : ℝ) * Real.pi * x 1 / L) • quatJ) := by
  rw [isCoordPeriodicBox_iff]; refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · have hI : NormedSpace.exp (((r : ℝ) * Real.pi * (x 0 + 2 * L) / L) • quatI) =
        NormedSpace.exp (((r : ℝ) * Real.pi * x 0 / L) • quatI) := by
      rw [show (r : ℝ) * Real.pi * (x 0 + 2 * L) / L =
          (r : ℝ) * Real.pi * x 0 / L + (r : ℝ) * (2 * Real.pi) by field_simp [hL],
        exp_smul_quatI, exp_smul_quatI, Real.cos_periodic.int_mul, Real.sin_periodic.int_mul]
    simpa [add_zero] using congrArg (fun q ↦ q * C *
      NormedSpace.exp (((s : ℝ) * Real.pi * x 1 / L) • quatJ)) hI
  · have hJ : NormedSpace.exp (((s : ℝ) * Real.pi * (x 1 + 2 * L) / L) • quatJ) =
        NormedSpace.exp (((s : ℝ) * Real.pi * x 1 / L) • quatJ) := by
      rw [show (s : ℝ) * Real.pi * (x 1 + 2 * L) / L =
          (s : ℝ) * Real.pi * x 1 / L + (s : ℝ) * (2 * Real.pi) by field_simp [hL],
        exp_smul_quatJ, exp_smul_quatJ, Real.cos_periodic.int_mul, Real.sin_periodic.int_mul]
    simpa [add_zero] using congrArg (fun q ↦
      NormedSpace.exp (((r : ℝ) * Real.pi * x 0 / L) • quatI) * C * q) hJ

/-- The half-open symmetric box `(-L, L]^2` in `EuclideanSpace ℝ (Fin 2)`. -/
def boxSet (L : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Ioc (-L) L ∧ x 1 ∈ Set.Ioc (-L) L}

/-- Unfolding identity for `Quaternion.boxSet`. -/
theorem boxSet_def (L : ℝ) :
    boxSet L = {x | x 0 ∈ Set.Ioc (-L) L ∧ x 1 ∈ Set.Ioc (-L) L} := by rw [boxSet]

/-- Membership characterization for `Quaternion.boxSet`. -/
@[simp] theorem mem_boxSet_iff (L : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ boxSet L ↔ x 0 ∈ Set.Ioc (-L) L ∧ x 1 ∈ Set.Ioc (-L) L := by rw [boxSet_def]; rfl

/-- `Quaternion.boxSet L` is Borel measurable. -/
@[measurability] theorem measurableSet_boxSet (L : ℝ) : MeasurableSet (boxSet L) := by
  rw [boxSet_def]
  have hp := (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable
  have hq := (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable
  exact (measurableSet_Ioc.preimage hp).inter (measurableSet_Ioc.preimage hq)

/-- Lebesgue measure of `boxSet L` is `4 * L ^ 2` for `0 ≤ L`. -/
theorem volume_boxSet {L : ℝ} (hL : 0 ≤ L) :
    volume (boxSet L) = ENNReal.ofReal (4 * L ^ 2) := by
  have hpre : equivProd2D ⁻¹' (Set.Ioc (-L) L ×ˢ Set.Ioc (-L) L) = boxSet L := by
    ext x; simp [equivProd2D_apply]
  rw [← hpre, volume_preserving_equivProd2D.measure_preimage
      (measurableSet_Ioc.prod measurableSet_Ioc).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, sub_neg_eq_add, ← two_mul,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

/-- The `(r, s)`-th two-sided quaternionic Fourier coefficient of `f` on `[-L, L]^2`, normalized by
`(4 * L ^ 2)⁻¹ = ((2 * L) ^ 2)⁻¹`. -/
noncomputable def qftBoxCoeff (L : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℍ) (r s : ℤ) : ℍ :=
  ((4 * L ^ 2)⁻¹ : ℝ) • ∫ x in boxSet L,
    NormedSpace.exp (-((r : ℝ) * Real.pi * x 0 / L) • quatI) * f x *
      NormedSpace.exp (-((s : ℝ) * Real.pi * x 1 / L) • quatJ)

/-- Unfolding identity for `Quaternion.qftBoxCoeff`. -/
theorem qftBoxCoeff_def (L : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℍ) (r s : ℤ) :
    qftBoxCoeff L f r s = ((4 * L ^ 2)⁻¹ : ℝ) • ∫ x in boxSet L,
      NormedSpace.exp (-((r : ℝ) * Real.pi * x 0 / L) • quatI) * f x *
        NormedSpace.exp (-((s : ℝ) * Real.pi * x 1 / L) • quatJ) := by rw [qftBoxCoeff]

/-- Almost-everywhere congruence on `boxSet L` for `Quaternion.qftBoxCoeff`. -/
theorem qftBoxCoeff_congr_ae {L : ℝ} {f g : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hfg : f =ᵐ[volume.restrict (boxSet L)] g) (r s : ℤ) :
    qftBoxCoeff L f r s = qftBoxCoeff L g r s := by
  rw [qftBoxCoeff_def, qftBoxCoeff_def]; congr 1
  exact integral_congr_ae (hfg.mono fun x hx ↦ by dsimp only; rw [hx])

/-- Additivity of `Quaternion.qftBoxCoeff` for functions integrable on `boxSet L`. -/
theorem qftBoxCoeff_add {L : ℝ} {f g : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hf : IntegrableOn f (boxSet L) volume) (hg : IntegrableOn g (boxSet L) volume) (r s : ℤ) :
    qftBoxCoeff L (f + g) r s = qftBoxCoeff L f r s + qftBoxCoeff L g r s := by
  have hcongr (u : EuclideanSpace ℝ (Fin 2) → ℍ) :
      (fun x ↦ NormedSpace.exp (-((r : ℝ) * Real.pi * x 0 / L) • quatI) * u x *
        NormedSpace.exp (-((s : ℝ) * Real.pi * x 1 / L) • quatJ)) =
      (fun x ↦ NormedSpace.exp ((-((r : ℝ) * Real.pi / L) * x 0) • quatI) * u x *
        NormedSpace.exp ((-((s : ℝ) * Real.pi / L) * x 1) • quatJ)) := by
    funext x
    rw [show -((r : ℝ) * Real.pi * x 0 / L) = -((r : ℝ) * Real.pi / L) * x 0 by ring,
      show -((s : ℝ) * Real.pi * x 1 / L) = -((s : ℝ) * Real.pi / L) * x 1 by ring]
  have hif := integrable_exp_mul_exp (-((r : ℝ) * Real.pi / L)) (-((s : ℝ) * Real.pi / L)) hf
  have hig := integrable_exp_mul_exp (-((r : ℝ) * Real.pi / L)) (-((s : ℝ) * Real.pi / L)) hg
  rw [qftBoxCoeff_def, qftBoxCoeff_def, qftBoxCoeff_def, hcongr (f + g), hcongr f, hcongr g,
    ← smul_add, ← integral_add hif hig]
  congr 1; exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [mul_add, add_mul])

/-- Real homogeneity of `Quaternion.qftBoxCoeff`. -/
theorem qftBoxCoeff_smul (L : ℝ) (c : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℍ) (r s : ℤ) :
    qftBoxCoeff L (c • f) r s = c • qftBoxCoeff L f r s := by
  rw [qftBoxCoeff_def, qftBoxCoeff_def, smul_comm, ← integral_smul c]
  congr 1; exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp)

/-- Finite additivity of `Quaternion.qftBoxCoeff` over finite sums. -/
theorem qftBoxCoeff_sum {ι : Type*} (L : ℝ) (S : Finset ι)
    (F : ι → EuclideanSpace ℝ (Fin 2) → ℍ) (hF : ∀ m ∈ S, IntegrableOn (F m) (boxSet L) volume)
    (r s : ℤ) : qftBoxCoeff L (∑ m ∈ S, F m) r s = ∑ m ∈ S, qftBoxCoeff L (F m) r s := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [qftBoxCoeff_def]
  | insert a S ha ih =>
    have ha_int := hF a (Finset.mem_insert_self a S)
    have hS_int : ∀ m ∈ S, IntegrableOn (F m) (boxSet L) volume :=
      fun m hm ↦ hF m (Finset.mem_insert_of_mem hm)
    have hsum_int : IntegrableOn (∑ m ∈ S, F m) (boxSet L) volume := by
      rw [show (∑ m ∈ S, F m) = fun x ↦ ∑ m ∈ S, F m x from funext fun x ↦ Finset.sum_apply x S F]
      exact integrable_finsetSum S hS_int
    rw [Finset.sum_insert ha, Finset.sum_insert ha, qftBoxCoeff_add ha_int hsum_int, ih hS_int]

private lemma integral_Ioc_cos_add_sin_smul {L : ℝ} (hL : 0 < L) (k : ℤ) (hk : k ≠ 0) (u : ℍ) :
    ∫ t in Set.Ioc (-L) L, (((Real.cos ((k : ℝ) * Real.pi * t / L) : ℝ) : ℍ) +
      Real.sin ((k : ℝ) * Real.pi * t / L) • u) = 0 := by
  have hc : Continuous fun t : ℝ ↦ Real.cos ((k : ℝ) * Real.pi * t / L) := by fun_prop
  have hs : Continuous fun t : ℝ ↦ Real.sin ((k : ℝ) * Real.pi * t / L) := by fun_prop
  have hcos : ∫ t in Set.Ioc (-L) L, Real.cos ((k : ℝ) * Real.pi * t / L) = 0 := by
    have hc0 : (k : ℝ) * Real.pi / L ≠ 0 :=
      div_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr hk) Real.pi_ne_zero) hL.ne'
    rw [← intervalIntegral.integral_of_le (by linarith : -L ≤ L),
      show (fun t : ℝ ↦ Real.cos ((k : ℝ) * Real.pi * t / L)) =
        fun t ↦ Real.cos (((k : ℝ) * Real.pi / L) * t) from
          funext fun t ↦ by rw [show (k : ℝ) * Real.pi * t / L = ((k : ℝ) * Real.pi / L) * t by
            ring],
      intervalIntegral.integral_comp_mul_left (f := Real.cos) hc0, _root_.integral_cos,
      show (k : ℝ) * Real.pi / L * L = (k : ℝ) * Real.pi by field_simp [hL.ne'],
      show (k : ℝ) * Real.pi / L * (-L) = -((k : ℝ) * Real.pi) by field_simp [hL.ne'],
      Real.sin_neg, Real.sin_int_mul_pi]; simp
  have hsin : ∫ t in Set.Ioc (-L) L, Real.sin ((k : ℝ) * Real.pi * t / L) = 0 := by
    rw [← intervalIntegral.integral_of_le (by linarith : -L ≤ L)]
    have hneg := intervalIntegral.integral_comp_neg (a := -L) (b := L)
      (fun t : ℝ ↦ Real.sin ((k : ℝ) * Real.pi * t / L))
    rw [neg_neg] at hneg
    have hodd : (∫ t in (-L)..L, Real.sin ((k : ℝ) * Real.pi * (-t) / L)) =
        -∫ t in (-L)..L, Real.sin ((k : ℝ) * Real.pi * t / L) := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun t _ ↦ by
        rw [show (k : ℝ) * Real.pi * (-t) / L = -((k : ℝ) * Real.pi * t / L) by ring, Real.sin_neg]
    linarith
  have hint1 : IntegrableOn (fun t : ℝ ↦ ((Real.cos ((k : ℝ) * Real.pi * t / L) : ℝ) : ℍ))
      (Set.Ioc (-L) L) volume :=
    (Quaternion.continuous_coe.comp hc).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hint2 : IntegrableOn (fun t : ℝ ↦ Real.sin ((k : ℝ) * Real.pi * t / L) • u)
      (Set.Ioc (-L) L) volume :=
    (hs.smul continuous_const).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h1 : (∫ t in Set.Ioc (-L) L, ((Real.cos ((k : ℝ) * Real.pi * t / L) : ℝ) : ℍ)) = 0 := by
    rw [show (fun t : ℝ ↦ ((Real.cos ((k : ℝ) * Real.pi * t / L) : ℝ) : ℍ)) =
        fun t ↦ Real.cos ((k : ℝ) * Real.pi * t / L) • (1 : ℍ) from
          funext fun _ ↦ by ext <;> simp, integral_smul_const, hcos, zero_smul]
  rw [integral_add hint1 hint2, h1, integral_smul_const, hsin, zero_smul, add_zero]

/-- One-dimensional phase orthogonality on `Set.Ioc (-L) L` along `quatI` (`0 < L`). -/
theorem integral_Ioc_exp_smul_quatI {L : ℝ} (hL : 0 < L) (k : ℤ) :
    ∫ t in Set.Ioc (-L) L, NormedSpace.exp (((k : ℝ) * Real.pi * t / L) • quatI) =
      if k = 0 then ((2 * L : ℝ) : ℍ) else 0 := by
  split_ifs with hk
  · subst hk; simp only [Int.cast_zero, zero_mul, zero_div, zero_smul, NormedSpace.exp_zero]
    rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith), sub_neg_eq_add, ← two_mul]
    ext <;> simp
  · simp_rw [exp_smul_quatI]; exact integral_Ioc_cos_add_sin_smul hL k hk quatI

/-- One-dimensional phase orthogonality on `Set.Ioc (-L) L` along `quatJ` (`0 < L`). -/
theorem integral_Ioc_exp_smul_quatJ {L : ℝ} (hL : 0 < L) (k : ℤ) :
    ∫ t in Set.Ioc (-L) L, NormedSpace.exp (((k : ℝ) * Real.pi * t / L) • quatJ) =
      if k = 0 then ((2 * L : ℝ) : ℍ) else 0 := by
  split_ifs with hk
  · subst hk; simp only [Int.cast_zero, zero_mul, zero_div, zero_smul, NormedSpace.exp_zero]
    rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith), sub_neg_eq_add, ← two_mul]
    ext <;> simp
  · simp_rw [exp_smul_quatJ]; exact integral_Ioc_cos_add_sin_smul hL k hk quatJ

private lemma integrableOn_Ioc_exp_quatI (a L : ℝ) :
    IntegrableOn (fun t : ℝ ↦ NormedSpace.exp ((a * t / L) • quatI)) (Set.Ioc (-L) L) volume :=
  ((continuous_exp_phase_quatI (a / L)).continuousOn.integrableOn_Icc.mono_set
    Ioc_subset_Icc_self).congr_fun (fun t _ ↦ by dsimp only; rw [div_mul_eq_mul_div])
    measurableSet_Ioc

private lemma integrableOn_Ioc_exp_quatJ (a L : ℝ) :
    IntegrableOn (fun t : ℝ ↦ NormedSpace.exp ((a * t / L) • quatJ)) (Set.Ioc (-L) L) volume :=
  ((continuous_exp_phase_quatJ (a / L)).continuousOn.integrableOn_Icc.mono_set
    Ioc_subset_Icc_self).congr_fun (fun t _ ↦ by dsimp only; rw [div_mul_eq_mul_div])
    measurableSet_Ioc

private lemma integrableOn_boxSet_mode {L : ℝ} (hL : 0 < L) (m : ℤ × ℤ) (C : ℍ) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦
      NormedSpace.exp (((m.1 : ℝ) * Real.pi * x 0 / L) • quatI) * C *
        NormedSpace.exp (((m.2 : ℝ) * Real.pi * x 1 / L) • quatJ)) (boxSet L) volume := by
  have hcont := ((continuous_exp_smul_quatI ((m.1 : ℝ) * Real.pi / L) 0).mul
    (continuous_const (y := C))).mul (continuous_exp_smul_quatJ ((m.2 : ℝ) * Real.pi / L) 1)
  refine (IntegrableOn.of_bound (by rw [volume_boxSet hL.le]; exact ENNReal.ofReal_lt_top)
    hcont.aestronglyMeasurable ‖C‖ (Eventually.of_forall fun _ ↦ by simp [norm_mul])).congr_fun
    (fun x _ ↦ by
      dsimp only [Pi.mul_apply]
      rw [show ((m.1 : ℝ) * Real.pi / L) * x 0 = (m.1 : ℝ) * Real.pi * x 0 / L by ring,
        show ((m.2 : ℝ) * Real.pi / L) * x 1 = (m.2 : ℝ) * Real.pi * x 1 / L by ring])
    (measurableSet_boxSet L)

/-- Exact orthogonality evaluation of `qftBoxCoeff` on a single quaternionic box mode. -/
theorem qftBoxCoeff_mode {L : ℝ} (hL : 0 < L) (m₁ m₂ : ℤ) (C : ℍ) (r s : ℤ) :
    qftBoxCoeff L (fun x : EuclideanSpace ℝ (Fin 2) ↦
      NormedSpace.exp (((m₁ : ℝ) * Real.pi * x 0 / L) • quatI) * C *
        NormedSpace.exp (((m₂ : ℝ) * Real.pi * x 1 / L) • quatJ)) r s =
      if (r, s) = (m₁, m₂) then C else 0 := by
  rw [qftBoxCoeff_def]
  let Φ : ℝ × ℝ → ℍ := fun p ↦
    NormedSpace.exp ((((m₁ - r : ℤ) : ℝ) * Real.pi * p.1 / L) • quatI) * C *
      NormedSpace.exp ((((m₂ - s : ℤ) : ℝ) * Real.pi * p.2 / L) • quatJ)
  have hprod_eq : (fun x : EuclideanSpace ℝ (Fin 2) ↦
        NormedSpace.exp (-((r : ℝ) * Real.pi * x 0 / L) • quatI) *
          (NormedSpace.exp (((m₁ : ℝ) * Real.pi * x 0 / L) • quatI) * C *
            NormedSpace.exp (((m₂ : ℝ) * Real.pi * x 1 / L) • quatJ)) *
          NormedSpace.exp (-((s : ℝ) * Real.pi * x 1 / L) • quatJ)) =
      fun x ↦ Φ (equivProd2D x) := by
    funext x; dsimp only [Φ]; rw [equivProd2D_apply]
    have hI : NormedSpace.exp (-((r : ℝ) * Real.pi * x 0 / L) • quatI) *
        NormedSpace.exp (((m₁ : ℝ) * Real.pi * x 0 / L) • quatI) =
        NormedSpace.exp ((((m₁ - r : ℤ) : ℝ) * Real.pi * x 0 / L) • quatI) := by
      rw [← exp_smul_quatI_add, show -((r : ℝ) * Real.pi * x 0 / L) +
        (m₁ : ℝ) * Real.pi * x 0 / L = ((m₁ - r : ℤ) : ℝ) * Real.pi * x 0 / L by
        push_cast; ring]
    have hJ : NormedSpace.exp (((m₂ : ℝ) * Real.pi * x 1 / L) • quatJ) *
        NormedSpace.exp (-((s : ℝ) * Real.pi * x 1 / L) • quatJ) =
        NormedSpace.exp ((((m₂ - s : ℤ) : ℝ) * Real.pi * x 1 / L) • quatJ) := by
      rw [← exp_smul_quatJ_add, show (m₂ : ℝ) * Real.pi * x 1 / L +
        -((s : ℝ) * Real.pi * x 1 / L) = ((m₂ - s : ℤ) : ℝ) * Real.pi * x 1 / L by
        push_cast; ring]
    calc _ = (NormedSpace.exp (-((r : ℝ) * Real.pi * x 0 / L) • quatI) *
          NormedSpace.exp (((m₁ : ℝ) * Real.pi * x 0 / L) • quatI)) * C *
        (NormedSpace.exp (((m₂ : ℝ) * Real.pi * x 1 / L) • quatJ) *
          NormedSpace.exp (-((s : ℝ) * Real.pi * x 1 / L) • quatJ)) := by simp only [mul_assoc]
      _ = _ := by rw [hI, hJ]
  have hpre : equivProd2D ⁻¹' (Set.Ioc (-L) L ×ˢ Set.Ioc (-L) L) = boxSet L := by
    ext x; simp [equivProd2D_apply]
  have hΦ_int : IntegrableOn Φ (Set.Ioc (-L) L ×ˢ Set.Ioc (-L) L) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod,
      ← volume_preserving_equivProd2D.integrableOn_comp_preimage equivProd2D.measurableEmbedding,
      hpre]
    exact integrableOn_boxSet_mode hL (m₁ - r, m₂ - s) C
  rw [hprod_eq, ← hpre, volume_preserving_equivProd2D.setIntegral_preimage_emb
    equivProd2D.measurableEmbedding Φ (Set.Ioc (-L) L ×ˢ Set.Ioc (-L) L), Measure.volume_eq_prod,
    setIntegral_prod Φ hΦ_int]
  have hinner (x₀ : ℝ) : (∫ x₁ in Set.Ioc (-L) L, Φ (x₀, x₁)) =
      (NormedSpace.exp ((((m₁ - r : ℤ) : ℝ) * Real.pi * x₀ / L) • quatI) * C) *
        ∫ x₁ in Set.Ioc (-L) L,
          NormedSpace.exp ((((m₂ - s : ℤ) : ℝ) * Real.pi * x₁ / L) • quatJ) := by
    dsimp only [Φ]
    exact (ContinuousLinearMap.mul ℝ ℍ
      (NormedSpace.exp ((((m₁ - r : ℤ) : ℝ) * Real.pi * x₀ / L) • quatI) * C)).integral_comp_comm
      (integrableOn_Ioc_exp_quatJ (((m₂ - s : ℤ) : ℝ) * Real.pi) L)
  simp_rw [hinner]
  let Rmul := (ContinuousLinearMap.mul ℝ ℍ).flip (C * ∫ x₁ in Set.Ioc (-L) L,
    NormedSpace.exp ((((m₂ - s : ℤ) : ℝ) * Real.pi * x₁ / L) • quatJ))
  have houter : (∫ x₀ in Set.Ioc (-L) L,
      (NormedSpace.exp ((((m₁ - r : ℤ) : ℝ) * Real.pi * x₀ / L) • quatI) * C) *
        ∫ x₁ in Set.Ioc (-L) L,
          NormedSpace.exp ((((m₂ - s : ℤ) : ℝ) * Real.pi * x₁ / L) • quatJ)) =
      (∫ x₀ in Set.Ioc (-L) L, NormedSpace.exp ((((m₁ - r : ℤ) : ℝ) * Real.pi * x₀ / L) • quatI)) *
        (C * ∫ x₁ in Set.Ioc (-L) L,
          NormedSpace.exp ((((m₂ - s : ℤ) : ℝ) * Real.pi * x₁ / L) • quatJ)) := by
    rw [show (fun x₀ : ℝ ↦ (NormedSpace.exp ((((m₁ - r : ℤ) : ℝ) * Real.pi * x₀ / L) • quatI) *
        C) * ∫ x₁ in Set.Ioc (-L) L,
          NormedSpace.exp ((((m₂ - s : ℤ) : ℝ) * Real.pi * x₁ / L) • quatJ)) =
      fun x₀ ↦ Rmul (NormedSpace.exp ((((m₁ - r : ℤ) : ℝ) * Real.pi * x₀ / L) • quatI)) from
        funext fun _ ↦ mul_assoc _ C _]
    exact Rmul.integral_comp_comm (integrableOn_Ioc_exp_quatI (((m₁ - r : ℤ) : ℝ) * Real.pi) L)
  rw [houter, integral_Ioc_exp_smul_quatI hL (m₁ - r), integral_Ioc_exp_smul_quatJ hL (m₂ - s)]
  by_cases hrs : (r, s) = (m₁, m₂)
  · rcases Prod.ext_iff.mp hrs with ⟨hr, hs⟩; have h4L : 4 * L ^ 2 ≠ 0 := by positivity
    simp only [sub_eq_zero.mpr hr.symm, sub_eq_zero.mpr hs.symm, hrs, ↓reduceIte]
    rw [mul_coe_real, coe_real_mul, smul_smul, smul_smul,
      show (4 * L ^ 2)⁻¹ * (2 * L) * (2 * L) = 1 by field_simp [h4L]; ring, one_smul]
  · simp only [hrs, ↓reduceIte]
    by_cases hr : m₁ - r = 0
    · have hs : m₂ - s ≠ 0 := fun h ↦
        hrs (Prod.ext (sub_eq_zero.mp hr).symm (sub_eq_zero.mp h).symm)
      simp only [hs, ↓reduceIte, mul_zero, smul_zero]
    · simp only [hr, ↓reduceIte, zero_mul, smul_zero]

/-- Extraction of box Fourier coefficients for finite quaternionic trigonometric series on
`[-L, L]^2` (`0 < L`). -/
theorem qftBoxCoeff_finset_trigSeries {L : ℝ} (hL : 0 < L) (S : Finset (ℤ × ℤ))
    (C : ℤ × ℤ → ℍ) {f : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hf : ∀ x ∈ boxSet L, f x = ∑ m ∈ S,
      NormedSpace.exp (((m.1 : ℝ) * Real.pi * x 0 / L) • quatI) * C m *
        NormedSpace.exp (((m.2 : ℝ) * Real.pi * x 1 / L) • quatJ)) (r s : ℤ) :
    qftBoxCoeff L f r s = if (r, s) ∈ S then C (r, s) else 0 := by
  classical
  let T : ℤ × ℤ → EuclideanSpace ℝ (Fin 2) → ℍ := fun m x ↦
    NormedSpace.exp (((m.1 : ℝ) * Real.pi * x 0 / L) • quatI) * C m *
      NormedSpace.exp (((m.2 : ℝ) * Real.pi * x 1 / L) • quatJ)
  have hcongr : f =ᵐ[volume.restrict (boxSet L)] (∑ m ∈ S, T m) := by
    filter_upwards [ae_restrict_mem (measurableSet_boxSet L)] with x hx
    simpa [T, Finset.sum_apply] using hf x hx
  rw [qftBoxCoeff_congr_ae hcongr r s,
    qftBoxCoeff_sum L S T (fun m _ ↦ integrableOn_boxSet_mode hL m (C m)) r s]
  have hterm : ∀ m : ℤ × ℤ, qftBoxCoeff L (T m) r s = if (r, s) = m then C m else 0 :=
    fun m ↦ qftBoxCoeff_mode hL m.1 m.2 (C m) r s
  simp_rw [hterm, Finset.sum_ite_eq]

/-- Extraction of box Fourier coefficients for absolutely convergent (`∑' m, ‖C m‖`) quaternionic
trigonometric series on `[-L, L]^2` (`0 < L`). -/
theorem qftBoxCoeff_tsum_trigSeries {L : ℝ} (hL : 0 < L) (C : ℤ × ℤ → ℍ)
    (hC : Summable fun m : ℤ × ℤ ↦ ‖C m‖) {f : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hf : ∀ᵐ x ∂volume.restrict (boxSet L), f x = ∑' m : ℤ × ℤ,
      NormedSpace.exp (((m.1 : ℝ) * Real.pi * x 0 / L) • quatI) * C m *
        NormedSpace.exp (((m.2 : ℝ) * Real.pi * x 1 / L) • quatJ)) (r s : ℤ) :
    qftBoxCoeff L f r s = C (r, s) := by
  let T : ℤ × ℤ → EuclideanSpace ℝ (Fin 2) → ℍ := fun m x ↦
    NormedSpace.exp (((m.1 : ℝ) * Real.pi * x 0 / L) • quatI) * C m *
      NormedSpace.exp (((m.2 : ℝ) * Real.pi * x 1 / L) • quatJ)
  let F : ℤ × ℤ → EuclideanSpace ℝ (Fin 2) → ℍ := fun m x ↦
    NormedSpace.exp (-((r : ℝ) * Real.pi * x 0 / L) • quatI) * T m x *
      NormedSpace.exp (-((s : ℝ) * Real.pi * x 1 / L) • quatJ)
  have hF_int (m : ℤ × ℤ) : Integrable (F m) (volume.restrict (boxSet L)) := by
    rw [show F m = fun x ↦ NormedSpace.exp ((-((r : ℝ) * Real.pi / L) * x 0) • quatI) * T m x *
        NormedSpace.exp ((-((s : ℝ) * Real.pi / L) * x 1) • quatJ) from funext fun x ↦ by
      dsimp only [F]
      rw [show -((r : ℝ) * Real.pi * x 0 / L) = -((r : ℝ) * Real.pi / L) * x 0 by ring,
        show -((s : ℝ) * Real.pi * x 1 / L) = -((s : ℝ) * Real.pi / L) * x 1 by ring]]
    exact integrable_exp_mul_exp (-((r : ℝ) * Real.pi / L)) (-((s : ℝ) * Real.pi / L))
      (integrableOn_boxSet_mode hL m (C m))
  have hF_sum : Summable fun m : ℤ × ℤ ↦ ∫ x in boxSet L, ‖F m x‖ := by
    simp_rw [fun m ↦ show ∫ x in boxSet L, ‖F m x‖ = (4 * L ^ 2) * ‖C m‖ by
      rw [show (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖F m x‖) = fun _ ↦ ‖C m‖ from
          funext fun _ ↦ by simp [F, T, norm_mul],
        setIntegral_const, Measure.real_def, volume_boxSet hL.le,
        ENNReal.toReal_ofReal (by positivity), smul_eq_mul]]
    exact hC.mul_left (4 * L ^ 2)
  have hT_summable (x : EuclideanSpace ℝ (Fin 2)) : Summable (fun m : ℤ × ℤ ↦ T m x) :=
    Summable.of_norm (by simpa [T, norm_mul] using hC)
  have hae : (fun x ↦ NormedSpace.exp (-((r : ℝ) * Real.pi * x 0 / L) • quatI) * f x *
        NormedSpace.exp (-((s : ℝ) * Real.pi * x 1 / L) • quatJ)) =ᵐ[volume.restrict (boxSet L)]
      fun x ↦ ∑' m : ℤ × ℤ, F m x :=
    hf.mono fun x hx ↦ by
      dsimp only; rw [hx]; exact (((hT_summable x).hasSum.mul_left _).mul_right _).tsum_eq.symm
  rw [qftBoxCoeff_def, integral_congr_ae hae,
    ← integral_tsum_of_summable_integral_norm hF_int hF_sum]
  have hsmul := (((4 * L ^ 2)⁻¹ : ℝ) • ContinuousLinearMap.id ℝ ℍ).map_tsum
    (hasSum_integral_of_summable_integral_norm hF_int hF_sum).summable
  have hfun : (fun m : ℤ × ℤ ↦ ((4 * L ^ 2)⁻¹ : ℝ) • ∫ x in boxSet L, F m x) =
      fun m ↦ if m = (r, s) then C m else 0 := by
    funext m; have hm := qftBoxCoeff_mode hL m.1 m.2 (C m) r s; rw [qftBoxCoeff_def] at hm
    by_cases h : m = (r, s)
    · subst h; simp only [↓reduceIte] at hm ⊢; exact hm
    · have hne : (r, s) ≠ m := fun heq ↦ h heq.symm
      simp only [hne, ↓reduceIte] at hm; simp only [h, ↓reduceIte]; exact hm
  change ((4 * L ^ 2)⁻¹ : ℝ) • ∑' m : ℤ × ℤ, ∫ x in boxSet L, F m x = _
  rw [show ((4 * L ^ 2)⁻¹ : ℝ) • ∑' m : ℤ × ℤ, ∫ x in boxSet L, F m x =
    ∑' m : ℤ × ℤ, ((4 * L ^ 2)⁻¹ : ℝ) • ∫ x in boxSet L, F m x from hsmul, hfun, tsum_ite_eq]

/-- Extraction of box Fourier coefficients for dominated convergent quaternionic trigonometric
series on `[-L, L]^2` (`0 < L`). -/
theorem qftBoxCoeff_tsum_trigSeries_of_dominated {L : ℝ} (hL : 0 < L) (C : ℤ × ℤ → ℍ)
    {f : EuclideanSpace ℝ (Fin 2) → ℍ} {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg_int : IntegrableOn g (boxSet L) volume)
    (hdom : ∀ s : Finset (ℤ × ℤ), ∀ᵐ x ∂volume.restrict (boxSet L),
      ‖∑ m ∈ s, NormedSpace.exp (((m.1 : ℝ) * Real.pi * x 0 / L) • quatI) * C m *
        NormedSpace.exp (((m.2 : ℝ) * Real.pi * x 1 / L) • quatJ)‖ ≤ g x)
    (hf_lim : ∀ᵐ x ∂volume.restrict (boxSet L), HasSum (fun m : ℤ × ℤ ↦
      NormedSpace.exp (((m.1 : ℝ) * Real.pi * x 0 / L) • quatI) * C m *
        NormedSpace.exp (((m.2 : ℝ) * Real.pi * x 1 / L) • quatJ)) (f x)) (r s : ℤ) :
    qftBoxCoeff L f r s = C (r, s) := by
  classical
  let T : ℤ × ℤ → EuclideanSpace ℝ (Fin 2) → ℍ := fun m x ↦
    NormedSpace.exp (((m.1 : ℝ) * Real.pi * x 0 / L) • quatI) * C m *
      NormedSpace.exp (((m.2 : ℝ) * Real.pi * x 1 / L) • quatJ)
  let F : Finset (ℤ × ℤ) → EuclideanSpace ℝ (Fin 2) → ℍ := fun S x ↦
    NormedSpace.exp (-((r : ℝ) * Real.pi * x 0 / L) • quatI) * (∑ m ∈ S, T m x) *
      NormedSpace.exp (-((s : ℝ) * Real.pi * x 1 / L) • quatJ)
  have hF_meas (S : Finset (ℤ × ℤ)) :
      AEStronglyMeasurable (F S) (volume.restrict (boxSet L)) := by
    have hS_int : Integrable (fun x ↦ ∑ m ∈ S, T m x) (volume.restrict (boxSet L)) :=
      integrable_finsetSum S fun m _ ↦ integrableOn_boxSet_mode hL m (C m)
    rw [show F S = fun x ↦ NormedSpace.exp ((-((r : ℝ) * Real.pi / L) * x 0) • quatI) *
        (∑ m ∈ S, T m x) * NormedSpace.exp ((-((s : ℝ) * Real.pi / L) * x 1) • quatJ) from
      funext fun x ↦ by
        dsimp only [F]
        rw [show -((r : ℝ) * Real.pi * x 0 / L) = -((r : ℝ) * Real.pi / L) * x 0 by ring,
          show -((s : ℝ) * Real.pi * x 1 / L) = -((s : ℝ) * Real.pi / L) * x 1 by ring]]
    exact (integrable_exp_mul_exp (-((r : ℝ) * Real.pi / L))
      (-((s : ℝ) * Real.pi / L)) hS_int).aestronglyMeasurable
  have hlim := tendsto_integral_filter_of_dominated_convergence g (Eventually.of_forall hF_meas)
    (Eventually.of_forall fun S ↦ (hdom S).mono fun _ hx ↦ by simpa [F, T, norm_mul] using hx)
    hg_int (hf_lim.mono fun _ hx ↦ (hx.const_mul _).mul_const _)
  have hlim_coeff : Tendsto (fun S : Finset (ℤ × ℤ) ↦ qftBoxCoeff L (∑ m ∈ S, T m) r s)
      atTop (𝓝 (qftBoxCoeff L f r s)) := by
    have hsm := (tendsto_const_nhds (x := ((4 * L ^ 2)⁻¹ : ℝ))).smul hlim
    have heq1 : (fun S : Finset (ℤ × ℤ) ↦ ((4 * L ^ 2)⁻¹ : ℝ) • ∫ x in boxSet L, F S x) =
        fun S ↦ qftBoxCoeff L (∑ m ∈ S, T m) r s := by
      funext S; rw [qftBoxCoeff_def]; simp only [F, Finset.sum_apply]
    rwa [heq1, ← qftBoxCoeff_def L f r s] at hsm
  have hev : ∀ᶠ S : Finset (ℤ × ℤ) in atTop, qftBoxCoeff L (∑ m ∈ S, T m) r s = C (r, s) :=
    (eventually_ge_atTop {(r, s)}).mono fun S hS ↦ by
      have hrs : (r, s) ∈ S := hS (Finset.mem_singleton_self _)
      simp [qftBoxCoeff_finset_trigSeries hL S C (fun x _ ↦ Finset.sum_apply x S T) r s, hrs]
  exact tendsto_nhds_unique hlim_coeff (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))

/-! ### 3. Unit Cube Tiling, Poisson Periodization & `L¹` Coefficient Uniqueness -/

/-- Integer lattice shift vector `(k.1, k.2)` in `EuclideanSpace ℝ (Fin 2)`. -/
def intShift (k : ℤ × ℤ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(k.1 : ℝ), (k.2 : ℝ)]

/-- Unfolding identity for `Quaternion.intShift`. -/
theorem intShift_def (k : ℤ × ℤ) :
    intShift k = WithLp.toLp 2 ![(k.1 : ℝ), (k.2 : ℝ)] := by rw [intShift]

/-- First coordinate evaluation of `Quaternion.intShift`. -/
@[simp] theorem intShift_apply_zero (k : ℤ × ℤ) : intShift k 0 = (k.1 : ℝ) := by
  rw [intShift_def]; rfl

/-- Second coordinate evaluation of `Quaternion.intShift`. -/
@[simp] theorem intShift_apply_one (k : ℤ × ℤ) : intShift k 1 = (k.2 : ℝ) := by
  rw [intShift_def]; rfl

/-- Zero integer shift is `0`. -/
@[simp] theorem intShift_zero : intShift (0 : ℤ × ℤ) = 0 := by ext i; fin_cases i <;> simp

/-- Additivity of `Quaternion.intShift`. -/
theorem intShift_add (k m : ℤ × ℤ) : intShift (k + m) = intShift k + intShift m := by
  ext i; fin_cases i <;> simp

/-- Negation of `Quaternion.intShift`. -/
theorem intShift_neg (k : ℤ × ℤ) : intShift (-k) = -intShift k := by ext i; fin_cases i <;> simp

/-- Injectivity of `Quaternion.intShift`. -/
theorem intShift_injective : Function.Injective intShift := fun k m h ↦ Prod.ext
  (Int.cast_injective (by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h :
    (k.1 : ℝ) = m.1))
  (Int.cast_injective (by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h :
    (k.2 : ℝ) = m.2))

/-- The half-open unit cube `[0, 1)^2` in `EuclideanSpace ℝ (Fin 2)`. -/
def unitCube : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Ico (0 : ℝ) 1 ∧ x 1 ∈ Set.Ico (0 : ℝ) 1}

/-- Unfolding identity for `Quaternion.unitCube`. -/
theorem unitCube_def :
    unitCube = {x | x 0 ∈ Set.Ico (0 : ℝ) 1 ∧ x 1 ∈ Set.Ico (0 : ℝ) 1} := by rw [unitCube]

/-- Membership characterization for `Quaternion.unitCube`. -/
@[simp] theorem mem_unitCube_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ unitCube ↔ x 0 ∈ Set.Ico (0 : ℝ) 1 ∧ x 1 ∈ Set.Ico (0 : ℝ) 1 := by rw [unitCube_def]; rfl

/-- `Quaternion.unitCube` is Borel measurable. -/
@[measurability] theorem measurableSet_unitCube : MeasurableSet unitCube := by
  rw [unitCube_def]
  exact (measurableSet_Ico.preimage
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable).inter
    (measurableSet_Ico.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable)

/-- Lebesgue measure of `Quaternion.unitCube` is `1`. -/
@[simp] theorem volume_unitCube : volume unitCube = 1 := by
  have hpre : equivProd2D ⁻¹' (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1) = unitCube := by
    ext x; simp [equivProd2D_apply]
  rw [← hpre, volume_preserving_equivProd2D.measure_preimage
      (measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_Ico, sub_zero, ENNReal.ofReal_one, one_mul]

private def intShiftAddHom : ℤ × ℤ →+ EuclideanSpace ℝ (Fin 2) :=
  { toFun := intShift, map_zero' := intShift_zero, map_add' := intShift_add }

private def intLattice : AddSubgroup (EuclideanSpace ℝ (Fin 2)) := intShiftAddHom.range

private noncomputable def intLatticeEquiv : (ℤ × ℤ) ≃ intLattice :=
  Equiv.ofInjective intShift intShift_injective

private instance instCountableIntLattice : Countable intLattice :=
  Function.Injective.countable intLatticeEquiv.symm.injective

private lemma intLatticeEquiv_coe (k : ℤ × ℤ) :
    ((intLatticeEquiv k : intLattice) : EuclideanSpace ℝ (Fin 2)) = intShift k := rfl

private lemma int_eq_of_abs_cast_sub_lt_one {a b : ℤ} (h : |(a : ℝ) - b| < 1) : a = b := by
  have hcast : ((|a - b| : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by simpa [Int.cast_abs, Int.cast_sub] using h
  have ⟨h1, h2⟩ := abs_lt.mp (Int.cast_lt.mp hcast); omega

private lemma isAddFundamentalDomain_unitCube :
    IsAddFundamentalDomain intLattice unitCube volume := by
  refine IsAddFundamentalDomain.mk' measurableSet_unitCube.nullMeasurableSet fun x ↦ ?_
  refine ⟨intLatticeEquiv (-⌊x 0⌋, -⌊x 1⌋), ?_, fun ℓ hℓ ↦ ?_⟩
  · change (intLatticeEquiv (-⌊x 0⌋, -⌊x 1⌋) : EuclideanSpace ℝ (Fin 2)) + x ∈ unitCube
    rw [intLatticeEquiv_coe, mem_unitCube_iff]
    exact ⟨by simp [Int.cast_neg, neg_add_eq_sub, Int.fract_nonneg, Int.fract_lt_one],
      by simp [Int.cast_neg, neg_add_eq_sub, Int.fract_nonneg, Int.fract_lt_one]⟩
  · obtain ⟨k, rfl⟩ := intLatticeEquiv.surjective ℓ
    change (intLatticeEquiv k : EuclideanSpace ℝ (Fin 2)) + x ∈ unitCube at hℓ
    rw [intLatticeEquiv_coe, mem_unitCube_iff] at hℓ
    simp only [PiLp.add_apply, intShift_apply_zero, intShift_apply_one, Set.mem_Ico] at hℓ
    have hf0 : ((-⌊x 0⌋ : ℤ) : ℝ) = -⌊x 0⌋ := by simp
    have hf1 : ((-⌊x 1⌋ : ℤ) : ℝ) = -⌊x 1⌋ := by simp
    exact congrArg intLatticeEquiv (Prod.ext
      (int_eq_of_abs_cast_sub_lt_one (by dsimp only; rw [abs_lt]; constructor <;>
        linarith [hℓ.1.1, hℓ.1.2, Int.floor_le (x 0), Int.lt_floor_add_one (x 0), hf0]))
      (int_eq_of_abs_cast_sub_lt_one (by dsimp only; rw [abs_lt]; constructor <;>
        linarith [hℓ.2.1, hℓ.2.2, Int.floor_le (x 1), Int.lt_floor_add_one (x 1), hf1])))

private lemma isAddFundamentalDomain_boxSet_half :
    IsAddFundamentalDomain intLattice (boxSet (1 / 2)) volume := by
  refine IsAddFundamentalDomain.mk' (measurableSet_boxSet (1 / 2)).nullMeasurableSet fun x ↦ ?_
  refine ⟨intLatticeEquiv (⌊1 / 2 - x 0⌋, ⌊1 / 2 - x 1⌋), ?_, fun ℓ hℓ ↦ ?_⟩
  · change (intLatticeEquiv (⌊1 / 2 - x 0⌋, ⌊1 / 2 - x 1⌋) : EuclideanSpace ℝ (Fin 2)) + x ∈
      boxSet (1 / 2)
    rw [intLatticeEquiv_coe, mem_boxSet_iff]
    simp only [PiLp.add_apply, intShift_apply_zero, intShift_apply_one, Set.mem_Ioc]
    constructor <;> constructor <;>
      linarith [Int.floor_le (1 / 2 - x 0), Int.lt_floor_add_one (1 / 2 - x 0),
        Int.floor_le (1 / 2 - x 1), Int.lt_floor_add_one (1 / 2 - x 1)]
  · obtain ⟨k, rfl⟩ := intLatticeEquiv.surjective ℓ
    change (intLatticeEquiv k : EuclideanSpace ℝ (Fin 2)) + x ∈ boxSet (1 / 2) at hℓ
    rw [intLatticeEquiv_coe, mem_boxSet_iff] at hℓ
    simp only [PiLp.add_apply, intShift_apply_zero, intShift_apply_one, Set.mem_Ioc] at hℓ
    exact congrArg intLatticeEquiv (Prod.ext
      (int_eq_of_abs_cast_sub_lt_one (by dsimp only; rw [abs_lt]; constructor <;>
        linarith [hℓ.1.1, hℓ.1.2, Int.floor_le (1 / 2 - x 0), Int.lt_floor_add_one (1 / 2 - x 0)]))
      (int_eq_of_abs_cast_sub_lt_one (by dsimp only; rw [abs_lt]; constructor <;>
        linarith [hℓ.2.1, hℓ.2.2, Int.floor_le (1 / 2 - x 1), Int.lt_floor_add_one (1 / 2 - x 1)])))

/-- Unit-cube Lebesgue tiling identity (`lintegral`):
`∫⁻ x in unitCube, ∑' k, g (x + intShift k) = ∫⁻ x, g x`. -/
theorem lintegral_tsum_shift_unitCube {g : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞}
    (hg : AEMeasurable g volume) :
    ∫⁻ x in unitCube, ∑' k : ℤ × ℤ, g (x + intShift k) = ∫⁻ x, g x := by
  have hAEM (k : ℤ × ℤ) : AEMeasurable (fun x ↦ g (x + intShift k)) (volume.restrict unitCube) :=
    (hg.comp_quasiMeasurePreserving
      (measurePreserving_add_right volume (intShift k)).quasiMeasurePreserving).restrict
  rw [lintegral_tsum hAEM, show (fun k : ℤ × ℤ ↦ ∫⁻ x in unitCube, g (x + intShift k)) =
      fun k ↦ ∫⁻ x in unitCube, g ((intLatticeEquiv k : EuclideanSpace ℝ (Fin 2)) + x) from
      funext fun k ↦ by simp [intLatticeEquiv_coe, add_comm],
    intLatticeEquiv.tsum_eq fun ℓ : intLattice ↦
      ∫⁻ x in unitCube, g ((ℓ : EuclideanSpace ℝ (Fin 2)) + x)]
  exact (isAddFundamentalDomain_unitCube.lintegral_eq_tsum'' g).symm

/-- For `f ∈ L¹(ℝ²)`, `k ↦ ‖f (x + intShift k)‖` is summable for a.e. `x ∈ unitCube`. -/
theorem ae_summable_norm_shift_unitCube {f : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hf : Integrable f volume) :
    ∀ᵐ x ∂volume.restrict unitCube, Summable (fun k : ℤ × ℤ ↦ ‖f (x + intShift k)‖) := by
  have hAEM (k : ℤ × ℤ) :
      AEMeasurable (fun x ↦ ‖f (x + intShift k)‖ₑ) (volume.restrict unitCube) :=
    (hf.aestronglyMeasurable.eNorm.comp_quasiMeasurePreserving
      (measurePreserving_add_right volume (intShift k)).quasiMeasurePreserving).restrict
  have hlt : ∫⁻ x in unitCube, ∑' k : ℤ × ℤ, ‖f (x + intShift k)‖ₑ < ⊤ := by
    rw [lintegral_tsum_shift_unitCube hf.aestronglyMeasurable.eNorm]; exact hf.2
  exact (ae_lt_top' (AEMeasurable.tsum hAEM) hlt.ne).mono fun _ hx ↦
    NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hx.ne)

/-- For `f ∈ L¹(ℝ²)`, `k ↦ f (x + intShift k)` is summable for a.e. `x ∈ unitCube`. -/
theorem ae_summable_shift_unitCube {f : EuclideanSpace ℝ (Fin 2) → ℍ} (hf : Integrable f volume) :
    ∀ᵐ x ∂volume.restrict unitCube, Summable (fun k : ℤ × ℤ ↦ f (x + intShift k)) :=
  (ae_summable_norm_shift_unitCube hf).mono fun _ h ↦ Summable.of_norm h

/-- The Poisson periodization `x ↦ ∑' k : ℤ × ℤ, f (x + intShift k)` of `f ∈ L¹(ℝ²)` is
integrable on `unitCube`. -/
theorem integrableOn_tsum_shift_unitCube {f : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hf : Integrable f volume) :
    IntegrableOn (fun x ↦ ∑' k : ℤ × ℤ, f (x + intShift k)) unitCube volume := by
  let e : ℕ ≃ ℤ × ℤ := (Denumerable.eqv (ℤ × ℤ)).symm
  have hS_meas (n : ℕ) : AEStronglyMeasurable
      (fun x ↦ ∑ i ∈ Finset.range n, f (x + intShift (e i))) (volume.restrict unitCube) :=
    Finset.aestronglyMeasurable_fun_sum (Finset.range n) fun i _ ↦
      (hf.aestronglyMeasurable.comp_measurePreserving
        (measurePreserving_add_right volume (intShift (e i)))).restrict
  have hS_lim : ∀ᵐ x ∂volume.restrict unitCube, Tendsto (fun n ↦
      ∑ i ∈ Finset.range n, f (x + intShift (e i))) atTop
        (𝓝 (∑' k : ℤ × ℤ, f (x + intShift k))) :=
    (ae_summable_shift_unitCube hf).mono fun _ hx ↦ (e.hasSum_iff.mpr hx.hasSum).tendsto_sum_nat
  refine ⟨aestronglyMeasurable_of_tendsto_ae atTop hS_meas hS_lim, ?_⟩
  have hbound : ∫⁻ x in unitCube, ‖∑' k : ℤ × ℤ, f (x + intShift k)‖ₑ ≤
      ∫⁻ x in unitCube, ∑' k : ℤ × ℤ, ‖f (x + intShift k)‖ₑ :=
    lintegral_mono fun _ ↦ eNorm_tsum_le_tsum_eNorm
  rw [lintegral_tsum_shift_unitCube hf.aestronglyMeasurable.eNorm] at hbound
  exact hbound.trans_lt hf.2

/-- `L¹(unitCube)` convergence of finite partial sums of the Poisson periodization to
`∑' k, f (x + intShift k)`. -/
theorem tendsto_integral_norm_partial_shift_sub_tsum_unitCube {f : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hf : Integrable f volume) :
    Tendsto (fun s : Finset (ℤ × ℤ) ↦
      ∫ x in unitCube, ‖(∑ k ∈ s, f (x + intShift k)) - ∑' k : ℤ × ℤ, f (x + intShift k)‖)
      atTop (𝓝 0) := by
  let e : ℕ ≃ ℤ × ℤ := (Denumerable.eqv (ℤ × ℤ)).symm
  let N : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ∑' k : ℤ × ℤ, ‖f (x + intShift k)‖
  have hN_meas : AEStronglyMeasurable N (volume.restrict unitCube) :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦
      Finset.aestronglyMeasurable_fun_sum (Finset.range n) fun i _ ↦
        (hf.aestronglyMeasurable.norm.comp_measurePreserving
          (measurePreserving_add_right volume (intShift (e i)))).restrict)
      ((ae_summable_norm_shift_unitCube hf).mono fun _ hx ↦
        (e.hasSum_iff.mpr hx.hasSum).tendsto_sum_nat)
  have hN_fin : HasFiniteIntegral N (volume.restrict unitCube) := by
    have hae : (fun x ↦ ‖N x‖ₑ) =ᵐ[volume.restrict unitCube]
        fun x ↦ ∑' k : ℤ × ℤ, ‖f (x + intShift k)‖ₑ :=
      (ae_summable_norm_shift_unitCube hf).mono fun x hx ↦ by
        dsimp only [N]
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _),
          ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hx]
        simp [ofReal_norm]
    change ∫⁻ x in unitCube, ‖N x‖ₑ < ⊤
    rw [lintegral_congr_ae hae, lintegral_tsum_shift_unitCube hf.aestronglyMeasurable.eNorm]
    exact hf.2
  have hmeas (s : Finset (ℤ × ℤ)) : AEStronglyMeasurable
      (fun x ↦ ‖(∑ k ∈ s, f (x + intShift k)) - ∑' k : ℤ × ℤ, f (x + intShift k)‖)
      (volume.restrict unitCube) :=
    ((Finset.aestronglyMeasurable_fun_sum s fun k _ ↦
      (hf.aestronglyMeasurable.comp_measurePreserving
        (measurePreserving_add_right volume (intShift k))).restrict).sub
      (integrableOn_tsum_shift_unitCube hf).aestronglyMeasurable).norm
  have hbd (s : Finset (ℤ × ℤ)) : ∀ᵐ x ∂volume.restrict unitCube,
      ‖‖(∑ k ∈ s, f (x + intShift k)) - ∑' k : ℤ × ℤ, f (x + intShift k)‖‖ ≤ 2 * N x :=
    (ae_summable_norm_shift_unitCube hf).mono fun x hx ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      have h1 := (norm_sum_le s _).trans (Summable.sum_le_tsum s (fun _ _ ↦ norm_nonneg _) hx)
      calc ‖(∑ k ∈ s, f (x + intShift k)) - ∑' k : ℤ × ℤ, f (x + intShift k)‖
          ≤ ‖∑ k ∈ s, f (x + intShift k)‖ + ‖∑' k : ℤ × ℤ, f (x + intShift k)‖ := norm_sub_le _ _
        _ ≤ N x + N x := add_le_add h1 (norm_tsum_le_tsum_norm hx)
        _ = 2 * N x := (two_mul _).symm
  have hlim : ∀ᵐ x ∂volume.restrict unitCube,
      Tendsto (fun s : Finset (ℤ × ℤ) ↦
        ‖(∑ k ∈ s, f (x + intShift k)) - ∑' k : ℤ × ℤ, f (x + intShift k)‖) atTop (𝓝 0) :=
    (ae_summable_shift_unitCube hf).mono fun x hx ↦ by
      have ht : Tendsto (fun s : Finset (ℤ × ℤ) ↦
          (∑ k ∈ s, f (x + intShift k)) - ∑' k : ℤ × ℤ, f (x + intShift k)) atTop (𝓝 0) := by
        simpa [sub_self] using Tendsto.sub hx.hasSum
          (tendsto_const_nhds (x := ∑' k : ℤ × ℤ, f (x + intShift k)))
      simpa [norm_zero] using ht.norm
  have hmain := tendsto_integral_filter_of_dominated_convergence (fun x ↦ 2 * N x)
    (Eventually.of_forall hmeas) (Eventually.of_forall hbd)
    (Integrable.const_mul ⟨hN_meas, hN_fin⟩ 2) hlim
  rwa [integral_zero] at hmain

/-- **Poisson Fourier coefficient identity**: the `(k.1, k.2)`-th QFT Fourier coefficient of the
periodization `∑' m, f (x + intShift m)` on `unitCube` equals `twoSidedQFT f (intShift k)`. -/
theorem integral_qft_tsum_shift_unitCube {f : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hf : Integrable f volume) (k : ℤ × ℤ) :
    ∫ x in unitCube, NormedSpace.exp (-(2 * Real.pi * x 0 * (k.1 : ℝ)) • quatI) *
        (∑' m : ℤ × ℤ, f (x + intShift m)) *
        NormedSpace.exp (-(2 * Real.pi * x 1 * (k.2 : ℝ)) • quatJ) =
      twoSidedQFT f (intShift k) := by
  let F : ℤ × ℤ → EuclideanSpace ℝ (Fin 2) → ℍ := fun m x ↦
    NormedSpace.exp (-(2 * Real.pi * x 0 * (k.1 : ℝ)) • quatI) * f (x + intShift m) *
      NormedSpace.exp (-(2 * Real.pi * x 1 * (k.2 : ℝ)) • quatJ)
  let G : EuclideanSpace ℝ (Fin 2) → ℍ := fun y ↦
    NormedSpace.exp (-(2 * Real.pi * y 0 * intShift k 0) • quatI) * f y *
      NormedSpace.exp (-(2 * Real.pi * y 1 * intShift k 1) • quatJ)
  have hF_eq (m : ℤ × ℤ) (x : EuclideanSpace ℝ (Fin 2)) : F m x = G (x + intShift m) := by
    dsimp only [F, G]
    have hI : NormedSpace.exp (-(2 * Real.pi * (x + intShift m) 0 * intShift k 0) • quatI) =
        NormedSpace.exp (-(2 * Real.pi * x 0 * (k.1 : ℝ)) • quatI) := by
      rw [PiLp.add_apply, intShift_apply_zero, intShift_apply_zero,
        show -(2 * Real.pi * (x 0 + (m.1 : ℝ)) * (k.1 : ℝ)) =
          -(2 * Real.pi * x 0 * (k.1 : ℝ)) + ((-m.1 * k.1 : ℤ) : ℝ) * (2 * Real.pi) by
          push_cast; ring,
        exp_smul_quatI, exp_smul_quatI, Real.cos_periodic.int_mul, Real.sin_periodic.int_mul]
    have hJ : NormedSpace.exp (-(2 * Real.pi * (x + intShift m) 1 * intShift k 1) • quatJ) =
        NormedSpace.exp (-(2 * Real.pi * x 1 * (k.2 : ℝ)) • quatJ) := by
      rw [PiLp.add_apply, intShift_apply_one, intShift_apply_one,
        show -(2 * Real.pi * (x 1 + (m.2 : ℝ)) * (k.2 : ℝ)) =
          -(2 * Real.pi * x 1 * (k.2 : ℝ)) + ((-m.2 * k.2 : ℤ) : ℝ) * (2 * Real.pi) by
          push_cast; ring,
        exp_smul_quatJ, exp_smul_quatJ, Real.cos_periodic.int_mul, Real.sin_periodic.int_mul]
    rw [hI, hJ]
  have hG_int : Integrable G volume := by
    rw [show G = fun y ↦ NormedSpace.exp ((-(2 * Real.pi * intShift k 0) * y 0) • quatI) * f y *
        NormedSpace.exp ((-(2 * Real.pi * intShift k 1) * y 1) • quatJ) from funext fun y ↦ by
      dsimp only [G]
      rw [show -(2 * Real.pi * y 0 * intShift k 0) = -(2 * Real.pi * intShift k 0) * y 0 by ring,
        show -(2 * Real.pi * y 1 * intShift k 1) = -(2 * Real.pi * intShift k 1) * y 1 by ring]]
    exact integrable_exp_mul_exp (-(2 * Real.pi * intShift k 0))
      (-(2 * Real.pi * intShift k 1)) hf
  have hF_int (m : ℤ × ℤ) : Integrable (F m) (volume.restrict unitCube) := by
    rw [show F m = fun x ↦ G (x + intShift m) from funext (hF_eq m)]
    exact ((measurePreserving_add_right volume (intShift m)).integrable_comp_of_integrable
      hG_int).restrict
  have hF_sum : Summable fun m : ℤ × ℤ ↦ ∫ x in unitCube, ‖F m x‖ := by
    have hnorm (m : ℤ × ℤ) :
        ∫ x in unitCube, ‖F m x‖ = ∫ x in unitCube, ‖f (x + intShift m)‖ :=
      integral_congr_ae (Eventually.of_forall fun x ↦ by simp [F, norm_mul])
    have hAEM (m : ℤ × ℤ) :
        AEMeasurable (fun x ↦ ‖f (x + intShift m)‖ₑ) (volume.restrict unitCube) :=
      (hf.aestronglyMeasurable.eNorm.comp_quasiMeasurePreserving
        (measurePreserving_add_right volume (intShift m)).quasiMeasurePreserving).restrict
    have htsum_ne : ∑' m : ℤ × ℤ, ∫⁻ x in unitCube, ‖f (x + intShift m)‖ₑ ≠ ⊤ := by
      rw [← lintegral_tsum hAEM, lintegral_tsum_shift_unitCube hf.aestronglyMeasurable.eNorm]
      exact hf.2.ne
    have hcoe (m : ℤ × ℤ) :
        (‖∫ x in unitCube, ‖f (x + intShift m)‖‖₊ : ℝ≥0∞) =
          ∫⁻ x in unitCube, ‖f (x + intShift m)‖ₑ := by
      have hm_int : Integrable (fun x ↦ f (x + intShift m)) (volume.restrict unitCube) :=
        ((measurePreserving_add_right volume (intShift m)).integrable_comp_of_integrable
          hf).restrict
      rw [← eNorm_eq_nnNorm, ← ofReal_norm,
        Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
        show (∫ x in unitCube, ‖f (x + intShift m)‖) =
          ∫ x in unitCube, (‖f (x + intShift m)‖₊ : ℝ) from by simp [coe_nnNorm],
        ← lintegral_coe_eq_integral (fun x ↦ ‖f (x + intShift m)‖₊) hm_int.norm]
      exact lintegral_congr_ae (Eventually.of_forall fun _ ↦ by simp [eNorm_eq_nnNorm])
    have hnn : Summable fun m : ℤ × ℤ ↦ ‖∫ x in unitCube, ‖f (x + intShift m)‖‖₊ := by
      rw [← ENNReal.tsum_coe_ne_top_iff_summable]; simpa [funext hcoe] using htsum_ne
    rw [show (fun m : ℤ × ℤ ↦ ∫ x in unitCube, ‖F m x‖) =
        fun m ↦ (‖∫ x in unitCube, ‖f (x + intShift m)‖‖₊ : ℝ) from funext fun m ↦ by
      rw [hnorm m, coe_nnNorm, Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]]
    exact NNReal.summable_coe.mpr hnn
  have hae : (fun x ↦ NormedSpace.exp (-(2 * Real.pi * x 0 * (k.1 : ℝ)) • quatI) *
        (∑' m : ℤ × ℤ, f (x + intShift m)) *
        NormedSpace.exp (-(2 * Real.pi * x 1 * (k.2 : ℝ)) • quatJ)) =ᵐ[volume.restrict unitCube]
      fun x ↦ ∑' m : ℤ × ℤ, F m x :=
    (ae_summable_shift_unitCube hf).mono fun _ hx ↦
      ((hx.hasSum.mul_left _).mul_right _).tsum_eq.symm
  rw [integral_congr_ae hae, ← integral_tsum_of_summable_integral_norm hF_int hF_sum]
  have hF_fun : (fun m : ℤ × ℤ ↦ ∫ x in unitCube, F m x) =
      fun m ↦ ∫ x in unitCube, G ((intLatticeEquiv m : intLattice) +ᵥ x) := funext fun m ↦
    integral_congr_ae (Eventually.of_forall fun x ↦ by rw [hF_eq m x, add_comm]; rfl)
  rw [hF_fun, intLatticeEquiv.tsum_eq fun ℓ : intLattice ↦ ∫ x in unitCube, G (ℓ +ᵥ x),
    ← isAddFundamentalDomain_unitCube.integral_eq_tsum'' G hG_int, twoSidedQFT_def]

/-- Equivalence between `IsCoordPeriodicBox (1 / 2) φ` and `ℤ × ℤ`-invariance under `intShift`. -/
theorem isCoordPeriodicBox_half_iff (φ : EuclideanSpace ℝ (Fin 2) → ℍ) :
    IsCoordPeriodicBox (1 / 2) φ ↔ ∀ x (k : ℤ × ℤ), φ (x + intShift k) = φ x := by
  rw [isCoordPeriodicBox_iff_add_int]; simp only [show 2 * (1 / 2 : ℝ) = 1 by norm_num, mul_one]
  exact ⟨fun h x k ↦ by simpa [intShift_def] using h x k.1 k.2,
    fun h x m n ↦ by simpa [intShift_def] using h x (m, n)⟩

/-- For `ℤ × ℤ`-periodic functions, integrability on `unitCube` is equivalent to integrability
on `boxSet (1 / 2)`. -/
theorem integrableOn_unitCube_iff_boxSet_half {E : Type*} [NormedAddCommGroup E]
    {φ : EuclideanSpace ℝ (Fin 2) → E} (hφ : ∀ x (k : ℤ × ℤ), φ (x + intShift k) = φ x) :
    IntegrableOn φ unitCube volume ↔ IntegrableOn φ (boxSet (1 / 2)) volume := by
  refine isAddFundamentalDomain_unitCube.integrableOn_iff isAddFundamentalDomain_boxSet_half
    fun ℓ x ↦ ?_
  obtain ⟨k, rfl⟩ := intLatticeEquiv.surjective ℓ
  change φ ((intLatticeEquiv k : EuclideanSpace ℝ (Fin 2)) + x) = φ x
  rw [intLatticeEquiv_coe, add_comm]; exact hφ x k

/-- For any `ℤ × ℤ`-periodic function `φ`, `∫ x in unitCube, φ x = ∫ x in boxSet (1 / 2), φ x`. -/
theorem integral_unitCube_eq_integral_boxSet_half {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : EuclideanSpace ℝ (Fin 2) → E}
    (hφ : ∀ x (k : ℤ × ℤ), φ (x + intShift k) = φ x) :
    ∫ x in unitCube, φ x = ∫ x in boxSet (1 / 2), φ x := by
  refine isAddFundamentalDomain_unitCube.setIntegral_eq isAddFundamentalDomain_boxSet_half
    fun ℓ x ↦ ?_
  obtain ⟨k, rfl⟩ := intLatticeEquiv.surjective ℓ
  change φ ((intLatticeEquiv k : EuclideanSpace ℝ (Fin 2)) + x) = φ x
  rw [intLatticeEquiv_coe, add_comm]; exact hφ x k

/-- For `1`-periodic `φ` (`IsCoordPeriodicBox (1 / 2) φ`), the integral over `unitCube` equals
the integral over `boxSet (1 / 2)`. -/
theorem integral_unitCube_eq_integral_boxSet_of_isCoordPeriodicBox_half
    {φ : EuclideanSpace ℝ (Fin 2) → ℍ} (hφ : IsCoordPeriodicBox (1 / 2) φ) :
    ∫ x in unitCube, φ x = ∫ x in boxSet (1 / 2), φ x :=
  integral_unitCube_eq_integral_boxSet_half ((isCoordPeriodicBox_half_iff φ).mp hφ)

/-- For `1`-periodic `φ` (`IsCoordPeriodicBox (1 / 2) φ`), `qftBoxCoeff (1 / 2) φ r s` equals the
corresponding phase integral over `unitCube`. -/
theorem qftBoxCoeff_half_eq_integral_unitCube {φ : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hφ : IsCoordPeriodicBox (1 / 2) φ) (r s : ℤ) :
    qftBoxCoeff (1 / 2) φ r s =
      ∫ x in unitCube, NormedSpace.exp (-(2 * Real.pi * x 0 * (r : ℝ)) • quatI) * φ x *
        NormedSpace.exp (-(2 * Real.pi * x 1 * (s : ℝ)) • quatJ) := by
  have hper := (isCoordPeriodicBox_half_iff φ).mp hφ
  rw [qftBoxCoeff_def, show (4 * (1 / 2 : ℝ) ^ 2)⁻¹ = 1 by norm_num, one_smul,
    show (fun x : EuclideanSpace ℝ (Fin 2) ↦
        NormedSpace.exp (-((r : ℝ) * Real.pi * x 0 / (1 / 2)) • quatI) * φ x *
          NormedSpace.exp (-((s : ℝ) * Real.pi * x 1 / (1 / 2)) • quatJ)) =
      fun x ↦ NormedSpace.exp (-(2 * Real.pi * x 0 * (r : ℝ)) • quatI) * φ x *
        NormedSpace.exp (-(2 * Real.pi * x 1 * (s : ℝ)) • quatJ) from funext fun x ↦ by
      rw [show -((r : ℝ) * Real.pi * x 0 / (1 / 2)) = -(2 * Real.pi * x 0 * (r : ℝ)) by ring,
        show -((s : ℝ) * Real.pi * x 1 / (1 / 2)) = -(2 * Real.pi * x 1 * (s : ℝ)) by ring]]
  refine (integral_unitCube_eq_integral_boxSet_half fun x k ↦ ?_).symm
  have hI : NormedSpace.exp (-(2 * Real.pi * (x + intShift k) 0 * (r : ℝ)) • quatI) =
      NormedSpace.exp (-(2 * Real.pi * x 0 * (r : ℝ)) • quatI) := by
    rw [PiLp.add_apply, intShift_apply_zero,
      show -(2 * Real.pi * (x 0 + (k.1 : ℝ)) * (r : ℝ)) =
        -(2 * Real.pi * x 0 * (r : ℝ)) + ((-k.1 * r : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
      exp_smul_quatI, exp_smul_quatI, Real.cos_periodic.int_mul, Real.sin_periodic.int_mul]
  have hJ : NormedSpace.exp (-(2 * Real.pi * (x + intShift k) 1 * (s : ℝ)) • quatJ) =
      NormedSpace.exp (-(2 * Real.pi * x 1 * (s : ℝ)) • quatJ) := by
    rw [PiLp.add_apply, intShift_apply_one,
      show -(2 * Real.pi * (x 1 + (k.2 : ℝ)) * (s : ℝ)) =
        -(2 * Real.pi * x 1 * (s : ℝ)) + ((-k.2 * s : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
      exp_smul_quatJ, exp_smul_quatJ, Real.cos_periodic.int_mul, Real.sin_periodic.int_mul]
  rw [hI, hJ, hper x k]

end Quaternion

namespace MeasureTheory

/-- **Uniqueness of multivariate Fourier coefficients on `UnitAddTorus d`**: an integrable function
all of whose `mFourierCoeff` vanish is zero almost everywhere. -/
theorem Integrable.ae_eq_zero_of_forall_mFourierCoeff_eq_zero {d : Type*} [Fintype d]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : UnitAddTorus d → E} (hf : Integrable f volume)
    (h : ∀ n : d → ℤ, UnitAddTorus.mFourierCoeff f n = 0) : f =ᵐ[volume] 0 := by
  have hint (φ : C(UnitAddTorus d, ℂ)) : Integrable (fun t ↦ φ t • f t) volume :=
    hf.bdd_smul ‖φ‖ φ.continuous.aestronglyMeasurable (ae_of_all _ φ.norm_coe_le_norm)
  let L : C(UnitAddTorus d, ℂ) →ₗ[ℂ] E :=
    { toFun := fun φ ↦ ∫ t, φ t • f t
      map_add' := fun φ ψ ↦ by
        simp only [ContinuousMap.add_apply, add_smul]; exact integral_add (hint φ) (hint ψ)
      map_smul' := fun c φ ↦ by
        simp only [ContinuousMap.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply]
        exact MeasureTheory.integral_smul c _ }
  let Lc := L.mkContinuous (∫ t, ‖f t‖) fun φ ↦ by
    refine (norm_integral_le_of_norm_le (hf.norm.const_mul ‖φ‖) (ae_of_all _ fun t ↦ ?_)).trans_eq
      (by rw [integral_const_mul, mul_comm])
    rw [norm_smul]; exact mul_le_mul_of_nonneg_right (φ.norm_coe_le_norm t) (norm_nonneg _)
  have hLc (φ : C(UnitAddTorus d, ℂ)) : Lc φ = ∫ t, φ t • f t := rfl
  have hspan : Submodule.span ℂ (range (UnitAddTorus.mFourier (d := d))) ≤
      LinearMap.ker (Lc : _ →ₗ[ℂ] E) :=
    Submodule.span_le.2 <| range_subset_iff.2 fun n ↦ LinearMap.mem_ker.2 <| by
      have hn := h (-n)
      rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, neg_neg] at hn
      simpa [hLc] using hn
  have htop := Submodule.topologicalClosure_minimal _ hspan Lc.isClosed_ker
  rw [UnitAddTorus.span_mFourier_closure_eq_top, top_le_iff] at htop
  refine hf.ae_eq_zero_of_forall_integral_smul_eq_zero fun ψ ↦ ?_
  let φ : C(UnitAddTorus d, ℂ) := ⟨fun t ↦ (ψ t : ℂ), Complex.continuous_ofReal.comp ψ.continuous⟩
  have h0 : Lc φ = 0 := LinearMap.mem_ker.1 (htop ▸ Submodule.mem_top)
  rw [hLc] at h0; simpa [φ, Complex.coe_smul] using h0

end MeasureTheory

namespace Quaternion

private noncomputable def liftUnitCubeToTorus (g : EuclideanSpace ℝ (Fin 2) → ℂ) :
    UnitAddTorus (Fin 2) → ℂ :=
  fun z ↦ g (WithLp.toLp 2 (UnitAddTorus.measurableEquivPiIoc (0 : Fin 2 → ℝ) z).1)

private lemma ae_Ioc_eq_Ico_finTwo :
    {y : Fin 2 → ℝ | ∀ i, y i ∈ Set.Ioc (0 : ℝ) (0 + 1)} =ᵐ[volume]
      {y : Fin 2 → ℝ | ∀ i, y i ∈ Set.Ico (0 : ℝ) 1} := by
  have h1 := Measure.univ_pi_Ioc_ae_eq_Icc (μ := fun _ : Fin 2 ↦ (volume : Measure ℝ))
    (f := 0) (g := 1)
  have h2 := Measure.univ_pi_Ico_ae_eq_Icc (μ := fun _ : Fin 2 ↦ (volume : Measure ℝ))
    (f := 0) (g := 1)
  simpa [Set.pi, ← volume_pi] using h1.trans h2.symm

private lemma integrable_liftUnitCubeToTorus {g : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hg : IntegrableOn g unitCube volume) : Integrable (liftUnitCubeToTorus g) volume := by
  let I : Set (Fin 2 → ℝ) := {y | ∀ i, y i ∈ Set.Ioc (0 : ℝ) (0 + 1)}
  have hpre : (WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) ⁻¹' unitCube =
      {y : Fin 2 → ℝ | ∀ i, y i ∈ Set.Ico (0 : ℝ) 1} := by ext y; simp [mem_unitCube_iff]
  have hg_pi : IntegrableOn (g ∘ WithLp.toLp 2)
      {y : Fin 2 → ℝ | ∀ i, y i ∈ Set.Ico (0 : ℝ) 1} volume := by
    rw [← hpre, (PiLp.volume_preserving_toLp (Fin 2)).integrableOn_comp_preimage
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurableEmbedding]; exact hg
  have hsub := (integrableOn_iff_comap_subtypeVal
    (MeasurableSet.univ_pi' fun _ ↦ measurableSet_Ioc)).mp
    (hg_pi.congr_set_ae ae_Ioc_eq_Ico_finTwo)
  rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
  exact (UnitAddTorus.measurePreserving_equivPiIoc (0 : Fin 2 → ℝ)).integrable_comp_of_integrable
    hsub

private lemma liftUnitCubeToTorus_coe_eq {g : EuclideanSpace ℝ (Fin 2) → ℂ}
    {y : Fin 2 → ℝ} (hy : ∀ i, y i ∈ Set.Ioc (0 : ℝ) (0 + 1)) :
    liftUnitCubeToTorus g (fun i ↦ (y i : UnitAddCircle)) = g (WithLp.toLp 2 y) := by
  dsimp only [liftUnitCubeToTorus]; congr 1; apply congrArg (WithLp.toLp 2); ext i
  exact congrArg Subtype.val (AddCircle.equivIoc_coe_eq (hy i))

private lemma ae_zero_unitCube_of_liftUnitCubeToTorus_ae_zero {g : EuclideanSpace ℝ (Fin 2) → ℂ}
    (h0 : liftUnitCubeToTorus g =ᵐ[volume] 0) : ∀ᵐ x ∂volume.restrict unitCube, g x = 0 := by
  let I : Set (Fin 2 → ℝ) := {y | ∀ i, y i ∈ Set.Ioc (0 : ℝ) (0 + 1)}
  have hI_meas : MeasurableSet I := MeasurableSet.univ_pi' fun _ ↦ measurableSet_Ioc
  have h0' : liftUnitCubeToTorus g =ᵐ[Measure.pi fun _ : Fin 2 ↦ AddCircle.haarAddCircle] 0 := by
    rwa [← TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
  have hcomap : ∀ᵐ (y : {y : Fin 2 → ℝ // ∀ i, y i ∈ Set.Ioc (0 : ℝ) (0 + 1)})
      ∂Measure.comap Subtype.val volume,
      liftUnitCubeToTorus g (fun i ↦ (y.1 i : UnitAddCircle)) = 0 :=
    (UnitAddTorus.measurePreserving_equivPiIoc
      (0 : Fin 2 → ℝ)).symm.quasiMeasurePreserving.ae_eq_comp h0'
  have hioc : ∀ᵐ y ∂volume.restrict I,
      liftUnitCubeToTorus g (fun i ↦ (y i : UnitAddCircle)) = 0 :=
    (ae_restrict_iff_subtype hI_meas).mpr hcomap
  have hpi_ioc : (fun y : Fin 2 → ℝ ↦ g (WithLp.toLp 2 y)) =ᵐ[volume.restrict I] 0 := by
    filter_upwards [hioc, ae_restrict_mem hI_meas] with y hy hyI
    rwa [← liftUnitCubeToTorus_coe_eq (g := g) hyI]
  have hpi_ico : (fun y : Fin 2 → ℝ ↦ g (WithLp.toLp 2 y)) =ᵐ[
      volume.restrict {y : Fin 2 → ℝ | ∀ i, y i ∈ Set.Ico (0 : ℝ) 1}] 0 := by
    rwa [← Measure.restrict_congr_set ae_Ioc_eq_Ico_finTwo]
  have hpre : (WithLp.ofLp : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) ⁻¹'
      {y : Fin 2 → ℝ | ∀ i, y i ∈ Set.Ico (0 : ℝ) 1} = unitCube := by ext x; simp [mem_unitCube_iff]
  have hsymm : MeasurePreserving (WithLp.ofLp : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ)
      (volume.restrict unitCube)
      (volume.restrict {y : Fin 2 → ℝ | ∀ i, y i ∈ Set.Ico (0 : ℝ) 1}) := by
    have hinv := (PiLp.volume_preserving_ofLp (Fin 2)).restrict_preimage_emb
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.measurableEmbedding
      {y : Fin 2 → ℝ | ∀ i, y i ∈ Set.Ico (0 : ℝ) 1}
    rwa [hpre] at hinv
  exact hsymm.quasiMeasurePreserving.ae_eq_comp hpi_ico

private lemma mFourierCoeff_liftUnitCubeToTorus_eq_zero {φ : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hφ : IntegrableOn φ unitCube volume) (S : ℍ →L[ℝ] ℂ) (sgn : ℤ) (hsgn : sgn * sgn = 1)
    (hS : ∀ (a b : ℝ) (q : ℍ),
      S (NormedSpace.exp (a • quatI) * q * NormedSpace.exp (b • quatJ)) =
        Complex.exp (((a + (sgn : ℝ) * b : ℝ) : ℂ) * Complex.I) * S q)
    (hcoeff : ∀ k : ℤ × ℤ, ∫ x in unitCube,
      NormedSpace.exp (-(2 * Real.pi * x 0 * (k.1 : ℝ)) • quatI) * φ x *
        NormedSpace.exp (-(2 * Real.pi * x 1 * (k.2 : ℝ)) • quatJ) = 0)
    (n : Fin 2 → ℤ) :
    UnitAddTorus.mFourierCoeff (liftUnitCubeToTorus (fun x ↦ S (φ x))) n = 0 := by
  rw [UnitAddTorus.mFourierCoeff_eq_integral _ n (0 : Fin 2 → ℝ)]; simp only [Pi.zero_apply]
  have hsplit := congrArg S (hcoeff (n 0, sgn * n 1)); rw [map_zero] at hsplit
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      NormedSpace.exp (-(2 * Real.pi * x 0 * (n 0 : ℝ)) • quatI) * φ x *
        NormedSpace.exp (-(2 * Real.pi * x 1 * ((sgn * n 1 : ℤ) : ℝ)) • quatJ))
      (volume.restrict unitCube) := by
    rw [show (fun x : EuclideanSpace ℝ (Fin 2) ↦
          NormedSpace.exp (-(2 * Real.pi * x 0 * (n 0 : ℝ)) • quatI) * φ x *
            NormedSpace.exp (-(2 * Real.pi * x 1 * ((sgn * n 1 : ℤ) : ℝ)) • quatJ)) =
        fun x ↦ NormedSpace.exp ((-(2 * Real.pi * (n 0 : ℝ)) * x 0) • quatI) * φ x *
          NormedSpace.exp ((-(2 * Real.pi * ((sgn * n 1 : ℤ) : ℝ)) * x 1) • quatJ) from
      funext fun x ↦ by
        rw [show -(2 * Real.pi * x 0 * (n 0 : ℝ)) = -(2 * Real.pi * (n 0 : ℝ)) * x 0 by ring,
          show -(2 * Real.pi * x 1 * ((sgn * n 1 : ℤ) : ℝ)) =
            -(2 * Real.pi * ((sgn * n 1 : ℤ) : ℝ)) * x 1 by ring]]
    exact integrable_exp_mul_exp (-(2 * Real.pi * (n 0 : ℝ)))
      (-(2 * Real.pi * ((sgn * n 1 : ℤ) : ℝ))) hφ
  rw [← S.integral_comp_comm hint] at hsplit
  have hsgn_real : (sgn : ℝ) * (sgn : ℝ) = 1 := by exact_mod_cast hsgn
  have hphase : (fun x : EuclideanSpace ℝ (Fin 2) ↦
        S (NormedSpace.exp (-(2 * Real.pi * x 0 * (n 0 : ℝ)) • quatI) * φ x *
          NormedSpace.exp (-(2 * Real.pi * x 1 * ((sgn * n 1 : ℤ) : ℝ)) • quatJ))) =
      fun x : EuclideanSpace ℝ (Fin 2) ↦
        UnitAddTorus.mFourier (-n) (fun i ↦ (x i : UnitAddCircle)) * S (φ x) := by
    funext x; rw [hS, TauCeti.UnitAddTorus.mFourier_coe_apply, Fin.sum_univ_two]
    simp only [Pi.neg_apply, Int.cast_neg, Int.cast_mul]
    have hreal : -(2 * Real.pi * x 0 * (n 0 : ℝ)) +
        (sgn : ℝ) * -(2 * Real.pi * x 1 * ((sgn : ℝ) * (n 1 : ℝ))) =
        2 * Real.pi * ((-(n 0 : ℝ)) * x 0 + (-(n 1 : ℝ)) * x 1) := by
      calc -(2 * Real.pi * x 0 * (n 0 : ℝ)) +
            (sgn : ℝ) * -(2 * Real.pi * x 1 * ((sgn : ℝ) * (n 1 : ℝ)))
          = 2 * Real.pi * (-(n 0 : ℝ) * x 0 + -((sgn : ℝ) * (sgn : ℝ) * (n 1 : ℝ)) * x 1) := by
            ring
        _ = 2 * Real.pi * ((-(n 0 : ℝ)) * x 0 + (-(n 1 : ℝ)) * x 1) := by rw [hsgn_real, one_mul]
    rw [show (((-(2 * Real.pi * x 0 * (n 0 : ℝ)) +
          (sgn : ℝ) * -(2 * Real.pi * x 1 * ((sgn : ℝ) * (n 1 : ℝ)))) : ℝ) : ℂ) * Complex.I =
        2 * (Real.pi : ℂ) * Complex.I *
          ((-(n 0 : ℂ)) * (x 0 : ℂ) + (-(n 1 : ℂ)) * (x 1 : ℂ)) by rw [hreal]; push_cast; ring]
  have hpre : (WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) ⁻¹' unitCube =
      {y : Fin 2 → ℝ | ∀ i, y i ∈ Set.Ico (0 : ℝ) 1} := by ext y; simp [mem_unitCube_iff]
  have hpi : (∫ x in unitCube,
        UnitAddTorus.mFourier (-n) (fun i ↦ (x i : UnitAddCircle)) * S (φ x)) =
      ∫ y in {y : Fin 2 → ℝ | ∀ i, y i ∈ Set.Ico (0 : ℝ) 1},
        UnitAddTorus.mFourier (-n) (fun i ↦ (y i : UnitAddCircle)) * S (φ (WithLp.toLp 2 y)) := by
    rw [← hpre, (PiLp.volume_preserving_toLp (Fin 2)).setIntegral_preimage_emb
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurableEmbedding
      (fun x ↦ UnitAddTorus.mFourier (-n) (fun i ↦ (x i : UnitAddCircle)) * S (φ x)) unitCube]
  have hioc : (∫ y in {y : Fin 2 → ℝ | ∀ i, y i ∈ Set.Ico (0 : ℝ) 1},
        UnitAddTorus.mFourier (-n) (fun i ↦ (y i : UnitAddCircle)) * S (φ (WithLp.toLp 2 y))) =
      ∫ y in {y : Fin 2 → ℝ | ∀ i, y i ∈ Set.Ioc (0 : ℝ) (0 + 1)},
        UnitAddTorus.mFourier (-n) (fun i ↦ (y i : UnitAddCircle)) •
          liftUnitCubeToTorus (fun x ↦ S (φ x)) (fun i ↦ (y i : UnitAddCircle)) := by
    rw [setIntegral_congr_set ae_Ioc_eq_Ico_finTwo.symm]
    exact setIntegral_congr_fun (MeasurableSet.univ_pi' fun _ ↦ measurableSet_Ioc) fun y hy ↦ by
      rw [smul_eq_mul, liftUnitCubeToTorus_coe_eq (by simpa using hy)]
  rwa [hphase, hpi, hioc] at hsplit

/-- **`L¹` Fourier coefficient uniqueness on `unitCube`**: if `φ ∈ L¹(unitCube, ℍ)` has all
two-sided quaternionic Fourier coefficients vanishing on `unitCube`, then `φ = 0` a.e. on
`unitCube`. -/
theorem ae_eq_zero_unitCube_of_forall_qftCoeff_eq_zero {φ : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hφ : IntegrableOn φ unitCube volume)
    (hcoeff : ∀ k : ℤ × ℤ, ∫ x in unitCube,
      NormedSpace.exp (-(2 * Real.pi * x 0 * (k.1 : ℝ)) • quatI) * φ x *
        NormedSpace.exp (-(2 * Real.pi * x 1 * (k.2 : ℝ)) • quatJ) = 0) :
    ∀ᵐ x ∂volume.restrict unitCube, φ x = 0 := by
  let gP : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ splitPlusCLM (φ x)
  let gM : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ splitMinusCLM (φ x)
  have hGP_coeff (n : Fin 2 → ℤ) : UnitAddTorus.mFourierCoeff (liftUnitCubeToTorus gP) n = 0 :=
    mFourierCoeff_liftUnitCubeToTorus_eq_zero hφ splitPlusCLM (-1) (by norm_num)
      (fun a b q ↦ by rw [splitPlusCLM_exp_mul_exp]; congr 2; push_cast; ring) hcoeff n
  have hGM_coeff (n : Fin 2 → ℤ) : UnitAddTorus.mFourierCoeff (liftUnitCubeToTorus gM) n = 0 :=
    mFourierCoeff_liftUnitCubeToTorus_eq_zero hφ splitMinusCLM 1 (by norm_num)
      (fun a b q ↦ by rw [splitMinusCLM_exp_mul_exp]; congr 2; push_cast; ring) hcoeff n
  have hP_zero := ae_zero_unitCube_of_liftUnitCubeToTorus_ae_zero
    ((integrable_liftUnitCubeToTorus
      (splitPlusCLM.integrable_comp hφ)).ae_eq_zero_of_forall_mFourierCoeff_eq_zero hGP_coeff)
  have hM_zero := ae_zero_unitCube_of_liftUnitCubeToTorus_ae_zero
    ((integrable_liftUnitCubeToTorus
      (splitMinusCLM.integrable_comp hφ)).ae_eq_zero_of_forall_mFourierCoeff_eq_zero hGM_coeff)
  filter_upwards [hP_zero, hM_zero] with x hxP hxM
  rw [eq_splitPlus_mul_basisPlus_add_splitMinus_mul_basisMinus (φ x),
    hxP, hxM, coeComplex_zero, zero_mul, zero_add, zero_mul]

end Quaternion

/-! ### 4. Measure-Finiteness & Lattice Hitting Lemmas -/

namespace MeasureTheory

/-- If `g : α → ℝ≥0∞` is `AEMeasurable` on `μ.restrict A` and `∫⁻ x in A, g x ∂μ < ⊤`, then
`{x ∈ A | g x = ⊤}` has measure zero. -/
theorem measure_eq_top_set_eq_zero_of_lintegral_lt_top {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {A : Set α} {g : α → ℝ≥0∞} (hg_meas : AEMeasurable g (μ.restrict A))
    (hg : ∫⁻ x in A, g x ∂μ < ⊤) : μ {x ∈ A | g x = ⊤} = 0 :=
  measure_eq_top_of_setLIntegral_ne_top hg_meas hg.ne

end MeasureTheory

namespace Quaternion

private lemma aemeasurable_indicator_one_of_nullMeasurable {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS_null : NullMeasurableSet S volume) :
    AEMeasurable (S.indicator fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ≥0∞)) volume := by
  have hind : (S.indicator fun _ ↦ (1 : ℝ≥0∞)) =ᵐ[volume]
      (toMeasurable volume S).indicator fun _ ↦ (1 : ℝ≥0∞) := by
    filter_upwards [(NullMeasurableSet.toMeasurable_ae_eq hS_null).symm] with x hx
    by_cases hxS : x ∈ S <;> simp [hxS, show x ∈ toMeasurable volume S ↔ x ∈ S from by rw [← hx]]
  exact ((measurable_const.indicator
    (measurableSet_toMeasurable volume S)).aemeasurable).congr hind.symm

/-- If `S ⊆ EuclideanSpace ℝ (Fin 2)` is null-measurable with finite volume, then for a.e.
`x ∈ unitCube`, only finitely many integer translates `x + intShift k` lie in `S`. -/
theorem ae_finite_lattice_hits_of_measure_lt_top {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS_null : NullMeasurableSet S volume) (hS : volume S < ⊤) :
    ∀ᵐ x ∂volume.restrict unitCube, {k : ℤ × ℤ | x + intShift k ∈ S}.Finite := by
  let g : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ :=
    fun x ↦ ∑' k : ℤ × ℤ, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x + intShift k)
  have hind_meas := aemeasurable_indicator_one_of_nullMeasurable hS_null
  have hg_meas : AEMeasurable g (volume.restrict unitCube) := AEMeasurable.tsum fun k ↦
    (hind_meas.comp_quasiMeasurePreserving
      (measurePreserving_add_right volume (intShift k)).quasiMeasurePreserving).restrict
  have hg_lt : ∫⁻ x in unitCube, g x < ⊤ := by
    change ∫⁻ x in unitCube, ∑' k : ℤ × ℤ, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x + intShift k) < ⊤
    rw [lintegral_tsum_shift_unitCube hind_meas, lintegral_indicator₀ hS_null, setLIntegral_one]
    exact hS
  have hzero := MeasureTheory.measure_eq_top_set_eq_zero_of_lintegral_lt_top hg_meas hg_lt
  have hnull : volume {x | ¬(x ∈ unitCube → g x < ⊤)} = 0 := by
    convert hzero using 2; ext x; simp [not_lt, top_le_iff, and_assoc]
  refine (ae_restrict_iff' measurableSet_unitCube |>.mpr (ae_iff.mpr hnull)).mono fun x hx ↦ ?_
  by_contra hinf
  have hinf' : {k : ℤ × ℤ | x + intShift k ∈ S}.Infinite := hinf
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hx.ne
  obtain ⟨F, hF_sub, hF_card⟩ := hinf'.exists_subset_card_eq N
  have hF_eq : ∑ k ∈ F, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x + intShift k) = (N : ℝ≥0∞) := by
    calc ∑ k ∈ F, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x + intShift k)
        = ∑ _k ∈ F, (1 : ℝ≥0∞) := Finset.sum_congr rfl fun k hk ↦ by
          have hkS : x + intShift k ∈ S := hF_sub hk; simp [Set.indicator_of_mem hkS]
      _ = (N : ℝ≥0∞) := by simp [hF_card]
  exact (hN.trans_le (hF_eq ▸ sum_le_tsum F)).false

/-- Measure bound on the set of points in `unitCube` whose `ℤ × ℤ`-orbit hits `S`. -/
theorem measure_lattice_hits_le_measure {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS_null : NullMeasurableSet S volume) :
    volume {x ∈ unitCube | ∃ k : ℤ × ℤ, x + intShift k ∈ S} ≤ volume S := by
  let H : Set (EuclideanSpace ℝ (Fin 2)) := {x ∈ unitCube | ∃ k : ℤ × ℤ, x + intShift k ∈ S}
  have hH_null : NullMeasurableSet H volume := by
    rw [show H = unitCube ∩ ⋃ k : ℤ × ℤ, (fun x ↦ x + intShift k) ⁻¹' S by ext x; simp [H]]
    exact measurableSet_unitCube.nullMeasurableSet.inter (.iUnion fun k ↦
      hS_null.preimage (measurePreserving_add_right volume (intShift k)).quasiMeasurePreserving)
  have hHu : H ∩ unitCube = H := inter_eq_left.mpr fun _ hx ↦ hx.1
  calc volume H = ∫⁻ x in unitCube, H.indicator (fun _ ↦ (1 : ℝ≥0∞)) x := by
        rw [lintegral_indicator₀ (hH_null.mono Measure.restrict_le_self), setLIntegral_one,
          Measure.restrict_apply₀ (hH_null.mono Measure.restrict_le_self), hHu]
    _ ≤ ∫⁻ x in unitCube, ∑' k : ℤ × ℤ, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x + intShift k) := by
        refine lintegral_mono fun x ↦ ?_
        by_cases hx : x ∈ H
        · have hx' : x ∈ H := hx; obtain ⟨_, k, hk⟩ := hx
          rw [Set.indicator_of_mem hx']
          conv_lhs => rw [show (1 : ℝ≥0∞) = S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x + intShift k) by
            simp [hk]]
          exact le_tsum (fun m ↦ S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x + intShift m)) k
        · simp [hx]
    _ = volume S := by
        rw [lintegral_tsum_shift_unitCube (aemeasurable_indicator_one_of_nullMeasurable hS_null),
          lintegral_indicator₀ hS_null, setLIntegral_one]

/-- If `S ⊆ EuclideanSpace ℝ (Fin 2)` is null-measurable with `volume S < 1`, then the set of points
in `unitCube` avoiding all lattice translates of `S` has strictly positive (nonzero) measure. -/
theorem measure_zero_lattice_hits_ne_zero_of_measure_lt_one {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS_null : NullMeasurableSet S volume) (hS : volume S < 1) :
    volume {x ∈ unitCube | ∀ k : ℤ × ℤ, x + intShift k ∉ S} ≠ 0 := by
  let Z : Set (EuclideanSpace ℝ (Fin 2)) := {x ∈ unitCube | ∀ k : ℤ × ℤ, x + intShift k ∉ S}
  let H : Set (EuclideanSpace ℝ (Fin 2)) := {x ∈ unitCube | ∃ k : ℤ × ℤ, x + intShift k ∈ S}
  have hcov : unitCube ⊆ Z ∪ H := fun x hx ↦ by
    by_cases hex : ∃ k : ℤ × ℤ, x + intShift k ∈ S
    · exact Or.inr ⟨hx, hex⟩
    · exact Or.inl ⟨hx, by simpa using hex⟩
  intro hZ
  have hle : (1 : ℝ≥0∞) ≤ volume S := calc
    (1 : ℝ≥0∞) = volume unitCube := volume_unitCube.symm
    _ ≤ volume (Z ∪ H) := measure_mono hcov
    _ ≤ volume Z + volume H := measure_union_le Z H
    _ = volume H := by rw [hZ, zero_add]
    _ ≤ volume S := measure_lattice_hits_le_measure hS_null
  exact (hS.trans_le hle).false

/-! ### Concrete Normalization, Modulation, and Periodicity Witnesses -/

/-- Exact evaluation of `qftBoxCoeff` on the constant function `1` for `0 < L`. -/
theorem qftBoxCoeff_const_one {L : ℝ} (hL : 0 < L) (r s : ℤ) :
    qftBoxCoeff L (fun _ ↦ (1 : ℍ)) r s = if r = 0 ∧ s = 0 then 1 else 0 := by
  simpa [Prod.ext_iff] using qftBoxCoeff_mode hL 0 0 (1 : ℍ) r s

/-- Contrast witness at `L = 1`: `qftBoxCoeff 1 (fun _ ↦ 1) 0 0 = 1`, whereas `(4 * L)⁻¹ ^ 2` gives
`1 / 4 ≠ 1`. -/
theorem qftBoxCoeff_one_zero_zero_ne_wrong_norm :
    qftBoxCoeff 1 (fun _ ↦ (1 : ℍ)) 0 0 ≠
      ((4 * (1 : ℝ))⁻¹ ^ 2 : ℝ) • ∫ _ in boxSet 1, (1 : ℍ) := by
  rw [qftBoxCoeff_const_one zero_lt_one 0 0]
  simp only [and_self, ↓reduceIte, setIntegral_const, Measure.real_def,
    volume_boxSet zero_le_one, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 4 * 1 ^ 2)]
  norm_num [Quaternion.ext_iff]

/-- Concrete modulation witness on the self-dual Gaussian `g x = exp (-π ‖x‖²)`. -/
theorem twoSidedQFT_modulate_gaussian (a ω : EuclideanSpace ℝ (Fin 2)) :
    twoSidedQFT (fun t : EuclideanSpace ℝ (Fin 2) ↦
      NormedSpace.exp (-(2 * Real.pi * a 0 * t 0) • quatI) *
        (Real.exp (-Real.pi * ‖t‖ ^ 2) : ℍ) *
        NormedSpace.exp (-(2 * Real.pi * a 1 * t 1) • quatJ)) ω =
      (Real.exp (-Real.pi * ‖ω + a‖ ^ 2) : ℍ) := by
  rw [twoSidedQFT_modulate, twoSidedQFT_gaussian]

/-- At frequency `0` and modulation `a = (1, 0)`, the modulated Gaussian QFT evaluates to
`exp (-π) ≠ 1`. -/
theorem twoSidedQFT_modulate_gaussian_at_zero_ne :
    twoSidedQFT (fun t : EuclideanSpace ℝ (Fin 2) ↦
      NormedSpace.exp (-(2 * Real.pi * (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) 0 *
        t 0) • quatI) * (Real.exp (-Real.pi * ‖t‖ ^ 2) : ℍ) *
        NormedSpace.exp (-(2 * Real.pi * (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) 1 *
          t 1) • quatJ)) 0 ≠ 1 := by
  rw [twoSidedQFT_modulate_gaussian, zero_add,
    show ‖(WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num, mul_one]
  intro h; have hre := congrArg QuaternionAlgebra.re h
  simp only [re_coe, re_one, Real.exp_eq_one_iff, neg_eq_zero] at hre
  exact Real.pi_ne_zero hre

/-- Concrete non-commutative trigonometric mode witness at `(1, -2)` with coefficient `quatJ`. -/
theorem isCoordPeriodicBox_mode_witness {L : ℝ} (hL : 0 < L) :
    let f : EuclideanSpace ℝ (Fin 2) → ℍ := fun x ↦
      NormedSpace.exp (((1 : ℝ) * Real.pi * x 0 / L) • quatI) * quatJ *
        NormedSpace.exp (((-2 : ℝ) * Real.pi * x 1 / L) • quatJ)
    IsCoordPeriodicBox L f ∧ qftBoxCoeff L f 1 (-2) = quatJ ∧ qftBoxCoeff L f 0 0 = 0 :=
  ⟨by simpa using isCoordPeriodicBox_exp_mul_exp hL.ne' 1 (-2) quatJ,
   by simpa using qftBoxCoeff_mode hL 1 (-2) quatJ 1 (-2),
   by simpa using qftBoxCoeff_mode hL 1 (-2) quatJ 0 0⟩

end Quaternion
