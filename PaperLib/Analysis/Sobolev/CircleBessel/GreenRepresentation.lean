module

public import PaperLib.Analysis.Sobolev.CircleBessel.HelmholtzKernel
public import PaperLib.Analysis.Sobolev.CircleBessel.Operators

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Uniqueness

/-!
# Green Representation and Variational Energy for Circle Bessel-Potential Spaces

This module connects the spectral Bessel-potential Sobolev spaces `BesselSobolev` and
`RealBesselSobolev` (`Operators.lean`) with the periodic Helmholtz Green kernel
`helmholtzGreenKernel` and convolution `helmholtzGreenConv` (`HelmholtzKernel.lean`).

## Main declarations

* `PaperLib.AddCircle.helmholtzGreenConvℂ`: physical-measure convolution `(G_T * q)(x)` for complex
  `q : AddCircle T → ℂ`, with `L¹` continuity and Fourier-multiplier identity.
* `PaperLib.AddCircle.BesselSobolev.toContinuousMap_helmholtzResolvent_eq_conv`,
  `PaperLib.AddCircle.RealBesselSobolev.toContinuousMap_helmholtzResolvent_eq_conv`: exact
  pointwise Green representation `(R_T u)(x) = (G_T * toLpₗᵢ u)(x)` for `u ∈ H⁰`.
* `PaperLib.AddCircle.helmholtzGreenConv_pos_bounds`: sharp two-sided integral positivity
  comparison `(2 sinh(T / 2))⁻¹ ∫ q ≤ (G_T * q)(x) ≤ cosh(T / 2) / (2 sinh(T / 2)) ∫ q` for
  `q ≥ 0` a.e.
* `PaperLib.AddCircle.RealBesselSobolev.integral_helmholtzGreenConv_mul_eq_inner`,
  `PaperLib.AddCircle.RealBesselSobolev.integral_mul_helmholtzGreenConv_eq_norm_sq_neg_one`:
  self-adjointness and `H⁻¹` variational energy identity
  `∫ (G_T * q₁) q₂ = ∫ q₁ (G_T * q₂) = ⟪R_T q₁, R_T q₂⟫_{H¹} = ⟪q₁, q₂⟫_{H⁻¹}`.
* `PaperLib.AddCircle.helmholtzGreenConv_le_norm`,
  `PaperLib.AddCircle.helmholtzGreenConvℂ_le_norm`: `L∞ → C⁰` maximum principle for `G_T * q`.
-/

public section

noncomputable section

open AddCircle MeasureTheory Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate Real

namespace PaperLib.AddCircle

/-! ### Complex Green convolution and pointwise resolvent representation -/

/-- Physical-measure Helmholtz Green convolution `(G_T * q)(x) = ∫ y, G_T(x - y) * q y`
for a complex-valued function `q : AddCircle T → ℂ`. -/
def helmholtzGreenConvℂ (T : ℝ) [Fact (0 < T)] (q : AddCircle T → ℂ) (x : AddCircle T) : ℂ :=
  ∫ y : AddCircle T, (helmholtzGreenKernel T (x - y) : ℂ) * q y

variable {T : ℝ} [hT : Fact (0 < T)]

theorem helmholtzGreenConvℂ_def (q : AddCircle T → ℂ) (x : AddCircle T) :
    helmholtzGreenConvℂ T q x = ∫ y : AddCircle T, (helmholtzGreenKernel T (x - y) : ℂ) * q y :=
  by rfl

theorem ofReal_helmholtzGreenConv (q : AddCircle T → ℝ) (x : AddCircle T) :
    (helmholtzGreenConv T q x : ℂ) = helmholtzGreenConvℂ T (fun y ↦ (q y : ℂ)) x := by
  rw [helmholtzGreenConv_def, helmholtzGreenConvℂ_def]
  have h1 : (∫ y : AddCircle T, ((helmholtzGreenKernel T (x - y) * q y : ℝ) : ℂ)) =
      (((∫ y : AddCircle T, helmholtzGreenKernel T (x - y) * q y) : ℝ) : ℂ) := integral_ofReal
  rw [← h1]
  congr 1 with y
  push_cast; rfl

theorem helmholtzGreenConvℂ_congr_ae {q₁ q₂ : AddCircle T → ℂ} (h : q₁ =ᵐ[volume] q₂)
    (x : AddCircle T) :
    helmholtzGreenConvℂ T q₁ x = helmholtzGreenConvℂ T q₂ x := by
  refine integral_congr_ae ?_
  filter_upwards [h] with y hy
  rw [hy]

theorem integrable_helmholtzGreenKernel_mul_complex {q : AddCircle T → ℂ} (hq : Integrable q volume)
    (x : AddCircle T) :
    Integrable (fun y : AddCircle T ↦ (helmholtzGreenKernel T (x - y) : ℂ) * q y) volume := by
  refine Integrable.bdd_mul (c := Real.cosh (T / 2) / (2 * Real.sinh (T / 2))) hq ?_ ?_
  · exact (Complex.continuous_ofReal.comp ((helmholtzGreenKernel T).continuous.comp
      (continuous_const.sub continuous_id))).aestronglyMeasurable
  · refine ae_of_all _ fun y ↦ ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (helmholtzGreenKernel_nonneg T _)]
    exact helmholtzGreenKernel_le T (x - y)

/-- Uniform `L¹ → C⁰` bound for complex Helmholtz Green convolution. -/
theorem norm_helmholtzGreenConvℂ_le {q : AddCircle T → ℂ} (hq : Integrable q volume)
    (x : AddCircle T) :
    ‖helmholtzGreenConvℂ T q x‖ ≤
      (Real.cosh (T / 2) / (2 * Real.sinh (T / 2))) * ∫ y, ‖q y‖ := by
  calc ‖helmholtzGreenConvℂ T q x‖
      ≤ ∫ y : AddCircle T, ‖(helmholtzGreenKernel T (x - y) : ℂ) * q y‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ y : AddCircle T, (Real.cosh (T / 2) / (2 * Real.sinh (T / 2))) * ‖q y‖ := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
          (hq.norm.const_mul _) (ae_of_all _ fun y ↦ ?_)
        dsimp only
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (helmholtzGreenKernel_nonneg T _)]
        exact mul_le_mul_of_nonneg_right (helmholtzGreenKernel_le T _) (norm_nonneg _)
    _ = (Real.cosh (T / 2) / (2 * Real.sinh (T / 2))) * ∫ y, ‖q y‖ := integral_const_mul _ _

/-- Continuity of `x ↦ helmholtzGreenConvℂ T q x` for every `q ∈ L¹(AddCircle T, volume; ℂ)`. -/
theorem continuous_helmholtzGreenConvℂ {q : AddCircle T → ℂ} (hq : Integrable q volume) :
    Continuous (helmholtzGreenConvℂ T q) := by
  refine continuous_iff_continuousAt.2 fun x₀ ↦ ?_
  refine continuousAt_of_dominated
    (F := fun x y ↦ (helmholtzGreenKernel T (x - y) : ℂ) * q y)
    (bound := fun y ↦ (Real.cosh (T / 2) / (2 * Real.sinh (T / 2))) * ‖q y‖)
    (Eventually.of_forall fun x ↦
      (integrable_helmholtzGreenKernel_mul_complex hq x).aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ ae_of_all _ fun y ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (helmholtzGreenKernel_nonneg T _)]
      exact mul_le_mul_of_nonneg_right (helmholtzGreenKernel_le T _) (norm_nonneg _))
    (hq.norm.const_mul _)
    (ae_of_all _ fun y ↦ ?_)
  exact ((Complex.continuous_ofReal.comp
    ((helmholtzGreenKernel T).continuous.comp (continuous_id.sub continuous_const))).mul
    continuous_const).continuousAt

/-- **Complex convolution Fourier-multiplier identity**:
`fourierCoeff (helmholtzGreenConvℂ T q) n = fourierCoeff q n / (1 + besselFreq T n ^ 2)`. -/
theorem fourierCoeff_helmholtzGreenConvℂ {q : AddCircle T → ℂ} (hq : Integrable q volume)
    (n : ℤ) :
    fourierCoeff (helmholtzGreenConvℂ T q) n =
      fourierCoeff q n / ((1 + besselFreq T n ^ 2 : ℝ) : ℂ) := by
  have hTpos : 0 < T := hT.out
  have hf_int : Integrable (Function.uncurry fun x y : AddCircle T ↦
      (fourier (-n) x * (helmholtzGreenKernel T (x - y) : ℂ)) * q y)
      (haarAddCircle.prod volume) := by
    have hconst : Integrable (fun _ : AddCircle T ↦ (1 : ℝ)) haarAddCircle := integrable_const 1
    have hprod_int : Integrable (fun p : AddCircle T × AddCircle T ↦ (1 : ℝ) * ‖q p.2‖)
        (haarAddCircle.prod volume) := hconst.mul_prod hq.norm
    have hc1 : Continuous fun p : AddCircle T × AddCircle T ↦
        fourier (-n) p.1 * (helmholtzGreenKernel T (p.1 - p.2) : ℂ) :=
      ((map_continuous (fourier (-n))).comp continuous_fst).mul
        (Complex.continuous_ofReal.comp
          ((helmholtzGreenKernel T).continuous.comp (continuous_fst.sub continuous_snd)))
    refine (hprod_int.const_mul (Real.cosh (T / 2) / (2 * Real.sinh (T / 2)))).mono' ?_ ?_
    · exact hc1.aestronglyMeasurable.mul
        (hq.aestronglyMeasurable.comp_quasiMeasurePreserving
          MeasureTheory.Measure.quasiMeasurePreserving_snd)
    · filter_upwards with ⟨x, y⟩
      dsimp only [Function.uncurry]
      rw [one_mul, norm_mul, norm_mul, fourier_apply, Circle.norm_coe, one_mul,
        Complex.norm_real, Real.norm_of_nonneg (helmholtzGreenKernel_nonneg T _)]
      exact mul_le_mul_of_nonneg_right (helmholtzGreenKernel_le T _) (norm_nonneg _)
  rw [fourierCoeff]
  have h1 : (∫ x : AddCircle T, fourier (-n) x • helmholtzGreenConvℂ T q x ∂haarAddCircle) =
      ∫ x : AddCircle T, ∫ y : AddCircle T,
        (fourier (-n) x * (helmholtzGreenKernel T (x - y) : ℂ)) * q y ∂volume ∂haarAddCircle := by
    congr 1 with x
    rw [helmholtzGreenConvℂ_def, smul_eq_mul, ← integral_const_mul]
    congr 1 with y
    ring
  rw [h1, integral_integral_swap hf_int]
  have hinner (y : AddCircle T) :
      (∫ x : AddCircle T,
          (fourier (-n) x * (helmholtzGreenKernel T (x - y) : ℂ)) * q y ∂haarAddCircle) =
        (fourierCoeff (fun z : AddCircle T ↦ (helmholtzGreenKernel T z : ℂ)) n) *
          (fourier (-n) y * q y) := by
    rw [integral_mul_const]
    have hshift :
        (∫ x : AddCircle T, fourier (-n) x * (helmholtzGreenKernel T (x - y) : ℂ)
            ∂haarAddCircle) =
          fourier (-n) y *
            ∫ z : AddCircle T, fourier (-n) z * (helmholtzGreenKernel T z : ℂ) ∂haarAddCircle := by
      have htrans := integral_add_right_eq_self (μ := haarAddCircle)
        (fun z : AddCircle T ↦ fourier (-n) z * (helmholtzGreenKernel T z : ℂ)) (-y)
      have heq : (fun x : AddCircle T ↦ fourier (-n) x * (helmholtzGreenKernel T (x - y) : ℂ)) =
          fun x ↦ fourier (-n) y *
            (fourier (-n) (x + -y) * (helmholtzGreenKernel T (x + -y) : ℂ)) := by
        funext x
        rw [← sub_eq_add_neg, ← mul_assoc]
        congr 1
        rw [← TauCeti.fourier_apply_add (-n) y (x - y), add_sub_cancel]
      rw [heq, integral_const_mul, htrans]
    rw [hshift, fourierCoeff]
    simp_rw [smul_eq_mul]
    ring
  simp_rw [hinner, integral_const_mul]
  have hG := fourierCoeff_helmholtzGreenKernel T n
  have hfour_q : (∫ y : AddCircle T, fourier (-n) y * q y ∂volume) =
      (T : ℂ) * fourierCoeff q n := by
    rw [volume_eq_smul_haarAddCircle, integral_smul_measure, ENNReal.toReal_ofReal hTpos.le,
      Complex.real_smul, fourierCoeff]
    simp_rw [smul_eq_mul]
  rw [hG, hfour_q]
  have hTne : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hTpos.ne'
  have h1w : (1 + (besselFreq T n : ℂ) ^ 2) ≠ 0 := by
    exact_mod_cast (one_add_besselFreq_sq_pos T n).ne'
  rw [besselFreq_def]
  push_cast
  field_simp [hTne, h1w]

/-- **Pointwise Green representation of the Helmholtz resolvent** (`BesselSobolev`): for every
`u ∈ BesselSobolev T 0`, the continuous representative of `helmholtzResolventₗᵢ u ∈ H²` equals
the physical-measure Green convolution `helmholtzGreenConvℂ T (toLpₗᵢ u)` on `AddCircle T`. -/
theorem BesselSobolev.toContinuousMap_helmholtzResolvent_eq_conv (u : BesselSobolev T 0)
    (x : AddCircle T) :
    BesselSobolev.toContinuousMap (by norm_num : (1 / 2 : ℝ) < 0 + 2)
        (BesselSobolev.helmholtzResolventₗᵢ u) x =
      helmholtzGreenConvℂ T (fun y ↦ BesselSobolev.toLpₗᵢ u y) x := by
  have hint : Integrable (fun y : AddCircle T ↦ BesselSobolev.toLpₗᵢ u y) volume :=
    (Lp.memLp _).integrable one_le_two
  have hcont_conv := continuous_helmholtzGreenConvℂ hint
  have hint_conv_haar : Integrable (helmholtzGreenConvℂ T fun y ↦ BesselSobolev.toLpₗᵢ u y)
      haarAddCircle :=
    hcont_conv.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hcont_res : Continuous
      (BesselSobolev.toContinuousMap (by norm_num : (1 / 2 : ℝ) < 0 + 2)
        (BesselSobolev.helmholtzResolventₗᵢ u)) :=
    (BesselSobolev.toContinuousMap (by norm_num : (1 / 2 : ℝ) < 0 + 2)
      (BesselSobolev.helmholtzResolventₗᵢ u)).continuous
  have hint_res_haar : Integrable
      (BesselSobolev.toContinuousMap (by norm_num : (1 / 2 : ℝ) < 0 + 2)
        (BesselSobolev.helmholtzResolventₗᵢ u)) haarAddCircle :=
    hcont_res.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hae : (helmholtzGreenConvℂ T (fun y ↦ BesselSobolev.toLpₗᵢ u y)) =ᵐ[haarAddCircle]
      (BesselSobolev.toContinuousMap (by norm_num : (1 / 2 : ℝ) < 0 + 2)
        (BesselSobolev.helmholtzResolventₗᵢ u)) := by
    refine hint_conv_haar.ae_eq_of_forall_fourierCoeff_eq hint_res_haar fun n ↦ ?_
    rw [fourierCoeff_helmholtzGreenConvℂ hint n, BesselSobolev.fourierCoeff_toContinuousMap,
      BesselSobolev.coeff_helmholtzResolventₗᵢ, BesselSobolev.fourierCoeff_toLpₗᵢ]
    push_cast
    rw [div_eq_inv_mul]
  exact congrFun (hcont_conv.ae_eq_iff_eq haarAddCircle hcont_res |>.1 hae).symm x

/-- **Pointwise Green representation of the Helmholtz resolvent** (`RealBesselSobolev`): for every
`u ∈ RealBesselSobolev T 0`, the continuous representative of `helmholtzResolventₗᵢ u ∈ H²` equals
`helmholtzGreenConv T (toLpₗᵢ u)` everywhere on `AddCircle T`. -/
theorem RealBesselSobolev.toContinuousMap_helmholtzResolvent_eq_conv (u : RealBesselSobolev T 0)
    (x : AddCircle T) :
    RealBesselSobolev.toContinuousMap (by norm_num : (1 / 2 : ℝ) < 0 + 2)
        (RealBesselSobolev.helmholtzResolventₗᵢ u) x =
      helmholtzGreenConv T (fun y ↦ RealBesselSobolev.toLpₗᵢ u y) x := by
  apply Complex.ofReal_injective
  rw [RealBesselSobolev.ofReal_toContinuousMap_apply,
    RealBesselSobolev.toComplex_helmholtzResolventₗᵢ,
    BesselSobolev.toContinuousMap_helmholtzResolvent_eq_conv, ofReal_helmholtzGreenConv]
  exact (helmholtzGreenConvℂ_congr_ae (RealBesselSobolev.coe_toLpₗᵢ_ae_eq u) x).symm

/-! ### Positivity comparison, self-adjointness, `H⁻¹` energy, and maximum principle -/

/-- **Two-sided positivity comparison** for `G_T * q`: if `q ∈ L¹(AddCircle T, volume; ℝ)` is `≥ 0`
almost everywhere, then
`(2 sinh(T / 2))⁻¹ ∫ q ≤ (G_T * q)(x) ≤ cosh(T / 2) / (2 sinh(T / 2)) ∫ q`. -/
theorem helmholtzGreenConv_pos_bounds {q : AddCircle T → ℝ} (hq : Integrable q volume)
    (hq_nn : ∀ᵐ y ∂(volume : Measure (AddCircle T)), 0 ≤ q y) (x : AddCircle T) :
    (1 / (2 * Real.sinh (T / 2))) * ∫ y, q y ≤ helmholtzGreenConv T q x ∧
      helmholtzGreenConv T q x ≤
        (Real.cosh (T / 2) / (2 * Real.sinh (T / 2))) * ∫ y, q y := by
  have h1 : Integrable (fun y ↦ (1 / (2 * Real.sinh (T / 2))) * q y) volume := hq.const_mul _
  have h2 := integrable_helmholtzGreenKernel_mul hq x
  have h3 : Integrable (fun y ↦ (Real.cosh (T / 2) / (2 * Real.sinh (T / 2))) * q y) volume :=
    hq.const_mul _
  refine ⟨?_, ?_⟩
  · rw [← integral_const_mul, helmholtzGreenConv_def]
    refine integral_mono_ae h1 h2 ?_
    filter_upwards [hq_nn] with y hy
    exact mul_le_mul_of_nonneg_right (one_div_two_sinh_le_helmholtzGreenKernel T _) hy
  · rw [← integral_const_mul, helmholtzGreenConv_def]
    refine integral_mono_ae h2 h3 ?_
    filter_upwards [hq_nn] with y hy
    exact mul_le_mul_of_nonneg_right (helmholtzGreenKernel_le T _) hy

/-- **Self-adjointness and `H⁻¹` pairing** of `G_T * ·` on `RealBesselSobolev T 0`:
for all `q₁ q₂ : RealBesselSobolev T 0`,
`∫ (G_T * toLp q₁) * toLp q₂ = ∫ toLp q₁ * (G_T * toLp q₂) = ⟪R_T q₁, R_T q₂⟫_{H¹} =
⟪inclusion (-1 ≤ 0) q₁, inclusion (-1 ≤ 0) q₂⟫_{H⁻¹}`. -/
theorem RealBesselSobolev.integral_helmholtzGreenConv_mul_eq_inner (q₁ q₂ : RealBesselSobolev T 0) :
    (∫ x : AddCircle T,
        helmholtzGreenConv T (fun y ↦ RealBesselSobolev.toLpₗᵢ q₁ y) x *
          RealBesselSobolev.toLpₗᵢ q₂ x) =
      inner ℝ (RealBesselSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 0 + 2)
          (RealBesselSobolev.helmholtzResolventₗᵢ q₁))
        (RealBesselSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 0 + 2)
          (RealBesselSobolev.helmholtzResolventₗᵢ q₂)) ∧
    inner ℝ (RealBesselSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 0 + 2)
          (RealBesselSobolev.helmholtzResolventₗᵢ q₁))
        (RealBesselSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 0 + 2)
          (RealBesselSobolev.helmholtzResolventₗᵢ q₂)) =
      inner ℝ (RealBesselSobolev.inclusion (by norm_num : (-1 : ℝ) ≤ 0) q₁)
        (RealBesselSobolev.inclusion (by norm_num : (-1 : ℝ) ≤ 0) q₂) ∧
    (∫ x : AddCircle T,
        helmholtzGreenConv T (fun y ↦ RealBesselSobolev.toLpₗᵢ q₁ y) x *
          RealBesselSobolev.toLpₗᵢ q₂ x) =
      ∫ x : AddCircle T,
        RealBesselSobolev.toLpₗᵢ q₁ x *
          helmholtzGreenConv T (fun y ↦ RealBesselSobolev.toLpₗᵢ q₂ y) x := by
  have hinner_lp (u₁ u₂ : RealBesselSobolev T 0) :
      ∫ x : AddCircle T,
          RealBesselSobolev.toLpₗᵢ u₁ x * RealBesselSobolev.toLpₗᵢ u₂ x =
        inner ℝ u₁ u₂ := by
    rw [← RealBesselSobolev.toLpₗᵢ.inner_map_map u₁ u₂, L2.inner_def]
    congr 1 with x
    simp [RCLike.inner_apply, mul_comm]
  have hr1 : (fun x : AddCircle T ↦
        helmholtzGreenConv T (fun y ↦ RealBesselSobolev.toLpₗᵢ q₁ y) x) =ᵐ[volume]
      RealBesselSobolev.toLpₗᵢ
        (RealBesselSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 0 + 2)
          (RealBesselSobolev.helmholtzResolventₗᵢ q₁)) := by
    filter_upwards [RealBesselSobolev.toLpₗᵢ_inclusion_ae_eq_toContinuousMap
        (by norm_num : (1 / 2 : ℝ) < 0 + 2) (RealBesselSobolev.helmholtzResolventₗᵢ q₁)]
      with x hx
    rw [hx, RealBesselSobolev.toContinuousMap_helmholtzResolvent_eq_conv]
  have hint1 : (∫ x : AddCircle T,
        helmholtzGreenConv T (fun y ↦ RealBesselSobolev.toLpₗᵢ q₁ y) x *
          RealBesselSobolev.toLpₗᵢ q₂ x) =
      inner ℝ (RealBesselSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 0 + 2)
          (RealBesselSobolev.helmholtzResolventₗᵢ q₁)) q₂ := by
    rw [← hinner_lp _ q₂]
    refine integral_congr_ae ?_
    filter_upwards [hr1] with x hx
    rw [hx]
  have h1_eq : inner ℝ (RealBesselSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 0 + 2)
          (RealBesselSobolev.helmholtzResolventₗᵢ q₁)) q₂ =
      inner ℝ (RealBesselSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 0 + 2)
          (RealBesselSobolev.helmholtzResolventₗᵢ q₁))
        (RealBesselSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 0 + 2)
          (RealBesselSobolev.helmholtzResolventₗᵢ q₂)) := by
    have hweak := (RealBesselSobolev.helmholtzResolvent_unique_weak_solution q₂).1
      (RealBesselSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 0 + 2)
        (RealBesselSobolev.helmholtzResolventₗᵢ q₁))
    have hinc_eq : RealBesselSobolev.inclusion zero_le_one
          (RealBesselSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 0 + 2)
            (RealBesselSobolev.helmholtzResolventₗᵢ q₁)) =
        RealBesselSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 0 + 2)
          (RealBesselSobolev.helmholtzResolventₗᵢ q₁) := by
      simp [RealBesselSobolev.inclusion_inclusion]
    rw [hinc_eq] at hweak
    conv_lhs => rw [real_inner_comm]
    conv_rhs => rw [real_inner_comm]
    exact hweak.symm
  have h_neg1 : inner ℝ (RealBesselSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 0 + 2)
          (RealBesselSobolev.helmholtzResolventₗᵢ q₁))
        (RealBesselSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 0 + 2)
          (RealBesselSobolev.helmholtzResolventₗᵢ q₂)) =
      inner ℝ (RealBesselSobolev.inclusion (by norm_num : (-1 : ℝ) ≤ 0) q₁)
        (RealBesselSobolev.inclusion (by norm_num : (-1 : ℝ) ≤ 0) q₂) := by
    have hc1 := BesselSobolev.hasSum_inner
      (RealBesselSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 0 + 2)
        (RealBesselSobolev.helmholtzResolventₗᵢ q₁)).toComplex
      (RealBesselSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 0 + 2)
        (RealBesselSobolev.helmholtzResolventₗᵢ q₂)).toComplex
    have hc2 := BesselSobolev.hasSum_inner
      (RealBesselSobolev.inclusion (by norm_num : (-1 : ℝ) ≤ 0) q₁).toComplex
      (RealBesselSobolev.inclusion (by norm_num : (-1 : ℝ) ≤ 0) q₂).toComplex
    have heqc : inner ℂ
        (RealBesselSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 0 + 2)
          (RealBesselSobolev.helmholtzResolventₗᵢ q₁)).toComplex
        (RealBesselSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 0 + 2)
          (RealBesselSobolev.helmholtzResolventₗᵢ q₂)).toComplex =
        inner ℂ
        (RealBesselSobolev.inclusion (by norm_num : (-1 : ℝ) ≤ 0) q₁).toComplex
        (RealBesselSobolev.inclusion (by norm_num : (-1 : ℝ) ≤ 0) q₂).toComplex := by
      refine hc1.unique (hc2.congr_fun fun n ↦ ?_)
      have hpos : (1 + (besselFreq T n : ℂ) ^ 2) ≠ 0 := by
        exact_mod_cast (one_add_besselFreq_sq_pos T n).ne'
      simp only [RealBesselSobolev.toComplex_inclusion,
        RealBesselSobolev.toComplex_helmholtzResolventₗᵢ, BesselSobolev.coeff_inclusion,
        BesselSobolev.coeff_helmholtzResolventₗᵢ, Real.rpow_one, Real.rpow_neg_one, star_mul',
        Complex.star_def, Complex.conj_ofReal]
      push_cast; field_simp [hpos]
    simpa [RealBesselSobolev.inner_eq_re_inner_toComplex] using congrArg Complex.re heqc
  have hsymm : (∫ x : AddCircle T,
        helmholtzGreenConv T (fun y ↦ RealBesselSobolev.toLpₗᵢ q₁ y) x *
          RealBesselSobolev.toLpₗᵢ q₂ x) =
      ∫ x : AddCircle T,
        RealBesselSobolev.toLpₗᵢ q₁ x *
          helmholtzGreenConv T (fun y ↦ RealBesselSobolev.toLpₗᵢ q₂ y) x := by
    have hr2 : (fun x : AddCircle T ↦
          helmholtzGreenConv T (fun y ↦ RealBesselSobolev.toLpₗᵢ q₂ y) x) =ᵐ[volume]
        RealBesselSobolev.toLpₗᵢ
          (RealBesselSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 0 + 2)
            (RealBesselSobolev.helmholtzResolventₗᵢ q₂)) := by
      filter_upwards [RealBesselSobolev.toLpₗᵢ_inclusion_ae_eq_toContinuousMap
          (by norm_num : (1 / 2 : ℝ) < 0 + 2) (RealBesselSobolev.helmholtzResolventₗᵢ q₂)]
        with x hx
      rw [hx, RealBesselSobolev.toContinuousMap_helmholtzResolvent_eq_conv]
    have hint2 : (∫ x : AddCircle T,
          RealBesselSobolev.toLpₗᵢ q₁ x *
            helmholtzGreenConv T (fun y ↦ RealBesselSobolev.toLpₗᵢ q₂ y) x) =
        inner ℝ q₁ (RealBesselSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 0 + 2)
            (RealBesselSobolev.helmholtzResolventₗᵢ q₂)) := by
      rw [← hinner_lp q₁ _]
      refine integral_congr_ae ?_
      filter_upwards [hr2] with x hx
      rw [hx]
    rw [hint1, hint2, h1_eq]
    have hweak2 := (RealBesselSobolev.helmholtzResolvent_unique_weak_solution q₁).1
      (RealBesselSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 0 + 2)
        (RealBesselSobolev.helmholtzResolventₗᵢ q₂))
    have hinc_eq2 : RealBesselSobolev.inclusion zero_le_one
          (RealBesselSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 0 + 2)
            (RealBesselSobolev.helmholtzResolventₗᵢ q₂)) =
        RealBesselSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 0 + 2)
          (RealBesselSobolev.helmholtzResolventₗᵢ q₂) := by
      simp [RealBesselSobolev.inclusion_inclusion]
    rw [hinc_eq2] at hweak2
    exact hweak2
  exact ⟨hint1.trans h1_eq, h_neg1, hsymm⟩

/-- **Positivity and `H⁻¹` energy identity** for `G_T * q`:
`∫ q * (G_T * q) = ‖inclusion (-1 ≤ 0) q‖_{H⁻¹}² ≥ 0`. -/
theorem RealBesselSobolev.integral_mul_helmholtzGreenConv_eq_norm_sq_neg_one
    (q : RealBesselSobolev T 0) :
    (∫ x : AddCircle T,
        q.toLpₗᵢ x * helmholtzGreenConv T (fun y ↦ q.toLpₗᵢ y) x) =
      ‖RealBesselSobolev.inclusion (by norm_num : (-1 : ℝ) ≤ 0) q‖ ^ 2 := by
  have h := RealBesselSobolev.integral_helmholtzGreenConv_mul_eq_inner q q
  rw [← h.2.2, h.1, h.2.1, real_inner_self_eq_norm_sq]

/-- **`L∞ → C⁰` maximum principle** for `G_T * q` (real case): if `|q(y)| ≤ M` almost everywhere
and `q` is integrable, then `|(G_T * q)(x)| ≤ M` for every `x : AddCircle T`. -/
theorem helmholtzGreenConv_le_norm {q : AddCircle T → ℝ} (hq : Integrable q volume) {M : ℝ}
    (hq_bd : ∀ᵐ y ∂(volume : Measure (AddCircle T)), |q y| ≤ M) (x : AddCircle T) :
    |helmholtzGreenConv T q x| ≤ M := by
  have h1 := integrable_helmholtzGreenKernel_mul hq.abs x
  have h2 : Integrable (fun y : AddCircle T ↦ helmholtzGreenKernel T (x - y) * M) volume :=
    ((helmholtzGreenKernel T).continuous.comp (continuous_const.sub continuous_id) |>.mul_const M
      |>.integrable_of_hasCompactSupport (.of_compactSpace _))
  calc |helmholtzGreenConv T q x|
      ≤ ∫ y : AddCircle T, ‖helmholtzGreenKernel T (x - y) * q y‖ := by
        simpa [Real.norm_eq_abs, helmholtzGreenConv_def] using
          norm_integral_le_integral_norm
            (fun y : AddCircle T ↦ helmholtzGreenKernel T (x - y) * q y)
    _ = ∫ y : AddCircle T, helmholtzGreenKernel T (x - y) * |q y| := by
        congr 1 with y
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (helmholtzGreenKernel_nonneg T _)]
    _ ≤ ∫ y : AddCircle T, helmholtzGreenKernel T (x - y) * M := by
        refine integral_mono_ae h1 h2 ?_
        filter_upwards [hq_bd] with y hy
        exact mul_le_mul_of_nonneg_left hy (helmholtzGreenKernel_nonneg T _)
    _ = (∫ y : AddCircle T, helmholtzGreenKernel T (x - y)) * M := integral_mul_const _ _
    _ = M := by
        have hshift : (∫ y : AddCircle T, helmholtzGreenKernel T (x - y)) =
            ∫ z : AddCircle T, helmholtzGreenKernel T z := by
          have heq : (fun y : AddCircle T ↦ helmholtzGreenKernel T (x - y)) =
              fun y ↦ helmholtzGreenKernel T (y - x) := by
            funext y; exact helmholtzGreenKernel_sub_comm T x y
          rw [heq]
          exact integral_sub_right_eq_self (μ := (volume : Measure (AddCircle T)))
            (helmholtzGreenKernel T) x
        rw [hshift, integral_helmholtzGreenKernel, one_mul]

/-- **`L∞ → C⁰` maximum principle** for `G_T * q` (complex case): if `‖q(y)‖ ≤ M` almost
everywhere and `q` is integrable, then `‖(G_T * q)(x)‖ ≤ M` for every `x : AddCircle T`. -/
theorem helmholtzGreenConvℂ_le_norm {q : AddCircle T → ℂ} (hq : Integrable q volume) {M : ℝ}
    (hq_bd : ∀ᵐ y ∂(volume : Measure (AddCircle T)), ‖q y‖ ≤ M) (x : AddCircle T) :
    ‖helmholtzGreenConvℂ T q x‖ ≤ M := by
  have h1 := integrable_helmholtzGreenKernel_mul hq.norm x
  have h2 : Integrable (fun y : AddCircle T ↦ helmholtzGreenKernel T (x - y) * M) volume :=
    ((helmholtzGreenKernel T).continuous.comp (continuous_const.sub continuous_id) |>.mul_const M
      |>.integrable_of_hasCompactSupport (.of_compactSpace _))
  calc ‖helmholtzGreenConvℂ T q x‖
      ≤ ∫ y : AddCircle T, ‖(helmholtzGreenKernel T (x - y) : ℂ) * q y‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ y : AddCircle T, helmholtzGreenKernel T (x - y) * ‖q y‖ := by
        congr 1 with y
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (helmholtzGreenKernel_nonneg T _)]
    _ ≤ ∫ y : AddCircle T, helmholtzGreenKernel T (x - y) * M := by
        refine integral_mono_ae h1 h2 ?_
        filter_upwards [hq_bd] with y hy
        exact mul_le_mul_of_nonneg_left hy (helmholtzGreenKernel_nonneg T _)
    _ = (∫ y : AddCircle T, helmholtzGreenKernel T (x - y)) * M := integral_mul_const _ _
    _ = M := by
        have hshift : (∫ y : AddCircle T, helmholtzGreenKernel T (x - y)) =
            ∫ z : AddCircle T, helmholtzGreenKernel T z := by
          have heq : (fun y : AddCircle T ↦ helmholtzGreenKernel T (x - y)) =
              fun y ↦ helmholtzGreenKernel T (y - x) := by
            funext y; exact helmholtzGreenKernel_sub_comm T x y
          rw [heq]
          exact integral_sub_right_eq_self (μ := (volume : Measure (AddCircle T)))
            (helmholtzGreenKernel T) x
        rw [hshift, integral_helmholtzGreenKernel, one_mul]

end PaperLib.AddCircle
