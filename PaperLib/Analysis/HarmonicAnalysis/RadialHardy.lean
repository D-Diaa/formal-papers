module

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Convolution.Basic
import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Real-Variable Radial Maximal Hardy Space $H^1_\eta$

This module formalizes the Fefferman–Stein real-variable radial maximal Hardy space $H^1_\eta(E)$
associated with a Schwartz test function `η : 𝓢(E, ℂ)` on a finite-dimensional real inner product
space `E` equipped with Lebesgue `volume`, together with one-dimensional cancellation, bounded
compactly supported zero-mean atom membership, and concrete witnesses on `ℝ`.

## Main declarations

* `SchwartzMap.dilateL1`, `SchwartzMap.dilateL1_real_of_pos`, `SchwartzMap.continuous_dilateL1`,
  `SchwartzMap.exists_norm_dilateL1_le`, `SchwartzMap.integrable_dilateL1`,
  `SchwartzMap.integral_dilateL1`, `SchwartzMap.eLpNorm_dilateL1_one`: $L^1$-normalized Schwartz
  dilations $\eta_t(x) = |t|^{-\dim_{\mathbb{R}} E}\,\eta(t^{-1} x)$ and their $L^1$ scaling laws.
* `MeasureTheory.radialMaximal`, `MeasureTheory.eRadialHardyNorm`, `MeasureTheory.MemRadialHardy`:
  radial maximal operator $M_\eta f(x) = \sup_{t > 0} \lVert (f * \eta_t)(x) \rVert_{\mathrm{e}}$,
  extended radial Hardy norm $\lVert f \rVert_{H^1_\eta}$, and membership predicate, with complete
  congruence, sublinearity, measurability (`MeasureTheory.radialMaximal_eq_iSup_rat`,
  `MeasureTheory.measurable_radialMaximal`), and translation-invariance APIs.
* `MeasureTheory.enorm_integral_mul_eLpNorm_one_le_eRadialHardyNorm`,
  `MeasureTheory.MemRadialHardy.integral_eq_zero_real`: approximate-identity $L^1$ lower bound
  $\lVert \int \eta \rVert_{\mathrm{e}}\,\lVert f \rVert_{L^1} \le \lVert f \rVert_{H^1_\eta}$ and
  one-dimensional zero-mean cancellation when $\int_{\mathbb{R}} \eta \ne 0$.
* `MeasureTheory.RadialHardySpace`, `MeasureTheory.RadialHardySpace.toLpOneCLM`,
  `MeasureTheory.RadialHardySpace.norm_Lp_one_le`,
  `MeasureTheory.RadialHardySpace.norm_eq_integral`: Banach space structure (`NormedAddCommGroup`,
  `NormedSpace ℝ`, `NormedSpace ℂ`, `CompleteSpace`) on $H^1_\eta(E)$ when $\int_E \eta \ne 0$.
* `MeasureTheory.memRadialHardy_of_hasCompactSupport_of_integral_eq_zero`,
  `MeasureTheory.admissibleBumpSchwartz1D`,
  `MeasureTheory.integral_admissibleBumpSchwartz1D_ne_zero`,
  `MeasureTheory.haarAtomRadialHardy1D`, `MeasureTheory.haarAtomRadialHardy1D_ne_zero`,
  `MeasureTheory.not_memRadialHardy_indicator_Ico_zero_one`: membership of bounded compactly
  supported zero-mean functions on `ℝ` and positive/negative separating witnesses.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped Convolution ENNReal NNReal SchwartzMap Topology

/-! ### 1. $L^1$-Normalized Schwartz Dilations -/

namespace SchwartzMap

section NormedSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The $L^1$-normalized dilation $\eta_t(x) = |t|^{-\dim_{\mathbb{R}} E}\,\eta(t^{-1} x)$ of a
complex-valued Schwartz map `η : 𝓢(E, ℂ)` at scale `t : ℝ` on a real normed space `E`. -/
noncomputable def dilateL1 (η : 𝓢(E, ℂ)) (t : ℝ) (x : E) : ℂ :=
  (|t| ^ (-(Module.finrank ℝ E : ℝ)) : ℝ) • η (t⁻¹ • x)

theorem dilateL1_def (η : 𝓢(E, ℂ)) (t : ℝ) :
    η.dilateL1 t = fun x ↦ (|t| ^ (-(Module.finrank ℝ E : ℝ)) : ℝ) • η (t⁻¹ • x) := rfl

@[simp, grind =]
theorem dilateL1_apply (η : 𝓢(E, ℂ)) (t : ℝ) (x : E) :
    η.dilateL1 t x = (|t| ^ (-(Module.finrank ℝ E : ℝ)) : ℝ) • η (t⁻¹ • x) := rfl

/-- Continuity of the $L^1$-normalized Schwartz dilation `η.dilateL1 t` for every `t : ℝ`. -/
@[fun_prop]
theorem continuous_dilateL1 (η : 𝓢(E, ℂ)) (t : ℝ) : Continuous (η.dilateL1 t) := by
  rw [dilateL1_def]
  fun_prop

/-- Explicit uniform pointwise norm bound on `η.dilateL1 t` in terms of the `(0, 0)` Schwartz
seminorm of `η`. -/
theorem norm_dilateL1_le (η : 𝓢(E, ℂ)) (t : ℝ) (x : E) :
    ‖η.dilateL1 t x‖ ≤ |t| ^ (-(Module.finrank ℝ E : ℝ)) * SchwartzMap.seminorm ℝ 0 0 η := by
  rw [dilateL1_apply, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _)]
  exact mul_le_mul_of_nonneg_left (η.norm_le_seminorm ℝ (t⁻¹ • x))
    (Real.rpow_nonneg (abs_nonneg t) _)

/-- Uniform boundedness of `η.dilateL1 t` on `E` for every `t : ℝ`. -/
theorem exists_norm_dilateL1_le (η : 𝓢(E, ℂ)) (t : ℝ) :
    ∃ C ≥ 0, ∀ x : E, ‖η.dilateL1 t x‖ ≤ C :=
  ⟨|t| ^ (-(Module.finrank ℝ E : ℝ)) * SchwartzMap.seminorm ℝ 0 0 η,
    mul_nonneg (Real.rpow_nonneg (abs_nonneg t) _) (apply_nonneg _ _), η.norm_dilateL1_le t⟩

/-- One-dimensional formula $\eta_t(x) = \frac{1}{t}\,\eta(x / t)$ for `0 < t` on `ℝ`. -/
theorem dilateL1_real_of_pos (η : 𝓢(ℝ, ℂ)) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    η.dilateL1 t x = ((1 / t : ℝ) : ℂ) * η (x / t) := by
  rw [dilateL1_apply, Module.finrank_self, Nat.cast_one, abs_of_pos ht, Real.rpow_neg_one,
    one_div, smul_eq_mul, div_eq_inv_mul, Complex.real_smul]

end NormedSpace

section InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Bochner integrability of `η.dilateL1 t` with respect to `volume` on `E` for every `t : ℝ`. -/
theorem integrable_dilateL1 (η : 𝓢(E, ℂ)) (t : ℝ) : Integrable (η.dilateL1 t) volume := by
  rcases eq_or_ne t 0 with rfl | ht
  · rcases eq_or_ne (Module.finrank ℝ E) 0 with hd | hd
    · have : Subsingleton E := Module.finrank_zero_iff.1 hd
      have hfin : IsFiniteMeasure (volume : Measure E) := by
        constructor
        have h0 : (0 : E) ∈ parallelepiped (stdOrthonormalBasis ℝ E) :=
          ⟨0, ⟨fun _ ↦ le_rfl, fun _ ↦ zero_le_one⟩, by simp⟩
        have hpar : (parallelepiped (stdOrthonormalBasis ℝ E) : Set E) = univ :=
          Subsingleton.eq_univ_of_nonempty ⟨0, h0⟩
        rw [← hpar, (stdOrthonormalBasis ℝ E).volume_parallelepiped]
        exact ENNReal.one_lt_top
      have heq : η.dilateL1 0 = fun _ ↦ η.dilateL1 0 0 := funext fun x ↦ by
        rw [Subsingleton.elim x 0]
      rw [heq]
      exact integrable_const _
    · have hzero : η.dilateL1 0 = 0 := funext fun x ↦ by
        simp [dilateL1_apply, Real.zero_rpow (neg_ne_zero.2 (Nat.cast_ne_zero.2 hd))]
      rw [hzero]
      exact integrable_zero _ _ _
  · have hcomp : Integrable (fun x : E ↦ η (t⁻¹ • x)) volume :=
      (η.integrable (μ := volume)).comp_smul (inv_ne_zero ht)
    exact hcomp.smul (|t| ^ (-(Module.finrank ℝ E : ℝ)) : ℝ)

/-- Scale invariance of the total integral $\int_E \eta_t = \int_E \eta$ for `t ≠ 0`. -/
theorem integral_dilateL1 (η : 𝓢(E, ℂ)) {t : ℝ} (ht : t ≠ 0) :
    ∫ x : E, η.dilateL1 t x = ∫ x : E, η x := by
  have ht_pos : 0 < |t| := abs_pos.2 ht
  rw [dilateL1_def, integral_smul, Measure.integral_comp_inv_smul volume η t, abs_pow, smul_smul,
    ← Real.rpow_natCast |t|, ← Real.rpow_add ht_pos, neg_add_cancel, Real.rpow_zero, one_smul]

/-- Scale invariance of the extended $L^1$ norm
$\lVert \eta_t \rVert_{L^1} = \lVert \eta \rVert_{L^1}$ for `t ≠ 0`. -/
theorem eLpNorm_dilateL1_one (η : 𝓢(E, ℂ)) {t : ℝ} (ht : t ≠ 0) :
    eLpNorm (η.dilateL1 t) 1 volume = eLpNorm η 1 volume := by
  have ht_pos : 0 < |t| := abs_pos.2 ht
  have hsmul : η.dilateL1 t =
      (|t| ^ (-(Module.finrank ℝ E : ℝ)) : ℝ) • fun x : E ↦ η (t⁻¹ • x) := rfl
  rw [hsmul, eLpNorm_const_smul, Measure.eLpNorm_comp_inv_smul volume η ht 1, ENNReal.toReal_one,
    div_one, Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.rpow_pos_of_pos ht_pos _), ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add ht_pos, neg_add_cancel, Real.rpow_zero,
    ENNReal.ofReal_one, one_mul]

end InnerProductSpace

end SchwartzMap

/-! ### 2. Radial Maximal Operator and Extended Radial Hardy Norm (`def:ha-radial-hardy`) -/

namespace MeasureTheory

section RadialMaximal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma conv_mul_apply (f g : E → ℂ) (x : E) :
    (f ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] g) x = ∫ y : E, f y * g (x - y) := by
  simp [convolution_def]

private lemma conv_mul_swap_apply (f g : E → ℂ) (x : E) :
    (f ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] g) x = ∫ y : E, f (x - y) * g y := by
  simp [convolution_eq_swap]

/-- The Fefferman–Stein radial maximal function
$M_\eta f(x) = \sup_{t > 0} \lVert (f * \eta_t)(x) \rVert_{\mathrm{e}}$ associated with a Schwartz
kernel `η : 𝓢(E, ℂ)`. -/
noncomputable def radialMaximal (η : 𝓢(E, ℂ)) (f : E → ℂ) (x : E) : ℝ≥0∞ :=
  ⨆ (t : ℝ) (_ : 0 < t), ‖(f ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] η.dilateL1 t) x‖ₑ

/-- The extended radial Hardy norm
$\lVert f \rVert_{H^1_\eta} = \int_E M_\eta f(x)\,\mathrm{d}x \in [0, \infty]$. -/
noncomputable def eRadialHardyNorm (η : 𝓢(E, ℂ)) (f : E → ℂ) : ℝ≥0∞ :=
  ∫⁻ x : E, radialMaximal η f x ∂volume

/-- Membership predicate for the radial maximal Hardy class $H^1_\eta(E)$: `f` is Bochner
integrable on `E` and `eRadialHardyNorm η f < ∞`. -/
def MemRadialHardy (η : 𝓢(E, ℂ)) (f : E → ℂ) : Prop :=
  Integrable f volume ∧ eRadialHardyNorm η f < ∞

theorem radialMaximal_def (η : 𝓢(E, ℂ)) (f : E → ℂ) (x : E) :
    radialMaximal η f x =
      ⨆ (t : ℝ) (_ : 0 < t), ‖(f ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] η.dilateL1 t) x‖ₑ := rfl

theorem eRadialHardyNorm_def (η : 𝓢(E, ℂ)) (f : E → ℂ) :
    eRadialHardyNorm η f = ∫⁻ x : E, radialMaximal η f x ∂volume := rfl

theorem memRadialHardy_def (η : 𝓢(E, ℂ)) (f : E → ℂ) :
    MemRadialHardy η f = (Integrable f volume ∧ eRadialHardyNorm η f < ∞) := rfl

@[simp, grind =]
theorem memRadialHardy_iff {η : 𝓢(E, ℂ)} {f : E → ℂ} :
    MemRadialHardy η f ↔ Integrable f volume ∧ eRadialHardyNorm η f < ∞ := Iff.rfl

/-- Extraction of Bochner integrability from `MemRadialHardy`. -/
theorem MemRadialHardy.integrable {η : 𝓢(E, ℂ)} {f : E → ℂ} (hf : MemRadialHardy η f) :
    Integrable f volume := hf.1

/-- Extraction of finiteness of `eRadialHardyNorm` from `MemRadialHardy`. -/
theorem MemRadialHardy.eRadialHardyNorm_lt_top {η : 𝓢(E, ℂ)} {f : E → ℂ}
    (hf : MemRadialHardy η f) : eRadialHardyNorm η f < ∞ := hf.2

/-- Pointwise domination of `‖(f ⋆ η.dilateL1 t) x‖ₑ` by `radialMaximal η f x` for `0 < t`. -/
theorem le_radialMaximal (η : 𝓢(E, ℂ)) (f : E → ℂ) {t : ℝ} (ht : 0 < t) (x : E) :
    ‖(f ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] η.dilateL1 t) x‖ₑ ≤ radialMaximal η f x :=
  le_iSup₂ (f := fun (s : ℝ) (_ : 0 < s) ↦
    ‖(f ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] η.dilateL1 s) x‖ₑ) t ht

/-- Characterization of upper bounds on `radialMaximal η f x`. -/
theorem radialMaximal_le_iff {η : 𝓢(E, ℂ)} {f : E → ℂ} {x : E} {c : ℝ≥0∞} :
    radialMaximal η f x ≤ c ↔
      ∀ t : ℝ, 0 < t → ‖(f ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] η.dilateL1 t) x‖ₑ ≤ c :=
  iSup₂_le_iff

@[simp]
theorem radialMaximal_zero (η : 𝓢(E, ℂ)) (x : E) : radialMaximal η 0 x = 0 := by
  simp [radialMaximal_def]

@[simp]
theorem eRadialHardyNorm_zero (η : 𝓢(E, ℂ)) : eRadialHardyNorm η 0 = 0 := by
  simp [eRadialHardyNorm_def]

theorem memRadialHardy_zero (η : 𝓢(E, ℂ)) : MemRadialHardy η 0 :=
  ⟨integrable_zero _ _ _, by simp⟩

/-- Pointwise convolution `(f ⋆ η.dilateL1 t)` exists everywhere on `E` for any integrable `f`. -/
theorem convolutionExists_dilateL1 (η : 𝓢(E, ℂ)) {f : E → ℂ} (hf : Integrable f volume) (t : ℝ) :
    ConvolutionExists f (η.dilateL1 t) (ContinuousLinearMap.mul ℝ ℂ) volume := by
  obtain ⟨C, _, hC⟩ := η.exists_norm_dilateL1_le t
  exact convolutionExists_of_integrable_of_ae_norm_le (ContinuousLinearMap.mul ℝ ℂ) hf
    (η.continuous_dilateL1 t).aestronglyMeasurable (.of_forall hC)

/-- Scalar homogeneity of `radialMaximal` over any normed scalar field `𝕜` acting compatibly on
`ℂ` (including `ℝ` and `ℂ`). -/
@[simp]
theorem radialMaximal_const_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 ℂ]
    [SMulCommClass ℝ 𝕜 ℂ] [IsScalarTower 𝕜 ℂ ℂ] (η : 𝓢(E, ℂ)) (c : 𝕜) (f : E → ℂ) (x : E) :
    radialMaximal η (c • f) x = ‖c‖ₑ * radialMaximal η f x := by
  have hconv : ∀ t : ℝ, ((c • f) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] η.dilateL1 t) x =
      c • (f ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] η.dilateL1 t) x := fun t ↦ by
    simp only [conv_mul_apply, Pi.smul_apply, smul_mul_assoc, integral_smul]
  simp only [radialMaximal_def, hconv, eNorm_smul, ENNReal.mul_iSup]

/-- Scalar homogeneity of `eRadialHardyNorm` over `ℝ` and `ℂ`. -/
@[simp]
theorem eRadialHardyNorm_const_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 ℂ]
    [SMulCommClass ℝ 𝕜 ℂ] [IsScalarTower 𝕜 ℂ ℂ] (η : 𝓢(E, ℂ)) (c : 𝕜) (f : E → ℂ) :
    eRadialHardyNorm η (c • f) = ‖c‖ₑ * eRadialHardyNorm η f := by
  simp only [eRadialHardyNorm_def, radialMaximal_const_smul, lintegral_const_mul' _ _ eNorm_ne_top]

/-- Closure of `MemRadialHardy` under scalar multiplication over `ℝ` and `ℂ`. -/
theorem MemRadialHardy.const_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 ℂ]
    [SMulCommClass ℝ 𝕜 ℂ] [IsScalarTower 𝕜 ℂ ℂ] {η : 𝓢(E, ℂ)} {f : E → ℂ}
    (hf : MemRadialHardy η f) (c : 𝕜) : MemRadialHardy η (c • f) :=
  ⟨hf.1.smul c, by
    rw [eRadialHardyNorm_const_smul]
    exact ENNReal.mul_lt_top eNorm_lt_top hf.2⟩

@[simp]
theorem radialMaximal_neg (η : 𝓢(E, ℂ)) (f : E → ℂ) (x : E) :
    radialMaximal η (-f) x = radialMaximal η f x := by
  simpa using radialMaximal_const_smul η (-1 : ℂ) f x

@[simp]
theorem eRadialHardyNorm_neg (η : 𝓢(E, ℂ)) (f : E → ℂ) :
    eRadialHardyNorm η (-f) = eRadialHardyNorm η f := by
  simp [eRadialHardyNorm_def]

/-- Closure of `MemRadialHardy` under negation. -/
theorem MemRadialHardy.neg {η : 𝓢(E, ℂ)} {f : E → ℂ} (hf : MemRadialHardy η f) :
    MemRadialHardy η (-f) := by
  simpa using hf.const_smul (-1 : ℂ)

private lemma convolution_dilateL1_congr_ae (η : 𝓢(E, ℂ)) {f₁ f₂ : E → ℂ}
    (hfg : f₁ =ᵐ[volume] f₂) (t : ℝ) (x : E) :
    (f₁ ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] η.dilateL1 t) x =
      (f₂ ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] η.dilateL1 t) x := by
  simp only [conv_mul_apply]
  exact integral_congr_ae (hfg.mono fun y hy ↦ by dsimp only; rw [hy])

/-- Almost-everywhere equal functions have identical `radialMaximal` everywhere on `E`, without any
integrability assumption. -/
theorem radialMaximal_congr_ae (η : 𝓢(E, ℂ)) {f₁ f₂ : E → ℂ} (hfg : f₁ =ᵐ[volume] f₂) :
    radialMaximal η f₁ = radialMaximal η f₂ := by
  ext x
  simp only [radialMaximal_def, convolution_dilateL1_congr_ae η hfg]

/-- Almost-everywhere invariance of `eRadialHardyNorm`, without any integrability assumption. -/
theorem eRadialHardyNorm_congr_ae (η : 𝓢(E, ℂ)) {f₁ f₂ : E → ℂ} (hfg : f₁ =ᵐ[volume] f₂) :
    eRadialHardyNorm η f₁ = eRadialHardyNorm η f₂ := by
  rw [eRadialHardyNorm_def, eRadialHardyNorm_def, radialMaximal_congr_ae η hfg]

/-- Almost-everywhere invariance of `MemRadialHardy`. -/
theorem MemRadialHardy.congr_ae {η : 𝓢(E, ℂ)} {f₁ f₂ : E → ℂ} (hf₁ : MemRadialHardy η f₁)
    (hfg : f₁ =ᵐ[volume] f₂) : MemRadialHardy η f₂ :=
  ⟨hf₁.1.congr hfg, (eRadialHardyNorm_congr_ae η hfg).symm.trans_lt hf₁.2⟩

/-- Spatial continuity of `x ↦ (f ⋆ η.dilateL1 t) x` for any integrable `f` and `t : ℝ`. -/
theorem continuous_convolution_dilateL1 (η : 𝓢(E, ℂ)) {f : E → ℂ} (hf : Integrable f volume)
    (t : ℝ) : Continuous (f ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] η.dilateL1 t) := by
  obtain ⟨C, _, hC⟩ := η.exists_norm_dilateL1_le t
  exact BddAbove.continuous_convolution_right_of_integrable (ContinuousLinearMap.mul ℝ ℂ)
    ⟨C, by rintro _ ⟨x, rfl⟩; exact hC x⟩ hf (η.continuous_dilateL1 t)

/-- Scale continuity of `t ↦ (f ⋆ η.dilateL1 t) x` on `(0, ∞)` for any integrable `f` and `x : E`.
-/
theorem continuousOn_convolution_dilateL1 (η : 𝓢(E, ℂ)) {f : E → ℂ} (hf : Integrable f volume)
    (x : E) :
    ContinuousOn (fun t : ℝ ↦ (f ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] η.dilateL1 t) x)
      (Ioi 0) := by
  rw [isOpen_Ioi.continuousOn_iff]
  intro t₀ ht₀
  have ht₀_pos : 0 < t₀ := ht₀
  let B : ℝ := (t₀ / 2) ^ (-(Module.finrank ℝ E : ℝ)) * SchwartzMap.seminorm ℝ 0 0 η
  have hmeas : ∀ᶠ t in 𝓝 t₀,
      AEStronglyMeasurable (fun y : E ↦ f y * η.dilateL1 t (x - y)) volume :=
    .of_forall fun t ↦ hf.aestronglyMeasurable.mul
      ((η.continuous_dilateL1 t).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hbound : ∀ᶠ t in 𝓝 t₀, ∀ᵐ y : E ∂volume,
      ‖f y * η.dilateL1 t (x - y)‖ ≤ ‖f y‖ * B := by
    filter_upwards [Ici_mem_nhds (half_lt_self ht₀_pos)] with t ht
    refine .of_forall fun y ↦ ?_
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ((η.norm_dilateL1_le t (x - y)).trans ?_) (norm_nonneg _)
    have ht_pos : 0 < t := (half_pos ht₀_pos).trans_le ht
    rw [abs_of_pos ht_pos]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos (half_pos ht₀_pos) ht (neg_nonpos.2 (Nat.cast_nonneg _)))
      (apply_nonneg _ _)
  have hcont : ∀ᵐ y : E ∂volume,
      ContinuousAt (fun t : ℝ ↦ f y * η.dilateL1 t (x - y)) t₀ := by
    refine .of_forall fun y ↦ continuousAt_const.mul ?_
    have hc1 : ContinuousAt (fun t : ℝ ↦ |t| ^ (-(Module.finrank ℝ E : ℝ))) t₀ :=
      (continuous_abs.continuousAt).rpow_const (.inl (abs_ne_zero.2 ht₀_pos.ne'))
    have hc2 : ContinuousAt (fun t : ℝ ↦ η (t⁻¹ • (x - y))) t₀ :=
      η.continuous.continuousAt.comp ((continuousAt_id.inv₀ ht₀_pos.ne').smul continuousAt_const)
    exact hc1.smul hc2
  simpa only [conv_mul_apply] using
    continuousAt_of_dominated hmeas hbound (hf.norm.mul_const B) hcont

/-- Countable positive-rational reduction of `radialMaximal` for any integrable `f`. -/
theorem radialMaximal_eq_iSup_rat (η : 𝓢(E, ℂ)) {f : E → ℂ} (hf : Integrable f volume) (x : E) :
    radialMaximal η f x =
      ⨆ q : {q : ℚ // 0 < q},
        ‖(f ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] η.dilateL1 (q : ℝ)) x‖ₑ := by
  refine le_antisymm ?_ (iSup_le fun q ↦ le_radialMaximal η f (Rat.cast_pos.2 q.2) x)
  rw [radialMaximal_le_iff]
  intro t ht
  have hchoose : ∀ n : ℕ, ∃ q : {q : ℚ // 0 < q},
      max (t / 2) (t - 1 / ((n : ℝ) + 1)) < (q : ℝ) ∧ (q : ℝ) < t := fun n ↦ by
    have hlt : max (t / 2) (t - 1 / ((n : ℝ) + 1)) < t :=
      max_lt (half_lt_self ht) (sub_lt_self t (by positivity))
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
    exact ⟨⟨q, Rat.cast_pos.1 ((lt_of_lt_of_le (half_pos ht) (le_max_left _ _)).trans hq1)⟩,
      hq1, hq2⟩
  choose q hq1 hq2 using hchoose
  have hq_tend : Tendsto (fun n : ℕ ↦ ((q n : ℚ) : ℝ)) atTop (𝓝 t) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun n : ℕ ↦ t - 1 / ((n : ℝ) + 1)) (h := fun _ ↦ t) ?_ tendsto_const_nhds
      (fun n ↦ (le_max_right _ _).trans (hq1 n).le) (fun n ↦ (hq2 n).le)
    simpa only [sub_zero] using tendsto_const_nhds.sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hcwa := (continuousOn_convolution_dilateL1 η hf x t ht).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hq_tend
      (.of_forall fun n ↦ Rat.cast_pos.2 (q n).2))
  have henorm := (continuous_eNorm.tendsto _).comp hcwa
  exact le_of_tendsto' henorm fun n ↦
    le_iSup (fun r : {q : ℚ // 0 < q} ↦
      ‖(f ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] η.dilateL1 (r : ℝ)) x‖ₑ) (q n)

/-- Lower semicontinuity of `radialMaximal η f` for any integrable `f`. -/
theorem lowerSemicontinuous_radialMaximal (η : 𝓢(E, ℂ)) {f : E → ℂ} (hf : Integrable f volume) :
    LowerSemicontinuous (radialMaximal η f) :=
  lowerSemicontinuous_iSup fun t ↦ lowerSemicontinuous_iSup fun _ ↦
    (continuous_convolution_dilateL1 η hf t).eNorm.lowerSemicontinuous

/-- Borel measurability of `radialMaximal η f` for any integrable `f`. -/
@[fun_prop]
theorem measurable_radialMaximal (η : 𝓢(E, ℂ)) {f : E → ℂ} (hf : Integrable f volume) :
    Measurable (radialMaximal η f) :=
  (lowerSemicontinuous_radialMaximal η hf).measurable

/-- Pointwise subadditivity of `radialMaximal` for integrable functions `f` and `g`. -/
theorem radialMaximal_add_le (η : 𝓢(E, ℂ)) {f g : E → ℂ} (hf : Integrable f volume)
    (hg : Integrable g volume) (x : E) :
    radialMaximal η (f + g) x ≤ radialMaximal η f x + radialMaximal η g x := by
  rw [radialMaximal_le_iff]
  intro t ht
  have hadd := congrFun ((convolutionExists_dilateL1 η hf t).add_distrib
    (convolutionExists_dilateL1 η hg t)) x
  rw [hadd, Pi.add_apply]
  exact (eNorm_add_le _ _).trans
    (add_le_add (le_radialMaximal η f ht x) (le_radialMaximal η g ht x))

/-- Triangle inequality for `eRadialHardyNorm` on integrable functions `f` and `g`. -/
theorem eRadialHardyNorm_add_le (η : 𝓢(E, ℂ)) {f g : E → ℂ} (hf : Integrable f volume)
    (hg : Integrable g volume) :
    eRadialHardyNorm η (f + g) ≤ eRadialHardyNorm η f + eRadialHardyNorm η g := by
  calc eRadialHardyNorm η (f + g)
      ≤ ∫⁻ x : E, (radialMaximal η f x + radialMaximal η g x) ∂volume :=
        lintegral_mono (radialMaximal_add_le η hf hg)
    _ = eRadialHardyNorm η f + eRadialHardyNorm η g :=
        lintegral_add_left (measurable_radialMaximal η hf) _

/-- Pointwise subadditivity of `radialMaximal` for differences of integrable functions. -/
theorem radialMaximal_sub_le (η : 𝓢(E, ℂ)) {f g : E → ℂ} (hf : Integrable f volume)
    (hg : Integrable g volume) (x : E) :
    radialMaximal η (f - g) x ≤ radialMaximal η f x + radialMaximal η g x := by
  simpa only [sub_eq_add_neg, radialMaximal_neg] using radialMaximal_add_le η hf hg.neg x

/-- Subadditivity of `eRadialHardyNorm` for differences of integrable functions. -/
theorem eRadialHardyNorm_sub_le (η : 𝓢(E, ℂ)) {f g : E → ℂ} (hf : Integrable f volume)
    (hg : Integrable g volume) :
    eRadialHardyNorm η (f - g) ≤ eRadialHardyNorm η f + eRadialHardyNorm η g := by
  simpa only [sub_eq_add_neg, eRadialHardyNorm_neg] using eRadialHardyNorm_add_le η hf hg.neg

/-- Closure of `MemRadialHardy` under addition. -/
theorem MemRadialHardy.add {η : 𝓢(E, ℂ)} {f g : E → ℂ} (hf : MemRadialHardy η f)
    (hg : MemRadialHardy η g) : MemRadialHardy η (f + g) :=
  ⟨hf.1.add hg.1,
    (eRadialHardyNorm_add_le η hf.1 hg.1).trans_lt (ENNReal.add_lt_top.2 ⟨hf.2, hg.2⟩)⟩

/-- Closure of `MemRadialHardy` under subtraction. -/
theorem MemRadialHardy.sub {η : 𝓢(E, ℂ)} {f g : E → ℂ} (hf : MemRadialHardy η f)
    (hg : MemRadialHardy η g) : MemRadialHardy η (f - g) :=
  ⟨hf.1.sub hg.1,
    (eRadialHardyNorm_sub_le η hf.1 hg.1).trans_lt (ENNReal.add_lt_top.2 ⟨hf.2, hg.2⟩)⟩

/-- Translation equivariance of `radialMaximal` under right translation `y ↦ y + a`. -/
theorem radialMaximal_comp_add_right (η : 𝓢(E, ℂ)) (f : E → ℂ) (a x : E) :
    radialMaximal η (fun y ↦ f (y + a)) x = radialMaximal η f (x + a) := by
  have hconv : ∀ t : ℝ,
      ((fun y ↦ f (y + a)) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] η.dilateL1 t) x =
        (f ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] η.dilateL1 t) (x + a) := fun t ↦ by
    simp only [conv_mul_apply]
    have hsub : ∀ y : E, x - y = (x + a) - (y + a) := fun y ↦ by abel
    simp_rw [hsub]
    exact integral_add_right_eq_self (fun z ↦ f z * η.dilateL1 t ((x + a) - z)) a
  simp only [radialMaximal_def, hconv]

/-- Translation invariance of `eRadialHardyNorm` under right translation `y ↦ y + a`. -/
theorem eRadialHardyNorm_comp_add_right (η : 𝓢(E, ℂ)) (f : E → ℂ) (a : E) :
    eRadialHardyNorm η (fun y ↦ f (y + a)) = eRadialHardyNorm η f := by
  simp only [eRadialHardyNorm_def, radialMaximal_comp_add_right]
  exact lintegral_add_right_eq_self (radialMaximal η f) a

/-- Closure of `MemRadialHardy` under right translation `y ↦ y + a`. -/
theorem MemRadialHardy.comp_add_right {η : 𝓢(E, ℂ)} {f : E → ℂ} (hf : MemRadialHardy η f)
    (a : E) : MemRadialHardy η (fun y ↦ f (y + a)) :=
  ⟨hf.1.comp_add_right a, (eRadialHardyNorm_comp_add_right η f a).trans_lt hf.2⟩

end RadialMaximal

/-! ### 3. Approximate-Identity $L^1$ Lower Bound and Zero-Mean Cancellation -/

section ApproximateIdentityAndCancellation

section GeneralDim
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma convolution_dilateL1_sub_integral_mul (η : 𝓢(E, ℂ)) {f : E → ℂ}
    (hf : Integrable f volume) {t : ℝ} (ht : 0 < t) (x : E) :
    (f ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] η.dilateL1 t) x - (∫ z : E, η z) * f x =
      ∫ y : E, η y * (f (x - t • y) - f x) := by
  have hswap : (f ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] η.dilateL1 t) x =
      ∫ y : E, η y * f (x - t • y) := by
    rw [conv_mul_swap_apply]
    have hcomp := Measure.integral_comp_smul_of_nonneg volume
      (fun u : E ↦ f (x - u) * η.dilateL1 t u) t (hR := ht.le)
    have h1 : ∫ u : E, f (x - u) * η.dilateL1 t u =
        (t ^ Module.finrank ℝ E : ℝ) • ∫ y : E, f (x - t • y) * η.dilateL1 t (t • y) := by
      rw [hcomp, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ ht.ne'), one_smul]
    rw [h1, ← integral_smul]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    rw [SchwartzMap.dilateL1_apply, abs_of_pos ht, inv_smul_smul₀ ht.ne', mul_smul_comm,
      smul_smul, ← Real.rpow_natCast t, ← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero,
      one_smul, mul_comm]
  have hint1 : Integrable (fun y : E ↦ η y * f (x - t • y)) volume := by
    have hf_sh : Integrable (fun y : E ↦ f (x - t • y)) volume :=
      (hf.comp_sub_left x).comp_smul ht.ne'
    exact hf_sh.bdd_mul η.continuous.aestronglyMeasurable (.of_forall (η.norm_le_seminorm ℝ))
  have hint2 : Integrable (fun y : E ↦ η y * f x) volume := η.integrable.mul_const (f x)
  rw [hswap, ← integral_mul_const, ← integral_sub hint1 hint2]
  simp_rw [mul_sub]

/-- Approximate-identity $L^1$ lower bound: for any Schwartz kernel `η : 𝓢(E, ℂ)` and any
integrable `f : E → ℂ`, $\lVert \int_E \eta \rVert_{\mathrm{e}}\,\lVert f \rVert_{L^1} \le
\lVert f \rVert_{H^1_\eta}$. -/
theorem enorm_integral_mul_eLpNorm_one_le_eRadialHardyNorm (η : 𝓢(E, ℂ)) {f : E → ℂ}
    (hf : Integrable f volume) :
    ‖∫ x : E, η x‖ₑ * eLpNorm f 1 volume ≤ eRadialHardyNorm η f := by
  let f₀ : E → ℂ := hf.aestronglyMeasurable.mk f
  have hf_eq : f =ᵐ[volume] f₀ := hf.aestronglyMeasurable.ae_eq_mk
  have hf₀_meas : StronglyMeasurable f₀ := hf.aestronglyMeasurable.stronglyMeasurable_mk
  have hf₀ : Integrable f₀ volume := hf.congr hf_eq
  rw [eLpNorm_congr_ae hf_eq, eRadialHardyNorm_congr_ae η hf_eq]
  let t : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have ht_pos : ∀ n : ℕ, 0 < t n := fun n ↦ by positivity
  let R : ℕ → ℝ≥0∞ := fun n ↦
    ∫⁻ y : E, ‖η y‖ₑ * eLpNorm (fun x : E ↦ f₀ (x + -(t n • y)) - f₀ x) 1 volume ∂volume
  have hle_n : ∀ n : ℕ, ‖∫ z : E, η z‖ₑ * eLpNorm f₀ 1 volume ≤ eRadialHardyNorm η f₀ + R n := by
    intro n
    have hpt : ∀ x : E, ‖(∫ z : E, η z) * f₀ x‖ₑ ≤ radialMaximal η f₀ x +
        ∫⁻ y : E, ‖η y‖ₑ * ‖f₀ (x - t n • y) - f₀ x‖ₑ ∂volume := fun x ↦ by
      have htri : ‖(∫ z : E, η z) * f₀ x‖ₑ ≤
          ‖(f₀ ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] η.dilateL1 (t n)) x‖ₑ +
            ‖(f₀ ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] η.dilateL1 (t n)) x -
              (∫ z : E, η z) * f₀ x‖ₑ := by
        have hid : (∫ z : E, η z) * f₀ x =
            (f₀ ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] η.dilateL1 (t n)) x -
              ((f₀ ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] η.dilateL1 (t n)) x -
                (∫ z : E, η z) * f₀ x) := by abel
        conv_lhs => rw [hid]
        exact eNorm_sub_le
      refine htri.trans (add_le_add (le_radialMaximal η f₀ (ht_pos n) x) ?_)
      rw [convolution_dilateL1_sub_integral_mul η hf₀ (ht_pos n) x]
      exact (eNorm_integral_le_lintegral_eNorm _).trans_eq (by simp_rw [eNorm_mul])
    have hjoint : Measurable (fun p : E × E ↦ ‖η p.2‖ₑ * ‖f₀ (p.1 - t n • p.2) - f₀ p.1‖ₑ) := by
      have hm1 : StronglyMeasurable (fun p : E × E ↦ f₀ (p.1 - t n • p.2) - f₀ p.1) :=
        (hf₀_meas.comp_measurable (measurable_fst.sub (measurable_snd.const_smul (t n)))).sub
          (hf₀_meas.comp_measurable measurable_fst)
      exact (η.continuous.measurable.comp measurable_snd).eNorm.mul hm1.eNorm
    have htonelli : (∫⁻ x : E, ∫⁻ y : E, ‖η y‖ₑ * ‖f₀ (x - t n • y) - f₀ x‖ₑ ∂volume ∂volume) =
        R n := by
      rw [lintegral_lintegral_swap hjoint.aemeasurable]
      refine lintegral_congr fun y ↦ ?_
      rw [lintegral_const_mul' _ _ eNorm_ne_top]
      refine congrArg (‖η y‖ₑ * ·) ?_
      have hm_diff : AEStronglyMeasurable (fun x : E ↦ f₀ (x + -(t n • y)) - f₀ x) volume :=
        ((hf₀.comp_add_right (-(t n • y))).sub hf₀).aestronglyMeasurable
      simpa only [sub_eq_add_neg] using (eLpNorm_one_eq_lintegral_eNorm hm_diff).symm
    calc ‖∫ z : E, η z‖ₑ * eLpNorm f₀ 1 volume
        = ∫⁻ x : E, ‖(∫ z : E, η z) * f₀ x‖ₑ ∂volume := by
          rw [eLpNorm_one_eq_lintegral_eNorm hf₀.aestronglyMeasurable,
            ← lintegral_const_mul' _ _ eNorm_ne_top]
          simp_rw [eNorm_mul]
      _ ≤ ∫⁻ x : E, (radialMaximal η f₀ x +
            ∫⁻ y : E, ‖η y‖ₑ * ‖f₀ (x - t n • y) - f₀ x‖ₑ ∂volume) ∂volume :=
          lintegral_mono hpt
      _ = eRadialHardyNorm η f₀ +
            ∫⁻ x : E, ∫⁻ y : E, ‖η y‖ₑ * ‖f₀ (x - t n • y) - f₀ x‖ₑ ∂volume ∂volume :=
          lintegral_add_left (measurable_radialMaximal η hf₀) _
      _ = eRadialHardyNorm η f₀ + R n := by rw [htonelli]
  have hR_tend : Tendsto R atTop (𝓝 0) := by
    let bound : E → ℝ≥0∞ := fun y ↦ ‖η y‖ₑ * (2 * eLpNorm f₀ 1 volume)
    have hR_meas : ∀ n : ℕ, Measurable (fun y : E ↦
        ‖η y‖ₑ * eLpNorm (fun x : E ↦ f₀ (x + -(t n • y)) - f₀ x) 1 volume) := fun n ↦ by
      have hc : Continuous (fun y : E ↦
          ∫ x : E, ‖f₀ (x - t n • y) - f₀ (x - 0)‖ ∂volume) :=
        (hf₀.continuous_integral_norm_translate_sub 0).comp (continuous_id.const_smul (t n))
      have heq : ∀ y : E, eLpNorm (fun x : E ↦ f₀ (x + -(t n • y)) - f₀ x) 1 volume =
          ENNReal.ofReal (∫ x : E, ‖f₀ (x - t n • y) - f₀ (x - 0)‖ ∂volume) := by
        intro y
        have hi : Integrable (fun x : E ↦ f₀ (x + -(t n • y)) - f₀ x) volume :=
          (hf₀.comp_add_right _).sub hf₀
        rw [eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable,
          ← ofReal_integral_norm_eq_lintegral_eNorm hi]
        congr 1
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        simp only [sub_eq_add_neg, neg_zero, add_zero]
      simp_rw [heq]
      exact η.continuous.measurable.eNorm.mul (ENNReal.measurable_ofReal.comp hc.measurable)
    have hR_le : ∀ n : ℕ, ∀ y : E,
        ‖η y‖ₑ * eLpNorm (fun x : E ↦ f₀ (x + -(t n • y)) - f₀ x) 1 volume ≤ bound y :=
      fun n y ↦ mul_le_mul_right
        (eLpNorm_comp_add_sub_le_two_mul hf₀.aestronglyMeasurable le_rfl _) _
    have hbound_fin : ∫⁻ y : E, bound y ∂volume ≠ ∞ := by
      have heq : ∫⁻ y : E, bound y ∂volume =
          eLpNorm η 1 volume * (2 * eLpNorm f₀ 1 volume) := by
        rw [eLpNorm_one_eq_lintegral_eNorm η.integrable.aestronglyMeasurable,
          lintegral_mul_const _ η.continuous.measurable.eNorm]
      rw [heq]
      exact ENNReal.mul_ne_top (η.eLpNorm_lt_top 1 volume).ne
        (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (memLp_one_iff_integrable.2 hf₀).eLpNorm_lt_top.ne)
    have hpt_tend : ∀ y : E, Tendsto (fun n : ℕ ↦
        ‖η y‖ₑ * eLpNorm (fun x : E ↦ f₀ (x + -(t n • y)) - f₀ x) 1 volume) atTop (𝓝 0) := by
      intro y
      have ht0 : Tendsto (fun n : ℕ ↦ -(t n • y)) atTop (𝓝 0) := by
        simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const y).neg
      have hlp := ((memLp_one_iff_integrable.2 hf₀).tendsto_eLpNorm_comp_add_sub
        le_rfl ENNReal.one_ne_top).comp ht0
      simpa only [Function.comp_def, mul_zero] using
        ENNReal.Tendsto.const_mul hlp (Or.inr eNorm_ne_top)
    simpa only [lintegral_zero] using tendsto_lintegral_of_dominated_convergence bound hR_meas
      (fun n ↦ .of_forall (hR_le n)) hbound_fin (.of_forall hpt_tend)
  have hsum_tend : Tendsto (fun n : ℕ ↦ eRadialHardyNorm η f₀ + R n) atTop
      (𝓝 (eRadialHardyNorm η f₀)) := by
    simpa only [add_zero] using tendsto_const_nhds.add hR_tend
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds hsum_tend hle_n

/-- Explicit $L^1$ norm bound $\lVert f \rVert_{L^1} \le
\lVert \int_E \eta \rVert_{\mathrm{e}}^{-1}\,\lVert f \rVert_{H^1_\eta}$ when $\int_E \eta \ne 0$.
-/
theorem eLpNorm_one_le_inv_enorm_integral_mul_eRadialHardyNorm {η : 𝓢(E, ℂ)}
    (hη : ∫ x : E, η x ≠ 0) {f : E → ℂ} (hf : Integrable f volume) :
    eLpNorm f 1 volume ≤ (‖∫ x : E, η x‖ₑ)⁻¹ * eRadialHardyNorm η f := by
  have h0 : ‖∫ x : E, η x‖ₑ ≠ 0 := eNorm_ne_zero.2 hη
  calc eLpNorm f 1 volume
      = (‖∫ x : E, η x‖ₑ)⁻¹ * (‖∫ x : E, η x‖ₑ * eLpNorm f 1 volume) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel h0 eNorm_ne_top, one_mul]
    _ ≤ (‖∫ x : E, η x‖ₑ)⁻¹ * eRadialHardyNorm η f :=
        mul_le_mul_right (enorm_integral_mul_eLpNorm_one_le_eRadialHardyNorm η hf) _

end GeneralDim

section RealCancellation

/-- Zero-mean cancellation on `ℝ`: if `η : 𝓢(ℝ, ℂ)` has `∫ x : ℝ, η x ≠ 0`, then every function
`f ∈ MemRadialHardy η` satisfies `∫ x : ℝ, f x = 0`. -/
theorem MemRadialHardy.integral_eq_zero_real {η : 𝓢(ℝ, ℂ)} (hη : ∫ x : ℝ, η x ≠ 0) {f : ℝ → ℂ}
    (hf : MemRadialHardy η f) : ∫ x : ℝ, f x = 0 := by
  by_contra hc
  set c : ℂ := ∫ y : ℝ, f y
  have hex_u : ∃ u₀ : ℝ, u₀ ≠ 0 ∧ η u₀ ≠ 0 := by
    by_contra! hall
    have hae : (η : ℝ → ℂ) =ᵐ[volume] 0 := by
      filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with x hx
      exact hall x hx
    exact hη ((integral_congr_ae hae).trans (integral_zero ℝ ℂ))
  obtain ⟨u₀, hu₀, hηu₀⟩ := hex_u
  have hprod_ne : c * η u₀ ≠ 0 := mul_ne_zero hc hηu₀
  let δ : ℝ := ‖c * η u₀‖ / 2
  have hδ_pos : 0 < δ := half_pos (norm_pos_iff.2 hprod_ne)
  have htend_int : Tendsto (fun t : ℝ ↦ ∫ y : ℝ, f y * η (u₀ - y / t)) atTop (𝓝 (c * η u₀)) := by
    let B : ℝ := SchwartzMap.seminorm ℝ 0 0 η
    have hmeas : ∀ᶠ t : ℝ in atTop,
        AEStronglyMeasurable (fun y : ℝ ↦ f y * η (u₀ - y / t)) volume :=
      .of_forall fun t ↦ hf.1.aestronglyMeasurable.mul
        (η.continuous.comp (continuous_const.sub (continuous_id.div_const t))).aestronglyMeasurable
    have hbound : ∀ᶠ t : ℝ in atTop, ∀ᵐ y : ℝ ∂volume,
        ‖f y * η (u₀ - y / t)‖ ≤ ‖f y‖ * B :=
      .of_forall fun t ↦ .of_forall fun y ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (η.norm_le_seminorm ℝ _) (norm_nonneg _)
    have hlim : ∀ᵐ y : ℝ ∂volume,
        Tendsto (fun t : ℝ ↦ f y * η (u₀ - y / t)) atTop (𝓝 (f y * η u₀)) :=
      .of_forall fun y ↦ tendsto_const_nhds.mul <| η.continuous.continuousAt.tendsto.comp <| by
        simpa only [id_eq, sub_zero] using
          tendsto_const_nhds.sub ((tendsto_const_nhds (x := y)).div_atTop tendsto_id)
    simpa only [integral_mul_const, c] using
      tendsto_integral_filter_of_dominated_convergence (fun y ↦ ‖f y‖ * B) hmeas hbound
        (hf.1.norm.mul_const B) hlim
  have htend_norm : Tendsto (fun t : ℝ ↦ ‖∫ y : ℝ, f y * η (u₀ - y / t)‖) atTop
      (𝓝 ‖c * η u₀‖) := htend_int.norm
  obtain ⟨T₁, hT₁⟩ := (Metric.tendsto_atTop.1 htend_norm) δ hδ_pos
  let T₀ : ℝ := max T₁ 1
  have hT₀_pos : 0 < T₀ := zero_lt_one.trans_le (le_max_right T₁ 1)
  have hlower : ∀ t ∈ Ioi T₀, ENNReal.ofReal (δ / t) ≤ radialMaximal η f (u₀ • t) := by
    intro t ht
    have ht_pos : 0 < t := hT₀_pos.trans ht
    have ht_ge : T₁ ≤ t := (le_max_left T₁ 1).trans ht.le
    have hident : (t : ℂ) * (f ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] η.dilateL1 t) (u₀ • t) =
        ∫ y : ℝ, f y * η (u₀ - y / t) := by
      rw [conv_mul_apply, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only
      rw [SchwartzMap.dilateL1_real_of_pos η ht_pos, smul_eq_mul]
      have hdiv : (u₀ * t - y) / t = u₀ - y / t := by
        rw [sub_div, mul_div_cancel_right₀ u₀ ht_pos.ne']
      rw [hdiv]
      calc (t : ℂ) * (f y * (((1 / t : ℝ) : ℂ) * η (u₀ - y / t)))
          = f y * (((t : ℂ) * ((1 / t : ℝ) : ℂ)) * η (u₀ - y / t)) := by ring
        _ = f y * η (u₀ - y / t) := by
          have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht_pos.ne'
          simp [one_div, htC]
    have hnorm_ge :
        δ ≤ t * ‖(f ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] η.dilateL1 t) (u₀ • t)‖ := by
      have hdist := hT₁ t ht_ge
      rw [Real.dist_eq, ← hident, norm_mul, Complex.norm_of_nonneg ht_pos.le] at hdist
      have hsub_lt := (abs_sub_lt_iff.1 hdist).2
      dsimp only [δ] at hsub_lt ⊢
      linarith
    have hdiv_le : δ / t ≤ ‖(f ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] η.dilateL1 t) (u₀ • t)‖ :=
      (div_le_iff₀' ht_pos).2 hnorm_ge
    exact (ENNReal.ofReal_le_ofReal hdiv_le).trans ((ofReal_norm _).le.trans
      (le_radialMaximal η f ht_pos (u₀ • t)))
  have hscaled_lt : ∫⁻ t : ℝ, radialMaximal η f (u₀ • t) ∂volume < ∞ := by
    have hm := measurable_radialMaximal η hf.1
    calc ∫⁻ t : ℝ, radialMaximal η f (u₀ • t) ∂volume
        = ∫⁻ x : ℝ, radialMaximal η f x ∂Measure.map (u₀ • ·) volume :=
          (lintegral_map hm (measurable_const_smul u₀)).symm
      _ = ENNReal.ofReal |(u₀ ^ Module.finrank ℝ ℝ)⁻¹| * eRadialHardyNorm η f := by
          rw [Measure.map_addHaar_smul volume hu₀, lintegral_smul_measure, smul_eq_mul,
            eRadialHardyNorm_def]
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2
  have hdiv_fin : ∫⁻ t in Ioi T₀, ENNReal.ofReal (δ / t) ∂volume < ∞ :=
    (setLIntegral_mono' measurableSet_Ioi hlower).trans_lt
      ((setLIntegral_le_lintegral _ _).trans_lt hscaled_lt)
  have hint_inv : IntegrableOn (fun t : ℝ ↦ t⁻¹) (Ioi T₀) volume := by
    refine ⟨measurable_inv.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hm_div : Measurable (fun t : ℝ ↦ ENNReal.ofReal (δ / t)) :=
      ENNReal.measurable_ofReal.comp (measurable_const.div measurable_id)
    have heq : ∫⁻ t in Ioi T₀, ‖t⁻¹‖ₑ ∂volume =
        ENNReal.ofReal δ⁻¹ * ∫⁻ t in Ioi T₀, ENNReal.ofReal (δ / t) ∂volume := by
      rw [← lintegral_const_mul (ENNReal.ofReal δ⁻¹) hm_div]
      refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      have ht_pos : 0 < t := hT₀_pos.trans ht
      have hcancel_δ : δ⁻¹ * (δ / t) = t⁻¹ := by field_simp [hδ_pos.ne']
      rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (inv_pos.2 ht_pos),
        ← ENNReal.ofReal_mul (inv_nonneg.2 hδ_pos.le), hcancel_δ]
    rw [heq]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hdiv_fin
  exact not_integrableOn_Ioi_inv hint_inv

/-- Contrapositive of one-dimensional cancellation: if `∫ x : ℝ, η x ≠ 0` and `∫ x : ℝ, f x ≠ 0`,
then `¬ MemRadialHardy η f`. -/
theorem not_memRadialHardy_of_integral_ne_zero_real {η : 𝓢(ℝ, ℂ)} (hη : ∫ x : ℝ, η x ≠ 0)
    {f : ℝ → ℂ} (hf : ∫ x : ℝ, f x ≠ 0) : ¬ MemRadialHardy η f :=
  fun hmem ↦ hf (hmem.integral_eq_zero_real hη)

end RealCancellation

end ApproximateIdentityAndCancellation

/-! ### 4. Banach Space Structure of `RadialHardySpace` (`thm:ha-radial-hardy-banach`) -/

section BanachSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The Fefferman–Stein real-variable radial maximal Hardy space `H¹_η(E)` associated with an
admissible Schwartz kernel `η : 𝓢(E, ℂ)` (`hη : ∫ x : E, η x ≠ 0`), realized as the subtype of
`Lp ℂ 1 (volume : Measure E)` of equivalence classes with `eRadialHardyNorm η f < ∞`, equipped with
the radial maximal norm `‖f‖ = (eRadialHardyNorm η f).toReal`. -/
structure RadialHardySpace (η : 𝓢(E, ℂ)) (hη : ∫ x : E, η x ≠ 0) where
  /-- The underlying `L¹` equivalence class in `Lp ℂ 1 (volume : Measure E)`. -/
  toLp : Lp ℂ 1 (volume : Measure E)
  /-- Finiteness of the extended radial Hardy norm of `toLp`. -/
  eRadialHardyNorm_lt_top : eRadialHardyNorm η toLp < ∞

namespace RadialHardySpace
variable {η : 𝓢(E, ℂ)} {hη : ∫ x : E, η x ≠ 0}

/-- Coercion of an element of `RadialHardySpace η hη` to `Lp ℂ 1 (volume : Measure E)`. -/
instance instCoeLp : CoeOut (RadialHardySpace η hη) (Lp ℂ 1 (volume : Measure E)) :=
  ⟨RadialHardySpace.toLp⟩

/-- Function coercion of `RadialHardySpace η hη` to `E → ℂ` via its `L¹` representative. -/
noncomputable instance instCoeFun : CoeFun (RadialHardySpace η hη) (fun _ ↦ E → ℂ) :=
  ⟨fun f ↦ (f.toLp : E → ℂ)⟩

@[ext]
theorem ext {f g : RadialHardySpace η hη}
    (h : (f : Lp ℂ 1 (volume : Measure E)) = (g : Lp ℂ 1 (volume : Measure E))) : f = g := by
  cases f; cases g; cases h; rfl

/-- Every `f : RadialHardySpace η hη` is Bochner integrable on `E`. -/
theorem integrable (f : RadialHardySpace η hη) : Integrable f volume :=
  L1.integrable_coeFn f.toLp

/-- Every `f : RadialHardySpace η hη` satisfies `MemRadialHardy η f`. -/
theorem memRadialHardy (f : RadialHardySpace η hη) : MemRadialHardy η f :=
  ⟨f.integrable, f.eRadialHardyNorm_lt_top⟩

end RadialHardySpace

/-- Lift a function `f : E → ℂ` satisfying `MemRadialHardy η f` to `RadialHardySpace η hη`. -/
noncomputable def MemRadialHardy.toRadialHardySpace {η : 𝓢(E, ℂ)} (hη : ∫ x : E, η x ≠ 0)
    {f : E → ℂ} (hf : MemRadialHardy η f) : RadialHardySpace η hη :=
  ⟨hf.integrable.toL1 f,
    (eRadialHardyNorm_congr_ae η hf.integrable.coeFn_toL1).trans_lt hf.eRadialHardyNorm_lt_top⟩

namespace RadialHardySpace
variable {η : 𝓢(E, ℂ)} {hη : ∫ x : E, η x ≠ 0}

@[simp]
theorem toLp_toRadialHardySpace {f : E → ℂ} (hf : MemRadialHardy η f) :
    (hf.toRadialHardySpace hη).toLp = hf.integrable.toL1 f := rfl

/-- Almost-everywhere representative of `hf.toRadialHardySpace hη`. -/
theorem coeFn_toRadialHardySpace {f : E → ℂ} (hf : MemRadialHardy η f) :
    (hf.toRadialHardySpace hη : E → ℂ) =ᵐ[volume] f :=
  hf.integrable.coeFn_toL1

/-- Zero element of `RadialHardySpace η hη`. -/
noncomputable instance instZero : Zero (RadialHardySpace η hη) :=
  ⟨⟨0, by
    rw [eRadialHardyNorm_congr_ae η (Lp.coeFn_zero ℂ 1 (volume : Measure E)), eRadialHardyNorm_zero]
    exact ENNReal.zero_lt_top⟩⟩

/-- Addition on `RadialHardySpace η hη`. -/
noncomputable instance instAdd : Add (RadialHardySpace η hη) :=
  ⟨fun f g ↦ ⟨f.toLp + g.toLp,
    (eRadialHardyNorm_congr_ae η (Lp.coeFn_add f.toLp g.toLp)).trans_lt
      (f.memRadialHardy.add g.memRadialHardy).eRadialHardyNorm_lt_top⟩⟩

/-- Negation on `RadialHardySpace η hη`. -/
noncomputable instance instNeg : Neg (RadialHardySpace η hη) :=
  ⟨fun f ↦ ⟨-f.toLp,
    (eRadialHardyNorm_congr_ae η (Lp.coeFn_neg f.toLp)).trans_lt
      f.memRadialHardy.neg.eRadialHardyNorm_lt_top⟩⟩

/-- Subtraction on `RadialHardySpace η hη`. -/
noncomputable instance instSub : Sub (RadialHardySpace η hη) :=
  ⟨fun f g ↦ ⟨f.toLp - g.toLp,
    (eRadialHardyNorm_congr_ae η (Lp.coeFn_sub f.toLp g.toLp)).trans_lt
      (f.memRadialHardy.sub g.memRadialHardy).eRadialHardyNorm_lt_top⟩⟩

/-- Real scalar multiplication on `RadialHardySpace η hη`. -/
noncomputable instance instSMulReal : SMul ℝ (RadialHardySpace η hη) :=
  ⟨fun c f ↦ ⟨c • f.toLp,
    (eRadialHardyNorm_congr_ae η (Lp.coeFn_smul c f.toLp)).trans_lt
      (f.memRadialHardy.const_smul c).eRadialHardyNorm_lt_top⟩⟩

/-- Complex scalar multiplication on `RadialHardySpace η hη`. -/
noncomputable instance instSMulComplex : SMul ℂ (RadialHardySpace η hη) :=
  ⟨fun c f ↦ ⟨c • f.toLp,
    (eRadialHardyNorm_congr_ae η (Lp.coeFn_smul c f.toLp)).trans_lt
      (f.memRadialHardy.const_smul c).eRadialHardyNorm_lt_top⟩⟩

@[simp]
theorem toLp_zero : (0 : RadialHardySpace η hη).toLp = 0 := rfl

@[simp]
theorem toLp_add (f g : RadialHardySpace η hη) : (f + g).toLp = f.toLp + g.toLp := rfl

@[simp]
theorem toLp_neg (f : RadialHardySpace η hη) : (-f).toLp = -f.toLp := rfl

@[simp]
theorem toLp_sub (f g : RadialHardySpace η hη) : (f - g).toLp = f.toLp - g.toLp := rfl

@[simp]
theorem toLp_smul_real (c : ℝ) (f : RadialHardySpace η hη) :
    (c • f).toLp = c • f.toLp := rfl

@[simp]
theorem toLp_smul (c : ℂ) (f : RadialHardySpace η hη) :
    (c • f).toLp = c • f.toLp := rfl

/-- Almost-everywhere evaluation of `0 : RadialHardySpace η hη`. -/
theorem coeFn_zero : ((0 : RadialHardySpace η hη) : E → ℂ) =ᵐ[volume] (0 : E → ℂ) :=
  Lp.coeFn_zero ℂ 1 (volume : Measure E)

/-- Almost-everywhere evaluation of `f + g` in `RadialHardySpace η hη`. -/
theorem coeFn_add (f g : RadialHardySpace η hη) :
    ((f + g : RadialHardySpace η hη) : E → ℂ) =ᵐ[volume] (f : E → ℂ) + (g : E → ℂ) :=
  Lp.coeFn_add f.toLp g.toLp

/-- Almost-everywhere evaluation of `-f` in `RadialHardySpace η hη`. -/
theorem coeFn_neg (f : RadialHardySpace η hη) :
    ((-f : RadialHardySpace η hη) : E → ℂ) =ᵐ[volume] -(f : E → ℂ) :=
  Lp.coeFn_neg f.toLp

/-- Almost-everywhere evaluation of `f - g` in `RadialHardySpace η hη`. -/
theorem coeFn_sub (f g : RadialHardySpace η hη) :
    ((f - g : RadialHardySpace η hη) : E → ℂ) =ᵐ[volume] (f : E → ℂ) - (g : E → ℂ) :=
  Lp.coeFn_sub f.toLp g.toLp

/-- Almost-everywhere evaluation of `c • f` (`c : ℝ`) in `RadialHardySpace η hη`. -/
theorem coeFn_smul_real (c : ℝ) (f : RadialHardySpace η hη) :
    ((c • f : RadialHardySpace η hη) : E → ℂ) =ᵐ[volume] c • (f : E → ℂ) :=
  Lp.coeFn_smul c f.toLp

/-- Almost-everywhere evaluation of `c • f` (`c : ℂ`) in `RadialHardySpace η hη`. -/
theorem coeFn_smul (c : ℂ) (f : RadialHardySpace η hη) :
    ((c • f : RadialHardySpace η hη) : E → ℂ) =ᵐ[volume] c • (f : E → ℂ) :=
  Lp.coeFn_smul c f.toLp

/-- Additive commutative group structure on `RadialHardySpace η hη`. -/
noncomputable instance instAddCommGroup : AddCommGroup (RadialHardySpace η hη) where
  add_assoc a b c := ext (add_assoc a.toLp b.toLp c.toLp)
  zero_add a := ext (zero_add a.toLp)
  add_zero a := ext (add_zero a.toLp)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := ext (neg_add_cancel a.toLp)
  add_comm a b := ext (add_comm a.toLp b.toLp)
  sub_eq_add_neg a b := ext (sub_eq_add_neg a.toLp b.toLp)

/-- Real module structure on `RadialHardySpace η hη`. -/
noncomputable instance instModuleReal : Module ℝ (RadialHardySpace η hη) where
  one_smul f := ext (one_smul ℝ f.toLp)
  mul_smul a b f := ext (mul_smul a b f.toLp)
  smul_zero a := ext (smul_zero a)
  smul_add a f g := ext (smul_add a f.toLp g.toLp)
  add_smul a b f := ext (add_smul a b f.toLp)
  zero_smul f := ext (zero_smul ℝ f.toLp)

/-- Complex module structure on `RadialHardySpace η hη`. -/
noncomputable instance instModuleComplex : Module ℂ (RadialHardySpace η hη) where
  one_smul f := ext (one_smul ℂ f.toLp)
  mul_smul a b f := ext (mul_smul a b f.toLp)
  smul_zero a := ext (smul_zero a)
  smul_add a f g := ext (smul_add a f.toLp g.toLp)
  add_smul a b f := ext (add_smul a b f.toLp)
  zero_smul f := ext (zero_smul ℂ f.toLp)

/-- Scalar tower compatibility between `ℝ` and `ℂ` on `RadialHardySpace η hη`. -/
instance instIsScalarTowerRealComplex : IsScalarTower ℝ ℂ (RadialHardySpace η hη) where
  smul_assoc r c f := ext (smul_assoc r c f.toLp)

/-- Commuting scalar actions of `ℝ` and `ℂ` on `RadialHardySpace η hη`. -/
instance instSMulCommClassRealComplex : SMulCommClass ℝ ℂ (RadialHardySpace η hη) where
  smul_comm r c f := ext (smul_comm r c f.toLp)

/-- Radial maximal norm on `RadialHardySpace η hη`. -/
noncomputable instance instNorm : Norm (RadialHardySpace η hη) :=
  ⟨fun f ↦ (eRadialHardyNorm η f).toReal⟩

theorem norm_def (f : RadialHardySpace η hη) : ‖f‖ = (eRadialHardyNorm η f).toReal := rfl

private lemma ofReal_norm_eq (f : RadialHardySpace η hη) :
    ENNReal.ofReal ‖f‖ = eRadialHardyNorm η f :=
  ENNReal.ofReal_toReal f.eRadialHardyNorm_lt_top.ne

/-- Continuous $L^1$ norm bound $\lVert f \rVert_{L^1} \le \lVert \int_E \eta \rVert^{-1}
\lVert f \rVert_{H^1_\eta}$ on `RadialHardySpace η hη`. -/
theorem norm_Lp_one_le (f : RadialHardySpace η hη) :
    ‖(f : Lp ℂ 1 (volume : Measure E))‖ ≤ ‖∫ x : E, η x‖⁻¹ * ‖f‖ := by
  have h0 : ‖∫ x : E, η x‖ₑ ≠ 0 := eNorm_ne_zero.2 hη
  have hle := eLpNorm_one_le_inv_enorm_integral_mul_eRadialHardyNorm hη f.integrable
  have hfin : (‖∫ x : E, η x‖ₑ)⁻¹ * eRadialHardyNorm η f ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 h0) f.eRadialHardyNorm_lt_top.ne
  rw [Lp.norm_def, norm_def]
  refine (ENNReal.toReal_mono hfin hle).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, toReal_eNorm]

private lemma norm_add_le_aux (f g : RadialHardySpace η hη) : ‖f + g‖ ≤ ‖f‖ + ‖g‖ := by
  rw [norm_def, norm_def, norm_def, eRadialHardyNorm_congr_ae η (coeFn_add f g)]
  exact (ENNReal.toReal_mono
    (ENNReal.add_ne_top.2 ⟨f.eRadialHardyNorm_lt_top.ne, g.eRadialHardyNorm_lt_top.ne⟩)
    (eRadialHardyNorm_add_le η f.integrable g.integrable)).trans_eq
    (ENNReal.toReal_add f.eRadialHardyNorm_lt_top.ne g.eRadialHardyNorm_lt_top.ne)

/-- Normed additive commutative group structure on `RadialHardySpace η hη`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (RadialHardySpace η hη) :=
  { instAddCommGroup with
    norm := Norm.norm
    dist f g := ‖f - g‖
    dist_self f := by
      rw [sub_self, norm_def, eRadialHardyNorm_congr_ae η coeFn_zero, eRadialHardyNorm_zero,
        ENNReal.toReal_zero]
    dist_comm f g := by
      have h : g - f = -(f - g) := (neg_sub f g).symm
      rw [h, norm_def, norm_def, eRadialHardyNorm_congr_ae η (coeFn_neg _), eRadialHardyNorm_neg]
    dist_triangle f g h := by
      have heq : f - h = (f - g) + (g - h) := by abel
      rw [heq]
      exact norm_add_le_aux _ _
    dist_eq f g := by
      have h : -f + g = -(f - g) := by abel
      rw [h, norm_def, norm_def, eRadialHardyNorm_congr_ae η (coeFn_neg _), eRadialHardyNorm_neg]
    eq_of_dist_eq_zero := fun {f g} h0 ↦ by
      have hlp : ‖(f - g).toLp‖ ≤ 0 := by
        simpa [h0] using norm_Lp_one_le (f - g)
      have hz : (f - g).toLp = 0 := norm_eq_zero.1 (le_antisymm hlp (norm_nonneg _))
      rw [toLp_sub, sub_eq_zero] at hz
      exact ext hz }

@[simp]
theorem enorm_def (f : RadialHardySpace η hη) : ‖f‖ₑ = eRadialHardyNorm η f := by
  rw [← ofReal_norm, ofReal_norm_eq]

theorem enorm_toRadialHardySpace {f : E → ℂ} (hf : MemRadialHardy η f) :
    ‖hf.toRadialHardySpace hη‖ₑ = eRadialHardyNorm η f := by
  rw [enorm_def, eRadialHardyNorm_congr_ae η (coeFn_toRadialHardySpace hf)]

@[simp]
theorem norm_toRadialHardySpace {f : E → ℂ} (hf : MemRadialHardy η f) :
    ‖hf.toRadialHardySpace hη‖ = (eRadialHardyNorm η f).toReal := by
  rw [norm_def, eRadialHardyNorm_congr_ae η (coeFn_toRadialHardySpace hf)]

/-- Real normed space structure on `RadialHardySpace η hη`. -/
noncomputable instance instNormedSpaceReal : NormedSpace ℝ (RadialHardySpace η hη) :=
  { instModuleReal with
    norm_smul_le c f := by
      rw [norm_def, norm_def, eRadialHardyNorm_congr_ae η (coeFn_smul_real c f),
        eRadialHardyNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm] }

/-- Complex normed space structure on `RadialHardySpace η hη`. -/
noncomputable instance instNormedSpaceComplex : NormedSpace ℂ (RadialHardySpace η hη) :=
  { instModuleComplex with
    norm_smul_le c f := by
      rw [norm_def, norm_def, eRadialHardyNorm_congr_ae η (coeFn_smul c f),
        eRadialHardyNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm] }

/-- Continuous `ℂ`-linear inclusion `RadialHardySpace η hη →L[ℂ] Lp ℂ 1 (volume : Measure E)`. -/
noncomputable def toLpOneCLM : RadialHardySpace η hη →L[ℂ] Lp ℂ 1 (volume : Measure E) :=
  LinearMap.mkContinuous
    { toFun := RadialHardySpace.toLp
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    ‖∫ x : E, η x‖⁻¹ norm_Lp_one_le

@[simp]
theorem toLpOneCLM_apply (f : RadialHardySpace η hη) :
    toLpOneCLM f = (f : Lp ℂ 1 (volume : Measure E)) := rfl

/-- Bochner integrability of `x ↦ (radialMaximal η f x).toReal` for `f : RadialHardySpace η hη`. -/
theorem integrable_toReal_radialMaximal (f : RadialHardySpace η hη) :
    Integrable (fun x : E ↦ (radialMaximal η f x).toReal) volume :=
  integrable_toReal_of_lintegral_ne_top (measurable_radialMaximal η f.integrable).aemeasurable
    f.eRadialHardyNorm_lt_top.ne

/-- Bochner integral representation of the norm on `RadialHardySpace η hη`:
`‖f‖ = ∫ x : E, (radialMaximal η f x).toReal`. -/
theorem norm_eq_integral (f : RadialHardySpace η hη) :
    ‖f‖ = ∫ x : E, (radialMaximal η f x).toReal := by
  have hm := measurable_radialMaximal η f.integrable
  rw [norm_def, eRadialHardyNorm_def,
    integral_toReal hm.aemeasurable (ae_lt_top hm f.eRadialHardyNorm_lt_top.ne)]

private lemma conv_sub_dilateL1 {f g : E → ℂ} (hf : Integrable f volume)
    (hg : Integrable g volume) (t : ℝ) (x : E) :
    ((f - g) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] η.dilateL1 t) x =
      (f ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] η.dilateL1 t) x -
        (g ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] η.dilateL1 t) x := by
  have h1 := (convolutionExists_dilateL1 η hf t x).integrable
  have h2 := (convolutionExists_dilateL1 η hg t x).integrable
  simp only [ContinuousLinearMap.mul_apply'] at h1 h2
  simp only [conv_mul_apply, Pi.sub_apply, sub_mul, integral_sub h1 h2]

/-- Completeness of `RadialHardySpace η hη` (Banach space structure). -/
noncomputable instance instCompleteSpace : CompleteSpace (RadialHardySpace η hη) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hu_lp : CauchySeq (fun n ↦ (u n : Lp ℂ 1 (volume : Measure E))) :=
    toLpOneCLM.uniformContinuous.comp_cauchySeq hu
  obtain ⟨g₀, hg₀⟩ := cauchySeq_tendsto_of_complete hu_lp
  have hconv_tend : ∀ (m : ℕ) (t : ℝ) (x : E),
      Tendsto (fun n : ℕ ↦
        ‖(((u m : E → ℂ) - (u n : E → ℂ)) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume]
          η.dilateL1 t) x‖ₑ)
        atTop (𝓝 ‖(((u m : E → ℂ) - (g₀ : E → ℂ)) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume]
          η.dilateL1 t) x‖ₑ) := by
    intro m t x
    obtain ⟨C, _, hC⟩ := η.exists_norm_dilateL1_le t
    have hdiff_tend : Tendsto (fun n : ℕ ↦
        (((u m : E → ℂ) - (u n : E → ℂ)) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] η.dilateL1 t) x -
          (((u m : E → ℂ) - (g₀ : E → ℂ)) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume]
            η.dilateL1 t) x) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun n : ℕ ↦ C * ‖(u n : Lp ℂ 1 (volume : Measure E)) - g₀‖)
        (fun n ↦ ?_) ?_
      · have hg₀_int : Integrable (g₀ : E → ℂ) volume := L1.integrable_coeFn g₀
        have halg : (((u m : E → ℂ) - (u n : E → ℂ)) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume]
              η.dilateL1 t) x -
            (((u m : E → ℂ) - (g₀ : E → ℂ)) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume]
              η.dilateL1 t) x =
            (((g₀ : E → ℂ) - (u n : E → ℂ)) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume]
              η.dilateL1 t) x := by
          rw [conv_sub_dilateL1 (u m).integrable (u n).integrable,
            conv_sub_dilateL1 (u m).integrable hg₀_int,
            conv_sub_dilateL1 hg₀_int (u n).integrable]
          abel
        rw [halg, conv_mul_apply]
        have hlp_norm : ‖(u n : Lp ℂ 1 (volume : Measure E)) - g₀‖ =
            ∫ y : E, ‖(g₀ : E → ℂ) y - (u n : E → ℂ) y‖ := by
          rw [norm_sub_rev, L1.norm_eq_integral_norm]
          exact integral_congr_ae ((Lp.coeFn_sub g₀ (u n).toLp).fun_comp norm)
        rw [hlp_norm, mul_comm, ← integral_mul_const]
        exact norm_integral_le_of_norm_le ((hg₀_int.sub (u n).integrable).norm.mul_const C)
          (.of_forall fun y ↦ by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _))
      · simpa only [mul_zero] using
          tendsto_const_nhds.mul (tendsto_iff_norm_sub_tendsto_zero.1 hg₀)
    have hc := hdiff_tend.add_const
      (((u m : E → ℂ) - (g₀ : E → ℂ)) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] η.dilateL1 t <| x)
    rw [zero_add] at hc
    replace hc := hc.congr fun n ↦ sub_add_cancel _ _
    exact (continuous_eNorm.tendsto _).comp hc
  have hfatou : ∀ m : ℕ, eRadialHardyNorm η ((u m : E → ℂ) - (g₀ : E → ℂ)) ≤
      liminf (fun n : ℕ ↦ ‖u m - u n‖ₑ) atTop := by
    intro m
    have hpt : ∀ x : E, radialMaximal η ((u m : E → ℂ) - (g₀ : E → ℂ)) x ≤
        liminf (fun n : ℕ ↦ radialMaximal η ((u m : E → ℂ) - (u n : E → ℂ)) x) atTop := by
      intro x
      rw [radialMaximal_le_iff]
      intro t ht
      rw [← (hconv_tend m t x).liminf_eq]
      exact liminf_le_liminf (.of_forall fun n ↦ le_radialMaximal η _ ht x)
    calc eRadialHardyNorm η ((u m : E → ℂ) - (g₀ : E → ℂ))
        ≤ ∫⁻ x : E, liminf (fun n : ℕ ↦
            radialMaximal η ((u m : E → ℂ) - (u n : E → ℂ)) x) atTop ∂volume :=
          lintegral_mono hpt
      _ ≤ liminf (fun n : ℕ ↦
            eRadialHardyNorm η ((u m : E → ℂ) - (u n : E → ℂ))) atTop :=
          lintegral_liminf_le fun n ↦
            measurable_radialMaximal η ((u m).integrable.sub (u n).integrable)
      _ = liminf (fun n : ℕ ↦ ‖u m - u n‖ₑ) atTop := by
          refine Filter.liminf_congr (.of_forall fun n ↦ ?_)
          rw [enorm_def, eRadialHardyNorm_congr_ae η (coeFn_sub (u m) (u n))]
  obtain ⟨M, hM⟩ := (Metric.cauchySeq_iff.1 hu) 1 zero_lt_one
  have hM_fin : eRadialHardyNorm η ((u M : E → ℂ) - (g₀ : E → ℂ)) < ∞ := by
    have hlim_le : liminf (fun n : ℕ ↦ ‖u M - u n‖ₑ) atTop ≤ 1 := by
      refine liminf_le_of_frequently_le' (Filter.Eventually.frequently ?_)
      filter_upwards [eventually_ge_atTop M] with n hn
      have hd := (hM M le_rfl n hn).le
      rw [dist_eq_norm] at hd
      simpa only [← ofReal_norm, ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hd
    exact (hfatou M).trans_lt (hlim_le.trans_lt ENNReal.one_lt_top)
  have hg₀_fin : eRadialHardyNorm η g₀ < ∞ := by
    have halg : (g₀ : E → ℂ) = (u M : E → ℂ) - ((u M : E → ℂ) - (g₀ : E → ℂ)) := by
      ext x; simp
    rw [halg]
    exact (eRadialHardyNorm_sub_le η (u M).integrable
      ((u M).integrable.sub (L1.integrable_coeFn g₀))).trans_lt
      (ENNReal.add_lt_top.2 ⟨(u M).eRadialHardyNorm_lt_top, hM_fin⟩)
  let g : RadialHardySpace η hη := ⟨g₀, hg₀_fin⟩
  refine ⟨g, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := (Metric.cauchySeq_iff.1 hu) (ε / 2) (half_pos hε)
  refine ⟨N, fun m hm ↦ ?_⟩
  have hlim_le : liminf (fun n : ℕ ↦ ‖u m - u n‖ₑ) atTop ≤ ENNReal.ofReal (ε / 2) := by
    refine liminf_le_of_frequently_le' (Filter.Eventually.frequently ?_)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hd := (hN m hm n hn).le
    rw [dist_eq_norm] at hd
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hd
  have hle_enorm : ‖u m - g‖ₑ ≤ ENNReal.ofReal (ε / 2) := by
    rw [enorm_def, eRadialHardyNorm_congr_ae η (coeFn_sub (u m) g)]
    exact (hfatou m).trans hlim_le
  rw [dist_eq_norm]
  have hle_real : ‖u m - g‖ ≤ ε / 2 := by
    rw [← ofReal_norm] at hle_enorm
    exact (ENNReal.ofReal_le_ofReal_iff (half_pos hε).le).1 hle_enorm
  exact hle_real.trans_lt (half_lt_self hε)

end RadialHardySpace

end BanachSpace

end MeasureTheory

end

public section

open Filter MeasureTheory Metric Set
open scoped Convolution ENNReal NNReal SchwartzMap Topology

/-! ### 5. One-Dimensional Bounded Compactly Supported Zero-Mean Atoms and Concrete Witnesses
(`prop:ha-radial-hardy-atoms`) -/

namespace MeasureTheory

section RealAtomsAndWitnesses

private lemma norm_dilateL1_sub_le_of_two_mul_lt_abs (η : 𝓢(ℝ, ℂ)) {R x y t : ℝ} (hR : 0 < R)
    (hx : 2 * R < |x|) (hy : y ∈ Icc (-R) R) (ht : 0 < t) :
    ‖η.dilateL1 t (x - y) - η.dilateL1 t x‖ ≤
      (4 * SchwartzMap.seminorm ℝ 2 0 (SchwartzMap.derivCLM ℝ ℂ η) * R) / x ^ 2 := by
  let Cη : ℝ := SchwartzMap.seminorm ℝ 2 0 (SchwartzMap.derivCLM ℝ ℂ η)
  have hCη_nonneg : 0 ≤ Cη := apply_nonneg _ _
  have hderiv_decay : ∀ ξ : ℝ, ξ ^ 2 * ‖deriv η ξ‖ ≤ Cη := fun ξ ↦ by
    have h := SchwartzMap.norm_pow_mul_le_seminorm ℝ (SchwartzMap.derivCLM ℝ ℂ η) 2 ξ
    simpa [Cη, Real.norm_eq_abs, sq_abs] using h
  have hx0 : x ≠ 0 := abs_pos.1 ((by positivity : 0 < 2 * R).trans hx)
  have hy_abs : |y| ≤ R := abs_le.2 hy
  let s : Set ℝ := uIcc ((x - y) / t) (x / t)
  have hξ_lb : ∀ ξ ∈ s, |x| / (2 * t) ≤ |ξ| := by
    intro ξ hξ
    rcases lt_trichotomy x 0 with hxn | rfl | hxp
    · have hx_lt : x < -(2 * R) := by rw [abs_of_neg hxn] at hx; linarith
      have h1 : (x - y) / t ≤ x / (2 * t) := by
        rw [div_le_div_iff₀ ht (by positivity)]; nlinarith [hy.1]
      have h2 : x / t ≤ x / (2 * t) := by
        rw [div_le_div_iff₀ ht (by positivity)]; nlinarith [hxn, ht]
      have hξ_le : ξ ≤ x / (2 * t) := hξ.2.trans (max_le h1 h2)
      have hξ_neg : ξ < 0 := hξ_le.trans_lt (div_neg_of_neg_of_pos hxn (by positivity))
      rw [abs_of_neg hxn, abs_of_neg hξ_neg]
      calc (-x) / (2 * t) = -(x / (2 * t)) := by ring
        _ ≤ -ξ := neg_le_neg hξ_le
    · exact absurd rfl hx0
    · have hx_gt : 2 * R < x := by rwa [abs_of_pos hxp] at hx
      have h1 : x / (2 * t) ≤ (x - y) / t := by
        rw [div_le_div_iff₀ (by positivity) ht]; nlinarith [hy.2]
      have h2 : x / (2 * t) ≤ x / t := by
        rw [div_le_div_iff₀ (by positivity) ht]; nlinarith [hxp, ht]
      have hξ_ge : x / (2 * t) ≤ ξ := (le_min h1 h2).trans hξ.1
      have hξ_pos : 0 < ξ := (div_pos hxp (by positivity)).trans_le hξ_ge
      rwa [abs_of_pos hxp, abs_of_pos hξ_pos]
  have hd_bound : ∀ ξ ∈ s, ‖deriv η ξ‖ ≤ (4 * Cη * t ^ 2) / x ^ 2 := by
    intro ξ hξ
    have hlb := hξ_lb ξ hξ
    have hpos_lb : 0 < |x| / (2 * t) := div_pos (abs_pos.2 hx0) (by positivity)
    have hsq : (|x| / (2 * t)) ^ 2 ≤ ξ ^ 2 := by
      rw [← sq_abs ξ]
      exact sq_le_sq' (by linarith) hlb
    have hξ_sq_pos : 0 < ξ ^ 2 := (sq_pos_of_pos hpos_lb).trans_le hsq
    calc ‖deriv η ξ‖
        ≤ Cη / ξ ^ 2 := (le_div_iff₀' hξ_sq_pos).2 (hderiv_decay ξ)
      _ ≤ Cη / (|x| / (2 * t)) ^ 2 :=
          div_le_div_of_nonneg_left hCη_nonneg (sq_pos_of_pos hpos_lb) hsq
      _ = (4 * Cη * t ^ 2) / x ^ 2 := by
          rw [div_pow, sq_abs]
          field_simp [hx0, ht.ne']
          ring
  have hsub_eta : ‖η ((x - y) / t) - η (x / t)‖ ≤ ((4 * Cη * t ^ 2) / x ^ 2) * (R / t) := by
    have hlip := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
      (fun ξ _ ↦ η.differentiableAt) hd_bound (convex_uIcc _ _) right_mem_uIcc left_mem_uIcc
    refine hlip.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hdiff_eq : (x - y) / t - x / t = -y / t := by ring
    rw [hdiff_eq, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos ht]
    exact div_le_div_of_nonneg_right hy_abs ht.le
  rw [SchwartzMap.dilateL1_real_of_pos η ht, SchwartzMap.dilateL1_real_of_pos η ht, ← mul_sub,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, one_div, abs_of_pos (inv_pos.2 ht)]
  calc t⁻¹ * ‖η ((x - y) / t) - η (x / t)‖
      ≤ t⁻¹ * (((4 * Cη * t ^ 2) / x ^ 2) * (R / t)) :=
        mul_le_mul_of_nonneg_left hsub_eta (inv_nonneg.2 ht.le)
    _ = (4 * Cη * R) / x ^ 2 := by field_simp [ht.ne', hx0]

/-- Every bounded, compactly supported, `volume`-measurable function `a : ℝ → ℂ` with zero
integral belongs to `MemRadialHardy η` for every Schwartz kernel `η : 𝓢(ℝ, ℂ)`. -/
theorem memRadialHardy_of_hasCompactSupport_of_integral_eq_zero (η : 𝓢(ℝ, ℂ)) {a : ℝ → ℂ}
    (ha_meas : AEStronglyMeasurable a volume) (ha_supp : HasCompactSupport a)
    (ha_bdd : ∃ M : ℝ, ∀ x : ℝ, ‖a x‖ ≤ M) (ha_mean : ∫ x : ℝ, a x = 0) :
    MemRadialHardy η a := by
  obtain ⟨M₀, hM₀⟩ := ha_bdd
  let M : ℝ := max M₀ 0
  have hM_nonneg : 0 ≤ M := le_max_right M₀ 0
  have hM : ∀ x : ℝ, ‖a x‖ ≤ M := fun x ↦ (hM₀ x).trans (le_max_left M₀ 0)
  obtain ⟨R₀, hR₀⟩ := Metric.isBounded_iff_subset_closedBall (0 : ℝ) |>.1 ha_supp.isBounded
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := zero_lt_one.trans_le (le_max_right R₀ 1)
  have hsupp_Icc : ∀ y ∉ Icc (-R) R, a y = 0 := by
    intro y hy
    refine image_eq_zero_of_notMem_tsupport fun hyt ↦ hy ?_
    have hyB : y ∈ closedBall (0 : ℝ) R :=
      closedBall_subset_closedBall (le_max_left R₀ 1) (hR₀ hyt)
    simpa [Real.closedBall_eq_Icc] using hyB
  have ha_int : Integrable a volume := by
    have hconst_int : Integrable ((Icc (-R) R).indicator fun _ : ℝ ↦ M) volume :=
      (integrableOn_const (C := M) measure_Icc_lt_top.ne eNorm_ne_top).integrable_indicator
        measurableSet_Icc
    refine hconst_int.mono' ha_meas (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Icc (-R) R
    · simp [hx, hM x]
    · simp [hx, hsupp_Icc x hx]
  refine ⟨ha_int, ?_⟩
  have hnear : ∀ x : ℝ, radialMaximal η a x ≤ ENNReal.ofReal M * eLpNorm η 1 volume := by
    intro x
    rw [radialMaximal_le_iff]
    intro t ht
    rw [conv_mul_swap_apply]
    calc ‖∫ u : ℝ, a (x - u) * η.dilateL1 t u‖ₑ
        ≤ ∫⁻ u : ℝ, ‖a (x - u) * η.dilateL1 t u‖ₑ ∂volume := eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ u : ℝ, ENNReal.ofReal M * ‖η.dilateL1 t u‖ₑ ∂volume :=
          lintegral_mono fun u ↦ by
            rw [eNorm_mul]
            exact mul_le_mul_of_nonneg_right
              ((ofReal_norm _).symm.le.trans (ENNReal.ofReal_le_ofReal (hM _))) zero_le
      _ = ENNReal.ofReal M * eLpNorm (η.dilateL1 t) 1 volume := by
          rw [lintegral_const_mul _ (η.continuous_dilateL1 t).measurable.eNorm,
            eLpNorm_one_eq_lintegral_eNorm (η.integrable_dilateL1 t).aestronglyMeasurable]
      _ = ENNReal.ofReal M * eLpNorm η 1 volume := by rw [η.eLpNorm_dilateL1_one ht.ne']
  let Cη : ℝ := SchwartzMap.seminorm ℝ 2 0 (SchwartzMap.derivCLM ℝ ℂ η)
  have hfar : ∀ x : ℝ, 2 * R < |x| →
      radialMaximal η a x ≤ ENNReal.ofReal ((8 * M * Cη * R ^ 2) * |x| ^ (-2 : ℝ)) := by
    intro x hx
    rw [radialMaximal_le_iff]
    intro t ht
    have hcancel : (a ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] η.dilateL1 t) x =
        ∫ y in Icc (-R) R, a y * (η.dilateL1 t (x - y) - η.dilateL1 t x) := by
      have h1 : ∫ y : ℝ, a y * η.dilateL1 t x = 0 := by
        rw [integral_mul_const, ha_mean, zero_mul]
      have hconv := (convolutionExists_dilateL1 η ha_int t x).integrable
      simp only [ContinuousLinearMap.mul_apply'] at hconv
      have hsub : (a ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] η.dilateL1 t) x =
          ∫ y : ℝ, a y * (η.dilateL1 t (x - y) - η.dilateL1 t x) := by
        rw [conv_mul_apply, ← sub_zero (∫ y : ℝ, a y * η.dilateL1 t (x - y)), ← h1,
          ← integral_sub hconv (ha_int.mul_const _)]
        simp_rw [mul_sub]
      rw [hsub, ← integral_indicator measurableSet_Icc]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      by_cases hy : y ∈ Icc (-R) R <;> simp [hy, hsupp_Icc]
    have hnorm_conv : ‖(a ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] η.dilateL1 t) x‖ ≤
        (8 * M * Cη * R ^ 2) * |x| ^ (-2 : ℝ) := by
      rw [hcancel]
      have h1 : ‖∫ y in Icc (-R) R, a y * (η.dilateL1 t (x - y) - η.dilateL1 t x)‖ ≤
          ∫ y in Icc (-R) R, M * ((4 * Cη * R) / x ^ 2) := by
        refine norm_integral_le_of_norm_le
          (integrableOn_const measure_Icc_lt_top.ne eNorm_ne_top) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
        rw [norm_mul]
        exact mul_le_mul (hM y)
          (norm_dilateL1_sub_le_of_two_mul_lt_abs η hR_pos hx hy ht) (norm_nonneg _) hM_nonneg
      refine h1.trans_eq ?_
      have hpow : |x| ^ (-2 : ℝ) = (x ^ 2)⁻¹ := by
        rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg, zpow_two,
          abs_mul_abs_self, ← sq]
      rw [setIntegral_const, Real.volume_real_Icc, sub_neg_eq_add, ← two_mul,
        max_eq_left (by positivity : 0 ≤ 2 * R), smul_eq_mul, hpow]
      ring
    exact (ofReal_norm _).symm.le.trans (ENNReal.ofReal_le_ofReal hnorm_conv)
  have hcover : (univ : Set ℝ) = Icc (-(2 * R)) (2 * R) ∪ (Ioi (2 * R) ∪ Iio (-(2 * R))) := by
    ext x
    simp only [mem_univ, mem_union, mem_Icc, mem_Ioi, mem_Iio, true_iff]
    rcases lt_or_ge x (-(2 * R)) with h1 | h1
    · exact Or.inr (Or.inr h1)
    · rcases le_or_gt x (2 * R) with h2 | h2
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr (Or.inl h2)
  have hIcc_lt : ∫⁻ x in Icc (-(2 * R)) (2 * R), radialMaximal η a x ∂volume < ∞ := by
    calc ∫⁻ x in Icc (-(2 * R)) (2 * R), radialMaximal η a x ∂volume
        ≤ ∫⁻ _ in Icc (-(2 * R)) (2 * R), (ENNReal.ofReal M * eLpNorm η 1 volume) ∂volume :=
          setLIntegral_mono' measurableSet_Icc fun x _ ↦ hnear x
      _ = (ENNReal.ofReal M * eLpNorm η 1 volume) * volume (Icc (-(2 * R)) (2 * R)) := by
          rw [lintegral_const, Measure.restrict_apply_univ]
      _ < ∞ := ENNReal.mul_lt_top
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (η.eLpNorm_lt_top 1 volume)) measure_Icc_lt_top
  have htail_int : IntegrableOn (fun x : ℝ ↦ (8 * M * Cη * R ^ 2) * x ^ (-2 : ℝ))
      (Ioi (2 * R)) volume :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1)
      (by positivity : 0 < 2 * R)).const_mul _
  have hIoi_lt : ∫⁻ x in Ioi (2 * R), radialMaximal η a x ∂volume < ∞ := by
    calc ∫⁻ x in Ioi (2 * R), radialMaximal η a x ∂volume
        ≤ ∫⁻ x in Ioi (2 * R),
            ENNReal.ofReal ((8 * M * Cη * R ^ 2) * x ^ (-2 : ℝ)) ∂volume :=
          setLIntegral_mono' measurableSet_Ioi fun x hx ↦ by
            have hx_pos : 0 < x := (by positivity : 0 < 2 * R).trans hx
            simpa [abs_of_pos hx_pos] using hfar x (by rwa [abs_of_pos hx_pos])
      _ ≤ ∫⁻ x in Ioi (2 * R), ‖(8 * M * Cη * R ^ 2) * x ^ (-2 : ℝ)‖ₑ ∂volume :=
          lintegral_mono fun x ↦ (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans_eq
            (Real.eNorm_eq_ofReal_abs _).symm
      _ < ∞ := htail_int.2
  have hIio_lt : ∫⁻ x in Iio (-(2 * R)), radialMaximal η a x ∂volume < ∞ := by
    calc ∫⁻ x in Iio (-(2 * R)), radialMaximal η a x ∂volume
        ≤ ∫⁻ x in Iio (-(2 * R)),
            ENNReal.ofReal ((8 * M * Cη * R ^ 2) * (-x) ^ (-2 : ℝ)) ∂volume :=
          setLIntegral_mono' measurableSet_Iio fun x hx ↦ by
            rw [mem_Iio] at hx
            have hx_neg : x < 0 := hx.trans (by linarith)
            simpa [abs_of_neg hx_neg] using hfar x (by rw [abs_of_neg hx_neg]; linarith)
      _ = ∫⁻ u in Ioi (2 * R),
            ENNReal.ofReal ((8 * M * Cη * R ^ 2) * u ^ (-2 : ℝ)) ∂volume := by
          have hpre : Iio (-(2 * R)) = Neg.neg ⁻¹' Ioi (2 * R) := by
            ext x; simp
          rw [hpre]
          exact (Measure.measurePreserving_neg
            (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
              (MeasurableEquiv.neg ℝ).measurableEmbedding
              (fun u : ℝ ↦ ENNReal.ofReal ((8 * M * Cη * R ^ 2) * u ^ (-2 : ℝ))) (Ioi (2 * R))
      _ ≤ ∫⁻ u in Ioi (2 * R), ‖(8 * M * Cη * R ^ 2) * u ^ (-2 : ℝ)‖ₑ ∂volume :=
          lintegral_mono fun u ↦ (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans_eq
            (Real.eNorm_eq_ofReal_abs _).symm
      _ < ∞ := htail_int.2
  rw [eRadialHardyNorm_def, ← setLIntegral_univ, hcover]
  exact (lintegral_union_le _ _ _).trans_lt (ENNReal.add_lt_top.2
    ⟨hIcc_lt, (lintegral_union_le _ _ _).trans_lt (ENNReal.add_lt_top.2 ⟨hIoi_lt, hIio_lt⟩)⟩)

private noncomputable def realBump012 : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, zero_lt_one, one_lt_two⟩

/-- Concrete admissible one-dimensional Schwartz bump `admissibleBumpSchwartz1D : 𝓢(ℝ, ℂ)`,
constructed by lifting a smooth compactly supported bump supported in `[-2, 2]` and equal to `1` on
`[-1, 1]`. -/
noncomputable def admissibleBumpSchwartz1D : 𝓢(ℝ, ℂ) :=
  (realBump012.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp realBump012.contDiff)

/-- Compact support of `admissibleBumpSchwartz1D`. -/
theorem hasCompactSupport_admissibleBumpSchwartz1D :
    HasCompactSupport (admissibleBumpSchwartz1D : ℝ → ℂ) :=
  realBump012.hasCompactSupport.comp_left Complex.ofReal_zero

/-- Non-vanishing integral `∫ x : ℝ, admissibleBumpSchwartz1D x ≠ 0`. -/
theorem integral_admissibleBumpSchwartz1D_ne_zero :
    ∫ x : ℝ, admissibleBumpSchwartz1D x ≠ 0 := by
  have hb_int : Integrable (realBump012 : ℝ → ℝ) volume :=
    realBump012.continuous.integrable_of_hasCompactSupport realBump012.hasCompactSupport
  have hb_pos : 0 < ∫ x : ℝ, realBump012 x := by
    rw [integral_pos_iff_support_of_nonneg realBump012.nonneg' hb_int, realBump012.support_eq]
    exact measure_ball_pos volume (0 : ℝ) realBump012.rOut_pos
  have heq : ∫ x : ℝ, admissibleBumpSchwartz1D x =
      Complex.ofRealCLM (∫ x : ℝ, realBump012 x) :=
    (integral_congr_ae (.of_forall fun _ ↦ rfl)).trans
      (Complex.ofRealCLM.integral_comp_comm hb_int)
  rw [heq, Complex.ofRealCLM_apply]
  exact Complex.ofReal_ne_zero.2 hb_pos.ne'

/-- Membership of the one-dimensional Haar atom `1_{[0, 1)} - 1_{[-1, 0)}` in `MemRadialHardy η`
for every Schwartz kernel `η : 𝓢(ℝ, ℂ)`. -/
theorem memRadialHardy_haarAtom1D (η : 𝓢(ℝ, ℂ)) :
    MemRadialHardy η
      ((Ico (0 : ℝ) 1).indicator (1 : ℝ → ℂ) - (Ico (-1 : ℝ) 0).indicator (1 : ℝ → ℂ)) := by
  have hm : AEStronglyMeasurable
      ((Ico (0 : ℝ) 1).indicator (1 : ℝ → ℂ) -
        (Ico (-1 : ℝ) 0).indicator (1 : ℝ → ℂ)) volume :=
    (aestronglyMeasurable_const.indicator measurableSet_Ico).sub
      (aestronglyMeasurable_const.indicator measurableSet_Ico)
  have hsupp : HasCompactSupport
      ((Ico (0 : ℝ) 1).indicator (1 : ℝ → ℂ) - (Ico (-1 : ℝ) 0).indicator (1 : ℝ → ℂ)) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -1) (b := 1))
      fun x hx ↦ ?_
    by_contra hxI
    apply hx
    have h1 : x ∉ Ico (0 : ℝ) 1 := fun h ↦ hxI ⟨by linarith [h.1], h.2.le⟩
    have h2 : x ∉ Ico (-1 : ℝ) 0 := fun h ↦ hxI ⟨h.1, by linarith [h.2]⟩
    simp [h1, h2]
  have hbdd : ∃ M : ℝ, ∀ x : ℝ,
      ‖((Ico (0 : ℝ) 1).indicator (1 : ℝ → ℂ) -
        (Ico (-1 : ℝ) 0).indicator (1 : ℝ → ℂ)) x‖ ≤ M :=
    ⟨1, fun x ↦ by
      simp only [Pi.sub_apply]
      by_cases h1 : x ∈ Ico (0 : ℝ) 1
      · have h2 : x ∉ Ico (-1 : ℝ) 0 := fun h ↦ by linarith [h1.1, h.2]
        simp [h1, h2]
      · by_cases h2 : x ∈ Ico (-1 : ℝ) 0 <;> simp [h1, h2]⟩
  have hmean : ∫ x : ℝ,
      ((Ico (0 : ℝ) 1).indicator (1 : ℝ → ℂ) -
        (Ico (-1 : ℝ) 0).indicator (1 : ℝ → ℂ)) x = 0 := by
    have hi1 : Integrable ((Ico (0 : ℝ) 1).indicator (1 : ℝ → ℂ)) volume :=
      (integrableOn_const (by simp)).integrable_indicator measurableSet_Ico
    have hi2 : Integrable ((Ico (-1 : ℝ) 0).indicator (1 : ℝ → ℂ)) volume :=
      (integrableOn_const (by simp)).integrable_indicator measurableSet_Ico
    rw [Pi.sub_def, integral_sub hi1 hi2, integral_indicator measurableSet_Ico,
      integral_indicator measurableSet_Ico, Pi.one_def, setIntegral_const, setIntegral_const,
      Real.volume_real_Ico, Real.volume_real_Ico]
    norm_num
  exact memRadialHardy_of_hasCompactSupport_of_integral_eq_zero η hm hsupp hbdd hmean

/-- Concrete non-zero Haar atom element in
`RadialHardySpace admissibleBumpSchwartz1D integral_admissibleBumpSchwartz1D_ne_zero`. -/
noncomputable def haarAtomRadialHardy1D :
    RadialHardySpace admissibleBumpSchwartz1D integral_admissibleBumpSchwartz1D_ne_zero :=
  (memRadialHardy_haarAtom1D admissibleBumpSchwartz1D).toRadialHardySpace
    integral_admissibleBumpSchwartz1D_ne_zero

theorem haarAtomRadialHardy1D_def :
    haarAtomRadialHardy1D =
      (memRadialHardy_haarAtom1D admissibleBumpSchwartz1D).toRadialHardySpace
        integral_admissibleBumpSchwartz1D_ne_zero := by
  unfold haarAtomRadialHardy1D; rfl

/-- Non-triviality witness: `haarAtomRadialHardy1D ≠ 0` in
`RadialHardySpace admissibleBumpSchwartz1D integral_admissibleBumpSchwartz1D_ne_zero`. -/
theorem haarAtomRadialHardy1D_ne_zero : haarAtomRadialHardy1D ≠ 0 := by
  intro h0
  have hae : ((Ico (0 : ℝ) 1).indicator (1 : ℝ → ℂ) -
      (Ico (-1 : ℝ) 0).indicator (1 : ℝ → ℂ)) =ᵐ[volume] (0 : ℝ → ℂ) := by
    have hc1 := RadialHardySpace.coeFn_toRadialHardySpace
      (hη := integral_admissibleBumpSchwartz1D_ne_zero)
      (memRadialHardy_haarAtom1D admissibleBumpSchwartz1D)
    have hc0 : (haarAtomRadialHardy1D : ℝ → ℂ) =ᵐ[volume] 0 := by
      rw [h0]
      exact RadialHardySpace.coeFn_zero
    exact hc1.symm.trans hc0
  have hint_zero : ∫ x in Ico (0 : ℝ) 1,
      ((Ico (0 : ℝ) 1).indicator (1 : ℝ → ℂ) -
        (Ico (-1 : ℝ) 0).indicator (1 : ℝ → ℂ)) x = 0 := by
    rw [setIntegral_congr_ae measurableSet_Ico (hae.mono fun x hx _ ↦ hx)]
    simp
  have hint_one : ∫ x in Ico (0 : ℝ) 1,
      ((Ico (0 : ℝ) 1).indicator (1 : ℝ → ℂ) -
        (Ico (-1 : ℝ) 0).indicator (1 : ℝ → ℂ)) x = 1 := by
    have hcongr : ∀ x ∈ Ico (0 : ℝ) 1,
        ((Ico (0 : ℝ) 1).indicator (1 : ℝ → ℂ) -
          (Ico (-1 : ℝ) 0).indicator (1 : ℝ → ℂ)) x = 1 := fun x hx ↦ by
      have hx2 : x ∉ Ico (-1 : ℝ) 0 := fun h ↦ by linarith [hx.1, h.2]
      simp [hx, hx2]
    rw [setIntegral_congr_fun measurableSet_Ico hcongr, setIntegral_const, Real.volume_real_Ico]
    norm_num
  exact one_ne_zero (hint_one.symm.trans hint_zero)

/-- `Set.indicator (Ico (0 : ℝ) 1) 1` is Bochner integrable on `(ℝ, volume)`. -/
theorem integrable_indicator_Ico_zero_one_complex :
    Integrable ((Ico (0 : ℝ) 1).indicator (1 : ℝ → ℂ)) volume :=
  (integrableOn_const (by simp)).integrable_indicator measurableSet_Ico

/-- Separating negative witness: `Set.indicator (Ico (0 : ℝ) 1) 1` does not belong to
`MemRadialHardy admissibleBumpSchwartz1D`. -/
theorem not_memRadialHardy_indicator_Ico_zero_one :
    ¬ MemRadialHardy admissibleBumpSchwartz1D ((Ico (0 : ℝ) 1).indicator (1 : ℝ → ℂ)) := by
  refine not_memRadialHardy_of_integral_ne_zero_real integral_admissibleBumpSchwartz1D_ne_zero ?_
  rw [integral_indicator measurableSet_Ico, Pi.one_def, setIntegral_const, Real.volume_real_Ico]
  norm_num

end RealAtomsAndWitnesses

end MeasureTheory
