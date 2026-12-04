module

public import PaperLib.Analysis.FractionalSobolev.MixedOperator
public import PaperLib.Analysis.FractionalSobolev.RealHilbertTransform
public import PaperLib.Analysis.FractionalSobolev.RealSpace
public import PaperLib.Analysis.PDE.BenjaminOno.Profile
public import PaperLib.Analysis.PseudoParabolic.Sobolev1D
public import PaperLib.Analysis.Sobolev.RealLineH2
public import TauCeti.Analysis.Sobolev.Wkp.Translation

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.MeasureTheory.Measure.QuasiMeasurePreserving

/-!
# Sobolev Lifts, Exact Fourier Transform, and Hilbert Transform of the Benjamin–Ono Soliton

This module constructs canonical whole-line Sobolev lifts of the scaled Benjamin–Ono soliton
`Q_{a,c}(x) = c Q(c(x - a))` in `W^{k,2}(ℝ)` for every `k : ℕ`, `H¹(ℝ)`, `H^{1/2}(ℝ)`, and
`L²(ℝ)`, together with closed-form `L²` Fourier and Hilbert transforms.

## Main declarations

* `BenjaminOno.h1OfContDiff1`, `BenjaminOno.h1ValueL_h1OfContDiff1_ae`,
  `BenjaminOno.h1DerivL_h1OfContDiff1_ae`, `BenjaminOno.h1DerivL_ae_of_contDiff`: smooth `C¹`
  constructor for `H¹(ℝ) = TauCeti.W1p volume ⊤ 2` and weak-derivative identification.
* `BenjaminOno.solitonWkp`, `BenjaminOno.solitonH1`, `BenjaminOno.solitonHalf`,
  `BenjaminOno.solitonL2`: canonical Sobolev lifts of `Q_{a,c}` (`0` for `c ≤ 0`), order
  compatibility, and almost-everywhere `L²` / `H¹` identifications.
* `BenjaminOno.fourier_solitonL2_zero_one_ae`,
  `BenjaminOno.realHilbertTransform_solitonL2_zero_one_ae`,
  `BenjaminOno.realHilbertTransform_solitonL2_ae`: exact Fourier transform
  `𝓕(Q)(ξ) = 4π exp(-2π|ξ|)` and Hilbert transform
  `(H Q_{a,c})(x) = 4 c² (x - a) / (1 + c² (x - a)²)`.
-/

public section
noncomputable section

namespace BenjaminOno

open Filter MeasureTheory Set TauCeti TopologicalSpace
open PaperLib (RealFracSobolev)
open PaperLib.RealFracSobolev
open scoped ContDiff ENNReal FourierTransform InnerProductSpace NNReal Real SchwartzMap Topology

local instance instFactOneLeTwo : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private lemma restrict_top_volume_eq :
    (volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ) = (volume : Measure ℝ) := by
  rw [Opens.coe_top, Measure.restrict_univ]

/-- Canonical constructor lifting a `C¹(ℝ)` function with `g, g' ∈ L²(ℝ)` into `H¹(ℝ)`. -/
def h1OfContDiff1 {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hg0 : MemLp g 2 (volume : Measure ℝ)) (hg1 : MemLp (deriv g) 2 (volume : Measure ℝ)) :
    W1p (volume : Measure ℝ) ⊤ 2 :=
  have hg0' : MemLp g 2 ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)) := by
    rwa [restrict_top_volume_eq]
  have hg1' : MemLp (deriv g) 2 ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)) := by
    rwa [restrict_top_volume_eq]
  W1p.mk (hg0'.toLp g) (hg1'.toLp (deriv g)) <| by
    have hw := hasWeakFDerivOn_of_differentiableOn (μ := (volume : Measure ℝ)) (Ω := ⊤)
      ((hg.continuous_fderiv one_ne_zero).locallyIntegrable.locallyIntegrableOn _)
      (fun x _ ↦ hg.differentiable one_ne_zero x)
    refine (hw.congr_ae hg0'.coeFn_toLp.symm).congr_ae_deriv ?_
    filter_upwards [hg1'.coeFn_toLp] with x hx
    rw [hx]; ext
    simp only [innerSL_apply_apply, RCLike.inner_apply, conj_trivial, one_mul]
    rfl

/-- Almost-everywhere value representative of `BenjaminOno.h1OfContDiff1`. -/
theorem h1ValueL_h1OfContDiff1_ae {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hg0 : MemLp g 2 (volume : Measure ℝ)) (hg1 : MemLp (deriv g) 2 (volume : Measure ℝ)) :
    (h1ValueL (h1OfContDiff1 hg hg0 hg1) : ℝ → ℝ) =ᵐ[volume] g := by
  have hg0' : MemLp g 2 ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)) := by
    rwa [restrict_top_volume_eq]
  filter_upwards [hg0'.coeFn_toLp.filter_mono (ae_mono restrict_top_volume_eq.ge)] with x hx
  rw [coeFn_h1ValueL, h1OfContDiff1, W1p.value_mk]; exact hx

/-- Almost-everywhere weak-derivative representative of `BenjaminOno.h1OfContDiff1`. -/
theorem h1DerivL_h1OfContDiff1_ae {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hg0 : MemLp g 2 (volume : Measure ℝ)) (hg1 : MemLp (deriv g) 2 (volume : Measure ℝ)) :
    (h1DerivL (h1OfContDiff1 hg hg0 hg1) : ℝ → ℝ) =ᵐ[volume] deriv g := by
  have hg1' : MemLp (deriv g) 2 ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)) := by
    rwa [restrict_top_volume_eq]
  filter_upwards [hg1'.coeFn_toLp.filter_mono (ae_mono restrict_top_volume_eq.ge)] with x hx
  rw [coeFn_h1DerivL, h1OfContDiff1, W1p.gradient_mk]; exact hx

/-- Identification of the weak derivative `h1DerivL u` when `h1ValueL u` agrees a.e. with a `C¹`
function `g` satisfying `g, g' ∈ L²(ℝ)`. -/
theorem h1DerivL_ae_of_contDiff {u : W1p (volume : Measure ℝ) ⊤ 2} {g : ℝ → ℝ}
    (hg : ContDiff ℝ 1 g) (hg0 : MemLp g 2 (volume : Measure ℝ))
    (hg1 : MemLp (deriv g) 2 (volume : Measure ℝ)) (hu : (h1ValueL u : ℝ → ℝ) =ᵐ[volume] g) :
    (h1DerivL u : ℝ → ℝ) =ᵐ[volume] deriv g := by
  have heq : u = h1OfContDiff1 hg hg0 hg1 :=
    h1ValueL_injective (Lp.ext (hu.trans (h1ValueL_h1OfContDiff1_ae hg hg0 hg1).symm))
  rw [heq]; exact h1DerivL_h1OfContDiff1_ae hg hg0 hg1

/-- Identification between `h1ValueL u` and `wkpValue1D 1 u` on `H¹(ℝ)`. -/
theorem h1ValueL_eq_wkpValue1D_one (u : W1p (volume : Measure ℝ) ⊤ 2) :
    h1ValueL u = wkpValue1D 1 u :=
  let w : Wkp (volume : Measure ℝ) ⊤ 2 1 := u
  Lp.ext (.of_forall fun x ↦ by rw [coeFn_h1ValueL, coeFn_wkpValue1D 1 w, Wkp.value_one w])

private lemma memLp_two_of_le_solitonProfile {g : ℝ → ℝ} (hg : Continuous g) {C : ℝ}
    (hbound : ∀ x : ℝ, |g x| ≤ C * (1 + x ^ 2)⁻¹) : MemLp g 2 (volume : Measure ℝ) := by
  rw [memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable]
  refine (integrable_inv_one_add_sq.const_mul (C ^ 2)).mono'
    (hg.norm.pow 2).aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
  have hC : 0 ≤ C := by
    have h0 := (abs_nonneg (g 0)).trans (hbound 0)
    nlinarith
  have h1 : (1 + x ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg x])
  have hsq : |g x| ^ 2 ≤ C ^ 2 * ((1 + x ^ 2)⁻¹) ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) (hbound x) 2
    simpa [mul_pow] using this
  refine hsq.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg C))
  rw [sq]; exact mul_le_of_le_one_right (by positivity) h1

private lemma memLp_solitonProfile_two : MemLp solitonProfile 2 (volume : Measure ℝ) :=
  memLp_two_of_le_solitonProfile contDiff_solitonProfile.continuous fun x ↦ by
    rw [abs_of_pos (solitonProfile_pos x), solitonProfile_apply, div_eq_mul_inv]

private def solitonL2ZeroOne : Lp ℝ 2 (volume : Measure ℝ) :=
  memLp_solitonProfile_two.toLp solitonProfile

private lemma ae_comp_smul_real {α : Type*} {c : ℝ} (hc : c ≠ 0) {f g : ℝ → α}
    (h : f =ᵐ[volume] g) : (fun x : ℝ ↦ f (c • x)) =ᵐ[volume] fun x : ℝ ↦ g (c • x) :=
  (QuasiMeasurePreserving.of_map_le_smul (measurable_const_smul c)
    (Measure.map_addHaar_smul volume hc).le).ae_eq_comp h

private lemma coeFn_fourierInv_of_integrable {v : Lp ℂ 2 (volume : Measure ℝ)} {g : ℝ → ℂ}
    (hg : Integrable g volume) (hvg : (v : ℝ → ℂ) =ᵐ[volume] g) :
    ((𝓕⁻ v : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume] 𝓕⁻ g := by
  have hcont : Continuous (𝓕⁻ g) := by
    have heq : (𝓕⁻ g : ℝ → ℂ) = fun w : ℝ ↦ 𝓕 g (-w) := funext fun w ↦ by
      simp [Real.fourierInv_eq, Real.fourier_eq]
    rw [heq]
    exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (continuous_inner (𝕜 := ℝ)) hg).comp continuous_neg
  exact Lp.ae_eq_of_toTemperedDistribution_apply_eq (𝓕⁻ v) hcont.locallyIntegrable fun φ ↦ by
    rw [← Lp.fourierInv_toTemperedDistribution_eq v,
      Lp.fourierInv_toTemperedDistribution_apply v hg hvg φ]

private lemma coeFn_fourier_of_integrable {v : Lp ℂ 2 (volume : Measure ℝ)} {g : ℝ → ℂ}
    (hg : Integrable g volume) (hvg : (v : ℝ → ℂ) =ᵐ[volume] g) :
    ((𝓕 v : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume] 𝓕 g :=
  Lp.ae_eq_of_toTemperedDistribution_apply_eq (𝓕 v)
    (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (continuous_inner (𝕜 := ℝ)) hg).locallyIntegrable
    fun φ ↦ by
      rw [← Lp.fourier_toTemperedDistribution_eq v,
        Lp.fourier_toTemperedDistribution_apply v hg hvg φ]

private def hardyExpKernel : ℝ → ℂ :=
  Set.indicator (Set.Ioi (0 : ℝ)) fun ξ ↦ ((2 * Real.pi * Real.exp (-2 * Real.pi * ξ) : ℝ) : ℂ)

private lemma integrable_hardyExpKernel : Integrable hardyExpKernel volume := by
  rw [hardyExpKernel, integrable_indicator_iff measurableSet_Ioi]
  exact Complex.ofRealCLM.integrable_comp
    ((integrableOn_exp_mul_Ioi (by linarith [Real.pi_pos] : -2 * Real.pi < 0) 0).const_mul
      (2 * Real.pi))

private lemma fourierInv_hardyExpKernel (x : ℝ) :
    𝓕⁻ hardyExpKernel x =
      ((1 / (1 + x ^ 2) : ℝ) : ℂ) + Complex.I * ((x / (1 + x ^ 2) : ℝ) : ℂ) := by
  rw [Real.fourierInv_eq']
  have hcongr : (fun ξ : ℝ ↦ Complex.exp (↑(2 * Real.pi * ⟪ξ, x⟫_ℝ) * Complex.I) •
      hardyExpKernel ξ) = Set.indicator (Set.Ioi (0 : ℝ)) fun ξ ↦
        (2 * Real.pi : ℂ) * Complex.exp (((-2 * Real.pi : ℝ) +
          2 * Real.pi * x * Complex.I) * ξ) := by
    ext ξ; by_cases hξ : ξ ∈ Set.Ioi (0 : ℝ)
    · simp only [hardyExpKernel, Set.indicator_of_mem hξ, RCLike.inner_apply, conj_trivial,
        smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_exp]
      rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
    · simp [hardyExpKernel, Set.indicator_of_notMem hξ]
  rw [hcongr, integral_indicator measurableSet_Ioi, integral_const_mul]
  set a : ℂ := (-2 * Real.pi : ℝ) + 2 * Real.pi * x * Complex.I
  have ha_re : a.re < 0 := by
    have hre : a.re = -2 * Real.pi := by simp [a]
    linarith [Real.pi_pos]
  rw [integral_exp_mul_complex_Ioi ha_re 0, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have hden : (1 : ℝ) + x ^ 2 ≠ 0 := by positivity
  have h1x : (-1 + (x : ℂ) * Complex.I) ≠ 0 := fun h ↦ by
    have hre := congrArg Complex.re h
    simp at hre
  have hpiC : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have ha_fac : a = (2 * (Real.pi : ℂ)) * (-1 + (x : ℂ) * Complex.I) := by
    dsimp [a]; push_cast; ring
  have hdenC : (1 : ℂ) + (x : ℂ) ^ 2 ≠ 0 := by
    simpa using Complex.ofReal_ne_zero.mpr hden
  rw [ha_fac]
  push_cast
  field_simp [hpiC, h1x, hdenC]
  ring_nf; rw [Complex.I_sq]; ring

private lemma integrable_exp_abs_scale {b : ℝ} (hb : 0 < b) :
    Integrable (fun ξ : ℝ ↦ Real.exp (-b * |ξ|)) volume := by
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  refine ⟨(integrableOn_exp_mul_Iic hb 0).congr_fun (fun ξ hξ ↦ ?_) measurableSet_Iic,
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hb) 0).congr_fun (fun ξ hξ ↦ ?_)
      measurableSet_Ioi⟩
  · rw [abs_of_nonpos hξ]; ring_nf
  · rw [abs_of_pos hξ]

private lemma ae_ne_zero_real : ∀ᵐ ξ : ℝ ∂volume, ξ ≠ 0 :=
  ae_iff.2 (by simp)

private lemma fourier_solitonL2ZeroOne_ae :
    (𝓕 (Complex.ofRealCLM.compLp solitonL2ZeroOne) : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume]
      fun ξ : ℝ ↦ ((4 * Real.pi * Real.exp (-2 * Real.pi * |ξ|) : ℝ) : ℂ) := by
  let gEven : ℝ → ℂ := fun ξ ↦ ((4 * Real.pi * Real.exp (-2 * Real.pi * |ξ|) : ℝ) : ℂ)
  have hfun1 : (fun ξ : ℝ ↦ 4 * Real.pi * Real.exp (-2 * Real.pi * |ξ|)) =
      fun ξ : ℝ ↦ 4 * Real.pi * Real.exp (-(2 * Real.pi) * |ξ|) := by
    ext ξ; congr 2; ring
  have hfun2 : (fun ξ : ℝ ↦ (4 * Real.pi) ^ 2 * Real.exp (-4 * Real.pi * |ξ|)) =
      fun ξ : ℝ ↦ (4 * Real.pi) ^ 2 * Real.exp (-(4 * Real.pi) * |ξ|) := by
    ext ξ; congr 2; ring
  have hg_int : Integrable gEven volume := by
    refine Complex.ofRealCLM.integrable_comp ?_
    change Integrable (fun ξ : ℝ ↦ 4 * Real.pi * Real.exp (-2 * Real.pi * |ξ|)) volume
    rw [hfun1]
    exact (integrable_exp_abs_scale (by positivity : 0 < 2 * Real.pi)).const_mul (4 * Real.pi)
  have hg_mem : MemLp gEven 2 (volume : Measure ℝ) := by
    rw [memLp_two_iff_integrable_sq_norm (by fun_prop)]
    have hbase : Integrable (fun ξ : ℝ ↦ (4 * Real.pi) ^ 2 * Real.exp (-4 * Real.pi * |ξ|))
        volume := by
      rw [hfun2]
      exact (integrable_exp_abs_scale (by positivity : 0 < 4 * Real.pi)).const_mul
        ((4 * Real.pi) ^ 2)
    refine hbase.congr (.of_forall fun ξ ↦ ?_)
    dsimp only [gEven]
    rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)]
    rw [show (4 * Real.pi * Real.exp (-2 * Real.pi * |ξ|)) ^ 2 =
      (4 * Real.pi) ^ 2 * Real.exp (↑(2 : ℕ) * (-2 * Real.pi * |ξ|)) by
        rw [mul_pow, ← Real.exp_nat_mul]]
    congr 2; push_cast; ring
  have hae_split : gEven =ᵐ[volume]
      fun ξ : ℝ ↦ (2 : ℂ) * (hardyExpKernel ξ + hardyExpKernel (-ξ)) := by
    filter_upwards [ae_ne_zero_real] with ξ hξ
    rcases lt_trichotomy ξ 0 with hlt | rfl | hgt
    · have h1 : ξ ∉ Set.Ioi (0 : ℝ) := not_lt.mpr hlt.le
      have h2 : -ξ ∈ Set.Ioi (0 : ℝ) := neg_pos.mpr hlt
      simp only [gEven, hardyExpKernel, Set.indicator_of_notMem h1, Set.indicator_of_mem h2,
        zero_add, abs_of_neg hlt]; push_cast; ring
    · exact absurd rfl hξ
    · have h1 : ξ ∈ Set.Ioi (0 : ℝ) := hgt
      have h2 : -ξ ∉ Set.Ioi (0 : ℝ) := not_lt.mpr (by linarith)
      simp only [gEven, hardyExpKernel, Set.indicator_of_mem h1, Set.indicator_of_notMem h2,
        add_zero, abs_of_pos hgt]; push_cast; ring
  have hfinv : ∀ x : ℝ, 𝓕⁻ gEven x = (solitonProfile x : ℂ) := fun x ↦ by
    rw [Real.fourierInv_congr_ae hae_split x]
    have hneg_int : Integrable (fun ξ : ℝ ↦ hardyExpKernel (-ξ)) volume :=
      integrable_hardyExpKernel.comp_neg
    have hlin : 𝓕⁻ (fun ξ : ℝ ↦ (2 : ℂ) * (hardyExpKernel ξ + hardyExpKernel (-ξ))) x =
        (2 : ℂ) * (𝓕⁻ hardyExpKernel x + 𝓕⁻ hardyExpKernel (-x)) := by
      simp only [Real.fourierInv_eq]
      have h1 : Integrable (fun ξ : ℝ ↦ Real.fourierChar ⟪ξ, x⟫_ℝ • hardyExpKernel ξ) volume :=
        integrable_hardyExpKernel.bdd_mul (c := 1) (by fun_prop) (.of_forall fun ξ ↦ by simp)
      have h2 : Integrable (fun ξ : ℝ ↦ Real.fourierChar ⟪ξ, x⟫_ℝ • hardyExpKernel (-ξ)) volume :=
        hneg_int.bdd_mul (c := 1) (by fun_prop) (.of_forall fun ξ ↦ by simp)
      have hrew : (fun v : ℝ ↦ Real.fourierChar ⟪v, x⟫_ℝ •
          ((2 : ℂ) * (hardyExpKernel v + hardyExpKernel (-v)))) =
          fun v : ℝ ↦ (2 : ℂ) * (Real.fourierChar ⟪v, x⟫_ℝ • hardyExpKernel v +
            Real.fourierChar ⟪v, x⟫_ℝ • hardyExpKernel (-v)) := by
        ext v; simp only [Circle.smul_def, smul_eq_mul]; ring
      rw [hrew, integral_const_mul, integral_add h1 h2]
      congr 2
      have hneg := Real.fourierInv_comp_linearIsometry (LinearIsometryEquiv.neg ℝ) hardyExpKernel x
      simpa [Real.fourierInv_eq] using hneg
    rw [hlin, fourierInv_hardyExpKernel x, fourierInv_hardyExpKernel (-x), solitonProfile_apply]
    push_cast; ring
  let wLp : Lp ℂ 2 (volume : Measure ℝ) := hg_mem.toLp gEven
  have hw_inv : (𝓕⁻ wLp : Lp ℂ 2 (volume : Measure ℝ)) =
      Complex.ofRealCLM.compLp solitonL2ZeroOne := Lp.ext <| by
    filter_upwards [coeFn_fourierInv_of_integrable hg_int hg_mem.coeFn_toLp,
      Complex.ofRealCLM.coeFn_compLp solitonL2ZeroOne,
      memLp_solitonProfile_two.coeFn_toLp] with x h1 h2 h3
    rw [h1, hfinv x, h2, Complex.ofRealCLM_apply, solitonL2ZeroOne, h3]
  rw [← hw_inv, FourierTransform.fourier_fourierInv_eq]
  exact hg_mem.coeFn_toLp

private lemma realHilbertTransform_solitonL2ZeroOne_ae :
    (realHilbertTransform solitonL2ZeroOne : ℝ → ℝ) =ᵐ[volume]
      fun x : ℝ ↦ 4 * x / (1 + x ^ 2) := by
  let gOdd : ℝ → ℂ := fun ξ ↦
    (-Complex.I * ((ξ / |ξ| : ℝ) : ℂ)) * ((4 * Real.pi * Real.exp (-2 * Real.pi * |ξ|) : ℝ) : ℂ)
  have hg_meas : AEStronglyMeasurable gOdd volume :=
    (((Complex.continuous_ofReal.measurable.comp
        (measurable_id.div continuous_abs.measurable)).const_mul (-Complex.I)).mul
      (Continuous.measurable (by fun_prop : Continuous fun ξ : ℝ ↦
        ((4 * Real.pi * Real.exp (-2 * Real.pi * |ξ|) : ℝ) : ℂ)))).aestronglyMeasurable
  have hnorm_le : ∀ ξ : ℝ, ‖gOdd ξ‖ ≤ 4 * Real.pi * Real.exp (-2 * Real.pi * |ξ|) := fun ξ ↦ by
    dsimp only [gOdd]
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    rcases eq_or_ne ξ 0 with rfl | hξ
    · simp only [zero_div, abs_zero, zero_mul]; positivity
    · rw [abs_div, abs_abs, div_self (abs_ne_zero.mpr hξ), one_mul]
  have hfun1 : (fun ξ : ℝ ↦ 4 * Real.pi * Real.exp (-2 * Real.pi * |ξ|)) =
      fun ξ : ℝ ↦ 4 * Real.pi * Real.exp (-(2 * Real.pi) * |ξ|) := by
    ext ξ; congr 2; ring
  have hfun2 : (fun ξ : ℝ ↦ (4 * Real.pi) ^ 2 * Real.exp (-4 * Real.pi * |ξ|)) =
      fun ξ : ℝ ↦ (4 * Real.pi) ^ 2 * Real.exp (-(4 * Real.pi) * |ξ|) := by
    ext ξ; congr 2; ring
  have hg_int : Integrable gOdd volume := by
    have hbase : Integrable (fun ξ : ℝ ↦ 4 * Real.pi * Real.exp (-2 * Real.pi * |ξ|)) volume := by
      rw [hfun1]
      exact (integrable_exp_abs_scale (by positivity : 0 < 2 * Real.pi)).const_mul (4 * Real.pi)
    exact hbase.mono' hg_meas (.of_forall hnorm_le)
  have hg_mem : MemLp gOdd 2 (volume : Measure ℝ) := by
    rw [memLp_two_iff_integrable_sq_norm hg_meas]
    have hbase : Integrable (fun ξ : ℝ ↦ (4 * Real.pi) ^ 2 * Real.exp (-4 * Real.pi * |ξ|))
        volume := by
      rw [hfun2]
      exact (integrable_exp_abs_scale (by positivity : 0 < 4 * Real.pi)).const_mul
        ((4 * Real.pi) ^ 2)
    refine hbase.mono' (hg_meas.norm.pow 2) (.of_forall fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine (pow_le_pow_left₀ (norm_nonneg _) (hnorm_le ξ) 2).trans ?_
    rw [mul_pow, ← Real.exp_nat_mul]; apply le_of_eq; congr 2; push_cast; ring
  have hae_split : gOdd =ᵐ[volume]
      fun ξ : ℝ ↦ (-2 * Complex.I) * (hardyExpKernel ξ - hardyExpKernel (-ξ)) := by
    filter_upwards [ae_ne_zero_real] with ξ hξ
    rcases lt_trichotomy ξ 0 with hlt | rfl | hgt
    · have h1 : ξ ∉ Set.Ioi (0 : ℝ) := not_lt.mpr hlt.le
      have h2 : -ξ ∈ Set.Ioi (0 : ℝ) := neg_pos.mpr hlt
      simp only [gOdd, hardyExpKernel, Set.indicator_of_notMem h1, Set.indicator_of_mem h2,
        zero_sub, abs_of_neg hlt, div_neg, div_self hξ]; push_cast; ring
    · exact absurd rfl hξ
    · have h1 : ξ ∈ Set.Ioi (0 : ℝ) := hgt
      have h2 : -ξ ∉ Set.Ioi (0 : ℝ) := not_lt.mpr (by linarith)
      simp only [gOdd, hardyExpKernel, Set.indicator_of_mem h1, Set.indicator_of_notMem h2,
        sub_zero, abs_of_pos hgt, div_self hξ]; push_cast; ring
  have hfinv : ∀ x : ℝ, 𝓕⁻ gOdd x = ((4 * x / (1 + x ^ 2) : ℝ) : ℂ) := fun x ↦ by
    rw [Real.fourierInv_congr_ae hae_split x]
    have hneg_int : Integrable (fun ξ : ℝ ↦ hardyExpKernel (-ξ)) volume :=
      integrable_hardyExpKernel.comp_neg
    have hlin : 𝓕⁻ (fun ξ : ℝ ↦ (-2 * Complex.I) * (hardyExpKernel ξ - hardyExpKernel (-ξ))) x =
        (-2 * Complex.I) * (𝓕⁻ hardyExpKernel x - 𝓕⁻ hardyExpKernel (-x)) := by
      simp only [Real.fourierInv_eq]
      have h1 : Integrable (fun ξ : ℝ ↦ Real.fourierChar ⟪ξ, x⟫_ℝ • hardyExpKernel ξ) volume :=
        integrable_hardyExpKernel.bdd_mul (c := 1) (by fun_prop) (.of_forall fun ξ ↦ by simp)
      have h2 : Integrable (fun ξ : ℝ ↦ Real.fourierChar ⟪ξ, x⟫_ℝ • hardyExpKernel (-ξ)) volume :=
        hneg_int.bdd_mul (c := 1) (by fun_prop) (.of_forall fun ξ ↦ by simp)
      have hrew : (fun v : ℝ ↦ Real.fourierChar ⟪v, x⟫_ℝ •
          ((-2 * Complex.I) * (hardyExpKernel v - hardyExpKernel (-v)))) =
          fun v : ℝ ↦ (-2 * Complex.I) * (Real.fourierChar ⟪v, x⟫_ℝ • hardyExpKernel v -
            Real.fourierChar ⟪v, x⟫_ℝ • hardyExpKernel (-v)) := by
        ext v; simp only [Circle.smul_def, smul_eq_mul]; ring
      rw [hrew, integral_const_mul, integral_sub h1 h2]
      congr 2
      have hneg := Real.fourierInv_comp_linearIsometry (LinearIsometryEquiv.neg ℝ) hardyExpKernel x
      simpa [Real.fourierInv_eq] using hneg
    rw [hlin, fourierInv_hardyExpKernel x, fourierInv_hardyExpKernel (-x)]
    push_cast
    calc (-2 * Complex.I) * ((1 / (1 + (x : ℂ) ^ 2) + Complex.I * (x / (1 + (x : ℂ) ^ 2))) -
          (1 / (1 + (-x : ℂ) ^ 2) + Complex.I * (-x / (1 + (-x : ℂ) ^ 2))))
        = (-4 * Complex.I ^ 2) * (x / (1 + (x : ℂ) ^ 2)) := by ring
      _ = 4 * (x : ℂ) / (1 + (x : ℂ) ^ 2) := by rw [Complex.I_sq]; ring
  let wOdd : Lp ℂ 2 (volume : Measure ℝ) := hg_mem.toLp gOdd
  have hfour_eq : (𝓕 (Complex.ofRealCLM.compLp (realHilbertTransform solitonL2ZeroOne)) :
      Lp ℂ 2 (volume : Measure ℝ)) = wOdd := Lp.ext <| by
    filter_upwards [fourier_realHilbertTransform_ae solitonL2ZeroOne,
      fourier_solitonL2ZeroOne_ae, hg_mem.coeFn_toLp] with ξ h1 h2 h3
    dsimp only [wOdd]
    rw [h1, h2, smul_eq_mul, h3]
  have hinv_eq : Complex.ofRealCLM.compLp (realHilbertTransform solitonL2ZeroOne) =
      (𝓕⁻ wOdd : Lp ℂ 2 (volume : Measure ℝ)) := by
    rw [← hfour_eq, FourierTransform.fourierInv_fourier_eq]
  filter_upwards [Complex.ofRealCLM.coeFn_compLp (realHilbertTransform solitonL2ZeroOne),
    EventuallyEq.of_eq (congrArg (fun u : Lp ℂ 2 volume ↦ (u : ℝ → ℂ)) hinv_eq),
    coeFn_fourierInv_of_integrable hg_int hg_mem.coeFn_toLp] with x h1 h2 h3
  apply Complex.ofReal_injective
  rw [← Complex.ofRealCLM_apply, ← h1, h2, h3, hfinv x]

private def solitonL2ZeroPos {c : ℝ} (hc : 0 < c) : Lp ℝ 2 (volume : Measure ℝ) :=
  c ^ (1 / 2 : ℝ) • Measure.dilateLp volume 2 c⁻¹ (inv_pos.2 hc) solitonL2ZeroOne

private lemma solitonL2ZeroPos_ae {c : ℝ} (hc : 0 < c) :
    (solitonL2ZeroPos hc : ℝ → ℝ) =ᵐ[volume] scaledSoliton 0 c := by
  filter_upwards [Lp.coeFn_smul (c ^ (1 / 2 : ℝ))
      (Measure.dilateLp volume 2 c⁻¹ (inv_pos.2 hc) solitonL2ZeroOne),
    Measure.coeFn_dilateLp (inv_pos.2 hc) solitonL2ZeroOne,
    ae_comp_smul_real hc.ne' memLp_solitonProfile_two.coeFn_toLp] with x h1 h2 h3
  simp only [Module.finrank_self, Nat.cast_one, ENNReal.toReal_ofNat, inv_inv] at h2
  rw [solitonL2ZeroPos, h1, Pi.smul_apply, h2, smul_smul, Real.inv_rpow hc.le,
    ← Real.rpow_neg hc.le, neg_neg, ← Real.rpow_add hc,
    show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one, smul_eq_mul, solitonL2ZeroOne,
    h3, scaledSoliton_apply, smul_eq_mul, sub_zero]

private lemma fourier_solitonL2ZeroPos_ae {c : ℝ} (hc : 0 < c) :
    (𝓕 (Complex.ofRealCLM.compLp (solitonL2ZeroPos hc)) : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume]
      fun ξ : ℝ ↦ ((4 * Real.pi * Real.exp (-2 * Real.pi * |ξ| / c) : ℝ) : ℂ) := by
  have hInt1 : Integrable (fun y : ℝ ↦ (solitonProfile y : ℂ)) volume :=
    Complex.ofRealCLM.integrable_comp integrable_solitonProfile
  have hIntc : Integrable (fun x : ℝ ↦ (scaledSoliton 0 c x : ℂ)) volume := by
    have : (fun x : ℝ ↦ (scaledSoliton 0 c x : ℂ)) =
        fun x : ℝ ↦ (c : ℂ) * (solitonProfile (c * x) : ℂ) := by
      ext x; simp [scaledSoliton_apply]
    rw [this]; exact (hInt1.comp_mul_left' hc.ne').const_mul _
  have hcoe1 : (Complex.ofRealCLM.compLp solitonL2ZeroOne : ℝ → ℂ) =ᵐ[volume]
      fun y : ℝ ↦ (solitonProfile y : ℂ) := by
    filter_upwards [Complex.ofRealCLM.coeFn_compLp solitonL2ZeroOne,
      memLp_solitonProfile_two.coeFn_toLp] with y h1 h2
    rw [h1, Complex.ofRealCLM_apply, solitonL2ZeroOne, h2]
  have hcoec : (Complex.ofRealCLM.compLp (solitonL2ZeroPos hc) : ℝ → ℂ) =ᵐ[volume]
      fun x : ℝ ↦ (scaledSoliton 0 c x : ℂ) := by
    filter_upwards [Complex.ofRealCLM.coeFn_compLp (solitonL2ZeroPos hc),
      solitonL2ZeroPos_ae hc] with x h1 h2
    rw [h1, Complex.ofRealCLM_apply, h2]
  have hF1 : 𝓕 (fun y : ℝ ↦ (solitonProfile y : ℂ)) =ᵐ[volume]
      fun η : ℝ ↦ ((4 * Real.pi * Real.exp (-2 * Real.pi * |η|) : ℝ) : ℂ) :=
    (coeFn_fourier_of_integrable hInt1 hcoe1).symm.trans fourier_solitonL2ZeroOne_ae
  filter_upwards [coeFn_fourier_of_integrable hIntc hcoec,
    ae_comp_smul_real (inv_ne_zero hc.ne') hF1] with ξ h1 h2
  rw [h1]
  have hscale : 𝓕 (fun x : ℝ ↦ (scaledSoliton 0 c x : ℂ)) ξ =
      𝓕 (fun y : ℝ ↦ (solitonProfile y : ℂ)) (c⁻¹ • ξ) := by
    have hfun : (fun x : ℝ ↦ (scaledSoliton 0 c x : ℂ)) =
        fun x : ℝ ↦ (c : ℂ) * (solitonProfile (c • x) : ℂ) := by
      ext x; simp [scaledSoliton_apply]
    rw [hfun]
    have hconst : 𝓕 (fun x : ℝ ↦ (c : ℂ) * (solitonProfile (c • x) : ℂ)) ξ =
        (c : ℂ) * 𝓕 (fun x : ℝ ↦ (solitonProfile (c • x) : ℂ)) ξ := by
      simp only [Real.fourier_eq, Circle.smul_def, smul_eq_mul]
      rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall fun x ↦ by ring)
    rw [hconst, TauCeti.fourier_comp_smul (fun y : ℝ ↦ (solitonProfile y : ℂ)) c ξ,
      Module.finrank_self, pow_one, abs_of_pos hc, Complex.real_smul, Complex.ofReal_inv,
      ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hc.ne'), one_mul]
  rw [hscale]
  exact h2.trans (by
    simp only [smul_eq_mul, abs_mul, abs_inv, abs_of_pos hc]; congr 1; ring_nf)

private lemma wkp_integrable_fourier_soliton {c : ℝ} (hc : 0 < c) (k : ℕ) :
    ∀ j ≤ k, Integrable (fun ξ : ℝ ↦ (2 * Real.pi * ξ) ^ (2 * j) *
      ‖Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp (solitonL2ZeroPos hc)) ξ‖ ^ 2)
      volume := by
  intro j _
  set b : ℝ := 2 * Real.pi / c
  have hb : 0 < b := div_pos (by positivity) hc
  have hmeas : AEStronglyMeasurable (fun ξ : ℝ ↦ (2 * Real.pi * ξ) ^ (2 * j) *
      ‖Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp (solitonL2ZeroPos hc)) ξ‖ ^ 2)
      volume :=
    ((by fun_prop : Continuous fun ξ : ℝ ↦ (2 * Real.pi * ξ) ^ (2 * j)).aestronglyMeasurable).mul
      ((Lp.aestronglyMeasurable _).norm.pow 2)
  refine ((integrable_exp_abs_scale hb).const_mul
      (c ^ (2 * j) * ((2 * j).factorial : ℝ) * (4 * Real.pi) ^ 2)).mono' hmeas ?_
  filter_upwards [fourier_solitonL2ZeroPos_ae hc] with ξ hξ
  have hξ' : Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp (solitonL2ZeroPos hc)) ξ =
      ((4 * Real.pi * Real.exp (-2 * Real.pi * |ξ| / c) : ℝ) : ℂ) := hξ
  rw [hξ', Real.norm_of_nonneg (mul_nonneg (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) j)
      (sq_nonneg _)), Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [show (4 * Real.pi * Real.exp (-2 * Real.pi * |ξ| / c)) ^ 2 =
    (4 * Real.pi) ^ 2 * Real.exp (↑(2 : ℕ) * (-2 * Real.pi * |ξ| / c)) by
      rw [mul_pow, ← Real.exp_nat_mul]]
  set r : ℝ := b * |ξ|
  have hr : 0 ≤ r := mul_nonneg hb.le (abs_nonneg ξ)
  have hpow_r : (2 * Real.pi * ξ) ^ (2 * j) = c ^ (2 * j) * r ^ (2 * j) := by
    have hsq : (2 * Real.pi * ξ) ^ 2 = (c * r) ^ 2 := by
      simp only [r, b]; rw [← sq_abs (2 * Real.pi * ξ), abs_mul, abs_of_pos (by positivity)]
      field_simp [hc.ne']
    rw [pow_mul, hsq, ← pow_mul, mul_pow]
  have hexp_r : Real.exp (↑(2 : ℕ) * (-2 * Real.pi * |ξ| / c)) =
      Real.exp (-r) * Real.exp (-r) := by
    rw [← Real.exp_add]; congr 1; simp only [r, b]; push_cast; ring
  have hfac : r ^ (2 * j) * Real.exp (-r) ≤ ((2 * j).factorial : ℝ) := by
    have h := Real.pow_div_factorial_le_exp r hr (2 * j)
    rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _))] at h
    calc r ^ (2 * j) * Real.exp (-r)
        ≤ (Real.exp r * ((2 * j).factorial : ℝ)) * Real.exp (-r) :=
          mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
      _ = ((2 * j).factorial : ℝ) := by
          rw [mul_comm (Real.exp r), mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
            mul_one]
  rw [hpow_r, hexp_r, show -b * |ξ| = -r by simp [r]]
  calc c ^ (2 * j) * r ^ (2 * j) * ((4 * Real.pi) ^ 2 * (Real.exp (-r) * Real.exp (-r)))
      = c ^ (2 * j) * (4 * Real.pi) ^ 2 * Real.exp (-r) * (r ^ (2 * j) * Real.exp (-r)) := by ring
    _ ≤ c ^ (2 * j) * (4 * Real.pi) ^ 2 * Real.exp (-r) * ((2 * j).factorial : ℝ) :=
        mul_le_mul_of_nonneg_left hfac (by positivity)
    _ = c ^ (2 * j) * ((2 * j).factorial : ℝ) * (4 * Real.pi) ^ 2 * Real.exp (-r) := by ring

private def solitonWkpZero (k : ℕ) (c : ℝ) : Wkp (volume : Measure ℝ) ⊤ 2 k :=
  if hc : 0 < c then
    (existsUnique_wkp_of_forall_integrable_fourier k (solitonL2ZeroPos hc)
      (wkp_integrable_fourier_soliton hc k)).choose
  else 0

private lemma wkpValue1D_solitonWkpZero_of_pos {c : ℝ} (hc : 0 < c) (k : ℕ) :
    wkpValue1D k (solitonWkpZero k c) = solitonL2ZeroPos hc := by
  simp only [solitonWkpZero, dite_eq_left hc]
  exact (existsUnique_wkp_of_forall_integrable_fourier k (solitonL2ZeroPos hc)
    (wkp_integrable_fourier_soliton hc k)).choose_spec.1

/-- Canonical lift of `scaledSoliton a c` (`Q_{a,c}`) to `W^{k,2}(ℝ)` for every order `k : ℕ`
(defined as `0` when `c ≤ 0`). -/
def solitonWkp (k : ℕ) (a c : ℝ) : Wkp (volume : Measure ℝ) ⊤ 2 k :=
  Wkp.translate (-a) k (solitonWkpZero k c)

/-- Canonical `H¹(ℝ)` lift of `scaledSoliton a c` (`Q_{a,c}`). -/
def solitonH1 (a c : ℝ) : W1p (volume : Measure ℝ) ⊤ 2 :=
  Wkp.firstOrder 0 (solitonWkp 1 a c)

/-- Definitional formula for `BenjaminOno.solitonH1`. -/
theorem solitonH1_def (a c : ℝ) :
    solitonH1 a c = Wkp.firstOrder 0 (solitonWkp 1 a c) := by rfl

/-- Canonical `H^{1/2}(ℝ)` lift of `scaledSoliton a c` (`Q_{a,c}`). -/
def solitonHalf (a c : ℝ) : RealFracSobolev ℝ (1 / 2) :=
  W1p.toRealFracSobolev (by norm_num) (by norm_num) (solitonH1 a c)

/-- Definitional equation for `BenjaminOno.solitonHalf`. -/
theorem solitonHalf_def (a c : ℝ) :
    solitonHalf a c = W1p.toRealFracSobolev (by norm_num) (by norm_num) (solitonH1 a c) := by rfl

/-- Canonical `L²(ℝ)` lift of `scaledSoliton a c` (`Q_{a,c}`). -/
def solitonL2 (a c : ℝ) : Lp ℝ 2 (volume : Measure ℝ) := h1ValueL (solitonH1 a c)

/-- Definitional equation for `BenjaminOno.solitonL2`. -/
theorem solitonL2_def (a c : ℝ) : solitonL2 a c = h1ValueL (solitonH1 a c) := by rfl

/-- For nonpositive speed `c ≤ 0`, `solitonWkp k a c` vanishes. -/
theorem solitonWkp_of_nonpos {c : ℝ} (hc : c ≤ 0) (k : ℕ) (a : ℝ) :
    solitonWkp k a c = 0 := by
  have hnc : ¬ 0 < c := not_lt.mpr hc
  simp only [solitonWkp, solitonWkpZero, dite_eq_right hnc, ← Wkp.translateLIE_apply, map_zero]

/-- Translation representation `solitonWkp k a c = Wkp.translate (-a) k (solitonWkp k 0 c)`. -/
theorem solitonWkp_eq_translate (k : ℕ) (a c : ℝ) :
    solitonWkp k a c = Wkp.translate (-a) k (solitonWkp k 0 c) := by
  simp [solitonWkp, Wkp.translate_zero]

private lemma wkpValue1D_translate (k : ℕ) (h : ℝ) (u : Wkp (volume : Measure ℝ) ⊤ 2 k) :
    wkpValue1D k (Wkp.translate h k u) = Measure.translateLp volume 2 h (wkpValue1D k u) := by
  apply Lp.ext
  filter_upwards [Measure.coeFn_translateLp h (Wkp.value k u) |>.filter_mono
      (ae_mono restrict_top_volume_eq.ge),
    Measure.coeFn_translateLp h (wkpValue1D k u)] with x h1 h2
  rw [coeFn_wkpValue1D, Wkp.value_translate, h1, h2]
  exact (coeFn_wkpValue1D k u (x + h)).symm

@[simp]
theorem wkpValue1D_solitonWkp (k : ℕ) (a c : ℝ) :
    wkpValue1D k (solitonWkp k a c) = solitonL2 a c := by
  have h1 : solitonL2 a c = wkpValue1D 1 (solitonWkp 1 a c) := by
    rw [solitonL2_def, solitonH1_def]
    exact Lp.ext (.of_forall fun x ↦ by
      rw [coeFn_h1ValueL, Wkp.value_firstOrder 0 (solitonWkp 1 a c),
        coeFn_wkpValue1D 1 (solitonWkp 1 a c)])
  rw [h1]
  by_cases hc : 0 < c
  · rw [solitonWkp, solitonWkp, wkpValue1D_translate, wkpValue1D_translate,
      wkpValue1D_solitonWkpZero_of_pos hc, wkpValue1D_solitonWkpZero_of_pos hc]
  · rw [solitonWkp_of_nonpos (not_lt.mp hc), solitonWkp_of_nonpos (not_lt.mp hc), map_zero,
      map_zero]

@[simp]
theorem lowerOrder_solitonWkp (k : ℕ) (a c : ℝ) :
    Wkp.lowerOrder k (solitonWkp (k + 1) a c) = solitonWkp k a c :=
  wkpValue1D_injective k (by rw [wkpValue1D_lowerOrder, wkpValue1D_solitonWkp,
    wkpValue1D_solitonWkp])

@[simp]
theorem firstOrder_solitonWkp (k : ℕ) (a c : ℝ) :
    Wkp.firstOrder k (solitonWkp (k + 1) a c) = solitonH1 a c := by
  induction k with
  | zero => rw [solitonH1_def]
  | succ m ih => rw [Wkp.firstOrder_succ, lowerOrder_solitonWkp, ih]

@[simp]
theorem toLp_solitonHalf (a c : ℝ) : (solitonHalf a c).toLp = solitonL2 a c := by
  apply Lp.ext (.of_forall fun x ↦ ?_)
  rw [solitonHalf_def, W1p.toLp_toRealFracSobolev_apply, solitonL2_def, coeFn_h1ValueL]

private lemma solitonL2_eq_translateLp_of_pos {c : ℝ} (hc : 0 < c) (a : ℝ) :
    solitonL2 a c = Measure.translateLp volume 2 (-a) (solitonL2ZeroPos hc) := by
  rw [← wkpValue1D_solitonWkp 1 a c, solitonWkp, wkpValue1D_translate,
    wkpValue1D_solitonWkpZero_of_pos hc]

private lemma solitonL2_zero_one_eq : solitonL2 0 1 = solitonL2ZeroOne := by
  rw [solitonL2_eq_translateLp_of_pos one_pos 0, neg_zero, Measure.translateLp_zero]
  simp only [solitonL2ZeroPos, inv_one, Measure.dilateLp_one, Real.one_rpow, one_smul]

/-- For `c > 0`, `solitonL2 a c` agrees almost everywhere with `scaledSoliton a c`. -/
theorem solitonL2_ae {c : ℝ} (hc : 0 < c) (a : ℝ) :
    (solitonL2 a c : ℝ → ℝ) =ᵐ[volume] scaledSoliton a c := by
  rw [solitonL2_eq_translateLp_of_pos hc a]
  filter_upwards [Measure.coeFn_translateLp (-a) (solitonL2ZeroPos hc),
    (measurePreserving_add_right volume (-a)).quasiMeasurePreserving.ae_eq_comp
      (solitonL2ZeroPos_ae hc)] with x h1 h2
  rw [h1, Function.comp_apply]
  exact h2.trans (by simp [scaledSoliton_apply, sub_eq_add_neg])

/-- For `c > 0`, `h1ValueL (solitonH1 a c)` agrees almost everywhere with `scaledSoliton a c`. -/
theorem h1ValueL_solitonH1_ae {c : ℝ} (hc : 0 < c) (a : ℝ) :
    (h1ValueL (solitonH1 a c) : ℝ → ℝ) =ᵐ[volume] scaledSoliton a c :=
  solitonL2_ae hc a

/-- `L²(ℝ)` membership of `scaledSoliton a c` for `c > 0`. -/
theorem memLp_scaledSoliton_two {c : ℝ} (hc : 0 < c) (a : ℝ) :
    MemLp (scaledSoliton a c) 2 (volume : Measure ℝ) :=
  (Lp.memLp (solitonL2 a c)).ae_eq (solitonL2_ae hc a)

/-- `L²(ℝ)` membership of `deriv (scaledSoliton a c)` for `c > 0`. -/
theorem memLp_deriv_scaledSoliton_two {c : ℝ} (hc : 0 < c) (a : ℝ) :
    MemLp (deriv (scaledSoliton a c)) 2 (volume : Measure ℝ) := by
  have hd_cont : Continuous (deriv (scaledSoliton a c)) :=
    (contDiff_scaledSoliton a c).continuous_deriv (by simp)
  rw [memLp_two_iff_integrable_sq_norm hd_cont.aestronglyMeasurable]
  have hdom : Integrable (fun x : ℝ ↦ (4 * c) ^ 2 * (scaledSoliton a c x) ^ 2) volume := by
    have hsq := (memLp_two_iff_integrable_sq_norm
      (contDiff_scaledSoliton a c).continuous.aestronglyMeasurable).mp
      (memLp_scaledSoliton_two hc a)
    exact (hsq.const_mul ((4 * c) ^ 2)).congr (.of_forall fun x ↦ by
      dsimp only; rw [Real.norm_eq_abs, sq_abs])
  refine hdom.mono' (hd_cont.norm.pow 2).aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs,
    (hasDerivAt_scaledSoliton a c x).deriv, deriv_solitonProfile]
  set y : ℝ := c * (x - a)
  have hy : |y| ≤ 1 + y ^ 2 := by nlinarith [sq_nonneg (|y| - 1), abs_nonneg y, sq_abs y]
  have hle : |c ^ 2 * (-8 * y / (1 + y ^ 2) ^ 2)| ≤ 4 * c * scaledSoliton a c x := by
    rw [scaledSoliton_apply, solitonProfile_apply, abs_mul, abs_of_pos (pow_pos hc 2),
      abs_div, abs_mul, show |(-8 : ℝ)| = 8 by norm_num,
      abs_of_pos (by positivity : 0 < (1 + y ^ 2) ^ 2)]
    calc c ^ 2 * (8 * |y| / (1 + y ^ 2) ^ 2)
        ≤ c ^ 2 * (8 * (1 + y ^ 2) / (1 + y ^ 2) ^ 2) := by gcongr
      _ ≤ 4 * c * (c * (4 / (1 + y ^ 2))) := by
          have hpos : 0 < 1 + y ^ 2 := by positivity
          field_simp [hpos.ne']; nlinarith [pow_pos hc 2, hpos]
  exact pow_le_pow_left₀ (abs_nonneg _) hle 2 |>.trans_eq (by ring)

/-- For `c > 0`, `h1DerivL (solitonH1 a c)` agrees a.e. with `deriv (scaledSoliton a c)`. -/
theorem h1DerivL_solitonH1_ae {c : ℝ} (hc : 0 < c) (a : ℝ) :
    (h1DerivL (solitonH1 a c) : ℝ → ℝ) =ᵐ[volume] deriv (scaledSoliton a c) :=
  h1DerivL_ae_of_contDiff ((contDiff_scaledSoliton a c).of_le (by simp))
    (memLp_scaledSoliton_two hc a) (memLp_deriv_scaledSoliton_two hc a) (h1ValueL_solitonH1_ae hc a)

/-- Exact Fourier transform `𝓕(Q)(ξ) = 4π exp(-2π |ξ|)` almost everywhere on `ℝ`. -/
theorem fourier_solitonL2_zero_one_ae :
    (FourierTransform.fourier (Complex.ofRealCLM.compLp (solitonL2 0 1)) :
      Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume]
      fun ξ : ℝ ↦ ((4 * Real.pi * Real.exp (-2 * Real.pi * |ξ|) : ℝ) : ℂ) := by
  rw [solitonL2_zero_one_eq]; exact fourier_solitonL2ZeroOne_ae

/-- Exact Hilbert transform `(H Q)(x) = 4 x / (1 + x²)` almost everywhere on `ℝ`. -/
theorem realHilbertTransform_solitonL2_zero_one_ae :
    (MeasureTheory.realHilbertTransform (solitonL2 0 1) : ℝ → ℝ) =ᵐ[volume]
      fun x : ℝ ↦ 4 * x / (1 + x ^ 2) := by
  rw [solitonL2_zero_one_eq]; exact realHilbertTransform_solitonL2ZeroOne_ae

/-- Exact Hilbert transform `(H Q_{a,c})(x) = 4 c² (x - a) / (1 + c² (x - a)²)` for `c > 0`. -/
theorem realHilbertTransform_solitonL2_ae {c : ℝ} (hc : 0 < c) (a : ℝ) :
    (MeasureTheory.realHilbertTransform (solitonL2 a c) : ℝ → ℝ) =ᵐ[volume]
      fun x : ℝ ↦ 4 * c ^ 2 * (x - a) / (1 + (c * (x - a)) ^ 2) := by
  rw [solitonL2_eq_translateLp_of_pos hc a, solitonL2ZeroPos, realHilbertTransform_translateLp,
    map_smul, realHilbertTransform_dilateLp]
  set hQ := realHilbertTransform solitonL2ZeroOne
  have hsd : ((c ^ (1 / 2 : ℝ) • Measure.dilateLp volume 2 c⁻¹ (inv_pos.2 hc) hQ :
      Lp ℝ 2 volume) : ℝ → ℝ) =ᵐ[volume] fun y : ℝ ↦ 4 * c ^ 2 * y / (1 + (c * y) ^ 2) := by
    filter_upwards [Lp.coeFn_smul (c ^ (1 / 2 : ℝ))
        (Measure.dilateLp volume 2 c⁻¹ (inv_pos.2 hc) hQ),
      Measure.coeFn_dilateLp (inv_pos.2 hc) hQ,
      ae_comp_smul_real hc.ne' realHilbertTransform_solitonL2ZeroOne_ae] with y h1 h2 h3
    simp only [Module.finrank_self, Nat.cast_one, ENNReal.toReal_ofNat, inv_inv] at h2
    rw [h1, Pi.smul_apply, h2, smul_smul, Real.inv_rpow hc.le, ← Real.rpow_neg hc.le,
      neg_neg, ← Real.rpow_add hc, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one,
      smul_eq_mul, show c * y = c • y from (smul_eq_mul c y).symm, h3, smul_eq_mul]; ring
  filter_upwards [Measure.coeFn_translateLp (-a)
      (c ^ (1 / 2 : ℝ) • Measure.dilateLp volume 2 c⁻¹ (inv_pos.2 hc) hQ),
    (measurePreserving_add_right volume (-a)).quasiMeasurePreserving.ae_eq_comp hsd]
    with x h1 h2
  rw [h1, Function.comp_apply]
  exact h2.trans (by simp [sub_eq_add_neg])

end BenjaminOno
