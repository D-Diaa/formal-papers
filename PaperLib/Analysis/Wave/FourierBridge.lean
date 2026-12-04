/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.FractionalSobolev.RealSpace
public import PaperLib.Analysis.FractionalSobolev.SpectralLaplacian
public import PaperLib.Analysis.Wave.LinearForwardMap
public import TauCeti.MeasureTheory.Function.Lp.CastMeasure

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Sobolev.BesselPotential.Basic

/-!
# Fourier–Sobolev Equivalence, Multipliers, and Higher-Order Weak Laplacians

This module bridges the weak-derivative Sobolev hierarchy `TauCeti.Wkp volume ⊤ 2 k` (`k : ℕ`) and
the Fourier-analytic fractional Sobolev Hilbert spaces `PaperLib.RealFracSobolev E r` (`r : ℝ`) over
any finite-dimensional real inner product space `E`:

1. **Inclusion & Bounded Even Fourier Multipliers on `RealFracSobolev E r`**:
   constructs the continuous inclusion `realFracInclusion` (`‖realFracInclusion‖ ≤ √2` for
   `0 ≤ r₁ ≤ r₂`), bounded zero-order even multiplier operators `evenMultiplierCLM`
   (`|m ξ| ≤ B ⇒ ‖M‖ ≤ B`), derivative-loss even multiplier operators `evenDerivMultiplierCLM`
   (`|m ξ| ≤ C (2π‖ξ‖)^d ⇒ ‖M‖ ≤ √2 * C` from `H^{r+d}` into `H^r`), and the Sobolev weak
   Laplacian `weakLaplacianRealFrac : H^{r+2} →L[ℝ] H^r`.
2. **Whole-Space Calderón Equivalence `wkpToRealFracSobolevCLE`**:
   via Calderón's identification `MeasureTheory.Lp.memSobolev_natCast_iff_exists_wkp_value_eq`,
   the closed graph theorem, and Banach's bounded inverse theorem, constructs the canonical
   continuous linear equivalence `Wkp volume ⊤ 2 k ≃L[ℝ] RealFracSobolev E k` commuting with
   `Wkp.lowerOrderIter` and `realFracInclusion`.
3. **Arbitrary-Order `Wkp` Weak Laplacian `wkpLaplacianGeneral`**:
   transfers `weakLaplacianRealFrac` to `Wkp volume ⊤ 2 a →L[ℝ] Wkp volume ⊤ 2 b` for any
   `b + 2 ≤ a` without dependent `ℕ`-casts, and proves distributional agreement of `Wkp.value b`
   with `TauCeti.Wkp.weakLaplacianL` by pairing against compactly supported smooth test functions.

## Main declarations

* `HyperbolicWave.realFracInclusion`
* `HyperbolicWave.norm_realFracInclusion_le`
* `HyperbolicWave.evenMultiplierCLM`
* `HyperbolicWave.norm_evenMultiplierCLM_le`
* `HyperbolicWave.evenDerivMultiplierCLM`
* `HyperbolicWave.norm_evenDerivMultiplierCLM_le`
* `HyperbolicWave.weakLaplacianRealFrac`
* `HyperbolicWave.norm_weakLaplacianRealFrac_le`
* `HyperbolicWave.wkpToRealFracSobolevCLE`
* `HyperbolicWave.wkpLaplacianGeneral`
* `HyperbolicWave.value_wkpLaplacianGeneral`
* `HyperbolicWave.lowerOrderIter_wkpLaplacianGeneral`

## Source correspondence

* A.-P. Calderón, *Lebesgue spaces of differentiable functions and distributions*, Proc. Sympos.
  Pure Math. **4** (1961), 33–49.
* J. Rauch, *Hyperbolic Partial Differential Equations and Geometric Optics* (AMS, 2012), Ch. 4.
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Set TemperedDistribution TopologicalSpace
open scoped ContDiff Distributions ENNReal FourierTransform Real

namespace HyperbolicWave

local instance instFactOneLeTwoFourierBridge : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

section RealFracMultipliers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma lp_complex_norm_sq_eq_integral (g : Lp ℂ 2 (volume : Measure E)) :
    ‖g‖ ^ 2 = ∫ x : E, ‖g x‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, RCLike.re_to_complex]
  change Complex.reCLM (∫ x : E, ⟪g x, g x⟫_ℂ) = _
  rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner g g)]
  exact integral_congr_ae (.of_forall fun x ↦ by
    simp [Complex.reCLM_apply, ← Complex.ofReal_pow])

/-- Extensionality on `PaperLib.RealFracSobolev E r` from almost-everywhere equality of the `L²`
Fourier transform `fourierLp`. -/
theorem realFracSobolev_ext_fourierLp_ae {r : ℝ} {u v : PaperLib.RealFracSobolev E r}
    (h : (u.fourierLp : E → ℂ) =ᵐ[volume] v.fourierLp) : u = v := by
  have hf : u.fourierLp = v.fourierLp := Lp.ext h
  rw [PaperLib.RealFracSobolev.fourierLp_def, PaperLib.RealFracSobolev.fourierLp_def] at hf
  have hc := (MeasureTheory.Lp.fourierTransformₗᵢ E ℂ).injective hf
  refine PaperLib.RealFracSobolev.ext (Lp.ext ?_)
  filter_upwards [Complex.ofRealCLM.coeFn_compLp u.toLp,
    Complex.ofRealCLM.coeFn_compLp v.toLp] with x hu hv
  have hval : Complex.ofRealCLM.compLp u.toLp x = Complex.ofRealCLM.compLp v.toLp x := by
    rw [hc]
  rw [hu, hv, Complex.ofRealCLM_apply, Complex.ofRealCLM_apply] at hval
  exact Complex.ofReal_inj.mp hval

private lemma two_pi_norm_rpow_le_add_one {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h : r₁ ≤ r₂) (x : ℝ)
    (hx : 0 ≤ x) : x ^ (2 * r₁) ≤ x ^ (2 * r₂) + 1 := by
  rcases le_or_gt x 1 with hx1 | hx1
  · exact (Real.rpow_le_one hx hx1 (by linarith)).trans (by linarith [Real.rpow_nonneg hx (2 * r₂)])
  · exact (Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith : 2 * r₁ ≤ 2 * r₂)).trans
      (le_add_of_nonneg_right zero_le_one)

/-- Continuous inclusion `RealFracSobolev E r₂ →L[ℝ] RealFracSobolev E r₁` for `0 ≤ r₁ ≤ r₂`,
with operator norm at most `√2`. -/
def realFracInclusion {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h : r₁ ≤ r₂) :
    PaperLib.RealFracSobolev E r₂ →L[ℝ] PaperLib.RealFracSobolev E r₁ :=
  LinearMap.mkContinuous
    { toFun u := ⟨u.toLp, u.mem_sobolev.mono h⟩
      map_add' _ _ := PaperLib.RealFracSobolev.ext (by simp)
      map_smul' _ _ := PaperLib.RealFracSobolev.ext (by simp) }
    (Real.sqrt 2)
    fun u ↦ by
      let v : PaperLib.RealFracSobolev E r₁ := ⟨u.toLp, u.mem_sobolev.mono h⟩
      have hfour : v.fourierLp = u.fourierLp := by
        rw [PaperLib.RealFracSobolev.fourierLp_def, PaperLib.RealFracSobolev.fourierLp_def]
      have hint_v : Integrable (fun ξ : E ↦ (2 * π * ‖ξ‖) ^ (2 * r₁) * ‖v.fourierLp ξ‖ ^ 2)
          volume := by
        refine ((Lp.memLp v.weightedFourier).integrable_norm_rpow two_ne_zero
          ENNReal.ofNat_ne_top).congr ?_
        filter_upwards [PaperLib.RealFracSobolev.weightedFourier_ae hr₁ v] with ξ hξ
        rw [hξ, ENNReal.toReal_ofNat, Real.rpow_two, norm_smul, Real.norm_of_nonneg (by positivity),
          mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        congr 2; ring
      have hint_u : Integrable (fun ξ : E ↦ (2 * π * ‖ξ‖) ^ (2 * r₂) * ‖u.fourierLp ξ‖ ^ 2)
          volume := by
        refine ((Lp.memLp u.weightedFourier).integrable_norm_rpow two_ne_zero
          ENNReal.ofNat_ne_top).congr ?_
        filter_upwards [PaperLib.RealFracSobolev.weightedFourier_ae (hr₁.trans h) u] with ξ hξ
        rw [hξ, ENNReal.toReal_ofNat, Real.rpow_two, norm_smul, Real.norm_of_nonneg (by positivity),
          mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        congr 2; ring
      have hint_0 : Integrable (fun ξ : E ↦ ‖u.fourierLp ξ‖ ^ 2) volume := by
        simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
          (Lp.memLp u.fourierLp).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
      have hlp_sq : ‖u.toLp‖ ^ 2 = ∫ ξ : E, ‖u.fourierLp ξ‖ ^ 2 := by
        rw [← u.norm_fourierLp, lp_complex_norm_sq_eq_integral]
      have hsemi : v.fracSeminormSq ≤ u.fracSeminormSq + ‖u.toLp‖ ^ 2 := by
        rw [PaperLib.RealFracSobolev.fracSeminormSq_eq_integral hr₁,
          PaperLib.RealFracSobolev.fracSeminormSq_eq_integral (hr₁.trans h), hlp_sq,
          ← integral_add hint_u hint_0]
        refine integral_mono hint_v (hint_u.add hint_0) fun ξ ↦ ?_
        rw [hfour]
        have hle := two_pi_norm_rpow_le_add_one hr₁ h (2 * π * ‖ξ‖) (by positivity)
        nlinarith [mul_le_mul_of_nonneg_right hle (sq_nonneg ‖u.fourierLp ξ‖)]
      have hsq : ‖v‖ ^ 2 ≤ (Real.sqrt 2 * ‖u‖) ^ 2 := by
        rw [PaperLib.RealFracSobolev.norm_sq_eq, mul_pow, Real.sq_sqrt zero_le_two,
          PaperLib.RealFracSobolev.norm_sq_eq]
        have hv_lp : ‖v.toLp‖ = ‖u.toLp‖ := rfl
        rw [hv_lp]
        nlinarith [PaperLib.RealFracSobolev.fracSeminormSq_nonneg u]
      exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg u))

@[simp]
theorem toLp_realFracInclusion {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h : r₁ ≤ r₂)
    (u : PaperLib.RealFracSobolev E r₂) :
    (realFracInclusion hr₁ h u).toLp = u.toLp := (rfl)

@[simp]
theorem fourierLp_realFracInclusion {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h : r₁ ≤ r₂)
    (u : PaperLib.RealFracSobolev E r₂) :
    (realFracInclusion hr₁ h u).fourierLp = u.fourierLp := by
  rw [PaperLib.RealFracSobolev.fourierLp_def, PaperLib.RealFracSobolev.fourierLp_def,
    toLp_realFracInclusion]

/-- Operator norm bound `‖realFracInclusion hr₁ h‖ ≤ √2`. -/
theorem norm_realFracInclusion_le {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h : r₁ ≤ r₂) :
    ‖realFracInclusion (E := E) hr₁ h‖ ≤ Real.sqrt 2 :=
  LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg 2) _

private lemma memLp_evenMul {m : E → ℝ} (hcont : Continuous m) {B : ℝ} (hB : 0 ≤ B)
    (hbnd : ∀ ξ, |m ξ| ≤ B) (f : Lp ℂ 2 (volume : Measure E)) :
    MemLp (fun ξ : E ↦ (m ξ : ℝ) • f ξ) 2 volume := by
  refine ((Lp.memLp f).norm.const_mul B).mono
    (hcont.aestronglyMeasurable.smul (Lp.aestronglyMeasurable f))
    (Eventually.of_forall fun ξ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg hB (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_right (hbnd ξ) (norm_nonneg _)

private lemma memLp_weighted_evenMul {r B : ℝ} (hr : 0 ≤ r) (hB : 0 ≤ B) {m : E → ℝ}
    (hcont : Continuous m) (hbnd : ∀ ξ, |m ξ| ≤ B) (u : PaperLib.RealFracSobolev E r) :
    MemLp (fun ξ : E ↦ ((2 * π * ‖ξ‖) ^ r * m ξ : ℝ) •
      (𝓕 (Complex.ofRealCLM.compLp u.toLp) : Lp ℂ 2 (volume : Measure E)) ξ) 2 volume := by
  have hm_w := PaperLib.RealFracSobolev.memLp_weightedFourier hr u
  have hasm : AEStronglyMeasurable
      (fun ξ : E ↦ ((2 * π * ‖ξ‖) ^ r * m ξ : ℝ) •
        (𝓕 (Complex.ofRealCLM.compLp u.toLp) : Lp ℂ 2 (volume : Measure E)) ξ) volume :=
    ((((continuous_const.mul continuous_norm).rpow_const
      (fun _ ↦ Or.inr hr)).mul hcont).aestronglyMeasurable).smul (Lp.aestronglyMeasurable _)
  refine (hm_w.norm.const_mul B).mono hasm (Eventually.of_forall fun ξ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_mul, Real.norm_of_nonneg (mul_nonneg hB (norm_nonneg _)),
    norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) r),
    PaperLib.RealFracSobolev.fourierLp_def]
  have hle : |m ξ| * ((2 * π * ‖ξ‖) ^ r * ‖(𝓕 (Complex.ofRealCLM.compLp u.toLp) :
      Lp ℂ 2 (volume : Measure E)) ξ‖) ≤
      B * ((2 * π * ‖ξ‖) ^ r * ‖(𝓕 (Complex.ofRealCLM.compLp u.toLp) :
        Lp ℂ 2 (volume : Measure E)) ξ‖) :=
    mul_le_mul_of_nonneg_right (hbnd ξ) (mul_nonneg (Real.rpow_nonneg (by positivity) r)
      (norm_nonneg _))
  calc |(2 * π * ‖ξ‖) ^ r| * |m ξ| *
        ‖(𝓕 (Complex.ofRealCLM.compLp u.toLp) : Lp ℂ 2 (volume : Measure E)) ξ‖
      = |m ξ| * ((2 * π * ‖ξ‖) ^ r *
          ‖(𝓕 (Complex.ofRealCLM.compLp u.toLp) : Lp ℂ 2 (volume : Measure E)) ξ‖) := by
        rw [abs_of_nonneg (Real.rpow_nonneg (by positivity) r)]; ring
    _ ≤ B * ((2 * π * ‖ξ‖) ^ r *
          ‖(𝓕 (Complex.ofRealCLM.compLp u.toLp) : Lp ℂ 2 (volume : Measure E)) ξ‖) := hle

/-- Bounded continuous even real Fourier multiplier `u ↦ 𝓕⁻(m • 𝓕 u)` as a continuous linear
operator on `RealFracSobolev E r` (`0 ≤ r`), with operator norm at most `B`. -/
def evenMultiplierCLM {r B : ℝ} (hr : 0 ≤ r) (hB : 0 ≤ B) {m : E → ℝ}
    (heven : ∀ ξ, m (-ξ) = m ξ) (hcont : Continuous m) (hbnd : ∀ ξ, |m ξ| ≤ B) :
    PaperLib.RealFracSobolev E r →L[ℝ] PaperLib.RealFracSobolev E r :=
  LinearMap.mkContinuous
    { toFun u := TauCeti.RealFracSobolev.ofRealRadialMultiplier hr u.toLp heven
        (memLp_evenMul hcont hB hbnd _) (memLp_weighted_evenMul hr hB hcont hbnd u)
      map_add' u v := by
        refine realFracSobolev_ext_fourierLp_ae ?_
        let wuv := TauCeti.RealFracSobolev.ofRealRadialMultiplier hr (u + v).toLp heven
          (memLp_evenMul hcont hB hbnd _) (memLp_weighted_evenMul hr hB hcont hbnd (u + v))
        let wu := TauCeti.RealFracSobolev.ofRealRadialMultiplier hr u.toLp heven
          (memLp_evenMul hcont hB hbnd _) (memLp_weighted_evenMul hr hB hcont hbnd u)
        let wv := TauCeti.RealFracSobolev.ofRealRadialMultiplier hr v.toLp heven
          (memLp_evenMul hcont hB hbnd _) (memLp_weighted_evenMul hr hB hcont hbnd v)
        change (wuv.fourierLp : E → ℂ) =ᵐ[volume] ((wu + wv).fourierLp : E → ℂ)
        rw [PaperLib.RealFracSobolev.fourierLp_add]
        filter_upwards [TauCeti.RealFracSobolev.fourierLp_ofRealRadialMultiplier_ae hr (u + v).toLp
            heven (memLp_evenMul hcont hB hbnd _) (memLp_weighted_evenMul hr hB hcont hbnd (u + v)),
          TauCeti.RealFracSobolev.fourierLp_ofRealRadialMultiplier_ae hr u.toLp heven
            (memLp_evenMul hcont hB hbnd _) (memLp_weighted_evenMul hr hB hcont hbnd u),
          TauCeti.RealFracSobolev.fourierLp_ofRealRadialMultiplier_ae hr v.toLp heven
            (memLp_evenMul hcont hB hbnd _) (memLp_weighted_evenMul hr hB hcont hbnd v),
          Lp.coeFn_add wu.fourierLp wv.fourierLp,
          Lp.coeFn_add u.fourierLp v.fourierLp] with ξ huv hu hv hadd1 hadd2
        rw [hadd1, Pi.add_apply]
        change (wuv.fourierLp : E → ℂ) ξ = wu.fourierLp ξ + wv.fourierLp ξ
        rw [huv, hu, hv]
        simp_rw [← PaperLib.RealFracSobolev.fourierLp_def]
        rw [PaperLib.RealFracSobolev.fourierLp_add, hadd2, Pi.add_apply, smul_add]
      map_smul' c u := by
        refine realFracSobolev_ext_fourierLp_ae ?_
        let wcu := TauCeti.RealFracSobolev.ofRealRadialMultiplier hr (c • u).toLp heven
          (memLp_evenMul hcont hB hbnd _) (memLp_weighted_evenMul hr hB hcont hbnd (c • u))
        let wu := TauCeti.RealFracSobolev.ofRealRadialMultiplier hr u.toLp heven
          (memLp_evenMul hcont hB hbnd _) (memLp_weighted_evenMul hr hB hcont hbnd u)
        simp only [RingHom.id_apply]
        change (wcu.fourierLp : E → ℂ) =ᵐ[volume] ((c • wu).fourierLp : E → ℂ)
        rw [PaperLib.RealFracSobolev.fourierLp_smul]
        filter_upwards [TauCeti.RealFracSobolev.fourierLp_ofRealRadialMultiplier_ae hr (c • u).toLp
            heven (memLp_evenMul hcont hB hbnd _) (memLp_weighted_evenMul hr hB hcont hbnd (c • u)),
          TauCeti.RealFracSobolev.fourierLp_ofRealRadialMultiplier_ae hr u.toLp heven
            (memLp_evenMul hcont hB hbnd _) (memLp_weighted_evenMul hr hB hcont hbnd u),
          Lp.coeFn_smul (c : ℂ) wu.fourierLp,
          Lp.coeFn_smul (c : ℂ) u.fourierLp] with ξ hcu hu hsm1 hsm2
        rw [hsm1, Pi.smul_apply]
        change (wcu.fourierLp : E → ℂ) ξ = (c : ℂ) • wu.fourierLp ξ
        rw [hcu, hu]
        simp_rw [← PaperLib.RealFracSobolev.fourierLp_def]
        rw [PaperLib.RealFracSobolev.fourierLp_smul, hsm2, Pi.smul_apply, smul_comm] }
    B
    fun u ↦ by
      let w := TauCeti.RealFracSobolev.ofRealRadialMultiplier hr u.toLp heven
        (memLp_evenMul hcont hB hbnd _) (memLp_weighted_evenMul hr hB hcont hbnd u)
      have hw_lp_int : Integrable (fun ξ : E ↦ (m ξ) ^ 2 * ‖u.fourierLp ξ‖ ^ 2) volume := by
        refine ((Lp.memLp w.fourierLp).integrable_norm_rpow two_ne_zero
          ENNReal.ofNat_ne_top).congr ?_
        filter_upwards [TauCeti.RealFracSobolev.fourierLp_ofRealRadialMultiplier_ae hr u.toLp heven
          (memLp_evenMul hcont hB hbnd _) (memLp_weighted_evenMul hr hB hcont hbnd u)] with ξ hξ
        rw [hξ, ENNReal.toReal_ofNat, Real.rpow_two, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          PaperLib.RealFracSobolev.fourierLp_def]
      have hu_lp_int : Integrable (fun ξ : E ↦ ‖u.fourierLp ξ‖ ^ 2) volume := by
        simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
          (Lp.memLp u.fourierLp).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
      have hw_semi_int : Integrable
          (fun ξ : E ↦ ((2 * π * ‖ξ‖) ^ r * m ξ) ^ 2 * ‖u.fourierLp ξ‖ ^ 2) volume := by
        refine ((Lp.memLp w.weightedFourier).integrable_norm_rpow two_ne_zero
          ENNReal.ofNat_ne_top).congr ?_
        filter_upwards [PaperLib.RealFracSobolev.weightedFourier_ae hr w,
          TauCeti.RealFracSobolev.fourierLp_ofRealRadialMultiplier_ae hr u.toLp heven
            (memLp_evenMul hcont hB hbnd _)
            (memLp_weighted_evenMul hr hB hcont hbnd u)] with ξ h1 h2
        rw [h1, h2, ENNReal.toReal_ofNat, Real.rpow_two, norm_smul, norm_smul,
          Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) r), Real.norm_eq_abs,
          mul_pow, mul_pow, mul_pow, sq_abs, PaperLib.RealFracSobolev.fourierLp_def]
        ring
      have hu_semi_int : Integrable
          (fun ξ : E ↦ (2 * π * ‖ξ‖) ^ (2 * r) * ‖u.fourierLp ξ‖ ^ 2) volume := by
        refine ((Lp.memLp u.weightedFourier).integrable_norm_rpow two_ne_zero
          ENNReal.ofNat_ne_top).congr ?_
        filter_upwards [PaperLib.RealFracSobolev.weightedFourier_ae hr u] with ξ hξ
        rw [hξ, ENNReal.toReal_ofNat, Real.rpow_two, norm_smul, Real.norm_of_nonneg (by positivity),
          mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        congr 2; ring
      have hlp_le : ‖w.toLp‖ ^ 2 ≤ B ^ 2 * ‖u.toLp‖ ^ 2 := by
        rw [TauCeti.RealFracSobolev.ofRealRadialMultiplier_toLp,
          TauCeti.norm_sq_realRadialMultiplierLp _ heven _,
          ← u.norm_fourierLp, lp_complex_norm_sq_eq_integral, ← integral_const_mul]
        simp_rw [← PaperLib.RealFracSobolev.fourierLp_def]
        refine integral_mono hw_lp_int (hu_lp_int.const_mul (B ^ 2)) fun ξ ↦ ?_
        exact mul_le_mul_of_nonneg_right ((sq_abs (m ξ)).symm ▸ pow_le_pow_left₀ (abs_nonneg _)
          (hbnd ξ) 2) (sq_nonneg _)
      have hsemi_le : w.fracSeminormSq ≤ B ^ 2 * u.fracSeminormSq := by
        rw [TauCeti.RealFracSobolev.fracSeminormSq_ofRealRadialMultiplier,
          PaperLib.RealFracSobolev.fracSeminormSq_eq_integral hr, ← integral_const_mul]
        simp_rw [← PaperLib.RealFracSobolev.fourierLp_def]
        refine integral_mono hw_semi_int (hu_semi_int.const_mul (B ^ 2)) fun ξ ↦ ?_
        have hpow : ((2 * π * ‖ξ‖) ^ r) ^ 2 = (2 * π * ‖ξ‖) ^ (2 * r) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Nat.cast_ofNat, mul_comm r 2]
        have hm2 : (m ξ) ^ 2 ≤ B ^ 2 :=
          (sq_abs (m ξ)).symm ▸ pow_le_pow_left₀ (abs_nonneg _) (hbnd ξ) 2
        calc ((2 * π * ‖ξ‖) ^ r * m ξ) ^ 2 * ‖u.fourierLp ξ‖ ^ 2
            = (m ξ) ^ 2 * ((2 * π * ‖ξ‖) ^ (2 * r) * ‖u.fourierLp ξ‖ ^ 2) := by
              rw [mul_pow, hpow]; ring
          _ ≤ B ^ 2 * ((2 * π * ‖ξ‖) ^ (2 * r) * ‖u.fourierLp ξ‖ ^ 2) :=
              mul_le_mul_of_nonneg_right hm2 (mul_nonneg (Real.rpow_nonneg (by positivity) _)
                (sq_nonneg _))
      have hsq : ‖w‖ ^ 2 ≤ (B * ‖u‖) ^ 2 := by
        rw [PaperLib.RealFracSobolev.norm_sq_eq, mul_pow, PaperLib.RealFracSobolev.norm_sq_eq]
        linarith
      exact le_of_sq_le_sq hsq (mul_nonneg hB (norm_nonneg u))

/-- Almost-everywhere Fourier transform of `evenMultiplierCLM`. -/
theorem fourierLp_evenMultiplierCLM_ae {r B : ℝ} (hr : 0 ≤ r) (hB : 0 ≤ B) {m : E → ℝ}
    (heven : ∀ ξ, m (-ξ) = m ξ) (hcont : Continuous m) (hbnd : ∀ ξ, |m ξ| ≤ B)
    (u : PaperLib.RealFracSobolev E r) :
    (evenMultiplierCLM hr hB heven hcont hbnd u).fourierLp =ᵐ[volume]
      fun ξ : E ↦ (m ξ : ℝ) • u.fourierLp ξ := by
  change (TauCeti.RealFracSobolev.ofRealRadialMultiplier hr u.toLp heven _ _).fourierLp =ᵐ[volume] _
  exact (TauCeti.RealFracSobolev.fourierLp_ofRealRadialMultiplier_ae hr u.toLp heven _ _).trans
    (Eventually.of_forall fun ξ ↦ by rw [PaperLib.RealFracSobolev.fourierLp_def])

/-- Operator norm bound `‖evenMultiplierCLM hr hB heven hcont hbnd‖ ≤ B`. -/
theorem norm_evenMultiplierCLM_le {r B : ℝ} (hr : 0 ≤ r) (hB : 0 ≤ B) {m : E → ℝ}
    (heven : ∀ ξ, m (-ξ) = m ξ) (hcont : Continuous m) (hbnd : ∀ ξ, |m ξ| ≤ B) :
    ‖evenMultiplierCLM (E := E) hr hB heven hcont hbnd‖ ≤ B :=
  LinearMap.mkContinuous_norm_le _ hB _

private lemma rpow_mul_pow_le (r : ℝ) (d : ℕ) {x : ℝ} (hx : 0 ≤ x)
    {y : ℝ} (hy : |y| ≤ x ^ d) :
    x ^ r * |y| ≤ x ^ (r + d) := by
  by_cases hx0 : x = 0
  · subst hx0
    cases d with
    | zero =>
      simp only [Nat.cast_zero, add_zero, pow_zero] at hy ⊢
      exact mul_le_of_le_one_right (Real.rpow_nonneg le_rfl r) hy
    | succ d' =>
      simp only [zero_pow (Nat.succ_ne_zero d'), abs_nonpos_iff] at hy
      rw [hy, abs_zero, mul_zero]
      exact Real.rpow_nonneg le_rfl _
  · have hpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    calc x ^ r * |y|
        ≤ x ^ r * x ^ d := mul_le_mul_of_nonneg_left hy (Real.rpow_nonneg hx r)
      _ = x ^ (r + (d : ℝ)) := by rw [← Real.rpow_natCast, ← Real.rpow_add hpos]

private lemma memLp_evenDerivMul {r C : ℝ} {d : ℕ} (hr : 0 ≤ r) (hC : 0 ≤ C) {m : E → ℝ}
    (hcont : Continuous m) (hbnd : ∀ ξ, |m ξ| ≤ C * (2 * π * ‖ξ‖) ^ d)
    (u : PaperLib.RealFracSobolev E (r + d)) :
    MemLp (fun ξ : E ↦ (m ξ : ℝ) •
      (𝓕 (Complex.ofRealCLM.compLp u.toLp) : Lp ℂ 2 (volume : Measure E)) ξ) 2 volume := by
  have hw := PaperLib.RealFracSobolev.memLp_weightedFourier (by positivity : 0 ≤ r + (d : ℝ)) u
  have hbound : MemLp (fun ξ : E ↦ C * (‖((2 * π * ‖ξ‖) ^ (r + d) : ℝ) • u.fourierLp ξ‖ +
      ‖u.fourierLp ξ‖)) 2 volume :=
    (hw.norm.add (Lp.memLp u.fourierLp).norm).const_mul C
  have hasm : AEStronglyMeasurable (fun ξ : E ↦ (m ξ : ℝ) •
      (𝓕 (Complex.ofRealCLM.compLp u.toLp) : Lp ℂ 2 (volume : Measure E)) ξ) volume :=
    hcont.aestronglyMeasurable.smul (Lp.aestronglyMeasurable _)
  refine hbound.mono hasm (Eventually.of_forall fun ξ ↦ ?_)
  have h2pi : 0 ≤ 2 * π * ‖ξ‖ := by positivity
  have hpow_le : (2 * π * ‖ξ‖) ^ d ≤ (2 * π * ‖ξ‖) ^ (r + d) + 1 := by
    rcases le_or_gt (2 * π * ‖ξ‖) 1 with hx1 | hx1
    · exact (pow_le_one₀ h2pi hx1).trans (by linarith [Real.rpow_nonneg h2pi (r + d)])
    · calc (2 * π * ‖ξ‖) ^ d
          = (2 * π * ‖ξ‖) ^ (d : ℝ) := (Real.rpow_natCast _ _).symm
        _ ≤ (2 * π * ‖ξ‖) ^ (r + d) := Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)
        _ ≤ (2 * π * ‖ξ‖) ^ (r + d) + 1 := by linarith
  rw [norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg hC (by positivity)),
    norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg h2pi _),
    ← PaperLib.RealFracSobolev.fourierLp_def]
  calc |m ξ| * ‖u.fourierLp ξ‖
      ≤ (C * (2 * π * ‖ξ‖) ^ d) * ‖u.fourierLp ξ‖ :=
        mul_le_mul_of_nonneg_right (hbnd ξ) (norm_nonneg _)
    _ ≤ C * ((2 * π * ‖ξ‖) ^ (r + d) + 1) * ‖u.fourierLp ξ‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hC) (norm_nonneg _)
    _ = C * ((2 * π * ‖ξ‖) ^ (r + d) * ‖u.fourierLp ξ‖ + ‖u.fourierLp ξ‖) := by ring

private lemma memLp_weighted_evenDerivMul {r C : ℝ} {d : ℕ} (hr : 0 ≤ r) (hC : 0 ≤ C) {m : E → ℝ}
    (hcont : Continuous m) (hbnd : ∀ ξ, |m ξ| ≤ C * (2 * π * ‖ξ‖) ^ d)
    (u : PaperLib.RealFracSobolev E (r + d)) :
    MemLp (fun ξ : E ↦ ((2 * π * ‖ξ‖) ^ r * m ξ : ℝ) •
      (𝓕 (Complex.ofRealCLM.compLp u.toLp) : Lp ℂ 2 (volume : Measure E)) ξ) 2 volume := by
  have hw := PaperLib.RealFracSobolev.memLp_weightedFourier (by positivity : 0 ≤ r + (d : ℝ)) u
  have hasm : AEStronglyMeasurable
      (fun ξ : E ↦ ((2 * π * ‖ξ‖) ^ r * m ξ : ℝ) •
        (𝓕 (Complex.ofRealCLM.compLp u.toLp) : Lp ℂ 2 (volume : Measure E)) ξ) volume :=
    ((((continuous_const.mul continuous_norm).rpow_const
      (fun _ ↦ Or.inr hr)).mul hcont).aestronglyMeasurable).smul (Lp.aestronglyMeasurable _)
  refine (hw.norm.const_mul C).mono hasm (Eventually.of_forall fun ξ ↦ ?_)
  have h2pi : 0 ≤ 2 * π * ‖ξ‖ := by positivity
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg h2pi r),
    Real.norm_of_nonneg (mul_nonneg hC (norm_nonneg _)),
    norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg h2pi _),
    ← PaperLib.RealFracSobolev.fourierLp_def]
  rcases eq_or_lt_of_le hC with rfl | hCpos
  · simp only [zero_mul, abs_nonpos_iff] at hbnd
    simp [hbnd ξ]
  · have hm_div : |m ξ / C| ≤ (2 * π * ‖ξ‖) ^ d := by
      rw [abs_div, abs_of_pos hCpos, div_le_iff₀ hCpos]
      exact (hbnd ξ).trans_eq (mul_comm C _)
    have hrpow := rpow_mul_pow_le r d h2pi hm_div
    have heq : (2 * π * ‖ξ‖) ^ r * |m ξ| = C * ((2 * π * ‖ξ‖) ^ r * |m ξ / C|) := by
      rw [abs_div, abs_of_pos hCpos]; field_simp [hCpos.ne']
    rw [heq]
    calc C * ((2 * π * ‖ξ‖) ^ r * |m ξ / C|) * ‖u.fourierLp ξ‖
        ≤ C * (2 * π * ‖ξ‖) ^ (r + d) * ‖u.fourierLp ξ‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow hCpos.le) (norm_nonneg _)
      _ = C * ((2 * π * ‖ξ‖) ^ (r + d) * ‖u.fourierLp ξ‖) := by ring

/-- Derivative-order even real Fourier multiplier
`RealFracSobolev E (r + d) →L[ℝ] RealFracSobolev E r` for symbols satisfying
`|m ξ| ≤ C * (2 * π * ‖ξ‖) ^ d` (`0 ≤ r`, `0 ≤ C`), with operator norm at most `√2 * C`. -/
def evenDerivMultiplierCLM {r C : ℝ} {d : ℕ} (hr : 0 ≤ r) (hC : 0 ≤ C) {m : E → ℝ}
    (heven : ∀ ξ, m (-ξ) = m ξ) (hcont : Continuous m)
    (hbnd : ∀ ξ, |m ξ| ≤ C * (2 * π * ‖ξ‖) ^ d) :
    PaperLib.RealFracSobolev E (r + d) →L[ℝ] PaperLib.RealFracSobolev E r :=
  LinearMap.mkContinuous
    { toFun u := TauCeti.RealFracSobolev.ofRealRadialMultiplier hr u.toLp heven
        (memLp_evenDerivMul hr hC hcont hbnd u) (memLp_weighted_evenDerivMul hr hC hcont hbnd u)
      map_add' u v := by
        refine realFracSobolev_ext_fourierLp_ae ?_
        let wuv := TauCeti.RealFracSobolev.ofRealRadialMultiplier hr (u + v).toLp heven
          (memLp_evenDerivMul hr hC hcont hbnd (u + v))
          (memLp_weighted_evenDerivMul hr hC hcont hbnd (u + v))
        let wu := TauCeti.RealFracSobolev.ofRealRadialMultiplier hr u.toLp heven
          (memLp_evenDerivMul hr hC hcont hbnd u)
          (memLp_weighted_evenDerivMul hr hC hcont hbnd u)
        let wv := TauCeti.RealFracSobolev.ofRealRadialMultiplier hr v.toLp heven
          (memLp_evenDerivMul hr hC hcont hbnd v)
          (memLp_weighted_evenDerivMul hr hC hcont hbnd v)
        change (wuv.fourierLp : E → ℂ) =ᵐ[volume] ((wu + wv).fourierLp : E → ℂ)
        rw [PaperLib.RealFracSobolev.fourierLp_add]
        filter_upwards [TauCeti.RealFracSobolev.fourierLp_ofRealRadialMultiplier_ae hr (u + v).toLp
            heven (memLp_evenDerivMul hr hC hcont hbnd (u + v))
            (memLp_weighted_evenDerivMul hr hC hcont hbnd (u + v)),
          TauCeti.RealFracSobolev.fourierLp_ofRealRadialMultiplier_ae hr u.toLp heven
            (memLp_evenDerivMul hr hC hcont hbnd u)
            (memLp_weighted_evenDerivMul hr hC hcont hbnd u),
          TauCeti.RealFracSobolev.fourierLp_ofRealRadialMultiplier_ae hr v.toLp heven
            (memLp_evenDerivMul hr hC hcont hbnd v)
            (memLp_weighted_evenDerivMul hr hC hcont hbnd v),
          Lp.coeFn_add wu.fourierLp wv.fourierLp,
          Lp.coeFn_add u.fourierLp v.fourierLp] with ξ huv hu hv hadd1 hadd2
        rw [hadd1, Pi.add_apply]
        change (wuv.fourierLp : E → ℂ) ξ = wu.fourierLp ξ + wv.fourierLp ξ
        rw [huv, hu, hv]
        simp_rw [← PaperLib.RealFracSobolev.fourierLp_def]
        rw [PaperLib.RealFracSobolev.fourierLp_add, hadd2, Pi.add_apply, smul_add]
      map_smul' c u := by
        refine realFracSobolev_ext_fourierLp_ae ?_
        let wcu := TauCeti.RealFracSobolev.ofRealRadialMultiplier hr (c • u).toLp heven
          (memLp_evenDerivMul hr hC hcont hbnd (c • u))
          (memLp_weighted_evenDerivMul hr hC hcont hbnd (c • u))
        let wu := TauCeti.RealFracSobolev.ofRealRadialMultiplier hr u.toLp heven
          (memLp_evenDerivMul hr hC hcont hbnd u)
          (memLp_weighted_evenDerivMul hr hC hcont hbnd u)
        simp only [RingHom.id_apply]
        change (wcu.fourierLp : E → ℂ) =ᵐ[volume] ((c • wu).fourierLp : E → ℂ)
        rw [PaperLib.RealFracSobolev.fourierLp_smul]
        filter_upwards [TauCeti.RealFracSobolev.fourierLp_ofRealRadialMultiplier_ae hr (c • u).toLp
            heven (memLp_evenDerivMul hr hC hcont hbnd (c • u))
            (memLp_weighted_evenDerivMul hr hC hcont hbnd (c • u)),
          TauCeti.RealFracSobolev.fourierLp_ofRealRadialMultiplier_ae hr u.toLp heven
            (memLp_evenDerivMul hr hC hcont hbnd u)
            (memLp_weighted_evenDerivMul hr hC hcont hbnd u),
          Lp.coeFn_smul (c : ℂ) wu.fourierLp,
          Lp.coeFn_smul (c : ℂ) u.fourierLp] with ξ hcu hu hsm1 hsm2
        rw [hsm1, Pi.smul_apply]
        change (wcu.fourierLp : E → ℂ) ξ = (c : ℂ) • wu.fourierLp ξ
        rw [hcu, hu]
        simp_rw [← PaperLib.RealFracSobolev.fourierLp_def]
        rw [PaperLib.RealFracSobolev.fourierLp_smul, hsm2, Pi.smul_apply, smul_comm] }
    (Real.sqrt 2 * C)
    fun u ↦ by
      let w := TauCeti.RealFracSobolev.ofRealRadialMultiplier hr u.toLp heven
        (memLp_evenDerivMul hr hC hcont hbnd u) (memLp_weighted_evenDerivMul hr hC hcont hbnd u)
      have hw_lp_int : Integrable (fun ξ : E ↦ (m ξ) ^ 2 * ‖u.fourierLp ξ‖ ^ 2) volume := by
        refine ((Lp.memLp w.fourierLp).integrable_norm_rpow two_ne_zero
          ENNReal.ofNat_ne_top).congr ?_
        filter_upwards [TauCeti.RealFracSobolev.fourierLp_ofRealRadialMultiplier_ae hr u.toLp heven
          (memLp_evenDerivMul hr hC hcont hbnd u)
          (memLp_weighted_evenDerivMul hr hC hcont hbnd u)] with ξ hξ
        rw [hξ, ENNReal.toReal_ofNat, Real.rpow_two, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          PaperLib.RealFracSobolev.fourierLp_def]
      have hu_lp_int : Integrable (fun ξ : E ↦ ‖u.fourierLp ξ‖ ^ 2) volume := by
        simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
          (Lp.memLp u.fourierLp).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
      have hw_semi_int : Integrable
          (fun ξ : E ↦ ((2 * π * ‖ξ‖) ^ r * m ξ) ^ 2 * ‖u.fourierLp ξ‖ ^ 2) volume := by
        refine ((Lp.memLp w.weightedFourier).integrable_norm_rpow two_ne_zero
          ENNReal.ofNat_ne_top).congr ?_
        filter_upwards [PaperLib.RealFracSobolev.weightedFourier_ae hr w,
          TauCeti.RealFracSobolev.fourierLp_ofRealRadialMultiplier_ae hr u.toLp heven
            (memLp_evenDerivMul hr hC hcont hbnd u)
            (memLp_weighted_evenDerivMul hr hC hcont hbnd u)] with ξ h1 h2
        rw [h1, h2, ENNReal.toReal_ofNat, Real.rpow_two, norm_smul, norm_smul,
          Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) r), Real.norm_eq_abs,
          mul_pow, mul_pow, mul_pow, sq_abs, PaperLib.RealFracSobolev.fourierLp_def]
        ring
      have hu_semi_int : Integrable
          (fun ξ : E ↦ (2 * π * ‖ξ‖) ^ (2 * (r + d)) * ‖u.fourierLp ξ‖ ^ 2) volume := by
        refine ((Lp.memLp u.weightedFourier).integrable_norm_rpow two_ne_zero
          ENNReal.ofNat_ne_top).congr ?_
        filter_upwards [PaperLib.RealFracSobolev.weightedFourier_ae (by positivity) u] with ξ hξ
        rw [hξ, ENNReal.toReal_ofNat, Real.rpow_two, norm_smul, Real.norm_of_nonneg (by positivity),
          mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        congr 2; ring
      have hlp_le : ‖w.toLp‖ ^ 2 ≤ C ^ 2 * (u.fracSeminormSq + ‖u.toLp‖ ^ 2) := by
        rw [TauCeti.RealFracSobolev.ofRealRadialMultiplier_toLp,
          TauCeti.norm_sq_realRadialMultiplierLp _ heven _,
          PaperLib.RealFracSobolev.fracSeminormSq_eq_integral (by positivity),
          ← u.norm_fourierLp, lp_complex_norm_sq_eq_integral,
          ← integral_add hu_semi_int hu_lp_int, ← integral_const_mul]
        simp_rw [← PaperLib.RealFracSobolev.fourierLp_def]
        refine integral_mono hw_lp_int ((hu_semi_int.add hu_lp_int).const_mul (C ^ 2)) fun ξ ↦ ?_
        have h2pi : 0 ≤ 2 * π * ‖ξ‖ := by positivity
        have hm2 : (m ξ) ^ 2 ≤ C ^ 2 * ((2 * π * ‖ξ‖) ^ (2 * (r + d)) + 1) := by
          have hm1 : (m ξ) ^ 2 ≤ (C * (2 * π * ‖ξ‖) ^ d) ^ 2 :=
            (sq_abs (m ξ)).symm ▸ pow_le_pow_left₀ (abs_nonneg _) (hbnd ξ) 2
          have hpow2 : ((2 * π * ‖ξ‖) ^ d) ^ 2 = (2 * π * ‖ξ‖) ^ (2 * (d : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul h2pi]
            congr 1; ring
          have hr2 := two_pi_norm_rpow_le_add_one (Nat.cast_nonneg d)
            (by linarith : (d : ℝ) ≤ r + d) (2 * π * ‖ξ‖) h2pi
          calc (m ξ) ^ 2
              ≤ C ^ 2 * ((2 * π * ‖ξ‖) ^ d) ^ 2 := by rw [mul_pow] at hm1; exact hm1
            _ = C ^ 2 * (2 * π * ‖ξ‖) ^ (2 * (d : ℝ)) := by rw [hpow2]
            _ ≤ C ^ 2 * ((2 * π * ‖ξ‖) ^ (2 * (r + d)) + 1) :=
                mul_le_mul_of_nonneg_left hr2 (sq_nonneg C)
        calc (m ξ) ^ 2 * ‖u.fourierLp ξ‖ ^ 2
            ≤ C ^ 2 * ((2 * π * ‖ξ‖) ^ (2 * (r + d)) + 1) * ‖u.fourierLp ξ‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hm2 (sq_nonneg _)
          _ = C ^ 2 * ((2 * π * ‖ξ‖) ^ (2 * (r + d)) * ‖u.fourierLp ξ‖ ^ 2 +
                ‖u.fourierLp ξ‖ ^ 2) := by ring
      have hsemi_le : w.fracSeminormSq ≤ C ^ 2 * u.fracSeminormSq := by
        rw [TauCeti.RealFracSobolev.fracSeminormSq_ofRealRadialMultiplier,
          PaperLib.RealFracSobolev.fracSeminormSq_eq_integral (by positivity), ← integral_const_mul]
        simp_rw [← PaperLib.RealFracSobolev.fourierLp_def]
        refine integral_mono hw_semi_int (hu_semi_int.const_mul (C ^ 2)) fun ξ ↦ ?_
        have h2pi : 0 ≤ 2 * π * ‖ξ‖ := by positivity
        have hbd_sq : ((2 * π * ‖ξ‖) ^ r * m ξ) ^ 2 ≤ C ^ 2 * (2 * π * ‖ξ‖) ^ (2 * (r + d)) := by
          rcases eq_or_lt_of_le hC with rfl | hCpos
          · have hm0 := hbnd ξ
            simp only [zero_mul, abs_nonpos_iff] at hm0
            simp [hm0]
          · have hm_div : |m ξ / C| ≤ (2 * π * ‖ξ‖) ^ d := by
              rw [abs_div, abs_of_pos hCpos, div_le_iff₀ hCpos]
              exact (hbnd ξ).trans_eq (mul_comm C _)
            have hrpow := rpow_mul_pow_le r d h2pi hm_div
            have hsq1 : ((2 * π * ‖ξ‖) ^ r * |m ξ / C|) ^ 2 ≤ ((2 * π * ‖ξ‖) ^ (r + d)) ^ 2 :=
              pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg h2pi r) (abs_nonneg _)) hrpow 2
            have heq1 : ((2 * π * ‖ξ‖) ^ r * m ξ) ^ 2 =
                C ^ 2 * ((2 * π * ‖ξ‖) ^ r * |m ξ / C|) ^ 2 := by
              rw [mul_pow, mul_pow, sq_abs, div_pow]
              field_simp [hCpos.ne']
            have heq2 : ((2 * π * ‖ξ‖) ^ (r + d)) ^ 2 = (2 * π * ‖ξ‖) ^ (2 * (r + d)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul h2pi, Nat.cast_ofNat, mul_comm (r + d) 2]
            rw [heq1, ← heq2]
            exact mul_le_mul_of_nonneg_left hsq1 (sq_nonneg C)
        exact (mul_le_mul_of_nonneg_right hbd_sq (sq_nonneg ‖u.fourierLp ξ‖)).trans_eq
          (mul_assoc _ _ _)
      have hsq : ‖w‖ ^ 2 ≤ (Real.sqrt 2 * C * ‖u‖) ^ 2 := by
        rw [PaperLib.RealFracSobolev.norm_sq_eq, mul_pow, mul_pow, Real.sq_sqrt zero_le_two,
          PaperLib.RealFracSobolev.norm_sq_eq]
        linarith [mul_nonneg (sq_nonneg C) (sq_nonneg ‖u.toLp‖),
          mul_nonneg (sq_nonneg C) (PaperLib.RealFracSobolev.fracSeminormSq_nonneg u)]
      exact le_of_sq_le_sq hsq (mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2) hC) (norm_nonneg u))

/-- Almost-everywhere Fourier transform of `evenDerivMultiplierCLM`. -/
theorem fourierLp_evenDerivMultiplierCLM_ae {r C : ℝ} {d : ℕ} (hr : 0 ≤ r) (hC : 0 ≤ C)
    {m : E → ℝ} (heven : ∀ ξ, m (-ξ) = m ξ) (hcont : Continuous m)
    (hbnd : ∀ ξ, |m ξ| ≤ C * (2 * π * ‖ξ‖) ^ d) (u : PaperLib.RealFracSobolev E (r + d)) :
    (evenDerivMultiplierCLM hr hC heven hcont hbnd u).fourierLp =ᵐ[volume]
      fun ξ : E ↦ (m ξ : ℝ) • u.fourierLp ξ := by
  change (TauCeti.RealFracSobolev.ofRealRadialMultiplier hr u.toLp heven _ _).fourierLp =ᵐ[volume] _
  exact (TauCeti.RealFracSobolev.fourierLp_ofRealRadialMultiplier_ae hr u.toLp heven _ _).trans
    (Eventually.of_forall fun ξ ↦ by rw [PaperLib.RealFracSobolev.fourierLp_def])

/-- Operator norm bound `‖evenDerivMultiplierCLM hr hC heven hcont hbnd‖ ≤ √2 * C`. -/
theorem norm_evenDerivMultiplierCLM_le {r C : ℝ} {d : ℕ} (hr : 0 ≤ r) (hC : 0 ≤ C)
    {m : E → ℝ} (heven : ∀ ξ, m (-ξ) = m ξ) (hcont : Continuous m)
    (hbnd : ∀ ξ, |m ξ| ≤ C * (2 * π * ‖ξ‖) ^ d) :
    ‖evenDerivMultiplierCLM (E := E) hr hC heven hcont hbnd‖ ≤ Real.sqrt 2 * C :=
  LinearMap.mkContinuous_norm_le _ (mul_nonneg (Real.sqrt_nonneg 2) hC) _

/-- Continuous weak Laplacian `Δ : RealFracSobolev E (r + 2) →L[ℝ] RealFracSobolev E r` for
`0 ≤ r`, with Fourier symbol `-(2π‖ξ‖)^2` and operator norm at most `√2`. -/
def weakLaplacianRealFrac {r : ℝ} (hr : 0 ≤ r) :
    PaperLib.RealFracSobolev E (r + (2 : ℕ)) →L[ℝ] PaperLib.RealFracSobolev E r :=
  evenDerivMultiplierCLM (E := E) hr zero_le_one (m := fun ξ : E ↦ -((2 * π * ‖ξ‖) ^ 2))
    (fun ξ ↦ by simp) (by fun_prop) fun ξ ↦ by
      rw [abs_neg, one_mul, abs_of_nonneg (sq_nonneg _)]

/-- Almost-everywhere Fourier transform of `weakLaplacianRealFrac`. -/
theorem fourierLp_weakLaplacianRealFrac_ae {r : ℝ} (hr : 0 ≤ r)
    (u : PaperLib.RealFracSobolev E (r + (2 : ℕ))) :
    (weakLaplacianRealFrac hr u).fourierLp =ᵐ[volume]
      fun ξ : E ↦ (-(2 * π * ‖ξ‖) ^ 2 : ℝ) • u.fourierLp ξ :=
  fourierLp_evenDerivMultiplierCLM_ae hr zero_le_one _ (by fun_prop) _ u

/-- Operator norm bound `‖weakLaplacianRealFrac hr‖ ≤ √2`. -/
theorem norm_weakLaplacianRealFrac_le {r : ℝ} (hr : 0 ≤ r) :
    ‖weakLaplacianRealFrac (E := E) hr‖ ≤ Real.sqrt 2 :=
  (norm_evenDerivMultiplierCLM_le hr zero_le_one _ (by fun_prop) _).trans_eq (mul_one _)

/-- Compatibility between `weakLaplacianRealFrac` and `TauCeti.RealFracSobolev.weakLaplacianLp`. -/
theorem toLp_weakLaplacianRealFrac {r : ℝ} (hr : 0 ≤ r)
    (u : PaperLib.RealFracSobolev E (r + (2 : ℕ))) :
    (weakLaplacianRealFrac hr u).toLp =
      TauCeti.RealFracSobolev.weakLaplacianLp
        (realFracInclusion zero_le_two (by simp [hr] : (2 : ℝ) ≤ r + (2 : ℕ)) u) := by
  let u₂ := realFracInclusion zero_le_two (by simp [hr] : (2 : ℝ) ≤ r + (2 : ℕ)) u
  have hcomp : Complex.ofRealCLM.compLp (weakLaplacianRealFrac hr u).toLp =
      Complex.ofRealCLM.compLp (TauCeti.RealFracSobolev.weakLaplacianLp u₂) := by
    refine (MeasureTheory.Lp.fourierTransformₗᵢ E ℂ).injective (Lp.ext ?_)
    filter_upwards [fourierLp_weakLaplacianRealFrac_ae hr u,
      TauCeti.RealFracSobolev.fourier_weakLaplacianLp_ae u₂] with ξ h1 h2
    rw [PaperLib.RealFracSobolev.fourierLp_def] at h1
    change (𝓕 (Complex.ofRealCLM.compLp (weakLaplacianRealFrac hr u).toLp) :
        Lp ℂ 2 (volume : Measure E)) ξ =
      (𝓕 (Complex.ofRealCLM.compLp (TauCeti.RealFracSobolev.weakLaplacianLp u₂)) :
        Lp ℂ 2 (volume : Measure E)) ξ
    rw [h1, h2, fourierLp_realFracInclusion, TauCeti.laplacianSymbol_apply]
    congr 1; ring
  refine Lp.ext ?_
  filter_upwards [Complex.ofRealCLM.coeFn_compLp (weakLaplacianRealFrac hr u).toLp,
    Complex.ofRealCLM.coeFn_compLp (TauCeti.RealFracSobolev.weakLaplacianLp u₂)] with x h1 h2
  have hval : Complex.ofRealCLM.compLp (weakLaplacianRealFrac hr u).toLp x =
      Complex.ofRealCLM.compLp (TauCeti.RealFracSobolev.weakLaplacianLp u₂) x := by
    rw [hcomp]
  rw [h1, h2, Complex.ofRealCLM_apply, Complex.ofRealCLM_apply] at hval
  exact Complex.ofReal_inj.mp hval

end RealFracMultipliers

section WkpCalderonEquivalence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma volume_eq_restrict_top :
    (volume : Measure E) = (volume : Measure E).restrict ((⊤ : Opens E) : Set E) := by simp

private def wkpToRealFracLinear (k : ℕ) :
    TauCeti.Wkp (volume : Measure E) ⊤ 2 k →ₗ[ℝ] PaperLib.RealFracSobolev E k where
  toFun u :=
    ⟨(TauCeti.castLpₗᵢ (𝕜 := ℝ) (volume_eq_restrict_top (E := E))).symm (TauCeti.Wkp.value k u),
      (MeasureTheory.Lp.memSobolev_natCast_iff_exists_wkp_value_eq (p := 2) ENNReal.one_lt_two
        ENNReal.ofNat_ne_top k _).mpr
        ⟨u, Eventually.of_forall fun x ↦ by
          rw [TauCeti.castLpₗᵢ_symm, TauCeti.coeFn_castLpₗᵢ]⟩⟩
  map_add' u v := PaperLib.RealFracSobolev.ext <| by
    simp only [PaperLib.RealFracSobolev.toLp_add, ← TauCeti.Wkp.valueL_apply, map_add]
  map_smul' c u := PaperLib.RealFracSobolev.ext <| by
    simp only [RingHom.id_apply, PaperLib.RealFracSobolev.toLp_smul, ← TauCeti.Wkp.valueL_apply,
      map_smul]

private lemma isClosed_graph_wkpToRealFracLinear (k : ℕ) :
    IsClosed ((wkpToRealFracLinear (E := E) k).graph :
      Set (TauCeti.Wkp (volume : Measure E) ⊤ 2 k × PaperLib.RealFracSobolev E k)) := by
  let L₁ : (TauCeti.Wkp (volume : Measure E) ⊤ 2 k × PaperLib.RealFracSobolev E k) →
      Lp ℝ 2 (volume : Measure E) := fun p ↦
    (TauCeti.castLpₗᵢ (𝕜 := ℝ) (volume_eq_restrict_top (E := E))).symm (TauCeti.Wkp.valueL k p.1)
  let L₂ : (TauCeti.Wkp (volume : Measure E) ⊤ 2 k × PaperLib.RealFracSobolev E k) →
      Lp ℝ 2 (volume : Measure E) := fun p ↦ PaperLib.RealFracSobolev.toLpCLM p.2
  have hcont₁ : Continuous L₁ :=
    (TauCeti.castLpₗᵢ (𝕜 := ℝ) (volume_eq_restrict_top (E := E))).symm.continuous.comp
      ((TauCeti.Wkp.valueL k).continuous.comp continuous_fst)
  have hcont₂ : Continuous L₂ :=
    PaperLib.RealFracSobolev.toLpCLM.continuous.comp continuous_snd
  have heq : ((wkpToRealFracLinear (E := E) k).graph :
      Set (TauCeti.Wkp (volume : Measure E) ⊤ 2 k × PaperLib.RealFracSobolev E k)) =
      {p | L₁ p = L₂ p} := by
    ext ⟨u, v⟩
    simp only [SetLike.mem_coe, LinearMap.mem_graph_iff, Set.mem_ofPred_eq, L₁, L₂,
      PaperLib.RealFracSobolev.toLpCLM_apply, TauCeti.Wkp.valueL_apply]
    constructor
    · intro h
      rw [h]
      rfl
    · intro h
      exact PaperLib.RealFracSobolev.ext h.symm
  rw [heq]
  exact isClosed_eq hcont₁ hcont₂

private def wkpToRealFracCLM (k : ℕ) :
    TauCeti.Wkp (volume : Measure E) ⊤ 2 k →L[ℝ] PaperLib.RealFracSobolev E k :=
  ContinuousLinearMap.ofIsClosedGraph (isClosed_graph_wkpToRealFracLinear k)

/-- **Calderón topological linear equivalence**
`Wkp volume ⊤ 2 k ≃L[ℝ] RealFracSobolev E k` for every integer Sobolev order `k : ℕ`. -/
def wkpToRealFracSobolevCLE (k : ℕ) :
    TauCeti.Wkp (volume : Measure E) ⊤ 2 k ≃L[ℝ] PaperLib.RealFracSobolev E k :=
  ContinuousLinearEquiv.ofBijective (wkpToRealFracCLM k)
    (by
      rw [LinearMap.ker_eq_bot]
      intro u v huv
      have hlp : TauCeti.Wkp.value k u = TauCeti.Wkp.value k v := by
        have hto : (wkpToRealFracCLM k u).toLp = (wkpToRealFracCLM k v).toLp :=
          congrArg PaperLib.RealFracSobolev.toLp huv
        exact (TauCeti.castLpₗᵢ (𝕜 := ℝ) (volume_eq_restrict_top (E := E))).symm.injective hto
      exact TauCeti.Wkp.ext k hlp)
    (by
      rw [LinearMap.range_eq_top]
      intro v
      obtain ⟨u, hu⟩ := (MeasureTheory.Lp.memSobolev_natCast_iff_exists_wkp_value_eq (p := 2)
        ENNReal.one_lt_two ENNReal.ofNat_ne_top k v.toLp).mp v.mem_sobolev
      refine ⟨u, PaperLib.RealFracSobolev.ext (Lp.ext ?_)⟩
      change ((TauCeti.castLpₗᵢ (𝕜 := ℝ) (volume_eq_restrict_top (E := E))).symm
        (TauCeti.Wkp.value k u) : E → ℝ) =ᵐ[volume] v.toLp
      filter_upwards [hu] with x hx
      rw [TauCeti.castLpₗᵢ_symm, TauCeti.coeFn_castLpₗᵢ]
      exact hx)

@[simp]
theorem toLp_wkpToRealFracSobolevCLE (k : ℕ) (u : TauCeti.Wkp (volume : Measure E) ⊤ 2 k) :
    (wkpToRealFracSobolevCLE k u).toLp =
      (TauCeti.castLpₗᵢ (𝕜 := ℝ)
        (by simp : (volume : Measure E) =
          (volume : Measure E).restrict ((⊤ : Opens E) : Set E))).symm
        (TauCeti.Wkp.value k u) :=
  (rfl)

/-- Lowering Sobolev order commutes with `wkpToRealFracSobolevCLE` and `realFracInclusion`. -/
theorem wkpToRealFracSobolevCLE_lowerOrderIter {j k : ℕ} (h : j ≤ k)
    (u : TauCeti.Wkp (volume : Measure E) ⊤ 2 k) :
    wkpToRealFracSobolevCLE j (TauCeti.Wkp.lowerOrderIter h u) =
      realFracInclusion (Nat.cast_nonneg j) (Nat.cast_le.mpr h) (wkpToRealFracSobolevCLE k u) := by
  refine PaperLib.RealFracSobolev.ext ?_
  rw [toLp_wkpToRealFracSobolevCLE, TauCeti.Wkp.value_lowerOrderIter,
    toLp_realFracInclusion, toLp_wkpToRealFracSobolevCLE]

/-- Arbitrary-order continuous weak Laplacian `Wkp volume ⊤ 2 a →L[ℝ] Wkp volume ⊤ 2 b` for any
`b + 2 ≤ a`, conjugated from `weakLaplacianRealFrac` through `wkpToRealFracSobolevCLE`. -/
def wkpLaplacianGeneral {a b : ℕ} (hab : b + 2 ≤ a) :
    TauCeti.Wkp (volume : Measure E) ⊤ 2 a →L[ℝ] TauCeti.Wkp (volume : Measure E) ⊤ 2 b :=
  let toB : PaperLib.RealFracSobolev E b →L[ℝ] TauCeti.Wkp (volume : Measure E) ⊤ 2 b :=
    (wkpToRealFracSobolevCLE (E := E) b).symm.toContinuousLinearMap
  let fromA : TauCeti.Wkp (volume : Measure E) ⊤ 2 a →L[ℝ] PaperLib.RealFracSobolev E a :=
    (wkpToRealFracSobolevCLE (E := E) a).toContinuousLinearMap
  let incl : PaperLib.RealFracSobolev E a →L[ℝ] PaperLib.RealFracSobolev E ((b : ℝ) + (2 : ℕ)) :=
    realFracInclusion (E := E) (by positivity) (by exact_mod_cast hab)
  let lap : PaperLib.RealFracSobolev E ((b : ℝ) + (2 : ℕ)) →L[ℝ] PaperLib.RealFracSobolev E b :=
    weakLaplacianRealFrac (E := E) (Nat.cast_nonneg b)
  toB.comp (lap.comp (incl.comp fromA))

/-- Conjugation identity: `wkpToRealFracSobolevCLE b (wkpLaplacianGeneral hab u)` coincides with
`weakLaplacianRealFrac` applied to the included Fourier-Sobolev field. -/
@[simp]
theorem wkpToRealFracSobolevCLE_wkpLaplacianGeneral {a b : ℕ} (hab : b + 2 ≤ a)
    (u : TauCeti.Wkp (volume : Measure E) ⊤ 2 a) :
    wkpToRealFracSobolevCLE b (wkpLaplacianGeneral hab u) =
      weakLaplacianRealFrac (Nat.cast_nonneg b)
        (realFracInclusion (by positivity : (0 : ℝ) ≤ (b : ℝ) + (2 : ℕ))
          (by exact_mod_cast hab : (b : ℝ) + (2 : ℕ) ≤ (a : ℝ))
          (wkpToRealFracSobolevCLE a u)) := by
  dsimp only [wkpLaplacianGeneral, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe]
  exact (wkpToRealFracSobolevCLE (E := E) b).apply_symm_apply _

private lemma castLp_weakLaplacianL_eq (v : TauCeti.Wkp (volume : Measure E) ⊤ 2 2) :
    (TauCeti.castLpₗᵢ (𝕜 := ℝ) (volume_eq_restrict_top (E := E))).symm
        (TauCeti.Wkp.weakLaplacianL v) =
      TauCeti.RealFracSobolev.weakLaplacianLp (wkpToRealFracSobolevCLE 2 v) := by
  have hae : ((TauCeti.castLpₗᵢ (𝕜 := ℝ) (volume_eq_restrict_top (E := E))).symm
        (TauCeti.Wkp.weakLaplacianL v) : E → ℝ) =ᵐ[volume]
      (TauCeti.RealFracSobolev.weakLaplacianLp (wkpToRealFracSobolevCLE 2 v) : E → ℝ) := by
    refine ae_eq_of_integral_contDiff_smul_eq
      ((Lp.memLp _).locallyIntegrable one_le_two)
      ((Lp.memLp _).locallyIntegrable one_le_two) fun g hg hgs ↦ ?_
    let φ : 𝓓((⊤ : Opens E), ℝ) := ⟨g, hg, hgs, by simp⟩
    have h1 := TauCeti.Wkp.integral_laplacian_smul_eq_weakLaplacianL v φ
    have h2 := TauCeti.RealFracSobolev.integral_mul_laplacian_eq_weakLaplacianLp
      (wkpToRealFracSobolevCLE 2 v) hg hgs
    have hlhs : ∫ x : E, Δ g x • (TauCeti.Wkp.value 2 v : E → ℝ) x ∂volume =
        ∫ x : E, (wkpToRealFracSobolevCLE 2 v) x * Δ g x ∂volume := by
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      change Δ g x * (TauCeti.Wkp.value 2 v : E → ℝ) x =
        ((wkpToRealFracSobolevCLE 2 v).toLp : E → ℝ) x * Δ g x
      rw [toLp_wkpToRealFracSobolevCLE, TauCeti.castLpₗᵢ_symm, TauCeti.coeFn_castLpₗᵢ, mul_comm]
    have hrhs1 : ∫ x : E, g x • (TauCeti.Wkp.weakLaplacianL v : E → ℝ) x ∂volume =
        ∫ x : E, g x • ((TauCeti.castLpₗᵢ (𝕜 := ℝ) (volume_eq_restrict_top (E := E))).symm
          (TauCeti.Wkp.weakLaplacianL v) : E → ℝ) x ∂volume := by
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [TauCeti.castLpₗᵢ_symm, TauCeti.coeFn_castLpₗᵢ]
    have hrhs2 : ∫ x : E, (TauCeti.RealFracSobolev.weakLaplacianLp
          (wkpToRealFracSobolevCLE 2 v) : E → ℝ) x * g x ∂volume =
        ∫ x : E, g x • (TauCeti.RealFracSobolev.weakLaplacianLp
          (wkpToRealFracSobolevCLE 2 v) : E → ℝ) x ∂volume := by
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [smul_eq_mul, mul_comm]
    rw [← hrhs1, ← hrhs2]
    exact h1.symm.trans (hlhs.trans h2)
  exact Lp.ext hae

/-- `Wkp.value b (wkpLaplacianGeneral hab u)` coincides with `TauCeti.Wkp.weakLaplacianL`
applied to the 2nd-order projection `Wkp.lowerOrderIter _ u`. -/
theorem value_wkpLaplacianGeneral {a b : ℕ} (hab : b + 2 ≤ a)
    (u : TauCeti.Wkp (volume : Measure E) ⊤ 2 a) :
    TauCeti.Wkp.value b (wkpLaplacianGeneral hab u) =
      TauCeti.Wkp.weakLaplacianL (TauCeti.Wkp.lowerOrderIter (by omega : 2 ≤ a) u) := by
  apply (TauCeti.castLpₗᵢ (𝕜 := ℝ) (volume_eq_restrict_top (E := E))).symm.injective
  have h1 : (TauCeti.castLpₗᵢ (𝕜 := ℝ) (volume_eq_restrict_top (E := E))).symm
        (TauCeti.Wkp.value b (wkpLaplacianGeneral hab u)) =
      (wkpToRealFracSobolevCLE b (wkpLaplacianGeneral hab u)).toLp := rfl
  have h2 : wkpToRealFracSobolevCLE b (wkpLaplacianGeneral hab u) =
      weakLaplacianRealFrac (Nat.cast_nonneg b)
        (realFracInclusion (by positivity : (0 : ℝ) ≤ (b : ℝ) + (2 : ℕ))
          (by exact_mod_cast hab : (b : ℝ) + (2 : ℕ) ≤ (a : ℝ))
          (wkpToRealFracSobolevCLE a u)) := by
    dsimp only [wkpLaplacianGeneral, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe]
    exact (wkpToRealFracSobolevCLE (E := E) b).apply_symm_apply _
  have h3 : realFracInclusion zero_le_two
        (by simp : (2 : ℝ) ≤ (b : ℝ) + (2 : ℕ))
        (realFracInclusion (by positivity : (0 : ℝ) ≤ (b : ℝ) + (2 : ℕ))
          (by exact_mod_cast hab : (b : ℝ) + (2 : ℕ) ≤ (a : ℝ))
          (wkpToRealFracSobolevCLE a u)) =
      wkpToRealFracSobolevCLE 2 (TauCeti.Wkp.lowerOrderIter (by omega : 2 ≤ a) u) := by
    refine PaperLib.RealFracSobolev.ext ?_
    rw [toLp_realFracInclusion, toLp_realFracInclusion, toLp_wkpToRealFracSobolevCLE,
      toLp_wkpToRealFracSobolevCLE, TauCeti.Wkp.value_lowerOrderIter]
  rw [h1, h2, toLp_weakLaplacianRealFrac, h3, castLp_weakLaplacianL_eq]

/-- `Wkp.lowerOrderIter` commutes with `wkpLaplacianGeneral`. -/
theorem lowerOrderIter_wkpLaplacianGeneral {a a' b b' : ℕ} (hab : b + 2 ≤ a) (ha : a' ≤ a)
    (hb : b' ≤ b) (hab' : b' + 2 ≤ a') (u : TauCeti.Wkp (volume : Measure E) ⊤ 2 a) :
    TauCeti.Wkp.lowerOrderIter hb (wkpLaplacianGeneral hab u) =
      wkpLaplacianGeneral hab' (TauCeti.Wkp.lowerOrderIter ha u) := by
  apply TauCeti.Wkp.ext b'
  rw [TauCeti.Wkp.value_lowerOrderIter, value_wkpLaplacianGeneral hab,
    value_wkpLaplacianGeneral hab', TauCeti.Wkp.lowerOrderIter_lowerOrderIter]

end WkpCalderonEquivalence

end HyperbolicWave

end
