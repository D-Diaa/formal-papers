/-
Copyright (c) 2026 The PaperLib contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.MellinTransform.CutoffRegularization

import PaperLib.Analysis.MellinTransform.Asymptotics
import TauCeti.Analysis.Complex.VerticalStrip.Basic
import TauCeti.Analysis.Complex.VerticalStrip.Gaussian
import TauCeti.Analysis.Complex.VerticalStrip.Growth
import TauCeti.Analysis.MellinTransform
import TauCeti.Analysis.MellinTransform.Basic

/-!
# Heat-Trace Spectral Zeta Regularization, Determinants, Scaling Anomaly, and Transgression

This module develops heat-trace spectral zeta regularization, zeta-regularized determinants,
multiplicative operator scaling anomalies, finite-spectrum determinant recovery, and holomorphic
variational transgression (following D. B. Ray and I. M. Singer, *Ann. of Math.* **98** (1973),
154--177, D. Quillen, *Funct. Anal. Appl.* **19** (1985), 31--34, and J.-M. Bismut, H. Gillet, and
C. Soulé, *Comm. Math. Phys.* **115** (1988), Part I, §1c):

1. **Heat-trace spectral zeta continuation and regularized derivative at `s = 0`**:
   `heatSpectralZeta`, `heatZetaDerivZero`, `realHeatZetaDerivZero`, and `zetaRegDet`, specializing
   split Mellin--Gamma regularization to heat traces decaying to `0` at `+∞` with small-`t` Weyl
   pole `c_neg1 * t⁻¹ + c_0 + O(t ^ δ₀)`.
2. **Multiplicative operator scaling anomaly (`D ↦ a D` for `0 < a`)**:
   dilating `t ↦ θ (a * t)` scales `heatSpectralZeta` by `a ^ (-s)`, shifts `heatZetaDerivZero` and
   `realHeatZetaDerivZero` by `-Real.log a * c_0`, and scales `zetaRegDet` by `a ^ c_0`.
3. **Exact single-eigenvalue and finite-spectrum closed forms**:
   `singleModeHeat` and `finiteSpectrumHeat` unconditionally recover `-Real.log μ`, `μ`,
   `-∑ i, Real.log (Λ i)`, and `∏ i, Λ i`.
4. **Euler-derivative heat transgression and holomorphic parameter variation**:
   `heatZetaDerivZero (fun t ↦ (t : ℂ) * deriv ψ t) 0 0 = -ψ₀` and complex parameter variation of
   families `z ↦ heatZetaDerivZero (θ z) (c_neg1 z) (c_0 z)`.
5. **Infinite-dimensional Weyl-pole witnesses and subtraction sharpness**:
   evaluates `weylPoleHeat` (`c_neg1 = 1, c_0 = 0`) and `shiftedWeylPoleHeat` (`c_neg1 = 1,
   c_0 = 1`) to `-1` and `Real.exp 1`, and refutes integrability on `(0, 1]` without counterterms.

## Main declarations

- `AlgebraicGeometry.Arakelov.heatSpectralZeta`, `AlgebraicGeometry.Arakelov.heatZetaDerivZero`,
  `AlgebraicGeometry.Arakelov.realHeatZetaDerivZero`, `AlgebraicGeometry.Arakelov.zetaRegDet`.
- `AlgebraicGeometry.Arakelov.heatSpectralZeta_scale`,
  `AlgebraicGeometry.Arakelov.heatZetaDerivZero_scale`,
  `AlgebraicGeometry.Arakelov.realHeatZetaDerivZero_scale`,
  `AlgebraicGeometry.Arakelov.zetaRegDet_scale`.
- `AlgebraicGeometry.Arakelov.singleModeHeat`, `AlgebraicGeometry.Arakelov.finiteSpectrumHeat`,
  `AlgebraicGeometry.Arakelov.zetaRegDet_singleMode`,
  `AlgebraicGeometry.Arakelov.zetaRegDet_finiteSpectrum`.
- `AlgebraicGeometry.Arakelov.heatZetaDerivZero_mul_deriv`,
  `AlgebraicGeometry.Arakelov.hasDerivAt_heatZetaDerivZero`,
  `AlgebraicGeometry.Arakelov.hasDerivAt_heatZetaDerivZero_transgression`.
- `AlgebraicGeometry.Arakelov.weylPoleHeat`, `AlgebraicGeometry.Arakelov.shiftedWeylPoleHeat`,
  `AlgebraicGeometry.Arakelov.zetaRegDet_weylPoleHeat`,
  `AlgebraicGeometry.Arakelov.not_integrableOn_inv_mul_weylPoleHeat_Ioc`,
  `AlgebraicGeometry.Arakelov.not_integrableOn_inv_mul_shiftedWeylPoleHeat_sub_pole_Ioc`.
-/

@[expose] public section

open Filter Asymptotics Set Real Complex MeasureTheory
open scoped Topology

namespace AlgebraicGeometry.Arakelov

/-! ### 1. Heat-Trace Spectral Zeta Continuation and Regularized Derivative at `s = 0` -/

section CoreAndContinuation

/-- Gamma-normalized split Mellin spectral zeta continuation of a complex-valued heat trace `θ`
on `(0, ∞)` decaying to `0` at `+∞` with small-`t` asymptotic `c_neg1 * t⁻¹ + c_0`. -/
noncomputable def heatSpectralZeta (θ : ℝ → ℂ) (c_neg1 c_0 : ℂ) (s : ℂ) : ℂ :=
  MeasureTheory.mellinGammaZeta θ c_neg1 c_0 0 s

/-- Function-level unfolding equation for `heatSpectralZeta`. -/
theorem heatSpectralZeta_def (θ : ℝ → ℂ) (c_neg1 c_0 : ℂ) :
    heatSpectralZeta θ c_neg1 c_0 = MeasureTheory.mellinGammaZeta θ c_neg1 c_0 0 := rfl

/-- Pointwise evaluation equation for `heatSpectralZeta`. -/
@[grind =] theorem heatSpectralZeta_apply (θ : ℝ → ℂ) (c_neg1 c_0 : ℂ) (s : ℂ) :
    heatSpectralZeta θ c_neg1 c_0 s = MeasureTheory.mellinGammaZeta θ c_neg1 c_0 0 s := rfl

/-- Regularized derivative `ζ'_θ(0)` of the heat-trace spectral zeta function at `s = 0`. -/
noncomputable def heatZetaDerivZero (θ : ℝ → ℂ) (c_neg1 c_0 : ℂ) : ℂ :=
  MeasureTheory.mellinRegularizedIntegral θ c_neg1 c_0 0

/-- Definitional unfolding of `heatZetaDerivZero`. -/
theorem heatZetaDerivZero_def (θ : ℝ → ℂ) (c_neg1 c_0 : ℂ) :
    heatZetaDerivZero θ c_neg1 c_0 = MeasureTheory.mellinRegularizedIntegral θ c_neg1 c_0 0 := rfl

/-- Explicit split-integral formula for `heatZetaDerivZero`. -/
theorem heatZetaDerivZero_eq_integral (θ : ℝ → ℂ) (c_neg1 c_0 : ℂ) :
    heatZetaDerivZero θ c_neg1 c_0 =
      (∫ t : ℝ in Ioc 0 1, t⁻¹ • (θ t - t⁻¹ • c_neg1 - c_0)) +
        (∫ t : ℝ in Ioi 1, t⁻¹ • θ t) - c_neg1 + Real.eulerMascheroniConstant • c_0 := by
  rw [heatZetaDerivZero_def, MeasureTheory.mellinRegularizedIntegral_def]
  simp only [sub_zero]

/-- Real-valued regularized spectral zeta derivative `ζ'_{θ,ℝ}(0)` for `θ : ℝ → ℝ`. -/
noncomputable def realHeatZetaDerivZero (θ : ℝ → ℝ) (c_neg1 c_0 : ℝ) : ℝ :=
  (heatZetaDerivZero (fun t ↦ (θ t : ℂ)) c_neg1 c_0).re

/-- Definitional unfolding of `realHeatZetaDerivZero`. -/
theorem realHeatZetaDerivZero_def (θ : ℝ → ℝ) (c_neg1 c_0 : ℝ) :
    realHeatZetaDerivZero θ c_neg1 c_0 =
      (heatZetaDerivZero (fun t ↦ (θ t : ℂ)) c_neg1 c_0).re := rfl

/-- Zeta-regularized determinant `det'_ζ(θ, c_neg1, c_0) = exp(-ζ'_{θ,ℝ}(0))`. -/
noncomputable def zetaRegDet (θ : ℝ → ℝ) (c_neg1 c_0 : ℝ) : ℝ :=
  Real.exp (-realHeatZetaDerivZero θ c_neg1 c_0)

/-- Definitional unfolding of `zetaRegDet`. -/
theorem zetaRegDet_def (θ : ℝ → ℝ) (c_neg1 c_0 : ℝ) :
    zetaRegDet θ c_neg1 c_0 = Real.exp (-realHeatZetaDerivZero θ c_neg1 c_0) := rfl

/-- Evaluation of `heatSpectralZeta` at `s = 0` recovers the constant asymptotic term `c_0`. -/
@[simp, grind =] theorem heatSpectralZeta_zero (θ : ℝ → ℂ) (c_neg1 c_0 : ℂ) :
    heatSpectralZeta θ c_neg1 c_0 0 = c_0 := by
  rw [heatSpectralZeta_apply, MeasureTheory.mellinGammaZeta_zero, sub_zero]

/-- The zero heat trace has identically vanishing `heatSpectralZeta`. -/
@[simp, grind =] theorem heatSpectralZeta_zero_fun (s : ℂ) : heatSpectralZeta 0 0 0 s = 0 := by
  rw [heatSpectralZeta_apply, MeasureTheory.mellinGammaZeta_zero_fun]

/-- The zero heat trace has vanishing regularized derivative at `s = 0`. -/
@[simp, grind =] theorem heatZetaDerivZero_zero : heatZetaDerivZero 0 0 0 = 0 := by
  rw [heatZetaDerivZero_def, MeasureTheory.mellinRegularizedIntegral_zero]

/-- `heatSpectralZeta` depends on `θ` only through its restriction to `(0, ∞)`. -/
theorem heatSpectralZeta_congr_Ioi {θ₁ θ₂ : ℝ → ℂ} (h : EqOn θ₁ θ₂ (Ioi 0))
    (c_neg1 c_0 : ℂ) (s : ℂ) :
    heatSpectralZeta θ₁ c_neg1 c_0 s = heatSpectralZeta θ₂ c_neg1 c_0 s :=
  MeasureTheory.mellinGammaZeta_congr_Ioi h c_neg1 c_0 0 s

/-- `heatZetaDerivZero` depends on `θ` only through its restriction to `(0, ∞)`. -/
theorem heatZetaDerivZero_congr_Ioi {θ₁ θ₂ : ℝ → ℂ} (h : EqOn θ₁ θ₂ (Ioi 0))
    (c_neg1 c_0 : ℂ) :
    heatZetaDerivZero θ₁ c_neg1 c_0 = heatZetaDerivZero θ₂ c_neg1 c_0 :=
  MeasureTheory.mellinRegularizedIntegral_congr_Ioi h c_neg1 c_0 0

/-- A pure Weyl pole `t ↦ (t : ℂ)⁻¹ * c` has vanishing regularized derivative at `s = 0`. -/
@[simp, grind =] theorem heatZetaDerivZero_inv_mul_const (c : ℂ) :
    heatZetaDerivZero (fun t : ℝ ↦ (t : ℂ)⁻¹ * c) c 0 = 0 := by
  have hcongr : EqOn (fun t : ℝ ↦ (t : ℂ)⁻¹ * c) (fun t : ℝ ↦ t⁻¹ • c) (Ioi 0) :=
    fun t _ ↦ by simp [Complex.real_smul]
  rw [heatZetaDerivZero_congr_Ioi hcongr, heatZetaDerivZero_def]
  exact MeasureTheory.mellinRegularizedIntegral_inv_smul_const c

/-- On `1 < s.re`, `heatSpectralZeta` agrees with `(Complex.Gamma s)⁻¹ * mellin θ s`. -/
theorem heatSpectralZeta_eq_inv_Gamma_mul_mellin {θ : ℝ → ℂ} {c_neg1 c_0 : ℂ} {s : ℂ}
    (hs : 1 < s.re)
    (h0 : MellinConvergent ((Ioc 0 1).indicator fun t : ℝ ↦ θ t - t⁻¹ • c_neg1 - c_0) s)
    (htop : MellinConvergent ((Ioi 1).indicator θ) s) :
    heatSpectralZeta θ c_neg1 c_0 s = (Complex.Gamma s)⁻¹ * mellin θ s := by
  rw [heatSpectralZeta_apply, MeasureTheory.mellinGammaZeta_eq_inv_Gamma_smul_mellin
    (zero_lt_one.trans hs) (Or.inr hs) h0 htop, smul_eq_mul]

/-- When `c_neg1 = 0`, `heatSpectralZeta` agrees with `(Complex.Gamma s)⁻¹ * mellin θ s` on
`0 < s.re`. -/
theorem heatSpectralZeta_zero_pole_eq_inv_Gamma_mul_mellin {θ : ℝ → ℂ} {c_0 : ℂ} {s : ℂ}
    (hs : 0 < s.re)
    (h0 : MellinConvergent ((Ioc 0 1).indicator fun t : ℝ ↦ θ t - c_0) s)
    (htop : MellinConvergent ((Ioi 1).indicator θ) s) :
    heatSpectralZeta θ 0 c_0 s = (Complex.Gamma s)⁻¹ * mellin θ s := by
  have h0' : MellinConvergent
      ((Ioc 0 1).indicator fun t : ℝ ↦ θ t - t⁻¹ • (0 : ℂ) - c_0) s := by
    simpa only [smul_zero, sub_zero] using h0
  rw [heatSpectralZeta_apply, MeasureTheory.mellinGammaZeta_eq_inv_Gamma_smul_mellin
    hs (Or.inl rfl) h0' htop, smul_eq_mul]

/-- Meromorphic strip continuation on `verticalStrip (-δ₀) δ_top \ {1}`. -/
theorem analyticOnNhd_heatSpectralZeta {θ : ℝ → ℂ} {c_neg1 c_0 : ℂ} {δ₀ δ_top : ℝ}
    (hθ : LocallyIntegrableOn θ (Ioi 0))
    (hrem0 : (fun t : ℝ ↦ θ t - t⁻¹ • c_neg1 - c_0) =O[𝓝[>] 0] (· ^ δ₀))
    (hrem_top : θ =O[atTop] (· ^ (-δ_top))) :
    AnalyticOnNhd ℂ (heatSpectralZeta θ c_neg1 c_0)
      (Complex.HadamardThreeLines.verticalStrip (-δ₀) δ_top \ {1}) := by
  have htop' : (fun t : ℝ ↦ θ t - 0) =O[atTop] (· ^ (-δ_top)) := by
    simpa only [sub_zero] using hrem_top
  exact MeasureTheory.analyticOnNhd_mellinGammaZeta hθ hrem0 htop'

/-- Complex analyticity of `heatSpectralZeta` at `s = 0` when `0 < δ₀` and `0 < δ_top`. -/
theorem analyticAt_heatSpectralZeta_zero {θ : ℝ → ℂ} {c_neg1 c_0 : ℂ} {δ₀ δ_top : ℝ}
    (hδ₀ : 0 < δ₀) (hδ_top : 0 < δ_top) (hθ : LocallyIntegrableOn θ (Ioi 0))
    (hrem0 : (fun t : ℝ ↦ θ t - t⁻¹ • c_neg1 - c_0) =O[𝓝[>] 0] (· ^ δ₀))
    (hrem_top : θ =O[atTop] (· ^ (-δ_top))) :
    AnalyticAt ℂ (heatSpectralZeta θ c_neg1 c_0) 0 := by
  refine analyticOnNhd_heatSpectralZeta hθ hrem0 hrem_top 0 ⟨?_, zero_ne_one⟩
  rw [TauCeti.Complex.HadamardThreeLines.mem_verticalStrip_iff]
  exact ⟨by simp [hδ₀], by simp [hδ_top]⟩

/-- Derivative of `heatSpectralZeta` at `s = 0` from continuity of split Mellin remainders. -/
theorem hasDerivAt_heatSpectralZeta_zero_of_continuousAt {θ : ℝ → ℂ} {c_neg1 c_0 : ℂ}
    (h0 : ContinuousAt (mellin ((Ioc 0 1).indicator fun t : ℝ ↦ θ t - t⁻¹ • c_neg1 - c_0)) 0)
    (htop : ContinuousAt (mellin ((Ioi 1).indicator θ)) 0) :
    HasDerivAt (heatSpectralZeta θ c_neg1 c_0) (heatZetaDerivZero θ c_neg1 c_0) 0 := by
  have htop' : ContinuousAt (mellin ((Ioi 1).indicator fun t : ℝ ↦ θ t - 0)) 0 := by
    simpa only [sub_zero] using htop
  exact MeasureTheory.hasDerivAt_mellinGammaZeta_zero_of_continuousAt h0 htop'

/-- **Main Heat-Trace Spectral Zeta Derivative Theorem at `s = 0`**. -/
theorem hasDerivAt_heatSpectralZeta_zero {θ : ℝ → ℂ} {c_neg1 c_0 : ℂ} {δ₀ δ_top : ℝ}
    (hδ₀ : 0 < δ₀) (hδ_top : 0 < δ_top) (hθ : LocallyIntegrableOn θ (Ioi 0))
    (hrem0 : (fun t : ℝ ↦ θ t - t⁻¹ • c_neg1 - c_0) =O[𝓝[>] 0] (· ^ δ₀))
    (hrem_top : θ =O[atTop] (· ^ (-δ_top))) :
    HasDerivAt (heatSpectralZeta θ c_neg1 c_0) (heatZetaDerivZero θ c_neg1 c_0) 0 := by
  have htop' : (fun t : ℝ ↦ θ t - 0) =O[atTop] (· ^ (-δ_top)) := by
    simpa only [sub_zero] using hrem_top
  exact MeasureTheory.hasDerivAt_mellinGammaZeta_zero hδ₀ hδ_top hθ hrem0 htop'

/-- `deriv` evaluation of `heatSpectralZeta` at `s = 0`. -/
theorem deriv_heatSpectralZeta_zero {θ : ℝ → ℂ} {c_neg1 c_0 : ℂ} {δ₀ δ_top : ℝ}
    (hδ₀ : 0 < δ₀) (hδ_top : 0 < δ_top) (hθ : LocallyIntegrableOn θ (Ioi 0))
    (hrem0 : (fun t : ℝ ↦ θ t - t⁻¹ • c_neg1 - c_0) =O[𝓝[>] 0] (· ^ δ₀))
    (hrem_top : θ =O[atTop] (· ^ (-δ_top))) :
    deriv (heatSpectralZeta θ c_neg1 c_0) 0 = heatZetaDerivZero θ c_neg1 c_0 :=
  (hasDerivAt_heatSpectralZeta_zero hδ₀ hδ_top hθ hrem0 hrem_top).deriv

/-- Partie-finie lower-cutoff limit (`ε → 0⁺`) for `heatZetaDerivZero`. -/
theorem tendsto_heat_cutoff_nhdsGT_zero {θ : ℝ → ℂ} {c_neg1 c_0 : ℂ}
    (h0_int : IntegrableOn (fun t : ℝ ↦ t⁻¹ • (θ t - t⁻¹ • c_neg1 - c_0)) (Ioc 0 1))
    (htop_int : IntegrableOn (fun t : ℝ ↦ t⁻¹ • θ t) (Ioi 1)) :
    Tendsto
      (fun ε : ℝ ↦ (∫ t : ℝ in Ioi ε, t⁻¹ • θ t) - ε⁻¹ • c_neg1 + Real.log ε • c_0)
      (𝓝[>] 0) (𝓝 (heatZetaDerivZero θ c_neg1 c_0 - Real.eulerMascheroniConstant • c_0)) :=
  MeasureTheory.tendsto_cutoff_nhdsGT_zero_of_c_top_zero h0_int htop_int

end CoreAndContinuation

/-! ### 1b. Real Integral Representation, Linearity, and Determinant Multiplicativity -/

section LinearityAndDetAlgebra

private lemma integrableOn_finset_sum_aux {ι F : Type*} [NormedAddCommGroup F] (I : Finset ι)
    {S : Set ℝ} {g : ι → ℝ → F} (hg : ∀ i ∈ I, IntegrableOn (g i) S) :
    IntegrableOn (fun t : ℝ ↦ ∑ i ∈ I, g i t) S := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using (integrableOn_zero : IntegrableOn (0 : ℝ → F) S)
  | @insert j J hj ih =>
    have hsum := (hg j (Finset.mem_insert_self j J)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
    convert hsum using 1
    ext t
    exact Finset.sum_insert hj

private lemma real_to_complex_rem0_integrableOn {θ : ℝ → ℝ} {c_neg1 c_0 : ℝ}
    (h : IntegrableOn (fun t : ℝ ↦ t⁻¹ * (θ t - t⁻¹ * c_neg1 - c_0)) (Ioc 0 1)) :
    IntegrableOn
      (fun t : ℝ ↦ t⁻¹ • ((θ t : ℂ) - t⁻¹ • (c_neg1 : ℂ) - (c_0 : ℂ))) (Ioc 0 1) := by
  refine h.ofReal.congr_fun (fun t _ ↦ ?_) measurableSet_Ioc
  simp only [Complex.real_smul]
  push_cast
  rfl

private lemma real_to_complex_top_integrableOn {θ : ℝ → ℝ}
    (h : IntegrableOn (fun t : ℝ ↦ t⁻¹ * θ t) (Ioi 1)) :
    IntegrableOn (fun t : ℝ ↦ t⁻¹ • (θ t : ℂ)) (Ioi 1) := by
  refine h.ofReal.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  rw [Complex.real_smul]
  push_cast
  rfl

private lemma heatZetaDerivZero_ofReal_integral_aux (θ : ℝ → ℝ) (c_neg1 c_0 : ℝ) :
    heatZetaDerivZero (fun t ↦ (θ t : ℂ)) c_neg1 c_0 =
      (((∫ t : ℝ in Ioc 0 1, t⁻¹ * (θ t - t⁻¹ * c_neg1 - c_0)) +
        (∫ t : ℝ in Ioi 1, t⁻¹ * θ t) - c_neg1 +
        Real.eulerMascheroniConstant * c_0 : ℝ) : ℂ) := by
  have h1 : (∫ t : ℝ in Ioc 0 1, t⁻¹ • ((θ t : ℂ) - t⁻¹ • (c_neg1 : ℂ) - (c_0 : ℂ))) =
      ((∫ t : ℝ in Ioc 0 1, t⁻¹ * (θ t - t⁻¹ * c_neg1 - c_0) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
    simp only [Complex.real_smul]
    push_cast
    rfl
  have h2 : (∫ t : ℝ in Ioi 1, t⁻¹ • (θ t : ℂ)) =
      ((∫ t : ℝ in Ioi 1, t⁻¹ * θ t : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [Complex.real_smul]
    push_cast
    rfl
  rw [heatZetaDerivZero_eq_integral, h1, h2, Complex.real_smul]
  push_cast
  ring

/-- Explicit real Lebesgue integral representation of `realHeatZetaDerivZero`. -/
theorem realHeatZetaDerivZero_eq_integral (θ : ℝ → ℝ) (c_neg1 c_0 : ℝ) :
    realHeatZetaDerivZero θ c_neg1 c_0 =
      (∫ t : ℝ in Ioc 0 1, t⁻¹ * (θ t - t⁻¹ * c_neg1 - c_0)) +
        (∫ t : ℝ in Ioi 1, t⁻¹ * θ t) - c_neg1 + Real.eulerMascheroniConstant * c_0 := by
  rw [realHeatZetaDerivZero_def, heatZetaDerivZero_ofReal_integral_aux, Complex.ofReal_re]

/-- Coercing `θ : ℝ → ℝ` to `ℂ` yields `(realHeatZetaDerivZero θ c_neg1 c_0 : ℂ)`. -/
@[simp] theorem heatZetaDerivZero_ofReal (θ : ℝ → ℝ) (c_neg1 c_0 : ℝ) :
    heatZetaDerivZero (fun t ↦ (θ t : ℂ)) c_neg1 c_0 =
      (realHeatZetaDerivZero θ c_neg1 c_0 : ℂ) := by
  rw [heatZetaDerivZero_ofReal_integral_aux, realHeatZetaDerivZero_eq_integral]

/-- The zero real heat trace has vanishing `realHeatZetaDerivZero`. -/
@[simp, grind =] theorem realHeatZetaDerivZero_zero : realHeatZetaDerivZero 0 0 0 = 0 := by
  rw [realHeatZetaDerivZero_def]
  simp only [Pi.zero_apply, Complex.ofReal_zero]
  change (heatZetaDerivZero 0 0 0).re = 0
  rw [heatZetaDerivZero_zero, Complex.zero_re]

/-- The zero real heat trace has unit zeta-regularized determinant. -/
@[simp, grind =] theorem zetaRegDet_zero : zetaRegDet 0 0 0 = 1 := by
  rw [zetaRegDet_def, realHeatZetaDerivZero_zero, neg_zero, Real.exp_zero]

/-- Additivity of `heatSpectralZeta` under convergence of both split Mellin remainders. -/
theorem heatSpectralZeta_add {θ₁ θ₂ : ℝ → ℂ} {a₁ b₁ a₂ b₂ : ℂ} {s : ℂ}
    (h10 : MellinConvergent ((Ioc 0 1).indicator fun t : ℝ ↦ θ₁ t - t⁻¹ • a₁ - b₁) s)
    (h1t : MellinConvergent ((Ioi 1).indicator θ₁) s)
    (h20 : MellinConvergent ((Ioc 0 1).indicator fun t : ℝ ↦ θ₂ t - t⁻¹ • a₂ - b₂) s)
    (h2t : MellinConvergent ((Ioi 1).indicator θ₂) s) :
    heatSpectralZeta (θ₁ + θ₂) (a₁ + a₂) (b₁ + b₂) s =
      heatSpectralZeta θ₁ a₁ b₁ s + heatSpectralZeta θ₂ a₂ b₂ s := by
  have hleft : mellin ((Ioc 0 1).indicator
      fun t : ℝ ↦ (θ₁ + θ₂) t - t⁻¹ • (a₁ + a₂) - (b₁ + b₂)) s =
      mellin ((Ioc 0 1).indicator fun t : ℝ ↦ θ₁ t - t⁻¹ • a₁ - b₁) s +
        mellin ((Ioc 0 1).indicator fun t : ℝ ↦ θ₂ t - t⁻¹ • a₂ - b₂) s := by
    rw [← (hasMellin_add h10 h20).2, mellin, mellin]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    by_cases ht : t ∈ Ioc (0 : ℝ) 1
    · rw [indicator_of_mem ht, Pi.add_apply, indicator_of_mem ht, indicator_of_mem ht]
      congr 1
      rw [smul_add]
      abel
    · simp only [Pi.add_apply, indicator_of_notMem ht, add_zero, smul_zero]
  have hright : mellin ((Ioi 1).indicator fun t : ℝ ↦ (θ₁ + θ₂) t - 0) s =
      mellin ((Ioi 1).indicator fun t : ℝ ↦ θ₁ t - 0) s +
        mellin ((Ioi 1).indicator fun t : ℝ ↦ θ₂ t - 0) s := by
    have h1t' : MellinConvergent ((Ioi 1).indicator fun t : ℝ ↦ θ₁ t - 0) s := by
      simpa only [sub_zero] using h1t
    have h2t' : MellinConvergent ((Ioi 1).indicator fun t : ℝ ↦ θ₂ t - 0) s := by
      simpa only [sub_zero] using h2t
    rw [← (hasMellin_add h1t' h2t').2, mellin, mellin]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    by_cases ht : t ∈ Ioi (1 : ℝ)
    · rw [indicator_of_mem ht, Pi.add_apply, indicator_of_mem ht, indicator_of_mem ht]
      congr 1
      simp only [sub_zero]
    · simp only [Pi.add_apply, indicator_of_notMem ht, add_zero, smul_zero]
  rw [heatSpectralZeta_apply, heatSpectralZeta_apply, heatSpectralZeta_apply,
    MeasureTheory.mellinGammaZeta_apply, MeasureTheory.mellinGammaZeta_apply,
    MeasureTheory.mellinGammaZeta_apply, MeasureTheory.mellinZetaLeftExt_apply,
    MeasureTheory.mellinZetaLeftExt_apply, MeasureTheory.mellinZetaLeftExt_apply,
    MeasureTheory.mellinZetaRightExt_apply, MeasureTheory.mellinZetaRightExt_apply,
    MeasureTheory.mellinZetaRightExt_apply, hleft, hright]
  simp only [sub_zero, smul_add]
  abel

/-- Finite-sum linearity of `heatSpectralZeta` across a `Finset`. -/
theorem heatSpectralZeta_sum {ι : Type*} (I : Finset ι) (θ : ι → ℝ → ℂ) (a b : ι → ℂ) {s : ℂ}
    (h0 : ∀ i ∈ I, MellinConvergent
      ((Ioc 0 1).indicator fun t : ℝ ↦ θ i t - t⁻¹ • a i - b i) s)
    (htop : ∀ i ∈ I, MellinConvergent ((Ioi 1).indicator (θ i)) s) :
    heatSpectralZeta (fun t ↦ ∑ i ∈ I, θ i t) (∑ i ∈ I, a i) (∑ i ∈ I, b i) s =
      ∑ i ∈ I, heatSpectralZeta (θ i) (a i) (b i) s := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact heatSpectralZeta_zero_fun s
  | @insert j J hj ih =>
    have h0_sum : MellinConvergent ((Ioc 0 1).indicator
        fun t : ℝ ↦ (∑ i ∈ J, θ i t) - t⁻¹ • (∑ i ∈ J, a i) - ∑ i ∈ J, b i) s := by
      have hsum : IntegrableOn (fun t : ℝ ↦ ∑ i ∈ J, (t : ℂ) ^ (s - 1) •
          ((Ioc 0 1).indicator (fun u : ℝ ↦ θ i u - u⁻¹ • a i - b i) t)) (Ioi 0) :=
        integrableOn_finset_sum_aux J fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi)
      refine hsum.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
      by_cases ht : t ∈ Ioc (0 : ℝ) 1
      · simp only [indicator_of_mem ht, ← Finset.smul_sum, Finset.sum_sub_distrib]
      · simp only [indicator_of_notMem ht, smul_zero, Finset.sum_const_zero]
    have htop_sum : MellinConvergent ((Ioi 1).indicator fun t : ℝ ↦ ∑ i ∈ J, θ i t) s := by
      have hsum : IntegrableOn (fun t : ℝ ↦ ∑ i ∈ J,
          (t : ℂ) ^ (s - 1) • ((Ioi 1).indicator (θ i) t)) (Ioi 0) :=
        integrableOn_finset_sum_aux J fun i hi ↦ htop i (Finset.mem_insert_of_mem hi)
      refine hsum.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
      by_cases ht : t ∈ Ioi (1 : ℝ)
      · simp only [indicator_of_mem ht, ← Finset.smul_sum]
      · simp only [indicator_of_notMem ht, smul_zero, Finset.sum_const_zero]
    simp only [Finset.sum_insert hj]
    have hfn : (fun t : ℝ ↦ θ j t + ∑ i ∈ J, θ i t) = θ j + fun t ↦ ∑ i ∈ J, θ i t := rfl
    rw [hfn, heatSpectralZeta_add (h0 j (Finset.mem_insert_self j J))
      (htop j (Finset.mem_insert_self j J)) h0_sum htop_sum,
      ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ htop i (Finset.mem_insert_of_mem hi))]

/-- Negation law for `heatZetaDerivZero`. -/
@[simp, grind =] theorem heatZetaDerivZero_neg (θ : ℝ → ℂ) (c_neg1 c_0 : ℂ) :
    heatZetaDerivZero (-θ) (-c_neg1) (-c_0) = -heatZetaDerivZero θ c_neg1 c_0 := by
  have h := MeasureTheory.mellinRegularizedIntegral_neg θ c_neg1 c_0 0
  rw [neg_zero] at h
  exact h

/-- Complex scalar homogeneity of `heatZetaDerivZero`. -/
theorem heatZetaDerivZero_smul (w : ℂ) (θ : ℝ → ℂ) (c_neg1 c_0 : ℂ) :
    heatZetaDerivZero (fun t ↦ w * θ t) (w * c_neg1) (w * c_0) =
      w * heatZetaDerivZero θ c_neg1 c_0 := by
  have h := MeasureTheory.mellinRegularizedIntegral_const_smul w θ c_neg1 c_0 0
  simp only [smul_eq_mul, mul_zero] at h
  exact h

/-- Additivity of `heatZetaDerivZero` under integrability of both remainder pieces. -/
theorem heatZetaDerivZero_add {θ₁ θ₂ : ℝ → ℂ} {a₁ b₁ a₂ b₂ : ℂ}
    (h10 : IntegrableOn (fun t : ℝ ↦ t⁻¹ • (θ₁ t - t⁻¹ • a₁ - b₁)) (Ioc 0 1))
    (h1t : IntegrableOn (fun t : ℝ ↦ t⁻¹ • θ₁ t) (Ioi 1))
    (h20 : IntegrableOn (fun t : ℝ ↦ t⁻¹ • (θ₂ t - t⁻¹ • a₂ - b₂)) (Ioc 0 1))
    (h2t : IntegrableOn (fun t : ℝ ↦ t⁻¹ • θ₂ t) (Ioi 1)) :
    heatZetaDerivZero (θ₁ + θ₂) (a₁ + a₂) (b₁ + b₂) =
      heatZetaDerivZero θ₁ a₁ b₁ + heatZetaDerivZero θ₂ a₂ b₂ := by
  have h1t' : IntegrableOn (fun t : ℝ ↦ t⁻¹ • (θ₁ t - 0)) (Ioi 1) := by
    simpa only [sub_zero] using h1t
  have h2t' : IntegrableOn (fun t : ℝ ↦ t⁻¹ • (θ₂ t - 0)) (Ioi 1) := by
    simpa only [sub_zero] using h2t
  have h := MeasureTheory.mellinRegularizedIntegral_add h10 h1t' h20 h2t'
  rw [add_zero] at h
  exact h

/-- Subtraction linearity of `heatZetaDerivZero` under integrability of both remainder pieces. -/
theorem heatZetaDerivZero_sub {θ₁ θ₂ : ℝ → ℂ} {a₁ b₁ a₂ b₂ : ℂ}
    (h10 : IntegrableOn (fun t : ℝ ↦ t⁻¹ • (θ₁ t - t⁻¹ • a₁ - b₁)) (Ioc 0 1))
    (h1t : IntegrableOn (fun t : ℝ ↦ t⁻¹ • θ₁ t) (Ioi 1))
    (h20 : IntegrableOn (fun t : ℝ ↦ t⁻¹ • (θ₂ t - t⁻¹ • a₂ - b₂)) (Ioc 0 1))
    (h2t : IntegrableOn (fun t : ℝ ↦ t⁻¹ • θ₂ t) (Ioi 1)) :
    heatZetaDerivZero (θ₁ - θ₂) (a₁ - a₂) (b₁ - b₂) =
      heatZetaDerivZero θ₁ a₁ b₁ - heatZetaDerivZero θ₂ a₂ b₂ := by
  have h20_neg : IntegrableOn (fun t : ℝ ↦ t⁻¹ • ((-θ₂) t - t⁻¹ • (-a₂) - (-b₂))) (Ioc 0 1) := by
    refine h20.neg.congr_fun (fun t _ ↦ ?_) measurableSet_Ioc
    rw [Pi.neg_apply, ← smul_neg]
    congr 1
    rw [Pi.neg_apply, smul_neg]
    abel
  have h2t_neg : IntegrableOn (fun t : ℝ ↦ t⁻¹ • (-θ₂) t) (Ioi 1) := by
    refine h2t.neg.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    simp only [Pi.neg_apply, smul_neg]
  rw [sub_eq_add_neg, sub_eq_add_neg a₁, sub_eq_add_neg b₁,
    heatZetaDerivZero_add h10 h1t h20_neg h2t_neg, heatZetaDerivZero_neg, ← sub_eq_add_neg]

/-- Negation law for `realHeatZetaDerivZero`. -/
@[simp, grind =] theorem realHeatZetaDerivZero_neg (θ : ℝ → ℝ) (c_neg1 c_0 : ℝ) :
    realHeatZetaDerivZero (-θ) (-c_neg1) (-c_0) = -realHeatZetaDerivZero θ c_neg1 c_0 := by
  rw [realHeatZetaDerivZero_def, realHeatZetaDerivZero_def]
  have hfn : (fun t : ℝ ↦ ((-θ) t : ℂ)) = -(fun t : ℝ ↦ (θ t : ℂ)) := by
    ext t
    simp
  rw [hfn, Complex.ofReal_neg, Complex.ofReal_neg, heatZetaDerivZero_neg, Complex.neg_re]

/-- Real scalar homogeneity of `realHeatZetaDerivZero`. -/
theorem realHeatZetaDerivZero_const_mul (r : ℝ) (θ : ℝ → ℝ) (c_neg1 c_0 : ℝ) :
    realHeatZetaDerivZero (fun t ↦ r * θ t) (r * c_neg1) (r * c_0) =
      r * realHeatZetaDerivZero θ c_neg1 c_0 := by
  rw [realHeatZetaDerivZero_def]
  have hfn : (fun t : ℝ ↦ ((r * θ t : ℝ) : ℂ)) = fun t : ℝ ↦ (r : ℂ) * (θ t : ℂ) := by
    ext t
    simp
  rw [hfn, Complex.ofReal_mul, Complex.ofReal_mul, heatZetaDerivZero_smul,
    heatZetaDerivZero_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Additivity of `realHeatZetaDerivZero` under integrability of both real remainder pieces. -/
theorem realHeatZetaDerivZero_add {θ₁ θ₂ : ℝ → ℝ} {a₁ b₁ a₂ b₂ : ℝ}
    (h10 : IntegrableOn (fun t : ℝ ↦ t⁻¹ * (θ₁ t - t⁻¹ * a₁ - b₁)) (Ioc 0 1))
    (h1t : IntegrableOn (fun t : ℝ ↦ t⁻¹ * θ₁ t) (Ioi 1))
    (h20 : IntegrableOn (fun t : ℝ ↦ t⁻¹ * (θ₂ t - t⁻¹ * a₂ - b₂)) (Ioc 0 1))
    (h2t : IntegrableOn (fun t : ℝ ↦ t⁻¹ * θ₂ t) (Ioi 1)) :
    realHeatZetaDerivZero (θ₁ + θ₂) (a₁ + a₂) (b₁ + b₂) =
      realHeatZetaDerivZero θ₁ a₁ b₁ + realHeatZetaDerivZero θ₂ a₂ b₂ := by
  rw [realHeatZetaDerivZero_def]
  have hfn : (fun t : ℝ ↦ (((θ₁ + θ₂) t : ℝ) : ℂ)) =
      (fun t : ℝ ↦ (θ₁ t : ℂ)) + fun t : ℝ ↦ (θ₂ t : ℂ) := by
    ext t
    simp
  rw [hfn, Complex.ofReal_add, Complex.ofReal_add,
    heatZetaDerivZero_add (real_to_complex_rem0_integrableOn h10)
      (real_to_complex_top_integrableOn h1t) (real_to_complex_rem0_integrableOn h20)
      (real_to_complex_top_integrableOn h2t),
    Complex.add_re, ← realHeatZetaDerivZero_def, ← realHeatZetaDerivZero_def]

/-- Subtraction linearity of `realHeatZetaDerivZero` under integrability of both remainders. -/
theorem realHeatZetaDerivZero_sub {θ₁ θ₂ : ℝ → ℝ} {a₁ b₁ a₂ b₂ : ℝ}
    (h10 : IntegrableOn (fun t : ℝ ↦ t⁻¹ * (θ₁ t - t⁻¹ * a₁ - b₁)) (Ioc 0 1))
    (h1t : IntegrableOn (fun t : ℝ ↦ t⁻¹ * θ₁ t) (Ioi 1))
    (h20 : IntegrableOn (fun t : ℝ ↦ t⁻¹ * (θ₂ t - t⁻¹ * a₂ - b₂)) (Ioc 0 1))
    (h2t : IntegrableOn (fun t : ℝ ↦ t⁻¹ * θ₂ t) (Ioi 1)) :
    realHeatZetaDerivZero (θ₁ - θ₂) (a₁ - a₂) (b₁ - b₂) =
      realHeatZetaDerivZero θ₁ a₁ b₁ - realHeatZetaDerivZero θ₂ a₂ b₂ := by
  have h20_neg : IntegrableOn (fun t : ℝ ↦ t⁻¹ * ((-θ₂) t - t⁻¹ * (-a₂) - (-b₂))) (Ioc 0 1) := by
    refine h20.neg.congr_fun (fun t _ ↦ ?_) measurableSet_Ioc
    simp only [Pi.neg_apply]
    ring
  have h2t_neg : IntegrableOn (fun t : ℝ ↦ t⁻¹ * (-θ₂) t) (Ioi 1) := by
    refine h2t.neg.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    simp only [Pi.neg_apply]
    ring
  rw [sub_eq_add_neg, sub_eq_add_neg a₁, sub_eq_add_neg b₁,
    realHeatZetaDerivZero_add h10 h1t h20_neg h2t_neg, realHeatZetaDerivZero_neg, ← sub_eq_add_neg]

/-- Finite-sum linearity of `realHeatZetaDerivZero` across any `Finset`. -/
theorem realHeatZetaDerivZero_sum {ι : Type*} (I : Finset ι) (θ : ι → ℝ → ℝ) (a b : ι → ℝ)
    (h0 : ∀ i ∈ I, IntegrableOn (fun t : ℝ ↦ t⁻¹ * (θ i t - t⁻¹ * a i - b i)) (Ioc 0 1))
    (htop : ∀ i ∈ I, IntegrableOn (fun t : ℝ ↦ t⁻¹ * θ i t) (Ioi 1)) :
    realHeatZetaDerivZero (fun t ↦ ∑ i ∈ I, θ i t) (∑ i ∈ I, a i) (∑ i ∈ I, b i) =
      ∑ i ∈ I, realHeatZetaDerivZero (θ i) (a i) (b i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact realHeatZetaDerivZero_zero
  | @insert j J hj ih =>
    have h0_sum : IntegrableOn
        (fun t : ℝ ↦ t⁻¹ * ((∑ i ∈ J, θ i t) - t⁻¹ * (∑ i ∈ J, a i) - ∑ i ∈ J, b i)) (Ioc 0 1) := by
      have hsum : IntegrableOn
          (fun t : ℝ ↦ ∑ i ∈ J, t⁻¹ * (θ i t - t⁻¹ * a i - b i)) (Ioc 0 1) :=
        integrableOn_finset_sum_aux J fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi)
      refine hsum.congr_fun (fun t _ ↦ ?_) measurableSet_Ioc
      dsimp only
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
    have htop_sum : IntegrableOn (fun t : ℝ ↦ t⁻¹ * ∑ i ∈ J, θ i t) (Ioi 1) := by
      have hsum : IntegrableOn (fun t : ℝ ↦ ∑ i ∈ J, t⁻¹ * θ i t) (Ioi 1) :=
        integrableOn_finset_sum_aux J fun i hi ↦ htop i (Finset.mem_insert_of_mem hi)
      refine hsum.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
      dsimp only
      rw [← Finset.mul_sum]
    simp only [Finset.sum_insert hj]
    have hfn : (fun t : ℝ ↦ θ j t + ∑ i ∈ J, θ i t) = θ j + fun t ↦ ∑ i ∈ J, θ i t := rfl
    rw [hfn, realHeatZetaDerivZero_add (h0 j (Finset.mem_insert_self j J))
      (htop j (Finset.mem_insert_self j J)) h0_sum htop_sum,
      ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ htop i (Finset.mem_insert_of_mem hi))]

/-- Strict positivity of the zeta-regularized determinant `zetaRegDet`. -/
theorem zetaRegDet_pos (θ : ℝ → ℝ) (c_neg1 c_0 : ℝ) : 0 < zetaRegDet θ c_neg1 c_0 := Real.exp_pos _

/-- Nonvanishing of `zetaRegDet`. -/
theorem zetaRegDet_ne_zero (θ : ℝ → ℝ) (c_neg1 c_0 : ℝ) : zetaRegDet θ c_neg1 c_0 ≠ 0 :=
  (zetaRegDet_pos θ c_neg1 c_0).ne'

/-- Logarithm of `zetaRegDet` recovers `-realHeatZetaDerivZero`. -/
@[simp, grind =] theorem log_zetaRegDet (θ : ℝ → ℝ) (c_neg1 c_0 : ℝ) :
    Real.log (zetaRegDet θ c_neg1 c_0) = -realHeatZetaDerivZero θ c_neg1 c_0 := by
  rw [zetaRegDet_def, Real.log_exp]

/-- Real scalar multiplication of a heat trace raises `zetaRegDet` to the `r`-th power. -/
theorem zetaRegDet_const_mul (r : ℝ) (θ : ℝ → ℝ) (c_neg1 c_0 : ℝ) :
    zetaRegDet (fun t ↦ r * θ t) (r * c_neg1) (r * c_0) = zetaRegDet θ c_neg1 c_0 ^ r := by
  rw [Real.rpow_def_of_pos (zetaRegDet_pos θ c_neg1 c_0), log_zetaRegDet, zetaRegDet_def,
    realHeatZetaDerivZero_const_mul]
  congr 1
  ring

/-- **Multiplicativity of Zeta-Regularized Determinants under Heat-Trace Addition**. -/
theorem zetaRegDet_add {θ₁ θ₂ : ℝ → ℝ} {a₁ b₁ a₂ b₂ : ℝ}
    (h10 : IntegrableOn (fun t : ℝ ↦ t⁻¹ * (θ₁ t - t⁻¹ * a₁ - b₁)) (Ioc 0 1))
    (h1t : IntegrableOn (fun t : ℝ ↦ t⁻¹ * θ₁ t) (Ioi 1))
    (h20 : IntegrableOn (fun t : ℝ ↦ t⁻¹ * (θ₂ t - t⁻¹ * a₂ - b₂)) (Ioc 0 1))
    (h2t : IntegrableOn (fun t : ℝ ↦ t⁻¹ * θ₂ t) (Ioi 1)) :
    zetaRegDet (θ₁ + θ₂) (a₁ + a₂) (b₁ + b₂) = zetaRegDet θ₁ a₁ b₁ * zetaRegDet θ₂ a₂ b₂ := by
  rw [zetaRegDet_def, realHeatZetaDerivZero_add h10 h1t h20 h2t, neg_add, Real.exp_add,
    ← zetaRegDet_def, ← zetaRegDet_def]

/-- Finite-sum multiplicativity of `zetaRegDet` across any `Finset`. -/
theorem zetaRegDet_sum {ι : Type*} (I : Finset ι) (θ : ι → ℝ → ℝ) (a b : ι → ℝ)
    (h0 : ∀ i ∈ I, IntegrableOn (fun t : ℝ ↦ t⁻¹ * (θ i t - t⁻¹ * a i - b i)) (Ioc 0 1))
    (htop : ∀ i ∈ I, IntegrableOn (fun t : ℝ ↦ t⁻¹ * θ i t) (Ioi 1)) :
    zetaRegDet (fun t ↦ ∑ i ∈ I, θ i t) (∑ i ∈ I, a i) (∑ i ∈ I, b i) =
      ∏ i ∈ I, zetaRegDet (θ i) (a i) (b i) := by
  rw [zetaRegDet_def, realHeatZetaDerivZero_sum I θ a b h0 htop, ← Finset.sum_neg_distrib,
    Real.exp_sum]
  rfl

end LinearityAndDetAlgebra

/-! ### 2. Multiplicative Operator Scaling Anomaly (`D ↦ a D` for `0 < a`) -/

section ScalingAnomaly

/-- **Multiplicative Scaling of `heatSpectralZeta`**. -/
theorem heatSpectralZeta_scale {a : ℝ} (ha : 0 < a) {θ : ℝ → ℂ} {c_neg1 c_0 : ℂ}
    {s : ℂ} (hs1 : s ≠ 1)
    (hm0 : s ≠ 0 → MellinConvergent
      ((Ioc 0 1).indicator fun t : ℝ ↦ θ t - t⁻¹ • c_neg1 - c_0) s)
    (hmtop : s ≠ 0 → MellinConvergent ((Ioi 1).indicator θ) s) :
    heatSpectralZeta (fun t ↦ θ (a * t)) ((a : ℂ)⁻¹ * c_neg1) c_0 s =
      (a : ℂ) ^ (-s) * heatSpectralZeta θ c_neg1 c_0 s := by
  by_cases hs0 : s = 0
  · subst hs0
    simp only [heatSpectralZeta_zero, neg_zero, Complex.cpow_zero, one_mul]
  · have hpole : ((a : ℂ)⁻¹ * c_neg1) = a⁻¹ • c_neg1 := by
      rw [Complex.real_smul, Complex.ofReal_inv]
    have htop' : MellinConvergent ((Ioi 1).indicator fun t : ℝ ↦ θ t - 0) s := by
      simpa only [sub_zero] using hmtop hs0
    rw [hpole, heatSpectralZeta_apply, heatSpectralZeta_apply,
      MeasureTheory.mellinGammaZeta_comp_mul_left ha hs0 hs1 (hm0 hs0) htop', smul_eq_mul]

/-- **Multiplicative Scaling Anomaly for Complex `heatZetaDerivZero`**. -/
theorem heatZetaDerivZero_scale {a : ℝ} (ha : 0 < a) {θ : ℝ → ℂ} {c_neg1 c_0 : ℂ}
    (h0_int : IntegrableOn (fun t : ℝ ↦ t⁻¹ • (θ t - t⁻¹ • c_neg1 - c_0)) (Ioc 0 1))
    (htop_int : IntegrableOn (fun t : ℝ ↦ t⁻¹ • θ t) (Ioi 1)) :
    heatZetaDerivZero (fun t ↦ θ (a * t)) ((a : ℂ)⁻¹ * c_neg1) c_0 =
      heatZetaDerivZero θ c_neg1 c_0 - Real.log a * c_0 := by
  have hpole : ((a : ℂ)⁻¹ * c_neg1) = a⁻¹ • c_neg1 := by
    rw [Complex.real_smul, Complex.ofReal_inv]
  have htop' : IntegrableOn (fun t : ℝ ↦ t⁻¹ • (θ t - 0)) (Ioi 1) := by
    simpa only [sub_zero] using htop_int
  rw [hpole, heatZetaDerivZero_def, heatZetaDerivZero_def,
    MeasureTheory.mellinRegularizedIntegral_comp_mul_left ha h0_int htop', sub_zero,
    Complex.real_smul]

/-- **Multiplicative Scaling Anomaly for Real `realHeatZetaDerivZero`**. -/
theorem realHeatZetaDerivZero_scale {a : ℝ} (ha : 0 < a) {θ : ℝ → ℝ} {c_neg1 c_0 : ℝ}
    (h0_int : IntegrableOn (fun t : ℝ ↦ t⁻¹ * (θ t - t⁻¹ * c_neg1 - c_0)) (Ioc 0 1))
    (htop_int : IntegrableOn (fun t : ℝ ↦ t⁻¹ * θ t) (Ioi 1)) :
    realHeatZetaDerivZero (fun t ↦ θ (a * t)) (a⁻¹ * c_neg1) c_0 =
      realHeatZetaDerivZero θ c_neg1 c_0 - Real.log a * c_0 := by
  rw [realHeatZetaDerivZero_def, Complex.ofReal_mul, Complex.ofReal_inv,
    heatZetaDerivZero_scale ha (real_to_complex_rem0_integrableOn h0_int)
      (real_to_complex_top_integrableOn htop_int),
    heatZetaDerivZero_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.ofReal_re]

/-- **Zeta-Regularized Determinant Scaling Law**. -/
theorem zetaRegDet_scale {a : ℝ} (ha : 0 < a) {θ : ℝ → ℝ} {c_neg1 c_0 : ℝ}
    (h0_int : IntegrableOn (fun t : ℝ ↦ t⁻¹ * (θ t - t⁻¹ * c_neg1 - c_0)) (Ioc 0 1))
    (htop_int : IntegrableOn (fun t : ℝ ↦ t⁻¹ * θ t) (Ioi 1)) :
    zetaRegDet (fun t ↦ θ (a * t)) (a⁻¹ * c_neg1) c_0 = a ^ c_0 * zetaRegDet θ c_neg1 c_0 := by
  rw [zetaRegDet_def, realHeatZetaDerivZero_scale ha h0_int htop_int, Real.rpow_def_of_pos ha,
    show -(realHeatZetaDerivZero θ c_neg1 c_0 - Real.log a * c_0) =
      Real.log a * c_0 + -realHeatZetaDerivZero θ c_neg1 c_0 by ring,
    Real.exp_add, ← zetaRegDet_def]

/-- When `c_0 = 0`, `zetaRegDet` is strictly invariant under positive rescaling `t ↦ θ (a * t)`. -/
theorem zetaRegDet_scale_of_c_0_zero {a : ℝ} (ha : 0 < a) {θ : ℝ → ℝ} {c_neg1 : ℝ}
    (h0_int : IntegrableOn (fun t : ℝ ↦ t⁻¹ * (θ t - t⁻¹ * c_neg1 - 0)) (Ioc 0 1))
    (htop_int : IntegrableOn (fun t : ℝ ↦ t⁻¹ * θ t) (Ioi 1)) :
    zetaRegDet (fun t ↦ θ (a * t)) (a⁻¹ * c_neg1) 0 = zetaRegDet θ c_neg1 0 := by
  rw [zetaRegDet_scale ha h0_int htop_int, Real.rpow_zero, one_mul]

end ScalingAnomaly

/-! ### 3. Single-Eigenvalue and Finite-Spectrum Closed Forms -/

section SingleModeAndFiniteSpectrum

/-- Heat kernel `t ↦ exp(-μ * t)` of a single positive eigenvalue `μ > 0`. -/
noncomputable def singleModeHeat (μ : ℝ) (t : ℝ) : ℝ := Real.exp (-μ * t)

/-- Function-level unfolding of `singleModeHeat`. -/
theorem singleModeHeat_def (μ : ℝ) : singleModeHeat μ = fun t ↦ Real.exp (-μ * t) := rfl

/-- Pointwise evaluation of `singleModeHeat`. -/
@[grind =] theorem singleModeHeat_apply (μ : ℝ) (t : ℝ) :
    singleModeHeat μ t = Real.exp (-μ * t) := rfl

/-- Evaluation of `singleModeHeat` at `t = 0` equals `1`. -/
@[simp] theorem singleModeHeat_at_zero (μ : ℝ) : singleModeHeat μ 0 = 1 := by
  simp [singleModeHeat_apply]

/-- Scaling the eigenvalue by `a` equals dilating `t` by `a` in `singleModeHeat`. -/
theorem singleModeHeat_mul (a μ t : ℝ) : singleModeHeat (a * μ) t = singleModeHeat μ (a * t) := by
  simp only [singleModeHeat_apply]
  ring_nf

/-- Small-`t` remainder integrability on `(0, 1]` for `singleModeHeat μ` (`0 < μ`). -/
theorem integrableOn_singleModeHeat_Ioc {μ : ℝ} (hμ : 0 < μ) :
    IntegrableOn (fun t : ℝ ↦ t⁻¹ * (singleModeHeat μ t - t⁻¹ * 0 - 1)) (Ioc 0 1) := by
  have hinv_c : ContinuousOn (fun t : ℝ ↦ t⁻¹) (Ioc 0 1) :=
    continuousOn_inv₀.mono fun _ (ht : _ ∈ Ioc (0 : ℝ) 1) ↦ ht.1.ne'
  have hcont : ContinuousOn
      (fun t : ℝ ↦ t⁻¹ * (singleModeHeat μ t - t⁻¹ * 0 - 1)) (Ioc 0 1) :=
    hinv_c.mul ((((Real.continuous_exp.comp
      (continuous_const.mul continuous_id')).continuousOn).sub
      (hinv_c.mul continuousOn_const)).sub continuousOn_const)
  refine (integrableOn_const (C := μ) (hs := measure_Ioc_lt_top.ne)).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioc)
    ((ae_restrict_mem measurableSet_Ioc).mono fun t (ht : t ∈ Ioc (0 : ℝ) 1) ↦ ?_)
  simp only [singleModeHeat_apply, mul_zero, sub_zero, Real.norm_eq_abs, abs_mul,
    abs_of_pos (inv_pos.mpr ht.1)]
  have hle1 : Real.exp (-μ * t) - 1 ≤ 0 := by
    linarith [Real.exp_le_one_iff.mpr (show -μ * t ≤ 0 by nlinarith [ht.1])]
  rw [abs_of_nonpos hle1, neg_sub, inv_mul_le_iff₀ ht.1]
  linarith [Real.add_one_le_exp (-μ * t)]

private lemma integrableOn_exp_neg_mul_Ioi {μ : ℝ} (hμ : 0 < μ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-μ * t)) (Ioi 1) := by
  have hm : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ ((1 : ℂ) - 1) • (Real.exp (-(μ * t)) : ℂ))
      (Ioi 0) := TauCeti.mellinConvergent_exp_neg_mul hμ (by norm_num)
  have hm0 : IntegrableOn
      (fun t : ℝ ↦ Complex.reCLM ((t : ℂ) ^ ((1 : ℂ) - 1) • (Real.exp (-(μ * t)) : ℂ))) (Ioi 0) :=
    Complex.reCLM.integrable_comp hm
  have hm1 : IntegrableOn
      (fun t : ℝ ↦ Complex.reCLM ((t : ℂ) ^ ((1 : ℂ) - 1) • (Real.exp (-(μ * t)) : ℂ))) (Ioi 1) :=
    hm0.mono_set (Ioi_subset_Ioi zero_le_one)
  refine hm1.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [sub_self, Complex.cpow_zero, one_smul, Complex.reCLM_apply, Complex.ofReal_re, neg_mul]

/-- Large-`t` integrability on `(1, ∞)` of `t ↦ t⁻¹ * singleModeHeat μ t` (`0 < μ`). -/
theorem integrableOn_singleModeHeat_Ioi {μ : ℝ} (hμ : 0 < μ) :
    IntegrableOn (fun t : ℝ ↦ t⁻¹ * singleModeHeat μ t) (Ioi 1) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ t⁻¹ * singleModeHeat μ t) (Ioi 1) :=
    (continuousOn_inv₀.mono fun _ (ht : _ ∈ Ioi (1 : ℝ)) ↦ (zero_lt_one.trans ht).ne').mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id')).continuousOn
  refine (integrableOn_exp_neg_mul_Ioi hμ).mono' (hcont.aestronglyMeasurable measurableSet_Ioi)
    ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht : (1 : ℝ) < t) ↦ ?_)
  have ht0 : 0 < t := zero_lt_one.trans ht
  rw [singleModeHeat_apply,
    Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr ht0.le) (Real.exp_pos _).le)]
  exact mul_le_of_le_one_left (Real.exp_pos _).le (inv_le_one_of_one_le₀ ht.le)

private lemma mellinConvergent_singleMode_rem0 {μ : ℝ} (hμ : 0 < μ) {s : ℂ} (hs : -1 < s.re) :
    MellinConvergent
      ((Ioc 0 1).indicator fun t : ℝ ↦ (singleModeHeat μ t : ℂ) - t⁻¹ • (0 : ℂ) - 1) s := by
  have hfc : LocallyIntegrableOn (fun t : ℝ ↦ (singleModeHeat μ t : ℂ) - 1) (Ioi 0) :=
    ((Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp (continuous_const.mul continuous_id'))).sub
      continuous_const).continuousOn.locallyIntegrableOn measurableSet_Ioi
  have hfc_ind : LocallyIntegrableOn
      ((Ioc 0 1).indicator fun t : ℝ ↦ (singleModeHeat μ t : ℂ) - 1) (Ioi 0) :=
    fun x hx ↦ let ⟨u, hu, hgu⟩ := hfc x hx
      ⟨u, hu, hgu.indicator measurableSet_Ioc⟩
  have htop_ind : ((Ioc 0 1).indicator
      fun t : ℝ ↦ (singleModeHeat μ t : ℂ) - 1) =O[atTop] (· ^ (-(s.re + 1))) :=
    IsBigO.of_bound 0 ((eventually_gt_atTop (1 : ℝ)).mono fun t ht ↦ by
      simp [indicator_of_notMem (fun h : t ∈ Ioc (0 : ℝ) 1 ↦ not_lt_of_ge h.2 ht)])
  have h0_ind : ((Ioc 0 1).indicator
      fun t : ℝ ↦ (singleModeHeat μ t : ℂ) - 1) =O[𝓝[>] 0] (· ^ (-(-1 : ℝ))) := by
    refine IsBigO.of_bound μ (Filter.Eventually.mono (Ioc_mem_nhdsGT zero_lt_one) fun t ht ↦ ?_)
    rw [indicator_of_mem ht]
    simp only [singleModeHeat_apply, neg_neg, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, Real.rpow_one, abs_of_pos ht.1]
    rw [abs_of_nonpos (by linarith [Real.exp_le_one_iff.mpr (show -μ * t ≤ 0 by nlinarith [ht.1])])]
    linarith [Real.add_one_le_exp (-μ * t)]
  simpa only [smul_zero, sub_zero] using
    mellinConvergent_of_isBigO_rpow hfc_ind htop_ind (lt_add_one s.re) h0_ind hs

private lemma mellinConvergent_singleMode_top {μ : ℝ} (hμ : 0 < μ) {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent ((Ioi 1).indicator fun t : ℝ ↦ (singleModeHeat μ t : ℂ)) s := by
  have h' : MellinConvergent (fun t : ℝ ↦ (singleModeHeat μ t : ℂ)) s :=
    (TauCeti.mellinConvergent_exp_neg_mul hμ hs).congr_fun
      (fun t _ ↦ by simp only [singleModeHeat_apply, neg_mul]) measurableSet_Ioi
  exact (TauCeti.mellinConvergent_indicator_Ioi_iff zero_le_one).mpr
    (h'.mono_set (Ioi_subset_Ioi zero_le_one))

/-- For `μ = 1`, `realHeatZetaDerivZero (singleModeHeat 1) 0 1` vanishes identically. -/
@[simp, grind =] theorem realHeatZetaDerivZero_singleMode_one :
    realHeatZetaDerivZero (singleModeHeat 1) 0 1 = 0 := by
  rw [realHeatZetaDerivZero_def]
  have hfn : (fun t : ℝ ↦ (singleModeHeat 1 t : ℂ)) = fun t : ℝ ↦ (Real.exp (-t) : ℂ) := by
    ext t
    simp [singleModeHeat_apply]
  rw [hfn, Complex.ofReal_zero, Complex.ofReal_one, heatZetaDerivZero_def,
    MeasureTheory.mellinRegularizedIntegral_exp_neg, Complex.zero_re]

/-- For `μ = 1`, `zetaRegDet (singleModeHeat 1) 0 1` equals `1`. -/
@[simp, grind =] theorem zetaRegDet_singleMode_one : zetaRegDet (singleModeHeat 1) 0 1 = 1 := by
  rw [zetaRegDet_def, realHeatZetaDerivZero_singleMode_one, neg_zero, Real.exp_zero]

/-- **Single-Eigenvalue Regularized Zeta Derivative**: `realHeatZetaDerivZero = -Real.log μ`. -/
theorem realHeatZetaDerivZero_singleMode {μ : ℝ} (hμ : 0 < μ) :
    realHeatZetaDerivZero (singleModeHeat μ) 0 1 = -Real.log μ := by
  have hfn : singleModeHeat μ = fun t ↦ singleModeHeat 1 (μ * t) := by
    ext t
    simp only [singleModeHeat_apply]
    ring_nf
  have hscale := realHeatZetaDerivZero_scale hμ
    (integrableOn_singleModeHeat_Ioc zero_lt_one) (integrableOn_singleModeHeat_Ioi zero_lt_one)
  rw [mul_zero, realHeatZetaDerivZero_singleMode_one, mul_one, zero_sub] at hscale
  rw [hfn, hscale]

/-- Complex form of `realHeatZetaDerivZero_singleMode`. -/
theorem heatZetaDerivZero_singleMode {μ : ℝ} (hμ : 0 < μ) :
    heatZetaDerivZero (fun t ↦ (singleModeHeat μ t : ℂ)) 0 1 = -(Real.log μ : ℂ) := by
  have h := heatZetaDerivZero_ofReal (singleModeHeat μ) 0 1
  simp only [Complex.ofReal_zero, Complex.ofReal_one] at h
  rw [h, realHeatZetaDerivZero_singleMode hμ, Complex.ofReal_neg]

/-- **Single-Eigenvalue Zeta-Regularized Determinant**: `zetaRegDet (singleModeHeat μ) 0 1 = μ`. -/
theorem zetaRegDet_singleMode {μ : ℝ} (hμ : 0 < μ) : zetaRegDet (singleModeHeat μ) 0 1 = μ := by
  rw [zetaRegDet_def, realHeatZetaDerivZero_singleMode hμ, neg_neg, Real.exp_log hμ]

/-- **Single-Eigenvalue Spectral Zeta Evaluation**: on `0 < s.re`, equals `(μ : ℂ) ^ (-s)`. -/
theorem heatSpectralZeta_singleMode {μ : ℝ} (hμ : 0 < μ) {s : ℂ} (hs : 0 < s.re) :
    heatSpectralZeta (fun t ↦ (singleModeHeat μ t : ℂ)) 0 1 s = (μ : ℂ) ^ (-s) := by
  have h0_conv : MellinConvergent
      ((Ioc 0 1).indicator fun t : ℝ ↦ (singleModeHeat μ t : ℂ) - 1) s := by
    simpa only [smul_zero, sub_zero] using mellinConvergent_singleMode_rem0 hμ (by linarith)
  rw [heatSpectralZeta_zero_pole_eq_inv_Gamma_mul_mellin hs h0_conv
    (mellinConvergent_singleMode_top hμ hs)]
  have hμ_c : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ.ne'
  have hmellin : mellin (fun t : ℝ ↦ (singleModeHeat μ t : ℂ)) s =
      (μ : ℂ) ^ (-s) * Complex.Gamma s := by
    have hcongr : EqOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) • (singleModeHeat μ t : ℂ))
        (fun t : ℝ ↦ (μ : ℂ) ^ (-s) *
          (μ • ((fun u : ℝ ↦ (u : ℂ) ^ (s - 1) * (Real.exp (-u) : ℂ)) (μ * t)))) (Ioi 0) :=
      fun t ht ↦ by
        simp only [singleModeHeat_apply, smul_eq_mul, Complex.real_smul]
        rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hμ.le ht.le,
          show -μ * t = -(μ * t) by ring]
        have hpow : (μ : ℂ) ^ (-s) * (μ : ℂ) * (μ : ℂ) ^ (s - 1) = 1 := by
          calc (μ : ℂ) ^ (-s) * (μ : ℂ) * (μ : ℂ) ^ (s - 1)
            _ = (μ : ℂ) * ((μ : ℂ) ^ (-s) * (μ : ℂ) ^ (s - 1)) := by ring
            _ = (μ : ℂ) * (μ : ℂ)⁻¹ := by
                rw [← Complex.cpow_add _ _ hμ_c, show -s + (s - 1) = -1 by ring,
                  Complex.cpow_neg_one]
            _ = 1 := mul_inv_cancel₀ hμ_c
        calc (t : ℂ) ^ (s - 1) * (Real.exp (-(μ * t)) : ℂ)
          _ = ((μ : ℂ) ^ (-s) * (μ : ℂ) * (μ : ℂ) ^ (s - 1)) *
                ((t : ℂ) ^ (s - 1) * (Real.exp (-(μ * t)) : ℂ)) := by rw [hpow, one_mul]
          _ = (μ : ℂ) ^ (-s) * ((μ : ℂ) *
                (((μ : ℂ) ^ (s - 1) * (t : ℂ) ^ (s - 1)) * (Real.exp (-(μ * t)) : ℂ))) := by ring
    rw [mellin, setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      integral_smul,
      integral_comp_mul_left_Ioi' (fun u : ℝ ↦ (u : ℂ) ^ (s - 1) * (Real.exp (-u) : ℂ)) 0 hμ,
      mul_zero]
    congr 1
    rw [Complex.Gamma_eq_integral hs, Complex.GammaIntegral]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ mul_comm _ _
  rw [hmellin, ← mul_assoc, mul_comm (Complex.Gamma s)⁻¹, mul_assoc,
    inv_mul_cancel₀ (Complex.Gamma_ne_zero_of_re_pos hs), mul_one]

/-- Heat trace `t ↦ ∑ i : Fin n, exp(-Λ i * t)` of a finite spectrum `Λ : Fin n → ℝ`. -/
noncomputable def finiteSpectrumHeat (n : ℕ) (Λ : Fin n → ℝ) (t : ℝ) : ℝ :=
  ∑ i : Fin n, Real.exp (-Λ i * t)

/-- Function-level unfolding of `finiteSpectrumHeat`. -/
theorem finiteSpectrumHeat_def (n : ℕ) (Λ : Fin n → ℝ) :
    finiteSpectrumHeat n Λ = fun t ↦ ∑ i : Fin n, Real.exp (-Λ i * t) := rfl

/-- Pointwise evaluation of `finiteSpectrumHeat`. -/
@[grind =] theorem finiteSpectrumHeat_apply (n : ℕ) (Λ : Fin n → ℝ) (t : ℝ) :
    finiteSpectrumHeat n Λ t = ∑ i : Fin n, Real.exp (-Λ i * t) := rfl

/-- Decomposition of `finiteSpectrumHeat` as a sum of `singleModeHeat` kernels. -/
theorem finiteSpectrumHeat_eq_sum_singleMode (n : ℕ) (Λ : Fin n → ℝ) (t : ℝ) :
    finiteSpectrumHeat n Λ t = ∑ i : Fin n, singleModeHeat (Λ i) t := rfl

/-- An empty spectrum (`n = 0`) has identically zero heat trace. -/
@[simp] theorem finiteSpectrumHeat_zero_modes (Λ : Fin 0 → ℝ) : finiteSpectrumHeat 0 Λ = 0 := by
  ext t
  simp [finiteSpectrumHeat_apply]

/-- Evaluation of `heatSpectralZeta` for `finiteSpectrumHeat n Λ` at `s = 0` equals `(n : ℂ)`. -/
theorem heatSpectralZeta_finiteSpectrum_zero (n : ℕ) (Λ : Fin n → ℝ) :
    heatSpectralZeta (fun t ↦ (finiteSpectrumHeat n Λ t : ℂ)) 0 n 0 = n :=
  heatSpectralZeta_zero _ 0 n

/-- **Finite-Spectrum Spectral Zeta Dirichlet Series**. -/
theorem heatSpectralZeta_finiteSpectrum {n : ℕ} {Λ : Fin n → ℝ} (hΛ : ∀ i, 0 < Λ i)
    {s : ℂ} (hs : 0 < s.re) :
    heatSpectralZeta (fun t ↦ (finiteSpectrumHeat n Λ t : ℂ)) 0 n s =
      ∑ i : Fin n, (Λ i : ℂ) ^ (-s) := by
  have hfn : (fun t : ℝ ↦ (finiteSpectrumHeat n Λ t : ℂ)) =
      fun t : ℝ ↦ ∑ i ∈ (Finset.univ : Finset (Fin n)), (singleModeHeat (Λ i) t : ℂ) := by
    ext t
    simp [finiteSpectrumHeat_apply, singleModeHeat_apply]
  have hn : (n : ℂ) = ∑ _i ∈ (Finset.univ : Finset (Fin n)), (1 : ℂ) := by simp
  have h0 : (0 : ℂ) = ∑ _i ∈ (Finset.univ : Finset (Fin n)), (0 : ℂ) := by simp
  rw [hfn, h0, hn, heatSpectralZeta_sum Finset.univ
    (fun i t ↦ (singleModeHeat (Λ i) t : ℂ)) (fun _ ↦ 0) (fun _ ↦ 1)
    (fun i _ ↦ mellinConvergent_singleMode_rem0 (hΛ i) (by linarith))
    (fun i _ ↦ mellinConvergent_singleMode_top (hΛ i) hs)]
  exact Finset.sum_congr rfl fun i _ ↦ heatSpectralZeta_singleMode (hΛ i) hs

/-- **Finite-Spectrum Regularized Zeta Derivative**: `-∑ i : Fin n, Real.log (Λ i)`. -/
theorem realHeatZetaDerivZero_finiteSpectrum {n : ℕ} {Λ : Fin n → ℝ} (hΛ : ∀ i, 0 < Λ i) :
    realHeatZetaDerivZero (finiteSpectrumHeat n Λ) 0 n = -∑ i : Fin n, Real.log (Λ i) := by
  have hfn : finiteSpectrumHeat n Λ =
      fun t ↦ ∑ i ∈ (Finset.univ : Finset (Fin n)), singleModeHeat (Λ i) t := rfl
  have hn : (n : ℝ) = ∑ _i ∈ (Finset.univ : Finset (Fin n)), (1 : ℝ) := by simp
  have h0 : (0 : ℝ) = ∑ _i ∈ (Finset.univ : Finset (Fin n)), (0 : ℝ) := by simp
  rw [hfn, h0, hn, realHeatZetaDerivZero_sum Finset.univ
    (fun i ↦ singleModeHeat (Λ i)) (fun _ ↦ 0) (fun _ ↦ 1)
    (fun i _ ↦ integrableOn_singleModeHeat_Ioc (hΛ i))
    (fun i _ ↦ integrableOn_singleModeHeat_Ioi (hΛ i)), ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ realHeatZetaDerivZero_singleMode (hΛ i)

/-- Complex form of `realHeatZetaDerivZero_finiteSpectrum`. -/
theorem heatZetaDerivZero_finiteSpectrum {n : ℕ} {Λ : Fin n → ℝ} (hΛ : ∀ i, 0 < Λ i) :
    heatZetaDerivZero (fun t ↦ (finiteSpectrumHeat n Λ t : ℂ)) 0 n =
      -∑ i : Fin n, (Real.log (Λ i) : ℂ) := by
  have h := heatZetaDerivZero_ofReal (finiteSpectrumHeat n Λ) 0 n
  simp only [Complex.ofReal_zero, Complex.ofReal_natCast] at h
  rw [h, realHeatZetaDerivZero_finiteSpectrum hΛ, Complex.ofReal_neg, Complex.ofReal_sum]

/-- **Classical Determinant Recovery**: `zetaRegDet` recovers `∏ i : Fin n, Λ i`. -/
theorem zetaRegDet_finiteSpectrum {n : ℕ} {Λ : Fin n → ℝ} (hΛ : ∀ i, 0 < Λ i) :
    zetaRegDet (finiteSpectrumHeat n Λ) 0 n = ∏ i : Fin n, Λ i := by
  rw [zetaRegDet_def, realHeatZetaDerivZero_finiteSpectrum hΛ, neg_neg, Real.exp_sum]
  exact Finset.prod_congr rfl fun i _ ↦ Real.exp_log (hΛ i)

/-- Scaling all eigenvalues of a finite positive spectrum by `a > 0` scales `zetaRegDet` by
`a ^ n`. -/
theorem zetaRegDet_finiteSpectrum_scale {n : ℕ} {Λ : Fin n → ℝ} (hΛ : ∀ i, 0 < Λ i)
    {a : ℝ} (ha : 0 < a) :
    zetaRegDet (finiteSpectrumHeat n (fun i ↦ a * Λ i)) 0 n = a ^ n * ∏ i : Fin n, Λ i := by
  rw [zetaRegDet_finiteSpectrum (fun i ↦ mul_pos ha (hΛ i)), Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end SingleModeAndFiniteSpectrum

/-! ### 4. Euler-Derivative Heat Transgression and Holomorphic Parameter Variation -/

section TransgressionAndVariation

/-- **Euler-Derivative Heat Transgression (`HasDerivAt` Form)**. -/
theorem heatZetaDerivZero_mul_hasDerivAt {ψ ψ' : ℝ → ℂ} {ψ₀ : ℂ}
    (hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt ψ (ψ' t) t)
    (hψ'0 : IntegrableOn ψ' (Ioc 0 1)) (hψ'top : IntegrableOn ψ' (Ioi 1))
    (h0 : Tendsto ψ (𝓝[>] 0) (𝓝 ψ₀)) (htop : Tendsto ψ atTop (𝓝 0)) :
    heatZetaDerivZero (fun t ↦ (t : ℂ) * ψ' t) 0 0 = -ψ₀ := by
  have hcongr : EqOn (fun t : ℝ ↦ (t : ℂ) * ψ' t) (fun t : ℝ ↦ t • ψ' t) (Ioi 0) :=
    fun t _ ↦ by simp [Complex.real_smul]
  rw [heatZetaDerivZero_congr_Ioi hcongr, heatZetaDerivZero_def,
    MeasureTheory.mellinRegularizedIntegral_mul_deriv hderiv hψ'0 hψ'top h0 htop, zero_sub]

/-- **Euler-Derivative Heat Transgression (`deriv` Form)**:
`heatZetaDerivZero (fun t ↦ (t : ℂ) * deriv ψ t) 0 0 = -ψ₀`. -/
theorem heatZetaDerivZero_mul_deriv {ψ : ℝ → ℂ} {ψ₀ : ℂ}
    (hdiff : ∀ t ∈ Ioi (0 : ℝ), DifferentiableAt ℝ ψ t)
    (hψ'0 : IntegrableOn (deriv ψ) (Ioc 0 1)) (hψ'top : IntegrableOn (deriv ψ) (Ioi 1))
    (h0 : Tendsto ψ (𝓝[>] 0) (𝓝 ψ₀)) (htop : Tendsto ψ atTop (𝓝 0)) :
    heatZetaDerivZero (fun t ↦ (t : ℂ) * deriv ψ t) 0 0 = -ψ₀ :=
  heatZetaDerivZero_mul_hasDerivAt (fun t ht ↦ (hdiff t ht).hasDerivAt) hψ'0 hψ'top h0 htop

/-- Real-valued Euler-derivative heat transgression identity. -/
theorem realHeatZetaDerivZero_mul_deriv {ψ : ℝ → ℝ} {ψ₀ : ℝ}
    (hdiff : ∀ t ∈ Ioi (0 : ℝ), DifferentiableAt ℝ ψ t)
    (hψ'0 : IntegrableOn (deriv ψ) (Ioc 0 1)) (hψ'top : IntegrableOn (deriv ψ) (Ioi 1))
    (h0 : Tendsto ψ (𝓝[>] 0) (𝓝 ψ₀)) (htop : Tendsto ψ atTop (𝓝 0)) :
    realHeatZetaDerivZero (fun t ↦ t * deriv ψ t) 0 0 = -ψ₀ := by
  have hc_deriv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt (fun u : ℝ ↦ (ψ u : ℂ)) (Complex.ofReal (deriv ψ t)) t :=
    fun t ht ↦ (hdiff t ht).hasDerivAt.ofReal_comp
  have hc_0 : Tendsto (fun u : ℝ ↦ (ψ u : ℂ)) (𝓝[>] 0) (𝓝 (ψ₀ : ℂ)) :=
    (Complex.continuous_ofReal.tendsto ψ₀).comp h0
  have hc_top : Tendsto (fun u : ℝ ↦ (ψ u : ℂ)) atTop (𝓝 (0 : ℂ)) := by
    rw [← Complex.ofReal_zero]
    exact ((Complex.continuous_ofReal.tendsto 0).comp htop).congr fun _ ↦ rfl
  rw [realHeatZetaDerivZero_def]
  have hfn : (fun t : ℝ ↦ ((t * deriv ψ t : ℝ) : ℂ)) =
      fun t : ℝ ↦ (t : ℂ) * Complex.ofReal (deriv ψ t) := by
    ext t
    simp
  rw [hfn, Complex.ofReal_zero,
    heatZetaDerivZero_mul_hasDerivAt hc_deriv hψ'0.ofReal hψ'top.ofReal hc_0 hc_top,
    ← Complex.ofReal_neg, Complex.ofReal_re]

/-- Zeta-regularized determinant of `t ↦ t * deriv ψ t` equals `Real.exp ψ₀`. -/
theorem zetaRegDet_mul_deriv {ψ : ℝ → ℝ} {ψ₀ : ℝ}
    (hdiff : ∀ t ∈ Ioi (0 : ℝ), DifferentiableAt ℝ ψ t)
    (hψ'0 : IntegrableOn (deriv ψ) (Ioc 0 1)) (hψ'top : IntegrableOn (deriv ψ) (Ioi 1))
    (h0 : Tendsto ψ (𝓝[>] 0) (𝓝 ψ₀)) (htop : Tendsto ψ atTop (𝓝 0)) :
    zetaRegDet (fun t ↦ t * deriv ψ t) 0 0 = Real.exp ψ₀ := by
  rw [zetaRegDet_def, realHeatZetaDerivZero_mul_deriv hdiff hψ'0 hψ'top h0 htop, neg_neg]

/-- Unconditional concrete transgression witness on `t ↦ -μ * t * exp(-μ * t)` (`0 < μ`). -/
theorem realHeatZetaDerivZero_neg_mul_exp_transgression {μ : ℝ} (hμ : 0 < μ) :
    realHeatZetaDerivZero (fun t ↦ -μ * t * Real.exp (-μ * t)) 0 0 = -1 ∧
      zetaRegDet (fun t ↦ -μ * t * Real.exp (-μ * t)) 0 0 = Real.exp 1 := by
  let ψ : ℝ → ℝ := fun u ↦ Real.exp (-μ * u)
  have hderiv : ∀ t : ℝ, HasDerivAt ψ (-μ * Real.exp (-μ * t)) t := fun t ↦ by
    have hd1 : HasDerivAt (fun u : ℝ ↦ -μ * u) (-μ) t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul (-μ)
    exact ((Real.hasDerivAt_exp (-μ * t)).comp t hd1).congr_deriv (mul_comm _ _)
  have hfn : (fun t : ℝ ↦ -μ * t * Real.exp (-μ * t)) = fun t : ℝ ↦ t * deriv ψ t := by
    ext t
    rw [(hderiv t).deriv]
    ring
  have h0_int : IntegrableOn (deriv ψ) (Ioc 0 1) :=
    ((continuousOn_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id')).continuousOn).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self).congr_fun (fun t _ ↦ ((hderiv t).deriv).symm) measurableSet_Ioc
  have htop_int : IntegrableOn (deriv ψ) (Ioi 1) := by
    have hm : IntegrableOn (fun t : ℝ ↦ -μ * Real.exp (-μ * t)) (Ioi 1) :=
      (integrableOn_exp_neg_mul_Ioi hμ).const_mul (-μ)
    exact hm.congr_fun (fun t _ ↦ ((hderiv t).deriv).symm) measurableSet_Ioi
  have hlim0 : Tendsto ψ (𝓝[>] 0) (𝓝 1) := by
    have hcont : Continuous ψ := Real.continuous_exp.comp (continuous_const.mul continuous_id')
    rw [show (1 : ℝ) = ψ 0 by simp [ψ]]
    exact hcont.continuousWithinAt.tendsto
  have hlim_top : Tendsto ψ atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      ((tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop hμ tendsto_id)).congr
        fun t ↦ by simp [Function.comp_apply])
  rw [hfn]
  exact ⟨realHeatZetaDerivZero_mul_deriv (fun t _ ↦ (hderiv t).differentiableAt)
      h0_int htop_int hlim0 hlim_top,
    zetaRegDet_mul_deriv (fun t _ ↦ (hderiv t).differentiableAt)
      h0_int htop_int hlim0 hlim_top⟩

/-- Pointwise complex derivative of `z ↦ heatZetaDerivZero (θ z) (c_neg1 z) (c_0 z)` at `z₀`. -/
theorem hasDerivAt_heatZetaDerivZero {z₀ : ℂ} {U : Set ℂ} (hU : U ∈ 𝓝 z₀)
    {θ θ' : ℂ → ℝ → ℂ} {c_neg1 c_neg1' c_0 c_0' : ℂ → ℂ}
    (hc_neg1 : ∀ z ∈ U, HasDerivAt c_neg1 (c_neg1' z) z)
    (hc_0 : ∀ z ∈ U, HasDerivAt c_0 (c_0' z) z)
    (hθ0_int : ∀ z ∈ U, IntegrableOn
      (fun t : ℝ ↦ t⁻¹ • (θ z t - t⁻¹ • c_neg1 z - c_0 z)) (Ioc 0 1))
    (hθtop_int : ∀ z ∈ U, IntegrableOn (fun t : ℝ ↦ t⁻¹ • θ z t) (Ioi 1))
    (hθ_deriv : ∀ t ∈ Ioi (0 : ℝ), ∀ z ∈ U, HasDerivAt (fun w ↦ θ w t) (θ' z t) z)
    {B₀ B_top : ℝ → ℝ} (hB₀ : IntegrableOn B₀ (Ioc 0 1)) (hB_top : IntegrableOn B_top (Ioi 1))
    (hθ'0_meas : AEStronglyMeasurable
      (fun t : ℝ ↦ t⁻¹ • (θ' z₀ t - t⁻¹ • c_neg1' z₀ - c_0' z₀)) (volume.restrict (Ioc 0 1)))
    (hθ'top_meas : AEStronglyMeasurable
      (fun t : ℝ ↦ t⁻¹ • θ' z₀ t) (volume.restrict (Ioi 1)))
    (hbound0 : ∀ᵐ (t : ℝ) ∂volume.restrict (Ioc 0 1), ∀ z ∈ U,
      ‖t⁻¹ • (θ' z t - t⁻¹ • c_neg1' z - c_0' z)‖ ≤ B₀ t)
    (hbound_top : ∀ᵐ (t : ℝ) ∂volume.restrict (Ioi 1), ∀ z ∈ U, ‖t⁻¹ • θ' z t‖ ≤ B_top t) :
    HasDerivAt (fun z ↦ heatZetaDerivZero (θ z) (c_neg1 z) (c_0 z))
      (heatZetaDerivZero (θ' z₀) (c_neg1' z₀) (c_0' z₀)) z₀ := by
  have htop_int' : ∀ z ∈ U, IntegrableOn (fun t : ℝ ↦ t⁻¹ • (θ z t - 0)) (Ioi 1) := by
    simpa only [sub_zero] using hθtop_int
  have htop_meas' : AEStronglyMeasurable
      (fun t : ℝ ↦ t⁻¹ • (θ' z₀ t - (0 : ℂ))) (volume.restrict (Ioi 1)) := by
    simpa only [sub_zero] using hθ'top_meas
  have hbound_top' : ∀ᵐ (t : ℝ) ∂volume.restrict (Ioi 1), ∀ z ∈ U,
      ‖t⁻¹ • (θ' z t - (0 : ℂ))‖ ≤ B_top t := by
    simpa only [sub_zero] using hbound_top
  exact MeasureTheory.hasDerivAt_mellinRegularizedIntegral (c_top := fun _ ↦ 0)
    (c_top' := fun _ ↦ 0) hU hc_neg1 hc_0 (fun z _ ↦ hasDerivAt_const z (0 : ℂ))
    hθ0_int htop_int' hθ_deriv hB₀ hB_top hθ'0_meas htop_meas' hbound0 hbound_top'

/-- **Quillen--Bismut--Gillet--Soulé Variational Heat Transgression Theorem**. -/
theorem hasDerivAt_heatZetaDerivZero_transgression {z₀ : ℂ} {U : Set ℂ} (hU : U ∈ 𝓝 z₀)
    {θ θ' : ℂ → ℝ → ℂ} {c_neg1 c_0 : ℂ} {ψ ψ' : ℝ → ℂ} {ψ₀ : ℂ}
    (hθ0_int : ∀ z ∈ U, IntegrableOn
      (fun t : ℝ ↦ t⁻¹ • (θ z t - t⁻¹ • c_neg1 - c_0)) (Ioc 0 1))
    (hθtop_int : ∀ z ∈ U, IntegrableOn (fun t : ℝ ↦ t⁻¹ • θ z t) (Ioi 1))
    (hθ_deriv : ∀ t ∈ Ioi (0 : ℝ), ∀ z ∈ U, HasDerivAt (fun w ↦ θ w t) (θ' z t) z)
    {B₀ B_top : ℝ → ℝ} (hB₀ : IntegrableOn B₀ (Ioc 0 1)) (hB_top : IntegrableOn B_top (Ioi 1))
    (hθ'0_meas : AEStronglyMeasurable (fun t : ℝ ↦ t⁻¹ • θ' z₀ t) (volume.restrict (Ioc 0 1)))
    (hθ'top_meas : AEStronglyMeasurable (fun t : ℝ ↦ t⁻¹ • θ' z₀ t) (volume.restrict (Ioi 1)))
    (hbound0 : ∀ᵐ (t : ℝ) ∂volume.restrict (Ioc 0 1), ∀ z ∈ U, ‖t⁻¹ • θ' z t‖ ≤ B₀ t)
    (hbound_top : ∀ᵐ (t : ℝ) ∂volume.restrict (Ioi 1), ∀ z ∈ U, ‖t⁻¹ • θ' z t‖ ≤ B_top t)
    (htrans : ∀ t ∈ Ioi (0 : ℝ), θ' z₀ t = (t : ℂ) * ψ' t)
    (hψ_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt ψ (ψ' t) t)
    (hψ0 : Tendsto ψ (𝓝[>] 0) (𝓝 ψ₀)) (hψtop : Tendsto ψ atTop (𝓝 0)) :
    HasDerivAt (fun z ↦ heatZetaDerivZero (θ z) c_neg1 c_0) (-ψ₀) z₀ := by
  have hmeas0' : AEStronglyMeasurable
      (fun t : ℝ ↦ t⁻¹ • (θ' z₀ t - t⁻¹ • (0 : ℂ) - (0 : ℂ))) (volume.restrict (Ioc 0 1)) := by
    simpa only [smul_zero, sub_zero] using hθ'0_meas
  have hbound0' : ∀ᵐ (t : ℝ) ∂volume.restrict (Ioc 0 1), ∀ z ∈ U,
      ‖t⁻¹ • (θ' z t - t⁻¹ • (0 : ℂ) - (0 : ℂ))‖ ≤ B₀ t := by
    simpa only [smul_zero, sub_zero] using hbound0
  have hd := hasDerivAt_heatZetaDerivZero (c_neg1' := fun _ ↦ 0) (c_0' := fun _ ↦ 0) hU
    (fun z _ ↦ hasDerivAt_const z c_neg1) (fun z _ ↦ hasDerivAt_const z c_0)
    hθ0_int hθtop_int hθ_deriv hB₀ hB_top hmeas0' hθ'top_meas hbound0' hbound_top
  have hz₀ : z₀ ∈ U := mem_of_mem_nhds hU
  have hψ'0 : IntegrableOn ψ' (Ioc 0 1) := by
    have hdom : IntegrableOn (fun t : ℝ ↦ t⁻¹ • θ' z₀ t) (Ioc 0 1) :=
      hB₀.mono' hθ'0_meas (hbound0.mono fun t ht ↦ ht z₀ hz₀)
    refine hdom.congr_fun (fun t ht ↦ ?_) measurableSet_Ioc
    change t⁻¹ • θ' z₀ t = ψ' t
    rw [htrans t ht.1, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
      inv_mul_cancel₀ ht.1.ne', Complex.ofReal_one, one_mul]
  have hψ'top : IntegrableOn ψ' (Ioi 1) := by
    have hdom : IntegrableOn (fun t : ℝ ↦ t⁻¹ • θ' z₀ t) (Ioi 1) :=
      hB_top.mono' hθ'top_meas (hbound_top.mono fun t ht ↦ ht z₀ hz₀)
    refine hdom.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    have ht0 : 0 < t := zero_lt_one.trans ht
    change t⁻¹ • θ' z₀ t = ψ' t
    rw [htrans t ht0, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
      inv_mul_cancel₀ ht0.ne', Complex.ofReal_one, one_mul]
  have heval : heatZetaDerivZero (θ' z₀) 0 0 = -ψ₀ := by
    rw [heatZetaDerivZero_congr_Ioi htrans,
      heatZetaDerivZero_mul_hasDerivAt hψ_deriv hψ'0 hψ'top hψ0 hψtop]
  rwa [heval] at hd

end TransgressionAndVariation

/-! ### 5. Infinite-Dimensional Weyl-Pole Witnesses and Subtraction Sharpness -/

section WeylPoleWitnessesAndSharpness

/-- Infinite-dimensional Weyl-pole model heat trace `θ_Weyl(t) = (t⁻¹ + 1) * exp(-t)` on `(0, ∞)`
(`c_neg1 = 1, c_0 = 0`). -/
noncomputable def weylPoleHeat (t : ℝ) : ℝ := (t⁻¹ + 1) * Real.exp (-t)

/-- Function-level unfolding of `weylPoleHeat`. -/
theorem weylPoleHeat_def : weylPoleHeat = fun t ↦ (t⁻¹ + 1) * Real.exp (-t) := rfl

/-- Pointwise evaluation of `weylPoleHeat`. -/
@[grind =] theorem weylPoleHeat_apply (t : ℝ) :
    weylPoleHeat t = (t⁻¹ + 1) * Real.exp (-t) := rfl

/-- Shifted Weyl-pole model heat trace `θ̃_Weyl(t) = (t⁻¹ + 2) * exp(-t)` (`c_neg1 = 1, c_0 = 1`).
-/
noncomputable def shiftedWeylPoleHeat (t : ℝ) : ℝ := (t⁻¹ + 2) * Real.exp (-t)

/-- Function-level unfolding of `shiftedWeylPoleHeat`. -/
theorem shiftedWeylPoleHeat_def : shiftedWeylPoleHeat = fun t ↦ (t⁻¹ + 2) * Real.exp (-t) := rfl

/-- Pointwise evaluation of `shiftedWeylPoleHeat`. -/
@[grind =] theorem shiftedWeylPoleHeat_apply (t : ℝ) :
    shiftedWeylPoleHeat t = (t⁻¹ + 2) * Real.exp (-t) := rfl

/-- Decomposition of `shiftedWeylPoleHeat` as `weylPoleHeat + singleModeHeat 1`. -/
theorem shiftedWeylPoleHeat_eq_add :
    shiftedWeylPoleHeat = weylPoleHeat + singleModeHeat 1 := by
  ext t
  simp only [shiftedWeylPoleHeat_apply, Pi.add_apply, weylPoleHeat_apply, singleModeHeat_apply,
    neg_one_mul]
  ring

private lemma weylPole_quad_bound {t : ℝ} (ht0 : 0 ≤ t) :
    0 ≤ Real.exp (-t) - 1 + t ∧ Real.exp (-t) - 1 + t ≤ t * t := by
  refine ⟨by linarith [Real.add_one_le_exp (-t)], ?_⟩
  have hsum := Real.sum_le_exp_of_nonneg ht0 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
    div_one] at hsum
  have hmul : 1 ≤ Real.exp t * (1 - t + t * t) := by
    have h1 : (1 + t + t ^ 2 / 2) * (1 - t + t * t) =
        1 + t ^ 2 / 2 + t ^ 3 / 2 + t ^ 4 / 2 := by ring
    nlinarith [mul_le_mul_of_nonneg_right hsum (show 0 ≤ 1 - t + t * t by nlinarith),
      sq_nonneg t, pow_nonneg ht0 3, pow_nonneg ht0 4]
  rw [Real.exp_neg]
  have hinv : (Real.exp t)⁻¹ ≤ 1 - t + t * t :=
    (inv_le_iff_one_le_mul₀' (Real.exp_pos t)).mpr hmul
  linarith

/-- Small-`t` remainder integrability on `(0, 1]` for `weylPoleHeat` with `(1, 0)`. -/
theorem integrableOn_weylPoleHeat_Ioc :
    IntegrableOn (fun t : ℝ ↦ t⁻¹ * (weylPoleHeat t - t⁻¹ * 1 - 0)) (Ioc 0 1) := by
  have hinv_c : ContinuousOn (fun t : ℝ ↦ t⁻¹) (Ioc 0 1) :=
    continuousOn_inv₀.mono fun _ (ht : _ ∈ Ioc (0 : ℝ) 1) ↦ ht.1.ne'
  have hcont : ContinuousOn
      (fun t : ℝ ↦ t⁻¹ * (weylPoleHeat t - t⁻¹ * 1 - 0)) (Ioc 0 1) :=
    hinv_c.mul (((((hinv_c.add continuousOn_const).mul
      (Real.continuous_exp.comp continuous_neg).continuousOn)).sub
      (hinv_c.mul continuousOn_const)).sub continuousOn_const)
  refine (integrableOn_const (C := (2 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioc)
    ((ae_restrict_mem measurableSet_Ioc).mono fun t (ht : t ∈ Ioc (0 : ℝ) 1) ↦ ?_)
  rw [weylPoleHeat_apply, mul_one, sub_zero, Real.norm_eq_abs,
    show t⁻¹ * ((t⁻¹ + 1) * Real.exp (-t) - t⁻¹) =
      (Real.exp (-t) - 1 + t) / (t * t) + (Real.exp (-t) - 1) / t by
      field_simp [ht.1.ne']
      ring]
  obtain ⟨hlo, hhi⟩ := weylPole_quad_bound ht.1.le
  have hb1 : |(Real.exp (-t) - 1 + t) / (t * t)| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg hlo (mul_nonneg ht.1.le ht.1.le)), div_le_one (mul_pos ht.1 ht.1)]
    exact hhi
  have hb2 : |(Real.exp (-t) - 1) / t| ≤ 1 := by
    rw [abs_div, abs_of_pos ht.1, div_le_one ht.1,
      abs_of_nonpos (by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.1.le)])]
    linarith
  linarith [abs_add_le ((Real.exp (-t) - 1 + t) / (t * t)) ((Real.exp (-t) - 1) / t)]

/-- Large-`t` integrability on `(1, ∞)` of `t ↦ t⁻¹ * weylPoleHeat t`. -/
theorem integrableOn_weylPoleHeat_Ioi :
    IntegrableOn (fun t : ℝ ↦ t⁻¹ * weylPoleHeat t) (Ioi 1) := by
  have hinv_c : ContinuousOn (fun t : ℝ ↦ t⁻¹) (Ioi 1) :=
    continuousOn_inv₀.mono fun _ (ht : _ ∈ Ioi (1 : ℝ)) ↦ (zero_lt_one.trans ht).ne'
  have hcont : ContinuousOn (fun t : ℝ ↦ t⁻¹ * weylPoleHeat t) (Ioi 1) :=
    hinv_c.mul ((hinv_c.add continuousOn_const).mul
      (Real.continuous_exp.comp continuous_neg).continuousOn)
  refine ((integrableOn_singleModeHeat_Ioi zero_lt_one).const_mul 2).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioi)
    ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht : (1 : ℝ) < t) ↦ ?_)
  have ht0 : 0 < t := zero_lt_one.trans ht
  rw [weylPoleHeat_apply, singleModeHeat_apply, neg_one_mul,
    Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr ht0.le)
      (mul_nonneg (by positivity) (Real.exp_pos _).le))]
  have hinv_le : t⁻¹ + 1 ≤ 2 := by linarith [inv_le_one_of_one_le₀ ht.le]
  calc t⁻¹ * ((t⁻¹ + 1) * Real.exp (-t))
    _ ≤ t⁻¹ * (2 * Real.exp (-t)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hinv_le (Real.exp_pos _).le) (inv_nonneg.mpr ht0.le)
    _ = 2 * (t⁻¹ * Real.exp (-t)) := by ring

/-- On `1 < s.re`, `heatSpectralZeta` of `weylPoleHeat` with `(1, 0)` equals `s / (s - 1)`. -/
theorem heatSpectralZeta_weylPoleHeat {s : ℂ} (hs : 1 < s.re) :
    heatSpectralZeta (fun t ↦ (weylPoleHeat t : ℂ)) 1 0 s = s / (s - 1) :=
  MeasureTheory.mellinGammaZeta_inv_add_one_mul_exp_neg hs

/-- Complex regularized derivative of `weylPoleHeat` at `s = 0` equals `-1`. -/
@[simp, grind =] theorem heatZetaDerivZero_weylPoleHeat :
    heatZetaDerivZero (fun t ↦ (weylPoleHeat t : ℂ)) 1 0 = -1 :=
  MeasureTheory.mellinRegularizedIntegral_inv_add_one_mul_exp_neg

/-- Real regularized derivative of `weylPoleHeat` at `s = 0` equals `-1`. -/
@[simp, grind =] theorem realHeatZetaDerivZero_weylPoleHeat :
    realHeatZetaDerivZero weylPoleHeat 1 0 = -1 := by
  rw [realHeatZetaDerivZero_def, Complex.ofReal_one, Complex.ofReal_zero,
    heatZetaDerivZero_weylPoleHeat, Complex.neg_re, Complex.one_re]

/-- **Weyl-Pole Zeta-Regularized Determinant Witness**: `zetaRegDet weylPoleHeat 1 0 = exp 1`. -/
@[simp, grind =] theorem zetaRegDet_weylPoleHeat : zetaRegDet weylPoleHeat 1 0 = Real.exp 1 := by
  rw [zetaRegDet_def, realHeatZetaDerivZero_weylPoleHeat, neg_neg]

/-- Real regularized derivative of `shiftedWeylPoleHeat` (`c_neg1 = 1, c_0 = 1`) equals `-1`. -/
@[simp, grind =] theorem realHeatZetaDerivZero_shiftedWeylPoleHeat :
    realHeatZetaDerivZero shiftedWeylPoleHeat 1 1 = -1 := by
  nth_rw 1 [show (1 : ℝ) = 1 + 0 from (add_zero 1).symm]
  nth_rw 2 [show (1 : ℝ) = 0 + 1 from (zero_add 1).symm]
  rw [shiftedWeylPoleHeat_eq_add,
    realHeatZetaDerivZero_add integrableOn_weylPoleHeat_Ioc integrableOn_weylPoleHeat_Ioi
      (integrableOn_singleModeHeat_Ioc zero_lt_one) (integrableOn_singleModeHeat_Ioi zero_lt_one),
    realHeatZetaDerivZero_weylPoleHeat, realHeatZetaDerivZero_singleMode_one, add_zero]

/-- Complex regularized derivative of `shiftedWeylPoleHeat` (`c_neg1 = 1, c_0 = 1`) equals `-1`. -/
@[simp, grind =] theorem heatZetaDerivZero_shiftedWeylPoleHeat :
    heatZetaDerivZero (fun t ↦ (shiftedWeylPoleHeat t : ℂ)) 1 1 = -1 := by
  have h := heatZetaDerivZero_ofReal shiftedWeylPoleHeat 1 1
  simp only [Complex.ofReal_one] at h
  rw [h, realHeatZetaDerivZero_shiftedWeylPoleHeat, Complex.ofReal_neg, Complex.ofReal_one]

/-- **Shifted Weyl-Pole Zeta-Regularized Determinant Witness**: `zetaRegDet = Real.exp 1`. -/
@[simp, grind =] theorem zetaRegDet_shiftedWeylPoleHeat :
    zetaRegDet shiftedWeylPoleHeat 1 1 = Real.exp 1 := by
  rw [zetaRegDet_def, realHeatZetaDerivZero_shiftedWeylPoleHeat, neg_neg]

/-- Scaling `shiftedWeylPoleHeat` by `a > 0` gives determinant `a * Real.exp 1`. -/
theorem zetaRegDet_shiftedWeylPoleHeat_scale {a : ℝ} (ha : 0 < a) :
    zetaRegDet (fun t ↦ shiftedWeylPoleHeat (a * t)) a⁻¹ 1 = a * Real.exp 1 := by
  have h0_int : IntegrableOn
      (fun t : ℝ ↦ t⁻¹ * (shiftedWeylPoleHeat t - t⁻¹ * 1 - 1)) (Ioc 0 1) := by
    refine (integrableOn_weylPoleHeat_Ioc.add
      (integrableOn_singleModeHeat_Ioc zero_lt_one)).congr_fun (fun t _ ↦ ?_) measurableSet_Ioc
    simp only [Pi.add_apply, shiftedWeylPoleHeat_apply, weylPoleHeat_apply, singleModeHeat_apply,
      neg_one_mul]
    ring
  have htop_int : IntegrableOn (fun t : ℝ ↦ t⁻¹ * shiftedWeylPoleHeat t) (Ioi 1) := by
    refine (integrableOn_weylPoleHeat_Ioi.add
      (integrableOn_singleModeHeat_Ioi zero_lt_one)).congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    simp only [Pi.add_apply, shiftedWeylPoleHeat_apply, weylPoleHeat_apply, singleModeHeat_apply,
      neg_one_mul]
    ring
  rw [show a⁻¹ = a⁻¹ * 1 from (mul_one a⁻¹).symm, zetaRegDet_scale ha h0_int htop_int,
    Real.rpow_one, zetaRegDet_shiftedWeylPoleHeat]

/-- **Sharpness Counterexample (Unregularized Divergence)**: without subtracting the small-`t`
Weyl asymptotic, `t ↦ t⁻¹ * ((t⁻¹ + 1) * Real.exp (-t))` is not integrable on `(0, 1]`. -/
theorem not_integrableOn_inv_mul_weylPoleHeat_Ioc :
    ¬ MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ t⁻¹ * ((t⁻¹ + 1) * Real.exp (-t))) (Set.Ioc 0 1) := by
  intro hint
  have hdom : IntegrableOn (fun t : ℝ ↦ t⁻¹) (Ioc 0 1) := by
    have hinv_c : ContinuousOn (fun t : ℝ ↦ t⁻¹) (Ioc 0 1) :=
      continuousOn_inv₀.mono fun _ (ht : _ ∈ Ioc (0 : ℝ) 1) ↦ ht.1.ne'
    refine (hint.const_mul (Real.exp 1)).mono' (hinv_c.aestronglyMeasurable measurableSet_Ioc)
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ?_)
    have ht0 : 0 < t := ht.1
    rw [Real.norm_of_nonneg (inv_nonneg.mpr ht0.le)]
    have hexp : 1 ≤ Real.exp 1 * Real.exp (-t) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]
      linarith [ht.2]
    have h1 : 1 ≤ (t⁻¹ + 1) * (Real.exp 1 * Real.exp (-t)) := by nlinarith [inv_nonneg.mpr ht0.le]
    calc t⁻¹
      _ = t⁻¹ * 1 := (mul_one t⁻¹).symm
      _ ≤ t⁻¹ * ((t⁻¹ + 1) * (Real.exp 1 * Real.exp (-t))) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr ht0.le)
      _ = Real.exp 1 * (t⁻¹ * ((t⁻¹ + 1) * Real.exp (-t))) := by ring
  have hnot : ¬ IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume 0 1 := by
    rw [intervalIntegrable_inv_iff, uIcc_of_le zero_le_one]
    simp
  exact hnot ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hdom)

/-- **Sharpness Counterexample (Constant-Term Subtraction Necessity)**: for `shiftedWeylPoleHeat`,
subtracting only `t⁻¹` while omitting `c_0 = 1` leaves a non-integrable remainder on `(0, 1]`. -/
theorem not_integrableOn_inv_mul_shiftedWeylPoleHeat_sub_pole_Ioc :
    ¬ MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ t⁻¹ * ((t⁻¹ + 2) * Real.exp (-t) - t⁻¹)) (Set.Ioc 0 1) := by
  intro hint
  have hexp_real : IntegrableOn (fun t : ℝ ↦ t⁻¹ * Real.exp (-t)) (Ioc 0 1) := by
    refine (hint.sub integrableOn_weylPoleHeat_Ioc).congr_fun (fun t _ ↦ ?_) measurableSet_Ioc
    simp only [Pi.sub_apply, weylPoleHeat_apply]
    ring
  have hexp_c : IntegrableOn (fun t : ℝ ↦ t⁻¹ • (Real.exp (-t) : ℂ)) (Ioc 0 1) := by
    refine hexp_real.ofReal.congr_fun (fun t _ ↦ ?_) measurableSet_Ioc
    change ((t⁻¹ * Real.exp (-t) : ℝ) : ℂ) = t⁻¹ • (Real.exp (-t) : ℂ)
    rw [Complex.real_smul, Complex.ofReal_mul]
  exact MeasureTheory.not_integrableOn_inv_smul_exp_neg_Ioc hexp_c

end WeylPoleWitnessesAndSharpness

end AlgebraicGeometry.Arakelov
