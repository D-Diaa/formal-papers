/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PseudodifferentialHyperbolic.KatoMajdaMollifier
public import PaperLib.Analysis.Sobolev.BesselPotential.ShiftEmbedding

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Distribution.SchwartzSpace.Convolution
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Sobolev.BesselPotential.Schwartz
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Lp
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic

/-!
# One-Dimensional Fractional Sobolev Fourier Estimates

This module establishes Fourier-analytic estimates on `L²`-based Bessel potential spaces
`H^s(E, ℂ)` and `H^s(ℝ, ℂ)` under standard Lean axioms:

## Main definitions
* `PaperLib.Analysis.Sobolev.besselMulSubOneCLM`: negative-order continuous bilinear Sobolev
  multiplication operator `H^r(ℝ, ℂ) →L[ℂ] H^{r - 1}(ℝ, ℂ) →L[ℂ] H^{r - 1}(ℝ, ℂ)` for
  `1 / 2 < r ≤ 1`.

## Main results
* `PaperLib.Analysis.Sobolev.norm_sub_kmMollCLM_le` and
  `PaperLib.Analysis.Sobolev.norm_sub_kmMollCLM_inclusion_le`: shifted `H^r` quantitative
  approximation rate for `TauCeti.kmMollCLM`, `‖u - J_ε u‖_{H^r} ≤ ε ^ θ * ‖u‖_{H^{r + θ}}`.
* `PaperLib.Analysis.Sobolev.norm_besselMulSubOneCLM_le`,
  `PaperLib.Analysis.Sobolev.norm_besselMulSubOneCLM_apply_le`,
  `PaperLib.Analysis.Sobolev.besselMulSubOneCLM_inclusion`, and
  `PaperLib.Analysis.Sobolev.exists_norm_besselMul_sub_one_le`: negative-order bilinear Sobolev
  multiplication bounds on `H^r(ℝ, ℂ) × H^{r - 1}(ℝ, ℂ) → H^{r - 1}(ℝ, ℂ)` (`1 / 2 < r ≤ 1`)
  and compatibility with `TauCeti.besselMul` on `H^{r'}(ℝ, ℂ)` (`r ≤ r'`).
* `PaperLib.Analysis.Sobolev.besselPotentialShiftₗᵢ_toBesselPotentialSpaceCLM`,
  `PaperLib.Analysis.Sobolev.inclusion_besselPotentialShiftₗᵢ_toLp`, and
  `PaperLib.Analysis.Sobolev.fourier_inclusion_besselLineDerivCLM_besselPotentialShiftₗᵢ_ae_eq`:
  Schwartz, `L²`-inclusion, and Fourier-derivative identities for `besselPotentialShiftₗᵢ`.
* `PaperLib.Analysis.Sobolev.exists_norm_bessel_commutator_deriv_le`: `H^r` commutator estimate for
  `0 ≤ r ≤ 1`, `3 / 2 < s`, and `r + 1 ≤ s`.
* `PaperLib.Analysis.Sobolev.exists_norm_bessel_hs_commutator_le`: `H^s` commutator estimate for
  `3 / 2 < s`.

## References

* R. Danchin, *J. Differential Equations* 192 (2003), 429–444.
* T. Kato and G. Ponce, *Comm. Pure Appl. Math.* 41 (1988), 891–907.
* F. Linares and G. Ponce, *Introduction to Nonlinear Dispersive Equations*, 2nd ed., Springer,
  New York, 2015.
* H. Triebel, *Theory of Function Spaces II*, Birkhäuser, Basel, 1992.
-/

public section

noncomputable section

open MeasureTheory Filter Real FourierTransform BesselPotentialSpace
open scoped ENNReal NNReal SchwartzMap BesselPotentialSpace LineDeriv Topology

namespace PaperLib.Analysis.Sobolev

/-! ### Private `L²`, `C₀`-multiplication, bracket, and density helpers -/

private lemma lp_norm_le_mul_of_ae_le {E : Type*} [MeasureSpace E]
    {f g : Lp ℂ 2 (volume : Measure E)} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᵐ ξ ∂(volume : Measure E), ‖(f : E → ℂ) ξ‖ ≤ C * ‖(g : E → ℂ) ξ‖) :
    ‖f‖ ≤ C * ‖g‖ := by
  have h1 : eLpNorm (f : E → ℂ) 2 volume ≤ ENNReal.ofReal C * eLpNorm (g : E → ℂ) 2 volume := by
    calc eLpNorm (f : E → ℂ) 2 volume
        ≤ eLpNorm (fun ξ ↦ C • (g : E → ℂ) ξ) 2 volume :=
          eLpNorm_mono_ae (Lp.aestronglyMeasurable f) (h.mono fun ξ hξ ↦ by
            simpa [norm_smul, Real.norm_of_nonneg hC] using hξ)
      _ = ‖C‖ₑ * eLpNorm (g : E → ℂ) 2 volume := eLpNorm_const_smul C (g : E → ℂ) 2 volume
      _ = ENNReal.ofReal C * eLpNorm (g : E → ℂ) 2 volume := by
          rw [Real.eNorm_eq_ofReal hC]
  rw [Lp.norm_def, Lp.norm_def]
  have h2 := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp g).eLpNorm_ne_top) h1
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] at h2

private lemma continuous_toLp_bessel (r : ℝ) :
    Continuous (fun u : H^{r}(ℝ, ℂ) ↦ u.toLp) := by
  have h : (fun u : H^{r}(ℝ, ℂ) ↦ u.toLp) = ⇑(toLpₗᵢ ℝ ℂ r 2) :=
    funext fun u ↦ (toLpₗᵢ_apply u).symm
  rw [h]
  exact (toLpₗᵢ ℝ ℂ r 2).continuous

private lemma ofReal_norm_eq_eNorm {E : Type*} [SeminormedAddCommGroup E] (x : E) :
    ENNReal.ofReal ‖x‖ = ‖x‖ₑ := by
  rw [← Real.eNorm_eq_ofReal (norm_nonneg x), eNorm_norm]

private lemma continuous_bracket_rpow (t : ℝ) :
    Continuous (fun ζ : ℝ ↦ (1 + ζ ^ 2) ^ (t / 2)) :=
  (continuous_const.add (continuous_id.pow 2)).rpow_const fun ζ ↦
    Or.inl (by positivity : (0 : ℝ) < 1 + ζ ^ 2).ne'

private lemma memLp_c0MulL2 (a : ZeroAtInftyContinuousMap ℝ ℂ)
    (h : Lp ℂ 2 (volume : Measure ℝ)) :
    MemLp (fun x ↦ a x * (h : ℝ → ℂ) x) 2 volume :=
  (Lp.memLp h).of_le_mul (a.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable h))
    (.of_forall fun x ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        (ZeroAtInftyContinuousMap.norm_coe_le_norm a x) (norm_nonneg _))

private def c0MulL2 (a : ZeroAtInftyContinuousMap ℝ ℂ)
    (h : Lp ℂ 2 (volume : Measure ℝ)) : Lp ℂ 2 (volume : Measure ℝ) :=
  (memLp_c0MulL2 a h).toLp

private lemma coeFn_c0MulL2 (a : ZeroAtInftyContinuousMap ℝ ℂ)
    (h : Lp ℂ 2 (volume : Measure ℝ)) :
    ((c0MulL2 a h : Lp ℂ 2 volume) : ℝ → ℂ) =ᵐ[volume] fun x ↦ a x * (h : ℝ → ℂ) x :=
  (memLp_c0MulL2 a h).coeFn_toLp

private lemma continuous_c0MulL2_right (a : ZeroAtInftyContinuousMap ℝ ℂ) :
    Continuous (fun h : Lp ℂ 2 (volume : Measure ℝ) ↦ c0MulL2 a h) := by
  refine (LipschitzWith.of_dist_le_mul (K := ⟨‖a‖, norm_nonneg a⟩) fun h₁ h₂ ↦ ?_).continuous
  rw [dist_eq_norm, dist_eq_norm]
  refine lp_norm_le_mul_of_ae_le (norm_nonneg a) ?_
  filter_upwards [Lp.coeFn_sub (c0MulL2 a h₁) (c0MulL2 a h₂),
    coeFn_c0MulL2 a h₁, coeFn_c0MulL2 a h₂, Lp.coeFn_sub h₁ h₂] with x hsub h1 h2 hh
  rw [hsub, Pi.sub_apply, h1, h2, ← mul_sub, norm_mul, hh, Pi.sub_apply]
  exact mul_le_mul_of_nonneg_right (ZeroAtInftyContinuousMap.norm_coe_le_norm a x) (norm_nonneg _)

private lemma continuous_c0MulL2_left (h : Lp ℂ 2 (volume : Measure ℝ)) :
    Continuous (fun a : ZeroAtInftyContinuousMap ℝ ℂ ↦ c0MulL2 a h) := by
  refine (LipschitzWith.of_dist_le_mul (K := ⟨‖h‖, norm_nonneg h⟩) fun a₁ a₂ ↦ ?_).continuous
  rw [dist_eq_norm, dist_eq_norm, mul_comm]
  refine lp_norm_le_mul_of_ae_le (norm_nonneg (a₁ - a₂)) ?_
  filter_upwards [Lp.coeFn_sub (c0MulL2 a₁ h) (c0MulL2 a₂ h),
    coeFn_c0MulL2 a₁ h, coeFn_c0MulL2 a₂ h] with x hsub h1 h2
  rw [hsub, Pi.sub_apply, h1, h2, ← sub_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right
    (ZeroAtInftyContinuousMap.norm_coe_le_norm (a₁ - a₂) x) (norm_nonneg _)

private lemma abs_le_bracket_half (x : ℝ) : |x| ≤ (1 + x ^ 2) ^ (1 / 2 : ℝ) := by
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith)

private lemma rpow_add_le_add_rpow {a b θ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) : (a + b) ^ θ ≤ a ^ θ + b ^ θ := by
  by_cases hab : a + b = 0
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    subst ha0; subst hb0
    rcases eq_or_lt_of_le hθ0 with rfl | hθpos
    · norm_num
    · simp [Real.zero_rpow hθpos.ne']
  have hab_pos : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hab)
  have hle (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ a + b) : x / (a + b) ≤ (x / (a + b)) ^ θ := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge'
      (div_nonneg hx0 hab_pos.le) ((div_le_one hab_pos).mpr hx1) hθ0 hθ1
  have hsum : 1 ≤ (a / (a + b)) ^ θ + (b / (a + b)) ^ θ := by
    have h1 : a / (a + b) + b / (a + b) = 1 := by rw [← add_div, div_self hab_pos.ne']
    linarith [hle a ha (by linarith), hle b hb (by linarith)]
  have hmul := mul_le_mul_of_nonneg_right hsum (Real.rpow_nonneg hab_pos.le θ)
  rwa [one_mul, add_mul, Real.div_rpow ha hab_pos.le, Real.div_rpow hb hab_pos.le,
    div_mul_cancel₀ _ (Real.rpow_pos_of_pos hab_pos θ).ne',
    div_mul_cancel₀ _ (Real.rpow_pos_of_pos hab_pos θ).ne'] at hmul

private lemma sqrt_one_add_sq_add_le (x y : ℝ) :
    (1 + (x + y) ^ 2) ^ (1 / 2 : ℝ) ≤
      (1 + x ^ 2) ^ (1 / 2 : ℝ) + (1 + y ^ 2) ^ (1 / 2 : ℝ) := by
  simp only [← Real.sqrt_eq_rpow]
  have hx : |x| ≤ √(1 + x ^ 2) := by simpa [Real.sqrt_eq_rpow] using abs_le_bracket_half x
  have hy : |y| ≤ √(1 + y ^ 2) := by simpa [Real.sqrt_eq_rpow] using abs_le_bracket_half y
  have hxy : x * y ≤ √(1 + x ^ 2) * √(1 + y ^ 2) := (le_abs_self (x * y)).trans <| by
    rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) (Real.sqrt_nonneg _)
  have hsq : (√(1 + (x + y) ^ 2)) ^ 2 ≤ (√(1 + x ^ 2) + √(1 + y ^ 2)) ^ 2 := by
    rw [Real.sq_sqrt (by positivity), add_sq (√(1 + x ^ 2)), Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)]; nlinarith
  nlinarith [Real.sqrt_nonneg (1 + (x + y) ^ 2), Real.sqrt_nonneg (1 + x ^ 2),
    Real.sqrt_nonneg (1 + y ^ 2)]

private lemma bracket_rpow_add_le {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (x y : ℝ) :
    (1 + (x + y) ^ 2) ^ (θ / 2) ≤ (1 + x ^ 2) ^ (θ / 2) + (1 + y ^ 2) ^ (θ / 2) := by
  have hrew (z : ℝ) : (1 + z ^ 2) ^ (θ / 2) = ((1 + z ^ 2) ^ (1 / 2 : ℝ)) ^ θ := by
    rw [← Real.rpow_mul (by positivity)]; congr 1; ring
  rw [hrew (x + y), hrew x, hrew y]
  exact (Real.rpow_le_rpow (by positivity) (sqrt_one_add_sq_add_le x y) hθ0).trans
    (rpow_add_le_add_rpow (by positivity) (by positivity) hθ0 hθ1)

private lemma continuous_ofReal_bracket_mul_fourier (t : ℝ) (φ : 𝓢(ℝ, ℂ)) :
    Continuous (fun ζ : ℝ ↦ ENNReal.ofReal ((1 + ζ ^ 2) ^ (t / 2) * ‖𝓕 φ ζ‖)) :=
  ENNReal.continuous_ofReal.comp ((continuous_bracket_rpow t).mul (𝓕 φ).continuous.norm)

private lemma aemeasurable_ofReal_bracket_mul_fourier (t : ℝ) (φ : 𝓢(ℝ, ℂ)) :
    AEMeasurable (fun ζ : ℝ ↦ ENNReal.ofReal ((1 + ζ ^ 2) ^ (t / 2) * ‖𝓕 φ ζ‖)) volume :=
  (continuous_ofReal_bracket_mul_fourier t φ).aemeasurable

private lemma eLpNorm_ofReal_bracket_mul_fourier (t : ℝ) (φ : 𝓢(ℝ, ℂ)) :
    eLpNorm (fun ζ : ℝ ↦ ENNReal.ofReal ((1 + ζ ^ 2) ^ (t / 2) * ‖𝓕 φ ζ‖)) 2 volume =
      eLpNorm (fun ζ : ℝ ↦ (((1 + ‖ζ‖ ^ 2) ^ (t / 2) : ℝ) : ℂ) • 𝓕 φ ζ) 2 volume := by
  refine eLpNorm_congr_eNorm_ae (aemeasurable_ofReal_bracket_mul_fourier t φ).aestronglyMeasurable
    (SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier t φ 2).aestronglyMeasurable
    (.of_forall fun ζ ↦ ?_)
  rw [eNorm_eq_self, ← ofReal_norm_eq_eNorm, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), Real.norm_eq_abs, sq_abs]

private lemma eLpNorm_ofReal_bracket_mul_fourier_one_le (s α : ℝ) (φ : 𝓢(ℝ, ℂ)) :
    eLpNorm (fun ζ : ℝ ↦ ENNReal.ofReal ((1 + ζ ^ 2) ^ (α / 2) * ‖𝓕 φ ζ‖)) 1 volume ≤
      eLpNorm (fun ζ : ℝ ↦ (1 + ‖ζ‖ ^ 2) ^ (-(s - α) / 2)) 2 volume *
      eLpNorm (fun ζ : ℝ ↦ (((1 + ‖ζ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) • 𝓕 φ ζ) 2 volume := by
  have hcs :=
    TauCeti.eLpNorm_one_le_eLpNorm_rpow_neg_one_add_norm_sq_mul_eLpNorm_one_add_norm_sq_rpow_smul
      (volume : Measure ℝ) (s - α) (fun ζ : ℝ ↦ (1 + ζ ^ 2) ^ (α / 2) * ‖𝓕 φ ζ‖)
  have hmeas_α : AEStronglyMeasurable (fun ζ : ℝ ↦ (1 + ζ ^ 2) ^ (α / 2) * ‖𝓕 φ ζ‖) volume :=
    ((continuous_bracket_rpow α).mul (𝓕 φ).continuous.norm).aestronglyMeasurable
  have hL : eLpNorm (fun ζ : ℝ ↦ ENNReal.ofReal ((1 + ζ ^ 2) ^ (α / 2) * ‖𝓕 φ ζ‖)) 1 volume =
      eLpNorm (fun ζ : ℝ ↦ (1 + ζ ^ 2) ^ (α / 2) * ‖𝓕 φ ζ‖) 1 volume := by
    refine eLpNorm_congr_eNorm_ae (aemeasurable_ofReal_bracket_mul_fourier α φ).aestronglyMeasurable
      hmeas_α (.of_forall fun ζ ↦ ?_)
    rw [eNorm_eq_self, Real.eNorm_eq_ofReal (mul_nonneg (by positivity) (norm_nonneg _))]
  have hmeas_lhs : AEStronglyMeasurable (fun ζ : ℝ ↦ (1 + ‖ζ‖ ^ 2) ^ ((s - α) / 2) •
        ((1 + ζ ^ 2) ^ (α / 2) * ‖𝓕 φ ζ‖)) volume := by
    have hcont : Continuous (fun ζ : ℝ ↦ (1 + ‖ζ‖ ^ 2) ^ ((s - α) / 2)) := by
      simpa only [Real.norm_eq_abs, sq_abs] using continuous_bracket_rpow (s - α)
    exact (hcont.mul ((continuous_bracket_rpow α).mul (𝓕 φ).continuous.norm)).aestronglyMeasurable
  have hR : eLpNorm (fun ζ : ℝ ↦ (1 + ‖ζ‖ ^ 2) ^ ((s - α) / 2) •
        ((1 + ζ ^ 2) ^ (α / 2) * ‖𝓕 φ ζ‖)) 2 volume =
      eLpNorm (fun ζ : ℝ ↦ (((1 + ‖ζ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) • 𝓕 φ ζ) 2 volume := by
    refine eLpNorm_congr_eNorm_ae hmeas_lhs
      (SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier s φ 2).aestronglyMeasurable
      (.of_forall fun ζ ↦ ?_)
    rw [← ofReal_norm_eq_eNorm, ← ofReal_norm_eq_eNorm]
    simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs, norm_mul, Complex.norm_real,
      abs_of_nonneg (by positivity : 0 ≤ (1 + ζ ^ 2) ^ (s / 2)),
      abs_of_nonneg (by positivity : 0 ≤ (1 + ζ ^ 2) ^ ((s - α) / 2)),
      abs_of_nonneg (by positivity : 0 ≤ (1 + ζ ^ 2) ^ (α / 2)), abs_norm]
    rw [← mul_assoc, ← Real.rpow_add (by positivity : (0 : ℝ) < 1 + ζ ^ 2),
      show (s - α) / 2 + α / 2 = s / 2 by ring]
  rwa [hL, ← hR]

private lemma eLpNorm_const_mul_two_ennreal (c : ℝ≥0∞) {f : ℝ → ℝ≥0∞} (hf : AEMeasurable f volume) :
    eLpNorm (fun ξ ↦ c * f ξ) 2 volume = c * eLpNorm f 2 volume := by
  rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num),
    eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num),
    eLpNorm'_eq_lintegral_eNorm, eLpNorm'_eq_lintegral_eNorm]
  · simp only [eNorm_eq_self, ENNReal.toReal_ofNat,
      funext fun ξ ↦ ENNReal.mul_rpow_of_nonneg c (f ξ) (by norm_num : (0 : ℝ) ≤ 2)]
    rw [lintegral_const_mul'' _ (hf.pow_const 2), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one]
  · exact hf.aestronglyMeasurable
  · exact (hf.const_mul c).aestronglyMeasurable

private lemma lintegral_sub_eq_lconvolution (f g : ℝ → ℝ≥0∞) (ξ : ℝ) :
    ∫⁻ η, f (ξ - η) * g η = (f ⋆ₗ[volume] g) ξ := by
  rw [MeasureTheory.lconvolution_def]
  exact (lintegral_congr fun η ↦ by simp [neg_sub]).trans
    (MeasureTheory.lintegral_sub_left_eq_self (fun t ↦ f t * g (-t + ξ)) (μ := volume) ξ)

private lemma eLpNorm_mul_le_of_inv_add_inv_eq {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hpqr : p⁻¹ + q⁻¹ = r⁻¹) {f g : ℝ → ℝ≥0∞} (hf : AEMeasurable f volume)
    (hg : AEMeasurable g volume) :
    eLpNorm (fun x ↦ f x * g x) (ENNReal.ofReal r) volume ≤
      eLpNorm f (ENNReal.ofReal p) volume * eLpNorm g (ENNReal.ofReal q) volume := by
  have hconj : Real.HolderConjugate (p / r) (q / r) := Real.holderConjugate_iff.mpr
    ⟨(one_lt_div hr).mpr ((inv_lt_inv₀ hp hr).mp (by linarith [inv_pos.mpr hq])), by
      rw [inv_div, inv_div]; calc r / p + r / q = r * (p⁻¹ + q⁻¹) := by ring
        _ = 1 := by rw [hpqr, mul_inv_cancel₀ hr.ne']⟩
  rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top,
    eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top,
    eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top,
    eLpNorm'_eq_lintegral_eNorm, eLpNorm'_eq_lintegral_eNorm, eLpNorm'_eq_lintegral_eNorm,
    ENNReal.toReal_ofReal hr.le, ENNReal.toReal_ofReal hp.le, ENNReal.toReal_ofReal hq.le]
  · simp only [eNorm_eq_self]
    have hstep : ∫⁻ x, (f x * g x) ^ r ≤
        (∫⁻ x, (f x ^ r) ^ (p / r)) ^ (1 / (p / r)) *
        (∫⁻ x, (g x ^ r) ^ (q / r)) ^ (1 / (q / r)) := by
      simp only [funext fun x ↦ ENNReal.mul_rpow_of_nonneg (f x) (g x) hr.le]
      exact ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj (hf.pow_const r) (hg.pow_const r)
    refine (ENNReal.rpow_le_rpow hstep (by positivity : 0 ≤ 1 / r)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    congr 1 <;> [rw [← ENNReal.rpow_mul, show 1 / (p / r) * (1 / r) = 1 / p by field_simp];
        rw [← ENNReal.rpow_mul, show 1 / (q / r) * (1 / r) = 1 / q by field_simp]] <;>
      · congr 1; refine lintegral_congr fun x ↦ ?_
        rw [← ENNReal.rpow_mul]; congr 1; field_simp
  · exact hg.aestronglyMeasurable
  · exact hf.aestronglyMeasurable
  · exact (hf.mul hg).aestronglyMeasurable

private lemma le_of_dense_schwartz₂ {r : ℝ} {L R : H^{r}(ℝ, ℂ) → H^{r}(ℝ, ℂ) → ℝ}
    (hL_right : ∀ u, Continuous (L u)) (hR_right : ∀ u, Continuous (R u))
    (hL_left : ∀ v, Continuous (fun u ↦ L u v)) (hR_left : ∀ v, Continuous (fun u ↦ R u v))
    (hS : ∀ φ ψ : 𝓢(ℝ, ℂ),
      L (SchwartzMap.toBesselPotentialSpaceCLM r 2 φ)
          (SchwartzMap.toBesselPotentialSpaceCLM r 2 ψ) ≤
        R (SchwartzMap.toBesselPotentialSpaceCLM r 2 φ)
          (SchwartzMap.toBesselPotentialSpaceCLM r 2 ψ))
    (u v : H^{r}(ℝ, ℂ)) : L u v ≤ R u v := by
  have hdense : DenseRange (SchwartzMap.toBesselPotentialSpaceCLM (E := ℝ) (F := ℂ) r 2) :=
    SchwartzMap.denseRange_toBesselPotentialSpaceCLM r ENNReal.ofNat_ne_top
  have hfixed_u : ∀ φ : 𝓢(ℝ, ℂ),
      L (SchwartzMap.toBesselPotentialSpaceCLM r 2 φ) v ≤
        R (SchwartzMap.toBesselPotentialSpaceCLM r 2 φ) v := by
    intro φ
    have hcl : IsClosed {w : H^{r}(ℝ, ℂ) |
        L (SchwartzMap.toBesselPotentialSpaceCLM r 2 φ) w ≤
          R (SchwartzMap.toBesselPotentialSpaceCLM r 2 φ) w} :=
      isClosed_le (hL_right _) (hR_right _)
    exact (hcl.closure_subset_iff.mpr (Set.range_subset_iff.mpr fun ψ ↦ hS φ ψ))
      (by rw [hdense.closure_eq]; trivial)
  have hcl : IsClosed {w : H^{r}(ℝ, ℂ) | L w v ≤ R w v} :=
    isClosed_le (hL_left v) (hR_left v)
  exact (hcl.closure_subset_iff.mpr (Set.range_subset_iff.mpr hfixed_u))
    (by rw [hdense.closure_eq]; trivial)

/-! ### 1. Shifted `H^r` Mollifier Approximation Rate -/

/-- **Shifted `H^r` mollifier approximation rate**: for `0 ≤ θ`, `ε ≥ 0`, and
`u ∈ H^{r + θ}(E, ℂ)`, `‖u - J_ε u‖_{H^r} ≤ ε ^ θ * ‖u‖_{H^{r + θ}}`. -/
theorem norm_sub_kmMollCLM_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {r θ ε : ℝ} (hθ0 : 0 ≤ θ) (hε : 0 ≤ ε) (u : H^{r + θ}(E, ℂ)) :
    ‖BesselPotentialSpace.inclusion (by linarith : r ≤ r + θ) u -
        TauCeti.kmMollCLM r ε
          (BesselPotentialSpace.inclusion (by linarith : r ≤ r + θ) u)‖ ≤
      ε ^ θ * ‖u‖ := by
  have hrrθ : r ≤ r + θ := by linarith
  rw [← norm_fourier_toLp_eq, ← norm_fourier_toLp_eq u, toLp_sub,
    show 𝓕 ((BesselPotentialSpace.inclusion hrrθ u).toLp -
        (TauCeti.kmMollCLM r ε (BesselPotentialSpace.inclusion hrrθ u)).toLp) =
      𝓕 (BesselPotentialSpace.inclusion hrrθ u).toLp -
        𝓕 (TauCeti.kmMollCLM r ε (BesselPotentialSpace.inclusion hrrθ u)).toLp from
      (Lp.fourierTransformₗᵢ E ℂ).map_sub _ _]
  refine lp_norm_le_mul_of_ae_le (Real.rpow_nonneg hε θ) ?_
  filter_upwards [Lp.coeFn_sub (𝓕 (BesselPotentialSpace.inclusion hrrθ u).toLp)
      (𝓕 (TauCeti.kmMollCLM r ε (BesselPotentialSpace.inclusion hrrθ u)).toLp),
    TauCeti.fourier_toLp_kmMollCLM_ae_eq r ε (BesselPotentialSpace.inclusion hrrθ u),
    TauCeti.fourier_inclusion_toLp_ae_eq hrrθ u] with ξ hsub hm hinc
  rw [hsub, Pi.sub_apply, hm, hinc]
  have hrew :
      (((1 + ‖ξ‖ ^ 2) ^ ((r - (r + θ)) / 2) : ℝ) : ℂ) *
          ((𝓕 u.toLp : Lp ℂ 2 volume) : E → ℂ) ξ -
        TauCeti.kmMollSymbol ε ξ *
          ((((1 + ‖ξ‖ ^ 2) ^ ((r - (r + θ)) / 2) : ℝ) : ℂ) *
            ((𝓕 u.toLp : Lp ℂ 2 volume) : E → ℂ) ξ) =
      ((1 - TauCeti.kmMollSymbol ε ξ) *
          (((1 + ‖ξ‖ ^ 2) ^ ((r - (r + θ)) / 2) : ℝ) : ℂ)) *
        ((𝓕 u.toLp : Lp ℂ 2 volume) : E → ℂ) ξ := by ring
  rw [hrew, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  by_cases hball : ‖ε • ξ‖ ≤ 1
  · have h1 : TauCeti.kmBump E (ε • ξ) = 1 :=
      (TauCeti.kmBump E).one_of_mem_closedBall
        (by simpa [Metric.mem_closedBall, dist_zero_right] using hball)
    rw [TauCeti.kmMollSymbol_apply, h1, Complex.ofReal_one, sub_self, norm_zero, zero_mul]
    exact Real.rpow_nonneg hε θ
  · push Not at hball
    have hεξ : 1 < ε * ‖ξ‖ := by simpa [norm_smul, Real.norm_of_nonneg hε] using hball
    have hdiff : ‖(1 : ℂ) - TauCeti.kmMollSymbol ε ξ‖ ≤ 1 := by
      rw [TauCeti.kmMollSymbol_apply, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (TauCeti.kmBump E).le_one)]
      linarith [(TauCeti.kmBump E).nonneg (x := ε • ξ)]
    have hbr : (1 + ‖ξ‖ ^ 2) ^ ((r - (r + θ)) / 2) ≤ ε ^ θ := by
      have hεpos : 0 < ε := lt_of_le_of_ne hε fun h0 ↦ by simp [← h0] at hεξ; linarith
      have hinv : ε⁻¹ ≤ ‖ξ‖ := (inv_le_iff_one_le_mul₀' hεpos).mpr hεξ.le
      have hsq : ε⁻¹ ^ 2 ≤ 1 + ‖ξ‖ ^ 2 := by nlinarith [inv_nonneg.mpr hε]
      have hpow : (ε ^ θ)⁻¹ ≤ (1 + ‖ξ‖ ^ 2) ^ (θ / 2) := by
        conv_lhs =>
          rw [← Real.inv_rpow hε, ← show (2 : ℝ) * (θ / 2) = θ by ring,
            Real.rpow_mul (inv_nonneg.mpr hε), Real.rpow_two]
        exact Real.rpow_le_rpow (sq_nonneg _) hsq (div_nonneg hθ0 zero_le_two)
      rw [show (r - (r + θ)) / 2 = -(θ / 2) by ring, Real.rpow_neg (by positivity)]
      exact (inv_le_comm₀ (Real.rpow_pos_of_pos (by positivity) _)
        (Real.rpow_pos_of_pos hεpos _)).mpr hpow
    calc ‖(1 : ℂ) - TauCeti.kmMollSymbol ε ξ‖ * (1 + ‖ξ‖ ^ 2) ^ ((r - (r + θ)) / 2)
        ≤ 1 * (1 + ‖ξ‖ ^ 2) ^ ((r - (r + θ)) / 2) :=
          mul_le_mul_of_nonneg_right hdiff (by positivity)
      _ ≤ ε ^ θ := (one_mul _).trans_le hbr

/-- **Shifted `H^r` mollifier approximation rate via Sobolev inclusion**: for `r ≤ r'`, `0 ≤ θ`
with `r + θ ≤ r'`, `ε ≥ 0`, and `u ∈ H^{r'}(E, ℂ)`,
`‖u - J_ε u‖_{H^r} ≤ ε ^ θ * ‖u‖_{H^{r + θ}}`. -/
theorem norm_sub_kmMollCLM_inclusion_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {r r' θ ε : ℝ} (hr : r ≤ r') (hθ0 : 0 ≤ θ) (hθr : r + θ ≤ r') (hε : 0 ≤ ε)
    (u : H^{r'}(E, ℂ)) :
    ‖BesselPotentialSpace.inclusion hr u -
        TauCeti.kmMollCLM r ε (BesselPotentialSpace.inclusion hr u)‖ ≤
      ε ^ θ * ‖BesselPotentialSpace.inclusion hθr u‖ := by
  have hinc : BesselPotentialSpace.inclusion hr u =
      BesselPotentialSpace.inclusion (by linarith : r ≤ r + θ)
        (BesselPotentialSpace.inclusion hθr u) := by simp [BesselPotentialSpace.inclusion_inclusion]
  rw [hinc]
  exact norm_sub_kmMollCLM_le hθ0 hε (BesselPotentialSpace.inclusion hθr u)

/-! ### 2. Negative-Order Sobolev Multiplication `H^r · H^{r-1} → H^{r-1}` -/

private lemma eLpNorm_weight_rpow_eq {r α q : ℝ} (hq : 0 < q) (hαq : α * q = 2 * r) :
    eLpNorm (fun ξ : ℝ ↦ ENNReal.ofReal ((1 + ξ ^ 2) ^ (-α / 2))) (ENNReal.ofReal q) volume =
      (∫⁻ ξ : ℝ, ENNReal.ofReal ((1 + ξ ^ 2) ^ (-r))) ^ (1 / q) := by
  rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top,
    eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hq.le]
  · simp only [eNorm_eq_self]
    congr 1; refine lintegral_congr fun ξ ↦ ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hq.le, ← Real.rpow_mul (by positivity)]
    congr 2; linarith
  · exact (ENNReal.continuous_ofReal.comp (continuous_bracket_rpow (-α))).aestronglyMeasurable

private lemma lintegral_bracket_neg_r_ne_top {r : ℝ} (hr : 1 / 2 < r) :
    (∫⁻ ξ : ℝ, ENNReal.ofReal ((1 + ξ ^ 2) ^ (-r))) ≠ ∞ := by
  have hmem : MemLp (fun ξ : ℝ ↦ (1 + ‖ξ‖ ^ 2) ^ (-r / 2)) 2 (volume : Measure ℝ) :=
    TauCeti.memLp_rpow_neg_one_add_norm_sq volume (by rw [Module.finrank_self]; push_cast; linarith)
  have hne : eLpNorm (fun ξ : ℝ ↦ (1 + ‖ξ‖ ^ 2) ^ (-r / 2)) 2 volume ≠ ∞ := hmem.eLpNorm_ne_top
  rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num), eLpNorm'_eq_lintegral_eNorm,
    ENNReal.toReal_ofNat] at hne
  · have hsq : ∫⁻ ξ : ℝ, ‖(1 + ‖ξ‖ ^ 2) ^ (-r / 2)‖ₑ ^ (2 : ℝ) ≠ ∞ :=
      fun htop ↦ hne (by rw [htop]; simp)
    refine ne_of_eq_of_ne ?_ hsq
    refine lintegral_congr fun ξ ↦ ?_
    rw [Real.eNorm_eq_ofReal (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_mul (by positivity)]
    simp only [Real.norm_eq_abs, sq_abs]; congr 2; ring
  · exact hmem.aestronglyMeasurable

private lemma eLpNorm_schwartz_pairing_neg_le {r : ℝ} (hr_lo : 1 / 2 < r) (hr_hi : r ≤ 1)
    (φ ψ : 𝓢(ℝ, ℂ)) :
    ‖SchwartzMap.toBesselPotentialSpaceCLM (r - 1) 2
        (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) φ ψ)‖ ≤
      (2 * ((∫⁻ ξ : ℝ, ENNReal.ofReal ((1 + ξ ^ 2) ^ (-r))) ^ (1 / 2 : ℝ)).toReal) *
        ‖SchwartzMap.toBesselPotentialSpaceCLM r 2 φ‖ *
        ‖SchwartzMap.toBesselPotentialSpaceCLM (r - 1) 2 ψ‖ := by
  set σ : ℝ := 1 - r
  have hσ0 : 0 ≤ σ := by linarith
  have hσ1 : σ ≤ 1 := by linarith
  set r₁ : ℝ := r - σ
  have hr₁_pos : 0 < r₁ := by simp [r₁, σ]; linarith
  set Ir : ℝ≥0∞ := ∫⁻ ξ : ℝ, ENNReal.ofReal ((1 + ξ ^ 2) ^ (-r))
  have hIr_half_ne : Ir ^ (1 / 2 : ℝ) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (lintegral_bracket_neg_r_ne_top hr_lo)
  set a : ℝ → ℝ≥0∞ := fun ζ ↦ ENNReal.ofReal ((1 + ζ ^ 2) ^ (r / 2) * ‖𝓕 φ ζ‖)
  set b : ℝ → ℝ≥0∞ := fun η ↦ ENNReal.ofReal ((1 + η ^ 2) ^ (-σ / 2) * ‖𝓕 ψ η‖)
  have ha_meas : AEMeasurable a volume := aemeasurable_ofReal_bracket_mul_fourier r φ
  have hb_meas : AEMeasurable b volume := aemeasurable_ofReal_bracket_mul_fourier (-σ) ψ
  have ha_eq : eLpNorm a 2 volume =
      eLpNorm (fun ζ : ℝ ↦ (((1 + ‖ζ‖ ^ 2) ^ (r / 2) : ℝ) : ℂ) • 𝓕 φ ζ) 2 volume :=
    eLpNorm_ofReal_bracket_mul_fourier r φ
  have hb_eq : eLpNorm b 2 volume =
      eLpNorm (fun η : ℝ ↦ (((1 + ‖η‖ ^ 2) ^ ((r - 1) / 2) : ℝ) : ℂ) • 𝓕 ψ η) 2 volume := by
    have hneg : -σ = r - 1 := by simp [σ]
    simpa [b, hneg] using eLpNorm_ofReal_bracket_mul_fourier (r - 1) ψ
  have ha_ne : eLpNorm a 2 volume ≠ ∞ := by
    rw [ha_eq]; exact (SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier r φ 2).eLpNorm_ne_top
  have hb_ne : eLpNorm b 2 volume ≠ ∞ := by
    rw [hb_eq]
    exact (SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier (r - 1) ψ 2).eLpNorm_ne_top
  set w_r : ℝ → ℝ≥0∞ := fun ζ ↦ ENNReal.ofReal ((1 + ζ ^ 2) ^ (-r / 2))
  set w_σ : ℝ → ℝ≥0∞ := fun ξ ↦ ENNReal.ofReal ((1 + ξ ^ 2) ^ (-σ / 2))
  set w_r₁ : ℝ → ℝ≥0∞ := fun ζ ↦ ENNReal.ofReal ((1 + ζ ^ 2) ^ (-r₁ / 2))
  set f₁ : ℝ → ℝ≥0∞ := fun ζ ↦ w_r ζ * a ζ
  set f₂ : ℝ → ℝ≥0∞ := fun ζ ↦ w_r₁ ζ * a ζ
  set H₁ : ℝ → ℝ≥0∞ := f₁ ⋆ₗ[volume] b
  set H₂ : ℝ → ℝ≥0∞ := fun ξ ↦ w_σ ξ * (f₂ ⋆ₗ[volume] b) ξ
  have hw_m (t : ℝ) : AEMeasurable (fun ξ : ℝ ↦ ENNReal.ofReal ((1 + ξ ^ 2) ^ (t / 2))) volume :=
    (ENNReal.continuous_ofReal.comp (continuous_bracket_rpow t)).aemeasurable
  have hf₁_meas : AEMeasurable f₁ volume := (hw_m (-r)).mul ha_meas
  have hf₂_meas : AEMeasurable f₂ volume := (hw_m (-r₁)).mul ha_meas
  have hH₁_bd :
      eLpNorm H₁ 2 volume ≤ Ir ^ (1 / 2 : ℝ) * eLpNorm a 2 volume * eLpNorm b 2 volume := by
    have hyoung : eLpNorm H₁ 2 volume ≤ eLpNorm f₁ 1 volume * eLpNorm b 2 volume :=
      MeasureTheory.eLpNorm_lconvolution_le (p := 1) (q := 2) (r := 2) le_rfl (by norm_num)
        (by norm_num) hf₁_meas hb_meas
    have hhold : eLpNorm f₁ 1 volume ≤ eLpNorm w_r 2 volume * eLpNorm a 2 volume := by
      simpa [f₁] using eLpNorm_mul_le_of_inv_add_inv_eq (p := 2) (q := 2) (r := 1)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hw_m (-r)) ha_meas
    have hwr_eq : eLpNorm w_r 2 volume = Ir ^ (1 / 2 : ℝ) := by
      simpa [w_r, Ir] using
        eLpNorm_weight_rpow_eq (r := r) (α := r) (q := 2) (by norm_num) (by ring)
    rw [hwr_eq] at hhold
    exact hyoung.trans (by gcongr)
  have hH₂_bd :
      eLpNorm H₂ 2 volume ≤ Ir ^ (1 / 2 : ℝ) * eLpNorm a 2 volume * eLpNorm b 2 volume := by
    rcases eq_or_lt_of_le hσ0 with hσ_zero | hσ_pos
    · have hH₂_eq : H₂ = H₁ := by
        ext ξ
        simp only [H₂, H₁, w_σ, f₂, f₁, w_r₁, w_r, r₁, ← hσ_zero, sub_zero, neg_zero, zero_div,
          Real.rpow_zero, ENNReal.ofReal_one, one_mul]
      rw [hH₂_eq]; exact hH₁_bd
    · set q₁ : ℝ := 2 * r / σ
      set q₂ : ℝ := 2 * r / r₁
      set p₂ : ℝ := 2 * r / (3 * r - 1)
      have hq₁_pos : 0 < q₁ := div_pos (by linarith) hσ_pos
      have hq₂_pos : 0 < q₂ := div_pos (by linarith) hr₁_pos
      have hp₂_pos : 0 < p₂ := div_pos (by linarith) (by linarith)
      have h1_le_p₂ : (1 : ℝ) ≤ p₂ := (one_le_div (by linarith)).mpr (by linarith)
      have hinv1 : q₁⁻¹ + q₂⁻¹ = (2 : ℝ)⁻¹ := by simp only [q₁, q₂, r₁, σ]; field_simp; ring
      have hinv2 : q₂⁻¹ + (2 : ℝ)⁻¹ = p₂⁻¹ := by simp only [q₂, p₂, r₁, σ]; field_simp; ring
      have hhold1 : eLpNorm H₂ 2 volume ≤
          eLpNorm w_σ (ENNReal.ofReal q₁) volume *
          eLpNorm (f₂ ⋆ₗ[volume] b) (ENNReal.ofReal q₂) volume := by
        simpa [H₂] using eLpNorm_mul_le_of_inv_add_inv_eq hq₁_pos hq₂_pos two_pos
          hinv1 (hw_m (-σ)) (MeasureTheory.aemeasurable_lconvolution hf₂_meas hb_meas)
      have hyoung : eLpNorm (f₂ ⋆ₗ[volume] b) (ENNReal.ofReal q₂) volume ≤
          eLpNorm f₂ (ENNReal.ofReal p₂) volume * eLpNorm b 2 volume := by
        have hp₂_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p₂ := by
          rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h1_le_p₂
        have hpqr : (ENNReal.ofReal p₂)⁻¹ + (2 : ℝ≥0∞)⁻¹ = 1 + (ENNReal.ofReal q₂)⁻¹ := by
          rw [← ENNReal.ofReal_inv_of_pos hp₂_pos, ← ENNReal.ofReal_inv_of_pos hq₂_pos,
            show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (2 : ℝ)⁻¹ by
              rw [ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat],
            ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add zero_le_one (by positivity)]
          congr 1; simp only [p₂, q₂, r₁, σ]; field_simp; ring
        exact MeasureTheory.eLpNorm_lconvolution_le hp₂_ge1 (by norm_num) hpqr hf₂_meas hb_meas
      have hhold2 : eLpNorm f₂ (ENNReal.ofReal p₂) volume ≤
          eLpNorm w_r₁ (ENNReal.ofReal q₂) volume * eLpNorm a 2 volume := by
        simpa [f₂] using eLpNorm_mul_le_of_inv_add_inv_eq hq₂_pos two_pos hp₂_pos
          hinv2 (hw_m (-r₁)) ha_meas
      have hwσ_eq : eLpNorm w_σ (ENNReal.ofReal q₁) volume = Ir ^ (1 / q₁) :=
        eLpNorm_weight_rpow_eq hq₁_pos (by simp [q₁]; field_simp)
      have hwr₁_eq : eLpNorm w_r₁ (ENNReal.ofReal q₂) volume = Ir ^ (1 / q₂) :=
        eLpNorm_weight_rpow_eq hq₂_pos (by simp [q₂]; field_simp)
      have hprod_Ir : Ir ^ (1 / q₁) * Ir ^ (1 / q₂) = Ir ^ (1 / 2 : ℝ) := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity)]
        congr 1; simp only [one_div]; exact hinv1
      calc eLpNorm H₂ 2 volume
          ≤ eLpNorm w_σ (ENNReal.ofReal q₁) volume *
              ((eLpNorm w_r₁ (ENNReal.ofReal q₂) volume * eLpNorm a 2 volume) *
                eLpNorm b 2 volume) :=
            hhold1.trans (mul_le_mul_of_nonneg_left
              (hyoung.trans (mul_le_mul_of_nonneg_right hhold2 zero_le)) zero_le)
        _ = (Ir ^ (1 / q₁) * Ir ^ (1 / q₂)) * eLpNorm a 2 volume * eLpNorm b 2 volume := by
            rw [hwσ_eq, hwr₁_eq]; ring
        _ = Ir ^ (1 / 2 : ℝ) * eLpNorm a 2 volume * eLpNorm b 2 volume := by rw [hprod_Ir]
  have hpt : ∀ ξ : ℝ,
      ‖(((1 + ‖ξ‖ ^ 2) ^ ((r - 1) / 2) : ℝ) : ℂ) •
        𝓕 (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) φ ψ) ξ‖ₑ ≤
      H₁ ξ + H₂ ξ := by
    intro ξ
    have hpair_comm : SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) φ ψ =
        SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) ψ φ := by
      ext x; simp [SchwartzMap.pairing_apply_apply, mul_comm]
    rw [hpair_comm, SchwartzMap.fourier_pairing_apply, ← ofReal_norm_eq_eNorm, norm_smul,
      Complex.norm_real, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs, sq_abs,
      show (r - 1) / 2 = -σ / 2 by simp [σ],
      ENNReal.ofReal_mul (by positivity), ofReal_norm_eq_eNorm]
    calc ENNReal.ofReal ((1 + ξ ^ 2) ^ (-σ / 2)) * ‖∫ η, 𝓕 ψ η * 𝓕 φ (ξ - η)‖ₑ
        ≤ ENNReal.ofReal ((1 + ξ ^ 2) ^ (-σ / 2)) * ∫⁻ η, ‖𝓕 ψ η * 𝓕 φ (ξ - η)‖ₑ := by
          gcongr; exact eNorm_integral_le_lintegral_eNorm _
      _ = ∫⁻ η, ENNReal.ofReal ((1 + ξ ^ 2) ^ (-σ / 2)) * ‖𝓕 ψ η * 𝓕 φ (ξ - η)‖ₑ :=
          (lintegral_const_mul _ (by fun_prop)).symm
      _ ≤ ∫⁻ η, (f₁ (ξ - η) * b η + w_σ ξ * (f₂ (ξ - η) * b η)) := by
          refine lintegral_mono fun η ↦ ?_
          rw [← ofReal_norm_eq_eNorm, norm_mul, ← ENNReal.ofReal_mul (by positivity)]
          have hpeetre : (1 + η ^ 2) ^ (σ / 2) ≤
              (1 + ξ ^ 2) ^ (σ / 2) + (1 + (ξ - η) ^ 2) ^ (σ / 2) := by
            have h := bracket_rpow_add_le hσ0 hσ1 ξ (η - ξ)
            simpa [show ξ + (η - ξ) = η by ring, show (η - ξ) ^ 2 = (ξ - η) ^ 2 by ring] using h
          have hscale : (1 + ξ ^ 2) ^ (-σ / 2) * (‖𝓕 ψ η‖ * ‖𝓕 φ (ξ - η)‖) ≤
              (1 + (ξ - η) ^ 2) ^ (-r / 2) * ((1 + (ξ - η) ^ 2) ^ (r / 2) * ‖𝓕 φ (ξ - η)‖) *
                ((1 + η ^ 2) ^ (-σ / 2) * ‖𝓕 ψ η‖) +
              (1 + ξ ^ 2) ^ (-σ / 2) *
                ((1 + (ξ - η) ^ 2) ^ (-r₁ / 2) * ((1 + (ξ - η) ^ 2) ^ (r / 2) * ‖𝓕 φ (ξ - η)‖) *
                  ((1 + η ^ 2) ^ (-σ / 2) * ‖𝓕 ψ η‖)) := by
            have h1 : (1 + (ξ - η) ^ 2) ^ (-r / 2) * (1 + (ξ - η) ^ 2) ^ (r / 2) = 1 := by
              rw [← Real.rpow_add (by positivity), show -r / 2 + r / 2 = 0 by ring, Real.rpow_zero]
            have h2 : (1 + (ξ - η) ^ 2) ^ (-r₁ / 2) * (1 + (ξ - η) ^ 2) ^ (r / 2) =
                (1 + (ξ - η) ^ 2) ^ (σ / 2) := by
              rw [← Real.rpow_add (by positivity)]; congr 1; simp [r₁]; ring
            have h3 : (1 + ξ ^ 2) ^ (-σ / 2) * (1 + ξ ^ 2) ^ (σ / 2) = 1 := by
              rw [← Real.rpow_add (by positivity), show -σ / 2 + σ / 2 = 0 by ring, Real.rpow_zero]
            have h4 : (1 + η ^ 2) ^ (σ / 2) * (1 + η ^ 2) ^ (-σ / 2) = 1 := by
              rw [← Real.rpow_add (by positivity), show σ / 2 + -σ / 2 = 0 by ring, Real.rpow_zero]
            have hmul := mul_le_mul_of_nonneg_left hpeetre (by positivity : 0 ≤
              (1 + ξ ^ 2) ^ (-σ / 2) * ((1 + η ^ 2) ^ (-σ / 2) * ‖𝓕 ψ η‖ * ‖𝓕 φ (ξ - η)‖))
            have hlhs : (1 + ξ ^ 2) ^ (-σ / 2) * ((1 + η ^ 2) ^ (-σ / 2) * ‖𝓕 ψ η‖ *
                ‖𝓕 φ (ξ - η)‖) * (1 + η ^ 2) ^ (σ / 2) =
                (1 + ξ ^ 2) ^ (-σ / 2) * (‖𝓕 ψ η‖ * ‖𝓕 φ (ξ - η)‖) := by
              linear_combination (1 + ξ ^ 2) ^ (-σ / 2) * (‖𝓕 ψ η‖ * ‖𝓕 φ (ξ - η)‖) * h4
            have hrhs : (1 + ξ ^ 2) ^ (-σ / 2) * ((1 + η ^ 2) ^ (-σ / 2) * ‖𝓕 ψ η‖ *
                ‖𝓕 φ (ξ - η)‖) * ((1 + ξ ^ 2) ^ (σ / 2) + (1 + (ξ - η) ^ 2) ^ (σ / 2)) =
                (1 + (ξ - η) ^ 2) ^ (-r / 2) * ((1 + (ξ - η) ^ 2) ^ (r / 2) * ‖𝓕 φ (ξ - η)‖) *
                  ((1 + η ^ 2) ^ (-σ / 2) * ‖𝓕 ψ η‖) +
                (1 + ξ ^ 2) ^ (-σ / 2) * ((1 + (ξ - η) ^ 2) ^ (-r₁ / 2) *
                  ((1 + (ξ - η) ^ 2) ^ (r / 2) * ‖𝓕 φ (ξ - η)‖) *
                  ((1 + η ^ 2) ^ (-σ / 2) * ‖𝓕 ψ η‖)) := by
              linear_combination
                ‖𝓕 φ (ξ - η)‖ * ((1 + η ^ 2) ^ (-σ / 2) * ‖𝓕 ψ η‖) * (h3 - h1) -
                (1 + ξ ^ 2) ^ (-σ / 2) * ‖𝓕 φ (ξ - η)‖ * ((1 + η ^ 2) ^ (-σ / 2) * ‖𝓕 ψ η‖) * h2
            linarith
          refine (ENNReal.ofReal_le_ofReal hscale).trans_eq ?_
          simp only [f₁, f₂, w_r, w_σ, w_r₁, a, b]
          rw [ENNReal.ofReal_add (by positivity) (by positivity)]
          repeat rw [ENNReal.ofReal_mul (by positivity)]
      _ = (∫⁻ η, f₁ (ξ - η) * b η) + w_σ ξ * (∫⁻ η, f₂ (ξ - η) * b η) := by
          have hm1 : AEMeasurable (fun η : ℝ ↦ f₁ (ξ - η) * b η) volume :=
            (((ENNReal.continuous_ofReal.comp (continuous_bracket_rpow (-r))).measurable.mul
              (continuous_ofReal_bracket_mul_fourier r φ).measurable).comp
              (measurable_const.sub measurable_id)).aemeasurable.mul hb_meas
          rw [lintegral_add_left' hm1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ = H₁ ξ + H₂ ξ := by simp only [H₁, H₂, lintegral_sub_eq_lconvolution]
  have hmain : eLpNorm (fun ξ : ℝ ↦ (((1 + ‖ξ‖ ^ 2) ^ ((r - 1) / 2) : ℝ) : ℂ) •
        𝓕 (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) φ ψ) ξ) 2 volume ≤
      (2 * Ir ^ (1 / 2 : ℝ)) * eLpNorm a 2 volume * eLpNorm b 2 volume := by
    calc eLpNorm (fun ξ : ℝ ↦ (((1 + ‖ξ‖ ^ 2) ^ ((r - 1) / 2) : ℝ) : ℂ) •
            𝓕 (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) φ ψ) ξ) 2 volume
        ≤ eLpNorm (H₁ + H₂) 2 volume :=
          eLpNorm_mono_eNorm (SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier (r - 1)
            (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) φ ψ) 2).aestronglyMeasurable
            fun ξ ↦ by simpa [Pi.add_apply, eNorm_eq_self] using hpt ξ
      _ ≤ eLpNorm H₁ 2 volume + eLpNorm H₂ 2 volume := eLpNorm_add_le (by norm_num)
      _ ≤ (2 * Ir ^ (1 / 2 : ℝ)) * eLpNorm a 2 volume * eLpNorm b 2 volume :=
          (add_le_add hH₁_bd hH₂_bd).trans_eq (by ring)
  rw [SchwartzMap.norm_toBesselPotentialSpaceCLM, SchwartzMap.norm_toBesselPotentialSpaceCLM,
    SchwartzMap.norm_toBesselPotentialSpaceCLM, ← ha_eq, ← hb_eq]
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (by norm_num) hIr_half_ne) ha_ne) hb_ne) hmain
  rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hreal

private def schwartzMulPairingLM (r : ℝ) (φ : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) →ₗ[ℂ] H^{r - 1}(ℝ, ℂ) where
  toFun ψ := SchwartzMap.toBesselPotentialSpaceCLM (r - 1) 2
    (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) φ ψ)
  map_add' ψ₁ ψ₂ := by
    rw [← map_add]; congr 1; ext x; simp [SchwartzMap.pairing_apply_apply]
  map_smul' c ψ := by
    simp only [RingHom.id_apply]; rw [← map_smul]; congr 1; ext x
    simp [SchwartzMap.pairing_apply_apply]

private def besselMulSubOneRightCLM (r : ℝ) (φ : 𝓢(ℝ, ℂ)) :
    H^{r - 1}(ℝ, ℂ) →L[ℂ] H^{r - 1}(ℝ, ℂ) :=
  (schwartzMulPairingLM r φ).extendOfNorm
    (SchwartzMap.toBesselPotentialSpaceCLM (E := ℝ) (F := ℂ) (r - 1) 2).toLinearMap

private lemma besselMulSubOneRightCLM_toBesselPotentialSpaceCLM {r : ℝ} (hr_lo : 1 / 2 < r)
    (hr_hi : r ≤ 1) (φ ψ : 𝓢(ℝ, ℂ)) :
    besselMulSubOneRightCLM r φ (SchwartzMap.toBesselPotentialSpaceCLM (r - 1) 2 ψ) =
      SchwartzMap.toBesselPotentialSpaceCLM (r - 1) 2
        (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) φ ψ) :=
  LinearMap.extendOfNorm_eq
    (SchwartzMap.denseRange_toBesselPotentialSpaceCLM (p := 2) (r - 1) ENNReal.ofNat_ne_top)
    ⟨_, fun ψ' ↦ eLpNorm_schwartz_pairing_neg_le hr_lo hr_hi φ ψ'⟩ ψ

private lemma norm_besselMulSubOneRightCLM_le {r : ℝ} (hr_lo : 1 / 2 < r) (hr_hi : r ≤ 1)
    (φ : 𝓢(ℝ, ℂ)) :
    ‖besselMulSubOneRightCLM r φ‖ ≤
      (2 * ((∫⁻ ξ : ℝ, ENNReal.ofReal ((1 + ξ ^ 2) ^ (-r))) ^ (1 / 2 : ℝ)).toReal) *
        ‖SchwartzMap.toBesselPotentialSpaceCLM r 2 φ‖ :=
  LinearMap.opNorm_extendOfNorm_le
    (SchwartzMap.denseRange_toBesselPotentialSpaceCLM (p := 2) (r - 1) ENNReal.ofNat_ne_top)
    (by positivity) (fun ψ ↦ eLpNorm_schwartz_pairing_neg_le hr_lo hr_hi φ ψ)

private def besselMulSubOneLeftLM {r : ℝ} (hr_lo : 1 / 2 < r) (hr_hi : r ≤ 1) :
    𝓢(ℝ, ℂ) →ₗ[ℂ] (H^{r - 1}(ℝ, ℂ) →L[ℂ] H^{r - 1}(ℝ, ℂ)) where
  toFun := besselMulSubOneRightCLM r
  map_add' φ₁ φ₂ := BesselPotentialSpace.continuousLinearMap_ext (p := 2) ENNReal.ofNat_ne_top
    fun ψ ↦ by
      simp only [add_apply,
        besselMulSubOneRightCLM_toBesselPotentialSpaceCLM hr_lo hr_hi, ← map_add]
      congr 1; ext x; simp [SchwartzMap.pairing_apply_apply]
  map_smul' c φ := BesselPotentialSpace.continuousLinearMap_ext (p := 2) ENNReal.ofNat_ne_top
    fun ψ ↦ by
      simp only [RingHom.id_apply, smul_apply,
        besselMulSubOneRightCLM_toBesselPotentialSpaceCLM hr_lo hr_hi, ← map_smul]
      congr 1; ext x; simp [SchwartzMap.pairing_apply_apply]

/-- **Negative-order Sobolev multiplication operator**: for `1 / 2 < r ≤ 1`, pointwise
multiplication on Schwartz functions extends uniquely to a continuous bilinear map
`H^r(ℝ, ℂ) →L[ℂ] H^{r - 1}(ℝ, ℂ) →L[ℂ] H^{r - 1}(ℝ, ℂ)`. -/
def besselMulSubOneCLM {r : ℝ} (hr_lo : 1 / 2 < r) (hr_hi : r ≤ 1) :
    H^{r}(ℝ, ℂ) →L[ℂ] H^{r - 1}(ℝ, ℂ) →L[ℂ] H^{r - 1}(ℝ, ℂ) :=
  (besselMulSubOneLeftLM hr_lo hr_hi).extendOfNorm
    (SchwartzMap.toBesselPotentialSpaceCLM (E := ℝ) (F := ℂ) r 2).toLinearMap

/-- On Schwartz functions, `besselMulSubOneCLM` agrees with pointwise multiplication. -/
@[simp]
theorem besselMulSubOneCLM_toBesselPotentialSpaceCLM {r : ℝ} (hr_lo : 1 / 2 < r)
    (hr_hi : r ≤ 1) (φ ψ : 𝓢(ℝ, ℂ)) :
    besselMulSubOneCLM hr_lo hr_hi (SchwartzMap.toBesselPotentialSpaceCLM r 2 φ)
        (SchwartzMap.toBesselPotentialSpaceCLM (r - 1) 2 ψ) =
      SchwartzMap.toBesselPotentialSpaceCLM (r - 1) 2
        (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) φ ψ) := by
  have h1 : besselMulSubOneCLM hr_lo hr_hi (SchwartzMap.toBesselPotentialSpaceCLM r 2 φ) =
      besselMulSubOneRightCLM r φ :=
    LinearMap.extendOfNorm_eq
      (SchwartzMap.denseRange_toBesselPotentialSpaceCLM (p := 2) r ENNReal.ofNat_ne_top)
      ⟨_, fun φ' ↦ norm_besselMulSubOneRightCLM_le hr_lo hr_hi φ'⟩ φ
  rw [h1]
  exact besselMulSubOneRightCLM_toBesselPotentialSpaceCLM hr_lo hr_hi φ ψ

/-- Operator-norm bound for `besselMulSubOneCLM`. -/
theorem norm_besselMulSubOneCLM_le {r : ℝ} (hr_lo : 1 / 2 < r) (hr_hi : r ≤ 1) :
    ‖besselMulSubOneCLM hr_lo hr_hi‖ ≤
      2 * ((∫⁻ ξ : ℝ, ENNReal.ofReal ((1 + ξ ^ 2) ^ (-r))) ^ (1 / 2 : ℝ)).toReal :=
  LinearMap.opNorm_extendOfNorm_le
    (SchwartzMap.denseRange_toBesselPotentialSpaceCLM (p := 2) r ENNReal.ofNat_ne_top)
    (by positivity) (fun φ ↦ norm_besselMulSubOneRightCLM_le hr_lo hr_hi φ)

/-- Bilinear norm bound for `besselMulSubOneCLM` on `H^r(ℝ, ℂ) × H^{r - 1}(ℝ, ℂ)`. -/
theorem norm_besselMulSubOneCLM_apply_le {r : ℝ} (hr_lo : 1 / 2 < r) (hr_hi : r ≤ 1)
    (g : H^{r}(ℝ, ℂ)) (v : H^{r - 1}(ℝ, ℂ)) :
    ‖besselMulSubOneCLM hr_lo hr_hi g v‖ ≤
      (2 * ((∫⁻ ξ : ℝ, ENNReal.ofReal ((1 + ξ ^ 2) ^ (-r))) ^ (1 / 2 : ℝ)).toReal) *
        ‖g‖ * ‖v‖ := by
  calc ‖besselMulSubOneCLM hr_lo hr_hi g v‖
      ≤ ‖besselMulSubOneCLM hr_lo hr_hi g‖ * ‖v‖ :=
        (besselMulSubOneCLM hr_lo hr_hi g).le_opNorm v
    _ ≤ (‖besselMulSubOneCLM hr_lo hr_hi‖ * ‖g‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right ((besselMulSubOneCLM hr_lo hr_hi).le_opNorm g) (norm_nonneg v)
    _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (norm_besselMulSubOneCLM_le hr_lo hr_hi) (norm_nonneg g))
          (norm_nonneg v)

/-- Compatibility of `besselMulSubOneCLM` with `TauCeti.besselMul` on `H^{r'}(ℝ, ℂ)` (`r ≤ r'`). -/
theorem besselMulSubOneCLM_inclusion {r r' : ℝ} (hr_lo : 1 / 2 < r) (hr_hi : r ≤ 1)
    (hrr' : r ≤ r') (g v : H^{r'}(ℝ, ℂ)) :
    besselMulSubOneCLM hr_lo hr_hi (BesselPotentialSpace.inclusion hrr' g)
        (BesselPotentialSpace.inclusion (by linarith : r - 1 ≤ r') v) =
      BesselPotentialSpace.inclusion (by linarith : r - 1 ≤ r')
        (TauCeti.besselMul (by rw [Module.finrank_self]; push_cast; linarith) g v) := by
  have hr'gt : Module.finrank ℝ ℝ < 2 * r' := by rw [Module.finrank_self]; push_cast; linarith
  have h1 : ∀ ψ : 𝓢(ℝ, ℂ), ∀ g' : H^{r'}(ℝ, ℂ),
      besselMulSubOneCLM hr_lo hr_hi (BesselPotentialSpace.inclusion hrr' g')
          (BesselPotentialSpace.inclusion (by linarith : r - 1 ≤ r')
            (SchwartzMap.toBesselPotentialSpaceCLM r' 2 ψ)) =
        BesselPotentialSpace.inclusion (by linarith : r - 1 ≤ r')
          (TauCeti.besselMul hr'gt g' (SchwartzMap.toBesselPotentialSpaceCLM r' 2 ψ)) := by
    intro ψ g'
    have hclm :
        ((besselMulSubOneCLM hr_lo hr_hi).flip (BesselPotentialSpace.inclusion
          (by linarith : r - 1 ≤ r') (SchwartzMap.toBesselPotentialSpaceCLM r' 2 ψ))).comp
          (BesselPotentialSpace.inclusion hrr') =
        (BesselPotentialSpace.inclusion (by linarith : r - 1 ≤ r')).comp
          ((TauCeti.besselMul hr'gt).flip (SchwartzMap.toBesselPotentialSpaceCLM r' 2 ψ)) :=
      BesselPotentialSpace.continuousLinearMap_ext (p := 2) ENNReal.ofNat_ne_top fun φ ↦ by
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
          BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM,
          besselMulSubOneCLM_toBesselPotentialSpaceCLM, TauCeti.besselMul_toBesselPotentialSpaceCLM]
    exact congrArg (fun T ↦ T g') hclm
  have hclm2 :
      (besselMulSubOneCLM hr_lo hr_hi (BesselPotentialSpace.inclusion hrr' g)).comp
        (BesselPotentialSpace.inclusion (by linarith : r - 1 ≤ r')) =
      (BesselPotentialSpace.inclusion (by linarith : r - 1 ≤ r')).comp
        (TauCeti.besselMul hr'gt g) :=
    BesselPotentialSpace.continuousLinearMap_ext (p := 2) ENNReal.ofNat_ne_top fun ψ ↦ h1 ψ g
  exact congrArg (fun T ↦ T v) hclm2

/-- **Negative-order Sobolev multiplication bound**
`H^r(ℝ, ℂ) × H^{r - 1}(ℝ, ℂ) → H^{r - 1}(ℝ, ℂ)` for `1 / 2 < r ≤ 1`. -/
theorem exists_norm_besselMul_sub_one_le {r : ℝ} (hr_lo : 1 / 2 < r) (hr_hi : r ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : H^{r}(ℝ, ℂ)) (v : H^{r - 1}(ℝ, ℂ)),
      ‖besselMulSubOneCLM hr_lo hr_hi g v‖ ≤ C * ‖g‖ * ‖v‖ := by
  set C₀ : ℝ := 2 * ((∫⁻ ξ : ℝ, ENNReal.ofReal ((1 + ξ ^ 2) ^ (-r))) ^ (1 / 2 : ℝ)).toReal
  refine ⟨C₀ + 1, by positivity, fun g v ↦ (norm_besselMulSubOneCLM_apply_le hr_lo hr_hi g v).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith : C₀ ≤ C₀ + 1) (norm_nonneg g)) (norm_nonneg v))⟩

/-! ### 3. Bessel-Potential Order-Shift Schwartz, `L²`, and Fourier-Derivative Identities -/

/-- Action of `besselPotentialShiftₗᵢ s r 2` on Schwartz functions. -/
@[simp]
theorem besselPotentialShiftₗᵢ_toBesselPotentialSpaceCLM
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (s r : ℝ) (φ : 𝓢(E, ℂ)) :
    besselPotentialShiftₗᵢ s r 2 (SchwartzMap.toBesselPotentialSpaceCLM s 2 φ) =
      SchwartzMap.toBesselPotentialSpaceCLM (s - r) 2
        (SchwartzMap.fourierMultiplierCLM ℂ
          (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (r / 2) : ℝ) : ℂ)) φ) := by
  apply (toLpₗᵢ E ℂ (s - r) 2).injective
  rw [toLpₗᵢ_apply, toLpₗᵢ_apply, toLp_besselPotentialShiftₗᵢ,
    SchwartzMap.toLp_toBesselPotentialSpaceCLM, SchwartzMap.toLp_toBesselPotentialSpaceCLM]
  apply (Lp.fourierTransformₗᵢ E ℂ).injective
  set S₁ := SchwartzMap.fourierMultiplierCLM ℂ
    (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) φ
  set S₂ := SchwartzMap.fourierMultiplierCLM ℂ
    (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ ((s - r) / 2) : ℝ) : ℂ))
    (SchwartzMap.fourierMultiplierCLM ℂ (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (r / 2) : ℝ) : ℂ)) φ)
  change (𝓕 (S₁.toLp 2 volume) : Lp ℂ 2 volume) = (𝓕 (S₂.toLp 2 volume) : Lp ℂ 2 volume)
  rw [SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq]
  apply Lp.ext
  have h1 : Function.HasTemperateGrowth (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) :=
    by fun_prop
  have h2 : Function.HasTemperateGrowth
      (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ ((s - r) / 2) : ℝ) : ℂ)) := by fun_prop
  have h3 : Function.HasTemperateGrowth (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (r / 2) : ℝ) : ℂ)) :=
    by fun_prop
  filter_upwards [(𝓕 S₁).coeFn_toLp 2 volume, (𝓕 S₂).coeFn_toLp 2 volume] with ξ hx1 hx2
  rw [hx1, hx2]
  simp only [S₁, S₂, SchwartzMap.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq,
    SchwartzMap.smulLeftCLM_apply_apply h1, SchwartzMap.smulLeftCLM_apply_apply h2,
    SchwartzMap.smulLeftCLM_apply_apply h3, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul]
  congr 2
  rw [← Real.rpow_add (by positivity : (0 : ℝ) < 1 + ‖ξ‖ ^ 2)]
  congr 1; ring

/-- `L²` identification for Sobolev inclusions of `besselPotentialShiftₗᵢ`:
`(inclusion h (besselPotentialShiftₗᵢ s r 2 w)).toLp = (inclusion (k + r ≤ s) w).toLp`. -/
theorem inclusion_besselPotentialShiftₗᵢ_toLp
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {k r s : ℝ} (h : k ≤ s - r) (w : H^{s}(E, ℂ)) :
    (BesselPotentialSpace.inclusion h (besselPotentialShiftₗᵢ s r 2 w)).toLp =
      (BesselPotentialSpace.inclusion (by linarith : k + r ≤ s) w).toLp := by
  apply (Lp.fourierTransformₗᵢ E ℂ).injective
  change (𝓕 (BesselPotentialSpace.inclusion h (besselPotentialShiftₗᵢ s r 2 w)).toLp :
      Lp ℂ 2 volume) =
    (𝓕 (BesselPotentialSpace.inclusion (by linarith : k + r ≤ s) w).toLp : Lp ℂ 2 volume)
  apply Lp.ext
  filter_upwards [TauCeti.fourier_inclusion_toLp_ae_eq h (besselPotentialShiftₗᵢ s r 2 w),
    TauCeti.fourier_inclusion_toLp_ae_eq (by linarith : k + r ≤ s) w] with ξ h1 h2
  rw [h1, toLp_besselPotentialShiftₗᵢ, h2]
  congr 3
  ring

/-- Fourier transform of the `L²` representative of
`∂_v (besselPotentialShiftₗᵢ s r 2 w)` for `0 ≤ s` and `r + 1 ≤ s`. -/
theorem fourier_inclusion_besselLineDerivCLM_besselPotentialShiftₗᵢ_ae_eq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {r s : ℝ} (hs0 : 0 ≤ s) (hrs : r + 1 ≤ s)
    (v : E) (w : H^{s}(E, ℂ)) :
    ((𝓕 (BesselPotentialSpace.inclusion (by linarith : 0 ≤ s - r - 1)
        (BesselPotentialSpace.besselLineDerivCLM (s - r) v
          (besselPotentialShiftₗᵢ s r 2 w))).toLp :
        Lp ℂ 2 (volume : Measure E)) : E → ℂ) =ᵐ[volume]
      fun ξ ↦ (2 * Real.pi * Complex.I * (inner ℝ ξ v : ℂ)) *
        (((1 + ‖ξ‖ ^ 2) ^ (r / 2) : ℝ) : ℂ) *
        ((𝓕 (BesselPotentialSpace.inclusion hs0 w).toLp :
          Lp ℂ 2 (volume : Measure E)) : E → ℂ) ξ := by
  have h1 := BesselPotentialSpace.fourier_inclusion_besselLineDerivCLM_ae_eq (s := s - r)
    (by linarith : 1 ≤ s - r) v (besselPotentialShiftₗᵢ s r 2 w)
  have hinc :
      (BesselPotentialSpace.inclusion (by linarith : 0 ≤ s - r - 1)
        (BesselPotentialSpace.besselLineDerivCLM (s - r) v
          (besselPotentialShiftₗᵢ s r 2 w))).toLp =
      (BesselPotentialSpace.inclusion (sub_nonneg.mpr (by linarith : 1 ≤ s - r))
        (BesselPotentialSpace.besselLineDerivCLM (s - r) v
          (besselPotentialShiftₗᵢ s r 2 w))).toLp := rfl
  rw [hinc, inclusion_besselPotentialShiftₗᵢ_toLp (by linarith : 0 ≤ s - r) w] at h1
  filter_upwards [h1, TauCeti.fourier_inclusion_toLp_ae_eq (by linarith : 0 + r ≤ s) w,
    TauCeti.fourier_inclusion_toLp_ae_eq hs0 w] with ξ hξ1 hξr hξ0
  rw [hξ1, hξr, hξ0]
  have hpow : (((1 + ‖ξ‖ ^ 2) ^ (r / 2) : ℝ) : ℂ) *
        (((1 + ‖ξ‖ ^ 2) ^ ((0 - s) / 2) : ℝ) : ℂ) =
      (((1 + ‖ξ‖ ^ 2) ^ ((0 + r - s) / 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add (by positivity : (0 : ℝ) < 1 + ‖ξ‖ ^ 2)]
    congr 2; ring
  rw [← hpow]; ring

/-! ### 4. `H^r` Commutator Estimate (`0 ≤ r ≤ 1`, `3 / 2 < s`, `r + 1 ≤ s`) -/

private lemma exists_mvt_bracket (p ξ η : ℝ) :
    ∃ t : ℝ, |t - η| ≤ |ξ - η| ∧
      (1 + ξ ^ 2) ^ (p / 2) - (1 + η ^ 2) ^ (p / 2) =
        p * t * (1 + t ^ 2) ^ (p / 2 - 1) * (ξ - η) := by
  by_cases hEq : ξ = η
  · exact ⟨η, by simp [hEq], by simp [hEq]⟩
  · let g : ℝ → ℝ := fun t ↦ (1 + t ^ 2) ^ (p / 2)
    let g' : ℝ → ℝ := fun t ↦ p * t * (1 + t ^ 2) ^ (p / 2 - 1)
    have hderiv : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t ↦ by
      have h1 : HasDerivAt (fun u : ℝ ↦ 1 + u ^ 2) (2 * t) t := by
        simpa using (hasDerivAt_pow 2 t).const_add (1 : ℝ)
      convert h1.rpow_const (p := p / 2) (Or.inl (by positivity : (0 : ℝ) < 1 + t ^ 2).ne') using 1
      simp only [g']; ring
    rcases lt_or_gt_of_ne hEq with hlt | hgt
    · obtain ⟨t, ⟨ht1, ht2⟩, hslope⟩ := exists_hasDerivAt_eq_slope g g' hlt
        (fun u _ ↦ (hderiv u).continuousAt.continuousWithinAt) (fun u _ ↦ hderiv u)
      refine ⟨t, ?_, ?_⟩
      · rw [abs_le]; constructor <;> linarith [abs_of_neg (sub_neg.mpr hlt)]
      · have := (eq_div_iff (show η - ξ ≠ 0 by linarith)).mp hslope; linarith
    · obtain ⟨t, ⟨ht1, ht2⟩, hslope⟩ := exists_hasDerivAt_eq_slope g g' hgt
        (fun u _ ↦ (hderiv u).continuousAt.continuousWithinAt) (fun u _ ↦ hderiv u)
      refine ⟨t, ?_, ?_⟩
      · rw [abs_le]; constructor <;> linarith [abs_of_pos (sub_pos.mpr hgt)]
      · exact ((eq_div_iff (show ξ - η ≠ 0 by linarith)).mp hslope).symm

private lemma abs_rpow_bracket_sub_mul_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (ξ η : ℝ) :
    |(1 + ξ ^ 2) ^ (r / 2) - (1 + η ^ 2) ^ (r / 2)| * |η| ≤
      6 * (1 + (ξ - η) ^ 2) ^ (1 / 2 : ℝ) * (1 + η ^ 2) ^ (r / 2) := by
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · simp only [zero_div, Real.rpow_zero, sub_self, abs_zero, zero_mul]; positivity
  have hξη := abs_le_bracket_half (ξ - η)
  have hη := abs_le_bracket_half η
  by_cases hcase : |ξ - η| ≤ |η| / 2
  · obtain ⟨t, ht_dist, hdiff⟩ := exists_mvt_bracket r ξ η
    have ht_lo : |η| / 2 ≤ |t| := by
      have htri : |η| ≤ |t| + |t - η| := by simpa [abs_sub_comm] using abs_add_le t (η - t)
      linarith
    have ht_sq : (1 / 4 : ℝ) * (1 + η ^ 2) ≤ 1 + t ^ 2 := by
      have hsq1 : (|η| / 2) ^ 2 ≤ |t| ^ 2 := pow_le_pow_left₀ (by positivity) ht_lo 2
      rw [div_pow, sq_abs, sq_abs] at hsq1; nlinarith
    have h2r : (2 : ℝ) ^ (1 - r) ≤ 2 := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (by linarith : 1 - r ≤ 1)
    have hpow_t : (1 + t ^ 2) ^ (1 / 2 : ℝ) * (1 + t ^ 2) ^ (r / 2 - 1) =
        (1 + t ^ 2) ^ ((r - 1) / 2) := by rw [← Real.rpow_add (by positivity)]; congr 1; ring
    have h4 : ((1 / 4 : ℝ) * (1 + η ^ 2)) ^ ((r - 1) / 2) =
        (2 : ℝ) ^ (1 - r) * (1 + η ^ 2) ^ ((r - 1) / 2) := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      congr 2; ring
    have hg'_bd : |r * t * (1 + t ^ 2) ^ (r / 2 - 1)| ≤ 2 * (1 + η ^ 2) ^ ((r - 1) / 2) := by
      rw [abs_mul, abs_mul, abs_of_pos hr_pos,
        abs_of_nonneg (by positivity : 0 ≤ (1 + t ^ 2) ^ (r / 2 - 1))]
      have h1 : r * |t| * (1 + t ^ 2) ^ (r / 2 - 1) ≤ (1 + t ^ 2) ^ ((r - 1) / 2) := by
        calc r * |t| * (1 + t ^ 2) ^ (r / 2 - 1)
            ≤ 1 * (1 + t ^ 2) ^ (1 / 2 : ℝ) * (1 + t ^ 2) ^ (r / 2 - 1) := by
              gcongr; exact abs_le_bracket_half t
          _ = (1 + t ^ 2) ^ ((r - 1) / 2) := by rw [one_mul, hpow_t]
      have h2 := (Real.rpow_le_rpow_of_nonpos (by positivity) ht_sq (by linarith :
        (r - 1) / 2 ≤ 0)).trans_eq h4
      exact h1.trans (h2.trans (by gcongr))
    have hη_pow : (1 + η ^ 2) ^ ((r - 1) / 2) * (1 + η ^ 2) ^ (1 / 2 : ℝ) =
        (1 + η ^ 2) ^ (r / 2) := by rw [← Real.rpow_add (by positivity)]; congr 1; ring
    rw [hdiff, abs_mul]
    calc |r * t * (1 + t ^ 2) ^ (r / 2 - 1)| * |ξ - η| * |η|
        ≤ (2 * (1 + η ^ 2) ^ ((r - 1) / 2)) * (1 + (ξ - η) ^ 2) ^ (1 / 2 : ℝ) *
            (1 + η ^ 2) ^ (1 / 2 : ℝ) := by gcongr
      _ = 2 * (1 + (ξ - η) ^ 2) ^ (1 / 2 : ℝ) *
            ((1 + η ^ 2) ^ ((r - 1) / 2) * (1 + η ^ 2) ^ (1 / 2 : ℝ)) := by ring
      _ = 2 * (1 + (ξ - η) ^ 2) ^ (1 / 2 : ℝ) * (1 + η ^ 2) ^ (r / 2) := by rw [hη_pow]
      _ ≤ 6 * (1 + (ξ - η) ^ 2) ^ (1 / 2 : ℝ) * (1 + η ^ 2) ^ (r / 2) := by
          nlinarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 1 + (ξ - η) ^ 2) (1 / 2 : ℝ),
            Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 1 + η ^ 2) (r / 2)]
  · push Not at hcase
    have hη_lt : |η| ≤ 2 * |ξ - η| := by linarith
    have htri : (1 + ξ ^ 2) ^ (r / 2) ≤ (1 + (ξ - η) ^ 2) ^ (r / 2) + (1 + η ^ 2) ^ (r / 2) := by
      simpa using bracket_rpow_add_le hr0 hr1 (ξ - η) η
    have habs : |(1 + ξ ^ 2) ^ (r / 2) - (1 + η ^ 2) ^ (r / 2)| ≤
        (1 + (ξ - η) ^ 2) ^ (r / 2) + (1 + η ^ 2) ^ (r / 2) :=
      abs_le.mpr ⟨by linarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 1 + ξ ^ 2) (r / 2),
          Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 1 + (ξ - η) ^ 2) (r / 2)],
        by linarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 1 + η ^ 2) (r / 2)]⟩
    have hterm1 : (1 + (ξ - η) ^ 2) ^ (r / 2) * |η| ≤
        2 * (1 + (ξ - η) ^ 2) ^ (1 / 2 : ℝ) * (1 + η ^ 2) ^ (r / 2) := by
      by_cases hη0 : η = 0
      · subst hη0; simp only [abs_zero, mul_zero]; positivity
      have hsplit : |η| = |η| ^ (1 - r) * |η| ^ r := by
        rw [← Real.rpow_add (abs_pos.mpr hη0), show (1 - r) + r = 1 by ring, Real.rpow_one]
      have h2r : (2 : ℝ) ^ (1 - r) ≤ 2 := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
          (by linarith : 1 - r ≤ 1)
      have h1 : |η| ^ (1 - r) ≤ 2 * (1 + (ξ - η) ^ 2) ^ ((1 - r) / 2) := by
        calc |η| ^ (1 - r) ≤ (2 * (1 + (ξ - η) ^ 2) ^ (1 / 2 : ℝ)) ^ (1 - r) :=
              Real.rpow_le_rpow (abs_nonneg _) (by linarith) (by linarith)
          _ = (2 : ℝ) ^ (1 - r) * (1 + (ξ - η) ^ 2) ^ ((1 - r) / 2) := by
              rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (by positivity)]
              congr 2; ring
          _ ≤ 2 * (1 + (ξ - η) ^ 2) ^ ((1 - r) / 2) := by gcongr
      have h2 : |η| ^ r ≤ (1 + η ^ 2) ^ (r / 2) := by
        calc |η| ^ r ≤ ((1 + η ^ 2) ^ (1 / 2 : ℝ)) ^ r :=
              Real.rpow_le_rpow (abs_nonneg _) hη hr0
          _ = (1 + η ^ 2) ^ (r / 2) := by rw [← Real.rpow_mul (by positivity)]; congr 1; ring
      have hpow_comb : (1 + (ξ - η) ^ 2) ^ (r / 2) * (1 + (ξ - η) ^ 2) ^ ((1 - r) / 2) =
          (1 + (ξ - η) ^ 2) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add (by positivity)]; congr 1; ring
      calc (1 + (ξ - η) ^ 2) ^ (r / 2) * |η|
          = (1 + (ξ - η) ^ 2) ^ (r / 2) * (|η| ^ (1 - r) * |η| ^ r) := by
              conv_lhs => rw [hsplit]
        _ ≤ (1 + (ξ - η) ^ 2) ^ (r / 2) *
              (2 * (1 + (ξ - η) ^ 2) ^ ((1 - r) / 2) * (1 + η ^ 2) ^ (r / 2)) := by gcongr
        _ = 2 * ((1 + (ξ - η) ^ 2) ^ (r / 2) * (1 + (ξ - η) ^ 2) ^ ((1 - r) / 2)) *
              (1 + η ^ 2) ^ (r / 2) := by ring
        _ = 2 * (1 + (ξ - η) ^ 2) ^ (1 / 2 : ℝ) * (1 + η ^ 2) ^ (r / 2) := by rw [hpow_comb]
    have hterm2 : (1 + η ^ 2) ^ (r / 2) * |η| ≤
        2 * (1 + (ξ - η) ^ 2) ^ (1 / 2 : ℝ) * (1 + η ^ 2) ^ (r / 2) := by
      calc (1 + η ^ 2) ^ (r / 2) * |η|
          ≤ (1 + η ^ 2) ^ (r / 2) * (2 * (1 + (ξ - η) ^ 2) ^ (1 / 2 : ℝ)) := by gcongr; linarith
        _ = 2 * (1 + (ξ - η) ^ 2) ^ (1 / 2 : ℝ) * (1 + η ^ 2) ^ (r / 2) := by ring
    calc |(1 + ξ ^ 2) ^ (r / 2) - (1 + η ^ 2) ^ (r / 2)| * |η|
        ≤ ((1 + (ξ - η) ^ 2) ^ (r / 2) + (1 + η ^ 2) ^ (r / 2)) * |η| := by gcongr
      _ = (1 + (ξ - η) ^ 2) ^ (r / 2) * |η| + (1 + η ^ 2) ^ (r / 2) * |η| := add_mul _ _ _
      _ ≤ 4 * (1 + (ξ - η) ^ 2) ^ (1 / 2 : ℝ) * (1 + η ^ 2) ^ (r / 2) := by linarith
      _ ≤ 6 * (1 + (ξ - η) ^ 2) ^ (1 / 2 : ℝ) * (1 + η ^ 2) ^ (r / 2) := by
          nlinarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 1 + (ξ - η) ^ 2) (1 / 2 : ℝ),
            Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 1 + η ^ 2) (r / 2)]

private lemma integrable_fourier_mul_fourier_sub (φ ψ : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    Integrable (fun η : ℝ ↦ 𝓕 ψ η * 𝓕 φ (ξ - η)) volume :=
  ((𝓕 ψ).integrable.bdd_mul
    ((𝓕 φ).continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    (.of_forall fun η ↦ ZeroAtInftyContinuousMap.norm_coe_le_norm
      (SchwartzMap.toZeroAtInftyCLM ℂ ℝ ℂ (𝓕 φ)) (ξ - η))).congr (.of_forall fun _ ↦ mul_comm _ _)

private lemma pairing_mul_comm (φ ψ : 𝓢(ℝ, ℂ)) :
    SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) φ ψ =
      SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) ψ φ := by
  ext x; simp [SchwartzMap.pairing_apply_apply, mul_comm]

private lemma norm_commutator_schwartz_le {r s : ℝ} (hr_lo : 0 ≤ r) (hr_hi : r ≤ 1)
    (hs : 3 / 2 < s) (hrs : r + 1 ≤ s) (φ ψ : 𝓢(ℝ, ℂ)) :
    let b : H^{s}(ℝ, ℂ) := SchwartzMap.toBesselPotentialSpaceCLM s 2 φ
    let w : H^{s}(ℝ, ℂ) := SchwartzMap.toBesselPotentialSpaceCLM s 2 ψ
    ‖(BesselPotentialSpace.inclusion (by linarith : r ≤ s - 1)
          (TauCeti.besselMul (by rw [Module.finrank_self]; push_cast; linarith)
            (BesselPotentialSpace.inclusion (sub_le_self s zero_le_one) b)
            (BesselPotentialSpace.besselLineDerivCLM s (1 : ℝ) w))).toLp -
        c0MulL2
          (BesselPotentialSpace.toZeroAtInftyCLM
            (by rw [Module.finrank_self]; push_cast; linarith) b)
          (BesselPotentialSpace.inclusion (by linarith : 0 ≤ s - r - 1)
            (BesselPotentialSpace.besselLineDerivCLM (s - r) (1 : ℝ)
              (besselPotentialShiftₗᵢ s r 2 w))).toLp‖ ≤
      (12 * Real.pi *
        (eLpNorm (fun ζ : ℝ ↦ (1 + ‖ζ‖ ^ 2) ^ (-(s - 1) / 2)) 2 volume).toReal) *
        ‖b‖ * ‖BesselPotentialSpace.inclusion (by linarith : r ≤ s) w‖ := by
  intro b w
  set Λrψ : 𝓢(ℝ, ℂ) := SchwartzMap.fourierMultiplierCLM ℂ
    (fun ξ : ℝ ↦ (((1 + ‖ξ‖ ^ 2) ^ (r / 2) : ℝ) : ℂ)) ψ
  set T₁ : Lp ℂ 2 (volume : Measure ℝ) :=
    (BesselPotentialSpace.inclusion (by linarith : r ≤ s - 1)
      (TauCeti.besselMul (by rw [Module.finrank_self]; push_cast; linarith)
        (BesselPotentialSpace.inclusion (sub_le_self s zero_le_one) b)
        (BesselPotentialSpace.besselLineDerivCLM s (1 : ℝ) w))).toLp
  set T₂ : Lp ℂ 2 (volume : Measure ℝ) :=
    c0MulL2 (BesselPotentialSpace.toZeroAtInftyCLM
      (by rw [Module.finrank_self]; push_cast; linarith) b)
      (BesselPotentialSpace.inclusion (by linarith : 0 ≤ s - r - 1)
        (BesselPotentialSpace.besselLineDerivCLM (s - r) (1 : ℝ)
          (besselPotentialShiftₗᵢ s r 2 w))).toLp
  have hT₁_eq : T₁ = (SchwartzMap.fourierMultiplierCLM ℂ
      (fun ξ : ℝ ↦ (((1 + ‖ξ‖ ^ 2) ^ (r / 2) : ℝ) : ℂ))
      (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) φ (∂_{(1 : ℝ)} ψ))).toLp 2 := by
    simp only [T₁, b, w, BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM,
      BesselPotentialSpace.besselLineDerivCLM_toBesselPotentialSpaceCLM,
      TauCeti.besselMul_toBesselPotentialSpaceCLM, SchwartzMap.toLp_toBesselPotentialSpaceCLM]
  have hT₂_eq : T₂ = (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) φ
      (∂_{(1 : ℝ)} Λrψ)).toLp 2 := by
    apply Lp.ext
    have harg : (BesselPotentialSpace.inclusion (by linarith : 0 ≤ s - r - 1)
        (BesselPotentialSpace.besselLineDerivCLM (s - r) (1 : ℝ)
          (besselPotentialShiftₗᵢ s r 2 w))).toLp = (∂_{(1 : ℝ)} Λrψ).toLp 2 := by
      simp only [w, besselPotentialShiftₗᵢ_toBesselPotentialSpaceCLM, Λrψ,
        BesselPotentialSpace.besselLineDerivCLM_toBesselPotentialSpaceCLM,
        BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM,
        SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero]
    filter_upwards [coeFn_c0MulL2 _ _, (∂_{(1 : ℝ)} Λrψ).coeFn_toLp 2 volume,
      (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) φ (∂_{(1 : ℝ)} Λrψ)).coeFn_toLp 2
        volume] with x hx1 hx2 hx3
    rw [hx1, harg, hx2, hx3, BesselPotentialSpace.toZeroAtInftyCLM_toBesselPotentialSpaceCLM]
    simp [SchwartzMap.pairing_apply_apply]
  have htg_r : Function.HasTemperateGrowth (fun ξ : ℝ ↦ (((1 + ‖ξ‖ ^ 2) ^ (r / 2) : ℝ) : ℂ)) :=
    by fun_prop
  have hFΛ (η : ℝ) : 𝓕 Λrψ η = (((1 + η ^ 2) ^ (r / 2) : ℝ) : ℂ) * 𝓕 ψ η := by
    dsimp only [Λrψ]
    rw [SchwartzMap.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq,
      SchwartzMap.smulLeftCLM_apply_apply htg_r, smul_eq_mul, Real.norm_eq_abs, sq_abs]
  have hFT₁ : ((𝓕 T₁ : Lp ℂ 2 volume) : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ (((1 + ξ ^ 2) ^ (r / 2) : ℝ) : ℂ) *
        ∫ η : ℝ, ((2 * Real.pi * Complex.I * (η : ℂ)) * 𝓕 ψ η) * 𝓕 φ (ξ - η) := by
    rw [hT₁_eq, SchwartzMap.toLp_fourier_eq]
    filter_upwards [(𝓕 (SchwartzMap.fourierMultiplierCLM ℂ
      (fun ξ : ℝ ↦ (((1 + ‖ξ‖ ^ 2) ^ (r / 2) : ℝ) : ℂ))
      (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) φ (∂_{(1 : ℝ)} ψ)))).coeFn_toLp 2
      volume] with ξ hξ
    rw [hξ, SchwartzMap.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq,
      SchwartzMap.smulLeftCLM_apply_apply htg_r, smul_eq_mul, pairing_mul_comm,
      SchwartzMap.fourier_pairing_apply]
    simp only [Real.norm_eq_abs, sq_abs, ContinuousLinearMap.mul_apply']
    congr 1; refine integral_congr_ae (.of_forall fun η ↦ ?_)
    dsimp only; rw [SchwartzMap.fourier_lineDerivOp_apply]; simp [RCLike.inner_apply, smul_eq_mul]
  have hFT₂ : ((𝓕 T₂ : Lp ℂ 2 volume) : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ ∫ η : ℝ, ((2 * Real.pi * Complex.I * (η : ℂ)) *
        (((1 + η ^ 2) ^ (r / 2) : ℝ) : ℂ) * 𝓕 ψ η) * 𝓕 φ (ξ - η) := by
    rw [hT₂_eq, SchwartzMap.toLp_fourier_eq]
    filter_upwards [(𝓕 (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) φ
      (∂_{(1 : ℝ)} Λrψ))).coeFn_toLp 2 volume] with ξ hξ
    rw [hξ, pairing_mul_comm, SchwartzMap.fourier_pairing_apply]
    simp only [ContinuousLinearMap.mul_apply']
    refine integral_congr_ae (.of_forall fun η ↦ ?_)
    dsimp only; rw [SchwartzMap.fourier_lineDerivOp_apply, hFΛ]
    simp [RCLike.inner_apply, smul_eq_mul, mul_assoc]
  set Fφ : ℝ → ℝ≥0∞ := fun ζ ↦ ENNReal.ofReal ((1 + ζ ^ 2) ^ (1 / 2 : ℝ) * ‖𝓕 φ ζ‖)
  set Gψ : ℝ → ℝ≥0∞ := fun η ↦ ENNReal.ofReal ((1 + η ^ 2) ^ (r / 2) * ‖𝓕 ψ η‖)
  have hFφ_meas : AEMeasurable Fφ volume := aemeasurable_ofReal_bracket_mul_fourier 1 φ
  have hGψ_meas : AEMeasurable Gψ volume := aemeasurable_ofReal_bracket_mul_fourier r ψ
  have hdiff_ae : ∀ᵐ ξ ∂(volume : Measure ℝ),
      ‖((𝓕 (T₁ - T₂) : Lp ℂ 2 volume) : ℝ → ℂ) ξ‖ₑ ≤
        ENNReal.ofReal (12 * Real.pi) * (Fφ ⋆ₗ[volume] Gψ) ξ := by
    rw [show 𝓕 (T₁ - T₂) = 𝓕 T₁ - 𝓕 T₂ from (Lp.fourierTransformₗᵢ ℝ ℂ).map_sub T₁ T₂]
    filter_upwards [Lp.coeFn_sub (𝓕 T₁) (𝓕 T₂), hFT₁, hFT₂] with ξ hsub h1 h2
    rw [hsub, Pi.sub_apply, h1, h2]
    have hint1 : Integrable (fun η : ℝ ↦ ((2 * Real.pi * Complex.I * (η : ℂ)) * 𝓕 ψ η) *
        𝓕 φ (ξ - η)) volume := (integrable_fourier_mul_fourier_sub φ (∂_{(1 : ℝ)} ψ) ξ).congr
      (.of_forall fun η ↦ by
        dsimp only; rw [SchwartzMap.fourier_lineDerivOp_apply]
        simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, smul_eq_mul]; ring_nf)
    have hint2 : Integrable (fun η : ℝ ↦ ((2 * Real.pi * Complex.I * (η : ℂ)) *
        (((1 + η ^ 2) ^ (r / 2) : ℝ) : ℂ) * 𝓕 ψ η) * 𝓕 φ (ξ - η)) volume :=
      (integrable_fourier_mul_fourier_sub φ (∂_{(1 : ℝ)} Λrψ) ξ).congr (.of_forall fun η ↦ by
        dsimp only; rw [SchwartzMap.fourier_lineDerivOp_apply, hFΛ]
        simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, smul_eq_mul]; ring_nf)
    rw [← integral_const_mul, ← integral_sub (hint1.const_mul _) hint2]
    have hre : (fun η : ℝ ↦ (((1 + ξ ^ 2) ^ (r / 2) : ℝ) : ℂ) *
        (((2 * ↑Real.pi * Complex.I * ↑η) * 𝓕 ψ η) * 𝓕 φ (ξ - η)) -
        ((2 * ↑Real.pi * Complex.I * ↑η) * (((1 + η ^ 2) ^ (r / 2) : ℝ) : ℂ) * 𝓕 ψ η) *
          𝓕 φ (ξ - η)) =
        fun η : ℝ ↦ (2 * ↑Real.pi * Complex.I * ↑η) *
          ((((1 + ξ ^ 2) ^ (r / 2) - (1 + η ^ 2) ^ (r / 2) : ℝ) : ℂ)) *
          (𝓕 φ (ξ - η) * 𝓕 ψ η) := by ext η; push_cast; ring
    rw [hre]
    calc ‖∫ η : ℝ, (2 * ↑Real.pi * Complex.I * ↑η) *
            ((((1 + ξ ^ 2) ^ (r / 2) - (1 + η ^ 2) ^ (r / 2) : ℝ) : ℂ)) *
            (𝓕 φ (ξ - η) * 𝓕 ψ η)‖ₑ
        ≤ ∫⁻ η : ℝ, ‖(2 * ↑Real.pi * Complex.I * ↑η) *
            ((((1 + ξ ^ 2) ^ (r / 2) - (1 + η ^ 2) ^ (r / 2) : ℝ) : ℂ)) *
            (𝓕 φ (ξ - η) * 𝓕 ψ η)‖ₑ := eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ η : ℝ, ENNReal.ofReal (12 * Real.pi) * (Fφ (ξ - η) * Gψ η) := by
          refine lintegral_mono fun η ↦ ?_
          rw [← ofReal_norm_eq_eNorm]
          have hnorm : ‖(2 * ↑Real.pi * Complex.I * ↑η) *
              ((((1 + ξ ^ 2) ^ (r / 2) - (1 + η ^ 2) ^ (r / 2) : ℝ) : ℂ)) *
              (𝓕 φ (ξ - η) * 𝓕 ψ η)‖ =
              2 * Real.pi * (|(1 + ξ ^ 2) ^ (r / 2) - (1 + η ^ 2) ^ (r / 2)| * |η|) *
              (‖𝓕 φ (ξ - η)‖ * ‖𝓕 ψ η‖) := by
            simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real,
              Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Real.norm_eq_abs]; ring
          have hineq : 2 * Real.pi * (|(1 + ξ ^ 2) ^ (r / 2) - (1 + η ^ 2) ^ (r / 2)| * |η|) *
              (‖𝓕 φ (ξ - η)‖ * ‖𝓕 ψ η‖) ≤ 12 * Real.pi *
                (((1 + (ξ - η) ^ 2) ^ (1 / 2 : ℝ) * ‖𝓕 φ (ξ - η)‖) *
                  ((1 + η ^ 2) ^ (r / 2) * ‖𝓕 ψ η‖)) := by
            have h1 := mul_le_mul_of_nonneg_left (abs_rpow_bracket_sub_mul_le hr_lo hr_hi ξ η)
              (by positivity : 0 ≤ 2 * Real.pi)
            have h2 := mul_le_mul_of_nonneg_right h1
              (mul_nonneg (norm_nonneg (𝓕 φ (ξ - η))) (norm_nonneg (𝓕 ψ η)))
            linarith
          refine (ENNReal.ofReal_le_ofReal (hnorm ▸ hineq)).trans_eq ?_
          rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 12 * Real.pi)]
          exact congrArg _ (ENNReal.ofReal_mul (by positivity))
      _ = ENNReal.ofReal (12 * Real.pi) * (Fφ ⋆ₗ[volume] Gψ) ξ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_sub_eq_lconvolution]
  have hcomb : eLpNorm ((𝓕 (T₁ - T₂) : Lp ℂ 2 volume) : ℝ → ℂ) 2 volume ≤
      ENNReal.ofReal (12 * Real.pi) *
        eLpNorm (fun ζ : ℝ ↦ (1 + ‖ζ‖ ^ 2) ^ (-(s - 1) / 2)) 2 volume *
        eLpNorm (fun ζ : ℝ ↦ (((1 + ‖ζ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) • 𝓕 φ ζ) 2 volume *
        eLpNorm (fun η : ℝ ↦ (((1 + ‖η‖ ^ 2) ^ (r / 2) : ℝ) : ℂ) • 𝓕 ψ η) 2 volume := by
    have h1 : eLpNorm ((𝓕 (T₁ - T₂) : Lp ℂ 2 volume) : ℝ → ℂ) 2 volume ≤
        ENNReal.ofReal (12 * Real.pi) * eLpNorm (Fφ ⋆ₗ[volume] Gψ) 2 volume := by
      rw [← eLpNorm_const_mul_two_ennreal _
        (MeasureTheory.aemeasurable_lconvolution hFφ_meas hGψ_meas)]
      exact eLpNorm_mono_eNorm_ae (Lp.aestronglyMeasurable _)
        (hdiff_ae.mono fun ξ hξ ↦ by simpa [eNorm_eq_self] using hξ)
    have h2 : eLpNorm (Fφ ⋆ₗ[volume] Gψ) 2 volume ≤ eLpNorm Fφ 1 volume * eLpNorm Gψ 2 volume :=
      MeasureTheory.eLpNorm_lconvolution_le (p := 1) (q := 2) (r := 2) le_rfl (by norm_num)
        (by norm_num) hFφ_meas hGψ_meas
    have hF1 := eLpNorm_ofReal_bracket_mul_fourier_one_le s 1 φ
    have hG2 := eLpNorm_ofReal_bracket_mul_fourier r ψ
    calc eLpNorm ((𝓕 (T₁ - T₂) : Lp ℂ 2 volume) : ℝ → ℂ) 2 volume
        ≤ ENNReal.ofReal (12 * Real.pi) * (eLpNorm Fφ 1 volume * eLpNorm Gψ 2 volume) :=
          h1.trans (by gcongr)
      _ ≤ ENNReal.ofReal (12 * Real.pi) *
            ((eLpNorm (fun ζ : ℝ ↦ (1 + ‖ζ‖ ^ 2) ^ (-(s - 1) / 2)) 2 volume *
              eLpNorm (fun ζ : ℝ ↦ (((1 + ‖ζ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) • 𝓕 φ ζ) 2 volume) *
              eLpNorm Gψ 2 volume) := by gcongr
      _ = _ := by rw [hG2]; ring
  have hw_ne : eLpNorm (fun ζ : ℝ ↦ (1 + ‖ζ‖ ^ 2) ^ (-(s - 1) / 2)) 2 volume ≠ ∞ :=
    (TauCeti.memLp_rpow_neg_one_add_norm_sq (V := ℝ) volume
      (by rw [Module.finrank_self]; push_cast; linarith)).eLpNorm_ne_top
  have hb_ne : eLpNorm (fun ζ : ℝ ↦ (((1 + ‖ζ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) • 𝓕 φ ζ) 2 volume ≠ ∞ :=
    (SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier s φ 2).eLpNorm_ne_top
  have hw2_ne : eLpNorm (fun η : ℝ ↦ (((1 + ‖η‖ ^ 2) ^ (r / 2) : ℝ) : ℂ) • 𝓕 ψ η) 2 volume ≠ ∞ :=
    (SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier r ψ 2).eLpNorm_ne_top
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hw_ne)
      hb_ne) hw2_ne) hcomb
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)] at hreal
  have hnorm_eq :
      ‖T₁ - T₂‖ = (eLpNorm ((𝓕 (T₁ - T₂) : Lp ℂ 2 volume) : ℝ → ℂ) 2 volume).toReal := by
    rw [← (Lp.fourierTransformₗᵢ ℝ ℂ).norm_map (T₁ - T₂), Lp.norm_def]; rfl
  rw [hnorm_eq]
  simpa only [b, w, BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM,
    SchwartzMap.norm_toBesselPotentialSpaceCLM] using hreal

/-- **`H^r` commutator estimate** (`0 ≤ r ≤ 1`, `3 / 2 < s`, `r + 1 ≤ s`):
there exists `C > 0` such that for all `b, w ∈ H^s(ℝ, ℂ)` and any `g ∈ L²(ℝ, ℂ)` agreeing a.e.
with `b(x) ∂_x (Λ^r w)(x)`,
`‖Λ^r (b ∂_x w) - g‖_{L²} ≤ C ‖b‖_{H^s} ‖w‖_{H^r}`. -/
theorem exists_norm_bessel_commutator_deriv_le {r s : ℝ} (hr_lo : 0 ≤ r) (hr_hi : r ≤ 1)
    (hs : 3 / 2 < s) (hrs : r + 1 ≤ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (b w : H^{s}(ℝ, ℂ)) (g : Lp ℂ 2 (volume : Measure ℝ)),
      ((g : ℝ → ℂ) =ᵐ[volume] fun x ↦
        BesselPotentialSpace.toZeroAtInftyCLM
          (by rw [Module.finrank_self]; push_cast; linarith) b x *
          ((BesselPotentialSpace.inclusion (by linarith : 0 ≤ s - r - 1)
            (BesselPotentialSpace.besselLineDerivCLM (s - r) (1 : ℝ)
              (besselPotentialShiftₗᵢ s r 2 w))).toLp : ℝ → ℂ) x) →
      ‖(BesselPotentialSpace.inclusion (by linarith : r ≤ s - 1)
          (TauCeti.besselMul (by rw [Module.finrank_self]; push_cast; linarith)
            (BesselPotentialSpace.inclusion (sub_le_self s zero_le_one) b)
            (BesselPotentialSpace.besselLineDerivCLM s (1 : ℝ) w))).toLp - g‖ ≤
        C * ‖b‖ * ‖BesselPotentialSpace.inclusion (by linarith : r ≤ s) w‖ := by
  set C₀ : ℝ := 12 * Real.pi *
    (eLpNorm (fun ζ : ℝ ↦ (1 + ‖ζ‖ ^ 2) ^ (-(s - 1) / 2)) 2 volume).toReal
  set C : ℝ := C₀ + 1
  have hC0 : 0 ≤ C₀ := by positivity
  refine ⟨C, by linarith, fun b w g hg ↦ ?_⟩
  have hs1_gt : Module.finrank ℝ ℝ < 2 * (s - 1) := by
    rw [Module.finrank_self]; push_cast; linarith
  have hs_gt : Module.finrank ℝ ℝ < 2 * s := by rw [Module.finrank_self]; push_cast; linarith
  have hgeq : g = c0MulL2 (BesselPotentialSpace.toZeroAtInftyCLM hs_gt b)
      (BesselPotentialSpace.inclusion (by linarith : 0 ≤ s - r - 1)
        (BesselPotentialSpace.besselLineDerivCLM (s - r) (1 : ℝ)
          (besselPotentialShiftₗᵢ s r 2 w))).toLp :=
    Lp.ext (hg.trans (coeFn_c0MulL2 _ _).symm)
  rw [hgeq]
  refine le_of_dense_schwartz₂
    (L := fun b w ↦ ‖(BesselPotentialSpace.inclusion (by linarith : r ≤ s - 1)
      (TauCeti.besselMul hs1_gt
        (BesselPotentialSpace.inclusion (sub_le_self s zero_le_one) b)
        (BesselPotentialSpace.besselLineDerivCLM s (1 : ℝ) w))).toLp -
      c0MulL2 (BesselPotentialSpace.toZeroAtInftyCLM hs_gt b)
        (BesselPotentialSpace.inclusion (by linarith : 0 ≤ s - r - 1)
          (BesselPotentialSpace.besselLineDerivCLM (s - r) (1 : ℝ)
            (besselPotentialShiftₗᵢ s r 2 w))).toLp‖)
    (R := fun b w ↦ C * ‖b‖ * ‖BesselPotentialSpace.inclusion (by linarith : r ≤ s) w‖)
    (fun b ↦ ((continuous_toLp_bessel r).comp
        ((BesselPotentialSpace.inclusion (by linarith : r ≤ s - 1)).continuous.comp
          ((TauCeti.besselMul hs1_gt
            (BesselPotentialSpace.inclusion (sub_le_self s zero_le_one) b)).continuous.comp
            (BesselPotentialSpace.besselLineDerivCLM s (1 : ℝ)).continuous))
      |>.sub ((continuous_c0MulL2_right (BesselPotentialSpace.toZeroAtInftyCLM hs_gt b)).comp
        ((continuous_toLp_bessel 0).comp
          ((BesselPotentialSpace.inclusion (by linarith : 0 ≤ s - r - 1)).continuous.comp
            ((BesselPotentialSpace.besselLineDerivCLM (s - r) (1 : ℝ)).continuous.comp
              (besselPotentialShiftₗᵢ s r 2).continuous))))).norm)
    (fun _ ↦ continuous_const.mul
      (BesselPotentialSpace.inclusion (by linarith : r ≤ s)).continuous.norm)
    (fun w ↦ ((continuous_toLp_bessel r).comp
        ((BesselPotentialSpace.inclusion (by linarith : r ≤ s - 1)).continuous.comp
          (((TauCeti.besselMul hs1_gt).flip
            (BesselPotentialSpace.besselLineDerivCLM s (1 : ℝ) w)).continuous.comp
            (BesselPotentialSpace.inclusion (sub_le_self s zero_le_one)).continuous))
      |>.sub ((continuous_c0MulL2_left
        (BesselPotentialSpace.inclusion (by linarith : 0 ≤ s - r - 1)
          (BesselPotentialSpace.besselLineDerivCLM (s - r) (1 : ℝ)
            (besselPotentialShiftₗᵢ s r 2 w))).toLp).comp
        (BesselPotentialSpace.toZeroAtInftyCLM hs_gt).continuous)).norm)
    (fun _ ↦ (continuous_const.mul continuous_norm).mul continuous_const)
    (fun φ ψ ↦ (norm_commutator_schwartz_le hr_lo hr_hi hs hrs φ ψ).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith : C₀ ≤ C) (norm_nonneg _)) (norm_nonneg _))) b w

/-! ### 5. `H^s` Commutator Estimate (`3 / 2 < s`) -/

private lemma abs_rpow_bracket_sub_le_hs {s : ℝ} (hs : 1 < s) (ξ η : ℝ) :
    |(1 + ξ ^ 2) ^ (s / 2) - (1 + η ^ 2) ^ (s / 2)| ≤
      s * (2 : ℝ) ^ (s - 1) *
        ((1 + (ξ - η) ^ 2) ^ (s / 2) +
          (1 + (ξ - η) ^ 2) ^ (1 / 2 : ℝ) * (1 + η ^ 2) ^ ((s - 1) / 2)) := by
  obtain ⟨t, ht_dist, hdiff⟩ := exists_mvt_bracket s ξ η
  have hξη := abs_le_bracket_half (ξ - η)
  have ht_br : (1 + t ^ 2) ^ (1 / 2 : ℝ) ≤
      (1 + (ξ - η) ^ 2) ^ (1 / 2 : ℝ) + (1 + η ^ 2) ^ (1 / 2 : ℝ) := by
    have h1 := sqrt_one_add_sq_add_le (t - η) η
    rw [show (t - η) + η = t by ring] at h1
    have hsq : (t - η) ^ 2 ≤ (ξ - η) ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ht_dist 2
    exact h1.trans (add_le_add
      (Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)) le_rfl)
  have hp_pos : 0 < s - 1 := by linarith
  have hsum_rpow : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b →
      (a + b) ^ (s - 1) ≤ (2 : ℝ) ^ (s - 1) * (a ^ (s - 1) + b ^ (s - 1)) := fun {a b} ha hb ↦ by
    have hmax : a + b ≤ 2 * max a b := by
      rcases le_total a b with h | h <;> [rw [max_eq_right h]; rw [max_eq_left h]] <;> linarith
    have hmax_le : (max a b) ^ (s - 1) ≤ a ^ (s - 1) + b ^ (s - 1) := by
      rcases le_total a b with h | h
      · rw [max_eq_right h]; linarith [Real.rpow_nonneg ha (s - 1)]
      · rw [max_eq_left h]; linarith [Real.rpow_nonneg hb (s - 1)]
    calc (a + b) ^ (s - 1) ≤ (2 * max a b) ^ (s - 1) :=
          Real.rpow_le_rpow (add_nonneg ha hb) hmax hp_pos.le
      _ = (2 : ℝ) ^ (s - 1) * (max a b) ^ (s - 1) :=
          Real.mul_rpow (by norm_num) (le_trans ha (le_max_left a b))
      _ ≤ (2 : ℝ) ^ (s - 1) * (a ^ (s - 1) + b ^ (s - 1)) := by gcongr
  have ht_pow : (1 + t ^ 2) ^ ((s - 1) / 2) ≤
      (2 : ℝ) ^ (s - 1) * ((1 + (ξ - η) ^ 2) ^ ((s - 1) / 2) + (1 + η ^ 2) ^ ((s - 1) / 2)) := by
    have hrew (z : ℝ) : (1 + z ^ 2) ^ ((s - 1) / 2) = ((1 + z ^ 2) ^ (1 / 2 : ℝ)) ^ (s - 1) := by
      rw [← Real.rpow_mul (by positivity)]; congr 1; ring
    rw [hrew t, hrew (ξ - η), hrew η]
    exact (Real.rpow_le_rpow (by positivity) ht_br hp_pos.le).trans
      (hsum_rpow (by positivity) (by positivity))
  have hg'_bd : |s * t * (1 + t ^ 2) ^ (s / 2 - 1)| ≤ s * (1 + t ^ 2) ^ ((s - 1) / 2) := by
    rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < s),
      abs_of_nonneg (by positivity : 0 ≤ (1 + t ^ 2) ^ (s / 2 - 1))]
    have hpow : (1 + t ^ 2) ^ (1 / 2 : ℝ) * (1 + t ^ 2) ^ (s / 2 - 1) =
        (1 + t ^ 2) ^ ((s - 1) / 2) := by rw [← Real.rpow_add (by positivity)]; congr 1; ring
    calc s * |t| * (1 + t ^ 2) ^ (s / 2 - 1)
        ≤ s * (1 + t ^ 2) ^ (1 / 2 : ℝ) * (1 + t ^ 2) ^ (s / 2 - 1) := by
          gcongr; exact abs_le_bracket_half t
      _ = s * (1 + t ^ 2) ^ ((s - 1) / 2) := by rw [mul_assoc, hpow]
  have hpow_comb : (1 + (ξ - η) ^ 2) ^ (1 / 2 : ℝ) * (1 + (ξ - η) ^ 2) ^ ((s - 1) / 2) =
      (1 + (ξ - η) ^ 2) ^ (s / 2) := by rw [← Real.rpow_add (by positivity)]; congr 1; ring
  rw [hdiff, abs_mul]
  calc |s * t * (1 + t ^ 2) ^ (s / 2 - 1)| * |ξ - η|
      ≤ (s * (1 + t ^ 2) ^ ((s - 1) / 2)) * (1 + (ξ - η) ^ 2) ^ (1 / 2 : ℝ) := by gcongr
    _ ≤ (s * ((2 : ℝ) ^ (s - 1) * ((1 + (ξ - η) ^ 2) ^ ((s - 1) / 2) +
          (1 + η ^ 2) ^ ((s - 1) / 2)))) * (1 + (ξ - η) ^ 2) ^ (1 / 2 : ℝ) := by gcongr
    _ = s * (2 : ℝ) ^ (s - 1) * ((1 + (ξ - η) ^ 2) ^ (s / 2) +
          (1 + (ξ - η) ^ 2) ^ (1 / 2 : ℝ) * (1 + η ^ 2) ^ ((s - 1) / 2)) := by
        rw [← hpow_comb]; ring

private lemma norm_hs_commutator_schwartz_le {s : ℝ} (hs : 3 / 2 < s) (φ ψ : 𝓢(ℝ, ℂ)) :
    let b : H^{s}(ℝ, ℂ) := SchwartzMap.toBesselPotentialSpaceCLM s 2 φ
    let v : H^{s}(ℝ, ℂ) := SchwartzMap.toBesselPotentialSpaceCLM s 2 ψ
    ‖(TauCeti.besselMul (by rw [Module.finrank_self]; push_cast; linarith) b v).toLp -
        c0MulL2 (BesselPotentialSpace.toZeroAtInftyCLM
          (by rw [Module.finrank_self]; push_cast; linarith) b) v.toLp‖ ≤
      (2 * s * (2 : ℝ) ^ (s - 1) *
        (eLpNorm (fun ζ : ℝ ↦ (1 + ‖ζ‖ ^ 2) ^ (-(s - 1) / 2)) 2 volume).toReal) *
        ‖b‖ * ‖BesselPotentialSpace.inclusion (sub_le_self s zero_le_one) v‖ := by
  intro b v
  set Λsψ : 𝓢(ℝ, ℂ) := SchwartzMap.fourierMultiplierCLM ℂ
    (fun ξ : ℝ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) ψ
  set T₁ : Lp ℂ 2 (volume : Measure ℝ) :=
    (TauCeti.besselMul (by rw [Module.finrank_self]; push_cast; linarith) b v).toLp
  set T₂ : Lp ℂ 2 (volume : Measure ℝ) :=
    c0MulL2 (BesselPotentialSpace.toZeroAtInftyCLM
      (by rw [Module.finrank_self]; push_cast; linarith) b) v.toLp
  have hT₁_eq : T₁ = (SchwartzMap.fourierMultiplierCLM ℂ
      (fun ξ : ℝ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ))
      (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) φ ψ)).toLp 2 := by
    simp only [T₁, b, v, TauCeti.besselMul_toBesselPotentialSpaceCLM,
      SchwartzMap.toLp_toBesselPotentialSpaceCLM]
  have hT₂_eq : T₂ = (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) φ Λsψ).toLp 2 := by
    apply Lp.ext
    have hv : v.toLp = Λsψ.toLp 2 := SchwartzMap.toLp_toBesselPotentialSpaceCLM ψ
    filter_upwards [coeFn_c0MulL2 _ _, Λsψ.coeFn_toLp 2 volume,
      (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) φ Λsψ).coeFn_toLp 2 volume] with
        x hx1 hx2 hx3
    rw [hx1, hv, hx2, hx3, BesselPotentialSpace.toZeroAtInftyCLM_toBesselPotentialSpaceCLM]
    simp [SchwartzMap.pairing_apply_apply]
  have htg_s : Function.HasTemperateGrowth (fun ξ : ℝ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) :=
    by fun_prop
  have hFΛ (η : ℝ) : 𝓕 Λsψ η = (((1 + η ^ 2) ^ (s / 2) : ℝ) : ℂ) * 𝓕 ψ η := by
    dsimp only [Λsψ]; rw [SchwartzMap.fourierMultiplierCLM_apply,
      FourierTransform.fourier_fourierInv_eq, SchwartzMap.smulLeftCLM_apply_apply htg_s,
      smul_eq_mul, Real.norm_eq_abs, sq_abs]
  have hFT₁ : ((𝓕 T₁ : Lp ℂ 2 volume) : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ (((1 + ξ ^ 2) ^ (s / 2) : ℝ) : ℂ) * ∫ η : ℝ, 𝓕 ψ η * 𝓕 φ (ξ - η) := by
    rw [hT₁_eq, SchwartzMap.toLp_fourier_eq]
    filter_upwards [(𝓕 (SchwartzMap.fourierMultiplierCLM ℂ
      (fun ξ : ℝ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ))
      (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) φ ψ))).coeFn_toLp 2 volume] with ξ hξ
    rw [hξ, SchwartzMap.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq,
      SchwartzMap.smulLeftCLM_apply_apply htg_s, smul_eq_mul, pairing_mul_comm,
      SchwartzMap.fourier_pairing_apply]
    simp [Real.norm_eq_abs, sq_abs]
  have hFT₂ : ((𝓕 T₂ : Lp ℂ 2 volume) : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ ∫ η : ℝ, ((((1 + η ^ 2) ^ (s / 2) : ℝ) : ℂ) * 𝓕 ψ η) * 𝓕 φ (ξ - η) := by
    rw [hT₂_eq, SchwartzMap.toLp_fourier_eq]
    filter_upwards [(𝓕 (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) φ Λsψ)).coeFn_toLp 2
      volume] with ξ hξ
    rw [hξ, pairing_mul_comm, SchwartzMap.fourier_pairing_apply]
    simp only [ContinuousLinearMap.mul_apply']
    exact integral_congr_ae (.of_forall fun η ↦ by dsimp only; rw [hFΛ])
  set K : ℝ := s * (2 : ℝ) ^ (s - 1)
  have hK_nn : 0 ≤ K := by positivity
  set Aφ : ℝ → ℝ≥0∞ := fun ζ ↦ ENNReal.ofReal ((1 + ζ ^ 2) ^ (s / 2) * ‖𝓕 φ ζ‖)
  set Bψ : ℝ → ℝ≥0∞ := fun η ↦ ENNReal.ofReal ((1 + η ^ 2) ^ ((0 : ℝ) / 2) * ‖𝓕 ψ η‖)
  set Fφ : ℝ → ℝ≥0∞ := fun ζ ↦ ENNReal.ofReal ((1 + ζ ^ 2) ^ (1 / 2 : ℝ) * ‖𝓕 φ ζ‖)
  set Gψ : ℝ → ℝ≥0∞ := fun η ↦ ENNReal.ofReal ((1 + η ^ 2) ^ ((s - 1) / 2) * ‖𝓕 ψ η‖)
  have hAφ_m : AEMeasurable Aφ volume := aemeasurable_ofReal_bracket_mul_fourier s φ
  have hBψ_m : AEMeasurable Bψ volume := aemeasurable_ofReal_bracket_mul_fourier 0 ψ
  have hFφ_m : AEMeasurable Fφ volume := aemeasurable_ofReal_bracket_mul_fourier 1 φ
  have hGψ_m : AEMeasurable Gψ volume := aemeasurable_ofReal_bracket_mul_fourier (s - 1) ψ
  have hdiff_ae : ∀ᵐ ξ ∂(volume : Measure ℝ),
      ‖((𝓕 (T₁ - T₂) : Lp ℂ 2 volume) : ℝ → ℂ) ξ‖ₑ ≤
        ENNReal.ofReal K * ((Aφ ⋆ₗ[volume] Bψ) ξ + (Fφ ⋆ₗ[volume] Gψ) ξ) := by
    rw [show 𝓕 (T₁ - T₂) = 𝓕 T₁ - 𝓕 T₂ from (Lp.fourierTransformₗᵢ ℝ ℂ).map_sub T₁ T₂]
    filter_upwards [Lp.coeFn_sub (𝓕 T₁) (𝓕 T₂), hFT₁, hFT₂] with ξ hsub h1 h2
    rw [hsub, Pi.sub_apply, h1, h2]
    have hint1 := integrable_fourier_mul_fourier_sub φ ψ ξ
    have hint2 : Integrable (fun η : ℝ ↦ ((((1 + η ^ 2) ^ (s / 2) : ℝ) : ℂ) * 𝓕 ψ η) *
        𝓕 φ (ξ - η)) volume :=
      (integrable_fourier_mul_fourier_sub φ Λsψ ξ).congr
        (.of_forall fun η ↦ by dsimp only; rw [hFΛ])
    rw [← integral_const_mul, ← integral_sub (hint1.const_mul _) hint2]
    have hre : (fun η : ℝ ↦ (((1 + ξ ^ 2) ^ (s / 2) : ℝ) : ℂ) * (𝓕 ψ η * 𝓕 φ (ξ - η)) -
        ((((1 + η ^ 2) ^ (s / 2) : ℝ) : ℂ) * 𝓕 ψ η) * 𝓕 φ (ξ - η)) =
        fun η : ℝ ↦ ((((1 + ξ ^ 2) ^ (s / 2) - (1 + η ^ 2) ^ (s / 2) : ℝ) : ℂ)) *
          (𝓕 φ (ξ - η) * 𝓕 ψ η) := by ext η; push_cast; ring
    rw [hre]
    calc ‖∫ η : ℝ, ((((1 + ξ ^ 2) ^ (s / 2) - (1 + η ^ 2) ^ (s / 2) : ℝ) : ℂ)) *
            (𝓕 φ (ξ - η) * 𝓕 ψ η)‖ₑ
        ≤ ∫⁻ η : ℝ, ‖((((1 + ξ ^ 2) ^ (s / 2) - (1 + η ^ 2) ^ (s / 2) : ℝ) : ℂ)) *
            (𝓕 φ (ξ - η) * 𝓕 ψ η)‖ₑ := eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ η : ℝ, ENNReal.ofReal K * (Aφ (ξ - η) * Bψ η + Fφ (ξ - η) * Gψ η) := by
          refine lintegral_mono fun η ↦ ?_
          rw [← ofReal_norm_eq_eNorm]
          have hnorm : ‖((((1 + ξ ^ 2) ^ (s / 2) - (1 + η ^ 2) ^ (s / 2) : ℝ) : ℂ)) *
              (𝓕 φ (ξ - η) * 𝓕 ψ η)‖ = |(1 + ξ ^ 2) ^ (s / 2) - (1 + η ^ 2) ^ (s / 2)| *
              (‖𝓕 φ (ξ - η)‖ * ‖𝓕 ψ η‖) := by
            simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hineq : |(1 + ξ ^ 2) ^ (s / 2) - (1 + η ^ 2) ^ (s / 2)| *
              (‖𝓕 φ (ξ - η)‖ * ‖𝓕 ψ η‖) ≤
              K * (((1 + (ξ - η) ^ 2) ^ (s / 2) * ‖𝓕 φ (ξ - η)‖) *
                  ((1 + η ^ 2) ^ ((0 : ℝ) / 2) * ‖𝓕 ψ η‖) +
                ((1 + (ξ - η) ^ 2) ^ (1 / 2 : ℝ) * ‖𝓕 φ (ξ - η)‖) *
                  ((1 + η ^ 2) ^ ((s - 1) / 2) * ‖𝓕 ψ η‖)) := by
            have h1 := mul_le_mul_of_nonneg_right
              (abs_rpow_bracket_sub_le_hs (by linarith : 1 < s) ξ η)
              (mul_nonneg (norm_nonneg (𝓕 φ (ξ - η))) (norm_nonneg (𝓕 ψ η)))
            simp only [zero_div, Real.rpow_zero, one_mul]; linarith
          refine (ENNReal.ofReal_le_ofReal (hnorm ▸ hineq)).trans_eq ?_
          rw [ENNReal.ofReal_mul hK_nn, ENNReal.ofReal_add (by positivity) (by positivity)]
          exact congrArg _ (congrArg₂ (· + ·) (ENNReal.ofReal_mul (by positivity))
            (ENNReal.ofReal_mul (by positivity)))
      _ = ENNReal.ofReal K * ((Aφ ⋆ₗ[volume] Bψ) ξ + (Fφ ⋆ₗ[volume] Gψ) ξ) := by
          have hmA : AEMeasurable (fun η : ℝ ↦ Aφ (ξ - η) * Bψ η) volume :=
            ((continuous_ofReal_bracket_mul_fourier s φ).comp
              (continuous_const.sub continuous_id)).aemeasurable.mul hBψ_m
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left' hmA,
            lintegral_sub_eq_lconvolution, lintegral_sub_eq_lconvolution]
  set W := eLpNorm (fun ζ : ℝ ↦ (1 + ‖ζ‖ ^ 2) ^ (-(s - 1) / 2)) 2 volume
  set Nb := eLpNorm (fun ζ : ℝ ↦ (((1 + ‖ζ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) • 𝓕 φ ζ) 2 volume
  set Nv := eLpNorm (fun η : ℝ ↦ (((1 + ‖η‖ ^ 2) ^ ((s - 1) / 2) : ℝ) : ℂ) • 𝓕 ψ η) 2 volume
  have hterm1 : eLpNorm (Aφ ⋆ₗ[volume] Bψ) 2 volume ≤ W * Nb * Nv := by
    have hy := MeasureTheory.eLpNorm_lconvolution_le (p := 2) (q := 2) (r := 1) (by norm_num) le_rfl
      (by simp [add_comm]) hAφ_m hBψ_m
    have hA2 : eLpNorm Aφ 2 volume = Nb := eLpNorm_ofReal_bracket_mul_fourier s φ
    have hB1 : eLpNorm Bψ 1 volume ≤ W * Nv := by
      simpa only [Bψ, W, Nv, sub_zero] using eLpNorm_ofReal_bracket_mul_fourier_one_le (s - 1) 0 ψ
    exact hy.trans ((mul_le_mul (le_of_eq hA2) hB1 zero_le zero_le).trans_eq (by ring))
  have hterm2 : eLpNorm (Fφ ⋆ₗ[volume] Gψ) 2 volume ≤ W * Nb * Nv := by
    have hy := MeasureTheory.eLpNorm_lconvolution_le (p := 1) (q := 2) (r := 2) le_rfl (by norm_num)
      (by norm_num) hFφ_m hGψ_m
    have hF1 : eLpNorm Fφ 1 volume ≤ W * Nb := eLpNorm_ofReal_bracket_mul_fourier_one_le s 1 φ
    have hG2 : eLpNorm Gψ 2 volume = Nv := eLpNorm_ofReal_bracket_mul_fourier (s - 1) ψ
    exact hy.trans (mul_le_mul hF1 (le_of_eq hG2) zero_le zero_le)
  have hcomb : eLpNorm ((𝓕 (T₁ - T₂) : Lp ℂ 2 volume) : ℝ → ℂ) 2 volume ≤
      ENNReal.ofReal (2 * K) * W * Nb * Nv := by
    have h1 : eLpNorm ((𝓕 (T₁ - T₂) : Lp ℂ 2 volume) : ℝ → ℂ) 2 volume ≤
        ENNReal.ofReal K * eLpNorm ((Aφ ⋆ₗ[volume] Bψ) + (Fφ ⋆ₗ[volume] Gψ)) 2 volume := by
      rw [← eLpNorm_const_mul_two_ennreal _
        ((MeasureTheory.aemeasurable_lconvolution hAφ_m hBψ_m).add
          (MeasureTheory.aemeasurable_lconvolution hFφ_m hGψ_m))]
      exact eLpNorm_mono_eNorm_ae (Lp.aestronglyMeasurable _)
        (hdiff_ae.mono fun ξ hξ ↦ by simpa [Pi.add_apply, eNorm_eq_self] using hξ)
    calc eLpNorm ((𝓕 (T₁ - T₂) : Lp ℂ 2 volume) : ℝ → ℂ) 2 volume
        ≤ ENNReal.ofReal K * (eLpNorm (Aφ ⋆ₗ[volume] Bψ) 2 volume +
            eLpNorm (Fφ ⋆ₗ[volume] Gψ) 2 volume) :=
          h1.trans (mul_le_mul_of_nonneg_left (eLpNorm_add_le (by norm_num)) (by positivity))
      _ ≤ ENNReal.ofReal K * (W * Nb * Nv + W * Nb * Nv) := by gcongr
      _ = ENNReal.ofReal (2 * K) * W * Nb * Nv := by
          conv_rhs => rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
          ring
  have hW_ne : W ≠ ∞ := (TauCeti.memLp_rpow_neg_one_add_norm_sq (V := ℝ) volume
    (by rw [Module.finrank_self]; push_cast; linarith)).eLpNorm_ne_top
  have hNb_ne : Nb ≠ ∞ := (SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier s φ 2).eLpNorm_ne_top
  have hNv_ne : Nv ≠ ∞ :=
    (SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier (s - 1) ψ 2).eLpNorm_ne_top
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hW_ne) hNb_ne) hNv_ne) hcomb
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), show 2 * K = 2 * s * (2 : ℝ) ^ (s - 1) by simp [K]; ring]
    at hreal
  have hnorm_eq :
      ‖T₁ - T₂‖ = (eLpNorm ((𝓕 (T₁ - T₂) : Lp ℂ 2 volume) : ℝ → ℂ) 2 volume).toReal := by
    rw [← (Lp.fourierTransformₗᵢ ℝ ℂ).norm_map (T₁ - T₂), Lp.norm_def]; rfl
  rw [hnorm_eq]
  simpa only [b, v, BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM,
    SchwartzMap.norm_toBesselPotentialSpaceCLM, W, Nb, Nv] using hreal

/-- **`H^s` commutator estimate** (`3 / 2 < s`):
there exists `C > 0` such that for all `b, v ∈ H^s(ℝ, ℂ)` and any `g ∈ L²(ℝ, ℂ)` agreeing a.e.
with `b(x) (Λ^s v)(x)`,
`‖Λ^s (b v) - g‖_{L²} ≤ C ‖b‖_{H^s} ‖v‖_{H^{s - 1}}`. -/
theorem exists_norm_bessel_hs_commutator_le {s : ℝ} (hs : 3 / 2 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (b v : H^{s}(ℝ, ℂ)) (g : Lp ℂ 2 (volume : Measure ℝ)),
      ((g : ℝ → ℂ) =ᵐ[volume] fun x ↦
        BesselPotentialSpace.toZeroAtInftyCLM
          (by rw [Module.finrank_self]; push_cast; linarith) b x * (v.toLp : ℝ → ℂ) x) →
      ‖(TauCeti.besselMul (by rw [Module.finrank_self]; push_cast; linarith) b v).toLp - g‖ ≤
        C * ‖b‖ * ‖BesselPotentialSpace.inclusion (sub_le_self s zero_le_one) v‖ := by
  set C₀ : ℝ := 2 * s * (2 : ℝ) ^ (s - 1) *
    (eLpNorm (fun ζ : ℝ ↦ (1 + ‖ζ‖ ^ 2) ^ (-(s - 1) / 2)) 2 volume).toReal
  set C : ℝ := C₀ + 1
  have hC0 : 0 ≤ C₀ := by positivity
  refine ⟨C, by linarith, fun b v g hg ↦ ?_⟩
  have hs_gt : Module.finrank ℝ ℝ < 2 * s := by rw [Module.finrank_self]; push_cast; linarith
  have hgeq : g = c0MulL2 (BesselPotentialSpace.toZeroAtInftyCLM hs_gt b) v.toLp :=
    Lp.ext (hg.trans (coeFn_c0MulL2 _ _).symm)
  rw [hgeq]
  refine le_of_dense_schwartz₂
    (L := fun b v ↦ ‖(TauCeti.besselMul hs_gt b v).toLp -
      c0MulL2 (BesselPotentialSpace.toZeroAtInftyCLM hs_gt b) v.toLp‖)
    (R := fun b v ↦ C * ‖b‖ * ‖BesselPotentialSpace.inclusion (sub_le_self s zero_le_one) v‖)
    (fun b ↦ (((continuous_toLp_bessel s).comp (TauCeti.besselMul hs_gt b).continuous).sub
      ((continuous_c0MulL2_right (BesselPotentialSpace.toZeroAtInftyCLM hs_gt b)).comp
        (continuous_toLp_bessel s))).norm)
    (fun _ ↦ continuous_const.mul
      (BesselPotentialSpace.inclusion (sub_le_self s zero_le_one)).continuous.norm)
    (fun v ↦ (((continuous_toLp_bessel s).comp ((TauCeti.besselMul hs_gt).flip v).continuous).sub
      ((continuous_c0MulL2_left v.toLp).comp
        (BesselPotentialSpace.toZeroAtInftyCLM hs_gt).continuous)).norm)
    (fun _ ↦ (continuous_const.mul continuous_norm).mul continuous_const)
    (fun φ ψ ↦ (norm_hs_commutator_schwartz_le hs φ ψ).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith : C₀ ≤ C) (norm_nonneg _)) (norm_nonneg _))) b v

end PaperLib.Analysis.Sobolev
