/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.FractionalSobolev.CaffarelliSilvestre
public import PaperLib.Analysis.FractionalSobolev.FractionalLaplacian
public import PaperLib.Analysis.FractionalSobolev.Gagliardo
public import PaperLib.Analysis.FractionalSobolev.GagliardoNirenberg

import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Cross-Stack Fourier, Gagliardo, Fractional Laplacian, and Caffarelli--Silvestre Equivalences

This module unifies the real-valued Gagliardo--Slobodeckij seminorm and bilinear energy form on
`PaperLib.RealFracSobolev E s` (`0 < s < 1`) with the Fourier multiplier seminorm
`∫ ξ, (2π‖ξ‖)^{2s} ‖u.fourierLp ξ‖²`, the pointwise fractional Laplacian pairing
`TauCeti.RealFracSobolev.fracLaplacianPairing`, the Caffarelli--Silvestre Dirichlet-to-Neumann
extension energy `TauCeti.RealFracSobolev.csExtensionEnergy`, the monotone fractional Sobolev
scale embeddings, and log-convex Gagliardo--Nirenberg interpolation. It also provides the complex
`L²` Gagliardo `lintegral` and real seminorm interface for frequency-localized Littlewood--Paley
analysis.

## Main definitions

* `gagliardoConstReal`: real-valued Fourier--Gagliardo proportionality constant `C(E, s) > 0`.
* `gagliardoSeminormSq`: real-valued squared Gagliardo seminorm `[u]_{H^s}^2`.
* `gagliardoBilinearForm`: Bochner double-integral Gagliardo bilinear form
  `∫ h, ‖h‖^{-(d + 2s)} ∫ x, (u(x + h) - u(x)) (v(x + h) - v(x)) dx dh`.
* `gagliardoLIntegralC` and `gagliardoSeminormSqC`: complex `L²` Gagliardo difference `lintegral`
  and real-valued squared seminorm.
* `fractionalSobolevScaleInclusion`: continuous linear embedding `H^{s₂}(E) ↪ H^{s₁}(E)` for
  `0 ≤ s₁ ≤ s₂`.

## Main theorems

* `gagliardoSq_eq_fourierMultiplier_const`: exact Plancherel proportionality
  `[u]_{H^s}^2 = C(E, s) * ∫ ξ, (2π‖ξ‖)^{2s} ‖u.fourierLp ξ‖²`.
* `fractionalLaplacian_inner_eq_gagliardo`: bilinear energy identity connecting
  `fracLaplacianPairing s u.toLp φ` with `gagliardoBilinearForm s u (ofCompactSupport φ)`.
* `caffarelliSilvestre_energy_eq_fractional`: exact compatibility between the Caffarelli--Silvestre
  extension energy and the Gagliardo seminorm squared.
* `gagliardo_logConvex_interpolation`: log-convex Hölder interpolation of normalized Gagliardo
  seminorms across `0 < s₀ ≤ s₁ < 1` (plus `L²`--`H^s` interpolation and `L^q` Gagliardo--Nirenberg
  bridge).
* `exists_gagliardo_fourier_bridge_witness`: non-vacuity witness with strictly positive `L²`,
  Gagliardo, and Caffarelli--Silvestre energies.
-/

public section

noncomputable section

namespace FractionalSobolev

open Filter MeasureTheory Metric Set TauCeti.RealFracSobolev
open PaperLib (RealFracSobolev)
open PaperLib.RealFracSobolev
open scoped ENNReal FourierTransform InnerProductSpace NNReal Real SchwartzMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### Real-Valued Gagliardo Constant and Seminorm -/

section RealGagliardo

variable (E) in
/-- Real-valued Fourier--Gagliardo proportionality constant `C(E, s) = (gagliardoConst E s).toReal`.
Strictly positive whenever `[Nontrivial E]` and `0 < s < 1`. -/
def gagliardoConstReal (s : ℝ) : ℝ :=
  (gagliardoConst E s).toReal

/-- Definitional formula for `gagliardoConstReal`. -/
theorem gagliardoConstReal_def (s : ℝ) :
    gagliardoConstReal E s = (gagliardoConst E s).toReal := by
  rfl

/-- Nonnegativity of `gagliardoConstReal`. -/
theorem gagliardoConstReal_nonneg (s : ℝ) : 0 ≤ gagliardoConstReal E s :=
  ENNReal.toReal_nonneg

/-- Strict positivity of `gagliardoConstReal E s` for `[Nontrivial E]` and `0 < s < 1`. -/
theorem gagliardoConstReal_pos [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    0 < gagliardoConstReal E s :=
  ENNReal.toReal_pos (gagliardoConst_pos (E := E) s).ne' (gagliardoConst_ne_top hs₀ hs₁)

/-- `ENNReal.ofReal` recovers `gagliardoConst E s` from `gagliardoConstReal E s` for `0 < s < 1`. -/
@[simp]
theorem ofReal_gagliardoConstReal [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    ENNReal.ofReal (gagliardoConstReal E s) = gagliardoConst E s :=
  ENNReal.ofReal_toReal (gagliardoConst_ne_top hs₀ hs₁)

/-- Real-valued squared Gagliardo seminorm `[u]_{H^s(E)}^2 = (gagliardoLIntegral s u.toLp).toReal`
for `u : RealFracSobolev E s`. -/
def gagliardoSeminormSq (s : ℝ) (u : PaperLib.RealFracSobolev E s) : ℝ :=
  (gagliardoLIntegral s u.toLp).toReal

/-- Definitional formula for `gagliardoSeminormSq`. -/
theorem gagliardoSeminormSq_def (s : ℝ) (u : PaperLib.RealFracSobolev E s) :
    gagliardoSeminormSq s u = (gagliardoLIntegral s u.toLp).toReal := by
  rfl

/-- Nonnegativity of `gagliardoSeminormSq`. -/
theorem gagliardoSeminormSq_nonneg (s : ℝ) (u : PaperLib.RealFracSobolev E s) :
    0 ≤ gagliardoSeminormSq s u :=
  ENNReal.toReal_nonneg

/-- Finiteness of `gagliardoLIntegral s u.toLp` for `[Nontrivial E]` and `0 < s < 1`. -/
theorem gagliardoLIntegral_ne_top [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (u : PaperLib.RealFracSobolev E s) :
    gagliardoLIntegral s u.toLp ≠ ⊤ := by
  rw [gagliardoLIntegral_eq_mul_fracSeminormSq hs₀ hs₁ u]
  exact ENNReal.mul_ne_top (gagliardoConst_ne_top hs₀ hs₁) ENNReal.ofReal_ne_top

/-- `ENNReal.ofReal` recovers `gagliardoLIntegral s u.toLp` from `gagliardoSeminormSq s u`. -/
@[simp]
theorem ofReal_gagliardoSeminormSq [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (u : PaperLib.RealFracSobolev E s) :
    ENNReal.ofReal (gagliardoSeminormSq s u) = gagliardoLIntegral s u.toLp :=
  ENNReal.ofReal_toReal (gagliardoLIntegral_ne_top hs₀ hs₁ u)

/-- Exact proportionality between the real-valued Gagliardo seminorm squared and `fracSeminormSq`.
-/
theorem gagliardoSeminormSq_eq_mul_fracSeminormSq [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (u : PaperLib.RealFracSobolev E s) :
    gagliardoSeminormSq s u = gagliardoConstReal E s * u.fracSeminormSq := by
  rw [gagliardoSeminormSq_def, gagliardoLIntegral_eq_mul_fracSeminormSq hs₀ hs₁ u,
    ENNReal.toReal_mul, gagliardoConstReal_def,
    ENNReal.toReal_ofReal (fracSeminormSq_nonneg u)]

/-- **Plancherel--Gagliardo equivalence**: for `[Nontrivial E]`, `0 < s < 1`, and
`u : RealFracSobolev E s`, the squared Gagliardo seminorm equals `C(E, s)` times the weighted
Fourier integral `∫ ξ, (2π‖ξ‖)^{2s} ‖u.fourierLp ξ‖²`. -/
theorem gagliardoSq_eq_fourierMultiplier_const [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (u : PaperLib.RealFracSobolev E s) :
    gagliardoSeminormSq s u =
      gagliardoConstReal E s *
        ∫ ξ : E, (2 * π * ‖ξ‖) ^ (2 * s) * ‖u.fourierLp ξ‖ ^ 2 := by
  rw [gagliardoSeminormSq_eq_mul_fracSeminormSq hs₀ hs₁ u, fracSeminormSq_eq_integral hs₀.le u]

/-- Expressing `fracSeminormSq u` as `gagliardoSeminormSq s u / gagliardoConstReal E s`. -/
theorem fracSeminormSq_eq_div_gagliardoConstReal [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (u : PaperLib.RealFracSobolev E s) :
    u.fracSeminormSq = gagliardoSeminormSq s u / gagliardoConstReal E s := by
  have hc : gagliardoConstReal E s ≠ 0 := (gagliardoConstReal_pos hs₀ hs₁).ne'
  rw [gagliardoSeminormSq_eq_mul_fracSeminormSq hs₀ hs₁ u, mul_div_cancel_left₀ _ hc]

/-- The Gagliardo seminorm squared vanishes at `0`. -/
@[simp]
theorem gagliardoSeminormSq_zero [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    gagliardoSeminormSq s (0 : PaperLib.RealFracSobolev E s) = 0 := by
  rw [gagliardoSeminormSq_eq_mul_fracSeminormSq hs₀ hs₁, fracSeminormSq_zero, mul_zero]

/-- Negation invariance of `gagliardoSeminormSq`. -/
@[simp]
theorem gagliardoSeminormSq_neg [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (u : PaperLib.RealFracSobolev E s) :
    gagliardoSeminormSq s (-u) = gagliardoSeminormSq s u := by
  rw [gagliardoSeminormSq_eq_mul_fracSeminormSq hs₀ hs₁,
    gagliardoSeminormSq_eq_mul_fracSeminormSq hs₀ hs₁, fracSeminormSq_neg]

/-- Quadratic homogeneity of `gagliardoSeminormSq`. -/
@[simp]
theorem gagliardoSeminormSq_smul [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (c : ℝ) (u : PaperLib.RealFracSobolev E s) :
    gagliardoSeminormSq s (c • u) = c ^ 2 * gagliardoSeminormSq s u := by
  rw [gagliardoSeminormSq_eq_mul_fracSeminormSq hs₀ hs₁,
    gagliardoSeminormSq_eq_mul_fracSeminormSq hs₀ hs₁, fracSeminormSq_smul]
  ring

/-- Contraction of `gagliardoSeminormSq` under pointwise absolute value. -/
theorem gagliardoSeminormSq_abs_le [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (u : PaperLib.RealFracSobolev E s) :
    gagliardoSeminormSq s (TauCeti.RealFracSobolev.abs hs₀ hs₁ u) ≤ gagliardoSeminormSq s u := by
  rw [gagliardoSeminormSq_eq_mul_fracSeminormSq hs₀ hs₁,
    gagliardoSeminormSq_eq_mul_fracSeminormSq hs₀ hs₁]
  exact mul_le_mul_of_nonneg_left (fracSeminormSq_abs_le hs₀ hs₁ u)
    (gagliardoConstReal_nonneg (E := E) s)

/-- Two-sided equivalence between the Hilbert squared norm `‖u‖²` and
`‖u.toLp‖² + gagliardoSeminormSq s u`. -/
theorem norm_sq_equiv_l2_add_gagliardo [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (u : PaperLib.RealFracSobolev E s) :
    min 1 (gagliardoConstReal E s)⁻¹ * (‖u.toLp‖ ^ 2 + gagliardoSeminormSq s u) ≤ ‖u‖ ^ 2 ∧
      ‖u‖ ^ 2 ≤ max 1 (gagliardoConstReal E s)⁻¹ * (‖u.toLp‖ ^ 2 + gagliardoSeminormSq s u) := by
  have hsq : ‖u‖ ^ 2 = ‖u.toLp‖ ^ 2 + (gagliardoConstReal E s)⁻¹ * gagliardoSeminormSq s u := by
    rw [norm_sq_eq, fracSeminormSq_eq_div_gagliardoConstReal hs₀ hs₁ u, div_eq_inv_mul, add_comm]
  have h1 : 0 ≤ ‖u.toLp‖ ^ 2 := sq_nonneg _
  have h2 : 0 ≤ gagliardoSeminormSq s u := gagliardoSeminormSq_nonneg s u
  constructor
  · rw [hsq, mul_add]
    exact add_le_add
      (by simpa using mul_le_mul_of_nonneg_right (min_le_left 1 (gagliardoConstReal E s)⁻¹) h1)
      (mul_le_mul_of_nonneg_right (min_le_right 1 (gagliardoConstReal E s)⁻¹) h2)
  · rw [hsq, mul_add]
    exact add_le_add
      (by simpa using mul_le_mul_of_nonneg_right (le_max_left 1 (gagliardoConstReal E s)⁻¹) h1)
      (mul_le_mul_of_nonneg_right (le_max_right 1 (gagliardoConstReal E s)⁻¹) h2)

/-- Two-sided equivalence between the Bessel potential squared norm `‖u.toBessel‖²` and the
Gagliardo `H^s` squared norm `‖u.toLp‖² + gagliardoSeminormSq s u`. -/
theorem bessel_norm_sq_equiv_gagliardo [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (u : PaperLib.RealFracSobolev E s) :
    (1 + (2 * π) ^ (2 * s))⁻¹ * min 1 (gagliardoConstReal E s)⁻¹ *
        (‖u.toLp‖ ^ 2 + gagliardoSeminormSq s u) ≤ ‖u.toBessel‖ ^ 2 ∧
      ‖u.toBessel‖ ^ 2 ≤
        2 ^ s * max 1 (gagliardoConstReal E s)⁻¹ * (‖u.toLp‖ ^ 2 + gagliardoSeminormSq s u) := by
  obtain ⟨hlo, hhi⟩ := norm_sq_equiv_l2_add_gagliardo hs₀ hs₁ u
  have hb1 : 2 ^ (-s / 2) * ‖u.toBessel‖ ≤ ‖u‖ := norm_toBessel_le hs₀.le u
  have hb2 : ‖u‖ ≤ Real.sqrt (1 + (2 * π) ^ (2 * s)) * ‖u.toBessel‖ :=
    norm_le_norm_toBessel hs₀.le u
  have hpos1 : (0 : ℝ) < 1 + (2 * π) ^ (2 * s) := by positivity
  have hpos2 : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
  constructor
  · have hsq2 : ‖u‖ ^ 2 ≤ (1 + (2 * π) ^ (2 * s)) * ‖u.toBessel‖ ^ 2 := by
      calc ‖u‖ ^ 2 ≤ (Real.sqrt (1 + (2 * π) ^ (2 * s)) * ‖u.toBessel‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hb2 2
        _ = (1 + (2 * π) ^ (2 * s)) * ‖u.toBessel‖ ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hpos1.le]
    have hmul := mul_le_mul_of_nonneg_left (hlo.trans hsq2) (inv_nonneg.mpr hpos1.le)
    simpa [mul_assoc, inv_mul_cancel_left₀ hpos1.ne'] using hmul
  · have hsq1 : (2 : ℝ) ^ (-s) * ‖u.toBessel‖ ^ 2 ≤ ‖u‖ ^ 2 := by
      have hpow2 : ((2 : ℝ) ^ (-s / 2)) ^ 2 = (2 : ℝ) ^ (-s) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2)]
        congr 1; ring
      calc (2 : ℝ) ^ (-s) * ‖u.toBessel‖ ^ 2
          = (2 ^ (-s / 2) * ‖u.toBessel‖) ^ 2 := by rw [mul_pow, hpow2]
        _ ≤ ‖u‖ ^ 2 := pow_le_pow_left₀ (by positivity) hb1 2
    have hmul := mul_le_mul_of_nonneg_left (hsq1.trans hhi) hpos2.le
    have hcancel : (2 : ℝ) ^ s * (2 : ℝ) ^ (-s) = 1 := by
      rw [← Real.rpow_add (by positivity : (0 : ℝ) < 2), add_neg_cancel, Real.rpow_zero]
    rw [← mul_assoc, hcancel, one_mul] at hmul
    simpa [mul_assoc] using hmul

end RealGagliardo

/-! ### Complex `L²` Gagliardo Seminorm via Plancherel -/

section ComplexGagliardo

private theorem norm_cexp_sub_one_sq (θ : ℝ) :
    ‖Complex.exp ((2 * π * θ : ℝ) * Complex.I) - 1‖ ^ 2 = 4 * Real.sin (π * θ) ^ 2 := by
  rw [Complex.exp_mul_I, Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg _),
    Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re,
    Complex.sin_ofReal_re, Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im, mul_one,
    sub_self, add_zero, Complex.one_re, Complex.sub_im, Complex.add_im, Complex.cos_ofReal_im,
    Complex.mul_im, zero_add, Complex.one_im, sub_zero]
  have hcs := Real.sin_sq_add_cos_sq (2 * π * θ)
  have hcos : Real.cos (2 * π * θ) = 1 - 2 * Real.sin (π * θ) ^ 2 := by
    rw [show 2 * π * θ = 2 * (π * θ) by ring, Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq (π * θ)]
  nlinarith

private def phaseModLpC (h : E) (f : Lp ℂ 2 (volume : Measure E)) :
    Lp ℂ 2 (volume : Measure E) :=
  have hcont : Continuous (fun ξ : E ↦ Complex.exp ((2 * π * ⟪h, ξ⟫_ℝ : ℝ) * Complex.I)) := by
    fun_prop
  have hmem : MemLp (fun ξ : E ↦ Complex.exp ((2 * π * ⟪h, ξ⟫_ℝ : ℝ) * Complex.I) * f ξ)
      2 volume := by
    refine (Lp.memLp f).mono (hcont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
      (.of_forall fun ξ ↦ ?_)
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  hmem.toLp _

private theorem coeFn_phaseModLpC (h : E) (f : Lp ℂ 2 (volume : Measure E)) :
    phaseModLpC h f =ᵐ[volume]
      fun ξ : E ↦ Complex.exp ((2 * π * ⟪h, ξ⟫_ℝ : ℝ) * Complex.I) * f ξ := by
  unfold phaseModLpC
  exact MemLp.coeFn_toLp _

private theorem continuous_phaseModLpC (h : E) : Continuous (phaseModLpC (E := E) h) := by
  refine Isometry.continuous fun f g ↦ ?_
  rw [eDist_eq_eNorm_sub, eDist_eq_eNorm_sub, Lp.eNorm_def, Lp.eNorm_def]
  refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
  filter_upwards [Lp.coeFn_sub (phaseModLpC h f) (phaseModLpC h g),
    coeFn_phaseModLpC h f, coeFn_phaseModLpC h g, Lp.coeFn_sub f g] with ξ h1 h2 h3 h4
  rw [h1, Pi.sub_apply, h2, h3, ← mul_sub, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    h4, Pi.sub_apply]

private theorem fourier_translateLpC (h : E) (f : Lp ℂ 2 (volume : Measure E)) :
    𝓕 ((volume : Measure E).translateLp 2 h f) = phaseModLpC h (𝓕 f) := by
  have hdense : DenseRange (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure E)) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  have hc1 : Continuous (fun g : Lp ℂ 2 (volume : Measure E) ↦
      𝓕 ((volume : Measure E).translateLp 2 h g)) :=
    (Lp.fourierTransformₗᵢ E ℂ).continuous.comp ((volume : Measure E).translateLp 2 h).continuous
  have hc2 : Continuous (fun g : Lp ℂ 2 (volume : Measure E) ↦ phaseModLpC h (𝓕 g)) :=
    (continuous_phaseModLpC h).comp (Lp.fourierTransformₗᵢ E ℂ).continuous
  refine congrFun (hdense.equalizer hc1 hc2 (funext fun φ ↦ ?_)) f
  change 𝓕 ((volume : Measure E).translateLp 2 h (φ.toLp 2)) = phaseModLpC h (𝓕 (φ.toLp 2))
  have hint_t : Integrable (fun x : E ↦ φ (x + h)) volume :=
    (φ.integrable (μ := volume)).comp_add_right h
  have hmem_t : MemLp (fun x : E ↦ φ (x + h)) 2 volume :=
    (φ.memLp 2 volume).comp_measurePreserving (measurePreserving_add_right volume h)
  have ht_eq : (volume : Measure E).translateLp 2 h (φ.toLp 2) = hmem_t.toLp _ := by
    refine Lp.ext ?_
    filter_upwards [Measure.coeFn_translateLp h (φ.toLp 2), hmem_t.coeFn_toLp,
      (measurePreserving_add_right volume h).quasiMeasurePreserving.ae_eq_comp
        (φ.coeFn_toLp 2 volume)] with x h1 h2 h3
    rw [h1, h2]; exact h3
  have hf_t : (𝓕 (fun x : E ↦ φ (x + h))) =
      fun ξ : E ↦ Complex.exp ((2 * π * ⟪h, ξ⟫_ℝ : ℝ) * Complex.I) * 𝓕 φ ξ := by
    ext ξ
    rw [SchwartzMap.fourier_coe, Real.fourier_eq', Real.fourier_eq']
    have hshift := integral_add_right_eq_self (μ := (volume : Measure E))
      (fun x : E ↦ Complex.exp (↑(-2 * π * ⟪x, ξ⟫_ℝ) * Complex.I) • φ (x + h)) (-h)
    rw [← hshift, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    simp only [neg_add_cancel_right, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
    congr 2
    rw [inner_add_left, inner_neg_left]
    push_cast; ring
  refine Lp.ext ?_
  filter_upwards [ht_eq ▸ hint_t.coeFn_fourier_toLp hmem_t,
    coeFn_phaseModLpC h (𝓕 (φ.toLp 2)),
    SchwartzMap.toLp_fourier_eq φ ▸ (𝓕 φ).coeFn_toLp 2 volume] with ξ h1 h2 h3
  rw [h1, h2, h3, hf_t]

/-- Plancherel difference-quotient identity for complex `L²` functions: for every `v ∈ L²(E; ℂ)`
and `h ∈ E`, `∫⁻ x, ‖v(x + h) - v(x)‖ₑ² = ∫⁻ ξ, 4 sin²(π ⟪h, ξ⟫) ‖(𝓕 v) ξ‖ₑ²`. -/
theorem lintegral_enorm_sub_sq_eq_fourierC (v : Lp ℂ 2 (volume : Measure E)) (h : E) :
    (∫⁻ x : E, ‖v (x + h) - v x‖ₑ ^ 2) =
      ∫⁻ ξ : E, ENNReal.ofReal (4 * Real.sin (π * ⟪h, ξ⟫_ℝ) ^ 2) * ‖(𝓕 v) ξ‖ₑ ^ 2 := by
  set d : Lp ℂ 2 (volume : Measure E) := (volume : Measure E).translateLp 2 h v - v
  set fd : Lp ℂ 2 (volume : Measure E) := 𝓕 d
  have hd_ae : d =ᵐ[volume] fun x : E ↦ v (x + h) - v x := by
    filter_upwards [Lp.coeFn_sub ((volume : Measure E).translateLp 2 h v) v,
      Measure.coeFn_translateLp h v] with x h1 h2
    rw [h1, Pi.sub_apply, h2]; rfl
  have hfd_ae : fd =ᵐ[volume]
      fun ξ : E ↦ (Complex.exp ((2 * π * ⟪h, ξ⟫_ℝ : ℝ) * Complex.I) - 1) * (𝓕 v) ξ := by
    have hfd_eq : fd = phaseModLpC h (𝓕 v) - 𝓕 v := by
      change (Lp.fourierTransformₗᵢ E ℂ) ((volume : Measure E).translateLp 2 h v - v) = _
      rw [map_sub]
      exact congrArg (· - 𝓕 v) (fourier_translateLpC h v)
    filter_upwards [hfd_eq ▸ Lp.coeFn_sub (phaseModLpC h (𝓕 v)) (𝓕 v),
      coeFn_phaseModLpC h (𝓕 v)] with ξ h1 h2
    rw [h1, Pi.sub_apply, h2, sub_mul, one_mul]
  have heLp_sq : ∀ g : Lp ℂ 2 (volume : Measure E),
      eLpNorm g 2 volume ^ 2 = ∫⁻ x : E, ‖g x‖ₑ ^ 2 := fun g ↦ by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (Lp.aestronglyMeasurable g)]
    simp only [ENNReal.toReal_ofNat, one_div, ENNReal.rpow_two]
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hpl : ∫⁻ x : E, ‖d x‖ₑ ^ 2 = ∫⁻ ξ : E, ‖fd ξ‖ₑ ^ 2 := by
    rw [← heLp_sq d, ← heLp_sq fd]
    have hnorm : eLpNorm d 2 volume = eLpNorm fd 2 volume := by
      rw [← ENNReal.toReal_eq_toReal_iff' (Lp.eLpNorm_ne_top d) (Lp.eLpNorm_ne_top fd),
        ← Lp.norm_def, ← Lp.norm_def]
      exact (Lp.norm_fourier_eq d).symm
    rw [hnorm]
  have hlhs : (∫⁻ x : E, ‖v (x + h) - v x‖ₑ ^ 2) = ∫⁻ x : E, ‖d x‖ₑ ^ 2 :=
    lintegral_congr_ae (hd_ae.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])
  have hrhs : (∫⁻ ξ : E, ‖fd ξ‖ₑ ^ 2) =
      ∫⁻ ξ : E, ENNReal.ofReal (4 * Real.sin (π * ⟪h, ξ⟫_ℝ) ^ 2) * ‖(𝓕 v) ξ‖ₑ ^ 2 := by
    refine lintegral_congr_ae (hfd_ae.mono fun ξ hξ ↦ ?_)
    dsimp only at hξ ⊢
    rw [hξ, eNorm_mul, mul_pow, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      norm_cexp_sub_one_sq]
  exact hlhs.trans (hpl.trans hrhs)

/-- Complex `L²` Gagliardo double `lintegral`:
`∫⁻ h, ‖h‖ₑ^{-(dim E + 2s)} ∫⁻ x, ‖v(x + h) - v(x)‖ₑ² dx dh`. -/
def gagliardoLIntegralC (s : ℝ) (v : Lp ℂ 2 (volume : Measure E)) : ℝ≥0∞ :=
  ∫⁻ h : E, ‖h‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) * ∫⁻ x : E, ‖v (x + h) - v x‖ₑ ^ 2

/-- Definitional formula for `gagliardoLIntegralC`. -/
theorem gagliardoLIntegralC_def (s : ℝ) (v : Lp ℂ 2 (volume : Measure E)) :
    gagliardoLIntegralC s v =
      ∫⁻ h : E, ‖h‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) *
        ∫⁻ x : E, ‖v (x + h) - v x‖ₑ ^ 2 := by
  rfl

/-- Compatibility between `gagliardoLIntegralC` on complexifications and `gagliardoLIntegral`. -/
theorem gagliardoLIntegralC_ofReal (s : ℝ) (v : Lp ℝ 2 (volume : Measure E)) :
    gagliardoLIntegralC s (Complex.ofRealCLM.compLp v) = gagliardoLIntegral s v := by
  rw [gagliardoLIntegralC_def, gagliardoLIntegral_def]
  refine lintegral_congr fun h ↦ ?_
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [Complex.ofRealCLM.coeFn_compLp v,
    (measurePreserving_add_right volume h).quasiMeasurePreserving.ae_eq_comp
      (Complex.ofRealCLM.coeFn_compLp v)] with x hx hxh
  simp only [Function.comp_apply, Complex.ofRealCLM_apply] at hx hxh
  rw [hxh, hx, ← Complex.ofReal_sub, ← ofReal_norm, ← ofReal_norm, Complex.norm_real]

/-- Real-valued squared Gagliardo seminorm on complex `L²(E; ℂ)`. -/
def gagliardoSeminormSqC (s : ℝ) (v : Lp ℂ 2 (volume : Measure E)) : ℝ :=
  (gagliardoLIntegralC s v).toReal

/-- Definitional formula for `gagliardoSeminormSqC`. -/
theorem gagliardoSeminormSqC_def (s : ℝ) (v : Lp ℂ 2 (volume : Measure E)) :
    gagliardoSeminormSqC s v = (gagliardoLIntegralC s v).toReal := by
  rfl

/-- Nonnegativity of `gagliardoSeminormSqC`. -/
theorem gagliardoSeminormSqC_nonneg (s : ℝ) (v : Lp ℂ 2 (volume : Measure E)) :
    0 ≤ gagliardoSeminormSqC s v :=
  ENNReal.toReal_nonneg

/-- Compatibility of `gagliardoSeminormSqC` on real-valued functions in `RealFracSobolev E s`. -/
theorem gagliardoSeminormSqC_ofReal (s : ℝ) (u : PaperLib.RealFracSobolev E s) :
    gagliardoSeminormSqC s (Complex.ofRealCLM.compLp u.toLp) = gagliardoSeminormSq s u := by
  rw [gagliardoSeminormSqC_def, gagliardoLIntegralC_ofReal, gagliardoSeminormSq_def]

/-- **Complex Fourier--Gagliardo equivalence**: for `[Nontrivial E]`, `0 < s < 1`, and any
`v ∈ L²(E; ℂ)`,
`gagliardoLIntegralC s v = gagliardoConst E s * ∫⁻ ξ, (2π‖ξ‖)^{2s} ‖(𝓕 v) ξ‖ₑ²`. -/
theorem gagliardoLIntegralC_eq_mul_fourier [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (v : Lp ℂ 2 (volume : Measure E)) :
    gagliardoLIntegralC s v =
      gagliardoConst E s *
        ∫⁻ ξ : E, ENNReal.ofReal ((2 * π * ‖ξ‖) ^ (2 * s)) * ‖(𝓕 v) ξ‖ₑ ^ 2 := by
  set F : Lp ℂ 2 (volume : Measure E) := 𝓕 v
  have hzero_ae : ∀ᵐ h : E ∂volume, h ≠ 0 := by
    rw [ae_iff]; simp
  have hstep1 : gagliardoLIntegralC s v =
      ∫⁻ h : E, ∫⁻ ξ : E,
        ‖h‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) *
          (ENNReal.ofReal (4 * Real.sin (π * ⟪h, ξ⟫_ℝ) ^ 2) * ‖F ξ‖ₑ ^ 2) := by
    rw [gagliardoLIntegralC_def]
    refine lintegral_congr_ae (hzero_ae.mono fun h hh ↦ ?_)
    dsimp only
    rw [lintegral_enorm_sub_sq_eq_fourierC v h,
      ← lintegral_const_mul' _ _ (by simp [eNorm_ne_zero.mpr hh])]
  have hmeas : AEMeasurable
      (Function.uncurry fun h ξ : E ↦
        ‖h‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) *
          (ENNReal.ofReal (4 * Real.sin (π * ⟪h, ξ⟫_ℝ) ^ 2) * ‖F ξ‖ₑ ^ 2))
      (volume.prod volume) := by
    have hm1 : AEMeasurable (fun p : E × E ↦ ‖p.1‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)))
        (volume.prod volume) := (by fun_prop : Measurable _).aemeasurable
    have hm2 : AEMeasurable
        (fun p : E × E ↦ ENNReal.ofReal (4 * Real.sin (π * ⟪p.1, p.2⟫_ℝ) ^ 2))
        (volume.prod volume) := (by fun_prop : Measurable _).aemeasurable
    have hm3 : AEMeasurable (fun p : E × E ↦ ‖F p.2‖ₑ ^ 2) (volume.prod volume) :=
      (((Lp.aestronglyMeasurable F).eNorm.pow_const 2).comp_snd)
    exact hm1.mul (hm2.mul hm3)
  rw [hstep1, lintegral_lintegral_swap hmeas]
  have hinner : ∀ ξ : E,
      (∫⁻ h : E, ‖h‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) *
          (ENNReal.ofReal (4 * Real.sin (π * ⟪h, ξ⟫_ℝ) ^ 2) * ‖F ξ‖ₑ ^ 2)) =
        gagliardoConst E s * (ENNReal.ofReal ((2 * π * ‖ξ‖) ^ (2 * s)) * ‖F ξ‖ₑ ^ 2) := by
    intro ξ
    have hmul : ∀ h : E,
        ‖h‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) *
          (ENNReal.ofReal (4 * Real.sin (π * ⟪h, ξ⟫_ℝ) ^ 2) * ‖F ξ‖ₑ ^ 2) =
        (‖h‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) *
          ENNReal.ofReal (4 * Real.sin (π * ⟪h, ξ⟫_ℝ) ^ 2)) * ‖F ξ‖ₑ ^ 2 := fun h ↦ by
      rw [mul_assoc]
    simp_rw [hmul, lintegral_mul_const' _ _ (ENNReal.pow_ne_top eNorm_ne_top)]
    by_cases hξ : ξ = 0
    · subst hξ
      simp [Real.zero_rpow (by linarith : (2 * s : ℝ) ≠ 0)]
    · set r : ℝ := ‖ξ‖
      have hr : 0 < r := norm_pos_iff.mpr hξ
      set e : E := r⁻¹ • ξ
      have he : ‖e‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), inv_mul_cancel₀ hr.ne']
      have hchange :
          (∫⁻ h : E, ‖h‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) *
              ENNReal.ofReal (4 * Real.sin (π * ⟪h, ξ⟫_ℝ) ^ 2)) =
            ENNReal.ofReal (r ^ (2 * s)) *
              ∫⁻ u : E, ‖u‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) *
                ENNReal.ofReal (4 * Real.sin (π * ⟪u, e⟫_ℝ) ^ 2) := by
        have hmf : Measurable fun h : E ↦
            ‖h‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) *
              ENNReal.ofReal (4 * Real.sin (π * ⟪h, ξ⟫_ℝ) ^ 2) := by fun_prop
        have hmap := Measure.map_addHaar_smul (volume : Measure E) (inv_ne_zero hr.ne')
        have hsc : (∫⁻ y : E,
            ‖r⁻¹ • y‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) *
              ENNReal.ofReal (4 * Real.sin (π * ⟪r⁻¹ • y, ξ⟫_ℝ) ^ 2)) =
            ENNReal.ofReal (r ^ Module.finrank ℝ E) *
              ∫⁻ h : E, ‖h‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) *
                ENNReal.ofReal (4 * Real.sin (π * ⟪h, ξ⟫_ℝ) ^ 2) := by
          have hl := lintegral_map hmf (measurable_const_smul r⁻¹) (μ := (volume : Measure E))
          rw [hmap, lintegral_smul_measure] at hl
          have habs : |((r⁻¹) ^ Module.finrank ℝ E)⁻¹| = r ^ Module.finrank ℝ E := by
            rw [inv_pow, inv_inv, abs_of_pos (pow_pos hr _)]
          rw [habs] at hl
          exact hl.symm
        have hpt : ∀ y : E,
            ‖r⁻¹ • y‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) *
              ENNReal.ofReal (4 * Real.sin (π * ⟪r⁻¹ • y, ξ⟫_ℝ) ^ 2) =
            ENNReal.ofReal (r ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) *
              (‖y‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) *
                ENNReal.ofReal (4 * Real.sin (π * ⟪y, e⟫_ℝ) ^ 2)) := fun y ↦ by
          by_cases hy : y = 0
          · subst hy; simp
          have hinner_eq : ⟪r⁻¹ • y, ξ⟫_ℝ = ⟪y, e⟫_ℝ := by
            simp only [e, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
          rw [hinner_eq, ← mul_assoc]
          congr 1
          rw [← ofReal_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
            ENNReal.ofReal_mul (inv_nonneg.mpr hr.le),
            ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
            ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hr),
            Real.inv_rpow hr.le, ← Real.rpow_neg hr.le, neg_neg, ofReal_norm]
        simp_rw [hpt, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hsc
        have hsplit : ENNReal.ofReal (r ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) =
            ENNReal.ofReal (r ^ Module.finrank ℝ E) * ENNReal.ofReal (r ^ (2 * s)) := by
          rw [← ENNReal.ofReal_mul (pow_nonneg hr.le _), Real.rpow_add hr, Real.rpow_natCast]
        rw [hsplit, mul_assoc] at hsc
        have hfac0 : ENNReal.ofReal (r ^ Module.finrank ℝ E) ≠ 0 :=
          (ENNReal.ofReal_pos.mpr (pow_pos hr _)).ne'
        exact (ENNReal.mul_right_inj hfac0 ENNReal.ofReal_ne_top).mp hsc.symm
      rw [hchange, gagliardoConst_eq he]
      have hconst : ENNReal.ofReal (r ^ (2 * s)) =
          ENNReal.ofReal ((2 * π) ^ (-(2 * s))) * ENNReal.ofReal ((2 * π * r) ^ (2 * s)) := by
        rw [← ENNReal.ofReal_mul (by positivity), Real.mul_rpow (by positivity) hr.le,
          ← mul_assoc, ← Real.rpow_add (by positivity : (0 : ℝ) < 2 * π), neg_add_cancel,
          Real.rpow_zero, one_mul]
      rw [hconst]
      ac_rfl
  simp_rw [hinner]
  rw [lintegral_const_mul' _ _ (gagliardoConst_ne_top hs₀ hs₁)]

end ComplexGagliardo

/-! ### Gagliardo Bilinear Form and Fractional Laplacian Identity -/

section BilinearAndLaplacian

/-- Bochner double-integral Gagliardo bilinear form on `RealFracSobolev E s`:
`B_s(u, v) = ∫ h, ‖h‖^{-(dim E + 2s)} ∫ x, (u(x + h) - u(x)) (v(x + h) - v(x)) dx dh`. -/
def gagliardoBilinearForm (s : ℝ) (u v : PaperLib.RealFracSobolev E s) : ℝ :=
  ∫ h : E, ‖h‖ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) *
    ∫ x : E, (u (x + h) - u x) * (v (x + h) - v x)

/-- Definitional formula for `gagliardoBilinearForm`. -/
theorem gagliardoBilinearForm_def (s : ℝ) (u v : PaperLib.RealFracSobolev E s) :
    gagliardoBilinearForm s u v =
      ∫ h : E, ‖h‖ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) *
        ∫ x : E, (u (x + h) - u x) * (v (x + h) - v x) := by
  rfl

private theorem integrable_diff_sq_of_memLp (v : Lp ℝ 2 (volume : Measure E)) (h : E) :
    Integrable (fun x : E ↦ (v (x + h) - v x) ^ 2) volume := by
  have h1 : MemLp (fun x : E ↦ v (x + h)) 2 volume :=
    (Lp.memLp v).comp_measurePreserving (measurePreserving_add_right volume h)
  have h2 : MemLp (fun x : E ↦ v (x + h) - v x) 2 volume := h1.sub (Lp.memLp v)
  simpa [Real.norm_eq_abs, sq_abs] using h2.integrable_sq

private theorem integral_diff_sq_eq_toReal_lintegral (v : Lp ℝ 2 (volume : Measure E)) (h : E) :
    (∫ x : E, (v (x + h) - v x) ^ 2) = (∫⁻ x : E, ‖v (x + h) - v x‖ₑ ^ 2).toReal := by
  have hint := integrable_diff_sq_of_memLp v h
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
    hint.aestronglyMeasurable]
  congr 1
  refine lintegral_congr fun x ↦ ?_
  rw [← sq_abs (v (x + h) - v x), ENNReal.ofReal_pow (abs_nonneg _), ← Real.norm_eq_abs,
    ofReal_norm]

private theorem integrable_gagliardo_outer [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (u : PaperLib.RealFracSobolev E s) :
    Integrable (fun h : E ↦ ‖h‖ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) *
      ∫ x : E, (u (x + h) - u x) ^ 2) volume := by
  have hmeas_inner : AEMeasurable
      (fun h : E ↦ ∫⁻ x : E, ‖u.toLp (x + h) - u.toLp x‖ₑ ^ 2) volume := by
    have heq : (fun h : E ↦ ∫⁻ x : E, ‖u.toLp (x + h) - u.toLp x‖ₑ ^ 2) =
        fun h : E ↦ ∫⁻ ξ : E, ENNReal.ofReal (4 * Real.sin (π * ⟪h, ξ⟫_ℝ) ^ 2) *
          ‖(𝓕 (Complex.ofRealCLM.compLp u.toLp) : Lp ℂ 2 (volume : Measure E)) ξ‖ₑ ^ 2 :=
      funext fun h ↦ lintegral_enorm_sub_sq_eq_fourier u.toLp h
    rw [heq]
    have hprod : AEMeasurable
        (Function.uncurry fun h ξ : E ↦
          ENNReal.ofReal (4 * Real.sin (π * ⟪h, ξ⟫_ℝ) ^ 2) *
            ‖(𝓕 (Complex.ofRealCLM.compLp u.toLp) : Lp ℂ 2 (volume : Measure E)) ξ‖ₑ ^ 2)
        (volume.prod volume) := by
      have hm1 : AEMeasurable
          (fun p : E × E ↦ ENNReal.ofReal (4 * Real.sin (π * ⟪p.1, p.2⟫_ℝ) ^ 2))
          (volume.prod volume) := (by fun_prop : Measurable _).aemeasurable
      have hm2 : AEMeasurable
          (fun p : E × E ↦
            ‖(𝓕 (Complex.ofRealCLM.compLp u.toLp) : Lp ℂ 2 (volume : Measure E)) p.2‖ₑ ^ 2)
          (volume.prod volume) :=
        ((Lp.aestronglyMeasurable _).eNorm.pow_const 2).comp_snd
      exact hm1.mul hm2
    exact hprod.lintegral_prod_right'
  have haesm : AEStronglyMeasurable
      (fun h : E ↦ ‖h‖ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) *
        ∫ x : E, (u (x + h) - u x) ^ 2) volume := by
    have heq : (fun h : E ↦ ‖h‖ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) *
        ∫ x : E, (u (x + h) - u x) ^ 2) =
        fun h : E ↦ ‖h‖ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) *
          (∫⁻ x : E, ‖u.toLp (x + h) - u.toLp x‖ₑ ^ 2).toReal :=
      funext fun h ↦ congrArg _ (integral_diff_sq_eq_toReal_lintegral u.toLp h)
    rw [heq]
    exact ((by fun_prop : Measurable fun h : E ↦
      ‖h‖ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s))).aemeasurable.mul
      hmeas_inner.ennreal_toReal).aestronglyMeasurable
  refine ⟨haesm, ?_⟩
  rw [HasFiniteIntegral]
  have hlt : gagliardoLIntegral s u.toLp < ⊤ := (gagliardoLIntegral_ne_top hs₀ hs₁ u).lt_top
  refine lt_of_le_of_lt ?_ hlt
  rw [gagliardoLIntegral_def]
  refine lintegral_mono_ae ?_
  have hzero_ae : ∀ᵐ h : E ∂volume, h ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [hzero_ae] with h hh
  have hnn_int : 0 ≤ ∫ x : E, (u (x + h) - u x) ^ 2 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hnn_w : 0 ≤ ‖h‖ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) :=
    Real.rpow_nonneg (norm_nonneg h) _
  rw [← ofReal_norm, Real.norm_of_nonneg (mul_nonneg hnn_w hnn_int),
    ENNReal.ofReal_mul hnn_w,
    ← ENNReal.ofReal_rpow_of_pos (norm_pos_iff.mpr hh), ofReal_norm,
    integral_diff_sq_eq_toReal_lintegral u.toLp h]
  exact mul_le_mul_of_nonneg_left ENNReal.ofReal_toReal_le (zero_le)

private theorem gagliardoBilinearForm_self_aux [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (u : PaperLib.RealFracSobolev E s) :
    gagliardoBilinearForm s u u = gagliardoSeminormSq s u := by
  have hint := integrable_gagliardo_outer hs₀ hs₁ u
  have hsq : gagliardoBilinearForm s u u =
      ∫ h : E, ‖h‖ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) *
        ∫ x : E, (u (x + h) - u x) ^ 2 := by
    rw [gagliardoBilinearForm_def]
    refine integral_congr_ae (.of_forall fun h ↦ ?_)
    dsimp only
    congr 1; refine integral_congr_ae (.of_forall fun x ↦ ?_); ring
  rw [hsq, integral_eq_lintegral_of_nonneg_ae (.of_forall fun h ↦
      mul_nonneg (Real.rpow_nonneg (norm_nonneg h) _) (integral_nonneg fun _ ↦ sq_nonneg _))
    hint.aestronglyMeasurable, gagliardoSeminormSq_def, gagliardoLIntegral_def]
  congr 1
  have hzero_ae : ∀ᵐ h : E ∂volume, h ≠ 0 := by rw [ae_iff]; simp
  refine lintegral_congr_ae (hzero_ae.mono fun h hh ↦ ?_)
  dsimp only
  have hnn_w : 0 ≤ ‖h‖ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) :=
    Real.rpow_nonneg (norm_nonneg h) _
  have hfin : (∫⁻ x : E, ‖u.toLp (x + h) - u.toLp x‖ₑ ^ 2) ≠ ⊤ := by
    have h1 := integrable_diff_sq_of_memLp u.toLp h
    have h2 : (∫⁻ x : E, ‖u.toLp (x + h) - u.toLp x‖ₑ ^ 2) =
        ENNReal.ofReal (∫ x : E, (u.toLp (x + h) - u.toLp x) ^ 2) := by
      rw [ofReal_integral_eq_lintegral_ofReal h1 (.of_forall fun _ ↦ sq_nonneg _)]
      refine lintegral_congr fun x ↦ ?_
      rw [← sq_abs (u.toLp (x + h) - u.toLp x), ENNReal.ofReal_pow (abs_nonneg _),
        ← Real.norm_eq_abs, ofReal_norm]
    rw [h2]
    exact ENNReal.ofReal_ne_top
  rw [ENNReal.ofReal_mul hnn_w, ← ENNReal.ofReal_rpow_of_pos (norm_pos_iff.mpr hh), ofReal_norm,
    integral_diff_sq_eq_toReal_lintegral u.toLp h, ENNReal.ofReal_toReal hfin]

/-- Exact identity connecting the Bochner Gagliardo bilinear form with `fracDirichletForm`:
`gagliardoBilinearForm s u v = gagliardoConstReal E s * u.fracDirichletForm v`. -/
theorem gagliardoBilinearForm_eq_mul_fracDirichletForm [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (u v : PaperLib.RealFracSobolev E s) :
    gagliardoBilinearForm s u v = gagliardoConstReal E s * u.fracDirichletForm v := by
  have hpol_inner : ∀ h : E,
      (∫ x : E, (u (x + h) - u x) * (v (x + h) - v x)) =
        (4 : ℝ)⁻¹ * (∫ x : E, ((u + v) (x + h) - (u + v) x) ^ 2) -
          (4 : ℝ)⁻¹ * (∫ x : E, ((u - v) (x + h) - (u - v) x) ^ 2) := by
    intro h
    have hadd_ae : (fun x : E ↦ ((u + v) (x + h) - (u + v) x) ^ 2) =ᵐ[volume]
        fun x : E ↦ ((u (x + h) - u x) + (v (x + h) - v x)) ^ 2 := by
      filter_upwards [Lp.coeFn_add u.toLp v.toLp,
        (measurePreserving_add_right volume h).quasiMeasurePreserving.ae_eq_comp
          (Lp.coeFn_add u.toLp v.toLp)] with x hx hxh
      simp only [Function.comp_apply, Pi.add_apply] at hx hxh
      change ((u + v).toLp (x + h) - (u + v).toLp x) ^ 2 = _
      rw [toLp_add, hxh, hx]; ring
    have hsub_ae : (fun x : E ↦ ((u - v) (x + h) - (u - v) x) ^ 2) =ᵐ[volume]
        fun x : E ↦ ((u (x + h) - u x) - (v (x + h) - v x)) ^ 2 := by
      filter_upwards [Lp.coeFn_sub u.toLp v.toLp,
        (measurePreserving_add_right volume h).quasiMeasurePreserving.ae_eq_comp
          (Lp.coeFn_sub u.toLp v.toLp)] with x hx hxh
      simp only [Function.comp_apply, Pi.sub_apply] at hx hxh
      change ((u - v).toLp (x + h) - (u - v).toLp x) ^ 2 = _
      rw [toLp_sub, hxh, hx]; ring
    have hi1 : Integrable (fun x : E ↦ ((u (x + h) - u x) + (v (x + h) - v x)) ^ 2) volume :=
      (integrable_diff_sq_of_memLp (u + v).toLp h).congr hadd_ae
    have hi2 : Integrable (fun x : E ↦ ((u (x + h) - u x) - (v (x + h) - v x)) ^ 2) volume :=
      (integrable_diff_sq_of_memLp (u - v).toLp h).congr hsub_ae
    rw [integral_congr_ae hadd_ae, integral_congr_ae hsub_ae, ← integral_const_mul,
      ← integral_const_mul, ← integral_sub (hi1.const_mul _) (hi2.const_mul _)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    ring
  have hint_add := integrable_gagliardo_outer hs₀ hs₁ (u + v)
  have hint_sub := integrable_gagliardo_outer hs₀ hs₁ (u - v)
  have hpol : gagliardoBilinearForm s u v =
      (4 : ℝ)⁻¹ * gagliardoBilinearForm s (u + v) (u + v) -
        (4 : ℝ)⁻¹ * gagliardoBilinearForm s (u - v) (u - v) := by
    rw [gagliardoBilinearForm_def, gagliardoBilinearForm_def, gagliardoBilinearForm_def]
    have hre1 : (∫ h : E, ‖h‖ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) *
        ∫ x : E, ((u + v) (x + h) - (u + v) x) * ((u + v) (x + h) - (u + v) x)) =
        ∫ h : E, ‖h‖ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) *
          ∫ x : E, ((u + v) (x + h) - (u + v) x) ^ 2 := by
      refine integral_congr_ae (.of_forall fun h ↦ ?_)
      dsimp only
      congr 1; refine integral_congr_ae (.of_forall fun x ↦ ?_); ring
    have hre2 : (∫ h : E, ‖h‖ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) *
        ∫ x : E, ((u - v) (x + h) - (u - v) x) * ((u - v) (x + h) - (u - v) x)) =
        ∫ h : E, ‖h‖ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) *
          ∫ x : E, ((u - v) (x + h) - (u - v) x) ^ 2 := by
      refine integral_congr_ae (.of_forall fun h ↦ ?_)
      dsimp only
      congr 1; refine integral_congr_ae (.of_forall fun x ↦ ?_); ring
    rw [hre1, hre2, ← integral_const_mul, ← integral_const_mul,
      ← integral_sub (hint_add.const_mul _) (hint_sub.const_mul _)]
    refine integral_congr_ae (.of_forall fun h ↦ ?_)
    dsimp only
    rw [hpol_inner h]; ring
  rw [hpol, gagliardoBilinearForm_self_aux hs₀ hs₁ (u + v),
    gagliardoBilinearForm_self_aux hs₀ hs₁ (u - v),
    gagliardoSeminormSq_eq_mul_fracSeminormSq hs₀ hs₁ (u + v),
    gagliardoSeminormSq_eq_mul_fracSeminormSq hs₀ hs₁ (u - v),
    fracSeminormSq_def, fracSeminormSq_def,
    fracDirichletForm_add_left, fracDirichletForm_add_right, fracDirichletForm_add_right,
    fracDirichletForm_sub_left, fracDirichletForm_sub_right, fracDirichletForm_sub_right,
    fracDirichletForm_symm v u]
  ring

/-- Diagonal specialization: `gagliardoBilinearForm s u u = gagliardoSeminormSq s u`. -/
@[simp]
theorem gagliardoBilinearForm_self [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (u : PaperLib.RealFracSobolev E s) :
    gagliardoBilinearForm s u u = gagliardoSeminormSq s u := by
  rw [gagliardoBilinearForm_eq_mul_fracDirichletForm hs₀ hs₁ u u,
    gagliardoSeminormSq_eq_mul_fracSeminormSq hs₀ hs₁ u, fracSeminormSq_def]

/-- Symmetry of `gagliardoBilinearForm`. -/
theorem gagliardoBilinearForm_symm [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (u v : PaperLib.RealFracSobolev E s) :
    gagliardoBilinearForm s u v = gagliardoBilinearForm s v u := by
  rw [gagliardoBilinearForm_eq_mul_fracDirichletForm hs₀ hs₁,
    gagliardoBilinearForm_eq_mul_fracDirichletForm hs₀ hs₁, fracDirichletForm_symm]

/-- Left zero law for `gagliardoBilinearForm`. -/
@[simp]
theorem gagliardoBilinearForm_zero_left [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (v : PaperLib.RealFracSobolev E s) :
    gagliardoBilinearForm s 0 v = 0 := by
  rw [gagliardoBilinearForm_eq_mul_fracDirichletForm hs₀ hs₁, fracDirichletForm_zero_left, mul_zero]

/-- Right zero law for `gagliardoBilinearForm`. -/
@[simp]
theorem gagliardoBilinearForm_zero_right [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (u : PaperLib.RealFracSobolev E s) :
    gagliardoBilinearForm s u 0 = 0 := by
  rw [gagliardoBilinearForm_eq_mul_fracDirichletForm hs₀ hs₁, fracDirichletForm_zero_right,
    mul_zero]

/-- Left additivity of `gagliardoBilinearForm`. -/
theorem gagliardoBilinearForm_add_left [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (u v w : PaperLib.RealFracSobolev E s) :
    gagliardoBilinearForm s (u + v) w =
      gagliardoBilinearForm s u w + gagliardoBilinearForm s v w := by
  rw [gagliardoBilinearForm_eq_mul_fracDirichletForm hs₀ hs₁,
    gagliardoBilinearForm_eq_mul_fracDirichletForm hs₀ hs₁,
    gagliardoBilinearForm_eq_mul_fracDirichletForm hs₀ hs₁,
    fracDirichletForm_add_left, mul_add]

/-- Right additivity of `gagliardoBilinearForm`. -/
theorem gagliardoBilinearForm_add_right [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (u v w : PaperLib.RealFracSobolev E s) :
    gagliardoBilinearForm s u (v + w) =
      gagliardoBilinearForm s u v + gagliardoBilinearForm s u w := by
  rw [gagliardoBilinearForm_eq_mul_fracDirichletForm hs₀ hs₁,
    gagliardoBilinearForm_eq_mul_fracDirichletForm hs₀ hs₁,
    gagliardoBilinearForm_eq_mul_fracDirichletForm hs₀ hs₁,
    fracDirichletForm_add_right, mul_add]

/-- Left scalar linearity of `gagliardoBilinearForm`. -/
theorem gagliardoBilinearForm_smul_left [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (c : ℝ) (u v : PaperLib.RealFracSobolev E s) :
    gagliardoBilinearForm s (c • u) v = c * gagliardoBilinearForm s u v := by
  rw [gagliardoBilinearForm_eq_mul_fracDirichletForm hs₀ hs₁,
    gagliardoBilinearForm_eq_mul_fracDirichletForm hs₀ hs₁, fracDirichletForm_smul_left]
  ring

/-- Right scalar linearity of `gagliardoBilinearForm`. -/
theorem gagliardoBilinearForm_smul_right [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (c : ℝ) (u v : PaperLib.RealFracSobolev E s) :
    gagliardoBilinearForm s u (c • v) = c * gagliardoBilinearForm s u v := by
  rw [gagliardoBilinearForm_eq_mul_fracDirichletForm hs₀ hs₁,
    gagliardoBilinearForm_eq_mul_fracDirichletForm hs₀ hs₁, fracDirichletForm_smul_right]
  ring

/-- Cauchy--Schwarz inequality for `gagliardoBilinearForm`. -/
theorem abs_gagliardoBilinearForm_le [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (u v : PaperLib.RealFracSobolev E s) :
    |gagliardoBilinearForm s u v| ≤
      Real.sqrt (gagliardoSeminormSq s u) * Real.sqrt (gagliardoSeminormSq s v) := by
  have hc : 0 ≤ gagliardoConstReal E s := gagliardoConstReal_nonneg (E := E) s
  rw [gagliardoBilinearForm_eq_mul_fracDirichletForm hs₀ hs₁,
    gagliardoSeminormSq_eq_mul_fracSeminormSq hs₀ hs₁ u,
    gagliardoSeminormSq_eq_mul_fracSeminormSq hs₀ hs₁ v,
    abs_mul, abs_of_nonneg hc, Real.sqrt_mul hc, Real.sqrt_mul hc]
  calc gagliardoConstReal E s * |u.fracDirichletForm v|
      ≤ gagliardoConstReal E s * (Real.sqrt u.fracSeminormSq * Real.sqrt v.fracSeminormSq) :=
        mul_le_mul_of_nonneg_left (abs_fracDirichletForm_le u v) hc
    _ = (Real.sqrt (gagliardoConstReal E s) * Real.sqrt (gagliardoConstReal E s)) *
          (Real.sqrt u.fracSeminormSq * Real.sqrt v.fracSeminormSq) := by
        rw [Real.mul_self_sqrt hc]
    _ = Real.sqrt (gagliardoConstReal E s) * Real.sqrt u.fracSeminormSq *
          (Real.sqrt (gagliardoConstReal E s) * Real.sqrt v.fracSeminormSq) := by ring

/-- **Fractional Laplacian--Gagliardo energy identity**: for `[Nontrivial E]`, `0 < s < 1`,
`u : RealFracSobolev E s`, and any smooth compactly supported test function `φ : E → ℝ`,
`C(E, s) * ⟨(-Δ)^s u, φ⟩ = B_s(u, φ)`. -/
theorem fractionalLaplacian_inner_eq_gagliardo [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (u : PaperLib.RealFracSobolev E s)
    {φ : E → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    gagliardoConstReal E s * fracLaplacianPairing s u.toLp φ =
      gagliardoBilinearForm s u (ofCompactSupport hφ hc) := by
  rw [fracLaplacianPairing_eq_fracDirichletForm hs₀ hs₁ u hφ hc,
    gagliardoBilinearForm_eq_mul_fracDirichletForm hs₀ hs₁ u (ofCompactSupport hφ hc)]

/-- Divided form of the fractional Laplacian--Gagliardo pairing identity. -/
theorem fracLaplacianPairing_eq_div_gagliardoBilinearForm [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (u : PaperLib.RealFracSobolev E s)
    {φ : E → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    fracLaplacianPairing s u.toLp φ =
      gagliardoBilinearForm s u (ofCompactSupport hφ hc) / gagliardoConstReal E s := by
  have hcpos : gagliardoConstReal E s ≠ 0 := (gagliardoConstReal_pos hs₀ hs₁).ne'
  rw [← fractionalLaplacian_inner_eq_gagliardo hs₀ hs₁ u hφ hc, mul_div_cancel_left₀ _ hcpos]

end BilinearAndLaplacian

/-! ### Caffarelli--Silvestre Extension Energy Compatibility -/

section CaffarelliSilvestreBridge

/-- **Caffarelli--Silvestre--Gagliardo energy compatibility**: for `[Nontrivial E]`, `0 < s < 1`,
and `u : RealFracSobolev E s`,
`C(E, s) * E_{CS}(u) = d_s * [u]_{H^s}^2`. -/
theorem caffarelliSilvestre_energy_eq_fractional [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (u : PaperLib.RealFracSobolev E s) :
    gagliardoConstReal E s * csExtensionEnergy s u =
      caffarelliSilvestreConst s * gagliardoSeminormSq s u := by
  rw [csExtensionEnergy_eq_mul_fracSeminormSq hs₀ hs₁ u,
    gagliardoSeminormSq_eq_mul_fracSeminormSq hs₀ hs₁ u]
  ring

/-- Divided form of the Caffarelli--Silvestre--Gagliardo energy identity. -/
theorem csExtensionEnergy_eq_const_mul_gagliardo [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (u : PaperLib.RealFracSobolev E s) :
    csExtensionEnergy s u =
      (caffarelliSilvestreConst s / gagliardoConstReal E s) * gagliardoSeminormSq s u := by
  have hcpos : gagliardoConstReal E s ≠ 0 := (gagliardoConstReal_pos hs₀ hs₁).ne'
  rw [div_mul_eq_mul_div, ← caffarelliSilvestre_energy_eq_fractional hs₀ hs₁ u,
    mul_div_cancel_left₀ _ hcpos]

/-- Bilinear Caffarelli--Silvestre--Gagliardo form compatibility. -/
theorem caffarelliSilvestre_form_eq_fractional [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (u v : PaperLib.RealFracSobolev E s) :
    gagliardoConstReal E s * csExtensionForm s u v =
      caffarelliSilvestreConst s * gagliardoBilinearForm s u v := by
  rw [csExtensionForm_eq_mul_fracDirichletForm hs₀ hs₁ u v,
    gagliardoBilinearForm_eq_mul_fracDirichletForm hs₀ hs₁ u v]
  ring

/-- At `s = 1 / 2` (harmonic Poisson extension), `C(E, 1/2) * E_{CS}(u) = [u]_{H^{1/2}}^2`. -/
theorem caffarelliSilvestre_energy_one_half_eq_gagliardo [Nontrivial E]
    (u : PaperLib.RealFracSobolev E (1 / 2)) :
    gagliardoConstReal E (1 / 2) * csExtensionEnergy (1 / 2) u =
      gagliardoSeminormSq (1 / 2) u := by
  have h := caffarelliSilvestre_energy_eq_fractional (E := E) (s := 1 / 2)
    (by norm_num) (by norm_num) u
  rwa [caffarelliSilvestreConst_one_half, one_mul] at h

end CaffarelliSilvestreBridge

/-! ### Monotone Scale Inclusion and Log-Convex Interpolation -/

section ScaleAndInterpolation

/-- Continuous linear scale inclusion `H^{s₂}(E) ↪ H^{s₁}(E)` for `0 ≤ s₁ ≤ s₂`. -/
def fractionalSobolevScaleInclusion {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (h : s₁ ≤ s₂) :
    PaperLib.RealFracSobolev E s₂ →L[ℝ] PaperLib.RealFracSobolev E s₁ :=
  PaperLib.RealFracSobolev.monoCLM hs₁ h

/-- Application of `fractionalSobolevScaleInclusion`. -/
theorem fractionalSobolevScaleInclusion_apply {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (h : s₁ ≤ s₂)
    (u : PaperLib.RealFracSobolev E s₂) :
    fractionalSobolevScaleInclusion hs₁ h u = PaperLib.RealFracSobolev.mono h u :=
  PaperLib.RealFracSobolev.monoCLM_apply hs₁ h u

/-- Underlying `L²` function is preserved by `fractionalSobolevScaleInclusion`. -/
@[simp]
theorem fractionalSobolevScaleInclusion_toLp {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (h : s₁ ≤ s₂)
    (u : PaperLib.RealFracSobolev E s₂) :
    (fractionalSobolevScaleInclusion hs₁ h u).toLp = u.toLp :=
  PaperLib.RealFracSobolev.monoCLM_toLp hs₁ h u

/-- Reflexivity (identity functoriality) of `fractionalSobolevScaleInclusion`. -/
@[simp]
theorem fractionalSobolevScaleInclusion_self {s : ℝ} (hs : 0 ≤ s)
    (u : PaperLib.RealFracSobolev E s) :
    fractionalSobolevScaleInclusion hs le_rfl u = u :=
  PaperLib.RealFracSobolev.ext (fractionalSobolevScaleInclusion_toLp hs le_rfl u)

/-- Composition functoriality of `fractionalSobolevScaleInclusion`. -/
theorem fractionalSobolevScaleInclusion_comp {s₁ s₂ s₃ : ℝ} (hs₁ : 0 ≤ s₁)
    (h₁₂ : s₁ ≤ s₂) (h₂₃ : s₂ ≤ s₃) (u : PaperLib.RealFracSobolev E s₃) :
    fractionalSobolevScaleInclusion hs₁ h₁₂
        (fractionalSobolevScaleInclusion (hs₁.trans h₁₂) h₂₃ u) =
      fractionalSobolevScaleInclusion hs₁ (h₁₂.trans h₂₃) u := by
  exact PaperLib.RealFracSobolev.ext (by simp)

/-- Injectivity of `fractionalSobolevScaleInclusion`. -/
theorem fractionalSobolevScaleInclusion_injective {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (h : s₁ ≤ s₂) :
    Function.Injective (fractionalSobolevScaleInclusion (E := E) hs₁ h) := by
  intro u v huv
  have hlp := congrArg PaperLib.RealFracSobolev.toLp huv
  exact PaperLib.RealFracSobolev.ext (by simpa using hlp)

/-- Norm bound for `fractionalSobolevScaleInclusion`: `‖mono u‖ ≤ √2 * ‖u‖`. -/
theorem norm_fractionalSobolevScaleInclusion_le {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (h : s₁ ≤ s₂)
    (u : PaperLib.RealFracSobolev E s₂) :
    ‖fractionalSobolevScaleInclusion hs₁ h u‖ ≤ Real.sqrt 2 * ‖u‖ := by
  rw [fractionalSobolevScaleInclusion_apply]
  exact norm_mono_le hs₁ h u

/-- Pointwise Fourier-multiplier comparison: for `0 ≤ s₁ ≤ s₂` and `t ≥ 0`,
`t^{2s₁} ≤ 1 + t^{2s₂}`. -/
private theorem rpow_two_mul_le_one_add_rpow {s₁ s₂ t : ℝ} (hs₁ : 0 ≤ s₁) (h : s₁ ≤ s₂)
    (ht : 0 ≤ t) :
    t ^ (2 * s₁) ≤ 1 + t ^ (2 * s₂) := by
  by_cases h1 : t ≤ 1
  · calc t ^ (2 * s₁) ≤ 1 ^ (2 * s₁) :=
          Real.rpow_le_rpow ht h1 (by linarith)
      _ = 1 := Real.one_rpow _
      _ ≤ 1 + t ^ (2 * s₂) := by linarith [Real.rpow_nonneg ht (2 * s₂)]
  · push Not at h1
    calc t ^ (2 * s₁) ≤ t ^ (2 * s₂) :=
          Real.rpow_le_rpow_of_exponent_le h1.le (by linarith)
      _ ≤ 1 + t ^ (2 * s₂) := by linarith

private theorem norm_sq_eq_integral_norm_sq_complex (f : Lp ℂ 2 (volume : Measure E)) :
    ‖f‖ ^ 2 = ∫ ξ : E, ‖f ξ‖ ^ 2 := by
  have hre : (⟪f, f⟫_ℂ).re = ‖f‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ) f]
    norm_cast
  rw [← hre, L2.inner_def]
  have h1 : ∫ ξ : E, ⟪f ξ, f ξ⟫_ℂ = ∫ ξ : E, ((‖f ξ‖ ^ 2 : ℝ) : ℂ) := by
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (f ξ)]
    norm_cast
  rw [h1, integral_complex_ofReal, Complex.ofReal_re]

/-- Sharp homogeneous seminorm control under scale inclusion: for `0 ≤ s₁ ≤ s₂`,
`fracSeminormSq (mono u) ≤ ‖u‖²`. -/
theorem fracSeminormSq_scale_inclusion_le {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (h : s₁ ≤ s₂)
    (u : PaperLib.RealFracSobolev E s₂) :
    (fractionalSobolevScaleInclusion hs₁ h u).fracSeminormSq ≤ ‖u‖ ^ 2 := by
  have hs₂ : 0 ≤ s₂ := hs₁.trans h
  rw [fracSeminormSq_eq_integral hs₁, norm_sq_eq, fracSeminormSq_eq_integral hs₂]
  have hf_eq : (fractionalSobolevScaleInclusion hs₁ h u).fourierLp = u.fourierLp := by
    rw [fourierLp_def, fourierLp_def, fractionalSobolevScaleInclusion_toLp]
  rw [hf_eq]
  have hint_l2 : Integrable (fun ξ : E ↦ ‖u.fourierLp ξ‖ ^ 2) volume :=
    (Lp.memLp u.fourierLp).norm.integrable_sq
  have hint_s₂ : Integrable (fun ξ : E ↦ (2 * π * ‖ξ‖) ^ (2 * s₂) * ‖u.fourierLp ξ‖ ^ 2)
      volume := by
    refine ((Lp.memLp u.weightedFourier).norm.integrable_sq).congr ?_
    filter_upwards [weightedFourier_ae hs₂ u] with ξ hξ
    rw [hξ, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity)]
    congr 2; ring
  have hint_s₁ : Integrable (fun ξ : E ↦ (2 * π * ‖ξ‖) ^ (2 * s₁) * ‖u.fourierLp ξ‖ ^ 2)
      volume := by
    refine ((Lp.memLp
      (fractionalSobolevScaleInclusion hs₁ h u).weightedFourier).norm.integrable_sq).congr ?_
    filter_upwards [weightedFourier_ae hs₁ (fractionalSobolevScaleInclusion hs₁ h u)] with ξ hξ
    rw [hξ, hf_eq, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity)]
    congr 2; ring
  have hl2_eq : ‖u.toLp‖ ^ 2 = ∫ ξ : E, ‖u.fourierLp ξ‖ ^ 2 := by
    have hnorm : ‖u.toLp‖ = ‖u.fourierLp‖ := by
      rw [fourierLp_def, Lp.norm_fourier_eq]
      rw [Lp.norm_def, Lp.norm_def]
      congr 1
      refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
      filter_upwards [Complex.ofRealCLM.coeFn_compLp u.toLp] with x hx
      simp [hx]
    rw [hnorm, norm_sq_eq_integral_norm_sq_complex]
  rw [hl2_eq, ← integral_add hint_s₂ hint_l2]
  refine integral_mono hint_s₁ (hint_s₂.add hint_l2) fun ξ ↦ ?_
  have hpt := rpow_two_mul_le_one_add_rpow hs₁ h (by positivity : 0 ≤ 2 * π * ‖ξ‖)
  nlinarith [sq_nonneg ‖u.fourierLp ξ‖]

/-- **Monotone fractional Sobolev scale inclusion**: for `0 ≤ s₁ ≤ s₂`,
`fractionalSobolevScaleInclusion hs₁ h : H^{s₂}(E) →L[ℝ] H^{s₁}(E)` is injective, preserves
underlying `L²` functions, and satisfies `‖ι u‖ ≤ √2 * ‖u‖` and `‖ι u‖_{\dot H^{s₁}}² ≤ ‖u‖²`. -/
theorem fractionalSobolev_scale_inclusion {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (h : s₁ ≤ s₂) :
    Function.Injective (fractionalSobolevScaleInclusion (E := E) hs₁ h) ∧
      ∀ u : PaperLib.RealFracSobolev E s₂,
        (fractionalSobolevScaleInclusion hs₁ h u).toLp = u.toLp ∧
        ‖fractionalSobolevScaleInclusion hs₁ h u‖ ≤ Real.sqrt 2 * ‖u‖ ∧
        (fractionalSobolevScaleInclusion hs₁ h u).fracSeminormSq ≤ ‖u‖ ^ 2 :=
  ⟨fractionalSobolevScaleInclusion_injective hs₁ h, fun u ↦
    ⟨fractionalSobolevScaleInclusion_toLp hs₁ h u,
     norm_fractionalSobolevScaleInclusion_le hs₁ h u,
     fracSeminormSq_scale_inclusion_le hs₁ h u⟩⟩

/-- Gagliardo seminorm bound under scale inclusion for `0 < s₁ < 1` and `s₁ ≤ s₂`. -/
theorem gagliardoSeminormSq_scale_inclusion_le [Nontrivial E] {s₁ s₂ : ℝ}
    (hs₁ : 0 < s₁) (hs₁' : s₁ < 1) (h : s₁ ≤ s₂) (u : PaperLib.RealFracSobolev E s₂) :
    gagliardoSeminormSq s₁ (fractionalSobolevScaleInclusion hs₁.le h u) ≤
      gagliardoConstReal E s₁ * ‖u‖ ^ 2 := by
  rw [gagliardoSeminormSq_eq_mul_fracSeminormSq hs₁ hs₁']
  exact mul_le_mul_of_nonneg_left (fracSeminormSq_scale_inclusion_le hs₁.le h u)
    (gagliardoConstReal_nonneg (E := E) s₁)

private theorem integrable_fourier_weight_sq {s : ℝ} (hs : 0 ≤ s)
    (u : PaperLib.RealFracSobolev E s) :
    Integrable (fun ξ : E ↦ (2 * π * ‖ξ‖) ^ (2 * s) * ‖u.fourierLp ξ‖ ^ 2) volume := by
  refine ((Lp.memLp u.weightedFourier).norm.integrable_sq).congr ?_
  filter_upwards [weightedFourier_ae hs u] with ξ hξ
  rw [hξ, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, ← Real.rpow_natCast,
    ← Real.rpow_mul (by positivity)]
  congr 2; ring

private theorem memLp_rpow_inv_of_integrable {f : E → ℝ} {r : ℝ} (hr0 : 0 < r)
    (hf_nn : ∀ ξ, 0 ≤ f ξ) (hf : Integrable f volume) :
    MemLp (fun ξ : E ↦ (f ξ) ^ r) (ENNReal.ofReal r⁻¹) volume := by
  have hp_pos : 0 < r⁻¹ := inv_pos.mpr hr0
  have hp_ne0 : ENNReal.ofReal r⁻¹ ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have haesm : AEStronglyMeasurable (fun ξ : E ↦ (f ξ) ^ r) volume :=
    (hf.aestronglyMeasurable.aemeasurable.pow_const r).aestronglyMeasurable
  rw [MemLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top haesm,
    ENNReal.toReal_ofReal hp_pos.le]
  have hint_eq : (∫⁻ ξ : E, ‖(f ξ) ^ r‖ₑ ^ r⁻¹) = ∫⁻ ξ : E, ‖f ξ‖ₑ := by
    refine lintegral_congr fun ξ ↦ ?_
    rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg (hf_nn ξ) _),
      ← ofReal_norm, Real.norm_of_nonneg (hf_nn ξ)]
    by_cases h0 : f ξ = 0
    · rw [h0, Real.zero_rpow hr0.ne', ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hp_pos]
    · have hpos : 0 < f ξ := lt_of_le_of_ne (hf_nn ξ) (Ne.symm h0)
      rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hpos r),
        ← Real.rpow_mul hpos.le, mul_inv_cancel₀ hr0.ne', Real.rpow_one]
  rw [hint_eq]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hf.2.ne

/-- **Log-convex Fourier interpolation**: for `0 ≤ s₀ ≤ s₁`, `θ ∈ [0, 1]`, and
`s = (1 - θ) s₀ + θ s₁`,
`fracSeminormSq (mono u) ≤ (fracSeminormSq (mono u))^(1 - θ) * (fracSeminormSq u)^θ`. -/
theorem fracSeminormSq_logConvex_interpolation {s₀ s₁ θ : ℝ}
    (hs₀ : 0 ≤ s₀) (h₀₁ : s₀ ≤ s₁) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (u : PaperLib.RealFracSobolev E s₁) :
    let s := (1 - θ) * s₀ + θ * s₁
    (PaperLib.RealFracSobolev.mono (by nlinarith : s ≤ s₁) u).fracSeminormSq ≤
      (PaperLib.RealFracSobolev.mono h₀₁ u).fracSeminormSq ^ (1 - θ) *
        u.fracSeminormSq ^ θ := by
  intro s
  have hs_nn : 0 ≤ s := by dsimp only [s]; nlinarith
  have hs_le : s ≤ s₁ := by dsimp only [s]; nlinarith
  have hs₁_nn : 0 ≤ s₁ := hs₀.trans h₀₁
  rcases eq_or_lt_of_le hθ₀ with rfl | hθ_pos
  · have hs_eq : s = s₀ := by simp [s]
    rw [sub_zero, Real.rpow_one, Real.rpow_zero, mul_one]
    have hf : (PaperLib.RealFracSobolev.mono hs_le u).fracSeminormSq =
        (PaperLib.RealFracSobolev.mono h₀₁ u).fracSeminormSq := by
      rw [fracSeminormSq_eq_integral hs_nn, fracSeminormSq_eq_integral hs₀]
      simp [fourierLp_def, hs_eq]
    rw [hf]
  rcases eq_or_lt_of_le hθ₁ with rfl | hθ_lt
  · have hs_eq : s = s₁ := by simp [s]
    rw [sub_self, Real.rpow_zero, one_mul, Real.rpow_one]
    have hf : (PaperLib.RealFracSobolev.mono hs_le u).fracSeminormSq = u.fracSeminormSq := by
      rw [fracSeminormSq_eq_integral hs_nn, fracSeminormSq_eq_integral hs₁_nn]
      simp [fourierLp_def, hs_eq]
    rw [hf]
  have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ_lt
  set p : ℝ := (1 - θ)⁻¹
  set q : ℝ := θ⁻¹
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨by rw [one_lt_inv₀ h1θ_pos]; linarith, ?_⟩
    simp [p, q]
  set f₀ : E → ℝ := fun ξ ↦ (2 * π * ‖ξ‖) ^ (2 * s₀) * ‖u.fourierLp ξ‖ ^ 2
  set f₁ : E → ℝ := fun ξ ↦ (2 * π * ‖ξ‖) ^ (2 * s₁) * ‖u.fourierLp ξ‖ ^ 2
  have hf₀_int : Integrable f₀ volume := by
    have h := integrable_fourier_weight_sq hs₀ (PaperLib.RealFracSobolev.mono h₀₁ u)
    simpa [f₀, fourierLp_def] using h
  have hf₁_int : Integrable f₁ volume := integrable_fourier_weight_sq hs₁_nn u
  have hf₀_nn : ∀ ξ, 0 ≤ f₀ ξ := fun ξ ↦ by dsimp only [f₀]; positivity
  have hf₁_nn : ∀ ξ, 0 ≤ f₁ ξ := fun ξ ↦ by dsimp only [f₁]; positivity
  set g₀ : E → ℝ := fun ξ ↦ (f₀ ξ) ^ (1 - θ)
  set g₁ : E → ℝ := fun ξ ↦ (f₁ ξ) ^ θ
  have hg₀_mem : MemLp g₀ (ENNReal.ofReal p) volume :=
    memLp_rpow_inv_of_integrable h1θ_pos hf₀_nn hf₀_int
  have hg₁_mem : MemLp g₁ (ENNReal.ofReal q) volume :=
    memLp_rpow_inv_of_integrable hθ_pos hf₁_nn hf₁_int
  have hprod : ∀ ξ : E, (2 * π * ‖ξ‖) ^ (2 * s) * ‖u.fourierLp ξ‖ ^ 2 = g₀ ξ * g₁ ξ := by
    intro ξ
    dsimp only [g₀, g₁, f₀, f₁]
    rw [Real.mul_rpow (by positivity) (sq_nonneg _),
      Real.mul_rpow (by positivity) (sq_nonneg _),
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
    have hnorm_fac : (‖u.fourierLp ξ‖ ^ 2) ^ (1 - θ) * (‖u.fourierLp ξ‖ ^ 2) ^ θ =
        ‖u.fourierLp ξ‖ ^ 2 := by
      by_cases h0 : ‖u.fourierLp ξ‖ ^ 2 = 0
      · rw [h0, Real.zero_rpow h1θ_pos.ne', zero_mul]
      · rw [← Real.rpow_add (lt_of_le_of_ne (sq_nonneg _) (Ne.symm h0)), sub_add_cancel,
          Real.rpow_one]
    have hw_fac : (2 * π * ‖ξ‖) ^ (2 * s₀ * (1 - θ)) * (2 * π * ‖ξ‖) ^ (2 * s₁ * θ) =
        (2 * π * ‖ξ‖) ^ (2 * s) := by
      by_cases h0 : 2 * π * ‖ξ‖ = 0
      · rw [h0]
        by_cases hs₀_z : s₀ = 0
        · by_cases hs₁_z : s₁ = 0
          · have hsz : s = 0 := by simp [s, hs₀_z, hs₁_z]
            rw [hs₀_z, hs₁_z, hsz]
            simp
          · have hs₁_pos : 0 < s₁ := lt_of_le_of_ne hs₁_nn (Ne.symm hs₁_z)
            have h2s_pos : 0 < 2 * s := by dsimp only [s]; nlinarith
            rw [hs₀_z, mul_zero, zero_mul, Real.rpow_zero, one_mul,
              Real.zero_rpow (by positivity), Real.zero_rpow h2s_pos.ne']
        · have hs₀_pos : 0 < s₀ := lt_of_le_of_ne hs₀ (Ne.symm hs₀_z)
          have h2s_pos : 0 < 2 * s := by dsimp only [s]; nlinarith
          rw [Real.zero_rpow (by positivity), zero_mul, Real.zero_rpow h2s_pos.ne']
      · rw [← Real.rpow_add (lt_of_le_of_ne (by positivity) (Ne.symm h0))]
        congr 1; dsimp only [s]; ring
    calc (2 * π * ‖ξ‖) ^ (2 * s) * ‖u.fourierLp ξ‖ ^ 2
        = ((2 * π * ‖ξ‖) ^ (2 * s₀ * (1 - θ)) * (2 * π * ‖ξ‖) ^ (2 * s₁ * θ)) *
            ((‖u.fourierLp ξ‖ ^ 2) ^ (1 - θ) * (‖u.fourierLp ξ‖ ^ 2) ^ θ) := by
          rw [hw_fac, hnorm_fac]
      _ = (2 * π * ‖ξ‖) ^ (2 * s₀ * (1 - θ)) * (‖u.fourierLp ξ‖ ^ 2) ^ (1 - θ) *
            ((2 * π * ‖ξ‖) ^ (2 * s₁ * θ) * (‖u.fourierLp ξ‖ ^ 2) ^ θ) := by ring
  have hholder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (.of_forall fun ξ ↦ Real.rpow_nonneg (hf₀_nn ξ) _)
    (.of_forall fun ξ ↦ Real.rpow_nonneg (hf₁_nn ξ) _) hg₀_mem hg₁_mem
  have hp_eq : (∫ ξ : E, g₀ ξ ^ p) = (PaperLib.RealFracSobolev.mono h₀₁ u).fracSeminormSq := by
    rw [fracSeminormSq_eq_integral hs₀]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only [g₀, f₀]
    rw [← Real.rpow_mul (by positivity), mul_inv_cancel₀ h1θ_pos.ne', Real.rpow_one,
      fourierLp_def, fourierLp_def, mono_toLp]
  have hq_eq : (∫ ξ : E, g₁ ξ ^ q) = u.fracSeminormSq := by
    rw [fracSeminormSq_eq_integral hs₁_nn]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only [g₁, f₁]
    rw [← Real.rpow_mul (by positivity), mul_inv_cancel₀ hθ_pos.ne', Real.rpow_one]
  rw [fracSeminormSq_eq_integral hs_nn]
  have hlhs_eq : (∫ ξ : E, (2 * π * ‖ξ‖) ^ (2 * s) *
      ‖(PaperLib.RealFracSobolev.mono hs_le u).fourierLp ξ‖ ^ 2) = ∫ ξ : E, g₀ ξ * g₁ ξ := by
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [fourierLp_def, mono_toLp, ← fourierLp_def, hprod ξ]
  rw [hlhs_eq]
  change (∫ ξ : E, g₀ ξ * g₁ ξ) ≤ (∫ ξ : E, g₀ ξ ^ p) ^ (1 / p) * (∫ ξ : E, g₁ ξ ^ q) ^ (1 / q)
    at hholder
  rw [hp_eq, hq_eq, one_div, inv_inv, one_div, inv_inv] at hholder
  exact hholder

/-- **Log-convex Gagliardo interpolation**: for `[Nontrivial E]`, `0 < s₀ ≤ s₁ < 1`,
`θ ∈ [0, 1]`, and `s = (1 - θ) s₀ + θ s₁`, the normalized Gagliardo seminorms satisfy
`([u]_{H^s}^2 / C(E, s)) ≤ ([u]_{H^{s₀}}^2 / C(E, s₀))^{1-θ} * ([u]_{H^{s₁}}^2 / C(E, s₁))^θ`. -/
theorem gagliardo_logConvex_interpolation [Nontrivial E] {s₀ s₁ θ : ℝ}
    (hs₀ : 0 < s₀) (hs₁ : s₁ < 1) (h₀₁ : s₀ ≤ s₁)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (u : PaperLib.RealFracSobolev E s₁) :
    let s := (1 - θ) * s₀ + θ * s₁
    gagliardoSeminormSq s (PaperLib.RealFracSobolev.mono (by nlinarith) u) /
        gagliardoConstReal E s ≤
      (gagliardoSeminormSq s₀ (PaperLib.RealFracSobolev.mono h₀₁ u) /
          gagliardoConstReal E s₀) ^ (1 - θ) *
        (gagliardoSeminormSq s₁ u / gagliardoConstReal E s₁) ^ θ := by
  intro s
  have hs_pos : 0 < s := by dsimp only [s]; nlinarith
  have hs_lt : s < 1 := by dsimp only [s]; nlinarith
  rw [← fracSeminormSq_eq_div_gagliardoConstReal hs_pos hs_lt,
    ← fracSeminormSq_eq_div_gagliardoConstReal hs₀ (h₀₁.trans_lt hs₁),
    ← fracSeminormSq_eq_div_gagliardoConstReal (hs₀.trans_le h₀₁) hs₁]
  exact fracSeminormSq_logConvex_interpolation hs₀.le h₀₁ hθ₀ hθ₁ u

/-- `L²`--`H^{s₁}` Gagliardo interpolation: for `[Nontrivial E]`, `0 < s₁ < 1`, and `0 < θ ≤ 1`,
`[u]_{H^{θ s₁}}^2 ≤ C(E, θ s₁) * (‖u.toLp‖²)^{1 - θ} * ([u]_{H^{s₁}}^2 / C(E, s₁))^θ`. -/
theorem gagliardo_l2_interpolation [Nontrivial E] {s₁ θ : ℝ}
    (hs₁₀ : 0 < s₁) (hs₁₁ : s₁ < 1) (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1)
    (u : PaperLib.RealFracSobolev E s₁) :
    gagliardoSeminormSq (θ * s₁) (PaperLib.RealFracSobolev.mono (by nlinarith) u) ≤
      gagliardoConstReal E (θ * s₁) *
        (‖u.toLp‖ ^ 2) ^ (1 - θ) *
        (gagliardoSeminormSq s₁ u / gagliardoConstReal E s₁) ^ θ := by
  have hs_pos : 0 < θ * s₁ := mul_pos hθ₀ hs₁₀
  have hs_lt : θ * s₁ < 1 := by nlinarith
  have hinterp := fracSeminormSq_logConvex_interpolation (le_refl 0) hs₁₀.le hθ₀.le hθ₁ u
  have hzero : (PaperLib.RealFracSobolev.mono hs₁₀.le u).fracSeminormSq = ‖u.toLp‖ ^ 2 := by
    rw [fracSeminormSq_eq_integral (le_refl 0)]
    have hnorm : ‖u.toLp‖ = ‖u.fourierLp‖ := by
      rw [fourierLp_def, Lp.norm_fourier_eq, Lp.norm_def, Lp.norm_def]
      congr 1
      refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
      filter_upwards [Complex.ofRealCLM.coeFn_compLp u.toLp] with x hx
      simp [hx]
    rw [hnorm, norm_sq_eq_integral_norm_sq_complex]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    simp [fourierLp_def]
  have hmono_eq :
      (PaperLib.RealFracSobolev.mono (by nlinarith : θ * s₁ ≤ s₁) u).fracSeminormSq =
        (PaperLib.RealFracSobolev.mono
          (by nlinarith : (1 - θ) * 0 + θ * s₁ ≤ s₁) u).fracSeminormSq := by
    rw [fracSeminormSq_eq_integral hs_pos.le, fracSeminormSq_eq_integral (by linarith)]
    simp [fourierLp_def]
  have hstep : (PaperLib.RealFracSobolev.mono (by nlinarith : θ * s₁ ≤ s₁) u).fracSeminormSq ≤
      (‖u.toLp‖ ^ 2) ^ (1 - θ) * u.fracSeminormSq ^ θ := by
    rw [hmono_eq, ← hzero]
    exact hinterp
  rw [gagliardoSeminormSq_eq_mul_fracSeminormSq hs_pos hs_lt,
    ← fracSeminormSq_eq_div_gagliardoConstReal hs₁₀ hs₁₁ u, mul_assoc]
  exact mul_le_mul_of_nonneg_left hstep (gagliardoConstReal_nonneg (E := E) (θ * s₁))

/-- Gagliardo--Nirenberg `L^q` interpolation expressed directly via `gagliardoSeminormSq`:
for `[Nontrivial E]`, `0 < s < 1`, and admissible `q ≥ 2` (`q ≤ critExp E s` when `2s < dim E`),
there exists `C > 0` such that `‖u‖_{L^q} ≤ C * ([u]_{H^s}^2)^{θ/2} * ‖u‖_{L^2}^{1-θ}`. -/
theorem exists_eLpNorm_le_gagliardo_rpow_mul_toLp [Nontrivial E] {s q : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hq2 : 2 ≤ q)
    (hqc : 2 * s < Module.finrank ℝ E → q ≤ critExp E s) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : PaperLib.RealFracSobolev E s,
      MemLp u.toLp (ENNReal.ofReal q) (volume : Measure E) ∧
      (eLpNorm u.toLp (ENNReal.ofReal q) (volume : Measure E)).toReal ≤
        C * (gagliardoSeminormSq s u) ^ (fracGNExp E s q / 2) *
          ‖u.toLp‖ ^ (1 - fracGNExp E s q) := by
  obtain ⟨C₀, hC₀, hgn⟩ := exists_eLpNorm_le_fracSeminormSq_rpow_mul_toLp hs₀ hq2 hqc
  have hc : 0 < gagliardoConstReal E s := gagliardoConstReal_pos hs₀ hs₁
  refine ⟨C₀ * (gagliardoConstReal E s) ^ (-(fracGNExp E s q / 2)), by positivity, fun u ↦ ?_⟩
  obtain ⟨hmem, hle⟩ := hgn u
  refine ⟨hmem, ?_⟩
  have hsqrt : Real.sqrt u.fracSeminormSq ^ fracGNExp E s q =
      (gagliardoSeminormSq s u) ^ (fracGNExp E s q / 2) *
        (gagliardoConstReal E s) ^ (-(fracGNExp E s q / 2)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (fracSeminormSq_nonneg u),
      show (1 / 2 : ℝ) * fracGNExp E s q = fracGNExp E s q / 2 by ring,
      fracSeminormSq_eq_div_gagliardoConstReal hs₀ hs₁ u,
      Real.div_rpow (gagliardoSeminormSq_nonneg s u) hc.le,
      div_eq_mul_inv, ← Real.rpow_neg hc.le]
  rw [hsqrt] at hle
  calc (eLpNorm u.toLp (ENNReal.ofReal q) (volume : Measure E)).toReal
      ≤ C₀ * ((gagliardoSeminormSq s u) ^ (fracGNExp E s q / 2) *
          (gagliardoConstReal E s) ^ (-(fracGNExp E s q / 2))) *
          ‖u.toLp‖ ^ (1 - fracGNExp E s q) := hle
    _ = C₀ * (gagliardoConstReal E s) ^ (-(fracGNExp E s q / 2)) *
          (gagliardoSeminormSq s u) ^ (fracGNExp E s q / 2) *
          ‖u.toLp‖ ^ (1 - fracGNExp E s q) := by ring

end ScaleAndInterpolation

/-! ### Non-Vacuity Witness -/

section Witness

/-- Concrete non-vacuity witness: on any nontrivial finite-dimensional inner product space `E` and
for any `0 < s < 1`, there exists `u : RealFracSobolev E s` with `u ≠ 0`, `0 < ‖u.toLp‖`,
`0 < gagliardoSeminormSq s u`, and `0 < csExtensionEnergy s u`. -/
theorem exists_gagliardo_fourier_bridge_witness [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) :
    ∃ u : PaperLib.RealFracSobolev E s,
      u ≠ 0 ∧ 0 < ‖u.toLp‖ ∧ 0 < gagliardoSeminormSq s u ∧ 0 < csExtensionEnergy s u := by
  obtain ⟨u, hne, _, _, hpos_int⟩ :=
    exists_nonzero_supported_in_open (E := E) (s := s) isOpen_univ univ_nonempty
  have hlp_pos : 0 < ‖u.toLp‖ := by
    by_contra hle; push Not at hle
    have hz : u.toLp = 0 := norm_le_zero_iff.mp hle
    have hint0 : ∫ x : E, (u x) ^ 2 = 0 := by
      have hae : (fun x : E ↦ (u x) ^ 2) =ᵐ[volume] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hz ▸ (Lp.coeFn_zero ℝ 2 (volume : Measure E))] with x hx
        simp [hx]
      rw [integral_congr_ae hae, integral_zero]
    linarith
  have hsemi_pos : 0 < u.fracSeminormSq := by
    by_contra hle; push Not at hle
    have hz : u.fracSeminormSq = 0 := le_antisymm hle (fracSeminormSq_nonneg u)
    have hwf0 : u.weightedFourier = 0 := by
      rw [fracSeminormSq_eq_norm_sq] at hz
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hz)
    have hF0 : u.fourierLp = 0 := by
      refine Lp.ext ?_
      have hzero_ae : ∀ᵐ ξ : E ∂volume, ξ ≠ 0 := by rw [ae_iff]; simp
      filter_upwards [weightedFourier_ae hs₀.le u, hwf0 ▸ Lp.coeFn_zero ℂ 2 (volume : Measure E),
        Lp.coeFn_zero ℂ 2 (volume : Measure E), hzero_ae] with ξ h1 h2 h3 hξ
      rw [h2, Pi.zero_apply] at h1
      have hcoeff : ((2 * π * ‖ξ‖) ^ s : ℝ) ≠ 0 := by
        exact (Real.rpow_pos_of_pos (mul_pos (by positivity) (norm_pos_iff.mpr hξ)) s).ne'
      have hsmul : (((2 * π * ‖ξ‖) ^ s : ℝ) : ℂ) * u.fourierLp ξ = 0 := by
        simpa [Complex.real_smul] using h1.symm
      rw [h3, Pi.zero_apply]
      exact (mul_eq_zero.mp hsmul).resolve_left (Complex.ofReal_ne_zero.mpr hcoeff)
    have hlp0 : u.toLp = 0 := by
      have hnorm : ‖u.toLp‖ = ‖u.fourierLp‖ := by
        rw [fourierLp_def, Lp.norm_fourier_eq, Lp.norm_def, Lp.norm_def]
        congr 1
        refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
        filter_upwards [Complex.ofRealCLM.coeFn_compLp u.toLp] with x hx
        simp [hx]
      rw [hF0, norm_zero] at hnorm
      exact norm_eq_zero.mp hnorm
    exact hlp_pos.ne' (by simp [hlp0])
  refine ⟨u, hne, hlp_pos, ?_, ?_⟩
  · rw [gagliardoSeminormSq_eq_mul_fracSeminormSq hs₀ hs₁ u]
    exact mul_pos (gagliardoConstReal_pos hs₀ hs₁) hsemi_pos
  · rw [csExtensionEnergy_eq_mul_fracSeminormSq hs₀ hs₁ u]
    exact mul_pos (caffarelliSilvestreConst_pos hs₀ hs₁) hsemi_pos

end Witness

end FractionalSobolev
