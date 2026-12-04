module

public import PaperLib.Analysis.PDE.SchrodingerSobolev.WeightedL2

import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Fourier.PhaseGroup

/-!
# Fractional Nahas--Ponce Persistence Inequality on Finite-Dimensional Inner Product Spaces

This module proves the fractional Nahas--Ponce persistence estimate (J. Nahas and G. Ponce,
*Commun. Partial Differ. Equ.* 34 (2009), Lemma 2) for the free Schrödinger propagator
`TauCeti.schrodingerPropagator ℂ t` in weighted `L²(‖x‖^{2r} dx)` spaces for fractional exponents
`0 < r < 1` on any nontrivial finite-dimensional real inner product space `E`.

Using the Fourier-dual Plancherel--Gagliardo identity
`WeightedSobolev.gagliardoLIntegralℂ_fourier`, the weighted `L²` norm of `S(t) f` equals a
positive multiple of the complex Gagliardo double integral of `𝓕 (S(t) f) = m_t · 𝓕 f`, where
`m_t(ξ) = exp(-4π² i t ‖ξ‖²)`. Splitting `-4π² t (‖ξ + h‖² - ‖ξ‖²) = θ₁ + θ₂` into its linear
part `θ₁ = -8π² t ⟪ξ, h⟫` and `ξ`-independent quadratic part `θ₂ = -4π² t ‖h‖²` reduces the
Gagliardo kernel of `m_t` to:

1. **Linear phase term**: evaluated algebraically via Haar scaling and
   `TauCeti.RealFracSobolev.gagliardoConst_eq` as an exact multiple of `|t|^{2r} ‖ξ‖^{2r}`.
2. **Quadratic phase term**: independent of `ξ`, scaling by `|t|^r` times a finite radial-type
   singular integral on `E` for `0 < r < 1`.

## Main declarations

* `WeightedSobolev.weightedL2Norm_schrodingerPropagator_zero_time`: exact zero-time identity
  `weightedL2Norm r (schrodingerPropagator ℂ 0 f) = weightedL2Norm r f`.
* `WeightedSobolev.exists_weightedL2Norm_schrodingerPropagator_le_of_lt_one`: unconditional
  `ℝ≥0∞` persistence bound on `weightedL2Norm r (schrodingerPropagator ℂ t f)` for `0 < r < 1`.
* `WeightedSobolev.exists_weightedL2Norm_schrodingerPropagator_le_homSobolevNorm`: homogeneous
  Sobolev `MemHomSobolev r f` form of the Nahas--Ponce persistence inequality.
* `WeightedSobolev.exists_weightedL2Norm_schrodingerPropagator_sobolevToLp2_le`: `H^{1}(E, ℂ)`
  persistence bound for `0 < r < 1`.
* `WeightedSobolev.exists_gaussian_nahasPonce_witness`: Gaussian non-vacuity witness with finite
  and nonzero `weightedL2Norm r (schrodingerPropagator ℂ t (g.toLp 2))` for all `t : ℝ`.
-/

public section

noncomputable section

namespace WeightedSobolev

open Filter MeasureTheory Metric Set
open PaperLib.Analysis.PDE.SchrodingerSobolev
open scoped BesselPotentialSpace ENNReal FourierTransform InnerProductSpace NNReal Real
  SchwartzMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### Part 1: Elementary complex exponential and `ℝ≥0∞` inequalities -/

/-- Elementary trigonometric identity: `‖exp(i θ) - 1‖² = 4 sin²(θ / 2)`. -/
private lemma norm_cexp_mul_I_sub_one_sq (θ : ℝ) :
    ‖Complex.exp ((θ : ℝ) * Complex.I) - 1‖ ^ 2 = 4 * Real.sin (θ / 2) ^ 2 := by
  rw [Complex.exp_mul_I, Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg _),
    Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re,
    Complex.sin_ofReal_re, Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im, mul_one,
    sub_self, add_zero, Complex.one_re, Complex.sub_im, Complex.add_im, Complex.cos_ofReal_im,
    Complex.mul_im, zero_add, Complex.one_im, sub_zero]
  have hcs := Real.sin_sq_add_cos_sq θ
  have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    conv_lhs => rw [show θ = 2 * (θ / 2) by ring]
    rw [Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  nlinarith

/-- Pointwise parallelogram bound `‖a + b‖ₑ² ≤ 2 ‖a‖ₑ² + 2 ‖b‖ₑ²` in `ℂ`. -/
private lemma enorm_add_sq_le_two_mul_add (a b : ℂ) :
    ‖a + b‖ₑ ^ 2 ≤ 2 * ‖a‖ₑ ^ 2 + 2 * ‖b‖ₑ ^ 2 := by
  have hreal : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
    have htri : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
    have hsq : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (a + b), norm_nonneg a, norm_nonneg b]) htri
    nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
  have h1 : ‖a + b‖ₑ ^ 2 = ENNReal.ofReal (‖a + b‖ ^ 2) := by
    rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  have h2 : 2 * ‖a‖ₑ ^ 2 + 2 * ‖b‖ₑ ^ 2 = ENNReal.ofReal (2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_ofNat, ENNReal.ofReal_pow (norm_nonneg _),
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ofReal_norm]
  rw [h1, h2]
  exact ENNReal.ofReal_le_ofReal hreal

/-- Subadditivity of square roots in `ℝ≥0∞`: if `x² ≤ a² + b² + c²`, then `x ≤ a + b + c`. -/
private lemma ennreal_le_add_three_of_sq_le {x a b c : ℝ≥0∞}
    (h : x ^ 2 ≤ a ^ 2 + b ^ 2 + c ^ 2) : x ≤ a + b + c := by
  have hle : x ^ 2 ≤ (a + b + c) ^ 2 := by
    refine h.trans ?_
    calc a ^ 2 + b ^ 2 + c ^ 2
        ≤ a ^ 2 + b ^ 2 + c ^ 2 + (2 * (a * b) + 2 * (a * c) + 2 * (b * c)) := le_self_add
      _ = (a + b + c) ^ 2 := by ring
  by_contra! hlt
  have hsq_lt : (a + b + c) ^ 2 < x ^ 2 := by
    simpa only [ENNReal.rpow_two] using ENNReal.rpow_lt_rpow hlt (by norm_num : (0 : ℝ) < 2)
  exact not_le_of_gt hsq_lt hle

private lemma ennreal_le_of_mul_le_mul_left {c a b : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ⊤)
    (h : c * a ≤ c * b) : a ≤ b := by
  have h1 : c⁻¹ * (c * a) ≤ c⁻¹ * (c * b) := by gcongr
  rwa [← mul_assoc, ENNReal.inv_mul_cancel hc0 hc, one_mul,
    ← mul_assoc, ENNReal.inv_mul_cancel hc0 hc, one_mul] at h1

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Phase difference bound for the Schrödinger symbol `m_t(ξ) = exp(-4π² i t ‖ξ‖²)`:
`‖m_t(ξ + h) - m_t(ξ)‖ₑ² ≤ 2 · 4 sin²(π ⟪h, (-4π t) • ξ⟫) + 2 · 4 sin²(2π² |t| ‖h‖²)`. -/
private lemma phaseSymbol_laplacian_sub_enorm_sq_le (t : ℝ) (ξ h : E) :
    ‖TauCeti.phaseSymbol TauCeti.laplacianSymbol t (ξ + h) -
        TauCeti.phaseSymbol TauCeti.laplacianSymbol t ξ‖ₑ ^ 2 ≤
      2 * ENNReal.ofReal (4 * Real.sin (Real.pi * ⟪h, (-4 * Real.pi * t) • ξ⟫_ℝ) ^ 2) +
        2 * ENNReal.ofReal (4 * Real.sin (2 * Real.pi ^ 2 * |t| * ‖h‖ ^ 2) ^ 2) := by
  set θ₁ : ℝ := -8 * Real.pi ^ 2 * t * ⟪ξ, h⟫_ℝ
  set θ₂ : ℝ := -4 * Real.pi ^ 2 * t * ‖h‖ ^ 2
  have hnorm_add : ‖ξ + h‖ ^ 2 = ‖ξ‖ ^ 2 + 2 * ⟪ξ, h⟫_ℝ + ‖h‖ ^ 2 := by
    simpa [add_assoc] using @norm_add_sq_real E _ _ ξ h
  have hsym_shift : TauCeti.phaseSymbol TauCeti.laplacianSymbol t (ξ + h) =
      TauCeti.phaseSymbol TauCeti.laplacianSymbol t ξ *
        Complex.exp (((θ₁ + θ₂ : ℝ) : ℂ) * Complex.I) := by
    rw [TauCeti.phaseSymbol_apply, TauCeti.phaseSymbol_apply, TauCeti.laplacianSymbol_apply,
      TauCeti.laplacianSymbol_apply, ← Complex.exp_add, hnorm_add]
    congr 1
    simp only [θ₁, θ₂]
    push_cast
    ring
  have hdiff_norm : ‖TauCeti.phaseSymbol TauCeti.laplacianSymbol t (ξ + h) -
        TauCeti.phaseSymbol TauCeti.laplacianSymbol t ξ‖ₑ =
      ‖Complex.exp (((θ₁ + θ₂ : ℝ) : ℂ) * Complex.I) - 1‖ₑ := by
    rw [hsym_shift, ← mul_sub_one, eNorm_mul, ← ofReal_norm, TauCeti.norm_phaseSymbol,
      ENNReal.ofReal_one, one_mul]
  have hsplit : Complex.exp (((θ₁ + θ₂ : ℝ) : ℂ) * Complex.I) - 1 =
      (Complex.exp ((θ₁ : ℂ) * Complex.I) - 1) +
        Complex.exp ((θ₁ : ℂ) * Complex.I) * (Complex.exp ((θ₂ : ℂ) * Complex.I) - 1) := by
    rw [Complex.ofReal_add, add_mul, Complex.exp_add]
    ring
  rw [hdiff_norm, hsplit]
  refine (enorm_add_sq_le_two_mul_add _ _).trans ?_
  have h1 : ‖Complex.exp ((θ₁ : ℂ) * Complex.I) - 1‖ₑ ^ 2 =
      ENNReal.ofReal (4 * Real.sin (Real.pi * ⟪h, (-4 * Real.pi * t) • ξ⟫_ℝ) ^ 2) := by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), norm_cexp_mul_I_sub_one_sq]
    congr 2
    have hinner : ⟪h, (-4 * Real.pi * t) • ξ⟫_ℝ = (-4 * Real.pi * t) * ⟪ξ, h⟫_ℝ := by
      rw [inner_smul_right, real_inner_comm]
    have harg : θ₁ / 2 = Real.pi * ⟪h, (-4 * Real.pi * t) • ξ⟫_ℝ := by
      rw [hinner]
      dsimp only [θ₁]
      ring
    rw [harg]
  have h2 : ‖Complex.exp ((θ₁ : ℂ) * Complex.I) *
        (Complex.exp ((θ₂ : ℂ) * Complex.I) - 1)‖ₑ ^ 2 =
      ENNReal.ofReal (4 * Real.sin (2 * Real.pi ^ 2 * |t| * ‖h‖ ^ 2) ^ 2) := by
    rw [eNorm_mul, Complex.eNorm_exp_ofReal_mul_I, one_mul, ← ofReal_norm,
      ← ENNReal.ofReal_pow (norm_nonneg _), norm_cexp_mul_I_sub_one_sq]
    congr 2
    have harg : θ₂ / 2 = -(2 * Real.pi ^ 2 * t * ‖h‖ ^ 2) := by
      dsimp only [θ₂]
      ring
    rw [harg, Real.sin_neg, neg_sq]
    rcases le_or_gt 0 t with ht | ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_neg ht]
      have hneg : 2 * Real.pi ^ 2 * (-t) * ‖h‖ ^ 2 = -(2 * Real.pi ^ 2 * t * ‖h‖ ^ 2) := by ring
      rw [hneg, Real.sin_neg, neg_sq]
  rw [h1, h2]

/-! ### Part 2: Linear and quadratic phase kernel integrals -/

/-- General Haar scaling identity for weighted integrals `∫⁻ h, ‖h‖ₑ^p * φ h` on `E` (`c > 0`). -/
private lemma lintegral_haar_smul_norm_rpow {c : ℝ} (hc : 0 < c) (p : ℝ) (φ : E → ℝ≥0∞)
    (hφ : Measurable φ) (hzero : φ 0 = 0) :
    (∫⁻ h : E, ‖h‖ₑ ^ p * φ h) =
      ENNReal.ofReal (c ^ (-(Module.finrank ℝ E : ℝ) - p)) *
        ∫⁻ y : E, ‖y‖ₑ ^ p * φ (c⁻¹ • y) := by
  have hmeas : Measurable fun h : E ↦ ‖h‖ₑ ^ p * φ h := (measurable_eNorm.pow_const p).mul hφ
  have hl := lintegral_map hmeas (measurable_const_smul c⁻¹) (μ := (volume : Measure E))
  rw [Measure.map_addHaar_smul (volume : Measure E) (inv_ne_zero hc.ne'),
    lintegral_smul_measure] at hl
  have habs : |((c⁻¹) ^ Module.finrank ℝ E)⁻¹| = c ^ Module.finrank ℝ E := by
    rw [inv_pow, inv_inv, abs_of_pos (pow_pos hc _)]
  rw [habs] at hl
  have hpt : ∀ y : E, ‖c⁻¹ • y‖ₑ ^ p * φ (c⁻¹ • y) =
      ENNReal.ofReal (c ^ (-p)) * (‖y‖ₑ ^ p * φ (c⁻¹ • y)) := fun y ↦ by
    by_cases hy : y = 0
    · subst hy; simp [hzero]
    · rw [← mul_assoc]
      congr 1
      rw [eNorm_smul, Real.eNorm_eq_ofReal (inv_nonneg.mpr hc.le),
        ENNReal.mul_rpow_of_ne_zero (by simp [hc]) (eNorm_ne_zero.mpr hy),
        ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hc), Real.inv_rpow hc.le, ← Real.rpow_neg hc.le]
  simp_rw [hpt, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hl
  have hpow : ENNReal.ofReal (c ^ (-p)) =
      ENNReal.ofReal (c ^ Module.finrank ℝ E) *
        ENNReal.ofReal (c ^ (-(Module.finrank ℝ E : ℝ) - p)) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_natCast c (Module.finrank ℝ E),
      ← Real.rpow_add hc]
    ring_nf
  rw [hpow, mul_assoc] at hl
  exact (ENNReal.mul_right_inj (by simp [pow_pos hc]) ENNReal.ofReal_ne_top).mp hl

/-- Exact evaluation of the directional Gagliardo kernel along any `η : E` in terms of
`TauCeti.RealFracSobolev.gagliardoConst E r`. -/
private lemma lintegral_linear_phase_eq [Nontrivial E] {r : ℝ} (hr₀ : 0 < r) (η : E) :
    (∫⁻ h : E, ‖h‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + 2 * r)) *
        ENNReal.ofReal (4 * Real.sin (Real.pi * ⟪h, η⟫_ℝ) ^ 2)) =
      TauCeti.RealFracSobolev.gagliardoConst E r *
        ENNReal.ofReal ((2 * Real.pi * ‖η‖) ^ (2 * r)) := by
  by_cases hη : η = 0
  · subst hη; simp [Real.zero_rpow (by linarith : 2 * r ≠ 0)]
  · set c : ℝ := ‖η‖
    have hc : 0 < c := norm_pos_iff.mpr hη
    set e : E := c⁻¹ • η
    have he : ‖e‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc), inv_mul_cancel₀ hc.ne']
    rw [lintegral_haar_smul_norm_rpow hc (-((Module.finrank ℝ E : ℝ) + 2 * r)) _
        (by fun_prop) (by simp),
      show -(Module.finrank ℝ E : ℝ) - -((Module.finrank ℝ E : ℝ) + 2 * r) = 2 * r by ring,
      TauCeti.RealFracSobolev.gagliardoConst_eq he]
    have hcongr : (∫⁻ y : E, ‖y‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + 2 * r)) *
          ENNReal.ofReal (4 * Real.sin (Real.pi * ⟪c⁻¹ • y, η⟫_ℝ) ^ 2)) =
        ∫⁻ y : E, ‖y‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + 2 * r)) *
          ENNReal.ofReal (4 * Real.sin (Real.pi * ⟪y, e⟫_ℝ) ^ 2) :=
      lintegral_congr fun y ↦ by simp [e, inner_smul_left, inner_smul_right]
    have hcoeff : ENNReal.ofReal (c ^ (2 * r)) =
        ENNReal.ofReal ((2 * Real.pi) ^ (-(2 * r))) *
          ENNReal.ofReal ((2 * Real.pi * c) ^ (2 * r)) := by
      rw [← ENNReal.ofReal_mul (by positivity), Real.mul_rpow (by positivity) hc.le,
        ← mul_assoc, ← Real.rpow_add (by positivity : (0 : ℝ) < 2 * Real.pi), neg_add_cancel,
        Real.rpow_zero, one_mul]
    rw [hcongr, hcoeff]
    ring

variable (E) in
/-- Unit-time quadratic phase integral `∫⁻ y : E, ‖y‖ₑ^{-(d + 2r)} 4 sin²(2π² ‖y‖²)`. -/
private def quadPhaseConst (r : ℝ) : ℝ≥0∞ :=
  ∫⁻ y : E, ‖y‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + 2 * r)) *
    ENNReal.ofReal (4 * Real.sin (2 * Real.pi ^ 2 * ‖y‖ ^ 2) ^ 2)

/-- Finiteness of `quadPhaseConst E r` for `0 < r < 1` on any nontrivial `E` (in fact valid for
`0 < r < 2` since `sin²(2π² ‖y‖²) = O(‖y‖⁴)` near the origin). -/
private lemma quadPhaseConst_ne_top [Nontrivial E] {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    quadPhaseConst E r ≠ ⊤ := by
  have hd : 1 ≤ Module.finrank ℝ E := Module.finrank_pos
  set N : ℝ := (Module.finrank ℝ E : ℝ)
  set g : E → ℝ := fun y ↦ ‖y‖ ^ (-(N + 2 * r)) * (4 * Real.sin (2 * Real.pi ^ 2 * ‖y‖ ^ 2) ^ 2)
  have hg_meas : AEStronglyMeasurable g volume :=
    ((measurable_norm.pow_const _).mul
      (by fun_prop : Measurable fun y : E ↦
        4 * Real.sin (2 * Real.pi ^ 2 * ‖y‖ ^ 2) ^ 2)).aestronglyMeasurable
  have hg_ball : IntegrableOn g (ball (0 : E) 1) volume := by
    refine MeasureTheory.integrableOn_ball_of_norm_le_rpow hd (C := 16 * Real.pi ^ 4)
      (α := N + 2 * r - 4) (by linarith) (.of_forall fun y ↦ ?_) hg_meas
    have hg_nn : 0 ≤ g y := by dsimp only [g]; positivity
    rw [Real.norm_of_nonneg hg_nn]
    by_cases hy0 : y = 0
    · subst hy0; simp only [g, norm_zero, sq, mul_zero, Real.sin_zero]; positivity
    · have hnp : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      have hsin : Real.sin (2 * Real.pi ^ 2 * ‖y‖ ^ 2) ^ 2 ≤ (2 * Real.pi ^ 2 * ‖y‖ ^ 2) ^ 2 := by
        set θ : ℝ := 2 * Real.pi ^ 2 * ‖y‖ ^ 2
        have hθ : 0 ≤ θ := by dsimp only [θ]; positivity
        have h1 : |Real.sin θ| ≤ θ := Real.abs_sin_le_abs.trans_eq (abs_of_nonneg hθ)
        rw [← sq_abs (Real.sin θ)]
        exact sq_le_sq' (by linarith [abs_nonneg (Real.sin θ)]) h1
      calc ‖y‖ ^ (-(N + 2 * r)) * (4 * Real.sin (2 * Real.pi ^ 2 * ‖y‖ ^ 2) ^ 2)
          ≤ ‖y‖ ^ (-(N + 2 * r)) * (4 * (2 * Real.pi ^ 2 * ‖y‖ ^ 2) ^ 2) := by gcongr
        _ = 16 * Real.pi ^ 4 * (‖y‖ ^ (-(N + 2 * r)) * ‖y‖ ^ (4 : ℝ)) := by
            have hp4 : (‖y‖ ^ 2) ^ 2 = ‖y‖ ^ (4 : ℝ) :=
              (by ring : (‖y‖ ^ 2) ^ 2 = ‖y‖ ^ (4 : ℕ)).trans (Real.rpow_natCast ‖y‖ 4).symm
            rw [show 4 * (2 * Real.pi ^ 2 * ‖y‖ ^ 2) ^ 2 =
              16 * Real.pi ^ 4 * (‖y‖ ^ 2) ^ 2 by ring, hp4]
            ring
        _ = 16 * Real.pi ^ 4 * ‖y‖ ^ (-(N + 2 * r - 4)) := by
            rw [← Real.rpow_add hnp]; congr 2; ring
  have hg_compl : IntegrableOn g (ball (0 : E) 1)ᶜ volume := by
    have hdom : IntegrableOn (fun y : E ↦ (4 * 2 ^ (N + 2 * r)) * (1 + ‖y‖) ^ (-(N + 2 * r)))
        (ball (0 : E) 1)ᶜ volume :=
      ((integrable_one_add_norm (μ := (volume : Measure E)) (r := N + 2 * r)
        (by linarith)).const_mul _).integrableOn
    refine hdom.mono' hg_meas.restrict
      ((ae_restrict_iff' isOpen_ball.isClosed_compl.measurableSet).mpr (.of_forall fun y hy ↦ ?_))
    have hg_nn : 0 ≤ g y := by dsimp only [g]; positivity
    rw [Real.norm_of_nonneg hg_nn]
    have hge1 : 1 ≤ ‖y‖ := by simpa [mem_ball, dist_zero_right] using hy
    have hsin : Real.sin (2 * Real.pi ^ 2 * ‖y‖ ^ 2) ^ 2 ≤ 1 := Real.sin_sq_le_one _
    have hrpow : ‖y‖ ^ (-(N + 2 * r)) ≤ 2 ^ (N + 2 * r) * (1 + ‖y‖) ^ (-(N + 2 * r)) := by
      have h1 : (1 + ‖y‖) ^ (-(N + 2 * r)) ≥ (2 * ‖y‖) ^ (-(N + 2 * r)) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (neg_nonpos.mpr (by positivity))
      rw [Real.mul_rpow zero_le_two (by linarith : 0 ≤ ‖y‖), Real.rpow_neg zero_le_two] at h1
      calc ‖y‖ ^ (-(N + 2 * r))
          = 2 ^ (N + 2 * r) * ((2 ^ (N + 2 * r))⁻¹ * ‖y‖ ^ (-(N + 2 * r))) := by
              rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
        _ ≤ 2 ^ (N + 2 * r) * (1 + ‖y‖) ^ (-(N + 2 * r)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
    calc ‖y‖ ^ (-(N + 2 * r)) * (4 * Real.sin (2 * Real.pi ^ 2 * ‖y‖ ^ 2) ^ 2)
        ≤ ‖y‖ ^ (-(N + 2 * r)) * (4 * 1) := by gcongr
      _ ≤ (2 ^ (N + 2 * r) * (1 + ‖y‖) ^ (-(N + 2 * r))) * 4 := by gcongr; norm_num
      _ = (4 * 2 ^ (N + 2 * r)) * (1 + ‖y‖) ^ (-(N + 2 * r)) := by ring
  have hg_int : Integrable g volume := by
    rw [← integrableOn_univ, ← union_compl_self (ball (0 : E) 1)]
    exact hg_ball.union hg_compl
  have hpt : ∀ y : E,
      ‖y‖ₑ ^ (-(N + 2 * r)) * ENNReal.ofReal (4 * Real.sin (2 * Real.pi ^ 2 * ‖y‖ ^ 2) ^ 2) =
        ENNReal.ofReal (g y) := fun y ↦ by
    by_cases hy0 : y = 0
    · subst hy0; simp [g]
    · have hnp : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      dsimp only [g]
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hnp, ← ENNReal.ofReal_mul (by positivity)]
  rw [quadPhaseConst]
  simp_rw [show (Module.finrank ℝ E : ℝ) = N from rfl, hpt]
  rw [← ofReal_integral_eq_lintegral_ofReal hg_int
    (.of_forall fun y ↦ by dsimp only [g]; positivity)]
  exact ENNReal.ofReal_ne_top

/-- Exact Haar scaling of the quadratic phase integral: for all `t : ℝ` and `0 < r`,
`∫⁻ h, ‖h‖ₑ^{-(d + 2r)} 4 sin²(2π² |t| ‖h‖²) = |t|^r · quadPhaseConst E r`. -/
private lemma lintegral_quad_phase_eq {r : ℝ} (hr₀ : 0 < r) (t : ℝ) :
    (∫⁻ h : E, ‖h‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + 2 * r)) *
        ENNReal.ofReal (4 * Real.sin (2 * Real.pi ^ 2 * |t| * ‖h‖ ^ 2) ^ 2)) =
      ENNReal.ofReal (|t| ^ r) * quadPhaseConst E r := by
  by_cases ht : t = 0
  · subst ht
    simp [Real.zero_rpow hr₀.ne']
  · set a : ℝ := Real.sqrt |t|
    have ht_pos : 0 < |t| := abs_pos.mpr ht
    have ha : 0 < a := Real.sqrt_pos.mpr ht_pos
    have ha_sq : a ^ 2 = |t| := Real.sq_sqrt ht_pos.le
    rw [lintegral_haar_smul_norm_rpow ha (-((Module.finrank ℝ E : ℝ) + 2 * r)) _
        (by fun_prop) (by simp),
      show -(Module.finrank ℝ E : ℝ) - -((Module.finrank ℝ E : ℝ) + 2 * r) = 2 * r by ring,
      Real.rpow_mul ha.le, Real.rpow_two, ha_sq, quadPhaseConst]
    congr 1
    refine lintegral_congr fun y ↦ ?_
    congr 2
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le), mul_pow, inv_pow, ha_sq]
    field_simp [ht_pos.ne']

/-! ### Part 3: Gagliardo estimate for `𝓕 (schrodingerPropagator ℂ t f)` -/

/-- Upper bound on the Gagliardo double integral of `𝓕 (schrodingerPropagator ℂ t f)` via
pointwise phase splitting, Tonelli's theorem, and Plancherel's identity. -/
private lemma gagliardoLIntegralℂ_fourier_schrodingerPropagator_le [Nontrivial E] {r : ℝ}
    (hr₀ : 0 < r) (hr₁ : r < 1) (t : ℝ) (f : Lp ℂ 2 (volume : Measure E)) :
    gagliardoLIntegralℂ r (𝓕 (TauCeti.schrodingerPropagator ℂ t f)) ≤
      2 * gagliardoLIntegralℂ r (𝓕 f) +
        4 * TauCeti.RealFracSobolev.gagliardoConst E r *
          ENNReal.ofReal ((8 * Real.pi ^ 2 * |t|) ^ (2 * r)) * weightedL2Norm r (𝓕 f) ^ 2 +
        4 * quadPhaseConst E r * ENNReal.ofReal (|t| ^ r) * ‖f‖ₑ ^ 2 := by
  set F : Lp ℂ 2 (volume : Measure E) := 𝓕 f
  set S : Lp ℂ 2 (volume : Measure E) := 𝓕 (TauCeti.schrodingerPropagator ℂ t f)
  set m : E → ℂ := TauCeti.phaseSymbol TauCeti.laplacianSymbol t
  have hS_ae : (S : E → ℂ) =ᵐ[volume] fun ξ ↦ m ξ * F ξ := by
    filter_upwards [TauCeti.coeFn_fourier_phasePropagator (E := E) TauCeti.laplacianSymbol t f]
      with ξ hξ
    simpa [S, F, m, TauCeti.schrodingerPropagator_def, smul_eq_mul] using hξ
  have hdiff_h : ∀ h : E,
      (∫⁻ ξ : E, ‖S (ξ + h) - S ξ‖ₑ ^ 2) ≤
        2 * (∫⁻ ξ : E, ‖F (ξ + h) - F ξ‖ₑ ^ 2) +
          2 * ∫⁻ ξ : E, ‖m (ξ + h) - m ξ‖ₑ ^ 2 * ‖F ξ‖ₑ ^ 2 := fun h ↦ by
    have hmp := (measurePreserving_add_right (volume : Measure E) h).quasiMeasurePreserving
    have hae : ∀ᵐ ξ : E ∂volume,
        ‖S (ξ + h) - S ξ‖ₑ ^ 2 ≤
          2 * ‖F (ξ + h) - F ξ‖ₑ ^ 2 + 2 * (‖m (ξ + h) - m ξ‖ₑ ^ 2 * ‖F ξ‖ₑ ^ 2) := by
      filter_upwards [hS_ae, hmp.ae_eq_comp hS_ae] with ξ h1 h2
      dsimp only [Function.comp_apply] at h2
      rw [h2, h1]
      have hid : m (ξ + h) * F (ξ + h) - m ξ * F ξ =
          m (ξ + h) * (F (ξ + h) - F ξ) + (m (ξ + h) - m ξ) * F ξ := by ring
      rw [hid]
      refine (enorm_add_sq_le_two_mul_add _ _).trans ?_
      have hm1 : ‖m (ξ + h) * (F (ξ + h) - F ξ)‖ₑ ^ 2 = ‖F (ξ + h) - F ξ‖ₑ ^ 2 := by
        rw [eNorm_mul, ← ofReal_norm, TauCeti.norm_phaseSymbol, ENNReal.ofReal_one, one_mul]
      have hm2 : ‖(m (ξ + h) - m ξ) * F ξ‖ₑ ^ 2 = ‖m (ξ + h) - m ξ‖ₑ ^ 2 * ‖F ξ‖ₑ ^ 2 := by
        rw [eNorm_mul, mul_pow]
      rw [hm1, hm2]
    have hm_left : AEMeasurable (fun ξ : E ↦ 2 * ‖F (ξ + h) - F ξ‖ₑ ^ 2) volume :=
      ((((Lp.stronglyMeasurable F).measurable.comp (measurable_id.add_const h)).sub
        (Lp.stronglyMeasurable F).measurable).eNorm.pow_const 2).const_mul 2 |>.aemeasurable
    calc (∫⁻ ξ : E, ‖S (ξ + h) - S ξ‖ₑ ^ 2)
        ≤ ∫⁻ ξ : E, (2 * ‖F (ξ + h) - F ξ‖ₑ ^ 2 +
            2 * (‖m (ξ + h) - m ξ‖ₑ ^ 2 * ‖F ξ‖ₑ ^ 2)) := lintegral_mono_ae hae
      _ = (∫⁻ ξ : E, 2 * ‖F (ξ + h) - F ξ‖ₑ ^ 2) +
            ∫⁻ ξ : E, 2 * (‖m (ξ + h) - m ξ‖ₑ ^ 2 * ‖F ξ‖ₑ ^ 2) :=
          lintegral_add_left' hm_left _
      _ = 2 * (∫⁻ ξ : E, ‖F (ξ + h) - F ξ‖ₑ ^ 2) +
            2 * ∫⁻ ξ : E, ‖m (ξ + h) - m ξ‖ₑ ^ 2 * ‖F ξ‖ₑ ^ 2 := by
          rw [lintegral_const_mul' 2 _ (by norm_num), lintegral_const_mul' 2 _ (by norm_num)]
  set w : E → ℝ≥0∞ := fun h ↦ ‖h‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + 2 * r))
  have hm_prod1 : Measurable (fun p : E × E ↦ ‖F (p.1 + p.2) - F p.1‖ₑ ^ 2) :=
    (((Lp.stronglyMeasurable F).measurable.comp (measurable_fst.add measurable_snd)).sub
      ((Lp.stronglyMeasurable F).measurable.comp measurable_fst)).eNorm.pow_const 2
  have hm_outer1 : AEMeasurable (fun h : E ↦ w h * (2 * ∫⁻ ξ : E, ‖F (ξ + h) - F ξ‖ₑ ^ 2))
      volume :=
    ((measurable_eNorm.pow_const _).mul
      ((Measurable.lintegral_prod_left' hm_prod1).const_mul 2)).aemeasurable
  have hstep1 : gagliardoLIntegralℂ r S ≤
      2 * gagliardoLIntegralℂ r F +
        2 * ∫⁻ h : E, w h * ∫⁻ ξ : E, ‖m (ξ + h) - m ξ‖ₑ ^ 2 * ‖F ξ‖ₑ ^ 2 := by
    calc gagliardoLIntegralℂ r S
        ≤ ∫⁻ h : E, (w h * (2 * ∫⁻ ξ : E, ‖F (ξ + h) - F ξ‖ₑ ^ 2) +
            w h * (2 * ∫⁻ ξ : E, ‖m (ξ + h) - m ξ‖ₑ ^ 2 * ‖F ξ‖ₑ ^ 2)) := by
          rw [gagliardoLIntegralℂ_def]
          refine lintegral_mono fun h ↦ ?_
          rw [← mul_add]
          exact mul_le_mul_right (hdiff_h h) (w h)
      _ = (∫⁻ h : E, 2 * (w h * ∫⁻ ξ : E, ‖F (ξ + h) - F ξ‖ₑ ^ 2)) +
            ∫⁻ h : E, 2 * (w h * ∫⁻ ξ : E, ‖m (ξ + h) - m ξ‖ₑ ^ 2 * ‖F ξ‖ₑ ^ 2) := by
          rw [lintegral_add_left' hm_outer1]
          congr 1 <;> exact lintegral_congr fun h ↦ by ring
      _ = 2 * gagliardoLIntegralℂ r F +
            2 * ∫⁻ h : E, w h * ∫⁻ ξ : E, ‖m (ξ + h) - m ξ‖ₑ ^ 2 * ‖F ξ‖ₑ ^ 2 := by
          rw [lintegral_const_mul' 2 _ (by norm_num), lintegral_const_mul' 2 _ (by norm_num),
            gagliardoLIntegralℂ_def]
  have hzero_ae : ∀ᵐ h : E ∂volume, h ≠ 0 := by rw [ae_iff]; simp
  have hmeas_swap : AEMeasurable
      (Function.uncurry fun h ξ : E ↦ w h * (‖m (ξ + h) - m ξ‖ₑ ^ 2 * ‖F ξ‖ₑ ^ 2))
      (volume.prod volume) := by
    have hm_w : AEMeasurable (fun p : E × E ↦ w p.1) (volume.prod volume) :=
      (by fun_prop : Measurable _).aemeasurable
    have hm_m : Continuous (fun p : E × E ↦ m (p.2 + p.1) - m p.2) :=
      ((TauCeti.continuous_phaseSymbol TauCeti.laplacianSymbol t).comp
        (continuous_snd.add continuous_fst)).sub
        ((TauCeti.continuous_phaseSymbol TauCeti.laplacianSymbol t).comp continuous_snd)
    have hm_F : AEMeasurable (fun p : E × E ↦ ‖F p.2‖ₑ ^ 2) (volume.prod volume) :=
      ((Lp.aestronglyMeasurable F).eNorm.pow_const 2).comp_snd
    exact hm_w.mul ((hm_m.measurable.eNorm.pow_const 2).aemeasurable.mul hm_F)
  have htonelli : (∫⁻ h : E, w h * ∫⁻ ξ : E, ‖m (ξ + h) - m ξ‖ₑ ^ 2 * ‖F ξ‖ₑ ^ 2) =
      ∫⁻ ξ : E, (∫⁻ h : E, w h * ‖m (ξ + h) - m ξ‖ₑ ^ 2) * ‖F ξ‖ₑ ^ 2 := by
    have hpull : (∫⁻ h : E, w h * ∫⁻ ξ : E, ‖m (ξ + h) - m ξ‖ₑ ^ 2 * ‖F ξ‖ₑ ^ 2) =
        ∫⁻ h : E, ∫⁻ ξ : E, w h * (‖m (ξ + h) - m ξ‖ₑ ^ 2 * ‖F ξ‖ₑ ^ 2) := by
      refine lintegral_congr_ae (hzero_ae.mono fun h hh ↦ ?_)
      dsimp only [w]
      rw [← lintegral_const_mul' _ _ (by simp [eNorm_ne_zero.mpr hh])]
    rw [hpull, lintegral_lintegral_swap hmeas_swap]
    refine lintegral_congr fun ξ ↦ ?_
    simp_rw [← mul_assoc]
    rw [lintegral_mul_const' _ _ (ENNReal.pow_ne_top eNorm_ne_top)]
  have hkernel_le : ∀ ξ : E,
      (∫⁻ h : E, w h * ‖m (ξ + h) - m ξ‖ₑ ^ 2) ≤
        2 * (TauCeti.RealFracSobolev.gagliardoConst E r *
          ENNReal.ofReal ((8 * Real.pi ^ 2 * |t|) ^ (2 * r)) *
          ENNReal.ofReal (‖ξ‖ ^ (2 * r))) +
        2 * (quadPhaseConst E r * ENNReal.ofReal (|t| ^ r)) := fun ξ ↦ by
    have hpt : ∀ h : E, w h * ‖m (ξ + h) - m ξ‖ₑ ^ 2 ≤
        2 * (w h * ENNReal.ofReal (4 * Real.sin (Real.pi * ⟪h, (-4 * Real.pi * t) • ξ⟫_ℝ) ^ 2)) +
          2 * (w h * ENNReal.ofReal (4 * Real.sin (2 * Real.pi ^ 2 * |t| * ‖h‖ ^ 2) ^ 2)) :=
      fun h ↦ by
        calc w h * ‖m (ξ + h) - m ξ‖ₑ ^ 2
            ≤ w h * (2 * ENNReal.ofReal
                (4 * Real.sin (Real.pi * ⟪h, (-4 * Real.pi * t) • ξ⟫_ℝ) ^ 2) +
              2 * ENNReal.ofReal (4 * Real.sin (2 * Real.pi ^ 2 * |t| * ‖h‖ ^ 2) ^ 2)) :=
              mul_le_mul_right (phaseSymbol_laplacian_sub_enorm_sq_le t ξ h) (w h)
          _ = _ := by ring
    have hmA : Measurable (fun h : E ↦
        2 * (w h * ENNReal.ofReal
          (4 * Real.sin (Real.pi * ⟪h, (-4 * Real.pi * t) • ξ⟫_ℝ) ^ 2))) := by
      dsimp only [w]; fun_prop
    calc (∫⁻ h : E, w h * ‖m (ξ + h) - m ξ‖ₑ ^ 2)
        ≤ ∫⁻ h : E, (2 * (w h * ENNReal.ofReal
            (4 * Real.sin (Real.pi * ⟪h, (-4 * Real.pi * t) • ξ⟫_ℝ) ^ 2)) +
            2 * (w h * ENNReal.ofReal (4 * Real.sin (2 * Real.pi ^ 2 * |t| * ‖h‖ ^ 2) ^ 2))) :=
          lintegral_mono hpt
      _ = 2 * (∫⁻ h : E, w h * ENNReal.ofReal
            (4 * Real.sin (Real.pi * ⟪h, (-4 * Real.pi * t) • ξ⟫_ℝ) ^ 2)) +
          2 * ∫⁻ h : E, w h * ENNReal.ofReal
            (4 * Real.sin (2 * Real.pi ^ 2 * |t| * ‖h‖ ^ 2) ^ 2) := by
          rw [lintegral_add_left hmA, lintegral_const_mul' 2 _ (by norm_num),
            lintegral_const_mul' 2 _ (by norm_num)]
      _ = 2 * (TauCeti.RealFracSobolev.gagliardoConst E r *
            ENNReal.ofReal ((8 * Real.pi ^ 2 * |t|) ^ (2 * r)) *
            ENNReal.ofReal (‖ξ‖ ^ (2 * r))) +
          2 * (quadPhaseConst E r * ENNReal.ofReal (|t| ^ r)) := by
          dsimp only [w]
          rw [lintegral_linear_phase_eq hr₀ ((-4 * Real.pi * t) • ξ),
            lintegral_quad_phase_eq hr₀ t, mul_comm (ENNReal.ofReal (|t| ^ r))]
          have hnorm_η : 2 * Real.pi * ‖(-4 * Real.pi * t) • ξ‖ =
              (8 * Real.pi ^ 2 * |t|) * ‖ξ‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul,
              show |(-4 : ℝ)| = 4 by norm_num, abs_of_pos Real.pi_pos]
            ring
          rw [hnorm_η, Real.mul_rpow (by positivity) (norm_nonneg ξ),
            ENNReal.ofReal_mul (by positivity)]
          ring
  have hnorm_F_sq : (∫⁻ ξ : E, ‖F ξ‖ₑ ^ 2) = ‖f‖ₑ ^ 2 := by
    have heLp : ∫⁻ ξ : E, ‖F ξ‖ₑ ^ 2 = eLpNorm F 2 volume ^ 2 := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        (Lp.aestronglyMeasurable F)]
      simp only [ENNReal.toReal_ofNat, one_div, ENNReal.rpow_two]
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    have hplanch : eLpNorm F 2 volume = ‖f‖ₑ := by
      rw [Lp.eNorm_def, ← ENNReal.toReal_eq_toReal_iff' (Lp.eLpNorm_ne_top F)
        (Lp.eLpNorm_ne_top f), ← Lp.norm_def, ← Lp.norm_def]
      exact Lp.norm_fourier_eq f
    rw [heLp, hplanch]
  set c₁ : ℝ≥0∞ := TauCeti.RealFracSobolev.gagliardoConst E r *
    ENNReal.ofReal ((8 * Real.pi ^ 2 * |t|) ^ (2 * r))
  set c₂ : ℝ≥0∞ := quadPhaseConst E r * ENNReal.ofReal (|t| ^ r)
  have hc₁_fin : 2 * c₁ ≠ ⊤ := ENNReal.mul_ne_top (by norm_num)
    (ENNReal.mul_ne_top (TauCeti.RealFracSobolev.gagliardoConst_ne_top hr₀ hr₁)
      ENNReal.ofReal_ne_top)
  have hc₂_fin : 2 * c₂ ≠ ⊤ := ENNReal.mul_ne_top (by norm_num)
    (ENNReal.mul_ne_top (quadPhaseConst_ne_top hr₀ hr₁) ENNReal.ofReal_ne_top)
  have hm_term1 : AEMeasurable (fun ξ : E ↦
      (2 * c₁) * (ENNReal.ofReal (‖ξ‖ ^ (2 * r)) * ‖F ξ‖ₑ ^ 2)) volume :=
    ((((continuous_norm.measurable.pow_const (2 * r)).ennreal_ofReal).aemeasurable.mul
      ((Lp.aestronglyMeasurable F).eNorm.pow_const 2)).const_mul (2 * c₁))
  have hsecond : (∫⁻ ξ : E, (∫⁻ h : E, w h * ‖m (ξ + h) - m ξ‖ₑ ^ 2) * ‖F ξ‖ₑ ^ 2) ≤
      (2 * c₁) * weightedL2Norm r F ^ 2 + (2 * c₂) * ‖f‖ₑ ^ 2 := by
    calc (∫⁻ ξ : E, (∫⁻ h : E, w h * ‖m (ξ + h) - m ξ‖ₑ ^ 2) * ‖F ξ‖ₑ ^ 2)
        ≤ ∫⁻ ξ : E, ((2 * c₁) * (ENNReal.ofReal (‖ξ‖ ^ (2 * r)) * ‖F ξ‖ₑ ^ 2) +
            (2 * c₂) * ‖F ξ‖ₑ ^ 2) := by
          refine lintegral_mono fun ξ ↦ ?_
          calc (∫⁻ h : E, w h * ‖m (ξ + h) - m ξ‖ₑ ^ 2) * ‖F ξ‖ₑ ^ 2
              ≤ (2 * (c₁ * ENNReal.ofReal (‖ξ‖ ^ (2 * r))) + 2 * c₂) * ‖F ξ‖ₑ ^ 2 := by
                exact mul_le_mul_of_nonneg_right (hkernel_le ξ) zero_le
            _ = _ := by ring
      _ = (2 * c₁) * (∫⁻ ξ : E, ENNReal.ofReal (‖ξ‖ ^ (2 * r)) * ‖F ξ‖ₑ ^ 2) +
            (2 * c₂) * ∫⁻ ξ : E, ‖F ξ‖ₑ ^ 2 := by
          rw [lintegral_add_left' hm_term1, lintegral_const_mul' _ _ hc₁_fin,
            lintegral_const_mul' _ _ hc₂_fin]
      _ = (2 * c₁) * weightedL2Norm r F ^ 2 + (2 * c₂) * ‖f‖ₑ ^ 2 := by
          rw [← weightedL2Norm_sq_eq_lintegral, hnorm_F_sq]
  calc gagliardoLIntegralℂ r S
      ≤ 2 * gagliardoLIntegralℂ r F +
          2 * ∫⁻ ξ : E, (∫⁻ h : E, w h * ‖m (ξ + h) - m ξ‖ₑ ^ 2) * ‖F ξ‖ₑ ^ 2 := by
        rwa [htonelli] at hstep1
    _ ≤ 2 * gagliardoLIntegralℂ r F +
          2 * ((2 * c₁) * weightedL2Norm r F ^ 2 + (2 * c₂) * ‖f‖ₑ ^ 2) := by gcongr
    _ = 2 * gagliardoLIntegralℂ r F +
          4 * TauCeti.RealFracSobolev.gagliardoConst E r *
            ENNReal.ofReal ((8 * Real.pi ^ 2 * |t|) ^ (2 * r)) * weightedL2Norm r F ^ 2 +
          4 * quadPhaseConst E r * ENNReal.ofReal (|t| ^ r) * ‖f‖ₑ ^ 2 := by
        dsimp only [c₁, c₂]
        ring

/-! ### Part 4: Fractional Nahas--Ponce persistence inequalities (`0 < r < 1`) -/

/-- At time `t = 0`, the free Schrödinger propagator acts as the identity and leaves
`weightedL2Norm r` unchanged. -/
theorem weightedL2Norm_schrodingerPropagator_zero_time (r : ℝ)
    (f : Lp ℂ 2 (volume : Measure E)) :
    weightedL2Norm r (TauCeti.schrodingerPropagator ℂ 0 f) = weightedL2Norm r f := by
  simp

/-- **Fractional Nahas--Ponce persistence inequality (`ℝ≥0∞` form, `0 < r < 1`)**: on any
nontrivial finite-dimensional real inner product space `E`, there exists `C > 0` such that for all
`t : ℝ` and `f ∈ L²(E; ℂ)`, `weightedL2Norm r (S(t) f)` is bounded by `C` times
`|t|^{r/2} ‖f‖ₑ + |t|^r weightedL2Norm r (𝓕 f) + weightedL2Norm r f`. -/
theorem exists_weightedL2Norm_schrodingerPropagator_le_of_lt_one [Nontrivial E] {r : ℝ}
    (hr₀ : 0 < r) (hr₁ : r < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ) (f : Lp ℂ 2 (volume : Measure E)),
      weightedL2Norm r (TauCeti.schrodingerPropagator ℂ t f) ≤
        ENNReal.ofReal C *
          (ENNReal.ofReal (|t| ^ (r / 2)) * ‖f‖ₑ +
            ENNReal.ofReal (|t| ^ r) * weightedL2Norm r (𝓕 f) +
            weightedL2Norm r f) := by
  set κ : ℝ≥0∞ := TauCeti.RealFracSobolev.gagliardoConst E r *
    ENNReal.ofReal ((2 * Real.pi) ^ (2 * r))
  have hκ_pos : 0 < κ := ENNReal.mul_pos
    (TauCeti.RealFracSobolev.gagliardoConst_pos (E := E) r).ne'
    (by simp [Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)])
  have hκ_fin : κ ≠ ⊤ := ENNReal.mul_ne_top
    (TauCeti.RealFracSobolev.gagliardoConst_ne_top hr₀ hr₁) ENNReal.ofReal_ne_top
  set A : ℝ := Real.sqrt ((4 * quadPhaseConst E r * κ⁻¹).toReal)
  set B : ℝ := 2 * (4 * Real.pi) ^ r
  set C : ℝ := max A (max B 2)
  have hC_pos : 0 < C := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2)
    ((le_max_right B 2).trans (le_max_right A _))
  refine ⟨C, hC_pos, fun t f ↦ ?_⟩
  have hC_ge_A : ENNReal.ofReal A ≤ ENNReal.ofReal C :=
    ENNReal.ofReal_le_ofReal (le_max_left A _)
  have hC_ge_B : ENNReal.ofReal B ≤ ENNReal.ofReal C :=
    ENNReal.ofReal_le_ofReal ((le_max_left B 2).trans (le_max_right A _))
  have hC_ge_two : (2 : ℝ≥0∞) ≤ (ENNReal.ofReal C) ^ 2 := by
    have h2C : (2 : ℝ) ≤ C := (le_max_right B 2).trans (le_max_right A _)
    calc (2 : ℝ≥0∞) ≤ ENNReal.ofReal (2 ^ 2) := by norm_num
      _ ≤ ENNReal.ofReal (C ^ 2) := ENNReal.ofReal_le_ofReal (by nlinarith)
      _ = (ENNReal.ofReal C) ^ 2 := ENNReal.ofReal_pow hC_pos.le 2
  have hA_sq : 4 * quadPhaseConst E r = κ * (ENNReal.ofReal A) ^ 2 := by
    have hfin : 4 * quadPhaseConst E r * κ⁻¹ ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) (quadPhaseConst_ne_top hr₀ hr₁))
        (ENNReal.inv_ne_top.mpr hκ_pos.ne')
    have hsq : (ENNReal.ofReal A) ^ 2 = 4 * quadPhaseConst E r * κ⁻¹ := by
      rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _) 2,
        Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin]
    rw [hsq, ← mul_assoc, mul_right_comm κ, ENNReal.mul_inv_cancel hκ_pos.ne' hκ_fin, one_mul]
  have hB_sq : 4 * TauCeti.RealFracSobolev.gagliardoConst E r *
      ENNReal.ofReal ((8 * Real.pi ^ 2 * |t|) ^ (2 * r)) =
      κ * (ENNReal.ofReal B * ENNReal.ofReal (|t| ^ r)) ^ 2 := by
    have hsplit : (8 * Real.pi ^ 2 * |t|) ^ (2 * r) =
        (2 * Real.pi) ^ (2 * r) * ((4 * Real.pi) ^ r * |t| ^ r) ^ 2 := by
      have hprod : 8 * Real.pi ^ 2 * |t| = (2 * Real.pi) * ((4 * Real.pi) * |t|) := by ring
      rw [hprod, Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (abs_nonneg t)]
      congr 1
      rw [mul_pow, ← Real.rpow_two ((4 * Real.pi) ^ r), ← Real.rpow_mul (by positivity),
        ← Real.rpow_two (|t| ^ r), ← Real.rpow_mul (abs_nonneg t), mul_comm r 2]
    have h4 : (4 : ℝ≥0∞) = ENNReal.ofReal (2 ^ 2) := by norm_num
    have hB_eq : ENNReal.ofReal (2 ^ 2) *
        ENNReal.ofReal (((4 * Real.pi) ^ r * |t| ^ r) ^ 2) =
        (ENNReal.ofReal B * ENNReal.ofReal (|t| ^ r)) ^ 2 := by
      have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hB_nn,
        ← ENNReal.ofReal_pow (by positivity)]
      congr 1
      dsimp only [B]
      ring
    rw [hsplit, ENNReal.ofReal_mul (by positivity), h4]
    calc ENNReal.ofReal (2 ^ 2) * TauCeti.RealFracSobolev.gagliardoConst E r *
          (ENNReal.ofReal ((2 * Real.pi) ^ (2 * r)) *
            ENNReal.ofReal (((4 * Real.pi) ^ r * |t| ^ r) ^ 2))
        = κ * (ENNReal.ofReal (2 ^ 2) *
            ENNReal.ofReal (((4 * Real.pi) ^ r * |t| ^ r) ^ 2)) := by
          dsimp only [κ]
          ring
      _ = κ * (ENNReal.ofReal B * ENNReal.ofReal (|t| ^ r)) ^ 2 := by rw [hB_eq]
  have ht_half_sq : (ENNReal.ofReal (|t| ^ (r / 2))) ^ 2 = ENNReal.ofReal (|t| ^ r) := by
    rw [← ENNReal.ofReal_pow (Real.rpow_nonneg (abs_nonneg t) _),
      ← Real.rpow_two (|t| ^ (r / 2)), ← Real.rpow_mul (abs_nonneg t)]
    congr 2
    ring
  have hgag := gagliardoLIntegralℂ_fourier_schrodingerPropagator_le hr₀ hr₁ t f
  rw [gagliardoLIntegralℂ_fourier hr₀ hr₁ (TauCeti.schrodingerPropagator ℂ t f),
    gagliardoLIntegralℂ_fourier hr₀ hr₁ f] at hgag
  change κ * weightedL2Norm r (TauCeti.schrodingerPropagator ℂ t f) ^ 2 ≤
    2 * (κ * weightedL2Norm r f ^ 2) +
      4 * TauCeti.RealFracSobolev.gagliardoConst E r *
        ENNReal.ofReal ((8 * Real.pi ^ 2 * |t|) ^ (2 * r)) * weightedL2Norm r (𝓕 f) ^ 2 +
      4 * quadPhaseConst E r * ENNReal.ofReal (|t| ^ r) * ‖f‖ₑ ^ 2 at hgag
  have hfactor : 2 * (κ * weightedL2Norm r f ^ 2) +
      4 * TauCeti.RealFracSobolev.gagliardoConst E r *
        ENNReal.ofReal ((8 * Real.pi ^ 2 * |t|) ^ (2 * r)) * weightedL2Norm r (𝓕 f) ^ 2 +
      4 * quadPhaseConst E r * ENNReal.ofReal (|t| ^ r) * ‖f‖ₑ ^ 2 =
    κ * ((ENNReal.ofReal A * (ENNReal.ofReal (|t| ^ (r / 2)) * ‖f‖ₑ)) ^ 2 +
      (ENNReal.ofReal B * (ENNReal.ofReal (|t| ^ r) * weightedL2Norm r (𝓕 f))) ^ 2 +
      2 * weightedL2Norm r f ^ 2) := by
    rw [hB_sq, hA_sq]
    conv_lhs =>
      arg 2
      rw [← ht_half_sq]
    ring
  rw [hfactor] at hgag
  have hsq_le := ennreal_le_of_mul_le_mul_left hκ_pos.ne' hκ_fin hgag
  have hsq_C : weightedL2Norm r (TauCeti.schrodingerPropagator ℂ t f) ^ 2 ≤
      (ENNReal.ofReal C * (ENNReal.ofReal (|t| ^ (r / 2)) * ‖f‖ₑ)) ^ 2 +
        (ENNReal.ofReal C * (ENNReal.ofReal (|t| ^ r) * weightedL2Norm r (𝓕 f))) ^ 2 +
        (ENNReal.ofReal C * weightedL2Norm r f) ^ 2 := by
    refine hsq_le.trans ?_
    have h1 : (ENNReal.ofReal A * (ENNReal.ofReal (|t| ^ (r / 2)) * ‖f‖ₑ)) ^ 2 ≤
        (ENNReal.ofReal C * (ENNReal.ofReal (|t| ^ (r / 2)) * ‖f‖ₑ)) ^ 2 := by gcongr
    have h2 : (ENNReal.ofReal B * (ENNReal.ofReal (|t| ^ r) * weightedL2Norm r (𝓕 f))) ^ 2 ≤
        (ENNReal.ofReal C * (ENNReal.ofReal (|t| ^ r) * weightedL2Norm r (𝓕 f))) ^ 2 := by gcongr
    have h3 : 2 * weightedL2Norm r f ^ 2 ≤ (ENNReal.ofReal C * weightedL2Norm r f) ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hC_ge_two zero_le
    exact add_le_add (add_le_add h1 h2) h3
  have hroot := ennreal_le_add_three_of_sq_le hsq_C
  simpa only [mul_add] using hroot

/-- **Fractional Nahas--Ponce persistence inequality (`MemHomSobolev` form, `0 < r < 1`)**:
for `f ∈ \dot{H}^r(E; ℂ)` on any nontrivial finite-dimensional real inner product space `E`,
`weightedL2Norm r (S(t) f)` is bounded by `C` times
`|t|^{r/2} ‖f‖ + |t|^r homSobolevNorm r f + weightedL2Norm r f`. -/
theorem exists_weightedL2Norm_schrodingerPropagator_le_homSobolevNorm [Nontrivial E] {r : ℝ}
    (hr₀ : 0 < r) (hr₁ : r < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ) (f : Lp ℂ 2 (volume : Measure E))
      (_hf : MeasureTheory.Lp.MemHomSobolev r f),
      weightedL2Norm r (TauCeti.schrodingerPropagator ℂ t f) ≤
        ENNReal.ofReal C *
          (ENNReal.ofReal (|t| ^ (r / 2) * ‖f‖) +
            ENNReal.ofReal (|t| ^ r * MeasureTheory.Lp.homSobolevNorm r f) +
            weightedL2Norm r f) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ :=
    exists_weightedL2Norm_schrodingerPropagator_le_of_lt_one (E := E) hr₀ hr₁
  set K : ℝ := max 1 ((2 * Real.pi) ^ (-r))
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C₀ * K, mul_pos hC₀_pos hK_pos, fun t f hf ↦ ?_⟩
  have h1 : ENNReal.ofReal (|t| ^ (r / 2)) * ‖f‖ₑ =
      ENNReal.ofReal (|t| ^ (r / 2) * ‖f‖) := by
    rw [← ofReal_norm f, ← ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg t) _)]
  have h2 : ENNReal.ofReal (|t| ^ r) * weightedL2Norm r (𝓕 f) =
      ENNReal.ofReal ((2 * Real.pi) ^ (-r)) *
        ENNReal.ofReal (|t| ^ r * MeasureTheory.Lp.homSobolevNorm r f) := by
    rw [weightedL2Norm_fourier_eq_ofReal_homSobolevNorm hf,
      ENNReal.ofReal_mul (by positivity), mul_left_comm (ENNReal.ofReal (|t| ^ r)),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg t) _)]
  calc weightedL2Norm r (TauCeti.schrodingerPropagator ℂ t f)
      ≤ ENNReal.ofReal C₀ *
          (ENNReal.ofReal (|t| ^ (r / 2)) * ‖f‖ₑ +
            ENNReal.ofReal (|t| ^ r) * weightedL2Norm r (𝓕 f) +
            weightedL2Norm r f) := hC₀ t f
    _ = ENNReal.ofReal C₀ *
          (ENNReal.ofReal (|t| ^ (r / 2) * ‖f‖) +
            ENNReal.ofReal ((2 * Real.pi) ^ (-r)) *
              ENNReal.ofReal (|t| ^ r * MeasureTheory.Lp.homSobolevNorm r f) +
            weightedL2Norm r f) := by
        rw [h1, h2]
    _ ≤ ENNReal.ofReal C₀ *
          (ENNReal.ofReal K *
            (ENNReal.ofReal (|t| ^ (r / 2) * ‖f‖) +
              ENNReal.ofReal (|t| ^ r * MeasureTheory.Lp.homSobolevNorm r f) +
              weightedL2Norm r f)) := by
        gcongr
        rw [mul_add, mul_add]
        have hK1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal K := by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
        have hK2 : ENNReal.ofReal ((2 * Real.pi) ^ (-r)) ≤ ENNReal.ofReal K :=
          ENNReal.ofReal_le_ofReal (le_max_right _ _)
        refine add_le_add (add_le_add ?_ ?_) ?_
        · simpa using mul_le_mul_of_nonneg_right hK1 zero_le
        · exact mul_le_mul_of_nonneg_right hK2 zero_le
        · simpa using mul_le_mul_of_nonneg_right hK1 zero_le
    _ = ENNReal.ofReal (C₀ * K) *
          (ENNReal.ofReal (|t| ^ (r / 2) * ‖f‖) +
            ENNReal.ofReal (|t| ^ r * MeasureTheory.Lp.homSobolevNorm r f) +
            weightedL2Norm r f) := by
        rw [ENNReal.ofReal_mul hC₀_pos.le, mul_assoc]

/-- **Fractional Nahas--Ponce persistence inequality on `H^{1}(E, ℂ)` (`0 < r < 1`)**:
for every `u ∈ H^{1}(E, ℂ)` with `L²` embedding `u₀ = sobolevToLp2 zero_le_one u`,
`weightedL2Norm r (S(t) u₀) ≤ C * ((|t|^{r/2} + |t|^r) ‖u‖ + weightedL2Norm r u₀)`. -/
theorem exists_weightedL2Norm_schrodingerPropagator_sobolevToLp2_le [Nontrivial E] {r : ℝ}
    (hr₀ : 0 < r) (hr₁ : r < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ) (u : H^{1}(E, ℂ)),
      weightedL2Norm r
          (TauCeti.schrodingerPropagator ℂ t
            (sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1) u)) ≤
        ENNReal.ofReal C *
          (ENNReal.ofReal ((|t| ^ (r / 2) + |t| ^ r) * ‖u‖) +
            weightedL2Norm r (sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1) u)) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ :=
    exists_weightedL2Norm_schrodingerPropagator_le_homSobolevNorm (E := E) hr₀ hr₁
  set M : ℝ := 1 + 2 * Real.pi
  have hM_ge_one : 1 ≤ M := by dsimp only [M]; linarith [Real.pi_pos]
  refine ⟨C₁ * M, mul_pos hC₁_pos (by positivity), fun t u ↦ ?_⟩
  set u₀ : Lp ℂ 2 (volume : Measure E) := sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1) u
  have hmem : MeasureTheory.Lp.MemHomSobolev r u₀ := memHomSobolev_r_of_mem_H1 hr₀.le hr₁.le u
  have hnorm_u₀ : ‖u₀‖ ≤ ‖u‖ := norm_sobolevToLp2_le zero_le_one u
  have hhom_u₀ : MeasureTheory.Lp.homSobolevNorm r u₀ ≤ M * ‖u‖ :=
    homSobolevNorm_r_le_sobolev_norm hr₀.le hr₁.le u
  have hreal_le : |t| ^ (r / 2) * ‖u₀‖ + |t| ^ r * MeasureTheory.Lp.homSobolevNorm r u₀ ≤
      M * ((|t| ^ (r / 2) + |t| ^ r) * ‖u‖) := by
    have h1 : |t| ^ (r / 2) * ‖u₀‖ ≤ M * (|t| ^ (r / 2) * ‖u‖) := by
      have ht1 : 0 ≤ |t| ^ (r / 2) := Real.rpow_nonneg (abs_nonneg t) _
      calc |t| ^ (r / 2) * ‖u₀‖ ≤ |t| ^ (r / 2) * ‖u‖ := mul_le_mul_of_nonneg_left hnorm_u₀ ht1
        _ = 1 * (|t| ^ (r / 2) * ‖u‖) := (one_mul _).symm
        _ ≤ M * (|t| ^ (r / 2) * ‖u‖) :=
            mul_le_mul_of_nonneg_right hM_ge_one (mul_nonneg ht1 (norm_nonneg u))
    have h2 : |t| ^ r * MeasureTheory.Lp.homSobolevNorm r u₀ ≤ M * (|t| ^ r * ‖u‖) := by
      have ht2 : 0 ≤ |t| ^ r := Real.rpow_nonneg (abs_nonneg t) _
      calc |t| ^ r * MeasureTheory.Lp.homSobolevNorm r u₀
          ≤ |t| ^ r * (M * ‖u‖) := mul_le_mul_of_nonneg_left hhom_u₀ ht2
        _ = M * (|t| ^ r * ‖u‖) := by ring
    calc |t| ^ (r / 2) * ‖u₀‖ + |t| ^ r * MeasureTheory.Lp.homSobolevNorm r u₀
        ≤ M * (|t| ^ (r / 2) * ‖u‖) + M * (|t| ^ r * ‖u‖) := add_le_add h1 h2
      _ = M * ((|t| ^ (r / 2) + |t| ^ r) * ‖u‖) := by ring
  calc weightedL2Norm r (TauCeti.schrodingerPropagator ℂ t u₀)
      ≤ ENNReal.ofReal C₁ *
          (ENNReal.ofReal (|t| ^ (r / 2) * ‖u₀‖) +
            ENNReal.ofReal (|t| ^ r * MeasureTheory.Lp.homSobolevNorm r u₀) +
            weightedL2Norm r u₀) := hC₁ t u₀ hmem
    _ = ENNReal.ofReal C₁ *
          (ENNReal.ofReal (|t| ^ (r / 2) * ‖u₀‖ +
              |t| ^ r * MeasureTheory.Lp.homSobolevNorm r u₀) +
            weightedL2Norm r u₀) := by
        rw [ENNReal.ofReal_add (by positivity)
          (mul_nonneg (Real.rpow_nonneg (abs_nonneg t) _)
            (MeasureTheory.Lp.homSobolevNorm_nonneg r u₀))]
    _ ≤ ENNReal.ofReal C₁ *
          (ENNReal.ofReal M *
            (ENNReal.ofReal ((|t| ^ (r / 2) + |t| ^ r) * ‖u‖) + weightedL2Norm r u₀)) := by
        gcongr
        rw [mul_add, ← ENNReal.ofReal_mul (by positivity : 0 ≤ M)]
        refine add_le_add (ENNReal.ofReal_le_ofReal hreal_le) ?_
        have hM1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal M := by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal hM_ge_one
        simpa using mul_le_mul_of_nonneg_right hM1 zero_le
    _ = ENNReal.ofReal (C₁ * M) *
          (ENNReal.ofReal ((|t| ^ (r / 2) + |t| ^ r) * ‖u‖) + weightedL2Norm r u₀) := by
        rw [ENNReal.ofReal_mul hC₁_pos.le, mul_assoc]

/-! ### Part 5: Gaussian non-vacuity witness -/

/-- **Non-vacuity witness** on any nontrivial finite-dimensional real inner product space `E`:
for `0 < r < 1`, the standard Gaussian `g(x) = exp(-‖x‖²)` satisfies
`weightedL2Norm r (schrodingerPropagator ℂ t (g.toLp 2)) < ∞` and `≠ 0` for every time `t : ℝ`. -/
theorem exists_gaussian_nahasPonce_witness [Nontrivial E] {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    ∃ g : 𝓢(E, ℂ),
      (∀ x : E, g x = Complex.exp (-(‖x‖ ^ 2 : ℝ))) ∧
      ∀ t : ℝ,
        weightedL2Norm r (TauCeti.schrodingerPropagator ℂ t (g.toLp 2)) < ∞ ∧
        weightedL2Norm r (TauCeti.schrodingerPropagator ℂ t (g.toLp 2)) ≠ 0 := by
  let g : 𝓢(E, ℂ) := SchwartzMap.gaussian (V := E) (b := (1 : ℂ)) (by norm_num)
  obtain ⟨C, _hC_pos, hC⟩ :=
    exists_weightedL2Norm_schrodingerPropagator_le_of_lt_one (E := E) hr₀ hr₁
  refine ⟨g, fun x ↦ by simp [g, SchwartzMap.gaussian_apply], fun t ↦ ?_⟩
  have hfin_f : weightedL2Norm r (g.toLp 2) < ∞ := weightedL2Norm_gaussian_lt_top hr₀.le
  have hfin_Ff : weightedL2Norm r (𝓕 (g.toLp 2)) < ∞ := by
    rw [SchwartzMap.toLp_fourier_eq]
    exact weightedL2Norm_schwartz_lt_top hr₀.le (𝓕 g)
  have hlt_top : weightedL2Norm r (TauCeti.schrodingerPropagator ℂ t (g.toLp 2)) < ∞ := by
    refine (hC t (g.toLp 2)).trans_lt ?_
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    refine ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨?_, ?_⟩, hfin_f⟩
    · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top eNorm_lt_top
    · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin_Ff
  refine ⟨hlt_top, fun hzero ↦ ?_⟩
  set u_t : Lp ℂ 2 (volume : Measure E) := TauCeti.schrodingerPropagator ℂ t (g.toLp 2)
  have hinv : TauCeti.schrodingerPropagator ℂ (-t) u_t = g.toLp 2 := by
    simp only [u_t, TauCeti.schrodingerPropagator_def]
    exact TauCeti.phasePropagator_neg_apply_phasePropagator_apply TauCeti.laplacianSymbol t _
  have hu_t_zero : u_t = 0 := by
    apply Lp.ext
    have hae0 := (eLpNorm_eq_zero_iff (two_ne_zero : (2 : ℝ≥0∞) ≠ 0)).1
      (by rwa [weightedL2Norm_def] at hzero)
    have hx_ne : ∀ᵐ x : E ∂volume, x ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hae0, hx_ne, Lp.coeFn_zero ℂ 2 (volume : Measure E)] with x hx hne hz
    rw [hz, Pi.zero_apply]
    have hrpow_ne : (‖x‖ ^ r : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (norm_pos_iff.mpr hne) r).ne'
    exact (smul_eq_zero.mp hx).resolve_left hrpow_ne
  have hg_zero : g.toLp 2 = 0 := by
    rw [← hinv, hu_t_zero, map_zero]
  have hne := weightedL2Norm_gaussian_ne_zero (E := E) r
  dsimp only [g] at hg_zero
  rw [hg_zero, weightedL2Norm_zero] at hne
  exact hne rfl

end WeightedSobolev
