module

public import PaperLib.Analysis.FrequencyEnvelope.Commutator

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Convolution.Weighted
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.Convolution
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Lp
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Peetre

/-!
# Fractional Kato–Ponce Commutator Estimates on `H^{s}(ℝ)`

This module constructs the fractional Kato–Ponce commutator `[⟨D⟩^{σ}, f] g` as a bounded
bilinear operator `H^{σ}(ℝ) →L[ℂ] H^{σ - 1}(ℝ) →L[ℂ] L²(ℝ)` (`r > 1/2`, `σ ≥ r + 1`), proves
its compatibility with `⟨D⟩^{σ}(f g) - f ⟨D⟩^{σ} g`, and establishes the sharp tame estimate
`‖[⟨D⟩^{σ}, f] g‖_{L²} ≤ C (‖∂_x f‖_{H^r} ‖g‖_{H^{σ - 1}} + ‖f‖_{H^{σ}} ‖g‖_{H^r})`.

## Main declarations

* `BesselPotentialSpace.besselCommCLM`: fractional Kato–Ponce commutator `[⟨D⟩^{σ}, f] g`.
* `BesselPotentialSpace.coeFn_fourier_besselCommCLM`: Fourier-kernel characterization of
  `besselCommCLM`.
* `BesselPotentialSpace.besselCommCLM_inclusion`: identification with `⟨D⟩^{σ}(f g) - f ⟨D⟩^{σ} g`
  for `f, g ∈ H^{σ}(ℝ)`.
* `BesselPotentialSpace.exists_norm_besselCommCLM_le`: sharp Kato–Ponce tame `L²` bound.
-/

public section

noncomputable section

open MeasureTheory FourierTransform TemperedDistribution Filter Topology ContinuousLinearMap
open scoped ENNReal SchwartzMap BesselPotentialSpace ComplexInnerProductSpace ZeroAtInfty
  LineDeriv RealInnerProductSpace Convolution

namespace BesselPotentialSpace

section FractionalKatoPonce

private theorem rpow_cancel_enorm_real (a b x : ℝ) :
    ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ (a / 2)) * ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ (b / 2)) =
      ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ ((a + b) / 2)) := by
  rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by positivity), add_div]

private theorem enorm_ofReal_one_add_sq_rpow_real (a x : ℝ) :
    ‖(((1 + ‖x‖ ^ 2) ^ a : ℝ) : ℂ)‖ₑ = ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ a) := by
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- Mean-value bound for the Bessel weight `t ↦ (1 + t^2)^(σ/2)` (`σ ≥ 1`):
`|(1 + ξ^2)^(σ/2) - (1 + η^2)^(σ/2)| ≤ σ 2^(σ - 1) |ξ - η| (⟨ξ - η⟩^{σ - 1} + ⟨η⟩^{σ - 1})`. -/
private theorem abs_one_add_sq_rpow_sub_le {σ : ℝ} (hσ : 1 ≤ σ) (ξ η : ℝ) :
    |(1 + ξ ^ 2) ^ (σ / 2) - (1 + η ^ 2) ^ (σ / 2)| ≤
      σ * 2 ^ (σ - 1) * |ξ - η| *
        ((1 + (ξ - η) ^ 2) ^ ((σ - 1) / 2) + (1 + η ^ 2) ^ ((σ - 1) / 2)) := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun x : ℝ ↦ (1 + x ^ 2) ^ (σ / 2))
      ((σ / 2) * (1 + t ^ 2) ^ (σ / 2 - 1) * (2 * t)) t := fun t ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * t) t := by
      have h0 : HasDerivAt (fun x : ℝ ↦ x ^ 2) ((2 : ℕ) * t ^ (2 - 1)) t := hasDerivAt_pow 2 t
      simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using h0.const_add (1 : ℝ)
    exact (Real.hasDerivAt_rpow_const (Or.inl (by positivity : (0 : ℝ) < 1 + t ^ 2).ne')).comp t h1
  have hstep : ∀ {a b : ℝ}, a < b →
      |(1 + b ^ 2) ^ (σ / 2) - (1 + a ^ 2) ^ (σ / 2)| ≤
        σ * 2 ^ (σ - 1) * |b - a| *
          ((1 + (b - a) ^ 2) ^ ((σ - 1) / 2) + (1 + min (a ^ 2) (b ^ 2)) ^ ((σ - 1) / 2)) := by
    intro a b hab
    obtain ⟨c, ⟨hac, hcb⟩, hc⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ (1 + x ^ 2) ^ (σ / 2))
      (fun t ↦ (σ / 2) * (1 + t ^ 2) ^ (σ / 2 - 1) * (2 * t)) hab
      (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt) (fun x _ ↦ hderiv x)
    have hdiff : (1 + b ^ 2) ^ (σ / 2) - (1 + a ^ 2) ^ (σ / 2) =
        ((σ / 2) * (1 + c ^ 2) ^ (σ / 2 - 1) * (2 * c)) * (b - a) := by
      rw [hc, div_mul_cancel₀ _ (sub_ne_zero.2 hab.ne')]
    have hσ0 : 0 ≤ σ := by linarith
    have hrpow0 : 0 ≤ (1 + c ^ 2) ^ (σ / 2 - 1) := by positivity
    rw [hdiff, show (σ / 2) * (1 + c ^ 2) ^ (σ / 2 - 1) * (2 * c) =
        σ * c * (1 + c ^ 2) ^ (σ / 2 - 1) by ring, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg hσ0, abs_of_nonneg hrpow0]
    have hc_le : |c| * (1 + c ^ 2) ^ (σ / 2 - 1) ≤ (1 + c ^ 2) ^ ((σ - 1) / 2) := by
      have h1 : |c| ≤ (1 + c ^ 2) ^ ((1 : ℝ) / 2) := by
        rw [← Real.sqrt_eq_rpow]; exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith)
      calc |c| * (1 + c ^ 2) ^ (σ / 2 - 1)
          ≤ (1 + c ^ 2) ^ ((1 : ℝ) / 2) * (1 + c ^ 2) ^ (σ / 2 - 1) := by gcongr
        _ = (1 + c ^ 2) ^ ((σ - 1) / 2) := by
            rw [← Real.rpow_add (by positivity)]; congr 1; ring
    have hc_abs : |c| ≤ |b - a| + √(min (a ^ 2) (b ^ 2)) := by
      rcases le_total (a ^ 2) (b ^ 2) with h | h
      · rw [min_eq_left h, Real.sqrt_sq_eq_abs]
        have : |c - a| ≤ |b - a| := by
          rw [abs_of_pos (sub_pos.2 hac), abs_of_pos (sub_pos.2 hab)]; linarith
        calc |c| = |(c - a) + a| := by ring_nf
          _ ≤ |c - a| + |a| := abs_add_le _ _
          _ ≤ |b - a| + |a| := by linarith
      · rw [min_eq_right h, Real.sqrt_sq_eq_abs]
        have : |b - c| ≤ |b - a| := by
          rw [abs_of_pos (sub_pos.2 hcb), abs_of_pos (sub_pos.2 hab)]; linarith
        calc |c| = |b - (b - c)| := by ring_nf
          _ ≤ |b| + |b - c| := abs_sub _ _
          _ ≤ |b - a| + |b| := by linarith
    have hP : (1 + c ^ 2) ^ ((σ - 1) / 2) ≤
        2 ^ (σ - 1) * ((1 + (b - a) ^ 2) ^ ((σ - 1) / 2) +
          (1 + min (a ^ 2) (b ^ 2)) ^ ((σ - 1) / 2)) := by
      have hsq : c ^ 2 ≤ (|b - a| + √(min (a ^ 2) (b ^ 2))) ^ 2 := by
        rw [← sq_abs c]; exact pow_le_pow_left₀ (abs_nonneg _) hc_abs 2
      have h1 := TauCeti.one_add_norm_add_sq_rpow_le (E := ℝ) (s := σ - 1) (by linarith)
        |b - a| (√(min (a ^ 2) (b ^ 2)))
      have h2 : (1 + c ^ 2) ^ ((σ - 1) / 2) ≤
          (1 + ‖|b - a| + √(min (a ^ 2) (b ^ 2))‖ ^ 2) ^ ((σ - 1) / 2) := by
        refine Real.rpow_le_rpow (by positivity) ?_ (by linarith)
        rw [Real.norm_eq_abs, sq_abs]; linarith
      refine h2.trans (h1.trans_eq ?_)
      simp [Real.norm_eq_abs, sq_abs, Real.sq_sqrt (le_min (sq_nonneg a) (sq_nonneg b))]
    calc σ * |c| * (1 + c ^ 2) ^ (σ / 2 - 1) * |b - a|
        = σ * (|c| * (1 + c ^ 2) ^ (σ / 2 - 1)) * |b - a| := by ring
      _ ≤ σ * (1 + c ^ 2) ^ ((σ - 1) / 2) * |b - a| := by gcongr
      _ ≤ σ * (2 ^ (σ - 1) * ((1 + (b - a) ^ 2) ^ ((σ - 1) / 2) +
            (1 + min (a ^ 2) (b ^ 2)) ^ ((σ - 1) / 2))) * |b - a| := by gcongr
      _ = σ * 2 ^ (σ - 1) * |b - a| *
            ((1 + (b - a) ^ 2) ^ ((σ - 1) / 2) +
              (1 + min (a ^ 2) (b ^ 2)) ^ ((σ - 1) / 2)) := by ring
  rcases lt_trichotomy ξ η with hlt | rfl | hgt
  · have h := hstep hlt
    rw [abs_sub_comm ((1 + η ^ 2) ^ (σ / 2)), abs_sub_comm η ξ,
      show (η - ξ) ^ 2 = (ξ - η) ^ 2 by ring] at h
    exact h.trans (by
      have : 0 ≤ σ := by linarith
      gcongr; exact min_le_right _ _)
  · simp
  · exact (hstep hgt).trans (by
      have : 0 ≤ σ := by linarith
      gcongr; exact min_le_left _ _)

/-- **Fractional Kato–Ponce commutator `[⟨D⟩^{σ}, f] g`** as a bounded bilinear operator
`H^{σ}(ℝ) →L[ℂ] H^{σ - 1}(ℝ) →L[ℂ] L²(ℝ)` for `r > 1/2` and `σ ≥ r + 1`. -/
def besselCommCLM {r σ : ℝ} (hr : 1 < 2 * r) (hσ : r + 1 ≤ σ) :
    H^{σ}(ℝ) →L[ℂ] H^{σ - 1}(ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  have hr' : (Module.finrank ℝ ℝ : ℝ) < 2 * r := by rw [Module.finrank_self, Nat.cast_one]; exact hr
  have hσ0 : 0 ≤ σ := by linarith
  have hK_ne : eLpNorm (fun ζ : ℝ ↦ (1 + ‖ζ‖ ^ 2) ^ (-r / 2)) 2 volume ≠ ∞ :=
    (TauCeti.memLp_rpow_neg_one_add_norm_sq (V := ℝ) volume hr').eLpNorm_lt_top.ne
  let C₀ : ℝ :=
    σ * 2 ^ (σ - 1) * (eLpNorm (fun ζ : ℝ ↦ (1 + ‖ζ‖ ^ 2) ^ (-r / 2)) 2 volume).toReal
  (ContinuousLinearMap.compL ℂ H^{σ - 1}(ℝ) (Lp ℂ 2 (volume : Measure ℝ))
      (Lp ℂ 2 (volume : Measure ℝ))
      ((Lp.fourierTransformₗᵢ ℝ ℂ).symm.toContinuousLinearEquiv :
        Lp ℂ 2 volume →L[ℂ] Lp ℂ 2 volume)) ∘L
    mkFourierKernelL2 (E := ℝ) (s₁ := σ) (s₂ := σ - 1)
      (fun p ↦ ((((1 + ‖p.1‖ ^ 2) ^ (σ / 2) - (1 + ‖p.2‖ ^ 2) ^ (σ / 2) : ℝ) : ℂ)))
      (Complex.continuous_ofReal.comp
        (((Function.hasTemperateGrowth_one_add_norm_sq_rpow ℝ (σ / 2)).1.continuous.comp
          continuous_fst).sub
         ((Function.hasTemperateGrowth_one_add_norm_sq_rpow ℝ (σ / 2)).1.continuous.comp
          continuous_snd))).aestronglyMeasurable
      (2 * C₀) (by positivity) fun f g ↦ by
        have hσ1 : 1 ≤ σ := by linarith
        set A₁ : ℝ → ℝ≥0∞ := fun ζ ↦ ENNReal.ofReal ((1 + ‖ζ‖ ^ 2) ^ ((1 - σ) / 2)) *
          ‖(𝓕 f.toLp : Lp ℂ 2 volume) ζ‖ₑ
        set B₁ : ℝ → ℝ≥0∞ := fun η ↦ ‖(𝓕 g.toLp : Lp ℂ 2 volume) η‖ₑ
        set A₂ : ℝ → ℝ≥0∞ := fun ζ ↦ ‖(𝓕 f.toLp : Lp ℂ 2 volume) ζ‖ₑ
        set B₂ : ℝ → ℝ≥0∞ := fun η ↦ ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ ((1 - σ) / 2)) *
          ‖(𝓕 g.toLp : Lp ℂ 2 volume) η‖ₑ
        have hA₁_m : AEMeasurable A₁ volume :=
          ((Function.hasTemperateGrowth_one_add_norm_sq_rpow ℝ
            ((1 - σ) / 2)).1.continuous.aemeasurable.ennreal_ofReal).mul
            (Lp.aestronglyMeasurable _).eNorm
        have hB₁_m : AEMeasurable B₁ volume := (Lp.aestronglyMeasurable _).eNorm
        have hA₂_m : AEMeasurable A₂ volume := (Lp.aestronglyMeasurable _).eNorm
        have hB₂_m : AEMeasurable B₂ volume :=
          ((Function.hasTemperateGrowth_one_add_norm_sq_rpow ℝ
            ((1 - σ) / 2)).1.continuous.aemeasurable.ennreal_ofReal).mul
            (Lp.aestronglyMeasurable _).eNorm
        have hpt : ∀ ξ : ℝ, (∫⁻ η : ℝ,
            ‖((((1 + ‖ξ‖ ^ 2) ^ (σ / 2) - (1 + ‖η‖ ^ 2) ^ (σ / 2) : ℝ) : ℂ)) *
              ((((1 + ‖ξ - η‖ ^ 2) ^ (-σ / 2) : ℝ) : ℂ) * (𝓕 f.toLp : Lp ℂ 2 volume) (ξ - η)) *
              ((((1 + ‖η‖ ^ 2) ^ (-(σ - 1) / 2) : ℝ) : ℂ) *
                (𝓕 g.toLp : Lp ℂ 2 volume) η)‖ₑ) ≤
            ENNReal.ofReal (σ * 2 ^ (σ - 1)) *
              ((∫⁻ η, A₂ (ξ - η) * B₂ η) + (∫⁻ η, A₁ (ξ - η) * B₁ η)) := fun ξ ↦ by
          have hadd := lintegral_add_left' (μ := (volume : Measure ℝ))
            (f := fun η : ℝ ↦ A₂ (ξ - η) * B₂ η) (g := fun η : ℝ ↦ A₁ (ξ - η) * B₁ η)
            ((hA₂_m.comp_quasiMeasurePreserving
              (Measure.measurePreserving_sub_left volume ξ).quasiMeasurePreserving).mul hB₂_m)
          rw [← hadd, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_mono fun η ↦ ?_
          simp only [eNorm_mul, enorm_ofReal_one_add_sq_rpow_real, A₁, B₁, A₂, B₂]
          have hmv : ‖(((1 + ‖ξ‖ ^ 2) ^ (σ / 2) - (1 + ‖η‖ ^ 2) ^ (σ / 2) : ℝ) : ℂ)‖ₑ ≤
              ENNReal.ofReal (σ * 2 ^ (σ - 1)) *
                (ENNReal.ofReal ((1 + ‖ξ - η‖ ^ 2) ^ (σ / 2)) +
                  ENNReal.ofReal ((1 + ‖ξ - η‖ ^ 2) ^ ((1 : ℝ) / 2)) *
                    ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ ((σ - 1) / 2))) := by
            rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
              ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have h1 : |ξ - η| ≤ (1 + ‖ξ - η‖ ^ 2) ^ ((1 : ℝ) / 2) := by
              rw [← Real.sqrt_eq_rpow]
              exact Real.le_sqrt_of_sq_le (by rw [Real.norm_eq_abs, sq_abs]; linarith)
            have h2 := abs_one_add_sq_rpow_sub_le hσ1 ξ η
            simp only [Real.norm_eq_abs, sq_abs] at h1 ⊢
            calc |(1 + ξ ^ 2) ^ (σ / 2) - (1 + η ^ 2) ^ (σ / 2)|
                ≤ σ * 2 ^ (σ - 1) * |ξ - η| *
                    ((1 + (ξ - η) ^ 2) ^ ((σ - 1) / 2) + (1 + η ^ 2) ^ ((σ - 1) / 2)) := h2
              _ ≤ σ * 2 ^ (σ - 1) * (1 + (ξ - η) ^ 2) ^ ((1 : ℝ) / 2) *
                    ((1 + (ξ - η) ^ 2) ^ ((σ - 1) / 2) +
                      (1 + η ^ 2) ^ ((σ - 1) / 2)) := by gcongr
              _ = σ * 2 ^ (σ - 1) *
                    ((1 + (ξ - η) ^ 2) ^ ((1 : ℝ) / 2) * (1 + (ξ - η) ^ 2) ^ ((σ - 1) / 2) +
                      (1 + (ξ - η) ^ 2) ^ ((1 : ℝ) / 2) *
                        (1 + η ^ 2) ^ ((σ - 1) / 2)) := by ring
              _ = _ := by rw [← Real.rpow_add (by positivity)]; congr 3; ring
          have hc_s : ENNReal.ofReal ((1 + ‖ξ - η‖ ^ 2) ^ (σ / 2)) *
              ENNReal.ofReal ((1 + ‖ξ - η‖ ^ 2) ^ (-σ / 2)) = 1 := by
            rw [rpow_cancel_enorm_real]; simp
          have hc_1 : ENNReal.ofReal ((1 + ‖ξ - η‖ ^ 2) ^ ((1 : ℝ) / 2)) *
              ENNReal.ofReal ((1 + ‖ξ - η‖ ^ 2) ^ (-σ / 2)) =
              ENNReal.ofReal ((1 + ‖ξ - η‖ ^ 2) ^ ((1 - σ) / 2)) := by
            rw [rpow_cancel_enorm_real, ← sub_eq_add_neg]
          have hc_s1 : ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ ((σ - 1) / 2)) *
              ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ (-(σ - 1) / 2)) = 1 := by
            rw [rpow_cancel_enorm_real]; simp
          have h_exp : (-(σ - 1) / 2 : ℝ) = (1 - σ) / 2 := by ring
          calc _ ≤ (ENNReal.ofReal (σ * 2 ^ (σ - 1)) *
                  (ENNReal.ofReal ((1 + ‖ξ - η‖ ^ 2) ^ (σ / 2)) +
                    ENNReal.ofReal ((1 + ‖ξ - η‖ ^ 2) ^ ((1 : ℝ) / 2)) *
                      ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ ((σ - 1) / 2)))) *
                  (ENNReal.ofReal ((1 + ‖ξ - η‖ ^ 2) ^ (-σ / 2)) *
                    ‖(𝓕 f.toLp : Lp ℂ 2 volume) (ξ - η)‖ₑ) *
                  (ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ (-(σ - 1) / 2)) *
                    ‖(𝓕 g.toLp : Lp ℂ 2 volume) η‖ₑ) := by gcongr
            _ = ENNReal.ofReal (σ * 2 ^ (σ - 1)) *
                  (((ENNReal.ofReal ((1 + ‖ξ - η‖ ^ 2) ^ (σ / 2)) *
                      ENNReal.ofReal ((1 + ‖ξ - η‖ ^ 2) ^ (-σ / 2))) *
                    ‖(𝓕 f.toLp : Lp ℂ 2 volume) (ξ - η)‖ₑ *
                    (ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ (-(σ - 1) / 2)) *
                      ‖(𝓕 g.toLp : Lp ℂ 2 volume) η‖ₑ)) +
                   ((ENNReal.ofReal ((1 + ‖ξ - η‖ ^ 2) ^ ((1 : ℝ) / 2)) *
                      ENNReal.ofReal ((1 + ‖ξ - η‖ ^ 2) ^ (-σ / 2))) *
                    ‖(𝓕 f.toLp : Lp ℂ 2 volume) (ξ - η)‖ₑ *
                    ((ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ ((σ - 1) / 2)) *
                      ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ (-(σ - 1) / 2))) *
                      ‖(𝓕 g.toLp : Lp ℂ 2 volume) η‖ₑ))) := by ring
            _ = _ := by rw [hc_s, hc_1, hc_s1, one_mul, one_mul, h_exp]
        have hm_lhs : AEStronglyMeasurable (fun ξ : ℝ ↦ ∫⁻ η : ℝ,
            ‖((((1 + ‖ξ‖ ^ 2) ^ (σ / 2) - (1 + ‖η‖ ^ 2) ^ (σ / 2) : ℝ) : ℂ)) *
              ((((1 + ‖ξ - η‖ ^ 2) ^ (-σ / 2) : ℝ) : ℂ) * (𝓕 f.toLp : Lp ℂ 2 volume) (ξ - η)) *
              ((((1 + ‖η‖ ^ 2) ^ (-(σ - 1) / 2) : ℝ) : ℂ) * (𝓕 g.toLp : Lp ℂ 2 volume) η)‖ₑ)
            volume :=
          (((Complex.continuous_ofReal.comp
            (((Function.hasTemperateGrowth_one_add_norm_sq_rpow ℝ (σ / 2)).1.continuous.comp
              continuous_fst).sub
             ((Function.hasTemperateGrowth_one_add_norm_sq_rpow ℝ (σ / 2)).1.continuous.comp
              continuous_snd))).aestronglyMeasurable.mul
            (((Complex.continuous_ofReal.comp (Function.hasTemperateGrowth_one_add_norm_sq_rpow ℝ
              (-σ / 2)).1.continuous).aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)
              ).comp_quasiMeasurePreserving (quasiMeasurePreserving_sub volume volume))).mul
            ((Complex.continuous_ofReal.comp (Function.hasTemperateGrowth_one_add_norm_sq_rpow ℝ
              (-(σ - 1) / 2)).1.continuous).aestronglyMeasurable.mul
              (Lp.aestronglyMeasurable _)).comp_snd).eNorm.lintegral_prod_right'
            |>.aestronglyMeasurable
        have hm₁ : AEStronglyMeasurable (fun ξ : ℝ ↦ ∫⁻ η, A₁ (ξ - η) * B₁ η) volume := by
          have : (fun ξ : ℝ ↦ ∫⁻ η, A₁ (ξ - η) * B₁ η) = B₁ ⋆ₗ A₁ := by
            funext ξ; rw [lconvolution_def]
            exact lintegral_congr fun η ↦ by rw [mul_comm, neg_add_eq_sub]
          rw [this]; exact (aemeasurable_lconvolution hB₁_m hA₁_m).aestronglyMeasurable
        have hm₂ : AEStronglyMeasurable (fun ξ : ℝ ↦ ∫⁻ η, A₂ (ξ - η) * B₂ η) volume := by
          have : (fun ξ : ℝ ↦ ∫⁻ η, A₂ (ξ - η) * B₂ η) = B₂ ⋆ₗ A₂ := by
            funext ξ; rw [lconvolution_def]
            exact lintegral_congr fun η ↦ by rw [mul_comm, neg_add_eq_sub]
          rw [this]; exact (aemeasurable_lconvolution hB₂_m hA₂_m).aestronglyMeasurable
        have hK_mono : eLpNorm (fun ζ : ℝ ↦ (1 + ‖ζ‖ ^ 2) ^ (-(σ - 1) / 2)) 2 volume ≤
            eLpNorm (fun ζ : ℝ ↦ (1 + ‖ζ‖ ^ 2) ^ (-r / 2)) 2 volume :=
          eLpNorm_mono_ae ((Function.hasTemperateGrowth_one_add_norm_sq_rpow ℝ
            (-(σ - 1) / 2)).1.continuous.aestronglyMeasurable) (.of_forall fun ζ ↦ by
              have hpos₁ : 0 ≤ (1 + ‖ζ‖ ^ 2) ^ (-(σ - 1) / 2) := by positivity
              have hpos₂ : 0 ≤ (1 + ‖ζ‖ ^ 2) ^ (-r / 2) := by positivity
              rw [Real.norm_of_nonneg hpos₁, Real.norm_of_nonneg hpos₂]
              exact Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖ζ‖]) (by linarith))
        have hA₁_le : eLpNorm A₁ 1 volume ≤
            eLpNorm (fun ζ : ℝ ↦ (1 + ‖ζ‖ ^ 2) ^ (-r / 2)) 2 volume * ‖f‖ₑ :=
          (eLpNorm_enorm_rpow_mul_fourier_le (E := ℝ) (s := σ) (a := 1) f).trans (by gcongr)
        have hB₂_le : eLpNorm B₂ 1 volume ≤
            eLpNorm (fun ζ : ℝ ↦ (1 + ‖ζ‖ ^ 2) ^ (-r / 2)) 2 volume * ‖g‖ₑ := by
          have h0 := eLpNorm_enorm_rpow_mul_fourier_le (E := ℝ) (s := σ - 1) (a := 0) g
          have heq1 : (0 - (σ - 1)) / 2 = (1 - σ) / 2 := by ring
          have heq2 : (-(σ - 1 - 0)) / 2 = -(σ - 1) / 2 := by ring
          change eLpNorm (fun ζ : ℝ ↦ ENNReal.ofReal ((1 + ‖ζ‖ ^ 2) ^ ((0 - (σ - 1)) / 2)) *
              ‖(𝓕 g.toLp : Lp ℂ 2 volume) ζ‖ₑ) 1 volume ≤
            eLpNorm (fun ζ : ℝ ↦ (1 + ‖ζ‖ ^ 2) ^ (-(σ - 1 - 0) / 2)) 2 volume * ‖g‖ₑ at h0
          rw [heq1, sub_zero] at h0
          exact h0.trans (by gcongr)
        calc eLpNorm _ 2 volume
            ≤ eLpNorm (fun ξ ↦ ENNReal.ofReal (σ * 2 ^ (σ - 1)) *
                ((∫⁻ η, A₂ (ξ - η) * B₂ η) + (∫⁻ η, A₁ (ξ - η) * B₁ η))) 2 volume :=
              eLpNorm_mono_eNorm hm_lhs fun ξ ↦ by rw [eNorm_eq_self, eNorm_eq_self]; exact hpt ξ
          _ = ENNReal.ofReal (σ * 2 ^ (σ - 1)) *
                eLpNorm (fun ξ ↦ (∫⁻ η, A₂ (ξ - η) * B₂ η) +
                  (∫⁻ η, A₁ (ξ - η) * B₁ η)) 2 volume :=
              eLpNorm_const_mul_ennreal (hm₂.add hm₁)
          _ ≤ ENNReal.ofReal (σ * 2 ^ (σ - 1)) *
                (eLpNorm (fun ξ ↦ ∫⁻ η, A₂ (ξ - η) * B₂ η) 2 volume +
                  eLpNorm (fun ξ ↦ ∫⁻ η, A₁ (ξ - η) * B₁ η) 2 volume) := by
              gcongr
              exact eLpNorm_add_le (f := fun ξ ↦ ∫⁻ η, A₂ (ξ - η) * B₂ η)
                (g := fun ξ ↦ ∫⁻ η, A₁ (ξ - η) * B₁ η) one_le_two
          _ ≤ ENNReal.ofReal (σ * 2 ^ (σ - 1)) *
                (eLpNorm A₂ 2 volume * eLpNorm B₂ 1 volume +
                  eLpNorm A₁ 1 volume * eLpNorm B₁ 2 volume) := by
              gcongr
              · exact eLpNorm_lintegral_sub_mul_le' hA₂_m hB₂_m
              · exact eLpNorm_lintegral_sub_mul_le hA₁_m hB₁_m
          _ ≤ ENNReal.ofReal (σ * 2 ^ (σ - 1)) *
                (‖f‖ₑ * (eLpNorm (fun ζ : ℝ ↦ (1 + ‖ζ‖ ^ 2) ^ (-r / 2)) 2 volume * ‖g‖ₑ) +
                  (eLpNorm (fun ζ : ℝ ↦ (1 + ‖ζ‖ ^ 2) ^ (-r / 2)) 2 volume * ‖f‖ₑ) * ‖g‖ₑ) := by
              gcongr
              · exact (eLpNorm_enorm_fourier σ f).le
              · exact (eLpNorm_enorm_fourier (σ - 1) g).le
          _ = _ := by
              simp only [C₀, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2),
                ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ σ * 2 ^ (σ - 1)),
                ENNReal.ofReal_toReal hK_ne, ENNReal.ofReal_ofNat]
              ring

/-- Fourier-kernel a.e. formula for `besselCommCLM`. -/
theorem coeFn_fourier_besselCommCLM {r σ : ℝ} (hr : 1 < 2 * r) (hσ : r + 1 ≤ σ)
    (f : H^{σ}(ℝ)) (g : H^{σ - 1}(ℝ)) :
    (𝓕 (besselCommCLM hr hσ f g) : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume] fun ξ : ℝ ↦
      ∫ η : ℝ, ((((1 + ‖ξ‖ ^ 2) ^ (σ / 2) - (1 + ‖η‖ ^ 2) ^ (σ / 2) : ℝ) : ℂ)) *
        ((((1 + ‖ξ - η‖ ^ 2) ^ (-σ / 2) : ℝ) : ℂ) * (𝓕 f.toLp : Lp ℂ 2 volume) (ξ - η)) *
        ((((1 + ‖η‖ ^ 2) ^ (-(σ - 1) / 2) : ℝ) : ℂ) * (𝓕 g.toLp : Lp ℂ 2 volume) η) := by
  dsimp only [besselCommCLM, comp_apply, compL_apply]
  change (Lp.fourierTransformₗᵢ ℝ ℂ ((Lp.fourierTransformₗᵢ ℝ ℂ).symm _) : ℝ → ℂ) =ᵐ[volume] _
  rw [(Lp.fourierTransformₗᵢ ℝ ℂ).apply_symm_apply]
  exact coeFn_mkFourierKernelL2 _ _ _ _ _ f g

private theorem ae_integrable_l1_mul_l2_sub (f₁ : Lp ℂ 1 (volume : Measure ℝ))
    (h : Lp ℂ 2 (volume : Measure ℝ)) :
    ∀ᵐ ξ : ℝ ∂volume, Integrable (fun t : ℝ ↦ f₁ t * h (ξ - t)) volume := by
  have hlt : eLpNorm ((fun t ↦ ‖f₁ t‖ₑ) ⋆ₗ (fun t ↦ ‖h t‖ₑ)) 2 volume < ∞ :=
    (eLpNorm_lconvolution_le le_rfl one_le_two (by rw [inv_one])
      (L1.integrable_coeFn f₁).aestronglyMeasurable.eNorm
      (Lp.aestronglyMeasurable h).eNorm).trans_lt
      (ENNReal.mul_lt_top (by
        rw [eLpNorm_eNorm _ (L1.integrable_coeFn f₁).aestronglyMeasurable]
        exact (memLp_one_iff_integrable.2 (L1.integrable_coeFn f₁)).eLpNorm_lt_top)
        (by rw [eLpNorm_eNorm _ (Lp.aestronglyMeasurable h)]; exact Lp.eLpNorm_lt_top h))
  have hlin : ∫⁻ ξ, (((fun t ↦ ‖f₁ t‖ₑ) ⋆ₗ (fun t ↦ ‖h t‖ₑ)) ξ) ^ (2 : ℝ) < ∞ := by
    simpa [ENNReal.toReal_ofNat, eNorm_eq_self] using
      lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top hlt
  filter_upwards [ae_lt_top' ((aemeasurable_lconvolution
      (L1.integrable_coeFn f₁).aestronglyMeasurable.eNorm
      (Lp.aestronglyMeasurable h).eNorm).pow_const 2) hlin.ne] with ξ hξ
  refine ⟨(L1.integrable_coeFn f₁).aestronglyMeasurable.mul
    ((Lp.aestronglyMeasurable h).comp_quasiMeasurePreserving
      (Measure.measurePreserving_sub_left volume ξ).quasiMeasurePreserving), ?_⟩
  rw [HasFiniteIntegral]
  have hfin : ((fun t ↦ ‖f₁ t‖ₑ) ⋆ₗ (fun t ↦ ‖h t‖ₑ)) ξ < ∞ := by
    by_contra htop; rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos two_pos] at hξ; exact lt_irrefl ∞ hξ
  have heq : (∫⁻ a : ℝ, ‖f₁ a * h (ξ - a)‖ₑ) =
      ((fun t ↦ ‖f₁ t‖ₑ) ⋆ₗ (fun t ↦ ‖h t‖ₑ)) ξ := by
    rw [lconvolution_def]
    exact lintegral_congr fun a ↦ by rw [eNorm_mul, neg_add_eq_sub]
  rwa [heq]

/-- **Algebraic identity for `besselCommCLM`**: for `f, g ∈ H^{σ}(ℝ)`,
`besselCommCLM hr hσ f (inclusion _ g) = (mulCLM _ f g).toLp - (toLinftyCLM _ f • g.toLp)`. -/
theorem besselCommCLM_inclusion {r σ : ℝ} (hr : 1 < 2 * r) (hσ : r + 1 ≤ σ) (f g : H^{σ}(ℝ)) :
    besselCommCLM hr hσ f (inclusion (by linarith) g) =
      (mulCLM (by rw [Module.finrank_self, Nat.cast_one]; linarith) f g).toLp -
        (toLinftyCLM (by rw [Module.finrank_self, Nat.cast_one]; linarith) f • g.toLp :
          Lp ℂ 2 (volume : Measure ℝ)) := by
  have hσ_alg : (Module.finrank ℝ ℝ : ℝ) < 2 * σ := by
    rw [Module.finrank_self, Nat.cast_one]; linarith
  have hσ0 : 0 ≤ σ := by linarith
  obtain ⟨f₁, hf₁, hf_rel⟩ := exists_fourier_toL1 hσ_alg f
  obtain ⟨g₁, hg₁, hg_rel⟩ := exists_fourier_toL1 hσ_alg g
  obtain ⟨w, hw, hw_rel⟩ := exists_fourier_toL1 hσ_alg (mulCLM hσ_alg f g)
  have hconv := fourier_mulCLM_eq_convolution hσ_alg hf₁ hg₁
  have hw_eq : w = ((L1.integrable_coeFn f₁).integrable_convolution (mul ℂ ℂ)
      (L1.integrable_coeFn g₁)).toL1 _ :=
    LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ)
      (μ := volume) (p := 1)) (by simpa using hw.symm.trans hconv)
  have hfg2 : (𝓕 (toLinftyCLM hσ_alg f • g.toLp : Lp ℂ 2 volume) : Lp ℂ 2 volume) =ᵐ[volume]
      fun ξ : ℝ ↦ ((f₁ : ℝ → ℂ) ⋆[mul ℂ ℂ] (𝓕 g.toLp : Lp ℂ 2 volume)) ξ := by
    have hinv_f : (toLinftyCLM hσ_alg f : ℝ → ℂ) =ᵐ[volume] 𝓕⁻ (f₁ : ℝ → ℂ) := by
      have hf' : 𝓕 ((inclusion hσ0 f).toLp : 𝓢'(ℝ, ℂ)) = f₁ := by rwa [toDistr_toLp_inclusion]
      filter_upwards [coeFn_toLinftyCLM hσ_alg f,
        inclusion_toLp_ae_eq_toZeroAtInftyCLM hσ_alg hσ0 f,
        Lp.ae_eq_fourierInv_of_fourier_eq hf'] with x h₁ h₂ h₃
      rw [h₁, ← h₂, h₃]
    have hconv_mem : ∀ h : Lp ℂ 2 (volume : Measure ℝ),
        MemLp ((f₁ : ℝ → ℂ) ⋆[mul ℂ ℂ] (𝓕 h : Lp ℂ 2 volume)) 2 volume := fun h ↦
      (eLpNorm_convolution_le (mul ℂ ℂ) (L1.integrable_coeFn f₁).aestronglyMeasurable
          (Lp.aestronglyMeasurable _) one_le_two).trans_lt
        (ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_lt_top
          (memLp_one_iff_integrable.2 (L1.integrable_coeFn f₁)).eLpNorm_lt_top)
          (Lp.eLpNorm_lt_top _))
    set L₁ : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
      (Lp.fourierTransformₗᵢ ℝ ℂ).toContinuousLinearEquiv.toContinuousLinearMap ∘L
        (lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).holderL volume ∞ 2 2 (toLinftyCLM hσ_alg f)
    set L₂ : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
      LinearMap.mkContinuous
        { toFun := fun h ↦ (hconv_mem h).toLp _
          map_add' := fun h₁ h₂ ↦ Lp.ext <| by
            filter_upwards [(hconv_mem (h₁ + h₂)).coeFn_toLp,
              Lp.coeFn_add ((hconv_mem h₁).toLp _) ((hconv_mem h₂).toLp _),
              (hconv_mem h₁).coeFn_toLp, (hconv_mem h₂).coeFn_toLp,
              ae_integrable_l1_mul_l2_sub f₁ (𝓕 h₁),
              ae_integrable_l1_mul_l2_sub f₁ (𝓕 h₂)] with ξ ha hadd hb₁ hb₂ hi₁ hi₂
            rw [ha, hadd, Pi.add_apply, hb₁, hb₂, FourierTransform.fourier_add,
              convolution_def, convolution_def, convolution_def]
            simp only [mul_apply']
            rw [← integral_add hi₁ hi₂]
            refine integral_congr_ae ?_
            have hsh := (Measure.measurePreserving_sub_left (volume : Measure ℝ) ξ
              ).quasiMeasurePreserving.ae (Lp.coeFn_add (𝓕 h₁) (𝓕 h₂))
            filter_upwards [hsh] with t ht
            rw [ht, Pi.add_apply, mul_add]
          map_smul' := fun c h ↦ Lp.ext <| by
            filter_upwards [(hconv_mem (c • h)).coeFn_toLp,
              Lp.coeFn_smul c ((hconv_mem h).toLp _), (hconv_mem h).coeFn_toLp] with ξ ha hsm hb
            rw [ha, RingHom.id_apply, hsm, Pi.smul_apply, smul_eq_mul, hb,
              FourierTransform.fourier_smul, convolution_def, convolution_def,
              ← integral_const_mul]
            refine integral_congr_ae ?_
            have hsh := (Measure.measurePreserving_sub_left (volume : Measure ℝ) ξ
              ).quasiMeasurePreserving.ae (Lp.coeFn_smul c (𝓕 h))
            filter_upwards [hsh] with t ht
            simp only [mul_apply']
            rw [ht, Pi.smul_apply, smul_eq_mul]; ring }
        (‖mul ℂ ℂ‖ * ‖f₁‖) fun h ↦ by
          change ‖(hconv_mem h).toLp _‖ ≤ ‖mul ℂ ℂ‖ * ‖f₁‖ * ‖h‖
          rw [Lp.norm_toLp]
          refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
          refine (eLpNorm_convolution_le (mul ℂ ℂ) (L1.integrable_coeFn f₁).aestronglyMeasurable
            (Lp.aestronglyMeasurable _) one_le_two).trans ?_
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (norm_nonneg _),
            ofReal_norm, ofReal_norm, ofReal_norm, ← Lp.eNorm_def, ← Lp.eNorm_def,
            show (𝓕 h : Lp ℂ 2 volume) = Lp.fourierTransformₗᵢ ℝ ℂ h from rfl,
            (Lp.fourierTransformₗᵢ ℝ ℂ).eNorm_map]
    have hL_eq : L₁ = L₂ := by
      have hdense : DenseRange (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure ℝ)) :=
        SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
      exact ContinuousLinearMap.ext fun h ↦ congrFun
        (hdense.equalizer L₁.continuous L₂.continuous (funext fun ψ ↦ by
        change 𝓕 (toLinftyCLM hσ_alg f • ψ.toLp 2 : Lp ℂ 2 volume) = (hconv_mem (ψ.toLp 2)).toLp _
        have hconv_int := (L1.integrable_coeFn f₁).integrable_convolution (mul ℂ ℂ)
          ((𝓕 ψ).integrable (μ := volume))
        have hprod_ae : (toLinftyCLM hσ_alg f • ψ.toLp 2 : Lp ℂ 2 volume) =ᵐ[volume]
            𝓕⁻ ((f₁ : ℝ → ℂ) ⋆[mul ℂ ℂ] ((𝓕 ψ : 𝓢(ℝ, ℂ)) : ℝ → ℂ)) := by
          filter_upwards [Lp.coeFn_lpSMul (r := 2) (toLinftyCLM hσ_alg f) (ψ.toLp 2),
            ψ.coeFn_toLp 2 volume, hinv_f] with x h₁ h₂ h₃
          have hψ_inv : 𝓕⁻ ((𝓕 ψ : 𝓢(ℝ, ℂ)) : ℝ → ℂ) x = ψ x := by
            rw [← SchwartzMap.fourierInv_coe (𝓕 ψ), FourierTransform.fourierInv_fourier_eq]
          rw [h₁, Pi.smul_apply', smul_eq_mul, h₂, h₃,
            Real.fourierInv_mul_convolution_eq (L1.integrable_coeFn f₁)
              ((𝓕 ψ).integrable (μ := volume)) x,
            hψ_inv]
        have hdist : (((𝓕 (toLinftyCLM hσ_alg f • ψ.toLp 2 : Lp ℂ 2 volume) : Lp ℂ 2 volume) :
              𝓢'(ℝ, ℂ))) = (hconv_int.toL1 _ : Lp ℂ 1 volume) := by
          have hft := Lp.fourier_toTemperedDistribution_eq
            (toLinftyCLM hσ_alg f • ψ.toLp 2 (volume : Measure ℝ) : Lp ℂ 2 (volume : Measure ℝ))
          rw [← hft]
          suffices h0 : ((toLinftyCLM hσ_alg f • ψ.toLp 2 : Lp ℂ 2 volume) : 𝓢'(ℝ, ℂ)) =
              𝓕⁻ ((hconv_int.toL1 _ : Lp ℂ 1 volume) : 𝓢'(ℝ, ℂ)) by
            rw [h0, FourierTransform.fourier_fourierInv_eq]
          ext φ
          rw [Lp.fourierInv_toTemperedDistribution_apply _ hconv_int hconv_int.coeFn_toL1,
            Lp.toTemperedDistribution_apply]
          exact integral_congr_ae (hprod_ae.mono fun x hx ↦ congrArg (φ x • ·) hx)
        have hae1 : (𝓕 (toLinftyCLM hσ_alg f • ψ.toLp 2 : Lp ℂ 2 volume) : Lp ℂ 2 volume)
            =ᵐ[volume] ((f₁ : ℝ → ℂ) ⋆[mul ℂ ℂ] ((𝓕 ψ : 𝓢(ℝ, ℂ)) : ℝ → ℂ)) := by
          refine Lp.ae_eq_of_toTemperedDistribution_apply_eq _ hconv_int.locallyIntegrable
            fun φ ↦ ?_
          rw [hdist, Lp.toTemperedDistribution_apply]
          exact integral_congr_ae (hconv_int.coeFn_toL1.mono fun ξ hξ ↦ congrArg (φ ξ • ·) hξ)
        have hae2 : ((hconv_mem (ψ.toLp 2)).toLp _ : Lp ℂ 2 volume) =ᵐ[volume]
            ((f₁ : ℝ → ℂ) ⋆[mul ℂ ℂ] ((𝓕 ψ : 𝓢(ℝ, ℂ)) : ℝ → ℂ)) := by
          have hFψ : 𝓕 (ψ.toLp 2 : Lp ℂ 2 volume) = (𝓕 ψ).toLp 2 :=
            SchwartzMap.toLp_fourier_eq ψ
          filter_upwards [(hconv_mem (ψ.toLp 2)).coeFn_toLp] with ξ hξ
          rw [hξ, convolution_def, convolution_def]
          refine integral_congr_ae ?_
          have hsh := (Measure.measurePreserving_sub_left (volume : Measure ℝ) ξ
            ).quasiMeasurePreserving.ae (hFψ ▸ (𝓕 ψ).coeFn_toLp 2 volume)
          filter_upwards [hsh] with t ht
          simp only [mul_apply']
          rw [ht]
        exact Lp.ext (hae1.trans hae2.symm))) h
    have happ := congrArg (fun T : Lp ℂ 2 volume →L[ℂ] Lp ℂ 2 volume ↦ T g.toLp) hL_eq
    change 𝓕 (toLinftyCLM hσ_alg f • g.toLp : Lp ℂ 2 volume) = (hconv_mem g.toLp).toLp _ at happ
    rw [happ]
    exact (hconv_mem g.toLp).coeFn_toLp
  refine (Lp.fourierTransformₗᵢ ℝ ℂ).injective (Lp.ext ?_)
  have hσ1_le : σ - 1 ≤ σ := by linarith
  have hL := coeFn_fourier_besselCommCLM hr hσ f (inclusion hσ1_le g)
  have hF_ae : (fun ζ : ℝ ↦ (((1 + ‖ζ‖ ^ 2) ^ (-σ / 2) : ℝ) : ℂ) *
      (𝓕 f.toLp : Lp ℂ 2 volume) ζ) =ᵐ[volume] (f₁ : ℝ → ℂ) := by
    filter_upwards [hf_rel] with ζ hζ
    rw [hζ, ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add (by positivity),
      show -σ / 2 + σ / 2 = 0 by ring, Real.rpow_zero, Complex.ofReal_one, one_mul]
  have hG_ae : (fun η : ℝ ↦ (((1 + ‖η‖ ^ 2) ^ (-(σ - 1) / 2) : ℝ) : ℂ) *
      (𝓕 (inclusion hσ1_le g).toLp : Lp ℂ 2 volume) η) =ᵐ[volume] (g₁ : ℝ → ℂ) := by
    filter_upwards [fourier_toLp_inclusion hσ1_le g, hg_rel] with η h₁ h₂
    rw [h₁, smul_eq_mul, h₂, ← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity),
      show -(σ - 1) / 2 + (σ - 1 - σ) / 2 + σ / 2 = 0 by ring,
      Real.rpow_zero, Complex.ofReal_one, one_mul]
  have hconv_ex₁ :=
    (L1.integrable_coeFn f₁).ae_convolution_exists (mul ℂ ℂ) (L1.integrable_coeFn g₁)
  have hconv_ex₂ :
      ∀ᵐ ξ : ℝ ∂volume, Integrable (fun η : ℝ ↦ f₁ (ξ - η) * (𝓕 g.toLp : Lp ℂ 2 volume) η) := by
    filter_upwards [ae_integrable_l1_mul_l2_sub f₁ (𝓕 g.toLp)] with ξ hξ
    have h := hξ.comp_sub_left ξ
    exact h.congr (.of_forall fun η ↦ by simp [sub_sub_cancel])
  have hF_diff : 𝓕 ((mulCLM hσ_alg f g).toLp -
        (toLinftyCLM hσ_alg f • g.toLp : Lp ℂ 2 volume)) =
      𝓕 (mulCLM hσ_alg f g).toLp - 𝓕 (toLinftyCLM hσ_alg f • g.toLp : Lp ℂ 2 volume) := by
    rw [sub_eq_add_neg, FourierTransform.fourier_add, FourierTransform.fourier_neg,
      ← sub_eq_add_neg]
  filter_upwards [hL, Lp.coeFn_sub (𝓕 (mulCLM hσ_alg f g).toLp)
      (𝓕 (toLinftyCLM hσ_alg f • g.toLp : Lp ℂ 2 volume)),
    hw_rel, hw_eq ▸ ((L1.integrable_coeFn f₁).integrable_convolution (mul ℂ ℂ)
      (L1.integrable_coeFn g₁)).coeFn_toL1, hfg2, hconv_ex₁, hconv_ex₂] with
      ξ h₁ hsub hw1 hwc h2 hex1 hex2
  change (𝓕 (besselCommCLM hr hσ f (inclusion hσ1_le g)) : Lp ℂ 2 volume) ξ =
    (𝓕 ((mulCLM hσ_alg f g).toLp -
      (toLinftyCLM hσ_alg f • g.toLp : Lp ℂ 2 volume)) : Lp ℂ 2 volume) ξ
  rw [hF_diff, hsub, Pi.sub_apply, h₁, hw1, hwc, h2]
  have hconv_sub1 : ((f₁ : ℝ → ℂ) ⋆[mul ℂ ℂ] (g₁ : ℝ → ℂ)) ξ =
      ∫ η : ℝ, f₁ (ξ - η) * g₁ η := by
    rw [convolution_def,
      ← integral_sub_left_eq_self (fun η ↦ mul ℂ ℂ (f₁ η) (g₁ (ξ - η))) volume ξ]
    simp [mul_apply']
  have hconv_sub2 : ((f₁ : ℝ → ℂ) ⋆[mul ℂ ℂ] (𝓕 g.toLp : Lp ℂ 2 volume)) ξ =
      ∫ η : ℝ, f₁ (ξ - η) * (𝓕 g.toLp : Lp ℂ 2 volume) η := by
    rw [convolution_def, ← integral_sub_left_eq_self
      (fun η ↦ mul ℂ ℂ (f₁ η) ((𝓕 g.toLp : Lp ℂ 2 volume) (ξ - η))) volume ξ]
    simp [mul_apply']
  have hi₁ : Integrable (fun η : ℝ ↦
      (((1 + ‖ξ‖ ^ 2) ^ (σ / 2) : ℝ) : ℂ) * (f₁ (ξ - η) * g₁ η)) := by
    have h := (hex1.const_mul (((1 + ‖ξ‖ ^ 2) ^ (σ / 2) : ℝ) : ℂ)).comp_sub_left ξ
    exact h.congr (.of_forall fun η ↦ by simp [mul_apply'])
  rw [hconv_sub1, hconv_sub2, ← integral_const_mul, ← integral_sub hi₁ hex2]
  refine integral_congr_ae ?_
  have hF_sh := (Measure.measurePreserving_sub_left (volume : Measure ℝ) ξ
    ).quasiMeasurePreserving.ae hF_ae
  filter_upwards [hF_sh, hG_ae, hg_rel] with η hη₁ hη₂ hη₃
  rw [hη₁, hη₂, hη₃, Complex.ofReal_sub]; ring

/-- **Fractional Kato–Ponce commutator bound** (`r > 1/2`, `σ ≥ r + 1`):
`‖[⟨D⟩^{σ}, f] g‖_{L²} ≤ C (‖∂_x f‖_{H^r} ‖g‖_{H^{σ - 1}} + ‖f‖_{H^σ} ‖g‖_{H^r})`. -/
theorem exists_norm_besselCommCLM_le {r σ : ℝ} (hr : 1 < 2 * r) (hσ : r + 1 ≤ σ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : H^{σ}(ℝ)) (g : H^{σ - 1}(ℝ)),
      ‖besselCommCLM hr hσ f g‖ ≤
        C * (‖inclusion (by linarith : r ≤ σ - 1) (derivCLM σ f)‖ * ‖g‖ +
          ‖f‖ * ‖inclusion (by linarith : r ≤ σ - 1) g‖) := by
  have hr' : (Module.finrank ℝ ℝ : ℝ) < 2 * r := by rw [Module.finrank_self, Nat.cast_one]; exact hr
  have hK_ne : eLpNorm (fun ζ : ℝ ↦ (1 + ‖ζ‖ ^ 2) ^ (-r / 2)) 2 volume ≠ ∞ :=
    (TauCeti.memLp_rpow_neg_one_add_norm_sq (V := ℝ) volume hr').eLpNorm_lt_top.ne
  set K₀ : ℝ := (eLpNorm (fun ζ : ℝ ↦ (1 + ‖ζ‖ ^ 2) ^ (-r / 2)) 2 volume).toReal
  have hσ1 : 1 ≤ σ := by linarith
  refine ⟨σ * 2 ^ (σ - 1) * K₀ * (1 + (2 * Real.pi)⁻¹), by positivity, fun f g ↦ ?_⟩
  rw [← (Lp.fourierTransformₗᵢ ℝ ℂ).norm_map]
  have hF := coeFn_fourier_besselCommCLM hr hσ f g
  set A₁ : ℝ → ℝ≥0∞ := fun ζ ↦ ENNReal.ofReal ((2 * Real.pi)⁻¹) *
    (ENNReal.ofReal ((1 + ‖ζ‖ ^ 2) ^ (-r / 2)) *
      ‖(𝓕 (inclusion (by linarith : r ≤ σ - 1) (derivCLM σ f)).toLp : Lp ℂ 2 volume) ζ‖ₑ)
  set B₁ : ℝ → ℝ≥0∞ := fun η ↦ ‖(𝓕 g.toLp : Lp ℂ 2 volume) η‖ₑ
  set A₂ : ℝ → ℝ≥0∞ := fun ζ ↦ ‖(𝓕 f.toLp : Lp ℂ 2 volume) ζ‖ₑ
  set B₂ : ℝ → ℝ≥0∞ := fun η ↦ ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ (-r / 2)) *
    ‖(𝓕 (inclusion (by linarith : r ≤ σ - 1) g).toLp : Lp ℂ 2 volume) η‖ₑ
  have hA₁_m : AEMeasurable A₁ volume := aemeasurable_const.mul
    (((Function.hasTemperateGrowth_one_add_norm_sq_rpow ℝ
      (-r / 2)).1.continuous.aemeasurable.ennreal_ofReal).mul (Lp.aestronglyMeasurable _).eNorm)
  have hB₁_m : AEMeasurable B₁ volume := (Lp.aestronglyMeasurable _).eNorm
  have hA₂_m : AEMeasurable A₂ volume := (Lp.aestronglyMeasurable _).eNorm
  have hB₂_m : AEMeasurable B₂ volume :=
    ((Function.hasTemperateGrowth_one_add_norm_sq_rpow ℝ
      (-r / 2)).1.continuous.aemeasurable.ennreal_ofReal).mul (Lp.aestronglyMeasurable _).eNorm
  have hdf_ae : ∀ᵐ ζ : ℝ ∂volume,
      ENNReal.ofReal |ζ| * ENNReal.ofReal ((1 + ‖ζ‖ ^ 2) ^ (-σ / 2)) *
        ‖(𝓕 f.toLp : Lp ℂ 2 volume) ζ‖ₑ = A₁ ζ := by
    filter_upwards [fourier_toLp_inclusion (by linarith : r ≤ σ - 1) (derivCLM σ f),
      fourier_toLp_derivCLM σ f] with ζ h₁ h₂
    simp only [A₁]; rw [h₁, smul_eq_mul, h₂, smul_eq_mul]
    have h2pi : ‖(2 : ℂ) * Real.pi * Complex.I‖ₑ = ENNReal.ofReal (2 * Real.pi) := by
      rw [← ofReal_norm, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    have hζn : ‖(ζ : ℂ)‖ₑ = ENNReal.ofReal |ζ| := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]
    have hinv : ENNReal.ofReal (2 * Real.pi)⁻¹ * ENNReal.ofReal (2 * Real.pi) = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]
    have hrp : ENNReal.ofReal ((1 + ‖ζ‖ ^ 2) ^ (-r / 2)) *
        ENNReal.ofReal ((1 + ‖ζ‖ ^ 2) ^ ((r - (σ - 1)) / 2)) *
        ‖(((1 + ζ ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ)‖ₑ =
        ENNReal.ofReal ((1 + ‖ζ‖ ^ 2) ^ (-σ / 2)) := by
      rw [show ζ ^ 2 = ‖ζ‖ ^ 2 by simp [Real.norm_eq_abs], enorm_ofReal_one_add_sq_rpow_real,
        rpow_cancel_enorm_real, rpow_cancel_enorm_real]; congr 3; ring
    rw [eNorm_mul, eNorm_mul, eNorm_mul (2 * (Real.pi : ℂ) * Complex.I),
      enorm_ofReal_one_add_sq_rpow_real, h2pi, Complex.ofReal_mul, eNorm_mul, hζn]
    calc ENNReal.ofReal |ζ| * ENNReal.ofReal ((1 + ‖ζ‖ ^ 2) ^ (-σ / 2)) *
            ‖(𝓕 f.toLp : Lp ℂ 2 volume) ζ‖ₑ
        = 1 * (ENNReal.ofReal |ζ| * (ENNReal.ofReal ((1 + ‖ζ‖ ^ 2) ^ (-r / 2)) *
            ENNReal.ofReal ((1 + ‖ζ‖ ^ 2) ^ ((r - (σ - 1)) / 2)) *
            ‖(((1 + ζ ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ)‖ₑ) * ‖(𝓕 f.toLp : Lp ℂ 2 volume) ζ‖ₑ) := by
          rw [one_mul, hrp]
      _ = _ := by rw [← hinv]; ring
  have hBg_ae : ∀ᵐ η : ℝ ∂volume,
      ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ (-(σ - 1) / 2)) * ‖(𝓕 g.toLp : Lp ℂ 2 volume) η‖ₑ = B₂ η := by
    filter_upwards [fourier_toLp_inclusion (by linarith : r ≤ σ - 1) g] with η h₁
    simp only [B₂]; rw [h₁, smul_eq_mul, eNorm_mul, enorm_ofReal_one_add_sq_rpow_real,
      ← mul_assoc, rpow_cancel_enorm_real]; congr 4; ring
  have hpt : ∀ᵐ ξ : ℝ ∂volume, ‖(𝓕 (besselCommCLM hr hσ f g) : Lp ℂ 2 volume) ξ‖ₑ ≤
      ENNReal.ofReal (σ * 2 ^ (σ - 1)) *
        ((∫⁻ η, A₂ (ξ - η) * B₂ η) + (∫⁻ η, A₁ (ξ - η) * B₁ η)) := by
    filter_upwards [hF] with ξ hξ
    have hadd := lintegral_add_left' (μ := (volume : Measure ℝ))
      (f := fun η : ℝ ↦ A₂ (ξ - η) * B₂ η) (g := fun η : ℝ ↦ A₁ (ξ - η) * B₁ η)
      ((hA₂_m.comp_quasiMeasurePreserving
        (Measure.measurePreserving_sub_left volume ξ).quasiMeasurePreserving).mul hB₂_m)
    rw [hξ, ← hadd, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae ?_)
    have hdf_sh := (Measure.measurePreserving_sub_left (volume : Measure ℝ) ξ
      ).quasiMeasurePreserving.ae hdf_ae
    filter_upwards [hdf_sh, hBg_ae] with η hηf hηg
    simp only [eNorm_mul, enorm_ofReal_one_add_sq_rpow_real, A₂, B₁]
    have hmv : ‖(((1 + ‖ξ‖ ^ 2) ^ (σ / 2) - (1 + ‖η‖ ^ 2) ^ (σ / 2) : ℝ) : ℂ)‖ₑ ≤
        ENNReal.ofReal (σ * 2 ^ (σ - 1)) *
          (ENNReal.ofReal ((1 + ‖ξ - η‖ ^ 2) ^ (σ / 2)) +
            ENNReal.ofReal |ξ - η| * ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ ((σ - 1) / 2))) := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : |ξ - η| ≤ (1 + (ξ - η) ^ 2) ^ ((1 : ℝ) / 2) := by
        rw [← Real.sqrt_eq_rpow]; exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith)
      have h2 := abs_one_add_sq_rpow_sub_le hσ1 ξ η
      simp only [Real.norm_eq_abs, sq_abs]
      calc |(1 + ξ ^ 2) ^ (σ / 2) - (1 + η ^ 2) ^ (σ / 2)|
          ≤ σ * 2 ^ (σ - 1) * |ξ - η| *
              ((1 + (ξ - η) ^ 2) ^ ((σ - 1) / 2) + (1 + η ^ 2) ^ ((σ - 1) / 2)) := h2
        _ = σ * 2 ^ (σ - 1) * (|ξ - η| * (1 + (ξ - η) ^ 2) ^ ((σ - 1) / 2) +
              |ξ - η| * (1 + η ^ 2) ^ ((σ - 1) / 2)) := by ring
        _ ≤ σ * 2 ^ (σ - 1) *
              ((1 + (ξ - η) ^ 2) ^ ((1 : ℝ) / 2) * (1 + (ξ - η) ^ 2) ^ ((σ - 1) / 2) +
                |ξ - η| * (1 + η ^ 2) ^ ((σ - 1) / 2)) := by gcongr
        _ = _ := by rw [← Real.rpow_add (by positivity)]; congr 3; ring
    have hc_s : ENNReal.ofReal ((1 + ‖ξ - η‖ ^ 2) ^ (σ / 2)) *
        ENNReal.ofReal ((1 + ‖ξ - η‖ ^ 2) ^ (-σ / 2)) = 1 := by rw [rpow_cancel_enorm_real]; simp
    have hc_s1 : ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ ((σ - 1) / 2)) *
        ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ (-(σ - 1) / 2)) = 1 := by rw [rpow_cancel_enorm_real]; simp
    calc _ ≤ (ENNReal.ofReal (σ * 2 ^ (σ - 1)) *
            (ENNReal.ofReal ((1 + ‖ξ - η‖ ^ 2) ^ (σ / 2)) +
              ENNReal.ofReal |ξ - η| * ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ ((σ - 1) / 2)))) *
            (ENNReal.ofReal ((1 + ‖ξ - η‖ ^ 2) ^ (-σ / 2)) *
              ‖(𝓕 f.toLp : Lp ℂ 2 volume) (ξ - η)‖ₑ) *
            (ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ (-(σ - 1) / 2)) *
              ‖(𝓕 g.toLp : Lp ℂ 2 volume) η‖ₑ) := by gcongr
      _ = ENNReal.ofReal (σ * 2 ^ (σ - 1)) *
            (((ENNReal.ofReal ((1 + ‖ξ - η‖ ^ 2) ^ (σ / 2)) *
                ENNReal.ofReal ((1 + ‖ξ - η‖ ^ 2) ^ (-σ / 2))) *
              ‖(𝓕 f.toLp : Lp ℂ 2 volume) (ξ - η)‖ₑ *
              (ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ (-(σ - 1) / 2)) *
                ‖(𝓕 g.toLp : Lp ℂ 2 volume) η‖ₑ)) +
             ((ENNReal.ofReal |ξ - η| * ENNReal.ofReal ((1 + ‖ξ - η‖ ^ 2) ^ (-σ / 2)) *
                ‖(𝓕 f.toLp : Lp ℂ 2 volume) (ξ - η)‖ₑ) *
              ((ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ ((σ - 1) / 2)) *
                ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ (-(σ - 1) / 2))) *
                ‖(𝓕 g.toLp : Lp ℂ 2 volume) η‖ₑ))) := by ring
      _ = _ := by rw [hc_s, hc_s1, one_mul, one_mul, hηf, hηg]
  have hm₁ : AEStronglyMeasurable (fun ξ : ℝ ↦ ∫⁻ η, A₁ (ξ - η) * B₁ η) volume := by
    have : (fun ξ : ℝ ↦ ∫⁻ η, A₁ (ξ - η) * B₁ η) = B₁ ⋆ₗ A₁ := by
      funext ξ; rw [lconvolution_def]
      exact lintegral_congr fun η ↦ by rw [mul_comm, neg_add_eq_sub]
    rw [this]; exact (aemeasurable_lconvolution hB₁_m hA₁_m).aestronglyMeasurable
  have hm₂ : AEStronglyMeasurable (fun ξ : ℝ ↦ ∫⁻ η, A₂ (ξ - η) * B₂ η) volume := by
    have : (fun ξ : ℝ ↦ ∫⁻ η, A₂ (ξ - η) * B₂ η) = B₂ ⋆ₗ A₂ := by
      funext ξ; rw [lconvolution_def]
      exact lintegral_congr fun η ↦ by rw [mul_comm, neg_add_eq_sub]
    rw [this]; exact (aemeasurable_lconvolution hB₂_m hA₂_m).aestronglyMeasurable
  rw [Lp.norm_def]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  have hA₁_le : eLpNorm A₁ 1 volume ≤ ENNReal.ofReal (2 * Real.pi)⁻¹ *
      (ENNReal.ofReal K₀ * ‖inclusion (by linarith : r ≤ σ - 1) (derivCLM σ f)‖ₑ) := by
    have h1 := eLpNorm_const_mul_ennreal (μ := (volume : Measure ℝ)) (p := 1)
      (c := ENNReal.ofReal (2 * Real.pi)⁻¹)
      (f := fun ζ : ℝ ↦ ENNReal.ofReal ((1 + ‖ζ‖ ^ 2) ^ (-r / 2)) *
        ‖(𝓕 (inclusion (by linarith : r ≤ σ - 1) (derivCLM σ f)).toLp : Lp ℂ 2 volume) ζ‖ₑ)
      (((Function.hasTemperateGrowth_one_add_norm_sq_rpow ℝ
        (-r / 2)).1.continuous.aemeasurable.ennreal_ofReal).mul
        (Lp.aestronglyMeasurable
          (𝓕 (inclusion (by linarith : r ≤ σ - 1) (derivCLM σ f)).toLp :
            Lp ℂ 2 volume)).eNorm).aestronglyMeasurable
    dsimp only [A₁]
    rw [h1]; gcongr
    rw [ENNReal.ofReal_toReal hK_ne]
    have h0 := eLpNorm_enorm_rpow_mul_fourier_le (E := ℝ) (s := r) (a := 0)
      (inclusion (by linarith : r ≤ σ - 1) (derivCLM σ f))
    simpa only [zero_sub, sub_zero] using h0
  have hB₂_le :
      eLpNorm B₂ 1 volume ≤ ENNReal.ofReal K₀ * ‖inclusion (by linarith : r ≤ σ - 1) g‖ₑ := by
    rw [ENNReal.ofReal_toReal hK_ne]
    have h0 := eLpNorm_enorm_rpow_mul_fourier_le (E := ℝ) (s := r) (a := 0)
      (inclusion (by linarith : r ≤ σ - 1) g)
    simpa only [zero_sub, sub_zero] using h0
  calc eLpNorm (𝓕 (besselCommCLM hr hσ f g) : Lp ℂ 2 volume) 2 volume
      ≤ eLpNorm (fun ξ ↦ ENNReal.ofReal (σ * 2 ^ (σ - 1)) *
          ((∫⁻ η, A₂ (ξ - η) * B₂ η) + (∫⁻ η, A₁ (ξ - η) * B₁ η))) 2 volume :=
        eLpNorm_mono_eNorm_ae (Lp.aestronglyMeasurable _)
          (hpt.mono fun ξ hξ ↦ by rw [eNorm_eq_self]; exact hξ)
    _ = ENNReal.ofReal (σ * 2 ^ (σ - 1)) *
          eLpNorm (fun ξ ↦ (∫⁻ η, A₂ (ξ - η) * B₂ η) + (∫⁻ η, A₁ (ξ - η) * B₁ η)) 2 volume :=
        eLpNorm_const_mul_ennreal (hm₂.add hm₁)
    _ ≤ ENNReal.ofReal (σ * 2 ^ (σ - 1)) *
          (eLpNorm (fun ξ ↦ ∫⁻ η, A₂ (ξ - η) * B₂ η) 2 volume +
            eLpNorm (fun ξ ↦ ∫⁻ η, A₁ (ξ - η) * B₁ η) 2 volume) := by
        gcongr
        exact eLpNorm_add_le (f := fun ξ ↦ ∫⁻ η, A₂ (ξ - η) * B₂ η)
          (g := fun ξ ↦ ∫⁻ η, A₁ (ξ - η) * B₁ η) one_le_two
    _ ≤ ENNReal.ofReal (σ * 2 ^ (σ - 1)) *
          (eLpNorm A₂ 2 volume * eLpNorm B₂ 1 volume +
            eLpNorm A₁ 1 volume * eLpNorm B₁ 2 volume) := by
        gcongr
        · exact eLpNorm_lintegral_sub_mul_le' hA₂_m hB₂_m
        · exact eLpNorm_lintegral_sub_mul_le hA₁_m hB₁_m
    _ ≤ ENNReal.ofReal (σ * 2 ^ (σ - 1)) *
          (‖f‖ₑ * (ENNReal.ofReal K₀ * ‖inclusion (by linarith : r ≤ σ - 1) g‖ₑ) +
            (ENNReal.ofReal (2 * Real.pi)⁻¹ *
              (ENNReal.ofReal K₀ * ‖inclusion (by linarith : r ≤ σ - 1) (derivCLM σ f)‖ₑ)) *
              ‖g‖ₑ) := by
        gcongr
        · exact (eLpNorm_enorm_fourier σ f).le
        · exact (eLpNorm_enorm_fourier (σ - 1) g).le
    _ ≤ ENNReal.ofReal (σ * 2 ^ (σ - 1) * K₀ * (1 + (2 * Real.pi)⁻¹) *
          (‖inclusion (by linarith : r ≤ σ - 1) (derivCLM σ f)‖ * ‖g‖ +
            ‖f‖ * ‖inclusion (by linarith : r ≤ σ - 1) g‖)) := by
        have hK₀_nn : 0 ≤ K₀ := ENNReal.toReal_nonneg
        rw [ENNReal.ofReal_mul (by positivity : 0 ≤ σ * 2 ^ (σ - 1) * K₀ * (1 + (2 * Real.pi)⁻¹)),
          ENNReal.ofReal_mul (by positivity : 0 ≤ σ * 2 ^ (σ - 1) * K₀),
          ENNReal.ofReal_mul (by positivity : 0 ≤ σ * 2 ^ (σ - 1)),
          ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_one,
          ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_mul (norm_nonneg _),
          ofReal_norm, ofReal_norm, ofReal_norm, ofReal_norm]
        have h1 : (1 : ℝ≥0∞) ≤ 1 + ENNReal.ofReal (2 * Real.pi)⁻¹ := le_self_add
        have h2 : ENNReal.ofReal (2 * Real.pi)⁻¹ ≤ 1 + ENNReal.ofReal (2 * Real.pi)⁻¹ :=
          le_add_self
        calc ENNReal.ofReal (σ * 2 ^ (σ - 1)) *
                (‖f‖ₑ * (ENNReal.ofReal K₀ * ‖inclusion (by linarith : r ≤ σ - 1) g‖ₑ) +
                  ENNReal.ofReal (2 * Real.pi)⁻¹ *
                    (ENNReal.ofReal K₀ * ‖inclusion (by linarith : r ≤ σ - 1) (derivCLM σ f)‖ₑ) *
                    ‖g‖ₑ)
            = ENNReal.ofReal (σ * 2 ^ (σ - 1)) * ENNReal.ofReal K₀ *
                (ENNReal.ofReal (2 * Real.pi)⁻¹ *
                  (‖inclusion (by linarith : r ≤ σ - 1) (derivCLM σ f)‖ₑ * ‖g‖ₑ) +
                1 * (‖f‖ₑ * ‖inclusion (by linarith : r ≤ σ - 1) g‖ₑ)) := by ring
          _ ≤ ENNReal.ofReal (σ * 2 ^ (σ - 1)) * ENNReal.ofReal K₀ *
                ((1 + ENNReal.ofReal (2 * Real.pi)⁻¹) *
                  (‖inclusion (by linarith : r ≤ σ - 1) (derivCLM σ f)‖ₑ * ‖g‖ₑ) +
                (1 + ENNReal.ofReal (2 * Real.pi)⁻¹) *
                  (‖f‖ₑ * ‖inclusion (by linarith : r ≤ σ - 1) g‖ₑ)) := by gcongr
          _ = ENNReal.ofReal (σ * 2 ^ (σ - 1)) * ENNReal.ofReal K₀ *
                (1 + ENNReal.ofReal (2 * Real.pi)⁻¹) *
                (‖inclusion (by linarith : r ≤ σ - 1) (derivCLM σ f)‖ₑ * ‖g‖ₑ +
                  ‖f‖ₑ * ‖inclusion (by linarith : r ≤ σ - 1) g‖ₑ) := by ring

end FractionalKatoPonce

end BesselPotentialSpace
