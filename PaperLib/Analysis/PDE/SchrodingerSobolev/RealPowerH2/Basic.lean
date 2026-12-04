module

public import PaperLib.Analysis.PDE.SchrodingerSobolev.Algebra

import PaperLib.Analysis.FunctionalSpaces.SobolevInterpolation
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Distribution.Sobolev
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.L2Multiplier
import TauCeti.Analysis.Sobolev.BesselPotential.Schwartz
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent

/-!
# Sobolev Interpolation, `H¹ ↪ L⁴` Embedding, and Exact `H²` Norm Identity

This module provides reusable Layer 3 Sobolev estimates on Mathlib's Bessel-potential spaces
`H^{s}(E, ℂ)`:

1. **Sobolev interpolation** (`norm_inclusion_le_sobolevToLp2_rpow_mul_rpow`):
   `‖u‖_{H^s} ≤ ‖u‖_{L²}^{1 - s/t} ‖u‖_{H^t}^{s/t}` for `0 ≤ s ≤ t` (`0 < t`).
2. **`H¹(E, ℂ) ↪ L⁴(E, ℂ)` embedding** (`exists_eLpNorm_four_sobolevToLp2_le`) for
   `finrank ℝ E ≤ 3`, proved uniformly via whole-space Gagliardo--Nirenberg interpolation on
   Schwartz functions and Schwartz density.
3. **Exact Plancherel `H²` norm-squared identity** (`norm_sq_H2_eq`) along any orthonormal basis
   `b` of `E`.

## Main declarations

* `TauCeti.norm_inclusion_le_sobolevToLp2_rpow_mul_rpow`: Sobolev interpolation between `L²` and
  `H^t`.
* `TauCeti.exists_eLpNorm_four_le_rpow_sobolevToLp2_mul_rpow`: multiplicative Gagliardo--Nirenberg
  `H¹(E, ℂ) → L⁴(E, ℂ)` interpolation for `finrank ℝ E ≤ 3`.
* `TauCeti.exists_eLpNorm_four_sobolevToLp2_le`: `H¹(E, ℂ) ↪ L⁴(E, ℂ)` for `finrank ℝ E ≤ 3`.
* `TauCeti.norm_sq_H2_eq`: exact Plancherel `H²` norm-squared identity.
-/

public section

noncomputable section

open MeasureTheory Filter Topology FourierTransform TemperedDistribution
open PaperLib.Analysis.PDE.SchrodingerSobolev
open scoped ENNReal NNReal SchwartzMap BesselPotentialSpace LineDeriv

namespace TauCeti

/-! ### Part 1: Sobolev interpolation, `H¹ ↪ L⁴` embedding, and exact `H²` norm identity -/

section SobolevEmbeddings

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem continuous_besselWeight' (a : ℝ) :
    Continuous fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ a : ℝ) : ℂ) :=
  Complex.continuous_ofReal.comp <|
    (by fun_prop : Continuous fun ξ : E ↦ 1 + ‖ξ‖ ^ 2).rpow_const fun ξ ↦
      Or.inl (by positivity : (0 : ℝ) < 1 + ‖ξ‖ ^ 2).ne'

private theorem memLp_besselWeight_sub' {r s : ℝ} (h : r ≤ s) :
    MemLp (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ ((r - s) / 2) : ℝ) : ℂ)) ∞ volume := by
  refine memLp_top_of_bound (continuous_besselWeight' ((r - s) / 2)).aestronglyMeasurable 1
    (Eventually.of_forall fun ξ ↦ ?_)
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by simp)
    (div_nonpos_of_nonpos_of_nonneg (by linarith) zero_le_two)

private theorem toLp_inclusion_eq_fourierMultiplier {r s : ℝ} (h : r ≤ s) (u : H^{s}(E, ℂ)) :
    (BesselPotentialSpace.inclusion h u).toLp =
      Lp.fourierMultiplierCLM ℂ ((memLp_besselWeight_sub' (E := E) h).toLp _) u.toLp := by
  have hw : (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ ((r - s) / 2) : ℝ) : ℂ)).HasTemperateGrowth := by
    fun_prop
  refine LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ)
    (μ := (volume : Measure E)) (p := 2)) ?_
  simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply]
  rw [← (BesselPotentialSpace.inclusion h u).bessel_toDistr_eq_toLp,
    BesselPotentialSpace.toDistr_inclusion,
    ← Lp.fourierMultiplierCLM_toTemperedDistribution_eq u.toLp hw (memLp_besselWeight_sub' h)]
  change besselPotential E ℂ r u.toDistr = besselPotential E ℂ (r - s) (u.toLp : 𝓢'(E, ℂ))
  rw [← u.bessel_toDistr_eq_toLp, besselPotential_besselPotential_apply, add_sub_cancel]

private theorem fourier_inclusion_ae {r s : ℝ} (h : r ≤ s) (u : H^{s}(E, ℂ)) :
    ((𝓕 (BesselPotentialSpace.inclusion h u).toLp : Lp ℂ 2 (volume : Measure E)) : E → ℂ) =ᵐ[volume]
      fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ ((r - s) / 2) : ℝ) : ℂ) *
        (𝓕 u.toLp : Lp ℂ 2 (volume : Measure E)) ξ := by
  rw [toLp_inclusion_eq_fourierMultiplier h, Lp.fourier_fourierMultiplierCLM]
  filter_upwards [Lp.coeFn_lpSMul (r := 2) ((memLp_besselWeight_sub' (E := E) h).toLp _)
      (𝓕 u.toLp),
    (memLp_besselWeight_sub' (E := E) h).coeFn_toLp] with ξ h1 h2
  rw [h1, Pi.smul_apply', h2, smul_eq_mul]

/-- **Sobolev interpolation between `L²` and `H^t`**: for `0 ≤ s ≤ t` with `0 < t`, every
`u ∈ H^{t}(E, ℂ)` satisfies
`‖inclusion u‖_{H^s} ≤ ‖sobolevToLp2 u‖_{L²} ^ (1 - s / t) * ‖u‖_{H^t} ^ (s / t)`. -/
theorem norm_inclusion_le_sobolevToLp2_rpow_mul_rpow {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : 0 < t) (u : H^{t}(E, ℂ)) :
    ‖BesselPotentialSpace.inclusion hst u‖ ≤
      ‖sobolevToLp2 ht.le u‖ ^ (1 - s / t) * ‖u‖ ^ (s / t) := by
  rcases hs.eq_or_lt with rfl | hs_pos
  · simp only [zero_div, sub_zero, Real.rpow_one, Real.rpow_zero, mul_one,
      sobolevToLp2_def, BesselPotentialSpace.norm_toLp_eq, le_refl]
  rcases hst.eq_or_lt with rfl | hst_lt
  · simp only [div_self ht.ne', sub_self, Real.rpow_zero, one_mul, Real.rpow_one,
      BesselPotentialSpace.inclusion_self, le_refl]
  set θ : ℝ := s / t
  have hθ0 : 0 < θ := div_pos hs_pos ht
  have hθ1 : θ < 1 := (div_lt_one ht).2 hst_lt
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ1
  set f0 : E → ℝ≥0∞ := fun ξ ↦ ‖(𝓕 (sobolevToLp2 ht.le u) : Lp ℂ 2 (volume : Measure E)) ξ‖ₑ ^
    (2 * (1 - θ))
  set ft : E → ℝ≥0∞ := fun ξ ↦ ‖(𝓕 u.toLp : Lp ℂ 2 (volume : Measure E)) ξ‖ₑ ^ (2 * θ)
  have hf0_meas : AEMeasurable f0 volume :=
    (Lp.aestronglyMeasurable _).eNorm.pow_const _
  have hft_meas : AEMeasurable ft volume :=
    (Lp.aestronglyMeasurable _).eNorm.pow_const _
  have hconj : Real.HolderConjugate (1 / (1 - θ)) (1 / θ) :=
    Real.holderConjugate_iff.2 ⟨by rw [one_div]; exact (one_lt_inv₀ h1θ).2 (by linarith),
      by simp [one_div]⟩
  have hpt : ∀ᵐ ξ ∂volume,
      ‖(𝓕 (BesselPotentialSpace.inclusion hst u).toLp : Lp ℂ 2 (volume : Measure E)) ξ‖ₑ ^
        (2 : ℝ) = f0 ξ * ft ξ := by
    filter_upwards [fourier_inclusion_ae hst u, fourier_inclusion_ae ht.le u] with ξ h1 h2
    have h0 : ‖(𝓕 (sobolevToLp2 ht.le u) : Lp ℂ 2 (volume : Measure E)) ξ‖ₑ =
        ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (-t / 2)) *
          ‖(𝓕 u.toLp : Lp ℂ 2 (volume : Measure E)) ξ‖ₑ := by
      rw [sobolevToLp2_def, h2, eNorm_mul, ← ofReal_norm, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), zero_sub]
    have hs' : ‖(𝓕 (BesselPotentialSpace.inclusion hst u).toLp :
          Lp ℂ 2 (volume : Measure E)) ξ‖ₑ =
        ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ ((s - t) / 2)) *
          ‖(𝓕 u.toLp : Lp ℂ 2 (volume : Measure E)) ξ‖ₑ := by
      rw [h1, eNorm_mul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hexp1 : (-t / 2) * (2 * (1 - θ)) = s - t := by
      dsimp [θ]; field_simp [ht.ne']; ring
    have hexp2 : 2 * (1 - θ) + 2 * θ = 2 := by ring
    dsimp [f0, ft]
    rw [h0, hs', ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (by positivity : (0 : ℝ) ≤ (1 + ‖ξ‖ ^ 2) ^ ((s - t) / 2))
        (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (by positivity : (0 : ℝ) ≤ (1 + ‖ξ‖ ^ 2) ^ (-t / 2))
        (by positivity),
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
      show ((s - t) / 2) * 2 = s - t by ring, hexp1, mul_assoc,
      ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity), hexp2]
  have hL2_sq (g : Lp ℂ 2 (volume : Measure E)) :
      ∫⁻ ξ, ‖(𝓕 g : Lp ℂ 2 (volume : Measure E)) ξ‖ₑ ^ (2 : ℝ) =
        ENNReal.ofReal (‖g‖ ^ 2) := by
    have h1 : ‖g‖ₑ = eLpNorm (𝓕 g : Lp ℂ 2 (volume : Measure E)) 2 volume := by
      rw [← ofReal_norm, ← Lp.norm_fourier_eq g, ofReal_norm, Lp.eNorm_def]
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (Lp.aestronglyMeasurable _), ENNReal.toReal_ofNat] at h1
    have h2 : ‖g‖ₑ ^ (2 : ℝ) =
        ((∫⁻ ξ, ‖(𝓕 g : Lp ℂ 2 (volume : Measure E)) ξ‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))) ^
          (2 : ℝ) := congrArg (· ^ (2 : ℝ)) h1
    rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ two_ne_zero, ENNReal.rpow_one] at h2
    rw [← h2, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg g) (by positivity),
      Real.rpow_two]
  have hholder : ∫⁻ ξ, f0 ξ * ft ξ ≤
      (∫⁻ ξ, f0 ξ ^ (1 / (1 - θ))) ^ (1 - θ) * (∫⁻ ξ, ft ξ ^ (1 / θ)) ^ θ := by
    simpa only [Pi.mul_apply, one_div_one_div] using
      ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj hf0_meas hft_meas
  have hpow0 : ∫⁻ ξ, f0 ξ ^ (1 / (1 - θ)) = ENNReal.ofReal (‖sobolevToLp2 ht.le u‖ ^ 2) := by
    rw [← hL2_sq (sobolevToLp2 ht.le u)]
    refine lintegral_congr fun ξ ↦ ?_
    dsimp [f0]
    rw [← ENNReal.rpow_mul, show 2 * (1 - θ) * (1 / (1 - θ)) = 2 by field_simp [h1θ.ne']]
  have hpowt : ∫⁻ ξ, ft ξ ^ (1 / θ) = ENNReal.ofReal (‖u‖ ^ 2) := by
    rw [← BesselPotentialSpace.norm_toLp_eq u, ← hL2_sq u.toLp]
    refine lintegral_congr fun ξ ↦ ?_
    dsimp [ft]
    rw [← ENNReal.rpow_mul, show 2 * θ * (1 / θ) = 2 by field_simp [hθ0.ne']]
  have hsq_enn : ENNReal.ofReal (‖BesselPotentialSpace.inclusion hst u‖ ^ 2) ≤
      ENNReal.ofReal ((‖sobolevToLp2 ht.le u‖ ^ (1 - θ) * ‖u‖ ^ θ) ^ 2) := by
    rw [← BesselPotentialSpace.norm_toLp_eq (BesselPotentialSpace.inclusion hst u),
      ← hL2_sq _, lintegral_congr_ae hpt]
    refine hholder.trans_eq ?_
    rw [hpow0, hpowt, ENNReal.ofReal_rpow_of_nonneg (sq_nonneg ‖sobolevToLp2 ht.le u‖) h1θ.le,
      ENNReal.ofReal_rpow_of_nonneg (sq_nonneg ‖u‖) hθ0.le,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [mul_pow, ← Real.rpow_natCast (‖sobolevToLp2 ht.le u‖) 2,
      ← Real.rpow_natCast (‖u‖) 2, ← Real.rpow_mul (norm_nonneg _),
      ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_natCast (_ ^ (1 - θ)) 2,
      ← Real.rpow_natCast (_ ^ θ) 2, ← Real.rpow_mul (norm_nonneg _),
      ← Real.rpow_mul (norm_nonneg _), mul_comm (1 - θ), mul_comm θ]
  have hsq : ‖BesselPotentialSpace.inclusion hst u‖ ^ 2 ≤
      (‖sobolevToLp2 ht.le u‖ ^ (1 - θ) * ‖u‖ ^ θ) ^ 2 :=
    (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).1 hsq_enn
  exact le_of_sq_le_sq hsq (by positivity)

/-! #### `H¹(E, ℂ) ↪ L⁴(E, ℂ)` for `dim E ≤ 3` -/

private theorem toLp2_toBesselPotentialSpaceCLM {s : ℝ} (hs : 0 ≤ s) (ψ : 𝓢(E, ℂ)) :
    sobolevToLp2 hs (SchwartzMap.toBesselPotentialSpaceCLM s 2 ψ) = ψ.toLp 2 := by
  rw [sobolevToLp2_def, BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM,
    SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero]

private theorem lineDerivH_toBesselPotentialSpaceCLM (s : ℝ) (v : E) (ψ : 𝓢(E, ℂ)) :
    lineDerivH ℂ s v (SchwartzMap.toBesselPotentialSpaceCLM s 2 ψ) =
      SchwartzMap.toBesselPotentialSpaceCLM (s - 1) 2 (∂_{v} ψ) := by
  apply BesselPotentialSpace.ext
  rw [toDistr_lineDerivH, SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
    SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
    TemperedDistribution.lineDerivOp_toTemperedDistributionCLM_eq]

private theorem eLpNorm_fderiv_schwartz_le (ψ : 𝓢(E, ℂ)) :
    eLpNorm (fderiv ℝ (ψ : E → ℂ)) 2 volume ≤
      ENNReal.ofReal (2 * Real.pi * ‖SchwartzMap.toBesselPotentialSpaceCLM 1 2 ψ‖) := by
  let b := stdOrthonormalBasis ℝ E
  set d := Module.finrank ℝ E
  have hderiv_eq (i : Fin d) (x : E) :
      fderiv ℝ (ψ : E → ℂ) x (b i) = (∂_{b i} ψ : 𝓢(E, ℂ)) x := by
    rw [SchwartzMap.lineDerivOp_apply,
      ((ψ.smooth 1).differentiable one_ne_zero x).lineDeriv_eq_fderiv]
  have hpt (x : E) : ‖fderiv ℝ (ψ : E → ℂ) x‖ ^ 2 ≤
      ∑ i : Fin d, ‖(∂_{b i} ψ : 𝓢(E, ℂ)) x‖ ^ 2 := by
    have hnorm : ‖fderiv ℝ (ψ : E → ℂ) x‖ ≤
        Real.sqrt (∑ i : Fin d, ‖(∂_{b i} ψ : 𝓢(E, ℂ)) x‖ ^ 2) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v ↦ ?_
      have hv : v = ∑ i : Fin d, inner ℝ (b i) v • b i := (b.sum_repr' v).symm
      have h1 : fderiv ℝ (ψ : E → ℂ) x v =
          ∑ i : Fin d, inner ℝ (b i) v • fderiv ℝ (ψ : E → ℂ) x (b i) := by
        conv_lhs => rw [hv]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul]
      rw [h1]
      have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
        (fun i : Fin d ↦ |inner ℝ (b i) v|)
        (fun i : Fin d ↦ ‖fderiv ℝ (ψ : E → ℂ) x (b i)‖)
      have hsum_v : ∑ i : Fin d, |inner ℝ (b i) v| ^ 2 = ‖v‖ ^ 2 := by
        simp_rw [sq_abs]
        exact b.sum_sq_inner_right v
      calc ‖∑ i : Fin d, inner ℝ (b i) v • fderiv ℝ (ψ : E → ℂ) x (b i)‖
          ≤ ∑ i : Fin d, ‖inner ℝ (b i) v • fderiv ℝ (ψ : E → ℂ) x (b i)‖ := norm_sum_le _ _
        _ = ∑ i : Fin d, |inner ℝ (b i) v| * ‖fderiv ℝ (ψ : E → ℂ) x (b i)‖ := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [norm_smul, Real.norm_eq_abs]
        _ ≤ Real.sqrt (∑ i : Fin d, |inner ℝ (b i) v| ^ 2) *
              Real.sqrt (∑ i : Fin d, ‖fderiv ℝ (ψ : E → ℂ) x (b i)‖ ^ 2) := hcs
        _ = Real.sqrt (∑ i : Fin d, ‖(∂_{b i} ψ : 𝓢(E, ℂ)) x‖ ^ 2) * ‖v‖ := by
              simp_rw [hsum_v, Real.sqrt_sq (norm_nonneg v), hderiv_eq]; ring
    calc ‖fderiv ℝ (ψ : E → ℂ) x‖ ^ 2
        ≤ (Real.sqrt (∑ i : Fin d, ‖(∂_{b i} ψ : 𝓢(E, ℂ)) x‖ ^ 2)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ = ∑ i : Fin d, ‖(∂_{b i} ψ : 𝓢(E, ℂ)) x‖ ^ 2 :=
            Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  have hmeas : AEStronglyMeasurable (fderiv ℝ (ψ : E → ℂ)) volume :=
    ((ψ.smooth 1).continuous_fderiv one_ne_zero).aestronglyMeasurable
  have hlin : ∫⁻ x, ‖fderiv ℝ (ψ : E → ℂ) x‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal ((2 * Real.pi * ‖SchwartzMap.toBesselPotentialSpaceCLM 1 2 ψ‖) ^ 2) := by
    have hsum_int (i : Fin d) :
        ∫⁻ x, ‖(∂_{b i} ψ : 𝓢(E, ℂ)) x‖ₑ ^ (2 : ℝ) =
          ENNReal.ofReal (‖(lineDerivH ℂ 1 (b i)
            (SchwartzMap.toBesselPotentialSpaceCLM 1 2 ψ)).toLp‖ ^ 2) := by
      have h1 : ‖((∂_{b i} ψ).toLp 2 : Lp ℂ 2 (volume : Measure E))‖ₑ =
          eLpNorm (⇑(∂_{b i} ψ : 𝓢(E, ℂ))) 2 volume := by
        rw [Lp.eNorm_def]
        exact eLpNorm_congr_ae ((∂_{b i} ψ).coeFn_toLp 2)
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        (∂_{b i} ψ).continuous.aestronglyMeasurable, ENNReal.toReal_ofNat] at h1
      have h2 : ‖((∂_{b i} ψ).toLp 2 : Lp ℂ 2 (volume : Measure E))‖ₑ ^ (2 : ℝ) =
          ((∫⁻ x, ‖(∂_{b i} ψ : 𝓢(E, ℂ)) x‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))) ^ (2 : ℝ) :=
        congrArg (· ^ (2 : ℝ)) h1
      rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ two_ne_zero, ENNReal.rpow_one] at h2
      have h3 : (lineDerivH ℂ 1 (b i) (SchwartzMap.toBesselPotentialSpaceCLM 1 2 ψ)).toLp =
          (∂_{b i} ψ).toLp 2 := by
        rw [lineDerivH_toBesselPotentialSpaceCLM, sub_self,
          SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero]
      rw [h3, ← h2, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity),
        Real.rpow_two]
    have hH1 := norm_sq_eq_sobolevToLp2_add_sum_lineDerivH b
      (SchwartzMap.toBesselPotentialSpaceCLM 1 2 ψ)
    have hsum_le : ∑ i : Fin d,
        ‖(lineDerivH ℂ 1 (b i) (SchwartzMap.toBesselPotentialSpaceCLM 1 2 ψ)).toLp‖ ^ 2 ≤
          (2 * Real.pi * ‖SchwartzMap.toBesselPotentialSpaceCLM 1 2 ψ‖) ^ 2 := by
      have h2pi : (0 : ℝ) < (2 * Real.pi) ^ 2 := by positivity
      have hnonneg : 0 ≤ ‖sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1)
          (SchwartzMap.toBesselPotentialSpaceCLM 1 2 ψ)‖ ^ 2 := sq_nonneg _
      have hle : ((2 * Real.pi) ^ 2)⁻¹ * ∑ i : Fin d,
          ‖(lineDerivH ℂ 1 (b i) (SchwartzMap.toBesselPotentialSpaceCLM 1 2 ψ)).toLp‖ ^ 2 ≤
            ‖SchwartzMap.toBesselPotentialSpaceCLM 1 2 ψ‖ ^ 2 := by
        have h1 : (2 * Real.pi) ^ (-2 : ℤ) * ∑ i : Fin d,
            ‖(lineDerivH ℂ 1 (b i) (SchwartzMap.toBesselPotentialSpaceCLM 1 2 ψ)).toLp‖ ^ 2 ≤
              ‖SchwartzMap.toBesselPotentialSpaceCLM 1 2 ψ‖ ^ 2 := by linarith
        rwa [zpow_neg, zpow_two, ← sq] at h1
      calc ∑ i : Fin d,
            ‖(lineDerivH ℂ 1 (b i) (SchwartzMap.toBesselPotentialSpaceCLM 1 2 ψ)).toLp‖ ^ 2
          = (2 * Real.pi) ^ 2 * (((2 * Real.pi) ^ 2)⁻¹ * ∑ i : Fin d,
              ‖(lineDerivH ℂ 1 (b i) (SchwartzMap.toBesselPotentialSpaceCLM 1 2 ψ)).toLp‖ ^ 2) := by
                field_simp [h2pi.ne']
        _ ≤ (2 * Real.pi) ^ 2 * ‖SchwartzMap.toBesselPotentialSpaceCLM 1 2 ψ‖ ^ 2 :=
              mul_le_mul_of_nonneg_left hle h2pi.le
        _ = (2 * Real.pi * ‖SchwartzMap.toBesselPotentialSpaceCLM 1 2 ψ‖) ^ 2 := by ring
    calc ∫⁻ x, ‖fderiv ℝ (ψ : E → ℂ) x‖ₑ ^ (2 : ℝ)
        ≤ ∫⁻ x, ∑ i : Fin d, ‖(∂_{b i} ψ : 𝓢(E, ℂ)) x‖ₑ ^ (2 : ℝ) := by
            refine lintegral_mono fun x ↦ ?_
            rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity),
              Real.rpow_two]
            have hsum_eq : ∑ i : Fin d, ‖(∂_{b i} ψ : 𝓢(E, ℂ)) x‖ₑ ^ (2 : ℝ) =
                ENNReal.ofReal (∑ i : Fin d, ‖(∂_{b i} ψ : 𝓢(E, ℂ)) x‖ ^ 2) := by
              rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ sq_nonneg _]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity),
                Real.rpow_two]
            rw [hsum_eq]
            exact ENNReal.ofReal_le_ofReal (hpt x)
      _ = ∑ i : Fin d, ∫⁻ x, ‖(∂_{b i} ψ : 𝓢(E, ℂ)) x‖ₑ ^ (2 : ℝ) :=
            lintegral_finsetSum' Finset.univ fun i _ ↦
              ((∂_{b i} ψ).continuous.aestronglyMeasurable.eNorm.pow_const _)
      _ = ∑ i : Fin d, ENNReal.ofReal (‖(lineDerivH ℂ 1 (b i)
            (SchwartzMap.toBesselPotentialSpaceCLM 1 2 ψ)).toLp‖ ^ 2) :=
            Finset.sum_congr rfl fun i _ ↦ hsum_int i
      _ = ENNReal.ofReal (∑ i : Fin d, ‖(lineDerivH ℂ 1 (b i)
            (SchwartzMap.toBesselPotentialSpaceCLM 1 2 ψ)).toLp‖ ^ 2) :=
            (ENNReal.ofReal_sum_of_nonneg fun i _ ↦ sq_nonneg _).symm
      _ ≤ ENNReal.ofReal ((2 * Real.pi * ‖SchwartzMap.toBesselPotentialSpaceCLM 1 2 ψ‖) ^ 2) :=
            ENNReal.ofReal_le_ofReal hsum_le
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hmeas,
    ENNReal.toReal_ofNat]
  calc (∫⁻ x, ‖fderiv ℝ (ψ : E → ℂ) x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
      ≤ (ENNReal.ofReal ((2 * Real.pi * ‖SchwartzMap.toBesselPotentialSpaceCLM 1 2 ψ‖) ^ 2)) ^
          (1 / 2 : ℝ) := ENNReal.rpow_le_rpow hlin (by positivity)
    _ = ENNReal.ofReal (2 * Real.pi * ‖SchwartzMap.toBesselPotentialSpaceCLM 1 2 ψ‖) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by positivity),
            ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
            show (2 : ℕ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]

/-- **Multiplicative Gagliardo--Nirenberg `H¹(E, ℂ) → L⁴(E, ℂ)` interpolation** for
`finrank ℝ E ≤ 3`: with `θ = finrank ℝ E / 4 ∈ [0, 3/4]`, there exists `C > 0` (depending only on
`E`) such that every `u ∈ H^{1}(E, ℂ)` satisfies
`eLpNorm (sobolevToLp2 _ u) 4 volume ≤ ENNReal.ofReal (C * ‖u‖_{L²}^{1 - θ} * ‖u‖_{H¹}^θ)`. -/
theorem exists_eLpNorm_four_le_rpow_sobolevToLp2_mul_rpow (hd : Module.finrank ℝ E ≤ 3) :
    ∃ C > 0, ∀ u : H^{1}(E, ℂ),
      eLpNorm (sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1) u) 4 volume ≤
        ENNReal.ofReal (C *
          ‖sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1) u‖ ^ (1 - (Module.finrank ℝ E : ℝ) / 4) *
          ‖u‖ ^ ((Module.finrank ℝ E : ℝ) / 4)) := by
  by_cases hd0 : Module.finrank ℝ E = 0
  · have : Subsingleton E := Module.finrank_zero_iff.1 hd0
    have hvol : (volume : Measure E) Set.univ ≠ ∞ := by
      have huniq : (Set.univ : Set E) = {0} := by ext x; simp [Subsingleton.elim x 0]
      rw [huniq]
      exact measure_singleton_lt_top.ne
    set V : ℝ≥0∞ := (volume : Measure E) Set.univ
    have hV_ne : V ≠ ∞ := hvol
    have hV_eq (f : E → ℂ) :
        eLpNorm f 4 volume = ‖f 0‖ₑ * V ^ (1 / 4 : ℝ) ∧
        eLpNorm f 2 volume = ‖f 0‖ₑ * V ^ (1 / 2 : ℝ) := by
      have hconst : f = fun _ : E ↦ f 0 := funext fun x ↦ congrArg f (Subsingleton.elim x 0)
      by_cases hV0 : V = 0
      · have hm0 : (volume : Measure E) = 0 := Measure.measure_univ_eq_zero.1 hV0
        simp [hm0, hV0]
      · have hm0 : (volume : Measure E) ≠ 0 := fun h ↦ hV0 (by simp [V, h])
        constructor
        · conv_lhs => rw [hconst]
          rw [eLpNorm_const (f 0) (by norm_num) hm0]
          simp [V]
        · conv_lhs => rw [hconst]
          rw [eLpNorm_const (f 0) (by norm_num) hm0]
          simp [V]
    by_cases hV0 : V = 0
    · refine ⟨1, zero_lt_one, fun u ↦ ?_⟩
      have hm0 : (volume : Measure E) = 0 := Measure.measure_univ_eq_zero.1 hV0
      simp [hm0]
    · set K : ℝ := (V.toReal) ^ (-1 / 4 : ℝ)
      have hV_pos : 0 < V.toReal := ENNReal.toReal_pos hV0 hV_ne
      have hK_pos : 0 < K := Real.rpow_pos_of_pos hV_pos _
      refine ⟨K, hK_pos, fun u ↦ ?_⟩
      simp only [hd0, Nat.cast_zero, zero_div, sub_zero, Real.rpow_one, Real.rpow_zero, mul_one]
      have ⟨h4, h2⟩ := hV_eq (sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1) u)
      have h2' : ENNReal.ofReal ‖sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1) u‖ =
          ‖sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1) u 0‖ₑ * V ^ (1 / 2 : ℝ) := by
        rw [ofReal_norm, Lp.eNorm_def]; exact h2
      rw [h4, ENNReal.ofReal_mul hK_pos.le, h2']
      have hK_eq : ENNReal.ofReal K * V ^ (1 / 2 : ℝ) = V ^ (1 / 4 : ℝ) := by
        have hV_of : ENNReal.ofReal V.toReal = V := ENNReal.ofReal_toReal hV_ne
        calc ENNReal.ofReal K * V ^ (1 / 2 : ℝ)
            = ENNReal.ofReal (V.toReal ^ (-1 / 4 : ℝ)) *
                (ENNReal.ofReal V.toReal) ^ (1 / 2 : ℝ) := by rw [hV_of]
          _ = ENNReal.ofReal (V.toReal ^ (-1 / 4 : ℝ) * V.toReal ^ (1 / 2 : ℝ)) := by
                rw [ENNReal.ofReal_rpow_of_nonneg hV_pos.le (by positivity),
                  ← ENNReal.ofReal_mul (Real.rpow_nonneg hV_pos.le _)]
          _ = ENNReal.ofReal (V.toReal ^ (1 / 4 : ℝ)) := by
                rw [← Real.rpow_add hV_pos]; norm_num
          _ = V ^ (1 / 4 : ℝ) := by
                rw [← ENNReal.ofReal_rpow_of_nonneg hV_pos.le (by positivity), hV_of]
      calc ‖sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1) u 0‖ₑ * V ^ (1 / 4 : ℝ)
          = ‖sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1) u 0‖ₑ *
              (ENNReal.ofReal K * V ^ (1 / 2 : ℝ)) := by rw [hK_eq]
        _ = ENNReal.ofReal K *
              (‖sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1) u 0‖ₑ * V ^ (1 / 2 : ℝ)) := by ring
        _ ≤ ENNReal.ofReal K *
              (‖sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1) u 0‖ₑ * V ^ (1 / 2 : ℝ)) := le_rfl
  · have hd1 : 1 ≤ Module.finrank ℝ E := Nat.one_le_iff_ne_zero.2 hd0
    have hpr : 2 < Module.finrank ℝ E → ((4 : ℝ≥0) : ℝ) ≤
        sobolevCriticalExponent (Module.finrank ℝ E) 2 := fun h2 ↦ by
      have hd3 : Module.finrank ℝ E = 3 := by omega
      rw [hd3, sobolevCriticalExponent_two (by norm_num : (3 : ℕ) ≠ 2)]
      norm_num
    obtain ⟨K, hK, hgn⟩ :=
      MeasureTheory.exists_pos_eLpNorm_le_gagliardoNirenberg_two (E := E) (F' := ℂ) volume hd1
        (p := (4 : ℝ≥0)) (q := (2 : ℝ≥0)) two_pos (by norm_num) hpr
    set θ : ℝ := gagliardoNirenbergExponent (Module.finrank ℝ E) 4 2 2
    have hθ_eq : θ = (Module.finrank ℝ E : ℝ) / 4 := by
      dsimp only [θ]
      rw [gagliardoNirenbergExponent_of_ne (by norm_num) two_ne_zero (by ring_nf; norm_num)]
      ring
    have hθ0 : 0 ≤ θ := by rw [hθ_eq]; positivity
    have hθ1 : θ ≤ 1 := by
      rw [hθ_eq]
      have : (Module.finrank ℝ E : ℝ) ≤ 3 := by exact_mod_cast hd
      linarith
    set C : ℝ := K * (2 * Real.pi) ^ θ
    have hC : 0 < C := mul_pos hK (Real.rpow_pos_of_pos (by positivity) θ)
    refine ⟨C, hC, fun u ↦ ?_⟩
    rw [← hθ_eq]
    have hschwartz (ψ : 𝓢(E, ℂ)) :
        eLpNorm (sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1)
          (SchwartzMap.toBesselPotentialSpaceCLM 1 2 ψ)) 4 volume ≤
            ENNReal.ofReal (C *
              ‖sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1)
                (SchwartzMap.toBesselPotentialSpaceCLM 1 2 ψ)‖ ^ (1 - θ) *
              ‖SchwartzMap.toBesselPotentialSpaceCLM 1 2 ψ‖ ^ θ) := by
      have hw1 : MemSobolevW1 (ψ : E → ℂ) 2 2 volume := by
        refine memSobolevW1_iff.2 ⟨(ψ.smooth 1), ψ.memLp 2 volume, ?_⟩
        refine memLp_iff.2 ((eLpNorm_fderiv_schwartz_le ψ).trans_lt ENNReal.ofReal_lt_top)
      have hbound := (hgn hw1).2.1
      have hL2 : eLpNorm (ψ : E → ℂ) 2 volume =
          ENNReal.ofReal ‖sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1)
            (SchwartzMap.toBesselPotentialSpaceCLM 1 2 ψ)‖ := by
        rw [ofReal_norm, toLp2_toBesselPotentialSpaceCLM, Lp.eNorm_def]
        exact (eLpNorm_congr_ae (ψ.coeFn_toLp 2)).symm
      calc eLpNorm (sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1)
            (SchwartzMap.toBesselPotentialSpaceCLM 1 2 ψ)) 4 volume
          = eLpNorm (ψ.toLp 2 volume : E → ℂ) 4 volume := by
              rw [toLp2_toBesselPotentialSpaceCLM]
        _ = eLpNorm (ψ : E → ℂ) 4 volume := eLpNorm_congr_ae (ψ.coeFn_toLp 2)
        _ ≤ ENNReal.ofReal K * eLpNorm (ψ : E → ℂ) 2 volume ^ (1 - θ) *
              eLpNorm (fderiv ℝ (ψ : E → ℂ)) 2 volume ^ θ := hbound
        _ ≤ ENNReal.ofReal K *
              ENNReal.ofReal ‖sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1)
                (SchwartzMap.toBesselPotentialSpaceCLM 1 2 ψ)‖ ^ (1 - θ) *
              ENNReal.ofReal (2 * Real.pi * ‖SchwartzMap.toBesselPotentialSpaceCLM 1 2 ψ‖) ^ θ := by
              rw [hL2]
              have h1θ : 0 ≤ 1 - θ := sub_nonneg.2 hθ1
              gcongr
              exact eLpNorm_fderiv_schwartz_le ψ
        _ = ENNReal.ofReal (C *
              ‖sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1)
                (SchwartzMap.toBesselPotentialSpaceCLM 1 2 ψ)‖ ^ (1 - θ) *
              ‖SchwartzMap.toBesselPotentialSpaceCLM 1 2 ψ‖ ^ θ) := by
              rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (sub_nonneg.2 hθ1),
                ENNReal.ofReal_rpow_of_nonneg (by positivity) hθ0,
                ← ENNReal.ofReal_mul hK.le, ← ENNReal.ofReal_mul (by positivity),
                Real.mul_rpow (by positivity) (norm_nonneg _)]
              congr 1; dsimp [C]; ring
    have hdense := SchwartzMap.denseRange_toBesselPotentialSpaceCLM (E := E) (F := ℂ) 1
      (p := 2) ENNReal.ofNat_ne_top
    obtain ⟨ψseq, hψtend⟩ := mem_closure_iff_seq_limit.1 (hdense u)
    choose φ hφ using fun n ↦ (Set.mem_range.1 (hψtend.1 n))
    have hφ_tend : Tendsto (fun n ↦ SchwartzMap.toBesselPotentialSpaceCLM 1 2 (φ n)) atTop (𝓝 u) :=
      by simpa only [hφ] using hψtend.2
    have hLp_tend : Tendsto (fun n ↦ sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1)
        (SchwartzMap.toBesselPotentialSpaceCLM 1 2 (φ n))) atTop
        (𝓝 (sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1) u)) :=
      ((sobolevToLp2 (E := E) (zero_le_one : (0 : ℝ) ≤ 1)).continuous.tendsto u).comp hφ_tend
    obtain ⟨ns, hns_mono, hns_ae⟩ :=
      (MeasureTheory.tendstoInMeasure_of_tendsto_Lp hLp_tend).exists_seq_tendsto_ae
    have hlim : eLpNorm (sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1) u) 4 volume ≤
        liminf (fun n ↦ eLpNorm (sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1)
          (SchwartzMap.toBesselPotentialSpaceCLM 1 2 (φ (ns n)))) 4 volume) atTop :=
      MeasureTheory.Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n ↦ Lp.aestronglyMeasurable _)
        _ (Lp.aestronglyMeasurable _) hns_ae
    have hnorm_tend : Tendsto (fun n ↦ ENNReal.ofReal
        (C * ‖sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1)
            (SchwartzMap.toBesselPotentialSpaceCLM 1 2 (φ (ns n)))‖ ^ (1 - θ) *
          ‖SchwartzMap.toBesselPotentialSpaceCLM 1 2 (φ (ns n))‖ ^ θ)) atTop
        (𝓝 (ENNReal.ofReal (C *
          ‖sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1) u‖ ^ (1 - θ) * ‖u‖ ^ θ))) := by
      have h1 : Tendsto (fun n ↦ ‖sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1)
          (SchwartzMap.toBesselPotentialSpaceCLM 1 2 (φ (ns n)))‖ ^ (1 - θ)) atTop
          (𝓝 (‖sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1) u‖ ^ (1 - θ))) :=
        ((continuous_id.rpow_const fun _ ↦ Or.inr (sub_nonneg.2 hθ1)).tendsto _).comp
          (hLp_tend.comp hns_mono.tendsto_atTop).norm
      have h2 : Tendsto (fun n ↦ ‖SchwartzMap.toBesselPotentialSpaceCLM 1 2 (φ (ns n))‖ ^ θ) atTop
          (𝓝 (‖u‖ ^ θ)) :=
        ((continuous_id.rpow_const fun _ ↦ Or.inr hθ0).tendsto _).comp
          (hφ_tend.comp hns_mono.tendsto_atTop).norm
      exact (ENNReal.continuous_ofReal.tendsto _).comp ((tendsto_const_nhds.mul h1).mul h2)
    calc eLpNorm (sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1) u) 4 volume
        ≤ liminf (fun n ↦ eLpNorm (sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1)
            (SchwartzMap.toBesselPotentialSpaceCLM 1 2 (φ (ns n)))) 4 volume) atTop := hlim
      _ ≤ liminf (fun n ↦ ENNReal.ofReal
            (C * ‖sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1)
                (SchwartzMap.toBesselPotentialSpaceCLM 1 2 (φ (ns n)))‖ ^ (1 - θ) *
              ‖SchwartzMap.toBesselPotentialSpaceCLM 1 2 (φ (ns n))‖ ^ θ)) atTop :=
            liminf_le_liminf (Eventually.of_forall fun n ↦ hschwartz (φ (ns n)))
      _ = ENNReal.ofReal (C *
            ‖sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1) u‖ ^ (1 - θ) * ‖u‖ ^ θ) :=
            hnorm_tend.liminf_eq

/-- **Quantitative Sobolev `H¹(E, ℂ) ↪ L⁴(E, ℂ)` embedding** for `finrank ℝ E ≤ 3`: there exists
`C > 0` (depending only on `E`) such that every `u ∈ H^{1}(E, ℂ)` satisfies
`eLpNorm (sobolevToLp2 _ u) 4 volume ≤ ENNReal.ofReal (C * ‖u‖)`. -/
theorem exists_eLpNorm_four_sobolevToLp2_le (hd : Module.finrank ℝ E ≤ 3) :
    ∃ C > 0, ∀ u : H^{1}(E, ℂ),
      eLpNorm (sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1) u) 4 volume ≤
        ENNReal.ofReal (C * ‖u‖) := by
  obtain ⟨C, hC, hgn⟩ := exists_eLpNorm_four_le_rpow_sobolevToLp2_mul_rpow (E := E) hd
  refine ⟨C, hC, fun u ↦ (hgn u).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  set θ : ℝ := (Module.finrank ℝ E : ℝ) / 4
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 1 := by
    have : (Module.finrank ℝ E : ℝ) ≤ 3 := by exact_mod_cast hd
    dsimp only [θ]; linarith
  have h1θ : 0 ≤ 1 - θ := sub_nonneg.2 hθ1
  calc C * ‖sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1) u‖ ^ (1 - θ) * ‖u‖ ^ θ
      ≤ C * ‖u‖ ^ (1 - θ) * ‖u‖ ^ θ := by
          gcongr
          exact norm_sobolevToLp2_le zero_le_one u
    _ = C * (‖u‖ ^ (1 - θ) * ‖u‖ ^ θ) := by ring
    _ = C * ‖u‖ := by
          rw [← Real.rpow_add_of_nonneg (norm_nonneg u) h1θ hθ0, sub_add_cancel, Real.rpow_one]

/-! #### Exact Plancherel `H²` norm-squared identity -/

private theorem toLp_lineDerivH_eq_fourierMultiplier (s : ℝ) (v : E) (u : H^{s}(E, ℂ)) :
    ((𝓕 (lineDerivH ℂ s v u).toLp : Lp ℂ 2 (volume : Measure E)) : E → ℂ) =ᵐ[volume]
      fun ξ : E ↦ ((2 * Real.pi * Complex.I) *
        (((inner ℝ ξ v * (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ)) : ℝ) : ℂ)) *
        (𝓕 u.toLp : Lp ℂ 2 (volume : Measure E)) ξ := by
  have hcont : Continuous fun ξ : E ↦ (2 * Real.pi * Complex.I) *
      (((inner ℝ ξ v * (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ)) : ℝ) : ℂ) := by
    refine continuous_const.mul (Complex.continuous_ofReal.comp ?_)
    exact (continuous_id.inner continuous_const).mul <|
      (by fun_prop : Continuous fun ξ : E ↦ 1 + ‖ξ‖ ^ 2).rpow_const fun ξ ↦
        Or.inl (by positivity : (0 : ℝ) < 1 + ‖ξ‖ ^ 2).ne'
  have hmem : MemLp (fun ξ : E ↦ (2 * Real.pi * Complex.I) *
      (((inner ℝ ξ v * (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ)) : ℝ) : ℂ)) ∞ volume := by
    refine memLp_top_of_bound hcont.aestronglyMeasurable (2 * Real.pi * ‖v‖)
      (Eventually.of_forall fun ξ ↦ ?_)
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I,
      mul_one, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs,
      abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ))]
    have h1 : |inner ℝ ξ v| ≤ ‖ξ‖ * ‖v‖ := abs_real_inner_le_norm ξ v
    have h2 : ‖ξ‖ * (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) ≤ 1 := by
      have hsq : (‖ξ‖ * (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ)) ^ 2 ≤ 1 ^ 2 := by
        rw [mul_pow, ← Real.rpow_natCast ((1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ)) 2,
          ← Real.rpow_mul (by positivity), show (-1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num,
          Real.rpow_neg_one, one_pow, ← div_eq_mul_inv, div_le_one (by positivity)]
        linarith
      exact le_of_sq_le_sq hsq zero_le_one
    calc 2 * Real.pi * (|inner ℝ ξ v| * (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ))
        ≤ 2 * Real.pi * ((‖ξ‖ * ‖v‖) * (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ)) := by gcongr
      _ = 2 * Real.pi * ‖v‖ * (‖ξ‖ * (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ)) := by ring
      _ ≤ 2 * Real.pi * ‖v‖ * 1 := by gcongr
      _ = 2 * Real.pi * ‖v‖ := mul_one _
  have htoLp : (lineDerivH ℂ s v u).toLp =
      Lp.fourierMultiplierCLM ℂ (hmem.toLp _) u.toLp := by
    have hsymb : (fun ξ : E ↦ (2 * Real.pi * Complex.I) *
          (((inner ℝ ξ v * (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ)) : ℝ) : ℂ)) =
        (2 * Real.pi * Complex.I) •
          fun x : E ↦ (((inner ℝ x v * (1 + ‖x‖ ^ 2) ^ (-1 / 2 : ℝ)) : ℝ) : ℂ) := by
      ext ξ; rfl
    have htg : (fun ξ : E ↦ (2 * Real.pi * Complex.I) *
        (((inner ℝ ξ v * (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ)) : ℝ) : ℂ)).HasTemperateGrowth := by
      rw [hsymb]; fun_prop
    refine LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ)
      (μ := (volume : Measure E)) (p := 2)) ?_
    simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply]
    rw [← (lineDerivH ℂ s v u).bessel_toDistr_eq_toLp, toDistr_lineDerivH,
      ← Lp.fourierMultiplierCLM_toTemperedDistribution_eq u.toLp htg hmem,
      ← u.bessel_toDistr_eq_toLp]
    have hcomp : besselPotential E ℂ (s - 1) (∂_{v} u.toDistr) =
        besselPotential E ℂ s (besselPotential E ℂ (-1) (∂_{v} u.toDistr)) := by
      rw [besselPotential_besselPotential_apply, show -1 + s = s - 1 by ring]
    have hg : (fun x : E ↦ (((inner ℝ x v * (1 + ‖x‖ ^ 2) ^ (-1 / 2 : ℝ)) : ℝ) : ℂ))
        |>.HasTemperateGrowth := by fun_prop
    rw [hcomp, besselPotential_neg_one_lineDerivOp_eq, ContinuousLinearMap.map_smul_of_tower]
    have hcomm : besselPotential E ℂ s
        (TemperedDistribution.fourierMultiplierCLM ℂ
          (fun x : E ↦ (((inner ℝ x v * (1 + ‖x‖ ^ 2) ^ (-1 / 2 : ℝ)) : ℝ) : ℂ)) u.toDistr) =
        TemperedDistribution.fourierMultiplierCLM ℂ
          (fun x : E ↦ (((inner ℝ x v * (1 + ‖x‖ ^ 2) ^ (-1 / 2 : ℝ)) : ℝ) : ℂ))
          (besselPotential E ℂ s u.toDistr) := by
      rw [besselPotential, TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply hg
          (by fun_prop),
        mul_comm, ← TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply
          (by fun_prop) hg]
    rw [hcomm, hsymb, TemperedDistribution.fourierMultiplierCLM_smul hg, smul_apply]
  rw [htoLp, Lp.fourier_fourierMultiplierCLM]
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (hmem.toLp _) (𝓕 u.toLp), hmem.coeFn_toLp] with ξ h1 h2
  rw [h1, Pi.smul_apply', h2, smul_eq_mul]

/-- **Exact Plancherel `H²` norm-squared identity**: for any orthonormal basis `b` of `E` and any
`u ∈ H^{2}(E, ℂ)`,
`‖u‖_{H²}² = ‖sobolevToLp2 u‖_{L²}² + 2 (2π)⁻² ∑_i ‖∂_{b_i} u‖_{L²}²
  + (2π)⁻⁴ ∑_i ∑_j ‖∂_{b_i} ∂_{b_j} u‖_{L²}²`. -/
theorem norm_sq_H2_eq {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (u : H^{2}(E, ℂ)) :
    ‖u‖ ^ 2 =
      ‖sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) u‖ ^ 2 +
        2 * (2 * Real.pi) ^ (-2 : ℤ) *
          ∑ i : ι, ‖sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1)
            (lineDerivH ℂ 2 (b i) u)‖ ^ 2 +
        (2 * Real.pi) ^ (-4 : ℤ) *
          ∑ i : ι, ∑ j : ι,
            ‖(lineDerivH ℂ (2 - 1) (b i) (lineDerivH ℂ 2 (b j) u)).toLp‖ ^ 2 := by
  have h01 : (0 : ℝ) ≤ 2 - 1 := by norm_num
  have h02 : (0 : ℝ) ≤ 2 := by norm_num
  have hu_L2 (f : Lp ℂ 2 (volume : Measure E)) :
      ‖f‖ ^ 2 = ∫ ξ : E, ‖(𝓕 f : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2 := by
    have hnorm : ‖f‖ = ‖(𝓕 f : Lp ℂ 2 (volume : Measure E))‖ :=
      ((Lp.fourierTransformₗᵢ E ℂ).norm_map f).symm
    have hre (x : ℝ) : (((x : ℂ) ^ 2).re) = x ^ 2 := by norm_cast
    have hin : ((@inner ℂ (Lp ℂ 2 (volume : Measure E)) _ (𝓕 f) (𝓕 f))).re =
        ‖(𝓕 f : Lp ℂ 2 (volume : Measure E))‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, hre]
    rw [hnorm, ← hin, L2.inner_def, ← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm (L2.integrable_inner (𝓕 f) (𝓕 f))]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    simp [Complex.reCLM_apply, inner_self_eq_norm_sq_to_K, hre]
  have hint_L2 (f : Lp ℂ 2 (volume : Measure E)) : Integrable (fun ξ : E ↦ ‖f ξ‖ ^ 2) :=
    (L2.integrable_inner (𝕜 := ℂ) f f).re.congr (Eventually.of_forall fun ξ ↦ by
      simp [inner_self_eq_norm_sq_to_K, RCLike.re_to_complex]; norm_cast)
  have hF0 : ((𝓕 (sobolevToLp2 h02 u) : Lp ℂ 2 (volume : Measure E)) : E → ℂ) =ᵐ[volume]
      fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (-1 : ℝ) : ℝ) : ℂ) *
        (𝓕 u.toLp : Lp ℂ 2 (volume : Measure E)) ξ := by
    rw [sobolevToLp2_def]
    filter_upwards [fourier_inclusion_ae h02 u] with ξ h
    simpa [show ((0 : ℝ) - 2) / 2 = -1 by norm_num] using h
  have hF1 (i : ι) : ((𝓕 (sobolevToLp2 h01 (lineDerivH ℂ 2 (b i) u)) :
        Lp ℂ 2 (volume : Measure E)) : E → ℂ) =ᵐ[volume]
      fun ξ : E ↦ (2 * Real.pi * Complex.I) *
        (((inner ℝ ξ (b i) * (1 + ‖ξ‖ ^ 2) ^ (-1 : ℝ)) : ℝ) : ℂ) *
        (𝓕 u.toLp : Lp ℂ 2 (volume : Measure E)) ξ := by
    rw [sobolevToLp2_def]
    filter_upwards [fourier_inclusion_ae h01 (lineDerivH ℂ 2 (b i) u),
      toLp_lineDerivH_eq_fourierMultiplier 2 (b i) u] with ξ h1 h2
    rw [h1, h2]
    have hexp : (1 + ‖ξ‖ ^ 2) ^ (((0 : ℝ) - (2 - 1)) / 2) * (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) =
        (1 + ‖ξ‖ ^ 2) ^ (-1 : ℝ) := by
      rw [← Real.rpow_add (by positivity)]; norm_num
    push_cast [← hexp]; ring
  have hF2 (i j : ι) : ((𝓕 (lineDerivH ℂ (2 - 1) (b i) (lineDerivH ℂ 2 (b j) u)).toLp :
        Lp ℂ 2 (volume : Measure E)) : E → ℂ) =ᵐ[volume]
      fun ξ : E ↦ ((2 * Real.pi * Complex.I) ^ 2) *
        (((inner ℝ ξ (b i) * inner ℝ ξ (b j) * (1 + ‖ξ‖ ^ 2) ^ (-1 : ℝ)) : ℝ) : ℂ) *
        (𝓕 u.toLp : Lp ℂ 2 (volume : Measure E)) ξ := by
    filter_upwards [toLp_lineDerivH_eq_fourierMultiplier (2 - 1) (b i) (lineDerivH ℂ 2 (b j) u),
      toLp_lineDerivH_eq_fourierMultiplier 2 (b j) u] with ξ h1 h2
    rw [h1, h2]
    have hexp : (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) * (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) =
        (1 + ‖ξ‖ ^ 2) ^ (-1 : ℝ) := by
      rw [← Real.rpow_add (by positivity)]; norm_num
    push_cast [← hexp]; ring
  rw [← BesselPotentialSpace.norm_toLp_eq u, hu_L2 u.toLp, hu_L2 (sobolevToLp2 h02 u)]
  simp_rw [hu_L2 (sobolevToLp2 h01 (lineDerivH ℂ 2 (b _) u)),
    hu_L2 (lineDerivH ℂ (2 - 1) (b _) (lineDerivH ℂ 2 (b _) u)).toLp]
  have hint0 := hint_L2 (𝓕 (sobolevToLp2 h02 u) : Lp ℂ 2 (volume : Measure E))
  have hint1 (i : ι) := hint_L2
    (𝓕 (sobolevToLp2 h01 (lineDerivH ℂ 2 (b i) u)) : Lp ℂ 2 (volume : Measure E))
  have hint2 (i j : ι) := hint_L2
    (𝓕 (lineDerivH ℂ (2 - 1) (b i) (lineDerivH ℂ 2 (b j) u)).toLp : Lp ℂ 2 (volume : Measure E))
  have hint01 : Integrable (fun ξ : E ↦
      ‖(𝓕 (sobolevToLp2 h02 u) : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2 +
        2 * (2 * Real.pi) ^ (-2 : ℤ) *
          ∑ i : ι, ‖(𝓕 (sobolevToLp2 h01 (lineDerivH ℂ 2 (b i) u)) :
            Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2) :=
    hint0.add ((integrable_finsetSum Finset.univ fun i _ ↦ hint1 i).const_mul _)
  have hint2_tot : Integrable (fun ξ : E ↦
      (2 * Real.pi) ^ (-4 : ℤ) *
        ∑ i : ι, ∑ j : ι, ‖(𝓕 (lineDerivH ℂ (2 - 1) (b i) (lineDerivH ℂ 2 (b j) u)).toLp :
          Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2) :=
    (integrable_finsetSum Finset.univ
      fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ hint2 i j).const_mul _
  rw [← integral_finsetSum Finset.univ (fun i _ ↦ hint1 i), ← integral_const_mul,
    ← integral_add hint0 ((integrable_finsetSum Finset.univ fun i _ ↦ hint1 i).const_mul _)]
  have hsum2 : ∑ i : ι, ∑ j : ι,
      ∫ ξ : E, ‖(𝓕 (lineDerivH ℂ (2 - 1) (b i) (lineDerivH ℂ 2 (b j) u)).toLp :
        Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2 =
      ∫ ξ : E, ∑ i : ι, ∑ j : ι,
        ‖(𝓕 (lineDerivH ℂ (2 - 1) (b i) (lineDerivH ℂ 2 (b j) u)).toLp :
          Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2 := by
    simp_rw [← integral_finsetSum Finset.univ (fun j _ ↦ hint2 _ j)]
    rw [← integral_finsetSum Finset.univ
      (fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ hint2 i j)]
  rw [hsum2, ← integral_const_mul, ← integral_add hint01 hint2_tot]
  refine integral_congr_ae ?_
  filter_upwards [hF0, ae_all_iff.2 hF1, ae_all_iff.2 fun i ↦ ae_all_iff.2 (hF2 i)] with ξ h0 h1 h2
  rw [h0]
  simp_rw [h1, h2]
  have h1_pos : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hwt : (1 + ‖ξ‖ ^ 2) ^ (-1 : ℝ) = (1 + ‖ξ‖ ^ 2)⁻¹ := Real.rpow_neg_one _
  have hsum_sq : ∑ i : ι, (inner ℝ ξ (b i)) ^ 2 = ‖ξ‖ ^ 2 := by
    simpa only [real_inner_comm ξ] using b.sum_sq_inner_right ξ
  have ht0 : ‖(((1 + ‖ξ‖ ^ 2) ^ (-1 : ℝ) : ℝ) : ℂ) *
      (𝓕 u.toLp : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2 =
      (1 + ‖ξ‖ ^ 2)⁻¹ ^ 2 * ‖(𝓕 u.toLp : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2 := by
    rw [norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (1 + ‖ξ‖ ^ 2) ^ (-1 : ℝ)), hwt]
  have ht1 (i : ι) : ‖(2 * Real.pi * Complex.I) *
      (((inner ℝ ξ (b i) * (1 + ‖ξ‖ ^ 2) ^ (-1 : ℝ)) : ℝ) : ℂ) *
      (𝓕 u.toLp : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2 =
      (2 * Real.pi) ^ 2 * (inner ℝ ξ (b i)) ^ 2 * (1 + ‖ξ‖ ^ 2)⁻¹ ^ 2 *
        ‖(𝓕 u.toLp : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2 := by
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Complex.norm_I, mul_one, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_real,
      Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 + ‖ξ‖ ^ 2) ^ (-1 : ℝ)),
      mul_pow, mul_pow, mul_pow, mul_pow, sq_abs, hwt]; ring
  have ht2 (i j : ι) : ‖((2 * Real.pi * Complex.I) ^ 2) *
      (((inner ℝ ξ (b i) * inner ℝ ξ (b j) * (1 + ‖ξ‖ ^ 2) ^ (-1 : ℝ)) : ℝ) : ℂ) *
      (𝓕 u.toLp : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2 =
      (2 * Real.pi) ^ 4 * ((inner ℝ ξ (b i)) ^ 2 * (inner ℝ ξ (b j)) ^ 2) *
        (1 + ‖ξ‖ ^ 2)⁻¹ ^ 2 * ‖(𝓕 u.toLp : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2 := by
    rw [norm_mul, norm_mul, norm_pow, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Complex.norm_I, mul_one, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_real,
      Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 + ‖ξ‖ ^ 2) ^ (-1 : ℝ)),
      mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, sq_abs, sq_abs, hwt]; ring
  simp_rw [ht0, ht1, ht2, ← Finset.sum_mul, ← Finset.mul_sum, hsum_sq]
  have h2pi_z2 : (2 * Real.pi) ^ (-2 : ℤ) = ((2 * Real.pi) ^ 2)⁻¹ := by
    rw [zpow_neg, zpow_two, sq]
  have h2pi_z4 : (2 * Real.pi) ^ (-4 : ℤ) = ((2 * Real.pi) ^ 4)⁻¹ := by
    rw [zpow_neg]; norm_cast
  rw [← Finset.sum_mul, hsum_sq, h2pi_z2, h2pi_z4]
  field_simp [h2pi_ne, h1_pos.ne']
  ring

end SobolevEmbeddings

end TauCeti
