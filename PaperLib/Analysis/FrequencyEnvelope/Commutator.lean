module

public import PaperLib.Analysis.FrequencyEnvelope.HardyAlgebra

import PaperLib.Analysis.FunctionalSpaces.BesselLift
import PaperLib.Analysis.ParadifferentialPropagation.BonyDecomposition
import TauCeti.Analysis.Convolution.Weighted
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.Convolution
import TauCeti.Analysis.Sobolev.BesselPotential.Algebra
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Lp
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Peetre

/-!
# Tame Products, Low-Regularity Multiplication, and Fractional Commutators on `H^{s}`

This module develops Moser–Bony tame products, weighted low-regularity multiplication
`H^{s} × H^{r} → H^{r}` (`finrank ℝ E + 2 |r| < 2 s`), one-sided Hardy commutators `[P_±, f] g`,
opposite-sign `L²` derivative commutators `[P_+, a] ∂_x w`, and fractional Kato–Ponce commutators
`[J^σ, f] g` on `H^{s}(E)`.

## Main declarations

* `BesselPotentialSpace.exists_norm_mul_tame_le`: Moser–Bony tame product estimate on
  `L^∞ ∩ H^{σ}(E)` (`σ ≥ 0`).
* `BesselPotentialSpace.mulOfAbsLtCLM`, `BesselPotentialSpace.mulLowCLM`: low-regularity
  multiplication `H^{s} × H^{r} → H^{r}` (`finrank ℝ E + 2 |r| < 2 s`) and
  `H^{s} × H^{s - 2} → H^{s - 2}`.
* `BesselPotentialSpace.hardyPosCommCLM`, `BesselPotentialSpace.hardyNegCommCLM`,
  `BesselPotentialSpace.hardyPosDerivCommL2CLM`: one-sided Hardy commutators and opposite-sign
  `L²` commutator `[P_+, a] ∂_x w`.
* `BesselPotentialSpace.besselCommCLM`, `BesselPotentialSpace.exists_norm_besselCommCLM_le`:
  fractional Kato–Ponce commutator `[J^σ, f] g` on `H^{σ}(ℝ) × H^{σ - 1}(ℝ)`.
-/

public section

noncomputable section

open MeasureTheory FourierTransform TemperedDistribution Filter Topology ContinuousLinearMap
open scoped ENNReal SchwartzMap BesselPotentialSpace ComplexInnerProductSpace ZeroAtInfty
  LineDeriv RealInnerProductSpace Convolution

namespace BesselPotentialSpace

/-! ### 4. Tame Product, Low-Regularity Product, Hardy & Fractional Kato–Ponce Commutators -/

section TameAndCommutators

section TameProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Moser–Bony tame product estimate on `L^∞ ∩ H^{σ}(E)`** (`σ ≥ 0`):
for `u, v ∈ L^∞ ∩ H^{σ}(E)`, `u · v ∈ H^{σ}(E)` with
`‖u · v‖_{H^σ} ≤ C (‖u‖_{L^∞} ‖v‖_{H^σ} + ‖u‖_{H^σ} ‖v‖_{L^∞})`. -/
theorem exists_norm_mul_tame_le {σ : ℝ} (hσ : 0 ≤ σ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {u_inf v_inf : Lp ℂ ∞ (volume : Measure E)} {u v : H^{σ}(E)},
        (u_inf : 𝓢'(E, ℂ)) = u.toDistr → (v_inf : 𝓢'(E, ℂ)) = v.toDistr →
        ∃ w : H^{σ}(E),
          w.toDistr = (((ContinuousLinearMap.mul ℂ ℂ).holderL volume ∞ ∞ ∞ u_inf v_inf :
            Lp ℂ ∞ (volume : Measure E)) : 𝓢'(E, ℂ)) ∧
          ‖w‖ ≤ C * (‖u_inf‖ * ‖v‖ + ‖u‖ * ‖v_inf‖) := by
  rcases hσ.eq_or_lt with rfl | hσ_pos
  · refine ⟨1, zero_le_one, fun {u_inf v_inf u v} _ hv ↦ ?_⟩
    set uv2 : Lp ℂ 2 (volume : Measure E) :=
      (ContinuousLinearMap.mul ℂ ℂ).holderL volume ∞ 2 2 u_inf v.toLp
    have hv_ae : (v_inf : E → ℂ) =ᵐ[volume] (v.toLp : E → ℂ) :=
      Lp.ae_eq_of_toTemperedDistribution_apply_eq v_inf ((Lp.memLp v.toLp).locallyIntegrable
        one_le_two) fun ψ ↦ by
        rw [hv, ← toDistr_toLp_inclusion (le_rfl : (0 : ℝ) ≤ 0) v, inclusion_self,
          Lp.toTemperedDistribution_apply]
    refine ⟨ofLp 0 uv2, ?_, ?_⟩
    · rw [toDistr_ofLp, neg_zero, besselPotential_zero, ContinuousLinearMap.id_apply]
      ext ψ; rw [Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply]
      refine integral_congr_ae ?_
      filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (p := ∞) (q := 2) (r := 2)
          u_inf v.toLp, (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (p := ∞) (q := ∞) (r := ∞)
          u_inf v_inf, hv_ae] with x h₁ h₂ h₃
      change ψ x • ((ContinuousLinearMap.mul ℂ ℂ).holder 2 u_inf v.toLp : E → ℂ) x =
        ψ x • ((ContinuousLinearMap.mul ℂ ℂ).holder ∞ u_inf v_inf : E → ℂ) x
      rw [h₁, h₂, h₃]
    · have h1 := ((ContinuousLinearMap.mul ℂ ℂ).holderL (μ := (volume : Measure E))
        (p := ∞) (q := 2) (r := 2)).le_opNorm₂ u_inf v.toLp
      have h2 : ‖(ContinuousLinearMap.mul ℂ ℂ).holderL (μ := (volume : Measure E)) ∞ 2 2‖ ≤ 1 :=
        (ContinuousLinearMap.norm_holderL_le _).trans (ContinuousLinearMap.opNorm_mul_le _ _)
      have hle : ‖uv2‖ ≤ ‖u_inf‖ * ‖v‖ := by
        have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (norm_nonneg u_inf))
          (norm_nonneg v.toLp)
        rw [one_mul] at hm
        exact (h1.trans hm).trans_eq (by rw [norm_toLp_eq])
      rw [← norm_toLp_eq, toLp_ofLp]
      nlinarith [norm_nonneg u, norm_nonneg v_inf]
  · let φ : ContDiffBump (0 : E) := ⟨1, 2, zero_lt_one, one_lt_two⟩
    let E_eq := TauCeti.BesovSpace.equivBesselPotentialSpace (E := E) ℂ φ σ
    obtain ⟨C₀, hC₀, htame⟩ := TauCeti.BesovSpace.exists_norm_bony_tame_le (E := E) φ hσ_pos
    let L₁ := E_eq.toContinuousLinearMap
    let L₂ := E_eq.symm.toContinuousLinearMap
    refine ⟨‖L₁‖ * C₀ * ‖ContinuousLinearMap.mul ℂ ℂ‖ * ‖L₂‖, by positivity,
      fun {u_inf v_inf u v} hu hv ↦ ?_⟩
    have huB : (u_inf : 𝓢'(E, ℂ)) = (E_eq.symm u).toDistr := by
      rw [hu, TauCeti.BesovSpace.toDistr_equivBesselPotentialSpace_symm]
    have hvB : (v_inf : 𝓢'(E, ℂ)) = (E_eq.symm v).toDistr := by
      rw [hv, TauCeti.BesovSpace.toDistr_equivBesselPotentialSpace_symm]
    set wB := (TauCeti.BesovSpace.memBesov_holderL_of_linfty hσ_pos (ContinuousLinearMap.mul ℂ ℂ)
      huB hvB).toBesovSpace
    refine ⟨E_eq wB, ?_, ?_⟩
    · rw [TauCeti.BesovSpace.toDistr_equivBesselPotentialSpace,
        TemperedDistribution.MemBesov.toDistr_toBesovSpace]
    · have h1 := L₁.le_opNorm wB; have h2 := htame (ContinuousLinearMap.mul ℂ ℂ) huB hvB
      have h3 : ‖E_eq.symm u‖ ≤ ‖L₂‖ * ‖u‖ := L₂.le_opNorm u
      have h4 : ‖E_eq.symm v‖ ≤ ‖L₂‖ * ‖v‖ := L₂.le_opNorm v
      have hB : ‖u_inf‖ * ‖E_eq.symm v‖ + ‖E_eq.symm u‖ * ‖v_inf‖ ≤
          ‖L₂‖ * (‖u_inf‖ * ‖v‖ + ‖u‖ * ‖v_inf‖) := by
        nlinarith [norm_nonneg u_inf, norm_nonneg v_inf]
      have hmul : C₀ * ‖ContinuousLinearMap.mul ℂ ℂ‖ *
            (‖u_inf‖ * ‖E_eq.symm v‖ + ‖E_eq.symm u‖ * ‖v_inf‖) ≤
          C₀ * ‖ContinuousLinearMap.mul ℂ ℂ‖ * (‖L₂‖ * (‖u_inf‖ * ‖v‖ + ‖u‖ * ‖v_inf‖)) :=
        mul_le_mul_of_nonneg_left hB (by positivity)
      calc ‖E_eq wB‖ ≤ ‖L₁‖ * ‖wB‖ := h1
        _ ≤ ‖L₁‖ * (C₀ * ‖ContinuousLinearMap.mul ℂ ℂ‖ *
              (‖L₂‖ * (‖u_inf‖ * ‖v‖ + ‖u‖ * ‖v_inf‖))) :=
            mul_le_mul_of_nonneg_left (h2.trans hmul) (norm_nonneg _)
        _ = ‖L₁‖ * C₀ * ‖ContinuousLinearMap.mul ℂ ℂ‖ * ‖L₂‖ *
              (‖u_inf‖ * ‖v‖ + ‖u‖ * ‖v_inf‖) := by ring

end TameProduct

section WeightedBilinear

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Product of real Bessel-weight `ENNReal` casts adds the exponents. -/
private theorem rpow_cancel_enorm (a b : ℝ) (x : E) :
    ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ (a / 2)) * ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ (b / 2)) =
      ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ ((a + b) / 2)) := by
  rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by positivity), add_div]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem enorm_ofReal_one_add_sq_rpow (a : ℝ) (x : E) :
    ‖(((1 + ‖x‖ ^ 2) ^ a : ℝ) : ℂ)‖ₑ = ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ a) := by
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

private theorem eLpNorm_one_rpow_mul_fourier_le {s a : ℝ} (u : H^{s}(E)) :
    eLpNorm (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ ((a - s) / 2) : ℝ) : ℂ) *
      (𝓕 u.toLp : Lp ℂ 2 (volume : Measure E)) ξ) 1 volume ≤
    eLpNorm (fun ξ : E ↦ (1 + ‖ξ‖ ^ 2) ^ (-(s - a) / 2)) 2 volume * ‖u‖ₑ := by
  have heq : (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ ((a - s) / 2) : ℝ) : ℂ) *
      (𝓕 u.toLp : Lp ℂ 2 (volume : Measure E)) ξ) =
      (fun ξ : E ↦ (1 + ‖ξ‖ ^ 2) ^ (-(s - a) / 2)) •
        (𝓕 u.toLp : Lp ℂ 2 (volume : Measure E)) := by
    funext ξ; rw [Pi.smul_apply', Complex.real_smul, show -(s - a) / 2 = (a - s) / 2 by ring]
  rw [heq, ← ofReal_norm, ← norm_fourier_toLp_eq, ofReal_norm, Lp.eNorm_def]
  exact eLpNorm_smul_le_mul_eLpNorm_of_pos one_pos

/-- General bilinear Fourier-kernel constructor on `H^{s₁}(E) × H^{s₂}(E) → Lp ℂ 2 volume`. -/
def mkFourierKernelL2 {s₁ s₂ : ℝ} (K : E × E → ℂ)
    (hK : AEStronglyMeasurable K (volume.prod volume)) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ (u : H^{s₁}(E)) (v : H^{s₂}(E)),
      eLpNorm (fun ξ : E ↦ ∫⁻ η : E, ‖K (ξ, η) *
        ((((1 + ‖ξ - η‖ ^ 2) ^ (-s₁ / 2) : ℝ) : ℂ) * (𝓕 u.toLp : Lp ℂ 2 volume) (ξ - η)) *
        ((((1 + ‖η‖ ^ 2) ^ (-s₂ / 2) : ℝ) : ℂ) * (𝓕 v.toLp : Lp ℂ 2 volume) η)‖ₑ) 2 volume ≤
        ENNReal.ofReal C * ‖u‖ₑ * ‖v‖ₑ) :
    H^{s₁}(E) →L[ℂ] H^{s₂}(E) →L[ℂ] Lp ℂ 2 (volume : Measure E) :=
  let F : H^{s₁}(E) → E → ℂ := fun u ζ ↦
    (((1 + ‖ζ‖ ^ 2) ^ (-s₁ / 2) : ℝ) : ℂ) * (𝓕 u.toLp : Lp ℂ 2 (volume : Measure E)) ζ
  let G : H^{s₂}(E) → E → ℂ := fun v η ↦
    (((1 + ‖η‖ ^ 2) ^ (-s₂ / 2) : ℝ) : ℂ) * (𝓕 v.toLp : Lp ℂ 2 (volume : Measure E)) η
  let J : H^{s₁}(E) → H^{s₂}(E) → E × E → ℂ := fun u v p ↦ K p * F u (p.1 - p.2) * G v p.2
  have hJ_meas : ∀ u v, AEStronglyMeasurable (J u v) (volume.prod volume) := fun u v ↦ by
    have hF_m : AEStronglyMeasurable (F u) volume :=
      (Complex.continuous_ofReal.comp (Function.hasTemperateGrowth_one_add_norm_sq_rpow E
        (-s₁ / 2)).1.continuous).aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)
    have hG_m : AEStronglyMeasurable (G v) volume :=
      (Complex.continuous_ofReal.comp (Function.hasTemperateGrowth_one_add_norm_sq_rpow E
        (-s₂ / 2)).1.continuous).aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)
    exact (hK.mul (hF_m.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub volume volume))).mul
      hG_m.comp_snd
  have hH_meas : ∀ u v, AEStronglyMeasurable (fun ξ ↦ ∫ η, J u v (ξ, η)) volume :=
    fun u v ↦ (hJ_meas u v).integral_prod_right'
  have hH_eLp : ∀ u v, eLpNorm (fun ξ ↦ ∫ η, J u v (ξ, η)) 2 volume ≤
      ENNReal.ofReal C * ‖u‖ₑ * ‖v‖ₑ := fun u v ↦
    (eLpNorm_mono_eNorm (hH_meas u v) fun ξ ↦ by
      rw [eNorm_eq_self]; exact eNorm_integral_le_lintegral_eNorm _).trans (hbound u v)
  have hH_mem : ∀ u v, MemLp (fun ξ ↦ ∫ η, J u v (ξ, η)) 2 volume := fun u v ↦
    (hH_eLp u v).trans_lt (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top eNorm_lt_top) eNorm_lt_top)
  have hInt : ∀ u v, ∀ᵐ ξ ∂(volume : Measure E), Integrable (fun η ↦ J u v (ξ, η)) volume := by
    intro u v
    have hlt : eLpNorm (fun ξ ↦ ∫⁻ η, ‖J u v (ξ, η)‖ₑ) 2 volume < ∞ :=
      (hbound u v).trans_lt (ENNReal.mul_lt_top
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top eNorm_lt_top) eNorm_lt_top)
    have hlin : ∫⁻ ξ, (∫⁻ η, ‖J u v (ξ, η)‖ₑ) ^ (2 : ℝ) < ∞ := by
      have hm := (hJ_meas u v).eNorm.lintegral_prod_right'
      simpa [ENNReal.toReal_ofNat, eNorm_eq_self] using
        lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top hlt
    have hae_fin : ∀ᵐ ξ ∂(volume : Measure E), ∫⁻ η, ‖J u v (ξ, η)‖ₑ < ∞ := by
      filter_upwards [ae_lt_top' ((hJ_meas u v).eNorm.lintegral_prod_right'.pow_const 2) hlin.ne]
        with ξ hξ
      by_contra htop
      rw [not_lt, top_le_iff] at htop; rw [htop, ENNReal.top_rpow_of_pos two_pos] at hξ
      exact lt_irrefl ∞ hξ
    filter_upwards [(hJ_meas u v).prodMk_left, hae_fin] with ξ hm hf
    exact ⟨hm, hf⟩
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℂ (fun u v ↦ (hH_mem u v).toLp _)
      (fun u₁ u₂ v ↦ Lp.ext <| by
        filter_upwards [(hH_mem (u₁ + u₂) v).coeFn_toLp,
          Lp.coeFn_add ((hH_mem u₁ v).toLp _) ((hH_mem u₂ v).toLp _),
          (hH_mem u₁ v).coeFn_toLp, (hH_mem u₂ v).coeFn_toLp,
          hInt u₁ v, hInt u₂ v] with ξ h₀ hadd h₁ h₂ hi₁ hi₂
        rw [h₀, hadd, Pi.add_apply, h₁, h₂, ← integral_add hi₁ hi₂]
        refine integral_congr_ae ?_
        have hsh := (Measure.measurePreserving_sub_left (volume : Measure E) ξ
          ).quasiMeasurePreserving.ae (Lp.coeFn_add (𝓕 u₁.toLp) (𝓕 u₂.toLp))
        filter_upwards [hsh] with η hη
        dsimp only [J, F]; rw [toLp_add, FourierTransform.fourier_add, hη, Pi.add_apply]; ring)
      (fun c u v ↦ Lp.ext <| by
        filter_upwards [(hH_mem (c • u) v).coeFn_toLp,
          Lp.coeFn_smul c ((hH_mem u v).toLp _), (hH_mem u v).coeFn_toLp] with ξ h₀ hsm h₁
        rw [h₀, hsm, Pi.smul_apply, smul_eq_mul, h₁, ← integral_const_mul]
        refine integral_congr_ae ?_
        have hsh := (Measure.measurePreserving_sub_left (volume : Measure E) ξ
          ).quasiMeasurePreserving.ae (Lp.coeFn_smul c (𝓕 u.toLp))
        filter_upwards [hsh] with η hη
        dsimp only [J, F]
        rw [toLp_smul, FourierTransform.fourier_smul, hη, Pi.smul_apply, smul_eq_mul]; ring)
      (fun u v₁ v₂ ↦ Lp.ext <| by
        filter_upwards [(hH_mem u (v₁ + v₂)).coeFn_toLp,
          Lp.coeFn_add ((hH_mem u v₁).toLp _) ((hH_mem u v₂).toLp _),
          (hH_mem u v₁).coeFn_toLp, (hH_mem u v₂).coeFn_toLp,
          hInt u v₁, hInt u v₂] with ξ h₀ hadd h₁ h₂ hi₁ hi₂
        rw [h₀, hadd, Pi.add_apply, h₁, h₂, ← integral_add hi₁ hi₂]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add (𝓕 v₁.toLp) (𝓕 v₂.toLp)] with η hη
        dsimp only [J, G]; rw [toLp_add, FourierTransform.fourier_add, hη, Pi.add_apply]; ring)
      (fun c u v ↦ Lp.ext <| by
        filter_upwards [(hH_mem u (c • v)).coeFn_toLp,
          Lp.coeFn_smul c ((hH_mem u v).toLp _), (hH_mem u v).coeFn_toLp] with ξ h₀ hsm h₁
        rw [h₀, hsm, Pi.smul_apply, smul_eq_mul, h₁, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c (𝓕 v.toLp)] with η hη
        dsimp only [J, G]
        rw [toLp_smul, FourierTransform.fourier_smul, hη, Pi.smul_apply, smul_eq_mul]; ring))
    C fun u v ↦ by
      change ‖(hH_mem u v).toLp _‖ ≤ C * ‖u‖ * ‖v‖
      rw [Lp.norm_toLp]
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((hH_eLp u v).trans_eq ?_)
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hC, ofReal_norm, ofReal_norm]

/-- Pointwise a.e. integral formula for `mkFourierKernelL2`. -/
theorem coeFn_mkFourierKernelL2 {s₁ s₂ : ℝ} (K : E × E → ℂ)
    (hK : AEStronglyMeasurable K (volume.prod volume)) (C : ℝ) (hC : 0 ≤ C) (hbound)
    (u : H^{s₁}(E)) (v : H^{s₂}(E)) :
    (mkFourierKernelL2 K hK C hC hbound u v : E → ℂ) =ᵐ[volume] fun ξ ↦
      ∫ η : E, K (ξ, η) *
        ((((1 + ‖ξ - η‖ ^ 2) ^ (-s₁ / 2) : ℝ) : ℂ) * (𝓕 u.toLp : Lp ℂ 2 volume) (ξ - η)) *
        ((((1 + ‖η‖ ^ 2) ^ (-s₂ / 2) : ℝ) : ℂ) * (𝓕 v.toLp : Lp ℂ 2 volume) η) := by
  dsimp only [mkFourierKernelL2, LinearMap.mkContinuous₂_apply, LinearMap.mk₂_apply]
  exact MemLp.coeFn_toLp _

/-- Operator-norm bound for `mkFourierKernelL2`. -/
theorem norm_mkFourierKernelL2_apply_le {s₁ s₂ : ℝ} (K : E × E → ℂ)
    (hK : AEStronglyMeasurable K (volume.prod volume)) (C : ℝ) (hC : 0 ≤ C) (hbound)
    (u : H^{s₁}(E)) (v : H^{s₂}(E)) :
    ‖mkFourierKernelL2 K hK C hC hbound u v‖ ≤ C * ‖u‖ * ‖v‖ := by
  rw [Lp.norm_def]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [eLpNorm_congr_ae (coeFn_mkFourierKernelL2 K hK C hC hbound u v)]
  have hmeas : AEStronglyMeasurable (fun ξ : E ↦ ∫ η : E, K (ξ, η) *
      ((((1 + ‖ξ - η‖ ^ 2) ^ (-s₁ / 2) : ℝ) : ℂ) * (𝓕 u.toLp : Lp ℂ 2 volume) (ξ - η)) *
      ((((1 + ‖η‖ ^ 2) ^ (-s₂ / 2) : ℝ) : ℂ) * (𝓕 v.toLp : Lp ℂ 2 volume) η)) volume :=
    (Lp.aestronglyMeasurable _).congr (coeFn_mkFourierKernelL2 K hK C hC hbound u v)
  refine ((eLpNorm_mono_eNorm hmeas fun ξ ↦ by
    rw [eNorm_eq_self]; exact eNorm_integral_le_lintegral_eNorm _).trans (hbound u v)).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hC, ofReal_norm, ofReal_norm]

/-- Continuous linear isometry inverse `Lp ℂ 2 →L[ℂ] H^{t}(E)` sending `g` to the element whose
Fourier transform of `toLp` is `g`. -/
def ofFourierL2CLM (t : ℝ) : Lp ℂ 2 (volume : Measure E) →L[ℂ] H^{t}(E) :=
  ((toLpₗᵢ E ℂ t 2).symm.toContinuousLinearEquiv : Lp ℂ 2 volume →L[ℂ] H^{t}(E)) ∘L
    ((Lp.fourierTransformₗᵢ E ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap)

@[simp]
theorem fourier_toLp_ofFourierL2CLM (t : ℝ) (g : Lp ℂ 2 (volume : Measure E)) :
    𝓕 (ofFourierL2CLM t g).toLp = g := by
  rw [ofFourierL2CLM, comp_apply, ContinuousLinearEquiv.coe_coe, ← toLpₗᵢ_apply]
  simp only [LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    LinearIsometryEquiv.apply_symm_apply, ContinuousLinearEquiv.coe_coe]
  exact (Lp.fourierTransformₗᵢ E ℂ).apply_symm_apply g

@[simp]
theorem norm_ofFourierL2CLM_apply (t : ℝ) (g : Lp ℂ 2 (volume : Measure E)) :
    ‖ofFourierL2CLM t g‖ = ‖g‖ := by
  rw [← norm_fourier_toLp_eq, fourier_toLp_ofFourierL2CLM]

/-- Helper: Young `L¹ ⋆ L² → L²` step for `ξ ↦ ∫⁻ η, A (ξ - η) * B η`. -/
theorem eLpNorm_lintegral_sub_mul_le {A B : E → ℝ≥0∞}
    (hA : AEMeasurable A volume) (hB : AEMeasurable B volume) :
    eLpNorm (fun ξ : E ↦ ∫⁻ η : E, A (ξ - η) * B η) 2 volume ≤
      eLpNorm A 1 volume * eLpNorm B 2 volume := by
  have heq : (fun ξ : E ↦ ∫⁻ η : E, A (ξ - η) * B η) = B ⋆ₗ A := by
    funext ξ; rw [lconvolution_def]; exact lintegral_congr fun η ↦ by rw [mul_comm, neg_add_eq_sub]
  rw [heq, lconvolution_comm]
  exact eLpNorm_lconvolution_le le_rfl one_le_two (by rw [inv_one]) hA hB

/-- Helper: Young `L² ⋆ L¹ → L²` step for `ξ ↦ ∫⁻ η, A (ξ - η) * B η`. -/
theorem eLpNorm_lintegral_sub_mul_le' {A B : E → ℝ≥0∞}
    (hA : AEMeasurable A volume) (hB : AEMeasurable B volume) :
    eLpNorm (fun ξ : E ↦ ∫⁻ η : E, A (ξ - η) * B η) 2 volume ≤
      eLpNorm A 2 volume * eLpNorm B 1 volume := by
  have heq : (fun ξ : E ↦ ∫⁻ η : E, A (ξ - η) * B η) = B ⋆ₗ A := by
    funext ξ; rw [lconvolution_def]; exact lintegral_congr fun η ↦ by rw [mul_comm, neg_add_eq_sub]
  rw [heq, mul_comm]
  exact eLpNorm_lconvolution_le le_rfl one_le_two (by rw [inv_one]) hB hA

/-- Cauchy–Schwarz `L¹` bound for `⟨ξ⟩^{a - s} ‖𝓕 u.toLp ξ‖ₑ`. -/
theorem eLpNorm_enorm_rpow_mul_fourier_le {s a : ℝ} (u : H^{s}(E)) :
    eLpNorm (fun ξ : E ↦ ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ ((a - s) / 2)) *
      ‖(𝓕 u.toLp : Lp ℂ 2 (volume : Measure E)) ξ‖ₑ) 1 volume ≤
    eLpNorm (fun ξ : E ↦ (1 + ‖ξ‖ ^ 2) ^ (-(s - a) / 2)) 2 volume * ‖u‖ₑ := by
  have heq : (fun ξ : E ↦ ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ ((a - s) / 2)) *
      ‖(𝓕 u.toLp : Lp ℂ 2 (volume : Measure E)) ξ‖ₑ) =
      fun ξ ↦ ‖(((1 + ‖ξ‖ ^ 2) ^ ((a - s) / 2) : ℝ) : ℂ) *
        (𝓕 u.toLp : Lp ℂ 2 (volume : Measure E)) ξ‖ₑ := by
    funext ξ; rw [eNorm_mul, enorm_ofReal_one_add_sq_rpow]
  rw [heq, eLpNorm_eNorm]
  · exact eLpNorm_one_rpow_mul_fourier_le u
  · exact (Complex.continuous_ofReal.comp
      (Function.hasTemperateGrowth_one_add_norm_sq_rpow E
        ((a - s) / 2)).1.continuous).aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)

/-- `L²` norm of `ξ ↦ ‖𝓕 u.toLp ξ‖ₑ` equals `‖u‖ₑ`. -/
theorem eLpNorm_enorm_fourier (s : ℝ) (u : H^{s}(E)) :
    eLpNorm (fun ξ : E ↦ ‖(𝓕 u.toLp : Lp ℂ 2 (volume : Measure E)) ξ‖ₑ) 2 volume = ‖u‖ₑ := by
  rw [eLpNorm_eNorm, ← Lp.eNorm_def, ← ofReal_norm, norm_fourier_toLp_eq, ofReal_norm]
  exact Lp.aestronglyMeasurable _

/-- **Low-regularity Sobolev multiplication `H^{s}(E) × H^{r}(E) → H^{r}(E)`** whenever
`dim E + 2 * |r| < 2 * s`. -/
def mulOfAbsLtCLM {s r : ℝ} (h : (Module.finrank ℝ E : ℝ) + 2 * |r| < 2 * s) :
    H^{s}(E) →L[ℂ] H^{r}(E) →L[ℂ] H^{r}(E) :=
  have hs : (Module.finrank ℝ E : ℝ) < 2 * (s - |r|) := by linarith
  have hK_ne : eLpNorm (fun ζ : E ↦ (1 + ‖ζ‖ ^ 2) ^ (-(s - |r|) / 2)) 2 volume ≠ ∞ :=
    (TauCeti.memLp_rpow_neg_one_add_norm_sq volume hs).eLpNorm_lt_top.ne
  (ContinuousLinearMap.compL ℂ H^{r}(E) (Lp ℂ 2 (volume : Measure E)) H^{r}(E)
      (ofFourierL2CLM r)) ∘L
    mkFourierKernelL2 (E := E) (s₁ := s) (s₂ := r)
      (fun p ↦ (((1 + ‖p.1‖ ^ 2) ^ (r / 2) : ℝ) : ℂ))
      (Complex.continuous_ofReal.comp ((Function.hasTemperateGrowth_one_add_norm_sq_rpow E
        (r / 2)).1.continuous.comp continuous_fst)).aestronglyMeasurable
      (2 ^ (|r| / 2) * (eLpNorm (fun ζ : E ↦ (1 + ‖ζ‖ ^ 2) ^ (-(s - |r|) / 2)) 2 volume).toReal)
      (by positivity) fun u v ↦ by
        set A : E → ℝ≥0∞ := fun ζ ↦ ENNReal.ofReal ((1 + ‖ζ‖ ^ 2) ^ ((|r| - s) / 2)) *
          ‖(𝓕 u.toLp : Lp ℂ 2 volume) ζ‖ₑ
        set B : E → ℝ≥0∞ := fun η ↦ ‖(𝓕 v.toLp : Lp ℂ 2 volume) η‖ₑ
        have hA_m : AEMeasurable A volume :=
          ((Function.hasTemperateGrowth_one_add_norm_sq_rpow E
            ((|r| - s) / 2)).1.continuous.aemeasurable.ennreal_ofReal).mul
            (Lp.aestronglyMeasurable _).eNorm
        have hB_m : AEMeasurable B volume := (Lp.aestronglyMeasurable _).eNorm
        have hpt : ∀ ξ : E, (∫⁻ η, ‖(((1 + ‖ξ‖ ^ 2) ^ (r / 2) : ℝ) : ℂ) *
            ((((1 + ‖ξ - η‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) * (𝓕 u.toLp : Lp ℂ 2 volume) (ξ - η)) *
            ((((1 + ‖η‖ ^ 2) ^ (-r / 2) : ℝ) : ℂ) * (𝓕 v.toLp : Lp ℂ 2 volume) η)‖ₑ) ≤
            ENNReal.ofReal (2 ^ (|r| / 2)) * ∫⁻ η, A (ξ - η) * B η := fun ξ ↦ by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_mono fun η ↦ ?_
          simp only [eNorm_mul, enorm_ofReal_one_add_sq_rpow, A, B]
          have hP : ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (r / 2)) ≤
              ENNReal.ofReal (2 ^ (|r| / 2)) * ENNReal.ofReal ((1 + ‖ξ - η‖ ^ 2) ^ (|r| / 2)) *
                ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ (r / 2)) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            exact ENNReal.ofReal_le_ofReal (TauCeti.one_add_norm_sq_rpow_le_mul_sub r ξ η)
          have h1 : ENNReal.ofReal ((1 + ‖ξ - η‖ ^ 2) ^ (|r| / 2)) *
              ENNReal.ofReal ((1 + ‖ξ - η‖ ^ 2) ^ (-s / 2)) =
              ENNReal.ofReal ((1 + ‖ξ - η‖ ^ 2) ^ ((|r| - s) / 2)) := by
            rw [rpow_cancel_enorm, ← sub_eq_add_neg]
          have h2 : ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ (r / 2)) *
              ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ (-r / 2)) = 1 := by
            rw [rpow_cancel_enorm]; simp
          calc ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (r / 2)) *
                  (ENNReal.ofReal ((1 + ‖ξ - η‖ ^ 2) ^ (-s / 2)) *
                    ‖(𝓕 u.toLp : Lp ℂ 2 volume) (ξ - η)‖ₑ) *
                  (ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ (-r / 2)) * ‖(𝓕 v.toLp : Lp ℂ 2 volume) η‖ₑ)
              ≤ (ENNReal.ofReal (2 ^ (|r| / 2)) * ENNReal.ofReal ((1 + ‖ξ - η‖ ^ 2) ^ (|r| / 2)) *
                  ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ (r / 2))) *
                  (ENNReal.ofReal ((1 + ‖ξ - η‖ ^ 2) ^ (-s / 2)) *
                    ‖(𝓕 u.toLp : Lp ℂ 2 volume) (ξ - η)‖ₑ) *
                  (ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ (-r / 2)) *
                    ‖(𝓕 v.toLp : Lp ℂ 2 volume) η‖ₑ) := by
                gcongr
            _ = ENNReal.ofReal (2 ^ (|r| / 2)) *
                  ((ENNReal.ofReal ((1 + ‖ξ - η‖ ^ 2) ^ (|r| / 2)) *
                      ENNReal.ofReal ((1 + ‖ξ - η‖ ^ 2) ^ (-s / 2))) *
                    ‖(𝓕 u.toLp : Lp ℂ 2 volume) (ξ - η)‖ₑ *
                  ((ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ (r / 2)) *
                      ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ (-r / 2))) *
                    ‖(𝓕 v.toLp : Lp ℂ 2 volume) η‖ₑ)) := by ring
            _ = _ := by rw [h1, h2, one_mul]
        have hm_lhs : AEStronglyMeasurable (fun ξ : E ↦ ∫⁻ η : E,
            ‖(((1 + ‖ξ‖ ^ 2) ^ (r / 2) : ℝ) : ℂ) *
              ((((1 + ‖ξ - η‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) * (𝓕 u.toLp : Lp ℂ 2 volume) (ξ - η)) *
              ((((1 + ‖η‖ ^ 2) ^ (-r / 2) : ℝ) : ℂ) * (𝓕 v.toLp : Lp ℂ 2 volume) η)‖ₑ) volume :=
          (((Complex.continuous_ofReal.comp ((Function.hasTemperateGrowth_one_add_norm_sq_rpow E
            (r / 2)).1.continuous.comp continuous_fst)).aestronglyMeasurable.mul
            (((Complex.continuous_ofReal.comp (Function.hasTemperateGrowth_one_add_norm_sq_rpow E
              (-s / 2)).1.continuous).aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)
              ).comp_quasiMeasurePreserving (quasiMeasurePreserving_sub volume volume))).mul
            ((Complex.continuous_ofReal.comp (Function.hasTemperateGrowth_one_add_norm_sq_rpow E
              (-r / 2)).1.continuous).aestronglyMeasurable.mul
              (Lp.aestronglyMeasurable _)).comp_snd).eNorm.lintegral_prod_right'
            |>.aestronglyMeasurable
        have hm_rhs : AEStronglyMeasurable (fun ξ : E ↦ ∫⁻ η : E, A (ξ - η) * B η) volume := by
          have : (fun ξ : E ↦ ∫⁻ η : E, A (ξ - η) * B η) = B ⋆ₗ A := by
            funext ξ; rw [lconvolution_def]
            exact lintegral_congr fun η ↦ by rw [mul_comm, neg_add_eq_sub]
          rw [this]; exact (aemeasurable_lconvolution hB_m hA_m).aestronglyMeasurable
        calc eLpNorm _ 2 volume
            ≤ eLpNorm (fun ξ ↦ ENNReal.ofReal (2 ^ (|r| / 2)) * ∫⁻ η, A (ξ - η) * B η) 2 volume :=
              eLpNorm_mono_eNorm hm_lhs fun ξ ↦ by rw [eNorm_eq_self, eNorm_eq_self]; exact hpt ξ
          _ = ENNReal.ofReal (2 ^ (|r| / 2)) *
                eLpNorm (fun ξ ↦ ∫⁻ η, A (ξ - η) * B η) 2 volume :=
              eLpNorm_const_mul_ennreal hm_rhs
          _ ≤ ENNReal.ofReal (2 ^ (|r| / 2)) * (eLpNorm A 1 volume * eLpNorm B 2 volume) := by
              gcongr; exact eLpNorm_lintegral_sub_mul_le hA_m hB_m
          _ ≤ ENNReal.ofReal (2 ^ (|r| / 2)) *
                ((eLpNorm (fun ζ : E ↦ (1 + ‖ζ‖ ^ 2) ^ (-(s - |r|) / 2)) 2 volume * ‖u‖ₑ) *
                  ‖v‖ₑ) := by
              gcongr
              · exact eLpNorm_enorm_rpow_mul_fourier_le u
              · exact (eLpNorm_enorm_fourier r v).le
          _ = _ := by
              rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hK_ne]; ring

/-- Fourier characterization of `mulOfAbsLtCLM`. -/
theorem fourier_toLp_mulOfAbsLtCLM {s r : ℝ} (h : (Module.finrank ℝ E : ℝ) + 2 * |r| < 2 * s)
    (u : H^{s}(E)) (v : H^{r}(E)) :
    (𝓕 (mulOfAbsLtCLM h u v).toLp : Lp ℂ 2 (volume : Measure E)) =ᵐ[volume]
      fun ξ : E ↦ ∫ η : E, (((1 + ‖ξ‖ ^ 2) ^ (r / 2) : ℝ) : ℂ) *
        ((((1 + ‖ξ - η‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) * (𝓕 u.toLp : Lp ℂ 2 volume) (ξ - η)) *
        ((((1 + ‖η‖ ^ 2) ^ (-r / 2) : ℝ) : ℂ) * (𝓕 v.toLp : Lp ℂ 2 volume) η) := by
  change (𝓕 (ofFourierL2CLM r _).toLp : Lp ℂ 2 (volume : Measure E)) =ᵐ[volume] _
  rw [fourier_toLp_ofFourierL2CLM]; exact coeFn_mkFourierKernelL2 _ _ _ _ _ u v

/-- Compatibility of `mulOfAbsLtCLM` with `mulCLM` when both arguments lie in `H^{s}(E)`. -/
theorem mulOfAbsLtCLM_inclusion {s r : ℝ} (h : (Module.finrank ℝ E : ℝ) + 2 * |r| < 2 * s)
    (hrs : r ≤ s) (u v : H^{s}(E)) :
    mulOfAbsLtCLM h u (inclusion hrs v) =
      inclusion hrs (mulCLM (by linarith [abs_nonneg r]) u v) := by
  have hs : (Module.finrank ℝ E : ℝ) < 2 * s := by linarith [abs_nonneg r]
  obtain ⟨f, hf, hf_rel⟩ := exists_fourier_toL1 hs u
  obtain ⟨g, hg, hg_rel⟩ := exists_fourier_toL1 hs v
  obtain ⟨w, hw, hw_rel⟩ := exists_fourier_toL1 hs (mulCLM hs u v)
  have hconv := fourier_mulCLM_eq_convolution hs hf hg
  have hw_eq : w = ((L1.integrable_coeFn f).integrable_convolution (ContinuousLinearMap.mul ℂ ℂ)
      (L1.integrable_coeFn g)).toL1 _ :=
    LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ)
      (μ := (volume : Measure E)) (p := 1)) (by simpa using hw.symm.trans hconv)
  refine injective_toLp E ℂ r 2 ((Lp.fourierTransformₗᵢ E ℂ).injective (Lp.ext ?_))
  have hF_ae : (fun ζ : E ↦ (((1 + ‖ζ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) *
      (𝓕 u.toLp : Lp ℂ 2 (volume : Measure E)) ζ) =ᵐ[volume] (f : E → ℂ) := by
    filter_upwards [hf_rel] with ζ hζ
    rw [hζ, ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add (by positivity),
      show -s / 2 + s / 2 = 0 by ring, Real.rpow_zero, Complex.ofReal_one, one_mul]
  have hG_ae : (fun η : E ↦ (((1 + ‖η‖ ^ 2) ^ (-r / 2) : ℝ) : ℂ) *
      (𝓕 (inclusion hrs v).toLp : Lp ℂ 2 (volume : Measure E)) η) =ᵐ[volume] (g : E → ℂ) := by
    filter_upwards [fourier_toLp_inclusion hrs v, hg_rel] with η h₁ h₂
    rw [h₁, smul_eq_mul, h₂, ← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity),
      show -r / 2 + (r - s) / 2 + s / 2 = 0 by ring, Real.rpow_zero, Complex.ofReal_one, one_mul]
  filter_upwards [fourier_toLp_mulOfAbsLtCLM h u (inclusion hrs v),
    fourier_toLp_inclusion hrs (mulCLM hs u v), hw_rel,
    hw_eq ▸ ((L1.integrable_coeFn f).integrable_convolution (ContinuousLinearMap.mul ℂ ℂ)
      (L1.integrable_coeFn g)).coeFn_toL1] with ξ h₁ h₂ h₃ h₄
  change (𝓕 (mulOfAbsLtCLM h u (inclusion hrs v)).toLp : Lp ℂ 2 volume) ξ =
    (𝓕 (inclusion hrs (mulCLM hs u v)).toLp : Lp ℂ 2 volume) ξ
  rw [h₁, h₂, smul_eq_mul, h₃, h₄, ← mul_assoc, ← Complex.ofReal_mul,
    ← Real.rpow_add (by positivity), show (r - s) / 2 + s / 2 = r / 2 by ring,
    convolution_def, ← integral_const_mul]
  rw [← integral_sub_left_eq_self (fun η : E ↦
      (((1 + ‖ξ‖ ^ 2) ^ (r / 2) : ℝ) : ℂ) * (ContinuousLinearMap.mul ℂ ℂ (f η) (g (ξ - η))))
    volume ξ]
  refine integral_congr_ae ?_
  have hF_sh := (Measure.measurePreserving_sub_left (volume : Measure E) ξ
    ).quasiMeasurePreserving.ae hF_ae
  filter_upwards [hF_sh, hG_ae] with η hη₁ hη₂
  rw [hη₁, hη₂, mul_apply', sub_sub_cancel, mul_assoc]

/-- **1D low-regularity multiplication `H^{s}(ℝ) × H^{s - 2}(ℝ) → H^{s - 2}(ℝ)`** for `s > 3/2`. -/
def mulLowCLM {s : ℝ} (hs : 3 < 2 * s) : H^{s}(ℝ) →L[ℂ] H^{s - 2}(ℝ) →L[ℂ] H^{s - 2}(ℝ) :=
  mulOfAbsLtCLM (E := ℝ) (s := s) (r := s - 2) <| by
    rw [Module.finrank_self, Nat.cast_one]
    rcases le_or_gt 0 (s - 2) with h | h <;> [rw [abs_of_nonneg h]; rw [abs_of_neg h]] <;> linarith

theorem mulLowCLM_inclusion {s : ℝ} (hs : 3 < 2 * s) (u v : H^{s}(ℝ)) :
    mulLowCLM hs u (inclusion (by linarith) v) =
      inclusion (by linarith) (mulCLM (by rw [Module.finrank_self, Nat.cast_one]; linarith) u v) :=
  mulOfAbsLtCLM_inclusion _ (by linarith) u v

end WeightedBilinear

section Commutators1D

/-- Pointwise opposite-sign indicator `K_+(ξ, η) = 1_{ξ > 0} - 1_{η > 0}`. -/
def oppSign (ξ η : ℝ) : ℂ :=
  (if 0 < ξ then (1 : ℂ) else 0) - (if 0 < η then (1 : ℂ) else 0)

private theorem oppSign_aestronglyMeasurable :
    AEStronglyMeasurable (fun p : ℝ × ℝ ↦ oppSign p.1 p.2) (volume.prod volume) := by
  have h1 : Measurable (fun x : ℝ ↦ if 0 < x then (1 : ℂ) else 0) :=
    Measurable.ite (measurableSet_lt measurable_const measurable_id)
      measurable_const measurable_const
  exact ((h1.comp measurable_fst).sub (h1.comp measurable_snd)).aestronglyMeasurable

private theorem oppSign_bound_left {σ : ℝ} (hσ : 0 ≤ σ) (ξ η : ℝ) :
    ‖oppSign ξ η‖ * (1 + ξ ^ 2) ^ (σ / 2) ≤ (1 + (ξ - η) ^ 2) ^ (σ / 2) := by
  by_cases hξ : 0 < ξ <;> by_cases hη : 0 < η
  · rw [oppSign, ite_eq_left hξ, ite_eq_left hη, sub_self, norm_zero, zero_mul]; positivity
  · simp only [oppSign, ite_eq_left hξ, ite_eq_right hη, sub_zero, norm_one, one_mul]
    exact Real.rpow_le_rpow (by positivity) (by nlinarith) (by linarith)
  · simp only [oppSign, ite_eq_right hξ, ite_eq_left hη, zero_sub, norm_neg, norm_one, one_mul]
    exact Real.rpow_le_rpow (by positivity) (by nlinarith) (by linarith)
  · rw [oppSign, ite_eq_right hξ, ite_eq_right hη, sub_self, norm_zero, zero_mul]; positivity

private theorem oppSign_bound_right (ξ η : ℝ) :
    ‖oppSign ξ η‖ * |η| ≤ |ξ - η| := by
  by_cases hξ : 0 < ξ <;> by_cases hη : 0 < η
  · rw [oppSign, ite_eq_left hξ, ite_eq_left hη, sub_self, norm_zero, zero_mul]; exact abs_nonneg _
  · simp only [oppSign, ite_eq_left hξ, ite_eq_right hη, sub_zero, norm_one, one_mul]
    rw [abs_of_nonpos (not_lt.1 hη), abs_of_pos (by linarith)]; linarith
  · simp only [oppSign, ite_eq_right hξ, ite_eq_left hη, zero_sub, norm_neg, norm_one, one_mul]
    rw [abs_of_pos hη, abs_of_neg (by linarith)]; linarith
  · rw [oppSign, ite_eq_right hξ, ite_eq_right hη, sub_self, norm_zero, zero_mul]
    exact abs_nonneg _

/-- **One-sided Hardy commutator `[P_+, f] g`** as a bounded bilinear operator
`H^{σ}(ℝ) →L[ℂ] H^{r}(ℝ) →L[ℂ] H^{σ}(ℝ)` for `σ ≥ 0` and `r > 1/2`. -/
def hardyPosCommCLM {σ r : ℝ} (hσ : 0 ≤ σ) (hr : 1 < 2 * r) :
    H^{σ}(ℝ) →L[ℂ] H^{r}(ℝ) →L[ℂ] H^{σ}(ℝ) :=
  have hK_ne : eLpNorm (fun η : ℝ ↦ (1 + ‖η‖ ^ 2) ^ (-r / 2)) 2 volume ≠ ∞ :=
    (TauCeti.memLp_rpow_neg_one_add_norm_sq (V := ℝ) volume
      (by rw [Module.finrank_self, Nat.cast_one]; exact hr)).eLpNorm_lt_top.ne
  (ContinuousLinearMap.compL ℂ H^{r}(ℝ) (Lp ℂ 2 (volume : Measure ℝ)) H^{σ}(ℝ)
      (ofFourierL2CLM σ)) ∘L
    mkFourierKernelL2 (E := ℝ) (s₁ := σ) (s₂ := r)
      (fun p ↦ (((1 + ‖p.1‖ ^ 2) ^ (σ / 2) : ℝ) : ℂ) * oppSign p.1 p.2)
      ((Complex.continuous_ofReal.comp ((Function.hasTemperateGrowth_one_add_norm_sq_rpow ℝ
        (σ / 2)).1.continuous.comp continuous_fst)).aestronglyMeasurable.mul
        oppSign_aestronglyMeasurable)
      (eLpNorm (fun η : ℝ ↦ (1 + ‖η‖ ^ 2) ^ (-r / 2)) 2 volume).toReal ENNReal.toReal_nonneg
      fun f g ↦ by
        set A : ℝ → ℝ≥0∞ := fun ζ ↦ ‖(𝓕 f.toLp : Lp ℂ 2 volume) ζ‖ₑ
        set B : ℝ → ℝ≥0∞ := fun η ↦ ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ (-r / 2)) *
          ‖(𝓕 g.toLp : Lp ℂ 2 volume) η‖ₑ
        have hA_m : AEMeasurable A volume := (Lp.aestronglyMeasurable _).eNorm
        have hB_m : AEMeasurable B volume :=
          ((Function.hasTemperateGrowth_one_add_norm_sq_rpow ℝ
            (-r / 2)).1.continuous.aemeasurable.ennreal_ofReal).mul
            (Lp.aestronglyMeasurable _).eNorm
        have hm_lhs : AEStronglyMeasurable (fun ξ : ℝ ↦ ∫⁻ η : ℝ,
            ‖((((1 + ‖ξ‖ ^ 2) ^ (σ / 2) : ℝ) : ℂ) * oppSign ξ η) *
              ((((1 + ‖ξ - η‖ ^ 2) ^ (-σ / 2) : ℝ) : ℂ) * (𝓕 f.toLp : Lp ℂ 2 volume) (ξ - η)) *
              ((((1 + ‖η‖ ^ 2) ^ (-r / 2) : ℝ) : ℂ) *
                (𝓕 g.toLp : Lp ℂ 2 volume) η)‖ₑ) volume :=
          ((((Complex.continuous_ofReal.comp ((Function.hasTemperateGrowth_one_add_norm_sq_rpow ℝ
            (σ / 2)).1.continuous.comp continuous_fst)).aestronglyMeasurable.mul
            oppSign_aestronglyMeasurable).mul
            (((Complex.continuous_ofReal.comp (Function.hasTemperateGrowth_one_add_norm_sq_rpow ℝ
              (-σ / 2)).1.continuous).aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)
              ).comp_quasiMeasurePreserving (quasiMeasurePreserving_sub volume volume))).mul
            ((Complex.continuous_ofReal.comp (Function.hasTemperateGrowth_one_add_norm_sq_rpow ℝ
              (-r / 2)).1.continuous).aestronglyMeasurable.mul
              (Lp.aestronglyMeasurable _)).comp_snd).eNorm.lintegral_prod_right'
            |>.aestronglyMeasurable
        have hpt : ∀ ξ : ℝ, (∫⁻ η : ℝ,
            ‖((((1 + ‖ξ‖ ^ 2) ^ (σ / 2) : ℝ) : ℂ) * oppSign ξ η) *
              ((((1 + ‖ξ - η‖ ^ 2) ^ (-σ / 2) : ℝ) : ℂ) * (𝓕 f.toLp : Lp ℂ 2 volume) (ξ - η)) *
              ((((1 + ‖η‖ ^ 2) ^ (-r / 2) : ℝ) : ℂ) * (𝓕 g.toLp : Lp ℂ 2 volume) η)‖ₑ) ≤
            ∫⁻ η : ℝ, A (ξ - η) * B η := fun ξ ↦ lintegral_mono fun η ↦ by
          simp only [eNorm_mul, enorm_ofReal_one_add_sq_rpow, A, B]
          have h1 : ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (σ / 2)) * ‖oppSign ξ η‖ₑ ≤
              ENNReal.ofReal ((1 + ‖ξ - η‖ ^ 2) ^ (σ / 2)) := by
            rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity), mul_comm]
            simpa [Real.norm_eq_abs, sq_abs] using
              ENNReal.ofReal_le_ofReal (oppSign_bound_left hσ ξ η)
          have h2 : ENNReal.ofReal ((1 + ‖ξ - η‖ ^ 2) ^ (σ / 2)) *
              ENNReal.ofReal ((1 + ‖ξ - η‖ ^ 2) ^ (-σ / 2)) = 1 := by
            rw [rpow_cancel_enorm]; simp
          calc ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (σ / 2)) * ‖oppSign ξ η‖ₑ *
                  (ENNReal.ofReal ((1 + ‖ξ - η‖ ^ 2) ^ (-σ / 2)) *
                    ‖(𝓕 f.toLp : Lp ℂ 2 volume) (ξ - η)‖ₑ) *
                  (ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ (-r / 2)) *
                    ‖(𝓕 g.toLp : Lp ℂ 2 volume) η‖ₑ)
              ≤ ENNReal.ofReal ((1 + ‖ξ - η‖ ^ 2) ^ (σ / 2)) *
                  (ENNReal.ofReal ((1 + ‖ξ - η‖ ^ 2) ^ (-σ / 2)) *
                    ‖(𝓕 f.toLp : Lp ℂ 2 volume) (ξ - η)‖ₑ) *
                  (ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ (-r / 2)) *
                    ‖(𝓕 g.toLp : Lp ℂ 2 volume) η‖ₑ) := by
                gcongr
            _ = (ENNReal.ofReal ((1 + ‖ξ - η‖ ^ 2) ^ (σ / 2)) *
                  ENNReal.ofReal ((1 + ‖ξ - η‖ ^ 2) ^ (-σ / 2))) *
                  (‖(𝓕 f.toLp : Lp ℂ 2 volume) (ξ - η)‖ₑ *
                  (ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ (-r / 2)) *
                    ‖(𝓕 g.toLp : Lp ℂ 2 volume) η‖ₑ)) := by
                ring
            _ = _ := by rw [h2, one_mul]
        have hB_bd : eLpNorm B 1 volume ≤
            eLpNorm (fun η : ℝ ↦ (1 + ‖η‖ ^ 2) ^ (-r / 2)) 2 volume * ‖g‖ₑ := by
          have h0 := eLpNorm_enorm_rpow_mul_fourier_le (E := ℝ) (s := r) (a := 0) g
          simpa only [zero_sub, sub_zero] using h0
        calc eLpNorm _ 2 volume
            ≤ eLpNorm (fun ξ ↦ ∫⁻ η, A (ξ - η) * B η) 2 volume :=
              eLpNorm_mono_eNorm hm_lhs fun ξ ↦ by rw [eNorm_eq_self, eNorm_eq_self]; exact hpt ξ
          _ ≤ eLpNorm A 2 volume * eLpNorm B 1 volume := eLpNorm_lintegral_sub_mul_le' hA_m hB_m
          _ ≤ ‖f‖ₑ * (eLpNorm (fun η : ℝ ↦ (1 + ‖η‖ ^ 2) ^ (-r / 2)) 2 volume * ‖g‖ₑ) := by
              gcongr; exact (eLpNorm_enorm_fourier σ f).le
          _ = _ := by rw [ENNReal.ofReal_toReal hK_ne]; ring

/-- **Negative-frequency Hardy commutator `[P_-, f] g = -[P_+, f] g`**. -/
def hardyNegCommCLM {σ r : ℝ} (hσ : 0 ≤ σ) (hr : 1 < 2 * r) :
    H^{σ}(ℝ) →L[ℂ] H^{r}(ℝ) →L[ℂ] H^{σ}(ℝ) :=
  -hardyPosCommCLM hσ hr

theorem hardyNegCommCLM_def {σ r : ℝ} (hσ : 0 ≤ σ) (hr : 1 < 2 * r) :
    hardyNegCommCLM hσ hr = -hardyPosCommCLM hσ hr := by rfl

/-- Uniform-in-`σ` operator norm bound for `hardyPosCommCLM`. -/
theorem norm_hardyPosCommCLM_apply_le {σ r : ℝ} (hσ : 0 ≤ σ) (hr : 1 < 2 * r)
    (f : H^{σ}(ℝ)) (g : H^{r}(ℝ)) :
    ‖hardyPosCommCLM hσ hr f g‖ ≤
      (eLpNorm (fun η : ℝ ↦ (1 + ‖η‖ ^ 2) ^ (-r / 2)) 2 volume).toReal * ‖f‖ * ‖g‖ := by
  dsimp only [hardyPosCommCLM, comp_apply, compL_apply]
  rw [norm_ofFourierL2CLM_apply]
  exact norm_mkFourierKernelL2_apply_le _ _ _ _ _ f g

theorem fourier_toLp_hardyPosCommCLM {σ r : ℝ} (hσ : 0 ≤ σ) (hr : 1 < 2 * r)
    (f : H^{σ}(ℝ)) (g : H^{r}(ℝ)) :
    (𝓕 (hardyPosCommCLM hσ hr f g).toLp : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume] fun ξ : ℝ ↦
      ∫ η : ℝ, ((((1 + ‖ξ‖ ^ 2) ^ (σ / 2) : ℝ) : ℂ) * oppSign ξ η) *
        ((((1 + ‖ξ - η‖ ^ 2) ^ (-σ / 2) : ℝ) : ℂ) * (𝓕 f.toLp : Lp ℂ 2 volume) (ξ - η)) *
        ((((1 + ‖η‖ ^ 2) ^ (-r / 2) : ℝ) : ℂ) * (𝓕 g.toLp : Lp ℂ 2 volume) η) := by
  dsimp only [hardyPosCommCLM, comp_apply, compL_apply]
  rw [fourier_toLp_ofFourierL2CLM]; exact coeFn_mkFourierKernelL2 _ _ _ _ _ f g

/-- **Algebraic identification of `hardyPosCommCLM`** with `[P_+, f] g = P_+(f g) - f (P_+ g)`
for `f, g ∈ H^{s}(ℝ)` (`s > 1/2`). -/
theorem hardyPosCommCLM_eq_sub {s : ℝ} (hs : 1 < 2 * s) (f g : H^{s}(ℝ)) :
    hardyPosCommCLM (by linarith : (0 : ℝ) ≤ s) hs f g =
      hardyPosCLM s (mulCLM (by rw [Module.finrank_self, Nat.cast_one]; exact hs) f g) -
        mulCLM (by rw [Module.finrank_self, Nat.cast_one]; exact hs) f (hardyPosCLM s g) := by
  have hs' : (Module.finrank ℝ ℝ : ℝ) < 2 * s := by rw [Module.finrank_self, Nat.cast_one]; exact hs
  obtain ⟨f₁, hf₁, hf_rel⟩ := exists_fourier_toL1 hs' f
  obtain ⟨g₁, hg₁, hg_rel⟩ := exists_fourier_toL1 hs' g
  obtain ⟨gP, hgP, hgP_rel⟩ := exists_fourier_toL1 hs' (hardyPosCLM s g)
  obtain ⟨w₁, hw₁, hw₁_rel⟩ := exists_fourier_toL1 hs' (mulCLM hs' f g)
  obtain ⟨w₂, hw₂, hw₂_rel⟩ := exists_fourier_toL1 hs' (mulCLM hs' f (hardyPosCLM s g))
  have hconv₁ := fourier_mulCLM_eq_convolution hs' hf₁ hg₁
  have hconv₂ := fourier_mulCLM_eq_convolution hs' hf₁ hgP
  have hw₁_eq : w₁ = ((L1.integrable_coeFn f₁).integrable_convolution (mul ℂ ℂ)
      (L1.integrable_coeFn g₁)).toL1 _ :=
    LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot
      (F := ℂ) (μ := volume) (p := 1))
      (by simpa using hw₁.symm.trans hconv₁)
  have hw₂_eq : w₂ = ((L1.integrable_coeFn f₁).integrable_convolution (mul ℂ ℂ)
      (L1.integrable_coeFn gP)).toL1 _ :=
    LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot
      (F := ℂ) (μ := volume) (p := 1))
      (by simpa using hw₂.symm.trans hconv₂)
  have hF_ae : (fun ζ : ℝ ↦ (((1 + ‖ζ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) *
      (𝓕 f.toLp : Lp ℂ 2 volume) ζ) =ᵐ[volume] (f₁ : ℝ → ℂ) := by
    filter_upwards [hf_rel] with ζ hζ
    rw [hζ, ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add (by positivity),
      show -s / 2 + s / 2 = 0 by ring, Real.rpow_zero, Complex.ofReal_one, one_mul]
  have hG_ae : (fun η : ℝ ↦ (((1 + ‖η‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) *
      (𝓕 g.toLp : Lp ℂ 2 volume) η) =ᵐ[volume] (g₁ : ℝ → ℂ) := by
    filter_upwards [hg_rel] with η hη
    rw [hη, ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add (by positivity),
      show -s / 2 + s / 2 = 0 by ring, Real.rpow_zero, Complex.ofReal_one, one_mul]
  have hgP_ae : (gP : ℝ → ℂ) =ᵐ[volume] fun η ↦ (if 0 < η then (1 : ℂ) else 0) * g₁ η := by
    filter_upwards [fourier_toLp_hardyPosCLM s g, hg_rel, hgP_rel] with η hP h₁ h₂
    rw [h₂, h₁] at hP
    have hpos : (((1 + ‖η‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : (0 : ℝ) < (1 + ‖η‖ ^ 2) ^ (s / 2)).ne'
    apply mul_left_cancel₀ hpos; rw [hP]; split_ifs <;> ring
  refine injective_toLp ℝ ℂ s 2 ((Lp.fourierTransformₗᵢ ℝ ℂ).injective (Lp.ext ?_))
  have hconv_ex₁ :=
    (L1.integrable_coeFn f₁).ae_convolution_exists (mul ℂ ℂ) (L1.integrable_coeFn g₁)
  have hconv_ex₂ :=
    (L1.integrable_coeFn f₁).ae_convolution_exists (mul ℂ ℂ) (L1.integrable_coeFn gP)
  have hF_sub : 𝓕 (hardyPosCLM s (mulCLM hs' f g) - mulCLM hs' f (hardyPosCLM s g)).toLp =
      𝓕 (hardyPosCLM s (mulCLM hs' f g)).toLp - 𝓕 (mulCLM hs' f (hardyPosCLM s g)).toLp := by
    rw [toLp_sub, sub_eq_add_neg, FourierTransform.fourier_add, FourierTransform.fourier_neg,
      ← sub_eq_add_neg]
  filter_upwards [fourier_toLp_hardyPosCommCLM (by linarith) hs f g,
    Lp.coeFn_sub (𝓕 (hardyPosCLM s (mulCLM hs' f g)).toLp)
      (𝓕 (mulCLM hs' f (hardyPosCLM s g)).toLp),
    fourier_toLp_hardyPosCLM s (mulCLM hs' f g), hw₁_rel, hw₂_rel,
    hw₁_eq ▸ ((L1.integrable_coeFn f₁).integrable_convolution (mul ℂ ℂ)
      (L1.integrable_coeFn g₁)).coeFn_toL1,
    hw₂_eq ▸ ((L1.integrable_coeFn f₁).integrable_convolution (mul ℂ ℂ)
      (L1.integrable_coeFn gP)).coeFn_toL1, hconv_ex₁, hconv_ex₂] with
      ξ hc hsub hP hw1 hw2 hwc1 hwc2 hex1 hex2
  change (𝓕 (hardyPosCommCLM (by linarith) hs f g).toLp : Lp ℂ 2 volume) ξ =
    (𝓕 (hardyPosCLM s (mulCLM hs' f g) - mulCLM hs' f (hardyPosCLM s g)).toLp : Lp ℂ 2 volume) ξ
  rw [hF_sub, hsub, Pi.sub_apply, hc, hP, hw1, hw2, hwc1, hwc2]
  have hint1 : Integrable (fun η : ℝ ↦
      ((((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) * (if 0 < ξ then (1 : ℂ) else 0)) *
        (f₁ (ξ - η) * g₁ η)) := by
    have h := (hex1.const_mul ((((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) *
      (if 0 < ξ then (1 : ℂ) else 0))).comp_sub_left ξ
    exact h.congr (.of_forall fun η ↦ by simp [mul_apply'])
  have hint2 : Integrable (fun η : ℝ ↦
      (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) * (f₁ (ξ - η) * gP η)) := by
    have h := (hex2.const_mul (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)).comp_sub_left ξ
    exact h.congr (.of_forall fun η ↦ by simp [mul_apply'])
  have hconv_sub1 : ((f₁ : ℝ → ℂ) ⋆[mul ℂ ℂ] (g₁ : ℝ → ℂ)) ξ =
      ∫ η : ℝ, f₁ (ξ - η) * g₁ η := by
    rw [convolution_def, ← integral_sub_left_eq_self (fun η ↦ mul ℂ ℂ (f₁ η) (g₁ (ξ - η))) volume ξ]
    simp [mul_apply']
  have hconv_sub2 : ((f₁ : ℝ → ℂ) ⋆[mul ℂ ℂ] (gP : ℝ → ℂ)) ξ =
      ∫ η : ℝ, f₁ (ξ - η) * gP η := by
    rw [convolution_def, ← integral_sub_left_eq_self (fun η ↦ mul ℂ ℂ (f₁ η) (gP (ξ - η))) volume ξ]
    simp [mul_apply']
  have hrhs : (if 0 < ξ then (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) *
        ((f₁ : ℝ → ℂ) ⋆[mul ℂ ℂ] (g₁ : ℝ → ℂ)) ξ else 0) -
      (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) * ((f₁ : ℝ → ℂ) ⋆[mul ℂ ℂ] (gP : ℝ → ℂ)) ξ =
      ∫ η : ℝ, ((((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) * (if 0 < ξ then (1 : ℂ) else 0)) *
          (f₁ (ξ - η) * g₁ η) -
        (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) * (f₁ (ξ - η) * gP η) := by
    rw [integral_sub hint1 hint2, integral_const_mul, integral_const_mul, hconv_sub1, hconv_sub2]
    split_ifs <;> ring
  rw [hrhs]; refine integral_congr_ae ?_
  have hF_sh := (Measure.measurePreserving_sub_left (volume : Measure ℝ) ξ
    ).quasiMeasurePreserving.ae hF_ae
  filter_upwards [hF_sh, hG_ae, hgP_ae] with η hη₁ hη₂ hη₃
  rw [hη₁, hη₂, hη₃, oppSign]; ring

/-- Algebraic identification of `hardyNegCommCLM` with `[P_-, f] g = P_-(f g) - f (P_- g)`. -/
theorem hardyNegCommCLM_eq_sub {s : ℝ} (hs : 1 < 2 * s) (f g : H^{s}(ℝ)) :
    hardyNegCommCLM (by linarith : (0 : ℝ) ≤ s) hs f g =
      hardyNegCLM s (mulCLM (by rw [Module.finrank_self, Nat.cast_one]; exact hs) f g) -
        mulCLM (by rw [Module.finrank_self, Nat.cast_one]; exact hs) f (hardyNegCLM s g) := by
  have hs' : (Module.finrank ℝ ℝ : ℝ) < 2 * s := by rw [Module.finrank_self, Nat.cast_one]; exact hs
  rw [hardyNegCommCLM_def, neg_apply, neg_apply, hardyPosCommCLM_eq_sub hs f g]
  have h1 := congrArg (fun T ↦ T (mulCLM hs' f g)) (hardyPosCLM_add_hardyNegCLM s)
  have h2 := congrArg (fun T ↦ mulCLM hs' f (T g)) (hardyPosCLM_add_hardyNegCLM s)
  simp only [add_apply, id_apply, map_add] at h1 h2
  have h3 : hardyNegCLM s (mulCLM hs' f g) = mulCLM hs' f g - hardyPosCLM s (mulCLM hs' f g) :=
    eq_sub_of_add_eq' h1
  have h4 : mulCLM hs' f (hardyNegCLM s g) = mulCLM hs' f g - mulCLM hs' f (hardyPosCLM s g) :=
    eq_sub_of_add_eq' h2
  rw [h3, h4]; abel

/-- **No-derivative-loss Hardy commutator bound (`s > 3/2`)**:
`‖[P_+, f] (∂_x h)‖_{H^s} ≤ C_s ‖f‖_{H^s} ‖h‖_{H^s}`. -/
theorem norm_hardyPosCommCLM_derivCLM_le {s : ℝ} (hs : 3 < 2 * s) (f h : H^{s}(ℝ)) :
    ‖hardyPosCommCLM (by linarith : (0 : ℝ) ≤ s) (by linarith : 1 < 2 * (s - 1)) f (derivCLM s h)‖ ≤
      (2 * Real.pi * (eLpNorm (fun η : ℝ ↦ (1 + ‖η‖ ^ 2) ^ (-(s - 1) / 2)) 2 volume).toReal) *
        ‖f‖ * ‖h‖ := by
  have h1 := norm_hardyPosCommCLM_apply_le (by linarith) (by linarith : 1 < 2 * (s - 1)) f
    (derivCLM s h)
  have h2 := norm_derivCLM_apply_le s h
  have h3 : 0 ≤ (eLpNorm (fun η : ℝ ↦ (1 + ‖η‖ ^ 2) ^ (-(s - 1) / 2)) 2 volume).toReal * ‖f‖ :=
    mul_nonneg ENNReal.toReal_nonneg (norm_nonneg f)
  calc _ ≤ _ := h1
    _ ≤ (eLpNorm (fun η : ℝ ↦ (1 + ‖η‖ ^ 2) ^ (-(s - 1) / 2)) 2 volume).toReal * ‖f‖ *
          (2 * Real.pi * ‖h‖) := mul_le_mul_of_nonneg_left h2 h3
    _ = _ := by ring

/-- **Opposite-sign `L²` Hardy commutator `[P_+, a] (∂_x w)`** as a bounded bilinear operator
`H^{s}(ℝ) →L[ℂ] H^{0}(ℝ) →L[ℂ] H^{0}(ℝ)` for `s > 3/2`. -/
def hardyPosDerivCommL2CLM {s : ℝ} (hs : 3 < 2 * s) :
    H^{s}(ℝ) →L[ℂ] H^{0}(ℝ) →L[ℂ] H^{0}(ℝ) :=
  have hs1 : (Module.finrank ℝ ℝ : ℝ) < 2 * (s - 1) := by
    rw [Module.finrank_self, Nat.cast_one]; linarith
  have hK_ne : eLpNorm (fun ζ : ℝ ↦ (1 + ‖ζ‖ ^ 2) ^ (-(s - 1) / 2)) 2 volume ≠ ∞ :=
    (TauCeti.memLp_rpow_neg_one_add_norm_sq (V := ℝ) volume hs1).eLpNorm_lt_top.ne
  (ContinuousLinearMap.compL ℂ H^{0}(ℝ) (Lp ℂ 2 (volume : Measure ℝ)) H^{0}(ℝ)
      (ofFourierL2CLM 0)) ∘L
    mkFourierKernelL2 (E := ℝ) (s₁ := s) (s₂ := 0)
      (fun p ↦ oppSign p.1 p.2 * (2 * Real.pi * Complex.I * (p.2 : ℂ)))
      (oppSign_aestronglyMeasurable.mul ((continuous_const.mul
        (Complex.continuous_ofReal.comp continuous_snd)).aestronglyMeasurable))
      (2 * Real.pi * (eLpNorm (fun ζ : ℝ ↦ (1 + ‖ζ‖ ^ 2) ^ (-(s - 1) / 2)) 2 volume).toReal)
      (by positivity) fun a w ↦ by
        set A : ℝ → ℝ≥0∞ := fun ζ ↦ ENNReal.ofReal ((1 + ‖ζ‖ ^ 2) ^ ((1 - s) / 2)) *
          ‖(𝓕 a.toLp : Lp ℂ 2 volume) ζ‖ₑ
        set B : ℝ → ℝ≥0∞ := fun η ↦ ‖(𝓕 w.toLp : Lp ℂ 2 volume) η‖ₑ
        have hA_m : AEMeasurable A volume :=
          ((Function.hasTemperateGrowth_one_add_norm_sq_rpow ℝ
            ((1 - s) / 2)).1.continuous.aemeasurable.ennreal_ofReal).mul
            (Lp.aestronglyMeasurable _).eNorm
        have hB_m : AEMeasurable B volume := (Lp.aestronglyMeasurable _).eNorm
        have hpt : ∀ ξ : ℝ, (∫⁻ η : ℝ,
            ‖(oppSign ξ η * (2 * Real.pi * Complex.I * (η : ℂ))) *
              ((((1 + ‖ξ - η‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) * (𝓕 a.toLp : Lp ℂ 2 volume) (ξ - η)) *
              ((((1 + ‖η‖ ^ 2) ^ (-(0 : ℝ) / 2) : ℝ) : ℂ) * (𝓕 w.toLp : Lp ℂ 2 volume) η)‖ₑ) ≤
            ENNReal.ofReal (2 * Real.pi) * ∫⁻ η : ℝ, A (ξ - η) * B η := fun ξ ↦ by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_mono fun η ↦ ?_
          simp only [neg_zero, zero_div, Real.rpow_zero, Complex.ofReal_one, one_mul, eNorm_mul,
            enorm_ofReal_one_add_sq_rpow, A, B]
          have h2pi : ‖(2 : ℂ)‖ₑ * ‖(Real.pi : ℂ)‖ₑ * ‖Complex.I‖ₑ =
              ENNReal.ofReal (2 * Real.pi) := by
            rw [← eNorm_mul, ← eNorm_mul, ← ofReal_norm, norm_mul, norm_mul, Complex.norm_ofNat,
              Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
          have h_opp : ‖oppSign ξ η‖ₑ * ‖(η : ℂ)‖ₑ ≤
              ENNReal.ofReal ((1 + ‖ξ - η‖ ^ 2) ^ ((1 : ℝ) / 2)) := by
            rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
              ← ENNReal.ofReal_mul (norm_nonneg _)]
            refine ENNReal.ofReal_le_ofReal ((oppSign_bound_right ξ η).trans ?_)
            rw [← Real.sqrt_eq_rpow]
            exact Real.le_sqrt_of_sq_le (by rw [Real.norm_eq_abs, sq_abs]; linarith)
          have h_comb : ENNReal.ofReal ((1 + ‖ξ - η‖ ^ 2) ^ ((1 : ℝ) / 2)) *
              ENNReal.ofReal ((1 + ‖ξ - η‖ ^ 2) ^ (-s / 2)) =
              ENNReal.ofReal ((1 + ‖ξ - η‖ ^ 2) ^ ((1 - s) / 2)) := by
            rw [rpow_cancel_enorm, ← sub_eq_add_neg]
          calc ‖oppSign ξ η‖ₑ * (‖(2 : ℂ)‖ₑ * ‖(Real.pi : ℂ)‖ₑ * ‖Complex.I‖ₑ * ‖(η : ℂ)‖ₑ) *
                  (ENNReal.ofReal ((1 + ‖ξ - η‖ ^ 2) ^ (-s / 2)) *
                    ‖(𝓕 a.toLp : Lp ℂ 2 volume) (ξ - η)‖ₑ) * ‖(𝓕 w.toLp : Lp ℂ 2 volume) η‖ₑ
              = ENNReal.ofReal (2 * Real.pi) * ((‖oppSign ξ η‖ₑ * ‖(η : ℂ)‖ₑ) *
                  ENNReal.ofReal ((1 + ‖ξ - η‖ ^ 2) ^ (-s / 2)) *
                  ‖(𝓕 a.toLp : Lp ℂ 2 volume) (ξ - η)‖ₑ * ‖(𝓕 w.toLp : Lp ℂ 2 volume) η‖ₑ) := by
                rw [h2pi]; ring
            _ ≤ ENNReal.ofReal (2 * Real.pi) *
                  (ENNReal.ofReal ((1 + ‖ξ - η‖ ^ 2) ^ ((1 : ℝ) / 2)) *
                  ENNReal.ofReal ((1 + ‖ξ - η‖ ^ 2) ^ (-s / 2)) *
                  ‖(𝓕 a.toLp : Lp ℂ 2 volume) (ξ - η)‖ₑ * ‖(𝓕 w.toLp : Lp ℂ 2 volume) η‖ₑ) := by
                gcongr
            _ = _ := by rw [h_comb]
        have hm_lhs : AEStronglyMeasurable (fun ξ : ℝ ↦ ∫⁻ η : ℝ,
            ‖(oppSign ξ η * (2 * Real.pi * Complex.I * (η : ℂ))) *
              ((((1 + ‖ξ - η‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) * (𝓕 a.toLp : Lp ℂ 2 volume) (ξ - η)) *
              ((((1 + ‖η‖ ^ 2) ^ (-(0 : ℝ) / 2) : ℝ) : ℂ) * (𝓕 w.toLp : Lp ℂ 2 volume) η)‖ₑ)
            volume :=
          (((oppSign_aestronglyMeasurable.mul (continuous_const.mul
              (Complex.continuous_ofReal.comp continuous_snd)).aestronglyMeasurable).mul
            (((Complex.continuous_ofReal.comp (Function.hasTemperateGrowth_one_add_norm_sq_rpow ℝ
              (-s / 2)).1.continuous).aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)
              ).comp_quasiMeasurePreserving (quasiMeasurePreserving_sub volume volume))).mul
            ((Complex.continuous_ofReal.comp (Function.hasTemperateGrowth_one_add_norm_sq_rpow ℝ
              (-(0 : ℝ) / 2)).1.continuous).aestronglyMeasurable.mul
              (Lp.aestronglyMeasurable _)).comp_snd).eNorm.lintegral_prod_right'
            |>.aestronglyMeasurable
        have hm_rhs : AEStronglyMeasurable (fun ξ : ℝ ↦ ∫⁻ η : ℝ, A (ξ - η) * B η) volume := by
          have : (fun ξ : ℝ ↦ ∫⁻ η : ℝ, A (ξ - η) * B η) = B ⋆ₗ A := by
            funext ξ; rw [lconvolution_def]
            exact lintegral_congr fun η ↦ by rw [mul_comm, neg_add_eq_sub]
          rw [this]; exact (aemeasurable_lconvolution hB_m hA_m).aestronglyMeasurable
        calc eLpNorm _ 2 volume
            ≤ eLpNorm (fun ξ ↦ ENNReal.ofReal (2 * Real.pi) * ∫⁻ η, A (ξ - η) * B η) 2 volume :=
              eLpNorm_mono_eNorm hm_lhs fun ξ ↦ by rw [eNorm_eq_self, eNorm_eq_self]; exact hpt ξ
          _ = ENNReal.ofReal (2 * Real.pi) * eLpNorm (fun ξ ↦ ∫⁻ η, A (ξ - η) * B η) 2 volume :=
              eLpNorm_const_mul_ennreal hm_rhs
          _ ≤ ENNReal.ofReal (2 * Real.pi) * (eLpNorm A 1 volume * eLpNorm B 2 volume) := by
              gcongr; exact eLpNorm_lintegral_sub_mul_le hA_m hB_m
          _ ≤ ENNReal.ofReal (2 * Real.pi) *
                ((eLpNorm (fun ζ : ℝ ↦ (1 + ‖ζ‖ ^ 2) ^ (-(s - 1) / 2)) 2 volume * ‖a‖ₑ) *
                  ‖w‖ₑ) := by
              gcongr
              · exact eLpNorm_enorm_rpow_mul_fourier_le (E := ℝ) (s := s) (a := 1) a
              · exact (eLpNorm_enorm_fourier 0 w).le
          _ = _ := by
              rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * Real.pi), ENNReal.ofReal_toReal hK_ne]
              ring

/-- Operator norm bound for `hardyPosDerivCommL2CLM`:
`‖[P_+, a](∂_x w)‖_{L²} ≤ C_s ‖a‖_{H^s} ‖w‖_{L²}`. -/
theorem norm_hardyPosDerivCommL2CLM_apply_le {s : ℝ} (hs : 3 < 2 * s)
    (a : H^{s}(ℝ)) (w : H^{0}(ℝ)) :
    ‖hardyPosDerivCommL2CLM hs a w‖ ≤
      (2 * Real.pi * (eLpNorm (fun ζ : ℝ ↦ (1 + ‖ζ‖ ^ 2) ^ (-(s - 1) / 2)) 2 volume).toReal) *
        ‖a‖ * ‖w‖ := by
  dsimp only [hardyPosDerivCommL2CLM, comp_apply, compL_apply]
  rw [norm_ofFourierL2CLM_apply]
  exact norm_mkFourierKernelL2_apply_le _ _ _ _ _ a w

/-- Compatibility of `hardyPosDerivCommL2CLM` with `hardyPosCommCLM` for smooth `w ∈ H^{s}(ℝ)`. -/
theorem hardyPosDerivCommL2CLM_inclusion {s : ℝ} (hs : 3 < 2 * s) (a w : H^{s}(ℝ)) :
    hardyPosDerivCommL2CLM hs a (inclusion (by linarith) w) =
      inclusion (by linarith)
        (hardyPosCommCLM (by linarith : (0 : ℝ) ≤ s) (by linarith : 1 < 2 * (s - 1)) a
          (derivCLM s w)) := by
  refine injective_toLp ℝ ℂ 0 2 ((Lp.fourierTransformₗᵢ ℝ ℂ).injective (Lp.ext ?_))
  have hL : (𝓕 (hardyPosDerivCommL2CLM hs a (inclusion (by linarith) w)).toLp :
        Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume]
      fun ξ : ℝ ↦ ∫ η : ℝ, (oppSign ξ η * (2 * Real.pi * Complex.I * (η : ℂ))) *
        ((((1 + ‖ξ - η‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) * (𝓕 a.toLp : Lp ℂ 2 volume) (ξ - η)) *
        ((((1 + ‖η‖ ^ 2) ^ (-(0 : ℝ) / 2) : ℝ) : ℂ) *
          (𝓕 (inclusion (by linarith : (0 : ℝ) ≤ s) w).toLp : Lp ℂ 2 volume) η) := by
    dsimp only [hardyPosDerivCommL2CLM, comp_apply, compL_apply]
    rw [fourier_toLp_ofFourierL2CLM]; exact coeFn_mkFourierKernelL2 _ _ _ _ _ a _
  filter_upwards [hL, fourier_toLp_inclusion (by linarith : (0 : ℝ) ≤ s)
      (hardyPosCommCLM (by linarith) (by linarith : 1 < 2 * (s - 1)) a (derivCLM s w)),
    fourier_toLp_hardyPosCommCLM (by linarith) (by linarith : 1 < 2 * (s - 1)) a
      (derivCLM s w)] with ξ h₁ h₂ h₃
  change (𝓕 (hardyPosDerivCommL2CLM hs a (inclusion (by linarith) w)).toLp :
        Lp ℂ 2 (volume : Measure ℝ)) ξ =
    (𝓕 (inclusion (by linarith : (0 : ℝ) ≤ s)
      (hardyPosCommCLM (by linarith) (by linarith : 1 < 2 * (s - 1)) a
        (derivCLM s w))).toLp : Lp ℂ 2 (volume : Measure ℝ)) ξ
  rw [h₁, h₂, smul_eq_mul, h₃, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [fourier_toLp_inclusion (by linarith : (0 : ℝ) ≤ s) w,
    fourier_toLp_derivCLM s w] with η hw hd
  rw [hw, hd, smul_eq_mul, smul_eq_mul]
  have hc1 : (((1 + ‖ξ‖ ^ 2) ^ ((0 - s) / 2) : ℝ) : ℂ) *
      (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add (by positivity),
      show (0 - s) / 2 + s / 2 = 0 by ring, Real.rpow_zero, Complex.ofReal_one]
  have hc2 : (((1 + ‖η‖ ^ 2) ^ (-(s - 1) / 2) : ℝ) : ℂ) *
      (((1 + η ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) =
      (((1 + ‖η‖ ^ 2) ^ ((0 - s) / 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, show η ^ 2 = ‖η‖ ^ 2 by simp [Real.norm_eq_abs],
      ← Real.rpow_add (by positivity)]; congr 2; ring
  simp only [neg_zero, zero_div, Real.rpow_zero, Complex.ofReal_one, one_mul, Complex.ofReal_mul]
  calc (oppSign ξ η * (2 * (Real.pi : ℂ) * Complex.I * (η : ℂ))) *
          ((((1 + ‖ξ - η‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) *
            (𝓕 a.toLp : Lp ℂ 2 volume) (ξ - η)) *
          ((((1 + ‖η‖ ^ 2) ^ ((0 - s) / 2) : ℝ) : ℂ) * (𝓕 w.toLp : Lp ℂ 2 volume) η)
      = (oppSign ξ η * (2 * (Real.pi : ℂ) * Complex.I * (η : ℂ))) *
          ((((1 + ‖ξ - η‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) *
            (𝓕 a.toLp : Lp ℂ 2 volume) (ξ - η)) *
          (((((1 + ‖η‖ ^ 2) ^ (-(s - 1) / 2) : ℝ) : ℂ) *
            (((1 + η ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ)) *
            (𝓕 w.toLp : Lp ℂ 2 volume) η) * 1 := by rw [hc2, mul_one]
    _ = (((1 + ‖ξ‖ ^ 2) ^ ((0 - s) / 2) : ℝ) : ℂ) *
          ((((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) * oppSign ξ η *
            ((((1 + ‖ξ - η‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) *
              (𝓕 a.toLp : Lp ℂ 2 volume) (ξ - η)) *
            ((((1 + ‖η‖ ^ 2) ^ (-(s - 1) / 2) : ℝ) : ℂ) *
              (2 * (Real.pi : ℂ) * Complex.I *
                ((η : ℂ) * (((1 + η ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ)) *
                (𝓕 w.toLp : Lp ℂ 2 volume) η))) := by rw [← hc1]; ring

end Commutators1D
end TameAndCommutators

end BesselPotentialSpace
