module

public import PaperLib.Analysis.ParadifferentialPropagation.BonyDecomposition

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Convolution
import TauCeti.Analysis.Distribution.TemperedDistribution.Bernstein
import TauCeti.Analysis.Distribution.TemperedDistribution.Convolution
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Lp.Reindex

/-!
# Dyadic Littlewood–Paley Kernel Commutators and Band-Limited Lipschitz Regularity

Let `E` be a finite-dimensional real inner product space equipped with Lebesgue measure and let
`F` be a complex Banach space. This module develops the kernel-level commutator and frequency-cutoff
regularity infrastructure underlying paradifferential transport commutator estimates on
inhomogeneous Besov spaces `TauCeti.BesovSpace`:

1. **Dyadic Littlewood–Paley kernel commutator bound (`[Δ_j, g] f`)**: for any bounded Lipschitz
   multiplier `g : E → ℂ` with Lipschitz constant `M ≥ 0` and any `f ∈ L^p(E; F)` (`1 ≤ p ≤ ∞`),
   the commutator `Δ_j (g · f) - g · Δ_j f` is represented by an `L^p(E; F)` function with norm
   bounded by `(∫ y, ‖y‖ * ‖𝓕⁻ ψ_j(y)‖) * M * ‖f‖_p`, and uniformly by `C_φ * 2^{-j} * M * ‖f‖_p`
   via first-moment kernel scaling of `𝓕⁻ ψ_j` and Young's convolution inequality.
2. **Constant-multiplier vanishing and active `(ℝ, ℂ)` witness**: `[Δ_j, c] f = 0` for constant
   multipliers `c`, whereas frequency-shifting a low-pass Schwartz function by an oscillatory
   bounded Lipschitz multiplier produces a nonzero commutator `[Δ_0, g] f ≠ 0` for every `1 ≤ p ≤ ∞`
   and every bump `φ : ContDiffBump (0 : ℝ)`.
3. **Scale-invariant band-limited Lipschitz regularity and high-pass reverse Bernstein**: any
   `h ∈ L^∞(E; ℂ)` with spectrum in `closedBall 0 R` (`R > 0`) and distributional partial
   derivatives `∂_{b m} h ∈ L^∞(E; ℂ)` admits a Lipschitz representative with constant independent
   of `R`; subtracting the zeroth Littlewood–Paley block `truncation ... 1 a` yields the high-pass
   reverse Bernstein estimate `‖a - Δ_0 a‖_{B^{σ + 1}_{p, 1}} ≤ C * ∑ k, ‖∂_{b k} a‖_{B^σ_{p, 1}}`.

## Main declarations

* `TauCeti.BesovSpace.exists_littlewoodPaleyBlock_commutator_exact_le`,
  `TauCeti.BesovSpace.exists_littlewoodPaleyBlock_commutator_le`: exact-constant and uniform
  dyadic `L^p` commutator bounds for `[Δ_j, g] f` against bounded Lipschitz multipliers.
* `TauCeti.BesovSpace.littlewoodPaleyBlock_commutator_const_eq_zero`: vanishing of `[Δ_j, c] f`
  for constant multipliers `c`.
* `TauCeti.BesovSpace.exists_ne_zero_littlewoodPaleyBlock_commutator_real_complex`: active
  non-vacuity witness for `[Δ_0, g] f ≠ 0` on `(ℝ, ℂ)` for every `1 ≤ p ≤ ∞`.
* `TauCeti.BesovSpace.exists_lipschitz_rep_of_isVanishingOn_fourier`: scale-invariant Lipschitz
  representative for band-limited `L^∞` functions controlled by their `L^∞` gradient.
* `TauCeti.BesovSpace.exists_norm_sub_truncation_one_le`: high-pass reverse Bernstein bound
  controlling `‖a - Δ_0 a‖_{B^{σ + 1}_{p, 1}}` by `∑ k, ‖∂_{b k} a‖_{B^σ_{p, 1}}`.
-/

public section

noncomputable section

open Distribution Filter FourierTransform MeasureTheory Metric Module Set TemperedDistribution
  Topology
open scoped ContDiff Convolution ENNReal LineDeriv NNReal RealInnerProductSpace SchwartzMap

namespace TauCeti.BesovSpace

/-! ### 1. Dyadic Littlewood–Paley Kernel Commutator Bound -/

section KernelCommutator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The `j`-th inhomogeneous Littlewood–Paley symbol as a complex Schwartz function. -/
private def lpSymbolSchwartz (φ : ContDiffBump (0 : E)) (j : ℕ) : 𝓢(E, ℂ) :=
  ((φ.hasCompactSupport_inhomogeneousLittlewoodPaley j).comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (φ.contDiff_inhomogeneousLittlewoodPaley j))

omit [MeasurableSpace E] [BorelSpace E] in
private theorem coe_lpSymbolSchwartz (φ : ContDiffBump (0 : E)) (j : ℕ) :
    (lpSymbolSchwartz φ j : E → ℂ) = fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ) :=
  funext (HasCompactSupport.toSchwartzMap_toFun _ _)

/-- First-moment integrability of any Schwartz kernel `K : 𝓢(E, ℂ)`. -/
private theorem integrable_norm_mul_norm_schwartz (K : 𝓢(E, ℂ)) :
    Integrable (fun y : E ↦ ‖y‖ * ‖K y‖) (volume : Measure E) := by
  simpa only [pow_one, norm_iteratedFDeriv_zero] using
    K.integrable_pow_mul_norm_iteratedFDeriv (μ := (volume : Measure E)) 1 0

/-- First-moment scaling of the dyadic Littlewood–Paley kernels `𝓕⁻ ψ_{j + 1}`:
`∫ ‖y‖ * ‖𝓕⁻ ψ_{j + 1}(y)‖ dy = 2^{-j} * ∫ ‖y‖ * ‖𝓕⁻ ψ_1(y)‖ dy`. -/
private theorem integral_norm_mul_norm_fourierInv_succ (φ : ContDiffBump (0 : E)) (j : ℕ) :
    ∫ y : E, ‖y‖ * ‖𝓕⁻ (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley (j + 1) ξ : ℂ)) y‖ =
      ((2 : ℝ) ^ j)⁻¹ *
        ∫ y : E, ‖y‖ * ‖𝓕⁻ (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley 1 ξ : ℂ)) y‖ := by
  have hc : ((2 : ℝ) ^ j)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero j two_ne_zero)
  have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := pow_pos two_pos j
  set f₁ : E → ℂ := fun ξ ↦ (φ.inhomogeneousLittlewoodPaley 1 ξ : ℂ)
  have hrew : (fun y : E ↦ ‖y‖ * ‖𝓕⁻ (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley (j + 1) ξ : ℂ)) y‖) =
      fun y : E ↦ ((2 : ℝ) ^ j)⁻¹ *
        (|(((2 : ℝ) ^ j)⁻¹) ^ finrank ℝ E|⁻¹ *
          (‖(((2 : ℝ) ^ j)⁻¹)⁻¹ • y‖ * ‖𝓕⁻ f₁ ((((2 : ℝ) ^ j)⁻¹)⁻¹ • y)‖)) := by
    ext y
    simp_rw [φ.inhomogeneousLittlewoodPaley_succ_apply_eq_one_apply j]
    rw [TauCeti.fourierInv_comp_smul f₁ ((2 : ℝ) ^ j)⁻¹ y, norm_smul, norm_inv, Real.norm_eq_abs,
      abs_abs, inv_inv, norm_smul, Real.norm_eq_abs, abs_of_pos h2j_pos]
    field_simp [h2j_pos.ne']
  rw [hrew, integral_const_mul, integral_const_mul,
    Measure.integral_comp_inv_smul volume (fun z : E ↦ ‖z‖ * ‖𝓕⁻ f₁ z‖), smul_eq_mul,
    ← mul_assoc, ← mul_assoc, mul_assoc ((2 : ℝ) ^ j)⁻¹,
    inv_mul_cancel₀ (abs_ne_zero.2 (pow_ne_zero _ hc)), mul_one]

/-- **Exact-constant `Lᵖ` commutator estimate for `[Δ_j, g] f`.**
For any complex Banach space `F`, `1 ≤ p ≤ ∞`, dyadic index `j : ℕ`, bounded Lipschitz multiplier
`g : E → ℂ` with Lipschitz constant `M ≥ 0`, and `f, f_j ∈ Lᵖ(E; F)` with `Δ_j f = f_j`, the
commutator `Δ_j (g · f) - g · Δ_j f` is represented by `w ∈ Lᵖ(E; F)` satisfying
`‖w‖_p ≤ (∫ y, ‖y‖ * ‖𝓕⁻ ψ_j(y)‖) * M * ‖f‖_p`. -/
theorem exists_littlewoodPaleyBlock_commutator_exact_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [CompleteSpace F] {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]
    (φ : ContDiffBump (0 : E)) (j : ℕ) {g : E → ℂ} (hg : MemLp g ∞ volume)
    {M : ℝ} (hM : 0 ≤ M) (hg_lip : ∀ x y, ‖g x - g y‖ ≤ M * ‖x - y‖)
    (f f_j : Lp F p (volume : Measure E))
    (hfj : littlewoodPaleyBlock F φ j (f : 𝓢'(E, F)) = (f_j : 𝓢'(E, F))) :
    ∃ w : Lp F p (volume : Measure E),
      littlewoodPaleyBlock F φ j
          (((ContinuousLinearMap.lsmul ℂ ℂ).holderL volume ∞ p p (hg.toLp g) f :
            Lp F p (volume : Measure E)) : 𝓢'(E, F)) -
        (((ContinuousLinearMap.lsmul ℂ ℂ).holderL volume ∞ p p (hg.toLp g) f_j :
          Lp F p (volume : Measure E)) : 𝓢'(E, F)) = (w : 𝓢'(E, F)) ∧
      ‖w‖ ≤ (∫ y : E, ‖y‖ * ‖𝓕⁻ (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ)) y‖) *
        M * ‖f‖ := by
  set σ : 𝓢(E, ℂ) := lpSymbolSchwartz φ j
  set K : 𝓢(E, ℂ) := 𝓕⁻ σ
  have hσ_coe : (σ : E → ℂ) = fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ) :=
    coe_lpSymbolSchwartz φ j
  have hK_coe : (K : E → ℂ) = 𝓕⁻ (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ)) := by
    rw [← hσ_coe]; exact SchwartzMap.fourierInv_coe σ
  set gf : Lp F p (volume : Measure E) :=
    (ContinuousLinearMap.lsmul ℂ ℂ).holderL volume ∞ p p (hg.toLp g) f
  set gf_j : Lp F p (volume : Measure E) :=
    (ContinuousLinearMap.lsmul ℂ ℂ).holderL volume ∞ p p (hg.toLp g) f_j
  obtain ⟨u₁, hu₁_dist, hu₁_ae, -⟩ :=
    exists_fourierMultiplierCLM_toTemperedDistribution_eq σ gf (q := p) (r := 1) le_rfl
      (by rw [inv_one, add_comm])
  obtain ⟨u₂, hu₂_dist, hu₂_ae, -⟩ :=
    exists_fourierMultiplierCLM_toTemperedDistribution_eq σ f (q := p) (r := 1) le_rfl
      (by rw [inv_one, add_comm])
  have hu₂_eq : f_j = u₂ := LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot <| by
    rw [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply,
      Lp.toTemperedDistributionCLM_apply, ← hfj, littlewoodPaleyBlock_apply, ← hσ_coe, hu₂_dist]
  set w : Lp F p (volume : Measure E) := u₁ - gf_j
  refine ⟨w, ?_, ?_⟩
  · rw [Lp.toTemperedDistribution_sub, littlewoodPaleyBlock_apply, ← hσ_coe, hu₁_dist]
  · have hgf_ae : (gf : E → F) =ᵐ[volume] fun x ↦ g x • (f : E → F) x := by
      dsimp only [gf]
      rw [ContinuousLinearMap.holderL_apply_apply]
      filter_upwards [(ContinuousLinearMap.lsmul ℂ ℂ).coeFn_holder (p := ∞) (q := p) (r := p)
        (μ := volume) (hg.toLp g) f, hg.coeFn_toLp] with x h1 h2
      simpa [h2] using h1
    have hgf_j_ae : (gf_j : E → F) =ᵐ[volume] fun x ↦
        g x • ((K : E → ℂ) ⋆[ContinuousLinearMap.lsmul ℂ ℂ, volume] (f : E → F)) x := by
      dsimp only [gf_j]
      rw [ContinuousLinearMap.holderL_apply_apply]
      filter_upwards [(ContinuousLinearMap.lsmul ℂ ℂ).coeFn_holder (p := ∞) (q := p) (r := p)
        (μ := volume) (hg.toLp g) f_j, hg.coeFn_toLp, hu₂_eq ▸ hu₂_ae] with x h1 h2 h3
      simpa [h2, h3, ← SchwartzMap.fourierInv_coe] using h1
    have hw_ae : (w : E → F) =ᵐ[volume]
        fun x ↦ ∫ y : E, K y • ((g (x - y) - g x) • (f : E → F) (x - y)) := by
      filter_upwards [Lp.coeFn_sub u₁ gf_j, hu₁_ae, hgf_j_ae] with x hsub h1 h2
      rw [hsub, Pi.sub_apply, h1, h2, ← SchwartzMap.fourierInv_coe]
      have hconv_gf : ((K : E → ℂ) ⋆[ContinuousLinearMap.lsmul ℂ ℂ, volume] (gf : E → F)) x =
          ∫ y : E, K y • (g (x - y) • (f : E → F) (x - y)) := by
        rw [convolution_def]
        refine integral_congr_ae ?_
        filter_upwards [(Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae
          hgf_ae] with y hy
        simpa using congrArg (K y • ·) hy
      have hint_gf : Integrable (fun y : E ↦ K y • (g (x - y) • (f : E → F) (x - y))) volume := by
        have h1' : Integrable (fun y : E ↦ K (x - y) • (gf : E → F) y) volume :=
          K.integrable_sub_smul hp.out (Lp.memLp gf) x
        have h2' := (Measure.measurePreserving_sub_left volume x).integrable_comp_emb
          (MeasurableEquiv.subLeft x).measurableEmbedding |>.2 h1'
        refine h2'.congr ?_
        filter_upwards [(Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae
          hgf_ae] with y hy
        simp [Function.comp_apply, sub_sub_cancel, hy]
      have hint_f : Integrable (fun y : E ↦ K y • (g x • (f : E → F) (x - y))) volume := by
        have h1' : Integrable (fun y : E ↦ K (x - y) • (f : E → F) y) volume :=
          K.integrable_sub_smul hp.out (Lp.memLp f) x
        have h2' := (Measure.measurePreserving_sub_left volume x).integrable_comp_emb
          (MeasurableEquiv.subLeft x).measurableEmbedding |>.2 h1'
        have h3' := h2'.smul (g x)
        refine h3'.congr (.of_forall fun y ↦ ?_)
        simp only [Pi.smul_apply, Function.comp_apply, sub_sub_cancel, smul_comm (g x) (K y)]
      rw [hconv_gf, convolution_def]
      simp only [ContinuousLinearMap.lsmul_apply]
      rw [← integral_smul]
      have hcomm : (fun y : E ↦ g x • (K y • (f : E → F) (x - y))) =
          fun y : E ↦ K y • (g x • (f : E → F) (x - y)) :=
        funext fun y ↦ smul_comm (g x) (K y) _
      rw [hcomm, ← integral_sub hint_gf hint_f]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only
      rw [← smul_sub, ← sub_smul]
    set kern : E → ℝ≥0∞ := fun y ↦ ‖y‖ₑ * ‖K y‖ₑ
    set F_enorm : E → ℝ≥0∞ := fun y ↦ ‖(f : E → F) y‖ₑ
    have hkern_meas : AEMeasurable kern volume :=
      continuous_id.eNorm.aemeasurable.mul K.continuous.eNorm.aemeasurable
    have hF_meas : AEMeasurable F_enorm volume := (Lp.aestronglyMeasurable f).eNorm
    have hpt : ∀ᵐ x ∂(volume : Measure E),
        ‖(w : E → F) x‖ₑ ≤ ENNReal.ofReal M * (kern ⋆ₗ[volume] F_enorm) x := by
      filter_upwards [hw_ae] with x hx
      rw [hx]
      calc ‖∫ y : E, K y • ((g (x - y) - g x) • (f : E → F) (x - y))‖ₑ
          ≤ ∫⁻ y : E, ‖K y • ((g (x - y) - g x) • (f : E → F) (x - y))‖ₑ :=
            eNorm_integral_le_lintegral_eNorm _
        _ ≤ ∫⁻ y : E, ENNReal.ofReal M * (kern y * F_enorm (-y + x)) := by
            refine lintegral_mono fun y ↦ ?_
            have hlip : ‖g (x - y) - g x‖ₑ ≤ ENNReal.ofReal M * ‖y‖ₑ := by
              rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hM]
              refine ENNReal.ofReal_le_ofReal ?_
              simpa [sub_sub_cancel_left, norm_neg] using hg_lip (x - y) x
            rw [eNorm_smul, eNorm_smul, neg_add_eq_sub]
            calc ‖K y‖ₑ * (‖g (x - y) - g x‖ₑ * ‖(f : E → F) (x - y)‖ₑ)
                ≤ ‖K y‖ₑ * ((ENNReal.ofReal M * ‖y‖ₑ) * ‖(f : E → F) (x - y)‖ₑ) := by gcongr
              _ = ENNReal.ofReal M * (kern y * F_enorm (x - y)) := by
                  dsimp only [kern, F_enorm]; ring
        _ = ENNReal.ofReal M * (kern ⋆ₗ[volume] F_enorm) x := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lconvolution_def]
    have heLp : eLpNorm w p volume ≤
        ENNReal.ofReal M * (eLpNorm kern 1 volume * eLpNorm f p volume) := by
      calc eLpNorm w p volume
          ≤ ENNReal.ofReal M * eLpNorm (kern ⋆ₗ[volume] F_enorm) p volume :=
            eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p (Lp.aestronglyMeasurable w) hpt
        _ ≤ ENNReal.ofReal M * (eLpNorm kern 1 volume * eLpNorm F_enorm p volume) := by
            gcongr
            exact eLpNorm_lconvolution_le le_rfl hp.out (by rw [inv_one, add_comm])
              hkern_meas hF_meas
        _ = ENNReal.ofReal M * (eLpNorm kern 1 volume * eLpNorm f p volume) := by
            rw [eLpNorm_eNorm _ (Lp.aestronglyMeasurable f)]
    have hkern_int : eLpNorm kern 1 volume =
        ENNReal.ofReal (∫ y : E, ‖y‖ * ‖K y‖) := by
      rw [eLpNorm_one_eq_lintegral_eNorm hkern_meas.aestronglyMeasurable]
      have h1 : ∫⁻ y : E, ‖kern y‖ₑ = ∫⁻ y : E, ENNReal.ofReal (‖y‖ * ‖K y‖) :=
        lintegral_congr fun y ↦ by
          dsimp only [kern]
          rw [ENNReal.ofReal_mul (norm_nonneg y), ofReal_norm, ofReal_norm]
          rfl
      rw [h1, ← ofReal_integral_eq_lintegral_ofReal (integrable_norm_mul_norm_schwartz K)
        (.of_forall fun y ↦ mul_nonneg (norm_nonneg y) (norm_nonneg _))]
    rw [hkern_int] at heLp
    have hrhs_ne : ENNReal.ofReal M * (ENNReal.ofReal (∫ y : E, ‖y‖ * ‖K y‖) *
        eLpNorm f p volume) ≠ (∞ : ℝ≥0∞) :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_lt_top f).ne)
    rw [Lp.norm_def, Lp.norm_def]
    have htoReal := ENNReal.toReal_mono hrhs_ne heLp
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hM,
      ENNReal.toReal_ofReal (integral_nonneg fun y ↦ mul_nonneg (norm_nonneg y) (norm_nonneg _)),
      hK_coe] at htoReal
    exact htoReal.trans_eq (by ring)

/-- **Uniform dyadic `Lᵖ` commutator estimate for `[Δ_j, g] f`.**
There exists `C ≥ 0` depending only on `E` and `φ` (explicitly controlled by the first moments of
`𝓕⁻ ψ_0` and `𝓕⁻ ψ_1`) such that for every complex Banach space `F`, every `1 ≤ p ≤ ∞`, every
`j : ℕ`, every bounded Lipschitz `g : E → ℂ` with Lipschitz constant `M ≥ 0`, and every
`f, f_j ∈ Lᵖ(E; F)` with `Δ_j f = f_j`, the commutator `Δ_j (g · f) - g · Δ_j f` is represented by
an `Lᵖ(E; F)` function `w` satisfying `‖w‖_p ≤ C * 2^{-j} * M * ‖f‖_p`. -/
theorem exists_littlewoodPaleyBlock_commutator_le (φ : ContDiffBump (0 : E)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
        {p : ℝ≥0∞} [Fact (1 ≤ p)] (j : ℕ) {g : E → ℂ} (hg : MemLp g ∞ volume)
        {M : ℝ}, 0 ≤ M → (∀ x y, ‖g x - g y‖ ≤ M * ‖x - y‖) →
        ∀ (f f_j : Lp F p (volume : Measure E)),
        littlewoodPaleyBlock F φ j (f : 𝓢'(E, F)) = (f_j : 𝓢'(E, F)) →
        ∃ w : Lp F p (volume : Measure E),
          littlewoodPaleyBlock F φ j
              (((ContinuousLinearMap.lsmul ℂ ℂ).holderL volume ∞ p p (hg.toLp g) f :
                Lp F p (volume : Measure E)) : 𝓢'(E, F)) -
            (((ContinuousLinearMap.lsmul ℂ ℂ).holderL volume ∞ p p (hg.toLp g) f_j :
              Lp F p (volume : Measure E)) : 𝓢'(E, F)) = (w : 𝓢'(E, F)) ∧
          ‖w‖ ≤ C * (2 : ℝ) ^ (-(j : ℝ)) * M * ‖f‖ := by
  set I₀ : ℝ := ∫ y : E, ‖y‖ * ‖𝓕⁻ (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley 0 ξ : ℂ)) y‖
  set I₁ : ℝ := ∫ y : E, ‖y‖ * ‖𝓕⁻ (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley 1 ξ : ℂ)) y‖
  set C : ℝ := max I₀ (2 * I₁)
  have hI₀ : 0 ≤ I₀ := integral_nonneg fun y ↦ mul_nonneg (norm_nonneg y) (norm_nonneg _)
  have hI₁ : 0 ≤ I₁ := integral_nonneg fun y ↦ mul_nonneg (norm_nonneg y) (norm_nonneg _)
  refine ⟨C, le_max_of_le_left hI₀, fun {F} _ _ _ {p} _ j {g} hg {M} hM hg_lip f f_j hfj ↦ ?_⟩
  obtain ⟨w, hw_dist, hw_norm⟩ :=
    exists_littlewoodPaleyBlock_commutator_exact_le φ j hg hM hg_lip f f_j hfj
  refine ⟨w, hw_dist, hw_norm.trans ?_⟩
  have hmom : ∫ y : E, ‖y‖ * ‖𝓕⁻ (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ)) y‖ ≤
      C * (2 : ℝ) ^ (-(j : ℝ)) := by
    rcases j with _ | k
    · simp only [Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one]
      exact le_max_left I₀ (2 * I₁)
    · rw [integral_norm_mul_norm_fourierInv_succ φ k]
      have h2k : ((2 : ℝ) ^ k)⁻¹ = 2 * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) := by
        rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, pow_succ]
        field_simp [pow_ne_zero k two_ne_zero]
      calc ((2 : ℝ) ^ k)⁻¹ * I₁
          = (2 * I₁) * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) := by rw [h2k]; ring
        _ ≤ C * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right (le_max_right I₀ (2 * I₁)) (by positivity)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmom hM) (norm_nonneg f)

/-- **Vanishing of `[Δ_j, c] f` for every constant multiplier `c : ℂ`.** -/
theorem littlewoodPaleyBlock_commutator_const_eq_zero {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [CompleteSpace F] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (φ : ContDiffBump (0 : E)) (j : ℕ) (c : ℂ) (hc : MemLp (fun _ : E ↦ c) ∞ volume)
    (f f_j : Lp F p (volume : Measure E))
    (hfj : littlewoodPaleyBlock F φ j (f : 𝓢'(E, F)) = (f_j : 𝓢'(E, F))) :
    littlewoodPaleyBlock F φ j
        (((ContinuousLinearMap.lsmul ℂ ℂ).holderL volume ∞ p p (hc.toLp (fun _ : E ↦ c)) f :
          Lp F p (volume : Measure E)) : 𝓢'(E, F)) -
      (((ContinuousLinearMap.lsmul ℂ ℂ).holderL volume ∞ p p (hc.toLp (fun _ : E ↦ c)) f_j :
        Lp F p (volume : Measure E)) : 𝓢'(E, F)) = 0 := by
  have hmul (h : Lp F p (volume : Measure E)) :
      (ContinuousLinearMap.lsmul ℂ ℂ).holderL volume ∞ p p (hc.toLp (fun _ : E ↦ c)) h =
        c • h := by
    refine Lp.ext ?_
    rw [ContinuousLinearMap.holderL_apply_apply]
    filter_upwards [(ContinuousLinearMap.lsmul ℂ ℂ).coeFn_holder (p := ∞) (q := p) (r := p)
      (μ := volume) (hc.toLp (fun _ : E ↦ c)) h, hc.coeFn_toLp, Lp.coeFn_smul c h] with x h1 h2 h3
    simpa [h2, h3] using h1
  rw [hmul f, hmul f_j, Lp.toTemperedDistribution_smul, Lp.toTemperedDistribution_smul, map_smul,
    hfj, sub_self]

/-- **Active non-vacuity witness for `[Δ_0, g] f ≠ 0` on `(ℝ, ℂ)` for every `1 ≤ p ≤ ∞`.**
Modulating a low-pass Schwartz function `f` by the bounded Lipschitz plane wave
`g(x) = exp(2π i (2 r_out) x)` shifts its spectrum strictly outside `closedBall 0 r_out`,
yielding `Δ_0 (g · f) = 0` while `g · Δ_0 f = g · f ≠ 0`. -/
theorem exists_ne_zero_littlewoodPaleyBlock_commutator_real_complex (φ : ContDiffBump (0 : ℝ))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    ∃ (g : ℝ → ℂ) (hg : MemLp g ∞ volume) (M : ℝ) (f f₀ : Lp ℂ p (volume : Measure ℝ)),
      0 ≤ M ∧ (∀ x y, ‖g x - g y‖ ≤ M * ‖x - y‖) ∧
      littlewoodPaleyBlock ℂ φ 0 (f : 𝓢'(ℝ, ℂ)) = (f₀ : 𝓢'(ℝ, ℂ)) ∧
      littlewoodPaleyBlock ℂ φ 0
          (((ContinuousLinearMap.lsmul ℂ ℂ).holderL volume ∞ p p (hg.toLp g) f :
            Lp ℂ p (volume : Measure ℝ)) : 𝓢'(ℝ, ℂ)) -
        (((ContinuousLinearMap.lsmul ℂ ℂ).holderL volume ∞ p p (hg.toLp g) f₀ :
          Lp ℂ p (volume : Measure ℝ)) : 𝓢'(ℝ, ℂ)) ≠ 0 := by
  let freq : ℝ := 2 * φ.rOut
  let g : ℝ → ℂ := fun x ↦ Complex.exp ((2 * Real.pi * freq * x : ℝ) * Complex.I)
  have hg_norm (x : ℝ) : ‖g x‖ = 1 := Complex.norm_exp_ofReal_mul_I (2 * Real.pi * freq * x)
  have hg_deriv (x : ℝ) : HasDerivAt g ((((2 * Real.pi * freq : ℝ) : ℂ) * Complex.I) * g x) x := by
    have hlin : HasDerivAt (fun t : ℝ ↦ ((2 * Real.pi * freq * t : ℝ) : ℂ) * Complex.I)
        (((2 * Real.pi * freq : ℝ) : ℂ) * Complex.I) x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * freq * t) (2 * Real.pi * freq) x := by
        simpa using (hasDerivAt_id x).const_mul (2 * Real.pi * freq)
      exact h1.ofReal_comp.mul_const Complex.I
    simpa [g, mul_comm] using hlin.cexp
  have hg_cont : Continuous g := continuous_iff_continuousAt.2 fun x ↦ (hg_deriv x).continuousAt
  have hg_mem : MemLp g ∞ volume :=
    memLp_top_of_bound hg_cont.aestronglyMeasurable 1 (.of_forall fun x ↦ (hg_norm x).le)
  let M : ℝ := 2 * Real.pi * freq
  have hM : 0 ≤ M := by dsimp only [M, freq]; positivity [φ.rOut_pos]
  have hg_lip : ∀ x y : ℝ, ‖g x - g y‖ ≤ M * ‖x - y‖ := fun x y ↦ by
    have hnorm_deriv (t : ℝ) : ‖deriv g t‖ ≤ M := by
      rw [(hg_deriv t).deriv, norm_mul, norm_mul, Complex.norm_I, mul_one, hg_norm t, mul_one,
        Complex.norm_real, Real.norm_of_nonneg hM]
    simpa only [Real.dist_eq, dist_eq_norm] using
      convex_univ.norm_image_sub_le_of_norm_deriv_le (fun t _ ↦ (hg_deriv t).differentiableAt)
        (fun t _ ↦ hnorm_deriv t) (mem_univ y) (mem_univ x)
  let χ : ContDiffBump (0 : ℝ) :=
    ⟨φ.rIn / 4, φ.rIn / 2, by linarith [φ.rIn_pos], by linarith [φ.rIn_pos]⟩
  let ψ : 𝓢(ℝ, ℂ) := (χ.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp χ.contDiff)
  have hψ_coe (η : ℝ) : ψ η = (χ η : ℂ) := HasCompactSupport.toSchwartzMap_toFun _ _ η
  let fs : 𝓢(ℝ, ℂ) := 𝓕⁻ ψ
  have hfs0_ne : fs 0 ≠ 0 := by
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
    simp_rw [inner_zero_right, Real.fourierChar.map_zero_eq_one, one_smul, hψ_coe]
    rw [integral_complex_ofReal]
    have hne0 : ψ ≠ 0 := fun h0 ↦ by
      have h10 : ψ 0 = 0 := by rw [h0]; rfl
      rw [hψ_coe, χ.one_of_mem_closedBall (mem_closedBall_self χ.rIn_pos.le),
        Complex.ofReal_one] at h10
      exact one_ne_zero h10
    have hint_pos : 0 < ∫ x : ℝ, ‖ψ x‖ ^ 2 :=
      lt_of_le_of_ne (integral_nonneg fun _ ↦ sq_nonneg _)
        (Ne.symm (mt (SchwartzMap.integral_norm_sq_eq_zero_iff (μ := volume)).1 hne0))
    have hle : ∫ x : ℝ, ‖ψ x‖ ^ 2 ≤ ∫ x : ℝ, χ x := by
      refine integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _)
        (by simpa [hψ_coe, Real.norm_of_nonneg (χ.nonneg' _)] using ψ.integrable.norm)
        (.of_forall fun x ↦ ?_)
      dsimp only
      rw [hψ_coe, Complex.norm_real, Real.norm_of_nonneg (χ.nonneg' x)]
      nlinarith [χ.nonneg' x, (χ.le_one : χ x ≤ 1)]
    exact Complex.ofReal_ne_zero.2 (hint_pos.trans_le hle).ne'
  let f : Lp ℂ p (volume : Measure ℝ) := (fs.memLp p volume).toLp fs
  have hf_distr : (f : 𝓢'(ℝ, ℂ)) = (fs : 𝓢'(ℝ, ℂ)) := by
    ext η
    rw [Lp.toTemperedDistribution_apply,
      SchwartzMap.toTemperedDistributionCLM_apply_apply (μ := volume)]
    refine integral_congr_ae ?_
    filter_upwards [(fs.memLp p volume).coeFn_toLp] with x hx
    rw [hx]
  have hΔ0_f : littlewoodPaleyBlock ℂ φ 0 (f : 𝓢'(ℝ, ℂ)) = (f : 𝓢'(ℝ, ℂ)) := by
    rw [hf_distr, littlewoodPaleyBlock_toTemperedDistributionCLM_eq,
      SchwartzMap.fourierMultiplierCLM_apply]
    have hsmul : SchwartzMap.smulLeftCLM ℂ (fun ξ : ℝ ↦ (φ.inhomogeneousLittlewoodPaley 0 ξ : ℂ))
        (𝓕 fs) = 𝓕 fs := by
      ext ξ
      rw [SchwartzMap.smulLeftCLM_apply_apply
        (φ.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley 0)]
      dsimp only [fs]
      rw [FourierTransform.fourier_fourierInv_eq, hψ_coe]
      by_cases hξ : ξ ∈ ball (0 : ℝ) (φ.rIn / 2)
      · have hmem : ξ ∈ closedBall (0 : ℝ) φ.rIn := by
          rw [mem_ball_zero_iff] at hξ
          rw [mem_closedBall_zero_iff]
          linarith [φ.rIn_pos]
        have h1 : φ.inhomogeneousLittlewoodPaley 0 ξ = 1 := by
          simpa using φ.one_of_mem_closedBall hmem
        simp [h1]
      · have hχ0 : χ ξ = 0 := Function.notMem_support.1 (by rwa [χ.support_eq])
        simp [hχ0]
    rw [hsmul, FourierTransform.fourierInv_fourier_eq]
  let ψ_shift : 𝓢(ℝ, ℂ) :=
    ((χ.hasCompactSupport.comp_homeomorph (Homeomorph.subRight freq)).comp_left
      Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp (χ.contDiff.comp (contDiff_id.sub contDiff_const)))
  have hψ_shift_coe (ξ : ℝ) : ψ_shift ξ = (χ (ξ - freq) : ℂ) :=
    HasCompactSupport.toSchwartzMap_toFun _ _ ξ
  let gfs : 𝓢(ℝ, ℂ) := 𝓕⁻ ψ_shift
  have hgfs_coe (x : ℝ) : gfs x = g x * fs x := by
    rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourierInv_coe, Real.fourierInv_eq,
      Real.fourierInv_eq]
    have hshift : ∫ v : ℝ, Real.fourierChar (inner ℝ v x) • ψ_shift v =
        ∫ η : ℝ, Real.fourierChar (inner ℝ (η + freq) x) • ψ η := by
      simpa [hψ_shift_coe, hψ_coe] using
        (integral_sub_right_eq_self
          (fun v : ℝ ↦ Real.fourierChar (inner ℝ v x) • (χ (v - freq) : ℂ)) (-freq)).symm
    rw [hshift, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun η ↦ ?_)
    simp only [RCLike.inner_apply, conj_trivial, Real.fourierChar_apply, Circle.smul_def,
      smul_eq_mul, g]
    conv_rhs => rw [← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hgf_distr :
      (((ContinuousLinearMap.lsmul ℂ ℂ).holderL volume ∞ p p (hg_mem.toLp g) f :
        Lp ℂ p (volume : Measure ℝ)) : 𝓢'(ℝ, ℂ)) = (gfs : 𝓢'(ℝ, ℂ)) := by
    ext η
    rw [Lp.toTemperedDistribution_apply,
      SchwartzMap.toTemperedDistributionCLM_apply_apply (μ := volume)]
    refine integral_congr_ae ?_
    rw [ContinuousLinearMap.holderL_apply_apply]
    filter_upwards [(ContinuousLinearMap.lsmul ℂ ℂ).coeFn_holder (p := ∞) (q := p) (r := p)
      (μ := volume) (hg_mem.toLp g) f, hg_mem.coeFn_toLp, (fs.memLp p volume).coeFn_toLp]
      with x h1 h2 h3
    simp only [h1, ContinuousLinearMap.lsmul_apply, smul_eq_mul, h2, hgfs_coe]
    dsimp only [f]
    rw [h3]
  have hΔ0_gf : littlewoodPaleyBlock ℂ φ 0
      (((ContinuousLinearMap.lsmul ℂ ℂ).holderL volume ∞ p p (hg_mem.toLp g) f :
        Lp ℂ p (volume : Measure ℝ)) : 𝓢'(ℝ, ℂ)) = 0 := by
    rw [hgf_distr, littlewoodPaleyBlock_toTemperedDistributionCLM_eq,
      SchwartzMap.fourierMultiplierCLM_apply]
    have hsmul : SchwartzMap.smulLeftCLM ℂ (fun ξ : ℝ ↦ (φ.inhomogeneousLittlewoodPaley 0 ξ : ℂ))
        (𝓕 gfs) = 0 := by
      ext ξ
      rw [SchwartzMap.smulLeftCLM_apply_apply
        (φ.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley 0)]
      dsimp only [gfs]
      rw [FourierTransform.fourier_fourierInv_eq, hψ_shift_coe]
      by_cases hle : ‖ξ‖ ≤ φ.rOut
      · have hfar : φ.rIn / 2 ≤ ‖ξ - freq‖ := by
          have htri : ‖freq‖ - ‖ξ‖ ≤ ‖ξ - freq‖ := by
            have := norm_sub_norm_le freq ξ
            rwa [norm_sub_rev] at this
          have hfreq : ‖freq‖ = 2 * φ.rOut :=
            Real.norm_of_nonneg (by dsimp only [freq]; linarith [φ.rOut_pos])
          linarith [φ.rIn_lt_rOut, φ.rIn_pos]
        have hχ0 : χ (ξ - freq) = 0 :=
          Function.notMem_support.1 (by
            rw [χ.support_eq]
            exact fun hb ↦ not_lt.2 hfar (mem_ball_zero_iff.1 hb))
        simp [hχ0]
      · have hφ0 : φ.inhomogeneousLittlewoodPaley 0 ξ = 0 :=
          φ.inhomogeneousLittlewoodPaley_eq_zero_of_le_norm (by simpa using (not_le.1 hle).le)
        simp [hφ0]
    rw [hsmul, FourierTransform.fourierInv_zero, map_zero]
  refine ⟨g, hg_mem, M, f, f, hM, hg_lip, hΔ0_f, ?_⟩
  rw [hΔ0_gf, zero_sub, neg_ne_zero, hgf_distr]
  intro hzero
  have hae : (gfs : ℝ → ℂ) =ᵐ[volume] (0 : ℝ → ℂ) :=
    (Lp.ae_eq_of_toTemperedDistribution_apply_eq (0 : Lp ℂ ∞ volume)
      gfs.integrable.locallyIntegrable fun η ↦ by
        rw [Lp.toTemperedDistribution_zero, _root_.zero_apply]
        have := congrArg (fun T : 𝓢'(ℝ, ℂ) ↦ T η) hzero
        simpa [SchwartzMap.toTemperedDistributionCLM_apply_apply] using this.symm).symm.trans
      (Lp.coeFn_zero ℂ ∞ volume)
  have h0 := congrFun ((gfs.continuous.ae_eq_iff_eq volume continuous_zero).1 hae) 0
  rw [hgfs_coe 0] at h0
  have hg0 : g 0 = 1 := by simp [g]
  rw [hg0, one_mul] at h0
  exact hfs0_ne h0

end KernelCommutator

/-! ### 2. Band-Limited Lipschitz Regularity and High-Pass Reverse Bernstein -/

section BandLimitedLipschitz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Fixed radial bump equal to `1` on `closedBall 0 2` and supported in `ball 0 3`. -/
private def smoothBump : ContDiffBump (0 : E) := ⟨2, 3, two_pos, by norm_num⟩

/-- Scaled smooth frequency cutoff `ξ ↦ smoothBump (R⁻¹ • ξ)` as a Schwartz function. -/
private def smoothCutoff {R : ℝ} (hR : 0 < R) : 𝓢(E, ℂ) :=
  (((smoothBump (E := E)).hasCompactSupport.comp_smul (inv_ne_zero hR.ne')).comp_left
    Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp
      ((smoothBump (E := E)).contDiff.comp (contDiff_const_smul R⁻¹)))

omit [MeasurableSpace E] [BorelSpace E] in
private theorem coe_smoothCutoff {R : ℝ} (hR : 0 < R) (ξ : E) :
    smoothCutoff (E := E) hR ξ = ((smoothBump (E := E)) (R⁻¹ • ξ) : ℂ) := rfl

omit [MeasurableSpace E] [BorelSpace E] in
private theorem tsupport_smoothCutoff_sub_one_subset {R : ℝ} (hR : 0 < R) :
    tsupport (⇑(smoothCutoff (E := E) hR) - 1) ⊆ (closedBall 0 R)ᶜ := by
  have hsupp : Function.support (⇑(smoothCutoff (E := E) hR) - 1) ⊆ (ball 0 (2 * R))ᶜ := by
    intro ξ hξ hball
    apply hξ
    have hmem : R⁻¹ • ξ ∈ closedBall (0 : E) 2 := by
      rw [mem_ball_zero_iff] at hball
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR,
        inv_mul_le_iff₀ hR]
      linarith
    simp [coe_smoothCutoff, (smoothBump (E := E)).one_of_mem_closedBall hmem]
  exact (closure_minimal hsupp isOpen_ball.isClosed_compl).trans
    (Set.compl_subset_compl.2 (closedBall_subset_ball (by linarith)))

private theorem ae_norm_le_norm_linfty {F : Type*} [NormedAddCommGroup F]
    (h : Lp F ∞ (volume : Measure E)) :
    ∀ᵐ z ∂(volume : Measure E), ‖(h : E → F) z‖ ≤ ‖h‖ := by
  have h1 : ∀ᵐ z ∂(volume : Measure E), ‖(h : E → F) z‖ₑ ≤ eLpNorm h ∞ volume := by
    rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable h)]
    exact ae_le_eLpNormEssSup
  refine h1.mono fun z hz ↦ ?_
  rw [Lp.norm_def, ← toReal_eNorm]
  exact ENNReal.toReal_mono (Lp.eLpNorm_lt_top h).ne hz

private theorem norm_schwartz_conv_linfty_le (K : 𝓢(E, ℂ))
    (h : Lp ℂ ∞ (volume : Measure E)) (w : E) :
    ‖((K : E → ℂ) ⋆[ContinuousLinearMap.lsmul ℂ ℂ, volume] (h : E → ℂ)) w‖ ≤
      (∫ u : E, ‖K u‖) * ‖h‖ := by
  rw [convolution_eq_swap]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  calc ‖∫ z : E, K (w - z) * (h : E → ℂ) z‖
      ≤ ∫ z : E, ‖K (w - z) * (h : E → ℂ) z‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ z : E, ‖K (w - z)‖ * ‖h‖ := by
        refine integral_mono_ae (K.integrable_sub_smul le_top (Lp.memLp h) w).norm
          ((K.integrable.norm.comp_sub_left w).mul_const ‖h‖) ?_
        filter_upwards [ae_norm_le_norm_linfty h] with z hz
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left hz (norm_nonneg _)
    _ = (∫ u : E, ‖K u‖) * ‖h‖ := by
        rw [integral_mul_const, integral_sub_left_eq_self (fun u : E ↦ ‖K u‖) volume w]

private theorem schwartz_conv_linfty_sub_eq {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (K : 𝓢(E, ℂ)) (h : Lp ℂ ∞ (volume : Measure E)) (x y : E) :
    ((K : E → ℂ) ⋆[ContinuousLinearMap.lsmul ℂ ℂ, volume] (h : E → ℂ)) x -
        ((K : E → ℂ) ⋆[ContinuousLinearMap.lsmul ℂ ℂ, volume] (h : E → ℂ)) y =
      ∫ t in Ioc (0 : ℝ) 1, ∑ m : ι,
        (⟪b m, x - y⟫ : ℂ) *
          (((∂_{b m} K : 𝓢(E, ℂ)) : E → ℂ) ⋆[ContinuousLinearMap.lsmul ℂ ℂ, volume]
            (h : E → ℂ)) (y + t • (x - y)) := by
  let Φ : ℝ → E → ℂ := fun t z ↦
    (∑ m : ι, (⟪b m, x - y⟫ : ℂ) * (∂_{b m} K : 𝓢(E, ℂ)) (y + t • (x - y) - z)) *
      (h : E → ℂ) z
  have hftc (z : E) : K (x - z) - K (y - z) =
      ∫ t in Ioc (0 : ℝ) 1,
        ∑ m : ι, (⟪b m, x - y⟫ : ℂ) * (∂_{b m} K : 𝓢(E, ℂ)) (y + t • (x - y) - z) := by
    let γ : ℝ → E := fun t ↦ y + t • (x - y) - z
    have hderiv (t : ℝ) : HasDerivAt (fun s : ℝ ↦ K (γ s))
        (∑ m : ι, (⟪b m, x - y⟫ : ℂ) * (∂_{b m} K : 𝓢(E, ℂ)) (γ t)) t := by
      have hγ : HasDerivAt γ (x - y) t := by
        simpa [γ] using (((hasDerivAt_id t).smul_const (x - y)).const_add y).sub_const z
      have hK : HasFDerivAt (K : E → ℂ) (fderiv ℝ (K : E → ℂ) (γ t)) (γ t) :=
        ((K.smooth ⊤).differentiable (by simp)).differentiableAt.hasFDerivAt
      have hcomp := hK.comp_hasDerivAt t hγ
      refine hcomp.congr_deriv ?_
      have hrepr : ∑ m : ι, ⟪b m, x - y⟫ • b m = x - y := b.sum_repr' (x - y)
      conv_lhs => rw [← hrepr, map_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [map_smul, Complex.real_smul, ← SchwartzMap.lineDerivOp_apply_eq_fderiv]
    have hcont : Continuous (fun t : ℝ ↦
        ∑ m : ι, (⟪b m, x - y⟫ : ℂ) * (∂_{b m} K : 𝓢(E, ℂ)) (γ t)) :=
      continuous_finsetSum _ fun m _ ↦ continuous_const.mul
        ((∂_{b m} K : 𝓢(E, ℂ)).continuous.comp
          ((continuous_const.add (continuous_id.smul continuous_const)).sub continuous_const))
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
      (fun t _ ↦ hderiv t) (hcont.intervalIntegrable 0 1)
    rw [intervalIntegral.integral_of_le zero_le_one] at h1
    simpa [γ] using h1.symm
  have hΦ_meas : AEStronglyMeasurable (Function.uncurry Φ)
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod volume) := by
    have h1 : Continuous (fun p : ℝ × E ↦
        ∑ m : ι, (⟪b m, x - y⟫ : ℂ) * (∂_{b m} K : 𝓢(E, ℂ)) (y + p.1 • (x - y) - p.2)) :=
      continuous_finsetSum _ fun m _ ↦ continuous_const.mul
        ((∂_{b m} K : 𝓢(E, ℂ)).continuous.comp
          ((continuous_const.add (continuous_fst.smul continuous_const)).sub continuous_snd))
    exact h1.aestronglyMeasurable.mul (Lp.aestronglyMeasurable h).comp_snd
  have hΦ_int_t (t : ℝ) : Integrable (Φ t) volume := by
    have hrew : Φ t = fun z ↦ ∑ m : ι, (⟪b m, x - y⟫ : ℂ) *
        ((∂_{b m} K : 𝓢(E, ℂ)) (y + t • (x - y) - z) • (h : E → ℂ) z) := by
      ext z; simp [Φ, Finset.sum_mul, mul_assoc]
    rw [hrew]
    exact integrable_finsetSum _ fun m _ ↦
      ((∂_{b m} K : 𝓢(E, ℂ)).integrable_sub_smul le_top (Lp.memLp h) (y + t • (x - y))).const_mul _
  set B : ℝ := (∑ m : ι, |⟪b m, x - y⟫| * ∫ u : E, ‖(∂_{b m} K : 𝓢(E, ℂ)) u‖) * ‖h‖
  have hΦ_prod : Integrable (Function.uncurry Φ)
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod volume) := by
    rw [integrable_prod_iff hΦ_meas]
    refine ⟨.of_forall hΦ_int_t, ?_⟩
    have hnorm_meas : AEStronglyMeasurable (fun t : ℝ ↦ ∫ z : E, ‖Φ t z‖)
        (volume.restrict (Ioc (0 : ℝ) 1)) :=
      hΦ_meas.norm.integral_prod_right'
    refine (integrable_const B).mono' hnorm_meas (.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have hdom : Integrable (fun z : E ↦
        (∑ m : ι, |⟪b m, x - y⟫| * ‖(∂_{b m} K : 𝓢(E, ℂ)) (y + t • (x - y) - z)‖) * ‖h‖)
        volume :=
      (integrable_finsetSum _ fun m _ ↦
        ((∂_{b m} K : 𝓢(E, ℂ)).integrable.norm.comp_sub_left _).const_mul _).mul_const _
    calc ∫ z : E, ‖Φ t z‖
        ≤ ∫ z : E, (∑ m : ι, |⟪b m, x - y⟫| *
            ‖(∂_{b m} K : 𝓢(E, ℂ)) (y + t • (x - y) - z)‖) * ‖h‖ := by
          refine integral_mono_ae (hΦ_int_t t).norm hdom ?_
          filter_upwards [ae_norm_le_norm_linfty h] with z hz
          dsimp only [Φ]
          rw [norm_mul]
          refine mul_le_mul ((norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)) hz
            (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ by positivity)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ = B := by
          rw [integral_mul_const, integral_finsetSum _ fun m _ ↦
            ((∂_{b m} K : 𝓢(E, ℂ)).integrable.norm.comp_sub_left _).const_mul _]
          congr 1
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [integral_const_mul, integral_sub_left_eq_self (fun u : E ↦ ‖(∂_{b m} K : 𝓢(E, ℂ)) u‖)]
  calc ((K : E → ℂ) ⋆[ContinuousLinearMap.lsmul ℂ ℂ, volume] (h : E → ℂ)) x -
        ((K : E → ℂ) ⋆[ContinuousLinearMap.lsmul ℂ ℂ, volume] (h : E → ℂ)) y
      = ∫ z : E, (K (x - z) - K (y - z)) * (h : E → ℂ) z := by
        rw [convolution_eq_swap, convolution_eq_swap]
        simp only [ContinuousLinearMap.lsmul_apply]
        rw [← integral_sub (K.integrable_sub_smul le_top (Lp.memLp h) x)
          (K.integrable_sub_smul le_top (Lp.memLp h) y)]
        refine integral_congr_ae (.of_forall fun z ↦ ?_)
        simp only [smul_eq_mul]; ring
    _ = ∫ z : E, ∫ t in Ioc (0 : ℝ) 1, Φ t z := by
        refine integral_congr_ae (.of_forall fun z ↦ ?_)
        dsimp only [Φ]
        rw [hftc z, ← integral_mul_const]
    _ = ∫ t in Ioc (0 : ℝ) 1, ∫ z : E, Φ t z := (integral_integral_swap hΦ_prod).symm
    _ = ∫ t in Ioc (0 : ℝ) 1, ∑ m : ι, (⟪b m, x - y⟫ : ℂ) *
          (((∂_{b m} K : 𝓢(E, ℂ)) : E → ℂ) ⋆[ContinuousLinearMap.lsmul ℂ ℂ, volume]
            (h : E → ℂ)) (y + t • (x - y)) := by
        refine integral_congr_ae (.of_forall fun t ↦ ?_)
        have hrew : Φ t = fun z ↦ ∑ m : ι, (⟪b m, x - y⟫ : ℂ) *
            ((∂_{b m} K : 𝓢(E, ℂ)) (y + t • (x - y) - z) • (h : E → ℂ) z) := by
          ext z; simp [Φ, Finset.sum_mul, mul_assoc]
        dsimp only
        rw [hrew, integral_finsetSum _ fun m _ ↦
          ((∂_{b m} K : 𝓢(E, ℂ)).integrable_sub_smul le_top (Lp.memLp h) _).const_mul _]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [integral_const_mul, convolution_eq_swap]
        simp only [ContinuousLinearMap.lsmul_apply]

private theorem continuous_schwartz_conv_linfty (K : 𝓢(E, ℂ))
    (h : Lp ℂ ∞ (volume : Measure E)) :
    Continuous ((K : E → ℂ) ⋆[ContinuousLinearMap.lsmul ℂ ℂ, volume] (h : E → ℂ)) := by
  let b := stdOrthonormalBasis ℝ E
  set M : ℝ := (∑ m : Fin (finrank ℝ E), (∫ u : E, ‖(∂_{b m} K : 𝓢(E, ℂ)) u‖) * ‖h‖)
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (integral_nonneg fun _ ↦ norm_nonneg _) (norm_nonneg _)
  refine (LipschitzWith.of_dist_le_mul (K := ⟨M, hM⟩) fun x y ↦ ?_).continuous
  rw [dist_eq_norm, dist_eq_norm, schwartz_conv_linfty_sub_eq b K h x y]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc ∫ t in Ioc (0 : ℝ) 1, ‖∑ m, (⟪b m, x - y⟫ : ℂ) *
          (((∂_{b m} K : 𝓢(E, ℂ)) : E → ℂ) ⋆[ContinuousLinearMap.lsmul ℂ ℂ, volume]
            (h : E → ℂ)) (y + t • (x - y))‖
      ≤ ∫ _t in Ioc (0 : ℝ) 1, M * ‖x - y‖ := by
        refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) (integrable_const _)
          (.of_forall fun t ↦ ?_)
        refine (norm_sum_le _ _).trans ?_
        calc ∑ m, ‖(⟪b m, x - y⟫ : ℂ) *
                (((∂_{b m} K : 𝓢(E, ℂ)) : E → ℂ) ⋆[ContinuousLinearMap.lsmul ℂ ℂ, volume]
                  (h : E → ℂ)) (y + t • (x - y))‖
            ≤ ∑ m, ‖x - y‖ * ((∫ u : E, ‖(∂_{b m} K : 𝓢(E, ℂ)) u‖) * ‖h‖) := by
              refine Finset.sum_le_sum fun m _ ↦ ?_
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              have hcs : |⟪b m, x - y⟫| ≤ ‖x - y‖ := by
                simpa [b.norm_eq_one m] using abs_real_inner_le_norm (b m) (x - y)
              exact mul_le_mul hcs (norm_schwartz_conv_linfty_le _ h _) (norm_nonneg _)
                (norm_nonneg _)
          _ = M * ‖x - y‖ := by rw [← Finset.mul_sum, mul_comm]
    _ = M * ‖x - y‖ := by simp [Measure.real, Real.volume_Ioc]

/-- **Scale-invariant Lipschitz representative for band-limited `L^∞` functions.**
If `h ∈ L^∞(E; ℂ)` has spectrum in `closedBall 0 R` (`R > 0`) and distributional derivatives
`∂_{b m} h = g m ∈ L^∞(E; ℂ)`, then `h` admits a Lipschitz representative `h̃ =ᵐ h` with Lipschitz
constant `C * ∑ m, ‖g m‖`, where `C ≥ 0` depends only on `E` (independent of `R`). -/
theorem exists_lipschitz_rep_of_isVanishingOn_fourier {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {R : ℝ}, 0 < R →
      ∀ (h : Lp ℂ ∞ (volume : Measure E)) (g : ι → Lp ℂ ∞ (volume : Measure E)),
      IsVanishingOn (𝓕 (h : 𝓢'(E, ℂ)) : 𝓢'(E, ℂ)) (closedBall 0 R)ᶜ →
      (∀ m : ι, ∂_{b m} (h : 𝓢'(E, ℂ)) = (g m : 𝓢'(E, ℂ))) →
      ∃ hRep : E → ℂ, ∃ hhRep : MemLp hRep ∞ volume,
        hhRep.toLp hRep = h ∧
        ∀ x y : E, ‖hRep x - hRep y‖ ≤ C * (∑ m : ι, ‖g m‖) * ‖x - y‖ := by
  set C : ℝ := ∫ u : E, ‖𝓕⁻ (smoothCutoff (E := E) one_pos : E → ℂ) u‖
  refine ⟨C, integral_nonneg fun _ ↦ norm_nonneg _, fun {R} hR h g hvan hderiv ↦ ?_⟩
  set χ : 𝓢(E, ℂ) := smoothCutoff hR
  set K : 𝓢(E, ℂ) := 𝓕⁻ χ
  have hK_norm : ∫ u : E, ‖K u‖ = C := by
    have hscale : (χ : E → ℂ) = fun ξ ↦ (smoothCutoff (E := E) one_pos : E → ℂ) (R⁻¹ • ξ) := by
      ext ξ; simp [χ, coe_smoothCutoff]
    rw [show (K : E → ℂ) = 𝓕⁻ (χ : E → ℂ) from SchwartzMap.fourierInv_coe χ, hscale]
    exact TauCeti.integral_norm_fourierInv_comp_smul _ (inv_ne_zero hR.ne')
  obtain ⟨h₁, hh₁_dist, hh₁_ae, -⟩ :=
    exists_fourierMultiplierCLM_toTemperedDistribution_eq χ h (q := ∞) (r := 1) le_rfl
      (by rw [inv_one, add_comm])
  have hh₁_eq : h = h₁ := LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot <| by
    rw [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply,
      Lp.toTemperedDistributionCLM_apply, ← hh₁_dist,
      fourierMultiplierCLM_eq_self_of_isVanishingOn hvan χ.hasTemperateGrowth
        (tsupport_smoothCutoff_sub_one_subset hR)]
  set hRep : E → ℂ := (K : E → ℂ) ⋆[ContinuousLinearMap.lsmul ℂ ℂ, volume] (h : E → ℂ)
  have hhRep_ae : (h : E → ℂ) =ᵐ[volume] hRep := by
    rw [hh₁_eq]
    simpa only [hRep, K, SchwartzMap.fourierInv_coe] using hh₁_ae
  have hhRep_mem : MemLp hRep ∞ volume := (Lp.memLp h).ae_eq hhRep_ae
  have hhRep_toLp : hhRep_mem.toLp hRep = h :=
    Lp.ext (hhRep_mem.coeFn_toLp.trans hhRep_ae.symm)
  have hderiv_conv (m : ι) (w : E) :
      (((∂_{b m} K : 𝓢(E, ℂ)) : E → ℂ) ⋆[ContinuousLinearMap.lsmul ℂ ℂ, volume] (h : E → ℂ)) w =
      ((K : E → ℂ) ⋆[ContinuousLinearMap.lsmul ℂ ℂ, volume] (g m : E → ℂ)) w := by
    let σ_m : 𝓢(E, ℂ) :=
      (2 * Real.pi * Complex.I) • SchwartzMap.smulLeftCLM ℂ (inner ℝ · (b m)) χ
    have hσ_K : 𝓕⁻ σ_m = ∂_{b m} K := (SchwartzMap.lineDerivOp_fourierInv_eq χ (b m)).symm
    obtain ⟨u₁, hu₁_dist, hu₁_ae, -⟩ :=
      exists_fourierMultiplierCLM_toTemperedDistribution_eq σ_m h (q := ∞) (r := 1) le_rfl
        (by rw [inv_one, add_comm])
    obtain ⟨u₂, hu₂_dist, hu₂_ae, -⟩ :=
      exists_fourierMultiplierCLM_toTemperedDistribution_eq χ (g m) (q := ∞) (r := 1) le_rfl
        (by rw [inv_one, add_comm])
    have hu₁_eq : (u₁ : 𝓢'(E, ℂ)) = (g m : 𝓢'(E, ℂ)) := by
      rw [← hu₁_dist, ← hderiv m]
      have hinner : (fun ξ : E ↦ ((inner ℝ ξ (b m) : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
      have hσ_coe : (σ_m : E → ℂ) =
          (2 * Real.pi * Complex.I) • ((χ : E → ℂ) * fun ξ ↦ ((inner ℝ ξ (b m) : ℝ) : ℂ)) := by
        ext ξ
        simp [σ_m, SchwartzMap.smulLeftCLM_apply_apply (g := (inner ℝ · (b m))) (by fun_prop),
          mul_comm]
      rw [hσ_coe, fourierMultiplierCLM_smul (χ.hasTemperateGrowth.mul hinner),
        _root_.smul_apply, ← fourierMultiplierCLM_fourierMultiplierCLM_apply χ.hasTemperateGrowth
          hinner, ← lineDeriv_eq_fourierMultiplierCLM,
        fourierMultiplierCLM_eq_self_of_isVanishingOn hvan χ.hasTemperateGrowth
          (tsupport_smoothCutoff_sub_one_subset hR)]
    have hu₂_eq : (u₂ : 𝓢'(E, ℂ)) = (g m : 𝓢'(E, ℂ)) := by
      rw [← hu₂_dist]
      have hgvan : IsVanishingOn (𝓕 (g m : 𝓢'(E, ℂ)) : 𝓢'(E, ℂ)) (closedBall 0 R)ᶜ := by
        rw [← hderiv m]
        simpa using isVanishingOn_fourier_iteratedLineDerivOp hvan (fun _ : Fin 1 ↦ b m)
      exact fourierMultiplierCLM_eq_self_of_isVanishingOn hgvan χ.hasTemperateGrowth
        (tsupport_smoothCutoff_sub_one_subset hR)
    have hu_eq : u₁ = u₂ := LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot <| by
      rw [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply,
        Lp.toTemperedDistributionCLM_apply, hu₁_eq, hu₂_eq]
    have hae : (((∂_{b m} K : 𝓢(E, ℂ)) : E → ℂ) ⋆[ContinuousLinearMap.lsmul ℂ ℂ, volume]
        (h : E → ℂ)) =ᵐ[volume]
        ((K : E → ℂ) ⋆[ContinuousLinearMap.lsmul ℂ ℂ, volume] (g m : E → ℂ)) := by
      rw [← hσ_K, SchwartzMap.fourierInv_coe, show (K : E → ℂ) = 𝓕⁻ (χ : E → ℂ) from
        SchwartzMap.fourierInv_coe χ]
      exact hu₁_ae.symm.trans (hu_eq ▸ hu₂_ae)
    exact congrFun (((continuous_schwartz_conv_linfty (∂_{b m} K) h).ae_eq_iff_eq volume
      (continuous_schwartz_conv_linfty K (g m))).1 hae) w
  refine ⟨hRep, hhRep_mem, hhRep_toLp, fun x y ↦ ?_⟩
  dsimp only [hRep]
  rw [schwartz_conv_linfty_sub_eq b K h x y]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc ∫ t in Ioc (0 : ℝ) 1, ‖∑ m : ι, (⟪b m, x - y⟫ : ℂ) *
          (((∂_{b m} K : 𝓢(E, ℂ)) : E → ℂ) ⋆[ContinuousLinearMap.lsmul ℂ ℂ, volume]
            (h : E → ℂ)) (y + t • (x - y))‖
      ≤ ∫ _t in Ioc (0 : ℝ) 1, C * (∑ m : ι, ‖g m‖) * ‖x - y‖ := by
        refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) (integrable_const _)
          (.of_forall fun t ↦ ?_)
        refine (norm_sum_le _ _).trans ?_
        calc ∑ m : ι, ‖(⟪b m, x - y⟫ : ℂ) *
                (((∂_{b m} K : 𝓢(E, ℂ)) : E → ℂ) ⋆[ContinuousLinearMap.lsmul ℂ ℂ, volume]
                  (h : E → ℂ)) (y + t • (x - y))‖
            ≤ ∑ m : ι, ‖x - y‖ * (C * ‖g m‖) := by
              refine Finset.sum_le_sum fun m _ ↦ ?_
              rw [hderiv_conv m, norm_mul, Complex.norm_real, Real.norm_eq_abs]
              have hcs : |⟪b m, x - y⟫| ≤ ‖x - y‖ := by
                simpa [b.norm_eq_one m] using abs_real_inner_le_norm (b m) (x - y)
              exact mul_le_mul hcs ((norm_schwartz_conv_linfty_le K (g m) _).trans_eq
                (by rw [hK_norm])) (norm_nonneg _) (norm_nonneg _)
          _ = C * (∑ m : ι, ‖g m‖) * ‖x - y‖ := by
              rw [← Finset.mul_sum, ← Finset.mul_sum]; ring
    _ = C * (∑ m : ι, ‖g m‖) * ‖x - y‖ := by simp [Measure.real, Real.volume_Ioc]

/-- **High-pass reverse Bernstein bound on `BesovSpace`.**
Subtracting the zeroth Littlewood–Paley block `truncation ... 1 a` removes constants and places
every dyadic block `Δ_k (a - Δ_0 a)` (including `k = 0`) in an annulus, so
`‖a - Δ_0 a‖_{B^{σ + 1}_{p, 1}} ≤ C * ∑ k, ‖∂_{b k} a‖_{B^σ_{p, 1}}`. -/
theorem exists_norm_sub_truncation_one_le {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (φ : ContDiffBump (0 : E)) (σ : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : BesovSpace ℂ φ (σ + 1) p 1,
      ‖a - truncation ℂ φ (σ + 1) (σ + 1) p 1 1 1 a‖ ≤
        C * ∑ k : ι, ‖lineDerivOpCLM ℂ φ (σ + 1) p 1 (b k) a‖ := by
  have hrIn : 0 < φ.rIn := φ.rIn_pos
  set B : ℝ := 2 * φ.rOut / φ.rIn
  obtain ⟨Crev, hCrev, hrev⟩ := b.exists_norm_le_div_mul_sum_norm_of_lineDerivOp_eq (F := ℂ) B
  obtain ⟨Ctr, hCtr, htr⟩ := exists_norm_truncation_le (E := E) ℂ φ
  set C : ℝ := (2 * Crev / φ.rIn) * (1 + Ctr)
  refine ⟨C, by positivity, fun a ↦ ?_⟩
  set a' : BesovSpace ℂ φ (σ + 1) p 1 := a - truncation ℂ φ (σ + 1) (σ + 1) p 1 1 1 a
  set da' : ι → BesovSpace ℂ φ σ p 1 := fun k ↦
    copyEquiv ℂ φ p 1 (add_sub_cancel_right σ 1) (lineDerivOpCLM ℂ φ (σ + 1) p 1 (b k) a')
  have hblk_le (j : ℕ) : (2 : ℝ) ^ ((σ + 1) * j) * ‖a'.block j‖ ≤
      (2 * Crev / φ.rIn) * ∑ k : ι, (2 : ℝ) ^ (σ * j) * ‖(da' k).block j‖ := by
    have hderiv (k : ι) : ∂_{b k} (a'.block j : 𝓢'(E, ℂ)) = ((da' k).block j : 𝓢'(E, ℂ)) := by
      dsimp only [da']
      rw [copyEquiv_apply, block_copy, coe_block_lineDerivOpCLM]
    rcases j with _ | j
    · simp only [Nat.cast_zero, mul_zero, Real.rpow_zero, one_mul]
      have hvan0 : IsVanishingOn (𝓕 (a'.block 0 : 𝓢'(E, ℂ)) : 𝓢'(E, ℂ))
          (ball 0 φ.rIn ∪ (closedBall 0 (B * φ.rIn))ᶜ) := by
        have ha'0 : (a'.block 0 : 𝓢'(E, ℂ)) =
            TemperedDistribution.fourierMultiplierCLM ℂ
              (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley 0 ξ : ℂ) *
                (1 - (φ.inhomogeneousLittlewoodPaley 0 ξ : ℂ))) a.toDistr := by
          rw [coe_block, toDistr_sub, toDistr_truncation, Finset.range_one, Finset.sum_singleton,
            map_sub, littlewoodPaleyBlock_apply, littlewoodPaleyBlock_apply,
            TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply
              (φ.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley 0)
              (φ.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley 0)]
          have htg := φ.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley 0
          have htg1 : (fun ξ : E ↦
              (1 : ℂ) - (φ.inhomogeneousLittlewoodPaley 0 ξ : ℂ)).HasTemperateGrowth :=
            (Function.HasTemperateGrowth.const (1 : ℂ)).sub htg
          have h1 : (fun ξ : E ↦ (φ.inhomogeneousLittlewoodPaley 0 ξ : ℂ)) =
              (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley 0 ξ : ℂ)) *
                (fun ξ ↦ (1 : ℂ) - (φ.inhomogeneousLittlewoodPaley 0 ξ : ℂ)) +
              (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley 0 ξ : ℂ)) *
                (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley 0 ξ : ℂ)) := by
            ext ξ; simp only [Pi.add_apply, Pi.mul_apply]; ring
          have hadd :=
            TemperedDistribution.fourierMultiplierCLM_add (F := ℂ) (htg.mul htg1) (htg.mul htg)
          have happ := congrArg (fun T : 𝓢'(E, ℂ) →L[ℂ] 𝓢'(E, ℂ) ↦ T a.toDistr) hadd
          change (TemperedDistribution.fourierMultiplierCLM ℂ (_ + _) a.toDistr) = _ at happ
          rw [← h1, _root_.add_apply] at happ
          exact sub_eq_of_eq_add happ
        rw [ha'0]
        refine isVanishingOn_fourier_fourierMultiplierCLM (fun ξ hξ ↦ ?_) a.toDistr
        rcases hξ with hξ | hξ
        · have hφ1 : φ.inhomogeneousLittlewoodPaley 0 ξ = 1 := by
            simpa using φ.one_of_mem_closedBall (ball_subset_closedBall hξ)
          simp [hφ1]
        · have hBφ : B * φ.rIn = 2 * φ.rOut := by dsimp only [B]; field_simp [hrIn.ne']
          rw [hBφ] at hξ
          have hlt : 2 * φ.rOut < ‖ξ‖ := not_le.1 (mt mem_closedBall_zero_iff.2 hξ)
          have hφ0 : φ.inhomogeneousLittlewoodPaley 0 ξ = 0 :=
            φ.inhomogeneousLittlewoodPaley_eq_zero_of_le_norm (by linarith [φ.rOut_pos])
          simp [hφ0]
      have h0 := hrev hrIn (a'.block 0) (fun k ↦ (da' k).block 0) hvan0 hderiv
      refine h0.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
      rw [div_le_div_iff_of_pos_right hrIn]
      linarith
    · set R : ℝ := 2 ^ j * φ.rIn
      have hBR : B * R = 2 ^ (j + 1) * φ.rOut := by
        simp only [B, R, pow_succ]; field_simp [hrIn.ne']
      have hvan : IsVanishingOn (𝓕 (a'.block (j + 1) : 𝓢'(E, ℂ)) : 𝓢'(E, ℂ))
          (ball 0 R ∪ (closedBall 0 (B * R))ᶜ) := by
        rw [coe_block, hBR]
        refine (isVanishingOn_fourier_littlewoodPaleyBlock_succ φ j a'.toDistr).mono fun _ hξ ↦ ?_
        simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_sdiff] at hξ ⊢; tauto
      have h1 := hrev (mul_pos (pow_pos two_pos j) hrIn) (a'.block (j + 1))
        (fun k ↦ (da' k).block (j + 1)) hvan hderiv
      have hweight : (2 : ℝ) ^ ((σ + 1) * (j + 1 : ℕ)) =
          2 * 2 ^ j * (2 : ℝ) ^ (σ * (j + 1 : ℕ)) := by
        rw [show (σ + 1) * (j + 1 : ℕ) = (1 : ℝ) + j + σ * (j + 1 : ℕ) by push_cast; ring,
          Real.rpow_add two_pos, Real.rpow_add two_pos, Real.rpow_one, Real.rpow_natCast]
      calc (2 : ℝ) ^ ((σ + 1) * (j + 1 : ℕ)) * ‖a'.block (j + 1)‖
          ≤ 2 * 2 ^ j * (2 : ℝ) ^ (σ * (j + 1 : ℕ)) *
              (Crev / R * ∑ k : ι, ‖(da' k).block (j + 1)‖) := by
            rw [hweight]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 2 * Crev / φ.rIn * ∑ k : ι, (2 : ℝ) ^ (σ * (j + 1 : ℕ)) * ‖(da' k).block (j + 1)‖ := by
            rw [← Finset.mul_sum]
            have h2j : (2 : ℝ) ^ j ≠ 0 := pow_ne_zero j two_ne_zero
            simp only [R]; field_simp [hrIn.ne', h2j]
  have ha'_le : ‖a'‖ ≤ (2 * Crev / φ.rIn) * ∑ k : ι, ‖da' k‖ := by
    let ak : ι → lp (fun _ : ℕ ↦ ℝ) 1 := fun k ↦
      ⟨fun j ↦ ‖(da' k).weightedBlocks j‖, (lp.memℓp _).norm⟩
    have hak_le (k : ι) : ‖ak k‖ ≤ ‖da' k‖ := BesovSpace.norm_abs_weightedBlocks_le (da' k)
    rw [← norm_weightedBlocks]
    calc ‖a'.weightedBlocks‖
        ≤ ‖(2 * Crev / φ.rIn) • ∑ k : ι, ak k‖ := lp.norm_mono one_ne_zero fun j ↦ by
          have hrhs : ((2 * Crev / φ.rIn) • ∑ k : ι, ak k) j =
              (2 * Crev / φ.rIn) * ∑ k : ι, (2 : ℝ) ^ (σ * j) * ‖(da' k).block j‖ := by
            rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.coeFn_sum, Finset.sum_apply]
            congr 1; exact Finset.sum_congr rfl fun k _ ↦ norm_weightedBlocks_apply (da' k) j
          rw [norm_weightedBlocks_apply, hrhs, Real.norm_of_nonneg (by positivity)]
          exact hblk_le j
      _ = (2 * Crev / φ.rIn) * ‖∑ k : ι, ak k‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      _ ≤ (2 * Crev / φ.rIn) * ∑ k : ι, ‖da' k‖ :=
          mul_le_mul_of_nonneg_left
            ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ hak_le k)) (by positivity)
  have hda'_le (k : ι) : ‖da' k‖ ≤ (1 + Ctr) * ‖lineDerivOpCLM ℂ φ (σ + 1) p 1 (b k) a‖ := by
    set d_k : BesovSpace ℂ φ σ p 1 :=
      copyEquiv ℂ φ p 1 (add_sub_cancel_right σ 1) (lineDerivOpCLM ℂ φ (σ + 1) p 1 (b k) a)
    have hdk_eq : da' k = d_k - truncation ℂ φ σ σ p 1 1 1 d_k := by
      refine ext ?_
      dsimp only [da', d_k, a']
      rw [toDistr_sub, toDistr_truncation, Finset.range_one, Finset.sum_singleton,
        toDistr_copyEquiv, toDistr_lineDerivOpCLM, toDistr_sub, toDistr_truncation,
        Finset.range_one, Finset.sum_singleton, sub_eq_add_neg, LineDeriv.lineDerivOp_add,
        LineDeriv.lineDerivOp_neg, ← sub_eq_add_neg, toDistr_copyEquiv,
        toDistr_lineDerivOpCLM, lineDeriv_eq_fourierMultiplierCLM (m := b k),
        lineDeriv_eq_fourierMultiplierCLM (m := b k), map_smul,
        littlewoodPaleyBlock_fourierMultiplierCLM_comm φ (by fun_prop) 0 a.toDistr]
    rw [hdk_eq]
    calc ‖d_k - truncation ℂ φ σ σ p 1 1 1 d_k‖
        ≤ ‖d_k‖ + ‖truncation ℂ φ σ σ p 1 1 1 d_k‖ := norm_sub_le _ _
      _ ≤ ‖d_k‖ + Ctr * ‖d_k‖ := add_le_add le_rfl (htr 1 d_k)
      _ = (1 + Ctr) * ‖lineDerivOpCLM ℂ φ (σ + 1) p 1 (b k) a‖ := by
          dsimp only [d_k]; rw [copyEquiv_apply, norm_copy]; ring
  calc ‖a'‖ ≤ (2 * Crev / φ.rIn) * ∑ k : ι, ‖da' k‖ := ha'_le
    _ ≤ (2 * Crev / φ.rIn) * ∑ k : ι, (1 + Ctr) * ‖lineDerivOpCLM ℂ φ (σ + 1) p 1 (b k) a‖ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hda'_le k) (by positivity)
    _ = C * ∑ k : ι, ‖lineDerivOpCLM ℂ φ (σ + 1) p 1 (b k) a‖ := by
        rw [← Finset.mul_sum]; dsimp only [C]; ring

end BandLimitedLipschitz

/-! ### 3. Shared Weighted-`ℓ¹` and Dyadic Block Auxiliary Lemmas -/

section SharedHelpers

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- Weighted-`ℓ¹` summability of the dyadic block norms of `u ∈ B^s_{p, 1}(E; F)`. -/
theorem summable_rpow_mul_norm_block_one {φ : ContDiffBump (0 : E)} {s : ℝ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (u : BesovSpace F φ s p 1) :
    Summable (fun k : ℕ ↦ (2 : ℝ) ^ (s * k) * ‖u.block k‖) := by
  have hmem := (memℓp_gen_iff (by simp : (0 : ℝ) < (1 : ℝ≥0∞).toReal)).1 (lp.memℓp u.weightedBlocks)
  simpa only [ENNReal.toReal_one, Real.rpow_one, norm_weightedBlocks_apply] using hmem

/-- Exact `tsum` identity for the `B^s_{p, 1}(E; F)` norm. -/
theorem tsum_rpow_mul_norm_block_one {φ : ContDiffBump (0 : E)} {s : ℝ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (u : BesovSpace F φ s p 1) :
    ∑' k : ℕ, (2 : ℝ) ^ (s * k) * ‖u.block k‖ = ‖u‖ := by
  simpa only [ENNReal.toReal_one, Real.rpow_one, div_one] using
    (norm_eq_tsum_rpow (u := u) ENNReal.one_ne_top).symm

/-- Sliding-window `ℓ¹` summability and `2 * L` total-mass bound over `Ico (j - L) (j + L)`. -/
theorem summable_sum_Ico_and_tsum_le {b : ℕ → ℝ} (hb_nn : ∀ k, 0 ≤ b k)
    (hb_sum : Summable b) (L : ℕ) :
    Summable (fun j : ℕ ↦ ∑ k ∈ Finset.Ico (j - L) (j + L), b k) ∧
      (∑' j : ℕ, ∑ k ∈ Finset.Ico (j - L) (j + L), b k) ≤ (2 * L : ℝ) * ∑' k, b k := by
  have hmem_b : Memℓp b 1 := (memℓp_gen_iff (by simp : (0 : ℝ) < (1 : ℝ≥0∞).toReal)).2 <| by
    simpa [Real.norm_of_nonneg (hb_nn _)] using hb_sum
  let blp : lp (fun _ : ℕ ↦ ℝ) 1 := ⟨b, hmem_b⟩
  let win : lp (fun _ : ℕ ↦ ℝ) 1 := ⟨fun j ↦ ∑ k ∈ Finset.Ico (j - L) (j + L), b k,
    (lp.memℓp blp).sum_Ico_sub_add L⟩
  have hwin_sum : Summable (fun j : ℕ ↦ ∑ k ∈ Finset.Ico (j - L) (j + L), b k) := by
    have h1 := (memℓp_gen_iff (by simp : (0 : ℝ) < (1 : ℝ≥0∞).toReal)).1 (lp.memℓp win)
    refine h1.congr fun j ↦ ?_
    simpa only [ENNReal.toReal_one, Real.rpow_one, win] using
      Real.norm_of_nonneg (Finset.sum_nonneg fun k _ ↦ hb_nn k)
  have hwin_norm : ∑' j : ℕ, ∑ k ∈ Finset.Ico (j - L) (j + L), b k = ‖win‖ := by
    rw [lp.norm_eq_tsum_rpow (by simp : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_one, Real.rpow_one, div_one, win]
    exact tsum_congr fun j ↦ (Real.norm_of_nonneg (Finset.sum_nonneg fun k _ ↦ hb_nn k)).symm
  have hblp_norm : ‖blp‖ = ∑' k, b k := by
    rw [lp.norm_eq_tsum_rpow (by simp : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_one, Real.rpow_one, div_one, blp]
    exact tsum_congr fun k ↦ Real.norm_of_nonneg (hb_nn k)
  refine ⟨hwin_sum, ?_⟩
  rw [hwin_norm, ← hblp_norm]
  exact lp.norm_le_of_forall_eq_sum_Ico_sub_add L fun _ ↦ rfl

/-- High-frequency tail bound in `L^∞` for `a ∈ B^1_{∞, 1}(E; ℂ)`:
`‖a_∞ - ∑_{m < N} Δ_m a‖_∞ ≤ 2^{-N} ‖a‖_{B^1_{∞, 1}}`. -/
theorem norm_sub_lowPass_le_of_besov_one {φ : ContDiffBump (0 : E)}
    (a : BesovSpace ℂ φ 1 (∞ : ℝ≥0∞) 1) (a_inf : Lp ℂ (∞ : ℝ≥0∞) (volume : Measure E))
    (ha : (a_inf : 𝓢'(E, ℂ)) = a.toDistr) (N : ℕ) :
    ‖a_inf - ∑ m ∈ Finset.range N, a.block m‖ ≤ (2 : ℝ) ^ (-(N : ℝ)) * ‖a‖ := by
  have hsum_norm : Summable (fun m : ℕ ↦ ‖a.block m‖) :=
    (summable_rpow_mul_norm_block_one a).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((1 : ℝ) * m) := by
        rw [one_mul, Real.rpow_natCast]; exact one_le_pow₀ one_le_two
      simpa using mul_le_mul_of_nonneg_right h1 (norm_nonneg (a.block m))
  have hsum_lp : Summable (fun m : ℕ ↦ a.block m) := hsum_norm.of_norm
  have ha_eq : a_inf = ∑' m, a.block m :=
    LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot <| by
      rw [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply,
        Lp.toTemperedDistributionCLM_apply, ha]
      have hlim := (hsum_lp.hasSum.map (Lp.toTemperedDistributionCLM ℂ volume (∞ : ℝ≥0∞))
        (Lp.toTemperedDistributionCLM ℂ volume (∞ : ℝ≥0∞)).continuous).tendsto_sum_nat
      exact tendsto_nhds_unique (tendsto_sum_littlewoodPaleyBlock φ a.toDistr)
        (hlim.congr fun M ↦ by simp [coe_block])
  have hsub : a_inf - ∑ m ∈ Finset.range N, a.block m = ∑' m : ℕ, a.block (m + N) := by
    rw [ha_eq]; exact (eq_sub_of_add_eq' (hsum_lp.sum_add_tsum_nat_add N)).symm
  rw [hsub]
  have hshift_norm : Summable (fun m : ℕ ↦ ‖a.block (m + N)‖) :=
    hsum_norm.comp_injective (add_left_injective N)
  calc ‖∑' m : ℕ, a.block (m + N)‖
      ≤ ∑' m : ℕ, ‖a.block (m + N)‖ := norm_tsum_le_tsum_norm hshift_norm
    _ ≤ ∑' m : ℕ, (2 : ℝ) ^ (-(N : ℝ)) *
          ((2 : ℝ) ^ ((1 : ℝ) * (m + N : ℕ)) * ‖a.block (m + N)‖) := by
        refine hshift_norm.tsum_le_tsum (fun m ↦ ?_)
          (((summable_rpow_mul_norm_block_one a).comp_injective (add_left_injective N)).mul_left _)
        rw [← mul_assoc, ← Real.rpow_add two_pos]
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (-(N : ℝ) + (1 : ℝ) * (m + N : ℕ)) :=
          Real.one_le_rpow one_le_two (by push_cast; linarith)
        simpa using mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ = (2 : ℝ) ^ (-(N : ℝ)) *
          ∑' m : ℕ, (2 : ℝ) ^ ((1 : ℝ) * (m + N : ℕ)) * ‖a.block (m + N)‖ := tsum_mul_left
    _ ≤ (2 : ℝ) ^ (-(N : ℝ)) * ‖a‖ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← tsum_rpow_mul_norm_block_one a]
        have hsp := (summable_rpow_mul_norm_block_one a).sum_add_tsum_nat_add N
        linarith [Finset.sum_nonneg (s := Finset.range N) fun k _ ↦
          mul_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ ((1 : ℝ) * k)) (norm_nonneg (a.block k))]

/-- Littlewood–Paley projection `Δ_j` commutes with distributional directional derivative `∂_m`. -/
theorem littlewoodPaleyBlock_lineDerivOp_comm {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℂ G] (φ : ContDiffBump (0 : E)) (j : ℕ) (m : E) (u : 𝓢'(E, G)) :
    littlewoodPaleyBlock G φ j (∂_{m} u) = ∂_{m} (littlewoodPaleyBlock G φ j u) := by
  rw [lineDeriv_eq_fourierMultiplierCLM, lineDeriv_eq_fourierMultiplierCLM, map_smul,
    littlewoodPaleyBlock_fourierMultiplierCLM_comm φ (by fun_prop) j u]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Finite sums of tempered distributions vanishing on `U` vanish on `U`. -/
theorem isVanishingOn_finsetSum {ι G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {s : Finset ι} {T : ι → 𝓢'(E, G)} {U : Set E}
    (hT : ∀ i ∈ s, IsVanishingOn (T i : 𝓢'(E, G)) U) :
    IsVanishingOn ((∑ i ∈ s, T i : 𝓢'(E, G)) : 𝓢'(E, G)) U := by
  intro ψ hψ
  rw [FunLike.coe_sum, Finset.sum_apply]
  exact Finset.sum_eq_zero fun i hi ↦ hT i hi ψ hψ

/-- Sliding-window expansion `v.block j = ∑ k ∈ Ico (j - L) (j + L), Δ_j (v.block k)` whenever `L`
exceeds the Littlewood–Paley block orthogonality offset. -/
theorem block_eq_sum_Ico_block {φ : ContDiffBump (0 : E)} {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    {L : ℕ}
    (hL : ∀ j k, j + L ≤ k →
      (littlewoodPaleyBlock F φ j).comp (littlewoodPaleyBlock F φ k) = 0 ∧
      (littlewoodPaleyBlock F φ k).comp (littlewoodPaleyBlock F φ j) = 0)
    (v : BesovSpace F φ s p q) (j : ℕ) :
    v.block j = ∑ k ∈ Finset.Ico (j - L) (j + L),
      (Lp.toBesovSpaceCLM F φ p (v.block k)).block j := by
  refine LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot ?_
  rw [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply,
    Lp.toTemperedDistributionCLM_apply, Lp.toTemperedDistribution_sum, coe_block]
  have hlim_v := ((littlewoodPaleyBlock F φ j).continuous.tendsto _).comp
    (tendsto_sum_littlewoodPaleyBlock φ v.toDistr)
  have hev : ∀ N ≥ j + L,
      littlewoodPaleyBlock F φ j (∑ k ∈ Finset.range N, littlewoodPaleyBlock F φ k v.toDistr) =
        ∑ k ∈ Finset.Ico (j - L) (j + L),
          ((Lp.toBesovSpaceCLM F φ p (v.block k)).block j : 𝓢'(E, F)) := by
    intro N hN; rw [map_sum]
    refine (Finset.sum_subset (fun k hk ↦ Finset.mem_range.2 (by
      have := (Finset.mem_Ico.1 hk).2; omega)) fun k hk hkIco ↦ ?_).symm.trans
      (Finset.sum_congr rfl fun k _ ↦ by rw [coe_block, Lp.toDistr_toBesovSpaceCLM, coe_block])
    rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hkIco
    rcases hkIco with hk | hk
    · exact congr($((hL k j (by omega)).2) v.toDistr)
    · exact congr($((hL j k (by omega)).1) v.toDistr)
  refine tendsto_nhds_unique (hlim_v.congr' ?_) tendsto_const_nhds
  filter_upwards [eventually_ge_atTop (j + L)] with N hN; exact hev N hN

/-- Dyadic weight comparison on a sliding window `k ∈ Ico (j - L) (j + L)`:
`2^{s j} * 2^{-j} ≤ 2^{(|s - 1| + 1) L} * 2^{(s - 1) k}`. -/
theorem rpow_mul_rpow_neg_le_of_mem_Ico {s : ℝ} {L j k : ℕ}
    (hk : k ∈ Finset.Ico (j - L) (j + L)) :
    (2 : ℝ) ^ (s * j) * (2 : ℝ) ^ (-(j : ℝ)) ≤
      (2 : ℝ) ^ ((|s - 1| + 1) * L) * (2 : ℝ) ^ ((s - 1) * k) := by
  have hjk_abs : |(j : ℝ) - (k : ℝ)| ≤ (L : ℝ) := by
    have := Finset.mem_Ico.1 hk
    rw [abs_le]; constructor <;> [exact_mod_cast (by omega : -(L : ℤ) ≤ j - k);
      exact_mod_cast (by omega : (j : ℤ) - k ≤ L)]
  have hexp : (s - 1) * ((j : ℝ) - (k : ℝ)) ≤ (|s - 1| + 1) * L := by
    calc (s - 1) * ((j : ℝ) - (k : ℝ))
        ≤ |s - 1| * |(j : ℝ) - (k : ℝ)| := by rw [← abs_mul]; exact le_abs_self _
      _ ≤ |s - 1| * L := mul_le_mul_of_nonneg_left hjk_abs (abs_nonneg _)
      _ ≤ (|s - 1| + 1) * L := by nlinarith [Nat.cast_nonneg (α := ℝ) L]
  rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
  exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)

end SharedHelpers

end TauCeti.BesovSpace

end
