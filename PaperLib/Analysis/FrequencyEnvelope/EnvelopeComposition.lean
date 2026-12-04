module

public import PaperLib.Analysis.FrequencyEnvelope.ColeHopfInverse
public import PaperLib.Analysis.FrequencyEnvelope.Envelope
public import PaperLib.Analysis.FrequencyEnvelope.SobolevComposition

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp

/-!
# Frequency-Envelope Composition Estimates on `H^{σ}(ℝ)`

Building on `PaperLib.Analysis.FrequencyEnvelope.Envelope`,
`PaperLib.Analysis.FrequencyEnvelope.SmoothCompositionLipschitz`, and
`PaperLib.Analysis.FrequencyEnvelope.ColeHopfInverse`, this module establishes
frequency-envelope preservation and tame linear-in-envelope bounds under smooth nonlinear
composition `u ↦ F ∘ u` (`F 0 = 0`) on `H^{σ}(ℝ)` (`σ ≥ s > 3/2`, `0 < δ < min σ 1`):

1. **General smooth composition (`exists_envelopeNorm_compSmooth_le`)**: for any `ContDiff ℝ ∞ F`
   with `F 0 = 0`, and any `M ≥ 0`, there exists `C ≥ 0` such that whenever `u ∈ H^{σ}(ℝ)`
   satisfies `‖inclusion hsσ u‖ ≤ M` and `HasEnvelopeBound φ σ c u` for a `δ`-slowly varying
   envelope `c`, `compSmooth hσ F hF hF0 u` satisfies `HasEnvelopeBound φ σ c` with
   `envelopeNorm φ σ c (compSmooth hσ F hF hF0 u) ≤ C * envelopeNorm φ σ c u`.
   The proof uses Meyer's telescopic decomposition
   `F(u) = ∑_{j ≥ 0} (F(S_{j+1} u) - F(S_j u))`:
   - high-frequency tail (`j ≥ k`) via local `L²` Lipschitz continuity of `compSmooth`;
   - low-frequency terms (`j < k`) via the fundamental theorem of calculus in `H^N(ℝ)`
     (`N = ⌊σ⌋₊ + 2 > σ + δ`), tame `H^N` composition bounds (`exists_norm_compSmooth_tame_le`),
     Moser–Bony tame products (`exists_norm_mul_tame_le`), and reverse Bernstein `L²` decay
     of `P_k`.
2. **Exponential shift (`exists_envelopeNorm_expSubOne_le`)**: immediate corollary for `expSubOne`.
3. **Reciprocal shift & real Cole–Hopf inverse (`exists_envelopeNorm_invOneAddSubOne_le`,
   `exists_envelopeNorm_twoLogNormOneAdd_le`)**: immediate corollaries for `invOneAddSubOne` and
   `twoLogNormOneAdd` under uniform separation `∀ x, c₀ ≤ ‖1 + u(x)‖` (`c₀ > 0`).

## Main declarations

* `BesselPotentialSpace.exists_envelopeNorm_compSmooth_le`: frequency-envelope bound for
  `compSmooth` (`σ ≥ s > 3/2`, `0 < δ < 1`).
* `BesselPotentialSpace.exists_envelopeNorm_expSubOne_le`: frequency-envelope bound for `expSubOne`.
* `BesselPotentialSpace.exists_envelopeNorm_invOneAddSubOne_le`: frequency-envelope bound for
  `invOneAddSubOne`.
* `BesselPotentialSpace.exists_envelopeNorm_twoLogNormOneAdd_le`: frequency-envelope bound for
  `twoLogNormOneAdd`.
-/

public section

noncomputable section

open MeasureTheory FourierTransform TemperedDistribution Filter Topology Metric ContinuousLinearMap
open scoped ENNReal SchwartzMap BesselPotentialSpace ContDiff ZeroAtInfty

namespace BesselPotentialSpace

/-! ### 1. Dyadic Block Fourier Bounds and Tame Product Helper -/

section CompositionHelpers

private theorem lp_eq_of_toDistr_eq_comp {f g : Lp ℂ 2 (volume : Measure ℝ)}
    (h : (f : 𝓢'(ℝ, ℂ)) = (g : 𝓢'(ℝ, ℂ))) : f = g :=
  LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot h

private theorem memLp_inhomLP (φ : ContDiffBump (0 : ℝ)) (k : ℕ) :
    MemLp (fun ξ : ℝ ↦ (φ.inhomogeneousLittlewoodPaley k ξ : ℂ)) ∞ (volume : Measure ℝ) :=
  memLp_top_of_bound
    (Complex.continuous_ofReal.comp
      (φ.contDiff_inhomogeneousLittlewoodPaley (n := 0) k).continuous).aestronglyMeasurable
    1 (.of_forall fun ξ ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact φ.abs_inhomogeneousLittlewoodPaley_le_one k ξ)

private theorem fourier_dyadicBlock_ae_comp (φ : ContDiffBump (0 : ℝ)) {s : ℝ} (hs : 0 ≤ s)
    (k : ℕ) (u : H^{s}(ℝ)) :
    (𝓕 (dyadicBlock φ k u) : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume]
      fun ξ : ℝ ↦ (φ.inhomogeneousLittlewoodPaley k ξ : ℂ) •
        (𝓕 (inclusion hs u).toLp : Lp ℂ 2 (volume : Measure ℝ)) ξ := by
  have hm := memLp_inhomLP φ k
  have hblk : dyadicBlock φ k u =
      Lp.fourierMultiplierCLM ℂ (hm.toLp _) (inclusion hs u).toLp := by
    refine lp_eq_of_toDistr_eq_comp ?_
    rw [coe_dyadicBlock, ← toDistr_toLp_inclusion hs u, littlewoodPaleyBlock_apply]
    exact Lp.fourierMultiplierCLM_toTemperedDistribution_eq (inclusion hs u).toLp
      (φ.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley k) hm
  rw [hblk, Lp.fourier_fourierMultiplierCLM]
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (hm.toLp _) (𝓕 (inclusion hs u).toLp),
    hm.coeFn_toLp] with ξ h₁ h₂
  rw [h₁, Pi.smul_apply', h₂]

private theorem norm_dyadicBlock_le_inclusion_comp (φ : ContDiffBump (0 : ℝ)) {s : ℝ} (hs : 0 ≤ s)
    (k : ℕ) (u : H^{s}(ℝ)) :
    ‖dyadicBlock φ k u‖ ≤ ‖inclusion hs u‖ := by
  rw [← (Lp.fourierTransformₗᵢ ℝ ℂ).norm_map (dyadicBlock φ k u), ← norm_fourier_toLp_eq]
  change ‖𝓕 (dyadicBlock φ k u)‖ ≤ ‖𝓕 (inclusion hs u).toLp‖
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [fourier_dyadicBlock_ae_comp φ hs k u] with ξ hξ
  rw [hξ, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (φ.abs_inhomogeneousLittlewoodPaley_le_one k ξ)

private theorem norm_dyadicBlock_le_rpow_norm_comp (φ : ContDiffBump (0 : ℝ)) {s : ℝ} (hs : 0 ≤ s)
    {k : ℕ} (hk : 1 ≤ k) (u : H^{s}(ℝ)) :
    ‖dyadicBlock φ k u‖ ≤ (2 / φ.rIn) ^ s * (2 : ℝ) ^ (-s * k) * ‖u‖ := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_one.2 hk
  set C : ℝ := (2 / φ.rIn) ^ s * (2 : ℝ) ^ (-s * ((k' + 1 : ℕ) : ℝ))
  have hC0 : 0 ≤ C := mul_nonneg (Real.rpow_nonneg (div_nonneg zero_le_two φ.rIn_pos.le) s)
    (Real.rpow_nonneg zero_le_two _)
  rw [← (Lp.fourierTransformₗᵢ ℝ ℂ).norm_map (dyadicBlock φ (k' + 1) u), ← norm_fourier_toLp_eq u]
  change ‖𝓕 (dyadicBlock φ (k' + 1) u)‖ ≤ C * ‖𝓕 u.toLp‖
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [fourier_dyadicBlock_ae_comp φ hs (k' + 1) u, fourier_toLp_inclusion hs u] with
    ξ h₁ h₂
  rw [h₁, h₂, smul_smul, norm_smul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  by_cases hξ : ‖ξ‖ ≤ (2 : ℝ) ^ k' * φ.rIn
  · rw [φ.inhomogeneousLittlewoodPaley_succ_eq_zero_of_norm_le hξ, abs_zero, zero_mul, zero_mul]
    exact mul_nonneg hC0 (norm_nonneg _)
  · push Not at hξ
    have hξ_pos : 0 < ‖ξ‖ := lt_trans (mul_pos (pow_pos two_pos _) φ.rIn_pos) hξ
    have hψ1 : |φ.inhomogeneousLittlewoodPaley (k' + 1) ξ| ≤ 1 :=
      φ.abs_inhomogeneousLittlewoodPaley_le_one _ _
    have hbessel : (1 + ‖ξ‖ ^ 2) ^ ((0 - s) / 2) ≤ C := by
      have h1 : (1 + ‖ξ‖ ^ 2) ^ ((0 - s) / 2) ≤ (‖ξ‖ ^ 2) ^ (-s / 2) := by
        rw [zero_sub]
        exact Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hξ_pos) (by linarith) (by linarith)
      have h2 : (‖ξ‖ ^ 2) ^ (-s / 2) = ‖ξ‖ ^ (-s) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg ξ)]; congr 1; push_cast; ring
      have h3 : ‖ξ‖ ^ (-s) ≤ ((2 : ℝ) ^ k' * φ.rIn) ^ (-s) :=
        Real.rpow_le_rpow_of_nonpos (mul_pos (pow_pos two_pos _) φ.rIn_pos) hξ.le (by linarith)
      have hrIn : 0 < φ.rIn := φ.rIn_pos
      have h4 : ((2 : ℝ) ^ k' * φ.rIn) ^ (-s) = C := by
        have h2k : (2 : ℝ) ^ k' * φ.rIn = (2 : ℝ) ^ ((k' + 1 : ℕ) : ℝ) * (φ.rIn / 2) := by
          rw [Nat.cast_add, Nat.cast_one, Real.rpow_add two_pos, Real.rpow_natCast,
            Real.rpow_one]
          ring
        rw [h2k, Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul zero_le_two, show ((k' + 1 : ℕ) : ℝ) * -s = -s * ((k' + 1 : ℕ) : ℝ) by
            ring,
          Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div, mul_comm]
      exact h1.trans (h2.le.trans (h3.trans h4.le))
    exact mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_left (by positivity) hψ1).trans hbessel) (norm_nonneg _)

/-- Forward Bernstein bound for a single dyadic difference `S_{j+1} u - S_j u` in `H^{r}(ℝ)`
(`r ≥ 0`, `s ≥ 0`). -/
private theorem norm_lowPassCLM_succ_sub_le (φ : ContDiffBump (0 : ℝ)) {s r : ℝ}
    (hs : 0 ≤ s) (hr : 0 ≤ r) (j : ℕ) (u : H^{s}(ℝ)) :
    ‖lowPassCLM φ s r (j + 1) u - lowPassCLM φ s r j u‖ ≤
      (1 + φ.rOut ^ 2) ^ (r / 2) * (2 : ℝ) ^ (r * j) * ‖dyadicBlock φ j u‖ := by
  set d : H^{r}(ℝ) := lowPassCLM φ s r (j + 1) u - lowPassCLM φ s r j u
  have hd_eq : (inclusion hr d).toLp = dyadicBlock φ j u := by
    refine lp_eq_of_toDistr_eq_comp ?_
    rw [toDistr_toLp_inclusion hr d, coe_dyadicBlock]
    dsimp only [d]
    rw [toDistr_sub, toDistr_lowPassCLM, toDistr_lowPassCLM, Finset.sum_range_succ,
      add_sub_cancel_left]
  set C : ℝ := (1 + φ.rOut ^ 2) ^ (r / 2) * (2 : ℝ) ^ (r * j)
  have hC0 : 0 ≤ C := by positivity
  rw [← norm_fourier_toLp_eq d, ← (Lp.fourierTransformₗᵢ ℝ ℂ).norm_map (dyadicBlock φ j u)]
  change ‖𝓕 d.toLp‖ ≤ C * ‖𝓕 (dyadicBlock φ j u)‖
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [fourier_toLp_inclusion hr d, fourier_dyadicBlock_ae_comp φ hs j u] with
    ξ h₁ h₂
  have hF_eq : (𝓕 d.toLp : Lp ℂ 2 volume) ξ =
      (((1 + ‖ξ‖ ^ 2) ^ (r / 2) : ℝ) : ℂ) • (𝓕 (dyadicBlock φ j u) : Lp ℂ 2 volume) ξ := by
    rw [← hd_eq]
    have hpos : (((1 + ‖ξ‖ ^ 2) ^ ((0 - r) / 2) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : (0 : ℝ) < (1 + ‖ξ‖ ^ 2) ^ ((0 - r) / 2)).ne'
    apply smul_right_injective ℂ hpos
    dsimp only
    rw [← h₁, smul_smul, ← Complex.ofReal_mul, ← Real.rpow_add (by positivity),
      show (0 - r) / 2 + r / 2 = 0 by ring, Real.rpow_zero, Complex.ofReal_one, one_smul]
  rw [hF_eq, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  by_cases hξ : (2 : ℝ) ^ j * φ.rOut ≤ ‖ξ‖
  · have hzero : (𝓕 (dyadicBlock φ j u) : Lp ℂ 2 volume) ξ = 0 := by
      rw [h₂, φ.inhomogeneousLittlewoodPaley_eq_zero_of_le_norm hξ, Complex.ofReal_zero, zero_smul]
    rw [hzero, norm_zero, mul_zero, mul_zero]
  · push Not at hξ
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hbase : 1 + ‖ξ‖ ^ 2 ≤ (1 + φ.rOut ^ 2) * (2 : ℝ) ^ (2 * j) := by
      have h1 : ‖ξ‖ ^ 2 ≤ ((2 : ℝ) ^ j * φ.rOut) ^ 2 := by gcongr
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * j) := one_le_pow₀ one_le_two
      have h3 : ((2 : ℝ) ^ j * φ.rOut) ^ 2 = φ.rOut ^ 2 * (2 : ℝ) ^ (2 * j) := by
        rw [mul_pow, ← pow_mul, mul_comm j 2, mul_comm]
      linarith
    have hpow2 : ((2 : ℝ) ^ (2 * j)) ^ (r / 2) = (2 : ℝ) ^ (r * j) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
      congr 1; push_cast; ring
    calc (1 + ‖ξ‖ ^ 2) ^ (r / 2)
        ≤ ((1 + φ.rOut ^ 2) * (2 : ℝ) ^ (2 * j)) ^ (r / 2) :=
          Real.rpow_le_rpow (by positivity) hbase (by positivity)
      _ = (1 + φ.rOut ^ 2) ^ (r / 2) * ((2 : ℝ) ^ (2 * j)) ^ (r / 2) :=
          Real.mul_rpow (by positivity) (by positivity)
      _ = C := by rw [hpow2]

/-- Tame product bound for `mulCLM` in `H^{r}(ℝ)` (`r > 1/2`), controlled by `H^{s}(ℝ)`
(`s ≤ r`). -/
private theorem exists_norm_mulCLM_tame_comp {s r : ℝ} (hs : 1 < 2 * s) (hsr : s ≤ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f g : H^{r}(ℝ)),
      ‖mulCLM (by rw [Module.finrank_self, Nat.cast_one]; linarith) f g‖ ≤
        C * (‖inclusion hsr f‖ * ‖g‖ + ‖f‖ * ‖inclusion hsr g‖) := by
  have hr0 : (0 : ℝ) ≤ r := by linarith
  have hs' : (Module.finrank ℝ ℝ : ℝ) < 2 * s := by rw [Module.finrank_self, Nat.cast_one]; exact hs
  have hr' : (Module.finrank ℝ ℝ : ℝ) < 2 * r := by rw [Module.finrank_self, Nat.cast_one]; linarith
  obtain ⟨C_t, hCt0, htame⟩ := exists_norm_mul_tame_le (E := ℝ) hr0
  set C_inf : ℝ := ‖toLinftyCLM (E := ℝ) (F := ℂ) hs'‖
  refine ⟨C_t * C_inf, by positivity, fun f g ↦ ?_⟩
  set f_inf : Lp ℂ ∞ (volume : Measure ℝ) := toLinftyCLM hs' (inclusion hsr f)
  set g_inf : Lp ℂ ∞ (volume : Measure ℝ) := toLinftyCLM hs' (inclusion hsr g)
  have hf_d : (f_inf : 𝓢'(ℝ, ℂ)) = f.toDistr := by
    dsimp only [f_inf]; rw [toLinftyCLM_inclusion hs' hsr f, toTemperedDistribution_toLinftyCLM]
  have hg_d : (g_inf : 𝓢'(ℝ, ℂ)) = g.toDistr := by
    dsimp only [g_inf]; rw [toLinftyCLM_inclusion hs' hsr g, toTemperedDistribution_toLinftyCLM]
  obtain ⟨p, hp_d, hp_n⟩ := htame hf_d hg_d
  have hp_eq : mulCLM hr' f g = p := by
    refine ext ?_
    rw [hp_d, ← toTemperedDistribution_toLinftyCLM hr' (mulCLM hr' f g)]
    congr 1
    refine Lp.ext ?_
    rw [ContinuousLinearMap.holderL_apply_apply]
    filter_upwards [coeFn_toLinftyCLM hr' (mulCLM hr' f g),
      (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (p := ∞) (q := ∞) (r := ∞) (μ := volume)
        f_inf g_inf, coeFn_toLinftyCLM hs' (inclusion hsr f),
      coeFn_toLinftyCLM hs' (inclusion hsr g)] with x h₁ h₂ h₃ h₄
    rw [h₁, h₂, h₃, h₄, mul_apply', toZeroAtInftyCLM_mulCLM,
      toZeroAtInftyCLM_inclusion hs' hsr f, toZeroAtInftyCLM_inclusion hs' hsr g]
  rw [hp_eq]
  have hf_le : ‖f_inf‖ ≤ C_inf * ‖inclusion hsr f‖ :=
    ContinuousLinearMap.le_opNorm (toLinftyCLM (E := ℝ) (F := ℂ) hs') _
  have hg_le : ‖g_inf‖ ≤ C_inf * ‖inclusion hsr g‖ :=
    ContinuousLinearMap.le_opNorm (toLinftyCLM (E := ℝ) (F := ℂ) hs') _
  calc ‖p‖ ≤ C_t * (‖f_inf‖ * ‖g‖ + ‖f‖ * ‖g_inf‖) := hp_n
    _ ≤ C_t * ((C_inf * ‖inclusion hsr f‖) * ‖g‖ + ‖f‖ * (C_inf * ‖inclusion hsr g‖)) := by gcongr
    _ = C_t * C_inf * (‖inclusion hsr f‖ * ‖g‖ + ‖f‖ * ‖inclusion hsr g‖) := by ring

end CompositionHelpers

/-! ### 2. Tame Difference Estimate for Smooth Composition on Band-Limited Data -/

section TameDifference

/-- Point evaluation as a continuous `ℂ`-linear functional on `C₀(ℝ, ℂ)`. -/
private def c0EvalCLM (x : ℝ) : C₀(ℝ, ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun f ↦ by
      rw [one_mul, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
      exact BoundedContinuousFunction.norm_coe_le_norm f.toBCF x)

/-- **Tame `H^{r}(ℝ)` difference identity via the fundamental theorem of calculus**:
for `r > 1/2`, smooth `F : ℂ → ℂ` with `F 0 = 0`, and `v, d ∈ H^{r}(ℝ)`,
`F(v + d) - F(v) = ∫ θ in (0:ℝ)..1, [∂₁F(v + θ d) · Re d + ∂₂F(v + θ d) · Im d]` in `H^{r}(ℝ)`. -/
private theorem compSmooth_add_sub_eq_integral {r : ℝ} (hr : 1 < 2 * r)
    (F : ℂ → ℂ) (hF : ContDiff ℝ ∞ F) (hF0 : F 0 = 0) (v d : H^{r}(ℝ)) :
    let hr' : (Module.finrank ℝ ℝ : ℝ) < 2 * r := by
      rw [Module.finrank_self, Nat.cast_one]; exact hr
    let c₁₀ : ℂ := fderiv ℝ F 0 1
    let c₂₀ : ℂ := fderiv ℝ F 0 Complex.I
    let G₁ : ℂ → ℂ := fun z ↦ fderiv ℝ F z 1 - c₁₀
    let G₂ : ℂ → ℂ := fun z ↦ fderiv ℝ F z Complex.I - c₂₀
    let hG₁ : ContDiff ℝ ∞ G₁ :=
      ((hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).sub contDiff_const
    let hG₂ : ContDiff ℝ ∞ G₂ :=
      ((hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).sub contDiff_const
    compSmooth hr F hF hF0 (v + d) - compSmooth hr F hF hF0 v =
      ∫ θ in (0 : ℝ)..1,
        (c₁₀ • realPartRCLM r d +
          mulCLM hr' (compSmooth hr G₁ hG₁ (sub_self _) (v + (θ : ℂ) • d)) (realPartRCLM r d) +
          c₂₀ • imagPartRCLM r d +
          mulCLM hr' (compSmooth hr G₂ hG₂ (sub_self _) (v + (θ : ℂ) • d)) (imagPartRCLM r d)) := by
  intro hr' c₁₀ c₂₀ G₁ G₂ hG₁ hG₂
  set Φ : ℝ → H^{r}(ℝ) := fun θ ↦
    c₁₀ • realPartRCLM r d +
      mulCLM hr' (compSmooth hr G₁ hG₁ (sub_self _) (v + (θ : ℂ) • d)) (realPartRCLM r d) +
      c₂₀ • imagPartRCLM r d +
      mulCLM hr' (compSmooth hr G₂ hG₂ (sub_self _) (v + (θ : ℂ) • d)) (imagPartRCLM r d)
  have hcomp_cont : ∀ (G : ℂ → ℂ) (hG : ContDiff ℝ ∞ G) (hG0 : G 0 = 0),
      Continuous (fun θ : ℝ ↦ compSmooth hr G hG hG0 (v + (θ : ℂ) • d)) := fun G hG hG0 ↦ by
    rw [continuous_iff_continuousAt]
    intro θ₀
    set M : ℝ := ‖v‖ + (|θ₀| + 1) * ‖d‖ + 1
    obtain ⟨L, hL0, hLip⟩ := exists_norm_compSmooth_sub_le hr G hG hG0 M (by positivity)
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨min 1 (ε / (L * ‖d‖ + 1)), lt_min one_pos (div_pos hε (by positivity)), fun θ hθ ↦ ?_⟩
    have hθ1 : |θ - θ₀| < 1 := by simpa [Real.dist_eq] using lt_of_lt_of_le hθ (min_le_left _ _)
    have hθ2 : |θ - θ₀| < ε / (L * ‖d‖ + 1) := by
      simpa [Real.dist_eq] using lt_of_lt_of_le hθ (min_le_right _ _)
    have hv0 : ‖v + (θ₀ : ℂ) • d‖ ≤ M := by
      calc ‖v + (θ₀ : ℂ) • d‖ ≤ ‖v‖ + ‖(θ₀ : ℂ) • d‖ := norm_add_le _ _
        _ = ‖v‖ + |θ₀| * ‖d‖ := by rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ M := by dsimp only [M]; nlinarith [norm_nonneg d]
    have hvθ : ‖v + (θ : ℂ) • d‖ ≤ M := by
      have habs : |θ| ≤ |θ₀| + 1 := by linarith [abs_sub_abs_le_abs_sub θ θ₀]
      calc ‖v + (θ : ℂ) • d‖ ≤ ‖v‖ + ‖(θ : ℂ) • d‖ := norm_add_le _ _
        _ = ‖v‖ + |θ| * ‖d‖ := by rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ ‖v‖ + (|θ₀| + 1) * ‖d‖ := by gcongr
        _ ≤ M := by dsimp only [M]; linarith
    have hdiff : (v + (θ : ℂ) • d) - (v + (θ₀ : ℂ) • d) = ((θ - θ₀ : ℝ) : ℂ) • d := by
      rw [Complex.ofReal_sub, sub_smul]; abel
    rw [dist_eq_norm]
    calc ‖compSmooth hr G hG hG0 (v + (θ : ℂ) • d) - compSmooth hr G hG hG0 (v + (θ₀ : ℂ) • d)‖
        ≤ L * ‖(v + (θ : ℂ) • d) - (v + (θ₀ : ℂ) • d)‖ := hLip _ _ hvθ hv0
      _ = L * (|θ - θ₀| * ‖d‖) := by rw [hdiff, norm_smul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ (L * ‖d‖ + 1) * |θ - θ₀| := by nlinarith [abs_nonneg (θ - θ₀)]
      _ < (L * ‖d‖ + 1) * (ε / (L * ‖d‖ + 1)) := by gcongr
      _ = ε := mul_div_cancel₀ ε (by positivity)
  have hΦ_cont : Continuous Φ := by
    have h1 : Continuous (fun θ : ℝ ↦
        mulCLM hr' (compSmooth hr G₁ hG₁ (sub_self _) (v + (θ : ℂ) • d)) (realPartRCLM r d)) :=
      ((mulCLM hr').flip (realPartRCLM r d)).continuous.comp (hcomp_cont G₁ hG₁ (sub_self _))
    have h2 : Continuous (fun θ : ℝ ↦
        mulCLM hr' (compSmooth hr G₂ hG₂ (sub_self _) (v + (θ : ℂ) • d)) (imagPartRCLM r d)) :=
      ((mulCLM hr').flip (imagPartRCLM r d)).continuous.comp (hcomp_cont G₂ hG₂ (sub_self _))
    exact ((continuous_const.add h1).add continuous_const).add h2
  have hΦ_int : IntervalIntegrable Φ volume 0 1 := hΦ_cont.intervalIntegrable 0 1
  apply toZeroAtInftyCLM_injective hr'
  ext x
  let ev_x : H^{r}(ℝ) →L[ℂ] ℂ := (c0EvalCLM x).comp (toZeroAtInftyCLM hr')
  change ev_x (compSmooth hr F hF hF0 (v + d) - compSmooth hr F hF hF0 v) =
    ev_x (∫ θ in (0 : ℝ)..1, Φ θ)
  rw [← ContinuousLinearMap.intervalIntegral_comp_comm ev_x hΦ_int]
  set vx : ℂ := toZeroAtInftyCLM hr' v x
  set dx : ℂ := toZeroAtInftyCLM hr' d x
  have hev_lhs : ev_x (compSmooth hr F hF hF0 (v + d) - compSmooth hr F hF hF0 v) =
      F (vx + dx) - F vx := by
    change toZeroAtInftyCLM hr' (compSmooth hr F hF hF0 (v + d) - compSmooth hr F hF hF0 v) x =
      F (vx + dx) - F vx
    simp only [map_sub, FunLike.coe_sub, Pi.sub_apply, toZeroAtInftyCLM_compSmooth, map_add,
      FunLike.coe_add, Pi.add_apply, vx, dx]
  have hev_Φ : ∀ θ : ℝ, ev_x (Φ θ) = fderiv ℝ F (vx + (θ : ℂ) * dx) dx := fun θ ↦ by
    change toZeroAtInftyCLM hr' (Φ θ) x = fderiv ℝ F (vx + (θ : ℂ) * dx) dx
    simp only [Φ, map_add, map_smul, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, toZeroAtInftyCLM_mulCLM, toZeroAtInftyCLM_compSmooth,
      toZeroAtInftyCLM_realPartRCLM, toZeroAtInftyCLM_imagPartRCLM, G₁, G₂, c₁₀, c₂₀]
    change c₁₀ * ↑dx.re + (fderiv ℝ F (vx + ↑θ * dx) 1 - c₁₀) * ↑dx.re +
        c₂₀ * ↑dx.im + (fderiv ℝ F (vx + ↑θ * dx) Complex.I - c₂₀) * ↑dx.im =
      fderiv ℝ F (vx + ↑θ * dx) dx
    have hdx : dx = dx.re • (1 : ℂ) + dx.im • Complex.I := by simp [Complex.real_smul]
    have hrhs : fderiv ℝ F (vx + ↑θ * dx) dx =
        (dx.re : ℂ) * fderiv ℝ F (vx + ↑θ * dx) 1 +
          (dx.im : ℂ) * fderiv ℝ F (vx + ↑θ * dx) Complex.I := by
      calc fderiv ℝ F (vx + ↑θ * dx) dx
          = fderiv ℝ F (vx + ↑θ * dx) (dx.re • (1 : ℂ) + dx.im • Complex.I) := congrArg _ hdx
        _ = _ := by rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
    rw [hrhs]; ring
  rw [hev_lhs]
  simp_rw [hev_Φ]
  have hderiv : ∀ θ : ℝ,
      HasDerivAt (fun t : ℝ ↦ F (vx + (t : ℂ) * dx)) (fderiv ℝ F (vx + (θ : ℂ) * dx) dx) θ :=
    fun θ ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ vx + (t : ℂ) * dx) dx θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt.mul_const dx).const_add vx
      exact (hF.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt θ hlin
  have hcont_rhs : Continuous (fun θ : ℝ ↦ fderiv ℝ F (vx + (θ : ℂ) * dx) dx) :=
    ((hF.fderiv_right (m := 0) (by simp)).continuous.comp
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).clm_apply
      continuous_const
  simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hderiv θ)
    (hcont_rhs.intervalIntegrable 0 1)).symm

end TameDifference

/-! ### 3. Main Frequency-Envelope Composition Theorems -/

section EnvelopeComposition

/-- Combine high-frequency `L²` and low-frequency `H^N` bounds for a telescopic decomposition
`∑' j, D j = u` to deduce the frequency-envelope estimate
`dyadicProfile φ σ v k ≤ C * M_u * c k`. -/
private theorem dyadicProfile_le_of_telescopic (φ : ContDiffBump (0 : ℝ)) {s σ δ N : ℝ}
    (hN0 : 0 ≤ N) (hsN : s ≤ N) (hσ_lt_N : σ + δ < N) (hδσ : δ < σ)
    {c : ℕ → ℝ} (hc : IsSlowlyVaryingEnvelope δ c) {u : H^{σ}(ℝ)}
    (hu_env : HasEnvelopeBound φ σ c u)
    {v : H^{s}(ℝ)} {D : ℕ → H^{N}(ℝ)} {L₂ C_D : ℝ} (hL₂0 : 0 ≤ L₂) (hCD0 : 0 ≤ C_D)
    (htele : Tendsto (fun n ↦ ∑ j ∈ Finset.range n, inclusion hsN (D j)) atTop (𝓝 v))
    (hD_L2 : ∀ j : ℕ, ‖inclusion hN0 (D j)‖ ≤ L₂ * ‖dyadicBlock φ j u‖)
    (hD_HN : ∀ j : ℕ, ‖D j‖ ≤ C_D * (2 : ℝ) ^ (N * j) * ‖dyadicBlock φ j u‖) (k : ℕ) :
    (2 : ℝ) ^ (σ * k) * ‖dyadicBlock φ k v‖ ≤
      ((L₂ * (1 - (2 : ℝ) ^ (-(σ - δ)))⁻¹ +
        (2 / φ.rIn) ^ N * C_D * (1 - (2 : ℝ) ^ (-(N - σ - δ)))⁻¹) *
        envelopeNorm φ σ c u) * c k := by
  have hMu0 : 0 ≤ envelopeNorm φ σ c u := envelopeNorm_nonneg hc.pos hu_env
  have hq_hi_lt : (2 : ℝ) ^ (-(σ - δ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hq_lo_lt : (2 : ℝ) ^ (-(N - σ - δ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  set S_hi : ℝ := (1 - (2 : ℝ) ^ (-(σ - δ)))⁻¹
  set S_lo : ℝ := (1 - (2 : ℝ) ^ (-(N - σ - δ)))⁻¹
  have hblk_hi : ∀ j : ℕ, k ≤ j →
      (2 : ℝ) ^ (σ * k) * ‖dyadicBlock φ k (D j)‖ ≤
        L₂ * envelopeNorm φ σ c u * c k * ((2 : ℝ) ^ (-(σ - δ))) ^ (j - k) := fun j hkj ↦ by
    have h1 : ‖dyadicBlock φ k (D j)‖ ≤ L₂ * ‖dyadicBlock φ j u‖ :=
      (norm_dyadicBlock_le_inclusion_comp φ hN0 k (D j)).trans (hD_L2 j)
    have hprof : (2 : ℝ) ^ (σ * j) * ‖dyadicBlock φ j u‖ ≤ envelopeNorm φ σ c u * c j := by
      rw [← dyadicProfile_def]; exact dyadicProfile_le_envelopeNorm_mul hc.pos hu_env j
    have hcj : c j ≤ (2 : ℝ) ^ (δ * ((j - k : ℕ) : ℝ)) * c k := by
      have habs : |(j : ℝ) - (k : ℝ)| = ((j - k : ℕ) : ℝ) := by
        rw [Nat.cast_sub hkj, abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast hkj))]
      simpa [habs] using hc.ratio_le j k
    have hprof' : (2 : ℝ) ^ (σ * j) * ‖dyadicBlock φ j u‖ ≤
        envelopeNorm φ σ c u * ((2 : ℝ) ^ (δ * ((j - k : ℕ) : ℝ)) * c k) :=
      hprof.trans (mul_le_mul_of_nonneg_left hcj hMu0)
    have hpow_comb : (2 : ℝ) ^ (σ * ((k : ℝ) - (j : ℝ))) *
        (2 : ℝ) ^ (δ * ((j - k : ℕ) : ℝ)) = ((2 : ℝ) ^ (-(σ - δ))) ^ (j - k) := by
      rw [← Real.rpow_add two_pos, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
        Nat.cast_sub hkj]; congr 1; ring
    calc (2 : ℝ) ^ (σ * k) * ‖dyadicBlock φ k (D j)‖
        ≤ (2 : ℝ) ^ (σ * k) * (L₂ * ‖dyadicBlock φ j u‖) := by gcongr
      _ = L₂ * (2 : ℝ) ^ (σ * ((k : ℝ) - (j : ℝ))) * ((2 : ℝ) ^ (σ * j) * ‖dyadicBlock φ j u‖) := by
          rw [mul_sub, Real.rpow_sub two_pos]; field_simp
      _ ≤ L₂ * (2 : ℝ) ^ (σ * ((k : ℝ) - (j : ℝ))) *
            (envelopeNorm φ σ c u * ((2 : ℝ) ^ (δ * ((j - k : ℕ) : ℝ)) * c k)) :=
          mul_le_mul_of_nonneg_left hprof' (by positivity)
      _ = L₂ * envelopeNorm φ σ c u * c k *
            ((2 : ℝ) ^ (σ * ((k : ℝ) - (j : ℝ))) * (2 : ℝ) ^ (δ * ((j - k : ℕ) : ℝ))) := by ring
      _ = L₂ * envelopeNorm φ σ c u * c k * ((2 : ℝ) ^ (-(σ - δ))) ^ (j - k) := by rw [hpow_comb]
  have hblk_lo : ∀ j : ℕ, j < k →
      (2 : ℝ) ^ (σ * k) * ‖dyadicBlock φ k (D j)‖ ≤
        (2 / φ.rIn) ^ N * C_D * envelopeNorm φ σ c u * c k *
          ((2 : ℝ) ^ (-(N - σ - δ))) ^ (k - j) := fun j hjk ↦ by
    have hk1 : 1 ≤ k := by omega
    have h1 : ‖dyadicBlock φ k (D j)‖ ≤
        (2 / φ.rIn) ^ N * (2 : ℝ) ^ (-N * k) * (C_D * (2 : ℝ) ^ (N * j) * ‖dyadicBlock φ j u‖) :=
      (norm_dyadicBlock_le_rpow_norm_comp φ hN0 hk1 (D j)).trans
        (mul_le_mul_of_nonneg_left (hD_HN j) (mul_nonneg
          (Real.rpow_nonneg (div_nonneg zero_le_two φ.rIn_pos.le) N) (by positivity)))
    have hprof : (2 : ℝ) ^ (σ * j) * ‖dyadicBlock φ j u‖ ≤ envelopeNorm φ σ c u * c j := by
      rw [← dyadicProfile_def]; exact dyadicProfile_le_envelopeNorm_mul hc.pos hu_env j
    have hcj : c j ≤ (2 : ℝ) ^ (δ * ((k - j : ℕ) : ℝ)) * c k := by
      have habs : |(j : ℝ) - (k : ℝ)| = ((k - j : ℕ) : ℝ) := by
        rw [abs_sub_comm, Nat.cast_sub hjk.le,
          abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast hjk.le))]
      simpa [habs] using hc.ratio_le j k
    have hprof' : (2 : ℝ) ^ (σ * j) * ‖dyadicBlock φ j u‖ ≤
        envelopeNorm φ σ c u * ((2 : ℝ) ^ (δ * ((k - j : ℕ) : ℝ)) * c k) :=
      hprof.trans (mul_le_mul_of_nonneg_left hcj hMu0)
    have hpow_comb : (2 : ℝ) ^ (σ * k) * (2 : ℝ) ^ (-N * k) * (2 : ℝ) ^ (N * j) *
        (2 : ℝ) ^ (-(σ * j)) * (2 : ℝ) ^ (δ * ((k - j : ℕ) : ℝ)) =
        ((2 : ℝ) ^ (-(N - σ - δ))) ^ (k - j) := by
      rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos,
        ← Real.rpow_add two_pos, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
        Nat.cast_sub hjk.le]; congr 1; ring
    have hinv : (2 : ℝ) ^ (-(σ * j)) * (2 : ℝ) ^ (σ * j) = 1 := by
      rw [← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero]
    calc (2 : ℝ) ^ (σ * k) * ‖dyadicBlock φ k (D j)‖
        ≤ (2 : ℝ) ^ (σ * k) *
            ((2 / φ.rIn) ^ N * (2 : ℝ) ^ (-N * k) *
              (C_D * (2 : ℝ) ^ (N * j) * ‖dyadicBlock φ j u‖)) := by gcongr
      _ = (2 / φ.rIn) ^ N * C_D *
            ((2 : ℝ) ^ (σ * k) * (2 : ℝ) ^ (-N * k) * (2 : ℝ) ^ (N * j) * (2 : ℝ) ^ (-(σ * j))) *
            ((2 : ℝ) ^ (σ * j) * ‖dyadicBlock φ j u‖) := by
          calc _ = (2 / φ.rIn) ^ N * C_D *
                    ((2 : ℝ) ^ (σ * k) * (2 : ℝ) ^ (-N * k) * (2 : ℝ) ^ (N * j)) *
                    (1 * ‖dyadicBlock φ j u‖) := by ring
            _ = _ := by rw [← hinv]; ring
      _ ≤ (2 / φ.rIn) ^ N * C_D *
            ((2 : ℝ) ^ (σ * k) * (2 : ℝ) ^ (-N * k) * (2 : ℝ) ^ (N * j) * (2 : ℝ) ^ (-(σ * j))) *
            (envelopeNorm φ σ c u * ((2 : ℝ) ^ (δ * ((k - j : ℕ) : ℝ)) * c k)) :=
          mul_le_mul_of_nonneg_left hprof' (mul_nonneg (mul_nonneg
            (Real.rpow_nonneg (div_nonneg zero_le_two φ.rIn_pos.le) N) hCD0) (by positivity))
      _ = (2 / φ.rIn) ^ N * C_D * envelopeNorm φ σ c u * c k *
            ((2 : ℝ) ^ (σ * k) * (2 : ℝ) ^ (-N * k) * (2 : ℝ) ^ (N * j) *
              (2 : ℝ) ^ (-(σ * j)) * (2 : ℝ) ^ (δ * ((k - j : ℕ) : ℝ))) := by ring
      _ = (2 / φ.rIn) ^ N * C_D * envelopeNorm φ σ c u * c k *
            ((2 : ℝ) ^ (-(N - σ - δ))) ^ (k - j) := by rw [hpow_comb]
  have hsum_hi_geom : Summable (fun d : ℕ ↦ ((2 : ℝ) ^ (-(σ - δ))) ^ d) :=
    summable_geometric_of_lt_one (by positivity) hq_hi_lt
  have hsum_shift : Summable (fun d : ℕ ↦ (2 : ℝ) ^ (σ * k) * ‖dyadicBlock φ k (D (d + k))‖) :=
    (hsum_hi_geom.mul_left (L₂ * envelopeNorm φ σ c u * c k)).of_nonneg_of_le
      (fun _ ↦ by positivity) (fun d ↦ by
        simpa only [Nat.add_sub_cancel] using hblk_hi (d + k) (Nat.le_add_left k d))
  have hsum_w : Summable (fun j : ℕ ↦ (2 : ℝ) ^ (σ * k) * ‖dyadicBlock φ k (D j)‖) :=
    (summable_nat_add_iff k).1 hsum_shift
  have hsum_blk : Summable (fun j : ℕ ↦ ‖dyadicBlock φ k (D j)‖) :=
    (hsum_w.mul_left ((2 : ℝ) ^ (σ * k))⁻¹).congr fun j ↦ by
      rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  have hblk_lim : Tendsto (fun n ↦ ∑ j ∈ Finset.range n, dyadicBlock φ k (D j))
      atTop (𝓝 (dyadicBlock φ k v)) := by
    have h1 := ((dyadicBlockCLM φ s k).continuous.tendsto _).comp htele
    simp only [Function.comp_def, map_sum, dyadicBlockCLM_apply, dyadicBlock_inclusion] at h1
    exact h1
  have hblk_tsum : dyadicBlock φ k v = ∑' j : ℕ, dyadicBlock φ k (D j) :=
    tendsto_nhds_unique hblk_lim hsum_blk.of_norm.hasSum.tendsto_sum_nat
  rw [hblk_tsum]
  have htri : (2 : ℝ) ^ (σ * k) * ‖∑' j : ℕ, dyadicBlock φ k (D j)‖ ≤
      ∑' j : ℕ, (2 : ℝ) ^ (σ * k) * ‖dyadicBlock φ k (D j)‖ := by
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hsum_blk) (by positivity)
  rw [← hsum_w.sum_add_tsum_nat_add k] at htri
  have hhi_sum : ∑' d : ℕ, (2 : ℝ) ^ (σ * k) * ‖dyadicBlock φ k (D (d + k))‖ ≤
      L₂ * S_hi * envelopeNorm φ σ c u * c k := by
    have h1 := hsum_shift.tsum_le_tsum
      (fun d ↦ by simpa only [Nat.add_sub_cancel] using hblk_hi (d + k) (Nat.le_add_left k d))
      (hsum_hi_geom.mul_left _)
    have h2 : ∑' d : ℕ, L₂ * envelopeNorm φ σ c u * c k * ((2 : ℝ) ^ (-(σ - δ))) ^ d =
        L₂ * envelopeNorm φ σ c u * c k * S_hi := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hq_hi_lt]
    exact (h1.trans_eq h2).trans_eq (by ring)
  have hlo_sum : ∑ j ∈ Finset.range k, (2 : ℝ) ^ (σ * k) * ‖dyadicBlock φ k (D j)‖ ≤
      (2 / φ.rIn) ^ N * C_D * S_lo * envelopeNorm φ σ c u * c k := by
    have hsum_lo_geom : Summable (fun d : ℕ ↦ ((2 : ℝ) ^ (-(N - σ - δ))) ^ d) :=
      summable_geometric_of_lt_one (by positivity) hq_lo_lt
    have hfin_le : ∑ j ∈ Finset.range k, ((2 : ℝ) ^ (-(N - σ - δ))) ^ (k - j) ≤ S_lo := by
      have hinj : Set.InjOn (fun j : ℕ ↦ k - j) (Finset.range k : Set ℕ) := fun a ha b hb hab ↦ by
        have ha' : a < k := Finset.mem_range.1 ha
        have hb' : b < k := Finset.mem_range.1 hb
        dsimp only at hab; omega
      have hrew : ∑ j ∈ Finset.range k, ((2 : ℝ) ^ (-(N - σ - δ))) ^ (k - j) =
          ∑ d ∈ (Finset.range k).image (fun j ↦ k - j), ((2 : ℝ) ^ (-(N - σ - δ))) ^ d :=
        (Finset.sum_image (by intro a ha b hb hab; exact hinj ha hb hab)).symm
      rw [hrew]
      exact (hsum_lo_geom.sum_le_tsum _ (fun _ _ ↦ by positivity)).trans_eq
        (tsum_geometric_of_lt_one (by positivity) hq_lo_lt)
    calc ∑ j ∈ Finset.range k, (2 : ℝ) ^ (σ * k) * ‖dyadicBlock φ k (D j)‖
        ≤ ∑ j ∈ Finset.range k,
            (2 / φ.rIn) ^ N * C_D * envelopeNorm φ σ c u * c k *
              ((2 : ℝ) ^ (-(N - σ - δ))) ^ (k - j) :=
          Finset.sum_le_sum fun j hj ↦ hblk_lo j (Finset.mem_range.1 hj)
      _ = (2 / φ.rIn) ^ N * C_D * envelopeNorm φ σ c u * c k *
            ∑ j ∈ Finset.range k, ((2 : ℝ) ^ (-(N - σ - δ))) ^ (k - j) := by rw [← Finset.mul_sum]
      _ ≤ (2 / φ.rIn) ^ N * C_D * envelopeNorm φ σ c u * c k * S_lo :=
          mul_le_mul_of_nonneg_left hfin_le (mul_nonneg (mul_nonneg (mul_nonneg
            (Real.rpow_nonneg (div_nonneg zero_le_two φ.rIn_pos.le) N) hCD0) hMu0) (hc.nonneg k))
      _ = (2 / φ.rIn) ^ N * C_D * S_lo * envelopeNorm φ σ c u * c k := by ring
  calc (2 : ℝ) ^ (σ * k) * ‖∑' j : ℕ, dyadicBlock φ k (D j)‖
      ≤ (2 / φ.rIn) ^ N * C_D * S_lo * envelopeNorm φ σ c u * c k +
          L₂ * S_hi * envelopeNorm φ σ c u * c k := htri.trans (add_le_add hlo_sum hhi_sum)
    _ = ((L₂ * S_hi + (2 / φ.rIn) ^ N * C_D * S_lo) * envelopeNorm φ σ c u) * c k := by ring

/-- **Frequency-envelope composition estimate for `compSmooth`** (`σ ≥ s > 3/2`, `0 < δ < 1`):
for any smooth `F : ℂ → ℂ` with `F 0 = 0` and any `M ≥ 0`, there exists `C ≥ 0` (depending only on
`φ, s, σ, δ, F, M`) such that for every `δ`-slowly varying sequence `c : ℕ → ℝ` and every
`u ∈ H^{σ}(ℝ)` with `‖inclusion hsσ u‖ ≤ M` and `HasEnvelopeBound φ σ c u`:
`HasEnvelopeBound φ σ c (compSmooth hσ F hF hF0 u)` and
`envelopeNorm φ σ c (compSmooth hσ F hF hF0 u) ≤ C * envelopeNorm φ σ c u`. -/
theorem exists_envelopeNorm_compSmooth_le (φ : ContDiffBump (0 : ℝ)) {s σ δ : ℝ}
    (hs : 3 < 2 * s) (hsσ : s ≤ σ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (F : ℂ → ℂ) (hF : ContDiff ℝ ∞ F) (hF0 : F 0 = 0) (M : ℝ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {c : ℕ → ℝ}, IsSlowlyVaryingEnvelope δ c →
      ∀ {u : H^{σ}(ℝ)}, ‖inclusion hsσ u‖ ≤ M → HasEnvelopeBound φ σ c u →
        HasEnvelopeBound φ σ c (compSmooth (by linarith) F hF hF0 u) ∧
          envelopeNorm φ σ c (compSmooth (by linarith) F hF hF0 u) ≤
            C * envelopeNorm φ σ c u := by
  have hs_half : 1 < 2 * s := by linarith
  have hσ_half : 1 < 2 * σ := by linarith
  have hσ0 : (0 : ℝ) ≤ σ := by linarith
  have hs0 : (0 : ℝ) ≤ s := by linarith
  have hs' : (Module.finrank ℝ ℝ : ℝ) < 2 * s := by rw [Module.finrank_self, Nat.cast_one]; linarith
  have hσ' : (Module.finrank ℝ ℝ : ℝ) < 2 * σ := by rw [Module.finrank_self, Nat.cast_one]; linarith
  let Nnat : ℕ := Nat.floor σ + 2
  set N : ℝ := (Nnat : ℝ)
  have hσ_lt_N : σ + δ < N := by
    have hfl : σ < (Nat.floor σ : ℝ) + 1 := Nat.lt_floor_add_one σ
    dsimp only [N, Nnat]; push_cast; linarith
  have hσN : σ ≤ N := by linarith
  have hsN : s ≤ N := hsσ.trans hσN
  have hN0 : (0 : ℝ) ≤ N := by linarith
  have hN_half : 1 < 2 * N := by linarith
  have hN' : (Module.finrank ℝ ℝ : ℝ) < 2 * N := by rw [Module.finrank_self, Nat.cast_one]; linarith
  obtain ⟨C_low, hC_low0, hlow_s⟩ := exists_norm_lowPassCLM_le (E := ℝ) (F := ℂ) φ s
  obtain ⟨C_bern, hC_bern0, hbern⟩ := exists_norm_lowPassCLM_le_rpow (E := ℝ) (F := ℂ) φ hsN
  set M_low : ℝ := (3 * C_low + 1) * M
  have hM_low0 : 0 ≤ M_low := by positivity
  set R_low : ℝ := ‖toZeroAtInftyCLM (E := ℝ) (F := ℂ) hs'‖ * M_low
  obtain ⟨L₂, hL₂0, hLipL2⟩ := exists_norm_inclusion_compSmooth_sub_le hs_half F hF hF0 R_low
  obtain ⟨L_s, hLs0, hLipHs⟩ := exists_norm_compSmooth_sub_le hs_half F hF hF0 M_low hM_low0
  set c₁₀ : ℂ := fderiv ℝ F 0 1
  set c₂₀ : ℂ := fderiv ℝ F 0 Complex.I
  set G₁ : ℂ → ℂ := fun z ↦ fderiv ℝ F z 1 - c₁₀
  set G₂ : ℂ → ℂ := fun z ↦ fderiv ℝ F z Complex.I - c₂₀
  have hG₁ : ContDiff ℝ ∞ G₁ :=
    ((hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).sub contDiff_const
  have hG₂ : ContDiff ℝ ∞ G₂ :=
    ((hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).sub contDiff_const
  obtain ⟨B₁, hB₁0, hB₁⟩ := exists_norm_compSmooth_le hs_half G₁ hG₁ (sub_self _) M_low hM_low0
  obtain ⟨B₂, hB₂0, hB₂⟩ := exists_norm_compSmooth_le hs_half G₂ hG₂ (sub_self _) M_low hM_low0
  obtain ⟨T₁, hT₁0, hT₁⟩ := exists_norm_compSmooth_tame_le hs hsN G₁ hG₁ (sub_self _) M_low hM_low0
  obtain ⟨T₂, hT₂0, hT₂⟩ := exists_norm_compSmooth_tame_le hs hsN G₂ hG₂ (sub_self _) M_low hM_low0
  obtain ⟨C_p, hCp0, hp_tame⟩ := exists_norm_mulCLM_tame_comp hs_half hsN
  set K_N : ℝ := (1 + φ.rOut ^ 2) ^ (N / 2)
  set K_s : ℝ := (1 + φ.rOut ^ 2) ^ (s / 2)
  set C_uN : ℝ := (1 + (2 : ℝ) ^ (N - s)) * C_bern * M
  set C_D : ℝ := (‖c₁₀‖ + ‖c₂₀‖ + C_p * (B₁ + B₂) * M_low) * K_N +
    C_p * (T₁ + T₂) * C_uN * K_s
  have hC_uN0 : 0 ≤ C_uN := by positivity
  have hCD0 : 0 ≤ C_D := by positivity
  set C_tot : ℝ := L₂ * (1 - (2 : ℝ) ^ (-(σ - δ)))⁻¹ +
    (2 / φ.rIn) ^ N * C_D * (1 - (2 : ℝ) ^ (-(N - σ - δ)))⁻¹
  have hC_tot0 : 0 ≤ C_tot := by
    have h1 : 0 < 1 - (2 : ℝ) ^ (-(σ - δ)) :=
      sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
    have h2 : 0 < 1 - (2 : ℝ) ^ (-(N - σ - δ)) :=
      sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
    have h3 : 0 ≤ (2 / φ.rIn) ^ N := Real.rpow_nonneg (div_nonneg zero_le_two φ.rIn_pos.le) N
    positivity
  refine ⟨C_tot, hC_tot0, fun {c} hc {u} huM hu_env ↦ ?_⟩
  have hMu0 : 0 ≤ envelopeNorm φ σ c u := envelopeNorm_nonneg hc.pos hu_env
  let S : ℕ → H^{N}(ℝ) := fun j ↦ lowPassCLM φ σ N j u
  let D : ℕ → H^{N}(ℝ) := fun j ↦
    compSmooth hN_half F hF hF0 (S (j + 1)) - compSmooth hN_half F hF hF0 (S j)
  have hS_s_norm : ∀ j : ℕ, ‖inclusion hsN (S j)‖ ≤ C_low * M := fun j ↦ by
    have heq : inclusion hsN (S j) = lowPassCLM φ s s j (inclusion hsσ u) := by
      dsimp only [S]; rw [inclusion_lowPassCLM, ← lowPassCLM_inclusion φ hsσ j u]
    rw [heq]; exact (hlow_s j (inclusion hsσ u)).trans (mul_le_mul_of_nonneg_left huM hC_low0)
  have hS_s_le_Mlow : ∀ j : ℕ, ‖inclusion hsN (S j)‖ ≤ M_low := fun j ↦
    (hS_s_norm j).trans (by dsimp only [M_low]; nlinarith)
  have htele_lim : Tendsto
      (fun n ↦ ∑ j ∈ Finset.range n, inclusion hsN (D j))
      atTop (𝓝 (inclusion hsσ (compSmooth hσ_half F hF hF0 u))) := by
    have hsum_eq : ∀ n : ℕ, ∑ j ∈ Finset.range n, inclusion hsN (D j) =
        compSmooth hs_half F hF hF0 (lowPassCLM φ s s n (inclusion hsσ u)) := fun n ↦ by
      have hterm_eq : ∀ j : ℕ, inclusion hsN (D j) =
          compSmooth hs_half F hF hF0 (lowPassCLM φ s s (j + 1) (inclusion hsσ u)) -
            compSmooth hs_half F hF hF0 (lowPassCLM φ s s j (inclusion hsσ u)) := fun j ↦ by
        dsimp only [D, S]
        rw [map_sub, inclusion_compSmooth hs_half hsN, inclusion_compSmooth hs_half hsN,
          inclusion_lowPassCLM, inclusion_lowPassCLM,
          ← lowPassCLM_inclusion φ hsσ (j + 1) u, ← lowPassCLM_inclusion φ hsσ j u]
      simp_rw [hterm_eq]
      rw [Finset.sum_range_sub (fun j ↦ compSmooth hs_half F hF hF0
        (lowPassCLM φ s s j (inclusion hsσ u))), lowPassCLM_zero, zero_apply, compSmooth_zero,
        sub_zero]
    simp_rw [hsum_eq]
    rw [inclusion_compSmooth hs_half hsσ, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨n₀, hn₀⟩ := (Metric.tendsto_atTop.1 (tendsto_lowPassCLM φ (inclusion hsσ u)))
      (ε / (L_s + 1)) (div_pos hε (by positivity))
    refine ⟨n₀, fun n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have h1 : ‖lowPassCLM φ s s n (inclusion hsσ u)‖ ≤ M_low := by
      have heq : lowPassCLM φ s s n (inclusion hsσ u) = inclusion hsN (S n) := by
        dsimp only [S]; rw [inclusion_lowPassCLM, lowPassCLM_inclusion]
      rw [heq]; exact hS_s_le_Mlow n
    have h2 : ‖inclusion hsσ u‖ ≤ M_low := huM.trans (by dsimp only [M_low]; nlinarith)
    have hdist : ‖lowPassCLM φ s s n (inclusion hsσ u) - inclusion hsσ u‖ < ε / (L_s + 1) := by
      simpa [dist_eq_norm] using hn₀ n hn
    calc ‖compSmooth hs_half F hF hF0 (lowPassCLM φ s s n (inclusion hsσ u)) -
            compSmooth hs_half F hF hF0 (inclusion hsσ u)‖
        ≤ L_s * ‖lowPassCLM φ s s n (inclusion hsσ u) - inclusion hsσ u‖ := hLipHs _ _ h1 h2
      _ ≤ (L_s + 1) * ‖lowPassCLM φ s s n (inclusion hsσ u) - inclusion hsσ u‖ := by
          gcongr; linarith
      _ < (L_s + 1) * (ε / (L_s + 1)) := by gcongr
      _ = ε := mul_div_cancel₀ ε (by positivity)
  have hD_L2 : ∀ j : ℕ, ‖inclusion hN0 (D j)‖ ≤ L₂ * ‖dyadicBlock φ j u‖ := fun j ↦ by
    have hinc_D : inclusion hN0 (D j) =
        inclusion hs0 (compSmooth hs_half F hF hF0 (inclusion hsN (S (j + 1))) -
          compSmooth hs_half F hF hF0 (inclusion hsN (S j))) := by
      have h1 : inclusion hsN (D j) =
          compSmooth hs_half F hF hF0 (inclusion hsN (S (j + 1))) -
            compSmooth hs_half F hF hF0 (inclusion hsN (S j)) := by
        dsimp only [D]
        rw [map_sub, inclusion_compSmooth hs_half hsN, inclusion_compSmooth hs_half hsN]
      rw [← h1]
      exact ext (by simp only [toDistr_inclusion])
    rw [hinc_D]
    have hR : ∀ m : ℕ, ‖toZeroAtInftyCLM hs' (inclusion hsN (S m))‖ ≤ R_low := fun m ↦
      ((toZeroAtInftyCLM hs').le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hS_s_le_Mlow m) (norm_nonneg _))
    have h1 := hLipL2 (inclusion hsN (S (j + 1))) (inclusion hsN (S j)) (hR (j + 1)) (hR j)
    have hdiff_L2 : ‖inclusion hs0 (inclusion hsN (S (j + 1)) - inclusion hsN (S j))‖ =
        ‖dyadicBlock φ j u‖ := by
      rw [← norm_toLp_eq]; congr 1
      refine lp_eq_of_toDistr_eq_comp ?_
      rw [toDistr_toLp_inclusion hs0, coe_dyadicBlock, toDistr_sub, toDistr_inclusion,
        toDistr_inclusion]
      dsimp only [S]
      rw [toDistr_lowPassCLM, toDistr_lowPassCLM, Finset.sum_range_succ, add_sub_cancel_left]
    rwa [hdiff_L2] at h1
  have hD_HN : ∀ j : ℕ, ‖D j‖ ≤ C_D * (2 : ℝ) ^ (N * j) * ‖dyadicBlock φ j u‖ := fun j ↦ by
    set v : H^{N}(ℝ) := S j
    set d : H^{N}(ℝ) := S (j + 1) - S j
    have hDj_eq : D j = compSmooth hN_half F hF hF0 (v + d) - compSmooth hN_half F hF hF0 v := by
      dsimp only [D, v, d]; rw [add_sub_cancel]
    rw [hDj_eq, compSmooth_add_sub_eq_integral hN_half F hF hF0 v d]
    have hd_N : ‖d‖ ≤ K_N * (2 : ℝ) ^ (N * j) * ‖dyadicBlock φ j u‖ :=
      norm_lowPassCLM_succ_sub_le φ hσ0 hN0 j u
    have hd_s : ‖inclusion hsN d‖ ≤ K_s * (2 : ℝ) ^ (s * j) * ‖dyadicBlock φ j u‖ := by
      have heq : inclusion hsN d = lowPassCLM φ σ s (j + 1) u - lowPassCLM φ σ s j u := by
        dsimp only [d, S]; rw [map_sub, inclusion_lowPassCLM, inclusion_lowPassCLM]
      rw [heq]; exact norm_lowPassCLM_succ_sub_le φ hσ0 hs0 j u
    have hpt_θ : ∀ θ ∈ Set.uIoc (0 : ℝ) 1,
        ‖c₁₀ • realPartRCLM N d +
            mulCLM hN' (compSmooth hN_half G₁ hG₁ (sub_self _) (v + (θ : ℂ) • d))
              (realPartRCLM N d) +
            c₂₀ • imagPartRCLM N d +
            mulCLM hN' (compSmooth hN_half G₂ hG₂ (sub_self _) (v + (θ : ℂ) • d))
              (imagPartRCLM N d)‖ ≤
          C_D * (2 : ℝ) ^ (N * j) * ‖dyadicBlock φ j u‖ := fun θ hθ ↦ by
      rw [Set.uIoc_of_le zero_le_one] at hθ
      set uθ : H^{N}(ℝ) := v + (θ : ℂ) • d
      have hθ0 : 0 ≤ θ := hθ.1.le
      have hθ1 : θ ≤ 1 := hθ.2
      have huθ_s : ‖inclusion hsN uθ‖ ≤ M_low := by
        have htri : ‖inclusion hsN uθ‖ ≤
            ‖inclusion hsN (S j)‖ + θ * (‖inclusion hsN (S (j + 1))‖ + ‖inclusion hsN (S j)‖) := by
          dsimp only [uθ, v, d]
          rw [map_add, map_smul, map_sub]
          calc ‖inclusion hsN (S j) + (θ : ℂ) • (inclusion hsN (S (j + 1)) - inclusion hsN (S j))‖
              ≤ ‖inclusion hsN (S j)‖ +
                  ‖(θ : ℂ) • (inclusion hsN (S (j + 1)) - inclusion hsN (S j))‖ := norm_add_le _ _
            _ = ‖inclusion hsN (S j)‖ +
                  θ * ‖inclusion hsN (S (j + 1)) - inclusion hsN (S j)‖ := by
                rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hθ0]
            _ ≤ ‖inclusion hsN (S j)‖ +
                  θ * (‖inclusion hsN (S (j + 1))‖ + ‖inclusion hsN (S j)‖) := by
                gcongr; exact norm_sub_le _ _
        have hs1 := hS_s_norm j
        have hs2 := hS_s_norm (j + 1)
        have hθ_bd : θ * (‖inclusion hsN (S (j + 1))‖ + ‖inclusion hsN (S j)‖) ≤
            1 * (C_low * M + C_low * M) :=
          mul_le_mul hθ1 (add_le_add hs2 hs1) (by positivity) zero_le_one
        dsimp only [M_low]
        linarith [mul_nonneg hC_low0 hM]
      have huθ_N : ‖uθ‖ ≤ C_uN * (2 : ℝ) ^ ((N - s) * j) := by
        have hSj : ‖S j‖ ≤ C_bern * (2 : ℝ) ^ ((N - s) * j) * M := by
          have heq : S j = lowPassCLM φ s N j (inclusion hsσ u) := by
            dsimp only [S]; rw [lowPassCLM_inclusion]
          rw [heq]; exact (hbern j (inclusion hsσ u)).trans
            (mul_le_mul_of_nonneg_left huM (by positivity))
        have hSj1 : ‖S (j + 1)‖ ≤ C_bern * (2 : ℝ) ^ (N - s) * (2 : ℝ) ^ ((N - s) * j) * M := by
          have heq : S (j + 1) = lowPassCLM φ s N (j + 1) (inclusion hsσ u) := by
            dsimp only [S]; rw [lowPassCLM_inclusion]
          rw [heq]
          have hpow : (2 : ℝ) ^ ((N - s) * ((j + 1 : ℕ) : ℝ)) =
              (2 : ℝ) ^ (N - s) * (2 : ℝ) ^ ((N - s) * j) := by
            rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, Real.rpow_add two_pos, mul_comm]
          calc ‖lowPassCLM φ s N (j + 1) (inclusion hsσ u)‖
              ≤ C_bern * (2 : ℝ) ^ ((N - s) * ((j + 1 : ℕ) : ℝ)) * ‖inclusion hsσ u‖ :=
                hbern (j + 1) (inclusion hsσ u)
            _ ≤ C_bern * ((2 : ℝ) ^ (N - s) * (2 : ℝ) ^ ((N - s) * j)) * M := by rw [hpow]; gcongr
            _ = C_bern * (2 : ℝ) ^ (N - s) * (2 : ℝ) ^ ((N - s) * j) * M := by ring
        have hconv : uθ = ((1 - θ : ℝ) : ℂ) • S j + (θ : ℂ) • S (j + 1) := by
          dsimp only [uθ, v, d]
          rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul, smul_sub]; abel
        rw [hconv]
        calc ‖((1 - θ : ℝ) : ℂ) • S j + (θ : ℂ) • S (j + 1)‖
            ≤ (1 - θ) * ‖S j‖ + θ * ‖S (j + 1)‖ := by
              refine (norm_add_le _ _).trans ?_
              rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
                Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hθ0]
          _ ≤ 1 * (C_bern * (2 : ℝ) ^ ((N - s) * j) * M) +
                1 * (C_bern * (2 : ℝ) ^ (N - s) * (2 : ℝ) ^ ((N - s) * j) * M) :=
              add_le_add (mul_le_mul (by linarith) hSj (norm_nonneg _) zero_le_one)
                (mul_le_mul hθ1 hSj1 (norm_nonneg _) zero_le_one)
          _ = C_uN * (2 : ℝ) ^ ((N - s) * j) := by dsimp only [C_uN]; ring
      have hre_N : ‖realPartRCLM N d‖ ≤ K_N * (2 : ℝ) ^ (N * j) * ‖dyadicBlock φ j u‖ :=
        (norm_realPartRCLM_apply_le N d).trans hd_N
      have him_N : ‖imagPartRCLM N d‖ ≤ K_N * (2 : ℝ) ^ (N * j) * ‖dyadicBlock φ j u‖ :=
        (norm_imagPartRCLM_apply_le N d).trans hd_N
      have hre_s : ‖inclusion hsN (realPartRCLM N d)‖ ≤
          K_s * (2 : ℝ) ^ (s * j) * ‖dyadicBlock φ j u‖ := by
        have heq : inclusion hsN (realPartRCLM N d) = realPartRCLM s (inclusion hsN d) := by
          apply toZeroAtInftyCLM_injective hs'; ext x
          rw [toZeroAtInftyCLM_inclusion hs' hsN, toZeroAtInftyCLM_realPartRCLM,
            toZeroAtInftyCLM_realPartRCLM, toZeroAtInftyCLM_inclusion hs' hsN]
        rw [heq]; exact (norm_realPartRCLM_apply_le s _).trans hd_s
      have him_s : ‖inclusion hsN (imagPartRCLM N d)‖ ≤
          K_s * (2 : ℝ) ^ (s * j) * ‖dyadicBlock φ j u‖ := by
        have heq : inclusion hsN (imagPartRCLM N d) = imagPartRCLM s (inclusion hsN d) := by
          apply toZeroAtInftyCLM_injective hs'; ext x
          rw [toZeroAtInftyCLM_inclusion hs' hsN, toZeroAtInftyCLM_imagPartRCLM,
            toZeroAtInftyCLM_imagPartRCLM, toZeroAtInftyCLM_inclusion hs' hsN]
        rw [heq]; exact (norm_imagPartRCLM_apply_le s _).trans hd_s
      have hg1_s : ‖inclusion hsN (compSmooth hN_half G₁ hG₁ (sub_self _) uθ)‖ ≤ B₁ * M_low := by
        rw [inclusion_compSmooth hs_half hsN]
        exact (hB₁ _ huθ_s).trans (mul_le_mul_of_nonneg_left huθ_s hB₁0)
      have hg2_s : ‖inclusion hsN (compSmooth hN_half G₂ hG₂ (sub_self _) uθ)‖ ≤ B₂ * M_low := by
        rw [inclusion_compSmooth hs_half hsN]
        exact (hB₂ _ huθ_s).trans (mul_le_mul_of_nonneg_left huθ_s hB₂0)
      have hg1_N : ‖compSmooth hN_half G₁ hG₁ (sub_self _) uθ‖ ≤
          T₁ * (C_uN * (2 : ℝ) ^ ((N - s) * j)) :=
        (hT₁ uθ huθ_s).trans (mul_le_mul_of_nonneg_left huθ_N hT₁0)
      have hg2_N : ‖compSmooth hN_half G₂ hG₂ (sub_self _) uθ‖ ≤
          T₂ * (C_uN * (2 : ℝ) ^ ((N - s) * j)) :=
        (hT₂ uθ huθ_s).trans (mul_le_mul_of_nonneg_left huθ_N hT₂0)
      have hpow_comb : (2 : ℝ) ^ ((N - s) * j) * (2 : ℝ) ^ (s * j) = (2 : ℝ) ^ (N * j) := by
        rw [← Real.rpow_add two_pos]; congr 1; ring
      have hp1 : ‖mulCLM hN' (compSmooth hN_half G₁ hG₁ (sub_self _) uθ) (realPartRCLM N d)‖ ≤
          C_p * (B₁ * M_low * K_N + T₁ * C_uN * K_s) *
            (2 : ℝ) ^ (N * j) * ‖dyadicBlock φ j u‖ := by
        have h1 := hp_tame (compSmooth hN_half G₁ hG₁ (sub_self _) uθ) (realPartRCLM N d)
        calc _ ≤ C_p * ((B₁ * M_low) * (K_N * (2 : ℝ) ^ (N * j) * ‖dyadicBlock φ j u‖) +
                (T₁ * (C_uN * (2 : ℝ) ^ ((N - s) * j))) *
                  (K_s * (2 : ℝ) ^ (s * j) * ‖dyadicBlock φ j u‖)) := h1.trans (by gcongr)
          _ = C_p * (B₁ * M_low * K_N * (2 : ℝ) ^ (N * j) * ‖dyadicBlock φ j u‖ +
                T₁ * C_uN * K_s * ((2 : ℝ) ^ ((N - s) * j) * (2 : ℝ) ^ (s * j)) *
                  ‖dyadicBlock φ j u‖) := by ring
          _ = C_p * (B₁ * M_low * K_N + T₁ * C_uN * K_s) *
                (2 : ℝ) ^ (N * j) * ‖dyadicBlock φ j u‖ := by rw [hpow_comb]; ring
      have hp2 : ‖mulCLM hN' (compSmooth hN_half G₂ hG₂ (sub_self _) uθ) (imagPartRCLM N d)‖ ≤
          C_p * (B₂ * M_low * K_N + T₂ * C_uN * K_s) *
            (2 : ℝ) ^ (N * j) * ‖dyadicBlock φ j u‖ := by
        have h1 := hp_tame (compSmooth hN_half G₂ hG₂ (sub_self _) uθ) (imagPartRCLM N d)
        calc _ ≤ C_p * ((B₂ * M_low) * (K_N * (2 : ℝ) ^ (N * j) * ‖dyadicBlock φ j u‖) +
                (T₂ * (C_uN * (2 : ℝ) ^ ((N - s) * j))) *
                  (K_s * (2 : ℝ) ^ (s * j) * ‖dyadicBlock φ j u‖)) := h1.trans (by gcongr)
          _ = C_p * (B₂ * M_low * K_N * (2 : ℝ) ^ (N * j) * ‖dyadicBlock φ j u‖ +
                T₂ * C_uN * K_s * ((2 : ℝ) ^ ((N - s) * j) * (2 : ℝ) ^ (s * j)) *
                  ‖dyadicBlock φ j u‖) := by ring
          _ = C_p * (B₂ * M_low * K_N + T₂ * C_uN * K_s) *
                (2 : ℝ) ^ (N * j) * ‖dyadicBlock φ j u‖ := by rw [hpow_comb]; ring
      have hc1 : ‖c₁₀ • realPartRCLM N d‖ ≤
          ‖c₁₀‖ * (K_N * (2 : ℝ) ^ (N * j) * ‖dyadicBlock φ j u‖) := by rw [norm_smul]; gcongr
      have hc2 : ‖c₂₀ • imagPartRCLM N d‖ ≤
          ‖c₂₀‖ * (K_N * (2 : ℝ) ^ (N * j) * ‖dyadicBlock φ j u‖) := by rw [norm_smul]; gcongr
      have hsum4 : ∀ (a₁ a₂ a₃ a₄ : H^{N}(ℝ)),
          ‖a₁ + a₂ + a₃ + a₄‖ ≤ ‖a₁‖ + ‖a₂‖ + ‖a₃‖ + ‖a₄‖ := fun a₁ a₂ a₃ a₄ ↦ by
        linarith [norm_add_le (a₁ + a₂ + a₃) a₄, norm_add_le (a₁ + a₂) a₃, norm_add_le a₁ a₂]
      calc ‖c₁₀ • realPartRCLM N d +
              mulCLM hN' (compSmooth hN_half G₁ hG₁ (sub_self _) uθ) (realPartRCLM N d) +
              c₂₀ • imagPartRCLM N d +
              mulCLM hN' (compSmooth hN_half G₂ hG₂ (sub_self _) uθ) (imagPartRCLM N d)‖
          ≤ ‖c₁₀ • realPartRCLM N d‖ +
              ‖mulCLM hN' (compSmooth hN_half G₁ hG₁ (sub_self _) uθ) (realPartRCLM N d)‖ +
              ‖c₂₀ • imagPartRCLM N d‖ +
              ‖mulCLM hN' (compSmooth hN_half G₂ hG₂ (sub_self _) uθ) (imagPartRCLM N d)‖ :=
            hsum4 _ _ _ _
        _ ≤ ‖c₁₀‖ * (K_N * (2 : ℝ) ^ (N * j) * ‖dyadicBlock φ j u‖) +
              C_p * (B₁ * M_low * K_N + T₁ * C_uN * K_s) *
                (2 : ℝ) ^ (N * j) * ‖dyadicBlock φ j u‖ +
              ‖c₂₀‖ * (K_N * (2 : ℝ) ^ (N * j) * ‖dyadicBlock φ j u‖) +
              C_p * (B₂ * M_low * K_N + T₂ * C_uN * K_s) *
                (2 : ℝ) ^ (N * j) * ‖dyadicBlock φ j u‖ := by linarith
        _ = C_D * (2 : ℝ) ^ (N * j) * ‖dyadicBlock φ j u‖ := by dsimp only [C_D]; ring
    simpa only [sub_zero, abs_one, mul_one] using
      intervalIntegral.norm_integral_le_of_norm_le_const hpt_θ
  have hpt : ∀ k : ℕ,
      dyadicProfile φ σ (compSmooth hσ_half F hF hF0 u) k ≤
        (C_tot * envelopeNorm φ σ c u) * c k := fun k ↦ by
    rw [dyadicProfile_def, ← dyadicBlock_inclusion φ hsσ k]
    exact dyadicProfile_le_of_telescopic φ hN0 hsN hσ_lt_N (by linarith) hc hu_env
      hL₂0 hCD0 htele_lim hD_L2 hD_HN k
  refine ⟨hasEnvelopeBound_iff.2 ⟨C_tot * envelopeNorm φ σ c u, mul_nonneg hC_tot0 hMu0, hpt⟩,
    envelopeNorm_le_of_forall_le hc.pos hpt⟩

/-- **Frequency-envelope estimate for `expSubOne`** (`σ ≥ s > 3/2`, `0 < δ < 1`):
on `{u ∈ H^{σ}(ℝ) : ‖inclusion hsσ u‖ ≤ M}`, `expSubOne` preserves `HasEnvelopeBound φ σ c` with
`envelopeNorm φ σ c (expSubOne hσ u) ≤ C * envelopeNorm φ σ c u`. -/
theorem exists_envelopeNorm_expSubOne_le (φ : ContDiffBump (0 : ℝ)) {s σ δ : ℝ}
    (hs : 3 < 2 * s) (hsσ : s ≤ σ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (M : ℝ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {c : ℕ → ℝ}, IsSlowlyVaryingEnvelope δ c →
      ∀ {u : H^{σ}(ℝ)}, ‖inclusion hsσ u‖ ≤ M → HasEnvelopeBound φ σ c u →
        HasEnvelopeBound φ σ c
            (expSubOne (by rw [Module.finrank_self, Nat.cast_one]; linarith) u) ∧
          envelopeNorm φ σ c
              (expSubOne (by rw [Module.finrank_self, Nat.cast_one]; linarith) u) ≤
            C * envelopeNorm φ σ c u := by
  have hF : ContDiff ℝ ∞ (fun z : ℂ ↦ Complex.exp z - 1) :=
    ((Complex.contDiff_exp (𝕜 := ℂ) (n := ∞)).restrict_scalars ℝ).sub contDiff_const
  have hF0 : Complex.exp 0 - 1 = 0 := by simp
  obtain ⟨C, hC0, hcomp⟩ := exists_envelopeNorm_compSmooth_le φ hs hsσ hδ0 hδ1 _ hF hF0 M hM
  refine ⟨C, hC0, fun {c} hc {u} huM hu ↦ ?_⟩
  have hσ' : (Module.finrank ℝ ℝ : ℝ) < 2 * σ := by rw [Module.finrank_self, Nat.cast_one]; linarith
  have heq : expSubOne hσ' u =
      compSmooth (by linarith) (fun z : ℂ ↦ Complex.exp z - 1) hF hF0 u := by
    apply toZeroAtInftyCLM_injective hσ'
    ext x
    rw [toZeroAtInftyCLM_expSubOne, toZeroAtInftyCLM_compSmooth]
  rw [heq]
  exact hcomp hc huM hu

/-- Smooth cutoff `1 - χ_c(z)` agreeing with `1` on `{c ≤ ‖1 + z‖}` and vanishing near `-1`. -/
private def envCutoff (c₀ : ℝ) (z : ℂ) : ℝ :=
  if hc : 0 < c₀ then
    let r : ℝ := min c₀ 1
    let χ : ContDiffBump (-1 : ℂ) :=
      ⟨r / 4, r / 2, by positivity, by linarith [lt_min hc zero_lt_one]⟩
    1 - χ z
  else 0

private theorem contDiff_envCutoff (c₀ : ℝ) : ContDiff ℝ ∞ (envCutoff c₀) := by
  unfold envCutoff; split_ifs with hc
  · let χ : ContDiffBump (-1 : ℂ) :=
      ⟨min c₀ 1 / 4, min c₀ 1 / 2, by positivity, by linarith [lt_min hc zero_lt_one]⟩
    exact contDiff_const.sub χ.contDiff
  · exact contDiff_const

private theorem envCutoff_eq_one_of_le {c₀ : ℝ} (hc : 0 < c₀) {z : ℂ} (hz : c₀ ≤ ‖1 + z‖) :
    envCutoff c₀ z = 1 := by
  unfold envCutoff; rw [dite_eq_left_of_eq_true (eq_true hc)]; dsimp only
  let χ : ContDiffBump (-1 : ℂ) :=
    ⟨min c₀ 1 / 4, min c₀ 1 / 2, by positivity, by linarith [lt_min hc zero_lt_one]⟩
  have hdist : χ.rOut ≤ dist z (-1) := by
    rw [dist_eq_norm, sub_neg_eq_add, add_comm]; dsimp only [χ]; linarith [min_le_left c₀ 1, hc]
  rw [χ.zero_of_le_dist hdist, sub_zero]

private theorem envCutoff_eventually_zero {c₀ : ℝ} (hc : 0 < c₀) {z : ℂ}
    (hz : ‖1 + z‖ < min c₀ 1 / 4) : envCutoff c₀ =ᶠ[𝓝 z] fun _ ↦ 0 := by
  have hopen : IsOpen {w : ℂ | ‖1 + w‖ < min c₀ 1 / 4} :=
    isOpen_lt (continuous_norm.comp (continuous_const.add continuous_id)) continuous_const
  filter_upwards [hopen.mem_nhds hz] with w hw
  unfold envCutoff; rw [dite_eq_left_of_eq_true (eq_true hc)]; dsimp only
  let χ : ContDiffBump (-1 : ℂ) :=
    ⟨min c₀ 1 / 4, min c₀ 1 / 2, by positivity, by linarith [lt_min hc zero_lt_one]⟩
  have hmem : w ∈ closedBall (-1 : ℂ) χ.rIn := by
    rw [mem_closedBall, dist_eq_norm, sub_neg_eq_add, add_comm]; exact le_of_lt hw
  rw [χ.one_of_mem_closedBall hmem, sub_self]

/-- **Frequency-envelope estimate for `invOneAddSubOne`** (`σ ≥ s > 3/2`, `0 < δ < 1`):
whenever `c₀ > 0` and `∀ x, c₀ ≤ ‖1 + u(x)‖` with `‖inclusion hsσ u‖ ≤ M`,
`invOneAddSubOne` preserves `HasEnvelopeBound φ σ c` with
`envelopeNorm φ σ c (invOneAddSubOne _ c₀ u) ≤ C * envelopeNorm φ σ c u`. -/
theorem exists_envelopeNorm_invOneAddSubOne_le (φ : ContDiffBump (0 : ℝ)) {s σ δ : ℝ}
    (hs : 3 < 2 * s) (hsσ : s ≤ σ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (M : ℝ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {c : ℕ → ℝ}, IsSlowlyVaryingEnvelope δ c →
      ∀ {u : H^{σ}(ℝ)}, ‖inclusion hsσ u‖ ≤ M →
        (∀ x : ℝ, c₀ ≤ ‖1 + toZeroAtInftyCLM
          (by rw [Module.finrank_self, Nat.cast_one]; linarith) u x‖) →
        HasEnvelopeBound φ σ c u →
        HasEnvelopeBound φ σ c (invOneAddSubOne (by linarith) c₀ u) ∧
          envelopeNorm φ σ c (invOneAddSubOne (by linarith) c₀ u) ≤
            C * envelopeNorm φ σ c u := by
  let F : ℂ → ℂ := fun z ↦ (envCutoff c₀ z : ℂ) * ((1 + z)⁻¹ - 1)
  have hF0 : F 0 = 0 := by simp [F]
  have hF : ContDiff ℝ ∞ F := by
    rw [contDiff_iff_contDiffAt]; intro z
    by_cases hz : ‖1 + z‖ < min c₀ 1 / 4
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [envCutoff_eventually_zero hc₀ hz] with w hw; simp [F, hw]
    · push Not at hz
      have hne : 1 + z ≠ 0 := fun h0 ↦ by
        rw [h0, norm_zero] at hz; linarith [lt_min hc₀ zero_lt_one]
      have hinv : ContDiffAt ℝ ∞ (fun w : ℂ ↦ (1 + w)⁻¹ - 1) z :=
        (((contDiffAt_inv ℂ hne).comp z (contDiffAt_const.add contDiffAt_id)).restrict_scalars
          ℝ).sub contDiffAt_const
      exact (Complex.ofRealCLM.contDiff.comp (contDiff_envCutoff c₀)).contDiffAt.mul hinv
  obtain ⟨C, hC0, hcomp⟩ := exists_envelopeNorm_compSmooth_le φ hs hsσ hδ0 hδ1 F hF hF0 M hM
  refine ⟨C, hC0, fun {c} hc {u} huM hlb hu ↦ ?_⟩
  have hσ' : (Module.finrank ℝ ℝ : ℝ) < 2 * σ := by rw [Module.finrank_self, Nat.cast_one]; linarith
  have heq : invOneAddSubOne (by linarith) c₀ u = compSmooth (by linarith) F hF hF0 u := by
    apply toZeroAtInftyCLM_injective hσ'; ext x
    rw [toZeroAtInftyCLM_invOneAddSubOne (by linarith) hσ' hc₀ hlb x,
      toZeroAtInftyCLM_compSmooth]
    dsimp only [F]; rw [envCutoff_eq_one_of_le hc₀ (hlb x), Complex.ofReal_one, one_mul]
  rw [heq]; exact hcomp hc huM hu

/-- **Frequency-envelope estimate for `twoLogNormOneAdd`** (`σ ≥ s > 3/2`, `0 < δ < 1`):
whenever `c₀ > 0` and `∀ x, c₀ ≤ ‖1 + u(x)‖` with `‖inclusion hsσ u‖ ≤ M`,
`twoLogNormOneAdd` preserves `HasEnvelopeBound φ σ c` with
`envelopeNorm φ σ c (twoLogNormOneAdd _ c₀ u) ≤ C * envelopeNorm φ σ c u`. -/
theorem exists_envelopeNorm_twoLogNormOneAdd_le (φ : ContDiffBump (0 : ℝ)) {s σ δ : ℝ}
    (hs : 3 < 2 * s) (hsσ : s ≤ σ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (M : ℝ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {c : ℕ → ℝ}, IsSlowlyVaryingEnvelope δ c →
      ∀ {u : H^{σ}(ℝ)}, ‖inclusion hsσ u‖ ≤ M →
        (∀ x : ℝ, c₀ ≤ ‖1 + toZeroAtInftyCLM
          (by rw [Module.finrank_self, Nat.cast_one]; linarith) u x‖) →
        HasEnvelopeBound φ σ c u →
        HasEnvelopeBound φ σ c (twoLogNormOneAdd (by linarith) c₀ u) ∧
          envelopeNorm φ σ c (twoLogNormOneAdd (by linarith) c₀ u) ≤
            C * envelopeNorm φ σ c u := by
  let F : ℂ → ℂ := fun z ↦ ((envCutoff c₀ z * Real.log (Complex.normSq (1 + z)) : ℝ) : ℂ)
  have hF0 : F 0 = 0 := by simp [F]
  have hF : ContDiff ℝ ∞ F := by
    suffices hreal : ContDiff ℝ ∞
        (fun z : ℂ ↦ envCutoff c₀ z * Real.log (Complex.normSq (1 + z))) from
      Complex.ofRealCLM.contDiff.comp hreal
    rw [contDiff_iff_contDiffAt]; intro z
    by_cases hz : ‖1 + z‖ < min c₀ 1 / 4
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [envCutoff_eventually_zero hc₀ hz] with w hw; simp [hw]
    · push Not at hz
      have hne : 1 + z ≠ 0 := fun h0 ↦ by
        rw [h0, norm_zero] at hz; linarith [lt_min hc₀ zero_lt_one]
      have hnsq_ne : Complex.normSq (1 + z) ≠ 0 := (Complex.normSq_pos.2 hne).ne'
      have hnsq_smooth : ContDiff ℝ ∞ (fun w : ℂ ↦ Complex.normSq (1 + w)) := by
        have heq : (fun w : ℂ ↦ Complex.normSq (1 + w)) =
            fun w : ℂ ↦ (1 + Complex.reCLM w) * (1 + Complex.reCLM w) +
              Complex.imCLM w * Complex.imCLM w := by funext w; simp [Complex.normSq_apply]
        rw [heq]
        exact ((contDiff_const.add Complex.reCLM.contDiff).mul
          (contDiff_const.add Complex.reCLM.contDiff)).add
          (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
      exact (contDiff_envCutoff c₀).contDiffAt.mul (hnsq_smooth.contDiffAt.log hnsq_ne)
  obtain ⟨C, hC0, hcomp⟩ := exists_envelopeNorm_compSmooth_le φ hs hsσ hδ0 hδ1 F hF hF0 M hM
  refine ⟨C, hC0, fun {c} hc {u} huM hlb hu ↦ ?_⟩
  have hσ' : (Module.finrank ℝ ℝ : ℝ) < 2 * σ := by rw [Module.finrank_self, Nat.cast_one]; linarith
  have heq : twoLogNormOneAdd (by linarith) c₀ u = compSmooth (by linarith) F hF hF0 u := by
    apply toZeroAtInftyCLM_injective hσ'; ext x
    rw [toZeroAtInftyCLM_twoLogNormOneAdd (by linarith) hσ' hc₀ hlb x,
      toZeroAtInftyCLM_compSmooth]
    dsimp only [F]
    rw [envCutoff_eq_one_of_le hc₀ (hlb x), one_mul, ← Complex.sq_norm, Real.log_pow,
      Nat.cast_ofNat]
  rw [heq]; exact hcomp hc huM hu

end EnvelopeComposition

end BesselPotentialSpace
