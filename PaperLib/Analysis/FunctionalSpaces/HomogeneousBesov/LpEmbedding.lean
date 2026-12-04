/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.FunctionalSpaces.HomogeneousBesov.Realization

import PaperLib.Analysis.FunctionalSpaces.HomogeneousBesov.Hilbert
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.LittlewoodPaley
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.MeanInequalities
import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral

/-!
# Homogeneous Littlewood–Paley Square Function and `Lᵖ` Embeddings

Let `E` be a finite-dimensional real inner product space equipped with Lebesgue measure `volume` and
let `F` be a complex Hilbert space (or Banach space where Plancherel's identity is not required).
Building on `PaperLib.Analysis.FunctionalSpaces.HomogeneousBesov.Realization`, this module
establishes:

1. **Homogeneous Littlewood–Paley square function equivalence on `Lᵖ(E; F)` (`1 < p < ∞`):**
   lifting each dyadic block `\dot{Δ}_j` to a continuous linear operator
   `homLittlewoodPaleyBlockLp F φ j p` on `Lp F p volume`, we extend the inhomogeneous
   Littlewood–Paley inequality (`TauCeti.exists_eLpNorm_tsum_enorm_fourierMultiplierCLM_sq_rpow_le`)
   to the two-sided homogeneous equivalence `‖(∑' j : ℤ, ‖\dot{Δ}_j f‖²)^{1/2}‖_p ≍ ‖f‖_p` for
   `dim E ≥ 1` (`[Nontrivial E]`).
2. **Sharp `Lᵖ`–homogeneous-Besov embeddings:**
   * for `2 ≤ p < ∞`: `\dot{B}^0_{p, 2} ∩ \mathcal{S}'_h ↪ Lᵖ ↪ \dot{B}^0_{p, p}`;
   * for `1 < p ≤ 2`: `\dot{B}^0_{p, p} ∩ \mathcal{S}'_h ↪ Lᵖ ↪ \dot{B}^0_{p, 2}`.

The homogeneous fractional Laplacian `(-Δ)^{α/2}` and non-vacuity witnesses are developed in
`PaperLib.Analysis.FunctionalSpaces.HomogeneousBesov.FracLaplacian`.

## Main declarations

* `TemperedDistribution.homLittlewoodPaleyBlockLp`,
  `TemperedDistribution.toTemperedDistribution_homLittlewoodPaleyBlockLp`,
  `TemperedDistribution.exists_norm_homLittlewoodPaleyBlockLp_le`,
  `TemperedDistribution.exists_eLpNorm_homSquareFunction_le`,
  `TemperedDistribution.exists_eLpNorm_le_homSquareFunction`.
* `TemperedDistribution.exists_lp_of_memHomBesov_zero_two`,
  `TemperedDistribution.exists_homBesovSeminorm_zero_self_le_lp`,
  `TemperedDistribution.exists_lp_of_memHomBesov_zero_self`,
  `TemperedDistribution.exists_homBesovSeminorm_zero_two_le_lp`.
-/

public section

noncomputable section

open Metric Set MeasureTheory Filter Topology FourierTransform Module Distribution
open scoped ENNReal NNReal SchwartzMap InnerProductSpace ComplexInnerProductSpace

namespace TemperedDistribution

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### `Lᵖ` homogeneous Littlewood–Paley block operator -/

section BlockLp

variable [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

private theorem lp_eq_of_toTemperedDistribution_eq {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f g : Lp F p (volume : Measure E)} (h : (f : 𝓢'(E, F)) = (g : 𝓢'(E, F))) : f = g :=
  LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot <| by
    simpa only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply] using h

variable (F) in
/-- The `j`-th homogeneous Littlewood–Paley block `\dot{Δ}_j` acting as a continuous linear
operator `Lp F p volume →L[ℂ] Lp F p volume` (`1 ≤ p ≤ ∞`). -/
def homLittlewoodPaleyBlockLp (φ : ContDiffBump (0 : E)) (j : ℤ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp F p (volume : Measure E) →L[ℂ] Lp F p (volume : Measure E) :=
  let h := exists_homLittlewoodPaleyBlock_eq_and_norm_le (E := E) (F := F) φ
  LinearMap.mkContinuous
    { toFun := fun f ↦ (h.choose_spec.2 (p := p) j f).choose
      map_add' := fun f₁ f₂ ↦ lp_eq_of_toTemperedDistribution_eq <| by
        calc (((h.choose_spec.2 (p := p) j (f₁ + f₂)).choose :
                Lp F p (volume : Measure E)) : 𝓢'(E, F))
            = homLittlewoodPaleyBlock F φ j
                ((f₁ + f₂ : Lp F p (volume : Measure E)) : 𝓢'(E, F)) :=
              (h.choose_spec.2 (p := p) j (f₁ + f₂)).choose_spec.1.symm
          _ = homLittlewoodPaleyBlock F φ j (f₁ : 𝓢'(E, F)) +
                homLittlewoodPaleyBlock F φ j (f₂ : 𝓢'(E, F)) := by
              rw [Lp.toTemperedDistribution_add, map_add]
          _ = (((h.choose_spec.2 (p := p) j f₁).choose : Lp F p (volume : Measure E)) : 𝓢'(E, F)) +
                (((h.choose_spec.2 (p := p) j f₂).choose :
                  Lp F p (volume : Measure E)) : 𝓢'(E, F)) :=
              congrArg₂ (· + ·) (h.choose_spec.2 (p := p) j f₁).choose_spec.1
                (h.choose_spec.2 (p := p) j f₂).choose_spec.1
          _ = (((h.choose_spec.2 (p := p) j f₁).choose +
                (h.choose_spec.2 (p := p) j f₂).choose : Lp F p (volume : Measure E)) : 𝓢'(E, F)) :=
              (Lp.toTemperedDistribution_add _ _).symm
      map_smul' := fun c f ↦ lp_eq_of_toTemperedDistribution_eq <| by
        rw [RingHom.id_apply]
        calc (((h.choose_spec.2 (p := p) j (c • f)).choose :
                Lp F p (volume : Measure E)) : 𝓢'(E, F))
            = homLittlewoodPaleyBlock F φ j
                ((c • f : Lp F p (volume : Measure E)) : 𝓢'(E, F)) :=
              (h.choose_spec.2 (p := p) j (c • f)).choose_spec.1.symm
          _ = c • homLittlewoodPaleyBlock F φ j (f : 𝓢'(E, F)) := by
              rw [Lp.toTemperedDistribution_smul, map_smul]
          _ = c • (((h.choose_spec.2 (p := p) j f).choose :
                Lp F p (volume : Measure E)) : 𝓢'(E, F)) :=
              congrArg (c • ·) (h.choose_spec.2 (p := p) j f).choose_spec.1
          _ = ((c • (h.choose_spec.2 (p := p) j f).choose :
                Lp F p (volume : Measure E)) : 𝓢'(E, F)) :=
              (Lp.toTemperedDistribution_smul _ _).symm }
    h.choose (fun f ↦ (h.choose_spec.2 (p := p) j f).choose_spec.2)

/-- Compatibility of `homLittlewoodPaleyBlockLp` with `homLittlewoodPaleyBlock` in `𝓢'(E, F)`. -/
@[simp]
theorem toTemperedDistribution_homLittlewoodPaleyBlockLp (φ : ContDiffBump (0 : E)) (j : ℤ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : Lp F p (volume : Measure E)) :
    (homLittlewoodPaleyBlockLp F φ j p f : 𝓢'(E, F)) =
      homLittlewoodPaleyBlock F φ j (f : 𝓢'(E, F)) :=
  ((exists_homLittlewoodPaleyBlock_eq_and_norm_le (E := E) (F := F) φ).choose_spec.2 (p := p) j
    f).choose_spec.1.symm

/-- Uniform operator-norm bound on `homLittlewoodPaleyBlockLp` across all `1 ≤ p ≤ ∞` and
`j : ℤ`. -/
theorem exists_norm_homLittlewoodPaleyBlockLp_le (φ : ContDiffBump (0 : E)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] (j : ℤ),
      ‖homLittlewoodPaleyBlockLp (E := E) F φ j p‖ ≤ C := by
  let h := exists_homLittlewoodPaleyBlock_eq_and_norm_le (E := E) (F := F) φ
  exact ⟨h.choose, h.choose_spec.1, fun p _ j ↦ ContinuousLinearMap.opNorm_le_bound _
    h.choose_spec.1 fun f ↦ (h.choose_spec.2 (p := p) j f).choose_spec.2⟩

private theorem homLittlewoodPaleyBlockLp_toLp (φ : ContDiffBump (0 : E)) (j : ℤ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (ψ : 𝓢(E, F)) :
    homLittlewoodPaleyBlockLp F φ j p (ψ.toLp p volume) =
      (SchwartzMap.fourierMultiplierCLM F
        (fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) ψ).toLp p volume :=
  lp_eq_of_toTemperedDistribution_eq <| by
    rw [toTemperedDistribution_homLittlewoodPaleyBlockLp, Lp.toTemperedDistribution_toLp_eq,
      Lp.toTemperedDistribution_toLp_eq, homLittlewoodPaleyBlock_apply,
      fourierMultiplierCLM_toTemperedDistributionCLM_eq
        (φ.hasTemperateGrowth_ofReal_littlewoodPaley j) ψ]

end BlockLp

section BlockLpHilbert

variable [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

private theorem homLittlewoodPaleyBlockLp_two_eq_homogBlock (φ : ContDiffBump (0 : E)) (j : ℤ)
    (f : Lp F 2 (volume : Measure E)) :
    homLittlewoodPaleyBlockLp F φ j 2 f = Lp.homogBlock F φ j f :=
  lp_eq_of_toTemperedDistribution_eq <| by
    rw [toTemperedDistribution_homLittlewoodPaleyBlockLp, Lp.toTemperedDistribution_homogBlock]

private theorem homLittlewoodPaleyBlockLp_toLp_ae_eq_homogBlock (φ : ContDiffBump (0 : E)) (j : ℤ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (ψ : 𝓢(E, F)) :
    (homLittlewoodPaleyBlockLp F φ j p (ψ.toLp p volume) : E → F) =ᵐ[volume]
      (Lp.homogBlock F φ j (ψ.toLp 2 volume) : E → F) := by
  set Mψ := SchwartzMap.fourierMultiplierCLM F (fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) ψ
  rw [homLittlewoodPaleyBlockLp_toLp, ← homLittlewoodPaleyBlockLp_two_eq_homogBlock,
    homLittlewoodPaleyBlockLp_toLp]
  exact (Mψ.coeFn_toLp p volume).trans (Mψ.coeFn_toLp 2 volume).symm

end BlockLpHilbert

/-! ### Homogeneous Littlewood–Paley square function equivalence on `Lᵖ(E; F)` -/

section SquareFunction

variable [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

private lemma finset_lq_le_lp {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞) {p q : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) :
    (∑ i ∈ s, f i ^ q) ^ (1 / q) ≤ (∑ i ∈ s, f i ^ p) ^ (1 / p) := by
  have h := ENNReal.Lq_le_Lp_tsum (fun i : s ↦ f i) hp hpq
  simpa only [tsum_fintype, ← Finset.sum_coe_sort s] using h

private lemma tsum_sq_rpow_eq_iSup_Icc {a : ℤ → ℝ≥0∞} (lo : ℕ → ℤ) (hi : ℕ → ℤ)
    (hcov : ∀ s : Finset ℤ, ∃ N : ℕ, s ⊆ Finset.Icc (lo N) (hi N)) :
    (∑' j : ℤ, a j ^ 2) ^ (1 / 2 : ℝ) = ⨆ N : ℕ, (∑ j ∈ Finset.Icc (lo N) (hi N), a j ^ 2) ^
      (1 / 2 : ℝ) := by
  rw [← ENNReal.iSup_rpow_of_pos (by norm_num)]; congr 1; rw [tsum_eq_iSup_sum]
  refine le_antisymm (iSup_le fun s ↦ ?_) (iSup_le fun N ↦ le_iSup (fun s ↦ ∑ j ∈ s, a j ^ 2) _)
  obtain ⟨N, hN⟩ := hcov s
  exact (Finset.sum_le_sum_of_subset hN).trans (le_iSup (fun i ↦ ∑ j ∈ Finset.Icc (lo i) (hi i),
    a j ^ 2) N)

private lemma fourier_dilateLp {r : ℝ} (hr : 0 < r) (f : Lp F 2 (volume : Measure E)) :
    𝓕 (Measure.dilateLp volume 2 r hr f) =
      Measure.dilateLp volume 2 r⁻¹ (inv_pos.2 hr) (𝓕 f) := by
  refine DenseRange.induction_on
    (SchwartzMap.denseRange_toLpCLM (E := E) (F := F) (p := 2) (μ := volume) ENNReal.ofNat_ne_top)
    f (isClosed_eq ((Lp.fourierTransformₗᵢ E F).continuous.comp
      (Measure.dilateLp volume 2 r hr).continuous)
      ((Measure.dilateLp volume 2 r⁻¹ (inv_pos.2 hr)).continuous.comp
      (Lp.fourierTransformₗᵢ E F).continuous)) fun φ ↦ ?_
  change 𝓕 (Measure.dilateLp volume 2 r hr (φ.toLp 2 (volume : Measure E))) =
    Measure.dilateLp volume 2 r⁻¹ (inv_pos.2 hr) (𝓕 (φ.toLp 2 (volume : Measure E)))
  set c : ℝ := r ^ (-((finrank ℝ E : ℝ) / 2))
  have h2 : MemLp (fun x : E ↦ c • φ (r⁻¹ • x)) 2 volume := by
    refine MemLp.const_smul ?_ c
    rw [memLp_iff, Measure.eLpNorm_comp_inv_smul volume _ hr.ne']
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (φ.memLp 2 volume).eLpNorm_lt_top
  have hdil : Measure.dilateLp volume 2 r hr (φ.toLp 2 (volume : Measure E)) =
      h2.toLp (fun x : E ↦ c • φ (r⁻¹ • x)) := by
    apply Lp.ext
    filter_upwards [Measure.coeFn_dilateLp hr (φ.toLp 2 (volume : Measure E)),
      (Measure.quasiMeasurePreserving_smul (volume : Measure E) (inv_ne_zero hr.ne')).ae_eq_comp
        (φ.coeFn_toLp 2 (volume : Measure E)), h2.coeFn_toLp] with x h1 h2' h3
    simp only [Function.comp_apply] at h2'; rw [h1, h3, h2']; simp [c]
  rw [hdil, SchwartzMap.toLp_fourier_eq]
  apply Lp.ext
  have hint : Integrable (fun x : E ↦ c • φ (r⁻¹ • x)) volume :=
    (φ.integrable.comp_smul (inv_ne_zero hr.ne')).smul c
  have hfc_ae := hint.coeFn_fourier_toLp h2
  filter_upwards [hfc_ae,
    Measure.coeFn_dilateLp (inv_pos.2 hr) ((𝓕 φ).toLp 2 (volume : Measure E)),
    (Measure.quasiMeasurePreserving_smul (volume : Measure E)
      (inv_ne_zero (inv_pos.2 hr).ne')).ae_eq_comp
      ((𝓕 φ).coeFn_toLp 2 (volume : Measure E))] with ξ h1 h2' h3
  simp only [Function.comp_apply, inv_inv] at h1 h2' h3 ⊢
  have hfc : 𝓕 (fun x : E ↦ c • φ (r⁻¹ • x)) ξ = c • 𝓕 (fun x : E ↦ φ (r⁻¹ • x)) ξ := by
    simp only [Real.fourier_eq]; simp_rw [smul_comm (𝐞 _) c]; exact integral_smul c _
  rw [h1, h2', h3, hfc, TauCeti.fourier_comp_smul (φ : E → F) r⁻¹ ξ, smul_smul, inv_pow, abs_inv,
    abs_of_pos (pow_pos hr _), inv_inv, inv_inv]
  congr 1; simp only [c, ENNReal.toReal_ofNat]
  rw [Real.inv_rpow hr.le, ← Real.rpow_neg hr.le, neg_neg, ← Real.rpow_natCast,
    ← Real.rpow_add hr]
  congr 1; ring

private lemma dilateLp_homogBlock_eq (φ : ContDiffBump (0 : E)) (N k : ℕ)
    (f : Lp F 2 (volume : Measure E)) :
    Lp.homogBlock F φ ((k + 1 : ℕ) - (N : ℤ)) f =
      Measure.dilateLp volume 2 ((2 : ℝ) ^ N) (by positivity)
        (Lp.homogBlock F φ (k + 1 : ℕ)
          (Measure.dilateLp volume 2 (((2 : ℝ) ^ N)⁻¹) (by positivity) f)) := by
  have hr : 0 < (2 : ℝ) ^ N := by positivity
  refine (Lp.fourierTransformₗᵢ E F).injective ?_
  change 𝓕 (Lp.homogBlock F φ ((k + 1 : ℕ) - (N : ℤ)) f) =
    𝓕 (Measure.dilateLp volume 2 ((2 : ℝ) ^ N) hr
      (Lp.homogBlock F φ (k + 1 : ℕ) (Measure.dilateLp volume 2 (((2 : ℝ) ^ N)⁻¹) _ f)))
  rw [Lp.fourier_homogBlock, fourier_dilateLp hr, Lp.fourier_homogBlock,
    fourier_dilateLp (inv_pos.2 hr)]
  apply Lp.ext
  have hq1 := Measure.quasiMeasurePreserving_smul (volume : Measure E)
    (inv_ne_zero (inv_pos.2 hr).ne')
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (Lp.littlewoodPaleySymbol φ ((k + 1 : ℕ) - (N : ℤ)))
      (𝓕 f),
    Lp.littlewoodPaleySymbol_coeFn φ ((k + 1 : ℕ) - (N : ℤ)),
    Measure.coeFn_dilateLp (inv_pos.2 hr)
      ((Lp.littlewoodPaleySymbol φ (k + 1 : ℕ) •
        Measure.dilateLp volume 2 ((2 : ℝ) ^ N)⁻¹⁻¹ (inv_pos.2 (inv_pos.2 hr)) (𝓕 f) :
          Lp F 2 (volume : Measure E))),
    hq1.ae_eq_comp (Lp.coeFn_lpSMul (r := 2) (Lp.littlewoodPaleySymbol φ (k + 1 : ℕ))
      (Measure.dilateLp volume 2 ((2 : ℝ) ^ N)⁻¹⁻¹ (inv_pos.2 (inv_pos.2 hr)) (𝓕 f))),
    hq1.ae_eq_comp (Lp.littlewoodPaleySymbol_coeFn φ (k + 1 : ℕ)),
    hq1.ae_eq_comp (Measure.coeFn_dilateLp (inv_pos.2 (inv_pos.2 hr)) (𝓕 f))]
    with ξ h1 h2 h3 h4 h5 h6
  simp only [Function.comp_apply, inv_inv, Pi.smul_apply'] at h3 h4 h5 h6 ⊢
  rw [h1, Pi.smul_apply', h2, h3, h4, h5, h6, smul_smul, inv_mul_cancel₀ hr.ne', one_smul,
    smul_comm (((2 : ℝ) ^ N)⁻¹ ^ (-((finrank ℝ E : ℝ) / (2 : ℝ≥0∞).toReal)))]
  have hcancel : (((2 : ℝ) ^ N)⁻¹ ^ (-((finrank ℝ E : ℝ) / (2 : ℝ≥0∞).toReal))) *
      (((2 : ℝ) ^ N) ^ (-((finrank ℝ E : ℝ) / (2 : ℝ≥0∞).toReal))) = 1 := by
    rw [← Real.mul_rpow (inv_nonneg.2 hr.le) hr.le, inv_mul_cancel₀ hr.ne', Real.one_rpow]
  rw [smul_smul, hcancel, one_smul]; congr 1
  simp only [ContDiffBump.littlewoodPaley_apply]; congr 2
  · rw [smul_smul, ← zpow_natCast, zpow_sub₀ two_ne_zero, inv_div, div_eq_inv_mul, mul_comm]
  · rw [smul_smul, ← zpow_natCast,
      show ((k + 1 : ℕ) : ℤ) - (N : ℤ) - 1 = ((k + 1 : ℕ) - 1) - (N : ℤ) by omega,
      zpow_sub₀ two_ne_zero, inv_div, div_eq_inv_mul, mul_comm]

private lemma exists_eLpNorm_homSquareFunction_le_two [Nontrivial E] (φ : ContDiffBump (0 : E))
    {p : ℝ≥0∞} (hp1 : 1 < p) (hptop : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ f : Lp F 2 (volume : Measure E),
      eLpNorm (fun x ↦ (∑' j : ℤ, ‖Lp.homogBlock F φ j f x‖ₑ ^ 2) ^ (1 / 2 : ℝ)) p volume ≤
        C * eLpNorm f p volume := by
  obtain ⟨C, hC⟩ :=
    TauCeti.exists_eLpNorm_tsum_enorm_fourierMultiplierCLM_sq_rpow_le (V := E) (F := F) φ hp1 hptop
  refine ⟨C, fun f ↦ ?_⟩
  set G : ℕ → E → ℝ≥0∞ := fun N x ↦
    (∑ j ∈ Finset.Icc (1 - (N : ℤ)) (N : ℤ), ‖Lp.homogBlock F φ j f x‖ₑ ^ 2) ^ (1 / 2 : ℝ)
  have hmeas (N : ℕ) : AEMeasurable (G N) :=
    (Finset.aemeasurable_fun_sum _ fun _ _ ↦
      (Lp.aestronglyMeasurable _).eNorm.pow_const 2).pow_const _
  have hmono (x : E) : Monotone fun N ↦ G N x := fun a b hab ↦ ENNReal.rpow_le_rpow
    (Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc (by omega) (by omega))) (by norm_num)
  have hsup (x : E) : (∑' j : ℤ, ‖Lp.homogBlock F φ j f x‖ₑ ^ 2) ^ (1 / 2 : ℝ) = ⨆ N, G N x :=
    tsum_sq_rpow_eq_iSup_Icc (fun N ↦ 1 - (N : ℤ)) (fun N ↦ N) fun s ↦
      ⟨(s.sup Int.natAbs : ℕ) + 1, fun j hj ↦
        Finset.mem_Icc.2 (by have := Finset.le_sup (f := Int.natAbs) hj; omega)⟩
  simp_rw [hsup]
  rw [eLpNorm_iSup_eq_iSup_eLpNorm hmeas (.of_forall hmono)]
  refine iSup_le fun N ↦ ?_
  have hr : 0 < (2 : ℝ) ^ N := by positivity
  set g : Lp F 2 (volume : Measure E) :=
    Measure.dilateLp volume 2 (((2 : ℝ) ^ N)⁻¹) (inv_pos.2 hr) f
  let m : ℕ → Lp ℂ ∞ (volume : Measure E) := fun j ↦
    if j = 0 then Lp.lowPassSymbol φ 0 else Lp.littlewoodPaleySymbol φ (j : ℤ)
  have hm (j : ℕ) : m j =ᵐ[volume] fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ) := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact (Lp.lowPassSymbol_coeFn φ 0).mono fun ξ hξ ↦ by
        simp [m, hξ, φ.inhomogeneousLittlewoodPaley_zero]
    · exact (Lp.littlewoodPaleySymbol_coeFn φ (j : ℤ)).mono fun ξ hξ ↦ by
        simp only [m, hj.ne', ↓reduceIte, hξ, φ.inhomogeneousLittlewoodPaley_of_ne_zero hj.ne']
  have hm_succ (k : ℕ) : Lp.fourierMultiplierCLM F (m (k + 1)) = Lp.homogBlock F φ (k + 1 : ℕ) := by
    simp [m, Lp.homogBlock_def]
  set S : E → ℝ≥0∞ := fun x ↦ (∑' j : ℕ, ‖Lp.fourierMultiplierCLM F (m j) g x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)
  have hGN_le : G N ≤ᵐ[volume] fun x ↦
      ENNReal.ofReal (((2 : ℝ) ^ N) ^ (-((finrank ℝ E : ℝ) / 2))) * S (((2 : ℝ) ^ N)⁻¹ • x) := by
    filter_upwards [ae_all_iff.2 fun k : ℕ ↦
      Measure.coeFn_dilateLp hr (Lp.homogBlock F φ (k + 1 : ℕ) g)] with x hx
    have hreidx : ∑ j ∈ Finset.Icc (1 - (N : ℤ)) (N : ℤ), ‖Lp.homogBlock F φ j f x‖ₑ ^ 2 =
        ∑ k ∈ Finset.range (2 * N), ‖Lp.homogBlock F φ ((k + 1 : ℕ) - (N : ℤ)) f x‖ₑ ^ 2 :=
      (Finset.sum_bij (fun (k : ℕ) _ ↦ ((k + 1 : ℕ) : ℤ) - (N : ℤ))
        (fun k hk ↦ Finset.mem_Icc.2 (by simp only [Finset.mem_range] at hk; omega))
        (fun _ _ _ _ h ↦ by omega)
        (fun j hj ↦ ⟨(j + N - 1).toNat, Finset.mem_range.2
          (by simp only [Finset.mem_Icc] at hj; omega), by simp only [Finset.mem_Icc] at hj; omega⟩)
        (fun _ _ ↦ rfl)).symm
    have hterm (k : ℕ) : ‖Lp.homogBlock F φ ((k + 1 : ℕ) - (N : ℤ)) f x‖ₑ =
        ENNReal.ofReal (((2 : ℝ) ^ N) ^ (-((finrank ℝ E : ℝ) / 2))) *
          ‖Lp.fourierMultiplierCLM F (m (k + 1)) g (((2 : ℝ) ^ N)⁻¹ • x)‖ₑ := by
      rw [dilateLp_homogBlock_eq φ N k f, hx k, hm_succ k, eNorm_smul,
        Real.eNorm_eq_ofReal (by positivity), ENNReal.toReal_ofNat]
    simp only [G, S, hreidx, hterm, mul_pow, ← Finset.mul_sum]
    rw [one_div, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      show (ENNReal.ofReal (((2 : ℝ) ^ N) ^ (-((finrank ℝ E : ℝ) / 2))) ^ 2) ^ (2⁻¹ : ℝ) =
        ENNReal.ofReal (((2 : ℝ) ^ N) ^ (-((finrank ℝ E : ℝ) / 2))) by
          rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num]
    gcongr
    calc ∑ k ∈ Finset.range (2 * N),
            ‖Lp.fourierMultiplierCLM F (m (k + 1)) g (((2 : ℝ) ^ N)⁻¹ • x)‖ₑ ^ 2
        = ∑ j ∈ (Finset.range (2 * N)).image (· + 1),
            ‖Lp.fourierMultiplierCLM F (m j) g (((2 : ℝ) ^ N)⁻¹ • x)‖ₑ ^ 2 := by
          rw [Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
      _ ≤ ∑' j : ℕ, ‖Lp.fourierMultiplierCLM F (m j) g (((2 : ℝ) ^ N)⁻¹ • x)‖ₑ ^ 2 :=
          sum_le_tsum _
  have hg_eLp : eLpNorm g p volume =
      ENNReal.ofReal (((2 : ℝ) ^ N) ^ ((finrank ℝ E : ℝ) / 2)) *
        ENNReal.ofReal ((((2 : ℝ) ^ N)⁻¹) ^ ((finrank ℝ E : ℝ) / p.toReal)) *
        eLpNorm f p volume := by
    rw [eLpNorm_congr_ae (Measure.coeFn_dilateLp (inv_pos.2 hr) f),
      show (fun x : E ↦ (((2 : ℝ) ^ N)⁻¹ ^ (-((finrank ℝ E : ℝ) / (2 : ℝ≥0∞).toReal))) •
          f ((((2 : ℝ) ^ N)⁻¹)⁻¹ • x)) =
        (((2 : ℝ) ^ N)⁻¹ ^ (-((finrank ℝ E : ℝ) / (2 : ℝ≥0∞).toReal))) •
          fun x : E ↦ f ((((2 : ℝ) ^ N)⁻¹)⁻¹ • x) from rfl,
      eLpNorm_const_smul, Measure.eLpNorm_comp_inv_smul volume (f : E → F) (inv_ne_zero hr.ne'),
      ← mul_assoc]
    congr 1
    simp only [ENNReal.toReal_ofNat, abs_of_pos (inv_pos.2 hr), Real.inv_rpow hr.le,
      ← Real.rpow_neg hr.le, neg_neg]
    rw [Real.eNorm_eq_ofReal (by positivity)]
  set rhs : E → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal (((2 : ℝ) ^ N) ^ (-((finrank ℝ E : ℝ) / 2))) * S (((2 : ℝ) ^ N)⁻¹ • x)
  calc eLpNorm (G N) p volume
      ≤ eLpNorm rhs p volume :=
        eLpNorm_mono_eNorm_ae (hmeas N).aestronglyMeasurable
          (hGN_le.mono fun _ hx ↦ by simpa only [eNorm_eq_self] using hx)
    _ = ENNReal.ofReal (((2 : ℝ) ^ N) ^ (-((finrank ℝ E : ℝ) / 2))) *
          ENNReal.ofReal (((2 : ℝ) ^ N) ^ ((finrank ℝ E : ℝ) / p.toReal)) * eLpNorm S p volume := by
        rw [eLpNorm_const_mul_ennreal_of_pos (zero_lt_one.trans hp1),
          Measure.eLpNorm_comp_inv_smul volume S hr.ne', abs_of_pos hr, mul_assoc]
    _ ≤ ENNReal.ofReal (((2 : ℝ) ^ N) ^ (-((finrank ℝ E : ℝ) / 2))) *
          ENNReal.ofReal (((2 : ℝ) ^ N) ^ ((finrank ℝ E : ℝ) / p.toReal)) *
          (C * eLpNorm g p volume) := by gcongr; exact hC m hm g
    _ = C * eLpNorm f p volume := by
        rw [hg_eLp, show ∀ a b c d e : ℝ≥0∞, a * b * (c * (d * e * eLpNorm f p volume)) =
          c * ((a * d) * (b * e) * eLpNorm f p volume) by intros; ring]
        rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hr, neg_add_cancel,
          Real.rpow_zero, ENNReal.ofReal_one, ← ENNReal.ofReal_mul (by positivity),
          ← Real.mul_rpow hr.le (inv_nonneg.2 hr.le), mul_inv_cancel₀ hr.ne', Real.one_rpow,
          ENNReal.ofReal_one, one_mul, one_mul]

private lemma banded_sum_Icc_le (L N : ℕ) (a b : ℤ → ℝ≥0∞) :
    ∑ j ∈ Finset.Ioc (-(N : ℤ)) N, ∑ k ∈ Finset.Ioo (j - L) (j + L), a j * b k ≤
      (2 * L : ℝ≥0∞) * ((∑' j : ℤ, a j ^ 2) ^ (1 / 2 : ℝ) *
        (∑' k : ℤ, b k ^ 2) ^ (1 / 2 : ℝ)) := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp
  have hrew (j : ℤ) : ∑ k ∈ Finset.Ioo (j - L) (j + L), a j * b k =
      ∑ m ∈ Finset.Ioo (-(L : ℤ)) L, a j * b (j + m) :=
    (Finset.sum_bij (fun m _ ↦ j + m)
      (fun m hm ↦ Finset.mem_Ioo.2 (by simp only [Finset.mem_Ioo] at hm; omega))
      (fun _ _ _ _ h ↦ by omega)
      (fun k hk ↦ ⟨k - j, Finset.mem_Ioo.2 (by simp only [Finset.mem_Ioo] at hk; omega), by omega⟩)
      (fun _ _ ↦ rfl)).symm
  simp_rw [hrew]; rw [Finset.sum_comm]
  calc ∑ m ∈ Finset.Ioo (-(L : ℤ)) L, ∑ j ∈ Finset.Ioc (-(N : ℤ)) N, a j * b (j + m)
      ≤ ∑ _m ∈ Finset.Ioo (-(L : ℤ)) L,
          ((∑' j : ℤ, a j ^ 2) ^ (1 / 2 : ℝ) * (∑' k : ℤ, b k ^ 2) ^ (1 / 2 : ℝ)) := by
        refine Finset.sum_le_sum fun m _ ↦ (ENNReal.inner_le_Lp_mul_Lq _ a (fun j ↦ b (j + m))
          Real.HolderConjugate.two_two).trans ?_
        gcongr
        · simpa only [ENNReal.rpow_two] using sum_le_tsum (Finset.Ioc (-(N : ℤ)) N)
        · calc ∑ j ∈ Finset.Ioc (-(N : ℤ)) N, b (j + m) ^ (2 : ℝ)
              = ∑ k ∈ (Finset.Ioc (-(N : ℤ)) N).image (fun j : ℤ ↦ j + m), b k ^ 2 := by
                rw [Finset.sum_image (fun _ _ _ _ h ↦ add_left_injective m h)]; simp
            _ ≤ ∑' k : ℤ, b k ^ 2 := sum_le_tsum _
    _ ≤ (2 * L : ℝ≥0∞) *
          ((∑' j : ℤ, a j ^ 2) ^ (1 / 2 : ℝ) * (∑' k : ℤ, b k ^ 2) ^ (1 / 2 : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]; gcongr
        exact_mod_cast (by rw [Int.card_Ioo]; omega : (Finset.Ioo (-(L : ℤ)) L).card ≤ 2 * L)

private lemma exists_eLpNorm_le_homSquareFunction_two [Nontrivial E] (φ : ContDiffBump (0 : E))
    {p : ℝ≥0∞} (hp1 : 1 < p) (hptop : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ f : Lp F 2 (volume : Measure E),
      eLpNorm f p volume ≤ C *
        eLpNorm (fun x ↦ (∑' j : ℤ, ‖Lp.homogBlock F φ j f x‖ₑ ^ 2) ^ (1 / 2 : ℝ)) p volume := by
  set P := p.toReal
  have hP : 1 < P := by simpa using (ENNReal.toReal_lt_toReal (by norm_num) hptop).2 hp1
  set q := ENNReal.ofReal (P / (P - 1))
  have hq : 1 < q := ENNReal.one_lt_ofReal.2 (by rw [lt_div_iff₀ (by linarith)]; linarith)
  have hpq : p.HolderConjugate q := by
    refine ENNReal.HolderConjugate.of_toReal ?_
    rw [ENNReal.toReal_ofReal (div_nonneg (by linarith) (by linarith))]
    exact Real.HolderConjugate.conjExponent hP
  obtain ⟨C, hC⟩ :=
    exists_eLpNorm_homSquareFunction_le_two (E := E) (F := F) φ hq ENNReal.ofReal_ne_top
  obtain ⟨L', _, hL'⟩ := Lp.exists_littlewoodPaley_mul_eq_zero φ
  refine ⟨2 * L' * C, fun f ↦ ?_⟩
  set S : Lp F 2 (volume : Measure E) → E → ℝ≥0∞ := fun u x ↦
    (∑' j : ℤ, ‖Lp.homogBlock F φ j u x‖ₑ ^ 2) ^ (1 / 2 : ℝ)
  have hS : ∀ u, AEMeasurable (S u) := fun u ↦
    (AEMeasurable.tsum fun j ↦ (Lp.aestronglyMeasurable _).eNorm.pow_const 2).pow_const _
  have hinner_j (j : ℤ) (u v : Lp F 2 (volume : Measure E)) :
      ⟪Lp.homogBlock F φ j u, v⟫_ℂ =
        ∑ k ∈ Finset.Ioo (j - L') (j + L'), ⟪Lp.homogBlock F φ j u, Lp.homogBlock F φ k v⟫_ℂ := by
    have hrepro := congrArg (· u) (Lp.sum_homogBlock_comp_eq_self (F := F) φ hL' j)
    rw [ContinuousLinearMap.comp_apply, sum_apply] at hrepro
    conv_lhs => rw [← hrepro]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← ContinuousLinearMap.adjoint_inner_right, Lp.adjoint_homogBlock]
  have hpair_le (u v : Lp F 2 (volume : Measure E)) :
      ‖⟪u, v⟫_ℂ‖ₑ ≤ 2 * L' * ∫⁻ x, S u x * S v x := by
    refine le_of_tendsto' ((continuous_eNorm.tendsto _).comp
      ((Lp.tendsto_sum_homogBlock_Ioc φ u).inner tendsto_const_nhds)) fun N ↦ ?_
    have hmeas_jk (j k : ℤ) :
        AEMeasurable (fun x ↦ ‖Lp.homogBlock F φ j u x‖ₑ * ‖Lp.homogBlock F φ k v x‖ₑ) :=
      (Lp.aestronglyMeasurable _).eNorm.mul (Lp.aestronglyMeasurable _).eNorm
    calc ‖⟪∑ j ∈ Finset.Ioc (-(N : ℤ)) N, Lp.homogBlock F φ j u, v⟫_ℂ‖ₑ
        = ‖∑ j ∈ Finset.Ioc (-(N : ℤ)) N, ∑ k ∈ Finset.Ioo (j - L') (j + L'),
            ∫ x, ⟪Lp.homogBlock F φ j u x, Lp.homogBlock F φ k v x⟫_ℂ‖ₑ := by
          rw [sum_inner]
          exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by
            rw [hinner_j]; simp only [L2.inner_def])
      _ ≤ ∑ j ∈ Finset.Ioc (-(N : ℤ)) N, ∑ k ∈ Finset.Ioo (j - L') (j + L'),
            ∫⁻ x, ‖Lp.homogBlock F φ j u x‖ₑ * ‖Lp.homogBlock F φ k v x‖ₑ :=
          (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ (eNorm_sum_le _ _).trans
            (Finset.sum_le_sum fun k _ ↦ (eNorm_integral_le_lintegral_eNorm _).trans
              (lintegral_mono fun x ↦ eNorm_inner_le_eNorm _ _)))
      _ = ∫⁻ x, ∑ j ∈ Finset.Ioc (-(N : ℤ)) N, ∑ k ∈ Finset.Ioo (j - L') (j + L'),
            ‖Lp.homogBlock F φ j u x‖ₑ * ‖Lp.homogBlock F φ k v x‖ₑ := by
          rw [lintegral_finsetSum' _ fun j _ ↦ Finset.aemeasurable_fun_sum _ fun k _ ↦ hmeas_jk j k]
          exact Finset.sum_congr rfl fun j _ ↦ (lintegral_finsetSum' _ fun k _ ↦ hmeas_jk j k).symm
      _ ≤ ∫⁻ x, (2 * L' : ℝ≥0∞) * (S u x * S v x) :=
          lintegral_mono fun x ↦ banded_sum_Icc_le L' N _ _
      _ = 2 * L' * ∫⁻ x, S u x * S v x := lintegral_const_mul' _ _ (by finiteness)
  refine (Lp.aestronglyMeasurable f).eLpNorm_le_of_forall_enorm_integral_inner_le (𝕜 := ℂ)
    (q' := q) hptop fun g s hs hgs hg ↦ ?_
  have hg2 : MemLp g 2 volume := hg.mono_exponent_of_measure_support_ne_top hgs hs le_top
  set G := hg2.toLp g
  have hGg : (G : E → F) =ᵐ[volume] g := hg2.coeFn_toLp
  have hpair : ∫ x, ⟪f x, g x⟫_ℂ = ⟪f, G⟫_ℂ := by
    rw [L2.inner_def]; exact integral_congr_ae (hGg.mono fun x hx ↦ by simp only [hx])
  have hHolder : ∫⁻ x, S f x * S G x ≤ eLpNorm (S f) p volume * eLpNorm (S G) q volume := by
    have h := eLpNorm_le_eLpNorm_mul_eLpNorm_of_eNorm_of_pos (μ := volume) (p := p) (q := q)
      (r := 1) (fun a b : ℝ≥0∞ ↦ a * b) 1 (f := S f) (g := S G)
      (fun _ _ ↦ ((hS f).mul (hS G)).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by simp) zero_lt_one
    have heq : eLpNorm (fun x ↦ S f x * S G x) 1 volume = ∫⁻ x, S f x * S G x := by
      rw [eLpNorm_one_eq_lintegral_eNorm (f := fun x ↦ S f x * S G x)
        ((hS f).mul (hS G)).aestronglyMeasurable]
      simp only [eNorm_eq_self]
    rw [heq, one_mul] at h; exact h
  rw [hpair]
  calc ‖⟪f, G⟫_ℂ‖ₑ ≤ 2 * L' * ∫⁻ x, S f x * S G x := hpair_le f G
    _ ≤ 2 * L' * (eLpNorm (S f) p volume * eLpNorm (S G) q volume) := by gcongr
    _ ≤ 2 * L' * (eLpNorm (S f) p volume * (C * eLpNorm g q volume)) := by
        gcongr; rw [← eLpNorm_congr_ae hGg]; exact hC G
    _ = ↑(2 * L' * C) * eLpNorm (S f) p volume * eLpNorm g q volume := by push_cast; ring

private lemma homSquareFunction_add_ae (φ : ContDiffBump (0 : E)) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u v : Lp F p (volume : Measure E)) :
    (fun x ↦ (∑' j : ℤ, ‖homLittlewoodPaleyBlockLp F φ j p (u + v) x‖ₑ ^ 2) ^ (1 / 2 : ℝ))
      ≤ᵐ[volume] fun x ↦
        (∑' j : ℤ, ‖homLittlewoodPaleyBlockLp F φ j p u x‖ₑ ^ 2) ^ (1 / 2 : ℝ) +
          (∑' j : ℤ, ‖homLittlewoodPaleyBlockLp F φ j p v x‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
  filter_upwards [ae_all_iff.2 fun j : ℤ ↦
    Lp.coeFn_add (homLittlewoodPaleyBlockLp F φ j p u) (homLittlewoodPaleyBlockLp F φ j p v)]
    with x hx
  have h2 : (∑' j : ℤ, ‖homLittlewoodPaleyBlockLp F φ j p (u + v) x‖ₑ ^ 2) ^ (1 / 2 : ℝ) ≤
      (∑' j : ℤ, (‖homLittlewoodPaleyBlockLp F φ j p u x‖ₑ +
        ‖homLittlewoodPaleyBlockLp F φ j p v x‖ₑ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    simp_rw [← ENNReal.rpow_two]
    refine ENNReal.rpow_le_rpow (tsum_le_tsum fun j ↦ ENNReal.rpow_le_rpow ?_ (by norm_num))
      (by norm_num)
    rw [map_add, hx j, Pi.add_apply]; exact eNorm_add_le _ _
  have hlp := ENNReal.Lp_add_le_tsum (fun j ↦ ‖homLittlewoodPaleyBlockLp F φ j p u x‖ₑ)
    (fun j ↦ ‖homLittlewoodPaleyBlockLp F φ j p v x‖ₑ) one_le_two
  simpa only [ENNReal.rpow_two] using h2.trans hlp

/-- **Homogeneous Littlewood–Paley square function upper bound on `Lᵖ(E; F)` (`1 < p < ∞`).** -/
theorem exists_eLpNorm_homSquareFunction_le [Nontrivial E] (φ : ContDiffBump (0 : E))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hptop : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ f : Lp F p (volume : Measure E),
      eLpNorm (fun x ↦ (∑' j : ℤ, ‖homLittlewoodPaleyBlockLp F φ j p f x‖ₑ ^ 2) ^ (1 / 2 : ℝ)) p
        volume ≤ C * eLpNorm f p volume := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_homSquareFunction_le_two (E := E) (F := F) φ hp1 hptop
  obtain ⟨C_LP, hCLP_nonneg, hCLP⟩ := exists_norm_homLittlewoodPaleyBlockLp_le (E := E) (F := F) φ
  refine ⟨C, fun f ↦ ?_⟩
  set G : ℕ → Lp F p (volume : Measure E) → E → ℝ≥0∞ := fun N u x ↦
    (∑ j ∈ Finset.Icc (-(N : ℤ)) N, ‖homLittlewoodPaleyBlockLp F φ j p u x‖ₑ ^ 2) ^ (1 / 2 : ℝ)
  have hG_meas (N : ℕ) (u : Lp F p (volume : Measure E)) : AEMeasurable (G N u) :=
    (Finset.aemeasurable_fun_sum _ fun j _ ↦
      (Lp.aestronglyMeasurable _).eNorm.pow_const 2).pow_const _
  have hG_mono (u : Lp F p (volume : Measure E)) (x : E) : Monotone fun N ↦ G N u x :=
    fun a b hab ↦ ENNReal.rpow_le_rpow
      (Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc (by omega) (by omega))) (by norm_num)
  have hG_sup (x : E) :
      (∑' j : ℤ, ‖homLittlewoodPaleyBlockLp F φ j p f x‖ₑ ^ 2) ^ (1 / 2 : ℝ) = ⨆ N, G N f x :=
    tsum_sq_rpow_eq_iSup_Icc (fun N ↦ -(N : ℤ)) (fun N ↦ N) fun s ↦
      ⟨(s.sup Int.natAbs : ℕ), fun j hj ↦
        Finset.mem_Icc.2 (by have := Finset.le_sup (f := Int.natAbs) hj; omega)⟩
  simp_rw [hG_sup]
  rw [eLpNorm_iSup_eq_iSup_eLpNorm (fun N ↦ hG_meas N f) (.of_forall (hG_mono f))]
  refine iSup_le fun N ↦ ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  set M_N : ℝ := (2 * (N : ℝ) + 1) * C_LP
  have hM_N : 0 ≤ M_N := by positivity
  set δ : ℝ := (ε : ℝ) / ((C : ℝ) + M_N + 1)
  have hδ : 0 < δ := div_pos (NNReal.coe_pos.2 hε) (by positivity)
  obtain ⟨ψ, hψ_dist⟩ :=
    (SchwartzMap.denseRange_toLpCLM (E := E) (F := F) (p := p) (μ := volume) hptop).exists_dist_lt
      f hδ
  set g : Lp F p (volume : Measure E) := ψ.toLp p volume
  have hG_tri : G N f ≤ᵐ[volume] G N g + G N (f - g) := by
    filter_upwards [ae_all_iff.2 fun j : ℤ ↦ Lp.coeFn_add (homLittlewoodPaleyBlockLp F φ j p g)
      (homLittlewoodPaleyBlockLp F φ j p (f - g))] with x hx
    have h2 : G N f x ≤ (∑ j ∈ Finset.Icc (-(N : ℤ)) N,
        (‖homLittlewoodPaleyBlockLp F φ j p g x‖ₑ +
          ‖homLittlewoodPaleyBlockLp F φ j p (f - g) x‖ₑ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
      simp_rw [G, ← ENNReal.rpow_two]
      refine ENNReal.rpow_le_rpow (Finset.sum_le_sum fun j _ ↦ ENNReal.rpow_le_rpow ?_
        (by norm_num)) (by norm_num)
      rw [show homLittlewoodPaleyBlockLp F φ j p f = homLittlewoodPaleyBlockLp F φ j p g +
        homLittlewoodPaleyBlockLp F φ j p (f - g) by rw [← map_add, add_sub_cancel], hx j,
        Pi.add_apply]
      exact eNorm_add_le _ _
    have hlp := ENNReal.Lp_add_le (Finset.Icc (-(N : ℤ)) N)
      (fun j ↦ ‖homLittlewoodPaleyBlockLp F φ j p g x‖ₑ)
      (fun j ↦ ‖homLittlewoodPaleyBlockLp F φ j p (f - g) x‖ₑ) one_le_two
    simpa only [G, Pi.add_apply, ENNReal.rpow_two] using h2.trans hlp
  have hGN_g : eLpNorm (G N g) p volume ≤ C * eLpNorm g p volume := by
    have hS_ae : G N g ≤ᵐ[volume] fun x ↦
        (∑' j : ℤ, ‖Lp.homogBlock F φ j (ψ.toLp 2 volume) x‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
      filter_upwards [ae_all_iff.2 fun j : ℤ ↦
        homLittlewoodPaleyBlockLp_toLp_ae_eq_homogBlock φ j p ψ] with x hx
      refine ENNReal.rpow_le_rpow ?_ (by norm_num)
      calc ∑ j ∈ Finset.Icc (-(N : ℤ)) N, ‖homLittlewoodPaleyBlockLp F φ j p g x‖ₑ ^ 2
          = ∑ j ∈ Finset.Icc (-(N : ℤ)) N, ‖Lp.homogBlock F φ j (ψ.toLp 2 volume) x‖ₑ ^ 2 :=
            Finset.sum_congr rfl fun j _ ↦ congrArg (‖·‖ₑ ^ 2) (hx j)
        _ ≤ ∑' j : ℤ, ‖Lp.homogBlock F φ j (ψ.toLp 2 volume) x‖ₑ ^ 2 := sum_le_tsum _
    calc eLpNorm (G N g) p volume
        ≤ eLpNorm (fun x ↦ (∑' j : ℤ, ‖Lp.homogBlock F φ j (ψ.toLp 2 volume) x‖ₑ ^ 2) ^
            (1 / 2 : ℝ)) p volume :=
          eLpNorm_mono_eNorm_ae (hG_meas N g).aestronglyMeasurable
            (hS_ae.mono fun _ hx ↦ by rw [eNorm_eq_self]; exact hx)
      _ ≤ C * eLpNorm (ψ.toLp 2 volume : E → F) p volume := hC (ψ.toLp 2 volume)
      _ = C * eLpNorm g p volume := by
          rw [eLpNorm_congr_ae ((ψ.coeFn_toLp 2 volume).trans (ψ.coeFn_toLp p volume).symm)]
  have hGN_diff : eLpNorm (G N (f - g)) p volume ≤ ENNReal.ofReal M_N * ‖f - g‖ₑ := by
    have hpt (x : E) : G N (f - g) x ≤
        ∑ j ∈ Finset.Icc (-(N : ℤ)) N, ‖homLittlewoodPaleyBlockLp F φ j p (f - g) x‖ₑ := by
      simpa only [G, one_div, inv_one, ENNReal.rpow_one, ENNReal.rpow_two] using
        finset_lq_le_lp (Finset.Icc (-(N : ℤ)) N)
          (fun j ↦ ‖homLittlewoodPaleyBlockLp F φ j p (f - g) x‖ₑ) zero_lt_one one_le_two
    calc eLpNorm (G N (f - g)) p volume
        ≤ ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
            eLpNorm (fun x ↦ ‖homLittlewoodPaleyBlockLp F φ j p (f - g) x‖ₑ) p volume :=
          (eLpNorm_mono_eNorm (hG_meas N (f - g)).aestronglyMeasurable
            (fun x ↦ by rw [eNorm_eq_self, eNorm_eq_self, Finset.sum_apply]; exact hpt x)).trans
            (eLpNorm_sum_le Fact.out)
      _ ≤ ∑ _j ∈ Finset.Icc (-(N : ℤ)) N, ENNReal.ofReal C_LP * ‖f - g‖ₑ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [eLpNorm_eNorm _ (Lp.aestronglyMeasurable _), ← Lp.eNorm_def, ← ofReal_norm,
            ← ofReal_norm, ← ENNReal.ofReal_mul hCLP_nonneg]
          exact ENNReal.ofReal_le_ofReal ((ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (hCLP p j) (norm_nonneg _)))
      _ = ENNReal.ofReal M_N * ‖f - g‖ₑ := by
          rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]; congr 1
          have hcard : ((Finset.Icc (-(N : ℤ)) N).card : ℝ) = 2 * (N : ℝ) + 1 := by
            rw [Int.card_Icc, show ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 by omega]
            push_cast; ring
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), hcard]
  have had_le : ‖f - g‖ₑ ≤ ENNReal.ofReal δ := by
    rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (by
      simpa [g, dist_eq_norm, norm_sub_rev] using hψ_dist.le)
  have hg_tri : eLpNorm g p volume ≤ eLpNorm f p volume + ‖f - g‖ₑ := by
    rw [← Lp.eNorm_def, ← Lp.eNorm_def]
    simpa only [sub_add_cancel, eNorm_sub_rev] using
      (eNorm_add_le (g - f) f).trans_eq (add_comm _ _)
  calc eLpNorm (G N f) p volume
      ≤ eLpNorm (G N g) p volume + eLpNorm (G N (f - g)) p volume :=
        (eLpNorm_mono_eNorm_ae (hG_meas N f).aestronglyMeasurable
          (hG_tri.mono fun _ hx ↦ by rw [eNorm_eq_self]; exact hx)).trans
          (eLpNorm_add_le Fact.out)
    _ ≤ C * eLpNorm f p volume + (C + ENNReal.ofReal M_N) * ‖f - g‖ₑ := by
        calc eLpNorm (G N g) p volume + eLpNorm (G N (f - g)) p volume
            ≤ C * (eLpNorm f p volume + ‖f - g‖ₑ) + ENNReal.ofReal M_N * ‖f - g‖ₑ :=
              add_le_add (hGN_g.trans (by gcongr)) hGN_diff
          _ = C * eLpNorm f p volume + (C + ENNReal.ofReal M_N) * ‖f - g‖ₑ := by
              rw [mul_add, add_assoc, ← add_mul]
    _ ≤ C * eLpNorm f p volume + ε := by
        refine add_le_add le_rfl ((by gcongr : (C + ENNReal.ofReal M_N) * ‖f - g‖ₑ ≤
          (C + ENNReal.ofReal M_N) * ENNReal.ofReal δ).trans ?_)
        rw [← ENNReal.ofReal_coe_nnreal (p := C), ← ENNReal.ofReal_add C.coe_nonneg hM_N,
          ← ENNReal.ofReal_mul (by positivity)]
        refine (ENNReal.ofReal_le_ofReal ?_).trans_eq ENNReal.ofReal_coe_nnreal
        calc ((C : ℝ) + M_N) * δ ≤ ((C : ℝ) + M_N + 1) * δ :=
              mul_le_mul_of_nonneg_right (by linarith) hδ.le
          _ = (ε : ℝ) := mul_div_cancel₀ _ (by positivity)

/-- **Homogeneous Littlewood–Paley square function lower bound on `Lᵖ(E; F)` (`1 < p < ∞`).** -/
theorem exists_eLpNorm_le_homSquareFunction [Nontrivial E] (φ : ContDiffBump (0 : E))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hptop : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ f : Lp F p (volume : Measure E),
      eLpNorm f p volume ≤ C *
        eLpNorm (fun x ↦ (∑' j : ℤ, ‖homLittlewoodPaleyBlockLp F φ j p f x‖ₑ ^ 2) ^ (1 / 2 : ℝ)) p
          volume := by
  obtain ⟨C₁, hC₁⟩ := exists_eLpNorm_homSquareFunction_le (E := E) (F := F) φ hp1 hptop
  obtain ⟨C₂, hC₂⟩ := exists_eLpNorm_le_homSquareFunction_two (E := E) (F := F) φ hp1 hptop
  refine ⟨C₂, fun f ↦ ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_⟩
  set δ : ℝ := (ε : ℝ) / ((C₂ : ℝ) * (C₁ : ℝ) + 1 + 1)
  have hδ : 0 < δ := div_pos (NNReal.coe_pos.2 hε) (by positivity)
  obtain ⟨ψ, hψ_dist⟩ :=
    (SchwartzMap.denseRange_toLpCLM (E := E) (F := F) (p := p) (μ := volume) hptop).exists_dist_lt
      f hδ
  set g : Lp F p (volume : Measure E) := ψ.toLp p volume
  set S : Lp F p (volume : Measure E) → E → ℝ≥0∞ := fun u x ↦
    (∑' j : ℤ, ‖homLittlewoodPaleyBlockLp F φ j p u x‖ₑ ^ 2) ^ (1 / 2 : ℝ)
  have hS_meas (u : Lp F p (volume : Measure E)) : AEMeasurable (S u) :=
    (AEMeasurable.tsum fun j ↦ (Lp.aestronglyMeasurable _).eNorm.pow_const 2).pow_const _
  have hS_tri : S g ≤ᵐ[volume] S f + S (g - f) := by
    filter_upwards [homSquareFunction_add_ae φ f (g - f)] with x hx
    simpa only [S, add_sub_cancel, Pi.add_apply] using hx
  have hg_le : eLpNorm g p volume ≤ C₂ * eLpNorm (S g) p volume := by
    have hS_ae : (fun x ↦ (∑' j : ℤ, ‖Lp.homogBlock F φ j (ψ.toLp 2 volume) x‖ₑ ^ 2) ^
        (1 / 2 : ℝ)) =ᵐ[volume] S g := by
      filter_upwards [ae_all_iff.2 fun j : ℤ ↦
        homLittlewoodPaleyBlockLp_toLp_ae_eq_homogBlock φ j p ψ] with x hx
      exact congrArg (· ^ (1 / 2 : ℝ)) (tsum_congr fun j ↦ by rw [hx j])
    rw [eLpNorm_congr_ae ((ψ.coeFn_toLp p volume).trans (ψ.coeFn_toLp 2 volume).symm),
      ← eLpNorm_congr_ae hS_ae]
    exact hC₂ (ψ.toLp 2 volume)
  have had_le : ‖g - f‖ₑ ≤ ENNReal.ofReal δ := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (by simpa [g, dist_eq_norm, norm_sub_rev] using hψ_dist.le)
  have hSf_tri : eLpNorm (S g) p volume ≤ eLpNorm (S f) p volume + eLpNorm (S (g - f)) p volume :=
    (eLpNorm_mono_eNorm_ae (hS_meas g).aestronglyMeasurable
      (hS_tri.mono fun _ hx ↦ by rw [eNorm_eq_self]; exact hx)).trans (eLpNorm_add_le Fact.out)
  have hf_tri : eLpNorm f p volume ≤ eLpNorm g p volume + ‖g - f‖ₑ := by
    rw [← Lp.eNorm_def, ← Lp.eNorm_def]
    simpa only [sub_add_cancel, eNorm_sub_rev] using
      (eNorm_add_le (f - g) g).trans_eq (add_comm _ _)
  calc eLpNorm f p volume
      ≤ C₂ * (eLpNorm (S f) p volume + C₁ * ‖g - f‖ₑ) + ‖g - f‖ₑ := by
        refine hf_tri.trans (add_le_add (hg_le.trans ?_) le_rfl)
        gcongr; refine hSf_tri.trans (add_le_add le_rfl ?_)
        rw [Lp.eNorm_def]; exact hC₁ (g - f)
    _ = C₂ * eLpNorm (S f) p volume + (C₂ * C₁ + 1) * ‖g - f‖ₑ := by
        rw [mul_add, ← mul_assoc, add_assoc, ← add_one_mul]
    _ ≤ C₂ * eLpNorm (S f) p volume + ε := by
        refine add_le_add le_rfl ((by gcongr : (C₂ * C₁ + 1) * ‖g - f‖ₑ ≤
          (C₂ * C₁ + 1) * ENNReal.ofReal δ).trans ?_)
        rw [← ENNReal.ofReal_coe_nnreal (p := C₂), ← ENNReal.ofReal_coe_nnreal (p := C₁),
          ← ENNReal.ofReal_one, ← ENNReal.ofReal_mul C₂.coe_nonneg,
          ← ENNReal.ofReal_add (by positivity) zero_le_one, ← ENNReal.ofReal_mul (by positivity)]
        refine (ENNReal.ofReal_le_ofReal ?_).trans_eq ENNReal.ofReal_coe_nnreal
        calc ((C₂ : ℝ) * (C₁ : ℝ) + 1) * δ ≤ ((C₂ : ℝ) * (C₁ : ℝ) + 1 + 1) * δ :=
              mul_le_mul_of_nonneg_right (by linarith) hδ.le
          _ = (ε : ℝ) := mul_div_cancel₀ _ (by positivity)

end SquareFunction

/-! ### Sharp `Lᵖ`–Homogeneous-Besov embeddings -/

section LpEmbeddings

variable [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

omit [InnerProductSpace ℂ F] [CompleteSpace F] in
private lemma lintegral_enorm_rpow_eq_enorm {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞)
    (f : Lp F p (volume : Measure E)) :
    ∫⁻ x : E, ‖f x‖ₑ ^ p.toReal = ‖f‖ₑ ^ p.toReal := by
  have hP0 : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  rw [Lp.eNorm_def, eLpNorm_eq_eLpNorm' hp0 hptop (Lp.aestronglyMeasurable f),
    eLpNorm'_eq_lintegral_eNorm, ← ENNReal.rpow_mul, one_div_mul_cancel hP0.ne', ENNReal.rpow_one]

private lemma sq_sum_homLittlewoodPaleyBlockLp_ae (φ : ContDiffBump (0 : E)) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] :
    ∃ L : ℕ, ∀ {u : 𝓢'(E, F)} {f : ℤ → Lp F p (volume : Measure E)},
      (∀ j : ℤ, homLittlewoodPaleyBlock F φ j u = f j) →
      ∀ s : Finset ℤ, ∀ᵐ x : E ∂volume,
        ∑' k : ℤ, ‖homLittlewoodPaleyBlockLp F φ k p (∑ j ∈ s, f j) x‖ₑ ^ 2 ≤
          (2 * (L : ℝ≥0∞) + 1) * ∑ d ∈ Finset.Icc (-(L : ℤ)) L, ∑ j ∈ s,
            ‖homLittlewoodPaleyBlockLp F φ (j + d) p (f j) x‖ₑ ^ 2 := by
  obtain ⟨L, hL⟩ := exists_homLittlewoodPaleyBlock_compL_eq_zero (E := E) (F := F) φ φ
  refine ⟨L, fun {u f} hf s ↦ ?_⟩
  have hzero (j k : ℤ) (hkj : L ≤ |k - j|) : homLittlewoodPaleyBlockLp F φ k p (f j) = 0 := by
    refine lp_eq_of_toTemperedDistribution_eq ?_
    rw [toTemperedDistribution_homLittlewoodPaleyBlockLp, ← hf j, Lp.toTemperedDistribution_zero]
    rcases le_total j k with hjk | hjk
    · rw [abs_of_nonneg (sub_nonneg.2 hjk)] at hkj
      exact congrFun (congrArg DFunLike.coe (hL j k (by omega)).2) u
    · rw [abs_of_nonpos (sub_nonpos.2 hjk), neg_sub] at hkj
      exact congrFun (congrArg DFunLike.coe (hL k j (by omega)).1) u
  filter_upwards [ae_all_iff.2 fun k : ℤ ↦
    Lp.coeFn_fun_finsetSum (s.filter fun j ↦ k - L ≤ j ∧ j ≤ k + L)
      (fun j ↦ homLittlewoodPaleyBlockLp F φ k p (f j))] with x hx
  have hblock_eq (k : ℤ) : homLittlewoodPaleyBlockLp F φ k p (∑ j ∈ s, f j) =
      ∑ j ∈ s.filter (fun j ↦ k - L ≤ j ∧ j ≤ k + L),
        homLittlewoodPaleyBlockLp F φ k p (f j) := by
    rw [map_sum]
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun j hj hnot ↦ ?_).symm
    simp only [Finset.mem_filter, hj, true_and, not_and_or, not_le] at hnot
    exact hzero j k (by rcases hnot with h1 | h2 <;> [rw [abs_of_nonneg (by omega)];
      rw [abs_of_nonpos (by omega)]] <;> omega)
  have htsum_k : ∑' k : ℤ, ‖homLittlewoodPaleyBlockLp F φ k p (∑ j ∈ s, f j) x‖ₑ ^ 2 ≤
      (2 * (L : ℝ≥0∞) + 1) * ∑' k : ℤ, ∑ j ∈ s.filter (fun j ↦ k - L ≤ j ∧ j ≤ k + L),
        ‖homLittlewoodPaleyBlockLp F φ k p (f j) x‖ₑ ^ 2 := by
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun k ↦ ?_
    rw [hblock_eq k, hx k]
    set W := s.filter (fun j ↦ k - L ≤ j ∧ j ≤ k + L)
    have hcard : (W.card : ℝ≥0∞) ≤ 2 * (L : ℝ≥0∞) + 1 := by
      have h1 : W.card ≤ (Finset.Icc (k - L) (k + L)).card :=
        Finset.card_le_card fun j hj ↦ Finset.mem_Icc.2 (Finset.mem_filter.1 hj).2
      exact_mod_cast h1.trans_eq (by rw [Int.card_Icc]; omega)
    calc ‖∑ j ∈ W, homLittlewoodPaleyBlockLp F φ k p (f j) x‖ₑ ^ 2
        ≤ (∑ j ∈ W, (1 : ℝ≥0∞) * ‖homLittlewoodPaleyBlockLp F φ k p (f j) x‖ₑ) ^ (2 : ℝ) := by
          simpa only [one_mul, ENNReal.rpow_two] using pow_le_pow_left' (eNorm_sum_le _ _) 2
      _ ≤ ((∑ _j ∈ W, (1 : ℝ≥0∞) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
            (∑ j ∈ W, ‖homLittlewoodPaleyBlockLp F φ k p (f j) x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^
            (2 : ℝ) :=
          ENNReal.rpow_le_rpow
            (ENNReal.inner_le_Lp_mul_Lq W _ _ Real.HolderConjugate.two_two) (by norm_num)
      _ = (W.card : ℝ≥0∞) * ∑ j ∈ W, ‖homLittlewoodPaleyBlockLp F φ k p (f j) x‖ₑ ^ 2 := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
            ← ENNReal.rpow_mul]; norm_num [ENNReal.rpow_two]
      _ ≤ (2 * (L : ℝ≥0∞) + 1) * ∑ j ∈ W, ‖homLittlewoodPaleyBlockLp F φ k p (f j) x‖ₑ ^ 2 := by
          gcongr
  refine htsum_k.trans_eq ?_; congr 1
  have hsupp (k : ℤ) : ∑ j ∈ s.filter (fun j ↦ k - L ≤ j ∧ j ≤ k + L),
        ‖homLittlewoodPaleyBlockLp F φ k p (f j) x‖ₑ ^ 2 =
      ∑ j ∈ s, if k ∈ Finset.Icc (j - L) (j + L) then
        ‖homLittlewoodPaleyBlockLp F φ k p (f j) x‖ₑ ^ 2 else 0 := by
    simp only [Finset.sum_filter, show ∀ j : ℤ, (k - L ≤ j ∧ j ≤ k + L) ↔
      k ∈ Finset.Icc (j - L) (j + L) by intro j; simp only [Finset.mem_Icc]; omega]
  simp_rw [hsupp, Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [tsum_eq_sum (s := Finset.Icc (j - L) (j + L)) fun k hk ↦ ite_eq_right hk,
    Finset.sum_congr rfl fun k hk ↦ ite_eq_left hk]
  symm
  refine Finset.sum_bij (fun d _ ↦ j + d) ?_ ?_ ?_ fun _ _ ↦ rfl
  · exact fun d hd ↦ Finset.mem_Icc.2 (by simp only [Finset.mem_Icc] at hd; omega)
  · exact fun _ _ _ _ h ↦ by omega
  · exact fun k hk ↦ ⟨k - j, Finset.mem_Icc.2 (by simp only [Finset.mem_Icc] at hk; omega),
      by omega⟩

private lemma eLpNorm_homSquareFunction_sum_le [Nontrivial E] (φ : ContDiffBump (0 : E))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hptop : p ≠ ∞) :
    ∃ (L : ℕ) (C₁ : ℝ≥0) (C_LP : ℝ), 0 ≤ C_LP ∧
      ∀ {u : 𝓢'(E, F)} {f : ℤ → Lp F p (volume : Measure E)},
        (∀ j : ℤ, homLittlewoodPaleyBlock F φ j u = f j) → ∀ s : Finset ℤ,
        ‖∑ j ∈ s, f j‖ₑ ≤ C₁ * ((2 * (L : ℝ≥0∞) + 1) ^ (1 / 2 : ℝ) *
          eLpNorm (fun x ↦ (∑ d ∈ Finset.Icc (-(L : ℤ)) L, ∑ j ∈ s,
            ‖homLittlewoodPaleyBlockLp F φ (j + d) p (f j) x‖ₑ ^ 2) ^ (1 / 2 : ℝ))
            p volume) ∧
        ∀ (d j : ℤ), ‖homLittlewoodPaleyBlockLp F φ (j + d) p (f j)‖ₑ ≤
          ENNReal.ofReal C_LP * ‖f j‖ₑ := by
  obtain ⟨C₁, hC₁⟩ := exists_eLpNorm_le_homSquareFunction (E := E) (F := F) φ hp1 hptop
  obtain ⟨C_LP, hCLP_nonneg, hCLP⟩ := exists_norm_homLittlewoodPaleyBlockLp_le (E := E) (F := F) φ
  obtain ⟨L, hL⟩ := sq_sum_homLittlewoodPaleyBlockLp_ae (E := E) (F := F) φ (p := p)
  refine ⟨L, C₁, C_LP, hCLP_nonneg, fun {u f} hf s ↦ ⟨?_, fun d j ↦ ?_⟩⟩
  · set g := ∑ j ∈ s, f j
    have hS_meas : AEMeasurable
        (fun x ↦ (∑' k : ℤ, ‖homLittlewoodPaleyBlockLp F φ k p g x‖ₑ ^ 2) ^ (1 / 2 : ℝ))
        volume :=
      (AEMeasurable.tsum fun _ ↦ (Lp.aestronglyMeasurable _).eNorm.pow_const 2).pow_const _
    calc ‖g‖ₑ = eLpNorm (g : E → F) p volume := Lp.eNorm_def g
      _ ≤ C₁ * eLpNorm (fun x ↦ (2 * (L : ℝ≥0∞) + 1) ^ (1 / 2 : ℝ) *
            (∑ d ∈ Finset.Icc (-(L : ℤ)) L, ∑ j ∈ s,
              ‖homLittlewoodPaleyBlockLp F φ (j + d) p (f j) x‖ₑ ^ 2) ^ (1 / 2 : ℝ)) p volume := by
          refine (hC₁ g).trans ?_; gcongr
          refine eLpNorm_mono_eNorm_ae hS_meas.aestronglyMeasurable ((hL hf s).mono fun _ hx ↦ ?_)
          rw [eNorm_eq_self]
          exact (ENNReal.rpow_le_rpow hx (by norm_num)).trans_eq
            (ENNReal.mul_rpow_of_nonneg _ _ (by norm_num))
      _ = _ := by rw [eLpNorm_const_mul_ennreal_of_pos (zero_lt_one.trans hp1)]
  · rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hCLP_nonneg]
    exact ENNReal.ofReal_le_ofReal ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hCLP p (j + d)) (norm_nonneg _)))

private lemma norm_sum_le_of_memHomBesov_zero_two [Nontrivial E] (φ : ContDiffBump (0 : E))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : 2 ≤ p) (hptop : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ {u : 𝓢'(E, F)} {f : ℤ → Lp F p (volume : Measure E)},
      (∀ j : ℤ, homLittlewoodPaleyBlock F φ j u = f j) → ∀ s : Finset ℤ,
      ‖∑ j ∈ s, f j‖ ≤ (C : ℝ) * (∑ j ∈ s, ‖f j‖ ^ 2) ^ (1 / 2 : ℝ) := by
  have hp1 : 1 < p := lt_of_lt_of_le (by norm_num) hp2
  obtain ⟨L, C₁, C_LP, hCLP_nonneg, hbase⟩ :=
    eLpNorm_homSquareFunction_sum_le (E := E) (F := F) φ hp1 hptop
  set K : ℝ := (2 * (L : ℝ) + 1) * C_LP
  refine ⟨C₁ * K.toNNReal, fun {u f} hf s ↦ ?_⟩
  obtain ⟨hg_bd, hblk_bd⟩ := hbase hf s
  set H : E → ℝ≥0∞ := fun x ↦ ∑ d ∈ Finset.Icc (-(L : ℤ)) L, ∑ j ∈ s,
    ‖homLittlewoodPaleyBlockLp F φ (j + d) p (f j) x‖ₑ ^ 2
  have hH_meas : AEMeasurable H volume := Finset.aemeasurable_fun_sum _ fun _ _ ↦
    Finset.aemeasurable_fun_sum _ fun _ _ ↦ (Lp.aestronglyMeasurable _).eNorm.pow_const 2
  set r : ℝ≥0∞ := ENNReal.ofReal (p.toReal / 2)
  have hP2 : 2 ≤ p.toReal := by simpa using (ENNReal.toReal_le_toReal (by norm_num) hptop).2 hp2
  have hr1 : 1 ≤ r := ENNReal.one_le_ofReal.2 (by linarith)
  have hr_eq : p = r * ENNReal.ofReal 2 := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hptop, show p.toReal = p.toReal / 2 * 2 by ring,
      ENNReal.ofReal_mul (by linarith)]
  have hH_eLp :
      eLpNorm (fun x ↦ (H x) ^ (1 / 2 : ℝ)) p volume = (eLpNorm H r volume) ^ (1 / 2 : ℝ) := by
    have h := eLpNorm_eNorm_rpow (α := E) (ε := ℝ≥0∞) (μ := volume)
      (fun x ↦ (H x) ^ (1 / 2 : ℝ)) (hH_meas.pow_const _).aestronglyMeasurable
      (p := r) (q := 2) zero_lt_two
    have hpow : (fun x ↦ ‖(H x) ^ (1 / 2 : ℝ)‖ₑ ^ (2 : ℝ)) = H := by
      ext x; rw [eNorm_eq_self, ← ENNReal.rpow_mul]; norm_num
    rw [hpow, ← hr_eq] at h; rw [h, ← ENNReal.rpow_mul]; norm_num
  have hterm_le (d j : ℤ) :
      eLpNorm (fun x ↦ ‖homLittlewoodPaleyBlockLp F φ (j + d) p (f j) x‖ₑ ^ 2) r volume ≤
        ENNReal.ofReal C_LP ^ 2 * ‖f j‖ₑ ^ 2 := by
    have h := eLpNorm_eNorm_rpow (α := E) (ε := F) (μ := volume)
      (homLittlewoodPaleyBlockLp F φ (j + d) p (f j)) (Lp.aestronglyMeasurable _)
      (p := r) (q := 2) zero_lt_two
    simp only [ENNReal.rpow_two] at h ⊢
    rw [h, ← hr_eq, ← Lp.eNorm_def, ← mul_pow]
    exact pow_le_pow_left' (hblk_bd d j) 2
  have hH_sum : eLpNorm H r volume ≤
      (2 * (L : ℝ≥0∞) + 1) * ENNReal.ofReal C_LP ^ 2 * ∑ j ∈ s, ‖f j‖ₑ ^ 2 := by
    have h1 : eLpNorm H r volume ≤ ∑ d ∈ Finset.Icc (-(L : ℤ)) L,
        eLpNorm (fun x ↦ ∑ j ∈ s, ‖homLittlewoodPaleyBlockLp F φ (j + d) p (f j) x‖ₑ ^ 2) r
          volume := by
      rw [show H = ∑ d ∈ Finset.Icc (-(L : ℤ)) L, fun x ↦
          ∑ j ∈ s, ‖homLittlewoodPaleyBlockLp F φ (j + d) p (f j) x‖ₑ ^ 2 by ext x; simp [H]]
      exact eLpNorm_sum_le hr1
    have h2 : ∑ d ∈ Finset.Icc (-(L : ℤ)) L,
        eLpNorm (fun x ↦ ∑ j ∈ s, ‖homLittlewoodPaleyBlockLp F φ (j + d) p (f j) x‖ₑ ^ 2) r
          volume ≤
        ∑ _d ∈ Finset.Icc (-(L : ℤ)) L, ∑ j ∈ s, ENNReal.ofReal C_LP ^ 2 * ‖f j‖ₑ ^ 2 :=
      Finset.sum_le_sum fun d _ ↦ by
        rw [show (fun x ↦ ∑ j ∈ s, ‖homLittlewoodPaleyBlockLp F φ (j + d) p (f j) x‖ₑ ^ 2) =
            ∑ j ∈ s, fun x ↦ ‖homLittlewoodPaleyBlockLp F φ (j + d) p (f j) x‖ₑ ^ 2 by
              ext x; simp]
        exact (eLpNorm_sum_le hr1).trans (Finset.sum_le_sum fun j _ ↦ hterm_le d j)
    have h3 : (∑ _d ∈ Finset.Icc (-(L : ℤ)) L, ∑ j ∈ s, ENNReal.ofReal C_LP ^ 2 * ‖f j‖ₑ ^ 2) =
        (2 * (L : ℝ≥0∞) + 1) * ENNReal.ofReal C_LP ^ 2 * ∑ j ∈ s, ‖f j‖ₑ ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, mul_assoc]
      congr 1
      have hcard : (Finset.Icc (-(L : ℤ)) L).card = 2 * L + 1 := by rw [Int.card_Icc]; omega
      rw [hcard]; push_cast; ring
    exact (h1.trans h2).trans_eq h3
  have hK_eq : ((K.toNNReal : ℝ≥0) : ℝ≥0∞) = (2 * (L : ℝ≥0∞) + 1) * ENNReal.ofReal C_LP := by
    change ENNReal.ofReal K = _
    rw [show K = (2 * (L : ℝ) + 1) * C_LP from rfl, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_mul zero_le_two,
      ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat, ENNReal.ofReal_one]
  have hg_enorm : ‖∑ j ∈ s, f j‖ₑ ≤ ↑(C₁ * K.toNNReal) * (∑ j ∈ s, ‖f j‖ₑ ^ 2) ^ (1 / 2 : ℝ) :=
    calc ‖∑ j ∈ s, f j‖ₑ
        ≤ C₁ * ((2 * (L : ℝ≥0∞) + 1) ^ (1 / 2 : ℝ) * (eLpNorm H r volume) ^ (1 / 2 : ℝ)) :=
          hg_bd.trans_eq (by rw [hH_eLp])
      _ ≤ C₁ * ((2 * (L : ℝ≥0∞) + 1) ^ (1 / 2 : ℝ) *
            ((2 * (L : ℝ≥0∞) + 1) * ENNReal.ofReal C_LP ^ 2 * ∑ j ∈ s, ‖f j‖ₑ ^ 2) ^
              (1 / 2 : ℝ)) := by gcongr
      _ = ↑(C₁ * K.toNNReal) * (∑ j ∈ s, ‖f j‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
            ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
            ← ENNReal.rpow_two (ENNReal.ofReal C_LP), ← ENNReal.rpow_mul,
            show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one,
            ← mul_assoc ((2 * (L : ℝ≥0∞) + 1) ^ (1 / 2 : ℝ)),
            ← mul_assoc ((2 * (L : ℝ≥0∞) + 1) ^ (1 / 2 : ℝ))
              ((2 * (L : ℝ≥0∞) + 1) ^ (1 / 2 : ℝ)) (ENNReal.ofReal C_LP),
            ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
            show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ENNReal.rpow_one,
            ENNReal.coe_mul, hK_eq]
          ring
  have hfin : (∑ j ∈ s, ‖f j‖ₑ ^ 2) ^ (1 / 2 : ℝ) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg
    (by norm_num) (ENNReal.sum_ne_top.2 fun _ _ ↦ ENNReal.pow_ne_top eNorm_ne_top)
  rw [← ENNReal.toReal_le_toReal eNorm_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hfin),
    toReal_eNorm, ENNReal.toReal_mul, ENNReal.coe_toReal, ← ENNReal.toReal_rpow,
    ENNReal.toReal_sum fun _ _ ↦ ENNReal.pow_ne_top eNorm_ne_top] at hg_enorm
  simpa only [ENNReal.toReal_pow, toReal_eNorm] using hg_enorm

private lemma norm_sum_le_of_memHomBesov_zero_self [Nontrivial E] (φ : ContDiffBump (0 : E))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp2 : p ≤ 2) :
    ∃ C : ℝ≥0, ∀ {u : 𝓢'(E, F)} {f : ℤ → Lp F p (volume : Measure E)},
      (∀ j : ℤ, homLittlewoodPaleyBlock F φ j u = f j) → ∀ s : Finset ℤ,
      ‖∑ j ∈ s, f j‖ ≤ (C : ℝ) * (∑ j ∈ s, ‖f j‖ ^ p.toReal) ^ (1 / p.toReal) := by
  have hptop : p ≠ ∞ := (hp2.trans_lt (by norm_num)).ne
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hP0 : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hP2 : p.toReal ≤ 2 := by simpa using (ENNReal.toReal_le_toReal hptop (by norm_num)).2 hp2
  obtain ⟨L, C₁, C_LP, _, hbase⟩ := eLpNorm_homSquareFunction_sum_le (E := E) (F := F) φ hp1 hptop
  set K : ℝ := (2 * (L : ℝ) + 1) ^ (1 / 2 + 1 / p.toReal) * C_LP
  refine ⟨C₁ * K.toNNReal, fun {u f} hf s ↦ ?_⟩
  obtain ⟨hg_bd, hblk_bd⟩ := hbase hf s
  set H : E → ℝ≥0∞ := fun x ↦ ∑ d ∈ Finset.Icc (-(L : ℤ)) L, ∑ j ∈ s,
    ‖homLittlewoodPaleyBlockLp F φ (j + d) p (f j) x‖ₑ ^ 2
  have hH_pt (x : E) : (H x) ^ (p.toReal / 2) ≤
      ∑ d ∈ Finset.Icc (-(L : ℤ)) L, ∑ j ∈ s,
        ‖homLittlewoodPaleyBlockLp F φ (j + d) p (f j) x‖ₑ ^ p.toReal := by
    set t := Finset.Icc (-(L : ℤ)) L ×ˢ s
    let G_term : ℤ × ℤ → ℝ≥0∞ := fun a ↦
      ‖homLittlewoodPaleyBlockLp F φ (a.2 + a.1) p (f a.2) x‖ₑ ^ 2
    have hq := finset_lq_le_lp t G_term (half_pos hP0) (div_le_one_of_le₀ hP2 zero_le_two)
    simp only [one_div, inv_one, ENNReal.rpow_one] at hq
    have hq' := ENNReal.rpow_le_rpow hq (half_pos hP0).le
    rw [← ENNReal.rpow_mul, inv_mul_cancel₀ (half_pos hP0).ne', ENNReal.rpow_one] at hq'
    rw [show H x = ∑ a ∈ t, G_term a by simp only [H, G_term, t, Finset.sum_product]]
    refine hq'.trans_eq ?_
    simp only [G_term, t, Finset.sum_product]
    refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
      show ((2 : ℕ) : ℝ) * (p.toReal / 2) = p.toReal by push_cast; ring]
  have hmeas_sum : ∀ d ∈ Finset.Icc (-(L : ℤ)) L, AEMeasurable (fun x ↦ ∑ j ∈ s,
      ‖homLittlewoodPaleyBlockLp F φ (j + d) p (f j) x‖ₑ ^ p.toReal) volume := fun _ _ ↦
    Finset.aemeasurable_fun_sum _ fun _ _ ↦ (Lp.aestronglyMeasurable _).eNorm.pow_const _
  have hterm (d j : ℤ) :
      ∫⁻ x : E, ‖homLittlewoodPaleyBlockLp F φ (j + d) p (f j) x‖ₑ ^ p.toReal ≤
        ENNReal.ofReal C_LP ^ p.toReal * ‖f j‖ₑ ^ p.toReal := by
    rw [lintegral_enorm_rpow_eq_enorm hp0 hptop, ← ENNReal.mul_rpow_of_nonneg _ _ hP0.le]
    exact ENNReal.rpow_le_rpow (hblk_bd d j) hP0.le
  have hH_int :
      (∫⁻ x : E, ((2 * (L : ℝ≥0∞) + 1) ^ (1 / 2 : ℝ) * (H x) ^ (1 / 2 : ℝ)) ^ p.toReal) ≤
        ((2 * (L : ℝ≥0∞) + 1) ^ (1 / 2 + 1 / p.toReal) * ENNReal.ofReal C_LP) ^ p.toReal *
          ∑ j ∈ s, ‖f j‖ₑ ^ p.toReal :=
    calc ∫⁻ x : E, ((2 * (L : ℝ≥0∞) + 1) ^ (1 / 2 : ℝ) * (H x) ^ (1 / 2 : ℝ)) ^ p.toReal
        ≤ ∫⁻ x : E, (2 * (L : ℝ≥0∞) + 1) ^ (p.toReal / 2) *
            ∑ d ∈ Finset.Icc (-(L : ℤ)) L, ∑ j ∈ s,
              ‖homLittlewoodPaleyBlockLp F φ (j + d) p (f j) x‖ₑ ^ p.toReal :=
          lintegral_mono fun x ↦ by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hP0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
              show (1 / 2 : ℝ) * p.toReal = p.toReal / 2 by ring]
            gcongr; exact hH_pt x
      _ = (2 * (L : ℝ≥0∞) + 1) ^ (p.toReal / 2) *
            ∑ d ∈ Finset.Icc (-(L : ℤ)) L, ∑ j ∈ s,
              ∫⁻ x : E, ‖homLittlewoodPaleyBlockLp F φ (j + d) p (f j) x‖ₑ ^ p.toReal := by
          rw [lintegral_const_mul'' _ (Finset.aemeasurable_fun_sum _ hmeas_sum),
            lintegral_finsetSum' _ hmeas_sum]
          congr 1; exact Finset.sum_congr rfl fun d _ ↦
            lintegral_finsetSum' _ fun _ _ ↦ (Lp.aestronglyMeasurable _).eNorm.pow_const _
      _ ≤ (2 * (L : ℝ≥0∞) + 1) ^ (p.toReal / 2) * ∑ _d ∈ Finset.Icc (-(L : ℤ)) L,
            ∑ j ∈ s, ENNReal.ofReal C_LP ^ p.toReal * ‖f j‖ₑ ^ p.toReal := by
          gcongr with d _ j _; exact hterm d j
      _ = ((2 * (L : ℝ≥0∞) + 1) ^ (1 / 2 + 1 / p.toReal) * ENNReal.ofReal C_LP) ^ p.toReal *
            ∑ j ∈ s, ‖f j‖ₑ ^ p.toReal := by
          rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
          have hcard : ((Finset.Icc (-(L : ℤ)) L).card : ℝ≥0∞) = 2 * (L : ℝ≥0∞) + 1 := by
            have h1 : (Finset.Icc (-(L : ℤ)) L).card = 2 * L + 1 := by rw [Int.card_Icc]; omega
            rw [h1]; push_cast; rfl
          rw [hcard, ENNReal.mul_rpow_of_nonneg _ _ hP0.le, ← ENNReal.rpow_mul,
            show (1 / 2 + 1 / p.toReal) * p.toReal = p.toReal / 2 + 1 by field_simp,
            ENNReal.rpow_add_of_nonneg _ _ (by positivity) zero_le_one, ENNReal.rpow_one]
          ring
  have hH_meas : AEMeasurable
      (fun x ↦ (2 * (L : ℝ≥0∞) + 1) ^ (1 / 2 : ℝ) * (H x) ^ (1 / 2 : ℝ)) volume :=
    AEMeasurable.const_mul ((Finset.aemeasurable_fun_sum _ fun _ _ ↦ Finset.aemeasurable_fun_sum _
      fun _ _ ↦ (Lp.aestronglyMeasurable _).eNorm.pow_const 2).pow_const _) _
  have he_H : eLpNorm (fun x ↦ (2 * (L : ℝ≥0∞) + 1) ^ (1 / 2 : ℝ) * (H x) ^ (1 / 2 : ℝ)) p
      volume ≤ ((2 * (L : ℝ≥0∞) + 1) ^ (1 / 2 + 1 / p.toReal) * ENNReal.ofReal C_LP) *
        (∑ j ∈ s, ‖f j‖ₑ ^ p.toReal) ^ (1 / p.toReal) := by
    rw [eLpNorm_eq_eLpNorm' hp0 hptop hH_meas.aestronglyMeasurable, eLpNorm'_eq_lintegral_eNorm]
    refine (ENNReal.rpow_le_rpow
      (by simpa only [eNorm_eq_self] using hH_int) (by positivity)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      mul_one_div_cancel hP0.ne', ENNReal.rpow_one]
  have hK_eq : ((K.toNNReal : ℝ≥0) : ℝ≥0∞) =
      (2 * (L : ℝ≥0∞) + 1) ^ (1 / 2 + 1 / p.toReal) * ENNReal.ofReal C_LP := by
    change ENNReal.ofReal K = _
    rw [show K = (2 * (L : ℝ) + 1) ^ (1 / 2 + 1 / p.toReal) * C_LP from rfl,
      ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_rpow_of_pos (by positivity : (0 : ℝ) < 2 * (L : ℝ) + 1),
      ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_mul zero_le_two,
      ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat, ENNReal.ofReal_one]
  have hg_enorm : ‖∑ j ∈ s, f j‖ₑ ≤
      ↑(C₁ * K.toNNReal) * (∑ j ∈ s, ‖f j‖ₑ ^ p.toReal) ^ (1 / p.toReal) := by
    calc ‖∑ j ∈ s, f j‖ₑ
        ≤ C₁ * ((2 * (L : ℝ≥0∞) + 1) ^ (1 / 2 : ℝ) *
            eLpNorm (fun x ↦ (H x) ^ (1 / 2 : ℝ)) p volume) := hg_bd
      _ = C₁ * eLpNorm (fun x ↦ (2 * (L : ℝ≥0∞) + 1) ^ (1 / 2 : ℝ) * (H x) ^ (1 / 2 : ℝ))
            p volume := by rw [eLpNorm_const_mul_ennreal_of_pos (zero_lt_one.trans hp1)]
      _ ≤ ↑(C₁ * K.toNNReal) * (∑ j ∈ s, ‖f j‖ₑ ^ p.toReal) ^ (1 / p.toReal) := by
          rw [ENNReal.coe_mul, hK_eq, mul_assoc]; gcongr
  have hfin : (∑ j ∈ s, ‖f j‖ₑ ^ p.toReal) ^ (1 / p.toReal) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity)
      (ENNReal.sum_ne_top.2 fun _ _ ↦ ENNReal.rpow_ne_top_of_nonneg hP0.le eNorm_ne_top)
  rw [← ENNReal.toReal_le_toReal eNorm_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hfin),
    toReal_eNorm, ENNReal.toReal_mul, ENNReal.coe_toReal, ← ENNReal.toReal_rpow,
    ENNReal.toReal_sum fun _ _ ↦ ENNReal.rpow_ne_top_of_nonneg hP0.le eNorm_ne_top] at hg_enorm
  simpa only [← ENNReal.toReal_rpow, toReal_eNorm] using hg_enorm

private lemma exists_lp_of_memHomBesov_zero_of_sum_le (φ : ContDiffBump (0 : E))
    {p r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)] (hr_top : r ≠ ∞) {C : ℝ≥0}
    (hsum : ∀ {u : 𝓢'(E, F)} {f : ℤ → Lp F p (volume : Measure E)},
      (∀ j : ℤ, homLittlewoodPaleyBlock F φ j u = f j) → ∀ s : Finset ℤ,
      ‖∑ j ∈ s, f j‖ ≤ (C : ℝ) * (∑ j ∈ s, ‖f j‖ ^ r.toReal) ^ (1 / r.toReal))
    {u : 𝓢'(E, F)} (hreal : IsHomRealized φ u) (hu : u.MemHomBesov φ 0 p r) :
    ∃ f : Lp F p (volume : Measure E), u = f ∧ ‖f‖ ≤ C * homBesovSeminorm φ 0 p r u := by
  have hr0 : 0 < r.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hr_top
  obtain ⟨f, hf, hmem⟩ := memHomBesov_iff.1 hu
  have hℓ : Summable fun j : ℤ ↦ ‖f j‖ ^ r.toReal := by
    simpa [zero_mul, Real.rpow_zero, one_mul, Real.norm_of_nonneg (norm_nonneg _)] using
      (memℓp_gen_iff hr0).1 hmem
  set S : ℕ → Finset ℤ := fun N ↦ Finset.Icc (-(N : ℤ)) N
  set P : ℕ → Lp F p (volume : Measure E) := fun N ↦ ∑ j ∈ S N, f j
  have hA_tend : Tendsto (fun N : ℕ ↦ ∑ j ∈ S N, ‖f j‖ ^ r.toReal) atTop
      (𝓝 (∑' j : ℤ, ‖f j‖ ^ r.toReal)) :=
    hℓ.hasSum.comp (tendsto_atTop_atTop.2 fun s ↦ ⟨s.sup Int.natAbs, fun N hN j hj ↦
      Finset.mem_Icc.2 (by have := (Finset.le_sup hj).trans hN; omega)⟩)
  have hcauchy : CauchySeq P := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    set δ : ℝ := (ε / ((C : ℝ) + 1)) ^ r.toReal
    obtain ⟨N₀, hN₀⟩ := (Metric.cauchySeq_iff.1 hA_tend.cauchySeq) δ
      (Real.rpow_pos_of_pos (div_pos hε (by positivity)) _)
    refine ⟨N₀, fun M hM N hN ↦ ?_⟩
    have hdiff_bd {A B : ℕ} (hA : N₀ ≤ A) (hB : N₀ ≤ B) (hBA : B ≤ A) : ‖P A - P B‖ < ε := by
      have hsub : S B ⊆ S A := Finset.Icc_subset_Icc (by omega) (by omega)
      have hdiff : P A - P B = ∑ j ∈ S A \ S B, f j := by
        simp only [P]; rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
      have hsum_diff : ∑ j ∈ S A \ S B, ‖f j‖ ^ r.toReal =
          (∑ j ∈ S A, ‖f j‖ ^ r.toReal) - ∑ j ∈ S B, ‖f j‖ ^ r.toReal :=
        eq_sub_of_add_eq (Finset.sum_sdiff hsub (f := fun j ↦ ‖f j‖ ^ r.toReal))
      have hlt : ∑ j ∈ S A \ S B, ‖f j‖ ^ r.toReal < δ := by
        rw [hsum_diff]
        exact (le_abs_self _).trans_lt (by simpa [Real.dist_eq] using hN₀ A hA B hB)
      rw [hdiff]
      calc ‖∑ j ∈ S A \ S B, f j‖
          ≤ (C : ℝ) * (∑ j ∈ S A \ S B, ‖f j‖ ^ r.toReal) ^ (1 / r.toReal) := hsum hf (S A \ S B)
        _ ≤ (C : ℝ) * δ ^ (1 / r.toReal) := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
            (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hlt.le
            (by positivity)) C.coe_nonneg
        _ = (C : ℝ) * (ε / ((C : ℝ) + 1)) := by
            dsimp only [δ]; rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hr0.ne',
              Real.rpow_one]
        _ < ε := by rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; linarith
    rcases le_total N M with hNM | hMN
    · simpa only [dist_eq_norm] using hdiff_bd hM hN hNM
    · simpa only [dist_eq_norm, norm_sub_rev] using hdiff_bd hN hM hMN
  obtain ⟨f₀, hf₀⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨f₀, ?_, ?_⟩
  · ext ψ
    have hP_dist (N : ℕ) : (P N : 𝓢'(E, F)) = homBesovPartialSum F φ N u := by
      rw [Lp.toTemperedDistribution_sum, homBesovPartialSum_def, sum_apply]
      exact Finset.sum_congr rfl fun j _ ↦ (hf j).symm
    exact tendsto_nhds_unique
      ((tendsto_homBesovPartialSum_of_isHomRealized hreal ψ).congr fun N ↦
        congrFun (congrArg DFunLike.coe (hP_dist N).symm) ψ)
      ((PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.1
        ((Lp.toTemperedDistributionCLM F volume p).continuous.tendsto _ |>.comp hf₀)) ψ)
  · refine (le_of_tendsto hf₀.norm (Eventually.of_forall fun N ↦ (hsum hf (S N)).trans <|
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
          (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
          (hℓ.sum_le_tsum (S N) fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (by positivity))
          C.coe_nonneg)).trans_eq ?_
    rw [homBesovSeminorm_eq_tsum_rpow hr_top hf hmem]
    simp only [zero_mul, Real.rpow_zero, one_mul]

/-- **Continuous embedding `\dot{B}^0_{p, 2}(E; F) ∩ \mathcal{S}'_h ↪ Lᵖ(E; F)` for
`2 ≤ p < ∞`.** -/
theorem exists_lp_of_memHomBesov_zero_two [Nontrivial E] (φ : ContDiffBump (0 : E))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : 2 ≤ p) (hptop : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ u : 𝓢'(E, F), IsHomRealized φ u → u.MemHomBesov φ 0 p 2 →
      ∃ f : Lp F p (volume : Measure E), u = f ∧ ‖f‖ ≤ C * homBesovSeminorm φ 0 p 2 u := by
  obtain ⟨C, hC⟩ := norm_sum_le_of_memHomBesov_zero_two (E := E) (F := F) φ hp2 hptop
  exact ⟨C, fun u hreal hu ↦ exists_lp_of_memHomBesov_zero_of_sum_le φ ENNReal.ofNat_ne_top
    (fun hf s ↦ by simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hC hf s) hreal hu⟩

private lemma memHomBesov_zero_and_seminorm_le_of_enorm_tsum {φ : ContDiffBump (0 : E)}
    {p r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)] (hr_top : r ≠ ∞) (hr0 : 0 < r.toReal) {C : ℝ≥0}
    {f : Lp F p (volume : Measure E)} {blk : ℤ → Lp F p (volume : Measure E)}
    (hblk : ∀ j : ℤ, homLittlewoodPaleyBlock F φ j (f : 𝓢'(E, F)) = blk j)
    (hfin_set : ∀ s : Finset ℤ, (∑ j ∈ s, ‖blk j‖ₑ ^ r.toReal) ^ (1 / r.toReal) ≤ C * ‖f‖ₑ) :
    (f : 𝓢'(E, F)).MemHomBesov φ 0 p r ∧ homBesovSeminorm φ 0 p r (f : 𝓢'(E, F)) ≤ C * ‖f‖ := by
  have hsum_enorm : (∑' j : ℤ, ‖blk j‖ₑ ^ r.toReal) ^ (1 / r.toReal) ≤ C * ‖f‖ₑ := by
    rw [one_div, ENNReal.rpow_inv_le_iff hr0, tsum_eq_iSup_sum]
    exact iSup_le fun s ↦ (ENNReal.rpow_inv_le_iff hr0).1 (by simpa only [one_div] using hfin_set s)
  have hfin : (C * ‖f‖ₑ) ^ r.toReal = ENNReal.ofReal (((C : ℝ) * ‖f‖) ^ r.toReal) := by
    rw [← ENNReal.ofReal_coe_nnreal (p := C), ← ofReal_norm f, ← ENNReal.ofReal_mul C.coe_nonneg,
      ENNReal.ofReal_rpow_of_nonneg (mul_nonneg C.coe_nonneg (norm_nonneg _)) hr0.le]
  have hsumm : Summable fun j : ℤ ↦ ‖blk j‖ ^ r.toReal := by
    refine summable_of_sum_le (c := ((C : ℝ) * ‖f‖) ^ r.toReal)
      (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) fun s ↦ ?_
    have hle : (∑ j ∈ s, ENNReal.ofReal (‖blk j‖ ^ r.toReal)) ≤ (C * ‖f‖ₑ) ^ r.toReal := by
      simp_rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr0.le, ofReal_norm]
      exact (ENNReal.rpow_inv_le_iff hr0).1 (by simpa only [one_div] using hfin_set s)
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _, hfin] at hle
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hle
  have hmem : Memℓp (fun j : ℤ ↦ (2 : ℝ) ^ ((0 : ℝ) * j) * ‖blk j‖) r := by
    simp only [zero_mul, Real.rpow_zero, one_mul]
    exact (memℓp_gen_iff hr0).2 <| by simpa [Real.norm_of_nonneg (norm_nonneg _)] using hsumm
  refine ⟨memHomBesov_iff.2 ⟨blk, hblk, hmem⟩, ?_⟩
  rw [homBesovSeminorm_eq_tsum_rpow hr_top hblk hmem]
  simp only [zero_mul, Real.rpow_zero, one_mul]
  have htsum_real : ENNReal.ofReal (∑' j : ℤ, ‖blk j‖ ^ r.toReal) ≤ (C * ‖f‖ₑ) ^ r.toReal := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hsumm]
    have he : ∑' j : ℤ, ENNReal.ofReal (‖blk j‖ ^ r.toReal) = ∑' j : ℤ, ‖blk j‖ₑ ^ r.toReal :=
      tsum_congr fun j ↦ by rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr0.le, ofReal_norm]
    exact he ▸ (ENNReal.rpow_inv_le_iff hr0).1 (by simpa only [one_div] using hsum_enorm)
  rw [hfin, ENNReal.ofReal_le_ofReal_iff (by positivity)] at htsum_real
  calc (∑' j : ℤ, ‖blk j‖ ^ r.toReal) ^ (1 / r.toReal)
      ≤ (((C : ℝ) * ‖f‖) ^ r.toReal) ^ (1 / r.toReal) :=
        Real.rpow_le_rpow (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) htsum_real
          (by positivity)
    _ = (C : ℝ) * ‖f‖ := by
        rw [← Real.rpow_mul (mul_nonneg C.coe_nonneg (norm_nonneg _)), mul_one_div_cancel hr0.ne',
          Real.rpow_one]

/-- **Continuous embedding `Lᵖ(E; F) ↪ \dot{B}^0_{p, p}(E; F)` for `2 ≤ p < ∞`.** -/
theorem exists_homBesovSeminorm_zero_self_le_lp [Nontrivial E] (φ : ContDiffBump (0 : E))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : 2 ≤ p) (hptop : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ f : Lp F p (volume : Measure E),
      (f : 𝓢'(E, F)).MemHomBesov φ 0 p p ∧
        homBesovSeminorm φ 0 p p (f : 𝓢'(E, F)) ≤ C * ‖f‖ := by
  have hp1 : 1 < p := lt_of_lt_of_le (by norm_num) hp2
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hP2 : 2 ≤ p.toReal := by simpa using (ENNReal.toReal_le_toReal (by norm_num) hptop).2 hp2
  have hP0 : 0 < p.toReal := by linarith
  obtain ⟨C, hC⟩ := exists_eLpNorm_homSquareFunction_le (E := E) (F := F) φ hp1 hptop
  refine ⟨C, fun f ↦ memHomBesov_zero_and_seminorm_le_of_enorm_tsum hptop hP0
    (fun j ↦ (toTemperedDistribution_homLittlewoodPaleyBlockLp φ j p f).symm) fun s ↦ ?_⟩
  set blk : ℤ → Lp F p (volume : Measure E) := fun j ↦ homLittlewoodPaleyBlockLp F φ j p f
  rw [one_div, ENNReal.rpow_inv_le_iff hP0]
  have hpt (x : E) : ∑ j ∈ s, ‖blk j x‖ₑ ^ p.toReal ≤
      ((∑' j : ℤ, ‖blk j x‖ₑ ^ 2) ^ (1 / 2 : ℝ)) ^ p.toReal := by
    have hℓ := finset_lq_le_lp s (fun j ↦ ‖blk j x‖ₑ) zero_lt_two hP2
    rw [one_div, one_div, ENNReal.rpow_inv_le_iff hP0] at hℓ
    simp only [ENNReal.rpow_two] at hℓ
    rw [← one_div] at hℓ
    exact le_trans hℓ
      (ENNReal.rpow_le_rpow (ENNReal.rpow_le_rpow (sum_le_tsum s) (by norm_num)) hP0.le)
  have hS_meas : AEMeasurable (fun x ↦ (∑' j : ℤ, ‖blk j x‖ₑ ^ 2) ^ (1 / 2 : ℝ)) volume :=
    (AEMeasurable.tsum fun _ ↦ (Lp.aestronglyMeasurable _).eNorm.pow_const 2).pow_const _
  calc ∑ j ∈ s, ‖blk j‖ₑ ^ p.toReal
      = ∫⁻ x : E, ∑ j ∈ s, ‖blk j x‖ₑ ^ p.toReal := by
        rw [lintegral_finsetSum' _ fun _ _ ↦ (Lp.aestronglyMeasurable _).eNorm.pow_const _]
        exact Finset.sum_congr rfl fun j _ ↦
          (lintegral_enorm_rpow_eq_enorm hp0 hptop (blk j)).symm
    _ ≤ ∫⁻ x : E, ((∑' j : ℤ, ‖blk j x‖ₑ ^ 2) ^ (1 / 2 : ℝ)) ^ p.toReal := lintegral_mono hpt
    _ = eLpNorm (fun x ↦ (∑' j : ℤ, ‖blk j x‖ₑ ^ 2) ^ (1 / 2 : ℝ)) p volume ^ p.toReal := by
        rw [eLpNorm_eq_eLpNorm' hp0 hptop hS_meas.aestronglyMeasurable, eLpNorm'_eq_lintegral_eNorm,
          ← ENNReal.rpow_mul, one_div_mul_cancel hP0.ne', ENNReal.rpow_one]
        simp only [eNorm_eq_self]
    _ ≤ (C * ‖f‖ₑ) ^ p.toReal := by
        rw [Lp.eNorm_def]; exact ENNReal.rpow_le_rpow (hC f) hP0.le

/-- **Continuous embedding `\dot{B}^0_{p, p}(E; F) ∩ \mathcal{S}'_h ↪ Lᵖ(E; F)` for
`1 < p ≤ 2`.** -/
theorem exists_lp_of_memHomBesov_zero_self [Nontrivial E] (φ : ContDiffBump (0 : E))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp2 : p ≤ 2) :
    ∃ C : ℝ≥0, ∀ u : 𝓢'(E, F), IsHomRealized φ u → u.MemHomBesov φ 0 p p →
      ∃ f : Lp F p (volume : Measure E), u = f ∧ ‖f‖ ≤ C * homBesovSeminorm φ 0 p p u := by
  obtain ⟨C, hC⟩ := norm_sum_le_of_memHomBesov_zero_self (E := E) (F := F) φ hp1 hp2
  exact ⟨C, fun u hreal hu ↦ exists_lp_of_memHomBesov_zero_of_sum_le φ
    (hp2.trans_lt (by norm_num)).ne hC hreal hu⟩

/-- **Continuous embedding `Lᵖ(E; F) ↪ \dot{B}^0_{p, 2}(E; F)` for `1 < p ≤ 2`.** -/
theorem exists_homBesovSeminorm_zero_two_le_lp [Nontrivial E] (φ : ContDiffBump (0 : E))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp2 : p ≤ 2) :
    ∃ C : ℝ≥0, ∀ f : Lp F p (volume : Measure E),
      (f : 𝓢'(E, F)).MemHomBesov φ 0 p 2 ∧
        homBesovSeminorm φ 0 p 2 (f : 𝓢'(E, F)) ≤ C * ‖f‖ := by
  have hptop : p ≠ ∞ := (hp2.trans_lt (by norm_num)).ne
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hP0 : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hP2 : p.toReal ≤ 2 := by simpa using (ENNReal.toReal_le_toReal hptop (by norm_num)).2 hp2
  obtain ⟨C, hC⟩ := exists_eLpNorm_homSquareFunction_le (E := E) (F := F) φ hp1 hptop
  refine ⟨C, fun f ↦ memHomBesov_zero_and_seminorm_le_of_enorm_tsum ENNReal.ofNat_ne_top
    (by simp) (fun j ↦ (toTemperedDistribution_homLittlewoodPaleyBlockLp φ j p f).symm)
    fun s ↦ ?_⟩
  set blk : ℤ → Lp F p (volume : Measure E) := fun j ↦ homLittlewoodPaleyBlockLp F φ j p f
  simp only [ENNReal.toReal_ofNat]
  have hS_meas : AEMeasurable (fun x ↦ (∑' j : ℤ, ‖blk j x‖ₑ ^ 2) ^ (1 / 2 : ℝ)) volume :=
    (AEMeasurable.tsum fun _ ↦ (Lp.aestronglyMeasurable _).eNorm.pow_const 2).pow_const _
  have hS_bd : ∫⁻ x : E, (∑ j ∈ s, ‖blk j x‖ₑ ^ 2) ^ (p.toReal / 2) ≤ (C * ‖f‖ₑ) ^ p.toReal := by
    calc ∫⁻ x : E, (∑ j ∈ s, ‖blk j x‖ₑ ^ 2) ^ (p.toReal / 2)
        ≤ ∫⁻ x : E, ((∑' j : ℤ, ‖blk j x‖ₑ ^ 2) ^ (1 / 2 : ℝ)) ^ p.toReal :=
          lintegral_mono fun x ↦ by
            rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * p.toReal = p.toReal / 2 by ring]
            exact ENNReal.rpow_le_rpow (sum_le_tsum s) (half_pos hP0).le
      _ = eLpNorm (fun x ↦ (∑' j : ℤ, ‖blk j x‖ₑ ^ 2) ^ (1 / 2 : ℝ)) p volume ^ p.toReal := by
          rw [eLpNorm_eq_eLpNorm' hp0 hptop hS_meas.aestronglyMeasurable,
            eLpNorm'_eq_lintegral_eNorm, ← ENNReal.rpow_mul, one_div_mul_cancel hP0.ne',
            ENNReal.rpow_one]
          simp only [eNorm_eq_self]
      _ ≤ (C * ‖f‖ₑ) ^ p.toReal := by rw [Lp.eNorm_def]; exact ENNReal.rpow_le_rpow (hC f) hP0.le
  rcases eq_or_lt_of_le hP2 with hPeq | hPlt
  · have hsum_int : ∑ j ∈ s, ‖blk j‖ₑ ^ 2 ≤ (C * ‖f‖ₑ) ^ (2 : ℝ) := by
      calc ∑ j ∈ s, ‖blk j‖ₑ ^ 2 = ∑ j ∈ s, ‖blk j‖ₑ ^ p.toReal := by simp [hPeq]
        _ = ∫⁻ x : E, ∑ j ∈ s, ‖blk j x‖ₑ ^ p.toReal := by
            rw [lintegral_finsetSum' _ fun _ _ ↦ (Lp.aestronglyMeasurable _).eNorm.pow_const _]
            exact Finset.sum_congr rfl fun j _ ↦
              (lintegral_enorm_rpow_eq_enorm hp0 hptop (blk j)).symm
        _ ≤ (C * ‖f‖ₑ) ^ p.toReal := by
            simpa only [hPeq, div_self (two_ne_zero (α := ℝ)), ENNReal.rpow_one,
              ENNReal.rpow_two] using hS_bd
        _ = (C * ‖f‖ₑ) ^ (2 : ℝ) := by rw [hPeq]
    rw [one_div, ENNReal.rpow_inv_le_iff zero_lt_two]
    simpa only [ENNReal.rpow_two] using hsum_int
  · set q : ℝ := 2 / p.toReal
    set q' : ℝ := 2 / (2 - p.toReal)
    have hq1 : 1 < q := (one_lt_div hP0).2 hPlt
    have hqq' : q.HolderConjugate q' := Real.holderConjugate_iff.2 ⟨hq1, by
      have h2p : 2 - p.toReal ≠ 0 := sub_ne_zero.2 hPlt.ne'
      dsimp [q, q']; field_simp; ring⟩
    let A : ℤ → ℝ≥0∞ := fun j ↦ ∫⁻ x : E, ‖blk j x‖ₑ ^ p.toReal
    have hA_eq (j : ℤ) : A j = ‖blk j‖ₑ ^ p.toReal :=
      lintegral_enorm_rpow_eq_enorm hp0 hptop (blk j)
    let I : ℝ≥0∞ := ∑ j ∈ s, A j ^ q
    have hI_ne_top : I ≠ ∞ := ENNReal.sum_ne_top.2 fun j _ ↦ ENNReal.rpow_ne_top_of_nonneg
      (by positivity) (by rw [hA_eq j]; exact ENNReal.rpow_ne_top_of_nonneg hP0.le eNorm_ne_top)
    have hI_le : I ^ (p.toReal / 2) ≤ (C * ‖f‖ₑ) ^ p.toReal := by
      rcases eq_or_ne I 0 with hI0 | hI0
      · simp [hI0, half_pos hP0]
      have hI_eq : I = ∫⁻ x : E, ∑ j ∈ s, A j ^ (q - 1) * ‖blk j x‖ₑ ^ p.toReal := by
        rw [lintegral_finsetSum' _ fun _ _ ↦
          ((Lp.aestronglyMeasurable _).eNorm.pow_const _).const_mul _]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [lintegral_const_mul'' _ ((Lp.aestronglyMeasurable _).eNorm.pow_const _)]
        calc A j ^ q = A j ^ ((q - 1) + 1) := by congr 1; ring
          _ = A j ^ (q - 1) * A j ^ (1 : ℝ) :=
            ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one
          _ = A j ^ (q - 1) * A j := by rw [ENNReal.rpow_one]
      have hHolder : I ≤ I ^ (1 / q') * ∫⁻ x : E, (∑ j ∈ s, ‖blk j x‖ₑ ^ 2) ^ (p.toReal / 2) := by
        conv_lhs => rw [hI_eq]
        rw [← lintegral_const_mul'' _ ((Finset.aemeasurable_fun_sum _ fun _ _ ↦
          (Lp.aestronglyMeasurable _).eNorm.pow_const _).pow_const _)]
        refine lintegral_mono fun x ↦ (ENNReal.inner_le_Lp_mul_Lq s (fun j ↦ A j ^ (q - 1))
          (fun j ↦ ‖blk j x‖ₑ ^ p.toReal) hqq'.symm).trans_eq ?_
        have h1 : (∑ j ∈ s, (A j ^ (q - 1)) ^ q') ^ (1 / q') = I ^ (1 / q') :=
          congrArg (· ^ (1 / q')) (Finset.sum_congr rfl fun j _ ↦ by
            rw [← ENNReal.rpow_mul]; congr 1; dsimp [q, q']; field_simp)
        have h2 : (∑ j ∈ s, (‖blk j x‖ₑ ^ p.toReal) ^ q) ^ (1 / q) =
            (∑ j ∈ s, ‖blk j x‖ₑ ^ 2) ^ (p.toReal / 2) := by
          rw [show (1 / q : ℝ) = p.toReal / 2 by dsimp [q]; rw [one_div_div]]
          congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← ENNReal.rpow_mul, show p.toReal * q = 2 by dsimp [q]; field_simp, ENNReal.rpow_two]
        rw [h1, h2]
      have hI_split : I = I ^ (1 / q') * I ^ (1 / q) := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity),
          add_comm, one_div, one_div, hqq'.inv_add_inv_eq_one, ENNReal.rpow_one]
      have hq'_pos : 0 ≤ q' := by dsimp [q']; positivity
      have hcancel : I ^ (1 / q) ≤ ∫⁻ x : E, (∑ j ∈ s, ‖blk j x‖ₑ ^ 2) ^ (p.toReal / 2) :=
        (ENNReal.mul_le_mul_iff_right (by simp [hI0, hq'_pos])
          (ENNReal.rpow_ne_top_of_nonneg (by positivity) hI_ne_top)).1
          (hI_split.symm.trans_le hHolder)
      exact (by simpa [q] using hcancel : I ^ (p.toReal / 2) ≤ _).trans hS_bd
    have hI_eq2 : I = ∑ j ∈ s, ‖blk j‖ₑ ^ 2 := Finset.sum_congr rfl fun j _ ↦ by
      rw [hA_eq j, ← ENNReal.rpow_mul, show p.toReal * q = 2 by dsimp [q]; field_simp,
        ENNReal.rpow_two]
    rw [hI_eq2] at hI_le
    have hr := ENNReal.rpow_le_rpow hI_le (one_div_nonneg.2 hP0.le)
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      show p.toReal / 2 * (1 / p.toReal) = 1 / 2 by field_simp,
      mul_one_div_cancel hP0.ne', ENNReal.rpow_one] at hr
    simpa only [ENNReal.rpow_two] using hr

end LpEmbeddings

end TemperedDistribution
