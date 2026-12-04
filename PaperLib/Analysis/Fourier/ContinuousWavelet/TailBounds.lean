/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Fourier.ContinuousWavelet.BoxOperator

import PaperLib.Analysis.PDE.LogarithmicLaplacian.ConvolutionMultiplier

/-!
# Tail Estimates and Additivity for Truncated Wavelet Reconstruction

This module proves $L^2(\mathbb{R})$ norm bounds, box-decomposition additivity lemmas, and
translation-, frequency-, and scale-tail estimates for `MeasureTheory.cwtBoxReconstruct`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `MeasureTheory.norm_cwtBoxReconstruct_le`:
  universal $L^2(\mathbb{R})$ bound for `cwtBoxReconstruct` over compact `(Ea, Eb, Eω)`.
* `MeasureTheory.cwtBoxReconstruct_union_scale_ae`,
  `MeasureTheory.cwtBoxReconstruct_union_trans_ae`,
  `MeasureTheory.cwtBoxReconstruct_union_freq_ae`:
  almost-everywhere disjoint additivity in scale, translation, and frequency regions.
* `MeasureTheory.norm_cwtBoxReconstruct_trans_tail_le`,
  `MeasureTheory.norm_cwtBoxReconstruct_freq_tail_le`,
  `MeasureTheory.integrable_unscaledCwtEnergy`,
  `MeasureTheory.norm_cwtBoxReconstruct_scale_tail_le`:
  explicit tail norm bounds for translation, frequency, and scale truncation.
-/

public section
noncomputable section

open MeasureTheory Real Set Filter Topology
open PaperLib.MeasureTheory (norm_bochnerFourier_le continuous_bochnerFourier)
open scoped ENNReal FourierTransform InnerProductSpace ComplexConjugate SchwartzMap

namespace MeasureTheory

private lemma ae_ne_zero_real : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by rw [ae_iff]; simp

private lemma integral_complex_ofReal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : α → ℝ) : (∫ x, (f x : ℂ) ∂μ) = ((∫ x, f x ∂μ : ℝ) : ℂ) :=
  integral_ofReal

private lemma norm_bochnerFourier_real_le (ψ : ℝ → ℂ) (ω : ℝ) :
    ‖bochnerFourier ψ ω‖ ≤ ((2 * Real.pi) ^ (-(1 : ℝ) / 2)) * ∫ t : ℝ, ‖ψ t‖ := by
  simpa only [Module.finrank_self ℝ, Nat.cast_one] using norm_bochnerFourier_le ψ ω

private lemma integrableOn_of_memLp_isCompact {f : ℝ → ℂ} {s : Set ℝ}
    (hf : MemLp f 2 volume) (hs : IsCompact s) : IntegrableOn f s volume :=
  have : IsFiniteMeasure (volume.restrict s) := isFiniteMeasure_restrict.mpr hs.measure_lt_top.ne
  (hf.restrict s).integrable (by norm_num)

private lemma setIntegral_mono_ae_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℝ} (hg : Integrable g μ) (hnn : ∀ x, 0 ≤ g x)
    {s t : Set α} (hst : μ (s \ t) = 0) :
    ∫ x in s, g x ∂μ ≤ ∫ x in t, g x ∂μ :=
  setIntegral_mono_set hg.integrableOn (.of_forall hnn) (ae_subset.mpr hst)

private lemma continuousOn_integral_b_of_joint {g : ℝ → ℝ → ℂ}
    (hg : ContinuousOn (fun p : ℝ × ℝ ↦ g p.1 p.2) {p : ℝ × ℝ | p.1 ≠ 0})
    {Ea Eb : Set ℝ} (hEa_ne : ∀ a ∈ Ea, a ≠ 0) (hEb_cpt : IsCompact Eb) :
    ContinuousOn (fun a : ℝ ↦ ∫ b in Eb, g a b) Ea := by
  intro a₀ ha₀
  have ha₀_ne : a₀ ≠ 0 := hEa_ne a₀ ha₀
  have ha₀_pos : 0 < |a₀| := abs_pos.mpr ha₀_ne
  let K_ab : Set (ℝ × ℝ) := cwtScaleShell (|a₀| / 2) (2 * |a₀|) ×ˢ Eb
  have hK_cpt : IsCompact K_ab :=
    (isCompact_cwtScaleShell (|a₀| / 2) (2 * |a₀|)).prod hEb_cpt
  have hK_sub : K_ab ⊆ {p : ℝ × ℝ | p.1 ≠ 0} := by
    rintro ⟨a, b⟩ ⟨⟨ha1, _⟩, _⟩ h0; rw [h0, abs_zero] at ha1; linarith
  obtain ⟨C, hC⟩ := hK_cpt.exists_bound_of_continuousOn (hg.mono hK_sub)
  have hopen : IsOpen {p : ℝ × ℝ | p.1 ≠ 0} := isOpen_ne.preimage continuous_fst
  let g' : ℝ → ℝ → ℂ := fun a b ↦ if a = 0 then 0 else g a b
  have heq : EqOn (fun a : ℝ ↦ ∫ b in Eb, g a b) (fun a : ℝ ↦ ∫ b in Eb, g' a b) Ea := by
    intro a ha; simp [g', hEa_ne a ha]
  refine ContinuousWithinAt.congr ?_ (fun a ha ↦ heq ha) (heq ha₀)
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ max C 0)
    (.of_forall fun a ↦ ?_) ?_ (integrableOn_const hEb_cpt.measure_lt_top.ne)
    (.of_forall fun b ↦ ?_)
  · by_cases ha : a = 0
    · simp only [g', ha, ↓reduceIte]; exact aestronglyMeasurable_const
    · have h1 : Continuous (fun b : ℝ ↦ g' a b) := by
        have hc : Continuous (fun b : ℝ ↦ g a b) :=
          hg.comp_continuous (continuous_const.prodMk continuous_id) fun _ ↦ ha
        exact hc.congr fun b ↦ by simp [g', ha]
      exact h1.aestronglyMeasurable
  · filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds a₀ (half_pos ha₀_pos))] with a ha
    have ha_dist : |a - a₀| < |a₀| / 2 := by simpa [Real.dist_eq] using Metric.mem_ball.mp ha
    have ha_lo : |a₀| / 2 ≤ |a| := by
      have htri := abs_sub_le a₀ a 0; simp only [sub_zero, abs_sub_comm a₀ a] at htri; linarith
    have ha_hi : |a| ≤ 2 * |a₀| := by
      have htri := abs_sub_le a a₀ 0; simp only [sub_zero] at htri; linarith
    have ha_ne : a ≠ 0 := by intro h0; rw [h0, abs_zero] at ha_lo; linarith
    filter_upwards [ae_restrict_mem hEb_cpt.measurableSet] with b hb
    simpa [g', ha_ne] using (hC (a, b) ⟨⟨ha_lo, ha_hi⟩, hb⟩).trans (le_max_left C 0)
  · have hmem_b : (a₀, b) ∈ {p : ℝ × ℝ | p.1 ≠ 0} := ha₀_ne
    have hcont_at : ContinuousAt (fun a : ℝ ↦ g a b) a₀ :=
      ContinuousAt.comp (f := fun a : ℝ ↦ (a, b)) (g := fun p : ℝ × ℝ ↦ g p.1 p.2)
        (hg.continuousAt (hopen.mem_nhds hmem_b)) (continuousAt_id.prodMk continuousAt_const)
    have hlim : Tendsto (fun a : ℝ ↦ g a b) (nhdsWithin a₀ Ea) (nhds (g a₀ b)) :=
      hcont_at.continuousWithinAt
    rw [show g' a₀ b = g a₀ b from by simp [g', ha₀_ne]]
    refine hlim.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds a₀ ha₀_pos)] with a ha
    have ha_ne : a ≠ 0 := by
      intro h0; subst h0; rw [Metric.mem_ball, Real.dist_eq, zero_sub, abs_neg] at ha; linarith
    simp [g', ha_ne]

private lemma continuousOn_real_integral_b_of_joint {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (fun p : ℝ × ℝ ↦ g p.1 p.2) {p : ℝ × ℝ | p.1 ≠ 0})
    {Ea Eb : Set ℝ} (hEa_ne : ∀ a ∈ Ea, a ≠ 0) (hEb_cpt : IsCompact Eb) :
    ContinuousOn (fun a : ℝ ↦ ∫ b in Eb, g a b) Ea := by
  have hre := Complex.continuous_re.comp_continuousOn
    (continuousOn_integral_b_of_joint (g := fun a b ↦ (g a b : ℂ))
      (Complex.continuous_ofReal.comp_continuousOn hg) hEa_ne hEb_cpt)
  refine hre.congr fun a _ ↦ ?_
  dsimp only [Function.comp_apply]
  rw [integral_complex_ofReal, Complex.ofReal_re]

private lemma integrableOn_norm_boxKernel_mul_cwt {f ψ : ℝ → ℂ}
    (hf : Integrable f volume) (hψ : Integrable ψ volume) (hadm : IsAdmissibleWavelet ψ)
    {Ea Eb Eω : Set ℝ} (hEa_cpt : IsCompact Ea) (hEa_ne : ∀ a ∈ Ea, a ≠ 0)
    (hEb_cpt : IsCompact Eb) (hEω_cpt : IsCompact Eω) (φ : 𝓢(ℝ, ℂ)) :
    IntegrableOn (fun a : ℝ ↦
      ‖((Real.sqrt |a| * (a ^ 2)⁻¹ : ℝ) : ℂ) *
        ∫ b in Eb, starRingEnd ℂ (bochnerFourierInv (cwtTruncSpecKernel ψ f Eω a) b) *
          cwt ψ φ a b‖) Ea volume := by
  have h1 : ContinuousOn (fun a : ℝ ↦ ((Real.sqrt |a| * (a ^ 2)⁻¹ : ℝ) : ℂ)) Ea :=
    Complex.continuous_ofReal.comp_continuousOn
      ((Real.continuous_sqrt.comp continuous_abs).continuousOn.mul
        (((continuous_pow 2).continuousOn).inv₀ fun a ha ↦ pow_ne_zero 2 (hEa_ne a ha)))
  have hcwt_cont : ContinuousOn (fun p : ℝ × ℝ ↦ cwt ψ φ p.1 p.2) {p : ℝ × ℝ | p.1 ≠ 0} := by
    have hφ2 : MemLp (φ : ℝ → ℂ) 2 volume := φ.memLp 2 volume
    have heq : (fun p : ℝ × ℝ ↦ cwt ψ φ p.1 p.2) =
        fun p : ℝ × ℝ ↦ ⟪waveletAtomLp (hadm.memLp_two.toLp ψ) p.1 p.2, hφ2.toLp φ⟫_ℂ :=
      funext fun p ↦ (cwtLp_toLp_eq_cwt hadm.memLp_two hφ2 p.1 p.2).symm
    rw [heq]; exact (continuousOn_waveletAtomLp _).inner continuousOn_const
  have hjoint : ContinuousOn (fun p : ℝ × ℝ ↦
      starRingEnd ℂ (bochnerFourierInv (cwtTruncSpecKernel ψ f Eω p.1) p.2) *
        cwt ψ φ p.1 p.2) {p : ℝ × ℝ | p.1 ≠ 0} :=
    (Complex.continuous_conj.comp_continuousOn
      (continuousOn_bochnerFourierInv_cwtTruncSpecKernel hf hψ hEω_cpt)).mul hcwt_cont
  exact ((h1.mul (continuousOn_integral_b_of_joint
    (g := fun a b ↦ starRingEnd ℂ (bochnerFourierInv (cwtTruncSpecKernel ψ f Eω a) b) *
      cwt ψ φ a b) hjoint hEa_ne hEb_cpt)).norm).integrableOn_compact hEa_cpt

/-! ### 1. Universal `L²` Bound for `cwtBoxReconstruct` -/

/-- Universal $L^2(\mathbb{R})$ norm bound for `cwtBoxReconstruct` over compact scale,
translation, and frequency sets. -/
theorem norm_cwtBoxReconstruct_le {f ψ : ℝ → ℂ}
    (hf : Integrable f volume) (hψ : Integrable ψ volume) (hadm : IsAdmissibleWavelet ψ)
    {Ea Eb Eω : Set ℝ} (hEa_cpt : IsCompact Ea) (hEa_ne : ∀ a ∈ Ea, a ≠ 0)
    (hEb_cpt : IsCompact Eb) (hEω_cpt : IsCompact Eω) :
    ‖cwtBoxReconstruct ψ f Ea Eb Eω‖ ≤
      Real.sqrt ((waveletAdmissibilityConst ψ)⁻¹ *
        ∫ ω in Eω, ‖bochnerFourier f ω‖ ^ 2 *
          ∫ a in Ea, ‖bochnerFourier ψ (a * ω)‖ ^ 2 * (|a| / a ^ 2)) := by
  have hCψ_pos : 0 < waveletAdmissibilityConst ψ := hadm.pos_admissibilityConst
  have h2piC_pos : 0 < 2 * Real.pi * waveletAdmissibilityConst ψ := by positivity
  refine norm_le_of_forall_schwartz_inner_le _ (Real.sqrt_nonneg _) fun φ ↦ ?_
  rw [inner_cwtBoxReconstruct_schwartz hf hψ hadm hEa_cpt hEa_ne hEb_cpt hEω_cpt φ]
  have hφ_int : Integrable (φ : ℝ → ℂ) volume := φ.integrable
  have hφ_mem : MemLp (φ : ℝ → ℂ) 2 volume := φ.memLp 2 volume
  let uA : ℝ → ℝ := fun a ↦
    Real.sqrt ((a ^ 2)⁻¹ * (2 * Real.pi * |a|) *
      ∫ ω in Eω, ‖bochnerFourier f ω‖ ^ 2 * ‖bochnerFourier ψ (a * ω)‖ ^ 2)
  let vA : ℝ → ℝ := fun a ↦ Real.sqrt ((a ^ 2)⁻¹ * ∫ b : ℝ, ‖cwt ψ φ a b‖ ^ 2)
  have hinner_b : ∀ a ∈ Ea,
      ‖((Real.sqrt |a| * (a ^ 2)⁻¹ : ℝ) : ℂ) *
        ∫ b in Eb, starRingEnd ℂ (bochnerFourierInv (cwtTruncSpecKernel ψ f Eω a) b) *
          cwt ψ φ a b‖ ≤ uA a * vA a := by
    intro a haEa
    have ha_ne : a ≠ 0 := hEa_ne a haEa
    obtain ⟨hK1, hK2⟩ := cwtTruncSpecKernel_integrable_and_memLp hf hψ hEω_cpt.measurableSet
      hEω_cpt.measure_lt_top a
    obtain ⟨hFφ1, hFφ2⟩ :=
      cwtFreqKernel_integrable_and_memLp hφ_int hφ_mem hψ hadm.memLp_two ha_ne
    have hinv_mem := hK1.memLp_bochnerFourierInv_two hK2
    have hcwt_mem : MemLp (cwt ψ φ a) 2 volume :=
      (hFφ1.memLp_bochnerFourierInv_two hFφ2).ae_eq
        (.of_forall fun b ↦
          bochnerFourierInv_cwtFreqKernel_eq hφ_int hφ_mem hψ hadm.memLp_two ha_ne b)
    have hcs_b := norm_setIntegral_mul_le_sqrt_mul_sqrt (s := Eb)
      ((memLp_two_iff_integrable_sq_norm hinv_mem.star.aestronglyMeasurable).mp
        hinv_mem.star).integrableOn
      ((memLp_two_iff_integrable_sq_norm hcwt_mem.aestronglyMeasurable).mp
        hcwt_mem).integrableOn
      (hinv_mem.star.integrable_mul hcwt_mem).integrableOn
    have hplanch_K :
        ∫ b : ℝ, ‖starRingEnd ℂ (bochnerFourierInv (cwtTruncSpecKernel ψ f Eω a) b)‖ ^ 2 =
        (2 * Real.pi) * ∫ ω in Eω, ‖bochnerFourier f ω‖ ^ 2 * ‖bochnerFourier ψ (a * ω)‖ ^ 2 := by
      simp_rw [RCLike.norm_conj]
      rw [integral_norm_sq_bochnerFourierInv_eq hK1 hK2]
      have hpt : (fun ω : ℝ ↦ ‖cwtTruncSpecKernel ψ f Eω a ω‖ ^ 2) =
          Eω.indicator (fun ω : ℝ ↦
            (2 * Real.pi) * (‖bochnerFourier f ω‖ ^ 2 * ‖bochnerFourier ψ (a * ω)‖ ^ 2)) := by
        ext ω; rw [cwtTruncSpecKernel_def]
        by_cases hω : ω ∈ Eω
        · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, norm_mul, norm_mul,
            Complex.norm_real, RCLike.norm_conj,
            Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), mul_pow, mul_pow,
            ← Real.rpow_natCast ((2 * Real.pi) ^ _), ← Real.rpow_mul (by positivity)]
          have hexp : (1 / 2 : ℝ) * (2 : ℕ) = 1 := by norm_num
          rw [hexp, Real.rpow_one]; ring
        · simp [hω]
      rw [hpt, integral_indicator hEω_cpt.measurableSet, integral_const_mul]
    have hb_le1 : ∫ b in Eb,
          ‖starRingEnd ℂ (bochnerFourierInv (cwtTruncSpecKernel ψ f Eω a) b)‖ ^ 2 ≤
        (2 * Real.pi) * ∫ ω in Eω, ‖bochnerFourier f ω‖ ^ 2 * ‖bochnerFourier ψ (a * ω)‖ ^ 2 :=
      hplanch_K ▸ setIntegral_le_integral
        ((memLp_two_iff_integrable_sq_norm hinv_mem.star.aestronglyMeasurable).mp hinv_mem.star)
        (.of_forall fun _ ↦ sq_nonneg _)
    have hb_le2 : ∫ b in Eb, ‖cwt ψ φ a b‖ ^ 2 ≤ ∫ b : ℝ, ‖cwt ψ φ a b‖ ^ 2 :=
      setIntegral_le_integral
        ((memLp_two_iff_integrable_sq_norm hcwt_mem.aestronglyMeasurable).mp hcwt_mem)
        (.of_forall fun _ ↦ sq_nonneg _)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hcoeff_split : Real.sqrt |a| * (a ^ 2)⁻¹ =
        Real.sqrt ((a ^ 2)⁻¹ * |a|) * Real.sqrt (a ^ 2)⁻¹ := by
      rw [Real.sqrt_mul (by positivity), mul_right_comm, Real.mul_self_sqrt (by positivity),
        mul_comm]
    calc Real.sqrt |a| * (a ^ 2)⁻¹ *
          ‖∫ b in Eb, starRingEnd ℂ (bochnerFourierInv (cwtTruncSpecKernel ψ f Eω a) b) *
            cwt ψ φ a b‖
        ≤ (Real.sqrt ((a ^ 2)⁻¹ * |a|) * Real.sqrt (a ^ 2)⁻¹) *
            (Real.sqrt (∫ b in Eb,
                ‖starRingEnd ℂ (bochnerFourierInv (cwtTruncSpecKernel ψ f Eω a) b)‖ ^ 2) *
              Real.sqrt (∫ b in Eb, ‖cwt ψ φ a b‖ ^ 2)) := by
          rw [hcoeff_split]; exact mul_le_mul_of_nonneg_left hcs_b (by positivity)
      _ ≤ (Real.sqrt ((a ^ 2)⁻¹ * |a|) * Real.sqrt (a ^ 2)⁻¹) *
            (Real.sqrt ((2 * Real.pi) *
                ∫ ω in Eω, ‖bochnerFourier f ω‖ ^ 2 * ‖bochnerFourier ψ (a * ω)‖ ^ 2) *
              Real.sqrt (∫ b : ℝ, ‖cwt ψ φ a b‖ ^ 2)) := by gcongr
      _ = uA a * vA a := by
          dsimp only [uA, vA]
          rw [mul_mul_mul_comm, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
          congr 2; ring
  have hFf_cont := continuous_bochnerFourier hf
  have hFψ_cont := continuous_bochnerFourier hψ
  have huA_sq : IntegrableOn (fun a : ℝ ↦ uA a ^ 2) Ea volume := by
    have hpt : ∀ a ∈ Ea, uA a ^ 2 = (2 * Real.pi * (|a| / a ^ 2)) *
        ∫ ω in Eω, ‖bochnerFourier f ω‖ ^ 2 * ‖bochnerFourier ψ (a * ω)‖ ^ 2 := by
      intro a _; dsimp only [uA]; rw [Real.sq_sqrt (by positivity)]; ring
    have h1 : ContinuousOn (fun a : ℝ ↦ 2 * Real.pi * (|a| / a ^ 2)) Ea :=
      continuousOn_const.mul
        (continuous_abs.continuousOn.div ((continuous_pow 2).continuousOn)
          fun a ha ↦ pow_ne_zero 2 (hEa_ne a ha))
    have h2 : ContinuousOn (fun a : ℝ ↦
        ∫ ω in Eω, ‖bochnerFourier f ω‖ ^ 2 * ‖bochnerFourier ψ (a * ω)‖ ^ 2) Ea :=
      continuousOn_real_integral_b_of_joint
        ((((hFf_cont.norm.comp continuous_snd).pow 2).mul
          ((hFψ_cont.norm.comp (continuous_fst.mul continuous_snd)).pow 2)).continuousOn)
        hEa_ne hEω_cpt
    exact ((h1.mul h2).integrableOn_compact hEa_cpt).congr_fun
      (fun a ha ↦ (hpt a ha).symm) hEa_cpt.measurableSet
  have hvA_sq : IntegrableOn (fun a : ℝ ↦ vA a ^ 2) Ea volume := by
    have hpt : ∀ a ∈ Ea, vA a ^ 2 = (2 * Real.pi * (|a| / a ^ 2)) *
        ∫ ω : ℝ, ‖bochnerFourier (φ : ℝ → ℂ) ω‖ ^ 2 * ‖bochnerFourier ψ (a * ω)‖ ^ 2 := by
      intro a ha; dsimp only [vA]
      rw [Real.sq_sqrt (by positivity),
        integral_norm_sq_cwt_eq hφ_int hφ_mem hψ hadm.memLp_two (hEa_ne a ha)]; ring
    have hmeas_v : AEStronglyMeasurable (fun a : ℝ ↦ vA a ^ 2) (volume.restrict Ea) := by
      have hfull := (integrable_cwtEnergyDensity hφ_int hφ_mem hψ hadm).integral_prod_left
      refine hfull.aestronglyMeasurable.restrict.congr ?_
      filter_upwards [ae_restrict_mem hEa_cpt.measurableSet] with a ha
      rw [hpt a ha]; simp_rw [mul_assoc (2 * Real.pi * (|a| / a ^ 2))]; rw [integral_const_mul]
    have hFφ_sq : Integrable (fun ω : ℝ ↦ ‖bochnerFourier (φ : ℝ → ℂ) ω‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm
        (hφ_int.memLp_bochnerFourier_two hφ_mem).aestronglyMeasurable).mp
        (hφ_int.memLp_bochnerFourier_two hφ_mem)
    obtain ⟨C_a, hC_a⟩ := hEa_cpt.exists_bound_of_continuousOn
      ((continuousOn_const (c := (2 * Real.pi : ℝ))).mul
        (continuous_abs.continuousOn.div ((continuous_pow 2).continuousOn)
          fun a ha ↦ pow_ne_zero 2 (hEa_ne a ha))).norm
    let Mv : ℝ := max C_a 0 *
      ((((2 * Real.pi) ^ (-(1 : ℝ) / 2)) * ∫ t : ℝ, ‖ψ t‖) ^ 2 *
        ∫ ω : ℝ, ‖bochnerFourier (φ : ℝ → ℂ) ω‖ ^ 2)
    refine (integrableOn_const (C := Mv) hEa_cpt.measure_lt_top.ne).mono' hmeas_v ?_
    filter_upwards [ae_restrict_mem hEa_cpt.measurableSet] with a ha
    rw [Real.norm_of_nonneg (sq_nonneg _), hpt a ha]
    have h1' : 2 * Real.pi * (|a| / a ^ 2) ≤ max C_a 0 := by
      have h : ‖2 * Real.pi * (|a| / a ^ 2)‖ ≤ C_a := by
        simpa only [Pi.mul_apply, Pi.div_apply, norm_norm] using hC_a a ha
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h
      exact h.trans (le_max_left C_a 0)
    have h2' : ∫ ω : ℝ, ‖bochnerFourier (φ : ℝ → ℂ) ω‖ ^ 2 * ‖bochnerFourier ψ (a * ω)‖ ^ 2 ≤
        (((2 * Real.pi) ^ (-(1 : ℝ) / 2)) * ∫ t : ℝ, ‖ψ t‖) ^ 2 *
          ∫ ω : ℝ, ‖bochnerFourier (φ : ℝ → ℂ) ω‖ ^ 2 := by
      rw [← integral_const_mul]
      have hψ_bd2 : ∀ ω : ℝ, ‖bochnerFourier (φ : ℝ → ℂ) ω‖ ^ 2 * ‖bochnerFourier ψ (a * ω)‖ ^ 2 ≤
          (((2 * Real.pi) ^ (-(1 : ℝ) / 2)) * ∫ t : ℝ, ‖ψ t‖) ^ 2 *
            ‖bochnerFourier (φ : ℝ → ℂ) ω‖ ^ 2 := fun ω ↦ by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (norm_bochnerFourier_real_le ψ (a * ω)) 2) (sq_nonneg _)
      have hint_lhs : Integrable (fun ω : ℝ ↦
          ‖bochnerFourier (φ : ℝ → ℂ) ω‖ ^ 2 * ‖bochnerFourier ψ (a * ω)‖ ^ 2) volume :=
        (hFφ_sq.const_mul _).mono'
          ((hFφ_sq.aestronglyMeasurable.mul
            ((hFψ_cont.norm.comp (continuous_const.mul continuous_id)).pow 2).aestronglyMeasurable))
          (.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact hψ_bd2 ω)
      exact integral_mono hint_lhs (hFφ_sq.const_mul _) hψ_bd2
    dsimp only [Mv]; gcongr
  have huv_int : IntegrableOn (fun a : ℝ ↦ uA a * vA a) Ea volume := by
    have hmeas_uv : AEStronglyMeasurable (fun a : ℝ ↦ uA a * vA a) (volume.restrict Ea) := by
      have hm := (Real.continuous_sqrt.comp_aestronglyMeasurable huA_sq.aestronglyMeasurable).mul
        (Real.continuous_sqrt.comp_aestronglyMeasurable hvA_sq.aestronglyMeasurable)
      exact hm.congr (.of_forall fun a ↦ by
        change √(uA a ^ 2) * √(vA a ^ 2) = uA a * vA a
        rw [Real.sqrt_sq (Real.sqrt_nonneg _), Real.sqrt_sq (Real.sqrt_nonneg _)])
    refine (huA_sq.add hvA_sq).mono' hmeas_uv ?_
    filter_upwards with a
    rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    change uA a * vA a ≤ uA a ^ 2 + vA a ^ 2
    nlinarith [sq_nonneg (uA a - vA a), sq_nonneg (uA a), sq_nonneg (vA a)]
  have hv_bound : ∫ a in Ea, vA a ^ 2 ≤
      (2 * Real.pi * waveletAdmissibilityConst ψ) * ‖φ.toLp 2 volume‖ ^ 2 := by
    have hcongr : ∫ a in Ea, vA a ^ 2 = ∫ a in Ea, (∫ b : ℝ, ‖cwt ψ φ a b‖ ^ 2) / a ^ 2 :=
      setIntegral_congr_fun hEa_cpt.measurableSet fun a _ ↦ by
        dsimp only [vA]; rw [Real.sq_sqrt (by positivity), div_eq_mul_inv, mul_comm]
    rw [hcongr, ← norm_sq_toLp_schwartz φ, ← cwt_moyal_energy hφ_int hφ_mem hψ hadm]
    refine setIntegral_le_integral ?_
      (.of_forall fun a ↦ div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg a))
    have hpt : (fun a : ℝ ↦ (∫ b : ℝ, ‖cwt ψ φ a b‖ ^ 2) / a ^ 2) =ᵐ[volume]
        fun a : ℝ ↦ ∫ ω : ℝ, (2 * Real.pi * (|a| / a ^ 2)) *
          ‖bochnerFourier (φ : ℝ → ℂ) ω‖ ^ 2 * ‖bochnerFourier ψ (a * ω)‖ ^ 2 := by
      filter_upwards [ae_ne_zero_real] with a ha
      rw [integral_norm_sq_cwt_eq hφ_int hφ_mem hψ hadm.memLp_two ha]
      simp_rw [mul_assoc (2 * Real.pi * (|a| / a ^ 2))]; rw [integral_const_mul]; ring
    exact (integrable_cwtEnergyDensity hφ_int hφ_mem hψ hadm).integral_prod_left.congr hpt.symm
  have hu_eq : ∫ a in Ea, uA a ^ 2 =
      (2 * Real.pi) * ∫ ω in Eω, ‖bochnerFourier f ω‖ ^ 2 *
        ∫ a in Ea, ‖bochnerFourier ψ (a * ω)‖ ^ 2 * (|a| / a ^ 2) := by
    have hpt1 : ∀ a ∈ Ea, uA a ^ 2 =
        ∫ ω in Eω, (2 * Real.pi * (|a| / a ^ 2)) *
          (‖bochnerFourier f ω‖ ^ 2 * ‖bochnerFourier ψ (a * ω)‖ ^ 2) := by
      intro a _; dsimp only [uA]
      rw [Real.sq_sqrt (by positivity), ← integral_const_mul]
      exact setIntegral_congr_fun hEω_cpt.measurableSet fun ω _ ↦ by ring
    rw [setIntegral_congr_fun hEa_cpt.measurableSet hpt1]
    let Φ_u : ℝ × ℝ → ℝ := fun p ↦
      (2 * Real.pi * (|p.1| / p.1 ^ 2)) *
        (‖bochnerFourier f p.2‖ ^ 2 * ‖bochnerFourier ψ (p.1 * p.2)‖ ^ 2)
    have hΨ_cont : ContinuousOn Φ_u (Ea ×ˢ Eω) := by
      have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ 2 * Real.pi * (|p.1| / p.1 ^ 2)) (Ea ×ˢ Eω) :=
        continuousOn_const.mul
          ((continuous_abs.comp continuous_fst).continuousOn.div
            ((continuous_fst.pow 2).continuousOn) fun p hp ↦ pow_ne_zero 2 (hEa_ne p.1 hp.1))
      exact h1.mul (((hFf_cont.norm.comp continuous_snd).pow 2).mul
        ((hFψ_cont.norm.comp (continuous_fst.mul continuous_snd)).pow 2)).continuousOn
    have hΨ_int : Integrable Φ_u ((volume.restrict Ea).prod (volume.restrict Eω)) := by
      rw [Measure.prod_restrict]
      exact (hΨ_cont.integrableOn_compact (hEa_cpt.prod hEω_cpt)).integrable
    have hswap := integral_prod_symm Φ_u hΨ_int
    rw [integral_prod _ hΨ_int] at hswap
    have hswap' : (∫ x in Ea, ∫ y in Eω, Φ_u (x, y)) = ∫ y in Eω, ∫ x in Ea, Φ_u (x, y) := hswap
    rw [hswap', ← integral_const_mul]
    refine setIntegral_congr_fun hEω_cpt.measurableSet fun ω _ ↦ ?_
    have hpt2 : (fun a : ℝ ↦ Φ_u (a, ω)) = fun a : ℝ ↦
        ((2 * Real.pi) * ‖bochnerFourier f ω‖ ^ 2) *
          (‖bochnerFourier ψ (a * ω)‖ ^ 2 * (|a| / a ^ 2)) := by ext a; dsimp only [Φ_u]; ring
    rw [setIntegral_congr_fun hEa_cpt.measurableSet fun a _ ↦ congrFun hpt2 a,
      integral_const_mul]; ring
  have hint_lhs := integrableOn_norm_boxKernel_mul_cwt hf hψ hadm hEa_cpt hEa_ne hEb_cpt hEω_cpt φ
  have hnorm_a : ‖∫ a in Ea, ((Real.sqrt |a| * (a ^ 2)⁻¹ : ℝ) : ℂ) *
      ∫ b in Eb, starRingEnd ℂ (bochnerFourierInv (cwtTruncSpecKernel ψ f Eω a) b) *
        cwt ψ φ a b‖ ≤ Real.sqrt (∫ a in Ea, uA a ^ 2) * Real.sqrt (∫ a in Ea, vA a ^ 2) :=
    (norm_integral_le_integral_norm _).trans
      ((setIntegral_mono_on hint_lhs huv_int hEa_cpt.measurableSet hinner_b).trans
        (setIntegral_mul_le_sqrt_mul_sqrt huA_sq hvA_sq huv_int))
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr h2piC_pos.le)]
  have hsq1 : Real.sqrt ((2 * Real.pi) * ∫ ω in Eω, ‖bochnerFourier f ω‖ ^ 2 *
        ∫ a in Ea, ‖bochnerFourier ψ (a * ω)‖ ^ 2 * (|a| / a ^ 2)) =
      Real.sqrt (2 * Real.pi) * Real.sqrt (∫ ω in Eω, ‖bochnerFourier f ω‖ ^ 2 *
        ∫ a in Ea, ‖bochnerFourier ψ (a * ω)‖ ^ 2 * (|a| / a ^ 2)) :=
    Real.sqrt_mul (by positivity) _
  have hsq2 : Real.sqrt ((2 * Real.pi * waveletAdmissibilityConst ψ) * ‖φ.toLp 2 volume‖ ^ 2) =
      Real.sqrt (2 * Real.pi * waveletAdmissibilityConst ψ) * ‖φ.toLp 2 volume‖ := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]
  have hsq3 : Real.sqrt ((waveletAdmissibilityConst ψ)⁻¹ * ∫ ω in Eω, ‖bochnerFourier f ω‖ ^ 2 *
        ∫ a in Ea, ‖bochnerFourier ψ (a * ω)‖ ^ 2 * (|a| / a ^ 2)) =
      Real.sqrt (waveletAdmissibilityConst ψ)⁻¹ * Real.sqrt (∫ ω in Eω, ‖bochnerFourier f ω‖ ^ 2 *
        ∫ a in Ea, ‖bochnerFourier ψ (a * ω)‖ ^ 2 * (|a| / a ^ 2)) :=
    Real.sqrt_mul (inv_nonneg.mpr hCψ_pos.le) _
  have hpi_cancel : (2 * Real.pi * waveletAdmissibilityConst ψ)⁻¹ *
      (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi * waveletAdmissibilityConst ψ)) =
      Real.sqrt (waveletAdmissibilityConst ψ)⁻¹ := by
    have hsq : ((2 * Real.pi * waveletAdmissibilityConst ψ)⁻¹ *
        (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi * waveletAdmissibilityConst ψ))) ^ 2 =
        (Real.sqrt (waveletAdmissibilityConst ψ)⁻¹) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
        Real.sq_sqrt (inv_nonneg.mpr hCψ_pos.le)]
      field_simp [hCψ_pos.ne']
    exact (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp hsq
  calc (2 * Real.pi * waveletAdmissibilityConst ψ)⁻¹ *
        ‖∫ a in Ea, ((Real.sqrt |a| * (a ^ 2)⁻¹ : ℝ) : ℂ) *
          ∫ b in Eb, starRingEnd ℂ (bochnerFourierInv (cwtTruncSpecKernel ψ f Eω a) b) *
            cwt ψ φ a b‖
      ≤ (2 * Real.pi * waveletAdmissibilityConst ψ)⁻¹ *
          (Real.sqrt (∫ a in Ea, uA a ^ 2) * Real.sqrt (∫ a in Ea, vA a ^ 2)) :=
        mul_le_mul_of_nonneg_left hnorm_a (inv_nonneg.mpr h2piC_pos.le)
    _ ≤ (2 * Real.pi * waveletAdmissibilityConst ψ)⁻¹ *
          (Real.sqrt ((2 * Real.pi) * ∫ ω in Eω, ‖bochnerFourier f ω‖ ^ 2 *
              ∫ a in Ea, ‖bochnerFourier ψ (a * ω)‖ ^ 2 * (|a| / a ^ 2)) *
            Real.sqrt ((2 * Real.pi * waveletAdmissibilityConst ψ) * ‖φ.toLp 2 volume‖ ^ 2)) := by
        rw [hu_eq]; gcongr
    _ = ((2 * Real.pi * waveletAdmissibilityConst ψ)⁻¹ *
          (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi * waveletAdmissibilityConst ψ))) *
          Real.sqrt (∫ ω in Eω, ‖bochnerFourier f ω‖ ^ 2 *
            ∫ a in Ea, ‖bochnerFourier ψ (a * ω)‖ ^ 2 * (|a| / a ^ 2)) *
          ‖φ.toLp 2 volume‖ := by rw [hsq1, hsq2]; ring
    _ = Real.sqrt ((waveletAdmissibilityConst ψ)⁻¹ *
          ∫ ω in Eω, ‖bochnerFourier f ω‖ ^ 2 *
            ∫ a in Ea, ‖bochnerFourier ψ (a * ω)‖ ^ 2 * (|a| / a ^ 2)) *
          ‖φ.toLp 2 volume‖ := by rw [hpi_cancel, hsq3]

/-! ### 2. Box-Decomposition Additivity and Tail Bounds -/

/-- Almost-everywhere disjoint additivity of `cwtBoxReconstruct` in the scale coordinate `Ea`. -/
theorem cwtBoxReconstruct_union_scale_ae {f ψ : ℝ → ℂ}
    (hf : Integrable f volume) (hψ : Integrable ψ volume)
    {Ea₁ Ea₂ Eb Eω : Set ℝ} (had : AEDisjoint volume Ea₁ Ea₂)
    (hEa₁_cpt : IsCompact Ea₁) (hEa₁_ne : ∀ a ∈ Ea₁, a ≠ 0)
    (hEa₂_cpt : IsCompact Ea₂) (hEa₂_ne : ∀ a ∈ Ea₂, a ≠ 0)
    (hEb_cpt : IsCompact Eb) (hEω_cpt : IsCompact Eω) :
    cwtBoxReconstruct ψ f (Ea₁ ∪ Ea₂) Eb Eω =
      cwtBoxReconstruct ψ f Ea₁ Eb Eω + cwtBoxReconstruct ψ f Ea₂ Eb Eω := by
  rw [cwtBoxReconstruct_def, cwtBoxReconstruct_def, cwtBoxReconstruct_def,
    Set.union_prod, Measure.volume_eq_prod]
  refine setIntegral_union₀ ?_ (hEa₂_cpt.measurableSet.prod hEb_cpt.measurableSet).nullMeasurableSet
    (integrableOn_cwtBoxIntegrand hf hψ hEa₁_cpt hEa₁_ne hEb_cpt hEω_cpt)
    (integrableOn_cwtBoxIntegrand hf hψ hEa₂_cpt hEa₂_ne hEb_cpt hEω_cpt)
  rw [AEDisjoint, ← Set.inter_prod, Measure.prod_prod, had, zero_mul]

/-- Almost-everywhere disjoint additivity of `cwtBoxReconstruct` in the translation coordinate
`Eb`. -/
theorem cwtBoxReconstruct_union_trans_ae {f ψ : ℝ → ℂ}
    (hf : Integrable f volume) (hψ : Integrable ψ volume)
    {Ea Eb₁ Eb₂ Eω : Set ℝ} (had : AEDisjoint volume Eb₁ Eb₂)
    (hEa_cpt : IsCompact Ea) (hEa_ne : ∀ a ∈ Ea, a ≠ 0)
    (hEb₁_cpt : IsCompact Eb₁) (hEb₂_cpt : IsCompact Eb₂) (hEω_cpt : IsCompact Eω) :
    cwtBoxReconstruct ψ f Ea (Eb₁ ∪ Eb₂) Eω =
      cwtBoxReconstruct ψ f Ea Eb₁ Eω + cwtBoxReconstruct ψ f Ea Eb₂ Eω := by
  rw [cwtBoxReconstruct_def, cwtBoxReconstruct_def, cwtBoxReconstruct_def,
    Set.prod_union, Measure.volume_eq_prod]
  refine setIntegral_union₀ ?_ (hEa_cpt.measurableSet.prod hEb₂_cpt.measurableSet).nullMeasurableSet
    (integrableOn_cwtBoxIntegrand hf hψ hEa_cpt hEa_ne hEb₁_cpt hEω_cpt)
    (integrableOn_cwtBoxIntegrand hf hψ hEa_cpt hEa_ne hEb₂_cpt hEω_cpt)
  rw [AEDisjoint, ← Set.prod_inter, Measure.prod_prod, had, mul_zero]

/-- Almost-everywhere disjoint additivity of `cwtBoxReconstruct` in the frequency coordinate
`Eω`. -/
theorem cwtBoxReconstruct_union_freq_ae {f ψ : ℝ → ℂ}
    (hf : Integrable f volume) (hψ : Integrable ψ volume)
    {Ea Eb Eω₁ Eω₂ : Set ℝ} (had : AEDisjoint volume Eω₁ Eω₂)
    (hEa_cpt : IsCompact Ea) (hEa_ne : ∀ a ∈ Ea, a ≠ 0)
    (hEb_cpt : IsCompact Eb) (hEω₁_cpt : IsCompact Eω₁) (hEω₂_cpt : IsCompact Eω₂) :
    cwtBoxReconstruct ψ f Ea Eb (Eω₁ ∪ Eω₂) =
      cwtBoxReconstruct ψ f Ea Eb Eω₁ + cwtBoxReconstruct ψ f Ea Eb Eω₂ := by
  rw [cwtBoxReconstruct_def, cwtBoxReconstruct_def, cwtBoxReconstruct_def, Measure.volume_eq_prod]
  have hFf_c := continuous_bochnerFourier hf
  have hFψ_c := continuous_bochnerFourier hψ
  have hpt : ∀ p ∈ Ea ×ˢ Eb,
      ((((2 * Real.pi * waveletAdmissibilityConst ψ)⁻¹ : ℝ) : ℂ) *
        ∫ ω in Eω₁ ∪ Eω₂,
          bochnerFourier f ω * (Real.sqrt |p.1| : ℂ) *
            Complex.exp (((p.2 * ω : ℝ) : ℂ) * Complex.I) *
            starRingEnd ℂ (bochnerFourier ψ (p.1 * ω))) •
      ((p.1 ^ 2)⁻¹ • waveletAtomLp
        (by classical exact if hψ : MemLp ψ 2 volume then hψ.toLp ψ else 0) p.1 p.2) =
      ((((2 * Real.pi * waveletAdmissibilityConst ψ)⁻¹ : ℝ) : ℂ) *
        ∫ ω in Eω₁,
          bochnerFourier f ω * (Real.sqrt |p.1| : ℂ) *
            Complex.exp (((p.2 * ω : ℝ) : ℂ) * Complex.I) *
            starRingEnd ℂ (bochnerFourier ψ (p.1 * ω))) •
      ((p.1 ^ 2)⁻¹ • waveletAtomLp
        (by classical exact if hψ : MemLp ψ 2 volume then hψ.toLp ψ else 0) p.1 p.2) +
      ((((2 * Real.pi * waveletAdmissibilityConst ψ)⁻¹ : ℝ) : ℂ) *
        ∫ ω in Eω₂,
          bochnerFourier f ω * (Real.sqrt |p.1| : ℂ) *
            Complex.exp (((p.2 * ω : ℝ) : ℂ) * Complex.I) *
            starRingEnd ℂ (bochnerFourier ψ (p.1 * ω))) •
      ((p.1 ^ 2)⁻¹ • waveletAtomLp
        (by classical exact if hψ : MemLp ψ 2 volume then hψ.toLp ψ else 0) p.1 p.2) := by
    intro p _
    have hcont : Continuous (fun ω : ℝ ↦
        bochnerFourier f ω * (Real.sqrt |p.1| : ℂ) *
          Complex.exp (((p.2 * ω : ℝ) : ℂ) * Complex.I) *
          starRingEnd ℂ (bochnerFourier ψ (p.1 * ω))) := by fun_prop
    rw [setIntegral_union₀ had hEω₂_cpt.measurableSet.nullMeasurableSet
      (hcont.continuousOn.integrableOn_compact hEω₁_cpt)
      (hcont.continuousOn.integrableOn_compact hEω₂_cpt), mul_add, add_smul]
  rw [setIntegral_congr_fun (hEa_cpt.measurableSet.prod hEb_cpt.measurableSet) hpt,
    integral_add (integrableOn_cwtBoxIntegrand hf hψ hEa_cpt hEa_ne hEb_cpt hEω₁_cpt)
      (integrableOn_cwtBoxIntegrand hf hψ hEa_cpt hEa_ne hEb_cpt hEω₂_cpt)]

/-- Translation-tail $L^2(\mathbb{R})$ norm estimate for `cwtBoxReconstruct`. -/
theorem norm_cwtBoxReconstruct_trans_tail_le {f ψ : ℝ → ℂ}
    (hf : Integrable f volume) (hψ : Integrable ψ volume) (hadm : IsAdmissibleWavelet ψ)
    {Ea Eb Eω : Set ℝ} (hEa_cpt : IsCompact Ea) (hEa_ne : ∀ a ∈ Ea, a ≠ 0)
    (hEb_cpt : IsCompact Eb) (hEω_cpt : IsCompact Eω) :
    ‖cwtBoxReconstruct ψ f Ea Eb Eω‖ ≤
      (2 * Real.pi * waveletAdmissibilityConst ψ)⁻¹ *
        ∫ a in Ea, (|a| * (a ^ 2)⁻¹ * ∫ t : ℝ, ‖ψ t‖) *
          Real.sqrt (∫ b in Eb,
            ‖bochnerFourierInv (cwtTruncSpecKernel ψ f Eω a) b‖ ^ 2) := by
  have hCψ_pos : 0 < waveletAdmissibilityConst ψ := hadm.pos_admissibilityConst
  have h2piC_pos : 0 < 2 * Real.pi * waveletAdmissibilityConst ψ := by positivity
  refine norm_le_of_forall_schwartz_inner_le _ (mul_nonneg (inv_nonneg.mpr h2piC_pos.le)
    (setIntegral_nonneg_of_ae (.of_forall fun _ ↦
      mul_nonneg (by positivity) (Real.sqrt_nonneg _)))) fun φ ↦ ?_
  rw [inner_cwtBoxReconstruct_schwartz hf hψ hadm hEa_cpt hEa_ne hEb_cpt hEω_cpt φ]
  have hφ_int : Integrable (φ : ℝ → ℂ) volume := φ.integrable
  have hφ_mem : MemLp (φ : ℝ → ℂ) 2 volume := φ.memLp 2 volume
  have hpt : ∀ a ∈ Ea,
      ‖((Real.sqrt |a| * (a ^ 2)⁻¹ : ℝ) : ℂ) *
        ∫ b in Eb, starRingEnd ℂ (bochnerFourierInv (cwtTruncSpecKernel ψ f Eω a) b) *
          cwt ψ φ a b‖ ≤
      ((|a| * (a ^ 2)⁻¹ * ∫ t : ℝ, ‖ψ t‖) *
        Real.sqrt (∫ b in Eb,
          ‖bochnerFourierInv (cwtTruncSpecKernel ψ f Eω a) b‖ ^ 2)) * ‖φ.toLp 2 volume‖ := by
    intro a haEa
    have ha_ne : a ≠ 0 := hEa_ne a haEa
    obtain ⟨hK1, hK2⟩ := cwtTruncSpecKernel_integrable_and_memLp hf hψ hEω_cpt.measurableSet
      hEω_cpt.measure_lt_top a
    obtain ⟨hFφ1, hFφ2⟩ :=
      cwtFreqKernel_integrable_and_memLp hφ_int hφ_mem hψ hadm.memLp_two ha_ne
    have hinv_mem := hK1.memLp_bochnerFourierInv_two hK2
    have hind_int : Integrable (Eb.indicator (bochnerFourierInv (cwtTruncSpecKernel ψ f Eω a)))
        volume :=
      (integrableOn_of_memLp_isCompact hinv_mem hEb_cpt).integrable_indicator hEb_cpt.measurableSet
    have hind_mem : MemLp (Eb.indicator (bochnerFourierInv (cwtTruncSpecKernel ψ f Eω a))) 2
        volume :=
      hinv_mem.indicator hEb_cpt.measurableSet.nullMeasurableSet
    have hb_eq : (∫ b in Eb, starRingEnd ℂ (bochnerFourierInv (cwtTruncSpecKernel ψ f Eω a) b) *
          cwt ψ φ a b) =
        ∫ ω : ℝ, starRingEnd ℂ (bochnerFourier
          (Eb.indicator (bochnerFourierInv (cwtTruncSpecKernel ψ f Eω a))) ω) *
          cwtFreqKernel ψ φ a ω := by
      have h1 : (∫ b in Eb, starRingEnd ℂ (bochnerFourierInv (cwtTruncSpecKernel ψ f Eω a) b) *
            cwt ψ φ a b) =
          ∫ b : ℝ, starRingEnd ℂ
            (Eb.indicator (bochnerFourierInv (cwtTruncSpecKernel ψ f Eω a)) b) *
            bochnerFourierInv (cwtFreqKernel ψ φ a) b := by
        rw [← integral_indicator hEb_cpt.measurableSet]
        refine integral_congr_ae (.of_forall fun b ↦ ?_)
        by_cases hb : b ∈ Eb
        · dsimp only; rw [Set.indicator_of_mem hb, Set.indicator_of_mem hb,
            bochnerFourierInv_cwtFreqKernel_eq hφ_int hφ_mem hψ hadm.memLp_two ha_ne b]
        · simp [hb]
      rw [h1, integral_star_mul_bochnerFourierInv_eq hind_int hind_mem hFφ1 hFφ2]
    have hcs := norm_setIntegral_mul_le_sqrt_mul_sqrt (s := univ)
      ((memLp_two_iff_integrable_sq_norm
        (hind_int.memLp_bochnerFourier_two hind_mem).star.aestronglyMeasurable).mp
        (hind_int.memLp_bochnerFourier_two hind_mem).star).integrableOn
      ((memLp_two_iff_integrable_sq_norm hFφ2.aestronglyMeasurable).mp hFφ2).integrableOn
      ((hind_int.memLp_bochnerFourier_two hind_mem).star.integrable_mul hFφ2).integrableOn
    simp only [Measure.restrict_univ, Pi.star_apply, RCLike.star_def] at hcs
    simp_rw [RCLike.norm_conj] at hcs
    rw [hind_int.integral_norm_sq_bochnerFourier_eq hind_mem] at hcs
    have hind_sq :
        (∫ b : ℝ, ‖Eb.indicator (bochnerFourierInv (cwtTruncSpecKernel ψ f Eω a)) b‖ ^ 2) =
        ∫ b in Eb, ‖bochnerFourierInv (cwtTruncSpecKernel ψ f Eω a) b‖ ^ 2 := by
      have h1 : (fun b : ℝ ↦
            ‖Eb.indicator (bochnerFourierInv (cwtTruncSpecKernel ψ f Eω a)) b‖ ^ 2) =
          Eb.indicator (fun b : ℝ ↦ ‖bochnerFourierInv (cwtTruncSpecKernel ψ f Eω a) b‖ ^ 2) := by
        ext b; by_cases hb : b ∈ Eb <;> simp [hb]
      rw [h1, integral_indicator hEb_cpt.measurableSet]
    have hFφ_bd : Real.sqrt (∫ ω : ℝ, ‖cwtFreqKernel ψ φ a ω‖ ^ 2) ≤
        Real.sqrt |a| * (∫ t : ℝ, ‖ψ t‖) * ‖φ.toLp 2 volume‖ := by
      have hle : ∫ ω : ℝ, ‖cwtFreqKernel ψ φ a ω‖ ^ 2 ≤
          (Real.sqrt |a| * (∫ t : ℝ, ‖ψ t‖)) ^ 2 * ‖φ.toLp 2 volume‖ ^ 2 := by
        rw [← norm_sq_toLp_schwartz φ, ← hφ_int.integral_norm_sq_bochnerFourier_eq hφ_mem,
          ← integral_const_mul]
        refine integral_mono
          ((memLp_two_iff_integrable_sq_norm hFφ2.aestronglyMeasurable).mp hFφ2)
          (((memLp_two_iff_integrable_sq_norm
            (hφ_int.memLp_bochnerFourier_two hφ_mem).aestronglyMeasurable).mp
            (hφ_int.memLp_bochnerFourier_two hφ_mem)).const_mul _) fun ω ↦ ?_
        rw [cwtFreqKernel_def]
        simp only [norm_mul, Complex.norm_real, RCLike.norm_conj,
          Real.norm_of_nonneg (by positivity : 0 ≤ (2 * Real.pi) ^ (1 / 2 : ℝ) * Real.sqrt |a|)]
        have hbd := norm_bochnerFourier_real_le ψ (a * ω)
        have hpi : (2 * Real.pi) ^ (1 / 2 : ℝ) * (2 * Real.pi) ^ (-(1 : ℝ) / 2) = 1 := by
          rw [← Real.rpow_add (by positivity)]; norm_num
        have h1 : (2 * Real.pi) ^ (1 / 2 : ℝ) * Real.sqrt |a| * ‖bochnerFourier (φ : ℝ → ℂ) ω‖ *
              ‖bochnerFourier ψ (a * ω)‖ ≤
            (Real.sqrt |a| * ∫ t : ℝ, ‖ψ t‖) * ‖bochnerFourier (φ : ℝ → ℂ) ω‖ := by
          calc (2 * Real.pi) ^ (1 / 2 : ℝ) * Real.sqrt |a| * ‖bochnerFourier (φ : ℝ → ℂ) ω‖ *
                ‖bochnerFourier ψ (a * ω)‖
              ≤ (2 * Real.pi) ^ (1 / 2 : ℝ) * Real.sqrt |a| * ‖bochnerFourier (φ : ℝ → ℂ) ω‖ *
                  (((2 * Real.pi) ^ (-(1 : ℝ) / 2)) * ∫ t : ℝ, ‖ψ t‖) := by gcongr
            _ = ((2 * Real.pi) ^ (1 / 2 : ℝ) * (2 * Real.pi) ^ (-(1 : ℝ) / 2)) *
                  (Real.sqrt |a| * ∫ t : ℝ, ‖ψ t‖) * ‖bochnerFourier (φ : ℝ → ℂ) ω‖ := by ring
            _ = (Real.sqrt |a| * ∫ t : ℝ, ‖ψ t‖) * ‖bochnerFourier (φ : ℝ → ℂ) ω‖ := by
                  rw [hpi, one_mul]
        calc ((2 * Real.pi) ^ (1 / 2 : ℝ) * Real.sqrt |a| * ‖bochnerFourier (φ : ℝ → ℂ) ω‖ *
              ‖bochnerFourier ψ (a * ω)‖) ^ 2
            ≤ ((Real.sqrt |a| * ∫ t : ℝ, ‖ψ t‖) * ‖bochnerFourier (φ : ℝ → ℂ) ω‖) ^ 2 :=
              pow_le_pow_left₀ (by positivity) h1 2
          _ = (Real.sqrt |a| * ∫ t : ℝ, ‖ψ t‖) ^ 2 * ‖bochnerFourier (φ : ℝ → ℂ) ω‖ ^ 2 := by ring
      calc Real.sqrt (∫ ω : ℝ, ‖cwtFreqKernel ψ φ a ω‖ ^ 2)
          ≤ Real.sqrt ((Real.sqrt |a| * (∫ t : ℝ, ‖ψ t‖)) ^ 2 * ‖φ.toLp 2 volume‖ ^ 2) :=
            Real.sqrt_le_sqrt hle
        _ = Real.sqrt |a| * (∫ t : ℝ, ‖ψ t‖) * ‖φ.toLp 2 volume‖ := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
              Real.sqrt_sq (norm_nonneg _)]
    rw [hind_sq] at hcs
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hb_eq]
    calc Real.sqrt |a| * (a ^ 2)⁻¹ *
          ‖∫ ω : ℝ, starRingEnd ℂ (bochnerFourier
              (Eb.indicator (bochnerFourierInv (cwtTruncSpecKernel ψ f Eω a))) ω) *
            cwtFreqKernel ψ φ a ω‖
        ≤ Real.sqrt |a| * (a ^ 2)⁻¹ *
            (Real.sqrt (∫ b in Eb, ‖bochnerFourierInv (cwtTruncSpecKernel ψ f Eω a) b‖ ^ 2) *
              (Real.sqrt |a| * (∫ t : ℝ, ‖ψ t‖) * ‖φ.toLp 2 volume‖)) :=
          mul_le_mul_of_nonneg_left
            (hcs.trans (mul_le_mul_of_nonneg_left hFφ_bd (Real.sqrt_nonneg _))) (by positivity)
      _ = ((Real.sqrt |a| * Real.sqrt |a|) * (a ^ 2)⁻¹ * ∫ t : ℝ, ‖ψ t‖) *
            Real.sqrt (∫ b in Eb, ‖bochnerFourierInv (cwtTruncSpecKernel ψ f Eω a) b‖ ^ 2) *
            ‖φ.toLp 2 volume‖ := by ring
      _ = ((|a| * (a ^ 2)⁻¹ * ∫ t : ℝ, ‖ψ t‖) *
            Real.sqrt (∫ b in Eb, ‖bochnerFourierInv (cwtTruncSpecKernel ψ f Eω a) b‖ ^ 2)) *
            ‖φ.toLp 2 volume‖ := by rw [Real.mul_self_sqrt (abs_nonneg a)]
  have hint_rhs : IntegrableOn (fun a : ℝ ↦ (|a| * (a ^ 2)⁻¹ * ∫ t : ℝ, ‖ψ t‖) *
      Real.sqrt (∫ b in Eb, ‖bochnerFourierInv (cwtTruncSpecKernel ψ f Eω a) b‖ ^ 2))
      Ea volume := by
    have h1 : ContinuousOn (fun a : ℝ ↦ |a| * (a ^ 2)⁻¹ * ∫ t : ℝ, ‖ψ t‖) Ea :=
      ((continuous_abs.continuousOn.div ((continuous_pow 2).continuousOn)
        fun a ha ↦ pow_ne_zero 2 (hEa_ne a ha)).congr
        fun _ _ ↦ div_eq_mul_inv _ _).mul continuousOn_const
    have h2 : ContinuousOn (fun a : ℝ ↦
        ∫ b in Eb, ‖bochnerFourierInv (cwtTruncSpecKernel ψ f Eω a) b‖ ^ 2) Ea :=
      continuousOn_real_integral_b_of_joint
        ((continuousOn_bochnerFourierInv_cwtTruncSpecKernel hf hψ hEω_cpt).norm.pow 2)
        hEa_ne hEb_cpt
    exact (h1.mul (Real.continuous_sqrt.comp_continuousOn h2)).integrableOn_compact hEa_cpt
  have hint_lhs := integrableOn_norm_boxKernel_mul_cwt hf hψ hadm hEa_cpt hEa_ne hEb_cpt hEω_cpt φ
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr h2piC_pos.le)]
  calc (2 * Real.pi * waveletAdmissibilityConst ψ)⁻¹ *
        ‖∫ a in Ea, ((Real.sqrt |a| * (a ^ 2)⁻¹ : ℝ) : ℂ) *
          ∫ b in Eb, starRingEnd ℂ (bochnerFourierInv (cwtTruncSpecKernel ψ f Eω a) b) *
            cwt ψ φ a b‖
      ≤ (2 * Real.pi * waveletAdmissibilityConst ψ)⁻¹ *
          ∫ a in Ea, ‖((Real.sqrt |a| * (a ^ 2)⁻¹ : ℝ) : ℂ) *
            ∫ b in Eb, starRingEnd ℂ (bochnerFourierInv (cwtTruncSpecKernel ψ f Eω a) b) *
              cwt ψ φ a b‖ :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (inv_nonneg.mpr h2piC_pos.le)
    _ ≤ (2 * Real.pi * waveletAdmissibilityConst ψ)⁻¹ *
          ∫ a in Ea, ((|a| * (a ^ 2)⁻¹ * ∫ t : ℝ, ‖ψ t‖) *
            Real.sqrt (∫ b in Eb,
              ‖bochnerFourierInv (cwtTruncSpecKernel ψ f Eω a) b‖ ^ 2)) * ‖φ.toLp 2 volume‖ :=
        mul_le_mul_of_nonneg_left
          (setIntegral_mono_on hint_lhs (hint_rhs.mul_const _) hEa_cpt.measurableSet hpt)
          (inv_nonneg.mpr h2piC_pos.le)
    _ = ((2 * Real.pi * waveletAdmissibilityConst ψ)⁻¹ *
          ∫ a in Ea, (|a| * (a ^ 2)⁻¹ * ∫ t : ℝ, ‖ψ t‖) *
            Real.sqrt (∫ b in Eb,
              ‖bochnerFourierInv (cwtTruncSpecKernel ψ f Eω a) b‖ ^ 2)) * ‖φ.toLp 2 volume‖ := by
        rw [integral_mul_const]; ring

/-- Frequency-tail $L^2(\mathbb{R})$ norm estimate for `cwtBoxReconstruct` independent of
`(Ea, Eb)`. -/
theorem norm_cwtBoxReconstruct_freq_tail_le {f ψ : ℝ → ℂ}
    (hf : Integrable f volume) (hf₂ : MemLp f 2 volume)
    (hψ : Integrable ψ volume) (hadm : IsAdmissibleWavelet ψ)
    {Ea Eb Eω' Eω₀ : Set ℝ} (hEa_cpt : IsCompact Ea) (hEa_ne : ∀ a ∈ Ea, a ≠ 0)
    (hEb_cpt : IsCompact Eb) (hEω'_cpt : IsCompact Eω') (hsub : volume (Eω' \ Eω₀ᶜ) = 0) :
    ‖cwtBoxReconstruct ψ f Ea Eb Eω'‖ ≤
      Real.sqrt (∫ ω in Eω₀ᶜ, ‖bochnerFourier f ω‖ ^ 2) := by
  have hCψ_pos : 0 < waveletAdmissibilityConst ψ := hadm.pos_admissibilityConst
  have hFf_sq : Integrable (fun ω : ℝ ↦ ‖bochnerFourier f ω‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (hf.memLp_bochnerFourier_two hf₂).aestronglyMeasurable).mp
      (hf.memLp_bochnerFourier_two hf₂)
  refine (norm_cwtBoxReconstruct_le hf hψ hadm hEa_cpt hEa_ne hEb_cpt hEω'_cpt).trans
    (Real.sqrt_le_sqrt ?_)
  have hinner : ∀ᵐ ω ∂(volume.restrict Eω'),
      ‖bochnerFourier f ω‖ ^ 2 *
        (∫ a in Ea, ‖bochnerFourier ψ (a * ω)‖ ^ 2 * (|a| / a ^ 2)) ≤
      ‖bochnerFourier f ω‖ ^ 2 * waveletAdmissibilityConst ψ := by
    filter_upwards [ae_restrict_of_ae ae_ne_zero_real] with ω hω
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [← integral_scale_bochnerFourier_sq hω]
    exact setIntegral_le_integral (by
      have h1 := (hadm.integrable_div_abs.comp_mul_right' hω).const_mul |ω|
      refine h1.congr ?_
      filter_upwards [ae_ne_zero_real] with a ha
      rw [abs_mul]
      have habs : |a| / a ^ 2 = |a|⁻¹ := by rw [← sq_abs a, sq, div_self_mul_self']
      rw [habs, div_eq_mul_inv, mul_inv]; field_simp [abs_ne_zero.mpr hω, abs_ne_zero.mpr ha])
      (.of_forall fun _ ↦ by positivity)
  have hmeas_lhs : AEStronglyMeasurable (fun ω : ℝ ↦
      ‖bochnerFourier f ω‖ ^ 2 * ∫ a in Ea, ‖bochnerFourier ψ (a * ω)‖ ^ 2 * (|a| / a ^ 2))
      (volume.restrict Eω') := by
    have hmeas_a : Measurable (fun ω : ℝ ↦
        ∫ a in Ea, ‖bochnerFourier ψ (a * ω)‖ ^ 2 * (|a| / a ^ 2)) := by
      have hjoint : Measurable (fun p : ℝ × ℝ ↦
          ‖bochnerFourier ψ (p.2 * p.1)‖ ^ 2 * (|p.2| / p.2 ^ 2)) :=
        (((continuous_bochnerFourier hψ).norm.comp
          (continuous_snd.mul continuous_fst)).pow 2).measurable.mul
          ((measurable_snd.norm).div (measurable_snd.pow_const 2))
      exact StronglyMeasurable.measurable (hjoint.stronglyMeasurable.integral_prod_right')
    exact (((continuous_bochnerFourier hf).norm.pow 2).measurable.mul hmeas_a).aestronglyMeasurable
  have hint_lhs : IntegrableOn (fun ω : ℝ ↦
      ‖bochnerFourier f ω‖ ^ 2 * ∫ a in Ea, ‖bochnerFourier ψ (a * ω)‖ ^ 2 * (|a| / a ^ 2))
      Eω' volume :=
    (hFf_sq.integrableOn.mul_const _).mono' hmeas_lhs (by
      filter_upwards [hinner] with ω hω
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _)
        (setIntegral_nonneg_of_ae (.of_forall fun _ ↦ by positivity)))]
      exact hω)
  calc (waveletAdmissibilityConst ψ)⁻¹ *
        ∫ ω in Eω', ‖bochnerFourier f ω‖ ^ 2 *
          ∫ a in Ea, ‖bochnerFourier ψ (a * ω)‖ ^ 2 * (|a| / a ^ 2)
      ≤ (waveletAdmissibilityConst ψ)⁻¹ *
          ∫ ω in Eω', ‖bochnerFourier f ω‖ ^ 2 * waveletAdmissibilityConst ψ :=
        mul_le_mul_of_nonneg_left
          (integral_mono_ae hint_lhs (hFf_sq.integrableOn.mul_const _) hinner)
          (inv_nonneg.mpr hCψ_pos.le)
    _ = ∫ ω in Eω', ‖bochnerFourier f ω‖ ^ 2 := by
        rw [integral_mul_const, mul_comm (∫ ω in Eω', ‖bochnerFourier f ω‖ ^ 2),
          inv_mul_cancel_left₀ hCψ_pos.ne']
    _ ≤ ∫ ω in Eω₀ᶜ, ‖bochnerFourier f ω‖ ^ 2 :=
        setIntegral_mono_ae_le hFf_sq (fun _ ↦ sq_nonneg _) hsub

/-- Integrability of the unscaled CWT energy density
`(|p.1| / p.1 ^ 2) * ‖bochnerFourier f p.2‖ ^ 2 * ‖bochnerFourier ψ (p.1 * p.2)‖ ^ 2`. -/
theorem integrable_unscaledCwtEnergy {f ψ : ℝ → ℂ}
    (hf : Integrable f volume) (hf₂ : MemLp f 2 volume)
    (hψ : Integrable ψ volume) (hadm : IsAdmissibleWavelet ψ) :
    Integrable (fun p : ℝ × ℝ ↦
      (|p.1| / p.1 ^ 2) * ‖bochnerFourier f p.2‖ ^ 2 * ‖bochnerFourier ψ (p.1 * p.2)‖ ^ 2)
      (volume.prod volume) := by
  refine ((integrable_cwtEnergyDensity hf hf₂ hψ hadm).const_mul (2 * Real.pi)⁻¹).congr
    (.of_forall fun p ↦ ?_)
  dsimp only; field_simp [(by positivity : (2 * Real.pi) ≠ 0)]

/-- Scale-tail $L^2(\mathbb{R})$ norm estimate for `cwtBoxReconstruct` independent of `(Eb, Eω)`. -/
theorem norm_cwtBoxReconstruct_scale_tail_le {f ψ : ℝ → ℂ}
    (hf : Integrable f volume) (hf₂ : MemLp f 2 volume)
    (hψ : Integrable ψ volume) (hadm : IsAdmissibleWavelet ψ)
    {Ea' Ea₀ Eb Eω : Set ℝ} (hEa'_cpt : IsCompact Ea') (hEa'_ne : ∀ a ∈ Ea', a ≠ 0)
    (hEb_cpt : IsCompact Eb) (hEω_cpt : IsCompact Eω) (hsub : volume (Ea' \ Ea₀ᶜ) = 0) :
    ‖cwtBoxReconstruct ψ f Ea' Eb Eω‖ ≤
      Real.sqrt ((waveletAdmissibilityConst ψ)⁻¹ *
        ∫ p in (Ea₀ ×ˢ univ)ᶜ,
          (|p.1| / p.1 ^ 2) * ‖bochnerFourier f p.2‖ ^ 2 * ‖bochnerFourier ψ (p.1 * p.2)‖ ^ 2) := by
  have hCψ_pos : 0 < waveletAdmissibilityConst ψ := hadm.pos_admissibilityConst
  have hG_int := integrable_unscaledCwtEnergy hf hf₂ hψ hadm
  refine (norm_cwtBoxReconstruct_le hf hψ hadm hEa'_cpt hEa'_ne hEb_cpt hEω_cpt).trans
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hCψ_pos.le)))
  let G : ℝ × ℝ → ℝ := fun p ↦
    (|p.1| / p.1 ^ 2) * ‖bochnerFourier f p.2‖ ^ 2 * ‖bochnerFourier ψ (p.1 * p.2)‖ ^ 2
  have hG_prod : Integrable G (volume.prod volume) := hG_int
  have h1 : (∫ ω in Eω, ‖bochnerFourier f ω‖ ^ 2 *
        ∫ a in Ea', ‖bochnerFourier ψ (a * ω)‖ ^ 2 * (|a| / a ^ 2)) ≤
      ∫ ω : ℝ, ∫ a in Ea', G (a, ω) := by
    have hpt : (fun ω : ℝ ↦ ‖bochnerFourier f ω‖ ^ 2 *
          ∫ a in Ea', ‖bochnerFourier ψ (a * ω)‖ ^ 2 * (|a| / a ^ 2)) =
        fun ω : ℝ ↦ ∫ a in Ea', G (a, ω) := by
      ext ω; rw [← integral_const_mul]
      exact setIntegral_congr_fun hEa'_cpt.measurableSet fun a _ ↦ by dsimp only [G]; ring
    have hint_r : Integrable (fun ω : ℝ ↦ ∫ a in Ea', G (a, ω)) volume := by
      have hG_res : Integrable G ((volume.restrict Ea').prod (volume.restrict univ)) := by
        rw [Measure.prod_restrict]; exact hG_prod.integrableOn
      rw [Measure.restrict_univ] at hG_res
      exact hG_res.integral_prod_right
    rw [hpt]
    exact setIntegral_le_integral hint_r (.of_forall fun _ ↦
      setIntegral_nonneg_of_ae (.of_forall fun _ ↦ by dsimp only [G]; positivity))
  have h2 : (∫ ω : ℝ, ∫ a in Ea', G (a, ω)) =
      ∫ p in Ea' ×ˢ univ, G p ∂(volume.prod volume) := by
    have hG_res : Integrable G ((volume.restrict Ea').prod (volume.restrict univ)) := by
      rw [Measure.prod_restrict]; exact hG_prod.integrableOn
    have hswap := integral_prod_symm G hG_res
    have hswap' : ∫ (x : ℝ) in Ea', ∫ (y : ℝ) in univ, G (x, y) =
        ∫ (y : ℝ), ∫ (x : ℝ) in Ea', G (x, y) := by
      have h' := hswap
      rw [integral_prod _ hG_res] at h'
      conv_rhs at h' => rw [Measure.restrict_univ]
      exact h'
    rw [← hswap', setIntegral_prod G hG_prod.integrableOn]
  have hsub_prod : (volume.prod volume)
      ((Ea' ×ˢ (univ : Set ℝ)) \ (Ea₀ ×ˢ (univ : Set ℝ))ᶜ) = 0 := by
    have heq : (Ea' ×ˢ (univ : Set ℝ)) \ (Ea₀ ×ˢ (univ : Set ℝ))ᶜ = (Ea' \ Ea₀ᶜ) ×ˢ univ := by
      ext ⟨a, ω⟩; simp
    rw [heq, Measure.prod_prod, hsub, zero_mul]
  rw [Measure.volume_eq_prod]
  exact h1.trans (h2.trans_le
    (setIntegral_mono_ae_le hG_prod (fun _ ↦ by dsimp only [G]; positivity) hsub_prod))

end MeasureTheory
