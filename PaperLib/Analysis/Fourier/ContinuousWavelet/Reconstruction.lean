/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Fourier.ContinuousWavelet.TailBounds

import PaperLib.Analysis.PDE.LogarithmicLaplacian.ConvolutionMultiplier

/-!
# Strong `L²` Convergence of Truncated Continuous Wavelet Reconstruction

This module establishes the explicit three-tail error bound
`MeasureTheory.norm_sub_cwtBoxReconstruct_le` for compact-box wavelet reconstruction against an
`L¹(ℝ) ∩ L²(ℝ)` signal and deduces the strong `L²(ℝ)` convergence theorem
`MeasureTheory.cwt_truncated_reconstruct_tendsto` as the scale cutoff shrinks to `0⁺`,
the upper scale and translation cutoffs tend to `+∞`, and the frequency window expands to
`(-∞, +∞)`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `MeasureTheory.norm_sub_cwtBoxReconstruct_le`:
  explicit `L²(ℝ)` error bound separating scale, frequency, and translation tails.
* `MeasureTheory.cwt_truncated_reconstruct_tendsto`:
  strong `L²(ℝ)` convergence of `cwtTruncatedReconstruct` as
  `A₁ → 0⁺`, `A₂ → +∞`, `B → +∞`, `Ω₁ → -∞`, `Ω₂ → +∞`.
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
    rintro ⟨a, b⟩ hab h0
    rw [mem_prod, cwtScaleShell_def, mem_ofPred_eq] at hab
    rw [h0, abs_zero] at hab
    linarith [hab.1.1]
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
    have hmem : (a, b) ∈ K_ab := by
      rw [mem_prod, cwtScaleShell_def, mem_ofPred_eq]
      exact ⟨⟨ha_lo, ha_hi⟩, hb⟩
    simpa [g', ha_ne] using (hC (a, b) hmem).trans (le_max_left C 0)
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

private lemma tendsto_setIntegral_compl_Icc {g : ℝ → ℝ} (hg : Integrable g volume) :
    Tendsto (fun n : ℕ ↦ ∫ x in (Set.Icc (-(n : ℝ)) (n : ℝ))ᶜ, g x) atTop (nhds 0) := by
  let S : ℕ → Set ℝ := fun n ↦ Set.Icc (-(n : ℝ)) (n : ℝ)
  have hmono : Monotone S := by
    intro m n hmn x hx; simp only [S, mem_Icc] at hx ⊢
    have hle : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
    exact ⟨by linarith, by linarith⟩
  have hunion : ⋃ n : ℕ, S n = univ := by
    ext x; simp only [mem_iUnion, S, mem_Icc, mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_ge |x|
    exact ⟨n, by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
  have htend : Tendsto (fun n : ℕ ↦ ∫ x in S n, g x) atTop (nhds (∫ x, g x)) := by
    have ht := tendsto_setIntegral_of_monotone (fun _ ↦ measurableSet_Icc) hmono
      (by rw [hunion]; exact hg.integrableOn)
    rw [hunion, setIntegral_univ] at ht
    exact ht
  have hsub : (fun n : ℕ ↦ ∫ x in (S n)ᶜ, g x) =
      fun n : ℕ ↦ (∫ x, g x) - ∫ x in S n, g x :=
    funext fun n ↦ setIntegral_compl measurableSet_Icc hg
  change Tendsto (fun n : ℕ ↦ ∫ x in (S n)ᶜ, g x) atTop (nhds 0)
  rw [hsub, ← sub_self (∫ x, g x)]
  exact tendsto_const_nhds.sub htend

private lemma tendsto_setIntegral_compl_cwtScaleShell {g : ℝ × ℝ → ℝ}
    (hg : Integrable g (volume.prod volume)) :
    Tendsto (fun n : ℕ ↦
      ∫ p in (cwtScaleShell (((n : ℝ) + 1)⁻¹) ((n : ℝ) + 1) ×ˢ univ)ᶜ,
        g p ∂(volume.prod volume)) atTop (nhds 0) := by
  let S : ℕ → Set (ℝ × ℝ) := fun n ↦ cwtScaleShell (((n : ℝ) + 1)⁻¹) ((n : ℝ) + 1) ×ˢ univ
  have hS_meas : ∀ n : ℕ, MeasurableSet (S n) := fun n ↦
    (isCompact_cwtScaleShell _ _).measurableSet.prod MeasurableSet.univ
  have hmono : Monotone S := by
    intro m n hmn ⟨a, ω⟩ ha
    rw [mem_prod, cwtScaleShell_def, mem_ofPred_eq] at ha ⊢
    have hm1 : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hmn
    have hinv : ((n : ℝ) + 1)⁻¹ ≤ ((m : ℝ) + 1)⁻¹ :=
      inv_anti₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1) hm1
    exact ⟨⟨hinv.trans ha.1.1, ha.1.2.trans hm1⟩, trivial⟩
  have hunion : ⋃ n : ℕ, S n = {p : ℝ × ℝ | p.1 ≠ 0} := by
    ext ⟨a, ω⟩
    simp only [S, mem_iUnion, mem_prod, cwtScaleShell_def, mem_ofPred_eq, mem_univ, and_true]
    constructor
    · rintro ⟨n, h1, _⟩ h0
      rw [h0, abs_zero] at h1
      have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
      linarith
    · intro ha
      have ha_pos : 0 < |a| := abs_pos.mpr ha
      obtain ⟨n, hn⟩ := exists_nat_ge (max |a| |a|⁻¹)
      have hn1 : max |a| |a|⁻¹ ≤ (n : ℝ) + 1 := hn.trans (by linarith)
      refine ⟨n, ?_, (le_max_left _ _).trans hn1⟩
      have hinv : |a|⁻¹ ≤ (n : ℝ) + 1 := (le_max_right _ _).trans hn1
      calc ((n : ℝ) + 1)⁻¹ ≤ (|a|⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr ha_pos) hinv
        _ = |a| := inv_inv |a|
  have hcompl_null : (volume.prod volume) ({p : ℝ × ℝ | p.1 ≠ 0}ᶜ) = 0 := by
    have heq : ({p : ℝ × ℝ | p.1 ≠ 0}ᶜ : Set (ℝ × ℝ)) = ({0} : Set ℝ) ×ˢ univ := by
      ext ⟨a, ω⟩; simp
    rw [heq, Measure.prod_prod, measure_singleton, zero_mul]
  have hae : ({p : ℝ × ℝ | p.1 ≠ 0} : Set (ℝ × ℝ)) =ᵐ[volume.prod volume] univ :=
    ae_eq_univ.mpr hcompl_null
  have hint_union : ∫ p in ⋃ n : ℕ, S n, g p ∂(volume.prod volume) =
      ∫ p : ℝ × ℝ, g p ∂(volume.prod volume) := by
    rw [hunion, setIntegral_congr_set hae, setIntegral_univ]
  have htend : Tendsto (fun n : ℕ ↦ ∫ p in S n, g p ∂(volume.prod volume)) atTop
      (nhds (∫ p : ℝ × ℝ, g p ∂(volume.prod volume))) := by
    have ht := tendsto_setIntegral_of_monotone hS_meas hmono
      (by rw [hunion]; exact hg.integrableOn)
    rwa [hint_union] at ht
  have hsub : (fun n : ℕ ↦ ∫ p in (S n)ᶜ, g p ∂(volume.prod volume)) =
      fun n : ℕ ↦ (∫ p : ℝ × ℝ, g p ∂(volume.prod volume)) -
        ∫ p in S n, g p ∂(volume.prod volume) :=
    funext fun n ↦ setIntegral_compl (hS_meas n) hg
  change Tendsto (fun n : ℕ ↦ ∫ p in (S n)ᶜ, g p ∂(volume.prod volume)) atTop (nhds 0)
  rw [hsub, ← sub_self (∫ p : ℝ × ℝ, g p ∂(volume.prod volume))]
  exact tendsto_const_nhds.sub htend

private lemma integral_norm_sq_bochnerFourierInv_cwtTruncSpecKernel {f ψ : ℝ → ℂ}
    (hf : Integrable f volume) (hψ : Integrable ψ volume)
    {Eω : Set ℝ} (hEω_cpt : IsCompact Eω) (a : ℝ) :
    ∫ b : ℝ, ‖bochnerFourierInv (cwtTruncSpecKernel ψ f Eω a) b‖ ^ 2 =
      (2 * Real.pi) *
        ∫ ω in Eω, ‖bochnerFourier f ω‖ ^ 2 * ‖bochnerFourier ψ (a * ω)‖ ^ 2 := by
  obtain ⟨hK1, hK2⟩ := cwtTruncSpecKernel_integrable_and_memLp hf hψ
    hEω_cpt.measurableSet hEω_cpt.measure_lt_top a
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

private lemma continuousOn_compl_norm_sq_cwtTruncSpecKernel {f ψ : ℝ → ℂ}
    (hf : Integrable f volume) (hψ : Integrable ψ volume)
    {Ea₀ Eb Eω₀ : Set ℝ} (hEa₀_ne : ∀ a ∈ Ea₀, a ≠ 0)
    (hEb_cpt : IsCompact Eb) (hEω₀_cpt : IsCompact Eω₀) :
    ContinuousOn (fun a : ℝ ↦
      ∫ b in Ebᶜ, ‖bochnerFourierInv (cwtTruncSpecKernel ψ f Eω₀ a) b‖ ^ 2) Ea₀ := by
  have htot_cont : ContinuousOn (fun a : ℝ ↦
      ∫ b : ℝ, ‖bochnerFourierInv (cwtTruncSpecKernel ψ f Eω₀ a) b‖ ^ 2) Ea₀ := by
    have hjoint : ContinuousOn (fun p : ℝ × ℝ ↦
        (2 * Real.pi) * (‖bochnerFourier f p.2‖ ^ 2 * ‖bochnerFourier ψ (p.1 * p.2)‖ ^ 2))
        {p : ℝ × ℝ | p.1 ≠ 0} :=
      (continuous_const.mul
        (((continuous_bochnerFourier hf).norm.comp continuous_snd).pow 2 |>.mul
          (((continuous_bochnerFourier hψ).norm.comp
            (continuous_fst.mul continuous_snd)).pow 2))).continuousOn
    have h1 := continuousOn_real_integral_b_of_joint
      (g := fun a ω ↦
        (2 * Real.pi) * (‖bochnerFourier f ω‖ ^ 2 * ‖bochnerFourier ψ (a * ω)‖ ^ 2))
      hjoint hEa₀_ne hEω₀_cpt
    refine h1.congr fun a _ ↦ ?_
    dsimp only
    rw [integral_norm_sq_bochnerFourierInv_cwtTruncSpecKernel hf hψ hEω₀_cpt a,
      integral_const_mul]
  have hin_cont : ContinuousOn (fun a : ℝ ↦
      ∫ b in Eb, ‖bochnerFourierInv (cwtTruncSpecKernel ψ f Eω₀ a) b‖ ^ 2) Ea₀ :=
    continuousOn_real_integral_b_of_joint
      (g := fun a b ↦ ‖bochnerFourierInv (cwtTruncSpecKernel ψ f Eω₀ a) b‖ ^ 2)
      ((continuousOn_bochnerFourierInv_cwtTruncSpecKernel hf hψ hEω₀_cpt).norm.pow 2)
      hEa₀_ne hEb_cpt
  refine (htot_cont.sub hin_cont).congr fun a _ ↦ ?_
  obtain ⟨hK1, hK2⟩ := cwtTruncSpecKernel_integrable_and_memLp hf hψ
    hEω₀_cpt.measurableSet hEω₀_cpt.measure_lt_top a
  have hinv := hK1.memLp_bochnerFourierInv_two hK2
  dsimp only [Pi.sub_apply]
  exact setIntegral_compl hEb_cpt.measurableSet
    ((memLp_two_iff_integrable_sq_norm hinv.aestronglyMeasurable).mp hinv)

private lemma integral_b_conj_bochnerFourierInv_cwtTruncSpecKernel_mul_cwt {f ψ : ℝ → ℂ}
    (hf : Integrable f volume) (hψ : Integrable ψ volume) (hadm : IsAdmissibleWavelet ψ)
    {φ : 𝓢(ℝ, ℂ)} {Eω₀ : Set ℝ} (hEω₀_cpt : IsCompact Eω₀) {a : ℝ} (ha_ne : a ≠ 0) :
    ((Real.sqrt |a| * (a ^ 2)⁻¹ : ℝ) : ℂ) *
      ∫ b : ℝ, starRingEnd ℂ (bochnerFourierInv (cwtTruncSpecKernel ψ f Eω₀ a) b) *
        cwt ψ φ a b =
      ∫ ω in Eω₀,
        ((2 * Real.pi * (|a| / a ^ 2) : ℝ) : ℂ) *
          (bochnerFourier (φ : ℝ → ℂ) ω * starRingEnd ℂ (bochnerFourier f ω)) *
          ((‖bochnerFourier ψ (a * ω)‖ ^ 2 : ℝ) : ℂ) := by
  have hφ_int : Integrable (φ : ℝ → ℂ) volume := φ.integrable
  have hφ_mem : MemLp (φ : ℝ → ℂ) 2 volume := φ.memLp 2 volume
  obtain ⟨hK1, hK2⟩ := cwtTruncSpecKernel_integrable_and_memLp hf hψ
    hEω₀_cpt.measurableSet hEω₀_cpt.measure_lt_top a
  obtain ⟨hFφ1, hFφ2⟩ :=
    cwtFreqKernel_integrable_and_memLp hφ_int hφ_mem hψ hadm.memLp_two ha_ne
  have hparseval := integral_bochnerFourierInv_mul_conj hFφ1 hFφ2 hK1 hK2
  have h1 : (∫ b : ℝ, starRingEnd ℂ (bochnerFourierInv (cwtTruncSpecKernel ψ f Eω₀ a) b) *
        cwt ψ φ a b) =
      ∫ b : ℝ, bochnerFourierInv (cwtFreqKernel ψ φ a) b *
        starRingEnd ℂ (bochnerFourierInv (cwtTruncSpecKernel ψ f Eω₀ a) b) :=
    integral_congr_ae (.of_forall fun b ↦ by
      dsimp only
      rw [bochnerFourierInv_cwtFreqKernel_eq hφ_int hφ_mem hψ hadm.memLp_two ha_ne b, mul_comm])
  rw [h1, hparseval, ← integral_const_mul]
  have hpt : (fun ω : ℝ ↦ ((Real.sqrt |a| * (a ^ 2)⁻¹ : ℝ) : ℂ) *
        (cwtFreqKernel ψ φ a ω * starRingEnd ℂ (cwtTruncSpecKernel ψ f Eω₀ a ω))) =
      Eω₀.indicator (fun ω : ℝ ↦
        ((2 * Real.pi * (|a| / a ^ 2) : ℝ) : ℂ) *
          (bochnerFourier (φ : ℝ → ℂ) ω * starRingEnd ℂ (bochnerFourier f ω)) *
          ((‖bochnerFourier ψ (a * ω)‖ ^ 2 : ℝ) : ℂ)) := by
    ext ω; rw [cwtFreqKernel_def, cwtTruncSpecKernel_def]
    by_cases hω : ω ∈ Eω₀
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω]
      simp only [map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
      have hpi : (((2 * Real.pi) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
          (((2 * Real.pi) ^ (1 / 2 : ℝ) : ℝ) : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Real.rpow_add (by positivity)]; norm_num
      have hsr : ((Real.sqrt |a| : ℝ) : ℂ) * ((Real.sqrt |a| : ℝ) : ℂ) = ((|a| : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (abs_nonneg a)]
      have hnorm : bochnerFourier ψ (a * ω) * starRingEnd ℂ (bochnerFourier ψ (a * ω)) =
          ((‖bochnerFourier ψ (a * ω)‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      calc (((Real.sqrt |a| * (a ^ 2)⁻¹ : ℝ) : ℂ)) *
            (((((2 * Real.pi) ^ (1 / 2 : ℝ) * Real.sqrt |a| : ℝ) : ℂ) *
                bochnerFourier (φ : ℝ → ℂ) ω * starRingEnd ℂ (bochnerFourier ψ (a * ω))) *
              ((((2 * Real.pi) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * starRingEnd ℂ (bochnerFourier f ω) *
                bochnerFourier ψ (a * ω)))
          = ((((2 * Real.pi) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
              (((2 * Real.pi) ^ (1 / 2 : ℝ) : ℝ) : ℂ)) *
            (((Real.sqrt |a| : ℝ) : ℂ) * ((Real.sqrt |a| : ℝ) : ℂ)) * ((a ^ 2 : ℝ) : ℂ)⁻¹ *
            (bochnerFourier (φ : ℝ → ℂ) ω * starRingEnd ℂ (bochnerFourier f ω)) *
            (bochnerFourier ψ (a * ω) * starRingEnd ℂ (bochnerFourier ψ (a * ω))) := by
              push_cast; ring
        _ = ((2 * Real.pi : ℝ) : ℂ) * ((|a| : ℝ) : ℂ) * ((a ^ 2 : ℝ) : ℂ)⁻¹ *
              (bochnerFourier (φ : ℝ → ℂ) ω * starRingEnd ℂ (bochnerFourier f ω)) *
              ((‖bochnerFourier ψ (a * ω)‖ ^ 2 : ℝ) : ℂ) := by rw [hpi, hsr, hnorm]
        _ = _ := by push_cast; ring
    · simp [hω]
  rw [hpt, integral_indicator hEω₀_cpt.measurableSet]

private lemma tendsto_trans_tail_integral {f ψ : ℝ → ℂ}
    (hf : Integrable f volume) (hψ : Integrable ψ volume)
    {Ea₀ Eω₀ : Set ℝ} (hEa₀_cpt : IsCompact Ea₀) (hEa₀_ne : ∀ a ∈ Ea₀, a ≠ 0)
    (hEω₀_cpt : IsCompact Eω₀) :
    Tendsto (fun B : ℕ ↦
      ∫ a in Ea₀, (|a| * (a ^ 2)⁻¹ * ∫ t : ℝ, ‖ψ t‖) *
        Real.sqrt (∫ b in (Set.Icc (-(B : ℝ)) (B : ℝ))ᶜ,
          ‖bochnerFourierInv (cwtTruncSpecKernel ψ f Eω₀ a) b‖ ^ 2)) atTop (nhds 0) := by
  let g : ℝ → ℝ → ℝ := fun a b ↦ ‖bochnerFourierInv (cwtTruncSpecKernel ψ f Eω₀ a) b‖ ^ 2
  have hg_int : ∀ a : ℝ, Integrable (g a) volume := fun a ↦ by
    obtain ⟨hK1, hK2⟩ := cwtTruncSpecKernel_integrable_and_memLp hf hψ
      hEω₀_cpt.measurableSet hEω₀_cpt.measure_lt_top a
    have hinv := hK1.memLp_bochnerFourierInv_two hK2
    exact (memLp_two_iff_integrable_sq_norm hinv.aestronglyMeasurable).mp hinv
  have htot_cont : ContinuousOn (fun a : ℝ ↦ ∫ b : ℝ, g a b) Ea₀ := by
    have hjoint : ContinuousOn (fun p : ℝ × ℝ ↦
        (2 * Real.pi) * (‖bochnerFourier f p.2‖ ^ 2 * ‖bochnerFourier ψ (p.1 * p.2)‖ ^ 2))
        {p : ℝ × ℝ | p.1 ≠ 0} :=
      (continuous_const.mul
        (((continuous_bochnerFourier hf).norm.comp continuous_snd).pow 2 |>.mul
          (((continuous_bochnerFourier hψ).norm.comp
            (continuous_fst.mul continuous_snd)).pow 2))).continuousOn
    have h1 := continuousOn_real_integral_b_of_joint
      (g := fun a ω ↦
        (2 * Real.pi) * (‖bochnerFourier f ω‖ ^ 2 * ‖bochnerFourier ψ (a * ω)‖ ^ 2))
      hjoint hEa₀_ne hEω₀_cpt
    refine h1.congr fun a _ ↦ ?_
    dsimp only [g]
    rw [integral_norm_sq_bochnerFourierInv_cwtTruncSpecKernel hf hψ hEω₀_cpt a,
      integral_const_mul]
  have hcoeff_cont : ContinuousOn (fun a : ℝ ↦ |a| * (a ^ 2)⁻¹ * ∫ t : ℝ, ‖ψ t‖) Ea₀ :=
    ((continuous_abs.continuousOn.div ((continuous_pow 2).continuousOn)
      fun a ha ↦ pow_ne_zero 2 (hEa₀_ne a ha)).congr
      fun _ _ ↦ div_eq_mul_inv _ _).mul continuousOn_const
  have hbound_int : IntegrableOn
      (fun a : ℝ ↦ (|a| * (a ^ 2)⁻¹ * ∫ t : ℝ, ‖ψ t‖) * Real.sqrt (∫ b : ℝ, g a b))
      Ea₀ volume :=
    (hcoeff_cont.mul (Real.continuous_sqrt.comp_continuousOn htot_cont)).integrableOn_compact
      hEa₀_cpt
  rw [← integral_zero ℝ ℝ]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun a : ℝ ↦ (|a| * (a ^ 2)⁻¹ * ∫ t : ℝ, ‖ψ t‖) * Real.sqrt (∫ b : ℝ, g a b))
    (.of_forall fun B ↦ ?_) ?_ hbound_int ?_
  · have hcompl_cont : ContinuousOn
        (fun a : ℝ ↦ ∫ b in (Set.Icc (-(B : ℝ)) (B : ℝ))ᶜ, g a b) Ea₀ :=
      continuousOn_compl_norm_sq_cwtTruncSpecKernel hf hψ hEa₀_ne isCompact_Icc hEω₀_cpt
    exact (hcoeff_cont.mul
      (Real.continuous_sqrt.comp_continuousOn hcompl_cont)).aestronglyMeasurable
      hEa₀_cpt.measurableSet
  · refine .of_forall fun B ↦ ?_
    filter_upwards [ae_restrict_mem hEa₀_cpt.measurableSet] with a _
    have hle_int : ∫ b in (Set.Icc (-(B : ℝ)) (B : ℝ))ᶜ, g a b ≤ ∫ b : ℝ, g a b :=
      setIntegral_le_integral (hg_int a) (.of_forall fun _ ↦ sq_nonneg _)
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _))]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle_int) (by positivity)
  · filter_upwards [ae_restrict_mem hEa₀_cpt.measurableSet] with a _
    have hlim : Tendsto (fun B : ℕ ↦
        (|a| * (a ^ 2)⁻¹ * ∫ t : ℝ, ‖ψ t‖) *
          Real.sqrt (∫ b in (Set.Icc (-(B : ℝ)) (B : ℝ))ᶜ, g a b)) atTop
        (nhds ((|a| * (a ^ 2)⁻¹ * ∫ t : ℝ, ‖ψ t‖) * Real.sqrt 0)) :=
      tendsto_const_nhds.mul
        (Real.continuous_sqrt.continuousAt.tendsto.comp (tendsto_setIntegral_compl_Icc (hg_int a)))
    simpa only [Real.sqrt_zero, mul_zero] using hlim

/-- Explicit three-tail `L²(ℝ)` error bound for `cwtBoxReconstruct` against `hf₂.toLp f` over a
compact scale region `Ea₀` away from `0`, a compact translation window `Eb₀`, and a compact
frequency band `Eω₀`. -/
theorem norm_sub_cwtBoxReconstruct_le {f ψ : ℝ → ℂ}
    (hf : Integrable f volume) (hf₂ : MemLp f 2 volume)
    (hψ : Integrable ψ volume) (hadm : IsAdmissibleWavelet ψ)
    {Ea₀ Eb₀ Eω₀ : Set ℝ} (hEa₀_cpt : IsCompact Ea₀) (hEa₀_ne : ∀ a ∈ Ea₀, a ≠ 0)
    (hEb₀_cpt : IsCompact Eb₀) (hEω₀_cpt : IsCompact Eω₀) :
    ‖hf₂.toLp f - cwtBoxReconstruct ψ f Ea₀ Eb₀ Eω₀‖ ≤
      Real.sqrt ((waveletAdmissibilityConst ψ)⁻¹ *
        ∫ p in (Ea₀ ×ˢ univ)ᶜ, (|p.1| / p.1 ^ 2) *
          ‖bochnerFourier f p.2‖ ^ 2 * ‖bochnerFourier ψ (p.1 * p.2)‖ ^ 2 ∂(volume.prod volume)) +
      Real.sqrt (∫ ω in Eω₀ᶜ, ‖bochnerFourier f ω‖ ^ 2) +
      (2 * Real.pi * waveletAdmissibilityConst ψ)⁻¹ *
        ∫ a in Ea₀, (|a| * (a ^ 2)⁻¹ * ∫ t : ℝ, ‖ψ t‖) *
          Real.sqrt (∫ b in Eb₀ᶜ,
            ‖bochnerFourierInv (cwtTruncSpecKernel ψ f Eω₀ a) b‖ ^ 2) := by
  have hCψ_pos : 0 < waveletAdmissibilityConst ψ := hadm.pos_admissibilityConst
  have h2piC_pos : 0 < 2 * Real.pi * waveletAdmissibilityConst ψ := by positivity
  let tailScale : ℝ := Real.sqrt ((waveletAdmissibilityConst ψ)⁻¹ *
    ∫ p in (Ea₀ ×ˢ univ)ᶜ, (|p.1| / p.1 ^ 2) *
      ‖bochnerFourier f p.2‖ ^ 2 * ‖bochnerFourier ψ (p.1 * p.2)‖ ^ 2 ∂(volume.prod volume))
  let tailFreq : ℝ := Real.sqrt (∫ ω in Eω₀ᶜ, ‖bochnerFourier f ω‖ ^ 2)
  let tailTrans : ℝ := (2 * Real.pi * waveletAdmissibilityConst ψ)⁻¹ *
    ∫ a in Ea₀, (|a| * (a ^ 2)⁻¹ * ∫ t : ℝ, ‖ψ t‖) *
      Real.sqrt (∫ b in Eb₀ᶜ, ‖bochnerFourierInv (cwtTruncSpecKernel ψ f Eω₀ a) b‖ ^ 2)
  have htailTrans_nn : 0 ≤ tailTrans :=
    mul_nonneg (inv_nonneg.mpr h2piC_pos.le)
      (setIntegral_nonneg_of_ae (.of_forall fun _ ↦
        mul_nonneg (by positivity) (Real.sqrt_nonneg _)))
  refine norm_le_of_forall_schwartz_inner_le _
    (add_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) htailTrans_nn) fun φ ↦ ?_
  have hφ_int : Integrable (φ : ℝ → ℂ) volume := φ.integrable
  have hφ_mem : MemLp (φ : ℝ → ℂ) 2 volume := φ.memLp 2 volume
  have hf_inner : ⟪hf₂.toLp f, φ.toLp 2 volume⟫_ℂ =
      (((2 * Real.pi * waveletAdmissibilityConst ψ)⁻¹ : ℝ) : ℂ) *
        ∫ a : ℝ, (∫ b : ℝ, cwt ψ φ a b * starRingEnd ℂ (cwt ψ f a b)) / (a ^ 2 : ℂ) := by
    have hmoy := cwt_moyal_orthogonality hφ_int hφ_mem hf hf₂ hψ hadm
    have hL : ∫ t : ℝ, (φ : ℝ → ℂ) t * starRingEnd ℂ (f t) =
        ⟪hf₂.toLp f, φ.toLp 2 volume⟫_ℂ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hf₂.coeFn_toLp, φ.coeFn_toLp 2 volume] with t ht1 ht2
      rw [ht1, ht2, RCLike.inner_apply]
    rw [hL] at hmoy
    calc ⟪hf₂.toLp f, φ.toLp 2 volume⟫_ℂ
        = (((2 * Real.pi * waveletAdmissibilityConst ψ)⁻¹ : ℝ) : ℂ) *
            (((2 * Real.pi * waveletAdmissibilityConst ψ : ℝ) : ℂ) *
              ⟪hf₂.toLp f, φ.toLp 2 volume⟫_ℂ) := by
          rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ h2piC_pos.ne',
            Complex.ofReal_one, one_mul]
      _ = _ := by rw [hmoy]
  let Φ : ℝ × ℝ → ℂ := fun p ↦
    ((2 * Real.pi * (|p.1| / p.1 ^ 2) : ℝ) : ℂ) *
      (bochnerFourier (φ : ℝ → ℂ) p.2 * starRingEnd ℂ (bochnerFourier f p.2)) *
      ((‖bochnerFourier ψ (p.1 * p.2)‖ ^ 2 : ℝ) : ℂ)
  have hFf_c := continuous_bochnerFourier hf
  have hFφ_c := continuous_bochnerFourier hφ_int
  have hFψ_c := continuous_bochnerFourier hψ
  have hΦ_meas : AEStronglyMeasurable Φ (volume.prod volume) :=
    (((Complex.continuous_ofReal.measurable.comp
      (measurable_const.mul (measurable_fst.norm.div (measurable_fst.pow_const 2)))).mul
      (((hFφ_c.comp continuous_snd).mul
        (Complex.continuous_conj.comp (hFf_c.comp continuous_snd))).measurable)).mul
      (Complex.continuous_ofReal.measurable.comp
        ((hFψ_c.norm.comp
          (continuous_fst.mul continuous_snd)).pow 2).measurable)).aestronglyMeasurable
  have hΦ_int : Integrable Φ (volume.prod volume) := by
    have hdom_prod : Integrable (fun p : ℝ × ℝ ↦
        (2 * Real.pi * (|p.1| / p.1 ^ 2)) *
          (‖bochnerFourier (φ : ℝ → ℂ) p.2‖ * ‖bochnerFourier f p.2‖) *
          ‖bochnerFourier ψ (p.1 * p.2)‖ ^ 2) (volume.prod volume) := by
      have h1 := (integrable_cwtEnergyDensity hφ_int hφ_mem hψ hadm).add
        (integrable_cwtEnergyDensity hf hf₂ hψ hadm)
      have hm : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
          (2 * Real.pi * (|p.1| / p.1 ^ 2)) *
            (‖bochnerFourier (φ : ℝ → ℂ) p.2‖ * ‖bochnerFourier f p.2‖) *
            ‖bochnerFourier ψ (p.1 * p.2)‖ ^ 2) (volume.prod volume) :=
        (((measurable_const.mul (measurable_fst.norm.div (measurable_fst.pow_const 2))).mul
          (((hFφ_c.norm.comp continuous_snd).mul
            (hFf_c.norm.comp continuous_snd)).measurable)).mul
          (((hFψ_c.norm.comp
            (continuous_fst.mul continuous_snd)).pow 2).measurable)).aestronglyMeasurable
      refine h1.mono' hm (.of_forall fun p ↦ ?_)
      rw [Pi.add_apply, Real.norm_of_nonneg (by positivity)]
      nlinarith [sq_nonneg (‖bochnerFourier (φ : ℝ → ℂ) p.2‖ - ‖bochnerFourier f p.2‖),
        show 0 ≤ (2 * Real.pi * (|p.1| / p.1 ^ 2)) * ‖bochnerFourier ψ (p.1 * p.2)‖ ^ 2 by
          positivity]
    refine hdom_prod.mono' hΦ_meas (.of_forall fun p ↦ ?_)
    dsimp only [Φ]
    simp only [norm_mul, Complex.norm_real, RCLike.norm_conj,
      Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi * (|p.1| / p.1 ^ 2)),
      Real.norm_of_nonneg (sq_nonneg _)]
    exact le_rfl
  let I_a : ℝ → ℂ := fun a ↦ (∫ b : ℝ, cwt ψ φ a b * starRingEnd ℂ (cwt ψ f a b)) / (a ^ 2 : ℂ)
  have hI_ae : I_a =ᵐ[volume] fun a : ℝ ↦ ∫ ω : ℝ, Φ (a, ω) := by
    filter_upwards [ae_ne_zero_real] with a ha
    dsimp only [I_a]
    rw [integral_b_cwt_mul_conj hφ_int hφ_mem hf hf₂ hψ hadm.memLp_two ha, ← integral_div]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only [Φ]; push_cast; ring
  have hI_int : Integrable I_a volume := hΦ_int.integral_prod_left.congr hI_ae.symm
  have hI_split : ∫ a : ℝ, I_a a = (∫ a in Ea₀ᶜ, I_a a) + (∫ a in Ea₀, I_a a) := by
    rw [← integral_add_compl₀ hEa₀_cpt.measurableSet.nullMeasurableSet hI_int, add_comm]
  let T₁ : ℂ := (((2 * Real.pi * waveletAdmissibilityConst ψ)⁻¹ : ℝ) : ℂ) * ∫ a in Ea₀ᶜ, I_a a
  let T₂ : ℂ := (((2 * Real.pi * waveletAdmissibilityConst ψ)⁻¹ : ℝ) : ℂ) *
    ∫ a in Ea₀, ∫ ω in Eω₀ᶜ, Φ (a, ω)
  let T₃ : ℂ := (((2 * Real.pi * waveletAdmissibilityConst ψ)⁻¹ : ℝ) : ℂ) *
    ∫ a in Ea₀, ((Real.sqrt |a| * (a ^ 2)⁻¹ : ℝ) : ℂ) *
      ∫ b in Eb₀ᶜ, starRingEnd ℂ (bochnerFourierInv (cwtTruncSpecKernel ψ f Eω₀ a) b) *
        cwt ψ φ a b
  have hI_Ea₀ : ∫ a in Ea₀, I_a a =
      (∫ a in Ea₀, ∫ ω in Eω₀ᶜ, Φ (a, ω)) +
        (∫ a in Ea₀, ((Real.sqrt |a| * (a ^ 2)⁻¹ : ℝ) : ℂ) *
          ∫ b : ℝ, starRingEnd ℂ (bochnerFourierInv (cwtTruncSpecKernel ψ f Eω₀ a) b) *
            cwt ψ φ a b) := by
    have hΦ_a_int : ∀ a ∈ Ea₀, Integrable (fun ω : ℝ ↦ Φ (a, ω)) volume := by
      intro a _
      have h1 : Integrable (fun ω : ℝ ↦
          bochnerFourier (φ : ℝ → ℂ) ω * starRingEnd ℂ (bochnerFourier f ω)) volume :=
        (hφ_int.memLp_bochnerFourier_two hφ_mem).integrable_mul
          (hf.memLp_bochnerFourier_two hf₂).star
      set Mψ : ℝ := ((2 * Real.pi) ^ (-(1 : ℝ) / 2)) * ∫ t : ℝ, ‖ψ t‖
      have hm : AEStronglyMeasurable (fun ω : ℝ ↦ Φ (a, ω)) volume := by
        dsimp only [Φ]
        exact (((continuous_const.mul (hFφ_c.mul (Complex.continuous_conj.comp hFf_c))).mul
          (Complex.continuous_ofReal.comp
            ((hFψ_c.norm.comp (continuous_const.mul continuous_id)).pow 2)))).aestronglyMeasurable
      have hdom_a : Integrable (fun ω : ℝ ↦
          (((2 * Real.pi * (|a| / a ^ 2) * Mψ ^ 2 : ℝ) : ℂ) *
            (bochnerFourier (φ : ℝ → ℂ) ω * starRingEnd ℂ (bochnerFourier f ω)))) volume :=
        h1.const_mul _
      have hnorm_bound : ∀ ω : ℝ, ‖Φ (a, ω)‖ ≤
          ‖(((2 * Real.pi * (|a| / a ^ 2) * Mψ ^ 2 : ℝ) : ℂ) *
            (bochnerFourier (φ : ℝ → ℂ) ω * starRingEnd ℂ (bochnerFourier f ω)))‖ := fun ω ↦ by
        dsimp only [Φ]
        simp only [norm_mul, Complex.norm_real, RCLike.norm_conj,
          Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi * (|a| / a ^ 2)),
          Real.norm_of_nonneg (sq_nonneg _),
          Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi * (|a| / a ^ 2) * Mψ ^ 2)]
        have hbd := norm_bochnerFourier_real_le ψ (a * ω)
        have hbd2 : ‖bochnerFourier ψ (a * ω)‖ ^ 2 ≤ Mψ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hbd 2
        calc 2 * Real.pi * (|a| / a ^ 2) *
              (‖bochnerFourier (φ : ℝ → ℂ) ω‖ * ‖bochnerFourier f ω‖) *
              ‖bochnerFourier ψ (a * ω)‖ ^ 2
            ≤ 2 * Real.pi * (|a| / a ^ 2) *
                (‖bochnerFourier (φ : ℝ → ℂ) ω‖ * ‖bochnerFourier f ω‖) * Mψ ^ 2 := by gcongr
          _ = 2 * Real.pi * (|a| / a ^ 2) * Mψ ^ 2 *
                (‖bochnerFourier (φ : ℝ → ℂ) ω‖ * ‖bochnerFourier f ω‖) := by ring
      exact hdom_a.norm.mono' hm (.of_forall hnorm_bound)
    have hL_pt : ∀ a ∈ Ea₀, I_a a = ∫ ω : ℝ, Φ (a, ω) := fun a ha ↦ by
      have ha_ne := hEa₀_ne a ha
      dsimp only [I_a]
      rw [integral_b_cwt_mul_conj hφ_int hφ_mem hf hf₂ hψ hadm.memLp_two ha_ne, ← integral_div]
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      dsimp only [Φ]; push_cast; ring
    have hEω₀_pt : ∀ a ∈ Ea₀,
        ((Real.sqrt |a| * (a ^ 2)⁻¹ : ℝ) : ℂ) *
          ∫ b : ℝ, starRingEnd ℂ (bochnerFourierInv (cwtTruncSpecKernel ψ f Eω₀ a) b) *
            cwt ψ φ a b =
          ∫ ω in Eω₀, Φ (a, ω) := fun a ha ↦
      integral_b_conj_bochnerFourierInv_cwtTruncSpecKernel_mul_cwt hf hψ hadm hEω₀_cpt
        (hEa₀_ne a ha)
    have hsplit_pt : ∀ a ∈ Ea₀, I_a a = (∫ ω in Eω₀ᶜ, Φ (a, ω)) +
        ((Real.sqrt |a| * (a ^ 2)⁻¹ : ℝ) : ℂ) *
          ∫ b : ℝ, starRingEnd ℂ (bochnerFourierInv (cwtTruncSpecKernel ψ f Eω₀ a) b) *
            cwt ψ φ a b := by
      intro a ha
      rw [hL_pt a ha, hEω₀_pt a ha, add_comm,
        integral_add_compl₀ hEω₀_cpt.measurableSet.nullMeasurableSet (hΦ_a_int a ha)]
    have hint1 : IntegrableOn (fun a : ℝ ↦ ∫ ω in Eω₀ᶜ, Φ (a, ω)) Ea₀ volume := by
      have hres : Integrable Φ ((volume.restrict Ea₀).prod (volume.restrict Eω₀ᶜ)) := by
        rw [Measure.prod_restrict]; exact hΦ_int.integrableOn
      exact hres.integral_prod_left
    have hint2 : IntegrableOn (fun a : ℝ ↦ ((Real.sqrt |a| * (a ^ 2)⁻¹ : ℝ) : ℂ) *
        ∫ b : ℝ, starRingEnd ℂ (bochnerFourierInv (cwtTruncSpecKernel ψ f Eω₀ a) b) *
          cwt ψ φ a b) Ea₀ volume := by
      have hres : Integrable Φ ((volume.restrict Ea₀).prod (volume.restrict Eω₀)) := by
        rw [Measure.prod_restrict]; exact hΦ_int.integrableOn
      exact IntegrableOn.congr_fun hres.integral_prod_left
        (fun a ha ↦ (hEω₀_pt a ha).symm) hEa₀_cpt.measurableSet
    rw [setIntegral_congr_fun hEa₀_cpt.measurableSet hsplit_pt,
      integral_add hint1 hint2]
  have hEb₀_split :
      (((2 * Real.pi * waveletAdmissibilityConst ψ)⁻¹ : ℝ) : ℂ) *
        (∫ a in Ea₀, ((Real.sqrt |a| * (a ^ 2)⁻¹ : ℝ) : ℂ) *
          ∫ b : ℝ, starRingEnd ℂ (bochnerFourierInv (cwtTruncSpecKernel ψ f Eω₀ a) b) *
            cwt ψ φ a b) -
      ⟪cwtBoxReconstruct ψ f Ea₀ Eb₀ Eω₀, φ.toLp 2 volume⟫_ℂ = T₃ := by
    rw [inner_cwtBoxReconstruct_schwartz hf hψ hadm hEa₀_cpt hEa₀_ne hEb₀_cpt hEω₀_cpt φ,
      ← mul_sub, ← integral_sub]
    · congr 1
      refine setIntegral_congr_fun hEa₀_cpt.measurableSet fun a ha ↦ ?_
      have ha_ne := hEa₀_ne a ha
      obtain ⟨hK1, hK2⟩ := cwtTruncSpecKernel_integrable_and_memLp hf hψ
        hEω₀_cpt.measurableSet hEω₀_cpt.measure_lt_top a
      obtain ⟨hFφ1, hFφ2⟩ := cwtFreqKernel_integrable_and_memLp hφ_int hφ_mem hψ hadm.memLp_two
        ha_ne
      have hinv_mem := hK1.memLp_bochnerFourierInv_two hK2
      have hcwt_mem : MemLp (cwt ψ φ a) 2 volume :=
        (hFφ1.memLp_bochnerFourierInv_two hFφ2).ae_eq (.of_forall fun b ↦
          bochnerFourierInv_cwtFreqKernel_eq hφ_int hφ_mem hψ hadm.memLp_two ha_ne b)
      have hint_b : Integrable (fun b : ℝ ↦
          starRingEnd ℂ (bochnerFourierInv (cwtTruncSpecKernel ψ f Eω₀ a) b) *
            cwt ψ φ a b) volume :=
        hinv_mem.star.integrable_mul hcwt_mem
      rw [← mul_sub, setIntegral_compl hEb₀_cpt.measurableSet hint_b]
    · have hres : Integrable Φ ((volume.restrict Ea₀).prod (volume.restrict Eω₀)) := by
        rw [Measure.prod_restrict]; exact hΦ_int.integrableOn
      exact IntegrableOn.congr_fun hres.integral_prod_left (fun a ha ↦
        (integral_b_conj_bochnerFourierInv_cwtTruncSpecKernel_mul_cwt hf hψ hadm hEω₀_cpt
          (hEa₀_ne a ha)).symm) hEa₀_cpt.measurableSet
    · have h1 : ContinuousOn (fun a : ℝ ↦ ((Real.sqrt |a| * (a ^ 2)⁻¹ : ℝ) : ℂ)) Ea₀ :=
        Complex.continuous_ofReal.comp_continuousOn
          ((Real.continuous_sqrt.comp continuous_abs).continuousOn.mul
            (((continuous_pow 2).continuousOn).inv₀ fun a ha ↦ pow_ne_zero 2 (hEa₀_ne a ha)))
      have hcwt_cont : ContinuousOn (fun p : ℝ × ℝ ↦ cwt ψ φ p.1 p.2) {p : ℝ × ℝ | p.1 ≠ 0} := by
        have hto : φ.toLp 2 volume = hφ_mem.toLp (φ : ℝ → ℂ) :=
          Lp.ext ((φ.coeFn_toLp 2 volume).trans hφ_mem.coeFn_toLp.symm)
        have heq : (fun p : ℝ × ℝ ↦ cwt ψ φ p.1 p.2) =
            fun p : ℝ × ℝ ↦ ⟪waveletAtomLp (hadm.memLp_two.toLp ψ) p.1 p.2, hφ_mem.toLp φ⟫_ℂ :=
          funext fun p ↦ (cwtLp_toLp_eq_cwt hadm.memLp_two hφ_mem p.1 p.2).symm
        rw [heq]; exact (continuousOn_waveletAtomLp _).inner continuousOn_const
      have hjoint : ContinuousOn (fun p : ℝ × ℝ ↦
          starRingEnd ℂ (bochnerFourierInv (cwtTruncSpecKernel ψ f Eω₀ p.1) p.2) *
            cwt ψ φ p.1 p.2) {p : ℝ × ℝ | p.1 ≠ 0} :=
        (Complex.continuous_conj.comp_continuousOn
          (continuousOn_bochnerFourierInv_cwtTruncSpecKernel hf hψ hEω₀_cpt)).mul hcwt_cont
      exact (h1.mul (continuousOn_integral_b_of_joint
        (g := fun a b ↦ starRingEnd ℂ (bochnerFourierInv (cwtTruncSpecKernel ψ f Eω₀ a) b) *
          cwt ψ φ a b) hjoint hEa₀_ne hEb₀_cpt)).integrableOn_compact hEa₀_cpt
  have hinner_split :
      ⟪hf₂.toLp f - cwtBoxReconstruct ψ f Ea₀ Eb₀ Eω₀, φ.toLp 2 volume⟫_ℂ = T₁ + T₂ + T₃ := by
    rw [inner_sub_left, hf_inner, hI_split, hI_Ea₀, mul_add, mul_add, add_assoc]
    have heq : T₂ + (((2 * Real.pi * waveletAdmissibilityConst ψ)⁻¹ : ℝ) : ℂ) *
          (∫ a in Ea₀, ((Real.sqrt |a| * (a ^ 2)⁻¹ : ℝ) : ℂ) *
            ∫ b : ℝ, starRingEnd ℂ (bochnerFourierInv (cwtTruncSpecKernel ψ f Eω₀ a) b) *
              cwt ψ φ a b) -
        ⟪cwtBoxReconstruct ψ f Ea₀ Eb₀ Eω₀, φ.toLp 2 volume⟫_ℂ = T₂ + T₃ := by
      rw [← hEb₀_split]; ring
    rw [add_sub_assoc, heq, ← add_assoc]
  have hT₁ : ‖T₁‖ ≤ tailScale * ‖φ.toLp 2 volume‖ := by
    let uF : ℝ → ℝ := fun a ↦ Real.sqrt ((a ^ 2)⁻¹ * ∫ b : ℝ, ‖cwt ψ f a b‖ ^ 2)
    let vΦ : ℝ → ℝ := fun a ↦ Real.sqrt ((a ^ 2)⁻¹ * ∫ b : ℝ, ‖cwt ψ φ a b‖ ^ 2)
    have hpt_a : ∀ᵐ a ∂(volume.restrict Ea₀ᶜ), ‖I_a a‖ ≤ uF a * vΦ a := by
      filter_upwards [ae_restrict_of_ae ae_ne_zero_real] with a ha
      obtain ⟨hKf1, hKf2⟩ := cwtFreqKernel_integrable_and_memLp hf hf₂ hψ hadm.memLp_two ha
      obtain ⟨hKφ1, hKφ2⟩ := cwtFreqKernel_integrable_and_memLp hφ_int hφ_mem hψ hadm.memLp_two ha
      have hcf : MemLp (cwt ψ f a) 2 volume :=
        (hKf1.memLp_bochnerFourierInv_two hKf2).ae_eq
          (.of_forall fun b ↦ bochnerFourierInv_cwtFreqKernel_eq hf hf₂ hψ hadm.memLp_two ha b)
      have hcφ : MemLp (cwt ψ φ a) 2 volume :=
        (hKφ1.memLp_bochnerFourierInv_two hKφ2).ae_eq
          (.of_forall fun b ↦
            bochnerFourierInv_cwtFreqKernel_eq hφ_int hφ_mem hψ hadm.memLp_two ha b)
      have hcs := norm_setIntegral_mul_le_sqrt_mul_sqrt (s := univ)
        ((memLp_two_iff_integrable_sq_norm hcφ.aestronglyMeasurable).mp hcφ).integrableOn
        ((memLp_two_iff_integrable_sq_norm hcf.star.aestronglyMeasurable).mp hcf.star).integrableOn
        (hcφ.integrable_mul hcf.star).integrableOn
      simp only [Measure.restrict_univ, Pi.star_apply, norm_star] at hcs
      dsimp only [I_a]
      rw [norm_div, Complex.norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        div_eq_inv_mul]
      have hinv_split : (a ^ 2)⁻¹ = Real.sqrt (a ^ 2)⁻¹ * Real.sqrt (a ^ 2)⁻¹ :=
        (Real.mul_self_sqrt (by positivity)).symm
      calc (a ^ 2)⁻¹ * ‖∫ b : ℝ, cwt ψ φ a b * starRingEnd ℂ (cwt ψ f a b)‖
          ≤ (Real.sqrt (a ^ 2)⁻¹ * Real.sqrt (a ^ 2)⁻¹) *
              (Real.sqrt (∫ b : ℝ, ‖cwt ψ φ a b‖ ^ 2) *
                Real.sqrt (∫ b : ℝ, ‖cwt ψ f a b‖ ^ 2)) := by
            rw [← hinv_split]; exact mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = uF a * vΦ a := by
            dsimp only [uF, vΦ]
            rw [mul_mul_mul_comm, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
            ring_nf
    let G : ℝ × ℝ → ℝ := fun p ↦
      (|p.1| / p.1 ^ 2) * ‖bochnerFourier f p.2‖ ^ 2 * ‖bochnerFourier ψ (p.1 * p.2)‖ ^ 2
    have hG_int := integrable_unscaledCwtEnergy hf hf₂ hψ hadm
    have huF_sq_ae : (fun a : ℝ ↦ uF a ^ 2) =ᵐ[volume]
        fun a : ℝ ↦ (2 * Real.pi) * ∫ ω : ℝ, G (a, ω) := by
      filter_upwards [ae_ne_zero_real] with a ha
      dsimp only [uF]
      rw [Real.sq_sqrt (by positivity), integral_norm_sq_cwt_eq hf hf₂ hψ hadm.memLp_two ha,
        ← integral_const_mul]
      have hcongr : ∫ ω : ℝ, (2 * Real.pi * |a|) *
            (‖bochnerFourier f ω‖ ^ 2 * ‖bochnerFourier ψ (a * ω)‖ ^ 2) =
          ∫ ω : ℝ, (a ^ 2) * ((2 * Real.pi) * G (a, ω)) := by
        refine integral_congr_ae (.of_forall fun ω ↦ ?_)
        dsimp only [G]; field_simp [ha]
      rw [hcongr, integral_const_mul, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 ha), one_mul,
        integral_const_mul]
    have hvΦ_sq_ae : (fun a : ℝ ↦ vΦ a ^ 2) =ᵐ[volume]
        fun a : ℝ ↦ ∫ ω : ℝ, (2 * Real.pi * (|a| / a ^ 2)) *
          ‖bochnerFourier (φ : ℝ → ℂ) ω‖ ^ 2 * ‖bochnerFourier ψ (a * ω)‖ ^ 2 := by
      filter_upwards [ae_ne_zero_real] with a ha
      dsimp only [vΦ]
      rw [Real.sq_sqrt (by positivity),
        integral_norm_sq_cwt_eq hφ_int hφ_mem hψ hadm.memLp_two ha]
      simp_rw [mul_assoc (2 * Real.pi * (|a| / a ^ 2))]; rw [integral_const_mul]; ring
    have huF_int : Integrable (fun a : ℝ ↦ uF a ^ 2) volume :=
      (hG_int.integral_prod_left.const_mul (2 * Real.pi)).congr huF_sq_ae.symm
    have hvΦ_int : Integrable (fun a : ℝ ↦ vΦ a ^ 2) volume :=
      (integrable_cwtEnergyDensity hφ_int hφ_mem hψ hadm).integral_prod_left.congr hvΦ_sq_ae.symm
    have huv_int : IntegrableOn (fun a : ℝ ↦ uF a * vΦ a) Ea₀ᶜ volume := by
      have hm : AEStronglyMeasurable (fun a : ℝ ↦ uF a * vΦ a) (volume.restrict Ea₀ᶜ) := by
        have h1 : AEStronglyMeasurable (fun a : ℝ ↦ Real.sqrt (uF a ^ 2) * Real.sqrt (vΦ a ^ 2))
            (volume.restrict Ea₀ᶜ) :=
          (Real.continuous_sqrt.comp_aestronglyMeasurable
            huF_int.aestronglyMeasurable.restrict).mul
            (Real.continuous_sqrt.comp_aestronglyMeasurable hvΦ_int.aestronglyMeasurable.restrict)
        exact h1.congr (.of_forall fun a ↦ by
          change √(uF a ^ 2) * √(vΦ a ^ 2) = uF a * vΦ a
          rw [Real.sqrt_sq (Real.sqrt_nonneg _), Real.sqrt_sq (Real.sqrt_nonneg _)])
      refine (huF_int.integrableOn.add hvΦ_int.integrableOn).mono' hm (.of_forall fun a ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
      change uF a * vΦ a ≤ uF a ^ 2 + vΦ a ^ 2
      nlinarith [sq_nonneg (uF a - vΦ a), sq_nonneg (uF a), sq_nonneg (vΦ a)]
    have hu_eq : ∫ a in Ea₀ᶜ, uF a ^ 2 =
        (2 * Real.pi) * ∫ p in (Ea₀ ×ˢ univ)ᶜ, G p ∂(volume.prod volume) := by
      have h1 : ∫ a in Ea₀ᶜ, uF a ^ 2 = ∫ a in Ea₀ᶜ, (2 * Real.pi) * ∫ ω : ℝ, G (a, ω) :=
        setIntegral_congr_ae hEa₀_cpt.measurableSet.compl (huF_sq_ae.mono fun _ h _ ↦ h)
      rw [h1, integral_const_mul]
      have heq_set : (Ea₀ ×ˢ (univ : Set ℝ))ᶜ = Ea₀ᶜ ×ˢ univ := by ext ⟨a, ω⟩; simp
      rw [heq_set, setIntegral_prod G hG_int.integrableOn]
      simp_rw [Measure.restrict_univ]
    have hv_le : ∫ a in Ea₀ᶜ, vΦ a ^ 2 ≤
        (2 * Real.pi * waveletAdmissibilityConst ψ) * ‖φ.toLp 2 volume‖ ^ 2 := by
      have htot : ∫ a : ℝ, vΦ a ^ 2 =
          (2 * Real.pi * waveletAdmissibilityConst ψ) * ‖φ.toLp 2 volume‖ ^ 2 := by
        have h1 : (fun a : ℝ ↦ vΦ a ^ 2) =ᵐ[volume]
            fun a : ℝ ↦ (∫ b : ℝ, ‖cwt ψ φ a b‖ ^ 2) / a ^ 2 := by
          filter_upwards [ae_ne_zero_real] with a _
          dsimp only [vΦ]; rw [Real.sq_sqrt (by positivity), div_eq_mul_inv, mul_comm]
        rw [integral_congr_ae h1, cwt_moyal_energy hφ_int hφ_mem hψ hadm, norm_sq_toLp_schwartz φ]
      rw [← htot]
      exact setIntegral_le_integral hvΦ_int (.of_forall fun _ ↦ sq_nonneg _)
    have hnorm_cs : ‖∫ a in Ea₀ᶜ, I_a a‖ ≤
        Real.sqrt (∫ a in Ea₀ᶜ, uF a ^ 2) * Real.sqrt (∫ a in Ea₀ᶜ, vΦ a ^ 2) :=
      (norm_integral_le_integral_norm _).trans
        ((integral_mono_ae hI_int.norm.integrableOn huv_int hpt_a).trans
          (setIntegral_mul_le_sqrt_mul_sqrt huF_int.integrableOn hvΦ_int.integrableOn huv_int))
    dsimp only [T₁]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr h2piC_pos.le)]
    calc (2 * Real.pi * waveletAdmissibilityConst ψ)⁻¹ * ‖∫ a in Ea₀ᶜ, I_a a‖
        ≤ (2 * Real.pi * waveletAdmissibilityConst ψ)⁻¹ *
            (Real.sqrt (∫ a in Ea₀ᶜ, uF a ^ 2) * Real.sqrt (∫ a in Ea₀ᶜ, vΦ a ^ 2)) :=
          mul_le_mul_of_nonneg_left hnorm_cs (inv_nonneg.mpr h2piC_pos.le)
      _ ≤ (2 * Real.pi * waveletAdmissibilityConst ψ)⁻¹ *
            (Real.sqrt ((2 * Real.pi) * ∫ p in (Ea₀ ×ˢ univ)ᶜ, G p ∂(volume.prod volume)) *
              Real.sqrt ((2 * Real.pi * waveletAdmissibilityConst ψ) *
                ‖φ.toLp 2 volume‖ ^ 2)) := by
          rw [hu_eq]; gcongr
      _ = tailScale * ‖φ.toLp 2 volume‖ := by
          dsimp only [tailScale]
          rw [Real.sqrt_mul (by positivity) (∫ p in (Ea₀ ×ˢ univ)ᶜ, G p ∂(volume.prod volume)),
            Real.sqrt_mul (by positivity) (‖φ.toLp 2 volume‖ ^ 2),
            Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (inv_nonneg.mpr hCψ_pos.le)]
          have hpi_cancel : (2 * Real.pi * waveletAdmissibilityConst ψ)⁻¹ *
              (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi * waveletAdmissibilityConst ψ)) =
              Real.sqrt (waveletAdmissibilityConst ψ)⁻¹ := by
            have hsq : ((2 * Real.pi * waveletAdmissibilityConst ψ)⁻¹ *
                (Real.sqrt (2 * Real.pi) *
                  Real.sqrt (2 * Real.pi * waveletAdmissibilityConst ψ))) ^ 2 =
                (Real.sqrt (waveletAdmissibilityConst ψ)⁻¹) ^ 2 := by
              rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
                Real.sq_sqrt (inv_nonneg.mpr hCψ_pos.le)]
              field_simp [hCψ_pos.ne']
            exact (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp hsq
          calc (2 * Real.pi * waveletAdmissibilityConst ψ)⁻¹ *
                (Real.sqrt (2 * Real.pi) *
                  Real.sqrt (∫ p in (Ea₀ ×ˢ univ)ᶜ, G p ∂(volume.prod volume)) *
                  (Real.sqrt (2 * Real.pi * waveletAdmissibilityConst ψ) * ‖φ.toLp 2 volume‖))
              = ((2 * Real.pi * waveletAdmissibilityConst ψ)⁻¹ *
                  (Real.sqrt (2 * Real.pi) *
                    Real.sqrt (2 * Real.pi * waveletAdmissibilityConst ψ))) *
                  Real.sqrt (∫ p in (Ea₀ ×ˢ univ)ᶜ, G p ∂(volume.prod volume)) *
                  ‖φ.toLp 2 volume‖ := by ring
            _ = Real.sqrt (waveletAdmissibilityConst ψ)⁻¹ *
                  Real.sqrt (∫ p in (Ea₀ ×ˢ univ)ᶜ, G p ∂(volume.prod volume)) *
                  ‖φ.toLp 2 volume‖ := by rw [hpi_cancel]
  have hT₂ : ‖T₂‖ ≤ tailFreq * ‖φ.toLp 2 volume‖ := by
    have hΦ_res : Integrable Φ ((volume.restrict Ea₀).prod (volume.restrict Eω₀ᶜ)) := by
      rw [Measure.prod_restrict]; exact hΦ_int.integrableOn
    have hswap := integral_prod_symm Φ hΦ_res
    rw [integral_prod _ hΦ_res] at hswap
    have hpt_ω : ∀ᵐ ω ∂(volume.restrict Eω₀ᶜ),
        ‖∫ a in Ea₀, Φ (a, ω)‖ ≤
          (2 * Real.pi * waveletAdmissibilityConst ψ) *
            (‖bochnerFourier f ω‖ * ‖bochnerFourier (φ : ℝ → ℂ) ω‖) := by
      filter_upwards [ae_restrict_of_ae ae_ne_zero_real] with ω hω
      have h1 : ∫ a in Ea₀, Φ (a, ω) =
          (((2 * Real.pi : ℝ) : ℂ) *
            (bochnerFourier (φ : ℝ → ℂ) ω * starRingEnd ℂ (bochnerFourier f ω))) *
            ((∫ a in Ea₀, ‖bochnerFourier ψ (a * ω)‖ ^ 2 * (|a| / a ^ 2) : ℝ) : ℂ) := by
        have hpt : (fun a : ℝ ↦ Φ (a, ω)) = fun a : ℝ ↦
            (((2 * Real.pi : ℝ) : ℂ) *
              (bochnerFourier (φ : ℝ → ℂ) ω * starRingEnd ℂ (bochnerFourier f ω))) *
              ((‖bochnerFourier ψ (a * ω)‖ ^ 2 * (|a| / a ^ 2) : ℝ) : ℂ) := by
          ext a; dsimp only [Φ]; push_cast; ring
        rw [setIntegral_congr_fun hEa₀_cpt.measurableSet fun a _ ↦ congrFun hpt a,
          integral_const_mul, integral_complex_ofReal]
      have hscale : ∫ a in Ea₀, ‖bochnerFourier ψ (a * ω)‖ ^ 2 * (|a| / a ^ 2) ≤
          waveletAdmissibilityConst ψ := by
        rw [← integral_scale_bochnerFourier_sq hω]
        have hint_a : Integrable (fun a : ℝ ↦ ‖bochnerFourier ψ (a * ω)‖ ^ 2 * (|a| / a ^ 2))
            volume := by
          have h1' := (hadm.integrable_div_abs.comp_mul_right' hω).const_mul |ω|
          refine h1'.congr ?_
          filter_upwards [ae_ne_zero_real] with a ha
          rw [abs_mul]
          have habs : |a| / a ^ 2 = |a|⁻¹ := by rw [← sq_abs a, sq, div_self_mul_self']
          rw [habs, div_eq_mul_inv, mul_inv]; field_simp [abs_ne_zero.mpr hω, abs_ne_zero.mpr ha]
        exact setIntegral_le_integral hint_a (.of_forall fun _ ↦ by positivity)
      have hscale_nn : 0 ≤ ∫ a in Ea₀, ‖bochnerFourier ψ (a * ω)‖ ^ 2 * (|a| / a ^ 2) :=
        setIntegral_nonneg_of_ae (.of_forall fun _ ↦ by positivity)
      rw [h1]
      simp only [norm_mul, Complex.norm_real, RCLike.norm_conj,
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
        Real.norm_of_nonneg hscale_nn]
      calc 2 * Real.pi * (‖bochnerFourier (φ : ℝ → ℂ) ω‖ * ‖bochnerFourier f ω‖) *
            ∫ a in Ea₀, ‖bochnerFourier ψ (a * ω)‖ ^ 2 * (|a| / a ^ 2)
          ≤ 2 * Real.pi * (‖bochnerFourier (φ : ℝ → ℂ) ω‖ * ‖bochnerFourier f ω‖) *
              waveletAdmissibilityConst ψ := by gcongr
        _ = (2 * Real.pi * waveletAdmissibilityConst ψ) *
              (‖bochnerFourier f ω‖ * ‖bochnerFourier (φ : ℝ → ℂ) ω‖) := by ring
    have hFf_sq : Integrable (fun ω : ℝ ↦ ‖bochnerFourier f ω‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm (hf.memLp_bochnerFourier_two hf₂).aestronglyMeasurable).mp
        (hf.memLp_bochnerFourier_two hf₂)
    have hFφ_sq : Integrable (fun ω : ℝ ↦ ‖bochnerFourier (φ : ℝ → ℂ) ω‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm
        (hφ_int.memLp_bochnerFourier_two hφ_mem).aestronglyMeasurable).mp
        (hφ_int.memLp_bochnerFourier_two hφ_mem)
    have hprod_ω : IntegrableOn (fun ω : ℝ ↦
        ‖bochnerFourier f ω‖ * ‖bochnerFourier (φ : ℝ → ℂ) ω‖) Eω₀ᶜ volume :=
      ((hf.memLp_bochnerFourier_two hf₂).norm.integrable_mul
        (hφ_int.memLp_bochnerFourier_two hφ_mem).norm).integrableOn
    have hcs_ω := setIntegral_mul_le_sqrt_mul_sqrt hFf_sq.integrableOn hFφ_sq.integrableOn hprod_ω
    have hφ_norm : ∫ ω in Eω₀ᶜ, ‖bochnerFourier (φ : ℝ → ℂ) ω‖ ^ 2 ≤ ‖φ.toLp 2 volume‖ ^ 2 := by
      rw [← norm_sq_toLp_schwartz φ, ← hφ_int.integral_norm_sq_bochnerFourier_eq hφ_mem]
      exact setIntegral_le_integral hFφ_sq (.of_forall fun _ ↦ sq_nonneg _)
    dsimp only [T₂]
    rw [hswap, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr h2piC_pos.le)]
    calc (2 * Real.pi * waveletAdmissibilityConst ψ)⁻¹ * ‖∫ ω in Eω₀ᶜ, ∫ a in Ea₀, Φ (a, ω)‖
        ≤ (2 * Real.pi * waveletAdmissibilityConst ψ)⁻¹ *
            ∫ ω in Eω₀ᶜ, ‖∫ a in Ea₀, Φ (a, ω)‖ :=
          mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (inv_nonneg.mpr h2piC_pos.le)
      _ ≤ (2 * Real.pi * waveletAdmissibilityConst ψ)⁻¹ *
            ∫ ω in Eω₀ᶜ, (2 * Real.pi * waveletAdmissibilityConst ψ) *
              (‖bochnerFourier f ω‖ * ‖bochnerFourier (φ : ℝ → ℂ) ω‖) := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr h2piC_pos.le)
          exact integral_mono_ae hΦ_res.integral_prod_right.norm
            (hprod_ω.const_mul (2 * Real.pi * waveletAdmissibilityConst ψ)) hpt_ω
      _ = ∫ ω in Eω₀ᶜ, ‖bochnerFourier f ω‖ * ‖bochnerFourier (φ : ℝ → ℂ) ω‖ := by
          rw [integral_const_mul, ← mul_assoc, inv_mul_cancel₀ h2piC_pos.ne', one_mul]
      _ ≤ Real.sqrt (∫ ω in Eω₀ᶜ, ‖bochnerFourier f ω‖ ^ 2) *
            Real.sqrt (∫ ω in Eω₀ᶜ, ‖bochnerFourier (φ : ℝ → ℂ) ω‖ ^ 2) := hcs_ω
      _ ≤ tailFreq * ‖φ.toLp 2 volume‖ := by
          dsimp only [tailFreq]
          calc Real.sqrt (∫ ω in Eω₀ᶜ, ‖bochnerFourier f ω‖ ^ 2) *
                Real.sqrt (∫ ω in Eω₀ᶜ, ‖bochnerFourier (φ : ℝ → ℂ) ω‖ ^ 2)
              ≤ Real.sqrt (∫ ω in Eω₀ᶜ, ‖bochnerFourier f ω‖ ^ 2) *
                  Real.sqrt (‖φ.toLp 2 volume‖ ^ 2) := by gcongr
            _ = Real.sqrt (∫ ω in Eω₀ᶜ, ‖bochnerFourier f ω‖ ^ 2) * ‖φ.toLp 2 volume‖ := by
                rw [Real.sqrt_sq (norm_nonneg _)]
  have hT₃ : ‖T₃‖ ≤ tailTrans * ‖φ.toLp 2 volume‖ := by
    have hpt : ∀ a ∈ Ea₀,
        ‖((Real.sqrt |a| * (a ^ 2)⁻¹ : ℝ) : ℂ) *
          ∫ b in Eb₀ᶜ, starRingEnd ℂ (bochnerFourierInv (cwtTruncSpecKernel ψ f Eω₀ a) b) *
            cwt ψ φ a b‖ ≤
        ((|a| * (a ^ 2)⁻¹ * ∫ t : ℝ, ‖ψ t‖) *
          Real.sqrt (∫ b in Eb₀ᶜ, ‖bochnerFourierInv (cwtTruncSpecKernel ψ f Eω₀ a) b‖ ^ 2)) *
          ‖φ.toLp 2 volume‖ := by
      intro a ha
      have ha_ne := hEa₀_ne a ha
      obtain ⟨hK1, hK2⟩ := cwtTruncSpecKernel_integrable_and_memLp hf hψ
        hEω₀_cpt.measurableSet hEω₀_cpt.measure_lt_top a
      obtain ⟨hFφ1, hFφ2⟩ := cwtFreqKernel_integrable_and_memLp hφ_int hφ_mem hψ hadm.memLp_two
        ha_ne
      have hinv_mem := hK1.memLp_bochnerFourierInv_two hK2
      have hcwt_mem : MemLp (cwt ψ φ a) 2 volume :=
        (hFφ1.memLp_bochnerFourierInv_two hFφ2).ae_eq (.of_forall fun b ↦
          bochnerFourierInv_cwtFreqKernel_eq hφ_int hφ_mem hψ hadm.memLp_two ha_ne b)
      have hcs_b := norm_setIntegral_mul_le_sqrt_mul_sqrt (s := Eb₀ᶜ)
        ((memLp_two_iff_integrable_sq_norm hinv_mem.star.aestronglyMeasurable).mp
          hinv_mem.star).integrableOn
        ((memLp_two_iff_integrable_sq_norm hcwt_mem.aestronglyMeasurable).mp hcwt_mem).integrableOn
        (hinv_mem.star.integrable_mul hcwt_mem).integrableOn
      simp only [Pi.star_apply, norm_star] at hcs_b
      have hcwt_le : ∫ b in Eb₀ᶜ, ‖cwt ψ φ a b‖ ^ 2 ≤
          |a| * (∫ t : ℝ, ‖ψ t‖) ^ 2 * ‖φ.toLp 2 volume‖ ^ 2 := by
        have htot_b : ∫ b : ℝ, ‖cwt ψ φ a b‖ ^ 2 ≤
            |a| * (∫ t : ℝ, ‖ψ t‖) ^ 2 * ‖φ.toLp 2 volume‖ ^ 2 := by
          rw [integral_norm_sq_cwt_eq hφ_int hφ_mem hψ hadm.memLp_two ha_ne,
            ← norm_sq_toLp_schwartz φ, ← hφ_int.integral_norm_sq_bochnerFourier_eq hφ_mem,
            ← integral_const_mul]
          have hFφ_sq : Integrable (fun ω : ℝ ↦ ‖bochnerFourier (φ : ℝ → ℂ) ω‖ ^ 2) volume :=
            (memLp_two_iff_integrable_sq_norm
              (hφ_int.memLp_bochnerFourier_two hφ_mem).aestronglyMeasurable).mp
              (hφ_int.memLp_bochnerFourier_two hφ_mem)
          have hpt_ω : ∀ ω : ℝ, (2 * Real.pi * |a|) *
              (‖bochnerFourier (φ : ℝ → ℂ) ω‖ ^ 2 * ‖bochnerFourier ψ (a * ω)‖ ^ 2) ≤
              |a| * (∫ t : ℝ, ‖ψ t‖) ^ 2 * ‖bochnerFourier (φ : ℝ → ℂ) ω‖ ^ 2 := by
            intro ω
            have hbd := norm_bochnerFourier_real_le ψ (a * ω)
            have hbd2 : ‖bochnerFourier ψ (a * ω)‖ ^ 2 ≤
                ((2 * Real.pi) ^ (-(1 : ℝ) / 2) * ∫ t : ℝ, ‖ψ t‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hbd 2
            have hpi : (2 * Real.pi) * ((2 * Real.pi) ^ (-(1 : ℝ) / 2)) ^ 2 = 1 := by
              rw [← Real.rpow_natCast ((2 * Real.pi) ^ _), ← Real.rpow_mul (by positivity)]
              have hexp : -(1 : ℝ) / 2 * (2 : ℕ) = -1 := by norm_num
              rw [hexp, Real.rpow_neg_one, mul_inv_cancel₀ (by positivity)]
            calc (2 * Real.pi * |a|) *
                  (‖bochnerFourier (φ : ℝ → ℂ) ω‖ ^ 2 * ‖bochnerFourier ψ (a * ω)‖ ^ 2)
                ≤ (2 * Real.pi * |a|) * (‖bochnerFourier (φ : ℝ → ℂ) ω‖ ^ 2 *
                    ((2 * Real.pi) ^ (-(1 : ℝ) / 2) * ∫ t : ℝ, ‖ψ t‖) ^ 2) := by gcongr
              _ = (2 * Real.pi * ((2 * Real.pi) ^ (-(1 : ℝ) / 2)) ^ 2) *
                    (|a| * (∫ t : ℝ, ‖ψ t‖) ^ 2 * ‖bochnerFourier (φ : ℝ → ℂ) ω‖ ^ 2) := by ring
              _ = |a| * (∫ t : ℝ, ‖ψ t‖) ^ 2 * ‖bochnerFourier (φ : ℝ → ℂ) ω‖ ^ 2 := by
                  rw [hpi, one_mul]
          have hint_lhs : Integrable (fun ω : ℝ ↦
              ‖bochnerFourier (φ : ℝ → ℂ) ω‖ ^ 2 * ‖bochnerFourier ψ (a * ω)‖ ^ 2) volume :=
            (hFφ_sq.const_mul _).mono'
              (hFφ_sq.aestronglyMeasurable.mul
                ((hFψ_c.norm.comp (continuous_const.mul continuous_id)).pow 2).aestronglyMeasurable)
              (.of_forall fun ω ↦ by
                rw [Real.norm_of_nonneg (by positivity)]
                rw [mul_comm]
                exact mul_le_mul_of_nonneg_right
                  (pow_le_pow_left₀ (norm_nonneg _) (norm_bochnerFourier_real_le ψ (a * ω)) 2)
                  (sq_nonneg _))
          rw [← integral_const_mul]
          exact (integral_mono (hint_lhs.const_mul _) (hFφ_sq.const_mul _) hpt_ω)
        exact (setIntegral_le_integral
          ((memLp_two_iff_integrable_sq_norm hcwt_mem.aestronglyMeasurable).mp hcwt_mem)
          (.of_forall fun _ ↦ sq_nonneg _)).trans htot_b
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      calc Real.sqrt |a| * (a ^ 2)⁻¹ *
            ‖∫ b in Eb₀ᶜ, starRingEnd ℂ (bochnerFourierInv (cwtTruncSpecKernel ψ f Eω₀ a) b) *
              cwt ψ φ a b‖
          ≤ Real.sqrt |a| * (a ^ 2)⁻¹ *
              (Real.sqrt (∫ b in Eb₀ᶜ,
                  ‖bochnerFourierInv (cwtTruncSpecKernel ψ f Eω₀ a) b‖ ^ 2) *
                Real.sqrt (∫ b in Eb₀ᶜ, ‖cwt ψ φ a b‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hcs_b (by positivity)
        _ ≤ Real.sqrt |a| * (a ^ 2)⁻¹ *
              (Real.sqrt (∫ b in Eb₀ᶜ,
                  ‖bochnerFourierInv (cwtTruncSpecKernel ψ f Eω₀ a) b‖ ^ 2) *
                Real.sqrt (|a| * (∫ t : ℝ, ‖ψ t‖) ^ 2 * ‖φ.toLp 2 volume‖ ^ 2)) := by
            gcongr
        _ = ((Real.sqrt |a| * Real.sqrt |a|) * (a ^ 2)⁻¹ * ∫ t : ℝ, ‖ψ t‖) *
              Real.sqrt (∫ b in Eb₀ᶜ,
                ‖bochnerFourierInv (cwtTruncSpecKernel ψ f Eω₀ a) b‖ ^ 2) *
              ‖φ.toLp 2 volume‖ := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (abs_nonneg a),
              Real.sqrt_sq (integral_nonneg fun _ ↦ norm_nonneg _),
              Real.sqrt_sq (norm_nonneg _)]
            ring
        _ = ((|a| * (a ^ 2)⁻¹ * ∫ t : ℝ, ‖ψ t‖) *
              Real.sqrt (∫ b in Eb₀ᶜ,
                ‖bochnerFourierInv (cwtTruncSpecKernel ψ f Eω₀ a) b‖ ^ 2)) *
              ‖φ.toLp 2 volume‖ := by rw [Real.mul_self_sqrt (abs_nonneg a)]
    have hint_lhs : IntegrableOn (fun a : ℝ ↦
        ‖((Real.sqrt |a| * (a ^ 2)⁻¹ : ℝ) : ℂ) *
          ∫ b in Eb₀ᶜ, starRingEnd ℂ (bochnerFourierInv (cwtTruncSpecKernel ψ f Eω₀ a) b) *
            cwt ψ φ a b‖) Ea₀ volume := by
      have hdiff : ∀ a ∈ Ea₀,
          ((Real.sqrt |a| * (a ^ 2)⁻¹ : ℝ) : ℂ) *
            ∫ b in Eb₀ᶜ, starRingEnd ℂ (bochnerFourierInv (cwtTruncSpecKernel ψ f Eω₀ a) b) *
              cwt ψ φ a b =
          ((Real.sqrt |a| * (a ^ 2)⁻¹ : ℝ) : ℂ) *
            (∫ b : ℝ, starRingEnd ℂ (bochnerFourierInv (cwtTruncSpecKernel ψ f Eω₀ a) b) *
              cwt ψ φ a b) -
          ((Real.sqrt |a| * (a ^ 2)⁻¹ : ℝ) : ℂ) *
            (∫ b in Eb₀, starRingEnd ℂ (bochnerFourierInv (cwtTruncSpecKernel ψ f Eω₀ a) b) *
              cwt ψ φ a b) := fun a ha ↦ by
        have ha_ne := hEa₀_ne a ha
        obtain ⟨hK1, hK2⟩ := cwtTruncSpecKernel_integrable_and_memLp hf hψ
          hEω₀_cpt.measurableSet hEω₀_cpt.measure_lt_top a
        obtain ⟨hFφ1, hFφ2⟩ := cwtFreqKernel_integrable_and_memLp hφ_int hφ_mem hψ hadm.memLp_two
          ha_ne
        have hint_b : Integrable (fun b : ℝ ↦
            starRingEnd ℂ (bochnerFourierInv (cwtTruncSpecKernel ψ f Eω₀ a) b) *
              cwt ψ φ a b) volume :=
          (hK1.memLp_bochnerFourierInv_two hK2).star.integrable_mul
            ((hFφ1.memLp_bochnerFourierInv_two hFφ2).ae_eq (.of_forall fun b ↦
              bochnerFourierInv_cwtFreqKernel_eq hφ_int hφ_mem hψ hadm.memLp_two ha_ne b))
        rw [setIntegral_compl hEb₀_cpt.measurableSet hint_b, mul_sub]
      have hres1 : IntegrableOn (fun a : ℝ ↦ ((Real.sqrt |a| * (a ^ 2)⁻¹ : ℝ) : ℂ) *
          ∫ b : ℝ, starRingEnd ℂ (bochnerFourierInv (cwtTruncSpecKernel ψ f Eω₀ a) b) *
            cwt ψ φ a b) Ea₀ volume := by
        have hres : Integrable Φ ((volume.restrict Ea₀).prod (volume.restrict Eω₀)) := by
          rw [Measure.prod_restrict]; exact hΦ_int.integrableOn
        refine IntegrableOn.congr_fun hres.integral_prod_left
          (fun a ha ↦ ?_) hEa₀_cpt.measurableSet
        exact (integral_b_conj_bochnerFourierInv_cwtTruncSpecKernel_mul_cwt hf hψ hadm hEω₀_cpt
          (hEa₀_ne a ha)).symm
      have hres2 : IntegrableOn (fun a : ℝ ↦ ((Real.sqrt |a| * (a ^ 2)⁻¹ : ℝ) : ℂ) *
          ∫ b in Eb₀, starRingEnd ℂ (bochnerFourierInv (cwtTruncSpecKernel ψ f Eω₀ a) b) *
            cwt ψ φ a b) Ea₀ volume := by
        have h1 : ContinuousOn (fun a : ℝ ↦ ((Real.sqrt |a| * (a ^ 2)⁻¹ : ℝ) : ℂ)) Ea₀ :=
          Complex.continuous_ofReal.comp_continuousOn
            ((Real.continuous_sqrt.comp continuous_abs).continuousOn.mul
              (((continuous_pow 2).continuousOn).inv₀ fun a ha ↦ pow_ne_zero 2 (hEa₀_ne a ha)))
        have hcwt_cont : ContinuousOn (fun p : ℝ × ℝ ↦ cwt ψ φ p.1 p.2) {p : ℝ × ℝ | p.1 ≠ 0} := by
          have heq : (fun p : ℝ × ℝ ↦ cwt ψ φ p.1 p.2) =
              fun p : ℝ × ℝ ↦ ⟪waveletAtomLp (hadm.memLp_two.toLp ψ) p.1 p.2, hφ_mem.toLp φ⟫_ℂ :=
            funext fun p ↦ (cwtLp_toLp_eq_cwt hadm.memLp_two hφ_mem p.1 p.2).symm
          rw [heq]; exact (continuousOn_waveletAtomLp _).inner continuousOn_const
        have hjoint : ContinuousOn (fun p : ℝ × ℝ ↦
            starRingEnd ℂ (bochnerFourierInv (cwtTruncSpecKernel ψ f Eω₀ p.1) p.2) *
              cwt ψ φ p.1 p.2) {p : ℝ × ℝ | p.1 ≠ 0} :=
          (Complex.continuous_conj.comp_continuousOn
            (continuousOn_bochnerFourierInv_cwtTruncSpecKernel hf hψ hEω₀_cpt)).mul hcwt_cont
        exact (h1.mul (continuousOn_integral_b_of_joint
          (g := fun a b ↦ starRingEnd ℂ (bochnerFourierInv (cwtTruncSpecKernel ψ f Eω₀ a) b) *
            cwt ψ φ a b) hjoint hEa₀_ne hEb₀_cpt)).integrableOn_compact hEa₀_cpt
      exact ((hres1.sub hres2).congr_fun (fun a ha ↦ (hdiff a ha).symm)
        hEa₀_cpt.measurableSet).norm
    have hint_rhs : IntegrableOn (fun a : ℝ ↦ (|a| * (a ^ 2)⁻¹ * ∫ t : ℝ, ‖ψ t‖) *
        Real.sqrt (∫ b in Eb₀ᶜ,
          ‖bochnerFourierInv (cwtTruncSpecKernel ψ f Eω₀ a) b‖ ^ 2)) Ea₀ volume := by
      have hcoeff_cont : ContinuousOn (fun a : ℝ ↦ |a| * (a ^ 2)⁻¹ * ∫ t : ℝ, ‖ψ t‖) Ea₀ :=
        ((continuous_abs.continuousOn.div ((continuous_pow 2).continuousOn)
          fun a ha ↦ pow_ne_zero 2 (hEa₀_ne a ha)).congr
          fun _ _ ↦ div_eq_mul_inv _ _).mul continuousOn_const
      exact (hcoeff_cont.mul (Real.continuous_sqrt.comp_continuousOn
        (continuousOn_compl_norm_sq_cwtTruncSpecKernel hf hψ hEa₀_ne hEb₀_cpt
          hEω₀_cpt))).integrableOn_compact hEa₀_cpt
    dsimp only [T₃, tailTrans]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr h2piC_pos.le)]
    calc (2 * Real.pi * waveletAdmissibilityConst ψ)⁻¹ *
          ‖∫ a in Ea₀, ((Real.sqrt |a| * (a ^ 2)⁻¹ : ℝ) : ℂ) *
            ∫ b in Eb₀ᶜ, starRingEnd ℂ (bochnerFourierInv (cwtTruncSpecKernel ψ f Eω₀ a) b) *
              cwt ψ φ a b‖
        ≤ (2 * Real.pi * waveletAdmissibilityConst ψ)⁻¹ *
            ∫ a in Ea₀, ‖((Real.sqrt |a| * (a ^ 2)⁻¹ : ℝ) : ℂ) *
              ∫ b in Eb₀ᶜ, starRingEnd ℂ (bochnerFourierInv (cwtTruncSpecKernel ψ f Eω₀ a) b) *
                cwt ψ φ a b‖ :=
          mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (inv_nonneg.mpr h2piC_pos.le)
      _ ≤ (2 * Real.pi * waveletAdmissibilityConst ψ)⁻¹ *
            ∫ a in Ea₀, ((|a| * (a ^ 2)⁻¹ * ∫ t : ℝ, ‖ψ t‖) *
              Real.sqrt (∫ b in Eb₀ᶜ,
                ‖bochnerFourierInv (cwtTruncSpecKernel ψ f Eω₀ a) b‖ ^ 2)) *
              ‖φ.toLp 2 volume‖ :=
          mul_le_mul_of_nonneg_left
            (setIntegral_mono_on hint_lhs (hint_rhs.mul_const _) hEa₀_cpt.measurableSet hpt)
            (inv_nonneg.mpr h2piC_pos.le)
      _ = ((2 * Real.pi * waveletAdmissibilityConst ψ)⁻¹ *
            ∫ a in Ea₀, (|a| * (a ^ 2)⁻¹ * ∫ t : ℝ, ‖ψ t‖) *
              Real.sqrt (∫ b in Eb₀ᶜ,
                ‖bochnerFourierInv (cwtTruncSpecKernel ψ f Eω₀ a) b‖ ^ 2)) *
            ‖φ.toLp 2 volume‖ := by rw [integral_mul_const]; ring
  calc ‖⟪hf₂.toLp f - cwtBoxReconstruct ψ f Ea₀ Eb₀ Eω₀, φ.toLp 2 volume⟫_ℂ‖
      = ‖T₁ + T₂ + T₃‖ := by rw [hinner_split]
    _ ≤ ‖T₁‖ + ‖T₂‖ + ‖T₃‖ :=
        (norm_add_le (T₁ + T₂) T₃).trans (add_le_add (norm_add_le T₁ T₂) le_rfl)
    _ ≤ tailScale * ‖φ.toLp 2 volume‖ + tailFreq * ‖φ.toLp 2 volume‖ +
          tailTrans * ‖φ.toLp 2 volume‖ := add_le_add (add_le_add hT₁ hT₂) hT₃
    _ = (tailScale + tailFreq + tailTrans) * ‖φ.toLp 2 volume‖ := by ring

/-- **Strong `L²(ℝ)` Convergence of Truncated Wavelet Reconstruction**:
for `f ∈ L¹(ℝ) ∩ L²(ℝ)` and an integrable admissible mother wavelet `ψ`,
`cwtTruncatedReconstruct ψ f A₁ A₂ B Ω₁ Ω₂` converges in `L²(ℝ)` to `f` as `A₁ → 0⁺`,
`A₂ → +∞`, `B → +∞`, `Ω₁ → -∞`, and `Ω₂ → +∞`. -/
theorem cwt_truncated_reconstruct_tendsto {f ψ : ℝ → ℂ}
    (hf : Integrable f volume) (hf₂ : MemLp f 2 volume)
    (hψ : Integrable ψ volume) (hadm : IsAdmissibleWavelet ψ) :
    Filter.Tendsto
      (fun q : ℝ × ℝ × ℝ × ℝ × ℝ ↦
        ‖hf₂.toLp f - cwtTruncatedReconstruct ψ f q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2‖)
      (nhdsWithin 0 (Set.Ioi 0) ×ˢ Filter.atTop ×ˢ Filter.atTop ×ˢ
        Filter.atBot ×ˢ Filter.atTop)
      (nhds 0) := by
  have hCψ_pos : 0 < waveletAdmissibilityConst ψ := hadm.pos_admissibilityConst
  have h2piC_pos : 0 < 2 * Real.pi * waveletAdmissibilityConst ψ := by positivity
  rw [Metric.tendsto_nhds]
  intro ε hε
  let G : ℝ × ℝ → ℝ := fun p ↦
    (|p.1| / p.1 ^ 2) * ‖bochnerFourier f p.2‖ ^ 2 * ‖bochnerFourier ψ (p.1 * p.2)‖ ^ 2
  have hG_int := integrable_unscaledCwtEnergy hf hf₂ hψ hadm
  have hscale_lim : Tendsto (fun n : ℕ ↦
      Real.sqrt ((waveletAdmissibilityConst ψ)⁻¹ *
        ∫ p in (cwtScaleShell (((n : ℝ) + 1)⁻¹) ((n : ℝ) + 1) ×ˢ univ)ᶜ,
          G p ∂(volume.prod volume))) atTop (nhds 0) := by
    have h1 := Real.continuous_sqrt.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := (waveletAdmissibilityConst ψ)⁻¹)).mul
        (tendsto_setIntegral_compl_cwtScaleShell hG_int))
    rw [mul_zero, Real.sqrt_zero] at h1
    exact h1
  obtain ⟨Na, hNa⟩ :=
    Filter.eventually_atTop.mp ((Metric.tendsto_nhds.mp hscale_lim) (ε / 10) (by positivity))
  let a₀ : ℝ := ((Na : ℝ) + 1)⁻¹
  let a₁ : ℝ := (Na : ℝ) + 1
  let Ea₀ : Set ℝ := cwtScaleShell a₀ a₁
  have ha₀_pos : 0 < a₀ := by positivity
  have ha₀_le_a₁ : a₀ ≤ a₁ := by
    have h1 : (1 : ℝ) ≤ (Na : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) Na]
    exact (inv_le_one_of_one_le₀ h1).trans h1
  have hEa₀_cpt : IsCompact Ea₀ := isCompact_cwtScaleShell a₀ a₁
  have hEa₀_ne : ∀ a ∈ Ea₀, a ≠ 0 := by
    intro a ha h0
    dsimp only [Ea₀] at ha
    rw [cwtScaleShell_def, mem_ofPred_eq, h0, abs_zero] at ha
    linarith [ha.1]
  have htailScale_lt : Real.sqrt ((waveletAdmissibilityConst ψ)⁻¹ *
      ∫ p in (Ea₀ ×ˢ univ)ᶜ, G p ∂(volume.prod volume)) < ε / 10 := by
    have h := hNa Na le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] at h
  have hFf_sq : Integrable (fun ω : ℝ ↦ ‖bochnerFourier f ω‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (hf.memLp_bochnerFourier_two hf₂).aestronglyMeasurable).mp
      (hf.memLp_bochnerFourier_two hf₂)
  have hfreq_lim : Tendsto (fun n : ℕ ↦
      Real.sqrt (∫ ω in (Set.Icc (-(n : ℝ)) (n : ℝ))ᶜ, ‖bochnerFourier f ω‖ ^ 2))
      atTop (nhds 0) := by
    have h1 := Real.continuous_sqrt.continuousAt.tendsto.comp (tendsto_setIntegral_compl_Icc hFf_sq)
    rw [Real.sqrt_zero] at h1
    exact h1
  obtain ⟨Nω, hNω⟩ :=
    Filter.eventually_atTop.mp ((Metric.tendsto_nhds.mp hfreq_lim) (ε / 10) (by positivity))
  let Ω₀ : ℝ := (Nω : ℝ)
  let Eω₀ : Set ℝ := Set.Icc (-Ω₀) Ω₀
  have hΩ₀_nn : 0 ≤ Ω₀ := Nat.cast_nonneg _
  have hEω₀_cpt : IsCompact Eω₀ := isCompact_Icc
  have htailFreq_lt : Real.sqrt (∫ ω in Eω₀ᶜ, ‖bochnerFourier f ω‖ ^ 2) < ε / 10 := by
    have h := hNω Nω le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] at h
  have htrans_lim : Tendsto (fun B : ℕ ↦
      (2 * Real.pi * waveletAdmissibilityConst ψ)⁻¹ *
        ∫ a in Ea₀, (|a| * (a ^ 2)⁻¹ * ∫ t : ℝ, ‖ψ t‖) *
          Real.sqrt (∫ b in (Set.Icc (-(B : ℝ)) (B : ℝ))ᶜ,
            ‖bochnerFourierInv (cwtTruncSpecKernel ψ f Eω₀ a) b‖ ^ 2))
      atTop (nhds 0) := by
    have h1 :=
      (tendsto_const_nhds (x := (2 * Real.pi * waveletAdmissibilityConst ψ)⁻¹)).mul
        (tendsto_trans_tail_integral hf hψ hEa₀_cpt hEa₀_ne hEω₀_cpt)
    rw [mul_zero] at h1
    exact h1
  obtain ⟨Nb, hNb⟩ :=
    Filter.eventually_atTop.mp ((Metric.tendsto_nhds.mp htrans_lim) (ε / 10) (by positivity))
  let B₀ : ℝ := (Nb : ℝ)
  let Eb₀ : Set ℝ := Set.Icc (-B₀) B₀
  have hB₀_nn : 0 ≤ B₀ := Nat.cast_nonneg _
  have hEb₀_cpt : IsCompact Eb₀ := isCompact_Icc
  have htailTrans_lt : (2 * Real.pi * waveletAdmissibilityConst ψ)⁻¹ *
      ∫ a in Ea₀, (|a| * (a ^ 2)⁻¹ * ∫ t : ℝ, ‖ψ t‖) *
        Real.sqrt (∫ b in Eb₀ᶜ,
          ‖bochnerFourierInv (cwtTruncSpecKernel ψ f Eω₀ a) b‖ ^ 2) < ε / 10 := by
    have h := hNb Nb le_rfl
    have hnn : 0 ≤ (2 * Real.pi * waveletAdmissibilityConst ψ)⁻¹ *
        ∫ a in Ea₀, (|a| * (a ^ 2)⁻¹ * ∫ t : ℝ, ‖ψ t‖) *
          Real.sqrt (∫ b in Eb₀ᶜ,
            ‖bochnerFourierInv (cwtTruncSpecKernel ψ f Eω₀ a) b‖ ^ 2) :=
      mul_nonneg (inv_nonneg.mpr h2piC_pos.le)
        (setIntegral_nonneg_of_ae (.of_forall fun _ ↦
          mul_nonneg (by positivity) (Real.sqrt_nonneg _)))
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h
  have hbox_err : ‖hf₂.toLp f - cwtBoxReconstruct ψ f Ea₀ Eb₀ Eω₀‖ < 3 * (ε / 10) :=
    (norm_sub_cwtBoxReconstruct_le hf hf₂ hψ hadm hEa₀_cpt hEa₀_ne hEb₀_cpt hEω₀_cpt).trans_lt
      (by linarith)
  have hA₁_mem : Set.Ioo 0 a₀ ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds ha₀_pos))
  have hprod_mem :
      ((Set.Ioo 0 a₀ ×ˢ Set.Ici a₁ ×ˢ Set.Ici B₀ ×ˢ Set.Iic (-Ω₀) ×ˢ Set.Ici Ω₀) :
        Set (ℝ × ℝ × ℝ × ℝ × ℝ)) ∈
      nhdsWithin (0 : ℝ) (Set.Ioi 0) ×ˢ Filter.atTop ×ˢ Filter.atTop ×ˢ
        Filter.atBot ×ˢ Filter.atTop :=
    prod_mem_prod hA₁_mem (prod_mem_prod (Ici_mem_atTop a₁)
      (prod_mem_prod (Ici_mem_atTop B₀)
        (prod_mem_prod (Iic_mem_atBot (-Ω₀)) (Ici_mem_atTop Ω₀))))
  filter_upwards [hprod_mem] with q hq
  rcases hq with ⟨⟨hA₁_pos, hA₁_lt⟩, hA₂_ge, hB_ge, hΩ₁_le, hΩ₂_ge⟩
  rw [mem_Ici] at hA₂_ge hB_ge hΩ₂_ge
  rw [mem_Iic] at hΩ₁_le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _),
    cwtTruncatedReconstruct_eq_cwtBoxReconstruct]
  let Ea := cwtScaleShell q.1 q.2.1
  let Eb := Set.Icc (-q.2.2.1) q.2.2.1
  let Eω := Set.Icc q.2.2.2.1 q.2.2.2.2
  let Ea_tail : Set ℝ := cwtScaleShell q.1 a₀ ∪ cwtScaleShell a₁ q.2.1
  let Eω_tail : Set ℝ := Set.Icc q.2.2.2.1 (-Ω₀) ∪ Set.Icc Ω₀ q.2.2.2.2
  let Eb_tail : Set ℝ := Set.Icc (-q.2.2.1) (-B₀) ∪ Set.Icc B₀ q.2.2.1
  have hEa_eq : Ea = Ea₀ ∪ Ea_tail := by
    ext a
    simp only [Ea, Ea₀, Ea_tail, mem_union, cwtScaleShell_def, mem_ofPred_eq]
    constructor
    · intro ⟨h1, h2⟩
      rcases le_or_gt a₀ |a| with hlo | hlo
      · rcases le_or_gt |a| a₁ with hhi | hhi
        · exact Or.inl ⟨hlo, hhi⟩
        · exact Or.inr (Or.inr ⟨hhi.le, h2⟩)
      · exact Or.inr (Or.inl ⟨h1, hlo.le⟩)
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨hA₁_lt.le.trans h1, h2.trans hA₂_ge⟩
      · exact ⟨h1, h2.trans (ha₀_le_a₁.trans hA₂_ge)⟩
      · exact ⟨(hA₁_lt.le.trans ha₀_le_a₁).trans h1, h2⟩
  have hEa_tail_ne : ∀ a ∈ Ea_tail, a ≠ 0 := by
    intro a ha h0
    dsimp only [Ea_tail, mem_union, cwtScaleShell_def, mem_ofPred_eq] at ha
    rcases ha with ⟨h1, _⟩ | ⟨h1, _⟩
    · rw [h0, abs_zero] at h1; linarith
    · rw [h0, abs_zero] at h1; linarith
  have hEa_tail_cpt : IsCompact Ea_tail :=
    (isCompact_cwtScaleShell q.1 a₀).union (isCompact_cwtScaleShell a₁ q.2.1)
  have hEa_disj : AEDisjoint volume Ea₀ Ea_tail := by
    have hsub : Ea₀ ∩ Ea_tail ⊆ ({-a₀, a₀, -a₁, a₁} : Set ℝ) := by
      rintro a ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩⟩
      · have heq : |a| = a₀ := le_antisymm hb2 ha1
        rcases eq_or_eq_neg_of_abs_eq heq with rfl | rfl <;> simp
      · have heq : |a| = a₁ := le_antisymm ha2 hb1
        rcases eq_or_eq_neg_of_abs_eq heq with rfl | rfl <;> simp
    rw [AEDisjoint]
    exact measure_mono_null hsub (Set.Finite.measure_zero (by simp) volume)
  have hEa_tail_sub : volume (Ea_tail \ Ea₀ᶜ) = 0 := by
    have heq : Ea_tail \ Ea₀ᶜ = Ea₀ ∩ Ea_tail := by ext a; simp [and_comm]
    rw [heq]; exact hEa_disj
  have hEb_cpt : IsCompact Eb := isCompact_Icc
  have hEω_cpt : IsCompact Eω := isCompact_Icc
  have hEω_eq : Eω = Eω₀ ∪ Eω_tail := by
    ext ω
    simp only [Eω, Eω₀, Eω_tail, mem_union, mem_Icc]
    constructor
    · intro ⟨h1, h2⟩
      rcases le_or_gt (-Ω₀) ω with hlo | hlo
      · rcases le_or_gt ω Ω₀ with hhi | hhi
        · exact Or.inl ⟨hlo, hhi⟩
        · exact Or.inr (Or.inr ⟨hhi.le, h2⟩)
      · exact Or.inr (Or.inl ⟨h1, hlo.le⟩)
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨hΩ₁_le.trans h1, h2.trans hΩ₂_ge⟩
      · exact ⟨h1, h2.trans (by linarith)⟩
      · exact ⟨hΩ₁_le.trans (by linarith), h2⟩
  have hEω_tail_cpt : IsCompact Eω_tail := isCompact_Icc.union isCompact_Icc
  have hEω_disj : AEDisjoint volume Eω₀ Eω_tail := by
    have hsub : Eω₀ ∩ Eω_tail ⊆ ({-Ω₀, Ω₀} : Set ℝ) := by
      rintro ω ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩⟩
      · have : ω = -Ω₀ := le_antisymm hb2 ha1; simp [this]
      · have : ω = Ω₀ := le_antisymm ha2 hb1; simp [this]
    rw [AEDisjoint]
    exact measure_mono_null hsub (Set.Finite.measure_zero (by simp) volume)
  have hEω_tail_sub : volume (Eω_tail \ Eω₀ᶜ) = 0 := by
    have heq : Eω_tail \ Eω₀ᶜ = Eω₀ ∩ Eω_tail := by ext ω; simp [and_comm]
    rw [heq]; exact hEω_disj
  have hEb_eq : Eb = Eb₀ ∪ Eb_tail := by
    ext b
    simp only [Eb, Eb₀, Eb_tail, mem_union, mem_Icc]
    constructor
    · intro ⟨h1, h2⟩
      rcases le_or_gt (-B₀) b with hlo | hlo
      · rcases le_or_gt b B₀ with hhi | hhi
        · exact Or.inl ⟨hlo, hhi⟩
        · exact Or.inr (Or.inr ⟨hhi.le, h2⟩)
      · exact Or.inr (Or.inl ⟨h1, hlo.le⟩)
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨(neg_le_neg hB_ge).trans h1, h2.trans hB_ge⟩
      · exact ⟨h1, h2.trans (by linarith)⟩
      · exact ⟨(neg_le_neg hB_ge).trans (by linarith), h2⟩
  have hEb_tail_cpt : IsCompact Eb_tail := isCompact_Icc.union isCompact_Icc
  have hEb_disj : AEDisjoint volume Eb₀ Eb_tail := by
    have hsub : Eb₀ ∩ Eb_tail ⊆ ({-B₀, B₀} : Set ℝ) := by
      rintro b ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩⟩
      · have : b = -B₀ := le_antisymm hb2 ha1; simp [this]
      · have : b = B₀ := le_antisymm ha2 hb1; simp [this]
    rw [AEDisjoint]
    exact measure_mono_null hsub (Set.Finite.measure_zero (by simp) volume)
  have hEb_tail_sub : volume (Eb_tail \ Eb₀ᶜ) = 0 := by
    have heq : Eb_tail \ Eb₀ᶜ = Eb₀ ∩ Eb_tail := by ext b; simp [and_comm]
    rw [heq]; exact hEb_disj
  have hdecomp : cwtBoxReconstruct ψ f Ea Eb Eω =
      cwtBoxReconstruct ψ f Ea₀ Eb₀ Eω₀ +
        cwtBoxReconstruct ψ f Ea₀ Eb_tail Eω₀ +
        cwtBoxReconstruct ψ f Ea₀ Eb Eω_tail +
        cwtBoxReconstruct ψ f Ea_tail Eb Eω := by
    rw [hEa_eq, cwtBoxReconstruct_union_scale_ae hf hψ hEa_disj hEa₀_cpt hEa₀_ne
      hEa_tail_cpt hEa_tail_ne hEb_cpt hEω_cpt]
    rw [hEω_eq, cwtBoxReconstruct_union_freq_ae hf hψ hEω_disj hEa₀_cpt hEa₀_ne
      hEb_cpt hEω₀_cpt hEω_tail_cpt]
    rw [hEb_eq, cwtBoxReconstruct_union_trans_ae hf hψ hEb_disj hEa₀_cpt hEa₀_ne
      hEb₀_cpt hEb_tail_cpt hEω₀_cpt]
  have htail1 : ‖cwtBoxReconstruct ψ f Ea_tail Eb Eω‖ < ε / 10 :=
    (norm_cwtBoxReconstruct_scale_tail_le hf hf₂ hψ hadm hEa_tail_cpt hEa_tail_ne
      hEb_cpt hEω_cpt hEa_tail_sub).trans_lt htailScale_lt
  have htail2 : ‖cwtBoxReconstruct ψ f Ea₀ Eb Eω_tail‖ < ε / 10 :=
    (norm_cwtBoxReconstruct_freq_tail_le hf hf₂ hψ hadm hEa₀_cpt hEa₀_ne
      hEb_cpt hEω_tail_cpt hEω_tail_sub).trans_lt htailFreq_lt
  have htail3 : ‖cwtBoxReconstruct ψ f Ea₀ Eb_tail Eω₀‖ < ε / 10 := by
    refine (norm_cwtBoxReconstruct_trans_tail_le hf hψ hadm hEa₀_cpt hEa₀_ne
      hEb_tail_cpt hEω₀_cpt).trans_lt (lt_of_le_of_lt ?_ htailTrans_lt)
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr h2piC_pos.le)
    refine setIntegral_mono_on ?_ ?_ hEa₀_cpt.measurableSet fun a _ ↦ ?_
    · have h1 : ContinuousOn (fun a : ℝ ↦ |a| * (a ^ 2)⁻¹ * ∫ t : ℝ, ‖ψ t‖) Ea₀ :=
        ((continuous_abs.continuousOn.div ((continuous_pow 2).continuousOn)
          fun a ha ↦ pow_ne_zero 2 (hEa₀_ne a ha)).congr
          fun _ _ ↦ div_eq_mul_inv _ _).mul continuousOn_const
      have h2 : ContinuousOn (fun a : ℝ ↦
          ∫ b in Eb_tail, ‖bochnerFourierInv (cwtTruncSpecKernel ψ f Eω₀ a) b‖ ^ 2) Ea₀ :=
        continuousOn_real_integral_b_of_joint
          (g := fun a b ↦ ‖bochnerFourierInv (cwtTruncSpecKernel ψ f Eω₀ a) b‖ ^ 2)
          ((continuousOn_bochnerFourierInv_cwtTruncSpecKernel hf hψ hEω₀_cpt).norm.pow 2)
          hEa₀_ne hEb_tail_cpt
      exact (h1.mul (Real.continuous_sqrt.comp_continuousOn h2)).integrableOn_compact hEa₀_cpt
    · have h1 : ContinuousOn (fun a : ℝ ↦ |a| * (a ^ 2)⁻¹ * ∫ t : ℝ, ‖ψ t‖) Ea₀ :=
        ((continuous_abs.continuousOn.div ((continuous_pow 2).continuousOn)
          fun a ha ↦ pow_ne_zero 2 (hEa₀_ne a ha)).congr
          fun _ _ ↦ div_eq_mul_inv _ _).mul continuousOn_const
      exact (h1.mul (Real.continuous_sqrt.comp_continuousOn
        (continuousOn_compl_norm_sq_cwtTruncSpecKernel hf hψ hEa₀_ne hEb₀_cpt
          hEω₀_cpt))).integrableOn_compact hEa₀_cpt
    · refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
      obtain ⟨hK1, hK2⟩ := cwtTruncSpecKernel_integrable_and_memLp hf hψ
        hEω₀_cpt.measurableSet hEω₀_cpt.measure_lt_top a
      have hinv := hK1.memLp_bochnerFourierInv_two hK2
      exact setIntegral_mono_ae_le
        ((memLp_two_iff_integrable_sq_norm hinv.aestronglyMeasurable).mp hinv)
        (fun _ ↦ sq_nonneg _) hEb_tail_sub
  have hsub_eq : hf₂.toLp f - cwtBoxReconstruct ψ f Ea Eb Eω =
      (hf₂.toLp f - cwtBoxReconstruct ψ f Ea₀ Eb₀ Eω₀) -
        cwtBoxReconstruct ψ f Ea₀ Eb_tail Eω₀ -
        cwtBoxReconstruct ψ f Ea₀ Eb Eω_tail -
        cwtBoxReconstruct ψ f Ea_tail Eb Eω := by
    rw [hdecomp]; abel
  calc ‖hf₂.toLp f - cwtBoxReconstruct ψ f Ea Eb Eω‖
      = ‖(hf₂.toLp f - cwtBoxReconstruct ψ f Ea₀ Eb₀ Eω₀) -
          cwtBoxReconstruct ψ f Ea₀ Eb_tail Eω₀ -
          cwtBoxReconstruct ψ f Ea₀ Eb Eω_tail -
          cwtBoxReconstruct ψ f Ea_tail Eb Eω‖ := by rw [hsub_eq]
    _ ≤ ‖hf₂.toLp f - cwtBoxReconstruct ψ f Ea₀ Eb₀ Eω₀‖ +
          ‖cwtBoxReconstruct ψ f Ea₀ Eb_tail Eω₀‖ +
          ‖cwtBoxReconstruct ψ f Ea₀ Eb Eω_tail‖ +
          ‖cwtBoxReconstruct ψ f Ea_tail Eb Eω‖ := by
        calc ‖(hf₂.toLp f - cwtBoxReconstruct ψ f Ea₀ Eb₀ Eω₀) -
                cwtBoxReconstruct ψ f Ea₀ Eb_tail Eω₀ -
                cwtBoxReconstruct ψ f Ea₀ Eb Eω_tail -
                cwtBoxReconstruct ψ f Ea_tail Eb Eω‖
            ≤ ‖(hf₂.toLp f - cwtBoxReconstruct ψ f Ea₀ Eb₀ Eω₀) -
                  cwtBoxReconstruct ψ f Ea₀ Eb_tail Eω₀ -
                  cwtBoxReconstruct ψ f Ea₀ Eb Eω_tail‖ +
                ‖cwtBoxReconstruct ψ f Ea_tail Eb Eω‖ := norm_sub_le _ _
          _ ≤ ‖(hf₂.toLp f - cwtBoxReconstruct ψ f Ea₀ Eb₀ Eω₀) -
                  cwtBoxReconstruct ψ f Ea₀ Eb_tail Eω₀‖ +
                ‖cwtBoxReconstruct ψ f Ea₀ Eb Eω_tail‖ +
                ‖cwtBoxReconstruct ψ f Ea_tail Eb Eω‖ :=
              add_le_add (norm_sub_le _ _) le_rfl
          _ ≤ _ := add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl
    _ < 3 * (ε / 10) + ε / 10 + ε / 10 + ε / 10 :=
        add_lt_add (add_lt_add (add_lt_add hbox_err htail3) htail2) htail1
    _ < ε := by linarith

end MeasureTheory
