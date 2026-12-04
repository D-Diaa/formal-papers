module

public import PaperLib.Analysis.HerzSpace.Basic
public import PaperLib.Analysis.HerzSpace.LocalIntegration
public import PaperLib.Analysis.HerzSpace.MollifierKernel
public import Mathlib.Analysis.Convolution

import PaperLib.Analysis.HerzSpace.Density
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import TauCeti.Analysis.Convolution.Basic

/-!
# Strong Convergence of Smooth Approximate Identities in Herz Spaces

This module proves the well-definedness, Herz space membership, and strong norm convergence of
smooth approximate identities `herzMollifier J ε ⋆ (Ω.indicator f)` in both homogeneous and
inhomogeneous dyadic Herz spaces on an arbitrary open subset `Ω` of a finite-dimensional real
normed space `E` equipped with an additive Haar measure `μ`.

## Main declarations

* `MeasureTheory.MemHomHerz.convolutionExists_mollifier`,
  `MeasureTheory.MemHomHerz.memHomHerz_mollifier`,
  `MeasureTheory.MemHomHerz.tendsto_eHomHerzNorm_mollifier_sub`: well-definedness, membership,
  and strong `eHomHerzNorm` convergence (`ε → 0⁺`) of `herzMollifier J ε ⋆ (Ω.indicator f)` for
  `1 ≤ p < ∞`, `1 ≤ q < ∞`, `-(Module.finrank ℝ E : ℝ) / p.toReal < α`, and
  `HerzLocIntegrableCond (Module.finrank ℝ E) α p q` (handling both `n ≥ 1` and `n = 0`).
* `MeasureTheory.MemInhomHerz.convolutionExists_mollifier`,
  `MeasureTheory.MemInhomHerz.memInhomHerz_mollifier`,
  `MeasureTheory.MemInhomHerz.tendsto_eInhomHerzNorm_mollifier_sub`: unconditional
  well-definedness, membership, and strong `eInhomHerzNorm` convergence (`ε → 0⁺`) of
  `herzMollifier J ε ⋆ (Ω.indicator f)` for all `α : ℝ`, `1 ≤ p < ∞`, and `1 ≤ q < ∞`.
* `MeasureTheory.exists_mollifier_and_memHomHerz_witness`: `[Nontrivial]` non-vacuity witness on
  `ℝ` exhibiting a smooth compactly supported unit mollifier and a nonzero homogeneous/inhomogeneous
  Herz function satisfying all hypotheses of `thm:herz-mollification`.
-/

@[expose] public section

open ContinuousLinearMap Filter MeasureTheory Metric Module Set
open scoped Convolution ENNReal NNReal Topology

namespace MeasureTheory

section Mollification

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
private lemma memHomHerz_indicator_of_memHomHerz_restrict {Ω : Set E} (hΩ : IsOpen Ω)
    {α : ℝ} {p q : ℝ≥0∞} {f : E → F} (hf : MemHomHerz (μ.restrict Ω) α p q f) :
    MemHomHerz μ α p q (Ω.indicator f) := by
  refine ⟨(aestronglyMeasurable_indicator_iff hΩ.measurableSet).mpr hf.1, ?_⟩
  rw [eHomHerzNorm_indicator_eq_restrict μ α p q hΩ.measurableSet f]
  exact hf.2

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
private lemma memInhomHerz_indicator_of_memInhomHerz_restrict {Ω : Set E} (hΩ : IsOpen Ω)
    {α : ℝ} {p q : ℝ≥0∞} {f : E → F} (hf : MemInhomHerz (μ.restrict Ω) α p q f) :
    MemInhomHerz μ α p q (Ω.indicator f) := by
  refine ⟨(aestronglyMeasurable_indicator_iff hΩ.measurableSet).mpr hf.1, ?_⟩
  rw [eInhomHerzNorm_indicator_eq_restrict μ α p q hΩ.measurableSet f]
  exact hf.2

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
private lemma eHomHerzNorm_restrict_le {Ω : Set E} {α : ℝ} {p q : ℝ≥0∞} (g : E → F) :
    eHomHerzNorm (μ.restrict Ω) α p q g ≤ eHomHerzNorm μ α p q g :=
  eFamLpNorm_mono fun _ ↦ mul_le_mul_right
    (eLpNorm_mono_measure g (Measure.restrict_mono_measure Measure.restrict_le_self _)) _

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
private lemma eInhomHerzNorm_restrict_le {Ω : Set E} {α : ℝ} {p q : ℝ≥0∞} (g : E → F) :
    eInhomHerzNorm (μ.restrict Ω) α p q g ≤ eInhomHerzNorm μ α p q g :=
  add_le_add
    (eLpNorm_mono_measure g (Measure.restrict_mono_measure Measure.restrict_le_self _))
    (eFamLpNorm_mono fun _ ↦ mul_le_mul_right
      (eLpNorm_mono_measure g (Measure.restrict_mono_measure Measure.restrict_le_self _)) _)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
private lemma memHomHerz_restrict_of_memHomHerz {Ω : Set E} {α : ℝ} {p q : ℝ≥0∞} {g : E → F}
    (hg : MemHomHerz μ α p q g) : MemHomHerz (μ.restrict Ω) α p q g :=
  ⟨hg.1.restrict, (eHomHerzNorm_restrict_le (Ω := Ω) g).trans_lt hg.2⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
private lemma memInhomHerz_restrict_of_memInhomHerz {Ω : Set E} {α : ℝ} {p q : ℝ≥0∞} {g : E → F}
    (hg : MemInhomHerz μ α p q g) : MemInhomHerz (μ.restrict Ω) α p q g :=
  ⟨hg.1.restrict, (eInhomHerzNorm_restrict_le (Ω := Ω) g).trans_lt hg.2⟩

private lemma herzMollifier_convolution_sub_eq_restrict [NormedSpace ℝ F]
    {Ω : Set E} {J : E → ℝ} (hJ_cont : Continuous J)
    (hJ_cpt : HasCompactSupport J) {ε : ℝ} (hε : 0 < ε) {f g : E → F}
    (hf_loc : LocallyIntegrable (Ω.indicator f) μ) (hg_cont : Continuous g)
    (hg_supp : tsupport g ⊆ Ω) :
    ∀ x : E, (herzMollifier J ε ⋆[lsmul ℝ ℝ, μ] (Ω.indicator f)) x -
        (herzMollifier J ε ⋆[lsmul ℝ ℝ, μ] g) x =
      (herzMollifier J ε ⋆[lsmul ℝ ℝ, μ] (Ω.indicator (f - g))) x := by
  intro x
  have hϕ_cont : Continuous (herzMollifier J ε) := hJ_cont.herzMollifier ε
  have hϕ_cpt : HasCompactSupport (herzMollifier J ε) := hJ_cpt.herzMollifier hε
  have hf_ex : ConvolutionExistsAt (herzMollifier J ε) (Ω.indicator f) x (lsmul ℝ ℝ) μ :=
    hϕ_cpt.convolutionExists_left (lsmul ℝ ℝ) hϕ_cont hf_loc x
  have hg_ex : ConvolutionExistsAt (herzMollifier J ε) g x (lsmul ℝ ℝ) μ :=
    hϕ_cpt.convolutionExists_left (lsmul ℝ ℝ) hϕ_cont hg_cont.locallyIntegrable x
  have hind : Ω.indicator (f - g) = Ω.indicator f - g := by
    ext y; by_cases hy : y ∈ Ω
    · simp [hy]
    · have hyg : g y = 0 := image_eq_zero_of_notMem_tsupport (fun hyt ↦ hy (hg_supp hyt))
      simp [hy, hyg]
  rw [hind]
  simp only [convolution_def]
  rw [← integral_sub hf_ex.integrable hg_ex.integrable]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only; rw [lsmul_apply, lsmul_apply, lsmul_apply, Pi.sub_apply, smul_sub]

private lemma tendsto_herzMollifier_sub_norm_unif [NormedSpace ℝ F] [CompleteSpace F]
    {J : E → ℝ} (hJ_cont : Continuous J) (hJ_cpt : HasCompactSupport J)
    (hJ_supp : tsupport J ⊆ Metric.closedBall 0 1) (hJ_nonneg : ∀ x, 0 ≤ J x)
    (hJ_int : ∫ x, J x ∂μ = 1) {g : E → F} (hg_cont : Continuous g)
    (hg_cpt : HasCompactSupport g) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ x : E, ‖(herzMollifier J ε ⋆[lsmul ℝ ℝ, μ] g - g) x‖ ≤ r := by
  have hg_uc : UniformContinuous g := hg_cpt.uniformContinuous_of_continuous hg_cont
  rw [Metric.uniformContinuous_iff] at hg_uc
  obtain ⟨δ, hδ_pos, hδ⟩ := hg_uc r hr
  filter_upwards [Ioo_mem_nhdsGT hδ_pos] with ε hε x
  have hε_pos : 0 < ε := hε.1
  have hεδ : ε < δ := hε.2
  have hϕ_int : Integrable (herzMollifier J ε) μ :=
    (hJ_cont.herzMollifier ε).integrable_of_hasCompactSupport (hJ_cpt.herzMollifier hε_pos)
  have hϕ_eq : ∫ t, herzMollifier J ε t ∂μ = 1 := integral_herzMollifier_eq_one hJ_int hε_pos
  have hint_g : Integrable (fun t ↦ herzMollifier J ε t • g (x - t)) μ :=
    ((hJ_cont.herzMollifier ε).smul
      (hg_cont.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      (hJ_cpt.herzMollifier hε_pos).smul_right
  have hint_gx : Integrable (fun t ↦ herzMollifier J ε t • g x) μ := hϕ_int.smul_const (g x)
  have hdiff_eq : (herzMollifier J ε ⋆[lsmul ℝ ℝ, μ] g - g) x =
      ∫ t, herzMollifier J ε t • (g (x - t) - g x) ∂μ := by
    have hconst : g x = ∫ t, herzMollifier J ε t • g x ∂μ := by
      rw [integral_smul_const, hϕ_eq, one_smul]
    simp only [Pi.sub_apply, convolution_def, lsmul_apply]
    conv_lhs => rw [hconst]
    rw [← integral_sub hint_g hint_gx]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only; rw [smul_sub]
  rw [hdiff_eq]
  calc ‖∫ t, herzMollifier J ε t • (g (x - t) - g x) ∂μ‖
    _ ≤ ∫ t, ‖herzMollifier J ε t • (g (x - t) - g x)‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ t, herzMollifier J ε t * r ∂μ := by
        refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
          (hϕ_int.mul_const r) (.of_forall fun t ↦ ?_)
        dsimp only
        rw [norm_smul, Real.norm_of_nonneg (herzMollifier_nonneg hJ_nonneg hε_pos t)]
        by_cases ht : t ∈ tsupport (herzMollifier J ε)
        · have ht_ball : ‖t‖ ≤ ε := by
            have := tsupport_herzMollifier_subset hJ_supp hε_pos ht
            rwa [Metric.mem_closedBall, dist_zero_right] at this
          have hdist : dist (x - t) x < δ := by
            simpa [dist_eq_norm] using ht_ball.trans_lt hεδ
          have hgr : ‖g (x - t) - g x‖ < r := by simpa [dist_eq_norm] using hδ hdist
          exact mul_le_mul_of_nonneg_left hgr.le (herzMollifier_nonneg hJ_nonneg hε_pos t)
        · have h0 : herzMollifier J ε t = 0 := image_eq_zero_of_notMem_tsupport ht
          simp only [h0, zero_mul, le_refl]
    _ = r := by rw [integral_mul_const, hϕ_eq, one_mul]

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
private lemma tsupport_herzMollifier_conv_sub_subset [NormedSpace ℝ F] {J : E → ℝ}
    (hJ_supp : tsupport J ⊆ Metric.closedBall 0 1) {g : E → F} {R : ℝ}
    (hg_supp : tsupport g ⊆ Metric.closedBall 0 R) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    tsupport (herzMollifier J ε ⋆[lsmul ℝ ℝ, μ] g - g) ⊆ Metric.closedBall 0 (R + 1) := by
  refine closure_minimal (fun x hx ↦ ?_) isClosed_closedBall
  by_contra hx_not
  have hx_norm : R + 1 < ‖x‖ := by
    simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hx_not
  have hgx : g x = 0 := image_eq_zero_of_notMem_tsupport fun hxt ↦ by
    have hxR := hg_supp hxt
    rw [Metric.mem_closedBall, dist_zero_right] at hxR
    linarith
  have hconvx : (herzMollifier J ε ⋆[lsmul ℝ ℝ, μ] g) x = 0 := by
    rw [convolution_def]
    have hzero : (fun t ↦ (lsmul ℝ ℝ) (herzMollifier J ε t) (g (x - t))) = fun _ ↦ 0 := by
      ext t
      by_cases ht : t ∈ tsupport (herzMollifier J ε)
      · have ht_ball : ‖t‖ ≤ ε := by
          have := tsupport_herzMollifier_subset hJ_supp hε ht
          rwa [Metric.mem_closedBall, dist_zero_right] at this
        have hgt : g (x - t) = 0 := image_eq_zero_of_notMem_tsupport fun hxt ↦ by
          have h1 := hg_supp hxt
          rw [Metric.mem_closedBall, dist_zero_right] at h1
          have htri := norm_sub_norm_le x t
          linarith [ht_ball, hε1, hx_norm, h1, htri]
        rw [lsmul_apply, hgt, smul_zero]
      · rw [lsmul_apply, image_eq_zero_of_notMem_tsupport ht, zero_smul]
    rw [hzero, integral_zero]
  exact hx (by simp [hconvx, hgx])

omit [MeasurableSpace E] [BorelSpace E] in
private lemma exists_continuous_one_on_closedBall (R : ℝ) :
    ∃ χ : E → ℝ, Continuous χ ∧ HasCompactSupport χ ∧
      ∀ x ∈ Metric.closedBall (0 : E) R, χ x = 1 := by
  obtain ⟨ψ, hψ_out, hψ_in, _⟩ := exists_continuous_zero_one_of_isClosed
    (Metric.isOpen_ball (x := (0 : E)) (ε := R + 1)).isClosed_compl
    (Metric.isClosed_closedBall (x := (0 : E)) (ε := R))
    (Set.disjoint_compl_left_iff_subset.mpr
      (Metric.closedBall_subset_ball (lt_add_one R)))
  have hψ_cpt : HasCompactSupport ψ := by
    refine (isCompact_closedBall (0 : E) (R + 1)).of_isClosed_subset isClosed_closure
      (closure_minimal (fun x hx ↦ ?_) Metric.isClosed_closedBall)
    by_contra hx_not
    have hx_c : x ∈ (Metric.ball (0 : E) (R + 1))ᶜ := fun hxb ↦
      hx_not (Metric.ball_subset_closedBall hxb)
    exact hx (hψ_out hx_c)
  exact ⟨ψ, ψ.continuous, hψ_cpt, fun x hx ↦ hψ_in hx⟩

private lemma exists_pos_mul_lt_ennreal {L η : ℝ≥0∞} (hL : L < ∞) (hη : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r * L < η := by
  have hdiv : 0 < η / (L + 1) :=
    ENNReal.div_pos hη.ne' (ENNReal.add_ne_top.mpr ⟨hL.ne, by simp⟩)
  obtain ⟨r, _, hr_pos, hr_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp (lt_min hdiv zero_lt_one)
  have hr0 : 0 < r := by
    by_contra hnot; push Not at hnot
    rw [ENNReal.ofReal_of_nonpos hnot] at hr_pos
    exact (lt_irrefl 0) hr_pos
  refine ⟨r, hr0, ?_⟩
  have hL1_ne : L + 1 ≠ 0 := by simp
  have hL1_top : L + 1 ≠ ∞ := ENNReal.add_ne_top.mpr ⟨hL.ne, by simp⟩
  calc ENNReal.ofReal r * L
    _ ≤ ENNReal.ofReal r * (L + 1) := mul_le_mul_right le_self_add _
    _ = (L + 1) * ENNReal.ofReal r := mul_comm _ _
    _ < (L + 1) * (η / (L + 1)) :=
        ENNReal.mul_lt_mul_right hL1_ne hL1_top (hr_lt.trans_le (min_le_left _ _))
    _ ≤ η := ENNReal.mul_div_le

private lemma tendsto_eHomHerzNorm_herzMollifier_sub_of_continuous [NormedSpace ℝ F]
    [CompleteSpace F] {Ω : Set E} {α : ℝ} {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 0 < q)
    (hα : -(Module.finrank ℝ E : ℝ) / p.toReal < α)
    {J : E → ℝ} (hJ_cont : Continuous J) (hJ_cpt : HasCompactSupport J)
    (hJ_supp : tsupport J ⊆ Metric.closedBall 0 1) (hJ_nonneg : ∀ x, 0 ≤ J x)
    (hJ_int : ∫ x, J x ∂μ = 1) {g : E → F} (hg_cont : Continuous g)
    (hg_cpt : HasCompactSupport g) :
    Tendsto (fun ε : ℝ ↦ eHomHerzNorm (μ.restrict Ω) α p q
        (herzMollifier J ε ⋆[lsmul ℝ ℝ, μ] g - g))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨R, hR⟩ := hg_cpt.isCompact.isBounded.subset_closedBall (0 : E)
  let R₁ : ℝ := max R 1
  have hR₁_pos : 0 < R₁ := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hKM : tsupport g ⊆ Metric.closedBall 0 R₁ :=
    hR.trans (Metric.closedBall_subset_closedBall (le_max_left R 1))
  obtain ⟨χ, hχ_cont, hχ_cpt, hχ_one⟩ :=
    exists_continuous_one_on_closedBall (E := E) (R₁ + 1)
  have hχ_mem : MemHomHerz (μ.restrict Ω) α p q χ :=
    memHomHerz_of_hasCompactSupport_continuous (μ := μ) hp hq hα hχ_cont hχ_cpt
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  obtain ⟨r, hr_pos, hr_lt⟩ := exists_pos_mul_lt_ennreal hχ_mem.eHomHerzNorm_lt_top hη
  have h_unif := tendsto_herzMollifier_sub_norm_unif hJ_cont hJ_cpt hJ_supp hJ_nonneg hJ_int
    hg_cont hg_cpt hr_pos
  filter_upwards [h_unif, Ioo_mem_nhdsGT zero_lt_one] with ε hpt hε1
  have hsupp := tsupport_herzMollifier_conv_sub_subset (μ := μ) hJ_supp hKM hε1.1 hε1.2
  have hconv_cont : Continuous (herzMollifier J ε ⋆[lsmul ℝ ℝ, μ] g) :=
    (hJ_cpt.herzMollifier hε1.1).continuous_convolution_left (lsmul ℝ ℝ)
      (hJ_cont.herzMollifier ε) hg_cont.locallyIntegrable
  have haesm : AEStronglyMeasurable (herzMollifier J ε ⋆[lsmul ℝ ℝ, μ] g - g) (μ.restrict Ω) :=
    (hconv_cont.sub hg_cont).aestronglyMeasurable.restrict
  have h_mono : eHomHerzNorm (μ.restrict Ω) α p q (herzMollifier J ε ⋆[lsmul ℝ ℝ, μ] g - g) ≤
      eHomHerzNorm (μ.restrict Ω) α p q (fun x ↦ r * χ x) := by
    refine eHomHerzNorm_mono_ae haesm (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Metric.closedBall (0 : E) (R₁ + 1)
    · rw [← ofReal_norm, ← ofReal_norm, Real.norm_of_nonneg (mul_nonneg hr_pos.le
          (by rw [hχ_one x hx]; exact zero_le_one))]
      have h1 : ‖(herzMollifier J ε ⋆[lsmul ℝ ℝ, μ] g - g) x‖ ≤ r * χ x := by
        rw [hχ_one x hx, mul_one]; exact hpt x
      exact ENNReal.ofReal_le_ofReal h1
    · have h0 : (herzMollifier J ε ⋆[lsmul ℝ ℝ, μ] g - g) x = 0 :=
        image_eq_zero_of_notMem_tsupport fun hxt ↦ hx (hsupp hxt)
      simp [h0]
  have h_scale : eHomHerzNorm (μ.restrict Ω) α p q (fun x ↦ r * χ x) ≤
      ENNReal.ofReal r * eHomHerzNorm (μ.restrict Ω) α p q χ := by
    have hsm : (fun x : E ↦ r * χ x) = r • χ := rfl
    rw [hsm, eHomHerzNorm_const_smul, Real.eNorm_of_nonneg hr_pos.le]
  exact ((h_mono.trans h_scale).trans_lt hr_lt).le

private lemma tendsto_eInhomHerzNorm_herzMollifier_sub_of_continuous [NormedSpace ℝ F]
    [CompleteSpace F] {Ω : Set E} {α : ℝ} {p q : ℝ≥0∞} (hq : 0 < q)
    {J : E → ℝ} (hJ_cont : Continuous J) (hJ_cpt : HasCompactSupport J)
    (hJ_supp : tsupport J ⊆ Metric.closedBall 0 1) (hJ_nonneg : ∀ x, 0 ≤ J x)
    (hJ_int : ∫ x, J x ∂μ = 1) {g : E → F} (hg_cont : Continuous g)
    (hg_cpt : HasCompactSupport g) :
    Tendsto (fun ε : ℝ ↦ eInhomHerzNorm (μ.restrict Ω) α p q
        (herzMollifier J ε ⋆[lsmul ℝ ℝ, μ] g - g))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨R, hR⟩ := hg_cpt.isCompact.isBounded.subset_closedBall (0 : E)
  let R₁ : ℝ := max R 1
  have hKM : tsupport g ⊆ Metric.closedBall 0 R₁ :=
    hR.trans (Metric.closedBall_subset_closedBall (le_max_left R 1))
  obtain ⟨χ, hχ_cont, hχ_cpt, hχ_one⟩ :=
    exists_continuous_one_on_closedBall (E := E) (R₁ + 1)
  have hχ_mem : MemInhomHerz (μ.restrict Ω) α p q χ :=
    memInhomHerz_of_hasCompactSupport_continuous (μ := μ) hq hχ_cont hχ_cpt
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  obtain ⟨r, hr_pos, hr_lt⟩ := exists_pos_mul_lt_ennreal hχ_mem.eInhomHerzNorm_lt_top hη
  have h_unif := tendsto_herzMollifier_sub_norm_unif hJ_cont hJ_cpt hJ_supp hJ_nonneg hJ_int
    hg_cont hg_cpt hr_pos
  filter_upwards [h_unif, Ioo_mem_nhdsGT zero_lt_one] with ε hpt hε1
  have hsupp := tsupport_herzMollifier_conv_sub_subset (μ := μ) hJ_supp hKM hε1.1 hε1.2
  have hconv_cont : Continuous (herzMollifier J ε ⋆[lsmul ℝ ℝ, μ] g) :=
    (hJ_cpt.herzMollifier hε1.1).continuous_convolution_left (lsmul ℝ ℝ)
      (hJ_cont.herzMollifier ε) hg_cont.locallyIntegrable
  have haesm : AEStronglyMeasurable (herzMollifier J ε ⋆[lsmul ℝ ℝ, μ] g - g) (μ.restrict Ω) :=
    (hconv_cont.sub hg_cont).aestronglyMeasurable.restrict
  have h_mono : eInhomHerzNorm (μ.restrict Ω) α p q (herzMollifier J ε ⋆[lsmul ℝ ℝ, μ] g - g) ≤
      eInhomHerzNorm (μ.restrict Ω) α p q (fun x ↦ r * χ x) := by
    refine eInhomHerzNorm_mono_ae haesm (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Metric.closedBall (0 : E) (R₁ + 1)
    · rw [← ofReal_norm, ← ofReal_norm, Real.norm_of_nonneg (mul_nonneg hr_pos.le
          (by rw [hχ_one x hx]; exact zero_le_one))]
      have h1 : ‖(herzMollifier J ε ⋆[lsmul ℝ ℝ, μ] g - g) x‖ ≤ r * χ x := by
        rw [hχ_one x hx, mul_one]; exact hpt x
      exact ENNReal.ofReal_le_ofReal h1
    · have h0 : (herzMollifier J ε ⋆[lsmul ℝ ℝ, μ] g - g) x = 0 :=
        image_eq_zero_of_notMem_tsupport fun hxt ↦ hx (hsupp hxt)
      simp [h0]
  have h_scale : eInhomHerzNorm (μ.restrict Ω) α p q (fun x ↦ r * χ x) ≤
      ENNReal.ofReal r * eInhomHerzNorm (μ.restrict Ω) α p q χ := by
    have hsm : (fun x : E ↦ r * χ x) = r • χ := rfl
    rw [hsm, eInhomHerzNorm_const_smul hq.ne', Real.eNorm_of_nonneg hr_pos.le]
  exact ((h_mono.trans h_scale).trans_lt hr_lt).le

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
private lemma herzMollifier_eq_self_of_subsingleton [NormedSpace ℝ F] [CompleteSpace F]
    (hE : Subsingleton E) {Ω : Set E} {J : E → ℝ} (hJ_int : ∫ x, J x ∂μ = 1)
    {ε : ℝ} (f : E → F) :
    herzMollifier J ε ⋆[lsmul ℝ ℝ, μ] (Ω.indicator f) = Ω.indicator f := by
  have hJ0 : J 0 * (μ {0}).toReal = 1 := by
    have huniv : (Set.univ : Set E) = {0} := by
      ext x; simp [Subsingleton.elim x 0]
    have hint : ∫ x, J x ∂μ = J 0 * (μ {0}).toReal := by
      have hconst : J = fun _ ↦ J 0 := funext fun x ↦ by rw [Subsingleton.elim x 0]
      rw [hconst, integral_const, huniv, Measure.real_def, smul_eq_mul, mul_comm]
    linarith
  have hn0 : Module.finrank ℝ E = 0 := Module.finrank_zero_of_subsingleton
  have hm0 : herzMollifier J ε 0 = J 0 := by
    rw [herzMollifier_apply, hn0, pow_zero, one_mul, smul_zero]
  ext x
  have hx0 : x = 0 := Subsingleton.elim x 0
  rw [convolution_def]
  have hconst : (fun t ↦ (lsmul ℝ ℝ) (herzMollifier J ε t) (Ω.indicator f (x - t))) =
      fun _ ↦ J 0 • Ω.indicator f 0 := by
    ext t
    rw [Subsingleton.elim t 0, Subsingleton.elim (x - 0) 0, lsmul_apply, hm0]
  rw [hconst, integral_const]
  have huniv : (Set.univ : Set E) = {0} := by ext y; simp [Subsingleton.elim y 0]
  rw [huniv, Measure.real_def, smul_smul, mul_comm, hJ0, one_smul, hx0]

omit [BorelSpace E] in
private lemma eHomHerzNorm_eq_zero_of_not_finrank_pos {ν : Measure E} {α : ℝ} {p q : ℝ≥0∞}
    (hn : ¬ 1 ≤ Module.finrank ℝ E) (f : E → F) :
    eHomHerzNorm ν α p q f = 0 := by
  have hE : Subsingleton E :=
    (Module.finrank_zero_iff (R := ℝ) (M := E)).mp (Nat.eq_zero_of_not_pos (by omega))
  rw [eHomHerzNorm_eq_eFamLpNorm]
  have hsh (k : ℤ) : herzShell E k = ∅ := by
    ext x; simp only [mem_herzShell_iff, mem_empty_iff_false, iff_false, not_and]
    have hx0 : x = 0 := Subsingleton.elim x 0
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (k - 1) := zpow_pos two_pos _
    intro hle; rw [hx0, dist_self] at hle; exact absurd hle (not_le_of_gt hpos)
  have hz : (fun k : ℤ ↦ ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) *
      eLpNorm f p (ν.restrict (herzShell E k))) = 0 := by
    ext k; simp [hsh k]
  rw [hz, eFamLpNorm_eq_eLpNorm_count]
  exact eLpNorm_zero

/-- Well-definedness everywhere on `E` of the mollified convolution
`herzMollifier J ε ⋆ (Ω.indicator f)` for `f ∈ MemHomHerz (μ.restrict Ω) α p q`, when
`1 ≤ p ≤ ∞`, `0 < q ≤ ∞`, and `HerzLocIntegrableCond (Module.finrank ℝ E) α p q`. -/
theorem MemHomHerz.convolutionExists_mollifier [NormedSpace ℝ F] {Ω : Set E} (hΩ : IsOpen Ω)
    {α : ℝ} {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 0 < q)
    (hα_hi : HerzLocIntegrableCond (Module.finrank ℝ E) α p q)
    {J : E → ℝ} (hJ_cont : Continuous J) (hJ_cpt : HasCompactSupport J)
    {ε : ℝ} (hε : 0 < ε) {f : E → F} (hf : MemHomHerz (μ.restrict Ω) α p q f) :
    ConvolutionExists (herzMollifier J ε) (Ω.indicator f) (lsmul ℝ ℝ) μ := by
  have hloc : LocallyIntegrable (Ω.indicator f) μ := by
    by_cases hn : 1 ≤ Module.finrank ℝ E
    · exact (memHomHerz_indicator_of_memHomHerz_restrict hΩ hf).locallyIntegrable hn hp hq hα_hi
    · have hE : Subsingleton E :=
        (Module.finrank_zero_iff (R := ℝ) (M := E)).mp (Nat.eq_zero_of_not_pos (by omega))
      have huniv : (Set.univ : Set E) = {0} := by ext x; simp [Subsingleton.elim x 0]
      have hfin : IsFiniteMeasure μ := ⟨by rw [huniv]; exact measure_singleton_lt_top⟩
      have heq : Ω.indicator f = fun _ : E ↦ Ω.indicator f 0 :=
        funext fun x ↦ by rw [Subsingleton.elim x 0]
      rw [heq]
      exact (integrable_const (Ω.indicator f 0)).locallyIntegrable
  exact (hJ_cpt.herzMollifier hε).convolutionExists_left (lsmul ℝ ℝ) (hJ_cont.herzMollifier ε) hloc

/-- Membership of the mollified function `herzMollifier J ε ⋆ (Ω.indicator f)` in
`MemHomHerz (μ.restrict Ω) α p q` for all `0 < ε` when `1 ≤ p ≤ ∞`, `1 ≤ q ≤ ∞`,
`-(finrank ℝ E : ℝ) / p.toReal < α`, and `HerzLocIntegrableCond (finrank ℝ E) α p q`. -/
theorem MemHomHerz.memHomHerz_mollifier [NormedSpace ℝ F] [CompleteSpace F] {Ω : Set E}
    (hΩ : IsOpen Ω) {α : ℝ} {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hα_lo : -(Module.finrank ℝ E : ℝ) / p.toReal < α)
    (hα_hi : HerzLocIntegrableCond (Module.finrank ℝ E) α p q)
    {J : E → ℝ} (hJ_cont : Continuous J) (hJ_cpt : HasCompactSupport J)
    (hJ_supp : tsupport J ⊆ Metric.closedBall 0 1) (hJ_nonneg : ∀ x, 0 ≤ J x)
    (hJ_int : ∫ x, J x ∂μ = 1) {ε : ℝ} (hε : 0 < ε)
    {f : E → F} (hf : MemHomHerz (μ.restrict Ω) α p q f) :
    MemHomHerz (μ.restrict Ω) α p q (herzMollifier J ε ⋆[lsmul ℝ ℝ, μ] (Ω.indicator f)) := by
  have h_ind := memHomHerz_indicator_of_memHomHerz_restrict hΩ hf
  have hmeas_conv : AEStronglyMeasurable (herzMollifier J ε ⋆[lsmul ℝ ℝ, μ] (Ω.indicator f)) μ :=
    (hJ_cont.herzMollifier ε).aestronglyMeasurable.convolution (lsmul ℝ ℝ) h_ind.1
  by_cases hn : 1 ≤ Module.finrank ℝ E
  · obtain ⟨C, hC⟩ := eHomHerzNorm_mollifier_le (μ := μ) (F := F) hn hp hq hα_lo hα_hi
      hJ_cont hJ_cpt hJ_supp hJ_nonneg hJ_int
    have hbd := hC hε h_ind.1
    refine ⟨hmeas_conv.restrict, (eHomHerzNorm_restrict_le _).trans_lt ?_⟩
    exact hbd.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top h_ind.2)
  · have hE : Subsingleton E :=
      (Module.finrank_zero_iff (R := ℝ) (M := E)).mp (Nat.eq_zero_of_not_pos (by omega))
    rw [herzMollifier_eq_self_of_subsingleton hE hJ_int f]
    exact memHomHerz_restrict_of_memHomHerz h_ind

/-- Strong convergence of smooth approximate identities in homogeneous Herz spaces on an open set
`Ω`: for `1 ≤ p < ∞`, `1 ≤ q < ∞`, `-(Module.finrank ℝ E : ℝ) / p.toReal < α`, and
`HerzLocIntegrableCond (Module.finrank ℝ E) α p q`,
`eHomHerzNorm (μ.restrict Ω) α p q (herzMollifier J ε ⋆ (Ω.indicator f) - f) → 0` as `ε → 0⁺`. -/
theorem MemHomHerz.tendsto_eHomHerzNorm_mollifier_sub [NormedSpace ℝ F] [CompleteSpace F]
    {Ω : Set E} (hΩ : IsOpen Ω) {α : ℝ} {p q : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    (hq : 1 ≤ q) (hq_top : q ≠ ∞)
    (hα_lo : -(Module.finrank ℝ E : ℝ) / p.toReal < α)
    (hα_hi : HerzLocIntegrableCond (Module.finrank ℝ E) α p q)
    {J : E → ℝ} (hJ_cont : Continuous J) (hJ_cpt : HasCompactSupport J)
    (hJ_supp : tsupport J ⊆ Metric.closedBall 0 1) (hJ_nonneg : ∀ x, 0 ≤ J x)
    (hJ_int : ∫ x, J x ∂μ = 1) {f : E → F} (hf : MemHomHerz (μ.restrict Ω) α p q f) :
    Tendsto (fun ε : ℝ ↦
        eHomHerzNorm (μ.restrict Ω) α p q
          (herzMollifier J ε ⋆[lsmul ℝ ℝ, μ] (Ω.indicator f) - f))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  by_cases hn : 1 ≤ Module.finrank ℝ E
  · have h_ind := memHomHerz_indicator_of_memHomHerz_restrict hΩ hf
    have hf_loc : LocallyIntegrable (Ω.indicator f) μ :=
      h_ind.locallyIntegrable hn hp (zero_lt_one.trans_le hq) hα_hi
    obtain ⟨C, hC⟩ := eHomHerzNorm_mollifier_le (μ := μ) (F := F) hn hp hq hα_lo hα_hi
      hJ_cont hJ_cpt hJ_supp hJ_nonneg hJ_int
    rw [ENNReal.tendsto_nhds_zero]
    intro δ hδ
    let δ3 : ℝ≥0∞ := δ / 3
    have hδ3 : δ3 ≠ 0 := ENNReal.div_ne_zero.mpr ⟨hδ.ne', by simp⟩
    let η : ℝ≥0∞ := δ3 / ((C : ℝ≥0∞) + 1)
    have hη : η ≠ 0 := ENNReal.div_ne_zero.mpr ⟨hδ3, by simp⟩
    have hη_le_δ3 : η ≤ δ3 :=
      ENNReal.div_le_of_le_mul (le_mul_of_one_le_right zero_le le_add_self)
    obtain ⟨g, hg_cont, hg_cpt, hg_supp, hg_err⟩ :=
      hf.exists_continuous_hasCompactSupport_norm_sub_lt hΩ hp hp_top hq hq_top hη
    have hg_conv := tendsto_eHomHerzNorm_herzMollifier_sub_of_continuous (Ω := Ω) hp
      (zero_lt_one.trans_le hq) hα_lo hJ_cont hJ_cpt hJ_supp hJ_nonneg hJ_int hg_cont hg_cpt
    have hg_ev := (ENNReal.tendsto_nhds_zero.mp hg_conv) δ3 (pos_iff_ne_zero.mpr hδ3)
    filter_upwards [hg_ev, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with ε hε_g hε_lt
    have hε : 0 < ε := hε_lt.1
    have hsub_eq : herzMollifier J ε ⋆[lsmul ℝ ℝ, μ] (Ω.indicator f) -
        herzMollifier J ε ⋆[lsmul ℝ ℝ, μ] g =
        herzMollifier J ε ⋆[lsmul ℝ ℝ, μ] (Ω.indicator (f - g)) :=
      funext (herzMollifier_convolution_sub_eq_restrict hJ_cont hJ_cpt hε hf_loc hg_cont hg_supp)
    have hdiff_mem : MemHomHerz (μ.restrict Ω) α p q (f - g) :=
      hf.sub hp hq (memHomHerz_of_hasCompactSupport_continuous (Ω := Ω) (μ := μ) hp
        (zero_lt_one.trans_le hq) hα_lo hg_cont hg_cpt)
    have hdiff_ind := memHomHerz_indicator_of_memHomHerz_restrict hΩ hdiff_mem
    have hC1_ne : (C : ℝ≥0∞) + 1 ≠ 0 := by simp
    have hC1_top : (C : ℝ≥0∞) + 1 ≠ ∞ := ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top, by simp⟩
    have h1 : eHomHerzNorm (μ.restrict Ω) α p q
        (herzMollifier J ε ⋆[lsmul ℝ ℝ, μ] (Ω.indicator f) -
          herzMollifier J ε ⋆[lsmul ℝ ℝ, μ] g) < δ3 := by
      rw [hsub_eq]
      calc eHomHerzNorm (μ.restrict Ω) α p q
            (herzMollifier J ε ⋆[lsmul ℝ ℝ, μ] (Ω.indicator (f - g)))
        _ ≤ eHomHerzNorm μ α p q (herzMollifier J ε ⋆[lsmul ℝ ℝ, μ] (Ω.indicator (f - g))) :=
            eHomHerzNorm_restrict_le _
        _ ≤ (C : ℝ≥0∞) * eHomHerzNorm μ α p q (Ω.indicator (f - g)) :=
            hC hε hdiff_ind.1
        _ = (C : ℝ≥0∞) * eHomHerzNorm (μ.restrict Ω) α p q (f - g) := by
            rw [eHomHerzNorm_indicator_eq_restrict μ α p q hΩ.measurableSet (f - g)]
        _ ≤ ((C : ℝ≥0∞) + 1) * eHomHerzNorm (μ.restrict Ω) α p q (f - g) :=
            mul_le_mul_left le_self_add _
        _ < ((C : ℝ≥0∞) + 1) * η :=
            ENNReal.mul_lt_mul_right hC1_ne hC1_top hg_err
        _ = δ3 := ENNReal.mul_div_cancel hC1_ne hC1_top
    have h3 : eHomHerzNorm (μ.restrict Ω) α p q (g - f) < δ3 := by
      have hneg : g - f = -(f - g) := by ext x; simp [neg_sub]
      rw [hneg, eHomHerzNorm_neg]
      exact hg_err.trans_le hη_le_δ3
    have htri : herzMollifier J ε ⋆[lsmul ℝ ℝ, μ] (Ω.indicator f) - f =
        (herzMollifier J ε ⋆[lsmul ℝ ℝ, μ] (Ω.indicator f) -
          herzMollifier J ε ⋆[lsmul ℝ ℝ, μ] g) +
        (herzMollifier J ε ⋆[lsmul ℝ ℝ, μ] g - g) + (g - f) := by
      ext x; simp [sub_eq_add_neg, add_assoc]
    have htri1 : eHomHerzNorm (μ.restrict Ω) α p q
          (herzMollifier J ε ⋆[lsmul ℝ ℝ, μ] (Ω.indicator f) - f) ≤
        eHomHerzNorm (μ.restrict Ω) α p q
          ((herzMollifier J ε ⋆[lsmul ℝ ℝ, μ] (Ω.indicator f) -
            herzMollifier J ε ⋆[lsmul ℝ ℝ, μ] g) +
            (herzMollifier J ε ⋆[lsmul ℝ ℝ, μ] g - g)) +
          eHomHerzNorm (μ.restrict Ω) α p q (g - f) := by
      rw [htri]; exact eHomHerzNorm_add_le hp hq _ _
    have htri2 : eHomHerzNorm (μ.restrict Ω) α p q
          ((herzMollifier J ε ⋆[lsmul ℝ ℝ, μ] (Ω.indicator f) -
            herzMollifier J ε ⋆[lsmul ℝ ℝ, μ] g) +
            (herzMollifier J ε ⋆[lsmul ℝ ℝ, μ] g - g)) ≤
        eHomHerzNorm (μ.restrict Ω) α p q
          (herzMollifier J ε ⋆[lsmul ℝ ℝ, μ] (Ω.indicator f) -
            herzMollifier J ε ⋆[lsmul ℝ ℝ, μ] g) +
          eHomHerzNorm (μ.restrict Ω) α p q (herzMollifier J ε ⋆[lsmul ℝ ℝ, μ] g - g) :=
      eHomHerzNorm_add_le hp hq _ _
    have hsum_δ3 : δ3 + δ3 + δ3 ≤ δ := by
      dsimp [δ3]
      by_cases htop : δ = ∞
      · simp [htop]
      · have h3eq : (3 : ℝ≥0∞) * (δ / 3) = δ := ENNReal.mul_div_cancel (by simp) (by simp)
        exact le_of_eq <| calc δ / 3 + δ / 3 + δ / 3 = (3 : ℝ≥0∞) * (δ / 3) := by ring
          _ = δ := h3eq
    exact (htri1.trans (add_le_add_left htri2 _)).trans
      ((add_le_add (add_le_add h1.le hε_g) h3.le).trans hsum_δ3)
  · have h0 (ε : ℝ) : eHomHerzNorm (μ.restrict Ω) α p q
        (herzMollifier J ε ⋆[lsmul ℝ ℝ, μ] (Ω.indicator f) - f) = 0 :=
      eHomHerzNorm_eq_zero_of_not_finrank_pos hn _
    simp_rw [h0]; exact tendsto_const_nhds

/-- Unconditional well-definedness everywhere on `E` of the mollified convolution
`herzMollifier J ε ⋆ (Ω.indicator f)` for `f ∈ MemInhomHerz (μ.restrict Ω) α p q`, `α : ℝ`,
`1 ≤ p ≤ ∞`, and `0 < q ≤ ∞`. -/
theorem MemInhomHerz.convolutionExists_mollifier [NormedSpace ℝ F] {Ω : Set E} (hΩ : IsOpen Ω)
    {α : ℝ} {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 0 < q)
    {J : E → ℝ} (hJ_cont : Continuous J) (hJ_cpt : HasCompactSupport J)
    {ε : ℝ} (hε : 0 < ε) {f : E → F} (hf : MemInhomHerz (μ.restrict Ω) α p q f) :
    ConvolutionExists (herzMollifier J ε) (Ω.indicator f) (lsmul ℝ ℝ) μ := by
  have hloc : LocallyIntegrable (Ω.indicator f) μ :=
    (memInhomHerz_indicator_of_memInhomHerz_restrict hΩ hf).locallyIntegrable hp hq
  exact (hJ_cpt.herzMollifier hε).convolutionExists_left (lsmul ℝ ℝ) (hJ_cont.herzMollifier ε) hloc

/-- Unconditional membership of the mollified function `herzMollifier J ε ⋆ (Ω.indicator f)` in
`MemInhomHerz (μ.restrict Ω) α p q` for all `0 < ε`, `α : ℝ`, `1 ≤ p ≤ ∞`, and `1 ≤ q ≤ ∞`. -/
theorem MemInhomHerz.memInhomHerz_mollifier [NormedSpace ℝ F] {Ω : Set E} (hΩ : IsOpen Ω)
    {α : ℝ} {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {J : E → ℝ} (hJ_cont : Continuous J) (hJ_cpt : HasCompactSupport J)
    (hJ_supp : tsupport J ⊆ Metric.closedBall 0 1) (hJ_nonneg : ∀ x, 0 ≤ J x)
    (hJ_int : ∫ x, J x ∂μ = 1) {ε : ℝ} (hε : 0 < ε)
    {f : E → F} (hf : MemInhomHerz (μ.restrict Ω) α p q f) :
    MemInhomHerz (μ.restrict Ω) α p q (herzMollifier J ε ⋆[lsmul ℝ ℝ, μ] (Ω.indicator f)) := by
  have h_ind := memInhomHerz_indicator_of_memInhomHerz_restrict hΩ hf
  have hmeas_conv : AEStronglyMeasurable (herzMollifier J ε ⋆[lsmul ℝ ℝ, μ] (Ω.indicator f)) μ :=
    (hJ_cont.herzMollifier ε).aestronglyMeasurable.convolution (lsmul ℝ ℝ) h_ind.1
  obtain ⟨C, hC⟩ := eInhomHerzNorm_mollifier_le_of_pos (μ := μ) (F := F) hp hq
    hJ_cont hJ_cpt hJ_supp hJ_nonneg hJ_int hε
  refine ⟨hmeas_conv.restrict, (eInhomHerzNorm_restrict_le _).trans_lt ?_⟩
  exact (hC h_ind.1).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top h_ind.2)

/-- Unconditional strong convergence of smooth approximate identities in inhomogeneous Herz spaces
on an open set `Ω`: for every `α : ℝ`, `1 ≤ p < ∞`, and `1 ≤ q < ∞`,
`eInhomHerzNorm (μ.restrict Ω) α p q (herzMollifier J ε ⋆ (Ω.indicator f) - f) → 0` as `ε → 0⁺`. -/
theorem MemInhomHerz.tendsto_eInhomHerzNorm_mollifier_sub [NormedSpace ℝ F] [CompleteSpace F]
    {Ω : Set E} (hΩ : IsOpen Ω) {α : ℝ} {p q : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    (hq : 1 ≤ q) (hq_top : q ≠ ∞)
    {J : E → ℝ} (hJ_cont : Continuous J) (hJ_cpt : HasCompactSupport J)
    (hJ_supp : tsupport J ⊆ Metric.closedBall 0 1) (hJ_nonneg : ∀ x, 0 ≤ J x)
    (hJ_int : ∫ x, J x ∂μ = 1) {f : E → F} (hf : MemInhomHerz (μ.restrict Ω) α p q f) :
    Tendsto (fun ε : ℝ ↦
        eInhomHerzNorm (μ.restrict Ω) α p q
          (herzMollifier J ε ⋆[lsmul ℝ ℝ, μ] (Ω.indicator f) - f))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h_ind := memInhomHerz_indicator_of_memInhomHerz_restrict hΩ hf
  have hf_loc : LocallyIntegrable (Ω.indicator f) μ :=
    h_ind.locallyIntegrable hp (zero_lt_one.trans_le hq)
  obtain ⟨C, hC⟩ := eInhomHerzNorm_mollifier_le (μ := μ) (F := F) (α := α) hp hq
    hJ_cont hJ_cpt hJ_supp hJ_nonneg hJ_int
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  let δ3 : ℝ≥0∞ := δ / 3
  have hδ3 : δ3 ≠ 0 := ENNReal.div_ne_zero.mpr ⟨hδ.ne', by simp⟩
  let η : ℝ≥0∞ := δ3 / ((C : ℝ≥0∞) + 1)
  have hη : η ≠ 0 := ENNReal.div_ne_zero.mpr ⟨hδ3, by simp⟩
  have hη_le_δ3 : η ≤ δ3 :=
    ENNReal.div_le_of_le_mul (le_mul_of_one_le_right zero_le le_add_self)
  obtain ⟨g, hg_cont, hg_cpt, hg_supp, hg_err⟩ :=
    hf.exists_continuous_hasCompactSupport_norm_sub_lt hΩ hp hp_top hq hq_top hη
  have hg_conv := tendsto_eInhomHerzNorm_herzMollifier_sub_of_continuous (Ω := Ω) (α := α) (p := p)
    (zero_lt_one.trans_le hq) hJ_cont hJ_cpt hJ_supp hJ_nonneg hJ_int hg_cont hg_cpt
  have hg_ev := (ENNReal.tendsto_nhds_zero.mp hg_conv) δ3 (pos_iff_ne_zero.mpr hδ3)
  filter_upwards [hg_ev, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with ε hε_g hε_lt
  have hε : 0 < ε := hε_lt.1
  have hε4 : ε < 1 / 4 := hε_lt.2
  have hsub_eq : herzMollifier J ε ⋆[lsmul ℝ ℝ, μ] (Ω.indicator f) -
      herzMollifier J ε ⋆[lsmul ℝ ℝ, μ] g =
      herzMollifier J ε ⋆[lsmul ℝ ℝ, μ] (Ω.indicator (f - g)) :=
    funext (herzMollifier_convolution_sub_eq_restrict hJ_cont hJ_cpt hε hf_loc hg_cont hg_supp)
  have hdiff_mem : MemInhomHerz (μ.restrict Ω) α p q (f - g) :=
    hf.sub hp hq (memInhomHerz_of_hasCompactSupport_continuous (μ := μ) (α := α) (p := p)
      (zero_lt_one.trans_le hq) hg_cont hg_cpt)
  have hdiff_ind := memInhomHerz_indicator_of_memInhomHerz_restrict hΩ hdiff_mem
  have hC1_ne : (C : ℝ≥0∞) + 1 ≠ 0 := by simp
  have hC1_top : (C : ℝ≥0∞) + 1 ≠ ∞ := ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top, by simp⟩
  have h1 : eInhomHerzNorm (μ.restrict Ω) α p q
      (herzMollifier J ε ⋆[lsmul ℝ ℝ, μ] (Ω.indicator f) -
        herzMollifier J ε ⋆[lsmul ℝ ℝ, μ] g) < δ3 := by
    rw [hsub_eq]
    calc eInhomHerzNorm (μ.restrict Ω) α p q
          (herzMollifier J ε ⋆[lsmul ℝ ℝ, μ] (Ω.indicator (f - g)))
      _ ≤ eInhomHerzNorm μ α p q (herzMollifier J ε ⋆[lsmul ℝ ℝ, μ] (Ω.indicator (f - g))) :=
          eInhomHerzNorm_restrict_le _
      _ ≤ (C : ℝ≥0∞) * eInhomHerzNorm μ α p q (Ω.indicator (f - g)) :=
          hC hε hε4 hdiff_ind.1
      _ = (C : ℝ≥0∞) * eInhomHerzNorm (μ.restrict Ω) α p q (f - g) := by
          rw [eInhomHerzNorm_indicator_eq_restrict μ α p q hΩ.measurableSet (f - g)]
      _ ≤ ((C : ℝ≥0∞) + 1) * eInhomHerzNorm (μ.restrict Ω) α p q (f - g) :=
          mul_le_mul_left le_self_add _
      _ < ((C : ℝ≥0∞) + 1) * η :=
          ENNReal.mul_lt_mul_right hC1_ne hC1_top hg_err
      _ = δ3 := ENNReal.mul_div_cancel hC1_ne hC1_top
  have h3 : eInhomHerzNorm (μ.restrict Ω) α p q (g - f) < δ3 := by
    have hneg : g - f = -(f - g) := by ext x; simp [neg_sub]
    rw [hneg, eInhomHerzNorm_neg]
    exact hg_err.trans_le hη_le_δ3
  have htri : herzMollifier J ε ⋆[lsmul ℝ ℝ, μ] (Ω.indicator f) - f =
      (herzMollifier J ε ⋆[lsmul ℝ ℝ, μ] (Ω.indicator f) -
        herzMollifier J ε ⋆[lsmul ℝ ℝ, μ] g) +
      (herzMollifier J ε ⋆[lsmul ℝ ℝ, μ] g - g) + (g - f) := by
    ext x; simp [sub_eq_add_neg, add_assoc]
  have htri1 : eInhomHerzNorm (μ.restrict Ω) α p q
        (herzMollifier J ε ⋆[lsmul ℝ ℝ, μ] (Ω.indicator f) - f) ≤
      eInhomHerzNorm (μ.restrict Ω) α p q
        ((herzMollifier J ε ⋆[lsmul ℝ ℝ, μ] (Ω.indicator f) -
          herzMollifier J ε ⋆[lsmul ℝ ℝ, μ] g) +
          (herzMollifier J ε ⋆[lsmul ℝ ℝ, μ] g - g)) +
        eInhomHerzNorm (μ.restrict Ω) α p q (g - f) := by
    rw [htri]; exact eInhomHerzNorm_add_le hp hq _ _
  have htri2 : eInhomHerzNorm (μ.restrict Ω) α p q
        ((herzMollifier J ε ⋆[lsmul ℝ ℝ, μ] (Ω.indicator f) -
          herzMollifier J ε ⋆[lsmul ℝ ℝ, μ] g) +
          (herzMollifier J ε ⋆[lsmul ℝ ℝ, μ] g - g)) ≤
      eInhomHerzNorm (μ.restrict Ω) α p q
        (herzMollifier J ε ⋆[lsmul ℝ ℝ, μ] (Ω.indicator f) -
          herzMollifier J ε ⋆[lsmul ℝ ℝ, μ] g) +
        eInhomHerzNorm (μ.restrict Ω) α p q (herzMollifier J ε ⋆[lsmul ℝ ℝ, μ] g - g) :=
    eInhomHerzNorm_add_le hp hq _ _
  have hsum_δ3 : δ3 + δ3 + δ3 ≤ δ := by
    dsimp [δ3]
    by_cases htop : δ = ∞
    · simp [htop]
    · have h3eq : (3 : ℝ≥0∞) * (δ / 3) = δ := ENNReal.mul_div_cancel (by simp) (by simp)
      exact le_of_eq <| calc δ / 3 + δ / 3 + δ / 3 = (3 : ℝ≥0∞) * (δ / 3) := by ring
        _ = δ := h3eq
  exact (htri1.trans (add_le_add_left htri2 _)).trans
    ((add_le_add (add_le_add h1.le hε_g) h3.le).trans hsum_δ3)

/-- Non-vacuity witness on `ℝ` (`[Nontrivial V]`): constructs a smooth compactly supported unit
mollifier `J : ℝ → ℝ` and a nonzero function `f : ℝ → V` belonging to both `MemHomHerz volume 0 2 2`
and `MemInhomHerz volume 0 2 2` that converges strongly under mollification. -/
theorem exists_mollifier_and_memHomHerz_witness {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] [Nontrivial V] :
    ∃ (J : ℝ → ℝ) (f : ℝ → V),
      Continuous J ∧ ContDiff ℝ (⊤ : ℕ∞) J ∧ HasCompactSupport J ∧
      tsupport J ⊆ Metric.closedBall 0 1 ∧ (∀ x, 0 ≤ J x) ∧ ∫ x, J x ∂volume = 1 ∧
      (∃ x, f x ≠ 0) ∧ MemHomHerz (volume : Measure ℝ) 0 2 2 f ∧
      MemInhomHerz (volume : Measure ℝ) 0 2 2 f ∧
      Tendsto (fun ε : ℝ ↦
        eHomHerzNorm (volume : Measure ℝ) 0 2 2 (herzMollifier J ε ⋆[lsmul ℝ ℝ, volume] f - f))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨ϕ₀, hϕ₀_supp, hϕ₀_cpt, hϕ₀_smooth, hϕ₀_range, hϕ₀_zero⟩ :=
    exists_contDiff_tsupport_subset (s := Metric.ball (0 : ℝ) 1) (x := 0) (n := (⊤ : ℕ∞))
      (Metric.ball_mem_nhds 0 zero_lt_one)
  have hϕ₀_nonneg : ∀ x, 0 ≤ ϕ₀ x := fun x ↦ (hϕ₀_range ⟨x, rfl⟩).1
  have hϕ₀_cont : Continuous ϕ₀ := hϕ₀_smooth.continuous
  have hϕ₀_int : Integrable ϕ₀ volume := hϕ₀_cont.integrable_of_hasCompactSupport hϕ₀_cpt
  have hpos_int : 0 < ∫ x, ϕ₀ x ∂volume :=
    (integral_pos_iff_support_of_nonneg hϕ₀_nonneg hϕ₀_int).mpr
      ((hϕ₀_cont.isOpen_support).measure_pos volume ⟨0, by simp [hϕ₀_zero]⟩)
  let c : ℝ := (∫ x, ϕ₀ x ∂volume)⁻¹
  have hc : 0 < c := inv_pos.mpr hpos_int
  let J : ℝ → ℝ := fun x ↦ c * ϕ₀ x
  have hJ_cont : Continuous J := continuous_const.mul hϕ₀_cont
  have hJ_smooth : ContDiff ℝ (⊤ : ℕ∞) J := contDiff_const.mul hϕ₀_smooth
  have hJ_cpt : HasCompactSupport J := hϕ₀_cpt.mul_left
  have hJ_supp : tsupport J ⊆ Metric.closedBall 0 1 :=
    (tsupport_mul_subset_right (f := fun _ ↦ c) (g := ϕ₀)).trans
      (hϕ₀_supp.trans Metric.ball_subset_closedBall)
  have hJ_nonneg : ∀ x, 0 ≤ J x := fun x ↦ mul_nonneg hc.le (hϕ₀_nonneg x)
  have hJ_int : ∫ x, J x ∂volume = 1 := by
    dsimp [J]; rw [integral_const_mul, inv_mul_cancel₀ hpos_int.ne']
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let f : ℝ → V := fun x ↦ J x • v
  have hf_cont : Continuous f := hJ_cont.smul continuous_const
  have hf_cpt : HasCompactSupport f := hJ_cpt.smul_right
  have hp : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have hq : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have hα_lo : -(Module.finrank ℝ ℝ : ℝ) / (2 : ℝ≥0∞).toReal < (0 : ℝ) := by norm_num
  have hα_hi : HerzLocIntegrableCond (Module.finrank ℝ ℝ) 0 2 2 := by
    rw [herzLocIntegrableCond_iff]; left; norm_num
  have hf_hom : MemHomHerz (volume : Measure ℝ) 0 2 2 f := by
    have h := memHomHerz_of_hasCompactSupport_continuous (Ω := (Set.univ : Set ℝ)) (μ := volume)
      hp zero_lt_two hα_lo hf_cont hf_cpt
    simpa using h
  have hf_inhom : MemInhomHerz (volume : Measure ℝ) 0 2 2 f := by
    have h := memInhomHerz_of_hasCompactSupport_continuous (Ω := (Set.univ : Set ℝ)) (μ := volume)
      (α := 0) (p := 2) zero_lt_two hf_cont hf_cpt
    simpa using h
  have hf_ne : ∃ x, f x ≠ 0 := by
    by_contra hnot; push Not at hnot
    have h0 : ∫ x, J x ∂volume = 0 := by
      have hJ0 : J = fun _ ↦ 0 := funext fun x ↦ by
        have := hnot x
        dsimp [f] at this
        exact (smul_eq_zero.mp this).resolve_right hv
      rw [hJ0, integral_zero]
    linarith
  have htend : Tendsto (fun ε : ℝ ↦
      eHomHerzNorm (volume : Measure ℝ) 0 2 2 (herzMollifier J ε ⋆[lsmul ℝ ℝ, volume] f - f))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hf_res : MemHomHerz ((volume : Measure ℝ).restrict Set.univ) 0 2 2 f := by
      simpa using hf_hom
    have hres := hf_res.tendsto_eHomHerzNorm_mollifier_sub isOpen_univ hp (by simp) hq (by simp)
      hα_lo hα_hi hJ_cont hJ_cpt hJ_supp hJ_nonneg hJ_int
    simpa [Measure.restrict_univ, Set.indicator_univ] using hres
  exact ⟨J, f, hJ_cont, hJ_smooth, hJ_cpt, hJ_supp, hJ_nonneg, hJ_int, hf_ne, hf_hom, hf_inhom,
    htend⟩

end Mollification

end MeasureTheory
