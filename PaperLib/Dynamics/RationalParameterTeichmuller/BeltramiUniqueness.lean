/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.RationalParameterTeichmuller.BeltramiMap
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.Jacobian
public import TauCeti.Analysis.Complex.Pompeiu.Weak

/-!
# `L²` Uniqueness of Compact-Support Beltrami Homeomorphisms

This file establishes the `L²` uniqueness theory for measurable compact-support Beltrami
homeomorphisms on `ℂ`, including across arbitrary finite singular sets:

1. `beurlingLp_ae_eq_beurlingL2`: for compactly supported `f ∈ L^p(ℂ)` (`2 ≤ p < ∞`), the `L^p`
   and `L²` Beurling transforms agree almost everywhere.
2. `compactBeltramiMap_indep_p`: independence of `compactBeltramiMap` from the supercritical
   exponent `p > 2`.
3. `hasWeakFDerivOn_cauchyTransform_L2`: weak Fréchet derivative `D(T f) = wirtingerCLM (B₂ f) f`
   for compactly supported `f ∈ L²(ℂ)`.
4. `hasWeakFDerivOn_of_contDiffOn_compl_finite`: removable finite singular sets for weak
   derivatives of continuous maps with `L¹_loc` derivative.
5. `eq_compactBeltramiHomeo_of_contDiffOn_compl_finite`: any homeomorphism `φ : ℂ ≃ₜ ℂ` with
   `φ z - z → 0` at `∞` that is `C¹` off a finite set `S` and solves `∂̄φ = μ * ∂φ` on `Sᶜ`
   coincides everywhere with `compactBeltramiHomeo μ`.
-/

public section

open Complex MeasureTheory Filter Metric Topology TauCeti
open scoped ENNReal NNReal ComplexConjugate ContDiff

namespace Dynamics

section BeltramiUniqueness

/-- For compactly supported `f ∈ L^p(ℂ)` (`2 ≤ p < ∞`), the `L^p` and `L²` Beurling transforms
agree almost everywhere. -/
theorem beurlingLp_ae_eq_beurlingL2 {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : 2 ≤ p) (hptop : p ≠ ⊤)
    {R : ℝ} {f : ℂ → ℂ} (hfp : MemLp f p volume) (hf2 : MemLp f 2 volume)
    (hsupp : Function.support f ⊆ closedBall (0 : ℂ) R) :
    (beurlingLp (F := ℂ) p ((by norm_num : (1 : ℝ≥0∞) < 2).trans_le hp2) hptop
      (hfp.toLp f) : ℂ → ℂ) =ᵐ[volume] (beurlingL2 ℂ (hf2.toLp f) : ℂ → ℂ) := by
  have hp1 : 1 < p := (by norm_num : (1 : ℝ≥0∞) < 2).trans_le hp2
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  set Bp := beurlingLp (F := ℂ) p hp1 hptop
  obtain ⟨fn, hfn_sm, hfn_supp, hfn_lim⟩ :=
    exists_smooth_approx_compactSupport hptop hfp hsupp
  have hfn_c : ∀ n, HasCompactSupport (fn n) := fun n ↦
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (R + 1)) (hfn_supp n)
  have hfn_p : ∀ n, MemLp (fn n) p volume := fun n ↦
    (hfn_sm n).continuous.memLp_of_hasCompactSupport (hfn_c n)
  have hfn_2 : ∀ n, MemLp (fn n) 2 volume := fun n ↦
    (hfn_sm n).continuous.memLp_of_hasCompactSupport (hfn_c n)
  have hfn_lim2 : Tendsto (fun n ↦ eLpNorm (fn n - f) 2 volume) atTop (𝓝 0) := by
    have hdiff_supp : ∀ n, Function.support (fn n - f) ⊆ closedBall (0 : ℂ) (R + 1) := by
      intro n z hz
      rw [Function.mem_support, Pi.sub_apply] at hz
      by_cases h1 : fn n z = 0
      · exact closedBall_subset_closedBall (by linarith)
          (hsupp (Function.mem_support.mpr fun h2 ↦ hz (by simp [h1, h2])))
      · exact hfn_supp n (Function.mem_support.mpr h1)
    set C := volume (closedBall (0 : ℂ) (R + 1)) ^ (1 / (2 : ℝ) - 1 / p.toReal)
    have hC_ne : C ≠ ⊤ := by
      refine ENNReal.rpow_ne_top_of_nonneg ?_
        (isCompact_closedBall (0 : ℂ) (R + 1)).measure_lt_top.ne
      have h2p : (2 : ℝ) ≤ p.toReal := by
        simpa using ENNReal.toReal_mono hptop hp2
      have : 1 / p.toReal ≤ 1 / 2 := one_div_le_one_div_of_le zero_lt_two h2p
      linarith
    have hle : ∀ n, eLpNorm (fn n - f) 2 volume ≤ eLpNorm (fn n - f) p volume * C := by
      intro n
      have hmeas_ball : MeasurableSet (closedBall (0 : ℂ) (R + 1)) :=
        isClosed_closedBall.measurableSet
      have hrestr : ∀ q : ℝ≥0∞, eLpNorm (fn n - f) q volume =
          eLpNorm (fn n - f) q (volume.restrict (closedBall (0 : ℂ) (R + 1))) := fun q ↦ by
        rw [← eLpNorm_indicator_eq_eLpNorm_restrict hmeas_ball.nullMeasurableSet,
          Set.indicator_eq_self.mpr (hdiff_supp n)]
      rw [hrestr 2, hrestr p]
      have hm := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
        (μ := volume.restrict (closedBall (0 : ℂ) (R + 1)))
        (f := fn n - f) (p := 2) (q := p) hp2
        (((hfn_p n).sub hfp).aestronglyMeasurable.restrict)
      simpa only [Measure.restrict_apply_univ, ENNReal.toReal_ofNat, C] using hm
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ENNReal.Tendsto.mul_const hfn_lim (Or.inr hC_ne))
      (fun _ ↦ bot_le) hle
  -- Convergence of `Bp (fn n) → Bp f` in `L^p` (hence in measure) and `B₂ (fn n) → B₂ f` in `L²`.
  have hBp_lim : Tendsto (fun n ↦ eLpNorm
      ((Bp ((hfn_p n).toLp (fn n)) : ℂ → ℂ) - (Bp (hfp.toLp f) : ℂ → ℂ)) p volume)
      atTop (𝓝 0) := by
    have hnorm : Tendsto (fun n ↦ ‖Bp ((hfn_p n).toLp (fn n)) - Bp (hfp.toLp f)‖) atTop (𝓝 0) := by
      refine squeeze_zero (g := fun n ↦ ‖Bp‖ * (eLpNorm (fn n - f) p volume).toReal)
        (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_
      · rw [← map_sub]
        refine (Bp.le_opNorm _).trans_eq ?_
        congr 1; rw [Lp.norm_def]
        refine congrArg ENNReal.toReal (eLpNorm_congr_ae ?_)
        filter_upwards [Lp.coeFn_sub ((hfn_p n).toLp (fn n)) (hfp.toLp f),
          (hfn_p n).coeFn_toLp, hfp.coeFn_toLp] with z h1 h2 h3
        rw [h1, Pi.sub_apply, h2, h3, Pi.sub_apply]
      · have h0 : Tendsto (fun n ↦ (eLpNorm (fn n - f) p volume).toReal) atTop (𝓝 0) := by
          simpa [Function.comp_def] using
            (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hfn_lim
        simpa using tendsto_const_nhds.mul h0
    have hcongr : ∀ n, eLpNorm
        ((Bp ((hfn_p n).toLp (fn n)) : ℂ → ℂ) - (Bp (hfp.toLp f) : ℂ → ℂ)) p volume =
        ENNReal.ofReal ‖Bp ((hfn_p n).toLp (fn n)) - Bp (hfp.toLp f)‖ := fun n ↦ by
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp _).eLpNorm_ne_top]
      exact eLpNorm_congr_ae (Lp.coeFn_sub _ _).symm
    simp_rw [hcongr]
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hnorm
  have hB2_lim : Tendsto (fun n ↦ eLpNorm
      ((beurlingL2 ℂ ((hfn_2 n).toLp (fn n)) : ℂ → ℂ) - (beurlingL2 ℂ (hf2.toLp f) : ℂ → ℂ))
        2 volume) atTop (𝓝 0) := by
    have hnorm : Tendsto (fun n ↦ ‖beurlingL2 ℂ ((hfn_2 n).toLp (fn n)) -
        beurlingL2 ℂ (hf2.toLp f)‖) atTop (𝓝 0) := by
      refine squeeze_zero (g := fun n ↦ ‖beurlingL2 ℂ‖ * (eLpNorm (fn n - f) 2 volume).toReal)
        (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_
      · rw [← map_sub]
        refine ((beurlingL2 ℂ).le_opNorm _).trans_eq ?_
        congr 1; rw [Lp.norm_def]
        refine congrArg ENNReal.toReal (eLpNorm_congr_ae ?_)
        filter_upwards [Lp.coeFn_sub ((hfn_2 n).toLp (fn n)) (hf2.toLp f),
          (hfn_2 n).coeFn_toLp, hf2.coeFn_toLp] with z h1 h2 h3
        rw [h1, Pi.sub_apply, h2, h3, Pi.sub_apply]
      · have h0 : Tendsto (fun n ↦ (eLpNorm (fn n - f) 2 volume).toReal) atTop (𝓝 0) := by
          simpa [Function.comp_def] using
            (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hfn_lim2
        simpa using tendsto_const_nhds.mul h0
    have hcongr : ∀ n, eLpNorm
        ((beurlingL2 ℂ ((hfn_2 n).toLp (fn n)) : ℂ → ℂ) - (beurlingL2 ℂ (hf2.toLp f) : ℂ → ℂ))
          2 volume =
        ENNReal.ofReal ‖beurlingL2 ℂ ((hfn_2 n).toLp (fn n)) - beurlingL2 ℂ (hf2.toLp f)‖ :=
      fun n ↦ by
        rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp _).eLpNorm_ne_top]
        exact eLpNorm_congr_ae (Lp.coeFn_sub _ _).symm
    simp_rw [hcongr]
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hnorm
  have hmeas_p : TendstoInMeasure volume (fun n ↦ (Bp ((hfn_p n).toLp (fn n)) : ℂ → ℂ))
      atTop (Bp (hfp.toLp f) : ℂ → ℂ) :=
    tendstoInMeasure_of_tendsto_eLpNorm hp0 hBp_lim
  have hmeas_2 : TendstoInMeasure volume (fun n ↦ (beurlingL2 ℂ ((hfn_2 n).toLp (fn n)) : ℂ → ℂ))
      atTop (beurlingL2 ℂ (hf2.toLp f) : ℂ → ℂ) :=
    tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero hB2_lim
  have hmeas_2' : TendstoInMeasure volume (fun n ↦ (Bp ((hfn_p n).toLp (fn n)) : ℂ → ℂ))
      atTop (beurlingL2 ℂ (hf2.toLp f) : ℂ → ℂ) := by
    refine hmeas_2.congr (fun n ↦ ?_) EventuallyEq.rfl
    exact ((hfn_c n).wirtingerDeriv_cauchyTransform_ae_eq_beurlingL2 (hfn_sm n)).symm.trans
      ((hfn_c n).wirtingerDeriv_cauchyTransform_ae_eq_beurlingLp (hfn_sm n) hp1 hptop)
  exact tendstoInMeasure_ae_unique hmeas_p hmeas_2'

/-- Independence of `compactBeltramiMap` from the supercritical exponent `p > 2`. -/
theorem compactBeltramiMap_indep_p {p₁ p₂ : ℝ≥0} [Fact (1 ≤ (p₁ : ℝ≥0∞))]
    [Fact (1 ≤ (p₂ : ℝ≥0∞))] (hp₁ : 2 < p₁) (hp₂ : 2 < p₂)
    {k R : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) {μ : ℂ → ℂ}
    (hμm : AEStronglyMeasurable μ volume) (hμb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ k)
    (hsupp : Function.support μ ⊆ closedBall (0 : ℂ) R)
    (hcontr₁ : k * ‖beurlingLp (F := ℂ) (p₁ : ℝ≥0∞)
      (by exact_mod_cast (one_lt_two.trans hp₁)) ENNReal.coe_ne_top‖ < 1)
    (hcontr₂ : k * ‖beurlingLp (F := ℂ) (p₂ : ℝ≥0∞)
      (by exact_mod_cast (one_lt_two.trans hp₂)) ENNReal.coe_ne_top‖ < 1) :
    compactBeltramiMap (p := (p₁ : ℝ≥0∞))
      (by exact_mod_cast (one_lt_two.trans hp₁)) ENNReal.coe_ne_top
      hk0 hμm hμb hsupp hcontr₁ =
    compactBeltramiMap (p := (p₂ : ℝ≥0∞))
      (by exact_mod_cast (one_lt_two.trans hp₂)) ENNReal.coe_ne_top
      hk0 hμm hμb hsupp hcontr₂ := by
  have h12 : (1 : ℝ≥0∞) < 2 := by norm_num
  have hp₁1 : (1 : ℝ≥0∞) < (p₁ : ℝ≥0∞) := by exact_mod_cast (one_lt_two.trans hp₁)
  have hp₂1 : (1 : ℝ≥0∞) < (p₂ : ℝ≥0∞) := by exact_mod_cast (one_lt_two.trans hp₂)
  have hcontr_2 : k * ‖beurlingLp (F := ℂ) 2 h12 ENNReal.ofNat_ne_top‖ < 1 := by
    rw [beurlingLp_two]
    exact (mul_le_mul_of_nonneg_left norm_beurlingL2_le hk0).trans_lt (by linarith)
  have hto2 : ∀ {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp2 : 2 < p)
      (hcontr : k * ‖beurlingLp (F := ℂ) (p : ℝ≥0∞)
        (by exact_mod_cast (one_lt_two.trans hp2)) ENNReal.coe_ne_top‖ < 1),
      beltramiSourceFun (p := (p : ℝ≥0∞))
        (by exact_mod_cast (one_lt_two.trans hp2)) ENNReal.coe_ne_top
        hk0 hμm hμb hsupp hcontr =ᵐ[volume]
      (thBeltramiSrcLp₁ (p := 2) h12 ENNReal.ofNat_ne_top hk0 hμm hμb hsupp hcontr_2 :
        ℂ → ℂ) := by
    intro p _ hp2 hcontr
    have hp1 : (1 : ℝ≥0∞) < (p : ℝ≥0∞) := by exact_mod_cast (one_lt_two.trans hp2)
    have h2p : (2 : ℝ≥0∞) ≤ (p : ℝ≥0∞) := by exact_mod_cast hp2.le
    set hfun := beltramiSourceFun (p := (p : ℝ≥0∞)) hp1 ENNReal.coe_ne_top hk0 hμm hμb hsupp hcontr
    set hLp := thBeltramiSrcLp₁ (p := (p : ℝ≥0∞)) hp1 ENNReal.coe_ne_top hk0 hμm hμb hsupp hcontr
    have hae := beltramiSourceFun_ae_eq (p := (p : ℝ≥0∞)) hp1 ENNReal.coe_ne_top hk0 hμm hμb hsupp
      hcontr
    have hmem_p : MemLp hfun (p : ℝ≥0∞) volume := (Lp.memLp hLp).ae_eq hae.symm
    have hs := support_beltramiSourceFun_subset (p := (p : ℝ≥0∞)) hp1 ENNReal.coe_ne_top
      hk0 hμm hμb hsupp hcontr
    have : IsFiniteMeasure (volume.restrict (closedBall (0 : ℂ) R)) :=
      isFiniteMeasure_restrict.2 (isCompact_closedBall (0 : ℂ) R).measure_lt_top.ne
    have hmeas_ball : MeasurableSet (closedBall (0 : ℂ) R) := isClosed_closedBall.measurableSet
    have hmem_2 : MemLp hfun 2 volume := by
      have hr : MemLp hfun 2 (volume.restrict (closedBall (0 : ℂ) R)) :=
        (hmem_p.restrict (closedBall (0 : ℂ) R)).mono_exponent h2p
      have hi : MemLp ((closedBall (0 : ℂ) R).indicator hfun) 2 volume :=
        (memLp_indicator_iff_restrict hmeas_ball.nullMeasurableSet).mpr hr
      rwa [Set.indicator_eq_self.mpr hs] at hi
    have hB_ae := beurlingLp_ae_eq_beurlingL2 h2p ENNReal.coe_ne_top hmem_p hmem_2 hs
    have htoLp_p : hmem_p.toLp hfun = hLp := Lp.ext (hmem_p.coeFn_toLp.trans hae)
    have hfix2 : (hmem_2.toLp hfun : ℂ → ℂ) =ᵐ[volume]
        fun z ↦ μ z * (1 + beurlingLp (F := ℂ) 2 h12 ENNReal.ofNat_ne_top
          (hmem_2.toLp hfun) z) := by
      rw [beurlingLp_two]
      filter_upwards [hmem_2.coeFn_toLp, hae,
        beltramiSourceLp_ae_eq (p := (p : ℝ≥0∞)) hp1 ENNReal.coe_ne_top hk0 hμm hμb hsupp hcontr,
        hB_ae] with z h1 h2 h3 h4
      dsimp only [hfun] at h1
      rw [h1, h2, h3]
      have h4' : beurlingLp (F := ℂ) (p : ℝ≥0∞) hp1 ENNReal.coe_ne_top hLp z =
          beurlingL2 ℂ (hmem_2.toLp hfun) z := by
        simpa only [htoLp_p] using h4
      rw [h4']
    have huniq := beltramiSourceLp_unique (p := 2) h12 ENNReal.ofNat_ne_top
      hk0 hμm hμb hsupp hcontr_2 (hmem_2.toLp hfun) hfix2
    filter_upwards [hmem_2.coeFn_toLp] with z hz
    rw [← hz, huniq]
  have hfun_ae := (hto2 hp₁ hcontr₁).trans (hto2 hp₂ hcontr₂).symm
  ext w
  change w + cauchyTransform (beltramiSourceFun (p := (p₁ : ℝ≥0∞)) hp₁1 ENNReal.coe_ne_top
      hk0 hμm hμb hsupp hcontr₁) w =
    w + cauchyTransform (beltramiSourceFun (p := (p₂ : ℝ≥0∞)) hp₂1 ENNReal.coe_ne_top
      hk0 hμm hμb hsupp hcontr₂) w
  congr 1
  rw [cauchyTransform_apply, cauchyTransform_apply]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hfun_ae] with z hz
  rw [hz]

/-- Weak Fréchet derivative of the Cauchy transform for compactly supported `L²` data:
`D (T f) = wirtingerCLM (B₂ f) f` weakly on `ℂ`. -/
theorem hasWeakFDerivOn_cauchyTransform_L2 {R : ℝ} {f : ℂ → ℂ} (hf : MemLp f 2 volume)
    (hsupp : Function.support f ⊆ closedBall (0 : ℂ) R) :
    HasWeakFDerivOn volume ⊤ (cauchyTransform f)
      (fun z ↦ wirtingerCLM (beurlingL2 ℂ (hf.toLp f) z) (f z)) := by
  have : IsFiniteMeasure (volume.restrict (closedBall (0 : ℂ) R)) :=
    isFiniteMeasure_restrict.2 (isCompact_closedBall (0 : ℂ) R).measure_lt_top.ne
  have hmeas_R : MeasurableSet (closedBall (0 : ℂ) R) := isClosed_closedBall.measurableSet
  have hf1 : Integrable f volume := by
    have h1 : Integrable ((closedBall (0 : ℂ) R).indicator f) volume :=
      (integrable_indicator_iff hmeas_R).mpr
        ((hf.restrict (closedBall (0 : ℂ) R)).integrable one_le_two)
    rwa [Set.indicator_eq_self.mpr hsupp] at h1
  obtain ⟨fn, hfn_sm, hfn_supp, hfn_lim⟩ :=
    exists_smooth_approx_compactSupport ENNReal.ofNat_ne_top hf hsupp
  have hfn_c : ∀ n, HasCompactSupport (fn n) := fun n ↦
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (R + 1)) (hfn_supp n)
  have hfn_2 : ∀ n, MemLp (fn n) 2 volume := fun n ↦
    (hfn_sm n).continuous.memLp_of_hasCompactSupport (hfn_c n)
  have hfn_1 : ∀ n, Integrable (fn n) volume := fun n ↦
    (hfn_sm n).continuous.integrable_of_hasCompactSupport (hfn_c n)
  have hfn_L1_lim : Tendsto (fun n ↦ ∫⁻ z, ‖fn n z - f z‖ₑ ∂volume) atTop (𝓝 0) := by
    have hdiff_supp : ∀ n, Function.support (fn n - f) ⊆ closedBall (0 : ℂ) (R + 1) := by
      intro n z hz
      rw [Function.mem_support, Pi.sub_apply] at hz
      by_cases h1 : fn n z = 0
      · exact closedBall_subset_closedBall (by linarith)
          (hsupp (Function.mem_support.mpr fun h2 ↦ hz (by simp [h1, h2])))
      · exact hfn_supp n (Function.mem_support.mpr h1)
    set C := volume (closedBall (0 : ℂ) (R + 1)) ^ (1 - 1 / (2 : ℝ))
    have hC_ne : C ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num)
      (isCompact_closedBall (0 : ℂ) (R + 1)).measure_lt_top.ne
    have hle : ∀ n, ∫⁻ z, ‖fn n z - f z‖ₑ ∂volume ≤ eLpNorm (fn n - f) 2 volume * C := by
      intro n
      have h1 : ∫⁻ z, ‖fn n z - f z‖ₑ ∂volume = eLpNorm (fn n - f) 1 volume :=
        (eLpNorm_one_eq_lintegral_eNorm (((hfn_2 n).sub hf).aestronglyMeasurable)).symm
      rw [h1]
      have hmeas_R1 : MeasurableSet (closedBall (0 : ℂ) (R + 1)) :=
        isClosed_closedBall.measurableSet
      have hrestr : ∀ q : ℝ≥0∞, eLpNorm (fn n - f) q volume =
          eLpNorm (fn n - f) q (volume.restrict (closedBall (0 : ℂ) (R + 1))) := fun q ↦ by
        rw [← eLpNorm_indicator_eq_eLpNorm_restrict hmeas_R1.nullMeasurableSet,
          Set.indicator_eq_self.mpr (hdiff_supp n)]
      rw [hrestr 1, hrestr 2]
      have hm := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
        (μ := volume.restrict (closedBall (0 : ℂ) (R + 1)))
        (f := fn n - f) (p := 1) (q := 2) one_le_two
        (((hfn_2 n).sub hf).aestronglyMeasurable.restrict)
      simpa only [Measure.restrict_apply_univ, ENNReal.toReal_one, div_one,
        ENNReal.toReal_ofNat, C] using hm
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ENNReal.Tendsto.mul_const hfn_lim (Or.inr hC_ne))
      (fun _ ↦ bot_le) hle
  have hB_lim : Tendsto (fun n ↦ eLpNorm
      ((beurlingL2 ℂ ((hfn_2 n).toLp (fn n)) : ℂ → ℂ) - (beurlingL2 ℂ (hf.toLp f) : ℂ → ℂ))
        2 volume) atTop (𝓝 0) := by
    have hnorm : Tendsto (fun n ↦ ‖beurlingL2 ℂ ((hfn_2 n).toLp (fn n)) -
        beurlingL2 ℂ (hf.toLp f)‖) atTop (𝓝 0) := by
      refine squeeze_zero (g := fun n ↦ ‖beurlingL2 ℂ‖ * (eLpNorm (fn n - f) 2 volume).toReal)
        (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_
      · rw [← map_sub]
        refine ((beurlingL2 ℂ).le_opNorm _).trans_eq ?_
        congr 1; rw [Lp.norm_def]
        refine congrArg ENNReal.toReal (eLpNorm_congr_ae ?_)
        filter_upwards [Lp.coeFn_sub ((hfn_2 n).toLp (fn n)) (hf.toLp f),
          (hfn_2 n).coeFn_toLp, hf.coeFn_toLp] with z h1 h2 h3
        rw [h1, Pi.sub_apply, h2, h3, Pi.sub_apply]
      · have h0 : Tendsto (fun n ↦ (eLpNorm (fn n - f) 2 volume).toReal) atTop (𝓝 0) := by
          simpa [Function.comp_def] using
            (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hfn_lim
        simpa using tendsto_const_nhds.mul h0
    have hcongr : ∀ n, eLpNorm
        ((beurlingL2 ℂ ((hfn_2 n).toLp (fn n)) : ℂ → ℂ) - (beurlingL2 ℂ (hf.toLp f) : ℂ → ℂ))
          2 volume =
        ENNReal.ofReal ‖beurlingL2 ℂ ((hfn_2 n).toLp (fn n)) - beurlingL2 ℂ (hf.toLp f)‖ :=
      fun n ↦ by
        rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp _).eLpNorm_ne_top]
        exact eLpNorm_congr_ae (Lp.coeFn_sub _ _).symm
    simp_rw [hcongr]
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hnorm
  rw [hasWeakFDerivOn_iff]
  intro v
  have hBv : MemLp (fun z ↦ beurlingL2 ℂ (hf.toLp f) z * v + f z * conj v) 2 volume :=
    ((Lp.memLp (beurlingL2 ℂ (hf.toLp f))).mul_const v).add (hf.mul_const (conj v))
  rw [hasWeakLineDerivOn_iff ((locallyIntegrable_cauchyTransform hf1).locallyIntegrableOn _)
    (by simpa only [wirtingerCLM_apply] using
      (hBv.locallyIntegrable one_le_two).locallyIntegrableOn _)]
  intro φ hφ hφc _
  have hstep : ∀ n, ∫ z, lineDeriv ℝ φ z v • cauchyTransform (fn n) z =
      -∫ z, φ z • (beurlingL2 ℂ ((hfn_2 n).toLp (fn n)) z * v + fn n z * conj v) := by
    intro n
    have hsm : ContDiff ℝ ∞ (cauchyTransform (fn n)) :=
      (hfn_c n).contDiff_cauchyTransform (hfn_sm n)
    have hwk := hasWeakFDerivOn_of_differentiableOn (μ := volume) (Ω := ⊤)
      ((hsm.continuous_fderiv (by simp)).locallyIntegrable.locallyIntegrableOn _)
      (fun z _ ↦ (hsm.differentiable (by simp)).differentiableAt)
    have hid : ∫ z, lineDeriv ℝ φ z v • cauchyTransform (fn n) z =
        -∫ z, φ z • fderiv ℝ (cauchyTransform (fn n)) z v :=
      (hasWeakFDerivOn_iff.mp hwk v).integral_lineDeriv_smul_eq_neg_integral_smul
        ⟨φ, hφ, hφc, Set.subset_univ _⟩
    rw [hid]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [(hfn_c n).wirtingerDeriv_cauchyTransform_ae_eq_beurlingL2 (hfn_sm n)]
      with z hz
    rw [← wirtingerCLM_fderiv, wirtingerCLM_apply, hz,
      (hfn_c n).conjWirtingerDeriv_cauchyTransform ((hfn_sm n).of_le (by simp)) z]
  -- Left-hand side limit via the `L¹(K)` Cauchy transform bound.
  have hlhs : Tendsto (fun n ↦ ∫ z, lineDeriv ℝ φ z v • cauchyTransform (fn n) z) atTop
      (𝓝 (∫ z, lineDeriv ℝ φ z v • cauchyTransform f z)) := by
    have hld_cont : Continuous (fun z ↦ lineDeriv ℝ φ z v) := by
      have : (fun z ↦ lineDeriv ℝ φ z v) = fun z ↦ fderiv ℝ φ z v := funext fun z ↦
        (hφ.differentiable (by simp) z).lineDeriv_eq_fderiv
      rw [this]
      exact (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hld_c : HasCompactSupport (fun z ↦ lineDeriv ℝ φ z v) :=
      HasCompactSupport.of_support_subset_isCompact hφc fun z hz ↦ by
        by_contra hnot
        exact hz (lineDeriv_of_notMem_tsupport hnot v)
    obtain ⟨M, hM⟩ := hld_c.exists_bound_of_continuous hld_cont
    set K := tsupport (fun z ↦ lineDeriv ℝ φ z v)
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
    have hKfin : volume K ≠ ⊤ := hld_c.measure_lt_top.ne
    set C_K : ℝ := Real.pi⁻¹ * (2 * Real.pi + (volume K).toReal)
    have hCK0 : 0 ≤ C_K := by positivity
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun n ↦ M * C_K * (∫⁻ z, ‖fn n z - f z‖ₑ ∂volume).toReal)
      (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_
    · have hi1 : Integrable (fun w ↦ lineDeriv ℝ φ w v • cauchyTransform (fn n) w) volume :=
        (locallyIntegrable_cauchyTransform (hfn_1 n)).integrable_smul_left_of_hasCompactSupport
          hld_cont hld_c
      have hi2 : Integrable (fun w ↦ lineDeriv ℝ φ w v • cauchyTransform f w) volume :=
        (locallyIntegrable_cauchyTransform hf1).integrable_smul_left_of_hasCompactSupport
          hld_cont hld_c
      rw [← integral_sub hi1 hi2]
      have hsub_ae : ∀ᵐ w ∂volume.restrict K,
          cauchyTransform (fn n) w - cauchyTransform f w = cauchyTransform (fn n - f) w := by
        have hp1 := (integrable_prod_sub_inv_smul (hfn_1 n) hKfin).prod_right_ae
        have hp2 := (integrable_prod_sub_inv_smul hf1 hKfin).prod_right_ae
        filter_upwards [hp1, hp2] with w hw1 hw2
        rw [cauchyTransform_apply, cauchyTransform_apply, cauchyTransform_apply,
          ← smul_sub, ← integral_sub hw1 hw2]
        congr 1
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        simp only [Pi.sub_apply, smul_eq_mul]; ring
      have hint_K : IntegrableOn (fun w ↦ cauchyTransform (fn n - f) w) K volume :=
        integrableOn_cauchyTransform ((hfn_1 n).sub hf1) hKfin
      have hL1_K : ∫⁻ w in K, ‖cauchyTransform (fn n - f) w‖ₑ ∂volume ≤
          ENNReal.ofReal C_K * ∫⁻ z, ‖fn n z - f z‖ₑ ∂volume := by
        have hstep1 : ∫⁻ w in K, ‖cauchyTransform (fn n - f) w‖ₑ ∂volume ≤
            ENNReal.ofReal Real.pi⁻¹ *
              ∫⁻ w in K, ∫⁻ z, ‖(w - z)⁻¹ • (fn n z - f z)‖ₑ ∂volume ∂volume := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_mono fun w ↦ ?_
          rw [cauchyTransform_apply, eNorm_smul, ← ofReal_norm, norm_inv, Complex.norm_real,
            Real.norm_of_nonneg Real.pi_pos.le]
          exact mul_le_mul_of_nonneg_left (eNorm_integral_le_lintegral_eNorm _) bot_le
        have hswap : ∫⁻ w in K, ∫⁻ z, ‖(w - z)⁻¹ • (fn n z - f z)‖ₑ ∂volume ∂volume =
            ∫⁻ z, ∫⁻ w in K, ‖(w - z)⁻¹ • (fn n z - f z)‖ₑ ∂volume ∂volume := by
          have hm : AEMeasurable (fun q : ℂ × ℂ ↦ ‖(q.1 - q.2)⁻¹ • (fn n q.2 - f q.2)‖ₑ)
              ((volume.restrict K).prod volume) :=
            ((measurable_fst.sub measurable_snd).inv.aestronglyMeasurable.smul
              (((hfn_1 n).sub hf1).aestronglyMeasurable.comp_snd)).eNorm
          exact lintegral_lintegral_swap hm
        have hstep2 : ∫⁻ z, ∫⁻ w in K, ‖(w - z)⁻¹ • (fn n z - f z)‖ₑ ∂volume ∂volume ≤
            (ENNReal.ofReal (2 * Real.pi) + volume K) * ∫⁻ z, ‖fn n z - f z‖ₑ ∂volume := by
          rw [← lintegral_const_mul' _ _ (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hKfin⟩)]
          refine lintegral_mono fun z ↦ ?_
          simp_rw [eNorm_smul]
          rw [lintegral_mul_const' _ _ eNorm_ne_top]
          exact mul_le_mul_of_nonneg_right (setLIntegral_enorm_sub_inv_le K z) bot_le
        have hCK_eq : ENNReal.ofReal C_K =
            ENNReal.ofReal Real.pi⁻¹ * (ENNReal.ofReal (2 * Real.pi) + volume K) := by
          dsimp only [C_K]
          rw [ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le),
            ENNReal.ofReal_add (by positivity) ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal hKfin]
        calc ∫⁻ w in K, ‖cauchyTransform (fn n - f) w‖ₑ ∂volume
            ≤ ENNReal.ofReal Real.pi⁻¹ *
                ((ENNReal.ofReal (2 * Real.pi) + volume K) * ∫⁻ z, ‖fn n z - f z‖ₑ ∂volume) :=
              hstep1.trans (mul_le_mul_of_nonneg_left (hswap.le.trans hstep2) bot_le)
          _ = ENNReal.ofReal C_K * ∫⁻ z, ‖fn n z - f z‖ₑ ∂volume := by rw [← mul_assoc, hCK_eq]
      have hnorm_set : ‖∫ w, (lineDeriv ℝ φ w v • cauchyTransform (fn n) w -
          lineDeriv ℝ φ w v • cauchyTransform f w)‖ ≤
          M * ∫ w in K, ‖cauchyTransform (fn n - f) w‖ := by
        have hset : ∫ w, (lineDeriv ℝ φ w v • cauchyTransform (fn n) w -
            lineDeriv ℝ φ w v • cauchyTransform f w) =
            ∫ w in K, lineDeriv ℝ φ w v • cauchyTransform (fn n - f) w := by
          rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw ↦ by
            have h0 : lineDeriv ℝ φ w v = 0 :=
              image_eq_zero_of_notMem_tsupport (f := fun z ↦ lineDeriv ℝ φ z v) hw
            simp [h0]]
          have hK_meas : MeasurableSet K := (isClosed_tsupport _).measurableSet
          refine setIntegral_congr_ae hK_meas ?_
          filter_upwards [(ae_restrict_iff' hK_meas).mp hsub_ae] with w hw hwK
          rw [← smul_sub, hw hwK]
        rw [hset]
        calc ‖∫ w in K, lineDeriv ℝ φ w v • cauchyTransform (fn n - f) w‖
            ≤ ∫ w in K, ‖lineDeriv ℝ φ w v • cauchyTransform (fn n - f) w‖ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ w in K, M * ‖cauchyTransform (fn n - f) w‖ := by
              refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
                (hint_K.norm.const_mul M) (ae_of_all _ fun w ↦ ?_)
              dsimp only
              rw [norm_smul]
              exact mul_le_mul_of_nonneg_right (hM w) (norm_nonneg _)
          _ = M * ∫ w in K, ‖cauchyTransform (fn n - f) w‖ := integral_const_mul M _
      have hreal_K : ∫ w in K, ‖cauchyTransform (fn n - f) w‖ ≤
          C_K * (∫⁻ z, ‖fn n z - f z‖ₑ ∂volume).toReal := by
        have hfin : ENNReal.ofReal C_K * ∫⁻ z, ‖fn n z - f z‖ₑ ∂volume ≠ ⊤ :=
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top ((hfn_1 n).sub hf1).hasFiniteIntegral.ne
        have h1 := ENNReal.toReal_mono hfin hL1_K
        rw [← ofReal_integral_norm_eq_lintegral_eNorm hint_K,
          ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _),
          ENNReal.toReal_mul, ENNReal.toReal_ofReal hCK0] at h1
        exact h1
      calc ‖∫ w, (lineDeriv ℝ φ w v • cauchyTransform (fn n) w -
            lineDeriv ℝ φ w v • cauchyTransform f w)‖
          ≤ M * ∫ w in K, ‖cauchyTransform (fn n - f) w‖ := hnorm_set
        _ ≤ M * (C_K * (∫⁻ z, ‖fn n z - f z‖ₑ ∂volume).toReal) :=
            mul_le_mul_of_nonneg_left hreal_K hM0
        _ = M * C_K * (∫⁻ z, ‖fn n z - f z‖ₑ ∂volume).toReal := by ring
    · have h0 : Tendsto (fun n ↦ (∫⁻ z, ‖fn n z - f z‖ₑ ∂volume).toReal) atTop (𝓝 0) := by
        simpa [Function.comp_def] using
          (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hfn_L1_lim
      simpa using tendsto_const_nhds.mul h0
  -- Right-hand side limit by `L²` convergence of `fn` and `B₂ (fn)`.
  have hrhs : Tendsto
      (fun n ↦ -∫ z, φ z • (beurlingL2 ℂ ((hfn_2 n).toLp (fn n)) z * v + fn n z * conj v))
      atTop (𝓝 (-∫ z, φ z • (beurlingL2 ℂ (hf.toLp f) z * v + f z * conj v))) := by
    refine Tendsto.neg ?_
    have hφ_mem : MemLp (fun z ↦ (φ z : ℂ)) 2 volume :=
      (Complex.ofRealCLM.continuous.comp hφ.continuous).memLp_of_hasCompactSupport
        (hφc.comp_left Complex.ofReal_zero)
    have hpair : ∀ (gn : ℕ → ℂ → ℂ) (g : ℂ → ℂ),
        (∀ n, MemLp (gn n) 2 volume) → MemLp g 2 volume →
        Tendsto (fun n ↦ eLpNorm (gn n - g) 2 volume) atTop (𝓝 0) →
        Tendsto (fun n ↦ ∫ z, φ z • gn n z) atTop (𝓝 (∫ z, φ z • g z)) := by
      intro gn g hgn hg hlim
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero
        (g := fun n ↦ (eLpNorm (fun z ↦ (φ z : ℂ)) 2 volume).toReal *
          (eLpNorm (gn n - g) 2 volume).toReal)
        (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_
      · have hi1 : Integrable (fun z ↦ φ z • gn n z) volume :=
          ((hgn n).locallyIntegrable one_le_two).integrable_smul_left_of_hasCompactSupport
            hφ.continuous hφc
        have hi2 : Integrable (fun z ↦ φ z • g z) volume :=
          (hg.locallyIntegrable one_le_two).integrable_smul_left_of_hasCompactSupport
            hφ.continuous hφc
        rw [← integral_sub hi1 hi2]
        have hsub : Integrable (fun z ↦ φ z • (gn n z - g z)) volume :=
          (hi1.sub hi2).congr (ae_of_all _ fun z ↦ by simp [Pi.sub_apply, smul_sub])
        have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq volume
          ((Real.holderConjugate_iff (p := 2) (q := 2)).mpr ⟨by norm_num, by norm_num⟩)
          (f := fun z ↦ ‖(φ z : ℂ)‖ₑ) (g := fun z ↦ ‖gn n z - g z‖ₑ)
          hφ_mem.aestronglyMeasurable.eNorm ((hgn n).sub hg).aestronglyMeasurable.eNorm
        have hfin : eLpNorm (fun z ↦ (φ z : ℂ)) 2 volume * eLpNorm (gn n - g) 2 volume ≠ ⊤ :=
          ENNReal.mul_ne_top hφ_mem.eLpNorm_ne_top ((hgn n).sub hg).eLpNorm_ne_top
        have htoR := ENNReal.toReal_mono hfin (by
          calc ∫⁻ z, ‖φ z • (gn n z - g z)‖ₑ ∂volume
              = ∫⁻ z, ‖(φ z : ℂ)‖ₑ * ‖gn n z - g z‖ₑ ∂volume := by
                refine lintegral_congr fun z ↦ ?_
                rw [show φ z • (gn n z - g z) = (φ z : ℂ) * (gn n z - g z) from
                  Complex.real_smul .., eNorm_mul]
            _ ≤ (∫⁻ z, ‖(φ z : ℂ)‖ₑ ^ (2 : ℝ) ∂volume) ^ (1 / (2 : ℝ)) *
                (∫⁻ z, ‖gn n z - g z‖ₑ ^ (2 : ℝ) ∂volume) ^ (1 / (2 : ℝ)) := hholder
            _ = eLpNorm (fun z ↦ (φ z : ℂ)) 2 volume * eLpNorm (gn n - g) 2 volume := by
                rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
                  hφ_mem.aestronglyMeasurable,
                  eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
                  ((hgn n).sub hg).aestronglyMeasurable]
                simp)
        rw [← ofReal_integral_norm_eq_lintegral_eNorm hsub,
          ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _), ENNReal.toReal_mul] at htoR
        calc ‖∫ z, (φ z • gn n z - φ z • g z)‖
            = ‖∫ z, φ z • (gn n z - g z)‖ := by
              congr 1; exact integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only; rw [smul_sub])
          _ ≤ ∫ z, ‖φ z • (gn n z - g z)‖ := norm_integral_le_integral_norm _
          _ ≤ _ := htoR
      · have h0 : Tendsto (fun n ↦ (eLpNorm (gn n - g) 2 volume).toReal) atTop (𝓝 0) := by
          simpa [Function.comp_def] using
            (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hlim
        simpa using tendsto_const_nhds.mul h0
    have hsm : ∀ (a : ℝ) (b c : ℂ), a • (b * c) = (a • b) * c := fun a b c ↦ by
      rw [Complex.real_smul, Complex.real_smul, mul_assoc]
    have h1 := (hpair (fun n ↦ (beurlingL2 ℂ ((hfn_2 n).toLp (fn n)) : ℂ → ℂ))
      (beurlingL2 ℂ (hf.toLp f) : ℂ → ℂ)
      (fun n ↦ Lp.memLp _) (Lp.memLp _) hB_lim).mul_const v
    have h2 := (hpair fn f hfn_2 hf hfn_lim).mul_const (conj v)
    have hsum := h1.add h2
    refine (hsum.congr' (Eventually.of_forall fun n ↦ ?_)).trans_eq ?_
    · have hi1 : Integrable (fun z ↦ φ z • (beurlingL2 ℂ ((hfn_2 n).toLp (fn n)) z * v)) volume :=
        (((Lp.memLp _).mul_const v).locallyIntegrable
          one_le_two).integrable_smul_left_of_hasCompactSupport hφ.continuous hφc
      have hi2 : Integrable (fun z ↦ φ z • (fn n z * conj v)) volume :=
        (((hfn_2 n).mul_const (conj v)).locallyIntegrable
          one_le_two).integrable_smul_left_of_hasCompactSupport hφ.continuous hφc
      symm
      simp_rw [smul_add]
      rw [integral_add hi1 hi2]
      simp_rw [hsm, integral_mul_const]
    · have hi1 : Integrable (fun z ↦ φ z • (beurlingL2 ℂ (hf.toLp f) z * v)) volume :=
        (((Lp.memLp _).mul_const v).locallyIntegrable
          one_le_two).integrable_smul_left_of_hasCompactSupport hφ.continuous hφc
      have hi2 : Integrable (fun z ↦ φ z • (f z * conj v)) volume :=
        ((hf.mul_const (conj v)).locallyIntegrable
          one_le_two).integrable_smul_left_of_hasCompactSupport hφ.continuous hφc
      symm
      simp_rw [smul_add]
      rw [integral_add hi1 hi2]
      simp_rw [hsm, integral_mul_const]
  exact tendsto_nhds_unique hlhs (hrhs.congr fun n ↦ (hstep n).symm)

/-- Product of smooth cutoffs avoiding a finite set `S`: `η S z = ∏ s ∈ S, (1 - ρ s z)` has
`0 ≤ η S ≤ 1`, vanishes on `closedBall s r` for every `s ∈ S`, and satisfies
`‖fderiv ℝ (η S) z‖ ≤ ∑ s ∈ S, ‖fderiv ℝ (ρ s) z‖`. -/
private theorem finset_prod_one_sub_cutoff_props {S : Finset ℂ} {ρ : ℂ → ℂ → ℝ}
    (hsm : ∀ s ∈ S, ContDiff ℝ ∞ (ρ s)) (hrng : ∀ s ∈ S, ∀ z, 0 ≤ ρ s z ∧ ρ s z ≤ 1) :
    let η : ℂ → ℝ := fun z ↦ ∏ s ∈ S, (1 - ρ s z)
    ContDiff ℝ ∞ η ∧ (∀ z, 0 ≤ η z ∧ η z ≤ 1) ∧
      (∀ z, ‖fderiv ℝ η z‖ ≤ ∑ s ∈ S, ‖fderiv ℝ (ρ s) z‖) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨contDiff_const, fun _ ↦ ⟨zero_le_one, le_rfl⟩, fun z ↦ ?_⟩
    simp
  | insert a t hat ih =>
    obtain ⟨ht_sm, ht_rng, ht_fd⟩ := ih (fun s hs ↦ hsm s (Finset.mem_insert_of_mem hs))
      (fun s hs ↦ hrng s (Finset.mem_insert_of_mem hs))
    have ha_sm : ContDiff ℝ ∞ (ρ a) := hsm a (Finset.mem_insert_self a t)
    have ha_rng : ∀ z, 0 ≤ ρ a z ∧ ρ a z ≤ 1 := hrng a (Finset.mem_insert_self a t)
    have heq : (fun z ↦ ∏ s ∈ insert a t, (1 - ρ s z)) =
        fun z ↦ (1 - ρ a z) * ∏ s ∈ t, (1 - ρ s z) :=
      funext fun z ↦ Finset.prod_insert hat
    refine ⟨by rw [heq]; exact (contDiff_const.sub ha_sm).mul ht_sm, fun z ↦ ?_, fun z ↦ ?_⟩
    · dsimp only
      rw [Finset.prod_insert hat]
      have h1 : 0 ≤ 1 - ρ a z := sub_nonneg.mpr (ha_rng z).2
      have h2 : 1 - ρ a z ≤ 1 := by linarith [(ha_rng z).1]
      exact ⟨mul_nonneg h1 (ht_rng z).1,
        (mul_le_mul h2 (ht_rng z).2 (ht_rng z).1 zero_le_one).trans_eq (one_mul 1)⟩
    · rw [heq, Finset.sum_insert hat]
      have h1 : HasFDerivAt (fun w ↦ 1 - ρ a w) (-(fderiv ℝ (ρ a) z)) z := by
        have hc := (hasFDerivAt_const (1 : ℝ) z).sub
          ((ha_sm.differentiable (by simp) z).hasFDerivAt)
        rw [zero_sub] at hc
        exact hc
      have h2 : HasFDerivAt (fun w ↦ ∏ s ∈ t, (1 - ρ s w))
          (fderiv ℝ (fun w ↦ ∏ s ∈ t, (1 - ρ s w)) z) z :=
        (ht_sm.differentiable (by simp) z).hasFDerivAt
      have hmul := (h1.mul h2).fderiv
      change fderiv ℝ (fun w ↦ (1 - ρ a w) * ∏ s ∈ t, (1 - ρ s w)) z = _ at hmul
      rw [hmul]
      have h1a : ‖1 - ρ a z‖ ≤ 1 := by
        rw [Real.norm_of_nonneg (sub_nonneg.mpr (ha_rng z).2)]; linarith [(ha_rng z).1]
      have h1t : ‖∏ s ∈ t, (1 - ρ s z)‖ ≤ 1 := by
        rw [Real.norm_of_nonneg (ht_rng z).1]; exact (ht_rng z).2
      calc ‖(1 - ρ a z) • fderiv ℝ (fun w ↦ ∏ s ∈ t, (1 - ρ s w)) z +
            (∏ s ∈ t, (1 - ρ s z)) • (-(fderiv ℝ (ρ a) z))‖
          ≤ ‖(1 - ρ a z) • fderiv ℝ (fun w ↦ ∏ s ∈ t, (1 - ρ s w)) z‖ +
              ‖(∏ s ∈ t, (1 - ρ s z)) • (-(fderiv ℝ (ρ a) z))‖ := norm_add_le _ _
        _ = ‖1 - ρ a z‖ * ‖fderiv ℝ (fun w ↦ ∏ s ∈ t, (1 - ρ s w)) z‖ +
              ‖∏ s ∈ t, (1 - ρ s z)‖ * ‖fderiv ℝ (ρ a) z‖ := by
            rw [norm_smul, norm_smul, norm_neg]
        _ ≤ 1 * (∑ s ∈ t, ‖fderiv ℝ (ρ s) z‖) + 1 * ‖fderiv ℝ (ρ a) z‖ := by
            gcongr; exact ht_fd z
        _ = ‖fderiv ℝ (ρ a) z‖ + ∑ s ∈ t, ‖fderiv ℝ (ρ s) z‖ := by ring

/-- **Removable finite singular set for weak derivatives**: if `φ : ℂ → ℂ` is continuous on `ℂ`,
`C¹` off a finite set `S : Finset ℂ`, and `fderiv ℝ φ` is locally integrable on `ℂ`, then
`HasWeakFDerivOn volume ⊤ φ (fderiv ℝ φ)` holds globally on `ℂ`. -/
theorem hasWeakFDerivOn_of_contDiffOn_compl_finite {S : Finset ℂ} {φ : ℂ → ℂ}
    (hφ_cont : Continuous φ) (hφ_c1 : ContDiffOn ℝ 1 φ (S : Set ℂ)ᶜ)
    (hfd_loc : LocallyIntegrable (fderiv ℝ φ) volume) :
    HasWeakFDerivOn volume ⊤ φ (fderiv ℝ φ) := by
  classical
  set Ω₀ : TopologicalSpace.Opens ℂ := ⟨(S : Set ℂ)ᶜ, S.finite_toSet.isClosed.isOpen_compl⟩
  have hwk0 : HasWeakFDerivOn volume Ω₀ φ (fderiv ℝ φ) :=
    hasWeakFDerivOn_of_differentiableOn (hfd_loc.locallyIntegrableOn _) fun z hz ↦
      (hφ_c1.contDiffAt (Ω₀.isOpen.mem_nhds hz)).differentiableAt one_ne_zero
  obtain ⟨C₀, hC₀, hcut⟩ := TauCeti.exists_cutoff_fderiv_bound (E := ℂ)
  rw [hasWeakFDerivOn_iff]
  intro v
  have hfd_v : LocallyIntegrable (fun z ↦ fderiv ℝ φ z v) volume := by
    rw [locallyIntegrable_iff]
    intro K hK
    exact (ContinuousLinearMap.apply ℝ ℂ v).integrable_comp (hfd_loc.integrableOn_isCompact hK)
  rw [hasWeakLineDerivOn_iff (hφ_cont.locallyIntegrable.locallyIntegrableOn _)
    (hfd_v.locallyIntegrableOn _)]
  intro ψ hψ hψc _
  -- Build shrinking smooth cutoffs `η n` vanishing near `S`.
  let r : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hr_pos : ∀ n, 0 < r n := fun n ↦ by dsimp [r]; positivity
  choose ρ ρ' hρ_sm hρ_rng hρ_one hρ_zero hρ_fd hρ_bd using fun s n ↦ hcut s (r n) (hr_pos n)
  set η : ℕ → ℂ → ℝ := fun n z ↦ ∏ s ∈ S, (1 - ρ s n z)
  have hη_props : ∀ n, ContDiff ℝ ∞ (η n) ∧ (∀ z, 0 ≤ η n z ∧ η n z ≤ 1) ∧
      (∀ z, ‖fderiv ℝ (η n) z‖ ≤ ∑ s ∈ S, ‖fderiv ℝ (ρ s n) z‖) := fun n ↦
    finset_prod_one_sub_cutoff_props (fun s _ ↦ by simpa using hρ_sm s n ⊤) (fun s _ ↦ hρ_rng s n)
  have hη_zero_ball : ∀ n, ∀ s ∈ S, ∀ z ∈ ball s (r n), η n z = 0 := by
    intro n s hs z hz
    dsimp only [η]
    exact Finset.prod_eq_zero hs (by rw [hρ_one s n z (ball_subset_closedBall hz), sub_self])
  have hη_lim : ∀ z, z ∉ (S : Set ℂ) → Tendsto (fun n ↦ η n z) atTop (𝓝 1) := by
    intro z hz
    refine tendsto_const_nhds.congr' ?_
    have hdist_pos : ∀ s ∈ S, 0 < dist z s := fun s hs ↦
      dist_pos.mpr fun heq ↦ hz (by simpa [heq] using hs)
    have hEv : ∀ s ∈ S, ∀ᶠ n in atTop, ρ s n z = 0 := by
      intro s hs
      have hlim : Tendsto (fun n ↦ 2 * r n) atTop (𝓝 0) := by
        have h1 : Tendsto r atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using h1.const_mul 2
      filter_upwards [hlim.eventually (Iio_mem_nhds (hdist_pos s hs))] with n hn
      exact hρ_zero s n z hn
    filter_upwards [(Filter.eventually_all_finset S).mpr hEv] with n hn
    dsimp only [η]
    symm
    exact Finset.prod_eq_one fun s hs ↦ by rw [hn s hs, sub_zero]
  have hS_null : volume (S : Set ℂ) = 0 := S.finite_toSet.measure_zero volume
  have hη_ae_lim : ∀ᵐ z ∂volume, Tendsto (fun n ↦ η n z) atTop (𝓝 1) := by
    filter_upwards [compl_mem_ae_iff.mpr hS_null] with z hz
    exact hη_lim z hz
  -- For each `n`, `ψ_n = η n * ψ` is a valid test function on `Ω₀ = Sᶜ`.
  have hstep : ∀ n,
      (∫ z, (η n z * lineDeriv ℝ ψ z v) • φ z) +
        (∫ z, (lineDeriv ℝ (η n) z v * ψ z) • φ z) =
      -∫ z, (η n z * ψ z) • fderiv ℝ φ z v := by
    intro n
    set ψn : ℂ → ℝ := fun z ↦ η n z * ψ z
    have hψn_sm : ContDiff ℝ ∞ ψn := (hη_props n).1.mul hψ
    have hψn_c : HasCompactSupport ψn := hψc.mul_left
    have hψn_sub : tsupport ψn ⊆ (Ω₀ : Set ℂ) := by
      intro z hz hmem
      have hopen : IsOpen (⋃ s ∈ S, ball s (r n)) := isOpen_biUnion fun _ _ ↦ isOpen_ball
      have hzU : z ∈ ⋃ s ∈ S, ball s (r n) := Set.mem_biUnion hmem (mem_ball_self (hr_pos n))
      have hev0 : ψn =ᶠ[𝓝 z] 0 := by
        filter_upwards [hopen.mem_nhds hzU] with w hw
        rcases Set.mem_iUnion₂.mp hw with ⟨s, hs, hws⟩
        simp [ψn, hη_zero_ball n s hs w hws]
      exact (notMem_tsupport_iff_eventuallyEq.mpr hev0) hz
    have hid := (hasWeakFDerivOn_iff.mp hwk0 v).integral_lineDeriv_smul_eq_neg_integral_smul
      ⟨ψn, hψn_sm, hψn_c, hψn_sub⟩
    have hld_prod : ∀ z, lineDeriv ℝ ψn z v =
        η n z * lineDeriv ℝ ψ z v + lineDeriv ℝ (η n) z v * ψ z := by
      intro z
      have hd1 := ((hη_props n).1.differentiable (by simp) z).hasFDerivAt
      have hd2 := (hψ.differentiable (by simp) z).hasFDerivAt
      have hpf := (hd1.mul hd2).fderiv
      change fderiv ℝ ψn z = _ at hpf
      rw [(hψn_sm.differentiable (by simp) z).lineDeriv_eq_fderiv, hpf,
        ((hη_props n).1.differentiable (by simp) z).lineDeriv_eq_fderiv,
        (hψ.differentiable (by simp) z).lineDeriv_eq_fderiv]
      simp [mul_comm]
    have hld_cont : Continuous (fun z ↦ lineDeriv ℝ ψ z v) := by
      have : (fun z ↦ lineDeriv ℝ ψ z v) = fun z ↦ fderiv ℝ ψ z v := funext fun z ↦
        (hψ.differentiable (by simp) z).lineDeriv_eq_fderiv
      rw [this]; exact (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hldη_cont : Continuous (fun z ↦ lineDeriv ℝ (η n) z v) := by
      have : (fun z ↦ lineDeriv ℝ (η n) z v) = fun z ↦ fderiv ℝ (η n) z v := funext fun z ↦
        ((hη_props n).1.differentiable (by simp) z).lineDeriv_eq_fderiv
      rw [this]; exact ((hη_props n).1.continuous_fderiv (by simp)).clm_apply continuous_const
    have hi1 : Integrable (fun z ↦ (η n z * lineDeriv ℝ ψ z v) • φ z) volume := by
      refine hφ_cont.locallyIntegrable.integrable_smul_left_of_hasCompactSupport
        ((hη_props n).1.continuous.mul hld_cont) ?_
      exact HasCompactSupport.of_support_subset_isCompact hψc fun z hz ↦ by
        by_contra hnot
        exact hz (by simp [lineDeriv_of_notMem_tsupport hnot v])
    have hi2 : Integrable (fun z ↦ (lineDeriv ℝ (η n) z v * ψ z) • φ z) volume :=
      hφ_cont.locallyIntegrable.integrable_smul_left_of_hasCompactSupport
        (hldη_cont.mul hψ.continuous) hψc.mul_left
    have hsum_eq : ∫ z, lineDeriv ℝ ψn z v • φ z =
        (∫ z, (η n z * lineDeriv ℝ ψ z v) • φ z) +
          (∫ z, (lineDeriv ℝ (η n) z v * ψ z) • φ z) := by
      rw [← integral_add hi1 hi2]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      dsimp only
      rw [hld_prod z, add_smul]
    exact hsum_eq.symm.trans hid
  -- Limit of the first LHS term via Dominated Convergence.
  have hld_cont : Continuous (fun z ↦ lineDeriv ℝ ψ z v) := by
    have : (fun z ↦ lineDeriv ℝ ψ z v) = fun z ↦ fderiv ℝ ψ z v := funext fun z ↦
      (hψ.differentiable (by simp) z).lineDeriv_eq_fderiv
    rw [this]; exact (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hld_c : HasCompactSupport (fun z ↦ lineDeriv ℝ ψ z v) :=
    HasCompactSupport.of_support_subset_isCompact hψc fun z hz ↦ by
      by_contra hnot; exact hz (lineDeriv_of_notMem_tsupport hnot v)
  have hlim1 : Tendsto (fun n ↦ ∫ z, (η n z * lineDeriv ℝ ψ z v) • φ z) atTop
      (𝓝 (∫ z, lineDeriv ℝ ψ z v • φ z)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun z ↦ ‖lineDeriv ℝ ψ z v • φ z‖)
      (fun n ↦ (((hη_props n).1.continuous.mul hld_cont).smul hφ_cont).aestronglyMeasurable)
      (hφ_cont.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hld_cont hld_c).norm
      (fun n ↦ ae_of_all _ fun z ↦ ?_) ?_
    · rw [mul_smul, norm_smul, Real.norm_of_nonneg ((hη_props n).2.1 z).1]
      exact mul_le_of_le_one_left (norm_nonneg _) ((hη_props n).2.1 z).2
    · filter_upwards [hη_ae_lim] with z hz
      simpa only [one_mul] using (hz.mul_const (lineDeriv ℝ ψ z v)).smul tendsto_const_nhds
  -- Limit of the second LHS term (`O(r n) → 0`).
  have hlim2 : Tendsto (fun n ↦ ∫ z, (lineDeriv ℝ (η n) z v * ψ z) • φ z) atTop (𝓝 0) := by
    have hψφ_c : HasCompactSupport (fun z ↦ ψ z • φ z) :=
      HasCompactSupport.of_support_subset_isCompact hψc fun z hz ↦
        subset_tsupport ψ fun h0 ↦ hz (by simp [h0])
    obtain ⟨M, hM⟩ := hψφ_c.exists_bound_of_continuous (hψ.continuous.smul hφ_cont)
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
    set V₁ : ℝ := (volume (ball (0 : ℂ) 1)).toReal
    have hV₁0 : 0 ≤ V₁ := ENNReal.toReal_nonneg
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero
      (g := fun n ↦ M * ‖v‖ * ((S.card : ℝ) * (C₀ * (r n)⁻¹ * ((2 * r n) ^ 2 * V₁))))
      (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_
    · have hρ_fd_bd : ∀ s ∈ S, ∀ z,
          ‖fderiv ℝ (ρ s n) z‖ ≤ (closedBall s (2 * r n)).indicator (fun _ ↦ C₀ * (r n)⁻¹) z := by
        intro s _ z
        by_cases hz : z ∈ closedBall s (2 * r n)
        · rw [Set.indicator_of_mem hz, (hρ_fd s n z).fderiv]; exact hρ_bd s n z
        · rw [Set.indicator_of_notMem hz]
          have hgt : 2 * r n < dist z s := by simpa [mem_closedBall, not_le] using hz
          have hopen : IsOpen {w : ℂ | 2 * r n < dist w s} :=
            isOpen_lt continuous_const (continuous_id.dist continuous_const)
          have hev0 : ρ s n =ᶠ[𝓝 z] 0 := by
            filter_upwards [hopen.mem_nhds hgt] with w hw
            exact hρ_zero s n w hw
          rw [hev0.fderiv_eq, show (0 : ℂ → ℝ) = Function.const ℂ (0 : ℝ) from rfl,
            fderiv_const, Pi.zero_apply, norm_zero]
      have hint_ind : ∀ s ∈ S, Integrable
          ((closedBall s (2 * r n)).indicator (fun _ : ℂ ↦ C₀ * (r n)⁻¹)) volume := fun s _ ↦
        (integrable_indicator_iff isClosed_closedBall.measurableSet).mpr
          (integrableOn_const (isCompact_closedBall s (2 * r n)).measure_lt_top.ne)
      have hint_sum : Integrable (fun z ↦ M * ‖v‖ *
          ∑ s ∈ S, (closedBall s (2 * r n)).indicator (fun _ : ℂ ↦ C₀ * (r n)⁻¹) z) volume :=
        (integrable_finsetSum S hint_ind).const_mul (M * ‖v‖)
      calc ‖∫ z, (lineDeriv ℝ (η n) z v * ψ z) • φ z‖
          ≤ ∫ z, ‖(lineDeriv ℝ (η n) z v * ψ z) • φ z‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ z, M * ‖v‖ *
              ∑ s ∈ S, (closedBall s (2 * r n)).indicator (fun _ : ℂ ↦ C₀ * (r n)⁻¹) z := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) hint_sum
              (ae_of_all _ fun z ↦ ?_)
            dsimp only
            rw [mul_smul, norm_smul,
              ((hη_props n).1.differentiable (by simp) z).lineDeriv_eq_fderiv]
            have h1 : ‖fderiv ℝ (η n) z v‖ ≤
                (∑ s ∈ S, (closedBall s (2 * r n)).indicator (fun _ : ℂ ↦ C₀ * (r n)⁻¹) z) * ‖v‖ :=
              ((fderiv ℝ (η n) z).le_opNorm v).trans (mul_le_mul_of_nonneg_right
                (((hη_props n).2.2 z).trans (Finset.sum_le_sum fun s hs ↦ hρ_fd_bd s hs z))
                (norm_nonneg v))
            have h2 : ‖ψ z • φ z‖ ≤ M := hM z
            calc ‖fderiv ℝ (η n) z v‖ * ‖ψ z • φ z‖
                ≤ ((∑ s ∈ S, (closedBall s (2 * r n)).indicator (fun _ : ℂ ↦ C₀ * (r n)⁻¹) z) *
                    ‖v‖) * M :=
                  mul_le_mul h1 h2 (norm_nonneg _) (by
                    refine mul_nonneg (Finset.sum_nonneg fun s _ ↦ ?_) (norm_nonneg _)
                    by_cases hz : z ∈ closedBall s (2 * r n)
                    · rw [Set.indicator_of_mem hz]; positivity
                    · rw [Set.indicator_of_notMem hz])
              _ = M * ‖v‖ *
                    ∑ s ∈ S, (closedBall s (2 * r n)).indicator (fun _ : ℂ ↦ C₀ * (r n)⁻¹) z := by
                  ring
        _ = M * ‖v‖ * ∑ s ∈ S,
              ∫ z, (closedBall s (2 * r n)).indicator (fun _ : ℂ ↦ C₀ * (r n)⁻¹) z := by
            rw [integral_const_mul, integral_finsetSum S hint_ind]
        _ = M * ‖v‖ * ((S.card : ℝ) * (C₀ * (r n)⁻¹ * ((2 * r n) ^ 2 * V₁))) := by
            congr 1
            have hterm : ∀ s ∈ S,
                ∫ z, (closedBall s (2 * r n)).indicator (fun _ : ℂ ↦ C₀ * (r n)⁻¹) z =
                  C₀ * (r n)⁻¹ * ((2 * r n) ^ 2 * V₁) := fun s _ ↦ by
              rw [integral_indicator_const _ isClosed_closedBall.measurableSet, smul_eq_mul,
                mul_comm]
              congr 1
              rw [Measure.real, Measure.addHaar_closedBall volume s (by positivity : 0 ≤ 2 * r n),
                Complex.finrank_real_complex, ENNReal.toReal_mul,
                ENNReal.toReal_ofReal (by positivity)]
            rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    · have hsimp : (fun n ↦ M * ‖v‖ * ((S.card : ℝ) * (C₀ * (r n)⁻¹ * ((2 * r n) ^ 2 * V₁)))) =
          fun n ↦ (M * ‖v‖ * (S.card : ℝ) * C₀ * 4 * V₁) * r n := funext fun n ↦ by
        have hrne : r n ≠ 0 := (hr_pos n).ne'
        field_simp [hrne]; ring
      rw [hsimp]
      have h1 : Tendsto r atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using h1.const_mul (M * ‖v‖ * (S.card : ℝ) * C₀ * 4 * V₁)
  -- Limit of the RHS via Dominated Convergence.
  have hlimR : Tendsto (fun n ↦ -∫ z, (η n z * ψ z) • fderiv ℝ φ z v) atTop
      (𝓝 (-∫ z, ψ z • fderiv ℝ φ z v)) := by
    refine Tendsto.neg ?_
    refine tendsto_integral_of_dominated_convergence
      (fun z ↦ ‖ψ z • fderiv ℝ φ z v‖)
      (fun n ↦ (((hη_props n).1.continuous.mul hψ.continuous).aestronglyMeasurable.smul
        hfd_v.aestronglyMeasurable))
      (hfd_v.integrable_smul_left_of_hasCompactSupport hψ.continuous hψc).norm
      (fun n ↦ ae_of_all _ fun z ↦ ?_) ?_
    · rw [mul_smul, norm_smul, Real.norm_of_nonneg ((hη_props n).2.1 z).1]
      exact mul_le_of_le_one_left (norm_nonneg _) ((hη_props n).2.1 z).2
    · filter_upwards [hη_ae_lim] with z hz
      simpa only [one_mul] using (hz.mul_const (ψ z)).smul tendsto_const_nhds
  have hlhs_tot : Tendsto (fun n ↦ (∫ z, (η n z * lineDeriv ℝ ψ z v) • φ z) +
      (∫ z, (lineDeriv ℝ (η n) z v * ψ z) • φ z)) atTop
      (𝓝 (∫ z, lineDeriv ℝ ψ z v • φ z)) := by
    simpa only [add_zero] using hlim1.add hlim2
  exact tendsto_nhds_unique hlhs_tot (hlimR.congr fun n ↦ (hstep n).symm)

/-- **`L²` uniqueness across finite singular sets**: if `φ : ℂ ≃ₜ ℂ` satisfies `φ z - z → 0` at
`∞`, is `C¹` off a finite set `S : Finset ℂ`, and satisfies `∂̄φ = μ * ∂φ` on `Sᶜ` where `μ` is
compactly supported in `closedBall 0 R` with `‖μ‖ ≤ k < 1` a.e., then `φ` agrees everywhere with
`compactBeltramiHomeo μ`. -/
theorem eq_compactBeltramiHomeo_of_contDiffOn_compl_finite {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    (hp2 : 2 < p) {k R : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hcontr : k * ‖beurlingLp (F := ℂ) (p : ℝ≥0∞)
      (by exact_mod_cast (one_lt_two.trans hp2)) ENNReal.coe_ne_top‖ < 1)
    {μ : ℂ → ℂ} (hμm : AEStronglyMeasurable μ volume) (hμb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ k)
    (hsupp : Function.support μ ⊆ closedBall (0 : ℂ) R)
    {φ : ℂ ≃ₜ ℂ} (hφ_inf : Tendsto (fun z ↦ φ z - z) (cocompact ℂ) (𝓝 0))
    {S : Finset ℂ} (hφ_c1 : ContDiffOn ℝ 1 φ (S : Set ℂ)ᶜ)
    (hφ_belt : ∀ z ∉ (S : Set ℂ), conjWirtingerDeriv φ z 1 = μ z * wirtingerDeriv φ z 1) :
    ∀ z, φ z = compactBeltramiHomeo hp2 hk0 hk1 hμm hμb hsupp hcontr z := by
  classical
  have h12 : (1 : ℝ≥0∞) < 2 := by norm_num
  have hp1 : (1 : ℝ≥0∞) < (p : ℝ≥0∞) := by exact_mod_cast (one_lt_two.trans hp2)
  have h2p : (2 : ℝ≥0∞) ≤ (p : ℝ≥0∞) := by exact_mod_cast hp2.le
  have hS_null : volume (S : Set ℂ) = 0 := S.finite_toSet.measure_zero volume
  have hopenS : IsOpen (S : Set ℂ)ᶜ := S.finite_toSet.isClosed.isOpen_compl
  -- Step 1: Area formula gives `fderiv ℝ φ ∈ L²_loc(ℂ)`.
  have hfd_meas : AEStronglyMeasurable (fderiv ℝ φ) volume := by
    have hcont : ContinuousOn (fderiv ℝ φ) (S : Set ℂ)ᶜ :=
      hφ_c1.continuousOn_fderiv_of_isOpen hopenS le_rfl
    have h1 : AEStronglyMeasurable (fderiv ℝ φ) (volume.restrict (S : Set ℂ)ᶜ) :=
      hcont.aestronglyMeasurable hopenS.measurableSet
    have hae_compl : ∀ᵐ x ∂volume, x ∈ (S : Set ℂ)ᶜ :=
      ae_iff.mpr (by simpa using hS_null)
    rwa [Measure.restrict_eq_self_of_ae_mem hae_compl] at h1
  have hfd_L2_ball : ∀ M : ℝ, MemLp (fderiv ℝ φ) 2 (volume.restrict (closedBall (0 : ℂ) M)) := by
    intro M
    set U : Set ℂ := closedBall (0 : ℂ) M \ (S : Set ℂ)
    have hU_meas : MeasurableSet U :=
      isClosed_closedBall.measurableSet.diff S.finite_toSet.measurableSet
    have hU_ae : (volume.restrict (closedBall (0 : ℂ) M)) = volume.restrict U := by
      refine Measure.restrict_congr_set ?_
      rw [ae_eq_set]
      exact ⟨measure_mono_null (fun z hz ↦ by
          by_contra hnot; exact hz.2 ⟨hz.1, hnot⟩) hS_null,
        measure_mono_null (fun z hz ↦ (hz.2 hz.1.1).elim) measure_empty⟩
    have harea : ∫⁻ z in U, ENNReal.ofReal |(fderiv ℝ φ z).det| ∂volume < ⊤ := by
      have h1 := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul (μ := volume)
        hU_meas (fun z hz ↦ ((hφ_c1.contDiffAt (hopenS.mem_nhds hz.2)).differentiableAt
          one_ne_zero).hasFDerivAt.hasFDerivWithinAt)
        (φ.injective.injOn) (fun _ ↦ (1 : ℝ≥0∞))
      simp only [mul_one, setLIntegral_one] at h1
      rw [← h1]
      refine (measure_mono (Set.image_mono Set.sdiff_subset)).trans_lt ?_
      exact ((isCompact_closedBall (0 : ℂ) M).image φ.continuous).measure_lt_top
    set Ck : ℝ := (1 + k) ^ 2 / (1 - k ^ 2)
    have h1mk : 0 < 1 - k ^ 2 := by nlinarith
    have hCk0 : 0 ≤ Ck := by positivity
    have hpt : ∀ᵐ z ∂volume.restrict U,
        ‖fderiv ℝ φ z‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal Ck * ENNReal.ofReal |(fderiv ℝ φ z).det| := by
      have hμ_U : ∀ᵐ z ∂volume.restrict U, ‖μ z‖ ≤ k := ae_restrict_of_ae hμb
      filter_upwards [hμ_U, ae_restrict_mem hU_meas] with z hμz hzU
      have hbelt := hφ_belt z hzU.2
      have hdet : (fderiv ℝ φ z).det = (1 - ‖μ z‖ ^ 2) * ‖wirtingerDeriv φ z 1‖ ^ 2 := by
        rw [← wirtingerCLM_fderiv, hbelt]
        change (wirtingerCLM (wirtingerDeriv φ z 1)
          (μ z * wirtingerDeriv φ z 1)).toLinearMap.det = _
        rw [det_wirtingerCLM, norm_mul, mul_pow]; ring
      have hdet0 : 0 ≤ (fderiv ℝ φ z).det := by
        rw [hdet]
        have : ‖μ z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (μ z)]
        exact mul_nonneg (by linarith) (sq_nonneg _)
      have hnorm_le : ‖fderiv ℝ φ z‖ ≤ (1 + k) * ‖wirtingerDeriv φ z 1‖ := by
        have h1 : ‖fderiv ℝ φ z‖ ≤ ‖wirtingerDeriv φ z 1‖ + ‖conjWirtingerDeriv φ z 1‖ := by
          rw [ContinuousLinearMap.opNorm_le_iff (by positivity)]
          intro v
          rw [← wirtingerCLM_fderiv, wirtingerCLM_apply]
          calc ‖wirtingerDeriv φ z 1 * v + conjWirtingerDeriv φ z 1 * conj v‖
              ≤ ‖wirtingerDeriv φ z 1 * v‖ + ‖conjWirtingerDeriv φ z 1 * conj v‖ :=
                norm_add_le _ _
            _ = (‖wirtingerDeriv φ z 1‖ + ‖conjWirtingerDeriv φ z 1‖) * ‖v‖ := by
                rw [norm_mul, norm_mul, Complex.norm_conj]; ring
        rw [hbelt, norm_mul] at h1
        have h2 : ‖μ z‖ * ‖wirtingerDeriv φ z 1‖ ≤ k * ‖wirtingerDeriv φ z 1‖ :=
          mul_le_mul_of_nonneg_right hμz (norm_nonneg _)
        linarith
      have hsq : ‖fderiv ℝ φ z‖ ^ 2 ≤ Ck * |(fderiv ℝ φ z).det| := by
        rw [abs_of_nonneg hdet0, hdet, show Ck * ((1 - ‖μ z‖ ^ 2) * ‖wirtingerDeriv φ z 1‖ ^ 2) =
          (1 + k) ^ 2 * ((1 - ‖μ z‖ ^ 2) / (1 - k ^ 2)) * ‖wirtingerDeriv φ z 1‖ ^ 2 by
            dsimp only [Ck]; ring]
        have hfrac : 1 ≤ (1 - ‖μ z‖ ^ 2) / (1 - k ^ 2) := by
          rw [one_le_div h1mk]; nlinarith [norm_nonneg (μ z)]
        calc ‖fderiv ℝ φ z‖ ^ 2
            ≤ ((1 + k) * ‖wirtingerDeriv φ z 1‖) ^ 2 := by
              nlinarith [norm_nonneg (fderiv ℝ φ z)]
          _ = (1 + k) ^ 2 * 1 * ‖wirtingerDeriv φ z 1‖ ^ 2 := by ring
          _ ≤ (1 + k) ^ 2 * ((1 - ‖μ z‖ ^ 2) / (1 - k ^ 2)) * ‖wirtingerDeriv φ z 1‖ ^ 2 := by
              gcongr
      rw [← ENNReal.ofReal_mul hCk0, ← ofReal_norm,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two]
      simpa only [Real.rpow_two] using ENNReal.ofReal_le_ofReal hsq
    rw [memLp_iff, hU_ae, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hfd_meas.restrict, ENNReal.toReal_ofNat]
    refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_
    exact (((lintegral_mono_ae hpt).trans_eq
      (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top harea)).ne
  have hfd_loc : LocallyIntegrable (fderiv ℝ φ) volume := by
    rw [locallyIntegrable_iff]
    intro K hK
    obtain ⟨M, hKM⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
    have : IsFiniteMeasure (volume.restrict (closedBall (0 : ℂ) M)) :=
      isFiniteMeasure_restrict.2 (isCompact_closedBall (0 : ℂ) M).measure_lt_top.ne
    exact IntegrableOn.mono_set ((hfd_L2_ball M).integrable one_le_two) hKM
  -- Step 2: Set `h = (closedBall 0 R).indicator (conjWirtingerDeriv φ · 1) ∈ L²(ℂ)`.
  set h : ℂ → ℂ := (closedBall (0 : ℂ) R).indicator (fun z ↦ conjWirtingerDeriv φ z 1)
  have hh_supp : Function.support h ⊆ closedBall (0 : ℂ) R := Set.support_indicator_subset
  have hh_ae : h =ᵐ[volume] fun z ↦ conjWirtingerDeriv φ z 1 := by
    filter_upwards [compl_mem_ae_iff.mpr hS_null] with z hz
    dsimp only [h]
    by_cases hzB : z ∈ closedBall (0 : ℂ) R
    · exact Set.indicator_of_mem hzB _
    · rw [Set.indicator_of_notMem hzB, hφ_belt z hz,
        Function.notMem_support.mp fun hm ↦ hzB (hsupp hm), zero_mul]
  have hmeas_R : MeasurableSet (closedBall (0 : ℂ) R) := isClosed_closedBall.measurableSet
  have hh_mem : MemLp h 2 volume := by
    rw [memLp_indicator_iff_restrict hmeas_R.nullMeasurableSet]
    refine (hfd_L2_ball R).mono ?_ (ae_of_all _ fun z ↦ ?_)
    · have heq : (fun z ↦ conjWirtingerDeriv φ z 1) =
          fun z ↦ (2 : ℂ)⁻¹ • (fderiv ℝ φ z 1 + I • fderiv ℝ φ z I) :=
        funext fun z ↦ by rw [← wirtingerCLM_fderiv, wirtingerCLM_conj_eq]
      rw [heq]
      have h1m : AEStronglyMeasurable (fun z ↦ fderiv ℝ φ z 1)
          (volume.restrict (closedBall (0 : ℂ) R)) :=
        (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).continuous.comp_aestronglyMeasurable
          hfd_meas.restrict
      have hIm : AEStronglyMeasurable (fun z ↦ fderiv ℝ φ z I)
          (volume.restrict (closedBall (0 : ℂ) R)) :=
        (ContinuousLinearMap.apply ℝ ℂ I).continuous.comp_aestronglyMeasurable hfd_meas.restrict
      exact (h1m.add (hIm.const_smul I)).const_smul (2 : ℂ)⁻¹
    · have h1 : conjWirtingerDeriv φ z 1 = (2 : ℂ)⁻¹ • (fderiv ℝ φ z 1 + I • fderiv ℝ φ z I) := by
        rw [← wirtingerCLM_fderiv, wirtingerCLM_conj_eq]
      rw [h1, norm_smul, norm_inv, Complex.norm_ofNat]
      calc (2 : ℝ)⁻¹ * ‖fderiv ℝ φ z 1 + I • fderiv ℝ φ z I‖
          ≤ (2 : ℝ)⁻¹ * (‖fderiv ℝ φ z 1‖ + ‖I • fderiv ℝ φ z I‖) := by
            gcongr; exact norm_add_le _ _
        _ ≤ (2 : ℝ)⁻¹ * (‖fderiv ℝ φ z‖ * ‖(1 : ℂ)‖ + ‖fderiv ℝ φ z‖ * ‖I‖) := by
            rw [norm_smul, Complex.norm_I, one_mul]
            gcongr
            · exact (fderiv ℝ φ z).le_opNorm 1
            · simpa [Complex.norm_I] using (fderiv ℝ φ z).le_opNorm I
        _ = ‖fderiv ℝ φ z‖ := by rw [norm_one, Complex.norm_I]; ring
  have hh1 : Integrable h volume := by
    have : IsFiniteMeasure (volume.restrict (closedBall (0 : ℂ) R)) :=
      isFiniteMeasure_restrict.2 (isCompact_closedBall (0 : ℂ) R).measure_lt_top.ne
    have h1 : Integrable ((closedBall (0 : ℂ) R).indicator h) volume :=
      (integrable_indicator_iff hmeas_R).mpr
        ((hh_mem.restrict (closedBall (0 : ℂ) R)).integrable one_le_two)
    rwa [Set.indicator_eq_self.mpr hh_supp] at h1
  -- Step 3: Global weak derivative of `φ` and Weyl's lemma on `E = φ - id - T h`.
  have hwk_φ : HasWeakFDerivOn volume ⊤ φ (fderiv ℝ φ) :=
    hasWeakFDerivOn_of_contDiffOn_compl_finite φ.continuous hφ_c1 hfd_loc
  have hwk_id : HasWeakFDerivOn volume ⊤ (fun z : ℂ ↦ z)
      (fun _ ↦ ContinuousLinearMap.id ℝ ℂ) := by
    have hfeq : fderiv ℝ (fun z : ℂ ↦ z) = fun _ ↦ ContinuousLinearMap.id ℝ ℂ :=
      funext fun _ ↦ fderiv_fun_id
    rw [← hfeq]
    exact hasWeakFDerivOn_of_differentiableOn
      (by rw [hfeq]; exact continuous_const.locallyIntegrable.locallyIntegrableOn _)
      (fun _ _ ↦ differentiableAt_id)
  have hwk_T := hasWeakFDerivOn_cauchyTransform_L2 hh_mem hh_supp
  set E : ℂ → ℂ := fun z ↦ φ z - z - cauchyTransform h z
  have hwk_E : HasWeakConjWirtingerDerivOn volume ⊤ E 0 := by
    refine ((hwk_φ.sub hwk_id).sub hwk_T).hasWeakConjWirtingerDerivOn.congr_ae_deriv ?_
    rw [TopologicalSpace.Opens.coe_top, Measure.restrict_univ]
    filter_upwards [hh_ae] with z hz
    have h1 : fderiv ℝ φ z - ContinuousLinearMap.id ℝ ℂ -
        wirtingerCLM (beurlingL2 ℂ (hh_mem.toLp h) z) (h z) =
        wirtingerCLM (wirtingerDeriv φ z 1 - 1 - beurlingL2 ℂ (hh_mem.toLp h) z) 0 := by
      rw [← wirtingerCLM_fderiv φ z, hz]
      ext v
      simp only [sub_apply, ContinuousLinearMap.id_apply, wirtingerCLM_apply]
      ring
    rw [Pi.sub_apply, Pi.sub_apply, h1, wirtingerCLM_conj_eq, Pi.zero_apply]
  obtain ⟨H, hH_hol_univ, hEH_ae⟩ := hwk_E.exists_differentiableOn_ae_eq
  rw [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] at hEH_ae
  have hH_hol : Differentiable ℂ H := differentiableOn_univ.mp hH_hol_univ
  -- `cauchyTransform h` is continuous outside `closedBall 0 R`, so `H = E` outside.
  have hTh_cont_out : ContinuousOn (cauchyTransform h) (closedBall (0 : ℂ) R)ᶜ := by
    intro w₀ hw₀
    have hwR : R < ‖w₀‖ := by simpa [mem_closedBall, not_le] using hw₀
    set δ : ℝ := (‖w₀‖ - R) / 2
    have hδpos : 0 < δ := by simp only [δ]; linarith
    have hcontAt : ContinuousAt (cauchyTransform h) w₀ := by
      have h1 : ContinuousAt (fun w ↦ ∫ z, (w - z)⁻¹ • h z) w₀ := by
        refine continuousAt_of_dominated (bound := fun z ↦ δ⁻¹ * ‖h z‖) ?_ ?_
          (hh1.norm.const_mul _) ?_
        · filter_upwards with w
          exact ((continuous_const.sub continuous_id).measurable.inv.aestronglyMeasurable).smul
            hh1.aestronglyMeasurable
        · filter_upwards [Metric.ball_mem_nhds w₀ hδpos] with w hw
          refine ae_of_all _ fun z ↦ ?_
          by_cases hz : h z = 0
          · simp [hz]
          · have hzR : ‖z‖ ≤ R := mem_closedBall_zero_iff.mp (hh_supp hz)
            have hdist : δ ≤ ‖w - z‖ := by
              have h1 := norm_sub_norm_le w z
              have h2 : ‖w - w₀‖ < δ := by simpa [mem_ball, dist_eq_norm] using hw
              have h3 := norm_sub_norm_le w₀ w
              rw [norm_sub_rev] at h3
              simp only [δ] at h2 ⊢
              linarith
            rw [norm_smul, norm_inv]
            exact mul_le_mul_of_nonneg_right (inv_anti₀ hδpos hdist) (norm_nonneg _)
        · refine ae_of_all _ fun z ↦ ?_
          by_cases hz : h z = 0
          · simp only [hz, smul_zero]; exact continuousAt_const
          · have hzR : ‖z‖ ≤ R := mem_closedBall_zero_iff.mp (hh_supp hz)
            have hne : w₀ - z ≠ 0 := by
              intro h0
              have : w₀ = z := sub_eq_zero.mp h0
              rw [this] at hwR; linarith
            exact ((continuousAt_id.sub continuousAt_const).inv₀ hne).smul continuousAt_const
      have hct : cauchyTransform h = fun w ↦ (Real.pi : ℂ)⁻¹ • ∫ z, (w - z)⁻¹ • h z :=
        funext fun w ↦ cauchyTransform_apply h w
      rw [hct]
      exact h1.const_smul (Real.pi : ℂ)⁻¹
    exact hcontAt.continuousWithinAt
  have hE_eq_H_out : Set.EqOn E H (closedBall (0 : ℂ) R)ᶜ :=
    Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae hEH_ae) isClosed_closedBall.isOpen_compl
      (((φ.continuous.sub continuous_id).continuousOn).sub hTh_cont_out)
      hH_hol.continuous.continuousOn
  have hH_inf : Tendsto H (cocompact ℂ) (𝓝 0) := by
    have hTh_inf : Tendsto (cauchyTransform h) (cocompact ℂ) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hlim : Tendsto (fun w : ℂ ↦ (Real.pi * (‖w‖ - R))⁻¹ * ∫ z, ‖h z‖)
          (cocompact ℂ) (𝓝 0) := by
        have hsub : Tendsto (fun w : ℂ ↦ Real.pi * (‖w‖ - R)) (cocompact ℂ) atTop :=
          Tendsto.const_mul_atTop Real.pi_pos
            (tendsto_norm_cocompact_atTop.atTop_add tendsto_const_nhds)
        simpa using (tendsto_inv_atTop_zero.comp hsub).mul_const (∫ z, ‖h z‖)
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
      filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_gt_atTop R)] with w hw
      exact norm_cauchyTransform_le_of_lt_norm hh1 hh_supp hw
    have hE_inf : Tendsto E (cocompact ℂ) (𝓝 0) := by
      simpa only [E, sub_zero] using hφ_inf.sub hTh_inf
    refine hE_inf.congr' ?_
    filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_gt_atTop R)] with w hw
    exact hE_eq_H_out (by simpa [mem_closedBall, not_le] using hw)
  have hH_zero : ∀ z, H z = 0 := by
    have hH_bdd : Bornology.IsBounded (Set.range H) := by
      obtain ⟨K, hK, hKsub⟩ := Filter.mem_cocompact'.mp
        ((tendsto_zero_iff_norm_tendsto_zero.mp hH_inf).eventually (Iio_mem_nhds zero_lt_one))
      obtain ⟨C₁, hC₁⟩ := hK.exists_bound_of_continuousOn hH_hol.continuous.continuousOn
      rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨max C₁ 1, ?_⟩
      rintro _ ⟨w, rfl⟩
      rw [mem_closedBall, dist_zero_right]
      by_cases hw : w ∈ K
      · exact (hC₁ w hw).trans (le_max_left _ _)
      · have hlt : ‖H w‖ < 1 := by by_contra hnot; exact hw (hKsub hnot)
        exact hlt.le.trans (le_max_right _ _)
    obtain ⟨c₀, hc₀⟩ := hH_hol.exists_const_forall_eq_of_bounded hH_bdd
    have hc₀0 : c₀ = 0 :=
      tendsto_nhds_unique (tendsto_const_nhds.congr fun w ↦ (hc₀ w).symm) hH_inf
    intro w; rw [hc₀ w, hc₀0]
  have hφ_ae_rep : φ =ᵐ[volume] fun z ↦ z + cauchyTransform h z := by
    filter_upwards [hEH_ae] with z hz
    rw [hH_zero z] at hz
    dsimp only [E] at hz
    linear_combination hz
  -- Step 4: `L²` uniqueness identifies `h =ᵐ beltramiSourceFun μ`, hence `φ = e`.
  have hwk_rep : HasWeakFDerivOn volume ⊤ φ
      (fun z ↦ wirtingerCLM (1 + beurlingL2 ℂ (hh_mem.toLp h) z) (h z)) := by
    refine ((hwk_id.add hwk_T).congr_ae ?_).congr_ae_deriv (ae_of_all _ fun z ↦ ?_)
    · rw [TopologicalSpace.Opens.coe_top, Measure.restrict_univ]
      exact hφ_ae_rep.symm
    · ext v
      simp only [Pi.add_apply, add_apply, ContinuousLinearMap.id_apply, wirtingerCLM_apply]
      ring
  have hfd_ae : fderiv ℝ φ =ᵐ[volume]
      fun z ↦ wirtingerCLM (1 + beurlingL2 ℂ (hh_mem.toLp h) z) (h z) := by
    have h1 := hwk_φ.ae_eq hwk_rep
    rwa [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] at h1
  have hcontr_2 : k * ‖beurlingLp (F := ℂ) 2 h12 ENNReal.ofNat_ne_top‖ < 1 := by
    rw [beurlingLp_two]
    exact (mul_le_mul_of_nonneg_left norm_beurlingL2_le hk0).trans_lt (by linarith)
  have hu_fix : (hh_mem.toLp h : ℂ → ℂ) =ᵐ[volume]
      fun z ↦ μ z * (1 + beurlingLp (F := ℂ) 2 h12 ENNReal.ofNat_ne_top
        (hh_mem.toLp h) z) := by
    rw [beurlingLp_two]
    filter_upwards [hh_mem.coeFn_toLp, hh_ae, hfd_ae, compl_mem_ae_iff.mpr hS_null]
      with z h1 h2 h3 hzS
    have hhol : wirtingerDeriv φ z 1 = 1 + beurlingL2 ℂ (hh_mem.toLp h) z := by
      have := congrArg (fun L : ℂ →L[ℝ] ℂ ↦ (2 : ℂ)⁻¹ • (L 1 - I • L I)) h3
      simpa only [← wirtingerCLM_fderiv, wirtingerCLM_hol_eq] using this
    rw [h1, h2, hφ_belt z hzS, hhol]
  have hh_eq_2 : hh_mem.toLp h =
      thBeltramiSrcLp₁ (p := 2) h12 ENNReal.ofNat_ne_top hk0 hμm hμb hsupp hcontr_2 :=
    beltramiSourceLp_unique (p := 2) h12 ENNReal.ofNat_ne_top hk0 hμm hμb hsupp hcontr_2
      (hh_mem.toLp h) hu_fix
  set hp_fun := beltramiSourceFun (p := (p : ℝ≥0∞)) hp1 ENNReal.coe_ne_top hk0 hμm hμb hsupp hcontr
  set hp_Lp := thBeltramiSrcLp₁ (p := (p : ℝ≥0∞)) hp1 ENNReal.coe_ne_top hk0 hμm hμb hsupp hcontr
  have hp_ae := beltramiSourceFun_ae_eq (p := (p : ℝ≥0∞)) hp1 ENNReal.coe_ne_top hk0 hμm hμb hsupp
    hcontr
  have hp_supp := support_beltramiSourceFun_subset (p := (p : ℝ≥0∞)) hp1 ENNReal.coe_ne_top
    hk0 hμm hμb hsupp hcontr
  have hhp_memp : MemLp hp_fun (p : ℝ≥0∞) volume := (Lp.memLp hp_Lp).ae_eq hp_ae.symm
  have hhp_mem2 : MemLp hp_fun 2 volume := by
    have : IsFiniteMeasure (volume.restrict (closedBall (0 : ℂ) R)) :=
      isFiniteMeasure_restrict.2 (isCompact_closedBall (0 : ℂ) R).measure_lt_top.ne
    have h1 : MemLp ((closedBall (0 : ℂ) R).indicator hp_fun) 2 volume :=
      (memLp_indicator_iff_restrict hmeas_R.nullMeasurableSet).mpr
        ((hhp_memp.restrict (closedBall (0 : ℂ) R)).mono_exponent h2p)
    rwa [Set.indicator_eq_self.mpr hp_supp] at h1
  have hhp_eq_2 : hhp_mem2.toLp hp_fun =
      thBeltramiSrcLp₁ (p := 2) h12 ENNReal.ofNat_ne_top hk0 hμm hμb hsupp hcontr_2 := by
    refine beltramiSourceLp_unique (p := 2) h12 ENNReal.ofNat_ne_top hk0 hμm hμb hsupp
      hcontr_2 (hhp_mem2.toLp hp_fun) ?_
    rw [beurlingLp_two]
    have htoLp_p : hhp_memp.toLp hp_fun = hp_Lp := Lp.ext (hhp_memp.coeFn_toLp.trans hp_ae)
    filter_upwards [hhp_mem2.coeFn_toLp, hp_ae,
      beltramiSourceLp_ae_eq (p := (p : ℝ≥0∞)) hp1 ENNReal.coe_ne_top hk0 hμm hμb hsupp hcontr,
      beurlingLp_ae_eq_beurlingL2 h2p ENNReal.coe_ne_top hhp_memp hhp_mem2 hp_supp]
      with z h1 h2 h3 h4
    dsimp only [hp_fun] at h1
    rw [h1, h2, h3]
    have h4' : beurlingLp (F := ℂ) (p : ℝ≥0∞) hp1 ENNReal.coe_ne_top hp_Lp z =
        beurlingL2 ℂ (hhp_mem2.toLp hp_fun) z := by
      simpa only [htoLp_p] using h4
    rw [h4']
  have h_ae_hp : h =ᵐ[volume] hp_fun := by
    filter_upwards [hh_mem.coeFn_toLp, hhp_mem2.coeFn_toLp] with z h1 h2
    rw [← h1, ← h2, hh_eq_2, hhp_eq_2]
  have hφ_ae_e : (φ : ℂ → ℂ) =ᵐ[volume]
      (compactBeltramiHomeo hp2 hk0 hk1 hμm hμb hsupp hcontr : ℂ → ℂ) := by
    filter_upwards [hφ_ae_rep] with z hz
    rw [hz, compactBeltramiHomeo_apply]
    change z + cauchyTransform h z = z + cauchyTransform hp_fun z
    congr 1
    rw [cauchyTransform_apply, cauchyTransform_apply]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [h_ae_hp] with w hw
    rw [hw]
  intro z
  exact Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae hφ_ae_e) isOpen_univ
    φ.continuous.continuousOn (compactBeltramiHomeo ..).continuous.continuousOn (Set.mem_univ z)

end BeltramiUniqueness

end Dynamics
