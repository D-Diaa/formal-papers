/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PolyhedralSteklovRegularity.SobolevScale

import PaperLib.Analysis.PolyhedralSteklovRegularity.EpigraphSmoothTrace
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Analysis.Sobolev.Trace.Continuous
import TauCeti.Analysis.Sobolev.Wkp.Mollification
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity
import TauCeti.MeasureTheory.Function.Lp.ExtendByZero
import TauCeti.MeasureTheory.Function.Lp.LocalApproximateIdentity
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Fractional Trace Inequality on Lipschitz Epigraphs

Proves the local fractional Sobolev trace inequality
`PolyhedralSteklovRegularity.EpigraphFractionalTrace.epigraph_fractional_trace_energy_le`
on the strict epigraph `TauCeti.normalEpigraph φ` of a globally `K`-Lipschitz function
`φ : C(E, ℝ)`: for `0 < r < 1/2`, there exists `C ≥ 0` depending only on `(E, K, r)` such that
for every `u ∈ W^{1,2}(normalEpigraph φ)`,

`[γ_φ u]_{H^{1/2+r}(E)}² ≤ C · domainH1PlusSEnergy (normalEpigraph φ) r u`.

General Sobolev functions are approximated by upward-shifted mollifications
`v_k(x) = (b_k ⋆ 1_{Ω_φ} u)(x + (ε_k, 0))`, which stay smooth on `ℝ × E`, contract the `H^{1+r}`
energy, converge to `u` in `W^{1,2}(normalEpigraph φ)`, and pass the smooth trace estimate
`PolyhedralSteklovRegularity.EpigraphSmoothTrace.epigraph_smooth_trace_slobodeckij_le`
to the limit via Fatou's lemma.
-/

public section
noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace Topology
open scoped ContDiff Convolution ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace

namespace PolyhedralSteklovRegularity.EpigraphFractionalTrace

open PaperLib TauCeti PolyhedralSteklovRegularity.EpigraphSmoothTrace

section EpigraphTrace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

local instance instIsAddHaarMeasureRestrictUniv :
    ((volume : Measure (WithLp 2 (ℝ × E))).restrict
      (univ : Set (WithLp 2 (ℝ × E)))).IsAddHaarMeasure := by
  rw [Measure.restrict_univ]
  infer_instance

private lemma restrict_le_one_smul_restrict_univ (Ω : Opens (WithLp 2 (ℝ × E))) :
    (volume : Measure (WithLp 2 (ℝ × E))).restrict (Ω : Set (WithLp 2 (ℝ × E))) ≤
      (1 : ℝ≥0∞) • (volume : Measure (WithLp 2 (ℝ × E))).restrict
        (univ : Set (WithLp 2 (ℝ × E))) := by
  rw [one_smul]
  exact Measure.restrict_mono_set (μ := (volume : Measure (WithLp 2 (ℝ × E))))
    (subset_univ (Ω : Set (WithLp 2 (ℝ × E))))

/-- The `L^2(Ω)` class of a translated mollified zero extension. -/
private def epigraphShiftAvg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Ω : Opens (WithLp 2 (ℝ × E))) (phi : ContDiffBump (0 : WithLp 2 (ℝ × E)))
    (h : WithLp 2 (ℝ × E)) (f : Lp F 2 (volume.restrict (Ω : Set (WithLp 2 (ℝ × E))))) :
    Lp F 2 (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) :=
  Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp) (restrict_le_one_smul_restrict_univ Ω)
    ((volume.restrict (univ : Set _)).translateLp 2 h
      (normedBumpLp ENNReal.ofNat_ne_top phi (volume.restrict univ)
        (extendByZeroLpₗᵢ ℝ volume Ω.isOpen.measurableSet.nullMeasurableSet (subset_univ _) f)))

private theorem epigraphShiftAvg_ae {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (Ω : Opens (WithLp 2 (ℝ × E))) (phi : ContDiffBump (0 : WithLp 2 (ℝ × E)))
    (h : WithLp 2 (ℝ × E)) (f : Lp F 2 (volume.restrict (Ω : Set (WithLp 2 (ℝ × E))))) :
    epigraphShiftAvg Ω phi h f =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))]
      fun x ↦ Wkp.smoothField phi f (x + h) := by
  let μu : Measure (WithLp 2 (ℝ × E)) := (volume : Measure (WithLp 2 (ℝ × E))).restrict univ
  have he := normedBumpLp_extendByZero_ae_eq_convolution
    (mu := (volume : Measure (WithLp 2 (ℝ × E)))) ENNReal.ofNat_ne_top phi
    Ω.isOpen.measurableSet.nullMeasurableSet f
  have hqmp := (measurePreserving_add_right μu h).quasiMeasurePreserving.ae_eq_comp he
  have hshift := (Measure.coeFn_translateLp (mu := μu) (p := 2) h
    (normedBumpLp ENNReal.ofNat_ne_top phi μu
      (extendByZeroLpₗᵢ ℝ volume Ω.isOpen.measurableSet.nullMeasurableSet
        (subset_univ _) f))).trans hqmp
  have hshift' := hshift.filter_mono
    (ae_mono (Measure.restrict_mono_set (μ := (volume : Measure (WithLp 2 (ℝ × E))))
      (subset_univ (Ω : Set _))))
  exact (Lp.coeFn_LpToLpOfMeasureLeSMul _ _ _).trans (by
    simpa only [μu, Measure.restrict_univ, Wkp.smoothField_def, Function.comp_def] using hshift')

private theorem norm_epigraphShiftAvg_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Ω : Opens (WithLp 2 (ℝ × E))) (phi : ContDiffBump (0 : WithLp 2 (ℝ × E)))
    (h : WithLp 2 (ℝ × E)) (f : Lp F 2 (volume.restrict (Ω : Set (WithLp 2 (ℝ × E))))) :
    ‖epigraphShiftAvg Ω phi h f‖ ≤ ‖f‖ := by
  let μu : Measure (WithLp 2 (ℝ × E)) := (volume : Measure (WithLp 2 (ℝ × E))).restrict univ
  let e_f : Lp F 2 μu :=
    extendByZeroLpₗᵢ ℝ volume Ω.isOpen.measurableSet.nullMeasurableSet (subset_univ _) f
  let m_f : Lp F 2 μu := normedBumpLp ENNReal.ofNat_ne_top phi μu e_f
  let t_f : Lp F 2 μu := μu.translateLp 2 h m_f
  let r : Lp F 2 μu →L[ℝ] Lp F 2 (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) :=
    Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp) (restrict_le_one_smul_restrict_univ Ω)
  have h1 : ‖r t_f‖ ≤ ‖t_f‖ := by
    have hop : ‖r‖ ≤ 1 := by
      simpa only [ENNReal.toReal_one, Real.one_rpow] using
        Lp.norm_LpToLpOfMeasureLeSMul_le (E := F) (p := 2) (c := 1) (by simp)
          (restrict_le_one_smul_restrict_univ Ω)
    simpa only [one_mul] using r.le_of_opNorm_le hop t_f
  have h2 : ‖t_f‖ = ‖m_f‖ := LinearIsometryEquiv.norm_map _ _
  have h3 : ‖m_f‖ ≤ ‖e_f‖ := by
    simpa only [one_mul] using
      (normedBumpLp (F := F) (p := 2) ENNReal.ofNat_ne_top phi μu).le_of_opNorm_le
        (norm_normedBumpLp_le_one (p := 2) ENNReal.ofNat_ne_top phi) e_f
  have h4 : ‖e_f‖ = ‖f‖ := LinearIsometry.norm_map _ _
  change ‖r t_f‖ ≤ ‖f‖
  linarith

private theorem tendsto_epigraphShiftAvg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (Ω : Opens (WithLp 2 (ℝ × E))) {phi : ℕ → ContDiffBump (0 : WithLp 2 (ℝ × E))}
    (hphi : Tendsto (fun k ↦ (phi k).rOut) atTop (𝓝 0)) {h : ℕ → WithLp 2 (ℝ × E)}
    (hh : Tendsto h atTop (𝓝 0)) (f : Lp F 2 (volume.restrict (Ω : Set (WithLp 2 (ℝ × E))))) :
    Tendsto (fun k ↦ epigraphShiftAvg Ω (phi k) (h k) f) atTop (𝓝 f) := by
  let r : Lp F 2 ((volume : Measure (WithLp 2 (ℝ × E))).restrict (univ : Set _)) →L[ℝ]
      Lp F 2 (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) :=
    Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp) (restrict_le_one_smul_restrict_univ Ω)
  let e : Lp F 2 (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) →ₗᵢ[ℝ]
      Lp F 2 ((volume : Measure (WithLp 2 (ℝ × E))).restrict (univ : Set _)) :=
    extendByZeroLpₗᵢ ℝ volume Ω.isOpen.measurableSet.nullMeasurableSet (subset_univ _)
  have hlimit := (r.continuous.tendsto (e f)).comp
    (Measure.tendsto_translateLp_of_tendsto ENNReal.ofNat_ne_top hh
      (tendsto_normedBumpLp ENNReal.ofNat_ne_top hphi (e f)))
  have hre : r (e f) = f := by
    apply Lp.ext
    exact (Lp.coeFn_LpToLpOfMeasureLeSMul _ _ _).trans
      (coeFn_extendByZeroLpₗᵢ_restrict ℝ Ω.isOpen.measurableSet.nullMeasurableSet
        (subset_univ _) f)
  rw [hre] at hlimit
  exact hlimit

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] in
/-- Cauchy–Schwarz for averaging against a nonnegative normalized bump density. -/
private theorem sq_integral_bump_mul_le {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    (phi : ContDiffBump (0 : X)) {g : X → ℝ} (hg_L2 : MemLp g 2 volume) :
    (∫ z, phi.normed volume z * g z ∂volume) ^ 2 ≤
      ∫ z, phi.normed volume z * (g z) ^ 2 ∂volume := by
  set ρ : X → ℝ := phi.normed volume
  have hρ_cont : Continuous ρ := phi.continuous_normed
  have hρ_cpt : HasCompactSupport ρ := phi.hasCompactSupport_normed
  have hρ_nn : ∀ z, 0 ≤ ρ z := fun z ↦ phi.nonneg_normed z
  have hρ_int : Integrable ρ volume := hρ_cont.integrable_of_hasCompactSupport hρ_cpt
  have hρ_one : ∫ z, ρ z ∂volume = 1 := phi.integral_normed
  have hρ_L2 : MemLp ρ 2 volume := hρ_cont.memLp_of_hasCompactSupport hρ_cpt
  obtain ⟨M, hM⟩ := hρ_cpt.exists_bound_of_continuous hρ_cont
  have h1 : Integrable (fun z ↦ ρ z * g z) volume := hρ_L2.integrable_mul hg_L2
  have h2 : Integrable (fun z ↦ ρ z * (g z) ^ 2) volume :=
    (hg_L2.integrable_sq).bdd_mul hρ_cont.aestronglyMeasurable
      (Eventually.of_forall fun z ↦ hM z)
  set c : ℝ := ∫ z, ρ z * g z ∂volume
  have hnn : 0 ≤ ∫ z, ρ z * (g z - c) ^ 2 ∂volume :=
    integral_nonneg fun z ↦ mul_nonneg (hρ_nn z) (sq_nonneg _)
  have hexp : ∫ z, ρ z * (g z - c) ^ 2 ∂volume =
      (∫ z, ρ z * (g z) ^ 2 ∂volume) - 2 * c * c + c ^ 2 * 1 := by
    have hfun : (fun z ↦ ρ z * (g z - c) ^ 2) =
        fun z ↦ (ρ z * (g z) ^ 2 - (2 * c) * (ρ z * g z)) + (c ^ 2) * ρ z := by
      funext z; ring
    have hsub : Integrable (fun z ↦ ρ z * (g z) ^ 2 - (2 * c) * (ρ z * g z)) volume :=
      h2.sub (h1.const_mul (2 * c))
    have hc2 : Integrable (fun z ↦ (c ^ 2) * ρ z) volume := hρ_int.const_mul (c ^ 2)
    rw [hfun, integral_add hsub hc2, integral_sub h2 (h1.const_mul (2 * c)),
      integral_const_mul, integral_const_mul, hρ_one]
  linarith

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] in
/-- Fubini/Tonelli triple integral swap moving the innermost `z` integral to the outside. -/
private theorem lintegral_triple_swap {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [SigmaFinite μ] [SigmaFinite ν]
    {K3 : X → X → X → ℝ≥0∞}
    (hK3_meas : Measurable fun p : (X × X) × X ↦ K3 p.1.1 p.1.2 p.2) :
    ∫⁻ x, (∫⁻ y, (∫⁻ z, K3 x y z ∂ν) ∂μ) ∂μ =
      ∫⁻ z, (∫⁻ x, (∫⁻ y, K3 x y z ∂μ) ∂μ) ∂ν := by
  have hswap_yz : ∀ x, ∫⁻ y, (∫⁻ z, K3 x y z ∂ν) ∂μ = ∫⁻ z, (∫⁻ y, K3 x y z ∂μ) ∂ν := fun x ↦
    lintegral_lintegral_swap
      (hK3_meas.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).aemeasurable
  simp_rw [hswap_yz]
  refine lintegral_lintegral_swap ?_
  have hm_xyz : Measurable fun q : (X × X) × X ↦ K3 q.1.1 q.2 q.1.2 :=
    hK3_meas.comp (((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
      (measurable_snd.comp measurable_fst))
  exact hm_xyz.lintegral_prod_right'.aemeasurable

/-- Shifted bump mollification contracts the gradient Slobodeckij seminorm on `Ω` whenever every
shifted bump ball `closedBall (x + h) b.rOut` stays inside `Ω`. -/
private theorem epigraph_shifted_mollification_slob_le
    {Ω : Opens (WithLp 2 (ℝ × E))} {r : ℝ}
    (b : ContDiffBump (0 : WithLp 2 (ℝ × E))) (h : WithLp 2 (ℝ × E))
    (hball : ∀ x ∈ (Ω : Set (WithLp 2 (ℝ × E))),
      Metric.closedBall (x + h) b.rOut ⊆ (Ω : Set (WithLp 2 (ℝ × E))))
    (u uk : W1p volume Ω 2)
    (huk_grad : W1p.gradient uk =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))]
      fun x ↦ Wkp.smoothField b (W1p.gradient u) (x + h)) :
    ∫⁻ x in (Ω : Set (WithLp 2 (ℝ × E))),
        (∫⁻ y in (Ω : Set (WithLp 2 (ℝ × E))),
          ENNReal.ofReal (‖W1p.gradient uk x - W1p.gradient uk y‖ ^ 2 /
            ‖x - y‖ ^ ((Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) + 2 * r)) ∂volume) ∂volume ≤
      ∫⁻ x in (Ω : Set (WithLp 2 (ℝ × E))),
        (∫⁻ y in (Ω : Set (WithLp 2 (ℝ × E))),
          ENNReal.ofReal (‖W1p.gradient u x - W1p.gradient u y‖ ^ 2 /
            ‖x - y‖ ^ ((Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) + 2 * r)) ∂volume) ∂volume := by
  set d : ℕ := Module.finrank ℝ (WithLp 2 (ℝ × E))
  let X := WithLp 2 (ℝ × E)
  let gv : X → X := fun x ↦ Wkp.smoothField b (W1p.gradient u) (x + h)
  have hgrad_ae_m := (Lp.aestronglyMeasurable (W1p.gradient u)).aemeasurable
  let G₀ : X → X := hgrad_ae_m.mk (W1p.gradient u)
  have hG₀_meas : Measurable G₀ := hgrad_ae_m.measurable_mk
  have hG₀_ae : (W1p.gradient u : X → X) =ᵐ[volume.restrict (Ω : Set X)] G₀ :=
    hgrad_ae_m.ae_eq_mk
  have hind_ae : (Ω : Set X).indicator (W1p.gradient u : X → X) =ᵐ[volume]
      (Ω : Set X).indicator G₀ :=
    (ae_eq_restrict_iff_indicator_ae_eq Ω.isOpen.measurableSet).1 hG₀_ae
  have hG₀_L2 : MemLp ((Ω : Set X).indicator G₀) 2 volume :=
    ((memLp_indicator_iff_restrict Ω.isOpen.measurableSet.nullMeasurableSet).2
      (Lp.memLp (W1p.gradient u))).ae_eq hind_ae
  -- Pointwise Cauchy–Schwarz bound on `‖gv x - gv y‖²` for `x, y ∈ Ω`.
  have hpt_grad : ∀ x ∈ (Ω : Set X), ∀ y ∈ (Ω : Set X),
      ENNReal.ofReal (‖gv x - gv y‖ ^ 2) ≤
        ∫⁻ z in Metric.ball (0 : X) b.rOut,
          ENNReal.ofReal (b.normed volume z) *
            ENNReal.ofReal (‖G₀ (x + h - z) - G₀ (y + h - z)‖ ^ 2) ∂volume := by
    intro x hx y hy
    set ρ : X → ℝ := b.normed volume
    have hρ_supp : HasCompactSupport ρ := b.hasCompactSupport_normed
    have hint_x : Integrable (fun z ↦ ρ z • (Ω : Set X).indicator G₀ (x + h - z)) volume := by
      have h1 := hρ_supp.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
        b.continuous_normed (hG₀_L2.locallyIntegrable one_le_two) (x + h)
      simpa [ConvolutionExistsAt, ContinuousLinearMap.lsmul_apply] using h1
    have hint_y : Integrable (fun z ↦ ρ z • (Ω : Set X).indicator G₀ (y + h - z)) volume := by
      have h1 := hρ_supp.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
        b.continuous_normed (hG₀_L2.locallyIntegrable one_le_two) (y + h)
      simpa [ConvolutionExistsAt, ContinuousLinearMap.lsmul_apply] using h1
    have hsub_eq : gv x - gv y =
        ∫ z, ρ z • ((Ω : Set X).indicator G₀ (x + h - z) -
          (Ω : Set X).indicator G₀ (y + h - z)) ∂volume := by
      simp only [gv]
      rw [Wkp.smoothField_def, convolution_congr _ (EventuallyEq.refl _ _) hind_ae,
        convolution_def, convolution_def]
      simp only [ContinuousLinearMap.lsmul_apply]
      rw [← integral_sub hint_x hint_y]
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      dsimp only
      rw [smul_sub]
    let D : X → X := fun z ↦
      (Ω : Set X).indicator G₀ (x + h - z) - (Ω : Set X).indicator G₀ (y + h - z)
    have hD_L2 : MemLp D 2 volume := by
      have h1 : MemLp (fun z ↦ (Ω : Set X).indicator G₀ (x + h - z)) 2 volume :=
        hG₀_L2.comp_measurePreserving ((volume : Measure X).measurePreserving_sub_left (x + h))
      have h2 : MemLp (fun z ↦ (Ω : Set X).indicator G₀ (y + h - z)) 2 volume :=
        hG₀_L2.comp_measurePreserving ((volume : Measure X).measurePreserving_sub_left (y + h))
      exact h1.sub h2
    have hnorm_le : ‖gv x - gv y‖ ≤ ∫ z, ρ z * ‖D z‖ ∂volume := by
      rw [hsub_eq]
      calc ‖∫ z, ρ z • D z ∂volume‖
          ≤ ∫ z, ‖ρ z • D z‖ ∂volume := norm_integral_le_integral_norm _
        _ = ∫ z, ρ z * ‖D z‖ ∂volume := by
            refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
            dsimp only
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (b.nonneg_normed z)]
    have hsq_le : ‖gv x - gv y‖ ^ 2 ≤ ∫ z, ρ z * ‖D z‖ ^ 2 ∂volume := by
      calc ‖gv x - gv y‖ ^ 2
          ≤ (∫ z, ρ z * ‖D z‖ ∂volume) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
        _ ≤ ∫ z, ρ z * ‖D z‖ ^ 2 ∂volume :=
            sq_integral_bump_mul_le b hD_L2.norm
    have hρD2_int : Integrable (fun z ↦ ρ z * ‖D z‖ ^ 2) volume := by
      obtain ⟨Mρ, hMρ⟩ := hρ_supp.exists_bound_of_continuous b.continuous_normed
      exact hD_L2.norm.integrable_sq.bdd_mul b.continuous_normed.aestronglyMeasurable
        (Eventually.of_forall fun z ↦ hMρ z)
    calc ENNReal.ofReal (‖gv x - gv y‖ ^ 2)
        ≤ ENNReal.ofReal (∫ z, ρ z * ‖D z‖ ^ 2 ∂volume) := ENNReal.ofReal_le_ofReal hsq_le
      _ = ∫⁻ z, ENNReal.ofReal (ρ z * ‖D z‖ ^ 2) ∂volume :=
          ofReal_integral_eq_lintegral_ofReal hρD2_int
            (Eventually.of_forall fun z ↦ mul_nonneg (b.nonneg_normed z) (sq_nonneg _))
      _ = ∫⁻ z in Metric.ball (0 : X) b.rOut,
            ENNReal.ofReal (ρ z * ‖D z‖ ^ 2) ∂volume := by
          rw [← setLIntegral_eq_of_support_subset]
          intro z hz
          have hρz : ρ z ≠ 0 := fun h0 ↦ hz (by simp [h0])
          have hmem : z ∈ Function.support ρ := hρz
          rwa [ContDiffBump.support_normed_eq] at hmem
      _ = ∫⁻ z in Metric.ball (0 : X) b.rOut,
            ENNReal.ofReal (ρ z) *
              ENNReal.ofReal (‖G₀ (x + h - z) - G₀ (y + h - z)‖ ^ 2) ∂volume := by
          refine setLIntegral_congr_fun measurableSet_ball fun z hz ↦ ?_
          have hx_mem : x + h - z ∈ (Ω : Set X) := by
            refine hball x hx ?_
            simpa [Metric.mem_closedBall, dist_eq_norm] using (mem_ball_zero_iff.1 hz).le
          have hy_mem : y + h - z ∈ (Ω : Set X) := by
            refine hball y hy ?_
            simpa [Metric.mem_closedBall, dist_eq_norm] using (mem_ball_zero_iff.1 hz).le
          rw [ENNReal.ofReal_mul (b.nonneg_normed z)]
          simp only [D, ρ, indicator_of_mem hx_mem, indicator_of_mem hy_mem]
  have hlhs_eq : ∫⁻ x in (Ω : Set X),
        (∫⁻ y in (Ω : Set X),
          ENNReal.ofReal (‖W1p.gradient uk x - W1p.gradient uk y‖ ^ 2 /
            ‖x - y‖ ^ ((d : ℝ) + 2 * r)) ∂volume) ∂volume =
      ∫⁻ x in (Ω : Set X),
        (∫⁻ y in (Ω : Set X),
          ENNReal.ofReal (‖gv x - gv y‖ ^ 2 /
            ‖x - y‖ ^ ((d : ℝ) + 2 * r)) ∂volume) ∂volume := by
    refine lintegral_congr_ae ?_
    filter_upwards [huk_grad] with x hx
    refine lintegral_congr_ae ?_
    filter_upwards [huk_grad] with y hy
    rw [hx, hy]
  have hrhs_eq : ∫⁻ x in (Ω : Set X),
        (∫⁻ y in (Ω : Set X),
          ENNReal.ofReal (‖W1p.gradient u x - W1p.gradient u y‖ ^ 2 /
            ‖x - y‖ ^ ((d : ℝ) + 2 * r)) ∂volume) ∂volume =
      ∫⁻ x in (Ω : Set X),
        (∫⁻ y in (Ω : Set X),
          ENNReal.ofReal (‖G₀ x - G₀ y‖ ^ 2 /
            ‖x - y‖ ^ ((d : ℝ) + 2 * r)) ∂volume) ∂volume := by
    refine lintegral_congr_ae ?_
    filter_upwards [hG₀_ae] with x hx
    refine lintegral_congr_ae ?_
    filter_upwards [hG₀_ae] with y hy
    rw [hx, hy]
  rw [hlhs_eq, hrhs_eq]
  let K3 : X → X → X → ℝ≥0∞ := fun x y z ↦
    ENNReal.ofReal (b.normed volume z) *
      ENNReal.ofReal (‖G₀ (x + h - z) - G₀ (y + h - z)‖ ^ 2 / ‖x - y‖ ^ ((d : ℝ) + 2 * r))
  have hK3_meas : Measurable fun p : (X × X) × X ↦ K3 p.1.1 p.1.2 p.2 := by
    have mx : Measurable fun p : (X × X) × X ↦ p.1.1 := measurable_fst.comp measurable_fst
    have my : Measurable fun p : (X × X) × X ↦ p.1.2 := measurable_snd.comp measurable_fst
    have mz : Measurable fun p : (X × X) × X ↦ p.2 := measurable_snd
    have mρ := ((b.continuous_normed (μ := volume)).measurable.comp mz).ennreal_ofReal
    have mgx : Measurable fun p : (X × X) × X ↦ G₀ (p.1.1 + h - p.2) :=
      hG₀_meas.comp ((mx.add (measurable_const (a := h))).sub mz)
    have mgy : Measurable fun p : (X × X) × X ↦ G₀ (p.1.2 + h - p.2) :=
      hG₀_meas.comp ((my.add (measurable_const (a := h))).sub mz)
    have mden := ((mx.sub my).norm).pow_const ((d : ℝ) + 2 * r)
    exact mρ.mul ((((mgx.sub mgy).norm.pow_const 2).div mden).ennreal_ofReal)
  have hstep1 : ∫⁻ x in (Ω : Set X),
        (∫⁻ y in (Ω : Set X),
          ENNReal.ofReal (‖gv x - gv y‖ ^ 2 / ‖x - y‖ ^ ((d : ℝ) + 2 * r)) ∂volume) ∂volume ≤
      ∫⁻ x in (Ω : Set X),
        (∫⁻ y in (Ω : Set X),
          (∫⁻ z in Metric.ball (0 : X) b.rOut, K3 x y z ∂volume) ∂volume) ∂volume := by
    refine setLIntegral_mono' Ω.isOpen.measurableSet fun x hx ↦
      setLIntegral_mono' Ω.isOpen.measurableSet fun y hy ↦ ?_
    by_cases hxy : ‖x - y‖ = 0
    · have heq : x = y := sub_eq_zero.1 (norm_eq_zero.1 hxy)
      simp [heq]
    · have hpos : 0 < ‖x - y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hxy)
      have hden : 0 < ‖x - y‖ ^ ((d : ℝ) + 2 * r) := Real.rpow_pos_of_pos hpos _
      rw [div_eq_mul_inv, ENNReal.ofReal_mul (sq_nonneg _), mul_comm]
      calc ENNReal.ofReal ((‖x - y‖ ^ ((d : ℝ) + 2 * r))⁻¹) * ENNReal.ofReal (‖gv x - gv y‖ ^ 2)
          ≤ ENNReal.ofReal ((‖x - y‖ ^ ((d : ℝ) + 2 * r))⁻¹) *
              ∫⁻ z in Metric.ball (0 : X) b.rOut,
                ENNReal.ofReal (b.normed volume z) *
                  ENNReal.ofReal (‖G₀ (x + h - z) - G₀ (y + h - z)‖ ^ 2) ∂volume :=
            mul_le_mul_right (hpt_grad x hx y hy) _
        _ = ∫⁻ z in Metric.ball (0 : X) b.rOut, K3 x y z ∂volume := by
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            refine setLIntegral_congr_fun measurableSet_ball fun z _ ↦ ?_
            simp only [K3]
            rw [mul_left_comm, ← ENNReal.ofReal_mul (by positivity)]
            congr 1; rw [mul_comm, ← div_eq_mul_inv]
  refine hstep1.trans ?_
  rw [lintegral_triple_swap hK3_meas]
  set SlobG₀ : ℝ≥0∞ := ∫⁻ x in (Ω : Set X),
      (∫⁻ y in (Ω : Set X),
        ENNReal.ofReal (‖G₀ x - G₀ y‖ ^ 2 / ‖x - y‖ ^ ((d : ℝ) + 2 * r)) ∂volume) ∂volume
  have hbound_z : ∀ z ∈ Metric.ball (0 : X) b.rOut,
      ∫⁻ x in (Ω : Set X), (∫⁻ y in (Ω : Set X), K3 x y z ∂volume) ∂volume ≤
        ENNReal.ofReal (b.normed volume z) * SlobG₀ := by
    intro z hz
    set s_z : X := h - z
    have hsub_Ω : (Ω : Set X) ⊆ (· + s_z) ⁻¹' (Ω : Set X) := by
      intro x hx
      have heq : x + s_z = x + h - z := by simp only [s_z]; abel
      rw [mem_preimage, heq]
      refine hball x hx ?_
      simpa [Metric.mem_closedBall, dist_eq_norm] using (mem_ball_zero_iff.1 hz).le
    have hinner_tr : ∀ x, ∫⁻ y in (Ω : Set X),
          ENNReal.ofReal (‖G₀ (x + s_z) - G₀ (y + s_z)‖ ^ 2 /
            ‖x - y‖ ^ ((d : ℝ) + 2 * r)) ∂volume ≤
        ∫⁻ y' in (Ω : Set X),
          ENNReal.ofReal (‖G₀ (x + s_z) - G₀ y'‖ ^ 2 /
            ‖(x + s_z) - y'‖ ^ ((d : ℝ) + 2 * r)) ∂volume := by
      intro x
      have heq_norm : ∀ y, ‖x - y‖ = ‖(x + s_z) - (y + s_z)‖ := fun y ↦ by
        rw [add_sub_add_right_eq_sub]
      simp_rw [heq_norm]
      calc _ ≤ ∫⁻ y in (· + s_z) ⁻¹' (Ω : Set X),
              ENNReal.ofReal (‖G₀ (x + s_z) - G₀ (y + s_z)‖ ^ 2 /
                ‖(x + s_z) - (y + s_z)‖ ^ ((d : ℝ) + 2 * r)) ∂volume :=
            lintegral_mono_set hsub_Ω
        _ = ∫⁻ y' in (Ω : Set X),
              ENNReal.ofReal (‖G₀ (x + s_z) - G₀ y'‖ ^ 2 /
                ‖(x + s_z) - y'‖ ^ ((d : ℝ) + 2 * r)) ∂volume :=
            (measurePreserving_add_right (volume : Measure X) s_z).setLIntegral_comp_preimage_emb
              (measurableEmbedding_addRight s_z) (fun y' ↦ ENNReal.ofReal
                (‖G₀ (x + s_z) - G₀ y'‖ ^ 2 / ‖(x + s_z) - y'‖ ^ ((d : ℝ) + 2 * r))) _
    have hpull_z : ∫⁻ x in (Ω : Set X),
          (∫⁻ y in (Ω : Set X), K3 x y z ∂volume) ∂volume =
        ENNReal.ofReal (b.normed volume z) *
          ∫⁻ x in (Ω : Set X),
            (∫⁻ y in (Ω : Set X),
              ENNReal.ofReal (‖G₀ (x + s_z) - G₀ (y + s_z)‖ ^ 2 /
                ‖x - y‖ ^ ((d : ℝ) + 2 * r)) ∂volume) ∂volume := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun Ω.isOpen.measurableSet fun y _ ↦ ?_
      have h1 : x + h - z = x + s_z := by simp only [s_z]; abel
      have h2 : y + h - z = y + s_z := by simp only [s_z]; abel
      simp only [K3, h1, h2]
    rw [hpull_z]
    refine mul_le_mul_right ?_ _
    calc ∫⁻ x in (Ω : Set X),
          (∫⁻ y in (Ω : Set X),
            ENNReal.ofReal (‖G₀ (x + s_z) - G₀ (y + s_z)‖ ^ 2 /
              ‖x - y‖ ^ ((d : ℝ) + 2 * r)) ∂volume) ∂volume
        ≤ ∫⁻ x in (Ω : Set X),
            (∫⁻ y' in (Ω : Set X),
              ENNReal.ofReal (‖G₀ (x + s_z) - G₀ y'‖ ^ 2 /
                ‖(x + s_z) - y'‖ ^ ((d : ℝ) + 2 * r)) ∂volume) ∂volume :=
          setLIntegral_mono' Ω.isOpen.measurableSet fun x _ ↦ hinner_tr x
      _ ≤ ∫⁻ x in (· + s_z) ⁻¹' (Ω : Set X),
            (∫⁻ y' in (Ω : Set X),
              ENNReal.ofReal (‖G₀ (x + s_z) - G₀ y'‖ ^ 2 /
                ‖(x + s_z) - y'‖ ^ ((d : ℝ) + 2 * r)) ∂volume) ∂volume :=
          lintegral_mono_set hsub_Ω
      _ = SlobG₀ :=
          (measurePreserving_add_right (volume : Measure X) s_z).setLIntegral_comp_preimage_emb
            (measurableEmbedding_addRight s_z)
            (fun x' ↦ ∫⁻ y' in (Ω : Set X),
              ENNReal.ofReal (‖G₀ x' - G₀ y'‖ ^ 2 / ‖x' - y'‖ ^ ((d : ℝ) + 2 * r)) ∂volume) _
  have hρ_lint : ∫⁻ z in Metric.ball (0 : X) b.rOut,
      ENNReal.ofReal (b.normed volume z) ∂volume ≤ 1 := by
    calc _ ≤ ∫⁻ z, ENNReal.ofReal (b.normed volume z) ∂volume := setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (∫ z, b.normed volume z ∂volume) :=
          (ofReal_integral_eq_lintegral_ofReal
            (b.continuous_normed.integrable_of_hasCompactSupport b.hasCompactSupport_normed)
            (Eventually.of_forall fun z ↦ b.nonneg_normed z)).symm
      _ = 1 := by rw [b.integral_normed, ENNReal.ofReal_one]
  calc _ ≤ ∫⁻ z in Metric.ball (0 : X) b.rOut,
        ENNReal.ofReal (b.normed volume z) * SlobG₀ ∂volume :=
        setLIntegral_mono' measurableSet_ball hbound_z
    _ = (∫⁻ z in Metric.ball (0 : X) b.rOut,
          ENNReal.ofReal (b.normed volume z) ∂volume) * SlobG₀ :=
        lintegral_mul_const _ (b.continuous_normed.measurable.ennreal_ofReal)
    _ ≤ 1 * SlobG₀ := mul_le_mul_left hρ_lint _
    _ = SlobG₀ := one_mul _

/-- Fatou lower semicontinuity of the Slobodeckij seminorm along an a.e.-convergent sequence. -/
private theorem slobodeckij_le_of_ae_tendsto {α : ℝ} {B : ℝ≥0∞}
    {f : ℕ → E → ℝ} (hf_meas : ∀ j, Measurable (f j))
    {Tu : E → ℝ} (hTu_aem : AEMeasurable Tu volume)
    (hae : ∀ᵐ x ∂(volume : Measure E), Tendsto (fun j ↦ f j x) atTop (𝓝 (Tu x)))
    (hbdd : ∀ j, ∫⁻ x : E, (∫⁻ y : E,
      ENNReal.ofReal (|f j x - f j y| ^ 2 / ‖x - y‖ ^ α) ∂volume) ∂volume ≤ B) :
    ∫⁻ x : E, (∫⁻ y : E,
      ENNReal.ofReal (|Tu x - Tu y| ^ 2 / ‖x - y‖ ^ α) ∂volume) ∂volume ≤ B := by
  let T₀ : E → ℝ := hTu_aem.mk Tu
  have hT₀_meas : Measurable T₀ := hTu_aem.measurable_mk
  have hT₀_ae : Tu =ᵐ[volume] T₀ := hTu_aem.ae_eq_mk
  have hae_T₀ : ∀ᵐ x ∂(volume : Measure E), Tendsto (fun j ↦ f j x) atTop (𝓝 (T₀ x)) := by
    filter_upwards [hae, hT₀_ae] with x h1 h2
    rwa [← h2]
  let Fseq : ℕ → E × E → ℝ≥0∞ := fun j p ↦
    ENNReal.ofReal (|f j p.1 - f j p.2| ^ 2 / ‖p.1 - p.2‖ ^ α)
  let Flim : E × E → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (|T₀ p.1 - T₀ p.2| ^ 2 / ‖p.1 - p.2‖ ^ α)
  have hFseq_meas : ∀ j, Measurable (Fseq j) := fun j ↦ by
    have hnum := (continuous_abs.measurable.comp
      (((hf_meas j).comp measurable_fst).sub ((hf_meas j).comp measurable_snd))).pow_const 2
    exact (hnum.div ((measurable_fst.sub measurable_snd).norm.pow_const α)).ennreal_ofReal
  have hFlim_meas : Measurable Flim := by
    have hnum := (continuous_abs.measurable.comp
      ((hT₀_meas.comp measurable_fst).sub (hT₀_meas.comp measurable_snd))).pow_const 2
    exact (hnum.div ((measurable_fst.sub measurable_snd).norm.pow_const α)).ennreal_ofReal
  have hprod_lim : Flim =ᵐ[(volume : Measure E).prod (volume : Measure E)]
      fun p ↦ liminf (fun j ↦ Fseq j p) atTop := by
    have hae1 : ∀ᵐ p ∂((volume : Measure E).prod (volume : Measure E)),
        Tendsto (fun j ↦ f j p.1) atTop (𝓝 (T₀ p.1)) :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hae_T₀
    have hae2 : ∀ᵐ p ∂((volume : Measure E).prod (volume : Measure E)),
        Tendsto (fun j ↦ f j p.2) atTop (𝓝 (T₀ p.2)) :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hae_T₀
    filter_upwards [hae1, hae2] with p h1 h2
    have ht : Tendsto (fun j ↦ Fseq j p) atTop (𝓝 (Flim p)) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (((h1.sub h2).abs.pow 2).div_const _)
    exact ht.liminf_eq.symm
  have hlhs_prod : ∫⁻ x : E, (∫⁻ y : E,
        ENNReal.ofReal (|Tu x - Tu y| ^ 2 / ‖x - y‖ ^ α) ∂volume) ∂volume =
      ∫⁻ p, Flim p ∂((volume : Measure E).prod (volume : Measure E)) := by
    rw [lintegral_prod Flim hFlim_meas.aemeasurable]
    refine lintegral_congr_ae ?_
    filter_upwards [hT₀_ae] with x hx
    refine lintegral_congr_ae ?_
    filter_upwards [hT₀_ae] with y hy
    simp only [Flim, hx, hy]
  rw [hlhs_prod, lintegral_congr_ae hprod_lim]
  calc ∫⁻ p, liminf (fun j ↦ Fseq j p) atTop ∂((volume : Measure E).prod (volume : Measure E))
      ≤ liminf (fun j ↦ ∫⁻ p, Fseq j p ∂((volume : Measure E).prod (volume : Measure E))) atTop :=
        lintegral_liminf_le hFseq_meas
    _ ≤ liminf (fun _ : ℕ ↦ B) atTop := by
        refine liminf_le_liminf (Eventually.of_forall fun j ↦ ?_)
        rw [lintegral_prod (Fseq j) (hFseq_meas j).aemeasurable]
        exact hbdd j
    _ = B := liminf_const _

/-- **Epigraph fractional Sobolev trace theorem**: for `0 < r < 1/2` and a `K`-Lipschitz graph
`φ : C(E, ℝ)`, there exists `C ≥ 0` depending only on `(E, K, r)` such that for every
`u ∈ W^{1,2}(normalEpigraph φ)`,
`[γ_φ u]_{H^{1/2+r}(E)}² ≤ C · domainH1PlusSEnergy (normalEpigraph φ) r u`. -/
theorem epigraph_fractional_trace_energy_le [Nontrivial E]
    {φ : C(E, ℝ)} {K : ℝ≥0} (hφ : LipschitzWith K φ)
    {r : ℝ} (hr0 : 0 < r) (hrhalf : r < 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ u : W1p volume (normalEpigraph φ) 2,
        ∫⁻ x : E, (∫⁻ y : E, ENNReal.ofReal
            (|W1p.normalEpigraphTrace ENNReal.ofNat_ne_top hφ u x -
              W1p.normalEpigraphTrace ENNReal.ofNat_ne_top hφ u y| ^ 2 /
              ‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * (1 / 2 + r))) ∂volume) ∂volume ≤
          ENNReal.ofReal C *
            domainH1PlusSEnergy (normalEpigraph φ) r hr0 (by linarith : r < 1) u := by
  obtain ⟨C, hC_nn, hSmooth⟩ := epigraph_smooth_trace_slobodeckij_le hφ hr0 hrhalf
  refine ⟨C, hC_nn, fun u ↦ ?_⟩
  let Ω : Opens (WithLp 2 (ℝ × E)) := normalEpigraph φ
  let ε : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  let h : ℕ → WithLp 2 (ℝ × E) := fun k ↦ WithLp.toLp 2 (ε k, (0 : E))
  let δ : ℕ → ℝ := fun k ↦ ε k / (4 * ((K : ℝ) + 1))
  let b : ℕ → ContDiffBump (0 : WithLp 2 (ℝ × E)) := fun k ↦
    ⟨δ k / 2, δ k, by positivity, half_lt_self (by positivity)⟩
  have hε_t : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hb_t : Tendsto (fun k ↦ (b k).rOut) atTop (𝓝 0) := by
    simpa [b, δ, div_eq_mul_inv, zero_mul] using hε_t.mul tendsto_const_nhds
  have hh_t : Tendsto h atTop (𝓝 0) := by
    have h0 : h = fun k ↦ WithLp.toLp 2 (ε k, (0 : E)) := rfl
    have hzero : (0 : WithLp 2 (ℝ × E)) = WithLp.toLp 2 ((0 : ℝ), (0 : E)) := rfl
    rw [h0, hzero]
    exact (WithLp.homeomorphProd 2 ℝ E).symm.continuous.continuousAt.tendsto.comp
      (hε_t.prodMk_nhds tendsto_const_nhds)
  -- Key geometric margin: `x ∈ Ω` and `w ∈ closedBall (x + h k) (b k).rOut` implies `w ∈ Ω`.
  have hball : ∀ k : ℕ, ∀ x ∈ (Ω : Set (WithLp 2 (ℝ × E))),
      Metric.closedBall (x + h k) (b k).rOut ⊆ (Ω : Set (WithLp 2 (ℝ × E))) := by
    intro k x hx w hw
    have hw_dist : ‖w - (x + h k)‖ ≤ δ k := by
      simpa [Metric.mem_closedBall, dist_eq_norm, b] using hw
    have hfst_le : |(w - (x + h k)).fst| ≤ δ k := by
      simpa only [Real.norm_eq_abs] using (WithLp.norm_fst_le ℝ (w - (x + h k))).trans hw_dist
    have hsnd_le : ‖(w - (x + h k)).snd‖ ≤ δ k :=
      (WithLp.norm_snd_le (x := w - (x + h k))).trans hw_dist
    have hfst_eq : (w - (x + h k)).fst = w.fst - (x.fst + ε k) := by simp [h]
    have hsnd_eq : (w - (x + h k)).snd = w.snd - x.snd := by simp [h]
    rw [hfst_eq] at hfst_le
    rw [hsnd_eq] at hsnd_le
    have hφ_le : φ w.snd - φ x.snd ≤ (K : ℝ) * δ k := by
      calc φ w.snd - φ x.snd ≤ |φ w.snd - φ x.snd| := le_abs_self _
        _ = dist (φ w.snd) (φ x.snd) := (Real.dist_eq _ _).symm
        _ ≤ (K : ℝ) * dist w.snd x.snd := hφ.dist_le_mul w.snd x.snd
        _ = (K : ℝ) * ‖w.snd - x.snd‖ := by rw [dist_eq_norm]
        _ ≤ (K : ℝ) * δ k := mul_le_mul_of_nonneg_left hsnd_le K.coe_nonneg
    have hlow : x.fst + ε k - δ k ≤ w.fst := by linarith [neg_le_of_abs_le hfst_le]
    have hε_pos : 0 < ε k := by positivity
    have hδ_eq : ((K : ℝ) + 1) * δ k = ε k / 4 := by
      simp only [δ]
      have hne : (K : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hne]
    have hx_gt : φ x.snd < x.fst := (mem_normalEpigraph φ x).1 hx
    exact (mem_normalEpigraph φ w).2 (by nlinarith)
  -- Smooth shifted approximants `v k` and their `W^{1,2}(Ω)` lifts `uk k`.
  let v : ℕ → WithLp 2 (ℝ × E) → ℝ := fun k x ↦ Wkp.smoothField (b k) (W1p.value u) (x + h k)
  have hv_cd : ∀ k, ContDiff ℝ 1 (v k) := fun k ↦
    ((Wkp.contDiff_smoothField (b k) (W1p.value u)).comp (contDiff_id.add contDiff_const)).of_le
      (by simp)
  have hgrad_v : ∀ k, ∀ x ∈ (Ω : Set (WithLp 2 (ℝ × E))),
      ∇ (v k) x = Wkp.smoothField (b k) (W1p.gradient u) (x + h k) := by
    intro k x hx
    have hcomp : ∇ (v k) x = ∇ (Wkp.smoothField (b k) (W1p.value u)) (x + h k) := by
      simp only [v, gradient, fderiv_comp_add_right]
    rw [hcomp]
    have hu1 : (Wkp.value 1 (u : Wkp volume Ω 2 1)) = W1p.value u := Wkp.value_one u
    have hg1 : (Wkp.iteratedGradient 0 (u : Wkp volume Ω 2 1)) = W1p.gradient u :=
      Wkp.iteratedGradient_zero u
    rw [← hu1, ← hg1]
    exact Wkp.gradient_smoothField (u : Wkp volume Ω 2 1) (b k) (x + h k) (hball k x hx)
  have huk_ex : ∀ k, ∃ w : W1p volume Ω 2,
      W1p.value w =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))] v k ∧
      W1p.gradient w =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))] ∇ (v k) := by
    intro k
    have hv_mem : MemLp (v k) 2 (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) :=
      (Lp.memLp (epigraphShiftAvg Ω (b k) (h k) (W1p.value u))).ae_eq
        (epigraphShiftAvg_ae Ω (b k) (h k) (W1p.value u))
    have hgv_ae : epigraphShiftAvg Ω (b k) (h k) (W1p.gradient u) =ᵐ[
        volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))] ∇ (v k) := by
      filter_upwards [epigraphShiftAvg_ae Ω (b k) (h k) (W1p.gradient u),
        ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
      rw [hx, hgrad_v k x hxΩ]
    have hgv_mem : MemLp (∇ (v k)) 2 (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) :=
      (Lp.memLp (epigraphShiftAvg Ω (b k) (h k) (W1p.gradient u))).ae_eq hgv_ae
    exact W1p.exists_value_gradient_ae_eq_of_contDiffOn (hv_cd k).contDiffOn hv_mem hgv_mem
  choose uk huk_val huk_grad using huk_ex
  have huk_val_eq : ∀ k, W1p.value (uk k) = epigraphShiftAvg Ω (b k) (h k) (W1p.value u) := fun k ↦
    Lp.ext ((huk_val k).trans (epigraphShiftAvg_ae Ω (b k) (h k) (W1p.value u)).symm)
  have huk_grad_eq : ∀ k,
      W1p.gradient (uk k) = epigraphShiftAvg Ω (b k) (h k) (W1p.gradient u) := by
    intro k
    refine Lp.ext ?_
    filter_upwards [huk_grad k, epigraphShiftAvg_ae Ω (b k) (h k) (W1p.gradient u),
      ae_restrict_mem Ω.isOpen.measurableSet] with x h1 h2 hxΩ
    rw [h1, h2, hgrad_v k x hxΩ]
  have huk_norm_le : ∀ k, ‖uk k‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    intro k
    rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq,
      W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, huk_val_eq k, huk_grad_eq k]
    exact add_le_add
      (pow_le_pow_left₀ (norm_nonneg _) (norm_epigraphShiftAvg_le Ω (b k) (h k) (W1p.value u)) 2)
      (pow_le_pow_left₀ (norm_nonneg _) (norm_epigraphShiftAvg_le Ω (b k) (h k) (W1p.gradient u)) 2)
  have huk_tendsto : Tendsto uk atTop (𝓝 u) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hval_t : Tendsto (fun k ↦ ‖W1p.value (uk k) - W1p.value u‖) atTop (𝓝 0) := by
      simp_rw [huk_val_eq]
      exact tendsto_iff_norm_sub_tendsto_zero.1
        (tendsto_epigraphShiftAvg Ω hb_t hh_t (W1p.value u))
    have hgrad_t : Tendsto (fun k ↦ ‖W1p.gradient (uk k) - W1p.gradient u‖) atTop (𝓝 0) := by
      simp_rw [huk_grad_eq]
      exact tendsto_iff_norm_sub_tendsto_zero.1
        (tendsto_epigraphShiftAvg Ω hb_t hh_t (W1p.gradient u))
    have hsq_t : Tendsto (fun k ↦ ‖uk k - u‖ ^ 2) atTop (𝓝 0) := by
      have hrew : (fun k ↦ ‖uk k - u‖ ^ 2) = fun k ↦
          ‖W1p.value (uk k) - W1p.value u‖ ^ 2 + ‖W1p.gradient (uk k) - W1p.gradient u‖ ^ 2 := by
        funext k
        rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
        have hv1 : W1p.value (uk k - u) = W1p.value (uk k) - W1p.value u := by
          rw [← W1p.valueL_apply, map_sub, W1p.valueL_apply, W1p.valueL_apply]
        have hg1 : W1p.gradient (uk k - u) = W1p.gradient (uk k) - W1p.gradient u := by
          rw [← W1p.gradientL_apply, map_sub, W1p.gradientL_apply, W1p.gradientL_apply]
        rw [hv1, hg1]
      rw [hrew]
      simpa using (hval_t.pow 2).add (hgrad_t.pow 2)
    have hsqrt : Tendsto (fun k ↦ Real.sqrt (‖uk k - u‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp hsq_t
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt
  have henergy_le : ∀ k, domainH1PlusSEnergy Ω r hr0 (by linarith : r < 1) (uk k) ≤
      domainH1PlusSEnergy Ω r hr0 (by linarith : r < 1) u := by
    intro k
    rw [domainH1PlusSEnergy_def, domainH1PlusSEnergy_def]
    refine add_le_add (ENNReal.ofReal_le_ofReal (huk_norm_le k)) ?_
    have huk_g_ae : W1p.gradient (uk k) =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))]
        fun x ↦ Wkp.smoothField (b k) (W1p.gradient u) (x + h k) := by
      filter_upwards [huk_grad k, ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
      rw [hx, hgrad_v k x hxΩ]
    exact epigraph_shifted_mollification_slob_le (b k) (h k) (hball k) u (uk k) huk_g_ae
  -- Extract an a.e.-convergent subsequence of traces and apply Fatou's lemma on `E × E`.
  have htr_tendsto :
      Tendsto (fun k ↦ W1p.normalEpigraphTrace (p := 2) ENNReal.ofNat_ne_top hφ (uk k))
        atTop (𝓝 (W1p.normalEpigraphTrace (p := 2) ENNReal.ofNat_ne_top hφ u)) :=
    ((W1p.normalEpigraphTrace (p := 2) ENNReal.ofNat_ne_top hφ).continuous.tendsto u).comp
      huk_tendsto
  obtain ⟨ns, -, hae_sub⟩ := (tendstoInMeasure_of_tendsto_Lp htr_tendsto).exists_seq_tendsto_ae
  have htr_uk_ae : ∀ᵐ x ∂(volume : Measure E), ∀ k : ℕ,
      W1p.normalEpigraphTrace (p := 2) ENNReal.ofNat_ne_top hφ (uk k) x =
        v k (WithLp.toLp 2 (φ x, x)) := by
    rw [ae_all_iff]
    intro k
    filter_upwards [W1p.normalEpigraphTrace_apply_ae_of_continuousOn ENNReal.ofNat_ne_top hφ
      (hv_cd k).continuous.continuousOn (huk_val k)] with x hx
    have hγ : normalGraphEmbedding φ x = WithLp.toLp 2 (φ x, x) :=
      (WithLp.ext_iff 2).2
        (Prod.ext (normalGraphEmbedding_fst φ x) (normalGraphEmbedding_snd φ x))
    rw [hx, hγ]
  have hae_v : ∀ᵐ x ∂(volume : Measure E),
      Tendsto (fun j ↦ v (ns j) (WithLp.toLp 2 (φ x, x))) atTop
        (𝓝 (W1p.normalEpigraphTrace (p := 2) ENNReal.ofNat_ne_top hφ u x)) := by
    filter_upwards [hae_sub, htr_uk_ae] with x h1 h2
    exact h1.congr fun j ↦ h2 (ns j)
  refine slobodeckij_le_of_ae_tendsto (fun j ↦ ?_)
    (Lp.aestronglyMeasurable
      (W1p.normalEpigraphTrace (p := 2) ENNReal.ofNat_ne_top hφ u)).aemeasurable hae_v (fun j ↦ ?_)
  · exact ((hv_cd (ns j)).continuous.comp
      ((WithLp.homeomorphProd 2 ℝ E).symm.continuous.comp
        (φ.continuous.prodMk continuous_id))).measurable
  · exact (hSmooth (v (ns j)) (hv_cd (ns j)) (uk (ns j)) (huk_val (ns j))
      (huk_grad (ns j))).trans (mul_le_mul_right (henergy_le (ns j)) _)

end EpigraphTrace

end PolyhedralSteklovRegularity.EpigraphFractionalTrace
