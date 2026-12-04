/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SobolevSymmetrization.CoareaShell
public import PaperLib.Analysis.SobolevSymmetrization.QuantitativePolyaSzego

import PaperLib.Analysis.SobolevSymmetrization.RadialPLaplacian
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.BoundedVariation.Ball
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.Analysis.Sobolev.WeakDeriv.Limit
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.Analysis.Sobolev.W1p.LevelSet

/-!
# Radial Weak-Derivative Calculus and Exact Coarea Energy Identity for `u*`

This module develops the radial weak-derivative calculus for the Schwarz symmetrization `u*` of
`u ∈ W^{1,p}_0(Ω)` (`0 < n`, `1 < p < ∞`) on bounded open subsets `Ω ⊆ ℝⁿ`, establishing:

1. **Radial weak-derivative identification**: the radial profile `g₀` of `u*` satisfies
   `HasWeakLineDerivOn` on `(0, ∞)` with derivative given by the spherical average `g'` of the
   radial component of `∇u*`, admitting a continuous antitone representative `v` vanishing on
   `[R, ∞)` with `∇u*(x) = (g'(|x|) / |x|) x` a.e. on `B(0, R)`.
2. **Exact coarea energy identity**:
   `∫_{Ω*} ‖∇u*‖^p = ∫_0^∞ P({u* > t})^p / (-μ_{u*}'(t))^{p-1} dt`.

## Main declarations

* `TauCeti.radialProfile_continuous_and_gradient_ae`;
* `TauCeti.setIntegral_norm_gradient_rpow_schwarzSymmetrization_eq_perimeter_div`.
-/

public section

noncomputable section

namespace TauCeti

open Bornology Filter _root_.MeasureTheory Metric Module Set TopologicalSpace Topology
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal

/-! ### 1. Radial Weak-Derivative Calculus for `u*` -/

section RadialProfileCalculus

variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞} [Fact (1 ≤ p)]

private lemma exists_pos_tsupport_subset_Ioi (η : 𝓓((⟨Ioi (0 : ℝ), isOpen_Ioi⟩ : Opens ℝ), ℝ)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, r < δ → (η : ℝ → ℝ) r = 0 := by
  by_cases hne : (tsupport (η : ℝ → ℝ)).Nonempty
  · obtain ⟨r₀, hr₀, hr₀_min⟩ := η.hasCompactSupport.exists_isMinOn hne continuousOn_id
    refine ⟨r₀, η.tsupport_subset hr₀, fun r hr ↦ image_eq_zero_of_notMem_tsupport fun hmem ↦
      hr.not_ge (hr₀_min hmem)⟩
  · exact ⟨1, one_pos, fun r _ ↦ image_eq_zero_of_notMem_tsupport (not_nonempty_iff_eq_empty.1 hne ▸
      notMem_empty r)⟩

private def radialDivTestField {n : ℕ}
    (η : 𝓓((⟨Ioi (0 : ℝ), isOpen_Ioi⟩ : Opens ℝ), ℝ)) :
    𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), EuclideanSpace ℝ (Fin n)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let Φ : E → E := fun x ↦ (if x = 0 then 0 else (η : ℝ → ℝ) ‖x‖ * ‖x‖ ^ (-(n : ℤ))) • x
  have hΦ_cd : ContDiff ℝ (⊤ : ℕ∞) Φ := by
    obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_tsupport_subset_Ioi η
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx0 : x = 0
    · rw [hx0]
      refine (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq
        (Filter.eventually_of_mem (ball_mem_nhds 0 hδ_pos) fun y hy ↦ ?_)
      by_cases hy0 : y = 0 <;> simp [Φ, hy0, hδ _ (mem_ball_zero_iff.1 hy)]
    · have hn : ContDiffAt ℝ (⊤ : ℕ∞) norm x := contDiffAt_norm (𝕜 := ℝ) hx0
      have hne : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx0
      have hloc : Φ =ᶠ[𝓝 x] fun y ↦ ((η : ℝ → ℝ) ‖y‖ * (‖y‖ ^ n)⁻¹) • y :=
        Filter.eventually_of_mem (isOpen_ne.mem_nhds hx0) fun y (hy : y ≠ 0) ↦ by
          simp [Φ, hy, zpow_neg, zpow_natCast]
      exact ((((η.contDiff.contDiffAt.comp x hn).mul
        ((hn.pow n).inv (pow_ne_zero n hne))).smul contDiffAt_id).congr_of_eventuallyEq hloc)
  have hΦ_supp : HasCompactSupport Φ := by
    obtain ⟨M, hM⟩ := η.hasCompactSupport.isBounded.subset_ball (0 : ℝ)
    refine .of_support_subset_isCompact (isCompact_closedBall (0 : E) (max M 0)) fun x hx ↦ ?_
    by_contra hxM
    rw [mem_closedBall_zero_iff, not_le] at hxM
    have hx_pos : 0 < ‖x‖ := (le_max_right M 0).trans_lt hxM
    have hx0 : x ≠ 0 := norm_ne_zero_iff.1 hx_pos.ne'
    have hη0 : (η : ℝ → ℝ) ‖x‖ = 0 := image_eq_zero_of_notMem_tsupport fun h ↦
      (mem_ball_zero_iff.1 (hM h)).not_ge (by
        rw [Real.norm_of_nonneg hx_pos.le]; exact (le_max_left M 0).trans hxM.le)
    exact hx (by simp [Φ, hx0, hη0])
  exact ⟨Φ, hΦ_cd, hΦ_supp, by simp⟩

private lemma divergenceCLM_radialDivTestField {n : ℕ}
    (η : 𝓓((⟨Ioi (0 : ℝ), isOpen_Ioi⟩ : Opens ℝ), ℝ)) (x : EuclideanSpace ℝ (Fin n)) :
    TestFunction.divergenceCLM (radialDivTestField η) x =
      if x = 0 then 0 else deriv (η : ℝ → ℝ) ‖x‖ * ‖x‖ ^ (1 - (n : ℤ)) := by
  let E := EuclideanSpace ℝ (Fin n)
  rw [TestFunction.divergenceCLM_apply]
  by_cases hx0 : x = 0
  · simp only [hx0, ↓reduceIte]
    obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_tsupport_subset_Ioi η
    have hloc : (radialDivTestField η : E → E) =ᶠ[𝓝 0] fun _ ↦ 0 :=
      Filter.eventually_of_mem (ball_mem_nhds 0 hδ_pos) fun y hy ↦ by
        by_cases hy0 : y = 0 <;> simp [radialDivTestField, hy0, hδ _ (mem_ball_zero_iff.1 hy)]
    rw [hloc.fderiv_eq]; simp
  · simp only [hx0, ↓reduceIte]
    let χ : E → ℝ := fun y ↦ (η : ℝ → ℝ) ‖y‖ * ‖y‖ ^ (-(n : ℤ))
    have hloc : (radialDivTestField η : E → E) =ᶠ[𝓝 x] fun y ↦ χ y • y :=
      Filter.eventually_of_mem (isOpen_ne.mem_nhds hx0) fun y (hy : y ≠ 0) ↦ by
        simp [radialDivTestField, χ, hy]
    have hnorm : HasFDerivAt (norm : E → ℝ) (innerSL ℝ (‖x‖⁻¹ • x)) x :=
      (TauCeti.hasFDerivAt_norm_of_ne hx0).congr_fderiv
        (by ext v; simp [innerSL_apply_apply, smul_eq_mul])
    have hη_d : HasDerivAt (η : ℝ → ℝ) (deriv (η : ℝ → ℝ) ‖x‖) ‖x‖ :=
      (η.contDiff.differentiable (by simp) ‖x‖).hasDerivAt
    have hzp : HasDerivAt (fun r : ℝ ↦ r ^ (-(n : ℤ)))
        ((-(n : ℤ) : ℝ) * ‖x‖ ^ (-(n : ℤ) - 1)) ‖x‖ :=
      (hasDerivAt_zpow (-(n : ℤ)) ‖x‖ (Or.inl (norm_ne_zero_iff.2 hx0))).congr_deriv
        (by push_cast; ring)
    have hχ_d : HasFDerivAt χ ((deriv (η : ℝ → ℝ) ‖x‖ * ‖x‖ ^ (-(n : ℤ)) +
        (η : ℝ → ℝ) ‖x‖ * ((-(n : ℤ) : ℝ) * ‖x‖ ^ (-(n : ℤ) - 1))) •
        innerSL ℝ (‖x‖⁻¹ • x)) x := (hη_d.mul hzp).comp_hasFDerivAt x hnorm
    have htrace := trace_fderiv_smul hχ_d.differentiableAt
      (differentiableAt_id : DifferentiableAt ℝ id x)
    change LinearMap.trace ℝ E (fderiv ℝ (radialDivTestField η : E → E) x) = _
    rw [hloc.fderiv_eq]
    change LinearMap.trace ℝ E (fderiv ℝ (fun y : E ↦ χ y • id y) x) = _
    rw [htrace, fderiv_id, ContinuousLinearMap.coe_id, LinearMap.trace_id,
      finrank_euclideanSpace_fin, hχ_d.fderiv]
    have hinner : innerSL ℝ (‖x‖⁻¹ • x) x = ‖x‖ := by
      rw [innerSL_apply_apply, real_inner_smul_left, real_inner_self_eq_norm_sq,
        inv_mul_eq_div, sq, mul_div_cancel_left₀ _ (norm_ne_zero_iff.2 hx0)]
    have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx0
    have hpow1 : ‖x‖ ^ (-(n : ℤ) - 1) * ‖x‖ = ‖x‖ ^ (-(n : ℤ)) := by
      rw [← zpow_add_one₀ hnx, sub_add_cancel]
    have hpow2 : ‖x‖ ^ (-(n : ℤ)) * ‖x‖ = ‖x‖ ^ (1 - (n : ℤ)) := by
      rw [mul_comm, ← zpow_one_add₀ hnx, sub_eq_add_neg]
    simp only [smul_apply, hinner, smul_eq_mul, χ, id_eq]
    linear_combination deriv (η : ℝ → ℝ) ‖x‖ * hpow2 + ((η : ℝ → ℝ) ‖x‖ * (-(n : ℝ))) * hpow1

private lemma integral_eq_integral_Ioi_toSphere {n : ℕ} (hn : 0 < n)
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : Integrable F volume) :
    ∫ x, F x = ∫ r in Ioi (0 : ℝ), r ^ (n - 1) *
      ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        F (r • θ.1) ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let E := EuclideanSpace ℝ (Fin n)
  let μ : Measure E := volume
  have hmp := μ.measurePreserving_homeomorphUnitSphereProd
  rw [finrank_euclideanSpace_fin] at hmp
  let g_pol : sphere (0 : E) 1 × Ioi (0 : ℝ) → ℝ := fun q ↦ F (q.2.1 • q.1.1)
  have hcomp : g_pol ∘ homeomorphUnitSphereProd E = fun x : ({(0 : E)}ᶜ : Set E) ↦ F x.1 := by
    funext x
    simp only [g_pol, Function.comp_apply, homeomorphUnitSphereProd_apply_fst_coe,
      homeomorphUnitSphereProd_apply_snd_coe]
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 x.2), one_smul]
  have hF_comap : Integrable (fun x : ({(0 : E)}ᶜ : Set E) ↦ F x.1) (μ.comap Subtype.val) := by
    change Integrable (F ∘ Subtype.val) (μ.comap Subtype.val)
    rw [← integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl]
    exact hF.integrableOn
  have hg_int : Integrable g_pol (μ.toSphere.prod (Measure.volumeIoiPow (n - 1))) := by
    rw [← hmp.integrable_comp_emb (Homeomorph.measurableEmbedding _), hcomp]
    exact hF_comap
  calc ∫ x, F x ∂μ
      = ∫ x : ({(0 : E)}ᶜ : Set E), F x.1 ∂(μ.comap Subtype.val) := by
          rw [integral_subtype_comap (measurableSet_singleton _).compl F, restrict_compl_singleton]
    _ = ∫ q, g_pol q ∂(μ.toSphere.prod (Measure.volumeIoiPow (n - 1))) := by
          have h := hmp.integral_comp (Homeomorph.measurableEmbedding _) g_pol
          simpa only [Function.comp_def, ← congrFun hcomp] using h
    _ = ∫ r : Ioi (0 : ℝ), (∫ θ : sphere (0 : E) 1, g_pol (θ, r) ∂μ.toSphere)
          ∂(Measure.volumeIoiPow (n - 1)) := integral_prod_symm g_pol hg_int
    _ = ∫ r in Ioi (0 : ℝ), r ^ (n - 1) *
          ∫ θ : sphere (0 : E) 1, F (r • θ.1) ∂μ.toSphere := by
          simp only [g_pol, Measure.volumeIoiPow, ENNReal.ofReal]
          rw [integral_withDensity_eq_integral_smul
              ((measurable_subtype_coe.pow_const _).real_toNNReal),
            integral_subtype_comap measurableSet_Ioi fun r ↦ Real.toNNReal (r ^ (n - 1)) •
              ∫ θ : sphere (0 : E) 1, F (r • θ.1) ∂μ.toSphere]
          refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
          rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hr.out.le _), smul_eq_mul]

private lemma radialProfile_hasWeakLineDerivOn {n : ℕ} (hn : 0 < n)
    (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u : W1p0 volume Ω p) {g₀ : ℝ → ℝ}
    (hg₀_nn : ∀ r, 0 ≤ g₀ r) (hg₀_anti : AntitoneOn g₀ (Ioi 0))
    (hg₀_zero : ∀ r, symmetrizedRadius volume (Ω : Set (EuclideanSpace ℝ (Fin n))) ≤ r → g₀ r = 0)
    (huStar_rad : ⇑(W1p.value (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
        W1p volume (symmetrizedBallOpens volume Ω) p)) =ᵐ[volume.restrict
        (symmetrizedBall volume (Ω : Set (EuclideanSpace ℝ (Fin n))))] fun x ↦ g₀ ‖x‖) :
    let ω : ℝ := (n : ℝ) * (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal
    let uExt := W1p0.extendByZeroL (Omega' := (⊤ : Opens (EuclideanSpace ℝ (Fin n)))) le_top
      (W1p0.schwarzSymmetrization hΩ hp1 hp_top u)
    let g' : ℝ → ℝ := fun r ↦ ω⁻¹ * ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ⟪W1p.gradient (uExt : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin n))) p) (r • θ.1),
        θ.1⟫_ℝ ∂volume.toSphere
    HasWeakLineDerivOn volume ⟨Ioi 0, isOpen_Ioi⟩ g₀ g' 1 := by
  intro ω uExt g'
  let E := EuclideanSpace ℝ (Fin n)
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let R := symmetrizedRadius volume (Ω : Set E)
  have hω_pos : 0 < ω := mul_pos (Nat.cast_pos.2 hn)
    (ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne)
  have hsp_univ : (volume : Measure E).toSphere.real univ = ω := by
    rw [Measure.real_def, Measure.toSphere_apply_univ, finrank_euclideanSpace_fin,
      ENNReal.toReal_mul, ENNReal.toReal_natCast]
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hg_meas : Measurable (⇑(W1p.gradient (uExt : W1p volume (⊤ : Opens E) p))) :=
    (Lp.stronglyMeasurable _).measurable
  have hGint : Integrable (fun x : E ↦
      ‖W1p.gradient (uExt : W1p volume (⊤ : Opens E) p) x‖ ^ p.toReal) volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      (Lp.memLp (W1p.gradient (uExt : W1p volume (⊤ : Opens E) p))).integrable_norm_rpow hp0 hp_top
  obtain ⟨_, _, _, hg'_loc_on⟩ :=
    radialAvg_measurable_and_integrableOn hn hp1 hp_top hg_meas hGint R
  have hg₀_loc : LocallyIntegrableOn g₀ (Ioi 0) volume := by
    refine (locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed).2 fun K hKsub hKc ↦ ?_
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact integrableOn_empty
    · obtain ⟨a, haK, ha_min⟩ := hKc.exists_isMinOn hKne continuousOn_id
      have : IsFiniteMeasure (volume.restrict K) :=
        isFiniteMeasure_restrict.mpr hKc.measure_lt_top.ne
      refine Integrable.of_bound ((aemeasurable_restrict_of_antitoneOn measurableSet_Ioi
        hg₀_anti).aestronglyMeasurable.mono_measure (Measure.restrict_mono hKsub le_rfl)) (g₀ a) ?_
      filter_upwards [ae_restrict_mem hKc.measurableSet] with r hrK
      rw [Real.norm_of_nonneg (hg₀_nn r)]; exact hg₀_anti (hKsub haK) (hKsub hrK) (ha_min hrK)
  refine hasWeakLineDerivOn_iff_testFunction.2 ⟨inferInstance, hg₀_loc, hg'_loc_on, fun η ↦ ?_⟩
  let Φ := radialDivTestField (n := n) η
  have hweak_u := (W1p.hasWeakFDerivOn
    (uExt : W1p volume (⊤ : Opens E) p)).integral_divergenceCLM_smul_eq_neg_integral Φ
  simp only [smul_eq_mul, innerSL_apply_apply] at hweak_u
  have huExt_ae :
      ⇑(W1p.value (uExt : W1p volume (⊤ : Opens E) p)) =ᵐ[volume] fun x : E ↦ g₀ ‖x‖ := by
    have hball := symmetrizedBall_eq_ball_symmetrizedRadius volume hΩ.measure_lt_top.ne
    let Ωs := symmetrizedBallOpens volume Ω
    have h1 : ⇑(W1p.value (uExt : W1p volume (⊤ : Opens E) p)) =ᵐ[volume]
        (Ωs : Set E).indicator (⇑(W1p.value (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
          W1p volume Ωs p))) := by
      dsimp only [uExt]; rw [W1p0.value_extendByZeroL]
      simpa only [Opens.coe_top, Measure.restrict_univ] using coeFn_extendByZeroLpₗᵢ ℝ
        Ωs.isOpen.nullMeasurableSet (SetLike.coe_subset_coe.mpr (le_top : Ωs ≤ ⊤)) _
    filter_upwards [h1, (ae_restrict_iff' (measurableSet_symmetrizedBall volume _)).1 huStar_rad]
      with x hx1 hx2
    rw [hx1]
    by_cases hx : x ∈ (Ωs : Set E)
    · rw [indicator_of_mem hx, hx2 (coe_symmetrizedBallOpens volume Ω ▸ hx)]
    · rw [indicator_of_notMem hx]
      rw [coe_symmetrizedBallOpens, hball, mem_ball_zero_iff, not_lt] at hx
      exact (hg₀_zero ‖x‖ hx).symm
  have hL_int : Integrable (fun x : E ↦ TestFunction.divergenceCLM Φ x * g₀ ‖x‖) volume := by
    have hv_li : LocallyIntegrable (⇑(W1p.value (uExt : W1p volume (⊤ : Opens E) p))) volume := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        (Lp.memLp (W1p.value (uExt : W1p volume (⊤ : Opens E) p))).locallyIntegrable Fact.out
    exact ((TestFunction.divergenceCLM Φ).integrable_smul (hv_li.locallyIntegrableOn _)).congr
      (huExt_ae.mono fun x hx ↦ by simp only [smul_eq_mul]; rw [hx])
  have hR_int : Integrable (fun x : E ↦
      ⟪W1p.gradient (uExt : W1p volume (⊤ : Opens E) p) x, (Φ : E → E) x⟫_ℝ) volume := by
    have hgrad_K : IntegrableOn
        (fun x : E ↦ ‖W1p.gradient (uExt : W1p volume (⊤ : Opens E) p) x‖)
        (tsupport (Φ : E → E)) volume := by
      have hloc : LocallyIntegrable
          (⇑(W1p.gradient (uExt : W1p volume (⊤ : Opens E) p))) volume := by
        simpa only [Opens.coe_top, Measure.restrict_univ] using
          (Lp.memLp (W1p.gradient (uExt : W1p volume (⊤ : Opens E) p))).locallyIntegrable Fact.out
      exact (hloc.integrableOn_isCompact Φ.hasCompactSupport).norm
    obtain ⟨C, hC⟩ := Φ.hasCompactSupport.isCompact.exists_bound_of_continuousOn
      Φ.continuous.continuousOn
    refine (integrableOn_iff_integrable_of_support_subset (f := fun x : E ↦
        ⟪W1p.gradient (uExt : W1p volume (⊤ : Opens E) p) x, (Φ : E → E) x⟫_ℝ)
        (fun x hx ↦ subset_tsupport (Φ : E → E) fun h0 ↦ hx (by simp [h0]))).1 ?_
    refine (hgrad_K.const_mul (max C 0)).mono' ((continuous_inner.measurable.comp
      (hg_meas.prodMk Φ.continuous.measurable)).aestronglyMeasurable).restrict
      (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, mul_comm]
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    by_cases hx : x ∈ tsupport (Φ : E → E)
    · exact (hC x hx).trans (le_max_left C 0)
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]; exact le_max_right C 0
  have hLHS : ∫ x, TestFunction.divergenceCLM Φ x *
        W1p.value (uExt : W1p volume (⊤ : Opens E) p) x =
      ω * ∫ r, lineDeriv ℝ (η : ℝ → ℝ) r 1 • g₀ r := by
    rw [integral_congr_ae (huExt_ae.mono fun x hx ↦ by rw [hx]),
      integral_eq_integral_Ioi_toSphere hn hL_int]
    have hcon : EqOn (fun r : ℝ ↦ r ^ (n - 1) * ∫ θ : sphere (0 : E) 1,
          TestFunction.divergenceCLM Φ (r • θ.1) * g₀ ‖r • θ.1‖ ∂(volume : Measure E).toSphere)
        (fun r : ℝ ↦ ω * (deriv (η : ℝ → ℝ) r * g₀ r)) (Ioi 0) := fun r hr ↦ by
      have hr0 : (r : ℝ) ≠ 0 := hr.out.ne'
      have hsub : ∀ θ : sphere (0 : E) 1, TestFunction.divergenceCLM Φ (r • θ.1) *
          g₀ ‖r • θ.1‖ = deriv (η : ℝ → ℝ) r * r ^ (1 - (n : ℤ)) * g₀ r := fun θ ↦ by
        have hnrm : ‖r • θ.1‖ = r := by
          rw [norm_smul, Real.norm_of_nonneg hr.out.le, norm_eq_of_mem_sphere θ, mul_one]
        rw [divergenceCLM_radialDivTestField η, ite_eq_right (norm_ne_zero_iff.1 (by rwa [hnrm])),
          hnrm]
      simp_rw [hsub, integral_const, smul_eq_mul, hsp_univ]
      have hpow : r ^ (n - 1) * r ^ (1 - (n : ℤ)) = 1 := by
        rw [← zpow_natCast r (n - 1), ← zpow_add₀ hr0, Nat.cast_sub hn, Nat.cast_one]; simp
      calc r ^ (n - 1) * (ω * (deriv (η : ℝ → ℝ) r * r ^ (1 - (n : ℤ)) * g₀ r))
          = ω * (deriv (η : ℝ → ℝ) r * g₀ r * (r ^ (n - 1) * r ^ (1 - (n : ℤ)))) := by ring
        _ = ω * (deriv (η : ℝ → ℝ) r * g₀ r) := by rw [hpow, mul_one]
    rw [setIntegral_congr_fun measurableSet_Ioi hcon, integral_const_mul]
    congr 1
    have hline : ∀ r : ℝ, lineDeriv ℝ (η : ℝ → ℝ) r 1 • g₀ r = deriv (η : ℝ → ℝ) r * g₀ r :=
      fun r ↦ by
        rw [(η.contDiff.differentiable (by simp) r).lineDeriv_eq_fderiv, fderiv_eq_smul_deriv]
        simp [smul_eq_mul]
    simp_rw [hline]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero
      (μ := volume) (f := fun r : ℝ ↦ deriv (η : ℝ → ℝ) r * g₀ r) (s := Ioi (0 : ℝ))
      fun r hr ↦ by
        have h0 : deriv (η : ℝ → ℝ) r = 0 := Function.notMem_support.1 fun h ↦
          hr (η.tsupport_subset (support_deriv_subset h))
        rw [h0, zero_mul]
  have hRHS : -∫ x, ⟪W1p.gradient (uExt : W1p volume (⊤ : Opens E) p) x, (Φ : E → E) x⟫_ℝ =
      -(ω * ∫ r, (η : ℝ → ℝ) r • g' r) := by
    congr 1; rw [integral_eq_integral_Ioi_toSphere hn hR_int]
    have hcon : EqOn (fun r : ℝ ↦ r ^ (n - 1) * ∫ θ : sphere (0 : E) 1,
          ⟪W1p.gradient (uExt : W1p volume (⊤ : Opens E) p) (r • θ.1), (Φ : E → E) (r • θ.1)⟫_ℝ
            ∂(volume : Measure E).toSphere)
        (fun r : ℝ ↦ ω * ((η : ℝ → ℝ) r * g' r)) (Ioi 0) := fun r hr ↦ by
      have hr0 : (r : ℝ) ≠ 0 := hr.out.ne'
      have hsub : ∀ θ : sphere (0 : E) 1,
          ⟪W1p.gradient (uExt : W1p volume (⊤ : Opens E) p) (r • θ.1), (Φ : E → E) (r • θ.1)⟫_ℝ =
            ((η : ℝ → ℝ) r * r ^ (1 - (n : ℤ))) *
              ⟪W1p.gradient (uExt : W1p volume (⊤ : Opens E) p) (r • θ.1), θ.1⟫_ℝ := fun θ ↦ by
        have hnrm : ‖r • θ.1‖ = r := by
          rw [norm_smul, Real.norm_of_nonneg hr.out.le, norm_eq_of_mem_sphere θ, mul_one]
        have hne : r • θ.1 ≠ 0 := norm_ne_zero_iff.1 (by rwa [hnrm])
        have hΦx : (Φ : E → E) (r • θ.1) = ((η : ℝ → ℝ) r * r ^ (1 - (n : ℤ))) • θ.1 := by
          simp only [Φ, radialDivTestField, TestFunction.coe_mk, ite_eq_right hne, hnrm, smul_smul]
          congr 1
          rw [mul_assoc, mul_comm (r ^ (-(n : ℤ))) r, ← zpow_one_add₀ hr0, sub_eq_add_neg]
        rw [hΦx, real_inner_smul_right]
      simp_rw [hsub, integral_const_mul]
      have hpow : r ^ (n - 1) * r ^ (1 - (n : ℤ)) = 1 := by
        rw [← zpow_natCast r (n - 1), ← zpow_add₀ hr0, Nat.cast_sub hn, Nat.cast_one]; simp
      dsimp only [g']
      calc r ^ (n - 1) * ((η : ℝ → ℝ) r * r ^ (1 - (n : ℤ)) * ∫ θ : sphere (0 : E) 1,
            ⟪W1p.gradient (uExt : W1p volume (⊤ : Opens E) p) (r • θ.1), θ.1⟫_ℝ
              ∂(volume : Measure E).toSphere)
          = ω * ((η : ℝ → ℝ) r * (ω⁻¹ * ∫ θ : sphere (0 : E) 1,
              ⟪W1p.gradient (uExt : W1p volume (⊤ : Opens E) p) (r • θ.1), θ.1⟫_ℝ
                ∂(volume : Measure E).toSphere)) * (r ^ (n - 1) * r ^ (1 - (n : ℤ))) := by
            field_simp [hω_pos.ne']
        _ = ω * ((η : ℝ → ℝ) r * g' r) := by rw [hpow, mul_one]
    rw [setIntegral_congr_fun measurableSet_Ioi hcon, integral_const_mul]
    congr 1
    simp only [smul_eq_mul]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero
      (μ := volume) (f := fun r : ℝ ↦ (η : ℝ → ℝ) r * g' r) (s := Ioi (0 : ℝ))
      fun r hr ↦ by
        rw [image_eq_zero_of_notMem_tsupport fun h ↦ hr (η.tsupport_subset h), zero_mul]
  rw [hLHS, hRHS] at hweak_u
  exact mul_left_cancel₀ hω_pos.ne' (by linarith)


end RadialProfileCalculus

/-! ### 2. Radial Gradient Identification and Exact Coarea Energy Identity for `u*` -/

section RadialCoareaEnergy

variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞} [Fact (1 ≤ p)]

private lemma hasWeakFDerivOn_radial_annulus {n : ℕ} (hn : 0 < n) {a R : ℝ}
    (ha_pos : 0 < a) (ha_lt : a < R) {v g' : ℝ → ℝ}
    (hv_cont : ContinuousOn v (Ioi 0)) (hg'_meas : Measurable g')
    (hg'_Ioo : IntegrableOn g' (Ioo a R) volume)
    (hftc : ∀ s ∈ Icc a R, ∀ t ∈ Icc a R, ∫ r in s..t, g' r = v t - v s) :
    let E := EuclideanSpace ℝ (Fin n)
    let Ωm : Opens E := ⟨ball 0 R \ closedBall 0 a, isOpen_ball.sdiff isClosed_closedBall⟩
    HasWeakFDerivOn volume Ωm (fun x : E ↦ v ‖x‖)
      (fun x : E ↦ innerSL ℝ ((g' ‖x‖ / ‖x‖) • x)) := by
  intro E Ωm
  have : Nontrivial E := by have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩; infer_instance
  have hmem_ax : ∀ x ∈ (Ωm : Set E), a < ‖x‖ ∧ ‖x‖ < R := fun x hx ↦
    ⟨lt_of_not_ge (fun h ↦ hx.2 (mem_closedBall_zero_iff.2 h)), mem_ball_zero_iff.1 hx.1⟩
  have hg'_ind : Integrable ((Ioo a R).indicator g') volume :=
    (integrable_indicator_iff measurableSet_Ioo).2 hg'_Ioo
  have hex : ∀ k : ℕ, ∃ h : ℝ → ℝ, HasCompactSupport h ∧
      (∫ r, ‖(Ioo a R).indicator g' r - h r‖) ≤ 1 / ((k : ℝ) + 1) ∧
      Continuous h ∧ Integrable h volume := fun k ↦
    hg'_ind.exists_hasCompactSupport_integral_sub_le (one_div_pos.2 (by positivity))
  choose hk _ hk_int hk_cont hk_lint using hex
  let vk : ℕ → ℝ → ℝ := fun k r ↦ v a + ∫ s in a..r, hk k s
  have hvk_weak : ∀ k : ℕ, HasWeakFDerivOn volume Ωm (fun x : E ↦ vk k ‖x‖)
      (fun x : E ↦ innerSL ℝ ((hk k ‖x‖ / ‖x‖) • x)) := fun k ↦ by
    have hd : ∀ x ∈ (Ωm : Set E), HasFDerivAt (fun y : E ↦ vk k ‖y‖)
        (innerSL ℝ ((hk k ‖x‖ / ‖x‖) • x)) x := fun x hx ↦
      PDE.hasFDerivAt_comp_norm (norm_ne_zero_iff.1 (ha_pos.trans (hmem_ax x hx).1).ne')
        ((intervalIntegral.integral_hasDerivAt_right ((hk_cont k).intervalIntegrable _ _)
          ((hk_cont k).stronglyMeasurableAtFilter volume (𝓝 ‖x‖))
          (hk_cont k).continuousAt).const_add (v a))
    have hcont_U : ContinuousOn (fun x : E ↦ innerSL ℝ ((hk k ‖x‖ / ‖x‖) • x)) Ωm :=
      (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).continuous.comp_continuousOn
        ((((hk_cont k).comp continuous_norm).continuousOn.div continuous_norm.continuousOn
          fun x hx ↦ (ha_pos.trans (hmem_ax x hx).1).ne').smul continuousOn_id)
    have hfderiv : EqOn (fderiv ℝ (fun y : E ↦ vk k ‖y‖))
        (fun x : E ↦ innerSL ℝ ((hk k ‖x‖ / ‖x‖) • x)) Ωm := fun x hx ↦ (hd x hx).fderiv
    exact (hasWeakFDerivOn_of_differentiableOn ((hcont_U.congr fun x hx ↦
      hfderiv hx).locallyIntegrableOn Ωm.isOpen.measurableSet)
      fun x hx ↦ (hd x hx).differentiableAt).congr_ae_deriv
      ((ae_restrict_iff' Ωm.isOpen.measurableSet).2 (.of_forall hfderiv))
  let W : E → E →L[ℝ] ℝ := fun x ↦ innerSL ℝ ((g' ‖x‖ / ‖x‖) • x)
  have hW_int : IntegrableOn W Ωm volume := by
    have hW_m : AEStronglyMeasurable W (volume.restrict Ωm) :=
      ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).continuous.measurable.comp
        (((hg'_meas.comp continuous_norm.measurable).div continuous_norm.measurable).smul
          measurable_id)).aestronglyMeasurable.mono_measure Measure.restrict_le_self
    have hrad_int : IntegrableOn (fun x : E ↦ |g' ‖x‖|) Ωm volume := by
      refine ⟨(continuous_abs.measurable.comp (hg'_meas.comp
        continuous_norm.measurable)).aestronglyMeasurable.mono_measure Measure.restrict_le_self, ?_⟩
      rw [HasFiniteIntegral]
      have hcongr : ∫⁻ x in (Ωm : Set E), ‖|g' ‖x‖|‖ₑ =
          ∫⁻ x in ball (0 : E) R \ closedBall 0 a, ‖g' ‖x‖‖ₑ :=
        setLIntegral_congr_fun Ωm.isOpen.measurableSet fun x _ ↦ by
          simp only [Real.eNorm_eq_ofReal_abs, abs_abs]
      rw [hcongr, setLIntegral_fun_norm_annulus hn ha_pos.le R (g := fun r ↦ ‖g' r‖ₑ)
          hg'_meas.eNorm, ← setLIntegral_congr Ioo_ae_eq_Ioc]
      refine ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.natCast_lt_top n)
        measure_ball_lt_top) ?_
      have hle : ∫⁻ r in Ioo a R, ENNReal.ofReal (r ^ (n - 1)) * ‖g' r‖ₑ ≤
          ENNReal.ofReal (R ^ (n - 1)) * ∫⁻ r in Ioo a R, ‖g' r‖ₑ := by
        rw [← lintegral_const_mul'' _ hg'_meas.eNorm.aemeasurable]
        refine setLIntegral_mono' measurableSet_Ioo fun r hr ↦ mul_le_mul_of_nonneg_right
          (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (ha_pos.trans hr.1).le hr.2.le _)) zero_le
      exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg'_Ioo.2)
    refine hrad_int.mono' hW_m ((ae_restrict_mem Ωm.isOpen.measurableSet).mono fun x hx ↦ ?_)
    refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun y ↦
      (abs_real_inner_le_norm _ y).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg y))
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (ha_pos.trans (hmem_ax x hx).1),
      div_mul_cancel₀ _ (ha_pos.trans (hmem_ax x hx).1).ne']
  have hk_Ioo : ∀ k, ∫ s in Ioo a R, |hk k s - g' s| ≤ 1 / ((k : ℝ) + 1) := fun k ↦ by
    rw [← integral_indicator measurableSet_Ioo]
    refine (integral_mono_of_nonneg (.of_forall fun r ↦ indicator_nonneg (fun _ _ ↦ abs_nonneg _) r)
      (hg'_ind.sub (hk_lint k)).norm (.of_forall fun r ↦ ?_)).trans (hk_int k)
    by_cases hr : r ∈ Ioo a R <;> simp [hr, Real.norm_eq_abs, abs_sub_comm]
  have hvol_m : volume (Ωm : Set E) ≠ ∞ :=
    ((measure_mono sdiff_subset).trans_lt measure_ball_lt_top).ne
  have hv_tend : Tendsto (fun k ↦ ∫⁻ x in (Ωm : Set E), ‖vk k ‖x‖ - v ‖x‖‖ₑ) atTop (𝓝 0) := by
    have hbd : ∀ k, ∫⁻ x in (Ωm : Set E), ‖vk k ‖x‖ - v ‖x‖‖ₑ ≤
        volume (Ωm : Set E) * ENNReal.ofReal (1 / ((k : ℝ) + 1)) := fun k ↦ by
      refine (setLIntegral_mono' Ωm.isOpen.measurableSet fun x hx ↦ ?_).trans_eq
        (by rw [setLIntegral_const, mul_comm])
      rw [Real.eNorm_eq_ofReal_abs]; refine ENNReal.ofReal_le_ofReal ?_
      have hxr : a ≤ ‖x‖ ∧ ‖x‖ ≤ R := ⟨(hmem_ax x hx).1.le, (hmem_ax x hx).2.le⟩
      have hdiff : vk k ‖x‖ - v ‖x‖ = ∫ s in a..‖x‖, (hk k s - g' s) := by
        dsimp only [vk]
        rw [show (v a + ∫ s in a..‖x‖, hk k s) - v ‖x‖ =
            (∫ s in a..‖x‖, hk k s) - (v ‖x‖ - v a) by ring,
          ← hftc a ⟨le_rfl, ha_lt.le⟩ ‖x‖ hxr,
          ← intervalIntegral.integral_sub ((hk_cont k).intervalIntegrable _ _)
            (((intervalIntegrable_iff_integrableOn_Ioo_of_le ha_lt.le).2 hg'_Ioo).mono_set
              (by rw [uIcc_of_le ha_lt.le, uIcc_of_le hxr.1]; exact Icc_subset_Icc_right hxr.2))]
      rw [hdiff, intervalIntegral.integral_of_le hxr.1]
      calc |∫ s in Ioc a ‖x‖, (hk k s - g' s)|
          ≤ ∫ s in Ioc a ‖x‖, |hk k s - g' s| := abs_integral_le_integral_abs
        _ ≤ ∫ s in Ioo a R, |hk k s - g' s| := by
            rw [← setIntegral_congr_set Ioo_ae_eq_Ioc]
            exact setIntegral_mono_set (((hk_cont k).integrableOn_Icc.mono_set
              Ioo_subset_Icc_self).sub hg'_Ioo).abs (.of_forall fun _ ↦ abs_nonneg _)
              (Eventually.of_forall (Ioo_subset_Ioo_right hxr.2))
        _ ≤ 1 / ((k : ℝ) + 1) := hk_Ioo k
    have ht : Tendsto (fun k : ℕ ↦ volume (Ωm : Set E) * ENNReal.ofReal (1 / ((k : ℝ) + 1)))
        atTop (𝓝 (volume (Ωm : Set E) * 0)) := ENNReal.Tendsto.const_mul
      (ENNReal.continuous_ofReal.tendsto 0 |>.comp tendsto_one_div_add_atTop_nhds_zero_nat
        |>.trans_eq (by rw [ENNReal.ofReal_zero])) (Or.inr hvol_m)
    rw [mul_zero] at ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ ↦ zero_le) hbd
  have hU_tend : Tendsto (fun k ↦ ∫⁻ x in (Ωm : Set E),
      ‖innerSL ℝ ((hk k ‖x‖ / ‖x‖) • x) - W x‖ₑ) atTop (𝓝 0) := by
    let C := (n : ℝ≥0∞) * volume (ball (0 : E) 1) * ENNReal.ofReal (R ^ (n - 1))
    have hC_ne : C ≠ ∞ := (ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.natCast_lt_top n)
      measure_ball_lt_top) ENNReal.ofReal_lt_top).ne
    have hbd : ∀ k, ∫⁻ x in (Ωm : Set E), ‖innerSL ℝ ((hk k ‖x‖ / ‖x‖) • x) - W x‖ₑ ≤
        C * ENNReal.ofReal (1 / ((k : ℝ) + 1)) := fun k ↦ by
      have hle_rad : ∫⁻ x in (Ωm : Set E), ‖innerSL ℝ ((hk k ‖x‖ / ‖x‖) • x) - W x‖ₑ ≤
          ∫⁻ x in ball (0 : E) R \ closedBall 0 a, ENNReal.ofReal |hk k ‖x‖ - g' ‖x‖| := by
        refine setLIntegral_mono' Ωm.isOpen.measurableSet fun x hx ↦ ?_
        rw [← ofReal_norm]; refine ENNReal.ofReal_le_ofReal ?_
        rw [show innerSL ℝ ((hk k ‖x‖ / ‖x‖) • x) - W x =
          innerSL ℝ (((hk k ‖x‖ - g' ‖x‖) / ‖x‖) • x) by
            dsimp only [W]; rw [← map_sub, sub_div, sub_smul]]
        refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun y ↦
          (abs_real_inner_le_norm _ y).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg y))
        rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (ha_pos.trans (hmem_ax x hx).1),
          div_mul_cancel₀ _ (ha_pos.trans (hmem_ax x hx).1).ne']
      refine hle_rad.trans ?_
      have hgm : Measurable (fun r ↦ ENNReal.ofReal |hk k r - g' r|) :=
        ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
          ((hk_cont k).measurable.sub hg'_meas))
      rw [setLIntegral_fun_norm_annulus hn ha_pos.le R hgm, ← setLIntegral_congr Ioo_ae_eq_Ioc]
      simp only [C, mul_assoc]
      have hcalc :
          ∫⁻ r in Ioo a R, ENNReal.ofReal (r ^ (n - 1)) * ENNReal.ofReal |hk k r - g' r| ≤
            ENNReal.ofReal (R ^ (n - 1)) * ENNReal.ofReal (1 / ((k : ℝ) + 1)) := by
        calc ∫⁻ r in Ioo a R, ENNReal.ofReal (r ^ (n - 1)) * ENNReal.ofReal |hk k r - g' r|
            ≤ ∫⁻ r in Ioo a R, ENNReal.ofReal (R ^ (n - 1)) * ENNReal.ofReal |hk k r - g' r| :=
              setLIntegral_mono' measurableSet_Ioo fun r hr ↦ mul_le_mul_of_nonneg_right
                (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (ha_pos.trans hr.1).le hr.2.le _))
                zero_le
          _ = ENNReal.ofReal (R ^ (n - 1)) * ∫⁻ r in Ioo a R, ENNReal.ofReal |hk k r - g' r| :=
              lintegral_const_mul _ hgm
          _ = ENNReal.ofReal (R ^ (n - 1)) * ENNReal.ofReal (∫ r in Ioo a R, |hk k r - g' r|) := by
              congr 1
              have hint_abs : IntegrableOn (fun r ↦ |hk k r - g' r|) (Ioo a R) volume :=
                (((hk_cont k).integrableOn_Icc.mono_set Ioo_subset_Icc_self).sub hg'_Ioo).norm
              exact (ofReal_integral_eq_lintegral_ofReal hint_abs
                (.of_forall fun _ ↦ abs_nonneg _)).symm
          _ ≤ ENNReal.ofReal (R ^ (n - 1)) * ENNReal.ofReal (1 / ((k : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (hk_Ioo k)) zero_le
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcalc zero_le) zero_le
    have ht : Tendsto (fun k : ℕ ↦ C * ENNReal.ofReal (1 / ((k : ℝ) + 1))) atTop (𝓝 (C * 0)) :=
      ENNReal.Tendsto.const_mul (ENNReal.continuous_ofReal.tendsto 0 |>.comp
        tendsto_one_div_add_atTop_nhds_zero_nat |>.trans_eq (by rw [ENNReal.ofReal_zero]))
        (Or.inr hC_ne)
    rw [mul_zero] at ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ ↦ zero_le) hbd
  exact hasWeakFDerivOn_of_tendsto_lintegral_enorm_sub
    ((hv_cont.comp continuous_norm.continuousOn fun x hx ↦
      ha_pos.trans (hmem_ax x hx).1).locallyIntegrableOn Ωm.isOpen.measurableSet)
    (fun y ↦ IntegrableOn.locallyIntegrableOn ((hW_int.integrable.norm.const_mul ‖y‖).mono'
      ((ContinuousLinearMap.apply ℝ ℝ y).continuous.comp_aestronglyMeasurable
        hW_int.aestronglyMeasurable)
      (.of_forall fun x ↦ by rw [mul_comm]; exact ContinuousLinearMap.le_opNorm (W x) y)))
    hvk_weak hv_tend hU_tend

/-- Continuous antitone radial profile `v` and radial gradient `g'` of `W1p0.schwarzSymmetrization`
on `B(0, R)` (`R = symmetrizedRadius volume Ω > 0`): `u*(x) = v(‖x‖)` and
`∇u*(x) = (g'(‖x‖) / ‖x‖) x` a.e. on `B(0, R)`, with `v` absolutely continuous on every `[a, R]`
(`0 < a < R`) and `g' ≤ 0` a.e. -/
theorem radialProfile_continuous_and_gradient_ae {n : ℕ} (hn : 0 < n)
    (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u : W1p0 volume Ω p)
    (hR_pos : 0 < symmetrizedRadius volume (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    let E := EuclideanSpace ℝ (Fin n)
    let R := symmetrizedRadius volume (Ω : Set E)
    let Ωs := symmetrizedBallOpens volume Ω
    let uStar := W1p0.schwarzSymmetrization hΩ hp1 hp_top u
    ∃ v g' : ℝ → ℝ, Measurable v ∧ Measurable g' ∧ ContinuousOn v (Ioi 0) ∧ AntitoneOn v (Ioi 0) ∧
      (∀ r, 0 ≤ v r) ∧ (∀ r, R ≤ r → v r = 0) ∧
      ⇑(W1p.value (uStar : W1p volume Ωs p)) =ᵐ[volume.restrict (ball (0 : E) R)]
        (fun x ↦ v ‖x‖) ∧
      ⇑(W1p.gradient (uStar : W1p volume Ωs p)) =ᵐ[volume.restrict (ball (0 : E) R)]
        (fun x ↦ (g' ‖x‖ / ‖x‖) • x) ∧
      IntegrableOn (fun r ↦ r ^ (n - 1) * |g' r| ^ p.toReal) (Ioi 0) volume ∧
      (∀ a : ℝ, 0 < a → a < R →
        IntegrableOn g' (Ioo a (R + 1)) volume ∧
        (∀ s ∈ Icc a R, ∀ t ∈ Icc a R, ∫ r in s..t, g' r = v t - v s) ∧
        ∀ᵐ r ∂volume.restrict (Ioo a R), HasDerivAt v (g' r) r ∧ g' r ≤ 0) := by
  intro E R Ωs uStar
  have : Nontrivial E := by have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩; infer_instance
  obtain ⟨g₀, hg₀_nn, hg₀_anti, hg₀_zero, huStar_rad⟩ :=
    W1p0.exists_radial_profile_schwarzSymmetrization hΩ hp1 hp_top u
  let uExt := W1p0.extendByZeroL (Omega' := (⊤ : Opens E)) le_top uStar
  let ω : ℝ := (n : ℝ) * (volume (ball (0 : E) 1)).toReal
  let g' : ℝ → ℝ := fun r ↦ ω⁻¹ * ∫ θ : sphere (0 : E) 1,
    ⟪W1p.gradient (uExt : W1p volume (⊤ : Opens E) p) (r • θ.1), θ.1⟫_ℝ ∂volume.toSphere
  have hw : HasWeakLineDerivOn volume ⟨Ioi 0, isOpen_Ioi⟩ g₀ g' 1 :=
    radialProfile_hasWeakLineDerivOn hn hp1 hp_top hΩ u hg₀_nn hg₀_anti hg₀_zero huStar_rad
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hGint : Integrable (fun x : E ↦
      ‖W1p.gradient (uExt : W1p volume (⊤ : Opens E) p) x‖ ^ p.toReal) volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      (Lp.memLp (W1p.gradient (uExt : W1p volume (⊤ : Opens E) p))).integrable_norm_rpow hp0 hp_top
  obtain ⟨hg'_meas, hg'_pow_int, hg'_int, _⟩ := radialAvg_measurable_and_integrableOn hn hp1 hp_top
    (Lp.stronglyMeasurable _).measurable hGint R
  obtain ⟨c, hc⟩ := (hw.mono (Ω' := ⟨Ioo 0 (R + 1), isOpen_Ioo⟩)
    fun _ hx ↦ hx.1).exists_ae_eq_add_intervalIntegral (t₀ := R / 2) ⟨by positivity, by linarith⟩
  let w : ℝ → ℝ := fun r ↦ c + ∫ s in (R / 2)..r, g' s
  have hw_cont : ∀ a : ℝ, 0 < a → a < R / 2 → ContinuousOn w (Icc a (R + 1)) := fun a ha haR ↦ by
    refine continuousOn_const.add ?_
    simpa only [uIcc_of_le (by linarith : a ≤ R + 1)] using
      intervalIntegral.continuousOn_primitive_interval'
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith : a ≤ R + 1)).2
          (hg'_int a ha).2)
        (by rw [uIcc_of_le (by linarith : a ≤ R + 1)]; exact ⟨haR.le, by linarith⟩)
  have hw_zero_Ioo : EqOn w (fun _ ↦ 0) (Ioo R (R + 1)) := by
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ isOpen_Ioo
      ((hw_cont (R / 4) (by positivity) (by linarith)).mono
        (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left (by linarith)))) continuousOn_const
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_left hR_pos.le) hc,
      ae_restrict_mem measurableSet_Ioo] with r hr hrI
    dsimp only [w]; rw [← hr, hg₀_zero r hrI.1.le]
  have hw_R : w R = 0 :=
    (hw_zero_Ioo.of_subset_closure ((hw_cont (R / 4) (by positivity) (by linarith)).mono
      (Icc_subset_Icc_left (by linarith))) continuousOn_const Ioo_subset_Icc_self
      (closure_Ioo (by linarith : R ≠ R + 1)).ge) ⟨le_rfl, by linarith⟩
  let v : ℝ → ℝ := fun r ↦ if 0 < r ∧ r < R then w r else 0
  have hv_zero : ∀ r, R ≤ r → v r = 0 := fun r hr ↦ ite_eq_right fun h ↦ absurd h.2 hr.not_gt
  have hv_cont : ContinuousOn v (Ioi 0) := by
    intro r (hr : 0 < r)
    let a := min (r / 2) (R / 4)
    have ha_pos : 0 < a := lt_min (by positivity) (by positivity)
    have hw_c := hw_cont a ha_pos ((min_le_right _ _).trans_lt (by linarith))
    have ha_r : a < r := (min_le_left _ _).trans_lt (by linarith)
    rcases lt_trichotomy r R with hrR | rfl | hRr
    · exact ((hw_c.continuousAt (Icc_mem_nhds ha_r (hrR.trans (by linarith)))).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨ha_r, hrR⟩)
          fun s hs ↦ ite_eq_left ⟨ha_pos.trans hs.1, hs.2⟩)).continuousWithinAt
    · have hw_at : ContinuousAt w R :=
        hw_c.continuousAt (Icc_mem_nhds (by linarith [min_le_right (R / 2) (R / 4)]) (by linarith))
      have hvR : v R = 0 := hv_zero R le_rfl
      have hL : ContinuousWithinAt v (Iic R) R := by
        rw [ContinuousWithinAt, hvR, ← hw_R]
        refine hw_at.continuousWithinAt.congr' ?_
        filter_upwards [inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds hR_pos)) self_mem_nhdsWithin]
          with s ⟨hs0, hsR⟩
        rcases eq_or_lt_of_le hsR with rfl | hlt
        · rw [hvR, hw_R]
        · exact (ite_eq_left ⟨hs0, hlt⟩).symm
      have hR : ContinuousWithinAt v (Ici R) R := by
        rw [ContinuousWithinAt, hvR]
        exact tendsto_const_nhds.congr'
          (eventually_nhdsWithin_of_forall fun s hs ↦ (hv_zero s hs).symm)
      refine ContinuousAt.continuousWithinAt ?_
      rw [ContinuousAt, ← nhdsWithin_univ, ← Iic_union_Ici (a := R), nhdsWithin_union]
      exact tendsto_sup.2 ⟨hL, hR⟩
    · exact (continuousAt_const.congr_of_eventuallyEq (Filter.eventually_of_mem
        (Ioi_mem_nhds hRr) fun s hs ↦ hv_zero s (le_of_lt hs))).continuousWithinAt
  have hv_ae_g0 : v =ᵐ[volume.restrict (Ioi 0)] g₀ := by
    have hU : Ioi (0 : ℝ) = Ioo 0 R ∪ Ici R := by
      ext s; simp only [mem_Ioi, mem_union, mem_Ioo, mem_Ici]
      exact ⟨fun h ↦ (lt_or_ge s R).imp (fun hlt ↦ ⟨h, hlt⟩) id,
        fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h1 ↦ hR_pos.trans_le h1)⟩
    rw [hU]; change ∀ᵐ r ∂volume.restrict (Ioo 0 R ∪ Ici R), v r = g₀ r
    rw [ae_restrict_union_iff]
    refine ⟨?_, (ae_restrict_mem measurableSet_Ici).mono
      fun r hr ↦ by rw [hv_zero r hr, hg₀_zero r hr]⟩
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right (by linarith)) hc,
      ae_restrict_mem measurableSet_Ioo] with r hr hrI
    rw [hr]; exact ite_eq_left hrI
  have hv_nn : ∀ r, 0 ≤ v r := fun r ↦ by
    by_cases hr : 0 < r ∧ r < R
    · by_contra hlt; rw [not_le] at hlt
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.1
        (hv_cont.continuousAt (isOpen_Ioi.mem_nhds hr.1)) (-v r / 2) (by linarith)
      have hab' : max (r / 2) (r - δ) < min ((r + R) / 2) (r + δ) := lt_min
        (max_lt (by linarith [hr.1, hr.2]) (by linarith [hr.1, hr.2]))
        (max_lt (by linarith [hr.1, hδ_pos]) (by linarith [hδ_pos]))
      obtain ⟨s, hsI, hsg⟩ := exists_mem_Ioo_ae_eq hab'
        (fun s hs ↦ (lt_max_of_lt_left (half_pos hr.1)).trans hs.1) hv_ae_g0
      have hvs := hδ (x := s) (by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [hsI.1, le_max_right (r / 2) (r - δ)],
          by linarith [hsI.2, min_le_right ((r + R) / 2) (r + δ)]⟩)
      rw [Real.dist_eq] at hvs; linarith [(abs_lt.1 hvs).2, hsg ▸ hg₀_nn s]
    · dsimp only [v]; rw [ite_eq_right hr]
  have hv_anti : AntitoneOn v (Ioi 0) :=
    antitoneOn_of_continuousOn_ae_eq hv_cont hv_nn hv_zero hg₀_anti hv_ae_g0
  have huStar_v : ⇑(W1p.value (uStar : W1p volume Ωs p)) =ᵐ[volume.restrict (ball (0 : E) R)]
      (fun x ↦ v ‖x‖) :=
    (symmetrizedBall_eq_ball_symmetrizedRadius volume hΩ.measure_lt_top.ne ▸ huStar_rad).trans
      ((ae_ball_of_ae_Ioo hn R
        (ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self hv_ae_g0.symm)).mono
        fun _ hx ↦ hx.2)
  have hg'_prop : ∀ a : ℝ, 0 < a → a < R →
      IntegrableOn g' (Ioo a (R + 1)) volume ∧
      (∀ s ∈ Icc a R, ∀ t ∈ Icc a R, ∫ r in s..t, g' r = v t - v s) ∧
      ∀ᵐ r ∂volume.restrict (Ioo a R), HasDerivAt v (g' r) r ∧ g' r ≤ 0 := fun a ha haR ↦ by
    have hg'_I := (hg'_int a ha).2
    have hg'_I0 : IntegrableOn g' (Ioo a R) volume :=
      hg'_I.mono_set (Ioo_subset_Ioo_right (by linarith))
    have hftc : ∀ s ∈ Icc a R, ∀ t ∈ Icc a R, ∫ r in s..t, g' r = v t - v s := fun s hs t ht ↦
      (hw.mono (Ω' := ⟨Ioo a R, isOpen_Ioo⟩)
        fun _ (hr : _ ∈ Ioo a R) ↦ ha.trans hr.1).integral_eq_sub hg'_I0
        (hv_cont.mono fun r hr ↦ ha.trans_le hr.1)
        ((ae_restrict_of_ae_restrict_of_subset (fun _ (hr : _ ∈ Ioo a R) ↦ ha.trans hr.1)
          hv_ae_g0).mono fun _ h ↦ h.symm) hs ht
    refine ⟨hg'_I, hftc, ?_⟩
    rw [ae_restrict_iff' measurableSet_Ioo]
    have hInt : IntervalIntegrable g' volume a R :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le haR.le).2 hg'_I0
    filter_upwards [hInt.ae_hasDerivAt_integral] with r hr hrI
    have hev : (fun t ↦ v a + ∫ s in a..t, g' s) =ᶠ[𝓝 r] v :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hrI) fun t ht ↦ by
        dsimp only; rw [hftc a ⟨le_rfl, haR.le⟩ t (Ioo_subset_Icc_self ht)]; ring
    have hd : HasDerivAt v (g' r) r := ((hr (Icc_subset_uIcc (Ioo_subset_Icc_self hrI)) a
      (Icc_subset_uIcc ⟨le_rfl, haR.le⟩)).const_add (v a)).congr_of_eventuallyEq hev.symm
    have hnonpos : g' r ≤ 0 := le_of_tendsto (hd.tendsto_slope.mono_left (nhdsGT_le_nhdsNE r))
      (eventually_nhdsWithin_of_forall fun y (hy : r < y) ↦ by
        rw [slope_def_field]
        exact div_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.2 (hv_anti (ha.trans hrI.1) (ha.trans (hrI.1.trans hy)) hy.le))
          (sub_nonneg.2 hy.le))
    exact ⟨hd, hnonpos⟩
  have hgrad_ae : ⇑(W1p.gradient (uStar : W1p volume Ωs p)) =ᵐ[volume.restrict (ball (0 : E) R)]
      fun x ↦ (g' ‖x‖ / ‖x‖) • x := by
    have hm_eq : (Ωs : Set E) = ball 0 R := by
      rw [coe_symmetrizedBallOpens,
        symmetrizedBall_eq_ball_symmetrizedRadius volume hΩ.measure_lt_top.ne]
    let Am : ℕ → Set E := fun m ↦ ball 0 R \ closedBall 0 (R / ((m : ℝ) + 2))
    have hAm_ae : ∀ m : ℕ, ⇑(W1p.gradient (uStar : W1p volume Ωs p)) =ᵐ[volume.restrict (Am m)]
        fun x ↦ (g' ‖x‖ / ‖x‖) • x := fun m ↦ by
      let a := R / ((m : ℝ) + 2)
      have ha_pos : 0 < a := div_pos hR_pos (by positivity)
      have ha_lt : a < R := div_lt_self hR_pos (by linarith)
      obtain ⟨hg'_I, hftc, _⟩ := hg'_prop a ha_pos ha_lt
      let Ωm : Opens E := ⟨Am m, isOpen_ball.sdiff isClosed_closedBall⟩
      have hv_weak := hasWeakFDerivOn_radial_annulus hn ha_pos ha_lt hv_cont hg'_meas
        (hg'_I.mono_set (Ioo_subset_Ioo_right (by linarith))) hftc
      have hu_weak : HasWeakFDerivOn volume Ωm (fun x : E ↦ v ‖x‖)
          (fun x ↦ innerSL ℝ (W1p.gradient (uStar : W1p volume Ωs p) x)) :=
        ((W1p.hasWeakFDerivOn (uStar : W1p volume Ωs p)).mono
          (by rw [hm_eq]; exact sdiff_subset : (Ωm : Set E) ⊆ (Ωs : Set E))).congr_ae
          (ae_restrict_of_ae_restrict_of_subset sdiff_subset huStar_v)
      filter_upwards [hu_weak.ae_eq hv_weak] with x hx
      have h0 : innerSL ℝ (W1p.gradient (uStar : W1p volume Ωs p) x - (g' ‖x‖ / ‖x‖) • x) = 0 := by
        rw [map_sub, hx, sub_self]
      have h00 := congrFun (congrArg DFunLike.coe h0)
        (W1p.gradient (uStar : W1p volume Ωs p) x - (g' ‖x‖ / ‖x‖) • x)
      simp only [innerSL_apply_apply, zero_apply, inner_self_eq_zero] at h00
      exact sub_eq_zero.1 h00
    have hU : (⋃ m : ℕ, Am m) = ball (0 : E) R \ {0} := by
      ext x; simp only [Am, mem_iUnion, Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff,
        not_le, mem_singleton_iff]
      refine ⟨fun ⟨m, hm1, hm2⟩ ↦ ⟨hm1, norm_ne_zero_iff.1
        ((div_pos hR_pos (by positivity)).trans hm2).ne'⟩, fun ⟨hxR, hx0⟩ ↦ ?_⟩
      obtain ⟨m, hm⟩ := exists_nat_gt (R / ‖x‖)
      refine ⟨m, hxR, ?_⟩
      rw [div_lt_iff₀ (norm_pos_iff.2 hx0)] at hm; rw [div_lt_iff₀ (by positivity)]
      nlinarith [norm_pos_iff.2 hx0]
    have hAm_union := (ae_restrict_iUnion_iff Am fun x ↦
      W1p.gradient (uStar : W1p volume Ωs p) x = (g' ‖x‖ / ‖x‖) • x).2 hAm_ae
    rw [hU] at hAm_union
    have hball_eq : ball (0 : E) R =ᵐ[volume] (ball (0 : E) R \ {0} : Set E) := ae_eq_set.2
      ⟨le_antisymm ((measure_mono fun x hx ↦ by by_contra h; exact hx.2 ⟨hx.1, h⟩).trans_eq
        (measure_singleton 0)) zero_le,
      by rw [show (ball (0 : E) R \ {0}) \ ball (0 : E) R = ∅ by
            ext x; simp only [Set.mem_sdiff, mem_empty_iff_false, iff_false, not_and, not_not]
            exact fun h ↦ h.1, measure_empty]⟩
    rwa [Measure.restrict_congr_set hball_eq]
  have hv_meas : Measurable v := by
    have hp : (Ioi (0 : ℝ)).piecewise v (fun _ ↦ 0) = v := by
      ext r; by_cases hr : 0 < r <;> simp [Set.piecewise, hr, v]
    rw [← hp]; exact hv_cont.measurable_piecewise continuousOn_const measurableSet_Ioi
  exact ⟨v, g', hv_meas, hg'_meas, hv_cont, hv_anti, hv_nn, hv_zero, huStar_v, hgrad_ae,
    hg'_pow_int, hg'_prop⟩

private lemma radial_coarea_annulus_le {n : ℕ} (hn : 0 < n)
    (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u : W1p0 volume Ω p) {R a : ℝ} (ha : 0 < a) (_haR : a < R)
    (hΩs_ball : (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))) = ball 0 R)
    {v g' F F₀ : ℝ → ℝ} (hv_meas : Measurable v) (hg'_meas : Measurable g')
    (hF₀_meas : Measurable F₀) (hv_cont : ContinuousOn v (Ioi 0)) (hv_anti : AntitoneOn v (Ioi 0))
    (hv_nn : ∀ r, 0 ≤ v r)
    (huStar_v : ⇑(W1p.value (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
      W1p volume (symmetrizedBallOpens volume Ω) p)) =ᵐ[volume.restrict (ball 0 R)]
        fun x ↦ v ‖x‖)
    (hg'_pow_int : IntegrableOn (fun r ↦ r ^ (n - 1) * |g' r| ^ p.toReal) (Ioi 0) volume)
    (hg'_Ioo : IntegrableOn g' (Ioo a R) volume)
    (hftc : ∀ s ∈ Icc a R, ∀ t ∈ Icc a R, ∫ r in s..t, g' r = v t - v s)
    (hderiv_ae : ∀ᵐ r ∂volume.restrict (Ioo a R), HasDerivAt v (g' r) r ∧ g' r ≤ 0)
    (hF_def : ∀ t, F t = (perimeter volume ⊤
      {x ∈ (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))) |
        t < W1p.value (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
          W1p volume (symmetrizedBallOpens volume Ω) p) x}).toReal ^ p.toReal /
      (-deriv (distributionFun (volume.restrict (symmetrizedBallOpens volume Ω :
        Set (EuclideanSpace ℝ (Fin n))))
        (W1p.value (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
          W1p volume (symmetrizedBallOpens volume Ω) p))) t) ^ (p.toReal - 1))
    (hF_nn : ∀ t, 0 ≤ F t) (hF_int_nn : 0 ≤ ∫ t in Ioi 0, F t)
    (hF₀_lint : ENNReal.ofReal (∫ t in Ioi 0, F t) = ∫⁻ t in Ioi 0, ENNReal.ofReal (F₀ t))
    {M_bad : Set ℝ} (hM_meas : MeasurableSet M_bad) (hM_zero : volume M_bad = 0)
    (hM_good : ∀ t ∈ Ioi (0 : ℝ), t ∉ M_bad →
      HasDerivAt (distributionFun (volume.restrict (symmetrizedBallOpens volume Ω :
        Set (EuclideanSpace ℝ (Fin n))))
        (W1p.value (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
          W1p volume (symmetrizedBallOpens volume Ω) p)))
        (deriv (distributionFun (volume.restrict (symmetrizedBallOpens volume Ω :
          Set (EuclideanSpace ℝ (Fin n))))
          (W1p.value (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
            W1p volume (symmetrizedBallOpens volume Ω) p))) t) t ∧ F t = F₀ t) :
    ((n : ℝ) * (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal) *
        ∫ r in Ioo a R, r ^ (n - 1) * |g' r| ^ p.toReal ≤
      ∫ t in Ioi 0, F t := by
  let E := EuclideanSpace ℝ (Fin n)
  let Ωs := symmetrizedBallOpens volume Ω
  let uStar := W1p0.schwarzSymmetrization hΩ hp1 hp_top u
  let μs := distributionFun (volume.restrict (Ωs : Set E)) (W1p.value (uStar : W1p volume Ωs p))
  let ω : ℝ := (n : ℝ) * (volume (ball (0 : E) 1)).toReal
  have : Nontrivial E := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    infer_instance
  have hω_pos : 0 < ω := mul_pos (Nat.cast_pos.2 hn)
    (ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne)
  have hpr0 : 0 < p.toReal :=
    zero_lt_one.trans (by rw [← ENNReal.toReal_one]; exact ENNReal.toReal_strict_mono hp_top hp1)
  have hnn : 0 ≤ᵐ[volume.restrict (Ωs : Set E)] W1p.value (uStar : W1p volume Ωs p) := by
    have h := W1p0.schwarzSymmetrization_nonneg_ae hΩ hp1 hp_top u
    rwa [← coe_symmetrizedBallOpens volume Ω] at h
  have hmem_Ωs : ∀ x : E, x ∈ (Ωs : Set E) ↔ x ∈ ball (0 : E) R := fun x ↦ by rw [hΩs_ball]
  let ρ : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal (max (-g' r) 0)
  have hρ_meas : Measurable ρ := ENNReal.measurable_ofReal.comp (hg'_meas.neg.max measurable_const)
  let μ₀ : Measure ℝ := (volume.restrict (Ioo a R)).withDensity ρ
  have hμ₀_fin : IsFiniteMeasure μ₀ := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    refine lt_of_le_of_lt ?_ hg'_Ioo.2
    refine setLIntegral_mono' measurableSet_Ioo fun r _ ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (max_le (neg_le_abs _) (abs_nonneg _))
  let σ : Measure ℝ := μ₀.map v
  have hσ_le : σ ≤ volume := by
    refine measure_le_volume_of_Ioc_le fun α β hαβ ↦ ?_
    rw [Measure.map_apply hv_meas measurableSet_Ioc]
    let S : Set ℝ := Ioo a R ∩ v ⁻¹' Ioc α β
    have hμ₀_S : μ₀ (v ⁻¹' Ioc α β) = ∫⁻ r in S, ρ r := by
      rw [withDensity_apply _ (hv_meas measurableSet_Ioc),
        Measure.restrict_restrict (hv_meas measurableSet_Ioc), inter_comm]
    rw [hμ₀_S]
    rcases S.eq_empty_or_nonempty with hS_empty | hS_ne
    · simp [hS_empty]
    have hS_sub : S ⊆ Icc a R := inter_subset_left.trans Ioo_subset_Icc_self
    let c := sInf S
    let d := sSup S
    have hc_mem : c ∈ Icc a R := ⟨le_csInf hS_ne fun r hr ↦ (hS_sub hr).1,
      (csInf_le ⟨a, fun _ hr ↦ (hS_sub hr).1⟩ hS_ne.some_mem).trans (hS_sub hS_ne.some_mem).2⟩
    have hd_mem : d ∈ Icc a R := ⟨(hS_sub hS_ne.some_mem).1.trans
      (le_csSup ⟨R, fun _ hr ↦ (hS_sub hr).2⟩ hS_ne.some_mem),
      csSup_le hS_ne fun r hr ↦ (hS_sub hr).2⟩
    have hcd : c ≤ d := (csInf_le ⟨a, fun _ hr ↦ (hS_sub hr).1⟩ hS_ne.some_mem).trans
      (le_csSup ⟨R, fun _ hr ↦ (hS_sub hr).2⟩ hS_ne.some_mem)
    have hS_Icc : S ⊆ Icc c d := fun r hr ↦
      ⟨csInf_le ⟨a, fun _ h ↦ (hS_sub h).1⟩ hr, le_csSup ⟨R, fun _ h ↦ (hS_sub h).2⟩ hr⟩
    have hvc_le : v c ≤ β := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.1
        (hv_cont c (ha.trans_le hc_mem.1)) ε hε
      obtain ⟨r, hrS, hrc⟩ := Real.lt_sInf_add_pos hS_ne hδ_pos
      have hcr : c ≤ r := csInf_le ⟨a, fun _ h ↦ (hS_sub h).1⟩ hrS
      have hdist : dist r c < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hcr)]; linarith
      have hvr := hδ (ha.trans hrS.1.1) hdist
      rw [Real.dist_eq] at hvr
      linarith [(abs_lt.1 hvr).1, hrS.2.2]
    have hα_le_vd : α ≤ v d := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.1
        (hv_cont d (ha.trans_le hd_mem.1)) ε hε
      obtain ⟨r, hrS, hdr⟩ := exists_lt_of_lt_csSup hS_ne (sub_lt_self d hδ_pos)
      have hrd : r ≤ d := le_csSup ⟨R, fun _ h ↦ (hS_sub h).2⟩ hrS
      have hdist : dist r d < δ := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hrd)]; linarith
      have hvd := hδ (ha.trans hrS.1.1) hdist
      rw [Real.dist_eq] at hvd
      linarith [(abs_lt.1 hvd).2, hrS.2.1]
    have hg'_Ioc : IntegrableOn g' (Ioc c d) volume :=
      (hg'_Ioo.mono_set (Ioo_subset_Ioo hc_mem.1 hd_mem.2)).congr_set_ae Ioo_ae_eq_Ioc.symm
    have hg'_max_int : IntegrableOn (fun r ↦ max (-g' r) 0) (Ioc c d) volume :=
      hg'_Ioc.norm.mono' (hg'_meas.neg.max measurable_const).aestronglyMeasurable
        (.of_forall fun r ↦ by
          rw [Real.norm_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
          exact max_le (neg_le_abs _) (abs_nonneg _))
    have hint_cd : ∫ r in Ioc c d, max (-g' r) 0 ≤ β - α := by
      have hneg_ae : (fun r ↦ max (-g' r) 0) =ᵐ[volume.restrict (Ioc c d)] (fun r ↦ -g' r) := by
        rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
        filter_upwards [ae_restrict_of_ae_restrict_of_subset
          (Ioo_subset_Ioo hc_mem.1 hd_mem.2) hderiv_ae] with r hr
        exact max_eq_left (neg_nonneg.2 hr.2)
      rw [integral_congr_ae hneg_ae, ← intervalIntegral.integral_of_le hcd,
        intervalIntegral.integral_neg, hftc c hc_mem d hd_mem, neg_sub]
      linarith
    calc ∫⁻ r in S, ρ r
        ≤ ∫⁻ r in Icc c d, ρ r := lintegral_mono_set hS_Icc
      _ = ∫⁻ r in Ioc c d, ρ r := setLIntegral_congr Ioc_ae_eq_Icc.symm
      _ = ENNReal.ofReal (∫ r in Ioc c d, max (-g' r) 0) :=
          (ofReal_integral_eq_lintegral_ofReal hg'_max_int
            (.of_forall fun _ ↦ le_max_right _ _)).symm
      _ ≤ ENNReal.ofReal (β - α) := ENNReal.ofReal_le_ofReal hint_cd
      _ = volume (Ioc α β) := Real.volume_Ioc.symm
  have hM_null : μ₀ (v ⁻¹' M_bad) = 0 := by
    have h : σ M_bad ≤ volume M_bad := hσ_le M_bad
    rw [hM_zero, nonpos_iff_eq_zero] at h
    rwa [Measure.map_apply hv_meas hM_meas] at h
  have hbad_ae : ∀ᵐ r ∂volume.restrict (Ioo a R), max (-g' r) 0 = 0 ∨ v r ∉ M_bad := by
    have h0 : μ₀ (v ⁻¹' M_bad) = 0 := hM_null
    rw [withDensity_apply _ (hv_meas hM_meas),
      setLIntegral_eq_zero_iff' (hv_meas hM_meas) hρ_meas.aemeasurable] at h0
    filter_upwards [h0] with r hr
    by_cases hm : v r ∈ M_bad
    · left
      have hρ0 := hr hm
      rw [ENNReal.ofReal_eq_zero] at hρ0
      exact le_antisymm hρ0 (le_max_right _ _)
    · exact Or.inr hm
  have hpt_ae : ∀ᵐ r ∂volume.restrict (Ioo a R),
      ENNReal.ofReal (ω * r ^ (n - 1) * |g' r| ^ p.toReal) =
        (Ioi (0 : ℝ)).indicator (fun t ↦ ENNReal.ofReal (F₀ t)) (v r) * ρ r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hderiv_ae, hbad_ae]
      with r hr ⟨hdv, hg_np⟩ hbad
    rcases eq_or_lt_of_le hg_np with hg0 | hg_neg
    · simp [hg0, Real.zero_rpow hpr0.ne', ρ]
    have hpos_max : max (-g' r) 0 = -g' r := max_eq_left (neg_nonneg.2 hg_neg.le)
    have hv_not_bad : v r ∉ M_bad := hbad.resolve_left (by rw [hpos_max]; linarith)
    have hvr_pos : 0 < v r := by
      by_contra hle; rw [not_lt] at hle
      have hv0 : v r = 0 := le_antisymm hle (hv_nn r)
      have hslope : ∀ᶠ y in 𝓝[>] r, slope v r y = 0 := by
        filter_upwards [Ioo_mem_nhdsGT hr.2] with y hy
        have hvy0 : v y = 0 := le_antisymm
          ((hv_anti (ha.trans hr.1) (ha.trans (hr.1.trans hy.1)) hy.1.le).trans_eq hv0) (hv_nn y)
        rw [slope_def_field, hvy0, hv0, sub_self, zero_div]
      have hg0 : g' r = 0 := tendsto_nhds_unique (hdv.tendsto_slope.mono_left (nhdsGT_le_nhdsNE r))
        (tendsto_const_nhds.congr' (hslope.mono fun _ h ↦ h.symm))
      linarith
    obtain ⟨hdμ, hFF₀⟩ := hM_good (v r) hvr_pos hv_not_bad
    have hv_lt : ∀ y ∈ Ioo 0 r, v r < v y := fun y hy ↦ by
      refine lt_of_le_of_ne (hv_anti hy.1 (ha.trans hr.1) hy.2.le) fun heq ↦ ?_
      have hslope : ∀ᶠ z in 𝓝[<] r, slope v r z = 0 := by
        filter_upwards [Ioo_mem_nhdsLT hy.2] with z hz
        have hvz : v z = v r := le_antisymm
          ((hv_anti hy.1 (hy.1.trans hz.1) hz.1.le).trans_eq heq.symm)
          (hv_anti (hy.1.trans hz.1) (ha.trans hr.1) hz.2.le)
        rw [slope_def_field, hvz, sub_self, zero_div]
      have hg0 : g' r = 0 := tendsto_nhds_unique (hdv.tendsto_slope.mono_left (nhdsLT_le_nhdsNE r))
        (tendsto_const_nhds.congr' (hslope.mono fun _ h ↦ h.symm))
      linarith
    have hset_vr : {x ∈ (Ωs : Set E) | v r < W1p.value (uStar : W1p volume Ωs p) x} =ᵐ[volume]
        ball (0 : E) r := by
      have hae0 : ∀ᵐ x ∂volume, x ≠ (0 : E) := compl_mem_ae_iff.2 (measure_singleton 0)
      have huv := (ae_restrict_iff' measurableSet_ball).1 huStar_v
      refine ae_eq_set.2 ⟨?_, ?_⟩ <;> rw [measure_eq_zero_iff_ae_notMem] <;>
        filter_upwards [hae0, huv] with x hx0 hxv hm
      · rw [Set.mem_sdiff, mem_ofPred_eq] at hm
        rw [hxv ((hmem_Ωs x).1 hm.1.1)] at hm
        refine hm.2 (mem_ball_zero_iff.2 (lt_of_not_ge fun hle ↦ ?_))
        exact hm.1.2.not_ge (hv_anti (ha.trans hr.1) (norm_pos_iff.2 hx0) hle)
      · rw [Set.mem_sdiff, mem_ofPred_eq] at hm
        have hm1 := mem_ball_zero_iff.1 hm.1
        have hxR : x ∈ ball (0 : E) R := mem_ball_zero_iff.2 (hm1.trans hr.2)
        refine hm.2 ⟨(hmem_Ωs x).2 hxR, ?_⟩
        rw [hxv hxR]
        exact hv_lt ‖x‖ ⟨norm_pos_iff.2 hx0, hm1⟩
    have hP_vr : (perimeter volume ⊤ {x ∈ (Ωs : Set E) |
        v r < W1p.value (uStar : W1p volume Ωs p) x}).toReal = ω * r ^ (n - 1) := by
      rw [perimeter_congr_ae (ae_restrict_of_ae hset_vr), perimeter_ball (ha.trans hr.1),
        finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
        ENNReal.toReal_ofReal (pow_nonneg (ha.trans hr.1).le _), mul_assoc, mul_comm (r ^ _),
        ← mul_assoc]
    have hμ_vr : μs (v r) = volume.real (ball (0 : E) r) := by
      dsimp only [μs]
      rw [distributionFun_restrict_eq_of_nonneg hnn (v r), measureReal_congr hset_vr]
    have hvol_deriv : HasDerivAt (fun s : ℝ ↦ volume.real (ball (0 : E) s))
        (ω * r ^ (n - 1)) r := by
      have hhd : HasDerivAt (fun s : ℝ ↦ s ^ n * (volume (ball (0 : E) 1)).toReal)
          ((n : ℝ) * r ^ (n - 1) * (volume (ball (0 : E) 1)).toReal) r :=
        (hasDerivAt_pow n r).mul_const _
      have hcongr : (fun s : ℝ ↦ s ^ n * (volume (ball (0 : E) 1)).toReal) =ᶠ[𝓝 r]
          fun s : ℝ ↦ volume.real (ball (0 : E) s) := by
        filter_upwards [Ioi_mem_nhds (ha.trans hr.1)] with s (hs : 0 < s)
        rw [Measure.real_def, Measure.addHaar_ball_of_pos volume 0 hs, finrank_euclideanSpace_fin,
          ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hs.le _)]
      refine (hhd.congr_of_eventuallyEq hcongr.symm).congr_deriv ?_
      dsimp only [ω]; ring
    have hμ_le_vol : ∀ z ∈ Ioo r R, μs (v z) ≤ volume.real (ball (0 : E) z) := fun z hz ↦ by
      dsimp only [μs]
      rw [distributionFun_restrict_eq_of_nonneg hnn (v z)]
      have hsub_ae : {x ∈ (Ωs : Set E) | v z < W1p.value (uStar : W1p volume Ωs p) x} ≤ᵐ[volume]
          ball (0 : E) z := by
        have hae0 : ∀ᵐ x ∂volume, x ≠ (0 : E) := compl_mem_ae_iff.2 (measure_singleton 0)
        have huv := (ae_restrict_iff' measurableSet_ball).1 huStar_v
        filter_upwards [hae0, huv] with x hx0 hxv hxmem
        have hxR : x ∈ ball (0 : E) R := (hmem_Ωs x).1 hxmem.1
        rw [hxv hxR] at hxmem
        exact mem_ball_zero_iff.2 (lt_of_not_ge fun hle ↦
          hxmem.2.not_ge (hv_anti (ha.trans (hr.1.trans hz.1)) (norm_pos_iff.2 hx0) hle))
      rw [measureReal_def, measureReal_def]
      exact ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono_ae hsub_ae)
    have hderiv_le : deriv μs (v r) * g' r ≤ ω * r ^ (n - 1) := by
      have hcomp : HasDerivAt (fun z ↦ μs (v z)) (deriv μs (v r) * g' r) r := hdμ.comp r hdv
      have hslope_le : ∀ᶠ z in 𝓝[>] r,
          slope (fun z ↦ μs (v z)) r z ≤ slope (fun s ↦ volume.real (ball (0 : E) s)) r z := by
        filter_upwards [Ioo_mem_nhdsGT hr.2] with z hz
        rw [slope_def_field, slope_def_field]
        exact div_le_div_of_nonneg_right (sub_le_sub (hμ_le_vol z hz) hμ_vr.ge)
          (sub_nonneg.2 hz.1.le)
      exact le_of_tendsto_of_tendsto
        (hcomp.tendsto_slope.mono_left (nhdsGT_le_nhdsNE r))
        (hvol_deriv.tendsto_slope.mono_left (nhdsGT_le_nhdsNE r))
        hslope_le
    have hderiv_ge : ω * r ^ (n - 1) ≤ deriv μs (v r) * g' r := by
      let t : ℝ → ℝ := fun z ↦ v z - (z - r) ^ 2
      have hdt : HasDerivAt t (g' r) r := by
        have hsq : HasDerivAt (fun z : ℝ ↦ (z - r) ^ 2) ((2 : ℝ) * (r - r) ^ 1 * 1) r :=
          ((hasDerivAt_id r).sub_const r).pow 2
        rw [sub_self, pow_one, mul_zero, mul_one] at hsq
        simpa only [t, sub_zero] using hdv.fun_sub hsq
      have hcomp : HasDerivAt (fun z ↦ μs (t z)) (deriv μs (v r) * g' r) r := by
        have hμd : HasDerivAt μs (deriv μs (v r)) (t r) := by simpa only [t, sub_self, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] using hdμ
        exact hμd.comp r hdt
      have hslope_ge : ∀ᶠ z in 𝓝[>] r,
          slope (fun s ↦ volume.real (ball (0 : E) s)) r z ≤ slope (fun z ↦ μs (t z)) r z := by
        have ht_pos : ∀ᶠ z in 𝓝 r, 0 < t z := by
          refine hdt.continuousAt.eventually (Ioi_mem_nhds ?_)
          simpa only [t, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
            sub_zero] using hvr_pos
        filter_upwards [Ioo_mem_nhdsGT hr.2, ht_pos.filter_mono nhdsWithin_le_nhds]
          with z hz htz
        have hsub_ae : ball (0 : E) z ≤ᵐ[volume]
            {x ∈ (Ωs : Set E) | t z < W1p.value (uStar : W1p volume Ωs p) x} := by
          have hae0 : ∀ᵐ x ∂volume, x ≠ (0 : E) := compl_mem_ae_iff.2 (measure_singleton 0)
          have huv := (ae_restrict_iff' measurableSet_ball).1 huStar_v
          filter_upwards [hae0, huv] with x hx0 hxv hxz
          have hxR : x ∈ ball (0 : E) R :=
            mem_ball_zero_iff.2 ((mem_ball_zero_iff.1 hxz).trans hz.2)
          refine ⟨(hmem_Ωs x).2 hxR, ?_⟩
          rw [hxv hxR]
          have hle : v z ≤ v ‖x‖ :=
            hv_anti (norm_pos_iff.2 hx0) (ha.trans (hr.1.trans hz.1)) (mem_ball_zero_iff.1 hxz).le
          have hsq : 0 < (z - r) ^ 2 := sq_pos_of_pos (sub_pos.2 hz.1)
          dsimp only [t]; linarith
        have hvol_le : volume.real (ball (0 : E) z) ≤ μs (t z) := by
          dsimp only [μs]
          rw [distributionFun_restrict_eq_of_nonneg hnn (t z), measureReal_def, measureReal_def]
          have hΩs_bdd : IsBounded (Ωs : Set E) := isBounded_symmetrizedBallOpens volume hΩ
          have hset_fin : volume {x ∈ (Ωs : Set E) |
              t z < W1p.value (uStar : W1p volume Ωs p) x} ≠ ∞ :=
            ((measure_mono (sep_subset _ _)).trans_lt hΩs_bdd.measure_lt_top).ne
          exact ENNReal.toReal_mono hset_fin (measure_mono_ae hsub_ae)
        rw [slope_def_field, slope_def_field]
        simpa [t] using div_le_div_of_nonneg_right (sub_le_sub hvol_le hμ_vr.le)
          (sub_nonneg.2 hz.1.le)
      exact le_of_tendsto_of_tendsto
        (hvol_deriv.tendsto_slope.mono_left (nhdsGT_le_nhdsNE r))
        (hcomp.tendsto_slope.mono_left (nhdsGT_le_nhdsNE r))
        hslope_ge
    have hderiv_eq : -deriv μs (v r) * (-g' r) = ω * r ^ (n - 1) := by
      linarith [le_antisymm hderiv_le hderiv_ge]
    have hng_pos : 0 < -g' r := neg_pos.2 hg_neg
    have hr_pow_pos : 0 < ω * r ^ (n - 1) := mul_pos hω_pos (pow_pos (ha.trans hr.1) _)
    have hdμ_neg : -deriv μs (v r) = ω * r ^ (n - 1) / (-g' r) :=
      eq_div_of_mul_eq hng_pos.ne' hderiv_eq
    have hF_vr : F (v r) * (-g' r) = ω * r ^ (n - 1) * |g' r| ^ p.toReal := by
      have hdiv : (ω * r ^ (n - 1)) ^ p.toReal / (ω * r ^ (n - 1)) ^ (p.toReal - 1) =
          ω * r ^ (n - 1) := by
        rw [← Real.rpow_sub hr_pow_pos, sub_sub_cancel, Real.rpow_one]
      have hmul : (-g' r) ^ (p.toReal - 1) * (-g' r) = (-g' r) ^ p.toReal := by
        rw [← Real.rpow_add_one hng_pos.ne', sub_add_cancel]
      rw [hF_def (v r), hP_vr, hdμ_neg, Real.div_rpow hr_pow_pos.le hng_pos.le,
        div_div_eq_mul_div, div_mul_eq_mul_div,
        show (ω * r ^ (n - 1)) ^ p.toReal * (-g' r) ^ (p.toReal - 1) * (-g' r) /
            (ω * r ^ (n - 1)) ^ (p.toReal - 1) =
          ((ω * r ^ (n - 1)) ^ p.toReal / (ω * r ^ (n - 1)) ^ (p.toReal - 1)) *
            ((-g' r) ^ (p.toReal - 1) * (-g' r)) by ring,
        hdiv, hmul, abs_of_neg hg_neg]
    rw [indicator_of_mem hvr_pos, ← hFF₀]
    dsimp only [ρ]
    rw [hpos_max, ← ENNReal.ofReal_mul (hF_nn (v r)), hF_vr, abs_of_neg hg_neg]
  have hL_eq : ENNReal.ofReal (ω * ∫ r in Ioo a R, r ^ (n - 1) * |g' r| ^ p.toReal) ≤
      ENNReal.ofReal (∫ t in Ioi 0, F t) := by
    have hint_aR : IntegrableOn (fun r ↦ ω * r ^ (n - 1) * |g' r| ^ p.toReal) (Ioo a R) volume :=
      ((hg'_pow_int.mono_set (Ioo_subset_Ioi_self.trans (Ioi_subset_Ioi ha.le))).const_mul
        ω).congr (.of_forall fun r ↦ by dsimp only; ring)
    have h1 : ENNReal.ofReal (ω * ∫ r in Ioo a R, r ^ (n - 1) * |g' r| ^ p.toReal) =
        ∫⁻ r in Ioo a R, ENNReal.ofReal (ω * r ^ (n - 1) * |g' r| ^ p.toReal) := by
      rw [← integral_const_mul]
      have hnn_aR : ∀ᵐ r ∂volume.restrict (Ioo a R),
          0 ≤ ω * (r ^ (n - 1) * |g' r| ^ p.toReal) :=
        (ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦
          mul_nonneg hω_pos.le (mul_nonneg (pow_nonneg (ha.trans hr.1).le _)
            (Real.rpow_nonneg (abs_nonneg _) _))
      rw [ofReal_integral_eq_lintegral_ofReal
        ((hint_aR : Integrable _ _).congr (.of_forall fun r ↦ by dsimp only; ring)) hnn_aR]
      refine setLIntegral_congr_fun measurableSet_Ioo fun r _ ↦ by
        congr 1; dsimp only [ω]; ring
    let g_ind : ℝ → ℝ≥0∞ := (Ioi (0 : ℝ)).indicator (fun t ↦ ENNReal.ofReal (F₀ t))
    have hg_ind_meas : Measurable g_ind :=
      (ENNReal.measurable_ofReal.comp hF₀_meas).indicator measurableSet_Ioi
    calc ENNReal.ofReal (ω * ∫ r in Ioo a R, r ^ (n - 1) * |g' r| ^ p.toReal)
        = ∫⁻ r in Ioo a R, g_ind (v r) * ρ r := h1.trans (lintegral_congr_ae hpt_ae)
      _ = ∫⁻ r in Ioo a R, ρ r * (g_ind ∘ v) r := lintegral_congr fun _ ↦ mul_comm _ _
      _ = ∫⁻ r, (g_ind ∘ v) r ∂μ₀ := by
          dsimp only [μ₀]
          rw [lintegral_withDensity_eq_lintegral_mul (volume.restrict (Ioo a R)) hρ_meas
            (hg_ind_meas.comp hv_meas)]
          rfl
      _ = ∫⁻ t, g_ind t ∂σ := (lintegral_map hg_ind_meas hv_meas).symm
      _ ≤ ∫⁻ t, g_ind t ∂volume := lintegral_mono' hσ_le le_rfl
      _ = ∫⁻ t in Ioi 0, ENNReal.ofReal (F₀ t) := lintegral_indicator measurableSet_Ioi _
      _ = ENNReal.ofReal (∫ t in Ioi 0, F t) := hF₀_lint.symm
  exact (ENNReal.ofReal_le_ofReal_iff hF_int_nn).1 hL_eq

/-- **Exact coarea energy identity for Schwarz symmetrization (`1 < p < ∞`)**: for any bounded
open `Ω ⊆ ℝⁿ` and `u ∈ W^{1,p}_0(Ω)`,
`∫_{Ω*} ‖∇u*‖ ^ p = ∫_0^∞ P({u* > t}) ^ p / (-deriv μ_{u*} t) ^ (p - 1) dt`. -/
theorem setIntegral_norm_gradient_rpow_schwarzSymmetrization_eq_perimeter_div
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u : W1p0 volume Ω p) :
    ∫ x in (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖W1p.gradient (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
          W1p volume (symmetrizedBallOpens volume Ω) p) x‖ ^ p.toReal =
      ∫ t in Ioi (0 : ℝ),
        (perimeter volume ⊤
          {x ∈ (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))) |
            t < W1p.value (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
              W1p volume (symmetrizedBallOpens volume Ω) p) x}).toReal ^ p.toReal /
        (-deriv (distributionFun (volume.restrict (symmetrizedBallOpens volume Ω :
            Set (EuclideanSpace ℝ (Fin n))))
          (W1p.value (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
            W1p volume (symmetrizedBallOpens volume Ω) p))) t) ^ (p.toReal - 1) := by
  let E := EuclideanSpace ℝ (Fin n)
  let Ωs := symmetrizedBallOpens volume Ω
  let uStar := W1p0.schwarzSymmetrization hΩ hp1 hp_top u
  have hΩs_bdd : IsBounded (Ωs : Set E) := isBounded_symmetrizedBallOpens volume hΩ
  have hnn : 0 ≤ᵐ[volume.restrict (Ωs : Set E)] W1p.value (uStar : W1p volume Ωs p) := by
    have h := W1p0.schwarzSymmetrization_nonneg_ae hΩ hp1 hp_top u
    rwa [← coe_symmetrizedBallOpens volume Ω] at h
  have hle : ∫ t in Ioi (0 : ℝ),
      (perimeter volume ⊤ {x ∈ (Ωs : Set E) | t < W1p.value (uStar : W1p volume Ωs p) x}).toReal
          ^ p.toReal /
        (-deriv (distributionFun (volume.restrict (Ωs : Set E))
          (W1p.value (uStar : W1p volume Ωs p))) t) ^ (p.toReal - 1) ≤
      ∫ x in (Ωs : Set E), ‖W1p.gradient (uStar : W1p volume Ωs p) x‖ ^ p.toReal := by
    have hsub := setIntegral_perimeter_rpow_div_neg_deriv_distributionFun_le_of_nonneg
      hp1 hp_top hΩs_bdd uStar hnn measurableSet_Ioi subset_rfl
    refine hsub.trans (setIntegral_mono_set ?_
      (.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (Eventually.of_forall (sep_subset _ _)))
    have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
    exact (Lp.memLp (W1p.gradient (uStar : W1p volume Ωs p))).integrable_norm_rpow hp0 hp_top
  refine le_antisymm ?_ hle
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hgrad0 : ∫ x in (Ωs : Set (EuclideanSpace ℝ (Fin 0))),
        ‖W1p.gradient (uStar : W1p volume Ωs p) x‖ ^ p.toReal = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦ ?_
      rw [Subsingleton.elim (W1p.gradient (uStar : W1p volume Ωs p) x) 0, norm_zero,
        Real.zero_rpow (ENNReal.toReal_pos (zero_lt_one.trans hp1).ne' hp_top).ne']
    have hRHS_nn : 0 ≤ ∫ t in Ioi (0 : ℝ),
        (perimeter volume ⊤ {x ∈ (Ωs : Set (EuclideanSpace ℝ (Fin 0))) |
          t < W1p.value (uStar : W1p volume Ωs p) x}).toReal ^ p.toReal /
        (-deriv (distributionFun (volume.restrict (Ωs : Set (EuclideanSpace ℝ (Fin 0))))
          (W1p.value (uStar : W1p volume Ωs p))) t) ^ (p.toReal - 1) :=
      setIntegral_nonneg measurableSet_Ioi fun _ _ ↦
        div_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)
          (Real.rpow_nonneg (neg_nonneg.2 (deriv_distributionFun_nonpos hΩs_bdd uStar _)) _)
    linarith
  have : Nontrivial E := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    infer_instance
  let R := symmetrizedRadius volume (Ω : Set E)
  have hΩs_ball : (Ωs : Set E) = ball 0 R := by
    rw [coe_symmetrizedBallOpens, TauCeti.symmetrizedBall_eq_ball_symmetrizedRadius volume
      hΩ.measure_lt_top.ne]
  rcases eq_or_lt_of_le (symmetrizedRadius_nonneg volume (Ω : Set E)) with hR0 | hR_pos
  · have hΩs_empty : (Ωs : Set E) = ∅ := by
      dsimp only [R] at hΩs_ball; rw [hΩs_ball, ← hR0, ball_zero]
    have hL0 : ∫ x in (Ωs : Set E), ‖W1p.gradient (uStar : W1p volume Ωs p) x‖ ^ p.toReal = 0 := by
      rw [setIntegral_congr_set (by rw [hΩs_empty]), setIntegral_empty]
    have hRHS_nn : 0 ≤ ∫ t in Ioi (0 : ℝ),
        (perimeter volume ⊤ {x ∈ (Ωs : Set E) | t < W1p.value (uStar : W1p volume Ωs p) x}).toReal
            ^ p.toReal /
          (-deriv (distributionFun (volume.restrict (Ωs : Set E))
            (W1p.value (uStar : W1p volume Ωs p))) t) ^ (p.toReal - 1) :=
      setIntegral_nonneg measurableSet_Ioi fun _ _ ↦
        div_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)
          (Real.rpow_nonneg (neg_nonneg.2 (deriv_distributionFun_nonpos hΩs_bdd uStar _)) _)
    linarith
  obtain ⟨v, g', hv_meas, hg'_meas, hv_cont, hv_anti, hv_nn, _, huStar_v, hgrad_ae,
      hg'_pow_int, hg'_prop⟩ :=
    radialProfile_continuous_and_gradient_ae hn hp1 hp_top hΩ u hR_pos
  let ω : ℝ := (n : ℝ) * (volume (ball (0 : E) 1)).toReal
  have hω_pos : 0 < ω := mul_pos (Nat.cast_pos.2 hn)
    (ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne)
  have hLHS_rad : ∫ x in (Ωs : Set E), ‖W1p.gradient (uStar : W1p volume Ωs p) x‖ ^ p.toReal =
      ω * ∫ r in Ioo 0 R, r ^ (n - 1) * |g' r| ^ p.toReal := by
    rw [setIntegral_congr_set (by rw [hΩs_ball])]
    have hcongr : ∫ x in ball (0 : E) R, ‖W1p.gradient (uStar : W1p volume Ωs p) x‖ ^ p.toReal =
        ∫ x in ball (0 : E) R, |g' ‖x‖| ^ p.toReal := by
      refine setIntegral_congr_ae measurableSet_ball ?_
      have hae0 : ∀ᵐ x ∂volume, x ≠ (0 : E) := compl_mem_ae_iff.2 (measure_singleton 0)
      filter_upwards [(ae_restrict_iff' measurableSet_ball).1 hgrad_ae, hae0] with x hxg hx0 hxB
      rw [hxg hxB, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (norm_pos_iff.2 hx0),
        div_mul_cancel₀ _ (norm_ne_zero_iff.2 hx0)]
    rw [hcongr, setIntegral_fun_norm_ball hn R (fun r ↦ |g' r| ^ p.toReal),
      setIntegral_congr_set Ioo_ae_eq_Ioc]
  rw [hLHS_rad]
  let F : ℝ → ℝ := fun t ↦
    (perimeter volume ⊤ {x ∈ (Ωs : Set E) | t < W1p.value (uStar : W1p volume Ωs p) x}).toReal
        ^ p.toReal /
      (-deriv (distributionFun (volume.restrict (Ωs : Set E))
        (W1p.value (uStar : W1p volume Ωs p))) t) ^ (p.toReal - 1)
  let μs := distributionFun (volume.restrict (Ωs : Set E)) (W1p.value (uStar : W1p volume Ωs p))
  have hF_int : IntegrableOn F (Ioi 0) volume := by
    have h0 := (integrableOn_perimeter_rpow_div_neg_deriv_distributionFun hp1 hp_top hΩs_bdd uStar
      measurableSet_Ioi subset_rfl).1
    refine h0.congr_fun ?_ measurableSet_Ioi
    intro t _
    dsimp only [F]
    rw [perimeter_congr_ae (ae_restrict_of_ae (ae_eq_set_lt_abs_of_nonneg hnn t))]
  let F₀ : ℝ → ℝ := hF_int.aestronglyMeasurable.mk F
  have hF₀_meas : Measurable F₀ := hF_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hF₀_eq : F =ᵐ[volume.restrict (Ioi 0)] F₀ := hF_int.aestronglyMeasurable.ae_eq_mk
  have hF_nn : ∀ t, 0 ≤ F t := fun t ↦
    div_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)
      (Real.rpow_nonneg (neg_nonneg.2 (deriv_distributionFun_nonpos hΩs_bdd uStar t)) _)
  have hF_int_eq : ∫ t in Ioi 0, F t = ∫ t in Ioi 0, F₀ t := integral_congr_ae hF₀_eq
  have hF₀_nn : ∀ᵐ t ∂volume.restrict (Ioi 0), 0 ≤ F₀ t :=
    hF₀_eq.symm.mono fun t ht ↦ ht ▸ hF_nn t
  have hF₀_lint : ENNReal.ofReal (∫ t in Ioi 0, F t) = ∫⁻ t in Ioi 0, ENNReal.ofReal (F₀ t) := by
    rw [hF_int_eq, ofReal_integral_eq_lintegral_ofReal ((hF_int : Integrable F _).congr hF₀_eq)
      hF₀_nn]
  have hderiv_μs := ae_hasDerivAt_distributionFun hΩs_bdd uStar
  have hnull_Ioi : volume ({t ∈ Ioi (0 : ℝ) |
      ¬ HasDerivAt μs (deriv μs t) t ∨ F t ≠ F₀ t}) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    have h2 := (ae_restrict_iff' measurableSet_Ioi).1 hF₀_eq
    filter_upwards [hderiv_μs, h2] with t ht1 ht2 hmem
    rcases hmem.2 with hbad | hbad
    · exact hbad ht1.1
    · exact hbad (ht2 hmem.1)
  obtain ⟨M_bad, hM_sub, hM_meas, hM_zero⟩ := exists_measurable_superset_of_null hnull_Ioi
  have hRHS_nn : 0 ≤ ∫ t in Ioi 0, F t := setIntegral_nonneg measurableSet_Ioi fun t _ ↦ hF_nn t
  have hM_good : ∀ t ∈ Ioi (0 : ℝ), t ∉ M_bad →
      HasDerivAt μs (deriv μs t) t ∧ F t = F₀ t := fun t ht hnot ↦ by
    by_contra hbad
    rw [not_and_or] at hbad
    exact hnot (hM_sub ⟨ht, hbad⟩)
  have ha_bound : ∀ a : ℝ, 0 < a → a < R →
      ω * ∫ r in Ioo a R, r ^ (n - 1) * |g' r| ^ p.toReal ≤ ∫ t in Ioi 0, F t := fun a ha haR ↦ by
    obtain ⟨hg'_I, hftc, hderiv_ae⟩ := hg'_prop a ha haR
    exact radial_coarea_annulus_le hn hp1 hp_top hΩ u ha haR hΩs_ball hv_meas hg'_meas
      hF₀_meas hv_cont hv_anti hv_nn huStar_v hg'_pow_int
      (hg'_I.mono_set (Ioo_subset_Ioo_right (by linarith))) hftc hderiv_ae (fun _ ↦ rfl) hF_nn
      hRHS_nn hF₀_lint hM_meas hM_zero hM_good
  have hfull : ENNReal.ofReal (ω * ∫ r in Ioo 0 R, r ^ (n - 1) * |g' r| ^ p.toReal) ≤
      ENNReal.ofReal (∫ t in Ioi 0, F t) := by
    let φ : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal (ω * r ^ (n - 1) * |g' r| ^ p.toReal)
    have hφ_meas : Measurable φ := ENNReal.measurable_ofReal.comp
      ((measurable_const.mul (measurable_id.pow_const _)).mul
        ((continuous_abs.measurable.comp hg'_meas).pow_const _))
    have hLHS_lint : ENNReal.ofReal (ω * ∫ r in Ioo 0 R, r ^ (n - 1) * |g' r| ^ p.toReal) =
        ∫⁻ r in Ioo 0 R, φ r := by
      rw [← integral_const_mul]
      have hint0 : IntegrableOn (fun r ↦ ω * (r ^ (n - 1) * |g' r| ^ p.toReal)) (Ioo 0 R)
          volume :=
        ((hg'_pow_int.mono_set Ioo_subset_Ioi_self).const_mul ω)
      have hnn0 : ∀ᵐ r ∂volume.restrict (Ioo 0 R),
          0 ≤ ω * (r ^ (n - 1) * |g' r| ^ p.toReal) :=
        (ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦
          mul_nonneg hω_pos.le (mul_nonneg (pow_nonneg hr.1.le _)
            (Real.rpow_nonneg (abs_nonneg _) _))
      rw [ofReal_integral_eq_lintegral_ofReal hint0 hnn0]
      exact setLIntegral_congr_fun measurableSet_Ioo fun r _ ↦ by
        congr 1; dsimp only [ω]; ring
    have hmono : Monotone fun m : ℕ ↦ (Ioo (R / ((m : ℝ) + 2)) R).indicator φ := by
      intro m₁ m₂ hm r
      refine indicator_le_indicator_of_subset (Ioo_subset_Ioo_left ?_) (fun _ ↦ zero_le) r
      exact div_le_div_of_nonneg_left hR_pos.le (by positivity) (by gcongr)
    have hiSup_eq : (⨆ m : ℕ, (Ioo (R / ((m : ℝ) + 2)) R).indicator φ) =
        (Ioo 0 R).indicator φ := by
      ext r
      rw [iSup_apply]
      by_cases hr : r ∈ Ioo 0 R
      · obtain ⟨m, hm⟩ := exists_nat_gt (R / r)
        have hrm : r ∈ Ioo (R / ((m : ℝ) + 2)) R := by
          refine ⟨?_, hr.2⟩
          rw [div_lt_iff₀ hr.1] at hm
          rw [div_lt_iff₀ (by positivity)]
          nlinarith [hr.1]
        refine le_antisymm (iSup_le fun k ↦ ?_) (le_iSup_of_le m ?_)
        · exact indicator_le_indicator_of_subset
            (Ioo_subset_Ioo_left (div_pos hR_pos (by positivity)).le) (fun _ ↦ zero_le) r
        · rw [indicator_of_mem hr, indicator_of_mem hrm]
      · simp only [indicator_of_notMem hr]
        refine le_antisymm (iSup_le fun m ↦ ?_) zero_le
        rw [indicator_of_notMem (fun h : r ∈ Ioo (R / ((m : ℝ) + 2)) R ↦
          hr ⟨(div_pos hR_pos (by positivity)).trans h.1, h.2⟩)]
    rw [hLHS_lint, ← lintegral_indicator measurableSet_Ioo, ← hiSup_eq]
    simp_rw [iSup_apply]
    rw [lintegral_iSup (fun m ↦ hφ_meas.indicator measurableSet_Ioo) hmono]
    refine iSup_le fun m ↦ ?_
    rw [lintegral_indicator measurableSet_Ioo]
    have hm_pos : 0 < R / ((m : ℝ) + 2) := div_pos hR_pos (by positivity)
    have hm_lt : R / ((m : ℝ) + 2) < R := div_lt_self hR_pos (by linarith)
    have hint_m : IntegrableOn (fun r ↦ ω * (r ^ (n - 1) * |g' r| ^ p.toReal))
        (Ioo (R / ((m : ℝ) + 2)) R) volume :=
      ((hg'_pow_int.mono_set (Ioo_subset_Ioi_self.trans (Ioi_subset_Ioi hm_pos.le))).const_mul ω)
    have hnn_m : ∀ᵐ r ∂volume.restrict (Ioo (R / ((m : ℝ) + 2)) R),
        0 ≤ ω * (r ^ (n - 1) * |g' r| ^ p.toReal) :=
      (ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦
        mul_nonneg hω_pos.le (mul_nonneg (pow_nonneg (hm_pos.trans hr.1).le _)
          (Real.rpow_nonneg (abs_nonneg _) _))
    calc ∫⁻ r in Ioo (R / ((m : ℝ) + 2)) R, φ r
        = ENNReal.ofReal (ω * ∫ r in Ioo (R / ((m : ℝ) + 2)) R,
            r ^ (n - 1) * |g' r| ^ p.toReal) := by
          rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal hint_m hnn_m]
          exact setLIntegral_congr_fun measurableSet_Ioo fun r _ ↦ by
            dsimp only [φ]; congr 1; dsimp only [ω]; ring
      _ ≤ ENNReal.ofReal (∫ t in Ioi 0, F t) :=
          ENNReal.ofReal_le_ofReal (ha_bound _ hm_pos hm_lt)
  exact (ENNReal.ofReal_le_ofReal_iff hRHS_nn).1 hfull

end RadialCoareaEnergy

end TauCeti

end

