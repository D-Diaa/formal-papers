/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.StokesPatchDeriv
public import PaperLib.Analysis.EllipticBoundarySystems.StokesPressureCompactness

import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Single-Patch Half-Space Stokes Commutator Estimate

This module establishes the localized single-chart Stokes commutator bound used to assemble the
global Liu–Liu–Pego estimate in
`PaperLib.Analysis.PDE.StokesPressureCommutator`:

- `single_patch_commutator_bound`: bounds
  `|⟪divGradSubLaplacianL u, W1p.gradient (θ² p_s)⟫_ℝ|` on a single normal-aligned
  small-slope chart patch `pt` in terms of the `θ`-weighted Laplacian, Hessian, and pressure
  gradient norms with leading half-space constant `1 / √2` and `O(η_s)` flattening error.

## Main declarations

* `TauCeti.PDE.single_patch_commutator_bound`
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal

namespace TauCeti.PDE

section SinglePatchCommutatorEstimate

private lemma memLp_chart_pushforward' {d k : ℕ} {η_s : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (pt : SmallSlopeChartPatch d k η_s Ω)
    {G : Type*} [NormedAddCommGroup G] {f : EuclideanSpace ℝ (Fin d) → G}
    (hf : MemLp f 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    MemLp (fun z ↦ (Ω : Set _).indicator f
      (pt.e.symm ((graphFlattening pt.psiLoc pt.hchart.lipschitzWith.continuous).symm z))) 2
      (volume.restrict (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _)) :=
  (((memLp_indicator_iff_restrict Ω.isOpen.measurableSet.nullMeasurableSet).2
    hf).restrict _).comp_measurePreserving (chart_pushforward_measurePreserving pt)

private lemma norm_toLp_chart_pushforward_sq {d k : ℕ} {η_s : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (pt : SmallSlopeChartPatch d k η_s Ω)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hf0 : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      x ∉ (chartEpigraph pt.e pt.hchart.lipschitzWith.continuous : Set _) → f x = 0) :
    ‖(memLp_chart_pushforward' pt hf).toLp _‖ ^ 2 =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), f x ^ 2 := by
  let H := normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0
  let fl := graphFlattening pt.psiLoc pt.hchart.lipschitzWith.continuous
  rw [← Lp.integral_norm_sq_eq_norm_sq]
  have hae : ∫ z in (H : Set _), ‖(memLp_chart_pushforward' pt hf).toLp _ z‖ ^ 2 =
      ∫ z in (H : Set _), (Ω : Set _).indicator (fun x ↦ f x ^ 2)
        (pt.e.symm (fl.symm z)) := by
    refine integral_congr_ae ?_
    filter_upwards [(memLp_chart_pushforward' pt hf).coeFn_toLp] with z hz
    rw [hz, Real.norm_eq_abs, sq_abs]
    by_cases hxΩ : pt.e.symm (fl.symm z) ∈ (Ω : Set _)
    · rw [indicator_of_mem hxΩ, indicator_of_mem hxΩ]
    · rw [indicator_of_notMem hxΩ, indicator_of_notMem hxΩ, zero_pow two_ne_zero]
  have h0' : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      x ∉ (chartEpigraph pt.e pt.hchart.lipschitzWith.continuous : Set _) → f x ^ 2 = 0 := by
    filter_upwards [hf0] with x hx hnx; rw [hx hnx, zero_pow two_ne_zero]
  rw [hae, ← setIntegral_omega_eq_halfSpace_of_chart pt.hchart h0']

private lemma sqrt_integral_theta_rotCompL_le {d k : ℕ} {η_s : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (pt : SmallSlopeChartPatch d k η_s Ω)
    (u : SobolevHkVec Ω 2) (γ : Option (Fin (d - 1))) :
    Real.sqrt (∫ x in (Ω : Set _), pt.θ x ^ 2 *
        ‖Wkp.iteratedGradient 1 (rotCompL pt.e γ u) x‖ ^ 2) ≤
      Real.sqrt (∑ i : Fin d,
        ∫ x in (Ω : Set _), pt.θ x ^ 2 * ‖Wkp.iteratedGradient 1 (u i) x‖ ^ 2) := by
  let μΩ := (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (Ω : Set _)
  refine Real.sqrt_le_sqrt ?_
  have hint_l := integrable_theta_sq_mul_norm_sq pt.hθ_cd.continuous pt.hθ_bd
    (Wkp.iteratedGradient 1 (rotCompL pt.e γ u))
  have hint_r : ∀ i : Fin d, Integrable
      (fun x ↦ pt.θ x ^ 2 * ‖Wkp.iteratedGradient 1 (u i) x‖ ^ 2) μΩ := fun i ↦
    integrable_theta_sq_mul_norm_sq pt.hθ_cd.continuous pt.hθ_bd (Wkp.iteratedGradient 1 (u i))
  have hpt : (fun x ↦ pt.θ x ^ 2 *
        ‖Wkp.iteratedGradient 1 (rotCompL pt.e γ u) x‖ ^ 2) ≤ᵐ[μΩ]
      fun x ↦ ∑ i : Fin d, pt.θ x ^ 2 * ‖Wkp.iteratedGradient 1 (u i) x‖ ^ 2 := by
    filter_upwards [norm_sq_iteratedGradient_rotCompL_ae_le pt.e u γ] with x hx
    rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hx (sq_nonneg _)
  exact (integral_mono_ae hint_l (integrable_finsetSum Finset.univ fun i _ ↦ hint_r i)
    hpt).trans_eq (integral_finsetSum Finset.univ fun i _ ↦ hint_r i)

private lemma setIntegral_theta_sum_mul {d k : ℕ} {η_s : ℝ} {ι : Type*} [Fintype ι]
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (pt : SmallSlopeChartPatch d k η_s Ω)
    (g : ι → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (ψ : Lp ℝ 2 (volume.restrict
      (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _))) :
    let H := normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0
    let fl := graphFlattening pt.psiLoc pt.hchart.lipschitzWith.continuous
    ∫ z in (H : Set _), (Ω : Set _).indicator (fun x ↦ pt.θ x * (∑ β, g β) x)
        (pt.e.symm (fl.symm z)) * ψ z =
      ∑ β, ∫ z in (H : Set _), (Ω : Set _).indicator (fun x ↦ pt.θ x * g β x)
        (pt.e.symm (fl.symm z)) * ψ z := by
  intro H fl
  let μH := (volume : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))).restrict
    (H : Set _)
  have hint : ∀ β, Integrable (fun z ↦ (Ω : Set _).indicator (fun x ↦ pt.θ x * g β x)
      (pt.e.symm (fl.symm z)) * ψ z) μH := fun β ↦
    (memLp_chart_theta_mul pt _).integrable_mul (Lp.memLp ψ)
  rw [← integral_finsetSum Finset.univ fun β _ ↦ hint β]
  refine integral_congr_ae ?_
  have hpull := (chart_pushforward_measurePreserving pt).quasiMeasurePreserving.ae
    (ae_restrict_of_ae ((ae_restrict_iff' Ω.isOpen.measurableSet).1
      (Lp.coeFn_finsetSum Finset.univ g)))
  filter_upwards [hpull] with z hz
  by_cases hxΩ : pt.e.symm (fl.symm z) ∈ (Ω : Set _)
  · simp_rw [indicator_of_mem hxΩ]
    rw [hz hxΩ, Finset.sum_apply, Finset.mul_sum, Finset.sum_mul]
  · simp_rw [indicator_of_notMem hxΩ, zero_mul, Finset.sum_const_zero]

private lemma setIntegral_theta_sub_mul {d k : ℕ} {η_s : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (pt : SmallSlopeChartPatch d k η_s Ω)
    (g₁ g₂ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (ψ : Lp ℝ 2 (volume.restrict
      (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _))) :
    let H := normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0
    let fl := graphFlattening pt.psiLoc pt.hchart.lipschitzWith.continuous
    ∫ z in (H : Set _), (Ω : Set _).indicator (fun x ↦ pt.θ x * (g₁ - g₂) x)
        (pt.e.symm (fl.symm z)) * ψ z =
      (∫ z in (H : Set _), (Ω : Set _).indicator (fun x ↦ pt.θ x * g₁ x)
        (pt.e.symm (fl.symm z)) * ψ z) -
      (∫ z in (H : Set _), (Ω : Set _).indicator (fun x ↦ pt.θ x * g₂ x)
        (pt.e.symm (fl.symm z)) * ψ z) := by
  intro H fl
  let μH := (volume : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))).restrict
    (H : Set _)
  have h1 : Integrable (fun z ↦ (Ω : Set _).indicator (fun x ↦ pt.θ x * g₁ x)
      (pt.e.symm (fl.symm z)) * ψ z) μH :=
    (memLp_chart_theta_mul pt g₁).integrable_mul (Lp.memLp ψ)
  have h2 : Integrable (fun z ↦ (Ω : Set _).indicator (fun x ↦ pt.θ x * g₂ x)
      (pt.e.symm (fl.symm z)) * ψ z) μH :=
    (memLp_chart_theta_mul pt g₂).integrable_mul (Lp.memLp ψ)
  rw [← integral_sub h1 h2]
  refine integral_congr_ae ?_
  have hpull := (chart_pushforward_measurePreserving pt).quasiMeasurePreserving.ae
    (ae_restrict_of_ae ((ae_restrict_iff' Ω.isOpen.measurableSet).1 (Lp.coeFn_sub g₁ g₂)))
  filter_upwards [hpull] with z hz
  by_cases hxΩ : pt.e.symm (fl.symm z) ∈ (Ω : Set _)
  · simp_rw [indicator_of_mem hxΩ]
    rw [hz hxΩ, Pi.sub_apply]
    ring
  · simp_rw [indicator_of_notMem hxΩ, zero_mul, sub_zero]

private lemma abs_integral_mul_le_norm_toLp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ z, f z * g z ∂μ| ≤ ‖hf.toLp f‖ * ‖hg.toLp g‖ := by
  have hint : ∫ z, f z * g z ∂μ = ⟪hf.toLp f, hg.toLp g⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with z h1 h2
    rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hint]
  exact abs_real_inner_le_norm _ _

private lemma mem_chartEpigraph_of_mem_normalHalfSpace {d k : ℕ} {η_s : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (pt : SmallSlopeChartPatch d k η_s Ω)
    {z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))}
    (hzH : z ∈ (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _)) :
    pt.e.symm ((graphFlattening pt.psiLoc pt.hchart.lipschitzWith.continuous).symm z) ∈
      (chartEpigraph pt.e pt.hchart.lipschitzWith.continuous : Set _) := by
  rw [coe_chartEpigraph_eq_preimage' pt.hchart.lipschitzWith.continuous, Set.mem_preimage,
    pt.e.apply_symm_apply, SetLike.mem_coe, mem_normalEpigraph, graphFlattening_symm_apply]
  have hz0 : 0 < z.fst := by simpa [mem_normalHalfSpace] using hzH
  change pt.psiLoc z.snd < z.fst + pt.psiLoc z.snd; linarith

private lemma single_patch_pullback_shear_cut_bounds {d k : ℕ} {η_s : ℝ} (hk : 2 ≤ k)
    (hη_s : 0 < η_s) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (pt : SmallSlopeChartPatch d k η_s Ω)
    (X : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (q_m : W1p volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2) :
    let H := normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0
    let fl := graphFlattening pt.psiLoc pt.hchart.lipschitzWith.continuous
    let g_shear : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) → ℝ := fun z ↦
      ⟪(Ω : Set _).indicator (fun x ↦ pt.θ x • pt.e.linearIsometryEquiv (X x))
          (pt.e.symm (fl.symm z)),
        shearGrad (_root_.gradient pt.psiLoc z.snd) (W1p.gradient q_m z) - W1p.gradient q_m z⟫_ℝ
    let g_cut : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) → ℝ := fun z ↦
      (Ω : Set _).indicator (fun x ↦ ⟪X x, _root_.gradient pt.θ x⟫_ℝ)
          (pt.e.symm (fl.symm z)) *
        W1p.value q_m z
    Integrable g_shear (volume.restrict (H : Set _)) ∧
    Integrable g_cut (volume.restrict (H : Set _)) ∧
    |∫ z in (H : Set _), g_shear z| ≤
      η_s * Real.sqrt (∫ x in (Ω : Set _), pt.θ x ^ 2 * ‖X x‖ ^ 2) *
        ‖W1p.gradient q_m‖ ∧
    |∫ z in (H : Set _), g_cut z| ≤ pt.mTheta * ‖X‖ * ‖W1p.value q_m‖ := by
  intro H fl g_shear g_cut
  let U_chart := chartEpigraph pt.e pt.hchart.lipschitzWith.continuous
  let μΩ := (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (Ω : Set _)
  let μH := (volume : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))).restrict
    (H : Set _)
  have hX_mem : MemLp (fun x ↦ pt.θ x • pt.e.linearIsometryEquiv (X x)) 2 μΩ :=
    ((Lp.memLp X).norm.const_mul pt.mTheta).mono'
      (pt.hθ_cd.continuous.aestronglyMeasurable.smul
        (pt.e.linearIsometryEquiv.continuous.comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable X))) <| by
      filter_upwards with x
      rw [norm_smul, pt.e.linearIsometryEquiv.norm_map, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (pt.hθ_bd x) (norm_nonneg _)
  have hsh_mem : MemLp (fun z ↦ shearGrad (_root_.gradient pt.psiLoc z.snd)
      (W1p.gradient q_m z) - W1p.gradient q_m z) 2 μH := by
    have heq : (fun z ↦ shearGrad (_root_.gradient pt.psiLoc z.snd) (W1p.gradient q_m z) -
        W1p.gradient q_m z) = fun z ↦ (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ _).symm
          ((0 : ℝ), -((W1p.gradient q_m z).fst • _root_.gradient pt.psiLoc z.snd)) := by
      funext z
      refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
      · change (shearGrad _ (W1p.gradient q_m z)).fst - (W1p.gradient q_m z).fst = 0
        rw [fst_shearGrad, sub_self]
      · change (shearGrad _ (W1p.gradient q_m z)).snd - (W1p.gradient q_m z).snd =
          -((W1p.gradient q_m z).fst • _root_.gradient pt.psiLoc z.snd)
        rw [snd_shearGrad]
        abel
    have hψ2 : ContDiff ℝ (2 : ℕ) pt.psiLoc := pt.hψ_cd.of_le (by exact_mod_cast hk)
    have hgψ : Continuous (fun z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) ↦
        _root_.gradient pt.psiLoc z.snd) :=
      (hψ2.continuous_gradient (by norm_num)).comp (WithLp.sndL 2 ℝ ℝ _).continuous
    have hfst : AEStronglyMeasurable (fun z ↦ (W1p.gradient q_m z).fst) μH :=
      (WithLp.fstL 2 ℝ ℝ _).continuous.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable (W1p.gradient q_m))
    have hae : AEStronglyMeasurable (fun z ↦ shearGrad (_root_.gradient pt.psiLoc z.snd)
        (W1p.gradient q_m z) - W1p.gradient q_m z) μH := by
      rw [heq]
      exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ _).symm.continuous.comp_aestronglyMeasurable
        (aestronglyMeasurable_const.prodMk (hfst.smul hgψ.aestronglyMeasurable).neg)
    refine ((Lp.memLp (W1p.gradient q_m)).norm.const_mul η_s).mono' hae ?_
    filter_upwards with z
    exact (norm_shearGrad_sub_le _ _).trans
      (mul_le_mul_of_nonneg_right (pt.hslope z.snd) (norm_nonneg _))
  have hcut_mem_Ω : MemLp (fun x ↦ ⟪X x, _root_.gradient pt.θ x⟫_ℝ) 2 μΩ :=
    ((Lp.memLp X).norm.const_mul pt.mTheta).mono'
      ((Lp.aestronglyMeasurable X).inner
        ((pt.hθ_cd.continuous_gradient (by simp)).aestronglyMeasurable)) <| by
      filter_upwards with x
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans
        (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (pt.hθ_grad x) (norm_nonneg _))
  have hint_shear : Integrable g_shear μH :=
    (memLp_chart_pushforward' pt hX_mem).integrable_inner hsh_mem
  have hint_cut : Integrable g_cut μH :=
    (memLp_chart_pushforward' pt hcut_mem_Ω).integrable_mul (Lp.memLp _)
  refine ⟨hint_shear, hint_cut, ?_, ?_⟩
  · let f₁_Ω : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ |pt.θ x| * ‖X x‖
    have hf₁_Ω : MemLp f₁_Ω 2 μΩ :=
      ((Lp.memLp X).norm.const_mul pt.mTheta).mono'
        (pt.hθ_cd.continuous.abs.aestronglyMeasurable.mul (Lp.aestronglyMeasurable X).norm) <| by
        filter_upwards with x
        rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (norm_nonneg _)]
        exact mul_le_mul_of_nonneg_right (pt.hθ_bd x) (norm_nonneg _)
    have hf₁_mem := memLp_chart_pushforward' pt hf₁_Ω
    have hg_mem : MemLp (fun z ↦ η_s * ‖W1p.gradient q_m z‖) 2 μH :=
      (Lp.memLp (W1p.gradient q_m)).norm.const_mul η_s
    have hpt : ∀ z, |g_shear z| ≤ (Ω : Set _).indicator f₁_Ω (pt.e.symm (fl.symm z)) *
        (η_s * ‖W1p.gradient q_m z‖) := fun z ↦ by
      by_cases hxΩ : pt.e.symm (fl.symm z) ∈ (Ω : Set _)
      · simp only [g_shear, f₁_Ω, indicator_of_mem hxΩ]
        refine (abs_real_inner_le_norm _ _).trans ?_
        rw [norm_smul, pt.e.linearIsometryEquiv.norm_map, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left ((norm_shearGrad_sub_le _ _).trans
          (mul_le_mul_of_nonneg_right (pt.hslope z.snd) (norm_nonneg _))) (by positivity)
      · simp [g_shear, indicator_of_notMem hxΩ]
    have h1 : |∫ z in (H : Set _), g_shear z| ≤ ‖hf₁_mem.toLp _‖ * ‖hg_mem.toLp _‖ :=
      abs_integral_le_integral_abs.trans
        ((integral_mono_ae hint_shear.abs (hf₁_mem.integrable_mul hg_mem)
          (Eventually.of_forall hpt)).trans
          ((le_abs_self _).trans (abs_integral_mul_le_norm_toLp hf₁_mem hg_mem)))
    have hf₁_0 : ∀ᵐ x ∂μΩ, x ∉ (U_chart : Set _) → f₁_Ω x = 0 := by
      filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hxΩ hxU
      have hnt : x ∉ tsupport pt.θ := fun hm ↦
        hxU (inter_tsupport_subset_chartEpigraph pt.hchart pt.hθ_supp_cyl ⟨hxΩ, hm⟩)
      rw [show f₁_Ω x = |pt.θ x| * ‖X x‖ from rfl, image_eq_zero_of_notMem_tsupport hnt,
        abs_zero, zero_mul]
    have hf₁_norm : ‖hf₁_mem.toLp _‖ =
        Real.sqrt (∫ x in (Ω : Set _), pt.θ x ^ 2 * ‖X x‖ ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg _), norm_toLp_chart_pushforward_sq pt hf₁_Ω hf₁_0]
      simp_rw [f₁_Ω, mul_pow, sq_abs]
    have hg_norm : ‖hg_mem.toLp _‖ = η_s * ‖W1p.gradient q_m‖ := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← Lp.integral_norm_sq_eq_norm_sq]
      have hae : ∫ z in (H : Set _), ‖hg_mem.toLp _ z‖ ^ 2 =
          η_s ^ 2 * ‖W1p.gradient q_m‖ ^ 2 := by
        rw [← Lp.integral_norm_sq_eq_norm_sq (W1p.gradient q_m), ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [hg_mem.coeFn_toLp] with z hz
        rw [hz, Real.norm_eq_abs, abs_mul, abs_of_pos hη_s, abs_of_nonneg (norm_nonneg _), mul_pow]
      rw [hae, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hη_s.le, Real.sqrt_sq (norm_nonneg _)]
    rw [hf₁_norm, hg_norm] at h1; linarith
  · let f₂_Ω : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
      (U_chart : Set _).indicator (fun y ↦ ⟪X y, _root_.gradient pt.θ y⟫_ℝ) x
    have hf₂_Ω : MemLp f₂_Ω 2 μΩ :=
      hcut_mem_Ω.indicator U_chart.isOpen.measurableSet.nullMeasurableSet
    have hcm := memLp_chart_pushforward' pt hf₂_Ω
    have hcut_eq : ∫ z in (H : Set _), g_cut z =
        ∫ z in (H : Set _), (Ω : Set _).indicator f₂_Ω (pt.e.symm (fl.symm z)) *
          W1p.value q_m z := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem H.isOpen.measurableSet] with z hzH
      dsimp only [g_cut, f₂_Ω, U_chart, fl]
      by_cases hxΩ : pt.e.symm ((graphFlattening pt.psiLoc
          pt.hchart.lipschitzWith.continuous).symm z) ∈ (Ω : Set _)
      · rw [indicator_of_mem hxΩ, indicator_of_mem hxΩ,
          indicator_of_mem (mem_chartEpigraph_of_mem_normalHalfSpace pt hzH)]
      · rw [indicator_of_notMem hxΩ, indicator_of_notMem hxΩ, zero_mul]
    have h1 := (abs_integral_mul_le_norm_toLp hcm (Lp.memLp (W1p.value q_m))).trans_eq
      (congrArg (_ * ·) (congrArg norm (Lp.toLp_coeFn (W1p.value q_m) (Lp.memLp _))))
    have hcm_norm : ‖hcm.toLp _‖ ≤ pt.mTheta * ‖X‖ := by
      refine le_of_sq_le_sq ?_ (mul_nonneg pt.hM_θ (norm_nonneg _))
      rw [norm_toLp_chart_pushforward_sq pt hf₂_Ω
        (Eventually.of_forall fun _ hxU ↦ indicator_of_notMem hxU _)]
      have hint_bd : Integrable (fun x ↦ pt.mTheta ^ 2 * ‖X x‖ ^ 2) μΩ :=
        (Lp.memLp X).norm.integrable_sq.const_mul _
      refine (integral_mono_ae (hf₂_Ω.norm.integrable_sq.congr (Eventually.of_forall fun _ ↦ by
        simp [Real.norm_eq_abs])) hint_bd ?_).trans_eq ?_
      · filter_upwards with x
        by_cases hxU : x ∈ (U_chart : Set _)
        · simp only [f₂_Ω, indicator_of_mem hxU]
          have h1' := (abs_real_inner_le_norm (X x) (_root_.gradient pt.θ x)).trans
            (mul_le_mul_of_nonneg_left (pt.hθ_grad x) (norm_nonneg _))
          have h2' := pow_le_pow_left₀ (abs_nonneg _) h1' 2
          rw [sq_abs, mul_pow, mul_comm (‖X x‖ ^ 2)] at h2'; exact h2'
        · rw [show f₂_Ω x = 0 from indicator_of_notMem hxU _, zero_pow two_ne_zero]; positivity
      · rw [integral_const_mul, Lp.integral_norm_sq_eq_norm_sq, mul_pow]
    rw [hcut_eq]
    exact h1.trans (mul_le_mul_of_nonneg_right hcm_norm (norm_nonneg _))

private lemma single_patch_pullback_omega_eq {d k : ℕ} {η_s : ℝ} (hk : 2 ≤ k)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (pt : SmallSlopeChartPatch d k η_s Ω)
    (X : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (q_m : W1p volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2)
    (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (hF_mem : ∀ y ∈ (chartEpigraph pt.e pt.hchart.lipschitzWith.continuous : Set _),
      F y = pt.θ y * ⟪pt.e.linearIsometryEquiv (X y),
        W1p.gradient q_m (graphFlattening pt.psiLoc pt.hchart.lipschitzWith.continuous
          (pt.e y))⟫_ℝ +
        ⟪pt.e.linearIsometryEquiv (X y), pt.θ y •
          (shearGrad (_root_.gradient pt.psiLoc
              (graphFlattening pt.psiLoc pt.hchart.lipschitzWith.continuous (pt.e y)).snd)
              (W1p.gradient q_m
                (graphFlattening pt.psiLoc pt.hchart.lipschitzWith.continuous (pt.e y))) -
            W1p.gradient q_m
              (graphFlattening pt.psiLoc pt.hchart.lipschitzWith.continuous (pt.e y)))⟫_ℝ +
        ⟪pt.e.linearIsometryEquiv (X y),
          W1p.value q_m
              (graphFlattening pt.psiLoc pt.hchart.lipschitzWith.continuous (pt.e y)) •
            pt.e.linearIsometryEquiv (_root_.gradient pt.θ y)⟫_ℝ)
    (hF_not : ∀ y ∉ (chartEpigraph pt.e pt.hchart.lipschitzWith.continuous : Set _),
      F y = 0) :
    let H := normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0
    let fl := graphFlattening pt.psiLoc pt.hchart.lipschitzWith.continuous
    let q_θ := chartPullbackTestL pt.hchart pt.θ pt.hθ_cd pt.hM_θ pt.hθ_bd pt.hθ_grad
      pt.hθ_supp_cyl q_m
    ⟪X, W1p.gradient q_θ⟫_ℝ =
      ∫ z in (H : Set _), (Ω : Set _).indicator F (pt.e.symm (fl.symm z)) := by
  intro H fl q_θ
  have hψ_cd2 : ContDiff ℝ (0 + 2 : ℕ) pt.psiLoc := pt.hψ_cd.of_le (by exact_mod_cast hk)
  have hgrad_qθ := gradient_chartPullbackTestL_ae hψ_cd2 pt.hchart pt.θ pt.hθ_cd pt.hM_θ
    pt.hθ_bd pt.hθ_grad pt.hθ_supp_cyl q_m
  have hΩ_eq : ⟪X, W1p.gradient q_θ⟫_ℝ = ∫ x in (Ω : Set _), F x := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hgrad_qθ] with x hx
    rw [real_inner_comm, ← pt.e.linearIsometryEquiv.inner_map_map, hx]
    by_cases hxU : x ∈ (chartEpigraph pt.e pt.hchart.lipschitzWith.continuous : Set _)
    · rw [indicator_of_mem hxU, hF_mem x hxU]
      rw [real_inner_comm, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
        inner_sub_right]
      ring
    · rw [indicator_of_notMem hxU, inner_zero_left, hF_not x hxU]
  rw [hΩ_eq]
  exact setIntegral_omega_eq_halfSpace_of_chart pt.hchart (F := F) (Eventually.of_forall hF_not)

private lemma single_patch_pullback_ae_sum {d k : ℕ} {η_s : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (pt : SmallSlopeChartPatch d k η_s Ω)
    (X : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (q_m : W1p volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2)
    (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (hF_mem : ∀ y ∈ (chartEpigraph pt.e pt.hchart.lipschitzWith.continuous : Set _),
      F y = pt.θ y * ⟪pt.e.linearIsometryEquiv (X y),
        W1p.gradient q_m (graphFlattening pt.psiLoc pt.hchart.lipschitzWith.continuous
          (pt.e y))⟫_ℝ +
        ⟪pt.e.linearIsometryEquiv (X y), pt.θ y •
          (shearGrad (_root_.gradient pt.psiLoc
              (graphFlattening pt.psiLoc pt.hchart.lipschitzWith.continuous (pt.e y)).snd)
              (W1p.gradient q_m
                (graphFlattening pt.psiLoc pt.hchart.lipschitzWith.continuous (pt.e y))) -
            W1p.gradient q_m
              (graphFlattening pt.psiLoc pt.hchart.lipschitzWith.continuous (pt.e y)))⟫_ℝ +
        ⟪pt.e.linearIsometryEquiv (X y),
          W1p.value q_m
              (graphFlattening pt.psiLoc pt.hchart.lipschitzWith.continuous (pt.e y)) •
            pt.e.linearIsometryEquiv (_root_.gradient pt.θ y)⟫_ℝ) :
    let fl := graphFlattening pt.psiLoc pt.hchart.lipschitzWith.continuous
    let e_H := halfSpaceBasis (EuclideanSpace.basisFun (Fin (d - 1)) ℝ)
    let H := normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0
    let μΩ := (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (Ω : Set _)
    let μH := (volume : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))).restrict
      (H : Set _)
    (fun z ↦ (Ω : Set _).indicator F (pt.e.symm (fl.symm z))) =ᵐ[μH]
      fun z ↦
        (∑ α : Option (Fin (d - 1)), (Ω : Set _).indicator (fun x ↦ pt.θ x *
            ((innerSL ℝ (chartFrame pt.e α)).compLpL 2 μΩ X) x) (pt.e.symm (fl.symm z)) *
          ((innerSL ℝ (e_H α)).compLpL 2 μH (W1p.gradient q_m)) z) +
        ⟪(Ω : Set _).indicator (fun x ↦ pt.θ x • pt.e.linearIsometryEquiv (X x))
            (pt.e.symm (fl.symm z)),
          shearGrad (_root_.gradient pt.psiLoc z.snd) (W1p.gradient q_m z) -
            W1p.gradient q_m z⟫_ℝ +
        (Ω : Set _).indicator (fun x ↦ ⟪X x, _root_.gradient pt.θ x⟫_ℝ)
            (pt.e.symm (fl.symm z)) *
          W1p.value q_m z := by
  intro fl e_H H μΩ μH
  have hcomp_X := ae_all_iff.2 fun α : Option (Fin (d - 1)) ↦
    (chart_pushforward_measurePreserving pt).quasiMeasurePreserving.ae
      (ae_restrict_of_ae ((ae_restrict_iff' Ω.isOpen.measurableSet).1
        ((innerSL ℝ (chartFrame pt.e α)).coeFn_compLpL (μ := μΩ) X)))
  have hcomp_q := ae_all_iff.2 fun α : Option (Fin (d - 1)) ↦
    (innerSL ℝ (e_H α)).coeFn_compLpL (μ := μH) (W1p.gradient q_m)
  filter_upwards [hcomp_X, hcomp_q, ae_restrict_mem H.isOpen.measurableSet] with z hX hq hzH
  let x := pt.e.symm (fl.symm z)
  have hxU : x ∈ (chartEpigraph pt.e pt.hchart.lipschitzWith.continuous : Set _) :=
    mem_chartEpigraph_of_mem_normalHalfSpace pt hzH
  have hfl_eq : fl (pt.e x) = z := by simp [x]
  by_cases hxΩ : pt.e.symm (fl.symm z) ∈ (Ω : Set _)
  · have hbas : pt.θ x * ⟪pt.e.linearIsometryEquiv (X x), W1p.gradient q_m z⟫_ℝ =
        ∑ α : Option (Fin (d - 1)), pt.θ x *
          ((innerSL ℝ (chartFrame pt.e α)).compLpL 2 μΩ X) x *
          ((innerSL ℝ (e_H α)).compLpL 2 μH (W1p.gradient q_m)) z := by
      rw [← e_H.sum_repr' (pt.e.linearIsometryEquiv (X x)), sum_inner, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      have h1 : ⟪e_H α, pt.e.linearIsometryEquiv (X x)⟫_ℝ =
          ((innerSL ℝ (chartFrame pt.e α)).compLpL 2 μΩ X) x := by
        rw [← linearIsometryEquiv_chartFrame pt.e α, pt.e.linearIsometryEquiv.inner_map_map]
        exact (hX α hxΩ).symm
      have h2 : ⟪e_H α, W1p.gradient q_m z⟫_ℝ =
          ((innerSL ℝ (e_H α)).compLpL 2 μH (W1p.gradient q_m)) z := (hq α).symm
      rw [inner_smul_left, RCLike.conj_to_real, h1, h2]
      ring
    have hcut_in : ⟪pt.e.linearIsometryEquiv (X x),
        W1p.value q_m z • pt.e.linearIsometryEquiv (_root_.gradient pt.θ x)⟫_ℝ =
        ⟪X x, _root_.gradient pt.θ x⟫_ℝ * W1p.value q_m z := by
      rw [inner_smul_right, pt.e.linearIsometryEquiv.inner_map_map, mul_comm]
    have hshear_in : ⟪pt.θ x • pt.e.linearIsometryEquiv (X x),
        shearGrad (_root_.gradient pt.psiLoc z.snd) (W1p.gradient q_m z) -
          W1p.gradient q_m z⟫_ℝ =
        ⟪pt.e.linearIsometryEquiv (X x), pt.θ x •
          (shearGrad (_root_.gradient pt.psiLoc z.snd) (W1p.gradient q_m z) -
            W1p.gradient q_m z)⟫_ℝ := by
      rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    simp_rw [indicator_of_mem hxΩ]
    rw [hF_mem x hxU, hfl_eq, hbas, hshear_in, hcut_in]
  · simp_rw [indicator_of_notMem hxΩ, zero_mul, Finset.sum_const_zero, inner_zero_left,
      add_zero]

private def patchPullbackMain {d k : ℕ} {η_s : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (pt : SmallSlopeChartPatch d k η_s Ω)
    (X : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (q_m : W1p volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2) : ℝ :=
  let H := normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0
  let μΩ := (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (Ω : Set _)
  let μH :=
    (volume : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))).restrict (H : Set _)
  let fl := graphFlattening pt.psiLoc pt.hchart.lipschitzWith.continuous
  let e_H := halfSpaceBasis (EuclideanSpace.basisFun (Fin (d - 1)) ℝ)
  ∑ α : Option (Fin (d - 1)), ∫ z in (H : Set _),
    (Ω : Set _).indicator
      (fun x ↦ pt.θ x * ((innerSL ℝ (chartFrame pt.e α)).compLpL 2 μΩ X) x)
      (pt.e.symm (fl.symm z)) *
    ((innerSL ℝ (e_H α)).compLpL 2 μH (W1p.gradient q_m)) z

private def halfSpaceStokesPairing {d : ℕ}
    (v : Option (Fin (d - 1)) →
      Wkp (volume : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))))
        (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2 2)
    (q_m : W1p volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2) : ℝ :=
  let H := normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0
  let μH :=
    (volume : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))).restrict (H : Set _)
  let e_H := halfSpaceBasis (EuclideanSpace.basisFun (Fin (d - 1)) ℝ)
  (∑ α : Option (Fin (d - 1)), ⟪∑ β : Option (Fin (d - 1)),
      Wkp.value 0 (wkpLineDerivL (Ω := H) 0 (e_H β) (wkpLineDerivL (Ω := H) 1 (e_H β) (v α))),
      (innerSL ℝ (e_H α)).compLpL 2 μH (W1p.gradient q_m)⟫_ℝ) -
    ⟪W1p.gradient (∑ β : Option (Fin (d - 1)),
        Wkp.firstOrder 0 (wkpLineDerivL (Ω := H) 1 (e_H β) (v β))),
      W1p.gradient q_m⟫_ℝ

private lemma single_patch_pullback_decomp {d k : ℕ} {η_s : ℝ} (hk : 2 ≤ k)
    (hη_s : 0 < η_s)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (pt : SmallSlopeChartPatch d k η_s Ω)
    (X : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (q_m : W1p volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2) :
    |⟪X, W1p.gradient (chartPullbackTestL pt.hchart pt.θ pt.hθ_cd pt.hM_θ pt.hθ_bd pt.hθ_grad
        pt.hθ_supp_cyl q_m)⟫_ℝ - patchPullbackMain pt X q_m| ≤
      η_s * Real.sqrt (∫ x in (Ω : Set _), pt.θ x ^ 2 * ‖X x‖ ^ 2) *
          ‖W1p.gradient q_m‖ +
        pt.mTheta * ‖X‖ * ‖W1p.value q_m‖ := by
  let H := normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0
  let μΩ := (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (Ω : Set _)
  let μH := (volume : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))).restrict
    (H : Set _)
  let fl := graphFlattening pt.psiLoc pt.hchart.lipschitzWith.continuous
  let e_H := halfSpaceBasis (EuclideanSpace.basisFun (Fin (d - 1)) ℝ)
  let U_chart := chartEpigraph pt.e pt.hchart.lipschitzWith.continuous
  let F_body : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
    pt.θ y * ⟪pt.e.linearIsometryEquiv (X y), W1p.gradient q_m (fl (pt.e y))⟫_ℝ +
      ⟪pt.e.linearIsometryEquiv (X y), pt.θ y •
        (shearGrad (_root_.gradient pt.psiLoc (fl (pt.e y)).snd)
            (W1p.gradient q_m (fl (pt.e y))) -
          W1p.gradient q_m (fl (pt.e y)))⟫_ℝ +
      ⟪pt.e.linearIsometryEquiv (X y),
        W1p.value q_m (fl (pt.e y)) • pt.e.linearIsometryEquiv (_root_.gradient pt.θ y)⟫_ℝ
  let F : EuclideanSpace ℝ (Fin d) → ℝ := (U_chart : Set _).indicator F_body
  have hpb := single_patch_pullback_omega_eq hk pt X q_m F
    (fun y hyU ↦ indicator_of_mem hyU F_body) (fun y hyU ↦ indicator_of_notMem hyU F_body)
  let g_main :
      Option (Fin (d - 1)) → WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) → ℝ :=
    fun α z ↦ (Ω : Set _).indicator (fun x ↦ pt.θ x *
      ((innerSL ℝ (chartFrame pt.e α)).compLpL 2 μΩ X) x) (pt.e.symm (fl.symm z)) *
      ((innerSL ℝ (e_H α)).compLpL 2 μH (W1p.gradient q_m)) z
  let g_shear : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) → ℝ := fun z ↦
    ⟪(Ω : Set _).indicator (fun x ↦ pt.θ x • pt.e.linearIsometryEquiv (X x))
        (pt.e.symm (fl.symm z)),
      shearGrad (_root_.gradient pt.psiLoc z.snd) (W1p.gradient q_m z) - W1p.gradient q_m z⟫_ℝ
  let g_cut : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) → ℝ := fun z ↦
    (Ω : Set _).indicator (fun x ↦ ⟪X x, _root_.gradient pt.θ x⟫_ℝ)
        (pt.e.symm (fl.symm z)) *
      W1p.value q_m z
  obtain ⟨hint_shear, hint_cut, hsh_bd, hcut_bd⟩ :=
    single_patch_pullback_shear_cut_bounds hk hη_s pt X q_m
  have hint_main : ∀ α, Integrable (g_main α) μH := fun α ↦
    (memLp_chart_theta_mul pt _).integrable_mul (Lp.memLp _)
  have hae_sum := single_patch_pullback_ae_sum pt X q_m F
    (fun y hyU ↦ indicator_of_mem hyU F_body)
  have hint1 : Integrable (fun z ↦ ∑ α : Option (Fin (d - 1)), g_main α z) μH :=
    integrable_finsetSum Finset.univ fun α _ ↦ hint_main α
  have hint12 : Integrable
      (fun z ↦ (∑ α : Option (Fin (d - 1)), g_main α z) + g_shear z) μH :=
    hint1.add hint_shear
  have h_int_eq : ∫ z in (H : Set _), (Ω : Set _).indicator F (pt.e.symm (fl.symm z)) =
      (∑ α : Option (Fin (d - 1)), ∫ z in (H : Set _), g_main α z) +
        (∫ z in (H : Set _), g_shear z) + ∫ z in (H : Set _), g_cut z := by
    rw [integral_congr_ae hae_sum]
    have ha1 : ∫ z, ((∑ α, g_main α z) + g_shear z) + g_cut z ∂μH =
        (∫ z, (∑ α, g_main α z) + g_shear z ∂μH) + ∫ z, g_cut z ∂μH :=
      integral_add hint12 hint_cut
    have ha2 : ∫ z, (∑ α, g_main α z) + g_shear z ∂μH =
        (∫ z, ∑ α, g_main α z ∂μH) + ∫ z, g_shear z ∂μH :=
      integral_add hint1 hint_shear
    rw [ha1, ha2, integral_finsetSum Finset.univ fun α _ ↦ hint_main α]
  have hsub_eq : ((∑ α, ∫ z in (H : Set _), g_main α z) + (∫ z in (H : Set _), g_shear z) +
        (∫ z in (H : Set _), g_cut z)) - (∑ α, ∫ z in (H : Set _), g_main α z) =
      (∫ z in (H : Set _), g_shear z) + ∫ z in (H : Set _), g_cut z := by ring
  change |⟪X, W1p.gradient _⟫_ℝ - ∑ α, ∫ z in (H : Set _), g_main α z| ≤ _
  rw [hpb, h_int_eq, hsub_eq]
  exact (abs_add_le _ _).trans (add_le_add hsh_bd hcut_bd)

private lemma norm_innerSL_compLpL_le {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [MeasurableSpace F]
    {μ : Measure F} {v : F} (hv : ‖v‖ = 1) (f : Lp F 2 μ) :
    ‖(innerSL ℝ v).compLpL 2 μ f‖ ≤ ‖f‖ := by
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [(innerSL ℝ v).coeFn_compLpL f] with x hx
  rw [hx, innerSL_apply_apply, Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans (by rw [hv, one_mul])

private lemma halfSpace_stokes_LHS_eq {d : ℕ}
    (v : Option (Fin (d - 1)) →
      Wkp (volume : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))))
        (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2 2)
    (q_m : W1p volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2) :
    let H := normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0
    let μH := (volume : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))).restrict
      (H : Set _)
    let e_H := halfSpaceBasis (EuclideanSpace.basisFun (Fin (d - 1)) ℝ)
    let ψ : Option (Fin (d - 1)) → Lp ℝ 2 μH :=
      fun α ↦ (innerSL ℝ (e_H α)).compLpL 2 μH (W1p.gradient q_m)
    halfSpaceStokesPairing v q_m =
      (∑ α : Option (Fin (d - 1)), ∑ β : Option (Fin (d - 1)),
          ⟪Wkp.value 0 (wkpLineDerivL (Ω := H) 0 (e_H β) (wkpLineDerivL (Ω := H) 1 (e_H β)
            (v α))), ψ α⟫_ℝ) -
        ∑ α : Option (Fin (d - 1)), ∑ β : Option (Fin (d - 1)),
          ⟪Wkp.value 0 (wkpLineDerivL (Ω := H) 0 (e_H α) (wkpLineDerivL (Ω := H) 1 (e_H β)
            (v β))), ψ α⟫_ℝ := by
  intro H μH e_H ψ
  change (∑ α : Option (Fin (d - 1)), ⟪∑ β : Option (Fin (d - 1)),
      Wkp.value 0 (wkpLineDerivL (Ω := H) 0 (e_H β) (wkpLineDerivL (Ω := H) 1 (e_H β)
        (v α))), ψ α⟫_ℝ) -
    ⟪W1p.gradient (∑ β : Option (Fin (d - 1)),
        Wkp.firstOrder 0 (wkpLineDerivL (Ω := H) 1 (e_H β) (v β))),
      W1p.gradient q_m⟫_ℝ = _
  rw [halfSpace_grad_div_inner_eq (EuclideanSpace.basisFun (Fin (d - 1)) ℝ) v q_m]
  have hsum_in : (∑ α : Option (Fin (d - 1)), ⟪∑ β : Option (Fin (d - 1)),
        Wkp.value 0 (wkpLineDerivL (Ω := H) 0 (e_H β) (wkpLineDerivL (Ω := H) 1 (e_H β)
          (v α))), ψ α⟫_ℝ) =
      ∑ α : Option (Fin (d - 1)), ∑ β : Option (Fin (d - 1)),
        ⟪Wkp.value 0 (wkpLineDerivL (Ω := H) 0 (e_H β) (wkpLineDerivL (Ω := H) 1 (e_H β)
          (v α))), ψ α⟫_ℝ :=
    Finset.sum_congr rfl fun α _ ↦ sum_inner _ _ _
  rw [hsum_in]

private lemma single_patch_divGrad_pullback_eq {d k : ℕ} {η_s : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (pt : SmallSlopeChartPatch d k η_s Ω)
    (u : SobolevHkVec Ω 2)
    (ψ : Lp ℝ 2 (volume.restrict
      (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _)))
    (α : Option (Fin (d - 1))) :
    let H := normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0
    let μΩ := (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (Ω : Set _)
    let fl := graphFlattening pt.psiLoc pt.hchart.lipschitzWith.continuous
    ∫ z in (H : Set _), (Ω : Set _).indicator (fun x ↦ pt.θ x *
        ((innerSL ℝ (chartFrame pt.e α)).compLpL 2 μΩ (divGradSubLaplacianL u)) x)
      (pt.e.symm (fl.symm z)) * ψ z =
      (∑ β : Option (Fin (d - 1)), ∫ z in (H : Set _), (Ω : Set _).indicator
        (fun x ↦ pt.θ x * Wkp.value 0 (wkpLineDerivL (Ω := Ω) 0 (chartFrame pt.e β)
          (wkpLineDerivL (Ω := Ω) 1 (chartFrame pt.e β) (rotCompL pt.e α u))) x)
        (pt.e.symm (fl.symm z)) * ψ z) -
      (∑ β : Option (Fin (d - 1)), ∫ z in (H : Set _), (Ω : Set _).indicator
        (fun x ↦ pt.θ x * Wkp.value 0 (wkpLineDerivL (Ω := Ω) 0 (chartFrame pt.e α)
          (wkpLineDerivL (Ω := Ω) 1 (chartFrame pt.e β) (rotCompL pt.e β u))) x)
        (pt.e.symm (fl.symm z)) * ψ z) := by
  intro H μΩ fl
  have hgd : W1p.gradientL (wkpCastLEL (le_refl 1) (sobolevDivHkL (Ω := Ω) 1 u)) =
      W1p.gradient (Wkp.firstOrder 0
        (wkpCastLEL (le_refl 1) (sobolevDivHkL (Ω := Ω) 1 u))) := by
    have heq : (wkpCastLEL (le_refl 1) (sobolevDivHkL (Ω := Ω) 1 u) : W1p volume Ω 2) =
        Wkp.firstOrder 0 (wkpCastLEL (le_refl 1) (sobolevDivHkL (Ω := Ω) 1 u)) :=
      (Wkp.firstOrder_zero _).symm
    calc W1p.gradientL (wkpCastLEL (le_refl 1) (sobolevDivHkL (Ω := Ω) 1 u))
        = W1p.gradientL (Wkp.firstOrder 0
            (wkpCastLEL (le_refl 1) (sobolevDivHkL (Ω := Ω) 1 u))) :=
          congrArg (W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)) heq
      _ = W1p.gradient (Wkp.firstOrder 0
            (wkpCastLEL (le_refl 1) (sobolevDivHkL (Ω := Ω) 1 u))) :=
          W1p.gradientL_apply _
  rw [divGradSubLaplacianL_apply,
    ((innerSL ℝ (chartFrame pt.e α)).compLpL 2 μΩ).map_sub,
    setIntegral_theta_sub_mul pt _ _ ψ,
    hgd, innerSL_chartFrame_vecRealLaplacianL, innerSL_chartFrame_grad_div,
    setIntegral_theta_sum_mul pt _ ψ, setIntegral_theta_sum_mul pt _ ψ]

private lemma single_patch_secondDeriv_double_sum_le {d k : ℕ} {η_s : ℝ}
    (hd : 0 < d) (hk : 2 ≤ k) (hη_s : 0 < η_s)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (pt : SmallSlopeChartPatch d k η_s Ω)
    {θ_fl : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) → ℝ}
    (hθ_fl_eq : θ_fl = fun z ↦
      pt.θ (pt.e.symm ((graphFlattening pt.psiLoc pt.hchart.lipschitzWith.continuous).symm z)))
    (hθ_fl_2 : IsBoundedContDiff 2 θ_fl) {C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    (u : SobolevHkVec Ω 2)
    (u_fl : Option (Fin (d - 1)) → Wkp volume
      (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2 2)
    (hu_fl_ae : ∀ γ, ∀ᵐ z ∂volume.restrict
        (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _),
      Wkp.value 2 (u_fl γ) z = (Ω : Set _).indicator
        (fun x ↦ pt.η₂ x * Wkp.value 2 (rotCompL pt.e γ u) x)
        (pt.e.symm
          ((graphFlattening pt.psiLoc pt.hchart.lipschitzWith.continuous).symm z)))
    (hu_fl_bd : ∀ γ, ‖Wkp.firstOrder 1 (u_fl γ)‖ ≤
      C₁ * ‖sobolevGradL (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) u)‖)
    (q_m : W1p volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2)
    {q_grad : ℝ} (hq_grad : ‖W1p.gradient q_m‖ ≤ q_grad)
    (idx₁ idx₂ who : Option (Fin (d - 1)) → Option (Fin (d - 1)) → Option (Fin (d - 1))) :
    let H := normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0
    let μH := (volume : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))).restrict
      (H : Set _)
    let fl := graphFlattening pt.psiLoc pt.hchart.lipschitzWith.continuous
    let e_H := halfSpaceBasis (EuclideanSpace.basisFun (Fin (d - 1)) ℝ)
    let C_lo := (secondDeriv_patch_error_bound hk hη_s pt hθ_fl_eq hθ_fl_2).choose
    let ψ : Option (Fin (d - 1)) → Lp ℝ 2 μH :=
      fun α ↦ (innerSL ℝ (e_H α)).compLpL 2 μH (W1p.gradient q_m)
    let u_tilde : Option (Fin (d - 1)) → Wkp volume H 2 2 :=
      fun γ ↦ wkpBoundedSMulL (Ω := H) 2 hθ_fl_2 (u_fl γ)
    let A_hess := Real.sqrt (∑ i : Fin d,
      ∫ x in (Ω : Set _), pt.θ x ^ 2 * ‖Wkp.iteratedGradient 1 (u i) x‖ ^ 2)
    let G_grad := ‖sobolevGradL (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) u)‖
    |∑ α : Option (Fin (d - 1)), ∑ β : Option (Fin (d - 1)),
      ((∫ z in (H : Set _), (Ω : Set _).indicator (fun x ↦ pt.θ x *
          Wkp.value 0 (wkpLineDerivL (Ω := Ω) 0 (chartFrame pt.e (idx₁ α β))
            (wkpLineDerivL (Ω := Ω) 1 (chartFrame pt.e (idx₂ α β))
              (rotCompL pt.e (who α β) u))) x)
          (pt.e.symm (fl.symm z)) * ψ α z) -
        ⟪Wkp.value 0 (wkpLineDerivL (Ω := H) 0 (e_H (idx₁ α β))
          (wkpLineDerivL (Ω := H) 1 (e_H (idx₂ α β)) (u_tilde (who α β)))),
          ψ α⟫_ℝ)| ≤
      d ^ 2 * (η_s * (2 + η_s) * A_hess + C_lo * C₁ * G_grad) * q_grad := by
  intro H μH fl e_H C_lo ψ u_tilde A_hess G_grad
  have hC_lo : 0 ≤ C_lo :=
    (secondDeriv_patch_error_bound hk hη_s pt hθ_fl_eq hθ_fl_2).choose_spec.1
  have hsec := (secondDeriv_patch_error_bound hk hη_s pt hθ_fl_eq hθ_fl_2).choose_spec.2
  have hψ_le : ∀ α, ‖ψ α‖ ≤ q_grad := fun α ↦
    (norm_innerSL_compLpL_le (e_H.orthonormal.1 α) _).trans hq_grad
  have hcard : (Fintype.card (Option (Fin (d - 1))) : ℝ) = d := by
    simp only [Fintype.card_option, Fintype.card_fin]; exact_mod_cast Nat.sub_add_cancel hd
  have hterm : ∀ α β,
      |(∫ z in (H : Set _), (Ω : Set _).indicator (fun x ↦ pt.θ x *
          Wkp.value 0 (wkpLineDerivL (Ω := Ω) 0 (chartFrame pt.e (idx₁ α β))
            (wkpLineDerivL (Ω := Ω) 1 (chartFrame pt.e (idx₂ α β))
              (rotCompL pt.e (who α β) u))) x)
          (pt.e.symm (fl.symm z)) * ψ α z) -
        ⟪Wkp.value 0 (wkpLineDerivL (Ω := H) 0 (e_H (idx₁ α β))
          (wkpLineDerivL (Ω := H) 1 (e_H (idx₂ α β)) (u_tilde (who α β)))),
          ψ α⟫_ℝ| ≤
        (η_s * (2 + η_s) * A_hess + C_lo * C₁ * G_grad) * q_grad := fun α β ↦ by
    rw [abs_sub_comm]
    refine (hsec (rotCompL pt.e (who α β) u) (u_fl (who α β)) (hu_fl_ae (who α β))
      (idx₁ α β) (idx₂ α β) (ψ α)).trans ?_
    exact mul_le_mul (add_le_add
      (mul_le_mul_of_nonneg_left (sqrt_integral_theta_rotCompL_le pt u (who α β)) (by positivity))
      ((mul_le_mul_of_nonneg_left (hu_fl_bd (who α β)) hC_lo).trans_eq (mul_assoc _ _ _).symm))
      (hψ_le α) (norm_nonneg _) (by positivity)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun α _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun β _ ↦ hterm α β)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← mul_assoc, hcard]
  ring

private lemma single_patch_secondDeriv_discrepancy {d k : ℕ} {η_s : ℝ}
    (hd : 0 < d) (hk : 2 ≤ k) (hη_s : 0 < η_s)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (pt : SmallSlopeChartPatch d k η_s Ω)
    {θ_fl : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) → ℝ}
    (hθ_fl_eq : θ_fl = fun z ↦
      pt.θ (pt.e.symm ((graphFlattening pt.psiLoc pt.hchart.lipschitzWith.continuous).symm z)))
    (hθ_fl_2 : IsBoundedContDiff 2 θ_fl) {C₁ : ℝ} (hC₁ : 0 ≤ C₁) :
    ∃ C_lo : ℝ, 0 ≤ C_lo ∧
      ∀ (u : SobolevHkVec Ω 2)
        (u_fl : Option (Fin (d - 1)) → Wkp volume
          (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2 2),
        (∀ γ, ∀ᵐ z ∂volume.restrict
            (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _),
          Wkp.value 2 (u_fl γ) z = (Ω : Set _).indicator
            (fun x ↦ pt.η₂ x * Wkp.value 2 (rotCompL pt.e γ u) x)
            (pt.e.symm ((graphFlattening pt.psiLoc pt.hchart.lipschitzWith.continuous).symm z))) →
        (∀ γ, ‖Wkp.firstOrder 1 (u_fl γ)‖ ≤
          C₁ * ‖sobolevGradL (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) u)‖) →
        ∀ (q_m : W1p volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2)
          {q_grad : ℝ}, ‖W1p.gradient q_m‖ ≤ q_grad →
        |patchPullbackMain pt (divGradSubLaplacianL u) q_m -
            halfSpaceStokesPairing
              (fun γ ↦ wkpBoundedSMulL
                (Ω := normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0)
                2 hθ_fl_2 (u_fl γ)) q_m| ≤
          2 * (d : ℝ) ^ 2 *
            (η_s * (2 + η_s) *
                Real.sqrt (∑ i : Fin d,
                  ∫ x in (Ω : Set _), pt.θ x ^ 2 * ‖Wkp.iteratedGradient 1 (u i) x‖ ^ 2) +
              C_lo * C₁ * ‖sobolevGradL (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) u)‖) *
            q_grad := by
  let C_lo := (secondDeriv_patch_error_bound hk hη_s pt hθ_fl_eq hθ_fl_2).choose
  have hC_lo : 0 ≤ C_lo :=
    (secondDeriv_patch_error_bound hk hη_s pt hθ_fl_eq hθ_fl_2).choose_spec.1
  refine ⟨C_lo, hC_lo, fun u u_fl hu_fl_ae hu_fl_bd q_m q_grad hq_grad ↦ ?_⟩
  let H := normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0
  let μΩ := (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (Ω : Set _)
  let μH :=
    (volume : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))).restrict (H : Set _)
  let fl := graphFlattening pt.psiLoc pt.hchart.lipschitzWith.continuous
  let e_H := halfSpaceBasis (EuclideanSpace.basisFun (Fin (d - 1)) ℝ)
  let u_tilde : Option (Fin (d - 1)) → Wkp volume H 2 2 :=
    fun γ ↦ wkpBoundedSMulL (Ω := H) 2 hθ_fl_2 (u_fl γ)
  let ψ : Option (Fin (d - 1)) → Lp ℝ 2 μH :=
    fun α ↦ (innerSL ℝ (e_H α)).compLpL 2 μH (W1p.gradient q_m)
  have hpb_rw : ∀ α : Option (Fin (d - 1)),
      ∫ z in (H : Set _), (Ω : Set _).indicator (fun x ↦ pt.θ x *
          ((innerSL ℝ (chartFrame pt.e α)).compLpL 2 μΩ (divGradSubLaplacianL u)) x)
        (pt.e.symm (fl.symm z)) * ψ α z =
        (∑ β : Option (Fin (d - 1)), ∫ z in (H : Set _), (Ω : Set _).indicator
          (fun x ↦ pt.θ x * Wkp.value 0 (wkpLineDerivL (Ω := Ω) 0 (chartFrame pt.e β)
            (wkpLineDerivL (Ω := Ω) 1 (chartFrame pt.e β) (rotCompL pt.e α u))) x)
          (pt.e.symm (fl.symm z)) * ψ α z) -
        (∑ β : Option (Fin (d - 1)), ∫ z in (H : Set _), (Ω : Set _).indicator
          (fun x ↦ pt.θ x * Wkp.value 0 (wkpLineDerivL (Ω := Ω) 0 (chartFrame pt.e α)
            (wkpLineDerivL (Ω := Ω) 1 (chartFrame pt.e β) (rotCompL pt.e β u))) x)
          (pt.e.symm (fl.symm z)) * ψ α z) :=
    fun α ↦ single_patch_divGrad_pullback_eq pt u (ψ α) α
  have hL_rw := halfSpace_stokes_LHS_eq u_tilde q_m
  have ht1 := single_patch_secondDeriv_double_sum_le hd hk hη_s pt hθ_fl_eq hθ_fl_2 hC₁ u u_fl
    hu_fl_ae hu_fl_bd q_m hq_grad (fun _ β ↦ β) (fun _ β ↦ β) (fun α _ ↦ α)
  have ht2 := single_patch_secondDeriv_double_sum_le hd hk hη_s pt hθ_fl_eq hθ_fl_2 hC₁ u u_fl
    hu_fl_ae hu_fl_bd q_m hq_grad (fun α _ ↦ α) (fun _ β ↦ β) (fun _ β ↦ β)
  have hdiff : ∀ (a b c d : Option (Fin (d - 1)) → Option (Fin (d - 1)) → ℝ) {B : ℝ},
      |∑ α, ∑ β, (a α β - c α β)| ≤ B →
      |∑ α, ∑ β, (b α β - d α β)| ≤ B →
      |((∑ α, ((∑ β, a α β) - ∑ β, b α β)) -
        ((∑ α, ∑ β, c α β) - ∑ α, ∑ β, d α β))| ≤ 2 * B :=
    fun a b c d {B} h1 h2 ↦ by
      have h1' : (∑ α, ∑ β, a α β) - ∑ α, ∑ β, c α β =
          ∑ α, ∑ β, (a α β - c α β) := by
        simp_rw [← Finset.sum_sub_distrib]
      have h2' : (∑ α, ∑ β, b α β) - ∑ α, ∑ β, d α β =
          ∑ α, ∑ β, (b α β - d α β) := by
        simp_rw [← Finset.sum_sub_distrib]
      rw [Finset.sum_sub_distrib,
        show ∀ x y z w : ℝ, (x - y) - (z - w) = (x - z) - (y - w) from fun _ _ _ _ ↦ by ring,
        h1', h2']
      calc |(∑ α, ∑ β, (a α β - c α β)) - (∑ α, ∑ β, (b α β - d α β))|
          ≤ |∑ α, ∑ β, (a α β - c α β)| +
            |∑ α, ∑ β, (b α β - d α β)| := abs_sub _ _
        _ ≤ B + B := add_le_add h1 h2
        _ = 2 * B := by ring
  change |(∑ α, ∫ z in (H : Set _), (Ω : Set _).indicator (fun x ↦ pt.θ x *
      ((innerSL ℝ (chartFrame pt.e α)).compLpL 2 μΩ (divGradSubLaplacianL u)) x)
      (pt.e.symm (fl.symm z)) * ψ α z) - halfSpaceStokesPairing u_tilde q_m| ≤ _
  rw [Finset.sum_congr rfl fun α _ ↦ hpb_rw α, hL_rw]
  exact (hdiff _ _ _ _ ht1 ht2).trans_eq (by ring)

private lemma halfSpace_stokes_pairing_bound_patch {d : ℕ}
    (u_tilde : Option (Fin (d - 1)) →
      Wkp (volume : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))))
        (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2 2)
    {A_lap_err K_Δ G_grad C₁ : ℝ} (hA : 0 ≤ A_lap_err) (hK : 0 ≤ K_Δ)
    (hG : 0 ≤ G_grad) (hC₁ : 0 ≤ C₁)
    (hu_w1p0 : ∀ γ, Wkp.firstOrder 1 (u_tilde γ) ∈
      w1p0Submodule volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2)
    (hu_bd : ∀ γ, ‖Wkp.firstOrder 1 (u_tilde γ)‖ ≤ C₁ * G_grad)
    (hlap : Real.sqrt (∑ i : Fin (d - 1), ‖∑ β : Option (Fin (d - 1)), Wkp.value 0
        (wkpLineDerivL (Ω := normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 0
          (halfSpaceBasis (EuclideanSpace.basisFun (Fin (d - 1)) ℝ) β)
          (wkpLineDerivL (Ω := normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 1
            (halfSpaceBasis (EuclideanSpace.basisFun (Fin (d - 1)) ℝ) β)
            (u_tilde (some i))))‖ ^ 2) ≤
      A_lap_err + K_Δ * G_grad)
    (q q₀ q_perp : W1p (volume : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))))
      (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2)
    (hq₀ : q₀ ∈ w1p0Submodule volume
      (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2)
    (hq_sum : q = q₀ + q_perp)
    (horth : ∀ ψ ∈ w1p0Submodule volume
        (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2,
      1 ^ 2 * ⟪W1p.value q_perp, W1p.value ψ⟫_ℝ +
        ⟪W1p.gradient q_perp, W1p.gradient ψ⟫_ℝ = 0)
    (htan : ∫ z in (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 :
        Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))),
      ‖(W1p.gradient q_perp z).snd‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖W1p.gradient q_perp‖ ^ 2)
    (hqp_le : ‖W1p.value q_perp‖ ^ 2 + ‖W1p.gradient q_perp‖ ^ 2 ≤
      ‖W1p.value q‖ ^ 2 + ‖W1p.gradient q‖ ^ 2) :
    |halfSpaceStokesPairing u_tilde q| ≤
      ((1 / Real.sqrt 2) * A_lap_err +
        ((1 / Real.sqrt 2) * K_Δ + (Fintype.card (Fin (d - 1)) : ℝ) * C₁) * G_grad) *
        (‖W1p.gradient q‖ + ‖W1p.value q‖) :=
  halfSpace_stokes_pairing_bound (EuclideanSpace.basisFun (Fin (d - 1)) ℝ) u_tilde
    hA hK hG hC₁ hu_w1p0 hu_bd hlap q q₀ q_perp hq₀ hq_sum horth htan hqp_le

private lemma single_patch_commutator_combine
    {d : ℕ} {η_s C₁ C_lo K_Δ mθ A_lap A_hess A_dgl P_val G_grad q_grad
      qm_grad qm_val P_inner P_pb L_H : ℝ}
    (hη_s : 0 < η_s) (hη_s_le : η_s ≤ 1) (hC₁ : 0 ≤ C₁) (hC_lo : 0 ≤ C_lo)
    (hK_Δ : 0 ≤ K_Δ) (hmθ : 0 ≤ mθ)
    (hA_lap : 0 ≤ A_lap) (hA_hess : 0 ≤ A_hess) (hA_dgl : 0 ≤ A_dgl)
    (hG_grad : 0 ≤ G_grad) (hq_grad : 0 ≤ q_grad) (hP_val : 0 ≤ P_val)
    (hqm_grad_nn : 0 ≤ qm_grad) (hqm_val_nn : 0 ≤ qm_val)
    (hqm_grad_le : qm_grad ≤ q_grad) (hqm_val_le : qm_val ≤ P_val)
    (hpb : |P_inner - P_pb| ≤ η_s * A_dgl * qm_grad + mθ * qm_val)
    (hdisc : |P_pb - L_H| ≤
      2 * (d : ℝ) ^ 2 * (η_s * (2 + η_s) * A_hess + C_lo * C₁ * G_grad) * q_grad)
    (hL_bd : |L_H| ≤
      ((1 / Real.sqrt 2) * (A_lap + Real.sqrt d * d * (η_s * (2 + η_s)) * A_hess) +
        ((1 / Real.sqrt 2) * K_Δ + (Fintype.card (Fin (d - 1)) : ℝ) * C₁) * G_grad) *
        (qm_grad + qm_val)) :
    |P_inner| ≤
      (1 / Real.sqrt 2 * A_lap +
        η_s * (3 * (Real.sqrt d * d / Real.sqrt 2 + 2 * d ^ 2) * A_hess + A_dgl)) * q_grad +
      (1 / Real.sqrt 2 * A_lap + 3 * Real.sqrt d * d * η_s / Real.sqrt 2 * A_hess + mθ) * P_val +
      (2 * d ^ 2 * (C_lo * C₁) + ((1 / Real.sqrt 2) * K_Δ + d * C₁)) * G_grad *
        (q_grad + P_val) := by
  have htri : |P_inner| ≤
      (η_s * A_dgl * qm_grad + mθ * qm_val) +
      2 * d ^ 2 * (η_s * (2 + η_s) * A_hess + C_lo * C₁ * G_grad) * q_grad +
      ((1 / Real.sqrt 2) * (A_lap + Real.sqrt d * d * (η_s * (2 + η_s)) * A_hess) +
        ((1 / Real.sqrt 2) * K_Δ + (Fintype.card (Fin (d - 1)) : ℝ) * C₁) * G_grad) *
        (qm_grad + qm_val) := by
    calc |P_inner|
        = |(P_inner - P_pb) + (P_pb - L_H) + L_H| := by congr 1; ring
      _ ≤ |P_inner - P_pb| + |P_pb - L_H| + |L_H| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ _ := add_le_add (add_le_add hpb hdisc) hL_bd
  have h1 : η_s * A_dgl * qm_grad ≤ η_s * A_dgl * q_grad :=
    mul_le_mul_of_nonneg_left hqm_grad_le (by positivity)
  have h2 : mθ * qm_val ≤ mθ * P_val :=
    mul_le_mul_of_nonneg_left hqm_val_le hmθ
  have h4 : (Fintype.card (Fin (d - 1)) : ℝ) ≤ d := by
    rw [Fintype.card_fin]; exact_mod_cast Nat.sub_le d 1
  have h5 : η_s * (2 + η_s) ≤ 3 * η_s := by nlinarith
  have h6 : ((1 / Real.sqrt 2) * (A_lap + Real.sqrt d * d * (η_s * (2 + η_s)) * A_hess) +
        ((1 / Real.sqrt 2) * K_Δ + (Fintype.card (Fin (d - 1)) : ℝ) * C₁) * G_grad) *
        (qm_grad + qm_val) ≤
      ((1 / Real.sqrt 2) * (A_lap + Real.sqrt d * d * (3 * η_s) * A_hess) +
        ((1 / Real.sqrt 2) * K_Δ + d * C₁) * G_grad) * (q_grad + P_val) := by
    refine mul_le_mul ?_ (add_le_add hqm_grad_le hqm_val_le)
      (add_nonneg hqm_grad_nn hqm_val_nn) (by positivity)
    exact add_le_add
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h5 (by positivity)) hA_hess)) (by positivity))
      (mul_le_mul_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_right h4 hC₁))
        hG_grad)
  have h7 : 2 * (d : ℝ) ^ 2 * (η_s * (2 + η_s) * A_hess + C_lo * C₁ * G_grad) * q_grad ≤
      2 * (d : ℝ) ^ 2 * (3 * η_s * A_hess + C_lo * C₁ * G_grad) * q_grad :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_right h5 hA_hess) le_rfl) (by positivity)) hq_grad
  have h_reorg : (η_s * A_dgl * q_grad + mθ * P_val) +
      2 * (d : ℝ) ^ 2 * (3 * η_s * A_hess + C_lo * C₁ * G_grad) * q_grad +
      ((1 / Real.sqrt 2) * (A_lap + Real.sqrt d * d * (3 * η_s) * A_hess) +
        ((1 / Real.sqrt 2) * K_Δ + d * C₁) * G_grad) * (q_grad + P_val) ≤
      (1 / Real.sqrt 2 * A_lap +
        η_s * (3 * (Real.sqrt d * d / Real.sqrt 2 + 2 * d ^ 2) * A_hess + A_dgl)) * q_grad +
      (1 / Real.sqrt 2 * A_lap + 3 * Real.sqrt d * d * η_s / Real.sqrt 2 * A_hess + mθ) * P_val +
      (2 * d ^ 2 * (C_lo * C₁) + ((1 / Real.sqrt 2) * K_Δ + d * C₁)) * G_grad *
        (q_grad + P_val) := by
    calc (η_s * A_dgl * q_grad + mθ * P_val) +
          2 * (d : ℝ) ^ 2 * (3 * η_s * A_hess + C_lo * C₁ * G_grad) * q_grad +
          ((1 / Real.sqrt 2) * (A_lap + Real.sqrt d * d * (3 * η_s) * A_hess) +
            ((1 / Real.sqrt 2) * K_Δ + d * C₁) * G_grad) * (q_grad + P_val)
        ≤ _ + 2 * (d : ℝ) ^ 2 * (C_lo * C₁) * G_grad * P_val :=
          le_add_of_nonneg_right (by positivity)
      _ = _ := by ring
  exact htri.trans ((add_le_add (add_le_add (add_le_add h1 h2) h7) h6).trans h_reorg)

private lemma single_patch_pullback_sq_decomp {d k : ℕ} {η_s : ℝ} (hk : 2 ≤ k)
    (hη_s : 0 < η_s)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (pt : SmallSlopeChartPatch d k η_s Ω)
    (X : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (p_s : W1p volume Ω 2) :
    let hθ_bcd : IsBoundedContDiff 1 pt.θ :=
      IsBoundedContDiff.of_hasCompactSupport (pt.hθ_cd.of_le (by simp)) pt.hθ_cpt
    let q_θ := w1pBoundedSMulL (Ω := Ω) hθ_bcd (w1pBoundedSMulL (Ω := Ω) hθ_bcd p_s)
    let q_m := chartForwardLocalizeL pt.hchart pt.θ pt.hθ_cd pt.hM_θ pt.hθ_bd pt.hθ_grad
      pt.hθ_supp_cyl p_s
    |⟪X, W1p.gradient q_θ⟫_ℝ - patchPullbackMain pt X q_m| ≤
      η_s * Real.sqrt (∫ x in (Ω : Set _), pt.θ x ^ 2 * ‖X x‖ ^ 2) *
          ‖W1p.gradient q_m‖ +
        pt.mTheta * ‖X‖ * ‖W1p.value q_m‖ := by
  intro hθ_bcd q_θ q_m
  have h0 := single_patch_pullback_decomp hk hη_s pt X q_m
  have hq : chartPullbackTestL pt.hchart pt.θ pt.hθ_cd pt.hM_θ pt.hθ_bd pt.hθ_grad
      pt.hθ_supp_cyl q_m = q_θ :=
    chartPullbackTestL_chartForwardLocalizeL_eq pt p_s
  rw [hq] at h0
  exact h0

private lemma single_patch_commutator_bound_aux {d k : ℕ} {η_s : ℝ}
    (hk : 2 ≤ k) (hη_s : 0 < η_s) (hη_s_le : η_s ≤ 1)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (pt : SmallSlopeChartPatch d k η_s Ω)
    (hθ_bcd : IsBoundedContDiff 1 pt.θ)
    {θ_fl : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) → ℝ}
    (hθ_fl_2 : IsBoundedContDiff 2 θ_fl)
    {C₁ C_pt K_Δ C_lo : ℝ} (hC₁ : 0 ≤ C₁) (hC_pt : 0 ≤ C_pt)
    (hK_Δ : 0 ≤ K_Δ) (hC_lo : 0 ≤ C_lo)
    (u : SobolevHkVec Ω 2) (p_s : W1p volume Ω 2)
    (u_fl : Option (Fin (d - 1)) → Wkp volume
      (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2 2)
    (hu_tilde_w1p0 : ∀ γ, Wkp.firstOrder 1
        (wkpBoundedSMulL (Ω := normalHalfSpace 0) 2 hθ_fl_2 (u_fl γ)) ∈
      w1p0Submodule volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2)
    (hu_tilde_bd : ∀ γ, ‖Wkp.firstOrder 1
        (wkpBoundedSMulL (Ω := normalHalfSpace 0) 2 hθ_fl_2 (u_fl γ))‖ ≤
      C₁ * ‖sobolevGradL (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) u)‖)
    (q₀ q_m_perp : W1p volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2)
    (hq₀_w1p0 : q₀ ∈ w1p0Submodule volume
      (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2)
    (hqm_sum : chartForwardLocalizeL pt.hchart pt.θ pt.hθ_cd pt.hM_θ pt.hθ_bd pt.hθ_grad
        pt.hθ_supp_cyl p_s = q₀ + q_m_perp)
    (horth : ∀ ψ ∈ w1p0Submodule volume
        (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2,
      1 ^ 2 * ⟪W1p.value q_m_perp, W1p.value ψ⟫_ℝ +
        ⟪W1p.gradient q_m_perp, W1p.gradient ψ⟫_ℝ = 0)
    (hqp_le : ‖W1p.value q_m_perp‖ ^ 2 + ‖W1p.gradient q_m_perp‖ ^ 2 ≤
      ‖W1p.value (chartForwardLocalizeL pt.hchart pt.θ pt.hθ_cd pt.hM_θ pt.hθ_bd pt.hθ_grad
        pt.hθ_supp_cyl p_s)‖ ^ 2 +
      ‖W1p.gradient (chartForwardLocalizeL pt.hchart pt.θ pt.hθ_cd pt.hM_θ pt.hθ_bd
        pt.hθ_grad pt.hθ_supp_cyl p_s)‖ ^ 2)
    (htan : ∫ z in (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _),
      ‖(W1p.gradient q_m_perp z).snd‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖W1p.gradient q_m_perp‖ ^ 2)
    (hqm_val_sq : ‖W1p.value (chartForwardLocalizeL pt.hchart pt.θ pt.hθ_cd pt.hM_θ pt.hθ_bd
        pt.hθ_grad pt.hθ_supp_cyl p_s)‖ ^ 2 ≤
      ∫ x in (Ω : Set _), pt.θ x ^ 2 * |W1p.value p_s x| ^ 2)
    (hqm_grad_sq : ‖W1p.gradient (chartForwardLocalizeL pt.hchart pt.θ pt.hθ_cd pt.hM_θ
        pt.hθ_bd pt.hθ_grad pt.hθ_supp_cyl p_s)‖ ^ 2 ≤
      (1 + η_s) ^ 3 * (∫ x in (Ω : Set _), pt.θ x ^ 2 * ‖W1p.gradient p_s x‖ ^ 2) +
        C_pt * ‖W1p.value p_s‖ ^ 2)
    (hlap : Real.sqrt (∑ i : Fin (d - 1), ‖∑ β : Option (Fin (d - 1)), Wkp.value 0
        (wkpLineDerivL (Ω := normalHalfSpace 0) 0
          (halfSpaceBasis (EuclideanSpace.basisFun (Fin (d - 1)) ℝ) β)
          (wkpLineDerivL (Ω := normalHalfSpace 0) 1
            (halfSpaceBasis (EuclideanSpace.basisFun (Fin (d - 1)) ℝ) β)
            (wkpBoundedSMulL (Ω := normalHalfSpace 0) 2 hθ_fl_2 (u_fl (some i)))))‖ ^ 2) ≤
      (Real.sqrt (∫ x in (Ω : Set _), pt.θ x ^ 2 * ‖vecRealLaplacianL u x‖ ^ 2) +
        Real.sqrt d * d * (η_s * (2 + η_s)) * Real.sqrt (∑ i : Fin d,
          ∫ x in (Ω : Set _), pt.θ x ^ 2 * ‖Wkp.iteratedGradient 1 (u i) x‖ ^ 2)) +
        K_Δ * ‖sobolevGradL (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) u)‖)
    (hdisc_fn : ∀ {q_grad : ℝ}, ‖W1p.gradient (chartForwardLocalizeL pt.hchart pt.θ pt.hθ_cd
        pt.hM_θ pt.hθ_bd pt.hθ_grad pt.hθ_supp_cyl p_s)‖ ≤ q_grad →
      |patchPullbackMain pt (divGradSubLaplacianL u)
          (chartForwardLocalizeL pt.hchart pt.θ pt.hθ_cd pt.hM_θ pt.hθ_bd pt.hθ_grad
            pt.hθ_supp_cyl p_s) -
        halfSpaceStokesPairing (fun γ ↦ wkpBoundedSMulL
          (Ω := normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0)
          2 hθ_fl_2 (u_fl γ))
          (chartForwardLocalizeL pt.hchart pt.θ pt.hθ_cd pt.hM_θ pt.hθ_bd pt.hθ_grad
            pt.hθ_supp_cyl p_s)| ≤
      2 * (d : ℝ) ^ 2 *
        (η_s * (2 + η_s) * Real.sqrt (∑ i : Fin d,
            ∫ x in (Ω : Set _), pt.θ x ^ 2 * ‖Wkp.iteratedGradient 1 (u i) x‖ ^ 2) +
          C_lo * C₁ * ‖sobolevGradL (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) u)‖) *
        q_grad) :
    |⟪divGradSubLaplacianL u, W1p.gradient
        (w1pBoundedSMulL (Ω := Ω) hθ_bcd (w1pBoundedSMulL (Ω := Ω) hθ_bcd p_s))⟫_ℝ| ≤
      (1 / Real.sqrt 2 *
          Real.sqrt (∫ x in (Ω : Set _), pt.θ x ^ 2 * ‖vecRealLaplacianL u x‖ ^ 2) +
        η_s * (3 * (Real.sqrt d * d / Real.sqrt 2 + 2 * d ^ 2) *
            Real.sqrt (∑ i : Fin d,
              ∫ x in (Ω : Set _), pt.θ x ^ 2 * ‖Wkp.iteratedGradient 1 (u i) x‖ ^ 2) +
          Real.sqrt (∫ x in (Ω : Set _),
            pt.θ x ^ 2 * ‖divGradSubLaplacianL u x‖ ^ 2))) *
        Real.sqrt ((1 + η_s) ^ 3 *
          (Real.sqrt (∫ x in (Ω : Set _),
            pt.θ x ^ 2 * ‖W1p.gradient p_s x‖ ^ 2)) ^ 2 +
          C_pt * ‖W1p.value p_s‖ ^ 2) +
      (1 / Real.sqrt 2 *
          Real.sqrt (∫ x in (Ω : Set _), pt.θ x ^ 2 * ‖vecRealLaplacianL u x‖ ^ 2) +
        3 * Real.sqrt d * d * η_s / Real.sqrt 2 *
          Real.sqrt (∑ i : Fin d,
            ∫ x in (Ω : Set _), pt.θ x ^ 2 * ‖Wkp.iteratedGradient 1 (u i) x‖ ^ 2) +
        pt.mTheta * ‖divGradSubLaplacianL u‖) *
        Real.sqrt (∫ x in (Ω : Set _), pt.θ x ^ 2 * |W1p.value p_s x| ^ 2) +
      (2 * d ^ 2 * (C_lo * C₁) + ((1 / Real.sqrt 2) * K_Δ + d * C₁)) *
        ‖sobolevGradL (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) u)‖ *
        (Real.sqrt ((1 + η_s) ^ 3 *
            (Real.sqrt (∫ x in (Ω : Set _),
              pt.θ x ^ 2 * ‖W1p.gradient p_s x‖ ^ 2)) ^ 2 +
            C_pt * ‖W1p.value p_s‖ ^ 2) +
          Real.sqrt (∫ x in (Ω : Set _), pt.θ x ^ 2 * |W1p.value p_s x| ^ 2)) := by
  let q_θ := w1pBoundedSMulL (Ω := Ω) hθ_bcd (w1pBoundedSMulL (Ω := Ω) hθ_bcd p_s)
  let A_lap := Real.sqrt (∫ x in (Ω : Set _), pt.θ x ^ 2 * ‖vecRealLaplacianL u x‖ ^ 2)
  let A_hess := Real.sqrt (∑ i : Fin d,
    ∫ x in (Ω : Set _), pt.θ x ^ 2 * ‖Wkp.iteratedGradient 1 (u i) x‖ ^ 2)
  let A_dgl := Real.sqrt (∫ x in (Ω : Set _), pt.θ x ^ 2 * ‖divGradSubLaplacianL u x‖ ^ 2)
  let P_grad := Real.sqrt (∫ x in (Ω : Set _), pt.θ x ^ 2 * ‖W1p.gradient p_s x‖ ^ 2)
  let P_val := Real.sqrt (∫ x in (Ω : Set _), pt.θ x ^ 2 * |W1p.value p_s x| ^ 2)
  let G_grad := ‖sobolevGradL (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) u)‖
  let q_grad := Real.sqrt ((1 + η_s) ^ 3 * P_grad ^ 2 + C_pt * ‖W1p.value p_s‖ ^ 2)
  let q_m := chartForwardLocalizeL pt.hchart pt.θ pt.hθ_cd pt.hM_θ pt.hθ_bd pt.hθ_grad
    pt.hθ_supp_cyl p_s
  have hqm_val_le : ‖W1p.value q_m‖ ≤ P_val := by
    refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
    dsimp only [P_val]
    rw [Real.sq_sqrt (integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact hqm_val_sq
  have hqm_grad_le : ‖W1p.gradient q_m‖ ≤ q_grad := by
    refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
    dsimp only [q_grad, P_grad]
    rw [Real.sq_sqrt (by positivity),
      Real.sq_sqrt (integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact hqm_grad_sq
  have hpb := single_patch_pullback_sq_decomp hk hη_s pt (divGradSubLaplacianL u) p_s
  let u_tilde : Option (Fin (d - 1)) →
      Wkp volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2 2 :=
    fun γ ↦ wkpBoundedSMulL (Ω := normalHalfSpace 0) 2 hθ_fl_2 (u_fl γ)
  have hL_bd : |halfSpaceStokesPairing u_tilde q_m| ≤
      ((1 / Real.sqrt 2) * (A_lap + Real.sqrt d * d * (η_s * (2 + η_s)) * A_hess) +
        ((1 / Real.sqrt 2) * K_Δ + (Fintype.card (Fin (d - 1)) : ℝ) * C₁) * G_grad) *
        (‖W1p.gradient q_m‖ + ‖W1p.value q_m‖) :=
    halfSpace_stokes_pairing_bound_patch u_tilde
      (add_nonneg (Real.sqrt_nonneg _) (by positivity)) hK_Δ (norm_nonneg _) hC₁
      hu_tilde_w1p0 hu_tilde_bd hlap q_m q₀ q_m_perp
      hq₀_w1p0 hqm_sum horth htan hqp_le
  have hdisc := hdisc_fn hqm_grad_le
  exact single_patch_commutator_combine
    (A_lap := A_lap) (A_hess := A_hess) (A_dgl := A_dgl) (P_val := P_val)
    (G_grad := G_grad) (q_grad := q_grad)
    (qm_grad := ‖W1p.gradient q_m‖) (qm_val := ‖W1p.value q_m‖)
    (P_inner := ⟪divGradSubLaplacianL u, W1p.gradient q_θ⟫_ℝ)
    (P_pb := patchPullbackMain pt (divGradSubLaplacianL u) q_m)
    (L_H := halfSpaceStokesPairing u_tilde q_m)
    hη_s hη_s_le hC₁ hC_lo hK_Δ
    (mul_nonneg pt.hM_θ (norm_nonneg _)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _) (norm_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (norm_nonneg _) (norm_nonneg _) hqm_grad_le hqm_val_le hpb hdisc hL_bd

private structure SinglePatchCommData {d k : ℕ} {η_s : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (pt : SmallSlopeChartPatch d k η_s Ω) where
  θ_fl : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) → ℝ
  hθ_fl_eq : θ_fl = fun z ↦ pt.θ (pt.e.symm
    ((graphFlattening pt.psiLoc pt.hchart.lipschitzWith.continuous).symm z))
  hθ_fl_2 : IsBoundedContDiff 2 θ_fl
  M_fl : ℝ
  C₁ : ℝ
  C_pt : ℝ
  K_Δ : ℝ
  C_lo : ℝ
  hC₁ : 0 ≤ C₁
  hC_pt : 0 ≤ C_pt
  hK_Δ : 0 ≤ K_Δ
  hC_lo : 0 ≤ C_lo
  hu_fl_ex : ∀ (u : SobolevHkVec Ω 2), (∀ i : Fin d, HasZeroDirichletTrace (u i)) →
    ∃ u_fl : Option (Fin (d - 1)) → Wkp volume
        (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2 2,
      (∀ α, ∀ᵐ z ∂volume.restrict
          (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _),
        Wkp.value 2 (u_fl α) z = (Ω : Set _).indicator
          (fun x ↦ pt.η₂ x * Wkp.value 2 (rotCompL pt.e α u) x)
          (pt.e.symm ((graphFlattening pt.psiLoc
            pt.hchart.lipschitzWith.continuous).symm z))) ∧
      (∀ α, Wkp.firstOrder 1 (wkpBoundedSMulL (Ω := normalHalfSpace 0) 2 hθ_fl_2 (u_fl α)) ∈
        w1p0Submodule volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2) ∧
      (∀ α, ‖Wkp.firstOrder 1 (u_fl α)‖ ≤
        C₁ * ‖sobolevGradL (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) u)‖) ∧
      (∀ α, ‖Wkp.firstOrder 1
          (wkpBoundedSMulL (Ω := normalHalfSpace 0) 2 hθ_fl_2 (u_fl α))‖ ≤
        C₁ * ‖sobolevGradL (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) u)‖)
  hchart_q : ∀ (R : ℝ), 1 ≤ R → ∀ q : W1p volume Ω 2,
    let H := normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0
    let fl := graphFlattening pt.psiLoc pt.hchart.lipschitzWith.continuous
    let θ_fl' : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) → ℝ :=
      fun z ↦ pt.θ (pt.e.symm (fl.symm z))
    let q_m := chartForwardLocalizeL pt.hchart pt.θ pt.hθ_cd pt.hM_θ pt.hθ_bd pt.hθ_grad
      pt.hθ_supp_cyl q
    (∀ z, ‖_root_.gradient θ_fl' z‖ ≤ M_fl) ∧
    ‖W1p.value q_m‖ ^ 2 ≤ ∫ x in (Ω : Set _), pt.θ x ^ 2 * |W1p.value q x| ^ 2 ∧
    ‖W1p.gradient q_m‖ ^ 2 ≤
      (1 + η_s) ^ 3 * (∫ x in (Ω : Set _), pt.θ x ^ 2 * ‖W1p.gradient q x‖ ^ 2) +
        C_pt * ‖W1p.value q‖ ^ 2 ∧
    ∃ (q₀ q_perp : W1p volume H 2),
      q₀ ∈ w1p0Submodule volume H 2 ∧ q_m = q₀ + q_perp ∧
      (∀ ψ ∈ w1p0Submodule volume H 2,
        R ^ 2 * ⟪W1p.value q_perp, W1p.value ψ⟫_ℝ +
          ⟪W1p.gradient q_perp, W1p.gradient ψ⟫_ℝ = 0) ∧
      R ^ 2 * ‖W1p.value q_perp‖ ^ 2 + ‖W1p.gradient q_perp‖ ^ 2 ≤
        R ^ 2 * ‖W1p.value q_m‖ ^ 2 + ‖W1p.gradient q_m‖ ^ 2 ∧
      ∫ z in (H : Set _), ‖(W1p.gradient q_perp z).snd‖ ^ 2 ≤
        (1 / 2 : ℝ) * ‖W1p.gradient q_perp‖ ^ 2
  hlap_bd : ∀ (u : SobolevHkVec Ω 2)
      (u_fl : Option (Fin (d - 1)) → Wkp volume
        (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2 2),
    (∀ γ, ∀ᵐ z ∂(volume : Measure _).restrict
        (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _),
      Wkp.value 2 (u_fl γ) z = (Ω : Set _).indicator
        (fun x ↦ pt.η₂ x * Wkp.value 2 (rotCompL pt.e γ u) x)
        (pt.e.symm ((graphFlattening pt.psiLoc
          pt.hchart.lipschitzWith.continuous).symm z))) →
    (∀ γ, ‖Wkp.firstOrder 1 (u_fl γ)‖ ≤
      C₁ * ‖sobolevGradL (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) u)‖) →
    Real.sqrt (∑ i : Fin (d - 1),
      ‖∑ β : Option (Fin (d - 1)), Wkp.value 0
        (wkpLineDerivL (Ω := normalHalfSpace 0) 0
          (halfSpaceBasis (EuclideanSpace.basisFun (Fin (d - 1)) ℝ) β)
          (wkpLineDerivL (Ω := normalHalfSpace 0) 1
            (halfSpaceBasis (EuclideanSpace.basisFun (Fin (d - 1)) ℝ) β)
            (wkpBoundedSMulL (Ω := normalHalfSpace 0) 2 hθ_fl_2 (u_fl (some i)))))‖ ^ 2) ≤
      Real.sqrt (∫ x in (Ω : Set _), pt.θ x ^ 2 * ‖vecRealLaplacianL u x‖ ^ 2) +
      Real.sqrt d * d * (η_s * (2 + η_s)) * Real.sqrt (∑ i : Fin d,
        ∫ x in (Ω : Set _), pt.θ x ^ 2 * ‖Wkp.iteratedGradient 1 (u i) x‖ ^ 2) +
      K_Δ * ‖sobolevGradL (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) u)‖
  hdisc_fn : ∀ (u : SobolevHkVec Ω 2)
      (u_fl : Option (Fin (d - 1)) → Wkp volume
        (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2 2),
    (∀ γ, ∀ᵐ z ∂volume.restrict
        (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _),
      Wkp.value 2 (u_fl γ) z = (Ω : Set _).indicator
        (fun x ↦ pt.η₂ x * Wkp.value 2 (rotCompL pt.e γ u) x)
        (pt.e.symm ((graphFlattening pt.psiLoc
          pt.hchart.lipschitzWith.continuous).symm z))) →
    (∀ γ, ‖Wkp.firstOrder 1 (u_fl γ)‖ ≤
      C₁ * ‖sobolevGradL (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) u)‖) →
    ∀ (q_m : W1p volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2)
      {q_grad : ℝ}, ‖W1p.gradient q_m‖ ≤ q_grad →
    |patchPullbackMain pt (divGradSubLaplacianL u) q_m -
        halfSpaceStokesPairing
          (fun γ ↦ wkpBoundedSMulL
            (Ω := normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0)
            2 hθ_fl_2 (u_fl γ)) q_m| ≤
      2 * (d : ℝ) ^ 2 *
        (η_s * (2 + η_s) * Real.sqrt (∑ i : Fin d,
            ∫ x in (Ω : Set _), pt.θ x ^ 2 * ‖Wkp.iteratedGradient 1 (u i) x‖ ^ 2) +
          C_lo * C₁ * ‖sobolevGradL (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) u)‖) *
        q_grad

private lemma nonempty_singlePatchCommData {d k : ℕ} {η_s γ : ℝ}
    (hd : 0 < d) (hk : 2 ≤ k) (hη_s : 0 < η_s)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedCkHolderDomain k γ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (pt : SmallSlopeChartPatch d k η_s Ω) :
    Nonempty (SinglePatchCommData pt) := by
  have hψ_cd2 : ContDiff ℝ (0 + 2 : ℕ) pt.psiLoc := pt.hψ_cd.of_le (by exact_mod_cast hk)
  obtain ⟨θ_fl, hθ_fl_eq, hθ_fl_2⟩ :
      ∃ θ_fl : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) → ℝ,
        θ_fl = (fun z ↦ pt.θ (pt.e.symm
          ((graphFlattening pt.psiLoc pt.hchart.lipschitzWith.continuous).symm z))) ∧
        IsBoundedContDiff 2 θ_fl :=
    ⟨_, rfl, (isBoundedContDiff_chartCutoff hψ_cd2 pt.hθ_cd pt.hθ_supp_cyl).1⟩
  obtain ⟨C₁, hC₁, hu_fl_ex⟩ :=
    exists_patch_u_fl_and_firstOrder_bounds hd hk hΩ pt hθ_fl_eq hθ_fl_2
  obtain ⟨M_fl, C_pt, _, hC_pt, hchart_q⟩ := chart_pressure_gradient_L2_bound hk hη_s pt
  obtain ⟨K_Δ, hK_Δ, hlap_bd⟩ :=
    single_patch_halfSpace_laplacian_bound hd hk hη_s pt hθ_fl_eq hθ_fl_2 hC₁
  obtain ⟨C_lo, hC_lo, hdisc_fn⟩ :=
    single_patch_secondDeriv_discrepancy hd hk hη_s pt hθ_fl_eq hθ_fl_2 hC₁
  refine ⟨⟨θ_fl, hθ_fl_eq, hθ_fl_2, M_fl, C₁, C_pt, K_Δ, C_lo, hC₁, hC_pt, hK_Δ, hC_lo,
    hu_fl_ex, hchart_q, ?_, hdisc_fn⟩⟩
  · intro u u_fl hu_fl_ae hu_fl_bd
    have h := hlap_bd u u_fl hu_fl_ae hu_fl_bd
    dsimp only at h
    exact h

/-- **Single-patch localized Stokes pressure commutator bound**: on a small-slope $C^k$
chart patch `pt` (`k ≥ 2`, `0 < η_s ≤ 1`), bounds `|⟪Δ u - ∇(div u), ∇(θ² p_s)⟫|`
in terms of the `θ`-weighted Laplacian, Hessian, and pressure gradient norms with sharp
leading factor `1 / √2` and `O(η_s)` flattening error. -/
theorem single_patch_commutator_bound {d k : ℕ} {η_s γ : ℝ}
    (hd : 0 < d) (hk : 2 ≤ k) (hη_s : 0 < η_s) (hη_s_le : η_s ≤ 1)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedCkHolderDomain k γ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (pt : SmallSlopeChartPatch d k η_s Ω) :
    ∃ (C_pt K_loc : ℝ), 0 ≤ C_pt ∧ 0 ≤ K_loc ∧
      ∀ (u : SobolevHkVec Ω 2), (∀ i : Fin d, HasZeroDirichletTrace (u i)) →
        ∀ (p_s : W1p volume Ω 2),
          let hθ_bcd : IsBoundedContDiff 1 pt.θ :=
            IsBoundedContDiff.of_hasCompactSupport (pt.hθ_cd.of_le (by simp)) pt.hθ_cpt
          let q_θ := w1pBoundedSMulL (Ω := Ω) hθ_bcd (w1pBoundedSMulL (Ω := Ω) hθ_bcd p_s)
          let A_lap := Real.sqrt (∫ x in (Ω : Set _),
            pt.θ x ^ 2 * ‖vecRealLaplacianL u x‖ ^ 2)
          let A_hess := Real.sqrt (∑ i : Fin d,
            ∫ x in (Ω : Set _), pt.θ x ^ 2 * ‖Wkp.iteratedGradient 1 (u i) x‖ ^ 2)
          let A_dgl := Real.sqrt (∫ x in (Ω : Set _),
            pt.θ x ^ 2 * ‖divGradSubLaplacianL u x‖ ^ 2)
          let P_grad := Real.sqrt (∫ x in (Ω : Set _),
            pt.θ x ^ 2 * ‖W1p.gradient p_s x‖ ^ 2)
          let P_val := Real.sqrt (∫ x in (Ω : Set _), pt.θ x ^ 2 * |W1p.value p_s x| ^ 2)
          let G_grad := ‖sobolevGradL (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) u)‖
          let q_grad := Real.sqrt ((1 + η_s) ^ 3 * P_grad ^ 2 + C_pt * ‖W1p.value p_s‖ ^ 2)
          |⟪divGradSubLaplacianL u, W1p.gradient q_θ⟫_ℝ| ≤
            (1 / Real.sqrt 2 * A_lap +
              η_s * (3 * (Real.sqrt d * d / Real.sqrt 2 + 2 * d ^ 2) * A_hess + A_dgl)) *
              q_grad +
            (1 / Real.sqrt 2 * A_lap + 3 * Real.sqrt d * d * η_s / Real.sqrt 2 * A_hess +
              pt.mTheta * ‖divGradSubLaplacianL u‖) * P_val +
            K_loc * G_grad * (q_grad + P_val) := by
  obtain ⟨D⟩ := nonempty_singlePatchCommData hd hk hη_s hΩ pt
  have hC₁ : 0 ≤ D.C₁ := D.hC₁
  have hK_Δ : 0 ≤ D.K_Δ := D.hK_Δ
  have hC_lo : 0 ≤ D.C_lo := D.hC_lo
  refine ⟨D.C_pt, 2 * d ^ 2 * (D.C_lo * D.C₁) + ((1 / Real.sqrt 2) * D.K_Δ + d * D.C₁),
    D.hC_pt, by positivity, ?_⟩
  intro u hu_dir p_s hθ_bcd q_θ A_lap A_hess A_dgl P_grad P_val G_grad q_grad
  dsimp only [hθ_bcd, q_θ, A_lap, A_hess, A_dgl, P_grad, P_val, G_grad, q_grad]
  obtain ⟨u_fl, hu_fl_ae, hu_tilde_w1p0, hu_fl_bd, hu_tilde_bd⟩ := D.hu_fl_ex u hu_dir
  obtain ⟨_, hqm_val_sq, hqm_grad_sq, q₀, q_m_perp, hq₀_w1p0, hqm_sum, horth, hqp_le,
    htan⟩ := D.hchart_q 1 le_rfl p_s
  simp only [one_pow, one_mul] at hqp_le
  have hlap := D.hlap_bd u u_fl hu_fl_ae hu_fl_bd
  have hdisc := fun {q_grad : ℝ} hq ↦
    D.hdisc_fn u u_fl hu_fl_ae hu_fl_bd (chartForwardLocalizeL pt.hchart pt.θ pt.hθ_cd pt.hM_θ
      pt.hθ_bd pt.hθ_grad pt.hθ_supp_cyl p_s) (q_grad := q_grad) hq
  exact single_patch_commutator_bound_aux hk hη_s hη_s_le pt hθ_bcd D.hθ_fl_2 D.hC₁ D.hC_pt
    D.hK_Δ D.hC_lo u p_s u_fl hu_tilde_w1p0 hu_tilde_bd q₀ q_m_perp hq₀_w1p0 hqm_sum horth
    hqp_le htan hqm_val_sq hqm_grad_sq hlap hdisc

end SinglePatchCommutatorEstimate

end TauCeti.PDE
