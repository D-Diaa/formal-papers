/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.FisherInformation.Variational.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Infimum Characterization of Variational Fisher Information

This module proves the unconditional Artstein–Ball–Barthe–Naor `C¹` variational characterization
of marginal Fisher information along a unit vector `e : EuclideanSpace ℝ (Fin n)` for a strictly
positive `C²` probability density `w` with finite Fisher information and integrable Hessian:

- **Hilbert-Space Orthogonal Complement Analysis** (`InformationTheory`):
  An element `U ∈ L²(w dx)` orthogonal to `div(w q) / w` for all compactly supported `C¹`
  vector fields `q` with `⟪q x, e⟫ = 0` is invariant under translations in `H_e = (ℝ ∙ e)ᗮ`,
  hence factors a.e. as `g ⟪x, e⟫` and is orthogonal to the score discrepancy
  `h'(⟪x, e⟫) / h(⟪x, e⟫) - ∂_e w(x) / w(x)`. By `Kᗮᗮ = K.topologicalClosure` in `L²(w dx)`,
  the score discrepancy lies in the `L²(w dx)` closure of `{div(w q) / w}`.
- **Main Declarations**:
  - `InformationTheory.exists_contDiff_sliceDensity_fisherInfo_lt`: `C¹` approximation strictly
    within `J(h dt) + ε` for every `ε > 0`.
  - `InformationTheory.sliceVariationalEnergySet`,
    `InformationTheory.nonempty_sliceVariationalEnergySet`,
    `InformationTheory.bddBelow_sliceVariationalEnergySet`,
    `InformationTheory.toReal_locationFisherInfo_sliceDensity_eq_sInf`: real-valued `sInf`
    characterization guarded by explicit `Nonempty` and `BddBelow` witnesses.
  - `InformationTheory.locationFisherInfo_sliceDensity_eq_iInf`: extended-real `⨅` variational
    characterization over `C¹` vector fields satisfying `⟪p x, e⟫ = 1` and `∫ ‖p‖ w < ∞`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace Topology

namespace InformationTheory

section VariationalCharacterization

private lemma integrable_of_integral_eq_one_char {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : ∫ x, f x ∂μ = 1) : Integrable f μ := by
  by_contra hni; rw [integral_undef hni] at hf; exact zero_ne_one hf

private lemma integrable_fderiv_dir_char {n : ℕ} {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw_pos : ∀ x, 0 < w x) (hw_int : Integrable w volume)
    (hw_info : Integrable (fun x ↦ ‖∇ w x‖ ^ 2 / w x) volume)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) :
    Integrable (fun x ↦ fderiv ℝ w x e) volume := by
  have hf := integrable_norm_fderiv_of_fisherInfo hw_pos hw_int hw_info
  have hmeas : AEStronglyMeasurable (fun x ↦ fderiv ℝ w x e) volume :=
    ((ContinuousLinearMap.apply ℝ ℝ e).continuous.measurable.comp
      (measurable_fderiv ℝ w)).aestronglyMeasurable
  refine hf.mono' hmeas (ae_of_all _ fun x ↦ ?_)
  calc ‖fderiv ℝ w x e‖ ≤ ‖fderiv ℝ w x‖ * ‖e‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖fderiv ℝ w x‖ := by rw [he, mul_one]

private lemma volume_ac_withDensity_pos {n : ℕ} {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw_m : Measurable w) (hw_pos : ∀ x, 0 < w x) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))) ≪
      volume.withDensity (fun x ↦ ENNReal.ofReal (w x)) := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hws ↦ ?_
  rw [withDensity_apply _ hs, setLIntegral_eq_zero_iff' hs hw_m.ennreal_ofReal.aemeasurable] at hws
  refine measure_mono_null (s := s) (fun x (hx : x ∈ s) ↦
    (fun h0 ↦ (hw_pos x).not_ge (ENNReal.ofReal_eq_zero.mp (h0 hx)) :
      ¬ (x ∈ s → ENNReal.ofReal (w x) = 0))) (ae_iff.mp hws)

private lemma isProbabilityMeasure_withDensity {n : ℕ} {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw_pos : ∀ x, 0 < w x) (hw_mass : ∫ x, w x = 1) :
    IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (w x)) := by
  have hw_int := integrable_of_integral_eq_one_char hw_mass
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hw_int (ae_of_all _ fun x ↦ (hw_pos x).le),
    hw_mass, ENNReal.ofReal_one]

private lemma memLp_withDensity_of_mul_sq_integrable {n : ℕ}
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw_m : Measurable w) (hw_pos : ∀ x, 0 < w x)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_m : AEStronglyMeasurable f volume)
    (hf_int : Integrable (fun x ↦ f x ^ 2 * w x) volume) :
    MemLp f 2 (volume.withDensity fun x ↦ ENNReal.ofReal (w x)) := by
  rw [memLp_two_iff_integrable_sq (hf_m.mono_ac (withDensity_absolutelyContinuous _ _)),
    integrable_withDensity_iff_integrable_smul' hw_m.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine hf_int.congr (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [smul_eq_mul, ENNReal.toReal_ofReal (hw_pos x).le, mul_comm]

private lemma integral_withDensity_mul_eq {n : ℕ}
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw_m : Measurable w) (hw_pos : ∀ x, 0 < w x)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    ∫ x, f x ∂(volume.withDensity fun y ↦ ENNReal.ofReal (w y)) = ∫ x, f x * w x := by
  rw [integral_withDensity_eq_integral_toReal_smul hw_m.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [smul_eq_mul, ENNReal.toReal_ofReal (hw_pos x).le, mul_comm]

private lemma hasCompactSupport_fderiv_of_hasCompactSupport {n : ℕ}
    {χ : EuclideanSpace ℝ (Fin n) → ℝ} (hχ_cs : HasCompactSupport χ) :
    HasCompactSupport (fderiv ℝ χ) := by
  refine HasCompactSupport.of_support_subset_isCompact hχ_cs.isCompact fun x hx ↦ ?_
  rw [Function.mem_support] at hx
  by_contra hnt
  have heq : χ =ᶠ[𝓝 x] 0 :=
    Filter.eventually_of_mem ((isClosed_tsupport χ).isOpen_compl.mem_nhds hnt)
      fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
  exact hx (by simpa using heq.fderiv_eq)

private lemma pointwiseDiv_smul_eq_zero_of_notMem_tsupport {n : ℕ}
    {w : EuclideanSpace ℝ (Fin n) → ℝ}
    {q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hnt : x ∉ tsupport q) :
    TauCeti.PDE.pointwiseDiv (fun y ↦ w y • q y) x = 0 := by
  have heq : (fun y ↦ w y • q y) =ᶠ[𝓝 x] 0 :=
    Filter.Eventually.mono ((isClosed_tsupport q).isOpen_compl.mem_nhds hnt)
      fun y hy ↦ by simp [image_eq_zero_of_notMem_tsupport hy]
  have hfd : fderiv ℝ (fun y ↦ w y • q y) x = 0 := by simpa using heq.fderiv_eq
  rw [TauCeti.PDE.pointwiseDiv_apply, hfd, ContinuousLinearMap.toLinearMap_zero, map_zero]

private lemma pointwiseDiv_add {n : ℕ}
    {f g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    TauCeti.PDE.pointwiseDiv (fun y ↦ f y + g y) x =
      TauCeti.PDE.pointwiseDiv f x + TauCeti.PDE.pointwiseDiv g x := by
  change TauCeti.PDE.pointwiseDiv (f + g) x = _
  rw [TauCeti.PDE.pointwiseDiv_apply, TauCeti.PDE.pointwiseDiv_apply,
    TauCeti.PDE.pointwiseDiv_apply, fderiv_add hf hg]
  have htr : (fderiv ℝ f x + fderiv ℝ g x).toLinearMap =
      (fderiv ℝ f x).toLinearMap + (fderiv ℝ g x).toLinearMap := LinearMap.ext fun _ ↦ rfl
  change (LinearMap.trace ℝ _) (fderiv ℝ f x + fderiv ℝ g x).toLinearMap = _
  rw [htr, map_add]

private lemma pointwiseDiv_const_smul {n : ℕ} (c : ℝ)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ f x) :
    TauCeti.PDE.pointwiseDiv (fun y ↦ c • f y) x = c * TauCeti.PDE.pointwiseDiv f x := by
  change TauCeti.PDE.pointwiseDiv (c • f) x = _
  rw [TauCeti.PDE.pointwiseDiv_apply, TauCeti.PDE.pointwiseDiv_apply, fderiv_const_smul hf c]
  have hsm : (c • fderiv ℝ f x).toLinearMap = c • (fderiv ℝ f x).toLinearMap :=
    LinearMap.ext fun _ ↦ rfl
  change (LinearMap.trace ℝ _) (c • fderiv ℝ f x).toLinearMap = _
  rw [hsm, LinearMap.map_smul, smul_eq_mul]

private lemma locallyIntegrable_of_sq_mul_integrable {n : ℕ}
    {w u : EuclideanSpace ℝ (Fin n) → ℝ} (hw_cont : Continuous w) (hw_pos : ∀ x, 0 < w x)
    (hu_m : AEStronglyMeasurable u volume)
    (hu_sq : Integrable (fun x ↦ u x ^ 2 * w x) volume) :
    LocallyIntegrable u volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact integrableOn_empty
  · obtain ⟨x₀, -, hx₀⟩ := hK.exists_isMinOn hne hw_cont.continuousOn
    set c : ℝ := w x₀
    have hc : 0 < c := hw_pos x₀
    have hbound : IntegrableOn (fun x ↦ 2⁻¹ * (1 + c⁻¹ * (u x ^ 2 * w x))) K volume :=
      ((integrableOn_const hK.measure_lt_top.ne).add
        (hu_sq.integrableOn.const_mul c⁻¹)).const_mul 2⁻¹
    refine hbound.mono' hu_m.restrict (ae_restrict_of_forall_mem hK.measurableSet fun x hxK ↦ ?_)
    have hcx : c ≤ w x := hx₀ hxK
    have hux : u x ^ 2 ≤ c⁻¹ * (u x ^ 2 * w x) := by
      have h1 : c * u x ^ 2 ≤ u x ^ 2 * w x := by nlinarith [sq_nonneg (u x)]
      calc u x ^ 2 = c⁻¹ * (c * u x ^ 2) := by field_simp [hc.ne']
        _ ≤ c⁻¹ * (u x ^ 2 * w x) := by gcongr
    have h2 : |u x| ≤ 2⁻¹ * (1 + u x ^ 2) := by
      nlinarith [sq_nonneg (1 - |u x|), sq_abs (u x)]
    rw [Real.norm_eq_abs]
    linarith

private lemma integral_smul_fderiv_eq_zero_of_orth {n : ℕ}
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw_c2 : ContDiff ℝ 2 w) (hw_pos : ∀ x, 0 < w x)
    {e : EuclideanSpace ℝ (Fin n)}
    (M : Submodule ℝ (Lp ℝ 2 (volume.withDensity fun x ↦ ENNReal.ofReal (w x))))
    (hM_mem : ∀ (q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
      ContDiff ℝ 1 q → HasCompactSupport q → (∀ x, ⟪q x, e⟫_ℝ = 0) →
      ∃ gLp ∈ M, (gLp : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume]
        fun x ↦ TauCeti.PDE.pointwiseDiv (fun y ↦ w y • q y) x / w x)
    {U : Lp ℝ 2 (volume.withDensity fun x ↦ ENNReal.ofReal (w x))} (hU : U ∈ Mᗮ)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_ae : u =ᵐ[volume] (U : EuclideanSpace ℝ (Fin n) → ℝ))
    {χ : EuclideanSpace ℝ (Fin n) → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ)
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ orthogonalHyperplane e) :
    ∫ x, u x * fderiv ℝ χ x v = 0 := by
  let μw := volume.withDensity fun x ↦ ENNReal.ofReal (w x)
  set q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ (χ x / w x) • v
  have hq_c1 : ContDiff ℝ 1 q :=
    ((hχ_cd.of_le (by norm_num)).div (hw_c2.of_le one_le_two)
      fun x ↦ (hw_pos x).ne').smul contDiff_const
  have hq_cs : HasCompactSupport q := by
    refine HasCompactSupport.of_support_subset_isCompact hχ_cs.isCompact fun x hx ↦ ?_
    rw [Function.mem_support] at hx
    by_contra hnt
    have h0 : χ x = 0 := image_eq_zero_of_notMem_tsupport hnt
    exact hx (by simp [q, h0])
  have hq_orth : ∀ x, ⟪q x, e⟫_ℝ = 0 := fun x ↦ by
    dsimp only [q]
    rw [inner_smul_left, RCLike.conj_to_real, (mem_orthogonalHyperplane_iff e v).mp hv, mul_zero]
  obtain ⟨G, hGM, hG_ae⟩ := hM_mem q hq_c1 hq_cs hq_orth
  have hinner : ⟪G, U⟫_ℝ = 0 := (Submodule.mem_orthogonal M U).mp hU G hGM
  have hwq : (fun y ↦ w y • q y) = fun y ↦ χ y • v := by
    ext y
    dsimp only [q]
    rw [smul_smul, mul_div_cancel₀ _ (hw_pos y).ne']
  have hdiv : ∀ x, TauCeti.PDE.pointwiseDiv (fun y ↦ w y • q y) x = fderiv ℝ χ x v := fun x ↦ by
    rw [hwq]
    exact MeasureTheory.pointwiseDiv_smul_const
      ((hχ_cd.differentiable (by simp) x).hasFDerivAt.differentiableAt)
  have hG_ae_μ : (G : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[μw]
      fun x ↦ fderiv ℝ χ x v / w x :=
    ((withDensity_absolutelyContinuous volume (fun x ↦ ENNReal.ofReal (w x))).ae_eq hG_ae).mono
      fun x hx ↦ by dsimp only at hx; dsimp only; rw [hx, hdiv x]
  have hu_ae_μ : u =ᵐ[μw] (U : EuclideanSpace ℝ (Fin n) → ℝ) :=
    (withDensity_absolutelyContinuous volume (fun x ↦ ENNReal.ofReal (w x))).ae_eq hu_ae
  have hL2 : ⟪G, U⟫_ℝ = ∫ x, (fderiv ℝ χ x v / w x) * u x ∂μw := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hG_ae_μ, hu_ae_μ] with x hGx hUx
    rw [hGx, ← hUx, RCLike.inner_apply', starRingEnd_apply, star_trivial, mul_comm]
  rw [hL2, integral_withDensity_mul_eq hw_c2.continuous.measurable hw_pos] at hinner
  have heq : ∫ x, (fderiv ℝ χ x v / w x * u x) * w x = ∫ x, u x * fderiv ℝ χ x v := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have hwx := hw_pos x
    field_simp [hwx.ne']
  exact heq.symm.trans hinner

private lemma ae_add_mem_orthogonalHyperplane_eq {n : ℕ}
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw_c2 : ContDiff ℝ 2 w) (hw_pos : ∀ x, 0 < w x)
    {e : EuclideanSpace ℝ (Fin n)}
    (M : Submodule ℝ (Lp ℝ 2 (volume.withDensity fun x ↦ ENNReal.ofReal (w x))))
    (hM_mem : ∀ (q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
      ContDiff ℝ 1 q → HasCompactSupport q → (∀ x, ⟪q x, e⟫_ℝ = 0) →
      ∃ gLp ∈ M, (gLp : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume]
        fun x ↦ TauCeti.PDE.pointwiseDiv (fun y ↦ w y • q y) x / w x)
    {U : Lp ℝ 2 (volume.withDensity fun x ↦ ENNReal.ofReal (w x))} (hU : U ∈ Mᗮ)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_sm : StronglyMeasurable u)
    (hu_ae : u =ᵐ[volume] (U : EuclideanSpace ℝ (Fin n) → ℝ))
    (hu_loc : LocallyIntegrable u volume)
    (v : ↥(orthogonalHyperplane e)) :
    ∀ᵐ x ∂volume, u (x + v.1) = u x := by
  have hshift_loc : LocallyIntegrable (fun x ↦ u (x + v.1)) volume := by
    rw [locallyIntegrable_iff]
    intro K hK
    have hmp := measurePreserving_add_right volume v.1
    have hKc : IsCompact ((· + v.1) '' K) :=
      hK.image (continuous_id.add continuous_const)
    have hint := hu_loc.integrableOn_isCompact hKc
    exact ((hmp.integrableOn_comp_preimage (Homeomorph.addRight v.1).measurableEmbedding).mpr
      hint).mono_set (Set.subset_preimage_image (· + v.1) K)
  refine ae_eq_of_integral_contDiff_smul_eq hshift_loc hu_loc fun χ hχ_cd hχ_cs ↦ ?_
  simp_rw [smul_eq_mul]
  set Φ : ℝ → ℝ := fun s ↦ ∫ x, u x * χ (x - s • v.1)
  have hΦ_deriv : ∀ s : ℝ, HasDerivAt Φ 0 s := by
    intro s
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hχ_cs.isCompact.isBounded
    set R0 : ℝ := max R 0
    have hR0 : ∀ z ∈ tsupport χ, ‖z‖ ≤ R0 := fun z hz ↦ (hR z hz).trans (le_max_left R 0)
    have hfd_cs : HasCompactSupport (fderiv ℝ χ) :=
      hasCompactSupport_fderiv_of_hasCompactSupport hχ_cs
    obtain ⟨Mχ, hMχ⟩ := isBounded_iff_forall_norm_le.mp
      (hfd_cs.isCompact_range (hχ_cd.continuous_fderiv (by simp))).isBounded
    have hMχ_le : ∀ z, ‖fderiv ℝ χ z‖ ≤ max Mχ 0 := fun z ↦
      (hMχ _ ⟨z, rfl⟩).trans (le_max_left _ _)
    set B : Set (EuclideanSpace ℝ (Fin n)) :=
      Metric.closedBall 0 (R0 + (|s| + 1) * ‖v.1‖)
    have hB_comp : IsCompact B := isCompact_closedBall _ _
    set bound : EuclideanSpace ℝ (Fin n) → ℝ :=
      B.indicator fun x ↦ (max Mχ 0 * ‖v.1‖) * |u x|
    have hbound_int : Integrable bound volume := by
      rw [integrable_indicator_iff hB_comp.measurableSet]
      exact (hu_loc.integrableOn_isCompact hB_comp).norm.const_mul _
    have hχ_s_int : Integrable (fun x ↦ u x * χ (x - s • v.1)) volume := by
      have hcs' : HasCompactSupport (fun x ↦ χ (x - s • v.1)) :=
        hχ_cs.comp_homeomorph (Homeomorph.subRight (s • v.1))
      have hint_s := hu_loc.integrable_smul_left_of_hasCompactSupport
        (hχ_cd.continuous.comp (continuous_id.sub continuous_const)) hcs'
      refine hint_s.congr (ae_of_all _ fun x ↦ ?_)
      simp only [Function.comp_apply, Pi.sub_apply, id_eq, smul_eq_mul, mul_comm]
    have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun s' x ↦ u x * χ (x - s' • v.1))
      (F' := fun s' x ↦ u x * -(fderiv ℝ χ (x - s' • v.1) v.1))
      (s := Metric.ball s 1) (bound := bound)
      (Metric.ball_mem_nhds s zero_lt_one)
      (Eventually.of_forall fun s' ↦
        (hu_sm.aestronglyMeasurable.mul
          (hχ_cd.continuous.comp
            (continuous_id.sub (continuous_const (y := s' • v.1)))).aestronglyMeasurable))
      hχ_s_int
      (hu_sm.aestronglyMeasurable.mul
        (((hχ_cd.continuous_fderiv (by simp)).comp
          (continuous_id.sub (continuous_const (y := s • v.1)))).clm_apply
            continuous_const).neg.aestronglyMeasurable)
      (ae_of_all _ fun x s' hs' ↦ ?_)
      hbound_int
      (ae_of_all _ fun x s' _ ↦ ?_)
    · have hvan : ∫ x, u x * -(fderiv ℝ χ (x - s • v.1) v.1) = 0 := by
        set χ_s : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ χ (x - s • v.1)
        have hχ_s_cd : ContDiff ℝ ∞ χ_s :=
          hχ_cd.comp (contDiff_id.sub contDiff_const)
        have hχ_s_cs : HasCompactSupport χ_s :=
          hχ_cs.comp_homeomorph (Homeomorph.subRight (s • v.1))
        have hfd_s : ∀ x, fderiv ℝ χ_s x v.1 = fderiv ℝ χ (x - s • v.1) v.1 := fun x ↦ by
          have hl : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y - s • v.1)
              (ContinuousLinearMap.id ℝ _) x :=
            (hasFDerivAt_id x).sub_const (s • v.1)
          have hcomp := (hχ_cd.differentiable (by simp) (x - s • v.1)).hasFDerivAt.comp x hl
          rw [show χ_s = χ ∘ fun y ↦ y - s • v.1 from rfl, hcomp.fderiv]
          rfl
        have h0 := integral_smul_fderiv_eq_zero_of_orth hw_c2 hw_pos M hM_mem hU hu_ae
          hχ_s_cd hχ_s_cs v.2
        simp_rw [mul_neg, integral_neg, ← hfd_s, h0, neg_zero]
      rw [hvan] at hmain
      exact hmain.2
    · rw [Real.norm_eq_abs, abs_mul, abs_neg]
      dsimp only [bound]
      by_cases hxB : x ∈ B
      · rw [Set.indicator_of_mem hxB]
        have hle1 : |fderiv ℝ χ (x - s' • v.1) v.1| ≤ max Mχ 0 * ‖v.1‖ := by
          calc |fderiv ℝ χ (x - s' • v.1) v.1|
              = ‖fderiv ℝ χ (x - s' • v.1) v.1‖ := (Real.norm_eq_abs _).symm
            _ ≤ ‖fderiv ℝ χ (x - s' • v.1)‖ * ‖v.1‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ max Mχ 0 * ‖v.1‖ := by gcongr; exact hMχ_le _
        calc |u x| * |fderiv ℝ χ (x - s' • v.1) v.1|
            ≤ |u x| * (max Mχ 0 * ‖v.1‖) := by gcongr
          _ = max Mχ 0 * ‖v.1‖ * |u x| := by ring
      · rw [Set.indicator_of_notMem hxB]
        have hs'_dist : |s'| < |s| + 1 := by
          rw [Metric.mem_ball, Real.dist_eq] at hs'
          linarith [abs_sub_abs_le_abs_sub s' s]
        have hx_norm : R0 + (|s| + 1) * ‖v.1‖ < ‖x‖ := by
          simpa [B, Metric.mem_closedBall, dist_zero_right] using hxB
        have hsub_norm : R0 < ‖x - s' • v.1‖ := by
          have htri : ‖x‖ ≤ ‖x - s' • v.1‖ + ‖s' • v.1‖ := by
            simpa using norm_le_norm_sub_add x (s' • v.1)
          rw [norm_smul, Real.norm_eq_abs] at htri
          have hmul : |s'| * ‖v.1‖ ≤ (|s| + 1) * ‖v.1‖ :=
            mul_le_mul_of_nonneg_right hs'_dist.le (norm_nonneg _)
          linarith
        have hnt_sub : x - s' • v.1 ∉ tsupport χ := fun hmem ↦
          hsub_norm.not_ge (hR0 _ hmem)
        have hheq : χ =ᶠ[𝓝 (x - s' • v.1)] 0 :=
          Filter.eventually_of_mem ((isClosed_tsupport χ).isOpen_compl.mem_nhds hnt_sub)
            fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
        have hfd0 : fderiv ℝ χ (x - s' • v.1) = 0 := by simpa using hheq.fderiv_eq
        simp [hfd0]
    · have hl : HasDerivAt (fun r : ℝ ↦ x - r • v.1) (-v.1) s' := by
        simpa using ((hasDerivAt_id s').smul_const v.1).const_sub x
      have hcd := (hχ_cd.differentiable (by simp) (x - s' • v.1)).hasFDerivAt.comp_hasDerivAt s' hl
      simpa [map_neg, mul_neg] using hcd.const_mul (u x)
  have hΦ_eq : Φ 1 = Φ 0 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := (0 : ℝ)) (b := (1 : ℝ)) (f := Φ) (f' := fun _ ↦ 0)
      (fun r _ ↦ hΦ_deriv r) intervalIntegrable_const
    rw [intervalIntegral.integral_zero] at hftc
    linarith
  have hΦ1 : Φ 1 = ∫ x, χ x * u (x + v.1) := by
    dsimp only [Φ]
    rw [one_smul, ← integral_add_right_eq_self (fun x ↦ u x * χ (x - v.1)) v.1]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp [mul_comm]
  have hΦ0 : Φ 0 = ∫ x, χ x * u x := by
    dsimp only [Φ]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp [mul_comm]
  linarith

private lemma exists_slice_factor_of_ae_add_mem_orthogonalHyperplane {n : ℕ}
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_sm : StronglyMeasurable u)
    (hu_inv : ∀ v : ↥(orthogonalHyperplane e), ∀ᵐ x ∂volume, u (x + v.1) = u x) :
    ∃ g : ℝ → ℝ, Measurable g ∧ ∀ᵐ x ∂volume, u x = g ⟪x, e⟫_ℝ := by
  have hu_m : Measurable u := hu_sm.measurable
  set S : (ℝ × ↥(orthogonalHyperplane e)) × ↥(orthogonalHyperplane e) → ENNReal :=
    fun p ↦ if u (p.1.1 • e + p.2.1) = u (p.1.1 • e + p.1.2.1) then 0 else 1
  have hS_m : Measurable S := by
    refine Measurable.ite ?_ measurable_const measurable_const
    have h1 : Measurable fun p : (ℝ × ↥(orthogonalHyperplane e)) × ↥(orthogonalHyperplane e) ↦
        u (p.1.1 • e + p.2.1) :=
      hu_m.comp (((measurable_fst.comp measurable_fst).smul_const e).add
        (continuous_subtype_val.measurable.comp measurable_snd))
    have h2 : Measurable fun p : (ℝ × ↥(orthogonalHyperplane e)) × ↥(orthogonalHyperplane e) ↦
        u (p.1.1 • e + p.1.2.1) :=
      hu_m.comp (((measurable_fst.comp measurable_fst).smul_const e).add
        (continuous_subtype_val.measurable.comp (measurable_snd.comp measurable_fst)))
    exact measurableSet_eq_fun h1 h2
  have hS_zero :
      (∫⁻ z : ↥(orthogonalHyperplane e),
        ∫⁻ ty : ℝ × ↥(orthogonalHyperplane e), S (ty, z)) = 0 := by
    rw [← lintegral_prod_symm S hS_m.aemeasurable, lintegral_prod _ hS_m.aemeasurable]
    have hinner : ∀ ty : ℝ × ↥(orthogonalHyperplane e),
        (∫⁻ z : ↥(orthogonalHyperplane e), S (ty, z)) =
          ∫⁻ v : ↥(orthogonalHyperplane e),
            (if u (ty.1 • e + (ty.2.1 + v.1)) = u (ty.1 • e + ty.2.1) then 0 else 1) := by
      intro ty
      rw [← lintegral_add_left_eq_self
        (f := fun z : ↥(orthogonalHyperplane e) ↦ S (ty, z)) ty.2]
      refine lintegral_congr fun v ↦ ?_
      simp [S, Submodule.coe_add]
    simp_rw [hinner]
    set S' : (ℝ × ↥(orthogonalHyperplane e)) × ↥(orthogonalHyperplane e) → ENNReal :=
      fun p ↦ if u (p.1.1 • e + (p.1.2.1 + p.2.1)) = u (p.1.1 • e + p.1.2.1) then 0 else 1
    have hS'_m : Measurable S' := by
      refine Measurable.ite ?_ measurable_const measurable_const
      have h1 : Measurable fun p : (ℝ × ↥(orthogonalHyperplane e)) × ↥(orthogonalHyperplane e) ↦
          u (p.1.1 • e + (p.1.2.1 + p.2.1)) :=
        hu_m.comp (((measurable_fst.comp measurable_fst).smul_const e).add
          ((continuous_subtype_val.measurable.comp (measurable_snd.comp measurable_fst)).add
            (continuous_subtype_val.measurable.comp measurable_snd)))
      have h2 : Measurable fun p : (ℝ × ↥(orthogonalHyperplane e)) × ↥(orthogonalHyperplane e) ↦
          u (p.1.1 • e + p.1.2.1) :=
        hu_m.comp (((measurable_fst.comp measurable_fst).smul_const e).add
          (continuous_subtype_val.measurable.comp (measurable_snd.comp measurable_fst)))
      exact measurableSet_eq_fun h1 h2
    rw [← lintegral_prod _ hS'_m.aemeasurable, lintegral_prod_symm S' hS'_m.aemeasurable]
    refine lintegral_eq_zero_iff' hS'_m.aemeasurable.lintegral_prod_left' |>.mpr ?_
    refine ae_of_all _ fun v ↦ ?_
    have hv_slice : ∀ᵐ ty : ℝ × ↥(orthogonalHyperplane e) ∂(volume.prod volume),
        u (ty.1 • e + (ty.2.1 + v.1)) = u (ty.1 • e + ty.2.1) := by
      have hmp := (measurePreserving_orthogonalSliceMeasurableEquiv e he).quasiMeasurePreserving.ae
        (hu_inv v)
      refine hmp.mono fun ty hty ↦ ?_
      simpa only [orthogonalSliceMeasurableEquiv_apply, add_assoc] using hty
    refine (lintegral_eq_zero_iff'
      (hS'_m.comp (measurable_id.prodMk measurable_const)).aemeasurable).mpr ?_
    exact hv_slice.mono fun ty hty ↦ by simp [S', hty]
  have hS_ae : ∀ᵐ z : ↥(orthogonalHyperplane e) ∂volume,
      (∫⁻ ty : ℝ × ↥(orthogonalHyperplane e), S (ty, z)) = 0 :=
    (lintegral_eq_zero_iff hS_m.lintegral_prod_left').mp hS_zero
  have hvol_pos : (0 : ENNReal) < (volume : Measure ↥(orthogonalHyperplane e)) Set.univ := by
    have hball := Metric.isOpen_ball.measure_pos
      (volume : Measure ↥(orthogonalHyperplane e))
      (Metric.nonempty_ball (x := (0 : ↥(orthogonalHyperplane e))) (ε := 1) |>.mpr zero_lt_one)
    exact lt_of_lt_of_le hball (measure_mono (Set.subset_univ _))
  have hex_z : ∃ z₀ : ↥(orthogonalHyperplane e),
      (∫⁻ ty : ℝ × ↥(orthogonalHyperplane e), S (ty, z₀)) = 0 := by
    by_contra! hnot
    have hnull : (volume : Measure ↥(orthogonalHyperplane e)) Set.univ = 0 := by
      refine measure_mono_null (s := Set.univ) ?_ (ae_iff.mp hS_ae)
      intro z _; exact hnot z
    exact hvol_pos.ne' hnull
  obtain ⟨z₀, hz₀⟩ := hex_z
  have hSz₀_m : Measurable fun ty : ℝ × ↥(orthogonalHyperplane e) ↦ S (ty, z₀) :=
    hS_m.comp (measurable_id.prodMk measurable_const)
  have hty_ae : ∀ᵐ ty : ℝ × ↥(orthogonalHyperplane e) ∂(volume.prod volume),
      u (ty.1 • e + z₀.1) = u (ty.1 • e + ty.2.1) := by
    have hzero := (lintegral_eq_zero_iff hSz₀_m).mp hz₀
    refine hzero.mono fun ty hty ↦ ?_
    dsimp only [S, Pi.zero_apply] at hty
    by_contra hne
    simp [hne] at hty
  refine ⟨fun t ↦ u (t • e + z₀.1),
    hu_m.comp ((continuous_id.smul continuous_const).add continuous_const).measurable, ?_⟩
  have hmp_symm :=
    (measurePreserving_orthogonalSliceMeasurableEquiv e he).symm.quasiMeasurePreserving.ae hty_ae
  refine hmp_symm.mono fun x hx ↦ ?_
  dsimp only [orthogonalSliceMeasurableEquiv_symm_apply] at hx
  have hrecon : ⟪x, e⟫_ℝ • e + (x - ⟪x, e⟫_ℝ • e) = x := by abel
  rw [hrecon] at hx
  exact hx.symm

private lemma integrable_sliceScore_sq_mul {n : ℕ} {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw_c2 : ContDiff ℝ 2 w) (hw_pos : ∀ x, 0 < w x) (hw_mass : ∫ x, w x = 1)
    (hw_info : Integrable (fun x ↦ ‖∇ w x‖ ^ 2 / w x) volume)
    (hw_hess : Integrable (fun x ↦ ‖fderiv ℝ (fderiv ℝ w) x‖) volume)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) :
    Integrable
      (fun x ↦ (deriv (sliceDensity w e) ⟪x, e⟫_ℝ / sliceDensity w e ⟪x, e⟫_ℝ) ^ 2 * w x)
      volume := by
  have hw_c1 : ContDiff ℝ 1 w := hw_c2.of_le (by norm_num)
  have hw_int := integrable_of_integral_eq_one_char hw_mass
  have hw_e := integrable_fderiv_dir_char hw_pos hw_int hw_info he
  have hc1 := (contDiff_one_sliceDensity hw_c2 hw_pos hw_int hw_info hw_hess he).1
  have hfish := (integrable_fisherIntegrand_sliceDensity hw_c2 hw_pos hw_int hw_info hw_hess he).1
  have hc_h : Continuous (sliceDensity w e) := continuous_sliceDensity hw_c1 hw_int he hw_e
  have ha_cont : Continuous fun t : ℝ ↦ deriv (sliceDensity w e) t / sliceDensity w e t :=
    (hc1.continuous_deriv le_rfl).div hc_h
      fun t ↦ (sliceDensity_pos hw_c1 hw_pos hw_int he hw_e t).ne'
  have hmp := measurePreserving_orthogonalSliceMeasurableEquiv e he
  rw [← hmp.integrable_comp_emb (orthogonalSliceMeasurableEquiv e he).measurableEmbedding]
  have heq : ((fun x : EuclideanSpace ℝ (Fin n) ↦
        (deriv (sliceDensity w e) ⟪x, e⟫_ℝ / sliceDensity w e ⟪x, e⟫_ℝ) ^ 2 * w x) ∘
        ⇑(orthogonalSliceMeasurableEquiv e he)) =
      fun sy : ℝ × ↥(orthogonalHyperplane e) ↦
        (deriv (sliceDensity w e) sy.1 / sliceDensity w e sy.1) ^ 2 * w (sy.1 • e + sy.2.1) := by
    ext sy
    simp only [Function.comp_def, orthogonalSliceMeasurableEquiv_apply,
      inner_smul_add_orthogonalHyperplane e he]
  rw [heq]
  have hmeas : AEStronglyMeasurable
      (fun sy : ℝ × ↥(orthogonalHyperplane e) ↦
        (deriv (sliceDensity w e) sy.1 / sliceDensity w e sy.1) ^ 2 * w (sy.1 • e + sy.2.1))
      (volume.prod volume) :=
    (((ha_cont.comp continuous_fst).pow 2).aestronglyMeasurable).mul
      (hw_c1.continuous.comp ((continuous_fst.smul continuous_const).add
        (continuous_subtype_val.comp continuous_snd))).aestronglyMeasurable
  rw [integrable_prod_iff hmeas]
  refine ⟨ae_of_all _ fun t ↦ ?_, ?_⟩
  · dsimp only
    exact ((continuous_sliceIntegral_of_deriv_integrable hw_c1 hw_int he hw_e).1 t).const_mul _
  · refine hfish.congr (ae_of_all _ fun t ↦ ?_)
    have hht : 0 < sliceDensity w e t := sliceDensity_pos hw_c1 hw_pos hw_int he hw_e t
    have hnn : ∀ y : ↥(orthogonalHyperplane e),
        0 ≤ (deriv (sliceDensity w e) t / sliceDensity w e t) ^ 2 * w (t • e + y.1) := fun y ↦
      mul_nonneg (sq_nonneg _) (hw_pos _).le
    simp_rw [Real.norm_of_nonneg (hnn _), integral_const_mul, ← sliceDensity_apply]
    field_simp [hht.ne']

private lemma integrable_dirLogDeriv_sq_mul {n : ℕ} {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw_c2 : ContDiff ℝ 2 w) (hw_pos : ∀ x, 0 < w x)
    (hw_info : Integrable (fun x ↦ ‖∇ w x‖ ^ 2 / w x) volume)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) :
    Integrable (fun x ↦ (fderiv ℝ w x e / w x) ^ 2 * w x) volume := by
  have hw_c1 : ContDiff ℝ 1 w := hw_c2.of_le (by norm_num)
  have hb_cont : Continuous fun x ↦ fderiv ℝ w x e / w x :=
    ((hw_c1.continuous_fderiv one_ne_zero).clm_apply continuous_const).div hw_c2.continuous
      fun x ↦ (hw_pos x).ne'
  refine hw_info.mono' ((hb_cont.pow 2).mul hw_c2.continuous).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  have hwx := hw_pos x
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hwx.le)]
  have h1 : |fderiv ℝ w x e| ≤ ‖∇ w x‖ := by
    simp only [gradient, LinearIsometryEquiv.norm_map]
    simpa [Real.norm_eq_abs, he] using ContinuousLinearMap.le_opNorm (fderiv ℝ w x) e
  have hsq : fderiv ℝ w x e ^ 2 ≤ ‖∇ w x‖ ^ 2 :=
    sq_le_sq.mpr (by simpa [abs_of_nonneg (norm_nonneg _)] using h1)
  calc (fderiv ℝ w x e / w x) ^ 2 * w x = fderiv ℝ w x e ^ 2 / w x := by field_simp [hwx.ne']
    _ ≤ ‖∇ w x‖ ^ 2 / w x := div_le_div_of_nonneg_right hsq hwx.le

private lemma inner_discrepancy_eq_zero_of_orth {n : ℕ} {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw_c2 : ContDiff ℝ 2 w) (hw_pos : ∀ x, 0 < w x) (hw_mass : ∫ x, w x = 1)
    (hw_info : Integrable (fun x ↦ ‖∇ w x‖ ^ 2 / w x) volume)
    (hw_hess : Integrable (fun x ↦ ‖fderiv ℝ (fderiv ℝ w) x‖) volume)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    (M : Submodule ℝ (Lp ℝ 2 (volume.withDensity fun x ↦ ENNReal.ofReal (w x))))
    (hM_mem : ∀ (q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
      ContDiff ℝ 1 q → HasCompactSupport q → (∀ x, ⟪q x, e⟫_ℝ = 0) →
      ∃ gLp ∈ M, (gLp : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume]
        fun x ↦ TauCeti.PDE.pointwiseDiv (fun y ↦ w y • q y) x / w x)
    (F₀ : Lp ℝ 2 (volume.withDensity fun x ↦ ENNReal.ofReal (w x)))
    (hF₀_ae :
      (F₀ : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.withDensity fun x ↦ ENNReal.ofReal (w x)]
        fun x ↦ deriv (sliceDensity w e) ⟪x, e⟫_ℝ / sliceDensity w e ⟪x, e⟫_ℝ -
          fderiv ℝ w x e / w x) :
    F₀ ∈ Mᗮᗮ := by
  have hw_c1 : ContDiff ℝ 1 w := hw_c2.of_le (by norm_num)
  have hw_int := integrable_of_integral_eq_one_char hw_mass
  have hw_m : Measurable w := hw_c2.continuous.measurable
  have hw_e := integrable_fderiv_dir_char hw_pos hw_int hw_info he
  have ha2w_int := integrable_sliceScore_sq_mul hw_c2 hw_pos hw_mass hw_info hw_hess he
  have hb2w_int := integrable_dirLogDeriv_sq_mul hw_c2 hw_pos hw_info he
  have hc1_h := (contDiff_one_sliceDensity hw_c2 hw_pos hw_int hw_info hw_hess he).1
  have hder_h := (contDiff_one_sliceDensity hw_c2 hw_pos hw_int hw_info hw_hess he).2
  have hc_h : Continuous (sliceDensity w e) := continuous_sliceDensity hw_c1 hw_int he hw_e
  have ha_cont : Continuous fun t : ℝ ↦ deriv (sliceDensity w e) t / sliceDensity w e t :=
    (hc1_h.continuous_deriv le_rfl).div hc_h
      fun t ↦ (sliceDensity_pos hw_c1 hw_pos hw_int he hw_e t).ne'
  rw [Submodule.mem_orthogonal]
  intro U hU
  have hvol_ac := volume_ac_withDensity_pos hw_m hw_pos
  have hu_ae_m : AEStronglyMeasurable (U : EuclideanSpace ℝ (Fin n) → ℝ) volume :=
    (Lp.aestronglyMeasurable U).mono_ac hvol_ac
  set u : EuclideanSpace ℝ (Fin n) → ℝ := hu_ae_m.mk U
  have hu_sm : StronglyMeasurable u := hu_ae_m.stronglyMeasurable_mk
  have hu_ae : u =ᵐ[volume] (U : EuclideanSpace ℝ (Fin n) → ℝ) := hu_ae_m.ae_eq_mk.symm
  have hu_ae_μ : u =ᵐ[volume.withDensity fun x ↦ ENNReal.ofReal (w x)]
      (U : EuclideanSpace ℝ (Fin n) → ℝ) :=
    (withDensity_absolutelyContinuous volume _).ae_eq hu_ae
  have hu_sq_int : Integrable (fun x ↦ u x ^ 2 * w x) volume := by
    have hmem : MemLp u 2 (volume.withDensity fun x ↦ ENNReal.ofReal (w x)) :=
      (Lp.memLp U).ae_eq hu_ae_μ.symm
    rw [memLp_two_iff_integrable_sq hmem.aestronglyMeasurable,
      integrable_withDensity_iff_integrable_smul' hw_m.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hmem
    refine hmem.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [smul_eq_mul, ENNReal.toReal_ofReal (hw_pos x).le, mul_comm]
  have hu_loc : LocallyIntegrable u volume :=
    locallyIntegrable_of_sq_mul_integrable hw_c2.continuous hw_pos
      hu_sm.aestronglyMeasurable hu_sq_int
  have hu_inv : ∀ v : ↥(orthogonalHyperplane e), ∀ᵐ x ∂volume, u (x + v.1) = u x :=
    ae_add_mem_orthogonalHyperplane_eq hw_c2 hw_pos M hM_mem hU hu_sm hu_ae hu_loc
  obtain ⟨g, hg_m, hg_ae⟩ := exists_slice_factor_of_ae_add_mem_orthogonalHyperplane he hu_sm hu_inv
  have hg_sq_int : Integrable (fun x ↦ g ⟪x, e⟫_ℝ ^ 2 * w x) volume :=
    hu_sq_int.congr (hg_ae.mono fun x hx ↦ by dsimp only; rw [hx])
  have hga_int : Integrable (fun x ↦
      w x * ((deriv (sliceDensity w e) ⟪x, e⟫_ℝ / sliceDensity w e ⟪x, e⟫_ℝ) * g ⟪x, e⟫_ℝ))
      volume := by
    have hbound : Integrable (fun x ↦ 2⁻¹ *
        ((deriv (sliceDensity w e) ⟪x, e⟫_ℝ / sliceDensity w e ⟪x, e⟫_ℝ) ^ 2 * w x +
          g ⟪x, e⟫_ℝ ^ 2 * w x)) volume :=
      (ha2w_int.add hg_sq_int).const_mul 2⁻¹
    have hm : AEStronglyMeasurable (fun x ↦
        w x * ((deriv (sliceDensity w e) ⟪x, e⟫_ℝ / sliceDensity w e ⟪x, e⟫_ℝ) * g ⟪x, e⟫_ℝ))
        volume :=
      (hw_m.mul ((ha_cont.measurable.comp (continuous_id.inner continuous_const).measurable).mul
        (hg_m.comp (continuous_id.inner continuous_const).measurable))).aestronglyMeasurable
    refine hbound.mono' hm (ae_of_all _ fun x ↦ ?_)
    have hwx := hw_pos x
    set atx := deriv (sliceDensity w e) ⟪x, e⟫_ℝ / sliceDensity w e ⟪x, e⟫_ℝ
    have h1 : 0 ≤ (atx - g ⟪x, e⟫_ℝ) ^ 2 * w x := mul_nonneg (sq_nonneg _) hwx.le
    have h2 : 0 ≤ (atx + g ⟪x, e⟫_ℝ) ^ 2 * w x := mul_nonneg (sq_nonneg _) hwx.le
    rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hgb_int : Integrable (fun x ↦ fderiv ℝ w x e * g ⟪x, e⟫_ℝ) volume := by
    have hbound : Integrable (fun x ↦ 2⁻¹ *
        ((fderiv ℝ w x e / w x) ^ 2 * w x + g ⟪x, e⟫_ℝ ^ 2 * w x)) volume :=
      (hb2w_int.add hg_sq_int).const_mul 2⁻¹
    have hm : AEStronglyMeasurable (fun x ↦ fderiv ℝ w x e * g ⟪x, e⟫_ℝ) volume :=
      (((ContinuousLinearMap.apply ℝ ℝ e).continuous.measurable.comp
        (measurable_fderiv ℝ w)).mul
        (hg_m.comp (continuous_id.inner continuous_const).measurable)).aestronglyMeasurable
    refine hbound.mono' hm (ae_of_all _ fun x ↦ ?_)
    have hwx := hw_pos x
    set bx := fderiv ℝ w x e / w x
    have h1 : 0 ≤ (bx - g ⟪x, e⟫_ℝ) ^ 2 * w x := mul_nonneg (sq_nonneg _) hwx.le
    have h2 : 0 ≤ (bx + g ⟪x, e⟫_ℝ) ^ 2 * w x := mul_nonneg (sq_nonneg _) hwx.le
    have hb1 : (bx - g ⟪x, e⟫_ℝ) ^ 2 * w x =
        bx ^ 2 * w x - 2 * (fderiv ℝ w x e * g ⟪x, e⟫_ℝ) + g ⟪x, e⟫_ℝ ^ 2 * w x := by
      dsimp only [bx]; field_simp [hwx.ne']; ring
    have hb2 : (bx + g ⟪x, e⟫_ℝ) ^ 2 * w x =
        bx ^ 2 * w x + 2 * (fderiv ℝ w x e * g ⟪x, e⟫_ℝ) + g ⟪x, e⟫_ℝ ^ 2 * w x := by
      dsimp only [bx]; field_simp [hwx.ne']; ring
    rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hI1 : ∫ x, w x * ((deriv (sliceDensity w e) ⟪x, e⟫_ℝ / sliceDensity w e ⟪x, e⟫_ℝ) *
      g ⟪x, e⟫_ℝ) = ∫ t : ℝ, deriv (sliceDensity w e) t * g t := by
    set ag : ℝ → ℝ := fun t ↦ (deriv (sliceDensity w e) t / sliceDensity w e t) * g t
    have hga' : Integrable (fun x ↦ w x * ag ⟪x, e⟫_ℝ) volume := hga_int
    rw [← integral_sliceDensity_mul he hga']
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    have hht : 0 < sliceDensity w e t := sliceDensity_pos hw_c1 hw_pos hw_int he hw_e t
    dsimp only [ag]
    field_simp [hht.ne']
  have hI2 : ∫ x, fderiv ℝ w x e * g ⟪x, e⟫_ℝ = ∫ t : ℝ, deriv (sliceDensity w e) t * g t := by
    rw [integral_comp_orthogonalSlice e he hgb_int]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    simp_rw [inner_smul_add_orthogonalHyperplane e he t, integral_mul_const, hder_h t]
  have hg_ae_μ : (fun x ↦ g ⟪x, e⟫_ℝ) =ᵐ[volume.withDensity fun x ↦ ENNReal.ofReal (w x)]
      (U : EuclideanSpace ℝ (Fin n) → ℝ) :=
    ((withDensity_absolutelyContinuous volume _).ae_eq hg_ae).symm.trans hu_ae_μ
  rw [real_inner_comm, L2.inner_def]
  have hL2_eq : ∫ x, ⟪(F₀ : EuclideanSpace ℝ (Fin n) → ℝ) x,
      (U : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ ∂(volume.withDensity fun x ↦ ENNReal.ofReal (w x)) =
      ∫ x, (w x * ((deriv (sliceDensity w e) ⟪x, e⟫_ℝ / sliceDensity w e ⟪x, e⟫_ℝ) * g ⟪x, e⟫_ℝ) -
        fderiv ℝ w x e * g ⟪x, e⟫_ℝ) := by
    rw [integral_congr_ae (by
      filter_upwards [hF₀_ae, hg_ae_μ] with x hFx hgx
      rw [hFx, ← hgx, RCLike.inner_apply', starRingEnd_apply, star_trivial, mul_comm]),
      integral_withDensity_mul_eq hw_m hw_pos]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have hwx := hw_pos x
    field_simp [hwx.ne']
  rw [hL2_eq, integral_sub hga_int hgb_int, hI1, hI2, sub_self]

/-- For every `ε > 0`, there exists a `C¹` vector field `p : ℝⁿ → ℝⁿ` satisfying
`⟪p x, e⟫ = 1`, `∫ ‖p‖ w < ∞`, `(div(w p) / w)² * w ∈ L¹`, and
`∫ (div(w p) / w)² * w < (locationFisherInfo (sliceDensity w e dt)).toReal + ε`. -/
theorem exists_contDiff_sliceDensity_fisherInfo_lt {n : ℕ} {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw_c2 : ContDiff ℝ 2 w) (hw_pos : ∀ x, 0 < w x) (hw_mass : ∫ x, w x = 1)
    (hw_info : Integrable (fun x ↦ ‖∇ w x‖ ^ 2 / w x) volume)
    (hw_hess : Integrable (fun x ↦ ‖fderiv ℝ (fderiv ℝ w) x‖) volume)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      ContDiff ℝ 1 p ∧ (∀ x, ⟪p x, e⟫_ℝ = 1) ∧
      Integrable (fun x ↦ ‖p x‖ * w x) volume ∧
      Integrable (fun x ↦ (TauCeti.PDE.pointwiseDiv (fun y ↦ w y • p y) x / w x) ^ 2 * w x)
        volume ∧
      ∫ x, (TauCeti.PDE.pointwiseDiv (fun y ↦ w y • p y) x / w x) ^ 2 * w x <
        (locationFisherInfo (volume.withDensity fun t ↦
          ENNReal.ofReal (sliceDensity w e t))).toReal + ε := by
  have hw_c1 : ContDiff ℝ 1 w := hw_c2.of_le (by norm_num)
  have hw_int := integrable_of_integral_eq_one_char hw_mass
  have hw_m : Measurable w := hw_c2.continuous.measurable
  have hw_e := integrable_fderiv_dir_char hw_pos hw_int hw_info he
  have hprob : IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (w x)) :=
    isProbabilityMeasure_withDensity hw_pos hw_mass
  let μw : Measure (EuclideanSpace ℝ (Fin n)) := volume.withDensity fun x ↦ ENNReal.ofReal (w x)
  have : IsProbabilityMeasure μw := hprob
  have hc1_h := (contDiff_one_sliceDensity hw_c2 hw_pos hw_int hw_info hw_hess he).1
  have hc_h : Continuous (sliceDensity w e) := continuous_sliceDensity hw_c1 hw_int he hw_e
  set a : ℝ → ℝ := fun t ↦ deriv (sliceDensity w e) t / sliceDensity w e t
  have ha_cont : Continuous a :=
    (hc1_h.continuous_deriv le_rfl).div hc_h
      fun t ↦ (sliceDensity_pos hw_c1 hw_pos hw_int he hw_e t).ne'
  set b : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ fderiv ℝ w x e / w x
  have hb_cont : Continuous b :=
    ((hw_c1.continuous_fderiv one_ne_zero).clm_apply continuous_const).div hw_c2.continuous
      fun x ↦ (hw_pos x).ne'
  set F₀_fn : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ a ⟪x, e⟫_ℝ - b x
  have ha2w_int := integrable_sliceScore_sq_mul hw_c2 hw_pos hw_mass hw_info hw_hess he
  have hb2w_int := integrable_dirLogDeriv_sq_mul hw_c2 hw_pos hw_info he
  have hF₀_mem : MemLp F₀_fn 2 μw :=
    (memLp_withDensity_of_mul_sq_integrable hw_m hw_pos
      (ha_cont.comp (continuous_id.inner continuous_const)).aestronglyMeasurable ha2w_int).sub
      (memLp_withDensity_of_mul_sq_integrable hw_m hw_pos hb_cont.aestronglyMeasurable hb2w_int)
  set F₀ : Lp ℝ 2 μw := hF₀_mem.toLp F₀_fn
  have mem_cond (q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (hq_c1 : ContDiff ℝ 1 q) (hq_cs : HasCompactSupport q) :
      MemLp (fun x ↦ TauCeti.PDE.pointwiseDiv (fun y ↦ w y • q y) x / w x) 2 μw := by
    set g_q := fun x ↦ TauCeti.PDE.pointwiseDiv (fun y ↦ w y • q y) x / w x
    have hdiv_c0 : Continuous (TauCeti.PDE.pointwiseDiv fun y ↦ w y • q y) :=
      continuousOn_univ.mp (TauCeti.PDE.continuousOn_pointwiseDiv isOpen_univ
        ((hw_c2.of_le one_le_two).smul hq_c1).contDiffOn)
    have hg_cont : Continuous g_q := hdiv_c0.div hw_c2.continuous fun x ↦ (hw_pos x).ne'
    have hg_cs : HasCompactSupport g_q := by
      refine HasCompactSupport.of_support_subset_isCompact hq_cs.isCompact fun x hx ↦ ?_
      rw [Function.mem_support] at hx
      by_contra hnt
      have hpd := pointwiseDiv_smul_eq_zero_of_notMem_tsupport (w := w) hnt
      exact hx (by dsimp only [g_q]; rw [hpd, zero_div])
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp
      (hg_cs.isCompact_range hg_cont).isBounded
    exact MemLp.of_bound
      (hg_cont.aestronglyMeasurable.mono_ac (withDensity_absolutelyContinuous _ _))
      C (ae_of_all _ fun x ↦ hC _ ⟨x, rfl⟩)
  set M_set : Set (Lp ℝ 2 μw) := {G | ∃ q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
    ∃ (hq_c1 : ContDiff ℝ 1 q) (hq_cs : HasCompactSupport q), (∀ x, ⟪q x, e⟫_ℝ = 0) ∧
      G = (mem_cond q hq_c1 hq_cs).toLp
        (fun x ↦ TauCeti.PDE.pointwiseDiv (fun y ↦ w y • q y) x / w x)}
  have hM_zero : (0 : Lp ℝ 2 μw) ∈ M_set := by
    refine ⟨0, contDiff_const, HasCompactSupport.zero, fun _ ↦ inner_zero_left _, ?_⟩
    rw [Lp.ext_iff]
    refine (Lp.coeFn_zero ℝ 2 μw).trans ?_
    refine EventuallyEq.trans (ae_of_all _ fun x ↦ ?_)
      (mem_cond 0 contDiff_const HasCompactSupport.zero).coeFn_toLp.symm
    have h0 : TauCeti.PDE.pointwiseDiv (fun y ↦ w y • (0 : EuclideanSpace ℝ (Fin n))) x = 0 := by
      simp_rw [smul_zero]
      exact TauCeti.PDE.pointwiseDiv_const 0 x
    change (0 : ℝ) =
      TauCeti.PDE.pointwiseDiv (fun y ↦ w y • (0 : EuclideanSpace ℝ (Fin n))) x / w x
    rw [h0, zero_div]
  have hM_add : ∀ {G₁ G₂ : Lp ℝ 2 μw}, G₁ ∈ M_set → G₂ ∈ M_set → G₁ + G₂ ∈ M_set := by
    rintro G₁ G₂ ⟨q₁, hq1_c1, hq1_cs, hq1_orth, rfl⟩ ⟨q₂, hq2_c1, hq2_cs, hq2_orth, rfl⟩
    refine ⟨q₁ + q₂, hq1_c1.add hq2_c1, hq1_cs.add hq2_cs, fun x ↦ by
      rw [Pi.add_apply, inner_add_left, hq1_orth x, hq2_orth x, add_zero], ?_⟩
    rw [Lp.ext_iff]
    have h1 := (mem_cond q₁ hq1_c1 hq1_cs).coeFn_toLp
    have h2 := (mem_cond q₂ hq2_c1 hq2_cs).coeFn_toLp
    have h12 := (mem_cond (q₁ + q₂) (hq1_c1.add hq2_c1) (hq1_cs.add hq2_cs)).coeFn_toLp
    refine EventuallyEq.trans ?_ h12.symm
    filter_upwards [Lp.coeFn_add ((mem_cond q₁ hq1_c1 hq1_cs).toLp _)
      ((mem_cond q₂ hq2_c1 hq2_cs).toLp _), h1, h2] with x hadd hx1 hx2
    rw [hadd, Pi.add_apply, hx1, hx2]
    have hsm : (fun y ↦ w y • (q₁ + q₂) y) = fun y ↦ (w y • q₁ y) + (w y • q₂ y) := by
      ext y; simp [smul_add]
    have hd1 : DifferentiableAt ℝ (fun y ↦ w y • q₁ y) x :=
      ((hw_c2.of_le one_le_two).smul hq1_c1).differentiable one_ne_zero x
    have hd2 : DifferentiableAt ℝ (fun y ↦ w y • q₂ y) x :=
      ((hw_c2.of_le one_le_two).smul hq2_c1).differentiable one_ne_zero x
    rw [hsm, pointwiseDiv_add hd1 hd2, add_div]
  have hM_smul : ∀ (c : ℝ) {G : Lp ℝ 2 μw}, G ∈ M_set → c • G ∈ M_set := by
    rintro c G ⟨q, hq_c1, hq_cs, hq_orth, rfl⟩
    refine ⟨c • q, contDiff_const.smul hq_c1, hq_cs.smul_left, fun x ↦ by
      rw [Pi.smul_apply, inner_smul_left, RCLike.conj_to_real, hq_orth x, mul_zero], ?_⟩
    rw [Lp.ext_iff]
    have h1 := (mem_cond q hq_c1 hq_cs).coeFn_toLp
    have hc := (mem_cond (c • q) (contDiff_const.smul hq_c1) hq_cs.smul_left).coeFn_toLp
    refine EventuallyEq.trans ?_ hc.symm
    filter_upwards [Lp.coeFn_smul c ((mem_cond q hq_c1 hq_cs).toLp _), h1] with x hsm hx1
    rw [hsm, Pi.smul_apply, smul_eq_mul, hx1]
    have hwsm : (fun y ↦ w y • (c • q) y) = fun y ↦ c • (w y • q y) := by
      ext y; rw [Pi.smul_apply, smul_comm]
    have hd : DifferentiableAt ℝ (fun y ↦ w y • q y) x :=
      ((hw_c2.of_le one_le_two).smul hq_c1).differentiable one_ne_zero x
    rw [hwsm, pointwiseDiv_const_smul c hd, mul_div_assoc]
  set M : Submodule ℝ (Lp ℝ 2 μw) :=
    { carrier := M_set
      zero_mem' := hM_zero
      add_mem' := hM_add
      smul_mem' := hM_smul }
  have hM_mem : ∀ (q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
      ContDiff ℝ 1 q → HasCompactSupport q → (∀ x, ⟪q x, e⟫_ℝ = 0) →
      ∃ gLp ∈ M, (gLp : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume]
        fun x ↦ TauCeti.PDE.pointwiseDiv (fun y ↦ w y • q y) x / w x := by
    intro q hq_c1 hq_cs hq_orth
    refine ⟨(mem_cond q hq_c1 hq_cs).toLp _,
      ⟨q, hq_c1, hq_cs, hq_orth, rfl⟩, ?_⟩
    exact (volume_ac_withDensity_pos hw_m hw_pos).ae_eq (mem_cond q hq_c1 hq_cs).coeFn_toLp
  have hF₀_perp_perp : F₀ ∈ Mᗮᗮ :=
    inner_discrepancy_eq_zero_of_orth hw_c2 hw_pos hw_mass hw_info hw_hess he M hM_mem F₀
      hF₀_mem.coeFn_toLp
  have hF₀_cl : F₀ ∈ M.topologicalClosure := by
    rwa [← Submodule.orthogonal_orthogonal_eq_closure]
  change F₀ ∈ closure (M : Set (Lp ℝ 2 μw)) at hF₀_cl
  rw [Metric.mem_closure_iff] at hF₀_cl
  obtain ⟨G, hGM, hdist⟩ := hF₀_cl (Real.sqrt ε) (Real.sqrt_pos.mpr hε)
  rcases hGM with ⟨q, hq_c1, hq_cs, hq_orth, rfl⟩
  set p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ e + q x
  have hp_c1 : ContDiff ℝ 1 p := contDiff_const.add hq_c1
  have hp_orth : ∀ x, ⟪p x, e⟫_ℝ = 1 := fun x ↦ by
    dsimp only [p]
    rw [inner_add_left, real_inner_self_eq_norm_sq, he, one_pow, hq_orth x, add_zero]
  obtain ⟨Cq, hCq⟩ := isBounded_iff_forall_norm_le.mp
    (hq_cs.isCompact_range hq_c1.continuous).isBounded
  have hCq_le : ∀ x, ‖q x‖ ≤ max Cq 0 := fun x ↦ (hCq _ ⟨x, rfl⟩).trans (le_max_left _ _)
  have hp_int : Integrable (fun x ↦ ‖p x‖ * w x) volume := by
    have hbound : Integrable (fun x ↦ (1 + max Cq 0) * w x) volume :=
      hw_int.const_mul (1 + max Cq 0)
    have hm : AEStronglyMeasurable (fun x ↦ ‖p x‖ * w x) volume :=
      (hp_c1.continuous.norm.mul hw_c2.continuous).aestronglyMeasurable
    refine hbound.mono' hm (ae_of_all _ fun x ↦ ?_)
    have hwx := (hw_pos x).le
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) hwx)]
    have hnp : ‖p x‖ ≤ 1 + max Cq 0 := by
      calc ‖e + q x‖ ≤ ‖e‖ + ‖q x‖ := norm_add_le _ _
        _ ≤ 1 + max Cq 0 := by rw [he]; exact add_le_add le_rfl (hCq_le x)
    exact mul_le_mul_of_nonneg_right hnp hwx
  have hp_div : MeasureTheory.HasWeakDivergence volume (fun x ↦ w x • p x)
      (TauCeti.PDE.pointwiseDiv fun y ↦ w y • p y) :=
    ((hw_c2.of_le one_le_two).smul hp_c1).hasWeakDivergence
  have hdiv_eq : ∀ x, TauCeti.PDE.pointwiseDiv (fun y ↦ w y • p y) x / w x =
      b x + TauCeti.PDE.pointwiseDiv (fun y ↦ w y • q y) x / w x := fun x ↦ by
    have hsm : (fun y ↦ w y • p y) = fun y ↦ (w y • e) + (w y • q y) := by
      ext y; dsimp only [p]; simp [smul_add]
    have hd1 : DifferentiableAt ℝ (fun y ↦ w y • e) x :=
      ((hw_c2.of_le one_le_two).smul contDiff_const).differentiable one_ne_zero x
    have hd2 : DifferentiableAt ℝ (fun y ↦ w y • q y) x :=
      ((hw_c2.of_le one_le_two).smul hq_c1).differentiable one_ne_zero x
    rw [hsm, pointwiseDiv_add hd1 hd2,
      MeasureTheory.pointwiseDiv_smul_const ((hw_c2.of_le one_le_two).differentiable one_ne_zero x),
      add_div]
  have hg_mem := mem_cond q hq_c1 hq_cs
  have hJ_int : Integrable (fun x ↦
      (TauCeti.PDE.pointwiseDiv (fun y ↦ w y • p y) x / w x) ^ 2 * w x) volume := by
    have hgq_int : Integrable (fun x ↦
        (TauCeti.PDE.pointwiseDiv (fun y ↦ w y • q y) x / w x) ^ 2 * w x) volume := by
      have hm := hg_mem
      rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable,
        integrable_withDensity_iff_integrable_smul' hw_m.ennreal_ofReal
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hm
      exact hm.congr (ae_of_all _ fun x ↦ by
        dsimp only; rw [smul_eq_mul, ENNReal.toReal_ofReal (hw_pos x).le, mul_comm])
    have h2 : Integrable (fun x ↦ 2 * b x ^ 2 * w x +
        2 * (TauCeti.PDE.pointwiseDiv (fun y ↦ w y • q y) x / w x) ^ 2 * w x) volume :=
      ((hb2w_int.const_mul 2).add (hgq_int.const_mul 2)).congr (ae_of_all _ fun x ↦ by
        dsimp only [Pi.add_apply]; ring)
    have hmeas : AEStronglyMeasurable (fun x ↦
        (TauCeti.PDE.pointwiseDiv (fun y ↦ w y • p y) x / w x) ^ 2 * w x) volume := by
      have hc0 := continuousOn_univ.mp (TauCeti.PDE.continuousOn_pointwiseDiv isOpen_univ
        ((hw_c2.of_le one_le_two).smul hp_c1).contDiffOn)
      exact (((hc0.div hw_c2.continuous fun x ↦ (hw_pos x).ne').pow 2).mul
        hw_c2.continuous).aestronglyMeasurable
    refine h2.mono' hmeas (ae_of_all _ fun x ↦ ?_)
    have hwx := (hw_pos x).le
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hwx), hdiv_eq x]
    nlinarith [sq_nonneg (b x - TauCeti.PDE.pointwiseDiv (fun y ↦ w y • q y) x / w x)]
  have hdef := integral_sub_sliceScore_sq_eq_of_hasWeakDivergence hw_c2 hw_pos hw_mass hw_info
    hw_hess he hp_orth hp_int hp_div hJ_int
  have hnorm_sq : ‖F₀ - hg_mem.toLp
        (fun x ↦ TauCeti.PDE.pointwiseDiv (fun y ↦ w y • q y) x / w x)‖ ^ 2 =
      ∫ x, (TauCeti.PDE.pointwiseDiv (fun y ↦ w y • p y) x / w x - a ⟪x, e⟫_ℝ) ^ 2 * w x := by
    set G₀ := hg_mem.toLp (fun x ↦ TauCeti.PDE.pointwiseDiv (fun y ↦ w y • q y) x / w x)
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hsub_ae : ((F₀ - G₀ : Lp ℝ 2 μw) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[μw]
        fun x ↦ F₀_fn x - TauCeti.PDE.pointwiseDiv (fun y ↦ w y • q y) x / w x := by
      filter_upwards [Lp.coeFn_sub F₀ G₀, hF₀_mem.coeFn_toLp, hg_mem.coeFn_toLp] with
        x hsub hfx hgx
      rw [hsub, Pi.sub_apply, hfx, hgx]
    rw [integral_congr_ae (hsub_ae.mono fun x hx ↦ by
      rw [hx, RCLike.inner_apply', starRingEnd_apply, star_trivial]),
      integral_withDensity_mul_eq hw_m hw_pos]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have hdiv_x := hdiv_eq x
    dsimp only [F₀_fn]
    rw [hdiv_x]
    ring
  have hsq_lt : ‖F₀ - hg_mem.toLp
      (fun x ↦ TauCeti.PDE.pointwiseDiv (fun y ↦ w y • q y) x / w x)‖ ^ 2 < ε := by
    rw [← Real.sq_sqrt hε.le]
    have hnn : 0 ≤ ‖F₀ - hg_mem.toLp
        (fun x ↦ TauCeti.PDE.pointwiseDiv (fun y ↦ w y • q y) x / w x)‖ := norm_nonneg _
    have hlt : ‖F₀ - hg_mem.toLp
        (fun x ↦ TauCeti.PDE.pointwiseDiv (fun y ↦ w y • q y) x / w x)‖ < Real.sqrt ε := by
      simpa [dist_eq_norm] using hdist
    exact sq_lt_sq' (by linarith) hlt
  refine ⟨p, hp_c1, hp_orth, hp_int, hJ_int, ?_⟩
  linarith

/-- Set of `C¹` variational Fisher energies `∫ (div(w p)/w)² * w` attained by admissible
continuously differentiable vector fields `p` satisfying `⟪p x, e⟫ = 1`, `∫ ‖p‖ w < ∞`, and
`(div(w p) / w)² * w ∈ L¹`. -/
@[expose]
noncomputable def sliceVariationalEnergySet {n : ℕ} (w : EuclideanSpace ℝ (Fin n) → ℝ)
    (e : EuclideanSpace ℝ (Fin n)) : Set ℝ :=
  {Jp : ℝ | ∃ p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
    ContDiff ℝ 1 p ∧ (∀ x, ⟪p x, e⟫_ℝ = 1) ∧
    Integrable (fun x ↦ ‖p x‖ * w x) volume ∧
    Integrable (fun x ↦ (TauCeti.PDE.pointwiseDiv (fun y ↦ w y • p y) x / w x) ^ 2 * w x) volume ∧
    Jp = ∫ x, (TauCeti.PDE.pointwiseDiv (fun y ↦ w y • p y) x / w x) ^ 2 * w x}

/-- Definitional unfolding of `InformationTheory.sliceVariationalEnergySet`. -/
lemma sliceVariationalEnergySet_def {n : ℕ} (w : EuclideanSpace ℝ (Fin n) → ℝ)
    (e : EuclideanSpace ℝ (Fin n)) :
    sliceVariationalEnergySet w e =
      {Jp : ℝ | ∃ p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
        ContDiff ℝ 1 p ∧ (∀ x, ⟪p x, e⟫_ℝ = 1) ∧
        Integrable (fun x ↦ ‖p x‖ * w x) volume ∧
        Integrable (fun x ↦ (TauCeti.PDE.pointwiseDiv (fun y ↦ w y • p y) x / w x) ^ 2 * w x)
          volume ∧
        Jp = ∫ x, (TauCeti.PDE.pointwiseDiv (fun y ↦ w y • p y) x / w x) ^ 2 * w x} := rfl

/-- Membership criterion for `InformationTheory.sliceVariationalEnergySet`. -/
theorem mem_sliceVariationalEnergySet_iff {n : ℕ} (w : EuclideanSpace ℝ (Fin n) → ℝ)
    (e : EuclideanSpace ℝ (Fin n)) (Jp : ℝ) :
    Jp ∈ sliceVariationalEnergySet w e ↔
      ∃ p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
        ContDiff ℝ 1 p ∧ (∀ x, ⟪p x, e⟫_ℝ = 1) ∧
        Integrable (fun x ↦ ‖p x‖ * w x) volume ∧
        Integrable (fun x ↦ (TauCeti.PDE.pointwiseDiv (fun y ↦ w y • p y) x / w x) ^ 2 * w x)
          volume ∧
        Jp = ∫ x, (TauCeti.PDE.pointwiseDiv (fun y ↦ w y • p y) x / w x) ^ 2 * w x := Iff.rfl

/-- Under `‖e‖ = 1`, `sliceVariationalEnergySet w e` is nonempty (witnessed by the constant field
`fun _ ↦ e` or by `ε`-approximation). -/
theorem nonempty_sliceVariationalEnergySet {n : ℕ} {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw_c2 : ContDiff ℝ 2 w) (hw_pos : ∀ x, 0 < w x) (hw_mass : ∫ x, w x = 1)
    (hw_info : Integrable (fun x ↦ ‖∇ w x‖ ^ 2 / w x) volume)
    (hw_hess : Integrable (fun x ↦ ‖fderiv ℝ (fderiv ℝ w) x‖) volume)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) :
    (sliceVariationalEnergySet w e).Nonempty := by
  obtain ⟨p, hp1, hp2, hp3, hp4, _⟩ :=
    exists_contDiff_sliceDensity_fisherInfo_lt hw_c2 hw_pos hw_mass hw_info hw_hess he zero_lt_one
  exact ⟨_, p, hp1, hp2, hp3, hp4, rfl⟩

/-- Every element of `sliceVariationalEnergySet w e` is nonnegative, hence the set is bounded below
by `(0 : ℝ)` (and by `(locationFisherInfo (sliceDensity w e dt)).toReal`). -/
theorem bddBelow_sliceVariationalEnergySet {n : ℕ} {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw_pos : ∀ x, 0 < w x) (e : EuclideanSpace ℝ (Fin n)) :
    BddBelow (sliceVariationalEnergySet w e) := by
  refine ⟨0, ?_⟩
  rintro Jp ⟨p, -, -, -, -, rfl⟩
  exact integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (hw_pos x).le

/-- **Real-valued unconditional `C¹` variational characterization**:
`(locationFisherInfo (h dt)).toReal = sInf (sliceVariationalEnergySet w e)`, with explicit
`Nonempty` and `BddBelow` guarantees (`nonempty_sliceVariationalEnergySet`,
`bddBelow_sliceVariationalEnergySet`). -/
theorem toReal_locationFisherInfo_sliceDensity_eq_sInf {n : ℕ}
    {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw_c2 : ContDiff ℝ 2 w) (hw_pos : ∀ x, 0 < w x) (hw_mass : ∫ x, w x = 1)
    (hw_info : Integrable (fun x ↦ ‖∇ w x‖ ^ 2 / w x) volume)
    (hw_hess : Integrable (fun x ↦ ‖fderiv ℝ (fderiv ℝ w) x‖) volume)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) :
    (locationFisherInfo (volume.withDensity fun t ↦
        ENNReal.ofReal (sliceDensity w e t))).toReal =
      sInf (sliceVariationalEnergySet w e) := by
  have hne := nonempty_sliceVariationalEnergySet hw_c2 hw_pos hw_mass hw_info hw_hess he
  refine le_antisymm ?_ ?_
  · refine le_csInf hne ?_
    rintro Jp ⟨p, hp1, hp2, hp3, hp4, rfl⟩
    exact toReal_locationFisherInfo_sliceDensity_le hw_c2 hw_pos hw_mass hw_info hw_hess
      he hp1 hp2 hp3 hp4
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨p, hp1, hp2, hp3, hp4, hlt⟩ :=
      exists_contDiff_sliceDensity_fisherInfo_lt hw_c2 hw_pos hw_mass hw_info hw_hess he hε
    have hmem : (∫ x, (TauCeti.PDE.pointwiseDiv (fun y ↦ w y • p y) x / w x) ^ 2 * w x) ∈
        sliceVariationalEnergySet w e := ⟨p, hp1, hp2, hp3, hp4, rfl⟩
    exact (csInf_le (bddBelow_sliceVariationalEnergySet hw_pos e) hmem).trans hlt.le

/-- **Extended-real unconditional `C¹` variational characterization**:
`locationFisherInfo (h dt) = ⨅ p, ∫⁻ ENNReal.ofReal ((div(w p) / w)² * w)` over all `C¹` vector
fields `p` satisfying `⟪p x, e⟫ = 1` and `∫ ‖p‖ w < ∞`. -/
theorem locationFisherInfo_sliceDensity_eq_iInf {n : ℕ} {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw_c2 : ContDiff ℝ 2 w) (hw_pos : ∀ x, 0 < w x) (hw_mass : ∫ x, w x = 1)
    (hw_info : Integrable (fun x ↦ ‖∇ w x‖ ^ 2 / w x) volume)
    (hw_hess : Integrable (fun x ↦ ‖fderiv ℝ (fderiv ℝ w) x‖) volume)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) :
    locationFisherInfo (volume.withDensity fun t ↦ ENNReal.ofReal (sliceDensity w e t)) =
      ⨅ (p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
        (_ : ContDiff ℝ 1 p) (_ : ∀ x, ⟪p x, e⟫_ℝ = 1)
        (_ : Integrable (fun x ↦ ‖p x‖ * w x) volume),
        ∫⁻ x, ENNReal.ofReal
          ((TauCeti.PDE.pointwiseDiv (fun y ↦ w y • p y) x / w x) ^ 2 * w x) := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun p ↦ le_iInf fun hp1 ↦ le_iInf fun hp2 ↦ le_iInf fun hp3 ↦ ?_
    exact locationFisherInfo_sliceDensity_le hw_c2 hw_pos hw_mass hw_info hw_hess he hp1 hp2 hp3
  · have hlt_top := (hasLocationScore_sliceDensity hw_c2 hw_pos hw_mass hw_info hw_hess
      he).locationFisherInfo_ne_top
    rw [← ENNReal.ofReal_toReal hlt_top]
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    obtain ⟨p, hp1, hp2, hp3, hp4, hlt⟩ := exists_contDiff_sliceDensity_fisherInfo_lt
      hw_c2 hw_pos hw_mass hw_info hw_hess he (NNReal.coe_pos.mpr hε)
    have hnn : ∀ᵐ x ∂volume,
        0 ≤ (TauCeti.PDE.pointwiseDiv (fun y ↦ w y • p y) x / w x) ^ 2 * w x :=
      ae_of_all _ fun x ↦ mul_nonneg (sq_nonneg _) (hw_pos x).le
    have hl_le : (⨅ (p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
        (_ : ContDiff ℝ 1 p) (_ : ∀ x, ⟪p x, e⟫_ℝ = 1)
        (_ : Integrable (fun x ↦ ‖p x‖ * w x) volume),
        ∫⁻ x, ENNReal.ofReal
          ((TauCeti.PDE.pointwiseDiv (fun y ↦ w y • p y) x / w x) ^ 2 * w x)) ≤
        ∫⁻ x, ENNReal.ofReal
          ((TauCeti.PDE.pointwiseDiv (fun y ↦ w y • p y) x / w x) ^ 2 * w x) :=
      iInf_le_of_le p (iInf_le_of_le hp1 (iInf_le_of_le hp2 (iInf_le _ hp3)))
    refine hl_le.trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hp4 hnn]
    calc ENNReal.ofReal (∫ x, (TauCeti.PDE.pointwiseDiv (fun y ↦ w y • p y) x / w x) ^ 2 * w x)
        ≤ ENNReal.ofReal
          ((locationFisherInfo (volume.withDensity fun t ↦
            ENNReal.ofReal (sliceDensity w e t))).toReal + (ε : ℝ)) :=
          ENNReal.ofReal_le_ofReal hlt.le
      _ ≤ ENNReal.ofReal (locationFisherInfo (volume.withDensity fun t ↦
            ENNReal.ofReal (sliceDensity w e t))).toReal + ENNReal.ofReal (ε : ℝ) :=
          ENNReal.ofReal_add_le
      _ = ENNReal.ofReal (locationFisherInfo (volume.withDensity fun t ↦
            ENNReal.ofReal (sliceDensity w e t))).toReal + (ε : ℝ≥0∞) := by
          simp

end VariationalCharacterization

end InformationTheory
