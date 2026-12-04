/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.FisherInformation.Location
public import PaperLib.InformationTheory.FisherInformation.Variational.WeakDivergence

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.Analysis.Calculus.Gradient

/-!
# Hyperplane Slice Density, Regularity, and Variational Fisher Information Lower Bound

This module develops the marginal hyperplane density and the weak/classical lower bound for
the Artstein–Ball–Barthe–Naor variational characterization of continuous Fisher information on
`EuclideanSpace ℝ (Fin n)`:

- **Hyperplane Marginal Density** (`InformationTheory`):
  - `InformationTheory.sliceDensity` (`_def`, `_apply`, `_nonneg`, `integrable_sliceDensity`,
    `integral_sliceDensity`, `integral_sliceDensity_mul`,
    `map_inner_withDensity_eq_withDensity_sliceDensity`): hyperplane marginal density
    `h(t) = ∫_{t e + e^⊥} w`.
- **Slice Regularity & Score Identification**:
  - `InformationTheory.continuous_sliceIntegral_of_deriv_integrable`,
    `InformationTheory.continuous_sliceDensity`,
    `InformationTheory.sliceDensity_pos`, `InformationTheory.hasDerivAt_sliceDensity`,
    `InformationTheory.contDiff_one_sliceDensity`,
    `InformationTheory.integrable_deriv_sliceDensity`,
    `InformationTheory.integrable_fisherIntegrand_sliceDensity`,
    `InformationTheory.hasLocationScore_sliceDensity`,
    `InformationTheory.locationFisherInfo_sliceDensity_eq`,
    `InformationTheory.toReal_locationFisherInfo_sliceDensity_eq`.
- **Variational Lower Bound**:
  - `InformationTheory.integral_sub_sliceScore_sq_eq_of_hasWeakDivergence`: exact `L²(w dx)`
    projection defect identity `∫ (D/w - h'/h ∘ ⟪·,e⟫)² w = ∫ (D/w)² w - J(h)`.
  - `InformationTheory.locationFisherInfo_sliceDensity_le_of_hasWeakDivergence`,
    `InformationTheory.toReal_locationFisherInfo_sliceDensity_le_of_hasWeakDivergence`,
    `InformationTheory.locationFisherInfo_sliceDensity_le`,
    `InformationTheory.toReal_locationFisherInfo_sliceDensity_le`: weak and classical `C¹`
    variational Fisher information lower bounds `J(h) ≤ ∫ (div(w p)/w)² w`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace Topology

namespace InformationTheory

section SliceDensity

/-- Marginal probability density `h(t) = ∫_{t e + e^⊥} w` of `w : EuclideanSpace ℝ (Fin n) → ℝ`
along unit direction `e`. -/
noncomputable def sliceDensity {n : ℕ} (w : EuclideanSpace ℝ (Fin n) → ℝ)
    (e : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  ∫ y : ↥(MeasureTheory.orthogonalHyperplane e), w (t • e + y.1)

/-- Definitional unfolding of `InformationTheory.sliceDensity`. -/
lemma sliceDensity_def {n : ℕ} (w : EuclideanSpace ℝ (Fin n) → ℝ)
    (e : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    sliceDensity w e t =
      ∫ y : ↥(MeasureTheory.orthogonalHyperplane e), w (t • e + y.1) := by rfl

/-- Pointwise evaluation of `InformationTheory.sliceDensity`. -/
@[simp, grind =]
theorem sliceDensity_apply {n : ℕ} (w : EuclideanSpace ℝ (Fin n) → ℝ)
    (e : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    sliceDensity w e t =
      ∫ y : ↥(MeasureTheory.orthogonalHyperplane e), w (t • e + y.1) := by rfl

/-- Nonnegativity of `sliceDensity w e`. -/
theorem sliceDensity_nonneg {n : ℕ} {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw_nn : ∀ x, 0 ≤ w x) (e : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    0 ≤ sliceDensity w e t :=
  integral_nonneg fun y ↦ hw_nn (t • e + y.1)

/-- For `w ∈ L¹(ℝⁿ)` and `‖e‖ = 1`, `sliceDensity w e` belongs to `L¹(ℝ)`. -/
theorem integrable_sliceDensity {n : ℕ} {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : Integrable w volume) {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) :
    Integrable (sliceDensity w e) volume :=
  integrable_comp_orthogonalSlice_left e he hw

/-- Integrating `sliceDensity w e` over `ℝ` recovers `∫ x, w x`. -/
theorem integral_sliceDensity {n : ℕ} {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : Integrable w volume) {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) :
    ∫ t, sliceDensity w e t = ∫ x, w x :=
  (integral_comp_orthogonalSlice e he hw).symm

/-- Weighted slice identity `∫ t, sliceDensity w e t * g t = ∫ x, w x * g ⟪x, e⟫_ℝ` for integrable
`x ↦ w x * g ⟪x, e⟫_ℝ`. -/
theorem integral_sliceDensity_mul {n : ℕ} {w : EuclideanSpace ℝ (Fin n) → ℝ}
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) {g : ℝ → ℝ}
    (hwg : Integrable (fun x ↦ w x * g ⟪x, e⟫_ℝ) volume) :
    ∫ t, sliceDensity w e t * g t = ∫ x, w x * g ⟪x, e⟫_ℝ := by
  rw [integral_comp_orthogonalSlice e he hwg]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  simp_rw [inner_smul_add_orthogonalHyperplane e he t]
  rw [sliceDensity_apply, integral_mul_const]

/-- Pushing forward `w dx` along the projection `x ↦ ⟪x, e⟫_ℝ` produces the Lebesgue density
measure `sliceDensity w e dt`. -/
theorem map_inner_withDensity_eq_withDensity_sliceDensity {n : ℕ}
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw_m : Measurable w) (hw_nn : ∀ x, 0 ≤ w x)
    (hw_int : Integrable w volume) {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) :
    (volume.withDensity fun x ↦ ENNReal.ofReal (w x)).map (fun x ↦ ⟪x, e⟫_ℝ) =
      volume.withDensity fun t ↦ ENNReal.ofReal (sliceDensity w e t) := by
  ext A hA
  have hproj_m : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪x, e⟫_ℝ) :=
    (continuous_id.inner continuous_const).measurable
  rw [Measure.map_apply hproj_m hA, withDensity_apply _ (hproj_m hA),
    withDensity_apply _ hA]
  have hmp := measurePreserving_orthogonalSliceMeasurableEquiv e he
  have hind : (fun sy : ℝ × ↥(orthogonalHyperplane e) ↦
      ((fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪x, e⟫_ℝ) ⁻¹' A).indicator
        (fun x ↦ ENNReal.ofReal (w x)) (orthogonalSliceMeasurableEquiv e he sy)) =
      fun sy ↦ A.indicator (fun t ↦ ENNReal.ofReal (w (t • e + sy.2.1))) sy.1 := by
    classical
    ext sy
    rw [Set.indicator_apply, Set.indicator_apply, orthogonalSliceMeasurableEquiv_apply]
    simp [inner_smul_add_orthogonalHyperplane e he]
  rw [← lintegral_indicator (hproj_m hA), ← lintegral_indicator hA,
    ← hmp.lintegral_comp_emb (orthogonalSliceMeasurableEquiv e he).measurableEmbedding, hind]
  have hprod_m : Measurable fun sy : ℝ × ↥(orthogonalHyperplane e) ↦
      A.indicator (fun t ↦ ENNReal.ofReal (w (t • e + sy.2.1))) sy.1 := by
    refine Measurable.indicator ?_ (hA.preimage measurable_fst)
    exact (hw_m.comp ((continuous_fst.smul continuous_const).add
      (continuous_subtype_val.comp continuous_snd)).measurable).ennreal_ofReal
  rw [lintegral_prod _ hprod_m.aemeasurable]
  refine lintegral_congr_ae ?_
  have h_ae := ae_integrable_comp_orthogonalSlice e he hw_int
  filter_upwards [h_ae] with t ht
  by_cases htA : t ∈ A
  · simp only [Set.indicator_of_mem htA, sliceDensity_apply]
    exact (ofReal_integral_eq_lintegral_ofReal ht (ae_of_all _ fun y ↦ hw_nn _)).symm
  · simp [Set.indicator_of_notMem htA]

end SliceDensity

section SliceRegularity

private lemma integrable_of_integral_eq_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : ∫ x, f x ∂μ = 1) : Integrable f μ := by
  by_contra hni; rw [integral_undef hni] at hf; exact zero_ne_one hf

/-- If `w > 0`, `w ∈ L¹`, and `‖∇ w‖² / w ∈ L¹`, then `‖fderiv ℝ w‖ ∈ L¹`. -/
theorem integrable_norm_fderiv_of_fisherInfo {n : ℕ} {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw_pos : ∀ x, 0 < w x) (hw_int : Integrable w volume)
    (hw_info : Integrable (fun x ↦ ‖∇ w x‖ ^ 2 / w x) volume) :
    Integrable (fun x ↦ ‖fderiv ℝ w x‖) volume := by
  have hbound : Integrable (fun x ↦ 2⁻¹ * (‖∇ w x‖ ^ 2 / w x + w x)) volume :=
    (hw_info.add hw_int).const_mul 2⁻¹
  refine hbound.mono' (measurable_fderiv ℝ w).norm.aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _), ← TauCeti.norm_gradient_eq_norm_fderiv]
  have hwx : 0 < w x := hw_pos x
  have hnonneg : 0 ≤ (‖∇ w x‖ / Real.sqrt (w x) - Real.sqrt (w x)) ^ 2 := sq_nonneg _
  have hs : Real.sqrt (w x) ≠ 0 := (Real.sqrt_pos.mpr hwx).ne'
  have hsq : Real.sqrt (w x) ^ 2 = w x := Real.sq_sqrt hwx.le
  nlinarith [div_mul_cancel₀ (‖∇ w x‖) hs,
    show (‖∇ w x‖ / Real.sqrt (w x)) ^ 2 = ‖∇ w x‖ ^ 2 / w x by rw [div_pow, hsq]]

private lemma exists_mem_Icc_of_ae {t₀ : ℝ} {P : ℝ → Prop} (hP : ∀ᵐ s : ℝ ∂volume, P s) :
    ∃ s₀ ∈ Set.Icc (t₀ - 1) (t₀ + 1), P s₀ := by
  have hvol : volume (Set.Icc (t₀ - 1) (t₀ + 1)) ≠ 0 := by
    rw [Real.volume_Icc, show t₀ + 1 - (t₀ - 1) = (2 : ℝ) by ring]
    norm_num
  have h0 : volume {s : ℝ | ¬ P s} = 0 := ae_iff.mp hP
  by_contra! hnot
  have hsub : Set.Icc (t₀ - 1) (t₀ + 1) ⊆ {s : ℝ | ¬ P s} := fun s hs ↦ hnot s hs
  exact hvol (measure_mono_null hsub h0)

/-- General hyperplane slice FTC regularity lemma: if `g : E → ℝ` is `C¹` with `g ∈ L¹` and
directional derivative `∂_e g ∈ L¹` along unit `e`, then every slice `y ↦ g (t • e + y.1)` is
integrable on `H_e`, each compact interval `[t₀ - 1, t₀ + 1]` admits a uniform `L¹(H_e)`
dominator, and `t ↦ ∫ y : H_e, g (t • e + y.1)` is continuous on `ℝ`. -/
theorem continuous_sliceIntegral_of_deriv_integrable {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ 1 g)
    (hg_int : Integrable g volume) {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    (hg_der : Integrable (fun x ↦ fderiv ℝ g x e) volume) :
    (∀ t : ℝ, Integrable (fun y : ↥(orthogonalHyperplane e) ↦ g (t • e + y.1)) volume) ∧
      (∀ t₀ : ℝ, ∃ bound : ↥(orthogonalHyperplane e) → ℝ,
        Integrable bound volume ∧
          ∀ t ∈ Set.Icc (t₀ - 1) (t₀ + 1),
            ∀ y : ↥(orthogonalHyperplane e), ‖g (t • e + y.1)‖ ≤ bound y) ∧
      Continuous (fun t : ℝ ↦ ∫ y : ↥(orthogonalHyperplane e), g (t • e + y.1)) := by
  have hdom : ∀ t₀ : ℝ, ∃ bound : ↥(orthogonalHyperplane e) → ℝ,
      Integrable bound volume ∧
        ∀ t ∈ Set.Icc (t₀ - 1) (t₀ + 1),
          ∀ y : ↥(orthogonalHyperplane e), ‖g (t • e + y.1)‖ ≤ bound y := by
    intro t₀
    have hg_ae := ae_integrable_comp_orthogonalSlice e he hg_int
    obtain ⟨s₀, hs₀, hs₀_int⟩ := exists_mem_Icc_of_ae (t₀ := t₀) hg_ae
    have hprod_der : Integrable (fun sy : ℝ × ↥(orthogonalHyperplane e) ↦
        Set.indicator (Set.Ioc (t₀ - 1) (t₀ + 1)) (fun _ ↦ (1 : ℝ)) sy.1 *
          |fderiv ℝ g (sy.1 • e + sy.2.1) e|) (volume.prod volume) := by
      have hmp := measurePreserving_orthogonalSliceMeasurableEquiv e he
      have hfull : Integrable (fun sy : ℝ × ↥(orthogonalHyperplane e) ↦
          |fderiv ℝ g (sy.1 • e + sy.2.1) e|) (volume.prod volume) :=
        ((hmp.integrable_comp_emb (orthogonalSliceMeasurableEquiv e he).measurableEmbedding).mpr
          hg_der.abs)
      refine hfull.mono' ?_ (ae_of_all _ fun sy ↦ ?_)
      · have hind_m : AEStronglyMeasurable
            (fun sy : ℝ × ↥(orthogonalHyperplane e) ↦
              Set.indicator (Set.Ioc (t₀ - 1) (t₀ + 1)) (fun _ ↦ (1 : ℝ)) sy.1)
            (volume.prod volume) :=
          ((measurable_const.indicator measurableSet_Ioc).comp
            measurable_fst).aestronglyMeasurable
        exact hind_m.mul hfull.aestronglyMeasurable
      · by_cases h1 : sy.1 ∈ Set.Ioc (t₀ - 1) (t₀ + 1)
        · simp [Set.indicator_of_mem h1, Real.norm_of_nonneg (abs_nonneg _)]
        · simp [Set.indicator_of_notMem h1]
    have htail_int : Integrable (fun y : ↥(orthogonalHyperplane e) ↦
        ∫ r : ℝ in t₀ - 1..t₀ + 1, |fderiv ℝ g (r • e + y.1) e|) volume := by
      refine hprod_der.integral_prod_right.congr (ae_of_all _ fun y ↦ ?_)
      dsimp only
      rw [intervalIntegral.integral_of_le (by linarith),
        ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (ae_of_all _ fun r ↦ ?_)
      by_cases hIoc : r ∈ Set.Ioc (t₀ - 1) (t₀ + 1)
      · simp [Set.indicator_of_mem hIoc]
      · simp [Set.indicator_of_notMem hIoc]
    refine ⟨fun y ↦ ‖g (s₀ • e + y.1)‖ +
        ∫ r : ℝ in t₀ - 1..t₀ + 1, |fderiv ℝ g (r • e + y.1) e|,
      hs₀_int.norm.add htail_int, fun t ht y ↦ ?_⟩
    have hd (r : ℝ) : HasDerivAt (fun s : ℝ ↦ g (s • e + y.1))
        (fderiv ℝ g (r • e + y.1) e) r := by
      have hl : HasDerivAt (fun s : ℝ ↦ s • e + y.1) e r := by
        simpa using ((hasDerivAt_id r).smul_const e).add_const y.1
      simpa [Function.comp_def] using
        (hg.differentiable one_ne_zero (r • e + y.1)).hasFDerivAt.comp_hasDerivAt r hl
    have hcont : Continuous fun r : ℝ ↦ fderiv ℝ g (r • e + y.1) e :=
      ((hg.continuous_fderiv one_ne_zero).comp
        ((continuous_id.smul continuous_const).add continuous_const)).clm_apply continuous_const
    have hftc : g (t • e + y.1) - g (s₀ • e + y.1) =
        ∫ r : ℝ in s₀..t, fderiv ℝ g (r • e + y.1) e :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hd r)
        (hcont.intervalIntegrable s₀ t)).symm
    have hseg : ‖∫ r : ℝ in s₀..t, fderiv ℝ g (r • e + y.1) e‖ ≤
        ∫ r : ℝ in t₀ - 1..t₀ + 1, |fderiv ℝ g (r • e + y.1) e| := by
      have hint_full : IntervalIntegrable (fun r ↦ |fderiv ℝ g (r • e + y.1) e|)
          volume (t₀ - 1) (t₀ + 1) := hcont.abs.intervalIntegrable _ _
      rcases le_total s₀ t with hst | hts
      · refine (intervalIntegral.norm_integral_le_integral_norm hst).trans ?_
        simpa only [Real.norm_eq_abs] using intervalIntegral.integral_mono_interval
          (by linarith [hs₀.1]) hst (by linarith [ht.2])
          (ae_of_all _ fun _ ↦ abs_nonneg _) hint_full
      · rw [intervalIntegral.integral_symm, norm_neg]
        refine (intervalIntegral.norm_integral_le_integral_norm hts).trans ?_
        simpa only [Real.norm_eq_abs] using intervalIntegral.integral_mono_interval
          (by linarith [ht.1]) hts (by linarith [hs₀.2])
          (ae_of_all _ fun _ ↦ abs_nonneg _) hint_full
    have htri : ‖g (t • e + y.1)‖ ≤
        ‖g (s₀ • e + y.1)‖ + ‖g (t • e + y.1) - g (s₀ • e + y.1)‖ := by
      calc ‖g (t • e + y.1)‖
          = ‖g (s₀ • e + y.1) + (g (t • e + y.1) - g (s₀ • e + y.1))‖ := by ring_nf
        _ ≤ ‖g (s₀ • e + y.1)‖ + ‖g (t • e + y.1) - g (s₀ • e + y.1)‖ := norm_add_le _ _
    rw [hftc] at htri
    exact htri.trans (add_le_add le_rfl hseg)
  have hint_all : ∀ t : ℝ,
      Integrable (fun y : ↥(orthogonalHyperplane e) ↦ g (t • e + y.1)) volume := by
    intro t
    obtain ⟨bound, hbound, hle⟩ := hdom t
    have hmeas : AEStronglyMeasurable
        (fun y : ↥(orthogonalHyperplane e) ↦ g (t • e + y.1)) volume :=
      (hg.continuous.comp ((continuous_const).add continuous_subtype_val)).aestronglyMeasurable
    have ht_mem : t ∈ Set.Icc (t - 1) (t + 1) := Set.mem_Icc.mpr ⟨by linarith, by linarith⟩
    exact hbound.mono' hmeas (ae_of_all _ fun y ↦ hle t ht_mem y)
  refine ⟨hint_all, hdom, continuous_iff_continuousAt.mpr fun t₀ ↦ ?_⟩
  obtain ⟨bound, hbound, hle⟩ := hdom t₀
  refine continuousAt_of_dominated
    (bound := bound)
    (F := fun t (y : ↥(orthogonalHyperplane e)) ↦ g (t • e + y.1))
    (Eventually.of_forall fun t ↦
      (hg.continuous.comp ((continuous_const).add continuous_subtype_val)).aestronglyMeasurable)
    (Filter.eventually_of_mem (Icc_mem_nhds (by linarith) (by linarith))
      fun t ht ↦ ae_of_all _ fun y ↦ hle t ht y)
    hbound
    (ae_of_all _ fun y ↦ (hg.continuous.comp
      ((continuous_id.smul continuous_const).add continuous_const)).continuousAt)

/-- Continuity of the marginal hyperplane density `sliceDensity w e` when `w` is `C¹`, `w ∈ L¹`,
and `∂_e w ∈ L¹`. -/
theorem continuous_sliceDensity {n : ℕ} {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw_c1 : ContDiff ℝ 1 w) (hw_int : Integrable w volume)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    (hw_e : Integrable (fun x ↦ fderiv ℝ w x e) volume) :
    Continuous (sliceDensity w e) := by
  have heq : sliceDensity w e =
      fun t ↦ ∫ y : ↥(orthogonalHyperplane e), w (t • e + y.1) :=
    funext (sliceDensity_apply w e)
  exact heq ▸ (continuous_sliceIntegral_of_deriv_integrable hw_c1 hw_int he hw_e).2.2

/-- Strict positivity of `sliceDensity w e` everywhere on `ℝ` when `w > 0`, `w ∈ L¹`,
`∂_e w ∈ L¹`, and `w` is `C¹`. -/
theorem sliceDensity_pos {n : ℕ} {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw_c1 : ContDiff ℝ 1 w) (hw_pos : ∀ x, 0 < w x) (hw_int : Integrable w volume)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    (hw_e : Integrable (fun x ↦ fderiv ℝ w x e) volume) (t : ℝ) :
    0 < sliceDensity w e t := by
  have ht_int := (continuous_sliceIntegral_of_deriv_integrable hw_c1 hw_int he hw_e).1 t
  rw [sliceDensity_apply, integral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun y ↦ (hw_pos _).le) ht_int]
  have hsup : Function.support (fun y : ↥(orthogonalHyperplane e) ↦ w (t • e + y.1)) = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun y ↦ (hw_pos _).ne'
  rw [hsup]
  exact isOpen_univ.measure_pos _ Set.univ_nonempty

private lemma integrable_fderiv_dir_of_fisherInfo {n : ℕ} {w : EuclideanSpace ℝ (Fin n) → ℝ}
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

private lemma integrable_secondDeriv_dir {n : ℕ} {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw_c2 : ContDiff ℝ 2 w)
    (hw_hess : Integrable (fun x ↦ ‖fderiv ℝ (fderiv ℝ w) x‖) volume)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) :
    Integrable (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ w y e) x e) volume := by
  have hdiff : ∀ x, DifferentiableAt ℝ (fderiv ℝ w) x :=
    (hw_c2.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
  have hmeas : AEStronglyMeasurable (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ w y e) x e) volume :=
    ((ContinuousLinearMap.apply ℝ ℝ e).continuous.measurable.comp
      (measurable_fderiv ℝ (fun y ↦ fderiv ℝ w y e))).aestronglyMeasurable
  refine hw_hess.mono' hmeas (ae_of_all _ fun x ↦ ?_)
  have heq : fderiv ℝ (fun y ↦ fderiv ℝ w y e) x =
      (ContinuousLinearMap.apply ℝ ℝ e).comp (fderiv ℝ (fderiv ℝ w) x) :=
    ((ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt.comp x (hdiff x).hasFDerivAt).fderiv
  rw [heq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  calc ‖fderiv ℝ (fderiv ℝ w) x e e‖
      ≤ ‖fderiv ℝ (fderiv ℝ w) x e‖ * ‖e‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (‖fderiv ℝ (fderiv ℝ w) x‖ * ‖e‖) * ‖e‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ = ‖fderiv ℝ (fderiv ℝ w) x‖ := by rw [he, mul_one, mul_one]

/-- Everywhere `C¹` differentiability and exact derivative formula
`deriv (sliceDensity w e) t = ∫ y : H_e, fderiv ℝ w (t • e + y.1) e`. -/
theorem hasDerivAt_sliceDensity {n : ℕ} {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw_c2 : ContDiff ℝ 2 w) (hw_pos : ∀ x, 0 < w x) (hw_int : Integrable w volume)
    (hw_info : Integrable (fun x ↦ ‖∇ w x‖ ^ 2 / w x) volume)
    (hw_hess : Integrable (fun x ↦ ‖fderiv ℝ (fderiv ℝ w) x‖) volume)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) (t₀ : ℝ) :
    HasDerivAt (sliceDensity w e)
      (∫ y : ↥(orthogonalHyperplane e), fderiv ℝ w (t₀ • e + y.1) e) t₀ := by
  have hw_c1 : ContDiff ℝ 1 w := hw_c2.of_le (by norm_num)
  have hw_e : Integrable (fun x ↦ fderiv ℝ w x e) volume :=
    integrable_fderiv_dir_of_fisherInfo hw_pos hw_int hw_info he
  have hwg_int := (continuous_sliceIntegral_of_deriv_integrable hw_c1 hw_int he hw_e).1
  have hg_c1 : ContDiff ℝ 1 (fun x ↦ fderiv ℝ w x e) :=
    (hw_c2.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const
  have hg_ee := integrable_secondDeriv_dir hw_c2 hw_hess he
  have hslice_g := continuous_sliceIntegral_of_deriv_integrable hg_c1 hw_e he hg_ee
  obtain ⟨bound, hbound, hle⟩ := hslice_g.2.1 t₀
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t (y : ↥(orthogonalHyperplane e)) ↦ w (t • e + y.1))
    (F' := fun t (y : ↥(orthogonalHyperplane e)) ↦ fderiv ℝ w (t • e + y.1) e)
    (s := Set.Icc (t₀ - 1) (t₀ + 1)) (bound := bound)
    (Icc_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall fun t ↦ (hw_c1.continuous.comp
      (continuous_const.add continuous_subtype_val)).aestronglyMeasurable)
    (hwg_int t₀)
    ((hg_c1.continuous.comp (continuous_const.add continuous_subtype_val)).aestronglyMeasurable)
    (ae_of_all _ fun y t ht ↦ by
      simpa only [Real.norm_eq_abs] using hle t ht y)
    hbound
    (ae_of_all _ fun y t _ ↦ by
      have hl : HasDerivAt (fun s : ℝ ↦ s • e + y.1) e t := by
        simpa using ((hasDerivAt_id t).smul_const e).add_const y.1
      simpa [Function.comp_def] using
        (hw_c1.differentiable one_ne_zero (t • e + y.1)).hasFDerivAt.comp_hasDerivAt t hl)).2

/-- `sliceDensity w e` is continuously differentiable (`ContDiff ℝ 1`) on `ℝ` and its derivative
is given by integrating `fderiv ℝ w (t • e + y.1) e` over `H_e`. -/
theorem contDiff_one_sliceDensity {n : ℕ} {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw_c2 : ContDiff ℝ 2 w) (hw_pos : ∀ x, 0 < w x) (hw_int : Integrable w volume)
    (hw_info : Integrable (fun x ↦ ‖∇ w x‖ ^ 2 / w x) volume)
    (hw_hess : Integrable (fun x ↦ ‖fderiv ℝ (fderiv ℝ w) x‖) volume)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) :
    ContDiff ℝ 1 (sliceDensity w e) ∧
      ∀ t : ℝ, deriv (sliceDensity w e) t =
        ∫ y : ↥(orthogonalHyperplane e), fderiv ℝ w (t • e + y.1) e := by
  have hw_e : Integrable (fun x ↦ fderiv ℝ w x e) volume :=
    integrable_fderiv_dir_of_fisherInfo hw_pos hw_int hw_info he
  have hg_c1 : ContDiff ℝ 1 (fun x ↦ fderiv ℝ w x e) :=
    (hw_c2.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const
  have hcont := (continuous_sliceIntegral_of_deriv_integrable hg_c1 hw_e he
    (integrable_secondDeriv_dir hw_c2 hw_hess he)).2.2
  have hder : ∀ t : ℝ, deriv (sliceDensity w e) t =
      ∫ y : ↥(orthogonalHyperplane e), fderiv ℝ w (t • e + y.1) e := fun t ↦
    (hasDerivAt_sliceDensity hw_c2 hw_pos hw_int hw_info hw_hess he t).deriv
  have hdiff : Differentiable ℝ (sliceDensity w e) := fun t ↦
    (hasDerivAt_sliceDensity hw_c2 hw_pos hw_int hw_info hw_hess he t).differentiableAt
  refine ⟨contDiff_one_iff_deriv.mpr ⟨hdiff, ?_⟩, hder⟩
  simpa only [funext hder] using hcont

/-- The derivative `deriv (sliceDensity w e)` is integrable on `ℝ`. -/
theorem integrable_deriv_sliceDensity {n : ℕ} {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw_c2 : ContDiff ℝ 2 w) (hw_pos : ∀ x, 0 < w x) (hw_int : Integrable w volume)
    (hw_info : Integrable (fun x ↦ ‖∇ w x‖ ^ 2 / w x) volume)
    (hw_hess : Integrable (fun x ↦ ‖fderiv ℝ (fderiv ℝ w) x‖) volume)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) :
    Integrable (deriv (sliceDensity w e)) volume := by
  obtain ⟨hc1, hder⟩ := contDiff_one_sliceDensity hw_c2 hw_pos hw_int hw_info hw_hess he
  have hw_e : Integrable (fun x ↦ fderiv ℝ w x e) volume :=
    integrable_fderiv_dir_of_fisherInfo hw_pos hw_int hw_info he
  have hdom : Integrable (fun t : ℝ ↦
      ∫ y : ↥(orthogonalHyperplane e), ‖fderiv ℝ w (t • e + y.1) e‖) volume :=
    integrable_comp_orthogonalSlice_left e he hw_e.norm
  refine hdom.mono' (hc1.continuous_deriv le_rfl).aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
  rw [hder t]
  exact norm_integral_le_integral_norm _

/-- The 1D Fisher integrand `(deriv (sliceDensity w e) t)² / sliceDensity w e t` is integrable
on `ℝ` and bounded by `∫ ‖∇ w‖² / w`. -/
theorem integrable_fisherIntegrand_sliceDensity {n : ℕ} {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw_c2 : ContDiff ℝ 2 w) (hw_pos : ∀ x, 0 < w x) (hw_int : Integrable w volume)
    (hw_info : Integrable (fun x ↦ ‖∇ w x‖ ^ 2 / w x) volume)
    (hw_hess : Integrable (fun x ↦ ‖fderiv ℝ (fderiv ℝ w) x‖) volume)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) :
    Integrable (fun t : ℝ ↦ deriv (sliceDensity w e) t ^ 2 / sliceDensity w e t) volume ∧
      ∫ t : ℝ, deriv (sliceDensity w e) t ^ 2 / sliceDensity w e t ≤
        ∫ x, ‖∇ w x‖ ^ 2 / w x := by
  obtain ⟨hc1, hder⟩ := contDiff_one_sliceDensity hw_c2 hw_pos hw_int hw_info hw_hess he
  have hw_c1 : ContDiff ℝ 1 w := hw_c2.of_le (by norm_num)
  have hw_e : Integrable (fun x ↦ fderiv ℝ w x e) volume :=
    integrable_fderiv_dir_of_fisherInfo hw_pos hw_int hw_info he
  have hslice_w := (continuous_sliceIntegral_of_deriv_integrable hw_c1 hw_int he hw_e).1
  have hslice_g := (continuous_sliceIntegral_of_deriv_integrable
    ((hw_c2.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const) hw_e he
    (integrable_secondDeriv_dir hw_c2 hw_hess he)).1
  have hdom : Integrable (fun t : ℝ ↦
      ∫ y : ↥(orthogonalHyperplane e), ‖∇ w (t • e + y.1)‖ ^ 2 / w (t • e + y.1)) volume :=
    integrable_comp_orthogonalSlice_left e he hw_info
  have hae_info := ae_integrable_comp_orthogonalSlice e he hw_info
  have hae_le : ∀ᵐ t : ℝ ∂volume,
      deriv (sliceDensity w e) t ^ 2 / sliceDensity w e t ≤
        ∫ y : ↥(orthogonalHyperplane e), ‖∇ w (t • e + y.1)‖ ^ 2 / w (t • e + y.1) := by
    filter_upwards [hae_info] with t ht_info
    set h_t := sliceDensity w e t
    set hd_t := deriv (sliceDensity w e) t
    have hht : 0 < h_t := sliceDensity_pos hw_c1 hw_pos hw_int he hw_e t
    set c : ℝ := hd_t / h_t
    have hgrad_e (y : ↥(orthogonalHyperplane e)) :
        fderiv ℝ w (t • e + y.1) e ^ 2 / w (t • e + y.1) ≤
          ‖∇ w (t • e + y.1)‖ ^ 2 / w (t • e + y.1) := by
      refine div_le_div_of_nonneg_right ?_ (hw_pos _).le
      rw [TauCeti.norm_gradient_eq_norm_fderiv]
      have h1 : |fderiv ℝ w (t • e + y.1) e| ≤ ‖fderiv ℝ w (t • e + y.1)‖ := by
        have hle := ContinuousLinearMap.le_opNorm (fderiv ℝ w (t • e + y.1)) e
        simpa [Real.norm_eq_abs, he] using hle
      exact sq_le_sq.mpr (by simpa [abs_of_nonneg (norm_nonneg _)] using h1)
    have hquad_nn (y : ↥(orthogonalHyperplane e)) :
        0 ≤ (fderiv ℝ w (t • e + y.1) e) ^ 2 / w (t • e + y.1) -
            2 * c * fderiv ℝ w (t • e + y.1) e + c ^ 2 * w (t • e + y.1) := by
      have hwy := hw_pos (t • e + y.1)
      have hsq : 0 ≤ (fderiv ℝ w (t • e + y.1) e - c * w (t • e + y.1)) ^ 2 / w (t • e + y.1) :=
        div_nonneg (sq_nonneg _) hwy.le
      calc 0 ≤ (fderiv ℝ w (t • e + y.1) e - c * w (t • e + y.1)) ^ 2 / w (t • e + y.1) := hsq
        _ = (fderiv ℝ w (t • e + y.1) e) ^ 2 / w (t • e + y.1) -
              2 * c * fderiv ℝ w (t • e + y.1) e + c ^ 2 * w (t • e + y.1) := by
            field_simp [hwy.ne']; ring
    have hge_int : Integrable (fun y : ↥(orthogonalHyperplane e) ↦
        (fderiv ℝ w (t • e + y.1) e) ^ 2 / w (t • e + y.1)) volume := by
      refine ht_info.mono' ?_ (ae_of_all _ fun y ↦ ?_)
      · have hcont_g : Continuous fun y : ↥(orthogonalHyperplane e) ↦
            (fderiv ℝ w (t • e + y.1) e) ^ 2 / w (t • e + y.1) :=
          (((hw_c1.continuous_fderiv one_ne_zero).comp
            (continuous_const.add continuous_subtype_val)).clm_apply continuous_const).pow 2 |>.div
            (hw_c1.continuous.comp (continuous_const.add continuous_subtype_val))
            fun y ↦ (hw_pos _).ne'
        exact hcont_g.aestronglyMeasurable
      · rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (hw_pos _).le)]
        exact hgrad_e y
    have hquad_int : 0 ≤ ∫ y : ↥(orthogonalHyperplane e),
        ((fderiv ℝ w (t • e + y.1) e) ^ 2 / w (t • e + y.1) -
          2 * c * fderiv ℝ w (t • e + y.1) e + c ^ 2 * w (t • e + y.1)) :=
      integral_nonneg hquad_nn
    have hsub_int : Integrable (fun y : ↥(orthogonalHyperplane e) ↦
        (fderiv ℝ w (t • e + y.1) e) ^ 2 / w (t • e + y.1) -
          2 * c * fderiv ℝ w (t • e + y.1) e) volume :=
      hge_int.sub ((hslice_g t).const_mul (2 * c))
    have hsplit1 : ∫ y : ↥(orthogonalHyperplane e),
        ((fderiv ℝ w (t • e + y.1) e) ^ 2 / w (t • e + y.1) -
          2 * c * fderiv ℝ w (t • e + y.1) e + c ^ 2 * w (t • e + y.1)) =
        (∫ y : ↥(orthogonalHyperplane e),
          (fderiv ℝ w (t • e + y.1) e) ^ 2 / w (t • e + y.1) -
            2 * c * fderiv ℝ w (t • e + y.1) e) +
        (∫ y : ↥(orthogonalHyperplane e), c ^ 2 * w (t • e + y.1)) :=
      integral_add hsub_int ((hslice_w t).const_mul (c ^ 2))
    have hsplit2 : (∫ y : ↥(orthogonalHyperplane e),
          (fderiv ℝ w (t • e + y.1) e) ^ 2 / w (t • e + y.1) -
            2 * c * fderiv ℝ w (t • e + y.1) e) =
        (∫ y : ↥(orthogonalHyperplane e),
          (fderiv ℝ w (t • e + y.1) e) ^ 2 / w (t • e + y.1)) -
        (∫ y : ↥(orthogonalHyperplane e), 2 * c * fderiv ℝ w (t • e + y.1) e) :=
      integral_sub hge_int ((hslice_g t).const_mul (2 * c))
    rw [hsplit1, hsplit2, integral_const_mul, integral_const_mul, ← hder t,
      ← sliceDensity_apply] at hquad_int
    have halg : -2 * c * hd_t + c ^ 2 * h_t = -(hd_t ^ 2 / h_t) := by
      dsimp only [c]; field_simp [hht.ne']; ring
    have hid : hd_t ^ 2 / h_t ≤
        ∫ y : ↥(orthogonalHyperplane e), (fderiv ℝ w (t • e + y.1) e) ^ 2 / w (t • e + y.1) := by
      linarith
    exact hid.trans (integral_mono hge_int ht_info hgrad_e)
  have hmeas_int : Continuous fun t : ℝ ↦ deriv (sliceDensity w e) t ^ 2 / sliceDensity w e t :=
    ((hc1.continuous_deriv le_rfl).pow 2).div
      (continuous_sliceDensity hw_c1 hw_int he hw_e)
      fun t ↦ (sliceDensity_pos hw_c1 hw_pos hw_int he hw_e t).ne'
  have hint_res : Integrable (fun t : ℝ ↦
      deriv (sliceDensity w e) t ^ 2 / sliceDensity w e t) volume :=
    hdom.mono hmeas_int.aestronglyMeasurable (hae_le.mono fun t ht ↦ by
      have h1 : 0 ≤ deriv (sliceDensity w e) t ^ 2 / sliceDensity w e t :=
        div_nonneg (sq_nonneg _) (sliceDensity_pos hw_c1 hw_pos hw_int he hw_e t).le
      have h2 : 0 ≤ ∫ y : ↥(orthogonalHyperplane e), ‖∇ w (t • e + y.1)‖ ^ 2 / w (t • e + y.1) :=
        integral_nonneg fun _ ↦ div_nonneg (sq_nonneg _) (hw_pos _).le
      rwa [Real.norm_of_nonneg h1, Real.norm_of_nonneg h2])
  refine ⟨hint_res, ?_⟩
  rw [integral_comp_orthogonalSlice e he hw_info]
  exact integral_mono_ae hint_res hdom hae_le

/-- The marginal measure `h dt` of a `C²` positive Fisher-finite probability density `w` along
unit direction `e` admits Stein location score `densityLocationScore h`. -/
theorem hasLocationScore_sliceDensity {n : ℕ} {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw_c2 : ContDiff ℝ 2 w) (hw_pos : ∀ x, 0 < w x) (hw_mass : ∫ x, w x = 1)
    (hw_info : Integrable (fun x ↦ ‖∇ w x‖ ^ 2 / w x) volume)
    (hw_hess : Integrable (fun x ↦ ‖fderiv ℝ (fderiv ℝ w) x‖) volume)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) :
    let h := sliceDensity w e
    let μ := volume.withDensity fun t ↦ ENNReal.ofReal (h t)
    HasLocationScore μ (densityLocationScore h
      (contDiff_one_sliceDensity hw_c2 hw_pos (integrable_of_integral_eq_one hw_mass)
        hw_info hw_hess he).1.differentiable_one
      (sliceDensity_nonneg (fun x ↦ (hw_pos x).le) e)
      (integrable_fisherIntegrand_sliceDensity hw_c2 hw_pos (integrable_of_integral_eq_one hw_mass)
        hw_info hw_hess he).1) := by
  have hw_int := integrable_of_integral_eq_one hw_mass
  exact hasLocationScore_withDensity_of_differentiable
    (contDiff_one_sliceDensity hw_c2 hw_pos hw_int hw_info hw_hess he).1.differentiable_one
    (sliceDensity_nonneg (fun x ↦ (hw_pos x).le) e)
    ((integral_sliceDensity hw_int he).trans hw_mass)
    (integrable_deriv_sliceDensity hw_c2 hw_pos hw_int hw_info hw_hess he)
    (integrable_fisherIntegrand_sliceDensity hw_c2 hw_pos hw_int hw_info hw_hess he).1

/-- Extended-real Fisher information of the marginal density measure `h dt`. -/
theorem locationFisherInfo_sliceDensity_eq {n : ℕ} {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw_c2 : ContDiff ℝ 2 w) (hw_pos : ∀ x, 0 < w x) (hw_mass : ∫ x, w x = 1)
    (hw_info : Integrable (fun x ↦ ‖∇ w x‖ ^ 2 / w x) volume)
    (hw_hess : Integrable (fun x ↦ ‖fderiv ℝ (fderiv ℝ w) x‖) volume)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) :
    locationFisherInfo (volume.withDensity fun t ↦ ENNReal.ofReal (sliceDensity w e t)) =
      ENNReal.ofReal
        (∫ t : ℝ, deriv (sliceDensity w e) t ^ 2 / sliceDensity w e t) := by
  have hw_int := integrable_of_integral_eq_one hw_mass
  exact locationFisherInfo_withDensity_of_differentiable
    (contDiff_one_sliceDensity hw_c2 hw_pos hw_int hw_info hw_hess he).1.differentiable_one
    (sliceDensity_nonneg (fun x ↦ (hw_pos x).le) e)
    ((integral_sliceDensity hw_int he).trans hw_mass)
    (integrable_deriv_sliceDensity hw_c2 hw_pos hw_int hw_info hw_hess he)
    (integrable_fisherIntegrand_sliceDensity hw_c2 hw_pos hw_int hw_info hw_hess he).1

/-- Real-valued Fisher information identity `(locationFisherInfo (h dt)).toReal = ∫ (h')² / h`. -/
theorem toReal_locationFisherInfo_sliceDensity_eq {n : ℕ} {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw_c2 : ContDiff ℝ 2 w) (hw_pos : ∀ x, 0 < w x) (hw_mass : ∫ x, w x = 1)
    (hw_info : Integrable (fun x ↦ ‖∇ w x‖ ^ 2 / w x) volume)
    (hw_hess : Integrable (fun x ↦ ‖fderiv ℝ (fderiv ℝ w) x‖) volume)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) :
    (locationFisherInfo (volume.withDensity fun t ↦
        ENNReal.ofReal (sliceDensity w e t))).toReal =
      ∫ t : ℝ, deriv (sliceDensity w e) t ^ 2 / sliceDensity w e t := by
  have hw_c1 : ContDiff ℝ 1 w := hw_c2.of_le (by norm_num)
  have hw_int := integrable_of_integral_eq_one hw_mass
  have hw_e := integrable_fderiv_dir_of_fisherInfo hw_pos hw_int hw_info he
  rw [locationFisherInfo_sliceDensity_eq hw_c2 hw_pos hw_mass hw_info hw_hess he,
    ENNReal.toReal_ofReal]
  exact integral_nonneg fun t ↦
    div_nonneg (sq_nonneg _) (sliceDensity_pos hw_c1 hw_pos hw_int he hw_e t).le

end SliceRegularity

section VariationalInequality

/-- Exact `L²(w dx)` projection defect identity for any vector field `p` satisfying `⟪p x, e⟫ = 1`,
`∫ ‖p‖ w < ∞`, weak divergence `div(w p) = D`, and `∫ (D/w)² w < ∞`:
`∫ (D/w - (h'/h) ∘ ⟪·, e⟫)² w = ∫ (D/w)² w - (J(h dt)).toReal`. -/
theorem integral_sub_sliceScore_sq_eq_of_hasWeakDivergence {n : ℕ}
    {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw_c2 : ContDiff ℝ 2 w) (hw_pos : ∀ x, 0 < w x) (hw_mass : ∫ x, w x = 1)
    (hw_info : Integrable (fun x ↦ ‖∇ w x‖ ^ 2 / w x) volume)
    (hw_hess : Integrable (fun x ↦ ‖fderiv ℝ (fderiv ℝ w) x‖) volume)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    {p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {D : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp_orth : ∀ x, ⟪p x, e⟫_ℝ = 1)
    (hp_int : Integrable (fun x ↦ ‖p x‖ * w x) volume)
    (hdiv : MeasureTheory.HasWeakDivergence volume (fun x ↦ w x • p x) D)
    (hJ_int : Integrable (fun x ↦ (D x / w x) ^ 2 * w x) volume) :
    (∫ x, (D x / w x -
        deriv (sliceDensity w e) ⟪x, e⟫_ℝ / sliceDensity w e ⟪x, e⟫_ℝ) ^ 2 * w x) =
      (∫ x, (D x / w x) ^ 2 * w x) -
        (locationFisherInfo (volume.withDensity fun t ↦
          ENNReal.ofReal (sliceDensity w e t))).toReal := by
  have hw_c1 : ContDiff ℝ 1 w := hw_c2.of_le (by norm_num)
  have hw_int := integrable_of_integral_eq_one hw_mass
  have hw_e := integrable_fderiv_dir_of_fisherInfo hw_pos hw_int hw_info he
  set h := sliceDensity w e
  set a : ℝ → ℝ := fun t ↦ deriv h t / h t
  have hD_int : Integrable D volume := by
    have hbound : Integrable (fun x ↦ 2⁻¹ * ((D x / w x) ^ 2 * w x + w x)) volume :=
      (hJ_int.add hw_int).const_mul 2⁻¹
    refine hbound.mono' hdiv.locallyIntegrable_div.aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    have hwx := hw_pos x
    have hsq : 0 ≤ (D x / w x - 1) ^ 2 * w x := mul_nonneg (sq_nonneg _) hwx.le
    have hsq2 : 0 ≤ (D x / w x + 1) ^ 2 * w x := mul_nonneg (sq_nonneg _) hwx.le
    have hident1 : (D x / w x - 1) ^ 2 * w x = (D x / w x) ^ 2 * w x - 2 * D x + w x := by
      field_simp [hwx.ne']; ring
    have hident2 : (D x / w x + 1) ^ 2 * w x = (D x / w x) ^ 2 * w x + 2 * D x + w x := by
      field_simp [hwx.ne']; ring
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hV_int : Integrable (fun x ↦ w x • p x) volume := by
    refine hp_int.mono' ?_ (ae_of_all _ fun x ↦ ?_)
    · have hp_m : AEStronglyMeasurable p volume := by
        have hsm : AEStronglyMeasurable (fun x ↦ (w x)⁻¹ • (w x • p x)) volume :=
          ((hw_c1.continuous.inv₀ fun y ↦ (hw_pos y).ne').aestronglyMeasurable).smul
            hdiv.locallyIntegrable_field.aestronglyMeasurable
        exact hsm.congr (ae_of_all _ fun y ↦ by dsimp only; rw [inv_smul_smul₀ (hw_pos y).ne'])
      exact hw_c1.continuous.aestronglyMeasurable.smul hp_m
    · rw [norm_smul, Real.norm_of_nonneg (hw_pos x).le, mul_comm]
  have hpairing (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) {A B : ℝ} (hA : ∀ t, |f t| ≤ A)
      (hB : ∀ t, |deriv f t| ≤ B) :
      ∫ t : ℝ, deriv f t * h t =
        -∫ t : ℝ, f t * ∫ y : ↥(orthogonalHyperplane e), D (t • e + y.1) := by
    set φ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ f ⟪x, e⟫_ℝ
    have hφ_cd : ContDiff ℝ ∞ φ := hf.comp (contDiff_id.inner ℝ contDiff_const)
    have hf_c1 : ContDiff ℝ 1 f := hf.of_le (by simp)
    have hgrad_φ (x : EuclideanSpace ℝ (Fin n)) :
        ∇ φ x = deriv f ⟪x, e⟫_ℝ • e := by
      apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
      have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪y, e⟫_ℝ)
          (innerSL ℝ e) x :=
        ((innerSL ℝ e).hasFDerivAt (x := x)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun y ↦ (real_inner_comm y e).symm)
      have hfd : HasFDerivAt φ
          ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv f ⟪x, e⟫_ℝ)).comp
            (innerSL ℝ e : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) x :=
        ((hf_c1.differentiable one_ne_zero ⟪x, e⟫_ℝ).hasDerivAt.hasFDerivAt).comp x hlin
      rw [toDual_gradient, hfd.fderiv]
      ext z
      simp [real_inner_comm, mul_comm]
    have hφ_bdd : ∀ x, |φ x| ≤ A := fun x ↦ hA ⟪x, e⟫_ℝ
    have hgrad_bdd : ∀ x, ‖∇ φ x‖ ≤ B := fun x ↦ by
      rw [hgrad_φ x, norm_smul, Real.norm_eq_abs, he, mul_one]; exact hB ⟪x, e⟫_ℝ
    have hibp := hdiv.integral_gradient_inner_eq_of_bounded hV_int hD_int hφ_cd hφ_bdd hgrad_bdd
    have hlhs : ∫ x, ⟪∇ φ x, w x • p x⟫_ℝ = ∫ t : ℝ, deriv f t * h t := by
      have hstep : ∀ x, ⟪∇ φ x, w x • p x⟫_ℝ = w x * deriv f ⟪x, e⟫_ℝ := fun x ↦ by
        rw [hgrad_φ x, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
          real_inner_comm (p x) e, hp_orth x]
        ring
      simp_rw [hstep]
      have hwg_int : Integrable (fun x ↦ w x * deriv f ⟪x, e⟫_ℝ) volume := by
        refine (hw_int.const_mul B).mono'
          (hw_c1.continuous.aestronglyMeasurable.mul
            ((hf_c1.continuous_deriv le_rfl).comp
              (continuous_id.inner continuous_const)).aestronglyMeasurable)
          (ae_of_all _ fun x ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hw_pos x), mul_comm]
        exact mul_le_mul_of_nonneg_right (hB _) (hw_pos x).le
      rw [← integral_sliceDensity_mul he hwg_int]
      exact integral_congr_ae (ae_of_all _ fun t ↦ mul_comm _ _)
    have hrhs : ∫ x, φ x * D x =
        ∫ t : ℝ, f t * ∫ y : ↥(orthogonalHyperplane e), D (t • e + y.1) := by
      have hfD_int : Integrable (fun x ↦ f ⟪x, e⟫_ℝ * D x) volume :=
        (hD_int.norm.const_mul A).mono'
          ((hf_c1.continuous.comp
            (continuous_id.inner continuous_const)).aestronglyMeasurable.mul
            hD_int.aestronglyMeasurable)
          (ae_of_all _ fun x ↦ by
            rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (D x)]
            exact mul_le_mul_of_nonneg_right (hA _) (norm_nonneg _))
      rw [integral_comp_orthogonalSlice e he hfD_int]
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      simp_rw [inner_smul_add_orthogonalHyperplane e he t]
      exact integral_const_mul _ _
    rw [← hlhs, ← hrhs]
    exact hibp
  have hae_slice : (fun t : ℝ ↦ ∫ y : ↥(orthogonalHyperplane e), D (t • e + y.1)) =ᵐ[volume]
      deriv h := by
    set g : ℝ → ℝ := fun t ↦ ∫ y : ↥(orthogonalHyperplane e), D (t • e + y.1)
    have hg_int : Integrable g volume := integrable_comp_orthogonalSlice_left e he hD_int
    have hdh_int : Integrable (deriv h) volume :=
      integrable_deriv_sliceDensity hw_c2 hw_pos hw_int hw_info hw_hess he
    refine ae_eq_of_integral_contDiff_smul_eq hg_int.locallyIntegrable hdh_int.locallyIntegrable
      fun f hf_cd hf_cs ↦ ?_
    obtain ⟨A, hA⟩ := isBounded_iff_forall_norm_le.mp
      (hf_cs.isCompact_range hf_cd.continuous).isBounded
    have hf'_cs : HasCompactSupport (deriv f) :=
      hf_cs.mono' fun t ht ↦ by
        by_contra hnt
        have heq : f =ᶠ[𝓝 t] 0 :=
          Filter.eventually_of_mem ((isClosed_tsupport f).isOpen_compl.mem_nhds hnt)
            fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
        exact ht (by simpa using ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq heq).deriv)
    obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp
      (hf'_cs.isCompact_range (hf_cd.continuous_deriv (by simp))).isBounded
    have hA' : ∀ t, |f t| ≤ A := fun t ↦ by
      simpa [Real.norm_eq_abs] using hA (f t) ⟨t, rfl⟩
    have hB' : ∀ t, |deriv f t| ≤ B := fun t ↦ by
      simpa [Real.norm_eq_abs] using hB (deriv f t) ⟨t, rfl⟩
    have hp := hpairing f hf_cd hA' hB'
    have hc1 := (contDiff_one_sliceDensity hw_c2 hw_pos hw_int hw_info hw_hess he).1
    have hh_int : Integrable h volume := integrable_sliceDensity hw_int he
    have h_ibp : ∫ t : ℝ, deriv f t * h t = -∫ t : ℝ, f t * deriv h t := by
      have h1 : Integrable (fun t ↦ f t * deriv h t) volume :=
        (hdh_int.norm.const_mul A).mono'
          (hf_cd.continuous.aestronglyMeasurable.mul
            (hc1.continuous_deriv le_rfl).aestronglyMeasurable)
          (ae_of_all _ fun t ↦ by
            rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (deriv h t)]
            exact mul_le_mul_of_nonneg_right (hA' t) (norm_nonneg _))
      have h2 : Integrable (fun t ↦ deriv f t * h t) volume :=
        (hh_int.norm.const_mul B).mono'
          ((hf_cd.continuous_deriv (by simp)).aestronglyMeasurable.mul hh_int.aestronglyMeasurable)
          (ae_of_all _ fun t ↦ by
            rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (h t)]
            exact mul_le_mul_of_nonneg_right (hB' t) (norm_nonneg _))
      have h3 : Integrable (fun t ↦ f t * h t) volume :=
        (hh_int.norm.const_mul A).mono'
          (hf_cd.continuous.aestronglyMeasurable.mul hh_int.aestronglyMeasurable)
          (ae_of_all _ fun t ↦ by
            rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (h t)]
            exact mul_le_mul_of_nonneg_right (hA' t) (norm_nonneg _))
      have hm := integral_mul_deriv_eq_deriv_mul_of_integrable
        (fun t _ ↦ (hf_cd.differentiable (by simp) t).hasDerivAt)
        (fun t _ ↦ (hc1.differentiable one_ne_zero t).hasDerivAt) h1 h2 h3
      linarith
    simp_rw [smul_eq_mul]
    linarith
  have hc1 := (contDiff_one_sliceDensity hw_c2 hw_pos hw_int hw_info hw_hess he).1
  have hfish := (integrable_fisherIntegrand_sliceDensity hw_c2 hw_pos hw_int hw_info hw_hess he).1
  have ha_cont : Continuous a :=
    (hc1.continuous_deriv le_rfl).div
      (continuous_sliceDensity hw_c1 hw_int he hw_e)
      fun t ↦ (sliceDensity_pos hw_c1 hw_pos hw_int he hw_e t).ne'
  have ha2w_int : Integrable (fun x ↦ a ⟪x, e⟫_ℝ ^ 2 * w x) volume := by
    have hmp := measurePreserving_orthogonalSliceMeasurableEquiv e he
    rw [← hmp.integrable_comp_emb (orthogonalSliceMeasurableEquiv e he).measurableEmbedding]
    set q : ℝ × ↥(orthogonalHyperplane e) → ℝ :=
      fun sy ↦ a ⟪sy.1 • e + sy.2.1, e⟫_ℝ ^ 2 * w (sy.1 • e + sy.2.1)
    have hq_eq : q = fun sy ↦ a sy.1 ^ 2 * w (sy.1 • e + sy.2.1) := by
      ext sy; dsimp only [q]; rw [inner_smul_add_orthogonalHyperplane e he]
    have hq_meas : AEStronglyMeasurable q (volume.prod volume) := by
      rw [hq_eq]
      exact (((ha_cont.comp continuous_fst).pow 2).aestronglyMeasurable).mul
        (hw_c1.continuous.comp ((continuous_fst.smul continuous_const).add
          (continuous_subtype_val.comp continuous_snd))).aestronglyMeasurable
    have hq_prod : Integrable q (volume.prod volume) := by
      rw [integrable_prod_iff hq_meas, hq_eq]
      refine ⟨ae_of_all _ fun t ↦ ?_, ?_⟩
      · exact ((continuous_sliceIntegral_of_deriv_integrable hw_c1 hw_int he hw_e).1 t).const_mul
          (a t ^ 2)
      · refine hfish.congr (ae_of_all _ fun t ↦ ?_)
        have hht : 0 < sliceDensity w e t := sliceDensity_pos hw_c1 hw_pos hw_int he hw_e t
        have hnn : ∀ y : ↥(orthogonalHyperplane e), 0 ≤ a t ^ 2 * w (t • e + y.1) := fun y ↦
          mul_nonneg (sq_nonneg _) (hw_pos _).le
        simp_rw [Real.norm_of_nonneg (hnn _), integral_const_mul, ← sliceDensity_apply]
        dsimp only [a, h]
        have hht' : sliceDensity w e t ≠ 0 := hht.ne'
        field_simp [hht']
    exact hq_prod
  have haD_int : Integrable (fun x ↦ a ⟪x, e⟫_ℝ * D x) volume := by
    have hbound : Integrable
        (fun x ↦ 2⁻¹ * (a ⟪x, e⟫_ℝ ^ 2 * w x + (D x / w x) ^ 2 * w x)) volume :=
      (ha2w_int.add hJ_int).const_mul 2⁻¹
    have hmeas : AEStronglyMeasurable (fun x ↦ a ⟪x, e⟫_ℝ * D x) volume :=
      (ha_cont.comp (continuous_id.inner continuous_const)).aestronglyMeasurable.mul
        hdiv.locallyIntegrable_div.aestronglyMeasurable
    refine hbound.mono' hmeas (ae_of_all _ fun x ↦ ?_)
    have hwx := hw_pos x
    have h1 : 0 ≤ (a ⟪x, e⟫_ℝ - D x / w x) ^ 2 * w x := mul_nonneg (sq_nonneg _) hwx.le
    have h2 : 0 ≤ (a ⟪x, e⟫_ℝ + D x / w x) ^ 2 * w x := mul_nonneg (sq_nonneg _) hwx.le
    have hi1 : (a ⟪x, e⟫_ℝ - D x / w x) ^ 2 * w x =
        a ⟪x, e⟫_ℝ ^ 2 * w x - 2 * (a ⟪x, e⟫_ℝ * D x) + (D x / w x) ^ 2 * w x := by
      field_simp [hwx.ne']; ring
    have hi2 : (a ⟪x, e⟫_ℝ + D x / w x) ^ 2 * w x =
        a ⟪x, e⟫_ℝ ^ 2 * w x + 2 * (a ⟪x, e⟫_ℝ * D x) + (D x / w x) ^ 2 * w x := by
      field_simp [hwx.ne']; ring
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have int_ha2w : ∫ x, a ⟪x, e⟫_ℝ ^ 2 * w x =
      ∫ t : ℝ, deriv h t ^ 2 / h t := by
    have hcomm : (fun x ↦ a ⟪x, e⟫_ℝ ^ 2 * w x) = fun x ↦ w x * (a ⟪x, e⟫_ℝ ^ 2) :=
      funext fun x ↦ mul_comm _ _
    rw [hcomm, ← integral_sliceDensity_mul (g := fun t ↦ a t ^ 2) he (hcomm ▸ ha2w_int)]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    have hht : 0 < h t := sliceDensity_pos hw_c1 hw_pos hw_int he hw_e t
    dsimp only [a, h]
    field_simp [hht.ne']
  have int_haD : ∫ x, a ⟪x, e⟫_ℝ * D x =
      ∫ t : ℝ, deriv h t ^ 2 / h t := by
    rw [integral_comp_orthogonalSlice e he haD_int]
    have h1 : ∀ t : ℝ,
        (∫ y : ↥(orthogonalHyperplane e), a ⟪t • e + y.1, e⟫_ℝ * D (t • e + y.1)) =
          a t * ∫ y : ↥(orthogonalHyperplane e), D (t • e + y.1) := fun t ↦ by
      simp_rw [inner_smul_add_orthogonalHyperplane e he t]
      exact integral_const_mul _ _
    simp_rw [h1]
    calc ∫ t : ℝ, a t * ∫ y : ↥(orthogonalHyperplane e), D (t • e + y.1)
        = ∫ t : ℝ, a t * deriv h t :=
          integral_congr_ae (hae_slice.mono fun t ht ↦ congrArg (a t * ·) ht)
      _ = ∫ t : ℝ, deriv h t ^ 2 / h t := by
          refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
          have hht : 0 < h t := sliceDensity_pos hw_c1 hw_pos hw_int he hw_e t
          dsimp only [a, h]
          field_simp [hht.ne']
  have hexp : (fun x ↦ (D x / w x - a ⟪x, e⟫_ℝ) ^ 2 * w x) =
      fun x ↦ ((D x / w x) ^ 2 * w x - 2 * (a ⟪x, e⟫_ℝ * D x)) + a ⟪x, e⟫_ℝ ^ 2 * w x := by
    ext x
    have hwx := hw_pos x
    field_simp [hwx.ne']; ring
  have hloc := toReal_locationFisherInfo_sliceDensity_eq hw_c2 hw_pos hw_mass hw_info hw_hess he
  change (∫ x, (D x / w x - a ⟪x, e⟫_ℝ) ^ 2 * w x) =
    (∫ x, (D x / w x) ^ 2 * w x) -
      (locationFisherInfo (volume.withDensity fun t ↦ ENNReal.ofReal (sliceDensity w e t))).toReal
  rw [hexp,
    integral_add (f := fun x ↦ (D x / w x) ^ 2 * w x - 2 * (a ⟪x, e⟫_ℝ * D x))
      (g := fun x ↦ a ⟪x, e⟫_ℝ ^ 2 * w x) (hJ_int.sub (haD_int.const_mul 2)) ha2w_int,
    integral_sub (f := fun x ↦ (D x / w x) ^ 2 * w x)
      (g := fun x ↦ 2 * (a ⟪x, e⟫_ℝ * D x)) hJ_int (haD_int.const_mul 2),
    integral_const_mul, int_haD, int_ha2w, hloc]
  ring

/-- Weak-divergence real-valued variational Fisher information lower bound:
`(locationFisherInfo (h dt)).toReal ≤ ∫ (D / w)² * w` for any vector field `p` with `⟪p x, e⟫ = 1`,
`∫ ‖p‖ w < ∞`, weak divergence `div(w p) = D`, and `(D / w)² * w ∈ L¹`. -/
theorem toReal_locationFisherInfo_sliceDensity_le_of_hasWeakDivergence {n : ℕ}
    {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw_c2 : ContDiff ℝ 2 w) (hw_pos : ∀ x, 0 < w x) (hw_mass : ∫ x, w x = 1)
    (hw_info : Integrable (fun x ↦ ‖∇ w x‖ ^ 2 / w x) volume)
    (hw_hess : Integrable (fun x ↦ ‖fderiv ℝ (fderiv ℝ w) x‖) volume)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    {p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {D : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp_orth : ∀ x, ⟪p x, e⟫_ℝ = 1)
    (hp_int : Integrable (fun x ↦ ‖p x‖ * w x) volume)
    (hdiv : MeasureTheory.HasWeakDivergence volume (fun x ↦ w x • p x) D)
    (hJ_int : Integrable (fun x ↦ (D x / w x) ^ 2 * w x) volume) :
    (locationFisherInfo (volume.withDensity fun t ↦
        ENNReal.ofReal (sliceDensity w e t))).toReal ≤
      ∫ x, (D x / w x) ^ 2 * w x := by
  have hdef := integral_sub_sliceScore_sq_eq_of_hasWeakDivergence
    hw_c2 hw_pos hw_mass hw_info hw_hess he hp_orth hp_int hdiv hJ_int
  have hnn : 0 ≤ ∫ x, (D x / w x -
      deriv (sliceDensity w e) ⟪x, e⟫_ℝ / sliceDensity w e ⟪x, e⟫_ℝ) ^ 2 * w x :=
    integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (hw_pos x).le
  linarith

/-- Weak-divergence extended-real variational Fisher information lower bound (valid even without
assuming `(D / w)² * w ∈ L¹`): `J(h dt) ≤ ∫⁻ ENNReal.ofReal ((D / w)² * w)`. -/
theorem locationFisherInfo_sliceDensity_le_of_hasWeakDivergence {n : ℕ}
    {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw_c2 : ContDiff ℝ 2 w) (hw_pos : ∀ x, 0 < w x) (hw_mass : ∫ x, w x = 1)
    (hw_info : Integrable (fun x ↦ ‖∇ w x‖ ^ 2 / w x) volume)
    (hw_hess : Integrable (fun x ↦ ‖fderiv ℝ (fderiv ℝ w) x‖) volume)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    {p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {D : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp_orth : ∀ x, ⟪p x, e⟫_ℝ = 1)
    (hp_int : Integrable (fun x ↦ ‖p x‖ * w x) volume)
    (hdiv : MeasureTheory.HasWeakDivergence volume (fun x ↦ w x • p x) D) :
    locationFisherInfo (volume.withDensity fun t ↦ ENNReal.ofReal (sliceDensity w e t)) ≤
      ∫⁻ x, ENNReal.ofReal ((D x / w x) ^ 2 * w x) := by
  set f : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (D x / w x) ^ 2 * w x
  by_cases hf_int : Integrable f volume
  · have hle := toReal_locationFisherInfo_sliceDensity_le_of_hasWeakDivergence
      hw_c2 hw_pos hw_mass hw_info hw_hess he hp_orth hp_int hdiv hf_int
    have hscore := hasLocationScore_sliceDensity hw_c2 hw_pos hw_mass hw_info hw_hess he
    have hlt := hscore.locationFisherInfo_ne_top
    have hf_nn : ∀ᵐ x ∂volume, 0 ≤ f x := ae_of_all _ fun x ↦ mul_nonneg (sq_nonneg _) (hw_pos x).le
    rw [← ENNReal.ofReal_toReal hlt, ← ofReal_integral_eq_lintegral_ofReal hf_int hf_nn]
    exact ENNReal.ofReal_le_ofReal hle
  · have hm : AEStronglyMeasurable f volume := by
      have hdiv_rw : f = fun x ↦ (D x * (w x)⁻¹) ^ 2 * w x := by
        ext x; simp [f, div_eq_mul_inv]
      rw [hdiv_rw]
      exact ((hdiv.locallyIntegrable_div.aestronglyMeasurable.mul
        (hw_c2.continuous.inv₀ fun x ↦ (hw_pos x).ne').aestronglyMeasurable).pow 2).mul
        hw_c2.continuous.aestronglyMeasurable
    have hlt_top : ¬ ∫⁻ x, ENNReal.ofReal (f x) < ⊤ := by
      intro hlt
      apply hf_int
      refine ⟨hm, ?_⟩
      rw [HasFiniteIntegral]
      refine lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) hlt
      have hfx : 0 ≤ f x := mul_nonneg (sq_nonneg _) (hw_pos x).le
      rw [Real.eNorm_of_nonneg hfx]
    have htop : ∫⁻ x, ENNReal.ofReal (f x) = ⊤ := eq_top_iff.mpr (not_lt.mp hlt_top)
    rw [htop]
    exact le_top

/-- **Classical `C¹` variational Fisher information lower bound**: for any `C¹` vector field
`p : ℝⁿ → ℝⁿ` satisfying `⟪p x, e⟫ = 1` and `∫ ‖p‖ w < ∞`,
`J(h dt) ≤ ∫⁻ ENNReal.ofReal ((div(w p) / w)² * w)` in `[0, ∞]`. -/
theorem locationFisherInfo_sliceDensity_le {n : ℕ} {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw_c2 : ContDiff ℝ 2 w) (hw_pos : ∀ x, 0 < w x) (hw_mass : ∫ x, w x = 1)
    (hw_info : Integrable (fun x ↦ ‖∇ w x‖ ^ 2 / w x) volume)
    (hw_hess : Integrable (fun x ↦ ‖fderiv ℝ (fderiv ℝ w) x‖) volume)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    {p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hp_c1 : ContDiff ℝ 1 p)
    (hp_orth : ∀ x, ⟪p x, e⟫_ℝ = 1) (hp_int : Integrable (fun x ↦ ‖p x‖ * w x) volume) :
    locationFisherInfo (volume.withDensity fun t ↦ ENNReal.ofReal (sliceDensity w e t)) ≤
      ∫⁻ x, ENNReal.ofReal
        ((TauCeti.PDE.pointwiseDiv (fun y ↦ w y • p y) x / w x) ^ 2 * w x) :=
  locationFisherInfo_sliceDensity_le_of_hasWeakDivergence hw_c2 hw_pos hw_mass hw_info hw_hess he
    hp_orth hp_int ((hw_c2.of_le (by norm_num)).smul hp_c1 |>.hasWeakDivergence)

/-- **Real-valued classical `C¹` variational Fisher information lower bound**: for any `C¹` vector
field `p : ℝⁿ → ℝⁿ` with `⟪p x, e⟫ = 1`, `∫ ‖p‖ w < ∞`, and `(div(w p)/w)² * w ∈ L¹`,
`(J(h dt)).toReal ≤ ∫ (div(w p) / w)² * w`. -/
theorem toReal_locationFisherInfo_sliceDensity_le {n : ℕ} {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw_c2 : ContDiff ℝ 2 w) (hw_pos : ∀ x, 0 < w x) (hw_mass : ∫ x, w x = 1)
    (hw_info : Integrable (fun x ↦ ‖∇ w x‖ ^ 2 / w x) volume)
    (hw_hess : Integrable (fun x ↦ ‖fderiv ℝ (fderiv ℝ w) x‖) volume)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    {p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hp_c1 : ContDiff ℝ 1 p)
    (hp_orth : ∀ x, ⟪p x, e⟫_ℝ = 1) (hp_int : Integrable (fun x ↦ ‖p x‖ * w x) volume)
    (hJ_int : Integrable
      (fun x ↦ (TauCeti.PDE.pointwiseDiv (fun y ↦ w y • p y) x / w x) ^ 2 * w x) volume) :
    (locationFisherInfo (volume.withDensity fun t ↦
        ENNReal.ofReal (sliceDensity w e t))).toReal ≤
      ∫ x, (TauCeti.PDE.pointwiseDiv (fun y ↦ w y • p y) x / w x) ^ 2 * w x :=
  toReal_locationFisherInfo_sliceDensity_le_of_hasWeakDivergence hw_c2 hw_pos hw_mass
    hw_info hw_hess he hp_orth hp_int ((hw_c2.of_le (by norm_num)).smul hp_c1 |>.hasWeakDivergence)
    hJ_int

end VariationalInequality

end InformationTheory
