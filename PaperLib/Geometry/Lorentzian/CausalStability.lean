/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lorentzian.CausalPushUp
public import PaperLib.Geometry.Lorentzian.WidenedMetric

import PaperLib.Geometry.Lorentzian.FutureTimelikeExtension
import PaperLib.Geometry.Lorentzian.LimitCurve
import PaperLib.Geometry.Lorentzian.UnitSpeedCurve
import PaperLib.Geometry.Lorentzian.WickMetric
import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge

/-!
# Causal Stability of Global Hyperbolicity under Cone Widening

Given a connected Hausdorff second-countable boundaryless smooth manifold `X` equipped with a
locally Lipschitz globally hyperbolic Lorentzian metric `g` of signature `(n, 1)` and time
orientation `τ`, this module constructs a smooth widened Lorentzian metric `g̃_λ` of signature
`(n, 1)` and time orientation `τ̃_λ` whose open future timelike cones strictly contain all
future-pointing `g`-causal vectors while preserving `IsLipGloballyHyperbolic n g̃_λ τ̃_λ`.

## Main declarations

* `Lorentzian.exists_widenedMetric_isLipGloballyHyperbolic`
* `Lorentzian.exists_widenedMetric_minkowski2_witness`
-/

public section

noncomputable section

open Bundle FiberBundle Filter Function Manifold MeasureTheory Metric
  PaperLib.Geometry.Lorentzian Set TauCeti TauCeti.Manifold Topology
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace Lorentzian


section CompactBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

private theorem lipschitzOnWith_one_union_set {Y : Type*} [PseudoMetricSpace Y]
    {f : ℝ → Y} {s₁ s₂ : Set ℝ} {b : ℝ} (hb₁ : b ∈ s₁) (hb₂ : b ∈ s₂)
    (hs₁ : ∀ x ∈ s₁, x ≤ b) (hs₂ : ∀ y ∈ s₂, b ≤ y)
    (h₁ : LipschitzOnWith 1 f s₁) (h₂ : LipschitzOnWith 1 f s₂) :
    LipschitzOnWith 1 f (s₁ ∪ s₂) := by
  have hcross : ∀ {u v : ℝ}, u ∈ s₁ → v ∈ s₂ → edist (f u) (f v) ≤ 1 * edist u v :=
    fun {u v} hu hv ↦ by
      have htri := (edist_triangle (f u) (f b) (f v)).trans (add_le_add (h₁ hu hb₁) (h₂ hb₂ hv))
      simp only [ENNReal.coe_one, one_mul, edist_dist] at htri ⊢
      rw [← ENNReal.ofReal_add dist_nonneg dist_nonneg] at htri
      refine htri.trans_eq (congrArg ENNReal.ofReal ?_)
      rw [Real.dist_eq, Real.dist_eq, Real.dist_eq,
        abs_of_nonpos (sub_nonpos.mpr (hs₁ u hu)), abs_of_nonpos (sub_nonpos.mpr (hs₂ v hv)),
        abs_of_nonpos (sub_nonpos.mpr ((hs₁ u hu).trans (hs₂ v hv)))]
      ring
  rintro x (hx | hx) y (hy | hy)
  · exact h₁ hx hy
  · exact hcross hx hy
  · rw [edist_comm (f x) (f y), edist_comm x y]; exact hcross hy hx
  · exact h₂ hx hy

private theorem norm_curveVelocity_le_one_of_lip1 [T2Space X] [PreconnectedSpace X]
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    {γ_w : ℝ → WithMetric g_R} {a b t : ℝ}
    (hlip : let _ : MetricSpace (WithMetric g_R) :=
        MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      LipschitzOnWith 1 γ_w (Icc a b))
    (ht : t ∈ Ioo a b) (hmd : MDifferentiableAt 𝓘(ℝ, ℝ) I γ_w t) :
    ‖curveVelocity I γ_w t‖ ≤ 1 := by
  let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R)
  refine le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_
  have hrpos : 0 < r := zero_lt_one.trans hr
  have hev := TauCeti.Manifold.eventually_enorm_apply_extChartAt_sub_le (I := I) (γ_w t) hr
    (F := TangentSpace I (γ_w t))
  have hcomp : Tendsto (fun h : ℝ ↦ γ_w (t + h)) (𝓝[>] (0 : ℝ)) (𝓝 (γ_w t)) :=
    (hmd.continuousAt.tendsto.comp ((continuous_const_add t).tendsto' 0 t (add_zero t))).mono_left
      nhdsWithin_le_nhds
  have hmem : ∀ᶠ h : ℝ in 𝓝[>] 0, t + h ∈ Icc a b := by
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr ht.2)] with h hh
    exact ⟨by linarith [ht.1, hh.1], by linarith [hh.2]⟩
  have hchart : HasDerivAt (extChartAt I (γ_w t) ∘ γ_w) (curveVelocity I γ_w t) t :=
    hasDerivAt_extChartAt_comp_curve (hasMFDerivAt_curveVelocity hmd)
  let L : E →L[ℝ] TangentSpace I (γ_w t) :=
    (LinearMap.id : E →ₗ[ℝ] TangentSpace I (γ_w t)).toContinuousLinearMap
  have hslope : Tendsto (fun h : ℝ ↦ ‖h⁻¹ • L (extChartAt I (γ_w t) (γ_w (t + h)) -
      extChartAt I (γ_w t) (γ_w t))‖) (𝓝[>] 0) (𝓝 ‖curveVelocity I γ_w t‖) := by
    have htr : Tendsto (fun h : ℝ ↦ slope (extChartAt I (γ_w t) ∘ γ_w) t (t + h))
        (𝓝[>] 0) (𝓝 (curveVelocity I γ_w t)) := by
      refine (hasDerivAt_iff_tendsto_slope.mp hchart).comp ?_
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_const_add t).tendsto' 0 t (add_zero t) |>.mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun h (hh : 0 < h) ↦ ?_)
      simp only [mem_compl_iff, mem_singleton_iff]; linarith
    have hL := (L.continuous.continuousAt.tendsto.comp htr).norm
    have hLv : L (curveVelocity I γ_w t) = curveVelocity I γ_w t := rfl
    rw [hLv] at hL
    simpa only [Function.comp_apply, slope_def_module, add_sub_cancel_left, L.map_smul] using hL
  refine le_of_tendsto hslope ?_
  filter_upwards [hcomp.eventually hev, hmem, self_mem_nhdsWithin] with h hh hth (hpos : 0 < h)
  have hbound : ‖L (extChartAt I (γ_w t) (γ_w (t + h)) - extChartAt I (γ_w t) (γ_w t))‖ₑ ≤
      ENNReal.ofReal r * ‖ContinuousLinearMap.id ℝ (TangentSpace I (γ_w t))‖ₑ *
        edist (γ_w t) (γ_w (t + h)) :=
    hh (ContinuousLinearMap.id ℝ (TangentSpace I (γ_w t)))
  have hdist : edist (γ_w t) (γ_w (t + h)) ≤ ENNReal.ofReal h := by
    refine (hlip ⟨ht.1.le, ht.2.le⟩ hth).trans ?_
    rw [ENNReal.coe_one, one_mul, edist_dist, Real.dist_eq, show t - (t + h) = -h by ring,
      abs_neg, abs_of_pos hpos]
  have hid_le : ‖ContinuousLinearMap.id ℝ (TangentSpace I (γ_w t))‖ₑ ≤ 1 := by
    rw [← ofReal_norm]; exact ENNReal.ofReal_le_one.mpr ContinuousLinearMap.norm_id_le
  have hle : ‖L (extChartAt I (γ_w t) (γ_w (t + h)) - extChartAt I (γ_w t) (γ_w t))‖ₑ ≤
      ENNReal.ofReal (r * h) := by
    calc ‖L (extChartAt I (γ_w t) (γ_w (t + h)) - extChartAt I (γ_w t) (γ_w t))‖ₑ
        ≤ ENNReal.ofReal r * ‖ContinuousLinearMap.id ℝ (TangentSpace I (γ_w t))‖ₑ *
            edist (γ_w t) (γ_w (t + h)) := hbound
      _ ≤ ENNReal.ofReal r * 1 * ENNReal.ofReal h := by gcongr
      _ = ENNReal.ofReal (r * h) := by rw [mul_one, ENNReal.ofReal_mul hrpos.le]
  rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (mul_pos hrpos hpos).le] at hle
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
  calc h⁻¹ * ‖L (extChartAt I (γ_w t) (γ_w (t + h)) - extChartAt I (γ_w t) (γ_w t))‖
      ≤ h⁻¹ * (r * h) := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hpos.le)
    _ = r := by field_simp [hpos.ne']

private theorem ae_one_le_norm_curveVelocity_of_unitSpeed [T2Space X] [PreconnectedSpace X]
    [I.Boundaryless]
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    {γ : ℝ → X} {a b : ℝ}
    (hlip : let _ : MetricSpace (WithMetric g_R) :=
        MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ γ) (Icc a b))
    (hlen : Manifold.pathELength I (WithMetric.toWithMetric g_R ∘ γ) a b = ENNReal.ofReal (b - a)) :
    ∀ᵐ t ∂(volume.restrict (Icc a b)),
      1 ≤ ‖curveVelocity I (WithMetric.toWithMetric g_R ∘ γ) t‖ := by
  let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R)
  set γ_w : ℝ → WithMetric g_R := WithMetric.toWithMetric g_R ∘ γ
  have hloc := IsLocalLipschitzCurveOn.of_lipschitzOnWith_withMetric g_R hlip
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  have hnorm_mf : ∀ t, ‖mfderiv 𝓘(ℝ, ℝ) I γ_w t 1‖ = ‖curveVelocity I γ_w t‖ :=
    fun _ ↦ by simp only [curveVelocity_apply]; rfl
  have hf_le : ∀ᵐ t ∂(volume.restrict (Ioo a b)),
      ‖mfderiv 𝓘(ℝ, ℝ) I γ_w t 1‖ₑ ≤ (1 : ℝ≥0∞) := by
    filter_upwards [ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
        hloc.ae_mdifferentiableAt_Icc,
      ae_restrict_mem measurableSet_Ioo] with t hmd ht
    have hmd_w : MDifferentiableAt 𝓘(ℝ, ℝ) I γ_w t :=
      (WithMetric.hasMFDerivAt_toWithMetric (γ t) (g := g_R)).mdifferentiableAt.comp t hmd
    rw [← ofReal_norm, hnorm_mf]
    exact ENNReal.ofReal_le_one.mpr (norm_curveVelocity_le_one_of_lip1 g_R hlip ht hmd_w)
  have hint_eq : ∫⁻ t in Ioo a b, ‖mfderiv 𝓘(ℝ, ℝ) I γ_w t 1‖ₑ = ENNReal.ofReal (b - a) := by
    rwa [← Manifold.pathELength_eq_lintegral_mfderiv_Ioo]
  have hint_one : ∫⁻ _ in Ioo a b, (1 : ℝ≥0∞) = ENNReal.ofReal (b - a) := by
    rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, one_mul]
  have hae_eq := ae_eq_of_ae_le_of_lintegral_le hf_le
    (by rw [hint_eq]; exact ENNReal.ofReal_ne_top) aemeasurable_const
    (by rw [hint_eq, hint_one])
  filter_upwards [hae_eq] with t ht
  rw [← ofReal_norm, hnorm_mf] at ht
  have h1 := ht.ge
  rwa [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)] at h1

private theorem ae_one_le_norm_curveVelocity_sub
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    {γ : ℝ → X} {a b c : ℝ}
    (h : ∀ᵐ t ∂(volume.restrict (Icc a b)),
      1 ≤ ‖curveVelocity I (WithMetric.toWithMetric g_R ∘ γ) t‖) :
    ∀ᵐ t ∂(volume.restrict (Icc (a + c) (b + c))),
      1 ≤ ‖curveVelocity I (fun s ↦ WithMetric.toWithMetric g_R (γ (s - c))) t‖ := by
  have hmp : MeasurePreserving (fun t : ℝ ↦ t - c) volume volume :=
    measurePreserving_sub_right volume c
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hmp.quasiMeasurePreserving.ae
    ((ae_restrict_iff' measurableSet_Icc).mp h)] with t ht hmem
  have hsub_mem : t - c ∈ Icc a b := ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  have hderiv : HasDerivAt (fun s : ℝ ↦ s - c) 1 t := (hasDerivAt_id t).sub_const c
  by_cases hmd : MDifferentiableAt 𝓘(ℝ, ℝ) I (WithMetric.toWithMetric g_R ∘ γ) (t - c)
  · have heq := curveVelocity_comp hderiv hmd
    change curveVelocity I (fun s ↦ WithMetric.toWithMetric g_R (γ (s - c))) t =
      (1 : ℝ) • curveVelocity I (WithMetric.toWithMetric g_R ∘ γ) (t - c) at heq
    rw [heq, one_smul]
    exact ht hsub_mem
  · have hzero := ht hsub_mem
    rw [curveVelocity_apply, mfderiv_zero_of_not_mdifferentiableAt hmd] at hzero
    change 1 ≤ ‖(0 : TangentSpace I _)‖ at hzero
    rw [norm_zero] at hzero
    linarith

private theorem ae_one_le_norm_curveVelocity_congr_set
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    {γ₁ γ₂ : ℝ → WithMetric g_R} {a b : ℝ} (heq : EqOn γ₁ γ₂ (Icc a b))
    (h : ∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ ‖curveVelocity I γ₂ t‖) :
    ∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ ‖curveVelocity I γ₁ t‖ := by
  have hnorm : ∀ {x y : WithMetric g_R} (_ : x = y) {u : TangentSpace I x} {w : TangentSpace I y},
      HEq u w → ‖u‖ = ‖w‖ := by rintro _ _ rfl _ _ rfl; rfl
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm] at h ⊢
  filter_upwards [h, ae_restrict_mem measurableSet_Ioo] with t ht hoo
  have hev : γ₁ =ᶠ[𝓝 t] γ₂ := eventuallyEq_of_mem (Icc_mem_nhds hoo.1 hoo.2) heq
  rwa [hnorm (heq (Ioo_subset_Icc_self hoo)) (heq_of_eq hev.curveVelocity_eq)]

/-- Extend a curve `β` on `[0, L]` with `g_R`-speed `≥ 1` a.e. forward to `[0, ∞)` by a
unit-`g_R`-speed `τ_ray`-future-timelike ray starting at `β L`. -/
private theorem exists_unitSpeed_ray_extension [T2Space X] [PreconnectedSpace X] [I.Boundaryless]
    {g_ray : ContMDiffNondegenerateMetric (I := I) (M := X)} (τ_ray : TimeOrientation g_ray)
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    (hcomp : let _ : MetricSpace (WithMetric g_R) :=
        MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      CompleteSpace (WithMetric g_R))
    {β : ℝ → X} {L : ℝ} (hL : 0 < L)
    (hlip : let _ : MetricSpace (WithMetric g_R) :=
        MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ β) (Icc 0 L))
    (hspeed : ∀ᵐ t ∂(volume.restrict (Icc 0 L)),
      1 ≤ ‖curveVelocity I (WithMetric.toWithMetric g_R ∘ β) t‖) :
    ∃ β_ext : ℝ → X,
      EqOn β_ext β (Icc 0 L) ∧ β_ext 0 = β 0 ∧ β_ext L = β L ∧
      (∀ T > L, IsLipFutureCausalCurveOn τ_ray β_ext L T) ∧
      (let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R);
        LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ β_ext) (Ici 0)) ∧
      (∀ T > 0, ∀ᵐ t ∂(volume.restrict (Icc 0 T)),
        1 ≤ ‖curveVelocity I (WithMetric.toWithMetric g_R ∘ β_ext) t‖) := by
  let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R)
  obtain ⟨γ_ext, hγ_ext0, -, -, hγ_ext_fc, hγ_ext_lip, hγ_ext_len, -⟩ :=
    exists_unitSpeed_futureTimelike_curve_of_complete τ_ray g_R hcomp (β L)
  let β_ext : ℝ → X := fun t ↦ if t ≤ L then β t else γ_ext (t - L)
  have heq1 : EqOn β_ext β (Icc 0 L) := fun t ht ↦ by simp only [β_ext, ht.2, ↓reduceIte]
  have heq2 : EqOn β_ext (fun t ↦ γ_ext (t - L)) (Ici L) := fun t ht ↦
    ht.eq_or_lt.elim
      (fun h ↦ by simp only [β_ext, ← h, le_rfl, ↓reduceIte, sub_self, hγ_ext0])
      (fun h ↦ by simp only [β_ext, h.not_ge, ↓reduceIte])
  have hlip_ext : LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ β_ext) (Ici 0) := by
    have h1 : LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ β_ext) (Icc 0 L) := fun s hs t ht ↦
      by simpa only [Function.comp_apply, heq1 hs, heq1 ht] using hlip hs ht
    have h2 : LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ β_ext) (Ici L) := fun s hs t ht ↦ by
      have h' := hγ_ext_lip (sub_nonneg.mpr hs) (sub_nonneg.mpr ht)
      simpa only [Function.comp_apply, heq2 hs, heq2 ht, edist_dist, Real.dist_eq,
        sub_sub_sub_cancel_right] using h'
    have hunion : Icc 0 L ∪ Ici L = Ici 0 := by
      ext t; simp only [mem_union, mem_Icc, mem_Ici]
      exact ⟨fun h ↦ h.elim (·.1) (hL.le.trans ·),
        fun ht ↦ (le_or_gt t L).imp (fun h ↦ ⟨ht, h⟩) (·.le)⟩
    rw [← hunion]
    exact lipschitzOnWith_one_union_set (right_mem_Icc.mpr hL.le) self_mem_Ici
      (fun _ h ↦ h.2) (fun _ h ↦ h) h1 h2
  have hfc_ray : ∀ T > L, IsLipFutureCausalCurveOn τ_ray β_ext L T := fun T hT ↦ by
    have h3 : IsLipFutureCausalCurveOn τ_ray (fun t ↦ γ_ext (t - L)) L T := by
      simpa only [← sub_eq_add_neg, sub_neg_eq_add, zero_add, sub_add_cancel] using
        (hγ_ext_fc 0 (T - L) (sub_pos.mpr hT)).comp_add_const (c := -L)
    exact h3.congr fun t ht ↦ heq2 ht.1
  have hspeed1 : ∀ᵐ t ∂(volume.restrict (Icc 0 L)),
      1 ≤ ‖curveVelocity I (WithMetric.toWithMetric g_R ∘ β_ext) t‖ :=
    ae_one_le_norm_curveVelocity_congr_set g_R
      (fun _ ht ↦ congrArg (WithMetric.toWithMetric g_R) (heq1 ht)) hspeed
  have hspeed2 : ∀ T > L, ∀ᵐ t ∂(volume.restrict (Icc L T)),
      1 ≤ ‖curveVelocity I (WithMetric.toWithMetric g_R ∘ β_ext) t‖ := fun T hT ↦ by
    refine ae_one_le_norm_curveVelocity_congr_set g_R
      (fun _ ht ↦ congrArg (WithMetric.toWithMetric g_R) (heq2 ht.1)) ?_
    have hlen2 : Manifold.pathELength I (WithMetric.toWithMetric g_R ∘ γ_ext) 0 (T - L) =
        ENNReal.ofReal ((T - L) - 0) := hγ_ext_len 0 (T - L) le_rfl (sub_nonneg.mpr hT.le)
    have hs0 := ae_one_le_norm_curveVelocity_of_unitSpeed g_R
      (hγ_ext_lip.mono Icc_subset_Ici_self) hlen2
    simpa only [zero_add, sub_add_cancel] using ae_one_le_norm_curveVelocity_sub g_R (c := L) hs0
  refine ⟨β_ext, heq1, heq1 (left_mem_Icc.mpr hL.le), heq1 (right_mem_Icc.mpr hL.le),
    hfc_ray, hlip_ext, fun T _ ↦ ?_⟩
  rcases le_or_gt T L with hTL | hLT
  · exact ae_mono (Measure.restrict_mono (Icc_subset_Icc_right hTL) le_rfl) hspeed1
  · rw [← Icc_union_Icc_eq_Icc hL.le hLT.le, ae_restrict_union_iff]
    exact ⟨hspeed1, hspeed2 T hLT⟩

/-- Arzelà--Ascoli diagonal extraction on `[0, ∞)` when initial points `β_seq n 0` lie in a compact
set `B`. -/
private theorem exists_subseq_tendstoUniformlyOn_Ici_of_mem_compact [T2Space X]
    [PreconnectedSpace X]
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    (hprop : let _ : MetricSpace (WithMetric g_R) :=
        MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      ProperSpace (WithMetric g_R))
    {B : Set X} (hB : IsCompact B) {β_seq : ℕ → ℝ → X} (h0 : ∀ n, β_seq n 0 ∈ B)
    (hlip : ∀ n,
      let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ β_seq n) (Ici 0)) :
    ∃ (β : ℝ → X) (φ : ℕ → ℕ),
      StrictMono φ ∧ β 0 ∈ B ∧
      (let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R);
        LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ β) (Ici 0) ∧
        ∀ T > 0, TendstoUniformlyOn (fun k ↦ WithMetric.toWithMetric g_R ∘ β_seq (φ k))
          (WithMetric.toWithMetric g_R ∘ β) atTop (Icc 0 T)) := by
  let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R)
  let p₀_w : WithMetric g_R := WithMetric.toWithMetric g_R (β_seq 0 0)
  have hB_w : IsCompact (WithMetric.toWithMetric g_R '' B) :=
    hB.image WithMetric.continuous_toWithMetric
  obtain ⟨R_B, hR_B⟩ := hB_w.isBounded.subset_closedBall p₀_w
  let K_m : ℕ → Set X := fun m ↦
    WithMetric.ofWithMetric '' closedBall p₀_w (R_B + ((m + 1 : ℕ) : ℝ))
  have hKm_comp : ∀ m, IsCompact (K_m m) := fun m ↦
    (isCompact_closedBall p₀_w _).image WithMetric.continuous_ofWithMetric
  have hKm_maps : ∀ m n, MapsTo (β_seq n) (Icc 0 ((m + 1 : ℕ) : ℝ)) (K_m m) := fun m n t ht ↦ by
    refine ⟨WithMetric.toWithMetric g_R (β_seq n t), mem_closedBall.mpr ?_,
      WithMetric.ofWithMetric_toWithMetric g_R _⟩
    have hd1 : dist (WithMetric.toWithMetric g_R (β_seq n t))
        (WithMetric.toWithMetric g_R (β_seq n 0)) ≤ (m + 1 : ℕ) := by
      have h0n := hlip n ht.1 (self_mem_Ici : (0 : ℝ) ∈ Ici 0)
      rw [Function.comp_apply, Function.comp_apply, edist_dist, edist_dist, ENNReal.coe_one,
        one_mul, Real.dist_eq, sub_zero, abs_of_nonneg ht.1,
        ENNReal.ofReal_le_ofReal_iff ht.1] at h0n
      exact h0n.trans ht.2
    have hd2 : dist (WithMetric.toWithMetric g_R (β_seq n 0)) p₀_w ≤ R_B :=
      mem_closedBall.mp (hR_B (mem_image_of_mem _ (h0 n)))
    exact (dist_triangle _ (WithMetric.toWithMetric g_R (β_seq n 0)) _).trans (by linarith)
  have hextract_m : ∀ (m : ℕ) (ψ : ℕ → ℕ), StrictMono ψ →
      ∃ (u : ℝ → X) (ψ' : ℕ → ℕ), StrictMono ψ' ∧
        TendstoUniformlyOn (fun k ↦ WithMetric.toWithMetric g_R ∘ β_seq (ψ (ψ' k)))
          (WithMetric.toWithMetric g_R ∘ u) atTop (Icc 0 ((m + 1 : ℕ) : ℝ)) := fun m ψ _ ↦ by
    obtain ⟨u, ψ', hψ', _, _, hunif⟩ :=
      exists_subseq_tendstoUniformlyOn_Icc_of_lipschitzOnWith_withMetric g_R (hKm_comp m)
        (fun k ↦ hKm_maps m (ψ k)) (fun k ↦ (hlip (ψ k)).mono Icc_subset_Ici_self)
    exact ⟨u, ψ', hψ', hunif⟩
  choose u_step ψ_step hψ_step hu_step using hextract_m
  let θ : ℕ → {ψ : ℕ → ℕ // StrictMono ψ} := fun m ↦ Nat.rec
    ⟨ψ_step 0 id strictMono_id, hψ_step 0 id strictMono_id⟩
    (fun m θm ↦ ⟨θm.1 ∘ ψ_step (m + 1) θm.1 θm.2, θm.2.comp (hψ_step (m + 1) θm.1 θm.2)⟩) m
  have hθ_unif : ∀ m, ∃ u : ℝ → X,
      TendstoUniformlyOn (fun k ↦ WithMetric.toWithMetric g_R ∘ β_seq ((θ m).1 k))
        (WithMetric.toWithMetric g_R ∘ u) atTop (Icc 0 ((m + 1 : ℕ) : ℝ)) := fun m ↦ match m with
    | 0 => ⟨u_step 0 id strictMono_id, hu_step 0 id strictMono_id⟩
    | m + 1 => ⟨u_step (m + 1) (θ m).1 (θ m).2, hu_step (m + 1) (θ m).1 (θ m).2⟩
  have hsub : ∀ m n, m ≤ n → ∀ a, ∃ b, a ≤ b ∧ (θ n).1 a = (θ m).1 b := fun m n hmn a ↦ by
    induction n, hmn using Nat.le_induction generalizing a with
    | base => exact ⟨a, le_rfl, rfl⟩
    | succ n _ ih =>
      obtain ⟨b, hab, hb⟩ := ih (ψ_step (n + 1) (θ n).1 (θ n).2 a)
      exact ⟨b, ((hψ_step _ _ _).id_le a).trans hab, hb⟩
  let φ : ℕ → ℕ := fun k ↦ (θ k).1 k
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
    (θ k).2 (((hψ_step (k + 1) (θ k).1 (θ k).2).id_le (k + 1)).trans_lt' k.lt_succ_self)
  have hconv_Icc : ∀ m : ℕ, ∃ u : ℝ → X,
      TendstoUniformlyOn (fun k ↦ WithMetric.toWithMetric g_R ∘ β_seq (φ k))
        (WithMetric.toWithMetric g_R ∘ u) atTop (Icc 0 ((m + 1 : ℕ) : ℝ)) := fun m ↦ by
    obtain ⟨u, hu⟩ := hθ_unif m
    refine ⟨u, Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_⟩
    obtain ⟨N', hN'⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hu ε hε)
    refine eventually_atTop.mpr ⟨max m N', fun k hk t ht ↦ ?_⟩
    obtain ⟨b, hkb, hbk⟩ := hsub m k (le_trans (le_max_left m N') hk) k
    simpa only [φ, hbk] using hN' b ((le_max_right m N').trans (hk.trans hkb)) t ht
  choose u_m hu_m using hconv_Icc
  have hpt : ∀ t ∈ Ici (0 : ℝ), ∃ z : WithMetric g_R,
      Tendsto (fun k ↦ WithMetric.toWithMetric g_R (β_seq (φ k) t)) atTop (𝓝 z) := fun t ht ↦ by
    obtain ⟨m, hm⟩ := exists_nat_gt t
    exact ⟨WithMetric.toWithMetric g_R (u_m m t),
      (hu_m m).tendsto_at ⟨ht, hm.le.trans (by exact_mod_cast Nat.le_succ m)⟩⟩
  choose u_w hu_w using fun t : ↥(Ici (0 : ℝ)) ↦ hpt t.1 t.2
  let β : ℝ → X := fun t ↦ if ht : 0 ≤ t then WithMetric.ofWithMetric (u_w ⟨t, ht⟩) else β_seq 0 0
  have hβ_tend : ∀ t ∈ Ici (0 : ℝ),
      Tendsto (fun k ↦ WithMetric.toWithMetric g_R (β_seq (φ k) t)) atTop
        (𝓝 (WithMetric.toWithMetric g_R (β t))) := fun t ht ↦ by
    have hite : β t = WithMetric.ofWithMetric (u_w ⟨t, ht⟩) := by
      dsimp only [β]; split_ifs with h; exacts [rfl, (h ht).elim]
    rw [congrArg (WithMetric.toWithMetric g_R) hite, WithMetric.toWithMetric_ofWithMetric]
    exact hu_w ⟨t, ht⟩
  have hβ0_B : β 0 ∈ B := hB.isClosed.mem_of_tendsto
    ((WithMetric.continuous_ofWithMetric.tendsto _).comp (hβ_tend 0 self_mem_Ici))
    (Eventually.of_forall fun k ↦ h0 (φ k))
  have hβ_lip : LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ β) (Ici 0) :=
    fun t₁ ht₁ t₂ ht₂ ↦ by
      rw [edist_dist, edist_dist, ENNReal.coe_one, one_mul,
        ENNReal.ofReal_le_ofReal_iff dist_nonneg]
      refine le_of_tendsto (Filter.Tendsto.dist (hβ_tend t₁ ht₁) (hβ_tend t₂ ht₂))
        (Eventually.of_forall fun k ↦ ?_)
      have hk := hlip (φ k) ht₁ ht₂
      rwa [edist_dist, edist_dist, ENNReal.coe_one, one_mul,
        ENNReal.ofReal_le_ofReal_iff dist_nonneg] at hk
  refine ⟨β, φ, hφ_mono, hβ0_B, hβ_lip, fun T _ ↦ ?_⟩
  obtain ⟨m, hm⟩ := exists_nat_gt T
  refine ((hu_m m).congr_right fun t ht ↦ tendsto_nhds_unique
    ((hu_m m).tendsto_at ht) (hβ_tend t ht.1)).mono ?_
  exact Icc_subset_Icc_right (hm.le.trans (by exact_mod_cast Nat.le_succ m))

/-- **Compact uniform `g_R`-length bound**: for any compact `B ⊆ X`, there exist `ε > 0` and
`L_max > 0` bounding the `g_R`-length of every unit-`g_R`-speed `g_ε`-causal curve inside `B`. -/
private theorem exists_constWidened_length_bound_on_compact [T2Space X] [PreconnectedSpace X]
    [I.Boundaryless] {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ : TimeOrientation g}
    (hgh : IsLipGloballyHyperbolic n g τ)
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    (hprop : let _ : MetricSpace (WithMetric g_R) :=
        MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      ProperSpace (WithMetric g_R))
    (hcomp : let _ : MetricSpace (WithMetric g_R) :=
        MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      CompleteSpace (WithMetric g_R))
    {B : Set X} (hB : IsCompact B) :
    ∃ (ε : ℝ) (hε : 0 < ε) (L_max : ℝ), 0 < L_max ∧
      ∀ (γ : ℝ → X) (L : ℝ), 0 < L →
        IsLipFutureCausalCurveOn (constWidenedTimeOrientation g τ ε hε) γ 0 L →
        MapsTo γ (Icc 0 L) B →
        (let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R);
          LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ γ) (Icc 0 L)) →
        (∀ᵐ t ∂(volume.restrict (Icc 0 L)),
          1 ≤ ‖curveVelocity I (WithMetric.toWithMetric g_R ∘ γ) t‖) →
        L ≤ L_max := by
  let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R)
  obtain ⟨hg, -, -⟩ := (isLipGloballyHyperbolic_iff n g τ).mp hgh
  by_contra hnone
  have hex : ∀ k : ℕ, ∃ (γ : ℝ → X) (L : ℝ), 0 < L ∧ ((k : ℝ) + 1) < L ∧
      IsLipFutureCausalCurveOn
        (constWidenedTimeOrientation g τ (1 / ((k : ℝ) + 1)) (by positivity)) γ 0 L ∧
      MapsTo γ (Icc 0 L) B ∧
      LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ γ) (Icc 0 L) ∧
      (∀ᵐ t ∂(volume.restrict (Icc 0 L)),
        1 ≤ ‖curveVelocity I (WithMetric.toWithMetric g_R ∘ γ) t‖) := by
    intro k
    by_contra hk
    exact hnone ⟨1 / ((k : ℝ) + 1), by positivity, (k : ℝ) + 1, by positivity,
      fun γ L hL hfc hmaps hlip hsp ↦ le_of_not_gt fun hgt ↦
        hk ⟨γ, L, hL, hgt, hfc, hmaps, hlip, hsp⟩⟩
  choose γ_k L_k hLk_pos hLk_gt hγk_fc hγk_B hγk_lip hγk_sp using hex
  have hray := fun k ↦ exists_unitSpeed_ray_extension τ g_R hcomp (hLk_pos k) (hγk_lip k)
    (hγk_sp k)
  choose β_seq hβ_eq hβ0 _ hβ_ray hβ_lip hβ_speed using hray
  obtain ⟨β, φ, hφ_mono, _, hβ_lim_lip, hβ_unif⟩ :=
    exists_subseq_tendstoUniformlyOn_Ici_of_mem_compact g_R hprop hB
      (fun k ↦ hβ0 k ▸ hγk_B k (left_mem_Icc.mpr (hLk_pos k).le)) hβ_lip
  have hβ_loclip : ∀ T > 0, IsLocalLipschitzCurveOn I β (Icc 0 T) := fun T _ ↦
    IsLocalLipschitzCurveOn.of_lipschitzOnWith_withMetric g_R (hβ_lim_lip.mono Icc_subset_Ici_self)
  -- For every `m : ℕ` and `k ≥ m`, `β_seq (φ k)` is `g_{1 / (m + 1)}`-causal on `[0, T]`:
  have hβ_fc_m : ∀ (m k : ℕ) (T : ℝ), m ≤ k → 0 < T →
      IsLipFutureCausalCurveOn
        (constWidenedTimeOrientation g τ (1 / ((m : ℝ) + 1)) (by positivity))
        (β_seq (φ k)) 0 T := fun m k T hmk hT ↦ by
    have hle_ε : 1 / (((φ k : ℕ) : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity)
        (by exact_mod_cast Nat.succ_le_succ (hmk.trans (hφ_mono.id_le k)))
    have h1 : IsLipFutureCausalCurveOn
        (constWidenedTimeOrientation g τ (1 / ((m : ℝ) + 1)) (by positivity))
        (β_seq (φ k)) 0 (L_k (φ k)) :=
      isLipFutureCausalCurveOn_widened_mono contMDiff_const _ contMDiff_const _
        ((hγk_fc (φ k)).congr (hβ_eq (φ k))) fun _ _ ↦ hle_ε
    rcases le_or_gt T (L_k (φ k)) with hTL | hLT
    · exact h1.mono le_rfl hT hTL
    · exact h1.trans (isLipFutureCausalCurveOn_widened_of_base _ contMDiff_const _
        (hβ_ray (φ k) T hLT))
  have hhg0 : IsLorentzianMetric n
      (constWidenedMetric g τ (1 / (((0 : ℕ) : ℝ) + 1)) (by positivity)) :=
    isLorentzianMetric_widenedMetric hg τ _ contMDiff_const _
  obtain ⟨-, hβ_not_top⟩ := isLipFutureCausalCurveOn_and_not_tendsto_of_tendstoUniformlyOn
    hhg0 (constWidenedTimeOrientation g τ (1 / (((0 : ℕ) : ℝ) + 1)) (by positivity)) g_R
    (fun k T hT ↦ hβ_fc_m 0 k T (Nat.zero_le k) hT) hβ_loclip one_pos
    (fun k T hT ↦ hβ_speed (φ k) T hT) hβ_unif
  have hβ_g_fc : ∀ a b : ℝ, 0 ≤ a → a < b → IsLipFutureCausalCurveOn τ β a b :=
    fun a b ha hab ↦ by
      have hb : 0 < b := ha.trans_lt hab
      have h0b : IsLipFutureCausalCurveOn τ β 0 b := by
        refine isLipFutureCausalCurveOn_of_forall_constWidened hb (hβ_loclip b hb) fun m ↦ ?_
        have hhgm : IsLorentzianMetric n
            (constWidenedMetric g τ (1 / ((m : ℝ) + 1)) (by positivity)) :=
          isLorentzianMetric_widenedMetric hg τ _ contMDiff_const _
        have hunif_m : TendstoUniformlyOn
            (fun j ↦ WithMetric.toWithMetric g_R ∘ β_seq (φ (j + m)))
            (WithMetric.toWithMetric g_R ∘ β) atTop (Icc 0 b) := by
          rw [Metric.tendstoUniformlyOn_iff]
          intro ε hε
          obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
            (Metric.tendstoUniformlyOn_iff.mp (hβ_unif b hb) ε hε)
          exact eventually_atTop.mpr ⟨N₀, fun j hj t ht ↦ hN₀ (j + m) (by omega) t ht⟩
        exact isLipFutureCausalCurveOn_of_tendstoUniformlyOn_Icc hhgm _ g_R hb
          (fun j ↦ hβ_fc_m m (j + m) b (Nat.le_add_left m j) hb)
          (hβ_loclip b hb) one_pos (fun j ↦ hβ_speed (φ (j + m)) b hb) hunif_m
      exact h0b.mono ha hab le_rfl
  have hβ_in_B : ∀ t ≥ 0, β t ∈ B := fun t ht ↦ by
    obtain ⟨N_t, hN_t⟩ := exists_nat_gt t
    refine hB.isClosed.mem_of_tendsto
      ((WithMetric.continuous_ofWithMetric.tendsto _).comp
        ((hβ_unif (t + 1) (by linarith)).tendsto_at ⟨ht, by linarith⟩)) ?_
    filter_upwards [eventually_ge_atTop N_t] with k hk
    have ht_le : t ≤ L_k (φ k) := by
      have h1 : (N_t : ℝ) ≤ (φ k : ℝ) := by exact_mod_cast hk.trans (hφ_mono.id_le k)
      linarith [hLk_gt (φ k)]
    dsimp only [Function.comp_apply]
    rw [hβ_eq (φ k) ⟨ht, ht_le⟩]
    exact hγk_B (φ k) ⟨ht, ht_le⟩
  obtain ⟨δ_opp, hδ0, -, -, hδ_fc, -, -, hδ_not⟩ :=
    exists_unitSpeed_futureTimelike_curve_of_complete (reverseTimeOrientation τ) g_R hcomp (β 0)
  let γ_past : ℝ → X := fun t ↦ δ_opp (-t)
  have hγ_past0 : γ_past 0 = β 0 := by simp [γ_past, hδ0]
  have hγ_past_fc : ∀ a b : ℝ, a < b → IsLipFutureCausalCurveOn τ γ_past a b := fun a b hab ↦ by
    have h1 : IsLipPastCausalCurveOn τ δ_opp (-b) (-a) := by
      obtain ⟨hlt, hloc, hae⟩ :=
        (isLipFutureCausalCurveOn_iff _ _ _ _).mp (hδ_fc (-b) (-a) (neg_lt_neg hab))
      exact (isLipPastCausalCurveOn_iff _ _ _ _).mpr ⟨hlt, hloc,
        hae.mono fun s ⟨hmd, hfc⟩ ↦ ⟨hmd, (isFutureCausalVector_reverse_iff τ _ _).mp hfc⟩⟩
    simpa only [sub_neg_eq_add, zero_add, zero_sub] using h1.comp_sub_left 0
  have hγ_past_not : ¬ ∃ w : X, Tendsto γ_past atBot (𝓝 w) := fun ⟨w, hw⟩ ↦
    hδ_not ⟨w, by simpa only [γ_past, Function.comp_def, neg_neg] using
      (hw.comp tendsto_neg_atTop_atBot)⟩
  let β_full : ℝ → X := fun t ↦ if 0 ≤ t then β t else γ_past t
  have hfull_pos : ∀ {b : ℝ}, 0 < b → EqOn β_full β (Icc 0 b) := fun {b} _ t ht ↦ by
    simp only [β_full, ht.1, ↓reduceIte]
  have hfull_neg : ∀ {a : ℝ}, a < 0 → EqOn β_full γ_past (Icc a 0) := fun {a} _ t ht ↦
    ht.2.eq_or_lt.elim
      (fun h ↦ by simp only [β_full, h, le_rfl, ↓reduceIte, hγ_past0])
      (fun h ↦ by simp only [β_full, h.not_ge, ↓reduceIte])
  have hfull_inext : IsInextendibleLipFutureCausalCurve τ β_full := by
    rw [isInextendibleLipFutureCausalCurve_iff]
    refine ⟨fun a b hab ↦ ?_, fun ⟨w, hw⟩ ↦ ?_, fun ⟨w, hw⟩ ↦ ?_⟩
    · rcases le_or_gt b 0 with hb0 | hb0
      · have ha0 : a < 0 := hab.trans_le hb0
        exact ((hγ_past_fc a 0 ha0).congr (hfull_neg ha0)).mono le_rfl hab hb0
      rcases le_or_gt 0 a with ha0 | ha0
      · exact ((hβ_g_fc 0 b le_rfl hb0).congr (hfull_pos hb0)).mono ha0 hab le_rfl
      · exact ((hγ_past_fc a 0 ha0).congr (hfull_neg ha0)).trans
          ((hβ_g_fc 0 b le_rfl hb0).congr (hfull_pos hb0))
    · exact hβ_not_top ⟨w, hw.congr' (eventually_atTop.mpr
        ⟨0, fun t ht ↦ by simp only [β_full, ht, ↓reduceIte]⟩)⟩
    · exact hγ_past_not ⟨w, hw.congr' (eventually_atBot.mpr
        ⟨-1, fun t ht ↦ by simp only [β_full, show ¬ (0 : ℝ) ≤ t by linarith, ↓reduceIte]⟩)⟩
  have hev_out := (eventually_notMem_compact_of_isInextendibleLipFutureCausalCurve
    hgh hfull_inext hB).1
  obtain ⟨T_out, hT_out⟩ := eventually_atTop.mp hev_out
  have hmem := hβ_in_B (max 0 T_out) (le_max_left _ _)
  have hout := hT_out (max 0 T_out) (le_max_right _ _)
  simp only [β_full, le_max_left 0 T_out, ↓reduceIte] at hout
  exact hout hmem

/-- **Compact no-return shell barrier**: if `A, M, B` are compact and `J_g(A, A) ⊆ interior M`,
there exists `ε > 0` preventing any `g_ε`-causal curve inside `B` with endpoints in `A` from
leaving `interior M`. -/
private theorem exists_constWidened_shell_barrier [T2Space X] [PreconnectedSpace X]
    [I.Boundaryless] {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ : TimeOrientation g}
    (hgh : IsLipGloballyHyperbolic n g τ)
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    (hprop : let _ : MetricSpace (WithMetric g_R) :=
        MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      ProperSpace (WithMetric g_R))
    (hcomp : let _ : MetricSpace (WithMetric g_R) :=
        MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      CompleteSpace (WithMetric g_R))
    {A M B : Set X} (hA : IsCompact A) (hB : IsCompact B)
    (hhull : (⋃ x ∈ A, ⋃ y ∈ A, lipCausalSegment τ x y) ⊆ interior M) :
    ∃ (ε : ℝ) (hε : 0 < ε),
      ∀ (γ : ℝ → X) (a b : ℝ),
        IsLipFutureCausalCurveOn (constWidenedTimeOrientation g τ ε hε) γ a b →
        MapsTo γ (Icc a b) B → γ a ∈ A → γ b ∈ A →
        ∀ t ∈ Icc a b, γ t ∈ interior M := by
  let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R)
  obtain ⟨hg, -, -⟩ := (isLipGloballyHyperbolic_iff n g τ).mp hgh
  obtain ⟨ε_B, hε_B, L_max, hLmax_pos, hlen_B⟩ :=
    exists_constWidened_length_bound_on_compact hgh g_R hprop hcomp hB
  obtain ⟨N_B, hN_B⟩ := exists_nat_gt (1 / ε_B)
  have hA_sub_intM : A ⊆ interior M := fun x hx ↦
    hhull (mem_iUnion₂.mpr ⟨x, hx, mem_iUnion₂.mpr ⟨x, hx,
      (mem_lipCausalSegment_iff _ _ _ _).mpr ⟨.refl τ x, .refl τ x⟩⟩⟩)
  by_contra hnone
  have hex : ∀ k : ℕ, ∃ (γ : ℝ → X) (a b t_mid : ℝ),
      IsLipFutureCausalCurveOn
        (constWidenedTimeOrientation g τ (1 / (((k + N_B : ℕ) : ℝ) + 1)) (by positivity)) γ a b ∧
      MapsTo γ (Icc a b) B ∧ γ a ∈ A ∧ γ b ∈ A ∧
      t_mid ∈ Icc a b ∧ γ t_mid ∉ interior M := by
    intro k
    by_contra hk
    exact hnone ⟨1 / (((k + N_B : ℕ) : ℝ) + 1), by positivity,
      fun γ a b hfc hmaps ha hb t ht ↦
        by_contra fun hnot ↦ hk ⟨γ, a, b, t, hfc, hmaps, ha, hb, ht, hnot⟩⟩
  choose γ_k a_k b_k t_k hγk_fc hγk_B hγk_a hγk_b htk_mem hγk_not using hex
  -- Split each `γ_k` at `t_k` into unit-speed pieces `β₁_k` (`[0, L₁_k]`) and `β₂_k` (`[0, L₂_k]`):
  have hsplit : ∀ k : ℕ, ∃ (β₁ β₂ : ℝ → X) (L₁ L₂ : ℝ),
      0 < L₁ ∧ L₁ ≤ L_max ∧ 0 < L₂ ∧ L₂ ≤ L_max ∧
      β₁ 0 ∈ A ∧ β₁ L₁ = γ_k k (t_k k) ∧ β₂ 0 = γ_k k (t_k k) ∧ β₂ L₂ ∈ A ∧
      MapsTo β₁ (Icc 0 L₁) B ∧ MapsTo β₂ (Icc 0 L₂) B ∧
      IsLipFutureCausalCurveOn
        (constWidenedTimeOrientation g τ (1 / (((k + N_B : ℕ) : ℝ) + 1)) (by positivity))
        β₁ 0 L₁ ∧
      IsLipFutureCausalCurveOn
        (constWidenedTimeOrientation g τ (1 / (((k + N_B : ℕ) : ℝ) + 1)) (by positivity))
        β₂ 0 L₂ ∧
      LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ β₁) (Icc 0 L₁) ∧
      LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ β₂) (Icc 0 L₂) ∧
      (∀ᵐ t ∂(volume.restrict (Icc 0 L₁)),
        1 ≤ ‖curveVelocity I (WithMetric.toWithMetric g_R ∘ β₁) t‖) ∧
      (∀ᵐ t ∂(volume.restrict (Icc 0 L₂)),
        1 ≤ ‖curveVelocity I (WithMetric.toWithMetric g_R ∘ β₂) t‖) :=
    fun k ↦ by
      have hat_lt : a_k k < t_k k := lt_of_le_of_ne (htk_mem k).1 fun h ↦
        hγk_not k (h ▸ hA_sub_intM (hγk_a k))
      have htb_lt : t_k k < b_k k := lt_of_le_of_ne (htk_mem k).2 fun h ↦
        hγk_not k (h.symm ▸ hA_sub_intM (hγk_b k))
      obtain ⟨β₁, L₁, φ₁, hL₁, hφ₁_mono, hφ₁0, hφ₁L, heq₁, hβ₁0, hβ₁L, hfc₁, hlip₁, hlen₁⟩ :=
        exists_unitSpeed_reparam_isLipFutureCausalCurveOn _ g_R
          ((hγk_fc k).mono le_rfl hat_lt (htk_mem k).2)
      obtain ⟨β₂, L₂, φ₂, hL₂, hφ₂_mono, hφ₂0, hφ₂L, heq₂, hβ₂0, hβ₂L, hfc₂, hlip₂, hlen₂⟩ :=
        exists_unitSpeed_reparam_isLipFutureCausalCurveOn _ g_R
          ((hγk_fc k).mono (htk_mem k).1 htb_lt le_rfl)
      have hmaps₁ : MapsTo β₁ (Icc 0 L₁) B := fun s hs ↦ by
        rw [heq₁ hs, Function.comp_apply]
        exact hγk_B k ⟨hφ₁0 ▸ hφ₁_mono (left_mem_Icc.mpr hL₁.le) hs hs.1,
          (hφ₁L ▸ hφ₁_mono hs (right_mem_Icc.mpr hL₁.le) hs.2).trans (htk_mem k).2⟩
      have hmaps₂ : MapsTo β₂ (Icc 0 L₂) B := fun s hs ↦ by
        rw [heq₂ hs, Function.comp_apply]
        exact hγk_B k ⟨(htk_mem k).1.trans (hφ₂0 ▸ hφ₂_mono (left_mem_Icc.mpr hL₂.le) hs hs.1),
          hφ₂L ▸ hφ₂_mono hs (right_mem_Icc.mpr hL₂.le) hs.2⟩
      have hle_εB : 1 / (((k + N_B : ℕ) : ℝ) + 1) ≤ ε_B := by
        have hcast : (N_B : ℝ) ≤ ((k + N_B : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left N_B k
        have hgt : 1 / ε_B < ((k + N_B : ℕ) : ℝ) + 1 := by linarith [hN_B, hcast]
        rw [div_le_iff₀ (by positivity)]
        rw [div_lt_iff₀ hε_B] at hgt
        linarith
      have hsp₁ : ∀ᵐ t ∂(volume.restrict (Icc 0 L₁)),
          1 ≤ ‖curveVelocity I (WithMetric.toWithMetric g_R ∘ β₁) t‖ :=
        ae_one_le_norm_curveVelocity_of_unitSpeed g_R hlip₁
          (hlen₁ 0 L₁ le_rfl hL₁.le le_rfl)
      have hsp₂ : ∀ᵐ t ∂(volume.restrict (Icc 0 L₂)),
          1 ≤ ‖curveVelocity I (WithMetric.toWithMetric g_R ∘ β₂) t‖ :=
        ae_one_le_norm_curveVelocity_of_unitSpeed g_R hlip₂
          (hlen₂ 0 L₂ le_rfl hL₂.le le_rfl)
      have hL₁_le : L₁ ≤ L_max := hlen_B β₁ L₁ hL₁
        (isLipFutureCausalCurveOn_widened_mono contMDiff_const _ contMDiff_const _ hfc₁
          fun _ _ ↦ hle_εB) hmaps₁ hlip₁ hsp₁
      have hL₂_le : L₂ ≤ L_max := hlen_B β₂ L₂ hL₂
        (isLipFutureCausalCurveOn_widened_mono contMDiff_const _ contMDiff_const _ hfc₂
          fun _ _ ↦ hle_εB) hmaps₂ hlip₂ hsp₂
      exact ⟨β₁, β₂, L₁, L₂, hL₁, hL₁_le, hL₂, hL₂_le, hβ₁0.symm ▸ hγk_a k, hβ₁L, hβ₂0,
        hβ₂L.symm ▸ hγk_b k, hmaps₁, hmaps₂, hfc₁, hfc₂, hlip₁, hlip₂, hsp₁, hsp₂⟩
  choose β₁ β₂ L₁ L₂ hL₁ hL₁_le hL₂ hL₂_le hβ₁0 hβ₁L hβ₂0 hβ₂L hmaps₁ hmaps₂
    hfc₁ hfc₂ hlip₁ hlip₂ hsp₁ hsp₂ using hsplit
  have hray₁ := fun k ↦ exists_unitSpeed_ray_extension τ g_R hcomp (hL₁ k) (hlip₁ k) (hsp₁ k)
  choose β₁_ext hβ₁_eq hβ₁_e0 hβ₁_eL hβ₁_ray hβ₁_elip hβ₁_espeed using hray₁
  have hray₂ := fun k ↦ exists_unitSpeed_ray_extension τ g_R hcomp (hL₂ k) (hlip₂ k) (hsp₂ k)
  choose β₂_ext hβ₂_eq hβ₂_e0 hβ₂_eL hβ₂_ray hβ₂_elip hβ₂_espeed using hray₂
  obtain ⟨σ₁, φ₁, hφ₁_mono, -, hσ₁_lip, hσ₁_unif⟩ :=
    exists_subseq_tendstoUniformlyOn_Ici_of_mem_compact g_R hprop hB
      (fun k ↦ hβ₁_e0 k ▸ hmaps₁ k (left_mem_Icc.mpr (hL₁ k).le)) hβ₁_elip
  obtain ⟨σ₂, φ₂, hφ₂_mono, -, hσ₂_lip, hσ₂_unif⟩ :=
    exists_subseq_tendstoUniformlyOn_Ici_of_mem_compact g_R hprop hB
      (fun k ↦ hβ₂_e0 (φ₁ k) ▸ hmaps₂ (φ₁ k) (left_mem_Icc.mpr (hL₂ (φ₁ k)).le))
      (fun k ↦ hβ₂_elip (φ₁ k))
  obtain ⟨L₁_star, hL₁_mem, ψ₁, hψ₁_mono, hL₁_tend⟩ :=
    isCompact_Icc.isSeqCompact (x := fun k ↦ L₁ (φ₁ (φ₂ k))) fun k ↦ ⟨(hL₁ _).le, hL₁_le _⟩
  obtain ⟨L₂_star, hL₂_mem, ψ₂, hψ₂_mono, hL₂_tend⟩ :=
    isCompact_Icc.isSeqCompact (x := fun k ↦ L₂ (φ₁ (φ₂ (ψ₁ k)))) fun k ↦ ⟨(hL₂ _).le, hL₂_le _⟩
  let ψ : ℕ → ℕ := fun k ↦ φ₁ (φ₂ (ψ₁ (ψ₂ k)))
  have hψ_mono : StrictMono ψ := hφ₁_mono.comp (hφ₂_mono.comp (hψ₁_mono.comp hψ₂_mono))
  have hL₁_tend' : Tendsto (fun k ↦ L₁ (ψ k)) atTop (𝓝 L₁_star) :=
    hL₁_tend.comp hψ₂_mono.tendsto_atTop
  set T_up : ℝ := L_max + 1
  have hTup_pos : 0 < T_up := by dsimp [T_up]; positivity
  have hunif₁ : TendstoUniformlyOn (fun k ↦ WithMetric.toWithMetric g_R ∘ β₁_ext (ψ k))
      (WithMetric.toWithMetric g_R ∘ σ₁) atTop (Icc 0 T_up) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
      (Metric.tendstoUniformlyOn_iff.mp (hσ₁_unif T_up hTup_pos) ε hε)
    exact eventually_atTop.mpr ⟨K₀, fun k hk t ht ↦
      hK₀ (φ₂ (ψ₁ (ψ₂ k))) (hk.trans ((hφ₂_mono.comp (hψ₁_mono.comp hψ₂_mono)).id_le k)) t ht⟩
  have hunif₂ : TendstoUniformlyOn (fun k ↦ WithMetric.toWithMetric g_R ∘ β₂_ext (ψ k))
      (WithMetric.toWithMetric g_R ∘ σ₂) atTop (Icc 0 T_up) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
      (Metric.tendstoUniformlyOn_iff.mp (hσ₂_unif T_up hTup_pos) ε hε)
    exact eventually_atTop.mpr ⟨K₀, fun k hk t ht ↦
      hK₀ (ψ₁ (ψ₂ k)) (hk.trans ((hψ₁_mono.comp hψ₂_mono).id_le k)) t ht⟩
  have h_lim_fc : ∀ {f_ext : ℕ → ℝ → X} {f_base : ℕ → ℝ → X} {L_s : ℕ → ℝ} {σ : ℝ → X},
      LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ σ) (Ici 0) →
      TendstoUniformlyOn (fun k ↦ WithMetric.toWithMetric g_R ∘ f_ext (ψ k))
        (WithMetric.toWithMetric g_R ∘ σ) atTop (Icc 0 T_up) →
      (∀ k, EqOn (f_ext k) (f_base k) (Icc 0 (L_s k))) →
      (∀ k, L_s k ≤ L_max) →
      (∀ k, IsLipFutureCausalCurveOn
        (constWidenedTimeOrientation g τ (1 / (((k + N_B : ℕ) : ℝ) + 1)) (by positivity))
        (f_base k) 0 (L_s k)) →
      (∀ k (T : ℝ), L_s k < T → IsLipFutureCausalCurveOn τ (f_ext k) (L_s k) T) →
      (∀ k (T : ℝ), 0 < T → ∀ᵐ t ∂(volume.restrict (Icc 0 T)),
        1 ≤ ‖curveVelocity I (WithMetric.toWithMetric g_R ∘ f_ext k) t‖) →
      IsLipFutureCausalCurveOn τ σ 0 T_up := by
    intro f_ext f_base L_s σ hσ_lip hunif heq hL_le hfc hray hsp
    have hloc : IsLocalLipschitzCurveOn I σ (Icc 0 T_up) :=
      IsLocalLipschitzCurveOn.of_lipschitzOnWith_withMetric g_R (hσ_lip.mono Icc_subset_Ici_self)
    refine isLipFutureCausalCurveOn_of_forall_constWidened hTup_pos hloc fun m ↦ ?_
    have hhgm : IsLorentzianMetric n
        (constWidenedMetric g τ (1 / ((m : ℝ) + 1)) (by positivity)) :=
      isLorentzianMetric_widenedMetric hg τ _ contMDiff_const _
    have hunif_m : TendstoUniformlyOn (fun j ↦ WithMetric.toWithMetric g_R ∘ f_ext (ψ (j + m)))
        (WithMetric.toWithMetric g_R ∘ σ) atTop (Icc 0 T_up) := by
      rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
      obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hunif ε hε)
      exact eventually_atTop.mpr ⟨K₀, fun j hj t ht ↦ hK₀ (j + m) (by omega) t ht⟩
    refine isLipFutureCausalCurveOn_of_tendstoUniformlyOn_Icc hhgm _ g_R hTup_pos
      (fun j ↦ ?_) hloc one_pos (fun j ↦ hsp (ψ (j + m)) T_up hTup_pos) hunif_m
    have hle_m : 1 / (((ψ (j + m) + N_B : ℕ) : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity)
        (by exact_mod_cast Nat.succ_le_succ ((Nat.le_add_left m j).trans
          ((hψ_mono.id_le (j + m)).trans (Nat.le_add_right _ _))))
    have hc : IsLipFutureCausalCurveOn
        (constWidenedTimeOrientation g τ (1 / ((m : ℝ) + 1)) (by positivity))
        (f_ext (ψ (j + m))) 0 (L_s (ψ (j + m))) :=
      isLipFutureCausalCurveOn_widened_mono contMDiff_const _ contMDiff_const _
        ((hfc (ψ (j + m))).congr (heq (ψ (j + m)))) fun _ _ ↦ hle_m
    exact hc.trans (isLipFutureCausalCurveOn_widened_of_base _ contMDiff_const _
      (hray (ψ (j + m)) T_up (by dsimp [T_up]; linarith [hL_le (ψ (j + m))])))
  have hσ₁_fc : IsLipFutureCausalCurveOn τ σ₁ 0 T_up :=
    h_lim_fc hσ₁_lip hunif₁ hβ₁_eq hL₁_le hfc₁ hβ₁_ray hβ₁_espeed
  have hσ₂_fc : IsLipFutureCausalCurveOn τ σ₂ 0 T_up :=
    h_lim_fc hσ₂_lip hunif₂ hβ₂_eq hL₂_le hfc₂ hβ₂_ray hβ₂_espeed
  have heval_tend : ∀ {f_seq : ℕ → ℝ → X} {f : ℝ → X} {t : ℕ → ℝ} {t₀ : ℝ},
      LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ f) (Ici 0) →
      TendstoUniformlyOn (fun k ↦ WithMetric.toWithMetric g_R ∘ f_seq k)
        (WithMetric.toWithMetric g_R ∘ f) atTop (Icc 0 T_up) →
      (∀ k, t k ∈ Icc 0 T_up) → t₀ ∈ Icc 0 T_up → Tendsto t atTop (𝓝 t₀) →
      Tendsto (fun k ↦ f_seq k (t k)) atTop (𝓝 (f t₀)) := by
    intro f_seq f t t₀ hf_lip hunif ht_mem ht₀ ht_tend
    suffices Tendsto (fun k ↦ WithMetric.toWithMetric g_R (f_seq k (t k))) atTop
        (𝓝 (WithMetric.toWithMetric g_R (f t₀))) by
      simpa only [Function.comp_def, WithMetric.ofWithMetric_toWithMetric] using
        (WithMetric.continuous_ofWithMetric.tendsto _).comp this
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
      (Metric.tendstoUniformlyOn_iff.mp hunif (ε / 2) (half_pos hε))
    have hcont_t : Tendsto (fun k ↦ WithMetric.toWithMetric g_R (f (t k))) atTop
        (𝓝 (WithMetric.toWithMetric g_R (f t₀))) :=
      (hf_lip.continuousOn.mono Icc_subset_Ici_self).continuousWithinAt ht₀ |>.tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht_tend
          (Eventually.of_forall ht_mem))
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hcont_t (ε / 2) (half_pos hε)
    refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
    have h1 := hN₁ k (le_trans (le_max_left N₁ N₂) hk) (t k) (ht_mem k)
    have h2 := hN₂ k (le_trans (le_max_right N₁ N₂) hk)
    dsimp only [Function.comp_apply] at h1; rw [dist_comm] at h1
    exact (dist_triangle _ (WithMetric.toWithMetric g_R (f (t k))) _).trans_lt (by linarith)
  have hσ₁0_A : σ₁ 0 ∈ A := hA.isClosed.mem_of_tendsto
    (heval_tend hσ₁_lip hunif₁ (fun _ ↦ ⟨le_rfl, hTup_pos.le⟩) ⟨le_rfl, hTup_pos.le⟩
      tendsto_const_nhds)
    (Eventually.of_forall fun k ↦ hβ₁_e0 (ψ k) ▸ hβ₁0 (ψ k))
  have hσ₂L_A : σ₂ L₂_star ∈ A := hA.isClosed.mem_of_tendsto
    (heval_tend hσ₂_lip hunif₂
      (fun k ↦ ⟨(hL₂ (ψ k)).le, (hL₂_le (ψ k)).trans (by dsimp [T_up]; linarith)⟩)
      ⟨hL₂_mem.1, hL₂_mem.2.trans (by dsimp [T_up]; linarith)⟩ hL₂_tend)
    (Eventually.of_forall fun k ↦ hβ₂_eL (ψ k) ▸ hβ₂L (ψ k))
  have hz_tend₁ : Tendsto (fun k ↦ γ_k (ψ k) (t_k (ψ k))) atTop (𝓝 (σ₁ L₁_star)) := by
    refine (heval_tend hσ₁_lip hunif₁
      (fun k ↦ ⟨(hL₁ (ψ k)).le, (hL₁_le (ψ k)).trans (by dsimp [T_up]; linarith)⟩)
      ⟨hL₁_mem.1, hL₁_mem.2.trans (by dsimp [T_up]; linarith)⟩ hL₁_tend').congr fun k ↦ ?_
    rw [hβ₁_eL (ψ k), hβ₁L (ψ k)]
  have hz_tend₂ : Tendsto (fun k ↦ γ_k (ψ k) (t_k (ψ k))) atTop (𝓝 (σ₂ 0)) := by
    refine (heval_tend hσ₂_lip hunif₂ (fun _ ↦ ⟨le_rfl, hTup_pos.le⟩) ⟨le_rfl, hTup_pos.le⟩
      tendsto_const_nhds).congr fun k ↦ ?_
    rw [hβ₂_e0 (ψ k), hβ₂0 (ψ k)]
  have hz_eq : σ₁ L₁_star = σ₂ 0 := tendsto_nhds_unique hz_tend₁ hz_tend₂
  have hz_not_intM : σ₁ L₁_star ∈ B \ interior M :=
    (hB.diff isOpen_interior).isClosed.mem_of_tendsto hz_tend₁
      (Eventually.of_forall fun k ↦ ⟨hγk_B (ψ k) (htk_mem (ψ k)), hγk_not (ψ k)⟩)
  have hle1 : LipCausalLe τ (σ₁ 0) (σ₁ L₁_star) :=
    hL₁_mem.1.eq_or_lt.elim (fun h ↦ h ▸ .refl τ _) fun h ↦
      (lipCausalLe_iff τ _ _).mpr (Or.inr ⟨σ₁, 0, L₁_star,
        hσ₁_fc.mono le_rfl h (hL₁_mem.2.trans (by dsimp [T_up]; linarith)), rfl, rfl⟩)
  have hle2 : LipCausalLe τ (σ₁ L₁_star) (σ₂ L₂_star) := by
    rw [hz_eq]
    exact hL₂_mem.1.eq_or_lt.elim (fun h ↦ h ▸ .refl τ _) fun h ↦
      (lipCausalLe_iff τ _ _).mpr (Or.inr ⟨σ₂, 0, L₂_star,
        hσ₂_fc.mono le_rfl h (hL₂_mem.2.trans (by dsimp [T_up]; linarith)), rfl, rfl⟩)
  exact hz_not_intM.2 (hhull (mem_iUnion₂.mpr ⟨σ₁ 0, hσ₁0_A,
    mem_iUnion₂.mpr ⟨σ₂ L₂_star, hσ₂L_A, (mem_lipCausalSegment_iff _ _ _ _).mpr ⟨hle1, hle2⟩⟩⟩))

end CompactBounds

/-! ### 3. Causally Convex Exhaustion, Collar Gluing, and Global Hyperbolicity -/

section GlobalStability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

/-- Construct a `CompactExhaustion X` with `K 0 = ∅` and `J_g(K m, K m) ⊆ interior (K (m + 1))`. -/
private theorem exists_causallyConvex_compactExhaustion [T2Space X] [SecondCountableTopology X]
    [I.Boundaryless] {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ : TimeOrientation g}
    (hgh : IsLipGloballyHyperbolic n g τ) :
    ∃ K : CompactExhaustion X, K 0 = ∅ ∧
      ∀ m : ℕ, (⋃ x ∈ K m, ⋃ y ∈ K m, lipCausalSegment τ x y) ⊆ interior (K (m + 1)) := by
  have _ : LocallyCompactSpace X := Manifold.locallyCompact_of_finiteDimensional I
  have _ : SigmaCompactSpace X := inferInstance
  let step : {s : Set X // IsCompact s} → ℕ → {s : Set X // IsCompact s} := fun s m ↦
    let H : Set X := ⋃ x ∈ s.1, ⋃ y ∈ s.1, lipCausalSegment τ x y
    have hH : IsCompact H := isCompact_iUnion₂_lipCausalSegment hgh s.2 s.2
    ⟨(exists_compact_superset hH).choose ∪ compactCovering X m,
      (exists_compact_superset hH).choose_spec.1.union (isCompact_compactCovering X m)⟩
  let seq : ℕ → {s : Set X // IsCompact s} := fun m ↦
    Nat.rec ⟨∅, isCompact_empty⟩ (fun m s ↦ step s m) m
  have hs_sub_hull : ∀ s : Set X, s ⊆ ⋃ x ∈ s, ⋃ y ∈ s, lipCausalSegment τ x y := fun s x hx ↦
    mem_iUnion₂.mpr ⟨x, hx, mem_iUnion₂.mpr ⟨x, hx,
      (mem_lipCausalSegment_iff _ _ _ _).mpr ⟨.refl τ x, .refl τ x⟩⟩⟩
  have hhull_sub : ∀ m : ℕ, (⋃ x ∈ (seq m).1, ⋃ y ∈ (seq m).1, lipCausalSegment τ x y) ⊆
      interior (seq (m + 1)).1 := fun m ↦ by
    have hH : IsCompact (⋃ x ∈ (seq m).1, ⋃ y ∈ (seq m).1, lipCausalSegment τ x y) :=
      isCompact_iUnion₂_lipCausalSegment hgh (seq m).2 (seq m).2
    exact (exists_compact_superset hH).choose_spec.2.trans (interior_mono subset_union_left)
  let K : CompactExhaustion X :=
    { toFun := fun m ↦ (seq m).1
      isCompact' := fun m ↦ (seq m).2
      subset_interior_succ' := fun m ↦ (hs_sub_hull (seq m).1).trans (hhull_sub m)
      iUnion_eq' := univ_subset_iff.mp (iUnion_compactCovering X ▸
        iUnion_mono' fun m ↦ ⟨m + 1, subset_union_right⟩) }
  exact ⟨K, rfl, hhull_sub⟩

omit [FiniteDimensional ℝ E] in
/-- **Excursion trapping**: any `g̃_λ`-future-causal curve starting and ending in `K k` remains
inside `interior (K (k + 1))`. -/
private theorem mapsTo_interior_succ_of_widened
    [T2Space X]
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ : TimeOrientation g}
    (K : CompactExhaustion X)
    {δ : ℕ → ℝ} (hδ_pos : ∀ m, 0 < δ m) (hδ_anti : Antitone δ)
    (hbar : ∀ m : ℕ, ∀ (γ : ℝ → X) (a b : ℝ),
      IsLipFutureCausalCurveOn
        (constWidenedTimeOrientation g τ (δ (m + 1)) (hδ_pos (m + 1))) γ a b →
      MapsTo γ (Icc a b) (K (m + 2)) → γ a ∈ K m → γ b ∈ K m →
      ∀ t ∈ Icc a b, γ t ∈ interior (K (m + 1)))
    {lam : X → ℝ} (hlam_sm : ContMDiff I 𝓘(ℝ, ℝ) ∞ lam) (hlam_pos : ∀ x, 0 < lam x)
    (hlam_lt : ∀ x, lam x < δ (K.find x))
    {k : ℕ} {γ : ℝ → X} {a b : ℝ}
    (hγ : IsLipFutureCausalCurveOn (widenedTimeOrientation g τ lam hlam_sm hlam_pos) γ a b)
    (ha : γ a ∈ K k) (hb : γ b ∈ K k) :
    MapsTo γ (Icc a b) (interior (K (k + 1))) := by
  intro t₀ ht₀
  by_contra hnot₀
  have hcomp_img : IsCompact (γ '' Icc a b) := isCompact_Icc.image_of_continuousOn hγ.continuousOn
  obtain ⟨R, hR_sub⟩ := K.exists_superset_of_isCompact hcomp_img
  -- Choose the largest `m` (`k ≤ m ≤ R`) such that `γ([a, b])` leaves `interior (K (m + 1))`:
  let _ := Classical.decPred fun m : ℕ ↦ ¬ ∀ t ∈ Icc a b, γ t ∈ interior (K (m + 1))
  let bad : Finset ℕ := (Finset.range (R + 1)).filter fun m ↦
    ¬ ∀ t ∈ Icc a b, γ t ∈ interior (K (m + 1))
  have hk_le_R : k ≤ R := by
    by_contra hgt
    have ht₀_in : γ t₀ ∈ K R := hR_sub (mem_image_of_mem γ ht₀)
    exact hnot₀ (K.subset_interior (by omega : R < k + 1) ht₀_in)
  have hk_bad : k ∈ bad := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le_R), fun hall ↦ hnot₀ (hall t₀ ht₀)⟩
  set m : ℕ := bad.max' ⟨k, hk_bad⟩
  have hm_bad : m ∈ bad := Finset.max'_mem bad ⟨k, hk_bad⟩
  have hkm : k ≤ m := Finset.le_max' bad k hk_bad
  have hm_le_R : m ≤ R := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hm_bad).1)
  obtain ⟨t_star, ht_star, hnot_star⟩ : ∃ t ∈ Icc a b, γ t ∉ interior (K (m + 1)) := by
    have hn := (Finset.mem_filter.mp hm_bad).2
    push Not at hn; exact hn
  have hin_m2 : MapsTo γ (Icc a b) (K (m + 2)) := by
    rcases eq_or_lt_of_le hm_le_R with hm_eq | hlt_R
    · intro t ht
      rw [hm_eq]
      exact K.subset (by omega : R ≤ R + 2) (hR_sub (mem_image_of_mem γ ht))
    · have hnot_succ : m + 1 ∉ bad := fun hmem ↦
        (Nat.lt_succ_self m).not_ge (Finset.le_max' bad (m + 1) hmem)
      have hall_m2 : ∀ t ∈ Icc a b, γ t ∈ interior (K (m + 2)) := by
        by_contra hbad2
        exact hnot_succ (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hlt_R), hbad2⟩)
      exact fun t ht ↦ interior_subset (hall_m2 t ht)
  -- Extract the excursion subinterval `[t_exit, t_enter] ⊆ [a, b]` across `K (m + 2) \ K m`:
  let S_pre : Set ℝ := Icc a t_star ∩ γ ⁻¹' K m
  let S_post : Set ℝ := Icc t_star b ∩ γ ⁻¹' K m
  have ha_pre : a ∈ S_pre := ⟨⟨le_rfl, ht_star.1⟩, K.subset hkm ha⟩
  have hb_post : b ∈ S_post := ⟨⟨ht_star.2, le_rfl⟩, K.subset hkm hb⟩
  have hbdd_pre : BddAbove S_pre := ⟨t_star, fun _ hs ↦ hs.1.2⟩
  have hbdd_post : BddBelow S_post := ⟨t_star, fun _ hs ↦ hs.1.1⟩
  set t_exit : ℝ := sSup S_pre
  set t_enter : ℝ := sInf S_post
  have hexit_mem : t_exit ∈ S_pre :=
    ((hγ.continuousOn.mono (Icc_subset_Icc_right ht_star.2)).preimage_isClosed_of_isClosed
      isClosed_Icc (K.isClosed m)).csSup_mem ⟨a, ha_pre⟩ hbdd_pre
  have henter_mem : t_enter ∈ S_post :=
    ((hγ.continuousOn.mono (Icc_subset_Icc_left ht_star.1)).preimage_isClosed_of_isClosed
      isClosed_Icc (K.isClosed m)).csInf_mem ⟨b, hb_post⟩ hbdd_post
  have ht_star_not_Km : γ t_star ∉ K m := fun hm' ↦ hnot_star (K.subset_interior_succ m hm')
  have hexit_lt : t_exit < t_star :=
    lt_of_le_of_ne hexit_mem.1.2 fun h ↦ ht_star_not_Km (h ▸ hexit_mem.2)
  have hlt_enter : t_star < t_enter :=
    lt_of_le_of_ne henter_mem.1.1 fun h ↦ ht_star_not_Km (h.symm ▸ henter_mem.2)
  have hle_lam : ∀ t ∈ Ioo t_exit t_enter, lam (γ t) ≤ δ (m + 1) := fun t ht ↦ by
    have hnot_Km : γ t ∉ K m := fun hmem ↦ by
      rcases le_or_gt t t_star with hle | hgt
      · exact (le_csSup hbdd_pre ⟨⟨hexit_mem.1.1.trans ht.1.le, hle⟩, hmem⟩).not_gt ht.1
      · exact (csInf_le hbdd_post ⟨⟨hgt.le, ht.2.le.trans henter_mem.1.2⟩, hmem⟩).not_gt ht.2
    have hfind_gt : m + 1 ≤ K.find (γ t) :=
      Nat.succ_le_of_lt (lt_of_not_ge (mt K.mem_iff_find_le.mpr hnot_Km))
    exact (hlam_lt (γ t)).le.trans (hδ_anti hfind_gt)
  exact hnot_star <| hbar m γ t_exit t_enter
    (isLipFutureCausalCurveOn_widened_mono hlam_sm hlam_pos contMDiff_const _
      (hγ.mono hexit_mem.1.1 (hexit_lt.trans hlt_enter) henter_mem.1.2) hle_lam)
    (hin_m2.mono_left (Icc_subset_Icc hexit_mem.1.1 henter_mem.1.2))
    hexit_mem.2 henter_mem.2 t_star ⟨hexit_lt.le, hlt_enter.le⟩

/-- **Stagewise `g_R`-length bound** on every stage `K m` for `g̃_λ`. -/
private theorem stage_length_bound_of_widened [T2Space X] [PreconnectedSpace X]
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ : TimeOrientation g}
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    (K : CompactExhaustion X)
    {δ L_st : ℕ → ℝ} (hδ_pos : ∀ m, 0 < δ m) (hδ_anti : Antitone δ)
    (hLst_pos : ∀ m, 0 < L_st m)
    (hlen_st : ∀ m : ℕ, ∀ (γ : ℝ → X) (L : ℝ), 0 < L →
      IsLipFutureCausalCurveOn (constWidenedTimeOrientation g τ (δ m) (hδ_pos m)) γ 0 L →
      MapsTo γ (Icc 0 L) (K (m + 2)) →
      (let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R);
        LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ γ) (Icc 0 L)) →
      (∀ᵐ t ∂(volume.restrict (Icc 0 L)),
        1 ≤ ‖curveVelocity I (WithMetric.toWithMetric g_R ∘ γ) t‖) →
      L ≤ L_st m)
    (hbar : ∀ m : ℕ, ∀ (γ : ℝ → X) (a b : ℝ),
      IsLipFutureCausalCurveOn
        (constWidenedTimeOrientation g τ (δ (m + 1)) (hδ_pos (m + 1))) γ a b →
      MapsTo γ (Icc a b) (K (m + 2)) → γ a ∈ K m → γ b ∈ K m →
      ∀ t ∈ Icc a b, γ t ∈ interior (K (m + 1)))
    {lam : X → ℝ} (hlam_sm : ContMDiff I 𝓘(ℝ, ℝ) ∞ lam) (hlam_pos : ∀ x, 0 < lam x)
    (hlam_lt : ∀ x, lam x < δ (K.find x)) :
    ∀ m : ℕ, ∃ B_len > 0, ∀ (γ : ℝ → X) (L : ℝ), 0 < L →
      IsLipFutureCausalCurveOn (widenedTimeOrientation g τ lam hlam_sm hlam_pos) γ 0 L →
      MapsTo γ (Icc 0 L) (K m) →
      (let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R);
        LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ γ) (Icc 0 L)) →
      (∀ᵐ t ∂(volume.restrict (Icc 0 L)),
        1 ≤ ‖curveVelocity I (WithMetric.toWithMetric g_R ∘ γ) t‖) →
      L ≤ B_len := by
  let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R)
  have hbase : ∀ m ≤ 2, ∀ (γ : ℝ → X) (L : ℝ), 0 < L →
      IsLipFutureCausalCurveOn (widenedTimeOrientation g τ lam hlam_sm hlam_pos) γ 0 L →
      MapsTo γ (Icc 0 L) (K m) →
      LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ γ) (Icc 0 L) →
      (∀ᵐ t ∂(volume.restrict (Icc 0 L)),
        1 ≤ ‖curveVelocity I (WithMetric.toWithMetric g_R ∘ γ) t‖) →
      L ≤ L_st 0 := fun m hm γ L hL hfc hmaps hlip hsp ↦
    hlen_st 0 γ L hL
      (isLipFutureCausalCurveOn_widened_mono hlam_sm hlam_pos contMDiff_const _ hfc
        fun t _ ↦ (hlam_lt (γ t)).le.trans (hδ_anti (Nat.zero_le _)))
      (fun t ht ↦ K.subset hm (hmaps ht)) hlip hsp
  intro m
  induction m with
  | zero => exact ⟨L_st 0, hLst_pos 0, hbase 0 (by omega)⟩
  | succ m ih =>
    rcases m with _ | r
    · exact ⟨L_st 0, hLst_pos 0, hbase 1 (by omega)⟩
    · obtain ⟨B_prev, hB_pos, hB_ih⟩ := ih
      refine ⟨2 * L_st (r + 1) + B_prev, by linarith [hLst_pos (r + 1)],
        fun γ L hL hfc hmaps hlip hsp ↦ ?_⟩
      let S_hit : Set ℝ := Icc 0 L ∩ γ ⁻¹' K r
      by_cases hhit : S_hit.Nonempty
      · have hS_closed : IsClosed S_hit :=
          hfc.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc (K.isClosed r)
        have hbdd_lo : BddBelow S_hit := ⟨0, fun _ hs ↦ hs.1.1⟩
        have hbdd_hi : BddAbove S_hit := ⟨L, fun _ hs ↦ hs.1.2⟩
        set t₁ : ℝ := sInf S_hit
        set t₂ : ℝ := sSup S_hit
        have ht₁_mem : t₁ ∈ S_hit := hS_closed.csInf_mem hhit hbdd_lo
        have ht₂_mem : t₂ ∈ S_hit := hS_closed.csSup_mem hhit hbdd_hi
        have ht₁_le_t₂ : t₁ ≤ t₂ := (csInf_le hbdd_lo hhit.some_mem).trans
          (le_csSup hbdd_hi hhit.some_mem)
        have h_outside : ∀ {a b : ℝ}, 0 ≤ a → a < b → b ≤ L →
            (∀ t ∈ Ioo a b, γ t ∉ K r) → b - a ≤ L_st (r + 1) :=
          fun {a b} ha hab hb hout ↦ by
            have hfc_sh : IsLipFutureCausalCurveOn
                (constWidenedTimeOrientation g τ (δ (r + 1)) (hδ_pos (r + 1)))
                (fun s ↦ γ (s + a)) 0 (b - a) := by
              have h1 : IsLipFutureCausalCurveOn
                  (widenedTimeOrientation g τ lam hlam_sm hlam_pos)
                  (fun s ↦ γ (s + a)) 0 (b - a) := by
                simpa only [sub_self] using (hfc.mono ha hab hb).comp_add_const (c := a)
              refine isLipFutureCausalCurveOn_widened_mono hlam_sm hlam_pos contMDiff_const _ h1
                fun s hs ↦ ?_
              have hnot : γ (s + a) ∉ K r := hout (s + a) ⟨by linarith [hs.1], by linarith [hs.2]⟩
              exact (hlam_lt _).le.trans
                (hδ_anti (Nat.succ_le_of_lt (lt_of_not_ge (mt K.mem_iff_find_le.mpr hnot))))
            have hlip_sh : LipschitzOnWith 1
                (WithMetric.toWithMetric g_R ∘ fun s ↦ γ (s + a)) (Icc 0 (b - a)) :=
              fun s₁ hs₁ s₂ hs₂ ↦ by
                have hs₁' : s₁ + a ∈ Icc 0 L := ⟨by linarith [hs₁.1], by linarith [hs₁.2]⟩
                have hs₂' : s₂ + a ∈ Icc 0 L := ⟨by linarith [hs₂.1], by linarith [hs₂.2]⟩
                have h' := hlip hs₁' hs₂'
                simpa only [Function.comp_apply, edist_dist, Real.dist_eq,
                  add_sub_add_right_eq_sub] using h'
            have hsp_sh : ∀ᵐ s ∂(volume.restrict (Icc 0 (b - a))),
                1 ≤ ‖curveVelocity I (WithMetric.toWithMetric g_R ∘ fun s ↦ γ (s + a)) s‖ := by
              have hs_ab := ae_mono (Measure.restrict_mono (Icc_subset_Icc ha hb) le_rfl) hsp
              have hsub := ae_one_le_norm_curveVelocity_sub g_R (c := -a) hs_ab
              rw [add_neg_cancel, ← sub_eq_add_neg] at hsub
              exact ae_one_le_norm_curveVelocity_congr_set g_R
                (fun s _ ↦ by simp only [Function.comp_apply, sub_neg_eq_add]) hsub
            exact hlen_st (r + 1) _ (b - a) (sub_pos.mpr hab) hfc_sh
              (fun s hs ↦ K.subset (by omega : r + 2 ≤ r + 3)
                (hmaps ⟨by linarith [hs.1], by linarith [hs.2]⟩)) hlip_sh hsp_sh
        have h1 : t₁ ≤ L_st (r + 1) := ht₁_mem.1.1.eq_or_lt.elim
          (fun h ↦ by linarith [hLst_pos (r + 1)]) fun hpos ↦ by
            have hb := h_outside le_rfl hpos ht₁_mem.1.2 fun t ht hmem ↦
              (csInf_le hbdd_lo ⟨⟨ht.1.le, ht.2.le.trans ht₁_mem.1.2⟩, hmem⟩).not_gt ht.2
            linarith
        have h3 : L - t₂ ≤ L_st (r + 1) := ht₂_mem.1.2.eq_or_lt.elim
          (fun h ↦ by linarith [hLst_pos (r + 1)]) fun hlt ↦
            h_outside ht₂_mem.1.1 hlt le_rfl fun t ht hmem ↦
              (le_csSup hbdd_hi ⟨⟨ht₂_mem.1.1.trans ht.1.le, ht.2.le⟩, hmem⟩).not_gt ht.1
        have h2 : t₂ - t₁ ≤ B_prev := ht₁_le_t₂.eq_or_lt.elim
          (fun h ↦ by linarith [hB_pos]) fun hlt ↦ by
            have htrap := mapsTo_interior_succ_of_widened K hδ_pos hδ_anti hbar
              hlam_sm hlam_pos hlam_lt (hfc.mono ht₁_mem.1.1 hlt ht₂_mem.1.2)
              ht₁_mem.2 ht₂_mem.2
            have hfc_mid : IsLipFutureCausalCurveOn
                (widenedTimeOrientation g τ lam hlam_sm hlam_pos)
                (fun s ↦ γ (s + t₁)) 0 (t₂ - t₁) := by
              simpa only [sub_self] using (hfc.mono ht₁_mem.1.1 hlt ht₂_mem.1.2).comp_add_const
                (c := t₁)
            have hlip_mid : LipschitzOnWith 1
                (WithMetric.toWithMetric g_R ∘ fun s ↦ γ (s + t₁)) (Icc 0 (t₂ - t₁)) :=
              fun s₁ hs₁ s₂ hs₂ ↦ by
                have hs₁' : s₁ + t₁ ∈ Icc 0 L :=
                  ⟨by linarith [hs₁.1, ht₁_mem.1.1], by linarith [hs₁.2, ht₂_mem.1.2]⟩
                have hs₂' : s₂ + t₁ ∈ Icc 0 L :=
                  ⟨by linarith [hs₂.1, ht₁_mem.1.1], by linarith [hs₂.2, ht₂_mem.1.2]⟩
                have h' := hlip hs₁' hs₂'
                simpa only [Function.comp_apply, edist_dist, Real.dist_eq,
                  add_sub_add_right_eq_sub] using h'
            have hsp_mid : ∀ᵐ s ∂(volume.restrict (Icc 0 (t₂ - t₁))),
                1 ≤ ‖curveVelocity I (WithMetric.toWithMetric g_R ∘ fun s ↦ γ (s + t₁)) s‖ := by
              have hs_12 := ae_mono
                (Measure.restrict_mono (Icc_subset_Icc ht₁_mem.1.1 ht₂_mem.1.2) le_rfl) hsp
              have hsub := ae_one_le_norm_curveVelocity_sub g_R (c := -t₁) hs_12
              rw [add_neg_cancel, ← sub_eq_add_neg] at hsub
              exact ae_one_le_norm_curveVelocity_congr_set g_R
                (fun s _ ↦ by simp only [Function.comp_apply, sub_neg_eq_add]) hsub
            exact hB_ih _ (t₂ - t₁) (sub_pos.mpr hlt) hfc_mid
              (fun s hs ↦ interior_subset
                (htrap ⟨by linarith [hs.1], by linarith [hs.2]⟩)) hlip_mid hsp_mid
        linarith
      · have hmiss : ∀ t ∈ Ioo 0 L, γ t ∉ K r := fun t ht hmem ↦
          hhit ⟨t, Ioo_subset_Icc_self ht, hmem⟩
        have hb : L ≤ L_st (r + 1) := hlen_st (r + 1) γ L hL
          (isLipFutureCausalCurveOn_widened_mono hlam_sm hlam_pos contMDiff_const _ hfc
            fun t ht ↦ (hlam_lt _).le.trans
              (hδ_anti (Nat.succ_le_of_lt (lt_of_not_ge (mt K.mem_iff_find_le.mpr (hmiss t ht))))))
          (fun t ht ↦ K.subset (by omega : r + 2 ≤ r + 3) (hmaps ht)) hlip hsp
        linarith [hLst_pos (r + 1), hB_pos]

/-- **Existence of a globally hyperbolic widened metric (`g ≺ g̃_λ`).** -/
theorem exists_widenedMetric_isLipGloballyHyperbolic
    [T2Space X] [SecondCountableTopology X] [PreconnectedSpace X] [I.Boundaryless]
    {n : ℕ} {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ : TimeOrientation g}
    (hgh : IsLipGloballyHyperbolic n g τ) :
    ∃ (lam : X → ℝ) (hlam_sm : ContMDiff I 𝓘(ℝ, ℝ) ∞ lam) (hlam_pos : ∀ x, 0 < lam x),
      IsLipGloballyHyperbolic n (widenedMetric g τ lam hlam_sm hlam_pos)
        (widenedTimeOrientation g τ lam hlam_sm hlam_pos) ∧
      ∀ (x : X) (v : TangentSpace I x), IsFutureCausalVector τ x v →
        IsFutureTimelikeVector (widenedTimeOrientation g τ lam hlam_sm hlam_pos) x v := by
  have _ : LocallyCompactSpace X := Manifold.locallyCompact_of_finiteDimensional I
  have _ : SigmaCompactSpace X := inferInstance
  obtain ⟨hg, -, -⟩ := (isLipGloballyHyperbolic_iff n g τ).mp hgh
  obtain ⟨g_R, hprop_and_comp⟩ := exists_complete_contMDiffRiemannianMetric (I := I) (M := X)
  let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R)
  have hprop : ProperSpace (WithMetric g_R) := hprop_and_comp.1
  have hcomp : CompleteSpace (WithMetric g_R) := hprop_and_comp.2
  obtain ⟨K, -, hhull⟩ := exists_causallyConvex_compactExhaustion hgh
  choose ε_len hε_len L_st hLst_pos hlen_raw using fun m : ℕ ↦
    exists_constWidened_length_bound_on_compact hgh g_R hprop hcomp (K.isCompact (m + 2))
  choose ε_bar hε_bar hbar_raw using fun m : ℕ ↦
    exists_constWidened_shell_barrier hgh g_R hprop hcomp (K.isCompact m) (K.isCompact (m + 2))
      (hhull m)
  let raw : ℕ → ℝ := fun m ↦ min (ε_len m) (ε_bar m)
  have hraw_pos : ∀ m, 0 < raw m := fun m ↦ lt_min (hε_len m) (hε_bar m)
  let δ : ℕ → ℝ := fun m ↦ Nat.rec (raw 0) (fun k prev ↦ min prev (min (raw k) (raw (k + 1)))) m
  have hδ_pos : ∀ m, 0 < δ m := fun m ↦ by
    induction m with
    | zero => exact hraw_pos 0
    | succ k ih => exact lt_min ih (lt_min (hraw_pos k) (hraw_pos (k + 1)))
  have hδ_anti : Antitone δ := antitone_nat_of_succ_le fun k ↦ min_le_left _ _
  have hδ_le_len : ∀ m, δ m ≤ ε_len m := fun m ↦ by
    cases m with
    | zero => exact min_le_left _ _
    | succ k => exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_le_bar : ∀ m, δ (m + 1) ≤ ε_bar m := fun m ↦
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨lam_map, hlam_mem⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const I
    (n := (⊤ : ℕ∞)) (t := fun x ↦ Ioo (0 : ℝ) (δ (K.find x)))
    (fun _ ↦ convex_Ioo _ _)
    (fun x₀ ↦ by
      obtain ⟨N, hN⟩ := K.exists_mem_nhds x₀
      refine ⟨δ N / 2, ?_⟩
      filter_upwards [hN] with y hy
      exact ⟨half_pos (hδ_pos N),
        (half_lt_self (hδ_pos N)).trans_le (hδ_anti (K.mem_iff_find_le.mp hy))⟩)
  let lam : X → ℝ := lam_map
  have hlam_sm : ContMDiff I 𝓘(ℝ, ℝ) ∞ lam := lam_map.contMDiff
  have hlam_pos : ∀ x, 0 < lam x := fun x ↦ (hlam_mem x).1
  have hlam_lt : ∀ x, lam x < δ (K.find x) := fun x ↦ (hlam_mem x).2
  set g_w := widenedMetric g τ lam hlam_sm hlam_pos
  set τ_w := widenedTimeOrientation g τ lam hlam_sm hlam_pos
  have hg_w : IsLorentzianMetric n g_w := isLorentzianMetric_widenedMetric hg τ lam hlam_sm hlam_pos
  have hlen_st : ∀ m : ℕ, ∀ (γ : ℝ → X) (L : ℝ), 0 < L →
      IsLipFutureCausalCurveOn (constWidenedTimeOrientation g τ (δ m) (hδ_pos m)) γ 0 L →
      MapsTo γ (Icc 0 L) (K (m + 2)) →
      LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ γ) (Icc 0 L) →
      (∀ᵐ t ∂(volume.restrict (Icc 0 L)),
        1 ≤ ‖curveVelocity I (WithMetric.toWithMetric g_R ∘ γ) t‖) →
      L ≤ L_st m := fun m γ L hL hfc hmaps hlip hsp ↦
    hlen_raw m γ L hL
      (isLipFutureCausalCurveOn_widened_mono contMDiff_const _ contMDiff_const _ hfc
        fun _ _ ↦ hδ_le_len m) hmaps hlip hsp
  have hbar : ∀ m : ℕ, ∀ (γ : ℝ → X) (a b : ℝ),
      IsLipFutureCausalCurveOn
        (constWidenedTimeOrientation g τ (δ (m + 1)) (hδ_pos (m + 1))) γ a b →
      MapsTo γ (Icc a b) (K (m + 2)) → γ a ∈ K m → γ b ∈ K m →
      ∀ t ∈ Icc a b, γ t ∈ interior (K (m + 1)) := fun m γ a b hfc hmaps ha hb ↦
    hbar_raw m γ a b
      (isLipFutureCausalCurveOn_widened_mono contMDiff_const _ contMDiff_const _ hfc
        fun _ _ ↦ hδ_le_bar m) hmaps ha hb
  have hstage := stage_length_bound_of_widened g_R K hδ_pos hδ_anti hLst_pos hlen_st hbar
    hlam_sm hlam_pos hlam_lt
  choose B_len hB_len_pos hB_len using hstage
  refine ⟨lam, hlam_sm, hlam_pos, (isLipGloballyHyperbolic_iff n g_w τ_w).mpr
    ⟨hg_w, ?_, fun p q ↦ ?_⟩,
    fun x v hv ↦ isFutureTimelikeVector_widenedTimeOrientation_of_isFutureCausalVector
      lam hlam_sm hlam_pos hv⟩
  · -- `IsLipCausalSpacetime τ_w`: repeating any closed `τ_w`-causal loop exceeds `B_len m`:
    rw [isLipCausalSpacetime_iff_no_closed_lipFutureCausalCurve]
    intro γ₀ a b hγ₀ hclosed
    obtain ⟨β₀, L₀, -, hL₀, -, -, -, -, hβ₀_0, hβ₀_L, hβ₀_fc, hβ₀_lip, hβ₀_len⟩ :=
      exists_unitSpeed_reparam_isLipFutureCausalCurveOn τ_w g_R hγ₀
    have hloop : β₀ 0 = β₀ L₀ := hβ₀_0.trans (hclosed.trans hβ₀_L.symm)
    obtain ⟨m, hm_sub⟩ := K.exists_superset_of_isCompact
      (isCompact_Icc.image_of_continuousOn hβ₀_fc.continuousOn)
    have hβ₀_Km : MapsTo β₀ (Icc 0 L₀) (K m) := fun s hs ↦ hm_sub (mem_image_of_mem β₀ hs)
    have hβ₀_sp : ∀ᵐ s ∂(volume.restrict (Icc 0 L₀)),
        1 ≤ ‖curveVelocity I (WithMetric.toWithMetric g_R ∘ β₀) s‖ :=
      ae_one_le_norm_curveVelocity_of_unitSpeed g_R hβ₀_lip (hβ₀_len 0 L₀ le_rfl hL₀.le le_rfl)
    have hiter : ∀ N : ℕ, ∃ β_N : ℝ → X,
        β_N (((N + 1 : ℕ) : ℝ) * L₀) = β₀ 0 ∧
        IsLipFutureCausalCurveOn τ_w β_N 0 (((N + 1 : ℕ) : ℝ) * L₀) ∧
        MapsTo β_N (Icc 0 (((N + 1 : ℕ) : ℝ) * L₀)) (K m) ∧
        LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ β_N)
          (Icc 0 (((N + 1 : ℕ) : ℝ) * L₀)) ∧
        (∀ᵐ s ∂(volume.restrict (Icc 0 (((N + 1 : ℕ) : ℝ) * L₀))),
          1 ≤ ‖curveVelocity I (WithMetric.toWithMetric g_R ∘ β_N) s‖) := fun N ↦ by
      induction N with
      | zero =>
        simpa only [Nat.zero_add, Nat.cast_one, one_mul] using
          ⟨β₀, hloop.symm, hβ₀_fc, hβ₀_Km, hβ₀_lip, hβ₀_sp⟩
      | succ N ih =>
        obtain ⟨β_N, hend_N, hfc_N, hKm_N, hlip_N, hsp_N⟩ := ih
        set T₁ : ℝ := ((N + 1 : ℕ) : ℝ) * L₀
        set T₂ : ℝ := ((N + 1 + 1 : ℕ) : ℝ) * L₀
        have hT₁_pos : 0 < T₁ := mul_pos (by positivity) hL₀
        have hT₁₂_eq : T₂ = T₁ + L₀ := by dsimp [T₁, T₂]; push_cast; ring
        have hT₁_lt : T₁ < T₂ := by linarith
        let β_next : ℝ → X := fun s ↦ if s ≤ T₁ then β_N s else β₀ (s - T₁)
        have heq1 : EqOn β_next β_N (Icc 0 T₁) := fun s hs ↦ by
          simp only [β_next, hs.2, ↓reduceIte]
        have heq2 : EqOn β_next (fun s ↦ β₀ (s - T₁)) (Icc T₁ T₂) := fun s hs ↦
          hs.1.eq_or_lt.elim
            (fun h ↦ by simp only [β_next, ← h, le_rfl, ↓reduceIte, sub_self, hend_N])
            (fun h ↦ by simp only [β_next, h.not_ge, ↓reduceIte])
        have hfc2 : IsLipFutureCausalCurveOn τ_w β_next T₁ T₂ := by
          have hs : IsLipFutureCausalCurveOn τ_w (fun s ↦ β₀ (s - T₁)) T₁ T₂ := by
            simpa only [← sub_eq_add_neg, sub_neg_eq_add, zero_add, add_comm L₀ T₁,
              hT₁₂_eq.symm] using hβ₀_fc.comp_add_const (c := -T₁)
          exact hs.congr heq2
        have hlip2 : LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ β_next) (Icc T₁ T₂) :=
          fun s₁ hs₁ s₂ hs₂ ↦ by
            have hb := hβ₀_lip ⟨sub_nonneg.mpr hs₁.1, by linarith [hs₁.2, hT₁₂_eq]⟩
              ⟨sub_nonneg.mpr hs₂.1, by linarith [hs₂.2, hT₁₂_eq]⟩
            simpa only [Function.comp_apply, heq2 hs₁, heq2 hs₂, edist_dist, Real.dist_eq,
              sub_sub_sub_cancel_right] using hb
        have hsp2 : ∀ᵐ s ∂(volume.restrict (Icc T₁ T₂)),
            1 ≤ ‖curveVelocity I (WithMetric.toWithMetric g_R ∘ β_next) s‖ := by
          refine ae_one_le_norm_curveVelocity_congr_set g_R
            (fun _ hs ↦ congrArg (WithMetric.toWithMetric g_R) (heq2 hs)) ?_
          simpa only [zero_add, add_comm L₀ T₁, hT₁₂_eq.symm] using
            ae_one_le_norm_curveVelocity_sub g_R (c := T₁) hβ₀_sp
        refine ⟨β_next, ?_, (hfc_N.congr heq1).trans hfc2, ?_, ?_, ?_⟩
        · rw [heq2 ⟨hT₁_lt.le, le_rfl⟩]
          dsimp only
          rw [hT₁₂_eq, add_sub_cancel_left, ← hloop]
        · intro s hs
          rcases le_or_gt s T₁ with hle | hgt
          · rw [heq1 ⟨hs.1, hle⟩]; exact hKm_N ⟨hs.1, hle⟩
          · rw [heq2 ⟨hgt.le, hs.2⟩]
            exact hβ₀_Km ⟨sub_nonneg.mpr hgt.le, by linarith [hs.2, hT₁₂_eq]⟩
        · rw [← Icc_union_Icc_eq_Icc hT₁_pos.le hT₁_lt.le]
          exact lipschitzOnWith_one_union_set (right_mem_Icc.mpr hT₁_pos.le)
            (left_mem_Icc.mpr hT₁_lt.le) (fun _ h ↦ h.2) (fun _ h ↦ h.1)
            (fun s₁ hs₁ s₂ hs₂ ↦ by
              simpa only [Function.comp_apply, heq1 hs₁, heq1 hs₂] using hlip_N hs₁ hs₂)
            hlip2
        · rw [← Icc_union_Icc_eq_Icc hT₁_pos.le hT₁_lt.le, ae_restrict_union_iff]
          exact ⟨ae_one_le_norm_curveVelocity_congr_set g_R
            (fun _ hs ↦ congrArg (WithMetric.toWithMetric g_R) (heq1 hs)) hsp_N, hsp2⟩
    obtain ⟨N, hN⟩ := exists_nat_gt (B_len m / L₀)
    obtain ⟨β_N, -, hfc_N, hKm_N, hlip_N, hsp_N⟩ := hiter N
    have hle := hB_len m β_N (((N + 1 : ℕ) : ℝ) * L₀) (mul_pos (by positivity) hL₀)
      hfc_N hKm_N hlip_N hsp_N
    have hgt : B_len m < ((N + 1 : ℕ) : ℝ) * L₀ := by
      have h1 : B_len m / L₀ < ((N + 1 : ℕ) : ℝ) :=
        hN.trans_le (by exact_mod_cast Nat.le_succ N)
      exact (div_lt_iff₀ hL₀).mp h1
    linarith
  · -- Compactness of `lipCausalSegment τ_w p q`:
    suffices hseq : IsSeqCompact (WithMetric.toWithMetric g_R '' lipCausalSegment τ_w p q) by
      simpa only [image_image, WithMetric.ofWithMetric_toWithMetric, image_id'] using
        hseq.isCompact.image (WithMetric.continuous_ofWithMetric (g := g_R))
    intro u hu
    let z : ℕ → X := fun r ↦ WithMetric.ofWithMetric (u r)
    have hz : ∀ r, z r ∈ lipCausalSegment τ_w p q := fun r ↦ by
      obtain ⟨y, hy, hyu⟩ := hu r
      change WithMetric.ofWithMetric (u r) ∈ lipCausalSegment τ_w p q; rwa [← hyu]
    have hpq : LipCausalLe τ_w p q :=
      let hz0 := (mem_lipCausalSegment_iff _ _ _ _).mp (hz 0); hz0.1.trans hz0.2
    by_cases hfp : ∃ᶠ r in atTop, z r = p
    · obtain ⟨N_sub, hN_mono, hN_eq⟩ : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ r, z (φ r) = p := by
        choose next_r hgt hP using fun n : ℕ ↦ Filter.frequently_atTop.mp hfp (n + 1)
        let φ : ℕ → ℕ := Nat.rec (next_r 0) (fun _ prev ↦ next_r prev)
        exact ⟨φ, strictMono_nat_of_lt_succ fun r ↦ hgt (φ r),
          fun r ↦ Nat.casesOn r (hP 0) fun r' ↦ hP (φ r')⟩
      refine ⟨WithMetric.toWithMetric g_R p,
        mem_image_of_mem _ ((mem_lipCausalSegment_iff _ _ _ _).mpr ⟨.refl τ_w p, hpq⟩),
        N_sub, hN_mono, tendsto_const_nhds.congr fun r ↦
          WithMetric.ofWithMetric_injective (g := g_R) (hN_eq r).symm⟩
    by_cases hfq : ∃ᶠ r in atTop, z r = q
    · obtain ⟨N_sub, hN_mono, hN_eq⟩ : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ r, z (φ r) = q := by
        choose next_r hgt hP using fun n : ℕ ↦ Filter.frequently_atTop.mp hfq (n + 1)
        let φ : ℕ → ℕ := Nat.rec (next_r 0) (fun _ prev ↦ next_r prev)
        exact ⟨φ, strictMono_nat_of_lt_succ fun r ↦ hgt (φ r),
          fun r ↦ Nat.casesOn r (hP 0) fun r' ↦ hP (φ r')⟩
      refine ⟨WithMetric.toWithMetric g_R q,
        mem_image_of_mem _ ((mem_lipCausalSegment_iff _ _ _ _).mpr ⟨hpq, .refl τ_w q⟩),
        N_sub, hN_mono, tendsto_const_nhds.congr fun r ↦
          WithMetric.ofWithMetric_injective (g := g_R) (hN_eq r).symm⟩
    rw [Filter.not_frequently] at hfp hfq
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hfp.and hfq)
    let z' : ℕ → X := fun r ↦ z (r + N₀)
    let k_pq : ℕ := max (K.find p) (K.find q)
    have hp_K : p ∈ K k_pq := K.mem_iff_find_le.mpr (le_max_left _ _)
    have hq_K : q ∈ K k_pq := K.mem_iff_find_le.mpr (le_max_right _ _)
    have hpiece : ∀ r : ℕ, ∃ (γ₁ γ₂ : ℝ → X) (L₁ L₂ : ℝ),
        0 < L₁ ∧ L₁ ≤ B_len (k_pq + 1) ∧ 0 < L₂ ∧ L₂ ≤ B_len (k_pq + 1) ∧
        γ₁ 0 = p ∧ γ₁ L₁ = z' r ∧ γ₂ 0 = z' r ∧ γ₂ L₂ = q ∧ γ₂ 0 ∈ K (k_pq + 1) ∧
        IsLipFutureCausalCurveOn τ_w γ₁ 0 L₁ ∧ IsLipFutureCausalCurveOn τ_w γ₂ 0 L₂ ∧
        LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ γ₁) (Icc 0 L₁) ∧
        LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ γ₂) (Icc 0 L₂) ∧
        (∀ᵐ s ∂(volume.restrict (Icc 0 L₁)),
          1 ≤ ‖curveVelocity I (WithMetric.toWithMetric g_R ∘ γ₁) s‖) ∧
        (∀ᵐ s ∂(volume.restrict (Icc 0 L₂)),
          1 ≤ ‖curveVelocity I (WithMetric.toWithMetric g_R ∘ γ₂) s‖) := fun r ↦ by
      have hz_seg := hz (r + N₀)
      obtain ⟨hzp, hzq⟩ := hN₀ (r + N₀) (Nat.le_add_left N₀ r)
      rw [mem_lipCausalSegment_iff] at hz_seg
      rcases (lipCausalLe_iff τ_w p (z' r)).mp hz_seg.1 with hEq | ⟨c₁, a₁, b₁, hc₁, ha₁, hb₁⟩
      · exact (hzp hEq.symm).elim
      rcases (lipCausalLe_iff τ_w (z' r) q).mp hz_seg.2 with hEq | ⟨c₂, a₂, b₂, hc₂, ha₂, hb₂⟩
      · exact (hzq hEq).elim
      obtain ⟨γ₁, L₁, -, hL₁, -, -, -, -, hγ₁0, hγ₁L, hγ₁_fc, hγ₁_lip, hγ₁_len⟩ :=
        exists_unitSpeed_reparam_isLipFutureCausalCurveOn τ_w g_R hc₁
      obtain ⟨γ₂, L₂, -, hL₂, -, -, -, -, hγ₂0, hγ₂L, hγ₂_fc, hγ₂_lip, hγ₂_len⟩ :=
        exists_unitSpeed_reparam_isLipFutureCausalCurveOn τ_w g_R hc₂
      have hsp₁ := ae_one_le_norm_curveVelocity_of_unitSpeed g_R hγ₁_lip
        (hγ₁_len 0 L₁ le_rfl hL₁.le le_rfl)
      have hsp₂ := ae_one_le_norm_curveVelocity_of_unitSpeed g_R hγ₂_lip
        (hγ₂_len 0 L₂ le_rfl hL₂.le le_rfl)
      -- Concatenate `γ₁` and `γ₂` to trap both inside `K (k_pq + 1)` and bound `L₁, L₂`:
      let γ₁₂ : ℝ → X := fun s ↦ if s ≤ L₁ then γ₁ s else γ₂ (s - L₁)
      have heq₁ : EqOn γ₁₂ γ₁ (Icc 0 L₁) := fun s hs ↦ by simp only [γ₁₂, hs.2, ↓reduceIte]
      have heq₂ : EqOn γ₁₂ (fun s ↦ γ₂ (s - L₁)) (Icc L₁ (L₁ + L₂)) := fun s hs ↦
        hs.1.eq_or_lt.elim
          (fun h ↦ by
            simp only [γ₁₂, ← h, le_rfl, ↓reduceIte, sub_self, hγ₁L, hb₁, ← ha₂, hγ₂0])
          (fun h ↦ by simp only [γ₁₂, h.not_ge, ↓reduceIte])
      have hfc₁₂ : IsLipFutureCausalCurveOn τ_w γ₁₂ 0 (L₁ + L₂) := by
        have hc₂' : IsLipFutureCausalCurveOn τ_w (fun s ↦ γ₂ (s - L₁)) L₁ (L₁ + L₂) := by
          simpa only [← sub_eq_add_neg, sub_neg_eq_add, zero_add, add_comm L₂ L₁] using
            hγ₂_fc.comp_add_const (c := -L₁)
        exact (hγ₁_fc.congr heq₁).trans (hc₂'.congr heq₂)
      have htrap₁₂ := mapsTo_interior_succ_of_widened K hδ_pos hδ_anti hbar
        hlam_sm hlam_pos hlam_lt hfc₁₂
        (by rw [heq₁ (left_mem_Icc.mpr hL₁.le), hγ₁0, ha₁]; exact hp_K)
        (by rw [heq₂ ⟨by linarith [hL₂], le_rfl⟩]; dsimp only
            rw [add_sub_cancel_left, hγ₂L, hb₂]; exact hq_K)
      have hz_K : γ₂ 0 ∈ K (k_pq + 1) := by
        have hm := interior_subset (htrap₁₂ ⟨hL₁.le, by linarith [hL₂]⟩)
        rw [heq₂ ⟨le_rfl, by linarith [hL₂]⟩] at hm
        dsimp only at hm
        rwa [sub_self] at hm
      have hL₁_b : L₁ ≤ B_len (k_pq + 1) := hB_len (k_pq + 1) γ₁ L₁ hL₁ hγ₁_fc
        (fun s hs ↦ heq₁ hs ▸ interior_subset (htrap₁₂ ⟨hs.1, hs.2.trans (by linarith [hL₂])⟩))
        hγ₁_lip hsp₁
      have hL₂_b : L₂ ≤ B_len (k_pq + 1) := hB_len (k_pq + 1) γ₂ L₂ hL₂ hγ₂_fc
        (fun s hs ↦ by
          have hm := interior_subset
            (htrap₁₂ ⟨by linarith [hs.1], by linarith [hs.2]⟩ : γ₁₂ (s + L₁) ∈ _)
          rw [heq₂ ⟨by linarith [hs.1], by linarith [hs.2]⟩] at hm
          dsimp only at hm
          rwa [add_sub_cancel_right] at hm)
        hγ₂_lip hsp₂
      exact ⟨γ₁, γ₂, L₁, L₂, hL₁, hL₁_b, hL₂, hL₂_b, hγ₁0.trans ha₁, hγ₁L.trans hb₁,
        hγ₂0.trans ha₂, hγ₂L.trans hb₂, hz_K, hγ₁_fc, hγ₂_fc, hγ₁_lip, hγ₂_lip, hsp₁, hsp₂⟩
    choose γ₁ γ₂ L₁ L₂ hL₁ hL₁_b hL₂ hL₂_b hγ₁0 hγ₁L hγ₂0 hγ₂L hγ₂0_K
      hγ₁_fc hγ₂_fc hγ₁_lip hγ₂_lip hsp₁ hsp₂ using hpiece
    have hray₁ := fun r ↦ exists_unitSpeed_ray_extension τ_w g_R hcomp (hL₁ r) (hγ₁_lip r) (hsp₁ r)
    choose β₁_ext hβ₁_eq hβ₁_e0 hβ₁_eL hβ₁_ray hβ₁_elip hβ₁_esp using hray₁
    have hray₂ := fun r ↦ exists_unitSpeed_ray_extension τ_w g_R hcomp (hL₂ r) (hγ₂_lip r) (hsp₂ r)
    choose β₂_ext hβ₂_eq hβ₂_e0 hβ₂_eL hβ₂_ray hβ₂_elip hβ₂_esp using hray₂
    obtain ⟨σ₁, φ₁, hφ₁_mono, hσ₁0, hσ₁_lip, hσ₁_unif⟩ :=
      exists_subseq_tendstoUniformlyOn_Ici_of_lipschitzOnWith_withMetric g_R hcomp p
        (fun r ↦ (hβ₁_e0 r).trans (hγ₁0 r)) hβ₁_elip
    have hβ₂_K : ∀ r, β₂_ext r 0 ∈ K (k_pq + 1) := fun r ↦ by
      rw [hβ₂_e0 r]; exact hγ₂0_K r
    obtain ⟨σ₂, φ₂, hφ₂_mono, -, hσ₂_lip, hσ₂_unif⟩ :=
      exists_subseq_tendstoUniformlyOn_Ici_of_mem_compact g_R hprop (K.isCompact (k_pq + 1))
        (fun r ↦ hβ₂_K (φ₁ r)) (fun r ↦ hβ₂_elip (φ₁ r))
    obtain ⟨s₁, hs₁_mem, ψ₁, hψ₁_mono, hs₁_tend⟩ :=
      isCompact_Icc.isSeqCompact (x := fun r ↦ L₁ (φ₁ (φ₂ r))) fun r ↦ ⟨(hL₁ _).le, hL₁_b _⟩
    obtain ⟨s₂, hs₂_mem, ψ₂, hψ₂_mono, hs₂_tend⟩ :=
      isCompact_Icc.isSeqCompact (x := fun r ↦ L₂ (φ₁ (φ₂ (ψ₁ r)))) fun r ↦ ⟨(hL₂ _).le, hL₂_b _⟩
    let ψ : ℕ → ℕ := fun r ↦ φ₁ (φ₂ (ψ₁ (ψ₂ r)))
    have hψ_mono : StrictMono ψ := hφ₁_mono.comp (hφ₂_mono.comp (hψ₁_mono.comp hψ₂_mono))
    have hs₁_tend' : Tendsto (fun r ↦ L₁ (ψ r)) atTop (𝓝 s₁) :=
      hs₁_tend.comp hψ₂_mono.tendsto_atTop
    set T_up : ℝ := B_len (k_pq + 1) + 1
    have hTup_pos : 0 < T_up := by dsimp [T_up]; linarith [hB_len_pos (k_pq + 1)]
    have hunif₁ : TendstoUniformlyOn (fun r ↦ WithMetric.toWithMetric g_R ∘ β₁_ext (ψ r))
        (WithMetric.toWithMetric g_R ∘ σ₁) atTop (Icc 0 T_up) := by
      rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
      obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
        (Metric.tendstoUniformlyOn_iff.mp (hσ₁_unif T_up hTup_pos) ε hε)
      exact eventually_atTop.mpr ⟨K₀, fun r hr t ht ↦
        hK₀ (φ₂ (ψ₁ (ψ₂ r))) (hr.trans ((hφ₂_mono.comp (hψ₁_mono.comp hψ₂_mono)).id_le r)) t ht⟩
    have hunif₂ : TendstoUniformlyOn (fun r ↦ WithMetric.toWithMetric g_R ∘ β₂_ext (ψ r))
        (WithMetric.toWithMetric g_R ∘ σ₂) atTop (Icc 0 T_up) := by
      rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
      obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
        (Metric.tendstoUniformlyOn_iff.mp (hσ₂_unif T_up hTup_pos) ε hε)
      exact eventually_atTop.mpr ⟨K₀, fun r hr t ht ↦
        hK₀ (ψ₁ (ψ₂ r)) (hr.trans ((hψ₁_mono.comp hψ₂_mono).id_le r)) t ht⟩
    have hσ₁_fc : IsLipFutureCausalCurveOn τ_w σ₁ 0 T_up :=
      isLipFutureCausalCurveOn_of_tendstoUniformlyOn_Icc hg_w τ_w g_R hTup_pos
        (fun r ↦ ((hγ₁_fc (ψ r)).congr (hβ₁_eq (ψ r))).trans
          (hβ₁_ray (ψ r) T_up (by dsimp [T_up]; linarith [hL₁_b (ψ r)])))
        (IsLocalLipschitzCurveOn.of_lipschitzOnWith_withMetric g_R
          (hσ₁_lip.mono Icc_subset_Ici_self))
        one_pos (fun r ↦ hβ₁_esp (ψ r) T_up hTup_pos) hunif₁
    have hσ₂_fc : IsLipFutureCausalCurveOn τ_w σ₂ 0 T_up :=
      isLipFutureCausalCurveOn_of_tendstoUniformlyOn_Icc hg_w τ_w g_R hTup_pos
        (fun r ↦ ((hγ₂_fc (ψ r)).congr (hβ₂_eq (ψ r))).trans
          (hβ₂_ray (ψ r) T_up (by dsimp [T_up]; linarith [hL₂_b (ψ r)])))
        (IsLocalLipschitzCurveOn.of_lipschitzOnWith_withMetric g_R
          (hσ₂_lip.mono Icc_subset_Ici_self))
        one_pos (fun r ↦ hβ₂_esp (ψ r) T_up hTup_pos) hunif₂
    have heval : ∀ {f_seq : ℕ → ℝ → X} {f : ℝ → X} {t : ℕ → ℝ} {t₀ : ℝ},
        LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ f) (Ici 0) →
        TendstoUniformlyOn (fun r ↦ WithMetric.toWithMetric g_R ∘ f_seq r)
          (WithMetric.toWithMetric g_R ∘ f) atTop (Icc 0 T_up) →
        (∀ r, t r ∈ Icc 0 T_up) → t₀ ∈ Icc 0 T_up → Tendsto t atTop (𝓝 t₀) →
        Tendsto (fun r ↦ WithMetric.toWithMetric g_R (f_seq r (t r))) atTop
          (𝓝 (WithMetric.toWithMetric g_R (f t₀))) := by
      intro f_seq f t t₀ hf_lip hunif ht_mem ht₀ ht_tend
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
        (Metric.tendstoUniformlyOn_iff.mp hunif (ε / 2) (half_pos hε))
      have hcont_t : Tendsto (fun r ↦ WithMetric.toWithMetric g_R (f (t r))) atTop
          (𝓝 (WithMetric.toWithMetric g_R (f t₀))) :=
        (hf_lip.continuousOn.mono Icc_subset_Ici_self).continuousWithinAt ht₀ |>.tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht_tend
            (Eventually.of_forall ht_mem))
      obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hcont_t (ε / 2) (half_pos hε)
      refine ⟨max N₁ N₂, fun r hr ↦ ?_⟩
      have h1 := hN₁ r (le_trans (le_max_left N₁ N₂) hr) (t r) (ht_mem r)
      have h2 := hN₂ r (le_trans (le_max_right N₁ N₂) hr)
      dsimp only [Function.comp_apply] at h1; rw [dist_comm] at h1
      exact (dist_triangle _ (WithMetric.toWithMetric g_R (f (t r))) _).trans_lt (by linarith)
    have hz_tend₁ := (heval hσ₁_lip hunif₁
      (fun r ↦ ⟨(hL₁ (ψ r)).le, (hL₁_b (ψ r)).trans (by dsimp [T_up]; linarith)⟩)
      ⟨hs₁_mem.1, hs₁_mem.2.trans (by dsimp [T_up]; linarith)⟩ hs₁_tend').congr fun r ↦ by
      rw [hβ₁_eL (ψ r), hγ₁L (ψ r)]
    have hz_tend₂ := (heval hσ₂_lip hunif₂
      (fun _ ↦ ⟨le_rfl, hTup_pos.le⟩) ⟨le_rfl, hTup_pos.le⟩ tendsto_const_nhds).congr fun r ↦ by
      rw [hβ₂_e0 (ψ r), hγ₂0 (ψ r)]
    have hz_eq : σ₁ s₁ = σ₂ 0 :=
      WithMetric.toWithMetric_injective g_R (tendsto_nhds_unique hz_tend₁ hz_tend₂)
    have hq_eq : σ₂ s₂ = q := WithMetric.toWithMetric_injective g_R <| tendsto_nhds_unique
      (heval hσ₂_lip hunif₂
        (fun r ↦ ⟨(hL₂ (ψ r)).le, (hL₂_b (ψ r)).trans (by dsimp [T_up]; linarith)⟩)
        ⟨hs₂_mem.1, hs₂_mem.2.trans (by dsimp [T_up]; linarith)⟩ hs₂_tend)
      (tendsto_const_nhds.congr fun r ↦ by rw [hβ₂_eL (ψ r), hγ₂L (ψ r)])
    have hmem_seg : σ₁ s₁ ∈ lipCausalSegment τ_w p q := by
      refine (mem_lipCausalSegment_iff _ _ _ _).mpr ⟨?_, ?_⟩
      · rcases hs₁_mem.1.eq_or_lt with h0 | h0
        · rw [← h0, hσ₁0]; exact .refl τ_w p
        · exact (lipCausalLe_iff _ _ _).mpr (Or.inr ⟨σ₁, 0, s₁,
            hσ₁_fc.mono le_rfl h0 (hs₁_mem.2.trans (by dsimp [T_up]; linarith)), hσ₁0, rfl⟩)
      · rw [hz_eq]
        rcases hs₂_mem.1.eq_or_lt with h0 | h0
        · rw [h0, hq_eq]; exact .refl τ_w q
        · exact (lipCausalLe_iff _ _ _).mpr (Or.inr ⟨σ₂, 0, s₂,
            hσ₂_fc.mono le_rfl h0 (hs₂_mem.2.trans (by dsimp [T_up]; linarith)), rfl, hq_eq⟩)
    exact ⟨WithMetric.toWithMetric g_R (σ₁ s₁), mem_image_of_mem _ hmem_seg,
      fun r ↦ ψ r + N₀, StrictMono.add_const hψ_mono N₀, hz_tend₁⟩

end GlobalStability

/-! ### 4. Non-Vacuity Witness on Minkowski Space -/

/-- **Non-vacuity witness**: `2`-dimensional Minkowski space admits a smooth positive widening
factor `λ` preserving locally Lipschitz global hyperbolicity with strictly larger timelike cones. -/
theorem exists_widenedMetric_minkowski2_witness :
    ∃ (lam : ℝ × ℝ → ℝ) (hlam_sm : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ lam)
      (hlam_pos : ∀ x, 0 < lam x),
      IsLipGloballyHyperbolic 1
        (widenedMetric minkowskiMetric2 minkowskiTimeOrientation2 lam hlam_sm hlam_pos)
        (widenedTimeOrientation minkowskiMetric2 minkowskiTimeOrientation2 lam hlam_sm hlam_pos) ∧
      ∀ (x : ℝ × ℝ) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) x),
        IsFutureCausalVector minkowskiTimeOrientation2 x v →
        IsFutureTimelikeVector
          (widenedTimeOrientation minkowskiMetric2 minkowskiTimeOrientation2 lam hlam_sm hlam_pos)
          x v :=
  exists_widenedMetric_isLipGloballyHyperbolic minkowski2_isLipGloballyHyperbolic

end Lorentzian

end
