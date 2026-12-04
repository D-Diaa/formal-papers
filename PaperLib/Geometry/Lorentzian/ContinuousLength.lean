module

public import PaperLib.Geometry.Lorentzian.ContinuousCurves
public import PaperLib.Geometry.Lorentzian.LipschitzCausal

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Geometry.Manifold.Riemannian.ArcLength
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousSubstitution.Basic
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# Lorentzian Arc Length and Unit-Speed Reparametrization for Continuous Metrics

This module develops the intrinsic Lorentzian arc-length functional
`Lorentzian.c0LorentzianLength` along locally Lipschitz future-pointing causal curves for
continuous (`C^0`) Lorentzian metrics with `C¹` time orientations, together with Riemannian
unit-speed reparametrization preserving causality, uniform timelikeness, and Lorentzian arc
length, under standard Lean axioms.

## Main declarations

* `Lorentzian.c0LorentzianLength`, `Lorentzian.c0LorentzianLength_def`,
  `Lorentzian.c0LorentzianLength_self`, `Lorentzian.c0LorentzianLength_nonneg`,
  `Lorentzian.intervalIntegrable_sqrt_neg_metric_curveVelocity`,
  `Lorentzian.c0LorentzianLength_add_of_mem_Icc`, `Lorentzian.c0LorentzianLength_mono_left`,
  `Lorentzian.c0LorentzianLength_mono_right`, `Lorentzian.c0LorentzianLength_mono`,
  `Lorentzian.continuousOn_c0LorentzianLength`, `Lorentzian.c0LorentzianLength_congr`,
  `Lorentzian.c0LorentzianLength_comp_pos_affine`, `Lorentzian.c0LorentzianLength_reverse`,
  `Lorentzian.exists_isC0FutureTimelikeVector_of_c0LorentzianLength_pos`,
  `Lorentzian.c0LorentzianLength_pos_of_isC0FutureAETimelikeCurveOn`,
  `Lorentzian.c0LorentzianLength_pos_of_isC0FutureTimelikeCurveOn`.
* `Lorentzian.exists_unitSpeed_reparam_isC0FutureCausalCurveOn`,
  `Lorentzian.exists_unitSpeed_reparam_isC0FutureTimelikeCurveOn`.
* `Lorentzian.c0LorentzianLength_minkowski2_vertical`.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace Lorentzian

open TauCeti (WithMetric)

/-! ### 1. Lorentzian Arc Length Functional -/

section LengthFunctional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The **Lorentzian arc length** of a curve `γ` on `[a, b]` for a continuous nondegenerate
metric `g`, defined as `∫ t in a..b, √(-g (γ t) (γ' t) (γ' t))`. -/
def c0LorentzianLength (g : ContinuousNondegenerateMetric I M) (γ : ℝ → M) (a b : ℝ) : ℝ :=
  ∫ t in a..b, Real.sqrt (-g (γ t) (TauCeti.Manifold.curveVelocity I γ t)
    (TauCeti.Manifold.curveVelocity I γ t))

theorem c0LorentzianLength_def (g : ContinuousNondegenerateMetric I M) (γ : ℝ → M) (a b : ℝ) :
    c0LorentzianLength g γ a b =
      ∫ t in a..b, Real.sqrt (-g (γ t) (TauCeti.Manifold.curveVelocity I γ t)
        (TauCeti.Manifold.curveVelocity I γ t)) := by rfl

@[simp]
theorem c0LorentzianLength_self (g : ContinuousNondegenerateMetric I M) (γ : ℝ → M) (a : ℝ) :
    c0LorentzianLength g γ a a = 0 := intervalIntegral.integral_same

theorem c0LorentzianLength_nonneg (g : ContinuousNondegenerateMetric I M) (γ : ℝ → M) {a b : ℝ}
    (hab : a ≤ b) : 0 ≤ c0LorentzianLength g γ a b :=
  intervalIntegral.integral_nonneg hab fun _ _ ↦ Real.sqrt_nonneg _

private theorem continuousOn_chartTriv_bilin
    (B : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (hB : Continuous (fun x : M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x (B x)))
    (x₀ : M) :
    ContinuousOn (fun y : M ↦ (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
      (fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) x₀ ⟨y, B y⟩).2)
      (chartAt H x₀).source := by
  let eHom := trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
    (fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) x₀
  intro y hy
  have hy_base : y ∈ eHom.baseSet := by
    simp only [eHom, hom_trivializationAt_baseSet, TangentBundle.trivializationAt_baseSet]
    exact ⟨hy, hy, mem_univ y⟩
  exact ((continuousAt_snd.comp (eHom.continuousAt (eHom.mem_source.mpr hy_base))).comp
    hB.continuousAt).continuousWithinAt

private theorem intervalIntegrable_sqrt_smul_bilin_on_ball
    [FiniteDimensional ℝ E] [I.Boundaryless]
    (B : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (hB : Continuous (fun x : M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x (B x)))
    (σ : ℝ) {γ : ℝ → M} {a b t₀ r : ℝ} {C : ℝ≥0} {M₀ : ℝ}
    (hγ : TauCeti.Manifold.IsLocalLipschitzCurveOn I γ (Icc a b))
    (hM₀ : 0 ≤ M₀)
    (hsrc : Icc a b ∩ Metric.ball t₀ r ⊆ γ ⁻¹' (chartAt H (γ t₀)).source)
    (hlip : LipschitzOnWith C (extChartAt I (γ t₀) ∘ γ) (Icc a b ∩ Metric.ball t₀ r))
    (hBbd : ∀ t ∈ Icc a b ∩ Metric.ball t₀ r,
      ‖(trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
        (fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) (γ t₀)
        ⟨γ t, B (γ t)⟩).2‖ ≤ M₀) :
    IntegrableOn (fun t ↦ Real.sqrt (σ * B (γ t) (TauCeti.Manifold.curveVelocity I γ t)
      (TauCeti.Manifold.curveVelocity I γ t))) (Ioo a b ∩ Metric.ball t₀ r) volume := by
  set U : Set ℝ := Ioo a b ∩ Metric.ball t₀ r
  have hU_open : IsOpen U := isOpen_Ioo.inter isOpen_ball
  have hU_sub : U ⊆ Icc a b ∩ Metric.ball t₀ r := inter_subset_inter_left _ Ioo_subset_Icc_self
  let e := trivializationAt E (fun z : M ↦ TangentSpace I z) (γ t₀)
  let eHom := trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
    (fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) (γ t₀)
  let G : M → (E →L[ℝ] E →L[ℝ] ℝ) := fun y ↦ (eHom ⟨y, B y⟩).2
  let φ : ℝ → E := extChartAt I (γ t₀) ∘ γ
  obtain ⟨-, -, hG_eval⟩ := continuousAt_chartTriv_bilin B hB (γ t₀)
  have hG_contOn : ContinuousOn (fun t ↦ G (γ t)) U :=
    (continuousOn_chartTriv_bilin B hB (γ t₀)).comp
      (hγ.continuousOn.mono fun _ ht ↦ Ioo_subset_Icc_self ht.1)
      fun t ht ↦ hsrc (hU_sub ht)
  have hG_ae : AEStronglyMeasurable (fun t ↦ G (γ t)) (volume.restrict U) :=
    hG_contOn.aestronglyMeasurable hU_open.measurableSet
  have hD_ae : AEStronglyMeasurable (deriv φ) (volume.restrict U) :=
    (stronglyMeasurable_deriv φ).aestronglyMeasurable
  let pairFn : (E →L[ℝ] E →L[ℝ] ℝ) × E → ℝ := fun p ↦ Real.sqrt (σ * p.1 p.2 p.2)
  have hpair_cont : Continuous pairFn := by
    have h1 : Continuous (fun p : (E →L[ℝ] E →L[ℝ] ℝ) × E ↦ p.1 p.2) :=
      isBoundedBilinearMap_apply.continuous
    have h2 : Continuous (fun p : (E →L[ℝ] E →L[ℝ] ℝ) × E ↦ p.1 p.2 p.2) :=
      isBoundedBilinearMap_apply.continuous.comp (h1.prodMk continuous_snd)
    exact Real.continuous_sqrt.comp (continuous_const.mul h2)
  have hcoord_ae : AEStronglyMeasurable
      (fun t ↦ Real.sqrt (σ * G (γ t) (deriv φ t) (deriv φ t))) (volume.restrict U) :=
    hpair_cont.comp_aestronglyMeasurable (f := fun t ↦ (G (γ t), deriv φ t))
      (hG_ae.prodMk hD_ae)
  have hae_eq : (fun t ↦ Real.sqrt (σ * G (γ t) (deriv φ t) (deriv φ t))) =ᵐ[volume.restrict U]
      (fun t ↦ Real.sqrt (σ * B (γ t) (TauCeti.Manifold.curveVelocity I γ t)
        (TauCeti.Manifold.curveVelocity I γ t))) := by
    filter_upwards [ae_mono (Measure.restrict_mono (fun _ (ht : _ ∈ U) ↦ Ioo_subset_Icc_self ht.1)
      le_rfl) hγ.ae_mdifferentiableAt_Icc, ae_restrict_mem hU_open.measurableSet] with t hmd ht
    have hsrc_t : γ t ∈ (chartAt H (γ t₀)).source := hsrc (hU_sub ht)
    have hbase_t : γ t ∈ e.baseSet :=
      TangentBundle.trivializationAt_baseSet (I := I) (γ t₀) ▸ hsrc_t
    have heq_vel : e.symmL ℝ (γ t) (deriv φ t) = TauCeti.Manifold.curveVelocity I γ t := by
      have hd_eq : deriv φ t =
          mfderiv I 𝓘(ℝ, E) (extChartAt I (γ t₀)) (γ t)
            (TauCeti.Manifold.curveVelocity I γ t) := by
        rw [← TauCeti.Manifold.curveVelocity_eq_deriv, TauCeti.Manifold.curveVelocity_apply,
          TauCeti.Manifold.curveVelocity_apply,
          mfderiv_comp t (mdifferentiableAt_extChartAt (extChartAt_source I (γ t₀) ▸ hsrc_t)) hmd]
        rfl
      have hclm : e.continuousLinearMapAt ℝ (γ t) (TauCeti.Manifold.curveVelocity I γ t) =
          deriv φ t := by
        rw [hd_eq]
        exact TangentBundle.continuousLinearMapAt_trivializationAt (I := I) hsrc_t ▸ rfl
      rw [← hclm]
      exact Trivialization.symmL_continuousLinearMapAt (R := ℝ) e hbase_t _
    rw [hG_eval (γ t) hsrc_t (deriv φ t) (deriv φ t), heq_vel]
  have hmeas : AEStronglyMeasurable (fun t ↦ Real.sqrt (σ * B (γ t)
      (TauCeti.Manifold.curveVelocity I γ t) (TauCeti.Manifold.curveVelocity I γ t)))
      (volume.restrict U) := hcoord_ae.congr hae_eq
  refine IntegrableOn.of_bound
    (lt_of_le_of_lt (measure_mono fun _ (ht : _ ∈ U) ↦ ht.1) measure_Ioo_lt_top) hmeas
    (Real.sqrt (|σ| * M₀ * (C : ℝ) ^ 2)) ?_
  filter_upwards [hae_eq, ae_restrict_mem hU_open.measurableSet] with t ht_eq ht
  rw [← ht_eq, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  have hG_le : ‖G (γ t)‖ ≤ M₀ := hBbd t (hU_sub ht)
  have hD_le : ‖deriv φ t‖ ≤ C :=
    norm_deriv_le_of_lipschitzOn (hU_open.mem_nhds ht) (hlip.mono hU_sub)
  have hbilin : |G (γ t) (deriv φ t) (deriv φ t)| ≤ M₀ * (C : ℝ) ^ 2 := by
    have h1 : ‖G (γ t) (deriv φ t) (deriv φ t)‖ ≤ ‖G (γ t)‖ * ‖deriv φ t‖ ^ 2 := by
      nlinarith only [((G (γ t)) (deriv φ t)).le_opNorm (deriv φ t),
        (G (γ t)).le_opNorm (deriv φ t), norm_nonneg (deriv φ t)]
    calc |G (γ t) (deriv φ t) (deriv φ t)|
        = ‖G (γ t) (deriv φ t) (deriv φ t)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖G (γ t)‖ * ‖deriv φ t‖ ^ 2 := h1
      _ ≤ M₀ * (C : ℝ) ^ 2 :=
        mul_le_mul hG_le (pow_le_pow_left₀ (norm_nonneg _) hD_le 2) (sq_nonneg _) hM₀
  calc σ * G (γ t) (deriv φ t) (deriv φ t)
      ≤ |σ * G (γ t) (deriv φ t) (deriv φ t)| := le_abs_self _
    _ = |σ| * |G (γ t) (deriv φ t) (deriv φ t)| := abs_mul _ _
    _ ≤ |σ| * (M₀ * (C : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hbilin (abs_nonneg _)
    _ = |σ| * M₀ * (C : ℝ) ^ 2 := by ring

private theorem intervalIntegrable_sqrt_smul_bilin_curveVelocity_of_lip
    [FiniteDimensional ℝ E] [I.Boundaryless]
    (B : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (hB : Continuous (fun x : M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x (B x)))
    (σ : ℝ) {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hγ : TauCeti.Manifold.IsLocalLipschitzCurveOn I γ (Icc a b)) :
    IntervalIntegrable (fun t ↦ Real.sqrt (σ * B (γ t) (TauCeti.Manifold.curveVelocity I γ t)
      (TauCeti.Manifold.curveVelocity I γ t))) volume a b := by
  rcases hab.eq_or_lt with rfl | hab_lt
  · exact IntervalIntegrable.refl
  have hlocal : ∀ t₀ ∈ Icc a b, ∃ r > 0, ∃ (C : ℝ≥0) (M₀ : ℝ), 0 ≤ M₀ ∧
      (Icc a b ∩ Metric.ball t₀ r ⊆ γ ⁻¹' (chartAt H (γ t₀)).source) ∧
      LipschitzOnWith C (extChartAt I (γ t₀) ∘ γ) (Icc a b ∩ Metric.ball t₀ r) ∧
      ∀ t ∈ Icc a b ∩ Metric.ball t₀ r,
        ‖(trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
          (fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) (γ t₀)
          ⟨γ t, B (γ t)⟩).2‖ ≤ M₀ := by
    intro t₀ ht₀
    obtain ⟨u, C, hu, hm, hlip⟩ :=
      ((TauCeti.Manifold.isLocalLipschitzCurveOn_iff I γ (Icc a b)).mp hγ).2 t₀ ht₀
    obtain ⟨hG_cont, hG0, -⟩ := continuousAt_chartTriv_bilin B hB (γ t₀)
    let B₀ : E →L[ℝ] E →L[ℝ] ℝ := B (γ t₀)
    have hG0' : (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
        (fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) (γ t₀)
        ⟨γ t₀, B (γ t₀)⟩).2 = B₀ := hG0
    have hG_at : ContinuousWithinAt (fun t ↦ (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
        (fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) (γ t₀)
        ⟨γ t, B (γ t)⟩).2) (Icc a b) t₀ :=
      hG_cont.comp_continuousWithinAt (hγ.continuousOn t₀ ht₀)
    have hv : (fun t ↦ (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
        (fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) (γ t₀)
        ⟨γ t, B (γ t)⟩).2) ⁻¹' Metric.ball B₀ 1 ∈ 𝓝[Icc a b] t₀ :=
      hG_at.preimage_mem_nhdsWithin (by rw [hG0']; exact Metric.ball_mem_nhds B₀ one_pos)
    obtain ⟨r, hr, hrs⟩ := Metric.mem_nhdsWithin_iff.mp (inter_mem hu hv)
    refine ⟨r, hr, C, ‖B₀‖ + 1, by positivity, fun t ht ↦ ?_,
      hlip.mono fun t ht ↦ (hrs (inter_comm _ _ ▸ ht)).1, fun t ht ↦ ?_⟩
    · rw [← extChartAt_source I (γ t₀)]
      exact hm (hrs (inter_comm _ _ ▸ ht)).1
    · have hb := Metric.mem_ball.mp (hrs (inter_comm _ _ ▸ ht)).2
      rw [dist_eq_norm] at hb
      linarith [norm_sub_norm_le ((trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
        (fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) (γ t₀)
        ⟨γ t, B (γ t)⟩).2) B₀]
  choose r hr C M₀ hM₀ hsrc hlip hBbd using hlocal
  obtain ⟨F, hF⟩ := isCompact_Icc.elim_nhdsWithin_subcover'
    (fun t₀ ht₀ ↦ Icc a b ∩ Metric.ball t₀ (r t₀ ht₀))
    (fun t₀ ht₀ ↦ inter_mem_nhdsWithin _ (Metric.ball_mem_nhds t₀ (hr t₀ ht₀)))
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab_lt.le, IntegrableOn,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  have hcov : Ioo a b ⊆ ⋃ p ∈ F, Ioo a b ∩ Metric.ball p.1 (r p.1 p.2) := fun t ht ↦ by
    obtain ⟨p, hpF, htp⟩ := mem_iUnion₂.mp (hF (Ioo_subset_Icc_self ht))
    exact mem_iUnion₂.mpr ⟨p, hpF, ht, htp.2⟩
  refine (integrableOn_finset_iUnion.mpr fun p _ ↦ ?_).mono_set hcov
  exact intervalIntegrable_sqrt_smul_bilin_on_ball B hB σ hγ (hM₀ p.1 p.2)
    (hsrc p.1 p.2) (hlip p.1 p.2) (hBbd p.1 p.2)

/-- The integrand of `c0LorentzianLength g γ a b` is interval integrable along any locally
Lipschitz future-pointing causal curve on `[a, b]`. -/
theorem intervalIntegrable_sqrt_neg_metric_curveVelocity [FiniteDimensional ℝ E] [I.Boundaryless]
    {g : ContinuousNondegenerateMetric I M} {τ_or : C1TimeOrientation g} {γ : ℝ → M} {a b : ℝ}
    (hγ : IsC0FutureCausalCurveOn τ_or γ a b) :
    IntervalIntegrable (fun t ↦ Real.sqrt (-g (γ t) (TauCeti.Manifold.curveVelocity I γ t)
      (TauCeti.Manifold.curveVelocity I γ t))) volume a b := by
  simpa only [neg_one_mul] using
    intervalIntegrable_sqrt_smul_bilin_curveVelocity_of_lip (I := I) (fun x ↦ g x) g.continuous
      (-1) hγ.lt.le hγ.isLocalLipschitzCurveOn

private theorem c0LorentzianLength_add_mem [FiniteDimensional ℝ E] [I.Boundaryless]
    {g : ContinuousNondegenerateMetric I M} {τ_or : C1TimeOrientation g} {γ : ℝ → M}
    {a b x y z : ℝ} (hγ : IsC0FutureCausalCurveOn τ_or γ a b)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hz : z ∈ Icc a b) :
    c0LorentzianLength g γ x y + c0LorentzianLength g γ y z = c0LorentzianLength g γ x z := by
  have hint := intervalIntegrable_sqrt_neg_metric_curveVelocity hγ
  have hu : uIcc a b = Icc a b := uIcc_of_le hγ.lt.le
  exact intervalIntegral.integral_add_adjacent_intervals
    (hint.mono_set (uIcc_subset_uIcc (hu ▸ hx) (hu ▸ hy)))
    (hint.mono_set (uIcc_subset_uIcc (hu ▸ hy) (hu ▸ hz)))

/-- Additivity of Lorentzian arc length over an intermediate point `c ∈ [a, b]`. -/
theorem c0LorentzianLength_add_of_mem_Icc [FiniteDimensional ℝ E] [I.Boundaryless]
    {g : ContinuousNondegenerateMetric I M} {τ_or : C1TimeOrientation g} {γ : ℝ → M} {a b c : ℝ}
    (hγ : IsC0FutureCausalCurveOn τ_or γ a b) (hc : c ∈ Icc a b) :
    c0LorentzianLength g γ a c + c0LorentzianLength g γ c b = c0LorentzianLength g γ a b :=
  c0LorentzianLength_add_mem hγ (left_mem_Icc.mpr hγ.lt.le) hc (right_mem_Icc.mpr hγ.lt.le)

/-- Antitonicity of Lorentzian arc length in the left endpoint on `[a, b]`. -/
theorem c0LorentzianLength_mono_left [FiniteDimensional ℝ E] [I.Boundaryless]
    {g : ContinuousNondegenerateMetric I M} {τ_or : C1TimeOrientation g} {γ : ℝ → M}
    {a b s t : ℝ} (hγ : IsC0FutureCausalCurveOn τ_or γ a b)
    (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) :
    c0LorentzianLength g γ t b ≤ c0LorentzianLength g γ s b := by
  have h1 := c0LorentzianLength_add_mem hγ ⟨has, hst.trans htb⟩ ⟨has.trans hst, htb⟩
    (right_mem_Icc.mpr hγ.lt.le)
  have hnn : 0 ≤ c0LorentzianLength g γ s t := c0LorentzianLength_nonneg g γ hst
  linarith

/-- Monotonicity of Lorentzian arc length in the right endpoint on `[a, b]`. -/
theorem c0LorentzianLength_mono_right [FiniteDimensional ℝ E] [I.Boundaryless]
    {g : ContinuousNondegenerateMetric I M} {τ_or : C1TimeOrientation g} {γ : ℝ → M}
    {a b s t : ℝ} (hγ : IsC0FutureCausalCurveOn τ_or γ a b)
    (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) :
    c0LorentzianLength g γ a s ≤ c0LorentzianLength g γ a t := by
  have h1 := c0LorentzianLength_add_mem hγ (left_mem_Icc.mpr hγ.lt.le)
    ⟨has, hst.trans htb⟩ ⟨has.trans hst, htb⟩
  have hnn : 0 ≤ c0LorentzianLength g γ s t := c0LorentzianLength_nonneg g γ hst
  linarith

/-- Subinterval monotonicity of Lorentzian arc length on `[a, b]`. -/
theorem c0LorentzianLength_mono [FiniteDimensional ℝ E] [I.Boundaryless]
    {g : ContinuousNondegenerateMetric I M} {τ_or : C1TimeOrientation g} {γ : ℝ → M}
    {a b s t : ℝ} (hγ : IsC0FutureCausalCurveOn τ_or γ a b)
    (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) :
    c0LorentzianLength g γ s t ≤ c0LorentzianLength g γ a b := by
  have h1 := c0LorentzianLength_add_mem hγ (left_mem_Icc.mpr hγ.lt.le)
    ⟨has, hst.trans htb⟩ ⟨has.trans hst, htb⟩
  have h2 := c0LorentzianLength_add_of_mem_Icc hγ ⟨has.trans hst, htb⟩
  have hnn1 : 0 ≤ c0LorentzianLength g γ a s := c0LorentzianLength_nonneg g γ has
  have hnn2 : 0 ≤ c0LorentzianLength g γ t b := c0LorentzianLength_nonneg g γ htb
  linarith

/-- Continuity of the cumulative Lorentzian arc length `s ↦ c0LorentzianLength g γ a s` on
`[a, b]`. -/
theorem continuousOn_c0LorentzianLength [FiniteDimensional ℝ E] [I.Boundaryless]
    {g : ContinuousNondegenerateMetric I M} {τ_or : C1TimeOrientation g} {γ : ℝ → M} {a b : ℝ}
    (hγ : IsC0FutureCausalCurveOn τ_or γ a b) :
    ContinuousOn (fun s ↦ c0LorentzianLength g γ a s) (Icc a b) := by
  have hu : uIcc a b = Icc a b := uIcc_of_le hγ.lt.le
  simp_rw [c0LorentzianLength_def]
  simpa only [hu] using intervalIntegral.continuousOn_primitive_interval'
    (intervalIntegrable_sqrt_neg_metric_curveVelocity hγ) left_mem_uIcc

/-- Curves agreeing on `[a, b]` (`a ≤ b`) have equal Lorentzian arc length on `[a, b]`. -/
theorem c0LorentzianLength_congr (g : ContinuousNondegenerateMetric I M) {γ δ : ℝ → M} {a b : ℝ}
    (hab : a ≤ b) (he : EqOn δ γ (Icc a b)) :
    c0LorentzianLength g δ a b = c0LorentzianLength g γ a b := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [volume.ae_ne b] with t htb ht
  rw [uIoc_of_le hab] at ht
  have ht_oo : t ∈ Ioo a b := ⟨ht.1, lt_of_le_of_ne ht.2 htb⟩
  have hnhds : δ =ᶠ[𝓝 t] γ := eventuallyEq_of_mem (Icc_mem_nhds ht_oo.1 ht_oo.2) he
  have hvel : HEq (TauCeti.Manifold.curveVelocity I δ t)
      (TauCeti.Manifold.curveVelocity I γ t) := by
    rw [← TauCeti.Manifold.curveVelocityWithin_univ, ← TauCeti.Manifold.curveVelocityWithin_univ,
      ← TauCeti.Manifold.curveVelocityLiftWithin_snd,
      ← TauCeti.Manifold.curveVelocityLiftWithin_snd,
      (hnhds.filter_mono nhdsWithin_le_nhds).curveVelocityLiftWithin_eq
        (he (Ioo_subset_Icc_self ht_oo))]
    rfl
  have hsub : ∀ {x y : M} (_ : x = y) {v : TangentSpace I x} {w : TangentSpace I y},
      HEq v w → g x v v = g y w w := by
    rintro _ _ rfl _ _ rfl; rfl
  rw [hsub (he (Ioo_subset_Icc_self ht_oo)) hvel]

private theorem c0LorentzianLength_integrand_comp_affine
    (g : ContinuousNondegenerateMetric I M) (γ : ℝ → M) {c d : ℝ} (hc : c ≠ 0) (t : ℝ) :
    Real.sqrt (-g (γ (c * t + d)) (TauCeti.Manifold.curveVelocity I (fun s ↦ γ (c * s + d)) t)
      (TauCeti.Manifold.curveVelocity I (fun s ↦ γ (c * s + d)) t)) =
      |c| * Real.sqrt (-g (γ (c * t + d)) (TauCeti.Manifold.curveVelocity I γ (c * t + d))
        (TauCeti.Manifold.curveVelocity I γ (c * t + d))) := by
  let φ : ℝ → ℝ := fun s ↦ c * s + d
  let ψ : ℝ → ℝ := fun u ↦ c⁻¹ * (u - d)
  have hφ_cd : ContDiff ℝ 1 φ := (contDiff_const.mul contDiff_id).add contDiff_const
  have hψ_cd : ContDiff ℝ 1 ψ := (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hφψ : ∀ u, φ (ψ u) = u := fun u ↦ by dsimp only [φ, ψ]; field_simp [hc]; ring
  have hψφ : ψ (φ t) = t := by dsimp only [φ, ψ]; field_simp [hc]; ring
  by_cases hmd : MDifferentiableAt 𝓘(ℝ, ℝ) I γ (φ t)
  · have hderiv : HasDerivAt φ c t := by
      simpa only [mul_one] using ((hasDerivAt_id' t).const_mul c).add_const d
    have hvel : TauCeti.Manifold.curveVelocity I (fun s ↦ γ (c * s + d)) t =
        c • TauCeti.Manifold.curveVelocity I γ (φ t) :=
      TauCeti.Manifold.curveVelocity_comp hderiv hmd
    rw [hvel]
    simp only [map_smul, smul_apply, smul_eq_mul]
    rw [show -(c * (c * g (γ (c * t + d)) (TauCeti.Manifold.curveVelocity I γ (φ t))
        (TauCeti.Manifold.curveVelocity I γ (φ t)))) =
      c ^ 2 * (-g (γ (c * t + d)) (TauCeti.Manifold.curveVelocity I γ (φ t))
        (TauCeti.Manifold.curveVelocity I γ (φ t))) by ring,
      Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
  · have hnot : ¬ MDifferentiableAt 𝓘(ℝ, ℝ) I (fun s ↦ γ (c * s + d)) t := by
      intro hmd_comp
      apply hmd
      have heq : γ = (fun s ↦ γ (c * s + d)) ∘ ψ := funext fun u ↦ by
        dsimp only [Function.comp_apply]; exact congrArg γ (hφψ u).symm
      rw [heq]
      have hψ_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ψ (φ t) :=
        hψ_cd.contMDiff.contMDiffAt.mdifferentiableAt one_ne_zero
      exact (hψφ ▸ hmd_comp).comp (φ t) hψ_md
    have hv1 : TauCeti.Manifold.curveVelocity I (fun s ↦ γ (c * s + d)) t = 0 := by
      rw [TauCeti.Manifold.curveVelocity_apply, mfderiv_zero_of_not_mdifferentiableAt hnot]; rfl
    have hv2 : TauCeti.Manifold.curveVelocity I γ (φ t) = 0 := by
      rw [TauCeti.Manifold.curveVelocity_apply, mfderiv_zero_of_not_mdifferentiableAt hmd]; rfl
    rw [hv1, hv2]; simp

/-- Invariance of Lorentzian arc length under positive affine reparametrizations. -/
theorem c0LorentzianLength_comp_pos_affine (g : ContinuousNondegenerateMetric I M) (γ : ℝ → M)
    {a' b' c d : ℝ} (hc : 0 < c) :
    c0LorentzianLength g (fun t ↦ γ (c * t + d)) a' b' =
      c0LorentzianLength g γ (c * a' + d) (c * b' + d) := by
  let f : ℝ → ℝ := fun u ↦ Real.sqrt (-g (γ u) (TauCeti.Manifold.curveVelocity I γ u)
    (TauCeti.Manifold.curveVelocity I γ u))
  have hint_eq : ∀ t : ℝ, Real.sqrt (-g (γ (c * t + d))
      (TauCeti.Manifold.curveVelocity I (fun s ↦ γ (c * s + d)) t)
      (TauCeti.Manifold.curveVelocity I (fun s ↦ γ (c * s + d)) t)) = c * f (c * t + d) :=
    fun t ↦ by
      rw [c0LorentzianLength_integrand_comp_affine g γ hc.ne' t, abs_of_pos hc]
  rw [c0LorentzianLength_def]
  simp_rw [hint_eq]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_add f hc.ne' d,
    smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul, c0LorentzianLength_def]

/-- Invariance of Lorentzian arc length under parameter reversal `t ↦ γ (a + b - t)`. -/
theorem c0LorentzianLength_reverse (g : ContinuousNondegenerateMetric I M) (γ : ℝ → M)
    (a b : ℝ) :
    c0LorentzianLength g (fun t ↦ γ (a + b - t)) a b = c0LorentzianLength g γ a b := by
  let f : ℝ → ℝ := fun u ↦ Real.sqrt (-g (γ u) (TauCeti.Manifold.curveVelocity I γ u)
    (TauCeti.Manifold.curveVelocity I γ u))
  have hfun : (fun s : ℝ ↦ γ (a + b - s)) = (fun s : ℝ ↦ γ ((-1 : ℝ) * s + (a + b))) :=
    funext fun s ↦ congrArg γ (by ring)
  have hint_eq : ∀ t : ℝ, Real.sqrt (-g (γ ((-1 : ℝ) * t + (a + b)))
      (TauCeti.Manifold.curveVelocity I (fun s ↦ γ ((-1 : ℝ) * s + (a + b))) t)
      (TauCeti.Manifold.curveVelocity I (fun s ↦ γ ((-1 : ℝ) * s + (a + b))) t)) =
      f (a + b - t) := by
    intro t
    have h1 := c0LorentzianLength_integrand_comp_affine g γ (d := a + b)
      (by norm_num : (-1 : ℝ) ≠ 0) t
    simp only [abs_neg, abs_one, one_mul] at h1
    have hpt : (-1 : ℝ) * t + (a + b) = a + b - t := by ring
    exact h1.trans (congrArg f hpt)
  rw [hfun, c0LorentzianLength_def]
  simp_rw [hint_eq]
  rw [intervalIntegral.integral_comp_sub_left f (a + b), add_sub_cancel_right,
    add_sub_cancel_left]
  rfl

/-- A locally Lipschitz future-pointing causal curve of strictly positive Lorentzian arc length
has a future-pointing timelike velocity at some interior parameter. -/
theorem exists_isC0FutureTimelikeVector_of_c0LorentzianLength_pos
    {g : ContinuousNondegenerateMetric I M} {τ_or : C1TimeOrientation g} {γ : ℝ → M} {a b : ℝ}
    (hγ : IsC0FutureCausalCurveOn τ_or γ a b) (hpos : 0 < c0LorentzianLength g γ a b) :
    ∃ t₀ ∈ Ioo a b, MDifferentiableAt 𝓘(ℝ, ℝ) I γ t₀ ∧
      IsC0FutureTimelikeVector τ_or (γ t₀) (TauCeti.Manifold.curveVelocity I γ t₀) := by
  by_contra! hnot
  have hae_zero : ∀ᵐ t ∂(volume.restrict (Ioc a b)),
      Real.sqrt (-g (γ t) (TauCeti.Manifold.curveVelocity I γ t)
        (TauCeti.Manifold.curveVelocity I γ t)) = 0 := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    filter_upwards [ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
      ((isC0FutureCausalCurveOn_iff _ _ _ _).mp hγ).2.2,
      ae_restrict_mem measurableSet_Ioo] with t ⟨hmd, hfc⟩ ht_oo
    have hnot_tl := hnot t ht_oo hmd
    rw [isC0FutureTimelikeVector_iff] at hnot_tl
    rw [isC0FutureCausalVector_iff] at hfc
    have hge : 0 ≤ g (γ t) (TauCeti.Manifold.curveVelocity I γ t)
        (TauCeti.Manifold.curveVelocity I γ t) := by
      by_contra! hlt
      exact hnot_tl ⟨hlt, hfc.2⟩
    have heq0 : g (γ t) (TauCeti.Manifold.curveVelocity I γ t)
        (TauCeti.Manifold.curveVelocity I γ t) = 0 := le_antisymm hfc.1 hge
    simp [heq0]
  have hlen0 : c0LorentzianLength g γ a b = 0 := by
    rw [c0LorentzianLength_def, intervalIntegral.integral_of_le hγ.lt.le,
      integral_eq_zero_of_ae hae_zero]
  linarith

/-- Any locally Lipschitz almost-everywhere future-pointing timelike curve on `[a, b]` has
strictly positive Lorentzian arc length. -/
theorem c0LorentzianLength_pos_of_isC0FutureAETimelikeCurveOn
    [FiniteDimensional ℝ E] [I.Boundaryless] {g : ContinuousNondegenerateMetric I M}
    {τ_or : C1TimeOrientation g} {γ : ℝ → M} {a b : ℝ}
    (hγ : IsC0FutureAETimelikeCurveOn τ_or γ a b) : 0 < c0LorentzianLength g γ a b := by
  let f : ℝ → ℝ := fun t ↦ Real.sqrt (-g (γ t) (TauCeti.Manifold.curveVelocity I γ t)
    (TauCeti.Manifold.curveVelocity I γ t))
  have hint : IntegrableOn f (Ioc a b) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hγ.lt.le).mp
      (intervalIntegrable_sqrt_neg_metric_curveVelocity hγ.isC0FutureCausalCurveOn)
  rw [c0LorentzianLength_def, intervalIntegral.integral_of_le hγ.lt.le,
    setIntegral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _) hint]
  have hae_supp : ∀ᵐ t ∂(volume.restrict (Ioc a b)), t ∈ Function.support f := by
    filter_upwards [ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
      ((isC0FutureAETimelikeCurveOn_iff _ _ _ _).mp hγ).2] with t ht
    exact (Real.sqrt_pos.mpr (neg_pos.mpr ht)).ne'
  have hdiff_null : volume (Ioc a b \ Function.support f) = 0 := by
    rw [ae_restrict_iff' measurableSet_Ioc] at hae_supp
    refine measure_mono_null (fun t ht ↦ fun hnot ↦ ht.2 (hnot ht.1)) (ae_iff.mp hae_supp)
  rw [pos_iff_ne_zero]
  intro hsupp0
  have hle : volume (Ioc a b) ≤ volume (Function.support f ∩ Ioc a b) +
      volume (Ioc a b \ Function.support f) :=
    (measure_mono fun t ht ↦ by by_cases h : t ∈ Function.support f <;> simp [ht, h]).trans
      (measure_union_le _ _)
  rw [hsupp0, hdiff_null, add_zero, Real.volume_Ioc] at hle
  exact absurd hle (not_le.mpr (ENNReal.ofReal_pos.mpr (sub_pos.mpr hγ.lt)))

/-- Any locally Lipschitz uniformly future-pointing timelike curve on `[a, b]` has strictly
positive Lorentzian arc length. -/
theorem c0LorentzianLength_pos_of_isC0FutureTimelikeCurveOn
    [FiniteDimensional ℝ E] [I.Boundaryless] {g : ContinuousNondegenerateMetric I M}
    {τ_or : C1TimeOrientation g} {γ : ℝ → M} {a b : ℝ}
    (hγ : IsC0FutureTimelikeCurveOn τ_or γ a b) : 0 < c0LorentzianLength g γ a b :=
  c0LorentzianLength_pos_of_isC0FutureAETimelikeCurveOn hγ.isC0FutureAETimelikeCurveOn

end LengthFunctional

/-! ### 2. Unit-Riemannian-Speed Reparametrization and Length Preservation -/

section UnitSpeedReparam

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local instance instT2SpaceWithMetricContLength
    {g_R : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)} [T2Space M] :
    T2Space (WithMetric g_R) := (WithMetric.homeomorph g_R).symm.t2Space

local instance instPreconnectedSpaceWithMetricContLength
    {g_R : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    [PreconnectedSpace M] : PreconnectedSpace (WithMetric g_R) :=
  PreconnectedSpace.mk <| by
    rw [← (WithMetric.homeomorph g_R).symm.surjective.range_eq, ← image_univ]
    exact isPreconnected_univ.image _ (WithMetric.homeomorph g_R).symm.continuous.continuousOn

local instance instT3SpaceWithMetricContLength
    {g_R : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)} [T2Space M] :
    T3Space (WithMetric g_R) := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  have : LocallyCompactSpace (WithMetric g_R) :=
    (WithMetric.homeomorph g_R).locallyCompactSpace_iff.mpr this
  infer_instance

omit [FiniteDimensional ℝ E] in
private theorem isLocalLipschitzCurveOn_toWithMetric
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {γ : ℝ → M} {s : Set ℝ} (hγ : TauCeti.Manifold.IsLocalLipschitzCurveOn I γ s) :
    TauCeti.Manifold.IsLocalLipschitzCurveOn I (WithMetric.toWithMetric g_R ∘ γ) s := by
  rw [TauCeti.Manifold.isLocalLipschitzCurveOn_iff] at hγ ⊢
  refine ⟨WithMetric.continuous_toWithMetric.comp_continuousOn hγ.1, fun t₀ ht₀ ↦ ?_⟩
  obtain ⟨u, C, hu, hm, hlip⟩ := hγ.2 t₀ ht₀
  refine ⟨u, C, hu, fun t ht ↦ ?_, fun x hx y hy ↦ ?_⟩
  · rw [Function.comp_apply, extChartAt_source, WithMetric.mem_chartAt_source_iff]
    exact extChartAt_source I (γ t₀) ▸ hm ht
  · simp only [Function.comp_apply, WithMetric.extChartAt_apply]
    exact hlip hx hy

private theorem deriv_dist_le_norm_curveVelocity_withMetric [I.Boundaryless]
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    [T2Space M] [PreconnectedSpace M] (α : ℝ → WithMetric g_R) (a t : ℝ)
    (hα : MDifferentiableAt 𝓘(ℝ, ℝ) I α t)
    (hf : let _ : MetricSpace (WithMetric g_R) :=
        TauCeti.MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      DifferentiableAt ℝ (fun s ↦ dist (α a) (α s)) t) :
    let _ : MetricSpace (WithMetric g_R) :=
      TauCeti.MetricSpace.ofRiemannianMetric I (WithMetric g_R)
    deriv (fun s ↦ dist (α a) (α s)) t ≤ ‖TauCeti.Manifold.curveVelocity I α t‖ := by
  let _ : MetricSpace (WithMetric g_R) :=
    TauCeti.MetricSpace.ofRiemannianMetric I (WithMetric g_R)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set φ : ℝ → E := extChartAt I (α t) ∘ α
  set ψ : E → WithMetric g_R := ⇑(extChartAt I (α t)).symm
  have hφ_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) φ t :=
    (mdifferentiableAt_extChartAt (I := I) (mem_chart_source H (α t))).comp t hα
  set v : E := deriv φ t
  have hψ_at : ContMDiffAt 𝓘(ℝ, E) I 1 ψ (φ t) :=
    (contMDiffWithinAt_extChartAt_symm_target_self (I := I) (n := 1) (α t)).contMDiffAt
      (extChartAt_target_mem_nhds (I := I) (α t))
  have hψ_v : mfderiv 𝓘(ℝ, E) I ψ (φ t) v = TauCeti.Manifold.curveVelocity I α t := by
    have hev : ψ ∘ φ =ᶠ[𝓝 t] α := Filter.eventually_of_mem
      (hα.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (I := I) (α t)))
      fun _ hs ↦ (extChartAt I (α t)).left_inv hs
    rw [← hev.curveVelocity_eq]
    exact ((hψ_at.mdifferentiableAt one_ne_zero).curveVelocity_comp_mfderiv
      hφ_md.differentiableAt.hasDerivAt).symm
  have hnorm_v : ‖mfderiv 𝓘(ℝ, E) I ψ (φ t) v‖ = ‖TauCeti.Manifold.curveVelocity I α t‖ :=
    (by rintro _ _ rfl _ _ rfl; rfl :
      ∀ {p q : WithMetric g_R} (_ : p = q) {u : TangentSpace I p} {w : TangentSpace I q},
        HEq u w → ‖u‖ = ‖w‖)
      ((extChartAt I (α t)).left_inv (mem_extChartAt_source (α t))) (heq_of_eq hψ_v)
  set U : Set E := {z | ContMDiffAt 𝓘(ℝ, E) I 1 ψ z}
  have hU : IsOpen U := TauCeti.isOpen_setOfPred_contMDiffAt (by simp)
  have hcont_v : ContinuousAt (fun z : E ↦ ‖mfderiv 𝓘(ℝ, E) I ψ z v‖) (φ t) :=
    (ContMDiffOn.continuousOn_norm_mfderiv (fun z (hz : z ∈ U) ↦ hz.contMDiffWithinAt)
      le_rfl hU v).continuousAt (hU.mem_nhds hψ_at)
  obtain ⟨r₁, hr₁, hr₁_mem⟩ := Metric.eventually_nhds_iff_ball.mp <| Filter.Eventually.and
    (hU.mem_nhds hψ_at) <| hcont_v.eventually_lt continuousAt_const
      (by rw [hnorm_v]; exact lt_add_of_pos_right _ (half_pos hε))
  obtain ⟨r₂, hr₂, C, hlip_ψ⟩ :=
    TauCeti.IsRiemannianManifold.exists_lipschitzOnWith_of_contMDiffAt hψ_at
  have hcomp : Tendsto (fun h : ℝ ↦ t + h) (𝓝[>] (0 : ℝ)) (𝓝 t) :=
    ((continuous_const_add t).tendsto' 0 t (add_zero t)).mono_left nhdsWithin_le_nhds
  have hv_tend : Tendsto (fun h : ℝ ↦ φ t + h • v) (𝓝[>] (0 : ℝ)) (𝓝 (φ t)) :=
    ((continuous_const.add (continuous_id.smul continuous_const)).tendsto' 0 (φ t)
      (by simp [φ])).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hf.hasDerivAt.tendsto_slope_zero_right ?_
  filter_upwards [hcomp.eventually
    (hα.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (I := I) (α t))),
    hcomp.eventually (hφ_md.differentiableAt.continuousAt.preimage_mem_nhds
      (Metric.ball_mem_nhds (φ t) hr₂)),
    hv_tend.eventually (Metric.ball_mem_nhds (φ t) (lt_min hr₁ hr₂)),
    Metric.tendsto_nhds.mp hφ_md.differentiableAt.hasDerivAt.tendsto_slope_zero_right
      (ε / (2 * (C + 1))) (by positivity), self_mem_nhdsWithin]
    with h hsrc hφh hv_ball hrem (hpos : 0 < h)
  have hed1 : edist (α t) (ψ (φ t + h • v)) ≤
      ENNReal.ofReal (h * (‖TauCeti.Manifold.curveVelocity I α t‖ + ε / 2)) := by
    calc edist (α t) (ψ (φ t + h • v))
        = edist (ψ (φ t)) (ψ (φ t + h • v)) := by
          congr 1; exact ((extChartAt I (α t)).left_inv (mem_extChartAt_source (α t))).symm
      _ ≤ ENNReal.ofReal (h * (‖TauCeti.Manifold.curveVelocity I α t‖ + ε / 2)) := by
        have hseg : segment ℝ (φ t) (φ t + h • v) ⊆ Metric.ball (φ t) r₁ :=
          (convex_ball (φ t) r₁).segment_subset (Metric.mem_ball_self hr₁)
            (Metric.ball_subset_ball (min_le_left _ _) hv_ball)
        refine TauCeti.IsRiemannianManifold.edist_le_of_norm_mfderiv_le
          (fun z hz ↦ (hr₁_mem z (hseg hz)).1) fun z hz ↦ ?_
        have hdiff_v : (φ t + h • v - φ t : E) = h • v := by abel
        rw [(congrArg (mfderiv 𝓘(ℝ, E) I ψ z) hdiff_v).trans
          ((mfderiv 𝓘(ℝ, E) I ψ z).map_smul h v), norm_smul, Real.norm_of_nonneg hpos.le]
        exact mul_le_mul_of_nonneg_left (hr₁_mem z (hseg hz)).2.le hpos.le
  have hed2 : edist (ψ (φ t + h • v)) (α (t + h)) ≤ ENNReal.ofReal (h * (ε / 2)) := by
    rw [← (extChartAt I (α t)).left_inv hsrc]
    refine (hlip_ψ (Metric.ball_subset_ball (min_le_right _ _) hv_ball) hφh).trans ?_
    rw [edist_dist, dist_comm, dist_eq_norm, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul C.coe_nonneg]
    refine ENNReal.ofReal_le_ofReal ?_
    have hrem' : ‖φ (t + h) - φ t - h • v‖ ≤ h * (ε / (2 * (C + 1))) := by
      rw [← smul_inv_smul₀ hpos.ne' (φ (t + h) - φ t), ← smul_sub, norm_smul,
        Real.norm_of_nonneg hpos.le, ← dist_eq_norm]
      exact mul_le_mul_of_nonneg_left hrem.le hpos.le
    rw [show φ (t + h) - (φ t + h • v) = φ (t + h) - φ t - h • v by abel]
    exact ((mul_le_mul_of_nonneg_left hrem' C.coe_nonneg).trans_eq (by
      calc (C : ℝ) * (h * (ε / (2 * (C + 1))))
          = h * (ε / 2) * ((C : ℝ) / (C + 1)) := by field_simp)).trans
      (mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr (by linarith)))
  have hed :=
    (edist_triangle (α t) (ψ (φ t + h • v)) (α (t + h))).trans (add_le_add hed1 hed2)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), edist_dist,
    ENNReal.ofReal_le_ofReal_iff (by positivity), smul_eq_mul, inv_mul_eq_div,
    div_le_iff₀ hpos] at *
  linarith [dist_triangle (α a) (α t) (α (t + h))]

private theorem norm_curveVelocity_le_of_lipschitzOnWith [T2Space M] [PreconnectedSpace M]
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {γ_w : ℝ → WithMetric g_R} {a b t : ℝ} {K : ℝ≥0}
    (hlip : let _ : MetricSpace (WithMetric g_R) :=
        TauCeti.MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      LipschitzOnWith K γ_w (Icc a b))
    (ht : t ∈ Ioo a b) (hmd : MDifferentiableAt 𝓘(ℝ, ℝ) I γ_w t) :
    ‖TauCeti.Manifold.curveVelocity I γ_w t‖ ≤ K := by
  let _ : MetricSpace (WithMetric g_R) :=
    TauCeti.MetricSpace.ofRiemannianMetric I (WithMetric g_R)
  refine le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_
  rcases eq_or_lt_of_le K.coe_nonneg with hK0 | hKpos
  · have hK0' : K = 0 := NNReal.coe_eq_zero.mp hK0.symm
    have hconst : γ_w =ᶠ[𝓝 t] fun _ ↦ γ_w t := by
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
      have hd := hlip ⟨ht.1.le, ht.2.le⟩ hs
      rw [hK0', ENNReal.coe_zero, zero_mul, nonpos_iff_eq_zero, edist_eq_zero] at hd
      exact hd.symm
    rw [hconst.curveVelocity_eq, TauCeti.Manifold.curveVelocity_const, norm_zero]
    linarith [K.coe_nonneg]
  · have hr' : 1 < r / K := (one_lt_div hKpos).mpr hr
    have hrpos : 0 < r := hKpos.trans hr
    have hev := TauCeti.Manifold.eventually_enorm_apply_extChartAt_sub_le (I := I) (γ_w t) hr'
      (F := TangentSpace I (γ_w t))
    have hcomp : Tendsto (fun h : ℝ ↦ γ_w (t + h)) (𝓝[>] (0 : ℝ)) (𝓝 (γ_w t)) :=
      (hmd.continuousAt.tendsto.comp
        ((continuous_const_add t).tendsto' 0 t (add_zero t))).mono_left nhdsWithin_le_nhds
    have hmem : ∀ᶠ h : ℝ in 𝓝[>] 0, t + h ∈ Icc a b := by
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr ht.2)] with h hh
      exact ⟨by linarith [ht.1, hh.1], by linarith [hh.2]⟩
    have hchart : HasDerivAt (extChartAt I (γ_w t) ∘ γ_w)
        (TauCeti.Manifold.curveVelocity I γ_w t) t :=
      TauCeti.Manifold.hasDerivAt_extChartAt_comp_curve
        (TauCeti.Manifold.hasMFDerivAt_curveVelocity hmd)
    let L : E →L[ℝ] TangentSpace I (γ_w t) :=
      (LinearMap.id : E →ₗ[ℝ] TangentSpace I (γ_w t)).toContinuousLinearMap
    have hslope : Tendsto (fun h : ℝ ↦ ‖h⁻¹ • L (extChartAt I (γ_w t) (γ_w (t + h)) -
        extChartAt I (γ_w t) (γ_w t))‖)
        (𝓝[>] 0) (𝓝 ‖L (TauCeti.Manifold.curveVelocity I γ_w t)‖) := by
      have htr : Tendsto (fun h : ℝ ↦ slope (extChartAt I (γ_w t) ∘ γ_w) t (t + h))
          (𝓝[>] 0) (𝓝 (TauCeti.Manifold.curveVelocity I γ_w t)) := by
        refine (hasDerivAt_iff_tendsto_slope.mp hchart).comp ?_
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ((continuous_const_add t).tendsto' 0 t (add_zero t) |>.mono_left nhdsWithin_le_nhds)
          (eventually_nhdsWithin_of_forall fun h (hh : 0 < h) ↦ ?_)
        simp only [mem_compl_iff, mem_singleton_iff]
        linarith
      have hL := (L.continuous.continuousAt.tendsto.comp htr).norm
      simpa only [Function.comp_apply, slope_def_module, add_sub_cancel_left, L.map_smul] using hL
    have hslope' : Tendsto (fun h : ℝ ↦ ‖h⁻¹ • L (extChartAt I (γ_w t) (γ_w (t + h)) -
        extChartAt I (γ_w t) (γ_w t))‖)
        (𝓝[>] 0) (𝓝 ‖TauCeti.Manifold.curveVelocity I γ_w t‖) := hslope
    refine le_of_tendsto hslope' ?_
    filter_upwards [hcomp.eventually hev, hmem, self_mem_nhdsWithin] with h hh hth (hpos : 0 < h)
    have hbound : ‖L (extChartAt I (γ_w t) (γ_w (t + h)) -
        extChartAt I (γ_w t) (γ_w t))‖ₑ ≤
        ENNReal.ofReal (r / K) * ‖ContinuousLinearMap.id ℝ (TangentSpace I (γ_w t))‖ₑ *
          edist (γ_w t) (γ_w (t + h)) :=
      hh (ContinuousLinearMap.id ℝ (TangentSpace I (γ_w t)))
    have hdist : edist (γ_w t) (γ_w (t + h)) ≤ (K : ℝ≥0∞) * ENNReal.ofReal h := by
      refine (hlip ⟨ht.1.le, ht.2.le⟩ hth).trans ?_
      rw [edist_dist, Real.dist_eq, show t - (t + h) = -h by ring, abs_neg, abs_of_pos hpos]
    have hid_le : ‖ContinuousLinearMap.id ℝ (TangentSpace I (γ_w t))‖ₑ ≤ 1 := by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_one.mpr ContinuousLinearMap.norm_id_le
    have hle : ‖L (extChartAt I (γ_w t) (γ_w (t + h)) -
        extChartAt I (γ_w t) (γ_w t))‖ₑ ≤ ENNReal.ofReal (r * h) := by
      have h1 : ‖L (extChartAt I (γ_w t) (γ_w (t + h)) -
            extChartAt I (γ_w t) (γ_w t))‖ₑ ≤
          ENNReal.ofReal (r / K) * 1 * ((K : ℝ≥0∞) * ENNReal.ofReal h) := by
        calc ‖L (extChartAt I (γ_w t) (γ_w (t + h)) -
              extChartAt I (γ_w t) (γ_w t))‖ₑ
            ≤ ENNReal.ofReal (r / K) *
                ‖ContinuousLinearMap.id ℝ (TangentSpace I (γ_w t))‖ₑ *
                edist (γ_w t) (γ_w (t + h)) := hbound
          _ ≤ ENNReal.ofReal (r / K) * 1 * ((K : ℝ≥0∞) * ENNReal.ofReal h) := by gcongr
      refine h1.trans_eq ?_
      rw [mul_one, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← mul_assoc, div_mul_cancel₀ _ hKpos.ne']
    have hle' : ‖L (extChartAt I (γ_w t) (γ_w (t + h)) -
        extChartAt I (γ_w t) (γ_w t))‖ ≤ r * h := by
      rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (mul_pos hrpos hpos).le] at hle
      exact hle
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
    calc h⁻¹ * ‖L (extChartAt I (γ_w t) (γ_w (t + h)) -
          extChartAt I (γ_w t) (γ_w t))‖
        ≤ h⁻¹ * (r * h) := mul_le_mul_of_nonneg_left hle' (inv_nonneg.mpr hpos.le)
      _ = r := by field_simp [hpos.ne']

private theorem norm_curveVelocity_toWithMetric_eq
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (γ : ℝ → M) (t : ℝ) :
    ‖TauCeti.Manifold.curveVelocity I (WithMetric.toWithMetric g_R ∘ γ) t‖ =
      Real.sqrt (1 * g_R.inner (γ t) (TauCeti.Manifold.curveVelocity I γ t)
        (TauCeti.Manifold.curveVelocity I γ t)) := by
  let γ_w : ℝ → WithMetric g_R := WithMetric.toWithMetric g_R ∘ γ
  have hmd_iff : MDifferentiableAt 𝓘(ℝ, ℝ) I γ_w t ↔ MDifferentiableAt 𝓘(ℝ, ℝ) I γ t := by
    refine ⟨fun h ↦ ?_, fun h ↦
      (WithMetric.hasMFDerivAt_toWithMetric (γ t)).mdifferentiableAt.comp t h⟩
    have hcomp : WithMetric.ofWithMetric ∘ γ_w = γ := funext fun _ ↦ rfl
    rw [← hcomp]
    exact (WithMetric.hasMFDerivAt_ofWithMetric (γ_w t)).mdifferentiableAt.comp t h
  by_cases hmd : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t
  · have hmd_w : MDifferentiableAt 𝓘(ℝ, ℝ) I γ_w t := hmd_iff.mpr hmd
    have hv : TauCeti.Manifold.curveVelocity I γ_w t =
        mfderiv I I (WithMetric.toWithMetric g_R) (γ t)
          (TauCeti.Manifold.curveVelocity I γ t) := by
      rw [TauCeti.Manifold.curveVelocity_apply, TauCeti.Manifold.curveVelocity_apply,
        mfderiv_comp t (WithMetric.hasMFDerivAt_toWithMetric (γ t)).mdifferentiableAt hmd]
      rfl
    have hv_of : mfderiv I I WithMetric.ofWithMetric (γ_w t)
        (TauCeti.Manifold.curveVelocity I γ_w t) = TauCeti.Manifold.curveVelocity I γ t := by
      rw [hv]
      exact WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric (γ t) _
    rw [norm_eq_sqrt_real_inner, WithMetric.inner_def, hv_of, one_mul]; rfl
  · have hv1 : TauCeti.Manifold.curveVelocity I γ_w t = 0 := by
      rw [TauCeti.Manifold.curveVelocity_apply,
        mfderiv_zero_of_not_mdifferentiableAt (hmd_iff.not.mpr hmd)]
      rfl
    have hv2 : TauCeti.Manifold.curveVelocity I γ t = 0 := by
      rw [TauCeti.Manifold.curveVelocity_apply, mfderiv_zero_of_not_mdifferentiableAt hmd]; rfl
    rw [hv1, hv2]; simp

private theorem intervalIntegrable_norm_curveVelocity [I.Boundaryless]
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {γ : ℝ → M} {a b : ℝ} (hγ : TauCeti.Manifold.IsLocalLipschitzCurveOn I γ (Icc a b))
    (hab : a ≤ b) :
    IntervalIntegrable (fun t ↦ ‖TauCeti.Manifold.curveVelocity I
      (WithMetric.toWithMetric g_R ∘ γ) t‖) volume a b := by
  simp_rw [norm_curveVelocity_toWithMetric_eq g_R γ]
  exact intervalIntegrable_sqrt_smul_bilin_curveVelocity_of_lip (I := I) (fun x ↦ g_R.inner x)
    g_R.contMDiff.continuous 1 hab hγ

private theorem dist_withMetric_le_integral_norm_curveVelocity [T2Space M] [PreconnectedSpace M]
    [I.Boundaryless] (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {γ : ℝ → M} {a b x y : ℝ} (hγ : TauCeti.Manifold.IsLocalLipschitzCurveOn I γ (Icc a b))
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≤ y) :
    let _ : MetricSpace (WithMetric g_R) :=
      TauCeti.MetricSpace.ofRiemannianMetric I (WithMetric g_R)
    dist (WithMetric.toWithMetric g_R (γ x)) (WithMetric.toWithMetric g_R (γ y)) ≤
      ∫ r in x..y, ‖TauCeti.Manifold.curveVelocity I (WithMetric.toWithMetric g_R ∘ γ) r‖ := by
  let _ : MetricSpace (WithMetric g_R) :=
    TauCeti.MetricSpace.ofRiemannianMetric I (WithMetric g_R)
  obtain ⟨K, hlip⟩ := hγ.lipschitzOnWith_withMetric g_R
  set γ_w : ℝ → WithMetric g_R := WithMetric.toWithMetric g_R ∘ γ
  have hγw : TauCeti.Manifold.IsLocalLipschitzCurveOn I γ_w (Icc a b) :=
    isLocalLipschitzCurveOn_toWithMetric g_R hγ
  set φ : ℝ → ℝ := fun s ↦ dist (γ_w x) (γ_w s)
  have hφ_lip : LipschitzOnWith K φ (Icc x y) := by
    intro s hs t ht
    rw [edist_dist, edist_dist, Real.dist_eq]
    have hsub : |dist (γ_w x) (γ_w s) - dist (γ_w x) (γ_w t)| ≤ dist (γ_w s) (γ_w t) := by
      simpa only [dist_comm (γ_w x)] using abs_dist_sub_le (γ_w s) (γ_w t) (γ_w x)
    refine (ENNReal.ofReal_le_ofReal hsub).trans ?_
    rw [← edist_dist, ← edist_dist]
    exact show edist (γ_w s) (γ_w t) ≤ K * edist s t from
      hlip (Icc_subset_Icc hx.1 hy.2 hs) (Icc_subset_Icc hx.1 hy.2 ht)
  have hφ_ac : AbsolutelyContinuousOnInterval φ x y := by
    rw [← uIcc_of_le hxy] at hφ_lip
    exact hφ_lip.absolutelyContinuousOnInterval
  have hftc : ∫ r in x..y, deriv φ r = φ y - φ x := hφ_ac.integral_deriv_eq_sub
  have hint_deriv : IntervalIntegrable (deriv φ) volume x y := hφ_ac.intervalIntegrable_deriv
  have hint_vel : IntervalIntegrable (fun r ↦ ‖TauCeti.Manifold.curveVelocity I γ_w r‖)
      volume x y :=
    (intervalIntegrable_norm_curveVelocity g_R hγ (hx.1.trans hx.2)).mono_set (uIcc_subset_uIcc
      (by rwa [uIcc_of_le (hx.1.trans hx.2)] : x ∈ uIcc a b)
      (by rwa [uIcc_of_le (hx.1.trans hx.2)] : y ∈ uIcc a b))
  have hae_le : ∀ᵐ r ∂(volume.restrict (Ioc x y)),
      deriv φ r ≤ ‖TauCeti.Manifold.curveVelocity I γ_w r‖ := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    have hae_diff : ∀ᵐ r ∂(volume.restrict (Ioo x y)), DifferentiableAt ℝ φ r := by
      rw [ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [hφ_ac.ae_differentiableAt] with r hr hmem
      exact hr (Icc_subset_uIcc (Ioo_subset_Icc_self hmem))
    filter_upwards [ae_mono (Measure.restrict_mono (Ioo_subset_Icc_self.trans
      (Icc_subset_Icc hx.1 hy.2)) le_rfl) hγw.ae_mdifferentiableAt_Icc,
      hae_diff] with r hmd hdiff
    exact deriv_dist_le_norm_curveVelocity_withMetric g_R γ_w x r hmd hdiff
  calc dist (γ_w x) (γ_w y) = φ y - φ x := by simp [φ]
    _ = ∫ r in x..y, deriv φ r := hftc.symm
    _ = ∫ r in Ioc x y, deriv φ r := intervalIntegral.integral_of_le hxy
    _ ≤ ∫ r in Ioc x y, ‖TauCeti.Manifold.curveVelocity I γ_w r‖ :=
        setIntegral_mono_ae_restrict
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).mp hint_deriv)
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).mp hint_vel) hae_le
    _ = ∫ r in x..y, ‖TauCeti.Manifold.curveVelocity I γ_w r‖ :=
        (intervalIntegral.integral_of_le hxy).symm

private theorem pathELength_eq_ofReal_sub_of_unitSpeed_ae
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {γ : ℝ → M} {a b s t : ℝ} (has : a ≤ s) (htb : t ≤ b)
    (hunit : ∀ᵐ r ∂(volume.restrict (Icc a b)),
      MDifferentiableAt 𝓘(ℝ, ℝ) I (WithMetric.toWithMetric g_R ∘ γ) r ∧
        ‖TauCeti.Manifold.curveVelocity I (WithMetric.toWithMetric g_R ∘ γ) r‖ = 1) :
    Manifold.pathELength I (WithMetric.toWithMetric g_R ∘ γ) s t = ENNReal.ofReal (t - s) := by
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc]
  have hae : ∀ᵐ r ∂(volume.restrict (Icc s t)),
      ‖mfderiv 𝓘(ℝ, ℝ) I (WithMetric.toWithMetric g_R ∘ γ) r 1‖ₑ = (1 : ℝ≥0∞) := by
    filter_upwards [ae_mono (Measure.restrict_mono (Icc_subset_Icc has htb) le_rfl) hunit]
      with r ⟨_, hr1⟩
    rw [← ofReal_norm]
    have h1 : ‖mfderiv 𝓘(ℝ, ℝ) I (WithMetric.toWithMetric g_R ∘ γ) r 1‖ =
        ‖TauCeti.Manifold.curveVelocity I (WithMetric.toWithMetric g_R ∘ γ) r‖ := by
      simp only [TauCeti.Manifold.curveVelocity_apply]; rfl
    rw [h1, hr1, ENNReal.ofReal_one]
  rw [lintegral_congr_ae hae, lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc,
    one_mul]

private theorem exists_unitSpeed_reparam_of_isLocalLipschitzCurveOn [T2Space M]
    [PreconnectedSpace M] [I.Boundaryless]
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {γ : ℝ → M} {a b : ℝ} (hab : a < b)
    (hγ : TauCeti.Manifold.IsLocalLipschitzCurveOn I γ (Icc a b))
    (P : ℝ → Prop) (hP : ∀ᵐ t ∂(volume.restrict (Icc a b)), P t)
    (hne : ∀ᵐ t ∂(volume.restrict (Icc a b)),
      MDifferentiableAt 𝓘(ℝ, ℝ) I γ t ∧ TauCeti.Manifold.curveVelocity I γ t ≠ 0) :
    ∃ (γ' : ℝ → M) (L : ℝ) (φ : ℝ → ℝ) (ℓ : ℝ → ℝ) (K : ℝ≥0),
      0 < L ∧ StrictMonoOn φ (Icc 0 L) ∧ ContinuousOn φ (Icc 0 L) ∧
      φ 0 = a ∧ φ L = b ∧ EqOn γ' (γ ∘ φ) (Icc 0 L) ∧
      StrictMonoOn ℓ (Icc a b) ∧ LipschitzOnWith K ℓ (Icc a b) ∧
      (∀ t ∈ Icc a b, ℓ t ∈ Icc 0 L ∧ φ (ℓ t) = t) ∧
      (∀ s ∈ Icc 0 L, φ s ∈ Icc a b ∧ ℓ (φ s) = s) ∧
      (let _ : MetricSpace (WithMetric g_R) :=
          TauCeti.MetricSpace.ofRiemannianMetric I (WithMetric g_R);
        LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ γ') (Icc 0 L)) ∧
      (∀ᵐ t ∂(volume.restrict (Icc a b)),
        MDifferentiableAt 𝓘(ℝ, ℝ) I γ t ∧
        HasDerivAt ℓ ‖TauCeti.Manifold.curveVelocity I (WithMetric.toWithMetric g_R ∘ γ) t‖ t ∧
        0 < ‖TauCeti.Manifold.curveVelocity I (WithMetric.toWithMetric g_R ∘ γ) t‖) ∧
      (∀ᵐ s ∂(volume.restrict (Icc 0 L)),
        MDifferentiableAt 𝓘(ℝ, ℝ) I γ' s ∧
        MDifferentiableAt 𝓘(ℝ, ℝ) I γ (φ s) ∧ P (φ s) ∧
        0 < ‖TauCeti.Manifold.curveVelocity I (WithMetric.toWithMetric g_R ∘ γ) (φ s)‖ ∧
        ((K : ℝ) + 1)⁻¹ ≤
          ‖TauCeti.Manifold.curveVelocity I (WithMetric.toWithMetric g_R ∘ γ) (φ s)‖⁻¹ ∧
        TauCeti.Manifold.curveVelocity I γ' s =
          ‖TauCeti.Manifold.curveVelocity I (WithMetric.toWithMetric g_R ∘ γ) (φ s)‖⁻¹ •
            TauCeti.Manifold.curveVelocity I γ (φ s) ∧
        MDifferentiableAt 𝓘(ℝ, ℝ) I (WithMetric.toWithMetric g_R ∘ γ') s ∧
        ‖TauCeti.Manifold.curveVelocity I (WithMetric.toWithMetric g_R ∘ γ') s‖ = 1) := by
  let _ : MetricSpace (WithMetric g_R) :=
    TauCeti.MetricSpace.ofRiemannianMetric I (WithMetric g_R)
  set γ_w : ℝ → WithMetric g_R := WithMetric.toWithMetric g_R ∘ γ
  have hγw : TauCeti.Manifold.IsLocalLipschitzCurveOn I γ_w (Icc a b) :=
    isLocalLipschitzCurveOn_toWithMetric g_R hγ
  set v : ℝ → ℝ := fun r ↦ ‖TauCeti.Manifold.curveVelocity I γ_w r‖
  have hint_ab : IntervalIntegrable v volume a b :=
    intervalIntegrable_norm_curveVelocity g_R hγ hab.le
  have hv_nonneg : ∀ r, 0 ≤ v r := fun r ↦ norm_nonneg _
  have hv_pos : ∀ᵐ r ∂(volume.restrict (Icc a b)), 0 < v r := by
    filter_upwards [hne] with r ⟨hmd, hne0⟩
    rw [norm_pos_iff]; intro hzero; apply hne0
    have hto_md : MDifferentiableAt I I (WithMetric.toWithMetric g_R) (γ r) :=
      (WithMetric.hasMFDerivAt_toWithMetric (γ r)).mdifferentiableAt
    have hm := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := I) (I'' := I) r hto_md hmd
    have hcomp_v : TauCeti.Manifold.curveVelocity I γ_w r =
        (mfderiv I I (WithMetric.toWithMetric g_R) (γ r))
          (TauCeti.Manifold.curveVelocity I γ r) := by
      rw [TauCeti.Manifold.curveVelocity_apply, TauCeti.Manifold.curveVelocity_apply, hm]; rfl
    rw [WithMetric.mfderiv_toWithMetric_apply] at hcomp_v
    change TauCeti.Manifold.curveVelocity I γ r = 0
    rw [← hcomp_v, hzero]; rfl
  set ℓ : ℝ → ℝ := fun t ↦ ∫ r in a..t, v r
  set L : ℝ := ℓ b
  have hint_sub : ∀ {x y : ℝ}, x ∈ Icc a b → y ∈ Icc a b → IntervalIntegrable v volume x y :=
    fun hx hy ↦ hint_ab.mono_set
      (uIcc_subset_uIcc (uIcc_of_le hab.le ▸ hx) (uIcc_of_le hab.le ▸ hy))
  have hℓ_sub : ∀ {x y : ℝ}, x ∈ Icc a b → y ∈ Icc a b → ℓ y - ℓ x = ∫ r in x..y, v r := by
    intro x y hx hy
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hint_sub (left_mem_Icc.mpr hab.le) hx) (hint_sub hx hy)
    dsimp only [ℓ]; linarith
  have hℓ_strictMono : StrictMonoOn ℓ (Icc a b) := by
    intro x hx y hy hxy
    rw [← sub_pos, hℓ_sub hx hy, intervalIntegral.integral_of_le hxy.le,
      setIntegral_pos_iff_support_of_nonneg_ae
        (Eventually.of_forall hv_nonneg) (hint_sub hx hy).1]
    have hsub_occ : Ioc x y ⊆ Icc a b := Ioc_subset_Icc_self.trans (Icc_subset_Icc hx.1 hy.2)
    have hae_pos : ∀ᵐ r ∂(volume.restrict (Ioc x y)), r ∈ Function.support v := by
      filter_upwards [ae_mono (Measure.restrict_mono hsub_occ le_rfl) hv_pos] with r hr
      exact hr.ne'
    have hdiff_null : volume (Ioc x y \ Function.support v) = 0 := by
      rw [ae_restrict_iff' measurableSet_Ioc] at hae_pos
      refine measure_mono_null (fun _ hr ↦ fun hnot ↦ hr.2 (hnot hr.1)) (ae_iff.mp hae_pos)
    rw [pos_iff_ne_zero]; intro hsupp0
    have hle1 : volume (Ioc x y) ≤ volume (Function.support v ∩ Ioc x y) +
        volume (Ioc x y \ Function.support v) :=
      (measure_mono fun r hr ↦ by by_cases h : r ∈ Function.support v <;> simp [hr, h]).trans
        (measure_union_le _ _)
    rw [hsupp0, hdiff_null, add_zero, Real.volume_Ioc] at hle1
    exact absurd hle1 (not_le.mpr (ENNReal.ofReal_pos.mpr (sub_pos.mpr hxy)))
  have hℓ_mono : MonotoneOn ℓ (Icc a b) := hℓ_strictMono.monotoneOn
  obtain ⟨K, hlip_w⟩ := hγ.lipschitzOnWith_withMetric g_R
  have hℓ_lip : LipschitzOnWith K ℓ (Icc a b) := by
    intro x hx y hy
    wlog hxy : x ≤ y generalizing x y
    · rw [edist_comm (ℓ x) (ℓ y), edist_comm x y]; exact this hy hx (le_of_not_ge hxy)
    rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq,
      show |x - y| = y - x by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)],
      show |ℓ x - ℓ y| = ℓ y - ℓ x by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hℓ_mono hx hy hxy))],
      hℓ_sub hx hy, intervalIntegral.integral_of_le hxy, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul K.coe_nonneg]
    refine ENNReal.ofReal_le_ofReal ?_
    have hae_le : ∀ᵐ r ∂(volume.restrict (Ioc x y)), v r ≤ K := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      filter_upwards [ae_mono (Measure.restrict_mono (Ioo_subset_Icc_self.trans
        (Icc_subset_Icc hx.1 hy.2)) le_rfl) hγw.ae_mdifferentiableAt_Icc,
        ae_restrict_mem measurableSet_Ioo] with r hmd hr
      exact norm_curveVelocity_le_of_lipschitzOnWith g_R hlip_w
        ⟨hx.1.trans_lt hr.1, hr.2.trans_le hy.2⟩ hmd
    calc ∫ r in Ioc x y, v r
        ≤ ∫ r in Ioc x y, (K : ℝ) :=
          setIntegral_mono_ae_restrict (hint_sub hx hy).1 (integrableOn_const (by simp)) hae_le
      _ = K * (y - x) := by simp [max_eq_left (sub_nonneg.mpr hxy), mul_comm]
  have hℓa : ℓ a = 0 := intervalIntegral.integral_same
  have hL_pos : 0 < L :=
    hℓa ▸ hℓ_strictMono (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab
  have hℓ_cont : ContinuousOn ℓ (Icc a b) := hℓ_lip.continuousOn
  have hℓ_image : ℓ '' Icc a b = Icc 0 L := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨hℓa ▸ hℓ_mono (left_mem_Icc.mpr hab.le) ht ht.1,
        hℓ_mono ht (right_mem_Icc.mpr hab.le) ht.2⟩
    · intro s hs; exact intermediate_value_Icc hab.le hℓ_cont (hℓa ▸ hs)
  let φ : ℝ → ℝ := fun s ↦ if hs : s ∈ Icc 0 L then
    Classical.choose (hℓ_image.symm.subset hs) else if s < 0 then a else b
  have hφ_mem : ∀ {s : ℝ}, s ∈ Icc 0 L → φ s ∈ Icc a b := fun {s} hs ↦ by
    dsimp only [φ]; split_ifs; exact (Classical.choose_spec (hℓ_image.symm.subset hs)).1
  have hℓφ : ∀ {s : ℝ}, s ∈ Icc 0 L → ℓ (φ s) = s := fun {s} hs ↦ by
    dsimp only [φ]; split_ifs; exact (Classical.choose_spec (hℓ_image.symm.subset hs)).2
  have hφℓ : ∀ {t : ℝ}, t ∈ Icc a b → φ (ℓ t) = t := fun {t} ht ↦
    hℓ_strictMono.injOn (hφ_mem (hℓ_image ▸ mem_image_of_mem ℓ ht)) ht
      (hℓφ (hℓ_image ▸ mem_image_of_mem ℓ ht))
  have hφ_mono : StrictMonoOn φ (Icc 0 L) := fun s₁ hs₁ s₂ hs₂ h12 ↦ by
    by_contra! hle
    have hle' := hℓ_mono (hφ_mem hs₂) (hφ_mem hs₁) hle
    rw [hℓφ hs₁, hℓφ hs₂] at hle'; linarith
  have hφ0 : φ 0 = a := by rw [← hℓa]; exact hφℓ (left_mem_Icc.mpr hab.le)
  have hφL : φ L = b := hφℓ (right_mem_Icc.mpr hab.le)
  have hφ_cont : ContinuousOn φ (Icc 0 L) := by
    intro s hs
    refine Metric.continuousWithinAt_iff.mpr fun ε hε ↦ ?_
    set t := φ s; have ht : t ∈ Icc a b := hφ_mem hs
    have hbelow : ∃ δ₁ > 0, ∀ s' ∈ Icc 0 L, s - δ₁ < s' → t - ε < φ s' := by
      rcases lt_or_ge a (t - ε) with hta | hta
      · have hmem_l : t - ε ∈ Icc a b := ⟨hta.le, (sub_lt_self t hε).le.trans ht.2⟩
        refine ⟨s - ℓ (t - ε), sub_pos.mpr ?_, fun s' hs' hs'gt ↦ ?_⟩
        · rw [← hℓφ hs]; exact hℓ_strictMono hmem_l ht (sub_lt_self t hε)
        · by_contra! hle
          have := hℓ_mono (hφ_mem hs') hmem_l hle; rw [hℓφ hs'] at this; linarith
      · rcases eq_or_lt_of_le hs.1 with hs0 | hspos
        · refine ⟨1, one_pos, fun s' hs' _ ↦ ?_⟩
          have hφ_s : t = a := by dsimp only [t]; rw [← hs0, hφ0]
          exact (by linarith : t - ε < a).trans_le (hφ_mem hs').1
        · refine ⟨s, hspos, fun s' hs' hs'gt ↦ ?_⟩
          have hφ_gt : a < φ s' := hφ0 ▸ hφ_mono (left_mem_Icc.mpr hL_pos.le) hs' (by linarith)
          linarith
    have habove : ∃ δ₂ > 0, ∀ s' ∈ Icc 0 L, s' < s + δ₂ → φ s' < t + ε := by
      rcases lt_or_ge (t + ε) b with htb | htb
      · have hmem_r : t + ε ∈ Icc a b := ⟨ht.1.trans (lt_add_of_pos_right t hε).le, htb.le⟩
        refine ⟨ℓ (t + ε) - s, sub_pos.mpr ?_, fun s' hs' hs'lt ↦ ?_⟩
        · rw [← hℓφ hs]; exact hℓ_strictMono ht hmem_r (lt_add_of_pos_right t hε)
        · by_contra! hle
          have := hℓ_mono hmem_r (hφ_mem hs') hle; rw [hℓφ hs'] at this; linarith
      · rcases eq_or_lt_of_le hs.2 with hsL | hslt
        · refine ⟨1, one_pos, fun s' hs' _ ↦ ?_⟩
          have hφ_s : t = b := by dsimp only [t]; rw [hsL, hφL]
          exact (hφ_mem hs').2.trans_lt (by linarith)
        · refine ⟨L - s, sub_pos.mpr hslt, fun s' hs' hs'lt ↦ ?_⟩
          have hφ_lt : φ s' < b := hφL ▸ hφ_mono hs' (right_mem_Icc.mpr hL_pos.le) (by linarith)
          linarith
    obtain ⟨δ₁, hδ₁, h1⟩ := hbelow; obtain ⟨δ₂, hδ₂, h2⟩ := habove
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s' hs' hdist ↦ ?_⟩
    rw [Real.dist_eq, abs_lt] at hdist ⊢
    exact ⟨by linarith [h1 s' hs' (by linarith [min_le_left δ₁ δ₂])],
      by linarith [h2 s' hs' (by linarith [min_le_right δ₁ δ₂])]⟩
  set γ₀ : ℝ → M := γ ∘ φ
  have hγ₀_lip : LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ γ₀) (Icc 0 L) := by
    intro s₁ hs₁ s₂ hs₂
    wlog h12 : s₁ ≤ s₂ generalizing s₁ s₂
    · rw [edist_comm ((WithMetric.toWithMetric g_R ∘ γ₀) s₁), edist_comm s₁ s₂]
      exact this hs₂ hs₁ (le_of_not_ge h12)
    rw [edist_dist, edist_dist, Real.dist_eq,
      show |s₁ - s₂| = s₂ - s₁ by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h12)],
      ENNReal.coe_one, one_mul]
    refine ENNReal.ofReal_le_ofReal ?_
    calc dist (γ_w (φ s₁)) (γ_w (φ s₂))
        ≤ ∫ r in φ s₁..φ s₂, v r :=
          dist_withMetric_le_integral_norm_curveVelocity g_R hγ (hφ_mem hs₁) (hφ_mem hs₂)
            (hφ_mono.monotoneOn hs₁ hs₂ h12)
      _ = ℓ (φ s₂) - ℓ (φ s₁) := (hℓ_sub (hφ_mem hs₁) (hφ_mem hs₂)).symm
      _ = s₂ - s₁ := by rw [hℓφ hs₁, hℓφ hs₂]
  have hγ₀_loclip : TauCeti.Manifold.IsLocalLipschitzCurveOn I γ₀ (Icc 0 L) :=
    TauCeti.Manifold.IsLocalLipschitzCurveOn.of_lipschitzOnWith_withMetric g_R hγ₀_lip
  have hγ₀_w_loclip :
      TauCeti.Manifold.IsLocalLipschitzCurveOn I (WithMetric.toWithMetric g_R ∘ γ₀) (Icc 0 L) :=
    isLocalLipschitzCurveOn_toWithMetric g_R hγ₀_loclip
  have hae_deriv_ℓ : ∀ᵐ t ∂(volume.restrict (Icc a b)), HasDerivAt ℓ (v t) t := by
    have hftc := hint_ab.ae_hasDerivAt_integral
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hftc] with t ht htmem
    exact ht ((uIcc_of_le hab.le).symm ▸ htmem) a
      ((uIcc_of_le hab.le).symm ▸ left_mem_Icc.mpr hab.le)
  have hae_t : ∀ᵐ t ∂(volume.restrict (Icc a b)),
      MDifferentiableAt 𝓘(ℝ, ℝ) I γ t ∧ HasDerivAt ℓ (v t) t ∧ 0 < v t := by
    filter_upwards [hne, hae_deriv_ℓ, hv_pos] with t ⟨h1, _⟩ h2 h3
    exact ⟨h1, h2, h3⟩
  let Z₀ : Set ℝ := {t ∈ Icc a b | ¬ (MDifferentiableAt 𝓘(ℝ, ℝ) I γ t ∧
      TauCeti.Manifold.curveVelocity I γ t ≠ 0 ∧ HasDerivAt ℓ (v t) t ∧ 0 < v t ∧ P t)}
  have hZ₀_null : volume Z₀ = 0 := by
    have hae_good : ∀ᵐ t ∂(volume.restrict (Icc a b)),
        MDifferentiableAt 𝓘(ℝ, ℝ) I γ t ∧ TauCeti.Manifold.curveVelocity I γ t ≠ 0 ∧
        HasDerivAt ℓ (v t) t ∧ 0 < v t ∧ P t := by
      filter_upwards [hne, hae_deriv_ℓ, hv_pos, hP] with t ⟨h1, h2⟩ h3 h4 h5
      exact ⟨h1, h2, h3, h4, h5⟩
    rw [ae_restrict_iff' measurableSet_Icc] at hae_good
    exact measure_mono_null (fun t (ht : t ∈ Z₀) ↦ fun hnot ↦ ht.2 (hnot ht.1))
      (ae_iff.mp hae_good)
  have hℓ_Z₀_null : volume (ℓ '' Z₀) = 0 :=
    (hℓ_lip.mono (fun _ (ht : _ ∈ Z₀) ↦ ht.1)).addHaar_image_eq_zero volume volume le_rfl
      hZ₀_null
  have hae_s : ∀ᵐ s ∂(volume.restrict (Icc 0 L)),
      MDifferentiableAt 𝓘(ℝ, ℝ) I γ₀ s ∧
      MDifferentiableAt 𝓘(ℝ, ℝ) I γ (φ s) ∧ P (φ s) ∧ 0 < v (φ s) ∧
      ((K : ℝ) + 1)⁻¹ ≤ (v (φ s))⁻¹ ∧
      TauCeti.Manifold.curveVelocity I γ₀ s =
        (v (φ s))⁻¹ • TauCeti.Manifold.curveVelocity I γ (φ s) ∧
      MDifferentiableAt 𝓘(ℝ, ℝ) I (WithMetric.toWithMetric g_R ∘ γ₀) s ∧
      ‖TauCeti.Manifold.curveVelocity I (WithMetric.toWithMetric g_R ∘ γ₀) s‖ = 1 := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    have hae_notZ : ∀ᵐ s ∂(volume.restrict (Ioo 0 L)), s ∉ ℓ '' Z₀ :=
      ae_mono Measure.restrict_le_self (compl_mem_ae_iff.mpr hℓ_Z₀_null)
    filter_upwards [ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
        hγ₀_loclip.ae_mdifferentiableAt_Icc,
      ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
        hγ₀_w_loclip.ae_mdifferentiableAt_Icc,
      ae_restrict_mem measurableSet_Ioo, hae_notZ]
      with s hmd_γ₀ hmd_γ₀w hs_oo hs_notZ
    have hs_cc : s ∈ Icc 0 L := Ioo_subset_Icc_self hs_oo
    have hnotZ : φ s ∉ Z₀ := fun hmem ↦ hs_notZ ⟨φ s, hmem, hℓφ hs_cc⟩
    have hgood : MDifferentiableAt 𝓘(ℝ, ℝ) I γ (φ s) ∧
        TauCeti.Manifold.curveVelocity I γ (φ s) ≠ 0 ∧
        HasDerivAt ℓ (v (φ s)) (φ s) ∧ 0 < v (φ s) ∧ P (φ s) := by
      by_contra hbad; exact hnotZ ⟨hφ_mem hs_cc, hbad⟩
    obtain ⟨hmd_γ, _, hℓ_deriv, hv_s_pos, hP_s⟩ := hgood
    have hφ_contAt : ContinuousAt φ s := hφ_cont.continuousAt (Icc_mem_nhds hs_oo.1 hs_oo.2)
    have hinv : ∀ᶠ y in 𝓝 s, ℓ (φ y) = y :=
      Filter.eventually_of_mem (Icc_mem_nhds hs_oo.1 hs_oo.2) fun _ hy ↦ hℓφ hy
    have hφ_deriv : HasDerivAt φ (v (φ s))⁻¹ s :=
      hℓ_deriv.of_local_left_inverse hφ_contAt hv_s_pos.ne' hinv
    have hvel_eq : TauCeti.Manifold.curveVelocity I γ₀ s =
        (v (φ s))⁻¹ • TauCeti.Manifold.curveVelocity I γ (φ s) :=
      TauCeti.Manifold.curveVelocity_comp hφ_deriv hmd_γ
    have hmd_γw : MDifferentiableAt 𝓘(ℝ, ℝ) I γ_w (φ s) :=
      (WithMetric.hasMFDerivAt_toWithMetric (γ (φ s))).mdifferentiableAt.comp (φ s) hmd_γ
    have hvel_w : TauCeti.Manifold.curveVelocity I (WithMetric.toWithMetric g_R ∘ γ₀) s =
        (v (φ s))⁻¹ • TauCeti.Manifold.curveVelocity I γ_w (φ s) :=
      TauCeti.Manifold.curveVelocity_comp (γ := γ_w) hφ_deriv hmd_γw
    have hφs_oo : φ s ∈ Ioo a b :=
      ⟨hφ0 ▸ hφ_mono (left_mem_Icc.mpr hL_pos.le) hs_cc hs_oo.1,
       hφL ▸ hφ_mono hs_cc (right_mem_Icc.mpr hL_pos.le) hs_oo.2⟩
    have hv_le : v (φ s) ≤ K :=
      norm_curveVelocity_le_of_lipschitzOnWith g_R hlip_w hφs_oo hmd_γw
    have hv_inv_ge : ((K : ℝ) + 1)⁻¹ ≤ (v (φ s))⁻¹ :=
      inv_anti₀ hv_s_pos (by linarith)
    refine ⟨hmd_γ₀, hmd_γ, hP_s, hv_s_pos, hv_inv_ge, hvel_eq, hmd_γ₀w, ?_⟩
    rw [hvel_w, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hv_s_pos).le,
      inv_mul_cancel₀ hv_s_pos.ne']
  exact ⟨γ₀, L, φ, ℓ, K, hL_pos, hφ_mono, hφ_cont, hφ0, hφL, fun _ _ ↦ rfl, hℓ_strictMono,
    hℓ_lip, fun t ht ↦ ⟨hℓ_image ▸ mem_image_of_mem ℓ ht, hφℓ ht⟩,
    fun s hs ↦ ⟨hφ_mem hs, hℓφ hs⟩, hγ₀_lip, hae_t, hae_s⟩

private theorem c0LorentzianLength_unitSpeed_eq
    (g : ContinuousNondegenerateMetric I M)
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {γ γ₀ : ℝ → M} {a b L : ℝ} {φ ℓ : ℝ → ℝ} {K : ℝ≥0}
    (hL_pos : 0 < L) (hφ_mono : StrictMonoOn φ (Icc 0 L)) (hφ_cont : ContinuousOn φ (Icc 0 L))
    (heq : EqOn γ₀ (γ ∘ φ) (Icc 0 L)) (hℓ_strictMono : StrictMonoOn ℓ (Icc a b))
    (hℓ_lip : LipschitzOnWith K ℓ (Icc a b))
    (hℓ_inv : ∀ t ∈ Icc a b, ℓ t ∈ Icc 0 L ∧ φ (ℓ t) = t)
    (hφ_inv : ∀ s ∈ Icc 0 L, φ s ∈ Icc a b ∧ ℓ (φ s) = s)
    (hae_t : ∀ᵐ t ∂(volume.restrict (Icc a b)),
      MDifferentiableAt 𝓘(ℝ, ℝ) I γ t ∧
      HasDerivAt ℓ ‖TauCeti.Manifold.curveVelocity I (WithMetric.toWithMetric g_R ∘ γ) t‖ t ∧
      0 < ‖TauCeti.Manifold.curveVelocity I (WithMetric.toWithMetric g_R ∘ γ) t‖)
    (hint₀ : IntervalIntegrable (fun r ↦ Real.sqrt (-g (γ₀ r)
      (TauCeti.Manifold.curveVelocity I γ₀ r) (TauCeti.Manifold.curveVelocity I γ₀ r)))
      volume 0 L) :
    ∀ s t, 0 ≤ s → s ≤ t → t ≤ L →
      c0LorentzianLength g γ₀ s t = c0LorentzianLength g γ (φ s) (φ t) := by
  intro s t hs hst htL
  rcases hst.eq_or_lt with rfl | hst_lt
  · simp only [c0LorentzianLength_self]
  have hs_cc : s ∈ Icc 0 L := ⟨hs, hst_lt.le.trans htL⟩
  have ht_cc : t ∈ Icc 0 L := ⟨hs.trans hst_lt.le, htL⟩
  set u : ℝ := φ s; set w : ℝ := φ t
  have hu_cc : u ∈ Icc a b := (hφ_inv s hs_cc).1
  have hw_cc : w ∈ Icc a b := (hφ_inv t ht_cc).1
  have huw : u < w := hφ_mono hs_cc ht_cc hst_lt
  have hℓu : ℓ u = s := (hφ_inv s hs_cc).2
  have hℓw : ℓ w = t := (hφ_inv t ht_cc).2
  have hℓ_ac : AbsolutelyContinuousOnInterval ℓ u w := by
    have hsub : uIcc u w ⊆ Icc a b := uIcc_of_le huw.le ▸ Icc_subset_Icc hu_cc.1 hw_cc.2
    exact (hℓ_lip.mono hsub).absolutelyContinuousOnInterval
  have hℓ_mono_uw : MonotoneOn ℓ (Icc u w) :=
    hℓ_strictMono.monotoneOn.mono (Icc_subset_Icc hu_cc.1 hw_cc.2)
  let f₀ : ℝ → ℝ := fun r ↦ Real.sqrt (-g (γ₀ r) (TauCeti.Manifold.curveVelocity I γ₀ r)
    (TauCeti.Manifold.curveVelocity I γ₀ r))
  have hf₀_int : IntervalIntegrable f₀ volume (ℓ u) (ℓ w) := by
    rw [hℓu, hℓw]
    exact hint₀.mono_set (uIcc_subset_uIcc (uIcc_of_le hL_pos.le ▸ hs_cc)
      (uIcc_of_le hL_pos.le ▸ ht_cc))
  have hsub_eq := AbsolutelyContinuousOnInterval.integral_deriv_smul_comp_of_monotoneOn
    hℓ_ac huw.le hℓ_mono_uw hf₀_int
  rw [hℓu, hℓw] at hsub_eq
  rw [c0LorentzianLength_def, ← hsub_eq, c0LorentzianLength_def]
  refine intervalIntegral.integral_congr_ae ?_
  have hae_uw : ∀ᵐ τ ∂(volume.restrict (Ioc u w)),
      deriv ℓ τ • f₀ (ℓ τ) = Real.sqrt (-g (γ τ) (TauCeti.Manifold.curveVelocity I γ τ)
        (TauCeti.Manifold.curveVelocity I γ τ)) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    filter_upwards [ae_mono (Measure.restrict_mono (Ioo_subset_Icc_self.trans
        (Icc_subset_Icc hu_cc.1 hw_cc.2)) le_rfl) hae_t,
      ae_restrict_mem measurableSet_Ioo] with τ ⟨hmd, hℓd, hv_pos⟩ hτ_oo
    have hτ_cc : τ ∈ Icc a b := Icc_subset_Icc hu_cc.1 hw_cc.2 (Ioo_subset_Icc_self hτ_oo)
    have hℓτ_oo : ℓ τ ∈ Ioo s t := by
      have h1 : ℓ u < ℓ τ := hℓ_strictMono hu_cc hτ_cc hτ_oo.1
      have h2 : ℓ τ < ℓ w := hℓ_strictMono hτ_cc hw_cc hτ_oo.2
      rw [hℓu] at h1; rw [hℓw] at h2; exact ⟨h1, h2⟩
    have hℓτ_0L : ℓ τ ∈ Ioo 0 L := ⟨hs.trans_lt hℓτ_oo.1, hℓτ_oo.2.trans_le htL⟩
    have hφ_contAt : ContinuousAt φ (ℓ τ) :=
      hφ_cont.continuousAt (Icc_mem_nhds hℓτ_0L.1 hℓτ_0L.2)
    have hinv : ∀ᶠ y in 𝓝 (ℓ τ), ℓ (φ y) = y :=
      Filter.eventually_of_mem (Icc_mem_nhds hℓτ_0L.1 hℓτ_0L.2) fun _ hy ↦ (hφ_inv _ hy).2
    have hφℓτ : φ (ℓ τ) = τ := (hℓ_inv τ hτ_cc).2
    have hℓd' : HasDerivAt ℓ
        ‖TauCeti.Manifold.curveVelocity I (WithMetric.toWithMetric g_R ∘ γ) (φ (ℓ τ))‖
        (φ (ℓ τ)) := by rw [hφℓτ]; exact hℓd
    have hφ_deriv : HasDerivAt φ
        ‖TauCeti.Manifold.curveVelocity I (WithMetric.toWithMetric g_R ∘ γ) τ‖⁻¹ (ℓ τ) := by
      have h := hℓd'.of_local_left_inverse hφ_contAt (by rw [hφℓτ]; exact hv_pos.ne') hinv
      rwa [hφℓτ] at h
    have hmd' : MDifferentiableAt 𝓘(ℝ, ℝ) I γ (φ (ℓ τ)) := by rw [hφℓτ]; exact hmd
    have hvel_comp : TauCeti.Manifold.curveVelocity I (γ ∘ φ) (ℓ τ) =
        ‖TauCeti.Manifold.curveVelocity I (WithMetric.toWithMetric g_R ∘ γ) τ‖⁻¹ •
          TauCeti.Manifold.curveVelocity I γ (φ (ℓ τ)) :=
      TauCeti.Manifold.curveVelocity_comp hφ_deriv hmd'
    have hγ₀_ev : γ₀ =ᶠ[𝓝 (ℓ τ)] γ ∘ φ :=
      eventuallyEq_of_mem (Icc_mem_nhds hℓτ_0L.1 hℓτ_0L.2) heq
    have hvel : HEq (TauCeti.Manifold.curveVelocity I γ₀ (ℓ τ))
        (TauCeti.Manifold.curveVelocity I (γ ∘ φ) (ℓ τ)) := by
      rw [← TauCeti.Manifold.curveVelocityWithin_univ,
        ← TauCeti.Manifold.curveVelocityWithin_univ,
        ← TauCeti.Manifold.curveVelocityLiftWithin_snd,
        ← TauCeti.Manifold.curveVelocityLiftWithin_snd,
        (hγ₀_ev.filter_mono nhdsWithin_le_nhds).curveVelocityLiftWithin_eq
          (heq (Ioo_subset_Icc_self hℓτ_0L))]
      rfl
    have hsub2 : ∀ {x y : M} (_ : x = y) {v₁ : TangentSpace I x} {v₂ : TangentSpace I y},
        HEq v₁ v₂ → g x v₁ v₁ = g y v₂ v₂ := by
      rintro _ _ rfl _ _ rfl; rfl
    let vτ : ℝ := ‖TauCeti.Manifold.curveVelocity I (WithMetric.toWithMetric g_R ∘ γ) τ‖
    have hg₀ : g (γ₀ (ℓ τ)) (TauCeti.Manifold.curveVelocity I γ₀ (ℓ τ))
          (TauCeti.Manifold.curveVelocity I γ₀ (ℓ τ)) =
        vτ⁻¹ ^ 2 * g (γ τ) (TauCeti.Manifold.curveVelocity I γ τ)
          (TauCeti.Manifold.curveVelocity I γ τ) := by
      have h1 := hsub2 (heq (Ioo_subset_Icc_self hℓτ_0L)) hvel
      change g (γ₀ (ℓ τ)) (TauCeti.Manifold.curveVelocity I γ₀ (ℓ τ))
          (TauCeti.Manifold.curveVelocity I γ₀ (ℓ τ)) =
        g ((γ ∘ φ) (ℓ τ)) (TauCeti.Manifold.curveVelocity I (γ ∘ φ) (ℓ τ))
          (TauCeti.Manifold.curveVelocity I (γ ∘ φ) (ℓ τ)) at h1
      rw [h1, Function.comp_apply, hvel_comp]
      simp only [map_smul, smul_apply, smul_eq_mul]
      have hv_sq : vτ⁻¹ * (vτ⁻¹ * g (γ (φ (ℓ τ))) (TauCeti.Manifold.curveVelocity I γ (φ (ℓ τ)))
          (TauCeti.Manifold.curveVelocity I γ (φ (ℓ τ)))) =
          vτ⁻¹ ^ 2 * g (γ τ) (TauCeti.Manifold.curveVelocity I γ τ)
            (TauCeti.Manifold.curveVelocity I γ τ) := by
        rw [hφℓτ]; ring
      exact hv_sq
    have hf₀_eq : f₀ (ℓ τ) = vτ⁻¹ * Real.sqrt (-g (γ τ)
        (TauCeti.Manifold.curveVelocity I γ τ) (TauCeti.Manifold.curveVelocity I γ τ)) := by
      dsimp only [f₀]
      rw [hg₀, show -(vτ⁻¹ ^ 2 * g (γ τ) (TauCeti.Manifold.curveVelocity I γ τ)
          (TauCeti.Manifold.curveVelocity I γ τ)) =
        vτ⁻¹ ^ 2 * (-g (γ τ) (TauCeti.Manifold.curveVelocity I γ τ)
          (TauCeti.Manifold.curveVelocity I γ τ)) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_pos.mpr hv_pos).le]
    rw [smul_eq_mul, hℓd.deriv, hf₀_eq, ← mul_assoc, mul_inv_cancel₀ hv_pos.ne', one_mul]
  rw [← ae_restrict_iff' measurableSet_uIoc, uIoc_of_le huw.le]
  exact hae_uw

private theorem exists_unitSpeed_reparam_c0_aux [T2Space M] [PreconnectedSpace M] [I.Boundaryless]
    {g : ContinuousNondegenerateMetric I M} {τ_or : C1TimeOrientation g}
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {γ : ℝ → M} {a b : ℝ} (hγ : IsC0FutureCausalCurveOn τ_or γ a b)
    (P : ℝ → Prop) (hP : ∀ᵐ t ∂(volume.restrict (Icc a b)), P t) :
    ∃ (γ₀ : ℝ → M) (L : ℝ) (φ : ℝ → ℝ) (K : ℝ≥0),
      0 < L ∧ MonotoneOn φ (Icc 0 L) ∧ ContinuousOn φ (Icc 0 L) ∧ φ 0 = a ∧ φ L = b ∧
      EqOn γ₀ (γ ∘ φ) (Icc 0 L) ∧ γ₀ 0 = γ a ∧ γ₀ L = γ b ∧
      IsC0FutureCausalCurveOn τ_or γ₀ 0 L ∧
      (let _ : MetricSpace (WithMetric g_R) :=
          TauCeti.MetricSpace.ofRiemannianMetric I (WithMetric g_R);
        LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ γ₀) (Icc 0 L)) ∧
      (∀ s t, 0 ≤ s → s ≤ t → t ≤ L →
        Manifold.pathELength I (WithMetric.toWithMetric g_R ∘ γ₀) s t = ENNReal.ofReal (t - s)) ∧
      (∀ᵐ s ∂(volume.restrict (Icc 0 L)),
        MDifferentiableAt 𝓘(ℝ, ℝ) I (WithMetric.toWithMetric g_R ∘ γ₀) s ∧
        ‖TauCeti.Manifold.curveVelocity I (WithMetric.toWithMetric g_R ∘ γ₀) s‖ = 1) ∧
      (∀ s t, 0 ≤ s → s ≤ t → t ≤ L →
        c0LorentzianLength g γ₀ s t = c0LorentzianLength g γ (φ s) (φ t)) ∧
      (∀ᵐ s ∂(volume.restrict (Icc 0 L)),
        P (φ s) ∧ ∃ c : ℝ, ((K : ℝ) + 1)⁻¹ ≤ c ∧ γ₀ s = γ (φ s) ∧
          TauCeti.Manifold.curveVelocity I γ₀ s =
            c • TauCeti.Manifold.curveVelocity I γ (φ s)) := by
  have hne : ∀ᵐ t ∂(volume.restrict (Icc a b)),
      MDifferentiableAt 𝓘(ℝ, ℝ) I γ t ∧ TauCeti.Manifold.curveVelocity I γ t ≠ 0 :=
    ((isC0FutureCausalCurveOn_iff _ _ _ _).mp hγ).2.2.mono
      fun _ ⟨hmd, hfc⟩ ↦ ⟨hmd, hfc.ne_zero⟩
  obtain ⟨γ₀, L, φ, ℓ, K, hL_pos, hφ_mono, hφ_cont, hφ0, hφL, heq,
      hℓ_strictMono, hℓ_lip, hℓ_inv, hφ_inv, hγ₀_lip, hae_t, hae_s⟩ :=
    exists_unitSpeed_reparam_of_isLocalLipschitzCurveOn g_R hγ.lt hγ.isLocalLipschitzCurveOn
      (fun t ↦ IsC0FutureCausalVector τ_or (γ t) (TauCeti.Manifold.curveVelocity I γ t) ∧ P t)
      (((isC0FutureCausalCurveOn_iff _ _ _ _).mp hγ).2.2.and hP |>.mono
        fun _ ⟨⟨_, hfc⟩, hp⟩ ↦ ⟨hfc, hp⟩) hne
  let _ : MetricSpace (WithMetric g_R) :=
    TauCeti.MetricSpace.ofRiemannianMetric I (WithMetric g_R)
  have hγ₀_loclip : TauCeti.Manifold.IsLocalLipschitzCurveOn I γ₀ (Icc 0 L) :=
    TauCeti.Manifold.IsLocalLipschitzCurveOn.of_lipschitzOnWith_withMetric g_R hγ₀_lip
  have hγ₀_fc : IsC0FutureCausalCurveOn τ_or γ₀ 0 L := by
    rw [isC0FutureCausalCurveOn_iff]
    refine ⟨hL_pos, hγ₀_loclip, ?_⟩
    filter_upwards [hae_s, ae_restrict_mem measurableSet_Icc] with
      s ⟨hmd_γ₀, _, ⟨hfc, _⟩, hv_pos, _, hvel, _⟩ hs_cc
    refine ⟨hmd_γ₀, ?_⟩
    have hhs : γ₀ s = γ (φ s) := heq hs_cc
    have hvel' : TauCeti.Manifold.curveVelocity I γ₀ s =
        ‖TauCeti.Manifold.curveVelocity I (WithMetric.toWithMetric g_R ∘ γ) (φ s)‖⁻¹ •
          TauCeti.Manifold.curveVelocity I γ (φ s) := hvel
    have hsub : ∀ {x y : M} (_ : x = y) {u : TangentSpace I x} {w : TangentSpace I y},
        HEq u w → IsC0FutureCausalVector τ_or x u → IsC0FutureCausalVector τ_or y w := by
      rintro _ _ rfl _ _ rfl h; exact h
    exact hsub hhs.symm (heq_of_eq hvel'.symm) (hfc.smul (inv_pos.mpr hv_pos))
  have hunit : ∀ᵐ s ∂(volume.restrict (Icc 0 L)),
      MDifferentiableAt 𝓘(ℝ, ℝ) I (WithMetric.toWithMetric g_R ∘ γ₀) s ∧
        ‖TauCeti.Manifold.curveVelocity I (WithMetric.toWithMetric g_R ∘ γ₀) s‖ = 1 :=
    hae_s.mono fun _ ⟨_, _, _, _, _, _, hmd_w, hnorm⟩ ↦ ⟨hmd_w, hnorm⟩
  have hlen_eq := c0LorentzianLength_unitSpeed_eq g g_R hL_pos hφ_mono hφ_cont heq hℓ_strictMono
    hℓ_lip hℓ_inv hφ_inv hae_t (intervalIntegrable_sqrt_neg_metric_curveVelocity hγ₀_fc)
  have hP_s : ∀ᵐ s ∂(volume.restrict (Icc 0 L)),
      P (φ s) ∧ ∃ c : ℝ, ((K : ℝ) + 1)⁻¹ ≤ c ∧ γ₀ s = γ (φ s) ∧
        TauCeti.Manifold.curveVelocity I γ₀ s = c • TauCeti.Manifold.curveVelocity I γ (φ s) := by
    filter_upwards [hae_s, ae_restrict_mem measurableSet_Icc] with
      s ⟨_, _, ⟨_, hPs⟩, _, hinv_ge, hvel, _⟩ hs_cc
    exact ⟨hPs, _, hinv_ge, heq hs_cc, hvel⟩
  exact ⟨γ₀, L, φ, K, hL_pos, hφ_mono.monotoneOn, hφ_cont, hφ0, hφL, heq,
    by rw [heq (left_mem_Icc.mpr hL_pos.le), Function.comp_apply, hφ0],
    by rw [heq (right_mem_Icc.mpr hL_pos.le), Function.comp_apply, hφL],
    hγ₀_fc, hγ₀_lip, fun s t hs _ ht ↦ pathELength_eq_ofReal_sub_of_unitSpeed_ae g_R hs ht hunit,
    hunit, hlen_eq, hP_s⟩

/-- Every locally Lipschitz future-pointing causal curve on `[a, b]` admits a monotone continuous
reparametrization onto `[0, L]` (`0 < L`) that is `1`-Lipschitz into `WithMetric g_R`, locally
Lipschitz future-pointing causal, of unit `g_R`-speed, and preserves Lorentzian arc length on
every subinterval `[s, t] ⊆ [0, L]`. -/
theorem exists_unitSpeed_reparam_isC0FutureCausalCurveOn [T2Space M] [PreconnectedSpace M]
    [I.Boundaryless] {g : ContinuousNondegenerateMetric I M} (τ_or : C1TimeOrientation g)
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {γ : ℝ → M} {a b : ℝ} (hγ : IsC0FutureCausalCurveOn τ_or γ a b) :
    ∃ γ₀ L φ,
      0 < L ∧ MonotoneOn φ (Icc 0 L) ∧ ContinuousOn φ (Icc 0 L) ∧ φ 0 = a ∧ φ L = b ∧
      EqOn γ₀ (γ ∘ φ) (Icc 0 L) ∧ γ₀ 0 = γ a ∧ γ₀ L = γ b ∧
      IsC0FutureCausalCurveOn τ_or γ₀ 0 L ∧
      (let _ : MetricSpace (WithMetric g_R) :=
          TauCeti.MetricSpace.ofRiemannianMetric I (WithMetric g_R);
        LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ γ₀) (Icc 0 L)) ∧
      (∀ s t, 0 ≤ s → s ≤ t → t ≤ L →
        Manifold.pathELength I (WithMetric.toWithMetric g_R ∘ γ₀) s t = ENNReal.ofReal (t - s)) ∧
      (∀ᵐ s ∂(volume.restrict (Icc 0 L)),
        MDifferentiableAt 𝓘(ℝ, ℝ) I (WithMetric.toWithMetric g_R ∘ γ₀) s ∧
        ‖TauCeti.Manifold.curveVelocity I (WithMetric.toWithMetric g_R ∘ γ₀) s‖ = 1) ∧
      (∀ s t, 0 ≤ s → s ≤ t → t ≤ L →
        c0LorentzianLength g γ₀ s t = c0LorentzianLength g γ (φ s) (φ t)) := by
  obtain ⟨γ₀, L, φ, _, hL_pos, hφ_mono, hφ_cont, hφ0, hφL, heq, h0, hL, hγ₀_fc, hγ₀_lip,
      hlen_R, hunit, hlen_L, _⟩ :=
    exists_unitSpeed_reparam_c0_aux g_R hγ (fun _ ↦ True) (Eventually.of_forall fun _ ↦ trivial)
  exact ⟨γ₀, L, φ, hL_pos, hφ_mono, hφ_cont, hφ0, hφL, heq, h0, hL, hγ₀_fc, hγ₀_lip, hlen_R,
    hunit, hlen_L⟩

/-- Every locally Lipschitz uniformly future-pointing timelike curve on `[a, b]` admits a
unit-`g_R`-speed reparametrization that remains uniformly future-pointing timelike and preserves
Lorentzian arc length on every subinterval. -/
theorem exists_unitSpeed_reparam_isC0FutureTimelikeCurveOn [T2Space M] [PreconnectedSpace M]
    [I.Boundaryless] {g : ContinuousNondegenerateMetric I M} (τ_or : C1TimeOrientation g)
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {γ : ℝ → M} {a b : ℝ} (hγ : IsC0FutureTimelikeCurveOn τ_or γ a b) :
    ∃ γ₀ L φ,
      0 < L ∧ MonotoneOn φ (Icc 0 L) ∧ ContinuousOn φ (Icc 0 L) ∧ φ 0 = a ∧ φ L = b ∧
      EqOn γ₀ (γ ∘ φ) (Icc 0 L) ∧ γ₀ 0 = γ a ∧ γ₀ L = γ b ∧
      IsC0FutureTimelikeCurveOn τ_or γ₀ 0 L ∧
      (let _ : MetricSpace (WithMetric g_R) :=
          TauCeti.MetricSpace.ofRiemannianMetric I (WithMetric g_R);
        LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ γ₀) (Icc 0 L)) ∧
      (∀ s t, 0 ≤ s → s ≤ t → t ≤ L →
        Manifold.pathELength I (WithMetric.toWithMetric g_R ∘ γ₀) s t = ENNReal.ofReal (t - s)) ∧
      (∀ᵐ s ∂(volume.restrict (Icc 0 L)),
        MDifferentiableAt 𝓘(ℝ, ℝ) I (WithMetric.toWithMetric g_R ∘ γ₀) s ∧
        ‖TauCeti.Manifold.curveVelocity I (WithMetric.toWithMetric g_R ∘ γ₀) s‖ = 1) ∧
      (∀ s t, 0 ≤ s → s ≤ t → t ≤ L →
        c0LorentzianLength g γ₀ s t = c0LorentzianLength g γ (φ s) (φ t)) := by
  obtain ⟨ε, hε, htl⟩ := ((isC0FutureTimelikeCurveOn_iff _ _ _ _).mp hγ).2
  obtain ⟨γ₀, L, φ, K, hL_pos, hφ_mono, hφ_cont, hφ0, hφL, heq, h0, hL, hγ₀_fc, hγ₀_lip,
      hlen_R, hunit, hlen_L, htl_s⟩ :=
    exists_unitSpeed_reparam_c0_aux g_R hγ.isC0FutureCausalCurveOn
      (fun t ↦ g (γ t) (TauCeti.Manifold.curveVelocity I γ t)
        (TauCeti.Manifold.curveVelocity I γ t) < -ε) htl
  have hγ₀_tl : IsC0FutureTimelikeCurveOn τ_or γ₀ 0 L := by
    rw [isC0FutureTimelikeCurveOn_iff]
    refine ⟨hγ₀_fc, ε / ((K : ℝ) + 1) ^ 2, by positivity, ?_⟩
    filter_upwards [htl_s] with s ⟨hg_lt, c, hc_ge, hpt, hvel⟩
    have hc_pos : 0 < c := lt_of_lt_of_le (by positivity) hc_ge
    have hsub2 : ∀ {x y : M} (_ : x = y) {v₁ : TangentSpace I x} {v₂ : TangentSpace I y},
        HEq v₁ v₂ → g x v₁ v₁ = g y v₂ v₂ := by
      rintro _ _ rfl _ _ rfl; rfl
    have hg₀ : g (γ₀ s) (TauCeti.Manifold.curveVelocity I γ₀ s)
          (TauCeti.Manifold.curveVelocity I γ₀ s) =
        c ^ 2 * g (γ (φ s)) (TauCeti.Manifold.curveVelocity I γ (φ s))
          (TauCeti.Manifold.curveVelocity I γ (φ s)) := by
      rw [hsub2 hpt (heq_of_eq hvel)]
      simp only [map_smul, smul_apply, smul_eq_mul]
      ring
    have hc2_ge : (((K : ℝ) + 1)⁻¹) ^ 2 ≤ c ^ 2 :=
      pow_le_pow_left₀ (by positivity) hc_ge 2
    rw [hg₀]
    calc c ^ 2 * g (γ (φ s)) (TauCeti.Manifold.curveVelocity I γ (φ s))
          (TauCeti.Manifold.curveVelocity I γ (φ s))
        < c ^ 2 * (-ε) := mul_lt_mul_of_pos_left hg_lt (sq_pos_of_pos hc_pos)
      _ ≤ (((K : ℝ) + 1)⁻¹) ^ 2 * (-ε) :=
          mul_le_mul_of_nonpos_right hc2_ge (neg_nonpos.mpr hε.le)
      _ = -(ε / ((K : ℝ) + 1) ^ 2) := by
          rw [inv_pow, div_eq_mul_inv]; ring
  exact ⟨γ₀, L, φ, hL_pos, hφ_mono, hφ_cont, hφ0, hφL, heq, h0, hL, hγ₀_tl, hγ₀_lip, hlen_R,
    hunit, hlen_L⟩

end UnitSpeedReparam

/-! ### 3. Two-Dimensional Minkowski Witness -/

/-- **Non-vacuity witness**: in `2`-dimensional Minkowski space, the vertical curve `t ↦ (0, t)`
on `[a, b]` has Lorentzian arc length `b - a`. -/
theorem c0LorentzianLength_minkowski2_vertical (a b : ℝ) :
    c0LorentzianLength c0MinkowskiMetric2 (fun t : ℝ ↦ ((0 : ℝ), t)) a b = b - a := by
  have hvel : ∀ t : ℝ,
      TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℝ × ℝ) (fun s : ℝ ↦ ((0 : ℝ), s)) t =
        (((0 : ℝ), (1 : ℝ)) : TangentSpace 𝓘(ℝ, ℝ × ℝ) ((0 : ℝ), t)) := by
    intro t
    have hhd : HasDerivAt (fun s : ℝ ↦ ((0 : ℝ), s)) ((0 : ℝ), (1 : ℝ)) t :=
      (hasDerivAt_const t (0 : ℝ)).prodMk (hasDerivAt_id t)
    rw [TauCeti.Manifold.curveVelocity_eq_deriv]
    exact hhd.deriv
  have hint1 : (fun t : ℝ ↦ Real.sqrt (-c0MinkowskiMetric2 ((0 : ℝ), t)
      (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℝ × ℝ) (fun s : ℝ ↦ ((0 : ℝ), s)) t)
      (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℝ × ℝ) (fun s : ℝ ↦ ((0 : ℝ), s)) t))) =
      fun _ ↦ (1 : ℝ) := by
    funext t
    have hm : c0MinkowskiMetric2 ((0 : ℝ), t)
        (((0 : ℝ), (1 : ℝ)) : TangentSpace 𝓘(ℝ, ℝ × ℝ) ((0 : ℝ), t))
        (((0 : ℝ), (1 : ℝ)) : TangentSpace 𝓘(ℝ, ℝ × ℝ) ((0 : ℝ), t)) =
        (0 : ℝ) * 0 - 1 * 1 :=
      c0MinkowskiMetric2_apply _ _ _
    rw [hvel t, hm]
    norm_num
  rw [c0LorentzianLength_def, hint1, intervalIntegral.integral_const, smul_eq_mul, mul_one]

end Lorentzian

end
