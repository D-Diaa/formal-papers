module

public import PaperLib.Geometry.Riemannian.ConformalRigidity.Coarea.Core
public import TauCeti.Geometry.Manifold.Riemannian.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support

/-!
# Sublevel Divergence and Level-Set Continuity on Riemannian Manifolds

Almost-everywhere sublevel divergence formula, sublevel continuity and absolute continuity for
coercive functions on boundaryless Riemannian manifolds, and concrete Euclidean quadratic
witnesses on `EuclideanSpace ℝ (Fin n)`, extending
`PaperLib.Geometry.Riemannian.ConformalRigidity.Coarea.Core`.

## Main declarations

- `TauCeti.Manifold.isCompact_sublevel_of_tendsto_cocompact_atTop`,
  `TauCeti.Manifold.ae_integral_sublevel_divergence_eq_fiber_inner`,
  `TauCeti.Manifold.continuous_setIntegral_sublevel_of_preimage_singleton_null`,
  `TauCeti.Manifold.setIntegral_sublevel_sub_eq_intervalIntegral_fiber`:
  almost-everywhere sublevel divergence and continuity/absolute-continuity of sublevel integrals.
- `TauCeti.Manifold.riemannianVolume_crit_and_level_norm_sq_euclideanSpace_eq_zero`,
  `TauCeti.Manifold.setIntegral_ball_two_mul_norm_eq_setIntegral_fiber_norm_sq`,
  `TauCeti.Manifold.ae_mul_volume_sublevel_norm_sq_eq_sqrt_mul_area_euclideanSpace`:
  Euclidean quadratic benchmark witnesses on `EuclideanSpace ℝ (Fin n)` (`1 ≤ n`).
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Measure Metric Module Set
  Topology
open scoped Bundle ContDiff ENNReal InnerProductSpace Manifold NNReal RealInnerProductSpace
  Topology

namespace TauCeti.Manifold

/-! ### 1. Almost-everywhere sublevel divergence and sublevel continuity -/

section SublevelDivergence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

omit [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- Compactness of closed sublevels `{x : M | v x ≤ S}` for a continuous function tending to
`atTop` along `cocompact M`. -/
theorem isCompact_sublevel_of_tendsto_cocompact_atTop {v : M → ℝ} (hv_cont : Continuous v)
    (hv_proper : Tendsto v (cocompact M) atTop) (S : ℝ) :
    IsCompact {x : M | v x ≤ S} := by
  obtain ⟨K, hK_comp, hK_sub⟩ :=
    mem_cocompact.mp (hv_proper.eventually (eventually_gt_atTop S))
  have hsub : {x : M | v x ≤ S} ⊆ K := fun x hx ↦ by
    by_contra hxK
    have hlt : S < v x := hK_sub hxK
    exact not_lt_of_ge hx hlt
  exact hK_comp.of_isClosed_subset (isClosed_Iic.preimage hv_cont) hsub

private def trapWeight (ε a b u : ℝ) : ℝ :=
  -min 1 (max 0 ((u - a) / ε)) + min 1 (max 0 ((u - b) / ε))

private lemma continuous_trapWeight (ε a b : ℝ) : Continuous (trapWeight ε a b) :=
  ((continuous_const.min
    (continuous_const.max ((continuous_id.sub continuous_const).div_const ε))).neg).add
    (continuous_const.min (continuous_const.max ((continuous_id.sub continuous_const).div_const ε)))

private lemma trapWeight_eq_zero_of_le {ε a b u : ℝ} (hε : 0 < ε) (hab : a ≤ b) (hu : u ≤ a) :
    trapWeight ε a b u = 0 := by
  have h1 : (u - a) / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu) hε.le
  have h2 : (u - b) / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le
  simp [trapWeight, max_eq_left h1, max_eq_left h2]

private lemma trapWeight_eq_zero_of_ge {ε a b u : ℝ} (hε : 0 < ε) (hab : a ≤ b)
    (hu : b + ε ≤ u) : trapWeight ε a b u = 0 := by
  have h1 : 1 ≤ (u - a) / ε := (one_le_div hε).mpr (by linarith)
  have h2 : 1 ≤ (u - b) / ε := (one_le_div hε).mpr (by linarith)
  simp [trapWeight, max_eq_right (zero_le_one.trans h1), max_eq_right (zero_le_one.trans h2),
    min_eq_left h1, min_eq_left h2]

private lemma abs_trapWeight_le_one {ε a b u : ℝ} : |trapWeight ε a b u| ≤ 1 := by
  have hb1 : min 1 (max 0 ((u - a) / ε)) ∈ Icc (0 : ℝ) 1 :=
    ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  have hb2 : min 1 (max 0 ((u - b) / ε)) ∈ Icc (0 : ℝ) 1 :=
    ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  rw [trapWeight, abs_le]
  constructor <;> linarith [hb1.1, hb1.2, hb2.1, hb2.2]

private lemma tendsto_trapWeight {a b : ℝ} (hab : a < b) (u : ℝ) :
    Tendsto (fun k : ℕ ↦ trapWeight (min ((b - a) / 3) (1 / ((k : ℝ) + 2))) a b u)
      atTop (𝓝 (-((Ioc a b).indicator (fun _ ↦ (1 : ℝ)) u))) := by
  have hε_lim : Tendsto (fun k : ℕ ↦ min ((b - a) / 3) (1 / ((k : ℝ) + 2))) atTop
      (𝓝 (min ((b - a) / 3) 0)) := by
    refine tendsto_const_nhds.min ?_
    have h1 : Tendsto (fun k : ℕ ↦ 1 / (((k + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
    refine h1.congr fun k ↦ ?_
    push_cast; ring_nf
  rw [min_eq_right (by linarith : (0 : ℝ) ≤ (b - a) / 3)] at hε_lim
  have hε_pos (k : ℕ) : 0 < min ((b - a) / 3) (1 / ((k : ℝ) + 2)) :=
    lt_min (by linarith) (by positivity)
  by_cases hua : u ≤ a
  · rw [indicator_of_notMem (by simp [hua]), neg_zero]
    refine tendsto_const_nhds.congr fun k ↦
      (trapWeight_eq_zero_of_le (hε_pos k) hab.le hua).symm
  · push Not at hua
    by_cases hub : u ≤ b
    · rw [indicator_of_mem (⟨hua, hub⟩ : u ∈ Ioc a b)]
      have h_ev : ∀ᶠ k : ℕ in atTop, min ((b - a) / 3) (1 / ((k : ℝ) + 2)) ≤ u - a :=
        hε_lim.eventually (eventually_le_nhds (sub_pos.mpr hua))
      refine tendsto_const_nhds.congr' (h_ev.mono fun k hk ↦ ?_)
      have h1 : 1 ≤ (u - a) / min ((b - a) / 3) (1 / ((k : ℝ) + 2)) :=
        (one_le_div (hε_pos k)).mpr hk
      have h2 : (u - b) / min ((b - a) / 3) (1 / ((k : ℝ) + 2)) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hub) (hε_pos k).le
      dsimp only [trapWeight]
      rw [max_eq_right (zero_le_one.trans h1), min_eq_left h1, max_eq_left h2,
        min_eq_right zero_le_one, add_zero]
    · push Not at hub
      rw [indicator_of_notMem (fun (h : u ∈ Ioc a b) ↦ hub.not_ge h.2), neg_zero]
      have h_ev : ∀ᶠ k : ℕ in atTop, min ((b - a) / 3) (1 / ((k : ℝ) + 2)) ≤ u - b :=
        hε_lim.eventually (eventually_le_nhds (sub_pos.mpr hub))
      refine tendsto_const_nhds.congr' (h_ev.mono fun k hk ↦ ?_)
      exact (trapWeight_eq_zero_of_ge (hε_pos k) hab.le (by linarith)).symm

private def trapPrimitive (ε a b t : ℝ) : ℝ :=
  ∫ u in (b + 1)..t, trapWeight ε a b u

private lemma hasDerivAt_trapPrimitive (ε a b t : ℝ) :
    HasDerivAt (trapPrimitive ε a b) (trapWeight ε a b t) t :=
  (continuous_trapWeight ε a b).integral_hasStrictDerivAt (b + 1) t |>.hasDerivAt

private lemma contDiff_trapPrimitive (ε a b : ℝ) : ContDiff ℝ 1 (trapPrimitive ε a b) :=
  contDiff_one_iff_deriv.mpr
    ⟨fun t ↦ (hasDerivAt_trapPrimitive ε a b t).differentiableAt,
     (continuous_trapWeight ε a b).congr fun t ↦ (hasDerivAt_trapPrimitive ε a b t).deriv.symm⟩

private lemma trapPrimitive_eq_zero_of_ge {ε a b t : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hab : a ≤ b) (ht : b + 1 ≤ t) : trapPrimitive ε a b t = 0 := by
  dsimp only [trapPrimitive]
  rw [intervalIntegral.integral_of_le ht]
  refine setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ ?_
  exact trapWeight_eq_zero_of_ge hε hab (by linarith [hu.1, hε1])

private lemma abs_trapPrimitive_le {ε a b t : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hab : a ≤ b) :
    |trapPrimitive ε a b t| ≤ (b + 1) - a := by
  by_cases htb : b + 1 ≤ t
  · rw [trapPrimitive_eq_zero_of_ge hε hε1 hab htb, abs_zero]; linarith
  · push Not at htb
    dsimp only [trapPrimitive]
    rw [intervalIntegral.integral_symm, abs_neg, intervalIntegral.integral_of_le htb.le]
    let J := Icc a (b + 1)
    have hsplit : ∫ u in Ioc t (b + 1), trapWeight ε a b u =
        ∫ u in Ioc t (b + 1) ∩ J, trapWeight ε a b u := by
      rw [← integral_indicator measurableSet_Ioc,
        ← integral_indicator (measurableSet_Ioc.inter measurableSet_Icc)]
      refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
      by_cases hu_oc : u ∈ Ioc t (b + 1)
      · by_cases huJ : u ∈ J
        · have hu_in : u ∈ Ioc t (b + 1) ∩ J := ⟨hu_oc, huJ⟩
          rw [indicator_of_mem hu_oc, indicator_of_mem hu_in]
        · have hua : u ≤ a := by
            have := hu_oc.2; simp only [J, mem_Icc, not_and, not_le] at huJ
            by_contra hlt; push Not at hlt; exact (huJ hlt.le).not_ge this
          have hu_nin : u ∉ Ioc t (b + 1) ∩ J := fun (h : u ∈ Ioc t (b + 1) ∩ J) ↦ huJ h.2
          rw [indicator_of_mem hu_oc, indicator_of_notMem hu_nin,
            trapWeight_eq_zero_of_le hε hab hua]
      · simp [hu_oc]
    rw [hsplit]
    calc |∫ u in Ioc t (b + 1) ∩ J, trapWeight ε a b u|
        ≤ ∫ u in Ioc t (b + 1) ∩ J, |trapWeight ε a b u| := abs_integral_le_integral_abs
      _ ≤ ∫ _ in Ioc t (b + 1) ∩ J, (1 : ℝ) := by
          refine setIntegral_mono_on ?_ ?_ (measurableSet_Ioc.inter measurableSet_Icc)
            fun _ _ ↦ abs_trapWeight_le_one
          · exact ((continuous_trapWeight ε a b).abs.continuousOn.integrableOn_compact
              isCompact_Icc).mono_set inter_subset_right
          · exact (integrableOn_const (hs := measure_Icc_lt_top.ne)).mono_set inter_subset_right
      _ ≤ ∫ _ in J, (1 : ℝ) := by
          refine setIntegral_mono_set (integrableOn_const (hs := measure_Icc_lt_top.ne))
            (Eventually.of_forall fun _ ↦ zero_le_one) inter_subset_right.eventuallySubset
      _ = (b + 1) - a := by
          simp only [J, setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc_of_le
            (by linarith : a ≤ b + 1)]

private lemma tendsto_trapPrimitive {a b : ℝ} (hab : a < b) (t : ℝ) :
    Tendsto (fun k : ℕ ↦ trapPrimitive (min ((b - a) / 3) (1 / ((k : ℝ) + 2))) a b t)
      atTop (𝓝 (∫ s in Ioc a b, if t < s then (1 : ℝ) else 0)) := by
  have hlim_rhs : ∫ u in (b + 1)..t, (-((Ioc a b).indicator (fun _ ↦ (1 : ℝ)) u)) =
      ∫ s in Ioc a b, if t < s then (1 : ℝ) else 0 := by
    by_cases htb : b + 1 ≤ t
    · rw [intervalIntegral.integral_of_le htb]
      have hl0 : ∫ u in Ioc (b + 1) t, (-((Ioc a b).indicator (fun _ ↦ (1 : ℝ)) u)) = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ by
          rw [indicator_of_notMem (fun h ↦ by linarith [hu.1, h.2]), neg_zero]
      have hr0 : ∫ s in Ioc a b, (if t < s then (1 : ℝ) else 0) = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ite_eq_right_iff.mpr fun h ↦ by
          exfalso; linarith [hs.2]
      exact hl0.trans hr0.symm
    · push Not at htb
      rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg,
        intervalIntegral.integral_of_le htb.le]
      simp_rw [neg_neg]
      rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
      by_cases hs_oc : s ∈ Ioc a b <;> by_cases hs_t : t < s
      · have hs_tb : s ∈ Ioc t (b + 1) := ⟨hs_t, hs_oc.2.trans (by linarith)⟩
        simp [hs_oc, hs_t, hs_tb]
      · simp [hs_oc, hs_t]
      · simp [hs_oc, hs_t]
      · simp [hs_oc, hs_t]
  rw [← hlim_rhs]
  by_cases htb : b + 1 ≤ t
  · have h_ind0 : ∫ u in (b + 1)..t, (-((Ioc a b).indicator (fun _ ↦ (1 : ℝ)) u)) = 0 := by
      rw [intervalIntegral.integral_of_le htb]
      refine setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ ?_
      rw [indicator_of_notMem (fun h ↦ by linarith [hu.1, h.2]), neg_zero]
    rw [h_ind0]
    refine tendsto_const_nhds.congr fun k ↦ ?_
    have hε_pos : 0 < min ((b - a) / 3) (1 / ((k : ℝ) + 2)) := lt_min (by linarith) (by positivity)
    have hε_le1 : min ((b - a) / 3) (1 / ((k : ℝ) + 2)) ≤ 1 :=
      (min_le_right _ _).trans (by rw [div_le_one (by positivity)]; linarith)
    exact (trapPrimitive_eq_zero_of_ge hε_pos hε_le1 hab.le htb).symm
  · push Not at htb
    simp_rw [trapPrimitive, intervalIntegral.integral_symm t (b + 1)]
    have hlim : Tendsto (fun k : ℕ ↦ ∫ u in t..(b + 1),
        trapWeight (min ((b - a) / 3) (1 / ((k : ℝ) + 2))) a b u) atTop
        (𝓝 (∫ u in t..(b + 1), -((Ioc a b).indicator (fun _ ↦ (1 : ℝ)) u))) := by
      simp_rw [intervalIntegral.integral_of_le htb.le]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun k ↦ (continuous_trapWeight _ a b).aestronglyMeasurable.restrict)
        (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (fun k ↦ Eventually.of_forall fun u ↦ by
          rw [Real.norm_eq_abs]; exact abs_trapWeight_le_one)
        (Eventually.of_forall fun u ↦ tendsto_trapWeight hab u)
    exact hlim.neg

/-- **Almost-everywhere sublevel divergence formula.** On a smooth boundaryless Hausdorff
`σ`-compact Riemannian manifold `(M, g)` of dimension `n ≥ 1`, let `v : M → ℝ` be smooth and
coercive (`Tendsto v (cocompact M) atTop`), and let `Y` be a `C¹` tangent vector field. Then for
Lebesgue-almost every `s : ℝ`, the volume integral of `divergence I Y` over `{x | v x < s}` equals
the boundary flux integral of `inner ℝ (Y x) (‖mgradient I v x‖⁻¹ • mgradient I v x)` over
`v ⁻¹' {s}` with respect to `μHE[Module.finrank ℝ E - 1]`. -/
theorem ae_integral_sublevel_divergence_eq_fiber_inner [I.Boundaryless] [SigmaCompactSpace M]
    [IsRiemannianManifold I M]
    (hn : 1 ≤ Module.finrank ℝ E) {v : M → ℝ} (hv : ContMDiff I 𝓘(ℝ) ∞ v)
    (hv_proper : Tendsto v (cocompact M) atTop)
    (Y : (x : M) → TangentSpace I x) (hY : ContMDiff I I.tangent 1 (T% Y)) :
    ∀ᵐ s : ℝ,
      ∫ x in {x : M | v x < s}, divergence I Y x ∂TauCeti.riemannianVolume I M =
        ∫ x in v ⁻¹' {s}, inner ℝ (Y x) (‖mgradient I v x‖⁻¹ • mgradient I v x)
          ∂μHE[Module.finrank ℝ E - 1] := by
  set d := Module.finrank ℝ E - 1
  set FL : ℝ → ℝ := fun s ↦
    ∫ x in {x : M | v x < s}, divergence I Y x ∂TauCeti.riemannianVolume I M
  set FR : ℝ → ℝ := fun s ↦
    ∫ x in v ⁻¹' {s}, inner ℝ (Y x) (‖mgradient I v x‖⁻¹ • mgradient I v x) ∂μHE[d]
  have hdiv_cont : Continuous (divergence I Y) :=
    (contMDiff_divergence (n := 0) (m := 2) (k := 1) (by norm_num) (by norm_num)
      (by simpa using hY)).continuous
  have hv1 : ContMDiff I 𝓘(ℝ) 1 v := hv.of_le (by simp)
  have hgrad_cont : Continuous (fun x ↦ inner ℝ (Y x) (mgradient I v x)) := by
    have h_eq : (fun x ↦ inner ℝ (Y x) (mgradient I v x)) = fun x ↦ mvfderiv I v x (Y x) :=
      funext fun x ↦ inner_mgradient_right (v := Y x)
    rw [h_eq]
    exact ((hv1.contMDiff_mvfderiv_apply (m := 0) (by simp)).comp (hY.of_le (by simp))).continuous
  have h_eq_interval (a b : ℝ) (hab : a ≤ b) :
      IntervalIntegrable FL volume a b ∧ IntervalIntegrable FR volume a b ∧
        ∫ s in a..b, FL s = ∫ s in a..b, FR s := by
    rcases hab.eq_or_lt with rfl | hab_lt
    · exact ⟨IntervalIntegrable.refl, IntervalIntegrable.refl, by simp⟩
    let K := {x : M | v x ≤ b + 1}
    have hK_comp : IsCompact K :=
      isCompact_sublevel_of_tendsto_cocompact_atTop hv.continuous hv_proper (b + 1)
    have hK_meas : MeasurableSet K := isClosed_Iic.preimage hv.continuous |>.measurableSet
    have hK_int_d : IntegrableOn (divergence I Y) K (TauCeti.riemannianVolume I M) :=
      hdiv_cont.continuousOn.integrableOn_compact hK_comp
    have hK_int_g : IntegrableOn (fun x ↦ inner ℝ (Y x) (mgradient I v x)) K
        (TauCeti.riemannianVolume I M) := hgrad_cont.continuousOn.integrableOn_compact hK_comp
    let μ_M := (TauCeti.riemannianVolume I M).restrict K
    let μ_R : Measure ℝ := volume.restrict (Ioc a b)
    have _ : IsFiniteMeasure μ_M := ⟨by
      rw [Measure.restrict_apply_univ]; exact hK_comp.measure_lt_top⟩
    have _ : IsFiniteMeasure μ_R := ⟨by simp⟩
    let F_prod : ℝ × M → ℝ := fun p ↦ if v p.2 < p.1 then divergence I Y p.2 else 0
    have hF_meas : Measurable F_prod := by
      have hopen : MeasurableSet {p : ℝ × M | v p.2 < p.1} :=
        (isOpen_lt (hv.continuous.comp continuous_snd) continuous_fst).measurableSet
      exact (hdiv_cont.measurable.comp measurable_snd).ite hopen measurable_const
    have hF_int : Integrable F_prod (μ_R.prod μ_M) :=
      Integrable.mono' (g := fun p : ℝ × M ↦ ‖divergence I Y p.2‖)
        (hK_int_d.integrable.comp_snd (μ := μ_R)).norm hF_meas.aestronglyMeasurable
        (Eventually.of_forall fun p ↦ by by_cases hp : v p.2 < p.1 <;> simp [F_prod, hp])
    have hFL_congr (s : ℝ) (hs : s ∈ Ioc a b) :
        FL s = ∫ x : M, F_prod (s, x) ∂μ_M := by
      dsimp only [FL]
      have hsub : {x : M | v x < s} ⊆ K := fun x (hx : v x < s) ↦
        le_trans hx.le (hs.2.trans (by linarith))
      rw [← Measure.restrict_restrict_of_subset hsub]
      change (∫ x in {x : M | v x < s}, divergence I Y x ∂μ_M) = _
      have h_vlt_meas : MeasurableSet {x : M | v x < s} :=
        (isOpen_Iio.preimage hv.continuous).measurableSet
      rw [← integral_indicator h_vlt_meas]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by
        by_cases hx : v x < s <;> simp [F_prod, hx])
    have hFL_on : IntegrableOn FL (Ioc a b) volume := by
      have h_int := hF_int.integral_prod_left
      have h_ae : (fun s ↦ ∫ x : M, F_prod (s, x) ∂μ_M) =ᵐ[μ_R] FL := by
        rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
        exact Eventually.of_forall fun s hs ↦ (hFL_congr s hs).symm
      exact h_int.congr h_ae
    have hFL_ii : IntervalIntegrable FL volume a b :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hFL_on
    have hFL_eq : ∫ s in a..b, FL s = ∫ x in K, (∫ s in Ioc a b,
        if v x < s then (1 : ℝ) else 0) * divergence I Y x ∂TauCeti.riemannianVolume I M := by
      rw [intervalIntegral.integral_of_le hab, setIntegral_congr_fun measurableSet_Ioc hFL_congr]
      change ∫ s : ℝ, ∫ x : M, F_prod (s, x) ∂μ_M ∂μ_R = _
      rw [← integral_prod F_prod hF_int, integral_prod_symm F_prod hF_int]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      change (∫ s : ℝ, F_prod (s, x) ∂μ_R) = _
      have h_eq : (fun s : ℝ ↦ F_prod (s, x)) =
          fun s : ℝ ↦ (if v x < s then (1 : ℝ) else 0) * divergence I Y x := by
        ext s; by_cases hvs : v x < s <;> simp [F_prod, hvs]
      rw [h_eq, integral_mul_const]
    let A : Set M := {x : M | a < v x ∧ v x ≤ b}
    have hA_meas : MeasurableSet A :=
      (isOpen_Ioi.preimage hv.continuous).measurableSet.inter
        (isClosed_Iic.preimage hv.continuous).measurableSet
    have hA_sub_K : A ⊆ K := fun x hx ↦ hx.2.trans (by linarith)
    let φ : M → ℝ := fun x ↦ inner ℝ (Y x) (‖mgradient I v x‖⁻¹ • mgradient I v x)
    have hφ_meas : Measurable φ := by
      have hnorm_m : Measurable (fun x : M ↦ ‖mgradient I v x‖⁻¹) :=
        (continuous_norm_mgradient hv1).measurable.inv
      have hinner_m : Measurable (fun x : M ↦ ‖mgradient I v x‖⁻¹ *
          inner ℝ (Y x) (mgradient I v x)) := hnorm_m.mul hgrad_cont.measurable
      have h_eq_fn : (fun x : M ↦ ‖mgradient I v x‖⁻¹ * inner ℝ (Y x) (mgradient I v x)) = φ :=
        funext fun x ↦ by simp [φ, inner_smul_right]
      exact h_eq_fn ▸ hinner_m
    have hmul_eq : ∀ x : M, ‖mgradient I v x‖ * φ x = inner ℝ (Y x) (mgradient I v x) := fun x ↦ by
      by_cases hx : mgradient I v x = 0
      · simp [φ, hx]
      · have hn0 : ‖mgradient I v x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
        simp only [φ, inner_smul_right]
        field_simp [hn0]
    have hA_int : IntegrableOn (fun x ↦ ‖mgradient I v x‖ * φ x) A
        (TauCeti.riemannianVolume I M) :=
      (hK_int_g.mono_set hA_sub_K).congr_fun (fun x _ ↦ (hmul_eq x).symm) hA_meas
    have hcoarea := setIntegral_norm_mgradient_mul_eq_integral_fiber_euclideanHausdorffMeasure
      hn hv1 hA_meas hφ_meas.aestronglyMeasurable hA_int
    have hfib_A (s : ℝ) : (∫ x in A ∩ v ⁻¹' {s}, φ x ∂μHE[d]) =
        (Ioc a b).indicator FR s := by
      by_cases hs : s ∈ Ioc a b
      · have hset : A ∩ v ⁻¹' {s} = v ⁻¹' {s} :=
          inter_eq_right.mpr fun x hx ↦ by rw [mem_ofPred_eq] at hx ⊢; exact hx ▸ hs
        rw [indicator_of_mem hs, hset]
      · have hset : A ∩ v ⁻¹' {s} = ∅ :=
          eq_empty_iff_forall_notMem.mpr fun x ⟨hxA, hxs⟩ ↦ hs (hxs ▸ hxA)
        rw [indicator_of_notMem hs, hset, setIntegral_empty]
    have hFR_on : IntegrableOn FR (Ioc a b) volume := by
      have hint_ind : Integrable ((Ioc a b).indicator FR) volume := by
        have h_outer := integrable_integral_fiber_of_integrable_norm_mgradient_mul hn hv1
          (hφ_meas.indicator hA_meas).aestronglyMeasurable ?_
        · refine h_outer.congr (Eventually.of_forall fun s ↦ ?_)
          rw [← hfib_A s]
          change (∫ x in v ⁻¹' {s}, A.indicator φ x ∂μHE[d]) = _
          rw [integral_indicator hA_meas, Measure.restrict_restrict hA_meas, inter_comm]
        · have h_eq_fn : (fun x ↦ ‖mgradient I v x‖ * A.indicator φ x) =
              A.indicator fun x ↦ ‖mgradient I v x‖ * φ x := by
            ext x; by_cases hx : x ∈ A <;> simp [hx]
          rw [h_eq_fn]; exact (integrable_indicator_iff hA_meas).mpr hA_int
      exact (integrable_indicator_iff measurableSet_Ioc).mp hint_ind
    have hFR_ii : IntervalIntegrable FR volume a b :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hFR_on
    have hFR_eq : ∫ s in a..b, FR s =
        ∫ x in A, inner ℝ (Y x) (mgradient I v x) ∂TauCeti.riemannianVolume I M := by
      rw [intervalIntegral.integral_of_le hab, ← integral_indicator measurableSet_Ioc]
      simp_rw [← hfib_A]
      rw [← hcoarea]
      exact setIntegral_congr_fun hA_meas fun x _ ↦ hmul_eq x
    let ε (k : ℕ) : ℝ := min ((b - a) / 3) (1 / ((k : ℝ) + 2))
    have hε_pos (k : ℕ) : 0 < ε k := lt_min (by linarith) (by positivity)
    have hε_le1 (k : ℕ) : ε k ≤ 1 := (min_le_right _ _).trans (by
      rw [div_le_one (by positivity)]; linarith)
    have hibp (k : ℕ) :
        ∫ x in K, trapPrimitive (ε k) a b (v x) * divergence I Y x ∂TauCeti.riemannianVolume I M =
          -∫ x in K, trapWeight (ε k) a b (v x) * inner ℝ (Y x) (mgradient I v x)
            ∂TauCeti.riemannianVolume I M := by
      let ψk : M → ℝ := fun x ↦ trapPrimitive (ε k) a b (v x)
      have hψk_cd : ContMDiff I 𝓘(ℝ) 1 ψk :=
        (contDiff_trapPrimitive (ε k) a b).contMDiff.comp hv1
      have hψk_cs : HasCompactSupport ψk :=
        HasCompactSupport.intro hK_comp fun x hxK ↦ by
          have hvx : b + 1 < v x := by by_contra hle; push Not at hle; exact hxK hle
          exact trapPrimitive_eq_zero_of_ge (hε_pos k) (hε_le1 k) hab hvx.le
      have hmul_ibp := integral_mul_divergence hψk_cd hψk_cs hY
      have hl_supp : ∫ x, ψk x * divergence I Y x ∂TauCeti.riemannianVolume I M =
          ∫ x in K, ψk x * divergence I Y x ∂TauCeti.riemannianVolume I M := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero]
        intro x hxK
        have hvx : b + 1 < v x := by by_contra hle; push Not at hle; exact hxK hle
        rw [show ψk x = 0 from trapPrimitive_eq_zero_of_ge (hε_pos k) (hε_le1 k) hab hvx.le,
          zero_mul]
      have hderiv_pt (x : M) : mvfderiv I ψk x (Y x) =
          trapWeight (ε k) a b (v x) * inner ℝ (Y x) (mgradient I v x) := by
        have hcomp_d : mvfderiv I (trapPrimitive (ε k) a b ∘ v) x =
            deriv (trapPrimitive (ε k) a b) (v x) • mvfderiv I v x :=
          mvfderiv_scalar_comp ((hv1 x).mdifferentiableAt one_ne_zero)
            (hasDerivAt_trapPrimitive (ε k) a b (v x)).differentiableAt
        change mvfderiv I (trapPrimitive (ε k) a b ∘ v) x (Y x) = _
        rw [hcomp_d, smul_apply, smul_eq_mul,
          (hasDerivAt_trapPrimitive (ε k) a b (v x)).deriv, ← inner_mgradient_right]
      have hr_supp : ∫ x, mvfderiv I ψk x (Y x) ∂TauCeti.riemannianVolume I M =
          ∫ x in K, trapWeight (ε k) a b (v x) * inner ℝ (Y x) (mgradient I v x)
            ∂TauCeti.riemannianVolume I M := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero]
        · exact setIntegral_congr_fun hK_meas fun x _ ↦ hderiv_pt x
        · intro x hxK
          have hvx : b + 1 < v x := by by_contra hle; push Not at hle; exact hxK hle
          rw [hderiv_pt, trapWeight_eq_zero_of_ge (hε_pos k) hab (by linarith [hε_le1 k]),
            zero_mul]
      rw [← hl_supp, ← hr_supp]; exact hmul_ibp
    have h_lim_lhs : Tendsto (fun k : ℕ ↦
        ∫ x in K, trapPrimitive (ε k) a b (v x) * divergence I Y x ∂TauCeti.riemannianVolume I M)
        atTop (𝓝 (∫ s in a..b, FL s)) := by
      rw [hFL_eq]
      refine tendsto_integral_of_dominated_convergence
        (fun x ↦ ((b + 1) - a) * ‖divergence I Y x‖) ?_ ?_ ?_ ?_
      · intro k
        exact ((contDiff_trapPrimitive (ε k) a b).continuous.comp hv.continuous |>.mul
          hdiv_cont).aestronglyMeasurable.restrict
      · exact hK_int_d.norm.const_mul ((b + 1) - a)
      · intro k
        exact Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (abs_trapPrimitive_le (hε_pos k) (hε_le1 k) hab)
            (norm_nonneg (divergence I Y x))
      · exact Eventually.of_forall fun x ↦
          (tendsto_trapPrimitive hab_lt (v x)).mul_const (divergence I Y x)
    have h_lim_rhs : Tendsto (fun k : ℕ ↦
        -∫ x in K, trapWeight (ε k) a b (v x) * inner ℝ (Y x) (mgradient I v x)
          ∂TauCeti.riemannianVolume I M) atTop (𝓝 (∫ s in a..b, FR s)) := by
      have h_eq_ind : ∫ s in a..b, FR s =
          ∫ x in K, ((Ioc a b).indicator (fun _ ↦ (1 : ℝ)) (v x)) *
            inner ℝ (Y x) (mgradient I v x) ∂TauCeti.riemannianVolume I M := by
        rw [hFR_eq, ← integral_indicator hA_meas, ← integral_indicator hK_meas]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        by_cases hxA : x ∈ A
        · have hxK : x ∈ K := hA_sub_K hxA
          have hxv : v x ∈ Ioc a b := hxA
          simp only [indicator_of_mem hxA, indicator_of_mem hxK, indicator_of_mem hxv, one_mul]
        · by_cases hxK : x ∈ K
          · have hxv : v x ∉ Ioc a b := hxA
            simp only [indicator_of_notMem hxA, indicator_of_mem hxK, indicator_of_notMem hxv,
              zero_mul]
          · simp only [indicator_of_notMem hxA, indicator_of_notMem hxK]
      rw [h_eq_ind]
      have h_neg : Tendsto (fun k : ℕ ↦
          ∫ x in K, trapWeight (ε k) a b (v x) * inner ℝ (Y x) (mgradient I v x)
            ∂TauCeti.riemannianVolume I M) atTop
          (𝓝 (∫ x in K, -((Ioc a b).indicator (fun _ ↦ (1 : ℝ)) (v x)) *
            inner ℝ (Y x) (mgradient I v x) ∂TauCeti.riemannianVolume I M)) := by
        refine tendsto_integral_of_dominated_convergence
          (fun x ↦ ‖inner ℝ (Y x) (mgradient I v x)‖) ?_ hK_int_g.norm ?_ ?_
        · intro k
          exact ((continuous_trapWeight (ε k) a b).comp hv.continuous |>.mul
            hgrad_cont).aestronglyMeasurable.restrict
        · intro k
          exact Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
            exact mul_le_of_le_one_left (abs_nonneg _) abs_trapWeight_le_one
        · exact Eventually.of_forall fun x ↦
            (tendsto_trapWeight hab_lt (v x)).mul_const _
      have h_neg' := h_neg.neg
      simp_rw [neg_mul] at h_neg'
      rwa [integral_neg, neg_neg] at h_neg'
    exact ⟨hFL_ii, hFR_ii, tendsto_nhds_unique h_lim_lhs (h_lim_rhs.congr fun k ↦ (hibp k).symm)⟩
  have hFL_loc : LocallyIntegrable FL volume :=
    locallyIntegrable_iff.mpr fun K₀ hK₀ ↦ by
      obtain ⟨N, hN⟩ := hK₀.isBounded.subset_closedBall (0 : ℝ)
      let R := max N 0
      refine ((intervalIntegrable_iff_integrableOn_Icc_of_le
        (by linarith [le_max_right N 0] : -R ≤ R)).mp
          (h_eq_interval (-R) R (by linarith [le_max_right N 0])).1).mono_set fun x hx ↦ ?_
      have hdx := Metric.mem_closedBall.mp (hN hx)
      rw [Real.dist_eq, sub_zero, abs_le] at hdx
      exact ⟨by linarith [le_max_left N 0, hdx.1], by linarith [le_max_left N 0, hdx.2]⟩
  have hFR_loc : LocallyIntegrable FR volume :=
    locallyIntegrable_iff.mpr fun K₀ hK₀ ↦ by
      obtain ⟨N, hN⟩ := hK₀.isBounded.subset_closedBall (0 : ℝ)
      let R := max N 0
      refine ((intervalIntegrable_iff_integrableOn_Icc_of_le
        (by linarith [le_max_right N 0] : -R ≤ R)).mp
          (h_eq_interval (-R) R (by linarith [le_max_right N 0])).2.1).mono_set fun x hx ↦ ?_
      have hdx := Metric.mem_closedBall.mp (hN hx)
      rw [Real.dist_eq, sub_zero, abs_le] at hdx
      exact ⟨by linarith [le_max_left N 0, hdx.1], by linarith [le_max_left N 0, hdx.2]⟩
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hFL_loc,
    LocallyIntegrable.ae_hasDerivAt_integral hFR_loc] with s hsL hsR
  have heq_fn : (fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, FL u) = (fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, FR u) := by
    ext t
    rcases le_total 0 t with ht | ht
    · exact (h_eq_interval 0 t ht).2.2
    · rw [intervalIntegral.integral_symm t 0, intervalIntegral.integral_symm t 0,
        (h_eq_interval t 0 ht).2.2]
  have hdL := hsL 0
  have hdR := hsR 0
  rw [heq_fn] at hdL
  exact hdL.unique hdR

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- **Continuity of sublevel integrals under level-set nullity.** On a boundaryless smooth
Hausdorff `σ`-compact Riemannian manifold, if `v : M → ℝ` is continuous and coercive
(`Tendsto v (cocompact M) atTop`) with `riemannianVolume I M (v ⁻¹' {s}) = 0` for every `s : ℝ`,
then for every continuous `Φ : M → ℝ`, the sublevel integral
`s ↦ ∫ x in {x | v x < s}, Φ x ∂TauCeti.riemannianVolume I M` is continuous on `ℝ`. -/
theorem continuous_setIntegral_sublevel_of_preimage_singleton_null
    {v : M → ℝ} (hv_cont : Continuous v) (hv_proper : Tendsto v (cocompact M) atTop)
    (hv_null : ∀ s : ℝ, TauCeti.riemannianVolume I M (v ⁻¹' {s}) = 0)
    {Φ : M → ℝ} (hΦ : Continuous Φ) :
    Continuous (fun s : ℝ ↦ ∫ x in {x : M | v x < s}, Φ x ∂TauCeti.riemannianVolume I M) := by
  rw [continuous_iff_seqContinuous]
  intro s_seq s₀ hs_lim
  let S : ℝ := s₀ + 1
  have h_ev : ∀ᶠ k : ℕ in atTop, s_seq k < S := hs_lim.eventually (eventually_lt_nhds (by linarith))
  let K := {x : M | v x ≤ S}
  have hK_comp : IsCompact K := isCompact_sublevel_of_tendsto_cocompact_atTop hv_cont hv_proper S
  have hK_int : IntegrableOn Φ K (TauCeti.riemannianVolume I M) :=
    hΦ.continuousOn.integrableOn_compact hK_comp
  let g_seq (k : ℕ) (x : M) : ℝ := if v x < s_seq k then Φ x else 0
  let g₀ (x : M) : ℝ := if v x < s₀ then Φ x else 0
  have h_ind_seq : ∀ᶠ k : ℕ in atTop,
      (∫ x in {x : M | v x < s_seq k}, Φ x ∂TauCeti.riemannianVolume I M) =
        ∫ x in K, g_seq k x ∂TauCeti.riemannianVolume I M := by
    refine h_ev.mono fun k hk ↦ ?_
    have hsub_meas : MeasurableSet {x : M | v x < s_seq k} :=
      (isOpen_Iio.preimage hv_cont).measurableSet
    have hK_meas : MeasurableSet K := (isClosed_Iic.preimage hv_cont).measurableSet
    rw [← integral_indicator hsub_meas, ← setIntegral_eq_integral_of_forall_compl_eq_zero,
      setIntegral_congr_fun hK_meas]
    · intro x _; by_cases hx : v x < s_seq k <;> simp [g_seq, hx]
    · intro x hxK
      have hle : ¬ v x < s_seq k := not_lt.mpr (by
        have hlt : S < v x := not_le.mp hxK
        linarith)
      simp [hle]
  have h_ind₀ : (∫ x in {x : M | v x < s₀}, Φ x ∂TauCeti.riemannianVolume I M) =
      ∫ x in K, g₀ x ∂TauCeti.riemannianVolume I M := by
    have hsub_meas : MeasurableSet {x : M | v x < s₀} :=
      (isOpen_Iio.preimage hv_cont).measurableSet
    have hK_meas : MeasurableSet K := (isClosed_Iic.preimage hv_cont).measurableSet
    rw [← integral_indicator hsub_meas, ← setIntegral_eq_integral_of_forall_compl_eq_zero,
      setIntegral_congr_fun hK_meas]
    · intro x _; by_cases hx : v x < s₀ <;> simp [g₀, hx]
    · intro x hxK
      have hle : ¬ v x < s₀ := not_lt.mpr (by
        have hlt : S < v x := not_le.mp hxK
        linarith)
      simp [hle]
  rw [Function.comp_def]
  simp_rw [h_ind₀]
  refine (tendsto_integral_of_dominated_convergence (fun x ↦ ‖Φ x‖) ?_ hK_int.norm ?_ ?_).congr'
    (h_ind_seq.mono fun _ h ↦ h.symm)
  · intro k
    exact (hΦ.measurable.ite (isOpen_Iio.preimage hv_cont).measurableSet
      measurable_const).aestronglyMeasurable.restrict
  · intro k
    exact Eventually.of_forall fun x ↦ by by_cases hx : v x < s_seq k <;> simp [g_seq, hx]
  · have h_not_lvl : ∀ᵐ x ∂(TauCeti.riemannianVolume I M).restrict K, x ∉ v ⁻¹' {s₀} :=
      ae_restrict_of_ae (ae_iff.mpr (by simpa [Set.preimage] using hv_null s₀))
    filter_upwards [h_not_lvl] with x hxs
    have hne : v x ≠ s₀ := hxs
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hev : ∀ᶠ k : ℕ in atTop, v x < s_seq k := hs_lim.eventually (eventually_gt_nhds hlt)
      refine tendsto_const_nhds.congr' (hev.mono fun k hk ↦ ?_)
      simp [g_seq, g₀, hlt, hk]
    · have hev : ∀ᶠ k : ℕ in atTop, s_seq k < v x := hs_lim.eventually (eventually_lt_nhds hgt)
      refine tendsto_const_nhds.congr' (hev.mono fun k hk ↦ ?_)
      simp [g_seq, g₀, not_lt.mpr hgt.le, not_lt.mpr hk.le]

/-- **Absolute continuity of sublevel integrals under critical-set nullity.** On a smooth
boundaryless Hausdorff `σ`-compact Riemannian manifold of dimension `n ≥ 1`, if `v : M → ℝ` is
`C¹`, coercive (`Tendsto v (cocompact M) atTop`), and satisfies
`TauCeti.riemannianVolume I M {x | mgradient I v x = 0} = 0`, then for every continuous `Φ : M → ℝ`
and all `a ≤ b`,
`∫ x in {v < b}, Φ x - ∫ x in {v < a}, Φ x` equals
`∫ s in a..b, ∫ x in {v = s}, Φ x / ‖mgradient I v x‖`. -/
theorem setIntegral_sublevel_sub_eq_intervalIntegral_fiber [I.Boundaryless]
    [IsRiemannianManifold I M] (hn : 1 ≤ Module.finrank ℝ E) {v : M → ℝ}
    (hv : ContMDiff I 𝓘(ℝ) 1 v) (hv_proper : Tendsto v (cocompact M) atTop)
    (hcrit : TauCeti.riemannianVolume I M {x : M | mgradient I v x = 0} = 0)
    {Φ : M → ℝ} (hΦ : Continuous Φ) {a b : ℝ} (hab : a ≤ b) :
    (∫ x in {x : M | v x < b}, Φ x ∂TauCeti.riemannianVolume I M) -
      (∫ x in {x : M | v x < a}, Φ x ∂TauCeti.riemannianVolume I M) =
      ∫ s in a..b,
        ∫ x in v ⁻¹' {s}, Φ x / ‖mgradient I v x‖ ∂μHE[Module.finrank ℝ E - 1] := by
  set d := Module.finrank ℝ E - 1
  have hv_null (s : ℝ) : TauCeti.riemannianVolume I M (v ⁻¹' {s}) = 0 := by
    have hsub : v ⁻¹' {s} ⊆ {x : M | mgradient I v x = 0} ∪
        (v ⁻¹' {s} ∩ {x : M | mgradient I v x ≠ 0}) := fun x hx ↦ by
      by_cases hg : mgradient I v x = 0
      · exact Or.inl hg
      · exact Or.inr ⟨hx, hg⟩
    exact measure_mono_null hsub <| measure_union_null hcrit
      (riemannianVolume_preimage_singleton_inter_mgradient_ne_zero hn hv s)
  let K := {x : M | v x ≤ b}
  have hK_comp : IsCompact K :=
    isCompact_sublevel_of_tendsto_cocompact_atTop hv.continuous hv_proper b
  have hK_int : IntegrableOn Φ K (TauCeti.riemannianVolume I M) :=
    hΦ.continuousOn.integrableOn_compact hK_comp
  let A : Set M := {x : M | a < v x ∧ v x < b}
  have hA_meas : MeasurableSet A :=
    (isOpen_Ioi.preimage hv.continuous).measurableSet.inter
      (isOpen_Iio.preimage hv.continuous).measurableSet
  have hA_sub_K : A ⊆ K := fun x hx ↦ hx.2.le
  have hlhs_diff :
      (∫ x in {x : M | v x < b}, Φ x ∂TauCeti.riemannianVolume I M) -
        (∫ x in {x : M | v x < a}, Φ x ∂TauCeti.riemannianVolume I M) =
      ∫ x in A, Φ x ∂TauCeti.riemannianVolume I M := by
    have hsub_a : {x : M | v x < a} ⊆ {x : M | v x < b} := fun x hx ↦ lt_of_lt_of_le hx hab
    have hsub_b : {x : M | v x < b} ⊆ K := fun x (hx : v x < b) ↦ hx.le
    have hdiff_set : {x : M | v x < b} \ {x : M | v x < a} =ᵐ[TauCeti.riemannianVolume I M] A := by
      rw [ae_eq_set]
      refine ⟨measure_mono_null (t := v ⁻¹' {a}) (fun x ⟨h1, h2⟩ ↦ ?_) (hv_null a),
        measure_mono_null (t := ∅) (fun x ⟨hx1, hx2⟩ ↦ hx2 ⟨hx1.2, not_lt.mpr hx1.1.le⟩)
          measure_empty⟩
      have h1a : ¬ v x < a := h1.2
      have hle : a ≤ v x := not_lt.mp h1a
      have hnot : ¬ a < v x := fun hgt ↦ h2 ⟨hgt, h1.1⟩
      exact le_antisymm (not_lt.mp hnot) hle
    have hVb : IntegrableOn Φ {x : M | v x < b} (TauCeti.riemannianVolume I M) :=
      hK_int.mono_set hsub_b
    have hVa_meas : MeasurableSet {x : M | v x < a} :=
      (isOpen_Iio.preimage hv.continuous).measurableSet
    rw [← setIntegral_sdiff hVa_meas hVb hsub_a, setIntegral_congr_set hdiff_set]
  let R : Set M := A ∩ {x : M | mgradient I v x ≠ 0}
  have hC_meas : MeasurableSet {x : M | mgradient I v x = 0} := measurableSet_mgradient_eq_zero hv
  have hR_meas : MeasurableSet R := hA_meas.inter hC_meas.compl
  have hRA_ae : R =ᵐ[TauCeti.riemannianVolume I M] A := ae_eq_set.mpr
    ⟨measure_mono_null (t := ∅) (fun _ h ↦ h.2 h.1.1) measure_empty,
     measure_mono_null (fun x ⟨hxA, hxR⟩ ↦ by
       by_contra hne; exact hxR ⟨hxA, hne⟩) hcrit⟩
  let φ : M → ℝ := fun x ↦ Φ x / ‖mgradient I v x‖
  have hφ_meas : Measurable φ :=
    hΦ.measurable.div (continuous_norm_mgradient hv).measurable
  have hmul_eq : ∀ x ∈ R, ‖mgradient I v x‖ * φ x = Φ x := fun x hx ↦ by
    have hn0 : ‖mgradient I v x‖ ≠ 0 := norm_ne_zero_iff.mpr hx.2
    dsimp only [φ]; field_simp [hn0]
  have hR_int : IntegrableOn (fun x ↦ ‖mgradient I v x‖ * φ x) R (TauCeti.riemannianVolume I M) :=
    ((hK_int.mono_set (inter_subset_left.trans hA_sub_K))).congr_fun
      (fun x hx ↦ (hmul_eq x hx).symm) hR_meas
  have hcoarea := setIntegral_norm_mgradient_mul_eq_integral_fiber_euclideanHausdorffMeasure
    hn hv hR_meas hφ_meas.aestronglyMeasurable hR_int
  have hcrit_fib := ae_fiber_null_of_riemannianVolume_eq_zero hn hv hcrit
  have hae_fib_eq : (fun s : ℝ ↦ ∫ x in R ∩ v ⁻¹' {s}, φ x ∂μHE[d]) =ᵐ[volume]
      fun s : ℝ ↦ (Ioo a b).indicator
        (fun s ↦ ∫ x in v ⁻¹' {s}, φ x ∂μHE[d]) s := by
    filter_upwards [hcrit_fib] with s hs_crit
    by_cases hs : s ∈ Ioo a b
    · have h_restrict : (μHE[d]).restrict (R ∩ v ⁻¹' {s}) =
          (μHE[d]).restrict (v ⁻¹' {s}) := by
        refine Measure.restrict_congr_set <| ae_eq_set.mpr ⟨?_, ?_⟩
        · exact measure_mono_null (t := ∅) (fun _ h ↦ h.2 h.1.2) measure_empty
        · refine measure_mono_null (fun x ⟨hxs, hxR⟩ ↦ ?_) hs_crit
          have hvx : v x = s := hxs
          have hmemA : x ∈ A := ⟨hvx ▸ hs.1, hvx ▸ hs.2⟩
          by_contra hnc
          exact hxR ⟨⟨hmemA, fun hg ↦ hnc ⟨hg, hxs⟩⟩, hxs⟩
      rw [indicator_of_mem hs, h_restrict]
    · have hRs : R ∩ v ⁻¹' {s} = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun x ⟨⟨hxA, _⟩, hxs⟩ ↦ hs (hxs ▸ hxA)
      rw [indicator_of_notMem hs, hRs, setIntegral_empty]
  have hR_eq_Φ : ∫ x in R, ‖mgradient I v x‖ * φ x ∂TauCeti.riemannianVolume I M =
      ∫ x in R, Φ x ∂TauCeti.riemannianVolume I M :=
    setIntegral_congr_fun hR_meas hmul_eq
  rw [hlhs_diff, ← setIntegral_congr_set hRA_ae, ← hR_eq_Φ, hcoarea,
    integral_congr_ae hae_fib_eq, integral_indicator measurableSet_Ioo,
    restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le hab]

end SublevelDivergence

/-! ### 2. Concrete Euclidean quadratic witnesses (`1 ≤ n`) -/

section Witnesses

private lemma riemannianVolume_euclideanSpace_eq_volume (n : ℕ) :
    let _ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
        (fun x : EuclideanSpace ℝ (Fin n) ↦ TangentSpace (𝓡 n) x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
        (IB := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (n := ω)
    TauCeti.riemannianVolume (𝓡 n) (EuclideanSpace ℝ (Fin n)) = volume := by
  intro _
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  refine Measure.ext fun s hs ↦ ?_
  have hcov := b.setLIntegral_riemannianVolume_image_of_injOn (I := 𝓡 n)
    (M := EuclideanSpace ℝ (Fin n)) rfl hs injective_id.injOn
    (fun _ _ ↦ mdifferentiableAt_id) (fun _ ↦ 1)
  have hjac (x : EuclideanSpace ℝ (Fin n)) :
      TauCeti.riemannianJacobian (I := 𝓡 n) b (@id (EuclideanSpace ℝ (Fin n))) x = 1 := by
    rw [TauCeti.riemannianJacobian_eq_sqrt_det_gram]
    have hgram : Matrix.gram ℝ (fun i : Fin n ↦
        mfderiv (𝓡 n) (𝓡 n) (@id (EuclideanSpace ℝ (Fin n))) x (b i)) = 1 := by
      ext i j
      rw [Matrix.gram_apply, Matrix.one_apply, mfderiv_id]
      exact (orthonormal_iff_ite.1 (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal) i j
    rw [hgram, Matrix.det_one, Real.sqrt_one]
  simp only [image_id, setLIntegral_one, mul_one] at hcov
  rw [hcov, setLIntegral_congr_fun hs (fun x _ ↦ by rw [hjac x, ENNReal.ofReal_one]),
    setLIntegral_one, (EuclideanSpace.basisFun (Fin n) ℝ).addHaar_eq_volume]

/-- **Witness 1 (Critical and level-set nullity for `‖x‖²` on `ℝⁿ`, `1 ≤ n`).** Both the
critical locus `{x | mgradient (𝓡 n) (fun y ↦ ‖y‖ ^ 2) x = 0}` and every level sphere
`(fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) ⁻¹' {s}` have Riemannian volume zero. -/
theorem riemannianVolume_crit_and_level_norm_sq_euclideanSpace_eq_zero {n : ℕ} (hn : 1 ≤ n)
    (s : ℝ) :
    let _ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
        (fun x : EuclideanSpace ℝ (Fin n) ↦ TangentSpace (𝓡 n) x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
        (IB := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (n := ω)
    TauCeti.riemannianVolume (𝓡 n) (EuclideanSpace ℝ (Fin n))
        {x | mgradient (𝓡 n) (fun y ↦ ‖y‖ ^ 2) x = 0} = 0 ∧
      TauCeti.riemannianVolume (𝓡 n) (EuclideanSpace ℝ (Fin n))
        ((fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) ⁻¹' {s}) = 0 := by
  intro _
  have hcd : ContMDiff (𝓡 n) 𝓘(ℝ) 2 (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) :=
    contMDiff_iff_contDiff.mpr (contDiff_norm_sq ℝ)
  have hlap : ∀ x : EuclideanSpace ℝ (Fin n),
      laplaceBeltrami (𝓡 n) (fun y ↦ ‖y‖ ^ 2) x ≠ 0 := fun x ↦ by
    rw [laplaceBeltrami_norm_sq x, finrank_euclideanSpace_fin]
    positivity
  have hn_dim : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    simpa [finrank_euclideanSpace_fin] using hn
  exact ⟨riemannianVolume_setOf_mgradient_eq_zero_of_laplaceBeltrami_ne_zero hcd hlap,
    riemannianVolume_preimage_singleton_of_laplaceBeltrami_ne_zero hn_dim hcd hlap s⟩

/-- **Witness 2 (Euclidean coarea identity on balls for `‖x‖²`, `1 ≤ n`).** Integrating
`2 * ‖x‖` over `Metric.ball 0 R` against Lebesgue volume equals the integral over `s ∈ (0, R²)` of
the codimension-one Euclidean Hausdorff measure of the sphere `{x | ‖x‖ ^ 2 = s}`. -/
theorem setIntegral_ball_two_mul_norm_eq_setIntegral_fiber_norm_sq {n : ℕ} (hn : 1 ≤ n)
    {R : ℝ} (hR : 0 < R) :
    2 * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R, ‖x‖ =
      ∫ s in Ioo (0 : ℝ) (R ^ 2),
        (μHE[n - 1] : Measure (EuclideanSpace ℝ (Fin n))).real {x | ‖x‖ ^ 2 = s} := by
  let _ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
      (fun x : EuclideanSpace ℝ (Fin n) ↦ TangentSpace (𝓡 n) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (n := ω)
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ‖y‖ ^ 2
  have hf : ContMDiff (𝓡 n) 𝓘(ℝ) 1 f :=
    contMDiff_iff_contDiff.mpr (contDiff_norm_sq ℝ)
  have hn_dim : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    simpa [finrank_euclideanSpace_fin] using hn
  have hd_dim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - 1 = n - 1 := by
    rw [finrank_euclideanSpace_fin]
  have hgrad (x : EuclideanSpace ℝ (Fin n)) : ‖mgradient (𝓡 n) f x‖ = 2 * ‖x‖ := by
    have hsm : (NormedSpace.fromTangentSpace x (mgradient (𝓡 n) f x) :
        EuclideanSpace ℝ (Fin n)) = (2 : ℝ) • x := by
      have h0 : mgradient (𝓡 n) f x = (2 : ℕ) • x := mgradient_norm_sq_model_space x
      change (mgradient (𝓡 n) f x : EuclideanSpace ℝ (Fin n)) = (2 : ℕ) • x at h0
      rw [h0, two_smul, two_smul]; rfl
    rw [norm_tangentSpace_vectorSpace, hsm, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hint : IntegrableOn (fun x ↦ ‖mgradient (𝓡 n) f x‖ * (1 : ℝ))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)
      (TauCeti.riemannianVolume (𝓡 n) (EuclideanSpace ℝ (Fin n))) := by
    rw [riemannianVolume_euclideanSpace_eq_volume]
    refine (continuous_norm.const_mul 2).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 R) |>.mono_set Metric.ball_subset_closedBall |>.congr_fun
      (fun x _ ↦ by simp [hgrad x]) Metric.isOpen_ball.measurableSet
  have hcoarea := setIntegral_norm_mgradient_mul_eq_integral_fiber_euclideanHausdorffMeasure
    hn_dim hf Metric.isOpen_ball.measurableSet (φ := fun _ ↦ (1 : ℝ))
    aestronglyMeasurable_const hint
  have hlhs : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
      ‖mgradient (𝓡 n) f x‖ * (1 : ℝ) ∂TauCeti.riemannianVolume (𝓡 n) (EuclideanSpace ℝ (Fin n)) =
      2 * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R, ‖x‖ := by
    rw [riemannianVolume_euclideanSpace_eq_volume, ← integral_const_mul]
    exact setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun x _ ↦ by
      rw [mul_one, hgrad x]
  rw [hlhs] at hcoarea
  rw [hcoarea, ← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae ?_
  have hne0 : ∀ᵐ s : ℝ, s ≠ 0 := ae_iff.mpr (by simp)
  filter_upwards [hne0] with s hs0
  simp_rw [hd_dim, setIntegral_const, smul_eq_mul, mul_one]
  by_cases hs : s ∈ Ioo (0 : ℝ) (R ^ 2)
  · have hset : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R ∩ f ⁻¹' {s} = {x | ‖x‖ ^ 2 = s} := by
      ext x
      simp only [mem_inter_iff, Metric.mem_ball, dist_zero_right, mem_preimage, mem_singleton_iff,
        f, mem_ofPred_eq]
      refine ⟨fun h ↦ h.2, fun hx ↦ ⟨?_, hx⟩⟩
      rw [← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_sq hR.le, hx]
      exact Real.sqrt_lt_sqrt hs.1.le hs.2
    rw [indicator_of_mem hs, hset]
  · have hset : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R ∩ f ⁻¹' {s} = ∅ := by
      ext x
      simp only [mem_inter_iff, Metric.mem_ball, dist_zero_right, mem_preimage, mem_singleton_iff,
        f, mem_empty_iff_false, iff_false, not_and]
      intro hxR hxs
      apply hs
      refine ⟨?_, ?_⟩
      · have hnn : 0 ≤ s := hxs ▸ sq_nonneg ‖x‖
        exact lt_of_le_of_ne hnn hs0.symm
      · rw [← hxs]
        exact pow_lt_pow_left₀ hxR (norm_nonneg x) two_ne_zero
    rw [indicator_of_notMem hs, hset]
    simp

/-- **Witness 3 (Euclidean sublevel divergence identity for `‖x‖²` and `Y x = x`, `1 ≤ n`).**
Applying `ae_integral_sublevel_divergence_eq_fiber_inner` gives, for Lebesgue-almost every
`s > 0`, `n * volume.real {x | ‖x‖ ^ 2 < s} = √s * μHE[n - 1].real {x | ‖x‖ ^ 2 = s}`. -/
theorem ae_mul_volume_sublevel_norm_sq_eq_sqrt_mul_area_euclideanSpace {n : ℕ} (hn : 1 ≤ n) :
    ∀ᵐ s : ℝ, 0 < s →
      (n : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin n))).real {x | ‖x‖ ^ 2 < s} =
        Real.sqrt s *
          (μHE[n - 1] : Measure (EuclideanSpace ℝ (Fin n))).real {x | ‖x‖ ^ 2 = s} := by
  let _ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
      (fun x : EuclideanSpace ℝ (Fin n) ↦ TangentSpace (𝓡 n) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (n := ω)
  let v : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ‖x‖ ^ 2
  let Y : (x : EuclideanSpace ℝ (Fin n)) → TangentSpace (𝓡 n) x := fun x ↦ x
  have hv : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ v :=
    contMDiff_iff_contDiff.mpr (contDiff_norm_sq ℝ)
  have hv_proper : Tendsto v (cocompact (EuclideanSpace ℝ (Fin n))) atTop := by
    rw [← Metric.cobounded_eq_cocompact]
    exact (tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cobounded_atTop
  have hY : ContMDiff (𝓡 n) (𝓡 n).tangent 1 (T% Y) :=
    (contMDiff_vectorSpace_iff_contDiff (V := Y)).mpr contDiff_id
  have hn_dim : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    simpa [finrank_euclideanSpace_fin] using hn
  have hd_dim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - 1 = n - 1 := by
    rw [finrank_euclideanSpace_fin]
  have hdiv (x : EuclideanSpace ℝ (Fin n)) :
      divergence (𝓡 n) Y x = (n : ℝ) := by
    have hd := divergence_eq_trace_fderiv_model_space (F := EuclideanSpace ℝ (Fin n))
      (V := Y) (x := x) differentiableAt_id
    change divergence (𝓡 n) Y x = _ at hd
    rw [hd]
    have hfd : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ (Y y : EuclideanSpace ℝ (Fin n))) x =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := fderiv_id
    change LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
        (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦
          (Y y : EuclideanSpace ℝ (Fin n))) x).toLinearMap = (n : ℝ)
    rw [hfd]
    simp
  have hae := ae_integral_sublevel_divergence_eq_fiber_inner hn_dim hv hv_proper Y hY
  filter_upwards [hae] with s hs_eq hs_pos
  have hlhs : ∫ x in {x : EuclideanSpace ℝ (Fin n) | v x < s}, divergence (𝓡 n) Y x
      ∂TauCeti.riemannianVolume (𝓡 n) (EuclideanSpace ℝ (Fin n)) =
      (n : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin n))).real {x | ‖x‖ ^ 2 < s} := by
    have hsub_meas : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | v x < s} :=
      (isOpen_Iio.preimage hv.continuous).measurableSet
    rw [riemannianVolume_euclideanSpace_eq_volume, setIntegral_congr_fun hsub_meas
      (fun x _ ↦ hdiv x), setIntegral_const, smul_eq_mul, mul_comm]
  have hrhs : ∫ x in v ⁻¹' {s}, inner ℝ (Y x) (‖mgradient (𝓡 n) v x‖⁻¹ • mgradient (𝓡 n) v x)
      ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - 1] =
      Real.sqrt s *
        (μHE[n - 1] : Measure (EuclideanSpace ℝ (Fin n))).real {x | ‖x‖ ^ 2 = s} := by
    have hinner_pt : ∀ x ∈ v ⁻¹' {s},
        inner ℝ (Y x) (‖mgradient (𝓡 n) v x‖⁻¹ • mgradient (𝓡 n) v x) = Real.sqrt s := by
      intro x hx
      have hxs : ‖x‖ ^ 2 = s := hx
      have hx_norm : ‖x‖ = Real.sqrt s := by
        rw [← Real.sqrt_sq (norm_nonneg x), hxs]
      have hx0 : ‖x‖ ≠ 0 := by rw [hx_norm]; exact (Real.sqrt_pos.mpr hs_pos).ne'
      have hgrad_pt : (NormedSpace.fromTangentSpace x (mgradient (𝓡 n) v x) :
          EuclideanSpace ℝ (Fin n)) = (2 : ℝ) • x := by
        have h0 : mgradient (𝓡 n) v x = (2 : ℕ) • x := mgradient_norm_sq_model_space x
        change (mgradient (𝓡 n) v x : EuclideanSpace ℝ (Fin n)) = (2 : ℕ) • x at h0
        rw [h0, two_smul, two_smul]; rfl
      have hnorm_pt : ‖mgradient (𝓡 n) v x‖ = 2 * ‖x‖ := by
        rw [norm_tangentSpace_vectorSpace, hgrad_pt, norm_smul,
          Real.norm_of_nonneg (by positivity)]
      have h_inner_eq : inner ℝ (Y x) (‖mgradient (𝓡 n) v x‖⁻¹ • mgradient (𝓡 n) v x) =
          inner ℝ x ((2 * ‖x‖)⁻¹ • ((2 : ℝ) • x)) := by
        rw [hnorm_pt, inner_tangentSpace_vectorSpace]
        have h_sm : NormedSpace.fromTangentSpace x
            ((2 * ‖x‖)⁻¹ • mgradient (𝓡 n) v x) = (2 * ‖x‖)⁻¹ • ((2 : ℝ) • x) := by
          rw [map_smul, hgrad_pt]
        rw [h_sm]; rfl
      rw [h_inner_eq, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq]
      calc (2 * ‖x‖)⁻¹ * (2 * ‖x‖ ^ 2) = ‖x‖ := by field_simp [hx0]
        _ = Real.sqrt s := hx_norm
    rw [setIntegral_congr_fun ((measurableSet_singleton s).preimage hv.continuous.measurable)
        hinner_pt, hd_dim, setIntegral_const, smul_eq_mul, mul_comm]
    rfl
  rw [← hlhs, ← hrhs]
  exact hs_eq

end Witnesses

end TauCeti.Manifold
