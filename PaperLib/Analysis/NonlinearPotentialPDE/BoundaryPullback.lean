module

public import PaperLib.Analysis.NonlinearPotentialPDE.BoundaryMetric

import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.Analysis.Sobolev.WeakDeriv.Limit
import TauCeti.Geometry.Manifold.Boundary.Derivative
import TauCeti.Geometry.Manifold.Boundary.Model
import TauCeti.Geometry.Manifold.Riemannian.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Boundary Chart Pullback and Even Reflection PDE

This module bridges a global weak Neumann `p`-Laplace eigenpair on a compact smooth Riemannian
manifold with boundary `(M, ∂M)` and the reflected straightened Euclidean metric `p`-Laplace
equation on full balls `ball 0 R`:

1. **Half-space chart transplantation** (`exists_contMDiff_comp_extChartAt_symm_eq_halfSpace`,
   `ae_restrict_of_ae_comp_straightened`): transplants compactly supported `C^m` Euclidean maps
   whose upper-half-space support lies in `(extChartAt (𝓡∂ (n + 1)) c).target` onto `M`, and
   transfers a.e. identities back from straightened half-balls to `riemannianVolume`.
2. **Reflected boundary pullback** (`exists_boundary_chart_weakMetricPLaplace`): pulls a global
   weak Neumann `p`-Laplace eigenpair back to a `W^{1,p}(ball 0 R)` weak solution of the reflected
   metric `p`-Laplace equation across `{z 0 = 0}`.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Manifold Matrix NNReal

namespace TauCeti.Manifold

/-! ### 1. Half-Space Chart Transplantation and Measure Transfer -/

section HalfSpaceTransplant

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M]

/-- Half-space variant of `exists_contMDiff_comp_extChartAt_symm_eq`: if `w` is `C^m` with compact
support and `tsupport w ∩ {y | 0 ≤ y 0} ⊆ (extChartAt (𝓡∂ (n + 1)) c).target`, then extending
`w ∘ extChartAt (𝓡∂ (n + 1)) c` by zero outside the chart source produces a global `C^m` map on
`M` with compact support matching `w` on the chart target. -/
theorem exists_contMDiff_comp_extChartAt_symm_eq_halfSpace {m : ℕ∞ω} [T2Space M]
    [IsManifold (𝓡∂ (n + 1)) m M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {c : M} {w : EuclideanSpace ℝ (Fin (n + 1)) → F}
    (hw : ContDiff ℝ m w) (hwc : HasCompactSupport w)
    (hwt : tsupport w ∩ {y : EuclideanSpace ℝ (Fin (n + 1)) | 0 ≤ y 0} ⊆
      (extChartAt (𝓡∂ (n + 1)) c).target) :
    ∃ u : M → F, ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, F) m u ∧ HasCompactSupport u ∧
      tsupport u ⊆ (extChartAt (𝓡∂ (n + 1)) c).symm ''
        (tsupport w ∩ {y : EuclideanSpace ℝ (Fin (n + 1)) | 0 ≤ y 0}) ∧
      ∀ y ∈ (extChartAt (𝓡∂ (n + 1)) c).target, u ((extChartAt (𝓡∂ (n + 1)) c).symm y) = w y := by
  let φ := extChartAt (𝓡∂ (n + 1)) c
  let K₀ : Set (EuclideanSpace ℝ (Fin (n + 1))) := tsupport w ∩ {y | 0 ≤ y 0}
  have hK₀_comp : IsCompact K₀ :=
    hwc.isCompact.inter_right
      (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin (n + 1))).continuous)
  have hK : IsCompact (φ.symm '' K₀) :=
    hK₀_comp.image_of_continuousOn ((continuousOn_extChartAt_symm c).mono hwt)
  let u : M → F := φ.source.indicator (w ∘ φ)
  have hsupp : tsupport u ⊆ φ.symm '' K₀ := by
    refine closure_minimal (fun x hx ↦ ?_) hK.isClosed
    by_cases hxs : x ∈ φ.source
    · have hx' : w (φ x) ≠ 0 := (by simpa [u] using hx : x ∈ φ.source ∧ w (φ x) ≠ 0).2
      have hφ0 : 0 ≤ (φ x) 0 := by
        have hmem : φ x ∈ range (𝓡∂ (n + 1)) := extChartAt_target_subset_range c (φ.map_source hxs)
        rwa [range_modelWithCornersEuclideanHalfSpace (n + 1)] at hmem
      exact ⟨φ x, ⟨subset_tsupport _ hx', hφ0⟩, φ.left_inv hxs⟩
    · exact absurd (by simp [u, Set.indicator_of_notMem hxs]) hx
  refine ⟨u, contMDiff_of_tsupport fun x hx ↦ ?_, hK.of_isClosed_subset (isClosed_tsupport u) hsupp,
    hsupp, fun y hy ↦ ?_⟩
  · obtain ⟨y, hy, rfl⟩ := hsupp hx
    have hxs : φ.symm y ∈ φ.source := φ.map_target (hwt hy)
    refine ContMDiffAt.congr_of_eventuallyEq (f := w ∘ φ) ?_
      (Filter.eventually_of_mem ((isOpen_extChartAt_source c).mem_nhds hxs) fun z hz ↦
        Set.indicator_of_mem hz (w ∘ φ))
    exact hw.contMDiff.contMDiffAt.comp _
      (contMDiffAt_extChartAt' (by rwa [extChartAt_source] at hxs))
  · change u (φ.symm y) = w y
    simp only [u, Set.indicator_of_mem (φ.map_target hy), Function.comp_apply, φ.right_inv hy]

variable [CompactSpace M] [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]

local instance instContRiem1_BoundaryPullback :
    IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1)))
      (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓡∂ (n + 1)) (n := ∞) (F := EuclideanSpace ℝ (Fin (n + 1)))
    (V := fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)

/-- Transfer an a.e. property on a straightened ball `ball 0 r` back to `riemannianVolume` on the
open boundary neighborhood `φ.source ∩ φ ⁻¹' (H '' ball 0 r)`. -/
theorem ae_restrict_of_ae_comp_straightened (p₀ : M)
    {H : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (n + 1))) (EuclideanSpace ℝ (Fin (n + 1)))}
    {r : ℝ}
    (hH_src : ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r ⊆ H.source)
    (hH_tgt : H '' ({z : EuclideanSpace ℝ (Fin (n + 1)) | 0 ≤ z 0} ∩
      ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r) ⊆ (extChartAt (𝓡∂ (n + 1)) p₀).target)
    (hH_zero : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r, (H z) 0 = z 0)
    (hH_diff : DifferentiableOn ℝ H (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r))
    {P : M → Prop}
    (hP : ∀ᵐ z ∂(volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r)),
      P ((extChartAt (𝓡∂ (n + 1)) p₀).symm (H (foldHalfSpace z)))) :
    let U : Set M := (extChartAt (𝓡∂ (n + 1)) p₀).source ∩
      (extChartAt (𝓡∂ (n + 1)) p₀) ⁻¹' (H '' ball 0 r)
    ∀ᵐ x ∂((TauCeti.riemannianVolume (𝓡∂ (n + 1)) M).restrict U), P x := by
  intro U
  let φ := extChartAt (𝓡∂ (n + 1)) p₀
  have hH_open : IsOpen (H '' ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r) :=
    H.isOpen_image_of_subset_source isOpen_ball hH_src
  have hU_open : IsOpen U := isOpen_extChartAt_preimage' p₀ hH_open
  have hU_sub : U ⊆ φ.source := inter_subset_left
  have hU_img : φ '' U = H '' ({z : EuclideanSpace ℝ (Fin (n + 1)) | 0 ≤ z 0} ∩ ball 0 r) := by
    ext y
    constructor
    · rintro ⟨x, ⟨hxs, hxH⟩, rfl⟩
      obtain ⟨z, hzB, hzEq⟩ := hxH
      have hy0 : 0 ≤ (φ x) 0 := by
        have hmem : φ x ∈ range (𝓡∂ (n + 1)) := extChartAt_target_subset_range p₀ (φ.map_source hxs)
        rwa [range_modelWithCornersEuclideanHalfSpace (n + 1)] at hmem
      have hz0 : 0 ≤ z 0 := by rw [← hH_zero z hzB, hzEq]; exact hy0
      exact ⟨z, ⟨hz0, hzB⟩, hzEq⟩
    · rintro ⟨z, ⟨hz0, hzB⟩, rfl⟩
      have hyt : H z ∈ φ.target := hH_tgt ⟨z, ⟨hz0, hzB⟩, rfl⟩
      refine ⟨φ.symm (H z), ⟨φ.map_target hyt, ?_⟩, φ.right_inv hyt⟩
      change φ (φ.symm (H z)) ∈ H '' ball 0 r
      rw [φ.right_inv hyt]
      exact ⟨z, hzB, rfl⟩
  refine ae_restrict_of_ae_comp_extChartAt_symm p₀ hU_sub hU_open.measurableSet ?_
  rw [hU_img]
  let Spos : Set (EuclideanSpace ℝ (Fin (n + 1))) := {z | 0 < z 0} ∩ ball 0 r
  have hSpos_open : IsOpen Spos :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin (n + 1))).continuous).inter
      isOpen_ball
  have hSpos_sub : Spos ⊆ ball 0 r := inter_subset_right
  have hSpos_ae : volume (H '' ({z : EuclideanSpace ℝ (Fin (n + 1)) | 0 ≤ z 0} ∩ ball 0 r) \
      H '' Spos) = 0 := by
    refine measure_mono_null (fun y hy ↦ ?_) (volume_hyperplane_zero (n := n))
    obtain ⟨⟨z, ⟨hz0, hzB⟩, rfl⟩, hnot⟩ := hy
    change (H z) 0 = 0
    rw [hH_zero z hzB]
    rcases lt_or_eq_of_le (show 0 ≤ z 0 from hz0) with hlt | heq
    · exact absurd ⟨z, ⟨hlt, hzB⟩, rfl⟩ hnot
    · exact heq.symm
  have hset_eq : (H '' Spos : Set (EuclideanSpace ℝ (Fin (n + 1)))) =ᵐ[volume]
      H '' ({z : EuclideanSpace ℝ (Fin (n + 1)) | 0 ≤ z 0} ∩ ball 0 r) :=
    Filter.EventuallyEqSet.symm (ae_eq_set.mpr ⟨hSpos_ae, by
      rw [sdiff_eq_empty.mpr (image_mono (inter_subset_inter_left _
        fun (z : EuclideanSpace ℝ (Fin (n + 1))) hz ↦
          show z ∈ {w : EuclideanSpace ℝ (Fin (n + 1)) | 0 ≤ w 0} from
            (show 0 < z 0 from hz).le)), measure_empty]⟩)
  rw [← Measure.restrict_congr_set hset_eq]
  let A : Set (EuclideanSpace ℝ (Fin (n + 1))) := {z ∈ Spos | ¬P (φ.symm (H z))}
  have hA_zero : volume A = 0 := by
    have hP_pos : ∀ᵐ z ∂(volume.restrict Spos), P (φ.symm (H z)) := by
      have h1 : ∀ᵐ z ∂(volume.restrict Spos), P (φ.symm (H (foldHalfSpace z))) :=
        ae_restrict_of_ae_restrict_of_subset hSpos_sub hP
      filter_upwards [ae_restrict_mem hSpos_open.measurableSet, h1] with z hz hPz
      rwa [foldHalfSpace_of_nonneg (show 0 ≤ z 0 from (show 0 < z 0 from hz.1).le)] at hPz
    rw [ae_iff, Measure.restrict_apply' hSpos_open.measurableSet] at hP_pos
    convert hP_pos using 2
    ext z; simp [A, and_comm]
  let Am : Set (EuclideanSpace ℝ (Fin (n + 1))) := toMeasurable volume A
  have hAm_meas : MeasurableSet (Spos ∩ Am) :=
    hSpos_open.measurableSet.inter (measurableSet_toMeasurable volume A)
  have hAm_zero : volume (Spos ∩ Am) = 0 :=
    measure_mono_null inter_subset_right ((measure_toMeasurable A).trans hA_zero)
  have himg_zero : volume (H '' (Spos ∩ Am)) = 0 := by
    have h1 := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hAm_meas
      (fun z hz ↦ (hH_diff z (hSpos_sub hz.1)).hasFDerivWithinAt.mono
        (inter_subset_left.trans hSpos_sub))
      (H.injOn.mono ((inter_subset_left.trans hSpos_sub).trans hH_src)) (fun _ ↦ (1 : ℝ≥0∞))
    rw [setLIntegral_one, Measure.restrict_eq_zero.mpr hAm_zero, lintegral_zero_measure] at h1
    exact h1
  rw [ae_iff, Measure.restrict_apply'
    (H.isOpen_image_of_subset_source hSpos_open (hSpos_sub.trans hH_src)).measurableSet]
  refine measure_mono_null (fun y hy ↦ ?_) himg_zero
  obtain ⟨hnotP, ⟨z, hzS, rfl⟩⟩ := hy
  exact ⟨z, ⟨hzS, subset_toMeasurable volume A ⟨hzS, hnotP⟩⟩, rfl⟩

end HalfSpaceTransplant

/-! ### 2. Reflected Boundary `W^{1,p}` Pullback and Weak Metric `p`-Laplace Equation -/

section ReflectedPullback

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [CompactSpace M] [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]

local instance instContRiem2_BoundaryPullback :
    IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1)))
      (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓡∂ (n + 1)) (n := ∞) (F := EuclideanSpace ℝ (Fin (n + 1)))
    (V := fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)

private lemma innerSL_comp_eq_adjoint {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (ξ : E) (L : E →L[ℝ] E) :
    (innerSL ℝ ξ).comp L = innerSL ℝ (L.adjoint ξ) :=
  ContinuousLinearMap.ext fun w ↦ by
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      ContinuousLinearMap.adjoint_inner_left]

private lemma reflectHalfSpaceCLM_image_Spos (R : ℝ) :
    reflectHalfSpaceCLM '' ({z : EuclideanSpace ℝ (Fin (n + 1)) | 0 < z 0} ∩ ball 0 R) =
      {z : EuclideanSpace ℝ (Fin (n + 1)) | z 0 < 0} ∩ ball 0 R := by
  ext z
  constructor
  · rintro ⟨w, ⟨hw0, hwB⟩, rfl⟩
    exact ⟨by change reflectHalfSpaceCLM w 0 < 0; rw [reflectHalfSpaceCLM_apply_zero]
              linarith [show 0 < w 0 from hw0],
      by rwa [reflectHalfSpaceCLM_mem_ball_iff]⟩
  · rintro ⟨hz0, hzB⟩
    refine ⟨reflectHalfSpaceCLM z, ⟨?_, by rwa [reflectHalfSpaceCLM_mem_ball_iff]⟩,
      reflectHalfSpaceCLM_involutive z⟩
    change 0 < reflectHalfSpaceCLM z 0; rw [reflectHalfSpaceCLM_apply_zero]
    linarith [show z 0 < 0 from hz0]

private lemma integrableOn_comp_reflect_Spos (R : ℝ) {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hf : IntegrableOn f ({z : EuclideanSpace ℝ (Fin (n + 1)) | z 0 < 0} ∩ ball 0 R) volume) :
    IntegrableOn (fun z ↦ f (reflectHalfSpaceCLM z))
      ({z : EuclideanSpace ℝ (Fin (n + 1)) | 0 < z 0} ∩ ball 0 R) volume := by
  have hSpos_open : IsOpen ({z : EuclideanSpace ℝ (Fin (n + 1)) | 0 < z 0} ∩ ball 0 R) :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin (n + 1))).continuous).inter
      isOpen_ball
  have h1 := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    hSpos_open.measurableSet
    (f := (reflectHalfSpaceCLM (n := n) : _ → _))
    (f' := fun _ ↦ reflectHalfSpaceCLM (n := n))
    (fun _ _ ↦ reflectHalfSpaceCLM.hasFDerivAt.hasFDerivWithinAt)
    (fun _ _ _ _ h ↦ by simpa using congrArg reflectHalfSpaceCLM h) f).mp
    (by rw [reflectHalfSpaceCLM_image_Spos R]; exact hf)
  refine h1.congr_fun (fun z _ ↦ ?_) hSpos_open.measurableSet
  change |LinearMap.det (reflectHalfSpaceCLM (n := n)).toLinearMap| • _ = _
  rw [abs_det_reflectHalfSpaceCLM, one_smul]

private lemma setLIntegral_reflect_Sneg (R : ℝ)
    (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ≥0∞) :
    ∫⁻ z in ({z : EuclideanSpace ℝ (Fin (n + 1)) | z 0 < 0} ∩ ball 0 R), f z =
      ∫⁻ z in ({z : EuclideanSpace ℝ (Fin (n + 1)) | 0 < z 0} ∩ ball 0 R),
        f (reflectHalfSpaceCLM z) := by
  have hSpos_open : IsOpen ({z : EuclideanSpace ℝ (Fin (n + 1)) | 0 < z 0} ∩ ball 0 R) :=
    (isOpen_lt continuous_const
      (EuclideanSpace.proj (0 : Fin (n + 1))).continuous).inter isOpen_ball
  rw [← reflectHalfSpaceCLM_image_Spos R,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hSpos_open.measurableSet
      (fun z _ ↦ reflectHalfSpaceCLM.hasFDerivAt.hasFDerivWithinAt)
      (fun _ _ _ _ h ↦ by simpa using congrArg reflectHalfSpaceCLM h) f]
  refine setLIntegral_congr_fun hSpos_open.measurableSet fun z _ ↦ ?_
  change ENNReal.ofReal |LinearMap.det (reflectHalfSpaceCLM (n := n)).toLinearMap| * _ = _
  rw [abs_det_reflectHalfSpaceCLM, ENNReal.ofReal_one, one_mul]

private lemma setIntegral_reflect_Sneg (R : ℝ)
    (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) :
    ∫ z in ({z : EuclideanSpace ℝ (Fin (n + 1)) | z 0 < 0} ∩ ball 0 R), f z =
      ∫ z in ({z : EuclideanSpace ℝ (Fin (n + 1)) | 0 < z 0} ∩ ball 0 R),
        f (reflectHalfSpaceCLM z) := by
  have hSpos_open : IsOpen ({z : EuclideanSpace ℝ (Fin (n + 1)) | 0 < z 0} ∩ ball 0 R) :=
    (isOpen_lt continuous_const
      (EuclideanSpace.proj (0 : Fin (n + 1))).continuous).inter isOpen_ball
  rw [← reflectHalfSpaceCLM_image_Spos R,
    integral_image_eq_integral_abs_det_fderiv_smul volume hSpos_open.measurableSet
      (fun z _ ↦ reflectHalfSpaceCLM.hasFDerivAt.hasFDerivWithinAt)
      (fun _ _ _ _ h ↦ by simpa using congrArg reflectHalfSpaceCLM h) f]
  refine setIntegral_congr_fun hSpos_open.measurableSet fun z _ ↦ ?_
  change |LinearMap.det (reflectHalfSpaceCLM (n := n)).toLinearMap| • _ = _
  rw [abs_det_reflectHalfSpaceCLM, one_smul]

private lemma ball_ae_eq_Spos_union_Sneg (R : ℝ) :
    (({z : EuclideanSpace ℝ (Fin (n + 1)) | 0 < z 0} ∩ ball 0 R) ∪
        ({z : EuclideanSpace ℝ (Fin (n + 1)) | z 0 < 0} ∩ ball 0 R) :
      Set (EuclideanSpace ℝ (Fin (n + 1)))) =ᵐ[volume] ball 0 R := by
  refine ae_eq_set.mpr ⟨?_, ?_⟩
  · rw [sdiff_eq_empty.mpr (union_subset inter_subset_right inter_subset_right), measure_empty]
  · refine measure_mono_null (fun z hz ↦ ?_) (volume_hyperplane_zero (n := n))
    obtain ⟨hzB, hnot⟩ := hz
    change z 0 = 0
    rcases lt_trichotomy (z 0) 0 with hlt | heq | hgt
    · exact absurd (Or.inr ⟨hlt, hzB⟩) hnot
    · exact heq
    · exact absurd (Or.inl ⟨hgt, hzB⟩) hnot

private theorem exists_W1p_pullback_boundary {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] (p₀ : M)
    {H : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (n + 1))) (EuclideanSpace ℝ (Fin (n + 1)))}
    {R : ℝ} (hR : 0 < R)
    (hH_src : closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) (2 * R) ⊆ H.source)
    (hH_zero : ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) (2 * R), (H z) 0 = z 0)
    (hH_tgt : H '' ({z : EuclideanSpace ℝ (Fin (n + 1)) | 0 ≤ z 0} ∩
      closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) (2 * R)) ⊆
        (extChartAt (𝓡∂ (n + 1)) p₀).target)
    (hH_cd : ContDiffOn ℝ 3 H (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (2 * R)))
    (hdet : ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) (2 * R),
      LinearMap.det (fderiv ℝ H z).toLinearMap ≠ 0)
    {u : M → ℝ} {g : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (hg : HasWeakMGradientLp (𝓡∂ (n + 1)) p u g) :
    let Ω : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball 0 R, isOpen_ball⟩
    ∃ uRef : W1p volume Ω (ENNReal.ofReal p),
      W1p.value uRef =ᵐ[volume.restrict (ball 0 R)]
        (fun z ↦ u ((extChartAt (𝓡∂ (n + 1)) p₀).symm (H (foldHalfSpace z)))) ∧
      W1p.gradient uRef =ᵐ[volume.restrict (ball 0 R)]
        (fun z ↦ if 0 ≤ z 0 then
          (fderiv ℝ H z).adjoint
            (chartCovec (n := n) (M := M) p₀ ((extChartAt (𝓡∂ (n + 1)) p₀).symm (H z))
              (g ((extChartAt (𝓡∂ (n + 1)) p₀).symm (H z))))
        else
          reflectHalfSpaceCLM ((fderiv ℝ H (reflectHalfSpaceCLM z)).adjoint
            (chartCovec (n := n) (M := M) p₀
              ((extChartAt (𝓡∂ (n + 1)) p₀).symm (H (reflectHalfSpaceCLM z)))
              (g ((extChartAt (𝓡∂ (n + 1)) p₀).symm (H (reflectHalfSpaceCLM z))))))) := by
  intro Ω
  let φ := extChartAt (𝓡∂ (n + 1)) p₀
  have hp0 : 0 < p := zero_lt_one.trans hp
  let c_h : ℝ := finBasisVolumeRatio n
  let Spos : Set (EuclideanSpace ℝ (Fin (n + 1))) := {z | 0 < z 0} ∩ ball 0 R
  let Sneg : Set (EuclideanSpace ℝ (Fin (n + 1))) := {z | z 0 < 0} ∩ ball 0 R
  have hSpos_open : IsOpen Spos :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin (n + 1))).continuous).inter
      isOpen_ball
  have hSneg_open : IsOpen Sneg :=
    (isOpen_lt (EuclideanSpace.proj (0 : Fin (n + 1))).continuous continuous_const).inter
      isOpen_ball
  have hcb_sub : closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) R ⊆ ball 0 (2 * R) :=
    closedBall_subset_ball (by linarith)
  have hball_sub : ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R ⊆ ball 0 (2 * R) :=
    ball_subset_ball (by linarith)
  let K_pos : Set (EuclideanSpace ℝ (Fin (n + 1))) := {z | 0 ≤ z 0} ∩ closedBall 0 R
  have hK_pos_comp : IsCompact K_pos :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) R).inter_left
      (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin (n + 1))).continuous)
  have hK_pos_conv : Convex ℝ K_pos := by
    refine Convex.inter ?_ (convex_closedBall 0 R)
    intro x hx y hy a b ha hb _
    change 0 ≤ (a • x + b • y) 0
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
    nlinarith [show 0 ≤ x 0 from hx, show 0 ≤ y 0 from hy]
  have hHK_comp : IsCompact (H '' K_pos) :=
    hK_pos_comp.image_of_continuousOn (hH_cd.continuousOn.mono (inter_subset_right.trans hcb_sub))
  have hHK_sub : H '' K_pos ⊆ φ.target :=
    (image_mono (inter_subset_inter_right _ (closedBall_subset_closedBall (by linarith)))).trans
      hH_tgt
  obtain ⟨m_ρ0, _, m_G0, _, hmρ0, _, hmG0, _, hρ0_b, hG0_b⟩ :=
    exists_uniformBounds_chartMetric (n := n) (M := M) p₀ hHK_comp hHK_sub
  have hDH_cont : ContinuousOn (fderiv ℝ H) (ball 0 (2 * R)) :=
    hH_cd.continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num)
  have hJ_cont : ContinuousOn (fun z ↦ |LinearMap.det (fderiv ℝ H z).toLinearMap|)
      (closedBall 0 R) :=
    (ContinuousLinearMap.continuous_det.abs).comp_continuousOn (hDH_cont.mono hcb_sub)
  obtain ⟨z_min, hz_min, hJ_min⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) R).exists_isMinOn
      ⟨0, mem_closedBall_self hR.le⟩ hJ_cont
  let m_J : ℝ := |LinearMap.det (fderiv ℝ H z_min).toLinearMap|
  have hmJ : 0 < m_J :=
    abs_pos.mpr (hdet z_min (closedBall_subset_closedBall (by linarith) hz_min))
  obtain ⟨C_H0, hC_H0⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) R).exists_bound_of_continuousOn
      (hDH_cont.mono hcb_sub)
  let C_H : ℝ := max C_H0 1
  have hCH_pos : 0 < C_H := by dsimp only [C_H]; positivity
  let C_cov : ℝ := C_H * (Real.sqrt m_G0)⁻¹
  have hCcov_pos : 0 < C_cov := mul_pos hCH_pos (inv_pos.mpr (Real.sqrt_pos.mpr hmG0))
  have hcov_le : ∀ z ∈ K_pos, ∀ v : TangentSpace (𝓡∂ (n + 1)) (φ.symm (H z)),
      ‖(fderiv ℝ H z).adjoint (chartCovec (n := n) (M := M) p₀ (φ.symm (H z)) v)‖ ≤
        C_cov * ‖v‖ := fun z hz v ↦ by
    have hHz_t : H z ∈ φ.target := hHK_sub ⟨z, hz, rfl⟩
    have h1 := (hG0_b (H z) ⟨z, hz, rfl⟩ (chartCovec (n := n) (M := M) p₀ (φ.symm (H z)) v)).1
    have h2 := inner_eq_chartMetricOp p₀ (φ.map_target hHz_t) v v
    change inner ℝ v v = ⟪chartMetricOp (n := n) (M := M) p₀ (φ (φ.symm (H z))) _, _⟫_ℝ at h2
    rw [φ.right_inv hHz_t] at h2; rw [← h2, real_inner_self_eq_norm_sq] at h1
    have hsq := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_mul hmG0.le, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hsq
    have hcov0 : ‖chartCovec (n := n) (M := M) p₀ (φ.symm (H z)) v‖ ≤ (Real.sqrt m_G0)⁻¹ * ‖v‖ :=
      (le_inv_mul_iff₀ (Real.sqrt_pos.mpr hmG0)).mpr hsq
    calc ‖(fderiv ℝ H z).adjoint (chartCovec (n := n) (M := M) p₀ (φ.symm (H z)) v)‖
        ≤ ‖(fderiv ℝ H z).adjoint‖ * ‖chartCovec (n := n) (M := M) p₀ (φ.symm (H z)) v‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ H z‖ * ‖chartCovec (n := n) (M := M) p₀ (φ.symm (H z)) v‖ := by
          rw [LinearIsometryEquiv.norm_map]
      _ ≤ C_H * ((Real.sqrt m_G0)⁻¹ * ‖v‖) :=
          mul_le_mul ((hC_H0 z hz.2).trans (le_max_left _ _)) hcov0 (norm_nonneg _) hCH_pos.le
      _ = C_cov * ‖v‖ := by ring
  let C_vol : ℝ := 2 * (m_J⁻¹ * (c_h⁻¹ * m_ρ0⁻¹))
  have hCvol_pos : 0 < C_vol := by
    have hc : 0 < c_h := finBasisVolumeRatio_pos n
    positivity
  have hvol_le : ∀ f : M → ℝ≥0∞,
      ∫⁻ z in ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R, f (φ.symm (H (foldHalfSpace z))) ≤
        ENNReal.ofReal C_vol * ∫⁻ x, f x ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) := fun f ↦ by
    have hsplit : ∫⁻ z in ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R,
          f (φ.symm (H (foldHalfSpace z))) =
        (∫⁻ z in Spos, f (φ.symm (H (foldHalfSpace z)))) +
        (∫⁻ z in Sneg, f (φ.symm (H (foldHalfSpace z)))) := by
      rw [← Measure.restrict_congr_set (ball_ae_eq_Spos_union_Sneg R),
        lintegral_union hSneg_open.measurableSet]
      exact Set.disjoint_left.mpr fun z hz1 hz2 ↦
        not_lt.mpr (show 0 < z 0 from hz1.1).le (show z 0 < 0 from hz2.1)
    have hneg_eq : ∫⁻ z in Sneg, f (φ.symm (H (foldHalfSpace z))) =
        ∫⁻ z in Spos, f (φ.symm (H z)) := by
      rw [setLIntegral_reflect_Sneg R]
      refine setLIntegral_congr_fun hSpos_open.measurableSet fun z hz ↦ ?_
      rw [foldHalfSpace_reflectHalfSpaceCLM,
        foldHalfSpace_of_nonneg (show 0 ≤ z 0 from (show 0 < z 0 from hz.1).le)]
    have hpos_eq : ∫⁻ z in Spos, f (φ.symm (H (foldHalfSpace z))) =
        ∫⁻ z in Spos, f (φ.symm (H z)) :=
      setLIntegral_congr_fun hSpos_open.measurableSet fun z hz ↦ by
        rw [foldHalfSpace_of_nonneg (show 0 ≤ z 0 from (show 0 < z 0 from hz.1).le)]
    have hHpos_open : IsOpen (H '' Spos) :=
      H.isOpen_image_of_subset_source hSpos_open
        ((inter_subset_right.trans hball_sub).trans (ball_subset_closedBall.trans hH_src))
    have hHpos_sub : H '' Spos ⊆ φ.target :=
      (image_mono (inter_subset_inter
        (fun (z : EuclideanSpace ℝ (Fin (n + 1))) hz ↦
          show z ∈ {w : EuclideanSpace ℝ (Fin (n + 1)) | 0 ≤ w 0} from
            (show 0 < z 0 from hz).le)
        ball_subset_closedBall)).trans hHK_sub
    have hpos_le : ∫⁻ z in Spos, f (φ.symm (H z)) ≤
        ENNReal.ofReal m_J⁻¹ * ∫⁻ y in H '' Spos, f (φ.symm y) := by
      rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hSpos_open.measurableSet
        (fun z hz ↦ ((hH_cd.differentiableOn (by norm_num) z (hball_sub hz.2)).differentiableAt
          (isOpen_ball.mem_nhds (hball_sub hz.2))).hasFDerivAt.hasFDerivWithinAt)
        (H.injOn.mono ((inter_subset_right.trans hball_sub).trans
          (ball_subset_closedBall.trans hH_src))),
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono_ae' hSpos_open.measurableSet (ae_of_all _ fun z hz ↦ ?_)
      have hJge : m_J ≤ |LinearMap.det (fderiv ℝ H z).toLinearMap| :=
        hJ_min (ball_subset_closedBall hz.2)
      have h1 : 1 ≤ ENNReal.ofReal m_J⁻¹ * ENNReal.ofReal |(fderiv ℝ H z).det| := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hmJ.le)]
        refine ENNReal.ofReal_one.symm.trans_le (ENNReal.ofReal_le_ofReal ?_)
        rw [← inv_mul_cancel₀ hmJ.ne']
        exact mul_le_mul_of_nonneg_left hJge (inv_nonneg.mpr hmJ.le)
      calc f (φ.symm (H z)) = 1 * f (φ.symm (H z)) := (one_mul _).symm
        _ ≤ (ENNReal.ofReal m_J⁻¹ * ENNReal.ofReal |(fderiv ℝ H z).det|) * f (φ.symm (H z)) :=
            mul_le_mul_of_nonneg_right h1 bot_le
        _ = ENNReal.ofReal m_J⁻¹ * (ENNReal.ofReal |(fderiv ℝ H z).det| * f (φ.symm (H z))) := by
            rw [mul_assoc]
    have hchart_le : ∫⁻ y in H '' Spos, f (φ.symm y) ≤
        ENNReal.ofReal (c_h⁻¹ * m_ρ0⁻¹) * ∫⁻ x, f x ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) :=
      setLIntegral_comp_extChartAt_symm_le_volume p₀ hHpos_open hHpos_sub hmρ0
        (fun y hy ↦ by
          obtain ⟨z, hz, rfl⟩ := hy
          exact (hρ0_b (H z) ⟨z, ⟨show 0 ≤ z 0 from (show 0 < z 0 from hz.1).le,
            ball_subset_closedBall hz.2⟩, rfl⟩).1) f
    rw [hsplit, hpos_eq, hneg_eq, ← two_mul]
    calc (2 : ℝ≥0∞) * ∫⁻ z in Spos, f (φ.symm (H z))
        ≤ (2 : ℝ≥0∞) * (ENNReal.ofReal m_J⁻¹ *
            (ENNReal.ofReal (c_h⁻¹ * m_ρ0⁻¹) *
              ∫⁻ x, f x ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M))) := by
          gcongr
          exact hpos_le.trans (mul_le_mul_of_nonneg_left hchart_le bot_le)
      _ = ENNReal.ofReal C_vol * ∫⁻ x, f x ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) := by
          rw [← mul_assoc, ← mul_assoc]
          congr 1
          dsimp only [C_vol]
          symm
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (inv_nonneg.mpr hmJ.le),
            ENNReal.ofReal_ofNat, mul_assoc]
  obtain ⟨hu_lp, hg_lp, uSeq, huSeq, hint_u, hint_g, hconv_u, hconv_g⟩ :=
    (hasWeakMGradientLp_iff (𝓡∂ (n + 1)) p u g).mp hg
  obtain ⟨seq, -, hseq_ae⟩ := exists_subseq_tendsto_ae_of_tendsto_integral_rpow
    (fun k x ↦ add_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (Real.rpow_nonneg (norm_nonneg _) p))
    (fun k ↦ (hint_u k).add (hint_g k))
    (by simpa only [add_zero] using (hconv_u.add hconv_g).congr fun k ↦
      (integral_add (hint_u k) (hint_g k)).symm)
  let f_map : EuclideanSpace ℝ (Fin (n + 1)) → M := fun z ↦ φ.symm (H (foldHalfSpace z))
  have hfold_maps : MapsTo (foldHalfSpace (n := n)) (ball 0 R) K_pos := fun z hz ↦
    ⟨by change 0 ≤ foldHalfSpace z 0; rw [foldHalfSpace_apply_zero]; exact abs_nonneg _,
     by rw [mem_closedBall_zero_iff, norm_foldHalfSpace]; exact (mem_ball_zero_iff.mp hz).le⟩
  have hf_cont : ContinuousOn f_map (ball 0 R) :=
    (continuousOn_extChartAt_symm p₀).comp
      ((hH_cd.continuousOn.mono (inter_subset_right.trans hcb_sub)).comp
        lipschitzWith_foldHalfSpace.continuous.continuousOn hfold_maps)
      (fun z hz ↦ hHK_sub ⟨_, hfold_maps hz, rfl⟩)
  have hnull : ∀ᵐ z ∂(volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R)),
      Tendsto (fun m ↦ |uSeq (seq m) (f_map z) - u (f_map z)| ^ p +
        ‖mgradient (𝓡∂ (n + 1)) (uSeq (seq m)) (f_map z) - g (f_map z)‖ ^ p) atTop (𝓝 0) := by
    let P : M → Prop := fun x ↦ Tendsto (fun m ↦ |uSeq (seq m) x - u x| ^ p +
      ‖mgradient (𝓡∂ (n + 1)) (uSeq (seq m)) x - g x‖ ^ p) atTop (𝓝 0)
    let Bm : Set M := toMeasurable (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) {x | ¬P x}
    have hBm_meas : MeasurableSet Bm := measurableSet_toMeasurable _ _
    have hBm_zero : (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) Bm = 0 := by
      rw [measure_toMeasurable]; exact ae_iff.mp hseq_ae
    have hle := hvol_le (Bm.indicator (fun _ ↦ (1 : ℝ≥0∞)))
    rw [lintegral_indicator hBm_meas, setLIntegral_one, hBm_zero, mul_zero] at hle
    have hcont_sub : Continuous ((ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R).domRestrict f_map) :=
      continuousOn_iff_continuous_domRestrict.mp hf_cont
    have hpre_meas :
        MeasurableSet (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R ∩ f_map ⁻¹' Bm) := by
      have h1 := (MeasurableEmbedding.subtype_coe isOpen_ball.measurableSet).measurableSet_image.mpr
        (hcont_sub.measurable hBm_meas)
      convert h1 using 1; ext z; simp [Set.domRestrict, and_comm]
    have hpre_eq : (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R)) (f_map ⁻¹' Bm) =
        ∫⁻ z in ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R,
          (Bm.indicator fun _ ↦ (1 : ℝ≥0∞)) (f_map z) := by
      rw [Measure.restrict_apply' isOpen_ball.measurableSet, inter_comm, ← setLIntegral_one,
        ← lintegral_indicator hpre_meas, ← lintegral_indicator isOpen_ball.measurableSet]
      congr 1; ext z
      by_cases hz : z ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R <;>
        by_cases hb : f_map z ∈ Bm <;> simp [hz, hb]
    rw [ae_iff]
    exact measure_mono_null
      (fun z hz ↦ subset_toMeasurable (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) {x | ¬P x} hz)
      (hpre_eq.trans (le_antisymm hle bot_le))
  let uk₁ : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun k z ↦ uSeq k (φ.symm (H z))
  let ukRef : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun k z ↦ uSeq k (f_map z)
  let gk₁ : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) := fun k z ↦
    (fderiv ℝ H z).adjoint (chartCovec (n := n) (M := M) p₀ (φ.symm (H z))
      (mgradient (𝓡∂ (n + 1)) (uSeq k) (φ.symm (H z))))
  let gkRef : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) := fun k z ↦
    if 0 ≤ z 0 then gk₁ k z else reflectHalfSpaceCLM (gk₁ k (reflectHalfSpaceCLM z))
  let uRef_fun : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun z ↦ u (f_map z)
  let g₁ : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) := fun z ↦
    (fderiv ℝ H z).adjoint (chartCovec (n := n) (M := M) p₀ (φ.symm (H z)) (g (φ.symm (H z))))
  let gRef_fun : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) := fun z ↦
    if 0 ≤ z 0 then g₁ z else reflectHalfSpaceCLM (g₁ (reflectHalfSpaceCLM z))
  have hSpos_tgt_nhds : ∀ z ∈ Spos, φ.target ∈ 𝓝 (H z) := fun z hz ↦ by
    have hHz_t : H z ∈ φ.target :=
      hHK_sub ⟨z, ⟨show 0 ≤ z 0 from (show 0 < z 0 from hz.1).le,
        ball_subset_closedBall hz.2⟩, rfl⟩
    have hxs : φ.symm (H z) ∈ φ.source := φ.map_target hHz_t
    have hnot_bdry : φ.symm (H z) ∉ (𝓡∂ (n + 1)).boundary M := by
      rw [← extChartAt_apply_zero_iff_mem_boundary p₀ hxs]
      change (φ (φ.symm (H z))) 0 ≠ 0
      rw [φ.right_inv hHz_t, hH_zero z (ball_subset_closedBall (hball_sub hz.2))]
      exact (show 0 < z 0 from hz.1).ne'
    have h1 := TauCeti.ModelWithCorners.extChartAt_target_mem_nhds_of_isInteriorPoint
      (k := (∞ : ℕ∞ω)) (by simp) p₀ hxs (by
        by_contra h
        exact hnot_bdry (((𝓡∂ (n + 1)).isBoundaryPoint_iff_not_isInteriorPoint _).mpr h))
    change φ.target ∈ 𝓝 (φ (φ.symm (H z))) at h1
    rwa [φ.right_inv hHz_t] at h1
  have huk₁_fd : ∀ k, ∀ z ∈ Spos, HasFDerivAt (uk₁ k) (innerSL ℝ (gk₁ k z)) z := fun k z hz ↦ by
    have hHz_t : H z ∈ φ.target :=
      hHK_sub ⟨z, ⟨show 0 ≤ z 0 from (show 0 < z 0 from hz.1).le,
        ball_subset_closedBall hz.2⟩, rfl⟩
    have hxs : φ.symm (H z) ∈ φ.source := φ.map_target hHz_t
    have huc_cd : ContDiffOn ℝ 1 (uSeq k ∘ φ.symm) φ.target :=
      contMDiffOn_iff_contDiffOn.mp (((huSeq k).contMDiffOn (s := Set.univ)).comp
        (contMDiffOn_extChartAt_symm (I := 𝓡∂ (n + 1)) p₀) (fun _ _ ↦ Set.mem_univ _))
    have huc_d : DifferentiableAt ℝ (uSeq k ∘ φ.symm) (H z) :=
      (huc_cd.contDiffAt (hSpos_tgt_nhds z hz)).differentiableAt one_ne_zero
    have hcg := chartCovec_mgradient_eq_gradient p₀ (f := uSeq k) hxs
      (by change DifferentiableAt ℝ (uSeq k ∘ φ.symm) (φ (φ.symm (H z)))
          rwa [φ.right_inv hHz_t]) <| by
        filter_upwards [(isOpen_extChartAt_source p₀).mem_nhds hxs] with w hw
        change uSeq k w = uSeq k (φ.symm (φ w)); rw [φ.left_inv hw]
    change chartCovec p₀ (φ.symm (H z)) (mgradient (𝓡∂ (n + 1)) (uSeq k) (φ.symm (H z))) =
      ∇ (uSeq k ∘ φ.symm) (φ (φ.symm (H z))) at hcg
    rw [φ.right_inv hHz_t] at hcg
    have hfd_uc : HasFDerivAt (uSeq k ∘ φ.symm) (innerSL ℝ (chartCovec (n := n) (M := M) p₀
        (φ.symm (H z)) (mgradient (𝓡∂ (n + 1)) (uSeq k) (φ.symm (H z))))) (H z) := by
      rw [hcg]; exact hasGradientAt_iff_hasFDerivAt.mp huc_d.hasGradientAt
    have hHd : HasFDerivAt H (fderiv ℝ H z) z :=
      ((hH_cd.differentiableOn (by norm_num) z (hball_sub hz.2)).differentiableAt
        (isOpen_ball.mem_nhds (hball_sub hz.2))).hasFDerivAt
    have hcomp := hfd_uc.comp z hHd
    rwa [innerSL_comp_eq_adjoint] at hcomp
  have hukRef_fd : ∀ k, ∀ z ∈ Spos ∪ Sneg, HasFDerivAt (ukRef k) (innerSL ℝ (gkRef k z)) z := by
    intro k z hz
    rcases hz with hpos | hneg
    · have heq : ukRef k =ᶠ[𝓝 z] uk₁ k :=
        Filter.mem_of_superset (hSpos_open.mem_nhds hpos) fun w hw ↦ by
          change ukRef k w = uk₁ k w
          dsimp only [ukRef, uk₁, f_map]
          rw [foldHalfSpace_of_nonneg (show 0 ≤ w 0 from (show 0 < w 0 from hw.1).le)]
      have hgk : gkRef k z = gk₁ k z := ite_eq_left (show 0 < z 0 from hpos.1).le
      rw [hgk]; exact (huk₁_fd k z hpos).congr_of_eventuallyEq heq
    · have hRz : reflectHalfSpaceCLM z ∈ Spos :=
        ⟨by change 0 < reflectHalfSpaceCLM z 0; rw [reflectHalfSpaceCLM_apply_zero]
            linarith [show z 0 < 0 from hneg.1],
         by rw [reflectHalfSpaceCLM_mem_ball_iff]; exact hneg.2⟩
      have heq : ukRef k =ᶠ[𝓝 z] (uk₁ k ∘ reflectHalfSpaceCLM) :=
        Filter.mem_of_superset (hSneg_open.mem_nhds hneg) fun w hw ↦ by
          change ukRef k w = (uk₁ k ∘ reflectHalfSpaceCLM) w
          dsimp only [ukRef, uk₁, f_map, Function.comp_apply]
          rw [foldHalfSpace_of_neg (show w 0 < 0 from hw.1)]
      have hcomp := (huk₁_fd k (reflectHalfSpaceCLM z) hRz).comp z reflectHalfSpaceCLM.hasFDerivAt
      rw [innerSL_comp_eq_adjoint, adjoint_reflectHalfSpaceCLM] at hcomp
      have hgk : gkRef k z = reflectHalfSpaceCLM (gk₁ k (reflectHalfSpaceCLM z)) :=
        ite_eq_right (show ¬(0 ≤ z 0) from not_le.mpr (show z 0 < 0 from hneg.1))
      rw [hgk]; exact hcomp.congr_of_eventuallyEq heq
  have hukRef_weak : ∀ k, HasWeakFDerivOn volume Ω (ukRef k) (fun z ↦ innerSL ℝ (gkRef k z)) := by
    intro k
    have hM_comp : IsCompact (φ.symm '' (H '' K_pos)) :=
      hHK_comp.image_of_continuousOn ((continuousOn_extChartAt_symm p₀).mono hHK_sub)
    obtain ⟨M_k0, hMk0⟩ := hM_comp.exists_bound_of_continuousOn
      (continuous_norm_mgradient (huSeq k)).continuousOn
    let L_k : ℝ := C_cov * max M_k0 0
    have hLk_nn : 0 ≤ L_k := mul_nonneg hCcov_pos.le (le_max_right _ _)
    have hSpos_conv : Convex ℝ Spos := by
      refine Convex.inter ?_ (convex_ball 0 R)
      intro x hx y hy a b ha hb hab
      change 0 < (a • x + b • y) 0
      rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
      have hx0 : 0 < x 0 := hx; have hy0 : 0 < y 0 := hy
      rcases eq_or_lt_of_le ha with rfl | ha'
      · have hb1 : b = 1 := by linarith
        rw [hb1, zero_mul, zero_add, one_mul]; exact hy0
      · exact add_pos_of_pos_of_nonneg (mul_pos ha' hx0) (mul_nonneg hb hy0.le)
    have hlip_Spos : ∀ x ∈ Spos, ∀ y ∈ Spos, ‖uk₁ k x - uk₁ k y‖ ≤ L_k * ‖x - y‖ := fun x hx y hy ↦
      hSpos_conv.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun z hz ↦ (huk₁_fd k z hz).hasFDerivWithinAt)
        (fun z hz ↦ by
          rw [innerSL_apply_norm]
          have hzK : z ∈ K_pos :=
            ⟨show 0 ≤ z 0 from (show 0 < z 0 from hz.1).le, ball_subset_closedBall hz.2⟩
          have hmg := hMk0 (φ.symm (H z)) ⟨H z, ⟨z, hzK, rfl⟩, rfl⟩
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hmg
          exact (hcov_le z hzK _).trans
            (mul_le_mul_of_nonneg_left (hmg.trans (le_max_left _ _)) hCcov_pos.le)) hy hx
    have hlip_pos : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R, 0 ≤ x 0 →
        ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R, 0 ≤ y 0 →
          ‖ukRef k x - ukRef k y‖ ≤ L_k * ‖x - y‖ := by
      intro x hx hx0 y hy hy0
      let e₀ : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single (0 : Fin (n + 1)) 1
      let xm : ℕ → EuclideanSpace ℝ (Fin (n + 1)) := fun m ↦ x + (1 / ((m : ℝ) + 1)) • e₀
      let ym : ℕ → EuclideanSpace ℝ (Fin (n + 1)) := fun m ↦ y + (1 / ((m : ℝ) + 1)) • e₀
      have hxm_lim : Tendsto xm atTop (𝓝 x) := by
        simpa only [zero_smul, add_zero] using
          tendsto_const_nhds.add ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const e₀)
      have hym_lim : Tendsto ym atTop (𝓝 y) := by
        simpa only [zero_smul, add_zero] using
          tendsto_const_nhds.add ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const e₀)
      have hxm_Spos : ∀ᶠ m in atTop, xm m ∈ Spos := by
        filter_upwards [hxm_lim.eventually (isOpen_ball.mem_nhds hx)] with m hm
        refine ⟨?_, hm⟩
        change 0 < (x + (1 / ((m : ℝ) + 1)) • e₀) 0
        rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have he0 : e₀ 0 = 1 := by simp [e₀]
        rw [he0, mul_one]; positivity
      have hym_Spos : ∀ᶠ m in atTop, ym m ∈ Spos := by
        filter_upwards [hym_lim.eventually (isOpen_ball.mem_nhds hy)] with m hm
        refine ⟨?_, hm⟩
        change 0 < (y + (1 / ((m : ℝ) + 1)) • e₀) 0
        rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have he0 : e₀ 0 = 1 := by simp [e₀]
        rw [he0, mul_one]; positivity
      have hukRef_cont : ContinuousOn (ukRef k) (ball 0 R) :=
        (huSeq k).continuous.comp_continuousOn hf_cont
      have hfx : Tendsto (fun m ↦ ukRef k (xm m)) atTop (𝓝 (ukRef k x)) :=
        (hukRef_cont.continuousAt (isOpen_ball.mem_nhds hx)).tendsto.comp hxm_lim
      have hfy : Tendsto (fun m ↦ ukRef k (ym m)) atTop (𝓝 (ukRef k y)) :=
        (hukRef_cont.continuousAt (isOpen_ball.mem_nhds hy)).tendsto.comp hym_lim
      refine le_of_tendsto_of_tendsto (hfx.sub hfy).norm
        ((hxm_lim.sub hym_lim).norm.const_mul L_k) ?_
      filter_upwards [hxm_Spos, hym_Spos] with m hxm hym
      have h1 : ukRef k (xm m) = uk₁ k (xm m) := by
        dsimp only [ukRef, uk₁, f_map]
        rw [foldHalfSpace_of_nonneg (show 0 ≤ (xm m) 0 from hxm.1.le)]
      have h2 : ukRef k (ym m) = uk₁ k (ym m) := by
        dsimp only [ukRef, uk₁, f_map]
        rw [foldHalfSpace_of_nonneg (show 0 ≤ (ym m) 0 from hym.1.le)]
      rw [h1, h2]; exact hlip_Spos (xm m) hxm (ym m) hym
    have hlip_all : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R,
        ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R,
          ‖ukRef k x - ukRef k y‖ ≤ L_k * ‖x - y‖ :=
      norm_sub_le_of_piecewise_halfSpace hlip_pos fun x hx hx0 y hy hy0 ↦ by
        have hRx_B : reflectHalfSpaceCLM x ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R := by
          rwa [reflectHalfSpaceCLM_mem_ball_iff]
        have hRy_B : reflectHalfSpaceCLM y ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R := by
          rwa [reflectHalfSpaceCLM_mem_ball_iff]
        have hRx0 : 0 ≤ reflectHalfSpaceCLM x 0 := by
          rw [reflectHalfSpaceCLM_apply_zero]; linarith
        have hRy0 : 0 ≤ reflectHalfSpaceCLM y 0 := by
          rw [reflectHalfSpaceCLM_apply_zero]; linarith
        have hfx : ukRef k (reflectHalfSpaceCLM x) = ukRef k x := by
          dsimp only [ukRef, f_map]; rw [foldHalfSpace_reflectHalfSpaceCLM]
        have hfy : ukRef k (reflectHalfSpaceCLM y) = ukRef k y := by
          dsimp only [ukRef, f_map]; rw [foldHalfSpace_reflectHalfSpaceCLM]
        have hnorm_sub : ‖reflectHalfSpaceCLM x - reflectHalfSpaceCLM y‖ = ‖x - y‖ := by
          rw [← map_sub, norm_reflectHalfSpaceCLM]
        rw [← hfx, ← hfy, ← hnorm_sub]
        exact hlip_pos _ hRx_B hRx0 _ hRy_B hRy0
    have hloclip : LocallyLipschitzOn (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) (ukRef k) :=
      fun z hz ↦ ⟨L_k.toNNReal, ball 0 R, nhdsWithin_le_nhds (isOpen_ball.mem_nhds hz),
        LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
          rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hLk_nn]
          exact hlip_all x hx y hy⟩
    refine hloclip.hasWeakFDerivOn ?_
    have hhyp : ∀ᵐ z : EuclideanSpace ℝ (Fin (n + 1)) ∂volume, z 0 ≠ 0 := by
      rw [ae_iff]; simpa only [not_not] using volume_hyperplane_zero (n := n)
    filter_upwards [hhyp] with z hz0 hzΩ
    have hmem : z ∈ Spos ∪ Sneg := by
      rcases lt_or_gt_of_ne hz0 with hlt | hgt
      · exact Or.inr ⟨hlt, hzΩ⟩
      · exact Or.inl ⟨hgt, hzΩ⟩
    exact hukRef_fd k z hmem
  have huRef_meas : AEStronglyMeasurable uRef_fun (volume.restrict (ball 0 R)) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (fun m ↦ ((huSeq (seq m)).continuous.comp_continuousOn hf_cont).aestronglyMeasurable
        measurableSet_ball) ?_
    filter_upwards [hnull] with z hz
    have h1 := squeeze_zero (fun m ↦ Real.rpow_nonneg (abs_nonneg _) p)
      (fun m ↦ le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) p)) hz
    have h2 : Tendsto (fun m ↦ |ukRef (seq m) z - uRef_fun z|) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ← Real.rpow_mul (abs_nonneg _), mul_inv_cancel₀ hp0.ne',
        Real.rpow_one, Real.zero_rpow (inv_ne_zero hp0.ne')] using
        (Real.continuous_rpow_const (q := p⁻¹) (inv_nonneg.mpr hp0.le)).continuousAt.tendsto.comp h1
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using h2)
  have hgkRef_meas : ∀ k, AEStronglyMeasurable (gkRef k) (volume.restrict (ball 0 R)) := fun k ↦ by
    have hcont_pos : ContinuousOn (gk₁ k) Spos := by
      have hfd_pos : ContinuousOn (fderiv ℝ (uk₁ k)) Spos := by
        have huc_cd : ContDiffOn ℝ 1 (uSeq k ∘ φ.symm) φ.target :=
          contMDiffOn_iff_contDiffOn.mp (((huSeq k).contMDiffOn (s := Set.univ)).comp
            (contMDiffOn_extChartAt_symm (I := 𝓡∂ (n + 1)) p₀) (fun _ _ ↦ Set.mem_univ _))
        have huk₁_Spos : ContDiffOn ℝ 1 (uk₁ k) Spos :=
          huc_cd.comp ((hH_cd.of_le (by norm_num)).mono (inter_subset_right.trans hball_sub))
            fun z hz ↦ hHK_sub ⟨z, ⟨show 0 ≤ z 0 from (show 0 < z 0 from hz.1).le,
              ball_subset_closedBall hz.2⟩, rfl⟩
        exact huk₁_Spos.continuousOn_fderiv_of_isOpen hSpos_open le_rfl
      refine (((InnerProductSpace.toDual ℝ
          (EuclideanSpace ℝ (Fin (n + 1)))).symm.continuous).comp_continuousOn
        hfd_pos).congr fun z hz ↦ ?_
      change gk₁ k z =
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (n + 1)))).symm (fderiv ℝ (uk₁ k) z)
      rw [(huk₁_fd k z hz).fderiv]
      exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (n + 1)))).symm_apply_apply
        (gk₁ k z)).symm
    have hcont_neg : ContinuousOn (fun z ↦ reflectHalfSpaceCLM (gk₁ k (reflectHalfSpaceCLM z)))
        Sneg :=
      reflectHalfSpaceCLM.continuous.comp_continuousOn
        (hcont_pos.comp reflectHalfSpaceCLM.continuous.continuousOn fun z hz ↦
          ⟨by change 0 < reflectHalfSpaceCLM z 0; rw [reflectHalfSpaceCLM_apply_zero]
              linarith [show z 0 < 0 from hz.1],
           by rw [reflectHalfSpaceCLM_mem_ball_iff]; exact hz.2⟩)
    rw [← Measure.restrict_congr_set (ball_ae_eq_Spos_union_Sneg R)]
    refine aestronglyMeasurable_union_iff.mpr ⟨?_, ?_⟩
    · exact (hcont_pos.aestronglyMeasurable hSpos_open.measurableSet).congr
        (ae_restrict_of_forall_mem hSpos_open.measurableSet fun z hz ↦
          (ite_eq_left (show 0 < z 0 from hz.1).le).symm)
    · exact (hcont_neg.aestronglyMeasurable hSneg_open.measurableSet).congr
        (ae_restrict_of_forall_mem hSneg_open.measurableSet fun z hz ↦
          (ite_eq_right (not_le.mpr (show z 0 < 0 from hz.1))).symm)
  have hgk_sub_le : ∀ k, ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R,
      ‖gkRef k z - gRef_fun z‖ ≤
        C_cov * ‖mgradient (𝓡∂ (n + 1)) (uSeq k) (f_map z) - g (f_map z)‖ := fun k z hz ↦ by
    by_cases hz0 : 0 ≤ z 0
    · have h1 : gkRef k z = gk₁ k z := ite_eq_left hz0
      have h2 : gRef_fun z = g₁ z := ite_eq_left hz0
      have h3 : f_map z = φ.symm (H z) := by dsimp only [f_map]; rw [foldHalfSpace_of_nonneg hz0]
      rw [h1, h2, h3]
      dsimp only [gk₁, g₁]
      rw [← map_sub, ← chartCovec_sub]
      exact hcov_le z ⟨hz0, ball_subset_closedBall hz⟩ _
    · push Not at hz0
      have h1 : gkRef k z = reflectHalfSpaceCLM (gk₁ k (reflectHalfSpaceCLM z)) :=
        ite_eq_right hz0.not_ge
      have h2 : gRef_fun z = reflectHalfSpaceCLM (g₁ (reflectHalfSpaceCLM z)) :=
        ite_eq_right hz0.not_ge
      have h3 : f_map z = φ.symm (H (reflectHalfSpaceCLM z)) := by
        dsimp only [f_map]; rw [foldHalfSpace_of_neg hz0]
      rw [h1, h2, h3, ← map_sub, norm_reflectHalfSpaceCLM]
      dsimp only [gk₁, g₁]
      rw [← map_sub, ← chartCovec_sub]
      have hRzK : reflectHalfSpaceCLM z ∈ K_pos :=
        ⟨by change 0 ≤ reflectHalfSpaceCLM z 0; rw [reflectHalfSpaceCLM_apply_zero]; linarith,
         by rw [mem_closedBall_zero_iff, norm_reflectHalfSpaceCLM]
            exact (mem_ball_zero_iff.mp hz).le⟩
      exact hcov_le _ hRzK _
  have hgRef_le : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R,
      ‖gRef_fun z‖ ≤ C_cov * ‖g (f_map z)‖ := fun z hz ↦ by
    by_cases hz0 : 0 ≤ z 0
    · have h1 : gRef_fun z = g₁ z := ite_eq_left hz0
      have h2 : f_map z = φ.symm (H z) := by dsimp only [f_map]; rw [foldHalfSpace_of_nonneg hz0]
      rw [h1, h2]
      exact hcov_le z ⟨hz0, ball_subset_closedBall hz⟩ _
    · push Not at hz0
      have h1 : gRef_fun z = reflectHalfSpaceCLM (g₁ (reflectHalfSpaceCLM z)) :=
        ite_eq_right hz0.not_ge
      have h2 : f_map z = φ.symm (H (reflectHalfSpaceCLM z)) := by
        dsimp only [f_map]; rw [foldHalfSpace_of_neg hz0]
      rw [h1, h2, norm_reflectHalfSpaceCLM]
      have hRzK : reflectHalfSpaceCLM z ∈ K_pos :=
        ⟨by change 0 ≤ reflectHalfSpaceCLM z 0; rw [reflectHalfSpaceCLM_apply_zero]; linarith,
         by rw [mem_closedBall_zero_iff, norm_reflectHalfSpaceCLM]
            exact (mem_ball_zero_iff.mp hz).le⟩
      exact hcov_le _ hRzK _
  have hgRef_meas : AEStronglyMeasurable gRef_fun (volume.restrict (ball 0 R)) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun m ↦ hgkRef_meas (seq m)) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball, hnull] with z hzB hz
    have h1 := squeeze_zero (fun m ↦ Real.rpow_nonneg (norm_nonneg _) p)
      (fun m ↦ le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) p)) hz
    have h2 : Tendsto (fun m ↦ ‖mgradient (𝓡∂ (n + 1)) (uSeq (seq m)) (f_map z) - g (f_map z)‖)
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, ← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ hp0.ne',
        Real.rpow_one, Real.zero_rpow (inv_ne_zero hp0.ne')] using
        (Real.continuous_rpow_const (q := p⁻¹) (inv_nonneg.mpr hp0.le)).continuousAt.tendsto.comp h1
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun m ↦ hgk_sub_le (seq m) z hzB) (by simpa [mul_zero] using h2.const_mul C_cov))
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hrpow_mul : ∀ a b : ℝ, 0 ≤ b → a ≤ C_cov * b →
      ENNReal.ofReal a ^ p ≤ ENNReal.ofReal (C_cov ^ p) * ENNReal.ofReal b ^ p := fun a b _ h ↦ by
    refine (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal h) hp0.le).trans_eq ?_
    rw [ENNReal.ofReal_mul hCcov_pos.le, ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
      ENNReal.ofReal_rpow_of_nonneg hCcov_pos.le hp0.le]
  have huRef_lp : MemLp uRef_fun (ENNReal.ofReal p) (volume.restrict (ball 0 R)) := by
    rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp_ne ENNReal.ofReal_ne_top
      huRef_meas]
    have hlt := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp_ne ENNReal.ofReal_ne_top
      hu_lp.aestronglyMeasurable).mp hu_lp.eLpNorm_lt_top
    simp only [ENNReal.toReal_ofReal hp0.le] at hlt ⊢
    exact (hvol_le (fun x ↦ ‖u x‖ₑ ^ p)).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlt)
  have hgRef_lp : MemLp gRef_fun (ENNReal.ofReal p) (volume.restrict (ball 0 R)) := by
    rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp_ne ENNReal.ofReal_ne_top
      hgRef_meas]
    have hlt := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp_ne ENNReal.ofReal_ne_top
      hg_lp.aestronglyMeasurable).mp hg_lp.eLpNorm_lt_top
    simp only [ENNReal.toReal_ofReal hp0.le, eNorm_norm] at hlt ⊢
    have hmono : ∫⁻ z in ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R, ‖gRef_fun z‖ₑ ^ p ≤
        ENNReal.ofReal (C_cov ^ p) *
          ∫⁻ z in ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R, ‖g (f_map z)‖ₑ ^ p := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono_ae' measurableSet_ball (ae_of_all _ fun z hz ↦ ?_)
      simpa only [ofReal_norm] using hrpow_mul _ _ (norm_nonneg _) (hgRef_le z hz)
    exact hmono.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((hvol_le (fun x ↦ ‖g x‖ₑ ^ p)).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlt)))
  have htu_lp : Tendsto (fun k ↦ ∫⁻ z in ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R,
      ‖ukRef k z - uRef_fun z‖ₑ ^ p) atTop (𝓝 0) := by
    have hlim_u : Tendsto (fun k ↦ ENNReal.ofReal C_vol * ENNReal.ofReal
        (∫ x, |uSeq k x - u x| ^ p ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero, ENNReal.ofReal_zero] using ENNReal.Tendsto.const_mul
        (a := ENNReal.ofReal C_vol)
        ((ENNReal.continuous_ofReal.tendsto 0).comp hconv_u) (Or.inr ENNReal.ofReal_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_u (fun _ ↦ bot_le)
      fun k ↦ (hvol_le (fun x ↦ ‖uSeq k x - u x‖ₑ ^ p)).trans_eq ?_
    rw [ofReal_integral_eq_lintegral_ofReal (hint_u k)
      (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)]
    congr 1; exact lintegral_congr fun x ↦ by
      rw [← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
  have htg_lp : Tendsto (fun k ↦ ∫⁻ z in ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R,
      ‖innerSL ℝ (gkRef k z) - innerSL ℝ (gRef_fun z)‖ₑ ^ p) atTop (𝓝 0) := by
    have hlim_g : Tendsto (fun k ↦ (ENNReal.ofReal (C_cov ^ p) * ENNReal.ofReal C_vol) *
        ENNReal.ofReal (∫ x, ‖mgradient (𝓡∂ (n + 1)) (uSeq k) x - g x‖ ^ p
          ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero, ENNReal.ofReal_zero] using ENNReal.Tendsto.const_mul
        (a := ENNReal.ofReal (C_cov ^ p) * ENNReal.ofReal C_vol)
        ((ENNReal.continuous_ofReal.tendsto 0).comp hconv_g)
        (Or.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_g
      (fun _ ↦ bot_le) fun k ↦ ?_
    have hle1 : ∫⁻ z in ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R,
          ‖innerSL ℝ (gkRef k z) - innerSL ℝ (gRef_fun z)‖ₑ ^ p ≤
        ENNReal.ofReal (C_cov ^ p) * ∫⁻ z in ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R,
          ‖mgradient (𝓡∂ (n + 1)) (uSeq k) (f_map z) - g (f_map z)‖ₑ ^ p := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono_ae' measurableSet_ball (ae_of_all _ fun z hz ↦ ?_)
      have h1 : ‖innerSL ℝ (gkRef k z) - innerSL ℝ (gRef_fun z)‖ ≤
          C_cov * ‖mgradient (𝓡∂ (n + 1)) (uSeq k) (f_map z) - g (f_map z)‖ := by
        rw [← map_sub, innerSL_apply_norm]; exact hgk_sub_le k z hz
      simpa only [ofReal_norm] using hrpow_mul _ _ (norm_nonneg _) h1
    have heq : ∫⁻ x, ‖mgradient (𝓡∂ (n + 1)) (uSeq k) x - g x‖ₑ ^ p
          ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) =
        ENNReal.ofReal (∫ x, ‖mgradient (𝓡∂ (n + 1)) (uSeq k) x - g x‖ ^ p
          ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) := by
      rw [ofReal_integral_eq_lintegral_ofReal (hint_g k)
        (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)]
      exact lintegral_congr fun x ↦ by
        rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
    rw [mul_assoc, ← heq]
    exact hle1.trans (mul_le_mul_of_nonneg_left
      (hvol_le (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) (uSeq k) x - g x‖ₑ ^ p)) bot_le)
  have : IsFiniteMeasure (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hweak : HasWeakFDerivOn volume Ω uRef_fun (fun z ↦ innerSL ℝ (gRef_fun z)) :=
    hasWeakFDerivOn_of_tendsto_lintegral_enorm_sub
      (IntegrableOn.locallyIntegrableOn (huRef_lp.integrable (Fact.out : 1 ≤ ENNReal.ofReal p)))
      (fun v ↦ IntegrableOn.locallyIntegrableOn <|
        ((hgRef_lp.integrable (Fact.out : 1 ≤ ENNReal.ofReal p)).norm.mul_const ‖v‖).mono'
          ((hgRef_meas.inner (𝕜 := ℝ) aestronglyMeasurable_const).congr
            (ae_of_all _ fun z ↦ (innerSL_apply_apply (𝕜 := ℝ) (gRef_fun z) v).symm))
          (ae_of_all _ fun z ↦ by
            change ‖innerSL ℝ (gRef_fun z) v‖ ≤ _
            rw [innerSL_apply_apply, Real.norm_eq_abs]
            exact abs_real_inner_le_norm (gRef_fun z) v))
      hukRef_weak
      (tendsto_setLIntegral_of_rpow measurableSet_ball measure_ball_lt_top hp htu_lp)
      (tendsto_setLIntegral_of_rpow measurableSet_ball measure_ball_lt_top hp htg_lp)
  refine ⟨W1p.mk (huRef_lp.toLp uRef_fun) (hgRef_lp.toLp gRef_fun)
    ((hweak.congr_ae huRef_lp.coeFn_toLp.symm).congr_ae_deriv ?_),
    by rw [W1p.value_mk]; exact huRef_lp.coeFn_toLp,
    by rw [W1p.gradient_mk]; exact hgRef_lp.coeFn_toLp⟩
  filter_upwards [hgRef_lp.coeFn_toLp] with z hz; rw [hz]

/-- **Reflected boundary weak metric `p`-Laplace equation**: pulling back a global weak Neumann
`p`-Laplace eigenpair through a boundary straightening diffeomorphism `(H, R)` at `p₀ ∈ ∂M` and
extending evenly across `{z 0 = 0}` yields a `W^{1,p}(ball 0 R)` weak solution of the reflected
metric `p`-Laplace equation on the full ball `ball 0 R`. -/
theorem exists_boundary_chart_weakMetricPLaplace [T2Space M] {p lam : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] (p₀ : M)
    {H : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (n + 1))) (EuclideanSpace ℝ (Fin (n + 1)))}
    {R : ℝ} (hR : 0 < R)
    (hH_src : closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) (2 * R) ⊆ H.source)
    (hH_zero : ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) (2 * R), (H z) 0 = z 0)
    (hH_tgt : H '' ({z : EuclideanSpace ℝ (Fin (n + 1)) | 0 ≤ z 0} ∩
      closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) (2 * R)) ⊆
        (extChartAt (𝓡∂ (n + 1)) p₀).target)
    (hH_cd : ContDiffOn ℝ 3 H (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (2 * R)))
    (hHsymm_cd : ContDiffOn ℝ 3 H.symm (H '' ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (2 * R)))
    (hdet : ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) (2 * R),
      LinearMap.det (fderiv ℝ H z).toLinearMap ≠ 0)
    (hcomp_l : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (2 * R),
      (fderiv ℝ H.symm (H z)).comp (fderiv ℝ H z) =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n + 1))))
    (hcomp_r : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (2 * R),
      (fderiv ℝ H z).comp (fderiv ℝ H.symm (H z)) =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n + 1))))
    (hadj : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (2 * R),
      (fderiv ℝ H.symm (H z)).adjoint (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1)
    (heig_orth : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (2 * R), z 0 = 0 →
      fderiv ℝ H.symm (H z) (chartMetricOp (n := n) (M := M) p₀ (H z) (EuclideanSpace.single 0 1)) =
        ⟪chartMetricOp (n := n) (M := M) p₀ (H z) (EuclideanSpace.single 0 1),
          EuclideanSpace.single 0 1⟫_ℝ • EuclideanSpace.single 0 1)
    {u : M → ℝ} {g : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (heig : IsWeakNeumannPLaplaceEigenpair (𝓡∂ (n + 1)) p lam u g) :
    let Ω : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball 0 R, isOpen_ball⟩
    let ρRef := reflectedDensity (n := n) (M := M) p₀ H
    let GRef := reflectedMetricOp (n := n) (M := M) p₀ H
    ∃ uRef : W1p volume Ω (ENNReal.ofReal p),
      W1p.value uRef =ᵐ[volume.restrict (ball 0 R)]
        (fun z ↦ u ((extChartAt (𝓡∂ (n + 1)) p₀).symm (H (foldHalfSpace z)))) ∧
      W1p.gradient uRef =ᵐ[volume.restrict (ball 0 R)]
        (fun z ↦ if 0 ≤ z 0 then
          (fderiv ℝ H z).adjoint
            (chartCovec (n := n) (M := M) p₀ ((extChartAt (𝓡∂ (n + 1)) p₀).symm (H z))
              (g ((extChartAt (𝓡∂ (n + 1)) p₀).symm (H z))))
        else
          reflectHalfSpaceCLM ((fderiv ℝ H (reflectHalfSpaceCLM z)).adjoint
            (chartCovec (n := n) (M := M) p₀
              ((extChartAt (𝓡∂ (n + 1)) p₀).symm (H (reflectHalfSpaceCLM z)))
              (g ((extChartAt (𝓡∂ (n + 1)) p₀).symm (H (reflectHalfSpaceCLM z))))))) ∧
      ∀ ψ : 𝓓(Ω, ℝ),
        ∫ z in ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R,
            ⟪ρRef z • TauCeti.PDE.metricPLaplaceVec p (GRef z) (W1p.gradient uRef z),
              ∇ (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) z⟫_ℝ =
          ∫ z in ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R,
            (lam * ρRef z * signedPower p (W1p.value uRef z)) * ψ z := by
  intro Ω ρRef GRef
  let φ := extChartAt (𝓡∂ (n + 1)) p₀
  have hp0 : 0 < p := zero_lt_one.trans hp
  obtain ⟨hg, hweak_eig⟩ := (isWeakNeumannPLaplaceEigenpair_iff (𝓡∂ (n + 1)) p lam u g).mp heig
  obtain ⟨uRef, huRef_val, huRef_grad⟩ :=
    exists_W1p_pullback_boundary hp p₀ hR hH_src hH_zero hH_tgt hH_cd hdet hg
  obtain ⟨m_ρ, M_ρ, L_ρ, m_G, M_G, L_G, _, _, _, _, _, _, _, _,
    hmρ, hMρ, hLρ, hmG, hMG, hLG, hρ_b, hρ_lip, hG_sym, hG_b, hG_lip, -⟩ :=
    exists_reflected_straightened_data p₀ hR hH_src hH_tgt hH_cd hHsymm_cd hdet
      hcomp_l hadj heig_orth
  let Spos : Set (EuclideanSpace ℝ (Fin (n + 1))) := {z | 0 < z 0} ∩ ball 0 R
  let Sneg : Set (EuclideanSpace ℝ (Fin (n + 1))) := {z | z 0 < 0} ∩ ball 0 R
  have hSpos_open : IsOpen Spos :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin (n + 1))).continuous).inter
      isOpen_ball
  have hSneg_open : IsOpen Sneg :=
    (isOpen_lt (EuclideanSpace.proj (0 : Fin (n + 1))).continuous continuous_const).inter
      isOpen_ball
  have hdisj : Disjoint Spos Sneg :=
    Set.disjoint_left.mpr fun z hz1 hz2 ↦
      not_lt.mpr (show 0 < z 0 from hz1.1).le (show z 0 < 0 from hz2.1)
  have hball_sub : ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R ⊆ ball 0 (2 * R) :=
    ball_subset_ball (by linarith)
  have hball_src : ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R ⊆ H.source :=
    hball_sub.trans (ball_subset_closedBall.trans hH_src)
  have hH_open_R : IsOpen (H '' ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R) :=
    H.isOpen_image_of_subset_source isOpen_ball hball_src
  have hH_open_pos : IsOpen (H '' Spos) :=
    H.isOpen_image_of_subset_source hSpos_open (inter_subset_right.trans hball_src)
  have hSpos_tgt : ∀ z ∈ Spos, H z ∈ φ.target := fun z hz ↦
    hH_tgt ⟨z, ⟨show 0 ≤ z 0 from (show 0 < z 0 from hz.1).le,
      ball_subset_closedBall (hball_sub hz.2)⟩, rfl⟩
  let g₁ : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) := fun z ↦
    (fderiv ℝ H z).adjoint (chartCovec (n := n) (M := M) p₀ (φ.symm (H z)) (g (φ.symm (H z))))
  have hrpow_le : ∀ t : ℝ, 0 ≤ t → t ^ (p - 1) ≤ 1 + t ^ p := fun t ht ↦ by
    rcases le_or_gt t 1 with ht1 | ht1
    · calc t ^ (p - 1) ≤ 1 ^ (p - 1) := Real.rpow_le_rpow ht ht1 (sub_pos.mpr hp).le
        _ = 1 := Real.one_rpow _
        _ ≤ 1 + t ^ p := le_add_of_nonneg_right (Real.rpow_nonneg ht p)
    · exact (Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith)).trans
        (le_add_of_nonneg_left zero_le_one)
  have hae_reflect : ∀ {P : EuclideanSpace ℝ (Fin (n + 1)) → Prop},
      (∀ᵐ z ∂(volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R)), P z) →
      ∀ᵐ z ∂(volume.restrict Spos), P (reflectHalfSpaceCLM z) := by
    intro P hP
    have hP_neg : ∀ᵐ z ∂(volume.restrict Sneg), P z :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_right hP
    let Bm := toMeasurable (volume.restrict Sneg) {z | ¬P z}
    have hBm_meas : MeasurableSet Bm := measurableSet_toMeasurable _ _
    have hBm_zero : (volume.restrict Sneg) Bm = 0 := by rw [measure_toMeasurable]; exact hP_neg
    have h1 := setLIntegral_reflect_Sneg R (Bm.indicator (fun _ ↦ (1 : ℝ≥0∞)))
    rw [lintegral_indicator hBm_meas, setLIntegral_one, hBm_zero] at h1
    have hpre_meas : MeasurableSet (reflectHalfSpaceCLM (n := n) ⁻¹' Bm) :=
      reflectHalfSpaceCLM.continuous.measurable hBm_meas
    have h2 : (volume.restrict Spos) (reflectHalfSpaceCLM ⁻¹' Bm) = 0 := by
      rw [← setLIntegral_one, ← lintegral_indicator hpre_meas]
      convert h1.symm using 1
      refine lintegral_congr fun z ↦ ?_
      by_cases hz : reflectHalfSpaceCLM z ∈ Bm <;> simp [hz]
    rw [ae_iff]
    refine measure_mono_null (fun z hz ↦ ?_) h2
    exact subset_toMeasurable (volume.restrict Sneg) {w | ¬P w}
      (show reflectHalfSpaceCLM z ∈ {w | ¬P w} from hz)
  have hfin_ball :
      IsFiniteMeasure (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hρ_cont : ContinuousOn ρRef (ball 0 R) :=
    (LipschitzOnWith.of_dist_le_mul (K := L_ρ.toNNReal) fun z₁ hz₁ z₂ hz₂ ↦ by
      rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hLρ]
      exact hρ_lip z₁ hz₁ z₂ hz₂).continuousOn
  have hG_cont : ContinuousOn GRef (ball 0 R) :=
    (LipschitzOnWith.of_dist_le_mul (K := L_G.toNNReal) fun z₁ hz₁ z₂ hz₂ ↦ by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hLG]
      exact hG_lip z₁ hz₁ z₂ hz₂).continuousOn
  have hu_int_p : IntegrableOn (fun z ↦ ‖W1p.value uRef z‖ ^ p) (ball 0 R) volume := by
    have h1 := (Lp.memLp (W1p.value uRef)).integrable_norm_rpow
      (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp0.le] at h1
    exact h1
  have hg_int_p : IntegrableOn (fun z ↦ ‖W1p.gradient uRef z‖ ^ p) (ball 0 R) volume := by
    have h1 := (Lp.memLp (W1p.gradient uRef)).integrable_norm_rpow
      (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp0.le] at h1
    exact h1
  refine ⟨uRef, huRef_val, huRef_grad, fun ψ ↦ ?_⟩
  let FL : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun z ↦
    ⟪ρRef z • TauCeti.PDE.metricPLaplaceVec p (GRef z) (W1p.gradient uRef z),
      ∇ (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) z⟫_ℝ
  let FR : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun z ↦
    (lam * ρRef z * signedPower p (W1p.value uRef z)) * ψ z
  have hgradψ_cont : Continuous (∇ (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (n + 1)))).symm.continuous.comp
      (ψ.contDiff.continuous_fderiv (by simp))
  have hψ_bd : ∃ Cψ : ℝ, 0 ≤ Cψ ∧ ∀ z, ‖ψ z‖ ≤ Cψ ∧
      ‖∇ (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) z‖ ≤ Cψ := by
    obtain ⟨C1, hC1⟩ := ψ.hasCompactSupport.isCompact.exists_bound_of_continuousOn
      ψ.continuous.continuousOn
    obtain ⟨C2, hC2⟩ := ψ.hasCompactSupport.isCompact.exists_bound_of_continuousOn
      hgradψ_cont.continuousOn
    refine ⟨max (max C1 C2) 0, le_max_right _ _, fun z ↦ ⟨?_, ?_⟩⟩
    · by_cases hz : z ∈ tsupport (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
      · exact (hC1 z hz).trans ((le_max_left _ _).trans (le_max_left _ _))
      · rw [image_eq_zero_of_notMem_tsupport hz, norm_zero]; exact le_max_right _ _
    · by_cases hz : z ∈ tsupport (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
      · exact (hC2 z hz).trans ((le_max_right _ _).trans (le_max_left _ _))
      · have hev : (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =ᶠ[𝓝 z] 0 :=
          notMem_tsupport_iff_eventuallyEq.mp hz
        have hgr0 : ∇ (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) z = 0 := by
          rw [gradient, hev.fderiv_eq]
          change (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ (fun _ ↦ (0 : ℝ)) z) = 0
          rw [fderiv_const_apply, map_zero]
        rw [hgr0, norm_zero]; exact le_max_right _ _
  obtain ⟨Cψ, hCψ0, hCψ⟩ := hψ_bd
  have hFL_int : IntegrableOn FL (ball 0 R) volume := by
    have hGg_meas : AEStronglyMeasurable (fun z ↦ GRef z (W1p.gradient uRef z))
        (volume.restrict (ball 0 R)) :=
      isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
        ((hG_cont.aestronglyMeasurable measurableSet_ball).prodMk
          (Lp.memLp (W1p.gradient uRef)).aestronglyMeasurable)
    have hpow_meas : AEStronglyMeasurable
        (fun z ↦ ⟪GRef z (W1p.gradient uRef z), W1p.gradient uRef z⟫_ℝ ^ ((p - 2) / 2))
        (volume.restrict (ball 0 R)) :=
      ((measurable_id.pow_const ((p - 2) / 2)).comp_aemeasurable
        (hGg_meas.inner (Lp.memLp (W1p.gradient uRef)).aestronglyMeasurable).aemeasurable
          ).aestronglyMeasurable
    have hvec_meas : AEStronglyMeasurable
        (fun z ↦ TauCeti.PDE.metricPLaplaceVec p (GRef z) (W1p.gradient uRef z))
        (volume.restrict (ball 0 R)) :=
      (hpow_meas.smul hGg_meas).congr (ae_of_all _ fun z ↦
        (TauCeti.PDE.metricPLaplaceVec_def p _ _).symm)
    have hFL_meas : AEStronglyMeasurable FL (volume.restrict (ball 0 R)) :=
      ((hρ_cont.aestronglyMeasurable measurableSet_ball).smul hvec_meas).inner
        hgradψ_cont.aestronglyMeasurable
    let C_L : ℝ := M_ρ * M_G ^ (p / 2) * Cψ
    have hCL0 : 0 ≤ C_L := by
      have hMρ0 : 0 ≤ M_ρ := hmρ.le.trans hMρ
      have hMG0 : 0 ≤ M_G := hmG.le.trans hMG
      positivity
    refine (((integrable_const (1 : ℝ)).add hg_int_p).const_mul C_L).mono' hFL_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    have hρz := hρ_b z hz
    have hvec_le := TauCeti.PDE.norm_metricPLaplaceVec_le hp hmG (hmG.le.trans hMG) (hG_sym z hz)
      (fun ξ ↦ (hG_b z hz ξ).1) (fun ξ ↦ (hG_b z hz ξ).2) (W1p.gradient uRef z)
    calc ‖FL z‖ ≤ ‖ρRef z • TauCeti.PDE.metricPLaplaceVec p (GRef z) (W1p.gradient uRef z)‖ *
          ‖∇ (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) z‖ := by
          rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _
      _ = ρRef z * ‖TauCeti.PDE.metricPLaplaceVec p (GRef z) (W1p.gradient uRef z)‖ *
          ‖∇ (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) z‖ := by
          rw [norm_smul, Real.norm_of_nonneg (hmρ.le.trans hρz.1)]
      _ ≤ M_ρ * (M_G ^ (p / 2) * ‖W1p.gradient uRef z‖ ^ (p - 1)) * Cψ := by
          have hMρ0 : 0 ≤ M_ρ := hmρ.le.trans hMρ
          have hMG0 : 0 ≤ M_G := hmG.le.trans hMG
          exact mul_le_mul (mul_le_mul hρz.2 hvec_le (norm_nonneg _) hMρ0) (hCψ z).2
            (norm_nonneg _) (by positivity)
      _ = C_L * ‖W1p.gradient uRef z‖ ^ (p - 1) := by dsimp only [C_L]; ring
      _ ≤ C_L * (1 + ‖W1p.gradient uRef z‖ ^ p) :=
          mul_le_mul_of_nonneg_left (hrpow_le _ (norm_nonneg _)) hCL0
  have hFR_int : IntegrableOn FR (ball 0 R) volume := by
    have hFR_meas : AEStronglyMeasurable FR (volume.restrict (ball 0 R)) :=
      ((aestronglyMeasurable_const.mul (hρ_cont.aestronglyMeasurable measurableSet_ball)).mul
        ((continuous_signedPower hp).comp_aestronglyMeasurable
          (Lp.memLp (W1p.value uRef)).aestronglyMeasurable)).mul ψ.continuous.aestronglyMeasurable
    let C_R : ℝ := |lam| * M_ρ * Cψ
    have hCR0 : 0 ≤ C_R := by
      have hMρ0 : 0 ≤ M_ρ := hmρ.le.trans hMρ
      positivity
    refine (((integrable_const (1 : ℝ)).add hu_int_p).const_mul C_R).mono' hFR_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    have hρz := hρ_b z hz
    have hsp : |signedPower p (W1p.value uRef z)| = ‖W1p.value uRef z‖ ^ (p - 1) := by
      rw [abs_signedPower hp, Real.norm_eq_abs]
    calc ‖FR z‖ = |lam| * ρRef z * |signedPower p (W1p.value uRef z)| * ‖ψ z‖ := by
          dsimp only [FR]
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
            abs_of_nonneg (hmρ.le.trans hρz.1), Real.norm_eq_abs]
      _ ≤ |lam| * M_ρ * ‖W1p.value uRef z‖ ^ (p - 1) * Cψ := by
          have hMρ0 : 0 ≤ M_ρ := hmρ.le.trans hMρ
          rw [hsp]
          exact mul_le_mul
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hρz.2 (abs_nonneg _))
              (by positivity))
            (hCψ z).1 (norm_nonneg _) (by positivity)
      _ = C_R * ‖W1p.value uRef z‖ ^ (p - 1) := by dsimp only [C_R]; ring
      _ ≤ C_R * (1 + ‖W1p.value uRef z‖ ^ p) :=
          mul_le_mul_of_nonneg_left (hrpow_le _ (norm_nonneg _)) hCR0
  let ψ_even : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun z ↦ ψ z + ψ (reflectHalfSpaceCLM z)
  have hψe_cd : ContDiff ℝ 1 ψ_even :=
    (ψ.contDiff.of_le (by simp)).add
      ((ψ.contDiff.of_le (by simp)).comp (reflectHalfSpaceCLM.contDiff (n := (1 : WithTop ℕ∞))))
  have hψe_grad : ∀ z, ∇ ψ_even z =
      ∇ (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) z +
        reflectHalfSpaceCLM
          (∇ (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (reflectHalfSpaceCLM z)) := by
    intro z
    have h1 : HasFDerivAt (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
        (innerSL ℝ (∇ (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) z)) z :=
      hasGradientAt_iff_hasFDerivAt.mp (ψ.contDiff.differentiable (by simp) z).hasGradientAt
    have h2 : HasFDerivAt (fun w ↦ (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (reflectHalfSpaceCLM w))
        ((innerSL ℝ (∇ (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (reflectHalfSpaceCLM z))).comp
          reflectHalfSpaceCLM) z :=
      (hasGradientAt_iff_hasFDerivAt.mp
        (ψ.contDiff.differentiable (by simp) (reflectHalfSpaceCLM z)).hasGradientAt).comp z
        reflectHalfSpaceCLM.hasFDerivAt
    rw [innerSL_comp_eq_adjoint, adjoint_reflectHalfSpaceCLM] at h2
    have hsum := h1.add h2
    rw [← map_add] at hsum
    exact (hasGradientAt_iff_hasFDerivAt.mpr hsum).gradient
  have hKe_sub : tsupport ψ_even ⊆ tsupport (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) ∪
      reflectHalfSpaceCLM '' tsupport (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) := by
    have hcomp_u : IsCompact (tsupport (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) ∪
        reflectHalfSpaceCLM '' tsupport (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)) :=
      ψ.hasCompactSupport.isCompact.union
        (ψ.hasCompactSupport.isCompact.image reflectHalfSpaceCLM.continuous)
    refine closure_minimal (fun z hz ↦ ?_) hcomp_u.isClosed
    by_cases h1 : (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) z ≠ 0
    · exact Or.inl (subset_tsupport _ h1)
    · push Not at h1
      have h2 : (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (reflectHalfSpaceCLM z) ≠ 0 := by
        intro h2; exact hz (by simp [ψ_even, h1, h2])
      exact Or.inr ⟨reflectHalfSpaceCLM z, subset_tsupport _ h2, reflectHalfSpaceCLM_involutive z⟩
  have hKe_ball : tsupport ψ_even ⊆ ball 0 R := hKe_sub.trans (union_subset ψ.tsupport_subset <| by
    rintro z ⟨w, hw, rfl⟩
    exact reflectHalfSpaceCLM_mem_ball_iff.mpr (ψ.tsupport_subset hw))
  have hKe_comp : IsCompact (tsupport ψ_even) :=
    (ψ.hasCompactSupport.isCompact.union
      (ψ.hasCompactSupport.isCompact.image reflectHalfSpaceCLM.continuous)).of_isClosed_subset
      (isClosed_tsupport _) hKe_sub
  let w : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := (H '' ball 0 R).indicator (ψ_even ∘ H.symm)
  have hw_supp : tsupport w ⊆ H '' tsupport ψ_even := by
    have hHK_e : IsCompact (H '' tsupport ψ_even) :=
      hKe_comp.image_of_continuousOn
        (hH_cd.continuousOn.mono (hKe_ball.trans hball_sub))
    refine closure_minimal (fun y hy ↦ ?_) hHK_e.isClosed
    by_cases hyH : y ∈ H '' ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R
    · obtain ⟨z, hzB, rfl⟩ := hyH
      have hmem : H z ∈ H '' ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R := ⟨z, hzB, rfl⟩
      have hne : ψ_even z ≠ 0 := by
        simpa only [Function.mem_support, w, Set.indicator_of_mem hmem, Function.comp_apply,
          H.left_inv (hball_src hzB)] using hy
      exact ⟨z, subset_tsupport _ hne, rfl⟩
    · exact absurd (by simp [w, Set.indicator_of_notMem hyH]) hy
  have hw_comp : HasCompactSupport w :=
    (hKe_comp.image_of_continuousOn
      (hH_cd.continuousOn.mono (hKe_ball.trans hball_sub))).of_isClosed_subset
      (isClosed_tsupport w) hw_supp
  have hw_cd : ContDiff ℝ 1 w := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hyH : y ∈ H '' ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R
    · have hev : w =ᶠ[𝓝 y] ψ_even ∘ H.symm :=
        Filter.mem_of_superset (hH_open_R.mem_nhds hyH) fun u hu ↦ Set.indicator_of_mem hu _
      have hHsymm_at : ContDiffAt ℝ 1 H.symm y :=
        ((hHsymm_cd.of_le (by norm_num)).mono (image_mono hball_sub)).contDiffAt
          (hH_open_R.mem_nhds hyH)
      exact (hψe_cd.contDiffAt.comp y hHsymm_at).congr_of_eventuallyEq hev
    · have hnot : y ∉ H '' tsupport ψ_even := fun hy ↦ hyH (image_mono hKe_ball hy)
      have hcomp_Ke : IsCompact (H '' tsupport ψ_even) :=
        hKe_comp.image_of_continuousOn (hH_cd.continuousOn.mono (hKe_ball.trans hball_sub))
      have hev : w =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) :=
        Filter.mem_of_superset (hcomp_Ke.isClosed.isOpen_compl.mem_nhds hnot) fun u hu ↦
          image_eq_zero_of_notMem_tsupport (fun hu' ↦ hu (hw_supp hu'))
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hw_tgt : tsupport w ∩ {y : EuclideanSpace ℝ (Fin (n + 1)) | 0 ≤ y 0} ⊆ φ.target := by
    rintro y ⟨hyw, hy0⟩
    obtain ⟨z, hzK, rfl⟩ := hw_supp hyw
    have hzB : z ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R := hKe_ball hzK
    have hz0 : 0 ≤ z 0 := by
      rw [← hH_zero z (ball_subset_closedBall (hball_sub hzB))]; exact hy0
    exact hH_tgt ⟨z, ⟨hz0, ball_subset_closedBall (hball_sub hzB)⟩, rfl⟩
  obtain ⟨ψM, hψM_cd, -, hψM_supp, hψM_eq⟩ :=
    exists_contMDiff_comp_extChartAt_symm_eq_halfSpace (n := n) (M := M) (m := 1) (c := p₀)
      hw_cd hw_comp hw_tgt
  have hweak_M := (hweak_eig ψM (mgradient (𝓡∂ (n + 1)) ψM)
    (hasWeakMGradientLp_of_contMDiff hp0 hψM_cd)).2.2
  let U : Set M := φ.source ∩ φ ⁻¹' (H '' ball 0 R)
  have hU_open : IsOpen U := isOpen_extChartAt_preimage' p₀ hH_open_R
  have hU_sub : U ⊆ (chartAt (EuclideanHalfSpace (n + 1)) p₀).source := by
    rw [← extChartAt_source (I := 𝓡∂ (n + 1))]; exact inter_subset_left
  have hψM_zero_off : ∀ x, x ∉ U → ψM x = 0 ∧ mgradient (𝓡∂ (n + 1)) ψM x = 0 := fun x hxU ↦ by
    have hnot : x ∉ tsupport ψM := fun hx ↦ hxU <| by
      obtain ⟨y, hy, rfl⟩ := hψM_supp hx
      have hyH : y ∈ H '' ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R :=
        image_mono hKe_ball (hw_supp hy.1)
      refine ⟨φ.map_target (hw_tgt hy), ?_⟩
      change φ (φ.symm y) ∈ H '' ball 0 R; rwa [φ.right_inv (hw_tgt hy)]
    exact ⟨image_eq_zero_of_notMem_tsupport hnot,
      mgradient_eq_zero_iff.mpr ((notMem_tsupport_iff_eventuallyEq.mp hnot).mvfderiv_eq.trans
        mvfderiv_zero)⟩
  have hU_img : φ '' U = H '' ({z : EuclideanSpace ℝ (Fin (n + 1)) | 0 ≤ z 0} ∩ ball 0 R) := by
    ext y
    constructor
    · rintro ⟨x, ⟨hxs, hxH⟩, rfl⟩
      obtain ⟨z, hzB, hzEq⟩ := hxH
      have hy0 : 0 ≤ (φ x) 0 := by
        have hmem : φ x ∈ range (𝓡∂ (n + 1)) := extChartAt_target_subset_range p₀ (φ.map_source hxs)
        rwa [range_modelWithCornersEuclideanHalfSpace (n + 1)] at hmem
      have hz0 : 0 ≤ z 0 := by
        rw [← hH_zero z (ball_subset_closedBall (hball_sub hzB)), hzEq]; exact hy0
      exact ⟨z, ⟨hz0, hzB⟩, hzEq⟩
    · rintro ⟨z, ⟨hz0, hzB⟩, rfl⟩
      have hyt : H z ∈ φ.target := hH_tgt ⟨z, ⟨hz0, ball_subset_closedBall (hball_sub hzB)⟩, rfl⟩
      refine ⟨φ.symm (H z), ⟨φ.map_target hyt, ?_⟩, φ.right_inv hyt⟩
      change φ (φ.symm (H z)) ∈ H '' ball 0 R; rw [φ.right_inv hyt]; exact ⟨z, hzB, rfl⟩
  have hHpos_ae : (H '' Spos : Set (EuclideanSpace ℝ (Fin (n + 1)))) =ᵐ[volume] φ '' U := by
    rw [hU_img]
    refine Filter.EventuallyEqSet.symm (ae_eq_set.mpr ⟨?_, ?_⟩)
    · refine measure_mono_null (fun y hy ↦ ?_) (volume_hyperplane_zero (n := n))
      obtain ⟨⟨z, ⟨hz0, hzB⟩, rfl⟩, hnot⟩ := hy
      change (H z) 0 = 0
      rw [hH_zero z (ball_subset_closedBall (hball_sub hzB))]
      rcases lt_or_eq_of_le (show 0 ≤ z 0 from hz0) with hlt | heq
      · exact absurd ⟨z, ⟨hlt, hzB⟩, rfl⟩ hnot
      · exact heq.symm
    · rw [sdiff_eq_empty.mpr (image_mono (inter_subset_inter_left _
        fun (z : EuclideanSpace ℝ (Fin (n + 1))) hz ↦
          show z ∈ {w : EuclideanSpace ℝ (Fin (n + 1)) | 0 ≤ w 0} from
            (show 0 < z 0 from hz).le)), measure_empty]
  have hL_eq : ∫ x, inner ℝ (TauCeti.PDE.pLaplaceVec p (g x)) (mgradient (𝓡∂ (n + 1)) ψM x)
        ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) =
      ∫ x in U, inner ℝ (TauCeti.PDE.pLaplaceVec p (g x)) (mgradient (𝓡∂ (n + 1)) ψM x)
        ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [(hψM_zero_off x hx).2, inner_zero_right]).symm
  have hR_eq : ∫ x, signedPower p (u x) * ψM x ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) =
      ∫ x in U, signedPower p (u x) * ψM x ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [(hψM_zero_off x hx).1, mul_zero]).symm
  rw [hL_eq, hR_eq, setIntegral_riemannianVolume_eq_volume hU_sub hU_open.measurableSet,
    setIntegral_riemannianVolume_eq_volume hU_sub hU_open.measurableSet,
    ← Measure.restrict_congr_set hHpos_ae] at hweak_M
  simp only [smul_eq_mul] at hweak_M
  have hcancel : ∫ y in H '' Spos,
        TauCeti.chartVolumeDensity (I := 𝓡∂ (n + 1)) p₀ (φ.symm y) *
          inner ℝ (TauCeti.PDE.pLaplaceVec p (g (φ.symm y)))
            (mgradient (𝓡∂ (n + 1)) ψM (φ.symm y)) =
      lam * ∫ y in H '' Spos,
        TauCeti.chartVolumeDensity (I := 𝓡∂ (n + 1)) p₀ (φ.symm y) *
          (signedPower p (u (φ.symm y)) * ψM (φ.symm y)) :=
    mul_left_cancel₀ (finBasisVolumeRatio_pos n).ne' (by linarith)
  have hH_fd_pos : ∀ z ∈ Spos, HasFDerivWithinAt H (fderiv ℝ H z) Spos z := fun z hz ↦
    ((hH_cd.differentiableOn (by norm_num) z (hball_sub hz.2)).differentiableAt
      (isOpen_ball.mem_nhds (hball_sub hz.2))).hasFDerivAt.hasFDerivWithinAt
  have hH_inj_pos : InjOn H Spos := H.injOn.mono (inter_subset_right.trans hball_src)
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hSpos_open.measurableSet hH_fd_pos
      hH_inj_pos,
    integral_image_eq_integral_abs_det_fderiv_smul volume hSpos_open.measurableSet hH_fd_pos
      hH_inj_pos] at hcancel
  have hψM_Spos : ∀ z ∈ Spos, ψM (φ.symm (H z)) = ψ_even z := fun z hz ↦ by
    have hmem : H z ∈ H '' ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R := ⟨z, hz.2, rfl⟩
    rw [hψM_eq (H z) (hSpos_tgt z hz)]
    dsimp only [w]
    rw [Set.indicator_of_mem hmem, Function.comp_apply, H.left_inv (hball_src hz.2)]
  have hgrad_ψM : ∀ z ∈ Spos,
      chartCovec (n := n) (M := M) p₀ (φ.symm (H z)) (mgradient (𝓡∂ (n + 1)) ψM (φ.symm (H z))) =
        (fderiv ℝ H.symm (H z)).adjoint (∇ ψ_even z) := fun z hz ↦ by
    have hHz_t : H z ∈ φ.target := hSpos_tgt z hz
    have hxs : φ.symm (H z) ∈ φ.source := φ.map_target hHz_t
    have hcg := chartCovec_mgradient_eq_gradient p₀ (f := ψM) hxs
      (by change DifferentiableAt ℝ w (φ (φ.symm (H z)))
          rw [φ.right_inv hHz_t]; exact (hw_cd.differentiable one_ne_zero (H z))) <| by
        filter_upwards [(isOpen_extChartAt_source p₀).mem_nhds hxs] with x hx
        have h1 := hψM_eq (φ x) (φ.map_source hx)
        change ψM (φ.symm (φ x)) = w (φ x) at h1
        rw [φ.left_inv hx] at h1; exact h1
    change _ = ∇ w (φ (φ.symm (H z))) at hcg
    rw [φ.right_inv hHz_t] at hcg
    rw [hcg]
    have hHsymm_fd : HasFDerivAt H.symm (fderiv ℝ H.symm (H z)) (H z) :=
      (((hHsymm_cd.of_le (by norm_num)).mono (image_mono hball_sub)).differentiableOn one_ne_zero
        (H z) ⟨z, hz.2, rfl⟩ |>.differentiableAt (hH_open_R.mem_nhds ⟨z, hz.2, rfl⟩)).hasFDerivAt
    have hψe_fd : HasFDerivAt ψ_even (innerSL ℝ (∇ ψ_even z)) (H.symm (H z)) := by
      rw [H.left_inv (hball_src hz.2)]
      exact hasGradientAt_iff_hasFDerivAt.mp (hψe_cd.differentiable one_ne_zero z).hasGradientAt
    have hw_ev : w =ᶠ[𝓝 (H z)] ψ_even ∘ H.symm :=
      Filter.mem_of_superset (hH_open_R.mem_nhds ⟨z, hz.2, rfl⟩) fun y hy ↦
        Set.indicator_of_mem hy _
    have hcomp := (hψe_fd.comp (H z) hHsymm_fd).congr_of_eventuallyEq hw_ev
    rw [innerSL_comp_eq_adjoint] at hcomp
    exact (hasGradientAt_iff_hasFDerivAt.mpr hcomp).gradient
  have hpair_Spos : ∀ z ∈ Spos,
      ⟪TauCeti.PDE.metricPLaplaceVec p (straightenedMetricOp (n := n) (M := M) p₀ H z) (g₁ z),
        ∇ ψ_even z⟫_ℝ =
      inner ℝ (TauCeti.PDE.pLaplaceVec p (g (φ.symm (H z))))
        (mgradient (𝓡∂ (n + 1)) ψM (φ.symm (H z))) := fun z hz ↦ by
    let v := chartCovec (n := n) (M := M) p₀ (φ.symm (H z)) (g (φ.symm (H z)))
    let η := chartCovec (n := n) (M := M) p₀ (φ.symm (H z))
      (mgradient (𝓡∂ (n + 1)) ψM (φ.symm (H z)))
    have hadj_g₁ : (fderiv ℝ H.symm (H z)).adjoint (g₁ z) = v := by
      have hadj_c : ((fderiv ℝ H z).comp (fderiv ℝ H.symm (H z))).adjoint =
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by
        rw [hcomp_r z (hball_sub hz.2), ContinuousLinearMap.adjoint_id]
      have hev := congrArg (fun L : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
          EuclideanSpace ℝ (Fin (n + 1)) ↦ L v) hadj_c
      simpa only [g₁, v, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply] using hev
    have hq_eq : ⟪straightenedMetricOp (n := n) (M := M) p₀ H z (g₁ z), g₁ z⟫_ℝ =
        ⟪chartMetricOp (n := n) (M := M) p₀ (H z) v, v⟫_ℝ := by
      rw [straightenedMetricOp_apply, ← ContinuousLinearMap.adjoint_inner_right, hadj_g₁]
    have hlin_eq : ⟪straightenedMetricOp (n := n) (M := M) p₀ H z (g₁ z), ∇ ψ_even z⟫_ℝ =
        ⟪chartMetricOp (n := n) (M := M) p₀ (H z) v, η⟫_ℝ := by
      rw [straightenedMetricOp_apply, ← ContinuousLinearMap.adjoint_inner_right, hadj_g₁,
        ← hgrad_ψM z hz]
    have hmp := inner_pLaplaceVec_eq_metricPLaplaceVec p₀ (φ.map_target (hSpos_tgt z hz)) p
      (g (φ.symm (H z))) (mgradient (𝓡∂ (n + 1)) ψM (φ.symm (H z)))
    change inner ℝ _ _ = ⟪TauCeti.PDE.metricPLaplaceVec p
      (chartMetricOp (n := n) (M := M) p₀ (φ (φ.symm (H z)))) v, η⟫_ℝ at hmp
    rw [φ.right_inv (hSpos_tgt z hz)] at hmp
    rw [hmp, TauCeti.PDE.metricPLaplaceVec_def, TauCeti.PDE.metricPLaplaceVec_def,
      real_inner_smul_left, real_inner_smul_left, hq_eq, hlin_eq]
  have hLHS : ∫ z in ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R, FL z =
      ∫ z in Spos, |LinearMap.det (fderiv ℝ H z).toLinearMap| •
        (TauCeti.chartVolumeDensity (I := 𝓡∂ (n + 1)) p₀ (φ.symm (H z)) *
          inner ℝ (TauCeti.PDE.pLaplaceVec p (g (φ.symm (H z))))
            (mgradient (𝓡∂ (n + 1)) ψM (φ.symm (H z)))) := by
    rw [← Measure.restrict_congr_set (ball_ae_eq_Spos_union_Sneg R),
      setIntegral_union hdisj hSneg_open.measurableSet
        (hFL_int.mono_set inter_subset_right) (hFL_int.mono_set inter_subset_right),
      setIntegral_reflect_Sneg R FL]
    have hFL_neg_int : IntegrableOn (fun z ↦ FL (reflectHalfSpaceCLM z)) Spos volume :=
      integrableOn_comp_reflect_Spos R (hFL_int.mono_set inter_subset_right)
    rw [← integral_add (hFL_int.mono_set inter_subset_right) hFL_neg_int]
    refine setIntegral_congr_ae hSpos_open.measurableSet ?_
    have hgrad_pos : ∀ᵐ z ∂(volume.restrict Spos), W1p.gradient uRef z = g₁ z := by
      filter_upwards [ae_restrict_mem hSpos_open.measurableSet,
        ae_restrict_of_ae_restrict_of_subset inter_subset_right huRef_grad] with z hz hzg
      rw [hzg, ite_eq_left (show 0 < z 0 from hz.1).le]
    have hgrad_neg : ∀ᵐ z ∂(volume.restrict Spos),
        W1p.gradient uRef (reflectHalfSpaceCLM z) = reflectHalfSpaceCLM (g₁ z) := by
      filter_upwards [ae_restrict_mem hSpos_open.measurableSet,
        hae_reflect huRef_grad] with z hz hzg
      have hneg0 : ¬(0 ≤ reflectHalfSpaceCLM z 0) := by
        rw [reflectHalfSpaceCLM_apply_zero]; linarith [show 0 < z 0 from hz.1]
      rw [hzg, ite_eq_right hneg0, reflectHalfSpaceCLM_involutive]
    filter_upwards [(ae_restrict_iff' hSpos_open.measurableSet).mp hgrad_pos,
      (ae_restrict_iff' hSpos_open.measurableSet).mp hgrad_neg] with z hgp hgn hz
    have hz0 : 0 ≤ z 0 := (show 0 < z 0 from hz.1).le
    have hFL_pos : FL z = straightenedDensity (n := n) (M := M) p₀ H z *
        ⟪TauCeti.PDE.metricPLaplaceVec p (straightenedMetricOp (n := n) (M := M) p₀ H z) (g₁ z),
          ∇ (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) z⟫_ℝ := by
      dsimp only [FL, ρRef, GRef]
      rw [hgp hz, reflectedDensity_of_nonneg p₀ H hz0, reflectedMetricOp_of_nonneg p₀ H hz0,
        real_inner_smul_left]
    have hFL_neg : FL (reflectHalfSpaceCLM z) = straightenedDensity (n := n) (M := M) p₀ H z *
        ⟪TauCeti.PDE.metricPLaplaceVec p (straightenedMetricOp (n := n) (M := M) p₀ H z) (g₁ z),
          reflectHalfSpaceCLM (∇ (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
            (reflectHalfSpaceCLM z))⟫_ℝ := by
      have hzneg : reflectHalfSpaceCLM z 0 < 0 := by
        rw [reflectHalfSpaceCLM_apply_zero]; linarith [show 0 < z 0 from hz.1]
      dsimp only [FL, ρRef, GRef]
      rw [hgn hz, reflectedDensity_reflect, reflectedDensity_of_nonneg p₀ H hz0,
        reflectedMetricOp_of_neg p₀ H hzneg, reflectHalfSpaceCLM_involutive,
        TauCeti.PDE.metricPLaplaceVec_def, TauCeti.PDE.metricPLaplaceVec_def]
      simp only [ContinuousLinearMap.comp_apply, reflectHalfSpaceCLM_involutive,
        inner_reflectHalfSpaceCLM, real_inner_smul_left]
      congr 2
      exact isSymmetric_reflectHalfSpaceCLM _ _
    rw [hFL_pos, hFL_neg, ← mul_add, ← inner_add_right, ← hψe_grad z, hpair_Spos z hz,
      straightenedDensity_apply, smul_eq_mul]
    ring
  have hRHS : ∫ z in ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R, FR z =
      lam * ∫ z in Spos, |LinearMap.det (fderiv ℝ H z).toLinearMap| •
        (TauCeti.chartVolumeDensity (I := 𝓡∂ (n + 1)) p₀ (φ.symm (H z)) *
          (signedPower p (u (φ.symm (H z))) * ψM (φ.symm (H z)))) := by
    rw [← Measure.restrict_congr_set (ball_ae_eq_Spos_union_Sneg R),
      setIntegral_union hdisj hSneg_open.measurableSet
        (hFR_int.mono_set inter_subset_right) (hFR_int.mono_set inter_subset_right),
      setIntegral_reflect_Sneg R FR]
    have hFR_neg_int : IntegrableOn (fun z ↦ FR (reflectHalfSpaceCLM z)) Spos volume :=
      integrableOn_comp_reflect_Spos R (hFR_int.mono_set inter_subset_right)
    rw [← integral_add (hFR_int.mono_set inter_subset_right) hFR_neg_int, ← integral_const_mul]
    refine setIntegral_congr_ae hSpos_open.measurableSet ?_
    have hval_pos : ∀ᵐ z ∂(volume.restrict Spos), W1p.value uRef z = u (φ.symm (H z)) := by
      filter_upwards [ae_restrict_mem hSpos_open.measurableSet,
        ae_restrict_of_ae_restrict_of_subset inter_subset_right huRef_val] with z hz hzv
      rw [hzv, foldHalfSpace_of_nonneg (show 0 < z 0 from hz.1).le]
    have hval_neg : ∀ᵐ z ∂(volume.restrict Spos),
        W1p.value uRef (reflectHalfSpaceCLM z) = u (φ.symm (H z)) := by
      filter_upwards [ae_restrict_mem hSpos_open.measurableSet, hae_reflect huRef_val] with z hz hzv
      rw [hzv, foldHalfSpace_reflectHalfSpaceCLM,
        foldHalfSpace_of_nonneg (show 0 < z 0 from hz.1).le]
    filter_upwards [(ae_restrict_iff' hSpos_open.measurableSet).mp hval_pos,
      (ae_restrict_iff' hSpos_open.measurableSet).mp hval_neg] with z hvp hvn hz
    dsimp only [FR, ρRef]
    rw [hvp hz, hvn hz, reflectedDensity_reflect,
      reflectedDensity_of_nonneg p₀ H (show 0 < z 0 from hz.1).le,
      straightenedDensity_apply, hψM_Spos z hz, smul_eq_mul]
    dsimp only [ψ_even]
    ring
  rw [hLHS, hRHS, hcancel]

end ReflectedPullback

end TauCeti.Manifold
