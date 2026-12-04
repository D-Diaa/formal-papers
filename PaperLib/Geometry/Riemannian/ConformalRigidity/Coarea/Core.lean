module

public import Mathlib.Geometry.Euclidean.Volume.Measure
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume

import PaperLib.Geometry.MeasureTheory.RectifiableSlicing
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import TauCeti.Analysis.InnerProductSpace.NormDet
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Coordinates
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Distortion
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Expansion
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables
import TauCeti.MeasureTheory.Function.Coarea.Integral
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz
import TauCeti.MeasureTheory.Measure.Regular

/-!
# Weighted Riemannian Coarea Formula and Critical-Set Nullity

Orientation-free weighted Riemannian coarea formulas (in extended nonnegative `ℝ≥0∞` and real
Bochner forms) against normalized codimension-one Hausdorff measure `μHE[Module.finrank ℝ E - 1]`,
together with Riemannian volume nullity of the critical locus `{x | mgradient I f x = 0}` and all
level sets `f ⁻¹' {s}` for `C²` functions with nowhere-vanishing Laplace–Beltrami operator.

Sublevel divergence, sublevel continuity/absolute-continuity identities, and Euclidean quadratic
witnesses are built on top of this module in
`PaperLib.Geometry.Riemannian.ConformalRigidity.Coarea.Sublevel`.

## Main declarations

- `TauCeti.Manifold.lintegral_norm_mgradient_mul_eq_lintegral_fiber_euclideanHausdorffMeasure`,
  `TauCeti.Manifold.setLIntegral_norm_mgradient_mul_eq_lintegral_fiber_euclideanHausdorffMeasure`,
  `TauCeti.Manifold.aemeasurable_lintegral_fiber_euclideanHausdorffMeasure`:
  extended nonnegative weighted Riemannian coarea formula and fiber measurability.
- `TauCeti.Manifold.ae_integrableOn_fiber_of_integrable_norm_mgradient_mul`,
  `TauCeti.Manifold.integrable_integral_fiber_of_integrable_norm_mgradient_mul`,
  `TauCeti.Manifold.integral_norm_mgradient_mul_eq_integral_fiber_euclideanHausdorffMeasure`,
  `TauCeti.Manifold.setIntegral_norm_mgradient_mul_eq_integral_fiber_euclideanHausdorffMeasure`,
  `TauCeti.Manifold.setIntegral_sublevel_norm_mgradient_mul_eq_setIntegral_Iio_fiber`:
  real Bochner weighted Riemannian coarea formulas.
- `TauCeti.Manifold.riemannianVolume_setOf_mgradient_eq_zero_of_laplaceBeltrami_ne_zero`,
  `TauCeti.Manifold.riemannianVolume_preimage_singleton_inter_mgradient_ne_zero`,
  `TauCeti.Manifold.riemannianVolume_preimage_singleton_of_laplaceBeltrami_ne_zero`:
  critical-set and level-set `riemannianVolume` nullity under `laplaceBeltrami I f x ≠ 0`.
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Measure Metric Module Set
  Topology
open scoped Bundle ContDiff ENNReal InnerProductSpace Manifold NNReal RealInnerProductSpace
  Topology

namespace TauCeti.Manifold

section Helpers

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

private lemma exists_nat_open_cover {M : Type*} [TopologicalSpace M] [LindelofSpace M]
    [Nonempty M] {U : M → Set M} (hopen : ∀ p, IsOpen (U p)) (hmem : ∀ p, p ∈ U p) :
    ∃ p : ℕ → M, (⋃ k : ℕ, U (p k)) = univ := by
  obtain ⟨t, ht_cnt, ht_cov⟩ :=
    LindelofSpace.elim_nhds_subcover U fun p ↦ (hopen p).mem_nhds (hmem p)
  have ht_ne : t.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.mp hemp, biUnion_empty] at ht_cov
    exact univ_nonempty.ne_empty ht_cov.symm
  obtain ⟨p, rfl⟩ := ht_cnt.exists_eq_range ht_ne
  exact ⟨p, by simpa only [biUnion_range] using ht_cov⟩

private def expExt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (p : M) (D : Set (TangentSpace I p)) (v : TangentSpace I p) : M := by
  classical exact if v ∈ D then riemannianExp I M p v else p

private lemma measurable_expExt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (p : M) [MeasurableSpace (TangentSpace I p)] [BorelSpace (TangentSpace I p)]
    {D : Set (TangentSpace I p)} (hnormD : IsNormalDomain I M p D) :
    Measurable (expExt (I := I) p D) := by
  intro Z hZ
  have hcont : ContinuousOn (riemannianExp I M p) D :=
    (continuousOn_riemannianExp (I := I) (M := M) p).mono hnormD.subset_expDomain
  have h_in : MeasurableSet ((riemannianExp I M p) ⁻¹' Z ∩ D) := by
    rw [inter_comm, ← Subtype.image_preimage_coe]
    exact (MeasurableEmbedding.subtype_coe hnormD.isOpen.measurableSet).measurableSet_image.mpr
      (hcont.domRestrict.measurable hZ)
  have hdecomp : expExt (I := I) p D ⁻¹' Z =
      ((riemannianExp I M p) ⁻¹' Z ∩ D) ∪ (Dᶜ ∩ {v | p ∈ Z}) := by
    ext v; by_cases hv : v ∈ D <;> simp [expExt, hv]
  rw [hdecomp]
  refine h_in.union (hnormD.isOpen.measurableSet.compl.inter ?_)
  by_cases hp : p ∈ Z <;> simp [hp]

lemma measurableSet_mgradient_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f) :
    MeasurableSet {x : M | mgradient I f x = 0} := by
  have heq : {x : M | mgradient I f x = 0} = (fun x ↦ ‖mgradient I f x‖) ⁻¹' {0} := by
    ext x; simp
  rw [heq]; exact (measurableSet_singleton 0).preimage (continuous_norm_mgradient hf).measurable

private def toPartialDiffeomorphOne {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {p : M} {D : Set (TangentSpace I p)} (h : IsNormalDomain I M p D) :
    PartialDiffeomorph 𝓘(ℝ, TangentSpace I p) I (TangentSpace I p) M 1 where
  toPartialEquiv := h.toPartialDiffeomorph.toPartialEquiv
  open_source := h.toPartialDiffeomorph.open_source
  open_target := h.toPartialDiffeomorph.open_target
  contMDiffOn_toFun := h.toPartialDiffeomorph.contMDiffOn_toFun.of_le (by simp)
  contMDiffOn_invFun := h.toPartialDiffeomorph.contMDiffOn_invFun.of_le (by simp)

private lemma toPartialDiffeomorphOne_source {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {p : M} {D : Set (TangentSpace I p)} (h : IsNormalDomain I M p D) :
    (toPartialDiffeomorphOne h).source = D :=
  h.toPartialDiffeomorph_source

private lemma toPartialDiffeomorphOne_target {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {p : M} {D : Set (TangentSpace I p)} (h : IsNormalDomain I M p D) :
    (toPartialDiffeomorphOne h).target = riemannianExp I M p '' D :=
  h.toPartialDiffeomorph_target

private lemma coe_toPartialDiffeomorphOne {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {p : M} {D : Set (TangentSpace I p)} (h : IsNormalDomain I M p D) :
    ⇑(toPartialDiffeomorphOne h) = riemannianExp I M p :=
  h.coe_toPartialDiffeomorph

private lemma riemannianJacobian_riemannianExp_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [T2Space M] (p : M) :
    TauCeti.riemannianJacobian (I := I) (stdOrthonormalBasis ℝ (TangentSpace I p)).toBasis
      (riemannianExp I M p) 0 = 1 := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I p)
  rw [TauCeti.riemannianJacobian_eq_sqrt_det_gram]
  have hgram : Matrix.gram ℝ (fun i ↦ mfderiv 𝓘(ℝ, TangentSpace I p) I
      (riemannianExp I M p) 0 (b.toBasis i)) = 1 := by
    ext i j
    rw [Matrix.gram_apply, OrthonormalBasis.coe_toBasis, Matrix.one_apply]
    have hpb : inner ℝ (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) 0 (b i))
        (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) 0 (b j)) = inner ℝ (b i) (b j) := by
      rw [← riemannianExpPullbackMetric_apply (I := I) p 0 (b i) (b j),
        riemannianExpPullbackMetric_zero, innerSL_apply_apply]
    exact hpb.trans (orthonormal_iff_ite.mp b.orthonormal i j)
  rw [hgram, Matrix.det_one, Real.sqrt_one]

private lemma exists_lipschitz_extension_comp_riemannianExp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [T2Space M]
    (p : M) {r : ℝ} (hr : 0 < r) (hnorm_r : IsNormalDomain I M p (Metric.ball 0 r))
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f) :
    ∃ (F : TangentSpace I p → ℝ) (K : ℝ≥0),
      ContDiff ℝ 1 F ∧ LipschitzWith K F ∧
      (∀ v ∈ Metric.ball (0 : TangentSpace I p) (r / 2),
        F v = f (riemannianExp I M p v) ∧
        fderiv ℝ F v = fderiv ℝ (f ∘ riemannianExp I M p) v) := by
  let _ : HasContDiffBump (TangentSpace I p) := ⟨⟨ContDiffBumpBase.ofInnerProductSpace _⟩⟩
  let χ : ContDiffBump (0 : TangentSpace I p) := ⟨r / 2, 3 * r / 4, half_pos hr, by linarith⟩
  classical
  let F : TangentSpace I p → ℝ := fun v ↦
    if v ∈ Metric.ball (0 : TangentSpace I p) r then χ v * f (riemannianExp I M p v) else 0
  have hf_exp : ContDiffOn ℝ 1 (f ∘ riemannianExp I M p) (Metric.ball 0 r) :=
    contMDiffOn_iff_contDiffOn.mp <| hf.comp_contMDiffOn
      (((contMDiffOn_riemannianExp (I := I) (M := M) p).mono hnorm_r.subset_expDomain).of_le
        (by simp))
  have hF_ball : ContDiffOn ℝ 1 F (Metric.ball 0 r) :=
    ((χ.contDiff (n := 1)).contDiffOn.mul hf_exp).congr fun v hv ↦ by
      simp only [F, hv, ↓reduceIte, Function.comp_apply]
  have hF_zero_outside : ∀ v, v ∉ Metric.closedBall (0 : TangentSpace I p) (3 * r / 4) → F v = 0 :=
    fun v hv ↦ by
      by_cases hvb : v ∈ Metric.ball (0 : TangentSpace I p) r
      · simp only [F, hvb, ↓reduceIte]
        rw [χ.zero_of_le_dist (le_of_not_ge (Metric.mem_closedBall.not.mp hv)), zero_mul]
      · simp only [F, hvb, ↓reduceIte]
  have hF_cd : ContDiff ℝ 1 F := contDiff_iff_contDiffAt.mpr fun v ↦ by
    by_cases hvb : v ∈ Metric.ball (0 : TangentSpace I p) r
    · exact hF_ball.contDiffAt (Metric.isOpen_ball.mem_nhds hvb)
    · have hv_out : v ∈ (Metric.closedBall (0 : TangentSpace I p) (3 * r / 4))ᶜ := fun hmem ↦
        hvb (Metric.closedBall_subset_ball (by linarith) hmem)
      exact contDiffAt_const.congr_of_eventuallyEq <|
        Filter.eventually_of_mem (Metric.isClosed_closedBall.isOpen_compl.mem_nhds hv_out)
          fun u hu ↦ hF_zero_outside u hu
  have hF_cs : HasCompactSupport F :=
    HasCompactSupport.intro (isCompact_closedBall (0 : TangentSpace I p) (3 * r / 4))
      hF_zero_outside
  obtain ⟨M₀, hM₀⟩ := (hF_cs.fderiv ℝ).exists_bound_of_continuous
    (hF_cd.continuous_fderiv one_ne_zero)
  refine ⟨F, Real.toNNReal M₀, hF_cd,
    lipschitzWith_of_nnNorm_fderiv_le (hF_cd.differentiable one_ne_zero) fun v ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm]
      exact (hM₀ v).trans (Real.le_coe_toNNReal M₀), fun v hv ↦ ?_⟩
  have heq : F =ᶠ[𝓝 v] f ∘ riemannianExp I M p := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hv] with u hu
    simp only [F, Metric.ball_subset_ball (half_lt_self hr).le hu, ↓reduceIte,
      Function.comp_apply, χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hu), one_mul]
  exact ⟨heq.eq_of_nhds, heq.fderiv_eq⟩

private lemma fderiv_comp_riemannianExp_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [T2Space M]
    (p : M) {U : Set (TangentSpace I p)}
    (hnorm : IsNormalDomain I M p U) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f)
    {v : TangentSpace I p} (hv : v ∈ U) (w : TangentSpace I p) :
    fderiv ℝ (f ∘ riemannianExp I M p) v w =
      mvfderiv I f (riemannianExp I M p v)
        (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w) := by
  have hexp_d : MDifferentiableAt 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v :=
    (contMDiffAt_riemannianExp (hnorm.subset_expDomain hv)).mdifferentiableAt (by simp)
  have hf_d : MDifferentiableAt I 𝓘(ℝ) f (riemannianExp I M p v) :=
    (hf (riemannianExp I M p v)).mdifferentiableAt one_ne_zero
  have hcomp := hf_d.hasMFDerivAt.comp v hexp_d.hasMFDerivAt
  have hmf := hcomp.mfderiv
  have h_eq : (mfderiv 𝓘(ℝ, TangentSpace I p) 𝓘(ℝ) (f ∘ riemannianExp I M p) v)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) v).symm w) =
      mvfderiv I f (riemannianExp I M p v)
        ((mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v) w) := by
    rw [hmf]
    exact (mvfderiv_apply_eq_mfderiv_apply f (riemannianExp I M p v) _).symm
  have hmfd : fderiv ℝ (f ∘ riemannianExp I M p) v w =
      (mfderiv 𝓘(ℝ, TangentSpace I p) 𝓘(ℝ) (f ∘ riemannianExp I M p) v) w := by
    rw [mfderiv_eq_fderiv]; rfl
  exact hmfd.trans h_eq

private lemma exists_distorted_normal_ball {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [MetricSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] (p : M) {c : ℝ≥0} (hc : 1 < c) :
    ∃ (r R : ℝ), 0 < r ∧ r < R ∧
      IsNormalDomain I M p (Metric.ball 0 R) ∧
      IsNormalDomain I M p (Metric.ball 0 r) ∧
      LipschitzOnWith c (riemannianExp I M p) (Metric.ball 0 r) ∧
      LipschitzOnWith c (riemannianLog I M p (Metric.ball 0 R))
        (riemannianExp I M p '' Metric.ball 0 r) ∧
      (∀ v ∈ Metric.ball (0 : TangentSpace I p) R, ∀ w : TangentSpace I p,
        (c : ℝ)⁻¹ * ‖w‖ ≤ ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w‖ ∧
        ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w‖ ≤ (c : ℝ) * ‖w‖) ∧
      (∀ q ∈ riemannianExp I M p '' Metric.ball 0 R, ∀ w : TangentSpace I q,
        (c : ℝ)⁻¹ * ‖w‖ ≤ ‖mfderiv I 𝓘(ℝ, TangentSpace I p)
          (riemannianLog I M p (Metric.ball 0 R)) q w‖ ∧
        ‖mfderiv I 𝓘(ℝ, TangentSpace I p)
          (riemannianLog I M p (Metric.ball 0 R)) q w‖ ≤ (c : ℝ) * ‖w‖) ∧
      (∀ v ∈ Metric.ball (0 : TangentSpace I p) r,
        (c : ℝ)⁻¹ ≤ TauCeti.riemannianJacobian (I := I)
          (stdOrthonormalBasis ℝ (TangentSpace I p)).toBasis (riemannianExp I M p) v ∧
        TauCeti.riemannianJacobian (I := I)
          (stdOrthonormalBasis ℝ (TangentSpace I p)).toBasis (riemannianExp I M p) v ≤ c) := by
  have hc_real : (1 : ℝ) < c := by exact_mod_cast hc
  have hc_pos : (0 : ℝ) < c := zero_lt_one.trans hc_real
  have hc0 : c ≠ 0 := pos_iff_ne_zero.mp (zero_lt_one.trans hc)
  obtain ⟨R₀, hR₀, hnorm₀, hexp_b, hlog_b⟩ :=
    exists_isNormalDomain_ball_norm_mfderiv_bounds (I := I) (M := M) p hc_real
  let b := (stdOrthonormalBasis ℝ (TangentSpace I p)).toBasis
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
      (V := fun x : M ↦ TangentSpace I x)
  have hJ_cont : ContinuousAt
      (TauCeti.riemannianJacobian (I := I) b (riemannianExp I M p)) 0 :=
    (TauCeti.continuousOn_riemannianJacobian b
      ((contMDiffOn_riemannianExp (I := I) (M := M) p).mono hnorm₀.subset_expDomain |>.of_le
        (by simp)) Metric.isOpen_ball).continuousAt (Metric.isOpen_ball.mem_nhds
          (Metric.mem_ball_self hR₀))
  obtain ⟨R₁, hR₁, hJ_ball⟩ := Metric.mem_nhds_iff.mp <| hJ_cont.preimage_mem_nhds <| by
    rw [riemannianJacobian_riemannianExp_zero (I := I)]
    exact Ioo_mem_nhds (inv_lt_one_of_one_lt₀ hc_real) hc_real
  let R := min R₀ R₁
  have hR : 0 < R := lt_min hR₀ hR₁
  have hR_le₀ : R ≤ R₀ := min_le_left _ _
  have hR_le₁ : R ≤ R₁ := min_le_right _ _
  have hnormR : IsNormalDomain I M p (Metric.ball 0 R) :=
    hnorm₀.ball (Metric.ball_subset_ball hR_le₀) hR
  have hlog_eq : EqOn (riemannianLog I M p (Metric.ball 0 R))
      (riemannianLog I M p (Metric.ball 0 R₀)) (riemannianExp I M p '' Metric.ball 0 R) := by
    rintro _ ⟨v, hv, rfl⟩
    rw [hnormR.riemannianLog_riemannianExp hv,
      hnorm₀.riemannianLog_riemannianExp (Metric.ball_subset_ball hR_le₀ hv)]
  have hlog_bR : ∀ q ∈ riemannianExp I M p '' Metric.ball 0 R, ∀ w : TangentSpace I q,
      (c : ℝ)⁻¹ * ‖w‖ ≤ ‖mfderiv I 𝓘(ℝ, TangentSpace I p)
        (riemannianLog I M p (Metric.ball 0 R)) q w‖ ∧
      ‖mfderiv I 𝓘(ℝ, TangentSpace I p)
        (riemannianLog I M p (Metric.ball 0 R)) q w‖ ≤ (c : ℝ) * ‖w‖ := fun q hq w ↦ by
    rw [(Filter.eventuallyEq_of_mem (hnormR.isOpen_image.mem_nhds hq) hlog_eq).mfderiv_eq]
    exact hlog_b q (image_mono (Metric.ball_subset_ball hR_le₀) hq) w
  have hnorm_half : IsNormalDomain I M p (Metric.ball 0 (R / 2)) :=
    hnormR.ball (Metric.ball_subset_ball (half_lt_self hR).le) (half_pos hR)
  obtain ⟨δ, hδ, hδ_sub⟩ :=
    Metric.isOpen_iff.mp hnorm_half.isOpen_image p hnorm_half.self_mem_image
  have hδ_sub_R : ∀ q : M, Manifold.riemannianEDist I q p < ENNReal.ofReal δ →
      q ∈ riemannianExp I M p '' Metric.ball 0 R := fun q hq ↦ by
    rw [← IsRiemannianManifold.out (I := I) q p, edist_dist,
      ENNReal.ofReal_lt_ofReal_iff hδ] at hq
    exact image_mono (Metric.ball_subset_ball (half_lt_self hR).le)
      (hδ_sub (Metric.mem_ball.mpr hq))
  let logF := riemannianLog I M p (Metric.ball 0 R)
  have hlip_W : LipschitzOnWith c logF (Metric.ball p (δ / 3)) := fun q₁ hq₁ q₂ hq₂ ↦ by
    rw [IsRiemannianManifold.out (I := I) q₁ q₂]
    have hq_ed : ∀ {q : M}, q ∈ Metric.ball p (δ / 3) →
        Manifold.riemannianEDist I q p < ENNReal.ofReal (δ / 3) := fun hq ↦ by
      rw [← IsRiemannianManifold.out (I := I) _ p, edist_dist]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (Metric.mem_ball.mp hq)
    refine le_of_not_gt fun hlt_ed ↦ ?_
    have hadd_two : ENNReal.ofReal (δ / 3) + ENNReal.ofReal (δ / 3) =
        ENNReal.ofReal (2 * δ / 3) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        show δ / 3 + δ / 3 = 2 * δ / 3 by ring]
    have hdist_lt : Manifold.riemannianEDist I q₁ q₂ < ENNReal.ofReal (2 * δ / 3) :=
      (Manifold.riemannianEDist_triangle (I := I) (x := q₁) (y := p) (z := q₂)).trans_lt
        (hadd_two ▸ ENNReal.add_lt_add (hq_ed hq₁)
          (Manifold.riemannianEDist_comm (I := I) (x := q₂) (y := p) ▸ hq_ed hq₂))
    have hdiv_lt : Manifold.riemannianEDist I q₁ q₂ < edist (logF q₁) (logF q₂) / c :=
      (ENNReal.lt_div_iff_mul_lt (Or.inl (ENNReal.coe_ne_zero.mpr hc0))
        (Or.inl ENNReal.coe_ne_top)).mpr (by simpa [mul_comm] using hlt_ed)
    obtain ⟨γ, hγ0, hγ1, hγs, hlen⟩ := exists_lt_of_riemannianEDist_lt (lt_min hdiv_lt hdist_lt)
    have hγW : ∀ t ∈ Icc (0 : ℝ) 1,
        γ t ∈ riemannianExp I M p '' Metric.ball 0 R := fun t ht ↦ by
      refine hδ_sub_R (γ t) ?_
      have hed : Manifold.riemannianEDist I (γ 0) (γ t) < ENNReal.ofReal (2 * δ / 3) :=
        ((Manifold.riemannianEDist_le_pathELength (hγs.mono (Icc_subset_Icc_right ht.2))
          rfl rfl ht.1).trans (Manifold.pathELength_mono le_rfl ht.2)).trans_lt
          (hlen.trans_le (min_le_right _ _))
      rw [hγ0, Manifold.riemannianEDist_comm] at hed
      have hadd_three : ENNReal.ofReal (2 * δ / 3) + ENNReal.ofReal (δ / 3) =
          ENNReal.ofReal δ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          show 2 * δ / 3 + δ / 3 = δ by ring]
      exact (Manifold.riemannianEDist_triangle (I := I) (x := γ t) (y := q₁) (z := p)).trans_lt
        (hadd_three ▸ ENNReal.add_lt_add hed (hq_ed hq₁))
    have hstep := enorm_sub_le_mul_pathELength (I := I) (M := M)
      (F := TangentSpace I p) (f := logF) (C := c) zero_le_one
      (hγs.mdifferentiableOn one_ne_zero)
      ((hnormR.contMDiffOn_riemannianLog.of_le (by simp)).comp hγs hγW)
      (fun t ht ↦ hnormR.mdifferentiableAt_riemannianLog (hγW t ht)) fun t ht ↦ by
        have hb' := ENNReal.ofReal_le_ofReal
          (hlog_bR (γ t) (hγW t ht) (mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc 0 1) t (1 : ℝ))).2
        rw [← ofReal_norm, ← ofReal_norm]
        rwa [ENNReal.ofReal_mul hc_pos.le, ENNReal.ofReal_coe_nnreal] at hb'
    rw [hγ0, hγ1, ← eDist_eq_eNorm_sub, edist_comm] at hstep
    exact (hstep.trans_lt (ENNReal.mul_lt_of_lt_div' (hlen.trans_le (min_le_left _ _)))).false
  have hpre_open : IsOpen (Metric.ball (0 : TangentSpace I p) (R / 2) ∩
      (riemannianExp I M p) ⁻¹' Metric.ball p (δ / 3)) :=
    ((continuousOn_riemannianExp (I := I) (M := M) p).mono
      hnorm_half.subset_expDomain).isOpen_inter_preimage Metric.isOpen_ball Metric.isOpen_ball
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.isOpen_iff.mp hpre_open 0
    ⟨Metric.mem_ball_self (half_pos hR), by
      rw [mem_preimage, riemannianExp_zero]; exact Metric.mem_ball_self (by positivity)⟩
  let r := min r₀ (R / 2)
  have hr : 0 < r := lt_min hr₀ (half_pos hR)
  have hr_lt_R : r < R := (min_le_right r₀ (R / 2)).trans_lt (half_lt_self hR)
  have hr_sub_W : riemannianExp I M p '' Metric.ball 0 r ⊆ Metric.ball p (δ / 3) := by
    rintro _ ⟨v, hv, rfl⟩; exact (hr₀_sub (Metric.ball_subset_ball (min_le_left _ _) hv)).2
  have hnorm_r : IsNormalDomain I M p (Metric.ball 0 r) :=
    hnormR.ball (Metric.ball_subset_ball hr_lt_R.le) hr
  have hlip_exp : LipschitzOnWith c (riemannianExp I M p) (Metric.ball 0 r) := fun a ha b' hb' ↦ by
    have hseg := (convex_ball (0 : TangentSpace I p) r).segment_subset ha hb'
    have hle := IsRiemannianManifold.edist_le_of_norm_mfderiv_le
      (I := I) (f := riemannianExp I M p)
      (fun z hz ↦ (contMDiffAt_riemannianExp (hnorm_r.subset_expDomain (hseg hz))).of_le (by simp))
      (fun z hz ↦ (hexp_b z (Metric.ball_subset_ball (hr_lt_R.le.trans hR_le₀) (hseg hz))
        (b' - a)).2)
    simpa [edist_dist, dist_eq_norm, norm_sub_rev, ENNReal.ofReal_mul] using hle
  refine ⟨r, R, hr, hr_lt_R, hnormR, hnorm_r, hlip_exp, hlip_W.mono hr_sub_W,
    fun v hv ↦ hexp_b v (Metric.ball_subset_ball hR_le₀ hv), hlog_bR, fun v hv ↦ ?_⟩
  have hJ := hJ_ball (Metric.ball_subset_ball (hr_lt_R.le.trans hR_le₁) hv)
  exact ⟨hJ.1.le, hJ.2.le⟩

private lemma norm_fderiv_comp_riemannianExp_bounds {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [T2Space M]
    (p : M) {R : ℝ} {c : ℝ≥0} (hc : 1 < c)
    (hnormR : IsNormalDomain I M p (Metric.ball 0 R))
    (hexp_b : ∀ v ∈ Metric.ball (0 : TangentSpace I p) R, ∀ w : TangentSpace I p,
      (c : ℝ)⁻¹ * ‖w‖ ≤ ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w‖ ∧
      ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w‖ ≤ (c : ℝ) * ‖w‖)
    (hlog_b : ∀ q ∈ riemannianExp I M p '' Metric.ball 0 R, ∀ w : TangentSpace I q,
      (c : ℝ)⁻¹ * ‖w‖ ≤ ‖mfderiv I 𝓘(ℝ, TangentSpace I p)
        (riemannianLog I M p (Metric.ball 0 R)) q w‖ ∧
      ‖mfderiv I 𝓘(ℝ, TangentSpace I p)
        (riemannianLog I M p (Metric.ball 0 R)) q w‖ ≤ (c : ℝ) * ‖w‖)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f) {v : TangentSpace I p}
    (hv : v ∈ Metric.ball (0 : TangentSpace I p) R) :
    ‖fderiv ℝ (f ∘ riemannianExp I M p) v‖ ≤ (c : ℝ) * ‖mgradient I f (riemannianExp I M p v)‖ ∧
    ‖mgradient I f (riemannianExp I M p v)‖ ≤ (c : ℝ) * ‖fderiv ℝ (f ∘ riemannianExp I M p) v‖ := by
  have hc_pos : (0 : ℝ) < c := zero_lt_one.trans (by exact_mod_cast hc)
  set q := riemannianExp I M p v
  constructor
  · rw [norm_mgradient_eq_norm_mvfderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    rw [fderiv_comp_riemannianExp_apply p hnormR hf hv w]
    calc ‖mvfderiv I f q (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w)‖
        ≤ ‖mvfderiv I f q‖ * ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖mvfderiv I f q‖ * ((c : ℝ) * ‖w‖) := by gcongr; exact (hexp_b v hv w).2
      _ = (c : ℝ) * ‖mvfderiv I f q‖ * ‖w‖ := by ring
  · rw [norm_mgradient_eq_norm_mvfderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ ?_
    let u : TangentSpace I p :=
      mfderiv I 𝓘(ℝ, TangentSpace I p) (riemannianLog I M p (Metric.ball 0 R)) q z
    have hz_inv : mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v u = z :=
      DFunLike.congr_fun (hnormR.mfderiv_riemannianExp_comp_mfderiv_riemannianLog hv) z
    have hval : mvfderiv I f q z = fderiv ℝ (f ∘ riemannianExp I M p) v u := by
      have h1 := fderiv_comp_riemannianExp_apply p hnormR hf hv u
      rw [hz_inv] at h1
      exact h1.symm
    rw [hval]
    calc ‖fderiv ℝ (f ∘ riemannianExp I M p) v u‖
        ≤ ‖fderiv ℝ (f ∘ riemannianExp I M p) v‖ * ‖u‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖fderiv ℝ (f ∘ riemannianExp I M p) v‖ * ((c : ℝ) * ‖z‖) := by
          gcongr; exact (hlog_b q (mem_image_of_mem _ hv) z).2
      _ = (c : ℝ) * ‖fderiv ℝ (f ∘ riemannianExp I M p) v‖ * ‖z‖ := by ring

end Helpers

section Coarea

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

private lemma local_coarea_bounds (hn : 1 ≤ Module.finrank ℝ E) (p : M) {c : ℝ≥0} (hc : 1 < c)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f) :
    ∃ (U : Set M), p ∈ U ∧ IsOpen U ∧
      ∀ {B : Set M}, MeasurableSet B → B ⊆ U → ∀ {g : M → ℝ≥0∞}, Measurable g →
        ∃ (ψ : ℝ → ℝ≥0∞), AEMeasurable ψ volume ∧
          (∫⁻ x in B, ENNReal.ofReal ‖mgradient I f x‖ * g x ∂TauCeti.riemannianVolume I M ≤
              (c : ℝ≥0∞) ^ 2 * ∫⁻ s : ℝ, ψ s) ∧
          (∫⁻ s : ℝ, ψ s ≤
              (c : ℝ≥0∞) ^ 2 * ∫⁻ x in B, ENNReal.ofReal ‖mgradient I f x‖ * g x
                ∂TauCeti.riemannianVolume I M) ∧
          (∀ s : ℝ,
            ∫⁻ x in B ∩ f ⁻¹' {s}, g x ∂μHE[Module.finrank ℝ E - 1] ≤
              (c : ℝ≥0∞) ^ (Module.finrank ℝ E - 1) * ψ s ∧
            ψ s ≤ (c : ℝ≥0∞) ^ (Module.finrank ℝ E - 1) *
              ∫⁻ x in B ∩ f ⁻¹' {s}, g x ∂μHE[Module.finrank ℝ E - 1]) := by
  have hc_real : (1 : ℝ) < c := by exact_mod_cast hc
  have hc_pos : (0 : ℝ) < c := zero_lt_one.trans hc_real
  obtain ⟨r, R, hr, hr_lt_R, hnormR, hnorm_r, hlip_exp, hlip_log, hexp_b, hlog_b, hJ_b⟩ :=
    exists_distorted_normal_ball (I := I) p hc
  obtain ⟨F, K, hF_cd, hF_lip, hF_eq⟩ :=
    exists_lipschitz_extension_comp_riemannianExp (I := I) p hr hnorm_r hf
  let D : Set (TangentSpace I p) := Metric.ball 0 (r / 2)
  have hD_sub_r : D ⊆ Metric.ball 0 r := Metric.ball_subset_ball (half_lt_self hr).le
  have hD_sub_R : D ⊆ Metric.ball 0 R := hD_sub_r.trans (Metric.ball_subset_ball hr_lt_R.le)
  have hnormD : IsNormalDomain I M p D := hnorm_r.ball hD_sub_r (half_pos hr)
  let U : Set M := riemannianExp I M p '' D
  refine ⟨U, hnormD.self_mem_image, hnormD.isOpen_image, fun {B} hB hBU {g} hg ↦ ?_⟩
  let _ : MeasurableSpace (TangentSpace I p) := borel (TangentSpace I p)
  have _ : BorelSpace (TangentSpace I p) := ⟨rfl⟩
  let Φ₀ := expExt (I := I) p D
  have hΦ₀_meas : Measurable Φ₀ := measurable_expExt (I := I) p hnormD
  let d : ℕ := Module.finrank ℝ E - 1
  have hdim_V : Module.finrank ℝ (TangentSpace I p) = Module.finrank ℝ E := finrank_tangentSpace p
  have hdim_coarea : Module.finrank ℝ ℝ ≤ Module.finrank ℝ (TangentSpace I p) := by
    rw [Module.finrank_self, hdim_V]; exact hn
  have hd_eq : Module.finrank ℝ (TangentSpace I p) - Module.finrank ℝ ℝ = d := by
    rw [Module.finrank_self, hdim_V]
  let S : Set (TangentSpace I p) := D ∩ (riemannianExp I M p) ⁻¹' B
  have hS_meas : MeasurableSet S := by
    have hpre : S = D ∩ Φ₀ ⁻¹' B := by
      ext v; simp only [S, mem_inter_iff, mem_preimage, Φ₀, expExt]
      exact ⟨fun ⟨hv, hb⟩ ↦ ⟨hv, by simp [hv, hb]⟩, fun ⟨hv, hb⟩ ↦ ⟨hv, by simpa [hv] using hb⟩⟩
    rw [hpre]; exact hnormD.isOpen.measurableSet.inter (hB.preimage hΦ₀_meas)
  let ψ : ℝ → ℝ≥0∞ := fun s ↦ ∫⁻ v in S ∩ F ⁻¹' {s}, g (Φ₀ v) ∂μHE[d]
  have hψ_meas : AEMeasurable ψ volume := by
    dsimp only [ψ]; rw [← hd_eq]
    exact MeasureTheory.aemeasurable_setLIntegral_fiber_of_hasFDerivWithinAt volume
      hS_meas.nullMeasurableSet
      (fun v _ ↦ ((hF_cd.differentiable one_ne_zero v).hasFDerivAt).hasFDerivWithinAt)
      (hg.comp hΦ₀_meas)
  have hcoarea_E : ∫⁻ v in S, ENNReal.ofReal (fderiv ℝ F v).adjoint.normDet * g (Φ₀ v) =
      ∫⁻ s : ℝ, ψ s := by
    simpa only [hd_eq, Function.comp_def, ψ] using
      hF_lip.lintegral_normDet_adjoint_fderiv_mul_eq_lintegral_setLIntegral_fiber
        hdim_coarea hS_meas.nullMeasurableSet (hg.comp hΦ₀_meas)
  let Φ_diffeo := toPartialDiffeomorphOne hnormD
  let b := stdOrthonormalBasis ℝ (TangentSpace I p)
  have hcov_vol : ∫⁻ x in B, ENNReal.ofReal ‖mgradient I f x‖ * g x ∂TauCeti.riemannianVolume I M =
      ∫⁻ v in S, ENNReal.ofReal (TauCeti.riemannianJacobian (I := I) b.toBasis
        (riemannianExp I M p) v) *
        (ENNReal.ofReal ‖mgradient I f (riemannianExp I M p v)‖ * g (Φ₀ v)) := by
    let φ_M : M → ℝ≥0∞ := B.indicator fun x ↦ ENNReal.ofReal ‖mgradient I f x‖ * g x
    have hlhs : ∫⁻ x in B, ENNReal.ofReal ‖mgradient I f x‖ * g x ∂TauCeti.riemannianVolume I M =
        ∫⁻ x in Φ_diffeo.target, φ_M x ∂TauCeti.riemannianVolume I M := by
      rw [toPartialDiffeomorphOne_target hnormD, lintegral_indicator hB,
        Measure.restrict_restrict_of_subset hBU]
    rw [hlhs, Φ_diffeo.setLIntegral_riemannianVolume_eq one_ne_zero b.toBasis φ_M,
      b.addHaar_eq_volume, toPartialDiffeomorphOne_source hnormD,
      coe_toPartialDiffeomorphOne hnormD]
    have hind : ∀ v ∈ D,
        ENNReal.ofReal (TauCeti.riemannianJacobian (I := I) b.toBasis (riemannianExp I M p) v) *
          φ_M (riemannianExp I M p v) =
        S.indicator (fun v ↦ ENNReal.ofReal (TauCeti.riemannianJacobian (I := I) b.toBasis
          (riemannianExp I M p) v) *
          (ENNReal.ofReal ‖mgradient I f (riemannianExp I M p v)‖ * g (Φ₀ v))) v := fun v hv ↦ by
      by_cases hvB : riemannianExp I M p v ∈ B
      · have hvS : v ∈ S := ⟨hv, hvB⟩
        simp only [φ_M, indicator_of_mem hvB, indicator_of_mem hvS, Φ₀, expExt, hv, ↓reduceIte]
      · have hvS : v ∉ S := fun hs ↦ hvB hs.2
        simp only [φ_M, indicator_of_notMem hvB, indicator_of_notMem hvS, mul_zero]
    rw [setLIntegral_congr_fun hnormD.isOpen.measurableSet hind, lintegral_indicator hS_meas,
      Measure.restrict_restrict_of_subset inter_subset_left]
  have hc_coe : ENNReal.ofReal (c : ℝ) = (c : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
  have hvol_upper :
      ∫⁻ x in B, ENNReal.ofReal ‖mgradient I f x‖ * g x ∂TauCeti.riemannianVolume I M ≤
        (c : ℝ≥0∞) ^ 2 * ∫⁻ s : ℝ, ψ s := by
    rw [hcov_vol, ← hcoarea_E, ← lintegral_const_mul' _ _ (by simp)]
    refine setLIntegral_mono' hS_meas fun v hv ↦ ?_
    have hvD : v ∈ D := hv.1
    have hJ := (hJ_b v (hD_sub_r hvD)).2
    have hgrad := (norm_fderiv_comp_riemannianExp_bounds (I := I) p hc hnormR hexp_b hlog_b hf
      (hD_sub_R hvD)).2
    rw [(hF_eq v hvD).2, ContinuousLinearMap.normDet_adjoint_eq_norm]
    calc ENNReal.ofReal (TauCeti.riemannianJacobian (I := I) b.toBasis (riemannianExp I M p) v) *
          (ENNReal.ofReal ‖mgradient I f (riemannianExp I M p v)‖ * g (Φ₀ v))
        ≤ (c : ℝ≥0∞) * (((c : ℝ≥0∞) * ENNReal.ofReal ‖fderiv ℝ (f ∘ riemannianExp I M p) v‖) *
            g (Φ₀ v)) := by
          gcongr
          · exact hc_coe ▸ ENNReal.ofReal_le_ofReal hJ
          · rw [← hc_coe, ← ENNReal.ofReal_mul hc_pos.le]
            exact ENNReal.ofReal_le_ofReal hgrad
      _ = (c : ℝ≥0∞) ^ 2 * (ENNReal.ofReal ‖fderiv ℝ (f ∘ riemannianExp I M p) v‖ * g (Φ₀ v)) := by
          ring
  have hvol_lower :
      ∫⁻ s : ℝ, ψ s ≤
        (c : ℝ≥0∞) ^ 2 * ∫⁻ x in B, ENNReal.ofReal ‖mgradient I f x‖ * g x
          ∂TauCeti.riemannianVolume I M := by
    rw [hcov_vol, ← hcoarea_E, ← lintegral_const_mul' _ _ (by simp)]
    refine setLIntegral_mono' hS_meas fun v hv ↦ ?_
    have hvD : v ∈ D := hv.1
    have hJ_low : (1 : ℝ) ≤ (c : ℝ) *
        TauCeti.riemannianJacobian (I := I) b.toBasis (riemannianExp I M p) v :=
      (inv_le_iff_one_le_mul₀' hc_pos).mp (hJ_b v (hD_sub_r hvD)).1
    have hgrad := (norm_fderiv_comp_riemannianExp_bounds (I := I) p hc hnormR hexp_b hlog_b hf
      (hD_sub_R hvD)).1
    rw [(hF_eq v hvD).2, ContinuousLinearMap.normDet_adjoint_eq_norm]
    calc ENNReal.ofReal ‖fderiv ℝ (f ∘ riemannianExp I M p) v‖ * g (Φ₀ v)
        ≤ 1 * (((c : ℝ≥0∞) * ENNReal.ofReal ‖mgradient I f (riemannianExp I M p v)‖) *
            g (Φ₀ v)) := by
          rw [one_mul]; gcongr
          rw [← hc_coe, ← ENNReal.ofReal_mul hc_pos.le]
          exact ENNReal.ofReal_le_ofReal hgrad
      _ ≤ ((c : ℝ≥0∞) * ENNReal.ofReal (TauCeti.riemannianJacobian (I := I) b.toBasis
            (riemannianExp I M p) v)) *
          (((c : ℝ≥0∞) * ENNReal.ofReal ‖mgradient I f (riemannianExp I M p v)‖) * g (Φ₀ v)) := by
          gcongr
          rw [← ENNReal.ofReal_one, ← hc_coe, ← ENNReal.ofReal_mul hc_pos.le]
          exact ENNReal.ofReal_le_ofReal hJ_low
      _ = (c : ℝ≥0∞) ^ 2 * (ENNReal.ofReal (TauCeti.riemannianJacobian (I := I) b.toBasis
            (riemannianExp I M p) v) *
          (ENNReal.ofReal ‖mgradient I f (riemannianExp I M p v)‖ * g (Φ₀ v))) := by ring
  let ν_M : Measure M := (μHE[d] : Measure M).restrict U
  let ν_V : Measure M := ((μHE[d] : Measure (TangentSpace I p)).restrict D).map Φ₀
  have hν_MV : ν_M ≤ ((c : ℝ≥0∞) ^ d) • ν_V := Measure.le_iff.mpr fun Z hZ ↦ by
    dsimp only [ν_M, ν_V]
    rw [Measure.restrict_apply hZ, smul_apply, smul_eq_mul,
      Measure.map_apply hΦ₀_meas hZ, Measure.restrict_apply (hZ.preimage hΦ₀_meas)]
    have hpre_eq : Φ₀ ⁻¹' Z ∩ D = (riemannianExp I M p) ⁻¹' Z ∩ D := by
      ext v; simp only [mem_inter_iff, mem_preimage, Φ₀, expExt]
      exact ⟨fun ⟨hz, hv⟩ ↦ ⟨by simpa [hv] using hz, hv⟩,
        fun ⟨hz, hv⟩ ↦ ⟨by simp [hv, hz], hv⟩⟩
    have himg_eq : Z ∩ U = riemannianExp I M p '' ((riemannianExp I M p) ⁻¹' Z ∩ D) := by
      ext q; simp only [U, mem_inter_iff, mem_image, mem_preimage]
      exact ⟨fun ⟨hqZ, v, hvD, hvq⟩ ↦ ⟨v, ⟨hvq.symm ▸ hqZ, hvD⟩, hvq⟩,
        fun ⟨v, ⟨hvZ, hvD⟩, hvq⟩ ↦ ⟨hvq ▸ hvZ, v, hvD, hvq⟩⟩
    rw [hpre_eq, himg_eq]
    exact ((hlip_exp.mono hD_sub_r).mono inter_subset_right).euclideanHausdorffMeasure_image_le d
  have hν_VM : ν_V ≤ ((c : ℝ≥0∞) ^ d) • ν_M := Measure.le_iff.mpr fun Z hZ ↦ by
    dsimp only [ν_M, ν_V]
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply hZ,
      Measure.map_apply hΦ₀_meas hZ, Measure.restrict_apply (hZ.preimage hΦ₀_meas)]
    have himg_log : Φ₀ ⁻¹' Z ∩ D = riemannianLog I M p (Metric.ball 0 R) '' (Z ∩ U) := by
      ext v; simp only [U, mem_inter_iff, mem_preimage, mem_image, Φ₀, expExt]
      refine ⟨fun ⟨hz, hvD⟩ ↦ ?_, ?_⟩
      · simp only [hvD, ↓reduceIte] at hz
        exact ⟨riemannianExp I M p v, ⟨hz, v, hvD, rfl⟩,
          hnormR.riemannianLog_riemannianExp (hD_sub_R hvD)⟩
      · rintro ⟨_, ⟨hqZ, u, huD, rfl⟩, rfl⟩
        rw [hnormR.riemannianLog_riemannianExp (hD_sub_R huD)]
        simp [huD, hqZ]
    rw [himg_log]
    exact ((hlip_log.mono (image_mono hD_sub_r)).mono
      inter_subset_right).euclideanHausdorffMeasure_image_le d
  refine ⟨ψ, hψ_meas, hvol_upper, hvol_lower, fun s ↦ ?_⟩
  let h_s : M → ℝ≥0∞ := (B ∩ f ⁻¹' {s}).indicator g
  have hBs_meas : MeasurableSet (B ∩ f ⁻¹' {s}) :=
    hB.inter ((measurableSet_singleton s).preimage hf.continuous.measurable)
  have hhs_meas : Measurable h_s := hg.indicator hBs_meas
  have hlhs_νM : ∫⁻ x, h_s x ∂ν_M = ∫⁻ x in B ∩ f ⁻¹' {s}, g x ∂μHE[d] := by
    rw [lintegral_indicator hBs_meas,
      Measure.restrict_restrict_of_subset (inter_subset_left.trans hBU)]
  have hlhs_νV : ∫⁻ x, h_s x ∂ν_V = ψ s := by
    rw [lintegral_map hhs_meas hΦ₀_meas]
    have hcongr : ∀ v ∈ D, h_s (Φ₀ v) = (S ∩ F ⁻¹' {s}).indicator (g ∘ Φ₀) v := fun v hvD ↦ by
      have hΦv : Φ₀ v = riemannianExp I M p v := by simp [Φ₀, expExt, hvD]
      have hFv : F v = f (riemannianExp I M p v) := (hF_eq v hvD).1
      by_cases hmem : riemannianExp I M p v ∈ B ∩ f ⁻¹' {s}
      · have hvSF : v ∈ S ∩ F ⁻¹' {s} := ⟨⟨hvD, hmem.1⟩, by rw [mem_preimage, hFv]; exact hmem.2⟩
        simp only [h_s, hΦv, indicator_of_mem hmem, indicator_of_mem hvSF, Function.comp_apply]
      · have hvSF : v ∉ S ∩ F ⁻¹' {s} := fun h ↦ hmem ⟨h.1.2, by
          have := h.2; rwa [mem_preimage, hFv] at this⟩
        simp only [h_s, hΦv, indicator_of_notMem hmem, indicator_of_notMem hvSF]
    have hSF_meas : MeasurableSet (S ∩ F ⁻¹' {s}) :=
      hS_meas.inter ((measurableSet_singleton s).preimage hF_cd.continuous.measurable)
    rw [setLIntegral_congr_fun hnormD.isOpen.measurableSet hcongr, lintegral_indicator hSF_meas,
      Measure.restrict_restrict_of_subset (inter_subset_left.trans inter_subset_left)]
    rfl
  constructor
  · rw [← hlhs_νM, ← hlhs_νV, ← smul_eq_mul, ← lintegral_smul_measure]
    exact MeasureTheory.lintegral_mono' hν_MV le_rfl
  · rw [← hlhs_νM, ← hlhs_νV, ← smul_eq_mul, ← lintegral_smul_measure]
    exact MeasureTheory.lintegral_mono' hν_VM le_rfl

/-- **Weighted Riemannian coarea formula (`ℝ≥0∞` form).** On a smooth boundaryless Hausdorff
Lindelöf Riemannian manifold of dimension `n ≥ 1`, for every `C¹` function `f : M → ℝ` and every
Borel measurable weight `g : M → ℝ≥0∞`, the integral of `‖mgradient I f x‖ * g x` against
`TauCeti.riemannianVolume I M` equals the iterated fiber integral over `ℝ` against normalized
codimension-one Hausdorff measure `μHE[Module.finrank ℝ E - 1]`. -/
theorem lintegral_norm_mgradient_mul_eq_lintegral_fiber_euclideanHausdorffMeasure
    (hn : 1 ≤ Module.finrank ℝ E) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f)
    {g : M → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, ENNReal.ofReal ‖mgradient I f x‖ * g x ∂TauCeti.riemannianVolume I M =
      ∫⁻ s : ℝ, ∫⁻ x in f ⁻¹' {s}, g x ∂μHE[Module.finrank ℝ E - 1] := by
  rcases isEmpty_or_nonempty M with hM | hM
  · simp
  set d := Module.finrank ℝ E - 1
  set IL := ∫⁻ x, ENNReal.ofReal ‖mgradient I f x‖ * g x ∂TauCeti.riemannianVolume I M
  set IR := ∫⁻ s : ℝ, ∫⁻ x in f ⁻¹' {s}, g x ∂μHE[d]
  have hbound : ∀ {c : ℝ≥0}, 1 < c →
      IL ≤ (c : ℝ≥0∞) ^ (d + 2) * IR ∧ IR ≤ (c : ℝ≥0∞) ^ (d + 2) * IL := by
    intro c hc
    choose U hpU hU_open hU_loc using fun p : M ↦ local_coarea_bounds (I := I) hn p hc hf
    obtain ⟨p, hp_cov⟩ := exists_nat_open_cover hU_open hpU
    let B : ℕ → Set M := disjointed fun k ↦ U (p k)
    have hB_meas (k : ℕ) : MeasurableSet (B k) :=
      MeasurableSet.disjointed (fun j ↦ (hU_open (p j)).measurableSet) k
    have hB_disj : Pairwise (Disjoint on B) := disjoint_disjointed _
    have hB_union : (⋃ k : ℕ, B k) = univ := iUnion_disjointed.trans hp_cov
    choose ψ hψ_meas hvol_u hvol_l hfib_b using fun k : ℕ ↦
      hU_loc (p k) (hB_meas k) (disjointed_subset _ k) hg
    have hIL_sum : IL = ∑' k : ℕ,
        ∫⁻ x in B k, ENNReal.ofReal ‖mgradient I f x‖ * g x ∂TauCeti.riemannianVolume I M := by
      dsimp only [IL]; rw [← setLIntegral_univ, ← hB_union, lintegral_iUnion hB_meas hB_disj]
    have hψ_tsum : ∫⁻ s : ℝ, ∑' k : ℕ, ψ k s = ∑' k : ℕ, ∫⁻ s : ℝ, ψ k s :=
      lintegral_tsum hψ_meas
    have hfib_sum (s : ℝ) :
        (∑' k : ℕ, ∫⁻ x in B k ∩ f ⁻¹' {s}, g x ∂μHE[d]) = ∫⁻ x in f ⁻¹' {s}, g x ∂μHE[d] := by
      have hunion_s : (⋃ k : ℕ, B k ∩ f ⁻¹' {s}) = f ⁻¹' {s} := by
        rw [← iUnion_inter, hB_union, univ_inter]
      have hdisj_s : Pairwise (Disjoint on fun k : ℕ ↦ B k ∩ f ⁻¹' {s}) :=
        fun i j hij ↦ (hB_disj hij).mono inter_subset_left inter_subset_left
      have hmeas_s (k : ℕ) : MeasurableSet (B k ∩ f ⁻¹' {s}) :=
        (hB_meas k).inter ((measurableSet_singleton s).preimage hf.continuous.measurable)
      exact (lintegral_iUnion hmeas_s hdisj_s g).symm.trans
        (congrArg (fun S ↦ ∫⁻ x in S, g x ∂μHE[d]) hunion_s)
    have hIR_le_ψ : IR ≤ (c : ℝ≥0∞) ^ d * ∑' k : ℕ, ∫⁻ s : ℝ, ψ k s := by
      rw [← hψ_tsum, ← lintegral_const_mul' _ _ (by simp)]
      refine lintegral_mono fun s ↦ ?_
      rw [← hfib_sum s, ← ENNReal.tsum_mul_left]
      exact Summable.tsum_le_tsum (fun k ↦ (hfib_b k s).1) CompleteLattice.summable
        CompleteLattice.summable
    have hψ_le_IR : (∑' k : ℕ, ∫⁻ s : ℝ, ψ k s) ≤ (c : ℝ≥0∞) ^ d * IR := by
      rw [← hψ_tsum, ← lintegral_const_mul' _ _ (by simp)]
      refine lintegral_mono fun s ↦ ?_
      rw [← hfib_sum s, ← ENNReal.tsum_mul_left]
      exact Summable.tsum_le_tsum (fun k ↦ (hfib_b k s).2) CompleteLattice.summable
        CompleteLattice.summable
    have hIL_le_ψ : IL ≤ (c : ℝ≥0∞) ^ 2 * ∑' k : ℕ, ∫⁻ s : ℝ, ψ k s := by
      rw [hIL_sum, ← ENNReal.tsum_mul_left]
      exact Summable.tsum_le_tsum hvol_u CompleteLattice.summable CompleteLattice.summable
    have hψ_le_IL : (∑' k : ℕ, ∫⁻ s : ℝ, ψ k s) ≤ (c : ℝ≥0∞) ^ 2 * IL := by
      rw [hIL_sum, ← ENNReal.tsum_mul_left]
      exact Summable.tsum_le_tsum hvol_l CompleteLattice.summable CompleteLattice.summable
    constructor
    · calc IL ≤ (c : ℝ≥0∞) ^ 2 * ∑' k : ℕ, ∫⁻ s : ℝ, ψ k s := hIL_le_ψ
        _ ≤ (c : ℝ≥0∞) ^ 2 * ((c : ℝ≥0∞) ^ d * IR) := by gcongr
        _ = (c : ℝ≥0∞) ^ (d + 2) * IR := by ring
    · calc IR ≤ (c : ℝ≥0∞) ^ d * ∑' k : ℕ, ∫⁻ s : ℝ, ψ k s := hIR_le_ψ
        _ ≤ (c : ℝ≥0∞) ^ d * ((c : ℝ≥0∞) ^ 2 * IL) := by gcongr
        _ = (c : ℝ≥0∞) ^ (d + 2) * IL := by ring
  let cm (m : ℕ) : ℝ≥0 := ⟨1 + 1 / ((m : ℝ) + 1), by positivity⟩
  have hcm_gt (m : ℕ) : 1 < cm m := by
    rw [← NNReal.coe_lt_coe]; exact lt_add_of_pos_right 1 (by positivity)
  have hcm_tendsto : Tendsto (fun m : ℕ ↦ ((cm m : ℝ≥0∞) ^ (d + 2))) atTop (𝓝 1) := by
    have h0 : Tendsto (fun m : ℕ ↦ 1 + 1 / ((m : ℝ) + 1)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    have hpow : Tendsto (fun m : ℕ ↦ (1 + 1 / ((m : ℝ) + 1)) ^ (d + 2)) atTop (𝓝 1) := by
      simpa using h0.pow (d + 2)
    have henn := (ENNReal.continuous_ofReal.tendsto 1).comp hpow
    rw [ENNReal.ofReal_one] at henn
    refine henn.congr fun m ↦ ?_
    dsimp only [Function.comp_apply]
    rw [ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_coe_nnreal]
    rfl
  have hle_of_seq : ∀ {A B : ℝ≥0∞}, (∀ m : ℕ, A ≤ (cm m : ℝ≥0∞) ^ (d + 2) * B) → A ≤ B := by
    intro A B hAB
    by_cases hB : B = ⊤
    · rw [hB]; exact le_top
    · have hlim : Tendsto (fun m : ℕ ↦ (cm m : ℝ≥0∞) ^ (d + 2) * B) atTop (𝓝 (1 * B)) :=
        ENNReal.Tendsto.mul_const hcm_tendsto (Or.inr hB)
      rw [one_mul] at hlim
      exact ge_of_tendsto hlim (Eventually.of_forall hAB)
  exact le_antisymm (hle_of_seq fun m ↦ (hbound (hcm_gt m)).1)
    (hle_of_seq fun m ↦ (hbound (hcm_gt m)).2)

/-- Set-restricted weighted `ℝ≥0∞` Riemannian coarea formula over a Borel set `A ⊆ M`. -/
theorem setLIntegral_norm_mgradient_mul_eq_lintegral_fiber_euclideanHausdorffMeasure
    (hn : 1 ≤ Module.finrank ℝ E) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f)
    {A : Set M} (hA : MeasurableSet A) {g : M → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x in A, ENNReal.ofReal ‖mgradient I f x‖ * g x ∂TauCeti.riemannianVolume I M =
      ∫⁻ s : ℝ, ∫⁻ x in A ∩ f ⁻¹' {s}, g x ∂μHE[Module.finrank ℝ E - 1] := by
  have hlhs : ∫⁻ x in A, ENNReal.ofReal ‖mgradient I f x‖ * g x ∂TauCeti.riemannianVolume I M =
      ∫⁻ x, ENNReal.ofReal ‖mgradient I f x‖ * A.indicator g x ∂TauCeti.riemannianVolume I M := by
    rw [← lintegral_indicator hA]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ A <;> simp [hx]
  rw [hlhs, lintegral_norm_mgradient_mul_eq_lintegral_fiber_euclideanHausdorffMeasure hn hf
    (hg.indicator hA)]
  refine lintegral_congr fun s ↦ ?_
  rw [lintegral_indicator hA, Measure.restrict_restrict hA, inter_comm]

omit [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- For a `C¹` function `f : M → ℝ` and Borel measurable `g : M → ℝ≥0∞`, the fiber integral
`s ↦ ∫⁻ x in f ⁻¹' {s}, g x ∂μHE[Module.finrank ℝ E - 1]` is Lebesgue almost everywhere measurable
on `ℝ`. -/
theorem aemeasurable_lintegral_fiber_euclideanHausdorffMeasure
    (hn : 1 ≤ Module.finrank ℝ E) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f)
    {g : M → ℝ≥0∞} (hg : Measurable g) :
    AEMeasurable (fun s : ℝ ↦ ∫⁻ x in f ⁻¹' {s}, g x ∂μHE[Module.finrank ℝ E - 1]) volume := by
  rcases isEmpty_or_nonempty M with hM | hM
  · have h0 (s : ℝ) :
        (∫⁻ x in f ⁻¹' {s}, g x ∂μHE[Module.finrank ℝ E - 1]) = 0 := by
      rw [eq_empty_of_isEmpty (f ⁻¹' {s}), Measure.restrict_empty, lintegral_zero_measure]
    simp_rw [h0]
    exact aemeasurable_const
  set d := Module.finrank ℝ E - 1
  have hset_meas : ∀ {T : Set M}, MeasurableSet T →
      AEMeasurable (fun s : ℝ ↦ μHE[d] (T ∩ f ⁻¹' {s})) volume := by
    intro T hT
    have hc2 : (1 : ℝ≥0) < 2 := by norm_num
    have hlocal (p : M) : ∃ U : Set M, p ∈ U ∧ IsOpen U ∧
        ∀ {A : Set M}, MeasurableSet A → A ⊆ U →
          AEMeasurable (fun s : ℝ ↦ μHE[d] (A ∩ f ⁻¹' {s})) volume := by
      obtain ⟨r, R, hr, hr_lt_R, hnormR, hnorm_r, hlip_exp, hlip_log, -, -, -⟩ :=
        exists_distorted_normal_ball (I := I) p hc2
      obtain ⟨F, K, -, hF_lip, hF_eq⟩ :=
        exists_lipschitz_extension_comp_riemannianExp (I := I) p hr hnorm_r hf
      let D : Set (TangentSpace I p) := Metric.ball 0 (r / 2)
      have hD_sub_r : D ⊆ Metric.ball 0 r := Metric.ball_subset_ball (half_lt_self hr).le
      have hD_sub_R : D ⊆ Metric.ball 0 R := hD_sub_r.trans (Metric.ball_subset_ball hr_lt_R.le)
      have hnormD : IsNormalDomain I M p D := hnorm_r.ball hD_sub_r (half_pos hr)
      let U : Set M := riemannianExp I M p '' D
      refine ⟨U, hnormD.self_mem_image, hnormD.isOpen_image, fun {A} hA hAU ↦ ?_⟩
      let _ : MeasurableSpace (TangentSpace I p) := borel (TangentSpace I p)
      have _ : BorelSpace (TangentSpace I p) := ⟨rfl⟩
      let Φ₀ := expExt (I := I) p D
      have hΦ₀_meas : Measurable Φ₀ := measurable_expExt (I := I) p hnormD
      let S : Set (TangentSpace I p) := D ∩ (riemannianExp I M p) ⁻¹' A
      have hS_meas : MeasurableSet S := by
        have hpre : S = D ∩ Φ₀ ⁻¹' A := by
          ext v; simp only [S, mem_inter_iff, mem_preimage, Φ₀, expExt]
          exact ⟨fun ⟨hv, ha⟩ ↦ ⟨hv, by simp [hv, ha]⟩,
            fun ⟨hv, ha⟩ ↦ ⟨hv, by simpa [hv] using ha⟩⟩
        rw [hpre]; exact hnormD.isOpen.measurableSet.inter (hA.preimage hΦ₀_meas)
      have hS_nullM : NullMeasurableSet S (volume : Measure (TangentSpace I p)) :=
        hS_meas.nullMeasurableSet
      obtain ⟨K₀, hK₀_sub, hK₀_sigma, hK₀_ae⟩ :=
        MeasureTheory.NullMeasurableSet.exists_isSigmaCompact_subset_ae_eq hS_nullM
      let K_M : Set M := riemannianExp I M p '' K₀
      have hKM_sub : K_M ⊆ A := by rintro _ ⟨v, hv, rfl⟩; exact (hK₀_sub hv).2
      have hKM_sigma : IsSigmaCompact K_M := hK₀_sigma.image_of_continuousOn
        (((continuousOn_riemannianExp (I := I) (M := M) p).mono hnormD.subset_expDomain).mono
          (hK₀_sub.trans inter_subset_left))
      have hf_lip_U : LipschitzOnWith (K * 2) f U := by
        have hcomp_lip : LipschitzOnWith (K * 2) (F ∘ riemannianLog I M p (Metric.ball 0 R)) U :=
          hF_lip.comp_lipschitzOnWith (hlip_log.mono (image_mono hD_sub_r))
        intro q₁ hq₁ q₂ hq₂
        obtain ⟨v₁, hv₁, rfl⟩ := hq₁
        obtain ⟨v₂, hv₂, rfl⟩ := hq₂
        have h1 : (F ∘ riemannianLog I M p (Metric.ball 0 R)) (riemannianExp I M p v₁) =
            f (riemannianExp I M p v₁) := by
          simp only [Function.comp_apply, hnormR.riemannianLog_riemannianExp (hD_sub_R hv₁),
            (hF_eq v₁ hv₁).1]
        have h2 : (F ∘ riemannianLog I M p (Metric.ball 0 R)) (riemannianExp I M p v₂) =
            f (riemannianExp I M p v₂) := by
          simp only [Function.comp_apply, hnormR.riemannianLog_riemannianExp (hD_sub_R hv₂),
            (hF_eq v₂ hv₂).1]
        rw [← h1, ← h2]
        exact hcomp_lip (mem_image_of_mem _ hv₁) (mem_image_of_mem _ hv₂)
      have hnull_diff : (μH[Module.finrank ℝ ℝ + (d : ℝ)] : Measure M) (A \ K_M) = 0 := by
        have hdim_sum : (Module.finrank ℝ ℝ : ℝ) + (d : ℝ) =
            (Module.finrank ℝ (TangentSpace I p) : ℝ) := by
          rw [Module.finrank_self, finrank_tangentSpace p]
          exact_mod_cast Nat.add_sub_of_le hn
        rw [hdim_sum]
        have hdiff_img : A \ K_M ⊆ riemannianExp I M p '' (S \ K₀) := fun q ⟨hqA, hqK⟩ ↦ by
          obtain ⟨v, hvD, rfl⟩ := hAU hqA
          exact ⟨v, ⟨⟨hvD, hqA⟩, fun hvK ↦ hqK (mem_image_of_mem _ hvK)⟩, rfl⟩
        have hvol0 : (volume : Measure (TangentSpace I p)) (S \ K₀) = 0 := (ae_eq_set.mp hK₀_ae).2
        rw [← InnerProductSpace.euclideanHausdorffMeasure_eq_volume,
          euclideanHausdorffMeasure_eq_zero_iff] at hvol0
        have hnull_S : (μH[(Module.finrank ℝ (TangentSpace I p) : ℝ)] :
            Measure (TangentSpace I p)) (S \ K₀) = 0 := by
          simpa only [finrank_tangentSpace p] using hvol0
        exact measure_mono_null hdiff_img <| nonpos_iff_eq_zero.mp <|
          (((hlip_exp.mono hD_sub_r).mono
            (sdiff_subset.trans inter_subset_left)).hausdorffMeasure_image_le
              (Nat.cast_nonneg _)).trans (by rw [hnull_S, mul_zero])
      simp only [euclideanHausdorffMeasure_def, _root_.smul_apply]
      exact ((hf_lip_U.mono hAU).aemeasurable_hausdorffMeasure_inter_preimage
        volume hKM_sub hKM_sigma hnull_diff).const_smul _
    choose U hpU hU_open hU_meas using hlocal
    obtain ⟨p, hp_cov⟩ := exists_nat_open_cover hU_open hpU
    let B : ℕ → Set M := disjointed fun k ↦ U (p k)
    have hB_meas (k : ℕ) : MeasurableSet (B k) :=
      MeasurableSet.disjointed (fun j ↦ (hU_open (p j)).measurableSet) k
    have hB_disj : Pairwise (Disjoint on B) := disjoint_disjointed _
    have hB_union : (⋃ k : ℕ, B k) = univ := iUnion_disjointed.trans hp_cov
    have hk_meas (k : ℕ) :
        AEMeasurable (fun s : ℝ ↦ μHE[d] ((B k ∩ T) ∩ f ⁻¹' {s})) volume :=
      hU_meas (p k) ((hB_meas k).inter hT) (inter_subset_left.trans (disjointed_subset _ k))
    have heq_sup (s : ℝ) : (∑' k : ℕ, μHE[d] ((B k ∩ T) ∩ f ⁻¹' {s})) =
        ⨆ N : Finset ℕ, ∑ k ∈ N, μHE[d] ((B k ∩ T) ∩ f ⁻¹' {s}) := tsum_eq_iSup_sum
    have h_iSup : AEMeasurable
        (fun s : ℝ ↦ ⨆ N : Finset ℕ, ∑ k ∈ N, μHE[d] ((B k ∩ T) ∩ f ⁻¹' {s})) volume :=
      AEMeasurable.iSup fun N ↦ Finset.aemeasurable_fun_sum N fun k _ ↦ hk_meas k
    refine h_iSup.congr (Eventually.of_forall fun s ↦ ?_)
    dsimp only
    rw [← heq_sup s]
    have hunion_s : (⋃ k : ℕ, (B k ∩ T) ∩ f ⁻¹' {s}) = T ∩ f ⁻¹' {s} := by
      ext x; simp only [mem_iUnion, mem_inter_iff]
      refine ⟨fun ⟨_, ⟨_, hxT⟩, hxf⟩ ↦ ⟨hxT, hxf⟩, fun ⟨hxT, hxf⟩ ↦ ?_⟩
      obtain ⟨k, hxk⟩ := mem_iUnion.mp (hB_union ▸ mem_univ x)
      exact ⟨k, ⟨hxk, hxT⟩, hxf⟩
    have hdisj_s : Pairwise (Disjoint on fun k : ℕ ↦ (B k ∩ T) ∩ f ⁻¹' {s}) :=
      fun i j hij ↦ (hB_disj hij).mono (inter_subset_left.trans inter_subset_left)
        (inter_subset_left.trans inter_subset_left)
    have hm_s (k : ℕ) : MeasurableSet ((B k ∩ T) ∩ f ⁻¹' {s}) :=
      ((hB_meas k).inter hT).inter ((measurableSet_singleton s).preimage hf.continuous.measurable)
    exact (measure_iUnion hdisj_s hm_s).symm.trans (congrArg _ hunion_s)
  refine Measurable.ennreal_induction ?_ ?_ ?_ hg
  · intro c T hT
    simp_rw [lintegral_indicator hT, Measure.restrict_restrict hT, lintegral_const,
      Measure.restrict_apply_univ]
    exact (hset_meas hT).const_mul c
  · intro g₁ g₂ _ hg₁ _ ih₁ ih₂
    simp_rw [Pi.add_apply, lintegral_add_left hg₁]
    exact ih₁.add ih₂
  · intro g_seq hg_seq hmono ih
    have heq (s : ℝ) : (∫⁻ x in f ⁻¹' {s}, ⨆ k, g_seq k x ∂μHE[d]) =
        ⨆ k, ∫⁻ x in f ⁻¹' {s}, g_seq k x ∂μHE[d] := lintegral_iSup hg_seq hmono
    simp_rw [heq]
    exact AEMeasurable.iSup ih

lemma ae_fiber_null_of_riemannianVolume_eq_zero
    (hn : 1 ≤ Module.finrank ℝ E) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f)
    {N : Set M} (hN : TauCeti.riemannianVolume I M N = 0) :
    ∀ᵐ s : ℝ, μHE[Module.finrank ℝ E - 1] (N ∩ f ⁻¹' {s}) = 0 := by
  have hC_meas := measurableSet_mgradient_eq_zero hf
  have hcoarea_crit := setLIntegral_norm_mgradient_mul_eq_lintegral_fiber_euclideanHausdorffMeasure
    hn hf hC_meas (g := fun _ ↦ 1) measurable_const
  have hlhs_crit : ∫⁻ x in {x : M | mgradient I f x = 0},
      ENNReal.ofReal ‖mgradient I f x‖ * 1 ∂TauCeti.riemannianVolume I M = 0 := by
    refine (setLIntegral_congr_fun hC_meas fun x hx ↦ ?_).trans lintegral_zero
    simp [mem_ofPred_eq.mp hx]
  rw [hlhs_crit] at hcoarea_crit
  simp only [lintegral_const, one_mul, Measure.restrict_apply_univ] at hcoarea_crit
  have hcrit_meas : AEMeasurable
      (fun s : ℝ ↦ μHE[Module.finrank ℝ E - 1] ({x : M | mgradient I f x = 0} ∩ f ⁻¹' {s}))
      volume := by
    simpa only [lintegral_indicator hC_meas, Measure.restrict_restrict hC_meas, lintegral_const,
      one_mul, Measure.restrict_apply_univ, inter_comm] using
      aemeasurable_lintegral_fiber_euclideanHausdorffMeasure hn hf
        ((measurable_const (a := (1 : ℝ≥0∞))).indicator hC_meas)
  have hcrit_ae := (lintegral_eq_zero_iff' hcrit_meas).mp hcoarea_crit.symm
  let R := toMeasurable (TauCeti.riemannianVolume I M) N \ {x : M | mgradient I f x = 0}
  have hR_meas : MeasurableSet R := (measurableSet_toMeasurable _ _).diff hC_meas
  have hR_vol0 : TauCeti.riemannianVolume I M R = 0 :=
    measure_mono_null sdiff_subset ((measure_toMeasurable N).trans hN)
  have hcoarea_R := setLIntegral_norm_mgradient_mul_eq_lintegral_fiber_euclideanHausdorffMeasure
    hn hf hR_meas (g := fun _ ↦ ⊤) measurable_const
  rw [Measure.restrict_zero_set hR_vol0, lintegral_zero_measure] at hcoarea_R
  have hR_fib_meas : AEMeasurable
      (fun s : ℝ ↦ ∫⁻ _ in R ∩ f ⁻¹' {s}, (⊤ : ℝ≥0∞) ∂μHE[Module.finrank ℝ E - 1]) volume := by
    simpa only [lintegral_indicator hR_meas, Measure.restrict_restrict hR_meas, inter_comm] using
      aemeasurable_lintegral_fiber_euclideanHausdorffMeasure hn hf
        ((measurable_const (a := (⊤ : ℝ≥0∞))).indicator hR_meas)
  filter_upwards [hcrit_ae, (lintegral_eq_zero_iff' hR_fib_meas).mp hcoarea_R.symm]
    with s hs_crit hs_R
  simp only [Pi.zero_apply, lintegral_const, Measure.restrict_apply_univ] at hs_crit hs_R
  have hR0 : μHE[Module.finrank ℝ E - 1] (R ∩ f ⁻¹' {s}) = 0 :=
    (_root_.mul_eq_zero.mp hs_R).resolve_left ENNReal.top_ne_zero
  refine measure_mono_null (t := (R ∩ f ⁻¹' {s}) ∪ ({x : M | mgradient I f x = 0} ∩ f ⁻¹' {s}))
    (fun x ⟨hxN, hxf⟩ ↦ ?_) (measure_union_null hR0 hs_crit)
  by_cases hxg : mgradient I f x = 0
  · exact Or.inr ⟨hxg, hxf⟩
  · exact Or.inl ⟨⟨subset_toMeasurable _ _ hxN, hxg⟩, hxf⟩

private lemma bochner_coarea_nnreal (hn : 1 ≤ Module.finrank ℝ E) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 1 f) {u : M → ℝ≥0} (hu : Measurable u)
    (hint : Integrable (fun x ↦ ‖mgradient I f x‖ * (u x : ℝ)) (TauCeti.riemannianVolume I M)) :
    (∀ᵐ s : ℝ, IntegrableOn (fun x ↦ (u x : ℝ)) (f ⁻¹' {s}) μHE[Module.finrank ℝ E - 1]) ∧
      Integrable (fun s : ℝ ↦ ∫ x in f ⁻¹' {s}, (u x : ℝ) ∂μHE[Module.finrank ℝ E - 1]) volume ∧
      ∫ x, ‖mgradient I f x‖ * (u x : ℝ) ∂TauCeti.riemannianVolume I M =
        ∫ s : ℝ, ∫ x in f ⁻¹' {s}, (u x : ℝ) ∂μHE[Module.finrank ℝ E - 1] := by
  set d := Module.finrank ℝ E - 1
  have hG_meas := aemeasurable_lintegral_fiber_euclideanHausdorffMeasure hn hf hu.coe_nnreal_ennreal
  have hfin : (∫⁻ s : ℝ, ∫⁻ x in f ⁻¹' {s}, (u x : ℝ≥0∞) ∂μHE[d]) ≠ ⊤ := by
    rw [← lintegral_norm_mgradient_mul_eq_lintegral_fiber_euclideanHausdorffMeasure hn hf
      hu.coe_nnreal_ennreal]
    simpa only [ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_coe_nnreal] using
      hint.lintegral_lt_top.ne
  have hfib : ∀ᵐ s : ℝ, IntegrableOn (fun x ↦ (u x : ℝ)) (f ⁻¹' {s}) μHE[d] := by
    filter_upwards [ae_lt_top' hG_meas hfin] with s hs
    simpa only [IntegrableOn, ENNReal.coe_toReal] using
      integrable_toReal_of_lintegral_ne_top hu.coe_nnreal_ennreal.aemeasurable hs.ne
  have houter : Integrable (fun s : ℝ ↦ ∫ x in f ⁻¹' {s}, (u x : ℝ) ∂μHE[d]) volume :=
    (integrable_toReal_of_lintegral_ne_top hG_meas hfin).congr <| Eventually.of_forall fun _ ↦ by
      simpa only [ENNReal.coe_toReal] using
        (integral_toReal hu.coe_nnreal_ennreal.aemeasurable
          (Eventually.of_forall fun _ ↦ ENNReal.coe_lt_top)).symm
  refine ⟨hfib, houter, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun x ↦ mul_nonneg (norm_nonneg _) (u x).coe_nonneg)
      hint.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun s ↦ integral_nonneg fun x ↦ (u x).coe_nonneg)
      houter.aestronglyMeasurable]
  simp_rw [ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_coe_nnreal]
  congr 1
  rw [lintegral_norm_mgradient_mul_eq_lintegral_fiber_euclideanHausdorffMeasure hn hf
    hu.coe_nnreal_ennreal]
  exact lintegral_congr_ae (hfib.mono fun s hs ↦ lintegral_coe_eq_integral u hs)

private lemma bochner_coarea_real (hn : 1 ≤ Module.finrank ℝ E) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 1 f) {φ : M → ℝ}
    (hφ : AEStronglyMeasurable φ (TauCeti.riemannianVolume I M))
    (hint : Integrable (fun x ↦ ‖mgradient I f x‖ * φ x) (TauCeti.riemannianVolume I M)) :
    (∀ᵐ s : ℝ, IntegrableOn φ (f ⁻¹' {s}) μHE[Module.finrank ℝ E - 1]) ∧
      Integrable (fun s : ℝ ↦ ∫ x in f ⁻¹' {s}, φ x ∂μHE[Module.finrank ℝ E - 1]) volume ∧
      ∫ x, ‖mgradient I f x‖ * φ x ∂TauCeti.riemannianVolume I M =
        ∫ s : ℝ, ∫ x in f ⁻¹' {s}, φ x ∂μHE[Module.finrank ℝ E - 1] := by
  set d := Module.finrank ℝ E - 1
  let φ₀ : M → ℝ := hφ.aemeasurable.mk φ
  have hφ₀_meas : Measurable φ₀ := hφ.aemeasurable.measurable_mk
  have hφ_ae : φ =ᵐ[TauCeti.riemannianVolume I M] φ₀ := hφ.aemeasurable.ae_eq_mk
  have hint₀ : Integrable (fun x ↦ ‖mgradient I f x‖ * φ₀ x) (TauCeti.riemannianVolume I M) :=
    hint.congr (hφ_ae.mono fun x hx ↦ congrArg (‖mgradient I f x‖ * ·) hx)
  let φ_pos (x : M) : ℝ≥0 := Real.toNNReal (φ₀ x)
  let φ_neg (x : M) : ℝ≥0 := Real.toNNReal (-φ₀ x)
  have hpos_meas : Measurable φ_pos := measurable_real_toNNReal.comp hφ₀_meas
  have hneg_meas : Measurable φ_neg := measurable_real_toNNReal.comp hφ₀_meas.neg
  have hpart_int (u : M → ℝ≥0) (hu : Measurable u) (hle : ∀ x, (u x : ℝ) ≤ |φ₀ x|) :
      Integrable (fun x ↦ ‖mgradient I f x‖ * (u x : ℝ)) (TauCeti.riemannianVolume I M) :=
    hint₀.norm.mono'
      ((continuous_norm_mgradient hf).measurable.mul hu.coe_nnreal_real).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_nonneg (NNReal.coe_nonneg _)]
        gcongr; exact hle x)
  obtain ⟨hpos_fib, hpos_out, hpos_eq⟩ := bochner_coarea_nnreal hn hf hpos_meas
    (hpart_int φ_pos hpos_meas fun _ ↦ max_le (le_abs_self _) (abs_nonneg _))
  obtain ⟨hneg_fib, hneg_out, hneg_eq⟩ := bochner_coarea_nnreal hn hf hneg_meas
    (hpart_int φ_neg hneg_meas fun _ ↦ max_le (neg_le_abs _) (abs_nonneg _))
  have hdecomp (x : M) : φ₀ x = (φ_pos x : ℝ) - (φ_neg x : ℝ) := by
    change φ₀ x = max (φ₀ x) 0 - max (-φ₀ x) 0
    rcases le_total 0 (φ₀ x) with h0 | h0
    · rw [max_eq_left h0, max_eq_right (neg_nonpos.mpr h0), sub_zero]
    · rw [max_eq_right h0, max_eq_left (neg_nonneg.mpr h0), sub_neg_eq_add, zero_add]
  have hφ₀_fib : ∀ᵐ s : ℝ, IntegrableOn φ₀ (f ⁻¹' {s}) μHE[d] := by
    filter_upwards [hpos_fib, hneg_fib] with s hs_p hs_n
    exact (hs_p.sub hs_n).congr_fun (fun x _ ↦ (hdecomp x).symm)
      ((measurableSet_singleton s).preimage hf.continuous.measurable)
  have hφ₀_out : Integrable (fun s : ℝ ↦ ∫ x in f ⁻¹' {s}, φ₀ x ∂μHE[d]) volume :=
    (hpos_out.sub hneg_out).congr <| by
      filter_upwards [hpos_fib, hneg_fib] with s hs_p hs_n
      simp_rw [hdecomp]; exact (integral_sub hs_p hs_n).symm
  have hφ₀_eq : ∫ x, ‖mgradient I f x‖ * φ₀ x ∂TauCeti.riemannianVolume I M =
      ∫ s : ℝ, ∫ x in f ⁻¹' {s}, φ₀ x ∂μHE[d] := by
    have hpos_i := hpart_int φ_pos hpos_meas fun _ ↦ max_le (le_abs_self _) (abs_nonneg _)
    have hneg_i := hpart_int φ_neg hneg_meas fun _ ↦ max_le (neg_le_abs _) (abs_nonneg _)
    have hl : ∫ x, ‖mgradient I f x‖ * φ₀ x ∂TauCeti.riemannianVolume I M =
        (∫ x, ‖mgradient I f x‖ * (φ_pos x : ℝ) ∂TauCeti.riemannianVolume I M) -
          ∫ x, ‖mgradient I f x‖ * (φ_neg x : ℝ) ∂TauCeti.riemannianVolume I M := by
      simp_rw [hdecomp, mul_sub]; exact integral_sub hpos_i hneg_i
    have hr : ∫ s : ℝ, ∫ x in f ⁻¹' {s}, φ₀ x ∂μHE[d] =
        (∫ s : ℝ, ∫ x in f ⁻¹' {s}, (φ_pos x : ℝ) ∂μHE[d]) -
          ∫ s : ℝ, ∫ x in f ⁻¹' {s}, (φ_neg x : ℝ) ∂μHE[d] := by
      rw [← integral_sub hpos_out hneg_out]
      refine integral_congr_ae ?_
      filter_upwards [hpos_fib, hneg_fib] with s hs_p hs_n
      simp_rw [hdecomp]; exact integral_sub hs_p hs_n
    rw [hl, hr, hpos_eq, hneg_eq]
  have hdiff_null := ae_fiber_null_of_riemannianVolume_eq_zero hn hf (ae_iff.mp hφ_ae)
  have hfib_ae_eq : ∀ᵐ s : ℝ, φ =ᵐ[(μHE[d]).restrict (f ⁻¹' {s})] φ₀ := by
    filter_upwards [hdiff_null] with s hs_null
    rw [EventuallyEq, ae_restrict_iff'
      ((measurableSet_singleton s).preimage hf.continuous.measurable)]
    exact ae_iff.mpr <| measure_mono_null (fun x hx ↦ by
      push Not at hx; exact ⟨hx.2, hx.1⟩) hs_null
  have hφ_fib : ∀ᵐ s : ℝ, IntegrableOn φ (f ⁻¹' {s}) μHE[d] := by
    filter_upwards [hφ₀_fib, hfib_ae_eq] with s hs₀ h_ae
    exact hs₀.congr h_ae.symm
  have hfib_int_eq : (fun s : ℝ ↦ ∫ x in f ⁻¹' {s}, φ x ∂μHE[d]) =ᵐ[volume]
      fun s : ℝ ↦ ∫ x in f ⁻¹' {s}, φ₀ x ∂μHE[d] :=
    hfib_ae_eq.mono fun s hs ↦ integral_congr_ae hs
  refine ⟨hφ_fib, hφ₀_out.congr hfib_int_eq.symm, ?_⟩
  calc ∫ x, ‖mgradient I f x‖ * φ x ∂TauCeti.riemannianVolume I M
      = ∫ x, ‖mgradient I f x‖ * φ₀ x ∂TauCeti.riemannianVolume I M :=
        integral_congr_ae (hφ_ae.mono fun x hx ↦ congrArg (‖mgradient I f x‖ * ·) hx)
    _ = ∫ s : ℝ, ∫ x in f ⁻¹' {s}, φ₀ x ∂μHE[d] := hφ₀_eq
    _ = ∫ s : ℝ, ∫ x in f ⁻¹' {s}, φ x ∂μHE[d] := integral_congr_ae hfib_int_eq.symm

/-- **Fiberwise integrability in the Riemannian coarea formula.** When `‖mgradient I f x‖ * φ x`
is Bochner integrable against `TauCeti.riemannianVolume I M` for an almost everywhere strongly
measurable `φ : M → ℝ`, `φ` is integrable on `f ⁻¹' {s}` against `μHE[Module.finrank ℝ E - 1]` for
Lebesgue-almost every `s : ℝ`. -/
theorem ae_integrableOn_fiber_of_integrable_norm_mgradient_mul
    (hn : 1 ≤ Module.finrank ℝ E) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f)
    {φ : M → ℝ} (hφ : AEStronglyMeasurable φ (TauCeti.riemannianVolume I M))
    (hint : Integrable (fun x ↦ ‖mgradient I f x‖ * φ x) (TauCeti.riemannianVolume I M)) :
    ∀ᵐ s : ℝ, IntegrableOn φ (f ⁻¹' {s}) μHE[Module.finrank ℝ E - 1] :=
  (bochner_coarea_real hn hf hφ hint).1

/-- **Outer integrability of fiber integrals in the Riemannian coarea formula.** Under the same
hypotheses, the level-set integral `s ↦ ∫ x in f ⁻¹' {s}, φ x ∂μHE[Module.finrank ℝ E - 1]` is
Lebesgue integrable on `ℝ`. -/
theorem integrable_integral_fiber_of_integrable_norm_mgradient_mul
    (hn : 1 ≤ Module.finrank ℝ E) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f)
    {φ : M → ℝ} (hφ : AEStronglyMeasurable φ (TauCeti.riemannianVolume I M))
    (hint : Integrable (fun x ↦ ‖mgradient I f x‖ * φ x) (TauCeti.riemannianVolume I M)) :
    Integrable (fun s : ℝ ↦ ∫ x in f ⁻¹' {s}, φ x ∂μHE[Module.finrank ℝ E - 1]) volume :=
  (bochner_coarea_real hn hf hφ hint).2.1

/-- **Weighted Bochner Riemannian coarea formula.** For `1 ≤ Module.finrank ℝ E`, a `C¹` function
`f : M → ℝ`, and an almost everywhere strongly measurable `φ : M → ℝ` such that
`x ↦ ‖mgradient I f x‖ * φ x` is Bochner integrable with respect to `TauCeti.riemannianVolume I M`,
the Riemannian integral equals the iterated fiber integral over `ℝ` against
`μHE[Module.finrank ℝ E - 1]`. -/
theorem integral_norm_mgradient_mul_eq_integral_fiber_euclideanHausdorffMeasure
    (hn : 1 ≤ Module.finrank ℝ E) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f)
    {φ : M → ℝ} (hφ : AEStronglyMeasurable φ (TauCeti.riemannianVolume I M))
    (hint : Integrable (fun x ↦ ‖mgradient I f x‖ * φ x) (TauCeti.riemannianVolume I M)) :
    ∫ x, ‖mgradient I f x‖ * φ x ∂TauCeti.riemannianVolume I M =
      ∫ s : ℝ, ∫ x in f ⁻¹' {s}, φ x ∂μHE[Module.finrank ℝ E - 1] :=
  (bochner_coarea_real hn hf hφ hint).2.2

/-- Set-restricted Bochner Riemannian coarea formula over a Borel set `A ⊆ M`. -/
theorem setIntegral_norm_mgradient_mul_eq_integral_fiber_euclideanHausdorffMeasure
    (hn : 1 ≤ Module.finrank ℝ E) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f)
    {A : Set M} (hA : MeasurableSet A)
    {φ : M → ℝ} (hφ : AEStronglyMeasurable φ ((TauCeti.riemannianVolume I M).restrict A))
    (hint : IntegrableOn (fun x ↦ ‖mgradient I f x‖ * φ x) A (TauCeti.riemannianVolume I M)) :
    ∫ x in A, ‖mgradient I f x‖ * φ x ∂TauCeti.riemannianVolume I M =
      ∫ s : ℝ, ∫ x in A ∩ f ⁻¹' {s}, φ x ∂μHE[Module.finrank ℝ E - 1] := by
  have hmul_eq : (fun x ↦ ‖mgradient I f x‖ * A.indicator φ x) =
      A.indicator fun x ↦ ‖mgradient I f x‖ * φ x := by
    ext x; by_cases hx : x ∈ A <;> simp [hx]
  have hint_ind : Integrable (fun x ↦ ‖mgradient I f x‖ * A.indicator φ x)
      (TauCeti.riemannianVolume I M) := by
    rw [hmul_eq]; exact (integrable_indicator_iff hA).mpr hint
  have hφ_ind : AEStronglyMeasurable (A.indicator φ) (TauCeti.riemannianVolume I M) :=
    (aestronglyMeasurable_indicator_iff hA).mpr hφ
  rw [← integral_indicator hA, ← hmul_eq,
    integral_norm_mgradient_mul_eq_integral_fiber_euclideanHausdorffMeasure hn hf hφ_ind hint_ind]
  refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
  dsimp only
  rw [integral_indicator hA, Measure.restrict_restrict hA, inter_comm]

/-- Sublevel Bochner Riemannian coarea formula over `{x : M | f x < S}`. -/
theorem setIntegral_sublevel_norm_mgradient_mul_eq_setIntegral_Iio_fiber
    (hn : 1 ≤ Module.finrank ℝ E) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f) (S : ℝ)
    {φ : M → ℝ}
    (hφ : AEStronglyMeasurable φ ((TauCeti.riemannianVolume I M).restrict {x : M | f x < S}))
    (hint : IntegrableOn (fun x ↦ ‖mgradient I f x‖ * φ x) {x : M | f x < S}
      (TauCeti.riemannianVolume I M)) :
    ∫ x in {x : M | f x < S}, ‖mgradient I f x‖ * φ x ∂TauCeti.riemannianVolume I M =
      ∫ s in Iio S, ∫ x in f ⁻¹' {s}, φ x ∂μHE[Module.finrank ℝ E - 1] := by
  have hsub_meas : MeasurableSet {x : M | f x < S} :=
    measurableSet_Iio.preimage hf.continuous.measurable
  rw [setIntegral_norm_mgradient_mul_eq_integral_fiber_euclideanHausdorffMeasure
    hn hf hsub_meas hφ hint, ← integral_indicator measurableSet_Iio]
  refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
  dsimp only
  by_cases hs : s < S
  · have hfib : {x : M | f x < S} ∩ f ⁻¹' {s} = f ⁻¹' {s} :=
      inter_eq_right.mpr fun x hx ↦ by rw [mem_ofPred_eq, hx]; exact hs
    rw [indicator_of_mem hs, hfib]
  · have hfib : {x : M | f x < S} ∩ f ⁻¹' {s} = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun x ⟨hxs, hxe⟩ ↦ hs (hxe ▸ hxs)
    rw [indicator_of_notMem hs, hfib, setIntegral_empty]

/-! ### Critical-set and level-set nullity under nonvanishing Laplacian -/

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M] in
private lemma hessian_self_eq_fderiv_normalCoord (p : M) {U : Set (TangentSpace I p)}
    (hnorm : IsNormalDomain I M p U) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f)
    (w : TangentSpace I p) :
    hessian I f p w w =
      fderiv ℝ (fun v : TangentSpace I p ↦ fderiv ℝ (f ∘ riemannianExp I M p) v w) 0 w := by
  let X_w := normalCoordinateField I M p U w
  have hXw_diff : MDiffAt (T% X_w) p :=
    hnorm.mdifferentiableAt_normalCoordinateField w hnorm.self_mem_image
  have hhess := hessian_apply_eq_mvfderiv_sub p (hf p) X_w X_w hXw_diff
  dsimp only [X_w] at hhess
  rw [hnorm.normalCoordinateField_self w, hnorm.leviCivitaConnection_normalCoordinateField_self w,
    zero_apply, map_zero, sub_zero] at hhess
  let F := f ∘ riemannianExp I M p
  let g_w : TangentSpace I p → ℝ := fun v ↦ fderiv ℝ F v w
  have hF_cd : ContDiffOn ℝ 2 F U := contMDiffOn_iff_contDiffOn.mp <|
    hf.comp_contMDiffOn (((contMDiffOn_riemannianExp (I := I) (M := M) p).mono
      hnorm.subset_expDomain).of_le (by simp))
  have hgw_cd : ContDiffOn ℝ 1 g_w U :=
    (hF_cd.fderiv_of_isOpen hnorm.isOpen (by norm_num)).clm_apply contDiffOn_const
  have hgw_diff0 : DifferentiableAt ℝ g_w 0 :=
    (hgw_cd.contDiffAt (hnorm.isOpen.mem_nhds hnorm.zero_mem)).differentiableAt one_ne_zero
  have hhw_eq : EqOn (fun y : M ↦ mvfderiv I f y (X_w y)) (g_w ∘ riemannianLog I M p U)
      (riemannianExp I M p '' U) := by
    rintro _ ⟨v, hv, rfl⟩
    simp only [Function.comp_apply, hnorm.riemannianLog_riemannianExp hv, g_w, F, X_w,
      hnorm.normalCoordinateField_riemannianExp hv w]
    exact (fderiv_comp_riemannianExp_apply p hnorm (hf.of_le one_le_two) hv w).symm
  have hhw_nhds : (fun y : M ↦ mvfderiv I f y (X_w y)) =ᶠ[𝓝 p] g_w ∘ riemannianLog I M p U :=
    Filter.eventuallyEq_of_mem hnorm.image_mem_nhds hhw_eq
  have hlog_d : MDifferentiableAt I 𝓘(ℝ, TangentSpace I p) (riemannianLog I M p U) p :=
    hnorm.mdifferentiableAt_riemannianLog hnorm.self_mem_image
  have hlog_exp0 : mfderiv I 𝓘(ℝ, TangentSpace I p) (riemannianLog I M p U) p w = w := by
    have heq : (fun v ↦ riemannianLog I M p U (riemannianExp I M p v)) =ᶠ[𝓝 (0 : TangentSpace I p)]
        id :=
      Filter.eventually_of_mem (hnorm.isOpen.mem_nhds hnorm.zero_mem)
        fun u hu ↦ hnorm.riemannianLog_riemannianExp hu
    have hcomp_mf : HasMFDerivAt 𝓘(ℝ, TangentSpace I p) 𝓘(ℝ, TangentSpace I p)
        (riemannianLog I M p U ∘ riemannianExp I M p) 0
        (ContinuousLinearMap.id ℝ (TangentSpace I p)) :=
      (hasMFDerivAt_id (0 : TangentSpace I p)).congr_of_eventuallyEq_abuse heq
    have hexp_d0 : MDifferentiableAt 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) 0 :=
      (contMDiffAt_riemannianExp (zero_mem_expDomain p)).mdifferentiableAt (by simp)
    have hlog_d0 : MDifferentiableAt I 𝓘(ℝ, TangentSpace I p) (riemannianLog I M p U) p :=
      hnorm.mdifferentiableAt_riemannianLog hnorm.self_mem_image
    have hlog_d0' : MDifferentiableAt I 𝓘(ℝ, TangentSpace I p) (riemannianLog I M p U)
        (riemannianExp I M p 0) := by
      rw [riemannianExp_zero (I := I)]; exact hlog_d0
    have h_uniq := hasMFDerivAt_unique
      (hlog_d0'.hasMFDerivAt.comp 0 hexp_d0.hasMFDerivAt) hcomp_mf
    have hid : (mfderiv I 𝓘(ℝ, TangentSpace I p) (riemannianLog I M p U) (riemannianExp I M p 0))
        ((mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) 0) w) = w := by
      have h0 := DFunLike.congr_fun h_uniq w
      exact h0
    have h_eval : (mfderiv I 𝓘(ℝ, TangentSpace I p) (riemannianLog I M p U) (riemannianExp I M p 0))
        ((mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) 0) w) =
        mfderiv I 𝓘(ℝ, TangentSpace I p) (riemannianLog I M p U) p w := by
      have h1 := mfderiv_riemannianExp_apply_zero (I := I) p w
      have htr : ∀ (q : M) (hq : riemannianExp I M p 0 = q),
          (mfderiv I 𝓘(ℝ, TangentSpace I p) (riemannianLog I M p U) (riemannianExp I M p 0))
            ((mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) 0) w) =
          (mfderiv I 𝓘(ℝ, TangentSpace I p) (riemannianLog I M p U) q) w := by
        intro q hq
        have h_eq : (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) 0) w =
            hq.symm ▸ w := by
          cases hq; exact h1
        rw [h_eq]; cases hq; rfl
      exact htr p (riemannianExp_zero (I := I) p)
    exact h_eval.symm.trans hid
  have hcomp_deriv : fderiv ℝ g_w 0 w =
      mfderiv I 𝓘(ℝ) (g_w ∘ riemannianLog I M p U) p w := by
    have hmf_gw : HasMFDerivAt 𝓘(ℝ, TangentSpace I p) 𝓘(ℝ) g_w 0 (fderiv ℝ g_w 0) :=
      hasMFDerivAt_iff_hasFDerivAt.mpr hgw_diff0.hasFDerivAt
    have hmf_gw' : HasMFDerivAt 𝓘(ℝ, TangentSpace I p) 𝓘(ℝ) g_w (riemannianLog I M p U p)
        (fderiv ℝ g_w 0) := by
      rw [hnorm.riemannianLog_self]; exact hmf_gw
    have hmf_comp := hmf_gw'.comp p hlog_d.hasMFDerivAt
    rw [hmf_comp.mfderiv, ContinuousLinearMap.comp_apply, hlog_exp0]
    rfl
  rw [hhess, mvfderiv_apply_eq_mfderiv_apply, hhw_nhds.mfderiv_eq]
  change (mfderiv I 𝓘(ℝ) (g_w ∘ riemannianLog I M p U) p) w = fderiv ℝ g_w 0 w
  exact hcomp_deriv.symm

omit [IsRiemannianManifold I M] in
/-- **Critical-set nullity under nonvanishing Laplacian.** If `f : M → ℝ` is `C²` and
`laplaceBeltrami I f x ≠ 0` at every point `x : M`, then the critical locus
`{x : M | mgradient I f x = 0}` has Riemannian volume zero. -/
theorem riemannianVolume_setOf_mgradient_eq_zero_of_laplaceBeltrami_ne_zero
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f) (hlap : ∀ x : M, laplaceBeltrami I f x ≠ 0) :
    TauCeti.riemannianVolume I M {x : M | mgradient I f x = 0} = 0 := by
  rcases isEmpty_or_nonempty M with hM | hM
  · simp [eq_empty_of_isEmpty]
  have hlocal (p : M) : ∃ U : Set M, p ∈ U ∧ IsOpen U ∧
      TauCeti.riemannianVolume I M (U ∩ {x : M | mgradient I f x = 0}) = 0 := by
    by_cases hp : mgradient I f p = 0
    · obtain ⟨r, hr, hnorm⟩ := exists_isNormalDomain_ball (I := I) (M := M) p
      let b := stdOrthonormalBasis ℝ (TangentSpace I p)
      let g_i (i : Fin (Module.finrank ℝ (TangentSpace I p))) (v : TangentSpace I p) : ℝ :=
        fderiv ℝ (f ∘ riemannianExp I M p) v (b i)
      have hsum_ne : ∑ i, fderiv ℝ (g_i i) 0 (b i) ≠ 0 := by
        have hcongr : ∑ i, hessian I f p (b i) (b i) = ∑ i, fderiv ℝ (g_i i) 0 (b i) :=
          Finset.sum_congr rfl fun i _ ↦ hessian_self_eq_fderiv_normalCoord p hnorm hf (b i)
        rw [← hcongr, ← laplaceBeltrami_eq_sum_hessian I f p b]
        exact hlap p
      obtain ⟨i, -, hi_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
      have hfd0_ne : fderiv ℝ (g_i i) 0 ≠ 0 := fun h0 ↦ hi_ne (by rw [h0]; simp)
      have hF_cd : ContDiffOn ℝ 2 (f ∘ riemannianExp I M p) (Metric.ball 0 r) :=
        contMDiffOn_iff_contDiffOn.mp <| hf.comp_contMDiffOn
          (((contMDiffOn_riemannianExp (I := I) (M := M) p).mono hnorm.subset_expDomain).of_le
            (by simp))
      have hgi_cd : ContDiffOn ℝ 1 (g_i i) (Metric.ball 0 r) :=
        (hF_cd.fderiv_of_isOpen Metric.isOpen_ball (by norm_num)).clm_apply contDiffOn_const
      have hfd_cont : ContinuousAt (fderiv ℝ (g_i i)) 0 :=
        (hgi_cd.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl).continuousAt
          (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
      obtain ⟨r₁, hr₁_pos, hr₁_nz⟩ := Metric.mem_nhds_iff.mp <|
        hfd_cont.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds hfd0_ne)
      let ρ := min r r₁
      have hρ : 0 < ρ := lt_min hr hr₁_pos
      have hnorm_ρ : IsNormalDomain I M p (Metric.ball 0 ρ) :=
        hnorm.ball (Metric.ball_subset_ball (min_le_left _ _)) hρ
      let U := riemannianExp I M p '' Metric.ball 0 ρ
      refine ⟨U, hnorm_ρ.self_mem_image, hnorm_ρ.isOpen_image, ?_⟩
      let _ : MeasurableSpace (TangentSpace I p) := borel (TangentSpace I p)
      have _ : BorelSpace (TangentSpace I p) := ⟨rfl⟩
      have hcrit_vol0 : (volume : Measure (TangentSpace I p))
          {v ∈ Metric.ball 0 ρ | mgradient I f (riemannianExp I M p v) = 0} = 0 := by
        have hsub : {v ∈ Metric.ball 0 ρ | mgradient I f (riemannianExp I M p v) = 0} ⊆
            (g_i i) ⁻¹' {0} ∩ {v | fderiv ℝ (g_i i) v ≠ 0} := by
          rintro v ⟨hv, hgrad0⟩
          refine ⟨?_, hr₁_nz (Metric.ball_subset_ball (min_le_right _ _) hv)⟩
          change fderiv ℝ (f ∘ riemannianExp I M p) v (b i) = 0
          rw [fderiv_comp_riemannianExp_apply p hnorm_ρ (hf.of_le one_le_two) hv (b i),
            mgradient_eq_zero_iff.mp hgrad0, zero_apply]
        refine measure_mono_null hsub ?_
        rw [MeasureTheory.volume_preimage_inter_setOf_fderiv_ne_zero (measurableSet_singleton 0),
          Measure.restrict_zero_set (measure_singleton 0), lintegral_zero_measure]
      let Φ_diffeo := toPartialDiffeomorphOne hnorm_ρ
      have hC_meas : MeasurableSet (U ∩ {x : M | mgradient I f x = 0}) :=
        hnorm_ρ.isOpen_image.measurableSet.inter
          (measurableSet_mgradient_eq_zero (hf.of_le one_le_two))
      have hmap := Φ_diffeo.map_withDensity_riemannianJacobian one_ne_zero b.toBasis
      have hU_eq : TauCeti.riemannianVolume I M (U ∩ {x : M | mgradient I f x = 0}) =
          ((TauCeti.riemannianVolume I M).restrict Φ_diffeo.target)
            (U ∩ {x : M | mgradient I f x = 0}) := by
        rw [toPartialDiffeomorphOne_target hnorm_ρ, Measure.restrict_apply hC_meas,
          inter_assoc, inter_comm _ U, ← inter_assoc, inter_self]
      rw [hU_eq, ← hmap]
      have hΦ_aem : AEMeasurable Φ_diffeo
          ((b.toBasis.addHaar.restrict Φ_diffeo.source).withDensity
            fun v ↦ ENNReal.ofReal (TauCeti.riemannianJacobian (I := I) b.toBasis Φ_diffeo v)) :=
        (Φ_diffeo.contMDiffOn_toFun.continuousOn.aemeasurable
          Φ_diffeo.open_source.measurableSet).mono_ac (withDensity_absolutelyContinuous _ _)
      rw [Measure.map_apply_of_aemeasurable hΦ_aem hC_meas]
      refine withDensity_absolutelyContinuous _ _ ?_
      rw [b.addHaar_eq_volume, toPartialDiffeomorphOne_source hnorm_ρ,
        Measure.restrict_apply' Metric.isOpen_ball.measurableSet,
        show ⇑Φ_diffeo = riemannianExp I M p from coe_toPartialDiffeomorphOne hnorm_ρ]
      have hpre_sub : (riemannianExp I M p) ⁻¹' (U ∩ {x : M | mgradient I f x = 0}) ∩
          Metric.ball 0 ρ ⊆
          {v ∈ Metric.ball 0 ρ | mgradient I f (riemannianExp I M p v) = 0} :=
        fun _ hv ↦ ⟨hv.2, hv.1.2⟩
      exact measure_mono_null hpre_sub hcrit_vol0
    · let U := {x : M | ‖mgradient I f x‖ ≠ 0}
      have hU_open : IsOpen U :=
        isOpen_compl_singleton.preimage (continuous_norm_mgradient (hf.of_le one_le_two))
      refine ⟨U, norm_ne_zero_iff.mpr hp, hU_open, ?_⟩
      have hemp : U ∩ {x : M | mgradient I f x = 0} = ∅ := by ext x; simp [U]
      rw [hemp, measure_empty]
  choose U hpU hU_open hU_null using hlocal
  obtain ⟨p, hp_cov⟩ := exists_nat_open_cover hU_open hpU
  have hsub : {x : M | mgradient I f x = 0} ⊆
      ⋃ k : ℕ, U (p k) ∩ {x : M | mgradient I f x = 0} := fun x hx ↦ by
    obtain ⟨k, hxk⟩ := mem_iUnion.mp (hp_cov ▸ mem_univ x)
    exact mem_iUnion.mpr ⟨k, hxk, hx⟩
  exact measure_mono_null hsub (measure_iUnion_null fun k ↦ hU_null (p k))

/-- **Regular level-set nullity.** On a smooth boundaryless Riemannian manifold of dimension
`n ≥ 1`, for every `C¹` function `f : M → ℝ` and every `s : ℝ`, the regular portion
`f ⁻¹' {s} ∩ {x : M | mgradient I f x ≠ 0}` has Riemannian volume zero. -/
theorem riemannianVolume_preimage_singleton_inter_mgradient_ne_zero
    (hn : 1 ≤ Module.finrank ℝ E) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f) (s : ℝ) :
    TauCeti.riemannianVolume I M (f ⁻¹' {s} ∩ {x : M | mgradient I f x ≠ 0}) = 0 := by
  have hfs_meas : MeasurableSet (f ⁻¹' {s}) :=
    (measurableSet_singleton s).preimage hf.continuous.measurable
  have hcoarea := setLIntegral_norm_mgradient_mul_eq_lintegral_fiber_euclideanHausdorffMeasure
    hn hf hfs_meas (g := 1) measurable_one
  simp only [Pi.one_apply, mul_one, lintegral_one, Measure.restrict_apply_univ] at hcoarea
  have hrhs0 : (∫⁻ t : ℝ, μHE[Module.finrank ℝ E - 1] (f ⁻¹' {s} ∩ f ⁻¹' {t})) = 0 := by
    have hae0 : (fun t : ℝ ↦ μHE[Module.finrank ℝ E - 1] (f ⁻¹' {s} ∩ f ⁻¹' {t})) =ᵐ[volume] 0 := by
      rw [EventuallyEq, ae_iff]
      refine measure_mono_null (t := {s}) (fun t ht ↦ ?_) (measure_singleton s)
      by_contra hts
      have hemp : f ⁻¹' {s} ∩ f ⁻¹' {t} = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun x ⟨hxs, hxt⟩ ↦ hts (hxt.symm.trans hxs)
      exact ht (by simp [hemp])
    rw [lintegral_congr_ae hae0]; simp
  rw [hrhs0] at hcoarea
  have hae_zero := (lintegral_eq_zero_iff
    (ENNReal.continuous_ofReal.comp (continuous_norm_mgradient hf)).measurable).mp hcoarea
  rw [EventuallyEq, ae_restrict_iff' hfs_meas] at hae_zero
  refine measure_mono_null (t := {x : M | ¬(x ∈ f ⁻¹' {s} →
      (ENNReal.ofReal ∘ fun y ↦ ‖mgradient I f y‖) x = 0)}) (fun x ⟨hxs, hxg⟩ h ↦ ?_)
    (ae_iff.mp hae_zero)
  exact (ENNReal.ofReal_pos.mpr (norm_pos_iff.mpr hxg)).ne' (h hxs)

/-- **Level-set nullity under nonvanishing Laplacian.** On a smooth boundaryless Riemannian
manifold of dimension `n ≥ 1`, if `f : M → ℝ` is `C²` and `laplaceBeltrami I f x ≠ 0` at every
point `x : M`, then every level set `f ⁻¹' {s}` (`s : ℝ`) has Riemannian volume zero. -/
theorem riemannianVolume_preimage_singleton_of_laplaceBeltrami_ne_zero
    (hn : 1 ≤ Module.finrank ℝ E) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f)
    (hlap : ∀ x : M, laplaceBeltrami I f x ≠ 0) (s : ℝ) :
    TauCeti.riemannianVolume I M (f ⁻¹' {s}) = 0 := by
  have hsub : f ⁻¹' {s} ⊆ {x : M | mgradient I f x = 0} ∪
      (f ⁻¹' {s} ∩ {x : M | mgradient I f x ≠ 0}) := fun x hx ↦ by
    by_cases hg : mgradient I f x = 0
    · exact Or.inl hg
    · exact Or.inr ⟨hx, hg⟩
  exact measure_mono_null hsub <| measure_union_null
    (riemannianVolume_setOf_mgradient_eq_zero_of_laplaceBeltrami_ne_zero hf hlap)
    (riemannianVolume_preimage_singleton_inter_mgradient_ne_zero hn (hf.of_le one_le_two) s)

end Coarea

end TauCeti.Manifold
