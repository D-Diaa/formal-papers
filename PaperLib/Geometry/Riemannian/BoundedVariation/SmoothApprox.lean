/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.BoundedVariation.TotalVariation

import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Convolution.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.ChartCutoff
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Divergence
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity
import TauCeti.Topology.VectorBundle.Section

/-!
# Strict Smooth Approximation and Absolute-Value Contraction in `BV(M)`

Let `(M, g)` be a compact smooth (`C^∞`) finite-dimensional Hausdorff second-countable Riemannian
manifold without boundary, equipped with its Borel `σ`-algebra and `TauCeti.riemannianVolume I M`.
Building on `PaperLib.Geometry.Riemannian.BoundedVariation.TotalVariation`, this module proves:
1. the unrestricted smooth-section supremum formula on compact manifolds
   (`RiemannianBV.totalVariation_eq_iSup_of_compactSpace`);
2. strict smooth (`C^∞`) approximation in `BV(M)` (`RiemannianBV.exists_contMDiff_approx_memBV`,
   `RiemannianBV.exists_contMDiff_seq_tendsto_memBV`) and absolute-value contraction
   (`RiemannianBV.totalVariation_abs_le`, `RiemannianBV.MemBV.abs`);
3. a concrete non-degenerate realization on the round unit `2`-sphere `S²`
   (`RiemannianBV.exists_contMDiff_approx_sphereTwo_witness`).
-/

public section
noncomputable section
open Bundle ContinuousLinearMap Filter Function MeasureTheory Metric Module Riemannian.Tensor Set
  TauCeti TauCeti.Manifold Topology
open scoped ContDiff Convolution ENNReal InnerProductSpace Manifold NNReal Pointwise Topology

namespace RiemannianBV

section CompactSup
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [CompactSpace M] [SecondCountableTopology M]
  [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

local instance instRiemBVSmoothContinuousBundle₀ :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)

/-- On a compact Riemannian manifold, `RiemannianBV.totalVariation` is the supremum of `∫ f div X`
over all `C^∞` unit-bounded tangent vector fields (dropping `HasCompactSupport`). -/
theorem totalVariation_eq_iSup_of_compactSpace (f : M → ℝ) :
    totalVariation I M f =
      ⨆ (X : (x : M) → TangentSpace I x)
        (_ : ContMDiff I I.tangent ∞ (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
        (_ : ∀ x, ‖X x‖ ≤ 1),
        ENNReal.ofReal (∫ x, f x * divergence I X x ∂riemannianVolume I M) := by
  rw [totalVariation_def]
  exact iSup_congr fun X ↦ iSup_congr fun _ ↦ iSup_pos (HasCompactSupport.of_compactSpace X)
end CompactSup

section NormalChart
private abbrev EucModel (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  EuclideanSpace ℝ (Fin (finrank ℝ E))
local notation "eUnit" => EuclideanSpace.single
local notation "trivAt" => trivializationAt

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section ChartIso
variable [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

variable (I) in
private def chartIso (p : M) : E ≃L[ℝ] EucModel E :=
  let e := (trivAt E (TangentSpace I) p).continuousLinearEquivAt ℝ p
    (FiberBundle.mem_baseSet_trivializationAt' p)
  have : FiniteDimensional ℝ (TangentSpace I p) := e.symm.toLinearEquiv.finiteDimensional
  e.symm.trans (((stdOrthonormalBasis ℝ (TangentSpace I p)).reindex
    (finCongr e.toLinearEquiv.finrank_eq)).repr.toContinuousLinearEquiv)

private lemma inner_chartIso_eq (p : M) (v w : E) :
    ⟪chartIso I p v, chartIso I p w⟫_ℝ = ⟪(trivAt E (TangentSpace I) p).symmL ℝ p v,
      (trivAt E (TangentSpace I) p).symmL ℝ p w⟫_ℝ := by
  have hs := Bundle.Trivialization.symm_continuousLinearEquivAt_eq
    (e := trivAt E (TangentSpace I) p) (R := ℝ) (FiberBundle.mem_baseSet_trivializationAt' p)
  dsimp only [chartIso, ContinuousLinearEquiv.trans_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  rw [LinearIsometryEquiv.inner_map_map, congrFun hs v, congrFun hs w]

attribute [irreducible] chartIso

variable (I) in private def eucChart (p x : M) : EucModel E := chartIso I p (extChartAt I p x)

variable (I) in
private def eucChartInv (p : M) (y : EucModel E) : M :=
  (extChartAt I p).symm ((chartIso I p).symm y)

variable (I) in
private def eucTarget (p : M) : Set (EucModel E) := (chartIso I p).symm ⁻¹' (extChartAt I p).target

variable (I) in private def eucCenter (p : M) : EucModel E := eucChart I p p

variable (I) in
private def eucDensity (p : M) (y : EucModel E) : ℝ :=
  (chartVolumeDensity (I := I) p p)⁻¹ * chartVolumeDensity (I := I) p (eucChartInv I p y)

private lemma eucChart_eucChartInv (p : M) {y : EucModel E} (hy : y ∈ eucTarget I p) :
    eucChart I p (eucChartInv I p y) = y := by
  simp only [eucChart, eucChartInv, (extChartAt I p).right_inv hy,
    ContinuousLinearEquiv.apply_symm_apply]

private lemma eucChartInv_eucChart (p : M) {x : M} (hx : x ∈ (extChartAt I p).source) :
    eucChartInv I p (eucChart I p x) = x := by
  simp only [eucChart, eucChartInv, ContinuousLinearEquiv.symm_apply_apply,
    (extChartAt I p).left_inv hx]

private lemma eucChartInv_mem_baseSet (p : M) {y : EucModel E} (hy : y ∈ eucTarget I p) :
    eucChartInv I p y ∈ (trivAt E (TangentSpace I) p).baseSet := by
  simpa only [eucChartInv, TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I := I)]
    using (extChartAt I p).map_target hy

private lemma contDiffOn_eucDensity
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] (p : M) :
    ContDiffOn ℝ ∞ (eucDensity I p) (eucTarget I p) := by
  have : IsManifold I ((∞ : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  exact contDiffOn_const.mul ((contMDiffOn_iff_contDiffOn.mp <|
    (contMDiffOn_chartVolumeDensity (I := I) (n := ∞) p).comp (contMDiffOn_extChartAt_symm p)
      fun _ hz ↦ by
        simpa only [mem_preimage, TangentBundle.trivializationAt_baseSet,
          ← extChartAt_source (I := I)] using (extChartAt I p).map_target hz).comp
    (chartIso I p).symm.contDiff.contDiffOn fun _ hy ↦ hy)

private lemma exists_quasiIsometric_ball [I.Boundaryless]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (p : M) {η : ℝ} (hη : 0 < η) :
    ∃ r > 0, closedBall (eucCenter I p) (2 * r) ⊆ eucTarget I p ∧
      (∀ y ∈ ball (eucCenter I p) (2 * r), 1 - η ≤ eucDensity I p y ∧ eucDensity I p y ≤ 1 + η) ∧
      ∀ y ∈ ball (eucCenter I p) (2 * r), ∀ v : EucModel E,
        (1 - η) * ‖v‖ ≤ ‖(trivAt E (TangentSpace I) p).symmL ℝ (eucChartInv I p y)
            ((chartIso I p).symm v)‖ ∧
        ‖(trivAt E (TangentSpace I) p).symmL ℝ (eucChartInv I p y)
            ((chartIso I p).symm v)‖ ≤ (1 + η) * ‖v‖ := by
  have _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  set y₀ := eucCenter I p; let e := trivAt E (TangentSpace I) p
  have hy₀_tgt : y₀ ∈ eucTarget I p := by simp [y₀, eucCenter, eucChart, eucTarget]
  have hy₀_inv : eucChartInv I p y₀ = p := by simp [y₀, eucChartInv, eucCenter, eucChart]
  have hopen_tgt : IsOpen (eucTarget I p) :=
    (isOpen_extChartAt_target p).preimage (chartIso I p).symm.continuous
  let Φ (q : EucModel E × EucModel E) : ℝ :=
    ‖e.symmL ℝ (eucChartInv I p q.1) ((chartIso I p).symm q.2)‖
  have hfst : ContinuousOn (fun q : EucModel E × EucModel E ↦ eucChartInv I p q.1)
      (eucTarget I p ×ˢ univ) :=
    ((continuousOn_extChartAt_symm p).comp (chartIso I p).symm.continuous.continuousOn
      fun _ h ↦ h).comp continuousOn_fst fun _ h ↦ h.1
  have hsnd : ContinuousOn (fun q : EucModel E × EucModel E ↦ (chartIso I p).symm q.2)
      (eucTarget I p ×ˢ univ) :=
    (chartIso I p).symm.continuous.continuousOn.comp continuousOn_snd (mapsTo_univ _ _)
  have hΦ_cont : ContinuousOn Φ (eucTarget I p ×ˢ univ) :=
    ((continuous_norm_bundle E (fun x : M ↦ TangentSpace I x)).comp_continuousOn
      (e.continuousOn_symm.comp (hfst.prodMk hsnd)
        fun _ hq ↦ ⟨eucChartInv_mem_baseSet p hq.1, mem_univ _⟩)).congr
      fun q hq ↦ by dsimp only [Φ]; rw [e.symmL_apply (eucChartInv_mem_baseSet p hq.1)]; rfl
  have hsphere : ∀ᶠ y in 𝓝 y₀, ∀ v ∈ sphere (0 : EucModel E) 1, Φ (y, v) ∈ Ioo (1 - η) (1 + η) :=
    (isCompact_sphere (0 : EucModel E) 1).eventually_forall_of_forall_eventually fun v hv ↦ by
      have hval : Φ (y₀, v) = 1 := by
        rw [show Φ (y₀, v) = ‖e.symmL ℝ p ((chartIso I p).symm v)‖ by dsimp [Φ]; rw [hy₀_inv],
          ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← real_inner_self_eq_norm_sq,
          ← inner_chartIso_eq p, ContinuousLinearEquiv.apply_symm_apply,
          real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp hv, one_pow]
      exact (hΦ_cont.continuousAt ((hopen_tgt.prod isOpen_univ).mem_nhds
        (mk_mem_prod hy₀_tgt (mem_univ v)))).eventually (Ioo_mem_nhds (by linarith) (by linarith))
  have hdens : ∀ᶠ y in 𝓝 y₀, eucDensity I p y ∈ Ioo (1 - η) (1 + η) :=
    have h1 : eucDensity I p y₀ = 1 := by
      rw [eucDensity, hy₀_inv, inv_mul_cancel₀
        (chartVolumeDensity_pos p (FiberBundle.mem_baseSet_trivializationAt' p)).ne']
    ((contDiffOn_eucDensity p).continuousOn.continuousAt
      (hopen_tgt.mem_nhds hy₀_tgt)).eventually (h1 ▸ Ioo_mem_nhds (by linarith) (by linarith))
  obtain ⟨R, _, hball⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (hopen_tgt.mem_nhds hy₀_tgt) (Filter.inter_mem hdens hsphere))
  refine ⟨R / 4, by positivity,
    (closedBall_subset_ball (by linarith : 2 * (R / 4) < R)).trans fun y hy ↦ (hball hy).1,
    fun y hy ↦ ⟨(hball (ball_subset_ball (by linarith) hy)).2.1.1.le,
      (hball (ball_subset_ball (by linarith) hy)).2.1.2.le⟩, fun y hy v ↦ ?_⟩
  rcases eq_or_ne v 0 with rfl | hv0
  · simp
  · have h := (hball (ball_subset_ball (by linarith) hy)).2.2 (‖v‖⁻¹ • v) (by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)])
    exact ⟨(le_inv_mul_iff₀ (norm_pos_iff.mpr hv0)).mp (by simpa [Φ, map_smul, norm_smul,
        Real.norm_eq_abs, abs_inv, abs_norm] using h.1.le) |>.trans_eq' (mul_comm _ _),
      (inv_mul_le_iff₀ (norm_pos_iff.mpr hv0)).mp (by simpa [Φ, map_smul, norm_smul,
        Real.norm_eq_abs, abs_inv, abs_norm] using h.2.le) |>.trans_eq (mul_comm _ _)⟩
end ChartIso

section ChartIntegralsAndFields
attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

variable [SecondCountableTopology M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

local instance instRiemBVSmoothContinuousBundle :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)

omit [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma lintegral_chartIso_addHaar (p : M) (Φ : E → ℝ≥0∞) :
    ∫⁻ y, Φ ((chartIso I p).symm y) ∂volume =
      ENNReal.ofReal (chartVolumeDensity (I := I) p p) * ∫⁻ z, Φ z ∂(finBasis ℝ E).addHaar := by
  have hρ := chartVolumeDensity_pos (I := I) p (FiberBundle.mem_baseSet_trivializationAt' p)
  have hmap := (chartIso I p).toHomeomorph.measurableEmbedding.lintegral_map
    (μ := (finBasis ℝ E).addHaar) (fun y ↦ Φ ((chartIso I p).symm y))
  simp_rw [ContinuousLinearEquiv.coe_toHomeomorph, ContinuousLinearEquiv.symm_apply_apply] at hmap
  rw [map_addHaar_eq_chartVolumeDensity_inv_smul_volume p (chartIso I p) (inner_chartIso_eq p),
    lintegral_smul_measure] at hmap
  have hmul := congrArg (ENNReal.ofReal (chartVolumeDensity (I := I) p p) * ·) hmap
  change ENNReal.ofReal (chartVolumeDensity (I := I) p p) * (ENNReal.ofReal
      (chartVolumeDensity (I := I) p p)⁻¹ * ∫⁻ a, Φ ((chartIso I p).symm a) ∂volume) = _ at hmul
  rwa [← mul_assoc, ← ENNReal.ofReal_mul hρ.le, mul_inv_cancel₀ hρ.ne',
    ENNReal.ofReal_one, one_mul] at hmul

private lemma lintegral_eq_setLIntegral_euc (p : M) {B : Set (EucModel E)} (hB : IsOpen B)
    (hBt : B ⊆ eucTarget I p) {φ : M → ℝ≥0∞}
    (hφ : Function.support φ ⊆ (extChartAt I p).source ∩ eucChart I p ⁻¹' B) :
    ∫⁻ x, φ x ∂riemannianVolume I M =
      ∫⁻ y in B, ENNReal.ofReal (eucDensity I p y) * φ (eucChartInv I p y) ∂volume := by
  have hBE_sub : chartIso I p ⁻¹' B ⊆ (extChartAt I p).target := fun _ hz ↦ by
    simpa only [mem_preimage, eucTarget, ContinuousLinearEquiv.symm_apply_apply] using hBt hz
  rw [lintegral_riemannianVolume_eq_of_support_subset p (hB.preimage (chartIso I p).continuous)
    hBE_sub hφ, ← lintegral_indicator (hB.preimage (chartIso I p).continuous).measurableSet]
  have hρ := chartVolumeDensity_pos (I := I) p (FiberBundle.mem_baseSet_trivializationAt' p)
  let F : EucModel E → ℝ≥0∞ := B.indicator fun y ↦
    ENNReal.ofReal (chartVolumeDensity (I := I) p (eucChartInv I p y)) * φ (eucChartInv I p y)
  have hmap := congrArg (ENNReal.ofReal (chartVolumeDensity (I := I) p p)⁻¹ * ·)
    (lintegral_chartIso_addHaar (I := I) p (fun z ↦ F (chartIso I p z))).symm
  simp_rw [ContinuousLinearEquiv.apply_symm_apply] at hmap
  rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hρ.le), inv_mul_cancel₀ hρ.ne',
    ENNReal.ofReal_one, one_mul, lintegral_indicator hB.measurableSet,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hmap
  exact (lintegral_congr fun z ↦ by
    by_cases hz : chartIso I p z ∈ B <;>
      simp [F, hz, eucChartInv, ContinuousLinearEquiv.symm_apply_apply]).trans
    (hmap.trans (setLIntegral_congr_fun hB.measurableSet fun y _ ↦ by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hρ.le), eucDensity]))

private lemma integral_eq_setIntegral_euc {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (p : M) {B : Set (EucModel E)} (hB : IsOpen B) (hBt : B ⊆ eucTarget I p) {g : M → G}
    (hg : Function.support g ⊆ (extChartAt I p).source ∩ eucChart I p ⁻¹' B) :
    ∫ x, g x ∂riemannianVolume I M =
      ∫ y in B, eucDensity I p y • g (eucChartInv I p y) ∂volume := by
  let B_E : Set E := chartIso I p ⁻¹' B
  have hBE_sub : B_E ⊆ (extChartAt I p).target := fun _ hz ↦ by
    simpa only [B_E, mem_preimage, eucTarget, ContinuousLinearEquiv.symm_apply_apply] using hBt hz
  have hsub_src : (extChartAt I p).source ∩ eucChart I p ⁻¹' B ⊆ (chartAt H p).source := by
    rw [← extChartAt_source (I := I)]; exact inter_subset_left
  have himg : extChartAt I p '' ((extChartAt I p).source ∩ eucChart I p ⁻¹' B) = B_E := by
    change extChartAt I p '' ((extChartAt I p).source ∩ extChartAt I p ⁻¹' B_E) = B_E
    rw [PartialEquiv.image_source_inter_eq', PartialEquiv.target_inter_inv_preimage_preimage,
      inter_eq_right.mpr hBE_sub]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
      Function.notMem_support.mp fun h ↦ hx (hg h),
    setIntegral_riemannianVolume_of_subset hsub_src
      (isOpen_extChartAt_preimage' p (hB.preimage (chartIso I p).continuous)).measurableSet,
    himg, ← integral_indicator (hB.preimage (chartIso I p).continuous).measurableSet]
  let F : EucModel E → G := B.indicator fun y ↦
    chartVolumeDensity (I := I) p (eucChartInv I p y) • g (eucChartInv I p y)
  have hρ := chartVolumeDensity_pos (I := I) p (FiberBundle.mem_baseSet_trivializationAt' p)
  have hmap := ((chartIso I p).toHomeomorph.measurableEmbedding.integral_map
    (μ := (finBasis ℝ E).addHaar) F).symm
  rw [ContinuousLinearEquiv.coe_toHomeomorph,
    map_addHaar_eq_chartVolumeDensity_inv_smul_volume p (chartIso I p) (inner_chartIso_eq p),
    integral_smul_nnreal_measure, integral_indicator hB.measurableSet, NNReal.smul_def,
    Real.coe_toNNReal _ (inv_nonneg.mpr hρ.le), ← integral_smul] at hmap
  exact (integral_congr_ae (.of_forall fun z ↦ by
    by_cases hz : chartIso I p z ∈ B <;>
      simp [F, hz, eucChartInv, ContinuousLinearEquiv.symm_apply_apply])).trans (hmap.trans
    (setIntegral_congr_fun hB.measurableSet fun y _ ↦ by rw [smul_smul, eucDensity]))

private lemma integrableOn_comp_eucChartInv {G : Type*} [NormedAddCommGroup G]
    (p : M) {B : Set (EucModel E)} (hB : IsOpen B) (hBt : B ⊆ eucTarget I p)
    {m : ℝ} (hm : 0 < m) (hρ : ∀ y ∈ B, m ≤ eucDensity I p y)
    {g : M → G} (hg : Integrable g (riemannianVolume I M)) :
    IntegrableOn (fun y ↦ g (eucChartInv I p y)) B volume := by
  classical
  let ψOn : EucModel E → M := B.piecewise (eucChartInv I p) (fun _ ↦ p)
  have hψ_meas : Measurable ψOn := ContinuousOn.measurable_piecewise
    (((continuousOn_extChartAt_symm p).comp (chartIso I p).symm.continuous.continuousOn
      fun _ hy ↦ hy).mono hBt) continuousOn_const hB.measurableSet
  set S : Set M := (extChartAt I p).source ∩ eucChart I p ⁻¹' B
  have hbound (φ : M → ℝ≥0∞) : ∫⁻ y in B, φ (eucChartInv I p y) ∂volume ≤
      ENNReal.ofReal m⁻¹ * ∫⁻ x, φ x ∂riemannianVolume I M := by
    refine (setLIntegral_mono' hB.measurableSet fun y hy ↦ ?_).trans (by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← lintegral_eq_setLIntegral_euc p hB hBt (φ := S.indicator φ) support_indicator_subset]
      exact mul_le_mul_of_nonneg_left (lintegral_mono (indicator_le_self S φ)) bot_le)
    have hmS : eucChartInv I p y ∈ S := ⟨(extChartAt I p).map_target (hBt hy), by
      rw [mem_preimage, eucChart_eucChartInv p (hBt hy)]; exact hy⟩
    rw [indicator_of_mem hmS, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    exact le_mul_of_one_le_left bot_le (ENNReal.one_le_ofReal.mpr
      (((one_le_div hm).mpr (hρ y hy)).trans_eq (inv_mul_eq_div _ _).symm))
  have hqmp : QuasiMeasurePreserving ψOn (volume.restrict B) (riemannianVolume I M) :=
    ⟨hψ_meas.aemeasurable,
      Measure.AbsolutelyContinuous.mk fun A hA hA0 ↦ nonpos_iff_eq_zero.mp <| by
      rw [Measure.map_apply hψ_meas hA, ← lintegral_indicator_one (hψ_meas hA)]
      exact (le_of_eq (setLIntegral_congr_fun hB.measurableSet fun y hy ↦ by
        by_cases hmem : eucChartInv I p y ∈ A <;> simp [mem_preimage, ψOn, hy, hmem])).trans
        ((hbound (A.indicator 1)).trans (by rw [lintegral_indicator_one hA, hA0, mul_zero]))⟩
  exact ⟨(hg.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp).congr ((ae_restrict_mem
      hB.measurableSet).mono fun _ hy ↦ congrArg g (piecewise_eq_of_mem _ _ _ hy)),
    (hbound fun x ↦ ‖g x‖ₑ).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg.2)⟩

private def pushVec (p : M) (X : (x : M) → TangentSpace I x) (y : EucModel E) : EucModel E :=
  chartIso I p (∑ k, (trivAt E (TangentSpace I) p).localFrameCoeff I
    (finBasis ℝ E) k (eucChartInv I p y) (X (eucChartInv I p y)) • finBasis ℝ E k)

private def pullVec (p : M) (W : EucModel E → EucModel E) (x : M) : TangentSpace I x := by
  classical
  exact ∑ k, (if x ∈ (extChartAt I p).source then
      (finBasis ℝ E).repr ((chartIso I p).symm (W (eucChart I p x))) k else 0) •
    (trivAt E (TangentSpace I) p).localFrame (finBasis ℝ E) k x

private def divEuc (G : EucModel E → EucModel E) (y : EucModel E) : ℝ :=
  ∑ j : Fin (finrank ℝ E), fderiv ℝ (fun y' ↦ G y' j) y (eUnit j 1)

section ChartVecLemmas
omit [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private lemma pushVec_eq_continuousLinearMapAt (p : M) (X : (x : M) → TangentSpace I x)
    {y : EucModel E} (hy : y ∈ eucTarget I p) :
    pushVec (I := I) p X y = chartIso I p ((trivAt E (TangentSpace I) p).continuousLinearMapAt ℝ
        (eucChartInv I p y) (X (eucChartInv I p y))) := by
  have hx := eucChartInv_mem_baseSet p hy; dsimp only [pushVec]; congr 1
  conv_rhs => rw [(trivAt E (TangentSpace I) p).eq_sum_localFrameCoeff_smul
    (I := I) (b := finBasis ℝ E) (s := X) hx]
  simp only [map_sum, map_smul, continuousLinearMapAt_localFrame _ hx]

private lemma contDiffOn_pushVec (p : M) {X : (x : M) → TangentSpace I x}
    (hX : ContMDiff I I.tangent ∞ (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) :
    ContDiffOn ℝ ∞ (pushVec (I := I) p X) (eucTarget I p) :=
  (chartIso I p).contDiff.comp_contDiffOn (ContDiffOn.sum fun k _ ↦ ((contMDiffOn_iff_contDiffOn.mp
    ((contMDiffOn_baseSet_localFrameCoeff (I := I) (M := M) (e := trivAt E (TangentSpace I) p)
      (finBasis ℝ E) hX.contMDiffOn k).comp (contMDiffOn_extChartAt_symm p) fun z hz ↦ by
        rw [mem_preimage, TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I := I)]
        exact (extChartAt I p).map_target hz)).comp (chartIso I p).symm.contDiff.contDiffOn
      fun _ hy ↦ hy).smul contDiffOn_const)

private lemma pullVec_of_mem_source (p : M) (W : EucModel E → EucModel E) {x : M}
    (hx : x ∈ (extChartAt I p).source) :
    pullVec (I := I) p W x =
      (trivAt E (TangentSpace I) p).symmL ℝ x ((chartIso I p).symm (W (eucChart I p x))) := by
  classical
  have hxb : x ∈ (trivAt E (TangentSpace I) p).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I := I)] using hx
  simp only [pullVec, hx, ↓reduceIte]
  simp_rw [← symmL_basis_eq_localFrame (finBasis ℝ E) hxb, ← map_smul, ← map_sum,
    (finBasis ℝ E).sum_repr]

private lemma pushVec_pullVec (p : M) (W : EucModel E → EucModel E) {y : EucModel E}
    (hy : y ∈ eucTarget I p) : pushVec (I := I) p (pullVec (I := I) p W) y = W y := by
  rw [pushVec_eq_continuousLinearMapAt p _ hy,
    pullVec_of_mem_source p W (by simpa [eucChartInv] using (extChartAt I p).map_target hy),
    (trivAt E (TangentSpace I) p).continuousLinearMapAt_symmL (eucChartInv_mem_baseSet p hy),
    eucChart_eucChartInv p hy, ContinuousLinearEquiv.apply_symm_apply]

private lemma exists_contMDiff_comp_eucChartInv_eq [T2Space M] (p : M)
    {w : EucModel E → ℝ} (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hwt : tsupport w ⊆ eucTarget I p) :
    ∃ φ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ φ ∧
      tsupport φ ⊆ (extChartAt I p).source ∩ eucChart I p ⁻¹' tsupport w ∧
      ∀ y ∈ eucTarget I p, φ (eucChartInv I p y) = w y := by
  have hwE_supp : tsupport (w ∘ chartIso I p) ⊆ (chartIso I p).symm '' tsupport w :=
    closure_minimal (fun z hz ↦ ⟨chartIso I p z, subset_tsupport w hz,
      (chartIso I p).symm_apply_apply z⟩)
      (hwc.isCompact.image (chartIso I p).symm.continuous).isClosed
  obtain ⟨φ, hφ_sm, -, hφ_supp, hφ_eq⟩ := exists_contMDiff_comp_extChartAt_symm_eq (I := I)
    (M := M) (c := p) (hw.comp (chartIso I p).contDiff) ((hwc.isCompact.image
      (chartIso I p).symm.continuous).of_isClosed_subset (isClosed_tsupport _) hwE_supp)
    fun _ hz ↦ let ⟨_, hy, h⟩ := hwE_supp hz; h ▸ hwt hy
  refine ⟨φ, hφ_sm, fun x hx ↦ ?_, fun y hy ↦ by simpa [eucChartInv] using hφ_eq _ hy⟩
  obtain ⟨z, hz, rfl⟩ := hφ_supp hx; obtain ⟨y, hy, rfl⟩ := hwE_supp hz
  refine ⟨(extChartAt I p).map_target (hwt hy), ?_⟩
  change eucChart I p (eucChartInv I p y) ∈ tsupport w; rwa [eucChart_eucChartInv p (hwt hy)]

private lemma contMDiff_pullVec [T2Space M] (p : M) {W : EucModel E → EucModel E}
    (hW : ContDiff ℝ ∞ W) (hWc : HasCompactSupport W) (hWt : tsupport W ⊆ eucTarget I p) :
    ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, pullVec (I := I) p W x⟩ : TangentBundle I M)) := by
  classical
  dsimp only [pullVec]; refine ContMDiff.sum_section fun k _ ↦ ?_
  let b := finBasis ℝ E; let e := trivAt E (TangentSpace I) p
  let w_k : EucModel E → ℝ := fun y ↦ (b.coord k) ((chartIso I p).symm (W y))
  have hwk_supp : tsupport w_k ⊆ tsupport W :=
    closure_minimal (fun y hy ↦ subset_tsupport W fun h0 ↦ hy (by simp [w_k, h0]))
      (isClosed_tsupport W)
  obtain ⟨u_k, huk_sm, huk_supp, huk_eq⟩ := exists_contMDiff_comp_eucChartInv_eq p
    ((b.coord k).toContinuousLinearMap.contDiff.comp ((chartIso I p).symm.contDiff.comp hW))
    (hWc.isCompact.of_isClosed_subset (isClosed_tsupport _) hwk_supp) (hwk_supp.trans hWt)
  have hck_pt (x : M) : (if x ∈ (extChartAt I p).source then
        b.repr ((chartIso I p).symm (W (eucChart I p x))) k else 0) = u_k x := by
    by_cases hxs : x ∈ (extChartAt I p).source
    · have h := huk_eq (eucChart I p x) (by
        simpa [eucTarget, eucChart] using (extChartAt I p).map_source hxs)
      rw [eucChartInv_eucChart p hxs] at h; simp only [hxs, ↓reduceIte, h]; rfl
    · simp only [hxs, ↓reduceIte]
      exact (image_eq_zero_of_notMem_tsupport fun hm ↦ hxs (huk_supp hm).1).symm
  exact (huk_sm.contMDiffOn.smul_section_of_tsupport e.open_baseSet (fun x hx ↦ by
    simpa only [e, TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I := I)] using
      (huk_supp hx).1) (e.contMDiffOn_localFrame_baseSet ∞ b k)).congr fun x ↦ by
    change (⟨x, _⟩ : TangentBundle I M) = ⟨x, u_k x • e.localFrame b k x⟩; rw [hck_pt x]
end ChartVecLemmas

omit [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] in
private lemma eucDensity_mul_divergence [I.Boundaryless] (p : M)
    {Y : (x : M) → TangentSpace I x}
    (hY : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, Y x⟩ : TangentBundle I M)))
    {y : EucModel E} (hy : y ∈ eucTarget I p) {G : EucModel E → EucModel E}
    (hG : G =ᶠ[𝓝 y] fun y' ↦ eucDensity I p y' • pushVec (I := I) p Y y') :
    eucDensity I p y * divergence I Y (eucChartInv I p y) = divEuc G y := by
  have : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let b := finBasis ℝ E; let e := trivAt E (TangentSpace I) p; let z : E := (chartIso I p).symm y
  have hx_chart : (extChartAt I p).symm z ∈ (chartAt H p).source := by
    rw [← extChartAt_source (I := I)]; exact (extChartAt I p).map_target hy
  have hx_base : (extChartAt I p).symm z ∈ e.baseSet := by
    simpa only [e, TangentBundle.trivializationAt_baseSet] using hx_chart
  let coeff (k : Fin (finrank ℝ E)) (w : M) : ℝ :=
    chartVolumeDensity (I := I) p w * e.localFrameCoeff I b k w (Y w)
  have hcoeff_sm (k : Fin (finrank ℝ E)) : ContMDiffOn I 𝓘(ℝ) 1 (coeff k) (chartAt H p).source := by
    have hs : e.baseSet = (chartAt H p).source := by simp [e]
    have h1 := contMDiffOn_chartVolumeDensity (I := I) (n := 1) p
    have h2 := contMDiffOn_baseSet_localFrameCoeff (I := I) (e := e) b (k := 1)
      (hY.of_le (by simp)).contMDiffOn k
    rw [hs] at h1 h2; exact h1.mul h2
  have hcoeffE_diff (k : Fin (finrank ℝ E)) :
      DifferentiableAt ℝ (fun z' ↦ coeff k ((extChartAt I p).symm z')) z :=
    ((contMDiffOn_iff_contDiffOn.mp <| (hcoeff_sm k).comp (contMDiffOn_extChartAt_symm (n := 1) p)
      fun z' hz' ↦ by
        rw [mem_preimage, ← extChartAt_source (I := I)]
        exact (extChartAt I p).map_target hz').contDiffAt
      ((isOpen_extChartAt_target p).mem_nhds hy)).differentiableAt one_ne_zero
  let F_E : E → E := fun z' ↦ ∑ k, coeff k ((extChartAt I p).symm z') • b k
  have hFE_diff : DifferentiableAt ℝ F_E z :=
    DifferentiableAt.fun_sum fun k _ ↦ (hcoeffE_diff k).smul_const (b k)
  let cL (k : Fin (finrank ℝ E)) : E →L[ℝ] ℝ := (b.coord k).toContinuousLinearMap
  have hcoord_k (k : Fin (finrank ℝ E)) : cL k ∘ F_E = coeff k ∘ (extChartAt I p).symm := by
    ext z'; change (b.coord k) (∑ j, coeff j ((extChartAt I p).symm z') • b j) = _
    simp [Basis.coord_apply, Finsupp.single_apply]
  have hdiv_E : chartVolumeDensity (I := I) p ((extChartAt I p).symm z) *
      divergence I Y ((extChartAt I p).symm z) = ∑ k, b.repr (fderiv ℝ F_E z (b k)) k := by
    rw [chartVolumeDensity_mul_divergence p hx_base (((hY.of_le (by simp)) _).mdifferentiableAt
      one_ne_zero)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mvfderiv_chartLocalFrame p hx_chart (((hcoeff_sm k).contMDiffAt
        ((chartAt H p).open_source.mem_nhds hx_chart)).mdifferentiableAt one_ne_zero),
      (extChartAt I p).right_inv hy, ← hcoord_k k,
      ((cL k).hasFDerivAt.comp z hFE_diff.hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply]; rfl
  let L : E →L[ℝ] EucModel E :=
    (chartVolumeDensity (I := I) p p)⁻¹ • (chartIso I p).toContinuousLinearMap
  have hG_eq : G =ᶠ[𝓝 y] fun y' ↦ L (F_E ((chartIso I p).symm y')) := hG.mono fun y' hy' ↦ by
    rw [hy']; dsimp only [L, eucDensity, pushVec, F_E, coeff, eucChartInv, e, b]
    rw [smul_apply, ContinuousLinearEquiv.coe_coe, map_sum, map_sum,
      Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, map_smul, smul_smul, smul_smul, mul_assoc]; rfl
  have hG_hasFDeriv : HasFDerivAt G
      (L ∘L (fderiv ℝ F_E z ∘L (chartIso I p).symm.toContinuousLinearMap)) y :=
    (L.hasFDerivAt.comp y (hFE_diff.hasFDerivAt.comp y
      ((chartIso I p).symm : EucModel E →L[ℝ] E).hasFDerivAt)).congr_of_eventuallyEq hG_eq
  have hdiv_G : divEuc G y =
      (chartVolumeDensity (I := I) p p)⁻¹ * ∑ k, b.repr (fderiv ℝ F_E z (b k)) k := by
    have hproj (j : Fin (finrank ℝ E)) :
        fderiv ℝ (fun y' ↦ G y' j) y (eUnit j 1) = (fderiv ℝ G y (eUnit j 1)) j := by
      have hp : (fun y' : EucModel E ↦ G y' j) = EuclideanSpace.proj j ∘ G := rfl
      rw [hp, ((EuclideanSpace.proj j).hasFDerivAt.comp y
        hG_hasFDeriv.differentiableAt.hasFDerivAt).fderiv]; rfl
    dsimp only [divEuc]; simp_rw [hproj, hG_hasFDeriv.fderiv, ContinuousLinearMap.comp_apply, L,
      smul_apply, ContinuousLinearEquiv.coe_coe, PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    have hconj : (∑ j : Fin (finrank ℝ E), (chartIso I p)
        (fderiv ℝ F_E z ((chartIso I p).symm (eUnit j 1))) j) =
        ∑ k, b.repr (fderiv ℝ F_E z (b k)) k := by
      have hw (w : EucModel E) : ∑ j, (w j) • eUnit j (1 : ℝ) = w := by
        ext i; simp [Pi.single_apply]
      calc (∑ j, (chartIso I p) (fderiv ℝ F_E z ((chartIso I p).symm (eUnit j 1))) j)
          = ∑ j, ∑ k, ((chartIso I p) (fderiv ℝ F_E z (b k)) j) *
              b.coord k ((chartIso I p).symm (eUnit j 1)) :=
              Finset.sum_congr rfl fun j _ ↦ by
                conv_lhs => rw [← b.sum_repr ((chartIso I p).symm (eUnit j 1))]
                rw [map_sum, map_sum]
                have hs : (∑ x, (chartIso I p) (fderiv ℝ F_E z ((b.repr
                    ((chartIso I p).symm (eUnit j 1))) x • b x))) j =
                    ∑ k, (b.repr ((chartIso I p).symm (eUnit j 1))) k *
                      (chartIso I p) (fderiv ℝ F_E z (b k)) j := by
                  change (EuclideanSpace.proj j : EucModel E →L[ℝ] ℝ) _ = _
                  simp only [map_sum, map_smul, smul_eq_mul]; rfl
                rw [hs]; exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
        _ = ∑ k, b.repr (fderiv ℝ F_E z (b k)) k := by
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
              have h := congrArg (fun v ↦ b.coord k ((chartIso I p).symm v))
                (hw ((chartIso I p) (fderiv ℝ F_E z (b k))))
              dsimp only at h
              simp only [map_sum, map_smul, smul_eq_mul,
                ContinuousLinearEquiv.symm_apply_apply] at h
              exact h.trans (Basis.coord_apply b k _)
    rw [hconj]
  rw [hdiv_G, ← hdiv_E, eucDensity, eucChartInv, mul_assoc]

section BumpEuc
omit [TopologicalSpace H] [ChartedSpace H M] [SecondCountableTopology M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [FiniteDimensional ℝ E]

private lemma contDiff_bump_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {c : EucModel E} (b : ContDiffBump c) {U : Set (EucModel E)} (hU : IsOpen U)
    (hb : closedBall c b.rOut ⊆ U) {g : EucModel E → F} (hg : ContDiffOn ℝ ∞ g U) :
    ContDiff ℝ ∞ (fun y ↦ b y • g y) :=
  contDiff_iff_contDiffAt.2 fun y ↦ by
    by_cases hy : y ∈ U
    · exact b.contDiffAt.smul (hg.contDiffAt (hU.mem_nhds hy))
    · refine (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq (Filter.eventually_of_mem
        ((isClosed_tsupport b).isOpen_compl.mem_nhds fun h ↦ hy (hb (b.tsupport_eq ▸ h)))
        fun z hz ↦ by dsimp only; rw [image_eq_zero_of_notMem_tsupport hz, zero_smul])

private lemma divEuc_comp_add_right {G : EucModel E → EucModel E} (hG : ContDiff ℝ ∞ G)
    (y z : EucModel E) : divEuc (fun y' ↦ G (y' + z)) y = divEuc G (y + z) := by
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hd := ((EuclideanSpace.proj j).contDiff.comp hG).differentiable (by simp) (y + z)
  have hadd : HasFDerivAt (fun x : EucModel E ↦ x + z) (.id ℝ (EucModel E)) y := by
    simpa only [id] using (hasFDerivAt_id y).add_const z
  rw [show (fun y' : EucModel E ↦ G (y' + z) j) = (EuclideanSpace.proj j ∘ G) ∘ (· + z) from rfl,
    (hd.hasFDerivAt.comp y hadd).fderiv]; rfl
end BumpEuc
end ChartIntegralsAndFields
end NormalChart

section Helpers
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [CompactSpace M] [SecondCountableTopology M]
  [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

private lemma integrable_of_contMDiff_compact {g : M → ℝ} (hg : Continuous g) :
    Integrable g (riemannianVolume I M) := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  exact hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma integrable_mul_mvfderiv_compact
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {f g : M → ℝ} (hf : Integrable f (riemannianVolume I M)) (hg : ContMDiff I 𝓘(ℝ) 1 g)
    {X : (x : M) → TangentSpace I x}
    (hX : ContMDiff I I.tangent ∞ (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) :
    Integrable (fun x ↦ f x * mvfderiv I g x (X x)) (riemannianVolume I M) := by
  have : IsManifold I (0 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hc : Continuous (fun x ↦ mvfderiv I g x (X x)) := by
    simpa only [inner_mgradient] using
      ((contMDiff_mgradient (I := I) (n := 0) (by rwa [zero_add])).continuous).inner_bundle
        hX.continuous
  obtain ⟨C, hC⟩ :=
    hc.norm.bddAbove_range_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simpa only [mul_comm (f _)] using
    hf.bdd_mul hc.aestronglyMeasurable (.of_forall fun x ↦ hC ⟨x, rfl⟩)

private lemma integrable_mul_divergence_compact
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {f : M → ℝ} (hf : Integrable f (riemannianVolume I M)) {Y : (x : M) → TangentSpace I x}
    (hY : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, Y x⟩ : TangentBundle I M))) :
    Integrable (fun x ↦ f x * divergence I Y x) (riemannianVolume I M) := by
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  have : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hcont : Continuous (divergence I Y) :=
    (contMDiff_divergence (I := I) (n := 0) (m := 2) (k := 1) (by simp) (by simp)
      (by simpa using hY.of_le (by simp))).continuous
  obtain ⟨C, hC⟩ :=
    hcont.norm.bddAbove_range_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simpa only [mul_comm (f _)] using
    hf.bdd_mul hcont.aestronglyMeasurable (.of_forall fun x ↦ hC ⟨x, rfl⟩)
end Helpers

/-! ### Strict Smooth Approximation and Absolute-Value Contraction -/

section SmoothApprox
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [SecondCountableTopology M]
  [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

local instance instRiemBVSmoothApproxContBundle :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)

omit [I.Boundaryless] [T2Space M] [CompactSpace M] in
private lemma integrable_partition_mul {f ρ : M → ℝ} (hf : Integrable f (riemannianVolume I M))
    (hρc : Continuous ρ) (hρ0 : ∀ x, 0 ≤ ρ x) (hρ1 : ∀ x, ρ x ≤ 1) :
    Integrable (fun x ↦ ρ x * f x) (riemannianVolume I M) :=
  hf.bdd_mul hρc.aestronglyMeasurable
    (.of_forall fun x ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hρ0 x)]; exact hρ1 x)

/-- **Strict `C^∞` approximation in `BV(M)`**: every function `f ∈ BV(M)` on a compact Riemannian
manifold without boundary can be approximated arbitrarily closely by a `C^∞` function `φ`
simultaneously in `L¹(M)` and in total variation. -/
theorem exists_contMDiff_approx_memBV {f : M → ℝ} (hf : MemBV I M f) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ φ ∧
      (∫ x, |f x - φ x| ∂riemannianVolume I M) +
        |(totalVariation I M f).toReal - (totalVariation I M φ).toReal| < ε := by
  classical
  by_cases hEmpty : IsEmpty M
  · exact ⟨0, contMDiff_const, by
      rw [show f = 0 from funext hEmpty.elim, integral_of_isEmpty, totalVariation_zero]; simpa⟩
  obtain ⟨x₀⟩ := not_isEmpty_iff.mp hEmpty
  have := I.locallyCompactSpace; have := ChartedSpace.locallyCompactSpace H M
  let vol := riemannianVolume I M
  let V : ℝ := (totalVariation I M f).toReal
  have hV_nn : 0 ≤ V := ENNReal.toReal_nonneg
  have hV_ofReal : ENNReal.ofReal V = totalVariation I M f :=
    ENNReal.ofReal_toReal hf.totalVariation_lt_top.ne
  let η : ℝ := min (1 / 8) (ε / (32 * (V + 1)))
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη8 : η ≤ 1 / 8 := min_le_left _ _
  have h1m_pos : 0 < 1 - η := by linarith
  have hηV : ((1 + η) ^ 2 / (1 - η) ^ 2 - 1) * V < ε / 4 := by
    have hden : 1 / 2 ≤ (1 - η) ^ 2 := by nlinarith
    have hη_mul : η * (32 * (V + 1)) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    rw [div_sub_one (by positivity), mul_comm, ← mul_div_assoc,
      div_lt_iff₀ (by positivity : 0 < (1 - η) ^ 2)]
    nlinarith
  choose r hr_pos hball_tgt hdens hnorm using fun p : M ↦ exists_quasiIsometric_ball (I := I) p hη
  let U (p : M) : Set M := (extChartAt I p).source ∩ eucChart I p ⁻¹' ball (eucCenter I p) (r p)
  let B2 (p : M) : Set (EucModel E) := ball (eucCenter I p) (2 * r p)
  have hB2_tgt (p : M) : B2 p ⊆ eucTarget I p := ball_subset_closedBall.trans (hball_tgt p)
  obtain ⟨ρ, hρU⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ U
    (fun p ↦ isOpen_extChartAt_preimage' p (isOpen_ball.preimage (chartIso I p).continuous))
    (fun p _ ↦ mem_iUnion_of_mem p
      ⟨mem_extChartAt_source p, by rw [mem_preimage]; exact mem_ball_self (hr_pos p)⟩)
  have hfin := ρ.toPartitionOfUnity.locallyFinite_tsupport.finite_nonempty_inter_compact
    isCompact_univ
  let s : Finset M := hfin.toFinset
  have hsum_s (x : M) : ∑ i ∈ s, ρ i x = 1 :=
    ρ.sum_finsupport' x (mem_univ x) fun i hi ↦
      hfin.mem_toFinset.mpr ⟨x, subset_tsupport (ρ i) (by simpa using hi), mem_univ x⟩
  let r₀ : ℝ := s.inf' (Finset.nonempty_of_sum_ne_zero (by
    rw [hsum_s x₀]; exact one_ne_zero)) r / 4
  have hr₀ : 0 < r₀ := div_pos ((Finset.lt_inf'_iff _).mpr fun i _ ↦ hr_pos i) (by norm_num)
  have hr₀_le {i : M} (hi : i ∈ s) : 4 * r₀ ≤ r i := by
    have := Finset.inf'_le r hi; dsimp only [r₀]; linarith
  let b : ℕ → ContDiffBump (0 : EucModel E) := ContDiffBump.shrinking hr₀
  have hb_rOut (k : ℕ) : (b k).rOut ≤ r₀ := by
    rw [ContDiffBump.rOut_shrinking]
    exact div_le_self hr₀.le (by linarith [Nat.cast_nonneg (α := ℝ) k])
  let u (i : M) : EucModel E → ℝ :=
    (B2 i).indicator fun y ↦ ρ i (eucChartInv I i y) * f (eucChartInv I i y)
  have hρf_int (i : M) : Integrable (fun x ↦ ρ i x * f x) vol :=
    integrable_partition_mul hf.integrable (ρ i).contMDiff.continuous (ρ.nonneg i) (ρ.le_one i)
  have hu_int (i : M) : Integrable (u i) volume :=
    (integrableOn_comp_eucChartInv i isOpen_ball (hB2_tgt i) h1m_pos
      (fun y hy ↦ (hdens i y hy).1) (hρf_int i)).integrable_indicator measurableSet_ball
  have hKi_sub (i : M) : eucChart I i '' tsupport (ρ i) ⊆ ball (eucCenter I i) (r i) :=
    fun _ ⟨_, hx, h⟩ ↦ h ▸ (hρU i hx).2
  have hu_tsupp (i : M) : tsupport (u i) ⊆ eucChart I i '' tsupport (ρ i) := by
    refine closure_minimal (fun y hy ↦ ?_) ((isCompact_univ.of_isClosed_subset
      (isClosed_tsupport _) (subset_univ _)).image_of_continuousOn
      (((chartIso I i).continuous.comp_continuousOn (continuousOn_extChartAt i)).mono
        ((hρU i).trans inter_subset_left))).isClosed
    by_cases hyB : y ∈ B2 i
    · simp only [u, Function.mem_support, indicator_of_mem hyB, mul_ne_zero_iff] at hy
      exact ⟨eucChartInv I i y, subset_tsupport _ hy.1, eucChart_eucChartInv i (hB2_tgt i hyB)⟩
    · simp [u, hyB] at hy
  let w (i : M) (k : ℕ) : EucModel E → ℝ := (b k).normed volume ⋆[lsmul ℝ ℝ, volume] u i
  have hw_tsupp {i : M} (hi : i ∈ s) (k : ℕ) :
      tsupport (w i k) ⊆ ball (eucCenter I i) (5 / 4 * r i) := fun y hy ↦ by
    rcases (b k).tsupport_normed_convolution_subset hy with ⟨z, hz, y', hy', rfl⟩
    rw [mem_ball, dist_eq_norm, add_sub_assoc]
    have hy'_mem : ‖y' - eucCenter I i‖ < r i := by
      simpa only [mem_ball, dist_eq_norm] using hKi_sub i (hu_tsupp i hy')
    exact (norm_add_le z _).trans_lt ((add_lt_add_of_le_of_lt
      ((mem_closedBall_zero_iff.mp hz).trans (hb_rOut k)) hy'_mem).trans_le
      (by linarith [hr₀_le hi]))
  have hpart_ex (i : M) (k : ℕ) : ∃ φik : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ φik ∧
      (i ∈ s → tsupport φik ⊆ (extChartAt I i).source ∩
        eucChart I i ⁻¹' ball (eucCenter I i) (5 / 4 * r i) ∧
        ∀ y ∈ eucTarget I i, φik (eucChartInv I i y) = w i k y) := by
    by_cases hi : i ∈ s
    · obtain ⟨φik, hsm, hsupp, heq⟩ := exists_contMDiff_comp_eucChartInv_eq i
        ((b k).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
          (b k).contDiff_normed (hu_int i).locallyIntegrable)
        ((isCompact_closedBall (eucCenter I i) (5 / 4 * r i)).of_isClosed_subset
          (isClosed_tsupport _) ((hw_tsupp hi k).trans ball_subset_closedBall))
        ((hw_tsupp hi k).trans ((ball_subset_ball (by linarith [hr_pos i])).trans (hB2_tgt i)))
      exact ⟨φik, hsm, fun _ ↦ ⟨hsupp.trans (inter_subset_inter_right _
        (preimage_mono (hw_tsupp hi k))), heq⟩⟩
    · exact ⟨0, contMDiff_const, fun h ↦ absurd h hi⟩
  choose φ_part hφ_part_sm hφ_part_spec using hpart_ex
  let φ (k : ℕ) (x : M) : ℝ := ∑ i ∈ s, φ_part i k x
  have hφ_sm (k : ℕ) : ContMDiff I 𝓘(ℝ) ∞ (φ k) := ContMDiff.sum fun i _ ↦ hφ_part_sm i k
  have hL1_part {i : M} (hi : i ∈ s) :
      Tendsto (fun k ↦ ∫ x, |ρ i x * f x - φ_part i k x| ∂vol) atTop (𝓝 0) := by
    have hconv : Tendsto (fun k ↦ ENNReal.ofReal (1 + η) * ∫⁻ y, ‖w i k y - u i y‖ₑ ∂volume)
        atTop (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul
        (tendsto_lintegral_enorm_normed_convolution_sub
          (ContDiffBump.tendsto_rOut_shrinking (c := (0 : EucModel E)) hr₀) (hu_int i))
        (.inr ENNReal.ofReal_ne_top)
    have hlin : Tendsto (fun k ↦ ∫⁻ x, ‖ρ i x * f x - φ_part i k x‖ₑ ∂vol) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hconv
        (fun _ ↦ bot_le) fun k ↦ ?_
      have hsupp : Function.support (fun x ↦ ‖ρ i x * f x - φ_part i k x‖ₑ) ⊆
          (extChartAt I i).source ∩ eucChart I i ⁻¹' B2 i := fun x hx ↦ by
        by_contra hxB; apply hx
        have hρ0 : ρ i x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hxB
          ⟨(hρU i h).1, ball_subset_ball (by linarith [hr_pos i]) (hρU i h).2⟩
        have hφ0 : φ_part i k x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hxB
          ⟨((hφ_part_spec i k hi).1 h).1,
            ball_subset_ball (by linarith [hr_pos i]) ((hφ_part_spec i k hi).1 h).2⟩
        simp [hρ0, hφ0]
      rw [lintegral_eq_setLIntegral_euc i isOpen_ball (hB2_tgt i) hsupp]
      refine (setLIntegral_mono' measurableSet_ball fun y hy ↦ ?_).trans
        ((lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm ▸
          mul_le_mul_of_nonneg_left (setLIntegral_le_lintegral _ _) bot_le)
      have hu_y : u i y = ρ i (eucChartInv I i y) * f (eucChartInv I i y) := indicator_of_mem hy _
      rw [(hφ_part_spec i k hi).2 y (hB2_tgt i hy), ← hu_y, eNorm_sub_rev]
      exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hdens i y hy).2) bot_le
    refine ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlin).congr fun k ↦ ?_
    have hint_k := (hρf_int i).sub
      (integrable_of_contMDiff_compact (I := I) (hφ_part_sm i k).continuous)
    change (∫⁻ x, ‖((fun x ↦ ρ i x * f x) - φ_part i k) x‖ₑ ∂vol).toReal = _
    rw [← ofReal_integral_norm_eq_lintegral_eNorm hint_k,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
    simp only [Pi.sub_apply, Real.norm_eq_abs]
  have hL1 : Tendsto (fun k ↦ ∫ x, |f x - φ k x| ∂vol) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using tendsto_finsetSum s fun i hi ↦ hL1_part hi)
      (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) fun k ↦ ?_
    have hint_p (i : M) : Integrable (fun x ↦ |ρ i x * f x - φ_part i k x|) vol :=
      ((hρf_int i).sub
        (integrable_of_contMDiff_compact (I := I) (hφ_part_sm i k).continuous)).abs
    rw [← integral_finsetSum s fun i _ ↦ hint_p i]
    exact integral_mono ((hf.integrable.sub
        (integrable_of_contMDiff_compact (I := I) (hφ_sm k).continuous)).abs)
      (integrable_finsetSum s fun i _ ↦ hint_p i) fun x ↦ by
        rw [show f x - φ k x = ∑ i ∈ s, (ρ i x * f x - φ_part i k x) by
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_s x, one_mul]]
        exact Finset.abs_sum_le_sum_abs _ _
  have hlow_ev : ∀ᶠ k in atTop, V - ε / 2 < (totalVariation I M (φ k)).toReal := by
    by_cases hVpos : 0 ≤ V - ε / 2
    · have hlt : ENNReal.ofReal (V - ε / 2) <
          liminf (fun k ↦ totalVariation I M (φ k)) atTop :=
        ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)).trans_le
          (hV_ofReal ▸ totalVariation_le_liminf_of_tendsto_integral_abs
            (.of_forall fun k ↦ integrable_of_contMDiff_compact (I := I) (hφ_sm k).continuous)
            hf.integrable
            (hL1.congr fun k ↦ integral_congr_ae (.of_forall fun x ↦ abs_sub_comm _ _)))
      exact (eventually_lt_of_lt_liminf hlt).mono fun k hk ↦ (ENNReal.ofReal_lt_iff_lt_toReal
        hVpos (memBV_of_contMDiff ((hφ_sm k).of_le (by simp))).totalVariation_lt_top.ne).mp hk
    · exact .of_forall fun k ↦ (lt_of_not_ge hVpos).trans_le ENNReal.toReal_nonneg
  let χ (i : M) : ContDiffBump (eucCenter I i) :=
    ⟨3 / 2 * r i, 7 / 4 * r i, by positivity [hr_pos i], by linarith [hr_pos i]⟩
  let χ' (i : M) : ContDiffBump (eucCenter I i) :=
    ⟨5 / 4 * r i, 3 / 2 * r i, by positivity [hr_pos i], by linarith [hr_pos i]⟩
  let Z (i : M) (j : Fin (Module.finrank ℝ E)) : (x : M) → TangentSpace I x :=
    pullVec (I := I) i (fun y ↦ χ' i y • EuclideanSpace.single j 1)
  have hZ_sm (i : M) (j : Fin (Module.finrank ℝ E)) :
      ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, Z i j x⟩ : TangentBundle I M)) :=
    contMDiff_pullVec i ((χ' i).contDiff.smul contDiff_const) (χ' i).hasCompactSupport.smul_right
      (((tsupport_smul_subset_left _ _).trans (χ' i).tsupport_eq.subset).trans
        ((closedBall_subset_ball (by dsimp [χ']; linarith [hr_pos i])).trans (hB2_tgt i)))
  let F_ij (i : M) (j : Fin (Module.finrank ℝ E)) : EucModel E → ℝ :=
    (B2 i).indicator fun y' ↦ f (eucChartInv I i y') * mvfderiv I (ρ i) (eucChartInv I i y')
      (Z i j (eucChartInv I i y'))
  have hF_int (i : M) (j : Fin (Module.finrank ℝ E)) : Integrable (F_ij i j) volume :=
    (integrableOn_comp_eucChartInv i isOpen_ball (hB2_tgt i) h1m_pos
      (fun y hy ↦ (hdens i y hy).1) (integrable_mul_mvfderiv_compact (I := I) hf.integrable
        ((ρ i).contMDiff.of_le (by simp)) (hZ_sm i j))).integrable_indicator measurableSet_ball
  let err (z : EucModel E) : ℝ :=
    2 * ∑ i ∈ s, ∑ j : Fin (Module.finrank ℝ E), ∫ y, |F_ij i j (y - z) - F_ij i j y| ∂volume
  have herr_cont : Continuous err := continuous_const.mul (continuous_finsetSum s fun i _ ↦
    continuous_finsetSum Finset.univ fun j _ ↦ by
      simpa only [sub_zero, Real.norm_eq_abs] using
        (hF_int i j).continuous_integral_norm_translate_sub 0)
  have herr_lim : Tendsto (fun k ↦ ∫ z, (b k).normed volume z * err z ∂volume) atTop (𝓝 0) := by
    refine (ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume)
      (ContDiffBump.tendsto_rOut_shrinking (c := (0 : EucModel E)) hr₀)
      (herr_cont.comp continuous_neg) (0 : EucModel E)).congr' (.of_forall fun k ↦ ?_)
      |>.trans_eq (by simp [err])
    dsimp only [b]
    simp only [convolution_lsmul, zero_sub, Function.comp_apply, neg_neg, smul_eq_mul]
  have hpair_bound (k : ℕ) (X : (x : M) → TangentSpace I x)
      (hX : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)))
      (hX1 : ∀ x, ‖X x‖ ≤ 1) :
      ∫ x, φ k x * divergence I X x ∂vol ≤
        ((1 + η) ^ 2 / (1 - η) ^ 2) * V + ∫ z, (b k).normed volume z * err z ∂volume := by
    let G (i : M) (y : EucModel E) : EucModel E :=
      χ i y • (eucDensity I i y • pushVec (I := I) i X y)
    have hG_diff (i : M) : ContDiff ℝ ∞ (G i) :=
      contDiff_bump_smul (χ i)
        ((isOpen_extChartAt_target i).preimage (chartIso I i).symm.continuous)
        ((closedBall_subset_ball (by dsimp [χ]; linarith [hr_pos i])).trans (hB2_tgt i))
        ((contDiffOn_eucDensity i).smul (contDiffOn_pushVec i hX))
    have hG_norm (i : M) (y : EucModel E) : ‖G i y‖ ≤ (1 + η) / (1 - η) := by
      by_cases hy : y ∈ B2 i
      · have hpv : ‖pushVec (I := I) i X y‖ ≤ (1 - η)⁻¹ := by
          have h1 := (hnorm i y hy (pushVec (I := I) i X y)).1
          rw [pushVec_eq_continuousLinearMapAt i X (hB2_tgt i hy),
            ContinuousLinearEquiv.symm_apply_apply,
            (trivializationAt E (TangentSpace I) i).symmL_continuousLinearMapAt
              (eucChartInv_mem_baseSet i (hB2_tgt i hy)),
            ← pushVec_eq_continuousLinearMapAt i X (hB2_tgt i hy)] at h1
          exact ((le_inv_mul_iff₀ h1m_pos).mpr (h1.trans (hX1 _))).trans_eq (mul_one _)
        dsimp only [G]
        rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (χ i).nonneg, Real.norm_eq_abs,
          abs_of_nonneg (by linarith [(hdens i y hy).1])]
        calc (χ i) y * (eucDensity I i y * ‖pushVec (I := I) i X y‖)
            ≤ 1 * ((1 + η) * (1 - η)⁻¹) := mul_le_mul (χ i).le_one
              (mul_le_mul (hdens i y hy).2 hpv (norm_nonneg _) (by linarith))
              (mul_nonneg (by linarith [(hdens i y hy).1]) (norm_nonneg _)) zero_le_one
          _ = (1 + η) / (1 - η) := by rw [one_mul, div_eq_mul_inv]
      · have hy' : y ∉ tsupport (χ i) := fun h ↦ hy
          (closedBall_subset_ball (by dsimp [χ]; linarith [hr_pos i]) ((χ i).tsupport_eq ▸ h))
        rw [show G i y = 0 by simp [G, image_eq_zero_of_notMem_tsupport hy'], norm_zero]
        positivity
    have hdivG_cont (i : M) : Continuous (divEuc (G i)) :=
      continuous_finsetSum Finset.univ fun j _ ↦
        (((EuclideanSpace.proj j).contDiff.comp (hG_diff i)).continuous_fderiv
          (by simp)).clm_apply continuous_const
    have hdivG_cs (i : M) : HasCompactSupport (divEuc (G i)) := by
      refine HasCompactSupport.intro (isCompact_closedBall (eucCenter I i) (7 / 4 * r i))
        fun y hy ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      have h0 : (fun y' ↦ G i y' j) =ᶠ[𝓝 y] 0 :=
        Filter.eventually_of_mem (isClosed_closedBall.isOpen_compl.mem_nhds hy) fun y' hy' ↦ by
          have hy'' : y' ∉ tsupport (G i) := fun h ↦ hy'
            (((tsupport_smul_subset_left _ _).trans (χ i).tsupport_eq.subset) h)
          change (G i y').ofLp j = 0
          rw [image_eq_zero_of_notMem_tsupport hy'']; rfl
      rw [h0.fderiv_eq]; simp
    have hpart_int {i : M} (hi : i ∈ s) :
        ∫ x, φ_part i k x * divergence I X x ∂vol =
          ∫ z, (b k).normed volume z * (∫ y, divEuc (G i) y * u i (y - z) ∂volume) ∂volume := by
      let B54 := ball (eucCenter I i) (5 / 4 * r i)
      have hB54_tgt : B54 ⊆ eucTarget I i :=
        (ball_subset_ball (by linarith [hr_pos i])).trans (hB2_tgt i)
      rw [integral_eq_setIntegral_euc i isOpen_ball hB54_tgt
        ((Function.support_mul_subset_left _ _).trans
          ((subset_tsupport _).trans (hφ_part_spec i k hi).1))]
      have hset_eq : (∫ y in B54, eucDensity I i y •
            (φ_part i k (eucChartInv I i y) * divergence I X (eucChartInv I i y)) ∂volume) =
          ∫ y, divEuc (G i) y * w i k y ∂volume := by
        have hcomp0 : ∀ y ∉ B54, divEuc (G i) y * w i k y = 0 := fun y hy ↦ by
          rw [image_eq_zero_of_notMem_tsupport fun h ↦ hy (hw_tsupp hi k h), mul_zero]
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcomp0]
        refine setIntegral_congr_fun measurableSet_ball fun y hy ↦ ?_
        have hG_loc : G i =ᶠ[𝓝 y] fun y' ↦ eucDensity I i y' • pushVec (I := I) i X y' := by
          filter_upwards [isOpen_ball.mem_nhds (ball_subset_ball
            (by linarith [hr_pos i] : 5 / 4 * r i ≤ 3 / 2 * r i) hy)] with y' hy'
          dsimp only [G]
          rw [(χ i).one_of_mem_closedBall (ball_subset_closedBall hy'), one_smul]
        rw [smul_eq_mul, (hφ_part_spec i k hi).2 y (hB54_tgt hy), ← mul_assoc,
          mul_comm (eucDensity I i y), mul_assoc,
          eucDensity_mul_divergence i hX (hB54_tgt hy) hG_loc, mul_comm]
      rw [hset_eq]
      exact integral_mul_convolution_eq_integral_mul_integral_comp_sub (s := univ)
        (hdivG_cont i) (hdivG_cs i) (b k).integrable_normed (b k).hasCompactSupport_normed
        ((hu_int i).locallyIntegrable.locallyIntegrableOn univ) fun _ _ _ _ ↦ mem_univ _
    have hslice_int (i : M) : Integrable (fun z ↦ (b k).normed volume z *
        (∫ y, divEuc (G i) y * u i (y - z) ∂volume)) volume :=
      ((b k).continuous_normed.mul (((hdivG_cs i).continuous_convolution_left (lsmul ℝ ℝ)
        (hdivG_cont i) (hu_int i).comp_neg.locallyIntegrable).congr fun z ↦ by
        simp only [convolution_lsmul, smul_eq_mul, neg_sub])).integrable_of_hasCompactSupport
        (b k).hasCompactSupport_normed.mul_right
    have hsum_phi : ∫ x, φ k x * divergence I X x ∂vol =
        ∫ z, (b k).normed volume z *
          (∑ i ∈ s, ∫ y, divEuc (G i) y * u i (y - z) ∂volume) ∂volume := by
      have hdiv_int : Integrable (divergence I X) vol := by
        have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
        have : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
          IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
        exact integrable_divergence (hX.of_le (by simp)) (HasCompactSupport.of_compactSpace _)
      rw [integral_congr_ae (.of_forall fun x ↦ show φ k x * divergence I X x =
          ∑ i ∈ s, φ_part i k x * divergence I X x by simp [φ, Finset.sum_mul]),
        integral_finsetSum s fun i _ ↦ by
          obtain ⟨C_i, hC_i⟩ := (hφ_part_sm i k).continuous.norm.bddAbove_range_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
          exact hdiv_int.bdd_mul (hφ_part_sm i k).continuous.aestronglyMeasurable
            (.of_forall fun x ↦ hC_i (mem_range_self x))]
      trans ∑ i ∈ s, ∫ z, (b k).normed volume z *
          (∫ y, divEuc (G i) y * u i (y - z) ∂volume) ∂volume
      · exact Finset.sum_congr rfl fun i hi ↦ hpart_int hi
      · rw [← integral_finsetSum s fun i _ ↦ hslice_int i]
        exact integral_congr_ae (.of_forall fun z ↦ by dsimp only; rw [Finset.mul_sum])
    have hz_bound {z : EucModel E} (hz : z ∈ ball (0 : EucModel E) r₀) :
        (∑ i ∈ s, ∫ y, divEuc (G i) y * u i (y - z) ∂volume) ≤
          ((1 + η) ^ 2 / (1 - η) ^ 2) * V + err z := by
      let Wz (i : M) (y' : EucModel E) : EucModel E :=
        χ' i y' • ((eucDensity I i y')⁻¹ • G i (y' + z))
      let Yz (i : M) : (x : M) → TangentSpace I x := pullVec (I := I) i (Wz i)
      have hYz_sm (i : M) :
          ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, Yz i x⟩ : TangentBundle I M)) :=
        contMDiff_pullVec i (contDiff_bump_smul (χ' i) isOpen_ball
            (closedBall_subset_ball (by dsimp [χ']; linarith [hr_pos i]))
            ((((contDiffOn_eucDensity i).mono (hB2_tgt i)).inv fun y' hy' ↦ by
              linarith [(hdens i y' hy').1]).smul
              (((hG_diff i).comp (contDiff_id.add contDiff_const)).contDiffOn)))
          (χ' i).hasCompactSupport.smul_right
          (((tsupport_smul_subset_left _ _).trans (χ' i).tsupport_eq.subset).trans
            ((closedBall_subset_ball (by dsimp [χ']; linarith [hr_pos i])).trans (hB2_tgt i)))
      have hi_pull {i : M} (hi : i ∈ s) :
          (∫ y, divEuc (G i) y * u i (y - z) ∂volume) =
            ∫ x, (ρ i x * f x) * divergence I (Yz i) x ∂vol := by
        have hshift : (∫ y, divEuc (G i) y * u i (y - z) ∂volume) =
            ∫ y', divEuc (G i) (y' + z) * u i y' ∂volume := by
          simpa only [add_sub_cancel_right] using (integral_add_right_eq_self (μ := volume)
            (fun y ↦ divEuc (G i) y * u i (y - z)) z).symm
        have hBr_tgt : ball (eucCenter I i) (r i) ⊆ eucTarget I i :=
          (ball_subset_ball (by linarith [hr_pos i])).trans (hB2_tgt i)
        rw [hshift, integral_eq_setIntegral_euc i isOpen_ball hBr_tgt
            ((Function.support_mul_subset_left _ _).trans
              ((Function.support_mul_subset_left _ _).trans ((subset_tsupport _).trans (hρU i)))),
          ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball (eucCenter I i) (r i))
            fun y' hy' ↦ by
              rw [image_eq_zero_of_notMem_tsupport fun h ↦ hy' (hKi_sub i (hu_tsupp i h)),
                mul_zero]]
        refine setIntegral_congr_fun measurableSet_ball fun y' hy' ↦ ?_
        have hy'B2 : y' ∈ B2 i := ball_subset_ball (by linarith [hr_pos i]) hy'
        have hloc : (fun y'' ↦ G i (y'' + z)) =ᶠ[𝓝 y']
            fun y'' ↦ eucDensity I i y'' • pushVec (I := I) i (Yz i) y'' := by
          filter_upwards [isOpen_ball.mem_nhds hy'] with y'' hy''
          have hy''B2 : y'' ∈ B2 i := ball_subset_ball (by linarith [hr_pos i]) hy''
          rw [pushVec_pullVec i (Wz i) (hB2_tgt i hy''B2)]; dsimp only [Wz]
          rw [(χ' i).one_of_mem_closedBall (ball_subset_closedBall
              (ball_subset_ball (by dsimp [χ']; linarith [hr_pos i]) hy'')),
            one_smul, smul_smul, mul_inv_cancel₀ (by linarith [(hdens i y'' hy''B2).1]), one_smul]
        rw [smul_eq_mul, ← mul_assoc, mul_comm (eucDensity I i y'), mul_assoc,
          eucDensity_mul_divergence i (hYz_sm i) (hBr_tgt hy') hloc,
          divEuc_comp_add_right (hG_diff i),
          show u i y' = ρ i (eucChartInv I i y') * f (eucChartInv I i y') from
            indicator_of_mem hy'B2 _, mul_comm]
      let Yglob : (x : M) → TangentSpace I x := fun x ↦ ∑ i ∈ s, ρ i x • Yz i x
      have hYglob_sm : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, Yglob x⟩ : TangentBundle I M)) :=
        ContMDiff.sum_section fun i _ ↦ (ρ i).contMDiff.smul_section (hYz_sm i)
      have hYglob_norm (x : M) : ‖Yglob x‖ ≤ (1 + η) ^ 2 / (1 - η) ^ 2 := by
        refine (norm_sum_le s _).trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
          (by rw [← Finset.sum_mul, hsum_s x, one_mul]))
        by_cases hρx : ρ i x = 0
        · simp [hρx]
        · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (ρ.nonneg i x)]
          refine mul_le_mul_of_nonneg_left ?_ (ρ.nonneg i x)
          have hxU : x ∈ U i := hρU i (subset_tsupport _ hρx)
          have hy'B2 : eucChart I i x ∈ B2 i := ball_subset_ball (by linarith [hr_pos i]) hxU.2
          rw [show Yz i x = pullVec (I := I) i (Wz i) x from rfl,
            pullVec_of_mem_source i (Wz i) hxU.1]
          have hn2 := (hnorm i (eucChart I i x) hy'B2 (Wz i (eucChart I i x))).2
          rw [eucChartInv_eucChart i hxU.1] at hn2
          refine hn2.trans ?_; dsimp only [Wz]
          rw [(χ' i).one_of_mem_closedBall (ball_subset_closedBall
              (ball_subset_ball (by dsimp [χ']; linarith [hr_pos i]) hxU.2)),
            one_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg
              (by linarith [(hdens i _ hy'B2).1])]
          calc (1 + η) * ((eucDensity I i (eucChart I i x))⁻¹ * ‖G i (eucChart I i x + z)‖)
              ≤ (1 + η) * ((1 - η)⁻¹ * ((1 + η) / (1 - η))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul (inv_anti₀ h1m_pos (hdens i _ hy'B2).1)
                  (hG_norm i _) (norm_nonneg _) (by positivity)) (by positivity)
            _ = (1 + η) ^ 2 / (1 - η) ^ 2 := by
                rw [div_eq_mul_inv, div_eq_mul_inv, sq, sq, mul_inv]; ring
      have hYglob_int_le :
          ∫ x, f x * divergence I Yglob x ∂vol ≤ ((1 + η) ^ 2 / (1 - η) ^ 2) * V := by
        have hbd := ofReal_abs_integral_le_ofReal_mul_totalVariation (f := f)
          Yglob hYglob_sm (HasCompactSupport.of_compactSpace _) hYglob_norm
        rw [← hV_ofReal, ← ENNReal.ofReal_mul (by positivity)] at hbd
        exact (le_abs_self _).trans ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hbd)
      have hgrad_term (i : M) (z' : EucModel E) :
          (∫ x, f x * mvfderiv I (ρ i) x
              (pullVec (I := I) i
                (fun y' ↦ χ' i y' • ((eucDensity I i y')⁻¹ • G i (y' + z'))) x) ∂vol) =
            ∑ j : Fin (Module.finrank ℝ E), ∫ y, F_ij i j (y - z') * G i y j ∂volume := by
        let Pz' := pullVec (I := I) i
          (fun y' ↦ χ' i y' • ((eucDensity I i y')⁻¹ • G i (y' + z')))
        have hsupp : Function.support (fun x ↦ f x * mvfderiv I (ρ i) x (Pz' x)) ⊆
            (extChartAt I i).source ∩ eucChart I i ⁻¹' B2 i := fun x hx ↦ by
          by_contra hxB; apply hx
          have h0 : ρ i =ᶠ[𝓝 x] 0 := Filter.eventually_of_mem
            ((isClosed_tsupport (ρ i)).isOpen_compl.mem_nhds fun h ↦ hxB
              ⟨(hρU i h).1, ball_subset_ball (by linarith [hr_pos i]) (hρU i h).2⟩)
            fun x' hx' ↦ image_eq_zero_of_notMem_tsupport hx'
          change f x * mvfderiv I (ρ i) x (Pz' x) = 0; rw [h0.mvfderiv_eq]; simp
        rw [integral_eq_setIntegral_euc i isOpen_ball (hB2_tgt i) hsupp]
        have hpt_B2 : EqOn (fun y' ↦ eucDensity I i y' • (f (eucChartInv I i y') *
              mvfderiv I (ρ i) (eucChartInv I i y') (Pz' (eucChartInv I i y'))))
            (fun y' ↦ ∑ j : Fin (Module.finrank ℝ E), F_ij i j y' * G i (y' + z') j) (B2 i) := by
          intro y' hy'
          have hx_s := (extChartAt I i).map_target (hB2_tgt i hy')
          have hy'_eq := eucChart_eucChartInv i (hB2_tgt i hy')
          have hPz' : Pz' (eucChartInv I i y') = (eucDensity I i y')⁻¹ •
              ∑ j : Fin (Module.finrank ℝ E), (G i (y' + z') j) • Z i j (eucChartInv I i y') := by
            have hx_s' : eucChartInv I i y' ∈ (extChartAt I i).source := hx_s
            dsimp only [Pz', Z]; rw [pullVec_of_mem_source i _ hx_s', hy'_eq]
            simp_rw [pullVec_of_mem_source i _ hx_s', hy'_eq]
            have hexp : G i (y' + z') =
                ∑ j, (G i (y' + z') j) • EuclideanSpace.single j (1 : ℝ) := by
              ext m; simp [Pi.single_apply]
            have hχ1 : (χ' i y' • ((eucDensity I i y')⁻¹ • G i (y' + z'))) =
                (eucDensity I i y')⁻¹ • ∑ j, (G i (y' + z') j) •
                  (χ' i y' • EuclideanSpace.single j (1 : ℝ)) := by
              conv_lhs => rw [hexp, Finset.smul_sum, Finset.smul_sum]
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [smul_comm (χ' i y'), smul_comm (χ' i y'), smul_comm ((eucDensity I i y')⁻¹)]
            rw [hχ1]; simp only [map_smul, map_sum]
          change eucDensity I i y' • (f (eucChartInv I i y') *
            mvfderiv I (ρ i) (eucChartInv I i y') (Pz' (eucChartInv I i y'))) = _
          rw [hPz', smul_eq_mul, map_smul, smul_eq_mul, map_sum]
          simp only [map_smul, smul_eq_mul]
          rw [mul_left_comm (f _), ← mul_assoc (eucDensity I i y'),
            mul_inv_cancel₀ (by linarith [(hdens i y' hy').1]), one_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [F_ij, indicator_of_mem hy']; ring
        have hint_sum (j : Fin (Module.finrank ℝ E)) :
            Integrable (fun y' ↦ F_ij i j y' * G i (y' + z') j) volume := by
          have hcm : AEStronglyMeasurable (fun y' ↦ G i (y' + z') j) volume :=
            ((EuclideanSpace.proj j).continuous.comp ((hG_diff i).continuous.comp
              (continuous_id.add continuous_const))).aestronglyMeasurable
          simpa only [mul_comm (F_ij i j _)] using (hF_int i j).bdd_mul hcm
            (.of_forall fun y' ↦ (PiLp.norm_apply_le (G i (y' + z')) j).trans
              (hG_norm i (y' + z')))
        rw [setIntegral_congr_fun measurableSet_ball hpt_B2,
          setIntegral_eq_integral_of_forall_compl_eq_zero fun y' hy' ↦
            Finset.sum_eq_zero fun j _ ↦ by
              have hy'B : y' ∉ B2 i := hy'
              simp only [F_ij, indicator_of_notMem hy'B, zero_mul],
          integral_finsetSum Finset.univ fun j _ ↦ hint_sum j]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simpa only [add_sub_cancel_right] using
          integral_add_right_eq_self (μ := volume) (fun y ↦ F_ij i j (y - z') * G i y j) z'
      have hgrad_zero :
          (∑ i ∈ s, ∑ j : Fin (Module.finrank ℝ E), ∫ y, F_ij i j y * G i y j ∂volume) = 0 := by
        have h0_eq :
            (∑ i ∈ s, ∑ j : Fin (Module.finrank ℝ E), ∫ y, F_ij i j y * G i y j ∂volume) =
            ∑ i ∈ s, ∫ x, f x * mvfderiv I (ρ i) x (X x) ∂vol := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hz0 := (hgrad_term i 0).symm; simp only [sub_zero, add_zero] at hz0
          rw [hz0]; refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only
          by_cases hx : x ∈ tsupport (ρ i)
          · have hxU : x ∈ U i := hρU i hx
            have hy'B2 : eucChart I i x ∈ B2 i := ball_subset_ball (by linarith [hr_pos i]) hxU.2
            have hP0 : pullVec (I := I) i
                (fun y' ↦ χ' i y' • ((eucDensity I i y')⁻¹ • G i y')) x = X x := by
              rw [pullVec_of_mem_source i _ hxU.1]; dsimp only [G]
              rw [(χ' i).one_of_mem_closedBall (ball_subset_closedBall
                  (ball_subset_ball (by dsimp [χ']; linarith [hr_pos i]) hxU.2)),
                (χ i).one_of_mem_closedBall (ball_subset_closedBall
                  (ball_subset_ball (by dsimp [χ]; linarith [hr_pos i]) hxU.2)),
                one_smul, one_smul, smul_smul,
                inv_mul_cancel₀ (by linarith [(hdens i _ hy'B2).1]), one_smul,
                pushVec_eq_continuousLinearMapAt i X (hB2_tgt i hy'B2),
                eucChartInv_eucChart i hxU.1, ContinuousLinearEquiv.symm_apply_apply,
                (trivializationAt E (TangentSpace I) i).symmL_continuousLinearMapAt
                  (by simpa only [TangentBundle.trivializationAt_baseSet,
                    ← extChartAt_source (I := I)] using hxU.1)]
            rw [hP0]
          · have h0 : ρ i =ᶠ[𝓝 x] 0 := Filter.eventually_of_mem
              ((isClosed_tsupport (ρ i)).isOpen_compl.mem_nhds hx)
              fun x' hx' ↦ image_eq_zero_of_notMem_tsupport hx'
            rw [h0.mvfderiv_eq]; simp
        rw [h0_eq, ← integral_finsetSum s fun i _ ↦ integrable_mul_mvfderiv_compact (I := I)
          hf.integrable ((ρ i).contMDiff.of_le (by simp)) hX]
        refine integral_eq_zero_of_ae (.of_forall fun x ↦ ?_); dsimp only
        rw [← Finset.mul_sum, show (∑ i ∈ s, mvfderiv I (ρ i) x (X x)) =
          mvfderiv I (fun y ↦ ∑ i ∈ s, ρ i y) x (X x) by
          rw [mvfderiv_fun_sum fun i _ ↦ ((ρ i).contMDiff x).mdifferentiableAt (by simp),
            sum_apply], show (fun y ↦ ∑ i ∈ s, ρ i y) = fun _ ↦ (1 : ℝ) from funext hsum_s,
          mvfderiv_const]
        simp
      have hleibniz : (∑ i ∈ s, ∫ x, (ρ i x * f x) * divergence I (Yz i) x ∂vol) =
          (∫ x, f x * divergence I Yglob x ∂vol) -
            ∑ i ∈ s, ∑ j : Fin (Module.finrank ℝ E),
              ∫ y, F_ij i j (y - z) * G i y j ∂volume := by
        have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
        rw [integral_congr_ae (.of_forall fun x ↦ by
            change f x * divergence I Yglob x = ∑ i ∈ s, f x * divergence I (⇑(ρ i) • Yz i) x
            rw [← Finset.mul_sum]; congr 1
            exact divergence_finsetSum I s (fun i y ↦ ρ i y • Yz i y) x fun i _ ↦
              (((ρ i).contMDiff.smul_section (hYz_sm i) x).mdifferentiableAt (by simp))),
          integral_finsetSum s fun i _ ↦ integrable_mul_divergence_compact (I := I)
            hf.integrable ((ρ i).contMDiff.smul_section (hYz_sm i)), ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← hgrad_term i z]
        have h1_int := integrable_mul_divergence_compact (I := I)
          hf.integrable ((ρ i).contMDiff.smul_section (hYz_sm i))
        have hpt_leib (x : M) : (ρ i x * f x) * divergence I (Yz i) x =
            f x * divergence I (⇑(ρ i) • Yz i) x - f x * mvfderiv I (ρ i) x (Yz i x) := by
          rw [divergence_smul_function I (ρ i) (Yz i) x
            (((ρ i).contMDiff x).mdifferentiableAt (by simp))
            (((hYz_sm i) x).mdifferentiableAt (by simp))]; ring
        have h3_int : Integrable (fun x ↦ f x * mvfderiv I (ρ i) x (Yz i x)) vol :=
          integrable_mul_mvfderiv_compact (I := I) hf.integrable
            ((ρ i).contMDiff.of_le (by simp)) (hYz_sm i)
        rw [← integral_sub h1_int h3_int]; exact integral_congr_ae (.of_forall hpt_leib)
      have herr_est : |∑ i ∈ s, ∑ j : Fin (Module.finrank ℝ E),
          ∫ y, F_ij i j (y - z) * G i y j ∂volume| ≤ err z := by
        rw [← sub_zero (∑ i ∈ s, _), ← hgrad_zero, ← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        dsimp only [err]; rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        have hGj_bd (y : EucModel E) : ‖G i y j‖ ≤ 2 :=
          ((PiLp.norm_apply_le (G i y) j).trans (hG_norm i y)).trans
            ((div_le_iff₀ h1m_pos).mpr (by linarith))
        have hGj_m : AEStronglyMeasurable (fun y ↦ G i y j) volume :=
          ((EuclideanSpace.proj j).continuous.comp (hG_diff i).continuous).aestronglyMeasurable
        have hint1 : Integrable (fun y ↦ F_ij i j (y - z) * G i y j) volume := by
          simpa only [mul_comm (F_ij i j _)] using
            ((hF_int i j).comp_sub_right z).bdd_mul hGj_m (.of_forall hGj_bd)
        have hint2 : Integrable (fun y ↦ F_ij i j y * G i y j) volume := by
          simpa only [mul_comm (F_ij i j _)] using (hF_int i j).bdd_mul hGj_m (.of_forall hGj_bd)
        rw [← integral_sub hint1 hint2]
        refine abs_integral_le_integral_abs.trans ((integral_mono (hint1.sub hint2).abs
          ((((hF_int i j).comp_sub_right z).sub (hF_int i j)).abs.const_mul 2) fun y ↦ ?_).trans_eq
          (integral_const_mul 2 _))
        simp only [Pi.sub_apply]; rw [← sub_mul, abs_mul, mul_comm 2]
        exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hGj_bd y) (abs_nonneg _)
      calc (∑ i ∈ s, ∫ y, divEuc (G i) y * u i (y - z) ∂volume)
          = ∑ i ∈ s, ∫ x, (ρ i x * f x) * divergence I (Yz i) x ∂vol :=
            Finset.sum_congr rfl fun i hi ↦ hi_pull hi
        _ = (∫ x, f x * divergence I Yglob x ∂vol) -
              ∑ i ∈ s, ∑ j, ∫ y, F_ij i j (y - z) * G i y j ∂volume := hleibniz
        _ ≤ ((1 + η) ^ 2 / (1 - η) ^ 2) * V + err z := by
            linarith [hYglob_int_le, neg_abs_le (∑ i ∈ s, ∑ j,
              ∫ y, F_ij i j (y - z) * G i y j ∂volume), herr_est]
    rw [hsum_phi]
    have herr_int_k : Integrable (fun z ↦ (b k).normed volume z * err z) volume :=
      ((b k).continuous_normed.mul herr_cont).integrable_of_hasCompactSupport
        (b k).hasCompactSupport_normed.mul_right
    have hconst_int_k : Integrable (fun z ↦ (b k).normed volume z *
        (((1 + η) ^ 2 / (1 - η) ^ 2) * V)) volume := (b k).integrable_normed.mul_const _
    refine (integral_mono ((integrable_finsetSum s fun i _ ↦ hslice_int i).congr
      (.of_forall fun z ↦ by dsimp; rw [Finset.mul_sum])) (hconst_int_k.add herr_int_k)
      fun z ↦ by
        by_cases hzb : (b k).normed volume z = 0
        · simp [hzb]
        · dsimp only [Pi.add_apply]; rw [← mul_add]
          exact mul_le_mul_of_nonneg_left (hz_bound (ball_subset_ball (hb_rOut k)
            ((b k).support_normed_eq (μ := volume) ▸ Function.mem_support.mpr hzb)))
            ((b k).nonneg_normed z)).trans ?_
    change (∫ z, (b k).normed volume z * (((1 + η) ^ 2 / (1 - η) ^ 2) * V) +
      (b k).normed volume z * err z ∂volume) ≤ _
    rw [integral_add hconst_int_k herr_int_k, integral_mul_const, (b k).integral_normed, one_mul]
  have hup_ev : ∀ᶠ k in atTop, (totalVariation I M (φ k)).toReal < V + ε / 2 := by
    filter_upwards [herr_lim.eventually (gt_mem_nhds (by positivity : 0 < ε / 4))] with k hk
    have hR_nn : 0 ≤ ((1 + η) ^ 2 / (1 - η) ^ 2) * V +
        ∫ z, (b k).normed volume z * err z ∂volume :=
      add_nonneg (by positivity) (integral_nonneg fun z ↦ mul_nonneg ((b k).nonneg_normed z)
        (mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          integral_nonneg fun _ ↦ abs_nonneg _)))
    have htv_le : totalVariation I M (φ k) ≤
        ENNReal.ofReal (((1 + η) ^ 2 / (1 - η) ^ 2) * V +
          ∫ z, (b k).normed volume z * err z ∂volume) := by
      rw [totalVariation_eq_iSup_of_compactSpace]
      exact iSup_le fun X ↦ iSup_le fun hX ↦ iSup_le fun hX1 ↦
        ENNReal.ofReal_le_ofReal (hpair_bound k X hX hX1)
    have htoReal_le := ENNReal.toReal_mono ENNReal.ofReal_ne_top htv_le
    rw [ENNReal.toReal_ofReal hR_nn] at htoReal_le; linarith
  obtain ⟨k, hkL1, hklow, hkup⟩ :=
    ((hL1.eventually (gt_mem_nhds (by positivity : 0 < ε / 2))).and (hlow_ev.and hup_ev)).exists
  have habs : |V - (totalVariation I M (φ k)).toReal| < ε / 2 :=
    abs_lt.mpr ⟨by linarith, by linarith⟩
  exact ⟨φ k, hφ_sm k, by linarith⟩

/-- **Sequential strict `C^∞` approximation in `BV(M)`**: every `f ∈ BV(M)` is the limit of a
sequence `φ : ℕ → M → ℝ` of `C^∞` functions both in `L¹(M)` and in `totalVariation`. -/
theorem exists_contMDiff_seq_tendsto_memBV {f : M → ℝ} (hf : MemBV I M f) :
    ∃ φ : ℕ → M → ℝ, (∀ k, ContMDiff I 𝓘(ℝ) ∞ (φ k)) ∧
      Tendsto (fun k ↦ ∫ x, |f x - φ k x| ∂riemannianVolume I M) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ totalVariation I M (φ k)) atTop (𝓝 (totalVariation I M f)) := by
  choose φ hφ_sm hφ_err using fun k : ℕ ↦
    exists_contMDiff_approx_memBV hf (show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity)
  have h1_lim : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hL1 : Tendsto (fun k ↦ ∫ x, |f x - φ k x| ∂riemannianVolume I M) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1_lim
      (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) fun k ↦
        (le_add_of_nonneg_right (abs_nonneg _)).trans (hφ_err k).le
  have hTV_real : Tendsto (fun k ↦ (totalVariation I M (φ k)).toReal) atTop
      (𝓝 (totalVariation I M f).toReal) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1_lim
      (fun _ ↦ dist_nonneg) fun k ↦ ?_
    rw [Real.dist_eq, abs_sub_comm]
    exact (le_add_of_nonneg_left (integral_nonneg fun _ ↦ abs_nonneg _)).trans (hφ_err k).le
  have hTV : Tendsto (fun k ↦ totalVariation I M (φ k)) atTop (𝓝 (totalVariation I M f)) := by
    have hlim := (ENNReal.continuous_ofReal.tendsto _).comp hTV_real
    rw [ENNReal.ofReal_toReal hf.totalVariation_lt_top.ne] at hlim
    exact hlim.congr fun k ↦ ENNReal.ofReal_toReal
      (memBV_of_contMDiff ((hφ_sm k).of_le (by simp))).totalVariation_lt_top.ne
  exact ⟨φ, hφ_sm, hL1, hTV⟩

private lemma totalVariation_abs_le_of_contMDiff {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) :
    totalVariation I M (fun x ↦ |φ x|) ≤ totalVariation I M φ := by
  have := I.locallyCompactSpace; have := ChartedSpace.locallyCompactSpace H M
  let vol := riemannianVolume I M
  let δ (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
  let s (j : ℕ) (t : ℝ) : ℝ := Real.sqrt (t ^ 2 + δ j ^ 2)
  let ψ (j : ℕ) : M → ℝ := s j ∘ φ
  have hs_diff (j : ℕ) : ContDiff ℝ ∞ (s j) :=
    ((contDiff_id.pow 2).add contDiff_const).sqrt fun t ↦ by positivity
  have hs_deriv_le (j : ℕ) (t : ℝ) : |deriv (s j) t| ≤ 1 := by
    have hp : 0 < t ^ 2 + δ j ^ 2 := by positivity
    have hd := (((hasDerivAt_id' t).fun_pow 2).add_const (δ j ^ 2)).sqrt hp.ne'
    have hdv : (↑(2 : ℕ) * t ^ (2 - 1) * 1 / (2 * Real.sqrt (t ^ 2 + δ j ^ 2))) =
        t / Real.sqrt (t ^ 2 + δ j ^ 2) := by norm_num; ring
    rw [show s j = fun y : ℝ ↦ Real.sqrt (y ^ 2 + δ j ^ 2) from rfl, hd.deriv, hdv,
      abs_div, abs_of_pos (Real.sqrt_pos.mpr hp)]
    exact div_le_one_of_le₀
      (Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))) (Real.sqrt_nonneg _)
  have hψ_sm (j : ℕ) : ContMDiff I 𝓘(ℝ) ∞ (ψ j) := (hs_diff j).contMDiff.comp hφ
  have hψ_tv (j : ℕ) : totalVariation I M (ψ j) ≤ totalVariation I M φ := by
    rw [totalVariation_eq_ofReal_integral_mgradient_of_contMDiff (hφ.of_le (by simp))]
    refine totalVariation_le_iff.mpr fun X hX hc hX1 ↦ ENNReal.ofReal_le_ofReal ?_
    have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
    have : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    rw [integral_mul_divergence_of_hasCompactSupport_right
      ((hψ_sm j).of_le (by simp)) (hX.of_le (by simp)) hc, ← integral_neg]
    refine integral_mono ((integrable_mul_mvfderiv_compact (I := I) (integrable_const (1 : ℝ))
        ((hψ_sm j).of_le (by simp)) hX).neg.congr
        (.of_forall fun x ↦ by dsimp only [Pi.neg_apply]; rw [one_mul]))
      (integrable_of_contMDiff_compact (I := I) (continuous_norm_mgradient (hφ.of_le (by simp))))
      fun x ↦ ?_
    dsimp only [ψ]
    rw [mvfderiv_scalar_comp ((hφ x).mdifferentiableAt (by simp))
      ((hs_diff j).differentiable (by simp) (φ x)), smul_apply, smul_eq_mul, ← inner_mgradient]
    calc -(deriv (s j) (φ x) * ⟪mgradient I φ x, X x⟫_ℝ)
        ≤ |deriv (s j) (φ x)| * |⟪mgradient I φ x, X x⟫_ℝ| :=
          (neg_le_abs _).trans_eq (abs_mul _ _)
      _ ≤ 1 * (‖mgradient I φ x‖ * 1) := mul_le_mul (hs_deriv_le j (φ x))
          ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hX1 x) (norm_nonneg _)))
          (abs_nonneg _) zero_le_one
      _ = ‖mgradient I φ x‖ := by ring
  have hψ_L1 : Tendsto (fun j ↦ ∫ x, abs (ψ j x - |φ x|) ∂vol) atTop (𝓝 0) := by
    have hδ_lim : Tendsto δ atTop (𝓝 0) :=
      (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [zero_mul] using hδ_lim.mul_const (vol.real univ))
      (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) fun j ↦ ?_
    refine (integral_mono (integrable_of_contMDiff_compact (I := I)
      ((hψ_sm j).continuous.sub hφ.continuous.abs).abs) (integrable_const (δ j)) fun x ↦ ?_).trans
      (by rw [integral_const, smul_eq_mul, mul_comm])
    have hlow' : |φ x| ≤ Real.sqrt (φ x ^ 2 + δ j ^ 2) :=
      Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    have hup : Real.sqrt (φ x ^ 2 + δ j ^ 2) ≤ |φ x| + δ j := Real.sqrt_le_iff.mpr
      ⟨by positivity, by
        have hax : 0 ≤ |φ x| := abs_nonneg (φ x)
        have hdj : 0 ≤ δ j := by positivity
        nlinarith [sq_abs (φ x)]⟩
    change abs (Real.sqrt (φ x ^ 2 + δ j ^ 2) - |φ x|) ≤ δ j
    rw [abs_of_nonneg (sub_nonneg.mpr hlow')]; linarith
  exact (totalVariation_le_liminf_of_tendsto_integral_abs
    (.of_forall fun j ↦ integrable_of_contMDiff_compact (I := I) (hψ_sm j).continuous)
    (integrable_of_contMDiff_compact (I := I) hφ.continuous.abs) hψ_L1).trans
    (liminf_le_of_frequently_le' (Frequently.of_forall hψ_tv))

/-- **Absolute-value contraction on `BV(M)`**: taking the pointwise absolute value of an
integrable function on a compact Riemannian manifold without boundary does not increase its
total variation. -/
theorem totalVariation_abs_le {f : M → ℝ} (hf : Integrable f (riemannianVolume I M)) :
    totalVariation I M (fun x ↦ |f x|) ≤ totalVariation I M f := by
  rcases eq_top_or_lt_top (totalVariation I M f) with htop | hlt
  · rw [htop]; exact le_top
  obtain ⟨φ, hφ_sm, hφ_L1, hφ_TV⟩ := exists_contMDiff_seq_tendsto_memBV (memBV_iff.mpr ⟨hf, hlt⟩)
  have hL1_abs :
      Tendsto (fun k ↦ ∫ x, abs (|φ k x| - |f x|) ∂riemannianVolume I M) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hφ_L1
      (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) fun k ↦ integral_mono
        ((integrable_of_contMDiff_compact (I := I) (hφ_sm k).continuous).abs.sub hf.abs).abs
        (hf.sub (integrable_of_contMDiff_compact (I := I) (hφ_sm k).continuous)).abs
        fun x ↦ by rw [abs_sub_comm (f x)]; exact abs_abs_sub_abs_le_abs_sub _ _
  calc totalVariation I M (fun x ↦ |f x|)
      ≤ liminf (fun k ↦ totalVariation I M (fun x ↦ |φ k x|)) atTop :=
        totalVariation_le_liminf_of_tendsto_integral_abs
          (.of_forall fun k ↦ (integrable_of_contMDiff_compact (I := I) (hφ_sm k).continuous).abs)
          hf.abs hL1_abs
    _ ≤ liminf (fun k ↦ totalVariation I M (φ k)) atTop :=
        liminf_le_liminf (.of_forall fun k ↦ totalVariation_abs_le_of_contMDiff (hφ_sm k))
    _ = totalVariation I M f := hφ_TV.liminf_eq

/-- If `f ∈ BV(M)`, then `|f| ∈ BV(M)`. -/
theorem MemBV.abs {f : M → ℝ} (hf : MemBV I M f) : MemBV I M (fun x ↦ |f x|) :=
  memBV_iff.mpr ⟨hf.integrable.abs,
    (totalVariation_abs_le hf.integrable).trans_lt hf.totalVariation_lt_top⟩

end SmoothApprox

/-! ### Concrete Non-Degenerate Realization on the Round `2`-Sphere -/

section SphereWitness

/-- Concrete strict `C^∞` approximation witness on the round `2`-sphere `S²` for the non-smooth
folded height function `q ↦ |⟪e₀, q⟫|`. -/
theorem exists_contMDiff_approx_sphereTwo_witness {ε : ℝ} (hε : 0 < ε) :
    let f : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ :=
      fun q ↦ |inner ℝ (EuclideanSpace.single 0 (1 : ℝ)) (q : EuclideanSpace ℝ (Fin 3))|
    ∃ φ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ,
      ContMDiff (𝓡 2) 𝓘(ℝ) ∞ φ ∧
      (∫ q, |f q - φ q| ∂riemannianVolume (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) +
        |(totalVariation (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) f).toReal -
          (totalVariation (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) φ).toReal| < ε :=
  exists_contMDiff_approx_memBV memBV_height_sphere_two.abs hε

end SphereWitness

end RiemannianBV
