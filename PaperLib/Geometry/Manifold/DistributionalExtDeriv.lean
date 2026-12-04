module

public import PaperLib.Analysis.Sobolev.ComplexW12.RadialTrunc
public import PaperLib.Geometry.Manifold.L2Forms

import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import TauCeti.Analysis.Sobolev.W1p.ChainRule
import TauCeti.Analysis.Sobolev.W1p.LevelSet
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Divergence
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Null
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame

/-!
# Chart Sobolev Calculus, Locality, and Radial Truncation for Distributional Exterior Derivatives

This module develops local-to-global chart Sobolev calculus for `HasDistributionalExtDeriv` on a
smooth (possibly noncompact) Lindelöf boundaryless Riemannian manifold `(M, g)`, and proves
locality, the `C¹` globally Lipschitz chain rule, unit-circle level-set orthogonality, and the
complex radial truncation identity `d(P u) = dP_u ∘ du`.

## Main declarations

* `TauCeti.Manifold.measurable_complexRadialTruncDeriv_apply`: joint Borel measurability of
  `(z, w) ↦ complexRadialTruncDeriv z w`.
* `TauCeti.Manifold.HasDistributionalExtDeriv.ae_eq_zero_of_eq_zero`: locality of the
  distributional exterior derivative (`du = 0` a.e. on `{u = 0}`).
* `TauCeti.Manifold.HasDistributionalExtDeriv.comp_contDiff`: chain rule for `C¹` globally
  Lipschitz maps `F : ℂ → ℂ` with `F 0 = 0`.
* `TauCeti.Manifold.HasDistributionalExtDeriv.radial_deriv_ae_eq_zero_on_unit_circle`: vanishing of
  the radial derivative `⟪u, du⟫_ℝ = 0` a.e. on `{‖u‖ = 1}`.
* `TauCeti.Manifold.HasDistributionalExtDeriv.radialTrunc`: distributional exterior derivative of
  the complex radial truncation `P(u) = (1 ∧ |u|) sgn(u)`.
-/

@[expose] public section

noncomputable section

open Bundle FiberBundle Filter _root_.MeasureTheory Riemannian.Tensor Set TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace Manifold NNReal Topology

namespace TauCeti.Manifold

/-- Joint Borel measurability of `(z, w) ↦ complexRadialTruncDeriv z w`. -/
theorem measurable_complexRadialTruncDeriv_apply :
    Measurable (fun p : ℂ × ℂ ↦ complexRadialTruncDeriv p.1 p.2) := by
  have heq : (fun p : ℂ × ℂ ↦ complexRadialTruncDeriv p.1 p.2) =
      fun p : ℂ × ℂ ↦ if ‖p.1‖ ≤ 1 then p.2
        else (‖p.1‖⁻¹ : ℝ) • (p.2 - ((‖p.1‖ ^ 2)⁻¹ : ℝ) • (⟪p.1, p.2⟫_ℝ • p.1)) := by
    funext p
    rw [complexRadialTruncDeriv_def]
    split_ifs <;> simp
  rw [heq]
  have hmeas_set : MeasurableSet {p : ℂ × ℂ | ‖p.1‖ ≤ 1} :=
    measurableSet_le (continuous_norm.comp continuous_fst).measurable measurable_const
  refine Measurable.ite hmeas_set continuous_snd.measurable ?_
  have h1 : Measurable (fun p : ℂ × ℂ ↦ ‖p.1‖⁻¹) :=
    (continuous_norm.comp continuous_fst).measurable.inv
  have h2 : Measurable (fun p : ℂ × ℂ ↦ (‖p.1‖ ^ 2)⁻¹) :=
    ((continuous_norm.comp continuous_fst).pow 2).measurable.inv
  have h3 : Measurable (fun p : ℂ × ℂ ↦ ⟪p.1, p.2⟫_ℝ) :=
    (continuous_fst.inner continuous_snd).measurable
  exact h1.smul (continuous_snd.measurable.sub (h2.smul (h3.smul continuous_fst.measurable)))

/-- Componentwise a.e. strong measurability into `EuclideanSpace ℂ (Fin n)`. -/
private lemma aestronglyMeasurable_toLp_fin {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {n : ℕ} {f : Fin n → α → ℂ} (hf : ∀ i, AEStronglyMeasurable (f i) μ) :
    AEStronglyMeasurable (fun x ↦ WithLp.toLp 2 (fun i ↦ f i x)) μ :=
  (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℂ)).comp_aestronglyMeasurable
    (aestronglyMeasurable_iff_aemeasurable.mpr
      (AEMeasurable.of_eval fun i ↦ (hf i).aemeasurable))

/-! ### Chart coordinate equivalence and Haar measure -/

section ChartCoords

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

variable (E) in
/-- Coordinate isomorphism `E ≃L[ℝ] EuclideanSpace ℝ (Fin d)` induced by `Module.finBasis ℝ E`. -/
private def chartEquivE : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
  (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv.trans
    (EuclideanSpace.equiv (Fin (Module.finrank ℝ E)) ℝ).symm

private lemma chartEquivE_finBasis (k : Fin (Module.finrank ℝ E)) :
    chartEquivE E (Module.finBasis ℝ E k) = EuclideanSpace.single k 1 := by
  ext j
  simp [chartEquivE, EuclideanSpace.single, Finsupp.single_apply, eq_comm]

variable (E) in
/-- Pushforward of `(Module.finBasis ℝ E).addHaar` along `chartEquivE E` onto `ℝᵈ`. -/
private def chartCoordMeasure : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
  Measure.map (chartEquivE E) (Module.finBasis ℝ E).addHaar

private lemma isAddHaarMeasure_chartCoordMeasure :
    (chartCoordMeasure E).IsAddHaarMeasure :=
  (chartEquivE E).toAddEquiv.isAddHaarMeasure_map (Module.finBasis ℝ E).addHaar
    (chartEquivE E).continuous (chartEquivE E).symm.continuous

end ChartCoords

/-! ### Chart Sobolev pullback and local-to-global assembly -/

section ChartSobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] [T2Space M] [LocallyCompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [LindelofSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- Every point `α : M` has a precompact open neighborhood `W` whose closure lies in
`(extChartAt I α).source`. -/
private lemma exists_precompact_chart_nhds (α : M) :
    ∃ W : Set M, IsOpen W ∧ α ∈ W ∧ IsCompact (closure W) ∧
      closure W ⊆ (extChartAt I α).source := by
  obtain ⟨K, hKc, hKint, hKsub⟩ :=
    exists_compact_subset (isOpen_extChartAt_source (I := I) α) (mem_extChartAt_source (I := I) α)
  refine ⟨interior K, isOpen_interior, hKint, ?_, ?_⟩
  · exact hKc.of_isClosed_subset isClosed_closure (closure_minimal interior_subset hKc.isClosed)
  · exact (closure_minimal interior_subset hKc.isClosed).trans hKsub

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [T2Space M] [LocallyCompactSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private lemma isOpen_extChartAt_image (α : M) {W : Set M} (hWopen : IsOpen W)
    (hWsub : W ⊆ (extChartAt I α).source) :
    IsOpen (extChartAt I α '' W) := by
  rw [(extChartAt I α).image_eq_target_inter_inv_preimage hWsub]
  exact (continuousOn_extChartAt_symm α).isOpen_inter_preimage
    (isOpen_extChartAt_target α) hWopen

/-- Open coordinate image `chartEquivE E '' (extChartAt I α '' W)` in `EuclideanSpace ℝ (Fin d)`. -/
private def chartOpen (α : M) {W : Set M} (hWopen : IsOpen W)
    (hWsub : W ⊆ (extChartAt I α).source) :
    Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
  ⟨chartEquivE E '' (extChartAt I α '' W),
    (chartEquivE E).toHomeomorph.isOpenMap _ (isOpen_extChartAt_image (I := I) α hWopen hWsub)⟩

omit [I.Boundaryless] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- A `1`-form `η` satisfying `IsLocallyIntegrableOneForm I η` evaluates to an integrable function
against `chartLocalFrame α k` on any compact subset `K ⊆ (extChartAt I α).source`. -/
private lemma integrableOn_apply_chartLocalFrame
    {η : (x : M) → TangentSpace I x →L[ℝ] ℂ} (hη : IsLocallyIntegrableOneForm I η)
    (α : M) (k : Fin (Module.finrank ℝ E)) {K : Set M} (hKc : IsCompact K)
    (hKsub : K ⊆ (extChartAt I α).source) :
    IntegrableOn (fun x ↦ η x (chartLocalFrame (I := I) α k x)) K (riemannianVolume I M) := by
  have hcover : ∀ x ∈ K, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      IntegrableOn (fun y ↦ η y (chartLocalFrame (I := I) α k y)) U (riemannianVolume I M) := by
    intro x hxK
    have hxbase : x ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
      rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I := I)]
      exact hKsub hxK
    obtain ⟨F, hF, hFeq⟩ :=
      (trivializationAt E (TangentSpace I) α).exists_contMDiff_eventuallyEq_localFrame
        (I := I) (Module.finBasis ℝ E) hxbase
    have hloc := hη.locallyIntegrable_apply (hF k)
    obtain ⟨V, hVnhds, hVint⟩ := hloc x
    obtain ⟨U, hUsub, hUopen, hxU⟩ := mem_nhds_iff.mp (Filter.inter_mem hVnhds (hFeq k))
    refine ⟨U, hUopen, hxU, (hVint.mono_set fun y hy ↦ (hUsub hy).1).congr_fun ?_
      hUopen.measurableSet⟩
    intro y hy
    change η y (F k y) = η y (chartLocalFrame (I := I) α k y)
    have hfy : F k y = chartLocalFrame (I := I) α k y := by
      simpa [chartLocalFrame_def] using (hUsub hy).2
    rw [hfy]
  choose U hUopen hxU hUint using fun x : K ↦ hcover x.1 x.2
  obtain ⟨s, hs⟩ := hKc.elim_finite_subcover (fun x : K ↦ U x) (fun x ↦ hUopen x)
    (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩)
  refine (integrableOn_finset_iUnion.mpr fun x _ ↦ hUint x).mono_set hs

/-- Smooth compactly supported test vector field `(φ ∘ T ∘ extChartAt / ρ) • e_k` on `M`
associated to a coordinate test function `φ ∈ 𝓓(Ω_W, ℝ)`. -/
private def chartTestField (α : M) {W : Set M} (hWopen : IsOpen W)
    (hWsub : W ⊆ (extChartAt I α).source) (k : Fin (Module.finrank ℝ E))
    (φ : 𝓓(chartOpen (I := I) α hWopen hWsub, ℝ)) (x : M) : TangentSpace I x := by
  classical
  exact if x ∈ (extChartAt I α).source then
    (φ (chartEquivE E (extChartAt I α x)) / chartVolumeDensity (I := I) α x) •
      chartLocalFrame (I := I) α k x
  else 0

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] [LocallyCompactSpace M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private lemma tsupport_chartTestField_subset (α : M) {W : Set M} (hWopen : IsOpen W)
    (hWsub : W ⊆ (extChartAt I α).source) (k : Fin (Module.finrank ℝ E))
    (φ : 𝓓(chartOpen (I := I) α hWopen hWsub, ℝ)) :
    let K : Set M :=
      (extChartAt I α).symm '' ((chartEquivE E).symm '' tsupport (φ : _ → ℝ))
    IsCompact K ∧ K ⊆ W ∧
      tsupport (α := E) (chartTestField (I := I) α hWopen hWsub k φ) ⊆ K := by
  intro K
  have hK1 : IsCompact ((chartEquivE E).symm '' tsupport (φ : _ → ℝ)) :=
    φ.hasCompactSupport.image (chartEquivE E).symm.continuous
  have hK1_sub : (chartEquivE E).symm '' tsupport (φ : _ → ℝ) ⊆ extChartAt I α '' W := by
    rintro z ⟨y, hy, rfl⟩
    obtain ⟨w, hw, hyw⟩ := φ.tsupport_subset hy
    have : (chartEquivE E).symm y = w := by rw [← hyw, ContinuousLinearEquiv.symm_apply_apply]
    rwa [this]
  have hK1_tgt : (chartEquivE E).symm '' tsupport (φ : _ → ℝ) ⊆ (extChartAt I α).target :=
    hK1_sub.trans ((image_mono hWsub).trans (extChartAt I α).image_source_eq_target.le)
  have hKc : IsCompact K :=
    hK1.image_of_continuousOn ((continuousOn_extChartAt_symm α).mono hK1_tgt)
  have hKW : K ⊆ W := by
    rintro x ⟨z, hz, rfl⟩
    obtain ⟨w, hwW, rfl⟩ := hK1_sub hz
    rwa [(extChartAt I α).left_inv (hWsub hwW)]
  refine ⟨hKc, hKW, closure_minimal (fun x hx ↦ ?_) hKc.isClosed⟩
  by_contra hxK
  apply hx
  change chartTestField (I := I) α hWopen hWsub k φ x = (0 : TangentSpace I x)
  unfold chartTestField
  split_ifs with hxs
  · have hnot : chartEquivE E (extChartAt I α x) ∉ tsupport (φ : _ → ℝ) := by
      intro hmem
      apply hxK
      refine ⟨extChartAt I α x, ⟨chartEquivE E (extChartAt I α x), hmem, ?_⟩, ?_⟩
      · exact (chartEquivE E).symm_apply_apply _
      · exact (extChartAt I α).left_inv hxs
    rw [image_eq_zero_of_notMem_tsupport hnot, zero_div, zero_smul]
  · rfl

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] [LocallyCompactSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private lemma contMDiff_chartTestField (α : M) {W : Set M} (hWopen : IsOpen W)
    (hWsub : W ⊆ (extChartAt I α).source) (k : Fin (Module.finrank ℝ E))
    (φ : 𝓓(chartOpen (I := I) α hWopen hWsub, ℝ)) :
    ContMDiff I I.tangent ∞ (T% (chartTestField (I := I) α hWopen hWsub k φ)) := by
  have ⟨hKc, hKW, htsupp⟩ := tsupport_chartTestField_subset (I := I) α hWopen hWsub k φ
  set K := (extChartAt I α).symm '' ((chartEquivE E).symm '' tsupport (φ : _ → ℝ))
  have hon : ContMDiffOn I I.tangent ∞
      (fun x ↦ TotalSpace.mk' E x
        ((φ (chartEquivE E (extChartAt I α x)) / chartVolumeDensity (I := I) α x) •
          chartLocalFrame (I := I) α k x)) (extChartAt I α).source := by
    have hφ_comp : ContMDiffOn I 𝓘(ℝ) ∞
        (fun x ↦ φ (chartEquivE E (extChartAt I α x))) (extChartAt I α).source := by
      refine (φ.contDiff.contMDiff.comp (chartEquivE E).contDiff.contMDiff).comp_contMDiffOn ?_
      rw [extChartAt_source]
      exact contMDiffOn_extChartAt
    have hρ : ContMDiffOn I 𝓘(ℝ) ∞ (chartVolumeDensity (I := I) α) (extChartAt I α).source := by
      have _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := by simp only [ENat.coe_top_add_one]; infer_instance
      have h1 := contMDiffOn_chartVolumeDensity (I := I) (n := (∞ : ℕ∞ω)) α
      rwa [TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I := I)] at h1
    have hdiv : ContMDiffOn I 𝓘(ℝ) ∞
        (fun x ↦ φ (chartEquivE E (extChartAt I α x)) / chartVolumeDensity (I := I) α x)
        (extChartAt I α).source :=
      hφ_comp.div₀ hρ fun x hx ↦ (chartVolumeDensity_pos (I := I) α (by
        rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I := I)]; exact hx)).ne'
    have hfr : ContMDiffOn I I.tangent ∞
        (fun x ↦ TotalSpace.mk' E x (chartLocalFrame (I := I) α k x)) (extChartAt I α).source := by
      have h1 := (trivializationAt E (TangentSpace I) α).contMDiffOn_localFrame_baseSet
        (I := I) (n := (∞ : ℕ∞ω)) (Module.finBasis ℝ E) k
      rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I := I)] at h1
      simpa only [chartLocalFrame_def] using h1
    exact hdiv.smul_section hfr
  intro x
  by_cases hxs : x ∈ (extChartAt I α).source
  · refine (hon.contMDiffAt ((isOpen_extChartAt_source α).mem_nhds hxs)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_extChartAt_source α).mem_nhds hxs] with y hy
    simp only [chartTestField, hy, ↓reduceIte]
  · have hxK : x ∉ K := fun h ↦ hxs (hWsub (hKW h))
    have hzero : ContMDiffAt I I.tangent ∞
        (fun y : M ↦ TotalSpace.mk' E y (0 : TangentSpace I y)) x :=
      (contMDiff_zeroSection (𝕜 := ℝ) (F := E) (E := TangentSpace I)).contMDiffAt
    refine hzero.congr_of_eventuallyEq ?_
    filter_upwards [hKc.isClosed.isOpen_compl.mem_nhds hxK] with y hy
    have h0 : chartTestField (I := I) α hWopen hWsub k φ y = (0 : TangentSpace I y) :=
      image_eq_zero_of_notMem_tsupport (α := E) fun h ↦ hy (htsupp h)
    simp [h0]

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] [LocallyCompactSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private lemma chartVolumeDensity_mul_divergence_chartTestField
    (α : M) {W : Set M} (hWopen : IsOpen W) (hWsub : W ⊆ (extChartAt I α).source)
    (k : Fin (Module.finrank ℝ E)) (φ : 𝓓(chartOpen (I := I) α hWopen hWsub, ℝ))
    {z : E} (hz : z ∈ (extChartAt I α).target) :
    chartVolumeDensity (I := I) α ((extChartAt I α).symm z) *
        divergence I (chartTestField (I := I) α hWopen hWsub k φ) ((extChartAt I α).symm z) =
      lineDeriv ℝ (φ : _ → ℝ) (chartEquivE E z) (EuclideanSpace.single k 1) := by
  let X := chartTestField (I := I) α hWopen hWsub k φ
  have hX := contMDiff_chartTestField (I := I) α hWopen hWsub k φ
  have hy : (extChartAt I α).symm z ∈ (extChartAt I α).source := (extChartAt I α).map_target hz
  have hy_base : (extChartAt I α).symm z ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I := I)]; exact hy
  rw [chartVolumeDensity_mul_divergence α hy_base ((hX _).mdifferentiableAt (by simp))]
  have hcoeff (j : Fin (Module.finrank ℝ E)) :
      (fun y ↦ chartVolumeDensity (I := I) α y *
        (trivializationAt E (TangentSpace I) α).localFrameCoeff I (Module.finBasis ℝ E) j y
          (X y)) =ᶠ[𝓝 ((extChartAt I α).symm z)]
        fun y ↦ if j = k then φ (chartEquivE E (extChartAt I α y)) else 0 := by
    filter_upwards [(isOpen_extChartAt_source α).mem_nhds hy] with y hy'
    have hy'b : y ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
      rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I := I)]; exact hy'
    have hρne : chartVolumeDensity (I := I) α y ≠ 0 := (chartVolumeDensity_pos (I := I) α hy'b).ne'
    simp only [X, chartTestField, hy', ↓reduceIte, map_smul, smul_eq_mul, chartLocalFrame_def,
      localFrameCoeff_localFrame (Module.finBasis ℝ E) hy'b j k]
    split_ifs with hjk
    · field_simp [hρne]
    · simp
  rw [Finset.sum_eq_single k]
  · rw [(hcoeff k).mvfderiv_eq]
    simp only [↓reduceIte]
    have hcomp_mdiff : MDifferentiableAt I 𝓘(ℝ)
        (fun y ↦ φ (chartEquivE E (extChartAt I α y))) ((extChartAt I α).symm z) := by
      have hon : ContMDiffOn I 𝓘(ℝ) ∞
          (fun y ↦ φ (chartEquivE E (extChartAt I α y))) (extChartAt I α).source := by
        refine (φ.contDiff.contMDiff.comp (chartEquivE E).contDiff.contMDiff).comp_contMDiffOn ?_
        rw [extChartAt_source]
        exact contMDiffOn_extChartAt
      exact (hon.contMDiffAt ((isOpen_extChartAt_source α).mem_nhds hy)).mdifferentiableAt (by simp)
    rw [mvfderiv_chartLocalFrame α (by rwa [← extChartAt_source (I := I)]) hcomp_mdiff,
      (extChartAt I α).right_inv hz]
    have hev : (fun y ↦ φ (chartEquivE E (extChartAt I α ((extChartAt I α).symm y)))) =ᶠ[𝓝 z]
        (φ ∘ chartEquivE E) := by
      filter_upwards [(isOpen_extChartAt_target α).mem_nhds hz] with y hy'
      change φ (chartEquivE E (extChartAt I α ((extChartAt I α).symm y))) = φ (chartEquivE E y)
      rw [(extChartAt I α).right_inv hy']
    rw [show (fun x ↦ φ (chartEquivE E (extChartAt I α x))) ∘ (extChartAt I α).symm =
        fun y ↦ φ (chartEquivE E (extChartAt I α ((extChartAt I α).symm y))) from rfl,
      hev.fderiv_eq]
    have hd := φ.contDiff.differentiable (by simp) (chartEquivE E z)
    have hf2 := hd.hasFDerivAt.comp z (chartEquivE E).hasFDerivAt
    rw [hf2.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      chartEquivE_finBasis, ← hd.lineDeriv_eq_fderiv]
  · intro j _ hjk
    rw [(hcoeff j).mvfderiv_eq]
    simp only [hjk, ↓reduceIte, mvfderiv_const]
    rfl
  · intro hk; exact (hk (Finset.mem_univ k)).elim

omit [T2Space M] [LocallyCompactSpace M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Pushforward of `IntegrableOn f W (riemannianVolume I M)` to `IntegrableOn` on `chartOpen`. -/
private lemma integrableOn_chart_pullback {F : Type*} [NormedAddCommGroup F]
    (α : M) {W : Set M} (hWopen : IsOpen W) (hWcompact : IsCompact (closure W))
    (hWclosure : closure W ⊆ (extChartAt I α).source) {f : M → F}
    (hf : IntegrableOn f W (riemannianVolume I M)) :
    IntegrableOn (fun y ↦ f ((extChartAt I α).symm ((chartEquivE E).symm y)))
      (chartOpen (I := I) α hWopen (subset_closure.trans hWclosure)) (chartCoordMeasure E) := by
  classical
  set Ω := chartOpen (I := I) α hWopen (subset_closure.trans hWclosure)
  have hWsub : W ⊆ (extChartAt I α).source := subset_closure.trans hWclosure
  by_cases hWne : W.Nonempty
  · have hKne : (closure W).Nonempty := hWne.closure
    have hρ_cont : ContinuousOn (chartVolumeDensity (I := I) α) (closure W) := by
      have _ : IsManifold I (0 + 1) M := by norm_num; infer_instance
      have _ : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
        IsContinuousRiemannianBundle.toIsContMDiffZero
      have h1 := (contMDiffOn_chartVolumeDensity (I := I) (n := 0) α).continuousOn
      rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I := I)] at h1
      exact h1.mono hWclosure
    obtain ⟨x₀, hx₀K, hx₀min⟩ := hWcompact.exists_isMinOn hKne hρ_cont
    have hm_pos : 0 < chartVolumeDensity (I := I) α x₀ :=
      chartVolumeDensity_pos (I := I) α (by
        rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I := I)]
        exact hWclosure hx₀K)
    set m := chartVolumeDensity (I := I) α x₀
    have hIm_open : IsOpen (extChartAt I α '' W) :=
      isOpen_extChartAt_image (I := I) α hWopen hWsub
    have hIm_tgt : extChartAt I α '' W ⊆ (extChartAt I α).target :=
      (image_mono hWsub).trans (extChartAt I α).image_source_eq_target.le
    have hfin_lint : ∫⁻ z in extChartAt I α '' W, ‖f ((extChartAt I α).symm z)‖ₑ
        ∂(Module.finBasis ℝ E).addHaar < (∞ : ℝ≥0∞) := by
      have hle := setLIntegral_comp_extChartAt_symm_le_mul_lintegral (I := I) α hIm_open hIm_tgt
        hm_pos (fun y hy ↦ by
          obtain ⟨x, hxW, rfl⟩ := hy
          rw [(extChartAt I α).left_inv (hWsub hxW)]
          exact hx₀min (subset_closure hxW))
        (W.indicator fun x ↦ ‖f x‖ₑ)
      have h1 : ∫⁻ y in extChartAt I α '' W, ‖f ((extChartAt I α).symm y)‖ₑ
          ∂(Module.finBasis ℝ E).addHaar =
          ∫⁻ y in extChartAt I α '' W, (W.indicator fun x ↦ ‖f x‖ₑ) ((extChartAt I α).symm y)
            ∂(Module.finBasis ℝ E).addHaar := by
        refine setLIntegral_congr_fun hIm_open.measurableSet fun y hy ↦ ?_
        obtain ⟨x, hxW, rfl⟩ := hy
        rw [(extChartAt I α).left_inv (hWsub hxW), indicator_of_mem hxW]
      rw [h1]
      refine lt_of_le_of_lt hle ?_
      rw [lintegral_indicator hWopen.measurableSet]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2
    let f₀ : M → F := hf.aestronglyMeasurable.mk f
    have hf₀_sm : StronglyMeasurable f₀ := hf.aestronglyMeasurable.stronglyMeasurable_mk
    have hfae : f =ᵐ[(riemannianVolume I M).restrict W] f₀ := hf.aestronglyMeasurable.ae_eq_mk
    let N : Set M := W ∩ {x : M | f x ≠ f₀ x}
    have hN_sub : N ⊆ (extChartAt I α).source := inter_subset_left.trans hWsub
    have hN_vol : riemannianVolume I M N = 0 := by
      have : ((riemannianVolume I M).restrict W) {x : M | f x ≠ f₀ x} = 0 := ae_iff.mp hfae
      rwa [Measure.restrict_apply' hWopen.measurableSet, inter_comm] at this
    have hN_haar : (Module.finBasis ℝ E).addHaar (extChartAt I α '' N) = 0 :=
      (riemannianVolume_eq_zero_iff_image_of_subset hN_sub (Module.finBasis ℝ E).addHaar).mp hN_vol
    have hT_me : MeasurableEmbedding (chartEquivE E) :=
      (chartEquivE E).toHomeomorph.measurableEmbedding
    have hT_pre : (chartEquivE E) ⁻¹' (Ω : Set _) = extChartAt I α '' W := by
      ext z; simp [Ω, chartOpen]
    have hT_preN : (chartEquivE E) ⁻¹' (chartEquivE E '' (extChartAt I α '' N)) =
        extChartAt I α '' N :=
      (chartEquivE E).injective.preimage_image _
    have hN_coord : chartCoordMeasure E (chartEquivE E '' (extChartAt I α '' N)) = 0 := by
      rw [chartCoordMeasure, hT_me.map_apply, hT_preN]
      exact hN_haar
    let g : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → M :=
      (Ω : Set _).piecewise (fun w ↦ (extChartAt I α).symm ((chartEquivE E).symm w)) (fun _ ↦ x₀)
    have hg_meas : Measurable g := by
      have hcont : ContinuousOn (fun w ↦ (extChartAt I α).symm ((chartEquivE E).symm w))
          (Ω : Set _) := by
        refine (continuousOn_extChartAt_symm α).comp (chartEquivE E).symm.continuous.continuousOn
          fun w hw ↦ ?_
        obtain ⟨z, hz, rfl⟩ := hw
        simpa only [ContinuousLinearEquiv.symm_apply_apply] using hIm_tgt hz
      exact hcont.measurable_piecewise continuous_const.continuousOn Ω.isOpen.measurableSet
    have hmeas_Ω : AEStronglyMeasurable
        (fun y ↦ f ((extChartAt I α).symm ((chartEquivE E).symm y)))
        ((chartCoordMeasure E).restrict Ω) := by
      refine ⟨f₀ ∘ g, hf₀_sm.comp_measurable hg_meas, ?_⟩
      change ∀ᵐ y ∂(chartCoordMeasure E).restrict (Ω : Set _),
        f ((extChartAt I α).symm ((chartEquivE E).symm y)) = f₀ (g y)
      rw [ae_restrict_iff' Ω.isOpen.measurableSet]
      have hnull : ∀ᵐ y ∂chartCoordMeasure E, y ∉ chartEquivE E '' (extChartAt I α '' N) :=
        compl_mem_ae_iff.mpr (by simpa only [compl_compl] using hN_coord)
      filter_upwards [hnull] with y hyN hyΩ
      simp only [g, Set.piecewise_eq_of_mem _ _ _ hyΩ]
      obtain ⟨z, ⟨x, hxW, rfl⟩, rfl⟩ := hyΩ
      have hxN : x ∉ N := fun h ↦ hyN ⟨extChartAt I α x, ⟨x, h, rfl⟩, rfl⟩
      have hfx : f x = f₀ x := by
        by_contra hne; exact hxN ⟨hxW, hne⟩
      simpa only [ContinuousLinearEquiv.symm_apply_apply, (extChartAt I α).left_inv (hWsub hxW)]
        using hfx
    refine ⟨hmeas_Ω, ?_⟩
    have hm' : AEMeasurable
        (fun y ↦ ‖f ((extChartAt I α).symm ((chartEquivE E).symm y))‖ₑ)
        (Measure.map (chartEquivE E)
          ((Module.finBasis ℝ E).addHaar.restrict (extChartAt I α '' W))) := by
      rw [← hT_pre, ← Measure.restrict_map hT_me.measurable Ω.isOpen.measurableSet]
      exact hmeas_Ω.eNorm
    rw [HasFiniteIntegral, chartCoordMeasure,
      Measure.restrict_map hT_me.measurable Ω.isOpen.measurableSet, hT_pre,
      lintegral_map' hm' hT_me.measurable.aemeasurable]
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hfin_lint
  · rw [Set.not_nonempty_iff_eq_empty] at hWne
    have hΩe : Ω.carrier = ∅ := by
      change chartEquivE E '' (extChartAt I α '' W) = ∅
      simp [hWne]
    rw [IntegrableOn, show (Ω : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) = ∅ from hΩe,
      Measure.restrict_empty]
    exact integrable_zero_measure

/-- Integrability of `(lineDeriv φ · v) • f` for a test function `φ ∈ 𝓓(Ω, ℝ)` and `f ∈ L¹(Ω)`. -/
private lemma integrable_lineDeriv_smul_of_integrableOn {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : IntegrableOn f Ω μ)
    (φ : 𝓓(Ω, ℝ)) (v : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y ↦ lineDeriv ℝ (φ : _ → ℝ) y v • f y) μ := by
  have heq : (fun y ↦ lineDeriv ℝ (φ : _ → ℝ) y v) = fun y ↦ fderiv ℝ (φ : _ → ℝ) y v :=
    funext fun y ↦ (φ.contDiff.differentiable (by simp) y).lineDeriv_eq_fderiv
  have hcont : Continuous (fun y ↦ lineDeriv ℝ (φ : _ → ℝ) y v) := by
    rw [heq]
    exact (φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  have hsupp : HasCompactSupport (fun y ↦ lineDeriv ℝ (φ : _ → ℝ) y v) := by
    rw [heq]
    exact φ.hasCompactSupport.fderiv_apply ℝ v
  have htsupp : tsupport (fun y ↦ lineDeriv ℝ (φ : _ → ℝ) y v) ⊆ Ω := by
    refine (closure_minimal (fun y hy ↦ ?_) (isClosed_tsupport (φ : _ → ℝ))).trans φ.tsupport_subset
    by_contra hnot
    apply hy
    have hev : (φ : _ → ℝ) =ᶠ[𝓝 y] 0 :=
      Filter.eventually_of_mem ((isClosed_tsupport _).isOpen_compl.mem_nhds hnot)
        fun _ hz ↦ image_eq_zero_of_notMem_tsupport hz
    dsimp only
    rw [(φ.contDiff.differentiable (by simp) y).lineDeriv_eq_fderiv, hev.fderiv_eq]
    simp
  exact hf.locallyIntegrableOn.integrable_smul_left_of_hasCompactSupport hcont hsupp htsupp

/-- Coordinate integration-by-parts along the standard basis yields `HasWeakFDerivOn` with the
gradient assembled from the coordinate derivatives `g k`. -/
private lemma hasWeakFDerivOn_of_coord_ibp {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {g : Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IntegrableOn u Ω μ) (hg : ∀ k, IntegrableOn (g k) Ω μ)
    (hibp : ∀ k (φ : 𝓓(Ω, ℝ)),
      ∫ y, lineDeriv ℝ (φ : _ → ℝ) y (EuclideanSpace.single k 1) * u y ∂μ =
        -∫ y, (φ : _ → ℝ) y * g k y ∂μ) :
    HasWeakFDerivOn μ Ω u (fun y ↦ innerSL ℝ (WithLp.toLp 2 (fun k ↦ g k y))) := by
  have hg_vec : IntegrableOn (fun y ↦ WithLp.toLp 2 (fun k ↦ g k y)) Ω μ :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap.integrable_comp
      (integrable_pi_iff.mpr hg)
  rw [hasWeakFDerivOn_iff]
  intro v
  have hgv : IntegrableOn (fun y ↦ innerSL ℝ v (WithLp.toLp 2 (fun k ↦ g k y))) Ω μ :=
    (innerSL ℝ v).integrable_comp hg_vec
  have hloc_g : LocallyIntegrableOn (fun y ↦ innerSL ℝ (WithLp.toLp 2 (fun k ↦ g k y)) v) Ω μ :=
    (hgv.congr_fun (fun y _ ↦ by simp only [innerSL_apply_apply]; exact real_inner_comm _ _)
      Ω.isOpen.measurableSet).locallyIntegrableOn
  refine hasWeakLineDerivOn_iff_testFunction.mpr ⟨inferInstance, hu.locallyIntegrableOn, hloc_g,
    fun φ ↦ ?_⟩
  have hv_sum : v = ∑ k : Fin d, v k • EuclideanSpace.single k 1 := by
    ext j; simp [EuclideanSpace.single, Pi.single_apply]
  have hld_sum (y : EuclideanSpace ℝ (Fin d)) :
      lineDeriv ℝ (φ : _ → ℝ) y v =
        ∑ k : Fin d, v k * lineDeriv ℝ (φ : _ → ℝ) y (EuclideanSpace.single k 1) := by
    have hd := φ.contDiff.differentiable (by simp) y
    rw [hd.lineDeriv_eq_fderiv]
    conv_lhs => rw [hv_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, smul_eq_mul, hd.lineDeriv_eq_fderiv]
  have hin_sum (y : EuclideanSpace ℝ (Fin d)) :
      innerSL ℝ (WithLp.toLp 2 (fun k ↦ g k y)) v = ∑ k : Fin d, v k * g k y := by
    rw [innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, mul_comm]
  simp_rw [hld_sum, hin_sum, smul_eq_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  have hrhs_rw (y : EuclideanSpace ℝ (Fin d)) :
      (∑ k : Fin d, (φ : _ → ℝ) y * (v k * g k y)) =
        ∑ k : Fin d, v k * ((φ : _ → ℝ) y * g k y) :=
    Finset.sum_congr rfl fun k _ ↦ mul_left_comm _ _ _
  simp_rw [hrhs_rw]
  rw [integral_finsetSum Finset.univ fun k _ ↦
        (integrable_lineDeriv_smul_of_integrableOn hu φ (EuclideanSpace.single k 1)).const_mul
          (v k) |>.congr (ae_of_all _ fun y ↦ by simp [smul_eq_mul]),
      integral_finsetSum Finset.univ fun k _ ↦
        ((hg k).locallyIntegrableOn.integrable_smul_left_of_hasCompactSupport
          φ.contDiff.continuous φ.hasCompactSupport φ.tsupport_subset).const_mul (v k) |>.congr
          (ae_of_all _ fun y ↦ by simp [smul_eq_mul]),
      ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, integral_const_mul, hibp k φ, mul_neg]

/-- Chart pullback of a `HasDistributionalExtDeriv` pair `(u, η)` onto a precompact open chart
neighborhood `W` gives a pair of Euclidean `W^{1,1}` functions `(uRe, uIm)` on `chartOpen`. -/
private theorem exists_w11_chart_pullback
    {u : M → ℂ} {η : (x : M) → TangentSpace I x →L[ℝ] ℂ}
    (h : HasDistributionalExtDeriv I u η)
    (α : M) {W : Set M} (hWopen : IsOpen W) (hWcompact : IsCompact (closure W))
    (hWclosure : closure W ⊆ (extChartAt I α).source) :
    let Ω := chartOpen (I := I) α hWopen (subset_closure.trans hWclosure)
    let μ := chartCoordMeasure E
    let _ : μ.IsAddHaarMeasure := isAddHaarMeasure_chartCoordMeasure (E := E)
    ∃ (uRe uIm : W1p μ Ω 1),
      (∀ᵐ y ∂μ.restrict Ω, W1p.value uRe y =
        (u ((extChartAt I α).symm ((chartEquivE E).symm y))).re) ∧
      (∀ᵐ y ∂μ.restrict Ω, W1p.value uIm y =
        (u ((extChartAt I α).symm ((chartEquivE E).symm y))).im) ∧
      (∀ᵐ y ∂μ.restrict Ω, W1p.gradient uRe y = WithLp.toLp 2 (fun k ↦
        (η ((extChartAt I α).symm ((chartEquivE E).symm y))
          (chartLocalFrame (I := I) α k
            ((extChartAt I α).symm ((chartEquivE E).symm y)))).re)) ∧
      (∀ᵐ y ∂μ.restrict Ω, W1p.gradient uIm y = WithLp.toLp 2 (fun k ↦
        (η ((extChartAt I α).symm ((chartEquivE E).symm y))
          (chartLocalFrame (I := I) α k
            ((extChartAt I α).symm ((chartEquivE E).symm y)))).im)) := by
  set Ω := chartOpen (I := I) α hWopen (subset_closure.trans hWclosure)
  set μ := chartCoordMeasure E
  have : μ.IsAddHaarMeasure := isAddHaarMeasure_chartCoordMeasure (E := E)
  have hWsub : W ⊆ (extChartAt I α).source := subset_closure.trans hWclosure
  let invM : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → M :=
    fun y ↦ (extChartAt I α).symm ((chartEquivE E).symm y)
  let uC : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℂ := fun y ↦ u (invM y)
  let gC : Fin (Module.finrank ℝ E) → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℂ :=
    fun k y ↦ η (invM y) (chartLocalFrame (I := I) α k (invM y))
  let gRe : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →
      EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    fun y ↦ WithLp.toLp 2 (fun k ↦ (gC k y).re)
  let gIm : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →
      EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    fun y ↦ WithLp.toLp 2 (fun k ↦ (gC k y).im)
  have hu_int : IntegrableOn uC Ω μ :=
    integrableOn_chart_pullback (I := I) α hWopen hWcompact hWclosure
      ((h.1.integrableOn_isCompact hWcompact).mono_set subset_closure)
  have hg_int (k : Fin (Module.finrank ℝ E)) : IntegrableOn (gC k) Ω μ :=
    integrableOn_chart_pullback (I := I) α hWopen hWcompact hWclosure
      ((integrableOn_apply_chartLocalFrame h.2.1 α k hWcompact hWclosure).mono_set subset_closure)
  have huRe_int : IntegrableOn (fun y ↦ (uC y).re) Ω μ := Complex.reCLM.integrable_comp hu_int
  have huIm_int : IntegrableOn (fun y ↦ (uC y).im) Ω μ := Complex.imCLM.integrable_comp hu_int
  have hgRe_int : IntegrableOn gRe Ω μ :=
    (EuclideanSpace.equiv (Fin (Module.finrank ℝ E)) ℝ).symm.toContinuousLinearMap.integrable_comp
      (integrable_pi_iff.mpr fun k ↦ Complex.reCLM.integrable_comp (hg_int k))
  have hgIm_int : IntegrableOn gIm Ω μ :=
    (EuclideanSpace.equiv (Fin (Module.finrank ℝ E)) ℝ).symm.toContinuousLinearMap.integrable_comp
      (integrable_pi_iff.mpr fun k ↦ Complex.imCLM.integrable_comp (hg_int k))
  have hibp (k : Fin (Module.finrank ℝ E)) (φ : 𝓓(Ω, ℝ)) :
      ∫ y, lineDeriv ℝ (φ : _ → ℝ) y (EuclideanSpace.single k 1) • uC y ∂μ =
        -∫ y, (φ : _ → ℝ) y • gC k y ∂μ := by
    let X := chartTestField (I := I) α hWopen hWsub k φ
    have hX := contMDiff_chartTestField (I := I) α hWopen hWsub k φ
    have ⟨hKc, hKW, htsupp⟩ := tsupport_chartTestField_subset (I := I) α hWopen hWsub k φ
    have hXc : HasCompactSupport (β := E) X :=
      hKc.of_isClosed_subset (isClosed_tsupport _) htsupp
    have heq := h.2.2 X hX hXc
    have hT_me : MeasurableEmbedding (chartEquivE E) :=
      (chartEquivE E).toHomeomorph.measurableEmbedding
    have hT_pre : (chartEquivE E) ⁻¹' (Ω : Set _) = extChartAt I α '' W := by
      ext z; simp [Ω, chartOpen]
    have hW_src : W ⊆ (chartAt H α).source := by rwa [← extChartAt_source (I := I)]
    have hlhs : ∫ x, η x (X x) ∂riemannianVolume I M = ∫ y, (φ : _ → ℝ) y • gC k y ∂μ := by
      have hsupp_lhs : ∀ x ∉ W, η x (X x) = 0 := fun x hxW ↦ by
        have h0 : X x = (0 : TangentSpace I x) :=
          image_eq_zero_of_notMem_tsupport (α := E) fun h ↦ hxW (hKW (htsupp h))
        rw [h0, map_zero]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_lhs,
        setIntegral_riemannianVolume_of_subset hW_src hWopen.measurableSet]
      have hsupp_rhs : ∀ y ∉ (Ω : Set _), (φ : _ → ℝ) y • gC k y = 0 := fun y hyΩ ↦ by
        rw [image_eq_zero_of_notMem_tsupport fun h ↦ hyΩ (φ.tsupport_subset h), zero_smul]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_rhs,
        show μ = Measure.map (chartEquivE E) (Module.finBasis ℝ E).addHaar from rfl,
        hT_me.setIntegral_map (s := (Ω : Set _)), hT_pre]
      refine setIntegral_congr_fun (isOpen_extChartAt_image (I := I) α hWopen hWsub).measurableSet
        fun z hz ↦ ?_
      obtain ⟨x, hxW, rfl⟩ := hz
      have hxs : x ∈ (extChartAt I α).source := hWsub hxW
      have hxb : x ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
        rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I := I)]; exact hxs
      have hρne : chartVolumeDensity (I := I) α x ≠ 0 := (chartVolumeDensity_pos (I := I) α hxb).ne'
      have hpt1 : (extChartAt I α).symm (extChartAt I α x) = x := (extChartAt I α).left_inv hxs
      have hpt2 : invM (chartEquivE E (extChartAt I α x)) = x := by
        dsimp only [invM]
        rw [ContinuousLinearEquiv.symm_apply_apply, hpt1]
      dsimp only [gC]
      rw [hpt1, hpt2]
      simp only [X, chartTestField, hxs, ↓reduceIte, map_smul, smul_smul, mul_div_cancel₀ _ hρne]
    have hrhs : ∫ x, u x * (divergence I X x : ℂ) ∂riemannianVolume I M =
        ∫ y, lineDeriv ℝ (φ : _ → ℝ) y (EuclideanSpace.single k 1) • uC y ∂μ := by
      have hsupp_lhs : ∀ x ∉ W, u x * (divergence I X x : ℂ) = 0 := fun x hxW ↦ by
        have h0 : divergence I X x = 0 :=
          divergence_eq_zero_of_notMem_tsupport I fun h ↦ hxW (hKW (htsupp h))
        simp [h0]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_lhs,
        setIntegral_riemannianVolume_of_subset hW_src hWopen.measurableSet]
      have hsupp_rhs : ∀ y ∉ (Ω : Set _),
          lineDeriv ℝ (φ : _ → ℝ) y (EuclideanSpace.single k 1) • uC y = 0 := fun y hyΩ ↦ by
        have hev : (φ : _ → ℝ) =ᶠ[𝓝 y] 0 :=
          Filter.eventually_of_mem (φ.hasCompactSupport.isClosed.isOpen_compl.mem_nhds
            fun h ↦ hyΩ (φ.tsupport_subset h)) fun _ hz ↦ image_eq_zero_of_notMem_tsupport hz
        have hld : lineDeriv ℝ (φ : _ → ℝ) y (EuclideanSpace.single k 1) = 0 := by
          rw [(φ.contDiff.differentiable (by simp) y).lineDeriv_eq_fderiv, hev.fderiv_eq]; simp
        rw [hld, zero_smul]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_rhs,
        show μ = Measure.map (chartEquivE E) (Module.finBasis ℝ E).addHaar from rfl,
        hT_me.setIntegral_map (s := (Ω : Set _)), hT_pre]
      refine setIntegral_congr_fun (isOpen_extChartAt_image (I := I) α hWopen hWsub).measurableSet
        fun z hz ↦ ?_
      have hzt : z ∈ (extChartAt I α).target :=
        ((image_mono hWsub).trans (extChartAt I α).image_source_eq_target.le) hz
      have hdiv : chartVolumeDensity (I := I) α ((extChartAt I α).symm z) *
          divergence I X ((extChartAt I α).symm z) =
          lineDeriv ℝ (φ : _ → ℝ) (chartEquivE E z) (EuclideanSpace.single k 1) :=
        chartVolumeDensity_mul_divergence_chartTestField (I := I) α hWopen hWsub k φ hzt
      simp only [uC, invM, ContinuousLinearEquiv.symm_apply_apply, Complex.real_smul, ← hdiv]
      push_cast; ring
    rw [hlhs, hrhs] at heq
    rw [eq_neg_iff_add_eq_zero] at heq ⊢
    rw [add_comm] at heq
    exact heq
  have hweakRe : HasWeakFDerivOn μ Ω (fun y ↦ (uC y).re) (fun y ↦ innerSL ℝ (gRe y)) := by
    refine hasWeakFDerivOn_of_coord_ibp huRe_int
      (fun k ↦ Complex.reCLM.integrable_comp (hg_int k)) fun k φ ↦ ?_
    have hint_l := integrable_lineDeriv_smul_of_integrableOn hu_int φ (EuclideanSpace.single k 1)
    have hint_r := (hg_int k).locallyIntegrableOn.integrable_smul_left_of_hasCompactSupport
      φ.contDiff.continuous φ.hasCompactSupport φ.tsupport_subset
    have h1 := congrArg Complex.re (hibp k φ)
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_l,
      Complex.neg_re, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_r] at h1
    simpa [Complex.reCLM_apply, Complex.real_smul] using h1
  have hweakIm : HasWeakFDerivOn μ Ω (fun y ↦ (uC y).im) (fun y ↦ innerSL ℝ (gIm y)) := by
    refine hasWeakFDerivOn_of_coord_ibp huIm_int
      (fun k ↦ Complex.imCLM.integrable_comp (hg_int k)) fun k φ ↦ ?_
    have hint_l := integrable_lineDeriv_smul_of_integrableOn hu_int φ (EuclideanSpace.single k 1)
    have hint_r := (hg_int k).locallyIntegrableOn.integrable_smul_left_of_hasCompactSupport
      φ.contDiff.continuous φ.hasCompactSupport φ.tsupport_subset
    have h1 := congrArg Complex.im (hibp k φ)
    rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint_l,
      Complex.neg_im, ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint_r] at h1
    simpa [Complex.imCLM_apply, Complex.real_smul] using h1
  have huRe_lp : MemLp (fun y ↦ (uC y).re) 1 (μ.restrict Ω) := memLp_one_iff_integrable.mpr huRe_int
  have huIm_lp : MemLp (fun y ↦ (uC y).im) 1 (μ.restrict Ω) := memLp_one_iff_integrable.mpr huIm_int
  have hgRe_lp : MemLp gRe 1 (μ.restrict Ω) := memLp_one_iff_integrable.mpr hgRe_int
  have hgIm_lp : MemLp gIm 1 (μ.restrict Ω) := memLp_one_iff_integrable.mpr hgIm_int
  let uRe : W1p μ Ω 1 := W1p.mk (huRe_lp.toLp _) (hgRe_lp.toLp _)
    ((hweakRe.congr_ae huRe_lp.coeFn_toLp.symm).congr_ae_deriv
      (hgRe_lp.coeFn_toLp.mono fun _ hy ↦ congrArg (innerSL ℝ) hy.symm))
  let uIm : W1p μ Ω 1 := W1p.mk (huIm_lp.toLp _) (hgIm_lp.toLp _)
    ((hweakIm.congr_ae huIm_lp.coeFn_toLp.symm).congr_ae_deriv
      (hgIm_lp.coeFn_toLp.mono fun _ hy ↦ congrArg (innerSL ℝ) hy.symm))
  refine ⟨uRe, uIm, ?_, ?_, ?_, ?_⟩
  · exact huRe_lp.coeFn_toLp.mono fun _ hy ↦ by simpa only [uRe, W1p.value_mk] using hy
  · exact huIm_lp.coeFn_toLp.mono fun _ hy ↦ by simpa only [uIm, W1p.value_mk] using hy
  · exact hgRe_lp.coeFn_toLp.mono fun _ hy ↦ by simpa only [uRe, W1p.gradient_mk] using hy
  · exact hgIm_lp.coeFn_toLp.mono fun _ hy ↦ by simpa only [uIm, W1p.gradient_mk] using hy

/-- **Local-to-global assembly**: if `u` and `η` are locally integrable on `M` and satisfy the
coordinate weak derivative identity in a precompact chart neighborhood around every point, then
`HasDistributionalExtDeriv I u η` holds globally on `M`. -/
private theorem hasDistributionalExtDeriv_of_chart_weakFDeriv
    {u : M → ℂ} {η : (x : M) → TangentSpace I x →L[ℝ] ℂ}
    (hu : LocallyIntegrable u (riemannianVolume I M))
    (hη : IsLocallyIntegrableOneForm I η)
    (hchart : ∀ α : M, ∀ (W : Set M) (hWopen : IsOpen W) (_ : IsCompact (closure W))
      (hWclosure : closure W ⊆ (extChartAt I α).source),
      let Ω := chartOpen (I := I) α hWopen (subset_closure.trans hWclosure)
      let μ := chartCoordMeasure E
      HasWeakFDerivOn μ Ω
        (fun y ↦ (u ((extChartAt I α).symm ((chartEquivE E).symm y))).re)
        (fun y ↦ innerSL ℝ (WithLp.toLp 2 (fun k ↦
          (η ((extChartAt I α).symm ((chartEquivE E).symm y))
            (chartLocalFrame (I := I) α k
              ((extChartAt I α).symm ((chartEquivE E).symm y)))).re))) ∧
      HasWeakFDerivOn μ Ω
        (fun y ↦ (u ((extChartAt I α).symm ((chartEquivE E).symm y))).im)
        (fun y ↦ innerSL ℝ (WithLp.toLp 2 (fun k ↦
          (η ((extChartAt I α).symm ((chartEquivE E).symm y))
            (chartLocalFrame (I := I) α k
              ((extChartAt I α).symm ((chartEquivE E).symm y)))).im)))) :
    HasDistributionalExtDeriv I u η := by
  classical
  let _ : SigmaCompactSpace M := sigmaCompactSpace_of_lindelof (M := M)
  refine ⟨hu, hη, fun X hX hXc ↦ ?_⟩
  choose W hWopen hαW hWcompact hWclosure using fun α : M ↦
    exists_precompact_chart_nhds (I := I) α
  have hWcover : ∀ x ∈ (Set.univ : Set M), x ∈ ⋃ α : M, W α := fun x _ ↦
    Set.mem_iUnion.mpr ⟨x, hαW x⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ W hWopen hWcover
  have hfin := ρ.toPartitionOfUnity.locallyFinite_tsupport.finite_nonempty_inter_compact hXc
  set s := hfin.toFinset
  have hmem (α x : M) (hρα : ρ α x ≠ 0) (hXx : X x ≠ 0) : α ∈ s :=
    hfin.mem_toFinset.mpr ⟨x, subset_tsupport (ρ α) hρα, subset_tsupport (α := E) X hXx⟩
  have hsumX (x : M) : X x = ∑ α ∈ s, ρ α x • X x := by
    by_cases hx : X x = 0
    · simp [hx]
    · have hs : Function.support (fun α ↦ ρ α x) ⊆ s := fun α hα ↦
        hmem α x hα hx
      rw [← Finset.sum_smul, ← finsum_eq_sum_of_support_subset _ hs,
        ρ.sum_eq_one (mem_univ x), one_smul]
  have hpiece (α : M) :
      ∫ x, η x (ρ α x • X x) ∂riemannianVolume I M =
        -∫ x, u x * (divergence I (fun y ↦ ρ α y • X y) x : ℂ) ∂riemannianVolume I M := by
    let Y : (x : M) → TangentSpace I x := fun x ↦ ρ α x • X x
    have hY : ContMDiff I I.tangent ∞ (T% Y) := (ρ α).contMDiff.smul_section hX
    have hYc : HasCompactSupport (β := E) Y :=
      hXc.of_isClosed_subset (isClosed_tsupport _) (tsupport_smul_subset_right _ _)
    have hYsubW : tsupport (α := E) Y ⊆ W α :=
      (tsupport_smul_subset_left (ρ α) X).trans (hρ α)
    have hWsub : W α ⊆ (extChartAt I α).source := subset_closure.trans (hWclosure α)
    have hYsub_src : tsupport (α := E) Y ⊆ (extChartAt I α).source := hYsubW.trans hWsub
    set Ω := chartOpen (I := I) α (hWopen α) hWsub
    set μ := chartCoordMeasure E
    have : μ.IsAddHaarMeasure := isAddHaarMeasure_chartCoordMeasure (E := E)
    have ⟨hweakRe, hweakIm⟩ := hchart α (W α) (hWopen α) (hWcompact α) (hWclosure α)
    let ψ : Fin (Module.finrank ℝ E) → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
      fun k y ↦ (Ω : Set _).indicator (fun w ↦
        let x := (extChartAt I α).symm ((chartEquivE E).symm w)
        chartVolumeDensity (I := I) α x *
          (trivializationAt E (TangentSpace I) α).localFrameCoeff I (Module.finBasis ℝ E) k x
            (Y x)) y
    have hK_im : IsCompact ((chartEquivE E) '' (extChartAt I α '' tsupport (α := E) Y)) :=
      (hYc.image_of_continuousOn ((continuousOn_extChartAt α).mono hYsub_src)).image
        (chartEquivE E).continuous
    have hK_sub : (chartEquivE E) '' (extChartAt I α '' tsupport (α := E) Y) ⊆ Ω := by
      rintro y ⟨z, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨extChartAt I α x, ⟨x, hYsubW hx, rfl⟩, rfl⟩
    have hψ_eq_zero (k : Fin (Module.finrank ℝ E)) {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
        (hy : y ∉ (chartEquivE E) '' (extChartAt I α '' tsupport (α := E) Y)) : ψ k y = 0 := by
      by_cases hyΩ : y ∈ (Ω : Set _)
      · have hY0 : Y ((extChartAt I α).symm ((chartEquivE E).symm y)) = (0 : TangentSpace I _) := by
          refine image_eq_zero_of_notMem_tsupport (α := E) fun hmem ↦ hy ?_
          obtain ⟨z, ⟨x, hxW, rfl⟩, rfl⟩ := hyΩ
          rw [ContinuousLinearEquiv.symm_apply_apply, (extChartAt I α).left_inv (hWsub hxW)] at hmem
          exact ⟨extChartAt I α x, ⟨x, hmem, rfl⟩, rfl⟩
        simp only [ψ, indicator_of_mem hyΩ, hY0, map_zero, mul_zero]
      · exact indicator_of_notMem hyΩ _
    have hψ_supp (k : Fin (Module.finrank ℝ E)) : HasCompactSupport (ψ k) :=
      HasCompactSupport.intro hK_im fun _ hy ↦ hψ_eq_zero k hy
    have hψ_tsupp (k : Fin (Module.finrank ℝ E)) : tsupport (ψ k) ⊆ Ω :=
      (closure_minimal (fun y hy ↦ by
        by_contra hnot; exact hy (hψ_eq_zero k hnot)) hK_im.isClosed).trans hK_sub
    have hψ_smooth (k : Fin (Module.finrank ℝ E)) : ContDiff ℝ ∞ (ψ k) := by
      have hon : ContDiffOn ℝ ∞ (ψ k) (Ω : Set _) := by
        have hρ_on : ContMDiffOn I 𝓘(ℝ) ∞ (chartVolumeDensity (I := I) α)
            (extChartAt I α).source := by
          have _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := by
            simp only [ENat.coe_top_add_one]; infer_instance
          have h1 := contMDiffOn_chartVolumeDensity (I := I) (n := (∞ : ℕ∞ω)) α
          rwa [TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I := I)] at h1
        have hc_on : ContMDiffOn I 𝓘(ℝ) ∞
            (fun x ↦ (trivializationAt E (TangentSpace I) α).localFrameCoeff I
              (Module.finBasis ℝ E) k x (Y x)) (extChartAt I α).source := by
          have h1 := contMDiffOn_baseSet_localFrameCoeff (I := I)
            (e := trivializationAt E (TangentSpace I) α) (Module.finBasis ℝ E) (k := (∞ : ℕ∞ω))
            hY.contMDiffOn k
          rwa [TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I := I)] at h1
        have hsymm_on : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) I ∞
            (fun w ↦ (extChartAt I α).symm ((chartEquivE E).symm w)) (Ω : Set _) := by
          refine (contMDiffOn_extChartAt_symm (n := (∞ : ℕ∞ω)) α).comp
            (chartEquivE E).symm.contDiff.contMDiff.contMDiffOn fun w hw ↦ ?_
          obtain ⟨z, ⟨x, hxW, rfl⟩, rfl⟩ := hw
          change (chartEquivE E).symm (chartEquivE E (extChartAt I α x)) ∈ (extChartAt I α).target
          rw [ContinuousLinearEquiv.symm_apply_apply]
          exact (extChartAt I α).mapsTo (hWsub hxW)
        have hcomp := (hρ_on.mul hc_on).comp hsymm_on fun w hw ↦ by
          obtain ⟨z, ⟨x, hxW, rfl⟩, rfl⟩ := hw
          change (extChartAt I α).symm ((chartEquivE E).symm (chartEquivE E (extChartAt I α x))) ∈
            (extChartAt I α).source
          rw [ContinuousLinearEquiv.symm_apply_apply, (extChartAt I α).left_inv (hWsub hxW)]
          exact hWsub hxW
        exact (contMDiffOn_iff_contDiffOn.1 hcomp).congr fun w hw ↦ indicator_of_mem hw _
      rw [contDiff_iff_contDiffAt]
      intro y
      by_cases hyΩ : y ∈ (Ω : Set _)
      · exact hon.contDiffAt (Ω.isOpen.mem_nhds hyΩ)
      · exact contDiffAt_const.congr_of_eventuallyEq
          (Filter.eventually_of_mem (hK_im.isClosed.isOpen_compl.mem_nhds fun h ↦ hyΩ (hK_sub h))
            fun _ hz ↦ hψ_eq_zero k hz)
    let φ : Fin (Module.finrank ℝ E) → 𝓓(Ω, ℝ) :=
      fun k ↦ ⟨ψ k, hψ_smooth k, hψ_supp k, hψ_tsupp k⟩
    have hdiv_coord {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))} (hyΩ : y ∈ (Ω : Set _)) :
        chartVolumeDensity (I := I) α ((extChartAt I α).symm ((chartEquivE E).symm y)) *
            divergence I Y ((extChartAt I α).symm ((chartEquivE E).symm y)) =
          ∑ k : Fin (Module.finrank ℝ E),
            lineDeriv ℝ (φ k : _ → ℝ) y (EuclideanSpace.single k 1) := by
      obtain ⟨z, ⟨x, hxW, rfl⟩, rfl⟩ := hyΩ
      have hxs : x ∈ (extChartAt I α).source := hWsub hxW
      have hxb : x ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
        rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I := I)]; exact hxs
      rw [ContinuousLinearEquiv.symm_apply_apply, (extChartAt I α).left_inv hxs,
        chartVolumeDensity_mul_divergence α hxb ((hY x).mdifferentiableAt (by simp))]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hprod_mdiff : MDifferentiableAt I 𝓘(ℝ)
          (fun w ↦ chartVolumeDensity (I := I) α w *
            (trivializationAt E (TangentSpace I) α).localFrameCoeff I (Module.finBasis ℝ E) k w
              (Y w)) x := by
        have _ : IsManifold I (1 + 1) M := by norm_num; infer_instance
        have h1 := contMDiffOn_chartVolumeDensity (I := I) (n := 1) α
        have h2 := contMDiffOn_baseSet_localFrameCoeff (I := I)
          (e := trivializationAt E (TangentSpace I) α) (Module.finBasis ℝ E) (k := 1)
          (hY.of_le (by simp)).contMDiffOn k
        exact ((h1.mul h2).contMDiffAt
          ((trivializationAt E (TangentSpace I) α).open_baseSet.mem_nhds hxb)).mdifferentiableAt
          one_ne_zero
      rw [mvfderiv_chartLocalFrame α (by rwa [← extChartAt_source (I := I)]) hprod_mdiff]
      have hev : ((fun w ↦ chartVolumeDensity (I := I) α w *
          (trivializationAt E (TangentSpace I) α).localFrameCoeff I (Module.finBasis ℝ E) k w
            (Y w)) ∘ (extChartAt I α).symm) =ᶠ[𝓝 (extChartAt I α x)]
          (fun z' ↦ (φ k) (chartEquivE E z')) := by
        filter_upwards [(isOpen_extChartAt_image (I := I) α (hWopen α) hWsub).mem_nhds
          ⟨x, hxW, rfl⟩] with z' hz'
        have hz'Ω : chartEquivE E z' ∈ (Ω : Set _) := ⟨z', hz', rfl⟩
        dsimp only [Function.comp_apply, φ, TestFunction.coe_mk, ψ]
        rw [indicator_of_mem hz'Ω, ContinuousLinearEquiv.symm_apply_apply]
      rw [hev.fderiv_eq]
      have hd := (φ k).contDiff.differentiable (by simp) (chartEquivE E (extChartAt I α x))
      have hf2 := hd.hasFDerivAt.comp (extChartAt I α x) (chartEquivE E).hasFDerivAt
      rw [show (fun z' ↦ (φ k) (chartEquivE E z')) = (φ k : _ → ℝ) ∘ chartEquivE E from rfl,
        hf2.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        chartEquivE_finBasis, ← hd.lineDeriv_eq_fderiv]
    have hT_me : MeasurableEmbedding (chartEquivE E) :=
      (chartEquivE E).toHomeomorph.measurableEmbedding
    have hT_pre : (chartEquivE E) ⁻¹' (Ω : Set _) = extChartAt I α '' W α := by
      ext z; simp [Ω, chartOpen]
    have hW_src : W α ⊆ (chartAt H α).source := by rwa [← extChartAt_source (I := I)]
    let uC : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℂ :=
      fun y ↦ u ((extChartAt I α).symm ((chartEquivE E).symm y))
    let gC : Fin (Module.finrank ℝ E) → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℂ :=
      fun k y ↦ η ((extChartAt I α).symm ((chartEquivE E).symm y))
        (chartLocalFrame (I := I) α k ((extChartAt I α).symm ((chartEquivE E).symm y)))
    have hu_int : IntegrableOn uC Ω μ :=
      integrableOn_chart_pullback (I := I) α (hWopen α) (hWcompact α) (hWclosure α)
        ((hu.integrableOn_isCompact (hWcompact α)).mono_set subset_closure)
    have hg_int (k : Fin (Module.finrank ℝ E)) : IntegrableOn (gC k) Ω μ :=
      integrableOn_chart_pullback (I := I) α (hWopen α) (hWcompact α) (hWclosure α)
        ((integrableOn_apply_chartLocalFrame hη α k (hWcompact α) (hWclosure α)).mono_set
          subset_closure)
    have hinner_single {f : Fin (Module.finrank ℝ E) → ℝ} (k : Fin (Module.finrank ℝ E)) :
        innerSL ℝ (WithLp.toLp 2 f) (EuclideanSpace.single k 1) = f k := by
      rw [innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, EuclideanSpace.single]
    have hint_g (k : Fin (Module.finrank ℝ E)) :
        Integrable (fun y ↦ (φ k : _ → ℝ) y • gC k y) μ :=
      (hg_int k).locallyIntegrableOn.integrable_smul_left_of_hasCompactSupport
        (φ k).contDiff.continuous (φ k).hasCompactSupport (φ k).tsupport_subset
    have hint_u (k : Fin (Module.finrank ℝ E)) :
        Integrable (fun y ↦ lineDeriv ℝ (φ k : _ → ℝ) y (EuclideanSpace.single k 1) • uC y) μ :=
      integrable_lineDeriv_smul_of_integrableOn hu_int (φ k) (EuclideanSpace.single k 1)
    have hterm_C (k : Fin (Module.finrank ℝ E)) :
        ∫ y, (φ k : _ → ℝ) y • gC k y ∂μ =
          -∫ y, lineDeriv ℝ (φ k : _ → ℝ) y (EuclideanSpace.single k 1) • uC y ∂μ := by
      apply Complex.ext
      · have h1 := (hasWeakFDerivOn_iff.mp hweakRe
          (EuclideanSpace.single k 1)).integral_lineDeriv_smul_eq_neg_integral_smul (φ k)
        simp_rw [hinner_single, smul_eq_mul] at h1
        rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm (hint_g k),
          Complex.neg_re, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm (hint_u k)]
        simp only [Complex.reCLM_apply, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
        linarith
      · have h1 := (hasWeakFDerivOn_iff.mp hweakIm
          (EuclideanSpace.single k 1)).integral_lineDeriv_smul_eq_neg_integral_smul (φ k)
        simp_rw [hinner_single, smul_eq_mul] at h1
        rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm (hint_g k),
          Complex.neg_im, ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm (hint_u k)]
        simp only [Complex.imCLM_apply, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero]
        linarith
    have hlhs_Y : ∫ x, η x (Y x) ∂riemannianVolume I M =
        ∑ k : Fin (Module.finrank ℝ E), ∫ y, (φ k : _ → ℝ) y • gC k y ∂μ := by
      have hsupp : ∀ x ∉ W α, η x (Y x) = 0 := fun x hx ↦ by
        have h0 : Y x = (0 : TangentSpace I x) :=
          image_eq_zero_of_notMem_tsupport (α := E) fun h ↦ hx (hYsubW h)
        rw [h0, map_zero]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp,
        setIntegral_riemannianVolume_of_subset hW_src (hWopen α).measurableSet,
        ← integral_finsetSum Finset.univ fun k _ ↦ hint_g k]
      have hsupp_sum : ∀ y ∉ (Ω : Set _),
          (∑ k : Fin (Module.finrank ℝ E), (φ k : _ → ℝ) y • gC k y) = 0 := fun y hy ↦
        Finset.sum_eq_zero fun k _ ↦ by
          rw [image_eq_zero_of_notMem_tsupport fun h ↦ hy ((φ k).tsupport_subset h), zero_smul]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_sum,
        show μ = Measure.map (chartEquivE E) (Module.finBasis ℝ E).addHaar from rfl,
        hT_me.setIntegral_map (s := (Ω : Set _)), hT_pre]
      refine setIntegral_congr_fun
        (isOpen_extChartAt_image (I := I) α (hWopen α) hWsub).measurableSet fun z hz ↦ ?_
      obtain ⟨x, hxW, rfl⟩ := hz
      have hxs : x ∈ (extChartAt I α).source := hWsub hxW
      have hxb : x ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
        rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I := I)]; exact hxs
      have hyΩ : chartEquivE E (extChartAt I α x) ∈ (Ω : Set _) :=
        ⟨extChartAt I α x, ⟨x, hxW, rfl⟩, rfl⟩
      have hpt1 : (extChartAt I α).symm (extChartAt I α x) = x := (extChartAt I α).left_inv hxs
      have hpt2 : (extChartAt I α).symm ((chartEquivE E).symm (chartEquivE E (extChartAt I α x))) =
          x := by
        rw [ContinuousLinearEquiv.symm_apply_apply, hpt1]
      rw [hpt1]
      let e := trivializationAt E (TangentSpace I) α
      let b := Module.finBasis ℝ E
      have hYexp : Y x = ∑ k : Fin (Module.finrank ℝ E),
          e.localFrameCoeff I b k x (Y x) • chartLocalFrame (I := I) α k x := by
        conv_lhs => rw [← (e.basisAt b hxb).sum_repr (Y x)]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← e.localFrame_apply_of_mem_baseSet b hxb, ← chartLocalFrame_def]
        congr 1
        rw [e.localFrameCoeff_apply_of_mem_baseSet b hxb]
      conv_lhs => rw [hYexp, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [φ, TestFunction.coe_mk, ψ, gC]
      rw [indicator_of_mem hyΩ, hpt2, map_smul, smul_smul]
    have hrhs_Y : ∫ x, u x * (divergence I Y x : ℂ) ∂riemannianVolume I M =
        ∑ k : Fin (Module.finrank ℝ E),
          ∫ y, lineDeriv ℝ (φ k : _ → ℝ) y (EuclideanSpace.single k 1) • uC y ∂μ := by
      have hsupp : ∀ x ∉ W α, u x * (divergence I Y x : ℂ) = 0 := fun x hx ↦ by
        have h0 : divergence I Y x = 0 :=
          divergence_eq_zero_of_notMem_tsupport I fun h ↦ hx (hYsubW h)
        simp [h0]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp,
        setIntegral_riemannianVolume_of_subset hW_src (hWopen α).measurableSet,
        ← integral_finsetSum Finset.univ fun k _ ↦ hint_u k]
      have hsupp_sum : ∀ y ∉ (Ω : Set _),
          (∑ k : Fin (Module.finrank ℝ E),
            lineDeriv ℝ (φ k : _ → ℝ) y (EuclideanSpace.single k 1) • uC y) = 0 := fun y hy ↦
        Finset.sum_eq_zero fun k _ ↦ by
          have hnot : y ∉ tsupport (φ k : _ → ℝ) := fun h ↦ hy ((φ k).tsupport_subset h)
          have hev : (φ k : _ → ℝ) =ᶠ[𝓝 y] 0 :=
            Filter.eventually_of_mem ((φ k).hasCompactSupport.isClosed.isOpen_compl.mem_nhds hnot)
              fun _ hz ↦ image_eq_zero_of_notMem_tsupport hz
          have hld : lineDeriv ℝ (φ k : _ → ℝ) y (EuclideanSpace.single k 1) = 0 := by
            rw [((φ k).contDiff.differentiable (by simp) y).lineDeriv_eq_fderiv, hev.fderiv_eq]
            simp
          rw [hld, zero_smul]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_sum,
        show μ = Measure.map (chartEquivE E) (Module.finBasis ℝ E).addHaar from rfl,
        hT_me.setIntegral_map (s := (Ω : Set _)), hT_pre]
      refine setIntegral_congr_fun
        (isOpen_extChartAt_image (I := I) α (hWopen α) hWsub).measurableSet fun z hz ↦ ?_
      have hdiv := hdiv_coord ⟨z, hz, rfl⟩
      simp only [ContinuousLinearEquiv.symm_apply_apply] at hdiv
      simp only [uC, ContinuousLinearEquiv.symm_apply_apply, Complex.real_smul]
      rw [← Finset.sum_mul, ← Complex.ofReal_sum, ← hdiv]
      push_cast; ring
    rw [hlhs_Y, hrhs_Y, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ hterm_C k
  have hdiv_sum (x : M) : divergence I X x =
      ∑ α ∈ s, divergence I (fun y ↦ ρ α y • X y) x := by
    have hXeq : X = fun x ↦ ∑ α ∈ s, ρ α x • X x := funext hsumX
    conv_lhs => rw [hXeq]
    exact divergence_finsetSum I s (fun α ↦ fun y ↦ ρ α y • X y) x
      (fun α _ ↦ (((ρ α).contMDiff.smul_section hX) x).mdifferentiableAt (by simp))
  have hint_lhs (α : M) :
      Integrable (fun x ↦ η x (ρ α x • X x)) (riemannianVolume I M) := by
    have hloc := hη.locallyIntegrable_apply ((ρ α).contMDiff.smul_section hX)
    have hsupp : HasCompactSupport (fun x ↦ η x (ρ α x • X x)) :=
      (hXc.of_isClosed_subset (isClosed_tsupport _)
        (tsupport_smul_subset_right (ρ α) X)).of_isClosed_subset
        (isClosed_tsupport _) (closure_mono fun x hx ↦
          Function.mem_support.mpr fun h0 ↦
            Function.mem_support.mp hx (by
              have h0' : ρ α x • X x = (0 : TangentSpace I x) := h0
              rw [h0', map_zero]))
    exact (integrableOn_iff_integrable_of_support_subset (subset_tsupport _)).mp
      (hloc.integrableOn_isCompact hsupp)
  have hint_rhs (α : M) :
      Integrable (fun x ↦ u x * (divergence I (fun y ↦ ρ α y • X y) x : ℂ))
        (riemannianVolume I M) := by
    have hY := (ρ α).contMDiff.smul_section hX
    have hYc : HasCompactSupport (β := E) (fun y ↦ ρ α y • X y) :=
      hXc.of_isClosed_subset (isClosed_tsupport _) (tsupport_smul_subset_right _ _)
    have hdiv_cont : Continuous (fun x ↦ (divergence I (fun y ↦ ρ α y • X y) x : ℂ)) :=
      Complex.continuous_ofReal.comp
        (contMDiff_divergence (n := 0) (m := 2) (k := 1) (by norm_num) (by norm_num)
          (by simpa using hY.of_le (by simp))).continuous
    have hdiv_supp : HasCompactSupport (fun x ↦ (divergence I (fun y ↦ ρ α y • X y) x : ℂ)) :=
      (hYc.divergence I).comp_left Complex.ofReal_zero
    simpa only [smul_eq_mul, mul_comm] using
      hu.integrable_smul_left_of_hasCompactSupport hdiv_cont hdiv_supp
  have hlhs_eq : (fun x ↦ η x (X x)) = fun x ↦ ∑ α ∈ s, η x (ρ α x • X x) := by
    funext x; conv_lhs => rw [hsumX x]; rw [map_sum]
  have hrhs_eq : (fun x ↦ u x * (divergence I X x : ℂ)) =
      fun x ↦ ∑ α ∈ s, u x * (divergence I (fun y ↦ ρ α y • X y) x : ℂ) := by
    funext x; rw [hdiv_sum x]; push_cast; rw [Finset.mul_sum]
  rw [hlhs_eq, hrhs_eq, integral_finsetSum s fun α _ ↦ hint_lhs α,
    integral_finsetSum s fun α _ ↦ hint_rhs α, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun α _ ↦ hpiece α

end ChartSobolev

/-! ### Locality, chain rule, unit-circle level set, and radial truncation on manifolds -/

section LocalityAndRadialTrunc

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] [T2Space M] [LocallyCompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Helper to pass an a.e. property on every precompact chart neighborhood `Ω_W` back to an a.e.
property on `M` with respect to `riemannianVolume I M`. -/
private lemma ae_of_chart_ae {P : M → Prop}
    (hP : ∀ α : M, ∀ (W : Set M) (hWopen : IsOpen W) (_ : IsCompact (closure W))
      (hWclosure : closure W ⊆ (extChartAt I α).source),
      ∀ᵐ y ∂(chartCoordMeasure E).restrict (chartOpen (I := I) α hWopen
        (subset_closure.trans hWclosure)),
        P ((extChartAt I α).symm ((chartEquivE E).symm y))) :
    ∀ᵐ x ∂riemannianVolume I M, P x := by
  choose W hWopen hαW hWcompact hWclosure using fun α : M ↦
    exists_precompact_chart_nhds (I := I) α
  obtain ⟨t, htc, hcover⟩ := LindelofSpace.elim_nhds_subcover W
    fun α ↦ (hWopen α).mem_nhds (hαW α)
  have hsub : {x : M | ¬ P x} ⊆ ⋃ α ∈ t, {x : M | ¬ P x} ∩ W α := by
    intro x hx
    obtain ⟨α, hαt, hxW⟩ := Set.mem_iUnion₂.mp (hcover ▸ mem_univ x)
    exact Set.mem_iUnion₂.mpr ⟨α, hαt, hx, hxW⟩
  rw [ae_iff]
  refine measure_mono_null hsub ((measure_biUnion_null_iff htc).mpr fun α _ ↦ ?_)
  have hWsub : W α ⊆ (extChartAt I α).source := subset_closure.trans (hWclosure α)
  rw [riemannianVolume_eq_zero_iff_image_of_subset (inter_subset_right.trans hWsub)
    (Module.finBasis ℝ E).addHaar]
  set Ω := chartOpen (I := I) α (hWopen α) hWsub
  have hT_me : MeasurableEmbedding (chartEquivE E) :=
    (chartEquivE E).toHomeomorph.measurableEmbedding
  have hae := hP α (W α) (hWopen α) (hWcompact α) (hWclosure α)
  rw [ae_iff, Measure.restrict_apply' Ω.isOpen.measurableSet] at hae
  have hinc : chartEquivE E '' (extChartAt I α '' ({x : M | ¬ P x} ∩ W α)) ⊆
      {y | ¬ P ((extChartAt I α).symm ((chartEquivE E).symm y))} ∩ Ω := by
    rintro y ⟨z, ⟨x, ⟨hxP, hxW⟩, rfl⟩, rfl⟩
    refine ⟨?_, ⟨extChartAt I α x, ⟨x, hxW, rfl⟩, rfl⟩⟩
    simpa only [Set.mem_ofPred_eq, ContinuousLinearEquiv.symm_apply_apply,
      (extChartAt I α).left_inv (hWsub hxW)] using hxP
  have hnull_coord : chartCoordMeasure E
      (chartEquivE E '' (extChartAt I α '' ({x : M | ¬ P x} ∩ W α))) = 0 :=
    measure_mono_null hinc hae
  rw [chartCoordMeasure, hT_me.map_apply, (chartEquivE E).injective.preimage_image] at hnull_coord
  exact hnull_coord

/-- **Locality of the distributional exterior derivative** on a smooth Riemannian manifold:
if `HasDistributionalExtDeriv I u η`, then `η x = 0` almost everywhere on `{x | u x = 0}`. -/
theorem HasDistributionalExtDeriv.ae_eq_zero_of_eq_zero
    {u : M → ℂ} {η : (x : M) → TangentSpace I x →L[ℝ] ℂ}
    (h : HasDistributionalExtDeriv I u η) :
    ∀ᵐ x ∂riemannianVolume I M, u x = 0 → η x = 0 := by
  refine ae_of_chart_ae (I := I) fun α W hWopen hWcompact hWclosure ↦ ?_
  have : (chartCoordMeasure E).IsAddHaarMeasure := isAddHaarMeasure_chartCoordMeasure (E := E)
  obtain ⟨uRe, uIm, huRe, huIm, hgRe, hgIm⟩ :=
    exists_w11_chart_pullback h α hWopen hWcompact hWclosure
  have hlevRe := W1p.gradient_ae_eq_zero_on_level_set ENNReal.one_ne_top uRe 0
  have hlevIm := W1p.gradient_ae_eq_zero_on_level_set ENNReal.one_ne_top uIm 0
  have hWsub : W ⊆ (extChartAt I α).source := subset_closure.trans hWclosure
  filter_upwards [ae_restrict_mem (chartOpen (I := I) α hWopen hWsub).isOpen.measurableSet,
    huRe, huIm, hgRe, hgIm, hlevRe, hlevIm] with y hyΩ hvr hvi hgr hgi hlr hli hu0
  set x := (extChartAt I α).symm ((chartEquivE E).symm y)
  have hxW : x ∈ W := by
    obtain ⟨z, ⟨x', hx'W, rfl⟩, rfl⟩ := hyΩ
    simpa only [x, ContinuousLinearEquiv.symm_apply_apply,
      (extChartAt I α).left_inv (hWsub hx'W)] using hx'W
  have hxb : x ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I := I)]
    exact hWsub hxW
  have hgr0 : WithLp.toLp 2 (fun k ↦ (η x (chartLocalFrame (I := I) α k x)).re) = 0 := by
    rw [← hgr]
    exact hlr (by rw [hvr, hu0]; simp)
  have hgi0 : WithLp.toLp 2 (fun k ↦ (η x (chartLocalFrame (I := I) α k x)).im) = 0 := by
    rw [← hgi]
    exact hli (by rw [hvi, hu0]; simp)
  let e := trivializationAt E (TangentSpace I) α
  let b := e.basisAt (Module.finBasis ℝ E) hxb
  refine ContinuousLinearMap.coe_injective (b.ext fun k ↦ ?_)
  rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe, zero_apply]
  have hbk : b k = chartLocalFrame (I := I) α k x := by
    rw [chartLocalFrame_def, e.localFrame_apply_of_mem_baseSet (Module.finBasis ℝ E) hxb]
  rw [hbk]
  apply Complex.ext
  · have := congrArg (fun w : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ↦ w k) hgr0
    simpa using this
  · have := congrArg (fun w : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ↦ w k) hgi0
    simpa using this

/-- **Chain rule for `HasDistributionalExtDeriv`** on a smooth Riemannian manifold:
for any globally `C¹` Lipschitz map `F : ℂ → ℂ` with `F 0 = 0`,
`d(F ∘ u) = (DF ∘ u) ∘ du`. -/
theorem HasDistributionalExtDeriv.comp_contDiff
    {F : ℂ → ℂ} {C : ℝ≥0} (hF : ContDiff ℝ 1 F)
    (hC : ∀ z, ‖fderiv ℝ F z‖ ≤ (C : ℝ)) (hF0 : F 0 = 0)
    {u : M → ℂ} {η : (x : M) → TangentSpace I x →L[ℝ] ℂ}
    (h : HasDistributionalExtDeriv I u η) :
    HasDistributionalExtDeriv I (fun x ↦ F (u x))
      (fun x ↦ (fderiv ℝ F (u x)).comp (η x)) := by
  have hlip : LipschitzWith C F :=
    lipschitzWith_of_nnNorm_fderiv_le (hF.differentiable one_ne_zero)
      (fun z ↦ by rw [← NNReal.coe_le_coe, coe_nnNorm]; exact hC z)
  have hFu_loc : LocallyIntegrable (fun x ↦ F (u x)) (riemannianVolume I M) := by
    rw [locallyIntegrable_iff]
    intro K hK
    have huK := h.1.integrableOn_isCompact hK
    refine (huK.norm.const_mul (C : ℝ)).mono'
      (hF.continuous.comp_aestronglyMeasurable huK.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
    have := hlip.dist_le_mul (u x) 0
    simpa only [hF0, dist_zero_right, NNReal.coe_nonneg] using this
  have hFη_loc : IsLocallyIntegrableOneForm I (fun x ↦ (fderiv ℝ F (u x)).comp (η x)) := by
    rw [isLocallyIntegrableOneForm_def, locallyIntegrable_iff]
    intro K hK
    have hηK := h.2.1.integrableOn_isCompact hK
    have huK := h.1.integrableOn_isCompact hK
    have hmeas : AEStronglyMeasurable
        (fun x ↦ WithLp.toLp 2 (fun i : Fin (Module.finrank ℝ E) ↦
          fderiv ℝ F (u x) (η x (borelOrthonormalFrame I M x i))))
        ((riemannianVolume I M).restrict K) := by
      refine aestronglyMeasurable_toLp_fin fun i ↦ ?_
      have h1 : AEStronglyMeasurable (fun x ↦ fderiv ℝ F (u x))
          ((riemannianVolume I M).restrict K) :=
        (hF.continuous_fderiv one_ne_zero).comp_aestronglyMeasurable huK.aestronglyMeasurable
      have h2 : AEStronglyMeasurable (fun x ↦ η x (borelOrthonormalFrame I M x i))
          ((riemannianVolume I M).restrict K) :=
        (PiLp.continuous_apply 2 (fun _ ↦ ℂ) i).comp_aestronglyMeasurable hηK.aestronglyMeasurable
      have hcont_app : Continuous (fun p : (ℂ →L[ℝ] ℂ) × ℂ ↦ p.1 p.2) :=
        (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := ℂ) (F := ℂ)).continuous
      exact hcont_app.comp_aestronglyMeasurable (h1.prodMk h2)
    refine (hηK.norm.const_mul (C : ℝ)).mono' hmeas (ae_of_all _ fun x ↦ ?_)
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
      ← Real.sqrt_sq C.coe_nonneg, ← Real.sqrt_mul (sq_nonneg _), Finset.mul_sum]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (((fderiv ℝ F (u x)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hC (u x)) (norm_nonneg _))) 2
  refine hasDistributionalExtDeriv_of_chart_weakFDeriv hFu_loc hFη_loc
    fun α W hWopen hWcompact hWclosure ↦ ?_
  have : (chartCoordMeasure E).IsAddHaarMeasure := isAddHaarMeasure_chartCoordMeasure (E := E)
  obtain ⟨uRe, uIm, huRe, huIm, hgRe, hgIm⟩ :=
    exists_w11_chart_pullback h α hWopen hWcompact hWclosure
  have hwRe := hasWeakFDerivOn_comp_w1p_pair_re ENNReal.one_ne_top hF hC hF0 uRe uIm
  have hwIm := hasWeakFDerivOn_comp_w1p_pair_im ENNReal.one_ne_top hF hC hF0 uRe uIm
  have hpair_val : ∀ᵐ y ∂(chartCoordMeasure E).restrict
      (chartOpen (I := I) α hWopen (subset_closure.trans hWclosure)),
      (W1p.value uRe y : ℂ) + Complex.I * (W1p.value uIm y : ℂ) =
        u ((extChartAt I α).symm ((chartEquivE E).symm y)) := by
    filter_upwards [huRe, huIm] with y h1 h2
    rw [h1, h2]
    apply Complex.ext <;> simp
  have hcomp_deriv (z w : ℂ) :
      fderiv ℝ F z w = w.re • fderiv ℝ F z 1 + w.im • fderiv ℝ F z Complex.I := by
    have hw : w = w.re • (1 : ℂ) + w.im • Complex.I := by
      apply Complex.ext <;> simp [Complex.real_smul]
    conv_lhs => rw [hw, map_add, map_smul, map_smul]
  constructor
  · refine (hwRe.congr_ae
      (hpair_val.mono fun _ hy ↦ congrArg (fun z ↦ (F z).re) hy)).congr_ae_deriv ?_
    filter_upwards [hpair_val, hgRe, hgIm] with y hv hgr hgi
    ext v
    simp only [innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Pi.star_apply, star_trivial, compGradRe_def, hv, hgr, hgi]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    rw [ContinuousLinearMap.comp_apply]
    have := congrArg Complex.re (hcomp_deriv (u ((extChartAt I α).symm ((chartEquivE E).symm y)))
      (η ((extChartAt I α).symm ((chartEquivE E).symm y))
        (chartLocalFrame (I := I) α k ((extChartAt I α).symm ((chartEquivE E).symm y)))))
    simpa [Complex.real_smul, mul_comm] using this.symm
  · refine (hwIm.congr_ae
      (hpair_val.mono fun _ hy ↦ congrArg (fun z ↦ (F z).im) hy)).congr_ae_deriv ?_
    filter_upwards [hpair_val, hgRe, hgIm] with y hv hgr hgi
    ext v
    simp only [innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Pi.star_apply, star_trivial, compGradIm_def, hv, hgr, hgi]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    rw [ContinuousLinearMap.comp_apply]
    have := congrArg Complex.im (hcomp_deriv (u ((extChartAt I α).symm ((chartEquivE E).symm y)))
      (η ((extChartAt I α).symm ((chartEquivE E).symm y))
        (chartLocalFrame (I := I) α k ((extChartAt I α).symm ((chartEquivE E).symm y)))))
    simpa [Complex.real_smul, mul_comm] using this.symm

/-- **Unit-circle level set identity on manifolds**: for `HasDistributionalExtDeriv I u η`,
almost everywhere on `{x | ‖u x‖ = 1}` the radial derivative vanishes: `⟪u x, η x v⟫_ℝ = 0` for
every tangent vector `v : TangentSpace I x`. -/
theorem HasDistributionalExtDeriv.radial_deriv_ae_eq_zero_on_unit_circle
    {u : M → ℂ} {η : (x : M) → TangentSpace I x →L[ℝ] ℂ}
    (h : HasDistributionalExtDeriv I u η) :
    ∀ᵐ x ∂riemannianVolume I M, ‖u x‖ = 1 →
      ∀ v : TangentSpace I x, ⟪u x, η x v⟫_ℝ = 0 := by
  refine ae_of_chart_ae (I := I) fun α W hWopen hWcompact hWclosure ↦ ?_
  have : (chartCoordMeasure E).IsAddHaarMeasure := isAddHaarMeasure_chartCoordMeasure (E := E)
  obtain ⟨uRe, uIm, huRe, huIm, hgRe, hgIm⟩ :=
    exists_w11_chart_pullback h α hWopen hWcompact hWclosure
  have hunit := radial_grad_ae_eq_zero_on_unit_circle_w1p ENNReal.one_ne_top uRe uIm
  have hWsub : W ⊆ (extChartAt I α).source := subset_closure.trans hWclosure
  filter_upwards [ae_restrict_mem (chartOpen (I := I) α hWopen hWsub).isOpen.measurableSet,
    huRe, huIm, hgRe, hgIm, hunit] with y hyΩ hvr hvi hgr hgi hu1
  set x := (extChartAt I α).symm ((chartEquivE E).symm y)
  intro hnorm v
  have hxW : x ∈ W := by
    obtain ⟨z, ⟨x', hx'W, rfl⟩, rfl⟩ := hyΩ
    simpa only [x, ContinuousLinearEquiv.symm_apply_apply,
      (extChartAt I α).left_inv (hWsub hx'W)] using hx'W
  have hxb : x ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I := I)]
    exact hWsub hxW
  have hcomb : (W1p.value uRe y : ℂ) + Complex.I * (W1p.value uIm y : ℂ) = u x := by
    rw [hvr, hvi]; apply Complex.ext <;> simp
  have hrad0 := hu1 (by rwa [hcomb])
  rw [hvr, hvi, hgr, hgi] at hrad0
  let e := trivializationAt E (TangentSpace I) α
  let b := e.basisAt (Module.finBasis ℝ E) hxb
  rw [← b.sum_repr v, map_sum, inner_sum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [map_smul, real_inner_smul_right]
  have hbk : b k = chartLocalFrame (I := I) α k x := by
    rw [chartLocalFrame_def, e.localFrame_apply_of_mem_baseSet (Module.finBasis ℝ E) hxb]
  have hk0 := congrArg (fun w : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ↦ w k) hrad0
  have hin : ⟪u x, η x (b k)⟫_ℝ = (u x).re * (η x (b k)).re + (u x).im * (η x (b k)).im := by
    rw [Complex.inner]; simp [Complex.mul_re]; ring
  rw [hin, hbk]
  have hk0' : (u x).re * (η x (chartLocalFrame (I := I) α k x)).re +
      (u x).im * (η x (chartLocalFrame (I := I) α k x)).im = 0 := by
    simpa [smul_eq_mul] using hk0
  rw [hk0', mul_zero]

/-- **Complex radial truncation of distributional exterior derivatives** on a smooth Riemannian
manifold: if `HasDistributionalExtDeriv I u η`, then `P(u) = complexRadialTrunc ∘ u` has
distributional exterior derivative `x ↦ (complexRadialTruncDeriv (u x)).comp (η x)`. -/
theorem HasDistributionalExtDeriv.radialTrunc
    {u : M → ℂ} {η : (x : M) → TangentSpace I x →L[ℝ] ℂ}
    (h : HasDistributionalExtDeriv I u η) :
    HasDistributionalExtDeriv I (fun x ↦ complexRadialTrunc (u x))
      (fun x ↦ (complexRadialTruncDeriv (u x)).comp (η x)) := by
  have hPu_loc : LocallyIntegrable (fun x ↦ complexRadialTrunc (u x)) (riemannianVolume I M) := by
    rw [locallyIntegrable_iff]
    intro K hK
    have huK := h.1.integrableOn_isCompact hK
    have hcont : Continuous complexRadialTrunc := by
      have hlip : LipschitzWith 1 complexRadialTrunc := by
        refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
        rw [NNReal.coe_one, one_mul]
        exact le_of_tendsto_of_tendsto
          (tendsto_radialTruncApprox z₁ |>.dist (tendsto_radialTruncApprox z₂))
          tendsto_const_nhds (Eventually.of_forall fun n ↦ by
            simpa using (lipschitzWith_radialTruncApprox n).dist_le_mul z₁ z₂)
      exact hlip.continuous
    refine huK.norm.mono' (hcont.comp_aestronglyMeasurable huK.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ norm_complexRadialTrunc_le (u x))
  have hPη_loc : IsLocallyIntegrableOneForm I
      (fun x ↦ (complexRadialTruncDeriv (u x)).comp (η x)) := by
    rw [isLocallyIntegrableOneForm_def, locallyIntegrable_iff]
    intro K hK
    have hηK := h.2.1.integrableOn_isCompact hK
    have huK := h.1.integrableOn_isCompact hK
    have hmeas : AEStronglyMeasurable
        (fun x ↦ WithLp.toLp 2 (fun i : Fin (Module.finrank ℝ E) ↦
          complexRadialTruncDeriv (u x) (η x (borelOrthonormalFrame I M x i))))
        ((riemannianVolume I M).restrict K) := by
      refine aestronglyMeasurable_toLp_fin fun i ↦ ?_
      exact aestronglyMeasurable_iff_aemeasurable.mpr
        (measurable_complexRadialTruncDeriv_apply.comp_aemeasurable
          (huK.aestronglyMeasurable.prodMk
            ((PiLp.continuous_apply 2 (fun _ ↦ ℂ) i).comp_aestronglyMeasurable
              hηK.aestronglyMeasurable)).aemeasurable)
    refine hηK.norm.mono' hmeas (ae_of_all _ fun x ↦ ?_)
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
    exact pow_le_pow_left₀ (norm_nonneg _)
      (norm_complexRadialTruncDeriv_apply_le (u x) _) 2
  refine ⟨hPu_loc, hPη_loc, fun X hX hXc ↦ ?_⟩
  have hFn : ∀ n : ℕ, HasDistributionalExtDeriv I (fun x ↦ radialTruncApprox n (u x))
      (fun x ↦ (fderiv ℝ (radialTruncApprox n) (u x)).comp (η x)) := fun n ↦
    h.comp_contDiff (C := 1) ((contDiff_radialTruncApprox n).of_le (by simp))
      (fun z ↦ by simpa using norm_fderiv_radialTruncApprox_le_one n z)
      (radialTruncApprox_zero n)
  have hunit := h.radial_deriv_ae_eq_zero_on_unit_circle
  have hdiv_cont : Continuous (fun x ↦ (divergence I X x : ℂ)) :=
    Complex.continuous_ofReal.comp
      (contMDiff_divergence (n := 0) (m := 2) (k := 1) (by norm_num) (by norm_num)
        (by simpa using hX.of_le (by simp))).continuous
  have hdiv_supp : HasCompactSupport (fun x ↦ (divergence I X x : ℂ)) :=
    (hXc.divergence I).comp_left Complex.ofReal_zero
  have hlhs_dom : Integrable (fun x ↦ ‖η x (X x)‖) (riemannianVolume I M) := by
    have hsupp : HasCompactSupport (fun x ↦ η x (X x)) :=
      hXc.of_isClosed_subset (isClosed_tsupport _) (closure_mono fun x hx ↦
        Function.mem_support.mpr fun h0 ↦
          Function.mem_support.mp hx (by
            have h0' : X x = (0 : TangentSpace I x) := h0
            rw [h0', map_zero]))
    exact ((integrableOn_iff_integrable_of_support_subset (subset_tsupport _)).mp
      ((h.2.1.locallyIntegrable_apply hX).integrableOn_isCompact hsupp)).norm
  have hrhs_dom : Integrable (fun x ↦ ‖u x * (divergence I X x : ℂ)‖) (riemannianVolume I M) := by
    have hint : Integrable (fun x ↦ u x * (divergence I X x : ℂ)) (riemannianVolume I M) := by
      simpa only [smul_eq_mul, mul_comm] using
        h.1.integrable_smul_left_of_hasCompactSupport hdiv_cont hdiv_supp
    exact hint.norm
  have hlim_lhs : Tendsto (fun n ↦ ∫ x, fderiv ℝ (radialTruncApprox n) (u x) (η x (X x))
        ∂riemannianVolume I M) atTop
      (𝓝 (∫ x, complexRadialTruncDeriv (u x) (η x (X x)) ∂riemannianVolume I M)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖η x (X x)‖)
      (fun n ↦ ?_) hlhs_dom (fun n ↦ ae_of_all _ fun x ↦
        norm_fderiv_radialTruncApprox_apply_le n (u x) (η x (X x))) ?_
    · have hsupp : HasCompactSupport (fun x ↦ fderiv ℝ (radialTruncApprox n) (u x) (η x (X x))) :=
        hXc.of_isClosed_subset (isClosed_tsupport _) (closure_mono fun x hx ↦
          Function.mem_support.mpr fun h0 ↦
            Function.mem_support.mp hx (by
              have h0' : X x = (0 : TangentSpace I x) := h0
              rw [h0', map_zero, map_zero]))
      have hint := (integrableOn_iff_integrable_of_support_subset (subset_tsupport _)).mp
        (((hFn n).2.1.locallyIntegrable_apply hX).integrableOn_isCompact hsupp)
      exact hint.aestronglyMeasurable
    · filter_upwards [hunit] with x hx
      refine tendsto_fderiv_radialTruncApprox_apply_of_ne_or_orth ?_
      by_cases h1 : ‖u x‖ = 1
      · exact Or.inr (hx h1 (X x))
      · exact Or.inl h1
  have hlim_rhs : Tendsto (fun n ↦ -∫ x, radialTruncApprox n (u x) * (divergence I X x : ℂ)
        ∂riemannianVolume I M) atTop
      (𝓝 (-∫ x, complexRadialTrunc (u x) * (divergence I X x : ℂ) ∂riemannianVolume I M)) := by
    refine Tendsto.neg (tendsto_integral_of_dominated_convergence
      (fun x ↦ ‖u x * (divergence I X x : ℂ)‖) (fun n ↦ ?_) hrhs_dom
      (fun n ↦ ae_of_all _ fun x ↦ ?_)
      (ae_of_all _ fun x ↦ (tendsto_radialTruncApprox (u x)).mul_const _))
    · have hint : Integrable (fun x ↦ radialTruncApprox n (u x) * (divergence I X x : ℂ))
          (riemannianVolume I M) := by
        simpa only [smul_eq_mul, mul_comm] using
          (hFn n).1.integrable_smul_left_of_hasCompactSupport hdiv_cont hdiv_supp
      exact hint.aestronglyMeasurable
    · rw [norm_mul, norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have := (lipschitzWith_radialTruncApprox n).dist_le_mul (u x) 0
      simpa only [radialTruncApprox_zero, dist_zero_right, NNReal.coe_one, one_mul] using this
  have hlim_lhs' : Tendsto (fun n ↦ -∫ x, radialTruncApprox n (u x) * (divergence I X x : ℂ)
        ∂riemannianVolume I M) atTop
      (𝓝 (∫ x, complexRadialTruncDeriv (u x) (η x (X x)) ∂riemannianVolume I M)) :=
    hlim_lhs.congr fun n ↦ (hFn n).2.2 X hX hXc
  exact tendsto_nhds_unique hlim_lhs' hlim_rhs

end LocalityAndRadialTrunc

end TauCeti.Manifold

end
