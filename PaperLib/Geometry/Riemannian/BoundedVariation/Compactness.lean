/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.BoundedVariation.SmoothApprox

import TauCeti.Analysis.BoundedVariation.Compactness
import TauCeti.Geometry.Manifold.Riemannian.ChartCutoff
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Divergence
import TauCeti.Topology.VectorBundle.Section

/-!
# Sequential Compactness in `BV(M)` and for Sets of Bounded Perimeter

Let `(M, g)` be a compact smooth (`C^∞`) finite-dimensional Hausdorff second-countable Riemannian
manifold without boundary, equipped with its Borel `σ`-algebra and `TauCeti.riemannianVolume I M`.
Building on `PaperLib.Geometry.Riemannian.BoundedVariation.SmoothApprox`, this module proves:
1. sequential `L¹(M)` compactness of norm-bounded sequences in `BV(M)`
   (`RiemannianBV.exists_subseq_tendsto_L1_of_bdd_memBV`);
2. sequential measure compactness of families of sets with uniformly bounded perimeter
   (`RiemannianBV.exists_subseq_tendsto_symmDiff_of_perimeter_le`);
3. concrete non-degenerate realizations on the round unit `2`-sphere `S²`
   (`RiemannianBV.hasFinitePerimeter_upperHemisphere_sphereTwo`,
   `RiemannianBV.exists_subseq_tendsto_L1_sphereTwo_witness`,
   `RiemannianBV.exists_subseq_tendsto_symmDiff_sphereTwo_witness`).
-/

public section
noncomputable section
open Bundle ContinuousLinearMap Filter Function MeasureTheory Metric Module Set
  TauCeti TauCeti.Manifold Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal symmDiff Topology

namespace RiemannianBV

section ChartHelpers
private abbrev EucModel (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  EuclideanSpace ℝ (Fin (finrank ℝ E))
local notation "trivAt" => trivializationAt

private def chartIso {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] (p : M) : E ≃L[ℝ] EucModel E :=
  let e := (trivAt E (TangentSpace I) p).continuousLinearEquivAt ℝ p
    (FiberBundle.mem_baseSet_trivializationAt' p)
  have : FiniteDimensional ℝ (TangentSpace I p) := e.symm.toLinearEquiv.finiteDimensional
  e.symm.trans (((stdOrthonormalBasis ℝ (TangentSpace I p)).reindex
    (finCongr e.toLinearEquiv.finrank_eq)).repr.toContinuousLinearEquiv)

private lemma inner_chartIso_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] (p : M) (v w : E) :
    ⟪chartIso I p v, chartIso I p w⟫_ℝ = ⟪(trivAt E (TangentSpace I) p).symmL ℝ p v,
      (trivAt E (TangentSpace I) p).symmL ℝ p w⟫_ℝ := by
  have hs := Bundle.Trivialization.symm_continuousLinearEquivAt_eq
    (e := trivAt E (TangentSpace I) p) (R := ℝ) (FiberBundle.mem_baseSet_trivializationAt' p)
  dsimp only [chartIso, ContinuousLinearEquiv.trans_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  rw [LinearIsometryEquiv.inner_map_map, congrFun hs v, congrFun hs w]

attribute [irreducible] chartIso

attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

private lemma lintegral_chartIso_addHaar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (p : M) (Φ : E → ℝ≥0∞) :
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

private lemma integrable_of_contMDiff_compact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [CompactSpace M] [SecondCountableTopology M]
    [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {g : M → ℝ} (hg : Continuous g) : Integrable g (riemannianVolume I M) := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  exact hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma integrable_mul_mvfderiv_compact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [CompactSpace M] [SecondCountableTopology M]
    [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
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

end ChartHelpers

/-! ### Sequential Compactness of `BV(M)` and of Sets of Bounded Perimeter -/

section Compactness
attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [SecondCountableTopology M]
  [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

local instance instRiemBVCompactnessContBundle :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)

/-- **Sequential compactness of `BV(M)` in `L¹(M)`**: every sequence `f : ℕ → M → ℝ` in `BV(M)`
with uniformly bounded `L¹`-norm plus total variation admits a subsequence converging in `L¹(M)`
to a limit `g ∈ BV(M)` satisfying `V[g] ≤ liminf V[f (φ j)]`. -/
theorem exists_subseq_tendsto_L1_of_bdd_memBV {f : ℕ → M → ℝ} {B : ℝ}
    (hf : ∀ k, MemBV I M (f k))
    (hbdd : ∀ k, (∫ x, |f k x| ∂riemannianVolume I M) +
      (totalVariation I M (f k)).toReal ≤ B) :
    ∃ g : M → ℝ, MemBV I M g ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun j ↦ ∫ x, |f (φ j) x - g x| ∂riemannianVolume I M) atTop (𝓝 0) ∧
      Tendsto (fun j ↦ eLpNorm (f (φ j) - g) 1 (riemannianVolume I M)) atTop (𝓝 0) ∧
      totalVariation I M g ≤ liminf (fun j ↦ totalVariation I M (f (φ j))) atTop := by
  classical
  let vol := riemannianVolume I M
  have hB0 : 0 ≤ B := (add_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)
    ENNReal.toReal_nonneg).trans (hbdd 0)
  choose ψ hψ_sm hψ_err using fun k : ℕ ↦
    exists_contMDiff_approx_memBV (hf k) (show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity)
  have h1_le (k : ℕ) : 1 / ((k : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  have hψ_L1_le (k : ℕ) : ∫⁻ x, ‖ψ k x‖ₑ ∂vol ≤ ENNReal.ofReal (B + 1) := by
    have hψ_i := integrable_of_contMDiff_compact (I := I) (hψ_sm k).continuous
    rw [← ofReal_integral_norm_eq_lintegral_eNorm hψ_i]
    refine ENNReal.ofReal_le_ofReal ?_
    have htri : ∫ x, ‖ψ k x‖ ∂vol ≤ (∫ x, |f k x| ∂vol) + ∫ x, |f k x - ψ k x| ∂vol := by
      have ha : Integrable (fun x ↦ |f k x|) vol := (hf k).integrable.abs
      have hb : Integrable (fun x ↦ |f k x - ψ k x|) vol := ((hf k).integrable.sub hψ_i).abs
      rw [← integral_add ha hb]
      refine integral_mono hψ_i.norm (ha.add hb) fun x ↦ ?_
      change |ψ k x| ≤ |f k x| + |f k x - ψ k x|
      calc |ψ k x| = |f k x - (f k x - ψ k x)| := by ring_nf
        _ ≤ |f k x| + |f k x - ψ k x| := abs_sub _ _
    have := (hψ_err k).le.trans (h1_le k); have := hbdd k
    linarith [abs_nonneg ((totalVariation I M (f k)).toReal - (totalVariation I M (ψ k)).toReal),
      ENNReal.toReal_nonneg (a := totalVariation I M (f k))]
  have hψ_grad_le (k : ℕ) : ∫⁻ x, ‖mgradient I (ψ k) x‖ₑ ∂vol ≤ ENNReal.ofReal (B + 1) := by
    rw [← totalVariation_eq_lintegral_mgradient_of_contMDiff ((hψ_sm k).of_le (by simp)),
      ← ENNReal.ofReal_toReal
        ((memBV_of_contMDiff ((hψ_sm k).of_le (by simp))).totalVariation_lt_top.ne)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := (hψ_err k).le.trans (h1_le k); have := hbdd k
    have := neg_abs_le ((totalVariation I M (f k)).toReal - (totalVariation I M (ψ k)).toReal)
    linarith [integral_nonneg (μ := vol) fun x ↦ abs_nonneg (f k x),
      integral_nonneg (μ := vol) fun x ↦ abs_nonneg (f k x - ψ k x)]
  choose C₁ hC₁ r hr hrt hball_spec using
    fun c : M ↦ exists_ball_norm_fderiv_le_and_chartVolumeDensity_mem_Ioo (I := I) (M := M) c
  let b (c : M) : ContDiffBump (extChartAt I c c) :=
    ⟨r c / 4, r c / 2, by positivity [hr c], by linarith [hr c]⟩
  let W (c : M) : Set M :=
    (extChartAt I c).source ∩ extChartAt I c ⁻¹' ball (extChartAt I c c) (b c).rIn
  obtain ⟨t, ht_cover⟩ := isCompact_univ.elim_finite_subcover W
    (fun c ↦ isOpen_extChartAt_preimage' c isOpen_ball)
    fun c _ ↦ mem_iUnion.mpr ⟨c, mem_extChartAt_source c, mem_ball_self (b c).rIn_pos⟩
  let Fc (c : M) (u : M → ℝ) (y : EucModel E) : ℝ :=
    b c ((chartIso I c).symm y) * u ((extChartAt I c).symm ((chartIso I c).symm y))
  have hFc_diff (c : M) (k : ℕ) : ContDiff ℝ 1 (Fc c (ψ k)) :=
    ((b c).contDiff_mul_comp_extChartAt_symm
      ((closedBall_subset_ball (by dsimp [b]; linarith [hr c])).trans (hrt c))
      ((hψ_sm k).of_le (by simp))).comp (chartIso I c).symm.contDiff
  have hFc_supp (c : M) (u : M → ℝ) {y : EucModel E}
      (hy : y ∉ chartIso I c '' closedBall (extChartAt I c c) (b c).rOut) : Fc c u y = 0 :=
    mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport
      ((b c).tsupport_eq ▸ fun h ↦ hy ⟨_, h, (chartIso I c).apply_symm_apply y⟩)) _
  have hFc_int (c : M) (k : ℕ) : Integrable (Fc c (ψ k)) volume :=
    (hFc_diff c k).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.intro ((isCompact_closedBall _ _).image (chartIso I c).continuous)
        fun _ hy ↦ hFc_supp c (ψ k) hy)
  have hcpt (c : M) : IsCompact
      (closure {g : Lp ℝ 1 volume | ∃ v ∈ range (fun k ↦ Fc c (ψ k)), g =ᵐ[volume] id v}) := by
    obtain ⟨Gc, hGc⟩ :=
      (((b c).contDiff.continuous_fderiv one_ne_zero).norm).bddAbove_range_of_hasCompactSupport
        ((b c).hasCompactSupport.fderiv ℝ).norm
    let mc : ℝ := chartVolumeDensity (I := I) c c / 2
    have hmc : 0 < mc := div_pos (chartVolumeDensity_pos (I := I) c
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) c)) two_pos
    let Mc : ℝ≥0∞ := ENNReal.ofReal (chartVolumeDensity (I := I) c c) *
      (ENNReal.ofReal mc⁻¹ * ENNReal.ofReal (B + 1))
    let Bc : ℝ≥0∞ := ‖((chartIso I c).symm : EucModel E →L[ℝ] E)‖ₑ *
      (ENNReal.ofReal (chartVolumeDensity (I := I) c c) * (ENNReal.ofReal mc⁻¹ *
        (ENNReal.ofReal (C₁ c) * ENNReal.ofReal (B + 1) +
          ENNReal.ofReal Gc * ENNReal.ofReal (B + 1))))
    have hS_norm : ∀ v ∈ range (fun k ↦ Fc c (ψ k)), ∫⁻ y, ‖id v y‖ₑ ∂volume ≤ Mc := by
      rintro _ ⟨k, rfl⟩
      rw [show (fun y ↦ ‖id (Fc c (ψ k)) y‖ₑ) = fun y ↦ ‖b c ((chartIso I c).symm y) *
          ψ k ((extChartAt I c).symm ((chartIso I c).symm y))‖ₑ from rfl,
        lintegral_chartIso_addHaar c fun z ↦ ‖b c z * ψ k ((extChartAt I c).symm z)‖ₑ]
      refine mul_le_mul_of_nonneg_left ((setLIntegral_eq_of_support_subset fun z hz ↦
        closedBall_subset_ball (by change r c / 2 < r c; linarith [hr c])
          ((b c).tsupport_eq ▸ subset_tsupport _
            fun h0 ↦ hz (by simp only [h0, zero_mul, eNorm_zero]))).symm.trans_le
        ((setLIntegral_mono' measurableSet_ball fun z _ ↦ by
          rw [eNorm_mul, ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (b c).nonneg]
          exact mul_le_of_le_one_left bot_le (ENNReal.ofReal_le_one.mpr (b c).le_one)).trans
          ((setLIntegral_comp_extChartAt_symm_le_mul_lintegral c isOpen_ball (hrt c) hmc
            (fun z hz ↦ (hball_spec c z hz).2.1.le) fun x ↦ ‖ψ k x‖ₑ).trans
            (mul_le_mul_of_nonneg_left (hψ_L1_le k) bot_le)))) bot_le
    have hS_var : ∀ v ∈ range (fun k ↦ Fc c (ψ k)), totalVariationOn volume ⊤ (id v) ≤ Bc := by
      rintro _ ⟨k, rfl⟩; change totalVariationOn volume ⊤ (Fc c (ψ k)) ≤ Bc
      have hwE_diff : ContDiff ℝ 1 (fun z ↦ b c z * ψ k ((extChartAt I c).symm z)) :=
        (b c).contDiff_mul_comp_extChartAt_symm
          ((closedBall_subset_ball (by dsimp [b]; linarith [hr c])).trans (hrt c))
          ((hψ_sm k).of_le (by simp))
      let Lc : EucModel E →L[ℝ] E := (chartIso I c).symm
      rw [(hFc_diff c k).locallyLipschitz.locallyLipschitzOn
        |>.totalVariationOn_eq_setLIntegral_enorm_fderiv
          (μ := volume) (Ω := ⊤), TopologicalSpace.Opens.coe_top, setLIntegral_univ]
      have hfd_le (y : EucModel E) : ‖fderiv ℝ (Fc c (ψ k)) y‖ₑ ≤
          ‖Lc‖ₑ * ‖fderiv ℝ (fun z ↦ b c z * ψ k ((extChartAt I c).symm z)) (Lc y)‖ₑ := by
        rw [show Fc c (ψ k) = (fun z ↦ b c z * ψ k ((extChartAt I c).symm z)) ∘ Lc from rfl,
          ((hwE_diff.differentiable one_ne_zero _).hasFDerivAt.comp y Lc.hasFDerivAt).fderiv,
          ← ofReal_norm]
        refine (ENNReal.ofReal_le_ofReal (ContinuousLinearMap.opNorm_comp_le _ _)).trans_eq ?_
        rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm, mul_comm]
      refine (lintegral_mono hfd_le).trans ?_
      rw [lintegral_const_mul' _ _ eNorm_ne_top]
      change ‖Lc‖ₑ * ∫⁻ y, ‖fderiv ℝ (fun z ↦ b c z * ψ k ((extChartAt I c).symm z))
          ((chartIso I c).symm y)‖ₑ ∂volume ≤ Bc
      rw [lintegral_chartIso_addHaar c fun z ↦
        ‖fderiv ℝ (fun z ↦ b c z * ψ k ((extChartAt I c).symm z)) z‖ₑ]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ bot_le) bot_le
      have hcut := (b c).lintegral_enorm_fderiv_mul_comp_extChartAt_symm_rpow_le
        (closedBall_subset_ball (by dsimp [b]; linarith [hr c])) (hrt c)
        (fun z hz ↦ (hball_spec c z hz).1) hmc (fun z hz ↦ (hball_spec c z hz).2.1.le)
        (fun z ↦ hGc (mem_range_self z)) ((hψ_sm k).of_le (by simp)) le_rfl
      simp only [sub_self, ENNReal.rpow_zero, one_mul, ENNReal.rpow_one] at hcut
      exact hcut.trans (mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left (hψ_grad_le k) bot_le)
          (mul_le_mul_of_nonneg_left (hψ_L1_le k) bot_le)) bot_le)
    refine (totallyBounded_of_lintegral_le_of_totalVariationOn_le (M := Mc) (B := Bc)
      ((isCompact_closedBall (extChartAt I c c) (b c).rOut).image (chartIso I c).continuous
        ).isBounded
      (by dsimp [Mc]; finiteness) (by dsimp [Bc]; finiteness) ?_ ?_ ?_
      ).closure.isCompact_of_isClosed isClosed_closure
    · rintro g ⟨_, ⟨k, rfl⟩, hg⟩
      exact hg.mono fun y hy hyL ↦ by rw [hy]; exact hFc_supp c (ψ k) hyL
    · rintro g ⟨v, hv, hg⟩
      exact (lintegral_congr_ae (hg.mono fun y hy ↦ by rw [hy])).le.trans (hS_norm v hv)
    · rintro g ⟨v, hv, hg⟩
      rw [totalVariationOn_congr_ae (ae_restrict_of_ae hg)]; exact hS_var v hv
  let x_prod (k : ℕ) (c : t) : Lp ℝ 1 volume :=
    (memLp_one_iff_integrable.mpr (hFc_int c.1 k)).toLp (Fc c.1 (ψ k))
  obtain ⟨_, -, φ, hφ, hlim_prod⟩ :=
    (isCompact_univ_pi fun c : t ↦ hcpt c.1).tendsto_subseq (x := x_prod)
      fun k c _ ↦ subset_closure ⟨Fc c.1 (ψ k), mem_range_self k, MemLp.coeFn_toLp _⟩
  have hψ_memLp (k : ℕ) : MemLp (ψ k) 1 vol :=
    memLp_one_iff_integrable.mpr (integrable_of_contMDiff_compact (I := I) (hψ_sm k).continuous)
  let y_seq (j : ℕ) : Lp ℝ 1 vol := (hψ_memLp (φ j)).toLp (ψ (φ j))
  have hy_cauchy : CauchySeq y_seq := by
    have hprod_edist : Tendsto (fun p : ℕ × ℕ ↦
        ∑ c ∈ t.attach, ENNReal.ofReal 2 * edist (x_prod (φ p.1) c) (x_prod (φ p.2) c))
        atTop (𝓝 0) := by
      have hterm (c : t) : Tendsto (fun p : ℕ × ℕ ↦
          ENNReal.ofReal 2 * edist (x_prod (φ p.1) c) (x_prod (φ p.2) c)) atTop (𝓝 0) := by
        have hc := (ENNReal.continuous_ofReal.tendsto 0).comp (cauchySeq_iff_tendsto_dist_atTop_0.mp
          (tendsto_pi_nhds.mp hlim_prod c).cauchySeq)
        have hed0 : Tendsto (fun p : ℕ × ℕ ↦
            edist (x_prod (φ p.1) c) (x_prod (φ p.2) c)) atTop (𝓝 0) := by
          simpa only [Function.comp_def, edist_dist, ENNReal.ofReal_zero] using hc
        simpa only [mul_zero] using ENNReal.Tendsto.const_mul hed0 (.inr ENNReal.ofReal_ne_top)
      simpa only [Finset.sum_const_zero] using tendsto_finsetSum t.attach fun c _ ↦ hterm c
    have hed_lim : Tendsto (fun p : ℕ × ℕ ↦ edist (y_seq p.1) (y_seq p.2)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hprod_edist
        (fun _ ↦ bot_le) fun p ↦ ?_
      have hbi (u : Finset M) : ∫⁻ x in ⋃ c ∈ u, W c, ‖ψ (φ p.1) x - ψ (φ p.2) x‖ₑ ∂vol ≤
          ∑ c ∈ u, ∫⁻ x in W c, ‖ψ (φ p.1) x - ψ (φ p.2) x‖ₑ ∂vol := by
        induction u using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
          exact (lintegral_union_le _ _ _).trans (add_le_add le_rfl ih)
      rw [Lp.edist_toLp_toLp, eLpNorm_one_eq_lintegral_eNorm
        (((hψ_memLp (φ p.1)).sub (hψ_memLp (φ p.2))).aestronglyMeasurable)]
      calc ∫⁻ x, ‖(ψ (φ p.1) - ψ (φ p.2)) x‖ₑ ∂vol
          ≤ ∫⁻ x in ⋃ c ∈ t, W c, ‖ψ (φ p.1) x - ψ (φ p.2) x‖ₑ ∂vol := by
            rw [← setLIntegral_univ]; exact lintegral_mono_set ht_cover
        _ ≤ ∑ c ∈ t.attach, ∫⁻ x in W c.1, ‖ψ (φ p.1) x - ψ (φ p.2) x‖ₑ ∂vol :=
            (hbi t).trans_eq (Finset.sum_attach t fun c ↦
              ∫⁻ x in W c, ‖ψ (φ p.1) x - ψ (φ p.2) x‖ₑ ∂vol).symm
        _ ≤ ∑ c ∈ t.attach, ENNReal.ofReal 2 * edist (x_prod (φ p.1) c) (x_prod (φ p.2) c) := by
            refine Finset.sum_le_sum fun c _ ↦ ?_
            have hrin : ball (extChartAt I c.1 c.1) (b c.1).rIn ⊆
                ball (extChartAt I c.1 c.1) (r c.1) :=
              ball_subset_ball (by dsimp [b]; linarith [hr c.1])
            have h1 :=
              (b c.1).setLIntegral_inter_preimage_le_mul_setLIntegral_mul_comp_extChartAt_symm
              (hrin.trans (hrt c.1)) (fun z hz ↦ (hball_spec c.1 z (hrin hz)).2.2.le)
              (fun x ↦ ψ (φ p.1) x - ψ (φ p.2) x) (fun v ↦ ‖v‖ₑ)
            rw [Lp.edist_toLp_toLp, eLpNorm_one_eq_lintegral_eNorm
              (((hFc_int c.1 (φ p.1)).sub (hFc_int c.1 (φ p.2))).aestronglyMeasurable)]
            refine h1.trans ?_
            rw [ENNReal.ofReal_mul zero_le_two, mul_assoc]
            refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
              (setLIntegral_le_lintegral _ _) bot_le).trans_eq ?_) bot_le
            rw [← lintegral_chartIso_addHaar c.1]
            exact lintegral_congr fun y ↦ by
              dsimp only [Fc, Pi.sub_apply]; rw [← mul_sub]
    exact cauchySeq_iff_tendsto_dist_atTop_0.mpr
      (((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hed_lim).congr fun p ↦
        (Lp.dist_edist (y_seq p.1) (y_seq p.2)).symm)
  obtain ⟨g_Lp, hg_lim⟩ := cauchySeq_tendsto_of_complete hy_cauchy
  let g : M → ℝ := g_Lp
  have hg_int : Integrable g vol := memLp_one_iff_integrable.mp (Lp.memLp g_Lp)
  have hψ_g_eLp : Tendsto (fun j ↦ eLpNorm (ψ (φ j) - g) 1 vol) atTop (𝓝 0) :=
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' y_seq g_Lp).mp hg_lim).congr fun j ↦
      eLpNorm_congr_ae ((MemLp.coeFn_toLp _).sub .rfl)
  have hf_ψ_eLp : Tendsto (fun j ↦ eLpNorm (f (φ j) - ψ (φ j)) 1 vol) atTop (𝓝 0) := by
    have h1_sub : Tendsto (fun j : ℕ ↦ ENNReal.ofReal (1 / ((φ j : ℝ) + 1))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp
          (((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).comp hφ.tendsto_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1_sub (fun _ ↦ zero_le)
      fun j ↦ ?_
    have hint_j := (hf (φ j)).integrable.sub
      (integrable_of_contMDiff_compact (I := I) (hψ_sm (φ j)).continuous)
    rw [eLpNorm_one_eq_lintegral_eNorm hint_j.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hint_j]
    exact ENNReal.ofReal_le_ofReal (by simpa only [Real.norm_eq_abs, Pi.sub_apply] using
      (le_add_of_nonneg_right (abs_nonneg _)).trans (hψ_err (φ j)).le)
  have hf_g_eLp : Tendsto (fun j ↦ eLpNorm (f (φ j) - g) 1 vol) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hf_ψ_eLp.add hψ_g_eLp) (fun _ ↦ zero_le) fun j ↦ by
        rw [show f (φ j) - g = (f (φ j) - ψ (φ j)) + (ψ (φ j) - g) by ext x; simp]
        exact eLpNorm_add_le le_rfl
  have hf_g_L1 : Tendsto (fun j ↦ ∫ x, |f (φ j) x - g x| ∂vol) atTop (𝓝 0) :=
    ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hf_g_eLp).congr fun j ↦ by
      have hint := (hf (φ j)).integrable.sub hg_int
      change (eLpNorm (f (φ j) - g) 1 vol).toReal = _
      rw [eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm hint,
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
      rfl
  have htv_g := totalVariation_le_liminf_of_tendsto_integral_abs
    (.of_forall fun j ↦ (hf (φ j)).integrable) hg_int hf_g_L1
  have htv_lt_top : totalVariation I M g < ⊤ := by
    refine htv_g.trans_lt (lt_of_le_of_lt (liminf_le_of_frequently_le'
      (Frequently.of_forall fun j ↦ ?_)) (ENNReal.ofReal_lt_top (r := B)))
    rw [← ENNReal.ofReal_toReal (hf (φ j)).totalVariation_lt_top.ne]
    exact ENNReal.ofReal_le_ofReal
      ((le_add_of_nonneg_left (integral_nonneg fun _ ↦ abs_nonneg _)).trans (hbdd (φ j)))
  exact ⟨g, memBV_iff.mpr ⟨hg_int, htv_lt_top⟩, φ, hφ, hf_g_L1, hf_g_eLp, htv_g⟩

/-- **Sequential compactness for sets of bounded perimeter on a compact Riemannian manifold**:
every sequence `Ω : ℕ → Set M` of null-measurable sets with `perimeter I M (Ω k) ≤ C < ⊤` admits a
measurable finite-perimeter limit `Ω₀` and a subsequence `Ω ∘ φ` with
`riemannianVolume I M (Ω (φ j) ∆ Ω₀) → 0` and `perimeter I M Ω₀ ≤ C`. -/
theorem exists_subseq_tendsto_symmDiff_of_perimeter_le {Ω : ℕ → Set M} {C : ℝ≥0∞}
    (hΩ : ∀ k, NullMeasurableSet (Ω k) (riemannianVolume I M))
    (hC : C < ⊤) (hP : ∀ k, perimeter I M (Ω k) ≤ C) :
    ∃ Ω₀ : Set M, MeasurableSet Ω₀ ∧ HasFinitePerimeter I M Ω₀ ∧
      perimeter I M Ω₀ ≤ C ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun j ↦ riemannianVolume I M (Ω (φ j) ∆ Ω₀)) atTop (𝓝 0) := by
  let vol := riemannianVolume I M
  let u (k : ℕ) : M → ℝ := (Ω k).indicator 1
  have hu_bv (k : ℕ) : MemBV I M (u k) :=
    hasFinitePerimeter_iff.mp ((hasFinitePerimeter_iff_perimeter_lt_top (hΩ k)).mpr
      ((hP k).trans_lt hC))
  obtain ⟨g, hg_bv, φ, hφ, -, hg_eLp, -⟩ := exists_subseq_tendsto_L1_of_bdd_memBV hu_bv fun k ↦
    add_le_add ((integral_mono (hu_bv k).integrable.abs (integrable_const (1 : ℝ))
      fun x ↦ by by_cases hx : x ∈ Ω k <;> simp [u, hx]).trans
      (by rw [integral_const, smul_eq_mul, mul_one]))
      (ENNReal.toReal_mono hC.ne (by simpa only [perimeter_def] using hP k))
  let w : M → ℝ := hg_bv.integrable.aestronglyMeasurable.mk g
  let Ω₀ : Set M := {x | 1 / 2 < w x}
  have hΩ₀_meas : MeasurableSet Ω₀ := measurableSet_lt measurable_const
    hg_bv.integrable.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hpt (j : ℕ) (x : M) :
      (Ω (φ j) ∆ Ω₀).indicator (1 : M → ℝ≥0∞) x ≤ 2 * ‖u (φ j) x - w x‖ₑ := by
    have key {r : ℝ} (hr : 1 / 2 ≤ |r|) : (1 : ℝ≥0∞) ≤ 2 * ‖r‖ₑ := by
      rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
        ENNReal.one_le_ofReal]; linarith
    by_cases h₁ : x ∈ Ω (φ j) <;> by_cases h₂ : x ∈ Ω₀
    · rw [indicator_of_notMem (by simp [mem_symmDiff, h₁, h₂])]; exact bot_le
    · rw [indicator_of_mem (by simp [mem_symmDiff, h₁, h₂]), Pi.one_apply]
      have hle : w x ≤ 1 / 2 := not_lt.mp h₂
      dsimp only [u]; rw [indicator_of_mem h₁, Pi.one_apply]
      exact key (by rw [abs_of_nonneg (by linarith)]; linarith)
    · rw [indicator_of_mem (by simp [mem_symmDiff, h₁, h₂]), Pi.one_apply]
      have hlt : 1 / 2 < w x := h₂
      dsimp only [u]; rw [indicator_of_notMem h₁, zero_sub]
      exact key (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)
    · rw [indicator_of_notMem (by simp [mem_symmDiff, h₁, h₂])]; exact bot_le
  have hsymm_lim : Tendsto (fun j ↦ vol (Ω (φ j) ∆ Ω₀)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ENNReal.Tendsto.const_mul (a := (2 : ℝ≥0∞)) hg_eLp (.inr (by simp)))
      (fun _ ↦ bot_le) fun j ↦ ?_
    calc vol (Ω (φ j) ∆ Ω₀)
        = ∫⁻ x, (Ω (φ j) ∆ Ω₀).indicator 1 x ∂vol :=
          (lintegral_indicator_one₀ ((hΩ (φ j)).symmDiff hΩ₀_meas.nullMeasurableSet)).symm
      _ ≤ ∫⁻ x, 2 * ‖u (φ j) x - g x‖ₑ ∂vol := lintegral_mono_ae
          (hg_bv.integrable.aestronglyMeasurable.ae_eq_mk.mono fun x hx ↦
            by rw [hx]; exact hpt j x)
      _ = 2 * eLpNorm (u (φ j) - g) 1 vol := by
          rw [lintegral_const_mul' _ _ (by simp), eLpNorm_one_eq_lintegral_eNorm
            ((hu_bv (φ j)).integrable.sub hg_bv.integrable).aestronglyMeasurable]; rfl
  have hperim_le : perimeter I M Ω₀ ≤ C :=
    (perimeter_le_liminf (.of_forall fun j ↦ hΩ (φ j))
      hΩ₀_meas.nullMeasurableSet hsymm_lim).trans
      (liminf_le_of_frequently_le' (Frequently.of_forall fun j ↦ hP (φ j)))
  exact ⟨Ω₀, hΩ₀_meas, (hasFinitePerimeter_iff_perimeter_lt_top
    hΩ₀_meas.nullMeasurableSet).mpr (hperim_le.trans_lt hC), hperim_le, φ, hφ, hsymm_lim⟩

end Compactness

/-! ### Concrete Non-Degenerate Realizations on the Round `2`-Sphere -/

section SphereWitness
open scoped EuclideanSpace

private abbrev SphereTwo := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

local instance instRiemBVSphereTwoContBundle :
    IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
      (fun q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ TangentSpace (𝓡 2) q) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡 2) (n := ∞)

private def sphereTwoHeight (q : SphereTwo) : ℝ :=
  inner ℝ (EuclideanSpace.single 0 (1 : ℝ)) (q : EuclideanSpace ℝ (Fin 3))

private lemma contMDiff_sphereTwoHeight : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ sphereTwoHeight :=
  (innerSL ℝ _).contMDiff (n := ∞) |>.comp
    (contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin 3)) (n := 2) (m := ∞))

private def sphereTwoBump : ContDiffBump (0 : ℝ) := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩

private lemma contDiff_sphereTwoCutWeight :
    ContDiff ℝ ∞ (fun t : ℝ ↦ sphereTwoBump t / (1 - t ^ 2)) :=
  contDiff_iff_contDiffAt.2 fun t ↦ by
    by_cases ht : t ∈ ball (0 : ℝ) (7 / 8)
    · have hlt : |t| < 7 / 8 := by simpa [Real.ball_eq_Ioo, abs_lt] using ht
      exact sphereTwoBump.contDiffAt.div (contDiffAt_const.sub (contDiffAt_id.pow 2))
        (sub_ne_zero.mpr (by rw [← sq_abs]; nlinarith [abs_nonneg t]))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (Filter.eventually_of_mem
        ((isClosed_tsupport sphereTwoBump).isOpen_compl.mem_nhds fun hm ↦ ht
          (closedBall_subset_ball (by dsimp [sphereTwoBump]; norm_num)
            (sphereTwoBump.tsupport_eq ▸ hm)))
        fun s hs ↦ by simp [image_eq_zero_of_notMem_tsupport hs])

private lemma sphereTwo_height_cutoff_bound :
    ∃ W : (q : SphereTwo) → TangentSpace (𝓡 2) q,
      ContMDiff (𝓡 2) (𝓡 2).tangent ∞ (fun q ↦ (⟨q, W q⟩ : TangentBundle (𝓡 2) SphereTwo)) ∧
      ∀ k : ℕ, totalVariation (𝓡 2) SphereTwo
        (fun q ↦ Real.smoothTransition (((k : ℝ) + 4) * sphereTwoHeight q)) ≤
        ENNReal.ofReal (∫ q, |divergence (𝓡 2) W q| ∂riemannianVolume (𝓡 2) SphereTwo) := by
  let vol := riemannianVolume (𝓡 2) SphereTwo
  let W : (q : SphereTwo) → TangentSpace (𝓡 2) q := fun q ↦
    (sphereTwoBump (sphereTwoHeight q) / (1 - sphereTwoHeight q ^ 2)) •
      mgradient (𝓡 2) sphereTwoHeight q
  have hW_sm : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun q ↦ (⟨q, W q⟩ : TangentBundle (𝓡 2) SphereTwo)) := by
    have : IsManifold (𝓡 2) ((∞ : ℕ∞ω) + 1) SphereTwo := IsManifold.of_le (n := ∞) (by simp)
    exact (contDiff_sphereTwoCutWeight.contMDiff.comp contMDiff_sphereTwoHeight).smul_section
      (contMDiff_mgradient (I := 𝓡 2) (n := ∞) contMDiff_sphereTwoHeight)
  have hdivW_int : Integrable (fun q ↦ |divergence (𝓡 2) W q|) vol := by
    have : IsManifold (𝓡 2) 2 SphereTwo := IsManifold.of_le (n := ∞) (by simp)
    have : IsContMDiffRiemannianBundle (𝓡 2) 1 (EuclideanSpace ℝ (Fin 2))
        (fun q : SphereTwo ↦ TangentSpace (𝓡 2) q) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    exact (integrable_divergence (hW_sm.of_le (by simp))
      (HasCompactSupport.of_compactSpace _)).abs
  refine ⟨W, hW_sm, fun k ↦ ?_⟩
  let τ (t : ℝ) : ℝ := Real.smoothTransition (((k : ℝ) + 4) * t)
  let fk : SphereTwo → ℝ := τ ∘ sphereTwoHeight
  have hτ_diff : ContDiff ℝ ∞ τ :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
  have hfk_sm : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ fk := hτ_diff.contMDiff.comp contMDiff_sphereTwoHeight
  have hfk_bd (q : SphereTwo) : |fk q| ≤ 1 := by
    dsimp only [fk, τ, Function.comp_apply]
    rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]; exact Real.smoothTransition.le_one _
  change totalVariation (𝓡 2) SphereTwo fk ≤ ENNReal.ofReal (∫ q, |divergence (𝓡 2) W q| ∂vol)
  rw [totalVariation_eq_ofReal_integral_mgradient_of_contMDiff (hfk_sm.of_le (by simp))]
  refine ENNReal.ofReal_le_ofReal ?_
  have : IsManifold (𝓡 2) 2 SphereTwo := IsManifold.of_le (n := ∞) (by simp)
  have : IsContMDiffRiemannianBundle (𝓡 2) 1 (EuclideanSpace ℝ (Fin 2))
      (fun q : SphereTwo ↦ TangentSpace (𝓡 2) q) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hibp := integral_mul_divergence_of_hasCompactSupport_right
    (hfk_sm.of_le (by simp)) (hW_sm.of_le (by simp)) (HasCompactSupport.of_compactSpace _)
  have hgrad_le (q : SphereTwo) : ‖mgradient (𝓡 2) fk q‖ ≤ mvfderiv (𝓡 2) fk q (W q) := by
    have hd_nn : 0 ≤ deriv τ (sphereTwoHeight q) :=
      (Real.smoothTransition.monotone.comp (monotone_id.const_mul (by positivity))).deriv_nonneg
    have hgrad_fk : mgradient (𝓡 2) fk q =
        deriv τ (sphereTwoHeight q) • mgradient (𝓡 2) sphereTwoHeight q :=
      (eq_mgradient_iff.mpr fun v ↦ by
        rw [real_inner_smul_left, inner_mgradient, show fk = τ ∘ sphereTwoHeight from rfl,
          mvfderiv_scalar_comp ((contMDiff_sphereTwoHeight q).mdifferentiableAt (by simp))
            (hτ_diff.differentiable (by simp) (sphereTwoHeight q)), smul_apply, smul_eq_mul]).symm
    have hgrad_sq : ‖mgradient (𝓡 2) sphereTwoHeight q‖ ^ 2 = 1 - sphereTwoHeight q ^ 2 := by
      have hsq := norm_mgradient_inner_coe_sphere_sq (E := EuclideanSpace ℝ (Fin 3)) (n := 2)
        (EuclideanSpace.single 0 1) q
      rwa [show ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3))‖ = 1 by simp,
        one_pow] at hsq
    have hrhs : mvfderiv (𝓡 2) fk q (W q) = deriv τ (sphereTwoHeight q) *
        ((sphereTwoBump (sphereTwoHeight q) / (1 - sphereTwoHeight q ^ 2)) *
          (1 - sphereTwoHeight q ^ 2)) := by
      rw [← inner_mgradient, hgrad_fk, real_inner_smul_left, show W q =
          (sphereTwoBump (sphereTwoHeight q) / (1 - sphereTwoHeight q ^ 2)) •
            mgradient (𝓡 2) sphereTwoHeight q from rfl,
        real_inner_smul_right, real_inner_self_eq_norm_sq, hgrad_sq]
    rw [hgrad_fk, norm_smul, Real.norm_eq_abs, abs_of_nonneg hd_nn, hrhs]
    by_cases hband : |sphereTwoHeight q| ≤ 1 / 4
    · have hmem : sphereTwoHeight q ∈ closedBall (0 : ℝ) sphereTwoBump.rIn := by
        rw [Real.closedBall_eq_Icc]; dsimp [sphereTwoBump]
        exact ⟨by linarith [abs_le.mp hband], by linarith [abs_le.mp hband]⟩
      have hsq : sphereTwoHeight q ^ 2 < 1 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (sphereTwoHeight q)]
      rw [sphereTwoBump.one_of_mem_closedBall hmem, div_mul_cancel₀ _ (sub_ne_zero.mpr hsq.ne'),
        mul_one]
      exact mul_le_of_le_one_right hd_nn (by
        nlinarith [norm_nonneg (mgradient (𝓡 2) sphereTwoHeight q), sq_nonneg (sphereTwoHeight q),
          hgrad_sq])
    · push Not at hband
      have hne0 : sphereTwoHeight q ≠ 0 := fun heq ↦ by rw [heq, abs_zero] at hband; linarith
      have hd0 : deriv τ (sphereTwoHeight q) = 0 := by
        rcases lt_or_gt_of_ne hne0 with hn | hp
        · rw [(Filter.EventuallyEq.deriv_eq ((gt_mem_nhds hn).mono fun s hs ↦
            Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos
              (by positivity) hs.le)))]; simp
        · rw [(Filter.EventuallyEq.deriv_eq ((lt_mem_nhds (by rwa [abs_of_pos hp] at hband)).mono
            fun s hs ↦ Real.smoothTransition.one_of_one_le (by nlinarith)))]; simp
      rw [hd0, zero_mul, zero_mul]
  calc ∫ q, ‖mgradient (𝓡 2) fk q‖ ∂vol
      ≤ ∫ q, mvfderiv (𝓡 2) fk q (W q) ∂vol := integral_mono
        (integrable_of_contMDiff_compact (I := 𝓡 2) (M := SphereTwo)
          (continuous_norm_mgradient (hfk_sm.of_le (by simp))))
        ((integrable_mul_mvfderiv_compact (I := 𝓡 2) (M := SphereTwo) (integrable_const (1 : ℝ))
          (hfk_sm.of_le (by simp)) hW_sm).congr (.of_forall fun _ ↦ by dsimp; rw [one_mul]))
        hgrad_le
    _ = ∫ q, -(fk q * divergence (𝓡 2) W q) ∂vol := by rw [integral_neg]; linarith [hibp]
    _ ≤ ∫ q, |divergence (𝓡 2) W q| ∂vol := integral_mono
        (((integrable_divergence (hW_sm.of_le (by simp))
          (HasCompactSupport.of_compactSpace _)).bdd_mul hfk_sm.continuous.aestronglyMeasurable
          (.of_forall fun q ↦ by simpa [Real.norm_eq_abs] using hfk_bd q)).neg)
        hdivW_int fun q ↦ ((neg_le_abs _).trans_eq (abs_mul _ _)).trans
          ((mul_le_mul_of_nonneg_right (hfk_bd q) (abs_nonneg _)).trans_eq (one_mul _))

/-- The open northern hemisphere `{q ∈ S² | 0 < ⟪e₀, q⟫}` on the round unit `2`-sphere has finite
variational perimeter. -/
theorem hasFinitePerimeter_upperHemisphere_sphereTwo :
    HasFinitePerimeter (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      {q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
        0 < inner ℝ (EuclideanSpace.single 0 (1 : ℝ)) (q : EuclideanSpace ℝ (Fin 3))} := by
  let S2 := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  let Hpos : Set S2 := {q : S2 | 0 < sphereTwoHeight q}
  have hH_meas : MeasurableSet Hpos :=
    (isOpen_lt continuous_const contMDiff_sphereTwoHeight.continuous).measurableSet
  change HasFinitePerimeter (𝓡 2) S2 Hpos
  rw [hasFinitePerimeter_iff_perimeter_lt_top hH_meas.nullMeasurableSet, perimeter_def]
  obtain ⟨W, -, hfk_tv⟩ := sphereTwo_height_cutoff_bound
  let fk (k : ℕ) (q : S2) : ℝ := Real.smoothTransition (((k : ℝ) + 4) * sphereTwoHeight q)
  have hfk_sm (k : ℕ) : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ (fk k) :=
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)).contMDiff.comp
      contMDiff_sphereTwoHeight
  have hfk_L1 : Tendsto (fun k ↦ ∫ q, |fk k q - Hpos.indicator 1 q|
      ∂riemannianVolume (𝓡 2) S2) atTop (𝓝 0) := by
    have hpt (q : S2) : Tendsto (fun k ↦ |fk k q - Hpos.indicator 1 q|) atTop (𝓝 0) := by
      by_cases hq : 0 < sphereTwoHeight q
      · obtain ⟨N, hN⟩ := exists_nat_gt (1 / sphereTwoHeight q)
        refine tendsto_const_nhds.congr' (Filter.eventually_ge_atTop N |>.mono fun k hk ↦ ?_)
        have h1 : 1 ≤ ((k : ℝ) + 4) * sphereTwoHeight q :=
          ((div_lt_iff₀ hq).mp (hN.trans_le (by exact_mod_cast Nat.le_add_right_of_le hk))).le
        have hm : q ∈ Hpos := hq; simp [fk, hm, Real.smoothTransition.one_of_one_le h1]
      · refine tendsto_const_nhds.congr' (.of_forall fun k ↦ ?_)
        have hm : q ∉ Hpos := hq
        have hk0 : Real.smoothTransition (((k : ℝ) + 4) * sphereTwoHeight q) = 0 :=
          Real.smoothTransition.zero_of_nonpos
            (mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp hq))
        simp [fk, hm, hk0]
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
      (F := fun k q ↦ |fk k q - Hpos.indicator 1 q|) (f := fun _ : S2 ↦ (0 : ℝ))
      (bound := fun _ : S2 ↦ (1 : ℝ)) (μ := riemannianVolume (𝓡 2) S2)
      (fun k ↦ ((integrable_of_contMDiff_compact (I := 𝓡 2) (M := S2)
        (hfk_sm k).continuous).sub
        ((integrable_const (1 : ℝ)).indicator hH_meas)).abs.aestronglyMeasurable)
      (integrable_const (1 : ℝ)) (fun k ↦ .of_forall fun q ↦ by
        rw [Real.norm_eq_abs, abs_abs]
        have h01 : 0 ≤ fk k q ∧ fk k q ≤ 1 :=
          ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
        change |fk k q - Hpos.indicator (fun _ ↦ (1 : ℝ)) q| ≤ 1
        by_cases hq : q ∈ Hpos
        · rw [indicator_of_mem hq, abs_le]; exact ⟨by linarith, by linarith⟩
        · rw [indicator_of_notMem hq, sub_zero, abs_le]; exact ⟨by linarith, by linarith⟩)
      (.of_forall hpt)
  exact (totalVariation_le_liminf_of_tendsto_integral_abs
    (.of_forall fun k ↦ integrable_of_contMDiff_compact (I := 𝓡 2) (M := S2)
      (hfk_sm k).continuous)
    ((integrable_const (1 : ℝ)).indicator hH_meas) hfk_L1).trans_lt
    ((liminf_le_of_frequently_le' (Frequently.of_forall hfk_tv)).trans_lt ENNReal.ofReal_lt_top)

/-- Concrete sequential `BV(S²)` compactness witness on the round `2`-sphere for the oscillating
height sequence `f_k(q) = (-1)^k ⟪e₀, q⟫`. -/
theorem exists_subseq_tendsto_L1_sphereTwo_witness :
    let f : ℕ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ :=
      fun k q ↦ (-1 : ℝ) ^ k *
        inner ℝ (EuclideanSpace.single 0 (1 : ℝ)) (q : EuclideanSpace ℝ (Fin 3))
    ∃ g : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ,
      MemBV (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) g ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun j ↦ ∫ q, |f (φ j) q - g q|
          ∂riemannianVolume (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) atTop (𝓝 0) := by
  let S2 := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  let h : S2 → ℝ := fun q ↦
    inner ℝ (EuclideanSpace.single 0 (1 : ℝ)) (q : EuclideanSpace ℝ (Fin 3))
  let f (k : ℕ) : S2 → ℝ := ((-1 : ℝ) ^ k) • h
  obtain ⟨g, hg_bv, φ, hφ, hg_L1, -⟩ :=
    exists_subseq_tendsto_L1_of_bdd_memBV (fun k ↦ memBV_height_sphere_two.smul ((-1 : ℝ) ^ k))
      fun k ↦ by
        have habs (q : S2) : |f k q| = |h q| := by
          dsimp only [f, Pi.smul_apply, smul_eq_mul]
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        have htv : totalVariation (𝓡 2) S2 (f k) = totalVariation (𝓡 2) S2 h := by
          rw [totalVariation_smul, Real.eNorm_eq_ofReal_abs, abs_pow, abs_neg, abs_one, one_pow,
            ENNReal.ofReal_one, one_mul]
        rw [htv]; exact add_le_add (integral_congr_ae (.of_forall habs)).le le_rfl
  exact ⟨g, hg_bv, φ, hφ, hg_L1⟩

/-- Concrete sequential perimeter-compactness witness on the round `2`-sphere for the alternating
northern/southern hemisphere sequence. -/
theorem exists_subseq_tendsto_symmDiff_sphereTwo_witness :
    let Hpos : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      {q | 0 < inner ℝ (EuclideanSpace.single 0 (1 : ℝ)) (q : EuclideanSpace ℝ (Fin 3))}
    let Ω : ℕ → Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      fun k ↦ if Even k then Hpos else Hposᶜ
    ∃ Ω₀ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      MeasurableSet Ω₀ ∧
      HasFinitePerimeter (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) Ω₀ ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun j ↦ riemannianVolume (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
          (Ω (φ j) ∆ Ω₀)) atTop (𝓝 0) := by
  let S2 := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  let Hpos : Set S2 :=
    {q | 0 < inner ℝ (EuclideanSpace.single 0 (1 : ℝ)) (q : EuclideanSpace ℝ (Fin 3))}
  let Ω (k : ℕ) : Set S2 := if Even k then Hpos else Hposᶜ
  have hH_open : IsOpen Hpos := isOpen_lt continuous_const contMDiff_sphereTwoHeight.continuous
  obtain ⟨Ω₀, hΩ₀_m, hΩ₀_fp, -, φ, hφ, hlim⟩ := exists_subseq_tendsto_symmDiff_of_perimeter_le
    (Ω := Ω) (C := perimeter (𝓡 2) S2 Hpos)
    (fun k ↦ by dsimp only [Ω]; split_ifs
                · exact hH_open.measurableSet.nullMeasurableSet
                · exact hH_open.measurableSet.compl.nullMeasurableSet)
    hasFinitePerimeter_upperHemisphere_sphereTwo.perimeter_lt_top
    (fun k ↦ by dsimp only [Ω]; split_ifs
                · exact le_rfl
                · rw [perimeter_compl])
  exact ⟨Ω₀, hΩ₀_m, hΩ₀_fp, φ, hφ, hlim⟩

end SphereWitness

end RiemannianBV
