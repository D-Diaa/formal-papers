module

public import PaperLib.Geometry.Convex.MixedVolume.GrassmannRadon
public import PaperLib.Geometry.Convex.MixedVolume.SupportCalculus
public import TauCeti.MeasureTheory.Measure.Lebesgue.Steiner.Basic

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Convex.Measure
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices
import TauCeti.MeasureTheory.Measure.Lebesgue.Steiner.Ball
import TauCeti.MeasureTheory.Measure.Lebesgue.Steiner.Convergence
import TauCeti.MeasureTheory.Measure.Lebesgue.Steiner.Perimeter
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Busemann–Petty Centroid Bodies and the Busemann–Petty Centroid Inequality

This module develops the Busemann–Petty centroid body $\Gamma L$, establishes Steiner contraction
of centroid-body volume via the Campi–Gronchi shadow-system method, and proves the Busemann–Petty
centroid inequality via dense Steiner rounding together with equality for closed Euclidean balls.

## Main declarations

- **Centroid support functional and centroid body**:
  `ConvexBody.centroidSupportFun`, `ConvexBody.centroidSupportFun_def`,
  `ConvexBody.centroidSupportFun_nonneg`, `ConvexBody.centroidSupportFun_neg`,
  `ConvexBody.centroidSupportFun_zero_right`, `ConvexBody.centroidSupportFun_smul_right`,
  `ConvexBody.centroidSupportFun_add_le`, `ConvexBody.continuous_centroidSupportFun`,
  `ConvexBody.centroidSupportFun_pos_of_ne_zero`, `ConvexBody.centroidBody`,
  `ConvexBody.centroidBody_def`, `ConvexBody.innerSupportFun_centroidBody`,
  `ConvexBody.mem_centroidBody`, `ConvexBody.isOriginSymmetric_centroidBody`,
  `ConvexBody.zero_mem_interior_centroidBody`, `ConvexBody.centroidBody_smul`,
  `ConvexBody.centroidBody_map_linearIsometryEquiv`, `ConvexBody.centroidBody_closedBall`,
  `ConvexBody.tendsto_centroidBody_of_tendsto`.
- **Steiner contraction of centroid-body volume**:
  `ConvexBody.volume_real_centroidBody_steinerSymmetrization_le`.
- **Busemann–Petty centroid inequality**:
  `ConvexBody.busemann_petty_centroid_inequality`,
  `ConvexBody.busemann_petty_centroid_eq_closedBall`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set Submodule Topology
open scoped BigOperators ENNReal Pointwise RealInnerProductSpace symmDiff

namespace ConvexBody

/-! ### Shared Orthogonal-Decomposition and Line-Section Helpers -/

section SharedHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
private lemma starProjection_orth_add_inner_smul {w : E} (hw : ‖w‖ = 1) (x : E) :
    ((ℝ ∙ w)ᗮ.starProjection x : E) + ⟪w, x⟫ • w = x := by
  have h := Submodule.starProjection_add_starProjection_orthogonal (K := ℝ ∙ w) x
  have hspan : (ℝ ∙ w).starProjection x = ⟪w, x⟫ • w := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (Submodule.mem_span_singleton.mpr ⟨⟪w, x⟫, rfl⟩) fun v hv ↦ ?_
    obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [inner_sub_left, real_inner_smul_right, real_inner_smul_right, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hw, one_pow, mul_one, real_inner_comm x w]; ring
  rw [hspan, add_comm] at h; exact h

private lemma isCompact_lineSection_aux (L : ConvexBody E) {w : E} (hw : ‖w‖ = 1)
    (y : (ℝ ∙ w)ᗮ) : IsCompact {s : ℝ | (y : E) + s • w ∈ (L : Set E)} :=
  (Isometry.of_dist_eq fun a b ↦ by
    rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, hw, mul_one,
      Real.norm_eq_abs, Real.dist_eq]).isClosedEmbedding.isCompact_preimage L.isCompact

private lemma lineSection_eq_Icc_of_nonempty {L : ConvexBody E} {w : E} (hw : ‖w‖ = 1)
    {y : (ℝ ∙ w)ᗮ} (hne : {s : ℝ | (y : E) + s • w ∈ (L : Set E)}.Nonempty) :
    {s : ℝ | (y : E) + s • w ∈ (L : Set E)} =
      Set.Icc (sInf {s : ℝ | (y : E) + s • w ∈ (L : Set E)})
        (sSup {s : ℝ | (y : E) + s • w ∈ (L : Set E)}) := by
  have hcpt := isCompact_lineSection_aux L hw y
  have hconv : Convex ℝ {s : ℝ | (y : E) + s • w ∈ (L : Set E)} := fun a ha b hb u v hu hv huv ↦ by
    change (y : E) + (u * a + v * b) • w ∈ (L : Set E)
    rw [show (y : E) + (u * a + v * b) • w = u • ((y : E) + a • w) + v • ((y : E) + b • w) by
      calc (y : E) + (u * a + v * b) • w
          = (u + v) • (y : E) + (u * a + v * b) • w := by rw [huv, one_smul]
        _ = u • ((y : E) + a • w) + v • ((y : E) + b • w) := by
            rw [add_smul, add_smul, smul_add, smul_add, smul_smul, smul_smul]; abel]
    exact L.convex ha hb hu hv huv
  exact Set.Subset.antisymm (fun _ hs ↦ ⟨csInf_le hcpt.bddBelow hs, le_csSup hcpt.bddAbove hs⟩)
    (hconv.ordConnected.out (hcpt.sInf_mem hne) (hcpt.sSup_mem hne))

private noncomputable def maxNorm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (K : ConvexBody V) : ℝ := sSup ((‖·‖) '' (K : Set V))

private lemma maxNorm_nonneg {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (K : ConvexBody V) : 0 ≤ K.maxNorm := K.sSup_norm_image_nonneg

private lemma norm_le_maxNorm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {K : ConvexBody V} {x : V} (hx : x ∈ K) : ‖x‖ ≤ K.maxNorm :=
  le_csSup (K.isCompact.image continuous_norm).bddAbove ⟨x, hx, rfl⟩

private lemma maxNorm_le_iff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {K : ConvexBody V} {R : ℝ} : K.maxNorm ≤ R ↔ ∀ x ∈ K, ‖x‖ ≤ R :=
  ⟨fun hR _ hx ↦ (K.norm_le_maxNorm hx).trans hR,
    fun hR ↦ csSup_le (K.nonempty.image _) fun _ ⟨x, hx, h⟩ ↦ h ▸ hR x hx⟩

private lemma innerSupportFun_smul_eq_mul_of_nonneg [FiniteDimensional ℝ E] {c : ℝ}
    (hc : 0 ≤ c) (K : ConvexBody E) (u : E) :
    (c • K).innerSupportFun u = c * K.innerSupportFun u := by
  rw [innerSupportFun_eq_supportFun_toDual, supportFun_smul_eq_mul_of_nonneg hc,
    ← innerSupportFun_eq_supportFun_toDual]

private lemma innerSupportFun_map_linearIsometryEquiv (f : E ≃ₗᵢ[ℝ] E) (K : ConvexBody E)
    (u : E) :
    (K.map f.toLinearIsometry.toContinuousLinearMap).innerSupportFun u =
      K.innerSupportFun (f.symm u) := by
  rw [innerSupportFun_def, innerSupportFun_def, coe_map]
  congr 1; ext r; simp only [Set.mem_image]
  have hinv (x : E) : ⟪f x, u⟫ = ⟪x, f.symm u⟫ := by
    conv_lhs => rw [← f.apply_symm_apply u]
    exact f.inner_map_map x (f.symm u)
  exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, hr⟩ ↦ ⟨x, hx, by rwa [← hinv x]⟩,
    fun ⟨x, hx, hr⟩ ↦ ⟨f x, ⟨x, hx, rfl⟩, by rwa [hinv x]⟩⟩

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
private lemma volume_real_pos_of_interior_nonempty {K : ConvexBody E}
    (hK : (interior (K : Set E)).Nonempty) : 0 < volume.real (K : Set E) :=
  ENNReal.toReal_pos (K.convex.addHaar_pos_iff_interior_nonempty.mpr hK).ne'
    K.isCompact.measure_lt_top.ne

private lemma volume_real_closedBall_zero_one_eq_unitBallVol :
    volume.real (Metric.closedBall (0 : E) 1) = unitBallVol (finrank ℝ E) := by
  rw [unitBallVol_def, TauCeti.volume_real_unitBall, finrank_euclideanSpace_fin,
    Measure.addHaar_real_closedBall volume (0 : E) zero_le_one, one_pow, one_mul,
    TauCeti.volume_real_unitBall]

private lemma integrable_and_volume_real_eq_integral_lineSection (M : ConvexBody E) {w : E}
    (hw : ‖w‖ = 1) :
    Integrable (fun y : (ℝ ∙ w)ᗮ ↦
        (volume : Measure ℝ).real {s : ℝ | (y : E) + s • w ∈ (M : Set E)}) volume ∧
      volume.real (M : Set E) = ∫ y : (ℝ ∙ w)ᗮ,
        (volume : Measure ℝ).real {s : ℝ | (y : E) + s • w ∈ (M : Set E)} := by
  have hnull : NullMeasurableSet (M : Set E) volume := M.isClosed.measurableSet.nullMeasurableSet
  have hfin (y : (ℝ ∙ w)ᗮ) : volume {s : ℝ | (y : E) + s • w ∈ (M : Set E)} < ∞ := by
    refine lt_of_le_of_lt (measure_mono (t := Metric.closedBall (0 : ℝ)
      (M.maxNorm + ‖(y : E)‖)) fun s hs ↦ ?_) measure_closedBall_lt_top
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
    have h1 := M.norm_le_maxNorm hs
    have h2 : |s| = ‖s • w‖ := by rw [norm_smul, hw, mul_one, Real.norm_eq_abs]
    have h3 : ‖s • w‖ ≤ ‖(y : E) + s • w‖ + ‖(y : E)‖ := by
      simpa using norm_sub_le ((y : E) + s • w) (y : E)
    linarith
  have hae := TauCeti.aemeasurable_volume_lineSection w hw hnull
  refine ⟨⟨(ENNReal.measurable_toReal.comp_aemeasurable hae).aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_def, show (∫⁻ y : (ℝ ∙ w)ᗮ, ‖(volume : Measure ℝ).real
        {s : ℝ | (y : E) + s • w ∈ (M : Set E)}‖ₑ) =
        ∫⁻ y : (ℝ ∙ w)ᗮ, volume {s : ℝ | (y : E) + s • w ∈ (M : Set E)} from
      lintegral_congr fun y ↦ by
        rw [Real.eNorm_eq_ofReal measureReal_nonneg, Measure.real,
          ENNReal.ofReal_toReal (hfin y).ne],
      ← TauCeti.volume_eq_lintegral_volume_lineSection w hw hnull]
    exact M.isCompact.measure_lt_top
  · rw [Measure.real, TauCeti.volume_eq_lintegral_volume_lineSection w hw hnull,
      ← integral_toReal hae (Eventually.of_forall hfin)]; rfl

private lemma volume_real_map_linearIsometryEquiv {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (U : E ≃ₗᵢ[ℝ] F) (s : Set E) :
    volume.real (U.toContinuousLinearEquiv.toContinuousLinearMap '' s) = volume.real s := by
  have hpre : U.symm.toMeasurableEquiv ⁻¹' s =
      U.toContinuousLinearEquiv.toContinuousLinearMap '' s := by
    ext y; simp only [Set.mem_preimage, LinearIsometryEquiv.coe_toMeasurableEquiv, Set.mem_image,
      ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
    exact ⟨fun hy ↦ ⟨U.symm y, hy, U.apply_symm_apply y⟩,
      fun ⟨x, hx, hxy⟩ ↦ by rwa [← hxy, U.symm_apply_apply]⟩
  rw [← hpre, measureReal_def, measureReal_def,
    U.symm.measurePreserving.measure_preimage_equiv (f := U.symm.toMeasurableEquiv)]

private lemma volume_real_symmDiff_eq (A B : ConvexBody E) :
    volume.real ((A : Set E) ∆ (B : Set E)) =
      volume.real ((A : Set E) \ (B : Set E)) + volume.real ((B : Set E) \ (A : Set E)) := by
  rw [symmDiff_def, measureReal_union disjoint_sdiff_sdiff
    (B.isClosed.measurableSet.diff A.isClosed.measurableSet)
    (ne_top_of_le_ne_top A.isCompact.measure_lt_top.ne (measure_mono sdiff_subset))
    (ne_top_of_le_ne_top B.isCompact.measure_lt_top.ne (measure_mono sdiff_subset))]

private lemma tendsto_volume_real_symmDiff_of_tendsto {α : Type*} {l : Filter α}
    {L : α → ConvexBody E} {K : ConvexBody E} (hL : Tendsto L l (𝓝 K)) :
    Tendsto (fun a ↦ volume.real ((L a : Set E) ∆ (K : Set E))) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro δ hδ
  have hupper : Tendsto (fun r : ℝ ↦ volume.real (Metric.cthickening r (K : Set E)))
      (𝓝 0) (𝓝 (volume.real (K : Set E))) :=
    (ENNReal.continuousAt_toReal K.isCompact.measure_lt_top.ne).tendsto.comp
      (tendsto_measure_cthickening_of_isCompact (μ := volume) K.isCompact)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.tendsto_nhds_nhds.mp hupper (δ / 2) (by positivity)
  have hpart1 : ∀ᶠ a in l, volume.real ((L a : Set E) \ (K : Set E)) < δ / 2 := by
    filter_upwards [(Metric.tendsto_nhds.mp hL) (δ₁ / 2) (half_pos hδ₁_pos)] with a ha
    have hed : Metric.hausdorffEDist (L a : Set E) (K : Set E) ≠ ⊤ :=
      Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (L a).nonempty K.nonempty
        (L a).isCompact.isBounded K.isCompact.isBounded
    have hsub : (L a : Set E) ⊆ Metric.cthickening (δ₁ / 2) (K : Set E) := fun y hy ↦
      let ⟨z, hz, hyz⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hy
        (by rwa [hausdorffDist_coe]) hed
      Metric.mem_cthickening_of_dist_le y z (δ₁ / 2) (K : Set E) hz hyz.le
    have hfin_ct : volume (Metric.cthickening (δ₁ / 2) (K : Set E)) ≠ ∞ :=
      K.isCompact.isBounded.cthickening.measure_lt_top.ne
    have hle : volume.real ((L a : Set E) \ (K : Set E)) ≤
        volume.real (Metric.cthickening (δ₁ / 2) (K : Set E) \ (K : Set E)) :=
      measureReal_mono (sdiff_subset_sdiff_left hsub)
        (ne_top_of_le_ne_top hfin_ct (measure_mono sdiff_subset))
    rw [measureReal_sdiff (Metric.self_subset_cthickening _) K.isClosed.measurableSet hfin_ct]
      at hle
    have hclose := hδ₁ (x := δ₁ / 2) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ₁_pos)]; exact half_lt_self hδ₁_pos)
    rw [Real.dist_eq, abs_lt] at hclose; linarith
  have hpart2 : ∀ᶠ a in l, volume.real ((K : Set E) \ (L a : Set E)) < δ / 2 := by
    by_cases hint : (interior (K : Set E)).Nonempty
    · obtain ⟨x₀, hx₀⟩ := hint
      obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ :=
        Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hx₀)
      have h0 : Continuous fun t : ℝ ↦ (1 - t) ^ finrank ℝ E * volume.real (K : Set E) := by
        fun_prop
      obtain ⟨t₀, ht₀_pos, ht₀⟩ :=
        Metric.tendsto_nhds_nhds.mp (by simpa using h0.tendsto 0) (δ / 2) (by positivity)
      let t : ℝ := min (t₀ / 2) (1 / 2)
      have ht_pos : 0 < t := lt_min (half_pos ht₀_pos) (by norm_num)
      have ht_lt_t0 : t < t₀ := (min_le_left _ _).trans_lt (half_lt_self ht₀_pos)
      have h1t : 0 ≤ 1 - t := by dsimp [t]; linarith [min_le_right (t₀ / 2) (1 / 2 : ℝ)]
      filter_upwards [(Metric.tendsto_nhds.mp hL) (t * r₀) (mul_pos ht_pos hr₀_pos)] with a ha
      let g : E → E := fun y ↦ x₀ + (1 - t) • (y - x₀)
      have hshrink_eq : g '' (K : Set E) = x₀ +ᵥ ((1 - t) • ((-x₀) +ᵥ (K : Set E))) := by
        ext z; simp only [g, Set.mem_image, Set.mem_vadd_set, Set.mem_smul_set, vadd_eq_add]
        exact ⟨fun ⟨y, hy, hz⟩ ↦ ⟨(1 - t) • (-x₀ + y), ⟨-x₀ + y, ⟨y, hy, rfl⟩, rfl⟩,
            by rw [← hz]; abel_nf⟩,
          fun ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, hz⟩ ↦ ⟨y, hy, by rw [← hz]; abel_nf⟩⟩
      have hsub_K : g '' (K : Set E) ⊆ (K : Set E) := by
        rintro _ ⟨y, hy, rfl⟩
        change x₀ + (1 - t) • (y - x₀) ∈ (K : Set E)
        rw [show x₀ + (1 - t) • (y - x₀) = t • x₀ + (1 - t) • y by module]
        exact K.convex (interior_subset hx₀) hy ht_pos.le h1t (by ring)
      have hsub_La : g '' (K : Set E) ⊆ (L a : Set E) := by
        let S : ConvexBody E := ⟨g '' (K : Set E), by
          rw [hshrink_eq]; exact ((K.convex.translate (-x₀)).smul (1 - t)).translate x₀,
          K.isCompact.image (by fun_prop), K.nonempty.image _⟩
        change S ≤ L a; rw [ConvexBody.le_iff_forall_supportFun_le]; intro f
        rw [ConvexBody.supportFun_le_iff]; rintro _ ⟨y, hy, rfl⟩
        have hK_supp : f y ≤ K.supportFun f := K.apply_le_supportFun f hy
        have hball_supp : f x₀ + r₀ * ‖f‖ ≤ K.supportFun f := by
          have hle : closedBall x₀ _ hr₀_pos.le ≤ K := by
            change (closedBall x₀ _ hr₀_pos.le : Set E) ⊆ _; rwa [coe_closedBall]
          rw [← ConvexBody.supportFun_closedBall x₀ hr₀_pos.le f]
          exact ConvexBody.le_iff_forall_supportFun_le.mp hle f
        have hKL_supp : K.supportFun f - (L a).supportFun f ≤ t * r₀ * ‖f‖ := by
          rw [sub_le_iff_le_add']; refine K.supportFun_le_iff.mpr fun x hx ↦ ?_
          have hed : Metric.hausdorffEDist (K : Set E) (L a : Set E) ≠ ⊤ :=
            Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded K.nonempty (L a).nonempty
              K.isCompact.isBounded (L a).isCompact.isBounded
          obtain ⟨z, hz, hxz⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hx
            (by rwa [hausdorffDist_coe, dist_comm]) hed
          have hfx : f x = f z + f (x - z) := by rw [map_sub]; ring
          have hbound : f (x - z) ≤ t * r₀ * ‖f‖ := (le_abs_self _).trans <|
            (f.le_opNorm (x - z)).trans <| by
              rw [mul_comm (t * r₀)]
              exact mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hxz.le) (norm_nonneg f)
          linarith [(L a).apply_le_supportFun f hz]
        have hmul_eq : f x₀ + (1 - t) * (f y - f x₀) =
            t * (f x₀ + r₀ * ‖f‖) + (1 - t) * f y - t * r₀ * ‖f‖ := by ring
        have hcomb : t * (f x₀ + r₀ * ‖f‖) + (1 - t) * f y ≤ K.supportFun f := by
          calc t * (f x₀ + r₀ * ‖f‖) + (1 - t) * f y
              ≤ t * K.supportFun f + (1 - t) * K.supportFun f := by gcongr
            _ = K.supportFun f := by ring
        rw [show g y = x₀ + (1 - t) • (y - x₀) from rfl, map_add, map_smul, map_sub,
          smul_eq_mul, hmul_eq]; linarith
      have hvol_img : volume.real (g '' (K : Set E)) =
          (1 - t) ^ finrank ℝ E * volume.real (K : Set E) := by
        rw [hshrink_eq, Measure.real, Measure.real, measure_vadd,
          Measure.addHaar_smul volume (1 - t), measure_vadd, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (abs_nonneg _), abs_of_nonneg (pow_nonneg h1t _)]
      have hdiff_le : volume.real ((K : Set E) \ (L a : Set E)) ≤
          volume.real (K : Set E) - (1 - t) ^ finrank ℝ E * volume.real (K : Set E) := by
        rw [← hvol_img, ← measureReal_sdiff hsub_K
          ((K.isCompact.image (by fun_prop)).isClosed.measurableSet) K.isCompact.measure_lt_top.ne]
        exact measureReal_mono (sdiff_subset_sdiff_right hsub_La)
          (ne_top_of_le_ne_top K.isCompact.measure_lt_top.ne (measure_mono sdiff_subset))
      have hclose := ht₀ (x := t) (by
        rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]; exact ht_lt_t0)
      rw [Real.dist_eq, abs_lt] at hclose; linarith
    · have hvolK : volume.real (K : Set E) = 0 := by
        rw [Measure.real, K.convex.addHaar_eq_zero_iff_interior_eq_empty.mpr
          (Set.not_nonempty_iff_eq_empty.mp hint), ENNReal.toReal_zero]
      exact Eventually.of_forall fun a ↦ by
        have hle : volume.real ((K : Set E) \ (L a : Set E)) ≤ volume.real (K : Set E) :=
          measureReal_mono sdiff_subset K.isCompact.measure_lt_top.ne
        linarith
  filter_upwards [hpart1, hpart2] with a ha1 ha2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg, volume_real_symmDiff_eq]
  linarith

private lemma abs_volume_real_sub_le_symmDiff (A B : ConvexBody E) :
    |volume.real (A : Set E) - volume.real (B : Set E)| ≤
      volume.real ((A : Set E) ∆ (B : Set E)) := by
  have h1 := measureReal_sdiff_add_inter (μ := volume) (s := (A : Set E)) (t := (B : Set E))
    B.isClosed.measurableSet A.isCompact.measure_lt_top.ne
  have h2 := measureReal_sdiff_add_inter (μ := volume) (s := (B : Set E)) (t := (A : Set E))
    A.isClosed.measurableSet B.isCompact.measure_lt_top.ne
  rw [Set.inter_comm] at h2
  have hsymm_eq := volume_real_symmDiff_eq A B
  have ha : 0 ≤ volume.real ((A : Set E) \ (B : Set E)) := measureReal_nonneg
  have hb : 0 ≤ volume.real ((B : Set E) \ (A : Set E)) := measureReal_nonneg
  rw [← h1, ← h2, hsymm_eq, abs_le]; exact ⟨by linarith, by linarith⟩

private lemma continuous_volumeReal :
    Continuous (fun K : ConvexBody E ↦ volume.real (K : Set E)) := by
  rw [continuous_iff_continuousAt]; intro K
  have hsymm := tendsto_volume_real_symmDiff_of_tendsto (l := 𝓝 K) (L := id) tendsto_id
  change Tendsto (fun L : ConvexBody E ↦ volume.real (L : Set E)) (𝓝 K) _
  rw [Metric.tendsto_nhds] at hsymm ⊢; intro ε hε
  filter_upwards [hsymm ε hε] with L hL
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hL
  exact (abs_volume_real_sub_le_symmDiff L K).trans_lt hL

end SharedHelpers

/-! ### Section 1: Busemann–Petty Centroid Support Functional and Centroid Body -/

section CentroidBody

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma integrableOn_abs_inner (L : ConvexBody E) (u : E) :
    IntegrableOn (fun x : E ↦ |⟪x, u⟫|) (L : Set E) volume :=
  ((continuous_id.inner continuous_const).abs).continuousOn.integrableOn_compact L.isCompact

/-- The centroid support functional
$h_{\Gamma L}(u) = \mathrm{vol}_n(L)^{-1} \int_L |\langle x, u \rangle| \, d\mathrm{vol}_n(x)$
of a convex body `L : ConvexBody E`. -/
def centroidSupportFun (L : ConvexBody E) (u : E) : ℝ :=
  (volume.real (L : Set E))⁻¹ * ∫ x in (L : Set E), |⟪x, u⟫|

/-- Definitional unfolding of `ConvexBody.centroidSupportFun`. -/
theorem centroidSupportFun_def (L : ConvexBody E) (u : E) :
    L.centroidSupportFun u = (volume.real (L : Set E))⁻¹ * ∫ x in (L : Set E), |⟪x, u⟫| := (rfl)

/-- The centroid support functional is everywhere nonnegative. -/
theorem centroidSupportFun_nonneg (L : ConvexBody E) (u : E) : 0 ≤ L.centroidSupportFun u :=
  mul_nonneg (inv_nonneg.mpr measureReal_nonneg)
    (setIntegral_nonneg L.isClosed.measurableSet fun _ _ ↦ abs_nonneg _)

/-- The centroid support functional vanishes at `0`. -/
@[simp, grind =]
theorem centroidSupportFun_zero_right (L : ConvexBody E) : L.centroidSupportFun 0 = 0 := by
  simp [centroidSupportFun_def]

/-- The centroid support functional is positively homogeneous (with `|c|`):
`L.centroidSupportFun (c • u) = |c| * L.centroidSupportFun u`. -/
@[simp, grind =]
theorem centroidSupportFun_smul_right (L : ConvexBody E) (c : ℝ) (u : E) :
    L.centroidSupportFun (c • u) = |c| * L.centroidSupportFun u := by
  rw [centroidSupportFun_def, centroidSupportFun_def,
    show (fun x : E ↦ |⟪x, c • u⟫|) = fun x : E ↦ |c| * |⟪x, u⟫| from
      funext fun x ↦ by rw [real_inner_smul_right, abs_mul], integral_const_mul]; ring

/-- The centroid support functional is even:
`L.centroidSupportFun (-u) = L.centroidSupportFun u`. -/
@[simp, grind =]
theorem centroidSupportFun_neg (L : ConvexBody E) (u : E) :
    L.centroidSupportFun (-u) = L.centroidSupportFun u := by
  simpa using L.centroidSupportFun_smul_right (-1) u

/-- Subadditivity of `ConvexBody.centroidSupportFun`. -/
theorem centroidSupportFun_add_le (L : ConvexBody E) (u v : E) :
    L.centroidSupportFun (u + v) ≤ L.centroidSupportFun u + L.centroidSupportFun v := by
  rw [centroidSupportFun_def, centroidSupportFun_def, centroidSupportFun_def, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr measureReal_nonneg)
  rw [← integral_add (L.integrableOn_abs_inner u) (L.integrableOn_abs_inner v)]
  exact setIntegral_mono_on (L.integrableOn_abs_inner (u + v))
    ((L.integrableOn_abs_inner u).add (L.integrableOn_abs_inner v)) L.isClosed.measurableSet
    fun x _ ↦ by rw [inner_add_right]; exact abs_add_le _ _

/-- Continuity of `L.centroidSupportFun : E → ℝ`. -/
theorem continuous_centroidSupportFun (L : ConvexBody E) : Continuous L.centroidSupportFun := by
  have hbound (w : E) : L.centroidSupportFun w ≤ L.maxNorm * ‖w‖ := by
    rw [centroidSupportFun_def]
    by_cases hvol : volume.real (L : Set E) = 0
    · rw [hvol, inv_zero, zero_mul]; exact mul_nonneg L.maxNorm_nonneg (norm_nonneg w)
    have hvol_pos : 0 < volume.real (L : Set E) := lt_of_le_of_ne measureReal_nonneg (Ne.symm hvol)
    have hle : ∫ x in (L : Set E), |⟪x, w⟫| ≤ L.maxNorm * ‖w‖ * volume.real (L : Set E) := by
      simpa [setIntegral_const, smul_eq_mul, mul_comm] using
        setIntegral_mono_on (L.integrableOn_abs_inner w)
          (integrableOn_const L.isCompact.measure_lt_top.ne) L.isClosed.measurableSet
          fun x hx ↦ (abs_real_inner_le_norm x w).trans
            (mul_le_mul_of_nonneg_right (L.norm_le_maxNorm hx) (norm_nonneg w))
    calc (volume.real (L : Set E))⁻¹ * ∫ x in (L : Set E), |⟪x, w⟫|
        ≤ (volume.real (L : Set E))⁻¹ * (L.maxNorm * ‖w‖ * volume.real (L : Set E)) :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hvol_pos.le)
      _ = L.maxNorm * ‖w‖ := by field_simp [hvol_pos.ne']
  exact (LipschitzWith.of_dist_le_mul
    (K := NNReal.mk L.maxNorm L.maxNorm_nonneg) fun u v ↦ by
      rw [Real.dist_eq, dist_eq_norm, NNReal.coe_mk, abs_sub_le_iff]
      have h1 := L.centroidSupportFun_add_le (u - v) v; rw [sub_add_cancel] at h1
      have h2 := L.centroidSupportFun_add_le (v - u) u; rw [sub_add_cancel] at h2
      have hb2 := hbound (v - u); rw [norm_sub_rev] at hb2
      exact ⟨by linarith [h1, hbound (u - v)], by linarith [h2, hb2]⟩).continuous

/-- If `L` has nonempty interior and `u ≠ 0`, then `0 < L.centroidSupportFun u`. -/
theorem centroidSupportFun_pos_of_ne_zero {L : ConvexBody E}
    (hL : (interior (L : Set E)).Nonempty) {u : E} (hu : u ≠ 0) :
    0 < L.centroidSupportFun u := by
  rw [centroidSupportFun_def]
  refine mul_pos (inv_pos.mpr (volume_real_pos_of_interior_nonempty hL)) ?_
  obtain ⟨x₀, hx₀⟩ := hL
  obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hx₀)
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hex : ∃ y ∈ interior (L : Set E), |⟪y, u⟫| ≠ 0 := by
    by_cases h0 : ⟪x₀, u⟫ = 0
    · refine ⟨x₀ + (r / (2 * ‖u‖)) • u, hball (by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (by positivity)]
        have : r / (2 * ‖u‖) * ‖u‖ = r / 2 := by field_simp [hu_pos.ne']
        linarith), ?_⟩
      rw [inner_add_left, h0, zero_add, real_inner_smul_left, real_inner_self_eq_norm_sq]
      exact (abs_pos.mpr (mul_pos (by positivity) (pow_pos hu_pos 2)).ne').ne'
    · exact ⟨x₀, hx₀, abs_ne_zero.mpr h0⟩
  obtain ⟨y, hy_int, hy_ne⟩ := hex
  have hy_pos : 0 < |⟪y, u⟫| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hy_ne)
  let U : Set E := interior (L : Set E) ∩ {x : E | |⟪y, u⟫| / 2 < |⟪x, u⟫|}
  have hU_open : IsOpen U :=
    isOpen_interior.inter (isOpen_lt continuous_const (continuous_id.inner continuous_const).abs)
  have hU_sub : U ⊆ (L : Set E) := fun _ hx ↦ interior_subset hx.1
  have hU_pos : 0 < volume.real U := ENNReal.toReal_pos
    (hU_open.measure_pos volume ⟨y, hy_int, show |⟪y, u⟫| / 2 < |⟪y, u⟫| by linarith⟩).ne'
    (ne_top_of_le_ne_top L.isCompact.measure_lt_top.ne (measure_mono hU_sub))
  have hlow : (|⟪y, u⟫| / 2) * volume.real U ≤ ∫ x in U, |⟪x, u⟫| := by
    simpa [setIntegral_const, smul_eq_mul, mul_comm] using setIntegral_mono_on
      (integrableOn_const (ne_top_of_le_ne_top L.isCompact.measure_lt_top.ne (measure_mono hU_sub)))
      ((L.integrableOn_abs_inner u).mono_set hU_sub) hU_open.measurableSet
      fun _ hx ↦ (hx.2 : |⟪y, u⟫| / 2 < |⟪_, u⟫|).le
  exact lt_of_lt_of_le (mul_pos (half_pos hy_pos) hU_pos) (hlow.trans
    (setIntegral_mono_set (L.integrableOn_abs_inner u)
      (Eventually.of_forall fun _ ↦ abs_nonneg _) (Eventually.of_forall hU_sub)))

/-- The **Busemann–Petty centroid body** $\Gamma L$ of a convex body `L : ConvexBody E`,
constructed via `ConvexBody.ofInnerSupportFun` from `L.centroidSupportFun`. -/
def centroidBody (L : ConvexBody E) : ConvexBody E :=
  ofInnerSupportFun L.centroidSupportFun
    (fun x c hc ↦ by rw [L.centroidSupportFun_smul_right, abs_of_nonneg hc])
    L.centroidSupportFun_add_le

/-- Definitional unfolding of `ConvexBody.centroidBody`. -/
theorem centroidBody_def (L : ConvexBody E) :
    L.centroidBody = ofInnerSupportFun L.centroidSupportFun
      (fun x c hc ↦ by rw [L.centroidSupportFun_smul_right, abs_of_nonneg hc])
      L.centroidSupportFun_add_le := (rfl)

/-- The inner support function of `L.centroidBody` is `L.centroidSupportFun`. -/
@[simp, grind =]
theorem innerSupportFun_centroidBody (L : ConvexBody E) (u : E) :
    L.centroidBody.innerSupportFun u = L.centroidSupportFun u :=
  congrFun (innerSupportFun_ofInnerSupportFun L.centroidSupportFun
    (fun x c hc ↦ by rw [L.centroidSupportFun_smul_right, abs_of_nonneg hc])
    L.centroidSupportFun_add_le) u

/-- Membership characterization for `ConvexBody.centroidBody`. -/
@[simp, grind =]
theorem mem_centroidBody {L : ConvexBody E} {y : E} :
    y ∈ L.centroidBody ↔ ∀ u : E, ⟪y, u⟫ ≤ L.centroidSupportFun u := by
  rw [centroidBody_def, mem_ofInnerSupportFun]

/-- Every centroid body `L.centroidBody` is origin-symmetric (`∀ y ∈ Γ L, -y ∈ Γ L`). -/
theorem isOriginSymmetric_centroidBody (L : ConvexBody E) :
    ∀ y : E, y ∈ (L.centroidBody : Set E) → -y ∈ (L.centroidBody : Set E) := by
  intro y hy; rw [SetLike.mem_coe, mem_centroidBody] at hy ⊢; intro u
  have h := hy (-u); rwa [inner_neg_right, centroidSupportFun_neg, ← inner_neg_left] at h

/-- If `L` has nonempty interior, then `0 ∈ interior (L.centroidBody : Set E)`. -/
theorem zero_mem_interior_centroidBody {L : ConvexBody E}
    (hL : (interior (L : Set E)).Nonempty) :
    (0 : E) ∈ interior (L.centroidBody : Set E) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have huniv : (L.centroidBody : Set E) = Set.univ := Set.eq_univ_of_forall fun x ↦ by
      rw [SetLike.mem_coe, Subsingleton.elim x 0, mem_centroidBody]
      intro u; simp [L.centroidSupportFun_nonneg]
    simp [huniv]
  obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
  obtain ⟨u₀, hu₀, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn
    ⟨e, mem_sphere_zero_iff_norm.mpr he⟩ L.continuous_centroidSupportFun.continuousOn
  have hmin_pos : 0 < L.centroidSupportFun u₀ := L.centroidSupportFun_pos_of_ne_zero hL fun h0 ↦ by
    have := mem_sphere_zero_iff_norm.mp hu₀; simp [h0] at this
  refine interior_maximal (fun x hx ↦ ?_) Metric.isOpen_ball (Metric.mem_ball_self hmin_pos)
  rw [SetLike.mem_coe, mem_centroidBody]; intro v; by_cases hv : v = 0; · simp [hv]
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hle : L.centroidSupportFun u₀ ≤ L.centroidSupportFun (‖v‖⁻¹ • v) := hmin (by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le),
      inv_mul_cancel₀ hv_pos.ne'])
  rw [L.centroidSupportFun_smul_right, abs_of_pos (inv_pos.mpr hv_pos),
    le_inv_mul_iff₀ hv_pos] at hle
  have hx_lt : ‖x‖ < L.centroidSupportFun u₀ := by simpa [Metric.mem_ball, dist_zero_right] using hx
  exact (real_inner_le_norm x v).trans
    ((mul_le_mul_of_nonneg_right hx_lt.le hv_pos.le).trans (by linarith))

/-- Scaling equivariance of `ConvexBody.centroidBody`: `(c • L).centroidBody = |c| • L.centroidBody`
for every `c ≠ 0`. -/
theorem centroidBody_smul {c : ℝ} (hc : c ≠ 0) (L : ConvexBody E) :
    (c • L).centroidBody = |c| • L.centroidBody := by
  refine eq_iff_innerSupportFun_eq.mpr (funext fun u ↦ ?_)
  rw [innerSupportFun_centroidBody, innerSupportFun_smul_eq_mul_of_nonneg (abs_nonneg c),
    innerSupportFun_centroidBody, centroidSupportFun_def, centroidSupportFun_def, coe_smul]
  have hc_pos : 0 < |c| := abs_pos.mpr hc
  have hp : |c| ^ finrank ℝ E ≠ 0 := (pow_pos hc_pos _).ne'
  have hvol : volume.real (c • (L : Set E)) = |c| ^ finrank ℝ E * volume.real (L : Set E) := by
    rw [measureReal_def, Measure.addHaar_smul volume c (L : Set E), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg _), abs_pow, measureReal_def]
  have hint : ∫ x in c • (L : Set E), |⟪x, u⟫| =
      |c| ^ finrank ℝ E * (|c| * ∫ x in (L : Set E), |⟪x, u⟫|) := by
    rw [← integral_indicator (L.isCompact.smul c).isClosed.measurableSet]
    have hmp := Measure.integral_comp_smul (μ := volume)
      (fun x : E ↦ (c • (L : Set E)).indicator (fun y : E ↦ |⟪y, u⟫|) x) c
    have hpt : (fun x : E ↦ (c • (L : Set E)).indicator (fun y : E ↦ |⟪y, u⟫|) (c • x)) =
        fun x : E ↦ |c| * (L : Set E).indicator (fun y : E ↦ |⟪y, u⟫|) x := funext fun x ↦ by
      by_cases hx : x ∈ (L : Set E)
      · rw [Set.indicator_of_mem (Set.smul_mem_smul_set hx), Set.indicator_of_mem hx,
          real_inner_smul_left, abs_mul]
      · have hnx : c • x ∉ c • (L : Set E) := by
          rintro ⟨y, hy, hyx⟩; exact hx (smul_right_injective E hc hyx ▸ hy)
        rw [Set.indicator_of_notMem hnx, Set.indicator_of_notMem hx, mul_zero]
    rw [hpt, integral_const_mul, integral_indicator L.isClosed.measurableSet, abs_inv, abs_pow,
      smul_eq_mul] at hmp
    rw [hmp, ← mul_assoc, mul_inv_cancel₀ hp, one_mul]
  rw [hvol, hint, mul_inv]
  calc (|c| ^ finrank ℝ E)⁻¹ * (volume.real (L : Set E))⁻¹ *
        (|c| ^ finrank ℝ E * (|c| * ∫ x in (L : Set E), |⟪x, u⟫|))
      = ((|c| ^ finrank ℝ E)⁻¹ * |c| ^ finrank ℝ E) *
          (|c| * ((volume.real (L : Set E))⁻¹ * ∫ x in (L : Set E), |⟪x, u⟫|)) := by ring
    _ = |c| * ((volume.real (L : Set E))⁻¹ * ∫ x in (L : Set E), |⟪x, u⟫|) := by
        rw [inv_mul_cancel₀ hp, one_mul]

/-- Isometric equivariance of `ConvexBody.centroidBody` under linear isometric equivalences. -/
theorem centroidBody_map_linearIsometryEquiv {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (U : E ≃ₗᵢ[ℝ] F) (L : ConvexBody E) :
    (L.map U.toContinuousLinearEquiv.toContinuousLinearMap).centroidBody =
      L.centroidBody.map U.toContinuousLinearEquiv.toContinuousLinearMap := by
  refine eq_iff_innerSupportFun_eq.mpr (funext fun w ↦ ?_)
  have hmap_supp : (L.centroidBody.map
      U.toContinuousLinearEquiv.toContinuousLinearMap).innerSupportFun w =
      L.centroidBody.innerSupportFun (U.symm w) := by
    rw [innerSupportFun_def, innerSupportFun_def, coe_map]
    congr 1; ext r; simp only [Set.mem_image]
    exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, hr⟩ ↦ ⟨x, hx, by simpa [← U.symm.inner_map_map] using hr⟩,
      fun ⟨x, hx, hr⟩ ↦ ⟨U x, ⟨x, hx, rfl⟩, by simpa [← U.symm.inner_map_map] using hr⟩⟩
  rw [innerSupportFun_centroidBody, hmap_supp, innerSupportFun_centroidBody,
    centroidSupportFun_def, centroidSupportFun_def, coe_map,
    volume_real_map_linearIsometryEquiv U (L : Set E)]
  congr 1
  change ∫ y in U '' (L : Set E), |⟪y, w⟫| = _
  have hcomp := U.measurePreserving.integral_comp U.toHomeomorph.measurableEmbedding
    (fun y : F ↦ (U '' (L : Set E)).indicator (fun z : F ↦ |⟪z, w⟫|) y)
  rw [← integral_indicator (L.isCompact.image U.continuous).isClosed.measurableSet, ← hcomp]
  have hpt : (fun x : E ↦ (U '' (L : Set E)).indicator (fun z : F ↦ |⟪z, w⟫|) (U x)) =
      (L : Set E).indicator (fun x : E ↦ |⟪x, U.symm w⟫|) := funext fun x ↦ by
    by_cases hx : x ∈ (L : Set E)
    · rw [Set.indicator_of_mem (Set.mem_image_of_mem U hx), Set.indicator_of_mem hx,
        show ⟪U x, w⟫ = ⟪x, U.symm w⟫ by simpa using U.inner_map_map x (U.symm w)]
    · have hnx : U x ∉ U '' (L : Set E) := by
        rintro ⟨z, hz, hzx⟩; exact hx (U.injective hzx ▸ hz)
      rw [Set.indicator_of_notMem hnx, Set.indicator_of_notMem hx]
  rw [hpt, integral_indicator L.isClosed.measurableSet]

private lemma centroidSupportFun_closedBall_one [Nontrivial E] {u : E} (hu : ‖u‖ = 1) :
    (closedBall (0 : E) 1 zero_le_one).centroidSupportFun u =
      2 * unitBallVol (finrank ℝ E - 1) /
        (((finrank ℝ E : ℝ) + 1) * unitBallVol (finrank ℝ E)) := by
  set n : ℕ := finrank ℝ E
  have hn1 : 1 ≤ n := finrank_pos
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (hu ▸ one_ne_zero)
  have hdim_orth : finrank ℝ (ℝ ∙ u)ᗮ = n - 1 :=
    Submodule.finrank_orthogonal_span_singleton_eq_finrank_sub_one hu_ne
  rw [centroidSupportFun_def, coe_closedBall, volume_real_closedBall_zero_one_eq_unitBallVol]
  have hmp := TauCeti.measurePreserving_orthogonalLineEquiv u hu
  let g : E → ℝ := (Metric.closedBall (0 : E) 1).indicator (fun x ↦ |⟪x, u⟫|)
  have hg_int : Integrable g volume :=
    (((continuous_id.inner continuous_const).abs).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 1)).integrable_indicator isClosed_closedBall.measurableSet
  have hcomp : ∫ p : (ℝ ∙ u)ᗮ × ℝ, g (TauCeti.orthogonalLineEquiv u hu p) ∂(volume.prod volume) =
      ∫ x in Metric.closedBall (0 : E) 1, |⟪x, u⟫| := by
    rw [hmp.integral_comp (TauCeti.orthogonalLineEquiv u hu).toHomeomorph.measurableEmbedding g,
      integral_indicator isClosed_closedBall.measurableSet]
  rw [← hcomp, integral_prod_symm (fun p : (ℝ ∙ u)ᗮ × ℝ ↦ g (TauCeti.orthogonalLineEquiv u hu p))
    (hmp.integrable_comp_of_integrable hg_int)]
  have hinner_eval (t : ℝ) :
      ∫ y : (ℝ ∙ u)ᗮ, g (TauCeti.orthogonalLineEquiv u hu (y, t)) =
        (Set.Icc (-1 : ℝ) 1).indicator (fun s : ℝ ↦
          |s| * (Real.sqrt (1 - s ^ 2) ^ (n - 1) * unitBallVol (n - 1))) t := by
    have hpt (y : (ℝ ∙ u)ᗮ) : g (TauCeti.orthogonalLineEquiv u hu (y, t)) =
        {y : (ℝ ∙ u)ᗮ | (y : E) + t • u ∈ Metric.closedBall (0 : E) 1}.indicator
          (fun _ ↦ |t|) y := by
      have hin : ⟪(y : E) + t • u, u⟫ = t := by
        rw [inner_add_left, Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.2, zero_add,
          real_inner_smul_left, real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
      simp only [g, TauCeti.orthogonalLineEquiv_apply]
      by_cases hy : (y : E) + t • u ∈ Metric.closedBall (0 : E) 1
      · rw [Set.indicator_of_mem hy,
          Set.indicator_of_mem (show y ∈ {y : (ℝ ∙ u)ᗮ | (y : E) + t • u ∈ Metric.closedBall 0 1}
            from hy), hin]
      · rw [Set.indicator_of_notMem hy,
          Set.indicator_of_notMem (show y ∉ {y : (ℝ ∙ u)ᗮ | (y : E) + t • u ∈ Metric.closedBall 0 1}
            from hy)]
    simp_rw [hpt]
    have hslice_eq : {y : (ℝ ∙ u)ᗮ | (y : E) + t • u ∈ Metric.closedBall (0 : E) 1} =
        if ht : t ∈ Set.Icc (-1 : ℝ) 1 then
          Metric.closedBall (0 : (ℝ ∙ u)ᗮ) (Real.sqrt (1 - t ^ 2))
        else ∅ := by
      ext y
      have hnorm_sq : ‖(y : E) + t • u‖ ^ 2 = ‖y‖ ^ 2 + t ^ 2 := by
        rw [norm_add_sq_real, real_inner_smul_right,
          Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.2, mul_zero, mul_zero, add_zero,
          norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs]; rfl
      split_ifs with ht
      · have h1t : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
        simp only [Set.mem_ofPred_eq, mem_closedBall_zero_iff]
        rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, hnorm_sq, one_pow,
          ← sq_le_sq₀ (norm_nonneg y) (Real.sqrt_nonneg _), Real.sq_sqrt h1t]
        constructor <;> intro h <;> linarith
      · simp only [Set.mem_ofPred_eq, mem_closedBall_zero_iff, Set.mem_empty_iff_false, iff_false]
        intro h
        have hsq : ‖y‖ ^ 2 + t ^ 2 ≤ 1 := by
          have := (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr h; linarith
        have ht2 : t ^ 2 ≤ 1 := by linarith [sq_nonneg ‖y‖]
        exact ht (abs_le.mp (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_one.mpr ht2))
    rw [hslice_eq]
    by_cases ht : t ∈ Set.Icc (-1 : ℝ) 1
    · rw [dite_eq_left_iff.mpr fun h ↦ absurd ht h, Set.indicator_of_mem ht,
        integral_indicator isClosed_closedBall.measurableSet, setIntegral_const, smul_eq_mul,
        mul_comm]
      congr 1
      rw [Measure.addHaar_real_closedBall volume (0 : (ℝ ∙ u)ᗮ) (Real.sqrt_nonneg _),
        hdim_orth, TauCeti.volume_real_unitBall, hdim_orth, unitBallVol_def,
        TauCeti.volume_real_unitBall, finrank_euclideanSpace_fin]
    · rw [dite_eq_right_iff.mpr fun h ↦ absurd h ht, Set.indicator_of_notMem ht,
        Set.indicator_empty, integral_zero]
  simp_rw [hinner_eval]
  rw [integral_indicator measurableSet_Icc]
  have h1d : ∫ t in Set.Icc (-1 : ℝ) 1,
      |t| * (Real.sqrt (1 - t ^ 2) ^ (n - 1) * unitBallVol (n - 1)) =
      2 * unitBallVol (n - 1) / ((n : ℝ) + 1) := by
    let φ : ℝ → ℝ := fun t ↦ |t| * (Real.sqrt (1 - t ^ 2) ^ (n - 1) * unitBallVol (n - 1))
    change ∫ t in Set.Icc (-1 : ℝ) 1, φ t = _
    have hcont : ContinuousOn φ (Set.Icc (-1 : ℝ) 1) :=
      (by dsimp [φ]; fun_prop : Continuous φ).continuousOn
    rw [integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hcont.mono fun x hx ↦ by
          rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hx
          exact ⟨hx.1, hx.2.trans zero_le_one⟩).intervalIntegrable
        (hcont.mono fun x hx ↦ by
          rw [Set.uIcc_of_le zero_le_one] at hx
          exact ⟨by linarith [hx.1], hx.2⟩).intervalIntegrable]
    have hneg : ∫ t in (-1 : ℝ)..0, φ t = ∫ t in (0 : ℝ)..1, φ t := by
      have h1 : ∫ t in (-1 : ℝ)..0, φ t = ∫ t in (-1 : ℝ)..0, φ (-t) :=
        intervalIntegral.integral_congr fun t _ ↦ by simp [φ]
      rw [h1, intervalIntegral.integral_comp_neg]; simp
    rw [hneg, ← two_mul]
    have hpos_int : ∫ t in (0 : ℝ)..1, φ t = unitBallVol (n - 1) / ((n : ℝ) + 1) := by
      have hcongr : ∫ t in (0 : ℝ)..1, φ t =
          unitBallVol (n - 1) * ∫ t in (0 : ℝ)..1, t * (1 - t ^ 2) ^ (((n : ℝ) - 1) / 2) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [Set.uIcc_of_le zero_le_one] at ht
        have h1t : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
        dsimp only [φ]
        rw [abs_of_nonneg ht.1, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
          ← Real.rpow_mul h1t, Nat.cast_sub hn1, Nat.cast_one]; ring_nf
      rw [hcongr]
      let p : ℝ := ((n : ℝ) + 1) / 2
      have hp_pos : 0 < p := by positivity
      let F : ℝ → ℝ := fun t ↦ -((1 - t ^ 2) ^ p) / (2 * p)
      have hF_cont : ContinuousOn F (Set.Icc 0 1) :=
        ((continuous_const.sub (continuous_pow 2)).rpow_const fun _ ↦
          Or.inr hp_pos.le).neg.continuousOn.div_const _
      have hF_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
          HasDerivAt F (t * (1 - t ^ 2) ^ (((n : ℝ) - 1) / 2)) t := fun t ht ↦ by
        have h1t_pos : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
        have hd_pow := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t)).rpow_const
          (p := p) (Or.inl h1t_pos.ne')
        have hval : -((0 - (2 : ℕ) * t ^ (2 - 1)) * p * (1 - t ^ 2) ^ (p - 1)) / (2 * p) =
            t * (1 - t ^ 2) ^ (((n : ℝ) - 1) / 2) := by
          rw [show p - 1 = ((n : ℝ) - 1) / 2 by dsimp [p]; ring]
          norm_num; field_simp [hp_pos.ne']
        exact hval ▸ hd_pow.neg.div_const (2 * p)
      have hnm1_nn : 0 ≤ ((n : ℝ) - 1) / 2 := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        linarith
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hF_cont
        hF_deriv ((Continuous.mul continuous_id
          ((continuous_const.sub (continuous_pow 2)).rpow_const fun _ ↦
            Or.inr hnm1_nn)).intervalIntegrable 0 1)
      rw [hftc]; dsimp [F, p]
      rw [one_pow, sub_self, Real.zero_rpow hp_pos.ne', zero_pow two_ne_zero, sub_zero,
        Real.one_rpow]
      have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hn1_ne]; ring
    rw [hpos_int]; ring
  rw [h1d]
  have hn0 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hω0 : unitBallVol n ≠ 0 := (unitBallVol_pos n).ne'
  change (unitBallVol n)⁻¹ * (2 * unitBallVol (n - 1) / ((n : ℝ) + 1)) =
    2 * unitBallVol (n - 1) / (((n : ℝ) + 1) * unitBallVol n)
  field_simp [hn0, hω0]

/-- **Centroid body of a closed Euclidean ball**: in positive dimension `1 ≤ finrank ℝ E`,
for any `r > 0`,
`Γ(B(0, r)) = B(0, (2 * ω_{n-1} / ((n + 1) * ω_n)) * r)`. -/
theorem centroidBody_closedBall [Nontrivial E] {r : ℝ} (hr : 0 < r) :
    (closedBall (0 : E) _ hr.le).centroidBody =
      closedBall (0 : E)
        _ (show 0 ≤ (2 * unitBallVol (finrank ℝ E - 1) /
            (((finrank ℝ E : ℝ) + 1) * unitBallVol (finrank ℝ E))) * r by
          have := unitBallVol_pos (finrank ℝ E - 1)
          have := unitBallVol_pos (finrank ℝ E)
          positivity) := by
  set c : ℝ := 2 * unitBallVol (finrank ℝ E - 1) /
    (((finrank ℝ E : ℝ) + 1) * unitBallVol (finrank ℝ E))
  have hc : 0 ≤ c := by
    have := unitBallVol_pos (finrank ℝ E - 1); have := unitBallVol_pos (finrank ℝ E); positivity
  have hunit : (closedBall (0 : E) 1 zero_le_one).centroidBody = closedBall (0 : E) _ hc := by
    refine eq_iff_innerSupportFun_eq.mpr (funext fun u ↦ ?_)
    rw [innerSupportFun_centroidBody, innerSupportFun_eq_supportFun_toDual,
      supportFun_closedBall, LinearIsometryEquiv.norm_map, map_zero, zero_add]
    by_cases hu : u = 0; · simp [hu]
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    let u₀ : E := ‖u‖⁻¹ • u
    have hu₀ : ‖u₀‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
    have hu_eq : u = ‖u‖ • u₀ := by simp [u₀, smul_smul, mul_inv_cancel₀ hu_pos.ne']
    conv_lhs => rw [hu_eq]
    rw [centroidSupportFun_smul_right, abs_of_pos hu_pos,
      centroidSupportFun_closedBall_one hu₀, mul_comm]
  have hball_smul : closedBall (0 : E) _ hr.le = r • closedBall (0 : E) 1 zero_le_one := by
    ext x
    rw [coe_closedBall, coe_smul, coe_closedBall, Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne',
      mem_closedBall_zero_iff, mem_closedBall_zero_iff, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_le_iff₀ hr, mul_one]
  rw [hball_smul, centroidBody_smul hr.ne', abs_of_pos hr, hunit]
  ext x
  rw [coe_smul, coe_closedBall, coe_closedBall, Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne',
    mem_closedBall_zero_iff, mem_closedBall_zero_iff, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_le_iff₀ hr, mul_comm c r]

private lemma tendsto_centroidBody_of_symmDiff_tendsto {α : Type*} {l : Filter α}
    {L : α → ConvexBody E} {K : ConvexBody E} {R : ℝ} (hR : 0 < R)
    (hK_sub : (K : Set E) ⊆ Metric.closedBall (0 : E) R)
    (hL_sub : ∀ᶠ a in l, (L a : Set E) ⊆ Metric.closedBall (0 : E) R)
    (hK : (interior (K : Set E)).Nonempty)
    (hsymm : Tendsto (fun a ↦ volume.real ((L a : Set E) ∆ (K : Set E))) l (𝓝 0)) :
    Tendsto (fun a ↦ (L a).centroidBody) l (𝓝 K.centroidBody) := by
  have hvol_pos : 0 < volume.real (K : Set E) := volume_real_pos_of_interior_nonempty hK
  have hvol_lim : Tendsto (fun a ↦ volume.real (L a : Set E)) l (𝓝 (volume.real (K : Set E))) := by
    rw [Metric.tendsto_nhds]; intro δ hδ
    filter_upwards [(Metric.tendsto_nhds.mp hsymm) δ hδ] with a ha
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at ha
    exact (abs_volume_real_sub_le_symmDiff (L a) K).trans_lt ha
  have hinv_lim : Tendsto (fun a ↦ (volume.real (L a : Set E))⁻¹) l
      (𝓝 (volume.real (K : Set E))⁻¹) := hvol_lim.inv₀ hvol_pos.ne'
  rw [Metric.tendsto_nhds]; intro ε hε
  set M_K : ℝ := K.maxNorm * volume.real (K : Set E) + 1
  have hMK_pos : 0 < M_K := by have := K.maxNorm_nonneg; positivity
  filter_upwards [hL_sub,
    (Metric.tendsto_nhds.mp hvol_lim) (volume.real (K : Set E) / 2) (half_pos hvol_pos),
    (Metric.tendsto_nhds.mp hsymm) (ε * volume.real (K : Set E) / (8 * R)) (by positivity),
    (Metric.tendsto_nhds.mp hinv_lim) (ε / (4 * M_K)) (by positivity)]
    with a ha_sub ha_vol ha_symm ha_inv
  have hvola_pos : volume.real (K : Set E) / 2 < volume.real (L a : Set E) := by
    rw [Real.dist_eq] at ha_vol; linarith [(abs_lt.mp ha_vol).1]
  have hsymm_lt : volume.real ((L a : Set E) ∆ (K : Set E)) <
      ε * volume.real (K : Set E) / (8 * R) := by
    simpa [Real.dist_eq, abs_of_nonneg measureReal_nonneg] using ha_symm
  have hinv_lt : |(volume.real (L a : Set E))⁻¹ - (volume.real (K : Set E))⁻¹| <
      ε / (4 * M_K) := by simpa [Real.dist_eq] using ha_inv
  rw [dist_eq_sSup_closedBall_abs_supportFun_sub]
  refine lt_of_le_of_lt (csSup_le ((Metric.nonempty_closedBall.mpr zero_le_one).image _) ?_)
    (by linarith : ε / 2 < ε)
  rintro _ ⟨f, hf, rfl⟩
  dsimp only
  let u : E := (InnerProductSpace.toDual ℝ E).symm f
  have hu_norm : ‖u‖ ≤ 1 := by simpa [u] using mem_closedBall_zero_iff.mp hf
  have hfa (M : ConvexBody E) : M.centroidBody.supportFun f = M.centroidSupportFun u := by
    rw [show f = InnerProductSpace.toDual ℝ E u by simp [u],
      ← innerSupportFun_eq_supportFun_toDual, innerSupportFun_centroidBody]
  rw [hfa (L a), hfa K, centroidSupportFun_def, centroidSupportFun_def]
  set Ia : ℝ := ∫ x in (L a : Set E), |⟪x, u⟫|
  set IK : ℝ := ∫ x in (K : Set E), |⟪x, u⟫|
  have hIK_nonneg : 0 ≤ IK := setIntegral_nonneg K.isClosed.measurableSet fun _ _ ↦ abs_nonneg _
  have hIK_le : IK ≤ M_K := by
    have hle := setIntegral_mono_on (K.integrableOn_abs_inner u)
      (integrableOn_const (C := K.maxNorm) K.isCompact.measure_lt_top.ne)
      K.isClosed.measurableSet fun x hx ↦ (abs_real_inner_le_norm x u).trans
        ((mul_le_mul_of_nonneg_right (K.norm_le_maxNorm hx) (norm_nonneg u)).trans
          (mul_le_of_le_one_right K.maxNorm_nonneg hu_norm))
    simp only [setIntegral_const, smul_eq_mul] at hle; dsimp [M_K]; linarith
  have hI_diff : |Ia - IK| ≤ R * volume.real ((L a : Set E) ∆ (K : Set E)) := by
    have hsplit (A B : ConvexBody E) :
        ∫ x in (A : Set E), |⟪x, u⟫| =
          (∫ x in (A : Set E) \ (B : Set E), |⟪x, u⟫|) +
            (∫ x in (A : Set E) ∩ (B : Set E), |⟪x, u⟫|) := by
      rw [← setIntegral_union disjoint_sdiff_inter
        (A.isClosed.measurableSet.inter B.isClosed.measurableSet)
        ((A.integrableOn_abs_inner u).mono_set sdiff_subset)
        ((A.integrableOn_abs_inner u).mono_set inter_subset_left), sdiff_union_inter]
    have hd : Ia - IK = (∫ x in (L a : Set E) \ (K : Set E), |⟪x, u⟫|) -
        (∫ x in (K : Set E) \ (L a : Set E), |⟪x, u⟫|) := by
      dsimp [Ia, IK]; rw [hsplit (L a) K, hsplit K (L a), Set.inter_comm (K : Set E)]; ring
    have hb (A B : ConvexBody E) (hAR : (A : Set E) ⊆ Metric.closedBall (0 : E) R) :
        0 ≤ ∫ x in (A : Set E) \ (B : Set E), |⟪x, u⟫| ∧
        ∫ x in (A : Set E) \ (B : Set E), |⟪x, u⟫| ≤
          R * volume.real ((A : Set E) \ (B : Set E)) :=
      ⟨setIntegral_nonneg (A.isClosed.measurableSet.diff B.isClosed.measurableSet)
          fun _ _ ↦ abs_nonneg _, by
        simpa [setIntegral_const, smul_eq_mul, mul_comm] using setIntegral_mono_on
          ((A.integrableOn_abs_inner u).mono_set sdiff_subset)
          (integrableOn_const (C := R) (ne_top_of_le_ne_top A.isCompact.measure_lt_top.ne
            (measure_mono sdiff_subset)))
          (A.isClosed.measurableSet.diff B.isClosed.measurableSet)
          fun x hx ↦ (abs_real_inner_le_norm x u).trans
            ((mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.mp (hAR hx.1))
              (norm_nonneg u)).trans (mul_le_of_le_one_right hR.le hu_norm))⟩
    obtain ⟨h1a, h2a⟩ := hb (L a) K ha_sub
    obtain ⟨h1K, h2K⟩ := hb K (L a) hK_sub
    have hsymm_eq := volume_real_symmDiff_eq (L a) K
    rw [hd, hsymm_eq, mul_add, abs_le]; exact ⟨by linarith, by linarith⟩
  have hterm1 : |(volume.real (L a : Set E))⁻¹ * (Ia - IK)| ≤ ε / 4 := by
    have hvola_pos' : 0 < volume.real (L a : Set E) := by linarith
    rw [abs_mul, abs_of_pos (inv_pos.mpr hvola_pos')]
    have hinv_le : (volume.real (L a : Set E))⁻¹ ≤ 2 / volume.real (K : Set E) := by
      rw [inv_le_iff_one_le_mul₀' hvola_pos', mul_comm]
      calc (1 : ℝ) = (2 / volume.real (K : Set E)) * (volume.real (K : Set E) / 2) := by
            field_simp [hvol_pos.ne']
        _ ≤ (2 / volume.real (K : Set E)) * volume.real (L a : Set E) := by gcongr
    calc (volume.real (L a : Set E))⁻¹ * |Ia - IK|
        ≤ (2 / volume.real (K : Set E)) * (R * volume.real ((L a : Set E) ∆ (K : Set E))) :=
          mul_le_mul hinv_le hI_diff (abs_nonneg _) (by positivity)
      _ ≤ (2 / volume.real (K : Set E)) * (R * (ε * volume.real (K : Set E) / (8 * R))) := by gcongr
      _ = ε / 4 := by field_simp [hvol_pos.ne', hR.ne']; ring
  have hterm2 : |((volume.real (L a : Set E))⁻¹ - (volume.real (K : Set E))⁻¹) * IK| ≤ ε / 4 := by
    rw [abs_mul, abs_of_nonneg hIK_nonneg]
    calc |(volume.real (L a : Set E))⁻¹ - (volume.real (K : Set E))⁻¹| * IK
        ≤ (ε / (4 * M_K)) * M_K := mul_le_mul hinv_lt.le hIK_le hIK_nonneg (by positivity)
      _ = ε / 4 := by field_simp [hMK_pos.ne']
  rw [show (volume.real (L a : Set E))⁻¹ * Ia - (volume.real (K : Set E))⁻¹ * IK =
      (volume.real (L a : Set E))⁻¹ * (Ia - IK) +
        ((volume.real (L a : Set E))⁻¹ - (volume.real (K : Set E))⁻¹) * IK by ring]
  exact (abs_add_le _ _).trans (by linarith)

/-- **Hausdorff continuity of `ConvexBody.centroidBody`**: if `L a → K` in the Hausdorff metric
on `ConvexBody E` and `K` has nonempty interior, then `(L a).centroidBody → K.centroidBody` in
the Hausdorff metric. -/
theorem tendsto_centroidBody_of_tendsto {α : Type*} {l : Filter α}
    {L : α → ConvexBody E} {K : ConvexBody E}
    (hK : (interior (K : Set E)).Nonempty) (hL : Tendsto L l (𝓝 K)) :
    Tendsto (fun a ↦ (L a).centroidBody) l (𝓝 K.centroidBody) := by
  refine tendsto_centroidBody_of_symmDiff_tendsto (R := K.maxNorm + 1)
    (by linarith [K.maxNorm_nonneg])
    (fun x hx ↦ mem_closedBall_zero_iff.mpr (by linarith [K.norm_le_maxNorm hx])) ?_ hK
    (tendsto_volume_real_symmDiff_of_tendsto hL)
  filter_upwards [(Metric.tendsto_nhds.mp hL) 1 zero_lt_one] with a ha x hx
  have hed : Metric.hausdorffEDist (L a : Set E) (K : Set E) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (L a).nonempty K.nonempty
      (L a).isCompact.isBounded K.isCompact.isBounded
  obtain ⟨y, hy, hxy⟩ :=
    Metric.exists_dist_lt_of_hausdorffDist_lt hx (by rwa [hausdorffDist_coe]) hed
  have hnorm : ‖x‖ ≤ ‖y‖ + dist x y := by
    rw [dist_eq_norm]; exact (norm_le_insert' x y).trans (by rw [add_comm, norm_sub_rev])
  exact mem_closedBall_zero_iff.mpr (by linarith [K.norm_le_maxNorm hy, hxy])

end CentroidBody

/-! ### Section 2: Steiner Contraction of Centroid-Body Volume -/

section SteinerContraction

section SteinerLineSection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E]

private lemma measurable_midpoint_fiber (L : ConvexBody E) {w : E} (hw : ‖w‖ = 1) :
    Measurable (fun y : (ℝ ∙ w)ᗮ ↦
      (sInf {s : ℝ | (y : E) + s • w ∈ (L : Set E)} +
        sSup {s : ℝ | (y : E) + s • w ∈ (L : Set E)}) / 2) := by
  let I (y : (ℝ ∙ w)ᗮ) : Set ℝ := {s : ℝ | (y : E) + s • w ∈ (L : Set E)}
  let shadow : Set (ℝ ∙ w)ᗮ := {y : (ℝ ∙ w)ᗮ | (I y).Nonempty}
  let p : E → (ℝ ∙ w)ᗮ :=
    fun x ↦ ⟨(ℝ ∙ w)ᗮ.starProjection x, Submodule.starProjection_apply_mem _ x⟩
  have hp_cont : Continuous p := (ℝ ∙ w)ᗮ.starProjection.continuous.subtype_mk _
  have hproj_line (y : (ℝ ∙ w)ᗮ) (s : ℝ) : p ((y : E) + s • w) = y := by
    apply Subtype.ext; dsimp only [p]
    rw [map_add, map_smul, Submodule.starProjection_eq_self_iff.mpr y.2,
      Submodule.starProjection_orthogonalComplement_singleton_eq_zero, smul_zero, add_zero]
  have hmem_L (x : E) : (p x : E) + ⟪w, x⟫ • w ∈ (L : Set E) ↔ x ∈ (L : Set E) := by
    dsimp only [p]; rw [starProjection_orth_add_inner_smul hw x]
  have hshadow_eq : shadow = p '' (L : Set E) := by
    ext y; constructor
    · rintro ⟨s, hs⟩; exact ⟨(y : E) + s • w, hs, hproj_line y s⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨⟪w, x⟫, (hmem_L x).mpr hx⟩
  have hshadow_meas : MeasurableSet shadow :=
    (hshadow_eq.symm ▸ L.isCompact.image hp_cont).isClosed.measurableSet
  have hclosed_slice (P : ℝ → Prop) (hP : IsClosed {x : E | P ⟪w, x⟫}) :
      IsClosed {y ∈ shadow | ∃ s, P s ∧ (y : E) + s • w ∈ (L : Set E)} := by
    have himg : {y ∈ shadow | ∃ s, P s ∧ (y : E) + s • w ∈ (L : Set E)} =
        p '' ((L : Set E) ∩ {x : E | P ⟪w, x⟫}) := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_inter_iff]
      refine ⟨fun ⟨_, s, hPs, hmem⟩ ↦ ⟨(y : E) + s • w,
          ⟨hmem, by rwa [TauCeti.inner_add_smul w hw y s]⟩, hproj_line y s⟩, ?_⟩
      rintro ⟨x, ⟨hxL, hxP⟩, rfl⟩
      exact ⟨⟨⟪w, x⟫, (hmem_L x).mpr hxL⟩, ⟪w, x⟫, hxP, (hmem_L x).mpr hxL⟩
    exact himg.symm ▸ ((L.isCompact.inter_right hP).image hp_cont).isClosed
  have hsup_meas : Measurable (fun y : (ℝ ∙ w)ᗮ ↦ sSup (I y)) := by
    refine measurable_of_Ici fun c ↦ ?_
    have hset : (fun y : (ℝ ∙ w)ᗮ ↦ sSup (I y)) ⁻¹' Set.Ici c =
        ({y ∈ shadow | ∃ s, c ≤ s ∧ (y : E) + s • w ∈ (L : Set E)}) ∪
          (if c ≤ 0 then shadowᶜ else ∅) := by
      ext y; simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_union]
      by_cases hy : y ∈ shadow
      · have hI_cpt := isCompact_lineSection_aux L hw y
        have hnc : y ∉ (if c ≤ 0 then shadowᶜ else ∅) := by split_ifs <;> simp [hy]
        simp only [Set.mem_ofPred_eq, hy, true_and, hnc, or_false]
        exact ⟨fun hc ↦ ⟨sSup (I y), hc, hI_cpt.sSup_mem hy⟩,
          fun ⟨s, hs, hm⟩ ↦ hs.trans (le_csSup hI_cpt.bddAbove hm)⟩
      · simp only [Set.not_nonempty_iff_eq_empty.mp hy, Real.sSup_empty, Set.mem_ofPred_eq, hy,
          false_and, false_or]; split_ifs with hc <;> simp [hc, hy]
    rw [hset]
    refine (hclosed_slice (fun s ↦ c ≤ s) (isClosed_le continuous_const
      (continuous_const.inner continuous_id))).measurableSet.union ?_
    split_ifs; exacts [hshadow_meas.compl, MeasurableSet.empty]
  have hinf_meas : Measurable (fun y : (ℝ ∙ w)ᗮ ↦ sInf (I y)) := by
    refine measurable_of_Iic fun c ↦ ?_
    have hset : (fun y : (ℝ ∙ w)ᗮ ↦ sInf (I y)) ⁻¹' Set.Iic c =
        ({y ∈ shadow | ∃ s, s ≤ c ∧ (y : E) + s • w ∈ (L : Set E)}) ∪
          (if 0 ≤ c then shadowᶜ else ∅) := by
      ext y; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union]
      by_cases hy : y ∈ shadow
      · have hI_cpt := isCompact_lineSection_aux L hw y
        have hnc : y ∉ (if 0 ≤ c then shadowᶜ else ∅) := by split_ifs <;> simp [hy]
        simp only [Set.mem_ofPred_eq, hy, true_and, hnc, or_false]
        exact ⟨fun hc ↦ ⟨sInf (I y), hc, hI_cpt.sInf_mem hy⟩,
          fun ⟨s, hs, hm⟩ ↦ (csInf_le hI_cpt.bddBelow hm).trans hs⟩
      · simp only [Set.not_nonempty_iff_eq_empty.mp hy, Real.sInf_empty, Set.mem_ofPred_eq, hy,
          false_and, false_or]; split_ifs with hc <;> simp [hc, hy]
    rw [hset]
    refine (hclosed_slice (fun s ↦ s ≤ c) (isClosed_le
      (continuous_const.inner continuous_id) continuous_const)).measurableSet.union ?_
    split_ifs; exacts [hshadow_meas.compl, MeasurableSet.empty]
  exact (hinf_meas.add hsup_meas).div_const 2

end SteinerLineSection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private noncomputable def closedSteinerBody (L : ConvexBody E)
    (hL : (interior (L : Set E)).Nonempty) {w : E} (hw : ‖w‖ = 1) : ConvexBody E where
  carrier := closure (TauCeti.steinerSymmetrization w hw (L : Set E))
  convex' := (TauCeti.convex_steinerSymmetrization w hw L.convex).closure
  isCompact' := by
    have hL_ball : (L : Set E) ⊆ Metric.ball (0 : E) (L.maxNorm + 1) := fun x hx ↦ by
      rw [Metric.mem_ball, dist_zero_right]; linarith [L.norm_le_maxNorm hx]
    have hT_sub : TauCeti.steinerSymmetrization w hw (L : Set E) ⊆
        Metric.ball (0 : E) (L.maxNorm + 1) := by
      simpa [TauCeti.steinerSymmetrization_ball_zero] using
        TauCeti.steinerSymmetrization_mono w hw hL_ball
    exact (isCompact_closedBall (0 : E) (L.maxNorm + 1)).of_isClosed_subset isClosed_closure
      (closure_minimal (hT_sub.trans ball_subset_closedBall) isClosed_closedBall)
  nonempty' := by
    have hpos : 0 < volume (TauCeti.steinerSymmetrization w hw (L : Set E)) := by
      rw [TauCeti.volume_steinerSymmetrization w hw L.isClosed.measurableSet.nullMeasurableSet]
      exact L.convex.addHaar_pos_iff_interior_nonempty.mpr hL
    have hne : (TauCeti.steinerSymmetrization w hw (L : Set E)).Nonempty :=
      Set.nonempty_iff_ne_empty.mpr fun h ↦ by simp [h] at hpos
    exact hne.mono subset_closure

private lemma coe_closedSteinerBody_ae_eq (L : ConvexBody E)
    (hL : (interior (L : Set E)).Nonempty) {w : E} (hw : ‖w‖ = 1) :
    (closedSteinerBody L hL hw : Set E) =ᵐ[volume]
      TauCeti.steinerSymmetrization w hw (L : Set E) := by
  have hfin : ∃ R > 0, volume (Metric.thickening R (L : Set E)) ≠ ∞ := by
    refine ⟨1, one_pos, ne_top_of_le_ne_top (measure_ball_lt_top (μ := volume) (x := (0 : E))
      (r := L.maxNorm + 1)).ne (measure_mono fun x hx ↦ ?_)⟩
    obtain ⟨y, hy, hxy⟩ := Metric.mem_thickening_iff.mp hx
    rw [Metric.mem_ball, dist_zero_right]
    have htri : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
      simpa only [sub_add_cancel] using norm_add_le (x - y) y
    linarith [show ‖x - y‖ < 1 by rwa [← dist_eq_norm], L.norm_le_maxNorm hy]
  exact TauCeti.closure_steinerSymmetrization_ae_eq w hw L.isClosed hfin

private lemma volume_real_closedSteinerBody (L : ConvexBody E)
    (hL : (interior (L : Set E)).Nonempty) {w : E} (hw : ‖w‖ = 1) :
    volume.real (closedSteinerBody L hL hw : Set E) = volume.real (L : Set E) := by
  rw [measureReal_def, measureReal_def, measure_congr (coe_closedSteinerBody_ae_eq L hL hw),
    TauCeti.volume_steinerSymmetrization w hw L.isClosed.measurableSet.nullMeasurableSet]

private lemma interior_nonempty_closedSteinerBody (L : ConvexBody E)
    (hL : (interior (L : Set E)).Nonempty) {w : E} (hw : ‖w‖ = 1) :
    (interior (closedSteinerBody L hL hw : Set E)).Nonempty := by
  refine ((closedSteinerBody L hL hw).convex.addHaar_pos_iff_interior_nonempty (μ := volume)).mp ?_
  have hpos : 0 < volume.real (closedSteinerBody L hL hw : Set E) := by
    rw [volume_real_closedSteinerBody L hL hw]; exact volume_real_pos_of_interior_nonempty hL
  exact pos_iff_ne_zero.mpr fun h0 ↦ by
    rw [measureReal_def, h0, ENNReal.toReal_zero] at hpos; exact lt_irrefl 0 hpos

private lemma integral_eq_integral_orthogonalLineEquiv {w : E} (hw : ‖w‖ = 1)
    {s : Set E} (hs : IsClosed s) {f : E → ℝ} (hf : IntegrableOn f s volume) :
    ∫ z in s, f z = ∫ y : (ℝ ∙ w)ᗮ, ∫ ξ : ℝ,
      s.indicator f ((y : E) + ξ • w) := by
  have hmp := TauCeti.measurePreserving_orthogonalLineEquiv w hw
  rw [← integral_indicator hs.measurableSet,
    ← hmp.integral_comp (TauCeti.orthogonalLineEquiv w hw).toHomeomorph.measurableEmbedding
      (s.indicator f)]
  rw [integral_prod (fun p : (ℝ ∙ w)ᗮ × ℝ ↦ s.indicator f (TauCeti.orthogonalLineEquiv w hw p))
    (hmp.integrable_comp_of_integrable (hf.integrable_indicator hs.measurableSet))]
  simp only [TauCeti.orthogonalLineEquiv_apply]

private lemma volume_real_centroidBody_closedSteinerBody_le
    {L : ConvexBody E} (hL : (interior (L : Set E)).Nonempty) {w : E} (hw : ‖w‖ = 1) :
    volume.real ((closedSteinerBody L hL hw).centroidBody : Set E) ≤
      volume.real (L.centroidBody : Set E) := by
  let S : ConvexBody E := closedSteinerBody L hL hw
  let T : Set E := TauCeti.steinerSymmetrization w hw (L : Set E)
  have hST : (S : Set E) =ᵐ[volume] T := coe_closedSteinerBody_ae_eq L hL hw
  have hvol_S : volume.real (S : Set E) = volume.real (L : Set E) :=
    volume_real_closedSteinerBody L hL hw
  have hvol_pos : 0 < volume.real (L : Set E) := volume_real_pos_of_interior_nonempty hL
  let I (y : (ℝ ∙ w)ᗮ) : Set ℝ := {s : ℝ | (y : E) + s • w ∈ (L : Set E)}
  let m (y : (ℝ ∙ w)ᗮ) : ℝ := (sInf (I y) + sSup (I y)) / 2
  have hm_meas : Measurable m := measurable_midpoint_fiber L hw
  have hm_bdd : ∀ y : (ℝ ∙ w)ᗮ, |m y| ≤ L.maxNorm := fun y ↦ by
    dsimp [m]
    by_cases hne : (I y).Nonempty
    · have hI_cpt := isCompact_lineSection_aux L hw y
      have hmem_le : ∀ s ∈ I y, |s| ≤ L.maxNorm := fun s hs ↦ by
        calc |s| = |⟪w, (y : E) + s • w⟫| := by rw [TauCeti.inner_add_smul w hw y s]
          _ ≤ ‖w‖ * ‖(y : E) + s • w‖ := abs_real_inner_le_norm _ _
          _ ≤ 1 * L.maxNorm := by rw [hw]; gcongr; exact L.norm_le_maxNorm hs
          _ = L.maxNorm := one_mul _
      have h1 := abs_le.mp (hmem_le _ (hI_cpt.sInf_mem hne))
      have h2 := abs_le.mp (hmem_le _ (hI_cpt.sSup_mem hne))
      rw [abs_le]; exact ⟨by linarith, by linarith⟩
    · simp [Set.not_nonempty_iff_eq_empty.mp hne, L.maxNorm_nonneg]
  let mExt (z : E) : ℝ := m ((TauCeti.orthogonalLineEquiv w hw).symm z).1
  have hmExt_meas : Measurable mExt :=
    hm_meas.comp (continuous_fst.comp (TauCeti.orthogonalLineEquiv w hw).symm.continuous).measurable
  have hmExt_orth (y : (ℝ ∙ w)ᗮ) (ξ : ℝ) : mExt ((y : E) + ξ • w) = m y := by
    have heq : (TauCeti.orthogonalLineEquiv w hw).symm ((y : E) + ξ • w) = (y, ξ) := by
      simpa only [TauCeti.orthogonalLineEquiv_apply] using
        (TauCeti.orthogonalLineEquiv w hw).symm_apply_apply (y, ξ)
    simp [mExt, heq]
  let hΩ (v : WithLp 2 (E × ℝ)) : ℝ :=
    (volume.real (L : Set E))⁻¹ *
      ∫ z in (S : Set E), |⟪z, (WithLp.ofLp v).1⟫ + (WithLp.ofLp v).2 * mExt z|
  have hint_Ω (v : WithLp 2 (E × ℝ)) :
      IntegrableOn (fun z : E ↦ |⟪z, (WithLp.ofLp v).1⟫ + (WithLp.ofLp v).2 * mExt z|)
        (S : Set E) volume := by
    have hmeas : AEStronglyMeasurable
        (fun z : E ↦ |⟪z, (WithLp.ofLp v).1⟫ + (WithLp.ofLp v).2 * mExt z|)
        (volume.restrict (S : Set E)) :=
      (continuous_abs.measurable.comp ((continuous_id.inner continuous_const).measurable.add
        (measurable_const.mul hmExt_meas))).aestronglyMeasurable
    refine Integrable.mono' (integrableOn_const S.isCompact.measure_lt_top.ne
      (C := S.maxNorm * ‖(WithLp.ofLp v).1‖ + |(WithLp.ofLp v).2| * L.maxNorm)) hmeas ?_
    filter_upwards [ae_restrict_mem S.isClosed.measurableSet] with z hz
    rw [Real.norm_eq_abs, abs_abs]
    calc |⟪z, (WithLp.ofLp v).1⟫ + (WithLp.ofLp v).2 * mExt z|
        ≤ |⟪z, (WithLp.ofLp v).1⟫| + |(WithLp.ofLp v).2 * mExt z| := abs_add_le _ _
      _ ≤ S.maxNorm * ‖(WithLp.ofLp v).1‖ + |(WithLp.ofLp v).2| * L.maxNorm := by
          rw [abs_mul]
          exact add_le_add ((abs_real_inner_le_norm z _).trans
              (mul_le_mul_of_nonneg_right (S.norm_le_maxNorm hz) (norm_nonneg _)))
            (mul_le_mul_of_nonneg_left (hm_bdd _) (abs_nonneg _))
  have hhΩ_hom : ∀ (v : WithLp 2 (E × ℝ)) (c : ℝ), 0 ≤ c → hΩ (c • v) = c * hΩ v := by
    intro v c hc
    have hpt : (fun z : E ↦ |⟪z, (WithLp.ofLp (c • v)).1⟫ + (WithLp.ofLp (c • v)).2 * mExt z|) =
        fun z : E ↦ c * |⟪z, (WithLp.ofLp v).1⟫ + (WithLp.ofLp v).2 * mExt z| := funext fun z ↦ by
      change |⟪z, c • (WithLp.ofLp v).1⟫ + (c * (WithLp.ofLp v).2) * mExt z| = _
      rw [real_inner_smul_right, mul_assoc, ← mul_add, abs_mul, abs_of_nonneg hc]
    dsimp only [hΩ]; rw [hpt, integral_const_mul]; ring
  have hhΩ_sub : ∀ v₁ v₂ : WithLp 2 (E × ℝ), hΩ (v₁ + v₂) ≤ hΩ v₁ + hΩ v₂ := by
    intro v₁ v₂; dsimp only [hΩ]; rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hvol_pos.le)
    rw [← integral_add (hint_Ω v₁) (hint_Ω v₂)]
    refine setIntegral_mono_on (hint_Ω (v₁ + v₂)) ((hint_Ω v₁).add (hint_Ω v₂))
      S.isClosed.measurableSet fun z _ ↦ ?_
    change |⟪z, (WithLp.ofLp v₁).1 + (WithLp.ofLp v₂).1⟫ +
      ((WithLp.ofLp v₁).2 + (WithLp.ofLp v₂).2) * mExt z| ≤ _
    rw [inner_add_right, add_mul,
      show ⟪z, (WithLp.ofLp v₁).1⟫ + ⟪z, (WithLp.ofLp v₂).1⟫ +
        ((WithLp.ofLp v₁).2 * mExt z + (WithLp.ofLp v₂).2 * mExt z) =
        (⟪z, (WithLp.ofLp v₁).1⟫ + (WithLp.ofLp v₁).2 * mExt z) +
          (⟪z, (WithLp.ofLp v₂).1⟫ + (WithLp.ofLp v₂).2 * mExt z) by ring]
    exact abs_add_le _ _
  let Ω : ConvexBody (WithLp 2 (E × ℝ)) := ofInnerSupportFun hΩ hhΩ_hom hhΩ_sub
  let π (t : ℝ) : WithLp 2 (E × ℝ) →L[ℝ] E :=
    { toFun := fun q ↦ (WithLp.ofLp q).1 + (t * (WithLp.ofLp q).2) • w
      map_add' := fun q₁ q₂ ↦ by
        change ((WithLp.ofLp q₁).1 + (WithLp.ofLp q₂).1) +
            (t * ((WithLp.ofLp q₁).2 + (WithLp.ofLp q₂).2)) • w = _
        rw [mul_add, add_smul]; abel
      map_smul' := fun c q ↦ by
        change c • (WithLp.ofLp q).1 + (t * (c * (WithLp.ofLp q).2)) • w =
          c • ((WithLp.ofLp q).1 + (t * (WithLp.ofLp q).2) • w)
        rw [smul_add, smul_smul, show t * (c * (WithLp.ofLp q).2) = c * (t * (WithLp.ofLp q).2)
          by ring]
      cont := by fun_prop }
  have hsupp_π (t : ℝ) (u : E) :
      (Ω.map (π t)).innerSupportFun u =
        (volume.real (L : Set E))⁻¹ * ∫ z in (S : Set E), |⟪z + (t * mExt z) • w, u⟫| := by
    let v : WithLp 2 (E × ℝ) := WithLp.toLp 2 (u, t * ⟪w, u⟫)
    have hinner_π (q : WithLp 2 (E × ℝ)) : ⟪π t q, u⟫ = ⟪q, v⟫ := by
      rw [WithLp.prod_inner_apply]
      change ⟪(WithLp.ofLp q).1 + (t * (WithLp.ofLp q).2) • w, u⟫ =
        ⟪(WithLp.ofLp q).1, u⟫ + (t * ⟪w, u⟫) * (WithLp.ofLp q).2
      rw [inner_add_left, real_inner_smul_left]; ring
    have heq_supp : (Ω.map (π t)).innerSupportFun u = Ω.innerSupportFun v := by
      rw [innerSupportFun_def, innerSupportFun_def, coe_map]
      congr 1; ext r; simp only [Set.mem_image]
      exact ⟨fun ⟨_, ⟨q, hq, rfl⟩, hr⟩ ↦ ⟨q, hq, by rwa [← hinner_π q]⟩,
        fun ⟨q, hq, hr⟩ ↦ ⟨π t q, ⟨q, hq, rfl⟩, by rwa [hinner_π q]⟩⟩
    rw [heq_supp, show Ω.innerSupportFun v = hΩ v from
      congrFun (innerSupportFun_ofInnerSupportFun hΩ hhΩ_hom hhΩ_sub) v]
    dsimp [hΩ, v]; congr 1
    exact setIntegral_congr_fun S.isClosed.measurableSet fun z _ ↦ by
      rw [inner_add_left, real_inner_smul_left]; ring_nf
  have hπ0 : Ω.map (π 0) = S.centroidBody := eq_iff_innerSupportFun_eq.mpr (funext fun u ↦ by
    rw [hsupp_π 0 u, innerSupportFun_centroidBody, centroidSupportFun_def, hvol_S]; simp)
  have hπ1 : Ω.map (π 1) = L.centroidBody := by
    refine eq_iff_innerSupportFun_eq.mpr (funext fun u ↦ ?_)
    rw [hsupp_π 1 u, innerSupportFun_centroidBody, centroidSupportFun_def]; congr 1
    have hS_int : IntegrableOn (fun z : E ↦ |⟪z + (1 * mExt z) • w, u⟫|) (S : Set E) volume := by
      have heq : (fun z : E ↦ |⟪z + (1 * mExt z) • w, u⟫|) =
          fun z : E ↦ |⟪z, u⟫ + (1 * ⟪w, u⟫) * mExt z| := funext fun z ↦ by
        rw [inner_add_left, real_inner_smul_left]; ring_nf
      exact heq ▸ hint_Ω (WithLp.toLp 2 (u, 1 * ⟪w, u⟫))
    rw [integral_eq_integral_orthogonalLineEquiv hw S.isClosed hS_int,
      integral_eq_integral_orthogonalLineEquiv hw L.isClosed (L.integrableOn_abs_inner u)]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.ae_lineSection_eq w hw hST] with y hy_ae
    simp only [one_mul]
    have hT_sec : {ξ : ℝ | (y : E) + ξ • w ∈ T} =
        Metric.eball (0 : ℝ) (volume (I y) / 2) :=
      TauCeti.lineSection_steinerSymmetrization w hw (L : Set E) y
    by_cases hne : (I y).Nonempty
    · have hIy := lineSection_eq_Icc_of_nonempty (L := L) hw hne
      have hI_cpt := isCompact_lineSection_aux L hw y
      have hle : sInf (I y) ≤ sSup (I y) := csInf_le hI_cpt.bddBelow (hI_cpt.sSup_mem hne)
      set r : ℝ := (sSup (I y) - sInf (I y)) / 2
      have heball : Metric.eball (0 : ℝ) (volume (I y) / 2) = Set.Ioo (-r) r := by
        rw [show I y = Set.Icc (sInf (I y)) (sSup (I y)) from hIy, Real.volume_Icc,
          show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
          ← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), Metric.eball_ofReal,
          Real.ball_eq_Ioo, zero_sub, zero_add]
      have hS_ae_Icc : ∀ᵐ ξ : ℝ ∂volume,
          (y : E) + ξ • w ∈ (S : Set E) ↔ ξ ∈ Set.Icc (-r) r := by
        have hIoo_Icc : (Set.Ioo (-r) r : Set ℝ) =ᵐ[volume] Set.Icc (-r) r := Ioo_ae_eq_Icc
        filter_upwards [hy_ae, hIoo_Icc] with ξ hξ1 hξ2
        have hmem1 : (y : E) + ξ • w ∈ (S : Set E) ↔ (y : E) + ξ • w ∈ T := hξ1
        have hmem2 : (y : E) + ξ • w ∈ T ↔ ξ ∈ Set.Ioo (-r) r := by rw [← heball, ← hT_sec]; rfl
        exact hmem1.trans (hmem2.trans hξ2)
      have hshift (ξ : ℝ) : ξ ∈ Set.Icc (-r) r ↔
          (y : E) + (ξ + m y) • w ∈ (L : Set E) := by
        have h2 : (y : E) + (ξ + m y) • w ∈ (L : Set E) ↔
            ξ + m y ∈ Set.Icc (sInf (I y)) (sSup (I y)) := hIy ▸ Iff.rfl
        rw [h2, Set.mem_Icc, Set.mem_Icc]
        dsimp [r, m]; constructor <;> rintro ⟨a, b⟩ <;> exact ⟨by linarith, by linarith⟩
      have hae_eq : (fun ξ : ℝ ↦ (S : Set E).indicator
            (fun z : E ↦ |⟪z + mExt z • w, u⟫|) ((y : E) + ξ • w)) =ᵐ[volume]
          fun ξ : ℝ ↦ (L : Set E).indicator (fun x : E ↦ |⟪x, u⟫|)
            ((y : E) + (ξ + m y) • w) := by
        filter_upwards [hS_ae_Icc] with ξ hξ
        by_cases hmem : (y : E) + ξ • w ∈ (S : Set E)
        · rw [Set.indicator_of_mem hmem,
            Set.indicator_of_mem ((hshift ξ).mp (hξ.mp hmem)), hmExt_orth, add_smul, add_assoc]
        · rw [Set.indicator_of_notMem hmem,
            Set.indicator_of_notMem (fun h ↦ hmem (hξ.mpr ((hshift ξ).mpr h)))]
      rw [integral_congr_ae hae_eq]
      exact integral_add_right_eq_self
        (fun s : ℝ ↦ (L : Set E).indicator (fun x : E ↦ |⟪x, u⟫|) ((y : E) + s • w)) (m y)
    · have hIempty : I y = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      have hTempty : {ξ : ℝ | (y : E) + ξ • w ∈ T} = ∅ := by
        rw [hT_sec, hIempty, measure_empty, ENNReal.zero_div, Metric.eball_zero]
      have hae_S : ∀ᵐ ξ : ℝ ∂volume, (y : E) + ξ • w ∉ (S : Set E) := by
        filter_upwards [hy_ae] with ξ hξ hmem
        have hmemT : ξ ∈ {ξ : ℝ | (y : E) + ξ • w ∈ T} := hξ.mp hmem
        rw [hTempty] at hmemT; exact hmemT
      have hzL (ξ : ℝ) : (y : E) + ξ • w ∉ (L : Set E) := fun h ↦ by
        have : ξ ∈ (∅ : Set ℝ) := hIempty ▸ h; exact this
      have h0S : (fun ξ : ℝ ↦ (S : Set E).indicator
          (fun z : E ↦ |⟪z + mExt z • w, u⟫|) ((y : E) + ξ • w)) =ᵐ[volume]
          fun _ ↦ (0 : ℝ) := by
        filter_upwards [hae_S] with ξ hξ; simp [Set.indicator_of_notMem hξ]
      rw [integral_congr_ae h0S, integral_zero]; simp [Set.indicator_of_notMem (hzL _)]
  let ρ : E ≃ₗᵢ[ℝ] E := (ℝ ∙ w)ᗮ.reflection
  have hπneg1 : Ω.map (π (-1)) =
      L.centroidBody.map ρ.toLinearIsometry.toContinuousLinearMap := by
    refine eq_iff_innerSupportFun_eq.mpr (funext fun u ↦ ?_)
    rw [hsupp_π (-1) u]
    have hmap_supp :
        (L.centroidBody.map ρ.toLinearIsometry.toContinuousLinearMap).innerSupportFun u =
        (Ω.map (π 1)).innerSupportFun (ρ u) := by
      rw [hπ1, innerSupportFun_map_linearIsometryEquiv ρ L.centroidBody u,
        Submodule.reflection_symm]
    rw [hmap_supp, hsupp_π 1]; congr 1
    have hint_neg :
        IntegrableOn (fun z : E ↦ |⟪z + (-1 * mExt z) • w, u⟫|) (S : Set E) volume := by
      have heq : (fun z : E ↦ |⟪z + (-1 * mExt z) • w, u⟫|) =
          fun z : E ↦ |⟪z, u⟫ + (-1 * ⟪w, u⟫) * mExt z| := funext fun z ↦ by
        rw [inner_add_left, real_inner_smul_left]; ring_nf
      exact heq ▸ hint_Ω (WithLp.toLp 2 (u, -1 * ⟪w, u⟫))
    have hint_pos :
        IntegrableOn (fun z : E ↦ |⟪z + (1 * mExt z) • w, ρ u⟫|) (S : Set E) volume := by
      have heq : (fun z : E ↦ |⟪z + (1 * mExt z) • w, ρ u⟫|) =
          fun z : E ↦ |⟪z, ρ u⟫ + (1 * ⟪w, ρ u⟫) * mExt z| := funext fun z ↦ by
        rw [inner_add_left, real_inner_smul_left]; ring_nf
      exact heq ▸ hint_Ω (WithLp.toLp 2 (ρ u, 1 * ⟪w, ρ u⟫))
    rw [integral_eq_integral_orthogonalLineEquiv hw S.isClosed hint_neg,
      integral_eq_integral_orthogonalLineEquiv hw S.isClosed hint_pos]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.ae_lineSection_eq w hw hST] with y hy_ae
    have hrefl_y : ρ (y : E) = (y : E) := Submodule.reflection_mem_subspace_eq_self y.2
    have hrefl_w : ρ w = -w := Submodule.reflection_orthogonalComplement_singleton_eq_neg w
    have hneg_ae : {ξ : ℝ | (y : E) + (-ξ) • w ∈ (S : Set E)} =ᵐ[volume]
        {ξ : ℝ | (y : E) + (-ξ) • w ∈ T} :=
      (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.preimage_ae_eq
        hy_ae
    have hsym_ae : ∀ᵐ ξ : ℝ ∂volume,
        (y : E) + (-ξ) • w ∈ (S : Set E) ↔ (y : E) + ξ • w ∈ (S : Set E) := by
      filter_upwards [hy_ae, hneg_ae] with ξ hξ hξ_neg
      have h1 : (y : E) + (-ξ) • w ∈ (S : Set E) ↔ (y : E) + (-ξ) • w ∈ T := hξ_neg
      have h2 : (y : E) + (-ξ) • w ∈ T ↔ (y : E) + ξ • w ∈ T := by
        have heq : (y : E) + (-ξ) • w = ρ ((y : E) + ξ • w) := by
          rw [map_add, hrefl_y, map_smul, hrefl_w, smul_neg, neg_smul]
        rw [heq]
        exact eq_iff_iff.mp <| congrFun (congrArg Membership.mem
          (TauCeti.preimage_reflection_steinerSymmetrization w hw (L : Set E))) ((y : E) + ξ • w)
      exact h1.trans (h2.trans hξ.symm)
    rw [← integral_neg_eq_self (fun ξ : ℝ ↦ (S : Set E).indicator
      (fun z : E ↦ |⟪z + (1 * mExt z) • w, ρ u⟫|) ((y : E) + ξ • w))]
    refine integral_congr_ae ?_
    filter_upwards [hsym_ae] with ξ hξ_sym
    by_cases hmem : (y : E) + ξ • w ∈ (S : Set E)
    · have hinner_adj (x : E) : ⟪x, ρ u⟫ = ⟪ρ x, u⟫ := by
        have h := ρ.inner_map_eq_flip x u
        rw [Submodule.reflection_symm] at h; exact h.symm
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (hξ_sym.mpr hmem),
        hmExt_orth, hmExt_orth, hinner_adj, map_add, map_add,
        hrefl_y, map_smul, map_smul, hrefl_w, smul_neg, smul_neg,
        neg_smul, neg_neg, one_mul, neg_one_mul, neg_smul]
    · rw [Set.indicator_of_notMem hmem,
        Set.indicator_of_notMem (fun h ↦ hmem (hξ_sym.mp h))]
  have hvol_π_convex :
      volume.real ((Ω.map (π 0) : ConvexBody E) : Set E) ≤
        (1 / 2 : ℝ) * volume.real ((Ω.map (π (-1)) : ConvexBody E) : Set E) +
          (1 / 2 : ℝ) * volume.real ((Ω.map (π 1) : ConvexBody E) : Set E) := by
    have hs0 := integrable_and_volume_real_eq_integral_lineSection (Ω.map (π 0)) hw
    have hsm := integrable_and_volume_real_eq_integral_lineSection (Ω.map (π (-1))) hw
    have hs1 := integrable_and_volume_real_eq_integral_lineSection (Ω.map (π 1)) hw
    rw [hs0.2, hsm.2, hs1.2, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hsm.1.const_mul _) (hs1.1.const_mul _)]
    refine integral_mono hs0.1 ((hsm.1.const_mul _).add (hs1.1.const_mul _)) fun y ↦ ?_
    dsimp only
    let sec (t : ℝ) : Set ℝ := {s : ℝ | (y : E) + s • w ∈ ((Ω.map (π t) : ConvexBody E) : Set E)}
    have hsec_char (t s : ℝ) : s ∈ sec t ↔
        ∃ q ∈ (Ω : Set (WithLp 2 (E × ℝ))),
          (ℝ ∙ w)ᗮ.starProjection (WithLp.ofLp q).1 = (y : E) ∧
          ⟪w, (WithLp.ofLp q).1⟫ + t * (WithLp.ofLp q).2 = s := by
      simp only [sec, Set.mem_ofPred_eq, coe_map, Set.mem_image]
      constructor
      · rintro ⟨q, hq, hqe⟩
        refine ⟨q, hq, ?_, ?_⟩
        · have h := congrArg (ℝ ∙ w)ᗮ.starProjection hqe
          simp only [π, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, map_add,
            map_smul, Submodule.starProjection_eq_self_iff.mpr y.2,
            Submodule.starProjection_orthogonalComplement_singleton_eq_zero, smul_zero,
            add_zero] at h
          exact h
        · have h := congrArg (inner ℝ w) hqe
          simp only [π, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
            inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hw, one_pow,
            mul_one, Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.2, zero_add] at h
          exact h
      · rintro ⟨q, hq, hproj, hlin⟩
        refine ⟨q, hq, ?_⟩
        change (WithLp.ofLp q).1 + (t * (WithLp.ofLp q).2) • w = (y : E) + s • w
        rw [← starProjection_orth_add_inner_smul hw (WithLp.ofLp q).1, hproj, add_assoc,
          ← add_smul, hlin]
    by_cases hne0 : (sec 0).Nonempty
    · obtain ⟨s₀, hs₀⟩ := hne0
      obtain ⟨q₀, hq₀, hproj₀, _⟩ := (hsec_char 0 s₀).mp hs₀
      have hne (t : ℝ) : (sec t).Nonempty :=
        ⟨⟪w, (WithLp.ofLp q₀).1⟫ + t * (WithLp.ofLp q₀).2,
          (hsec_char t _).mpr ⟨q₀, hq₀, hproj₀, rfl⟩⟩
      have hlen (t : ℝ) : (volume : Measure ℝ).real (sec t) = sSup (sec t) - sInf (sec t) := by
        have hIcc := lineSection_eq_Icc_of_nonempty (L := Ω.map (π t)) hw (hne t)
        have hle : sInf (sec t) ≤ sSup (sec t) := by
          obtain ⟨s, hs⟩ := hne t
          have hmem : s ∈ Set.Icc (sInf (sec t)) (sSup (sec t)) := by
            change s ∈ {s : ℝ | (y : E) + s • w ∈ ((Ω.map (π t) : ConvexBody E) : Set E)} at hs
            rwa [hIcc] at hs
          exact hmem.1.trans hmem.2
        change (volume : Measure ℝ).real (sec t) = _
        conv_lhs => rw [show sec t = Set.Icc (sInf (sec t)) (sSup (sec t)) from hIcc]
        exact Real.volume_real_Icc_of_le hle
      have hcpt0 : IsCompact (sec 0) := isCompact_lineSection_aux (Ω.map (π 0)) hw y
      obtain ⟨q₁, hq₁, hp₁, hl₁⟩ := (hsec_char 0 (sSup (sec 0))).mp (hcpt0.sSup_mem (hne 0))
      obtain ⟨q₂, hq₂, hp₂, hl₂⟩ := (hsec_char 0 (sInf (sec 0))).mp (hcpt0.sInf_mem (hne 0))
      have hbdd (t : ℝ) : BddAbove (sec t) ∧ BddBelow (sec t) :=
        ⟨(isCompact_lineSection_aux (Ω.map (π t)) hw y).bddAbove,
          (isCompact_lineSection_aux (Ω.map (π t)) hw y).bddBelow⟩
      have hq₁_neg := le_csSup (hbdd (-1)).1 ((hsec_char (-1) _).mpr ⟨q₁, hq₁, hp₁, rfl⟩)
      have hq₁_pos := le_csSup (hbdd 1).1 ((hsec_char 1 _).mpr ⟨q₁, hq₁, hp₁, rfl⟩)
      have hq₂_neg := csInf_le (hbdd (-1)).2 ((hsec_char (-1) _).mpr ⟨q₂, hq₂, hp₂, rfl⟩)
      have hq₂_pos := csInf_le (hbdd 1).2 ((hsec_char 1 _).mpr ⟨q₂, hq₂, hp₂, rfl⟩)
      rw [zero_mul, add_zero] at hl₁ hl₂; rw [hlen 0, hlen (-1), hlen 1]; linarith
    · change (volume : Measure ℝ).real (sec 0) ≤ _
      rw [Set.not_nonempty_iff_eq_empty.mp hne0, measureReal_empty]
      exact add_nonneg (mul_nonneg (by norm_num) measureReal_nonneg)
        (mul_nonneg (by norm_num) measureReal_nonneg)
  have hvol_refl : volume.real ((Ω.map (π (-1)) : ConvexBody E) : Set E) =
      volume.real (L.centroidBody : Set E) := by
    rw [hπneg1, coe_map]; exact volume_real_map_linearIsometryEquiv ρ (L.centroidBody : Set E)
  rw [hπ0, hπ1, hvol_refl] at hvol_π_convex; linarith

private lemma centroidBody_congr_ae {S T : ConvexBody E}
    (h : (S : Set E) =ᵐ[volume] (T : Set E)) : S.centroidBody = T.centroidBody := by
  refine eq_iff_innerSupportFun_eq.mpr (funext fun u ↦ ?_)
  rw [innerSupportFun_centroidBody, innerSupportFun_centroidBody,
    centroidSupportFun_def, centroidSupportFun_def, measureReal_def, measureReal_def,
    measure_congr h, setIntegral_congr_set h]

/-- **Steiner Contraction of Centroid-Body Volume** (`\label{lem:cai-centroid-steiner}`):
for any convex bodies `L, S : ConvexBody E` where `L` has nonempty interior, `w : E` is a unit
vector (`‖w‖ = 1`), and
`(S : Set E) =ᵐ[volume] TauCeti.steinerSymmetrization w hw (L : Set E)`,
`volume.real (S.centroidBody : Set E) ≤ volume.real (L.centroidBody : Set E)`. -/
theorem volume_real_centroidBody_steinerSymmetrization_le
    {L S : ConvexBody E} (hL : (interior (L : Set E)).Nonempty) {w : E} (hw : ‖w‖ = 1)
    (hS : (S : Set E) =ᵐ[volume] TauCeti.steinerSymmetrization w hw (L : Set E)) :
    volume.real (S.centroidBody : Set E) ≤ volume.real (L.centroidBody : Set E) := by
  rw [centroidBody_congr_ae (hS.trans (coe_closedSteinerBody_ae_eq L hL hw).symm)]
  exact volume_real_centroidBody_closedSteinerBody_le hL hw

end SteinerContraction

/-! ### Section 3: The Busemann–Petty Centroid Inequality -/

section BusemannPettyCentroid

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Busemann–Petty Centroid Inequality** (`\label{thm:cai-petty-projection}` (i)):
for any convex body `K : ConvexBody E` with nonempty interior in a real inner product space `E`
of dimension `n = finrank ℝ E ≥ 1`,
`(2 * ω_{n-1} / ((n + 1) * ω_n)) ^ n * volume.real K ≤ volume.real (K.centroidBody)`. -/
theorem busemann_petty_centroid_inequality [Nontrivial E]
    {K : ConvexBody E} (hK : (interior (K : Set E)).Nonempty) :
    (2 * unitBallVol (finrank ℝ E - 1) /
        (((finrank ℝ E : ℝ) + 1) * unitBallVol (finrank ℝ E))) ^ finrank ℝ E *
      volume.real (K : Set E) ≤ volume.real (K.centroidBody : Set E) := by
  set n : ℕ := finrank ℝ E
  set c : ℝ := 2 * unitBallVol (n - 1) / (((n : ℝ) + 1) * unitBallVol n)
  have hc_pos : 0 < c := by
    have := unitBallVol_pos (n - 1); have := unitBallVol_pos n; positivity
  obtain ⟨r, hr_vol, e, he, hlim⟩ :=
    K.convex.exists_tendsto_volume_iterateSteinerSymmetrization_symmDiff_ball K.isCompact.isBounded
  have hK_pos : 0 < volume.real (K : Set E) := volume_real_pos_of_interior_nonempty hK
  have hr_pos : 0 < r := by
    by_contra hr_le; push Not at hr_le
    have h0 : volume (Metric.ball (0 : E) r) = 0 := by
      rw [Metric.ball_eq_empty.mpr hr_le, measure_empty]
    rw [hr_vol] at h0
    have : volume.real (K : Set E) = 0 := by rw [measureReal_def, h0, ENNReal.toReal_zero]
    linarith
  let B : ConvexBody E := closedBall (0 : E) _ hr_pos.le
  have hB_ae_ball : (Metric.ball (0 : E) r : Set E) =ᵐ[volume] (B : Set E) := by
    rw [coe_closedBall]
    exact ae_eq_of_subset_of_measure_ge Metric.ball_subset_closedBall
      (Measure.addHaar_closedBall_eq_addHaar_ball volume (0 : E) r).le
      measurableSet_ball.nullMeasurableSet
      (Measure.addHaar_closedBall_eq_addHaar_ball volume (0 : E) r ▸ measure_ball_lt_top.ne)
  have hB_vol : volume.real (B : Set E) = volume.real (K : Set E) := by
    rw [measureReal_def, measureReal_def, ← measure_congr hB_ae_ball, hr_vol]
  have hB_cent_vol : volume.real (B.centroidBody : Set E) = c ^ n * volume.real (K : Set E) := by
    have hBeq : B = closedBall (0 : E) _ hr_pos.le := rfl
    rw [hBeq, centroidBody_closedBall hr_pos, coe_closedBall,
      Measure.addHaar_real_closedBall' volume (0 : E) (mul_nonneg hc_pos.le hr_pos.le),
      mul_pow, mul_assoc, ← Measure.addHaar_real_closedBall' volume (0 : E) hr_pos.le,
      ← coe_closedBall (0 : E) _ hr_pos.le, ← hBeq, hB_vol]
  have hB_int : (interior (B : Set E)).Nonempty := ⟨0, by
    rw [coe_closedBall]; exact mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds 0 hr_pos)⟩
  let seq : ℕ → Σ' M : ConvexBody E, (interior (M : Set E)).Nonempty := fun m ↦
    Nat.rec ⟨K, hK⟩ (fun k p ↦
      ⟨closedSteinerBody p.1 p.2 (he k), interior_nonempty_closedSteinerBody p.1 p.2 (he k)⟩) m
  let L : ℕ → ConvexBody E := fun m ↦ (seq m).1
  have hL_ae (m : ℕ) :
      (L m : Set E) =ᵐ[volume] TauCeti.iterateSteinerSymmetrization e he (K : Set E) m := by
    induction m with
    | zero => simp only [L, seq, TauCeti.iterateSteinerSymmetrization_zero]; exact .rfl
    | succ m ih =>
      simpa only [L, seq, TauCeti.iterateSteinerSymmetrization_succ] using
        (coe_closedSteinerBody_ae_eq (seq m).1 (seq m).2 (he m)).trans
          (TauCeti.steinerSymmetrization_ae_eq (e m) (he m) ih)
  have hL_le (m : ℕ) : volume.real ((L m).centroidBody : Set E) ≤
      volume.real (K.centroidBody : Set E) := by
    induction m with
    | zero => exact le_rfl
    | succ m ih => exact (volume_real_centroidBody_closedSteinerBody_le (seq m).2 (he m)).trans ih
  let R : ℝ := max (K.maxNorm + 1) (max r 1)
  have hR_pos : 0 < R := lt_of_lt_of_le one_pos ((le_max_right r 1).trans (le_max_right _ _))
  have hs_sub (m : ℕ) :
      TauCeti.iterateSteinerSymmetrization e he (K : Set E) m ⊆ Metric.ball (0 : E) R := by
    have hKR : (K : Set E) ⊆ Metric.ball (0 : E) R := fun x hx ↦ by
      rw [Metric.mem_ball, dist_zero_right]
      exact lt_of_le_of_lt (K.norm_le_maxNorm hx) (lt_of_lt_of_le (lt_add_one _) (le_max_left _ _))
    simpa [TauCeti.iterateSteinerSymmetrization_ball_zero] using
      TauCeti.iterateSteinerSymmetrization_mono e he m hKR
  have hL_sub (m : ℕ) : (L m : Set E) ⊆ Metric.closedBall (0 : E) R := by
    have hint_sub : interior (L m : Set E) ⊆ Metric.closedBall (0 : E) R := fun x hx ↦ by
      by_contra hxR
      have hpos : 0 < volume (interior (L m : Set E) ∩ (Metric.closedBall (0 : E) R)ᶜ) :=
        (isOpen_interior.inter isClosed_closedBall.isOpen_compl).measure_pos volume ⟨x, hx, hxR⟩
      have hsub_null : interior (L m : Set E) ∩ (Metric.closedBall (0 : E) R)ᶜ ⊆
          (L m : Set E) \ TauCeti.iterateSteinerSymmetrization e he (K : Set E) m :=
        fun y hy ↦ ⟨interior_subset hy.1, fun hyS ↦
          hy.2 (Metric.ball_subset_closedBall (hs_sub m hyS))⟩
      have hnull : volume ((L m : Set E) \
          TauCeti.iterateSteinerSymmetrization e he (K : Set E) m) = 0 :=
        measure_mono_null (fun _ hy ↦ Or.inl hy) (measure_symmDiff_eq_zero_iff.mpr (hL_ae m))
      exact hpos.ne' (measure_mono_null hsub_null hnull)
    rw [← (L m).isClosed.closure_eq,
      ← (L m).convex.closure_interior_eq_closure_of_nonempty_interior (seq m).2]
    exact closure_minimal hint_sub isClosed_closedBall
  have hsymm_real : Tendsto (fun m ↦ volume.real ((L m : Set E) ∆ (B : Set E))) atTop (𝓝 0) := by
    have heq : (fun m ↦ volume.real ((L m : Set E) ∆ (B : Set E))) =
        fun m ↦ volume.real (TauCeti.iterateSteinerSymmetrization e he (K : Set E) m ∆
          Metric.ball (0 : E) r) := funext fun m ↦ by
      rw [measureReal_def, measureReal_def, measure_congr ((hL_ae m).symmDiff hB_ae_ball.symm)]
    rw [heq]; exact (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hlim
  have hcent_lim := tendsto_centroidBody_of_symmDiff_tendsto hR_pos
    (fun x hx ↦ mem_closedBall_zero_iff.mpr
      ((mem_closedBall_zero_iff.mp (by simpa [B] using hx)).trans
        ((le_max_left r 1).trans (le_max_right _ _))))
    (Eventually.of_forall hL_sub) hB_int hsymm_real
  rw [← hB_cent_vol]
  exact le_of_tendsto (continuous_volumeReal.continuousAt.tendsto.comp hcent_lim)
    (Eventually.of_forall hL_le)

/-- **Equality for closed Euclidean balls in the Busemann–Petty centroid inequality**:
in positive dimension (`[Nontrivial E]`), for every `r > 0`, `closedBall 0 r` attains exact
equality in `busemann_petty_centroid_inequality`. -/
theorem busemann_petty_centroid_eq_closedBall [Nontrivial E] {r : ℝ} (hr : 0 < r) :
    volume.real ((closedBall (0 : E) _ hr.le).centroidBody : Set E) =
      (2 * unitBallVol (finrank ℝ E - 1) /
          (((finrank ℝ E : ℝ) + 1) * unitBallVol (finrank ℝ E))) ^ finrank ℝ E *
        volume.real ((closedBall (0 : E) _ hr.le : ConvexBody E) : Set E) := by
  set c : ℝ := 2 * unitBallVol (finrank ℝ E - 1) /
    (((finrank ℝ E : ℝ) + 1) * unitBallVol (finrank ℝ E))
  have hc : 0 ≤ c := by
    have := unitBallVol_pos (finrank ℝ E - 1); have := unitBallVol_pos (finrank ℝ E); positivity
  rw [centroidBody_closedBall hr, coe_closedBall, coe_closedBall,
    Measure.addHaar_real_closedBall' volume (0 : E) (mul_nonneg hc hr.le),
    Measure.addHaar_real_closedBall' volume (0 : E) hr.le, mul_pow, mul_assoc]

end BusemannPettyCentroid

end ConvexBody

end
