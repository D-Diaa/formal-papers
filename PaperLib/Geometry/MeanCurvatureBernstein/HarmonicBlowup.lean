module

public import PaperLib.Geometry.MeanCurvatureBernstein.LipschitzGraphApprox
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Weyl
public import TauCeti.Analysis.Sobolev.W1p.Restriction
import PaperLib.Geometry.MeanCurvatureBernstein.TiltCaccioppoli
import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Equivariance
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import TauCeti.Analysis.BoundedVariation.Ball
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.InnerProductSpace.Harmonic.Decay
import TauCeti.Analysis.InnerProductSpace.Harmonic.Deriv
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Harmonic Blow-Up Primitives for De Giorgi Excess Decay

This module collects the geometric, harmonic, and Sobolev building blocks used in
`ExcessDecay.lean` and `DeGiorgiRegularity.lean`:

1. **Householder reflection & tilt-excess monotonicity**
   (`exists_linearIsometryEquiv_map_unit`, `mem_perimeterSupport_preimage_lie`,
   `reducedBoundary_inter_ball_le_mul_pow`, `tiltExcess_mono_radius`,
   `tiltExcess_mono_direction_ball`).
2. **Harmonic `C²` Taylor estimate** (`exists_harmonic_taylor_bound`) on `ball 0 (3/8)`.
3. **Normalized `W^{1,2}` blow-up & weak harmonicity limit**
   (`exists_w1p_of_lipschitz_normalized`, `weaklyHarmonicOn_of_tendsto_harmonic_err`).
4. **Tilted Caccioppoli estimate** (`caccioppoli_tilted_step`) splitting `∂*s ∩ ball 0 r` into
   the Lipschitz graph over `A` and the bad boundary set.
-/

public section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Module Set Topology TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient NNReal RealInnerProductSpace

namespace TauCeti

open PaperLib.Geometry.MeanCurvatureBernstein

section HouseholderAndInvariance

private lemma volume_real_ball_pos {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    0 < volume.real (ball x r) := by
  rw [measureReal_def]
  exact ENNReal.toReal_pos (measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne

private lemma measurePreserving_hausdorff_lie {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (k : ℕ) (Q : E ≃ₗᵢ[ℝ] E) : MeasurePreserving Q μHE[k] μHE[k] := by
  refine ⟨Q.continuous.measurable, ?_⟩
  ext A hA
  rw [Measure.map_apply Q.continuous.measurable hA]
  have himg : Q '' (Q ⁻¹' A) = A := image_preimage_eq A Q.surjective
  rw [← himg, Q.isometry.euclideanHausdorffMeasure_image, himg]

/-- **Householder reflection on the unit sphere**: given any two unit vectors `x₀, x` in a real
inner product space `E`, there exists a linear isometry equivalence `Q : E ≃ₗᵢ[ℝ] E` mapping
`x₀` to `x`. -/
theorem exists_linearIsometryEquiv_map_unit {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x₀ x : E}
    (hx₀ : ‖x₀‖ = 1) (hx : ‖x‖ = 1) :
    ∃ Q : E ≃ₗᵢ[ℝ] E, Q x₀ = x := by
  by_cases hxx : x = x₀
  · exact ⟨LinearIsometryEquiv.refl ℝ E, hxx.symm⟩
  let v : E := x - x₀
  let K : Submodule ℝ E := (ℝ ∙ v)ᗮ
  refine ⟨K.reflection, ?_⟩
  have hsum_mem : x + x₀ ∈ K := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    calc ⟪x + x₀, x - x₀⟫
        = ⟪x, x⟫ - ⟪x, x₀⟫ + ⟪x₀, x⟫ - ⟪x₀, x₀⟫ := by
          rw [inner_add_left, inner_sub_right, inner_sub_right]; ring
      _ = ‖x‖ ^ 2 - ‖x₀‖ ^ 2 := by
          rw [real_inner_comm x₀ x, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]; ring
      _ = 0 := by rw [hx, hx₀, sub_self]
  have hv_mem : v ∈ Kᗮ :=
    Submodule.orthogonal_orthogonal (ℝ ∙ v) ▸ Submodule.mem_span_singleton_self v
  have hdecomp : x₀ = (2⁻¹ : ℝ) • (x + x₀) - (2⁻¹ : ℝ) • v := by dsimp [v]; module
  rw [hdecomp, map_sub, map_smul, map_smul,
    Submodule.reflection_mem_subspace_eq_self hsum_mem,
    Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg hv_mem,
    smul_neg, sub_neg_eq_add]
  dsimp [v]; module

/-- Linear isometries preserve `perimeterSupport ⊤`. -/
theorem mem_perimeterSupport_preimage_lie {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasureSpace E] [BorelSpace E] (Q : E ≃ₗᵢ[ℝ] E)
    (hmp : MeasurePreserving Q volume volume) {s : Set E} {x : E} :
    x ∈ perimeterSupport (⊤ : Opens E) (Q ⁻¹' s) ↔
      Q x ∈ perimeterSupport (⊤ : Opens E) s := by
  simp only [mem_perimeterSupport_iff]
  refine and_congr (by simp) (forall₂_congr fun r hr ↦ ?_)
  have hpre1 : Q ⁻¹' (s ∩ ball (Q x) r) = (Q ⁻¹' s) ∩ ball x r := by
    ext z
    simp only [mem_preimage, mem_inter_iff, mem_ball, dist_eq_norm, ← map_sub, Q.norm_map]
  have hpre2 : Q ⁻¹' (ball (Q x) r \ s) = ball x r \ (Q ⁻¹' s) := by
    ext z
    simp only [mem_preimage, Set.mem_sdiff, mem_ball, dist_eq_norm, ← map_sub, Q.norm_map]
  have h1 : volume ((Q ⁻¹' s) ∩ ball x r) = volume (s ∩ ball (Q x) r) := by
    rw [← hpre1, hmp.measure_preimage_emb Q.toHomeomorph.measurableEmbedding]
  have h2 : volume (ball x r \ (Q ⁻¹' s)) = volume (ball (Q x) r \ s) := by
    rw [← hpre2, hmp.measure_preimage_emb Q.toHomeomorph.measurableEmbedding]
  rw [h1, h2]

/-- Upper perimeter density bound for a global perimeter minimizer in `ℝ^{n+1}`:
`μHE[n](∂*s ∩ ball x₀ r) ≤ (n + 1) * ω_{n+1} * r^n`. -/
theorem reducedBoundary_inter_ball_le_mul_pow {n : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hs : IsPerimeterMinimizerOn (⊤ : Opens _) s)
    (x₀ : EuclideanSpace ℝ (Fin (n + 1))) {r : ℝ} (hr : 0 < r) :
    μHE[n] (reducedBoundary volume (⊤ : Opens _) s ∩ ball x₀ r) ≤
      ENNReal.ofReal ((n + 1 : ℝ) *
        volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) * r ^ n) := by
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1 := finrank_euclideanSpace_fin
  have h1 := hs.two_mul_perimeter_ball_le (x₀ := x₀) hr (subset_univ _)
  have h2 : perimeter volume ⟨ball x₀ r, isOpen_ball⟩ s =
      μHE[n] (reducedBoundary volume (⊤ : Opens _) s ∩ ball x₀ r) := by
    have hmap := congrArg (fun μ' : Measure _ ↦ μ' (ball x₀ r))
      (map_variationMeasure_eq_restrict_reducedBoundary (⊤ : Opens _) s)
    rw [Measure.map_apply measurable_subtype_coe measurableSet_ball,
      Measure.restrict_apply measurableSet_ball, inter_comm] at hmap
    rw [perimeter_def,
      ← variationMeasure_preimage_coe hs.1.locallyIntegrableOn
        (fun _ hL hLΩ ↦ hs.1.exists_opens_totalVariationOn_ne_top hL hLΩ)
        (show ⟨ball x₀ r, isOpen_ball⟩ ≤ (⊤ : Opens _) from le_top)]
    simpa only [hfin, add_tsub_cancel_right, Opens.coe_mk] using hmap
  have h3 : perimeter volume (⊤ : Opens _) (ball x₀ r) =
      ((n + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (r ^ n) *
        volume (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
    have h := perimeter_ball (μ := (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))))
      (c := x₀) hr
    simpa only [hfin, add_tsub_cancel_right] using h
  have hle : perimeter volume ⟨ball x₀ r, isOpen_ball⟩ s ≤
      perimeter volume (⊤ : Opens _) (ball x₀ r) :=
    calc perimeter volume ⟨ball x₀ r, isOpen_ball⟩ s
        = 1 * perimeter volume ⟨ball x₀ r, isOpen_ball⟩ s := (one_mul _).symm
      _ ≤ 2 * perimeter volume ⟨ball x₀ r, isOpen_ball⟩ s :=
          mul_le_mul_of_nonneg_right (by norm_num) bot_le
      _ ≤ perimeter volume (⊤ : Opens _) (ball x₀ r) := h1
  rw [h2, h3] at hle
  refine hle.trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    show ((n + 1 : ℝ)) = ((n + 1 : ℕ) : ℝ) by push_cast; ring, ENNReal.ofReal_natCast,
    ofReal_measureReal measure_ball_lt_top.ne]
  ring

/-- Monotonicity of `tiltExcess` under shrinking the ball radius. -/
theorem tiltExcess_mono_radius {n : ℕ} {s : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hs : IsPerimeterMinimizerOn (⊤ : Opens _) s)
    {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (h12 : r₁ ≤ r₂)
    {ν : EuclideanSpace ℝ (Fin (n + 1))} (hν : ‖ν‖ = 1) :
    tiltExcess s x₀ r₁ ν ≤ (r₂ / r₁) ^ n * tiltExcess s x₀ r₂ ν := by
  have hr₂ : 0 < r₂ := hr₁.trans_le h12
  have hfin2 : μHE[n] (reducedBoundary volume (⊤ : Opens _) s ∩ ball x₀ r₂) < (∞ : ℝ≥0∞) :=
    lt_of_le_of_lt (reducedBoundary_inter_ball_le_mul_pow hs x₀ hr₂) ENNReal.ofReal_lt_top
  have hint2 : IntegrableOn (fun z ↦ 1 - ⟪outerNormal volume (⊤ : Opens _) s z, ν⟫)
      (reducedBoundary volume (⊤ : Opens _) s ∩ ball x₀ r₂) μHE[n] := by
    have hm : Measurable (fun z ↦ 1 - ⟪outerNormalBorel volume (⊤ : Opens _) s z, ν⟫) :=
      measurable_const.sub (continuous_inner.measurable.comp
        (measurable_outerNormalBorel.prodMk measurable_const))
    have haesm : AEStronglyMeasurable
        (fun z ↦ 1 - ⟪outerNormal volume (⊤ : Opens _) s z, ν⟫)
        (μHE[n].restrict (reducedBoundary volume (⊤ : Opens _) s ∩ ball x₀ r₂)) := by
      refine hm.aestronglyMeasurable.congr ?_
      filter_upwards [ae_restrict_mem
          (measurableSet_reducedBoundary_measurability.inter measurableSet_ball)] with z hz
      simp only [outerNormalBorel_of_mem hz.1]
    refine Integrable.mono' (integrableOn_const (C := 2) hfin2.ne) haesm ?_
    filter_upwards [ae_restrict_mem
        (measurableSet_reducedBoundary_measurability.inter measurableSet_ball)] with z hz
    rw [Real.norm_eq_abs]
    have hc : |⟪outerNormal volume (⊤ : Opens _) s z, ν⟫| ≤ 1 := by
      simpa [norm_outerNormal hz.1, hν] using
        abs_real_inner_le_norm (outerNormal volume (⊤ : Opens _) s z) ν
    rw [abs_le]; constructor <;> linarith [(abs_le.mp hc).1, (abs_le.mp hc).2]
  have hnonneg : ∀ᵐ z ∂(μHE[n].restrict (reducedBoundary volume (⊤ : Opens _) s ∩ ball x₀ r₂)),
      0 ≤ 1 - ⟪outerNormal volume (⊤ : Opens _) s z, ν⟫ := by
    filter_upwards [ae_restrict_mem
        (measurableSet_reducedBoundary_measurability.inter measurableSet_ball)] with z hz
    have hc : ⟪outerNormal volume (⊤ : Opens _) s z, ν⟫ ≤ 1 := by
      simpa [norm_outerNormal hz.1, hν] using
        real_inner_le_norm (outerNormal volume (⊤ : Opens _) s z) ν
    linarith
  have hsub : reducedBoundary volume (⊤ : Opens _) s ∩ ball x₀ r₁ ⊆
      reducedBoundary volume (⊤ : Opens _) s ∩ ball x₀ r₂ :=
    inter_subset_inter_right _ (ball_subset_ball h12)
  have hmono := setIntegral_mono_set hint2 hnonneg (Eventually.of_forall hsub)
  rw [tiltExcess_eq, tiltExcess_eq]
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - 1 = n := by
    rw [finrank_euclideanSpace_fin]; omega
  rw [hdim]
  calc (r₁ ^ n)⁻¹ * ∫ z in reducedBoundary volume (⊤ : Opens _) s ∩ ball x₀ r₁,
          (1 - ⟪outerNormal volume (⊤ : Opens _) s z, ν⟫) ∂μHE[n]
      ≤ (r₁ ^ n)⁻¹ * ∫ z in reducedBoundary volume (⊤ : Opens _) s ∩ ball x₀ r₂,
          (1 - ⟪outerNormal volume (⊤ : Opens _) s z, ν⟫) ∂μHE[n] :=
        mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = (r₂ / r₁) ^ n * ((r₂ ^ n)⁻¹ *
          ∫ z in reducedBoundary volume (⊤ : Opens _) s ∩ ball x₀ r₂,
            (1 - ⟪outerNormal volume (⊤ : Opens _) s z, ν⟫) ∂μHE[n]) := by
        rw [div_pow]; field_simp [hr₁.ne', hr₂.ne']

/-- Change of normal direction + radius shrinking bound for `tiltExcess`:
`tiltExcess s x₀ r' ν' ≤ 2 * (r / r')^n * tiltExcess s x₀ r ν + C_per * ‖ν' - ν‖^2`. -/
theorem tiltExcess_mono_direction_ball {n : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hs : IsPerimeterMinimizerOn (⊤ : Opens _) s)
    {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {r' r : ℝ} (hr' : 0 < r') (hrr : r' ≤ r)
    {ν ν' : EuclideanSpace ℝ (Fin (n + 1))} (hν : ‖ν‖ = 1) (hν' : ‖ν'‖ = 1) :
    tiltExcess s x₀ r' ν' ≤
      2 * (r / r') ^ n * tiltExcess s x₀ r ν +
        ((n + 1 : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) *
          ‖ν' - ν‖ ^ 2 := by
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - 1 = n := by
    rw [finrank_euclideanSpace_fin]; omega
  set R' := reducedBoundary volume (⊤ : Opens _) s ∩ ball x₀ r'
  have hR'_meas : MeasurableSet R' :=
    measurableSet_reducedBoundary_measurability.inter measurableSet_ball
  have hR'_le := reducedBoundary_inter_ball_le_mul_pow hs x₀ hr'
  have hR'_fin : μHE[n] R' < (∞ : ℝ≥0∞) := lt_of_le_of_lt hR'_le ENNReal.ofReal_lt_top
  have hR'_toReal : (μHE[n] R').toReal ≤
      (n + 1 : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) * r' ^ n :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hR'_le).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hint (w : EuclideanSpace ℝ (Fin (n + 1))) (hw : ‖w‖ = 1) :
      IntegrableOn (fun z ↦ 1 - ⟪outerNormal volume (⊤ : Opens _) s z, w⟫) R' μHE[n] := by
    have hm : Measurable (fun z ↦ 1 - ⟪outerNormalBorel volume (⊤ : Opens _) s z, w⟫) :=
      measurable_const.sub (continuous_inner.measurable.comp
        (measurable_outerNormalBorel.prodMk measurable_const))
    have haesm : AEStronglyMeasurable
        (fun z ↦ 1 - ⟪outerNormal volume (⊤ : Opens _) s z, w⟫) (μHE[n].restrict R') := by
      refine hm.aestronglyMeasurable.congr ?_
      filter_upwards [ae_restrict_mem hR'_meas] with z hz
      simp only [outerNormalBorel_of_mem hz.1]
    refine Integrable.mono' (integrableOn_const (C := 2) hR'_fin.ne) haesm ?_
    filter_upwards [ae_restrict_mem hR'_meas] with z hz
    rw [Real.norm_eq_abs]
    have hc : |⟪outerNormal volume (⊤ : Opens _) s z, w⟫| ≤ 1 := by
      simpa [norm_outerNormal hz.1, hw] using
        abs_real_inner_le_norm (outerNormal volume (⊤ : Opens _) s z) w
    rw [abs_le]; constructor <;> linarith [(abs_le.mp hc).1, (abs_le.mp hc).2]
  have hpt : ∀ z ∈ R', 1 - ⟪outerNormal volume (⊤ : Opens _) s z, ν'⟫ ≤
      2 * (1 - ⟪outerNormal volume (⊤ : Opens _) s z, ν⟫) + ‖ν' - ν‖ ^ 2 := by
    intro z hz
    set a := outerNormal volume (⊤ : Opens _) s z
    have ha : ‖a‖ = 1 := norm_outerNormal hz.1
    have h1 : ‖a - ν'‖ ^ 2 = 2 * (1 - ⟪a, ν'⟫) := by
      rw [norm_sub_sq_real, ha, hν']; ring
    have h2 : ‖a - ν‖ ^ 2 = 2 * (1 - ⟪a, ν⟫) := by
      rw [norm_sub_sq_real, ha, hν]; ring
    have htri : ‖a - ν'‖ ≤ ‖a - ν‖ + ‖ν - ν'‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le (a - ν) (ν - ν')
    have hsq : ‖a - ν'‖ ^ 2 ≤ 2 * ‖a - ν‖ ^ 2 + 2 * ‖ν' - ν‖ ^ 2 := by
      have hsub_eq : ‖ν - ν'‖ = ‖ν' - ν‖ := norm_sub_rev ν ν'
      rw [hsub_eq] at htri
      nlinarith [sq_nonneg (‖a - ν‖ - ‖ν' - ν‖), norm_nonneg (a - ν'),
        norm_nonneg (a - ν), norm_nonneg (ν' - ν)]
    linarith
  have hint_le : ∫ z in R', (1 - ⟪outerNormal volume (⊤ : Opens _) s z, ν'⟫) ∂μHE[n] ≤
      2 * (∫ z in R', (1 - ⟪outerNormal volume (⊤ : Opens _) s z, ν⟫) ∂μHE[n]) +
        ‖ν' - ν‖ ^ 2 * (μHE[n] R').toReal := by
    calc ∫ z in R', (1 - ⟪outerNormal volume (⊤ : Opens _) s z, ν'⟫) ∂μHE[n]
        ≤ ∫ z in R', (2 * (1 - ⟪outerNormal volume (⊤ : Opens _) s z, ν⟫) +
            ‖ν' - ν‖ ^ 2) ∂μHE[n] :=
          setIntegral_mono_on (hint ν' hν')
            (((hint ν hν).const_mul 2).fun_add (integrableOn_const (C := ‖ν' - ν‖ ^ 2) hR'_fin.ne))
            hR'_meas hpt
      _ = (∫ z in R', 2 * (1 - ⟪outerNormal volume (⊤ : Opens _) s z, ν⟫) ∂μHE[n]) +
            ∫ _ in R', ‖ν' - ν‖ ^ 2 ∂μHE[n] :=
          integral_add ((hint ν hν).const_mul 2) (integrableOn_const hR'_fin.ne)
      _ = 2 * (∫ z in R', (1 - ⟪outerNormal volume (⊤ : Opens _) s z, ν⟫) ∂μHE[n]) +
            ‖ν' - ν‖ ^ 2 * (μHE[n] R').toReal := by
          rw [integral_const_mul, setIntegral_const, smul_eq_mul, measureReal_def]; ring
  have hmono_r := tiltExcess_mono_radius hs (x₀ := x₀) hr' hrr hν
  rw [tiltExcess_eq, hdim] at hmono_r
  rw [tiltExcess_eq, hdim]
  calc (r' ^ n)⁻¹ * ∫ z in R', (1 - ⟪outerNormal volume (⊤ : Opens _) s z, ν'⟫) ∂μHE[n]
      ≤ (r' ^ n)⁻¹ * (2 * (∫ z in R', (1 - ⟪outerNormal volume (⊤ : Opens _) s z, ν⟫) ∂μHE[n]) +
          ‖ν' - ν‖ ^ 2 * (μHE[n] R').toReal) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = 2 * ((r' ^ n)⁻¹ * ∫ z in R', (1 - ⟪outerNormal volume (⊤ : Opens _) s z, ν⟫) ∂μHE[n]) +
          (r' ^ n)⁻¹ * (μHE[n] R').toReal * ‖ν' - ν‖ ^ 2 := by ring
    _ ≤ 2 * ((r / r') ^ n * tiltExcess s x₀ r ν) +
          ((n + 1 : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) *
            ‖ν' - ν‖ ^ 2 := by
        refine add_le_add (mul_le_mul_of_nonneg_left hmono_r (by positivity)) ?_
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        calc (r' ^ n)⁻¹ * (μHE[n] R').toReal
            ≤ (r' ^ n)⁻¹ * ((n + 1 : ℝ) *
                volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) * r' ^ n) :=
              mul_le_mul_of_nonneg_left hR'_toReal (by positivity)
          _ = (n + 1 : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
              field_simp [(pow_pos hr' n).ne']
    _ = 2 * (r / r') ^ n * tiltExcess s x₀ r ν +
          ((n + 1 : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) *
            ‖ν' - ν‖ ^ 2 := by ring

end HouseholderAndInvariance

section HarmonicTaylor

/-- **Harmonic `C²` Taylor estimate on `ball 0 (3 / 8)`**:
any `L²`-integrable harmonic function `h` on `ball 0 (3 / 8)` obeys uniform pointwise, gradient,
and second-order Taylor bounds on `ball 0 ρ` (`0 < ρ ≤ 1 / 8`). -/
theorem exists_harmonic_taylor_bound {n : ℕ} (hn : 1 ≤ n) :
    ∃ C_H > (0 : ℝ),
      ∀ {h : EuclideanSpace ℝ (Fin n) → ℝ},
        HarmonicOnNhd h (ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 8)) →
        IntegrableOn (fun y ↦ (h y) ^ 2) (ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 8)) volume →
        let L : ℝ := Real.sqrt (∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 8), (h y) ^ 2)
        |h 0| ≤ C_H * L ∧
        ‖gradient h 0‖ ≤ C_H * L ∧
        ∀ {ρ : ℝ}, 0 < ρ → ρ ≤ 1 / 8 →
          ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) ρ,
            |h y - h 0 - ⟪gradient h 0, y⟫| ≤ C_H * L * ρ ^ 2 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  set ω_n : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hω_pos : 0 < ω_n := volume_real_ball_pos (0 : EuclideanSpace ℝ (Fin n)) one_pos
  set C₀ : ℝ := Real.sqrt (((1 / 8 : ℝ) ^ n * ω_n)⁻¹)
  have hC₀_pos : 0 < C₀ := Real.sqrt_pos.mpr (by positivity)
  set K : ℝ := 2 ^ n * (n : ℝ) / (1 / 32 : ℝ)
  have hK_pos : 0 < K := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    positivity
  set C₁ : ℝ := K * C₀
  set C₂ : ℝ := K * C₁
  set C_H : ℝ := max C₀ (max C₁ C₂)
  have hC_H_pos : 0 < C_H := lt_of_lt_of_le hC₀_pos (le_max_left _ _)
  refine ⟨C_H, hC_H_pos, ?_⟩
  intro h hh hint
  set L : ℝ := Real.sqrt (∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 8), (h y) ^ 2)
  have hL_nn : 0 ≤ L := Real.sqrt_nonneg _
  have hint_nn : 0 ≤ ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 8), (h y) ^ 2 :=
    setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _
  have hL_sq : L ^ 2 = ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 8), (h y) ^ 2 :=
    Real.sq_sqrt hint_nn
  have hbd0 : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 4), ‖h x‖ ≤ C₀ * L := by
    intro x hx
    have hsub : closedBall x (1 / 8) ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 8) := by
      intro z hz
      rw [mem_ball] at hx ⊢
      rw [mem_closedBall] at hz
      linarith [dist_triangle z x 0]
    have hmv := (hh.mono hsub).measureReal_ball_mul_norm_sq_le_setIntegral (μ := volume)
    have hvol : volume.real (ball x (1 / 8 : ℝ)) = (1 / 8 : ℝ) ^ n * ω_n := by
      rw [measureReal_def, Measure.addHaar_ball volume x (by norm_num : (0 : ℝ) ≤ 1 / 8),
        finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
        ← measureReal_def]
    have hint_mono : ∫ z in ball x (1 / 8), ‖h z‖ ^ 2 ≤ L ^ 2 := by
      rw [hL_sq]
      have hsq_eq : (fun z ↦ ‖h z‖ ^ 2) = fun z ↦ (h z) ^ 2 := by
        ext z; rw [Real.norm_eq_abs, sq_abs]
      rw [hsq_eq]
      exact setIntegral_mono_set hint (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Eventually.of_forall (ball_subset_closedBall.trans hsub))
    rw [hvol] at hmv
    have hsq_le : ‖h x‖ ^ 2 ≤ (C₀ * L) ^ 2 := by
      have hC₀_sq : C₀ ^ 2 = ((1 / 8 : ℝ) ^ n * ω_n)⁻¹ := Real.sq_sqrt (by positivity)
      rw [mul_pow, hC₀_sq]
      have hpos : (0 : ℝ) < (1 / 8 : ℝ) ^ n * ω_n := by positivity
      calc ‖h x‖ ^ 2
          = ((1 / 8 : ℝ) ^ n * ω_n)⁻¹ * ((1 / 8 : ℝ) ^ n * ω_n * ‖h x‖ ^ 2) := by
            field_simp [hpos.ne']
        _ ≤ ((1 / 8 : ℝ) ^ n * ω_n)⁻¹ * L ^ 2 :=
            mul_le_mul_of_nonneg_left (hmv.trans hint_mono) (by positivity)
    nlinarith [norm_nonneg (h x), mul_nonneg hC₀_pos.le hL_nn]
  have hbd1 : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 16), ‖gradient h x‖ ≤ C₁ * L := by
    intro x hx
    have hsub : ball x (2 * (1 / 32 : ℝ)) ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 4) := by
      intro z hz
      rw [mem_ball] at hx hz ⊢
      linarith [dist_triangle z x 0]
    have hsub38 : ball x (2 * (1 / 32 : ℝ)) ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 8) :=
      hsub.trans (ball_subset_ball (by norm_num))
    have hfd := (hh.mono hsub38).norm_fderiv_le_of_norm_le
      (fun y hy ↦ hbd0 y (hsub hy)) (by norm_num : (0 : ℝ) < 1 / 32)
    rw [finrank_euclideanSpace_fin] at hfd
    have hgn : ‖gradient h x‖ = ‖fderiv ℝ h x‖ :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.norm_map _
    rw [hgn]
    exact hfd.trans_eq (by dsimp only [C₁, K]; ring)
  have hbd2 : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 8),
      ‖fderiv ℝ (gradient h) x‖ ≤ C₂ * L := by
    intro x hx
    have hsub : ball x (2 * (1 / 32 : ℝ)) ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 16) := by
      intro z hz
      rw [mem_ball] at hx hz ⊢
      linarith [dist_triangle z x 0]
    have hsub38 : ball x (2 * (1 / 32 : ℝ)) ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 8) :=
      hsub.trans (ball_subset_ball (by norm_num))
    have hfd := (hh.gradient.mono hsub38).norm_fderiv_le_of_norm_le
      (fun y hy ↦ hbd1 y (hsub hy)) (by norm_num : (0 : ℝ) < 1 / 32)
    rw [finrank_euclideanSpace_fin] at hfd
    exact hfd.trans_eq (by dsimp only [C₂, K]; ring)
  refine ⟨?_, ?_, ?_⟩
  · have h0 := hbd0 0 (mem_ball_self (by norm_num))
    rw [Real.norm_eq_abs] at h0
    exact h0.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hL_nn)
  · have h1 := hbd1 0 (mem_ball_self (by norm_num))
    exact h1.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hL_nn)
  · intro ρ hρ hρ8 y hy
    have hρ_sub : ball (0 : EuclideanSpace ℝ (Fin n)) ρ ⊆
        ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 8) := ball_subset_ball hρ8
    have hρ_sub38 : ball (0 : EuclideanSpace ℝ (Fin n)) ρ ⊆
        ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 8) :=
      hρ_sub.trans (ball_subset_ball (by norm_num))
    have hgrad_diff : DifferentiableOn ℝ (gradient h) (ball (0 : EuclideanSpace ℝ (Fin n)) ρ) :=
      (hh.gradient.contDiffOn.mono hρ_sub38).differentiableOn two_ne_zero
    have hgrad_lip : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) ρ,
        ‖gradient h x - gradient h 0‖ ≤ C₂ * L * ρ := by
      intro x hx
      have hmvt :=
        (convex_ball (0 : EuclideanSpace ℝ (Fin n)) ρ).norm_image_sub_le_of_norm_fderiv_le
          (fun z hz ↦ (hgrad_diff z hz).differentiableAt (isOpen_ball.mem_nhds hz))
          (fun z hz ↦ hbd2 z (hρ_sub hz)) (mem_ball_self hρ) hx
      rw [sub_zero] at hmvt
      exact hmvt.trans (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hx).le (by positivity))
    set g : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ h z - h 0 - ⟪gradient h 0, z⟫
    have hg_fderiv : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) ρ,
        HasFDerivAt g (innerSL ℝ (gradient h x - gradient h 0)) x := by
      intro x hx
      have hh_da : DifferentiableAt ℝ h x :=
        ((hh.contDiffOn.mono hρ_sub38).differentiableOn two_ne_zero x hx).differentiableAt
          (isOpen_ball.mem_nhds hx)
      have h1 : HasFDerivAt h (innerSL ℝ (gradient h x)) x := by
        convert hh_da.hasFDerivAt using 1
        ext v; simp [innerSL_apply_apply, inner_gradient_left]
      have h2 : HasFDerivAt (fun z ↦ ⟪gradient h 0, z⟫) (innerSL ℝ (gradient h 0)) x :=
        (innerSL ℝ (gradient h 0)).hasFDerivAt
      have h3 := (h1.sub (hasFDerivAt_const (h 0) x)).sub h2
      convert h3 using 1
      ext v; simp [innerSL_apply_apply]
    have hmvt_g :=
      (convex_ball (0 : EuclideanSpace ℝ (Fin n)) ρ).norm_image_sub_le_of_norm_fderiv_le
        (fun z hz ↦ (hg_fderiv z hz).differentiableAt)
        (fun z hz ↦ by
          rw [(hg_fderiv z hz).fderiv]
          calc ‖innerSL ℝ (gradient h z - gradient h 0)‖
              ≤ ‖gradient h z - gradient h 0‖ := ContinuousLinearMap.opNorm_le_bound _
                (norm_nonneg _) fun v ↦ by
                  rw [innerSL_apply_apply, Real.norm_eq_abs]
                  exact abs_real_inner_le_norm _ _
            _ ≤ C₂ * L * ρ := hgrad_lip z hz)
        (mem_ball_self hρ) hy
    have hg0 : g 0 = 0 := by simp [g]
    rw [hg0, sub_zero, sub_zero, Real.norm_eq_abs] at hmvt_g
    calc |g y|
        ≤ C₂ * L * ρ * ‖y‖ := hmvt_g
      _ ≤ C₂ * L * ρ * ρ := mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hy).le (by positivity)
      _ = C₂ * L * ρ ^ 2 := by ring
      _ ≤ C_H * L * ρ ^ 2 := by
          have hle : C₂ ≤ C_H := (le_max_right _ _).trans (le_max_right _ _)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hL_nn) (sq_nonneg _)

end HarmonicTaylor

section BlowupHelpers

/-- Build a normalized `W^{1,2}(ball 0 (1/2))` element for `v(y) = (√E)⁻¹ * (u y - ⨍ u)` from a
`(1/3)`-Lipschitz function `u` with Dirichlet energy `≤ C₃ * E`. -/
theorem exists_w1p_of_lipschitz_normalized {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_lip : LipschitzWith (1 / 3 : ℝ≥0) u)
    {E C₃ : ℝ} (hE : 0 < E) (hC₃ : 0 < C₃)
    (hdir : ∫ x' in ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2), ‖gradient u x'‖ ^ 2 ≤ C₃ * E) :
    let B : Opens (EuclideanSpace ℝ (Fin n)) := ⟨ball 0 (1 / 2), isOpen_ball⟩
    let c : ℝ := ⨍ y in ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2), u y
    let v : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ (Real.sqrt E)⁻¹ * (u y - c)
    ∃ w : W1p volume B 2,
      W1p.value w =ᵐ[volume.restrict (B : Set _)] v ∧
      W1p.gradient w =ᵐ[volume.restrict (B : Set _)] (fun y ↦ (Real.sqrt E)⁻¹ • gradient u y) ∧
      ‖W1p.value w‖ ^ 2 ≤ (4 : ℝ) ^ n * C₃ ∧
      ‖w‖ ≤ Real.sqrt (((4 : ℝ) ^ n + 1) * C₃) := by
  set B : Opens (EuclideanSpace ℝ (Fin n)) := ⟨ball 0 (1 / 2), isOpen_ball⟩
  set c : ℝ := ⨍ y in ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2), u y
  set sE : ℝ := Real.sqrt E
  have hsE_pos : 0 < sE := Real.sqrt_pos.mpr hE
  set v : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ sE⁻¹ * (u y - c)
  have hB_fin : IsFiniteMeasure (volume.restrict (B : Set (EuclideanSpace ℝ (Fin n)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hv_lip : LipschitzWith (Real.toNNReal sE⁻¹ * (1 / 3 : ℝ≥0)) v := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    rw [Real.dist_eq, show v x - v y = sE⁻¹ * (u x - u y) by dsimp only [v]; ring,
      abs_mul, abs_of_nonneg (inv_nonneg.mpr hsE_pos.le)]
    have h1 := hu_lip.dist_le_mul x y
    rw [Real.dist_eq] at h1
    push_cast
    rw [Real.coe_toNNReal _ (inv_nonneg.mpr hsE_pos.le), mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hv_weak : HasWeakFDerivOn volume B v (fderiv ℝ v) :=
    hv_lip.locallyLipschitz.locallyLipschitzOn.hasWeakFDerivOn_fderiv
  have hv_memLp : MemLp v 2 (volume.restrict (B : Set (EuclideanSpace ℝ (Fin n)))) := by
    have : IsFiniteMeasure (volume.restrict (B : Set (EuclideanSpace ℝ (Fin n)))) := hB_fin
    obtain ⟨M, hM⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2)).exists_bound_of_continuousOn
        hv_lip.continuous.continuousOn
    exact MemLp.of_bound hv_lip.continuous.aestronglyMeasurable M
      (ae_restrict_of_forall_mem measurableSet_ball fun x hx ↦
        hM x (ball_subset_closedBall hx))
  have hgrad_v_eq : ∀ y, fderiv ℝ v y = sE⁻¹ • fderiv ℝ u y := by
    intro y
    by_cases hd : DifferentiableAt ℝ u y
    · have h1 := ((hd.sub (differentiableAt_const c)).hasFDerivAt.const_mul sE⁻¹).fderiv
      refine h1.trans ?_
      rw [fderiv_sub hd (differentiableAt_const c), fderiv_const_apply, sub_zero]
    · have hnd : ¬ DifferentiableAt ℝ v y := by
        intro hdv
        apply hd
        have hrec : u = fun z ↦ sE * v z + c := by
          ext z; dsimp only [v]; field_simp [hsE_pos.ne']; ring
        rw [hrec]
        exact (hdv.const_mul sE).add (differentiableAt_const c)
      rw [fderiv_zero_of_not_differentiableAt hnd, fderiv_zero_of_not_differentiableAt hd,
        smul_zero]
  have hfderiv_memLp : MemLp (fderiv ℝ v) 2
      (volume.restrict (B : Set (EuclideanSpace ℝ (Fin n)))) := by
    have : IsFiniteMeasure (volume.restrict (B : Set (EuclideanSpace ℝ (Fin n)))) := hB_fin
    exact MemLp.of_bound (measurable_fderiv ℝ v).aestronglyMeasurable
      (Real.toNNReal sE⁻¹ * (1 / 3 : ℝ≥0) : ℝ)
      (Eventually.of_forall fun y ↦ norm_fderiv_le_of_lipschitz ℝ hv_lip)
  obtain ⟨w, hw_val, hw_grad⟩ :=
    W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hv_memLp hfderiv_memLp hv_weak
  have hw_grad' : W1p.gradient w =ᵐ[volume.restrict (B : Set _)]
      (fun y ↦ sE⁻¹ • gradient u y) := by
    filter_upwards [hw_grad] with y hy
    rw [hy, hgrad_v_eq y, map_smul]; rfl
  have hgrad_sq : ‖W1p.gradient w‖ ^ 2 ≤ C₃ := by
    rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
    have hcongr : ∫ y in (B : Set _), ‖W1p.gradient w y‖ ^ 2 =
        E⁻¹ * ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2), ‖gradient u y‖ ^ 2 := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hw_grad'] with y hy
      rw [hy, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hsE_pos.le),
        mul_pow, inv_pow, Real.sq_sqrt hE.le]
    rw [hcongr]
    calc E⁻¹ * ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2), ‖gradient u y‖ ^ 2
        ≤ E⁻¹ * (C₃ * E) := mul_le_mul_of_nonneg_left hdir (by positivity)
      _ = C₃ := by field_simp [hE.ne']
  have havg0 : ⨍ y in ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2), W1p.value w y = 0 := by
    have hw_val' : (W1p.value w : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
        volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2))] v := hw_val
    rw [average_congr hw_val']
    have hu_int : IntegrableOn u (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2)) volume :=
      (hu_lip.continuous.continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2))).mono_set
        ball_subset_closedBall
    have hB_pos : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2)) :=
      volume_real_ball_pos _ (by norm_num)
    rw [setAverage_eq, smul_eq_mul,
      show (fun y ↦ v y) = fun y ↦ sE⁻¹ * (u y - c) from rfl,
      integral_const_mul, integral_sub hu_int (integrableOn_const measure_ball_lt_top.ne),
      setIntegral_const, smul_eq_mul]
    have hc_mul : volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2)) * c =
        ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2), u y := by
      dsimp only [c]; rw [setAverage_eq, smul_eq_mul]
      field_simp [hB_pos.ne']
    rw [hc_mul, sub_self, mul_zero, mul_zero]
  have hval_sq : ‖W1p.value w‖ ^ 2 ≤ (4 : ℝ) ^ n * C₃ := by
    have hP := W1p.setIntegral_value_sub_setAverage_sq_le_of_ball_subset
      (Omega := B) (c := (0 : EuclideanSpace ℝ (Fin n))) (R := 1 / 2) Subset.rfl w
    rw [havg0] at hP
    simp only [sub_zero, finrank_euclideanSpace_fin] at hP
    have hpow : (2 ^ (n + 1) * (1 / 2 : ℝ)) ^ 2 = (4 : ℝ) ^ n := by
      have hbase : (2 : ℝ) ^ (n + 1) * (1 / 2 : ℝ) = 2 ^ n := by rw [pow_succ]; ring
      rw [hbase, ← pow_mul, mul_comm, pow_mul]; norm_num
    rw [hpow] at hP
    rw [← W1p.integral_value_sq_eq_norm_value_sq]
    change ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2), (W1p.value w x) ^ 2 ≤ _
    refine hP.trans ?_
    change (4 : ℝ) ^ n * ∫ x in (B : Set _), ‖W1p.gradient w x‖ ^ 2 ≤ _
    rw [W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
    exact mul_le_mul_of_nonneg_left hgrad_sq (by positivity)
  have hw_norm : ‖w‖ ≤ Real.sqrt (((4 : ℝ) ^ n + 1) * C₃) := by
    have hsq : ‖w‖ ^ 2 ≤ ((4 : ℝ) ^ n + 1) * C₃ := by
      rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
      linarith
    exact Real.le_sqrt_of_sq_le hsq
  exact ⟨w, hw_val, hw_grad', hval_sq, hw_norm⟩

private lemma setIntegral_abs_sub_le_sqrt_mul_norm {n : ℕ}
    {B : Opens (EuclideanSpace ℝ (Fin n))}
    (hB_ne : volume (B : Set (EuclideanSpace ℝ (Fin n))) ≠ (∞ : ℝ≥0∞))
    (hvol_pos : 0 < volume.real (B : Set (EuclideanSpace ℝ (Fin n))))
    (u v : Lp ℝ 2 (volume.restrict (B : Set (EuclideanSpace ℝ (Fin n))))) :
    ∫ x in (B : Set (EuclideanSpace ℝ (Fin n))), |u x - v x| ≤
      Real.sqrt (volume.real (B : Set (EuclideanSpace ℝ (Fin n)))) * ‖u - v‖ := by
  have : IsFiniteMeasure (volume.restrict (B : Set (EuclideanSpace ℝ (Fin n)))) :=
    ⟨lt_top_iff_ne_top.mpr (by rw [Measure.restrict_apply_univ]; exact hB_ne)⟩
  set g : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ |u x - v x|
  have hg_int : IntegrableOn g (B : Set (EuclideanSpace ℝ (Fin n))) volume := by
    refine ((Lp.memLp (u - v)).integrable one_le_two).norm.congr ?_
    filter_upwards [Lp.coeFn_sub u v] with x hx
    simp only [g, hx, Pi.sub_apply, Real.norm_eq_abs]
  have hsq_int : IntegrableOn (fun x ↦ g x ^ 2) (B : Set (EuclideanSpace ℝ (Fin n))) volume := by
    refine ((Lp.memLp (u - v)).integrable_norm_pow two_ne_zero).congr ?_
    filter_upwards [Lp.coeFn_sub u v] with x hx
    simp only [g, hx, Pi.sub_apply, Real.norm_eq_abs]
  have hsq_eq : ∫ x in (B : Set (EuclideanSpace ℝ (Fin n))), g x ^ 2 = ‖u - v‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub u v] with x hx
    simp only [g, hx, Pi.sub_apply, Real.norm_eq_abs]
  set I1 : ℝ := ∫ x in (B : Set (EuclideanSpace ℝ (Fin n))), g x
  set V : ℝ := volume.real (B : Set (EuclideanSpace ℝ (Fin n)))
  have hquad (t : ℝ) : 0 ≤ ‖u - v‖ ^ 2 + 2 * t * I1 + t ^ 2 * V := by
    have hexp : (fun x ↦ (g x + t) ^ 2) = fun x ↦ g x ^ 2 + 2 * t * g x + t ^ 2 := by
      ext x; ring
    have h_eq : ∫ x in (B : Set (EuclideanSpace ℝ (Fin n))), (g x + t) ^ 2 =
        ‖u - v‖ ^ 2 + 2 * t * I1 + t ^ 2 * V := by
      rw [hexp, integral_add (hsq_int.fun_add (hg_int.const_mul (2 * t)))
          (integrableOn_const hB_ne),
        integral_add hsq_int (hg_int.const_mul (2 * t)),
        integral_const_mul, setIntegral_const, smul_eq_mul, mul_comm (t ^ 2), hsq_eq]
    rw [← h_eq]
    exact setIntegral_nonneg B.isOpen.measurableSet fun _ _ ↦ sq_nonneg _
  have hsq_cs : I1 ^ 2 ≤ V * ‖u - v‖ ^ 2 := by
    have hq := mul_nonneg (hquad (-I1 / V)) hvol_pos.le
    have hsimp : (‖u - v‖ ^ 2 + 2 * (-I1 / V) * I1 + (-I1 / V) ^ 2 * V) * V =
        V * ‖u - v‖ ^ 2 - I1 ^ 2 := by field_simp [hvol_pos.ne']; ring
    linarith
  have hnn : 0 ≤ I1 := setIntegral_nonneg B.isOpen.measurableSet fun _ _ ↦ abs_nonneg _
  have hrhs : (Real.sqrt V * ‖u - v‖) ^ 2 = V * ‖u - v‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hvol_pos.le]
  nlinarith [mul_nonneg (Real.sqrt_nonneg V) (norm_nonneg (u - v))]

private lemma tendsto_integral_laplacian_smul {n : ℕ}
    {B38 : Opens (EuclideanSpace ℝ (Fin n))}
    (hB38 : (B38 : Set _) = ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 8))
    {u : ℕ → Lp ℝ 2 (volume.restrict (B38 : Set (EuclideanSpace ℝ (Fin n))))}
    {v : Lp ℝ 2 (volume.restrict (B38 : Set (EuclideanSpace ℝ (Fin n))))}
    (htend : Tendsto u atTop (𝓝 v)) (φ : 𝓓(B38, ℝ)) :
    Tendsto (fun k ↦ ∫ x, Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x • u k x) atTop
      (𝓝 (∫ x, Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x • v x)) := by
  have hB38_ne : volume (B38 : Set (EuclideanSpace ℝ (Fin n))) ≠ (∞ : ℝ≥0∞) := by
    rw [hB38]; exact measure_ball_lt_top.ne
  have hvol_pos : 0 < volume.real (B38 : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [hB38, measureReal_def]
    exact ENNReal.toReal_pos (measure_ball_pos volume 0 (by norm_num)).ne' measure_ball_lt_top.ne
  have hB38_fin : IsFiniteMeasure (volume.restrict (B38 : Set (EuclideanSpace ℝ (Fin n)))) :=
    ⟨lt_top_iff_ne_top.mpr (by rw [Measure.restrict_apply_univ]; exact hB38_ne)⟩
  have hΔ_cont : Continuous (Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ)) := by
    have hc := (LineDeriv.laplacianCLM ℝ (EuclideanSpace ℝ (Fin n)) 𝓓(B38, ℝ) φ).continuous
    have heq : (⇑(LineDeriv.laplacianCLM ℝ (EuclideanSpace ℝ (Fin n)) 𝓓(B38, ℝ) φ) :
        EuclideanSpace ℝ (Fin n) → ℝ) = Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) :=
      funext (TestFunction.laplacianCLM_apply φ)
    rwa [heq] at hc
  have hΔ_zero : ∀ x ∉ (B38 : Set _), Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun h' ↦
      hx (φ.tsupport_subset (tsupport_laplacian_subset _ h'))
  obtain ⟨M, hM⟩ := φ.hasCompactSupport.exists_bound_of_continuousOn hΔ_cont.continuousOn
  set M₀ : ℝ := max M 0
  have hM₀_nn : 0 ≤ M₀ := le_max_right _ _
  have hΔ_bd : ∀ x, |Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x| ≤ M₀ := fun x ↦ by
    by_cases hx : x ∈ tsupport (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    · exact (Real.norm_eq_abs _ ▸ hM x hx).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport fun h' ↦ hx (tsupport_laplacian_subset _ h'),
        abs_zero]
      exact hM₀_nn
  rw [Metric.tendsto_nhds]
  intro ε hε
  set C_cs : ℝ := M₀ * Real.sqrt (volume.real (B38 : Set (EuclideanSpace ℝ (Fin n))))
  have hnorm_tend : Tendsto (fun k ↦ ‖u k - v‖) atTop (𝓝 0) := by
    simpa only [dist_eq_norm] using tendsto_iff_dist_tendsto_zero.mp htend
  have hev := (Metric.tendsto_nhds.mp hnorm_tend) (ε / (C_cs + 1)) (by positivity)
  filter_upwards [hev] with k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hk
  have : IsFiniteMeasure (volume.restrict (B38 : Set (EuclideanSpace ℝ (Fin n)))) := hB38_fin
  have heq_k : ∫ x, Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x • u k x =
      ∫ x in (B38 : Set _), Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x • u k x :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [hΔ_zero x hx, zero_smul]).symm
  have heq_v : ∫ x, Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x • v x =
      ∫ x in (B38 : Set _), Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x • v x :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [hΔ_zero x hx, zero_smul]).symm
  have hint_k : IntegrableOn (fun x ↦ Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x • u k x)
      (B38 : Set _) volume :=
    ((Lp.memLp _).integrable one_le_two).bdd_mul hΔ_cont.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hΔ_bd x)
  have hint_v : IntegrableOn (fun x ↦ Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x • v x)
      (B38 : Set _) volume :=
    ((Lp.memLp v).integrable one_le_two).bdd_mul hΔ_cont.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hΔ_bd x)
  have hdiff_int : IntegrableOn (fun x ↦ |u k x - v x|) (B38 : Set _) volume :=
    (((Lp.memLp _).integrable one_le_two).sub ((Lp.memLp v).integrable one_le_two)).abs
  have hcs := setIntegral_abs_sub_le_sqrt_mul_norm hB38_ne hvol_pos (u k) v
  rw [Real.dist_eq, heq_k, heq_v, ← integral_sub hint_k hint_v]
  have hsub_le : |∫ x in (B38 : Set _),
      (Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x • u k x -
        Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x • v x)| ≤ C_cs * ‖u k - v‖ :=
    calc |∫ x in (B38 : Set _),
            (Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x • u k x -
              Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x • v x)|
        ≤ ∫ x in (B38 : Set _),
            |Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x • u k x -
              Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x • v x| := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun x ↦
              Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x • u k x -
                Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x • v x)
      _ ≤ ∫ x in (B38 : Set _), M₀ * |u k x - v x| := by
          refine setIntegral_mono_on (hint_k.sub hint_v).abs (hdiff_int.const_mul M₀)
            B38.isOpen.measurableSet fun x _ ↦ ?_
          simp only [smul_eq_mul, ← mul_sub, abs_mul]
          exact mul_le_mul_of_nonneg_right (hΔ_bd x) (abs_nonneg _)
      _ = M₀ * ∫ x in (B38 : Set _), |u k x - v x| := integral_const_mul _ _
      _ ≤ C_cs * ‖u k - v‖ := by
          dsimp only [C_cs]; rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hcs hM₀_nn
  calc |∫ x in (B38 : Set _),
          (Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x • u k x -
            Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x • v x)|
      ≤ C_cs * ‖u k - v‖ := hsub_le
    _ ≤ (C_cs + 1) * ‖u k - v‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (C_cs + 1) * (ε / (C_cs + 1)) := mul_lt_mul_of_pos_left hk (by positivity)
    _ = ε := by field_simp [(by positivity : (0 : ℝ) < C_cs + 1).ne']

private lemma integral_laplacian_smul_eq_neg_inner {n : ℕ}
    {B12 B38 : Opens (EuclideanSpace ℝ (Fin n))}
    (hB12 : (B12 : Set _) = ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2))
    (hsub : B38 ≤ B12) (w : W1p volume B12 2) (φ : 𝓓(B38, ℝ)) :
    ∫ x, Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x • W1p.value (W1p.restrictL hsub w) x =
      -∫ x in (B12 : Set _),
        ⟪gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) x, W1p.gradient w x⟫ := by
  have hB12_fin : IsFiniteMeasure (volume.restrict (B12 : Set (EuclideanSpace ℝ (Fin n)))) :=
    ⟨by rw [Measure.restrict_apply_univ, hB12]; exact measure_ball_lt_top⟩
  have hgrad_zero : ∀ x ∉ (B38 : Set _),
      gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) x = 0 := fun x hx ↦ by
    have hnot : x ∉ tsupport (φ : EuclideanSpace ℝ (Fin n) → ℝ) := fun h' ↦
      hx (φ.tsupport_subset h')
    have hfd0 : fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x = 0 :=
      image_eq_zero_of_notMem_tsupport fun h' ↦ hnot (tsupport_fderiv_subset ℝ h')
    rw [gradient, hfd0, map_zero]
  rw [(W1p.hasWeakFDerivOn (W1p.restrictL hsub w)).integral_laplacian_smul_eq_neg_integral_inner φ]
  congr 1
  have h1 : ∫ x, ⟪gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) x,
        W1p.gradient (W1p.restrictL hsub w) x⟫ =
      ∫ x in (B38 : Set _), ⟪gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) x,
        W1p.gradient (W1p.restrictL hsub w) x⟫ :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [hgrad_zero x hx, inner_zero_left]).symm
  rw [h1]
  have hset1 : ∫ x in (B38 : Set _),
      ⟪gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) x, W1p.gradient (W1p.restrictL hsub w) x⟫ =
      ∫ x in (B38 : Set _),
      ⟪gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) x, W1p.gradient w x⟫ := by
    refine integral_congr_ae ?_
    filter_upwards [W1p.gradient_restrictL_ae hsub w] with x hx
    rw [hx]
  rw [hset1]
  have hcompl : ∫ x in (B12 : Set _) \ (B38 : Set _),
      ⟪gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) x, W1p.gradient w x⟫ = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by rw [hgrad_zero x hx.2, inner_zero_left]
  have hgrad_int : IntegrableOn (fun x ↦
      ⟪gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) x, W1p.gradient w x⟫)
      (B12 : Set _) volume := by
    have : IsFiniteMeasure (volume.restrict (B12 : Set (EuclideanSpace ℝ (Fin n)))) := hB12_fin
    have hgφ_cont : Continuous (gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ)) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
        (φ.contDiff.continuous_fderiv (by simp))
    obtain ⟨M₁, hM₁⟩ := φ.hasCompactSupport.exists_bound_of_continuousOn hgφ_cont.continuousOn
    set M₁' := max M₁ 0
    have hbd : ∀ x, ‖gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ≤ M₁' := fun x ↦ by
      by_cases hx : x ∈ tsupport (φ : EuclideanSpace ℝ (Fin n) → ℝ)
      · exact (hM₁ x hx).trans (le_max_left _ _)
      · have hfd0 : fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x = 0 :=
          image_eq_zero_of_notMem_tsupport fun h' ↦ hx (tsupport_fderiv_subset ℝ h')
        rw [gradient, hfd0, map_zero, norm_zero]; exact le_max_right _ _
    have hint_g := ((Lp.memLp (W1p.gradient w)).integrable one_le_two).norm.const_mul M₁'
    refine Integrable.mono' hint_g
      (hgφ_cont.aestronglyMeasurable.restrict.inner (Lp.aestronglyMeasurable (W1p.gradient w)))
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hbd x) (norm_nonneg _))
  have hsplit := setIntegral_union disjoint_sdiff_self_right
    (B12.isOpen.measurableSet.diff B38.isOpen.measurableSet)
    (hgrad_int.mono_set hsub) (hgrad_int.mono_set sdiff_subset)
  rw [union_sdiff_cancel hsub, hcompl, add_zero] at hsplit
  exact hsplit.symm

/-- Passing to the limit in weak harmonicity under strong `L²(B'_{3/8})` convergence
of `W^{1,2}(B'_{1/2})` functions whose gradient pairings tend to zero. -/
theorem weaklyHarmonicOn_of_tendsto_harmonic_err {n : ℕ}
    {B12 B38 : Opens (EuclideanSpace ℝ (Fin n))}
    (hB12 : (B12 : Set _) = ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2))
    (hB38 : (B38 : Set _) = ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 8))
    (hsub : B38 ≤ B12)
    {w : ℕ → W1p volume B12 2}
    {v : Lp ℝ 2 (volume.restrict (B38 : Set _))}
    (htend : Tendsto (fun k ↦ W1p.value (W1p.restrictL hsub (w k))) atTop (𝓝 v))
    (herr : ∀ φ : 𝓓(B38, ℝ),
      Tendsto (fun k ↦ ∫ x in (B12 : Set _),
        ⟪gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) x, W1p.gradient (w k) x⟫)
        atTop (𝓝 0)) :
    WeaklyHarmonicOn volume B38 (v : EuclideanSpace ℝ (Fin n) → ℝ) := by
  have hB38_fin : IsFiniteMeasure (volume.restrict (B38 : Set (EuclideanSpace ℝ (Fin n)))) :=
    ⟨by rw [Measure.restrict_apply_univ, hB38]; exact measure_ball_lt_top⟩
  rw [weaklyHarmonicOn_iff]
  have hv_loc : LocallyIntegrableOn (v : EuclideanSpace ℝ (Fin n) → ℝ)
      (B38 : Set (EuclideanSpace ℝ (Fin n))) volume := by
    have : IsFiniteMeasure (volume.restrict (B38 : Set (EuclideanSpace ℝ (Fin n)))) := hB38_fin
    exact IntegrableOn.locallyIntegrableOn ((Lp.memLp v).integrable one_le_two)
  refine ⟨hv_loc, fun φ ↦ ?_⟩
  have htend_lhs := tendsto_integral_laplacian_smul hB38 htend φ
  have htend_rhs : Tendsto (fun k ↦ ∫ x, Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x •
      W1p.value (W1p.restrictL hsub (w k)) x) atTop (𝓝 0) := by
    simp_rw [integral_laplacian_smul_eq_neg_inner hB12 hsub (w _) φ]
    have hneg := (herr φ).neg
    rwa [neg_zero] at hneg
  exact tendsto_nhds_unique htend_lhs htend_rhs

private lemma inner_graphSplitCLE_neg_one {n : ℕ} (z : EuclideanSpace ℝ (Fin (n + 1)))
    (q : EuclideanSpace ℝ (Fin n)) :
    ⟪z, graphSplitCLE n (-q, 1)⟫ = -⟪projInit n z, q⟫ + z (Fin.last n) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Fin.sum_univ_castSucc, graphSplitCLE_castSucc, graphSplitCLE_last, projInit_apply,
    PiLp.neg_apply, one_mul, neg_mul, Finset.sum_neg_distrib]

private lemma measurableSet_graphSplitCLE_image {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_cont : Continuous u) {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A) :
    MeasurableSet ((fun x' ↦ graphSplitCLE n (x', u x')) '' A) := by
  have heq : (fun x' ↦ graphSplitCLE n (x', u x')) '' A =
      projInit n ⁻¹' A ∩ {z | z (Fin.last n) = u (projInit n z)} := by
    ext z
    constructor
    · rintro ⟨x', hx', rfl⟩
      exact ⟨by simpa only [mem_preimage, projInit_graphSplitCLE] using hx',
        by simp only [mem_ofPred_eq, graphSplitCLE_last, projInit_graphSplitCLE]⟩
    · rintro ⟨hzA, hzu⟩
      refine ⟨projInit n z, hzA, ?_⟩
      change graphSplitCLE n (projInit n z, u (projInit n z)) = z
      rw [← hzu, graphSplitCLE_projInit_last]
  rw [heq]
  refine ((projInit n).continuous.measurable hA).inter ?_
  exact (isClosed_eq (EuclideanSpace.proj (Fin.last n)).continuous
    (hu_cont.comp (projInit n).continuous)).measurableSet

/-- Good-set part of the tilted Caccioppoli estimate. -/
private lemma caccioppoli_tilted_good_le {n : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hs : IsPerimeterMinimizerOn (⊤ : Opens _) s)
    {r E c₀ a : ℝ} (hr : 0 < r) (hE : 0 < E) {p : EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_lip : LipschitzWith (1 / 3 : ℝ≥0) u)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA_meas : MeasurableSet A)
    (hG_sub : (fun x' ↦ graphSplitCLE n (x', u x')) '' A ⊆
      reducedBoundary volume (⊤ : Opens _) s ∩ openCylinder (1 / 2) (1 / 2)) :
    let sE : ℝ := Real.sqrt E
    let denom : ℝ := Real.sqrt (1 + ‖sE • p‖ ^ 2)
    let ν : EuclideanSpace ℝ (Fin (n + 1)) := denom⁻¹ • graphSplitCLE n (-(sE • p), 1)
    let c_shift : ℝ := denom⁻¹ * (c₀ + sE * a)
    let v : EuclideanSpace ℝ (Fin n) → ℝ := fun x' ↦ sE⁻¹ * (u x' - c₀)
    ∫ z in (reducedBoundary volume (⊤ : Opens _) s ∩ ball 0 r) ∩
        ((fun x' ↦ graphSplitCLE n (x', u x')) '' A),
        (⟪z, ν⟫ - c_shift) ^ 2 ∂μHE[n] ≤
      2 * E * ∫ x' in ball (0 : EuclideanSpace ℝ (Fin n)) r, (v x' - a - ⟪p, x'⟫) ^ 2 := by
  set sE : ℝ := Real.sqrt E
  have hsE_pos : 0 < sE := Real.sqrt_pos.mpr hE
  set q : EuclideanSpace ℝ (Fin n) := sE • p
  set denom : ℝ := Real.sqrt (1 + ‖q‖ ^ 2)
  have hdenom_ge1 : 1 ≤ denom := Real.one_le_sqrt.mpr (by linarith [sq_nonneg ‖q‖])
  have hdenom_pos : 0 < denom := by linarith
  set ν : EuclideanSpace ℝ (Fin (n + 1)) := denom⁻¹ • graphSplitCLE n (-q, 1)
  set c_shift : ℝ := denom⁻¹ * (c₀ + sE * a)
  set v : EuclideanSpace ℝ (Fin n) → ℝ := fun x' ↦ sE⁻¹ * (u x' - c₀)
  set R_r := reducedBoundary volume (⊤ : Opens _) s ∩ ball 0 r
  set G := (fun x' ↦ graphSplitCLE n (x', u x')) '' A
  set A_r := A ∩ ball (0 : EuclideanSpace ℝ (Fin n)) r
  have hA_r_meas : MeasurableSet A_r := hA_meas.inter measurableSet_ball
  have himg_sub : R_r ∩ G ⊆ (fun x' ↦ graphSplitCLE n (x', u x')) '' A_r := by
    rintro z ⟨⟨_, hzB⟩, x', hx'A, rfl⟩
    refine ⟨x', ⟨hx'A, ?_⟩, rfl⟩
    rw [mem_ball_zero_iff] at hzB ⊢
    have hsq := norm_sq_eq_projInit_add_last (graphSplitCLE n (x', u x'))
    rw [projInit_graphSplitCLE, graphSplitCLE_last] at hsq
    have hlt : ‖graphSplitCLE n (x', u x')‖ ^ 2 < r ^ 2 :=
      pow_lt_pow_left₀ hzB (norm_nonneg _) two_ne_zero
    have : ‖x'‖ ^ 2 < r ^ 2 := by nlinarith [sq_nonneg (u x')]
    nlinarith [norm_nonneg x']
  have hcyl_ball : openCylinder (1 / 2) (1 / 2) ⊆
      ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := by
    intro z hz
    have hz' : graphSplitCLE n (projInit n z, z (Fin.last n)) ∈ openCylinder (1 / 2) (1 / 2) := by
      rwa [graphSplitCLE_projInit_last]
    rw [graphSplitCLE_mem_openCylinder_iff, mem_ball_zero_iff, mem_Ioo] at hz'
    rw [mem_ball_zero_iff]
    have hsq := norm_sq_eq_projInit_add_last z
    have h1 : ‖z‖ ^ 2 < 1 ^ 2 := by
      nlinarith [hz'.1, hz'.2.1, hz'.2.2, norm_nonneg (projInit n z)]
    nlinarith [norm_nonneg z]
  have hG_r_int : IntegrableOn (fun z ↦ (⟪z, ν⟫ - c_shift) ^ 2)
      ((fun x' ↦ graphSplitCLE n (x', u x')) '' A_r) μHE[n] := by
    have hsub_G : (fun x' ↦ graphSplitCLE n (x', u x')) '' A_r ⊆ G :=
      image_mono inter_subset_left
    have hG_fin : μHE[n] G < (∞ : ℝ≥0∞) :=
      lt_of_le_of_lt (measure_mono (hG_sub.trans (inter_subset_inter_right _ hcyl_ball)))
        (lt_of_le_of_lt (reducedBoundary_inter_ball_le_mul_pow hs 0 one_pos) ENNReal.ofReal_lt_top)
    have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ (⟪z, ν⟫ - c_shift) ^ 2) :=
      ((continuous_id.inner continuous_const).sub continuous_const).pow 2
    obtain ⟨M, hM⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1).exists_bound_of_continuousOn
        hcont.continuousOn
    refine Integrable.mono'
      (integrableOn_const (C := max M 0) (lt_of_le_of_lt (measure_mono hsub_G) hG_fin).ne)
      hcont.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem (measurableSet_graphSplitCLE_image hu_lip.continuous hA_r_meas)]
      with z hz
    exact (hM z (ball_subset_closedBall (hcyl_ball (hG_sub (hsub_G hz)).2))).trans (le_max_left _ _)
  have hmono1 := setIntegral_mono_set hG_r_int (Eventually.of_forall fun _ ↦ sq_nonneg _)
    (Eventually.of_forall himg_sub)
  rw [integral_graphSplitCLE_image hu_lip hA_r_meas] at hmono1
  have hcont_v : Continuous (fun x' ↦ (v x' - a - ⟪p, x'⟫) ^ 2) :=
    (((continuous_const.mul (hu_lip.continuous.sub continuous_const)).sub continuous_const).sub
      (continuous_const.inner continuous_id)).pow 2
  have hv_sq_int : IntegrableOn (fun x' ↦ (v x' - a - ⟪p, x'⟫) ^ 2)
      (ball (0 : EuclideanSpace ℝ (Fin n)) r) volume :=
    (hcont_v.continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) r)).mono_set ball_subset_closedBall
  have hpt_bd (x' : EuclideanSpace ℝ (Fin n)) :
      Real.sqrt (1 + ‖fderiv ℝ u x'‖ ^ 2) * (⟪graphSplitCLE n (x', u x'), ν⟫ - c_shift) ^ 2 ≤
        (2 * E) * (v x' - a - ⟪p, x'⟫) ^ 2 := by
    have hinner : ⟪graphSplitCLE n (x', u x'), ν⟫ - c_shift =
        denom⁻¹ * (sE * (v x' - a - ⟪p, x'⟫)) := by
      dsimp only [ν, c_shift]
      rw [real_inner_smul_right, inner_graphSplitCLE_neg_one, projInit_graphSplitCLE,
        graphSplitCLE_last]
      dsimp only [q, v]
      rw [real_inner_smul_right, real_inner_comm p x']
      field_simp [hsE_pos.ne']; ring
    rw [hinner, mul_pow, mul_pow, Real.sq_sqrt hE.le]
    have hinv_le : (denom⁻¹) ^ 2 ≤ 1 := by
      have h1 : denom⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hdenom_ge1
      nlinarith [inv_nonneg.mpr hdenom_pos.le]
    have hjac_le : Real.sqrt (1 + ‖fderiv ℝ u x'‖ ^ 2) ≤ 2 := by
      have hfd : ‖fderiv ℝ u x'‖ ≤ 1 / 3 := by
        simpa using norm_fderiv_le_of_lipschitz ℝ hu_lip (x₀ := x')
      exact Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith [norm_nonneg (fderiv ℝ u x')]⟩
    calc Real.sqrt (1 + ‖fderiv ℝ u x'‖ ^ 2) *
            ((denom⁻¹) ^ 2 * (E * (v x' - a - ⟪p, x'⟫) ^ 2))
        ≤ 2 * (1 * (E * (v x' - a - ⟪p, x'⟫) ^ 2)) :=
          mul_le_mul hjac_le (mul_le_mul_of_nonneg_right hinv_le (by positivity))
            (by positivity) zero_le_two
      _ = (2 * E) * (v x' - a - ⟪p, x'⟫) ^ 2 := by ring
  have hint_lhs : IntegrableOn (fun x' ↦ Real.sqrt (1 + ‖fderiv ℝ u x'‖ ^ 2) *
      (⟪graphSplitCLE n (x', u x'), ν⟫ - c_shift) ^ 2) A_r volume := by
    have hc1 : Continuous (fun x' ↦ (⟪graphSplitCLE n (x', u x'), ν⟫ - c_shift) ^ 2) :=
      ((((graphSplitCLE n).continuous.comp (continuous_id.prodMk hu_lip.continuous)).inner
        continuous_const).sub continuous_const).pow 2
    have haesm : AEStronglyMeasurable (fun x' ↦ Real.sqrt (1 + ‖fderiv ℝ u x'‖ ^ 2) *
        (⟪graphSplitCLE n (x', u x'), ν⟫ - c_shift) ^ 2) (volume.restrict A_r) :=
      (Real.continuous_sqrt.comp_aestronglyMeasurable
        (aestronglyMeasurable_const.add
          ((measurable_fderiv ℝ u).aestronglyMeasurable.restrict.norm.pow 2))).mul
        hc1.aestronglyMeasurable.restrict
    refine Integrable.mono' ((hv_sq_int.mono_set inter_subset_right).const_mul (2 * E)) haesm
      (Eventually.of_forall fun x' ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))]
    exact hpt_bd x'
  calc ∫ z in R_r ∩ G, (⟪z, ν⟫ - c_shift) ^ 2 ∂μHE[n]
      ≤ ∫ x' in A_r, Real.sqrt (1 + ‖fderiv ℝ u x'‖ ^ 2) *
          (⟪graphSplitCLE n (x', u x'), ν⟫ - c_shift) ^ 2 := hmono1
    _ ≤ ∫ x' in A_r, (2 * E) * (v x' - a - ⟪p, x'⟫) ^ 2 :=
        setIntegral_mono_on hint_lhs ((hv_sq_int.mono_set inter_subset_right).const_mul (2 * E))
          hA_r_meas fun x' _ ↦ hpt_bd x'
    _ = 2 * E * ∫ x' in A_r, (v x' - a - ⟪p, x'⟫) ^ 2 := integral_const_mul _ _
    _ ≤ 2 * E * ∫ x' in ball (0 : EuclideanSpace ℝ (Fin n)) r, (v x' - a - ⟪p, x'⟫) ^ 2 :=
        mul_le_mul_of_nonneg_left (setIntegral_mono_set hv_sq_int
          (Eventually.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall inter_subset_right))
          (by positivity)

/-- Bad-set part of the tilted Caccioppoli estimate. -/
private lemma caccioppoli_tilted_bad_le {n : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hs : IsPerimeterMinimizerOn (⊤ : Opens _) s)
    {r E C₁ h c₀ a : ℝ} (hr : 0 < r) (hr12 : r ≤ 1 / 12) (hE : 0 < E) (hC₁ : 0 < C₁)
    (hh_nn : 0 ≤ h) {p : EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_cont : Continuous u)
    (hheight : ∀ z ∈ perimeterSupport (⊤ : Opens _) s ∩ ball 0 1, |z (Fin.last n)| ≤ h)
    (hc₀_le : |c₀| ≤ h)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA_meas : MeasurableSet A)
    (hB_bad_le : μHE[n] ((reducedBoundary volume (⊤ : Opens _) s ∩ openCylinder (1 / 2) (1 / 2)) \
      ((fun x' ↦ graphSplitCLE n (x', u x')) '' A)) ≤ ENNReal.ofReal (C₁ * E)) :
    let sE : ℝ := Real.sqrt E
    let denom : ℝ := Real.sqrt (1 + ‖sE • p‖ ^ 2)
    let ν : EuclideanSpace ℝ (Fin (n + 1)) := denom⁻¹ • graphSplitCLE n (-(sE • p), 1)
    let c_shift : ℝ := denom⁻¹ * (c₀ + sE * a)
    ∫ z in (reducedBoundary volume (⊤ : Opens _) s ∩ ball 0 r) \
        ((fun x' ↦ graphSplitCLE n (x', u x')) '' A),
        (⟪z, ν⟫ - c_shift) ^ 2 ∂μHE[n] ≤
      E * (C₁ * (2 * h + sE * (|a| + ‖p‖ * r)) ^ 2) := by
  set sE : ℝ := Real.sqrt E
  have hsE_pos : 0 < sE := Real.sqrt_pos.mpr hE
  set q : EuclideanSpace ℝ (Fin n) := sE • p
  set denom : ℝ := Real.sqrt (1 + ‖q‖ ^ 2)
  have hdenom_ge1 : 1 ≤ denom := Real.one_le_sqrt.mpr (by linarith [sq_nonneg ‖q‖])
  have hdenom_pos : 0 < denom := by linarith
  set ν : EuclideanSpace ℝ (Fin (n + 1)) := denom⁻¹ • graphSplitCLE n (-q, 1)
  set c_shift : ℝ := denom⁻¹ * (c₀ + sE * a)
  set R_r := reducedBoundary volume (⊤ : Opens _) s ∩ ball 0 r
  set G := (fun x' ↦ graphSplitCLE n (x', u x')) '' A
  have hR_r_meas : MeasurableSet R_r :=
    measurableSet_reducedBoundary_measurability.inter measurableSet_ball
  have hG_meas : MeasurableSet G := measurableSet_graphSplitCLE_image hu_cont hA_meas
  have hR_r_fin : μHE[n] R_r < (∞ : ℝ≥0∞) :=
    lt_of_le_of_lt (reducedBoundary_inter_ball_le_mul_pow hs 0 hr) ENNReal.ofReal_lt_top
  have hball_cyl : ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r ⊆ openCylinder (1 / 2) (1 / 2) := by
    intro z hz
    rw [mem_ball_zero_iff] at hz
    have hsq := norm_sq_eq_projInit_add_last z
    have hlt : ‖z‖ ^ 2 < r ^ 2 := pow_lt_pow_left₀ hz (norm_nonneg _) two_ne_zero
    rw [← graphSplitCLE_projInit_last z, graphSplitCLE_mem_openCylinder_iff, mem_ball_zero_iff,
      mem_Ioo]
    have h1 : ‖projInit n z‖ < r := by
      have : ‖projInit n z‖ ^ 2 < r ^ 2 := by nlinarith [sq_nonneg (z (Fin.last n))]
      nlinarith [norm_nonneg (projInit n z)]
    have h2 : |z (Fin.last n)| < r := by
      have : (z (Fin.last n)) ^ 2 < r ^ 2 := by nlinarith [sq_nonneg ‖projInit n z‖]
      rw [← sq_abs] at this
      nlinarith [abs_nonneg (z (Fin.last n))]
    exact ⟨by linarith, by linarith [(abs_lt.mp h2).1], by linarith [(abs_lt.mp h2).2]⟩
  have hsub_bad : R_r \ G ⊆
      (reducedBoundary volume (⊤ : Opens _) s ∩ openCylinder (1 / 2) (1 / 2)) \ G :=
    sdiff_subset_sdiff_left (inter_subset_inter_right _ hball_cyl)
  have hmeas_le : (μHE[n] (R_r \ G)).toReal ≤ C₁ * E :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono hsub_bad).trans hB_bad_le)).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  set M_b : ℝ := 2 * h + sE * (|a| + ‖p‖ * r)
  have hM_b_nn : 0 ≤ M_b := by positivity
  have hpt_bd : ∀ z ∈ R_r \ G, (⟪z, ν⟫ - c_shift) ^ 2 ≤ M_b ^ 2 := by
    intro z hz
    have hinner : ⟪z, ν⟫ - c_shift =
        denom⁻¹ * (z (Fin.last n) - c₀ - sE * (a + ⟪p, projInit n z⟫)) := by
      dsimp only [ν, c_shift]
      rw [real_inner_smul_right, inner_graphSplitCLE_neg_one]
      dsimp only [q]
      rw [real_inner_smul_right, real_inner_comm p (projInit n z)]
      ring
    rw [hinner]
    have hzn : |z (Fin.last n)| ≤ h :=
      hheight z ⟨reducedBoundary_subset_perimeterSupport hz.1.1,
        ball_subset_ball (by linarith) hz.1.2⟩
    have hz_proj : ‖projInit n z‖ ≤ r := by
      have hzB : ‖z‖ < r := mem_ball_zero_iff.mp hz.1.2
      have hsq := norm_sq_eq_projInit_add_last z
      have hlt : ‖z‖ ^ 2 < r ^ 2 := pow_lt_pow_left₀ hzB (norm_nonneg _) two_ne_zero
      have : ‖projInit n z‖ ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg (z (Fin.last n))]
      nlinarith [norm_nonneg (projInit n z)]
    have habs : |z (Fin.last n) - c₀ - sE * (a + ⟪p, projInit n z⟫)| ≤ M_b := by
      have h1 : |z (Fin.last n) - c₀| ≤ 2 * h := by
        calc |z (Fin.last n) - c₀|
            ≤ |z (Fin.last n)| + |c₀| := abs_sub _ _
          _ ≤ h + h := add_le_add hzn hc₀_le
          _ = 2 * h := by ring
      have h2 : |a + ⟪p, projInit n z⟫| ≤ |a| + ‖p‖ * r := by
        calc |a + ⟪p, projInit n z⟫|
            ≤ |a| + |⟪p, projInit n z⟫| := abs_add_le _ _
          _ ≤ |a| + ‖p‖ * ‖projInit n z‖ :=
              add_le_add le_rfl (abs_real_inner_le_norm _ _)
          _ ≤ |a| + ‖p‖ * r :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left hz_proj (norm_nonneg _))
      calc |z (Fin.last n) - c₀ - sE * (a + ⟪p, projInit n z⟫)|
          ≤ |z (Fin.last n) - c₀| + |sE * (a + ⟪p, projInit n z⟫)| := abs_sub _ _
        _ = |z (Fin.last n) - c₀| + sE * |a + ⟪p, projInit n z⟫| := by
            rw [abs_mul, abs_of_nonneg hsE_pos.le]
        _ ≤ 2 * h + sE * (|a| + ‖p‖ * r) :=
            add_le_add h1 (mul_le_mul_of_nonneg_left h2 hsE_pos.le)
    have hinv_le : denom⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hdenom_ge1
    have hprod : |denom⁻¹ * (z (Fin.last n) - c₀ - sE * (a + ⟪p, projInit n z⟫))| ≤ M_b := by
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hdenom_pos.le)]
      exact (mul_le_mul hinv_le habs (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hprod 2
  have hf_int : IntegrableOn (fun z ↦ (⟪z, ν⟫ - c_shift) ^ 2) (R_r \ G) μHE[n] := by
    have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ (⟪z, ν⟫ - c_shift) ^ 2) :=
      ((continuous_id.inner continuous_const).sub continuous_const).pow 2
    refine Integrable.mono'
      (integrableOn_const (C := M_b ^ 2) (lt_of_le_of_lt (measure_mono sdiff_subset) hR_r_fin).ne)
      hcont.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem (hR_r_meas.diff hG_meas)] with z hz
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpt_bd z hz
  calc ∫ z in R_r \ G, (⟪z, ν⟫ - c_shift) ^ 2 ∂μHE[n]
      ≤ ∫ _ in R_r \ G, M_b ^ 2 ∂μHE[n] :=
        setIntegral_mono_on hf_int
          (integrableOn_const (lt_of_le_of_lt (measure_mono sdiff_subset) hR_r_fin).ne)
          (hR_r_meas.diff hG_meas) hpt_bd
    _ = M_b ^ 2 * (μHE[n] (R_r \ G)).toReal := by
        rw [setIntegral_const, smul_eq_mul, measureReal_def, mul_comm]
    _ ≤ M_b ^ 2 * (C₁ * E) := mul_le_mul_of_nonneg_left hmeas_le (sq_nonneg _)
    _ = E * (C₁ * M_b ^ 2) := by ring

/-- Tilted Caccioppoli bound on `∂*s ∩ ball 0 r` (`r ≤ 1 / 12`) using a Lipschitz graph
approximation `u` over `A ⊆ ball 0 (1/2)`, splitting into good graph points and the bad set. -/
theorem caccioppoli_tilted_step {n : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hs : IsPerimeterMinimizerOn (⊤ : Opens _) s)
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ perimeterSupport (⊤ : Opens _) s)
    {C_cac e₁ r E C₁ h c₀ a : ℝ} (hC_cac : 0 < C_cac)
    (hr : 0 < r) (hr12 : r ≤ 1 / 12) (hE : 0 < E) (hC₁ : 0 < C₁) (hh_nn : 0 ≤ h)
    {p : EuclideanSpace ℝ (Fin n)}
    (hcac : ∀ {s' : Set (EuclideanSpace ℝ (Fin (n + 1)))} {r' : ℝ}, 0 < r' →
      IsPerimeterMinimizerOn (⊤ : Opens _) s' →
      (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ perimeterSupport (⊤ : Opens _) s' →
      tiltExcess s' 0 (2 * r') (eLast n) ≤ e₁ →
      ∀ c : ℝ, tiltExcess s' 0 ((3 / 8) * r') (eLast n) ≤
        C_cac * r' ^ (-(n + 2 : ℤ)) *
          ∫ z in reducedBoundary volume (⊤ : Opens _) s' ∩ ball 0 r',
            ((z - 0) (Fin.last n) - c) ^ 2 ∂μHE[n])
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_lip : LipschitzWith (1 / 3 : ℝ≥0) u)
    (hheight : ∀ z ∈ perimeterSupport (⊤ : Opens _) s ∩ ball 0 1, |z (Fin.last n)| ≤ h)
    (hc₀_le : |c₀| ≤ h)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA_meas : MeasurableSet A)
    (hG_sub : (fun x' ↦ graphSplitCLE n (x', u x')) '' A ⊆
      reducedBoundary volume (⊤ : Opens _) s ∩ openCylinder (1 / 2) (1 / 2))
    (hB_bad_le : μHE[n] ((reducedBoundary volume (⊤ : Opens _) s ∩ openCylinder (1 / 2) (1 / 2)) \
      ((fun x' ↦ graphSplitCLE n (x', u x')) '' A)) ≤ ENNReal.ofReal (C₁ * E))
    (h_tilted_small :
      let q : EuclideanSpace ℝ (Fin n) := Real.sqrt E • p
      let ν : EuclideanSpace ℝ (Fin (n + 1)) :=
        (Real.sqrt (1 + ‖q‖ ^ 2))⁻¹ • graphSplitCLE n (-q, 1)
      tiltExcess s 0 (2 * r) ν ≤ e₁) :
    let q : EuclideanSpace ℝ (Fin n) := Real.sqrt E • p
    let ν : EuclideanSpace ℝ (Fin (n + 1)) :=
      (Real.sqrt (1 + ‖q‖ ^ 2))⁻¹ • graphSplitCLE n (-q, 1)
    let v : EuclideanSpace ℝ (Fin n) → ℝ := fun x' ↦ (Real.sqrt E)⁻¹ * (u x' - c₀)
    tiltExcess s 0 ((3 / 8) * r) ν ≤
      C_cac * r ^ (-(n + 2 : ℤ)) * E *
        (2 * (∫ x' in ball (0 : EuclideanSpace ℝ (Fin n)) r, (v x' - a - ⟪p, x'⟫) ^ 2) +
          C₁ * (2 * h + Real.sqrt E * (|a| + ‖p‖ * r)) ^ 2) := by
  set sE : ℝ := Real.sqrt E
  set q : EuclideanSpace ℝ (Fin n) := sE • p
  set denom : ℝ := Real.sqrt (1 + ‖q‖ ^ 2)
  have hdenom_pos : 0 < denom := Real.sqrt_pos.mpr (by positivity)
  set ν : EuclideanSpace ℝ (Fin (n + 1)) := denom⁻¹ • graphSplitCLE n (-q, 1)
  have hν_unit : ‖ν‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hdenom_pos.le)]
    have hnorm : ‖graphSplitCLE n (-q, 1)‖ = denom := by
      have hsq : ‖graphSplitCLE n (-q, 1)‖ ^ 2 = 1 + ‖q‖ ^ 2 := by
        rw [norm_sq_eq_projInit_add_last, projInit_graphSplitCLE, graphSplitCLE_last,
          norm_neg, one_pow]; ring
      rw [← Real.sqrt_sq (norm_nonneg _), hsq]
    rw [hnorm, inv_mul_cancel₀ hdenom_pos.ne']
  obtain ⟨Q, hQ⟩ := exists_linearIsometryEquiv_map_unit (norm_eLast n) hν_unit
  set s' : Set (EuclideanSpace ℝ (Fin (n + 1))) := Q ⁻¹' s
  have hs'_min : IsPerimeterMinimizerOn (⊤ : Opens _) s' := by
    have h1 := hs.preimage_lie Q Q.measurePreserving
    have hΩ : (⟨Q ⁻¹' ((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) : Set _),
        (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))).isOpen.preimage Q.continuous⟩ :
        Opens (EuclideanSpace ℝ (Fin (n + 1)))) = ⊤ := by ext x; simp
    rwa [hΩ] at h1
  have h0' : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ perimeterSupport (⊤ : Opens _) s' := by
    rw [mem_perimeterSupport_preimage_lie Q Q.measurePreserving, map_zero]; exact h0
  have heq_ex (R : ℝ) : tiltExcess s' 0 R (eLast n) = tiltExcess s 0 R ν := by
    have h1 := tiltExcess_preimage_lie Q s 0 R ν
    rw [map_zero] at h1
    have hsymm : Q.symm ν = eLast n := by rw [← hQ, Q.symm_apply_apply]
    rwa [hsymm] at h1
  set c_shift : ℝ := denom⁻¹ * (c₀ + sE * a)
  have hcac_s' := hcac hr hs'_min h0' (by rw [heq_ex]; exact h_tilted_small) c_shift
  rw [heq_ex] at hcac_s'
  have hmp_Q : MeasurePreserving Q μHE[n] μHE[n] := measurePreserving_hausdorff_lie n Q
  have hpre_ball : Q ⁻¹' (reducedBoundary volume (⊤ : Opens _) s ∩ ball 0 r) =
      reducedBoundary volume (⊤ : Opens _) s' ∩ ball 0 r := by
    ext w
    simp only [mem_preimage, mem_inter_iff, mem_ball, dist_zero_right, Q.norm_map]
    have hmem : w ∈ reducedBoundary volume (⊤ : Opens _) s' ↔
        Q w ∈ reducedBoundary volume (⊤ : Opens _) s :=
      mem_reducedBoundary_preimage_lie Q Q.measurePreserving (Ω := (⊤ : Opens _)) (s := s) (x := w)
    exact hmem.symm.and Iff.rfl
  have hchg : ∫ w in reducedBoundary volume (⊤ : Opens _) s' ∩ ball 0 r,
      ((w - 0) (Fin.last n) - c_shift) ^ 2 ∂μHE[n] =
      ∫ z in reducedBoundary volume (⊤ : Opens _) s ∩ ball 0 r,
        (⟪z, ν⟫ - c_shift) ^ 2 ∂μHE[n] := by
    rw [← hmp_Q.setIntegral_preimage_emb Q.toHomeomorph.measurableEmbedding _
      (reducedBoundary volume (⊤ : Opens _) s ∩ ball 0 r), hpre_ball]
    refine setIntegral_congr_fun
      (measurableSet_reducedBoundary_measurability.inter measurableSet_ball) fun w _ ↦ ?_
    rw [sub_zero, ← inner_eLast_right w, ← hQ, Q.inner_map_map]
  rw [hchg] at hcac_s'
  set R_r := reducedBoundary volume (⊤ : Opens _) s ∩ ball 0 r
  set G := (fun x' ↦ graphSplitCLE n (x', u x')) '' A
  have hR_r_meas : MeasurableSet R_r :=
    measurableSet_reducedBoundary_measurability.inter measurableSet_ball
  have hG_meas : MeasurableSet G := measurableSet_graphSplitCLE_image hu_lip.continuous hA_meas
  have hR_r_fin : μHE[n] R_r < (∞ : ℝ≥0∞) :=
    lt_of_le_of_lt (reducedBoundary_inter_ball_le_mul_pow hs 0 hr) ENNReal.ofReal_lt_top
  have hf_int : IntegrableOn (fun z ↦ (⟪z, ν⟫ - c_shift) ^ 2) R_r μHE[n] := by
    have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ (⟪z, ν⟫ - c_shift) ^ 2) :=
      ((continuous_id.inner continuous_const).sub continuous_const).pow 2
    obtain ⟨M, hM⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) r).exists_bound_of_continuousOn
        hcont.continuousOn
    refine Integrable.mono' (integrableOn_const (C := max M 0) hR_r_fin.ne)
      hcont.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem hR_r_meas] with z hz
    exact (hM z (ball_subset_closedBall hz.2)).trans (le_max_left _ _)
  have hsplit_int : ∫ z in R_r, (⟪z, ν⟫ - c_shift) ^ 2 ∂μHE[n] =
      (∫ z in R_r ∩ G, (⟪z, ν⟫ - c_shift) ^ 2 ∂μHE[n]) +
        ∫ z in R_r \ G, (⟪z, ν⟫ - c_shift) ^ 2 ∂μHE[n] := by
    have h1 := setIntegral_union (disjoint_sdiff_self_right.mono_left inter_subset_right)
      (hR_r_meas.diff hG_meas) (hf_int.mono_set inter_subset_left) (hf_int.mono_set sdiff_subset)
    rwa [Set.inter_union_sdiff] at h1
  have hgood := caccioppoli_tilted_good_le hs hr hE (p := p) (c₀ := c₀) (a := a) hu_lip hA_meas
    hG_sub
  have hbad := caccioppoli_tilted_bad_le hs hr hr12 hE hC₁ hh_nn (p := p) (c₀ := c₀) (a := a)
    hu_lip.continuous hheight hc₀_le hA_meas hB_bad_le
  set v : EuclideanSpace ℝ (Fin n) → ℝ := fun x' ↦ sE⁻¹ * (u x' - c₀)
  refine hcac_s'.trans ?_
  rw [hsplit_int]
  have hsum_le : (∫ z in R_r ∩ G, (⟪z, ν⟫ - c_shift) ^ 2 ∂μHE[n]) +
      ∫ z in R_r \ G, (⟪z, ν⟫ - c_shift) ^ 2 ∂μHE[n] ≤
      E * (2 * (∫ x' in ball (0 : EuclideanSpace ℝ (Fin n)) r, (v x' - a - ⟪p, x'⟫) ^ 2) +
        C₁ * (2 * h + sE * (|a| + ‖p‖ * r)) ^ 2) := by
    linarith
  calc C_cac * r ^ (-(n + 2 : ℤ)) *
          ((∫ z in R_r ∩ G, (⟪z, ν⟫ - c_shift) ^ 2 ∂μHE[n]) +
            ∫ z in R_r \ G, (⟪z, ν⟫ - c_shift) ^ 2 ∂μHE[n])
      ≤ C_cac * r ^ (-(n + 2 : ℤ)) *
          (E * (2 * (∫ x' in ball (0 : EuclideanSpace ℝ (Fin n)) r, (v x' - a - ⟪p, x'⟫) ^ 2) +
            C₁ * (2 * h + sE * (|a| + ‖p‖ * r)) ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = C_cac * r ^ (-(n + 2 : ℤ)) * E *
          (2 * (∫ x' in ball (0 : EuclideanSpace ℝ (Fin n)) r, (v x' - a - ⟪p, x'⟫) ^ 2) +
            C₁ * (2 * h + sE * (|a| + ‖p‖ * r)) ^ 2) := by ring

end BlowupHelpers

end TauCeti
