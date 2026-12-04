module

public import PaperLib.Geometry.Sphere.SphericalRearrangement

import PaperLib.Geometry.Sphere.CapMeasure

/-!
# Witnesses for the Baernstein–Taylor Spherical Riesz Rearrangement Inequality

Concrete positive equality and strict-inequality witnesses on the circle
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1` for the Baernstein–Taylor spherical cap
convolution inequality (`Metric.integral_uniformSphereMeasure_closedSphericalCap_inter_le`).

## Main declarations

* `Metric.exists_pos_eq_spherical_riesz_euclideanFinTwo`: antipodal opposite closed hemisphere
  witness achieving positive exact equality in the single-set spherical cap convolution inequality.
* `Metric.exists_strict_lt_spherical_riesz_euclideanFinTwo`: two-antipodal-cap union witness
  achieving strict positive inequality against its equimeasurable single closed spherical cap.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace

namespace Metric

section Witnesses

private lemma inner_pos_of_mem_closedCap_four_fifths {u v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1}
    (e₀ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hu : u ∈ closedSphericalCap (e₀ : EuclideanSpace ℝ (Fin 2)) (4 / 5))
    (hv : v ∈ closedSphericalCap (e₀ : EuclideanSpace ℝ (Fin 2)) (4 / 5)) :
    (0 : ℝ) < ⟪(v : EuclideanSpace ℝ (Fin 2)), (u : EuclideanSpace ℝ (Fin 2))⟫_ℝ := by
  have hdu : dist (u : EuclideanSpace ℝ (Fin 2)) (e₀ : EuclideanSpace ℝ (Fin 2)) ^ 2 ≤ 2 / 5 := by
    rw [← Subtype.dist_eq, dist_sq_unitSphere_eq u e₀]; linarith [mem_closedSphericalCap.mp hu]
  have hdv : dist (v : EuclideanSpace ℝ (Fin 2)) (e₀ : EuclideanSpace ℝ (Fin 2)) ^ 2 ≤ 2 / 5 := by
    rw [← Subtype.dist_eq, dist_sq_unitSphere_eq v e₀]; linarith [mem_closedSphericalCap.mp hv]
  have htri : dist (v : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 2)) ≤
      2 * Real.sqrt (2 / 5) := by
    have h := dist_triangle (v : EuclideanSpace ℝ (Fin 2)) (e₀ : EuclideanSpace ℝ (Fin 2))
      (u : EuclideanSpace ℝ (Fin 2))
    rw [dist_comm (e₀ : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 2))] at h
    linarith [Real.le_sqrt_of_sq_le hdu, Real.le_sqrt_of_sq_le hdv]
  have hsq : dist (v : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 2)) ^ 2 ≤ 8 / 5 := by
    have h4 : (2 * Real.sqrt (2 / 5)) ^ 2 = 8 / 5 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [dist_nonneg (x := (v : EuclideanSpace ℝ (Fin 2)))
      (y := (u : EuclideanSpace ℝ (Fin 2)))]
  rw [inner_unitSphere_eq_of_dist v u, Subtype.dist_eq]
  linarith

private lemma uniformSphereMeasure_openSphericalCap_pos_euclideanFinTwo
    (a : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) {r : ℝ} (hr : r < 1) :
    0 < TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))
      (openSphericalCap (a : EuclideanSpace ℝ (Fin 2)) r) := by
  let μ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))
  have hopen : IsOpen (openSphericalCap (a : EuclideanSpace ℝ (Fin 2)) r) :=
    isOpen_openSphericalCap (a : EuclideanSpace ℝ (Fin 2)) r
  have ha : a ∈ openSphericalCap (a : EuclideanSpace ℝ (Fin 2)) r :=
    mem_openSphericalCap.mpr (by
      rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere a]; linarith)
  by_contra hle
  have h0 : μ (openSphericalCap (a : EuclideanSpace ℝ (Fin 2)) r) = 0 :=
    nonpos_iff_eq_zero.mp (not_lt.mp hle)
  have hsub := Measure.subset_compl_support_of_isOpen hopen h0 ha
  rw [TauCeti.Probability.support_uniformSphereMeasure] at hsub
  exact hsub (mem_univ a)

private lemma integrableOn_cap_inter_euclideanFinTwo
    (S T : Set (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) (hT : MeasurableSet T) :
    IntegrableOn
      (fun u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))).real
          (closedSphericalCap (u : EuclideanSpace ℝ (Fin 2)) 0 ∩ T))
      S (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) := by
  let μ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))
  refine (Integrable.of_bound
    (measurable_uniformSphereMeasure_real_closedSphericalCap_inter hT 0).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun u ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact (measureReal_mono (subset_univ _) (measure_ne_top μ univ)).trans_eq
        probReal_univ)).integrableOn

/-- **Positive nontrivial equality witness on `S¹ ⊆ EuclideanSpace ℝ (Fin 2)`**: the opposite
closed hemisphere `T = closedSphericalCap (-e₀) 0` differs from `closedSphericalCap e₀ 0`, has the
same uniform sphere measure `1 / 2`, and achieves exact positive equality in the single-set
Baernstein–Taylor cap convolution inequality at threshold `c = 0`. -/
theorem exists_pos_eq_spherical_riesz_euclideanFinTwo :
    let e₀ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      ⟨EuclideanSpace.single 0 1, by simp⟩
    let T : Set (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      closedSphericalCap (-(e₀ : EuclideanSpace ℝ (Fin 2))) 0
    let μ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))
    T ≠ closedSphericalCap (e₀ : EuclideanSpace ℝ (Fin 2)) 0 ∧
      μ (closedSphericalCap (e₀ : EuclideanSpace ℝ (Fin 2)) 0) = μ T ∧
      0 < (∫ u in T, μ.real (closedSphericalCap (u : EuclideanSpace ℝ (Fin 2)) 0 ∩ T) ∂μ) ∧
      (∫ u in T, μ.real (closedSphericalCap (u : EuclideanSpace ℝ (Fin 2)) 0 ∩ T) ∂μ) =
        ∫ u in closedSphericalCap (e₀ : EuclideanSpace ℝ (Fin 2)) 0,
          μ.real (closedSphericalCap (u : EuclideanSpace ℝ (Fin 2)) 0 ∩
            closedSphericalCap (e₀ : EuclideanSpace ℝ (Fin 2)) 0) ∂μ := by
  intro e₀ T μ
  have hne : T ≠ closedSphericalCap (e₀ : EuclideanSpace ℝ (Fin 2)) 0 := by
    intro heq
    have hmem : e₀ ∈ closedSphericalCap (e₀ : EuclideanSpace ℝ (Fin 2)) 0 := by
      rw [mem_closedSphericalCap, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere e₀]; norm_num
    rw [← heq, mem_closedSphericalCap, inner_neg_right, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere e₀] at hmem
    norm_num at hmem
  have hC0 : closedSphericalCap (e₀ : EuclideanSpace ℝ (Fin 2)) 0 =
      closedHemisphere (e₀ : EuclideanSpace ℝ (Fin 2)) := by
    ext x; simp [mem_closedSphericalCap, mem_closedHemisphere]
  have hT0 : T = closedHemisphere (-(e₀ : EuclideanSpace ℝ (Fin 2))) := by
    ext x; simp [T, mem_closedSphericalCap, mem_closedHemisphere]
  have hne0 : (e₀ : EuclideanSpace ℝ (Fin 2)) ≠ 0 := ne_zero_of_mem_sphere one_ne_zero e₀
  have hmeas_eq : μ (closedSphericalCap (e₀ : EuclideanSpace ℝ (Fin 2)) 0) = μ T := by
    rw [hC0, hT0, TauCeti.Probability.uniformSphereMeasure_closedHemisphere
        (by rw [finrank_euclideanSpace_fin]) hne0,
      TauCeti.Probability.uniformSphereMeasure_closedHemisphere
        (by rw [finrank_euclideanSpace_fin]) (neg_ne_zero.mpr hne0)]
  let negIso : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearIsometryEquiv.neg ℝ
  let σ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ᵢ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    negIso.sphereIsometryEquiv 1
  have hσ_mp : MeasurePreserving σ μ μ := by
    refine ⟨σ.continuous.measurable, ?_⟩
    have hfun : (σ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 →
        sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) =
        Subtype.map negIso (fun x hx ↦ by simpa [negIso] using hx) :=
      funext fun x ↦ Subtype.ext (negIso.coe_sphereIsometryEquiv_apply 1 x)
    rw [hfun]; exact negIso.map_uniformSphereMeasure
  have hσ_apply : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (σ x : EuclideanSpace ℝ (Fin 2)) = -(x : EuclideanSpace ℝ (Fin 2)) := fun x ↦ by
    rw [negIso.coe_sphereIsometryEquiv_apply]; rfl
  have hσ_pre : σ ⁻¹' T = closedSphericalCap (e₀ : EuclideanSpace ℝ (Fin 2)) 0 := by
    ext x
    simp only [mem_preimage, T, mem_closedSphericalCap, hσ_apply, inner_neg_left, inner_neg_right,
      neg_neg]
  have hσ_cap_eq : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      σ ⁻¹' (closedSphericalCap (σ u : EuclideanSpace ℝ (Fin 2)) 0 ∩ T) =
        closedSphericalCap (u : EuclideanSpace ℝ (Fin 2)) 0 ∩
          closedSphericalCap (e₀ : EuclideanSpace ℝ (Fin 2)) 0 := fun u ↦ by
    ext v
    simp only [mem_preimage, mem_inter_iff, mem_closedSphericalCap, hσ_apply, inner_neg_left,
      inner_neg_right, neg_neg, T]
  have heq_int : (∫ u in T, μ.real (closedSphericalCap (u : EuclideanSpace ℝ (Fin 2)) 0 ∩ T) ∂μ) =
      ∫ u in closedSphericalCap (e₀ : EuclideanSpace ℝ (Fin 2)) 0,
        μ.real (closedSphericalCap (u : EuclideanSpace ℝ (Fin 2)) 0 ∩
          closedSphericalCap (e₀ : EuclideanSpace ℝ (Fin 2)) 0) ∂μ := by
    rw [← hσ_mp.setIntegral_preimage_emb σ.toHomeomorph.measurableEmbedding
      (fun u ↦ μ.real (closedSphericalCap (u : EuclideanSpace ℝ (Fin 2)) 0 ∩ T)) T, hσ_pre]
    refine setIntegral_congr_fun
      (isClosed_closedSphericalCap (e₀ : EuclideanSpace ℝ (Fin 2)) 0).measurableSet fun u _ ↦ ?_
    rw [measureReal_def, measureReal_def, ← hσ_cap_eq u,
      hσ_mp.measure_preimage
        ((isClosed_closedSphericalCap (σ u : EuclideanSpace ℝ (Fin 2)) 0).measurableSet.inter
          (isClosed_closedSphericalCap
            (-(e₀ : EuclideanSpace ℝ (Fin 2))) 0).measurableSet).nullMeasurableSet]
  let U : Set (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    openSphericalCap (e₀ : EuclideanSpace ℝ (Fin 2)) (4 / 5)
  have hU_pos : 0 < μ.real U := by
    have hp := uniformSphereMeasure_openSphericalCap_pos_euclideanFinTwo e₀
      (by norm_num : (4 : ℝ) / 5 < 1)
    rw [measureReal_def]; exact ENNReal.toReal_pos hp.ne' (measure_ne_top μ U)
  have hU_sub : U ⊆ closedSphericalCap (e₀ : EuclideanSpace ℝ (Fin 2)) 0 := fun x hx ↦
    mem_closedSphericalCap.mpr (by linarith [mem_openSphericalCap.mp hx])
  have hU_sub_four : U ⊆ closedSphericalCap (e₀ : EuclideanSpace ℝ (Fin 2)) (4 / 5) :=
    openSphericalCap_subset_closedSphericalCap (e₀ : EuclideanSpace ℝ (Fin 2)) (4 / 5)
  have hint_pos : 0 < ∫ u in closedSphericalCap (e₀ : EuclideanSpace ℝ (Fin 2)) 0,
      μ.real (closedSphericalCap (u : EuclideanSpace ℝ (Fin 2)) 0 ∩
        closedSphericalCap (e₀ : EuclideanSpace ℝ (Fin 2)) 0) ∂μ := by
    have hint_fn := integrableOn_cap_inter_euclideanFinTwo
      (closedSphericalCap (e₀ : EuclideanSpace ℝ (Fin 2)) 0)
      (closedSphericalCap (e₀ : EuclideanSpace ℝ (Fin 2)) 0)
      (isClosed_closedSphericalCap (e₀ : EuclideanSpace ℝ (Fin 2)) 0).measurableSet
    have hset_ge : (∫ u in U, μ.real U ∂μ) ≤
        ∫ u in U, μ.real (closedSphericalCap (u : EuclideanSpace ℝ (Fin 2)) 0 ∩
          closedSphericalCap (e₀ : EuclideanSpace ℝ (Fin 2)) 0) ∂μ := by
      refine setIntegral_mono_on (integrableOn_const (measure_ne_top μ U))
        (hint_fn.mono_set hU_sub)
        (isOpen_openSphericalCap (e₀ : EuclideanSpace ℝ (Fin 2)) (4 / 5)).measurableSet
        fun u hu ↦ ?_
      refine measureReal_mono (fun v hv ↦ ⟨?_, hU_sub hv⟩) (measure_ne_top μ _)
      exact mem_closedSphericalCap.mpr
        (inner_pos_of_mem_closedCap_four_fifths e₀ (hU_sub_four hu) (hU_sub_four hv)).le
    have hU_le : (∫ u in U, μ.real (closedSphericalCap (u : EuclideanSpace ℝ (Fin 2)) 0 ∩
        closedSphericalCap (e₀ : EuclideanSpace ℝ (Fin 2)) 0) ∂μ) ≤
        ∫ u in closedSphericalCap (e₀ : EuclideanSpace ℝ (Fin 2)) 0,
          μ.real (closedSphericalCap (u : EuclideanSpace ℝ (Fin 2)) 0 ∩
            closedSphericalCap (e₀ : EuclideanSpace ℝ (Fin 2)) 0) ∂μ :=
      setIntegral_mono_set hint_fn (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg)
        hU_sub.eventuallySubset
    rw [setIntegral_const, smul_eq_mul] at hset_ge
    nlinarith [mul_pos hU_pos hU_pos]
  exact ⟨hne, hmeas_eq, heq_int ▸ hint_pos, heq_int⟩

/-- **Strict-inequality witness on `S¹ ⊆ EuclideanSpace ℝ (Fin 2)`**: taking
`T = closedSphericalCap e₀ (999 / 1000) ∪ closedSphericalCap (-e₀) (999 / 1000)` and an
equimeasurable closed spherical cap `closedSphericalCap e₀ t` (whose existence is guaranteed by
`exists_closedSphericalCap_uniformSphereMeasure_eq`), the single-set Baernstein–Taylor cap
convolution inequality at `c = 0` is strictly sharper on `closedSphericalCap e₀ t` than on `T`. -/
theorem exists_strict_lt_spherical_riesz_euclideanFinTwo :
    let e₀ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      ⟨EuclideanSpace.single 0 1, by simp⟩
    let r : ℝ := 999 / 1000
    let T : Set (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      closedSphericalCap (e₀ : EuclideanSpace ℝ (Fin 2)) r ∪
        closedSphericalCap (-(e₀ : EuclideanSpace ℝ (Fin 2))) r
    let μ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))
    ∃ t ∈ Icc (-1 : ℝ) 1,
      μ (closedSphericalCap (e₀ : EuclideanSpace ℝ (Fin 2)) t) = μ T ∧
      0 < (∫ u in T, μ.real (closedSphericalCap (u : EuclideanSpace ℝ (Fin 2)) 0 ∩ T) ∂μ) ∧
      (∫ u in T, μ.real (closedSphericalCap (u : EuclideanSpace ℝ (Fin 2)) 0 ∩ T) ∂μ) <
        ∫ u in closedSphericalCap (e₀ : EuclideanSpace ℝ (Fin 2)) t,
          μ.real (closedSphericalCap (u : EuclideanSpace ℝ (Fin 2)) 0 ∩
            closedSphericalCap (e₀ : EuclideanSpace ℝ (Fin 2)) t) ∂μ := by
  intro e₀ r T μ
  obtain ⟨t, ht_Icc, ht_eq⟩ := exists_closedSphericalCap_uniformSphereMeasure_eq
    (by rw [finrank_euclideanSpace_fin]) e₀ T
  refine ⟨t, ht_Icc, ht_eq, ?_⟩
  let Cpos := closedSphericalCap (e₀ : EuclideanSpace ℝ (Fin 2)) r
  let Cneg := closedSphericalCap (-(e₀ : EuclideanSpace ℝ (Fin 2))) r
  have hCpos_meas : MeasurableSet Cpos := (isClosed_closedSphericalCap _ _).measurableSet
  have hCneg_meas : MeasurableSet Cneg := (isClosed_closedSphericalCap _ _).measurableSet
  have hdisj : Disjoint Cpos Cneg := Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
    have h1 := mem_closedSphericalCap.mp hx1
    have h2 : r ≤ -⟪(x : EuclideanSpace ℝ (Fin 2)), (e₀ : EuclideanSpace ℝ (Fin 2))⟫_ℝ := by
      simpa only [inner_neg_right] using mem_closedSphericalCap.mp hx2
    linarith [show (0 : ℝ) < r by norm_num]
  have he₀_apply0 : (e₀ : EuclideanSpace ℝ (Fin 2)) 0 = 1 := by simp [e₀]
  have he₀_apply1 : (e₀ : EuclideanSpace ℝ (Fin 2)) 1 = 0 := by simp [e₀]
  have hinner_coord : ∀ x : EuclideanSpace ℝ (Fin 2),
      ⟪x, (e₀ : EuclideanSpace ℝ (Fin 2))⟫_ℝ = x 0 := fun x ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_two, he₀_apply0, he₀_apply1]
    simp
  have hnorm_coord : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (x : EuclideanSpace ℝ (Fin 2)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 2)) 1 ^ 2 = 1 := fun x ↦ by
    have hn : ‖(x : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
      rw [norm_eq_of_mem_sphere x, one_pow]
    rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs] at hn
  have hCpos_sub_45 : Cpos ⊆ closedSphericalCap (e₀ : EuclideanSpace ℝ (Fin 2)) (4 / 5) :=
    closedSphericalCap_anti (e₀ : EuclideanSpace ℝ (Fin 2)) (by norm_num : (4 : ℝ) / 5 ≤ r)
  have hpos_pos : ∀ u ∈ Cpos, ∀ v ∈ Cpos,
      (0 : ℝ) < ⟪(v : EuclideanSpace ℝ (Fin 2)), (u : EuclideanSpace ℝ (Fin 2))⟫_ℝ :=
    fun u hu v hv ↦ inner_pos_of_mem_closedCap_four_fifths e₀ (hCpos_sub_45 hu) (hCpos_sub_45 hv)
  have hneg_pos : ∀ u ∈ Cneg, ∀ v ∈ Cneg,
      (0 : ℝ) < ⟪(v : EuclideanSpace ℝ (Fin 2)), (u : EuclideanSpace ℝ (Fin 2))⟫_ℝ := by
    intro u hu v hv
    have hr45 : (4 : ℝ) / 5 ≤ r := by norm_num [r]
    have hu_coord : (u : EuclideanSpace ℝ (Fin 2)) 0 ≤ -4 / 5 := by
      have h := mem_closedSphericalCap.mp hu; rw [inner_neg_right, hinner_coord] at h
      have h' : (4 : ℝ) / 5 ≤ -(u : EuclideanSpace ℝ (Fin 2)) 0 := hr45.trans h
      linarith
    have hv_coord : (v : EuclideanSpace ℝ (Fin 2)) 0 ≤ -4 / 5 := by
      have h := mem_closedSphericalCap.mp hv; rw [inner_neg_right, hinner_coord] at h
      have h' : (4 : ℝ) / 5 ≤ -(v : EuclideanSpace ℝ (Fin 2)) 0 := hr45.trans h
      linarith
    have hu1_sq : (u : EuclideanSpace ℝ (Fin 2)) 1 ^ 2 ≤ 9 / 25 := by
      have hn := hnorm_coord u; nlinarith
    have hv1_sq : (v : EuclideanSpace ℝ (Fin 2)) 1 ^ 2 ≤ 9 / 25 := by
      have hn := hnorm_coord v; nlinarith
    have huv1 : |(u : EuclideanSpace ℝ (Fin 2)) 1 * (v : EuclideanSpace ℝ (Fin 2)) 1| ≤ 9 / 25 := by
      rw [abs_mul]
      have h1 : |(u : EuclideanSpace ℝ (Fin 2)) 1| ≤ 3 / 5 := by
        have hs : |(u : EuclideanSpace ℝ (Fin 2)) 1| ^ 2 ≤ (3 / 5) ^ 2 := by
          rw [sq_abs]; linarith
        nlinarith [abs_nonneg ((u : EuclideanSpace ℝ (Fin 2)) 1)]
      have h2 : |(v : EuclideanSpace ℝ (Fin 2)) 1| ≤ 3 / 5 := by
        have hs : |(v : EuclideanSpace ℝ (Fin 2)) 1| ^ 2 ≤ (3 / 5) ^ 2 := by
          rw [sq_abs]; linarith
        nlinarith [abs_nonneg ((v : EuclideanSpace ℝ (Fin 2)) 1)]
      exact mul_le_mul h1 h2 (abs_nonneg _) (by norm_num) |>.trans (by norm_num)
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial]
    nlinarith [(abs_le.mp huv1).1]
  have hcross_neg : ∀ u ∈ Cpos, ∀ v ∈ Cneg,
      ⟪(v : EuclideanSpace ℝ (Fin 2)), (u : EuclideanSpace ℝ (Fin 2))⟫_ℝ < 0 := by
    intro u hu v hv
    have hr45 : (4 : ℝ) / 5 ≤ r := by norm_num [r]
    have hu0 : 4 / 5 ≤ (u : EuclideanSpace ℝ (Fin 2)) 0 := by
      have h := mem_closedSphericalCap.mp hu; rw [hinner_coord] at h
      exact hr45.trans h
    have hv0 : (v : EuclideanSpace ℝ (Fin 2)) 0 ≤ -4 / 5 := by
      have h := mem_closedSphericalCap.mp hv; rw [inner_neg_right, hinner_coord] at h
      have h' : (4 : ℝ) / 5 ≤ -(v : EuclideanSpace ℝ (Fin 2)) 0 := hr45.trans h
      linarith
    have hu1_sq : (u : EuclideanSpace ℝ (Fin 2)) 1 ^ 2 ≤ 9 / 25 := by
      have hn := hnorm_coord u; nlinarith
    have hv1_sq : (v : EuclideanSpace ℝ (Fin 2)) 1 ^ 2 ≤ 9 / 25 := by
      have hn := hnorm_coord v; nlinarith
    have huv1 : |(u : EuclideanSpace ℝ (Fin 2)) 1 * (v : EuclideanSpace ℝ (Fin 2)) 1| ≤ 9 / 25 := by
      rw [abs_mul]
      have h1 : |(u : EuclideanSpace ℝ (Fin 2)) 1| ≤ 3 / 5 := by
        have hs : |(u : EuclideanSpace ℝ (Fin 2)) 1| ^ 2 ≤ (3 / 5) ^ 2 := by
          rw [sq_abs]; linarith
        nlinarith [abs_nonneg ((u : EuclideanSpace ℝ (Fin 2)) 1)]
      have h2 : |(v : EuclideanSpace ℝ (Fin 2)) 1| ≤ 3 / 5 := by
        have hs : |(v : EuclideanSpace ℝ (Fin 2)) 1| ^ 2 ≤ (3 / 5) ^ 2 := by
          rw [sq_abs]; linarith
        nlinarith [abs_nonneg ((v : EuclideanSpace ℝ (Fin 2)) 1)]
      exact mul_le_mul h1 h2 (abs_nonneg _) (by norm_num) |>.trans (by norm_num)
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial]
    nlinarith [(abs_le.mp huv1).2]
  let negIso : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearIsometryEquiv.neg ℝ
  have hCneg_eq_Cpos : μ Cneg = μ Cpos := by
    let σ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ᵢ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      negIso.sphereIsometryEquiv 1
    have hσ_mp : MeasurePreserving σ μ μ := by
      refine ⟨σ.continuous.measurable, ?_⟩
      have hfun : (σ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 →
          sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) =
          Subtype.map negIso (fun x hx ↦ by simpa [negIso] using hx) :=
        funext fun x ↦ Subtype.ext (negIso.coe_sphereIsometryEquiv_apply 1 x)
      rw [hfun]; exact negIso.map_uniformSphereMeasure
    have hpre : σ ⁻¹' Cneg = Cpos := by
      ext x; simp only [mem_preimage, Cneg, Cpos, mem_closedSphericalCap]
      rw [negIso.coe_sphereIsometryEquiv_apply]; simp [negIso]
    rw [← hpre, hσ_mp.measure_preimage hCneg_meas.nullMeasurableSet]
  set p : ℝ := μ.real Cpos
  have hp_pos : 0 < p := by
    have hopen_pos := uniformSphereMeasure_openSphericalCap_pos_euclideanFinTwo e₀
      (by norm_num : r < 1)
    have hmono := measure_mono (openSphericalCap_subset_closedSphericalCap
      (e₀ : EuclideanSpace ℝ (Fin 2)) r) (μ := μ)
    change 0 < μ.real Cpos
    rw [measureReal_def]
    exact ENNReal.toReal_pos (hopen_pos.trans_le hmono).ne' (measure_ne_top μ Cpos)
  have hCneg_real : μ.real Cneg = p := by simp only [p, measureReal_def, hCneg_eq_Cpos]
  have hT_real : μ.real T = 2 * p := by
    rw [measureReal_def, show T = Cpos ∪ Cneg from rfl, measure_union hdisj hCneg_meas,
      ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _), hCneg_eq_Cpos]
    simp only [p, measureReal_def]; ring
  have hLHS : (∫ u in T, μ.real (closedSphericalCap (u : EuclideanSpace ℝ (Fin 2)) 0 ∩ T) ∂μ) =
      2 * p ^ 2 := by
    rw [show T = Cpos ∪ Cneg from rfl, setIntegral_union hdisj hCneg_meas
      (integrableOn_cap_inter_euclideanFinTwo Cpos (Cpos ∪ Cneg) (hCpos_meas.union hCneg_meas))
      (integrableOn_cap_inter_euclideanFinTwo Cneg (Cpos ∪ Cneg) (hCpos_meas.union hCneg_meas))]
    have h1 : (∫ u in Cpos, μ.real (closedSphericalCap (u : EuclideanSpace ℝ (Fin 2)) 0 ∩
        (Cpos ∪ Cneg)) ∂μ) = p ^ 2 := by
      have hcon : Set.EqOn
          (fun u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
            μ.real (closedSphericalCap (u : EuclideanSpace ℝ (Fin 2)) 0 ∩ (Cpos ∪ Cneg)))
          (fun _ ↦ p) Cpos := fun u hu ↦ by
        have hinter : closedSphericalCap (u : EuclideanSpace ℝ (Fin 2)) 0 ∩ (Cpos ∪ Cneg) =
            Cpos := by
          ext v; refine ⟨fun ⟨hv0, hv⟩ ↦ ?_, fun hv ↦ ⟨?_, Or.inl hv⟩⟩
          · rcases hv with hv | hv
            · exact hv
            · exfalso; have := mem_closedSphericalCap.mp hv0; linarith [hcross_neg u hu v hv]
          · exact mem_closedSphericalCap.mpr (hpos_pos u hu v hv).le
        dsimp only; rw [hinter]
      rw [setIntegral_congr_fun hCpos_meas hcon, setIntegral_const, smul_eq_mul]; ring
    have h2 : (∫ u in Cneg, μ.real (closedSphericalCap (u : EuclideanSpace ℝ (Fin 2)) 0 ∩
        (Cpos ∪ Cneg)) ∂μ) = p ^ 2 := by
      have hcon : Set.EqOn
          (fun u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
            μ.real (closedSphericalCap (u : EuclideanSpace ℝ (Fin 2)) 0 ∩ (Cpos ∪ Cneg)))
          (fun _ ↦ p) Cneg := fun u hu ↦ by
        have hinter : closedSphericalCap (u : EuclideanSpace ℝ (Fin 2)) 0 ∩ (Cpos ∪ Cneg) =
            Cneg := by
          ext v; refine ⟨fun ⟨hv0, hv⟩ ↦ ?_, fun hv ↦ ⟨?_, Or.inr hv⟩⟩
          · rcases hv with hv | hv
            · exfalso; have hmem := mem_closedSphericalCap.mp hv0
              rw [real_inner_comm] at hmem; linarith [hcross_neg v hv u hu]
            · exact hv
          · exact mem_closedSphericalCap.mpr (hneg_pos u hu v hv).le
        dsimp only; rw [hinter, hCneg_real]
      rw [setIntegral_congr_fun hCneg_meas hcon, setIntegral_const, smul_eq_mul, hCneg_real]; ring
    rw [h1, h2]; ring
  let aPlusVec : EuclideanSpace ℝ (Fin 2) := !₂[15 / 17, 8 / 17]
  let aMinusVec : EuclideanSpace ℝ (Fin 2) := !₂[15 / 17, -8 / 17]
  have haPlus_norm : aPlusVec ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖aPlusVec‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [aPlusVec]; norm_num
    nlinarith [norm_nonneg aPlusVec]
  have haMinus_norm : aMinusVec ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖aMinusVec‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [aMinusVec]; norm_num
    nlinarith [norm_nonneg aMinusVec]
  let aPlus : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨aPlusVec, haPlus_norm⟩
  let aMinus : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨aMinusVec, haMinus_norm⟩
  let C0 := closedSphericalCap (e₀ : EuclideanSpace ℝ (Fin 2)) r
  let Cp := closedSphericalCap (aPlus : EuclideanSpace ℝ (Fin 2)) r
  let Cm := closedSphericalCap (aMinus : EuclideanSpace ℝ (Fin 2)) r
  have hinner_0p : ⟪(e₀ : EuclideanSpace ℝ (Fin 2)), (aPlus : EuclideanSpace ℝ (Fin 2))⟫_ℝ =
      15 / 17 := by
    rw [real_inner_comm, hinner_coord]; simp [aPlus, aPlusVec]
  have hinner_0m : ⟪(e₀ : EuclideanSpace ℝ (Fin 2)), (aMinus : EuclideanSpace ℝ (Fin 2))⟫_ℝ =
      15 / 17 := by
    rw [real_inner_comm, hinner_coord]; simp [aMinus, aMinusVec]
  have hinner_pm : ⟪(aPlus : EuclideanSpace ℝ (Fin 2)), (aMinus : EuclideanSpace ℝ (Fin 2))⟫_ℝ =
      161 / 289 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [aPlus, aMinus, aPlusVec, aMinusVec]; norm_num
  have hd_0p : Disjoint C0 Cp :=
    disjoint_closedSphericalCap (by norm_num : (0 : ℝ) < r) (by rw [hinner_0p]; norm_num [r])
  have hd_0m : Disjoint C0 Cm :=
    disjoint_closedSphericalCap (by norm_num : (0 : ℝ) < r) (by rw [hinner_0m]; norm_num [r])
  have hd_pm : Disjoint Cp Cm :=
    disjoint_closedSphericalCap (by norm_num : (0 : ℝ) < r) (by rw [hinner_pm]; norm_num [r])
  have hsub_45_p : Cp ⊆ closedSphericalCap (e₀ : EuclideanSpace ℝ (Fin 2)) (4 / 5) := fun x hx ↦ by
    have hdist : dist (x : EuclideanSpace ℝ (Fin 2)) (aPlus : EuclideanSpace ℝ (Fin 2)) ^ 2 ≤
        1 / 500 := by
      rw [← Subtype.dist_eq, dist_sq_unitSphere_eq x aPlus]
      have hmem := mem_closedSphericalCap.mp hx
      have h999 : (999 : ℝ) / 1000 ≤ ⟪(x : EuclideanSpace ℝ (Fin 2)),
          (aPlus : EuclideanSpace ℝ (Fin 2))⟫_ℝ :=
        (by norm_num [r] : (999 : ℝ) / 1000 ≤ r).trans hmem
      linarith
    have hx0 : ((x : EuclideanSpace ℝ (Fin 2)) 0 - 15 / 17) ^ 2 ≤ 1 / 500 := by
      have hsq : ((x : EuclideanSpace ℝ (Fin 2)) 0 - 15 / 17) ^ 2 ≤
          dist (x : EuclideanSpace ℝ (Fin 2)) (aPlus : EuclideanSpace ℝ (Fin 2)) ^ 2 := by
        rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, aPlus, aPlusVec, Matrix.cons_val_zero]
        nlinarith [sq_nonneg ((x : EuclideanSpace ℝ (Fin 2)) 1 - aPlusVec 1)]
      exact hsq.trans hdist
    rw [mem_closedSphericalCap, hinner_coord]; nlinarith
  have hsub_45_m : Cm ⊆ closedSphericalCap (e₀ : EuclideanSpace ℝ (Fin 2)) (4 / 5) := fun x hx ↦ by
    have hdist : dist (x : EuclideanSpace ℝ (Fin 2)) (aMinus : EuclideanSpace ℝ (Fin 2)) ^ 2 ≤
        1 / 500 := by
      rw [← Subtype.dist_eq, dist_sq_unitSphere_eq x aMinus]
      have hmem := mem_closedSphericalCap.mp hx
      have h999 : (999 : ℝ) / 1000 ≤ ⟪(x : EuclideanSpace ℝ (Fin 2)),
          (aMinus : EuclideanSpace ℝ (Fin 2))⟫_ℝ :=
        (by norm_num [r] : (999 : ℝ) / 1000 ≤ r).trans hmem
      linarith
    have hx0 : ((x : EuclideanSpace ℝ (Fin 2)) 0 - 15 / 17) ^ 2 ≤ 1 / 500 := by
      have hsq : ((x : EuclideanSpace ℝ (Fin 2)) 0 - 15 / 17) ^ 2 ≤
          dist (x : EuclideanSpace ℝ (Fin 2)) (aMinus : EuclideanSpace ℝ (Fin 2)) ^ 2 := by
        rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, aMinus, aMinusVec,
          Matrix.cons_val_zero]
        nlinarith [sq_nonneg ((x : EuclideanSpace ℝ (Fin 2)) 1 - aMinusVec 1)]
      exact hsq.trans hdist
    rw [mem_closedSphericalCap, hinner_coord]; nlinarith
  have hmeas_cap_iso : ∀ a : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      μ (closedSphericalCap (a : EuclideanSpace ℝ (Fin 2)) r) = μ Cpos := fun a ↦ by
    obtain ⟨U, hUa⟩ := LinearIsometryEquiv.exists_linearIsometryEquiv_sphere_apply_eq
      (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 2)) e₀.2 a.2
    let σ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ᵢ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      U.sphereIsometryEquiv 1
    have hσ_mp : MeasurePreserving σ μ μ := by
      refine ⟨σ.continuous.measurable, ?_⟩
      have hfun : (σ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 →
          sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) =
          Subtype.map U (fun x hx ↦ by simpa using hx) :=
        funext fun x ↦ Subtype.ext (U.coe_sphereIsometryEquiv_apply 1 x)
      rw [hfun]; exact U.map_uniformSphereMeasure
    have hpre : σ ⁻¹' closedSphericalCap (a : EuclideanSpace ℝ (Fin 2)) r = Cpos := by
      ext x; simp only [mem_preimage, Cpos, mem_closedSphericalCap]
      rw [U.coe_sphereIsometryEquiv_apply, ← hUa, U.inner_map_map]
    rw [← hpre, hσ_mp.measure_preimage
      (isClosed_closedSphericalCap _ _).measurableSet.nullMeasurableSet]
  have h3p_le : 3 * p ≤ μ.real (closedSphericalCap (e₀ : EuclideanSpace ℝ (Fin 2)) (4 / 5)) := by
    have hunion_sub : C0 ∪ Cp ∪ Cm ⊆ closedSphericalCap (e₀ : EuclideanSpace ℝ (Fin 2)) (4 / 5) :=
      union_subset (union_subset hCpos_sub_45 hsub_45_p) hsub_45_m
    have h01_disj : Disjoint (C0 ∪ Cp) Cm := Disjoint.union_left hd_0m hd_pm
    have hmeas_sum : μ (C0 ∪ Cp ∪ Cm) = μ C0 + μ Cp + μ Cm := by
      rw [measure_union h01_disj (isClosed_closedSphericalCap _ _).measurableSet,
        measure_union hd_0p (isClosed_closedSphericalCap _ _).measurableSet]
    have hm_le := measureReal_mono hunion_sub (measure_ne_top μ _)
    rw [measureReal_def, hmeas_sum, hmeas_cap_iso aPlus, hmeas_cap_iso aMinus] at hm_le
    have hreal_sum : (μ C0 + μ Cpos + μ Cpos).toReal = 3 * p := by
      rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _, measure_ne_top μ _⟩)
        (measure_ne_top μ _), ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)]
      simp only [p, measureReal_def, C0, Cpos]; ring
    linarith
  have hCt_lt_45 : μ.real (closedSphericalCap (e₀ : EuclideanSpace ℝ (Fin 2)) t) <
      μ.real (closedSphericalCap (e₀ : EuclideanSpace ℝ (Fin 2)) (4 / 5)) := by
    rw [measureReal_def, ht_eq, ← measureReal_def, hT_real]; linarith
  have ht_gt_45 : (4 : ℝ) / 5 < t := by
    by_contra hle; push Not at hle
    have hm := measureReal_mono (closedSphericalCap_anti (e₀ : EuclideanSpace ℝ (Fin 2)) hle)
      (measure_ne_top μ _)
    linarith
  have hCt_sub_45 : closedSphericalCap (e₀ : EuclideanSpace ℝ (Fin 2)) t ⊆
      closedSphericalCap (e₀ : EuclideanSpace ℝ (Fin 2)) (4 / 5) :=
    closedSphericalCap_anti (e₀ : EuclideanSpace ℝ (Fin 2)) ht_gt_45.le
  have hRHS : (∫ u in closedSphericalCap (e₀ : EuclideanSpace ℝ (Fin 2)) t,
      μ.real (closedSphericalCap (u : EuclideanSpace ℝ (Fin 2)) 0 ∩
        closedSphericalCap (e₀ : EuclideanSpace ℝ (Fin 2)) t) ∂μ) = 4 * p ^ 2 := by
    have hCt_real : μ.real (closedSphericalCap (e₀ : EuclideanSpace ℝ (Fin 2)) t) = 2 * p := by
      rw [measureReal_def, ht_eq, ← measureReal_def, hT_real]
    have hcon : Set.EqOn
        (fun u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
          μ.real (closedSphericalCap (u : EuclideanSpace ℝ (Fin 2)) 0 ∩
            closedSphericalCap (e₀ : EuclideanSpace ℝ (Fin 2)) t))
        (fun _ ↦ 2 * p) (closedSphericalCap (e₀ : EuclideanSpace ℝ (Fin 2)) t) := fun u hu ↦ by
      have hinter : closedSphericalCap (u : EuclideanSpace ℝ (Fin 2)) 0 ∩
          closedSphericalCap (e₀ : EuclideanSpace ℝ (Fin 2)) t =
          closedSphericalCap (e₀ : EuclideanSpace ℝ (Fin 2)) t := by
        ext v; refine ⟨fun h ↦ h.2, fun hv ↦ ⟨?_, hv⟩⟩
        exact mem_closedSphericalCap.mpr
          (inner_pos_of_mem_closedCap_four_fifths e₀ (hCt_sub_45 hu) (hCt_sub_45 hv)).le
      dsimp only; rw [hinter, hCt_real]
    rw [setIntegral_congr_fun
      (isClosed_closedSphericalCap (e₀ : EuclideanSpace ℝ (Fin 2)) t).measurableSet hcon,
      setIntegral_const, smul_eq_mul, hCt_real]; ring
  rw [hLHS, hRHS]
  exact ⟨by positivity, by nlinarith [mul_pos hp_pos hp_pos]⟩

end Witnesses

end Metric
