module

public import PaperLib.Geometry.Convex.MixedVolume.GrassmannRadon
public import PaperLib.Geometry.Convex.ProjectionBody
public import PaperLib.NumberTheory.GeometryOfNumbers.MahlerTransference

import PaperLib.Geometry.Convex.CentroidBody
import PaperLib.Geometry.Convex.LpProjectionBody.Polytope
import PaperLib.Geometry.Convex.MixedVolume.SurfaceAreaMeasure
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.Analysis.Convex.Gauge.Basic
import TauCeti.Analysis.Convex.Measure
import TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Parallel
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Petty's Projection Inequality

This module proves Petty's projection inequality
$\mathrm{vol}_n(K)^{n - 1} \, \mathrm{vol}_n(\Pi^* K) \le (\omega_n / \omega_{n - 1})^n$
via Lutwak's mixed-volume duality combining Cauchy's surface-area projection formula, the
layer-cake gauge integral identity, Minkowski's first inequality, and the Busemann–Petty centroid
inequality from `PaperLib.Geometry.Convex.CentroidBody`, together with exact equality on closed
Euclidean balls and a strict planar witness on the unit square $[-1, 1]^2$.

## Main declarations

- `ConvexBody.petty_projection_inequality`: Petty's projection inequality for every convex body
  with nonempty interior in a nontrivial finite-dimensional real inner product space.
- `ConvexBody.petty_projection_eq_closedBall`: exact equality in Petty's projection inequality
  for closed Euclidean balls `closedBall 0 r` (`r > 0`).
- `ConvexBody.petty_projection_strict_euclideanUnitCube_two`: strict planar witness for the unit
  square `euclideanUnitCube 2` (`vol(Q₂) * vol(Π* Q₂) = 2 < (ω₂ / ω₁)²`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set Submodule Topology
open scoped BigOperators ENNReal Pointwise RealInnerProductSpace

namespace ConvexBody

section Helpers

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
    obtain ⟨R, hR⟩ := M.isCompact.isBounded.subset_closedBall (0 : E)
    refine lt_of_le_of_lt (measure_mono (t := Metric.closedBall (0 : ℝ)
      (R + ‖(y : E)‖)) fun s hs ↦ ?_) measure_closedBall_lt_top
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
    have h1 : ‖(y : E) + s • w‖ ≤ R := mem_closedBall_zero_iff.mp (hR hs)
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

end Helpers

/-! ### Petty's Projection Inequality and Planar Witnesses -/

section PettyProjection

private lemma integral_gauge_eq_div_add_one_mul_volume_real_aux
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (K : ConvexBody E) (hK : (0 : E) ∈ interior (K : Set E)) :
    (∫ x in (K : Set E), gauge (K : Set E) x) =
      (finrank ℝ E : ℝ) / ((finrank ℝ E : ℝ) + 1) * volume.real (K : Set E) := by
  obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hK)
  have hcb : Metric.closedBall (0 : E) (r / 2) ⊆ (K : Set E) :=
    (Metric.closedBall_subset_ball (half_lt_self hr_pos)).trans hball
  have hlip_le : ∀ x : E, gauge (K : Set E) x ≤ (r / 2)⁻¹ * ‖x‖ := fun x ↦ by
    by_cases hx : x = 0; · simp [hx]
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hmem : ((r / 2) / ‖x‖) • x ∈ (K : Set E) := hcb (mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hx_pos.ne']))
    exact gauge_le_of_mem (by positivity) ⟨((r / 2) / ‖x‖) • x, hmem, by
      dsimp only; rw [smul_smul]; field_simp [hr_pos.ne', hx_pos.ne']; rw [one_smul]⟩
  have hcont_gauge : Continuous (gauge (K : Set E)) :=
    (LipschitzWith.of_dist_le_mul (K := NNReal.mk (r / 2)⁻¹ (by positivity)) fun x y ↦ by
      rw [Real.dist_eq, dist_eq_norm, NNReal.coe_mk, abs_sub_le_iff]
      have habs : Absorbent ℝ (K : Set E) := absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp hK)
      have h1 := gauge_add_le K.convex habs (x - y) y; rw [sub_add_cancel] at h1
      have h2 := gauge_add_le K.convex habs (y - x) x; rw [sub_add_cancel] at h2
      have hlip2 := hlip_le (y - x); rw [norm_sub_rev y x] at hlip2
      exact ⟨by linarith [h1, hlip_le (x - y)], by linarith [h2, hlip2]⟩).continuous
  have hint : Integrable (gauge (K : Set E)) (volume.restrict (K : Set E)) :=
    hcont_gauge.continuousOn.integrableOn_compact K.isCompact
  rw [hint.integral_eq_integral_meas_lt (Eventually.of_forall fun _ ↦ gauge_nonneg _)]
  have htail_0 : ∀ t > (1 : ℝ),
      (volume.restrict (K : Set E)).real {x : E | t < gauge (K : Set E) x} = 0 := fun t ht ↦ by
    have hempty : (K : Set E) ∩ {x : E | t < gauge (K : Set E) x} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]; intro x ⟨hxK, htx⟩
      have hle : gauge (K : Set E) x ≤ 1 :=
        (gauge_le_one_iff_mem_closure K.convex (mem_interior_iff_mem_nhds.mp hK)).mpr
          (by rwa [K.isClosed.closure_eq])
      linarith [show t < gauge (K : Set E) x from htx]
    rw [measureReal_def, Measure.restrict_apply' K.isClosed.measurableSet, Set.inter_comm, hempty,
      measure_empty, ENNReal.toReal_zero]
  have hset_eq : (∫ t in Set.Ioi (0 : ℝ),
        (volume.restrict (K : Set E)).real {x : E | t < gauge (K : Set E) x}) =
      ∫ t in Set.Ioc (0 : ℝ) 1, (1 - t ^ finrank ℝ E) * volume.real (K : Set E) := by
    rw [setIntegral_eq_of_subset_of_ae_sdiff_eq_zero nullMeasurableSet_Ioi
        Set.Ioc_subset_Ioi_self (Eventually.of_forall fun t ht ↦
          htail_0 t (lt_of_not_ge fun hle ↦ ht.2 ⟨ht.1, hle⟩))]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have hsmul_sub : t • (K : Set E) ⊆ (K : Set E) := fun _ ⟨x, hx, h⟩ ↦ h ▸
      by simpa using K.convex (interior_subset hK) hx (sub_nonneg.mpr ht.2) ht.1.le (by ring)
    have hdiff_set : {x : E | t < gauge (K : Set E) x} ∩ (K : Set E) =
        (K : Set E) \ (t • (K : Set E)) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_sdiff]
      exact ⟨fun ⟨htg, hx⟩ ↦ ⟨hx, fun hs ↦ htg.not_ge ((K.gauge_le_iff_mem_smul hK ht.1).mpr hs)⟩,
        fun ⟨hx, hns⟩ ↦ ⟨lt_of_not_ge fun hle ↦ hns ((K.gauge_le_iff_mem_smul hK ht.1).mp hle), hx⟩⟩
    rw [measureReal_def, Measure.restrict_apply' K.isClosed.measurableSet, hdiff_set,
      measure_sdiff hsmul_sub (K.isCompact.smul t).measurableSet.nullMeasurableSet
        (K.isCompact.smul t).measure_lt_top.ne,
      ENNReal.toReal_sub_of_le (measure_mono hsmul_sub) K.isCompact.measure_lt_top.ne,
      Measure.addHaar_smul_of_nonneg volume ht.1.le, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg ht.1.le _), measureReal_def]; ring
  rw [hset_eq, ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_sub intervalIntegrable_const
      ((continuous_pow (finrank ℝ E)).intervalIntegrable 0 1),
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one, integral_pow, one_pow,
    zero_pow (Nat.succ_ne_zero _), sub_zero]
  field_simp; ring

private lemma hasDerivAt_poly_mixedVolumePair {m : ℕ}
    (K L : ConvexBody (EuclideanSpace ℝ (Fin (m + 1)))) :
    let coeff (k : ℕ) : ℝ := ((m + 1).choose k : ℝ) *
      Convex.mixedVolumePair k (L : Set (EuclideanSpace ℝ (Fin (m + 1))))
        (K : Set (EuclideanSpace ℝ (Fin (m + 1))))
    HasDerivAt (fun t : ℝ ↦ ∑ k ∈ Finset.range (m + 2), coeff k * t ^ k) (coeff 1) 0 := by
  intro coeff
  have hterm : ∀ k ∈ Finset.range (m + 2),
      HasDerivAt (fun t : ℝ ↦ coeff k * t ^ k) (if k = 1 then coeff 1 else 0) 0 := fun k _ ↦ by
    rcases k with _ | _ | j
    · simpa using hasDerivAt_const (0 : ℝ) (coeff 0)
    · simpa using (hasDerivAt_id (0 : ℝ)).const_mul (coeff 1)
    · simpa [zero_pow (Nat.succ_ne_zero j)] using
        (hasDerivAt_pow (j + 2) (0 : ℝ)).const_mul (coeff (j + 2))
  have hsum := HasDerivAt.fun_sum hterm
  rwa [Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr (by omega))] at hsum

private lemma minkowski_first_inequality_aux {m : ℕ}
    (K L : ConvexBody (EuclideanSpace ℝ (Fin (m + 1))))
    (hK : (interior (K : Set (EuclideanSpace ℝ (Fin (m + 1))))).Nonempty) :
    volume.real (K : Set (EuclideanSpace ℝ (Fin (m + 1)))) ^ m *
        volume.real (L : Set (EuclideanSpace ℝ (Fin (m + 1)))) ≤
      Convex.mixedVolume (Fin.cons (L : Set (EuclideanSpace ℝ (Fin (m + 1))))
        (fun _ : Fin m ↦ (K : Set (EuclideanSpace ℝ (Fin (m + 1)))))) ^ (m + 1) := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  have hn_ne : finrank ℝ E ≠ 0 := by rw [finrank_euclideanSpace_fin]; omega
  have hK_pos : 0 < volume.real (K : Set E) := volume_real_pos_of_interior_nonempty hK
  have hn_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  let coeff (k : ℕ) : ℝ := ((m + 1).choose k : ℝ) *
    Convex.mixedVolumePair k (L : Set E) (K : Set E)
  let Ppoly : ℝ → ℝ := fun t ↦ ∑ k ∈ Finset.range (m + 2), coeff k * t ^ k
  have hpoly_eq : ∀ t ∈ Set.Ici (0 : ℝ),
      volume.real ((K : Set E) + t • (L : Set E)) = Ppoly t := fun t ht ↦ by
    have hsum : ((K + t • L : ConvexBody E) : Set E) = (K : Set E) + t • (L : Set E) := by
      rw [coe_add, coe_smul]
    rw [← hsum, show K + t • L = t • L + (1 : ℝ) • K by rw [one_smul, add_comm K (t • L)],
      Convex.volumeReal_smul_add_smul_eq_sum_choose_mul_mixedVolumePair L K ht zero_le_one]
    exact Finset.sum_congr rfl fun k _ ↦ by dsimp [coeff]; rw [one_pow, mul_one]; ring
  have hP0 : Ppoly 0 = volume.real (K : Set E) := by
    have := hpoly_eq 0 le_rfl; simpa [zero_smul_set L.nonempty] using this.symm
  have hcoeff1 : coeff 1 = ((m + 1 : ℕ) : ℝ) *
      Convex.mixedVolume (Fin.cons (L : Set E) (fun _ : Fin m ↦ (K : Set E))) := by
    dsimp [coeff]; rw [Nat.choose_one_right, Convex.mixedVolumePair_def]
    congr 2; funext i; refine Fin.cases ?_ (fun _ ↦ ?_) i <;> simp
  have hderiv_rpow : HasDerivWithinAt
      (fun t : ℝ ↦ volume.real ((K : Set E) + t • (L : Set E)) ^ (finrank ℝ E : ℝ)⁻¹)
      ((finrank ℝ E : ℝ)⁻¹ * volume.real (K : Set E) ^ ((finrank ℝ E : ℝ)⁻¹ - 1) * coeff 1)
      (Set.Ioi 0) 0 := by
    have hdP : HasDerivAt Ppoly (coeff 1) 0 := hasDerivAt_poly_mixedVolumePair K L
    have hd1 : HasDerivAt (fun t : ℝ ↦ Ppoly t ^ (finrank ℝ E : ℝ)⁻¹)
        (coeff 1 * (finrank ℝ E : ℝ)⁻¹ * Ppoly 0 ^ ((finrank ℝ E : ℝ)⁻¹ - 1)) 0 :=
      hdP.rpow_const (Or.inl (hP0.symm ▸ hK_pos.ne'))
    rw [hP0] at hd1
    have hd1' : HasDerivAt (fun t : ℝ ↦ Ppoly t ^ (finrank ℝ E : ℝ)⁻¹)
        ((finrank ℝ E : ℝ)⁻¹ * volume.real (K : Set E) ^ ((finrank ℝ E : ℝ)⁻¹ - 1) * coeff 1) 0 :=
      by convert hd1 using 1; ring
    exact hd1'.hasDerivWithinAt.congr (fun t ht ↦ by rw [hpoly_eq t (le_of_lt ht)])
      (by rw [hpoly_eq 0 le_rfl])
  have hbm := K.volume_real_rpow_le_of_hasDerivWithinAt L hn_ne hderiv_rpow
  rw [finrank_euclideanSpace_fin, hcoeff1] at hbm
  have hbm' : volume.real (L : Set E) ^ (((m + 1 : ℕ) : ℝ)⁻¹) ≤
      volume.real (K : Set E) ^ (((m + 1 : ℕ) : ℝ)⁻¹ - 1) *
        Convex.mixedVolume (Fin.cons (L : Set E) (fun _ : Fin m ↦ (K : Set E))) := by
    have heq : (((m + 1 : ℕ) : ℝ)⁻¹) * volume.real (K : Set E) ^ (((m + 1 : ℕ) : ℝ)⁻¹ - 1) *
        (((m + 1 : ℕ) : ℝ) *
          Convex.mixedVolume (Fin.cons (L : Set E) (fun _ : Fin m ↦ (K : Set E)))) =
        volume.real (K : Set E) ^ (((m + 1 : ℕ) : ℝ)⁻¹ - 1) *
          Convex.mixedVolume (Fin.cons (L : Set E) (fun _ : Fin m ↦ (K : Set E))) := by
      field_simp [hn_pos.ne']
    linarith
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg measureReal_nonneg _) hbm' (m + 1)
  rw [Real.rpow_inv_natCast_pow measureReal_nonneg (Nat.succ_ne_zero m), mul_pow,
    ← Real.rpow_natCast (volume.real (K : Set E) ^ (((m + 1 : ℕ) : ℝ)⁻¹ - 1)),
    ← Real.rpow_mul hK_pos.le] at hpow
  have hexp : (((m + 1 : ℕ) : ℝ)⁻¹ - 1) * ((m + 1 : ℕ) : ℝ) = -((m : ℝ)) := by
    push_cast; field_simp [hn_pos.ne']; ring
  rw [hexp, Real.rpow_neg hK_pos.le, Real.rpow_natCast] at hpow
  have hmul := mul_le_mul_of_nonneg_left hpow (pow_nonneg hK_pos.le m)
  rw [← mul_assoc, mul_inv_cancel₀ (pow_pos hK_pos m).ne', one_mul] at hmul
  exact hmul

private lemma integral_abs_inner_mixedSurfaceAreaMeasure_unit {m : ℕ}
    (K : ConvexBody (EuclideanSpace ℝ (Fin (m + 1))))
    {v : EuclideanSpace ℝ (Fin (m + 1))} (hv : ‖v‖ = 1) :
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, |⟪v, u.1⟫|
        ∂Convex.mixedSurfaceAreaMeasure (fun _ : Fin m ↦ K) = 2 * K.projArea v := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let seg : ConvexBody E :=
    ⟨(fun s : ℝ ↦ s • v) '' Set.Icc (-1 : ℝ) 1,
      (convex_Icc (-1 : ℝ) 1).linear_image (LinearMap.toSpanSingleton ℝ _ v),
      isCompact_Icc.image (continuous_id.smul continuous_const),
      ⟨0, 0, ⟨by norm_num, by norm_num⟩, zero_smul ℝ v⟩⟩
  have hseg_supp (u : E) : seg.innerSupportFun u = |⟪v, u⟫| := by
    refine le_antisymm (seg.innerSupportFun_le_iff.mpr ?_) ?_
    · rintro _ ⟨s, ⟨hs1, hs2⟩, rfl⟩; rw [real_inner_smul_left]
      exact (le_abs_self _).trans ((abs_mul s _).trans_le
        ((mul_le_mul_of_nonneg_right (abs_le.mpr ⟨hs1, hs2⟩) (abs_nonneg _)).trans_eq (one_mul _)))
    · rcases le_total 0 ⟪v, u⟫ with h | h
      · rw [abs_of_nonneg h]
        exact (by simp : ⟪v, u⟫ = ⟪(1 : ℝ) • v, u⟫).trans_le
          (seg.inner_le_innerSupportFun u ⟨1, ⟨by norm_num, le_rfl⟩, rfl⟩)
      · rw [abs_of_nonpos h]
        exact (by simp : -⟪v, u⟫ = ⟪(-1 : ℝ) • v, u⟫).trans_le
          (seg.inner_le_innerSupportFun u ⟨-1, ⟨le_rfl, by norm_num⟩, rfl⟩)
  have hvol_seg (t : ℝ) (ht : 0 ≤ t) :
      volume.real ((K + t • seg : ConvexBody E) : Set E) =
        volume.real (K : Set E) + 2 * t * K.projArea v := by
    let W := (ℝ ∙ v)ᗮ
    let shadow : Set W := Subtype.val ⁻¹' ((ℝ ∙ v)ᗮ.starProjection '' (K : Set E))
    have hshadow_cpt : IsCompact shadow := by
      have himg : shadow = (fun z : E ↦
          (⟨(ℝ ∙ v)ᗮ.starProjection z, Submodule.starProjection_apply_mem _ z⟩ : W)) ''
          (K : Set E) := by
        ext y; exact ⟨fun ⟨z, hz, hzy⟩ ↦ ⟨z, hz, Subtype.ext hzy⟩,
          fun ⟨z, hz, hzy⟩ ↦ ⟨z, hz, congrArg Subtype.val hzy⟩⟩
      rw [himg]; exact K.isCompact.image ((ℝ ∙ v)ᗮ.starProjection.continuous.subtype_mk _)
    have hmem_shadow (y : W) : y ∈ shadow ↔ ∃ s : ℝ, (y : E) + s • v ∈ (K : Set E) :=
      ⟨fun ⟨z, hz, hzy⟩ ↦ ⟨⟪v, z⟫, by rwa [← hzy, starProjection_orth_add_inner_smul hv z]⟩,
        fun ⟨s, hs⟩ ↦ ⟨(y : E) + s • v, hs, by
          rw [map_add, map_smul, Submodule.starProjection_eq_self_iff.mpr y.2,
            Submodule.starProjection_orthogonalComplement_singleton_eq_zero, smul_zero, add_zero]⟩⟩
    let secK (y : W) : Set ℝ := {s : ℝ | (y : E) + s • v ∈ (K : Set E)}
    let secKt (y : W) : Set ℝ := {s : ℝ | (y : E) + s • v ∈ ((K + t • seg : ConvexBody E) : Set E)}
    have hsecKt (y : W) : secKt y = secK y + Set.Icc (-t) t := by
      ext s
      simp only [secKt, secK, coe_add, coe_smul, Set.mem_add, Set.mem_smul_set, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨z, hz, _, ⟨_, ⟨r, ⟨hr1, hr2⟩, rfl⟩, rfl⟩, hsum⟩
        rw [smul_smul] at hsum
        have hz_orth : (ℝ ∙ v)ᗮ.starProjection z = (y : E) := by
          have h := congrArg (ℝ ∙ v)ᗮ.starProjection hsum
          have hv0 : (ℝ ∙ v)ᗮ.starProjection v = 0 :=
            Submodule.starProjection_orthogonalComplement_singleton_eq_zero v
          rw [map_add, map_add, map_smul, map_smul, Submodule.starProjection_eq_self_iff.mpr y.2,
            hv0, smul_zero, smul_zero, add_zero, add_zero] at h
          exact h
        have hs_eq : s = ⟪v, z⟫ + t * r := by
          have h := congrArg (inner ℝ v) hsum
          have hvv : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
          rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
            hvv, mul_one, mul_one,
            Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.2, zero_add] at h
          exact h.symm
        exact ⟨⟪v, z⟫, by rwa [← hz_orth, starProjection_orth_add_inner_smul hv z], t * r,
          ⟨by nlinarith, by nlinarith⟩, hs_eq.symm⟩
      · rintro ⟨a, ha, b, ⟨hb1, hb2⟩, rfl⟩
        refine ⟨(y : E) + a • v, ha, b • v, ?_, by rw [add_smul, add_assoc]⟩
        by_cases ht0 : t = 0
        · subst ht0; have hb0 : b = 0 := le_antisymm hb2 (by simpa using hb1)
          exact ⟨0, ⟨0, ⟨by norm_num, by norm_num⟩, zero_smul ℝ v⟩, by simp [hb0]⟩
        · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
          exact ⟨(b / t) • v, ⟨b / t, ⟨(le_div_iff₀ htpos).mpr (by linarith),
            (div_le_iff₀ htpos).mpr (by linarith)⟩, rfl⟩, by rw [smul_smul, mul_div_cancel₀ _ ht0]⟩
    have hfiber (y : W) : (volume : Measure ℝ).real (secKt y) =
        (volume : Measure ℝ).real (secK y) + shadow.indicator (fun _ ↦ 2 * t) y := by
      by_cases hy : y ∈ shadow
      · have hne : (secK y).Nonempty := (hmem_shadow y).mp hy
        have hIccK := lineSection_eq_Icc_of_nonempty (L := K) hv hne
        have hleK : sInf (secK y) ≤ sSup (secK y) := by
          obtain ⟨s₀, hs₀⟩ := hne
          exact (show s₀ ∈ Set.Icc (sInf (secK y)) (sSup (secK y)) from hIccK ▸ hs₀).1.trans
            (show s₀ ∈ Set.Icc (sInf (secK y)) (sSup (secK y)) from hIccK ▸ hs₀).2
        have hsumIcc : Set.Icc (sInf (secK y)) (sSup (secK y)) + Set.Icc (-t) t =
            Set.Icc (sInf (secK y) - t) (sSup (secK y) + t) := by
          ext z; constructor
          · rintro ⟨a, ⟨ha1, ha2⟩, b, ⟨hb1, hb2⟩, rfl⟩; exact ⟨by linarith, by linarith⟩
          · rintro ⟨hz1, hz2⟩
            let a := min (sSup (secK y)) (max (sInf (secK y)) z)
            refine ⟨a, ⟨le_min hleK (le_max_left _ _), min_le_left _ _⟩, z - a, ?_, by ring⟩
            dsimp [a]
            rcases le_total (sInf (secK y)) z with h1 | h1
            · rw [max_eq_right h1]
              rcases le_total (sSup (secK y)) z with h2 | h2
              · rw [min_eq_left h2]; exact ⟨by linarith, by linarith⟩
              · rw [min_eq_right h2]; exact ⟨by linarith, by linarith⟩
            · rw [max_eq_left h1, min_eq_right hleK]; exact ⟨by linarith, by linarith⟩
        rw [Set.indicator_of_mem hy, hsecKt,
          show secK y = Set.Icc (sInf (secK y)) (sSup (secK y)) from hIccK,
          hsumIcc, Real.volume_real_Icc_of_le (by linarith), Real.volume_real_Icc_of_le hleK]; ring
      · have hemp : secK y = ∅ :=
          Set.not_nonempty_iff_eq_empty.mp fun h ↦ hy ((hmem_shadow y).mpr h)
        rw [Set.indicator_of_notMem hy, hsecKt, hemp, Set.empty_add, measureReal_empty, add_zero]
    have hsKt := integrable_and_volume_real_eq_integral_lineSection (K + t • seg) hv
    have hsK := integrable_and_volume_real_eq_integral_lineSection K hv
    have hint_ind : Integrable (shadow.indicator fun _ : W ↦ 2 * t) volume :=
      (integrableOn_const hshadow_cpt.measure_lt_top.ne).integrable_indicator
        hshadow_cpt.isClosed.measurableSet
    rw [hsKt.2, hsK.2]
    change ∫ y : W, (volume : Measure ℝ).real (secKt y) = _
    simp_rw [hfiber]
    rw [integral_add hsK.1 hint_ind,
      integral_indicator_const _ hshadow_cpt.isClosed.measurableSet, smul_eq_mul,
      projArea_def, hv, one_mul, mul_comm (volume.real shadow)]
  let coeff (k : ℕ) : ℝ := ((m + 1).choose k : ℝ) *
    Convex.mixedVolumePair k (seg : Set E) (K : Set E)
  let Ppoly : ℝ → ℝ := fun t ↦ ∑ k ∈ Finset.range (m + 2), coeff k * t ^ k
  have hpoly_eq : ∀ t ∈ Set.Ici (0 : ℝ),
      volume.real ((K + t • seg : ConvexBody E) : Set E) = Ppoly t := fun t ht ↦ by
    rw [show K + t • seg = t • seg + (1 : ℝ) • K by rw [one_smul, add_comm K (t • seg)],
      Convex.volumeReal_smul_add_smul_eq_sum_choose_mul_mixedVolumePair seg K ht zero_le_one]
    exact Finset.sum_congr rfl fun k _ ↦ by dsimp [coeff]; rw [one_pow, mul_one]; ring
  have hd1 : HasDerivWithinAt Ppoly (coeff 1) (Set.Ici 0) 0 :=
    (hasDerivAt_poly_mixedVolumePair K seg).hasDerivWithinAt
  have hd2 : HasDerivWithinAt Ppoly (2 * K.projArea v) (Set.Ici 0) 0 := by
    have hlin : HasDerivWithinAt
        (fun t : ℝ ↦ volume.real (K : Set E) + (2 * K.projArea v) * t)
        (2 * K.projArea v) (Set.Ici 0) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_mul (2 * K.projArea v)).const_add
        (volume.real (K : Set E))).hasDerivWithinAt
    exact hlin.congr (fun t ht ↦ by rw [← hpoly_eq t ht, hvol_seg t ht]; ring)
      (by rw [← hpoly_eq 0 le_rfl, hvol_seg 0 le_rfl]; ring)
  have hcauchy_v : coeff 1 = 2 * K.projArea v :=
    (hd1.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
      (hd2.derivWithin (uniqueDiffWithinAt_Ici 0))
  have hcoeff1_eq : coeff 1 =
      ∫ u : Metric.sphere (0 : E) 1, seg.innerSupportFun u.1
        ∂Convex.mixedSurfaceAreaMeasure (fun _ : Fin m ↦ K) := by
    dsimp [coeff]
    rw [Nat.choose_one_right, Convex.mixedVolumePair_def,
      Convex.integral_innerSupportFun_mixedSurfaceAreaMeasure, Nat.cast_add, Nat.cast_one]
    congr 2; funext i; refine Fin.cases ?_ (fun _ ↦ ?_) i <;> simp
  rw [hcoeff1_eq] at hcauchy_v
  simpa only [hseg_supp] using hcauchy_v

private lemma integral_abs_inner_mixedSurfaceAreaMeasure_const {m : ℕ}
    (K : ConvexBody (EuclideanSpace ℝ (Fin (m + 1)))) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, |⟪x, u.1⟫|
        ∂Convex.mixedSurfaceAreaMeasure (fun _ : Fin m ↦ K) = 2 * K.projArea x := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  by_cases hx : x = 0; · subst hx; simp
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  set v : E := ‖x‖⁻¹ • x
  have hv : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), inv_mul_cancel₀ hx_pos.ne']
  have hx_eq : x = ‖x‖ • v := by simp [v, smul_smul, mul_inv_cancel₀ hx_pos.ne']
  have hscale : (fun u : Metric.sphere (0 : E) 1 ↦ |⟪x, u.1⟫|) =
      fun u : Metric.sphere (0 : E) 1 ↦ ‖x‖ * |⟪v, u.1⟫| := funext fun u ↦ by
    conv_lhs => rw [hx_eq]
    rw [real_inner_smul_left, abs_mul, abs_of_pos hx_pos]
  rw [hscale, integral_const_mul, integral_abs_inner_mixedSurfaceAreaMeasure_unit K hv]
  have hpa : K.projArea x = ‖x‖ * K.projArea v := by
    conv_lhs => rw [hx_eq]; rw [K.projArea_smul, abs_of_pos hx_pos]
  rw [hpa]; ring

private lemma petty_projection_inequality_euclidean {n : ℕ} (hn : 1 ≤ n)
    {K : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hK : (interior (K : Set (EuclideanSpace ℝ (Fin n)))).Nonempty) :
    volume.real (K : Set (EuclideanSpace ℝ (Fin n))) ^ (n - 1) *
        volume.real (K.polarProjectionBody hK : Set (EuclideanSpace ℝ (Fin n))) ≤
      (unitBallVol n / unitBallVol (n - 1)) ^ n := by
  rcases n with _ | m; · omega
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let L : ConvexBody E := K.polarProjectionBody hK
  have hL0 : (0 : E) ∈ interior (L : Set E) := K.zero_mem_interior_polarProjectionBody hK
  have hL_int : (interior (L : Set E)).Nonempty := ⟨0, hL0⟩
  have hvolL_pos : 0 < volume.real (L : Set E) := volume_real_pos_of_interior_nonempty hL_int
  have hmix_eq :
      Convex.mixedVolume (Fin.cons (L.centroidBody : Set E) (fun _ : Fin m ↦ (K : Set E))) =
        2 / (((m + 1 : ℕ) : ℝ) + 1) := by
    rw [Convex.mixedVolume_eq_inv_mul_integral_mixedSurfaceAreaMeasure,
      show (fun u : Metric.sphere (0 : E) 1 ↦ L.centroidBody.innerSupportFun u.1) =
          fun u ↦ (volume.real (L : Set E))⁻¹ * ∫ x in (L : Set E), |⟪x, u.1⟫| from
        funext fun u ↦ by rw [innerSupportFun_centroidBody, centroidSupportFun_def],
      integral_const_mul]
    let μS : Measure (Metric.sphere (0 : E) 1) :=
      Convex.mixedSurfaceAreaMeasure (fun _ : Fin m ↦ K)
    let μL : Measure E := volume.restrict (L : Set E)
    have _ : IsFiniteMeasure μL := ⟨by simp [μL, L.isCompact.measure_lt_top]⟩
    have hfub : ∫ u : Metric.sphere (0 : E) 1, (∫ x : E, |⟪x, u.1⟫| ∂μL) ∂μS =
        ∫ x : E, (∫ u : Metric.sphere (0 : E) 1, |⟪x, u.1⟫| ∂μS) ∂μL := by
      refine integral_integral_swap
        (f := fun (u : Metric.sphere (0 : E) 1) (x : E) ↦ |⟪x, u.1⟫|) ?_
      have hcont : Continuous (fun p : Metric.sphere (0 : E) 1 × E ↦ |⟪p.2, p.1.1⟫|) :=
        (continuous_snd.inner (continuous_subtype_val.comp continuous_fst)).abs
      obtain ⟨R, hR⟩ := L.isCompact.isBounded.subset_closedBall (0 : E)
      refine Integrable.mono' (integrable_const (μ := μS.prod μL) R)
        hcont.aestronglyMeasurable ?_
      have hmem : ∀ᵐ p : Metric.sphere (0 : E) 1 × E ∂(μS.prod μL), p.2 ∈ (L : Set E) := by
        rw [Measure.ae_prod_iff_ae_ae (L.isClosed.measurableSet.preimage measurable_snd)]
        exact Eventually.of_forall fun _ ↦ ae_restrict_mem L.isClosed.measurableSet
      filter_upwards [hmem] with p hp
      change ‖|⟪p.2, p.1.1⟫|‖ ≤ R
      rw [Real.norm_eq_abs, abs_abs]
      calc |⟪p.2, p.1.1⟫| ≤ ‖p.2‖ * ‖p.1.1‖ := abs_real_inner_le_norm _ _
        _ ≤ R * 1 := by
            rw [norm_eq_of_mem_sphere p.1]; gcongr; exact mem_closedBall_zero_iff.mp (hR hp)
        _ = R := mul_one _
    change (((m : ℝ) + 1)⁻¹) * ((volume.real (L : Set E))⁻¹ *
      ∫ u : Metric.sphere (0 : E) 1, (∫ x : E, |⟪x, u.1⟫| ∂μL) ∂μS) = _
    rw [hfub]
    have hinner (x : E) : ∫ u : Metric.sphere (0 : E) 1, |⟪x, u.1⟫| ∂μS =
        2 * gauge (L : Set E) x := by
      rw [integral_abs_inner_mixedSurfaceAreaMeasure_const K x,
        K.gauge_polarProjectionBody_eq_projArea hK x]
    simp_rw [hinner]
    change (((m : ℝ) + 1)⁻¹) * ((volume.real (L : Set E))⁻¹ *
      ∫ x in (L : Set E), 2 * gauge (L : Set E) x) = _
    rw [integral_const_mul, integral_gauge_eq_div_add_one_mul_volume_real_aux L hL0,
      finrank_euclideanSpace_fin]
    push_cast
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have hm2 : (m : ℝ) + 1 + 1 ≠ 0 := by positivity
    field_simp [hm1, hm2, hvolL_pos.ne']
  have hmink := minkowski_first_inequality_aux K L.centroidBody hK
  rw [hmix_eq] at hmink
  have _ : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  have hbp := busemann_petty_centroid_inequality hL_int
  rw [finrank_euclideanSpace_fin, Nat.add_sub_cancel] at hbp
  set c : ℝ := 2 * unitBallVol m / ((((m + 1 : ℕ) : ℝ) + 1) * unitBallVol (m + 1))
  have hc_pos : 0 < c := by
    have := unitBallVol_pos m; have := unitBallVol_pos (m + 1); positivity
  have hcomb : c ^ (m + 1) * (volume.real (K : Set E) ^ m * volume.real (L : Set E)) ≤
      (2 / (((m + 1 : ℕ) : ℝ) + 1)) ^ (m + 1) :=
    calc c ^ (m + 1) * (volume.real (K : Set E) ^ m * volume.real (L : Set E))
        = volume.real (K : Set E) ^ m * (c ^ (m + 1) * volume.real (L : Set E)) := by ring
      _ ≤ volume.real (K : Set E) ^ m * volume.real (L.centroidBody : Set E) :=
          mul_le_mul_of_nonneg_left hbp (pow_nonneg measureReal_nonneg _)
      _ ≤ (2 / (((m + 1 : ℕ) : ℝ) + 1)) ^ (m + 1) := hmink
  have hratio : (2 / (((m + 1 : ℕ) : ℝ) + 1)) ^ (m + 1) / c ^ (m + 1) =
      (unitBallVol (m + 1) / unitBallVol m) ^ (m + 1) := by
    rw [← div_pow]; congr 1; dsimp [c]
    have h1 : unitBallVol m ≠ 0 := (unitBallVol_pos m).ne'
    have h2 : unitBallVol (m + 1) ≠ 0 := (unitBallVol_pos (m + 1)).ne'
    have h3 : ((m + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    field_simp [h1, h2, h3]
  rw [Nat.add_sub_cancel, ← hratio, le_div_iff₀' (pow_pos hc_pos (m + 1))]
  exact hcomb

private lemma projArea_map_linearIsometryEquiv_aux {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (U : E ≃ₗᵢ[ℝ] F) (K : ConvexBody E) (u : E) :
    (K.map U.toContinuousLinearEquiv.toContinuousLinearMap).projArea (U u) = K.projArea u := by
  rw [projArea_def, projArea_def, U.norm_map]; congr 1
  have horth : (ℝ ∙ u)ᗮ.map U.toLinearEquiv.toLinearMap = (ℝ ∙ U u)ᗮ := by
    ext y; simp only [Submodule.mem_map, Submodule.mem_orthogonal_singleton_iff_inner_right,
      LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ by rw [← hxy, U.inner_map_map, hx], fun hy ↦
      ⟨U.symm y, by rw [← U.inner_map_map, U.apply_symm_apply, hy], U.apply_symm_apply y⟩⟩
  let V : (ℝ ∙ u)ᗮ ≃ₗᵢ[ℝ] (ℝ ∙ U u)ᗮ :=
    { toFun := fun x ↦ ⟨U x, by rw [← horth]; exact ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y ↦ ⟨U.symm y, by
        have hy : (y : F) ∈ (ℝ ∙ u)ᗮ.map U.toLinearEquiv.toLinearMap := horth.symm ▸ y.2
        rcases hy with ⟨x, hx, hxy⟩
        rwa [show U.symm (y : F) = x from by rw [← hxy]; exact U.symm_apply_apply x]⟩
      map_add' := fun x y ↦ Subtype.ext (map_add U x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (map_smul U c x.1)
      left_inv := fun x ↦ Subtype.ext (U.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (U.apply_symm_apply y.1)
      norm_map' := fun x ↦ U.norm_map x.1 }
  have hstar (x : E) : U ((ℝ ∙ u)ᗮ.starProjection x) = (ℝ ∙ U u)ᗮ.starProjection (U x) := by
    have hm : U ((ℝ ∙ u)ᗮ.starProjection x) ∈ (ℝ ∙ U u)ᗮ := by
      rw [← horth]; exact ⟨_, Submodule.starProjection_apply_mem _ x, rfl⟩
    have ho : U x - U ((ℝ ∙ u)ᗮ.starProjection x) ∈ ((ℝ ∙ U u)ᗮ)ᗮ := by
      rw [← map_sub, Submodule.orthogonal_orthogonal,
        show (ℝ ∙ U u) = (ℝ ∙ u).map U.toLinearEquiv.toLinearMap by
          rw [Submodule.map_span, Set.image_singleton]; rfl]
      exact ⟨x - (ℝ ∙ u)ᗮ.starProjection x, by
        have := (ℝ ∙ u)ᗮ.sub_starProjection_mem_orthogonal x
        rwa [Submodule.orthogonal_orthogonal] at this, rfl⟩
    have hdiff : (ℝ ∙ U u)ᗮ.starProjection (U x) - U ((ℝ ∙ u)ᗮ.starProjection x) ∈
        (ℝ ∙ U u)ᗮ ⊓ ((ℝ ∙ U u)ᗮ)ᗮ :=
      ⟨(ℝ ∙ U u)ᗮ.sub_mem (Submodule.starProjection_apply_mem _ _) hm, by
        rw [show (ℝ ∙ U u)ᗮ.starProjection (U x) - U ((ℝ ∙ u)ᗮ.starProjection x) =
            (U x - U ((ℝ ∙ u)ᗮ.starProjection x)) - (U x - (ℝ ∙ U u)ᗮ.starProjection (U x)) by abel]
        exact ((ℝ ∙ U u)ᗮ)ᗮ.sub_mem ho ((ℝ ∙ U u)ᗮ.sub_starProjection_mem_orthogonal (U x))⟩
    rw [inf_orthogonal_eq_bot, Submodule.mem_bot] at hdiff; exact (sub_eq_zero.mp hdiff).symm
  have hpre : V.symm.toMeasurableEquiv ⁻¹'
      (Subtype.val ⁻¹' ((ℝ ∙ u)ᗮ.starProjection '' (K : Set E))) =
      Subtype.val ⁻¹' ((ℝ ∙ U u)ᗮ.starProjection ''
        ((K.map U.toContinuousLinearEquiv.toContinuousLinearMap : ConvexBody F) : Set F)) := by
    ext y; simp only [Set.mem_preimage, LinearIsometryEquiv.coe_toMeasurableEquiv, Set.mem_image,
      coe_map, ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦
        ⟨U x, ⟨x, hx, rfl⟩, by rw [← hstar x, hxy]; exact U.apply_symm_apply _⟩,
      fun ⟨_, ⟨x, hx, rfl⟩, hxy⟩ ↦ ⟨x, hx, by
        change (ℝ ∙ u)ᗮ.starProjection x = U.symm (y : F)
        apply U.injective; rw [U.apply_symm_apply, hstar x, hxy]⟩⟩
  rw [← hpre, measureReal_def, measureReal_def,
    V.symm.measurePreserving.measure_preimage_equiv (f := V.symm.toMeasurableEquiv)]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Petty's Projection Inequality** (`\label{thm:cai-petty-projection}` (ii)):
for every convex body `K : ConvexBody E` with nonempty interior in a real inner product space `E`
of dimension `n = finrank ℝ E ≥ 1`,
`volume.real K ^ (n - 1) * volume.real (K.polarProjectionBody hK) ≤ (ω_n / ω_{n-1}) ^ n`. -/
theorem petty_projection_inequality [Nontrivial E]
    {K : ConvexBody E} (hK : (interior (K : Set E)).Nonempty) :
    volume.real (K : Set E) ^ (finrank ℝ E - 1) *
        volume.real (K.polarProjectionBody hK : Set E) ≤
      (unitBallVol (finrank ℝ E) / unitBallVol (finrank ℝ E - 1)) ^ finrank ℝ E := by
  let F := EuclideanSpace ℝ (Fin (finrank ℝ E))
  let U : E ≃ₗᵢ[ℝ] F := (stdOrthonormalBasis ℝ E).repr
  let K' : ConvexBody F := K.map U.toContinuousLinearEquiv.toContinuousLinearMap
  have hK' : (interior (K' : Set F)).Nonempty := by
    obtain ⟨x, hx⟩ := hK; refine ⟨U x, ?_⟩
    rw [coe_map]; change U x ∈ interior (U.toHomeomorph '' (K : Set E))
    rw [← U.toHomeomorph.image_interior]; exact ⟨x, hx, rfl⟩
  have hvolK : volume.real (K' : Set F) = volume.real (K : Set E) := by
    dsimp only [K']; rw [coe_map]; exact volume_real_map_linearIsometryEquiv U (K : Set E)
  have hpol_eq : (K'.polarProjectionBody hK' : Set F) =
      U.symm.toMeasurableEquiv ⁻¹' (K.polarProjectionBody hK : Set E) := by
    ext y
    simp only [coe_polarProjectionBody, Set.mem_ofPred_eq, Set.mem_preimage,
      LinearIsometryEquiv.coe_toMeasurableEquiv]
    have hpa := projArea_map_linearIsometryEquiv_aux U K (U.symm y)
    rw [U.apply_symm_apply] at hpa; exact hpa ▸ Iff.rfl
  have hvolP : volume.real (K'.polarProjectionBody hK' : Set F) =
      volume.real (K.polarProjectionBody hK : Set E) := by
    rw [hpol_eq, measureReal_def, measureReal_def,
      U.symm.measurePreserving.measure_preimage_equiv (f := U.symm.toMeasurableEquiv)]
  rw [← hvolK, ← hvolP]
  exact petty_projection_inequality_euclidean finrank_pos hK'

/-- **Equality for closed Euclidean balls in Petty's projection inequality**:
in positive dimension (`[Nontrivial E]`), for every `r > 0`, `closedBall 0 r` attains exact
equality in `petty_projection_inequality`. -/
theorem petty_projection_eq_closedBall [Nontrivial E] {r : ℝ} (hr : 0 < r) :
    let B := closedBall (0 : E) _ hr.le
    let hB : (interior (B : Set E)).Nonempty := by
      refine ⟨0, ?_⟩
      rw [coe_closedBall]; exact mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds 0 hr)
    volume.real (B : Set E) ^ (finrank ℝ E - 1) *
        volume.real (B.polarProjectionBody hB : Set E) =
      (unitBallVol (finrank ℝ E) / unitBallVol (finrank ℝ E - 1)) ^ finrank ℝ E := by
  intro B hB
  set n : ℕ := finrank ℝ E
  have hn1 : 1 ≤ n := finrank_pos
  have hω_nm1 : Real.pi ^ (((n - 1 : ℕ) : ℝ) / 2) /
      Real.Gamma (((n - 1 : ℕ) : ℝ) / 2 + 1) = unitBallVol (n - 1) := by
    rw [unitBallVol_def, TauCeti.volume_real_unitBall, finrank_euclideanSpace_fin]
  have hproj (u : E) : B.projArea u = ‖u‖ * (r ^ (n - 1) * unitBallVol (n - 1)) := by
    rw [projArea_closedBall (0 : E) hr.le u, hω_nm1]
  have hc_pos : 0 < r ^ (n - 1) * unitBallVol (n - 1) :=
    mul_pos (pow_pos hr _) (unitBallVol_pos _)
  have hpol : (B.polarProjectionBody hB : Set E) =
      Metric.closedBall (0 : E) (r ^ (n - 1) * unitBallVol (n - 1))⁻¹ := by
    ext x
    rw [coe_polarProjectionBody, Set.mem_ofPred_eq, hproj x, mem_closedBall_zero_iff,
      ← one_div, le_div_iff₀ hc_pos]
  rw [hpol, coe_closedBall,
    Measure.addHaar_real_closedBall' volume (0 : E) hr.le,
    Measure.addHaar_real_closedBall' volume (0 : E) (inv_nonneg.mpr hc_pos.le),
    volume_real_closedBall_zero_one_eq_unitBallVol,
    mul_pow, inv_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm n (n - 1), div_pow]
  have h1 : (r ^ ((n - 1) * n)) ≠ 0 := (pow_pos hr _).ne'
  have hpow : unitBallVol n ^ (n - 1) * unitBallVol n = unitBallVol n ^ n := by
    rw [← pow_succ, Nat.sub_add_cancel hn1]
  calc (r ^ ((n - 1) * n) * unitBallVol n ^ (n - 1)) *
        ((r ^ ((n - 1) * n) * unitBallVol (n - 1) ^ n)⁻¹ * unitBallVol n)
      = (r ^ ((n - 1) * n) * (r ^ ((n - 1) * n))⁻¹) *
          ((unitBallVol n ^ (n - 1) * unitBallVol n) / unitBallVol (n - 1) ^ n) := by
          rw [mul_inv]; ring
    _ = unitBallVol n ^ n / unitBallVol (n - 1) ^ n := by
          rw [mul_inv_cancel₀ h1, one_mul, hpow]

/-- **Strict planar witness for Petty's projection inequality**: for the unit square
`Q₂ = euclideanUnitCube 2` in `EuclideanSpace ℝ (Fin 2)`, we have `vol(Q₂) = 4`,
`vol(Π* Q₂) = 1/2`, and hence `vol(Q₂) * vol(Π* Q₂) = 2 < π² / 4 = (ω₂ / ω₁)²`. -/
theorem petty_projection_strict_euclideanUnitCube_two :
    let Q := euclideanUnitCube 2
    let hQ : (interior (Q : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty :=
      ⟨0, zero_mem_interior_euclideanUnitCube 2⟩
    volume.real (Q : Set (EuclideanSpace ℝ (Fin 2))) ^ (2 - 1) *
        volume.real (Q.polarProjectionBody hQ : Set (EuclideanSpace ℝ (Fin 2))) = 2 ∧
      volume.real (Q : Set (EuclideanSpace ℝ (Fin 2))) ^ (2 - 1) *
        volume.real (Q.polarProjectionBody hQ : Set (EuclideanSpace ℝ (Fin 2))) <
      (unitBallVol 2 / unitBallVol (2 - 1)) ^ 2 := by
  intro Q hQ
  have hQ_eq : Q = linfUnitBall 2 := by
    ext x; simp only [Q, SetLike.mem_coe, mem_euclideanUnitCube, mem_linfUnitBall]
  have hvolQ : volume.real (Q : Set (EuclideanSpace ℝ (Fin 2))) = 4 := by
    rw [volume_real_euclideanUnitCube]; norm_num
  have hprojQ (u : EuclideanSpace ℝ (Fin 2)) : Q.projArea u = 2 * (|u 0| + |u 1|) := by
    have h1 := lpProjectionSupport_rpow_linfUnitBall 2 one_pos u
    rw [Real.rpow_one, lpProjectionSupport_one_eq_projArea (linfUnitBall 2)
      (zero_mem_interior_linfUnitBall 2) u, Fin.sum_univ_two, Real.rpow_one, Real.rpow_one] at h1
    rw [hQ_eq, h1]; norm_num
  have hpolQ : (Q.polarProjectionBody hQ : Set (EuclideanSpace ℝ (Fin 2))) =
      ((1 / 2 : ℝ) • euclideanUnitCrosspolytope 2 : ConvexBody (EuclideanSpace ℝ (Fin 2))) := by
    ext x
    rw [coe_polarProjectionBody, Set.mem_ofPred_eq, hprojQ x, coe_smul,
      Set.mem_smul_set_iff_inv_smul_mem₀ (by norm_num : (1 / 2 : ℝ) ≠ 0),
      SetLike.mem_coe, mem_euclideanUnitCrosspolytope, Fin.sum_univ_two]
    simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, one_div, inv_inv,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    constructor <;> intro h <;> linarith
  have hvolP : volume.real (Q.polarProjectionBody hQ : Set (EuclideanSpace ℝ (Fin 2))) = 1 / 2 := by
    rw [hpolQ, coe_smul, measureReal_def,
      Measure.addHaar_smul_of_nonneg volume (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← measureReal_def,
      volume_real_euclideanUnitCrosspolytope, finrank_euclideanSpace_fin]
    norm_num
  have hprod : volume.real (Q : Set (EuclideanSpace ℝ (Fin 2))) ^ (2 - 1) *
      volume.real (Q.polarProjectionBody hQ : Set (EuclideanSpace ℝ (Fin 2))) = 2 := by
    rw [hvolQ, hvolP]; norm_num
  refine ⟨hprod, ?_⟩
  rw [hprod]
  have hω2 : unitBallVol 2 = Real.pi := by
    rw [unitBallVol_def, TauCeti.volume_real_unitBall, finrank_euclideanSpace_fin]
    norm_num [Real.Gamma_two]
  rw [show 2 - 1 = 1 from rfl, hω2, unitBallVol_one]
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  nlinarith

end PettyProjection

end ConvexBody

end
