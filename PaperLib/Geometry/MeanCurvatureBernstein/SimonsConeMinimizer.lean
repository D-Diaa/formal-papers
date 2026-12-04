module

public import PaperLib.Geometry.MeanCurvatureBernstein.SimonsConeCalibration
public import PaperLib.Geometry.MeasureTheory.DeGiorgiStructure.GaussGreen
public import PaperLib.Geometry.MeasureTheory.WeightedPerimeter.Basic

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Hausdorff
import TauCeti.Analysis.BoundedVariation.BlowUp
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Global Perimeter Minimality of Solid Simons Cones in Dimensions `n ≥ 8`

This module combines the regularized De Philippis--Paolini sub-calibration field from
`PaperLib.Geometry.MeanCurvatureBernstein.SimonsConeCalibration` with the De Giorgi--Gauss--Green
formula and codimension-two Hausdorff nullity of the singular locus to prove under standard Lean
axioms that for every `n ≥ 8`, `MeasureTheory.solidSimonsCone n` is a global De Giorgi perimeter
minimizer in `ℝⁿ` with `0 ∈ perimeterSupport ⊤ (solidSimonsCone n)` that does not agree
Lebesgue-a.e. with any open half-space `{z ∈ ℝⁿ | ⟪z, ν⟫ < c}`.

## Main declarations

* `MeasureTheory.zero_mem_perimeterSupport_solidSimonsCone`
* `MeasureTheory.isPerimeterMinimizerOn_solidSimonsCone`
* `MeasureTheory.not_ae_eq_halfSpace_solidSimonsCone`
-/

public section

noncomputable section

namespace MeasureTheory

open Filter Function InnerProductSpace Metric Module Set TestFunction TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal NNReal RealInnerProductSpace symmDiff

section SingularSetAndNormal

private lemma euclideanHausdorffMeasure_singularSet_eq_zero {n : ℕ} (hn : 8 ≤ n) :
    μHE[n - 1] {z : EuclideanSpace ℝ (Fin n) | simonsPosQuad n z + simonsNegQuad n z = 0} = 0 := by
  rw [Measure.euclideanHausdorffMeasure_eq_zero_iff]
  set m := n - 1
  have hm_ge : 7 ≤ m := by omega
  have hm_pos : 1 ≤ m := by omega
  let S : Set (Fin m → ℝ) := {w | w ⟨0, hm_pos⟩ = 0}
  have hS_vol : (volume : Measure (Fin m → ℝ)) S = 0 := by
    let k := m - 1
    have hk_eq : k + 1 = m := Nat.sub_add_cancel hm_pos
    let e_cong := MeasurableEquiv.piCongrLeft (fun _ : Fin (k + 1) ↦ ℝ) (finCongr hk_eq.symm)
    have hmp_cong : MeasurePreserving e_cong volume volume :=
      volume_measurePreserving_piCongrLeft (fun _ : Fin (k + 1) ↦ ℝ) (finCongr hk_eq.symm)
    let e_split := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0
    have hmp_split : MeasurePreserving e_split volume (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0
    let e := e_cong.trans e_split
    have hmp : MeasurePreserving e volume (volume.prod volume) := hmp_split.comp hmp_cong
    have hpre : S ⊆ e ⁻¹' (({(0 : ℝ)} : Set ℝ) ×ˢ Set.univ) := by
      intro w hw
      simp only [mem_preimage, mem_prod, mem_singleton_iff, mem_univ, and_true, e, e_cong,
        e_split, MeasurableEquiv.trans_apply]
      exact hw
    refine measure_mono_null hpre ?_
    rw [hmp.measure_preimage (measurableSet_singleton 0 |>.prod MeasurableSet.univ
      ).nullMeasurableSet, Measure.prod_prod, Real.volume_singleton, zero_mul]
  let f : (Fin m → ℝ) → EuclideanSpace ℝ (Fin n) := fun w ↦
    WithLp.toLp 2 (fun i : Fin n ↦
      if hi : i.val = 0 then 0 else w ⟨i.val - 1, by omega⟩)
  have hf_lip : LipschitzWith (Real.toNNReal (Real.sqrt (n : ℝ))) f := by
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _), dist_eq_norm, dist_eq_norm]
    have hsq : ‖f u - f v‖ ^ 2 ≤ (n : ℝ) * ‖u - v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc (∑ i : Fin n, ‖(f u - f v) i‖ ^ 2)
          ≤ ∑ _i : Fin n, ‖u - v‖ ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            by_cases hi0 : i.val = 0
            · simp [f, hi0]
            · simp only [f, PiLp.sub_apply, hi0, ↓reduceDIte]
              exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (u - v) _) 2
        _ = (n : ℝ) * ‖u - v‖ ^ 2 := by simp
    have hrhs : (Real.sqrt (n : ℝ) * ‖u - v‖) ^ 2 = (n : ℝ) * ‖u - v‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    exact (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp (hsq.trans_eq hrhs.symm)
  have hsub : {z : EuclideanSpace ℝ (Fin n) | simonsPosQuad n z + simonsNegQuad n z = 0} ⊆
      f '' S := by
    intro z hz
    have hp0 : simonsPosQuad n z = 0 := by
      have hp := simonsPosQuad_nonneg n z
      have hq := simonsNegQuad_nonneg n z
      change simonsPosQuad n z + simonsNegQuad n z = 0 at hz
      linarith
    have hz_coord0 (j : Fin n) (hj4 : j.val < 4) : z j = 0 := by
      have hle : (if j.val < 4 then z j ^ 2 else 0) ≤ simonsPosQuad n z := by
        rw [simonsPosQuad_def]
        exact Finset.single_le_sum (f := fun k : Fin n ↦ if k.val < 4 then z k ^ 2 else 0)
          (fun k _ ↦ by by_cases h : k.val < 4 <;> simp [h, sq_nonneg]) (Finset.mem_univ j)
      simp only [hj4, ↓reduceIte, hp0] at hle
      nlinarith [sq_nonneg (z j)]
    let w : Fin m → ℝ := fun k ↦ z ⟨k.val + 1, by omega⟩
    refine ⟨w, ?_, ?_⟩
    · change z ⟨1, by omega⟩ = 0
      exact hz_coord0 ⟨1, by omega⟩ (by norm_num)
    · apply PiLp.ext
      intro i
      by_cases hi0 : i.val = 0
      · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
        rw [hi_eq]
        simp [f, hz_coord0 ⟨0, by omega⟩ (by norm_num)]
      · change (if hi : i.val = 0 then (0 : ℝ) else w ⟨i.val - 1, _⟩) = z i
        simp only [hi0, ↓reduceDIte, w]
        have hi1 : (⟨i.val - 1 + 1, by omega⟩ : Fin n) = i := by
          apply Fin.ext
          dsimp
          omega
        exact congrArg (fun k : Fin n ↦ z k) hi1
  have himg0 : (μH[(m : ℝ)] : Measure (EuclideanSpace ℝ (Fin n))) (f '' S) = 0 := by
    have hle := hf_lip.hausdorffMeasure_image_le (Nat.cast_nonneg m) S
    have hpi : (μH[(m : ℝ)] : Measure (Fin m → ℝ)) = volume := by
      simpa using (MeasureTheory.hausdorffMeasure_pi_real (ι := Fin m))
    rw [hpi, hS_vol, mul_zero] at hle
    exact nonpos_iff_eq_zero.mp hle
  exact measure_mono_null hsub himg0

private lemma simonsPosQuad_eq_simonsNegQuad_of_mem_reducedBoundary {n : ℕ}
    {z : EuclideanSpace ℝ (Fin n)}
    (hz : z ∈ TauCeti.reducedBoundary volume (⊤ : Opens _) (solidSimonsCone n)) :
    simonsPosQuad n z = simonsNegQuad n z := by
  have hps := TauCeti.reducedBoundary_subset_perimeterSupport hz
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hz_mem : z ∈ solidSimonsCone n := by rw [solidSimonsCone_def]; exact hlt
    obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp (isOpen_solidSimonsCone n) z hz_mem
    have hempty : ball z r \ solidSimonsCone n = ∅ :=
      Set.sdiff_eq_empty.mpr hball
    have hpos := (hps.2 r hr_pos).2
    rw [hempty, measure_empty] at hpos
    exact lt_irrefl 0 hpos
  · have hopen_gt : IsOpen {w : EuclideanSpace ℝ (Fin n) | simonsNegQuad n w < simonsPosQuad n w} :=
      isOpen_lt (contDiff_simonsNegQuad n (k := 0)).continuous
        (contDiff_simonsPosQuad n (k := 0)).continuous
    obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hopen_gt z hgt
    have hempty : solidSimonsCone n ∩ ball z r = ∅ := by
      ext w; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
      intro hwE hwB
      rw [solidSimonsCone_def, mem_ofPred] at hwE
      have h2 : simonsNegQuad n w < simonsPosQuad n w := hball hwB
      linarith
    have hpos := (hps.2 r hr_pos).1
    rw [hempty, measure_empty] at hpos
    exact lt_irrefl 0 hpos

private lemma outerNormal_solidSimonsCone_of_pos {n : ℕ} (hn : 8 ≤ n)
    {z : EuclideanSpace ℝ (Fin n)}
    (hz : z ∈ TauCeti.reducedBoundary volume (⊤ : Opens _) (solidSimonsCone n))
    (hq_pos : 0 < simonsPosQuad n z + simonsNegQuad n z) :
    TauCeti.outerNormal volume (⊤ : Opens _) (solidSimonsCone n) z =
      ((simonsPosQuad n z ^ 3 + simonsNegQuad n z ^ 3) ^ (-(1 / 2 : ℝ))) • simonsNumVec n z := by
  have heq_pq := simonsPosQuad_eq_simonsNegQuad_of_mem_reducedBoundary hz
  set a := simonsPosQuad n z
  have ha_pos : 0 < a := by linarith
  have hD_eq : simonsPosQuad n z ^ 3 + simonsNegQuad n z ^ 3 = 2 * a ^ 3 := by
    rw [← heq_pq]; ring
  have hD_pos : 0 < simonsPosQuad n z ^ 3 + simonsNegQuad n z ^ 3 := by
    rw [hD_eq]; positivity
  set Y : EuclideanSpace ℝ (Fin n) :=
    ((simonsPosQuad n z ^ 3 + simonsNegQuad n z ^ 3) ^ (-(1 / 2 : ℝ))) • simonsNumVec n z
  have hY_norm : ‖Y‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one]
    dsimp only [Y]
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_sq_simonsNumVec,
      ← Real.rpow_natCast _ 2, ← Real.rpow_mul hD_pos.le,
      show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by push_cast; ring, Real.rpow_neg_one,
      inv_mul_cancel₀ hD_pos.ne', one_pow]
  set ν := TauCeti.outerNormal volume (⊤ : Opens _) (solidSimonsCone n) z
  have hν_norm : ‖ν‖ = 1 := TauCeti.norm_outerNormal hz
  by_contra hne
  have hinner_lt1 : ⟪ν, Y⟫ < 1 := by
    have hle : ⟪ν, Y⟫ ≤ 1 := (real_inner_le_norm ν Y).trans (by rw [hν_norm, hY_norm, mul_one])
    refine lt_of_le_of_ne hle fun heq ↦ hne ?_
    have hsq0 : ‖ν - Y‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm ν Y,
        hν_norm, hY_norm, heq]
      ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))
  let w₀ : EuclideanSpace ℝ (Fin n) := Y - ν
  set c₀ : ℝ := (1 - ⟪ν, Y⟫) / 2
  have hc₀_pos : 0 < c₀ := half_pos (sub_pos.mpr hinner_lt1)
  have hw₀_Y : ⟪w₀, Y⟫ = 2 * c₀ := by
    dsimp only [w₀, c₀]
    rw [inner_sub_left, real_inner_self_eq_norm_sq, hY_norm, real_inner_comm]; ring
  have hw₀_ν : ⟪w₀, ν⟫ = -2 * c₀ := by
    dsimp only [w₀, c₀]
    rw [inner_sub_left, real_inner_self_eq_norm_sq, hν_norm, real_inner_comm]; ring
  let B : Set (EuclideanSpace ℝ (Fin n)) := ball w₀ c₀
  have hB_sub_K : B ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) (‖w₀‖ + c₀) := by
    intro w hw
    rw [mem_ball, dist_eq_norm] at hw
    rw [mem_closedBall_zero_iff]
    calc ‖w‖ = ‖(w - w₀) + w₀‖ := by congr 1; abel
      _ ≤ ‖w - w₀‖ + ‖w₀‖ := norm_add_le _ _
      _ ≤ ‖w₀‖ + c₀ := by linarith
  have hKc : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin n)) (‖w₀‖ + c₀)) :=
    isCompact_closedBall 0 (‖w₀‖ + c₀)
  have hdim2 : 2 ≤ finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [finrank_euclideanSpace_fin]; omega
  have htend := TauCeti.tendsto_measure_preimage_add_smul_symmDiff_setOf_inner_lt_inter
    hdim2 hz hKc
  set κ : ℝ := (simonsPosQuad n z ^ 3 + simonsNegQuad n z ^ 3) ^ (1 / 2 : ℝ) / a
  have hκ_pos : 0 < κ := div_pos (Real.rpow_pos_of_pos hD_pos _) ha_pos
  have htaylor (r : ℝ) (w : EuclideanSpace ℝ (Fin n)) :
      (simonsPosQuad n (z + r • w) - simonsNegQuad n (z + r • w)) =
        2 * κ * r * ⟪w, Y⟫ + r ^ 2 * (simonsPosQuad n w - simonsNegQuad n w) := by
    have hp_exp : simonsPosQuad n (z + r • w) =
        simonsPosQuad n z + 2 * r * (∑ i : Fin n, if i.val < 4 then z i * w i else 0) +
          r ^ 2 * simonsPosQuad n w := by
      simp only [simonsPosQuad_def, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with h4
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      · ring
    have hq_exp : simonsNegQuad n (z + r • w) =
        simonsNegQuad n z +
          2 * r * (∑ i : Fin n, if 4 ≤ i.val ∧ i.val < 8 then z i * w i else 0) +
          r ^ 2 * simonsNegQuad n w := by
      simp only [simonsNegQuad_def, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with h48
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      · ring
    have hinner_Y :
        ⟪w, Y⟫ = (simonsPosQuad n z ^ 3 + simonsNegQuad n z ^ 3) ^ (-(1 / 2 : ℝ)) * a *
          ((∑ i : Fin n, if i.val < 4 then z i * w i else 0) -
            (∑ i : Fin n, if 4 ≤ i.val ∧ i.val < 8 then z i * w i else 0)) := by
      dsimp only [Y]
      rw [real_inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      have hsum_eq :
          (∑ i : Fin n, simonsNumVec n z i * w i) =
            a * ((∑ i : Fin n, if i.val < 4 then z i * w i else 0) -
              (∑ i : Fin n, if 4 ≤ i.val ∧ i.val < 8 then z i * w i else 0)) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases h4 : i.val < 4
        · have hn48 : ¬ (4 ≤ i.val ∧ i.val < 8) := by omega
          simp [simonsNumVec_def, h4, hn48, a]; ring
        · by_cases h8 : i.val < 8
          · have h48 : 4 ≤ i.val ∧ i.val < 8 := ⟨by omega, h8⟩
            simp [simonsNumVec_def, h4, h8, h48, ← heq_pq, a]; ring
          · simp [simonsNumVec_def, h4, h8]
      simp only [star_trivial]
      rw [hsum_eq]; ring
    have hκ_cancel : κ * ((simonsPosQuad n z ^ 3 + simonsNegQuad n z ^ 3) ^ (-(1 / 2 : ℝ)) * a) =
        1 := by
      dsimp only [κ]
      have hrp : (simonsPosQuad n z ^ 3 + simonsNegQuad n z ^ 3) ^ (1 / 2 : ℝ) *
          (simonsPosQuad n z ^ 3 + simonsNegQuad n z ^ 3) ^ (-(1 / 2 : ℝ)) = 1 := by
        rw [← Real.rpow_add hD_pos, add_neg_cancel, Real.rpow_zero]
      calc (simonsPosQuad n z ^ 3 + simonsNegQuad n z ^ 3) ^ (1 / 2 : ℝ) / a *
            ((simonsPosQuad n z ^ 3 + simonsNegQuad n z ^ 3) ^ (-(1 / 2 : ℝ)) * a)
          = ((simonsPosQuad n z ^ 3 + simonsNegQuad n z ^ 3) ^ (1 / 2 : ℝ) *
              (simonsPosQuad n z ^ 3 + simonsNegQuad n z ^ 3) ^ (-(1 / 2 : ℝ))) *
              (a / a) := by ring
        _ = 1 := by rw [hrp, div_self ha_pos.ne', mul_one]
    rw [hp_exp, hq_exp, ← heq_pq, hinner_Y]
    calc (a + 2 * r * (∑ i : Fin n, if i.val < 4 then z i * w i else 0) +
            r ^ 2 * simonsPosQuad n w) -
          (a + 2 * r * (∑ i : Fin n, if 4 ≤ i.val ∧ i.val < 8 then z i * w i else 0) +
            r ^ 2 * simonsNegQuad n w)
        = 2 * r * (κ * ((simonsPosQuad n z ^ 3 + simonsNegQuad n z ^ 3) ^ (-(1 / 2 : ℝ)) * a)) *
            ((∑ i : Fin n, if i.val < 4 then z i * w i else 0) -
              (∑ i : Fin n, if 4 ≤ i.val ∧ i.val < 8 then z i * w i else 0)) +
            r ^ 2 * (simonsPosQuad n w - simonsNegQuad n w) := by
            rw [hκ_cancel]; ring
      _ = 2 * κ * r * ((simonsPosQuad n z ^ 3 + simonsNegQuad n z ^ 3) ^ (-(1 / 2 : ℝ)) * a *
            ((∑ i : Fin n, if i.val < 4 then z i * w i else 0) -
              (∑ i : Fin n, if 4 ≤ i.val ∧ i.val < 8 then z i * w i else 0))) +
            r ^ 2 * (simonsPosQuad n w - simonsNegQuad n w) := by ring
  set M := ‖w₀‖ + c₀
  let r₀ : ℝ := 2 * κ * c₀ / (M ^ 2 + 1)
  have hr₀_pos : 0 < r₀ := by positivity
  have hB_in_diff : ∀ r ∈ Ioo (0 : ℝ) r₀,
      B ⊆ (((fun y ↦ z + r • y) ⁻¹' solidSimonsCone n) ∆ {y | ⟪y, ν⟫ < 0}) ∩
        closedBall 0 (‖w₀‖ + c₀) := by
    intro r ⟨hr_pos, hr_lt⟩ w hwB
    refine ⟨Or.inr ⟨?_, ?_⟩, hB_sub_K hwB⟩
    · change ⟪w, ν⟫ < 0
      have hsub_norm : ‖w - w₀‖ < c₀ := by rwa [mem_ball, dist_eq_norm] at hwB
      have hdiff_in : |⟪w - w₀, ν⟫| ≤ ‖w - w₀‖ := by
        simpa [hν_norm] using abs_real_inner_le_norm (w - w₀) ν
      have h1 : ⟪w, ν⟫ = ⟪w₀, ν⟫ + ⟪w - w₀, ν⟫ := by rw [← inner_add_left]; congr 1; abel
      have h2 := (abs_le.mp hdiff_in).2
      linarith [hw₀_ν]
    · intro hw_cone
      rw [mem_preimage, solidSimonsCone_def, mem_ofPred] at hw_cone
      have hlt_cone : simonsPosQuad n (z + r • w) - simonsNegQuad n (z + r • w) < 0 :=
        sub_neg.mpr hw_cone
      rw [htaylor r w] at hlt_cone
      have hsub_norm : ‖w - w₀‖ < c₀ := by rwa [mem_ball, dist_eq_norm] at hwB
      have hdiff_Y : |⟪w - w₀, Y⟫| ≤ ‖w - w₀‖ := by
        simpa [hY_norm] using abs_real_inner_le_norm (w - w₀) Y
      have hwY : c₀ < ⟪w, Y⟫ := by
        have h1 : ⟪w, Y⟫ = ⟪w₀, Y⟫ + ⟪w - w₀, Y⟫ := by rw [← inner_add_left]; congr 1; abel
        have h2 := (abs_le.mp hdiff_Y).1
        linarith [hw₀_Y]
      have hnorm_w : ‖w‖ ≤ M := mem_closedBall_zero_iff.mp (hB_sub_K hwB)
      have hq_le : simonsNegQuad n w ≤ M ^ 2 := by
        calc simonsNegQuad n w
            ≤ ∑ i : Fin n, w i ^ 2 := by
              rw [simonsNegQuad_def]
              refine Finset.sum_le_sum fun i _ ↦ ?_
              split_ifs
              · exact le_rfl
              · exact sq_nonneg _
          _ = ‖w‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq]
              exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
          _ ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg w) hnorm_w 2
      have hdiff_ge : -(M ^ 2) ≤ simonsPosQuad n w - simonsNegQuad n w := by
        linarith [simonsPosQuad_nonneg n w]
      have hrM : r * (M ^ 2 + 1) < 2 * κ * c₀ := (lt_div_iff₀ (by positivity)).mp hr_lt
      have hpos_val : 0 < 2 * κ * r * ⟪w, Y⟫ + r ^ 2 * (simonsPosQuad n w - simonsNegQuad n w) := by
        have h1 : 2 * κ * r * c₀ < 2 * κ * r * ⟪w, Y⟫ := by
          exact mul_lt_mul_of_pos_left hwY (by positivity)
        have h2 : -(r ^ 2 * M ^ 2) ≤ r ^ 2 * (simonsPosQuad n w - simonsNegQuad n w) := by
          nlinarith
        have h3 : r * (r * (M ^ 2 + 1)) < r * (2 * κ * c₀) :=
          mul_lt_mul_of_pos_left hrM hr_pos
        nlinarith
      linarith
  have hB_pos : 0 < volume B := measure_ball_pos volume w₀ hc₀_pos
  have hev_lt := htend.eventually (Iio_mem_nhds hB_pos)
  have hev_r0 : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo (0 : ℝ) r₀ :=
    mem_nhdsWithin.mpr ⟨Iio r₀, isOpen_Iio, hr₀_pos, fun r ⟨hr1, hr2⟩ ↦ ⟨hr2, hr1⟩⟩
  obtain ⟨r, hr_lt_B, hr_mem⟩ := (hev_lt.and hev_r0).exists
  exact not_le_of_gt hr_lt_B (measure_mono (hB_in_diff r hr_mem))

end SingularSetAndNormal

section GlobalMinimalityAndNonFlatness

/-- The origin belongs to the global perimeter support of `MeasureTheory.solidSimonsCone n`
for every `n ≥ 8`. -/
theorem zero_mem_perimeterSupport_solidSimonsCone {n : ℕ} (hn : 8 ≤ n) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈
      TauCeti.perimeterSupport (⊤ : Opens (EuclideanSpace ℝ (Fin n))) (solidSimonsCone n) := by
  refine ⟨trivial, fun r hr ↦ ⟨?_, ?_⟩⟩
  · let e4 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨4, by omega⟩ (1 : ℝ)
    have he4_mem : (r / 2) • e4 ∈ solidSimonsCone n ∩ ball 0 r := by
      refine ⟨?_, ?_⟩
      · rw [solidSimonsCone_def, mem_ofPred, simonsPosQuad_smul, simonsNegQuad_smul]
        have hp0 : simonsPosQuad n e4 = 0 := by
          rw [simonsPosQuad_def]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          split_ifs with h4
          · have hne : i ≠ ⟨4, by omega⟩ := fun h ↦ by
              have := congrArg Fin.val h; dsimp at this; omega
            simp [e4, hne]
          · rfl
        have hq1 : simonsNegQuad n e4 = 1 := by
          rw [simonsNegQuad_def, Finset.sum_eq_single ⟨4, by omega⟩]
          · simp [e4]
          · intro i _ hne; split_ifs <;> simp [e4, hne]
          · simp
        rw [hp0, hq1, mul_zero, mul_one]
        positivity
      · rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
        have he4_norm : ‖e4‖ = 1 := by simp [e4]
        rw [he4_norm, mul_one]; linarith
    exact ((isOpen_solidSimonsCone n).inter isOpen_ball).measure_pos volume ⟨_, he4_mem⟩
  · let e0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
    let U_out : Set (EuclideanSpace ℝ (Fin n)) :=
      {z | simonsNegQuad n z < simonsPosQuad n z} ∩ ball 0 r
    have hU_open : IsOpen U_out :=
      (isOpen_lt (contDiff_simonsNegQuad n (k := 0)).continuous
        (contDiff_simonsPosQuad n (k := 0)).continuous).inter isOpen_ball
    have hU_sub : U_out ⊆ ball 0 r \ solidSimonsCone n := by
      rintro z ⟨hz1, hz2⟩
      refine ⟨hz2, fun hzE ↦ ?_⟩
      rw [solidSimonsCone_def, mem_ofPred] at hzE
      change simonsNegQuad n z < simonsPosQuad n z at hz1
      linarith
    have he0_mem : (r / 2) • e0 ∈ U_out := by
      refine ⟨?_, ?_⟩
      · change simonsNegQuad n ((r / 2) • e0) < simonsPosQuad n ((r / 2) • e0)
        rw [simonsPosQuad_smul, simonsNegQuad_smul]
        have hp1 : simonsPosQuad n e0 = 1 := by
          rw [simonsPosQuad_def, Finset.sum_eq_single ⟨0, by omega⟩]
          · simp [e0]
          · intro i _ hne; split_ifs <;> simp [e0, hne]
          · simp
        have hq0 : simonsNegQuad n e0 = 0 := by
          rw [simonsNegQuad_def]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          split_ifs with h48
          · have hne : i ≠ ⟨0, by omega⟩ := fun h ↦ by
              have := congrArg Fin.val h; dsimp at this; omega
            simp [e0, hne]
          · rfl
        rw [hp1, hq0, mul_zero, mul_one]
        positivity
      · rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
        have he0_norm : ‖e0‖ = 1 := by simp [e0]
        rw [he0_norm, mul_one]; linarith
    exact lt_of_lt_of_le (hU_open.measure_pos volume ⟨_, he0_mem⟩) (measure_mono hU_sub)

/-- **Bombieri--De Giorgi--Giusti / De Philippis--Paolini global perimeter minimality**:
for every `n ≥ 8`, `MeasureTheory.solidSimonsCone n` is a global De Giorgi perimeter minimizer
on `⊤` in `ℝⁿ`. -/
theorem isPerimeterMinimizerOn_solidSimonsCone {n : ℕ} (hn : 8 ≤ n) :
    TauCeti.IsPerimeterMinimizerOn (⊤ : Opens (EuclideanSpace ℝ (Fin n)))
      (solidSimonsCone n) := by
  set E₀ := solidSimonsCone n
  have hE₀_meas : MeasurableSet E₀ := measurableSet_solidSimonsCone n
  have hper_E₀ := hasLocallyFinitePerimeterOn_solidSimonsCone n
  refine ⟨hper_E₀, fun t K ht hK _ hdiff V hKV _ ↦ ?_⟩
  by_cases htop : TauCeti.perimeter volume V t = ⊤
  · rw [htop]; exact le_top
  let RB := TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin n))) E₀
  let Sing : Set (EuclideanSpace ℝ (Fin n)) :=
    {z | simonsPosQuad n z + simonsNegQuad n z = 0}
  have hSing_closed : IsClosed Sing :=
    isClosed_eq
      ((contDiff_simonsPosQuad n (k := 0)).continuous.add
        (contDiff_simonsNegQuad n (k := 0)).continuous)
      continuous_const
  have hSing_zero : μHE[n - 1] Sing = 0 := euclideanHausdorffMeasure_singularSet_eq_zero hn
  have hdim_sub : finrank ℝ (EuclideanSpace ℝ (Fin n)) - 1 = n - 1 := by
    rw [finrank_euclideanSpace_fin]
  let μRB : Measure (EuclideanSpace ℝ (Fin n)) := μHE[n - 1].restrict RB
  have : IsLocallyFiniteMeasure μRB := by
    simpa [μRB, hdim_sub] using TauCeti.isLocallyFiniteMeasure_restrict_reducedBoundary E₀
  have hper_V_eq : TauCeti.perimeter volume V E₀ = μRB ((Singᶜ) ∩ (V : Set _)) := by
    have h1 := (hper_E₀.mono_opens (le_top : V ≤ ⊤)
      ).perimeter_eq_euclideanHausdorffMeasure_reducedBoundary
    have h2 := congrArg (fun ν : Measure (EuclideanSpace ℝ (Fin n)) ↦ ν Set.univ)
      (PaperLib.Geometry.MeasureTheory.restrict_reducedBoundary_mono (le_top : V ≤ ⊤) hper_E₀)
    simp only [Measure.restrict_apply_univ, Measure.restrict_apply V.isOpen.measurableSet,
      hdim_sub] at h1 h2
    rw [h1, h2]
    have hrest_V : μHE[n - 1] ((V : Set _) ∩ RB) = μRB (V : Set _) :=
      (Measure.restrict_apply V.isOpen.measurableSet).symm
    rw [hrest_V]
    have hdiff_null : μRB ((V : Set _) \ ((Singᶜ) ∩ (V : Set _))) = 0 := by
      refine measure_mono_null (s := (V : Set _) \ ((Singᶜ) ∩ (V : Set _))) (t := Sing)
        (fun z ⟨hzV, hnot⟩ ↦ ?_) ?_
      · by_contra hns
        exact hnot ⟨hns, hzV⟩
      · rw [Measure.restrict_apply hSing_closed.measurableSet]
        exact measure_mono_null inter_subset_left hSing_zero
    exact (measure_sdiff_null hdiff_null).symm.trans (by
      congr 1; ext z; simp only [mem_inter_iff, mem_compl_iff, Set.mem_sdiff]; tauto)
  have hopen_SV : IsOpen ((Singᶜ) ∩ (V : Set _)) := hSing_closed.isOpen_compl.inter V.isOpen
  rw [hper_V_eq, hopen_SV.measure_eq_iSup_isCompact]
  refine iSup₂_le fun C hC_sub ↦ iSup_le fun hC ↦ ?_
  by_cases hC_ne : C.Nonempty
  · obtain ⟨χ, hχ1, hχ01⟩ := TestFunction.exists_eventually_eq_one (n := ⊤) (hK.union hC)
      (union_subset hKV (hC_sub.trans inter_subset_right))
    let Dfun : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun z ↦ simonsPosQuad n z ^ 3 + simonsNegQuad n z ^ 3
    have hD_cont : Continuous Dfun :=
      ((contDiff_simonsPosQuad n (k := 0)).continuous.pow 3).add
        ((contDiff_simonsNegQuad n (k := 0)).continuous.pow 3)
    obtain ⟨z_min, hz_min_C, hD_min⟩ := hC.exists_isMinOn hC_ne hD_cont.continuousOn
    set d₀ := Dfun z_min
    have hd₀_pos : 0 < d₀ := by
      have hz_notsing : z_min ∉ Sing := (hC_sub hz_min_C).1
      change ¬ (simonsPosQuad n z_min + simonsNegQuad n z_min = 0) at hz_notsing
      have hp := simonsPosQuad_nonneg n z_min
      have hq := simonsNegQuad_nonneg n z_min
      have hsum_pos : 0 < simonsPosQuad n z_min + simonsNegQuad n z_min :=
        lt_of_le_of_ne (add_nonneg hp hq) (Ne.symm hz_notsing)
      rcases lt_or_eq_of_le hp with hp_pos | hp0
      · dsimp only [d₀, Dfun]; positivity
      · have hq_pos : 0 < simonsNegQuad n z_min := by linarith
        dsimp only [d₀, Dfun]; positivity
    have hC_fin : μRB C < ⊤ := hC.measure_lt_top
    have hbound_δ : ∀ δ : ℝ, 0 < δ →
        Real.sqrt (d₀ / (d₀ + δ)) * μRB.real C ≤ (TauCeti.perimeter volume V t).toReal := by
      intro δ hδ
      let φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
        fun z ↦ χ z • simonsCalibVec n δ z
      have hφ_cd : ContDiff ℝ 1 φ :=
        (χ.contDiff.of_le (by simp)).smul (contDiff_simonsCalibVec n hδ (k := 1))
      have hφ_cpt : HasCompactSupport φ := χ.hasCompactSupport.smul_right
      have hφ_sub : tsupport φ ⊆ (V : Set _) :=
        (tsupport_smul_subset_left _ _).trans χ.tsupport_subset
      have hφ_norm (z : EuclideanSpace ℝ (Fin n)) : ‖φ z‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ01 z).1]
        calc χ z * ‖simonsCalibVec n δ z‖
            ≤ 1 * 1 := mul_le_mul (hχ01 z).2 (norm_simonsCalibVec_le_one n hδ z)
                (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      have hdiv_K : ∀ z ∈ K,
          LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
            (fderiv ℝ φ z : _ →ₗ[ℝ] _) =
          LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
            (fderiv ℝ (simonsCalibVec n δ) z : _ →ₗ[ℝ] _) := by
        intro z hzK
        have hev : φ =ᶠ[𝓝 z] simonsCalibVec n δ := by
          filter_upwards [(eventually_nhdsSet_iff_forall.mp hχ1) z (subset_union_left hzK)]
            with w hw
          simp [φ, hw]
        rw [hev.fderiv_eq]
      have hdiv_int : Integrable
          (fun z ↦ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
            (fderiv ℝ φ z : _ →ₗ[ℝ] _)) volume := by
        have hcont_tr : Continuous (fun z ↦
            LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (fderiv ℝ φ z : _ →ₗ[ℝ] _)) := by
          let b := EuclideanSpace.basisFun (Fin n) ℝ
          have heq : (fun z ↦ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
              (fderiv ℝ φ z : _ →ₗ[ℝ] _)) =
              fun z ↦ ∑ i : Fin n, fderiv ℝ φ z (EuclideanSpace.single i 1) i := by
            ext z
            rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis, Matrix.trace]
            exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.diag, LinearMap.toMatrix_apply, b]
          rw [heq]
          have hsum_cont : ∀ s : Finset (Fin n),
              Continuous (fun z ↦ ∑ i ∈ s, fderiv ℝ φ z (EuclideanSpace.single i 1) i) := by
            intro s
            induction s using Finset.induction_on with
            | empty => simpa using continuous_const
            | insert i s his ih =>
              have hfun : (fun z ↦ ∑ j ∈ insert i s, fderiv ℝ φ z (EuclideanSpace.single j 1) j) =
                  fun z ↦ fderiv ℝ φ z (EuclideanSpace.single i 1) i +
                    ∑ j ∈ s, fderiv ℝ φ z (EuclideanSpace.single j 1) j :=
                funext fun _ ↦ Finset.sum_insert his
              rw [hfun]
              exact (((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous.comp
                ((hφ_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const)).add ih)
          exact hsum_cont Finset.univ
        have hcpt_tr : HasCompactSupport (fun z ↦
            LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (fderiv ℝ φ z : _ →ₗ[ℝ] _)) := by
          refine HasCompactSupport.of_support_subset_isCompact hφ_cpt.isCompact fun z hz ↦ ?_
          rw [Function.mem_support] at hz
          by_contra hnot
          have hev : φ =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
          exact hz (by rw [hev.fderiv_eq]; simp)
        exact hcont_tr.integrable_of_hasCompactSupport hcpt_tr
      have hint_le_t :
          (∫ z in E₀, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
              (fderiv ℝ φ z : _ →ₗ[ℝ] _)) ≤
            ∫ z in t, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
              (fderiv ℝ φ z : _ →ₗ[ℝ] _) := by
        rw [← integral_indicator₀ hE₀_meas.nullMeasurableSet, ← integral_indicator₀ ht]
        refine integral_mono_ae (hdiv_int.indicator₀ hE₀_meas.nullMeasurableSet)
          (hdiv_int.indicator₀ ht) ?_
        filter_upwards [compl_mem_ae_iff.mpr (by simpa [compl_compl] using hdiff)] with z hz
        by_cases hzK : z ∈ K
        · by_cases h1 : z ∈ E₀ <;> by_cases h2 : z ∈ t
          · simp [h1, h2]
          · simp only [indicator_of_mem h1, indicator_of_notMem h2, hdiv_K z hzK]
            exact trace_fderiv_simonsCalibVec_nonpos_of_mem hn hδ h1
          · simp only [indicator_of_notMem h1, indicator_of_mem h2, hdiv_K z hzK]
            exact trace_fderiv_simonsCalibVec_nonneg_of_notMem hn hδ h1
          · simp [h1, h2]
        · have hzt : z ∈ E₀ ↔ z ∈ t := by
            by_contra hne
            refine hz ⟨?_, trivial, hzK⟩
            by_cases h1 : z ∈ E₀
            · exact Or.inl ⟨h1, fun h2 ↦ hne (iff_of_true h1 h2)⟩
            · exact Or.inr ⟨by tauto, h1⟩
          by_cases h1 : z ∈ E₀
          · rw [indicator_of_mem h1, indicator_of_mem (hzt.mp h1)]
          · rw [indicator_of_notMem h1, indicator_of_notMem (mt hzt.mpr h1)]
      have ht_per : ∫ z in t, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
          (fderiv ℝ φ z : _ →ₗ[ℝ] _) ≤ (TauCeti.perimeter volume V t).toReal := by
        have h := TauCeti.ofReal_integral_trace_fderiv_le_perimeter ht hφ_cd hφ_cpt hφ_sub hφ_norm
        by_cases hpos : 0 ≤ ∫ z in t, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
            (fderiv ℝ φ z : _ →ₗ[ℝ] _)
        · exact (ENNReal.ofReal_le_iff_le_toReal htop).mp h
        · linarith [ENNReal.toReal_nonneg (a := TauCeti.perimeter volume V t)]
      have hgg := hper_E₀.integral_trace_fderiv_eq_integral_inner_outerNormal
        hφ_cd hφ_cpt (subset_univ _)
      rw [hdim_sub] at hgg
      have hsurf_ge :
          Real.sqrt (d₀ / (d₀ + δ)) * μRB.real C ≤
            ∫ y in RB, ⟪φ y, TauCeti.outerNormal volume ⊤ E₀ y⟫ ∂μHE[n - 1] := by
        change Real.sqrt (d₀ / (d₀ + δ)) * μRB.real C ≤
          ∫ y, ⟪φ y, TauCeti.outerNormal volume ⊤ E₀ y⟫ ∂μRB
        have hφ_int_RB : Integrable
            (fun y ↦ ⟪φ y, TauCeti.outerNormal volume ⊤ E₀ y⟫) μRB := by
          let S_supp := tsupport φ
          have hS_fin : μRB S_supp < ⊤ := hφ_cpt.isCompact.measure_lt_top
          have h1 : Integrable (S_supp.indicator fun _ ↦ (1 : ℝ)) μRB :=
            (integrable_indicator_iff (isClosed_tsupport φ).measurableSet).mpr
              (integrableOn_const hS_fin.ne)
          have hae_meas : AEStronglyMeasurable
              (fun y ↦ ⟪φ y, TauCeti.outerNormalBorel volume ⊤ E₀ y⟫) μRB :=
            hφ_cd.continuous.aestronglyMeasurable.inner
              TauCeti.measurable_outerNormalBorel.aestronglyMeasurable
          have hae_eq_b : (fun y ↦ ⟪φ y, TauCeti.outerNormalBorel volume ⊤ E₀ y⟫) =ᵐ[μRB]
              fun y ↦ ⟪φ y, TauCeti.outerNormal volume ⊤ E₀ y⟫ := by
            filter_upwards [ae_restrict_mem TauCeti.measurableSet_reducedBoundary_measurability]
              with y hy
            rw [TauCeti.outerNormalBorel_of_mem hy]
          refine (h1.mono' (hae_meas.congr hae_eq_b) ?_)
          filter_upwards [ae_restrict_mem TauCeti.measurableSet_reducedBoundary_measurability]
            with y hy
          rw [Real.norm_eq_abs]
          by_cases hyS : y ∈ S_supp
          · rw [indicator_of_mem hyS]
            exact (abs_real_inner_le_norm _ _).trans
              (by rw [TauCeti.norm_outerNormal hy, mul_one]; exact hφ_norm y)
          · rw [indicator_of_notMem hyS, image_eq_zero_of_notMem_tsupport hyS, inner_zero_left,
              abs_zero]
        have hint_C : Integrable (C.indicator fun _ ↦ Real.sqrt (d₀ / (d₀ + δ))) μRB :=
          (integrable_indicator_iff hC.measurableSet).mpr (integrableOn_const hC_fin.ne)
        have hae_sing : ∀ᵐ y ∂μRB, y ∈ RB ∧ y ∉ Sing := by
          have hcompl : ∀ᵐ y ∂μRB, y ∉ Sing := compl_mem_ae_iff.mpr (by
            have : μRB Sing = 0 := by
              rw [Measure.restrict_apply hSing_closed.measurableSet]
              exact measure_mono_null inter_subset_left hSing_zero
            simpa [compl_compl] using this)
          filter_upwards [ae_restrict_mem TauCeti.measurableSet_reducedBoundary_measurability,
            hcompl] with y hy1 hy2 using ⟨hy1, hy2⟩
        have hae_pt : ∀ᵐ y ∂μRB,
            C.indicator (fun _ ↦ Real.sqrt (d₀ / (d₀ + δ))) y ≤
              ⟪φ y, TauCeti.outerNormal volume ⊤ E₀ y⟫ := by
          filter_upwards [hae_sing] with y ⟨hyRB, hyNS⟩
          have hp_nn := simonsPosQuad_nonneg n y
          have hq_nn := simonsNegQuad_nonneg n y
          have hq_pos : 0 < simonsPosQuad n y + simonsNegQuad n y :=
            lt_of_le_of_ne (add_nonneg hp_nn hq_nn) (Ne.symm hyNS)
          have hDy_pos : 0 < Dfun y := by
            rcases lt_or_eq_of_le hp_nn with hp_pos | hp0
            · dsimp only [Dfun]; positivity
            · have hq_p : 0 < simonsNegQuad n y := by linarith
              dsimp only [Dfun]; positivity
          have hnorm_eq := outerNormal_solidSimonsCone_of_pos hn hyRB hq_pos
          have hval : ⟪φ y, TauCeti.outerNormal volume ⊤ E₀ y⟫ =
              χ y * Real.sqrt (Dfun y / (Dfun y + δ)) := by
            rw [hnorm_eq]
            dsimp only [φ]
            rw [simonsCalibVec_eq_smul_simonsNumVec, real_inner_smul_left, real_inner_smul_left,
              real_inner_smul_right, real_inner_self_eq_norm_sq, norm_sq_simonsNumVec]
            change χ y * ((Dfun y + δ) ^ (-(1 / 2 : ℝ)) *
              (Dfun y ^ (-(1 / 2 : ℝ)) * Dfun y)) = _
            have h1 : Dfun y ^ (-(1 / 2 : ℝ)) * Dfun y = Real.sqrt (Dfun y) := by
              conv_lhs => rhs; rw [← Real.rpow_one (Dfun y)]
              rw [← Real.rpow_add hDy_pos, show -(1 / 2 : ℝ) + 1 = 1 / 2 by ring,
                ← Real.sqrt_eq_rpow]
            have h2 : (Dfun y + δ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (Dfun y + δ))⁻¹ := by
              rw [Real.sqrt_eq_rpow, Real.rpow_neg (by linarith)]
            rw [h1, h2, ← div_eq_inv_mul, ← Real.sqrt_div hDy_pos.le]
          rw [hval]
          by_cases hyC : y ∈ C
          · rw [indicator_of_mem hyC,
              hχ1.self_of_nhdsSet _ (Or.inr hyC), one_mul]
            refine Real.sqrt_le_sqrt ?_
            have hd_le : d₀ ≤ Dfun y := hD_min hyC
            rw [div_le_div_iff₀ (by linarith) (by linarith)]
            nlinarith
          · rw [indicator_of_notMem hyC]
            exact mul_nonneg (hχ01 y).1 (Real.sqrt_nonneg _)
        calc Real.sqrt (d₀ / (d₀ + δ)) * μRB.real C
            = ∫ y, C.indicator (fun _ ↦ Real.sqrt (d₀ / (d₀ + δ))) y ∂μRB := by
                rw [integral_indicator hC.measurableSet, setIntegral_const, smul_eq_mul, mul_comm]
          _ ≤ ∫ y, ⟪φ y, TauCeti.outerNormal volume ⊤ E₀ y⟫ ∂μRB :=
                integral_mono_ae hint_C hφ_int_RB hae_pt
      linarith
    have htend_one : Tendsto (fun δ : ℝ ↦ Real.sqrt (d₀ / (d₀ + δ)) * μRB.real C)
        (𝓝[>] 0) (𝓝 (μRB.real C)) := by
      have hcont_at : ContinuousAt (fun δ : ℝ ↦ Real.sqrt (d₀ / (d₀ + δ)) * μRB.real C) 0 := by
        refine ContinuousAt.mul ?_ continuousAt_const
        refine Real.continuous_sqrt.continuousAt.comp ?_
        exact continuousAt_const.div (continuousAt_const.add continuousAt_id)
          (by simp [hd₀_pos.ne'])
      have hval0 : Real.sqrt (d₀ / (d₀ + 0)) * μRB.real C = μRB.real C := by
        rw [add_zero, div_self hd₀_pos.ne', Real.sqrt_one, one_mul]
      have ht := hcont_at.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      rwa [hval0] at ht
    have hreal_le : μRB.real C ≤ (TauCeti.perimeter volume V t).toReal :=
      le_of_tendsto htend_one (eventually_mem_nhdsWithin.mono fun δ hδ ↦ hbound_δ δ hδ)
    rw [← ENNReal.ofReal_toReal hC_fin.ne, ← ENNReal.ofReal_toReal htop, ← measureReal_def]
    exact ENNReal.ofReal_le_ofReal hreal_le
  · rw [Set.not_nonempty_iff_eq_empty.mp hC_ne, measure_empty]
    exact bot_le

/-- **Non-flatness of the solid Simons cone**: for every `n ≥ 8`, `ν ∈ ℝⁿ`, and `c ∈ ℝ`,
`MeasureTheory.solidSimonsCone n` does not agree Lebesgue-almost everywhere with the open
half-space `{z ∈ ℝⁿ | ⟪z, ν⟫ < c}`. -/
theorem not_ae_eq_halfSpace_solidSimonsCone {n : ℕ} (hn : 8 ≤ n)
    (ν : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    ¬ (solidSimonsCone n =ᵐ[volume] {z : EuclideanSpace ℝ (Fin n) | ⟪z, ν⟫ < c}) := by
  intro hae
  set E₀ := solidSimonsCone n
  set H : Set (EuclideanSpace ℝ (Fin n)) := {z | ⟪z, ν⟫ < c}
  have h0 := (zero_mem_perimeterSupport_solidSimonsCone hn).2 1 zero_lt_one
  have hmp_neg := Measure.measurePreserving_neg (volume : Measure (EuclideanSpace ℝ (Fin n)))
  rcases le_or_gt c 0 with hc | hc
  · have hae_neg : E₀ =ᵐ[volume] {z : EuclideanSpace ℝ (Fin n) | -c < ⟪z, ν⟫} := by
      have hpre := hmp_neg.quasiMeasurePreserving.preimage_ae_eq hae
      have h1 : ((fun z ↦ -z) ⁻¹' E₀) = E₀ := preimage_neg_solidSimonsCone n
      have h2 : ((fun z : EuclideanSpace ℝ (Fin n) ↦ -z) ⁻¹' H) = {z | -c < ⟪z, ν⟫} := by
        ext z; change ⟪-z, ν⟫ < c ↔ -c < ⟪z, ν⟫
        rw [inner_neg_left]; constructor <;> intro h <;> linarith
      exact h1 ▸ h2 ▸ hpre
    have hae_inter : (E₀ ∩ E₀ : Set _) =ᵐ[volume]
        (H ∩ {z : EuclideanSpace ℝ (Fin n) | -c < ⟪z, ν⟫}) := hae.inter hae_neg
    have hempty : H ∩ {z : EuclideanSpace ℝ (Fin n) | -c < ⟪z, ν⟫} = ∅ := by
      ext z
      change (⟪z, ν⟫ < c ∧ -c < ⟪z, ν⟫) ↔ False
      simp only [iff_false, not_and]
      intro h1 h2; linarith
    rw [inter_self, hempty] at hae_inter
    have hvol0 : volume E₀ = 0 := measure_congr hae_inter |>.trans measure_empty
    exact (h0.1).ne' (measure_mono_null inter_subset_left hvol0)
  · have hae_c : E₀ᶜ =ᵐ[volume] Hᶜ := hae.compl
    have hae_neg_c : E₀ᶜ =ᵐ[volume] {z : EuclideanSpace ℝ (Fin n) | ⟪z, ν⟫ ≤ -c} := by
      have hpre := hmp_neg.quasiMeasurePreserving.preimage_ae_eq hae_c
      have h1 : ((fun z ↦ -z) ⁻¹' E₀ᶜ) = E₀ᶜ := by
        rw [preimage_compl, preimage_neg_solidSimonsCone n]
      have h2 : ((fun z : EuclideanSpace ℝ (Fin n) ↦ -z) ⁻¹' Hᶜ) = {z | ⟪z, ν⟫ ≤ -c} := by
        ext z; change ¬ (⟪-z, ν⟫ < c) ↔ ⟪z, ν⟫ ≤ -c
        rw [inner_neg_left, not_lt]; constructor <;> intro h <;> linarith
      exact h1 ▸ h2 ▸ hpre
    have hae_inter : (E₀ᶜ ∩ E₀ᶜ : Set _) =ᵐ[volume]
        (Hᶜ ∩ {z : EuclideanSpace ℝ (Fin n) | ⟪z, ν⟫ ≤ -c}) := hae_c.inter hae_neg_c
    have hempty : Hᶜ ∩ {z : EuclideanSpace ℝ (Fin n) | ⟪z, ν⟫ ≤ -c} = ∅ := by
      ext z
      change (¬ (⟪z, ν⟫ < c) ∧ ⟪z, ν⟫ ≤ -c) ↔ False
      simp only [not_lt, iff_false, not_and]
      intro h1 h2; linarith
    rw [inter_self, hempty] at hae_inter
    have hvol0 : volume E₀ᶜ = 0 := measure_congr hae_inter |>.trans measure_empty
    exact (h0.2).ne' (measure_mono_null (fun _ hz ↦ hz.2) hvol0)

end GlobalMinimalityAndNonFlatness

end MeasureTheory

end
