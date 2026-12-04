module

public import PaperLib.Geometry.MeanCurvatureBernstein.GraphNormalApprox
import PaperLib.Geometry.MeanCurvatureBernstein.HeightBound
import Mathlib.MeasureTheory.Covering.Vitali
import TauCeti.Analysis.BoundedVariation.Ball

/-!
# De Giorgi Lipschitz Graph Approximation for Perimeter Minimizers

This module proves the De Giorgi Lipschitz graph approximation theorem
(`exists_lipschitz_graph_approx`) for global perimeter minimizers `s ⊆ ℝ^{n+1}` (`n ≥ 1`) with
small tilt-excess `E = tiltExcess s 0 2 (eLast n) ≤ e₀(n)`:

1. **Openness of strict tilt-excess superlevels & upper perimeter density**
   (`isOpen_setOf_lt_tiltExcess`, `perimeter_ball_upper_bound`).
2. **Good-set Vitali covering & clamped McShane extension**: on the dyadic good set `G`,
   `exists_heightBound_of_tiltExcess_ball` yields an exact `(1/3)` slope bound against all of
   `perimeterSupport ⊤ s ∩ openCylinder (1/2) (1/2)`; Vitali covering bounds
   `μHE[n](B_bad) ≤ C₁ E`.
3. **Dirichlet energy & harmonicity error bounds**: combining `GraphNormalApprox` (Lipschitz graph
   area formula, projection lower bound, a.e. normal coincidence, and stationary vertical test)
   gives `∫_{B'_{1/2}} ‖∇u‖² ≤ C₃ E` and `|∫_{B'_{1/2}} ⟪∇φ, ∇u⟫| ≤ C₄ M E` for every
   `φ ∈ C_c^1(B'_{1/2})` with `‖fderiv ℝ φ‖ ≤ M`.
-/

public section

open Filter MeasureTheory Metric Module Set Topology TopologicalSpace
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace

namespace TauCeti

open PaperLib.Geometry.MeanCurvatureBernstein

section TiltExcessOpenAndDensity

private lemma mem_openCylinder_iff {n : ℕ} {ρ H : ℝ}
    {z : EuclideanSpace ℝ (Fin (n + 1))} :
    z ∈ openCylinder ρ H ↔ ‖projInit n z‖ < ρ ∧ |z (Fin.last n)| < H := by
  conv_lhs => rw [← graphSplitCLE_projInit_last z]
  rw [graphSplitCLE_mem_openCylinder_iff, mem_ball_zero_iff, mem_Ioo, abs_lt]

private lemma norm_gradient_eq_norm_fderiv' {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x' : EuclideanSpace ℝ (Fin n)) :
    ‖gradient f x'‖ = ‖fderiv ℝ f x'‖ := by
  rw [← (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).norm_map, toDual_gradient]

private lemma norm_gradient_le_of_lipschitz {n : ℕ} {K : ℝ≥0}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : LipschitzWith K u)
    (x' : EuclideanSpace ℝ (Fin n)) :
    ‖gradient u x'‖ ≤ K := by
  rw [norm_gradient_eq_norm_fderiv']
  exact norm_fderiv_le_of_lipschitz ℝ hu

private lemma reducedBoundary_inter_ball_lt_top {n : ℕ}
    (s : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (x : EuclideanSpace ℝ (Fin (n + 1))) (r : ℝ) :
    μHE[n] (reducedBoundary volume (⊤ : Opens _) s ∩ ball x r) < (∞ : ℝ≥0∞) := by
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - 1 = n := by simp
  have h1 := euclideanHausdorffMeasure_reducedBoundary_inter_lt_top (Ω := (⊤ : Opens _)) s
    (isCompact_closedBall x r) (subset_univ _)
  rw [hfin] at h1
  exact lt_of_le_of_lt (measure_mono (inter_subset_inter_right _ ball_subset_closedBall)) h1

private lemma integrableOn_one_sub_inner_ball {n : ℕ}
    (s : Set (EuclideanSpace ℝ (Fin (n + 1)))) (ν : EuclideanSpace ℝ (Fin (n + 1)))
    (x : EuclideanSpace ℝ (Fin (n + 1))) (r : ℝ) :
    IntegrableOn (fun y ↦ 1 - ⟪outerNormal volume (⊤ : Opens _) s y, ν⟫)
      (reducedBoundary volume (⊤ : Opens _) s ∩ ball x r) μHE[n] := by
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - 1 = n := by simp
  have h1 := integrableOn_one_sub_inner_outerNormal s ν (A := ball x r) measurableSet_ball
    (by rw [hfin]; exact reducedBoundary_inter_ball_lt_top s x r)
  simpa only [hfin] using h1

/-- For a set of locally finite perimeter on `⊤`, the superlevel set
`{z | δ < tiltExcess s z ρ ν}` is open for every `ρ > 0` and unit vector `ν`. -/
private lemma isOpen_setOf_lt_tiltExcess {n : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {ρ : ℝ} (hρ : 0 < ρ) {ν : EuclideanSpace ℝ (Fin (n + 1))}
    (hν : ‖ν‖ = 1) (δ : ℝ) :
    IsOpen {z : EuclideanSpace ℝ (Fin (n + 1)) | δ < tiltExcess s z ρ ν} := by
  rw [Metric.isOpen_iff]
  intro z hz
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - 1 = n := by simp
  set f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
    fun y ↦ 1 - ⟪outerNormal volume (⊤ : Opens _) s y, ν⟫
  let rSeq : ℕ → ℝ := fun m ↦ ρ * (1 - 1 / (m + 2 : ℝ))
  have hr_lt (m : ℕ) : rSeq m < ρ := by
    have h1 : (0 : ℝ) < 1 / (m + 2 : ℝ) := by positivity
    nlinarith
  have hr_tendsto : Tendsto rSeq atTop (𝓝 ρ) := by
    have h0 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / (m + 2 : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h1 : Tendsto (fun m : ℕ ↦ ρ * (1 - 1 / (m + 2 : ℝ))) atTop (𝓝 (ρ * (1 - 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub h0)
    simpa only [sub_zero, mul_one] using h1
  set S : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    reducedBoundary volume (⊤ : Opens _) s ∩ ball z ρ
  set Sm : ℕ → Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    fun m ↦ reducedBoundary volume (⊤ : Opens _) s ∩ ball z (rSeq m)
  have hS_meas : MeasurableSet S :=
    measurableSet_reducedBoundary_measurability.inter measurableSet_ball
  have hSm_meas (m : ℕ) : MeasurableSet (Sm m) :=
    measurableSet_reducedBoundary_measurability.inter measurableSet_ball
  have hSm_sub (m : ℕ) : Sm m ⊆ S :=
    inter_subset_inter_right _ (ball_subset_ball (hr_lt m).le)
  have hf_nn : ∀ y ∈ S, 0 ≤ f y := fun y hy ↦ one_sub_inner_outerNormal_nonneg hy.1 hν
  have htendsto_int : Tendsto (fun m ↦ ∫ y in Sm m, f y ∂μHE[n]) atTop
      (𝓝 (∫ y in S, f y ∂μHE[n])) := by
    have hrew (m : ℕ) : ∫ y in Sm m, f y ∂μHE[n] =
        ∫ y, (Sm m).indicator f y ∂μHE[n] := (integral_indicator (hSm_meas m)).symm
    rw [← integral_indicator hS_meas]
    simp_rw [hrew]
    refine tendsto_integral_of_dominated_convergence (S.indicator f)
      (fun m ↦ ((integrableOn_one_sub_inner_ball s ν z (rSeq m)).integrable_indicator
        (hSm_meas m)).aestronglyMeasurable)
      ((integrableOn_one_sub_inner_ball s ν z ρ).integrable_indicator hS_meas)
      (fun m ↦ Eventually.of_forall fun y ↦ ?_)
      (Eventually.of_forall fun y ↦ ?_)
    · by_cases hy : y ∈ Sm m
      · rw [indicator_of_mem hy, indicator_of_mem (hSm_sub m hy),
          Real.norm_of_nonneg (hf_nn y (hSm_sub m hy))]
      · rw [indicator_of_notMem hy, norm_zero]
        by_cases hyS : y ∈ S
        · rw [indicator_of_mem hyS]; exact hf_nn y hyS
        · rw [indicator_of_notMem hyS]
    · by_cases hyS : y ∈ S
      · rw [indicator_of_mem hyS]
        have hlt : dist y z < ρ := mem_ball.mp hyS.2
        have hev : ∀ᶠ m in atTop, dist y z < rSeq m := hr_tendsto.eventually (Ioi_mem_nhds hlt)
        exact tendsto_const_nhds.congr' (hev.mono fun m hm ↦
          (indicator_of_mem (show y ∈ Sm m from ⟨hyS.1, mem_ball.mpr hm⟩) f).symm)
      · rw [indicator_of_notMem hyS]
        exact tendsto_const_nhds.congr (fun m ↦
          (indicator_of_notMem (fun h ↦ hyS (hSm_sub m h)) f).symm)
  have hz_eq : tiltExcess s z ρ ν = (ρ ^ n)⁻¹ * ∫ y in S, f y ∂μHE[n] := by
    rw [tiltExcess_eq]; simp only [hfin, f, S]
  have htendsto_scaled : Tendsto (fun m ↦ (ρ ^ n)⁻¹ * ∫ y in Sm m, f y ∂μHE[n]) atTop
      (𝓝 (tiltExcess s z ρ ν)) := by
    rw [hz_eq]
    exact tendsto_const_nhds.mul htendsto_int
  obtain ⟨m, hm⟩ := (htendsto_scaled.eventually (Ioi_mem_nhds hz)).exists
  refine ⟨ρ - rSeq m, sub_pos.mpr (hr_lt m), fun w hw ↦ ?_⟩
  have hball_sub : ball z (rSeq m) ⊆ ball w ρ := fun y hy ↦ by
    rw [mem_ball] at hy hw ⊢
    have htri := dist_triangle y z w
    rw [dist_comm z w] at htri
    linarith
  have hle : ∫ y in Sm m, f y ∂μHE[n] ≤
      ∫ y in reducedBoundary volume (⊤ : Opens _) s ∩ ball w ρ, f y ∂μHE[n] :=
    setIntegral_mono_set (integrableOn_one_sub_inner_ball s ν w ρ)
      (ae_restrict_of_forall_mem
        (measurableSet_reducedBoundary_measurability.inter measurableSet_ball)
        fun y hy ↦ one_sub_inner_outerNormal_nonneg hy.1 hν)
      (Eventually.of_forall (inter_subset_inter_right _ hball_sub))
  have hw_eq : tiltExcess s w ρ ν = (ρ ^ n)⁻¹ *
      ∫ y in reducedBoundary volume (⊤ : Opens _) s ∩ ball w ρ, f y ∂μHE[n] := by
    rw [tiltExcess_eq]; simp only [hfin, f]
  change δ < tiltExcess s w ρ ν
  rw [hw_eq]
  exact lt_of_lt_of_le hm (mul_le_mul_of_nonneg_left hle (by positivity))

/-- Upper perimeter density bound for a global perimeter minimizer in `ℝ^{n+1}`. -/
private lemma perimeter_ball_upper_bound {n : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hs : IsPerimeterMinimizerOn (⊤ : Opens _) s)
    (x₀ : EuclideanSpace ℝ (Fin (n + 1))) {r : ℝ} (hr : 0 < r) :
    μHE[n] (reducedBoundary volume (⊤ : Opens _) s ∩ ball x₀ r) ≤
      ENNReal.ofReal (((n + 1 : ℝ) * volume.real
        (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) * r ^ n) := by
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
      perimeter volume (⊤ : Opens _) (ball x₀ r) := by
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

private lemma clamp_lipschitz (h a b : ℝ) :
    |max (-h) (min h a) - max (-h) (min h b)| ≤ |a - b| := by
  have hmin : |min h a - min h b| ≤ |a - b| := by
    rcases le_total a h with ha | ha <;> rcases le_total b h with hb | hb <;>
      simp only [min_eq_right, min_eq_left, ha, hb, sub_self, abs_zero, abs_nonneg, le_refl]
    · rw [abs_le]; constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]
    · rw [abs_le]; constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]
  have hmax : |max (-h) (min h a) - max (-h) (min h b)| ≤ |min h a - min h b| := by
    rcases le_total (-h) (min h a) with ha | ha <;> rcases le_total (-h) (min h b) with hb | hb <;>
      simp only [max_eq_right, max_eq_left, ha, hb, sub_self, abs_zero, abs_nonneg, le_refl]
    · rw [abs_le]
      constructor <;> linarith [le_abs_self (min h a - min h b), neg_le_abs (min h a - min h b)]
    · rw [abs_le]
      constructor <;> linarith [le_abs_self (min h a - min h b), neg_le_abs (min h a - min h b)]
  exact hmax.trans hmin

end TiltExcessOpenAndDensity

section HelperSteps

/-- Step 1: Exact `(1/3)` slope bound between any point `z` of the dyadic good set and any point
`w ∈ perimeterSupport ⊤ s ∩ openCylinder (1/2) (1/2)`. -/
private lemma lipschitzGraph_slope_bound {n : ℕ}
    {e₁ C_h δ₁ h : ℝ} (hCh : 0 < C_h) (hδ₁_le_e₁ : δ₁ ≤ e₁)
    (hδ₁_height : C_h * δ₁ ^ ((4 * n + 2 : ℝ)⁻¹) ≤ 1 / 8)
    (hh_le48 : h ≤ 1 / 48)
    {s : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hs : IsPerimeterMinimizerOn (⊤ : Opens _) s)
    (hheight_ball : ∀ {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {r : ℝ}, 0 < r →
      IsPerimeterMinimizerOn (⊤ : Opens _) s → x₀ ∈ perimeterSupport (⊤ : Opens _) s →
      tiltExcess s x₀ (2 * r) (eLast n) ≤ e₁ →
      ∀ z ∈ perimeterSupport (⊤ : Opens _) s ∩ ball x₀ r,
        |(z - x₀) (Fin.last n)| ≤
          C_h * tiltExcess s x₀ (2 * r) (eLast n) ^ ((4 * n + 2 : ℝ)⁻¹) * r)
    (hheight0 : ∀ z ∈ perimeterSupport (⊤ : Opens _) s ∩ ball 0 1, |z (Fin.last n)| ≤ h)
    {z w : EuclideanSpace ℝ (Fin (n + 1))}
    (hzR : z ∈ reducedBoundary volume (⊤ : Opens _) s ∩ openCylinder (1 / 2) (1 / 2))
    (hzG : ∀ k : ℕ,
      tiltExcess s z (2 * ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k)) (eLast n) ≤ δ₁)
    (hw : w ∈ perimeterSupport (⊤ : Opens _) s ∩ openCylinder (1 / 2) (1 / 2)) :
    |w (Fin.last n) - z (Fin.last n)| ≤ (1 / 3 : ℝ) * ‖projInit n w - projInit n z‖ := by
  let rSeq : ℕ → ℝ := fun k ↦ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k
  have hr_pos (k : ℕ) : 0 < rSeq k := by positivity
  have hcyl_ball : openCylinder (n := n) (1 / 2) (1 / 2) ⊆ ball 0 1 :=
    openCylinder_subset_ball zero_le_one (by norm_num)
  by_cases hwz : w = z
  · rw [hwz, sub_self, abs_zero, sub_self, norm_zero, mul_zero]
  · have hdist_pos : 0 < ‖w - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwz)
    by_cases hsmall : ‖w - z‖ < 1 / 4
    · have hex : ∃ m : ℕ, rSeq m ≤ ‖w - z‖ := by
        have ht : Tendsto rSeq atTop (𝓝 0) := by
          have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num : (1 / 2 : ℝ) < 1)
          simpa only [mul_zero] using tendsto_const_nhds.mul h1
        exact (ht.eventually (Iic_mem_nhds hdist_pos)).exists
      classical
      set m := Nat.find hex
      have hm_le : rSeq m ≤ ‖w - z‖ := Nat.find_spec hex
      have hm_pos : 1 ≤ m := by
        by_contra hm0
        have hm_eq : m = 0 := by omega
        rw [hm_eq] at hm_le
        dsimp only [rSeq] at hm_le; norm_num at hm_le; linarith
      set k := m - 1
      have hkm : k + 1 = m := Nat.sub_add_cancel hm_pos
      have hlt_rk : ‖w - z‖ < rSeq k := by
        by_contra hge; push Not at hge
        exact Nat.find_min hex (show k < m by omega) hge
      have hrk_half : rSeq k / 2 ≤ ‖w - z‖ := by
        have h1 : rSeq k / 2 = rSeq m := by
          rw [← hkm]; dsimp only [rSeq]; rw [pow_succ]; ring
        linarith
      have hzb := hheight_ball (hr_pos k) hs (reducedBoundary_subset_perimeterSupport hzR.1)
        ((hzG k).trans hδ₁_le_e₁)
      have hw_ball : w ∈ ball z (rSeq k) := by rw [mem_ball, dist_eq_norm]; exact hlt_rk
      have hbd1 : |(w - z) (Fin.last n)| ≤ (1 / 8) * rSeq k := by
        have h1 := hzb w ⟨hw.1, hw_ball⟩
        have h2 :
            C_h * tiltExcess s z (2 * rSeq k) (eLast n) ^ ((4 * n + 2 : ℝ)⁻¹) ≤ 1 / 8 := by
          have hnn := tiltExcess_nonneg s z (by positivity : 0 ≤ 2 * rSeq k) (norm_eLast n)
          have hrpow := Real.rpow_le_rpow hnn (hzG k)
            (by positivity : (0 : ℝ) ≤ (4 * n + 2 : ℝ)⁻¹)
          exact (mul_le_mul_of_nonneg_left hrpow hCh.le).trans hδ₁_height
        exact h1.trans (mul_le_mul_of_nonneg_right h2 (hr_pos k).le)
      have hbd2 : |w (Fin.last n) - z (Fin.last n)| ≤ (1 / 4) * ‖w - z‖ := by
        change |(w - z) (Fin.last n)| ≤ _; linarith
      have hsq := norm_sq_eq_projInit_add_last (w - z)
      rw [map_sub] at hsq
      have hlast_sq : (w (Fin.last n) - z (Fin.last n)) ^ 2 ≤ (1 / 16) * ‖w - z‖ ^ 2 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg (w (Fin.last n) - z (Fin.last n)), norm_nonneg (w - z)]
      have hlast_def : (w - z) (Fin.last n) = w (Fin.last n) - z (Fin.last n) := rfl
      rw [hlast_def] at hsq
      have hfinal_sq : (w (Fin.last n) - z (Fin.last n)) ^ 2 ≤
          ((1 / 3 : ℝ) * ‖projInit n w - projInit n z‖) ^ 2 := by nlinarith
      rw [← sq_abs] at hfinal_sq
      nlinarith [abs_nonneg (w (Fin.last n) - z (Fin.last n)),
        norm_nonneg (projInit n w - projInit n z)]
    · push Not at hsmall
      have hzh : |z (Fin.last n)| ≤ 1 / 48 :=
        (hheight0 z ⟨reducedBoundary_subset_perimeterSupport hzR.1, hcyl_ball hzR.2⟩).trans
          hh_le48
      have hwh : |w (Fin.last n)| ≤ 1 / 48 :=
        (hheight0 w ⟨hw.1, hcyl_ball hw.2⟩).trans hh_le48
      have hdiff_h : |w (Fin.last n) - z (Fin.last n)| ≤ 1 / 24 := by
        have := abs_sub (w (Fin.last n)) (z (Fin.last n)); linarith
      have hsq := norm_sq_eq_projInit_add_last (w - z)
      rw [map_sub] at hsq
      have hlast_def : (w - z) (Fin.last n) = w (Fin.last n) - z (Fin.last n) := rfl
      rw [hlast_def] at hsq
      have hdiff_sq : (w (Fin.last n) - z (Fin.last n)) ^ 2 ≤ (1 / 24 : ℝ) ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (w (Fin.last n) - z (Fin.last n))]
      have hfinal_sq : (w (Fin.last n) - z (Fin.last n)) ^ 2 ≤
          ((1 / 3 : ℝ) * ‖projInit n w - projInit n z‖) ^ 2 := by
        nlinarith [norm_nonneg (w - z)]
      rw [← sq_abs] at hfinal_sq
      nlinarith [abs_nonneg (w (Fin.last n) - z (Fin.last n)),
        norm_nonneg (projInit n w - projInit n z)]

/-- Step 2: Bad-set Hausdorff measure bound via Vitali covering. -/
private lemma lipschitzGraph_bad_measure_le {n : ℕ}
    {δ₁ : ℝ} (hδ₁_pos : 0 < δ₁)
    {s : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hs : IsPerimeterMinimizerOn (⊤ : Opens _) s) :
    let rSeq : ℕ → ℝ := fun k ↦ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k
    let R_cyl : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
      reducedBoundary volume (⊤ : Opens _) s ∩ openCylinder (1 / 2) (1 / 2)
    let G : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
      {z ∈ R_cyl | ∀ k : ℕ, tiltExcess s z (2 * rSeq k) (eLast n) ≤ δ₁}
    let C_dens : ℝ := (n + 1 : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    μHE[n] (R_cyl \ G) ≤
      ENNReal.ofReal ((C_dens * 4 ^ n * δ₁⁻¹ * 2 ^ n) * tiltExcess s 0 2 (eLast n)) := by
  intro rSeq R_cyl G C_dens
  set B_bad : Set (EuclideanSpace ℝ (Fin (n + 1))) := R_cyl \ G
  set E : ℝ := tiltExcess s 0 2 (eLast n)
  have hE_nn : 0 ≤ E := tiltExcess_nonneg s 0 (by norm_num) (norm_eLast n)
  have hCdens_pos : 0 < C_dens := mul_pos (by positivity)
    (ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne)
  have hr_le (k : ℕ) : 2 * rSeq k ≤ 1 / 2 := by
    have h1 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    dsimp only [rSeq]; linarith
  have hcyl_ball : openCylinder (n := n) (1 / 2) (1 / 2) ⊆ ball 0 1 :=
    openCylinder_subset_ball zero_le_one (by norm_num)
  have hbad_ex : ∀ z ∈ B_bad, ∃ k : ℕ, δ₁ < tiltExcess s z (2 * rSeq k) (eLast n) := by
    intro z ⟨hzR, hznotG⟩
    by_contra hall; push Not at hall
    exact hznotG ⟨hzR, hall⟩
  classical
  let ρ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun z ↦
    if hz : z ∈ B_bad then 2 * rSeq (hbad_ex z hz).choose else 0
  have hρ_pos {z} (hz : z ∈ B_bad) : 0 < ρ z := by
    simp only [ρ, hz, ↓reduceDIte]; positivity
  have hρ_le {z} (hz : z ∈ B_bad) : ρ z ≤ 1 / 2 := by
    simp only [ρ, hz, ↓reduceDIte]; exact hr_le _
  have hρ_ex {z} (hz : z ∈ B_bad) : δ₁ < tiltExcess s z (ρ z) (eLast n) := by
    simp only [ρ, hz, ↓reduceDIte]; exact (hbad_ex z hz).choose_spec
  obtain ⟨U, hU_sub, hU_disj, hU_cov⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_ball B_bad id ρ (1 / 2)
      (fun z hz ↦ hρ_le hz) 4 (by norm_num)
  have hU_count : U.Countable :=
    hU_disj.countable_of_isOpen (fun _ _ ↦ isOpen_ball)
      (fun b hb ↦ ⟨b, mem_ball_self (hρ_pos (hU_sub hb))⟩)
  have hcov_B : B_bad ⊆
      ⋃ b ∈ U, reducedBoundary volume (⊤ : Opens _) s ∩ ball b (4 * ρ b) := by
    intro z hz
    obtain ⟨b, hbU, hsub⟩ := hU_cov z hz
    exact mem_biUnion hbU ⟨hz.1.1, hsub (mem_ball_self (hρ_pos hz))⟩
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - 1 = n := by simp
  set f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
    fun z ↦ 1 - ⟪outerNormal volume (⊤ : Opens _) s z, eLast n⟫
  have hball_bd (b : EuclideanSpace ℝ (Fin (n + 1))) (hbU : b ∈ U) :
      μHE[n] (reducedBoundary volume (⊤ : Opens _) s ∩ ball b (4 * ρ b)) ≤
        ENNReal.ofReal (C_dens * 4 ^ n * δ₁⁻¹) *
          ∫⁻ z in reducedBoundary volume (⊤ : Opens _) s ∩ ball b (ρ b),
            ENNReal.ofReal (f z) ∂μHE[n] := by
    have hb : b ∈ B_bad := hU_sub hbU
    have hρb : 0 < ρ b := hρ_pos hb
    have hup := perimeter_ball_upper_bound hs b (by positivity : 0 < 4 * ρ b)
    have hex := hρ_ex hb
    rw [tiltExcess_eq] at hex
    simp only [hfin] at hex
    have hint_ge : δ₁ * (ρ b) ^ n ≤
        ∫ z in reducedBoundary volume (⊤ : Opens _) s ∩ ball b (ρ b), f z ∂μHE[n] := by
      have h1 : δ₁ ≤ (ρ b ^ n)⁻¹ *
          ∫ z in reducedBoundary volume (⊤ : Opens _) s ∩ ball b (ρ b), f z ∂μHE[n] :=
        hex.le
      have h2 := mul_le_mul_of_nonneg_left h1 (pow_nonneg hρb.le n)
      rwa [mul_inv_cancel_left₀ (pow_ne_zero n hρb.ne'), mul_comm] at h2
    have hofReal_int : ENNReal.ofReal
        (∫ z in reducedBoundary volume (⊤ : Opens _) s ∩ ball b (ρ b), f z ∂μHE[n]) =
        ∫⁻ z in reducedBoundary volume (⊤ : Opens _) s ∩ ball b (ρ b),
          ENNReal.ofReal (f z) ∂μHE[n] :=
      ofReal_integral_eq_lintegral_ofReal (integrableOn_one_sub_inner_ball s (eLast n) b (ρ b))
        (ae_restrict_of_forall_mem
          (measurableSet_reducedBoundary_measurability.inter measurableSet_ball)
          fun z hz ↦ one_sub_inner_outerNormal_nonneg hz.1 (norm_eLast n))
    calc μHE[n] (reducedBoundary volume (⊤ : Opens _) s ∩ ball b (4 * ρ b))
        ≤ ENNReal.ofReal (C_dens * (4 * ρ b) ^ n) := hup
      _ = ENNReal.ofReal ((C_dens * 4 ^ n * δ₁⁻¹) * (δ₁ * (ρ b) ^ n)) := by
          congr 1; rw [mul_pow]; field_simp [hδ₁_pos.ne']
      _ = ENNReal.ofReal (C_dens * 4 ^ n * δ₁⁻¹) * ENNReal.ofReal (δ₁ * (ρ b) ^ n) :=
          ENNReal.ofReal_mul (by positivity)
      _ ≤ ENNReal.ofReal (C_dens * 4 ^ n * δ₁⁻¹) *
            ENNReal.ofReal (∫ z in reducedBoundary volume (⊤ : Opens _) s ∩ ball b (ρ b),
              f z ∂μHE[n]) :=
          mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hint_ge) bot_le
      _ = ENNReal.ofReal (C_dens * 4 ^ n * δ₁⁻¹) *
            ∫⁻ z in reducedBoundary volume (⊤ : Opens _) s ∩ ball b (ρ b),
              ENNReal.ofReal (f z) ∂μHE[n] := by rw [hofReal_int]
  have hdisj_rb : U.PairwiseDisjoint
      (fun b ↦ reducedBoundary volume (⊤ : Opens _) s ∩ ball b (ρ b)) :=
    fun a ha b hb hab ↦ (hU_disj ha hb hab).mono inter_subset_right inter_subset_right
  have hunion_sub : (⋃ b ∈ U, reducedBoundary volume (⊤ : Opens _) s ∩ ball b (ρ b)) ⊆
      reducedBoundary volume (⊤ : Opens _) s ∩ ball 0 2 := by
    refine iUnion₂_subset fun b hbU z ⟨hzR, hzb⟩ ↦ ⟨hzR, ?_⟩
    have hb_ball : b ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
      hcyl_ball (hU_sub hbU).1.2
    rw [mem_ball, dist_eq_norm] at hzb
    rw [mem_ball_zero_iff] at hb_ball ⊢
    have h1 : ‖z‖ ≤ ‖b‖ + ‖z - b‖ := norm_le_insert' z b
    linarith [hρ_le (hU_sub hbU)]
  have hlint2 : ∫⁻ z in reducedBoundary volume (⊤ : Opens _) s ∩ ball 0 2,
      ENNReal.ofReal (f z) ∂μHE[n] = ENNReal.ofReal (2 ^ n * E) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_one_sub_inner_ball s (eLast n) 0 2)
      (ae_restrict_of_forall_mem
        (measurableSet_reducedBoundary_measurability.inter measurableSet_ball)
        fun z hz ↦ one_sub_inner_outerNormal_nonneg hz.1 (norm_eLast n))]
    congr 1
    have hE_eq : E = (2 ^ n)⁻¹ *
        ∫ z in reducedBoundary volume (⊤ : Opens _) s ∩ ball 0 2, f z ∂μHE[n] := by
      dsimp only [E]; rw [tiltExcess_eq]; simp only [hfin, f]
    rw [hE_eq, mul_inv_cancel_left₀ (by positivity : (2 : ℝ) ^ n ≠ 0)]
  calc μHE[n] B_bad
      ≤ μHE[n] (⋃ b ∈ U, reducedBoundary volume (⊤ : Opens _) s ∩ ball b (4 * ρ b)) :=
        measure_mono hcov_B
    _ ≤ ∑' b : U,
          μHE[n] (reducedBoundary volume (⊤ : Opens _) s ∩ ball b.1 (4 * ρ b.1)) :=
        measure_biUnion_le μHE[n] hU_count _
    _ ≤ ∑' b : U, (ENNReal.ofReal (C_dens * 4 ^ n * δ₁⁻¹) *
          ∫⁻ z in reducedBoundary volume (⊤ : Opens _) s ∩ ball b.1 (ρ b.1),
            ENNReal.ofReal (f z) ∂μHE[n]) :=
        tsum_le_tsum fun b ↦ hball_bd b.1 b.2
    _ = ENNReal.ofReal (C_dens * 4 ^ n * δ₁⁻¹) *
          ∑' b : U, ∫⁻ z in reducedBoundary volume (⊤ : Opens _) s ∩ ball b.1 (ρ b.1),
            ENNReal.ofReal (f z) ∂μHE[n] := by
        rw [ENNReal.tsum_mul_left]
    _ = ENNReal.ofReal (C_dens * 4 ^ n * δ₁⁻¹) *
          ∫⁻ z in ⋃ b ∈ U, reducedBoundary volume (⊤ : Opens _) s ∩ ball b (ρ b),
            ENNReal.ofReal (f z) ∂μHE[n] := by
        congr 1
        exact (lintegral_biUnion hU_count
          (fun _ _ ↦ measurableSet_reducedBoundary_measurability.inter measurableSet_ball)
          hdisj_rb _).symm
    _ ≤ ENNReal.ofReal (C_dens * 4 ^ n * δ₁⁻¹) *
          ∫⁻ z in reducedBoundary volume (⊤ : Opens _) s ∩ ball 0 2,
            ENNReal.ofReal (f z) ∂μHE[n] :=
        mul_le_mul_of_nonneg_left (lintegral_mono_set hunion_sub) bot_le
    _ = ENNReal.ofReal ((C_dens * 4 ^ n * δ₁⁻¹ * 2 ^ n) * E) := by
        rw [hlint2, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

/-- Step 3: Dirichlet energy bound
`∫_{B'_{1/2}} ‖∇u‖² ≤ (3 * (C₁ + 2^n) + C₁ / 9) * E`. -/
private lemma lipschitzGraph_dirichlet_le {n : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hs : IsPerimeterMinimizerOn (⊤ : Opens _) s)
    {h C₁ : ℝ} (hh_nn : 0 ≤ h) (hh_le48 : h ≤ 1 / 48) (hC₁ : 0 < C₁)
    (hheight0 : ∀ z ∈ perimeterSupport (⊤ : Opens _) s ∩ ball 0 1, |z (Fin.last n)| ≤ h)
    (hslab1 : volume (s ∩ openSlab (n := n) (1 / 2) h (1 / 2)) = 0)
    (hslab2 : volume (openSlab (n := n) (1 / 2) (-(1 / 2)) (-h) \ s) = 0)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_lip : LipschitzWith (1 / 3 : ℝ≥0) u)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA_meas : MeasurableSet A)
    (hA_sub : A ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2))
    (hG_sub : (fun x' ↦ graphSplitCLE n (x', u x')) '' A ⊆
      reducedBoundary volume (⊤ : Opens _) s ∩ openCylinder (1 / 2) (1 / 2))
    (hmiss_le : volume (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) \ A) ≤
      ENNReal.ofReal (C₁ * tiltExcess s 0 2 (eLast n))) :
    ∫ x' in ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2), ‖gradient u x'‖ ^ 2 ≤
      (3 * (C₁ + 2 ^ n) + C₁ / 9) * tiltExcess s 0 2 (eLast n) := by
  set E : ℝ := tiltExcess s 0 2 (eLast n)
  have hE_nn : 0 ≤ E := tiltExcess_nonneg s 0 (by norm_num) (norm_eLast n)
  set R_cyl : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    reducedBoundary volume (⊤ : Opens _) s ∩ openCylinder (1 / 2) (1 / 2)
  set G : Set (EuclideanSpace ℝ (Fin (n + 1))) := (fun x' ↦ graphSplitCLE n (x', u x')) '' A
  have hcyl_ball : openCylinder (n := n) (1 / 2) (1 / 2) ⊆ ball 0 1 :=
    openCylinder_subset_ball zero_le_one (by norm_num)
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - 1 = n := by simp
  have hR_cyl_fin : μHE[n] R_cyl < (∞ : ℝ≥0∞) :=
    lt_of_le_of_lt (measure_mono (inter_subset_inter_right _ hcyl_ball))
      (reducedBoundary_inter_ball_lt_top s 0 1)
  have hgrad_aesm : AEStronglyMeasurable (fun x' ↦ gradient u x') volume := by
    have h1 : Measurable (fun x' ↦ fderiv ℝ u x') := measurable_fderiv ℝ u
    exact ((InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ (Fin n))).symm.continuous.measurable.comp h1).aestronglyMeasurable
  have hgrad_sq_int (S : Set (EuclideanSpace ℝ (Fin n))) (hS : S ⊆ ball 0 (1 / 2)) :
      IntegrableOn (fun x' ↦ ‖gradient u x'‖ ^ 2) S volume := by
    refine Integrable.mono' (integrableOn_const (C := ((1 / 3 : ℝ) ^ 2))
      (lt_of_le_of_lt (measure_mono hS) measure_ball_lt_top).ne)
      (hgrad_aesm.norm.pow 2).restrict (Eventually.of_forall fun x' ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 : ‖gradient u x'‖ ≤ 1 / 3 := by
      simpa using norm_gradient_le_of_lipschitz hu_lip x'
    nlinarith [norm_nonneg (gradient u x')]
  have hA_int : IntegrableOn (fun x' ↦ Real.sqrt (1 + ‖fderiv ℝ u x'‖ ^ 2)) A volume := by
    have hmeas : AEStronglyMeasurable
        (fun x' ↦ Real.sqrt (1 + ‖fderiv ℝ u x'‖ ^ 2)) volume := by
      have heq : (fun x' ↦ Real.sqrt (1 + ‖fderiv ℝ u x'‖ ^ 2)) =
          fun x' ↦ Real.sqrt (1 + ‖gradient u x'‖ ^ 2) := by
        ext x'; rw [norm_gradient_eq_norm_fderiv']
      rw [heq]
      exact Real.continuous_sqrt.comp_aestronglyMeasurable
        (aestronglyMeasurable_const.add (hgrad_aesm.norm.pow 2))
    refine Integrable.mono' (integrableOn_const (C := 2)
      (lt_of_le_of_lt (measure_mono hA_sub) measure_ball_lt_top).ne)
      hmeas.restrict (Eventually.of_forall fun x' ↦ ?_)
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have h1 : ‖fderiv ℝ u x'‖ ≤ 1 / 3 := by
      simpa using norm_fderiv_le_of_lipschitz ℝ hu_lip (x₀ := x')
    have h2 : 1 + ‖fderiv ℝ u x'‖ ^ 2 ≤ 2 ^ 2 := by
      nlinarith [norm_nonneg (fderiv ℝ u x')]
    exact (Real.sqrt_le_sqrt h2).trans (by rw [Real.sqrt_sq (by norm_num)])
  have harea_A : (μHE[n] G).toReal = ∫ x' in A, Real.sqrt (1 + ‖fderiv ℝ u x'‖ ^ 2) := by
    rw [euclideanHausdorffMeasure_graphSplitCLE_image hu_lip hA_meas,
      ← ofReal_integral_eq_lintegral_ofReal hA_int
        (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _),
      ENNReal.toReal_ofReal (setIntegral_nonneg hA_meas fun _ _ ↦ Real.sqrt_nonneg _)]
  have hproj_half := projection_identity_cylinder hs.1 (ρ := 1 / 2) (H := 1 / 2)
    (by norm_num) hh_nn (hh_le48.trans_lt (by norm_num))
    (fun z hz ↦ hheight0 z ⟨reducedBoundary_subset_perimeterSupport hz.1, hcyl_ball hz.2⟩)
    hslab1 hslab2
  have hf_cyl_int : IntegrableOn
      (fun z ↦ 1 - ⟪outerNormal volume (⊤ : Opens _) s z, eLast n⟫) R_cyl μHE[n] := by
    have h1 := integrableOn_one_sub_inner_outerNormal s (eLast n)
      (A := openCylinder (1 / 2) (1 / 2)) (isOpen_openCylinder _ _).measurableSet
      (by rw [hfin]; exact hR_cyl_fin)
    simpa only [hfin] using h1
  have hR_cyl_eq : (μHE[n] R_cyl).toReal =
      volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2)) +
        ∫ z in R_cyl, (1 - ⟪outerNormal volume (⊤ : Opens _) s z, eLast n⟫) ∂μHE[n] := by
    have h1 : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin (n + 1)) ↦ (1 : ℝ)) R_cyl μHE[n] :=
      integrableOn_const hR_cyl_fin.ne
    have h2 : IntegrableOn (fun z ↦ ⟪outerNormal volume (⊤ : Opens _) s z, eLast n⟫)
        R_cyl μHE[n] :=
      (h1.sub hf_cyl_int).congr (Eventually.of_forall fun z ↦ by
        simp only [Pi.sub_apply, sub_sub_cancel])
    have h3 := integral_sub h1 h2
    rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, hproj_half] at h3
    linarith
  have hR_cyl_ex :
      ∫ z in R_cyl, (1 - ⟪outerNormal volume (⊤ : Opens _) s z, eLast n⟫) ∂μHE[n] ≤
        2 ^ n * E := by
    have hsub : R_cyl ⊆ reducedBoundary volume (⊤ : Opens _) s ∩ ball 0 2 :=
      inter_subset_inter_right _ (hcyl_ball.trans (ball_subset_ball (by norm_num)))
    have hle := setIntegral_mono_set (integrableOn_one_sub_inner_ball s (eLast n) 0 2)
      (ae_restrict_of_forall_mem
        (measurableSet_reducedBoundary_measurability.inter measurableSet_ball)
        fun z hz ↦ one_sub_inner_outerNormal_nonneg hz.1 (norm_eLast n))
      (Eventually.of_forall hsub)
    have hE_eq : 2 ^ n * E =
        ∫ z in reducedBoundary volume (⊤ : Opens _) s ∩ ball 0 2,
          (1 - ⟪outerNormal volume (⊤ : Opens _) s z, eLast n⟫) ∂μHE[n] := by
      dsimp only [E]; rw [tiltExcess_eq]; simp only [hfin]
      rw [mul_inv_cancel_left₀ (by positivity : (2 : ℝ) ^ n ≠ 0)]
    linarith
  have hvol_split : volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2)) =
      volume.real A + volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) \ A) := by
    have h1 := measure_inter_add_sdiff (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2)) hA_meas
      (μ := volume)
    rw [inter_eq_right.mpr hA_sub] at h1
    have h2 := congrArg ENNReal.toReal h1
    rw [ENNReal.toReal_add (lt_of_le_of_lt (measure_mono hA_sub) measure_ball_lt_top).ne
      (lt_of_le_of_lt (measure_mono sdiff_subset) measure_ball_lt_top).ne] at h2
    simpa only [measureReal_def] using h2.symm
  have hmiss_real :
      volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) \ A) ≤ C₁ * E := by
    rw [measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmiss_le).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hA_lower : volume.real A + (1 / 3) * ∫ x' in A, ‖gradient u x'‖ ^ 2 ≤
      ∫ x' in A, Real.sqrt (1 + ‖fderiv ℝ u x'‖ ^ 2) := by
    have h1 : IntegrableOn (fun x' ↦ (1 : ℝ) + (1 / 3) * ‖gradient u x'‖ ^ 2) A volume :=
      (integrableOn_const (lt_of_le_of_lt (measure_mono hA_sub) measure_ball_lt_top).ne).add
        ((hgrad_sq_int A hA_sub).const_mul (1 / 3))
    have hle := setIntegral_mono_on h1 hA_int hA_meas fun x' _ ↦ by
      rw [norm_gradient_eq_norm_fderiv']
      have ht : ‖fderiv ℝ u x'‖ ≤ 1 / 3 := by
        simpa using norm_fderiv_le_of_lipschitz ℝ hu_lip (x₀ := x')
      have ht2 : ‖fderiv ℝ u x'‖ ^ 2 ≤ 1 / 9 := by
        nlinarith [norm_nonneg (fderiv ℝ u x')]
      have hsq :
          (1 + (1 / 3) * ‖fderiv ℝ u x'‖ ^ 2) ^ 2 ≤ 1 + ‖fderiv ℝ u x'‖ ^ 2 := by
        nlinarith [sq_nonneg ‖fderiv ℝ u x'‖]
      exact (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt hsq)
    rw [integral_add (integrableOn_const
          (lt_of_le_of_lt (measure_mono hA_sub) measure_ball_lt_top).ne)
        ((hgrad_sq_int A hA_sub).const_mul (1 / 3)),
      setIntegral_const, smul_eq_mul, mul_one, integral_const_mul] at hle
    exact hle
  have hG_le_R : (μHE[n] G).toReal ≤ (μHE[n] R_cyl).toReal :=
    ENNReal.toReal_mono hR_cyl_fin.ne (measure_mono hG_sub)
  have hdir_A : ∫ x' in A, ‖gradient u x'‖ ^ 2 ≤ 3 * (C₁ + 2 ^ n) * E := by linarith
  have hdir_miss : ∫ x' in ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) \ A,
      ‖gradient u x'‖ ^ 2 ≤ (C₁ / 9) * E := by
    have h1 := setIntegral_mono_on (hgrad_sq_int _ sdiff_subset)
      (integrableOn_const (C := (1 / 9 : ℝ))
        (lt_of_le_of_lt (measure_mono sdiff_subset) measure_ball_lt_top).ne)
      (measurableSet_ball.diff hA_meas) fun x' _ ↦ by
        have ht : ‖gradient u x'‖ ≤ 1 / 3 := by
          simpa using norm_gradient_le_of_lipschitz hu_lip x'
        nlinarith [norm_nonneg (gradient u x')]
    rw [setIntegral_const, smul_eq_mul] at h1
    linarith
  have hsplit_int :
      ∫ x' in ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2), ‖gradient u x'‖ ^ 2 =
        (∫ x' in A, ‖gradient u x'‖ ^ 2) +
          ∫ x' in ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) \ A, ‖gradient u x'‖ ^ 2 := by
    have h1 := setIntegral_union disjoint_sdiff_self_right
      (measurableSet_ball.diff hA_meas) (hgrad_sq_int A hA_sub) (hgrad_sq_int _ sdiff_subset)
    rwa [union_sdiff_cancel hA_sub] at h1
  rw [hsplit_int]; linarith

/-- Step 4: Harmonicity error bound
`|∫_{B'_{1/2}} ⟪∇φ, ∇u⟫| ≤ (C₁ + C₃ / 6 + C₁ / 3) * M * E`. -/
private lemma lipschitzGraph_harmonic_err_le {n : ℕ} (hn : 1 ≤ n)
    {s : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hs : IsPerimeterMinimizerOn (⊤ : Opens _) s)
    {h C₁ C₃ : ℝ} (hh_le48 : h ≤ 1 / 48) (hC₁ : 0 < C₁)
    (hheight0 : ∀ z ∈ perimeterSupport (⊤ : Opens _) s ∩ ball 0 1, |z (Fin.last n)| ≤ h)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_lip : LipschitzWith (1 / 3 : ℝ≥0) u)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA_meas : MeasurableSet A)
    (hA_sub : A ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2))
    {G : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hG_meas : MeasurableSet G)
    (hG_sub : G ⊆ reducedBoundary volume (⊤ : Opens _) s ∩ openCylinder (1 / 2) (1 / 2))
    (hG_img : (fun x' ↦ graphSplitCLE n (x', u x')) '' A = G)
    (hB_bad_le : μHE[n] ((reducedBoundary volume (⊤ : Opens _) s ∩
        openCylinder (1 / 2) (1 / 2)) \ G) ≤
      ENNReal.ofReal (C₁ * tiltExcess s 0 2 (eLast n)))
    (hmiss_le : volume (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) \ A) ≤
      ENNReal.ofReal (C₁ * tiltExcess s 0 2 (eLast n)))
    (hdir_le : ∫ x' in ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2), ‖gradient u x'‖ ^ 2 ≤
      C₃ * tiltExcess s 0 2 (eLast n))
    (hae_normal : ∀ᵐ x' ∂(volume.restrict A),
      outerNormal volume (⊤ : Opens _) s (graphSplitCLE n (x', u x')) (Fin.last n) =
        (Real.sqrt (1 + ‖gradient u x'‖ ^ 2))⁻¹ ∧
      projInit n (outerNormal volume (⊤ : Opens _) s (graphSplitCLE n (x', u x'))) =
        -((Real.sqrt (1 + ‖gradient u x'‖ ^ 2))⁻¹ • gradient u x'))
    {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ_cd : ContDiff ℝ 1 φ) (hφ_hc : HasCompactSupport φ)
    (hφ_supp : tsupport φ ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2))
    {M : ℝ} (hM : 0 ≤ M) (hφ_bd : ∀ x', ‖fderiv ℝ φ x'‖ ≤ M) :
    |∫ x' in ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
      ⟪gradient φ x', gradient u x'⟫| ≤
      (C₁ + C₃ / 6 + C₁ / 3) * M * tiltExcess s 0 2 (eLast n) := by
  set E : ℝ := tiltExcess s 0 2 (eLast n)
  have hE_nn : 0 ≤ E := tiltExcess_nonneg s 0 (by norm_num) (norm_eLast n)
  set R_cyl : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    reducedBoundary volume (⊤ : Opens _) s ∩ openCylinder (1 / 2) (1 / 2)
  set B_bad : Set (EuclideanSpace ℝ (Fin (n + 1))) := R_cyl \ G
  have hR_cyl_meas : MeasurableSet R_cyl :=
    measurableSet_reducedBoundary_measurability.inter (isOpen_openCylinder _ _).measurableSet
  have hcyl_ball : openCylinder (n := n) (1 / 2) (1 / 2) ⊆ ball 0 1 :=
    openCylinder_subset_ball zero_le_one (by norm_num)
  have hR_cyl_fin : μHE[n] R_cyl < (∞ : ℝ≥0∞) :=
    lt_of_le_of_lt (measure_mono (inter_subset_inter_right _ hcyl_ball))
      (reducedBoundary_inter_ball_lt_top s 0 1)
  have hgrad_aesm : AEStronglyMeasurable (fun x' ↦ gradient u x') volume := by
    have h1 : Measurable (fun x' ↦ fderiv ℝ u x') := measurable_fderiv ℝ u
    exact ((InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ (Fin n))).symm.continuous.measurable.comp h1).aestronglyMeasurable
  have hgrad_sq_int (S : Set (EuclideanSpace ℝ (Fin n))) (hS : S ⊆ ball 0 (1 / 2)) :
      IntegrableOn (fun x' ↦ ‖gradient u x'‖ ^ 2) S volume := by
    refine Integrable.mono' (integrableOn_const (C := ((1 / 3 : ℝ) ^ 2))
      (lt_of_le_of_lt (measure_mono hS) measure_ball_lt_top).ne)
      (hgrad_aesm.norm.pow 2).restrict (Eventually.of_forall fun x' ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 : ‖gradient u x'‖ ≤ 1 / 3 := by
      simpa using norm_gradient_le_of_lipschitz hu_lip x'
    nlinarith [norm_nonneg (gradient u x')]
  have hgrad_φ_bd (x' : EuclideanSpace ℝ (Fin n)) : ‖gradient φ x'‖ ≤ M := by
    rw [norm_gradient_eq_norm_fderiv']; exact hφ_bd x'
  have hstat := integral_inner_gradient_outerNormal_eq_zero hn hs
    (fun z hz ↦ (hheight0 z ⟨reducedBoundary_subset_perimeterSupport hz.1,
      hcyl_ball hz.2⟩).trans (hh_le48.trans (by norm_num)))
    hφ_cd hφ_hc hφ_supp
  set F : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun z ↦
    ⟪gradient φ (projInit n z), projInit n (outerNormal volume (⊤ : Opens _) s z)⟫ *
      outerNormal volume (⊤ : Opens _) s z (Fin.last n)
  have hF_bd (z : EuclideanSpace ℝ (Fin (n + 1))) (hz : z ∈ R_cyl) : |F z| ≤ M := by
    have hν1 : ‖outerNormal volume (⊤ : Opens _) s z‖ = 1 := norm_outerNormal hz.1
    have h1 : |⟪gradient φ (projInit n z),
        projInit n (outerNormal volume (⊤ : Opens _) s z)⟫| ≤ M := by
      calc |⟪gradient φ (projInit n z), projInit n (outerNormal volume (⊤ : Opens _) s z)⟫|
          ≤ ‖gradient φ (projInit n z)‖ *
              ‖projInit n (outerNormal volume (⊤ : Opens _) s z)‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ M * 1 := mul_le_mul (hgrad_φ_bd _)
            ((norm_projInit_le _).trans_eq hν1) (norm_nonneg _) hM
        _ = M := mul_one M
    have h2 : |outerNormal volume (⊤ : Opens _) s z (Fin.last n)| ≤ 1 := by
      have hsq := norm_sq_eq_projInit_add_last (outerNormal volume (⊤ : Opens _) s z)
      rw [hν1, one_pow] at hsq
      have h3 : (outerNormal volume (⊤ : Opens _) s z (Fin.last n)) ^ 2 ≤ 1 ^ 2 := by
        nlinarith [sq_nonneg ‖projInit n (outerNormal volume (⊤ : Opens _) s z)‖]
      rw [← sq_abs] at h3
      nlinarith [abs_nonneg (outerNormal volume (⊤ : Opens _) s z (Fin.last n))]
    rw [show F z = _ from rfl, abs_mul]
    exact (mul_le_mul h1 h2 (abs_nonneg _) hM).trans (by rw [mul_one])
  have hgrad_φ_cont : Continuous (gradient φ) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
      (hφ_cd.continuous_fderiv one_ne_zero)
  have hF_aesm : AEStronglyMeasurable F (μHE[n].restrict R_cyl) := by
    have hF_meas : Measurable (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦
        ⟪gradient φ (projInit n z),
            projInit n (outerNormalBorel volume (⊤ : Opens _) s z)⟫ *
          outerNormalBorel volume (⊤ : Opens _) s z (Fin.last n)) :=
      ((continuous_inner.measurable.comp
          ((hgrad_φ_cont.comp (projInit n).continuous).measurable.prodMk
            ((projInit n).continuous.measurable.comp measurable_outerNormalBorel))).mul
        ((EuclideanSpace.proj (Fin.last n)).continuous.measurable.comp
          measurable_outerNormalBorel))
    refine hF_meas.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem hR_cyl_meas] with z hz
    simp only [F, outerNormalBorel_of_mem hz.1]
  have hF_int : IntegrableOn F R_cyl μHE[n] := by
    refine Integrable.mono' (integrableOn_const (C := M) hR_cyl_fin.ne) hF_aesm ?_
    filter_upwards [ae_restrict_mem hR_cyl_meas] with z hz
    rw [Real.norm_eq_abs]; exact hF_bd z hz
  have hsplit_F : ∫ z in R_cyl, F z ∂μHE[n] =
      (∫ z in G, F z ∂μHE[n]) + ∫ z in B_bad, F z ∂μHE[n] := by
    have h1 := setIntegral_union disjoint_sdiff_self_right
      (hR_cyl_meas.diff hG_meas) (hF_int.mono_set hG_sub) (hF_int.mono_set sdiff_subset)
    rwa [union_sdiff_cancel hG_sub] at h1
  have hB_est : |∫ z in B_bad, F z ∂μHE[n]| ≤ M * (C₁ * E) := by
    calc |∫ z in B_bad, F z ∂μHE[n]|
        ≤ ∫ z in B_bad, |F z| ∂μHE[n] := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm F
      _ ≤ ∫ _ in B_bad, M ∂μHE[n] := by
          refine setIntegral_mono_on (hF_int.mono_set sdiff_subset).abs
            (integrableOn_const (lt_of_le_of_lt (measure_mono sdiff_subset) hR_cyl_fin).ne)
            (hR_cyl_meas.diff hG_meas) fun z hz ↦ hF_bd z hz.1
      _ = M * (μHE[n] B_bad).toReal := by
          rw [setIntegral_const, smul_eq_mul, measureReal_def, mul_comm]
      _ ≤ M * (C₁ * E) := by
          refine mul_le_mul_of_nonneg_left ?_ hM
          exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hB_bad_le).trans_eq
            (ENNReal.toReal_ofReal (by positivity))
  have hG_eval : ∫ z in G, F z ∂μHE[n] =
      -∫ x' in A, ⟪gradient φ x', gradient u x'⟫ *
        (Real.sqrt (1 + ‖gradient u x'‖ ^ 2))⁻¹ := by
    rw [← hG_img, integral_graphSplitCLE_image hu_lip hA_meas F, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [hae_normal] with x' ⟨hlast, hproj⟩
    have hsqrt_pos : 0 < Real.sqrt (1 + ‖gradient u x'‖ ^ 2) :=
      Real.sqrt_pos.mpr (by positivity)
    have hnorm_eq : ‖fderiv ℝ u x'‖ = ‖gradient u x'‖ :=
      (norm_gradient_eq_norm_fderiv' u x').symm
    dsimp only [F]
    rw [projInit_graphSplitCLE, hproj, hlast, hnorm_eq, inner_neg_right, real_inner_smul_right]
    field_simp [hsqrt_pos.ne']
  have hinner_aesm :
      AEStronglyMeasurable (fun x' ↦ ⟪gradient φ x', gradient u x'⟫) volume :=
    hgrad_φ_cont.aestronglyMeasurable.inner hgrad_aesm
  have hinner_bd (x' : EuclideanSpace ℝ (Fin n)) :
      |⟪gradient φ x', gradient u x'⟫| ≤ M / 3 := by
    calc |⟪gradient φ x', gradient u x'⟫|
        ≤ ‖gradient φ x'‖ * ‖gradient u x'‖ := abs_real_inner_le_norm _ _
      _ ≤ M * (1 / 3) := mul_le_mul (hgrad_φ_bd x')
          (by simpa using norm_gradient_le_of_lipschitz hu_lip x') (norm_nonneg _) hM
      _ = M / 3 := by ring
  have hinner_int (S : Set (EuclideanSpace ℝ (Fin n))) (hS : S ⊆ ball 0 (1 / 2)) :
      IntegrableOn (fun x' ↦ ⟪gradient φ x', gradient u x'⟫) S volume :=
    Integrable.mono' (integrableOn_const (C := M / 3)
        (lt_of_le_of_lt (measure_mono hS) measure_ball_lt_top).ne)
      hinner_aesm.restrict (Eventually.of_forall fun x' ↦ by
        rw [Real.norm_eq_abs]; exact hinner_bd x')
  have hinner_inv_int : IntegrableOn
      (fun x' ↦ ⟪gradient φ x', gradient u x'⟫ *
        (Real.sqrt (1 + ‖gradient u x'‖ ^ 2))⁻¹)
      A volume := by
    have haesm : AEStronglyMeasurable
        (fun x' ↦ ⟪gradient φ x', gradient u x'⟫ *
          (Real.sqrt (1 + ‖gradient u x'‖ ^ 2))⁻¹)
        volume :=
      hinner_aesm.mul
        ((measurable_inv.comp_aemeasurable
          (Real.continuous_sqrt.comp_aestronglyMeasurable
            (aestronglyMeasurable_const.add
              (hgrad_aesm.norm.pow 2))).aemeasurable).aestronglyMeasurable)
    refine Integrable.mono' (integrableOn_const (C := M / 3)
        (lt_of_le_of_lt (measure_mono hA_sub) measure_ball_lt_top).ne) haesm.restrict
      (Eventually.of_forall fun x' ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hinv1 : |(Real.sqrt (1 + ‖gradient u x'‖ ^ 2))⁻¹| ≤ 1 := by
      rw [abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_le_one_iff₀]
      exact Or.inr (Real.one_le_sqrt.mpr (by linarith [sq_nonneg ‖gradient u x'‖]))
    exact (mul_le_mul (hinner_bd x') hinv1 (abs_nonneg _) (by positivity)).trans (by rw [mul_one])
  have hdiff_A : |(∫ x' in A, ⟪gradient φ x', gradient u x'⟫) -
      ∫ x' in A, ⟪gradient φ x', gradient u x'⟫ *
        (Real.sqrt (1 + ‖gradient u x'‖ ^ 2))⁻¹| ≤
      (M / 6) * (C₃ * E) := by
    rw [← integral_sub (hinner_int A hA_sub) hinner_inv_int]
    calc |∫ x' in A, (⟪gradient φ x', gradient u x'⟫ -
            ⟪gradient φ x', gradient u x'⟫ * (Real.sqrt (1 + ‖gradient u x'‖ ^ 2))⁻¹)|
        ≤ ∫ x' in A, |⟪gradient φ x', gradient u x'⟫ -
            ⟪gradient φ x', gradient u x'⟫ *
              (Real.sqrt (1 + ‖gradient u x'‖ ^ 2))⁻¹| := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun x' ↦ ⟪gradient φ x', gradient u x'⟫ -
              ⟪gradient φ x', gradient u x'⟫ * (Real.sqrt (1 + ‖gradient u x'‖ ^ 2))⁻¹)
      _ ≤ ∫ x' in A, (M / 6) * ‖gradient u x'‖ ^ 2 := by
          refine setIntegral_mono_on ((hinner_int A hA_sub).sub hinner_inv_int).abs
            ((hgrad_sq_int A hA_sub).const_mul (M / 6)) hA_meas fun x' _ ↦ ?_
          set t := ‖gradient u x'‖
          have ht_nn : 0 ≤ t := norm_nonneg _
          set s1 := Real.sqrt (1 + t ^ 2)
          have hs1_ge1 : 1 ≤ s1 := Real.one_le_sqrt.mpr (by nlinarith)
          have hnn_sub : 0 ≤ 1 - s1⁻¹ := by
            rw [sub_nonneg]; exact inv_le_one_of_one_le₀ hs1_ge1
          have h1_sub : 1 - s1⁻¹ ≤ t ^ 2 / 2 := by
            have hsq : s1 ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
            have hfac : (1 - s1⁻¹) * (s1 * (s1 + 1)) = t ^ 2 := by
              have hs1_ne : s1 ≠ 0 := by linarith
              field_simp [hs1_ne]; linarith
            have hden : 2 ≤ s1 * (s1 + 1) := by nlinarith
            nlinarith
          have hfac2 : ⟪gradient φ x', gradient u x'⟫ -
              ⟪gradient φ x', gradient u x'⟫ * s1⁻¹ =
              ⟪gradient φ x', gradient u x'⟫ * (1 - s1⁻¹) := by ring
          rw [hfac2, abs_mul, abs_of_nonneg hnn_sub]
          calc |⟪gradient φ x', gradient u x'⟫| * (1 - s1⁻¹)
              ≤ (M / 3) * (t ^ 2 / 2) :=
                mul_le_mul (hinner_bd x') h1_sub hnn_sub (by positivity)
            _ = (M / 6) * t ^ 2 := by ring
      _ = (M / 6) * ∫ x' in A, ‖gradient u x'‖ ^ 2 := integral_const_mul _ _
      _ ≤ (M / 6) *
            ∫ x' in ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2), ‖gradient u x'‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact setIntegral_mono_set (hgrad_sq_int _ Subset.rfl)
            (Eventually.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall hA_sub)
      _ ≤ (M / 6) * (C₃ * E) := mul_le_mul_of_nonneg_left hdir_le (by positivity)
  have hmiss_int : |∫ x' in ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) \ A,
      ⟪gradient φ x', gradient u x'⟫| ≤ (M / 3) * (C₁ * E) := by
    have hmiss_real :
        volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) \ A) ≤ C₁ * E := by
      rw [measureReal_def]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmiss_le).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
    calc |∫ x' in ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) \ A,
            ⟪gradient φ x', gradient u x'⟫|
        ≤ ∫ x' in ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) \ A,
            |⟪gradient φ x', gradient u x'⟫| := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun x' ↦ ⟪gradient φ x', gradient u x'⟫)
      _ ≤ ∫ _ in ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) \ A, (M / 3) :=
          setIntegral_mono_on (hinner_int _ sdiff_subset).abs
            (integrableOn_const
              (lt_of_le_of_lt (measure_mono sdiff_subset) measure_ball_lt_top).ne)
            (measurableSet_ball.diff hA_meas) fun x' _ ↦ hinner_bd x'
      _ = (M / 3) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) \ A) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ (M / 3) * (C₁ * E) := mul_le_mul_of_nonneg_left hmiss_real (by positivity)
  have hsplit_inner : ∫ x' in ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
      ⟪gradient φ x', gradient u x'⟫ =
      (∫ x' in A, ⟪gradient φ x', gradient u x'⟫) +
        ∫ x' in ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) \ A,
          ⟪gradient φ x', gradient u x'⟫ := by
    have h1 := setIntegral_union disjoint_sdiff_self_right
      (measurableSet_ball.diff hA_meas) (hinner_int A hA_sub) (hinner_int _ sdiff_subset)
    rwa [union_sdiff_cancel hA_sub] at h1
  have hG_eq_B : ∫ x' in A, ⟪gradient φ x', gradient u x'⟫ *
      (Real.sqrt (1 + ‖gradient u x'‖ ^ 2))⁻¹ = ∫ z in B_bad, F z ∂μHE[n] := by
    rw [hsplit_F, hG_eval] at hstat; linarith
  rw [hsplit_inner]
  set I₁ : ℝ := (∫ x' in A, ⟪gradient φ x', gradient u x'⟫) -
    ∫ x' in A, ⟪gradient φ x', gradient u x'⟫ *
      (Real.sqrt (1 + ‖gradient u x'‖ ^ 2))⁻¹
  set I₂ : ℝ := ∫ z in B_bad, F z ∂μHE[n]
  set I₃ : ℝ := ∫ x' in ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) \ A,
    ⟪gradient φ x', gradient u x'⟫
  have hdecomp :
      (∫ x' in A, ⟪gradient φ x', gradient u x'⟫) + I₃ = (I₁ + I₂) + I₃ := by
    dsimp only [I₁, I₂]; rw [hG_eq_B]; ring
  rw [hdecomp]
  have htri : |(I₁ + I₂) + I₃| ≤ |I₁| + |I₂| + |I₃| :=
    (abs_add_le (I₁ + I₂) I₃).trans (add_le_add (abs_add_le I₁ I₂) le_rfl)
  linarith

end HelperSteps

section MainTheorem

/-- **De Giorgi Lipschitz graph approximation theorem**:
for `n ≥ 1`, there exist universal constants `e₀, C_h, C₁, C₃, C₄ > 0` such that whenever
`s` is a global perimeter minimizer in `ℝ^{n+1}` with `0 ∈ perimeterSupport ⊤ s` and
`E := tiltExcess s 0 2 (eLast n) ≤ e₀`, setting `h := C_h * E ^ ((4 * n + 2)⁻¹)` we have
`h ≤ 1 / 48` and there exist a `(1/3)`-Lipschitz function `u : ℝ^n → ℝ` with `|u| ≤ h` and
a measurable subset `A ⊆ ball 0 (1/2)` such that:
1. the graph of `u` over `A` lies in `∂*s ∩ openCylinder (1/2) (1/2)`;
2. the bad boundary remainder has `μHE[n]`-measure at most `C₁ * E`;
3. the uncovered base `ball 0 (1/2) \ A` has volume at most `C₁ * E`;
4. the Dirichlet energy `∫_{ball 0 (1/2)} ‖∇u‖²` is at most `C₃ * E`;
5. for every `φ ∈ C_c^1(ball 0 (1/2))` with `‖fderiv ℝ φ‖ ≤ M`,
   `|∫_{ball 0 (1/2)} ⟪∇φ, ∇u⟫| ≤ C₄ * M * E`. -/
theorem exists_lipschitz_graph_approx {n : ℕ} (hn : 1 ≤ n) :
    ∃ e₀ > (0 : ℝ), ∃ C_h > (0 : ℝ), ∃ C₁ > (0 : ℝ), ∃ C₃ > (0 : ℝ),
      ∃ C₄ > (0 : ℝ),
      ∀ {s : Set (EuclideanSpace ℝ (Fin (n + 1)))},
        IsPerimeterMinimizerOn (⊤ : Opens _) s →
        (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ perimeterSupport (⊤ : Opens _) s →
        tiltExcess s 0 2 (eLast n) ≤ e₀ →
        let E : ℝ := tiltExcess s 0 2 (eLast n)
        let h : ℝ := C_h * E ^ ((4 * n + 2 : ℝ)⁻¹)
        h ≤ 1 / 48 ∧
        ∃ (u : EuclideanSpace ℝ (Fin n) → ℝ) (A : Set (EuclideanSpace ℝ (Fin n))),
          LipschitzWith (1 / 3 : ℝ≥0) u ∧
          (∀ x', |u x'| ≤ h) ∧
          MeasurableSet A ∧
          A ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) ∧
          ((fun x' ↦ graphSplitCLE n (x', u x')) '' A ⊆
            reducedBoundary volume (⊤ : Opens _) s ∩ openCylinder (1 / 2) (1 / 2)) ∧
          (μHE[n] ((reducedBoundary volume (⊤ : Opens _) s ∩ openCylinder (1 / 2) (1 / 2)) \
              ((fun x' ↦ graphSplitCLE n (x', u x')) '' A)) ≤ ENNReal.ofReal (C₁ * E)) ∧
          (volume (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) \ A) ≤
            ENNReal.ofReal (C₁ * E)) ∧
          (∫ x' in ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
              ‖gradient u x'‖ ^ 2 ≤ C₃ * E) ∧
          (∀ φ : EuclideanSpace ℝ (Fin n) → ℝ,
            ContDiff ℝ 1 φ → HasCompactSupport φ →
            tsupport φ ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) →
            ∀ M : ℝ, 0 ≤ M → (∀ x', ‖fderiv ℝ φ x'‖ ≤ M) →
              |∫ x' in ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
                ⟪gradient φ x', gradient u x'⟫| ≤ C₄ * M * E) := by
  obtain ⟨e₁, he₁, C_h, hCh, hheight_ball⟩ := exists_heightBound_of_tiltExcess_ball hn
  set δ₁ : ℝ := min e₁ ((1 / (8 * C_h)) ^ (4 * n + 2))
  have hδ₁_pos : 0 < δ₁ := lt_min he₁ (by positivity)
  have hδ₁_le_e₁ : δ₁ ≤ e₁ := min_le_left _ _
  have hδ₁_height : C_h * δ₁ ^ ((4 * n + 2 : ℝ)⁻¹) ≤ 1 / 8 := by
    have h1 : δ₁ ≤ (1 / (8 * C_h)) ^ (4 * n + 2) := min_le_right _ _
    have h2 := Real.rpow_le_rpow hδ₁_pos.le h1
      (by positivity : (0 : ℝ) ≤ (4 * n + 2 : ℝ)⁻¹)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h2
    have hmul : ((4 * n + 2 : ℕ) : ℝ) * (4 * n + 2 : ℝ)⁻¹ = 1 := by
      push_cast; exact mul_inv_cancel₀ (by positivity)
    rw [hmul, Real.rpow_one] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 hCh.le
    have hsimp : C_h * (1 / (8 * C_h)) = 1 / 8 := by field_simp [hCh.ne']
    linarith
  set e₀ : ℝ := min e₁ ((1 / (48 * C_h)) ^ (4 * n + 2))
  have he₀_pos : 0 < e₀ := lt_min he₁ (by positivity)
  set C_dens : ℝ := (n + 1 : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
  have hCdens_pos : 0 < C_dens := mul_pos (by positivity)
    (ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne)
  set C₁ : ℝ := C_dens * 4 ^ n * δ₁⁻¹ * 2 ^ n
  have hC₁_pos : 0 < C₁ := by positivity
  set C₃ : ℝ := 3 * (C₁ + 2 ^ n) + C₁ / 9
  have hC₃_pos : 0 < C₃ := by positivity
  set C₄ : ℝ := C₁ + C₃ / 6 + C₁ / 3
  have hC₄_pos : 0 < C₄ := by positivity
  refine ⟨e₀, he₀_pos, C_h, hCh, C₁, hC₁_pos, C₃, hC₃_pos, C₄, hC₄_pos, ?_⟩
  intro s hs h0 he_le
  set E : ℝ := tiltExcess s 0 2 (eLast n)
  have hE_nn : 0 ≤ E := tiltExcess_nonneg s 0 (by norm_num) (norm_eLast n)
  set h : ℝ := C_h * E ^ ((4 * n + 2 : ℝ)⁻¹)
  have hh_nn : 0 ≤ h := mul_nonneg hCh.le (Real.rpow_nonneg hE_nn _)
  have hh_le48 : h ≤ 1 / 48 := by
    have h1 : E ≤ (1 / (48 * C_h)) ^ (4 * n + 2) := he_le.trans (min_le_right _ _)
    have h2 := Real.rpow_le_rpow hE_nn h1 (by positivity : (0 : ℝ) ≤ (4 * n + 2 : ℝ)⁻¹)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h2
    have hmul : ((4 * n + 2 : ℕ) : ℝ) * (4 * n + 2 : ℝ)⁻¹ = 1 := by
      push_cast; exact mul_inv_cancel₀ (by positivity)
    rw [hmul, Real.rpow_one] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 hCh.le
    have hsimp : C_h * (1 / (48 * C_h)) = 1 / 48 := by field_simp [hCh.ne']
    linarith
  have hmain0 := hheight_ball (x₀ := 0) (r := 1) one_pos hs h0
    (by simpa only [mul_one] using he_le.trans (min_le_left _ _))
  have hheight0 :
      ∀ z ∈ perimeterSupport (⊤ : Opens _) s ∩ ball 0 1, |z (Fin.last n)| ≤ h := by
    intro z hz
    simpa only [mul_one, sub_zero] using hmain0.2.1 z hz
  have hslab0 : volume (s ∩ openSlab (n := n) (1 / 2) h (1 / 2)) = 0 ∧
      volume (openSlab (n := n) (1 / 2) (-(1 / 2)) (-h) \ s) = 0 := by
    have h1 := hmain0.2.2 (ρ := 1 / 2) (H := 1 / 2) (by norm_num)
      (by simpa only [mul_one] using hh_le48.trans_lt (by norm_num)) (by norm_num)
    simpa only [mul_one, sub_zero, preimage_id'] using h1
  let rSeq : ℕ → ℝ := fun k ↦ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k
  set R_cyl : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    reducedBoundary volume (⊤ : Opens _) s ∩ openCylinder (1 / 2) (1 / 2)
  have hR_cyl_meas : MeasurableSet R_cyl :=
    measurableSet_reducedBoundary_measurability.inter (isOpen_openCylinder _ _).measurableSet
  have hcyl_ball : openCylinder (n := n) (1 / 2) (1 / 2) ⊆ ball 0 1 :=
    openCylinder_subset_ball zero_le_one (by norm_num)
  set G : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    {z ∈ R_cyl | ∀ k : ℕ, tiltExcess s z (2 * rSeq k) (eLast n) ≤ δ₁}
  have hG_meas : MeasurableSet G := by
    have heq : G = R_cyl \ ⋃ k : ℕ,
        {z : EuclideanSpace ℝ (Fin (n + 1)) | δ₁ < tiltExcess s z (2 * rSeq k) (eLast n)} := by
      ext z; simp only [G, mem_ofPred_eq, Set.mem_sdiff, mem_iUnion, not_exists, not_lt]
    rw [heq]
    exact hR_cyl_meas.diff (MeasurableSet.iUnion fun k ↦
      (isOpen_setOf_lt_tiltExcess (by positivity) (norm_eLast n) δ₁).measurableSet)
  have hslope : ∀ z ∈ G,
      ∀ w ∈ perimeterSupport (⊤ : Opens _) s ∩ openCylinder (1 / 2) (1 / 2),
      |w (Fin.last n) - z (Fin.last n)| ≤ (1 / 3 : ℝ) * ‖projInit n w - projInit n z‖ :=
    fun _ hz _ hw ↦ lipschitzGraph_slope_bound hCh hδ₁_le_e₁ hδ₁_height hh_le48 hs
      (fun hr hmin hx₀ hex ↦ (hheight_ball hr hmin hx₀ hex).2.1) hheight0 hz.1 hz.2 hw
  have hB_bad_le : μHE[n] (R_cyl \ G) ≤ ENNReal.ofReal (C₁ * E) :=
    lipschitzGraph_bad_measure_le hδ₁_pos hs
  -- Clamped McShane extension `u` from `A := projInit n '' G`.
  set A : Set (EuclideanSpace ℝ (Fin n)) := projInit n '' G
  have hA_sub : A ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) := by
    rintro _ ⟨z, hz, rfl⟩
    exact mem_ball_zero_iff.mpr (mem_openCylinder_iff.mp hz.1.2).1
  classical
  let f₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun x' ↦
    if hx' : x' ∈ A then hx'.choose (Fin.last n) else 0
  have hf₀_eq (z : EuclideanSpace ℝ (Fin (n + 1))) (hz : z ∈ G) :
      f₀ (projInit n z) = z (Fin.last n) := by
    have hmem : projInit n z ∈ A := ⟨z, hz, rfl⟩
    simp only [f₀, hmem, ↓reduceDIte]
    have hch := hmem.choose_spec
    have hle := hslope z hz hmem.choose
      ⟨reducedBoundary_subset_perimeterSupport hch.1.1.1, hch.1.1.2⟩
    rw [hch.2, sub_self, norm_zero, mul_zero] at hle
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)
  have hf₀_lip : LipschitzOnWith (1 / 3 : ℝ≥0) f₀ A := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩
    rw [hf₀_eq z hz, hf₀_eq w hw, Real.dist_eq, dist_eq_norm, NNReal.coe_div, NNReal.coe_one,
      NNReal.coe_ofNat]
    have hle := hslope w hw z ⟨reducedBoundary_subset_perimeterSupport hz.1.1, hz.1.2⟩
    simpa only [Real.norm_eq_abs] using hle
  obtain ⟨u₀, hu₀_lip, hu₀_eq⟩ := hf₀_lip.extend_real
  let u : EuclideanSpace ℝ (Fin n) → ℝ := fun x' ↦ max (-h) (min h (u₀ x'))
  have hu_bd : ∀ x', |u x'| ≤ h := fun x' ↦ by
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hu_lip : LipschitzWith (1 / 3 : ℝ≥0) u := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x' y'
    have hclamp : dist (u x') (u y') ≤ dist (u₀ x') (u₀ y') := by
      rw [Real.dist_eq, Real.dist_eq]
      exact clamp_lipschitz h (u₀ x') (u₀ y')
    exact hclamp.trans (hu₀_lip.dist_le_mul x' y')
  have hu_on_G (z : EuclideanSpace ℝ (Fin (n + 1))) (hz : z ∈ G) :
      u (projInit n z) = z (Fin.last n) := by
    have h0 : u₀ (projInit n z) = z (Fin.last n) := by
      rw [← hu₀_eq ⟨z, hz, rfl⟩, hf₀_eq z hz]
    have hzh : |z (Fin.last n)| ≤ h :=
      hheight0 z ⟨reducedBoundary_subset_perimeterSupport hz.1.1, hcyl_ball hz.1.2⟩
    dsimp only [u]
    rw [h0, min_eq_right (abs_le.mp hzh).2, max_eq_right (abs_le.mp hzh).1]
  have hA_pre : A = (fun x' ↦ graphSplitCLE n (x', u x')) ⁻¹' G := by
    ext x'
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [mem_preimage, hu_on_G z hz, graphSplitCLE_projInit_last]
      exact hz
    · intro hx'
      exact ⟨graphSplitCLE n (x', u x'), hx', projInit_graphSplitCLE x' (u x')⟩
  have hA_mem_G {y' : EuclideanSpace ℝ (Fin n)} (hy' : y' ∈ A) :
      graphSplitCLE n (y', u y') ∈ G := by
    rw [hA_pre] at hy'; exact hy'
  have hA_meas : MeasurableSet A := by
    rw [hA_pre]
    have hcont : Continuous (fun x' ↦ graphSplitCLE n (x', u x')) :=
      (graphSplitCLE n).continuous.comp (continuous_id.prodMk hu_lip.continuous)
    exact hcont.measurable hG_meas
  have hG_img : (fun x' ↦ graphSplitCLE n (x', u x')) '' A = G := by
    ext z
    constructor
    · rintro ⟨x', hx', rfl⟩
      exact hA_mem_G hx'
    · intro hz
      refine ⟨projInit n z, ⟨z, hz, rfl⟩, ?_⟩
      dsimp only
      rw [hu_on_G z hz, graphSplitCLE_projInit_last]
  have hmiss_le : volume (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) \ A) ≤
      ENNReal.ofReal (C₁ * E) := by
    have h1 := volume_subset_le_projected_perimeter hs.1 hh_nn (hh_le48.trans_lt (by norm_num))
      (fun z hz ↦ hheight0 z ⟨reducedBoundary_subset_perimeterSupport hz.1, hcyl_ball hz.2⟩)
      hslab0.1 hslab0.2 (measurableSet_ball.diff hA_meas) sdiff_subset
    have hsub : R_cyl ∩ projInit n ⁻¹' (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) \ A) ⊆
        R_cyl \ G :=
      fun z ⟨hzR, hzmiss⟩ ↦ ⟨hzR, fun hzG ↦ hzmiss.2 ⟨z, hzG, rfl⟩⟩
    exact (h1.trans (measure_mono hsub)).trans hB_bad_le
  have hG_sub : G ⊆ R_cyl := fun _ hz ↦ hz.1
  have hdir_le : ∫ x' in ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
      ‖gradient u x'‖ ^ 2 ≤ C₃ * E :=
    lipschitzGraph_dirichlet_le hs hh_nn hh_le48 hC₁_pos hheight0 hslab0.1 hslab0.2
      hu_lip hA_meas hA_sub (hG_img.symm ▸ hG_sub) hmiss_le
  have hae_normal := ae_outerNormal_eq_graphNormal_of_slope hn hh_le48 hslab0.1 hslab0.2
    hu_lip hu_bd hA_meas hA_sub (fun y' hy' ↦ (hA_mem_G hy').1) fun y' hy' w hw ↦ by
      have h1 := hslope (graphSplitCLE n (y', u y')) (hA_mem_G hy') w hw
      simpa only [graphSplitCLE_last, projInit_graphSplitCLE] using h1
  refine ⟨hh_le48, u, A, hu_lip, hu_bd, hA_meas, hA_sub, ?_, ?_, hmiss_le, hdir_le, ?_⟩
  · rw [hG_img]; exact hG_sub
  · rw [hG_img]; exact hB_bad_le
  · intro φ hφ_cd hφ_hc hφ_supp M hM hφ_bd
    exact lipschitzGraph_harmonic_err_le hn hs hh_le48 hC₁_pos hheight0 hu_lip
      hA_meas hA_sub hG_meas hG_sub hG_img hB_bad_le hmiss_le hdir_le hae_normal
      hφ_cd hφ_hc hφ_supp hM hφ_bd

end MainTheorem

end TauCeti
