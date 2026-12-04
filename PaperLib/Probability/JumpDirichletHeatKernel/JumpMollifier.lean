module

public import PaperLib.Probability.JumpDirichletHeatKernel.JumpSemigroup
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Translation, Dilation, and Tent Mollification in Nonlocal Jump Energy

This module develops $L^2$-continuity of translations and affine dilations on finite-dimensional
normed spaces, algebraic closure properties of `nonlocalEuclideanDirichletDomain`, and simultaneous
convergence of `tentMollify` in both $L^2(\mathbb{R}^d)$ and the nonlocal Euclidean jump Dirichlet
form $\mathcal{E}_{\mathbb{R}^d}$.

## Main Results

- `ProbabilityTheory.tendsto_l2_translate_zero`: $L^2$-continuity of translations at $0$.
- `ProbabilityTheory.tendsto_l2_dilate_one`: $L^2$-continuity of affine dilations as
  $t \downarrow 1$.
- `ProbabilityTheory.mollifier_mem_nonlocalEuclideanDirichletDomain_sub`,
  `ProbabilityTheory.mollifier_mem_nonlocalEuclideanDirichletDomain_add`,
  `ProbabilityTheory.nonlocalEuclideanDirichletForm_congr_ae`: closure and a.e. invariance of
  $\mathcal{F}(\mathbb{R}^d)$.
- `ProbabilityTheory.exists_tentMollify_l2_and_dirichlet_sub_le`: simultaneous convergence of
  `tentMollify d ρ u` to $u$ in $L^2(\mathbb{R}^d)$ and $\mathcal{E}_{\mathbb{R}^d}$.
-/

@[expose] public section

open Filter MeasureTheory Set Topology PaperLib.ProbabilityTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. $L^2$ Continuity of Translation and Dilation on Finite-Dimensional Normed Spaces -/

section L2TranslationDilation

private lemma sq_add_three_le (a b c : ℝ) :
    (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]

private lemma exists_cc_l2_sq_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] {F : E → ℝ} (hF : MemLp F 2 μ)
    {η : ℝ} (hη : 0 < η) :
    ∃ H : E → ℝ, HasCompactSupport H ∧ Continuous H ∧ MemLp H 2 μ ∧
      Integrable (fun x ↦ (F x - H x) ^ 2) μ ∧ ∫ x, (F x - H x) ^ 2 ∂μ ≤ η := by
  have hF_ofReal : MemLp F (ENNReal.ofReal 2) μ := by
    simpa only [ENNReal.ofReal_ofNat] using hF
  obtain ⟨H, hH_supp, hH_l2, hH_cont, hH_memLp_ofReal⟩ :=
    hF_ofReal.exists_hasCompactSupport_integral_rpow_sub_le (by norm_num : (0 : ℝ) < 2) hη
  have hH_memLp : MemLp H 2 μ := by simpa only [ENNReal.ofReal_ofNat] using hH_memLp_ofReal
  have hFH_int : Integrable (fun x ↦ (F x - H x) ^ 2) μ :=
    (memLp_two_iff_integrable_sq (hF.sub hH_memLp).aestronglyMeasurable).mp (hF.sub hH_memLp)
  refine ⟨H, hH_supp, hH_cont, hH_memLp, hFH_int, ?_⟩
  calc ∫ x, (F x - H x) ^ 2 ∂μ
      = ∫ x, ‖F x - H x‖ ^ (2 : ℝ) ∂μ := integral_congr_ae (ae_of_all _ fun x ↦ by
          dsimp only; rw [Real.rpow_two, Real.norm_eq_abs, sq_abs])
    _ ≤ η := hH_l2

private lemma integral_sq_three_way_le {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {a b c d : E → ℝ} {ε : ℝ}
    (h1 : Integrable (fun x ↦ (a x - b x) ^ 2) μ)
    (h2 : Integrable (fun x ↦ (b x - c x) ^ 2) μ)
    (h3 : Integrable (fun x ↦ (c x - d x) ^ 2) μ)
    (hmain : Integrable (fun x ↦ (a x - d x) ^ 2) μ)
    (hb1 : ∫ x, (a x - b x) ^ 2 ∂μ ≤ ε / 10)
    (hb2 : ∫ x, (b x - c x) ^ 2 ∂μ ≤ ε / 10)
    (hb3 : ∫ x, (c x - d x) ^ 2 ∂μ ≤ ε / 10) :
    ∫ x, (a x - d x) ^ 2 ∂μ ≤ 9 * ε / 10 := by
  have h12 : Integrable (fun x ↦ (a x - b x) ^ 2 + (b x - c x) ^ 2) μ := h1.add h2
  have hrhs : Integrable (fun x ↦
      3 * ((a x - b x) ^ 2 + (b x - c x) ^ 2 + (c x - d x) ^ 2)) μ :=
    (h12.add h3).const_mul 3
  calc ∫ x, (a x - d x) ^ 2 ∂μ
      ≤ ∫ x, 3 * ((a x - b x) ^ 2 + (b x - c x) ^ 2 + (c x - d x) ^ 2) ∂μ :=
        integral_mono hmain hrhs fun x ↦ by
          rw [show a x - d x = (a x - b x) + (b x - c x) + (c x - d x) by ring]
          exact sq_add_three_le _ _ _
    _ = 3 * ((∫ x, (a x - b x) ^ 2 ∂μ) + (∫ x, (b x - c x) ^ 2 ∂μ) +
          (∫ x, (c x - d x) ^ 2 ∂μ)) := by
        rw [integral_const_mul, integral_add h12 h3, integral_add h1 h2]
    _ ≤ 3 * (ε / 10 + ε / 10 + ε / 10) := by linarith
    _ = 9 * ε / 10 := by ring

/-- $L^2$-continuity of translations $h \mapsto F(\cdot - h)$ at $h = 0$ on any
finite-dimensional real normed space equipped with an additive Haar measure. -/
theorem tendsto_l2_translate_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] {F : E → ℝ} (hF : MemLp F 2 μ) :
    Tendsto (fun h : E ↦ ∫ x, (F (x - h) - F x) ^ 2 ∂μ) (nhds 0) (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨H, hH_supp, hH_cont, hH_memLp, hFH_int, hFH_le⟩ :=
    exists_cc_l2_sq_le hF (by positivity : 0 < ε / 10)
  obtain ⟨R₀, hR₀⟩ := hH_supp.isCompact.isBounded.subset_closedBall (0 : E)
  let R : ℝ := max R₀ 1
  have hR_sub : tsupport H ⊆ Metric.closedBall (0 : E) R :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left R₀ 1))
  let B : Set E := Metric.closedBall (0 : E) (R + 1)
  have hB_comp : IsCompact B := isCompact_closedBall 0 (R + 1)
  have hB_meas : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hB_fin : μ B ≠ ⊤ := hB_comp.measure_lt_top.ne
  let M : ℝ := μ.real B + 1
  have hM_pos : 0 < M := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one
  let η : ℝ := Real.sqrt (ε / (10 * M))
  obtain ⟨δ₀, hδ₀_pos, hδ₀_uc⟩ :=
    Metric.uniformContinuous_iff.mp (hH_supp.uniformContinuous_of_continuous hH_cont) η
      (Real.sqrt_pos.mpr (by positivity))
  filter_upwards [Metric.ball_mem_nhds (0 : E) (lt_min hδ₀_pos zero_lt_one)] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hh_lt_δ₀ : ‖h‖ < δ₀ := hh.trans_le (min_le_left _ _)
  have hh_le_one : ‖h‖ ≤ 1 := hh.le.trans (min_le_right _ _)
  have hF_shift : MemLp (fun x ↦ F (x - h)) 2 μ := by
    change MemLp (F ∘ fun x ↦ x - h) 2 μ
    exact hF.comp_measurePreserving (measurePreserving_sub_right μ h)
  have hH_shift : MemLp (fun x ↦ H (x - h)) 2 μ :=
    (hH_cont.comp (continuous_id.sub continuous_const)).memLp_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hB_comp fun x hx ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        have hmem := hR_sub (subset_closure hx)
        rw [Metric.mem_closedBall, dist_zero_right] at hmem
        dsimp only [Pi.sub_apply, id_eq] at hmem
        have htri : ‖x‖ ≤ ‖x - h‖ + ‖h‖ := by
          simpa [sub_add_cancel] using norm_add_le (x - h) h
        linarith)
  have h2_int : Integrable (fun x ↦ (H (x - h) - H x) ^ 2) μ :=
    (memLp_two_iff_integrable_sq (hH_shift.sub hH_memLp).aestronglyMeasurable).mp
      (hH_shift.sub hH_memLp)
  have hterm2 : ∫ x, (H (x - h) - H x) ^ 2 ∂μ ≤ ε / 10 := by
    have hbound_ind : ∀ x,
        (H (x - h) - H x) ^ 2 ≤ B.indicator (fun _ ↦ η ^ 2) x := fun x ↦ by
      by_cases hxB : x ∈ B
      · rw [Set.indicator_of_mem hxB]
        have hdist : dist (x - h) x < δ₀ := by
          rw [dist_eq_norm, show (x - h) - x = -h by abel, norm_neg]; exact hh_lt_δ₀
        have habs : |H (x - h) - H x| < η := by simpa only [Real.dist_eq] using hδ₀_uc hdist
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs.le 2
      · rw [Set.indicator_of_notMem hxB]
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at hxB
        have hx_out : x ∉ tsupport H := fun hxH ↦ by
          have hle := hR_sub hxH; rw [Metric.mem_closedBall, dist_zero_right] at hle; linarith
        have hxh_out : x - h ∉ tsupport H := fun hxhH ↦ by
          have hle := hR_sub hxhH; rw [Metric.mem_closedBall, dist_zero_right] at hle
          have htri : ‖x‖ ≤ ‖x - h‖ + ‖h‖ := by
            simpa [sub_add_cancel] using norm_add_le (x - h) h
          linarith
        rw [image_eq_zero_of_notMem_tsupport hx_out, image_eq_zero_of_notMem_tsupport hxh_out,
          sub_self, sq, zero_mul]
    calc ∫ x, (H (x - h) - H x) ^ 2 ∂μ
        ≤ ∫ x, B.indicator (fun _ ↦ η ^ 2) x ∂μ :=
          integral_mono h2_int ((integrable_indicator_iff hB_meas).mpr (integrableOn_const hB_fin))
            hbound_ind
      _ = μ.real B * (ε / (10 * M)) := by
          rw [integral_indicator_const _ hB_meas, smul_eq_mul, Real.sq_sqrt (by positivity)]
      _ ≤ M * (ε / (10 * M)) :=
          mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith) (by positivity)
      _ = ε / 10 := by field_simp [hM_pos.ne']
  have hle_tot := integral_sq_three_way_le (hFH_int.comp_sub_right h) h2_int
    (hFH_int.congr (ae_of_all _ fun x ↦ by ring))
    ((memLp_two_iff_integrable_sq (hF_shift.sub hF).aestronglyMeasurable).mp (hF_shift.sub hF))
    (by rw [integral_sub_right_eq_self (μ := μ) (fun x ↦ (F x - H x) ^ 2) h]; exact hFH_le)
    hterm2
    (by
      have heq : (fun x ↦ (H x - F x) ^ 2) = fun x ↦ (F x - H x) ^ 2 := funext fun x ↦ by ring
      rw [heq]; exact hFH_le)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
  linarith

/-- $L^2$-continuity of affine dilations $x \mapsto p_0 + t(x - p_0)$ as $t \downarrow 1$ on any
finite-dimensional real normed space equipped with an additive Haar measure. -/
theorem tendsto_l2_dilate_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] (p₀ : E) {F : E → ℝ} (hF : MemLp F 2 μ) :
    Tendsto (fun t : ℝ ↦ ∫ x, (F (p₀ + t • (x - p₀)) - F x) ^ 2 ∂μ)
      (nhdsWithin 1 (Ioi 1)) (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨H, hH_supp, hH_cont, hH_memLp, hFH_int, hFH_le⟩ :=
    exists_cc_l2_sq_le hF (by positivity : 0 < ε / 10)
  obtain ⟨R₀, hR₀⟩ := hH_supp.isCompact.isBounded.subset_closedBall p₀
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hR_sub : tsupport H ⊆ Metric.closedBall p₀ R :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left R₀ 1))
  let B : Set E := Metric.closedBall p₀ R
  have hB_comp : IsCompact B := isCompact_closedBall p₀ R
  have hB_meas : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hB_fin : μ B ≠ ⊤ := hB_comp.measure_lt_top.ne
  let M : ℝ := μ.real B + 1
  have hM_pos : 0 < M := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one
  let η : ℝ := Real.sqrt (ε / (10 * M))
  obtain ⟨δ, hδ_pos, hδ_uc⟩ :=
    Metric.uniformContinuous_iff.mp (hH_supp.uniformContinuous_of_continuous hH_cont) η
      (Real.sqrt_pos.mpr (by positivity))
  have hmem_nhds : Ioo (1 : ℝ) (1 + δ / R) ∈ nhdsWithin (1 : ℝ) (Ioi 1) :=
    Ioo_mem_nhdsGT (by linarith [div_pos hδ_pos hR_pos])
  filter_upwards [hmem_nhds] with t ht
  have ht_gt : 1 < t := ht.1
  have ht_pos : 0 < t := zero_lt_one.trans ht_gt
  have ht_sub : t - 1 < δ / R := by linarith [ht.2]
  have hdil_int : ∀ {g : E → ℝ}, Integrable g μ →
      Integrable (fun x ↦ g (p₀ + t • (x - p₀))) μ := fun hg ↦
    ((hg.comp_add_left p₀).comp_smul ht_pos.ne').comp_sub_right p₀
  have hF_dil : MemLp (fun x ↦ F (p₀ + t • (x - p₀))) 2 μ := by
    have hqmp : QuasiMeasurePreserving (fun y : E ↦ t • y) μ μ := by
      refine ⟨(continuous_const_smul t).aemeasurable, ?_⟩
      rw [Measure.map_addHaar_smul μ ht_pos.ne']
      exact Measure.AbsolutelyContinuous.rfl.smul_left _
    have hsm : AEStronglyMeasurable (fun x ↦ F (p₀ + t • (x - p₀))) μ :=
      ((hF.aestronglyMeasurable.comp_quasiMeasurePreserving
        (measurePreserving_add_left μ p₀).quasiMeasurePreserving).comp_quasiMeasurePreserving
        hqmp).comp_quasiMeasurePreserving
        (measurePreserving_sub_right μ p₀).quasiMeasurePreserving
    rw [memLp_two_iff_integrable_sq hsm]
    exact hdil_int ((memLp_two_iff_integrable_sq hF.aestronglyMeasurable).mp hF)
  have hH_dil : MemLp (fun x ↦ H (p₀ + t • (x - p₀))) 2 μ :=
    (hH_cont.comp (continuous_const.add
      ((continuous_id.sub continuous_const).const_smul t))).memLp_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hB_comp fun x hx ↦ by
        have hmem := hR_sub (subset_closure hx)
        dsimp only [Function.comp_apply, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, id_eq] at hmem
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg ht_pos.le] at hmem
        rw [Metric.mem_closedBall, dist_eq_norm]; nlinarith [norm_nonneg (x - p₀)])
  have h2_int : Integrable (fun x ↦ (H (p₀ + t • (x - p₀)) - H x) ^ 2) μ :=
    (memLp_two_iff_integrable_sq (hH_dil.sub hH_memLp).aestronglyMeasurable).mp
      (hH_dil.sub hH_memLp)
  have hterm1 :
      ∫ x, (F (p₀ + t • (x - p₀)) - H (p₀ + t • (x - p₀))) ^ 2 ∂μ ≤ ε / 10 := by
    have hsub := integral_sub_right_eq_self (μ := μ)
      (fun y ↦ (F (p₀ + t • y) - H (p₀ + t • y)) ^ 2) p₀
    rw [hsub, Measure.integral_comp_smul_of_nonneg μ
        (fun y ↦ (F (p₀ + y) - H (p₀ + y)) ^ 2) t (hR := ht_pos.le),
      smul_eq_mul, integral_add_left_eq_self (μ := μ) (fun y ↦ (F y - H y) ^ 2) p₀]
    have hinv_le : (t ^ Module.finrank ℝ E)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_pow₀ ht_gt.le)
    calc (t ^ Module.finrank ℝ E)⁻¹ * ∫ x, (F x - H x) ^ 2 ∂μ
        ≤ 1 * ∫ x, (F x - H x) ^ 2 ∂μ :=
          mul_le_mul_of_nonneg_right hinv_le (integral_nonneg fun _ ↦ sq_nonneg _)
      _ = ∫ x, (F x - H x) ^ 2 ∂μ := one_mul _
      _ ≤ ε / 10 := hFH_le
  have hterm2 : ∫ x, (H (p₀ + t • (x - p₀)) - H x) ^ 2 ∂μ ≤ ε / 10 := by
    have hbound_ind : ∀ x,
        (H (p₀ + t • (x - p₀)) - H x) ^ 2 ≤ B.indicator (fun _ ↦ η ^ 2) x := fun x ↦ by
      by_cases hxB : x ∈ B
      · rw [Set.indicator_of_mem hxB]; rw [Metric.mem_closedBall, dist_eq_norm] at hxB
        have hdist : dist (p₀ + t • (x - p₀)) x < δ := by
          have hvec : p₀ + t • (x - p₀) - x = (t - 1) • (x - p₀) := by
            rw [sub_smul, one_smul]; abel
          rw [dist_eq_norm, hvec, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht_gt.le)]
          calc (t - 1) * ‖x - p₀‖
              ≤ (t - 1) * R := mul_le_mul_of_nonneg_left hxB (sub_nonneg.mpr ht_gt.le)
            _ < (δ / R) * R := mul_lt_mul_of_pos_right ht_sub hR_pos
            _ = δ := div_mul_cancel₀ δ hR_pos.ne'
        have habs : |H (p₀ + t • (x - p₀)) - H x| < η := by
          simpa only [Real.dist_eq] using hδ_uc hdist
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs.le 2
      · rw [Set.indicator_of_notMem hxB]
        rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hxB
        have hx_out : x ∉ tsupport H := fun hxH ↦ by
          have hle := hR_sub hxH; rw [Metric.mem_closedBall, dist_eq_norm] at hle; linarith
        have hxt_out : p₀ + t • (x - p₀) ∉ tsupport H := fun hxtH ↦ by
          have hle := hR_sub hxtH
          rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg ht_pos.le] at hle
          nlinarith [norm_nonneg (x - p₀)]
        rw [image_eq_zero_of_notMem_tsupport hx_out, image_eq_zero_of_notMem_tsupport hxt_out,
          sub_self, sq, zero_mul]
    calc ∫ x, (H (p₀ + t • (x - p₀)) - H x) ^ 2 ∂μ
        ≤ ∫ x, B.indicator (fun _ ↦ η ^ 2) x ∂μ :=
          integral_mono h2_int ((integrable_indicator_iff hB_meas).mpr (integrableOn_const hB_fin))
            hbound_ind
      _ = μ.real B * (ε / (10 * M)) := by
          rw [integral_indicator_const _ hB_meas, smul_eq_mul, Real.sq_sqrt (by positivity)]
      _ ≤ M * (ε / (10 * M)) :=
          mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith) (by positivity)
      _ = ε / 10 := by field_simp [hM_pos.ne']
  have hle_tot := integral_sq_three_way_le (hdil_int hFH_int) h2_int
    (hFH_int.congr (ae_of_all _ fun x ↦ by ring))
    ((memLp_two_iff_integrable_sq (hF_dil.sub hF).aestronglyMeasurable).mp (hF_dil.sub hF))
    hterm1 hterm2
    (by
      have heq : (fun x ↦ (H x - F x) ^ 2) = fun x ↦ (F x - H x) ^ 2 := funext fun x ↦ by ring
      rw [heq]; exact hFH_le)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
  linarith

end L2TranslationDilation

/-! ### 2. Dirichlet Domain Closure and Simultaneous Tent Mollification -/

section DirichletFormClosureAndMollify

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- On $(0, 1]$, `stableLikeRadialProfile β d α ψ r = r ^ (-d - α)` for every $\beta \in
[0, \infty]$. -/
lemma stableLikeRadialProfile_of_mem_Ioc (hψ : HasTemperingProfile β ψ) {r : ℝ}
    (hr : r ∈ Ioc 0 1) :
    stableLikeRadialProfile β d α ψ r = r ^ (-(d : ℝ) - α) := by
  by_cases hβ : β = ⊤
  · subst hβ; exact stableLikeRadialProfile_top_of_mem_Ioc d α ψ hr
  · rw [stableLikeRadialProfile_of_ne_top_of_pos hβ d α ψ hr.1,
      hψ.eq_one_of_mem_Ioc hr, inv_one, mul_one]

/-- Subtraction preserves `nonlocalEuclideanDirichletDomain` with the quadratic bound
$\mathcal{E}_D(u - v, u - v) \le 2\mathcal{E}_D(u, u) + 2\mathcal{E}_D(v, v)$. -/
theorem mollifier_mem_nonlocalEuclideanDirichletDomain_sub (hψ : HasTemperingProfile β ψ)
    (hκ : HasEllipticHolderJumpCoeff α κ) {D : Set (EuclideanSpace ℝ (Fin d))}
    {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : u ∈ nonlocalEuclideanDirichletDomain β α ψ κ D)
    (hv : v ∈ nonlocalEuclideanDirichletDomain β α ψ κ D) :
    (fun x ↦ u x - v x) ∈ nonlocalEuclideanDirichletDomain β α ψ κ D ∧
      nonlocalEuclideanDirichletForm β α ψ κ D (fun x ↦ u x - v x) (fun x ↦ u x - v x) ≤
        2 * nonlocalEuclideanDirichletForm β α ψ κ D u u +
          2 * nonlocalEuclideanDirichletForm β α ψ κ D v v := by
  have hmeas : Measurable (fun x ↦ u x - v x) := hu.1.sub hv.1
  have hdom : IntegrableOn (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ((u q.1 - v q.1) - (u q.2 - v q.2)) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2)
      (D ×ˢ D) (volume.prod volume) := by
    refine ((hu.2.add hv.2).const_mul 2).mono'
      ((((hmeas.comp measurable_fst).sub (hmeas.comp measurable_snd)).pow_const 2).mul
        (measurable_uncurry_stableLikeJumpKernel hψ hκ)).aestronglyMeasurable
      (ae_of_all _ fun q ↦ ?_)
    have hJ := stableLikeJumpKernel_nonneg hψ hκ q.1 q.2
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hJ)]
    have hsq : ((u q.1 - v q.1) - (u q.2 - v q.2)) ^ 2 ≤
        2 * ((u q.1 - u q.2) ^ 2 + (v q.1 - v q.2) ^ 2) := by
      nlinarith [sq_nonneg ((u q.1 - u q.2) + (v q.1 - v q.2))]
    dsimp only [Pi.add_apply]
    linarith [mul_le_mul_of_nonneg_right hsq hJ]
  have hmem : (fun x ↦ u x - v x) ∈ nonlocalEuclideanDirichletDomain β α ψ κ D :=
    ⟨hmeas, hdom⟩
  refine ⟨hmem, ?_⟩
  rw [nonlocalEuclideanDirichletForm_self_eq_integral_prod hmem,
    nonlocalEuclideanDirichletForm_self_eq_integral_prod hu,
    nonlocalEuclideanDirichletForm_self_eq_integral_prod hv]
  calc ∫ q in D ×ˢ D,
        ((u q.1 - v q.1) - (u q.2 - v q.2)) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2
        ∂(volume.prod volume)
      ≤ ∫ q in D ×ˢ D,
          (2 * ((u q.1 - u q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2) +
            2 * ((v q.1 - v q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2))
          ∂(volume.prod volume) := by
        refine integral_mono hdom ((hu.2.const_mul 2).add (hv.2.const_mul 2)) fun q ↦ ?_
        have hJ := stableLikeJumpKernel_nonneg hψ hκ q.1 q.2
        have hsq : ((u q.1 - v q.1) - (u q.2 - v q.2)) ^ 2 ≤
            2 * (u q.1 - u q.2) ^ 2 + 2 * (v q.1 - v q.2) ^ 2 := by
          nlinarith [sq_nonneg ((u q.1 - u q.2) + (v q.1 - v q.2))]
        nlinarith [mul_le_mul_of_nonneg_right hsq hJ]
    _ = 2 * (∫ q in D ×ˢ D, (u q.1 - u q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2
          ∂(volume.prod volume)) +
        2 * (∫ q in D ×ˢ D, (v q.1 - v q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2
          ∂(volume.prod volume)) := by
        rw [integral_add (hu.2.const_mul 2) (hv.2.const_mul 2),
          integral_const_mul, integral_const_mul]

/-- Addition preserves `nonlocalEuclideanDirichletDomain`. -/
theorem mollifier_mem_nonlocalEuclideanDirichletDomain_add (hψ : HasTemperingProfile β ψ)
    (hκ : HasEllipticHolderJumpCoeff α κ) {D : Set (EuclideanSpace ℝ (Fin d))}
    {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : u ∈ nonlocalEuclideanDirichletDomain β α ψ κ D)
    (hv : v ∈ nonlocalEuclideanDirichletDomain β α ψ κ D) :
    (fun x ↦ u x + v x) ∈ nonlocalEuclideanDirichletDomain β α ψ κ D := by
  have hneg : (fun x ↦ -v x) ∈ nonlocalEuclideanDirichletDomain β α ψ κ D :=
    ⟨hv.1.neg, hv.2.congr (ae_of_all _ fun q ↦ by dsimp only; ring)⟩
  simpa only [sub_neg_eq_add] using
    (mollifier_mem_nonlocalEuclideanDirichletDomain_sub hψ hκ hu hneg).1

/-- Almost-everywhere equal measurable functions agree in `nonlocalEuclideanDirichletDomain` and
`nonlocalEuclideanDirichletForm` over $\mathbb{R}^d$. -/
theorem nonlocalEuclideanDirichletForm_congr_ae {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_meas : Measurable u) (hv_meas : Measurable v) (hae : u =ᵐ[volume] v) :
    (u ∈ nonlocalEuclideanDirichletDomain β α ψ κ univ ↔
      v ∈ nonlocalEuclideanDirichletDomain β α ψ κ univ) ∧
      nonlocalEuclideanDirichletForm β α ψ κ univ u u =
        nonlocalEuclideanDirichletForm β α ψ κ univ v v := by
  have h1 := (Measure.quasiMeasurePreserving_fst
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (ν := (volume : Measure (EuclideanSpace ℝ (Fin d))))).ae hae
  have h2 := (Measure.quasiMeasurePreserving_snd
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (ν := (volume : Measure (EuclideanSpace ℝ (Fin d))))).ae hae
  have hprod_ae :
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (u q.1 - u q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2) =ᵐ[volume.prod volume]
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (v q.1 - v q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2) := by
    filter_upwards [h1, h2] with q hq1 hq2; rw [hq1, hq2]
  have hiff : u ∈ nonlocalEuclideanDirichletDomain β α ψ κ univ ↔
      v ∈ nonlocalEuclideanDirichletDomain β α ψ κ univ := by
    simp only [mem_nonlocalEuclideanDirichletDomain_iff, univ_prod_univ, integrableOn_univ]
    exact ⟨fun ⟨_, hi⟩ ↦ ⟨hv_meas, hi.congr hprod_ae⟩,
      fun ⟨_, hi⟩ ↦ ⟨hu_meas, hi.congr hprod_ae.symm⟩⟩
  refine ⟨hiff, ?_⟩
  rw [nonlocalEuclideanDirichletForm_def, nonlocalEuclideanDirichletForm_def]
  simp only [Measure.restrict_univ]
  refine integral_congr_ae ?_
  filter_upwards [hae] with x hx
  refine integral_congr_ae ?_
  filter_upwards [hae] with y hy; rw [hx, hy]

/-- Any $L^2(\mathbb{R}^d)$ function vanishing outside a closed ball is integrable on
$\mathbb{R}^d$. -/
theorem integrable_of_memLp_two_vanish_closedBall {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_l2 : MemLp f 2 volume)
    (y₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hvan : ∀ x, R < ‖x - y₀‖ → f x = 0) :
    Integrable f volume := by
  let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall y₀ R
  have hB_meas : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hB_fin : volume B ≠ ⊤ := (isCompact_closedBall y₀ R).measure_lt_top.ne
  have hf2 : Integrable (fun x ↦ f x ^ 2) volume :=
    (memLp_two_iff_integrable_sq hf_l2.aestronglyMeasurable).mp hf_l2
  have hdom : Integrable (fun x ↦ B.indicator (fun _ ↦ (1 : ℝ)) x + f x ^ 2) volume :=
    ((integrable_indicator_iff hB_meas).mpr (integrableOn_const hB_fin)).add hf2
  refine hdom.mono' hf_l2.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  by_cases hx : x ∈ B
  · rw [Set.indicator_of_mem hx]; nlinarith [sq_nonneg (|f x| - 1), sq_abs (f x)]
  · rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hx
    rw [Set.indicator_of_notMem (by rwa [Metric.mem_closedBall, dist_eq_norm, not_le]),
      hvan x hx, abs_zero, zero_add]
    exact sq_nonneg _

/-- Two-step triangle chaining in $L^2(\mathbb{R}^d)$ and $\mathcal{E}_{\mathbb{R}^d}$ with
budget $\varepsilon / 4 + \varepsilon / 4 \mapsto \varepsilon$. -/
theorem l2_and_dirichlet_chain_two (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {u v g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_l2 : MemLp u 2 volume) (hv_l2 : MemLp v 2 volume) (hg_l2 : MemLp g 2 volume)
    (hu_dom : u ∈ nonlocalEuclideanDirichletDomain β α ψ κ univ)
    (hv_dom : v ∈ nonlocalEuclideanDirichletDomain β α ψ κ univ)
    (hg_dom : g ∈ nonlocalEuclideanDirichletDomain β α ψ κ univ)
    {ε : ℝ}
    (hl2_1 : ∫ x, (u x - v x) ^ 2 ≤ ε / 4) (hl2_2 : ∫ x, (g x - v x) ^ 2 ≤ ε / 4)
    (hE_1 : nonlocalEuclideanDirichletForm β α ψ κ univ
      (fun x ↦ u x - v x) (fun x ↦ u x - v x) ≤ ε / 4)
    (hE_2 : nonlocalEuclideanDirichletForm β α ψ κ univ
      (fun x ↦ g x - v x) (fun x ↦ g x - v x) ≤ ε / 4) :
    ∫ x, (u x - g x) ^ 2 ≤ ε ∧
      nonlocalEuclideanDirichletForm β α ψ κ univ
        (fun x ↦ u x - g x) (fun x ↦ u x - g x) ≤ ε := by
  have h1_int : Integrable (fun x ↦ (u x - v x) ^ 2) volume :=
    (memLp_two_iff_integrable_sq (hu_l2.sub hv_l2).aestronglyMeasurable).mp (hu_l2.sub hv_l2)
  have h2_int : Integrable (fun x ↦ (g x - v x) ^ 2) volume :=
    (memLp_two_iff_integrable_sq (hg_l2.sub hv_l2).aestronglyMeasurable).mp (hg_l2.sub hv_l2)
  have hmain_int : Integrable (fun x ↦ (u x - g x) ^ 2) volume :=
    (memLp_two_iff_integrable_sq (hu_l2.sub hg_l2).aestronglyMeasurable).mp (hu_l2.sub hg_l2)
  refine ⟨?_, ?_⟩
  · calc ∫ x, (u x - g x) ^ 2
        ≤ ∫ x, (2 * (u x - v x) ^ 2 + 2 * (g x - v x) ^ 2) :=
          integral_mono hmain_int ((h1_int.const_mul 2).add (h2_int.const_mul 2)) fun x ↦ by
            nlinarith [sq_nonneg ((u x - v x) + (g x - v x))]
      _ = 2 * (∫ x, (u x - v x) ^ 2) + 2 * (∫ x, (g x - v x) ^ 2) := by
          rw [integral_add (h1_int.const_mul 2) (h2_int.const_mul 2),
            integral_const_mul, integral_const_mul]
      _ ≤ ε := by linarith
  · have hψ := hadm.hasTemperingProfile
    have hκ_has := hadm.hasEllipticHolderJumpCoeff
    have h1_dom := (mollifier_mem_nonlocalEuclideanDirichletDomain_sub hψ hκ_has hu_dom hv_dom).1
    have h2_dom := (mollifier_mem_nonlocalEuclideanDirichletDomain_sub hψ hκ_has hg_dom hv_dom).1
    have hsplit : (fun x ↦ u x - g x) = fun x ↦ (u x - v x) - (g x - v x) :=
      funext fun x ↦ by ring
    rw [hsplit]
    have hsub := (mollifier_mem_nonlocalEuclideanDirichletDomain_sub hψ hκ_has h1_dom h2_dom).2
    linarith

/-- Pointwise Cauchy–Schwarz inequality for weighted `unitTentProfile` averages. -/
private lemma sq_tentWeighted_integral_le {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_meas : AEStronglyMeasurable g volume)
    (hg_sq : Integrable (fun z ↦ unitTentProfile d z * g z ^ 2) volume) :
    ((tentMass d)⁻¹ * ∫ z, unitTentProfile d z * g z) ^ 2 ≤
      (tentMass d)⁻¹ * ∫ z, unitTentProfile d z * g z ^ 2 := by
  have ha_sm : AEStronglyMeasurable (fun z ↦ Real.sqrt (unitTentProfile d z)) volume :=
    (Real.continuous_sqrt.comp (lipschitzWith_unitTentProfile d).continuous).aestronglyMeasurable
  have ha : MemLp (fun z ↦ Real.sqrt (unitTentProfile d z)) 2 volume := by
    rw [memLp_two_iff_integrable_sq ha_sm]
    exact (integrable_unitTentProfile d).congr (ae_of_all _ fun z ↦
      (Real.sq_sqrt (unitTentProfile_nonneg d z)).symm)
  have hb_sm : AEStronglyMeasurable (fun z ↦ Real.sqrt (unitTentProfile d z) * g z) volume :=
    ha_sm.mul hg_meas
  have hb : MemLp (fun z ↦ Real.sqrt (unitTentProfile d z) * g z) 2 volume := by
    rw [memLp_two_iff_integrable_sq hb_sm]
    exact hg_sq.congr (ae_of_all _ fun z ↦ by
      dsimp only; rw [mul_pow, Real.sq_sqrt (unitTentProfile_nonneg d z)])
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq ha hb
  have hprod : (fun z ↦ Real.sqrt (unitTentProfile d z) *
        (Real.sqrt (unitTentProfile d z) * g z)) =
      fun z ↦ unitTentProfile d z * g z := funext fun z ↦ by
    rw [← mul_assoc, Real.mul_self_sqrt (unitTentProfile_nonneg d z)]
  have ha_sq : (fun z ↦ Real.sqrt (unitTentProfile d z) ^ 2) = unitTentProfile d :=
    funext fun z ↦ Real.sq_sqrt (unitTentProfile_nonneg d z)
  have hb_sq : (fun z ↦ (Real.sqrt (unitTentProfile d z) * g z) ^ 2) =
      fun z ↦ unitTentProfile d z * g z ^ 2 := funext fun z ↦ by
    rw [mul_pow, Real.sq_sqrt (unitTentProfile_nonneg d z)]
  rw [hprod, ha_sq, hb_sq, ← tentMass_def] at hcs
  have htm : 0 < tentMass d := tentMass_pos d
  rw [mul_pow]
  calc (tentMass d)⁻¹ ^ 2 * (∫ z, unitTentProfile d z * g z) ^ 2
      ≤ (tentMass d)⁻¹ ^ 2 * (tentMass d * ∫ z, unitTentProfile d z * g z ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    _ = (tentMass d)⁻¹ * ∫ z, unitTentProfile d z * g z ^ 2 := by field_simp [htm.ne']

/-- Joint product-measure integrability of `unitTentProfile d z * (F (q - L z) - F q)^2` for any
measurable $F \in L^2(\mu)$ and continuous map $L : \mathbb{R}^d \to E$. -/
private lemma integrable_tent_mul_sq_shift {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure]
    {F : E → ℝ} (hF_meas : Measurable F) (hF2 : Integrable (fun q ↦ F q ^ 2) μ)
    {L : EuclideanSpace ℝ (Fin d) → E} (hL_cont : Continuous L) :
    Integrable (fun p : E × EuclideanSpace ℝ (Fin d) ↦
      unitTentProfile d p.2 * (F (p.1 - L p.2) - F p.1) ^ 2) (μ.prod volume) := by
  have hmeas_p : Measurable (fun p : E × EuclideanSpace ℝ (Fin d) ↦
      unitTentProfile d p.2 * (F (p.1 - L p.2) - F p.1) ^ 2) :=
    ((lipschitzWith_unitTentProfile d).continuous.measurable.comp measurable_snd).mul
      (((hF_meas.comp (measurable_fst.sub (hL_cont.measurable.comp measurable_snd))).sub
        (hF_meas.comp measurable_fst)).pow_const 2)
  have hslice_int : ∀ z : EuclideanSpace ℝ (Fin d),
      Integrable (fun q ↦ unitTentProfile d z * (F (q - L z) - F q) ^ 2) μ := fun z ↦
    (((hF2.comp_sub_right (L z)).add hF2).const_mul (2 * unitTentProfile d z)).mono'
      (((hF_meas.comp (measurable_id.sub measurable_const)).sub hF_meas).pow_const 2
        |>.const_mul _).aestronglyMeasurable
      (ae_of_all _ fun q ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (unitTentProfile_nonneg d z) (sq_nonneg _))]
        have hsq : (F (q - L z) - F q) ^ 2 ≤ 2 * (F (q - L z) ^ 2 + F q ^ 2) := by
          nlinarith [sq_nonneg (F (q - L z) + F q)]
        dsimp only [Pi.add_apply]
        nlinarith [mul_le_mul_of_nonneg_left hsq (unitTentProfile_nonneg d z)])
  rw [integrable_prod_iff' hmeas_p.aestronglyMeasurable]
  refine ⟨ae_of_all _ hslice_int, ?_⟩
  refine ((integrable_unitTentProfile d).const_mul (4 * ∫ q, F q ^ 2 ∂μ)).mono'
    (hmeas_p.norm.stronglyMeasurable.integral_prod_left).aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  calc ∫ q, ‖unitTentProfile d z * (F (q - L z) - F q) ^ 2‖ ∂μ
      ≤ ∫ q, (2 * unitTentProfile d z) * (F (q - L z) ^ 2 + F q ^ 2) ∂μ :=
        integral_mono (hslice_int z).norm
          (((hF2.comp_sub_right (L z)).add hF2).const_mul (2 * unitTentProfile d z)) fun q ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (unitTentProfile_nonneg d z) (sq_nonneg _))]
          have hsq : (F (q - L z) - F q) ^ 2 ≤ 2 * (F (q - L z) ^ 2 + F q ^ 2) := by
            nlinarith [sq_nonneg (F (q - L z) + F q)]
          nlinarith [mul_le_mul_of_nonneg_left hsq (unitTentProfile_nonneg d z)]
    _ = (2 * unitTentProfile d z) * ((∫ q, F (q - L z) ^ 2 ∂μ) + ∫ q, F q ^ 2 ∂μ) := by
        rw [integral_const_mul, integral_add (hF2.comp_sub_right _) hF2]
    _ = 4 * (∫ q, F q ^ 2 ∂μ) * unitTentProfile d z := by
        rw [integral_sub_right_eq_self (μ := μ) (fun q ↦ F q ^ 2) (L z)]; ring

/-- For any $u \in L^2(\mathbb{R}^d) \cap \mathcal{F}(\mathbb{R}^d)$ with $u \in L^1(\mathbb{R}^d)$,
`tentMollify d ρ u` converges to $u$ simultaneously in $L^2(\mathbb{R}^d)$ and
$\mathcal{E}_{\mathbb{R}^d}$ as $\rho \downarrow 0$. -/
theorem exists_tentMollify_l2_and_dirichlet_sub_le (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu_int : Integrable u volume)
    (hu_l2 : MemLp u 2 volume) (hu_dom : u ∈ nonlocalEuclideanDirichletDomain β α ψ κ univ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ₀ > 0, ∀ ρ ∈ Ioo 0 ρ₀,
      tentMollify d ρ u ∈ nonlocalEuclideanDirichletDomain β α ψ κ univ ∧
        ∫ x, (tentMollify d ρ u x - u x) ^ 2 ≤ ε ∧
        nonlocalEuclideanDirichletForm β α ψ κ univ
          (fun x ↦ tentMollify d ρ u x - u x) (fun x ↦ tentMollify d ρ u x - u x) ≤ ε := by
  obtain ⟨L₃, L₄, ρ_h, hκ⟩ :=
    (hasEllipticHolderJumpCoeff_iff α κ).mp hadm.hasEllipticHolderJumpCoeff
  have hψ := hadm.hasTemperingProfile
  have hκ_has := hadm.hasEllipticHolderJumpCoeff
  have hL₃ : 0 < L₃ := hκ.L₃_pos
  have hu2_int : Integrable (fun x ↦ u x ^ 2) volume :=
    (memLp_two_iff_integrable_sq hu_l2.aestronglyMeasurable).mp hu_l2
  let j : ℝ → ℝ := stableLikeRadialProfile β d α ψ
  let F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
    (u q.1 - u q.2) * Real.sqrt (j ‖q.1 - q.2‖)
  have hF_meas : Measurable F :=
    ((hu_dom.1.comp measurable_fst).sub (hu_dom.1.comp measurable_snd)).mul
      (Real.continuous_sqrt.measurable.comp
        ((measurable_stableLikeRadialProfile d α hψ).comp
          (continuous_fst.sub continuous_snd).norm.measurable))
  have hF_memLp : MemLp F 2 (volume.prod volume) := by
    rw [memLp_two_iff_integrable_sq hF_meas.aestronglyMeasurable]
    have hdom_u : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (u q.1 - u q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2) (volume.prod volume) := by
      simpa only [univ_prod_univ, integrableOn_univ] using hu_dom.2
    refine (hdom_u.const_mul L₃).mono' (hF_meas.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun q ↦ ?_)
    have hj_nn : 0 ≤ j ‖q.1 - q.2‖ := stableLikeRadialProfile_nonneg d α hψ _
    rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp only [F]; rw [mul_pow, Real.sq_sqrt hj_nn]
    have hlb := mul_le_mul_of_nonneg_left (stableLikeJumpKernel_bounds hψ hκ q.1 q.2).1 hL₃.le
    rw [← mul_assoc, mul_inv_cancel₀ hL₃.ne', one_mul] at hlb
    calc (u q.1 - u q.2) ^ 2 * j ‖q.1 - q.2‖
        ≤ (u q.1 - u q.2) ^ 2 * (L₃ * stableLikeJumpKernel β α ψ κ q.1 q.2) :=
          mul_le_mul_of_nonneg_left hlb (sq_nonneg _)
      _ = L₃ * ((u q.1 - u q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2) := by ring
  have hF2_int : Integrable (fun q ↦ F q ^ 2) (volume.prod volume) :=
    (memLp_two_iff_integrable_sq hF_meas.aestronglyMeasurable).mp hF_memLp
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.mem_nhds_iff.mp
    ((tendsto_l2_translate_zero (μ := volume) hu_l2) (Metric.ball_mem_nhds (0 : ℝ) hε))
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.mem_nhds_iff.mp
    ((tendsto_l2_translate_zero (μ := volume.prod volume) hF_memLp)
      (Metric.ball_mem_nhds (0 : ℝ) (div_pos hε hL₃)))
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun ρ hρ ↦ ?_⟩
  have hρ_pos : 0 < ρ := hρ.1
  have hρ_lt1 : ρ < δ₁ := hρ.2.trans_le (min_le_left _ _)
  have hρ_lt2 : ρ < δ₂ := hρ.2.trans_le (min_le_right _ _)
  obtain ⟨K_m, hK_m⟩ := exists_lipschitzWith_tentMollify hρ_pos hu_int
  have hm_meas : Measurable (tentMollify d ρ u) := hK_m.continuous.measurable
  have hu_shift_int : ∀ x : EuclideanSpace ℝ (Fin d),
      Integrable (fun z ↦ unitTentProfile d z * u (x - ρ • z)) volume := fun x ↦
    ((hu_int.comp_sub_left x).comp_smul hρ_pos.ne').norm.mono'
      ((lipschitzWith_unitTentProfile d).continuous.aestronglyMeasurable.mul
        (hu_dom.1.comp (measurable_const.sub
          (measurable_id.const_smul ρ))).aestronglyMeasurable)
      (ae_of_all _ fun z ↦ by
        have hη_le : unitTentProfile d z ≤ 1 := by
          rw [unitTentProfile_apply]; exact max_le (by linarith [norm_nonneg z]) zero_le_one
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (unitTentProfile_nonneg d z), Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_right hη_le (abs_nonneg _)).trans_eq (one_mul _))
  have hu_shift_sq_int : ∀ x : EuclideanSpace ℝ (Fin d),
      Integrable (fun z ↦ unitTentProfile d z * (u (x - ρ • z) - u x) ^ 2) volume := fun x ↦
    ((((hu2_int.comp_sub_left x).comp_smul hρ_pos.ne').const_mul 2).add
      (((integrable_unitTentProfile d).mul_const (u x ^ 2)).const_mul 2)).mono'
      ((lipschitzWith_unitTentProfile d).continuous.aestronglyMeasurable.mul
        (((hu_dom.1.comp (measurable_const.sub (measurable_id.const_smul ρ))).sub
          measurable_const).pow_const 2).aestronglyMeasurable)
      (ae_of_all _ fun z ↦ by
        have hη_nn := unitTentProfile_nonneg d z
        have hη_le : unitTentProfile d z ≤ 1 := by
          rw [unitTentProfile_apply]; exact max_le (by linarith [norm_nonneg z]) zero_le_one
        rw [Real.norm_of_nonneg (mul_nonneg hη_nn (sq_nonneg _))]
        have hsq : (u (x - ρ • z) - u x) ^ 2 ≤ 2 * u (x - ρ • z) ^ 2 + 2 * u x ^ 2 := by
          nlinarith [sq_nonneg (u (x - ρ • z) + u x)]
        have h1le : unitTentProfile d z * (2 * u (x - ρ • z) ^ 2) ≤ 2 * u (x - ρ • z) ^ 2 :=
          (mul_le_mul_of_nonneg_right hη_le (by positivity)).trans_eq (one_mul _)
        dsimp only [Pi.add_apply]; nlinarith [mul_le_mul_of_nonneg_left hsq hη_nn])
  have hsub_rep : ∀ x, tentMollify d ρ u x - u x =
      (tentMass d)⁻¹ * ∫ z, unitTentProfile d z * (u (x - ρ • z) - u x) := fun x ↦ by
    rw [tentMollify_def]
    have hmul : (tentMass d)⁻¹ * ∫ z, unitTentProfile d z * u x = u x := by
      rw [integral_mul_const, ← tentMass_def, inv_mul_cancel_left₀ (tentMass_pos d).ne']
    conv_lhs => rw [← hmul]
    rw [← mul_sub, ← integral_sub (hu_shift_int x) ((integrable_unitTentProfile d).mul_const _)]
    congr 1; exact integral_congr_ae (ae_of_all _ fun z ↦ by ring)
  have hprod_u := integrable_tent_mul_sq_shift hu_dom.1 hu2_int (continuous_const_smul ρ)
  have hl2_pt : ∀ x, (tentMollify d ρ u x - u x) ^ 2 ≤
      (tentMass d)⁻¹ * ∫ z, unitTentProfile d z * (u (x - ρ • z) - u x) ^ 2 := fun x ↦ by
    rw [hsub_rep x]
    exact sq_tentWeighted_integral_le
      ((hu_dom.1.comp (measurable_const.sub (measurable_id.const_smul ρ))).sub
        measurable_const).aestronglyMeasurable (hu_shift_sq_int x)
  have hl2_bound : ∫ x, (tentMollify d ρ u x - u x) ^ 2 ≤ ε := by
    have hdom_x := hprod_u.integral_prod_left.const_mul (tentMass d)⁻¹
    have hdiff_int : Integrable (fun x ↦ (tentMollify d ρ u x - u x) ^ 2) volume :=
      hdom_x.mono' ((hm_meas.sub hu_dom.1).pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hl2_pt x)
    calc ∫ x, (tentMollify d ρ u x - u x) ^ 2
        ≤ ∫ x, (tentMass d)⁻¹ * ∫ z, unitTentProfile d z * (u (x - ρ • z) - u x) ^ 2 :=
          integral_mono hdiff_int hdom_x hl2_pt
      _ = (tentMass d)⁻¹ * ∫ z, unitTentProfile d z * ∫ x, (u (x - ρ • z) - u x) ^ 2 := by
          rw [integral_const_mul, integral_integral_swap hprod_u]
          congr 1; exact integral_congr_ae (ae_of_all _ fun z ↦ integral_const_mul _ _)
      _ ≤ (tentMass d)⁻¹ * ∫ z, unitTentProfile d z * ε := by
          refine mul_le_mul_of_nonneg_left (integral_mono
            (hprod_u.integral_prod_right.congr (ae_of_all _ fun z ↦ by
              dsimp only; exact integral_const_mul _ _))
            ((integrable_unitTentProfile d).mul_const ε) fun z ↦ ?_)
            (inv_nonneg.mpr (tentMass_pos d).le)
          by_cases hz : ‖z‖ ≤ 1
          · have hmem : ρ • z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ₁ := by
              rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hρ_pos.le]
              have hle1 : ρ * ‖z‖ ≤ ρ :=
                (mul_le_mul_of_nonneg_left hz hρ_pos.le).trans_eq (mul_one _)
              exact hle1.trans_lt hρ_lt1
            have hle := hδ₁ hmem
            rw [mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero,
              abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at hle
            exact mul_le_mul_of_nonneg_left hle.le (unitTentProfile_nonneg d z)
          · rw [unitTentProfile_eq_zero_of_one_le (not_le.mp hz).le, zero_mul, zero_mul]
      _ = ε := by
          rw [integral_mul_const, ← tentMass_def, inv_mul_cancel_left₀ (tentMass_pos d).ne']
  let v : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ tentMollify d ρ u x - u x
  have hprod_F := integrable_tent_mul_sq_shift hF_meas hF2_int
    ((continuous_const_smul ρ).prodMk (continuous_const_smul ρ))
  have hE_pt : ∀ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      (v q.1 - v q.2) ^ 2 * j ‖q.1 - q.2‖ ≤
        (tentMass d)⁻¹ *
          ∫ z, unitTentProfile d z * (F (q - (ρ • z, ρ • z)) - F q) ^ 2 := by
    intro q
    have hi : ∀ x, Integrable (fun z ↦ unitTentProfile d z * (u (x - ρ • z) - u x)) volume :=
      fun x ↦ ((hu_shift_int x).sub ((integrable_unitTentProfile d).mul_const _)).congr
        (ae_of_all _ fun z ↦ by dsimp only [Pi.sub_apply]; ring)
    have hv_sub : v q.1 - v q.2 = (tentMass d)⁻¹ *
        ∫ z, unitTentProfile d z *
          ((u (q.1 - ρ • z) - u (q.2 - ρ • z)) - (u q.1 - u q.2)) := by
      dsimp only [v]
      rw [hsub_rep q.1, hsub_rep q.2, ← mul_sub, ← integral_sub (hi q.1) (hi q.2)]
      congr 1; exact integral_congr_ae (ae_of_all _ fun z ↦ by ring)
    have hsq_z_int : Integrable (fun z ↦ unitTentProfile d z *
        ((u (q.1 - ρ • z) - u (q.2 - ρ • z)) - (u q.1 - u q.2)) ^ 2) volume :=
      (((hu_shift_sq_int q.1).add (hu_shift_sq_int q.2)).const_mul 2).mono'
        ((lipschitzWith_unitTentProfile d).continuous.aestronglyMeasurable.mul
          ((((hu_dom.1.comp (measurable_const.sub (measurable_id.const_smul ρ))).sub
            (hu_dom.1.comp (measurable_const.sub (measurable_id.const_smul ρ)))).sub
            measurable_const).pow_const 2).aestronglyMeasurable)
        (ae_of_all _ fun z ↦ by
          have hη_nn := unitTentProfile_nonneg d z
          rw [Real.norm_of_nonneg (mul_nonneg hη_nn (sq_nonneg _))]
          have hsq : ((u (q.1 - ρ • z) - u (q.2 - ρ • z)) - (u q.1 - u q.2)) ^ 2 ≤
              2 * (u (q.1 - ρ • z) - u q.1) ^ 2 + 2 * (u (q.2 - ρ • z) - u q.2) ^ 2 := by
            nlinarith [sq_nonneg ((u (q.1 - ρ • z) - u q.1) + (u (q.2 - ρ • z) - u q.2))]
          dsimp only [Pi.add_apply]; nlinarith [mul_le_mul_of_nonneg_left hsq hη_nn])
    have hcs := sq_tentWeighted_integral_le
      ((((hu_dom.1.comp (measurable_const.sub (measurable_id.const_smul ρ))).sub
        (hu_dom.1.comp (measurable_const.sub (measurable_id.const_smul ρ)))).sub
        measurable_const).aestronglyMeasurable) hsq_z_int
    dsimp only [Function.comp_apply, Pi.sub_apply, Pi.smul_apply, id_eq] at hcs
    rw [← hv_sub] at hcs
    have hj_nn : 0 ≤ j ‖q.1 - q.2‖ := stableLikeRadialProfile_nonneg d α hψ _
    refine (mul_le_mul_of_nonneg_right hcs hj_nn).trans_eq ?_
    rw [mul_assoc, ← integral_mul_const]
    congr 1; refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    have hsub_norm : ‖(q.1 - ρ • z) - (q.2 - ρ • z)‖ = ‖q.1 - q.2‖ := by congr 1; abel
    have hfac : (u (q.1 - ρ • z) - u (q.2 - ρ • z)) * Real.sqrt (j ‖q.1 - q.2‖) -
        (u q.1 - u q.2) * Real.sqrt (j ‖q.1 - q.2‖) =
        ((u (q.1 - ρ • z) - u (q.2 - ρ • z)) - (u q.1 - u q.2)) *
          Real.sqrt (j ‖q.1 - q.2‖) := by ring
    dsimp only [F, Prod.fst_sub, Prod.snd_sub]
    rw [hsub_norm, hfac, mul_pow, Real.sq_sqrt hj_nn]
    ring
  have hdom_q := (hprod_F.integral_prod_left.const_mul (tentMass d)⁻¹).const_mul L₃
  have hJ_dom : ∀ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      (v q.1 - v q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2 ≤
        L₃ * ((tentMass d)⁻¹ *
          ∫ z, unitTentProfile d z * (F (q - (ρ • z, ρ • z)) - F q) ^ 2) := fun q ↦
    calc (v q.1 - v q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2
        ≤ (v q.1 - v q.2) ^ 2 * (L₃ * j ‖q.1 - q.2‖) :=
          mul_le_mul_of_nonneg_left (stableLikeJumpKernel_bounds hψ hκ q.1 q.2).2 (sq_nonneg _)
      _ = L₃ * ((v q.1 - v q.2) ^ 2 * j ‖q.1 - q.2‖) := by ring
      _ ≤ L₃ * ((tentMass d)⁻¹ *
            ∫ z, unitTentProfile d z * (F (q - (ρ • z, ρ • z)) - F q) ^ 2) :=
          mul_le_mul_of_nonneg_left (hE_pt q) hL₃.le
  have hv_dom : v ∈ nonlocalEuclideanDirichletDomain β α ψ κ univ := by
    refine ⟨hm_meas.sub hu_dom.1, ?_⟩
    rw [univ_prod_univ, integrableOn_univ]
    refine hdom_q.mono'
      ((((hm_meas.sub hu_dom.1).comp measurable_fst).sub
        ((hm_meas.sub hu_dom.1).comp measurable_snd)).pow_const 2 |>.mul
        (measurable_uncurry_stableLikeJumpKernel hψ hκ_has)).aestronglyMeasurable
      (ae_of_all _ fun q ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _)
          (stableLikeJumpKernel_nonneg hψ hκ_has q.1 q.2))]
        exact hJ_dom q)
  have hm_dom : tentMollify d ρ u ∈ nonlocalEuclideanDirichletDomain β α ψ κ univ := by
    have hadd := mollifier_mem_nonlocalEuclideanDirichletDomain_add hψ hκ_has hv_dom hu_dom
    simpa only [v, sub_add_cancel] using hadd
  have hE_bound : nonlocalEuclideanDirichletForm β α ψ κ univ v v ≤ ε := by
    rw [nonlocalEuclideanDirichletForm_self_eq_integral_prod hv_dom, univ_prod_univ,
      Measure.restrict_univ]
    have hv_int : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (v q.1 - v q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2) (volume.prod volume) := by
      simpa only [univ_prod_univ, integrableOn_univ] using hv_dom.2
    calc ∫ q, (v q.1 - v q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2
          ∂(volume.prod volume)
        ≤ ∫ q, L₃ * ((tentMass d)⁻¹ *
            ∫ z, unitTentProfile d z * (F (q - (ρ • z, ρ • z)) - F q) ^ 2)
            ∂(volume.prod volume) := integral_mono hv_int hdom_q hJ_dom
      _ = L₃ * ((tentMass d)⁻¹ *
            ∫ z, unitTentProfile d z *
              ∫ q, (F (q - (ρ • z, ρ • z)) - F q) ^ 2 ∂(volume.prod volume)) := by
          rw [integral_const_mul, integral_const_mul, integral_integral_swap hprod_F]
          congr 2; exact integral_congr_ae (ae_of_all _ fun z ↦ integral_const_mul _ _)
      _ ≤ L₃ * ((tentMass d)⁻¹ * ∫ z, unitTentProfile d z * (ε / L₃)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (integral_mono
            (hprod_F.integral_prod_right.congr (ae_of_all _ fun z ↦ by
              dsimp only; exact integral_const_mul _ _))
            ((integrable_unitTentProfile d).mul_const (ε / L₃)) fun z ↦ ?_)
            (inv_nonneg.mpr (tentMass_pos d).le)) hL₃.le
          by_cases hz : ‖z‖ ≤ 1
          · have hmem : (ρ • z, ρ • z) ∈ Metric.ball
                (0 : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) δ₂ := by
              rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_self, norm_smul,
                Real.norm_of_nonneg hρ_pos.le]
              have hle1 : ρ * ‖z‖ ≤ ρ :=
                (mul_le_mul_of_nonneg_left hz hρ_pos.le).trans_eq (mul_one _)
              exact hle1.trans_lt hρ_lt2
            have hle := hδ₂ hmem
            rw [mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero,
              abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at hle
            exact mul_le_mul_of_nonneg_left hle.le (unitTentProfile_nonneg d z)
          · rw [unitTentProfile_eq_zero_of_one_le (not_le.mp hz).le, zero_mul, zero_mul]
      _ = ε := by
          rw [integral_mul_const, ← tentMass_def, inv_mul_cancel_left₀ (tentMass_pos d).ne',
            mul_div_cancel₀ ε hL₃.ne']
  exact ⟨hm_dom, hl2_bound, hE_bound⟩

end DirichletFormClosureAndMollify

end ProbabilityTheory
