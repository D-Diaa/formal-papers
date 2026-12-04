module

public import PaperLib.Analysis.Sobolev.SharpStability.SubquadraticFlatApprox

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Convolution.Basic
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Subquadratic Weighted `D^{1,p}_0` Density (`1 < p ≤ 2`, `2 < p*`)

This module establishes simultaneous `L^{p*}(ℝⁿ)` and weighted `L²(|V'(‖y‖)|^{p-2})` gradient
approximation of functions `w ∈ D^{1,p}_0(ℝⁿ)` by compactly supported smooth functions constant
near the origin (`TauCeti.flatOriginSubmodule n`) across `1 < p ≤ 2`, `2 < sobolevConjugate n p`.

## Main declarations

* `TauCeti.exists_flatOrigin_approx_weighted_of_le_two`:
  simultaneous `L^{p*}(ℝⁿ)` and weighted `L²(|V'(‖y‖)|^{p-2})` approximation of `w ∈ D^{1,p}_0`
  by elements of `flatOriginSubmodule n`.
-/

public section

noncomputable section

open ContinuousLinearMap Filter InnerProductSpace MeasureTheory Metric Module Real Set
  TopologicalSpace Topology
open scoped BigOperators ContDiff Convolution Distributions ENNReal Gradient NNReal
  RealInnerProductSpace

namespace TauCeti

private lemma volume_le_restrict_top_sub' {n : ℕ} :
    (volume : Measure (EuclideanSpace ℝ (Fin n))) ≤
      (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
        ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))) := by
  rw [Opens.coe_top, Measure.restrict_univ]

private lemma integrable_weighted_sub_sq' {n : ℕ} {p : ℝ}
    (hp : 1 < p) (hpn : p < n)
    {g₁ g₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg₁_meas : AEStronglyMeasurable g₁ volume)
    (hg₂_meas : AEStronglyMeasurable g₂ volume)
    (hg₁_int : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      |talentiRadialDeriv n p ‖y‖| ^ (p - 2) * ‖g₁ y‖ ^ 2) volume)
    (hg₂_int : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      |talentiRadialDeriv n p ‖y‖| ^ (p - 2) * ‖g₂ y‖ ^ 2) volume) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      |talentiRadialDeriv n p ‖y‖| ^ (p - 2) * ‖g₁ y - g₂ y‖ ^ 2) volume := by
  let E := EuclideanSpace ℝ (Fin n)
  have hV_grad_cont : Continuous (gradient (talentiProfile p) : E → E) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp
      ((contDiff_talentiProfile (n := n) hp).continuous_fderiv one_ne_zero)
  have hV_meas : AEStronglyMeasurable
      (fun y : E ↦ |talentiRadialDeriv n p ‖y‖| ^ (p - 2)) volume :=
    (hV_grad_cont.norm.measurable.pow_const (p - 2)).aestronglyMeasurable.congr
      (ae_of_all _ fun y ↦ by dsimp only; rw [norm_gradient_talentiProfile hp hpn y])
  refine ((hg₁_int.add hg₂_int).const_mul 2).mono'
    (hV_meas.mul ((hg₁_meas.sub hg₂_meas).norm.pow 2)) (ae_of_all _ fun y ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (sq_nonneg _)),
    ← mul_add, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (abs_nonneg _) _)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (g₁ y) (g₂ y)) 2
  nlinarith [sq_nonneg (‖g₁ y‖ - ‖g₂ y‖)]

/-- Interior ball `L^q` and weighted `L²(|V'|^{p-2})` tail selection (`0 < r ≤ 1 / 4`). -/
private lemma exists_interior_tail_radius {n : ℕ} {q η_w η_lp : ℝ}
    (hn : 0 < n) (hη_w : 0 < η_w) (hη_lp : 0 < η_lp) (_hq : 0 < q)
    {W_V fw : EuclideanSpace ℝ (Fin n) → ℝ}
    {gw : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hw_int : Integrable (fun y ↦ W_V y * ‖gw y‖ ^ 2) volume)
    (hw_nn : ∀ y, 0 ≤ W_V y)
    (hfw_q_int : Integrable (fun y ↦ |fw y| ^ q) volume) :
    ∃ k_r : ℕ, 16 ≤ k_r ∧
      ∫⁻ y in ball (0 : EuclideanSpace ℝ (Fin n)) (1 / ((k_r : ℝ) + 1)),
        ENNReal.ofReal (W_V y * ‖gw y‖ ^ 2) < ENNReal.ofReal η_w ∧
      ∫⁻ y in ball (0 : EuclideanSpace ℝ (Fin n)) (1 / ((k_r : ℝ) + 1)),
        ENNReal.ofReal (|fw y| ^ q) < ENNReal.ofReal (η_lp ^ q) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hball_anti : Antitone (fun k : ℕ ↦ ball (0 : E) (1 / ((k : ℝ) + 1))) := fun i j hij ↦
    ball_subset_ball (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hij 1))
  have hball_inter : (⋂ k : ℕ, ball (0 : E) (1 / ((k : ℝ) + 1))) = {(0 : E)} := by
    ext y; simp only [mem_iInter, mem_ball_zero_iff, mem_singleton_iff]
    refine ⟨fun h ↦ norm_le_zero_iff.mp (le_of_tendsto_of_tendsto' tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat fun k ↦ (h k).le), fun hy ↦ ?_⟩
    subst hy; intro k; rw [norm_zero]; positivity
  have hlint_w_fin : ∫⁻ y : E, ENNReal.ofReal (W_V y * ‖gw y‖ ^ 2) ≠ ⊤ :=
    ofReal_integral_eq_lintegral_ofReal hw_int
      (ae_of_all _ fun y ↦ mul_nonneg (hw_nn y) (sq_nonneg _)) ▸ ENNReal.ofReal_ne_top
  have hlint_fw_fin : ∫⁻ y : E, ENNReal.ofReal (|fw y| ^ q) ≠ ⊤ :=
    ofReal_integral_eq_lintegral_ofReal hfw_q_int
      (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) ▸ ENNReal.ofReal_ne_top
  have hvol_ball_zero : Tendsto (fun k : ℕ ↦ (volume : Measure E) (ball 0 (1 / ((k : ℝ) + 1))))
      atTop (𝓝 0) := by
    have h0_lt_top : (volume : Measure E) (ball 0 (1 / ((0 : ℕ) + 1 : ℝ))) ≠ ⊤ :=
      (isBounded_ball (x := (0 : E)) (r := 1 / ((0 : ℕ) + 1 : ℝ))).measure_lt_top.ne
    have h := MeasureTheory.tendsto_measure_iInter_atTop (μ := (volume : Measure E))
      (fun _ ↦ measurableSet_ball.nullMeasurableSet) hball_anti ⟨0, h0_lt_top⟩
    have h0 : (volume : Measure E) {(0 : E)} = 0 := by
      have : Nontrivial E :=
        Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; exact hn)
      simp
    rwa [hball_inter, h0] at h
  have hint_r_w := tendsto_setLIntegral_zero hlint_w_fin hvol_ball_zero
  have hint_r_fw := tendsto_setLIntegral_zero hlint_fw_fin hvol_ball_zero
  have hev1 := eventually_ge_atTop 16
  have hev2 := hint_r_w.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη_w))
  have hev3 := hint_r_fw.eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hη_lp q)))
  obtain ⟨k, ⟨hk1, hk2⟩, hk3⟩ := ((hev1.and hev2).and hev3).exists
  exact ⟨k, hk1, hk2, hk3⟩

/-- Exterior complement `L^q` and weighted `L²(|V'|^{p-2})` tail selection (`R ≥ 4`). -/
private lemma exists_exterior_tail_radius {n : ℕ} {q η_w η_lp : ℝ}
    (hη_w : 0 < η_w) (hη_lp : 0 < η_lp) (_hq : 0 < q)
    {W_V fw : EuclideanSpace ℝ (Fin n) → ℝ}
    {gw : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hw_int : Integrable (fun y ↦ W_V y * ‖gw y‖ ^ 2) volume)
    (hfw_q_int : Integrable (fun y ↦ |fw y| ^ q) volume) :
    ∃ k_R : ℕ, 4 ≤ k_R ∧
      ∫ y in (closedBall (0 : EuclideanSpace ℝ (Fin n)) ((k_R : ℝ) + 1))ᶜ,
        W_V y * ‖gw y‖ ^ 2 < η_w ∧
      ∫ y in (closedBall (0 : EuclideanSpace ℝ (Fin n)) ((k_R : ℝ) + 1))ᶜ,
        |fw y| ^ q < η_lp ^ q := by
  let E := EuclideanSpace ℝ (Fin n)
  have hext_anti : Antitone (fun k : ℕ ↦ (closedBall (0 : E) ((k : ℝ) + 1))ᶜ) := fun i j hij ↦
    compl_subset_compl.mpr
      (closedBall_subset_closedBall (by exact_mod_cast Nat.add_le_add_right hij 1))
  have hext_inter : (⋂ k : ℕ, (closedBall (0 : E) ((k : ℝ) + 1))ᶜ) = ∅ := by
    ext y
    simp only [mem_iInter, mem_compl_iff, mem_closedBall_zero_iff, not_le, mem_empty_iff_false,
      iff_false, not_forall, not_lt]
    obtain ⟨k, hk⟩ := exists_nat_ge ‖y‖
    exact ⟨k, hk.trans (by linarith)⟩
  have hext_w_lim : Tendsto (fun k : ℕ ↦ ∫ y in (closedBall (0 : E) ((k : ℝ) + 1))ᶜ,
      W_V y * ‖gw y‖ ^ 2) atTop (𝓝 0) := by
    have h := hext_anti.tendsto_setIntegral (fun _ ↦ isClosed_closedBall.measurableSet.compl)
      hw_int.integrableOn
    rwa [hext_inter, Measure.restrict_empty, integral_zero_measure] at h
  have hext_fw_lim : Tendsto (fun k : ℕ ↦ ∫ y in (closedBall (0 : E) ((k : ℝ) + 1))ᶜ,
      |fw y| ^ q) atTop (𝓝 0) := by
    have h := hext_anti.tendsto_setIntegral (fun _ ↦ isClosed_closedBall.measurableSet.compl)
      hfw_q_int.integrableOn
    rwa [hext_inter, Measure.restrict_empty, integral_zero_measure] at h
  have hev1 := eventually_ge_atTop 4
  have hev2 := hext_w_lim.eventually (gt_mem_nhds hη_w)
  have hev3 := hext_fw_lim.eventually
    (gt_mem_nhds (Real.rpow_pos_of_pos hη_lp q))
  obtain ⟨k, ⟨hk1, hk2⟩, hk3⟩ := ((hev1.and hev2).and hev3).exists
  exact ⟨k, hk1, hk2, hk3⟩

/-- Bound on Piece 1 (`(χ_R - χ_r) • (∇u_m - gw)`), supported on `closedBall 0 (2R) \ ball 0 r`. -/
private lemma flatOrigin_piece1_bound {n : ℕ} {r R ε M_K : ℝ} (hMK_pos : 0 < M_K)
    {χ_r χ_R W_V : EuclideanSpace ℝ (Fin n) → ℝ}
    {g_u gw : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hχr_range : range χ_r ⊆ Icc 0 1) (hχr_supp : tsupport χ_r ⊆ closedBall 0 (2 * r))
    (hχr_one : EqOn χ_r 1 (closedBall 0 r))
    (hχR_range : range χ_R ⊆ Icc 0 1) (hχR_supp : tsupport χ_R ⊆ closedBall 0 (2 * R))
    (hχR_one : EqOn χ_R 1 (closedBall 0 R)) (hrR : 2 * r < R)
    (hMK_ub : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * R) \ ball 0 r, W_V y ≤ M_K)
    (hgu_cont : Continuous g_u) (hgw_meas : AEStronglyMeasurable gw volume)
    (hgw_K : IntegrableOn (fun y ↦ ‖gw y‖ ^ 2)
      (closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * R) \ ball 0 r) volume)
    (hm_mid : ∫ y in closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * R) \ ball 0 r,
      ‖g_u y - gw y‖ ^ 2 < (ε / 16) / M_K) :
    ∫⁻ y : EuclideanSpace ℝ (Fin n),
      ENNReal.ofReal (W_V y * ‖(χ_R y - χ_r y) • (g_u y - gw y)‖ ^ 2) <
        ENNReal.ofReal (ε / 16) := by
  let E := EuclideanSpace ℝ (Fin n)
  let K_mid : Set E := closedBall (0 : E) (2 * R) \ ball 0 r
  let e1 : E → E := fun y ↦ (χ_R y - χ_r y) • (g_u y - gw y)
  have hK_mid_cpt : IsCompact K_mid := (isCompact_closedBall 0 (2 * R)).diff isOpen_ball
  have he1_zero : ∀ y ∉ K_mid, e1 y = 0 := fun y hy ↦ by
    dsimp [e1]
    by_cases hyr : y ∈ ball (0 : E) r
    · have hzr : y ∈ closedBall (0 : E) r := ball_subset_closedBall hyr
      have hzR : y ∈ closedBall (0 : E) R := by
        rw [mem_closedBall_zero_iff] at hzr ⊢
        have hpos_r : 0 ≤ ‖y‖ := norm_nonneg y
        have h1 : r ≤ R := by
          have : 0 ≤ r := hpos_r.trans hzr
          linarith
        exact hzr.trans h1
      rw [hχR_one hzR, hχr_one hzr, sub_self, zero_smul]
    · have hy2R : y ∉ closedBall (0 : E) (2 * R) := fun h ↦ hy ⟨h, hyr⟩
      have hR0 : χ_R y = 0 := image_eq_zero_of_notMem_tsupport fun hts ↦ hy2R (hχR_supp hts)
      have hr0 : χ_r y = 0 := image_eq_zero_of_notMem_tsupport fun hts ↦ hy2R <| by
        have h1 : ‖y‖ ≤ 2 * r := mem_closedBall_zero_iff.mp (hχr_supp hts)
        have hpos_2r : 0 ≤ 2 * r := (norm_nonneg y).trans h1
        rw [mem_closedBall_zero_iff]; linarith
      rw [hR0, hr0, sub_self, zero_smul]
  have hpt1 : ∀ y : E, ENNReal.ofReal (W_V y * ‖e1 y‖ ^ 2) ≤
      K_mid.indicator (fun y ↦ ENNReal.ofReal (M_K * ‖g_u y - gw y‖ ^ 2)) y := fun y ↦ by
    by_cases hy : y ∈ K_mid
    · rw [Set.indicator_of_mem hy]
      refine ENNReal.ofReal_le_ofReal ?_
      have hR_in := hχR_range (mem_range_self y)
      have hr_in := hχr_range (mem_range_self y)
      have h1 : |χ_R y - χ_r y| ≤ 1 := abs_le.mpr ⟨by linarith [hR_in.1, hr_in.2],
        by linarith [hR_in.2, hr_in.1]⟩
      have hWV_le : W_V y ≤ M_K := hMK_ub y hy
      dsimp [e1]
      rw [norm_smul, Real.norm_eq_abs, mul_pow]
      have hsq1 : |χ_R y - χ_r y| ^ 2 ≤ 1 := by
        nlinarith [abs_nonneg (χ_R y - χ_r y), h1]
      calc W_V y * (|χ_R y - χ_r y| ^ 2 * ‖g_u y - gw y‖ ^ 2)
          ≤ M_K * (1 * ‖g_u y - gw y‖ ^ 2) :=
            mul_le_mul hWV_le (mul_le_mul_of_nonneg_right hsq1 (sq_nonneg _))
              (by positivity) hMK_pos.le
        _ = M_K * ‖g_u y - gw y‖ ^ 2 := by ring
    · rw [he1_zero y hy, Set.indicator_of_notMem hy, norm_zero, sq, mul_zero, mul_zero,
        ENNReal.ofReal_zero]
  have hint_diff_K : IntegrableOn (fun y : E ↦ ‖g_u y - gw y‖ ^ 2) K_mid volume := by
    have hgu_K : IntegrableOn (fun y : E ↦ ‖g_u y‖ ^ 2) K_mid volume :=
      (hgu_cont.norm.pow 2).continuousOn.integrableOn_compact hK_mid_cpt
    refine ((hgu_K.add hgw_K).const_mul 2).mono'
      (((hgu_cont.aestronglyMeasurable.sub hgw_meas).norm.pow 2).mono_measure
        Measure.restrict_le_self) (ae_of_all _ fun y ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (g_u y) (gw y)) 2
    nlinarith [sq_nonneg (‖g_u y‖ - ‖gw y‖)]
  calc ∫⁻ y : E, ENNReal.ofReal (W_V y * ‖e1 y‖ ^ 2)
      ≤ ∫⁻ y : E, K_mid.indicator
          (fun y ↦ ENNReal.ofReal (M_K * ‖g_u y - gw y‖ ^ 2)) y :=
        lintegral_mono hpt1
    _ = ∫⁻ y in K_mid, ENNReal.ofReal (M_K * ‖g_u y - gw y‖ ^ 2) :=
        lintegral_indicator hK_mid_cpt.isClosed.measurableSet _
    _ = ENNReal.ofReal (M_K * ∫ y in K_mid, ‖g_u y - gw y‖ ^ 2) := by
        rw [← integral_const_mul, ← ofReal_integral_eq_lintegral_ofReal
          (hint_diff_K.const_mul _) (ae_of_all _ fun _ ↦ mul_nonneg hMK_pos.le (sq_nonneg _))]
    _ < ENNReal.ofReal (ε / 16) := by
        have hpos : 0 < ε / 16 := by
          have h1 : 0 ≤ M_K * ∫ y in K_mid, ‖g_u y - gw y‖ ^ 2 :=
            mul_nonneg hMK_pos.le (setIntegral_nonneg hK_mid_cpt.isClosed.measurableSet
              fun _ _ ↦ sq_nonneg _)
          have h2 : M_K * ∫ y in K_mid, ‖g_u y - gw y‖ ^ 2 < ε / 16 :=
            (lt_div_iff₀' hMK_pos).mp hm_mid
          linarith
        exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr ((lt_div_iff₀' hMK_pos).mp hm_mid)

/-- Bound on Piece 2 (`(1 - (χ_R - χ_r)) • gw`) on `ball 0 (4r) ∪ (closedBall 0 (k_R + 1))ᶜ`. -/
private lemma flatOrigin_piece2_bound {n : ℕ} {r R ε η_w : ℝ} {k_r k_R : ℕ}
    (h4r_eq : 4 * r = 1 / ((k_r : ℝ) + 1)) (hR_half_eq : R / 2 = (k_R : ℝ) + 1)
    (_hR_pos : 0 < R) (hrR : 2 * r < R) (hη_w : 0 < η_w) (h2η : 2 * η_w ≤ ε / 16)
    {χ_r χ_R W_V : EuclideanSpace ℝ (Fin n) → ℝ}
    {gw : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hχr_range : range χ_r ⊆ Icc 0 1) (hχr_supp : tsupport χ_r ⊆ closedBall 0 (2 * r))
    (hχR_range : range χ_R ⊆ Icc 0 1) (hχR_one : EqOn χ_R 1 (closedBall 0 R))
    (hWV_meas : Measurable W_V) (hw_nn : ∀ y, 0 ≤ W_V y)
    (hgw_meas : AEStronglyMeasurable gw volume)
    (hw_int : Integrable (fun y ↦ W_V y * ‖gw y‖ ^ 2) volume)
    (hk_r2 : ∫⁻ y in ball (0 : EuclideanSpace ℝ (Fin n)) (1 / ((k_r : ℝ) + 1)),
      ENNReal.ofReal (W_V y * ‖gw y‖ ^ 2) < ENNReal.ofReal η_w)
    (hk_R2 : ∫ y in (closedBall (0 : EuclideanSpace ℝ (Fin n)) ((k_R : ℝ) + 1))ᶜ,
      W_V y * ‖gw y‖ ^ 2 < η_w) :
    ∫⁻ y : EuclideanSpace ℝ (Fin n),
      ENNReal.ofReal (W_V y * ‖(1 - (χ_R y - χ_r y)) • gw y‖ ^ 2) < ENNReal.ofReal (ε / 16) := by
  let E := EuclideanSpace ℝ (Fin n)
  let S_in : Set E := ball (0 : E) (1 / ((k_r : ℝ) + 1))
  let S_out : Set E := (closedBall (0 : E) ((k_R : ℝ) + 1))ᶜ
  have hpt2 : ∀ y : E, ENNReal.ofReal (W_V y * ‖(1 - (χ_R y - χ_r y)) • gw y‖ ^ 2) ≤
      S_in.indicator (fun y ↦ ENNReal.ofReal (W_V y * ‖gw y‖ ^ 2)) y +
        S_out.indicator (fun y ↦ ENNReal.ofReal (W_V y * ‖gw y‖ ^ 2)) y := fun y ↦ by
    have hR_in := hχR_range (mem_range_self y)
    have hr_in := hχr_range (mem_range_self y)
    by_cases hy_ann : y ∈ closedBall (0 : E) R \ closedBall 0 (2 * r)
    · have hR1 : χ_R y = 1 := hχR_one hy_ann.1
      have hr0 : χ_r y = 0 := image_eq_zero_of_notMem_tsupport fun hts ↦
        hy_ann.2 (hχr_supp hts)
      rw [hR1, hr0, sub_zero, sub_self, zero_smul, norm_zero, sq, mul_zero,
        mul_zero, ENNReal.ofReal_zero]
      exact zero_le
    · have hcoef : |1 - (χ_R y - χ_r y)| ≤ 1 := by
        by_cases hy2r : y ∈ closedBall (0 : E) (2 * r)
        · have hyR : y ∈ closedBall (0 : E) R :=
            closedBall_subset_closedBall (by linarith) hy2r
          have hR1 : χ_R y = 1 := hχR_one hyR
          rw [hR1]
          exact abs_le.mpr ⟨by linarith [hr_in.1], by linarith [hr_in.2]⟩
        · have hr0 : χ_r y = 0 := image_eq_zero_of_notMem_tsupport fun hts ↦
            hy2r (hχr_supp hts)
          rw [hr0, sub_zero]
          exact abs_le.mpr ⟨by linarith [hR_in.2], by linarith [hR_in.1]⟩
      have hle_base : ENNReal.ofReal (W_V y * ‖(1 - (χ_R y - χ_r y)) • gw y‖ ^ 2) ≤
          ENNReal.ofReal (W_V y * ‖gw y‖ ^ 2) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [norm_smul, Real.norm_eq_abs, mul_pow]
        have hsq1 : |1 - (χ_R y - χ_r y)| ^ 2 ≤ 1 := by
          nlinarith [abs_nonneg (1 - (χ_R y - χ_r y)), hcoef]
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg _) hsq1) (hw_nn y)
      by_cases hy2r : y ∈ closedBall (0 : E) (2 * r)
      · have hy_in : y ∈ S_in := by
          dsimp [S_in]; rw [← h4r_eq]
          have h2r_pos : 0 < 2 * r := by
            have := mem_closedBall_zero_iff.mp hy2r
            have h4r_pos : 0 < 4 * r := by rw [h4r_eq]; positivity
            linarith
          exact closedBall_subset_ball (by linarith) hy2r
        rw [Set.indicator_of_mem hy_in]
        exact hle_base.trans le_self_add
      · have hyR : y ∉ closedBall (0 : E) R := fun h ↦ hy_ann ⟨h, hy2r⟩
        have hy_out : y ∈ S_out := fun h ↦ hyR <|
          closedBall_subset_closedBall (by linarith [hR_half_eq, _hR_pos]) h
        rw [Set.indicator_of_mem hy_out]
        exact hle_base.trans le_add_self
  have hout_lt : ∫⁻ y in S_out, ENNReal.ofReal (W_V y * ‖gw y‖ ^ 2) < ENNReal.ofReal η_w := by
    rw [← ofReal_integral_eq_lintegral_ofReal hw_int.integrableOn
      (ae_of_all _ fun y ↦ mul_nonneg (hw_nn y) (sq_nonneg _))]
    exact (ENNReal.ofReal_lt_ofReal_iff hη_w).mpr hk_R2
  have hmeas_in : AEMeasurable
      (S_in.indicator fun y ↦ ENNReal.ofReal (W_V y * ‖gw y‖ ^ 2)) volume :=
    ((hWV_meas.aemeasurable.mul (hgw_meas.norm.pow 2).aemeasurable).ennreal_ofReal).indicator
      measurableSet_ball
  calc ∫⁻ y : E, ENNReal.ofReal (W_V y * ‖(1 - (χ_R y - χ_r y)) • gw y‖ ^ 2)
      ≤ (∫⁻ y in S_in, ENNReal.ofReal (W_V y * ‖gw y‖ ^ 2)) +
          ∫⁻ y in S_out, ENNReal.ofReal (W_V y * ‖gw y‖ ^ 2) := by
        refine (lintegral_mono hpt2).trans_eq ?_
        rw [lintegral_add_left' hmeas_in,
          lintegral_indicator measurableSet_ball,
          lintegral_indicator isClosed_closedBall.measurableSet.compl]
    _ < ENNReal.ofReal η_w + ENNReal.ofReal η_w := ENNReal.add_lt_add hk_r2 hout_lt
    _ = ENNReal.ofReal (2 * η_w) := by
        rw [← ENNReal.ofReal_add hη_w.le hη_w.le, two_mul]
    _ ≤ ENNReal.ofReal (ε / 16) := ENNReal.ofReal_le_ofReal h2η

/-- Bound on Piece 3 (`u_m • gradient χ_R`), supported on `closedBall 0 (2R) \ ball 0 R`. -/
private lemma flatOrigin_piece3_bound {n : ℕ} {p R ε η_w C₁ c_cut K_ext : ℝ}
    {k_R : ℕ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hpn : p < n) (hps2 : 2 < sobolevConjugate n p)
    (hR_pos : 0 < R) (hR_ge4 : 4 ≤ R) (hR_half_eq : R / 2 = (k_R : ℝ) + 1)
    (hη_w : 0 < η_w) (hC₁_pos : 0 < C₁) (hc_cut_nn : 0 ≤ c_cut) (hK_ext_pos : 0 < K_ext)
    (hC₁_ext : ∀ r : ℝ, 1 ≤ r →
      r ^ (-((n : ℝ) - 1) * (p - 2) / (p - 1)) ≤ C₁ * |talentiRadialDeriv n p r| ^ (p - 2) ∧
        |talentiRadialDeriv n p r| ^ (p - 2) ≤ C₁ * r ^ (-((n : ℝ) - 1) * (p - 2) / (p - 1)))
    (hK_ext_ge : 4 * C₁ ^ 2 * (c_cut + 1) ^ 2 * (2 / ((n : ℝ) +
      (-((n : ℝ) - 1) * (p - 2) / (p - 1)) - 2)) ^ 2 * (2 : ℝ) ^
      (-((n : ℝ) - 1) * (p - 2) / (p - 1)) ≤ K_ext)
    (hK_ext_η : K_ext * η_w ≤ ε / 16)
    (b : ContDiffBump (0 : EuclideanSpace ℝ (Fin n))) (hb_lt1 : b.rOut < 1)
    {χ_R u : EuclideanSpace ℝ (Fin n) → ℝ}
    {gw : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hχR_one : EqOn χ_R 1 (closedBall 0 R)) (hχR_supp : tsupport χ_R ⊆ closedBall 0 (2 * R))
    (hχR_grad : ∀ x : EuclideanSpace ℝ (Fin n), ‖gradient χ_R x‖ ≤ c_cut / (2 * R - R))
    (hu_smooth : ContDiff ℝ ∞ u)
    (hu_mem : MemLp u (ENNReal.ofReal (sobolevConjugate n p)) volume)
    (hu_grad : ∀ x : EuclideanSpace ℝ (Fin n),
      gradient u x = (b.normed volume ⋆[lsmul ℝ ℝ, volume] gw) x)
    (hgw_meas : AEStronglyMeasurable gw volume)
    (hw_int : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      |talentiRadialDeriv n p ‖y‖| ^ (p - 2) * ‖gw y‖ ^ 2) volume)
    (hk_R2 : ∫ y in (closedBall (0 : EuclideanSpace ℝ (Fin n)) ((k_R : ℝ) + 1))ᶜ,
      |talentiRadialDeriv n p ‖y‖| ^ (p - 2) * ‖gw y‖ ^ 2 < η_w) :
    ∫⁻ y : EuclideanSpace ℝ (Fin n),
      ENNReal.ofReal (|talentiRadialDeriv n p ‖y‖| ^ (p - 2) *
        ‖u y • gradient χ_R y‖ ^ 2) < ENNReal.ofReal (ε / 16) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hp1_sub : 0 < p - 1 := sub_pos.mpr hp1
  have hnp_sub : 0 < (n : ℝ) - p := sub_pos.mpr hpn
  have hn1 : 1 ≤ n := by exact_mod_cast (hp0.trans hpn)
  have : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have hae_ne0 : ∀ᵐ y : E ∂volume, y ≠ 0 := by rw [ae_iff]; simp
  let W_V : E → ℝ := fun y ↦ |talentiRadialDeriv n p ‖y‖| ^ (p - 2)
  have hV_grad_cont : Continuous (gradient (talentiProfile p) : E → E) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp
      ((contDiff_talentiProfile (n := n) hp1).continuous_fderiv one_ne_zero)
  have hWV_meas : Measurable W_V := by
    have hc : Continuous (fun y : E ↦ |talentiRadialDeriv n p ‖y‖|) :=
      (funext fun y ↦ (norm_gradient_talentiProfile hp1 hpn y).symm) ▸ hV_grad_cont.norm
    exact hc.measurable.pow_const (p - 2)
  let β_ext : ℝ := -((n : ℝ) - 1) * (p - 2) / (p - 1)
  have hβ_ext_nonneg : 0 ≤ β_ext := by
    dsimp [β_ext]
    have hn1_r : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos (by linarith) (sub_nonpos.mpr hp2)) hp1_sub.le
  have hγ_ext_pos : 0 < (n : ℝ) + β_ext - 2 := by
    have heq : (n : ℝ) + β_ext - 2 = ((n : ℝ) - p) / (p - 1) := by
      dsimp [β_ext]; field_simp [hp1_sub.ne']; ring
    rw [heq]; exact div_pos hnp_sub hp1_sub
  let q : ℝ := sobolevConjugate n p
  have hq_pos : 0 < q := by linarith
  let S_ext : Set E := (closedBall (0 : E) R)ᶜ
  let S_ext_half : Set E := (closedBall (0 : E) ((k_R : ℝ) + 1))ᶜ
  have hsphere_ae : ∀ᵐ y : E ∂volume, y ∈ closedBall (0 : E) R → y ∈ ball (0 : E) R := by
    filter_upwards [(volume : Measure E).addHaar_closedBall_ae_eq_ball 0 R] with y hy hy_mem
    exact hy.mp hy_mem
  have hgrad_zero_out : ∀ y ∉ closedBall (0 : E) (2 * R) \ ball 0 R, gradient χ_R y = 0 := by
    intro y hy
    by_cases hyR : y ∈ ball (0 : E) R
    · have heq : χ_R =ᶠ[𝓝 y] fun _ ↦ (1 : ℝ) :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hyR) fun z hz ↦
          hχR_one (ball_subset_closedBall hz)
      simp [_root_.gradient, heq.fderiv_eq]
    · have hy2R : y ∉ closedBall (0 : E) (2 * R) := fun hb ↦ hy ⟨hb, hyR⟩
      have heq : χ_R =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem (isClosed_closedBall.isOpen_compl.mem_nhds hy2R) fun z hz ↦
          image_eq_zero_of_notMem_tsupport fun hts ↦ hz (hχR_supp hts)
      simp [_root_.gradient, heq.fderiv_eq]
  have hpt3_ae : ∀ᵐ y : E ∂volume, ENNReal.ofReal (W_V y * ‖u y • gradient χ_R y‖ ^ 2) ≤
      ENNReal.ofReal (4 * C₁ * (c_cut + 1) ^ 2) *
        S_ext.indicator (fun y ↦ ENNReal.ofReal (‖y‖ ^ (β_ext - 2) * (u y) ^ 2)) y := by
    filter_upwards [hae_ne0, hsphere_ae] with y _ hy_sph
    by_cases hy_sh : y ∈ closedBall (0 : E) (2 * R) \ closedBall (0 : E) R
    · have hy_ext : y ∈ S_ext := hy_sh.2
      rw [Set.indicator_of_mem hy_ext, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hy_gtR : R < ‖y‖ := not_le.mp (mt mem_closedBall_zero_iff.mpr hy_sh.2)
      have hy_le2R : ‖y‖ ≤ 2 * R := mem_closedBall_zero_iff.mp hy_sh.1
      have hy1 : 1 ≤ ‖y‖ := by linarith
      have hWV_ub : W_V y ≤ C₁ * ‖y‖ ^ β_ext := (hC₁_ext ‖y‖ hy1).2
      have hgR_ub : ‖gradient χ_R y‖ ≤ (c_cut + 1) / R := by
        have hb := hχR_grad y
        rw [show 2 * R - R = R by ring] at hb
        exact hb.trans (div_le_div_of_nonneg_right (by linarith) hR_pos.le)
      have hR_inv_sq : ((c_cut + 1) / R) ^ 2 ≤ 4 * (c_cut + 1) ^ 2 * ‖y‖ ^ (-2 : ℝ) := by
        have h1 : 1 / R ≤ 2 / ‖y‖ := by
          rw [div_le_div_iff₀ hR_pos (by linarith)]; linarith
        have h2 : ((c_cut + 1) / R) ^ 2 ≤ (2 * (c_cut + 1) / ‖y‖) ^ 2 := by
          have hle : (c_cut + 1) / R ≤ 2 * (c_cut + 1) / ‖y‖ := by
            calc (c_cut + 1) / R = (c_cut + 1) * (1 / R) := div_eq_mul_one_div _ _
              _ ≤ (c_cut + 1) * (2 / ‖y‖) := mul_le_mul_of_nonneg_left h1 (by positivity)
              _ = 2 * (c_cut + 1) / ‖y‖ := by ring
          exact pow_le_pow_left₀ (by positivity) hle 2
        refine h2.trans_eq ?_
        rw [div_pow, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, div_eq_mul_inv,
          ← Real.rpow_natCast ‖y‖ 2, ← Real.rpow_neg (by positivity : 0 ≤ ‖y‖)]
        push_cast; ring
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have hrpow_split : ‖y‖ ^ β_ext * ‖y‖ ^ (-2 : ℝ) = ‖y‖ ^ (β_ext - 2) := by
        rw [← Real.rpow_add (by linarith : 0 < ‖y‖)]
        ring_nf
      calc W_V y * ((u y) ^ 2 * ‖gradient χ_R y‖ ^ 2)
          ≤ (C₁ * ‖y‖ ^ β_ext) *
              ((u y) ^ 2 * (4 * (c_cut + 1) ^ 2 * ‖y‖ ^ (-2 : ℝ))) :=
            mul_le_mul hWV_ub
              (mul_le_mul_of_nonneg_left
                ((pow_le_pow_left₀ (norm_nonneg _) hgR_ub 2).trans hR_inv_sq) (sq_nonneg _))
              (by positivity) (by positivity)
        _ = 4 * C₁ * (c_cut + 1) ^ 2 *
              ((‖y‖ ^ β_ext * ‖y‖ ^ (-2 : ℝ)) * (u y) ^ 2) := by ring
        _ = 4 * C₁ * (c_cut + 1) ^ 2 * (‖y‖ ^ (β_ext - 2) * (u y) ^ 2) := by
            rw [hrpow_split]
    · have hg0 : gradient χ_R y = 0 := hgrad_zero_out y fun ⟨h1, h2⟩ ↦
        hy_sh ⟨h1, fun hcl ↦ h2 (hy_sph hcl)⟩
      rw [hg0, smul_zero, norm_zero, sq, mul_zero, mul_zero, ENNReal.ofReal_zero]
      exact zero_le
  have hhardy := setLIntegral_compl_closedBall_rpow_sq_le hn1 hγ_ext_pos hR_pos hq_pos
    (hu_smooth.of_le (by simp)) hu_mem
  have hgrad_u_eq : ∀ y : E,
      ENNReal.ofReal (‖y‖ ^ β_ext * ‖gradient u y‖ ^ 2) =
        ENNReal.ofReal (‖y‖ ^ β_ext) *
          ENNReal.ofReal (‖(b.normed volume ⋆[lsmul ℝ ℝ, volume] gw) y‖ ^ 2) :=
    fun y ↦ by rw [hu_grad y, ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg y) _)]
  have hjensen_ext :
      ∫⁻ y in S_ext, ENNReal.ofReal (‖y‖ ^ β_ext * ‖gradient u y‖ ^ 2) ≤
        ENNReal.ofReal ((2 : ℝ) ^ β_ext * C₁) *
          ∫⁻ x in S_ext_half, ENNReal.ofReal (W_V x) * ENNReal.ofReal (‖gw x‖ ^ 2) := by
    simp_rw [hgrad_u_eq]
    refine setLIntegral_weight_normed_convolution_sq_le b
      isClosed_closedBall.measurableSet.compl isClosed_closedBall.measurableSet.compl
      hWV_meas.ennreal_ofReal hgw_meas fun y hy z hz ↦ ?_
    rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hy
    rw [mem_ball_zero_iff] at hz
    have hyz_gt : R / 2 < ‖y - z‖ := by
      have := norm_sub_norm_le y z; linarith [hb_lt1]
    have hy_le_2yz : ‖y‖ ≤ 2 * ‖y - z‖ := by
      have := norm_sub_norm_le y z; linarith [hb_lt1]
    have hyz1 : 1 ≤ ‖y - z‖ := by linarith
    refine ⟨?_, ?_⟩
    · rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]; linarith [hR_half_eq]
    · rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc ‖y‖ ^ β_ext ≤ (2 * ‖y - z‖) ^ β_ext :=
            Real.rpow_le_rpow (norm_nonneg y) hy_le_2yz hβ_ext_nonneg
        _ = (2 : ℝ) ^ β_ext * ‖y - z‖ ^ β_ext :=
            Real.mul_rpow zero_le_two (norm_nonneg _)
        _ ≤ (2 : ℝ) ^ β_ext * (C₁ * W_V (y - z)) :=
            mul_le_mul_of_nonneg_left ((hC₁_ext ‖y - z‖ hyz1).1) (by positivity)
        _ = ((2 : ℝ) ^ β_ext * C₁) * W_V (y - z) := by ring
  have hout_lint_lt :
      ∫⁻ x in S_ext_half, ENNReal.ofReal (W_V x) * ENNReal.ofReal (‖gw x‖ ^ 2) <
        ENNReal.ofReal η_w := by
    have heq : ∫⁻ x in S_ext_half, ENNReal.ofReal (W_V x) * ENNReal.ofReal (‖gw x‖ ^ 2) =
        ENNReal.ofReal (∫ x in S_ext_half, W_V x * ‖gw x‖ ^ 2) := by
      rw [ofReal_integral_eq_lintegral_ofReal hw_int.integrableOn
        (ae_of_all _ fun _ ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (sq_nonneg _))]
      exact setLIntegral_congr_fun isClosed_closedBall.measurableSet.compl fun x _ ↦
        (ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _)).symm
    rw [heq]
    exact (ENNReal.ofReal_lt_ofReal_iff hη_w).mpr hk_R2
  calc ∫⁻ y : E, ENNReal.ofReal (W_V y * ‖u y • gradient χ_R y‖ ^ 2)
      ≤ ENNReal.ofReal (4 * C₁ * (c_cut + 1) ^ 2) *
          ∫⁻ y in S_ext, ENNReal.ofReal (‖y‖ ^ (β_ext - 2) * (u y) ^ 2) := by
        refine (lintegral_mono_ae hpt3_ae).trans_eq ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_indicator isClosed_closedBall.measurableSet.compl]
    _ ≤ ENNReal.ofReal (4 * C₁ * (c_cut + 1) ^ 2) *
          (ENNReal.ofReal (2 / ((n : ℝ) + β_ext - 2)) ^ (2 : ℝ) *
            (ENNReal.ofReal ((2 : ℝ) ^ β_ext * C₁) *
              ∫⁻ x in S_ext_half, ENNReal.ofReal (W_V x) * ENNReal.ofReal (‖gw x‖ ^ 2))) :=
        mul_le_mul_of_nonneg_left
          (hhardy.trans (mul_le_mul_of_nonneg_left hjensen_ext zero_le)) zero_le
    _ ≤ ENNReal.ofReal K_ext *
          ∫⁻ x in S_ext_half, ENNReal.ofReal (W_V x) * ENNReal.ofReal (‖gw x‖ ^ 2) := by
        rw [← mul_assoc, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ zero_le
        have hsq_ofReal : ENNReal.ofReal (2 / ((n : ℝ) + β_ext - 2)) ^ (2 : ℝ) =
            ENNReal.ofReal ((2 / ((n : ℝ) + β_ext - 2)) ^ 2) := by
          rw [ENNReal.rpow_two, sq, sq, ← ENNReal.ofReal_mul (by positivity)]
        rw [hsq_ofReal, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        linarith
    _ < ENNReal.ofReal K_ext * ENNReal.ofReal η_w :=
        (ENNReal.mul_lt_mul_iff_right (ENNReal.ofReal_pos.mpr hK_ext_pos).ne'
          ENNReal.ofReal_ne_top).mpr hout_lint_lt
    _ ≤ ENNReal.ofReal (ε / 16) := by
        rw [← ENNReal.ofReal_mul hK_ext_pos.le]
        exact ENNReal.ofReal_le_ofReal hK_ext_η

/-- Bound on Piece 4 (`(u_m - c_m) • gradient χ_r`), supported on `closedBall 0 (2r) \ ball 0 r`. -/
private lemma flatOrigin_piece4_bound {n : ℕ} {p r ε η_w C₁ c_cut K_int : ℝ}
    {k_r : ℕ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hn : 0 < n)
    (hr_pos : 0 < r) (_hr_le : r ≤ 1 / 4) (h4r_eq : 4 * r = 1 / ((k_r : ℝ) + 1))
    (hC₁_pos : 0 < C₁) (hc_cut_nn : 0 ≤ c_cut) (hK_int_pos : 0 < K_int)
    (hC₁_int : ∀ r : ℝ, 0 < r → r ≤ 2 →
      r ^ ((p - 2) / (p - 1)) ≤ C₁ * |talentiRadialDeriv n p r| ^ (p - 2) ∧
        |talentiRadialDeriv n p r| ^ (p - 2) ≤ C₁ * r ^ ((p - 2) / (p - 1)))
    (hK_int_ge : C₁ ^ 2 * (c_cut + 1) ^ 2 * 36 * (4 : ℝ) ^ n *
      (4 : ℝ) ^ (-((p - 2) / (p - 1))) ≤ K_int)
    (hK_int_η : K_int * η_w ≤ ε / 16)
    (b : ContDiffBump (0 : EuclideanSpace ℝ (Fin n))) (_hb_lt_r2 : b.rOut < r / 2)
    {χ_r u : EuclideanSpace ℝ (Fin n) → ℝ}
    {gw : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hχr_one : EqOn χ_r 1 (closedBall 0 r)) (hχr_supp : tsupport χ_r ⊆ closedBall 0 (2 * r))
    (hχr_grad : ∀ x : EuclideanSpace ℝ (Fin n), ‖gradient χ_r x‖ ≤ c_cut / (2 * r - r))
    (hu_smooth : ContDiff ℝ ∞ u)
    (hu_grad : ∀ x : EuclideanSpace ℝ (Fin n),
      gradient u x = (b.normed volume ⋆[lsmul ℝ ℝ, volume] gw) x)
    (hgw_meas : AEStronglyMeasurable gw volume)
    (hk_r2 : ∫⁻ y in ball (0 : EuclideanSpace ℝ (Fin n)) (1 / ((k_r : ℝ) + 1)),
      ENNReal.ofReal (|talentiRadialDeriv n p ‖y‖| ^ (p - 2) * ‖gw y‖ ^ 2) <
        ENNReal.ofReal η_w) :
    let c := ⨍ z in ball (0 : EuclideanSpace ℝ (Fin n)) (3 * r), u z ∂volume
    ∫⁻ y : EuclideanSpace ℝ (Fin n),
      ENNReal.ofReal (|talentiRadialDeriv n p ‖y‖| ^ (p - 2) *
        ‖(u y - c) • gradient χ_r y‖ ^ 2) < ENNReal.ofReal (ε / 16) := by
  let E := EuclideanSpace ℝ (Fin n)
  intro c
  have hp1_sub : 0 < p - 1 := sub_pos.mpr hp1
  have : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; exact hn)
  have hae_ne0 : ∀ᵐ y : E ∂volume, y ≠ 0 := by rw [ae_iff]; simp
  let W_V : E → ℝ := fun y ↦ |talentiRadialDeriv n p ‖y‖| ^ (p - 2)
  let β_int : ℝ := (p - 2) / (p - 1)
  have hβ_int_nonpos : β_int ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hp2) hp1_sub.le
  let S_ball3 : Set E := ball (0 : E) (3 * r)
  let S_ball4 : Set E := ball (0 : E) (1 / ((k_r : ℝ) + 1))
  have hgrad_zero_out : ∀ y ∉ closedBall (0 : E) (2 * r) \ ball 0 r, gradient χ_r y = 0 := by
    intro y hy
    by_cases hyr : y ∈ ball (0 : E) r
    · have heq : χ_r =ᶠ[𝓝 y] fun _ ↦ (1 : ℝ) :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hyr) fun z hz ↦
          hχr_one (ball_subset_closedBall hz)
      simp [_root_.gradient, heq.fderiv_eq]
    · have hy2r : y ∉ closedBall (0 : E) (2 * r) := fun hb ↦ hy ⟨hb, hyr⟩
      have heq : χ_r =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem (isClosed_closedBall.isOpen_compl.mem_nhds hy2r) fun z hz ↦
          image_eq_zero_of_notMem_tsupport fun hts ↦ hz (hχr_supp hts)
      simp [_root_.gradient, heq.fderiv_eq]
  have hpt4 : ∀ y : E, ENNReal.ofReal (W_V y * ‖(u y - c) • gradient χ_r y‖ ^ 2) ≤
      ENNReal.ofReal (C₁ * (c_cut + 1) ^ 2 * r ^ (β_int - 2)) *
        S_ball3.indicator (fun y ↦ ENNReal.ofReal ((u y - c) ^ 2)) y := fun y ↦ by
    by_cases hy_sh : y ∈ closedBall (0 : E) (2 * r) \ ball (0 : E) r
    · have hy_b3 : y ∈ S_ball3 :=
        closedBall_subset_ball (by linarith : 2 * r < 3 * r) hy_sh.1
      rw [Set.indicator_of_mem hy_b3, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hy_ge_r : r ≤ ‖y‖ := not_lt.mp (mt mem_ball_zero_iff.mpr hy_sh.2)
      have hy_le_2r : ‖y‖ ≤ 2 * r := mem_closedBall_zero_iff.mp hy_sh.1
      have hy_pos : 0 < ‖y‖ := hr_pos.trans_le hy_ge_r
      have hWV_ub : W_V y ≤ C₁ * r ^ β_int := by
        calc W_V y ≤ C₁ * ‖y‖ ^ β_int := (hC₁_int ‖y‖ hy_pos (by linarith)).2
          _ ≤ C₁ * r ^ β_int := mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos hr_pos hy_ge_r hβ_int_nonpos) hC₁_pos.le
      have hgr_ub : ‖gradient χ_r y‖ ≤ (c_cut + 1) / r := by
        have hb := hχr_grad y
        rw [show 2 * r - r = r by ring] at hb
        exact hb.trans (div_le_div_of_nonneg_right (by linarith) hr_pos.le)
      have hr_sq : r ^ β_int * ((c_cut + 1) / r) ^ 2 = (c_cut + 1) ^ 2 * r ^ (β_int - 2) := by
        rw [div_pow, div_eq_mul_inv, ← Real.rpow_natCast r 2, ← Real.rpow_neg hr_pos.le]
        have hrp : r ^ β_int * r ^ (-(2 : ℕ) : ℝ) = r ^ (β_int - 2) := by
          rw [← Real.rpow_add hr_pos]; ring_nf
        linear_combination (c_cut + 1) ^ 2 * hrp
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      calc W_V y * ((u y - c) ^ 2 * ‖gradient χ_r y‖ ^ 2)
          ≤ (C₁ * r ^ β_int) * ((u y - c) ^ 2 * ((c_cut + 1) / r) ^ 2) :=
            mul_le_mul hWV_ub
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hgr_ub 2)
                (sq_nonneg _)) (by positivity) (by positivity)
        _ = C₁ * (r ^ β_int * ((c_cut + 1) / r) ^ 2) * (u y - c) ^ 2 := by ring
        _ = C₁ * (c_cut + 1) ^ 2 * r ^ (β_int - 2) * (u y - c) ^ 2 := by
            rw [hr_sq]; ring
    · have hg0 : gradient χ_r y = 0 := hgrad_zero_out y hy_sh
      rw [hg0, smul_zero, norm_zero, sq, mul_zero, mul_zero, ENNReal.ofReal_zero]
      exact zero_le
  have hpw_ball := setIntegral_ball_sub_setAverage_sq_le (by positivity : 0 < 3 * r)
    (hu_smooth.of_le (by simp))
  have hint_dev_b3 : IntegrableOn (fun y : E ↦ (u y - c) ^ 2) S_ball3 volume :=
    (((hu_smooth.continuous.sub continuous_const).pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 (3 * r))).mono_set ball_subset_closedBall
  have hint_gu_b3 : IntegrableOn (fun y : E ↦ ‖gradient u y‖ ^ 2) S_ball3 volume := by
    have hgu_cont : Continuous (gradient u) :=
      (InnerProductSpace.toDual ℝ E).symm.continuous.comp
        ((hu_smooth.of_le (by simp)).continuous_fderiv one_ne_zero)
    exact ((hgu_cont.norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 (3 * r))).mono_set ball_subset_closedBall
  have hpw_lint :
      ∫⁻ y in S_ball3, ENNReal.ofReal ((u y - c) ^ 2) ≤
        ENNReal.ofReal ((2 ^ (n + 1) * (3 * r)) ^ 2) *
          ∫⁻ y in S_ball3, ENNReal.ofReal (‖gradient u y‖ ^ 2) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint_dev_b3 (ae_of_all _ fun _ ↦ sq_nonneg _),
      ← ofReal_integral_eq_lintegral_ofReal hint_gu_b3 (ae_of_all _ fun _ ↦ sq_nonneg _),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hpw_ball
  have hjensen_b3 :
      ∫⁻ y in S_ball3, ENNReal.ofReal (‖gradient u y‖ ^ 2) ≤
        ENNReal.ofReal (C₁ * (4 * r) ^ (-β_int)) *
          ∫⁻ x in S_ball4, ENNReal.ofReal (W_V x * ‖gw x‖ ^ 2) := by
    have h1 :
        ∫⁻ y in S_ball3, ENNReal.ofReal (‖gradient u y‖ ^ 2) ≤
          1 * ∫⁻ x in S_ball4, 1 * ENNReal.ofReal (‖gw x‖ ^ 2) := by
      have hlhs_eq : ∫⁻ y in S_ball3, ENNReal.ofReal (‖gradient u y‖ ^ 2) =
          ∫⁻ y in S_ball3, (1 : E → ℝ≥0∞) y *
            ENNReal.ofReal (‖(b.normed volume ⋆[lsmul ℝ ℝ, volume] gw) y‖ ^ 2) :=
        setLIntegral_congr_fun measurableSet_ball fun y _ ↦ by
          rw [hu_grad y, Pi.one_apply, one_mul]
      rw [hlhs_eq]
      refine setLIntegral_weight_normed_convolution_sq_le b
        measurableSet_ball measurableSet_ball measurable_const hgw_meas fun y hy z hz ↦ ?_
      rw [mem_ball_zero_iff] at hy hz
      refine ⟨?_, by simp⟩
      rw [mem_ball_zero_iff, ← h4r_eq]
      have := norm_sub_le y z; linarith
    rw [one_mul] at h1
    refine h1.trans ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono_ae' measurableSet_ball ?_
    filter_upwards [hae_ne0] with x hx0 hx_mem
    rw [one_mul, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hx_lt : ‖x‖ < 4 * r := by rw [h4r_eq]; exact mem_ball_zero_iff.mp hx_mem
    have hlb := (hC₁_int ‖x‖ hx_pos (by linarith)).1
    have hrpow : (4 * r) ^ β_int ≤ ‖x‖ ^ β_int :=
      Real.rpow_le_rpow_of_nonpos hx_pos hx_lt.le hβ_int_nonpos
    have hinv : (4 * r) ^ (-β_int) * (4 * r) ^ β_int = 1 := by
      rw [← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero]
    have h1_le : 1 ≤ C₁ * (4 * r) ^ (-β_int) * W_V x := by
      calc (1 : ℝ) = (4 * r) ^ (-β_int) * (4 * r) ^ β_int := hinv.symm
        _ ≤ (4 * r) ^ (-β_int) * ‖x‖ ^ β_int :=
            mul_le_mul_of_nonneg_left hrpow (by positivity)
        _ ≤ (4 * r) ^ (-β_int) * (C₁ * W_V x) :=
            mul_le_mul_of_nonneg_left hlb (by positivity)
        _ = C₁ * (4 * r) ^ (-β_int) * W_V x := by ring
    calc ‖gw x‖ ^ 2 = 1 * ‖gw x‖ ^ 2 := (one_mul _).symm
      _ ≤ (C₁ * (4 * r) ^ (-β_int) * W_V x) * ‖gw x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h1_le (sq_nonneg _)
      _ = C₁ * (4 * r) ^ (-β_int) * (W_V x * ‖gw x‖ ^ 2) := by ring
  calc ∫⁻ y : E, ENNReal.ofReal (W_V y * ‖(u y - c) • gradient χ_r y‖ ^ 2)
      ≤ ENNReal.ofReal (C₁ * (c_cut + 1) ^ 2 * r ^ (β_int - 2)) *
          ∫⁻ y in S_ball3, ENNReal.ofReal ((u y - c) ^ 2) := by
        refine (lintegral_mono hpt4).trans_eq ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_indicator measurableSet_ball]
    _ ≤ ENNReal.ofReal (C₁ * (c_cut + 1) ^ 2 * r ^ (β_int - 2)) *
          (ENNReal.ofReal ((2 ^ (n + 1) * (3 * r)) ^ 2) *
            (ENNReal.ofReal (C₁ * (4 * r) ^ (-β_int)) *
              ∫⁻ x in S_ball4, ENNReal.ofReal (W_V x * ‖gw x‖ ^ 2))) :=
        mul_le_mul_of_nonneg_left
          (hpw_lint.trans (mul_le_mul_of_nonneg_left hjensen_b3 zero_le)) zero_le
    _ ≤ ENNReal.ofReal K_int *
          ∫⁻ x in S_ball4, ENNReal.ofReal (W_V x * ‖gw x‖ ^ 2) := by
        rw [← mul_assoc, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ zero_le
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h4r_pow : (4 * r) ^ (-β_int) = (4 : ℝ) ^ (-β_int) * r ^ (-β_int) :=
          Real.mul_rpow (by norm_num) hr_pos.le
        have hr_cancel : r ^ (β_int - 2) * r ^ 2 * r ^ (-β_int) = 1 := by
          rw [← Real.rpow_natCast r 2, ← Real.rpow_add hr_pos, ← Real.rpow_add hr_pos]
          have : β_int - 2 + (2 : ℕ) + -β_int = 0 := by push_cast; ring
          rw [this, Real.rpow_zero]
        have h2pow_eq : ((2 : ℝ) ^ (n + 1)) ^ 2 = 4 * (4 : ℝ) ^ n := by
          have h4 : ((2 : ℝ) ^ n) ^ 2 = (4 : ℝ) ^ n := by
            rw [← pow_mul, mul_comm, pow_mul]; norm_num
          rw [← h4, pow_succ]; ring
        have hprod_eq : C₁ * (c_cut + 1) ^ 2 * r ^ (β_int - 2) *
            (2 ^ (n + 1) * (3 * r)) ^ 2 * (C₁ * (4 * r) ^ (-β_int)) =
            C₁ ^ 2 * (c_cut + 1) ^ 2 * 36 * (4 : ℝ) ^ n * (4 : ℝ) ^ (-β_int) := by
          rw [h4r_pow, show (2 ^ (n + 1) * (3 * r)) ^ 2 =
            ((2 : ℝ) ^ (n + 1)) ^ 2 * 9 * r ^ 2 by ring, h2pow_eq]
          linear_combination C₁ ^ 2 * (c_cut + 1) ^ 2 * 36 * (4 : ℝ) ^ n *
            (4 : ℝ) ^ (-β_int) * hr_cancel
        rw [hprod_eq]; exact hK_int_ge
    _ < ENNReal.ofReal K_int * ENNReal.ofReal η_w :=
        (ENNReal.mul_lt_mul_iff_right (ENNReal.ofReal_pos.mpr hK_int_pos).ne'
          ENNReal.ofReal_ne_top).mpr hk_r2
    _ ≤ ENNReal.ofReal (ε / 16) := by
        rw [← ENNReal.ofReal_mul hK_int_pos.le]
        exact ENNReal.ofReal_le_ofReal hK_int_η

/-- Combine the four pieces `e1, e2, e3, e4` of `gradient φ - gw` into the weighted `L²` bound. -/
private lemma flatOrigin_combine_four_pieces_lt {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    {W_V : EuclideanSpace ℝ (Fin n) → ℝ}
    {gφ gw e1 e2 e3 e4 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hWV_meas : Measurable W_V) (hw_nn : ∀ y, 0 ≤ W_V y)
    (hgrad_decomp : ∀ y, gφ y - gw y = e1 y - e2 y + e3 y - e4 y)
    (he1_m : AEStronglyMeasurable e1 volume) (he2_m : AEStronglyMeasurable e2 volume)
    (he3_m : AEStronglyMeasurable e3 volume) (he4_m : AEStronglyMeasurable e4 volume)
    (hint_total : Integrable (fun y ↦ W_V y * ‖gφ y - gw y‖ ^ 2) volume)
    (hI1 : ∫⁻ y, ENNReal.ofReal (W_V y * ‖e1 y‖ ^ 2) < ENNReal.ofReal (ε / 16))
    (hI2 : ∫⁻ y, ENNReal.ofReal (W_V y * ‖e2 y‖ ^ 2) < ENNReal.ofReal (ε / 16))
    (hI3 : ∫⁻ y, ENNReal.ofReal (W_V y * ‖e3 y‖ ^ 2) < ENNReal.ofReal (ε / 16))
    (hI4 : ∫⁻ y, ENNReal.ofReal (W_V y * ‖e4 y‖ ^ 2) < ENNReal.ofReal (ε / 16)) :
    ∫ y : EuclideanSpace ℝ (Fin n), W_V y * ‖gφ y - gw y‖ ^ 2 < ε := by
  let E := EuclideanSpace ℝ (Fin n)
  have hpt_quad : ∀ y : E,
      ENNReal.ofReal (W_V y * ‖gφ y - gw y‖ ^ 2) ≤
        4 * (ENNReal.ofReal (W_V y * ‖e1 y‖ ^ 2) +
          ENNReal.ofReal (W_V y * ‖e2 y‖ ^ 2) +
          ENNReal.ofReal (W_V y * ‖e3 y‖ ^ 2) +
          ENNReal.ofReal (W_V y * ‖e4 y‖ ^ 2)) := fun y ↦ by
    rw [hgrad_decomp y]
    have htri : ‖e1 y - e2 y + e3 y - e4 y‖ ≤ ‖e1 y‖ + ‖e2 y‖ + ‖e3 y‖ + ‖e4 y‖ := by
      have h1 := norm_sub_le (e1 y - e2 y + e3 y) (e4 y)
      have h2 := norm_add_le (e1 y - e2 y) (e3 y)
      have h3 := norm_sub_le (e1 y) (e2 y)
      linarith
    have hquad : ‖e1 y - e2 y + e3 y - e4 y‖ ^ 2 ≤
        4 * (‖e1 y‖ ^ 2 + ‖e2 y‖ ^ 2 + ‖e3 y‖ ^ 2 + ‖e4 y‖ ^ 2) := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖e1 y‖ - ‖e2 y‖), sq_nonneg (‖e1 y‖ - ‖e3 y‖),
        sq_nonneg (‖e1 y‖ - ‖e4 y‖), sq_nonneg (‖e2 y‖ - ‖e3 y‖),
        sq_nonneg (‖e2 y‖ - ‖e4 y‖), sq_nonneg (‖e3 y‖ - ‖e4 y‖)]
    have hmul := mul_le_mul_of_nonneg_left hquad (hw_nn y)
    have hrew : 4 * (ENNReal.ofReal (W_V y * ‖e1 y‖ ^ 2) +
          ENNReal.ofReal (W_V y * ‖e2 y‖ ^ 2) +
          ENNReal.ofReal (W_V y * ‖e3 y‖ ^ 2) +
          ENNReal.ofReal (W_V y * ‖e4 y‖ ^ 2)) =
        ENNReal.ofReal (W_V y * (4 * (‖e1 y‖ ^ 2 + ‖e2 y‖ ^ 2 + ‖e3 y‖ ^ 2 + ‖e4 y‖ ^ 2))) := by
      have hn1 : 0 ≤ W_V y * ‖e1 y‖ ^ 2 := mul_nonneg (hw_nn y) (sq_nonneg _)
      have hn2 : 0 ≤ W_V y * ‖e2 y‖ ^ 2 := mul_nonneg (hw_nn y) (sq_nonneg _)
      have hn3 : 0 ≤ W_V y * ‖e3 y‖ ^ 2 := mul_nonneg (hw_nn y) (sq_nonneg _)
      have hn4 : 0 ≤ W_V y * ‖e4 y‖ ^ 2 := mul_nonneg (hw_nn y) (sq_nonneg _)
      rw [← ENNReal.ofReal_ofNat 4,
        ← ENNReal.ofReal_add hn1 hn2,
        ← ENNReal.ofReal_add (add_nonneg hn1 hn2) hn3,
        ← ENNReal.ofReal_add (add_nonneg (add_nonneg hn1 hn2) hn3) hn4,
        ← ENNReal.ofReal_mul (by norm_num)]
      congr 1; ring
    rw [hrew]
    exact ENNReal.ofReal_le_ofReal hmul
  have hm1 : AEMeasurable (fun y ↦ ENNReal.ofReal (W_V y * ‖e1 y‖ ^ 2)) volume :=
    (hWV_meas.aemeasurable.mul (he1_m.norm.pow 2).aemeasurable).ennreal_ofReal
  have hm2 : AEMeasurable (fun y ↦ ENNReal.ofReal (W_V y * ‖e2 y‖ ^ 2)) volume :=
    (hWV_meas.aemeasurable.mul (he2_m.norm.pow 2).aemeasurable).ennreal_ofReal
  have hm3 : AEMeasurable (fun y ↦ ENNReal.ofReal (W_V y * ‖e3 y‖ ^ 2)) volume :=
    (hWV_meas.aemeasurable.mul (he3_m.norm.pow 2).aemeasurable).ennreal_ofReal
  have hm4 : AEMeasurable (fun y ↦ ENNReal.ofReal (W_V y * ‖e4 y‖ ^ 2)) volume :=
    (hWV_meas.aemeasurable.mul (he4_m.norm.pow 2).aemeasurable).ennreal_ofReal
  have hsum_eq :
      (∫⁻ y : E, ENNReal.ofReal (W_V y * ‖e1 y‖ ^ 2) + ENNReal.ofReal (W_V y * ‖e2 y‖ ^ 2) +
          ENNReal.ofReal (W_V y * ‖e3 y‖ ^ 2) + ENNReal.ofReal (W_V y * ‖e4 y‖ ^ 2)) =
        (∫⁻ y : E, ENNReal.ofReal (W_V y * ‖e1 y‖ ^ 2)) +
          (∫⁻ y : E, ENNReal.ofReal (W_V y * ‖e2 y‖ ^ 2)) +
          (∫⁻ y : E, ENNReal.ofReal (W_V y * ‖e3 y‖ ^ 2)) +
          (∫⁻ y : E, ENNReal.ofReal (W_V y * ‖e4 y‖ ^ 2)) := by
    rw [lintegral_add_right' _ hm4, lintegral_add_right' _ hm3, lintegral_add_right' _ hm2]
  have hlint_lt : ∫⁻ y : E, ENNReal.ofReal (W_V y * ‖gφ y - gw y‖ ^ 2) < ENNReal.ofReal ε := by
    calc ∫⁻ y : E, ENNReal.ofReal (W_V y * ‖gφ y - gw y‖ ^ 2)
        ≤ 4 * ((∫⁻ y : E, ENNReal.ofReal (W_V y * ‖e1 y‖ ^ 2)) +
            (∫⁻ y : E, ENNReal.ofReal (W_V y * ‖e2 y‖ ^ 2)) +
            (∫⁻ y : E, ENNReal.ofReal (W_V y * ‖e3 y‖ ^ 2)) +
            (∫⁻ y : E, ENNReal.ofReal (W_V y * ‖e4 y‖ ^ 2))) := by
          refine (lintegral_mono hpt_quad).trans_eq ?_
          rw [lintegral_const_mul' _ _ (by norm_num), hsum_eq]
      _ < 4 * (ENNReal.ofReal (ε / 16) + ENNReal.ofReal (ε / 16) +
            ENNReal.ofReal (ε / 16) + ENNReal.ofReal (ε / 16)) :=
          (ENNReal.mul_lt_mul_iff_right (by norm_num) (by norm_num)).mpr
            (ENNReal.add_lt_add
              (ENNReal.add_lt_add (ENNReal.add_lt_add hI1 hI2) hI3) hI4)
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_ofNat 4,
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  rw [← ENNReal.ofReal_lt_ofReal_iff hε,
    ofReal_integral_eq_lintegral_ofReal hint_total
      (ae_of_all _ fun y ↦ mul_nonneg (hw_nn y) (sq_nonneg _))]
  exact hlint_lt

/-- Interior shell `L²` convergence of mollified gradients `∇(b_m.normed ⋆ fw) → gw` on
`K_mid = closedBall 0 (2R) \ ball 0 r`. -/
private lemma tendsto_shell_grad_sq_zero {n : ℕ} {r R : ℝ} (hr : 0 < r) (hrR : 2 * r < R)
    {δ_seq : ℕ → ℝ} (hδ_pos : ∀ m, 0 < δ_seq m) (hδ_r2 : ∀ m, δ_seq m < r / 2)
    (hδ_R : ∀ m, δ_seq m < R) (hδ_lim : Tendsto δ_seq atTop (𝓝 0))
    {gw : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hgw_S_mem2 : MemLp ((closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 * R) \
      ball 0 (r / 2)).indicator gw) 2 volume)
    {u_seq : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_grad : ∀ m x, gradient (u_seq m) x =
      (({ rIn := δ_seq m / 2, rOut := δ_seq m, rIn_pos := half_pos (hδ_pos m),
          rIn_lt_rOut := half_lt_self (hδ_pos m) } :
          ContDiffBump (0 : EuclideanSpace ℝ (Fin n))).normed volume ⋆[lsmul ℝ ℝ, volume] gw) x) :
    Tendsto (fun m ↦ ∫ y in closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * R) \ ball 0 r,
      ‖gradient (u_seq m) y - gw y‖ ^ 2) atTop (𝓝 0) := by
  let E := EuclideanSpace ℝ (Fin n)
  let K_mid : Set E := closedBall (0 : E) (2 * R) \ ball 0 r
  let S_mid : Set E := closedBall (0 : E) (3 * R) \ ball 0 (r / 2)
  have hK_mid_cpt : IsCompact K_mid := (isCompact_closedBall 0 (2 * R)).diff isOpen_ball
  let b_seq : ℕ → ContDiffBump (0 : E) := fun m ↦
    ⟨δ_seq m / 2, δ_seq m, half_pos (hδ_pos m), half_lt_self (hδ_pos m)⟩
  have hb_rOut : (fun m ↦ (b_seq m).rOut) = δ_seq := rfl
  have hconv_S_mem2 (m : ℕ) : MemLp
      ((b_seq m).normed volume ⋆[lsmul ℝ ℝ, volume] S_mid.indicator gw) 2 volume :=
    (Lp.memLp (normedBumpLp (by norm_num) (b_seq m) volume
      (hgw_S_mem2.toLp (S_mid.indicator gw)))).ae_eq
      (normedBumpLp_ae_eq_convolution (by norm_num) (b_seq m) hgw_S_mem2)
  have hconv_S_lim : Tendsto (fun m ↦ eLpNorm
      (((b_seq m).normed volume ⋆[lsmul ℝ ℝ, volume] S_mid.indicator gw) - S_mid.indicator gw)
      2 volume) atTop (𝓝 0) :=
    tendsto_eLpNorm_normed_convolution_sub (by norm_num) (hb_rOut ▸ hδ_lim) hgw_S_mem2
  have hsq_lim : Tendsto (fun m ↦
      ‖((hconv_S_mem2 m).sub hgw_S_mem2).toLp
        (((b_seq m).normed volume ⋆[lsmul ℝ ℝ, volume] S_mid.indicator gw) -
          S_mid.indicator gw)‖ ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m ↦
        (eLpNorm (((b_seq m).normed volume ⋆[lsmul ℝ ℝ, volume] S_mid.indicator gw) -
          S_mid.indicator gw) 2 volume).toReal ^ 2) atTop (𝓝 0) := by
      have ht := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hconv_S_lim
      simpa [Function.comp_def] using ht.pow 2
    refine h1.congr fun m ↦ ?_
    rw [Lp.norm_toLp]
  refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun m ↦ ?_) hsq_lim
  have hsq_eq : ‖((hconv_S_mem2 m).sub hgw_S_mem2).toLp
      (((b_seq m).normed volume ⋆[lsmul ℝ ℝ, volume] S_mid.indicator gw) -
        S_mid.indicator gw)‖ ^ 2 =
      ∫ y : E, ‖(((b_seq m).normed volume ⋆[lsmul ℝ ℝ, volume] S_mid.indicator gw) -
        S_mid.indicator gw) y‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [((hconv_S_mem2 m).sub hgw_S_mem2).coeFn_toLp] with y hy
    rw [hy]
  rw [hsq_eq]
  have hK_sub_S : K_mid ⊆ S_mid := fun y ⟨hy1, hy2⟩ ↦
    ⟨closedBall_subset_closedBall (by linarith) hy1,
      fun h ↦ hy2 (ball_subset_ball (by linarith) h)⟩
  have heq_on_K : ∀ y ∈ K_mid,
      ‖gradient (u_seq m) y - gw y‖ ^ 2 =
        ‖(((b_seq m).normed volume ⋆[lsmul ℝ ℝ, volume] S_mid.indicator gw) -
          S_mid.indicator gw) y‖ ^ 2 := fun y hy ↦ by
    rw [hu_grad m y, Pi.sub_apply, Set.indicator_of_mem (hK_sub_S hy)]
    refine congrArg (fun v : E ↦ ‖v - gw y‖ ^ 2)
      (convolution_indicator_eq_of_forall_sub_mem (lsmul ℝ ℝ)
        (f := (b_seq m).normed volume) (g := gw) (s := S_mid) (x := y) ?_).symm
    intro z hz
    rw [(b_seq m).support_normed_eq, mem_ball_zero_iff] at hz
    have hδm_r : δ_seq m < r / 2 := hδ_r2 m
    have hδm_R : δ_seq m < R := hδ_R m
    have hy_le : ‖y‖ ≤ 2 * R := mem_closedBall_zero_iff.mp hy.1
    have hy_ge : r ≤ ‖y‖ := not_lt.mp (mt mem_ball_zero_iff.mpr hy.2)
    refine ⟨mem_closedBall_zero_iff.mpr ?_, fun hlt ↦ ?_⟩
    · calc ‖y - z‖ ≤ ‖y‖ + ‖z‖ := norm_sub_le y z
        _ ≤ 2 * R + R := add_le_add hy_le (hz.trans hδm_R).le
        _ = 3 * R := by ring
    · have hlt' : ‖y - z‖ < r / 2 := mem_ball_zero_iff.mp hlt
      have : ‖y‖ - ‖z‖ ≤ ‖y - z‖ := norm_sub_norm_le y z
      linarith [hz.trans hδm_r]
  rw [setIntegral_congr_fun hK_mid_cpt.isClosed.measurableSet heq_on_K]
  exact setIntegral_le_integral (((hconv_S_mem2 m).sub hgw_S_mem2).integrable_norm_pow
    (by norm_num)) (ae_of_all _ fun _ ↦ sq_nonneg _)

/-- Eventually small `L^q` distance between doubly-truncated mollifications and `fw_lp`. -/
private lemma eventually_flatOrigin_lp_norm_lt {n : ℕ} {q r R η_lp ε : ℝ}
    (hq1 : 1 ≤ q) (hr_pos : 0 < r) (hrR : 2 * r < R)
    (hη_lp_pos : 0 < η_lp) (h5η : 5 * η_lp < ε)
    {χ_r χ_R fw : EuclideanSpace ℝ (Fin n) → ℝ}
    (hχr_cont : Continuous χ_r) (hχr_range : range χ_r ⊆ Icc 0 1)
    (hχr_supp : tsupport χ_r ⊆ closedBall 0 (2 * r))
    (hχR_cont : Continuous χ_R) (hχR_range : range χ_R ⊆ Icc 0 1)
    (hχR_one : EqOn χ_R 1 (closedBall 0 R))
    (hfw_mem : MemLp fw (ENNReal.ofReal q) volume)
    {fw_lp : Lp ℝ (ENNReal.ofReal q) volume}
    (hfw_ae : (fw_lp : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] fw)
    {k_r k_R : ℕ} (h4r_eq : 4 * r = 1 / ((k_r : ℝ) + 1)) (hR_half_eq : R / 2 = (k_R : ℝ) + 1)
    (_hR_pos : 0 < R)
    (hfw_q_int : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ |fw y| ^ q) volume)
    (hk_r3 : ∫⁻ y in ball (0 : EuclideanSpace ℝ (Fin n)) (1 / ((k_r : ℝ) + 1)),
      ENNReal.ofReal (|fw y| ^ q) < ENNReal.ofReal (η_lp ^ q))
    (hk_R3 : ∫ y in (closedBall (0 : EuclideanSpace ℝ (Fin n)) ((k_R : ℝ) + 1))ᶜ,
      |fw y| ^ q < η_lp ^ q)
    {δ_seq : ℕ → ℝ} (hδ_pos : ∀ m, 0 < δ_seq m) (hδ_lim : Tendsto δ_seq atTop (𝓝 0))
    {u_seq : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_eq : ∀ m, u_seq m =
      ({ rIn := δ_seq m / 2, rOut := δ_seq m, rIn_pos := half_pos (hδ_pos m),
          rIn_lt_rOut := half_lt_self (hδ_pos m) } :
          ContDiffBump (0 : EuclideanSpace ℝ (Fin n))).normed volume ⋆[lsmul ℝ ℝ, volume] fw)
    (hu_mem : ∀ m, MemLp (u_seq m) (ENNReal.ofReal q) volume)
    {φ_seq : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ_def : ∀ m y, φ_seq m y =
      χ_R y * u_seq m y - χ_r y * (u_seq m y - ⨍ z in ball 0 (3 * r), u_seq m z ∂volume))
    (hφ_mem : ∀ m, MemLp (φ_seq m) (ENNReal.ofReal q) volume) :
    ∀ᶠ m in atTop, ‖(hφ_mem m).toLp (φ_seq m) - fw_lp‖ < ε := by
  let E := EuclideanSpace ℝ (Fin n)
  have hq_pos : 0 < q := zero_lt_one.trans_le hq1
  let qE : ℝ≥0∞ := ENNReal.ofReal q
  have hqE_fact : Fact ((1 : ℝ≥0∞) ≤ qE) := ⟨ENNReal.one_le_ofReal.mpr hq1⟩
  have hqE_pos : qE ≠ 0 := (ENNReal.ofReal_pos.mpr hq_pos).ne'
  have hqE_top : qE ≠ ⊤ := ENNReal.ofReal_ne_top
  have hη_rpow_inv : (ENNReal.ofReal (η_lp ^ q)) ^ (1 / q) = ENNReal.ofReal η_lp := by
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hη_lp_pos.le q) (by positivity),
      ← Real.rpow_mul hη_lp_pos.le, mul_one_div_cancel hq_pos.ne', Real.rpow_one]
  have hfw_ball4r_lp : eLpNorm fw qE (volume.restrict (ball 0 (4 * r))) ≤ ENNReal.ofReal η_lp := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hqE_pos hqE_top
      (hfw_mem.aestronglyMeasurable.mono_measure Measure.restrict_le_self),
      ENNReal.toReal_ofReal hq_pos.le]
    have hlint_eq : ∫⁻ y in ball (0 : E) (4 * r), ‖fw y‖ₑ ^ q =
        ∫⁻ y in ball (0 : E) (1 / ((k_r : ℝ) + 1)), ENNReal.ofReal (|fw y| ^ q) := by
      rw [h4r_eq]
      refine setLIntegral_congr_fun measurableSet_ball fun y _ ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq_pos.le]
    rw [hlint_eq]
    exact (ENNReal.rpow_le_rpow hk_r3.le (by positivity)).trans_eq hη_rpow_inv
  have hfw_extR_lp : eLpNorm fw qE (volume.restrict (closedBall (0 : E) R)ᶜ) ≤
      ENNReal.ofReal η_lp := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hqE_pos hqE_top
      (hfw_mem.aestronglyMeasurable.mono_measure Measure.restrict_le_self),
      ENNReal.toReal_ofReal hq_pos.le]
    have hsub_ext : (closedBall (0 : E) R)ᶜ ⊆ (closedBall (0 : E) ((k_R : ℝ) + 1))ᶜ :=
      compl_subset_compl.mpr (closedBall_subset_closedBall (by linarith [hR_half_eq, _hR_pos]))
    have hlint_le : ∫⁻ y in (closedBall (0 : E) R)ᶜ, ‖fw y‖ₑ ^ q ≤ ENNReal.ofReal (η_lp ^ q) := by
      calc ∫⁻ y in (closedBall (0 : E) R)ᶜ, ‖fw y‖ₑ ^ q
          ≤ ∫⁻ y in (closedBall (0 : E) ((k_R : ℝ) + 1))ᶜ, ‖fw y‖ₑ ^ q :=
            lintegral_mono_set hsub_ext
        _ = ENNReal.ofReal (∫ y in (closedBall (0 : E) ((k_R : ℝ) + 1))ᶜ, |fw y| ^ q) := by
            rw [ofReal_integral_eq_lintegral_ofReal hfw_q_int.integrableOn
              (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
            refine setLIntegral_congr_fun isClosed_closedBall.measurableSet.compl fun y _ ↦ ?_
            rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq_pos.le]
        _ ≤ ENNReal.ofReal (η_lp ^ q) := ENNReal.ofReal_le_ofReal hk_R3.le
    exact (ENNReal.rpow_le_rpow hlint_le (by positivity)).trans_eq hη_rpow_inv
  let b_seq : ℕ → ContDiffBump (0 : E) := fun m ↦
    ⟨δ_seq m / 2, δ_seq m, half_pos (hδ_pos m), half_lt_self (hδ_pos m)⟩
  have hb_rOut : (fun m ↦ (b_seq m).rOut) = δ_seq := rfl
  have hu_lp_lim : Tendsto (fun m ↦ eLpNorm (u_seq m - fw) qE volume) atTop (𝓝 0) := by
    have ht := tendsto_eLpNorm_normed_convolution_sub hqE_top (hb_rOut ▸ hδ_lim) hfw_mem
    refine ht.congr fun m ↦ ?_
    rw [hu_eq m]
  filter_upwards [hu_lp_lim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη_lp_pos))]
    with m hm_ulp
  let φLp := (hφ_mem m).toLp (φ_seq m)
  have hcoe_sub : ((φLp - fw_lp : Lp ℝ qE volume) : E → ℝ) =ᵐ[volume] φ_seq m - fw := by
    filter_upwards [Lp.coeFn_sub φLp fw_lp, (hφ_mem m).coeFn_toLp, hfw_ae] with y h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3, Pi.sub_apply]
  have htotal_eLp : eLpNorm (φ_seq m - fw) qE volume ≤ ENNReal.ofReal (5 * η_lp) := by
    have hfun : φ_seq m - fw = fun y ↦ (χ_R y * u_seq m y -
        χ_r y * (u_seq m y - ⨍ z in ball (0 : E) (3 * r), u_seq m z ∂volume)) - fw y := by
      ext y; rw [Pi.sub_apply, hφ_def m y]
    rw [hfun]
    exact eLpNorm_doubly_truncated_sub_le hq1 hr_pos hrR hη_lp_pos hχr_cont hχr_range hχr_supp
      hχR_cont hχR_range hχR_one (hu_mem m) hfw_mem hm_ulp.le hfw_ball4r_lp hfw_extR_lp
  rw [Lp.norm_def, eLpNorm_congr_ae hcoe_sub]
  calc (eLpNorm (φ_seq m - fw) qE volume).toReal
      ≤ (ENNReal.ofReal (5 * η_lp)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top htotal_eLp
    _ = 5 * η_lp := ENNReal.toReal_ofReal (by positivity)
    _ < ε := h5η

/-- **Exterior–interior annular cutoff for the subquadratic `D^{1,p}_0` spectral gap**
(`1 < p ≤ 2`, `2 < p*`):
if `w ∈ D^{1,p}_0(ℝⁿ)` has `∫ |V'(‖y‖)|^{p-2} * ‖∇w(y)‖² < ∞`, then `w` can be approximated
simultaneously in `L^{p*}(ℝⁿ)` and in the weighted `L²(|V'|^{p-2})` gradient norm by elements of
`flatOriginSubmodule n` (compactly supported `C¹` functions constant near `0`). -/
theorem exists_flatOrigin_approx_weighted_of_le_two {n : ℕ} {p : ℝ}
    (hp1 : 1 < p) (hp2 : p ≤ 2) (hpn : p < n) (hps2 : 2 < sobolevConjugate n p)
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)]
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (sobolevConjugate n p))]
    (w : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p))
    (hw_int : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      |talentiRadialDeriv n p ‖y‖| ^ (p - 2) *
        ‖(w : Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p)
          ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
            (⊤ : Opens (EuclideanSpace ℝ (Fin n))))) y‖ ^ 2) volume)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : flatOriginSubmodule n,
      ‖((φ.2.1.continuous.memLp_of_hasCompactSupport
          (μ := volume) (p := ENNReal.ofReal (sobolevConjugate n p)) φ.2.2.1).toLp φ.1) -
        (Lp.LpToLpOfMeasureLeSMul (p := ENNReal.ofReal (sobolevConjugate n p))
          ENNReal.one_ne_top (by
            rw [one_smul, Opens.coe_top, Measure.restrict_univ])
          (D1p0.sobolevEmbeddingL
            (sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_one.trans hp1) hpn) w))‖ < ε ∧
      ∫ y : EuclideanSpace ℝ (Fin n),
        |talentiRadialDeriv n p ‖y‖| ^ (p - 2) *
          ‖gradient φ.1 y - (w.1 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) y‖ ^ 2 <
        ε := by
  let E := EuclideanSpace ℝ (Fin n)
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hp1_sub : 0 < p - 1 := sub_pos.mpr hp1
  have hnp_sub : 0 < (n : ℝ) - p := sub_pos.mpr hpn
  have hn1 : 1 ≤ n := by exact_mod_cast (hp0.trans hpn)
  let q : ℝ := sobolevConjugate n p
  have hq1 : 1 ≤ q := by linarith
  have hq_pos : 0 < q := by linarith
  let qE : ℝ≥0∞ := ENNReal.ofReal q
  have hqE_pos : qE ≠ 0 := (ENNReal.ofReal_pos.mpr hq_pos).ne'
  have hqE_top : qE ≠ ⊤ := ENNReal.ofReal_ne_top
  let hexp := sobolevConjugate_inv_add_finrank_inv_of_pos hp0 hpn
  let fw_lp := Lp.LpToLpOfMeasureLeSMul (p := qE) ENNReal.one_ne_top
    (by rw [one_smul, Opens.coe_top, Measure.restrict_univ]) (D1p0.sobolevEmbeddingL hexp w)
  let fw : E → ℝ := D1p0.sobolevEmbeddingL hexp w
  let gw : E → E := w.1
  have hfw_ae : (fw_lp : E → ℝ) =ᵐ[volume] fw :=
    Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top
      (by rw [one_smul, Opens.coe_top, Measure.restrict_univ]) (D1p0.sobolevEmbeddingL hexp w)
  have hfw_mem : MemLp fw qE volume :=
    (Lp.memLp (D1p0.sobolevEmbeddingL hexp w)).mono_measure volume_le_restrict_top_sub'
  have hgw_meas : AEStronglyMeasurable gw volume :=
    (Lp.aestronglyMeasurable w.1).mono_measure volume_le_restrict_top_sub'
  let W_V : E → ℝ := fun y ↦ |talentiRadialDeriv n p ‖y‖| ^ (p - 2)
  have hw_nn : ∀ y : E, 0 ≤ W_V y := fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hV_grad_cont : Continuous (gradient (talentiProfile p) : E → E) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp
      ((contDiff_talentiProfile (n := n) hp1).continuous_fderiv one_ne_zero)
  have hWV_cont_ne : ContinuousOn W_V {(0 : E)}ᶜ := by
    have hc : Continuous (fun y : E ↦ |talentiRadialDeriv n p ‖y‖|) :=
      (funext fun y ↦ (norm_gradient_talentiProfile hp1 hpn y).symm) ▸ hV_grad_cont.norm
    exact hc.continuousOn.rpow_const fun y hy ↦
      Or.inl (abs_talentiRadialDeriv_pos hp1 hpn (norm_pos_iff.mpr hy)).ne'
  have hWV_meas : Measurable W_V := by
    have hc : Continuous (fun y : E ↦ |talentiRadialDeriv n p ‖y‖|) :=
      (funext fun y ↦ (norm_gradient_talentiProfile hp1 hpn y).symm) ▸ hV_grad_cont.norm
    exact hc.measurable.pow_const (p - 2)
  obtain ⟨C₁, hC₁_pos, hC₁_ext, hC₁_int, -⟩ := exists_talenti_weight_bounds hp1 hpn hps2
  obtain ⟨c_cut, hc_cut_nn, hcut_all⟩ := exists_forall_contDiff_cutoff_closedBall (E := E)
  let β_int : ℝ := (p - 2) / (p - 1)
  let β_ext : ℝ := -((n : ℝ) - 1) * (p - 2) / (p - 1)
  let K_int : ℝ := C₁ ^ 2 * (c_cut + 1) ^ 2 * 36 * (4 : ℝ) ^ n * (4 : ℝ) ^ (-β_int) + 1
  let K_ext : ℝ := 4 * C₁ ^ 2 * (c_cut + 1) ^ 2 * (2 / ((n : ℝ) + β_ext - 2)) ^ 2 *
    (2 : ℝ) ^ β_ext + 1
  have hK_int_pos : 0 < K_int := by dsimp [K_int]; positivity
  have hK_ext_pos : 0 < K_ext := by dsimp [K_ext]; positivity
  have hfw_q_int : Integrable (fun y : E ↦ |fw y| ^ q) volume := by
    have hi := hfw_mem.integrable_norm_rpow hqE_pos hqE_top
    rw [ENNReal.toReal_ofReal hq_pos.le] at hi
    exact hi.congr (ae_of_all _ fun y ↦ by dsimp only; rw [Real.norm_eq_abs])
  let η_w : ℝ := ε / (64 * max K_int K_ext)
  have hη_w_pos : 0 < η_w := div_pos hε (by positivity)
  let η_lp : ℝ := ε / 8
  have hη_lp_pos : 0 < η_lp := by dsimp [η_lp]; positivity
  have hn_pos : 0 < n := by exact_mod_cast (hp0.trans hpn)
  obtain ⟨k_r, hk_r1, hk_r2, hk_r3⟩ :=
    exists_interior_tail_radius hn_pos hη_w_pos hη_lp_pos hq_pos hw_int hw_nn hfw_q_int
  let r : ℝ := 1 / (4 * ((k_r : ℝ) + 1))
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hr_le : r ≤ 1 / 4 := by
    dsimp [r]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (16 : ℝ) ≤ k_r := by exact_mod_cast hk_r1
    linarith
  have h4r_eq : 4 * r = 1 / ((k_r : ℝ) + 1) := by dsimp [r]; field_simp
  obtain ⟨k_R, hk_R1, hk_R2, hk_R3⟩ :=
    exists_exterior_tail_radius hη_w_pos hη_lp_pos hq_pos hw_int hfw_q_int
  let R : ℝ := 2 * ((k_R : ℝ) + 1)
  have hR_ge4 : 4 ≤ R := by
    dsimp [R]; have : (4 : ℝ) ≤ k_R := by exact_mod_cast hk_R1
    linarith
  have hR_pos : 0 < R := by linarith
  have hrR : 2 * r < R := by linarith
  have hR_half_eq : R / 2 = (k_R : ℝ) + 1 := by dsimp [R]; ring
  obtain ⟨χ_r, hχr_smooth, hχr_range, hχr_one, hχr_supp, hχr_grad, -⟩ :=
    hcut_all 0 hr_pos.le (by linarith : r < 2 * r)
  obtain ⟨χ_R, hχR_smooth, hχR_range, hχR_one, hχR_supp, hχR_grad, -⟩ :=
    hcut_all 0 hR_pos.le (by linarith : R < 2 * R)
  let δ_seq : ℕ → ℝ := fun m ↦ (r / 4) / ((m : ℝ) + 1)
  have hδ_pos (m : ℕ) : 0 < δ_seq m := by dsimp [δ_seq]; positivity
  have hδ_lt_r2 (m : ℕ) : δ_seq m < r / 2 := by
    dsimp [δ_seq]
    calc (r / 4) / ((m : ℝ) + 1) ≤ (r / 4) / 1 :=
          div_le_div_of_nonneg_left (by positivity) one_pos
            (by linarith [Nat.cast_nonneg (α := ℝ) m])
      _ < r / 2 := by linarith
  have hδ_lt1 (m : ℕ) : δ_seq m < 1 := (hδ_lt_r2 m).trans_le (by linarith)
  have hδ_lim : Tendsto δ_seq atTop (𝓝 0) := by
    simpa [δ_seq, div_eq_mul_inv] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (r / 4)
  let b_seq : ℕ → ContDiffBump (0 : E) := fun m ↦
    ⟨δ_seq m / 2, δ_seq m, half_pos (hδ_pos m), half_lt_self (hδ_pos m)⟩
  have hb_rOut : (fun m ↦ (b_seq m).rOut) = δ_seq := rfl
  let u_seq : ℕ → E → ℝ := fun m ↦ (b_seq m).normed volume ⋆[lsmul ℝ ℝ, volume] fw
  let c_seq : ℕ → ℝ := fun m ↦ ⨍ z in ball (0 : E) (3 * r), u_seq m z ∂volume
  let φ_seq : ℕ → E → ℝ := fun m y ↦ χ_R y * u_seq m y - χ_r y * (u_seq m y - c_seq m)
  have hu_props (m : ℕ) := gradient_normed_convolution_d1p0 hp1 hpn w (b_seq m)
  have hφ_props (m : ℕ) := flatOrigin_doubly_truncated_props hr_pos hrR hχr_smooth hχR_smooth
    (hu_props m).1 hχr_one hχr_supp hχR_one hχR_supp (c := c_seq m)
  have hlp_small : ∀ᶠ m in atTop,
      ‖(((hφ_props m).1.1.continuous.memLp_of_hasCompactSupport
          (μ := volume) (p := qE) (hφ_props m).1.2.1).toLp (φ_seq m)) - fw_lp‖ < ε :=
    eventually_flatOrigin_lp_norm_lt hq1 hr_pos hrR hη_lp_pos (by dsimp [η_lp]; linarith)
      hχr_smooth.continuous hχr_range hχr_supp hχR_smooth.continuous hχR_range hχR_one
      hfw_mem hfw_ae h4r_eq hR_half_eq hR_pos hfw_q_int hk_r3 hk_R3 hδ_pos hδ_lim
      (fun _ ↦ rfl) (fun m ↦ (hu_props m).2.1) (fun _ _ ↦ rfl)
      (fun m ↦ (hφ_props m).1.1.continuous.memLp_of_hasCompactSupport (hφ_props m).1.2.1)
  have hgrad_small : ∀ᶠ m in atTop,
      ∫ y : E, W_V y * ‖gradient (φ_seq m) y - gw y‖ ^ 2 < ε := by
    let K_mid : Set E := closedBall (0 : E) (2 * R) \ ball 0 r
    let S_mid : Set E := closedBall (0 : E) (3 * R) \ ball 0 (r / 2)
    have hK_mid_cpt : IsCompact K_mid := (isCompact_closedBall 0 (2 * R)).diff isOpen_ball
    have hS_mid_cpt : IsCompact S_mid := (isCompact_closedBall 0 (3 * R)).diff isOpen_ball
    have hS_mid_meas : MeasurableSet S_mid := hS_mid_cpt.isClosed.measurableSet
    have hS_sub_ne : S_mid ⊆ {(0 : E)}ᶜ := fun y hy h0 ↦ by
      rw [mem_singleton_iff] at h0; subst h0
      exact hy.2 (mem_ball_zero_iff.mpr (by rw [norm_zero]; exact half_pos hr_pos))
    obtain ⟨M_K, hMK_ub⟩ := hK_mid_cpt.exists_bound_of_continuousOn
      (hWV_cont_ne.mono fun y hy h0 ↦ by
        rw [mem_singleton_iff] at h0; subst h0
        exact hy.2 (mem_ball_zero_iff.mpr (by rw [norm_zero]; exact hr_pos)))
    have hMK_pos : 0 < max M_K 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hgw_S_mem2 : MemLp (S_mid.indicator gw) 2 volume := by
      have : Nontrivial E :=
        Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; exact hn_pos)
      have hS_nonempty : S_mid.Nonempty := by
        obtain ⟨e₀, he₀⟩ := exists_norm_eq E hr_pos.le
        refine ⟨e₀, ?_, ?_⟩
        · rw [mem_closedBall_zero_iff, he₀]; linarith
        · rw [mem_ball_zero_iff, he₀]; linarith
      obtain ⟨y_min, hy_min_S, hy_min_lb⟩ :=
        hS_mid_cpt.exists_isMinOn hS_nonempty (hWV_cont_ne.mono hS_sub_ne)
      have hmS_pos : 0 < W_V y_min :=
        Real.rpow_pos_of_pos
          (abs_talentiRadialDeriv_pos hp1 hpn (norm_pos_iff.mpr (hS_sub_ne hy_min_S))) _
      refine (memLp_two_iff_integrable_sq_norm (hgw_meas.indicator hS_mid_meas)).mpr ?_
      refine (hw_int.const_mul (W_V y_min)⁻¹).mono'
        ((hgw_meas.indicator hS_mid_meas).norm.pow 2) (ae_of_all _ fun y ↦ ?_)
      by_cases hy : y ∈ S_mid
      · rw [Set.indicator_of_mem hy, Real.norm_of_nonneg (sq_nonneg _)]
        have hlb : W_V y_min ≤ W_V y := hy_min_lb hy
        calc ‖gw y‖ ^ 2 = (W_V y_min)⁻¹ * (W_V y_min * ‖gw y‖ ^ 2) := by
              rw [inv_mul_cancel_left₀ hmS_pos.ne']
          _ ≤ (W_V y_min)⁻¹ * (W_V y * ‖gw y‖ ^ 2) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlb (sq_nonneg _))
                (inv_nonneg.mpr hmS_pos.le)
      · rw [Set.indicator_of_notMem hy, norm_zero, sq, mul_zero,
          Real.norm_of_nonneg (by positivity)]
        exact mul_nonneg (inv_nonneg.mpr hmS_pos.le) (mul_nonneg (hw_nn y) (sq_nonneg _))
    have hmid_lim : Tendsto (fun m ↦ ∫ y in K_mid, ‖gradient (u_seq m) y - gw y‖ ^ 2)
        atTop (𝓝 0) :=
      tendsto_shell_grad_sq_zero hr_pos hrR hδ_pos hδ_lt_r2
        (fun m ↦ (hδ_lt1 m).trans_le (by linarith)) hδ_lim hgw_S_mem2
        (fun m x ↦ (hu_props m).2.2 x)
    have hev_mid := hmid_lim.eventually
      (gt_mem_nhds (div_pos (by positivity : 0 < ε / 16) hMK_pos))
    filter_upwards [hev_mid] with m hm_mid
    let g_u : E → E := gradient (u_seq m)
    let g_R : E → E := gradient χ_R
    let g_r : E → E := gradient χ_r
    let e1 : E → E := fun y ↦ (χ_R y - χ_r y) • (g_u y - gw y)
    let e2 : E → E := fun y ↦ (1 - (χ_R y - χ_r y)) • gw y
    let e3 : E → E := fun y ↦ u_seq m y • g_R y
    let e4 : E → E := fun y ↦ (u_seq m y - c_seq m) • g_r y
    have hgrad_decomp (y : E) : gradient (φ_seq m) y - gw y = e1 y - e2 y + e3 y - e4 y := by
      have hφg := (hφ_props m).2.1 y
      change gradient (φ_seq m) y =
        (χ_R y - χ_r y) • g_u y + u_seq m y • g_R y - (u_seq m y - c_seq m) • g_r y at hφg
      rw [hφg]
      have halg : ∀ (a : ℝ) (gu gw' v3 v4 : E),
          (a • gu + v3 - v4) - gw' = a • (gu - gw') - (1 - a) • gw' + v3 - v4 := by
        intro a gu gw' v3 v4; rw [smul_sub, sub_smul, one_smul]; abel
      exact halg (χ_R y - χ_r y) (g_u y) (gw y) (e3 y) (e4 y)
    have hMK_ub' : ∀ y ∈ K_mid, W_V y ≤ max M_K 1 := fun y hy ↦ by
      have hb := hMK_ub y hy
      rw [Real.norm_of_nonneg (hw_nn y)] at hb
      exact hb.trans (le_max_left _ _)
    have hgu_cont : Continuous g_u :=
      (InnerProductSpace.toDual ℝ E).symm.continuous.comp
        (((hu_props m).1.of_le (by simp)).continuous_fderiv one_ne_zero)
    have hgw_K : IntegrableOn (fun y : E ↦ ‖gw y‖ ^ 2) K_mid volume := by
      have hK_sub_S : K_mid ⊆ S_mid := fun y ⟨hy1, hy2⟩ ↦
        ⟨closedBall_subset_closedBall (by linarith) hy1,
          fun h ↦ hy2 (ball_subset_ball (by linarith) h)⟩
      exact ((hgw_S_mem2.integrable_norm_pow (by norm_num)).integrableOn.mono_set
        hK_sub_S).congr_fun
        (fun y hy ↦ by dsimp only; rw [Set.indicator_of_mem (hK_sub_S hy)])
        hK_mid_cpt.isClosed.measurableSet
    have hI1 : ∫⁻ y : E, ENNReal.ofReal (W_V y * ‖e1 y‖ ^ 2) < ENNReal.ofReal (ε / 16) :=
      flatOrigin_piece1_bound hMK_pos hχr_range hχr_supp hχr_one hχR_range hχR_supp hχR_one
        hrR hMK_ub' hgu_cont hgw_meas hgw_K hm_mid
    have h2η : 2 * η_w ≤ ε / 16 := by
      have hmax1 : 1 ≤ max K_int K_ext :=
        (by dsimp [K_int]; linarith [show 0 ≤ C₁ ^ 2 * (c_cut + 1) ^ 2 * 36 *
          (4 : ℝ) ^ n * (4 : ℝ) ^ (-β_int) by positivity] : 1 ≤ K_int).trans (le_max_left _ _)
      dsimp [η_w]; rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have hI2 : ∫⁻ y : E, ENNReal.ofReal (W_V y * ‖e2 y‖ ^ 2) < ENNReal.ofReal (ε / 16) :=
      flatOrigin_piece2_bound h4r_eq hR_half_eq hR_pos hrR hη_w_pos h2η hχr_range hχr_supp
        hχR_range hχR_one hWV_meas hw_nn hgw_meas hw_int hk_r2 hk_R2
    have hK_ext_η : K_ext * η_w ≤ ε / 16 := by
      have hle_max : K_ext ≤ max K_int K_ext := le_max_right _ _
      have hpos_max : 0 < max K_int K_ext := hK_ext_pos.trans_le hle_max
      dsimp [η_w]
      calc K_ext * (ε / (64 * max K_int K_ext))
          ≤ max K_int K_ext * (ε / (64 * max K_int K_ext)) :=
            mul_le_mul_of_nonneg_right hle_max (by positivity)
        _ = ε / 64 := by field_simp [hpos_max.ne']
        _ ≤ ε / 16 := by linarith
    have hK_int_η : K_int * η_w ≤ ε / 16 := by
      have hle_max : K_int ≤ max K_int K_ext := le_max_left _ _
      have hpos_max : 0 < max K_int K_ext := hK_int_pos.trans_le hle_max
      dsimp [η_w]
      calc K_int * (ε / (64 * max K_int K_ext))
          ≤ max K_int K_ext * (ε / (64 * max K_int K_ext)) :=
            mul_le_mul_of_nonneg_right hle_max (by positivity)
        _ = ε / 64 := by field_simp [hpos_max.ne']
        _ ≤ ε / 16 := by linarith
    have hI3 : ∫⁻ y : E, ENNReal.ofReal (W_V y * ‖e3 y‖ ^ 2) < ENNReal.ofReal (ε / 16) :=
      flatOrigin_piece3_bound hp1 hp2 hpn hps2 hR_pos hR_ge4 hR_half_eq hη_w_pos hC₁_pos
        hc_cut_nn hK_ext_pos hC₁_ext (by dsimp [K_ext]; linarith) hK_ext_η (b_seq m)
        (hδ_lt1 m) hχR_one hχR_supp hχR_grad (hu_props m).1 (hu_props m).2.1 (hu_props m).2.2
        hgw_meas hw_int hk_R2
    have hI4 : ∫⁻ y : E, ENNReal.ofReal (W_V y * ‖e4 y‖ ^ 2) < ENNReal.ofReal (ε / 16) :=
      flatOrigin_piece4_bound hp1 hp2 hn_pos hr_pos hr_le h4r_eq hC₁_pos hc_cut_nn hK_int_pos
        hC₁_int (by dsimp [K_int]; linarith) hK_int_η (b_seq m) (hδ_lt_r2 m) hχr_one hχr_supp
        hχr_grad (hu_props m).1 (hu_props m).2.2 hgw_meas hk_r2
    have hgφ_meas : AEStronglyMeasurable (gradient (φ_seq m)) volume :=
      ((InnerProductSpace.toDual ℝ E).symm.continuous.comp
        ((hφ_props m).1.1.continuous_fderiv one_ne_zero)).aestronglyMeasurable
    have hint_total := integrable_weighted_sub_sq' hp1 hpn hgφ_meas hgw_meas
      (integrable_weighted_grad_sq_of_mem_flatOriginSubmodule hp1 hpn (hφ_props m).1) hw_int
    have hgu_m : AEStronglyMeasurable g_u volume := hgu_cont.aestronglyMeasurable
    have he1_m : AEStronglyMeasurable e1 volume :=
      (hχR_smooth.sub hχr_smooth).continuous.aestronglyMeasurable.smul (hgu_m.sub hgw_meas)
    have he2_m : AEStronglyMeasurable e2 volume :=
      (contDiff_const.sub (hχR_smooth.sub hχr_smooth)).continuous.aestronglyMeasurable.smul hgw_meas
    have he3_m : AEStronglyMeasurable e3 volume :=
      ((hu_props m).1.continuous.smul
        ((InnerProductSpace.toDual ℝ E).symm.continuous.comp
          ((hχR_smooth.of_le (by simp)).continuous_fderiv one_ne_zero))).aestronglyMeasurable
    have he4_m : AEStronglyMeasurable e4 volume :=
      (((hu_props m).1.continuous.sub continuous_const).smul
        ((InnerProductSpace.toDual ℝ E).symm.continuous.comp
          ((hχr_smooth.of_le (by simp)).continuous_fderiv one_ne_zero))).aestronglyMeasurable
    exact flatOrigin_combine_four_pieces_lt hε hWV_meas hw_nn hgrad_decomp
      he1_m he2_m he3_m he4_m hint_total hI1 hI2 hI3 hI4
  obtain ⟨m, hm_lp, hm_grad⟩ := (hlp_small.and hgrad_small).exists
  exact ⟨⟨φ_seq m, (hφ_props m).1⟩, hm_lp, hm_grad⟩

end TauCeti
