module

public import PaperLib.Geometry.MeanCurvatureBernstein.HarmonicBlowup
import PaperLib.Geometry.MeanCurvatureBernstein.HeightBound
import PaperLib.Geometry.MeanCurvatureBernstein.TiltCaccioppoli
import TauCeti.Analysis.InnerProductSpace.Harmonic.Weyl
import TauCeti.Analysis.Sobolev.W1p.LocalCompactness
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# De Giorgi Single-Scale Tilt-Excess Decay

This module proves De Giorgi's single-scale tilt-excess decay theorem (`exists_tiltExcess_decay`)
for global perimeter minimizers `s ⊆ ℝ^{n+1}` (`n ≥ 1`), combining the Lipschitz graph
approximation (`LipschitzGraphApprox`) with the harmonic blow-up primitives (`HarmonicBlowup`),
local Rellich–Kondrachov compactness (`W1p.isCompactOperator_valueL_restrictL`), Weyl's lemma
(`WeaklyHarmonicOn.exists_harmonicOnNhd_ae_eq`), and the tilt-excess Caccioppoli inequality
(`exists_caccioppoli_tiltExcess`).
-/

public section

open Filter InnerProductSpace MeasureTheory Metric Module Set Topology TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient NNReal RealInnerProductSpace

namespace TauCeti

open PaperLib.Geometry.MeanCurvatureBernstein

section ExcessDecay

/-- Unit normal to the tilted hyperplane of slope `q = √E • p` satisfies `‖ν‖ = 1` and
`‖ν - eLast n‖ ≤ C_p * √E` whenever `‖p‖ ≤ C_p`. -/
private lemma unitGraphNormal_dist_le {n : ℕ} {E C_p : ℝ} {p : EuclideanSpace ℝ (Fin n)}
    (hCp : 0 ≤ C_p) (hp : ‖p‖ ≤ C_p) :
    let q : EuclideanSpace ℝ (Fin n) := Real.sqrt E • p
    let ν : EuclideanSpace ℝ (Fin (n + 1)) :=
      (Real.sqrt (1 + ‖q‖ ^ 2))⁻¹ • graphSplitCLE n (-q, 1)
    ‖ν‖ = 1 ∧ ‖ν - eLast n‖ ≤ C_p * Real.sqrt E := by
  intro q ν
  set d := Real.sqrt (1 + ‖q‖ ^ 2)
  have hd1 : 1 ≤ d := Real.one_le_sqrt.mpr (by linarith [sq_nonneg ‖q‖])
  have hd_pos : 0 < d := by linarith
  have hunit : ‖ν‖ = 1 := by
    dsimp only [ν]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hd_pos.le)]
    have hnorm : ‖graphSplitCLE n (-q, 1)‖ = d := by
      have hsq : ‖graphSplitCLE n (-q, 1)‖ ^ 2 = 1 + ‖q‖ ^ 2 := by
        rw [norm_sq_eq_projInit_add_last, projInit_graphSplitCLE, graphSplitCLE_last,
          norm_neg, one_pow]; ring
      rw [← Real.sqrt_sq (norm_nonneg _), hsq]
    rw [hnorm, inv_mul_cancel₀ hd_pos.ne']
  refine ⟨hunit, ?_⟩
  have hinner : ⟪ν, eLast n⟫ = d⁻¹ := by
    rw [inner_eLast_right]
    change (d⁻¹ • graphSplitCLE n (-q, 1)) (Fin.last n) = d⁻¹
    rw [PiLp.smul_apply, graphSplitCLE_last, smul_eq_mul, mul_one]
  have hsq : ‖ν - eLast n‖ ^ 2 = 2 * (1 - d⁻¹) := by
    rw [norm_sub_sq_real, hunit, norm_eLast n, hinner]; ring
  have h1_sub : 2 * (1 - d⁻¹) ≤ ‖q‖ ^ 2 := by
    have hd_sq : d ^ 2 = 1 + ‖q‖ ^ 2 := Real.sq_sqrt (by positivity)
    have hfac : (1 - d⁻¹) * (d * (d + 1)) = ‖q‖ ^ 2 := by
      field_simp [hd_pos.ne']; linarith
    have hden : 2 ≤ d * (d + 1) := by nlinarith
    nlinarith
  have hq_norm : ‖q‖ = Real.sqrt E * ‖p‖ := by
    dsimp only [q]; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hsq2 : ‖ν - eLast n‖ ^ 2 ≤ (C_p * Real.sqrt E) ^ 2 := by
    calc ‖ν - eLast n‖ ^ 2 ≤ ‖q‖ ^ 2 := by linarith
      _ = (‖p‖ * Real.sqrt E) ^ 2 := by rw [hq_norm]; ring
      _ ≤ (C_p * Real.sqrt E) ^ 2 :=
          pow_le_pow_left₀ (by positivity)
            (mul_le_mul_of_nonneg_right hp (Real.sqrt_nonneg _)) 2
  nlinarith [norm_nonneg (ν - eLast n), mul_nonneg hCp (Real.sqrt_nonneg E)]

/-- Splits the `L²` distance from the normalized blow-up `vk` to the tangent affine function of
`h_lim` into the `L²` convergence error `‖wk_res - v‖²` and the quadratic Taylor remainder. -/
private lemma setIntegral_blowup_sub_affine_sq_le {n : ℕ} (hn : 1 ≤ n)
    {B38 : Opens (EuclideanSpace ℝ (Fin n))}
    (hB38 : (B38 : Set _) = ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 8))
    {r C_p : ℝ} (hr_pos : 0 < r) (hr12 : r ≤ 1 / 12)
    {vk h_lim : EuclideanSpace ℝ (Fin n) → ℝ}
    (hvk_cont : Continuous vk)
    {wk_res v : Lp ℝ 2 (volume.restrict (B38 : Set (EuclideanSpace ℝ (Fin n))))}
    (hvk_ae_T : vk =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) r)]
      (wk_res : EuclideanSpace ℝ (Fin n) → ℝ))
    (hh_ae_v : h_lim =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) r)]
      (v : EuclideanSpace ℝ (Fin n) → ℝ))
    (hh_harm : HarmonicOnNhd h_lim (ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 8)))
    (htaylor_bd : ∀ {ρ : ℝ}, 0 < ρ → ρ ≤ 1 / 8 →
      ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) ρ,
        |h_lim y - h_lim 0 - ⟪gradient h_lim 0, y⟫| ≤ C_p * ρ ^ 2) :
    ∫ x' in ball (0 : EuclideanSpace ℝ (Fin n)) r,
        (vk x' - h_lim 0 - ⟪gradient h_lim 0, x'⟫) ^ 2 ≤
      2 * ‖wk_res - v‖ ^ 2 +
        2 * (volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) * r ^ n * (C_p * r ^ 2) ^ 2) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  set a : ℝ := h_lim 0
  set p : EuclideanSpace ℝ (Fin n) := gradient h_lim 0
  have hBr_sub38 : ball (0 : EuclideanSpace ℝ (Fin n)) r ⊆ (B38 : Set _) := by
    rw [hB38]; exact ball_subset_ball (by linarith)
  have hcont_vk : Continuous (fun x' ↦ (vk x' - a - ⟪p, x'⟫) ^ 2) :=
    ((hvk_cont.sub continuous_const).sub (continuous_const.inner continuous_id)).pow 2
  have hvk_int : IntegrableOn (fun x' ↦ (vk x' - a - ⟪p, x'⟫) ^ 2)
      (ball (0 : EuclideanSpace ℝ (Fin n)) r) volume :=
    (hcont_vk.continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) r)).mono_set ball_subset_closedBall
  have hdiff_int : IntegrableOn (fun x' ↦ ‖(wk_res - v) x'‖ ^ 2)
      (ball (0 : EuclideanSpace ℝ (Fin n)) r) volume :=
    IntegrableOn.mono_set ((Lp.memLp (wk_res - v)).integrable_norm_pow two_ne_zero) hBr_sub38
  have hrem_int : IntegrableOn (fun x' ↦ (h_lim x' - a - ⟪p, x'⟫) ^ 2)
      (ball (0 : EuclideanSpace ℝ (Fin n)) r) volume := by
    have hcont_h : ContinuousOn (fun x' ↦ (h_lim x' - a - ⟪p, x'⟫) ^ 2)
        (closedBall (0 : EuclideanSpace ℝ (Fin n)) r) :=
      (((hh_harm.continuousOn.mono (closedBall_subset_ball (by linarith))).sub
        continuousOn_const).sub (continuous_const.inner continuous_id).continuousOn).pow 2
    exact (hcont_h.integrableOn_compact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) r)).mono_set ball_subset_closedBall
  have hpt_ae : ∀ᵐ x' ∂(volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) r)),
      (vk x' - a - ⟪p, x'⟫) ^ 2 ≤
        2 * ‖(wk_res - v) x'‖ ^ 2 + 2 * (h_lim x' - a - ⟪p, x'⟫) ^ 2 := by
    filter_upwards [hvk_ae_T, hh_ae_v,
      (Lp.coeFn_sub wk_res v).filter_mono
        (ae_mono (Measure.restrict_mono_set volume hBr_sub38))] with x' h1 h2 h3
    rw [h1, h3, Pi.sub_apply, Real.norm_eq_abs, sq_abs, ← h2]
    nlinarith [sq_nonneg ((wk_res x' - h_lim x') - (h_lim x' - a - ⟪p, x'⟫))]
  have h1 := integral_mono_ae hvk_int
    ((hdiff_int.const_mul 2).fun_add (hrem_int.const_mul 2)) hpt_ae
  rw [integral_add (hdiff_int.const_mul 2) (hrem_int.const_mul 2),
    integral_const_mul, integral_const_mul] at h1
  have h2 : ∫ x' in ball (0 : EuclideanSpace ℝ (Fin n)) r, ‖(wk_res - v) x'‖ ^ 2 ≤
      ‖wk_res - v‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    exact setIntegral_mono_set ((Lp.memLp (wk_res - v)).integrable_norm_pow two_ne_zero)
      (Eventually.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall hBr_sub38)
  have h3 : ∫ x' in ball (0 : EuclideanSpace ℝ (Fin n)) r, (h_lim x' - a - ⟪p, x'⟫) ^ 2 ≤
      volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) * r ^ n * (C_p * r ^ 2) ^ 2 := by
    calc ∫ x' in ball (0 : EuclideanSpace ℝ (Fin n)) r, (h_lim x' - a - ⟪p, x'⟫) ^ 2
        ≤ ∫ _ in ball (0 : EuclideanSpace ℝ (Fin n)) r, (C_p * r ^ 2) ^ 2 := by
          refine setIntegral_mono_on hrem_int (integrableOn_const measure_ball_lt_top.ne)
            measurableSet_ball fun x' hx' ↦ ?_
          have ht' := htaylor_bd hr_pos (by linarith : r ≤ 1 / 8) x' hx'
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) ht' 2
      _ = volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) r) * (C_p * r ^ 2) ^ 2 := by
          rw [setIntegral_const, smul_eq_mul]
      _ = volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) * r ^ n * (C_p * r ^ 2) ^ 2 := by
          rw [measureReal_def, Measure.addHaar_ball volume _ hr_pos.le,
            finrank_euclideanSpace_fin, ENNReal.toReal_mul,
            ENNReal.toReal_ofReal (pow_nonneg hr_pos.le n), ← measureReal_def]
          ring
  linarith

/-- Uniform `L∞` bound on the average over `B'_{1/2}` of a continuous bounded function. -/
private lemma abs_setAverage_ball_half_le {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {M : ℝ}
    (hf : Continuous f) (hbd : ∀ z, |f z| ≤ M) :
    |⨍ z in ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2), f z| ≤ M := by
  have hf_int : IntegrableOn f (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2)) volume :=
    (hf.continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2))).mono_set ball_subset_closedBall
  have hB_pos : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2)) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (measure_ball_pos volume _ (by norm_num)).ne' measure_ball_lt_top.ne
  rw [setAverage_eq, smul_eq_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr hB_pos.le)]
  calc (volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2)))⁻¹ *
          |∫ z in ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2), f z|
      ≤ (volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2)))⁻¹ *
          ∫ z in ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2), |f z| :=
        mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm f) (by positivity)
    _ ≤ (volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2)))⁻¹ *
          ∫ _ in ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2), M :=
        mul_le_mul_of_nonneg_left (setIntegral_mono_on hf_int.abs
          (integrableOn_const measure_ball_lt_top.ne) measurableSet_ball
          fun z _ ↦ hbd z) (by positivity)
    _ = M := by rw [setIntegral_const, smul_eq_mul]; field_simp [hB_pos.ne']

/-- Picks an index `k` along the contradiction sequence where the tilted excess is below `e₁_c`
and both the `L²` blow-up error and the bad-set Caccioppoli error are below `1 / 16`. -/
private lemma exists_small_err_index {n : ℕ}
    {B12 B38 : Opens (EuclideanSpace ℝ (Fin n))} (hB38_le : B38 ≤ B12)
    {r C_cac e₁_c C₁ C_p C_h_max a : ℝ} {p : EuclideanSpace ℝ (Fin n)}
    (hr_pos : 0 < r) (hr12 : r ≤ 1 / 12) (he₁_c : 0 < e₁_c)
    {s : ℕ → Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hs : ∀ k, IsPerimeterMinimizerOn (⊤ : Opens _) (s k))
    (hE_pos : ∀ k, 0 < tiltExcess (s k) 0 2 (eLast n))
    (hE_tend : Tendsto (fun k ↦ tiltExcess (s k) 0 2 (eLast n)) atTop (𝓝 0))
    {ν : ℕ → EuclideanSpace ℝ (Fin (n + 1))}
    (hν_unit : ∀ k, ‖ν k‖ = 1)
    (hν_dist : ∀ k, ‖ν k - eLast n‖ ≤ C_p * Real.sqrt (tiltExcess (s k) 0 2 (eLast n)))
    {w : ℕ → W1p volume B12 2}
    {v : Lp ℝ 2 (volume.restrict (B38 : Set (EuclideanSpace ℝ (Fin n))))}
    (hφ_tend : Tendsto (fun k ↦ W1p.value (W1p.restrictL hB38_le (w k))) atTop (𝓝 v)) :
    ∃ k,
      tiltExcess (s k) 0 (2 * r) (ν k) ≤ e₁_c ∧
      4 * C_cac * r ^ (-(n + 2 : ℤ)) *
        ‖W1p.value (W1p.restrictL hB38_le (w k)) - v‖ ^ 2 < 1 / 16 ∧
      C_cac * r ^ (-(n + 2 : ℤ)) * C₁ *
        (2 * (C_h_max * (tiltExcess (s k) 0 2 (eLast n)) ^ ((4 * n + 2 : ℝ)⁻¹)) +
          Real.sqrt (tiltExcess (s k) 0 2 (eLast n)) * (|a| + ‖p‖ * r)) ^ 2 < 1 / 16 := by
  set E : ℕ → ℝ := fun k ↦ tiltExcess (s k) 0 2 (eLast n)
  have htilted_small_ev : ∀ᶠ k in atTop, tiltExcess (s k) 0 (2 * r) (ν k) ≤ e₁_c := by
    set C_dir : ℝ := 2 * (2 / (2 * r)) ^ n +
      ((n + 1 : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) * C_p ^ 2
    have htend_dir : Tendsto (fun k ↦ C_dir * E k) atTop (𝓝 0) := by
      simpa only [mul_zero] using hE_tend.const_mul C_dir
    filter_upwards [htend_dir.eventually (ge_mem_nhds he₁_c)] with k hk
    have h1 := tiltExcess_mono_direction_ball (hs k) (x₀ := 0) (by positivity : 0 < 2 * r)
      (by linarith : 2 * r ≤ 2) (norm_eLast n) (hν_unit k)
    have hsq_dist : ‖ν k - eLast n‖ ^ 2 ≤ C_p ^ 2 * E k := by
      calc ‖ν k - eLast n‖ ^ 2
          ≤ (C_p * Real.sqrt (E k)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hν_dist k) 2
        _ = C_p ^ 2 * E k := by rw [mul_pow, Real.sq_sqrt (hE_pos _).le]
    refine h1.trans (le_trans ?_ hk)
    have hcoeff_nn : 0 ≤ (n + 1 : ℝ) *
        volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by positivity
    dsimp only [C_dir, E]
    nlinarith
  have hL2_err_ev : ∀ᶠ k in atTop,
      4 * C_cac * r ^ (-(n + 2 : ℤ)) * ‖W1p.value (W1p.restrictL hB38_le (w k)) - v‖ ^ 2 <
        1 / 16 := by
    have hnorm0 : Tendsto (fun k ↦ ‖W1p.value (W1p.restrictL hB38_le (w k)) - v‖) atTop (𝓝 0) := by
      simpa only [dist_eq_norm] using tendsto_iff_dist_tendsto_zero.mp hφ_tend
    have htend0 : Tendsto (fun k ↦ 4 * C_cac * r ^ (-(n + 2 : ℤ)) *
        ‖W1p.value (W1p.restrictL hB38_le (w k)) - v‖ ^ 2) atTop (𝓝 0) := by
      simpa only [zero_pow two_ne_zero, mul_zero] using (hnorm0.pow 2).const_mul _
    exact htend0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16))
  have hbad_err_ev : ∀ᶠ k in atTop,
      C_cac * r ^ (-(n + 2 : ℤ)) * C₁ *
        (2 * (C_h_max * (E k) ^ ((4 * n + 2 : ℝ)⁻¹)) +
          Real.sqrt (E k) * (|a| + ‖p‖ * r)) ^ 2 < 1 / 16 := by
    have hrpow0 : Tendsto (fun k ↦ (E k) ^ ((4 * n + 2 : ℝ)⁻¹)) atTop (𝓝 0) := by
      have hpos : (0 : ℝ) < (4 * n + 2 : ℝ)⁻¹ := by positivity
      simpa only [Function.comp_def, Real.zero_rpow hpos.ne'] using
        (Real.continuous_rpow_const hpos.le).tendsto 0 |>.comp hE_tend
    have hsqrt0 : Tendsto (fun k ↦ Real.sqrt (E k)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        Real.continuous_sqrt.tendsto 0 |>.comp hE_tend
    have hcomb0 : Tendsto (fun k ↦
        C_cac * r ^ (-(n + 2 : ℤ)) * C₁ *
          (2 * (C_h_max * (E k) ^ ((4 * n + 2 : ℝ)⁻¹)) +
            Real.sqrt (E k) * (|a| + ‖p‖ * r)) ^ 2) atTop (𝓝 0) := by
      simpa only [mul_zero, zero_mul, add_zero, zero_pow two_ne_zero] using
        (((hrpow0.const_mul C_h_max).const_mul 2).add (hsqrt0.mul_const (|a| + ‖p‖ * r))).pow 2
          |>.const_mul (C_cac * r ^ (-(n + 2 : ℤ)) * C₁)
    exact hcomb0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16))
  exact (htilted_small_ev.and (hL2_err_ev.and hbad_err_ev)).exists

/-- Contradiction step of De Giorgi excess decay once a harmonic blow-up limit `h_lim` has been
extracted on `B'_{3/8}` along a subsequence. -/
private lemma tiltExcess_decay_contra_of_limit {n : ℕ} (hn : 1 ≤ n)
    {B12 B38 : Opens (EuclideanSpace ℝ (Fin n))}
    (hB38 : (B38 : Set _) = ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 8))
    (hB38_le : B38 ≤ B12)
    {C_h_lip C_h C₁ C_cac e₁_c C_p θ : ℝ}
    (hCh : 0 < C_h) (hC₁ : 0 < C₁) (hC_cac : 0 < C_cac) (he₁_c : 0 < e₁_c)
    (hC_p_pos : 0 < C_p) (hθ_pos : 0 < θ) (hθ_le64 : θ ≤ 1 / 64)
    (hθ_sq : 4 * C_cac * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
      C_p ^ 2 * (16 / 3 : ℝ) ^ 2 * θ ^ 2 ≤ 1 / 4)
    (hcac_main : ∀ {s' : Set (EuclideanSpace ℝ (Fin (n + 1)))}
      {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {r : ℝ}, 0 < r →
      IsPerimeterMinimizerOn (⊤ : Opens _) s' → x₀ ∈ perimeterSupport (⊤ : Opens _) s' →
      tiltExcess s' x₀ (2 * r) (eLast n) ≤ e₁_c → ∀ c : ℝ,
        tiltExcess s' x₀ ((3 / 8 : ℝ) * r) (eLast n) ≤
          C_cac * r ^ (-(n + 2 : ℤ)) *
            ∫ z in reducedBoundary volume (⊤ : Opens _) s' ∩ ball x₀ r,
              ((z - x₀) (Fin.last n) - c) ^ 2 ∂μHE[n])
    {s : ℕ → Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hs : ∀ k, IsPerimeterMinimizerOn (⊤ : Opens _) (s k))
    (h0 : ∀ k, (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ perimeterSupport (⊤ : Opens _) (s k))
    (hE_pos : ∀ k, 0 < tiltExcess (s k) 0 2 (eLast n))
    (hE_tend : Tendsto (fun k ↦ tiltExcess (s k) 0 2 (eLast n)) atTop (𝓝 0))
    (hfail : ∀ k (ν' : EuclideanSpace ℝ (Fin (n + 1))), ‖ν'‖ = 1 →
      ‖ν' - eLast n‖ ≤ (C_p + 1) * Real.sqrt (tiltExcess (s k) 0 2 (eLast n)) →
      (1 / 2) * tiltExcess (s k) 0 2 (eLast n) < tiltExcess (s k) 0 (2 * θ) ν')
    {u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {A : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    (hu_lip : ∀ k, LipschitzWith (1 / 3 : ℝ≥0) (u k))
    (hu_bd : ∀ k x', |u k x'| ≤ C_h_lip * tiltExcess (s k) 0 2 (eLast n) ^ ((4 * n + 2 : ℝ)⁻¹))
    (hheight_all : ∀ k, ∀ z ∈ perimeterSupport (⊤ : Opens _) (s k) ∩ ball 0 1,
      |z (Fin.last n)| ≤ C_h * tiltExcess (s k) 0 2 (eLast n) ^ ((4 * n + 2 : ℝ)⁻¹))
    (hA_meas : ∀ k, MeasurableSet (A k))
    (hG_sub : ∀ k, (fun x' ↦ graphSplitCLE n (x', u k x')) '' A k ⊆
      reducedBoundary volume (⊤ : Opens _) (s k) ∩ openCylinder (1 / 2) (1 / 2))
    (hB_bad_le : ∀ k, μHE[n] ((reducedBoundary volume (⊤ : Opens _) (s k) ∩
      openCylinder (1 / 2) (1 / 2)) \ (fun x' ↦ graphSplitCLE n (x', u k x')) '' A k) ≤
      ENNReal.ofReal (C₁ * tiltExcess (s k) 0 2 (eLast n)))
    {w : ℕ → W1p volume B12 2}
    (hw_val : ∀ k, W1p.value (w k) =ᵐ[volume.restrict (B12 : Set _)]
      (fun y ↦ (Real.sqrt (tiltExcess (s k) 0 2 (eLast n)))⁻¹ *
        (u k y - ⨍ z in ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2), u k z)))
    {v : Lp ℝ 2 (volume.restrict (B38 : Set (EuclideanSpace ℝ (Fin n))))}
    (hφ_tend : Tendsto (fun k ↦ W1p.value (W1p.restrictL hB38_le (w k))) atTop (𝓝 v))
    {h_lim : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh_harm : HarmonicOnNhd h_lim (ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 8)))
    (hv_ae_h : (v : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (B38 : Set _)] h_lim)
    (hp_le : ‖gradient h_lim 0‖ ≤ C_p)
    (htaylor_bd : ∀ {ρ : ℝ}, 0 < ρ → ρ ≤ 1 / 8 →
      ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) ρ,
        |h_lim y - h_lim 0 - ⟪gradient h_lim 0, y⟫| ≤ C_p * ρ ^ 2) : False := by
  set E : ℕ → ℝ := fun k ↦ tiltExcess (s k) 0 2 (eLast n)
  set ω_n : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  set a : ℝ := h_lim 0
  set p : EuclideanSpace ℝ (Fin n) := gradient h_lim 0
  set r : ℝ := (16 / 3 : ℝ) * θ
  have hr_pos : 0 < r := by positivity
  have hr12 : r ≤ 1 / 12 := by dsimp only [r]; linarith only [hθ_le64]
  have h38r : (3 / 8 : ℝ) * r = 2 * θ := by dsimp only [r]; ring
  set q : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ Real.sqrt (E k) • p
  set ν : ℕ → EuclideanSpace ℝ (Fin (n + 1)) := fun k ↦
    (Real.sqrt (1 + ‖q k‖ ^ 2))⁻¹ • graphSplitCLE n (-(q k), 1)
  have hν_unit : ∀ k, ‖ν k‖ = 1 := fun k ↦ (unitGraphNormal_dist_le hC_p_pos.le hp_le).1
  have hν_dist : ∀ k, ‖ν k - eLast n‖ ≤ C_p * Real.sqrt (E k) := fun k ↦
    (unitGraphNormal_dist_le hC_p_pos.le hp_le).2
  set C_h_max : ℝ := max C_h C_h_lip
  obtain ⟨k, hsmall_k, hL2_k, hbad_k⟩ := exists_small_err_index hB38_le (C_cac := C_cac)
    (C₁ := C₁) (C_h_max := C_h_max) (a := a) (p := p) hr_pos hr12 he₁_c hs hE_pos hE_tend
    hν_unit hν_dist hφ_tend
  have hEk_pos : 0 < E k := hE_pos k
  have hEk_rpow_nn : 0 ≤ (E k) ^ ((4 * n + 2 : ℝ)⁻¹) := Real.rpow_nonneg hEk_pos.le _
  set hk : ℝ := C_h_max * (E k) ^ ((4 * n + 2 : ℝ)⁻¹)
  have hhk_nn : 0 ≤ hk := mul_nonneg (le_trans hCh.le (le_max_left _ _)) hEk_rpow_nn
  have hheight_k : ∀ z ∈ perimeterSupport (⊤ : Opens _) (s k) ∩ ball 0 1,
      |z (Fin.last n)| ≤ hk := fun z hz ↦
    (hheight_all k z hz).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hEk_rpow_nn)
  set c₀ : ℝ := ⨍ z in ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2), u k z
  have hc₀_le : |c₀| ≤ hk := abs_setAverage_ball_half_le (hu_lip k).continuous fun z ↦
    (hu_bd k z).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hEk_rpow_nn)
  have hcac_k := caccioppoli_tilted_step (hs k) (h0 k) hC_cac hr_pos hr12
    (hE_pos k) hC₁ hhk_nn (p := p) (a := a) (c₀ := c₀)
    (fun hr' hs' h0' hex' c' ↦ hcac_main hr' hs' h0' hex' c')
    (hu_lip k) hheight_k hc₀_le (hA_meas k) (hG_sub k) (hB_bad_le k) hsmall_k
  rw [h38r] at hcac_k
  let vk : EuclideanSpace ℝ (Fin n) → ℝ := fun x' ↦ (Real.sqrt (E k))⁻¹ * (u k x' - c₀)
  let wk_res : Lp ℝ 2 (volume.restrict (B38 : Set (EuclideanSpace ℝ (Fin n)))) :=
    W1p.value (W1p.restrictL hB38_le (w k))
  have hBr_sub38 : ball (0 : EuclideanSpace ℝ (Fin n)) r ⊆ (B38 : Set _) := by
    rw [hB38]; exact ball_subset_ball (by linarith only [hr12])
  have hvk_ae_T : vk =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) r)]
      (wk_res : EuclideanSpace ℝ (Fin n) → ℝ) := by
    have h1 := (hw_val k).filter_mono
      (ae_mono (Measure.restrict_mono_set volume (hBr_sub38.trans hB38_le)))
    have h2 := (W1p.value_restrictL_ae hB38_le (w k)).filter_mono
      (ae_mono (Measure.restrict_mono_set volume hBr_sub38))
    exact h1.symm.trans h2.symm
  have hh_ae_v : h_lim =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) r)]
      (v : EuclideanSpace ℝ (Fin n) → ℝ) :=
    hv_ae_h.symm.filter_mono (ae_mono (Measure.restrict_mono_set volume hBr_sub38))
  have hvk_split : ∫ x' in ball (0 : EuclideanSpace ℝ (Fin n)) r, (vk x' - a - ⟪p, x'⟫) ^ 2 ≤
      2 * ‖wk_res - v‖ ^ 2 + 2 * (ω_n * r ^ n * (C_p * r ^ 2) ^ 2) :=
    setIntegral_blowup_sub_affine_sq_le hn hB38 hr_pos hr12
      (continuous_const.mul ((hu_lip k).continuous.sub continuous_const))
      hvk_ae_T hh_ae_v hh_harm htaylor_bd
  have hmain_term : C_cac * r ^ (-(n + 2 : ℤ)) * (4 * (ω_n * r ^ n * (C_p * r ^ 2) ^ 2)) ≤
      1 / 4 := by
    have hrpow : r ^ (-(n + 2 : ℤ)) * r ^ n * (r ^ 2) ^ 2 = r ^ 2 := by
      have h1 : r ^ (-(n + 2 : ℤ)) = (r ^ (n + 2))⁻¹ := by rw [zpow_neg]; norm_cast
      rw [h1, pow_add]
      field_simp [(pow_pos hr_pos n).ne', hr_pos.ne']
    have heq : C_cac * r ^ (-(n + 2 : ℤ)) * (4 * (ω_n * r ^ n * (C_p * r ^ 2) ^ 2)) =
        4 * C_cac * ω_n * C_p ^ 2 * (16 / 3 : ℝ) ^ 2 * θ ^ 2 := by
      calc C_cac * r ^ (-(n + 2 : ℤ)) * (4 * (ω_n * r ^ n * (C_p * r ^ 2) ^ 2))
          = 4 * C_cac * ω_n * C_p ^ 2 * (r ^ (-(n + 2 : ℤ)) * r ^ n * (r ^ 2) ^ 2) := by ring
        _ = 4 * C_cac * ω_n * C_p ^ 2 * r ^ 2 := by rw [hrpow]
        _ = 4 * C_cac * ω_n * C_p ^ 2 * (16 / 3 : ℝ) ^ 2 * θ ^ 2 := by dsimp only [r]; ring
    rw [heq]; exact hθ_sq
  have hL2_k' : 4 * C_cac * r ^ (-(n + 2 : ℤ)) * ‖wk_res - v‖ ^ 2 < 1 / 16 := hL2_k
  have hbad_k' : C_cac * r ^ (-(n + 2 : ℤ)) * C₁ *
      (2 * hk + Real.sqrt (E k) * (|a| + ‖p‖ * r)) ^ 2 < 1 / 16 := hbad_k
  have hupper : tiltExcess (s k) 0 (2 * θ) (ν k) ≤ (3 / 8) * E k := by
    have hcoeff_nn : 0 ≤ C_cac * r ^ (-(n + 2 : ℤ)) * E k := by positivity
    have h1 := hcac_k.trans (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hvk_split zero_le_two) le_rfl) hcoeff_nn)
    have h2 : C_cac * r ^ (-(n + 2 : ℤ)) * E k *
        (2 * (2 * ‖wk_res - v‖ ^ 2 + 2 * (ω_n * r ^ n * (C_p * r ^ 2) ^ 2)) +
          C₁ * (2 * hk + Real.sqrt (E k) * (|a| + ‖p‖ * r)) ^ 2) =
        (4 * C_cac * r ^ (-(n + 2 : ℤ)) * ‖wk_res - v‖ ^ 2 +
          C_cac * r ^ (-(n + 2 : ℤ)) * (4 * (ω_n * r ^ n * (C_p * r ^ 2) ^ 2)) +
          C_cac * r ^ (-(n + 2 : ℤ)) * C₁ *
            (2 * hk + Real.sqrt (E k) * (|a| + ‖p‖ * r)) ^ 2) * E k := by ring
    rw [h2] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ hEk_pos.le)
    linarith only [hL2_k', hmain_term, hbad_k']
  have hlower : (1 / 2) * E k < tiltExcess (s k) 0 (2 * θ) (ν k) := hfail k (ν k) (hν_unit k)
    ((hν_dist k).trans (mul_le_mul_of_nonneg_right (by linarith only : C_p ≤ C_p + 1)
      (Real.sqrt_nonneg _)))
  linarith only [hupper, hlower, hEk_pos]

/-- Extracts a harmonic representative `h_lim` on `B'_{3/8}` with uniform `L²` bound from a
convergent `L²` subsequence of normalized `W^{1,2}` graph blow-ups. -/
private lemma exists_harmonic_limit_of_subseq {n : ℕ}
    {B12 B38 : Opens (EuclideanSpace ℝ (Fin n))}
    (hB12 : (B12 : Set _) = ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2))
    (hB38 : (B38 : Set _) = ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 8))
    (hB38_le : B38 ≤ B12)
    {C₃ C₄ : ℝ} {E : ℕ → ℝ} (hE_pos : ∀ k, 0 < E k) (hE_tend : Tendsto E atTop (𝓝 0))
    {u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    {w : ℕ → W1p volume B12 2}
    (hw_grad : ∀ k, W1p.gradient (w k) =ᵐ[volume.restrict (B12 : Set _)]
      (fun y ↦ (Real.sqrt (E k))⁻¹ • gradient (u k) y))
    (hw_val_sq : ∀ k, ‖W1p.value (w k)‖ ^ 2 ≤ (4 : ℝ) ^ n * C₃)
    (hharm_err : ∀ k (φ : EuclideanSpace ℝ (Fin n) → ℝ),
      ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) →
      ∀ M : ℝ, 0 ≤ M → (∀ x', ‖fderiv ℝ φ x'‖ ≤ M) →
        |∫ x' in ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
          ⟪gradient φ x', gradient (u k) x'⟫| ≤ C₄ * M * E k)
    {v : Lp ℝ 2 (volume.restrict (B38 : Set (EuclideanSpace ℝ (Fin n))))}
    (hφ_tend : Tendsto (fun k ↦ W1p.value (W1p.restrictL hB38_le (w k))) atTop (𝓝 v)) :
    ∃ h_lim : EuclideanSpace ℝ (Fin n) → ℝ,
      HarmonicOnNhd h_lim (ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 8)) ∧
      (v : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (B38 : Set _)] h_lim ∧
      IntegrableOn (fun y ↦ (h_lim y) ^ 2) (ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 8)) volume ∧
      ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 8), (h_lim y) ^ 2 ≤ (4 : ℝ) ^ n * C₃ := by
  have hv_wh : WeaklyHarmonicOn volume B38 (v : EuclideanSpace ℝ (Fin n) → ℝ) := by
    refine weaklyHarmonicOn_of_tendsto_harmonic_err (B12 := B12) (B38 := B38) hB12 hB38 hB38_le
      (w := w) hφ_tend fun ψ ↦ ?_
    have hψ_cd1 : ContDiff ℝ 1 (ψ : EuclideanSpace ℝ (Fin n) → ℝ) := ψ.contDiff.of_le (by simp)
    obtain ⟨M, hM⟩ := ψ.hasCompactSupport.exists_bound_of_continuousOn
      (hψ_cd1.continuous_fderiv one_ne_zero).continuousOn
    set M₀ := max M 0
    have hM₀_nn : 0 ≤ M₀ := le_max_right _ _
    have hψ_bd : ∀ x', ‖fderiv ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x'‖ ≤ M₀ := fun x' ↦ by
      by_cases hx' : x' ∈ tsupport (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
      · exact (hM x' hx').trans (le_max_left _ _)
      · rw [image_eq_zero_of_notMem_tsupport fun h' ↦ hx' (tsupport_fderiv_subset ℝ h'),
          norm_zero]
        exact hM₀_nn
    have hbd_k : ∀ k, |∫ x in (B12 : Set _),
        ⟪gradient (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x, W1p.gradient (w k) x⟫| ≤
        C₄ * M₀ * Real.sqrt (E k) := fun k ↦ by
      have hcongr : ∫ x in (B12 : Set _),
          ⟪gradient (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x, W1p.gradient (w k) x⟫ =
          (Real.sqrt (E k))⁻¹ * ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
            ⟪gradient (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x, gradient (u k) x⟫ := by
        rw [← hB12, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [hw_grad k] with x hx
        rw [hx, real_inner_smul_right]
      rw [hcongr, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      have htsupp : tsupport (ψ : EuclideanSpace ℝ (Fin n) → ℝ) ⊆
          ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) := by
        rw [← hB12]; exact ψ.tsupport_subset.trans hB38_le
      have herr := hharm_err k (ψ : EuclideanSpace ℝ (Fin n) → ℝ) hψ_cd1
        ψ.hasCompactSupport htsupp M₀ hM₀_nn hψ_bd
      have hsE_pos : 0 < Real.sqrt (E k) := Real.sqrt_pos.mpr (hE_pos k)
      calc (Real.sqrt (E k))⁻¹ *
              |∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
                ⟪gradient (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x, gradient (u k) x⟫|
          ≤ (Real.sqrt (E k))⁻¹ * (C₄ * M₀ * E k) :=
            mul_le_mul_of_nonneg_left herr (by positivity)
        _ = C₄ * M₀ * Real.sqrt (E k) := by
            set t := Real.sqrt (E k)
            have hsq : E k = t * t := (Real.mul_self_sqrt (hE_pos k).le).symm
            rw [hsq]
            field_simp [hsE_pos.ne']
    have hsqrt_tend : Tendsto (fun k ↦ C₄ * M₀ * Real.sqrt (E k)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero, mul_zero] using
        (Real.continuous_sqrt.tendsto 0 |>.comp hE_tend).const_mul (C₄ * M₀)
    exact squeeze_zero_norm (fun k ↦ by rw [Real.norm_eq_abs]; exact hbd_k k) hsqrt_tend
  obtain ⟨h_lim, hh_harm, hv_ae_h⟩ := hv_wh.exists_harmonicOnNhd_ae_eq
  rw [hB38] at hh_harm
  have hh_sq_int : IntegrableOn (fun y ↦ (h_lim y) ^ 2)
      (ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 8)) volume := by
    have hv_sq := (Lp.memLp v).integrable_norm_pow two_ne_zero
    rw [← hB38]
    refine hv_sq.congr ?_
    filter_upwards [hv_ae_h] with y hy
    simp only [hy, Real.norm_eq_abs, sq_abs]
  have hh_L2_le : ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 8), (h_lim y) ^ 2 ≤
      (4 : ℝ) ^ n * C₃ := by
    have heq_v : ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 8), (h_lim y) ^ 2 = ‖v‖ ^ 2 := by
      rw [← hB38, ← Lp.integral_norm_sq_eq_norm_sq]
      refine integral_congr_ae ?_
      filter_upwards [hv_ae_h] with y hy
      simp only [hy, Real.norm_eq_abs, sq_abs]
    rw [heq_v]
    have hbd_T : ∀ k, ‖W1p.value (W1p.restrictL hB38_le (w k))‖ ^ 2 ≤ (4 : ℝ) ^ n * C₃ :=
      fun k ↦ by
        rw [← Lp.integral_norm_sq_eq_norm_sq]
        have hcongr : ∫ y in (B38 : Set _),
            ‖W1p.value (W1p.restrictL hB38_le (w k)) y‖ ^ 2 =
            ∫ y in (B38 : Set _), ‖W1p.value (w k) y‖ ^ 2 := by
          refine integral_congr_ae ?_
          filter_upwards [W1p.value_restrictL_ae hB38_le (w k)] with y hy
          rw [hy]
        rw [hcongr]
        have hmono := setIntegral_mono_set
          ((Lp.memLp (W1p.value (w k))).integrable_norm_pow two_ne_zero)
          (Eventually.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall hB38_le)
        rw [Lp.integral_norm_sq_eq_norm_sq] at hmono
        exact hmono.trans (hw_val_sq k)
    have htend_sq : Tendsto (fun k ↦ ‖W1p.value (W1p.restrictL hB38_le (w k))‖ ^ 2)
        atTop (𝓝 (‖v‖ ^ 2)) :=
      (continuous_norm.pow 2).continuousAt.tendsto.comp hφ_tend
    exact le_of_tendsto htend_sq (Eventually.of_forall hbd_T)
  exact ⟨h_lim, hh_harm, hv_ae_h, hh_sq_int, hh_L2_le⟩

/-- Normalized single-scale De Giorgi excess decay at `x₀ = 0`, `r = 2`, `ν = eLast n`. -/
private lemma exists_tiltExcess_decay_unit {n : ℕ} (hn : 1 ≤ n) :
    ∃ θ > (0 : ℝ), θ ≤ 1 / 64 ∧ ∃ C_rot > (0 : ℝ), ∃ ε₀ > (0 : ℝ),
      ∀ {s : Set (EuclideanSpace ℝ (Fin (n + 1)))},
        IsPerimeterMinimizerOn (⊤ : Opens _) s →
        (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ perimeterSupport (⊤ : Opens _) s →
        tiltExcess s 0 2 (eLast n) ≤ ε₀ →
        ∃ ν' : EuclideanSpace ℝ (Fin (n + 1)), ‖ν'‖ = 1 ∧
          ‖ν' - eLast n‖ ≤ C_rot * Real.sqrt (tiltExcess s 0 2 (eLast n)) ∧
          tiltExcess s 0 (2 * θ) ν' ≤ (1 / 2) * tiltExcess s 0 2 (eLast n) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨e₀, he₀, C_h_lip, hCh_lip, C₁, hC₁, C₃, hC₃, C₄, hC₄, hlip_main⟩ :=
    exists_lipschitz_graph_approx hn
  obtain ⟨e₁_h, he₁_h, C_h, hCh, hheight_main⟩ := exists_heightBound_of_tiltExcess hn
  obtain ⟨e₁_c, he₁_c, C_cac, hC_cac, hcac_main⟩ := exists_caccioppoli_tiltExcess hn
  obtain ⟨C_H, hC_H, htaylor⟩ := exists_harmonic_taylor_bound hn
  set ω_n : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hω_pos : 0 < ω_n := by
    dsimp only [ω_n]; rw [measureReal_def]
    exact ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  set L_max : ℝ := Real.sqrt ((4 : ℝ) ^ n * C₃)
  have hL_max_pos : 0 < L_max := Real.sqrt_pos.mpr (by positivity)
  set C_p : ℝ := C_H * L_max
  have hC_p_pos : 0 < C_p := by positivity
  set C_rot : ℝ := C_p + 1
  have hC_rot_pos : 0 < C_rot := by positivity
  set K_θ : ℝ := 4 * C_cac * ω_n * C_p ^ 2 * (16 / 3 : ℝ) ^ 2
  have hK_θ_pos : 0 < K_θ := by positivity
  set θ : ℝ := min (1 / 64 : ℝ) (Real.sqrt ((4 * K_θ)⁻¹))
  have hθ_pos : 0 < θ := lt_min (by norm_num) (Real.sqrt_pos.mpr (by positivity))
  have hθ_le64 : θ ≤ 1 / 64 := min_le_left _ _
  have hθ_sq : K_θ * θ ^ 2 ≤ 1 / 4 := by
    have h1 : θ ≤ Real.sqrt ((4 * K_θ)⁻¹) := min_le_right _ _
    have h2 : θ ^ 2 ≤ (4 * K_θ)⁻¹ := by
      calc θ ^ 2 ≤ (Real.sqrt ((4 * K_θ)⁻¹)) ^ 2 := pow_le_pow_left₀ hθ_pos.le h1 2
        _ = (4 * K_θ)⁻¹ := Real.sq_sqrt (by positivity)
    calc K_θ * θ ^ 2 ≤ K_θ * (4 * K_θ)⁻¹ := mul_le_mul_of_nonneg_left h2 hK_θ_pos.le
      _ = 1 / 4 := by field_simp [hK_θ_pos.ne']
  refine ⟨θ, hθ_pos, hθ_le64, C_rot, hC_rot_pos, ?_⟩
  by_contra hno
  push Not at hno
  set e_min : ℝ := min e₀ (min e₁_h e₁_c)
  have he_min_pos : 0 < e_min := lt_min he₀ (lt_min he₁_h he₁_c)
  have hbad_seq : ∀ k : ℕ, ∃ s : Set (EuclideanSpace ℝ (Fin (n + 1))),
      IsPerimeterMinimizerOn (⊤ : Opens _) s ∧
      (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ perimeterSupport (⊤ : Opens _) s ∧
      0 < tiltExcess s 0 2 (eLast n) ∧
      tiltExcess s 0 2 (eLast n) ≤ min e_min ((k + 1 : ℝ)⁻¹) ∧
      ∀ ν' : EuclideanSpace ℝ (Fin (n + 1)), ‖ν'‖ = 1 →
        ‖ν' - eLast n‖ ≤ C_rot * Real.sqrt (tiltExcess s 0 2 (eLast n)) →
        (1 / 2) * tiltExcess s 0 2 (eLast n) < tiltExcess s 0 (2 * θ) ν' := by
    intro k
    have hε : 0 < min e_min ((k + 1 : ℝ)⁻¹) := lt_min he_min_pos (by positivity)
    obtain ⟨s, hs, h0, hle, hfail⟩ := hno (min e_min ((k + 1 : ℝ)⁻¹)) hε
    have hE_pos : 0 < tiltExcess s 0 2 (eLast n) := by
      have hnn := tiltExcess_nonneg s 0 (by norm_num : (0 : ℝ) ≤ 2) (norm_eLast n)
      rcases hnn.eq_or_lt with h0E | hpos
      · exfalso
        have hlt := hfail (eLast n) (norm_eLast n) (by simp [← h0E])
        have hmono := tiltExcess_mono_radius hs (x₀ := 0) (by positivity : 0 < 2 * θ)
          (by linarith : 2 * θ ≤ 2) (norm_eLast n)
        rw [← h0E, mul_zero] at hlt hmono
        linarith
      · exact hpos
    exact ⟨s, hs, h0, hE_pos, hle, hfail⟩
  choose s hs h0 hE_pos hE_le hfail using hbad_seq
  set E : ℕ → ℝ := fun k ↦ tiltExcess (s k) 0 2 (eLast n)
  have hE_tend : Tendsto E atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ (hE_pos k).le)
      (fun k ↦ (hE_le k).trans (min_le_right _ _)) ?_
    have h1 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa only [one_div] using h1
  have happrox : ∀ k,
      ∃ (u : EuclideanSpace ℝ (Fin n) → ℝ) (A : Set (EuclideanSpace ℝ (Fin n))),
        LipschitzWith (1 / 3 : ℝ≥0) u ∧
        (∀ x', |u x'| ≤ C_h_lip * (E k) ^ ((4 * n + 2 : ℝ)⁻¹)) ∧
        MeasurableSet A ∧
        ((fun x' ↦ graphSplitCLE n (x', u x')) '' A ⊆
          reducedBoundary volume (⊤ : Opens _) (s k) ∩ openCylinder (1 / 2) (1 / 2)) ∧
        (μHE[n] ((reducedBoundary volume (⊤ : Opens _) (s k) ∩ openCylinder (1 / 2) (1 / 2)) \
            ((fun x' ↦ graphSplitCLE n (x', u x')) '' A)) ≤ ENNReal.ofReal (C₁ * E k)) ∧
        (∫ x' in ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2), ‖gradient u x'‖ ^ 2 ≤ C₃ * E k) ∧
        (∀ φ : EuclideanSpace ℝ (Fin n) → ℝ,
          ContDiff ℝ 1 φ → HasCompactSupport φ →
          tsupport φ ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) →
          ∀ M : ℝ, 0 ≤ M → (∀ x', ‖fderiv ℝ φ x'‖ ≤ M) →
            |∫ x' in ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
              ⟪gradient φ x', gradient u x'⟫| ≤ C₄ * M * E k) := by
    intro k
    have hle0 : E k ≤ e₀ := (hE_le k).trans ((min_le_left _ _).trans (min_le_left _ _))
    obtain ⟨_, u, A, h1, h2, h3, _, h5, h6, _, h8, h9⟩ := hlip_main (hs k) (h0 k) hle0
    exact ⟨u, A, h1, h2, h3, h5, h6, h8, h9⟩
  choose u A hu_lip hu_bd hA_meas hG_sub hB_bad_le hdir_le hharm_err using happrox
  set B12 : Opens (EuclideanSpace ℝ (Fin n)) := ⟨ball 0 (1 / 2), isOpen_ball⟩
  set B38 : Opens (EuclideanSpace ℝ (Fin n)) := ⟨ball 0 (3 / 8), isOpen_ball⟩
  have hB38_le : B38 ≤ B12 := ball_subset_ball (by norm_num)
  have hw_ex : ∀ k, ∃ w : W1p volume B12 2,
      W1p.value w =ᵐ[volume.restrict (B12 : Set _)]
        (fun y ↦ (Real.sqrt (E k))⁻¹ *
          (u k y - ⨍ z in ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2), u k z)) ∧
      W1p.gradient w =ᵐ[volume.restrict (B12 : Set _)]
        (fun y ↦ (Real.sqrt (E k))⁻¹ • gradient (u k) y) ∧
      ‖W1p.value w‖ ^ 2 ≤ (4 : ℝ) ^ n * C₃ ∧
      ‖w‖ ≤ Real.sqrt (((4 : ℝ) ^ n + 1) * C₃) :=
    fun k ↦ exists_w1p_of_lipschitz_normalized (hu_lip k) (hE_pos k) hC₃ (hdir_le k)
  choose w hw_val hw_grad hw_val_sq hw_norm using hw_ex
  -- Apply local Rellich–Kondrachov compactness on `B38 ⋐ B12`.
  set T : W1p volume B12 2 →L[ℝ] Lp ℝ 2 (volume.restrict (B38 : Set (EuclideanSpace ℝ (Fin n)))) :=
    (W1p.valueL (mu := volume) (Omega := B38) (p := 2)).comp (W1p.restrictL hB38_le)
  have hT_comp : IsCompactOperator T :=
    W1p.isCompactOperator_valueL_restrictL
      ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 / 8)).of_isClosed_subset
        isClosed_closure closure_ball_subset_closedBall)
      (closure_ball_subset_closedBall.trans (closedBall_subset_ball (by norm_num)))
  set R_w : ℝ := Real.sqrt (((4 : ℝ) ^ n + 1) * C₃)
  have hK_comp : IsCompact (closure (T '' closedBall (0 : W1p volume B12 2) R_w)) :=
    hT_comp.isCompact_closure_image_closedBall R_w
  have hmem_K : ∀ k, T (w k) ∈ closure (T '' closedBall (0 : W1p volume B12 2) R_w) := fun k ↦
    subset_closure ⟨w k, mem_closedBall_zero_iff.mpr (hw_norm k), rfl⟩
  obtain ⟨v, _, φ_sub, hφ_mono, hφ_tend⟩ := hK_comp.tendsto_subseq hmem_K
  have hφ_tend' : Tendsto (fun k ↦ W1p.value (W1p.restrictL hB38_le (w (φ_sub k))))
      atTop (𝓝 v) := by
    have hfun : (fun k ↦ W1p.value (W1p.restrictL hB38_le (w (φ_sub k)))) =
        ((fun k ↦ T (w k)) ∘ φ_sub) := by
      funext k; dsimp only [Function.comp_def, T, ContinuousLinearMap.comp_apply]
      exact (W1p.valueL_apply (mu := volume) (Omega := B38) (p := 2)
        (W1p.restrictL hB38_le (w (φ_sub k)))).symm
    rwa [hfun]
  have hE_sub_tend : Tendsto (fun k ↦ E (φ_sub k)) atTop (𝓝 0) :=
    hE_tend.comp hφ_mono.tendsto_atTop
  obtain ⟨h_lim, hh_harm, hv_ae_h, hh_sq_int, hh_L2_le⟩ :=
    exists_harmonic_limit_of_subseq (B12 := B12) (B38 := B38) rfl rfl hB38_le
      (fun k ↦ hE_pos (φ_sub k)) hE_sub_tend (fun k ↦ hw_grad (φ_sub k))
      (fun k ↦ hw_val_sq (φ_sub k)) (fun k ↦ hharm_err (φ_sub k)) hφ_tend'
  obtain ⟨_, hp_bd, htaylor_bd⟩ := htaylor hh_harm hh_sq_int
  have hL_le : Real.sqrt (∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 8), (h_lim y) ^ 2) ≤
      L_max := Real.sqrt_le_sqrt hh_L2_le
  have hp_le : ‖gradient h_lim 0‖ ≤ C_p :=
    hp_bd.trans (mul_le_mul_of_nonneg_left hL_le hC_H.le)
  have hheight_sub : ∀ k, ∀ z ∈ perimeterSupport (⊤ : Opens _) (s (φ_sub k)) ∩ ball 0 1,
      |z (Fin.last n)| ≤ C_h * (E (φ_sub k)) ^ ((4 * n + 2 : ℝ)⁻¹) := fun k ↦ by
    have hle_h : E (φ_sub k) ≤ e₁_h :=
      (hE_le _).trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    exact (hheight_main (hs (φ_sub k)) (h0 (φ_sub k)) hle_h).2.1
  exact tiltExcess_decay_contra_of_limit hn (B12 := B12) (B38 := B38) rfl hB38_le
    hCh hC₁ hC_cac he₁_c hC_p_pos hθ_pos hθ_le64 hθ_sq
    (fun hr' hs' h0' hex' c' ↦ hcac_main hr' hs' h0' hex' c')
    (fun k ↦ hs (φ_sub k)) (fun k ↦ h0 (φ_sub k)) (fun k ↦ hE_pos (φ_sub k)) hE_sub_tend
    (fun k ↦ hfail (φ_sub k)) (fun k ↦ hu_lip (φ_sub k)) (fun k ↦ hu_bd (φ_sub k))
    hheight_sub (fun k ↦ hA_meas (φ_sub k)) (fun k ↦ hG_sub (φ_sub k))
    (fun k ↦ hB_bad_le (φ_sub k)) (fun k ↦ hw_val (φ_sub k)) hφ_tend' hh_harm hv_ae_h hp_le
    (fun {ρ} hρ hρ8 y hy ↦
      (htaylor_bd hρ hρ8 y hy).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hL_le hC_H.le) (sq_nonneg _)))

/-- **De Giorgi single-scale tilt-excess decay theorem**:
for `n ≥ 1`, there exist universal constants `θ ∈ (0, 1/64]`, `C_rot > 0`, and `ε₀ > 0` such that
for any global perimeter minimizer `s ⊆ ℝ^{n+1}`, any `x₀ ∈ perimeterSupport ⊤ s`, any `r > 0`,
and any unit vector `ν` with `tiltExcess s x₀ r ν ≤ ε₀`, there exists a unit vector `ν'` with
`‖ν' - ν‖ ≤ C_rot * √(tiltExcess s x₀ r ν)` and
`tiltExcess s x₀ (θ * r) ν' ≤ (1 / 2) * tiltExcess s x₀ r ν`. -/
theorem exists_tiltExcess_decay {n : ℕ} (hn : 1 ≤ n) :
    ∃ θ > (0 : ℝ), θ ≤ 1 / 64 ∧ ∃ C_rot > (0 : ℝ), ∃ ε₀ > (0 : ℝ),
      ∀ {s : Set (EuclideanSpace ℝ (Fin (n + 1)))}
        {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {r : ℝ}
        {ν : EuclideanSpace ℝ (Fin (n + 1))},
        0 < r →
        ‖ν‖ = 1 →
        IsPerimeterMinimizerOn (⊤ : Opens _) s →
        x₀ ∈ perimeterSupport (⊤ : Opens _) s →
        tiltExcess s x₀ r ν ≤ ε₀ →
        ∃ ν' : EuclideanSpace ℝ (Fin (n + 1)), ‖ν'‖ = 1 ∧
          ‖ν' - ν‖ ≤ C_rot * Real.sqrt (tiltExcess s x₀ r ν) ∧
          tiltExcess s x₀ (θ * r) ν' ≤ (1 / 2) * tiltExcess s x₀ r ν := by
  obtain ⟨θ, hθ, hθ64, C_rot, hC_rot, ε₀, hε₀, hunit⟩ := exists_tiltExcess_decay_unit hn
  refine ⟨θ, hθ, hθ64, C_rot, hC_rot, ε₀, hε₀, ?_⟩
  intro s x₀ r ν hr hν hs hx₀ hex
  obtain ⟨Q, hQ⟩ := exists_linearIsometryEquiv_map_unit (norm_eLast n) hν
  set s₁ : Set (EuclideanSpace ℝ (Fin (n + 1))) := (· + x₀) ⁻¹' s
  set s₂ : Set (EuclideanSpace ℝ (Fin (n + 1))) := ((r / 2) • ·) ⁻¹' s₁
  set s₃ : Set (EuclideanSpace ℝ (Fin (n + 1))) := Q ⁻¹' s₂
  have hs₁ : IsPerimeterMinimizerOn (⊤ : Opens _) s₁ := by
    have h1 := hs.preimage_addRight x₀
    have hΩ : (⟨(· + x₀) ⁻¹' ((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) : Set _),
        (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))).isOpen.preimage
          (continuous_add_const x₀)⟩ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) = ⊤ := by
      ext x; simp
    rwa [hΩ] at h1
  have hs₂ : IsPerimeterMinimizerOn (⊤ : Opens _) s₂ := by
    have h1 := hs₁.preimage_smul (half_pos hr)
    have hΩ : (⟨((r / 2) • ·) ⁻¹' ((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) : Set _),
        (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))).isOpen.preimage
          (continuous_const_smul (r / 2))⟩ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) = ⊤ := by
      ext x; simp
    rwa [hΩ] at h1
  have hs₃ : IsPerimeterMinimizerOn (⊤ : Opens _) s₃ := by
    have h1 := hs₂.preimage_lie Q Q.measurePreserving
    have hΩ : (⟨Q ⁻¹' ((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) : Set _),
        (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))).isOpen.preimage Q.continuous⟩ :
        Opens (EuclideanSpace ℝ (Fin (n + 1)))) = ⊤ := by ext x; simp
    rwa [hΩ] at h1
  have h0₃ : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ perimeterSupport (⊤ : Opens _) s₃ := by
    rw [mem_perimeterSupport_preimage_lie Q Q.measurePreserving, map_zero,
      mem_perimeterSupport_preimage_smul (half_pos hr), smul_zero,
      mem_perimeterSupport_preimage_addRight, zero_add]
    exact hx₀
  have hex_eq (R : ℝ) (w : EuclideanSpace ℝ (Fin (n + 1))) :
      tiltExcess s₃ 0 R w = tiltExcess s x₀ ((r / 2) * R) (Q w) := by
    have h1 := tiltExcess_preimage_lie Q s₂ 0 R (Q w)
    rw [Q.symm_apply_apply, map_zero] at h1
    rw [h1, tiltExcess_preimage_smul _ (half_pos hr), smul_zero,
      tiltExcess_preimage_addRight, zero_add]
  have hex₃ : tiltExcess s₃ 0 2 (eLast n) = tiltExcess s x₀ r ν := by
    rw [hex_eq 2 (eLast n), hQ, show (r / 2) * 2 = r by ring]
  obtain ⟨w', hw'_unit, hw'_dist, hw'_dec⟩ := hunit hs₃ h0₃ (hex₃.le.trans hex)
  refine ⟨Q w', by rw [Q.norm_map]; exact hw'_unit, ?_, ?_⟩
  · rw [← hex₃, ← hQ, ← map_sub, Q.norm_map]
    exact hw'_dist
  · rw [hex_eq (2 * θ) w', show (r / 2) * (2 * θ) = θ * r by ring] at hw'_dec
    rwa [hex₃] at hw'_dec

end ExcessDecay

end TauCeti
