/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.SingularSPDE.SheMuellerPositivity.FeynmanKac
public import PaperLib.Probability.SingularSPDE.SheMuellerPositivity.Stability

import PaperLib.Probability.SingularSPDE.SheMildWellPosedness.GreenIncrements
import PaperLib.Probability.SingularSPDE.SheMildWellPosedness.MildMoments
import PaperLib.Probability.SingularSPDE.SheMildWellPosedness.MildUniqueness
import PaperLib.Probability.SingularSPDE.SheMildWellPosedness.PicardSubexp

/-!
# $L^2(\mu)$ Convergence of the Spatially Mollified Brownian Feynman–Kac Formula

Establishes the $L^2(\mu)$ convergence `tendsto_mollifiedFeynmanKacLp_of_bdd_lipschitz` of the
spatially mollified Brownian Feynman–Kac representation $u_\varepsilon(t, x)$ to any whole-line
mild SHE solution $Z(t, x)$ with bounded globally Lipschitz initial datum $z_0 \in C(\mathbb{R})$,
via the Hilbert tensor-product norm identity `hilbert_tensor_norm_sq_eq` and the inhomogeneous
Abel–Volterra Grönwall bound `volterra_inhomog_le`.

## Main declarations

* `ProbabilityTheory.SheCore.tendsto_mollifiedFeynmanKacLp_of_bdd_lipschitz`
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace BigOperators

namespace ProbabilityTheory.SheCore

/-! ### Kernel, Regularity, and Slice Helpers -/

section Helpers

private lemma norm_sq_Lp {α : Type*} [MeasurableSpace α] {ν : Measure α} (u : Lp ℝ 2 ν) :
    ‖u‖ ^ 2 = ∫ x, (u x) ^ 2 ∂ν := by
  simpa only [Lp.toLp_coeFn] using norm_sq_toLp_eq_integral_sq (Lp.memLp u)

private lemma continuous_mollifierKernel' (ε : ℝ) : Continuous (mollifierKernel ε) := by
  by_cases hε : ε = 0
  · subst hε; exact (continuous_const (y := (0 : ℝ))).congr fun y ↦ by simp [mollifierKernel_def]
  · refine ((continuous_const (y := (2 * Real.pi * 1 * ε ^ 2) ^ (-(1 / 2 : ℝ)))).mul
      (Real.continuous_exp.comp (((continuous_id.pow 2).neg).div_const (2 * 1 * ε ^ 2)))).congr
      fun y ↦ ?_
    simp [mollifierKernel_def, lineHeatKernel_of_pos zero_lt_one (sq_pos_of_ne_zero hε)]

private lemma lineHeatKernel_conv_mollifier {α u ε : ℝ} (hα : 0 < α) (hu : 0 < u) (hε : 0 < ε)
    (z : ℝ) :
    ∫ y : ℝ, lineHeatKernel α u (z - y) * mollifierKernel ε y =
      lineHeatKernel α (u + ε ^ 2 / α) z := by
  have hm : ∀ w : ℝ, mollifierKernel ε w = lineHeatKernel α (ε ^ 2 / α) w := fun w ↦ by
    rw [mollifierKernel_def, lineHeatKernel_of_pos zero_lt_one (sq_pos_of_pos hε),
      lineHeatKernel_of_pos hα (div_pos (sq_pos_of_pos hε) hα),
      show 2 * Real.pi * 1 * ε ^ 2 = 2 * Real.pi * α * (ε ^ 2 / α) by field_simp [hα.ne'],
      show -(w ^ 2) / (2 * 1 * ε ^ 2) = -(w ^ 2) / (2 * α * (ε ^ 2 / α)) by field_simp [hα.ne']]
  simp_rw [hm]; exact lineHeatKernel_convolution hα hu (div_pos (sq_pos_of_pos hε) hα) z

private lemma mildShe_L2_and_L4_of_bdd_init {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {ℱ : Filtration ℝ mΩ} {T : ℝ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) {α : ℝ} (hα : 0 < α) (hT : 0 < T) (lam : ℝ)
    {z₀ : C(ℝ, ℝ)} {M : ℝ} (hz₀_bd : ∀ x : ℝ, |z₀ x| ≤ M)
    {Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ : IsWholeLineMildSheSolution μ ℱ T J α lam z₀ Z) :
    (∀ (s : Icc (0 : ℝ) T) (y : ℝ),
      ∫ ω, Z ω s y ^ 2 ∂μ ≤ sheStabilityConst α T lam 0 * M ^ 2) ∧
      (∃ κ ≥ (0 : ℝ), ∃ C₄ ≥ (0 : ℝ), ∀ (s : Icc (0 : ℝ) T) (y : ℝ),
        MemLp (fun ω ↦ Z ω s y) 4 μ ∧ ∫ ω, |Z ω s y| ^ 4 ∂μ ≤ C₄ * Real.exp (4 * κ * |y|)) := by
  have hprob : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  have hz₀_sub : HasSubexpGrowth z₀ :=
    ⟨M, (abs_nonneg _).trans (hz₀_bd 0), 0, le_rfl, fun x ↦ by simpa using hz₀_bd x⟩
  refine ⟨fun s y ↦ ?_, ?_⟩
  · simpa only [ContinuousMap.zero_apply, sub_zero, zero_mul, Real.exp_zero, mul_one] using
      randomInit_l2_stability hα hT.le (sq_nonneg M) le_rfl hJ
        (IsWholeLineMildSheSolution.toRandomInit hZ)
        (isWholeLineMildSheSolutionRandomInit_zero hJ) (fun w ↦ ⟨(memLp_const (z₀ w)).ae_eq
          (.of_forall fun _ ↦ by simp), by
          simp only [ContinuousMap.zero_apply, sub_zero, integral_const,
            probReal_univ, smul_eq_mul, one_mul, zero_mul, Real.exp_zero, mul_one]
          rw [← sq_abs (z₀ w)]; exact pow_le_pow_left₀ (abs_nonneg _) (hz₀_bd w) 2⟩) s y
  · obtain ⟨Z_sol, hZ_sol, κ, hκ, hmom⟩ := exists_isWholeLineMildSheSolution hT.le hJ hα lam hz₀_sub
    have hae := mildShe_ae_eq_of_isWholeLineMildSheSolution hα hJ hZ hZ_sol
    obtain ⟨C₄, hC₄, hbd₄⟩ := hmom 2 (by norm_num)
    refine ⟨κ, hκ, C₄, hC₄, fun s y ↦ ?_⟩
    have hpt : (fun ω ↦ Z ω s y) =ᵐ[μ] fun ω ↦ Z_sol ω s y := hae.mono fun ω hω ↦ by simp [hω]
    refine ⟨(by convert (hbd₄ s y).1 using 1 : MemLp (fun ω ↦ Z_sol ω s y) 4 μ).ae_eq hpt.symm, ?_⟩
    rw [integral_congr_ae (hpt.mono fun ω hω ↦ congrArg (fun r : ℝ ↦ |r| ^ 4) hω)]
    simpa [show (2 * 2 : ℕ) = 4 by norm_num, show 2 * (2 : ℝ) = 4 by norm_num] using (hbd₄ s y).2

private lemma continuous_ZLp_time {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T : ℝ} {Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ : ∀ (s : Icc (0 : ℝ) T) (y : ℝ), MemLp (fun ω ↦ Z ω s y) 4 μ)
    {B : ℝ} (hB : 0 ≤ B) (y : ℝ) (hy_bd : ∀ s : Icc (0 : ℝ) T, ∫ ω, |Z ω s y| ^ 4 ∂μ ≤ B) :
    Continuous (fun s : Icc (0 : ℝ) T ↦
      ((hZ s y).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)).toLp (fun ω ↦ Z ω s y)) := by
  rw [continuous_iff_seqContinuous]; intro u s hu; rw [tendsto_iff_norm_sub_tendsto_zero]
  let φ : ℕ → Ω → ℝ := fun n ω ↦ Z ω (u n) y - Z ω s y
  have hmem4 : ∀ n, MemLp (φ n) 4 μ := fun n ↦ (hZ (u n) y).sub (hZ s y)
  have hL4_bd : ∀ n, ∫ ω, |φ n ω| ^ 4 ∂μ ≤ 16 * B := fun n ↦ by
    have h1 := ((hZ (u n) y).integrable_norm_rpow (by norm_num) (by norm_num)).const_mul 8
    have h2 := ((hZ s y).integrable_norm_rpow (by norm_num) (by norm_num)).const_mul 8
    have hdom : Integrable (fun ω ↦ 8 * |Z ω (u n) y| ^ 4 + 8 * |Z ω s y| ^ 4) μ :=
      (h1.add h2).congr (.of_forall fun ω ↦ by
        simp only [Pi.add_apply, Real.norm_eq_abs, ENNReal.toReal_ofNat]; norm_num)
    refine (integral_mono ((hmem4 n).integrable_norm_rpow (by norm_num) (by norm_num) |>.congr
      (.of_forall fun ω ↦ by simp [Real.norm_eq_abs])) hdom fun ω ↦ ?_).trans ?_
    · have := pow_le_pow_left₀ (abs_nonneg (φ n ω)) (abs_sub (Z ω (u n) y) (Z ω s y)) 4
      nlinarith [sq_nonneg (|Z ω (u n) y| - |Z ω s y|), sq_nonneg (|Z ω (u n) y| + |Z ω s y|),
        abs_nonneg (Z ω (u n) y), abs_nonneg (Z ω s y)]
    · rw [integral_add (h1.congr (.of_forall fun ω ↦ by simp [Real.norm_eq_abs]))
          (h2.congr (.of_forall fun ω ↦ by simp [Real.norm_eq_abs])),
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
      linarith [hy_bd (u n), hy_bd s]
  have hsq_tend : Tendsto (fun n ↦ ∫ ω, φ n ω ^ 2 ∂μ) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    let R := Real.sqrt (32 * B / ε + 1)
    have hR : 0 < R := Real.sqrt_pos.mpr (by positivity)
    have hR2 : 16 * B / R ^ 2 < ε / 2 := by
      rw [Real.sq_sqrt (by positivity), div_lt_iff₀ (by positivity)]
      calc 16 * B = (ε / 2) * (32 * B / ε) := by field_simp; ring
        _ < (ε / 2) * (32 * B / ε + 1) := mul_lt_mul_of_pos_left (by linarith) (by positivity)
    have htrunc_tend : Tendsto (fun n ↦ ∫ ω, min (φ n ω ^ 2) (R ^ 2) ∂μ) atTop (𝓝 0) := by
      have hdom := tendsto_integral_of_dominated_convergence
        (F := fun n ω ↦ min (φ n ω ^ 2) (R ^ 2)) (fun _ ↦ R ^ 2)
        (fun n ↦ (((hmem4 n).aestronglyMeasurable.pow 2).inf aestronglyMeasurable_const).congr
          (.of_forall fun _ ↦ rfl))
        (integrable_const (R ^ 2)) (fun n ↦ .of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (le_min (sq_nonneg _) (sq_nonneg _))]; exact min_le_right _ _)
        (.of_forall fun ω ↦ by
          have h0 : Tendsto (fun n ↦ φ n ω) atTop (𝓝 0) := by
            simpa only [Function.comp_apply, sub_self] using
              (((continuous_eval_const y).comp (Z ω).continuous).continuousAt.tendsto.comp
                hu).sub_const (Z ω s y)
          have hpt := (h0.pow 2).min (tendsto_const_nhds (x := R ^ 2))
          rw [zero_pow two_ne_zero, min_eq_left (sq_nonneg R)] at hpt; exact hpt)
      simpa only [integral_zero] using hdom
    obtain ⟨N, hN⟩ := eventually_atTop.mp (htrunc_tend.eventually
      (gt_mem_nhds (by linarith : 0 < ε / 2)))
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
    have hi_min : Integrable (fun ω ↦ min (φ n ω ^ 2) (R ^ 2)) μ :=
      (integrable_const (R ^ 2)).mono'
        ((((hmem4 n).aestronglyMeasurable.pow 2).inf aestronglyMeasurable_const).congr
          (.of_forall fun _ ↦ rfl)) (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (le_min (sq_nonneg _) (sq_nonneg _))]; exact min_le_right _ _)
    have hi_4 : Integrable (fun ω ↦ R ^ (-2 : ℝ) * |φ n ω| ^ 4) μ :=
      ((hmem4 n).integrable_norm_rpow (by norm_num) (by norm_num) |>.congr
        (.of_forall fun _ ↦ by simp [Real.norm_eq_abs])).const_mul _
    have hsplit := (integral_mono ((hmem4 n).mono_exponent (by norm_num)).integrable_sq
      (hi_min.add hi_4) fun ω ↦ by
        dsimp only [Pi.add_apply]
        by_cases h : φ n ω ^ 2 ≤ R ^ 2
        · rw [min_eq_left h]; linarith [show 0 ≤ R ^ (-2 : ℝ) * |φ n ω| ^ 4 by positivity]
        · have h2 : φ n ω ^ 2 ≤ R ^ (-2 : ℝ) * |φ n ω| ^ 4 := by
            rw [Real.rpow_neg hR.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
              inv_mul_eq_div, le_div_iff₀ (sq_pos_of_pos hR)]
            calc φ n ω ^ 2 * R ^ 2 ≤ φ n ω ^ 2 * φ n ω ^ 2 :=
                  mul_le_mul_of_nonneg_left (not_le.mp h).le (sq_nonneg _)
              _ = |φ n ω| ^ 4 := by rw [← sq_abs (φ n ω)]; ring
          linarith [le_min (sq_nonneg (φ n ω)) (sq_nonneg R)]).trans_eq
      (integral_add hi_min hi_4)
    rw [MeasureTheory.integral_const_mul] at hsplit
    have htail : R ^ (-2 : ℝ) * ∫ ω, |φ n ω| ^ 4 ∂μ ≤ 16 * B / R ^ 2 := by
      rw [Real.rpow_neg hR.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (hL4_bd n) (sq_nonneg R)
    linarith [hN n hn]
  have hnorm_eq : ∀ n, ‖((hZ (u n) y).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)).toLp
        (fun ω ↦ Z ω (u n) y) -
      ((hZ s y).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)).toLp (fun ω ↦ Z ω s y)‖ =
      Real.sqrt (∫ ω, φ n ω ^ 2 ∂μ) := fun n ↦ by
    let f₁ : Lp ℝ 2 μ := ((hZ (u n) y).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)).toLp
      (fun ω ↦ Z ω (u n) y)
    let f₂ : Lp ℝ 2 μ := ((hZ s y).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)).toLp
      (fun ω ↦ Z ω s y)
    change ‖f₁ - f₂‖ = _
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_Lp]; congr 1; refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub f₁ f₂,
      ((hZ (u n) y).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)).coeFn_toLp,
      ((hZ s y).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)).coeFn_toLp] with ω h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  have hlim := (Real.continuous_sqrt.tendsto 0).comp hsq_tend
  rw [Real.sqrt_zero] at hlim
  exact hlim.congr fun n ↦ (hnorm_eq n).symm

private lemma mildShe_space_diff_sq_le {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℝ mΩ} {T : ℝ}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) {α : ℝ} (hα : 0 < α) (hT : 0 < T) (lam : ℝ)
    {z₀ : C(ℝ, ℝ)} {L C_Z : ℝ} (hL : 0 ≤ L)
    (hz₀_lip : ∀ x y : ℝ, |z₀ x - z₀ y| ≤ L * |x - y|)
    {Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ : IsWholeLineMildSheSolution μ ℱ T J α lam z₀ Z)
    (hZ_L2 : ∀ (s : Icc (0 : ℝ) T) (y : ℝ), ∫ ω, Z ω s y ^ 2 ∂μ ≤ C_Z)
    (hZ_L4 : ∀ (s : Icc (0 : ℝ) T) (y : ℝ), MemLp (fun ω ↦ Z ω s y) 4 μ)
    {s : ℝ} (hs : s ∈ Icc 0 T) (y w : ℝ) :
    ‖((hZ_L4 ⟨s, hs⟩ y).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)).toLp
        (fun ω ↦ Z ω ⟨s, hs⟩ y) -
      ((hZ_L4 ⟨s, hs⟩ w).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)).toLp
        (fun ω ↦ Z ω ⟨s, hs⟩ w)‖ ^ 2 ≤
      2 * L ^ 2 * |y - w| ^ 2 +
        2 * lam ^ 2 * C_Z * (9 / (2 * α * Real.sqrt (2 * Real.pi))) * |y - w| := by
  have hC_Z : 0 ≤ C_Z := (integral_nonneg fun _ ↦ sq_nonneg _).trans (hZ_L2 ⟨s, hs⟩ y)
  let Zs : ℝ → Lp ℝ 2 μ := fun u ↦
    ((hZ_L4 ⟨s, hs⟩ u).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)).toLp (fun ω ↦ Z ω ⟨s, hs⟩ u)
  have hZs_mem : ∀ u, (Zs u : Ω → ℝ) =ᵐ[μ] fun ω ↦ Z ω ⟨s, hs⟩ u := fun u ↦
    ((hZ_L4 ⟨s, hs⟩ u).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)).coeFn_toLp
  change ‖Zs y - Zs w‖ ^ 2 ≤ _
  rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
  · have hcal : ∀ ω, Z ω ⟨0, hs⟩ y - Z ω ⟨0, hs⟩ w = z₀ y - z₀ w := fun _ ↦ by
      have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
      rw [show (⟨0, hs⟩ : Icc 0 T) = ⟨0, h0⟩ from rfl, hZ.init h0, hZ.init h0]
    rw [norm_sq_Lp, integral_congr_ae (by
      filter_upwards [Lp.coeFn_sub (Zs y) (Zs w), hZs_mem y, hZs_mem w] with ω h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3, hcal]), integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hl : (z₀ y - z₀ w) ^ 2 ≤ L ^ 2 * |y - w| ^ 2 := by
      rw [← sq_abs (z₀ y - z₀ w), ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hz₀_lip y w) 2
    have hnn : 0 ≤ 2 * lam ^ 2 * C_Z * (9 / (2 * α * Real.sqrt (2 * Real.pi))) * |y - w| := by
      positivity
    nlinarith [sq_nonneg (L * |y - w|)]
  · obtain ⟨hPy, hmild_y⟩ := hZ.mild_eq ⟨s, hs⟩ hs_pos y
    obtain ⟨hPw, hmild_w⟩ := hZ.mild_eq ⟨s, hs⟩ hs_pos w
    let H_diff := lineSheMildIntegrand α lam Z ⟨s, hs⟩ y -
      lineSheMildIntegrand α lam Z ⟨s, hs⟩ w
    have hH_pred := isLinePredictableWalshIntegrand_sub hPy hPw
    have hae : (fun ω ↦ ((Zs y - Zs w : Lp ℝ 2 μ) : Ω → ℝ) ω) =ᵐ[μ] fun ω ↦
        (caloricFlow α z₀ s y - caloricFlow α z₀ s w) + J H_diff ω := by
      filter_upwards [Lp.coeFn_sub (Zs y) (Zs w), hZs_mem y, hZs_mem w,
        hmild_y, hmild_w, IsLineWalshIntegralFor.map_sub hJ hPy hPw] with ω h1 h2 h3 hy hw hsub
      rw [h1, Pi.sub_apply, h2, h3, hy, hw, caloricFlow_of_pos hs_pos,
        caloricFlow_of_pos hs_pos, show J H_diff ω = J _ ω - J _ ω from hsub]; ring
    have hcal_sq : (caloricFlow α z₀ s y - caloricFlow α z₀ s w) ^ 2 ≤ L ^ 2 * |y - w| ^ 2 := by
      rw [← sq_abs (caloricFlow α z₀ s y - caloricFlow α z₀ s w), ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (abs_caloricFlow_sub_le_of_lip hα hL hz₀_lip hs_pos.le y w) 2
    have hisom : ∫ ω, J H_diff ω ^ 2 ∂μ ≤
        lam ^ 2 * C_Z * (9 / (2 * α * Real.sqrt (2 * Real.pi))) * |y - w| := by
      rw [IsLineWalshIntegralFor.isometry_iterated hJ hH_pred]
      have hsplit : (∫ r in Ioi (0 : ℝ), ∫ z : ℝ, ∫ ω, H_diff (r, z) ω ^ 2 ∂μ) =
          ∫ r in Ioc (0 : ℝ) s, ∫ z : ℝ, ∫ ω, H_diff (r, z) ω ^ 2 ∂μ := by
        rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
        congr 1; ext r; by_cases hr : r ∈ Ioc 0 s
        · simp [hr, hr.1]
        · by_cases hr0 : r ∈ Ioi (0 : ℝ)
          · have hnot : ¬ (0 < r ∧ r ≤ s) := fun h ↦ hr ⟨h.1, h.2⟩
            simp [hr, hr0, show ∀ z ω, H_diff (r, z) ω = 0 from fun z ω ↦ by
              simp [H_diff, lineSheMildIntegrand_def, hnot]]
          · simp [hr, hr0]
      rw [hsplit]
      have hint_exp := integrable_Ioc_lineHeatKernel_sub_space_sq_exp hα hs_pos.le (A := 0) le_rfl
        y w
      have hint_dom : IntegrableOn (fun r : ℝ ↦ (lam ^ 2 * C_Z) * ∫ z : ℝ,
          (lineHeatKernel α (s - r) (y - z) - lineHeatKernel α (s - r) (w - z)) ^ 2)
          (Ioc 0 s) := by
        change Integrable _ (volume.restrict (Ioc 0 s))
        simpa only [zero_mul, Real.exp_zero, mul_one] using hint_exp.const_mul (lam ^ 2 * C_Z)
      have hmono : ∫ r in Ioc (0 : ℝ) s, ∫ z : ℝ, ∫ ω, H_diff (r, z) ω ^ 2 ∂μ ≤
          ∫ r in Ioc (0 : ℝ) s, (lam ^ 2 * C_Z) * ∫ z : ℝ,
            (lineHeatKernel α (s - r) (y - z) - lineHeatKernel α (s - r) (w - z)) ^ 2 := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦
            integral_nonneg fun _ ↦ sq_nonneg _) hint_dom ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc,
          ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton s))] with r hr hne
        have hrs : r < s := lt_of_le_of_ne hr.2 hne
        have hrT : r ∈ Icc 0 T := ⟨hr.1.le, hr.2.trans hs.2⟩
        have hrz_int : Integrable (fun z : ℝ ↦ (lam ^ 2 * C_Z) *
            (lineHeatKernel α (s - r) (y - z) - lineHeatKernel α (s - r) (w - z)) ^ 2) := by
          have hi1 := integrable_lineHeatKernel_sq_mul_exp_abs hα (sub_pos.mpr hrs) 0 y
          have hi2 := integrable_lineHeatKernel_sq_mul_exp_abs hα (sub_pos.mpr hrs) 0 w
          simp only [zero_mul, Real.exp_zero, mul_one] at hi1 hi2
          refine (((hi1.const_mul 2).add (hi2.const_mul 2)).const_mul (lam ^ 2 * C_Z)
            ).mono' (((continuous_lineHeatKernel_of_pos hα (sub_pos.mpr hrs)).comp
              (continuous_const.sub continuous_id) |>.sub
              ((continuous_lineHeatKernel_of_pos hα (sub_pos.mpr hrs)).comp
              (continuous_const.sub continuous_id)) |>.pow 2).const_mul _
              |>.aestronglyMeasurable) (.of_forall fun z ↦ ?_)
          rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (sq_nonneg _))]
          dsimp only [Pi.add_apply]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          nlinarith [sq_nonneg
            (lineHeatKernel α (s - r) (y - z) + lineHeatKernel α (s - r) (w - z))]
        rw [← MeasureTheory.integral_const_mul]
        refine integral_mono_of_nonneg
          (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hrz_int
          (ae_of_all _ fun z ↦ ?_)
        dsimp only
        have hfn : (fun ω ↦ H_diff (r, z) ω ^ 2) = fun ω ↦
            (lam ^ 2 * (lineHeatKernel α (s - r) (y - z) -
              lineHeatKernel α (s - r) (w - z)) ^ 2) * Z ω ⟨r, hrT⟩ z ^ 2 := funext fun ω ↦ by
          change (lineSheMildIntegrand α lam Z ⟨s, hs⟩ y (r, z) ω -
            lineSheMildIntegrand α lam Z ⟨s, hs⟩ w (r, z) ω) ^ 2 = _
          rw [lineSheMildIntegrand_of_mem α lam Z ⟨s, hs⟩ y (sz := (r, z)) ⟨hr.1, hr.2⟩,
            lineSheMildIntegrand_of_mem α lam Z ⟨s, hs⟩ w (sz := (r, z)) ⟨hr.1, hr.2⟩]
          ring
        rw [hfn, MeasureTheory.integral_const_mul]
        exact (mul_le_mul_of_nonneg_left (hZ_L2 ⟨r, hrT⟩ z) (by positivity)).trans_eq (by ring)
      rw [MeasureTheory.integral_const_mul] at hmono
      exact hmono.trans ((mul_le_mul_of_nonneg_left
        (integral_Ioc_lineHeatKernel_sub_space_sq_le hα hs_pos.le y w) (by positivity)).trans_eq
        (by ring))
    have hmem_J := (hJ.isometry _ hH_pred).1
    have hL2_le : ‖Zs y - Zs w‖ ^ 2 ≤
        2 * (caloricFlow α z₀ s y - caloricFlow α z₀ s w) ^ 2 + 2 * ∫ ω, J H_diff ω ^ 2 ∂μ := by
      rw [norm_sq_Lp, integral_congr_ae (hae.mono fun ω hω ↦ by dsimp only at hω; rw [hω])]
      have hdom := ((integrable_const ((caloricFlow α z₀ s y - caloricFlow α z₀ s w) ^ 2)
        ).add hmem_J.integrable_sq).const_mul 2
      refine (integral_mono
        ((memLp_const (caloricFlow α z₀ s y - caloricFlow α z₀ s w)).add hmem_J).integrable_sq
        hdom fun ω ↦ by
          dsimp only [Pi.add_apply]
          nlinarith [sq_nonneg ((caloricFlow α z₀ s y - caloricFlow α z₀ s w) - J H_diff ω)]
        ).trans_eq ?_
      have hadd := integral_add
        (integrable_const ((caloricFlow α z₀ s y - caloricFlow α z₀ s w) ^ 2)) hmem_J.integrable_sq
      simp_rw [Pi.add_apply]
      rw [integral_const_mul, hadd, integral_const, probReal_univ, smul_eq_mul, one_mul, mul_add]
    linarith

private lemma kern_conv_sq_integrable {α u : ℝ} (hα : 0 < α) (hu : 0 < u) (y : ℝ)
    {h : ℝ → ℝ} (hh_nn : ∀ w', 0 ≤ h w') (hh_int : Integrable h) :
    Integrable (fun w : ℝ ↦ ∫ w' : ℝ, h w' * lineHeatKernel α u (y - (w + w')) ^ 2) ∧
      ∫ w : ℝ, (∫ w' : ℝ, h w' * lineHeatKernel α u (y - (w + w')) ^ 2) =
        (∫ w' : ℝ, h w') * (4 * Real.pi * α * u) ^ (-(1 / 2 : ℝ)) := by
  let G_h : ℝ → ℝ → ℝ := fun w' w ↦ h w' * lineHeatKernel α u (y - (w + w')) ^ 2
  have hG_m : AEStronglyMeasurable (Function.uncurry G_h) (volume.prod volume) :=
    (hh_int.aestronglyMeasurable.comp_fst).mul (((continuous_lineHeatKernel_of_pos hα hu).comp
      (continuous_const.sub (continuous_snd.add continuous_fst))).pow 2).aestronglyMeasurable
  have hG_int : Integrable (Function.uncurry G_h) (volume.prod volume) := by
    refine (integrable_prod_iff hG_m).mpr ⟨.of_forall fun w' ↦ ?_, ?_⟩
    · have hk := (integrable_lineHeatKernel_sq_mul_exp_abs hα hu 0 (y - w')).const_mul (h w')
      simp only [zero_mul, Real.exp_zero, mul_one] at hk
      exact hk.congr (.of_forall fun w ↦ by dsimp only [Function.uncurry, G_h]; ring_nf)
    · refine (hh_int.mul_const ((4 * Real.pi * α * u) ^ (-(1 / 2 : ℝ)))).mono'
        hG_m.norm.integral_prod_right' (.of_forall fun w' ↦ ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
        show ∫ w, ‖Function.uncurry G_h (w', w)‖ =
            h w' * ∫ w, lineHeatKernel α u (y - (w + w')) ^ 2 by
          rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun w ↦
            Real.norm_of_nonneg (mul_nonneg (hh_nn w') (sq_nonneg _)))]
      have hcov : ∫ w : ℝ, lineHeatKernel α u (y - (w + w')) ^ 2 =
          ∫ w : ℝ, lineHeatKernel α u ((y - w') - w) ^ 2 :=
        integral_congr_ae (.of_forall fun w ↦ by ring_nf)
      rw [hcov, integral_lineHeatKernel_sq hα hu (y - w')]
  refine ⟨hG_int.integral_prod_right.congr (.of_forall fun w ↦ rfl), ?_⟩
  have hswap := integral_integral_swap hG_int; simp_rw [G_h] at hswap
  calc ∫ w, ∫ w', h w' * lineHeatKernel α u (y - (w + w')) ^ 2
      = ∫ w', ∫ w, h w' * lineHeatKernel α u (y - (w + w')) ^ 2 := hswap.symm
    _ = ∫ w', h w' * (4 * Real.pi * α * u) ^ (-(1 / 2 : ℝ)) :=
        integral_congr_ae (.of_forall fun w' ↦ by
          dsimp only; rw [MeasureTheory.integral_const_mul,
            show ∫ w, lineHeatKernel α u (y - (w + w')) ^ 2 =
              ∫ w, lineHeatKernel α u ((y - w') - w) ^ 2 from
              integral_congr_ae (.of_forall fun w ↦ by ring_nf),
            integral_lineHeatKernel_sq hα hu (y - w')])
    _ = (∫ w', h w') * (4 * Real.pi * α * u) ^ (-(1 / 2 : ℝ)) :=
        MeasureTheory.integral_mul_const _ _

private lemma var_abs_mollifierKernel_integrable {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun w' : ℝ ↦ w' ^ 2 * mollifierKernel ε w') ∧
      Integrable (fun w' : ℝ ↦ |w'| * mollifierKernel ε w') := by
  have hvar : Integrable (fun w' : ℝ ↦ w' ^ 2 * mollifierKernel ε w') := by
    let v : ℝ≥0 := ⟨ε ^ 2, sq_nonneg ε⟩
    have hv_ne : v ≠ 0 := fun h0 ↦ (sq_pos_of_pos hε).ne' (congrArg NNReal.toReal h0)
    have h := (ProbabilityTheory.memLp_id_gaussianReal (μ := (0 : ℝ)) (v := v) 2).integrable_sq
    rw [ProbabilityTheory.gaussianReal_of_var_ne_zero 0 hv_ne,
      integrable_withDensity_iff_integrable_smul₀'
        (ProbabilityTheory.measurable_gaussianPDF 0 v).aemeasurable
        (.of_forall fun _ ↦ ProbabilityTheory.gaussianPDF_lt_top)] at h
    refine h.congr (.of_forall fun w' ↦ ?_)
    dsimp only
    rw [ProbabilityTheory.toReal_gaussianPDF, smul_eq_mul, mul_comm,
      ProbabilityTheory.gaussianPDFReal_def, mollifierKernel_def,
      lineHeatKernel_of_pos zero_lt_one (sq_pos_of_pos hε), Real.sqrt_eq_rpow,
      Real.rpow_neg (by positivity)]
    have hv : (v : ℝ) = ε ^ 2 := rfl
    rw [hv]; dsimp only [id_eq]; ring_nf
  have habs : Integrable (fun w' : ℝ ↦ |w'| * mollifierKernel ε w') := by
    refine ((hvar.const_mul (1 / (2 * ε))).add
      ((integrable_mollifierKernel hε).const_mul (ε / 2))).mono'
      (continuous_abs.aestronglyMeasurable.mul
        (continuous_mollifierKernel' ε).aestronglyMeasurable) (.of_forall fun w' ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (mollifierKernel_nonneg _ _)), Pi.add_apply]
    have hsq : 2 * ε * |w'| ≤ w' ^ 2 + ε ^ 2 := by nlinarith [sq_nonneg (|w'| - ε), sq_abs w']
    have hle : |w'| ≤ (1 / (2 * ε)) * w' ^ 2 + ε / 2 := by
      calc |w'| = (2 * ε * |w'|) / (2 * ε) := by field_simp
        _ ≤ (w' ^ 2 + ε ^ 2) / (2 * ε) := div_le_div_of_nonneg_right hsq (by positivity)
        _ = (1 / (2 * ε)) * w' ^ 2 + ε / 2 := by field_simp
    nlinarith [mollifierKernel_nonneg ε w']
  exact ⟨hvar, habs⟩

private lemma continuousOn_mollifiedConv {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {α T M ε s : ℝ} (hα : 0 < α) (hε : 0 < ε)
    {uLp : ℝ → ℝ → Lp ℝ 2 μ}
    (hu_cont : ContinuousOn (fun q : ℝ × ℝ ↦ uLp q.1 q.2) (Ici (0 : ℝ) ×ˢ univ))
    (hu_le : ∀ {r : ℝ}, r ∈ Ioc 0 T → ∀ w : ℝ, ‖uLp r w‖ ^ 2 ≤ M) (hs : s ∈ Ioc 0 T) (y : ℝ) :
    ContinuousOn (fun z : ℝ × ℝ ↦ ∫ w' : ℝ,
        (lineHeatKernel α (s - z.1) (y - (z.2 + w')) * mollifierKernel ε w') •
          uLp z.1 (z.2 + w')) (Ioo 0 s ×ˢ univ) := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
  intro q p hq
  have hp_tend : Tendsto (fun n ↦ (q n).1) atTop (𝓝 p.1) :=
    continuous_subtype_val.continuousAt.tendsto.comp hq
  have hsr_pos : 0 < (s - p.1.1) / 2 := half_pos (sub_pos.mpr p.2.1.2)
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.1
    (continuous_fst.continuousAt.tendsto.comp hp_tend)).2 ((p.1.1 + s) / 2) (by linarith [p.2.1.2]))
  let C_dom : ℝ := (2 * Real.pi * α * ((s - p.1.1) / 2)) ^ (-(1 / 2 : ℝ)) * Real.sqrt M
  refine (tendsto_add_atTop_iff_nat N).mp ?_
  refine tendsto_integral_of_dominated_convergence (fun w' ↦ C_dom * mollifierKernel ε w')
    (fun n ↦ (((continuous_lineHeatKernel_of_pos hα (sub_pos.mpr
      (q (n + N)).2.1.2)).comp (continuous_const.sub (continuous_const.add continuous_id))
      ).mul (continuous_mollifierKernel' ε)).smul (hu_cont.comp_continuous
      ((continuous_const (y := (q (n + N)).1.1)).prodMk
      (continuous_const.add continuous_id)) fun _ ↦ ⟨(q (n + N)).2.1.1.le, mem_univ _⟩)
      |>.aestronglyMeasurable)
    ((integrable_mollifierKernel hε).const_mul C_dom) (fun n ↦ .of_forall fun w' ↦ ?_)
    (.of_forall fun w' ↦ ?_)
  · have hqn := hN (n + N) (Nat.le_add_left _ _)
    dsimp only [Function.comp_apply] at hqn
    have hsr_n : 0 < s - (q (n + N)).1.1 := sub_pos.mpr (q (n + N)).2.1.2
    have hle : (s - p.1.1) / 2 ≤ s - (q (n + N)).1.1 := by linarith
    have hk_le : lineHeatKernel α (s - (q (n + N)).1.1) (y - ((q (n + N)).1.2 + w')) ≤
        (2 * Real.pi * α * ((s - p.1.1) / 2)) ^ (-(1 / 2 : ℝ)) := by
      rw [lineHeatKernel_of_pos hα hsr_n]
      refine (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
        (by positivity)))).trans (Real.rpow_le_rpow_of_nonpos (by positivity)
        (mul_le_mul_of_nonneg_left hle (by positivity)) (by norm_num))
    have hu_n : ‖uLp (q (n + N)).1.1 ((q (n + N)).1.2 + w')‖ ≤ Real.sqrt M := by
      rw [← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt (hu_le ⟨(q (n + N)).2.1.1, (q (n + N)).2.1.2.le.trans hs.2⟩ _)
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (lineHeatKernel_nonneg _ _ _)
      (mollifierKernel_nonneg _ _))]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right hk_le (mollifierKernel_nonneg _ _))
      hu_n (norm_nonneg _) (mul_nonneg (by positivity) (mollifierKernel_nonneg _ _))).trans_eq
      (by dsimp only [C_dom]; ring)
  · have hq_shift : Tendsto (fun n ↦ (q (n + N)).1) atTop (𝓝 p.1) :=
      hp_tend.comp (tendsto_add_atTop_nat N)
    have hpt1 : Continuous (fun z : {r : ℝ // r < s} × ℝ ↦
        (2 * Real.pi * α * (s - z.1.1)) ^ (-(1 / 2 : ℝ))) :=
      Continuous.rpow_const (continuous_const.mul
        (continuous_const.sub (continuous_subtype_val.comp continuous_fst)))
        fun z ↦ Or.inl (mul_pos (by positivity) (sub_pos.mpr z.1.2)).ne'
    have hpt2 : Continuous (fun z : {r : ℝ // r < s} × ℝ ↦
        Real.exp (-((y - (z.2 + w')) ^ 2) / (2 * α * (s - z.1.1)))) :=
      Real.continuous_exp.comp (((continuous_const.sub (continuous_snd.add continuous_const)
        ).pow 2).neg.div (continuous_const.mul (continuous_const.sub
        (continuous_subtype_val.comp continuous_fst)))
        fun z ↦ (mul_pos (by positivity) (sub_pos.mpr z.1.2)).ne')
    let ψ : ℕ → {r : ℝ // r < s} × ℝ := fun n ↦
      (⟨(q (n + N)).1.1, (q (n + N)).2.1.2⟩, (q (n + N)).1.2)
    have hψ_tend : Tendsto ψ atTop (𝓝 (⟨p.1.1, p.2.1.2⟩, p.1.2)) := by
      rw [nhds_prod_eq]
      exact (tendsto_subtype_rng.mpr (continuous_fst.continuousAt.tendsto.comp hq_shift)).prodMk
        (continuous_snd.continuousAt.tendsto.comp hq_shift)
    have hlim := ((hpt1.mul hpt2).continuousAt.tendsto.comp hψ_tend).congr'
      (Eventually.of_forall fun n ↦
        (lineHeatKernel_of_pos hα (sub_pos.mpr (q (n + N)).2.1.2) _).symm)
    have hk_pt' : Tendsto (fun n ↦ lineHeatKernel α (s - (q (n + N)).1.1)
        (y - ((q (n + N)).1.2 + w'))) atTop
        (𝓝 (lineHeatKernel α (s - p.1.1) (y - (p.1.2 + w')))) := by
      simpa only [Pi.mul_apply, ← lineHeatKernel_of_pos hα (sub_pos.mpr p.2.1.2)] using hlim
    have harg : Tendsto (fun n ↦ ((q (n + N)).1.1, (q (n + N)).1.2 + w')) atTop
        (𝓝[Ici (0 : ℝ) ×ˢ univ] (p.1.1, p.1.2 + w')) :=
      tendsto_nhdsWithin_iff.mpr ⟨by
        rw [nhds_prod_eq]
        exact (continuous_fst.continuousAt.tendsto.comp hq_shift).prodMk
          ((continuous_snd.continuousAt.tendsto.comp hq_shift).add tendsto_const_nhds),
        Eventually.of_forall fun n ↦ ⟨(q (n + N)).2.1.1.le, mem_univ _⟩⟩
    have hu_pt : Tendsto (fun n ↦ uLp (q (n + N)).1.1 ((q (n + N)).1.2 + w')) atTop
        (𝓝 (uLp p.1.1 (p.1.2 + w'))) :=
      (hu_cont.continuousWithinAt (x := (p.1.1, p.1.2 + w')) ⟨p.2.1.1.le, mem_univ _⟩).tendsto.comp
        harg
    exact (hk_pt'.mul_const (mollifierKernel ε w')).smul hu_pt

private lemma mollifiedFeynmanKac_slice_bd
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {α T L C_Z B_ε ε s : ℝ} (hα : 0 < α) (hε : 0 < ε) (hC_Z : 0 ≤ C_Z)
    (lam : ℝ) {uLp ZLp : ℝ → ℝ → Lp ℝ 2 μ}
    (hZLp_norm_sq : ∀ {r : ℝ}, r ∈ Icc 0 T → ∀ (y : ℝ), ‖ZLp r y‖ ^ 2 ≤ C_Z)
    (hZ_space_diff : ∀ {r : ℝ}, r ∈ Icc 0 T → ∀ (y w : ℝ),
      ‖ZLp r y - ZLp r w‖ ^ 2 ≤
        2 * L ^ 2 * |y - w| ^ 2 +
          2 * lam ^ 2 * C_Z * (9 / (2 * α * Real.sqrt (2 * Real.pi))) * |y - w|)
    (hZ_cont_prod : ContinuousOn (fun q : ℝ × ℝ ↦ ZLp q.1 q.2) (Icc 0 T ×ˢ univ))
    (hu_cont : ContinuousOn (fun q : ℝ × ℝ ↦ uLp q.1 q.2) (Ici (0 : ℝ) ×ˢ univ))
    {f_ε : ℝ → ℝ} (hf_bd : ∀ {r : ℝ}, r ∈ Ioc 0 T → ∀ w : ℝ,
      ‖uLp r w - ZLp r w‖ ^ 2 ≤ 2 * B_ε + 2 * C_Z)
    (hf_pt : ∀ {r : ℝ}, r ∈ Ioc 0 T → ∀ (w : ℝ), ‖uLp r w - ZLp r w‖ ^ 2 ≤ f_ε r)
    (hs : s ∈ Ioc 0 T) (y : ℝ)
    {F : ℝ × ℝ → Lp ℝ 2 μ}
    (hF_eq : ∀ {r : ℝ}, r ∈ Ioo 0 s → ∀ w : ℝ, F (r, w) = lam •
      ((∫ w' : ℝ, (lineHeatKernel α (s - r) (y - (w + w')) * mollifierKernel ε w') •
        uLp r (w + w')) - lineHeatKernel α (s - r) (y - w) • ZLp r w))
    (hF_cont : ContinuousOn F (Ioo 0 s ×ˢ univ)) :
    ∀ r ∈ Ioo (0 : ℝ) s,
      Integrable (fun w : ℝ ↦ ‖F (r, w)‖ ^ 2) ∧
        ∫ w : ℝ, ‖F (r, w)‖ ^ 2 ≤ 3 * lam ^ 2 * (f_ε r * ((4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) *
          (s - r) ^ (-(1 / 2 : ℝ))) + (2 * L ^ 2 * ε ^ 2 +
          2 * lam ^ 2 * C_Z * (9 / (2 * α * Real.sqrt (2 * Real.pi))) * ε) *
          ((4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) * (s - r) ^ (-(1 / 2 : ℝ))) +
          C_Z * ∫ w : ℝ, (lineHeatKernel α (s - r + ε ^ 2 / α) (y - w) -
            lineHeatKernel α (s - r) (y - w)) ^ 2) := by
  let C_G : ℝ := 9 / (2 * α * Real.sqrt (2 * Real.pi))
  have hC_G : 0 ≤ C_G := by positivity
  obtain ⟨hvar_int, habs_int⟩ := var_abs_mollifierKernel_integrable hε
  let h₂ : ℝ → ℝ := fun w' ↦
    mollifierKernel ε w' * (2 * L ^ 2 * w' ^ 2 + 2 * lam ^ 2 * C_Z * C_G * |w'|)
  have hh₂_nn : ∀ w', 0 ≤ h₂ w' := fun w' ↦ mul_nonneg (mollifierKernel_nonneg _ _) (by positivity)
  have hh₂_int : Integrable h₂ :=
    ((hvar_int.const_mul (2 * L ^ 2)).add (habs_int.const_mul (2 * lam ^ 2 * C_Z * C_G))).congr
      (.of_forall fun w' ↦ by dsimp only [h₂, Pi.add_apply]; ring)
  have hh₂_int_le : ∫ w', h₂ w' ≤ 2 * L ^ 2 * ε ^ 2 + 2 * lam ^ 2 * C_Z * C_G * ε := by
    rw [show h₂ = fun w' ↦ (2 * L ^ 2) * (w' ^ 2 * mollifierKernel ε w') +
        (2 * lam ^ 2 * C_Z * C_G) * (|w'| * mollifierKernel ε w') from funext fun _ ↦ by
        dsimp only [h₂]; ring,
      integral_add (hvar_int.const_mul _) (habs_int.const_mul _), MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul, integral_mollifierKernel_sq_moment hε]
    exact add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (integral_mollifierKernel_abs_le hε) (by positivity))
  intro r hr
  have hsr : 0 < s - r := sub_pos.mpr hr.2
  have hrT : r ∈ Ioc 0 T := ⟨hr.1, hr.2.le.trans hs.2⟩
  have hrIcc : r ∈ Icc 0 T := ⟨hr.1.le, hr.2.le.trans hs.2⟩
  let K_r := (2 * Real.pi * α * (s - r)) ^ (-(1 / 2 : ℝ))
  have hk_bd : ∀ u : ℝ, lineHeatKernel α (s - r) u ≤ K_r := fun u ↦ by
    rw [lineHeatKernel_of_pos hα hsr]
    exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
  obtain ⟨hi1_w, hev1_w⟩ := kern_conv_sq_integrable hα hsr y
    (mollifierKernel_nonneg ε) (integrable_mollifierKernel hε)
  obtain ⟨hi2_w, hev2_w⟩ := kern_conv_sq_integrable hα hsr y hh₂_nn hh₂_int
  have hi3_w : Integrable (fun w : ℝ ↦
      (lineHeatKernel α (s - r + ε ^ 2 / α) (y - w) - lineHeatKernel α (s - r) (y - w)) ^ 2) := by
    have ha := integrable_lineHeatKernel_sq_mul_exp_abs hα
      (by positivity : 0 < s - r + ε ^ 2 / α) 0 y
    have hb := integrable_lineHeatKernel_sq_mul_exp_abs hα hsr 0 y
    simp only [zero_mul, Real.exp_zero, mul_one] at ha hb
    refine ((ha.const_mul 2).add (hb.const_mul 2)).mono'
      ((((continuous_lineHeatKernel_of_pos hα (by positivity)).comp
        (continuous_const.sub continuous_id)).sub ((continuous_lineHeatKernel_of_pos hα hsr
        ).comp (continuous_const.sub continuous_id))).pow 2).aestronglyMeasurable
      (.of_forall fun w ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (lineHeatKernel α (s - r + ε ^ 2 / α) (y - w) +
      lineHeatKernel α (s - r) (y - w))]
  let bound_w : ℝ → ℝ := fun w ↦ 3 * lam ^ 2 * (f_ε r * (∫ w', mollifierKernel ε w' *
      lineHeatKernel α (s - r) (y - (w + w')) ^ 2) + (∫ w', h₂ w' *
      lineHeatKernel α (s - r) (y - (w + w')) ^ 2) + C_Z *
      (lineHeatKernel α (s - r + ε ^ 2 / α) (y - w) - lineHeatKernel α (s - r) (y - w)) ^ 2)
  have hdom_w : Integrable bound_w :=
    (((hi1_w.const_mul (f_ε r)).add hi2_w).add (hi3_w.const_mul C_Z)).const_mul _
  have hpt_w : ∀ w : ℝ, ‖F (r, w)‖ ^ 2 ≤ bound_w w := fun w ↦ by
    have hT_cont : Continuous (fun w' : ℝ ↦ lineHeatKernel α (s - r) (y - (w + w'))) :=
      (continuous_lineHeatKernel_of_pos hα hsr).comp
        (continuous_const.sub (continuous_const.add continuous_id))
    have hu_cw : Continuous (fun w' : ℝ ↦ uLp r (w + w')) := hu_cont.comp_continuous
      ((continuous_const (y := r)).prodMk (continuous_const.add continuous_id))
      fun _ ↦ ⟨hr.1.le, mem_univ _⟩
    have hZ_cw : Continuous (fun w' : ℝ ↦ ZLp r (w + w')) := hZ_cont_prod.comp_continuous
      ((continuous_const (y := r)).prodMk (continuous_const.add continuous_id))
      fun _ ↦ ⟨hrIcc, mem_univ _⟩
    have hv1_int : Integrable (fun w' ↦ mollifierKernel ε w' •
        (lineHeatKernel α (s - r) (y - (w + w')) • (uLp r (w + w') - ZLp r (w + w')))) := by
      refine ((integrable_mollifierKernel hε).const_mul (K_r * Real.sqrt (2 * B_ε + 2 * C_Z))).mono'
        ((continuous_mollifierKernel' ε).smul (hT_cont.smul
        (hu_cw.sub hZ_cw))).aestronglyMeasurable (.of_forall fun w' ↦ ?_)
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (mollifierKernel_nonneg _ _),
        Real.norm_of_nonneg (lineHeatKernel_nonneg _ _ _), ← Real.sqrt_sq (norm_nonneg _)]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul (hk_bd _)
        (Real.sqrt_le_sqrt (hf_bd hrT (w + w')))
        (Real.sqrt_nonneg _) (by positivity)) (mollifierKernel_nonneg _ _)).trans_eq (by ring)
    have hv2_int : Integrable (fun w' ↦ mollifierKernel ε w' •
        (lineHeatKernel α (s - r) (y - (w + w')) • (ZLp r (w + w') - ZLp r w))) := by
      refine ((integrable_mollifierKernel hε).const_mul (K_r * (2 * Real.sqrt C_Z))).mono'
        ((continuous_mollifierKernel' ε).smul (hT_cont.smul (hZ_cw.sub continuous_const))
        ).aestronglyMeasurable (.of_forall fun w' ↦ ?_)
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (mollifierKernel_nonneg _ _),
        Real.norm_of_nonneg (lineHeatKernel_nonneg _ _ _)]
      have hn : ‖ZLp r (w + w') - ZLp r w‖ ≤ 2 * Real.sqrt C_Z := by
        have h1 : ∀ u, ‖ZLp r u‖ ≤ Real.sqrt C_Z := fun u ↦ by
          rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt (hZLp_norm_sq hrIcc u)
        exact (norm_sub_le _ _).trans (by linarith [h1 (w + w'), h1 w])
      exact (mul_le_mul_of_nonneg_left (mul_le_mul (hk_bd _) hn (norm_nonneg _) (by positivity))
        (mollifierKernel_nonneg _ _)).trans_eq (by ring)
    have hk_moll_int : Integrable (fun w' : ℝ ↦
        mollifierKernel ε w' * lineHeatKernel α (s - r) (y - (w + w'))) :=
      ((integrable_mollifierKernel hε).const_mul K_r).mono'
        ((continuous_mollifierKernel' ε).mul hT_cont).aestronglyMeasurable (.of_forall fun w' ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (mollifierKernel_nonneg _ _)
            (lineHeatKernel_nonneg _ _ _))]
          exact (mul_le_mul_of_nonneg_left (hk_bd _)
            (mollifierKernel_nonneg _ _)).trans_eq (mul_comm _ _))
    let T1 : Lp ℝ 2 μ := ∫ w', mollifierKernel ε w' •
      (lineHeatKernel α (s - r) (y - (w + w')) • (uLp r (w + w') - ZLp r (w + w')))
    let T2 : Lp ℝ 2 μ := ∫ w', mollifierKernel ε w' •
      (lineHeatKernel α (s - r) (y - (w + w')) • (ZLp r (w + w') - ZLp r w))
    let T3 : Lp ℝ 2 μ := (lineHeatKernel α (s - r + ε ^ 2 / α) (y - w) -
      lineHeatKernel α (s - r) (y - w)) • ZLp r w
    have hT_sum : (∫ w' : ℝ, (lineHeatKernel α (s - r) (y - (w + w')) * mollifierKernel ε w') •
          uLp r (w + w')) - lineHeatKernel α (s - r) (y - w) • ZLp r w = T1 + T2 + T3 := by
      have hconv_val : ∫ w' : ℝ, mollifierKernel ε w' * lineHeatKernel α (s - r) (y - (w + w')) =
          lineHeatKernel α (s - r + ε ^ 2 / α) (y - w) := by
        rw [show (fun w' : ℝ ↦ mollifierKernel ε w' * lineHeatKernel α (s - r) (y - (w + w'))) =
          fun w' ↦ lineHeatKernel α (s - r) ((y - w) - w') * mollifierKernel ε w' from
          funext fun w' ↦ by rw [mul_comm, sub_add_eq_sub_sub]]
        exact lineHeatKernel_conv_mollifier hα hsr hε (y - w)
      have hTZ : (∫ w' : ℝ, (mollifierKernel ε w' *
          lineHeatKernel α (s - r) (y - (w + w'))) • ZLp r w) -
          lineHeatKernel α (s - r) (y - w) • ZLp r w = T3 := by
        rw [integral_smul_const, hconv_val]; dsimp only [T3]; rw [sub_smul]
      have hsum12_ae : (fun w' ↦ mollifierKernel ε w' •
            (lineHeatKernel α (s - r) (y - (w + w')) • (uLp r (w + w') - ZLp r (w + w'))) +
            mollifierKernel ε w' • (lineHeatKernel α (s - r) (y - (w + w')) •
              (ZLp r (w + w') - ZLp r w))) = fun w' ↦ (mollifierKernel ε w' *
            lineHeatKernel α (s - r) (y - (w + w'))) • (uLp r (w + w') - ZLp r w) :=
        funext fun w' ↦ by rw [← smul_add, ← smul_add, sub_add_sub_cancel, smul_smul]
      have hsum12 : T1 + T2 = ∫ w', (mollifierKernel ε w' *
          lineHeatKernel α (s - r) (y - (w + w'))) • (uLp r (w + w') - ZLp r w) :=
        (integral_add hv1_int hv2_int).symm.trans (integral_congr_ae (.of_forall fun w' ↦ by
          dsimp only [Pi.add_apply]; exact congrFun hsum12_ae w'))
      have h12_int : Integrable (fun w' ↦ (mollifierKernel ε w' *
          lineHeatKernel α (s - r) (y - (w + w'))) • (uLp r (w + w') - ZLp r w)) :=
        (hv1_int.add hv2_int).congr (.of_forall fun w' ↦ by
          dsimp only [Pi.add_apply]; exact congrFun hsum12_ae w')
      have h123 : T1 + T2 + ∫ w' : ℝ, (mollifierKernel ε w' *
          lineHeatKernel α (s - r) (y - (w + w'))) • ZLp r w =
          ∫ w' : ℝ, (lineHeatKernel α (s - r) (y - (w + w')) * mollifierKernel ε w') •
            uLp r (w + w') := by
        rw [hsum12, ← integral_add h12_int (hk_moll_int.smul_const _)]
        refine integral_congr_ae (.of_forall fun w' ↦ ?_)
        dsimp only [Pi.add_apply]; rw [← smul_add, sub_add_cancel, mul_comm]
      rw [← hTZ, ← h123]; abel
    have hT1_bd : ‖T1‖ ^ 2 ≤ f_ε r * ∫ w', mollifierKernel ε w' *
        lineHeatKernel α (s - r) (y - (w + w')) ^ 2 := by
      have hkg : Integrable (fun w' ↦ mollifierKernel ε w' *
          ‖lineHeatKernel α (s - r) (y - (w + w')) • (uLp r (w + w') - ZLp r (w + w'))‖ ^ 2) :=
        ((integrable_mollifierKernel hε).const_mul (K_r ^ 2 * (2 * B_ε + 2 * C_Z))).mono'
          (((continuous_mollifierKernel' ε).mul ((hT_cont.smul
            (hu_cw.sub hZ_cw)).norm.pow 2)).aestronglyMeasurable) (.of_forall fun w' ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (mollifierKernel_nonneg _ _) (sq_nonneg _)),
            norm_smul, Real.norm_of_nonneg (lineHeatKernel_nonneg _ _ _), mul_pow]
          exact (mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀
            (lineHeatKernel_nonneg _ _ _) (hk_bd _) 2) (hf_bd hrT _) (sq_nonneg _)
            (by positivity)) (mollifierKernel_nonneg _ _)).trans_eq (by ring))
      have hi1_w' : Integrable (fun w' ↦ f_ε r * (mollifierKernel ε w' *
          lineHeatKernel α (s - r) (y - (w + w')) ^ 2)) :=
        (((integrable_mollifierKernel hε).const_mul (K_r ^ 2)).mono'
          ((continuous_mollifierKernel' ε).mul (hT_cont.pow 2)).aestronglyMeasurable
          (.of_forall fun w' ↦ by
            dsimp only [Pi.mul_apply, Pi.pow_apply]
            rw [Real.norm_of_nonneg (mul_nonneg (mollifierKernel_nonneg _ _) (sq_nonneg _))]
            exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (lineHeatKernel_nonneg _ _ _)
              (hk_bd _) 2) (mollifierKernel_nonneg _ _)).trans_eq (mul_comm _ _))).const_mul (f_ε r)
      have hcs := norm_integral_sq_le_mul_integral_norm_sq (mollifierKernel_nonneg ε)
        (integrable_mollifierKernel hε) (hT_cont.smul (hu_cw.sub hZ_cw)).aestronglyMeasurable hkg
      rw [integral_mollifierKernel hε, one_mul] at hcs
      refine hcs.trans ((integral_mono hkg hi1_w' fun w' ↦ ?_).trans_eq
        (MeasureTheory.integral_const_mul (f_ε r) _))
      dsimp only [Pi.smul_apply, Pi.sub_apply]
      rw [norm_smul, Real.norm_of_nonneg (lineHeatKernel_nonneg _ _ _), mul_pow]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hf_pt hrT _)
        (sq_nonneg _)) (mollifierKernel_nonneg _ _)).trans_eq (by ring)
    have hT2_bd : ‖T2‖ ^ 2 ≤ ∫ w', h₂ w' * lineHeatKernel α (s - r) (y - (w + w')) ^ 2 := by
      have hkg : Integrable (fun w' ↦ mollifierKernel ε w' *
          ‖lineHeatKernel α (s - r) (y - (w + w')) • (ZLp r (w + w') - ZLp r w)‖ ^ 2) :=
        ((integrable_mollifierKernel hε).const_mul (K_r ^ 2 * (4 * C_Z))).mono'
          (((continuous_mollifierKernel' ε).mul ((hT_cont.smul
            (hZ_cw.sub continuous_const)).norm.pow 2)).aestronglyMeasurable) (.of_forall fun w' ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (mollifierKernel_nonneg _ _) (sq_nonneg _)),
            norm_smul, Real.norm_of_nonneg (lineHeatKernel_nonneg _ _ _), mul_pow]
          have hzd : ‖ZLp r (w + w') - ZLp r w‖ ^ 2 ≤ 4 * C_Z := by
            have h1 := hZLp_norm_sq hrIcc (w + w'); have h2 := hZLp_norm_sq hrIcc w
            have h3 := norm_sub_le (ZLp r (w + w')) (ZLp r w)
            nlinarith [sq_nonneg (‖ZLp r (w + w')‖ - ‖ZLp r w‖),
              norm_nonneg (ZLp r (w + w') - ZLp r w)]
          exact (mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀
            (lineHeatKernel_nonneg _ _ _) (hk_bd _) 2) hzd (sq_nonneg _)
            (by positivity)) (mollifierKernel_nonneg _ _)).trans_eq (by ring))
      have hi2_w' : Integrable (fun w' ↦ h₂ w' * lineHeatKernel α (s - r) (y - (w + w')) ^ 2) :=
        (hh₂_int.const_mul (K_r ^ 2)).mono'
          (hh₂_int.aestronglyMeasurable.mul (hT_cont.pow 2).aestronglyMeasurable)
          (.of_forall fun w' ↦ by
            rw [Real.norm_of_nonneg (mul_nonneg (hh₂_nn w') (sq_nonneg _))]
            exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (lineHeatKernel_nonneg _ _ _)
              (hk_bd _) 2) (hh₂_nn w')).trans_eq (mul_comm _ _))
      have hcs := norm_integral_sq_le_mul_integral_norm_sq (mollifierKernel_nonneg ε)
        (integrable_mollifierKernel hε)
        (hT_cont.smul (hZ_cw.sub continuous_const)).aestronglyMeasurable hkg
      rw [integral_mollifierKernel hε, one_mul] at hcs
      refine hcs.trans (integral_mono hkg hi2_w' fun w' ↦ ?_)
      change mollifierKernel ε w' *
          ‖lineHeatKernel α (s - r) (y - (w + w')) • (ZLp r (w + w') - ZLp r w)‖ ^ 2 ≤ _
      rw [norm_smul, Real.norm_of_nonneg (lineHeatKernel_nonneg _ _ _), mul_pow]
      have hzd := hZ_space_diff hrIcc (w + w') w; rw [add_sub_cancel_left] at hzd
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hzd (sq_nonneg _))
        (mollifierKernel_nonneg _ _)).trans_eq (by dsimp only [h₂]; rw [sq_abs]; ring)
    have hT3_bd : ‖T3‖ ^ 2 ≤ C_Z * (lineHeatKernel α (s - r + ε ^ 2 / α) (y - w) -
        lineHeatKernel α (s - r) (y - w)) ^ 2 := by
      dsimp only [T3]; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (hZLp_norm_sq hrIcc w) (sq_nonneg _)
    have htri : ‖T1 + T2 + T3‖ ^ 2 ≤ 3 * (‖T1‖ ^ 2 + ‖T2‖ ^ 2 + ‖T3‖ ^ 2) := by
      have h2 := pow_le_pow_left₀ (norm_nonneg _)
        ((norm_add_le (T1 + T2) T3).trans (add_le_add (norm_add_le T1 T2) le_rfl)) 2
      nlinarith [sq_nonneg (‖T1‖ - ‖T2‖), sq_nonneg (‖T1‖ - ‖T3‖), sq_nonneg (‖T2‖ - ‖T3‖)]
    have hsum_tri : lam ^ 2 * (3 * (‖T1‖ ^ 2 + ‖T2‖ ^ 2 + ‖T3‖ ^ 2)) ≤ bound_w w := by
      rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hT1_bd hT2_bd) hT3_bd)
        (by positivity : 0 ≤ lam ^ 2 * 3)).trans_eq (by dsimp only [bound_w]; ring)
    rw [hF_eq hr w, hT_sum, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    exact (mul_le_mul_of_nonneg_left htri (sq_nonneg _)).trans hsum_tri
  have hF_rw_int : Integrable (fun w : ℝ ↦ ‖F (r, w)‖ ^ 2) :=
    hdom_w.mono' ((hF_cont.comp_continuous ((continuous_const (y := r)).prodMk
      continuous_id) fun _ ↦ ⟨hr, mem_univ _⟩).norm.pow 2).aestronglyMeasurable
      (.of_forall fun w ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt_w w)
  refine ⟨hF_rw_int, (integral_mono hF_rw_int hdom_w hpt_w).trans ?_⟩
  have h1 := integral_add ((hi1_w.const_mul (f_ε r)).add hi2_w) (hi3_w.const_mul C_Z)
  have h2 := integral_add (hi1_w.const_mul (f_ε r)) hi2_w
  dsimp only [Pi.add_apply] at h1 h2
  rw [MeasureTheory.integral_const_mul, h1, h2, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul, hev1_w, hev2_w, integral_mollifierKernel hε, one_mul,
    Real.mul_rpow (by positivity) hsr.le]
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right hh₂_int_le (by positivity))) le_rfl) (by positivity)

private lemma memLp_prod_of_slice_bd {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {s : ℝ} {G : ℝ × ℝ → Lp ℝ 2 μ} {g : ℝ → ℝ}
    (hG_asm : AEStronglyMeasurable G posHalfLineSpaceTimeMeasure)
    (hG_zero : ∀ r ∉ Ioo 0 s, ∀ w : ℝ, G (r, w) = 0)
    (hG_slice : ∀ {r : ℝ}, r ∈ Ioo 0 s →
      Integrable (fun w ↦ ‖G (r, w)‖ ^ 2) ∧ ∫ w, ‖G (r, w)‖ ^ 2 ≤ g r)
    (hg_int : IntegrableOn g (Ioc 0 s)) (hg_nn : ∀ r ∈ Ioc 0 s, 0 ≤ g r) :
    Integrable (fun z : ℝ × ℝ ↦ ‖G z‖ ^ 2) posHalfLineSpaceTimeMeasure ∧
      MemLp G 2 posHalfLineSpaceTimeMeasure := by
  have hint : Integrable (fun z : ℝ × ℝ ↦ ‖G z‖ ^ 2) posHalfLineSpaceTimeMeasure := by
    have hG2 : AEStronglyMeasurable (fun z : ℝ × ℝ ↦ ‖G z‖ ^ 2)
        ((volume.restrict (Ioi 0)).prod volume) := hG_asm.norm.pow 2
    rw [posHalfLineSpaceTimeMeasure_def, integrable_prod_iff hG2]
    refine ⟨ae_restrict_of_ae (.of_forall fun r ↦ ?_), ?_⟩
    · by_cases hr : r ∈ Ioo 0 s
      · exact (hG_slice hr).1
      · simp only [hG_zero r hr, norm_zero, zero_pow two_ne_zero]; exact integrable_zero _ _ _
    · have hdom : Integrable (fun r ↦ if r ∈ Ioc 0 s then g r else 0)
          (volume.restrict (Ioi 0)) := by
        rw [← integrable_indicator_iff measurableSet_Ioc] at hg_int
        exact hg_int.restrict.congr (.of_forall fun r ↦ by by_cases hr : r ∈ Ioc 0 s <;> simp [hr])
      refine hdom.mono' (hG_asm.norm.pow 2).norm.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      by_cases hr_s : r < s
      · have hr_oc : r ∈ Ioc 0 s := ⟨hr, hr_s.le⟩
        simp only [hr_oc, ↓reduceIte]
        simp_rw [Real.norm_of_nonneg (sq_nonneg (‖G (r, _)‖))]
        exact (hG_slice ⟨hr, hr_s⟩).2
      · have hr_not : r ∉ Ioo 0 s := fun h ↦ hr_s h.2
        rw [show ∫ w, ‖‖G (r, w)‖ ^ 2‖ = 0 by simp [hG_zero r hr_not]]
        by_cases hr_oc : r ∈ Ioc 0 s
        · simp only [hr_oc, ↓reduceIte]; exact hg_nn r hr_oc
        · simp only [hr_oc, ↓reduceIte, le_rfl]
  exact ⟨hint, (memLp_two_iff_integrable_sq_norm hG_asm).mpr hint⟩

private lemma mollifiedFeynmanKac_volterra_inner_eq
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ mΩ} {T α : ℝ} (lam ε s y : ℝ)
    (hs : s ∈ Ioc 0 T) {Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    {ZLp uLp : ℝ → ℝ → Lp ℝ 2 μ}
    (hZLp_mem : ∀ {r : ℝ} (hr : r ∈ Icc 0 T) (w : ℝ),
      (ZLp r w : Ω → ℝ) =ᵐ[μ] fun ω ↦ Z ω ⟨r, hr⟩ w)
    {V : lineWalshPredictableSubspace μ ℱ T}
    (hV_in : ∀ (φ : Lp ℝ 2 posHalfLineSpaceTimeMeasure) (ξ : Lp ℝ 2 μ),
      ⟪(V : Lp ℝ 2 (posHalfLineSpaceTimeMeasure.prod μ)), spaceTimeTensorLp φ ξ⟫ =
        ∫ z in Ioc (0 : ℝ) s ×ˢ (univ : Set ℝ), (φ : ℝ × ℝ → ℝ) z *
          (∫ y' : ℝ, lineHeatKernel α (s - z.1) (y - y') *
            mollifierKernel ε (y' - z.2) * ⟪uLp z.1 y', ξ⟫) ∂posHalfLineSpaceTimeMeasure)
    (hP_Z : IsLinePredictableWalshIntegrand μ ℱ T
      (lineSheMildIntegrand α lam Z ⟨s, ⟨hs.1.le, hs.2⟩⟩ y))
    (hUε_int : ∀ {z : ℝ × ℝ}, z.1 ∈ Ioo 0 s →
      Integrable (fun w' : ℝ ↦ (lineHeatKernel α (s - z.1) (y - (z.2 + w')) *
        mollifierKernel ε w') • uLp z.1 (z.2 + w')))
    {F F_Z : ℝ × ℝ → Lp ℝ 2 μ}
    (hF_mem : MemLp F 2 posHalfLineSpaceTimeMeasure)
    (hFZ_mem : MemLp F_Z 2 posHalfLineSpaceTimeMeasure)
    (hF_def : ∀ z : ℝ × ℝ, F z = if z.1 ∈ Ioo 0 s then lam •
      ((∫ w' : ℝ, (lineHeatKernel α (s - z.1) (y - (z.2 + w')) * mollifierKernel ε w') •
        uLp z.1 (z.2 + w')) - lineHeatKernel α (s - z.1) (y - z.2) • ZLp z.1 z.2) else 0)
    (hFZ_def : ∀ z : ℝ × ℝ, F_Z z =
      if z.1 ∈ Ioo 0 s then lam • (lineHeatKernel α (s - z.1) (y - z.2) • ZLp z.1 z.2) else 0)
    (φ : Lp ℝ 2 posHalfLineSpaceTimeMeasure) (ξ : Lp ℝ 2 μ) :
    ⟪((lam • V - (⟨hP_Z.1.toLp (Function.uncurry
        (lineSheMildIntegrand α lam Z ⟨s, ⟨hs.1.le, hs.2⟩⟩ y)), hP_Z.2⟩ :
        lineWalshPredictableSubspace μ ℱ T) : lineWalshPredictableSubspace μ ℱ T) :
        Lp ℝ 2 (posHalfLineSpaceTimeMeasure.prod μ)), spaceTimeTensorLp φ ξ⟫ =
      ∫ z, (φ : ℝ × ℝ → ℝ) z * ⟪F z, ξ⟫ ∂posHalfLineSpaceTimeMeasure := by
  let ν := posHalfLineSpaceTimeMeasure
  let s' : Icc 0 T := ⟨s, ⟨hs.1.le, hs.2⟩⟩
  let V_Z : lineWalshPredictableSubspace μ ℱ T :=
    ⟨hP_Z.1.toLp (Function.uncurry (lineSheMildIntegrand α lam Z s' y)), hP_Z.2⟩
  have hF_U_mem : MemLp (F + F_Z) 2 ν := hF_mem.add hFZ_mem
  have hIoo_ae : ∀ᵐ z ∂ν, z ∈ Ioc (0 : ℝ) s ×ˢ (univ : Set ℝ) → z.1 ∈ Ioo 0 s := by
    have hnull : ν ({s} ×ˢ (univ : Set ℝ)) = 0 := by
      dsimp only [ν]; rw [posHalfLineSpaceTimeMeasure_def, Measure.prod_prod]; simp
    filter_upwards [compl_mem_ae_iff.mpr hnull] with z hz hmem
    exact ⟨hmem.1.1, lt_of_le_of_ne hmem.1.2 fun hEq ↦ hz ⟨hEq, mem_univ _⟩⟩
  have hV_inner : lam * ⟪(V : Lp ℝ 2 (ν.prod μ)), spaceTimeTensorLp φ ξ⟫ =
      ∫ z, (φ : ℝ × ℝ → ℝ) z * ⟪(F + F_Z) z, ξ⟫ ∂ν := by
    rw [hV_in φ ξ, ← MeasureTheory.integral_const_mul, ← integral_indicator
      (measurableSet_Ioc.prod MeasurableSet.univ)]
    refine integral_congr_ae (hIoo_ae.mono fun z hz ↦ ?_); dsimp only [Pi.add_apply]
    by_cases hz_oo : z.1 ∈ Ioo 0 s
    · rw [indicator_of_mem (⟨⟨hz_oo.1, hz_oo.2.le⟩, mem_univ _⟩ :
        z ∈ Ioc (0 : ℝ) s ×ˢ (univ : Set ℝ)), hF_def z, hFZ_def z]
      simp only [hz_oo, ↓reduceIte, smul_sub, sub_add_cancel, real_inner_smul_left]
      have hU_in : ⟪∫ w' : ℝ, (lineHeatKernel α (s - z.1) (y - (z.2 + w')) *
            mollifierKernel ε w') • uLp z.1 (z.2 + w'), ξ⟫ =
          ∫ y' : ℝ, lineHeatKernel α (s - z.1) (y - y') *
            mollifierKernel ε (y' - z.2) * ⟪uLp z.1 y', ξ⟫ := by
        rw [real_inner_comm, show ⟪ξ, ∫ w', (lineHeatKernel α (s - z.1) (y - (z.2 + w')) *
          mollifierKernel ε w') • uLp z.1 (z.2 + w')⟫ = (innerSL ℝ ξ) (∫ w',
            (lineHeatKernel α (s - z.1) (y - (z.2 + w')) * mollifierKernel ε w') •
              uLp z.1 (z.2 + w')) from rfl,
          ← (innerSL ℝ ξ).integral_comp_comm (hUε_int hz_oo),
          ← integral_add_right_eq_self (μ := volume) (fun y' ↦
            lineHeatKernel α (s - z.1) (y - y') * mollifierKernel ε (y' - z.2) *
              ⟪uLp z.1 y', ξ⟫) z.2]
        exact integral_congr_ae (.of_forall fun w' ↦ by
          dsimp only; rw [map_smul, smul_eq_mul, add_sub_cancel_right, add_comm z.2 w']
          change _ * ⟪ξ, uLp z.1 (w' + z.2)⟫ = _; rw [real_inner_comm])
      rw [hU_in]; ring
    · rw [indicator_of_notMem (fun h ↦ hz_oo (hz h)), hF_def z, hFZ_def z]
      simp [hz_oo]
  have hVZ_inner : ⟪(V_Z : Lp ℝ 2 (ν.prod μ)), spaceTimeTensorLp φ ξ⟫ =
      ∫ z, (φ : ℝ × ℝ → ℝ) z * ⟪F_Z z, ξ⟫ ∂ν := by
    rw [L2.inner_def]
    let g : (ℝ × ℝ) × Ω → ℝ := fun p ↦ (φ : ℝ × ℝ → ℝ) p.1 * (ξ : Ω → ℝ) p.2 *
      Function.uncurry (lineSheMildIntegrand α lam Z s' y) p
    have hae_g : (fun p ↦ inner ℝ ((V_Z : Lp ℝ 2 (ν.prod μ)) p)
        ((spaceTimeTensorLp φ ξ : Lp ℝ 2 (ν.prod μ)) p)) =ᵐ[ν.prod μ] g := by
      filter_upwards [hP_Z.1.coeFn_toLp, spaceTimeTensorLp_ae_eq φ ξ] with p h1 h2
      dsimp only [g, V_Z]; rw [RCLike.inner_apply, conj_trivial, h1, h2]
    have hg_int : Integrable g (ν.prod μ) :=
      ((Lp.memLp (V_Z : Lp ℝ 2 (ν.prod μ))).integrable_mul
        (Lp.memLp (spaceTimeTensorLp φ ξ))).congr (hae_g.mono fun p hp ↦ by
          simpa only [Pi.mul_apply, RCLike.inner_apply, conj_trivial, mul_comm] using hp)
    rw [integral_congr_ae hae_g, integral_prod g hg_int]
    refine integral_congr_ae (hIoo_ae.mono fun z hz ↦ ?_); dsimp only
    by_cases hz_oo : z.1 ∈ Ioo 0 s
    · have hZ_z : (ZLp z.1 z.2 : Ω → ℝ) =ᵐ[μ] fun ω ↦ Z ω ⟨z.1, ⟨hz_oo.1.le,
          hz_oo.2.le.trans hs.2⟩⟩ z.2 := hZLp_mem ⟨hz_oo.1.le, hz_oo.2.le.trans hs.2⟩ z.2
      have hin : ∫ ω, g (z, ω) ∂μ = (φ : ℝ × ℝ → ℝ) z * (lam *
          lineHeatKernel α (s - z.1) (y - z.2) * ∫ ω, (ZLp z.1 z.2 : Ω → ℝ) ω *
            (ξ : Ω → ℝ) ω ∂μ) := by
        rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
        refine integral_congr_ae (hZ_z.mono fun ω hω ↦ ?_); dsimp only [g, Function.uncurry]
        rw [lineSheMildIntegrand_of_mem α lam Z s' y (sz := z) ⟨hz_oo.1, hz_oo.2.le⟩, hω]; ring
      have hinner_z : ⟪ZLp z.1 z.2, ξ⟫ = ∫ ω, (ZLp z.1 z.2 : Ω → ℝ) ω * (ξ : Ω → ℝ) ω ∂μ := by
        rw [L2.inner_def]; exact integral_congr_ae (.of_forall fun ω ↦ by
          dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm])
      rw [hin, hFZ_def z]
      simp only [hz_oo, ↓reduceIte, real_inner_smul_left, hinner_z]; ring
    · have hz_noc : ¬ (0 < z.1 ∧ z.1 ≤ s) := fun h ↦ hz_oo (hz ⟨h, mem_univ _⟩)
      have h0 : ∀ ω, g (z, ω) = 0 := fun ω ↦ by
        dsimp only [g, Function.uncurry, s']
        rw [lineSheMildIntegrand_def, dite_eq_right_of_eq_false (eq_false hz_noc), mul_zero]
      rw [hFZ_def z]; simp [hz_oo, h0]
  have hsub_lp : ⟪((lam • V - V_Z : lineWalshPredictableSubspace μ ℱ T) :
      Lp ℝ 2 (ν.prod μ)), spaceTimeTensorLp φ ξ⟫ =
      lam * ⟪(V : Lp ℝ 2 (ν.prod μ)), spaceTimeTensorLp φ ξ⟫ -
        ⟪(V_Z : Lp ℝ 2 (ν.prod μ)), spaceTimeTensorLp φ ξ⟫ := by
    rw [Submodule.coe_sub, Submodule.coe_smul, inner_sub_left, real_inner_smul_left]
  have hI1 : Integrable (fun z ↦ (φ : ℝ × ℝ → ℝ) z * ⟪(F + F_Z) z, ξ⟫) ν :=
    (Lp.memLp φ).integrable_mul (hF_U_mem.inner_const ξ)
  have hI2 : Integrable (fun z ↦ (φ : ℝ × ℝ → ℝ) z * ⟪F_Z z, ξ⟫) ν :=
    (Lp.memLp φ).integrable_mul (hFZ_mem.inner_const ξ)
  rw [show (⟨hP_Z.1.toLp (Function.uncurry (lineSheMildIntegrand α lam Z s' y)), hP_Z.2⟩ :
    lineWalshPredictableSubspace μ ℱ T) = V_Z from rfl, hsub_lp, hV_inner, hVZ_inner,
    ← integral_sub hI1 hI2]
  exact integral_congr_ae (.of_forall fun z ↦ by
    dsimp only [Pi.add_apply]; rw [inner_add_left, mul_add, add_sub_cancel_right])

private lemma continuousOn_and_memLp_FZ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {α T C_Z s : ℝ} (hα : 0 < α) (hC_Z : 0 ≤ C_Z) (lam : ℝ)
    {ZLp : ℝ → ℝ → Lp ℝ 2 μ}
    (hZLp_norm_sq : ∀ {r : ℝ}, r ∈ Icc 0 T → ∀ (y : ℝ), ‖ZLp r y‖ ^ 2 ≤ C_Z)
    (hZ_cont_prod : ContinuousOn (fun q : ℝ × ℝ ↦ ZLp q.1 q.2) (Icc 0 T ×ˢ univ))
    (hs : s ∈ Ioc 0 T) (y : ℝ) :
    ContinuousOn (fun z : ℝ × ℝ ↦ lineHeatKernel α (s - z.1) (y - z.2) • ZLp z.1 z.2)
      (Ioo 0 s ×ˢ univ) ∧
      MemLp (fun z : ℝ × ℝ ↦ if z.1 ∈ Ioo 0 s then
        lam • (lineHeatKernel α (s - z.1) (y - z.2) • ZLp z.1 z.2) else 0)
        2 posHalfLineSpaceTimeMeasure := by
  let FZ : ℝ × ℝ → Lp ℝ 2 μ := fun z ↦ lineHeatKernel α (s - z.1) (y - z.2) • ZLp z.1 z.2
  have hFZ_cont : ContinuousOn FZ (Ioo 0 s ×ˢ univ) := by
    refine ContinuousOn.smul (f := fun z : ℝ × ℝ ↦ lineHeatKernel α (s - z.1) (y - z.2)) ?_
      (hZ_cont_prod.mono (Set.prod_mono
        (fun (r : ℝ) (hr : r ∈ Ioo 0 s) ↦ ⟨hr.1.le, hr.2.le.trans hs.2⟩) Subset.rfl))
    have hc1 : ContinuousOn (fun z : ℝ × ℝ ↦ (2 * Real.pi * α * (s - z.1)) ^ (-(1 / 2 : ℝ)))
        (Ioo 0 s ×ˢ univ) :=
      (continuousOn_const.mul (continuousOn_const.sub continuousOn_fst)).rpow_const fun z hz ↦
        Or.inl (mul_pos (by positivity) (sub_pos.mpr hz.1.2)).ne'
    have hc2 : ContinuousOn (fun z : ℝ × ℝ ↦ Real.exp (-((y - z.2) ^ 2) / (2 * α * (s - z.1))))
        (Ioo 0 s ×ˢ univ) :=
      Real.continuous_exp.comp_continuousOn
        ((((continuousOn_const.sub continuousOn_snd).pow 2).neg).div
          (continuousOn_const.mul (continuousOn_const.sub continuousOn_fst))
          fun z hz ↦ (mul_pos (by positivity) (sub_pos.mpr hz.1.2)).ne')
    exact (hc1.mul hc2).congr fun z hz ↦ lineHeatKernel_of_pos hα (sub_pos.mpr hz.1.2) (y - z.2)
  let F_Z : ℝ × ℝ → Lp ℝ 2 μ := fun z ↦ if z.1 ∈ Ioo 0 s then lam • FZ z else 0
  have hFZ_asm : AEStronglyMeasurable F_Z posHalfLineSpaceTimeMeasure := by
    rw [show F_Z = (Ioo 0 s ×ˢ (univ : Set ℝ)).indicator (fun z ↦ lam • FZ z) from
      funext fun z ↦ by
        by_cases hz : z.1 ∈ Ioo 0 s
        · simp only [F_Z, hz, ↓reduceIte, indicator, mem_prod, mem_univ, and_true]
        · simp only [F_Z, hz, ↓reduceIte, indicator, mem_prod, mem_univ, and_true],
      aestronglyMeasurable_indicator_iff (measurableSet_Ioo.prod MeasurableSet.univ)]
    exact (hFZ_cont.const_smul lam).aestronglyMeasurable
      (measurableSet_Ioo.prod MeasurableSet.univ)
  have hFZ_slice : ∀ {r : ℝ}, r ∈ Ioo 0 s →
      Integrable (fun w ↦ ‖F_Z (r, w)‖ ^ 2) ∧ ∫ w, ‖F_Z (r, w)‖ ^ 2 ≤
        lam ^ 2 * C_Z * ((4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) * (s - r) ^ (-(1 / 2 : ℝ))) :=
    fun {r} hr ↦ by
      have hpt_z : ∀ w : ℝ, ‖F_Z (r, w)‖ ^ 2 ≤
          (lam ^ 2 * C_Z) * lineHeatKernel α (s - r) (y - w) ^ 2 := fun w ↦ by
        dsimp only [F_Z, FZ]
        simp only [hr, ↓reduceIte]
        rw [norm_smul, norm_smul, Real.norm_eq_abs,
          Real.norm_of_nonneg (lineHeatKernel_nonneg _ _ _), mul_pow, mul_pow, sq_abs]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (hZLp_norm_sq ⟨hr.1.le, hr.2.le.trans hs.2⟩ w) (sq_nonneg _)) (sq_nonneg _)).trans_eq
          (by ring)
      have hi_z := (integrable_lineHeatKernel_sq_mul_exp_abs hα (sub_pos.mpr hr.2) 0 y).const_mul
        (lam ^ 2 * C_Z)
      simp only [zero_mul, Real.exp_zero, mul_one] at hi_z
      have h1_z : Integrable (fun w ↦ ‖F_Z (r, w)‖ ^ 2) :=
        hi_z.mono' (((hFZ_cont.comp_continuous ((continuous_const (y := r)).prodMk
          continuous_id) fun _ ↦ ⟨hr, mem_univ _⟩).const_smul lam |>.norm.pow 2
          ).aestronglyMeasurable.congr (.of_forall fun w ↦ by
            dsimp only [F_Z, Pi.pow_apply, Function.comp_apply, id_eq, Pi.smul_apply]
            simp only [hr, ↓reduceIte]))
          (.of_forall fun w ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt_z w)
      refine ⟨h1_z, (integral_mono h1_z hi_z hpt_z).trans_eq ?_⟩
      rw [MeasureTheory.integral_const_mul, integral_lineHeatKernel_sq hα (sub_pos.mpr hr.2) y,
        Real.mul_rpow (by positivity) (sub_pos.mpr hr.2).le]
  have hFZ_dom : IntegrableOn (fun r ↦ lam ^ 2 * C_Z *
      ((4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) * (s - r) ^ (-(1 / 2 : ℝ)))) (Ioc 0 s) :=
    ((integrableOn_Ioc_sub_rpow_neg_half hs.1).const_mul
      (lam ^ 2 * C_Z * (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)))).congr (.of_forall fun r ↦ by
        dsimp only; ring)
  exact ⟨hFZ_cont, (memLp_prod_of_slice_bd (s := s) hFZ_asm
    (fun r hr w ↦ by dsimp only [F_Z]; simp only [hr, ↓reduceIte])
    (fun {r} hr ↦ hFZ_slice hr) hFZ_dom fun r hr ↦
      mul_nonneg (by positivity) (mul_nonneg (by positivity)
        (Real.rpow_nonneg (sub_nonneg.mpr hr.2) _))).2⟩

private lemma integral_volterra_g_bd_le {α T L C_Z ε s : ℝ} (hα : 0 < α) (hε : 0 < ε)
    (hC_Z : 0 ≤ C_Z) (lam : ℝ) {f_ε : ℝ → ℝ}
    (hf_int : IntegrableOn (fun r ↦ (s - r) ^ (-(1 / 2 : ℝ)) * f_ε r) (Ioc 0 s))
    (hs : s ∈ Ioc 0 T) (y : ℝ) :
    ∫ r in Ioc (0 : ℝ) s, 3 * lam ^ 2 * (f_ε r * ((4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) *
        (s - r) ^ (-(1 / 2 : ℝ))) + (2 * L ^ 2 * ε ^ 2 + 2 * lam ^ 2 * C_Z *
        (9 / (2 * α * Real.sqrt (2 * Real.pi))) * ε) * ((4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) *
        (s - r) ^ (-(1 / 2 : ℝ))) + C_Z * ∫ w : ℝ, (lineHeatKernel α (s - r + ε ^ 2 / α) (y - w) -
        lineHeatKernel α (s - r) (y - w)) ^ 2) ≤
      3 * lam ^ 2 * (max (2 * L ^ 2 * (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) * (2 * Real.sqrt T))
        (2 * lam ^ 2 * C_Z * (9 / (2 * α * Real.sqrt (2 * Real.pi))) *
          (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) * (2 * Real.sqrt T) +
          C_Z * 4 * (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) / Real.sqrt (2 * α))) * (ε ^ 2 + ε) +
        (3 * lam ^ 2 * (4 * Real.pi * α) ^ (-(1 / 2 : ℝ))) *
          ∫ r in Ioc (0 : ℝ) s, (s - r) ^ (-(1 / 2 : ℝ)) * f_ε r := by
  let C_G : ℝ := 9 / (2 * α * Real.sqrt (2 * Real.pi))
  have h1_int : IntegrableOn (fun r : ℝ ↦ f_ε r * ((4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) *
      (s - r) ^ (-(1 / 2 : ℝ)))) (Ioc 0 s) :=
    (hf_int.const_mul ((4 * Real.pi * α) ^ (-(1 / 2 : ℝ)))).congr (.of_forall fun r ↦ by
      dsimp only; ring)
  have h2_int : IntegrableOn (fun r : ℝ ↦ (2 * L ^ 2 * ε ^ 2 + 2 * lam ^ 2 * C_Z * C_G * ε) *
        ((4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) * (s - r) ^ (-(1 / 2 : ℝ)))) (Ioc 0 s) :=
    ((integrableOn_Ioc_sub_rpow_neg_half hs.1).const_mul ((2 * L ^ 2 * ε ^ 2 + 2 * lam ^ 2 * C_Z *
      C_G * ε) * (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)))).congr (.of_forall fun r ↦ by
      dsimp only; ring)
  have h3_int := integrableOn_lineHeatKernel_time_diff_sq hα hs.1
    (div_pos (sq_pos_of_pos hε) hα) hC_Z y
  have h12_int : IntegrableOn (fun r : ℝ ↦ f_ε r * ((4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) *
      (s - r) ^ (-(1 / 2 : ℝ))) + (2 * L ^ 2 * ε ^ 2 + 2 * lam ^ 2 * C_Z * C_G * ε) *
      ((4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) * (s - r) ^ (-(1 / 2 : ℝ)))) (Ioc 0 s) :=
    h1_int.add h2_int
  have hsplit : ∫ r in Ioc (0 : ℝ) s, 3 * lam ^ 2 * (f_ε r * ((4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) *
        (s - r) ^ (-(1 / 2 : ℝ))) + (2 * L ^ 2 * ε ^ 2 + 2 * lam ^ 2 * C_Z * C_G * ε) *
        ((4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) * (s - r) ^ (-(1 / 2 : ℝ))) + C_Z * ∫ w : ℝ,
        (lineHeatKernel α (s - r + ε ^ 2 / α) (y - w) - lineHeatKernel α (s - r) (y - w)) ^ 2) =
      3 * lam ^ 2 * ((∫ r in Ioc (0 : ℝ) s, f_ε r * ((4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) *
          (s - r) ^ (-(1 / 2 : ℝ)))) +
        (∫ r in Ioc (0 : ℝ) s, (2 * L ^ 2 * ε ^ 2 + 2 * lam ^ 2 * C_Z * C_G * ε) *
          ((4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) * (s - r) ^ (-(1 / 2 : ℝ)))) +
        (∫ r in Ioc (0 : ℝ) s, C_Z * ∫ w : ℝ, (lineHeatKernel α (s - r + ε ^ 2 / α) (y - w) -
          lineHeatKernel α (s - r) (y - w)) ^ 2)) := by
    rw [MeasureTheory.integral_const_mul, integral_add h12_int h3_int, integral_add h1_int h2_int]
  have hev_a : ∫ r in Ioc (0 : ℝ) s, f_ε r * ((4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) *
      (s - r) ^ (-(1 / 2 : ℝ))) = (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) *
      ∫ r in Ioc (0 : ℝ) s, (s - r) ^ (-(1 / 2 : ℝ)) * f_ε r := by
    rw [← MeasureTheory.integral_const_mul]
    exact integral_congr_ae (.of_forall fun _ ↦ by ring)
  have hev_b : ∫ r in Ioc (0 : ℝ) s, (2 * L ^ 2 * ε ^ 2 + 2 * lam ^ 2 * C_Z * C_G * ε) *
        ((4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) * (s - r) ^ (-(1 / 2 : ℝ))) ≤
      (2 * L ^ 2 * ε ^ 2 + 2 * lam ^ 2 * C_Z * C_G * ε) * (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) *
        (2 * Real.sqrt T) := by
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      integral_Ioc_sub_rpow_neg_half hs.1, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs.2)
      zero_le_two) (by positivity)
  have hev_c : ∫ r in Ioc (0 : ℝ) s, C_Z * ∫ w : ℝ, (lineHeatKernel α (s - r + ε ^ 2 / α) (y - w) -
      lineHeatKernel α (s - r) (y - w)) ^ 2 ≤
      (C_Z * 4 * (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) / Real.sqrt (2 * α)) * ε := by
    rw [MeasureTheory.integral_const_mul]
    have htd := integral_lineHeatKernel_time_diff_sq_le hα hs.1 (div_pos (sq_pos_of_pos hε) hα) y
    rw [div_div, Real.sqrt_div (sq_nonneg ε), Real.sqrt_sq hε.le, mul_comm α 2] at htd
    exact (mul_le_mul_of_nonneg_left htd hC_Z).trans_eq (by ring)
  set A := 2 * L ^ 2 * (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) * (2 * Real.sqrt T)
  set B := 2 * lam ^ 2 * C_Z * C_G * (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) * (2 * Real.sqrt T) +
    C_Z * 4 * (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) / Real.sqrt (2 * α)
  have hsum_err : (2 * L ^ 2 * ε ^ 2 + 2 * lam ^ 2 * C_Z * C_G * ε) *
        (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) * (2 * Real.sqrt T) +
        (C_Z * 4 * (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) / Real.sqrt (2 * α)) * ε ≤
      max A B * (ε ^ 2 + ε) := by
    rw [show (2 * L ^ 2 * ε ^ 2 + 2 * lam ^ 2 * C_Z * C_G * ε) * (4 * Real.pi * α) ^ (-(1 / 2 : ℝ))
      * (2 * Real.sqrt T) + (C_Z * 4 * (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) / Real.sqrt (2 * α)) * ε
      = A * ε ^ 2 + B * ε by dsimp only [A, B]; ring, mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hε.le)
  rw [hsplit, hev_a]
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl hev_b) hev_c)
    (by positivity)).trans ?_
  rw [add_assoc ((4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) * _), mul_add, add_comm]
  exact add_le_add ((mul_le_mul_of_nonneg_left hsum_err (by positivity)).trans_eq (by ring))
    (by ring_nf; rfl)

private lemma integrable_mollifiedConv_slice {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {α T B_ε ε s : ℝ} (hα : 0 < α) (hε : 0 < ε) {uLp : ℝ → ℝ → Lp ℝ 2 μ}
    (hu_le : ∀ {r : ℝ}, r ∈ Ioc 0 T → ∀ w : ℝ, ‖uLp r w‖ ^ 2 ≤ B_ε)
    (hu_cont : ContinuousOn (fun q : ℝ × ℝ ↦ uLp q.1 q.2) (Ici (0 : ℝ) ×ˢ univ))
    (hs : s ∈ Ioc 0 T) (y : ℝ) {z : ℝ × ℝ} (hz : z.1 ∈ Ioo 0 s) :
    Integrable (fun w' : ℝ ↦ (lineHeatKernel α (s - z.1) (y - (z.2 + w')) *
      mollifierKernel ε w') • uLp z.1 (z.2 + w')) := by
  have hsr : 0 < s - z.1 := sub_pos.mpr hz.2
  have hrz : z.1 ∈ Ioc 0 T := ⟨hz.1, hz.2.le.trans hs.2⟩
  let C_z := (2 * Real.pi * α * (s - z.1)) ^ (-(1 / 2 : ℝ)) * Real.sqrt B_ε
  have hcont_w : Continuous (fun w' : ℝ ↦ (lineHeatKernel α (s - z.1) (y - (z.2 + w')) *
      mollifierKernel ε w') • uLp z.1 (z.2 + w')) :=
    (((continuous_lineHeatKernel_of_pos hα hsr).comp (continuous_const.sub
      (continuous_const.add continuous_id))).mul (continuous_mollifierKernel' ε)).smul
      (hu_cont.comp_continuous ((continuous_const (y := z.1)).prodMk
        (continuous_const.add continuous_id)) fun _ ↦ ⟨hz.1.le, mem_univ _⟩)
  refine ((integrable_mollifierKernel hε).const_mul C_z).mono' hcont_w.aestronglyMeasurable
    (.of_forall fun w' ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (lineHeatKernel_nonneg _ _ _)
    (mollifierKernel_nonneg _ _))]
  have hk_le : lineHeatKernel α (s - z.1) (y - (z.2 + w')) ≤
      (2 * Real.pi * α * (s - z.1)) ^ (-(1 / 2 : ℝ)) := by
    rw [lineHeatKernel_of_pos hα hsr]
    exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
  have hu_n : ‖uLp z.1 (z.2 + w')‖ ≤ Real.sqrt B_ε := by
    rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt (hu_le hrz _)
  exact (mul_le_mul (mul_le_mul_of_nonneg_right hk_le (mollifierKernel_nonneg _ _))
    hu_n (norm_nonneg _) (mul_nonneg (by positivity) (mollifierKernel_nonneg _ _))).trans_eq
    (by dsimp only [C_z]; ring)

private lemma mollifiedFeynmanKac_diff_norm_sq_eq
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ mΩ} {T : ℝ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) {α : ℝ} (hα : 0 < α) (lam : ℝ)
    {z₀ : C(ℝ, ℝ)} {M ε : ℝ} (hε : 0 < ε) (hz₀_bd : ∀ x : ℝ, |z₀ x| ≤ M)
    {Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ : IsWholeLineMildSheSolution μ ℱ T J α lam z₀ Z)
    {ZLp : ℝ → ℝ → Lp ℝ 2 μ}
    (hZLp_mem : ∀ {s : ℝ} (hs : s ∈ Icc 0 T) (y : ℝ),
      (ZLp s y : Ω → ℝ) =ᵐ[μ] fun ω ↦ Z ω ⟨s, hs⟩ y)
    {s : ℝ} (hs : s ∈ Ioc 0 T) (y : ℝ)
    (hUε_int : ∀ {z : ℝ × ℝ}, z.1 ∈ Ioo 0 s →
      Integrable (fun w' : ℝ ↦ (lineHeatKernel α (s - z.1) (y - (z.2 + w')) *
        mollifierKernel ε w') • mollifiedFeynmanKacLp hJ.whiteNoise α lam ε z₀ z.1 (z.2 + w')))
    {F F_Z : ℝ × ℝ → Lp ℝ 2 μ}
    (hF_sq_int : Integrable (fun z ↦ ‖F z‖ ^ 2) posHalfLineSpaceTimeMeasure)
    (hF_mem : MemLp F 2 posHalfLineSpaceTimeMeasure)
    (hFZ_mem : MemLp F_Z 2 posHalfLineSpaceTimeMeasure)
    (hF_def : ∀ z : ℝ × ℝ, F z = if z.1 ∈ Ioo 0 s then lam •
      ((∫ w' : ℝ, (lineHeatKernel α (s - z.1) (y - (z.2 + w')) * mollifierKernel ε w') •
        mollifiedFeynmanKacLp hJ.whiteNoise α lam ε z₀ z.1 (z.2 + w')) -
        lineHeatKernel α (s - z.1) (y - z.2) • ZLp z.1 z.2) else 0)
    (hFZ_def : ∀ z : ℝ × ℝ, F_Z z =
      if z.1 ∈ Ioo 0 s then lam • (lineHeatKernel α (s - z.1) (y - z.2) • ZLp z.1 z.2) else 0) :
    ‖mollifiedFeynmanKacLp hJ.whiteNoise α lam ε z₀ s y - ZLp s y‖ ^ 2 =
      ∫ r in Ioc (0 : ℝ) s, ∫ w : ℝ, ‖F (r, w)‖ ^ 2 := by
  let hW := hJ.whiteNoise
  obtain ⟨V, hV_eq, hV_in⟩ :=
    mollifiedFeynmanKacLp_sub_caloric_eq hJ hα lam hε hz₀_bd hs.1 hs.2 y
  let s' : Icc 0 T := ⟨s, ⟨hs.1.le, hs.2⟩⟩
  obtain ⟨hP_Z, hmild_Z⟩ := hZ.mild_eq s' hs.1 y
  let V_Z : lineWalshPredictableSubspace μ ℱ T :=
    ⟨hP_Z.1.toLp (Function.uncurry (lineSheMildIntegrand α lam Z s' y)), hP_Z.2⟩
  have hZ_eq : ZLp s y - (caloricFlow α z₀ s y) • whiteNoiseWickExpLp hW 0 0 =
      (IsLineWalshIntegralFor.toLinearIsometry hJ) V_Z := Lp.ext <| by
    filter_upwards [Lp.coeFn_sub (ZLp s y) ((caloricFlow α z₀ s y) • whiteNoiseWickExpLp hW 0 0),
      Lp.coeFn_smul (caloricFlow α z₀ s y) (whiteNoiseWickExpLp hW 0 0),
      hZLp_mem ⟨hs.1.le, hs.2⟩ y,
      whiteNoiseWickExpLp_zero hW 0 ▸ (memLp_const (1 : ℝ)).coeFn_toLp,
      hmild_Z, IsLineWalshIntegralFor.toLinearIsometry_apply_ae hJ hP_Z] with ω h1 h2 h3 h4 h5 h6
    rw [h1, Pi.sub_apply, h2, Pi.smul_apply, smul_eq_mul, h3, h4, mul_one, h5,
      caloricFlow_of_pos hs.1, h6]; ring
  have hdiff_eq : mollifiedFeynmanKacLp hW α lam ε z₀ s y - ZLp s y =
      (IsLineWalshIntegralFor.toLinearIsometry hJ) (lam • V - V_Z) := by
    rw [map_sub, map_smul, ← hV_eq, ← hZ_eq]; abel
  have hinner_eq := mollifiedFeynmanKac_volterra_inner_eq lam ε s y hs hZLp_mem hV_in hP_Z
    hUε_int hF_mem hFZ_mem hF_def hFZ_def
  have hnorm_sq : ‖mollifiedFeynmanKacLp hW α lam ε z₀ s y - ZLp s y‖ ^ 2 =
      ∫ z, ‖F z‖ ^ 2 ∂posHalfLineSpaceTimeMeasure := by
    rw [hdiff_eq, (IsLineWalshIntegralFor.toLinearIsometry hJ).norm_map]
    exact hilbert_tensor_norm_sq_eq
      ((lam • V - V_Z : lineWalshPredictableSubspace μ ℱ T) :
        Lp ℝ 2 (posHalfLineSpaceTimeMeasure.prod μ))
      F hF_mem hinner_eq
  rw [hnorm_sq, posHalfLineSpaceTimeMeasure_def, integral_prod _ hF_sq_int,
    ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
  congr 1; ext r; by_cases hr : r ∈ Ioc 0 s
  · have hr0 : r ∈ Ioi (0 : ℝ) := hr.1
    simp only [indicator, hr, hr0, ↓reduceIte]
  · by_cases hr0 : r ∈ Ioi (0 : ℝ)
    · have hr_not : r ∉ Ioo 0 s := fun h ↦ hr ⟨h.1, h.2.le⟩
      have hFr0 : ∀ w : ℝ, F (r, w) = 0 := fun w ↦ by rw [hF_def (r, w)]; simp [hr_not]
      simp only [indicator, hr, hr0, ↓reduceIte, hFr0, norm_zero, zero_pow two_ne_zero,
        integral_zero]
    · simp only [indicator, hr, hr0, ↓reduceIte]

private lemma mollifiedFeynmanKac_volterra_step
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ mΩ} {T : ℝ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) {α : ℝ} (hα : 0 < α) (lam : ℝ)
    {z₀ : C(ℝ, ℝ)} {M L C_Z B_ε ε : ℝ} (hε : 0 < ε) (hC_Z : 0 ≤ C_Z)
    (hz₀_bd : ∀ x : ℝ, |z₀ x| ≤ M)
    {Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ : IsWholeLineMildSheSolution μ ℱ T J α lam z₀ Z)
    {ZLp : ℝ → ℝ → Lp ℝ 2 μ}
    (hZLp_mem : ∀ {s : ℝ} (hs : s ∈ Icc 0 T) (y : ℝ),
      (ZLp s y : Ω → ℝ) =ᵐ[μ] fun ω ↦ Z ω ⟨s, hs⟩ y)
    (hZLp_norm_sq : ∀ {s : ℝ} (hs : s ∈ Icc 0 T) (y : ℝ), ‖ZLp s y‖ ^ 2 ≤ C_Z)
    (hZ_space_diff : ∀ {s : ℝ} (hs : s ∈ Icc 0 T) (y w : ℝ),
      ‖ZLp s y - ZLp s w‖ ^ 2 ≤
        2 * L ^ 2 * |y - w| ^ 2 +
          2 * lam ^ 2 * C_Z * (9 / (2 * α * Real.sqrt (2 * Real.pi))) * |y - w|)
    (hZ_cont_prod : ContinuousOn (fun q : ℝ × ℝ ↦ ZLp q.1 q.2) (Icc 0 T ×ˢ univ))
    (hu_le : ∀ {r : ℝ}, r ∈ Ioc 0 T → ∀ w : ℝ,
      ‖mollifiedFeynmanKacLp hJ.whiteNoise α lam ε z₀ r w‖ ^ 2 ≤ B_ε)
    (hu_cont : ContinuousOn (fun q : ℝ × ℝ ↦
      mollifiedFeynmanKacLp hJ.whiteNoise α lam ε z₀ q.1 q.2) (Ici (0 : ℝ) ×ˢ univ))
    {f_ε : ℝ → ℝ} (hf_bd : ∀ {r : ℝ}, r ∈ Ioc 0 T → ∀ w : ℝ,
      ‖mollifiedFeynmanKacLp hJ.whiteNoise α lam ε z₀ r w - ZLp r w‖ ^ 2 ≤ 2 * B_ε + 2 * C_Z)
    (hf_nn : ∀ {r : ℝ}, r ∈ Ioc 0 T → 0 ≤ f_ε r)
    (hf_pt : ∀ {r : ℝ} (hr : r ∈ Ioc 0 T) (w : ℝ),
      ‖mollifiedFeynmanKacLp hJ.whiteNoise α lam ε z₀ r w - ZLp r w‖ ^ 2 ≤ f_ε r)
    (hf_int : ∀ s ∈ Ioc 0 T, IntegrableOn (fun r ↦ (s - r) ^ (-(1 / 2 : ℝ)) * f_ε r) (Ioc 0 s))
    {s : ℝ} (hs : s ∈ Ioc 0 T) (y : ℝ) :
    ‖mollifiedFeynmanKacLp hJ.whiteNoise α lam ε z₀ s y - ZLp s y‖ ^ 2 ≤
      3 * lam ^ 2 * (max (2 * L ^ 2 * (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) * (2 * Real.sqrt T))
        (2 * lam ^ 2 * C_Z * (9 / (2 * α * Real.sqrt (2 * Real.pi))) *
          (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) * (2 * Real.sqrt T) +
          C_Z * 4 * (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) / Real.sqrt (2 * α))) * (ε ^ 2 + ε) +
        (3 * lam ^ 2 * (4 * Real.pi * α) ^ (-(1 / 2 : ℝ))) *
          ∫ r in Ioc (0 : ℝ) s, (s - r) ^ (-(1 / 2 : ℝ)) * f_ε r := by
  let uLp := mollifiedFeynmanKacLp hJ.whiteNoise α lam ε z₀
  let C_G : ℝ := 9 / (2 * α * Real.sqrt (2 * Real.pi))
  let F : ℝ × ℝ → Lp ℝ 2 μ := fun z ↦ if z.1 ∈ Ioo 0 s then lam •
    ((∫ w' : ℝ, (lineHeatKernel α (s - z.1) (y - (z.2 + w')) * mollifierKernel ε w') •
      uLp z.1 (z.2 + w')) - lineHeatKernel α (s - z.1) (y - z.2) • ZLp z.1 z.2) else 0
  obtain ⟨hFZ_cont, hFZ_mem⟩ := continuousOn_and_memLp_FZ hα hC_Z lam hZLp_norm_sq hZ_cont_prod hs y
  have hF_cont : ContinuousOn F (Ioo 0 s ×ˢ univ) :=
    (((continuousOn_mollifiedConv hα hε hu_cont hu_le hs y).sub hFZ_cont).const_smul lam).congr
      fun z hz ↦ by dsimp only [F, uLp]; simp only [hz.1, ↓reduceIte]; rfl
  have hF_asm : AEStronglyMeasurable F posHalfLineSpaceTimeMeasure := by
    rw [show F = (Ioo 0 s ×ˢ (univ : Set ℝ)).indicator F from
      funext fun z ↦ by
        by_cases hz : z.1 ∈ Ioo 0 s
        · simp only [F, hz, ↓reduceIte, indicator, mem_prod, mem_univ, and_true]
        · simp only [F, hz, ↓reduceIte, indicator, mem_prod, mem_univ, and_true],
      aestronglyMeasurable_indicator_iff (measurableSet_Ioo.prod MeasurableSet.univ)]
    exact hF_cont.aestronglyMeasurable (measurableSet_Ioo.prod MeasurableSet.univ)
  have hF_slice_bd := mollifiedFeynmanKac_slice_bd hα hε hC_Z lam hZLp_norm_sq hZ_space_diff
    hZ_cont_prod hu_cont hf_bd hf_pt hs y
    (fun hr w ↦ by dsimp only [F, uLp]; simp only [hr, ↓reduceIte]) hF_cont
  let g_bd : ℝ → ℝ := fun r ↦ 3 * lam ^ 2 * (f_ε r * ((4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) *
      (s - r) ^ (-(1 / 2 : ℝ))) + (2 * L ^ 2 * ε ^ 2 + 2 * lam ^ 2 * C_Z * C_G * ε) *
      ((4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) * (s - r) ^ (-(1 / 2 : ℝ))) +
      C_Z * ∫ w : ℝ, (lineHeatKernel α (s - r + ε ^ 2 / α) (y - w) -
        lineHeatKernel α (s - r) (y - w)) ^ 2)
  have h1_int : IntegrableOn (fun r : ℝ ↦ f_ε r * ((4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) *
      (s - r) ^ (-(1 / 2 : ℝ)))) (Ioc 0 s) :=
    ((hf_int s hs).const_mul ((4 * Real.pi * α) ^ (-(1 / 2 : ℝ)))).congr (.of_forall fun r ↦ by
      dsimp only; ring)
  have h2_int : IntegrableOn (fun r : ℝ ↦ (2 * L ^ 2 * ε ^ 2 + 2 * lam ^ 2 * C_Z * C_G * ε) *
        ((4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) * (s - r) ^ (-(1 / 2 : ℝ)))) (Ioc 0 s) :=
    ((integrableOn_Ioc_sub_rpow_neg_half hs.1).const_mul ((2 * L ^ 2 * ε ^ 2 + 2 * lam ^ 2 * C_Z *
      C_G * ε) * (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)))).congr (.of_forall fun r ↦ by
      dsimp only; ring)
  have h3_int := integrableOn_lineHeatKernel_time_diff_sq hα hs.1
    (div_pos (sq_pos_of_pos hε) hα) hC_Z y
  have hdom_r : IntegrableOn g_bd (Ioc 0 s) := ((h1_int.add h2_int).add h3_int).const_mul _
  obtain ⟨hF_sq_int, hF_mem⟩ := memLp_prod_of_slice_bd (s := s) hF_asm
    (fun r hr w ↦ by dsimp only [F]; simp only [hr, ↓reduceIte])
    (fun {r} hr ↦ hF_slice_bd r hr) hdom_r fun r hr ↦ by
      have hsr_nn : 0 ≤ (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) * (s - r) ^ (-(1 / 2 : ℝ)) :=
        mul_nonneg (by positivity) (Real.rpow_nonneg (sub_nonneg.mpr hr.2) _)
      exact mul_nonneg (by positivity) (add_nonneg (add_nonneg (mul_nonneg
        (hf_nn ⟨hr.1, hr.2.trans hs.2⟩) hsr_nn) (mul_nonneg (by positivity) hsr_nn))
        (mul_nonneg hC_Z (integral_nonneg fun _ ↦ sq_nonneg _)))
  rw [mollifiedFeynmanKac_diff_norm_sq_eq hJ hα lam hε hz₀_bd hZ hZLp_mem hs y
    (fun hz ↦ integrable_mollifiedConv_slice hα hε hu_le hu_cont hs y hz)
    hF_sq_int hF_mem hFZ_mem (fun _ ↦ rfl) (fun _ ↦ rfl)]
  have houter_le : ∫ r in Ioc (0 : ℝ) s, ∫ w : ℝ, ‖F (r, w)‖ ^ 2 ≤
      ∫ r in Ioc (0 : ℝ) s, g_bd r := by
    rw [integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_mono_on ?_ (hdom_r.mono_set Ioo_subset_Ioc_self) measurableSet_Ioo
      fun r hr ↦ (hF_slice_bd r hr).2
    rw [posHalfLineSpaceTimeMeasure_def] at hF_sq_int
    exact (hF_sq_int.mono_measure (Measure.prod_mono
      (Measure.restrict_mono (fun _ (h : _ ∈ Ioo 0 s) ↦ h.1) le_rfl)
      le_rfl)).integral_prod_left
  exact houter_le.trans (integral_volterra_g_bd_le hα hε hC_Z lam (hf_int s hs) hs y)

end Helpers

/-! ### Main $L^2(\mu)$ Convergence Theorem -/

section MainTheorem

/-- **$L^2(\mu)$ convergence of the spatially mollified Brownian Feynman–Kac representation**:
for any causal whole-line Walsh stochastic integral `hJ`, diffusivity $\alpha > 0$, horizon $T > 0$,
coupling $\lambda \in \mathbb{R}$, bounded globally Lipschitz initial datum $z_0 \in C(\mathbb{R})$,
and mild solution `Z` of `IsWholeLineMildSheSolution μ ℱ T J α lam z₀ Z`, we have
$\mathbb{E}[(u_\varepsilon(t, x) - Z(t, x))^2] \to 0$ as $\varepsilon \downarrow 0^+$ for every
$(t, x) \in [0, T] \times \mathbb{R}$. -/
theorem tendsto_mollifiedFeynmanKacLp_of_bdd_lipschitz
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T : ℝ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) {α : ℝ} (hα : 0 < α) (hT : 0 < T) (lam : ℝ)
    {z₀ : C(ℝ, ℝ)} {M L : ℝ} (hz₀_bd : ∀ x : ℝ, |z₀ x| ≤ M)
    (hz₀_lip : ∀ x y : ℝ, |z₀ x - z₀ y| ≤ L * |x - y|)
    {Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ : IsWholeLineMildSheSolution μ ℱ T J α lam z₀ Z)
    (t : Icc (0 : ℝ) T) (x : ℝ) :
    Tendsto (fun ε ↦ ∫ ω, ((mollifiedFeynmanKacLp hJ.whiteNoise α lam ε z₀ t.1 x : Ω → ℝ) ω -
      Z ω t x) ^ 2 ∂μ) (𝓝[>] 0) (𝓝 0) := by
  let hW := hJ.whiteNoise; have hprob : IsProbabilityMeasure μ := hW.isProbabilityMeasure
  have hM : 0 ≤ M := (abs_nonneg _).trans (hz₀_bd 0)
  have hL : 0 ≤ L := by have h1 := hz₀_lip 1 0; simpa using (abs_nonneg _).trans h1
  rcases eq_or_lt_of_le t.2.1 with ht0 | ht_pos
  · have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
    have ht_eq : t = ⟨0, h0⟩ := Subtype.ext ht0.symm
    refine tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) ↦ ?_)
    have hfk0 : mollifiedFeynmanKacLp hW α lam ε z₀ t.1 x =
        (z₀ x) • whiteNoiseWickExpLp hW lam 0 := by
      rw [← ht0, mollifiedFeynmanKacLp_of_pos hW α lam hε]
      rw [show (fun β : ℕ → C(unitInterval, ℝ) ↦
          z₀ (x + Real.sqrt α * gluedWienerProcess (Real.toNNReal 0) β) •
            whiteNoiseWickExpLp hW lam
              ((memLp_fkSpaceTimeKernel hε α 0 x β).toLp (fkSpaceTimeKernel α ε 0 x β))) =
          fun _ ↦ (z₀ x) • whiteNoiseWickExpLp hW lam 0 from funext fun β ↦ by
        simp only [Real.toNNReal_zero, gluedWienerProcess_zero, mul_zero, add_zero]
        rw [show (memLp_fkSpaceTimeKernel hε α 0 x β).toLp (fkSpaceTimeKernel α ε 0 x β) = 0 from
          Lp.ext <| by
            filter_upwards [(memLp_fkSpaceTimeKernel hε α 0 x β).coeFn_toLp,
              Lp.coeFn_zero ℝ 2 posHalfLineSpaceTimeMeasure] with z h1 h2
            rw [h1, h2, Pi.zero_apply,
              fkSpaceTimeKernel_of_not_mem _ _ _ _ _ (fun h ↦ by linarith)]],
        integral_const, probReal_univ, one_smul]
    have hconst0 : (mollifiedFeynmanKacLp hW α lam ε z₀ t.1 x : Ω → ℝ) =ᵐ[μ] fun _ ↦ z₀ x := by
      rw [hfk0]
      filter_upwards [Lp.coeFn_smul (z₀ x) (whiteNoiseWickExpLp hW lam 0),
        whiteNoiseWickExpLp_zero hW lam ▸ (memLp_const (1 : ℝ)).coeFn_toLp] with ω h1 h2
      rw [h1, Pi.smul_apply, smul_eq_mul, h2, mul_one]
    dsimp only
    rw [integral_congr_ae (hconst0.mono fun ω hω ↦ show
        ((mollifiedFeynmanKacLp hW α lam ε z₀ t.1 x : Ω → ℝ) ω - Z ω t x) ^ 2 = 0 by
      dsimp only at hω; rw [hω, ht_eq, hZ.init h0, sub_self, zero_pow two_ne_zero]), integral_zero]
  · obtain ⟨hZ_L2, κ, hκ, C₄, hC₄, hZ_L4⟩ := mildShe_L2_and_L4_of_bdd_init hJ hα hT lam hz₀_bd hZ
    let C_Z : ℝ := sheStabilityConst α T lam 0 * M ^ 2
    have hC_Z : 0 ≤ C_Z :=
      (integral_nonneg fun _ ↦ sq_nonneg _).trans (hZ_L2 ⟨0, ⟨le_rfl, hT.le⟩⟩ 0)
    let ZLp : ℝ → ℝ → Lp ℝ 2 μ := fun s y ↦ if hs : s ∈ Icc 0 T then
      ((hZ_L4 ⟨s, hs⟩ y).1.mono_exponent (by norm_num)).toLp (fun ω ↦ Z ω ⟨s, hs⟩ y) else 0
    have hZLp_mem : ∀ {s : ℝ} (hs : s ∈ Icc 0 T) (y : ℝ),
        (ZLp s y : Ω → ℝ) =ᵐ[μ] fun ω ↦ Z ω ⟨s, hs⟩ y := fun {s} hs y ↦ by
      simp only [ZLp, dite_eq_left_of_eq_true (eq_true hs)]
      exact ((hZ_L4 ⟨s, hs⟩ y).1.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)).coeFn_toLp
    have hZLp_norm_sq : ∀ {s : ℝ} (hs : s ∈ Icc 0 T) (y : ℝ), ‖ZLp s y‖ ^ 2 ≤ C_Z :=
      fun {s} hs y ↦ by
        rw [norm_sq_Lp, integral_congr_ae ((hZLp_mem hs y).mono fun _ hω ↦ congrArg (· ^ 2) hω)]
        exact hZ_L2 ⟨s, hs⟩ y
    let C_G : ℝ := 9 / (2 * α * Real.sqrt (2 * Real.pi))
    have hZ_space_diff : ∀ {s : ℝ} (hs : s ∈ Icc 0 T) (y w : ℝ),
        ‖ZLp s y - ZLp s w‖ ^ 2 ≤ 2 * L ^ 2 * |y - w| ^ 2 + 2 * lam ^ 2 * C_Z * C_G * |y - w| :=
      fun {s} hs y w ↦ by
        simp only [ZLp, dite_eq_left_of_eq_true (eq_true hs)]
        exact mildShe_space_diff_sq_le hJ hα hT lam hL hz₀_lip hZ hZ_L2
          (fun s' y' ↦ (hZ_L4 s' y').1) hs y w
    let C₀ : ℝ := 3 * lam ^ 2 * (4 * Real.pi * α) ^ (-(1 / 2 : ℝ))
    let C_err : ℝ := 3 * lam ^ 2 * (max (2 * L ^ 2 * (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) *
        (2 * Real.sqrt T)) (2 * lam ^ 2 * C_Z * C_G * (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) *
        (2 * Real.sqrt T) + C_Z * 4 * (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) / Real.sqrt (2 * α)))
    let E : ℝ → ℝ := fun ε ↦ C_err * (ε ^ 2 + ε)
    let C_stab : ℝ := ∑' k : ℕ,
      (C₀ * Real.sqrt Real.pi * Real.sqrt T) ^ k / Real.Gamma (1 + (k : ℝ) / 2)
    have hZ_cont_prod : ContinuousOn (fun q : ℝ × ℝ ↦ ZLp q.1 q.2) (Icc 0 T ×ˢ univ) := by
      rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
      intro q p hq; rw [tendsto_iff_norm_sub_tendsto_zero]
      have hp1 : p.1.1 ∈ Icc 0 T := p.2.1
      have hqt : Tendsto (fun n ↦ (⟨(q n).1.1, (q n).2.1⟩ : Icc 0 T)) atTop (𝓝 ⟨p.1.1, hp1⟩) :=
        tendsto_subtype_rng.mpr (continuous_fst.continuousAt.tendsto.comp
          (continuous_subtype_val.continuousAt.tendsto.comp hq))
      have hqt_lp : Tendsto (fun n ↦ ZLp (q n).1.1 p.1.2) atTop (𝓝 (ZLp p.1.1 p.1.2)) := by
        have hc := continuous_ZLp_time (fun s y ↦ (hZ_L4 s y).1) (by positivity : 0 ≤ C₄ *
          Real.exp (4 * κ * |p.1.2|)) p.1.2 (fun s ↦ (hZ_L4 s p.1.2).2)
        rw [show (fun n ↦ ZLp (q n).1.1 p.1.2) = fun n ↦
            ((hZ_L4 ⟨(q n).1.1, (q n).2.1⟩ p.1.2).1.mono_exponent (by norm_num)).toLp
              (fun ω ↦ Z ω ⟨(q n).1.1, (q n).2.1⟩ p.1.2) from funext fun n ↦ by
            simp only [ZLp, dite_eq_left_of_eq_true (eq_true (q n).2.1)],
          show ZLp p.1.1 p.1.2 = ((hZ_L4 ⟨p.1.1, hp1⟩ p.1.2).1.mono_exponent
            (by norm_num)).toLp (fun ω ↦ Z ω ⟨p.1.1, hp1⟩ p.1.2) from by
            simp only [ZLp, dite_eq_left_of_eq_true (eq_true hp1)]]
        exact hc.continuousAt.tendsto.comp hqt
      have hsp_tend : Tendsto (fun n ↦ Real.sqrt (2 * L ^ 2 * |(q n).1.2 - p.1.2| ^ 2 +
          2 * lam ^ 2 * C_Z * C_G * |(q n).1.2 - p.1.2|)) atTop (𝓝 0) := by
        have h0 : Tendsto (fun n ↦ |(q n).1.2 - p.1.2|) atTop (𝓝 0) :=
          tendsto_iff_dist_tendsto_zero.mp (continuous_snd.continuousAt.tendsto.comp
            (continuous_subtype_val.continuousAt.tendsto.comp hq))
        have hlim := ((h0.pow 2).const_mul (2 * L ^ 2)).add (h0.const_mul (2 * lam ^ 2 * C_Z * C_G))
        simp only [zero_pow two_ne_zero, mul_zero, add_zero] at hlim
        have hs0 := (Real.continuous_sqrt.tendsto 0).comp hlim
        rw [Real.sqrt_zero] at hs0; exact hs0
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (by simpa only [add_zero] using hsp_tend.add (tendsto_iff_norm_sub_tendsto_zero.mp hqt_lp))
      refine (norm_sub_le_norm_sub_add_norm_sub _ (ZLp (q n).1.1 p.1.2) _).trans
        (add_le_add ?_ le_rfl)
      rw [← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt (hZ_space_diff (q n).2.1 (q n).1.2 p.1.2)
    have hvol_eps : ∀ {ε : ℝ} (hε : 0 < ε),
        ‖mollifiedFeynmanKacLp hW α lam ε z₀ t.1 x - ZLp t.1 x‖ ^ 2 ≤ C_stab * E ε := by
      intro ε hε
      let uLp : ℝ → ℝ → Lp ℝ 2 μ := mollifiedFeynmanKacLp hW α lam ε z₀
      have hu_cont : ContinuousOn (fun q : ℝ × ℝ ↦ uLp q.1 q.2) (Ici (0 : ℝ) ×ˢ univ) :=
        continuousOn_mollifiedFeynmanKacLp hW α lam hε hz₀_bd
      let B_ε : ℝ := (M * Real.exp (lam ^ 2 / 2 * T * lineHeatKernel 1 (2 * ε ^ 2) 0)) ^ 2
      have hu_le : ∀ {r : ℝ}, r ∈ Ioc 0 T → ∀ w : ℝ, ‖uLp r w‖ ^ 2 ≤ B_ε := fun {r} hr w ↦ by
        have h1 := norm_mollifiedFeynmanKacLp_le hW α lam ε hz₀_bd hr.1.le w
        have h2 : M * Real.exp (lam ^ 2 / 2 * r * lineHeatKernel 1 (2 * ε ^ 2) 0) ≤
            M * Real.exp (lam ^ 2 / 2 * T * lineHeatKernel 1 (2 * ε ^ 2) 0) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hr.2 (by positivity)) (lineHeatKernel_nonneg _ _ _))) hM
        exact pow_le_pow_left₀ (norm_nonneg _) (h1.trans h2) 2
      let f_ε : ℝ → ℝ := fun r ↦ ⨆ q : ℚ, ‖uLp r q - ZLp r q‖ ^ 2
      have hf_bd : ∀ {r : ℝ}, r ∈ Ioc 0 T → ∀ w : ℝ,
          ‖uLp r w - ZLp r w‖ ^ 2 ≤ 2 * B_ε + 2 * C_Z := fun {r} hr w ↦ by
        have h2 := pow_le_pow_left₀ (norm_nonneg (uLp r w - ZLp r w))
          (norm_sub_le (uLp r w) (ZLp r w)) 2
        nlinarith [sq_nonneg (‖uLp r w‖ - ‖ZLp r w‖), hu_le hr w, hZLp_norm_sq ⟨hr.1.le, hr.2⟩ w]
      have hf_bddAbove : ∀ {r : ℝ}, r ∈ Ioc 0 T →
          BddAbove (range fun q : ℚ ↦ ‖uLp r q - ZLp r q‖ ^ 2) := fun {r} hr ↦
        ⟨2 * B_ε + 2 * C_Z, forall_mem_range.mpr fun q₀ ↦ hf_bd hr q₀⟩
      have hf_le_bound : ∀ {r : ℝ}, r ∈ Ioc 0 T → f_ε r ≤ 2 * B_ε + 2 * C_Z := fun hr ↦
        ciSup_le fun q₀ ↦ hf_bd hr q₀
      have hf_nn : ∀ {r : ℝ}, r ∈ Ioc 0 T → 0 ≤ f_ε r := fun hr ↦
        le_ciSup_of_le (hf_bddAbove hr) 0 (sq_nonneg _)
      have hf_pt : ∀ {r : ℝ} (hr : r ∈ Ioc 0 T) (w : ℝ), ‖uLp r w - ZLp r w‖ ^ 2 ≤ f_ε r :=
        fun {r} hr w ↦ by
          obtain ⟨v, hv_mem, hv_tend⟩ := mem_closure_iff_seq_limit.mp
            ((Rat.denseRange_cast : DenseRange ((↑) : ℚ → ℝ)).closure_range.symm ▸ mem_univ w)
          choose q hq_eq using hv_mem
          have hcont_r : Continuous (fun y : ℝ ↦ ‖uLp r y - ZLp r y‖ ^ 2) :=
            (((hu_cont.comp_continuous ((continuous_const (y := r)).prodMk continuous_id)
              fun _ ↦ ⟨hr.1.le, mem_univ _⟩).sub (hZ_cont_prod.comp_continuous
              ((continuous_const (y := r)).prodMk continuous_id)
              fun _ ↦ ⟨⟨hr.1.le, hr.2⟩, mem_univ _⟩)).norm).pow 2
          exact le_of_tendsto (hcont_r.continuousAt.tendsto.comp (by
            simpa only [hq_eq] using hv_tend : Tendsto (fun n ↦ (q n : ℝ)) atTop (𝓝 w)))
            (.of_forall fun n ↦ le_ciSup (hf_bddAbove hr) (q n))
      have hf_meas : Measurable (fun r ↦ if r ∈ Ioc 0 T then f_ε r else 0) := by
        let clamp : ℝ → ℝ := fun r ↦ max 0 (min T r)
        have hclamp_cont : Continuous clamp :=
          continuous_const.max (continuous_const.min continuous_id)
        have hclamp_mem : ∀ r, clamp r ∈ Icc 0 T := fun r ↦
          ⟨le_max_left _ _, max_le hT.le (min_le_left _ _)⟩
        have hclamp_eq : ∀ {r}, r ∈ Ioc 0 T → clamp r = r := fun {r} hr ↦ by
          dsimp only [clamp]; rw [min_eq_right hr.2, max_eq_right hr.1.le]
        let g : ℚ → ℝ → ℝ := fun q r ↦
          if r ∈ Ioc 0 T then ‖uLp (clamp r) q - ZLp (clamp r) q‖ ^ 2 else 0
        have hg_m : ∀ q : ℚ, Measurable (g q) := fun q ↦
          Measurable.ite measurableSet_Ioc (((((hu_cont.comp_continuous
            (hclamp_cont.prodMk continuous_const) fun r ↦ ⟨(hclamp_mem r).1, mem_univ _⟩).sub
            (hZ_cont_prod.comp_continuous (hclamp_cont.prodMk continuous_const) fun r ↦
            ⟨hclamp_mem r, mem_univ _⟩)).norm).pow 2).measurable) measurable_const
        rw [show (fun r ↦ if r ∈ Ioc 0 T then f_ε r else 0) = fun r ↦ ⨆ q : ℚ, g q r from
          funext fun r ↦ by
            by_cases hr : r ∈ Ioc 0 T
            · simp only [hr, ↓reduceIte, f_ε, g, hclamp_eq hr]
            · simp only [hr, ↓reduceIte, g, ciSup_const]]
        refine measurable_of_Ioi fun c ↦ ?_
        have hbdd : ∀ r : ℝ, BddAbove (range fun q : ℚ ↦ g q r) := fun r ↦
          ⟨max (2 * B_ε + 2 * C_Z) 0, forall_mem_range.mpr fun q ↦ by
            by_cases hr : r ∈ Ioc 0 T
            · simp only [g, hr, ↓reduceIte, hclamp_eq hr]
              exact (hf_bd hr q).trans (le_max_left _ _)
            · simp only [g, hr, ↓reduceIte, le_max_right]⟩
        rw [show ((fun r ↦ ⨆ q : ℚ, g q r) ⁻¹' Ioi c) = ⋃ q : ℚ, {r : ℝ | c < g q r} by
          ext r; exact (lt_ciSup_iff (hbdd r)).trans (by simp)]
        exact MeasurableSet.iUnion fun q ↦ (hg_m q) measurableSet_Ioi
      have hf_int : ∀ s ∈ Ioc 0 T,
          IntegrableOn (fun r ↦ (s - r) ^ (-(1 / 2 : ℝ)) * f_ε r) (Ioc 0 s) := fun s hs ↦ by
        have hm_f : AEStronglyMeasurable (fun r ↦ (s - r) ^ (-(1 / 2 : ℝ)) * f_ε r)
            (volume.restrict (Ioc 0 s)) :=
          ((((measurable_const : Measurable fun _ : ℝ ↦ s).sub measurable_id).pow_const
            (-(1 / 2 : ℝ))).mul hf_meas).aestronglyMeasurable.restrict.congr
            ((ae_restrict_mem measurableSet_Ioc).mono fun r (hr : r ∈ Ioc 0 s) ↦ by
              have hrT : r ∈ Ioc 0 T := ⟨hr.1, hr.2.trans hs.2⟩
              dsimp only [Pi.mul_apply, Pi.sub_apply, id_eq]
              simp only [hrT, ↓reduceIte])
        refine ((integrableOn_Ioc_sub_rpow_neg_half hs.1).const_mul (2 * B_ε + 2 * C_Z)).mono' hm_f
          ((ae_restrict_mem measurableSet_Ioc).mono fun r hr ↦ ?_)
        have hrT : r ∈ Ioc 0 T := ⟨hr.1, hr.2.trans hs.2⟩
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hr.2) _) (hf_nn hrT))]
        exact (mul_le_mul_of_nonneg_left (hf_le_bound hrT)
          (Real.rpow_nonneg (sub_nonneg.mpr hr.2) _)).trans_eq (mul_comm _ _)
      have hvol := volterra_inhomog_le hT.le (by positivity : 0 ≤ C₀) (by positivity : 0 ≤ E ε)
        (fun s hs ↦ hf_le_bound hs) hf_int fun s hs ↦ ciSup_le fun q ↦
          mollifiedFeynmanKac_volterra_step hJ hα lam hε hC_Z hz₀_bd hZ
            hZLp_mem hZLp_norm_sq hZ_space_diff hZ_cont_prod hu_le hu_cont hf_bd hf_nn hf_pt
            hf_int hs q
      exact (hf_pt ⟨ht_pos, t.2.2⟩ x).trans ((hvol t.1 ⟨ht_pos, t.2.2⟩).trans_eq (mul_comm _ _))
    have hnorm_eq : ∀ {ε : ℝ},
        ∫ ω, ((mollifiedFeynmanKacLp hW α lam ε z₀ t.1 x : Ω → ℝ) ω - Z ω t x) ^ 2 ∂μ =
          ‖mollifiedFeynmanKacLp hW α lam ε z₀ t.1 x - ZLp t.1 x‖ ^ 2 := fun {ε} ↦ by
      rw [norm_sq_Lp]; refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (mollifiedFeynmanKacLp hW α lam ε z₀ t.1 x) (ZLp t.1 x),
        hZLp_mem t.2 x] with ω h1 h2
      rw [h1, Pi.sub_apply, h2]
    have hE_tend : Tendsto (fun ε ↦ C_stab * E ε) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun ε : ℝ ↦ C_stab * (C_err * (ε ^ 2 + ε))) (𝓝 0)
          (𝓝 (C_stab * (C_err * (0 ^ 2 + 0)))) :=
        tendsto_const_nhds.mul (tendsto_const_nhds.mul
          ((continuous_id.pow 2).add continuous_id).continuousAt.tendsto)
      rw [zero_pow two_ne_zero, add_zero, mul_zero, mul_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) ↦ ?_) hE_tend
    rw [hnorm_eq]; exact hvol_eps hε

end MainTheorem

end ProbabilityTheory.SheCore
