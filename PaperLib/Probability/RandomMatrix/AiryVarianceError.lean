module

public import PaperLib.Probability.RandomMatrix.AiryVarianceBounds

import PaperLib.Probability.StochasticAiry.FormDomain
import PaperLib.Probability.StochasticAiry.LocalTimeBounds
import PaperLib.Probability.StochasticAiry.LocalTimeMeasurability
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Short-Time Linearization and Weight-Freezing Error Bounds

Proves the `O(t^(3/2))` short-time error bound between the exact Dirichlet Stochastic Airy trace
variance `dirichletVarianceENNReal` and its linearized, frozen-weight main term
`dirichletVarianceMainTerm`, using only standard Lean axioms.

## Main declarations

* `PaperLib.Probability.exists_abs_dirichletVariance_sub_mainTerm_le`: uniform `O(t^(3/2))` bound
  on `|(dirichletVarianceENNReal β B P_B t).toReal - dirichletVarianceMainTerm β B P_B t|` for
  `0 < t ≤ 1`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability Topology
open scoped ENNReal InnerProductSpace NNReal

namespace PaperLib.Probability

section VarianceErrorBounds

private def dirichletVarianceMidENNReal {Ω_B : Type*} [MeasurableSpace Ω_B] (β : ℝ)
    (B : ℝ≥0 → Ω_B → ℝ) (P_B : Measure Ω_B) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in Set.Ioi (0 : ℝ), ∫⁻ y in Set.Ioi (0 : ℝ),
    ENNReal.ofReal (reflectedHeatKernel t x x * reflectedHeatKernel t y y) *
      ∫⁻ q : (Ω_B × ℝ) × (Ω_B × ℝ),
        ENNReal.ofReal (dirichletBridgeWeight t x B q.1 * dirichletBridgeWeight t y B q.2 *
          (halfLineInner (reflectedLocalTime t x B q.1) (reflectedLocalTime t y B q.2) / β))
        ∂((reflectedBridgeMeasure P_B).prod (reflectedBridgeMeasure P_B))

private lemma exists_linearization_error_bound {Ω_B : Type*} [MeasurableSpace Ω_B]
    {P_B : Measure Ω_B} {β : ℝ} (hβ : 0 < β) {B : ℝ≥0 → Ω_B → ℝ} (hB : IsBrownianReal B P_B)
    (hBm : ∀ s : ℝ≥0, Measurable (B s)) (hBc : ∀ ω, Continuous (B · ω)) :
    ∃ C₁ > 0, ∀ {t : ℝ}, 0 < t → t ≤ 1 →
      dirichletVarianceMidENNReal β B P_B t ≤ dirichletVarianceENNReal β B P_B t ∧
      dirichletVarianceENNReal β B P_B t ≤
        dirichletVarianceMidENNReal β B P_B t + ENNReal.ofReal (C₁ * t ^ (3 / 2 : ℝ)) := by
  have _ : IsProbabilityMeasure P_B := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  obtain ⟨C8, hC8_pos, hC8⟩ := lintegral_prod_L2_pow_mul_exp_le hB hBm (4 / β) (by positivity) 8
  let C_pot : ℝ := 1 + 4 * 2 * Real.sqrt (8 * Real.pi) * Real.exp (2 * (2 : ℝ) ^ 2)
  have hC_pot_pos : 0 < C_pot := by positivity
  let C_in : ℝ := C_pot ^ (1 / 4 : ℝ) * ((16 / (2 * β) ^ 8) * C8) ^ (1 / 4 : ℝ) * Real.sqrt 8
  have hC_in_pos : 0 < C_in := by positivity
  let C₁ : ℝ := (2 / Real.pi) * C_in * (2 * Real.sqrt (144 * Real.pi))
  have hC₁_pos : 0 < C₁ := by positivity
  refine ⟨C₁, hC₁_pos, fun {t} ht ht1 ↦ ?_⟩
  let μ := reflectedBridgeMeasure P_B
  let rem (x y : ℝ) (q : (Ω_B × ℝ) × (Ω_B × ℝ)) : ℝ :=
    dirichletBridgeWeight t x B q.1 * dirichletBridgeWeight t y B q.2 *
      (Real.exp ((1 / (2 * β)) * (halfLineL2NormSq (reflectedLocalTime t x B q.1) +
          halfLineL2NormSq (reflectedLocalTime t y B q.2))) *
        (Real.exp (halfLineInner (reflectedLocalTime t x B q.1)
          (reflectedLocalTime t y B q.2) / β) - 1) -
        halfLineInner (reflectedLocalTime t x B q.1) (reflectedLocalTime t y B q.2) / β)
  have hrem_nn (x y : ℝ) (q : (Ω_B × ℝ) × (Ω_B × ℝ)) : 0 ≤ rem x y q := by
    have hW : 0 ≤ halfLineInner (reflectedLocalTime t x B q.1) (reflectedLocalTime t y B q.2) / β :=
      div_nonneg (halfLineInner_reflectedLocalTime_nonneg t t x y B q.1 q.2) hβ.le
    have hWU : halfLineInner (reflectedLocalTime t x B q.1) (reflectedLocalTime t y B q.2) / β ≤
        (1 / (2 * β)) * (halfLineL2NormSq (reflectedLocalTime t x B q.1) +
          halfLineL2NormSq (reflectedLocalTime t y B q.2)) := by
      calc halfLineInner (reflectedLocalTime t x B q.1) (reflectedLocalTime t y B q.2) / β
          ≤ ((1 / 2 : ℝ) * (halfLineL2NormSq (reflectedLocalTime t x B q.1) +
              halfLineL2NormSq (reflectedLocalTime t y B q.2))) / β :=
            div_le_div_of_nonneg_right
              (halfLineInner_reflectedLocalTime_le_half_sum t t x y B q.1 q.2) hβ.le
        _ = (1 / (2 * β)) * (halfLineL2NormSq (reflectedLocalTime t x B q.1) +
              halfLineL2NormSq (reflectedLocalTime t y B q.2)) := by ring
    exact mul_nonneg (mul_nonneg (dirichletBridgeWeight_nonneg _ _ _ _)
      (dirichletBridgeWeight_nonneg _ _ _ _)) (exp_mul_exp_sub_one_sub_le hW hWU).1
  constructor
  · rw [dirichletVarianceENNReal_def]
    refine lintegral_mono fun x ↦ lintegral_mono fun y ↦
      mul_le_mul_right (lintegral_mono fun q ↦ ENNReal.ofReal_le_ofReal ?_) _
    linarith [hrem_nn x y q]
  · let E₁ : ℝ≥0∞ := ∫⁻ x in Set.Ioi (0 : ℝ), ∫⁻ y in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (reflectedHeatKernel t x x * reflectedHeatKernel t y y) *
        ∫⁻ q, ENNReal.ofReal (rem x y q) ∂(μ.prod μ)
    have hle_add : dirichletVarianceENNReal β B P_B t ≤
        dirichletVarianceMidENNReal β B P_B t + E₁ := by
      have hm_mid_xy : Measurable (fun p : ℝ × ℝ ↦
          ENNReal.ofReal (reflectedHeatKernel t p.1 p.1 * reflectedHeatKernel t p.2 p.2) *
            ∫⁻ q : (Ω_B × ℝ) × (Ω_B × ℝ),
              ENNReal.ofReal (dirichletBridgeWeight t p.1 B q.1 *
                dirichletBridgeWeight t p.2 B q.2 *
                (halfLineInner (reflectedLocalTime t p.1 B q.1)
                  (reflectedLocalTime t p.2 B q.2) / β)) ∂(μ.prod μ)) := by
        have hk : Measurable (fun p : ℝ × ℝ ↦
            ENNReal.ofReal (reflectedHeatKernel t p.1 p.1 * reflectedHeatKernel t p.2 p.2)) :=
          ENNReal.measurable_ofReal.comp
            ((measurable_uncurry_reflectedHeatKernel.comp
                (measurable_const.prodMk (measurable_fst.prodMk measurable_fst))).mul
              (measurable_uncurry_reflectedHeatKernel.comp
                (measurable_const.prodMk (measurable_snd.prodMk measurable_snd))))
        have hw : Measurable (fun s : (ℝ × ℝ) × ((Ω_B × ℝ) × (Ω_B × ℝ)) ↦
            ENNReal.ofReal (dirichletBridgeWeight t s.1.1 B s.2.1 *
              dirichletBridgeWeight t s.1.2 B s.2.2 *
              (halfLineInner (reflectedLocalTime t s.1.1 B s.2.1)
                (reflectedLocalTime t s.1.2 B s.2.2) / β))) :=
          ENNReal.measurable_ofReal.comp
            ((((measurable_dirichletBridgeWeight_joint hBm t).comp
                ((measurable_fst.comp measurable_fst).prodMk
                  (measurable_fst.comp measurable_snd))).mul
              ((measurable_dirichletBridgeWeight_joint hBm t).comp
                ((measurable_snd.comp measurable_fst).prodMk
                  (measurable_snd.comp measurable_snd)))).mul
              ((measurable_halfLineInner_reflectedLocalTime_prod hBm t t).div_const β))
        exact hk.mul hw.lintegral_prod_right'
      have hinner (x y : ℝ) :
          ENNReal.ofReal (reflectedHeatKernel t x x * reflectedHeatKernel t y y) *
            (∫⁻ q, ENNReal.ofReal (dirichletBridgeWeight t x B q.1 *
              dirichletBridgeWeight t y B q.2 *
              Real.exp ((1 / (2 * β)) * (halfLineL2NormSq (reflectedLocalTime t x B q.1) +
                halfLineL2NormSq (reflectedLocalTime t y B q.2))) *
              (Real.exp (halfLineInner (reflectedLocalTime t x B q.1)
                (reflectedLocalTime t y B q.2) / β) - 1)) ∂(μ.prod μ)) =
            ENNReal.ofReal (reflectedHeatKernel t x x * reflectedHeatKernel t y y) *
              (∫⁻ q, ENNReal.ofReal (dirichletBridgeWeight t x B q.1 *
                dirichletBridgeWeight t y B q.2 *
                (halfLineInner (reflectedLocalTime t x B q.1)
                  (reflectedLocalTime t y B q.2) / β)) ∂(μ.prod μ)) +
            ENNReal.ofReal (reflectedHeatKernel t x x * reflectedHeatKernel t y y) *
              ∫⁻ q, ENNReal.ofReal (rem x y q) ∂(μ.prod μ) := by
        rw [← mul_add]
        congr 1
        have hm_q : Measurable (fun q : (Ω_B × ℝ) × (Ω_B × ℝ) ↦
            ENNReal.ofReal (dirichletBridgeWeight t x B q.1 * dirichletBridgeWeight t y B q.2 *
              (halfLineInner (reflectedLocalTime t x B q.1)
                (reflectedLocalTime t y B q.2) / β))) :=
          ENNReal.measurable_ofReal.comp
            ((((measurable_dirichletBridgeWeight_joint hBm t).comp
                (measurable_const.prodMk measurable_fst)).mul
              ((measurable_dirichletBridgeWeight_joint hBm t).comp
                (measurable_const.prodMk measurable_snd))).mul
              ((measurable_halfLineInner_reflectedLocalTime_prod_at hBm t t x y).div_const β))
        rw [← lintegral_add_left hm_q]
        refine lintegral_congr fun q ↦ ?_
        have h1 : 0 ≤ dirichletBridgeWeight t x B q.1 * dirichletBridgeWeight t y B q.2 *
            (halfLineInner (reflectedLocalTime t x B q.1) (reflectedLocalTime t y B q.2) / β) :=
          mul_nonneg (mul_nonneg (dirichletBridgeWeight_nonneg _ _ _ _)
            (dirichletBridgeWeight_nonneg _ _ _ _))
            (div_nonneg (halfLineInner_reflectedLocalTime_nonneg t t x y B q.1 q.2) hβ.le)
        rw [← ENNReal.ofReal_add h1 (hrem_nn x y q)]
        congr 1; dsimp only [rem]; ring
      have hmid_x : Measurable (fun x : ℝ ↦
          ∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal (reflectedHeatKernel t x x *
            reflectedHeatKernel t y y) *
            ∫⁻ q : (Ω_B × ℝ) × (Ω_B × ℝ),
              ENNReal.ofReal (dirichletBridgeWeight t x B q.1 *
                dirichletBridgeWeight t y B q.2 *
                (halfLineInner (reflectedLocalTime t x B q.1)
                  (reflectedLocalTime t y B q.2) / β)) ∂(μ.prod μ)) :=
        hm_mid_xy.lintegral_prod_right'
      refine le_of_eq ?_
      rw [dirichletVarianceENNReal_def]
      change (∫⁻ x in Set.Ioi (0 : ℝ), ∫⁻ y in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (reflectedHeatKernel t x x * reflectedHeatKernel t y y) *
          ∫⁻ q : (Ω_B × ℝ) × (Ω_B × ℝ),
            ENNReal.ofReal (dirichletBridgeWeight t x B q.1 * dirichletBridgeWeight t y B q.2 *
              Real.exp ((1 / (2 * β)) * (halfLineL2NormSq (reflectedLocalTime t x B q.1) +
                halfLineL2NormSq (reflectedLocalTime t y B q.2))) *
              (Real.exp (halfLineInner (reflectedLocalTime t x B q.1)
                (reflectedLocalTime t y B q.2) / β) - 1)) ∂(μ.prod μ)) = _
      simp_rw [hinner]
      have hy_add (x : ℝ) :
          (∫⁻ y in Set.Ioi (0 : ℝ),
            (ENNReal.ofReal (reflectedHeatKernel t x x * reflectedHeatKernel t y y) *
              ∫⁻ q, ENNReal.ofReal (dirichletBridgeWeight t x B q.1 *
                dirichletBridgeWeight t y B q.2 *
                (halfLineInner (reflectedLocalTime t x B q.1)
                  (reflectedLocalTime t y B q.2) / β)) ∂(μ.prod μ) +
            ENNReal.ofReal (reflectedHeatKernel t x x * reflectedHeatKernel t y y) *
              ∫⁻ q, ENNReal.ofReal (rem x y q) ∂(μ.prod μ))) =
            (∫⁻ y in Set.Ioi (0 : ℝ),
              ENNReal.ofReal (reflectedHeatKernel t x x * reflectedHeatKernel t y y) *
                ∫⁻ q, ENNReal.ofReal (dirichletBridgeWeight t x B q.1 *
                  dirichletBridgeWeight t y B q.2 *
                  (halfLineInner (reflectedLocalTime t x B q.1)
                    (reflectedLocalTime t y B q.2) / β)) ∂(μ.prod μ)) +
            ∫⁻ y in Set.Ioi (0 : ℝ),
              ENNReal.ofReal (reflectedHeatKernel t x x * reflectedHeatKernel t y y) *
                ∫⁻ q, ENNReal.ofReal (rem x y q) ∂(μ.prod μ) :=
        lintegral_add_left (hm_mid_xy.comp (measurable_const.prodMk measurable_id)) _
      simp_rw [hy_add]
      exact lintegral_add_left hmid_x _
    refine hle_add.trans ?_
    gcongr
    have hinner_bd (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
        (∫⁻ q, ENNReal.ofReal (rem x y q) ∂(μ.prod μ)) ≤
          ENNReal.ofReal (C_in * t ^ (3 : ℝ) *
            Real.exp (-(1 / 2 : ℝ) * t * x) * Real.exp (-((x - y) ^ 2 / (144 * t)))) := by
      let S : Set ((Ω_B × ℝ) × (Ω_B × ℝ)) :=
        {q | |x - y| ≤ bridgeMaxDev t x B q.1 + bridgeMaxDev t y B q.2}
      have hS_m : MeasurableSet S := measurableSet_le measurable_const
        (((measurable_bridgeMaxDev hBm ht x).comp measurable_fst).add
          ((measurable_bridgeMaxDev hBm ht y).comp measurable_snd))
      let f : (Ω_B × ℝ) × (Ω_B × ℝ) → ℝ≥0∞ := fun q ↦ ENNReal.ofReal
        (Real.exp (-(1 / 2 : ℝ) * halfLineInner (reflectedLocalTime t x B q.1) airyPotential))
      let g : (Ω_B × ℝ) × (Ω_B × ℝ) → ℝ≥0∞ := fun q ↦ ENNReal.ofReal
        (2 * ((1 / (2 * β)) * (halfLineL2NormSq (reflectedLocalTime t x B q.1) +
            halfLineL2NormSq (reflectedLocalTime t y B q.2))) ^ 2 *
          Real.exp ((1 / β) * (halfLineL2NormSq (reflectedLocalTime t x B q.1) +
            halfLineL2NormSq (reflectedLocalTime t y B q.2))))
      let h : (Ω_B × ℝ) × (Ω_B × ℝ) → ℝ≥0∞ := S.indicator (fun _ ↦ (1 : ℝ≥0∞))
      have hf_m : Measurable f := ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (measurable_const.mul
          ((measurable_halfLineInner_reflectedLocalTime_airyPotential hBm t).comp
            (measurable_const.prodMk measurable_fst))))
      have hg_m : Measurable g := ENNReal.measurable_ofReal.comp
        ((measurable_const.mul ((measurable_const.mul
          (((measurable_halfLineL2NormSq_reflectedLocalTime hBm t x).comp measurable_fst).add
            ((measurable_halfLineL2NormSq_reflectedLocalTime hBm t y).comp
              measurable_snd))).pow_const 2)).mul
        (Real.measurable_exp.comp (measurable_const.mul
          (((measurable_halfLineL2NormSq_reflectedLocalTime hBm t x).comp measurable_fst).add
            ((measurable_halfLineL2NormSq_reflectedLocalTime hBm t y).comp measurable_snd)))))
      have hh_m : Measurable h := measurable_const.indicator hS_m
      have hpt (q : (Ω_B × ℝ) × (Ω_B × ℝ)) : ENNReal.ofReal (rem x y q) ≤ f q * g q * h q := by
        by_cases h0 : halfLineInner (reflectedLocalTime t x B q.1)
            (reflectedLocalTime t y B q.2) = 0
        · have : rem x y q = 0 := by simp [rem, h0]
          rw [this, ENNReal.ofReal_zero]; exact zero_le
        · have hqS : q ∈ S := halfLineInner_ne_zero_imp_le_add_bridgeMaxDev ht h0
          simp only [h, Set.indicator_of_mem hqS, mul_one]
          dsimp only [f, g]
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
          refine ENNReal.ofReal_le_ofReal ?_
          let U : ℝ := (1 / (2 * β)) * (halfLineL2NormSq (reflectedLocalTime t x B q.1) +
            halfLineL2NormSq (reflectedLocalTime t y B q.2))
          let W : ℝ := halfLineInner (reflectedLocalTime t x B q.1)
            (reflectedLocalTime t y B q.2) / β
          have hW : 0 ≤ W :=
            div_nonneg (halfLineInner_reflectedLocalTime_nonneg t t x y B q.1 q.2) hβ.le
          have hWU : W ≤ U := by
            calc W ≤ ((1 / 2 : ℝ) * (halfLineL2NormSq (reflectedLocalTime t x B q.1) +
                    halfLineL2NormSq (reflectedLocalTime t y B q.2))) / β :=
                  div_le_div_of_nonneg_right
                    (halfLineInner_reflectedLocalTime_le_half_sum t t x y B q.1 q.2) hβ.le
              _ = U := by dsimp only [U]; ring
          have hrem_bd : Real.exp U * (Real.exp W - 1) - W ≤ 2 * U ^ 2 * Real.exp (2 * U) := by
            have h1 := (exp_mul_exp_sub_one_sub_le hW hWU).2
            have hU : 0 ≤ U := hW.trans hWU
            calc Real.exp U * (Real.exp W - 1) - W
                ≤ 2 * U * W * Real.exp (2 * U) := h1
              _ ≤ 2 * U * U * Real.exp (2 * U) := by gcongr
              _ = 2 * U ^ 2 * Real.exp (2 * U) := by ring
          have h2U : 2 * U = (1 / β) * (halfLineL2NormSq (reflectedLocalTime t x B q.1) +
              halfLineL2NormSq (reflectedLocalTime t y B q.2)) := by dsimp only [U]; ring
          have hwt : dirichletBridgeWeight t x B q.1 * dirichletBridgeWeight t y B q.2 ≤
              Real.exp (-(1 / 2 : ℝ) *
                halfLineInner (reflectedLocalTime t x B q.1) airyPotential) := by
            calc dirichletBridgeWeight t x B q.1 * dirichletBridgeWeight t y B q.2
                ≤ Real.exp (-(1 / 2 : ℝ) *
                    halfLineInner (reflectedLocalTime t x B q.1) airyPotential) * 1 :=
                  mul_le_mul (dirichletBridgeWeight_le_exp t x B q.1)
                    (dirichletBridgeWeight_le_one t y B q.2)
                    (dirichletBridgeWeight_nonneg _ _ _ _) (Real.exp_pos _).le
              _ = _ := mul_one _
          rw [← h2U]
          exact mul_le_mul hwt hrem_bd (exp_mul_exp_sub_one_sub_le hW hWU).1 (Real.exp_pos _).le
      have hf4 : (∫⁻ q, f q ^ (4 : ℝ) ∂(μ.prod μ)) ≤
          ENNReal.ofReal (C_pot * Real.exp (-2 * t * x)) := by
        have hrew (q : (Ω_B × ℝ) × (Ω_B × ℝ)) : f q ^ (4 : ℝ) = ENNReal.ofReal
            (Real.exp (-2 * halfLineInner (reflectedLocalTime t x B q.1) airyPotential)) := by
          dsimp only [f]
          rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by norm_num : (0 : ℝ) ≤ 4)]
          congr 1; rw [← Real.exp_mul]; congr 1; ring
        simp_rw [hrew]
        rw [lintegral_prod (fun q : (Ω_B × ℝ) × (Ω_B × ℝ) ↦ ENNReal.ofReal
            (Real.exp (-2 * halfLineInner (reflectedLocalTime t x B q.1) airyPotential)))
          (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
            (measurable_const.mul
              ((measurable_halfLineInner_reflectedLocalTime_airyPotential hBm t).comp
                (measurable_const.prodMk measurable_fst))))).aemeasurable]
        simp_rw [lintegral_const, measure_univ, mul_one]
        exact lintegral_exp_neg_airyPotential_le hB hBm hBc two_pos ht ht1 hx
      have hg4 : (∫⁻ q, g q ^ (4 : ℝ) ∂(μ.prod μ)) ≤
          ENNReal.ofReal ((16 / (2 * β) ^ 8) * C8 * t ^ (12 : ℝ)) := by
        have hrew (q : (Ω_B × ℝ) × (Ω_B × ℝ)) : g q ^ (4 : ℝ) =
            ENNReal.ofReal (16 / (2 * β) ^ 8) * ENNReal.ofReal
              ((halfLineL2NormSq (reflectedLocalTime t x B q.1) +
                  halfLineL2NormSq (reflectedLocalTime t y B q.2)) ^ 8 *
                Real.exp ((4 / β) * (halfLineL2NormSq (reflectedLocalTime t x B q.1) +
                  halfLineL2NormSq (reflectedLocalTime t y B q.2)))) := by
          dsimp only [g]
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0 : ℝ) ≤ 4),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_pow, mul_pow,
            ← Real.exp_nat_mul]
          push_cast; ring
        simp_rw [hrew]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        calc ENNReal.ofReal (16 / (2 * β) ^ 8) * _
            ≤ ENNReal.ofReal (16 / (2 * β) ^ 8) *
                ENNReal.ofReal (C8 * t ^ ((3 * (8 : ℕ)) / 2 : ℝ)) := by
              gcongr; exact hC8 ht ht1 hx hy
          _ = ENNReal.ofReal ((16 / (2 * β) ^ 8) * C8 * t ^ (12 : ℝ)) := by
              rw [← ENNReal.ofReal_mul (by positivity)]
              congr 1; norm_num; ring
      have hh2 : (∫⁻ q, h q ^ (2 : ℝ) ∂(μ.prod μ)) ≤
          ENNReal.ofReal (8 * Real.exp (-((x - y) ^ 2 / (72 * t)))) := by
        have hrew (q : (Ω_B × ℝ) × (Ω_B × ℝ)) :
            h q ^ (2 : ℝ) = S.indicator (fun _ ↦ (1 : ℝ≥0∞)) q := by
          dsimp only [h]; by_cases hq : q ∈ S <;> simp [hq]
        simp_rw [hrew]
        rw [lintegral_indicator_const hS_m, one_mul]
        exact overlap_measure_le hB hBm hBc ht hx hy
      calc (∫⁻ q, ENNReal.ofReal (rem x y q) ∂(μ.prod μ))
          ≤ ∫⁻ q, f q * g q * h q ∂(μ.prod μ) := lintegral_mono hpt
        _ ≤ (∫⁻ q, f q ^ (4 : ℝ) ∂(μ.prod μ)) ^ (1 / 4 : ℝ) *
              (∫⁻ q, g q ^ (4 : ℝ) ∂(μ.prod μ)) ^ (1 / 4 : ℝ) *
              (∫⁻ q, h q ^ (2 : ℝ) ∂(μ.prod μ)) ^ (1 / 2 : ℝ) :=
            lintegral_cs_twice _ hf_m.aemeasurable hg_m.aemeasurable hh_m.aemeasurable
        _ ≤ ENNReal.ofReal (C_pot * Real.exp (-2 * t * x)) ^ (1 / 4 : ℝ) *
              ENNReal.ofReal ((16 / (2 * β) ^ 8) * C8 * t ^ (12 : ℝ)) ^ (1 / 4 : ℝ) *
              ENNReal.ofReal (8 * Real.exp (-((x - y) ^ 2 / (72 * t)))) ^ (1 / 2 : ℝ) := by
            gcongr
        _ = ENNReal.ofReal (C_in * t ^ (3 : ℝ) *
              Real.exp (-(1 / 2 : ℝ) * t * x) * Real.exp (-((x - y) ^ 2 / (144 * t)))) := by
            rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 4),
              ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 4),
              ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 2),
              ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            rw [Real.mul_rpow hC_pot_pos.le (Real.exp_pos _).le,
              Real.mul_rpow (by positivity) (Real.rpow_nonneg ht.le _),
              Real.mul_rpow (by norm_num) (Real.exp_pos _).le,
              ← Real.exp_mul, ← Real.exp_mul, ← Real.rpow_mul ht.le, ← Real.sqrt_eq_rpow]
            have h1 : (-2 * t * x) * (1 / 4 : ℝ) = -(1 / 2 : ℝ) * t * x := by ring
            have h2 : (-((x - y) ^ 2 / (72 * t))) * (1 / 2 : ℝ) =
                -((x - y) ^ 2 / (144 * t)) := by ring
            rw [h1, h2]
            norm_num [C_in]
            ring
    calc E₁ ≤ ∫⁻ x in Set.Ioi (0 : ℝ), ∫⁻ y in Set.Ioi (0 : ℝ),
            ENNReal.ofReal ((2 / (Real.pi * t)) * C_in * t ^ (3 : ℝ)) *
              ENNReal.ofReal (Real.exp (-((1 / 2 : ℝ) * t) * x) *
                Real.exp (-(1 / (144 * t)) * (x - y) ^ 2)) := by
          refine setLIntegral_mono' measurableSet_Ioi fun x hx ↦
            setLIntegral_mono' measurableSet_Ioi fun y hy ↦ ?_
          have hk : reflectedHeatKernel t x x * reflectedHeatKernel t y y ≤ 2 / (Real.pi * t) := by
            calc reflectedHeatKernel t x x * reflectedHeatKernel t y y
                ≤ (2 / Real.sqrt (2 * Real.pi * t)) * (2 / Real.sqrt (2 * Real.pi * t)) :=
                  mul_le_mul (reflectedHeatKernel_le ht x x) (reflectedHeatKernel_le ht y y)
                    (reflectedHeatKernel_nonneg t y y) (by positivity)
              _ = 4 / (Real.sqrt (2 * Real.pi * t)) ^ 2 := by ring
              _ = 2 / (Real.pi * t) := by
                  rw [Real.sq_sqrt (by positivity)]; field_simp [Real.pi_pos.ne', ht.ne']; ring
          calc ENNReal.ofReal (reflectedHeatKernel t x x * reflectedHeatKernel t y y) *
                  ∫⁻ q, ENNReal.ofReal (rem x y q) ∂(μ.prod μ)
              ≤ ENNReal.ofReal (2 / (Real.pi * t)) *
                  ENNReal.ofReal (C_in * t ^ (3 : ℝ) *
                    Real.exp (-(1 / 2 : ℝ) * t * x) * Real.exp (-((x - y) ^ 2 / (144 * t)))) :=
                mul_le_mul' (ENNReal.ofReal_le_ofReal hk) (hinner_bd x y hx hy)
            _ = _ := by
                rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
                congr 1; ring_nf
      _ = ENNReal.ofReal ((2 / (Real.pi * t)) * C_in * t ^ (3 : ℝ)) *
            ∫⁻ x in Set.Ioi (0 : ℝ), ∫⁻ y in Set.Ioi (0 : ℝ),
              ENNReal.ofReal (Real.exp (-((1 / 2 : ℝ) * t) * x) *
                Real.exp (-(1 / (144 * t)) * (x - y) ^ 2)) := by
          simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal ((2 / (Real.pi * t)) * C_in * t ^ (3 : ℝ)) *
            ENNReal.ofReal ((((1 / 2 : ℝ) * t)⁻¹) * Real.sqrt (Real.pi / (1 / (144 * t)))) := by
          gcongr
          exact lintegral_Ioi_Ioi_exp_neg_mul_exp_sub_sq (by positivity) (by positivity)
      _ = ENNReal.ofReal (C₁ * t ^ (3 / 2 : ℝ)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hsq : Real.sqrt (Real.pi / (1 / (144 * t))) =
              Real.sqrt (144 * Real.pi) * Real.sqrt t := by
            rw [show Real.pi / (1 / (144 * t)) = (144 * Real.pi) * t by field_simp,
              Real.sqrt_mul (by positivity)]
          rw [hsq, Real.sqrt_eq_rpow t]
          have hpow : t ^ (3 : ℝ) * t ^ (1 / 2 : ℝ) * (t⁻¹ * t⁻¹) = t ^ (3 / 2 : ℝ) := by
            rw [← Real.rpow_add ht, ← Real.rpow_neg_one t, ← Real.rpow_add ht,
              ← Real.rpow_add ht]
            congr 1; norm_num
          dsimp only [C₁]
          calc 2 / (Real.pi * t) * C_in * t ^ (3 : ℝ) *
                (((1 / 2 : ℝ) * t)⁻¹ * (Real.sqrt (144 * Real.pi) * t ^ (1 / 2 : ℝ)))
              = (2 / Real.pi) * C_in * (2 * Real.sqrt (144 * Real.pi)) *
                  (t ^ (3 : ℝ) * t ^ (1 / 2 : ℝ) * (t⁻¹ * t⁻¹)) := by
                field_simp [Real.pi_pos.ne', ht.ne']
            _ = (2 / Real.pi) * C_in * (2 * Real.sqrt (144 * Real.pi)) * t ^ (3 / 2 : ℝ) := by
                rw [hpow]

private lemma lintegral_single_weight_err_le {Ω_B : Type*} [MeasurableSpace Ω_B]
    {P_B : Measure Ω_B} {β : ℝ} (hβ : 0 < β) {B : ℝ≥0 → Ω_B → ℝ} (hB : IsBrownianReal B P_B)
    (hBm : ∀ s : ℝ≥0, Measurable (B s)) (hBc : ∀ ω, Continuous (B · ω)) :
    ∃ C₂ > 0, ∀ {t : ℝ}, 0 < t → t ≤ 1 →
      (∫⁻ x in Set.Ioi (0 : ℝ), ∫⁻ y in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (reflectedHeatKernel t x x * reflectedHeatKernel t y y) *
            ∫⁻ q : (Ω_B × ℝ) × (Ω_B × ℝ),
              ENNReal.ofReal ((((1 / 2 : ℝ) * t * bridgeMaxDev t x B q.1 *
                Real.exp (-(1 / 2 : ℝ) * t * x + (1 / 2 : ℝ) * t * bridgeMaxDev t x B q.1) +
                {ω : Ω_B × ℝ | x / 2 < bridgeMaxDev t x B ω}.indicator (fun _ ↦ (1 : ℝ)) q.1)) *
                (halfLineInner (reflectedLocalTime t x B q.1)
                  (reflectedLocalTime t y B q.2) / β))
              ∂((reflectedBridgeMeasure P_B).prod (reflectedBridgeMeasure P_B))) ≤
        ENNReal.ofReal (C₂ * t ^ (3 / 2 : ℝ)) := by
  have _ : IsProbabilityMeasure P_B := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  obtain ⟨C4, hC4_pos, hC4⟩ := lintegral_prod_L2_pow_mul_exp_le hB hBm 0 le_rfl 4
  let C_dev : ℝ := (3 / 2 : ℝ) * (1 + 12 * Real.sqrt (8 * Real.pi) * Real.exp 18)
  have hC_dev_pos : 0 < C_dev := by positivity
  let C_L : ℝ := ((1 / (2 * β)) ^ 4 * C4) ^ (1 / 4 : ℝ)
  have hC_L_pos : 0 < C_L := by positivity
  let C_A : ℝ := (2 / Real.pi) * (C_dev ^ (1 / 4 : ℝ) * C_L * Real.sqrt 8) *
    (2 * Real.sqrt (144 * Real.pi))
  let C_B : ℝ := (2 / Real.pi) * ((4 : ℝ) ^ (1 / 4 : ℝ) * C_L * Real.sqrt 8) *
    (Real.sqrt (128 * Real.pi) * Real.sqrt (144 * Real.pi))
  refine ⟨C_A + C_B, by positivity, fun {t} ht ht1 ↦ ?_⟩
  let μ := reflectedBridgeMeasure P_B
  have hL4 (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
      (∫⁻ q : (Ω_B × ℝ) × (Ω_B × ℝ),
          ENNReal.ofReal (halfLineInner (reflectedLocalTime t x B q.1)
            (reflectedLocalTime t y B q.2) / β) ^ (4 : ℝ) ∂(μ.prod μ)) ^ (1 / 4 : ℝ) ≤
        ENNReal.ofReal (C_L * t ^ (3 / 2 : ℝ)) := by
    have hpt (q : (Ω_B × ℝ) × (Ω_B × ℝ)) :
        ENNReal.ofReal (halfLineInner (reflectedLocalTime t x B q.1)
            (reflectedLocalTime t y B q.2) / β) ^ (4 : ℝ) ≤
          ENNReal.ofReal ((1 / (2 * β)) ^ 4) * ENNReal.ofReal
            ((halfLineL2NormSq (reflectedLocalTime t x B q.1) +
                halfLineL2NormSq (reflectedLocalTime t y B q.2)) ^ 4 *
              Real.exp (0 * (halfLineL2NormSq (reflectedLocalTime t x B q.1) +
                halfLineL2NormSq (reflectedLocalTime t y B q.2)))) := by
      rw [ENNReal.ofReal_rpow_of_nonneg
          (div_nonneg (halfLineInner_reflectedLocalTime_nonneg t t x y B q.1 q.2) hβ.le)
          (by norm_num : (0 : ℝ) ≤ 4),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [zero_mul, Real.exp_zero, mul_one, ← mul_pow,
        show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      refine pow_le_pow_left₀
        (div_nonneg (halfLineInner_reflectedLocalTime_nonneg t t x y B q.1 q.2) hβ.le) ?_ 4
      calc halfLineInner (reflectedLocalTime t x B q.1) (reflectedLocalTime t y B q.2) / β
          ≤ ((1 / 2 : ℝ) * (halfLineL2NormSq (reflectedLocalTime t x B q.1) +
              halfLineL2NormSq (reflectedLocalTime t y B q.2))) / β :=
            div_le_div_of_nonneg_right
              (halfLineInner_reflectedLocalTime_le_half_sum t t x y B q.1 q.2) hβ.le
        _ = (1 / (2 * β)) * (halfLineL2NormSq (reflectedLocalTime t x B q.1) +
              halfLineL2NormSq (reflectedLocalTime t y B q.2)) := by ring
    calc (∫⁻ q, ENNReal.ofReal (halfLineInner (reflectedLocalTime t x B q.1)
              (reflectedLocalTime t y B q.2) / β) ^ (4 : ℝ) ∂(μ.prod μ)) ^ (1 / 4 : ℝ)
        ≤ (ENNReal.ofReal ((1 / (2 * β)) ^ 4) *
            ENNReal.ofReal (C4 * t ^ ((3 * (4 : ℕ)) / 2 : ℝ))) ^ (1 / 4 : ℝ) := by
          refine ENNReal.rpow_le_rpow ?_ (by norm_num)
          exact (lintegral_mono hpt).trans (by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            gcongr; exact hC4 ht ht1 hx hy)
      _ = ENNReal.ofReal (C_L * t ^ (3 / 2 : ℝ)) := by
          rw [← ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 4)]
          congr 1
          rw [show (1 / (2 * β)) ^ 4 * (C4 * t ^ ((3 * (4 : ℕ)) / 2 : ℝ)) =
              ((1 / (2 * β)) ^ 4 * C4) * t ^ (6 : ℝ) by norm_num; ring,
            Real.mul_rpow (by positivity) (Real.rpow_nonneg ht.le _),
            ← Real.rpow_mul ht.le]
          norm_num [C_L]
  have hdev4 (x : ℝ) (hx : 0 < x) :
      (∫⁻ ω, ENNReal.ofReal ((1 / 2 : ℝ) * t * bridgeMaxDev t x B ω *
          Real.exp ((1 / 2 : ℝ) * t * bridgeMaxDev t x B ω)) ^ (4 : ℝ) ∂μ) ^ (1 / 4 : ℝ) ≤
        ENNReal.ofReal (C_dev ^ (1 / 4 : ℝ) * t ^ (3 / 2 : ℝ)) := by
    have hpt (ω : Ω_B × ℝ) :
        ENNReal.ofReal ((1 / 2 : ℝ) * t * bridgeMaxDev t x B ω *
            Real.exp ((1 / 2 : ℝ) * t * bridgeMaxDev t x B ω)) ^ (4 : ℝ) ≤
          ENNReal.ofReal ((3 / 2 : ℝ) * t ^ (6 : ℝ)) *
            ENNReal.ofReal (Real.exp (3 * (Real.sqrt t)⁻¹ * bridgeMaxDev t x B ω)) := by
      have hM := bridgeMaxDev_nonneg ht.le x B ω
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0 : ℝ) ≤ 4),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_pow, mul_pow, mul_pow,
        ← Real.exp_nat_mul]
      have hpow4 : (bridgeMaxDev t x B ω / Real.sqrt t) ^ 4 ≤
          24 * Real.exp ((Real.sqrt t)⁻¹ * bridgeMaxDev t x B ω) := by
        have h := Real.pow_div_factorial_le_exp ((Real.sqrt t)⁻¹ * bridgeMaxDev t x B ω)
          (by positivity) 4
        have h24 : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
        rw [h24, div_le_iff₀ (by norm_num : (0 : ℝ) < 24)] at h
        rw [div_eq_inv_mul]
        linarith
      have hM4 : bridgeMaxDev t x B ω ^ 4 ≤
          24 * t ^ 2 * Real.exp ((Real.sqrt t)⁻¹ * bridgeMaxDev t x B ω) := by
        have hsq : (Real.sqrt t) ^ 4 = t ^ 2 := by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt ht.le]
        have h1 := mul_le_mul_of_nonneg_left hpow4 (pow_nonneg (Real.sqrt_nonneg t) 4)
        rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero 4 (Real.sqrt_pos.mpr ht).ne'), hsq] at h1
        linarith
      have hexp2 : Real.exp ((4 : ℕ) * ((1 / 2 : ℝ) * t * bridgeMaxDev t x B ω)) ≤
          Real.exp (2 * (Real.sqrt t)⁻¹ * bridgeMaxDev t x B ω) := by
        refine Real.exp_le_exp.mpr ?_
        have htsq : t ≤ (Real.sqrt t)⁻¹ := by
          rw [le_inv_comm₀ ht (Real.sqrt_pos.mpr ht)]
          have : Real.sqrt t ≤ 1 := Real.sqrt_le_one.mpr ht1
          have : 1 ≤ t⁻¹ := (one_le_inv₀ ht).mpr ht1
          linarith
        push_cast; nlinarith
      have hcomb : bridgeMaxDev t x B ω ^ 4 *
            Real.exp ((4 : ℕ) * ((1 / 2 : ℝ) * t * bridgeMaxDev t x B ω)) ≤
          24 * t ^ 2 * Real.exp (3 * (Real.sqrt t)⁻¹ * bridgeMaxDev t x B ω) := by
        calc bridgeMaxDev t x B ω ^ 4 *
                Real.exp ((4 : ℕ) * ((1 / 2 : ℝ) * t * bridgeMaxDev t x B ω))
            ≤ (24 * t ^ 2 * Real.exp ((Real.sqrt t)⁻¹ * bridgeMaxDev t x B ω)) *
                Real.exp (2 * (Real.sqrt t)⁻¹ * bridgeMaxDev t x B ω) :=
              mul_le_mul hM4 hexp2 (Real.exp_pos _).le (by positivity)
          _ = 24 * t ^ 2 * Real.exp (3 * (Real.sqrt t)⁻¹ * bridgeMaxDev t x B ω) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      have h6 : (t : ℝ) ^ (6 : ℝ) = t ^ 4 * t ^ 2 := by
        rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      rw [h6]
      calc (1 / 2 : ℝ) ^ 4 * t ^ 4 * bridgeMaxDev t x B ω ^ 4 *
              Real.exp ((4 : ℕ) * ((1 / 2 : ℝ) * t * bridgeMaxDev t x B ω))
          = (1 / 16 : ℝ) * t ^ 4 * (bridgeMaxDev t x B ω ^ 4 *
              Real.exp ((4 : ℕ) * ((1 / 2 : ℝ) * t * bridgeMaxDev t x B ω))) := by ring
        _ ≤ (1 / 16 : ℝ) * t ^ 4 *
              (24 * t ^ 2 * Real.exp (3 * (Real.sqrt t)⁻¹ * bridgeMaxDev t x B ω)) := by
            gcongr
        _ = (3 / 2 : ℝ) * (t ^ 4 * t ^ 2) *
              Real.exp (3 * (Real.sqrt t)⁻¹ * bridgeMaxDev t x B ω) := by ring
    have hexp_int :
        (∫⁻ ω, ENNReal.ofReal (Real.exp (3 * (Real.sqrt t)⁻¹ * bridgeMaxDev t x B ω)) ∂μ) ≤
          ENNReal.ofReal (1 + 12 * Real.sqrt (8 * Real.pi) * Real.exp 18) := by
      have h := lintegral_exp_bridgeMaxDev_le hB hBm hBc
        (mul_pos three_pos (inv_pos.mpr (Real.sqrt_pos.mpr ht))) ht hx
      refine h.trans_eq ?_
      congr 1
      have hsq1 : Real.sqrt (8 * Real.pi * t) = Real.sqrt (8 * Real.pi) * Real.sqrt t :=
        Real.sqrt_mul (by positivity) t
      have hsq2 : (3 * (Real.sqrt t)⁻¹) ^ 2 * t = 9 := by
        rw [mul_pow, inv_pow, Real.sq_sqrt ht.le]; field_simp [ht.ne']; norm_num
      rw [hsq1, show 2 * (3 * (Real.sqrt t)⁻¹) ^ 2 * t =
        2 * ((3 * (Real.sqrt t)⁻¹) ^ 2 * t) by ring, hsq2]
      field_simp [(Real.sqrt_pos.mpr ht).ne']
      ring
    calc (∫⁻ ω, ENNReal.ofReal ((1 / 2 : ℝ) * t * bridgeMaxDev t x B ω *
            Real.exp ((1 / 2 : ℝ) * t * bridgeMaxDev t x B ω)) ^ (4 : ℝ) ∂μ) ^ (1 / 4 : ℝ)
        ≤ (ENNReal.ofReal ((3 / 2 : ℝ) * t ^ (6 : ℝ)) *
            ENNReal.ofReal (1 + 12 * Real.sqrt (8 * Real.pi) * Real.exp 18)) ^ (1 / 4 : ℝ) := by
          refine ENNReal.rpow_le_rpow ?_ (by norm_num)
          exact (lintegral_mono hpt).trans (by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; gcongr)
      _ = ENNReal.ofReal (C_dev ^ (1 / 4 : ℝ) * t ^ (3 / 2 : ℝ)) := by
          rw [← ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 4)]
          congr 1
          rw [show (3 / 2 : ℝ) * t ^ (6 : ℝ) *
                (1 + 12 * Real.sqrt (8 * Real.pi) * Real.exp 18) =
              C_dev * t ^ (6 : ℝ) by dsimp only [C_dev]; ring,
            Real.mul_rpow hC_dev_pos.le (Real.rpow_nonneg ht.le _), ← Real.rpow_mul ht.le]
          norm_num
  have hinner_bd (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
      (∫⁻ q : (Ω_B × ℝ) × (Ω_B × ℝ),
          ENNReal.ofReal ((((1 / 2 : ℝ) * t * bridgeMaxDev t x B q.1 *
            Real.exp (-(1 / 2 : ℝ) * t * x + (1 / 2 : ℝ) * t * bridgeMaxDev t x B q.1) +
            {ω : Ω_B × ℝ | x / 2 < bridgeMaxDev t x B ω}.indicator
              (fun _ ↦ (1 : ℝ)) q.1)) *
            (halfLineInner (reflectedLocalTime t x B q.1)
              (reflectedLocalTime t y B q.2) / β)) ∂(μ.prod μ)) ≤
        ENNReal.ofReal (C_dev ^ (1 / 4 : ℝ) * C_L * Real.sqrt 8 * t ^ (3 : ℝ) *
          Real.exp (-(1 / 2 : ℝ) * t * x) * Real.exp (-((x - y) ^ 2 / (144 * t)))) +
        ENNReal.ofReal ((4 : ℝ) ^ (1 / 4 : ℝ) * C_L * Real.sqrt 8 * t ^ (3 / 2 : ℝ) *
          Real.exp (-(x ^ 2 / (128 * t))) * Real.exp (-((x - y) ^ 2 / (144 * t)))) := by
    let S : Set ((Ω_B × ℝ) × (Ω_B × ℝ)) :=
      {q | |x - y| ≤ bridgeMaxDev t x B q.1 + bridgeMaxDev t y B q.2}
    have hS_m : MeasurableSet S := measurableSet_le measurable_const
      (((measurable_bridgeMaxDev hBm ht x).comp measurable_fst).add
        ((measurable_bridgeMaxDev hBm ht y).comp measurable_snd))
    let gL : (Ω_B × ℝ) × (Ω_B × ℝ) → ℝ≥0∞ := fun q ↦ ENNReal.ofReal
      (halfLineInner (reflectedLocalTime t x B q.1) (reflectedLocalTime t y B q.2) / β)
    have hgL_m : Measurable gL := ENNReal.measurable_ofReal.comp
      ((measurable_halfLineInner_reflectedLocalTime_prod_at hBm t t x y).div_const β)
    let hS : (Ω_B × ℝ) × (Ω_B × ℝ) → ℝ≥0∞ := S.indicator (fun _ ↦ (1 : ℝ≥0∞))
    have hhS_m : Measurable hS := measurable_const.indicator hS_m
    have hhS2 : (∫⁻ q, hS q ^ (2 : ℝ) ∂(μ.prod μ)) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal (Real.sqrt 8 * Real.exp (-((x - y) ^ 2 / (144 * t)))) := by
      have hrew (q : (Ω_B × ℝ) × (Ω_B × ℝ)) :
          hS q ^ (2 : ℝ) = S.indicator (fun _ ↦ (1 : ℝ≥0∞)) q := by
        dsimp only [hS]; by_cases hq : q ∈ S <;> simp [hq]
      simp_rw [hrew, lintegral_indicator_const hS_m, one_mul]
      calc ((μ.prod μ) S) ^ (1 / 2 : ℝ)
          ≤ ENNReal.ofReal (8 * Real.exp (-((x - y) ^ 2 / (72 * t)))) ^ (1 / 2 : ℝ) :=
            ENNReal.rpow_le_rpow (overlap_measure_le hB hBm hBc ht hx hy) (by norm_num)
        _ = ENNReal.ofReal (Real.sqrt 8 * Real.exp (-((x - y) ^ 2 / (144 * t)))) := by
            rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
            congr 1
            rw [Real.mul_rpow (by norm_num) (Real.exp_pos _).le, ← Real.sqrt_eq_rpow,
              ← Real.exp_mul]
            congr 2; ring
    let fA : (Ω_B × ℝ) × (Ω_B × ℝ) → ℝ≥0∞ := fun q ↦ ENNReal.ofReal
      ((1 / 2 : ℝ) * t * bridgeMaxDev t x B q.1 *
        Real.exp ((1 / 2 : ℝ) * t * bridgeMaxDev t x B q.1))
    have hfA_m : Measurable fA := ENNReal.measurable_ofReal.comp
      ((measurable_const.mul ((measurable_bridgeMaxDev hBm ht x).comp measurable_fst)).mul
        (Real.measurable_exp.comp
          (measurable_const.mul ((measurable_bridgeMaxDev hBm ht x).comp measurable_fst))))
    let T : Set (Ω_B × ℝ) := {ω | x / 2 < bridgeMaxDev t x B ω}
    have hT_m : MeasurableSet T :=
      measurableSet_lt measurable_const (measurable_bridgeMaxDev hBm ht x)
    let fB : (Ω_B × ℝ) × (Ω_B × ℝ) → ℝ≥0∞ := fun q ↦ T.indicator (fun _ ↦ (1 : ℝ≥0∞)) q.1
    have hfB_m : Measurable fB := (measurable_const.indicator hT_m).comp measurable_fst
    have hpt (q : (Ω_B × ℝ) × (Ω_B × ℝ)) :
        ENNReal.ofReal ((((1 / 2 : ℝ) * t * bridgeMaxDev t x B q.1 *
          Real.exp (-(1 / 2 : ℝ) * t * x + (1 / 2 : ℝ) * t * bridgeMaxDev t x B q.1) +
          T.indicator (fun _ ↦ (1 : ℝ)) q.1)) *
          (halfLineInner (reflectedLocalTime t x B q.1)
            (reflectedLocalTime t y B q.2) / β)) ≤
          ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * t * x)) * (fA q * gL q * hS q) +
            fB q * gL q * hS q := by
      by_cases h0 : halfLineInner (reflectedLocalTime t x B q.1) (reflectedLocalTime t y B q.2) = 0
      · simp [h0]
      · have hqS : q ∈ S := halfLineInner_ne_zero_imp_le_add_bridgeMaxDev ht h0
        simp only [hS, Set.indicator_of_mem hqS, mul_one]
        have hM := bridgeMaxDev_nonneg ht.le x B q.1
        have hW := div_nonneg (halfLineInner_reflectedLocalTime_nonneg t t x y B q.1 q.2) hβ.le
        have h1 : 0 ≤ (1 / 2 : ℝ) * t * bridgeMaxDev t x B q.1 *
            Real.exp (-(1 / 2 : ℝ) * t * x + (1 / 2 : ℝ) * t * bridgeMaxDev t x B q.1) := by
          positivity
        have h2 : 0 ≤ T.indicator (fun _ ↦ (1 : ℝ)) q.1 :=
          Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
        rw [add_mul, ENNReal.ofReal_add (mul_nonneg h1 hW) (mul_nonneg h2 hW)]
        refine add_le_add ?_ ?_
        · dsimp only [fA, gL]
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (Real.exp_pos _).le]
          refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
          rw [Real.exp_add]; ring
        · dsimp only [fB, gL]
          by_cases hqT : q.1 ∈ T <;> simp [hqT]
    have hA_bd : ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * t * x)) *
        (∫⁻ q, fA q * gL q * hS q ∂(μ.prod μ)) ≤
        ENNReal.ofReal (C_dev ^ (1 / 4 : ℝ) * C_L * Real.sqrt 8 * t ^ (3 : ℝ) *
          Real.exp (-(1 / 2 : ℝ) * t * x) * Real.exp (-((x - y) ^ 2 / (144 * t)))) := by
      have hfA4 : (∫⁻ q, fA q ^ (4 : ℝ) ∂(μ.prod μ)) ^ (1 / 4 : ℝ) ≤
          ENNReal.ofReal (C_dev ^ (1 / 4 : ℝ) * t ^ (3 / 2 : ℝ)) := by
        rw [lintegral_prod _ (hfA_m.pow_const (4 : ℝ)).aemeasurable]
        dsimp only [fA]
        simp_rw [lintegral_const, measure_univ, mul_one]
        exact hdev4 x hx
      calc ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * t * x)) *
              (∫⁻ q, fA q * gL q * hS q ∂(μ.prod μ))
          ≤ ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * t * x)) *
              ((∫⁻ q, fA q ^ (4 : ℝ) ∂(μ.prod μ)) ^ (1 / 4 : ℝ) *
               (∫⁻ q, gL q ^ (4 : ℝ) ∂(μ.prod μ)) ^ (1 / 4 : ℝ) *
               (∫⁻ q, hS q ^ (2 : ℝ) ∂(μ.prod μ)) ^ (1 / 2 : ℝ)) := by
            gcongr
            exact lintegral_cs_twice _ hfA_m.aemeasurable hgL_m.aemeasurable hhS_m.aemeasurable
        _ ≤ ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * t * x)) *
              (ENNReal.ofReal (C_dev ^ (1 / 4 : ℝ) * t ^ (3 / 2 : ℝ)) *
               ENNReal.ofReal (C_L * t ^ (3 / 2 : ℝ)) *
               ENNReal.ofReal (Real.sqrt 8 * Real.exp (-((x - y) ^ 2 / (144 * t))))) := by
            gcongr; exact hL4 x y hx hy
        _ = ENNReal.ofReal (C_dev ^ (1 / 4 : ℝ) * C_L * Real.sqrt 8 * t ^ (3 : ℝ) *
              Real.exp (-(1 / 2 : ℝ) * t * x) * Real.exp (-((x - y) ^ 2 / (144 * t)))) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (Real.exp_pos _).le]
            congr 1
            have h3 : t ^ (3 / 2 : ℝ) * t ^ (3 / 2 : ℝ) = t ^ (3 : ℝ) := by
              rw [← Real.rpow_add ht]; norm_num
            rw [← h3]; ring
    have hB_bd : (∫⁻ q, fB q * gL q * hS q ∂(μ.prod μ)) ≤
        ENNReal.ofReal ((4 : ℝ) ^ (1 / 4 : ℝ) * C_L * Real.sqrt 8 * t ^ (3 / 2 : ℝ) *
          Real.exp (-(x ^ 2 / (128 * t))) * Real.exp (-((x - y) ^ 2 / (144 * t)))) := by
      have hfB4 : (∫⁻ q, fB q ^ (4 : ℝ) ∂(μ.prod μ)) ^ (1 / 4 : ℝ) ≤
          ENNReal.ofReal ((4 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-(x ^ 2 / (128 * t)))) := by
        have hrew (q : (Ω_B × ℝ) × (Ω_B × ℝ)) :
            fB q ^ (4 : ℝ) = T.indicator (fun _ ↦ (1 : ℝ≥0∞)) q.1 := by
          dsimp only [fB]; by_cases hq : q.1 ∈ T <;> simp [hq]
        have hint : (∫⁻ q, fB q ^ (4 : ℝ) ∂(μ.prod μ)) = μ T := by
          simp_rw [hrew]
          rw [lintegral_prod (fun q : (Ω_B × ℝ) × (Ω_B × ℝ) ↦
            T.indicator (fun _ ↦ (1 : ℝ≥0∞)) q.1)
            ((measurable_const.indicator hT_m).comp measurable_fst).aemeasurable]
          simp_rw [lintegral_const, measure_univ, mul_one]
          rw [lintegral_indicator_const hT_m, one_mul]
        rw [hint]
        calc (μ T) ^ (1 / 4 : ℝ)
            ≤ ENNReal.ofReal (4 * Real.exp (-((x / 2) ^ 2 / (8 * t)))) ^ (1 / 4 : ℝ) :=
              ENNReal.rpow_le_rpow (bridgeMaxDev_tail hB hBm hBc ht hx (half_pos hx)) (by norm_num)
          _ = ENNReal.ofReal ((4 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-(x ^ 2 / (128 * t)))) := by
              rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 4)]
              congr 1
              rw [Real.mul_rpow (by norm_num) (Real.exp_pos _).le, ← Real.exp_mul]
              congr 2; ring
      calc (∫⁻ q, fB q * gL q * hS q ∂(μ.prod μ))
          ≤ (∫⁻ q, fB q ^ (4 : ℝ) ∂(μ.prod μ)) ^ (1 / 4 : ℝ) *
              (∫⁻ q, gL q ^ (4 : ℝ) ∂(μ.prod μ)) ^ (1 / 4 : ℝ) *
              (∫⁻ q, hS q ^ (2 : ℝ) ∂(μ.prod μ)) ^ (1 / 2 : ℝ) :=
            lintegral_cs_twice _ hfB_m.aemeasurable hgL_m.aemeasurable hhS_m.aemeasurable
        _ ≤ ENNReal.ofReal ((4 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-(x ^ 2 / (128 * t)))) *
              ENNReal.ofReal (C_L * t ^ (3 / 2 : ℝ)) *
              ENNReal.ofReal (Real.sqrt 8 * Real.exp (-((x - y) ^ 2 / (144 * t)))) := by
            gcongr; exact hL4 x y hx hy
        _ = ENNReal.ofReal ((4 : ℝ) ^ (1 / 4 : ℝ) * C_L * Real.sqrt 8 * t ^ (3 / 2 : ℝ) *
              Real.exp (-(x ^ 2 / (128 * t))) * Real.exp (-((x - y) ^ 2 / (144 * t)))) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
    calc (∫⁻ q, ENNReal.ofReal ((((1 / 2 : ℝ) * t * bridgeMaxDev t x B q.1 *
            Real.exp (-(1 / 2 : ℝ) * t * x + (1 / 2 : ℝ) * t * bridgeMaxDev t x B q.1) +
            T.indicator (fun _ ↦ (1 : ℝ)) q.1)) *
            (halfLineInner (reflectedLocalTime t x B q.1)
              (reflectedLocalTime t y B q.2) / β)) ∂(μ.prod μ))
        ≤ ∫⁻ q, (ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * t * x)) * (fA q * gL q * hS q) +
            fB q * gL q * hS q) ∂(μ.prod μ) := lintegral_mono hpt
      _ = ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * t * x)) *
            (∫⁻ q, fA q * gL q * hS q ∂(μ.prod μ)) +
            ∫⁻ q, fB q * gL q * hS q ∂(μ.prod μ) := by
          have hm1 : Measurable (fun q ↦
              ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * t * x)) * (fA q * gL q * hS q)) :=
            measurable_const.mul ((hfA_m.mul hgL_m).mul hhS_m)
          rw [lintegral_add_left hm1,
            lintegral_const_mul' (ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * t * x)))
              (fun q ↦ fA q * gL q * hS q) ENNReal.ofReal_ne_top]
      _ ≤ _ := add_le_add hA_bd hB_bd
  have hk_bd (x y : ℝ) : reflectedHeatKernel t x x * reflectedHeatKernel t y y ≤
    2 / (Real.pi * t) := by
    calc reflectedHeatKernel t x x * reflectedHeatKernel t y y
        ≤ (2 / Real.sqrt (2 * Real.pi * t)) * (2 / Real.sqrt (2 * Real.pi * t)) :=
          mul_le_mul (reflectedHeatKernel_le ht x x) (reflectedHeatKernel_le ht y y)
            (reflectedHeatKernel_nonneg t y y) (by positivity)
      _ = 4 / (Real.sqrt (2 * Real.pi * t)) ^ 2 := by ring
      _ = 2 / (Real.pi * t) := by
          rw [Real.sq_sqrt (by positivity)]; field_simp [Real.pi_pos.ne', ht.ne']; ring
  let FA (x y : ℝ) : ℝ≥0∞ :=
    ENNReal.ofReal ((2 / (Real.pi * t)) * (C_dev ^ (1 / 4 : ℝ) * C_L * Real.sqrt 8 * t ^ (3 : ℝ))) *
      ENNReal.ofReal (Real.exp (-((1 / 2 : ℝ) * t) * x) * Real.exp (-(1 / (144 * t)) * (x - y) ^ 2))
  let FB (x y : ℝ) : ℝ≥0∞ :=
    ENNReal.ofReal ((2 / (Real.pi * t)) *
        ((4 : ℝ) ^ (1 / 4 : ℝ) * C_L * Real.sqrt 8 * t ^ (3 / 2 : ℝ))) *
      ENNReal.ofReal (Real.exp (-(1 / (128 * t)) * x ^ 2) * Real.exp (-(1 / (144 * t)) * (x -
        y) ^ 2))
  have hFA_m : Measurable (Function.uncurry FA) :=
    measurable_const.mul (ENNReal.measurable_ofReal.comp
      ((Real.measurable_exp.comp (measurable_const.mul measurable_fst)).mul
        (Real.measurable_exp.comp
          (measurable_const.mul ((measurable_fst.sub measurable_snd).pow_const 2)))))
  have htermA : (∫⁻ x in Set.Ioi (0 : ℝ), ∫⁻ y in Set.Ioi (0 : ℝ), FA x y) ≤
      ENNReal.ofReal (C_A * t ^ (3 / 2 : ℝ)) := by
    simp_rw [FA, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc ENNReal.ofReal ((2 / (Real.pi * t)) *
              (C_dev ^ (1 / 4 : ℝ) * C_L * Real.sqrt 8 * t ^ (3 : ℝ))) *
            (∫⁻ x in Set.Ioi (0 : ℝ), ∫⁻ y in Set.Ioi (0 : ℝ),
              ENNReal.ofReal (Real.exp (-((1 / 2 : ℝ) * t) * x) *
                Real.exp (-(1 / (144 * t)) * (x - y) ^ 2)))
        ≤ ENNReal.ofReal ((2 / (Real.pi * t)) *
              (C_dev ^ (1 / 4 : ℝ) * C_L * Real.sqrt 8 * t ^ (3 : ℝ))) *
            ENNReal.ofReal (((1 / 2 : ℝ) * t)⁻¹ * Real.sqrt (Real.pi / (1 / (144 * t)))) := by
          gcongr; exact lintegral_Ioi_Ioi_exp_neg_mul_exp_sub_sq (by positivity) (by positivity)
      _ = ENNReal.ofReal (C_A * t ^ (3 / 2 : ℝ)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hsq : Real.sqrt (Real.pi / (1 / (144 * t))) =
              Real.sqrt (144 * Real.pi) * Real.sqrt t := by
            rw [show Real.pi / (1 / (144 * t)) = (144 * Real.pi) * t by field_simp,
              Real.sqrt_mul (by positivity)]
          rw [hsq, Real.sqrt_eq_rpow t]
          have hpow : t ^ (3 : ℝ) * t ^ (1 / 2 : ℝ) * (t⁻¹ * t⁻¹) = t ^ (3 / 2 : ℝ) := by
            rw [← Real.rpow_add ht, ← Real.rpow_neg_one t, ← Real.rpow_add ht, ← Real.rpow_add ht]
            congr 1; norm_num
          dsimp only [C_A]
          calc 2 / (Real.pi * t) * (C_dev ^ (1 / 4 : ℝ) * C_L * Real.sqrt 8 * t ^ (3 : ℝ)) *
                (((1 / 2 : ℝ) * t)⁻¹ * (Real.sqrt (144 * Real.pi) * t ^ (1 / 2 : ℝ)))
              = (2 / Real.pi) * (C_dev ^ (1 / 4 : ℝ) * C_L * Real.sqrt 8) *
                  (2 * Real.sqrt (144 * Real.pi)) *
                  (t ^ (3 : ℝ) * t ^ (1 / 2 : ℝ) * (t⁻¹ * t⁻¹)) := by
                field_simp [Real.pi_pos.ne', ht.ne']
            _ = _ := by rw [hpow]
  have htermB : (∫⁻ x in Set.Ioi (0 : ℝ), ∫⁻ y in Set.Ioi (0 : ℝ), FB x y) ≤
      ENNReal.ofReal (C_B * t ^ (3 / 2 : ℝ)) := by
    simp_rw [FB, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc ENNReal.ofReal ((2 / (Real.pi * t)) * ((4 : ℝ) ^ (1 / 4 : ℝ) * C_L * Real.sqrt 8 *
              t ^ (3 / 2 : ℝ))) *
            (∫⁻ x in Set.Ioi (0 : ℝ), ∫⁻ y in Set.Ioi (0 : ℝ),
              ENNReal.ofReal (Real.exp (-(1 / (128 * t)) * x ^ 2) *
                Real.exp (-(1 / (144 * t)) * (x - y) ^ 2)))
        ≤ ENNReal.ofReal ((2 / (Real.pi * t)) * ((4 : ℝ) ^ (1 / 4 : ℝ) * C_L * Real.sqrt 8 *
              t ^ (3 / 2 : ℝ))) *
            ENNReal.ofReal (Real.sqrt (Real.pi / (1 / (128 * t))) *
              Real.sqrt (Real.pi / (1 / (144 * t)))) := by
          gcongr; exact lintegral_Ioi_Ioi_exp_sq_exp_sub_sq (by positivity) (by positivity)
      _ = ENNReal.ofReal (C_B * t ^ (3 / 2 : ℝ)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hsq1 : Real.sqrt (Real.pi / (1 / (128 * t))) =
              Real.sqrt (128 * Real.pi) * Real.sqrt t := by
            rw [show Real.pi / (1 / (128 * t)) = (128 * Real.pi) * t by field_simp,
              Real.sqrt_mul (by positivity)]
          have hsq2 : Real.sqrt (Real.pi / (1 / (144 * t))) =
              Real.sqrt (144 * Real.pi) * Real.sqrt t := by
            rw [show Real.pi / (1 / (144 * t)) = (144 * Real.pi) * t by field_simp,
              Real.sqrt_mul (by positivity)]
          rw [hsq1, hsq2]
          have hsqt : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht.le
          dsimp only [C_B]
          calc 2 / (Real.pi * t) * ((4 : ℝ) ^ (1 / 4 : ℝ) * C_L * Real.sqrt 8 * t ^ (3 / 2 : ℝ)) *
                (Real.sqrt (128 * Real.pi) * Real.sqrt t *
                  (Real.sqrt (144 * Real.pi) * Real.sqrt t))
              = (2 / Real.pi) * ((4 : ℝ) ^ (1 / 4 : ℝ) * C_L * Real.sqrt 8) *
                  (Real.sqrt (128 * Real.pi) * Real.sqrt (144 * Real.pi)) *
                  t ^ (3 / 2 : ℝ) * ((Real.sqrt t * Real.sqrt t) / t) := by
                field_simp [Real.pi_pos.ne', ht.ne']
            _ = _ := by rw [hsqt, div_self ht.ne', mul_one]
  calc (∫⁻ x in Set.Ioi (0 : ℝ), ∫⁻ y in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (reflectedHeatKernel t x x * reflectedHeatKernel t y y) *
            ∫⁻ q, ENNReal.ofReal ((((1 / 2 : ℝ) * t * bridgeMaxDev t x B q.1 *
              Real.exp (-(1 / 2 : ℝ) * t * x + (1 / 2 : ℝ) * t * bridgeMaxDev t x B q.1) +
              {ω : Ω_B × ℝ | x / 2 < bridgeMaxDev t x B ω}.indicator (fun _ ↦ (1 : ℝ)) q.1)) *
              (halfLineInner (reflectedLocalTime t x B q.1)
                (reflectedLocalTime t y B q.2) / β)) ∂(μ.prod μ))
      ≤ ∫⁻ x in Set.Ioi (0 : ℝ), ∫⁻ y in Set.Ioi (0 : ℝ), (FA x y + FB x y) := by
        refine setLIntegral_mono' measurableSet_Ioi fun x hx ↦
          setLIntegral_mono' measurableSet_Ioi fun y hy ↦ ?_
        calc ENNReal.ofReal (reflectedHeatKernel t x x * reflectedHeatKernel t y y) * _
            ≤ ENNReal.ofReal (2 / (Real.pi * t)) *
                (ENNReal.ofReal (C_dev ^ (1 / 4 : ℝ) * C_L * Real.sqrt 8 * t ^ (3 : ℝ) *
                  Real.exp (-(1 / 2 : ℝ) * t * x) * Real.exp (-((x - y) ^ 2 / (144 * t)))) +
                ENNReal.ofReal ((4 : ℝ) ^ (1 / 4 : ℝ) * C_L * Real.sqrt 8 * t ^ (3 / 2 : ℝ) *
                  Real.exp (-(x ^ 2 / (128 * t))) * Real.exp (-((x - y) ^ 2 / (144 * t))))) :=
              mul_le_mul' (ENNReal.ofReal_le_ofReal (hk_bd x y)) (hinner_bd x y hx hy)
          _ = FA x y + FB x y := by
              rw [mul_add]
              congr 1 <;>
                · dsimp only [FA, FB]
                  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
                  congr 1; ring_nf
    _ = (∫⁻ x in Set.Ioi (0 : ℝ), ∫⁻ y in Set.Ioi (0 : ℝ), FA x y) +
          ∫⁻ x in Set.Ioi (0 : ℝ), ∫⁻ y in Set.Ioi (0 : ℝ), FB x y := by
        have hy (x : ℝ) : (∫⁻ y in Set.Ioi (0 : ℝ), (FA x y + FB x y)) =
            (∫⁻ y in Set.Ioi (0 : ℝ), FA x y) + ∫⁻ y in Set.Ioi (0 : ℝ), FB x y :=
          lintegral_add_left (hFA_m.comp (measurable_const.prodMk measurable_id)) _
        simp_rw [hy]
        exact lintegral_add_left hFA_m.lintegral_prod_right' _
    _ ≤ ENNReal.ofReal (C_A * t ^ (3 / 2 : ℝ)) + ENNReal.ofReal (C_B * t ^ (3 / 2 : ℝ)) :=
        add_le_add htermA htermB
    _ = ENNReal.ofReal ((C_A + C_B) * t ^ (3 / 2 : ℝ)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_mul]

/-- **Uniform `O(t^(3/2))` Variance Linearization and Weight-Freezing Bound**: for `β > 0` and a
standard Brownian motion `B` with measurable marginals and continuous paths, there exists `C > 0`
such that for all `t ∈ (0, 1]`, both `dirichletVarianceENNReal` and
`dirichletVarianceMainTermENNReal` are finite and their difference is at most `C * t ^ (3 / 2)`. -/
theorem exists_abs_dirichletVariance_sub_mainTerm_le {Ω_B : Type*} [MeasurableSpace Ω_B]
    {P_B : Measure Ω_B} {β : ℝ} (hβ : 0 < β) {B : ℝ≥0 → Ω_B → ℝ} (hB : IsBrownianReal B P_B)
    (hBm : ∀ s : ℝ≥0, Measurable (B s)) (hBc : ∀ ω, Continuous (B · ω)) :
    ∃ C > 0, ∀ {t : ℝ}, 0 < t → t ≤ 1 →
      dirichletVarianceENNReal β B P_B t < ⊤ ∧
      dirichletVarianceMainTermENNReal β B P_B t < ⊤ ∧
      |(dirichletVarianceENNReal β B P_B t).toReal - dirichletVarianceMainTerm β B P_B t| ≤
        C * t ^ (3 / 2 : ℝ) := by
  have _ : IsProbabilityMeasure P_B := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_linearization_error_bound hβ hB hBm hBc
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := lintegral_single_weight_err_le hβ hB hBm hBc
  refine ⟨C₁ + 2 * C₂, by positivity, fun {t} ht ht1 ↦ ?_⟩
  let μ := reflectedBridgeMeasure P_B
  have hV_lt : dirichletVarianceENNReal β B P_B t < ⊤ :=
    dirichletVarianceENNReal_lt_top hβ hB hBm hBc ht ht1
  obtain ⟨hM_le_V, hV_le_M⟩ := hC₁ ht ht1
  have hM_lt : dirichletVarianceMidENNReal β B P_B t < ⊤ := hM_le_V.trans_lt hV_lt
  let err1 (x : ℝ) (ω : Ω_B × ℝ) : ℝ :=
    (1 / 2 : ℝ) * t * bridgeMaxDev t x B ω *
      Real.exp (-(1 / 2 : ℝ) * t * x + (1 / 2 : ℝ) * t * bridgeMaxDev t x B ω) +
    {ω' : Ω_B × ℝ | x / 2 < bridgeMaxDev t x B ω'}.indicator (fun _ ↦ (1 : ℝ)) ω
  have herr1_nn (x : ℝ) (ω : Ω_B × ℝ) : 0 ≤ err1 x ω :=
    add_nonneg (mul_nonneg (mul_nonneg (by positivity) (bridgeMaxDev_nonneg ht.le x B ω))
      (Real.exp_pos _).le) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  have hM_joint : Measurable (fun r : ℝ × (Ω_B × ℝ) ↦ bridgeMaxDev t r.1 B r.2) :=
    measurable_bridgeMaxDev_joint hBm ht
  have herr_joint : Measurable (fun r : ℝ × (Ω_B × ℝ) ↦ err1 r.1 r.2) := by
    have h1 : Measurable (fun r : ℝ × (Ω_B × ℝ) ↦
        (1 / 2 : ℝ) * t * bridgeMaxDev t r.1 B r.2 *
          Real.exp (-(1 / 2 : ℝ) * t * r.1 + (1 / 2 : ℝ) * t * bridgeMaxDev t r.1 B r.2)) :=
      (measurable_const.mul hM_joint).mul (Real.measurable_exp.comp
        ((measurable_const.mul measurable_fst).add (measurable_const.mul hM_joint)))
    have h2 : Measurable (fun r : ℝ × (Ω_B × ℝ) ↦
        {ω' : Ω_B × ℝ | r.1 / 2 < bridgeMaxDev t r.1 B ω'}.indicator (fun _ ↦ (1 : ℝ)) r.2) := by
      have heq : (fun r : ℝ × (Ω_B × ℝ) ↦
          {ω' : Ω_B × ℝ | r.1 / 2 < bridgeMaxDev t r.1 B ω'}.indicator (fun _ ↦ (1 : ℝ)) r.2) =
          {r : ℝ × (Ω_B × ℝ) | r.1 / 2 < bridgeMaxDev t r.1 B r.2}.indicator (fun _ ↦ 1) := by
        ext ⟨z, ω⟩; by_cases h : z / 2 < bridgeMaxDev t z B ω <;> simp [h]
      rw [heq]
      exact measurable_const.indicator
        (measurableSet_lt (measurable_fst.div_const 2) hM_joint)
    exact h1.add h2
  have hk_meas : Measurable (fun p : ℝ × ℝ ↦
      ENNReal.ofReal (reflectedHeatKernel t p.1 p.1 * reflectedHeatKernel t p.2 p.2)) :=
    ENNReal.measurable_ofReal.comp
      ((measurable_uncurry_reflectedHeatKernel.comp
          (measurable_const.prodMk (measurable_fst.prodMk measurable_fst))).mul
        (measurable_uncurry_reflectedHeatKernel.comp
          (measurable_const.prodMk (measurable_snd.prodMk measurable_snd))))
  have hm_Ew : Measurable (fun p : ℝ × ℝ ↦
      ENNReal.ofReal (reflectedHeatKernel t p.1 p.1 * reflectedHeatKernel t p.2 p.2) *
        ∫⁻ q : (Ω_B × ℝ) × (Ω_B × ℝ),
          ENNReal.ofReal (err1 p.1 q.1 *
            (halfLineInner (reflectedLocalTime t p.1 B q.1)
              (reflectedLocalTime t p.2 B q.2) / β)) ∂(μ.prod μ)) :=
    hk_meas.mul (ENNReal.measurable_ofReal.comp
      ((herr_joint.comp ((measurable_fst.comp measurable_fst).prodMk
          (measurable_fst.comp measurable_snd))).mul
        ((measurable_halfLineInner_reflectedLocalTime_prod hBm t t).div_const
          β))).lintegral_prod_right'
  have hae_diff (x : ℝ) (hx : 0 < x) :
      ∀ᵐ ω ∂μ, |dirichletBridgeWeight t x B ω - Real.exp (-(1 / 2 : ℝ) * t * x)| ≤ err1 x ω := by
    filter_upwards [ae_halfLineInner_reflectedLocalTime_airyPotential hB hBm ht hx] with ω hω
    rw [dirichletBridgeWeight_def]
    dsimp only [err1]
    by_cases hbd : originBoundaryLocalTime t x B ω = 0
    · rw [boundaryKillWeight_top]
      simp only [hbd, ↓reduceIte, mul_one]
      have hdev_int : |halfLineInner (reflectedLocalTime t x B ω) airyPotential - t * x| ≤
          t * bridgeMaxDev t x B ω := by
        rw [hω]
        have hcont : Continuous fun s : ℝ ↦ reflectedBrownianBridge t x B s.toNNReal ω :=
          (continuous_reflectedBrownianBridge t x B ω).comp continuous_real_toNNReal
        have htx : t * x = ∫ _ in Set.Icc (0 : ℝ) t, x := by
          rw [setIntegral_const, Measure.real_def, Real.volume_Icc, sub_zero,
            ENNReal.toReal_ofReal ht.le, smul_eq_mul]
        rw [htx, ← integral_sub hcont.integrableOn_Icc
          (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))]
        calc |∫ s in Set.Icc (0 : ℝ) t, (reflectedBrownianBridge t x B s.toNNReal ω - x)|
            ≤ ∫ s in Set.Icc (0 : ℝ) t, |reflectedBrownianBridge t x B s.toNNReal ω - x| :=
              abs_integral_le_integral_abs
          _ ≤ ∫ _ in Set.Icc (0 : ℝ) t, bridgeMaxDev t x B ω :=
              setIntegral_mono_on (hcont.sub continuous_const).abs.integrableOn_Icc
                (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
                measurableSet_Icc fun s hs ↦
                abs_reflectedBrownianBridge_sub_le_bridgeMaxDev x B ω hs
          _ = t * bridgeMaxDev t x B ω := by
              rw [setIntegral_const, Measure.real_def, Real.volume_Icc, sub_zero,
                ENNReal.toReal_ofReal ht.le, smul_eq_mul]
      have habs : |(1 / 2 : ℝ) * halfLineInner (reflectedLocalTime t x B ω) airyPotential -
          (1 / 2 : ℝ) * t * x| ≤ (1 / 2 : ℝ) * t * bridgeMaxDev t x B ω := by
        rw [show (1 / 2 : ℝ) * halfLineInner (reflectedLocalTime t x B ω) airyPotential -
            (1 / 2 : ℝ) * t * x =
            (1 / 2 : ℝ) * (halfLineInner (reflectedLocalTime t x B ω) airyPotential - t * x) by
          ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        linarith
      have hsub := abs_exp_neg_sub_exp_neg_le
        ((1 / 2 : ℝ) * halfLineInner (reflectedLocalTime t x B ω) airyPotential)
        ((1 / 2 : ℝ) * t * x)
      have h1 :
          |Real.exp (-(1 / 2 : ℝ) * halfLineInner (reflectedLocalTime t x B ω) airyPotential) -
            Real.exp (-(1 / 2 : ℝ) * t * x)| ≤
          (1 / 2 : ℝ) * t * bridgeMaxDev t x B ω *
            Real.exp (-(1 / 2 : ℝ) * t * x + (1 / 2 : ℝ) * t * bridgeMaxDev t x B ω) := by
        have hrew : -((1 / 2 : ℝ) * halfLineInner (reflectedLocalTime t x B ω) airyPotential) =
            -(1 / 2 : ℝ) * halfLineInner (reflectedLocalTime t x B ω) airyPotential := by ring
        have hrew2 : -((1 / 2 : ℝ) * t * x) = -(1 / 2 : ℝ) * t * x := by ring
        rw [hrew, hrew2] at hsub
        exact hsub.trans (mul_le_mul habs (Real.exp_le_exp.mpr (by linarith))
          (Real.exp_pos _).le (mul_nonneg (by positivity) (bridgeMaxDev_nonneg ht.le x B ω)))
      linarith [Set.indicator_nonneg (s := {ω' : Ω_B × ℝ | x / 2 < bridgeMaxDev t x B ω'})
        (f := fun _ ↦ (1 : ℝ)) (fun _ _ ↦ zero_le_one) ω]
    · rw [boundaryKillWeight_top]
      simp only [hbd, ↓reduceIte, mul_zero, zero_sub, abs_neg,
        abs_of_pos (Real.exp_pos _)]
      have hge : x ≤ bridgeMaxDev t x B ω := not_lt.mp fun hlt ↦
        hbd (originBoundaryLocalTime_eq_zero_of_bridgeMaxDev_lt ht hlt)
      have hmem : ω ∈ {ω' : Ω_B × ℝ | x / 2 < bridgeMaxDev t x B ω'} := by
        change x / 2 < bridgeMaxDev t x B ω; linarith
      rw [Set.indicator_of_mem hmem]
      have hexp1 : Real.exp (-(1 / 2 : ℝ) * t * x) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith)
      have hnn : 0 ≤ (1 / 2 : ℝ) * t * bridgeMaxDev t x B ω *
          Real.exp (-(1 / 2 : ℝ) * t * x + (1 / 2 : ℝ) * t * bridgeMaxDev t x B ω) :=
        mul_nonneg (mul_nonneg (by positivity) (bridgeMaxDev_nonneg ht.le x B ω))
          (Real.exp_pos _).le
      linarith
  let E_w : ℝ≥0∞ := ∫⁻ x in Set.Ioi (0 : ℝ), ∫⁻ y in Set.Ioi (0 : ℝ),
    ENNReal.ofReal (reflectedHeatKernel t x x * reflectedHeatKernel t y y) *
      ∫⁻ q : (Ω_B × ℝ) × (Ω_B × ℝ),
        ENNReal.ofReal (err1 x q.1 *
          (halfLineInner (reflectedLocalTime t x B q.1) (reflectedLocalTime t y B q.2) / β))
        ∂(μ.prod μ)
  have hEw_le : E_w ≤ ENNReal.ofReal (C₂ * t ^ (3 / 2 : ℝ)) := hC₂ ht ht1
  let E_w2 : ℝ≥0∞ := ∫⁻ x in Set.Ioi (0 : ℝ), ∫⁻ y in Set.Ioi (0 : ℝ),
    ENNReal.ofReal (reflectedHeatKernel t x x * reflectedHeatKernel t y y) *
      ∫⁻ q : (Ω_B × ℝ) × (Ω_B × ℝ),
        ENNReal.ofReal (err1 y q.2 *
          (halfLineInner (reflectedLocalTime t x B q.1) (reflectedLocalTime t y B q.2) / β))
        ∂(μ.prod μ)
  have hEw2_eq : E_w2 = E_w := by
    let F : ℝ → ℝ → ℝ≥0∞ := fun x y ↦
      ENNReal.ofReal (reflectedHeatKernel t x x * reflectedHeatKernel t y y) *
        ∫⁻ q : (Ω_B × ℝ) × (Ω_B × ℝ),
          ENNReal.ofReal (err1 y q.2 *
            (halfLineInner (reflectedLocalTime t x B q.1) (reflectedLocalTime t y B q.2) / β))
          ∂(μ.prod μ)
    have hF_m : Measurable (Function.uncurry F) := by
      have hw : Measurable (fun s : (ℝ × ℝ) × ((Ω_B × ℝ) × (Ω_B × ℝ)) ↦
          ENNReal.ofReal (err1 s.1.2 s.2.2 *
            (halfLineInner (reflectedLocalTime t s.1.1 B s.2.1)
              (reflectedLocalTime t s.1.2 B s.2.2) / β))) :=
        ENNReal.measurable_ofReal.comp
          ((herr_joint.comp ((measurable_snd.comp measurable_fst).prodMk
              (measurable_snd.comp measurable_snd))).mul
            ((measurable_halfLineInner_reflectedLocalTime_prod hBm t t).div_const β))
      exact hk_meas.mul hw.lintegral_prod_right'
    change (∫⁻ x in Set.Ioi (0 : ℝ), ∫⁻ y in Set.Ioi (0 : ℝ), F x y) = E_w
    rw [lintegral_lintegral_swap hF_m.aemeasurable]
    refine lintegral_congr fun y ↦ lintegral_congr fun x ↦ ?_
    dsimp only [F]
    rw [mul_comm (reflectedHeatKernel t x x) (reflectedHeatKernel t y y)]
    congr 1
    have hm_q : Measurable (fun q : (Ω_B × ℝ) × (Ω_B × ℝ) ↦ ENNReal.ofReal
        (err1 y q.2 * (halfLineInner (reflectedLocalTime t x B q.1)
          (reflectedLocalTime t y B q.2) / β))) :=
      ENNReal.measurable_ofReal.comp
        ((((measurable_const.mul (measurable_bridgeMaxDev hBm ht y)).mul
            (Real.measurable_exp.comp
              (measurable_const.add (measurable_const.mul (measurable_bridgeMaxDev hBm ht y))))).add
          (measurable_const.indicator
            (measurableSet_lt measurable_const (measurable_bridgeMaxDev hBm ht y)))).comp
          measurable_snd |>.mul
          ((measurable_halfLineInner_reflectedLocalTime_prod_at hBm t t x y).div_const β))
    conv_lhs => rw [← Measure.prod_swap (μ := μ) (ν := μ),
      lintegral_map hm_q measurable_swap]
    refine lintegral_congr fun q ↦ ?_
    dsimp only [Prod.swap]
    congr 2
    rw [halfLineInner_def, halfLineInner_def]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun a ↦ mul_comm _ _)
  have hM_le_M0 : dirichletVarianceMidENNReal β B P_B t ≤
      dirichletVarianceMainTermENNReal β B P_B t + (E_w + E_w2) := by
    have hinner (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
        ENNReal.ofReal (reflectedHeatKernel t x x * reflectedHeatKernel t y y) *
          (∫⁻ q, ENNReal.ofReal (dirichletBridgeWeight t x B q.1 * dirichletBridgeWeight t y B q.2 *
            (halfLineInner (reflectedLocalTime t x B q.1)
              (reflectedLocalTime t y B q.2) / β)) ∂(μ.prod μ)) ≤
        ENNReal.ofReal (reflectedHeatKernel t x x * reflectedHeatKernel t y y *
            Real.exp (-(1 / 2 : ℝ) * t * x) * Real.exp (-(1 / 2 : ℝ) * t * y)) *
          (∫⁻ q, ENNReal.ofReal (halfLineInner (reflectedLocalTime t x B q.1)
              (reflectedLocalTime t y B q.2) / β) ∂(μ.prod μ)) +
        (ENNReal.ofReal (reflectedHeatKernel t x x * reflectedHeatKernel t y y) *
          (∫⁻ q, ENNReal.ofReal (err1 x q.1 *
            (halfLineInner (reflectedLocalTime t x B q.1)
              (reflectedLocalTime t y B q.2) / β)) ∂(μ.prod μ)) +
        ENNReal.ofReal (reflectedHeatKernel t x x * reflectedHeatKernel t y y) *
          (∫⁻ q, ENNReal.ofReal (err1 y q.2 *
            (halfLineInner (reflectedLocalTime t x B q.1)
              (reflectedLocalTime t y B q.2) / β)) ∂(μ.prod μ))) := by
      have hae1 : ∀ᵐ q ∂(μ.prod μ),
          |dirichletBridgeWeight t x B q.1 - Real.exp (-(1 / 2 : ℝ) * t * x)| ≤ err1 x q.1 :=
        QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst (hae_diff x hx)
      have hae2 : ∀ᵐ q ∂(μ.prod μ),
          |dirichletBridgeWeight t y B q.2 - Real.exp (-(1 / 2 : ℝ) * t * y)| ≤ err1 y q.2 :=
        QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd (hae_diff y hy)
      have hfactor :
          ENNReal.ofReal (reflectedHeatKernel t x x * reflectedHeatKernel t y y *
              Real.exp (-(1 / 2 : ℝ) * t * x) * Real.exp (-(1 / 2 : ℝ) * t * y)) *
            (∫⁻ q, ENNReal.ofReal (halfLineInner (reflectedLocalTime t x B q.1)
              (reflectedLocalTime t y B q.2) / β) ∂(μ.prod μ)) =
          ENNReal.ofReal (reflectedHeatKernel t x x * reflectedHeatKernel t y y) *
            ∫⁻ q, ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * t * x) *
              Real.exp (-(1 / 2 : ℝ) * t * y) *
              (halfLineInner (reflectedLocalTime t x B q.1)
                (reflectedLocalTime t y B q.2) / β)) ∂(μ.prod μ) := by
        rw [show reflectedHeatKernel t x x * reflectedHeatKernel t y y *
              Real.exp (-(1 / 2 : ℝ) * t * x) * Real.exp (-(1 / 2 : ℝ) * t * y) =
            (reflectedHeatKernel t x x * reflectedHeatKernel t y y) *
              (Real.exp (-(1 / 2 : ℝ) * t * x) * Real.exp (-(1 / 2 : ℝ) * t * y)) by ring,
          ENNReal.ofReal_mul (mul_nonneg (reflectedHeatKernel_nonneg _ _ _)
            (reflectedHeatKernel_nonneg _ _ _)), mul_assoc]
        congr 1
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun q ↦ ?_
        rw [← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
      rw [hfactor, ← mul_add, ← mul_add]
      refine mul_le_mul_right ?_ _
      have hm_e : Measurable (fun q : (Ω_B × ℝ) × (Ω_B × ℝ) ↦ ENNReal.ofReal
          (Real.exp (-(1 / 2 : ℝ) * t * x) * Real.exp (-(1 / 2 : ℝ) * t * y) *
            (halfLineInner (reflectedLocalTime t x B q.1)
              (reflectedLocalTime t y B q.2) / β))) :=
        ENNReal.measurable_ofReal.comp (measurable_const.mul
          ((measurable_halfLineInner_reflectedLocalTime_prod_at hBm t t x y).div_const β))
      have hm_1 : Measurable (fun q : (Ω_B × ℝ) × (Ω_B × ℝ) ↦ ENNReal.ofReal (err1 x q.1 *
          (halfLineInner (reflectedLocalTime t x B q.1)
            (reflectedLocalTime t y B q.2) / β))) :=
        ENNReal.measurable_ofReal.comp
          ((((measurable_const.mul (measurable_bridgeMaxDev hBm ht x)).mul
              (Real.measurable_exp.comp
                (measurable_const.add
                  (measurable_const.mul (measurable_bridgeMaxDev hBm ht x))))).add
            (measurable_const.indicator
              (measurableSet_lt measurable_const (measurable_bridgeMaxDev hBm ht x)))).comp
            measurable_fst |>.mul
            ((measurable_halfLineInner_reflectedLocalTime_prod_at hBm t t x y).div_const β))
      rw [← lintegral_add_left hm_1, ← lintegral_add_left hm_e]
      refine lintegral_mono_ae ?_
      filter_upwards [hae1, hae2] with q hq1 hq2
      have hW := div_nonneg (halfLineInner_reflectedLocalTime_nonneg t t x y B q.1 q.2) hβ.le
      rw [← ENNReal.ofReal_add (mul_nonneg (herr1_nn x q.1) hW) (mul_nonneg (herr1_nn y q.2) hW),
        ← ENNReal.ofReal_add (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) hW)
          (add_nonneg (mul_nonneg (herr1_nn x q.1) hW) (mul_nonneg (herr1_nn y q.2) hW))]
      refine ENNReal.ofReal_le_ofReal ?_
      have hprod_diff : dirichletBridgeWeight t x B q.1 * dirichletBridgeWeight t y B q.2 ≤
          Real.exp (-(1 / 2 : ℝ) * t * x) * Real.exp (-(1 / 2 : ℝ) * t * y) +
            err1 x q.1 + err1 y q.2 := by
        have hd1 : dirichletBridgeWeight t x B q.1 - Real.exp (-(1 / 2 : ℝ) * t * x) ≤
            err1 x q.1 := (le_abs_self _).trans hq1
        have hd2 : dirichletBridgeWeight t y B q.2 - Real.exp (-(1 / 2 : ℝ) * t * y) ≤
            err1 y q.2 := (le_abs_self _).trans hq2
        have hA2 := dirichletBridgeWeight_le_one t y B q.2
        have hA2_nn := dirichletBridgeWeight_nonneg t y B q.2
        have he1 : Real.exp (-(1 / 2 : ℝ) * t * x) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith)
        nlinarith [Real.exp_pos (-(1 / 2 : ℝ) * t * x), herr1_nn x q.1, herr1_nn y q.2]
      nlinarith
    have hm_M0 : Measurable (fun p : ℝ × ℝ ↦
        ENNReal.ofReal (reflectedHeatKernel t p.1 p.1 * reflectedHeatKernel t p.2 p.2 *
            Real.exp (-(1 / 2 : ℝ) * t * p.1) * Real.exp (-(1 / 2 : ℝ) * t * p.2)) *
          ∫⁻ q : (Ω_B × ℝ) × (Ω_B × ℝ),
            ENNReal.ofReal (halfLineInner (reflectedLocalTime t p.1 B q.1)
              (reflectedLocalTime t p.2 B q.2) / β) ∂(μ.prod μ)) :=
      (ENNReal.measurable_ofReal.comp
        ((((measurable_uncurry_reflectedHeatKernel.comp
              (measurable_const.prodMk (measurable_fst.prodMk measurable_fst))).mul
            (measurable_uncurry_reflectedHeatKernel.comp
              (measurable_const.prodMk (measurable_snd.prodMk measurable_snd)))).mul
          (Real.measurable_exp.comp (measurable_const.mul measurable_fst))).mul
          (Real.measurable_exp.comp (measurable_const.mul measurable_snd)))).mul
        (ENNReal.measurable_ofReal.comp
          ((measurable_halfLineInner_reflectedLocalTime_prod hBm t t).div_const
            β)).lintegral_prod_right'
    calc dirichletVarianceMidENNReal β B P_B t
        ≤ ∫⁻ x in Set.Ioi (0 : ℝ), ∫⁻ y in Set.Ioi (0 : ℝ),
            (ENNReal.ofReal (reflectedHeatKernel t x x * reflectedHeatKernel t y y *
                Real.exp (-(1 / 2 : ℝ) * t * x) * Real.exp (-(1 / 2 : ℝ) * t * y)) *
              (∫⁻ q, ENNReal.ofReal (halfLineInner (reflectedLocalTime t x B q.1)
                  (reflectedLocalTime t y B q.2) / β) ∂(μ.prod μ)) +
            (ENNReal.ofReal (reflectedHeatKernel t x x * reflectedHeatKernel t y y) *
              (∫⁻ q, ENNReal.ofReal (err1 x q.1 *
                (halfLineInner (reflectedLocalTime t x B q.1)
                  (reflectedLocalTime t y B q.2) / β)) ∂(μ.prod μ)) +
            ENNReal.ofReal (reflectedHeatKernel t x x * reflectedHeatKernel t y y) *
              (∫⁻ q, ENNReal.ofReal (err1 y q.2 *
                (halfLineInner (reflectedLocalTime t x B q.1)
                  (reflectedLocalTime t y B q.2) / β)) ∂(μ.prod μ)))) :=
          setLIntegral_mono' measurableSet_Ioi fun x hx ↦
            setLIntegral_mono' measurableSet_Ioi fun y hy ↦ hinner x y hx hy
      _ = dirichletVarianceMainTermENNReal β B P_B t + (E_w + E_w2) := by
          have hy (x : ℝ) :
              (∫⁻ y in Set.Ioi (0 : ℝ),
                (ENNReal.ofReal (reflectedHeatKernel t x x * reflectedHeatKernel t y y *
                    Real.exp (-(1 / 2 : ℝ) * t * x) * Real.exp (-(1 / 2 : ℝ) * t * y)) *
                  ∫⁻ q, ENNReal.ofReal (halfLineInner (reflectedLocalTime t x B q.1)
                    (reflectedLocalTime t y B q.2) / β) ∂(μ.prod μ) +
                (ENNReal.ofReal (reflectedHeatKernel t x x * reflectedHeatKernel t y y) *
                  ∫⁻ q, ENNReal.ofReal (err1 x q.1 *
                    (halfLineInner (reflectedLocalTime t x B q.1)
                      (reflectedLocalTime t y B q.2) / β)) ∂(μ.prod μ) +
                ENNReal.ofReal (reflectedHeatKernel t x x * reflectedHeatKernel t y y) *
                  ∫⁻ q, ENNReal.ofReal (err1 y q.2 *
                    (halfLineInner (reflectedLocalTime t x B q.1)
                      (reflectedLocalTime t y B q.2) / β)) ∂(μ.prod μ)))) =
                (∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal (reflectedHeatKernel t x x *
                    reflectedHeatKernel t y y * Real.exp (-(1 / 2 : ℝ) * t * x) *
                    Real.exp (-(1 / 2 : ℝ) * t * y)) *
                  ∫⁻ q, ENNReal.ofReal (halfLineInner (reflectedLocalTime t x B q.1)
                    (reflectedLocalTime t y B q.2) / β) ∂(μ.prod μ)) +
                ((∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal (reflectedHeatKernel t x x *
                    reflectedHeatKernel t y y) *
                  ∫⁻ q, ENNReal.ofReal (err1 x q.1 *
                    (halfLineInner (reflectedLocalTime t x B q.1)
                      (reflectedLocalTime t y B q.2) / β)) ∂(μ.prod μ)) +
                ∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal (reflectedHeatKernel t x x *
                    reflectedHeatKernel t y y) *
                  ∫⁻ q, ENNReal.ofReal (err1 y q.2 *
                    (halfLineInner (reflectedLocalTime t x B q.1)
                      (reflectedLocalTime t y B q.2) / β)) ∂(μ.prod μ)) := by
            have hm1 : Measurable (fun y : ℝ ↦ ENNReal.ofReal (reflectedHeatKernel t x x *
                reflectedHeatKernel t y y * Real.exp (-(1 / 2 : ℝ) * t * x) *
                Real.exp (-(1 / 2 : ℝ) * t * y)) *
              ∫⁻ q, ENNReal.ofReal (halfLineInner (reflectedLocalTime t x B q.1)
                (reflectedLocalTime t y B q.2) / β) ∂(μ.prod μ)) :=
              hm_M0.comp (measurable_const.prodMk measurable_id)
            have hm2 : Measurable (fun y : ℝ ↦ ENNReal.ofReal (reflectedHeatKernel t x x *
                reflectedHeatKernel t y y) *
              ∫⁻ q, ENNReal.ofReal (err1 x q.1 *
                (halfLineInner (reflectedLocalTime t x B q.1)
                  (reflectedLocalTime t y B q.2) / β)) ∂(μ.prod μ)) :=
              hm_Ew.comp (measurable_const.prodMk measurable_id)
            rw [lintegral_add_left hm1, lintegral_add_left hm2]
          simp_rw [hy]
          rw [lintegral_add_left hm_M0.lintegral_prod_right',
            lintegral_add_left hm_Ew.lintegral_prod_right', dirichletVarianceMainTermENNReal_def]
  have hM0_le_M : dirichletVarianceMainTermENNReal β B P_B t ≤
      dirichletVarianceMidENNReal β B P_B t + (E_w + E_w2) := by
    have hinner (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
        ENNReal.ofReal (reflectedHeatKernel t x x * reflectedHeatKernel t y y *
            Real.exp (-(1 / 2 : ℝ) * t * x) * Real.exp (-(1 / 2 : ℝ) * t * y)) *
          (∫⁻ q, ENNReal.ofReal (halfLineInner (reflectedLocalTime t x B q.1)
              (reflectedLocalTime t y B q.2) / β) ∂(μ.prod μ)) ≤
        ENNReal.ofReal (reflectedHeatKernel t x x * reflectedHeatKernel t y y) *
          (∫⁻ q, ENNReal.ofReal (dirichletBridgeWeight t x B q.1 * dirichletBridgeWeight t y B q.2 *
            (halfLineInner (reflectedLocalTime t x B q.1)
              (reflectedLocalTime t y B q.2) / β)) ∂(μ.prod μ)) +
        (ENNReal.ofReal (reflectedHeatKernel t x x * reflectedHeatKernel t y y) *
          (∫⁻ q, ENNReal.ofReal (err1 x q.1 *
            (halfLineInner (reflectedLocalTime t x B q.1)
              (reflectedLocalTime t y B q.2) / β)) ∂(μ.prod μ)) +
        ENNReal.ofReal (reflectedHeatKernel t x x * reflectedHeatKernel t y y) *
          (∫⁻ q, ENNReal.ofReal (err1 y q.2 *
            (halfLineInner (reflectedLocalTime t x B q.1)
              (reflectedLocalTime t y B q.2) / β)) ∂(μ.prod μ))) := by
      have hae1 : ∀ᵐ q ∂(μ.prod μ),
          |dirichletBridgeWeight t x B q.1 - Real.exp (-(1 / 2 : ℝ) * t * x)| ≤ err1 x q.1 :=
        QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst (hae_diff x hx)
      have hae2 : ∀ᵐ q ∂(μ.prod μ),
          |dirichletBridgeWeight t y B q.2 - Real.exp (-(1 / 2 : ℝ) * t * y)| ≤ err1 y q.2 :=
        QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd (hae_diff y hy)
      have hfactor :
          ENNReal.ofReal (reflectedHeatKernel t x x * reflectedHeatKernel t y y *
              Real.exp (-(1 / 2 : ℝ) * t * x) * Real.exp (-(1 / 2 : ℝ) * t * y)) *
            (∫⁻ q, ENNReal.ofReal (halfLineInner (reflectedLocalTime t x B q.1)
              (reflectedLocalTime t y B q.2) / β) ∂(μ.prod μ)) =
          ENNReal.ofReal (reflectedHeatKernel t x x * reflectedHeatKernel t y y) *
            ∫⁻ q, ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * t * x) *
              Real.exp (-(1 / 2 : ℝ) * t * y) *
              (halfLineInner (reflectedLocalTime t x B q.1)
                (reflectedLocalTime t y B q.2) / β)) ∂(μ.prod μ) := by
        rw [show reflectedHeatKernel t x x * reflectedHeatKernel t y y *
              Real.exp (-(1 / 2 : ℝ) * t * x) * Real.exp (-(1 / 2 : ℝ) * t * y) =
            (reflectedHeatKernel t x x * reflectedHeatKernel t y y) *
              (Real.exp (-(1 / 2 : ℝ) * t * x) * Real.exp (-(1 / 2 : ℝ) * t * y)) by ring,
          ENNReal.ofReal_mul (mul_nonneg (reflectedHeatKernel_nonneg _ _ _)
            (reflectedHeatKernel_nonneg _ _ _)), mul_assoc]
        congr 1
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun q ↦ ?_
        rw [← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
      rw [hfactor, ← mul_add, ← mul_add]
      refine mul_le_mul_right ?_ _
      have hm_m : Measurable (fun q : (Ω_B × ℝ) × (Ω_B × ℝ) ↦ ENNReal.ofReal
          (dirichletBridgeWeight t x B q.1 * dirichletBridgeWeight t y B q.2 *
            (halfLineInner (reflectedLocalTime t x B q.1)
              (reflectedLocalTime t y B q.2) / β))) :=
        ENNReal.measurable_ofReal.comp
          ((((measurable_dirichletBridgeWeight_joint hBm t).comp
              (measurable_const.prodMk measurable_fst)).mul
            ((measurable_dirichletBridgeWeight_joint hBm t).comp
              (measurable_const.prodMk measurable_snd))).mul
            ((measurable_halfLineInner_reflectedLocalTime_prod_at hBm t t x y).div_const β))
      have hm_1 : Measurable (fun q : (Ω_B × ℝ) × (Ω_B × ℝ) ↦ ENNReal.ofReal (err1 x q.1 *
          (halfLineInner (reflectedLocalTime t x B q.1)
            (reflectedLocalTime t y B q.2) / β))) :=
        ENNReal.measurable_ofReal.comp
          ((((measurable_const.mul (measurable_bridgeMaxDev hBm ht x)).mul
              (Real.measurable_exp.comp
                (measurable_const.add
                  (measurable_const.mul (measurable_bridgeMaxDev hBm ht x))))).add
            (measurable_const.indicator
              (measurableSet_lt measurable_const (measurable_bridgeMaxDev hBm ht x)))).comp
            measurable_fst |>.mul
            ((measurable_halfLineInner_reflectedLocalTime_prod_at hBm t t x y).div_const β))
      rw [← lintegral_add_left hm_1, ← lintegral_add_left hm_m]
      refine lintegral_mono_ae ?_
      filter_upwards [hae1, hae2] with q hq1 hq2
      have hW := div_nonneg (halfLineInner_reflectedLocalTime_nonneg t t x y B q.1 q.2) hβ.le
      rw [← ENNReal.ofReal_add (mul_nonneg (herr1_nn x q.1) hW) (mul_nonneg (herr1_nn y q.2) hW),
        ← ENNReal.ofReal_add (mul_nonneg (mul_nonneg (dirichletBridgeWeight_nonneg _ _ _ _)
            (dirichletBridgeWeight_nonneg _ _ _ _)) hW)
          (add_nonneg (mul_nonneg (herr1_nn x q.1) hW) (mul_nonneg (herr1_nn y q.2) hW))]
      refine ENNReal.ofReal_le_ofReal ?_
      have hprod_diff : Real.exp (-(1 / 2 : ℝ) * t * x) * Real.exp (-(1 / 2 : ℝ) * t * y) ≤
          dirichletBridgeWeight t x B q.1 * dirichletBridgeWeight t y B q.2 +
            err1 x q.1 + err1 y q.2 := by
        have hd1 : Real.exp (-(1 / 2 : ℝ) * t * x) - dirichletBridgeWeight t x B q.1 ≤
            err1 x q.1 := by linarith [(abs_le.mp hq1).1]
        have hd2 : Real.exp (-(1 / 2 : ℝ) * t * y) - dirichletBridgeWeight t y B q.2 ≤
            err1 y q.2 := by linarith [(abs_le.mp hq2).1]
        have hA2 := dirichletBridgeWeight_le_one t y B q.2
        have hA2_nn := dirichletBridgeWeight_nonneg t y B q.2
        have he1 : Real.exp (-(1 / 2 : ℝ) * t * x) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith)
        nlinarith [Real.exp_pos (-(1 / 2 : ℝ) * t * x), herr1_nn x q.1, herr1_nn y q.2]
      nlinarith
    have hm_Mid : Measurable (fun p : ℝ × ℝ ↦
        ENNReal.ofReal (reflectedHeatKernel t p.1 p.1 * reflectedHeatKernel t p.2 p.2) *
          ∫⁻ q : (Ω_B × ℝ) × (Ω_B × ℝ),
            ENNReal.ofReal (dirichletBridgeWeight t p.1 B q.1 *
              dirichletBridgeWeight t p.2 B q.2 *
              (halfLineInner (reflectedLocalTime t p.1 B q.1)
                (reflectedLocalTime t p.2 B q.2) / β)) ∂(μ.prod μ)) :=
      (ENNReal.measurable_ofReal.comp
        ((measurable_uncurry_reflectedHeatKernel.comp
            (measurable_const.prodMk (measurable_fst.prodMk measurable_fst))).mul
          (measurable_uncurry_reflectedHeatKernel.comp
            (measurable_const.prodMk (measurable_snd.prodMk measurable_snd))))).mul
        (ENNReal.measurable_ofReal.comp
          ((((measurable_dirichletBridgeWeight_joint hBm t).comp
              ((measurable_fst.comp measurable_fst).prodMk
                (measurable_fst.comp measurable_snd))).mul
            ((measurable_dirichletBridgeWeight_joint hBm t).comp
              ((measurable_snd.comp measurable_fst).prodMk
                (measurable_snd.comp measurable_snd)))).mul
            ((measurable_halfLineInner_reflectedLocalTime_prod hBm t t).div_const
              β))).lintegral_prod_right'
    rw [dirichletVarianceMainTermENNReal_def]
    calc ∫⁻ x in Set.Ioi (0 : ℝ), ∫⁻ y in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (reflectedHeatKernel t x x * reflectedHeatKernel t y y *
                Real.exp (-(1 / 2 : ℝ) * t * x) * Real.exp (-(1 / 2 : ℝ) * t * y)) *
              ∫⁻ q, ENNReal.ofReal (halfLineInner (reflectedLocalTime t x B q.1)
                (reflectedLocalTime t y B q.2) / β) ∂(μ.prod μ)
        ≤ ∫⁻ x in Set.Ioi (0 : ℝ), ∫⁻ y in Set.Ioi (0 : ℝ),
            (ENNReal.ofReal (reflectedHeatKernel t x x * reflectedHeatKernel t y y) *
              (∫⁻ q, ENNReal.ofReal (dirichletBridgeWeight t x B q.1 *
                dirichletBridgeWeight t y B q.2 *
                (halfLineInner (reflectedLocalTime t x B q.1)
                  (reflectedLocalTime t y B q.2) / β)) ∂(μ.prod μ)) +
            (ENNReal.ofReal (reflectedHeatKernel t x x * reflectedHeatKernel t y y) *
              (∫⁻ q, ENNReal.ofReal (err1 x q.1 *
                (halfLineInner (reflectedLocalTime t x B q.1)
                  (reflectedLocalTime t y B q.2) / β)) ∂(μ.prod μ)) +
            ENNReal.ofReal (reflectedHeatKernel t x x * reflectedHeatKernel t y y) *
              (∫⁻ q, ENNReal.ofReal (err1 y q.2 *
                (halfLineInner (reflectedLocalTime t x B q.1)
                  (reflectedLocalTime t y B q.2) / β)) ∂(μ.prod μ)))) :=
          setLIntegral_mono' measurableSet_Ioi fun x hx ↦
            setLIntegral_mono' measurableSet_Ioi fun y hy ↦ hinner x y hx hy
      _ = dirichletVarianceMidENNReal β B P_B t + (E_w + E_w2) := by
          have hy (x : ℝ) :
              (∫⁻ y in Set.Ioi (0 : ℝ),
                (ENNReal.ofReal (reflectedHeatKernel t x x * reflectedHeatKernel t y y) *
                  ∫⁻ q, ENNReal.ofReal (dirichletBridgeWeight t x B q.1 *
                    dirichletBridgeWeight t y B q.2 *
                    (halfLineInner (reflectedLocalTime t x B q.1)
                      (reflectedLocalTime t y B q.2) / β)) ∂(μ.prod μ) +
                (ENNReal.ofReal (reflectedHeatKernel t x x * reflectedHeatKernel t y y) *
                  ∫⁻ q, ENNReal.ofReal (err1 x q.1 *
                    (halfLineInner (reflectedLocalTime t x B q.1)
                      (reflectedLocalTime t y B q.2) / β)) ∂(μ.prod μ) +
                ENNReal.ofReal (reflectedHeatKernel t x x * reflectedHeatKernel t y y) *
                  ∫⁻ q, ENNReal.ofReal (err1 y q.2 *
                    (halfLineInner (reflectedLocalTime t x B q.1)
                      (reflectedLocalTime t y B q.2) / β)) ∂(μ.prod μ)))) =
                (∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal (reflectedHeatKernel t x x *
                    reflectedHeatKernel t y y) *
                  ∫⁻ q, ENNReal.ofReal (dirichletBridgeWeight t x B q.1 *
                    dirichletBridgeWeight t y B q.2 *
                    (halfLineInner (reflectedLocalTime t x B q.1)
                      (reflectedLocalTime t y B q.2) / β)) ∂(μ.prod μ)) +
                ((∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal (reflectedHeatKernel t x x *
                    reflectedHeatKernel t y y) *
                  ∫⁻ q, ENNReal.ofReal (err1 x q.1 *
                    (halfLineInner (reflectedLocalTime t x B q.1)
                      (reflectedLocalTime t y B q.2) / β)) ∂(μ.prod μ)) +
                ∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal (reflectedHeatKernel t x x *
                    reflectedHeatKernel t y y) *
                  ∫⁻ q, ENNReal.ofReal (err1 y q.2 *
                    (halfLineInner (reflectedLocalTime t x B q.1)
                      (reflectedLocalTime t y B q.2) / β)) ∂(μ.prod μ)) := by
            have hm1 : Measurable (fun y : ℝ ↦ ENNReal.ofReal (reflectedHeatKernel t x x *
                reflectedHeatKernel t y y) *
              ∫⁻ q, ENNReal.ofReal (dirichletBridgeWeight t x B q.1 *
                dirichletBridgeWeight t y B q.2 *
                (halfLineInner (reflectedLocalTime t x B q.1)
                  (reflectedLocalTime t y B q.2) / β)) ∂(μ.prod μ)) :=
              hm_Mid.comp (measurable_const.prodMk measurable_id)
            have hm2 : Measurable (fun y : ℝ ↦ ENNReal.ofReal (reflectedHeatKernel t x x *
                reflectedHeatKernel t y y) *
              ∫⁻ q, ENNReal.ofReal (err1 x q.1 *
                (halfLineInner (reflectedLocalTime t x B q.1)
                  (reflectedLocalTime t y B q.2) / β)) ∂(μ.prod μ)) :=
              hm_Ew.comp (measurable_const.prodMk measurable_id)
            rw [lintegral_add_left hm1, lintegral_add_left hm2]
          simp_rw [hy]
          rw [lintegral_add_left hm_Mid.lintegral_prod_right',
            lintegral_add_left hm_Ew.lintegral_prod_right']
          rfl
  have h2Ew_le : E_w + E_w2 ≤ ENNReal.ofReal (2 * C₂ * t ^ (3 / 2 : ℝ)) := by
    rw [hEw2_eq]
    calc E_w + E_w
        ≤ ENNReal.ofReal (C₂ * t ^ (3 / 2 : ℝ)) + ENNReal.ofReal (C₂ * t ^ (3 / 2 : ℝ)) :=
          add_le_add hEw_le hEw_le
      _ = ENNReal.ofReal (2 * C₂ * t ^ (3 / 2 : ℝ)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  have hM0_lt : dirichletVarianceMainTermENNReal β B P_B t < ⊤ :=
    (hM0_le_M.trans (by gcongr)).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hM_lt, ENNReal.ofReal_lt_top⟩)
  refine ⟨hV_lt, hM0_lt, ?_⟩
  have hV_le_M0 : dirichletVarianceENNReal β B P_B t ≤
      dirichletVarianceMainTermENNReal β B P_B t +
        ENNReal.ofReal ((C₁ + 2 * C₂) * t ^ (3 / 2 : ℝ)) := by
    calc dirichletVarianceENNReal β B P_B t
        ≤ dirichletVarianceMidENNReal β B P_B t + ENNReal.ofReal (C₁ * t ^ (3 / 2 : ℝ)) := hV_le_M
      _ ≤ (dirichletVarianceMainTermENNReal β B P_B t + (E_w + E_w2)) +
            ENNReal.ofReal (C₁ * t ^ (3 / 2 : ℝ)) := by gcongr
      _ ≤ dirichletVarianceMainTermENNReal β B P_B t +
            (ENNReal.ofReal (2 * C₂ * t ^ (3 / 2 : ℝ)) +
              ENNReal.ofReal (C₁ * t ^ (3 / 2 : ℝ))) := by
          rw [add_assoc]; gcongr
      _ = dirichletVarianceMainTermENNReal β B P_B t +
            ENNReal.ofReal ((C₁ + 2 * C₂) * t ^ (3 / 2 : ℝ)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 2; ring
  have hM0_le_V : dirichletVarianceMainTermENNReal β B P_B t ≤
      dirichletVarianceENNReal β B P_B t +
        ENNReal.ofReal ((C₁ + 2 * C₂) * t ^ (3 / 2 : ℝ)) := by
    calc dirichletVarianceMainTermENNReal β B P_B t
        ≤ dirichletVarianceMidENNReal β B P_B t + (E_w + E_w2) := hM0_le_M
      _ ≤ dirichletVarianceENNReal β B P_B t + ENNReal.ofReal (2 * C₂ * t ^ (3 / 2 : ℝ)) :=
          add_le_add hM_le_V h2Ew_le
      _ ≤ dirichletVarianceENNReal β B P_B t +
            ENNReal.ofReal ((C₁ + 2 * C₂) * t ^ (3 / 2 : ℝ)) := by
          gcongr; nlinarith [Real.rpow_nonneg ht.le (3 / 2 : ℝ)]
  have h1 := ENNReal.toReal_mono
    (ENNReal.add_lt_top.mpr ⟨hM0_lt, ENNReal.ofReal_lt_top⟩).ne hV_le_M0
  have h2 := ENNReal.toReal_mono
    (ENNReal.add_lt_top.mpr ⟨hV_lt, ENNReal.ofReal_lt_top⟩).ne hM0_le_V
  rw [ENNReal.toReal_add hM0_lt.ne ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by positivity)] at h1
  rw [ENNReal.toReal_add hV_lt.ne ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by positivity)] at h2
  rw [dirichletVarianceMainTerm_def, abs_le]
  exact ⟨by linarith, by linarith⟩

end VarianceErrorBounds

end PaperLib.Probability

