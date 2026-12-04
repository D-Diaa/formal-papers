module

public import PaperLib.Analysis.HarmonicAnalysis.DavidJourne.Reduction

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.BoundedMeanOscillation

/-!
# Paraproduct $T(1)$ / $T^t(1)$ Theorems and Reduction to $T_0(1) = T_0^t(1) = 0$

Completes the exact identities $\Pi_b(1) = b$ and $\Pi_b^t(1) = 0$ for the continuous wavelet
paraproduct (`MeasureTheory.paraproductDistOp`), and performs the David–Journé reduction from any
operator satisfying the $T(1)$ hypotheses to a reduced operator $T_0$ with $T_0(1) = T_0^t(1) = 0$:

* `MeasureTheory.paraproductDistOp_t1_eq`, `MeasureTheory.hasT1InBMO_paraproductDistOp`:
  $\Pi_b(1) = b$ in the cutoff-pairing sense.
* `MeasureTheory.paraproductDistOp_transpose_t1_eq`,
  `MeasureTheory.hasTransposeT1InBMO_paraproductDistOp`: $\Pi_b^t(1) = 0$.
* `MeasureTheory.david_journe_reduce_to_zero_T1`: decomposes $T = T_0 + \Pi_{b_1} + \Pi_{b_2}^t$
  with $T_0(1) = T_0^t(1) = 0$, standard CZ kernel of exponent $\min(\delta, 1)$, and WBP.
-/

public section

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped Distributions ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace MeasureTheory

section ParaproductT1Proof

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [Nontrivial V] [MeasurableSpace V] [BorelSpace V]

private lemma tendsto_integral_b_mul_calderonThetaConvTest_zero {b : V → ℂ}
    (hb : TauCeti.MemBMO b volume) (ψ : 𝓓((⊤ : Opens V), ℝ)) :
    Tendsto
      (fun m : ℕ ↦ ∫ w : V, b w * (calderonThetaConvTest ((m + 1 : ℝ)⁻¹) ψ w : ℂ))
      atTop (𝓝 (∫ w : V, b w * (ψ w : ℂ))) := by
  set K : Set V := closedBall (0 : V) 1 + tsupport (ψ : V → ℝ)
  have hK : IsCompact K := (isCompact_closedBall (0 : V) 1).add ψ.hasCompactSupport.isCompact
  have hsupp_m : ∀ m : ℕ,
      tsupport (calderonThetaConvTest ((m + 1 : ℝ)⁻¹) ψ : V → ℝ) ⊆ K := fun m ↦ by
    have hm_pos : (0 : ℝ) < ((m + 1 : ℝ)⁻¹) := inv_pos.mpr (by positivity)
    have hm_le : ((m + 1 : ℝ)⁻¹) ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    exact (tsupport_calderonThetaConvTest_subset hm_pos ψ).trans
      (add_subset_add (closedBall_subset_closedBall hm_le) Subset.rfl)
  obtain ⟨Mψ, hMψ⟩ := ψ.hasCompactSupport.exists_bound_of_continuous ψ.continuous
  set L1 : ℝ := ∫ y : V, ‖calderonTheta y‖
  set C0 : ℝ := max Mψ 0 * L1
  have hbound_int : Integrable (K.indicator fun w : V ↦ C0 * ‖b w‖) volume :=
    (integrable_indicator_iff hK.isClosed.measurableSet).mpr
      ((hb.locallyIntegrable.integrableOn_isCompact hK).norm.const_mul C0)
  refine tendsto_integral_of_dominated_convergence
    (fun w : V ↦ K.indicator (fun w ↦ C0 * ‖b w‖) w)
    (fun m ↦ ?_) hbound_int (fun m ↦ .of_forall fun w ↦ ?_) (.of_forall fun w ↦ ?_)
  · exact hb.locallyIntegrable.aestronglyMeasurable.mul
      (Complex.continuous_ofReal.comp
        (calderonThetaConvTest ((m + 1 : ℝ)⁻¹) ψ).continuous).aestronglyMeasurable
  · by_cases hw : w ∈ K
    · rw [indicator_of_mem hw, norm_mul, Complex.norm_real]
      have hm_pos : (0 : ℝ) < ((m + 1 : ℝ)⁻¹) := inv_pos.mpr (by positivity)
      have hconv : ‖calderonThetaConvTest ((m + 1 : ℝ)⁻¹) ψ w‖ ≤ C0 := by
        rw [calderonThetaConvTest_apply]
        have hΘ_int : Integrable
            (fun y : V ↦ calderonDilate calderonTheta ((m + 1 : ℝ)⁻¹) y) volume :=
          Continuous.integrable_of_hasCompactSupport
            (contDiff_calderonDilate contDiff_calderonTheta _).continuous
            (hasCompactSupport_calderonDilate hasCompactSupport_calderonTheta _)
        have hmul_int : Integrable
            (fun y : V ↦
              calderonDilate calderonTheta ((m + 1 : ℝ)⁻¹) y * ψ (w - y)) volume :=
          Continuous.integrable_of_hasCompactSupport
            ((contDiff_calderonDilate contDiff_calderonTheta _).continuous.mul
              (ψ.continuous.comp (continuous_const.sub continuous_id)))
            (hasCompactSupport_calderonDilate hasCompactSupport_calderonTheta _).mul_right
        calc ‖∫ y : V, calderonDilate calderonTheta ((m + 1 : ℝ)⁻¹) y * ψ (w - y)‖
            ≤ ∫ y : V, ‖calderonDilate calderonTheta ((m + 1 : ℝ)⁻¹) y * ψ (w - y)‖ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ y : V,
                max Mψ 0 * ‖calderonDilate calderonTheta ((m + 1 : ℝ)⁻¹) y‖ := by
              refine integral_mono hmul_int.norm (hΘ_int.norm.const_mul _) fun y ↦ ?_
              rw [norm_mul, mul_comm]
              exact mul_le_mul_of_nonneg_right ((hMψ _).trans (le_max_left _ _)) (norm_nonneg _)
          _ = max Mψ 0 * ∫ y : V, ‖calderonDilate calderonTheta ((m + 1 : ℝ)⁻¹) y‖ :=
              integral_const_mul _ _
          _ = C0 := by
              have hfn : (fun y : V ↦ ‖calderonDilate calderonTheta ((m + 1 : ℝ)⁻¹) y‖) =
                  calderonDilate (fun y : V ↦ ‖calderonTheta y‖) ((m + 1 : ℝ)⁻¹) := by
                ext y
                rw [calderonDilate_apply, calderonDilate_apply, norm_mul,
                  Real.norm_of_nonneg (inv_nonneg.mpr (pow_pos hm_pos _).le)]
              rw [hfn, integral_calderonDilate hm_pos]
      calc ‖b w‖ * ‖calderonThetaConvTest ((m + 1 : ℝ)⁻¹) ψ w‖
          ≤ ‖b w‖ * C0 := mul_le_mul_of_nonneg_left hconv (norm_nonneg _)
        _ = C0 * ‖b w‖ := mul_comm _ _
    · rw [indicator_of_notMem hw,
        image_eq_zero_of_notMem_tsupport (fun hm ↦ hw (hsupp_m m hm)),
        Complex.ofReal_zero, mul_zero, norm_zero]
  · have hpt : Tendsto
        (fun m : ℕ ↦ calderonThetaConvTest ((m + 1 : ℝ)⁻¹) ψ w) atTop (𝓝 (ψ w)) :=
      ((BoundedContinuousFunction.evalCLM ℝ w).comp
        (TestFunction.toBoundedContinuousFunctionCLM ℝ)).continuous.continuousAt.tendsto.comp
        (tendsto_calderonThetaConvTest ψ)
    exact tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp hpt)

private lemma tendsto_integral_b_mul_calderonThetaConvTest_infty {b : V → ℂ}
    (hb : TauCeti.MemBMO b volume) {ψ : 𝓓((⊤ : Opens V), ℝ)} {x₀ : V} {R : ℝ}
    (hR : 0 < R) (hmean : ∫ x : V, ψ x = 0) (hsupp : tsupport (ψ : V → ℝ) ⊆ ball x₀ R) :
    Tendsto (fun m : ℕ ↦ ∫ w : V, b w * (calderonThetaConvTest ((m : ℝ) + 1) ψ w : ℂ))
      atTop (𝓝 0) := by
  obtain ⟨M1, hM10, hM1⟩ :=
    exists_dilate_lipschitz (contDiff_calderonTheta (V := V)) hasCompactSupport_calderonTheta
  set n := finrank ℝ V
  set Iψ : ℝ := ∫ x : V, ‖ψ x‖
  have hIψ : 0 ≤ Iψ := integral_nonneg fun _ ↦ norm_nonneg _
  set vol1 : ℝ := (volume (ball (0 : V) 1)).toReal
  set B := (TauCeti.bmoSeminorm b volume).toReal
  set C0 : ℝ := M1 * R * Iψ * ((3 : ℝ) ^ n * vol1) * B
  have hC0 : 0 ≤ C0 := by positivity
  have hbound : ∀ᶠ m : ℕ in atTop,
      ‖∫ w : V, b w * (calderonThetaConvTest ((m : ℝ) + 1) ψ w : ℂ)‖ ≤
        C0 * ((m : ℝ) + 1)⁻¹ := by
    obtain ⟨N, hN⟩ := exists_nat_gt R
    filter_upwards [Filter.eventually_ge_atTop N] with m hm
    set t : ℝ := (m : ℝ) + 1
    have ht : 0 < t := by positivity
    have hRt : R < t := by
      have : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    have hsupp_t : tsupport (calderonThetaConvTest t ψ : V → ℝ) ⊆ ball x₀ (3 * t) := by
      intro w hw
      obtain ⟨u, hu, v, hv, rfl⟩ := tsupport_calderonThetaConvTest_subset ht ψ hw
      have hu' : ‖u‖ ≤ t := mem_closedBall_zero_iff.mp hu
      have hv' : dist v x₀ < R := mem_ball.mp (hsupp hv)
      rw [mem_ball]
      have htri := dist_triangle (u + v) v x₀
      rw [dist_eq_norm (u + v) v, add_sub_cancel_right] at htri
      linarith
    have hmean_t : ∫ w : V, (calderonThetaConvTest t ψ w : ℂ) = 0 := by
      rw [integral_complex_ofReal]
      have hre : ∫ w : V, calderonThetaConvTest t ψ w = 0 := by
        have hprod : Integrable (fun p : V × V ↦
            calderonDilate calderonTheta t p.2 * ψ (p.1 - p.2))
            ((volume : Measure V).prod (volume : Measure V)) := by
          have hΘ_int : Integrable (fun y : V ↦ calderonDilate calderonTheta t y) volume :=
            Continuous.integrable_of_hasCompactSupport
              (contDiff_calderonDilate contDiff_calderonTheta t).continuous
              (hasCompactSupport_calderonDilate hasCompactSupport_calderonTheta t)
          have h1 : Integrable (fun p : V × V ↦ calderonDilate calderonTheta t p.2 * ψ p.1)
              ((volume : Measure V).prod (volume : Measure V)) :=
            ((ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport).mul_prod
              hΘ_int).congr (.of_forall fun p ↦ mul_comm _ _)
          let e : V × V ≃ₜ V × V :=
            { toFun := fun p ↦ (p.1 - p.2, p.2)
              invFun := fun p ↦ (p.1 + p.2, p.2)
              left_inv := fun ⟨a, b⟩ ↦ by simp
              right_inv := fun ⟨a, b⟩ ↦ by simp
              continuous_toFun := (continuous_fst.sub continuous_snd).prodMk continuous_snd
              continuous_invFun := (continuous_fst.add continuous_snd).prodMk continuous_snd }
          have hmp : MeasurePreserving e ((volume : Measure V).prod volume)
              ((volume : Measure V).prod volume) :=
            MeasureTheory.measurePreserving_sub_prod volume volume
          exact (hmp.integrable_comp_emb e.isOpenEmbedding.measurableEmbedding).mpr h1
        simp_rw [calderonThetaConvTest_apply]
        rw [integral_integral_swap hprod]
        refine integral_eq_zero_of_ae (.of_forall fun y ↦ ?_)
        dsimp only [Pi.zero_apply]
        rw [integral_const_mul, integral_sub_right_eq_self (ψ : V → ℝ) y, hmean, mul_zero]
      rw [hre, Complex.ofReal_zero]
    have hpt : ∀ w : V,
        ‖calderonThetaConvTest t ψ w‖ ≤ M1 * (t ^ n)⁻¹ * t⁻¹ * R * Iψ := fun w ↦ by
      have hconv : calderonThetaConvTest t ψ w =
          ∫ x : V, (calderonDilate calderonTheta t (w - x) -
            calderonDilate calderonTheta t (w - x₀)) * ψ x := by
        have h1 : calderonThetaConvTest t ψ w =
            ∫ x : V, calderonDilate calderonTheta t (w - x) * ψ x := by
          rw [calderonThetaConvTest_apply]
          simpa only [sub_sub_cancel] using
            (integral_sub_left_eq_self (fun y : V ↦ calderonDilate calderonTheta t y * ψ (w - y))
              volume w).symm
        have hi1 : Integrable
            (fun x : V ↦ calderonDilate calderonTheta t (w - x) * ψ x) volume :=
          (((contDiff_calderonDilate contDiff_calderonTheta t).continuous.comp
            (continuous_const.sub continuous_id)).mul ψ.continuous).integrable_of_hasCompactSupport
            ψ.hasCompactSupport.mul_left
        have hi2 : Integrable
            (fun x : V ↦ calderonDilate calderonTheta t (w - x₀) * ψ x) volume :=
          (ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport).const_mul _
        have hsub : (fun x : V ↦ (calderonDilate calderonTheta t (w - x) -
            calderonDilate calderonTheta t (w - x₀)) * ψ x) =
            fun x : V ↦ calderonDilate calderonTheta t (w - x) * ψ x -
              calderonDilate calderonTheta t (w - x₀) * ψ x := by ext x; ring
        rw [hsub, integral_sub hi1 hi2, integral_const_mul, hmean, mul_zero, sub_zero, h1]
      rw [hconv]
      calc ‖∫ x : V, (calderonDilate calderonTheta t (w - x) -
              calderonDilate calderonTheta t (w - x₀)) * ψ x‖
          ≤ ∫ x : V, ‖(calderonDilate calderonTheta t (w - x) -
              calderonDilate calderonTheta t (w - x₀)) * ψ x‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ x : V, (M1 * (t ^ n)⁻¹ * t⁻¹ * R) * ‖ψ x‖ := by
            have hi_lhs : Integrable (fun x : V ↦
                (calderonDilate calderonTheta t (w - x) -
                  calderonDilate calderonTheta t (w - x₀)) * ψ x) volume :=
              ((((contDiff_calderonDilate contDiff_calderonTheta t).continuous.comp
                (continuous_const.sub continuous_id)).sub continuous_const).mul
                ψ.continuous).integrable_of_hasCompactSupport ψ.hasCompactSupport.mul_left
            refine integral_mono hi_lhs.norm
              ((ψ.continuous.integrable_of_hasCompactSupport
                ψ.hasCompactSupport).norm.const_mul _)
              fun x ↦ ?_
            by_cases hx : x ∈ tsupport (ψ : V → ℝ)
            · have hxB : dist x x₀ < R := mem_ball.mp (hsupp hx)
              rw [norm_mul]
              have hlip := hM1 ht (w - x) (w - x₀)
              rw [show (w - x) - (w - x₀) = -(x - x₀) by abel, norm_neg] at hlip
              have hle : ‖x - x₀‖ ≤ R := by rw [← dist_eq_norm]; exact hxB.le
              exact mul_le_mul_of_nonneg_right
                (hlip.trans (mul_le_mul_of_nonneg_left hle (by positivity))) (norm_nonneg _)
            · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero, norm_zero, mul_zero]
        _ = M1 * (t ^ n)⁻¹ * t⁻¹ * R * Iψ := integral_const_mul _ _
    set cB : ℂ := ⨍ u in ball x₀ (3 * t), b u
    have hi_b : Integrable (fun w : V ↦ b w * (calderonThetaConvTest t ψ w : ℂ)) volume := by
      simpa only [Complex.real_smul, mul_comm] using
        LocallyIntegrable.integrable_smul_left_of_hasCompactSupport hb.locallyIntegrable
          (calderonThetaConvTest t ψ).continuous (calderonThetaConvTest t ψ).hasCompactSupport
    have hi_c : Integrable (fun w : V ↦ cB * (calderonThetaConvTest t ψ w : ℂ)) volume :=
      ((Complex.continuous_ofReal.comp
        (calderonThetaConvTest t ψ).continuous).integrable_of_hasCompactSupport
        ((calderonThetaConvTest t ψ).hasCompactSupport.comp_left
          Complex.ofReal_zero)).const_mul _
    have hsub_cB : ∫ w : V, b w * (calderonThetaConvTest t ψ w : ℂ) =
        ∫ w in ball x₀ (3 * t), (b w - cB) * (calderonThetaConvTest t ψ w : ℂ) := by
      have h1 : ∫ w : V, b w * (calderonThetaConvTest t ψ w : ℂ) =
          ∫ w : V, (b w - cB) * (calderonThetaConvTest t ψ w : ℂ) := by
        have hre : (fun w : V ↦ (b w - cB) * (calderonThetaConvTest t ψ w : ℂ)) =
            fun w : V ↦ b w * (calderonThetaConvTest t ψ w : ℂ) -
              cB * (calderonThetaConvTest t ψ w : ℂ) := by ext w; ring
        rw [hre, integral_sub hi_b hi_c, integral_const_mul, hmean_t, mul_zero, sub_zero]
      rw [h1, ← integral_indicator measurableSet_ball]
      refine integral_congr_ae (.of_forall fun w ↦ ?_)
      by_cases hw : w ∈ ball x₀ (3 * t)
      · rw [indicator_of_mem hw]
      · rw [indicator_of_notMem hw]
        dsimp only
        rw [image_eq_zero_of_notMem_tsupport (fun hm ↦ hw (hsupp_t hm)),
          Complex.ofReal_zero, mul_zero]
    have hb_ball : IntegrableOn b (ball x₀ (3 * t)) volume :=
      (hb.locallyIntegrable.integrableOn_isCompact
        (isCompact_closedBall x₀ (3 * t))).mono_set ball_subset_closedBall
    have hint_sub : IntegrableOn (fun w : V ↦ ‖b w - cB‖) (ball x₀ (3 * t)) volume :=
      (hb_ball.sub (integrableOn_const measure_ball_lt_top.ne)).norm
    have hbmo_ball : ∫ w in ball x₀ (3 * t), ‖b w - cB‖ ≤
        (volume (ball x₀ (3 * t))).toReal * B := by
      have h1 := TauCeti.setLAverage_enorm_sub_setAverage_le_bmoSeminorm b volume x₀ (3 * t)
      have hvol_pos : 0 < volume (ball x₀ (3 * t)) :=
        Metric.measure_ball_pos volume x₀ (by positivity)
      have hvol_lt : volume (ball x₀ (3 * t)) < ⊤ := measure_ball_lt_top
      have hlint : ∫⁻ w in ball x₀ (3 * t), ‖b w - cB‖ₑ ≤
          volume (ball x₀ (3 * t)) * TauCeti.bmoSeminorm b volume := by
        rw [setLAverage_eq] at h1
        calc ∫⁻ w in ball x₀ (3 * t), ‖b w - cB‖ₑ
            = volume (ball x₀ (3 * t)) *
                ((∫⁻ w in ball x₀ (3 * t), ‖b w - cB‖ₑ) /
                  volume (ball x₀ (3 * t))) := by
              rw [ENNReal.mul_div_cancel hvol_pos.ne' hvol_lt.ne]
          _ ≤ volume (ball x₀ (3 * t)) * TauCeti.bmoSeminorm b volume := by gcongr
      have hof : ENNReal.ofReal (∫ w in ball x₀ (3 * t), ‖b w - cB‖) ≤
          volume (ball x₀ (3 * t)) * TauCeti.bmoSeminorm b volume := by
        rw [ofReal_integral_eq_lintegral_ofReal hint_sub (.of_forall fun _ ↦ norm_nonneg _)]
        exact (lintegral_congr fun w ↦ ofReal_norm _).trans_le hlint
      have hnn_int : 0 ≤ ∫ w in ball x₀ (3 * t), ‖b w - cB‖ :=
        setIntegral_nonneg measurableSet_ball fun _ _ ↦ norm_nonneg _
      calc ∫ w in ball x₀ (3 * t), ‖b w - cB‖
          = (ENNReal.ofReal (∫ w in ball x₀ (3 * t), ‖b w - cB‖)).toReal :=
            (ENNReal.toReal_ofReal hnn_int).symm
        _ ≤ (volume (ball x₀ (3 * t)) * TauCeti.bmoSeminorm b volume).toReal :=
            ENNReal.toReal_mono (ENNReal.mul_ne_top hvol_lt.ne hb.bmoSeminorm_ne_top) hof
        _ = (volume (ball x₀ (3 * t))).toReal * B := ENNReal.toReal_mul
    have hvol_eq : (volume (ball x₀ (3 * t))).toReal = (3 : ℝ) ^ n * t ^ n * vol1 := by
      rw [Measure.addHaar_ball volume x₀ (by positivity : 0 ≤ 3 * t), ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity), mul_pow]
    have hint_prod : IntegrableOn (fun w : V ↦ (b w - cB) * (calderonThetaConvTest t ψ w : ℂ))
        (ball x₀ (3 * t)) volume := by
      have hsub_fn : (fun w : V ↦ (b w - cB) * (calderonThetaConvTest t ψ w : ℂ)) =
          fun w : V ↦ b w * (calderonThetaConvTest t ψ w : ℂ) -
            cB * (calderonThetaConvTest t ψ w : ℂ) := by ext w; ring
      rw [hsub_fn]; exact (hi_b.sub hi_c).integrableOn
    rw [hsub_cB]
    calc ‖∫ w in ball x₀ (3 * t), (b w - cB) * (calderonThetaConvTest t ψ w : ℂ)‖
        ≤ ∫ w in ball x₀ (3 * t), ‖(b w - cB) * (calderonThetaConvTest t ψ w : ℂ)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ w in ball x₀ (3 * t),
            (M1 * (t ^ n)⁻¹ * t⁻¹ * R * Iψ) * ‖b w - cB‖ := by
          refine setIntegral_mono_on hint_prod.norm (hint_sub.const_mul _) measurableSet_ball
            fun w _ ↦ ?_
          rw [norm_mul, Complex.norm_real, mul_comm]
          exact mul_le_mul_of_nonneg_right (hpt w) (norm_nonneg _)
      _ = (M1 * (t ^ n)⁻¹ * t⁻¹ * R * Iψ) * ∫ w in ball x₀ (3 * t), ‖b w - cB‖ :=
          integral_const_mul _ _
      _ ≤ (M1 * (t ^ n)⁻¹ * t⁻¹ * R * Iψ) * ((volume (ball x₀ (3 * t))).toReal * B) :=
          mul_le_mul_of_nonneg_left hbmo_ball (by positivity)
      _ = C0 * t⁻¹ := by
          rw [hvol_eq]
          have htn : (t ^ n)⁻¹ * t ^ n = 1 := inv_mul_cancel₀ (pow_pos ht n).ne'
          dsimp only [C0]
          calc M1 * (t ^ n)⁻¹ * t⁻¹ * R * Iψ * ((3 : ℝ) ^ n * t ^ n * vol1 * B)
              = M1 * R * Iψ * ((3 : ℝ) ^ n * vol1) * B *
                  ((t ^ n)⁻¹ * t ^ n) * t⁻¹ := by ring
            _ = M1 * R * Iψ * ((3 : ℝ) ^ n * vol1) * B * t⁻¹ := by rw [htn, mul_one]
  refine squeeze_zero_norm' hbound ?_
  simpa only [mul_zero, Function.comp_apply] using
    (tendsto_const_nhds (x := C0)).mul
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))

/-- Exact `T(1) = b` cutoff-pairing identity for the BMO paraproduct `paraproductDistOp hb`. -/
theorem paraproductDistOp_t1_eq {b : V → ℂ} (hb : TauCeti.MemBMO b volume)
    (ψ η : 𝓓((⊤ : Opens V), ℝ)) (x₀ : V) (R : ℝ) (hR : 0 < R)
    (hmean : ∫ x : V, ψ x = 0) (hsupp : tsupport (ψ : V → ℝ) ⊆ ball x₀ R)
    (hη : ∀ x ∈ ball x₀ (2 * R), η x = 1) :
    ∫ x : V, b x * (ψ x : ℂ) =
      paraproductDistOp hb η ψ +
        ∫ x : V, ∫ y : V, (paraproductKernel b x y - paraproductKernel b x₀ y) *
          (1 - (η y : ℂ)) * (ψ x : ℂ) := by
  obtain ⟨hint, htail_eq⟩ := paraproduct_t1_tail_eq hb hR hmean hsupp hη
  rw [htail_eq]
  set g : ℝ → ℂ := fun t ↦
    (∫ z : V, calderonQFun t b z * calderonQFun t (fun x ↦ (ψ x : ℂ)) z) / (t : ℂ)
  have hlim_Ioc : Tendsto (fun m : ℕ ↦
      (calderonConst V : ℂ)⁻¹ * ∫ t in Ioc (((m : ℝ) + 1)⁻¹) ((m : ℝ) + 1), g t)
      atTop (𝓝 ((calderonConst V : ℂ)⁻¹ * ∫ t in Ioi (0 : ℝ), g t)) := by
    refine tendsto_const_nhds.mul ?_
    simp_rw [← integral_indicator measurableSet_Ioc]
    rw [← integral_indicator measurableSet_Ioi]
    have hdom : Integrable (fun t : ℝ ↦ ‖(Ioi (0 : ℝ)).indicator g t‖) volume :=
      ((integrable_indicator_iff measurableSet_Ioi).mpr hint).norm
    refine tendsto_integral_of_dominated_convergence
      (fun t : ℝ ↦ ‖(Ioi (0 : ℝ)).indicator g t‖)
      (fun m ↦ ?_) hdom (fun m ↦ .of_forall fun t ↦ ?_) (.of_forall fun t ↦ ?_)
    · have hsub : Ioc (((m : ℝ) + 1)⁻¹) ((m : ℝ) + 1) ⊆ Ioi (0 : ℝ) :=
        Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi (by positivity))
      exact ((integrable_indicator_iff measurableSet_Ioc).mpr
        (hint.mono_set hsub)).aestronglyMeasurable
    · by_cases ht : t ∈ Ioc (((m : ℝ) + 1)⁻¹) ((m : ℝ) + 1)
      · have ht0 : t ∈ Ioi (0 : ℝ) := lt_trans (by positivity) ht.1
        rw [indicator_of_mem ht, indicator_of_mem ht0]
      · rw [indicator_of_notMem ht, norm_zero]; exact norm_nonneg _
    · by_cases ht : 0 < t
      · rw [indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht)]
        obtain ⟨N1, hN1⟩ := exists_nat_gt t⁻¹
        obtain ⟨N2, hN2⟩ := exists_nat_gt t
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop (max N1 N2)] with m hm
        have h1 : ((m : ℝ) + 1)⁻¹ < t := by
          have hm1 : (N1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hm
          have hlt : t⁻¹ < (m : ℝ) + 1 := by linarith
          simpa only [inv_inv] using inv_strictAnti₀ (inv_pos.mpr ht) hlt
        have h2 : t ≤ (m : ℝ) + 1 := by
          have hm2 : (N2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hm
          linarith
        rw [indicator_of_mem (show t ∈ Ioc (((m : ℝ) + 1)⁻¹) ((m : ℝ) + 1) from ⟨h1, h2⟩)]
      · rw [indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht)]
        refine tendsto_const_nhds.congr' (.of_forall fun m ↦ ?_)
        dsimp only
        rw [indicator_of_notMem (show t ∉ Ioc (((m : ℝ) + 1)⁻¹) ((m : ℝ) + 1) from
          fun hm ↦ ht (lt_trans (by positivity) hm.1))]
  have hlim_val : Tendsto (fun m : ℕ ↦
      (calderonConst V : ℂ)⁻¹ * ∫ t in Ioc (((m : ℝ) + 1)⁻¹) ((m : ℝ) + 1), g t)
      atTop (𝓝 (∫ w : V, b w * (ψ w : ℂ))) := by
    have heq : (fun m : ℕ ↦
        (calderonConst V : ℂ)⁻¹ * ∫ t in Ioc (((m : ℝ) + 1)⁻¹) ((m : ℝ) + 1), g t) =
        fun m : ℕ ↦
          (∫ w : V, b w * (calderonThetaConvTest ((m + 1 : ℝ)⁻¹) ψ w : ℂ)) -
            (∫ w : V, b w * (calderonThetaConvTest ((m : ℝ) + 1) ψ w : ℂ)) := by
      ext m
      have hpos : (0 : ℝ) < ((m : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
      have hle : ((m : ℝ) + 1)⁻¹ ≤ (m : ℝ) + 1 :=
        (inv_le_one_of_one_le₀ (by linarith)).trans (by linarith)
      exact paraproduct_t1_Ioc_eq hb hR hsupp hpos hle
    rw [heq]
    simpa only [sub_zero] using
      (tendsto_integral_b_mul_calderonThetaConvTest_zero hb ψ).sub
        (tendsto_integral_b_mul_calderonThetaConvTest_infty hb hR hmean hsupp)
  exact tendsto_nhds_unique hlim_val hlim_Ioc

/-- The continuous wavelet paraproduct satisfies `Π_b(1) = b ∈ BMO`. -/
theorem hasT1InBMO_paraproductDistOp {b : V → ℂ} (hb : TauCeti.MemBMO b volume) :
    HasT1InBMO (paraproductDistOp hb) (paraproductKernel b) :=
  ⟨b, hb, paraproductDistOp_t1_eq hb⟩

end ParaproductT1Proof

section ParaproductTransposeT1

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [Nontrivial V] [MeasurableSpace V] [BorelSpace V]

/-- Exact `Π_b^t(1) = 0` cutoff-pairing identity for the BMO paraproduct `paraproductDistOp hb`. -/
theorem paraproductDistOp_transpose_t1_eq {b : V → ℂ} (hb : TauCeti.MemBMO b volume)
    (φ η : 𝓓((⊤ : Opens V), ℝ)) (x₀ : V) (R : ℝ) (hR : 0 < R)
    (hmean : ∫ x : V, φ x = 0) (hsupp : tsupport (φ : V → ℝ) ⊆ ball x₀ R)
    (hη : ∀ x ∈ ball x₀ (2 * R), η x = 1) :
    (0 : ℂ) = paraproductDistOp hb φ η +
      ∫ x : V, ∫ y : V, (paraproductKernel b y x - paraproductKernel b y x₀) *
        (1 - (η y : ℂ)) * (φ x : ℂ) := by
  set n := finrank ℝ V
  set μt : Measure ℝ := volume.restrict (Ioi R)
  set μtz : Measure (ℝ × V) := μt.prod volume
  set μxy : Measure (V × V) := (volume : Measure V).prod (volume : Measure V)
  set G : (ℝ × V) → (V × V) → ℂ := fun tz xy ↦
    (calderonPsiT tz.1 (xy.2 - tz.2) : ℂ) * calderonQFun tz.1 b tz.2 *
      ((calderonPhiT tz.1 (tz.2 - xy.1) - calderonPhiT tz.1 (tz.2 - x₀) : ℝ) : ℂ) *
      (1 - (η xy.2 : ℂ)) * (φ xy.1 : ℂ) / (tz.1 : ℂ)
  set S : Set ((ℝ × V) × (V × V)) :=
    (Ioi R ×ˢ (univ : Set V)) ×ˢ ((univ : Set V) ×ˢ (univ : Set V))
  have hS_meas : MeasurableSet S :=
    (measurableSet_Ioi.prod MeasurableSet.univ).prod (MeasurableSet.univ.prod MeasurableSet.univ)
  have hμtz_eq : μtz = volume.restrict (Ioi R ×ˢ (univ : Set V)) := by
    dsimp only [μtz, μt]
    rw [Measure.restrict_prod_eq_prod_univ, ← Measure.volume_eq_prod]
  have hμ_eq : μtz.prod μxy = volume.restrict S := by
    rw [hμtz_eq, ← Measure.restrict_univ (μ := μxy), Measure.prod_restrict]
    dsimp only [S, μxy]
    rw [univ_prod_univ]
    rfl
  have hposS : ∀ p ∈ S, 0 < p.1.1 := fun p hp ↦ hR.trans hp.1.1
  have hG_meas : AEStronglyMeasurable (Function.uncurry G) (μtz.prod μxy) := by
    rw [hμ_eq]
    have hψ_cont : ContinuousOn (fun p : (ℝ × V) × (V × V) ↦
        calderonPsiT p.1.1 (p.2.2 - p.1.2)) S := by
      have h1 : ContinuousOn (fun p : (ℝ × V) × (V × V) ↦ (p.1.1 ^ n)⁻¹) S :=
        ContinuousOn.inv₀ ((continuous_fst.comp continuous_fst).pow n).continuousOn
          fun p hp ↦ pow_ne_zero n (hposS p hp).ne'
      have h2 : ContinuousOn (fun p : (ℝ × V) × (V × V) ↦
          calderonPsi (p.1.1⁻¹ • (p.2.2 - p.1.2))) S :=
        contDiff_calderonPsi.continuous.comp_continuousOn <|
          (ContinuousOn.inv₀ (continuous_fst.comp continuous_fst).continuousOn
            fun p hp ↦ (hposS p hp).ne').smul
            ((continuous_snd.comp continuous_snd).sub
              (continuous_snd.comp continuous_fst)).continuousOn
      exact (h1.mul h2).congr fun p _ ↦ by dsimp only [Pi.mul_apply]; rw [calderonPsiT_apply]
    have hφ1_cont : ContinuousOn (fun p : (ℝ × V) × (V × V) ↦
        calderonPhiT p.1.1 (p.1.2 - p.2.1)) S := by
      have h1 : ContinuousOn (fun p : (ℝ × V) × (V × V) ↦ (p.1.1 ^ n)⁻¹) S :=
        ContinuousOn.inv₀ ((continuous_fst.comp continuous_fst).pow n).continuousOn
          fun p hp ↦ pow_ne_zero n (hposS p hp).ne'
      have h2 : ContinuousOn (fun p : (ℝ × V) × (V × V) ↦
          calderonPhi (p.1.1⁻¹ • (p.1.2 - p.2.1))) S :=
        contDiff_calderonPhi.continuous.comp_continuousOn <|
          (ContinuousOn.inv₀ (continuous_fst.comp continuous_fst).continuousOn
            fun p hp ↦ (hposS p hp).ne').smul
            ((continuous_snd.comp continuous_fst).sub
              (continuous_fst.comp continuous_snd)).continuousOn
      exact (h1.mul h2).congr fun p _ ↦ by dsimp only [Pi.mul_apply]; rw [calderonPhiT_apply]
    have hφ0_cont : ContinuousOn (fun p : (ℝ × V) × (V × V) ↦
        calderonPhiT p.1.1 (p.1.2 - x₀)) S := by
      have h1 : ContinuousOn (fun p : (ℝ × V) × (V × V) ↦ (p.1.1 ^ n)⁻¹) S :=
        ContinuousOn.inv₀ ((continuous_fst.comp continuous_fst).pow n).continuousOn
          fun p hp ↦ pow_ne_zero n (hposS p hp).ne'
      have h2 : ContinuousOn (fun p : (ℝ × V) × (V × V) ↦
          calderonPhi (p.1.1⁻¹ • (p.1.2 - x₀))) S :=
        contDiff_calderonPhi.continuous.comp_continuousOn <|
          (ContinuousOn.inv₀ (continuous_fst.comp continuous_fst).continuousOn
            fun p hp ↦ (hposS p hp).ne').smul
            ((continuous_snd.comp continuous_fst).sub continuous_const).continuousOn
      exact (h1.mul h2).congr fun p _ ↦ by dsimp only [Pi.mul_apply]; rw [calderonPhiT_apply]
    have hQb_cont : ContinuousOn
        (fun p : (ℝ × V) × (V × V) ↦ calderonQFun p.1.1 b p.1.2) S :=
      (continuousOn_calderonQFun hb.locallyIntegrable).comp
        ((continuous_snd.comp continuous_fst).prodMk
          (continuous_fst.comp continuous_fst)).continuousOn
        (fun p hp ↦ ⟨mem_univ _, hposS p hp⟩)
    have h1η_cont : ContinuousOn
        (fun p : (ℝ × V) × (V × V) ↦ (1 : ℂ) - (η p.2.2 : ℂ)) S :=
      (continuous_const.sub
        (Complex.continuous_ofReal.comp
          (η.continuous.comp (continuous_snd.comp continuous_snd)))).continuousOn
    have hφ_cont : ContinuousOn (fun p : (ℝ × V) × (V × V) ↦ (φ p.2.1 : ℂ)) S :=
      (Complex.continuous_ofReal.comp
        (φ.continuous.comp (continuous_fst.comp continuous_snd))).continuousOn
    have hinv_cont : ContinuousOn (fun p : (ℝ × V) × (V × V) ↦ ((p.1.1 : ℂ)⁻¹)) S :=
      ContinuousOn.inv₀
        (Complex.continuous_ofReal.comp (continuous_fst.comp continuous_fst)).continuousOn
        fun p hp ↦ Complex.ofReal_ne_zero.mpr (hposS p hp).ne'
    have hcont : ContinuousOn (Function.uncurry G) S := by
      have hprod := (((((Complex.continuous_ofReal.comp_continuousOn hψ_cont).mul hQb_cont).mul
        (Complex.continuous_ofReal.comp_continuousOn (hφ1_cont.sub hφ0_cont))).mul h1η_cont).mul
        hφ_cont).mul hinv_cont
      exact hprod.congr fun p _ ↦ by simp [Function.uncurry, G, div_eq_mul_inv]
    exact hcont.aestronglyMeasurable hS_meas
  have hG_int : Integrable (Function.uncurry G) (μtz.prod μxy) := by
    refine ⟨hG_meas, ?_⟩
    obtain ⟨CQ, hCQ⟩ := exists_norm_calderonQFun_le_bmo (V := V)
    obtain ⟨M1, hM10, hLip⟩ := exists_dilate_lipschitz (V := V) contDiff_calderonPhi
      hasCompactSupport_calderonPhi
    obtain ⟨Mη, hMη⟩ := η.hasCompactSupport.exists_bound_of_continuous η.continuous
    set Bη : ℝ := 1 + max Mη 0
    set B : ℝ := (TauCeti.bmoSeminorm b volume).toReal
    set C0 : ℝ := CQ * B * M1 * R * Bη
    have hC0 : 0 ≤ C0 := by
      have : 0 ≤ B := ENNReal.toReal_nonneg
      have : 0 ≤ Bη := by dsimp only [Bη]; linarith [le_max_right Mη 0]
      positivity
    set Bset : Set (ℝ × V) := {tz | dist tz.2 x₀ < 2 * tz.1}
    have hBset : MeasurableSet Bset :=
      measurableSet_lt (continuous_snd.dist continuous_const).measurable
        (continuous_const.mul continuous_fst).measurable
    have hbound : ∀ᵐ p : (ℝ × V) × (V × V) ∂(μtz.prod μxy),
        ‖Function.uncurry G p‖ₑ ≤
          ENNReal.ofReal C0 * ENNReal.ofReal (p.1.1 ^ (-((n : ℝ) + 2))) *
            Bset.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1 *
            ‖calderonPsiT p.1.1 (p.2.2 - p.1.2)‖ₑ * ‖φ p.2.1‖ₑ := by
      rw [hμ_eq]
      filter_upwards [ae_restrict_mem hS_meas] with ⟨⟨t, z⟩, ⟨x, y⟩⟩ hp
      have htR : R < t := hp.1.1
      have ht : 0 < t := hR.trans htR
      by_cases hx : x ∈ tsupport (φ : V → ℝ)
      · have hxB : dist x x₀ < R := mem_ball.mp (hsupp hx)
        by_cases hz : (t, z) ∈ Bset
        · rw [indicator_of_mem hz, mul_one]
          have hQb : ‖calderonQFun t b z‖ ≤ CQ * B := hCQ hb z ht
          have hdiff : ‖calderonPhiT t (z - x) - calderonPhiT t (z - x₀)‖ ≤
              M1 * R * t ^ (-((n : ℝ) + 1)) := by
            have hL := hLip ht (z - x) (z - x₀)
            have heq1 : calderonPhiT t (z - x) = calderonDilate calderonPhi t (z - x) := by
              rw [calderonPhiT_apply, calderonDilate_apply]
            have heq2 : calderonPhiT t (z - x₀) = calderonDilate calderonPhi t (z - x₀) := by
              rw [calderonPhiT_apply, calderonDilate_apply]
            rw [← heq1, ← heq2] at hL
            have hsub : ‖(z - x) - (z - x₀)‖ ≤ R := by
              rw [show (z - x) - (z - x₀) = x₀ - x by abel, ← dist_eq_norm, dist_comm]
              exact hxB.le
            have hpow : (t ^ n)⁻¹ * t⁻¹ = t ^ (-((n : ℝ) + 1)) := by
              rw [← Real.rpow_natCast t n, ← Real.rpow_neg ht.le, ← Real.rpow_neg_one t,
                ← Real.rpow_add ht]; congr 1; ring
            calc ‖calderonPhiT t (z - x) - calderonPhiT t (z - x₀)‖
                ≤ M1 * (t ^ n)⁻¹ * t⁻¹ * ‖(z - x) - (z - x₀)‖ := hL
              _ ≤ M1 * (t ^ n)⁻¹ * t⁻¹ * R := mul_le_mul_of_nonneg_left hsub (by positivity)
              _ = M1 * R * ((t ^ n)⁻¹ * t⁻¹) := by ring
              _ = M1 * R * t ^ (-((n : ℝ) + 1)) := by rw [hpow]
          have hηb : ‖(1 : ℂ) - (η y : ℂ)‖ ≤ Bη := by
            calc ‖(1 : ℂ) - (η y : ℂ)‖
                ≤ ‖(1 : ℂ)‖ + ‖(η y : ℂ)‖ := norm_sub_le _ _
              _ = 1 + ‖η y‖ := by simp [Complex.norm_real]
              _ ≤ 1 + max Mη 0 := by linarith [hMη y, le_max_left Mη 0]
          have hnorm : ‖Function.uncurry G ((t, z), (x, y))‖ ≤
              C0 * t ^ (-((n : ℝ) + 2)) * ‖calderonPsiT t (y - z)‖ * ‖φ x‖ := by
            dsimp only [Function.uncurry, G]
            rw [norm_div, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real,
              Complex.norm_real, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg ht.le]
            have hpow2 : t ^ (-((n : ℝ) + 1)) / t = t ^ (-((n : ℝ) + 2)) := by
              rw [div_eq_mul_inv, ← Real.rpow_neg_one t, ← Real.rpow_add ht]; congr 1; ring
            calc ‖calderonPsiT t (y - z)‖ * ‖calderonQFun t b z‖ *
                  ‖calderonPhiT t (z - x) - calderonPhiT t (z - x₀)‖ *
                  ‖(1 : ℂ) - (η y : ℂ)‖ * ‖φ x‖ / t
                ≤ ‖calderonPsiT t (y - z)‖ * (CQ * B) * (M1 * R * t ^ (-((n : ℝ) + 1))) *
                    Bη * ‖φ x‖ / t := by
                  gcongr
              _ = C0 * (t ^ (-((n : ℝ) + 1)) / t) *
                    ‖calderonPsiT t (y - z)‖ * ‖φ x‖ := by
                  dsimp only [C0]; ring
              _ = C0 * t ^ (-((n : ℝ) + 2)) * ‖calderonPsiT t (y - z)‖ * ‖φ x‖ := by
                  rw [hpow2]
          rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm]
          calc ENNReal.ofReal ‖Function.uncurry G ((t, z), (x, y))‖
              ≤ ENNReal.ofReal
                  (C0 * t ^ (-((n : ℝ) + 2)) * ‖calderonPsiT t (y - z)‖ * ‖φ x‖) :=
                ENNReal.ofReal_le_ofReal hnorm
            _ = ENNReal.ofReal C0 * ENNReal.ofReal (t ^ (-((n : ℝ) + 2))) *
                  ENNReal.ofReal ‖calderonPsiT t (y - z)‖ * ENNReal.ofReal ‖φ x‖ := by
                rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
                  ENNReal.ofReal_mul hC0]
        · have hzge : 2 * t ≤ dist z x₀ := not_lt.mp hz
          have h1 : calderonPhiT t (z - x) = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ by
            have hle := mem_closedBall_zero_iff.mp (tsupport_calderonPhiT_subset ht hm)
            have htri := dist_triangle z x x₀
            rw [dist_eq_norm z x] at htri; linarith
          have h2 : calderonPhiT t (z - x₀) = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ by
            have hle := mem_closedBall_zero_iff.mp (tsupport_calderonPhiT_subset ht hm)
            rw [← dist_eq_norm] at hle; linarith
          have hG0 : Function.uncurry G ((t, z), (x, y)) = 0 := by
            dsimp only [Function.uncurry, G]; rw [h1, h2]; simp
          rw [hG0, eNorm_zero]; exact bot_le
      · have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
        have hG0 : Function.uncurry G ((t, z), (x, y)) = 0 := by
          dsimp only [Function.uncurry, G]; rw [hφ0]; simp
        rw [hG0, eNorm_zero]; exact bot_le
    have hm_all : AEMeasurable (fun p : (ℝ × V) × (V × V) ↦
        ENNReal.ofReal C0 * ENNReal.ofReal (p.1.1 ^ (-((n : ℝ) + 2))) *
          Bset.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1 *
          ‖calderonPsiT p.1.1 (p.2.2 - p.1.2)‖ₑ * ‖φ p.2.1‖ₑ) (μtz.prod μxy) := by
      have hψt : AEMeasurable (fun p : (ℝ × V) × (V × V) ↦
          ‖calderonPsiT p.1.1 (p.2.2 - p.1.2)‖ₑ) (μtz.prod μxy) := by
        rw [hμ_eq]
        have hcont : ContinuousOn (fun p : (ℝ × V) × (V × V) ↦
            calderonPsiT p.1.1 (p.2.2 - p.1.2)) S := by
          have h1 : ContinuousOn (fun p : (ℝ × V) × (V × V) ↦ (p.1.1 ^ n)⁻¹) S :=
            ContinuousOn.inv₀ ((continuous_fst.comp continuous_fst).pow n).continuousOn
              fun p hp ↦ pow_ne_zero n (hposS p hp).ne'
          have h2 : ContinuousOn (fun p : (ℝ × V) × (V × V) ↦
              calderonPsi (p.1.1⁻¹ • (p.2.2 - p.1.2))) S :=
            contDiff_calderonPsi.continuous.comp_continuousOn <|
              (ContinuousOn.inv₀ (continuous_fst.comp continuous_fst).continuousOn
                fun p hp ↦ (hposS p hp).ne').smul
                ((continuous_snd.comp continuous_snd).sub
                  (continuous_snd.comp continuous_fst)).continuousOn
          exact (h1.mul h2).congr fun p _ ↦ by
            dsimp only [Pi.mul_apply]; rw [calderonPsiT_apply]
        exact (hcont.aestronglyMeasurable hS_meas).eNorm
      have hpow_m : AEMeasurable (fun p : (ℝ × V) × (V × V) ↦
          ENNReal.ofReal (p.1.1 ^ (-((n : ℝ) + 2)))) (μtz.prod μxy) :=
        (((measurable_fst.comp measurable_fst).pow_const _).ennreal_ofReal).aemeasurable
      have hBm : AEMeasurable (fun p : (ℝ × V) × (V × V) ↦
          Bset.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1) (μtz.prod μxy) :=
        ((measurable_const.indicator hBset).comp measurable_fst).aemeasurable
      have hφm : AEMeasurable
          (fun p : (ℝ × V) × (V × V) ↦ ‖φ p.2.1‖ₑ) (μtz.prod μxy) :=
        (φ.continuous.measurable.comp (measurable_fst.comp measurable_snd)).eNorm.aemeasurable
      exact ((((aemeasurable_const.mul hpow_m).mul hBm).mul hψt).mul hφm)
    set Iψ_en : ℝ≥0∞ := ∫⁻ u : V, ‖calderonPsi u‖ₑ
    have hIψ_lt : Iψ_en < ⊤ :=
      (contDiff_calderonPsi.continuous.integrable_of_hasCompactSupport
        hasCompactSupport_calderonPsi).hasFiniteIntegral
    rw [HasFiniteIntegral]
    calc ∫⁻ p, ‖Function.uncurry G p‖ₑ ∂(μtz.prod μxy)
        ≤ ∫⁻ p, ENNReal.ofReal C0 * ENNReal.ofReal (p.1.1 ^ (-((n : ℝ) + 2))) *
            Bset.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1 *
            ‖calderonPsiT p.1.1 (p.2.2 - p.1.2)‖ₑ * ‖φ p.2.1‖ₑ ∂(μtz.prod μxy) :=
          lintegral_mono_ae hbound
      _ = ∫⁻ tz, ∫⁻ xy, ENNReal.ofReal C0 * ENNReal.ofReal (tz.1 ^ (-((n : ℝ) + 2))) *
            Bset.indicator (fun _ ↦ (1 : ℝ≥0∞)) tz *
            ‖calderonPsiT tz.1 (xy.2 - tz.2)‖ₑ * ‖φ xy.1‖ₑ ∂μxy ∂μtz :=
          lintegral_prod _ hm_all
      _ = ∫⁻ tz, ENNReal.ofReal C0 * ENNReal.ofReal (tz.1 ^ (-((n : ℝ) + 2))) *
            Bset.indicator (fun _ ↦ (1 : ℝ≥0∞)) tz *
            (Iψ_en * ∫⁻ x : V, ‖φ x‖ₑ) ∂μtz := by
          refine lintegral_congr_ae ?_
          rw [hμtz_eq]
          filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)] with tz htz
          have ht : 0 < tz.1 := hR.trans htz.1
          have hsep : (fun xy : V × V ↦
              ENNReal.ofReal C0 * ENNReal.ofReal (tz.1 ^ (-((n : ℝ) + 2))) *
                Bset.indicator (fun _ ↦ (1 : ℝ≥0∞)) tz *
                ‖calderonPsiT tz.1 (xy.2 - tz.2)‖ₑ * ‖φ xy.1‖ₑ) =
              fun xy : V × V ↦
                (ENNReal.ofReal C0 * ENNReal.ofReal (tz.1 ^ (-((n : ℝ) + 2))) *
                  Bset.indicator (fun _ ↦ (1 : ℝ≥0∞)) tz) *
                  (‖φ xy.1‖ₑ * ‖calderonPsiT tz.1 (xy.2 - tz.2)‖ₑ) := by ext xy; ring
          have hψy_m : AEMeasurable (fun y : V ↦ ‖calderonPsiT tz.1 (y - tz.2)‖ₑ) volume :=
            ((continuous_calderonPsiT tz.1).comp
              (continuous_id.sub continuous_const)).measurable.eNorm.aemeasurable
          have hprod_m : AEMeasurable
              (fun xy : V × V ↦
                ‖φ xy.1‖ₑ * ‖calderonPsiT tz.1 (xy.2 - tz.2)‖ₑ) μxy :=
            ((φ.continuous.measurable.comp measurable_fst).eNorm.mul
              (((continuous_calderonPsiT tz.1).comp
                (continuous_snd.sub continuous_const)).measurable.eNorm)).aemeasurable
          rw [hsep, lintegral_const_mul'' _ hprod_m, lintegral_prod _ hprod_m]
          simp_rw [lintegral_const_mul'' _ hψy_m, lintegral_enorm_calderonPsiT_sub ht tz.2]
          rw [lintegral_mul_const'' _ (φ.continuous.measurable.eNorm.aemeasurable)]
          ring
      _ = ∫⁻ t in Ioi R, ENNReal.ofReal C0 * ENNReal.ofReal (t ^ (-((n : ℝ) + 2))) *
            volume (ball x₀ (2 * t)) * (Iψ_en * ∫⁻ x : V, ‖φ x‖ₑ) := by
          have hm_tz : AEMeasurable (fun tz : ℝ × V ↦
              ENNReal.ofReal C0 * ENNReal.ofReal (tz.1 ^ (-((n : ℝ) + 2))) *
                Bset.indicator (fun _ ↦ (1 : ℝ≥0∞)) tz *
                (Iψ_en * ∫⁻ x : V, ‖φ x‖ₑ)) μtz :=
            (((aemeasurable_const.mul
              ((measurable_fst.pow_const _).ennreal_ofReal.aemeasurable)).mul
              (measurable_const.indicator hBset).aemeasurable).mul aemeasurable_const)
          rw [lintegral_prod _ hm_tz]
          refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
          have hrearr : (fun z : V ↦
              ENNReal.ofReal C0 * ENNReal.ofReal (t ^ (-((n : ℝ) + 2))) *
                Bset.indicator (fun _ ↦ (1 : ℝ≥0∞)) (t, z) *
                (Iψ_en * ∫⁻ x : V, ‖φ x‖ₑ)) =
              fun z : V ↦
                (ENNReal.ofReal C0 * ENNReal.ofReal (t ^ (-((n : ℝ) + 2))) *
                  (Iψ_en * ∫⁻ x : V, ‖φ x‖ₑ)) *
                  (ball x₀ (2 * t)).indicator (fun _ ↦ (1 : ℝ≥0∞)) z := by
            ext z
            have hbi : Bset.indicator (fun _ ↦ (1 : ℝ≥0∞)) (t, z) =
                (ball x₀ (2 * t)).indicator (fun _ ↦ (1 : ℝ≥0∞)) z := by
              by_cases hz : dist z x₀ < 2 * t
              · rw [indicator_of_mem (show (t, z) ∈ Bset from hz),
                  indicator_of_mem (show z ∈ ball x₀ (2 * t) from hz)]
              · rw [indicator_of_notMem (show (t, z) ∉ Bset from hz),
                  indicator_of_notMem (show z ∉ ball x₀ (2 * t) from hz)]
            rw [hbi]; ring
          rw [hrearr,
            lintegral_const_mul'' _ (measurable_const.indicator measurableSet_ball).aemeasurable,
            lintegral_indicator measurableSet_ball, setLIntegral_const, one_mul]
          ring
      _ = (ENNReal.ofReal C0 * ENNReal.ofReal ((2 : ℝ) ^ n) * volume (ball (0 : V) 1) *
            (Iψ_en * ∫⁻ x : V, ‖φ x‖ₑ)) *
            ∫⁻ t in Ioi R, ENNReal.ofReal (t ^ (-2 : ℝ)) := by
          have hstep : ∀ t ∈ Ioi R,
              ENNReal.ofReal C0 * ENNReal.ofReal (t ^ (-((n : ℝ) + 2))) *
                volume (ball x₀ (2 * t)) * (Iψ_en * ∫⁻ x : V, ‖φ x‖ₑ) =
              (ENNReal.ofReal C0 * ENNReal.ofReal ((2 : ℝ) ^ n) * volume (ball (0 : V) 1) *
                (Iψ_en * ∫⁻ x : V, ‖φ x‖ₑ)) *
                ENNReal.ofReal (t ^ (-2 : ℝ)) := fun t ht ↦ by
            have ht0 : 0 < t := hR.trans ht
            rw [Measure.addHaar_ball volume x₀ (by positivity : 0 ≤ 2 * t)]
            have hpow : ENNReal.ofReal (t ^ (-((n : ℝ) + 2))) * ENNReal.ofReal ((2 * t) ^ n) =
                ENNReal.ofReal ((2 : ℝ) ^ n) * ENNReal.ofReal (t ^ (-2 : ℝ)) := by
              rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht0.le _),
                ← ENNReal.ofReal_mul (by positivity)]
              congr 1
              rw [mul_pow, ← Real.rpow_natCast t n]
              calc t ^ (-((n : ℝ) + 2)) * ((2 : ℝ) ^ n * t ^ (n : ℝ))
                  = (2 : ℝ) ^ n * (t ^ (-((n : ℝ) + 2)) * t ^ (n : ℝ)) := by ring
                _ = (2 : ℝ) ^ n * t ^ (-((n : ℝ) + 2) + (n : ℝ)) := by
                    rw [← Real.rpow_add ht0]
                _ = (2 : ℝ) ^ n * t ^ (-2 : ℝ) := by congr 2; ring
            calc ENNReal.ofReal C0 * ENNReal.ofReal (t ^ (-((n : ℝ) + 2))) *
                  (ENNReal.ofReal ((2 * t) ^ n) * volume (ball (0 : V) 1)) *
                  (Iψ_en * ∫⁻ x : V, ‖φ x‖ₑ)
                = ENNReal.ofReal C0 *
                    (ENNReal.ofReal (t ^ (-((n : ℝ) + 2))) * ENNReal.ofReal ((2 * t) ^ n)) *
                    volume (ball (0 : V) 1) * (Iψ_en * ∫⁻ x : V, ‖φ x‖ₑ) := by ring
              _ = ENNReal.ofReal C0 *
                    (ENNReal.ofReal ((2 : ℝ) ^ n) * ENNReal.ofReal (t ^ (-2 : ℝ))) *
                    volume (ball (0 : V) 1) * (Iψ_en * ∫⁻ x : V, ‖φ x‖ₑ) := by rw [hpow]
              _ = _ := by ring
          rw [setLIntegral_congr_fun measurableSet_Ioi hstep]
          have hpow2_m : AEMeasurable (fun t : ℝ ↦ ENNReal.ofReal (t ^ (-2 : ℝ)))
              (volume.restrict (Ioi R)) :=
            (measurable_id.pow_const (-2 : ℝ)).ennreal_ofReal.aemeasurable
          exact lintegral_const_mul'' _ hpow2_m
      _ < ⊤ := by
          have hφ_lt : ∫⁻ x : V, ‖φ x‖ₑ < ⊤ :=
            (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).hasFiniteIntegral
          have hI2 : ∫⁻ t in Ioi R, ENNReal.ofReal (t ^ (-2 : ℝ)) < ⊤ := by
            have hi := integrableOn_Ioi_rpow_of_lt (show (-2 : ℝ) < -1 by norm_num) hR
            refine (lintegral_congr_ae ?_).trans_lt hi.hasFiniteIntegral
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
            rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg (hR.trans ht).le _)]
          exact ENNReal.mul_lt_top
            (ENNReal.mul_lt_top
              (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
                measure_ball_lt_top) (ENNReal.mul_lt_top hIψ_lt hφ_lt)) hI2
  have hswap : ∫ tz, ∫ xy, G tz xy ∂μxy ∂μtz = ∫ xy, ∫ tz, G tz xy ∂μtz ∂μxy :=
    (integral_prod (Function.uncurry G) hG_int).symm.trans
      (integral_prod_symm (Function.uncurry G) hG_int)
  -- Evaluate `(xy outer, tz inner)` to the transpose tail integral.
  have hRHS : (calderonConst V : ℂ)⁻¹ * ∫ xy, ∫ tz, G tz xy ∂μtz ∂μxy =
      ∫ x : V, ∫ y : V, (paraproductKernel b y x - paraproductKernel b y x₀) *
        (1 - (η y : ℂ)) * (φ x : ℂ) := by
    have hslice_ae : ∀ᵐ xy : V × V ∂μxy, Integrable (fun tz : ℝ × V ↦ G tz xy) μtz :=
      ((integrable_prod_iff hG_int.swap.aestronglyMeasurable).mp hG_int.swap).1
    have hinner_ae : ∀ᵐ xy : V × V ∂μxy,
        (calderonConst V : ℂ)⁻¹ * ∫ tz, G tz xy ∂μtz =
          (paraproductKernel b xy.2 xy.1 - paraproductKernel b xy.2 x₀) *
            (1 - (η xy.2 : ℂ)) * (φ xy.1 : ℂ) := by
      filter_upwards [hslice_ae] with ⟨x, y⟩ htz_int
      by_cases hx : x ∈ tsupport (φ : V → ℝ)
      · by_cases hy : y ∈ ball x₀ (2 * R)
        · have h1 : (1 : ℂ) - (η y : ℂ) = 0 := by rw [hη y hy, Complex.ofReal_one, sub_self]
          simp [G, h1]
        · have hxB : dist x x₀ < R := mem_ball.mp (hsupp hx)
          have hyge : 2 * R ≤ dist y x₀ := not_lt.mp (by simpa [mem_ball] using hy)
          have hdyx : R ≤ dist y x := by
            have htri := dist_triangle y x x₀; linarith
          have hdyx₀ : R ≤ dist y x₀ := by linarith
          have hne_yx : y ≠ x := dist_pos.mp (hR.trans_le hdyx)
          have hne_yx₀ : y ≠ x₀ := dist_pos.mp (hR.trans_le hdyx₀)
          rw [integral_prod _ htz_int]
          have hslice : ∀ t ∈ Ioi R, ∫ z : V, G (t, z) (x, y) =
              ((paraproductKernelSlice b t y x / (t : ℂ)) -
                (paraproductKernelSlice b t y x₀ / (t : ℂ))) *
                ((1 - (η y : ℂ)) * (φ x : ℂ)) := fun t ht ↦ by
            have ht0 : 0 < t := hR.trans ht
            rw [paraproductKernelSlice_def, paraproductKernelSlice_def, ← integral_div,
              ← integral_div,
              ← integral_sub
                ((integrable_paraproductKernelSlice_integrand hb ht0 y x).div_const _)
                ((integrable_paraproductKernelSlice_integrand hb ht0 y x₀).div_const _),
              ← integral_mul_const]
            refine integral_congr_ae (.of_forall fun z ↦ ?_)
            dsimp only [G]; push_cast; ring
          rw [setIntegral_congr_fun measurableSet_Ioi hslice, integral_mul_const,
            integral_sub
              ((integrableOn_paraproductKernelSlice_div hb hne_yx).mono_set (Ioi_subset_Ioi hR.le))
              ((integrableOn_paraproductKernelSlice_div hb hne_yx₀).mono_set
                (Ioi_subset_Ioi hR.le)),
            paraproductKernel_eq_setIntegral_Ioi b hR hdyx,
            paraproductKernel_eq_setIntegral_Ioi b hR hdyx₀]
          ring
      · have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
        simp [G, hφ0]
    rw [← integral_const_mul, integral_congr_ae hinner_ae]
    have hint_xy : Integrable (fun xy : V × V ↦
        (paraproductKernel b xy.2 xy.1 - paraproductKernel b xy.2 x₀) *
          (1 - (η xy.2 : ℂ)) * (φ xy.1 : ℂ)) μxy :=
      (hG_int.integral_prod_right.const_mul (calderonConst V : ℂ)⁻¹).congr hinner_ae
    exact integral_prod _ hint_xy
  -- Evaluate `(tz outer, xy inner)` to `-paraproductDistOp hb φ η`.
  have hinner_tz : ∀ tz ∈ Ioi R ×ˢ (univ : Set V), ∫ xy, G tz xy ∂μxy =
      -(calderonQFun tz.1 b tz.2 * calderonPFun tz.1 (fun x ↦ (φ x : ℂ)) tz.2 *
        calderonQFun tz.1 (fun y ↦ (η y : ℂ)) tz.2) / (tz.1 : ℂ) := fun ⟨t, z⟩ htz ↦ by
    have ht : 0 < t := hR.trans htz.1
    have hφ_int : Integrable (fun x : V ↦
        ((calderonPhiT t (z - x) - calderonPhiT t (z - x₀) : ℝ) : ℂ) * (φ x : ℂ)) volume :=
      ((Complex.continuous_ofReal.comp
        (((continuous_calderonPhiT t).comp (continuous_const.sub continuous_id)).sub
          continuous_const)).mul
        (Complex.continuous_ofReal.comp φ.continuous)).integrable_of_hasCompactSupport
        ((φ.hasCompactSupport.comp_left Complex.ofReal_zero).mul_left)
    have hψ_int : Integrable (fun y : V ↦
        (calderonPsiT t (y - z) : ℂ) * (1 - (η y : ℂ))) volume := by
      have hcs : HasCompactSupport
          (fun y : V ↦ (calderonPsiT t (y - z) : ℂ) * (1 - (η y : ℂ))) :=
        HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall z t) fun y hy ↦ by
          by_contra hnot
          have h0 : calderonPsiT t (y - z) = 0 :=
            image_eq_zero_of_notMem_tsupport fun hm ↦ hnot <| by
              have h1 := mem_closedBall_zero_iff.mp (tsupport_calderonPsiT_subset ht hm)
              rw [mem_closedBall, dist_eq_norm]; linarith
          exact hy (by dsimp only; rw [h0, Complex.ofReal_zero, zero_mul])
      exact ((Complex.continuous_ofReal.comp
        ((continuous_calderonPsiT t).comp (continuous_id.sub continuous_const))).mul
        (continuous_const.sub
          (Complex.continuous_ofReal.comp η.continuous))).integrable_of_hasCompactSupport
        hcs
    have hxy_int : Integrable (fun xy : V × V ↦ G (t, z) xy) μxy := by
      have hsep : (fun xy : V × V ↦ G (t, z) xy) = fun xy : V × V ↦
          (calderonQFun t b z / (t : ℂ)) *
            ((((calderonPhiT t (z - xy.1) - calderonPhiT t (z - x₀) : ℝ) : ℂ) *
              (φ xy.1 : ℂ)) *
              ((calderonPsiT t (xy.2 - z) : ℂ) * (1 - (η xy.2 : ℂ)))) := by
        ext ⟨x, y⟩; dsimp only [G]; ring
      rw [hsep]
      exact (hφ_int.mul_prod hψ_int).const_mul _
    rw [integral_prod _ hxy_int]
    have hQη : ∫ y : V, (calderonPsiT t (y - z) : ℂ) * (1 - (η y : ℂ)) =
        -calderonQFun t (fun y ↦ (η y : ℂ)) z := by
      have hψ_i1 : Integrable (fun y : V ↦ (calderonPsiT t (z - y) : ℂ)) volume := by
        have hcs : HasCompactSupport (fun y : V ↦ (calderonPsiT t (z - y) : ℂ)) :=
          HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall z t) fun y hy ↦ by
            by_contra hnot
            have h0 : calderonPsiT t (z - y) = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦
              hnot <| by
                have h1 := mem_closedBall_zero_iff.mp (tsupport_calderonPsiT_subset ht hm)
                rw [mem_closedBall, dist_comm, dist_eq_norm]; linarith
            exact hy (by dsimp only; rw [h0, Complex.ofReal_zero])
        exact (Complex.continuous_ofReal.comp
          ((continuous_calderonPsiT t).comp
            (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport hcs
      have hψ_i2 : Integrable
          (fun y : V ↦ (calderonPsiT t (z - y) : ℂ) * (η y : ℂ)) volume :=
        ((Complex.continuous_ofReal.comp
          ((continuous_calderonPsiT t).comp (continuous_const.sub continuous_id))).mul
          (Complex.continuous_ofReal.comp η.continuous)).integrable_of_hasCompactSupport
          ((η.hasCompactSupport.comp_left Complex.ofReal_zero).mul_left)
      have hsub : (fun y : V ↦ (calderonPsiT t (y - z) : ℂ) * (1 - (η y : ℂ))) =
          fun y : V ↦
            (calderonPsiT t (z - y) : ℂ) - (calderonPsiT t (z - y) : ℂ) * (η y : ℂ) := by
        ext y
        rw [show y - z = -(z - y) by abel, calderonPsiT_neg]; ring
      rw [hsub, integral_sub hψ_i1 hψ_i2, calderonQFun_apply, integral_complex_ofReal,
        integral_sub_left_eq_self (calderonPsiT t) volume z, integral_calderonPsiT ht,
        Complex.ofReal_zero, zero_sub]
    have heq_x : ∀ x : V, ∫ y : V, G (t, z) (x, y) =
        (calderonQFun t b z / (t : ℂ)) *
          (((calderonPhiT t (z - x) - calderonPhiT t (z - x₀) : ℝ) : ℂ) * (φ x : ℂ)) *
          (-calderonQFun t (fun y ↦ (η y : ℂ)) z) := fun x ↦ by
      rw [← hQη, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only [G]; ring
    simp_rw [heq_x]
    rw [integral_mul_const, integral_const_mul]
    have hPφ : ∫ x : V,
        ((calderonPhiT t (z - x) - calderonPhiT t (z - x₀) : ℝ) : ℂ) * (φ x : ℂ) =
        calderonPFun t (fun x ↦ (φ x : ℂ)) z := by
      have hi1 : Integrable (fun x : V ↦ (calderonPhiT t (z - x) : ℂ) * (φ x : ℂ)) volume :=
        ((Complex.continuous_ofReal.comp
          ((continuous_calderonPhiT t).comp (continuous_const.sub continuous_id))).mul
          (Complex.continuous_ofReal.comp φ.continuous)).integrable_of_hasCompactSupport
          ((φ.hasCompactSupport.comp_left Complex.ofReal_zero).mul_left)
      have hi2 : Integrable
          (fun x : V ↦ (calderonPhiT t (z - x₀) : ℂ) * (φ x : ℂ)) volume :=
        (Complex.continuous_ofReal.comp φ.continuous).integrable_of_hasCompactSupport
          (φ.hasCompactSupport.comp_left Complex.ofReal_zero) |>.const_mul _
      have hsub : (fun x : V ↦
          ((calderonPhiT t (z - x) - calderonPhiT t (z - x₀) : ℝ) : ℂ) * (φ x : ℂ)) =
          fun x : V ↦ (calderonPhiT t (z - x) : ℂ) * (φ x : ℂ) -
            (calderonPhiT t (z - x₀) : ℂ) * (φ x : ℂ) := by ext x; push_cast; ring
      rw [hsub, integral_sub hi1 hi2, integral_const_mul, integral_complex_ofReal, hmean,
        Complex.ofReal_zero, mul_zero, sub_zero, calderonPFun_apply]
    rw [hPφ]; ring
  set g_main : ℝ → ℂ := fun t ↦
    (∫ z : V, calderonQFun t b z * calderonPFun t (fun x ↦ (φ x : ℂ)) z *
      calderonQFun t (fun y ↦ (η y : ℂ)) z) / (t : ℂ)
  have hg_zero : ∀ t : ℝ, 0 < t → t < R → g_main t = 0 := fun t ht0 hlt ↦ by
    dsimp only [g_main]
    have hzero : ∀ z : V, calderonQFun t b z * calderonPFun t (fun x ↦ (φ x : ℂ)) z *
        calderonQFun t (fun y ↦ (η y : ℂ)) z = 0 := fun z ↦ by
      by_cases hP : calderonPFun t (fun x ↦ (φ x : ℂ)) z = 0
      · rw [hP, mul_zero, zero_mul]
      · have hex_x : ∃ x ∈ tsupport (φ : V → ℝ), ‖z - x‖ ≤ t / 2 := by
          by_contra hno; push Not at hno
          apply hP; rw [calderonPFun_apply]
          have hvan : ∀ x : V, (calderonPhiT t (z - x) : ℂ) * (φ x : ℂ) = 0 := fun x ↦ by
            by_cases hx : x ∈ tsupport (φ : V → ℝ)
            · have hnot : z - x ∉ tsupport (calderonPhiT (V := V) t) := fun hm ↦ by
                have h1 := mem_closedBall_zero_iff.mp (tsupport_calderonPhiT_subset ht0 hm)
                linarith [hno x hx]
              rw [image_eq_zero_of_notMem_tsupport hnot, Complex.ofReal_zero, zero_mul]
            · rw [image_eq_zero_of_notMem_tsupport hx, Complex.ofReal_zero, mul_zero]
          simp_rw [hvan]; exact integral_zero _ _
        obtain ⟨x, hx, hzx⟩ := hex_x
        have hxB : dist x x₀ < R := mem_ball.mp (hsupp hx)
        have hQ0 : calderonQFun t (fun y ↦ (η y : ℂ)) z = 0 := by
          rw [calderonQFun_apply]
          have heq : ∀ y : V, (calderonPsiT t (z - y) : ℂ) * (η y : ℂ) =
              (calderonPsiT t (z - y) : ℂ) := fun y ↦ by
            by_cases hy : z - y ∈ tsupport (calderonPsiT (V := V) t)
            · have hzy := mem_closedBall_zero_iff.mp (tsupport_calderonPsiT_subset ht0 hy)
              have hyB : y ∈ ball x₀ (2 * R) := by
                rw [mem_ball]
                have htri1 := dist_triangle y z x₀
                have htri2 := dist_triangle z x x₀
                rw [dist_comm y z, dist_eq_norm z y] at htri1
                rw [dist_eq_norm z x] at htri2
                linarith
              rw [hη y hyB, Complex.ofReal_one, mul_one]
            · rw [image_eq_zero_of_notMem_tsupport hy, Complex.ofReal_zero, zero_mul]
          simp_rw [heq]
          rw [integral_complex_ofReal, integral_sub_left_eq_self (calderonPsiT t) volume z,
            integral_calderonPsiT ht0, Complex.ofReal_zero]
        rw [hQ0, mul_zero]
    simp_rw [hzero]
    rw [integral_zero, zero_div]
  have hLHS : (calderonConst V : ℂ)⁻¹ * ∫ tz, ∫ xy, G tz xy ∂μxy ∂μtz =
      -paraproductDistOp hb φ η := by
    have htz_eq : ∫ tz, ∫ xy, G tz xy ∂μxy ∂μtz =
        ∫ tz, -(calderonQFun tz.1 b tz.2 * calderonPFun tz.1 (fun x ↦ (φ x : ℂ)) tz.2 *
          calderonQFun tz.1 (fun y ↦ (η y : ℂ)) tz.2) / (tz.1 : ℂ) ∂μtz := by
      refine integral_congr_ae ?_
      rw [hμtz_eq]
      filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)] with tz htz
      exact hinner_tz tz htz
    have htz_int : Integrable (fun tz : ℝ × V ↦
        -(calderonQFun tz.1 b tz.2 * calderonPFun tz.1 (fun x ↦ (φ x : ℂ)) tz.2 *
          calderonQFun tz.1 (fun y ↦ (η y : ℂ)) tz.2) / (tz.1 : ℂ)) μtz := by
      refine hG_int.integral_prod_left.congr ?_
      rw [hμtz_eq]
      filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)] with tz htz
      exact hinner_tz tz htz
    rw [htz_eq, integral_prod _ htz_int]
    have hdiv_t : ∫ t in Ioi R, ∫ z : V,
        -(calderonQFun t b z * calderonPFun t (fun x ↦ (φ x : ℂ)) z *
          calderonQFun t (fun y ↦ (η y : ℂ)) z) / (t : ℂ) =
        -∫ t in Ioi R, g_main t := by
      rw [← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      dsimp only [g_main]
      rw [integral_div, integral_neg, neg_div]
    rw [hdiv_t]
    have hIoi : ∫ t in Ioi R, g_main t = ∫ t in Ioi (0 : ℝ), g_main t := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
      refine integral_congr_ae ?_
      have hne : ∀ᵐ t : ℝ ∂volume, t ≠ R := by rw [ae_iff]; simp
      filter_upwards [hne] with t htR
      by_cases ht0 : 0 < t
      · by_cases hgt : R < t
        · rw [indicator_of_mem hgt, indicator_of_mem ht0]
        · rw [indicator_of_notMem hgt, indicator_of_mem ht0,
            hg_zero t ht0 (lt_of_le_of_ne (not_lt.mp hgt) htR)]
      · rw [indicator_of_notMem (fun h : R < t ↦ ht0 (hR.trans h)), indicator_of_notMem ht0]
    rw [hIoi, mul_neg, ← paraproductDistOp_eq_integral hb φ η]
  have htail : ∫ x : V, ∫ y : V, (paraproductKernel b y x - paraproductKernel b y x₀) *
      (1 - (η y : ℂ)) * (φ x : ℂ) = -paraproductDistOp hb φ η := by
    rw [← hRHS, ← hswap, hLHS]
  rw [htail, add_neg_cancel]

/-- The continuous wavelet paraproduct satisfies `Π_b^t(1) = 0 ∈ BMO`. -/
theorem hasTransposeT1InBMO_paraproductDistOp {b : V → ℂ} (hb : TauCeti.MemBMO b volume) :
    HasTransposeT1InBMO (paraproductDistOp hb) (paraproductKernel b) :=
  ⟨0, TauCeti.memBMO_zero, fun φ η x₀ R hR hmean hsupp hη ↦ by
    simpa only [Pi.zero_apply, zero_mul, integral_zero] using
      paraproductDistOp_transpose_t1_eq hb φ η x₀ R hR hmean hsupp hη⟩

end ParaproductTransposeT1

section DavidJourneZeroReduction

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [Nontrivial V] [MeasurableSpace V] [BorelSpace V]

/-- Off-diagonal kernel representation of the transpose paraproduct `Π_b^t` by the swapped kernel
`(x, y) ↦ paraproductKernel b y x`. -/
theorem hasOffDiagonalKernelRep_paraproductTransposeDistOp {b : V → ℂ}
    (hb : TauCeti.MemBMO b volume) :
    HasOffDiagonalKernelRep (paraproductTransposeDistOp (paraproductOp hb))
      (fun x y ↦ paraproductKernel b y x) := by
  intro φ ψ hdisj
  rw [paraproductTransposeDistOp_apply, ← paraproductDistOp_apply hb ψ φ,
    hasOffDiagonalKernelRep_paraproductDistOp hb ψ φ hdisj.symm]
  obtain ⟨C₀, C, hK⟩ := isStandardCZKernel_paraproductKernel hb
  have hint := czKernel_offDiagonal_integrable hK hdisj.symm
  rw [integral_integral_swap hint]
  refine integral_congr_ae (.of_forall fun x ↦ integral_congr_ae (.of_forall fun y ↦ ?_))
  dsimp only; ring

/-- Exact `T(1) = 0` cutoff-pairing identity for the transpose paraproduct `Π_b^t`. -/
theorem paraproductTransposeDistOp_t1_eq {b : V → ℂ} (hb : TauCeti.MemBMO b volume)
    (ψ η : 𝓓((⊤ : Opens V), ℝ)) (x₀ : V) (R : ℝ) (hR : 0 < R)
    (hmean : ∫ x : V, ψ x = 0) (hsupp : tsupport (ψ : V → ℝ) ⊆ ball x₀ R)
    (hη : ∀ x ∈ ball x₀ (2 * R), η x = 1) :
    (0 : ℂ) = paraproductTransposeDistOp (paraproductOp hb) η ψ +
      ∫ x : V, ∫ y : V, (paraproductKernel b y x - paraproductKernel b y x₀) *
        (1 - (η y : ℂ)) * (ψ x : ℂ) := by
  rw [paraproductTransposeDistOp_apply, ← paraproductDistOp_apply hb ψ η]
  exact paraproductDistOp_transpose_t1_eq hb ψ η x₀ R hR hmean hsupp hη

/-- Exact `T^t(1) = b` cutoff-pairing identity for the transpose paraproduct `Π_b^t`. -/
theorem paraproductTransposeDistOp_transpose_t1_eq {b : V → ℂ} (hb : TauCeti.MemBMO b volume)
    (φ η : 𝓓((⊤ : Opens V), ℝ)) (x₀ : V) (R : ℝ) (hR : 0 < R)
    (hmean : ∫ x : V, φ x = 0) (hsupp : tsupport (φ : V → ℝ) ⊆ ball x₀ R)
    (hη : ∀ x ∈ ball x₀ (2 * R), η x = 1) :
    ∫ x : V, b x * (φ x : ℂ) = paraproductTransposeDistOp (paraproductOp hb) φ η +
      ∫ x : V, ∫ y : V, (paraproductKernel b x y - paraproductKernel b x₀ y) *
        (1 - (η y : ℂ)) * (φ x : ℂ) := by
  rw [paraproductTransposeDistOp_apply, ← paraproductDistOp_apply hb η φ]
  exact paraproductDistOp_t1_eq hb φ η x₀ R hR hmean hsupp hη

/-- **Reduction to `T₀(1) = T₀^t(1) = 0`**: subtracting the two `L²`-bounded paraproducts
`Π_{b₁}` and `Π_{b₂}^t` reduces any David–Journé operator `(T, K)` to `(T₀, K₀)` with a
standard Calderón–Zygmund kernel of exponent `δ₀ = min δ (1 / 2) ∈ (0, 1 / 2]`, off-diagonal
kernel representation, weak boundedness property, and `T₀(1) = 0`, `T₀^t(1) = 0`. -/
theorem david_journe_reduce_to_zero_T1
    (T : 𝓓((⊤ : Opens V), ℝ) →L[ℝ] 𝓓'((⊤ : Opens V), ℂ))
    {K : V → V → ℂ} {C₀ C : ℝ≥0} {δ : ℝ}
    (hK : IsStandardCZKernel K C₀ C δ)
    (hrep : HasOffDiagonalKernelRep T K)
    (hwbp : HasWeakBoundednessProperty T)
    (hT1 : HasT1InBMO T K)
    (hT1t : HasTransposeT1InBMO T K) :
    ∃ (T₀ : 𝓓((⊤ : Opens V), ℝ) →L[ℝ] 𝓓'((⊤ : Opens V), ℂ))
      (K₀ : V → V → ℂ) (C₀' C' : ℝ≥0) (δ' : ℝ)
      (P : Lp ℂ 2 (volume : Measure V) →L[ℂ] Lp ℂ 2 (volume : Measure V)),
      0 < δ' ∧ δ' ≤ (1 / 2 : ℝ) ∧
      IsStandardCZKernel K₀ C₀' C' δ' ∧
      HasOffDiagonalKernelRep T₀ K₀ ∧
      HasWeakBoundednessProperty T₀ ∧
      (∀ (ψ η : 𝓓((⊤ : Opens V), ℝ)) (x₀ : V) (R : ℝ), 0 < R →
        ∫ x : V, ψ x = 0 → tsupport (ψ : V → ℝ) ⊆ ball x₀ R →
        (∀ x ∈ ball x₀ (2 * R), η x = 1) →
        T₀ η ψ + ∫ x : V, ∫ y : V,
          (K₀ x y - K₀ x₀ y) * (1 - (η y : ℂ)) * (ψ x : ℂ) = 0) ∧
      (∀ (φ η : 𝓓((⊤ : Opens V), ℝ)) (x₀ : V) (R : ℝ), 0 < R →
        ∫ x : V, φ x = 0 → tsupport (φ : V → ℝ) ⊆ ball x₀ R →
        (∀ x ∈ ball x₀ (2 * R), η x = 1) →
        T₀ φ η + ∫ x : V, ∫ y : V,
          (K₀ y x - K₀ y x₀) * (1 - (η y : ℂ)) * (φ x : ℂ) = 0) ∧
      (∀ φ ψ : 𝓓((⊤ : Opens V), ℝ),
        T φ ψ = T₀ φ ψ + ∫ x : V, P (testFunctionToLpComplex φ) x * (ψ x : ℂ)) := by
  rcases hT1 with ⟨b₁, hb₁, hT1_eq⟩
  rcases hT1t with ⟨b₂, hb₂, hT1t_eq⟩
  obtain ⟨C01, C1, hK1⟩ := isStandardCZKernel_paraproductKernel hb₁
  obtain ⟨C02, C2, hK2⟩ := isStandardCZKernel_paraproductKernel hb₂
  set T₁ := paraproductDistOp hb₁
  set T₂ := paraproductTransposeDistOp (paraproductOp hb₂)
  set T₀ : 𝓓((⊤ : Opens V), ℝ) →L[ℝ] 𝓓'((⊤ : Opens V), ℂ) := T - T₁ - T₂
  set K₁ : V → V → ℂ := paraproductKernel b₁
  set K₂ : V → V → ℂ := fun x y ↦ paraproductKernel b₂ y x
  set K₀ : V → V → ℂ := fun x y ↦ K x y - K₁ x y - K₂ x y
  set P : Lp ℂ 2 (volume : Measure V) →L[ℂ] Lp ℂ 2 (volume : Measure V) :=
    paraproductOp hb₁ + paraproductTransposeOp (paraproductOp hb₂)
  set δ' : ℝ := min δ (1 / 2)
  have hδ : 0 < δ := hK.2.2.1
  have hδ'_pos : 0 < δ' := lt_min hδ (by norm_num)
  have hδ'_le_half : δ' ≤ 1 / 2 := min_le_right _ _
  have hδ'_le_one : δ' ≤ 1 := hδ'_le_half.trans (by norm_num)
  have hK_δ' : IsStandardCZKernel K C₀ C δ' := hK.mono_exponent hδ'_pos (min_le_left _ _)
  have hK1_δ' : IsStandardCZKernel K₁ C01 C1 δ' := hK1.mono_exponent hδ'_pos hδ'_le_one
  have hK2_δ' : IsStandardCZKernel K₂ C02 C2 δ' := hK2.swap.mono_exponent hδ'_pos hδ'_le_one
  have hK₀ : IsStandardCZKernel K₀ (C₀ + C01 + C02) (C + C1 + C2) δ' :=
    (hK_δ'.sub hK1_δ').sub hK2_δ'
  have hrep₀ : HasOffDiagonalKernelRep T₀ K₀ := by
    intro φ ψ hdisj
    have h0 := hrep φ ψ hdisj
    have h1 := hasOffDiagonalKernelRep_paraproductDistOp hb₁ φ ψ hdisj
    have h2 := hasOffDiagonalKernelRep_paraproductTransposeDistOp hb₂ φ ψ hdisj
    have hi_pair : Integrable (fun p : V × V ↦ K₀ p.1 p.2 * (φ p.2 : ℂ) * (ψ p.1 : ℂ))
        ((volume : Measure V).prod (volume : Measure V)) :=
      czKernel_offDiagonal_integrable hK₀ hdisj
    have hsub_pair : ∫ x : V, ∫ y : V, K₀ x y * (φ y : ℂ) * (ψ x : ℂ) =
        (∫ x : V, ∫ y : V, K x y * (φ y : ℂ) * (ψ x : ℂ)) -
          (∫ x : V, ∫ y : V, K₁ x y * (φ y : ℂ) * (ψ x : ℂ)) -
          (∫ x : V, ∫ y : V, K₂ x y * (φ y : ℂ) * (ψ x : ℂ)) := by
      have hi_all := czKernel_offDiagonal_integrable hK_δ' hdisj
      have hi1_all := czKernel_offDiagonal_integrable hK1_δ' hdisj
      have hi2_all := czKernel_offDiagonal_integrable hK2_δ' hdisj
      have hsub1 := integral_sub hi_all hi1_all
      have hsub2 := integral_sub (hi_all.sub hi1_all) hi2_all
      dsimp only [Pi.sub_apply] at hsub2
      rw [← integral_prod _ hi_pair, ← integral_prod _ hi_all,
        ← integral_prod _ hi1_all, ← integral_prod _ hi2_all, ← hsub1, ← hsub2]
      refine integral_congr_ae (.of_forall fun p ↦ ?_)
      dsimp only [K₀]; ring
    have hT0 : T₀ φ ψ = T φ ψ - T₁ φ ψ - T₂ φ ψ := rfl
    rw [hT0, h0, h1, h2, hsub_pair]
  have hwbp₀ : HasWeakBoundednessProperty T₀ :=
    (hwbp.sub (hasWeakBoundednessProperty_paraproductDistOp hb₁)).sub
      (hasWeakBoundednessProperty_paraproductTransposeDistOp (paraproductOp hb₂))
  have hT0_1 : ∀ (ψ η : 𝓓((⊤ : Opens V), ℝ)) (x₀ : V) (R : ℝ), 0 < R →
      ∫ x : V, ψ x = 0 → tsupport (ψ : V → ℝ) ⊆ ball x₀ R →
      (∀ x ∈ ball x₀ (2 * R), η x = 1) →
      T₀ η ψ +
        ∫ x : V, ∫ y : V, (K₀ x y - K₀ x₀ y) * (1 - (η y : ℂ)) * (ψ x : ℂ) = 0 := by
    intro ψ η x₀ R hR hmean hsupp hη
    have e0 := hT1_eq ψ η x₀ R hR hmean hsupp hη
    have e1 := paraproductDistOp_t1_eq hb₁ ψ η x₀ R hR hmean hsupp hη
    have e2 := paraproductTransposeDistOp_t1_eq hb₂ ψ η x₀ R hR hmean hsupp hη
    have hi0 := czKernel_tail_integrable hK_δ' hR hsupp hη
    have hi1 := czKernel_tail_integrable hK1_δ' hR hsupp hη
    have hi2 := czKernel_tail_integrable hK2_δ' hR hsupp hη
    have htail_sub :
        ∫ x : V, ∫ y : V, (K₀ x y - K₀ x₀ y) * (1 - (η y : ℂ)) * (ψ x : ℂ) =
        (∫ x : V, ∫ y : V, (K x y - K x₀ y) * (1 - (η y : ℂ)) * (ψ x : ℂ)) -
          (∫ x : V, ∫ y : V, (K₁ x y - K₁ x₀ y) * (1 - (η y : ℂ)) * (ψ x : ℂ)) -
          (∫ x : V, ∫ y : V, (K₂ x y - K₂ x₀ y) * (1 - (η y : ℂ)) * (ψ x : ℂ)) := by
      have hinner : ∀ x : V,
          ∫ y : V, (K₀ x y - K₀ x₀ y) * (1 - (η y : ℂ)) * (ψ x : ℂ) =
            (∫ y : V, (K x y - K x₀ y) * (1 - (η y : ℂ)) * (ψ x : ℂ)) -
              (∫ y : V, (K₁ x y - K₁ x₀ y) * (1 - (η y : ℂ)) * (ψ x : ℂ)) -
              (∫ y : V, (K₂ x y - K₂ x₀ y) * (1 - (η y : ℂ)) * (ψ x : ℂ)) := fun x ↦ by
        have hs1 := integral_sub (hi0.1 x) (hi1.1 x)
        have hs2 := integral_sub ((hi0.1 x).sub (hi1.1 x)) (hi2.1 x)
        dsimp only [Pi.sub_apply] at hs2
        rw [← hs1, ← hs2]
        refine integral_congr_ae (.of_forall fun y ↦ ?_)
        dsimp only [K₀]; ring
      simp_rw [hinner]
      have ho1 := integral_sub hi0.2 hi1.2
      have ho2 := integral_sub (hi0.2.sub hi1.2) hi2.2
      dsimp only [Pi.sub_apply] at ho2
      rw [ho2, ho1]
    have hT0 : T₀ η ψ = T η ψ - T₁ η ψ - T₂ η ψ := rfl
    rw [hT0, htail_sub]
    linear_combination e1 - e0 + e2
  have hT0_1t : ∀ (φ η : 𝓓((⊤ : Opens V), ℝ)) (x₀ : V) (R : ℝ), 0 < R →
      ∫ x : V, φ x = 0 → tsupport (φ : V → ℝ) ⊆ ball x₀ R →
      (∀ x ∈ ball x₀ (2 * R), η x = 1) →
      T₀ φ η +
        ∫ x : V, ∫ y : V, (K₀ y x - K₀ y x₀) * (1 - (η y : ℂ)) * (φ x : ℂ) = 0 := by
    intro φ η x₀ R hR hmean hsupp hη
    have e0 := hT1t_eq φ η x₀ R hR hmean hsupp hη
    have e1 := paraproductDistOp_transpose_t1_eq hb₁ φ η x₀ R hR hmean hsupp hη
    have e2 := paraproductTransposeDistOp_transpose_t1_eq hb₂ φ η x₀ R hR hmean hsupp hη
    have hi0 := czKernel_tail_integrable hK_δ'.swap hR hsupp hη
    have hi1 := czKernel_tail_integrable hK1_δ'.swap hR hsupp hη
    have hi2 := czKernel_tail_integrable hK2_δ'.swap hR hsupp hη
    have htail_sub :
        ∫ x : V, ∫ y : V, (K₀ y x - K₀ y x₀) * (1 - (η y : ℂ)) * (φ x : ℂ) =
        (∫ x : V, ∫ y : V, (K y x - K y x₀) * (1 - (η y : ℂ)) * (φ x : ℂ)) -
          (∫ x : V, ∫ y : V, (K₁ y x - K₁ y x₀) * (1 - (η y : ℂ)) * (φ x : ℂ)) -
          (∫ x : V, ∫ y : V, (K₂ y x - K₂ y x₀) * (1 - (η y : ℂ)) * (φ x : ℂ)) := by
      have hinner : ∀ x : V,
          ∫ y : V, (K₀ y x - K₀ y x₀) * (1 - (η y : ℂ)) * (φ x : ℂ) =
            (∫ y : V, (K y x - K y x₀) * (1 - (η y : ℂ)) * (φ x : ℂ)) -
              (∫ y : V, (K₁ y x - K₁ y x₀) * (1 - (η y : ℂ)) * (φ x : ℂ)) -
              (∫ y : V, (K₂ y x - K₂ y x₀) * (1 - (η y : ℂ)) * (φ x : ℂ)) := fun x ↦ by
        have hs1 := integral_sub (hi0.1 x) (hi1.1 x)
        have hs2 := integral_sub ((hi0.1 x).sub (hi1.1 x)) (hi2.1 x)
        dsimp only [Pi.sub_apply] at hs2
        rw [← hs1, ← hs2]
        refine integral_congr_ae (.of_forall fun y ↦ ?_)
        dsimp only [K₀]; ring
      simp_rw [hinner]
      have ho1 := integral_sub hi0.2 hi1.2
      have ho2 := integral_sub (hi0.2.sub hi1.2) hi2.2
      dsimp only [Pi.sub_apply] at ho2
      rw [ho2, ho1]
    have hT0 : T₀ φ η = T φ η - T₁ φ η - T₂ φ η := rfl
    rw [hT0, htail_sub]
    linear_combination e2 - e0 + e1
  have hsplit : ∀ φ ψ : 𝓓((⊤ : Opens V), ℝ),
      T φ ψ =
        T₀ φ ψ + ∫ x : V, P (testFunctionToLpComplex φ) x * (ψ x : ℂ) := fun φ ψ ↦ by
    have hP : ∫ x : V, P (testFunctionToLpComplex φ) x * (ψ x : ℂ) =
        T₁ φ ψ + T₂ φ ψ := by
      rw [← inner_testFunctionToLpComplex ψ (P (testFunctionToLpComplex φ))]
      have hadd : P (testFunctionToLpComplex φ) =
          paraproductOp hb₁ (testFunctionToLpComplex φ) +
            paraproductTransposeOp (paraproductOp hb₂) (testFunctionToLpComplex φ) := rfl
      rw [hadd, inner_add_right, inner_testFunctionToLpComplex, inner_testFunctionToLpComplex,
        ← paraproductDistOp_apply hb₁ φ ψ,
        ← paraproductTransposeDistOp_eq_lpToDistribution (paraproductOp hb₂) φ ψ]
    have hT0 : T₀ φ ψ = T φ ψ - T₁ φ ψ - T₂ φ ψ := rfl
    rw [hT0, hP]; ring
  exact ⟨T₀, K₀, C₀ + C01 + C02, C + C1 + C2, δ', P, hδ'_pos, hδ'_le_half, hK₀,
    hrep₀, hwbp₀, hT0_1, hT0_1t, hsplit⟩

end DavidJourneZeroReduction

end MeasureTheory

end

