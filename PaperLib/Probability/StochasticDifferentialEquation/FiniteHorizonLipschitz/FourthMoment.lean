module

public import PaperLib.Probability.StochasticDifferentialEquation.FiniteHorizonLipschitz.Moments

import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.FourthMoment
import TauCeti.Analysis.ODE.Gronwall

/-!
# A Priori $L^4$ Moment Propagation for Lipschitz Itô SDEs

This module establishes the fourth-moment propagation bound for multidimensional Lipschitz Itô
stochastic differential equations
$$\mathrm{d}X_t = b(X_t)\,\mathrm{d}t + \sigma(X_t)\,\mathrm{d}B_t, \qquad X_0 = \xi,$$
on a raw filtered probability space $(\Omega, \mathcal{F}, (\mathcal{F}_t)_{t \ge 0}, P)$:

1. **Uniform $L^4$ bound on the ball-exit localization sequence
   (`ProbabilityTheory.exists_ball_stopped_seq_L4`)**: combines the ball-exit localization sequence
   (`exists_ball_stopped_seq_of_solvesMultidimItoSDE`), the $p = 4$ Burkholder–Davis–Gundy
   inequality (`integral_pow_four_indepMultiIto_sub_le`), fourth-power Hölder bounds
   (`pow_four_setIntegral_Ioc_le_of_le`), and Grönwall's inequality
   (`TauCeti.le_mul_exp_of_le_add_mul_integral`) to bound $\sup_{R \in \mathbb{N}} \sup_{t \le T}
   \mathbb{E}[\lVert X^{(R)}_t\rVert^4] \le C_4$.
2. **A priori $L^4$ moment propagation
   (`ProbabilityTheory.integral_pow_four_le_of_solvesMultidimItoSDE`)**: passes to the limit
   $R \to \infty$ via Fatou's lemma (`lintegral_liminf_le`) to show
   $\sup_{t \le T} \mathbb{E}[\lVert X_t\rVert^4] \le C_4$.

## Main declarations

* `ProbabilityTheory.exists_ball_stopped_seq_L4`
* `ProbabilityTheory.integral_pow_four_le_of_solvesMultidimItoSDE`

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology Matrix

namespace ProbabilityTheory

local notation3 "Euc(" k ")" => EuclideanSpace ℝ (Fin k)

/-! ### Uniform $L^4$ bound on the ball-exit localization sequence -/

section BallStoppedL4

/-- Ball-exit stopping localization sequence on `ℱ.ambientNullAugmentation P` equipped with a
uniform $L^4(P)$ bound $\sup_{R \in \mathbb{N}} \sup_{t \le T} \mathbb{E}[\lVert X^{(R)}_t\rVert^4]
\le C_4$. -/
theorem exists_ball_stopped_seq_L4
    {d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ j : Fin m, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {T : ℝ≥0} {X₀ : Ω → Euc(d)} {b : Euc(d) → Euc(d)}
    {σ : Euc(d) → Matrix (Fin d) (Fin m) ℝ} {X : ℝ≥0 → Ω → Euc(d)} {L : ℝ}
    (hX : SolvesMultidimItoSDE hB T X₀ b σ X)
    (hcoeff : IsMultidimLipschitzCoeff b σ L)
    (hX₀_meas : Measurable[ℱ 0] X₀)
    (hX₀_L4 : MemLp (fun ω ↦ ‖X₀ ω‖) 4 P) :
    let 𝒢 := ℱ.ambientNullAugmentation P
    let hB' : IsFilteredIndepPreBrownian 𝒢 B P :=
      IsFilteredIndepPreBrownian.ambientNullAugmentation hB
    ∃ (C₄ : ℝ) (X_R : ℕ → ℝ≥0 → Ω → Euc(d)) (X₀_R : ℕ → Ω → Euc(d))
      (b_R : ℕ → Fin d → ℝ≥0 → Ω → ℝ) (σ_R : ℕ → Fin d → Fin m → ℝ≥0 → Ω → ℝ),
      0 ≤ C₄ ∧
      (∀ R, StronglyAdapted 𝒢 (X_R R)) ∧
      (∀ R ω, Continuous (fun t ↦ X_R R t ω)) ∧
      (∀ R s ω, ‖X_R R s ω‖ ≤ (R : ℝ) + 1) ∧
      (∀ R ω, ‖X₀_R R ω‖ ≤ ‖X₀ ω‖) ∧
      (∀ R, ∃ M : ℝ, 0 ≤ M ∧
        (∀ i s ω, |b_R R i s ω| ≤ M) ∧ (∀ i j s ω, |σ_R R i j s ω| ≤ M)) ∧
      (∀ R i, IsMultiItoProcess 𝒢 B P
        (IsFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal hB' ·)
        (stoppedCoordProcess T (X_R R) i) (fun ω ↦ (X₀_R R ω).ofLp i)
        (fun s ω ↦ if s ≤ T then b_R R i s ω else 0)
        (fun j s ω ↦ if s ≤ T then σ_R R i j s ω else 0)) ∧
      (∀ R, ∀ s ≤ T, ∀ ω,
        (∑ i : Fin d, (b_R R i s ω) ^ 2 ≤ 2 * ‖b 0‖ ^ 2 + 2 * L ^ 2 * ‖X_R R s ω‖ ^ 2) ∧
        (∑ i : Fin d, ∑ j : Fin m, (σ_R R i j s ω) ^ 2 ≤
          2 * sdeFrobeniusSq (σ 0) + 2 * L ^ 2 * ‖X_R R s ω‖ ^ 2)) ∧
      (∀ R, ∀ t ≤ T, ∫ ω, ‖X_R R t ω‖ ^ 4 ∂P ≤ C₄) ∧
      (∀ᵐ ω ∂P, ∀ t ≤ T, Tendsto (fun R : ℕ ↦ X_R R t ω) atTop (𝓝 (X t ω))) := by
  have := hB.isProbabilityMeasure
  let 𝒢 := ℱ.ambientNullAugmentation P
  let hB' : IsFilteredIndepPreBrownian 𝒢 B P :=
    IsFilteredIndepPreBrownian.ambientNullAugmentation hB
  have hX₀_L2 : MemLp (fun ω ↦ ‖X₀ ω‖) 2 P := hX₀_L4.mono_exponent (by norm_num)
  have hX₀_pow4_int : Integrable (fun ω ↦ ‖X₀ ω‖ ^ 4) P := by
    have h := hX₀_L4.integrable_norm_rpow (by norm_num) ENNReal.ofNat_ne_top
    refine h.congr (.of_forall fun ω ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofNat, Real.norm_of_nonneg (norm_nonneg _),
      show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
  obtain ⟨X_R, X₀_R, b_R, σ_R, hXR_sa, hXR_cont, hXR_norm, hX0R_norm, hMbdd, hMulti, hgrowth,
    hlim⟩ :=
    exists_ball_stopped_seq_of_solvesMultidimItoSDE hB hB_cont hX hcoeff hX₀_meas hX₀_L2
  let c₄ : ℝ := 27 * (d : ℝ) * (∫ ω, ‖X₀ ω‖ ^ 4 ∂P) +
    216 * (d : ℝ) * ((T : ℝ) ^ 3 + 36 * (T : ℝ)) *
      (‖b 0‖ ^ 4 + (sdeFrobeniusSq (σ 0)) ^ 2) * (T : ℝ)
  let K₄ : ℝ := 216 * (d : ℝ) * ((T : ℝ) ^ 3 + 36 * (T : ℝ)) * L ^ 4
  have hc₄_nn : 0 ≤ c₄ := by
    have h1 : 0 ≤ ∫ ω, ‖X₀ ω‖ ^ 4 ∂P := integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 4
    have hfr : 0 ≤ sdeFrobeniusSq (σ 0) := sdeFrobeniusSq_nonneg _
    positivity
  have hK₄_nn : 0 ≤ K₄ := by positivity
  let C₄ : ℝ := c₄ * Real.exp (K₄ * (T : ℝ))
  have hC40 : 0 ≤ C₄ := mul_nonneg hc₄_nn (Real.exp_pos _).le
  have hbound_R (R : ℕ) {t : ℝ≥0} (ht : t ≤ T) :
      ∫ ω, ‖X_R R t ω‖ ^ 4 ∂P ≤ C₄ := by
    obtain ⟨M_R, hMR0, hbR_bdd, hσR_bdd⟩ := hMbdd R
    let Y_R (i : Fin d) := stoppedCoordProcess T (X_R R) i
    let ψ (r : ℝ) : ℝ := ∫ ω, ‖X_R R r.toNNReal ω‖ ^ 4 ∂P
    have hXR_pow4_int (s : ℝ≥0) : Integrable (fun ω ↦ ‖X_R R s ω‖ ^ 4) P :=
      Integrable.of_bound
        ((((hXR_sa R s).norm).pow 4).mono (𝒢.le s)).aestronglyMeasurable
        (((R : ℝ) + 1) ^ 4) (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 4)]
          exact pow_le_pow_left₀ (norm_nonneg _) (hXR_norm R s ω) 4)
    have hψ_cont : ContinuousOn ψ (Set.Icc 0 (T : ℝ)) := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine continuous_of_dominated (bound := fun _ ↦ ((R : ℝ) + 1) ^ 4)
        (fun r ↦ (hXR_pow4_int r.1.toNNReal).aestronglyMeasurable)
        (fun r ↦ .of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 4)]
          exact pow_le_pow_left₀ (norm_nonneg _) (hXR_norm R r.1.toNNReal ω) 4)
        (integrable_const _) (.of_forall fun ω ↦ ?_)
      exact ((hXR_cont R ω).norm.comp (continuous_real_toNNReal.comp continuous_subtype_val)).pow 4
    have hψ_gron : ∀ r ∈ Set.Icc 0 (T : ℝ), ψ r ≤ c₄ + K₄ * ∫ u in (0 : ℝ)..r, ψ u := by
      intro r hr
      let s : ℝ≥0 := r.toNNReal
      have hsT : s ≤ T := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal r hr.1]; exact hr.2
      have hsr : (s : ℝ) = r := Real.coe_toNNReal r hr.1
      have hXR_prod_pow4 : Integrable (fun p : ℝ≥0 × Ω ↦ ‖X_R R p.1 p.2‖ ^ 4)
          ((timeMeasure s).prod P) := by
        have hps := isStronglyPredictable_predictableLeftSample (hXR_sa R)
        have heq : (fun p : ℝ≥0 × Ω ↦ ‖X_R R p.1 p.2‖ ^ 4) =
            fun p ↦ ‖predictableLeftSample (X_R R) p.1 p.2‖ ^ 4 := by
          ext ⟨u, ω⟩; rw [predictableLeftSample_eq_of_continuous (hXR_cont R ω) u]
        rw [heq]
        refine Integrable.of_bound
          (((hps.mono 𝒢.predictable_le_prod).norm).pow 4).aestronglyMeasurable
          (((R : ℝ) + 1) ^ 4) (.of_forall fun p ↦ ?_)
        rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 4),
          predictableLeftSample_eq_of_continuous (hXR_cont R p.2) p.1]
        exact pow_le_pow_left₀ (norm_nonneg _) (hXR_norm R p.1 p.2) 4
      have hnull_s : ((timeMeasure s).prod P) ((Set.Ioc 0 s)ᶜ ×ˢ (Set.univ : Set Ω)) = 0 := by
        rw [Measure.prod_prod, timeMeasure_def, Measure.restrict_apply measurableSet_Ioc.compl,
          Set.compl_inter_self, measure_empty, zero_mul]
      let b_cut (i : Fin d) : ℝ≥0 → Ω → ℝ := fun u ω ↦ if u ≤ T then b_R R i u ω else 0
      let σ_cut (i : Fin d) (j : Fin m) : ℝ≥0 → Ω → ℝ :=
        fun u ω ↦ if u ≤ T then σ_R R i j u ω else 0
      have hb_cut_bdd (i : Fin d) (u : ℝ≥0) (ω : Ω) : |b_cut i u ω| ≤ M_R := by
        dsimp only [b_cut]; split_ifs
        · exact hbR_bdd i u ω
        · rw [abs_zero]; exact hMR0
      have hσ_cut_bdd (i : Fin d) (j : Fin m) (u : ℝ≥0) (ω : Ω) : |σ_cut i j u ω| ≤ M_R := by
        dsimp only [σ_cut]; split_ifs
        · exact hσR_bdd i j u ω
        · rw [abs_zero]; exact hMR0
      have hb_cut_int (i : Fin d) (ω : Ω) :
          IntegrableOn (fun u ↦ b_cut i u ω) (Set.Ioc 0 s) nnvolume := by
        have hbi := (isMultiItoProcess_iff.mp (hMulti R i)).2.2.2.2.2.1
        have hmeas : Measurable (fun u ↦ b_cut i u ω) :=
          ((hbi.isStronglyPredictable.mono 𝒢.predictable_le_prod).measurable.comp
            (measurable_id.prodMk measurable_const))
        refine IntegrableOn.of_bound (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top)
          hmeas.aestronglyMeasurable M_R (.of_forall fun u ↦ ?_)
        rw [Real.norm_eq_abs]; exact hb_cut_bdd i u ω
      have hb_cut2_int (i : Fin d) (ω : Ω) :
          IntegrableOn (fun u ↦ (b_cut i u ω) ^ 2) (Set.Ioc 0 s) nnvolume := by
        have hbi := (isMultiItoProcess_iff.mp (hMulti R i)).2.2.2.2.2.1
        have hmeas : Measurable (fun u ↦ (b_cut i u ω) ^ 2) :=
          ((hbi.isStronglyPredictable.mono 𝒢.predictable_le_prod).measurable.comp
            (measurable_id.prodMk measurable_const)).pow_const 2
        refine IntegrableOn.of_bound (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top)
          hmeas.aestronglyMeasurable (M_R ^ 2) (.of_forall fun u ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hb_cut_bdd i u ω) 2
      have hb_cut4_int (i : Fin d) (ω : Ω) :
          IntegrableOn (fun u ↦ (b_cut i u ω) ^ 4) (Set.Ioc 0 s) nnvolume := by
        have hbi := (isMultiItoProcess_iff.mp (hMulti R i)).2.2.2.2.2.1
        have hmeas : Measurable (fun u ↦ (b_cut i u ω) ^ 4) :=
          ((hbi.isStronglyPredictable.mono 𝒢.predictable_le_prod).measurable.comp
            (measurable_id.prodMk measurable_const)).pow_const 4
        refine IntegrableOn.of_bound (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top)
          hmeas.aestronglyMeasurable (M_R ^ 4) (.of_forall fun u ↦ ?_)
        rw [norm_pow, Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hb_cut_bdd i u ω) 4
      have hσ_cut2_int (i : Fin d) (j : Fin m) (ω : Ω) :
          IntegrableOn (fun u ↦ (σ_cut i j u ω) ^ 2) (Set.Ioc 0 s) nnvolume := by
        have hsi := (isMultiItoProcess_iff.mp (hMulti R i)).2.2.2.2.2.2.1 j
        have hmeas : Measurable (fun u ↦ (σ_cut i j u ω) ^ 2) :=
          ((hsi.isStronglyPredictable.mono 𝒢.predictable_le_prod).measurable.comp
            (measurable_id.prodMk measurable_const)).pow_const 2
        refine IntegrableOn.of_bound (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top)
          hmeas.aestronglyMeasurable (M_R ^ 2) (.of_forall fun u ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hσ_cut_bdd i j u ω) 2
      have hb_prod4_int (i : Fin d) : Integrable (fun p : ℝ≥0 × Ω ↦ (b_cut i p.1 p.2) ^ 4)
          ((timeMeasure s).prod P) := by
        have hm : StronglyMeasurable (fun p : ℝ≥0 × Ω ↦ (b_cut i p.1 p.2) ^ 4) :=
          ((isMultiItoProcess_iff.mp (hMulti R i)).2.2.2.2.2.1.isStronglyPredictable.mono
            𝒢.predictable_le_prod).pow 4
        refine Integrable.of_bound hm.aestronglyMeasurable (M_R ^ 4) (.of_forall fun p ↦ ?_)
        rw [norm_pow, Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hb_cut_bdd i p.1 p.2) 4
      have hσ_prod4_int (i : Fin d) :
          Integrable (fun p : ℝ≥0 × Ω ↦ (∑ j : Fin m, (σ_cut i j p.1 p.2) ^ 2) ^ 2)
            ((timeMeasure s).prod P) := by
        have hm : StronglyMeasurable
            (fun p : ℝ≥0 × Ω ↦ (∑ j : Fin m, (σ_cut i j p.1 p.2) ^ 2) ^ 2) :=
          (Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦
            (((isMultiItoProcess_iff.mp (hMulti R i)).2.2.2.2.2.2.1 j).isStronglyPredictable.mono
              𝒢.predictable_le_prod).pow 2).pow 2
        refine Integrable.of_bound hm.aestronglyMeasurable (((m : ℝ) * M_R ^ 2) ^ 2)
          (.of_forall fun p ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        refine pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) ?_ 2
        calc ∑ j : Fin m, (σ_cut i j p.1 p.2) ^ 2
            ≤ ∑ _j : Fin m, M_R ^ 2 := Finset.sum_le_sum fun j _ ↦ by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hσ_cut_bdd i j p.1 p.2) 2
          _ = (m : ℝ) * M_R ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      have hcoord_pow4 (i : Fin d) :
          ∫ ω, (Y_R i s ω) ^ 4 ∂P ≤
            27 * (∫ ω, (X₀_R R ω).ofLp i ^ 4 ∂P) +
              27 * (s : ℝ) ^ 3 * (∫ p, (b_cut i p.1 p.2) ^ 4 ∂((timeMeasure s).prod P)) +
              27 * 36 * (s : ℝ) * (∫ p, (∑ j : Fin m, (σ_cut i j p.1 p.2) ^ 2) ^ 2
                ∂((timeMeasure s).prod P)) := by
        have hmp := isMultiItoProcess_iff.mp (hMulti R i)
        have hdec := hmp.2.2.2.2.2.2.2 s
        have hσ_bi := hmp.2.2.2.2.2.2.1
        have hQ_bdd (ω : Ω) : 0 ≤ multiItoQuadVar (σ_cut i) s ω - multiItoQuadVar (σ_cut i) 0 ω ∧
            multiItoQuadVar (σ_cut i) s ω - multiItoQuadVar (σ_cut i) 0 ω ≤
              (m : ℝ) * M_R ^ 2 * (s : ℝ) := by
          rw [multiItoQuadVar_zero_time, sub_zero]
          refine ⟨multiItoQuadVar_nonneg (σ_cut i) s ω, ?_⟩
          simp only [multiItoQuadVar_apply, itoQuadVar_apply]
          calc ∑ j : Fin m, ∫ u in Set.Ioc 0 s, (σ_cut i j u ω) ^ 2 ∂nnvolume
              ≤ ∑ _j : Fin m, ∫ _u in Set.Ioc 0 s, M_R ^ 2 ∂nnvolume :=
                Finset.sum_le_sum fun j _ ↦ setIntegral_mono (hσ_cut2_int i j ω)
                  (integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top))
                  fun u ↦ by
                    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hσ_cut_bdd i j u ω) 2
            _ = (m : ℝ) * M_R ^ 2 * (s : ℝ) := by
                simp only [setIntegral_const, Measure.real,
                  nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal, smul_eq_mul, Finset.sum_const,
                  Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                ring
        have hQ2_int : Integrable
            (fun ω ↦ (multiItoQuadVar (σ_cut i) s ω - multiItoQuadVar (σ_cut i) 0 ω) ^ 2) P := by
          have hm : StronglyMeasurable[𝒢 s]
              (fun ω ↦ (multiItoQuadVar (σ_cut i) s ω - multiItoQuadVar (σ_cut i) 0 ω) ^ 2) :=
            (((isStronglyPredictable_multiItoQuadVar fun j ↦
              (hσ_bi j).isStronglyPredictable).stronglyAdapted s).sub
              (((isStronglyPredictable_multiItoQuadVar fun j ↦
                (hσ_bi j).isStronglyPredictable).stronglyAdapted 0).mono
                (Filtration.mono (ℱ.ambientNullAugmentation P) (zero_le : 0 ≤ s)))).pow 2
          refine Integrable.of_bound ((hm.mono (𝒢.le s)).aestronglyMeasurable)
            (((m : ℝ) * M_R ^ 2 * (s : ℝ)) ^ 2) (.of_forall fun ω ↦ ?_)
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (hQ_bdd ω).1 (hQ_bdd ω).2 2
        have hbdg := IsFilteredIndepPreBrownian.integral_pow_four_indepMultiIto_sub_le
          hB' hB_cont hσ_bi (zero_le : 0 ≤ s) hQ2_int
        have hM0 := IsFilteredIndepPreBrownian.indepMultiIto_zero_time_ae_eq
          hB' hB_cont hσ_bi
        have hM4_int : Integrable (fun ω ↦ (indepMultiIto hB' (σ_cut i) s ω) ^ 4) P := by
          have h4 := IsFilteredIndepPreBrownian.integrable_pow_four_indepMultiIto_sub
            hB' hB_cont hσ_bi (zero_le : 0 ≤ s) hQ2_int
          refine h4.congr (hM0.mono fun ω hω ↦ ?_)
          dsimp only; rw [hω, Pi.zero_apply, sub_zero]
        have hM4_le : ∫ ω, (indepMultiIto hB' (σ_cut i) s ω) ^ 4 ∂P ≤
            36 * ∫ ω, (multiItoQuadVar (σ_cut i) s ω) ^ 2 ∂P := by
          have heq1 : ∫ ω, (indepMultiIto hB' (σ_cut i) s ω) ^ 4 ∂P =
              ∫ ω, (indepMultiIto hB' (σ_cut i) s ω - indepMultiIto hB' (σ_cut i) 0 ω) ^ 4 ∂P :=
            integral_congr_ae (hM0.mono fun ω hω ↦ by dsimp only; rw [hω, Pi.zero_apply, sub_zero])
          have heq2 : ∫ ω, (multiItoQuadVar (σ_cut i) s ω - multiItoQuadVar (σ_cut i) 0 ω) ^ 2 ∂P =
              ∫ ω, (multiItoQuadVar (σ_cut i) s ω) ^ 2 ∂P :=
            integral_congr_ae (.of_forall fun ω ↦ by
              dsimp only; rw [multiItoQuadVar_zero_time, sub_zero])
          exact heq1.le.trans (hbdg.trans_eq (by rw [heq2]))
        have hQ_sq_ae : ∀ᵐ ω ∂P,
            (multiItoQuadVar (σ_cut i) s ω) ^ 2 ≤
              (s : ℝ) * ∫ u in Set.Ioc 0 s, (∑ j : Fin m, (σ_cut i j u ω) ^ 2) ^ 2 ∂nnvolume := by
          filter_upwards [multiItoQuadVar_sub_ae_eq (fun j ↦ (hσ_bi j).locallyBrownianIntegrable)
            (zero_le : 0 ≤ s)] with ω hω
          rw [multiItoQuadVar_zero_time, sub_zero] at hω
          rw [hω]
          have h1 : IntegrableOn (fun u ↦ ∑ j : Fin m, (σ_cut i j u ω) ^ 2)
              (Set.Ioc 0 s) nnvolume :=
            integrable_finsetSum Finset.univ fun j _ ↦ hσ_cut2_int i j ω
          have h2 : IntegrableOn (fun u ↦ (∑ j : Fin m, (σ_cut i j u ω) ^ 2) ^ 2)
              (Set.Ioc 0 s) nnvolume := by
            have hmeas : Measurable (fun u ↦ (∑ j : Fin m, (σ_cut i j u ω) ^ 2) ^ 2) :=
              (Finset.measurable_sum Finset.univ fun j _ ↦
                (((hσ_bi j).isStronglyPredictable.mono 𝒢.predictable_le_prod).measurable.comp
                  (measurable_id.prodMk measurable_const)).pow_const 2).pow_const 2
            refine IntegrableOn.of_bound (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top)
              hmeas.aestronglyMeasurable (((m : ℝ) * M_R ^ 2) ^ 2) (.of_forall fun u ↦ ?_)
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            refine pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) ?_ 2
            calc ∑ j : Fin m, (σ_cut i j u ω) ^ 2
                ≤ ∑ _j : Fin m, M_R ^ 2 := Finset.sum_le_sum fun j _ ↦ by
                  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hσ_cut_bdd i j u ω) 2
              _ = (m : ℝ) * M_R ^ 2 := by
                  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          simpa only [NNReal.coe_zero, sub_zero] using
            sq_setIntegral_Ioc_le_of_le (zero_le : 0 ≤ s) h1 h2
        have hQ_sq_int : Integrable (fun ω ↦ (multiItoQuadVar (σ_cut i) s ω) ^ 2) P := by
          simpa only [multiItoQuadVar_zero_time, sub_zero] using hQ2_int
        have hQ_int_le : ∫ ω, (multiItoQuadVar (σ_cut i) s ω) ^ 2 ∂P ≤
            (s : ℝ) * ∫ p, (∑ j : Fin m, (σ_cut i j p.1 p.2) ^ 2) ^ 2
              ∂((timeMeasure s).prod P) := by
          have hinner_int : Integrable
              (fun ω ↦ (s : ℝ) * ∫ u in Set.Ioc 0 s,
                (∑ j : Fin m, (σ_cut i j u ω) ^ 2) ^ 2 ∂nnvolume) P := by
            simpa only [timeMeasure_eq_nnvolume_restrict] using
              (hσ_prod4_int i).integral_prod_right.const_mul (s : ℝ)
          calc ∫ ω, (multiItoQuadVar (σ_cut i) s ω) ^ 2 ∂P
              ≤ ∫ ω, (s : ℝ) * ∫ u in Set.Ioc 0 s,
                  (∑ j : Fin m, (σ_cut i j u ω) ^ 2) ^ 2 ∂nnvolume ∂P :=
                integral_mono_ae hQ_sq_int hinner_int hQ_sq_ae
            _ = (s : ℝ) * ∫ ω,
                  (∫ u, (∑ j : Fin m, (σ_cut i j u ω) ^ 2) ^ 2 ∂(timeMeasure s)) ∂P := by
                rw [integral_const_mul]; simp only [timeMeasure_eq_nnvolume_restrict]
            _ = (s : ℝ) * ∫ p, (∑ j : Fin m, (σ_cut i j p.1 p.2) ^ 2) ^ 2
                  ∂((timeMeasure s).prod P) := by
                rw [integral_prod_symm _ (hσ_prod4_int i)]
        have h_b_int : Integrable (fun ω ↦ (∫ u in Set.Ioc 0 s, b_cut i u ω ∂nnvolume) ^ 4) P := by
          have hinner_int : Integrable
              (fun ω ↦ (s : ℝ) ^ 3 * ∫ u in Set.Ioc 0 s, (b_cut i u ω) ^ 4 ∂nnvolume) P := by
            simpa only [timeMeasure_eq_nnvolume_restrict] using
              (hb_prod4_int i).integral_prod_right.const_mul ((s : ℝ) ^ 3)
          refine hinner_int.mono'
            ((((isStronglyPredictable_integral_Ioc
              hmp.2.2.2.2.2.1.isStronglyPredictable).stronglyAdapted s).mono
              (𝒢.le s)).pow 4).aestronglyMeasurable
            (.of_forall fun ω ↦ by
              rw [Real.norm_of_nonneg (Even.pow_nonneg (by decide) _)]
              simpa only [NNReal.coe_zero, sub_zero] using
                pow_four_setIntegral_Ioc_le_of_le (zero_le : 0 ≤ s)
                  (hb_cut_int i ω) (hb_cut2_int i ω) (hb_cut4_int i ω))
        have hb_int_le : ∫ ω, (∫ u in Set.Ioc 0 s, b_cut i u ω ∂nnvolume) ^ 4 ∂P ≤
            (s : ℝ) ^ 3 * ∫ p, (b_cut i p.1 p.2) ^ 4 ∂((timeMeasure s).prod P) := by
          have hinner_int : Integrable
              (fun ω ↦ (s : ℝ) ^ 3 * ∫ u in Set.Ioc 0 s, (b_cut i u ω) ^ 4 ∂nnvolume) P := by
            simpa only [timeMeasure_eq_nnvolume_restrict] using
              (hb_prod4_int i).integral_prod_right.const_mul ((s : ℝ) ^ 3)
          calc ∫ ω, (∫ u in Set.Ioc 0 s, b_cut i u ω ∂nnvolume) ^ 4 ∂P
              ≤ ∫ ω, (s : ℝ) ^ 3 * ∫ u in Set.Ioc 0 s, (b_cut i u ω) ^ 4 ∂nnvolume ∂P :=
                integral_mono h_b_int hinner_int fun ω ↦ by
                  simpa only [NNReal.coe_zero, sub_zero] using
                    pow_four_setIntegral_Ioc_le_of_le (zero_le : 0 ≤ s)
                      (hb_cut_int i ω) (hb_cut2_int i ω) (hb_cut4_int i ω)
            _ = (s : ℝ) ^ 3 * ∫ ω, (∫ u, (b_cut i u ω) ^ 4 ∂(timeMeasure s)) ∂P := by
                rw [integral_const_mul]; simp only [timeMeasure_eq_nnvolume_restrict]
            _ = (s : ℝ) ^ 3 * ∫ p, (b_cut i p.1 p.2) ^ 4 ∂((timeMeasure s).prod P) := by
                rw [integral_prod_symm _ (hb_prod4_int i)]
        have hX0_i_int : Integrable (fun ω ↦ (X₀_R R ω).ofLp i ^ 4) P := by
          have hm : StronglyMeasurable[𝒢 0] (fun ω ↦ (X₀_R R ω).ofLp i ^ 4) := hmp.1.pow 4
          refine hX₀_pow4_int.mono' ((hm.mono (𝒢.le 0)).aestronglyMeasurable)
            (.of_forall fun ω ↦ ?_)
          rw [norm_pow, Real.norm_eq_abs]
          exact (pow_le_pow_left₀ (abs_nonneg _) (abs_ofLp_le_norm (X₀_R R ω) i) 4).trans
            (pow_le_pow_left₀ (norm_nonneg _) (hX0R_norm R ω) 4)
        have hY4_int : Integrable (fun ω ↦ (Y_R i s ω) ^ 4) P :=
          Integrable.of_bound
            ((((hmp.2.2.1.stronglyAdapted s).mono (𝒢.le s)).pow 4).aestronglyMeasurable)
            (((R : ℝ) + 1) ^ 4) (stoppedCoordProcess_ae_eq_min (.of_forall (hXR_cont R)) T i |>.mono
              fun ω hω ↦ by
                dsimp only [Y_R]
                rw [norm_pow, Real.norm_eq_abs, hω s, min_eq_left hsT]
                exact (pow_le_pow_left₀ (abs_nonneg _) (abs_ofLp_le_norm (X_R R s ω) i) 4).trans
                  (pow_le_pow_left₀ (norm_nonneg _) (hXR_norm R s ω) 4))
        have hdom_tot : Integrable (fun ω ↦ 27 * ((X₀_R R ω).ofLp i ^ 4 +
            (∫ u in Set.Ioc 0 s, b_cut i u ω ∂nnvolume) ^ 4 +
            (indepMultiIto hB' (σ_cut i) s ω) ^ 4)) P :=
          ((hX0_i_int.add h_b_int).add hM4_int).const_mul 27
        calc ∫ ω, (Y_R i s ω) ^ 4 ∂P
            ≤ ∫ ω, 27 * ((X₀_R R ω).ofLp i ^ 4 +
                (∫ u in Set.Ioc 0 s, b_cut i u ω ∂nnvolume) ^ 4 +
                (indepMultiIto hB' (σ_cut i) s ω) ^ 4) ∂P := by
              refine integral_mono_ae hY4_int hdom_tot (hdec.mono fun ω hω ↦ ?_)
              dsimp only [Y_R] at hω ⊢
              rw [hω, indepMultiIto_apply]
              exact add_add_pow_four_le _ _ _
          _ = 27 * (∫ ω, (X₀_R R ω).ofLp i ^ 4 ∂P) +
                27 * (∫ ω, (∫ u in Set.Ioc 0 s, b_cut i u ω ∂nnvolume) ^ 4 ∂P) +
                27 * (∫ ω, (indepMultiIto hB' (σ_cut i) s ω) ^ 4 ∂P) := by
              rw [integral_const_mul,
                integral_add (f := fun ω ↦ (X₀_R R ω).ofLp i ^ 4 +
                    (∫ u in Set.Ioc 0 s, b_cut i u ω ∂nnvolume) ^ 4)
                  (g := fun ω ↦ (indepMultiIto hB' (σ_cut i) s ω) ^ 4)
                  (hX0_i_int.add h_b_int) hM4_int,
                integral_add (f := fun ω ↦ (X₀_R R ω).ofLp i ^ 4)
                  (g := fun ω ↦ (∫ u in Set.Ioc 0 s, b_cut i u ω ∂nnvolume) ^ 4)
                  hX0_i_int h_b_int,
                mul_add, mul_add]
          _ ≤ 27 * (∫ ω, (X₀_R R ω).ofLp i ^ 4 ∂P) +
                27 * (s : ℝ) ^ 3 * (∫ p, (b_cut i p.1 p.2) ^ 4 ∂((timeMeasure s).prod P)) +
                27 * 36 * (s : ℝ) * (∫ p, (∑ j : Fin m, (σ_cut i j p.1 p.2) ^ 2) ^ 2
                  ∂((timeMeasure s).prod P)) := by
              refine add_le_add (add_le_add le_rfl ?_) ?_
              · calc 27 * ∫ ω, (∫ u in Set.Ioc 0 s, b_cut i u ω ∂nnvolume) ^ 4 ∂P
                    ≤ 27 * ((s : ℝ) ^ 3 * ∫ p, (b_cut i p.1 p.2) ^ 4 ∂((timeMeasure s).prod P)) :=
                      mul_le_mul_of_nonneg_left hb_int_le (by norm_num)
                  _ = _ := by ring
              · calc 27 * ∫ ω, (indepMultiIto hB' (σ_cut i) s ω) ^ 4 ∂P
                    ≤ 27 * (36 * ((s : ℝ) * ∫ p, (∑ j : Fin m, (σ_cut i j p.1 p.2) ^ 2) ^ 2
                        ∂((timeMeasure s).prod P))) :=
                      mul_le_mul_of_nonneg_left
                        (hM4_le.trans (mul_le_mul_of_nonneg_left hQ_int_le (by norm_num)))
                        (by norm_num)
                  _ = _ := by ring
      have hψ_le_sum : ψ r ≤ (d : ℝ) * ∑ i : Fin d, ∫ ω, (Y_R i s ω) ^ 4 ∂P := by
        dsimp only [ψ]
        have hY4_int (i : Fin d) : Integrable (fun ω ↦ (Y_R i s ω) ^ 4) P :=
          Integrable.of_bound
            (((((isMultiItoProcess_iff.mp (hMulti R i)).2.2.1.stronglyAdapted s).mono
              (𝒢.le s)).pow 4).aestronglyMeasurable)
            (((R : ℝ) + 1) ^ 4) (stoppedCoordProcess_ae_eq_min (.of_forall (hXR_cont R)) T i |>.mono
              fun ω hω ↦ by
                dsimp only [Y_R]
                rw [norm_pow, Real.norm_eq_abs, hω s, min_eq_left hsT]
                exact (pow_le_pow_left₀ (abs_nonneg _) (abs_ofLp_le_norm (X_R R s ω) i) 4).trans
                  (pow_le_pow_left₀ (norm_nonneg _) (hXR_norm R s ω) 4))
        calc ∫ ω, ‖X_R R s ω‖ ^ 4 ∂P
            ≤ ∫ ω, (d : ℝ) * ∑ i : Fin d, (Y_R i s ω) ^ 4 ∂P := by
              refine integral_mono_ae (hXR_pow4_int s)
                ((integrable_finsetSum Finset.univ fun i _ ↦ hY4_int i).const_mul (d : ℝ)) ?_
              filter_upwards [ae_all_iff.mpr fun i ↦
                stoppedCoordProcess_ae_eq_min (.of_forall (hXR_cont R)) T i] with ω hω
              refine (euclideanSpace_norm_pow_four_le (X_R R s ω)).trans_eq ?_
              congr 1
              exact Finset.sum_congr rfl fun i _ ↦ by
                dsimp only [Y_R]; rw [hω i s, min_eq_left hsT]
          _ = (d : ℝ) * ∑ i : Fin d, ∫ ω, (Y_R i s ω) ^ 4 ∂P := by
              rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hY4_int i]
      have hX0_sum4 : ∑ i : Fin d, ∫ ω, (X₀_R R ω).ofLp i ^ 4 ∂P ≤ ∫ ω, ‖X₀ ω‖ ^ 4 ∂P := by
        have hX0_i_int (i : Fin d) : Integrable (fun ω ↦ (X₀_R R ω).ofLp i ^ 4) P := by
          refine hX₀_pow4_int.mono'
            ((((isMultiItoProcess_iff.mp (hMulti R i)).1.mono (𝒢.le 0)).pow 4).aestronglyMeasurable)
            (.of_forall fun ω ↦ ?_)
          rw [norm_pow, Real.norm_eq_abs]
          exact (pow_le_pow_left₀ (abs_nonneg _) (abs_ofLp_le_norm (X₀_R R ω) i) 4).trans
            (pow_le_pow_left₀ (norm_nonneg _) (hX0R_norm R ω) 4)
        rw [← integral_finsetSum Finset.univ fun i _ ↦ hX0_i_int i]
        refine integral_mono (integrable_finsetSum Finset.univ fun i _ ↦ hX0_i_int i)
          hX₀_pow4_int fun ω ↦ ?_
        calc ∑ i : Fin d, (X₀_R R ω).ofLp i ^ 4
            ≤ (∑ i : Fin d, (X₀_R R ω).ofLp i ^ 2) ^ 2 := by
              have h := Finset.sum_sq_le_sq_sum_of_nonneg (s := (Finset.univ : Finset (Fin d)))
                (f := fun i : Fin d ↦ (X₀_R R ω).ofLp i ^ 2) (fun _ _ ↦ sq_nonneg _)
              simpa only [← pow_mul] using h
          _ = ‖X₀_R R ω‖ ^ 4 := by
              rw [← euclideanSpace_norm_sq, ← pow_mul]
          _ ≤ ‖X₀ ω‖ ^ 4 := pow_le_pow_left₀ (norm_nonneg _) (hX0R_norm R ω) 4
      have hdom_b4 : Integrable (fun p : ℝ≥0 × Ω ↦ 8 * ‖b 0‖ ^ 4 + 8 * L ^ 4 * ‖X_R R p.1 p.2‖ ^ 4)
          ((timeMeasure s).prod P) :=
        (integrable_const _).add (hXR_prod_pow4.const_mul _)
      have hdom_σ4 : Integrable
          (fun p : ℝ≥0 × Ω ↦ 8 * (sdeFrobeniusSq (σ 0)) ^ 2 + 8 * L ^ 4 * ‖X_R R p.1 p.2‖ ^ 4)
          ((timeMeasure s).prod P) :=
        (integrable_const _).add (hXR_prod_pow4.const_mul _)
      have hb_sum4_le :
          (∑ i : Fin d, ∫ p, (b_cut i p.1 p.2) ^ 4 ∂((timeMeasure s).prod P)) ≤
            8 * ‖b 0‖ ^ 4 * r + 8 * L ^ 4 * ∫ u in (0 : ℝ)..r, ψ u := by
        rw [← integral_finsetSum Finset.univ fun i _ ↦ hb_prod4_int i]
        calc ∫ p, ∑ i : Fin d, (b_cut i p.1 p.2) ^ 4 ∂((timeMeasure s).prod P)
            ≤ ∫ p, (8 * ‖b 0‖ ^ 4 + 8 * L ^ 4 * ‖X_R R p.1 p.2‖ ^ 4) ∂((timeMeasure s).prod P) := by
              refine integral_mono_ae (integrable_finsetSum Finset.univ fun i _ ↦ hb_prod4_int i)
                hdom_b4 ?_
              filter_upwards [compl_mem_ae_iff.mpr hnull_s] with p hp
              have hp1 : p.1 ≤ T := (by simpa using hp : p.1 ∈ Set.Ioc 0 s).2.trans hsT
              have hsum4 : ∑ i : Fin d, (b_cut i p.1 p.2) ^ 4 ≤
                  (∑ i : Fin d, (b_cut i p.1 p.2) ^ 2) ^ 2 := by
                have h := Finset.sum_sq_le_sq_sum_of_nonneg (s := (Finset.univ : Finset (Fin d)))
                  (f := fun i : Fin d ↦ (b_cut i p.1 p.2) ^ 2) (fun _ _ ↦ sq_nonneg _)
                simpa only [← pow_mul] using h
              have hsum2 : ∑ i : Fin d, (b_cut i p.1 p.2) ^ 2 ≤
                  2 * ‖b 0‖ ^ 2 + 2 * L ^ 2 * ‖X_R R p.1 p.2‖ ^ 2 := by
                simpa only [b_cut, hp1, ↓reduceIte] using (hgrowth R p.1 hp1 p.2).1
              have hsq := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hsum2 2
              refine hsum4.trans (hsq.trans ?_)
              nlinarith [sq_nonneg (‖b 0‖ ^ 2 - L ^ 2 * ‖X_R R p.1 p.2‖ ^ 2)]
          _ = 8 * ‖b 0‖ ^ 4 * r + 8 * L ^ 4 * ∫ u in (0 : ℝ)..r, ψ u := by
              rw [integral_timeMeasure_prod_const_add_mul s (8 * ‖b 0‖ ^ 4) (8 * L ^ 4)
                (g := fun u ω ↦ ‖X_R R u ω‖ ^ 4) hXR_prod_pow4, hsr]
      have hσ_sum4_le :
          (∑ i : Fin d, ∫ p, (∑ j : Fin m, (σ_cut i j p.1 p.2) ^ 2) ^ 2
            ∂((timeMeasure s).prod P)) ≤
            8 * (sdeFrobeniusSq (σ 0)) ^ 2 * r + 8 * L ^ 4 * ∫ u in (0 : ℝ)..r, ψ u := by
        rw [← integral_finsetSum Finset.univ fun i _ ↦ hσ_prod4_int i]
        calc ∫ p, ∑ i : Fin d, (∑ j : Fin m, (σ_cut i j p.1 p.2) ^ 2) ^ 2 ∂((timeMeasure s).prod P)
            ≤ ∫ p, (8 * (sdeFrobeniusSq (σ 0)) ^ 2 + 8 * L ^ 4 * ‖X_R R p.1 p.2‖ ^ 4)
              ∂((timeMeasure s).prod P) := by
              refine integral_mono_ae (integrable_finsetSum Finset.univ fun i _ ↦ hσ_prod4_int i)
                hdom_σ4 ?_
              filter_upwards [compl_mem_ae_iff.mpr hnull_s] with p hp
              have hp1 : p.1 ≤ T := (by simpa using hp : p.1 ∈ Set.Ioc 0 s).2.trans hsT
              have hsum4 : ∑ i : Fin d, (∑ j : Fin m, (σ_cut i j p.1 p.2) ^ 2) ^ 2 ≤
                  (∑ i : Fin d, ∑ j : Fin m, (σ_cut i j p.1 p.2) ^ 2) ^ 2 :=
                Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
              have hsum2 : ∑ i : Fin d, ∑ j : Fin m, (σ_cut i j p.1 p.2) ^ 2 ≤
                  2 * sdeFrobeniusSq (σ 0) + 2 * L ^ 2 * ‖X_R R p.1 p.2‖ ^ 2 := by
                simpa only [σ_cut, hp1, ↓reduceIte] using (hgrowth R p.1 hp1 p.2).2
              have hsq := pow_le_pow_left₀
                (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hsum2 2
              refine hsum4.trans (hsq.trans ?_)
              nlinarith [sq_nonneg (sdeFrobeniusSq (σ 0) - L ^ 2 * ‖X_R R p.1 p.2‖ ^ 2)]
          _ = 8 * (sdeFrobeniusSq (σ 0)) ^ 2 * r + 8 * L ^ 4 * ∫ u in (0 : ℝ)..r, ψ u := by
              rw [integral_timeMeasure_prod_const_add_mul s (8 * (sdeFrobeniusSq (σ 0)) ^ 2)
                (8 * L ^ 4) (g := fun u ω ↦ ‖X_R R u ω‖ ^ 4) hXR_prod_pow4, hsr]
      have hsr_le_T : (s : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr hsT
      have hs3_le_T3 : (s : ℝ) ^ 3 ≤ (T : ℝ) ^ 3 := pow_le_pow_left₀ s.coe_nonneg hsr_le_T 3
      have hb4_nn : 0 ≤ ∑ i : Fin d, ∫ p, (b_cut i p.1 p.2) ^ 4 ∂((timeMeasure s).prod P) :=
        Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ by positivity
      have hσ4_nn : 0 ≤ ∑ i : Fin d, ∫ p, (∑ j : Fin m, (σ_cut i j p.1 p.2) ^ 2) ^ 2
          ∂((timeMeasure s).prod P) :=
        Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
      calc ψ r ≤ (d : ℝ) * ∑ i : Fin d, ∫ ω, (Y_R i s ω) ^ 4 ∂P := hψ_le_sum
        _ ≤ (d : ℝ) * ∑ i : Fin d, (27 * (∫ ω, (X₀_R R ω).ofLp i ^ 4 ∂P) +
              27 * (s : ℝ) ^ 3 * (∫ p, (b_cut i p.1 p.2) ^ 4 ∂((timeMeasure s).prod P)) +
              27 * 36 * (s : ℝ) * (∫ p, (∑ j : Fin m, (σ_cut i j p.1 p.2) ^ 2) ^ 2
                ∂((timeMeasure s).prod P))) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hcoord_pow4 i)
              (Nat.cast_nonneg d)
        _ = (d : ℝ) * (27 * (∑ i : Fin d, ∫ ω, (X₀_R R ω).ofLp i ^ 4 ∂P) +
              27 * (s : ℝ) ^ 3 * (∑ i : Fin d,
                ∫ p, (b_cut i p.1 p.2) ^ 4 ∂((timeMeasure s).prod P)) +
              27 * 36 * (s : ℝ) * (∑ i : Fin d, ∫ p, (∑ j : Fin m, (σ_cut i j p.1 p.2) ^ 2) ^ 2
                ∂((timeMeasure s).prod P))) := by
            simp only [Finset.sum_add_distrib, Finset.mul_sum]
        _ ≤ (d : ℝ) * (27 * (∫ ω, ‖X₀ ω‖ ^ 4 ∂P) +
              27 * (T : ℝ) ^ 3 * (8 * ‖b 0‖ ^ 4 * r + 8 * L ^ 4 * ∫ u in (0 : ℝ)..r, ψ u) +
              27 * 36 * (T : ℝ) * (8 * (sdeFrobeniusSq (σ 0)) ^ 2 * r +
                8 * L ^ 4 * ∫ u in (0 : ℝ)..r, ψ u)) := by
            refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add
              (mul_le_mul_of_nonneg_left hX0_sum4 (by norm_num)) ?_) ?_) (Nat.cast_nonneg d)
            · calc 27 * (s : ℝ) ^ 3 *
                    (∑ i : Fin d, ∫ p, (b_cut i p.1 p.2) ^ 4 ∂((timeMeasure s).prod P))
                  ≤ 27 * (T : ℝ) ^ 3 *
                      (∑ i : Fin d, ∫ p, (b_cut i p.1 p.2) ^ 4 ∂((timeMeasure s).prod P)) :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs3_le_T3 (by norm_num))
                      hb4_nn
                _ ≤ 27 * (T : ℝ) ^ 3 * (8 * ‖b 0‖ ^ 4 * r + 8 * L ^ 4 * ∫ u in (0 : ℝ)..r, ψ u) :=
                    mul_le_mul_of_nonneg_left hb_sum4_le (by positivity)
            · calc 27 * 36 * (s : ℝ) *
                    (∑ i : Fin d, ∫ p, (∑ j : Fin m, (σ_cut i j p.1 p.2) ^ 2) ^ 2
                      ∂((timeMeasure s).prod P))
                  ≤ 27 * 36 * (T : ℝ) *
                      (∑ i : Fin d, ∫ p, (∑ j : Fin m, (σ_cut i j p.1 p.2) ^ 2) ^ 2
                        ∂((timeMeasure s).prod P)) :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsr_le_T (by norm_num))
                      hσ4_nn
                _ ≤ 27 * 36 * (T : ℝ) * (8 * (sdeFrobeniusSq (σ 0)) ^ 2 * r +
                      8 * L ^ 4 * ∫ u in (0 : ℝ)..r, ψ u) :=
                    mul_le_mul_of_nonneg_left hσ_sum4_le (by positivity)
        _ ≤ (d : ℝ) * (27 * (∫ ω, ‖X₀ ω‖ ^ 4 ∂P) +
              27 * (T : ℝ) ^ 3 * (8 * ‖b 0‖ ^ 4 * (T : ℝ) + 8 * L ^ 4 * ∫ u in (0 : ℝ)..r, ψ u) +
              27 * 36 * (T : ℝ) * (8 * (sdeFrobeniusSq (σ 0)) ^ 2 * (T : ℝ) +
                8 * L ^ 4 * ∫ u in (0 : ℝ)..r, ψ u)) := by
            have hfr0 : 0 ≤ sdeFrobeniusSq (σ 0) := sdeFrobeniusSq_nonneg _
            refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl
              (mul_le_mul_of_nonneg_left (add_le_add
                (mul_le_mul_of_nonneg_left hr.2 (by positivity)) le_rfl) (by positivity)))
              (mul_le_mul_of_nonneg_left (add_le_add
                (mul_le_mul_of_nonneg_left hr.2 (by positivity)) le_rfl) (by positivity)))
              (Nat.cast_nonneg d)
        _ ≤ c₄ + K₄ * ∫ u in (0 : ℝ)..r, ψ u := by
            have hfr0 : 0 ≤ sdeFrobeniusSq (σ 0) := sdeFrobeniusSq_nonneg _
            have h1 : 0 ≤ 216 * (d : ℝ) * (T : ℝ) ^ 3 * (sdeFrobeniusSq (σ 0)) ^ 2 * (T : ℝ) := by
              positivity
            have h2 : 0 ≤ 216 * 36 * (d : ℝ) * (T : ℝ) * ‖b 0‖ ^ 4 * (T : ℝ) := by positivity
            have heq : (d : ℝ) * (27 * (∫ ω, ‖X₀ ω‖ ^ 4 ∂P) +
                  27 * (T : ℝ) ^ 3 * (8 * ‖b 0‖ ^ 4 * (T : ℝ) +
                    8 * L ^ 4 * ∫ u in (0 : ℝ)..r, ψ u) +
                  27 * 36 * (T : ℝ) * (8 * (sdeFrobeniusSq (σ 0)) ^ 2 * (T : ℝ) +
                    8 * L ^ 4 * ∫ u in (0 : ℝ)..r, ψ u)) +
                (216 * (d : ℝ) * (T : ℝ) ^ 3 * (sdeFrobeniusSq (σ 0)) ^ 2 * (T : ℝ) +
                  216 * 36 * (d : ℝ) * (T : ℝ) * ‖b 0‖ ^ 4 * (T : ℝ)) =
                27 * (d : ℝ) * (∫ ω, ‖X₀ ω‖ ^ 4 ∂P) +
                  216 * (d : ℝ) * ((T : ℝ) ^ 3 + 36 * (T : ℝ)) *
                    (‖b 0‖ ^ 4 + (sdeFrobeniusSq (σ 0)) ^ 2) * (T : ℝ) +
                  216 * (d : ℝ) * ((T : ℝ) ^ 3 + 36 * (T : ℝ)) * L ^ 4 *
                    ∫ u in (0 : ℝ)..r, ψ u := by ring
            dsimp only [c₄, K₄]
            linarith
    have hgron := TauCeti.le_mul_exp_of_le_add_mul_integral hψ_cont hK₄_nn hψ_gron
      (t : ℝ) ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩
    rw [sub_zero] at hgron
    have hψ_t : ψ (t : ℝ) = ∫ ω, ‖X_R R t ω‖ ^ 4 ∂P := by
      dsimp only [ψ]; simp only [Real.toNNReal_coe]
    calc ∫ ω, ‖X_R R t ω‖ ^ 4 ∂P = ψ (t : ℝ) := hψ_t.symm
      _ ≤ c₄ * Real.exp (K₄ * (t : ℝ)) := hgron
      _ ≤ C₄ := mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht) hK₄_nn)) hc₄_nn
  exact ⟨C₄, X_R, X₀_R, b_R, σ_R, hC40, hXR_sa, hXR_cont, hXR_norm, hX0R_norm, hMbdd, hMulti,
    hgrowth, fun R _ ht ↦ hbound_R R ht, hlim⟩

end BallStoppedL4

/-! ### Main $L^4$ moment propagation theorem -/

section MainL4Bound

/-- **A priori $L^4$ moment propagation**: for any strong solution `X` on `[0, T]` with globally
Lipschitz coefficients `(b, σ)` and $L^4(\mathcal{F}_0, P)$ initial datum `X₀`, `‖X t‖` is
uniformly bounded in $L^4(P)$ on `[0, T]`. -/
theorem integral_pow_four_le_of_solvesMultidimItoSDE
    {d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ j : Fin m, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {T : ℝ≥0} {X₀ : Ω → Euc(d)} {b : Euc(d) → Euc(d)}
    {σ : Euc(d) → Matrix (Fin d) (Fin m) ℝ} {X : ℝ≥0 → Ω → Euc(d)} {L : ℝ}
    (hX : SolvesMultidimItoSDE hB T X₀ b σ X)
    (hcoeff : IsMultidimLipschitzCoeff b σ L)
    (hX₀_meas : Measurable[ℱ 0] X₀)
    (hX₀_L4 : MemLp (fun ω ↦ ‖X₀ ω‖) 4 P) :
    ∃ C₄ : ℝ, 0 ≤ C₄ ∧
      ∀ t ≤ T, MemLp (fun ω ↦ ‖X t ω‖) 4 P ∧ ∫ ω, ‖X t ω‖ ^ 4 ∂P ≤ C₄ := by
  have := hB.isProbabilityMeasure
  let 𝒢 := ℱ.ambientNullAugmentation P
  obtain ⟨C₄, X_R, _, _, _, hC40, hXR_sa, _, hXR_norm, _, _, _, _, hbound_R, hlim⟩ :=
    exists_ball_stopped_seq_L4 hB hB_cont hX hcoeff hX₀_meas hX₀_L4
  refine ⟨C₄, hC40, fun t ht ↦ ?_⟩
  have hlim_enorm : ∀ᵐ ω ∂P,
      Tendsto (fun R : ℕ ↦ ENNReal.ofReal (‖X_R R t ω‖ ^ 4)) atTop
        (𝓝 (ENNReal.ofReal (‖X t ω‖ ^ 4))) := by
    filter_upwards [hlim] with ω hω
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (((continuous_norm.tendsto _).comp (hω t ht)).pow 4)
  have hXR_meas (R : ℕ) : Measurable (fun ω ↦ ENNReal.ofReal (‖X_R R t ω‖ ^ 4)) :=
    ENNReal.measurable_ofReal.comp
      (((((hXR_sa R t).norm).pow 4).mono (𝒢.le t)).measurable)
  have hXR_lint (R : ℕ) :
      ∫⁻ ω, ENNReal.ofReal (‖X_R R t ω‖ ^ 4) ∂P ≤ ENNReal.ofReal C₄ := by
    have hmem : Integrable (fun ω ↦ ‖X_R R t ω‖ ^ 4) P :=
      Integrable.of_bound ((((hXR_sa R t).norm).pow 4).mono (𝒢.le t)).aestronglyMeasurable
        (((R : ℝ) + 1) ^ 4) (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 4)]
          exact pow_le_pow_left₀ (norm_nonneg _) (hXR_norm R t ω) 4)
    rw [← ofReal_integral_eq_lintegral_ofReal hmem
      (.of_forall fun _ ↦ pow_nonneg (norm_nonneg _) 4)]
    exact ENNReal.ofReal_le_ofReal (hbound_R R t ht)
  have hX_lint : ∫⁻ ω, ENNReal.ofReal (‖X t ω‖ ^ 4) ∂P ≤ ENNReal.ofReal C₄ := by
    calc ∫⁻ ω, ENNReal.ofReal (‖X t ω‖ ^ 4) ∂P
        = ∫⁻ ω, liminf (fun R : ℕ ↦ ENNReal.ofReal (‖X_R R t ω‖ ^ 4)) atTop ∂P :=
          lintegral_congr_ae (hlim_enorm.mono fun ω hω ↦ hω.liminf_eq.symm)
      _ ≤ liminf (fun R : ℕ ↦ ∫⁻ ω, ENNReal.ofReal (‖X_R R t ω‖ ^ 4) ∂P) atTop :=
          lintegral_liminf_le hXR_meas
      _ ≤ ENNReal.ofReal C₄ :=
          liminf_le_of_le (by isBoundedDefault) fun b hb ↦
            let ⟨n, hn1, hn2⟩ := (hb.and (Filter.Eventually.of_forall hXR_lint)).exists
            hn1.trans hn2
  have hX_meas : AEStronglyMeasurable (fun ω ↦ ‖X t ω‖) P :=
    (((hX.stronglyAdapted t).norm).mono (ℱ.le t)).aestronglyMeasurable
  have hX_pow4_int : Integrable (fun ω ↦ ‖X t ω‖ ^ 4) P := by
    refine ⟨hX_meas.pow 4, ?_⟩
    rw [HasFiniteIntegral]
    calc ∫⁻ ω, ‖‖X t ω‖ ^ 4‖ₑ ∂P
        = ∫⁻ ω, ENNReal.ofReal (‖X t ω‖ ^ 4) ∂P :=
          lintegral_congr fun ω ↦ by rw [Real.eNorm_eq_ofReal (pow_nonneg (norm_nonneg _) 4)]
      _ ≤ ENNReal.ofReal C₄ := hX_lint
      _ < ∞ := ENNReal.ofReal_lt_top
  refine ⟨?_, ?_⟩
  · rw [← integrable_norm_rpow_iff hX_meas (by norm_num) ENNReal.ofNat_ne_top]
    refine hX_pow4_int.congr (.of_forall fun ω ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofNat, Real.norm_of_nonneg (norm_nonneg _),
      show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
  · rw [← ENNReal.ofReal_le_ofReal_iff hC40,
      ofReal_integral_eq_lintegral_ofReal hX_pow4_int
        (.of_forall fun _ ↦ pow_nonneg (norm_nonneg _) 4)]
    exact hX_lint

end MainL4Bound

end ProbabilityTheory
