module

public import PaperLib.Probability.StochasticDifferentialEquation.FiniteHorizonLipschitz.FourthMoment

import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.FourthMoment

/-!
# Temporal Hölder Increment Bounds for Lipschitz Itô SDEs

This module establishes the Kolmogorov-type temporal increment bounds for multidimensional Lipschitz
Itô stochastic differential equations
$$\mathrm{d}X_t = b(X_t)\,\mathrm{d}t + \sigma(X_t)\,\mathrm{d}B_t, \qquad X_0 = \xi,$$
on a raw filtered probability space $(\Omega, \mathcal{F}, (\mathcal{F}_t)_{t \ge 0}, P)$:

1. **Kolmogorov-type fourth-moment temporal Hölder bound
   (`ProbabilityTheory.integral_norm_sub_pow_four_le_of_solvesMultidimItoSDE`)**: proves
   $\mathbb{E}[\lVert X_t - X_s\rVert^4] \le C \lvert t - s\rvert^2$ for all $s, t \le T$ when
   $\xi \in L^4(\mathcal{F}_0, P)$, supplying the Kolmogorov–Chentsov exponent $(\alpha, \beta) =
   (4, 1)$ for path continuity and tightness.
2. **Second-moment temporal Hölder bound
   (`ProbabilityTheory.integral_norm_sub_sq_le_of_solvesMultidimItoSDE`)**: proves
   $\mathbb{E}[\lVert X_t - X_s\rVert^2] \le C \lvert t - s\rvert$ for all $s, t \le T$ under the
   weaker initial condition $\xi \in L^2(\mathcal{F}_0, P)$ via the Itô isometry on $(s, t]$.

## Main declarations

* `ProbabilityTheory.integral_norm_sub_pow_four_le_of_solvesMultidimItoSDE`
* `ProbabilityTheory.integral_norm_sub_sq_le_of_solvesMultidimItoSDE`

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology Matrix

namespace ProbabilityTheory

local notation3 "Euc(" k ")" => EuclideanSpace ℝ (Fin k)

/-! ### Fourth-moment temporal Hölder increment bound -/

section FourthMomentIncrements

/-- **Kolmogorov-type fourth-moment temporal Hölder bound**: for any strong solution `X` on
`[0, T]` with globally Lipschitz coefficients `(b, σ)` and $L^4(\mathcal{F}_0, P)$ initial datum
`X₀`, $\mathbb{E}[\lVert X_t - X_s\rVert^4] \le C \lvert t - s\rvert^2$ for all $s, t \le T$. -/
theorem integral_norm_sub_pow_four_le_of_solvesMultidimItoSDE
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
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ s ≤ T, ∀ t ≤ T, ∫ ω, ‖X t ω - X s ω‖ ^ 4 ∂P ≤ C * |((t : ℝ) - (s : ℝ))| ^ 2 := by
  have := hB.isProbabilityMeasure
  let 𝒢 := ℱ.ambientNullAugmentation P
  let hB' : IsFilteredIndepPreBrownian 𝒢 B P :=
    IsFilteredIndepPreBrownian.ambientNullAugmentation hB
  obtain ⟨C₄, X_R, _, b_R, σ_R, hC40, hXR_sa, hXR_cont, hXR_norm, _, hMbdd, hMulti, hgrowth,
    hbound_R, hlim⟩ := exists_ball_stopped_seq_L4 hB hB_cont hX hcoeff hX₀_meas hX₀_L4
  let C : ℝ := 8 * (d : ℝ) * ((T : ℝ) ^ 2 * (8 * ‖b 0‖ ^ 4 + 8 * L ^ 4 * C₄) +
    36 * (8 * (sdeFrobeniusSq (σ 0)) ^ 2 + 8 * L ^ 4 * C₄))
  have hC0 : 0 ≤ C := by
    have hb0 : 0 ≤ ‖b 0‖ ^ 4 := pow_nonneg (norm_nonneg _) 4
    have hσ0 : 0 ≤ (sdeFrobeniusSq (σ 0)) ^ 2 := sq_nonneg _
    have hL0 : 0 ≤ L ^ 4 := pow_nonneg hcoeff.nonneg 4
    positivity
  have hle_of_le {s t : ℝ≥0} (hst : s ≤ t) (ht : t ≤ T) :
      ∫ ω, ‖X t ω - X s ω‖ ^ 4 ∂P ≤ C * ((t : ℝ) - (s : ℝ)) ^ 2 := by
    have hs : s ≤ T := hst.trans ht
    have hts_nn : 0 ≤ (t : ℝ) - (s : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)
    have hts_le_T : (t : ℝ) - (s : ℝ) ≤ (T : ℝ) := by
      have : (t : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr ht
      linarith [s.coe_nonneg]
    have hbound_inc_R (R : ℕ) :
        ∫ ω, ‖X_R R t ω - X_R R s ω‖ ^ 4 ∂P ≤ C * ((t : ℝ) - (s : ℝ)) ^ 2 := by
      obtain ⟨M_R, hMR0, hbR_bdd, hσR_bdd⟩ := hMbdd R
      let Y_R (i : Fin d) := stoppedCoordProcess T (X_R R) i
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
      have hXR_prod_pow4 : Integrable (fun p : ℝ≥0 × Ω ↦ ‖X_R R p.1 p.2‖ ^ 4)
          ((nnvolume.restrict (Set.Ioc s t)).prod P) := by
        have hps := isStronglyPredictable_predictableLeftSample (hXR_sa R)
        have heq : (fun p : ℝ≥0 × Ω ↦ ‖X_R R p.1 p.2‖ ^ 4) =
            fun p ↦ ‖predictableLeftSample (X_R R) p.1 p.2‖ ^ 4 := by
          ext ⟨u, ω⟩; rw [predictableLeftSample_eq_of_continuous (hXR_cont R ω) u]
        rw [heq]
        have hfin : IsFiniteMeasure (nnvolume.restrict (Set.Ioc s t)) :=
          ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
        refine Integrable.of_bound
          (((hps.mono 𝒢.predictable_le_prod).norm).pow 4).aestronglyMeasurable
          (((R : ℝ) + 1) ^ 4) (.of_forall fun p ↦ ?_)
        rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 4),
          predictableLeftSample_eq_of_continuous (hXR_cont R p.2) p.1]
        exact pow_le_pow_left₀ (norm_nonneg _) (hXR_norm R p.1 p.2) 4
      have hIoc_XR4_le :
          ∫ ω, (∫ u in Set.Ioc s t, ‖X_R R u ω‖ ^ 4 ∂nnvolume) ∂P ≤
            C₄ * ((t : ℝ) - (s : ℝ)) := by
        rw [← integral_prod_symm _ hXR_prod_pow4, integral_prod _ hXR_prod_pow4]
        have hfin : IsFiniteMeasure (nnvolume.restrict (Set.Ioc s t)) :=
          ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
        calc ∫ u, (∫ ω, ‖X_R R u ω‖ ^ 4 ∂P) ∂(nnvolume.restrict (Set.Ioc s t))
            ≤ ∫ _u, C₄ ∂(nnvolume.restrict (Set.Ioc s t)) := by
              refine integral_mono_ae hXR_prod_pow4.integral_prod_left (integrable_const _) ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
              exact hbound_R R u (hu.2.trans ht)
          _ = C₄ * ((t : ℝ) - (s : ℝ)) := by
              rw [integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ,
                nnvolume_Ioc, ENNReal.coe_toReal, NNReal.coe_sub hst, mul_comm]
      have hnull_st :
          ((nnvolume.restrict (Set.Ioc s t)).prod P)
            ((Set.Ioc s t)ᶜ ×ˢ (Set.univ : Set Ω)) = 0 := by
        rw [Measure.prod_prod, Measure.restrict_apply measurableSet_Ioc.compl,
          Set.compl_inter_self, measure_empty, zero_mul]
      have hb_prod4_int (i : Fin d) : Integrable (fun p : ℝ≥0 × Ω ↦ (b_cut i p.1 p.2) ^ 4)
          ((nnvolume.restrict (Set.Ioc s t)).prod P) := by
        have hfin : IsFiniteMeasure (nnvolume.restrict (Set.Ioc s t)) :=
          ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
        have hm : StronglyMeasurable (fun p : ℝ≥0 × Ω ↦ (b_cut i p.1 p.2) ^ 4) :=
          ((isMultiItoProcess_iff.mp (hMulti R i)).2.2.2.2.2.1.isStronglyPredictable.mono
            𝒢.predictable_le_prod).pow 4
        refine Integrable.of_bound hm.aestronglyMeasurable (M_R ^ 4) (.of_forall fun p ↦ ?_)
        rw [norm_pow, Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hb_cut_bdd i p.1 p.2) 4
      have hσ_prod4_int (i : Fin d) :
          Integrable (fun p : ℝ≥0 × Ω ↦ (∑ j : Fin m, (σ_cut i j p.1 p.2) ^ 2) ^ 2)
            ((nnvolume.restrict (Set.Ioc s t)).prod P) := by
        have hfin : IsFiniteMeasure (nnvolume.restrict (Set.Ioc s t)) :=
          ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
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
          _ = (m : ℝ) * M_R ^ 2 := by
              simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hcoord_inc (i : Fin d) :
          ∫ ω, (Y_R i t ω - Y_R i s ω) ^ 4 ∂P ≤
            8 * ((t : ℝ) - (s : ℝ)) ^ 3 *
              (∫ p, (b_cut i p.1 p.2) ^ 4 ∂((nnvolume.restrict (Set.Ioc s t)).prod P)) +
            8 * 36 * ((t : ℝ) - (s : ℝ)) *
              (∫ p, (∑ j : Fin m, (σ_cut i j p.1 p.2) ^ 2) ^ 2
                ∂((nnvolume.restrict (Set.Ioc s t)).prod P)) := by
        have hmp := isMultiItoProcess_iff.mp (hMulti R i)
        have hdec_t := hmp.2.2.2.2.2.2.2 t
        have hdec_s := hmp.2.2.2.2.2.2.2 s
        have hσ_bi := hmp.2.2.2.2.2.2.1
        have hb_cut_int (ω : Ω) :
            IntegrableOn (fun u ↦ b_cut i u ω) (Set.Ioc 0 t) nnvolume := by
          have hmeas : Measurable (fun u ↦ b_cut i u ω) :=
            ((hmp.2.2.2.2.2.1.isStronglyPredictable.mono 𝒢.predictable_le_prod).measurable.comp
              (measurable_id.prodMk measurable_const))
          refine IntegrableOn.of_bound (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top)
            hmeas.aestronglyMeasurable M_R (.of_forall fun u ↦ ?_)
          rw [Real.norm_eq_abs]; exact hb_cut_bdd i u ω
        have hb_cut2_int (ω : Ω) :
            IntegrableOn (fun u ↦ (b_cut i u ω) ^ 2) (Set.Ioc s t) nnvolume := by
          have hmeas : Measurable (fun u ↦ (b_cut i u ω) ^ 2) :=
            ((hmp.2.2.2.2.2.1.isStronglyPredictable.mono 𝒢.predictable_le_prod).measurable.comp
              (measurable_id.prodMk measurable_const)).pow_const 2
          refine IntegrableOn.of_bound (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top)
            hmeas.aestronglyMeasurable (M_R ^ 2) (.of_forall fun u ↦ ?_)
          rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hb_cut_bdd i u ω) 2
        have hb_cut4_int (ω : Ω) :
            IntegrableOn (fun u ↦ (b_cut i u ω) ^ 4) (Set.Ioc s t) nnvolume := by
          have hmeas : Measurable (fun u ↦ (b_cut i u ω) ^ 4) :=
            ((hmp.2.2.2.2.2.1.isStronglyPredictable.mono 𝒢.predictable_le_prod).measurable.comp
              (measurable_id.prodMk measurable_const)).pow_const 4
          refine IntegrableOn.of_bound (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top)
            hmeas.aestronglyMeasurable (M_R ^ 4) (.of_forall fun u ↦ ?_)
          rw [norm_pow, Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hb_cut_bdd i u ω) 4
        have hσ_cut2_int (j : Fin m) (ω : Ω) :
            IntegrableOn (fun u ↦ (σ_cut i j u ω) ^ 2) (Set.Ioc s t) nnvolume := by
          have hmeas : Measurable (fun u ↦ (σ_cut i j u ω) ^ 2) :=
            (((hσ_bi j).isStronglyPredictable.mono 𝒢.predictable_le_prod).measurable.comp
              (measurable_id.prodMk measurable_const)).pow_const 2
          refine IntegrableOn.of_bound (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top)
            hmeas.aestronglyMeasurable (M_R ^ 2) (.of_forall fun u ↦ ?_)
          rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hσ_cut_bdd i j u ω) 2
        have hinc_ae : (fun ω ↦ Y_R i t ω - Y_R i s ω) =ᵐ[P]
            fun ω ↦ (∫ u in Set.Ioc s t, b_cut i u ω ∂nnvolume) +
              (indepMultiIto hB' (σ_cut i) t ω - indepMultiIto hB' (σ_cut i) s ω) := by
          filter_upwards [hdec_t, hdec_s] with ω hωt hωs
          dsimp only [Y_R] at hωt hωs ⊢
          rw [hωt, hωs]
          have hsub_b : (∫ u in Set.Ioc 0 t, b_cut i u ω ∂nnvolume) -
              (∫ u in Set.Ioc 0 s, b_cut i u ω ∂nnvolume) =
              ∫ u in Set.Ioc s t, b_cut i u ω ∂nnvolume := by
            rw [← Set.Ioc_union_Ioc_eq_Ioc (zero_le (a := s)) hst,
              setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
                ((hb_cut_int ω).mono_set (Set.Ioc_subset_Ioc_right hst))
                ((hb_cut_int ω).mono_set (Set.Ioc_subset_Ioc_left (zero_le (a := s)))),
              add_sub_cancel_left]
          simp only [indepMultiIto_apply]
          linarith
        have hQ_bdd_ae : ∀ᵐ ω ∂P,
            0 ≤ multiItoQuadVar (σ_cut i) t ω - multiItoQuadVar (σ_cut i) s ω ∧
            multiItoQuadVar (σ_cut i) t ω - multiItoQuadVar (σ_cut i) s ω ≤
              (m : ℝ) * M_R ^ 2 * ((t : ℝ) - (s : ℝ)) := by
          filter_upwards [multiItoQuadVar_sub_ae_eq
            (fun j ↦ (hσ_bi j).locallyBrownianIntegrable) hst] with ω hω
          rw [hω]
          refine ⟨setIntegral_nonneg measurableSet_Ioc fun _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ sq_nonneg _, ?_⟩
          calc ∫ u in Set.Ioc s t, (∑ j : Fin m, (σ_cut i j u ω) ^ 2) ∂nnvolume
              ≤ ∫ _u in Set.Ioc s t, (m : ℝ) * M_R ^ 2 ∂nnvolume :=
                setIntegral_mono (integrable_finsetSum Finset.univ fun j _ ↦ hσ_cut2_int j ω)
                  (integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top))
                  fun u ↦ by
                    calc ∑ j : Fin m, (σ_cut i j u ω) ^ 2
                        ≤ ∑ _j : Fin m, M_R ^ 2 := Finset.sum_le_sum fun j _ ↦ by
                          rw [← sq_abs]
                          exact pow_le_pow_left₀ (abs_nonneg _) (hσ_cut_bdd i j u ω) 2
                      _ = (m : ℝ) * M_R ^ 2 := by
                          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            _ = (m : ℝ) * M_R ^ 2 * ((t : ℝ) - (s : ℝ)) := by
                rw [setIntegral_const, Measure.real,
                  nnvolume_Ioc, ENNReal.coe_toReal, NNReal.coe_sub hst, smul_eq_mul, mul_comm]
        have hQ2_int : Integrable
            (fun ω ↦ (multiItoQuadVar (σ_cut i) t ω - multiItoQuadVar (σ_cut i) s ω) ^ 2) P := by
          have hm : StronglyMeasurable[𝒢 t]
              (fun ω ↦ (multiItoQuadVar (σ_cut i) t ω - multiItoQuadVar (σ_cut i) s ω) ^ 2) :=
            (((isStronglyPredictable_multiItoQuadVar fun j ↦
              (hσ_bi j).isStronglyPredictable).stronglyAdapted t).sub
              (((isStronglyPredictable_multiItoQuadVar fun j ↦
                (hσ_bi j).isStronglyPredictable).stronglyAdapted s).mono
                (Filtration.mono (ℱ.ambientNullAugmentation P) hst))).pow 2
          refine Integrable.of_bound ((hm.mono (𝒢.le t)).aestronglyMeasurable)
            (((m : ℝ) * M_R ^ 2 * ((t : ℝ) - (s : ℝ))) ^ 2) (hQ_bdd_ae.mono fun ω hω ↦ ?_)
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ hω.1 hω.2 2
        have hbdg := IsFilteredIndepPreBrownian.integral_pow_four_indepMultiIto_sub_le
          hB' hB_cont hσ_bi hst hQ2_int
        have hM4_int : Integrable
            (fun ω ↦ (indepMultiIto hB' (σ_cut i) t ω - indepMultiIto hB' (σ_cut i) s ω) ^ 4) P :=
          IsFilteredIndepPreBrownian.integrable_pow_four_indepMultiIto_sub
            hB' hB_cont hσ_bi hst hQ2_int
        have hQ_sq_ae : ∀ᵐ ω ∂P,
            (multiItoQuadVar (σ_cut i) t ω - multiItoQuadVar (σ_cut i) s ω) ^ 2 ≤
              ((t : ℝ) - (s : ℝ)) *
                ∫ u in Set.Ioc s t, (∑ j : Fin m, (σ_cut i j u ω) ^ 2) ^ 2 ∂nnvolume := by
          filter_upwards [multiItoQuadVar_sub_ae_eq
            (fun j ↦ (hσ_bi j).locallyBrownianIntegrable) hst] with ω hω
          rw [hω]
          have h1 : IntegrableOn (fun u ↦ ∑ j : Fin m, (σ_cut i j u ω) ^ 2)
              (Set.Ioc s t) nnvolume :=
            integrable_finsetSum Finset.univ fun j _ ↦ hσ_cut2_int j ω
          have h2 : IntegrableOn (fun u ↦ (∑ j : Fin m, (σ_cut i j u ω) ^ 2) ^ 2)
              (Set.Ioc s t) nnvolume := by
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
          exact sq_setIntegral_Ioc_le_of_le hst h1 h2
        have hQ_int_le :
            ∫ ω, (multiItoQuadVar (σ_cut i) t ω - multiItoQuadVar (σ_cut i) s ω) ^ 2 ∂P ≤
              ((t : ℝ) - (s : ℝ)) * ∫ p, (∑ j : Fin m, (σ_cut i j p.1 p.2) ^ 2) ^ 2
                ∂((nnvolume.restrict (Set.Ioc s t)).prod P) := by
          have hinner_int : Integrable (fun ω ↦ ((t : ℝ) - (s : ℝ)) *
              ∫ u in Set.Ioc s t, (∑ j : Fin m, (σ_cut i j u ω) ^ 2) ^ 2 ∂nnvolume) P :=
            (hσ_prod4_int i).integral_prod_right.const_mul _
          calc ∫ ω, (multiItoQuadVar (σ_cut i) t ω - multiItoQuadVar (σ_cut i) s ω) ^ 2 ∂P
              ≤ ∫ ω, ((t : ℝ) - (s : ℝ)) * ∫ u in Set.Ioc s t,
                  (∑ j : Fin m, (σ_cut i j u ω) ^ 2) ^ 2 ∂nnvolume ∂P :=
                integral_mono_ae hQ2_int hinner_int hQ_sq_ae
            _ = ((t : ℝ) - (s : ℝ)) *
                  ∫ ω, (∫ u, (∑ j : Fin m, (σ_cut i j u ω) ^ 2) ^ 2
                    ∂(nnvolume.restrict (Set.Ioc s t))) ∂P :=
                integral_const_mul _ _
            _ = ((t : ℝ) - (s : ℝ)) * ∫ p, (∑ j : Fin m, (σ_cut i j p.1 p.2) ^ 2) ^ 2
                  ∂((nnvolume.restrict (Set.Ioc s t)).prod P) := by
                rw [integral_prod_symm _ (hσ_prod4_int i)]
        have h_b_int : Integrable (fun ω ↦ (∫ u in Set.Ioc s t, b_cut i u ω ∂nnvolume) ^ 4) P := by
          have hinner_int : Integrable (fun ω ↦ ((t : ℝ) - (s : ℝ)) ^ 3 *
              ∫ u in Set.Ioc s t, (b_cut i u ω) ^ 4 ∂nnvolume) P :=
            (hb_prod4_int i).integral_prod_right.const_mul (((t : ℝ) - (s : ℝ)) ^ 3)
          have heq : (fun ω ↦ ∫ u in Set.Ioc s t, b_cut i u ω ∂nnvolume) =
              fun ω ↦ (∫ u in Set.Ioc 0 t, b_cut i u ω ∂nnvolume) -
                (∫ u in Set.Ioc 0 s, b_cut i u ω ∂nnvolume) := by
            ext ω
            rw [← Set.Ioc_union_Ioc_eq_Ioc (zero_le (a := s)) hst,
              setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
                ((hb_cut_int ω).mono_set (Set.Ioc_subset_Ioc_right hst))
                ((hb_cut_int ω).mono_set (Set.Ioc_subset_Ioc_left (zero_le (a := s)))),
              add_sub_cancel_left]
          have hm1 : AEStronglyMeasurable
              (fun ω ↦ ∫ u in Set.Ioc s t, b_cut i u ω ∂nnvolume) P := by
            rw [heq]
            exact ((((isStronglyPredictable_integral_Ioc
              hmp.2.2.2.2.2.1.isStronglyPredictable).stronglyAdapted t).mono (𝒢.le t)).sub
              (((isStronglyPredictable_integral_Ioc
                hmp.2.2.2.2.2.1.isStronglyPredictable).stronglyAdapted s).mono
                (𝒢.le s))).aestronglyMeasurable
          refine hinner_int.mono' (hm1.pow 4) (.of_forall fun ω ↦ ?_)
          rw [Real.norm_of_nonneg (Even.pow_nonneg (by decide) _)]
          exact pow_four_setIntegral_Ioc_le_of_le hst
            ((hb_cut_int ω).mono_set (Set.Ioc_subset_Ioc_left (zero_le (a := s))))
            (hb_cut2_int ω) (hb_cut4_int ω)
        have hb_int_le : ∫ ω, (∫ u in Set.Ioc s t, b_cut i u ω ∂nnvolume) ^ 4 ∂P ≤
            ((t : ℝ) - (s : ℝ)) ^ 3 *
              ∫ p, (b_cut i p.1 p.2) ^ 4 ∂((nnvolume.restrict (Set.Ioc s t)).prod P) := by
          have hinner_int : Integrable (fun ω ↦ ((t : ℝ) - (s : ℝ)) ^ 3 *
              ∫ u in Set.Ioc s t, (b_cut i u ω) ^ 4 ∂nnvolume) P :=
            (hb_prod4_int i).integral_prod_right.const_mul (((t : ℝ) - (s : ℝ)) ^ 3)
          calc ∫ ω, (∫ u in Set.Ioc s t, b_cut i u ω ∂nnvolume) ^ 4 ∂P
              ≤ ∫ ω, ((t : ℝ) - (s : ℝ)) ^ 3 *
                  ∫ u in Set.Ioc s t, (b_cut i u ω) ^ 4 ∂nnvolume ∂P :=
                integral_mono h_b_int hinner_int fun ω ↦
                  pow_four_setIntegral_Ioc_le_of_le hst
                    ((hb_cut_int ω).mono_set (Set.Ioc_subset_Ioc_left (zero_le (a := s))))
                    (hb_cut2_int ω) (hb_cut4_int ω)
            _ = ((t : ℝ) - (s : ℝ)) ^ 3 *
                  ∫ ω, (∫ u, (b_cut i u ω) ^ 4 ∂(nnvolume.restrict (Set.Ioc s t))) ∂P :=
                integral_const_mul _ _
            _ = ((t : ℝ) - (s : ℝ)) ^ 3 *
                  ∫ p, (b_cut i p.1 p.2) ^ 4 ∂((nnvolume.restrict (Set.Ioc s t)).prod P) := by
                rw [integral_prod_symm _ (hb_prod4_int i)]
        have hY_inc_int : Integrable (fun ω ↦ (Y_R i t ω - Y_R i s ω) ^ 4) P := by
          have hm : AEStronglyMeasurable (fun ω ↦ (Y_R i t ω - Y_R i s ω) ^ 4) P :=
            ((((hmp.2.2.1.stronglyAdapted t).mono (𝒢.le t)).sub
              ((hmp.2.2.1.stronglyAdapted s).mono (𝒢.le s))).pow 4).aestronglyMeasurable
          refine ((h_b_int.add hM4_int).const_mul 8).mono' hm (hinc_ae.mono fun ω hω ↦ ?_)
          dsimp only at hω ⊢
          rw [Real.norm_of_nonneg (Even.pow_nonneg (by decide) _), hω]
          exact add_pow_four_le _ _
        calc ∫ ω, (Y_R i t ω - Y_R i s ω) ^ 4 ∂P
            ≤ ∫ ω, 8 * ((∫ u in Set.Ioc s t, b_cut i u ω ∂nnvolume) ^ 4 +
                (indepMultiIto hB' (σ_cut i) t ω - indepMultiIto hB' (σ_cut i) s ω) ^ 4) ∂P := by
              refine integral_mono_ae hY_inc_int ((h_b_int.add hM4_int).const_mul 8)
                (hinc_ae.mono fun ω hω ↦ ?_)
              dsimp only at hω ⊢
              rw [hω]
              exact add_pow_four_le _ _
          _ = 8 * (∫ ω, (∫ u in Set.Ioc s t, b_cut i u ω ∂nnvolume) ^ 4 ∂P) +
                8 * (∫ ω, (indepMultiIto hB' (σ_cut i) t ω -
                  indepMultiIto hB' (σ_cut i) s ω) ^ 4 ∂P) := by
              rw [integral_const_mul,
                integral_add (f := fun ω ↦ (∫ u in Set.Ioc s t, b_cut i u ω ∂nnvolume) ^ 4)
                  (g := fun ω ↦ (indepMultiIto hB' (σ_cut i) t ω -
                    indepMultiIto hB' (σ_cut i) s ω) ^ 4)
                  h_b_int hM4_int,
                mul_add]
          _ ≤ 8 * ((t : ℝ) - (s : ℝ)) ^ 3 *
                (∫ p, (b_cut i p.1 p.2) ^ 4 ∂((nnvolume.restrict (Set.Ioc s t)).prod P)) +
              8 * 36 * ((t : ℝ) - (s : ℝ)) *
                (∫ p, (∑ j : Fin m, (σ_cut i j p.1 p.2) ^ 2) ^ 2
                  ∂((nnvolume.restrict (Set.Ioc s t)).prod P)) := by
              refine add_le_add ?_ ?_
              · calc 8 * ∫ ω, (∫ u in Set.Ioc s t, b_cut i u ω ∂nnvolume) ^ 4 ∂P
                    ≤ 8 * (((t : ℝ) - (s : ℝ)) ^ 3 *
                        ∫ p, (b_cut i p.1 p.2) ^ 4 ∂((nnvolume.restrict (Set.Ioc s t)).prod P)) :=
                      mul_le_mul_of_nonneg_left hb_int_le (by norm_num)
                  _ = _ := by ring
              · calc 8 * ∫ ω, (indepMultiIto hB' (σ_cut i) t ω -
                        indepMultiIto hB' (σ_cut i) s ω) ^ 4 ∂P
                    ≤ 8 * (36 * (((t : ℝ) - (s : ℝ)) *
                        ∫ p, (∑ j : Fin m, (σ_cut i j p.1 p.2) ^ 2) ^ 2
                          ∂((nnvolume.restrict (Set.Ioc s t)).prod P))) :=
                      mul_le_mul_of_nonneg_left
                        (hbdg.trans (mul_le_mul_of_nonneg_left hQ_int_le (by norm_num)))
                        (by norm_num)
                  _ = _ := by ring
      have hdom_b4 : Integrable
          (fun p : ℝ≥0 × Ω ↦ 8 * ‖b 0‖ ^ 4 + 8 * L ^ 4 * ‖X_R R p.1 p.2‖ ^ 4)
          ((nnvolume.restrict (Set.Ioc s t)).prod P) := by
        have hfin : IsFiniteMeasure (nnvolume.restrict (Set.Ioc s t)) :=
          ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
        exact (integrable_const _).add (hXR_prod_pow4.const_mul _)
      have hdom_σ4 : Integrable
          (fun p : ℝ≥0 × Ω ↦ 8 * (sdeFrobeniusSq (σ 0)) ^ 2 + 8 * L ^ 4 * ‖X_R R p.1 p.2‖ ^ 4)
          ((nnvolume.restrict (Set.Ioc s t)).prod P) := by
        have hfin : IsFiniteMeasure (nnvolume.restrict (Set.Ioc s t)) :=
          ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
        exact (integrable_const _).add (hXR_prod_pow4.const_mul _)
      have hconst_b_le :
          ∫ p, (8 * ‖b 0‖ ^ 4 + 8 * L ^ 4 * ‖X_R R p.1 p.2‖ ^ 4)
            ∂((nnvolume.restrict (Set.Ioc s t)).prod P) ≤
            (8 * ‖b 0‖ ^ 4 + 8 * L ^ 4 * C₄) * ((t : ℝ) - (s : ℝ)) := by
        have hfin : IsFiniteMeasure (nnvolume.restrict (Set.Ioc s t)) :=
          ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
        rw [integral_add (f := fun _ : ℝ≥0 × Ω ↦ 8 * ‖b 0‖ ^ 4)
            (g := fun p : ℝ≥0 × Ω ↦ 8 * L ^ 4 * ‖X_R R p.1 p.2‖ ^ 4)
            (integrable_const _) (hXR_prod_pow4.const_mul _),
          integral_const, smul_eq_mul, Measure.real, ← Set.univ_prod_univ, Measure.prod_prod,
          Measure.restrict_apply_univ, nnvolume_Ioc, measure_univ (μ := P), mul_one,
          ENNReal.coe_toReal, NNReal.coe_sub hst, mul_comm ((t : ℝ) - (s : ℝ)) _,
          integral_const_mul, integral_prod_symm _ hXR_prod_pow4]
        linarith [mul_le_mul_of_nonneg_left hIoc_XR4_le (by positivity : 0 ≤ 8 * L ^ 4)]
      have hconst_σ_le :
          ∫ p, (8 * (sdeFrobeniusSq (σ 0)) ^ 2 + 8 * L ^ 4 * ‖X_R R p.1 p.2‖ ^ 4)
            ∂((nnvolume.restrict (Set.Ioc s t)).prod P) ≤
            (8 * (sdeFrobeniusSq (σ 0)) ^ 2 + 8 * L ^ 4 * C₄) * ((t : ℝ) - (s : ℝ)) := by
        have hfin : IsFiniteMeasure (nnvolume.restrict (Set.Ioc s t)) :=
          ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
        rw [integral_add (f := fun _ : ℝ≥0 × Ω ↦ 8 * (sdeFrobeniusSq (σ 0)) ^ 2)
            (g := fun p : ℝ≥0 × Ω ↦ 8 * L ^ 4 * ‖X_R R p.1 p.2‖ ^ 4)
            (integrable_const _) (hXR_prod_pow4.const_mul _),
          integral_const, smul_eq_mul, Measure.real, ← Set.univ_prod_univ, Measure.prod_prod,
          Measure.restrict_apply_univ, nnvolume_Ioc, measure_univ (μ := P), mul_one,
          ENNReal.coe_toReal, NNReal.coe_sub hst, mul_comm ((t : ℝ) - (s : ℝ)) _,
          integral_const_mul, integral_prod_symm _ hXR_prod_pow4]
        linarith [mul_le_mul_of_nonneg_left hIoc_XR4_le (by positivity : 0 ≤ 8 * L ^ 4)]
      have hb_sum4_le :
          (∑ i : Fin d, ∫ p, (b_cut i p.1 p.2) ^ 4 ∂((nnvolume.restrict (Set.Ioc s t)).prod P)) ≤
            (8 * ‖b 0‖ ^ 4 + 8 * L ^ 4 * C₄) * ((t : ℝ) - (s : ℝ)) := by
        rw [← integral_finsetSum Finset.univ fun i _ ↦ hb_prod4_int i]
        refine (integral_mono_ae (integrable_finsetSum Finset.univ fun i _ ↦ hb_prod4_int i)
          hdom_b4 ?_).trans hconst_b_le
        filter_upwards [compl_mem_ae_iff.mpr hnull_st] with p hp
        have hp1 : p.1 ≤ T := (by simpa using hp : p.1 ∈ Set.Ioc s t).2.trans ht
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
      have hσ_sum4_le :
          (∑ i : Fin d, ∫ p, (∑ j : Fin m, (σ_cut i j p.1 p.2) ^ 2) ^ 2
            ∂((nnvolume.restrict (Set.Ioc s t)).prod P)) ≤
            (8 * (sdeFrobeniusSq (σ 0)) ^ 2 + 8 * L ^ 4 * C₄) * ((t : ℝ) - (s : ℝ)) := by
        rw [← integral_finsetSum Finset.univ fun i _ ↦ hσ_prod4_int i]
        refine (integral_mono_ae (integrable_finsetSum Finset.univ fun i _ ↦ hσ_prod4_int i)
          hdom_σ4 ?_).trans hconst_σ_le
        filter_upwards [compl_mem_ae_iff.mpr hnull_st] with p hp
        have hp1 : p.1 ≤ T := (by simpa using hp : p.1 ∈ Set.Ioc s t).2.trans ht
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
      have hXR_inc4_int : Integrable (fun ω ↦ ‖X_R R t ω - X_R R s ω‖ ^ 4) P :=
        Integrable.of_bound
          ((((((hXR_sa R t).mono (𝒢.le t)).sub
            ((hXR_sa R s).mono (𝒢.le s))).norm).pow 4)).aestronglyMeasurable
          ((2 * ((R : ℝ) + 1)) ^ 4) (.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 4)]
            exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (by
              linarith [hXR_norm R t ω, hXR_norm R s ω])) 4)
      have hY_inc4_int (i : Fin d) : Integrable (fun ω ↦ (Y_R i t ω - Y_R i s ω) ^ 4) P := by
        have hmp := isMultiItoProcess_iff.mp (hMulti R i)
        refine Integrable.of_bound
          (((((hmp.2.2.1.stronglyAdapted t).mono (𝒢.le t)).sub
            ((hmp.2.2.1.stronglyAdapted s).mono (𝒢.le s))).pow 4)).aestronglyMeasurable
          ((2 * ((R : ℝ) + 1)) ^ 4)
          (stoppedCoordProcess_ae_eq_min (.of_forall (hXR_cont R)) T i |>.mono fun ω hω ↦ by
            dsimp only [Y_R]
            rw [norm_pow, Real.norm_eq_abs, hω t, hω s, min_eq_left ht, min_eq_left hs]
            refine (pow_le_pow_left₀ (abs_nonneg _)
              (by simpa only [PiLp.sub_apply] using
                abs_ofLp_le_norm (X_R R t ω - X_R R s ω) i) 4).trans ?_
            exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (by
              linarith [hXR_norm R t ω, hXR_norm R s ω])) 4)
      have hts2_le : ((t : ℝ) - (s : ℝ)) ^ 2 ≤ (T : ℝ) ^ 2 :=
        pow_le_pow_left₀ hts_nn hts_le_T 2
      have hb4_nn : 0 ≤ ∑ i : Fin d,
          ∫ p, (b_cut i p.1 p.2) ^ 4 ∂((nnvolume.restrict (Set.Ioc s t)).prod P) :=
        Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ Even.pow_nonneg (by decide) _
      calc ∫ ω, ‖X_R R t ω - X_R R s ω‖ ^ 4 ∂P
          ≤ ∫ ω, (d : ℝ) * ∑ i : Fin d, (Y_R i t ω - Y_R i s ω) ^ 4 ∂P := by
            refine integral_mono_ae hXR_inc4_int
              ((integrable_finsetSum Finset.univ fun i _ ↦ hY_inc4_int i).const_mul (d : ℝ)) ?_
            filter_upwards [ae_all_iff.mpr fun i ↦
              stoppedCoordProcess_ae_eq_min (.of_forall (hXR_cont R)) T i] with ω hω
            refine (euclideanSpace_norm_pow_four_le (X_R R t ω - X_R R s ω)).trans_eq ?_
            congr 1
            exact Finset.sum_congr rfl fun i _ ↦ by
              dsimp only [Y_R]; rw [hω i t, hω i s, min_eq_left ht, min_eq_left hs]; rfl
        _ = (d : ℝ) * ∑ i : Fin d, ∫ ω, (Y_R i t ω - Y_R i s ω) ^ 4 ∂P := by
            rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hY_inc4_int i]
        _ ≤ (d : ℝ) * ∑ i : Fin d,
              (8 * ((t : ℝ) - (s : ℝ)) ^ 3 *
                (∫ p, (b_cut i p.1 p.2) ^ 4 ∂((nnvolume.restrict (Set.Ioc s t)).prod P)) +
              8 * 36 * ((t : ℝ) - (s : ℝ)) *
                (∫ p, (∑ j : Fin m, (σ_cut i j p.1 p.2) ^ 2) ^ 2
                  ∂((nnvolume.restrict (Set.Ioc s t)).prod P))) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hcoord_inc i) (Nat.cast_nonneg d)
        _ = (d : ℝ) * (8 * ((t : ℝ) - (s : ℝ)) ^ 3 *
              (∑ i : Fin d, ∫ p, (b_cut i p.1 p.2) ^ 4
                ∂((nnvolume.restrict (Set.Ioc s t)).prod P)) +
            8 * 36 * ((t : ℝ) - (s : ℝ)) *
              (∑ i : Fin d, ∫ p, (∑ j : Fin m, (σ_cut i j p.1 p.2) ^ 2) ^ 2
                ∂((nnvolume.restrict (Set.Ioc s t)).prod P))) := by
            simp only [Finset.sum_add_distrib, Finset.mul_sum]
        _ ≤ (d : ℝ) * (8 * ((t : ℝ) - (s : ℝ)) * (T : ℝ) ^ 2 *
              ((8 * ‖b 0‖ ^ 4 + 8 * L ^ 4 * C₄) * ((t : ℝ) - (s : ℝ))) +
            8 * 36 * ((t : ℝ) - (s : ℝ)) *
              ((8 * (sdeFrobeniusSq (σ 0)) ^ 2 + 8 * L ^ 4 * C₄) * ((t : ℝ) - (s : ℝ)))) := by
            have hfr0 : 0 ≤ sdeFrobeniusSq (σ 0) := sdeFrobeniusSq_nonneg _
            refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (Nat.cast_nonneg d)
            · calc 8 * ((t : ℝ) - (s : ℝ)) ^ 3 *
                    (∑ i : Fin d, ∫ p, (b_cut i p.1 p.2) ^ 4
                      ∂((nnvolume.restrict (Set.Ioc s t)).prod P))
                  = 8 * ((t : ℝ) - (s : ℝ)) * ((t : ℝ) - (s : ℝ)) ^ 2 *
                      (∑ i : Fin d, ∫ p, (b_cut i p.1 p.2) ^ 4
                        ∂((nnvolume.restrict (Set.Ioc s t)).prod P)) := by ring
                _ ≤ 8 * ((t : ℝ) - (s : ℝ)) * (T : ℝ) ^ 2 *
                      (∑ i : Fin d, ∫ p, (b_cut i p.1 p.2) ^ 4
                        ∂((nnvolume.restrict (Set.Ioc s t)).prod P)) :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left hts2_le (by positivity)) hb4_nn
                _ ≤ 8 * ((t : ℝ) - (s : ℝ)) * (T : ℝ) ^ 2 *
                      ((8 * ‖b 0‖ ^ 4 + 8 * L ^ 4 * C₄) * ((t : ℝ) - (s : ℝ))) :=
                    mul_le_mul_of_nonneg_left hb_sum4_le (by positivity)
            · exact mul_le_mul_of_nonneg_left hσ_sum4_le (by positivity)
        _ = C * ((t : ℝ) - (s : ℝ)) ^ 2 := by
            dsimp only [C]; ring
    have hlim_enorm : ∀ᵐ ω ∂P,
        Tendsto (fun R : ℕ ↦ ENNReal.ofReal (‖X_R R t ω - X_R R s ω‖ ^ 4)) atTop
          (𝓝 (ENNReal.ofReal (‖X t ω - X s ω‖ ^ 4))) := by
      filter_upwards [hlim] with ω hω
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (((continuous_norm.tendsto _).comp ((hω t ht).sub (hω s hs))).pow 4)
    have hXR_meas (R : ℕ) :
        Measurable (fun ω ↦ ENNReal.ofReal (‖X_R R t ω - X_R R s ω‖ ^ 4)) :=
      ENNReal.measurable_ofReal.comp
        ((((((hXR_sa R t).mono (𝒢.le t)).sub
          ((hXR_sa R s).mono (𝒢.le s))).norm).pow 4).measurable)
    have hXR_lint (R : ℕ) :
        ∫⁻ ω, ENNReal.ofReal (‖X_R R t ω - X_R R s ω‖ ^ 4) ∂P ≤
          ENNReal.ofReal (C * ((t : ℝ) - (s : ℝ)) ^ 2) := by
      have hmem : Integrable (fun ω ↦ ‖X_R R t ω - X_R R s ω‖ ^ 4) P :=
        Integrable.of_bound
          ((((((hXR_sa R t).mono (𝒢.le t)).sub
            ((hXR_sa R s).mono (𝒢.le s))).norm).pow 4)).aestronglyMeasurable
          ((2 * ((R : ℝ) + 1)) ^ 4) (.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 4)]
            exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (by
              linarith [hXR_norm R t ω, hXR_norm R s ω])) 4)
      rw [← ofReal_integral_eq_lintegral_ofReal hmem
        (.of_forall fun _ ↦ pow_nonneg (norm_nonneg _) 4)]
      exact ENNReal.ofReal_le_ofReal (hbound_inc_R R)
    have hX_lint : ∫⁻ ω, ENNReal.ofReal (‖X t ω - X s ω‖ ^ 4) ∂P ≤
        ENNReal.ofReal (C * ((t : ℝ) - (s : ℝ)) ^ 2) := by
      calc ∫⁻ ω, ENNReal.ofReal (‖X t ω - X s ω‖ ^ 4) ∂P
          = ∫⁻ ω, liminf (fun R : ℕ ↦ ENNReal.ofReal (‖X_R R t ω - X_R R s ω‖ ^ 4)) atTop ∂P :=
            lintegral_congr_ae (hlim_enorm.mono fun ω hω ↦ hω.liminf_eq.symm)
        _ ≤ liminf (fun R : ℕ ↦ ∫⁻ ω, ENNReal.ofReal (‖X_R R t ω - X_R R s ω‖ ^ 4) ∂P) atTop :=
            lintegral_liminf_le hXR_meas
        _ ≤ ENNReal.ofReal (C * ((t : ℝ) - (s : ℝ)) ^ 2) :=
            liminf_le_of_le (by isBoundedDefault) fun b hb ↦
              let ⟨n, hn1, hn2⟩ := (hb.and (Filter.Eventually.of_forall hXR_lint)).exists
              hn1.trans hn2
    have hX_inc_int : Integrable (fun ω ↦ ‖X t ω - X s ω‖ ^ 4) P := by
      have hm : AEStronglyMeasurable (fun ω ↦ ‖X t ω - X s ω‖ ^ 4) P :=
        ((((((hX.stronglyAdapted t).mono (ℱ.le t)).sub
          ((hX.stronglyAdapted s).mono (ℱ.le s))).norm).pow 4)).aestronglyMeasurable
      refine ⟨hm, ?_⟩
      rw [HasFiniteIntegral]
      calc ∫⁻ ω, ‖‖X t ω - X s ω‖ ^ 4‖ₑ ∂P
          = ∫⁻ ω, ENNReal.ofReal (‖X t ω - X s ω‖ ^ 4) ∂P :=
            lintegral_congr fun ω ↦ by rw [Real.eNorm_eq_ofReal (pow_nonneg (norm_nonneg _) 4)]
        _ ≤ ENNReal.ofReal (C * ((t : ℝ) - (s : ℝ)) ^ 2) := hX_lint
        _ < ∞ := ENNReal.ofReal_lt_top
    rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC0 (sq_nonneg _)),
      ofReal_integral_eq_lintegral_ofReal hX_inc_int
        (.of_forall fun _ ↦ pow_nonneg (norm_nonneg _) 4)]
    exact hX_lint
  refine ⟨C, hC0, fun s hs t ht ↦ ?_⟩
  rcases le_total s t with hst | hts
  · rw [sq_abs]; exact hle_of_le hst ht
  · have hrew : (fun ω ↦ ‖X t ω - X s ω‖ ^ 4) = fun ω ↦ ‖X s ω - X t ω‖ ^ 4 := by
      ext ω; rw [norm_sub_rev]
    rw [hrew, abs_sub_comm, sq_abs]
    exact hle_of_le hts hs

end FourthMomentIncrements

/-! ### Second-moment temporal Hölder increment bound -/

section SecondMomentIncrements

/-- **Second-moment temporal Hölder bound**: for any strong solution `X` on `[0, T]` with
globally Lipschitz coefficients `(b, σ)` and $L^2(\mathcal{F}_0, P)$ initial datum `X₀`,
$\mathbb{E}[\lVert X_t - X_s\rVert^2] \le C \lvert t - s\rvert$ for all $s, t \le T$. -/
theorem integral_norm_sub_sq_le_of_solvesMultidimItoSDE
    {d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ j : Fin m, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {T : ℝ≥0} {X₀ : Ω → Euc(d)} {b : Euc(d) → Euc(d)}
    {σ : Euc(d) → Matrix (Fin d) (Fin m) ℝ} {X : ℝ≥0 → Ω → Euc(d)} {L : ℝ}
    (hX : SolvesMultidimItoSDE hB T X₀ b σ X)
    (hcoeff : IsMultidimLipschitzCoeff b σ L)
    (hX₀_meas : Measurable[ℱ 0] X₀)
    (hX₀_L2 : MemLp (fun ω ↦ ‖X₀ ω‖) 2 P) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ s ≤ T, ∀ t ≤ T, ∫ ω, ‖X t ω - X s ω‖ ^ 2 ∂P ≤ C * |((t : ℝ) - (s : ℝ))| := by
  have := hB.isProbabilityMeasure
  obtain ⟨C₂, hC20, hX_L2, hb_bi, hσ_bi⟩ :=
    memLp_and_integral_sq_le_of_solvesMultidimItoSDE hB hB_cont hX hcoeff hX₀_meas hX₀_L2
  let C : ℝ := (2 * (m : ℝ) + 2) * ((T : ℝ) * (2 * ‖b 0‖ ^ 2 + 2 * L ^ 2 * C₂) +
    (d : ℝ) * (2 * sdeFrobeniusSq (σ 0) + 2 * L ^ 2 * C₂))
  have hC0 : 0 ≤ C := by
    have hfr : 0 ≤ sdeFrobeniusSq (σ 0) := sdeFrobeniusSq_nonneg _
    positivity
  let X_pred := stoppedStateProcess T X
  have hX_pred_ae : ∀ᵐ ω ∂P, ∀ u : ℝ≥0, X_pred u ω = X (min u T) ω :=
    stoppedStateProcess_ae_eq_min hX.ae_continuous T
  have hle_of_le {s t : ℝ≥0} (hst : s ≤ t) (ht : t ≤ T) :
      ∫ ω, ‖X t ω - X s ω‖ ^ 2 ∂P ≤ C * ((t : ℝ) - (s : ℝ)) := by
    have hs : s ≤ T := hst.trans ht
    have hts_nn : 0 ≤ (t : ℝ) - (s : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)
    have hts_le_T : (t : ℝ) - (s : ℝ) ≤ (T : ℝ) := by
      have : (t : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr ht
      linarith [s.coe_nonneg]
    have h1_loc : LocallyBrownianIntegrable ℱ P (1 : ℝ≥0 → Ω → ℝ) :=
      locallyBrownianIntegrable_of_adapted_continuous (fun _ ↦ measurable_const)
        (fun _ ↦ continuous_const)
    let b_cut (i : Fin d) (u : ℝ≥0) (ω : Ω) : ℝ := if u ≤ T then (b (X_pred u ω)).ofLp i else 0
    let σ_cut (i : Fin d) (j : Fin m) (u : ℝ≥0) (ω : Ω) : ℝ :=
      if u ≤ T then σ (X u ω) i j else 0
    have hcoord_sq (i : Fin d) :
        ∫ ω, ((X t ω).ofLp i - (X s ω).ofLp i) ^ 2 ∂P ≤
          (2 * (m : ℝ) + 2) * (((t : ℝ) - (s : ℝ)) *
            (∫ p, (b_cut i p.1 p.2) ^ 2 ∂((timeMeasure t).prod P) -
              ∫ p, (b_cut i p.1 p.2) ^ 2 ∂((timeMeasure s).prod P)) +
            ∑ j : Fin m, (∫ p, (σ_cut i j p.1 p.2) ^ 2 ∂((timeMeasure t).prod P) -
              ∫ p, (σ_cut i j p.1 p.2) ^ 2 ∂((timeMeasure s).prod P))) := by
      have hM_eq_t (j : Fin m) :
          (hB.coord_isFilteredPreBrownianReal j).localItoIntegral (fun u ω ↦ σ (X u ω) i j) t =ᵐ[P]
          (hB.coord_isFilteredPreBrownianReal j).itoIntegral (σ_cut i j) t := by
        let hWj := hB.coord_isFilteredPreBrownianReal j
        have h1 := (hWj.stoppedProcess_localItoIntegral_indist (hB_cont j)
          (hX.locallyBrownianIntegrable i j) (isStoppingTime_const ℱ T)).ae_eq_eval t
        have hite : (fun (u : ℝ≥0) ω' ↦ if (u : WithTop ℝ≥0) ≤ (T : WithTop ℝ≥0) then
            σ (X u ω') i j else 0) = σ_cut i j := by
          ext u ω'; dsimp only [σ_cut]
          by_cases hu : u ≤ T
          · rw [ite_eq_left (WithTop.coe_le_coe.mpr hu), ite_eq_left hu]
          · rw [ite_eq_right (fun h ↦ hu (WithTop.coe_le_coe.mp h)), ite_eq_right hu]
        rw [hite] at h1
        have h2 := (hWj.localItoIntegral_eq_itoIntegral_indist (hB_cont j) (hσ_bi i j)).ae_eq_eval t
        filter_upwards [h1, h2] with ω hω1 hω2
        change hWj.localItoIntegral (fun s ω' ↦ σ (X s ω') i j) t ω =
          hWj.itoIntegral (σ_cut i j) t ω
        have hstop : stoppedProcess (hWj.localItoIntegral fun s ω' ↦ σ (X s ω') i j)
            (fun _ ↦ (T : WithTop ℝ≥0)) t ω =
            hWj.localItoIntegral (fun s ω' ↦ σ (X s ω') i j) t ω :=
          stoppedProcess_eq_of_le (WithTop.coe_le_coe.mpr ht)
        rw [← hstop, hω1, hω2]
      have hM_eq_s (j : Fin m) :
          (hB.coord_isFilteredPreBrownianReal j).localItoIntegral (fun u ω ↦ σ (X u ω) i j) s =ᵐ[P]
          (hB.coord_isFilteredPreBrownianReal j).itoIntegral (σ_cut i j) s := by
        let hWj := hB.coord_isFilteredPreBrownianReal j
        have h1 := (hWj.stoppedProcess_localItoIntegral_indist (hB_cont j)
          (hX.locallyBrownianIntegrable i j) (isStoppingTime_const ℱ T)).ae_eq_eval s
        have hite : (fun (u : ℝ≥0) ω' ↦ if (u : WithTop ℝ≥0) ≤ (T : WithTop ℝ≥0) then
            σ (X u ω') i j else 0) = σ_cut i j := by
          ext u ω'; dsimp only [σ_cut]
          by_cases hu : u ≤ T
          · rw [ite_eq_left (WithTop.coe_le_coe.mpr hu), ite_eq_left hu]
          · rw [ite_eq_right (fun h ↦ hu (WithTop.coe_le_coe.mp h)), ite_eq_right hu]
        rw [hite] at h1
        have h2 := (hWj.localItoIntegral_eq_itoIntegral_indist (hB_cont j) (hσ_bi i j)).ae_eq_eval s
        filter_upwards [h1, h2] with ω hω1 hω2
        change hWj.localItoIntegral (fun u ω' ↦ σ (X u ω') i j) s ω =
          hWj.itoIntegral (σ_cut i j) s ω
        have hstop : stoppedProcess (hWj.localItoIntegral fun u ω' ↦ σ (X u ω') i j)
            (fun _ ↦ (T : WithTop ℝ≥0)) s ω =
            hWj.localItoIntegral (fun u ω' ↦ σ (X u ω') i j) s ω :=
          stoppedProcess_eq_of_le (WithTop.coe_le_coe.mpr hs)
        rw [← hstop, hω1, hω2]
      have hinc_ae : (fun ω ↦ (X t ω).ofLp i - (X s ω).ofLp i) =ᵐ[P]
          fun ω ↦ (∫ u in Set.Ioc s t, b_cut i u ω ∂nnvolume) +
            ∑ j : Fin m, ((hB.coord_isFilteredPreBrownianReal j).itoIntegral (σ_cut i j) t ω -
              (hB.coord_isFilteredPreBrownianReal j).itoIntegral (σ_cut i j) s ω) := by
        filter_upwards [hX.ae_eq_setIntegral_Ioc ht i, hX.ae_eq_setIntegral_Ioc hs i,
          ae_all_iff.mpr hM_eq_t, ae_all_iff.mpr hM_eq_s, hX_pred_ae,
          (hb_bi i).locallyBrownianIntegrable.ae_integrableOn_mul h1_loc]
          with ω hxt hxs hMt hMs hxp hint
        rw [hxt, hxs]
        simp only [multiLocalItoIntegral_apply]
        have hint_t : IntegrableOn (fun u ↦ b_cut i u ω) (Set.Ioc 0 t) nnvolume := by
          simpa only [Pi.one_apply, mul_one] using hint t
        have hsub_int : (∫ u in Set.Ioc 0 t, (b (X u ω)).ofLp i ∂nnvolume) -
            (∫ u in Set.Ioc 0 s, (b (X u ω)).ofLp i ∂nnvolume) =
            ∫ u in Set.Ioc s t, b_cut i u ω ∂nnvolume := by
          have hrew_t : ∫ u in Set.Ioc 0 t, (b (X u ω)).ofLp i ∂nnvolume =
              ∫ u in Set.Ioc 0 t, b_cut i u ω ∂nnvolume :=
            setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by
              have huT : u ≤ T := hu.2.trans ht
              dsimp only [b_cut]; rw [ite_eq_left huT, hxp u, min_eq_left huT]
          have hrew_s : ∫ u in Set.Ioc 0 s, (b (X u ω)).ofLp i ∂nnvolume =
              ∫ u in Set.Ioc 0 s, b_cut i u ω ∂nnvolume :=
            setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by
              have huT : u ≤ T := hu.2.trans hs
              dsimp only [b_cut]; rw [ite_eq_left huT, hxp u, min_eq_left huT]
          rw [hrew_t, hrew_s, ← Set.Ioc_union_Ioc_eq_Ioc (zero_le (a := s)) hst,
            setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
              (hint_t.mono_set (Set.Ioc_subset_Ioc_right hst))
              (hint_t.mono_set (Set.Ioc_subset_Ioc_left (zero_le (a := s)))),
            add_sub_cancel_left]
        have hsum_eq :
            (∑ j : Fin m, (hB.coord_isFilteredPreBrownianReal j).localItoIntegral
              (fun u ω' ↦ σ (X u ω') i j) t ω) -
            (∑ j : Fin m, (hB.coord_isFilteredPreBrownianReal j).localItoIntegral
              (fun u ω' ↦ σ (X u ω') i j) s ω) =
            ∑ j : Fin m, ((hB.coord_isFilteredPreBrownianReal j).itoIntegral (σ_cut i j) t ω -
              (hB.coord_isFilteredPreBrownianReal j).itoIntegral (σ_cut i j) s ω) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [hMt j, hMs j]
        linarith
      have h_b_lp : MemLp (fun ω ↦ ∫ u in Set.Ioc s t, b_cut i u ω ∂nnvolume) 2 P := by
        have heq : (fun ω ↦ ∫ u in Set.Ioc s t, b_cut i u ω ∂nnvolume) =ᵐ[P]
            fun ω ↦ (∫ u in Set.Ioc 0 t, b_cut i u ω ∂nnvolume) -
              (∫ u in Set.Ioc 0 s, b_cut i u ω ∂nnvolume) := by
          filter_upwards [(hb_bi i).locallyBrownianIntegrable.ae_integrableOn_mul h1_loc]
            with ω hint
          have hint_t : IntegrableOn (fun u ↦ b_cut i u ω) (Set.Ioc 0 t) nnvolume := by
            simpa only [Pi.one_apply, mul_one] using hint t
          rw [← Set.Ioc_union_Ioc_eq_Ioc (zero_le (a := s)) hst,
            setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
              (hint_t.mono_set (Set.Ioc_subset_Ioc_right hst))
              (hint_t.mono_set (Set.Ioc_subset_Ioc_left (zero_le (a := s)))),
            add_sub_cancel_left]
        exact ((memLp_and_integral_sq_integral_Ioc_le_general (hb_bi i) t).1.sub
          (memLp_and_integral_sq_integral_Ioc_le_general (hb_bi i) s).1).ae_eq heq.symm
      have h_b_prod_s : Integrable (fun p : ℝ≥0 × Ω ↦ (b_cut i p.1 p.2) ^ 2)
          ((timeMeasure s).prod P) := ((hb_bi i).memLp_timeMeasure s).integrable_sq
      have h_b_prod_t : Integrable (fun p : ℝ≥0 × Ω ↦ (b_cut i p.1 p.2) ^ 2)
          ((timeMeasure t).prod P) := ((hb_bi i).memLp_timeMeasure t).integrable_sq
      have h_b_prod_st : Integrable (fun p : ℝ≥0 × Ω ↦ (b_cut i p.1 p.2) ^ 2)
          ((nnvolume.restrict (Set.Ioc s t)).prod P) :=
        h_b_prod_t.mono_measure (Measure.prod_mono (by
          rw [timeMeasure_eq_nnvolume_restrict]
          exact Measure.restrict_mono (Set.Ioc_subset_Ioc_left (zero_le (a := s))) le_rfl) le_rfl)
      have hb_sq_le : ∫ ω, (∫ u in Set.Ioc s t, b_cut i u ω ∂nnvolume) ^ 2 ∂P ≤
          ((t : ℝ) - (s : ℝ)) *
            (∫ p, (b_cut i p.1 p.2) ^ 2 ∂((timeMeasure t).prod P) -
              ∫ p, (b_cut i p.1 p.2) ^ 2 ∂((timeMeasure s).prod P)) := by
        have hinner_int : Integrable
            (fun ω ↦ ((t : ℝ) - (s : ℝ)) * ∫ u in Set.Ioc s t, (b_cut i u ω) ^ 2 ∂nnvolume) P :=
          h_b_prod_st.integral_prod_right.const_mul _
        have hcs_ae : ∀ᵐ ω ∂P,
            (∫ u in Set.Ioc s t, b_cut i u ω ∂nnvolume) ^ 2 ≤
              ((t : ℝ) - (s : ℝ)) * ∫ u in Set.Ioc s t, (b_cut i u ω) ^ 2 ∂nnvolume := by
          filter_upwards [(hb_bi i).locallyBrownianIntegrable.ae_integrableOn_mul h1_loc,
            (hb_bi i).locallyBrownianIntegrable.ae_integrableOn_sq] with ω hint1 hint2
          have h1 : IntegrableOn (fun u ↦ b_cut i u ω) (Set.Ioc s t) nnvolume := by
            have ht' : IntegrableOn (fun u ↦ b_cut i u ω) (Set.Ioc 0 t) nnvolume := by
              simpa only [Pi.one_apply, mul_one] using hint1 t
            exact ht'.mono_set (Set.Ioc_subset_Ioc_left (zero_le (a := s)))
          exact sq_setIntegral_Ioc_le_of_le hst h1
            ((hint2 t).mono_set (Set.Ioc_subset_Ioc_left (zero_le (a := s))))
        have hprod_split :
            ∫ p, (b_cut i p.1 p.2) ^ 2 ∂((nnvolume.restrict (Set.Ioc s t)).prod P) =
              ∫ p, (b_cut i p.1 p.2) ^ 2 ∂((timeMeasure t).prod P) -
                ∫ p, (b_cut i p.1 p.2) ^ 2 ∂((timeMeasure s).prod P) := by
          rw [timeMeasure_eq_nnvolume_restrict, timeMeasure_eq_nnvolume_restrict,
            ← Set.Ioc_union_Ioc_eq_Ioc (zero_le (a := s)) hst,
            Measure.restrict_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc,
            Measure.add_prod, integral_add_measure
              (by simpa only [← timeMeasure_eq_nnvolume_restrict] using h_b_prod_s)
              h_b_prod_st,
            add_sub_cancel_left]
        calc ∫ ω, (∫ u in Set.Ioc s t, b_cut i u ω ∂nnvolume) ^ 2 ∂P
            ≤ ∫ ω, ((t : ℝ) - (s : ℝ)) * ∫ u in Set.Ioc s t, (b_cut i u ω) ^ 2 ∂nnvolume ∂P :=
              integral_mono_ae h_b_lp.integrable_sq hinner_int hcs_ae
          _ = ((t : ℝ) - (s : ℝ)) *
                ∫ ω, (∫ u, (b_cut i u ω) ^ 2 ∂(nnvolume.restrict (Set.Ioc s t))) ∂P :=
              integral_const_mul _ _
          _ = ((t : ℝ) - (s : ℝ)) *
                ∫ p, (b_cut i p.1 p.2) ^ 2 ∂((nnvolume.restrict (Set.Ioc s t)).prod P) := by
              rw [integral_prod_symm _ h_b_prod_st]
          _ = ((t : ℝ) - (s : ℝ)) *
                (∫ p, (b_cut i p.1 p.2) ^ 2 ∂((timeMeasure t).prod P) -
                  ∫ p, (b_cut i p.1 p.2) ^ 2 ∂((timeMeasure s).prod P)) := by
              rw [hprod_split]
      have hM_lp (j : Fin m) : MemLp (fun ω ↦
          (hB.coord_isFilteredPreBrownianReal j).itoIntegral (σ_cut i j) t ω -
          (hB.coord_isFilteredPreBrownianReal j).itoIntegral (σ_cut i j) s ω) 2 P :=
        ((hB.coord_isFilteredPreBrownianReal j).memLp_itoIntegral (hB_cont j) (hσ_bi i j) t).sub
          ((hB.coord_isFilteredPreBrownianReal j).memLp_itoIntegral (hB_cont j) (hσ_bi i j) s)
      have hcoord_lp : MemLp (fun ω ↦ (X t ω).ofLp i - (X s ω).ofLp i) 2 P :=
        (h_b_lp.add (memLp_finsetSum Finset.univ fun j _ ↦ hM_lp j)).ae_eq hinc_ae.symm
      have hsum_M_int : Integrable (fun ω ↦ ∑ j : Fin m,
          ((hB.coord_isFilteredPreBrownianReal j).itoIntegral (σ_cut i j) t ω -
            (hB.coord_isFilteredPreBrownianReal j).itoIntegral (σ_cut i j) s ω) ^ 2) P :=
        integrable_finsetSum Finset.univ fun j _ ↦ (hM_lp j).integrable_sq
      have hpw_cs (a : ℝ) (f : Fin m → ℝ) :
          (a + ∑ j : Fin m, f j) ^ 2 ≤ (2 * (m : ℝ) + 2) * (a ^ 2 + ∑ j : Fin m, (f j) ^ 2) := by
        have h1 : (a + ∑ j : Fin m, f j) ^ 2 ≤ 2 * a ^ 2 + 2 * (∑ j : Fin m, f j) ^ 2 := by
          nlinarith [sq_nonneg (a - ∑ j : Fin m, f j)]
        have h2 : (∑ j : Fin m, f j) ^ 2 ≤ (m : ℝ) * ∑ j : Fin m, (f j) ^ 2 := by
          simpa only [Finset.card_univ, Fintype.card_fin] using
            sq_finset_sum_le_card_mul_sum_sq (Finset.univ : Finset (Fin m)) f
        have h3 : 0 ≤ a ^ 2 := sq_nonneg a
        have h4 : 0 ≤ ∑ j : Fin m, (f j) ^ 2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg (f j)
        nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ (m : ℝ))]
      calc ∫ ω, ((X t ω).ofLp i - (X s ω).ofLp i) ^ 2 ∂P
          ≤ ∫ ω, (2 * (m : ℝ) + 2) *
              ((∫ u in Set.Ioc s t, b_cut i u ω ∂nnvolume) ^ 2 +
                ∑ j : Fin m, ((hB.coord_isFilteredPreBrownianReal j).itoIntegral (σ_cut i j) t ω -
                  (hB.coord_isFilteredPreBrownianReal j).itoIntegral (σ_cut i j) s ω) ^ 2) ∂P := by
            refine integral_mono_ae hcoord_lp.integrable_sq
              ((h_b_lp.integrable_sq.add hsum_M_int).const_mul _)
              (hinc_ae.mono fun ω hω ↦ ?_)
            dsimp only at hω ⊢
            rw [hω]
            exact hpw_cs _ _
        _ = (2 * (m : ℝ) + 2) *
              ((∫ ω, (∫ u in Set.Ioc s t, b_cut i u ω ∂nnvolume) ^ 2 ∂P) +
                ∑ j : Fin m, ∫ ω,
                  ((hB.coord_isFilteredPreBrownianReal j).itoIntegral (σ_cut i j) t ω -
                    (hB.coord_isFilteredPreBrownianReal j).itoIntegral
                      (σ_cut i j) s ω) ^ 2 ∂P) := by
            rw [integral_const_mul,
              integral_add (f := fun ω ↦ (∫ u in Set.Ioc s t, b_cut i u ω ∂nnvolume) ^ 2)
                (g := fun ω ↦ ∑ j : Fin m,
                  ((hB.coord_isFilteredPreBrownianReal j).itoIntegral (σ_cut i j) t ω -
                    (hB.coord_isFilteredPreBrownianReal j).itoIntegral (σ_cut i j) s ω) ^ 2)
                h_b_lp.integrable_sq hsum_M_int,
              integral_finsetSum Finset.univ fun j _ ↦ (hM_lp j).integrable_sq]
        _ ≤ (2 * (m : ℝ) + 2) * (((t : ℝ) - (s : ℝ)) *
              (∫ p, (b_cut i p.1 p.2) ^ 2 ∂((timeMeasure t).prod P) -
                ∫ p, (b_cut i p.1 p.2) ^ 2 ∂((timeMeasure s).prod P)) +
              ∑ j : Fin m, (∫ p, (σ_cut i j p.1 p.2) ^ 2 ∂((timeMeasure t).prod P) -
                ∫ p, (σ_cut i j p.1 p.2) ^ 2 ∂((timeMeasure s).prod P))) := by
            refine mul_le_mul_of_nonneg_left (add_le_add hb_sq_le ?_) (by positivity)
            exact Finset.sum_le_sum fun j _ ↦
              ((hB.coord_isFilteredPreBrownianReal j).integral_sq_itoIntegral_sub
                (hB_cont j) (hσ_bi i j) hst).le
    have h_b_sum_diff :
        (∑ i : Fin d, (∫ p, (b_cut i p.1 p.2) ^ 2 ∂((timeMeasure t).prod P) -
          ∫ p, (b_cut i p.1 p.2) ^ 2 ∂((timeMeasure s).prod P))) ≤
          (2 * ‖b 0‖ ^ 2 + 2 * L ^ 2 * C₂) * ((t : ℝ) - (s : ℝ)) := by
      have h_b_prod_s (i : Fin d) : Integrable (fun p : ℝ≥0 × Ω ↦ (b_cut i p.1 p.2) ^ 2)
          ((timeMeasure s).prod P) := ((hb_bi i).memLp_timeMeasure s).integrable_sq
      have h_b_prod_t (i : Fin d) : Integrable (fun p : ℝ≥0 × Ω ↦ (b_cut i p.1 p.2) ^ 2)
          ((timeMeasure t).prod P) := ((hb_bi i).memLp_timeMeasure t).integrable_sq
      have h_b_prod_st (i : Fin d) : Integrable (fun p : ℝ≥0 × Ω ↦ (b_cut i p.1 p.2) ^ 2)
          ((nnvolume.restrict (Set.Ioc s t)).prod P) :=
        (h_b_prod_t i).mono_measure (Measure.prod_mono (by
          rw [timeMeasure_eq_nnvolume_restrict]
          exact Measure.restrict_mono (Set.Ioc_subset_Ioc_left (zero_le (a := s))) le_rfl) le_rfl)
      have hrew (i : Fin d) :
          ∫ p, (b_cut i p.1 p.2) ^ 2 ∂((timeMeasure t).prod P) -
            ∫ p, (b_cut i p.1 p.2) ^ 2 ∂((timeMeasure s).prod P) =
          ∫ p, (b_cut i p.1 p.2) ^ 2 ∂((nnvolume.restrict (Set.Ioc s t)).prod P) := by
        rw [timeMeasure_eq_nnvolume_restrict, timeMeasure_eq_nnvolume_restrict,
          ← Set.Ioc_union_Ioc_eq_Ioc (zero_le (a := s)) hst,
          Measure.restrict_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc,
          Measure.add_prod, integral_add_measure
            (by simpa only [← timeMeasure_eq_nnvolume_restrict] using h_b_prod_s i)
            (h_b_prod_st i), add_sub_cancel_left]
      simp_rw [hrew]
      rw [← integral_finsetSum Finset.univ fun i _ ↦ h_b_prod_st i,
        integral_prod _ (integrable_finsetSum Finset.univ fun i _ ↦ h_b_prod_st i)]
      have hfin : IsFiniteMeasure (nnvolume.restrict (Set.Ioc s t)) :=
        ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
      have hinner : ∀ u ∈ Set.Ioc s t,
          (∫ ω, (∑ i : Fin d, (b_cut i u ω) ^ 2) ∂P) ≤ 2 * ‖b 0‖ ^ 2 + 2 * L ^ 2 * C₂ := by
        intro u hu
        have huT : u ≤ T := hu.2.trans ht
        have hint_u : Integrable (fun ω ↦ ∑ i : Fin d, (b_cut i u ω) ^ 2) P :=
          ((integrable_const (2 * ‖b 0‖ ^ 2)).add
            ((hX_L2 u huT).1.integrable_sq.const_mul (2 * L ^ 2))).mono'
            (Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
              (((hb_bi i).isStronglyPredictable.stronglyAdapted u).mono
                (ℱ.le u)).pow 2).aestronglyMeasurable
            (hX_pred_ae.mono fun ω hω ↦ by
              rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
              have hsum : ∑ i : Fin d, (b_cut i u ω) ^ 2 = ‖b (X u ω)‖ ^ 2 := by
                rw [euclideanSpace_norm_sq]
                exact Finset.sum_congr rfl fun i _ ↦ by
                  dsimp only [b_cut]; rw [ite_eq_left huT, hω u, min_eq_left huT]
              rw [hsum]
              exact hcoeff.norm_drift_sq_le (X u ω))
        calc ∫ ω, (∑ i : Fin d, (b_cut i u ω) ^ 2) ∂P
            ≤ ∫ ω, (2 * ‖b 0‖ ^ 2 + 2 * L ^ 2 * ‖X u ω‖ ^ 2) ∂P :=
              integral_mono_ae hint_u
                ((integrable_const _).add ((hX_L2 u huT).1.integrable_sq.const_mul _))
                (hX_pred_ae.mono fun ω hω ↦ by
                  dsimp only
                  have hsum : ∑ i : Fin d, (b_cut i u ω) ^ 2 = ‖b (X u ω)‖ ^ 2 := by
                    rw [euclideanSpace_norm_sq]
                    exact Finset.sum_congr rfl fun i _ ↦ by
                      dsimp only [b_cut]; rw [ite_eq_left huT, hω u, min_eq_left huT]
                  rw [hsum]
                  exact hcoeff.norm_drift_sq_le (X u ω))
          _ = 2 * ‖b 0‖ ^ 2 + 2 * L ^ 2 * ∫ ω, ‖X u ω‖ ^ 2 ∂P := by
              rw [integral_add (integrable_const _) ((hX_L2 u huT).1.integrable_sq.const_mul _),
                integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one,
                one_mul, integral_const_mul]
          _ ≤ 2 * ‖b 0‖ ^ 2 + 2 * L ^ 2 * C₂ :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left (hX_L2 u huT).2 (by positivity))
      calc ∫ u, (∫ ω, (∑ i : Fin d, (b_cut i u ω) ^ 2) ∂P) ∂(nnvolume.restrict (Set.Ioc s t))
          ≤ ∫ _u, (2 * ‖b 0‖ ^ 2 + 2 * L ^ 2 * C₂) ∂(nnvolume.restrict (Set.Ioc s t)) := by
            refine integral_mono_ae
              (integrable_finsetSum Finset.univ fun i _ ↦ h_b_prod_st i).integral_prod_left
              (integrable_const _) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
            exact hinner u hu
        _ = (2 * ‖b 0‖ ^ 2 + 2 * L ^ 2 * C₂) * ((t : ℝ) - (s : ℝ)) := by
            rw [integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ,
              nnvolume_Ioc, ENNReal.coe_toReal, NNReal.coe_sub hst, mul_comm]
    have h_σ_sum_diff (i : Fin d) :
        (∑ j : Fin m, (∫ p, (σ_cut i j p.1 p.2) ^ 2 ∂((timeMeasure t).prod P) -
          ∫ p, (σ_cut i j p.1 p.2) ^ 2 ∂((timeMeasure s).prod P))) ≤
          (2 * sdeFrobeniusSq (σ 0) + 2 * L ^ 2 * C₂) * ((t : ℝ) - (s : ℝ)) := by
      have h_σ_prod_s (j : Fin m) : Integrable (fun p : ℝ≥0 × Ω ↦ (σ_cut i j p.1 p.2) ^ 2)
          ((timeMeasure s).prod P) := ((hσ_bi i j).memLp_timeMeasure s).integrable_sq
      have h_σ_prod_t (j : Fin m) : Integrable (fun p : ℝ≥0 × Ω ↦ (σ_cut i j p.1 p.2) ^ 2)
          ((timeMeasure t).prod P) := ((hσ_bi i j).memLp_timeMeasure t).integrable_sq
      have h_σ_prod_st (j : Fin m) : Integrable (fun p : ℝ≥0 × Ω ↦ (σ_cut i j p.1 p.2) ^ 2)
          ((nnvolume.restrict (Set.Ioc s t)).prod P) :=
        (h_σ_prod_t j).mono_measure (Measure.prod_mono (by
          rw [timeMeasure_eq_nnvolume_restrict]
          exact Measure.restrict_mono (Set.Ioc_subset_Ioc_left (zero_le (a := s))) le_rfl) le_rfl)
      have hrew (j : Fin m) :
          ∫ p, (σ_cut i j p.1 p.2) ^ 2 ∂((timeMeasure t).prod P) -
            ∫ p, (σ_cut i j p.1 p.2) ^ 2 ∂((timeMeasure s).prod P) =
          ∫ p, (σ_cut i j p.1 p.2) ^ 2 ∂((nnvolume.restrict (Set.Ioc s t)).prod P) := by
        rw [timeMeasure_eq_nnvolume_restrict, timeMeasure_eq_nnvolume_restrict,
          ← Set.Ioc_union_Ioc_eq_Ioc (zero_le (a := s)) hst,
          Measure.restrict_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc,
          Measure.add_prod, integral_add_measure
            (by simpa only [← timeMeasure_eq_nnvolume_restrict] using h_σ_prod_s j)
            (h_σ_prod_st j), add_sub_cancel_left]
      simp_rw [hrew]
      rw [← integral_finsetSum Finset.univ fun j _ ↦ h_σ_prod_st j,
        integral_prod _ (integrable_finsetSum Finset.univ fun j _ ↦ h_σ_prod_st j)]
      have hfin : IsFiniteMeasure (nnvolume.restrict (Set.Ioc s t)) :=
        ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
      have hinner : ∀ u ∈ Set.Ioc s t,
          (∫ ω, (∑ j : Fin m, (σ_cut i j u ω) ^ 2) ∂P) ≤
            2 * sdeFrobeniusSq (σ 0) + 2 * L ^ 2 * C₂ := by
        intro u hu
        have huT : u ≤ T := hu.2.trans ht
        have hint_u : Integrable (fun ω ↦ ∑ j : Fin m, (σ_cut i j u ω) ^ 2) P :=
          ((integrable_const (2 * sdeFrobeniusSq (σ 0))).add
            ((hX_L2 u huT).1.integrable_sq.const_mul (2 * L ^ 2))).mono'
            (Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦
              (((hσ_bi i j).isStronglyPredictable.stronglyAdapted u).mono
                (ℱ.le u)).pow 2).aestronglyMeasurable
            (.of_forall fun ω ↦ by
              rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
              have hrow : ∑ j : Fin m, (σ_cut i j u ω) ^ 2 ≤ sdeFrobeniusSq (σ (X u ω)) := by
                calc ∑ j : Fin m, (σ_cut i j u ω) ^ 2
                    = ∑ j : Fin m, (σ (X u ω) i j) ^ 2 :=
                      Finset.sum_congr rfl fun j _ ↦ by dsimp only [σ_cut]; rw [ite_eq_left huT]
                  _ ≤ sdeFrobeniusSq (σ (X u ω)) := sum_sq_row_le_sdeFrobeniusSq _ i
              exact hrow.trans (hcoeff.sdeFrobeniusSq_diff_le (X u ω)))
        calc ∫ ω, (∑ j : Fin m, (σ_cut i j u ω) ^ 2) ∂P
            ≤ ∫ ω, (2 * sdeFrobeniusSq (σ 0) + 2 * L ^ 2 * ‖X u ω‖ ^ 2) ∂P :=
              integral_mono hint_u
                ((integrable_const _).add ((hX_L2 u huT).1.integrable_sq.const_mul _)) fun ω ↦ by
                  have hrow : ∑ j : Fin m, (σ_cut i j u ω) ^ 2 ≤ sdeFrobeniusSq (σ (X u ω)) := by
                    calc ∑ j : Fin m, (σ_cut i j u ω) ^ 2
                        = ∑ j : Fin m, (σ (X u ω) i j) ^ 2 :=
                          Finset.sum_congr rfl fun j _ ↦ by dsimp only [σ_cut]; rw [ite_eq_left huT]
                      _ ≤ sdeFrobeniusSq (σ (X u ω)) := sum_sq_row_le_sdeFrobeniusSq _ i
                  exact hrow.trans (hcoeff.sdeFrobeniusSq_diff_le (X u ω))
          _ = 2 * sdeFrobeniusSq (σ 0) + 2 * L ^ 2 * ∫ ω, ‖X u ω‖ ^ 2 ∂P := by
              rw [integral_add (integrable_const _) ((hX_L2 u huT).1.integrable_sq.const_mul _),
                integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one,
                one_mul, integral_const_mul]
          _ ≤ 2 * sdeFrobeniusSq (σ 0) + 2 * L ^ 2 * C₂ :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left (hX_L2 u huT).2 (by positivity))
      calc ∫ u, (∫ ω, (∑ j : Fin m, (σ_cut i j u ω) ^ 2) ∂P) ∂(nnvolume.restrict (Set.Ioc s t))
          ≤ ∫ _u, (2 * sdeFrobeniusSq (σ 0) + 2 * L ^ 2 * C₂)
              ∂(nnvolume.restrict (Set.Ioc s t)) := by
            refine integral_mono_ae
              (integrable_finsetSum Finset.univ fun j _ ↦ h_σ_prod_st j).integral_prod_left
              (integrable_const _) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
            exact hinner u hu
        _ = (2 * sdeFrobeniusSq (σ 0) + 2 * L ^ 2 * C₂) * ((t : ℝ) - (s : ℝ)) := by
            rw [integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ,
              nnvolume_Ioc, ENNReal.coe_toReal, NNReal.coe_sub hst, mul_comm]
    have hcoord_mem (i : Fin d) : MemLp (fun ω ↦ (X t ω).ofLp i - (X s ω).ofLp i) 2 P :=
      ((hX_L2 t ht).1.add (hX_L2 s hs).1).mono
        (((((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp_stronglyMeasurable
          (hX.stronglyAdapted t)).mono (ℱ.le t)).sub
          (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp_stronglyMeasurable
            (hX.stronglyAdapted s)).mono (ℱ.le s))).aestronglyMeasurable)
        (.of_forall fun ω ↦ by
          dsimp only [Pi.add_apply]
          rw [Real.norm_eq_abs, Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
          exact (abs_ofLp_le_norm (X t ω - X s ω) i).trans (norm_sub_le (X t ω) (X s ω)))
    have h_b_diff_nn : 0 ≤ ∑ i : Fin d,
        (∫ p, (b_cut i p.1 p.2) ^ 2 ∂((timeMeasure t).prod P) -
          ∫ p, (b_cut i p.1 p.2) ^ 2 ∂((timeMeasure s).prod P)) := by
      refine Finset.sum_nonneg fun i _ ↦ ?_
      have h_b_prod_s : Integrable (fun p : ℝ≥0 × Ω ↦ (b_cut i p.1 p.2) ^ 2)
          ((timeMeasure s).prod P) := ((hb_bi i).memLp_timeMeasure s).integrable_sq
      have h_b_prod_t : Integrable (fun p : ℝ≥0 × Ω ↦ (b_cut i p.1 p.2) ^ 2)
          ((timeMeasure t).prod P) := ((hb_bi i).memLp_timeMeasure t).integrable_sq
      have h_b_prod_st : Integrable (fun p : ℝ≥0 × Ω ↦ (b_cut i p.1 p.2) ^ 2)
          ((nnvolume.restrict (Set.Ioc s t)).prod P) :=
        h_b_prod_t.mono_measure (Measure.prod_mono (by
          rw [timeMeasure_eq_nnvolume_restrict]
          exact Measure.restrict_mono (Set.Ioc_subset_Ioc_left (zero_le (a := s))) le_rfl) le_rfl)
      rw [timeMeasure_eq_nnvolume_restrict, timeMeasure_eq_nnvolume_restrict,
        ← Set.Ioc_union_Ioc_eq_Ioc (zero_le (a := s)) hst,
        Measure.restrict_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc,
        Measure.add_prod, integral_add_measure
          (by simpa only [← timeMeasure_eq_nnvolume_restrict] using h_b_prod_s)
          h_b_prod_st, add_sub_cancel_left]
      exact integral_nonneg fun _ ↦ sq_nonneg _
    calc ∫ ω, ‖X t ω - X s ω‖ ^ 2 ∂P
        = ∑ i : Fin d, ∫ ω, ((X t ω).ofLp i - (X s ω).ofLp i) ^ 2 ∂P := by
          have hsum_norm : (fun ω ↦ ‖X t ω - X s ω‖ ^ 2) =
              fun ω ↦ ∑ i : Fin d, ((X t ω).ofLp i - (X s ω).ofLp i) ^ 2 := by
            ext ω; simpa only [PiLp.sub_apply] using euclideanSpace_norm_sq (X t ω - X s ω)
          rw [hsum_norm, integral_finsetSum Finset.univ fun i _ ↦ (hcoord_mem i).integrable_sq]
      _ ≤ ∑ i : Fin d, (2 * (m : ℝ) + 2) * (((t : ℝ) - (s : ℝ)) *
            (∫ p, (b_cut i p.1 p.2) ^ 2 ∂((timeMeasure t).prod P) -
              ∫ p, (b_cut i p.1 p.2) ^ 2 ∂((timeMeasure s).prod P)) +
            ∑ j : Fin m, (∫ p, (σ_cut i j p.1 p.2) ^ 2 ∂((timeMeasure t).prod P) -
              ∫ p, (σ_cut i j p.1 p.2) ^ 2 ∂((timeMeasure s).prod P))) :=
          Finset.sum_le_sum fun i _ ↦ hcoord_sq i
      _ = (2 * (m : ℝ) + 2) * (((t : ℝ) - (s : ℝ)) *
            (∑ i : Fin d, (∫ p, (b_cut i p.1 p.2) ^ 2 ∂((timeMeasure t).prod P) -
              ∫ p, (b_cut i p.1 p.2) ^ 2 ∂((timeMeasure s).prod P))) +
            ∑ i : Fin d, ∑ j : Fin m, (∫ p, (σ_cut i j p.1 p.2) ^ 2 ∂((timeMeasure t).prod P) -
              ∫ p, (σ_cut i j p.1 p.2) ^ 2 ∂((timeMeasure s).prod P))) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ (2 * (m : ℝ) + 2) * ((T : ℝ) * ((2 * ‖b 0‖ ^ 2 + 2 * L ^ 2 * C₂) * ((t : ℝ) - (s : ℝ))) +
            ∑ _i : Fin d, (2 * sdeFrobeniusSq (σ 0) + 2 * L ^ 2 * C₂) * ((t : ℝ) - (s : ℝ))) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
          · calc ((t : ℝ) - (s : ℝ)) *
                  (∑ i : Fin d, (∫ p, (b_cut i p.1 p.2) ^ 2 ∂((timeMeasure t).prod P) -
                    ∫ p, (b_cut i p.1 p.2) ^ 2 ∂((timeMeasure s).prod P)))
                ≤ (T : ℝ) *
                    (∑ i : Fin d, (∫ p, (b_cut i p.1 p.2) ^ 2 ∂((timeMeasure t).prod P) -
                      ∫ p, (b_cut i p.1 p.2) ^ 2 ∂((timeMeasure s).prod P))) :=
                  mul_le_mul_of_nonneg_right hts_le_T h_b_diff_nn
              _ ≤ (T : ℝ) * ((2 * ‖b 0‖ ^ 2 + 2 * L ^ 2 * C₂) * ((t : ℝ) - (s : ℝ))) :=
                  mul_le_mul_of_nonneg_left h_b_sum_diff T.coe_nonneg
          · exact Finset.sum_le_sum fun i _ ↦ h_σ_sum_diff i
      _ = C * ((t : ℝ) - (s : ℝ)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          dsimp only [C]; ring
  refine ⟨C, hC0, fun s hs t ht ↦ ?_⟩
  rcases le_total s t with hst | hts
  · rw [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst))]
    exact hle_of_le hst ht
  · have hrew : (fun ω ↦ ‖X t ω - X s ω‖ ^ 2) = fun ω ↦ ‖X s ω - X t ω‖ ^ 2 := by
      ext ω; rw [norm_sub_rev]
    rw [hrew, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hts))]
    exact hle_of_le hts hs

end SecondMomentIncrements

end ProbabilityTheory
